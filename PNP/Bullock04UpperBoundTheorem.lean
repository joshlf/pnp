/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Bullock04AbelianSquareCore

/-!
# Bullock (EJC 2004) Module 2: Upper Bound Construction `x_k`, Lemma 2.2, and Theorem 2.1

This module formalizes Section 2 (pp. 2-4) of Evan M. Bullock, *"Improved bounds on the length of
maximal abelian square-free words"*, *The Electronic Journal of Combinatorics*, Vol. 11(1),
Paper R17, pp. 1-12 (2004), `doi:10.37236/1770`.

## Contents

1. **Ascending and Interleaved Blocks (`uRange`, `uBlock`, `vRange`, `vBlock`):**
   - Empty-range convention (`a > b => []`) so `u_{3,i-1}`, `u_{i,k-2}`, and `v_{4,i}` handle
     boundary indices `i = 3` and `i = k - 1` uniformly for all `k >= 8`.
   - Exact lengths, Parikh counts, splitting identities, reversal-reflection duality, and the
     maximum-letter odd-count theorem showing every nonempty subword of `vRange a n` (`1 <= a`)
     or `0 :: vRange 1 n` contains its largest letter exactly once.
2. **Bullock's Construction `bullockXk` (`k >= 8`):**
   - Exact length `6 * k - 12`, alphabet membership `WordOver k`, mirror-reflection symmetry
     `(bullockXk k).reverse = (bullockXk k).map (fun i => k - 1 - i)`, and `rfl` verification of
     the printed words `x_8`, `x_9`, and `x_10` (p. 3).
3. **Left-Maximality and Right-Maximality (`bullockXk_leftMaximal`, `bullockXk_rightMaximal`):**
   - Explicit initial abelian square witnesses `s_0, s_1, s_2` and uniform witnesses `s_i` for
     all `3 <= i <= k - 1`, plus right-maximality in 3 lines by reflection symmetry.
4. **Projection `yProj`, Odd-Parity Refutation, Lemma 2.2, and Theorem 2.1:**
   - Projection onto the 6 extremal letters `{0, 1, 2, k - 3, k - 2, k - 1}` yields the constant
     length-24 word `yProj` for all `k >= 8`.
   - Kernel-checked exhaustive classification of nonempty abelian squares in `yProj`: only
     `yProj[0..18)` and its mirror `yProj[6..24)`.
   - Complete proof of abelian square-freeness handling all intermediate prefixes
     `bullockXkPrefix1302 k ++ P` (where `P` is any prefix of `vBlock 4 (k - 4)`), showing every
     such prefix has count `5` (odd) for letter `3` (if `P = []`) or for `max(P) in [4, k - 4]`
     (if `P` is nonempty), closing **Lemma 2.2** and **Theorem 2.1** (`l(k) <= 6 * k - 12`,
     `k >= 8`), plus concrete prefix boundary controls at `k = 8` (lengths `27` and `28`).
-/

namespace Bullock04

/-! ### Section 1: Ascending Blocks `uBlock`, Interleaved Blocks `vBlock`, and Odd-Count Lemmas -/

/-- Ascending block `[a, a + 1, ..., a + n - 1]`. -/
def uRange (a : Nat) : Nat -> List Nat
  | 0 => []
  | n + 1 => a :: uRange (a + 1) n

/-- Ascending block `u_{a,b}` with empty-range convention `u_{a,b} = []` when `a > b`. -/
def uBlock (a b : Nat) : List Nat :=
  if a <= b then uRange a (b - a + 1) else []

/-- Interleaved pair block `[a, a - 1, a + 1, a, ..., a + n - 1, a + n - 2]`. -/
def vRange (a : Nat) : Nat -> List Nat
  | 0 => []
  | n + 1 => a :: (a - 1) :: vRange (a + 1) n

/-- Interleaved block `v_{a,b}` with empty-range convention `v_{a,b} = []` when `a > b`. -/
def vBlock (a b : Nat) : List Nat :=
  if a <= b then vRange a (b - a + 1) else []

/-- Length of `uRange a n` is `n`. -/
@[simp] theorem uRange_length (a n : Nat) : (uRange a n).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [uRange, ih]

/-- Splitting identity `uRange a (m + n) = uRange a m ++ uRange (a + m) n`. -/
theorem uRange_add (a m n : Nat) :
    uRange a (m + n) = uRange a m ++ uRange (a + m) n := by
  induction m generalizing a with
  | zero => simp [uRange]
  | succ m ih =>
      have h1 : m + 1 + n = (m + n) + 1 := by omega
      rw [h1]
      simp only [uRange, List.cons_append]
      rw [ih (a + 1)]
      have h2 : a + 1 + m = a + (m + 1) := by omega
      rw [h2]

/-- Exact letter count in `uRange a n`. -/
theorem count_uRange (x a n : Nat) :
    count x (uRange a n) = if a <= x /\ x < a + n then 1 else 0 := by
  induction n generalizing a with
  | zero =>
      simp only [uRange, count_nil]
      split <;> omega
  | succ n ih =>
      simp only [uRange, count_cons, ih]
      split <;> split <;> split <;> omega

/-- `WordOver k` for `uRange a n` when `a + n <= k`. -/
theorem wordOver_uRange {k a n : Nat} (h : a + n <= k) : WordOver k (uRange a n) := by
  intro x hx
  have hpos := (count_pos_iff_mem x (uRange a n)).mpr hx
  rw [count_uRange] at hpos
  split at hpos <;> omega

/-- Reversal-reflection duality for `uRange`. -/
theorem uRange_reverse_eq_map_flip {k a n : Nat} (h : a + n <= k) :
    (uRange a n).reverse = (uRange (k - a - n) n).map (fun i => k - 1 - i) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
      conv => lhs; simp only [uRange, List.reverse_cons]
      have h1 : a + 1 + n <= k := by omega
      rw [ih h1]
      have hsplit := uRange_add (k - a - (n + 1)) n 1
      rw [hsplit, List.map_append]
      have hidx1 : k - (a + 1) - n = k - a - (n + 1) := by omega
      have hidx2 : k - 1 - (k - a - (n + 1) + n) = a := by omega
      simp [uRange, hidx1, hidx2]

/-- Length of `uBlock a b`. -/
theorem uBlock_length (a b : Nat) :
    (uBlock a b).length = if a <= b then b - a + 1 else 0 := by
  simp only [uBlock]
  by_cases h : a <= b <;> simp [h]

/-- Exact letter count in `uBlock a b`. -/
theorem count_uBlock (x a b : Nat) :
    count x (uBlock a b) = if a <= x /\ x <= b then 1 else 0 := by
  simp only [uBlock]
  split
  . rw [count_uRange]; split <;> split <;> omega
  . simp only [count_nil]; split <;> omega

/-- Clean split `uBlock a c ++ uBlock (c + 1) b = uBlock a b` when `a <= c + 1` and `c <= b`. -/
theorem uBlock_split_at {a b c : Nat} (h1 : a <= c + 1) (h2 : c <= b) :
    uBlock a c ++ uBlock (c + 1) b = uBlock a b := by
  by_cases hac : a <= c
  . by_cases hcb : c + 1 <= b
    . have hab : a <= b := by omega
      simp only [uBlock, hac, hcb, hab, ite_true]
      have hsum : b - a + 1 = (c - a + 1) + (b - (c + 1) + 1) := by omega
      have hmid : a + (c - a + 1) = c + 1 := by omega
      conv => rhs; rw [hsum, uRange_add, hmid]
    . have heq : c = b := by omega
      subst heq
      have hnot : Not (c + 1 <= c) := by omega
      simp [uBlock, hnot]
  . have heq : a = c + 1 := by omega
    subst heq
    have hnot : Not (c + 1 <= c) := by omega
    simp [uBlock, hnot]

/-- `WordOver k` for `uBlock a b` when `b < k`. -/
theorem wordOver_uBlock {k a b : Nat} (hb : b < k) : WordOver k (uBlock a b) := by
  simp only [uBlock]
  by_cases hab : a <= b
  . simp only [hab, ite_true]
    exact wordOver_uRange (by omega)
  . simp only [hab, ite_false]
    exact wordOver_nil k

/-- Every `uBlock a b` is abelian square-free (all letters occur at most once). -/
theorem uBlock_asf (a b : Nat) : IsAbelianSquareFree (uBlock a b) :=
  isAbelianSquareFree_of_count_le_one (fun x => by rw [count_uBlock]; split <;> omega)

/-- Filtering out a predicate that is false on `[a, b]` empties `uBlock a b`. -/
theorem uBlock_filter_empty {p : Nat -> Bool} {a b : Nat}
    (hp : forall x, a <= x -> x <= b -> p x = false) :
    (uBlock a b).filter p = [] := by
  cases hf : (uBlock a b).filter p with
  | nil => rfl
  | cons x rest =>
      have hmem : List.Mem x ((uBlock a b).filter p) := by rw [hf]; exact List.Mem.head rest
      have hmf := List.mem_filter.mp hmem
      have hpos := (count_pos_iff_mem x (uBlock a b)).mpr hmf.1
      rw [count_uBlock] at hpos
      split at hpos
      . rename_i hr
        have hfl := hp x hr.1 hr.2
        rw [hfl] at hmf
        cases hmf.2
      . omega

/-- Length of `vRange a n` is `2 * n`. -/
@[simp] theorem vRange_length (a n : Nat) : (vRange a n).length = 2 * n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
      simp only [vRange, List.length_cons, ih]
      omega

/-- Splitting identity `vRange a (m + n) = vRange a m ++ vRange (a + m) n`. -/
theorem vRange_add (a m n : Nat) :
    vRange a (m + n) = vRange a m ++ vRange (a + m) n := by
  induction m generalizing a with
  | zero => simp [vRange]
  | succ m ih =>
      have h1 : m + 1 + n = (m + n) + 1 := by omega
      rw [h1]
      simp only [vRange, List.cons_append]
      rw [ih (a + 1)]
      have h2 : a + 1 + m = a + (m + 1) := by omega
      rw [h2]

/-- Exact letter count in `vRange a n` for `1 <= a`. -/
theorem count_vRange {a : Nat} (ha : 1 <= a) (x n : Nat) :
    count x (vRange a n) =
      (if a <= x /\ x < a + n then 1 else 0) +
      (if a - 1 <= x /\ x < a - 1 + n then 1 else 0) := by
  induction n generalizing a with
  | zero =>
      simp only [vRange, count_nil]
      split <;> split <;> omega
  | succ n ih =>
      simp only [vRange, count_cons]
      rw [ih (by omega)]
      have htop : (if a = x then 1 else 0) + (if a + 1 <= x /\ x < a + 1 + n then 1 else 0) =
          if a <= x /\ x < a + (n + 1) then 1 else 0 := by
        split <;> split <;> split <;> omega
      have hbot : (if a - 1 = x then 1 else 0) +
          (if a + 1 - 1 <= x /\ x < a + 1 - 1 + n then 1 else 0) =
          if a - 1 <= x /\ x < a - 1 + (n + 1) then 1 else 0 := by
        split <;> split <;> split <;> omega
      omega

/-- Exact letter count in `vBlock a b` for `1 <= a`. -/
theorem count_vBlock {a : Nat} (ha : 1 <= a) (x b : Nat) :
    count x (vBlock a b) =
      if a <= b then
        (if a <= x /\ x <= b then 1 else 0) + (if a - 1 <= x /\ x <= b - 1 then 1 else 0)
      else 0 := by
  simp only [vBlock]
  split
  . rw [count_vRange ha]
    have h1 : (if a <= x /\ x < a + (b - a + 1) then 1 else 0) =
        if a <= x /\ x <= b then 1 else 0 := by split <;> split <;> omega
    have h2 : (if a - 1 <= x /\ x < a - 1 + (b - a + 1) then 1 else 0) =
        if a - 1 <= x /\ x <= b - 1 then 1 else 0 := by split <;> split <;> omega
    rw [h1, h2]
  . rfl

/-- Length of `vBlock a b`. -/
theorem vBlock_length (a b : Nat) :
    (vBlock a b).length = if a <= b then 2 * (b - a + 1) else 0 := by
  simp only [vBlock]
  by_cases hab : a <= b <;> simp [hab]

/-- `WordOver k` for `vBlock a b` when `1 <= a` and `b < k`. -/
theorem wordOver_vBlock {k a b : Nat} (ha : 1 <= a) (hb : b < k) : WordOver k (vBlock a b) := by
  intro x hx
  have hpos := (count_pos_iff_mem x (vBlock a b)).mpr hx
  rw [count_vBlock ha] at hpos
  split at hpos
  . split at hpos <;> split at hpos <;> omega
  . omega

/-- Splitting `vBlock a b` at `c` (`a <= c + 1`, `c <= b`). -/
theorem vBlock_split_at {a b c : Nat} (h1 : a <= c + 1) (h2 : c <= b) :
    vBlock a c ++ vBlock (c + 1) b = vBlock a b := by
  by_cases hac : a <= c
  . by_cases hcb : c + 1 <= b
    . have hab : a <= b := by omega
      simp only [vBlock, hac, hcb, hab, ite_true]
      have hsum : b - a + 1 = (c - a + 1) + (b - (c + 1) + 1) := by omega
      have hmid : a + (c - a + 1) = c + 1 := by omega
      conv => rhs; rw [hsum, vRange_add, hmid]
    . have heq : c = b := by omega
      subst heq
      have hnot : Not (c + 1 <= c) := by omega
      simp [vBlock, hnot]
  . have heq : a = c + 1 := by omega
    subst heq
    have hnot : Not (c + 1 <= c) := by omega
    simp [vBlock, hnot]

/-- Reversal-reflection duality for `vRange`: `(vRange a n).reverse` mirrors `vRange (k + 1 - a - n) n`. -/
theorem vRange_reverse_eq_map_flip {k a n : Nat} (ha : 1 <= a) (h : a + n <= k) :
    (vRange a n).reverse = (vRange (k + 1 - a - n) n).map (fun i => k - 1 - i) := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
      conv => lhs; simp only [vRange, List.reverse_cons]
      have h1 : a + 1 + n <= k := by omega
      rw [ih (by omega) h1]
      have hsplit := vRange_add (k + 1 - a - (n + 1)) n 1
      rw [hsplit, List.map_append]
      have hidx1 : k + 1 - (a + 1) - n = k + 1 - a - (n + 1) := by omega
      have hidx2 : k - 1 - (k + 1 - a - (n + 1) + n) = a - 1 := by omega
      have hidx3 : k - 1 - (k + 1 - a - (n + 1) + n - 1) = a := by omega
      rw [hidx1]
      simp [vRange, hidx2, hidx3, List.append_assoc]

/-- Filtering `vBlock a b` by a predicate false on `[a - 1, b]` yields `[]`. -/
theorem vBlock_filter_empty {p : Nat -> Bool} {a b : Nat} (ha : 1 <= a)
    (hp : forall x, a - 1 <= x -> x <= b -> p x = false) :
    (vBlock a b).filter p = [] := by
  cases hf : (vBlock a b).filter p with
  | nil => rfl
  | cons x rest =>
      have hmem : List.Mem x ((vBlock a b).filter p) := by rw [hf]; exact List.Mem.head rest
      have hmf := List.mem_filter.mp hmem
      have hpos := (count_pos_iff_mem x (vBlock a b)).mpr hmf.1
      rw [count_vBlock ha] at hpos
      split at hpos
      . have hr : a - 1 <= x /\ x <= b := by split at hpos <;> split at hpos <;> omega
        have hfl := hp x hr.1 hr.2
        rw [hfl] at hmf
        cases hmf.2
      . omega

/-- Explicit element formula for `vRange a n` at index `idx < 2 * n`. -/
theorem vRange_getElem {a n idx : Nat} (h : idx < (vRange a n).length) :
    (vRange a n)[idx]'h = if idx % 2 = 0 then a + idx / 2 else a + idx / 2 - 1 := by
  induction n generalizing a idx with
  | zero => simp at h
  | succ n ih =>
      cases idx with
      | zero => simp [vRange]
      | succ idx1 =>
          cases idx1 with
          | zero => simp [vRange]
          | succ idx2 =>
              have h2 : idx2 < (vRange (a + 1) n).length := by
                simp only [vRange_length] at h |-
                omega
              have heq : (vRange a (n + 1))[idx2 + 2]'h = (vRange (a + 1) n)[idx2]'h2 := rfl
              rw [heq, ih h2]
              have hmod : (idx2 + 2) % 2 = idx2 % 2 := by omega
              have hdiv : (idx2 + 2) / 2 = idx2 / 2 + 1 := by omega
              rw [hmod, hdiv]
              by_cases hm : idx2 % 2 = 0 <;> simp [hm] <;> omega

/-- Between any two equal letters in `vRange a n` (`1 <= a`), there lies a strictly larger letter. -/
theorem vRange_between_gt {a n p q : Nat} (ha : 1 <= a)
    (hpq : p < q) (hq : q < (vRange a n).length)
    (heq : (vRange a n)[p]'(Nat.lt_trans hpq hq) = (vRange a n)[q]'hq) :
    exists r, exists (hr : r < (vRange a n).length),
      p < r /\ r < q /\ (vRange a n)[p]'(Nat.lt_trans hpq hq) < (vRange a n)[r]'hr := by
  have hp := vRange_getElem (Nat.lt_trans hpq hq)
  have hqv := vRange_getElem hq
  rw [hp, hqv] at heq
  by_cases hpm : p % 2 = 0 <;> by_cases hqm : q % 2 = 0
  . simp only [hpm, hqm, ite_true] at heq; omega
  . simp only [hpm, hqm, ite_true, ite_false] at heq
    have hq_eq : q = p + 3 := by omega
    have hr : p + 2 < (vRange a n).length := by omega
    refine Exists.intro (p + 2) (Exists.intro hr (And.intro (by omega) (And.intro (by omega) ?_)))
    rw [hp, vRange_getElem hr]
    have hrm : (p + 2) % 2 = 0 := by omega
    simp only [hpm, hrm, ite_true]
    omega
  . simp only [hpm, hqm, ite_true, ite_false] at heq; omega
  . simp only [hpm, hqm, ite_false] at heq; omega

/-- Between any two equal letters in `0 :: vRange 1 n`, there lies a strictly larger letter. -/
theorem zeroV_between_gt {n p q : Nat}
    (hpq : p < q) (hq : q < (0 :: vRange 1 n).length)
    (heq : (0 :: vRange 1 n)[p]'(Nat.lt_trans hpq hq) = (0 :: vRange 1 n)[q]'hq) :
    exists r, exists (hr : r < (0 :: vRange 1 n).length),
      p < r /\ r < q /\ (0 :: vRange 1 n)[p]'(Nat.lt_trans hpq hq) < (0 :: vRange 1 n)[r]'hr := by
  have hlen0 : (0 :: vRange 1 n).length = (vRange 1 n).length + 1 := rfl
  cases p with
  | zero =>
      cases q with
      | zero => omega
      | succ q' =>
          have hq' : q' < (vRange 1 n).length := by omega
          have hqv : (0 :: vRange 1 n)[q' + 1]'hq = (vRange 1 n)[q']'hq' := rfl
          have hp0 : (0 :: vRange 1 n)[0]'(Nat.lt_trans hpq hq) = 0 := rfl
          rw [hp0, hqv, vRange_getElem hq'] at heq
          have hq'1 : q' = 1 := by
            by_cases hm : q' % 2 = 0 <;> simp [hm] at heq <;> omega
          have hr : 1 < (0 :: vRange 1 n).length := by omega
          refine Exists.intro 1 (Exists.intro hr (And.intro (by omega) (And.intro (by omega) ?_)))
          have hr0 : (0 :: vRange 1 n)[1]'hr = (vRange 1 n)[0]'(by omega) := rfl
          rw [hp0, hr0, vRange_getElem]
          simp
  | succ p' =>
      cases q with
      | zero => omega
      | succ q' =>
          have hq' : q' < (vRange 1 n).length := by omega
          have hp' : p' < q' := by omega
          have heq' : (vRange 1 n)[p']'(Nat.lt_trans hp' hq') = (vRange 1 n)[q']'hq' := heq
          cases vRange_between_gt (Nat.le_refl 1) hp' hq' heq' with
          | intro r hr =>
            cases hr with
            | intro hrl hrest =>
                have hr' : r + 1 < (0 :: vRange 1 n).length := by omega
                exact Exists.intro (r + 1) (Exists.intro hr'
                  (And.intro (by omega) (And.intro (by omega) hrest.2.2)))

/-- Maximum element of a list of `Nat` (`0` on `[]`). -/
def listMax : List Nat -> Nat
  | [] => 0
  | a :: w => max a (listMax w)

/-- Every member of `w` is `<= listMax w`. -/
theorem le_listMax {a : Nat} {w : List Nat} (h : List.Mem a w) : a <= listMax w := by
  induction w with
  | nil => cases h
  | cons b w ih =>
      cases h with
      | head => simp only [listMax]; omega
      | tail _ ht =>
          have := ih ht
          simp only [listMax]
          omega

/-- For every nonempty list `w`, `listMax w` is a member of `w`. -/
theorem listMax_mem {w : List Nat} (hne : Not (w = [])) : List.Mem (listMax w) w := by
  induction w with
  | nil => exact absurd rfl hne
  | cons a w ih =>
      cases w with
      | nil =>
          simp only [listMax, Nat.max_zero]
          exact List.Mem.head []
      | cons b w' =>
          have hmem := ih (by intro h; cases h)
          simp only [listMax]
          by_cases hle : a <= max b (listMax w')
          . have hm : max a (max b (listMax w')) = max b (listMax w') := by omega
            rw [hm]
            exact List.Mem.tail a hmem
          . have hm : max a (max b (listMax w')) = a := by omega
            rw [hm]
            exact List.Mem.head _

/-- If `count x w >= 2`, there exist two distinct indices `p < q < w.length` with `w[p] = x = w[q]`. -/
theorem exists_two_indices_of_count_ge_two {x : Nat} {w : List Nat} (h : 2 <= count x w) :
    exists p q, exists (hp : p < w.length), exists (hq : q < w.length),
      p < q /\ w[p]'hp = x /\ w[q]'hq = x := by
  induction w with
  | nil => simp at h
  | cons a w ih =>
      by_cases hax : a = x
      . subst hax
        simp only [count_cons, ite_true] at h
        have hmem : List.Mem a w := mem_of_count_pos (by omega)
        cases List.getElem_of_mem hmem with
        | intro idx hidx =>
          cases hidx with
          | intro hlt heq =>
              exact Exists.intro 0 (Exists.intro (idx + 1)
                (Exists.intro (Nat.succ_pos _) (Exists.intro (Nat.succ_lt_succ hlt)
                  (And.intro (Nat.succ_pos idx) (And.intro rfl heq)))))
      . simp only [count_cons, hax, ite_false] at h
        cases ih (by omega) with
        | intro p hp =>
          cases hp with
          | intro q hq =>
            cases hq with
            | intro hpl hq1 =>
              cases hq1 with
              | intro hql hrest =>
                  exact Exists.intro (p + 1) (Exists.intro (q + 1)
                    (Exists.intro (Nat.succ_lt_succ hpl) (Exists.intro (Nat.succ_lt_succ hql)
                      (And.intro (Nat.succ_lt_succ hrest.1) hrest.2))))

/-- If a word `w` has the between-greater property, then every nonempty subword `s` has
    `count (listMax s) s = 1`. -/
theorem subword_max_count_eq_one {w p s q : List Nat}
    (hbt : forall i j, (hij : i < j) -> (hj : j < w.length) ->
      w[i]'(Nat.lt_trans hij hj) = w[j]'hj ->
      exists r, exists (hr : r < w.length), i < r /\ r < j /\ w[i]'(Nat.lt_trans hij hj) < w[r]'hr)
    (heq : w = p ++ s ++ q) (hne : Not (s = [])) :
    count (listMax s) s = 1 := by
  have hmem : List.Mem (listMax s) s := listMax_mem hne
  have hge1 : 1 <= count (listMax s) s := (count_pos_iff_mem _ _).mpr hmem
  by_cases hge2 : 2 <= count (listMax s) s
  . exfalso
    cases exists_two_indices_of_count_ge_two hge2 with
    | intro i hi =>
      cases hi with
      | intro j hj =>
        cases hj with
        | intro hil hj1 =>
          cases hj1 with
          | intro hjl hrest =>
              have hiw : p.length + i < w.length := by
                rw [heq]; simp only [List.length_append]; omega
              have hjw : p.length + j < w.length := by
                rw [heq]; simp only [List.length_append]; omega
              have hget_i : w[p.length + i]'hiw = s[i]'hil := by
                have hopt : w[p.length + i]? = some (s[i]'hil) := by
                  rw [heq, List.append_assoc, List.getElem?_append_right (by omega),
                      List.getElem?_append_left (by omega)]
                  simp [Nat.add_sub_cancel_left]
                rw [List.getElem?_eq_getElem hiw] at hopt
                exact Option.some.inj hopt
              have hget_j : w[p.length + j]'hjw = s[j]'hjl := by
                have hopt : w[p.length + j]? = some (s[j]'hjl) := by
                  rw [heq, List.append_assoc, List.getElem?_append_right (by omega),
                      List.getElem?_append_left (by omega)]
                  simp [Nat.add_sub_cancel_left]
                rw [List.getElem?_eq_getElem hjw] at hopt
                exact Option.some.inj hopt
              have hijw : p.length + i < p.length + j := by omega
              have heqw : w[p.length + i]'hiw = w[p.length + j]'hjw := by
                rw [hget_i, hget_j, hrest.2.1, hrest.2.2]
              cases hbt (p.length + i) (p.length + j) hijw hjw heqw with
              | intro r hr =>
                cases hr with
                | intro hrl hrb =>
                    have hrs : r - p.length < s.length := by omega
                    have hget_r : w[r]'hrl = s[r - p.length]'hrs := by
                      have hopt : w[r]? = some (s[r - p.length]'hrs) := by
                        rw [heq, List.append_assoc, List.getElem?_append_right (by omega),
                            List.getElem?_append_left (by omega)]
                        simp
                      rw [List.getElem?_eq_getElem hrl] at hopt
                      exact Option.some.inj hopt
                    have hlt : listMax s < s[r - p.length]'hrs := by
                      rw [<- hget_r, <- hrest.2.1, <- hget_i]
                      exact hrb.2.2
                    have hle : s[r - p.length]'hrs <= listMax s :=
                      le_listMax (List.getElem_mem hrs)
                    omega
  . omega

/-- Every `vRange a n` (`1 <= a`) is abelian square-free (Section 2, pp. 3-4). -/
theorem vRange_asf {a : Nat} (ha : 1 <= a) (n : Nat) : IsAbelianSquareFree (vRange a n) := by
  intro p s q heq hsq
  by_cases hne : s = []
  . exact hne
  . exfalso
    have h1 := subword_max_count_eq_one (fun i j hij hj heq' => vRange_between_gt ha hij hj heq') heq hne
    exact not_isAbelianSquare_of_odd_count (x := listMax s) (by omega) hsq

/-- Every `vBlock a b` (`1 <= a`) is abelian square-free. -/
theorem vBlock_asf {a : Nat} (ha : 1 <= a) (b : Nat) : IsAbelianSquareFree (vBlock a b) := by
  simp only [vBlock]
  by_cases hab : a <= b
  . simp only [hab, ite_true]; exact vRange_asf ha _
  . simp only [hab, ite_false]
    intro p s q heq _
    cases p <;> cases s <;> simp at heq |-

/-- `0 :: vBlock 1 b` is abelian square-free (Section 2, pp. 3-4). -/
theorem zeroVBlock_asf (b : Nat) : IsAbelianSquareFree (0 :: vBlock 1 b) := by
  simp only [vBlock]
  by_cases hb : 1 <= b
  . simp only [hb, ite_true]
    intro p s q heq hsq
    by_cases hne : s = []
    . exact hne
    . exfalso
      have h1 := subword_max_count_eq_one (fun i j hij hj heq' => zeroV_between_gt hij hj heq') heq hne
      exact not_isAbelianSquare_of_odd_count (x := listMax s) (by omega) hsq
  . simp only [hb, ite_false]
    exact isAbelianSquareFree_of_count_le_one (fun x => by simp [count]; split <;> omega)

/-! ### Section 2: Bullock's Construction `bullockXk`, Length `6 * k - 12`, and Reflection Symmetry -/

/-- Prefix of `bullockXk k` up through the `[1, 3, 0, 2]` gadget (before `vBlock 4 (k - 1)`). -/
def bullockXkPrefix1302 (k : Nat) : List Nat :=
  [0] ++ vBlock 1 (k - 4) ++ [k - 3, k - 1, k - 4, k - 2] ++
    uBlock 3 (k - 2) ++ [0, k - 1] ++ uBlock 1 (k - 4) ++ [1, 3, 0, 2]

/-- Bullock's maximal abelian square-free word `x_k` of length `6 * k - 12` for `k >= 8` (p. 3). -/
def bullockXk (k : Nat) : List Nat :=
  bullockXkPrefix1302 k ++ vBlock 4 (k - 1) ++ [k - 1]

/-- `bullockXk k` uses only letters from `Sigma_k` for `k >= 8`. -/
theorem bullockXk_wordOver {k : Nat} (hk : 8 <= k) : WordOver k (bullockXk k) := by
  have hw_lit1 : WordOver k [0] := wordOver_cons.mpr (And.intro (by omega) (wordOver_nil k))
  have hw_v1 : WordOver k (vBlock 1 (k - 4)) := wordOver_vBlock (by omega) (by omega)
  have hw_g1 : WordOver k [k - 3, k - 1, k - 4, k - 2] :=
    wordOver_cons.mpr (And.intro (by omega) (wordOver_cons.mpr (And.intro (by omega)
      (wordOver_cons.mpr (And.intro (by omega) (wordOver_cons.mpr (And.intro (by omega) (wordOver_nil k))))))))
  have hw_u1 : WordOver k (uBlock 3 (k - 2)) := wordOver_uBlock (by omega)
  have hw_m : WordOver k [0, k - 1] :=
    wordOver_cons.mpr (And.intro (by omega) (wordOver_cons.mpr (And.intro (by omega) (wordOver_nil k))))
  have hw_u2 : WordOver k (uBlock 1 (k - 4)) := wordOver_uBlock (by omega)
  have hw_g2 : WordOver k [1, 3, 0, 2] :=
    wordOver_cons.mpr (And.intro (by omega) (wordOver_cons.mpr (And.intro (by omega)
      (wordOver_cons.mpr (And.intro (by omega) (wordOver_cons.mpr (And.intro (by omega) (wordOver_nil k))))))))
  have hw_v2 : WordOver k (vBlock 4 (k - 1)) := wordOver_vBlock (by omega) (by omega)
  have hw_end : WordOver k [k - 1] := wordOver_cons.mpr (And.intro (by omega) (wordOver_nil k))
  simp only [bullockXk, bullockXkPrefix1302]
  repeat (first
    | exact wordOver_append.mpr (And.intro (by assumption) (by assumption))
    | apply wordOver_append.mpr; constructor)
  all_goals assumption

/-- Exact length `(bullockXk k).length = 6 * k - 12` for all `k >= 8` (Section 2, p. 3). -/
theorem bullockXk_length {k : Nat} (hk : 8 <= k) : (bullockXk k).length = 6 * k - 12 := by
  simp only [bullockXk, bullockXkPrefix1302, List.length_append, List.length_cons, List.length_nil,
    vBlock_length, uBlock_length]
  have h1 : 1 <= k - 4 := by omega
  have h2 : 3 <= k - 2 := by omega
  have h3 : 4 <= k - 1 := by omega
  simp only [h1, h2, h3, ite_true]
  omega

/-- Mirror-reflection symmetry of `bullockXk k`: reversing `x_k` replaces each `i` by `k - 1 - i` (p. 3). -/
theorem bullockXk_rev_eq_map_flip {k : Nat} (hk : 8 <= k) :
    (bullockXk k).reverse = (bullockXk k).map (fun i => k - 1 - i) := by
  have h1 : 1 <= k - 4 := by omega
  have h2 : 3 <= k - 2 := by omega
  have h3 : 4 <= k - 1 := by omega
  have hv1 : (vBlock 4 (k - 1)).reverse = (vBlock 1 (k - 4)).map (fun i => k - 1 - i) := by
    simp only [vBlock, h3, h1, ite_true]
    have hlen : k - 1 - 4 + 1 = k - 4 := by omega
    have hlen2 : k - 4 - 1 + 1 = k - 4 := by omega
    rw [hlen, hlen2, vRange_reverse_eq_map_flip (k := k) (by omega) (by omega)]
    have ha : k + 1 - 4 - (k - 4) = 1 := by omega
    rw [ha]
  have hv2 : (vBlock 1 (k - 4)).reverse = (vBlock 4 (k - 1)).map (fun i => k - 1 - i) := by
    simp only [vBlock, h3, h1, ite_true]
    have hlen : k - 1 - 4 + 1 = k - 4 := by omega
    have hlen2 : k - 4 - 1 + 1 = k - 4 := by omega
    rw [hlen, hlen2, vRange_reverse_eq_map_flip (k := k) (by omega) (by omega)]
    have ha : k + 1 - 1 - (k - 4) = 4 := by omega
    rw [ha]
  have hu1 : (uBlock 1 (k - 4)).reverse = (uBlock 3 (k - 2)).map (fun i => k - 1 - i) := by
    simp only [uBlock, h1, h2, ite_true]
    have hlen : k - 4 - 1 + 1 = k - 4 := by omega
    have hlen2 : k - 2 - 3 + 1 = k - 4 := by omega
    rw [hlen, hlen2, uRange_reverse_eq_map_flip (k := k) (by omega)]
    have ha : k - 1 - (k - 4) = 3 := by omega
    rw [ha]
  have hu2 : (uBlock 3 (k - 2)).reverse = (uBlock 1 (k - 4)).map (fun i => k - 1 - i) := by
    simp only [uBlock, h1, h2, ite_true]
    have hlen : k - 4 - 1 + 1 = k - 4 := by omega
    have hlen2 : k - 2 - 3 + 1 = k - 4 := by omega
    rw [hlen, hlen2, uRange_reverse_eq_map_flip (k := k) (by omega)]
    have ha : k - 3 - (k - 4) = 1 := by omega
    rw [ha]
  simp only [bullockXk, bullockXkPrefix1302, List.reverse_append, List.map_append]
  rw [hv1, hv2, hu1, hu2]
  have hl1 : ([k - 1] : List Nat).reverse = [0].map (fun i => k - 1 - i) := by simp
  have hl2 : ([1, 3, 0, 2] : List Nat).reverse =
      ([k - 3, k - 1, k - 4, k - 2] : List Nat).map (fun i => k - 1 - i) := by
    have e1 : k - 1 - (k - 3) = 2 := by omega
    have e2 : k - 1 - (k - 1) = 0 := by omega
    have e3 : k - 1 - (k - 4) = 3 := by omega
    have e4 : k - 1 - (k - 2) = 1 := by omega
    simp [e1, e2, e3, e4]
  have hl3 : ([0, k - 1] : List Nat).reverse = ([0, k - 1] : List Nat).map (fun i => k - 1 - i) := by
    have e2 : k - 1 - (k - 1) = 0 := by omega
    simp [e2]
  have hl4 : ([k - 3, k - 1, k - 4, k - 2] : List Nat).reverse =
      ([1, 3, 0, 2] : List Nat).map (fun i => k - 1 - i) := by
    have e1 : k - 1 - 1 = k - 2 := by omega
    have e2 : k - 1 - 3 = k - 4 := by omega
    have e3 : k - 1 - 0 = k - 1 := by omega
    have e4 : k - 1 - 2 = k - 3 := by omega
    simp [e1, e2, e3, e4]
  have hl5 : ([0] : List Nat).reverse = ([k - 1] : List Nat).map (fun i => k - 1 - i) := by
    have e2 : k - 1 - (k - 1) = 0 := by omega
    simp [e2]
  rw [hl1, hl2, hl3, hl4, hl5]
  simp [List.append_assoc]

/-- Exact verification of the first three printed words `x_8`, `x_9`, `x_10` (Section 2, p. 3). -/
theorem bullockXk_printed_examples :
    bullockXk 8 =
      [0,1,0,2,1,3,2,4,3,5,7,4,6,3,4,5,6,0,7,1,2,3,4,1,3,0,2,4,3,5,4,6,5,7,6,7] /\
    bullockXk 9 =
      [0,1,0,2,1,3,2,4,3,5,4,6,8,5,7,3,4,5,6,7,0,8,1,2,3,4,5,1,3,0,2,4,3,5,4,6,5,7,6,8,7,8] /\
    bullockXk 10 =
      [0,1,0,2,1,3,2,4,3,5,4,6,5,7,9,6,8,3,4,5,6,7,8,0,9,1,2,3,4,5,6,1,3,0,2,4,3,5,4,6,5,7,6,8,7,9,8,9] :=
  And.intro rfl (And.intro rfl rfl)

/-! ### Section 3: Left-Maximality and Right-Maximality of `bullockXk` -/

/-- `bullockXk k` starts with `[0, 1, 0, 2, 1]` for all `k >= 8`. -/
theorem bullockXk_prefix_01021 {k : Nat} (hk : 8 <= k) :
    exists rest, bullockXk k = [0, 1, 0, 2, 1] ++ rest := by
  have hv := vBlock_split_at (a := 1) (b := k - 4) (c := 2) (by omega) (by omega)
  have hv12 : vBlock 1 2 = [1, 0, 2, 1] := rfl
  rw [hv12] at hv
  simp only [bullockXk, bullockXkPrefix1302]
  rw [<- hv]
  exact Exists.intro (vBlock 3 (k - 4) ++ [k - 3, k - 1, k - 4, k - 2] ++
      uBlock 3 (k - 2) ++ [0, k - 1] ++ uBlock 1 (k - 4) ++ [1, 3, 0, 2] ++
      vBlock 4 (k - 1) ++ [k - 1]) (by simp [List.append_assoc])

/-- Clean helper evaluating the Parikh count of `x` in the left half of `s_i` (`3 <= i < k`). -/
private theorem count_si_left {k i x : Nat} (hk : 8 <= k) (hi3 : 3 <= i) :
    count x ([i, 0] ++ vBlock 1 (k - 4) ++ [k - 3, k - 1, k - 4, k - 2] ++ uBlock 3 (i - 1)) =
      (if i = x then 1 else 0) +
      (if x = 0 then 2 else if x <= k - 5 then 2 else if x = k - 4 then 2 else if x < k then 1 else 0) +
      (if 3 <= x /\ x + 1 <= i then 1 else 0) := by
  simp only [count_append, count_cons, count_nil,
    count_uBlock, count_vBlock (by omega : 1 <= 1)]
  have h14 : 1 <= k - 4 := by omega
  simp only [h14, ite_true]
  have hfixed :
      (if 0 = x then 1 else 0) +
      ((if 1 <= x /\ x <= k - 4 then 1 else 0) + (if 1 - 1 <= x /\ x <= k - 4 - 1 then 1 else 0)) +
      ((if k - 3 = x then 1 else 0) + ((if k - 1 = x then 1 else 0) +
        ((if k - 4 = x then 1 else 0) + ((if k - 2 = x then 1 else 0) + 0)))) =
      if x = 0 then 2 else if x <= k - 5 then 2 else if x = k - 4 then 2 else if x < k then 1 else 0 := by
    repeat (first | omega | split)
  have hu : (if 3 <= x /\ x <= i - 1 then 1 else 0) = if 3 <= x /\ x + 1 <= i then 1 else 0 := by
    repeat (first | omega | split)
  omega

/-- Clean helper evaluating the Parikh count of `x` in the right half of `s_i` (`3 <= i < k`). -/
private theorem count_si_right {k i x : Nat} (hk : 8 <= k) (hi3 : 3 <= i) (hik : i < k) :
    count x (uBlock i (k - 2) ++ [0, k - 1] ++ uBlock 1 (k - 4) ++ [1, 3, 0, 2] ++ vBlock 4 i) =
      (if i = x then 1 else 0) +
      (if x = 0 then 2 else if x <= k - 5 then 2 else if x = k - 4 then 2 else if x < k then 1 else 0) +
      (if 3 <= x /\ x + 1 <= i then 1 else 0) := by
  simp only [count_append, count_cons, count_nil,
    count_uBlock, count_vBlock (by omega : 1 <= 4)]
  have hmid :
      ((if 0 = x then 1 else 0) + ((if k - 1 = x then 1 else 0) + 0)) +
      (if 1 <= x /\ x <= k - 4 then 1 else 0) +
      ((if 1 = x then 1 else 0) + ((if 3 = x then 1 else 0) +
        ((if 0 = x then 1 else 0) + ((if 2 = x then 1 else 0) + 0)))) =
      if x = 0 then 2 else if x <= 3 then 2 else if x <= k - 4 then 1 else if x = k - 1 then 1 else 0 := by
    repeat (first | omega | split)
  have hrem :
      (if i <= x /\ x <= k - 2 then 1 else 0) +
      (if 4 <= i then (if 4 <= x /\ x <= i then 1 else 0) + (if 4 - 1 <= x /\ x <= i - 1 then 1 else 0) else 0) =
      (if x = 3 then 1 else if 4 <= x /\ x <= k - 2 then 1 else 0) +
      (if i = x /\ 4 <= x then 1 else 0) +
      (if 4 <= x /\ x + 1 <= i then 1 else 0) := by
    repeat (first | omega | split)
  have hcombine :
      (if x = 0 then 2 else if x <= 3 then 2 else if x <= k - 4 then 1 else if x = k - 1 then 1 else 0) +
      ((if x = 3 then 1 else if 4 <= x /\ x <= k - 2 then 1 else 0) +
        (if i = x /\ 4 <= x then 1 else 0) +
        (if 4 <= x /\ x + 1 <= i then 1 else 0)) =
      (if i = x then 1 else 0) +
      (if x = 0 then 2 else if x <= k - 5 then 2 else if x = k - 4 then 2 else if x < k then 1 else 0) +
      (if 3 <= x /\ x + 1 <= i then 1 else 0) := by
    repeat (first | omega | split)
  omega

/-- Lemma 2.2 (Part 1): for all `k >= 8`, `bullockXk k` is left-maximal over `Sigma_k` (p. 3). -/
theorem bullockXk_leftMaximal {k : Nat} (hk : 8 <= k) : IsLeftMaximal k (bullockXk k) := by
  refine And.intro (bullockXk_wordOver hk) (fun i hi => ?_)
  by_cases hi0 : i = 0
  . subst hi0
    cases bullockXk_prefix_01021 hk with
    | intro rest hrest =>
        refine Exists.intro [0] (Exists.intro ([1, 0, 2, 1] ++ rest) (And.intro ?_ ?_))
        . rw [hrest]; simp
        . exact Exists.intro [0] (Exists.intro [0] (And.intro rfl (sameParikh_refl [0])))
  . by_cases hi1 : i = 1
    . subst hi1
      cases bullockXk_prefix_01021 hk with
      | intro rest hrest =>
          refine Exists.intro [0, 1, 0] (Exists.intro ([2, 1] ++ rest) (And.intro ?_ ?_))
          . rw [hrest]; simp
          . exact Exists.intro [1, 0] (Exists.intro [1, 0] (And.intro rfl (sameParikh_refl [1, 0])))
    . by_cases hi2 : i = 2
      . subst hi2
        cases bullockXk_prefix_01021 hk with
        | intro rest hrest =>
            refine Exists.intro [0, 1, 0, 2, 1] (Exists.intro rest (And.intro hrest ?_))
            exact Exists.intro [2, 0, 1] (Exists.intro [0, 2, 1]
              (And.intro rfl (fun x => by simp [count]; omega)))
      . have hi3 : 3 <= i := by omega
        let leftH := [i, 0] ++ vBlock 1 (k - 4) ++ [k - 3, k - 1, k - 4, k - 2] ++ uBlock 3 (i - 1)
        let rightH := uBlock i (k - 2) ++ [0, k - 1] ++ uBlock 1 (k - 4) ++ [1, 3, 0, 2] ++ vBlock 4 i
        let p := [0] ++ vBlock 1 (k - 4) ++ [k - 3, k - 1, k - 4, k - 2] ++ uBlock 3 (i - 1) ++ rightH
        let q := vBlock (i + 1) (k - 1) ++ [k - 1]
        refine Exists.intro p (Exists.intro q (And.intro ?_ ?_))
        . have hu : uBlock 3 (i - 1) ++ uBlock i (k - 2) = uBlock 3 (k - 2) := by
            have hsp := uBlock_split_at (a := 3) (b := k - 2) (c := i - 1) (by omega) (by omega)
            have hi_eq : i - 1 + 1 = i := by omega
            rw [hi_eq] at hsp
            exact hsp
          have hv : vBlock 4 i ++ vBlock (i + 1) (k - 1) = vBlock 4 (k - 1) :=
            vBlock_split_at (a := 4) (b := k - 1) (c := i) (by omega) (by omega)
          simp only [bullockXk, bullockXkPrefix1302, p, q, rightH]
          rw [<- hu, <- hv]
          simp [List.append_assoc]
        . refine Exists.intro leftH (Exists.intro rightH (And.intro ?_ ?_))
          . simp [p, leftH, List.append_assoc]
          . intro x
            rw [count_si_left hk hi3, count_si_right hk hi3 hi]

/-- By reflection symmetry, `bullockXk k` is right-maximal over `Sigma_k` for all `k >= 8`. -/
theorem bullockXk_rightMaximal {k : Nat} (hk : 8 <= k) : IsRightMaximal k (bullockXk k) := by
  rw [isRightMaximal_iff_reverse, bullockXk_rev_eq_map_flip hk]
  exact isLeftMaximal_map_permOn (permOn_flip k) (bullockXk_leftMaximal hk)

/-! ### Section 4: Projection `yProj`, Odd-Parity Refutation, Lemma 2.2, and Theorem 2.1 -/

/-- Extremal alphabet filter selecting the first three and last three letters of `Sigma_k`. -/
def isExtremal (k x : Nat) : Bool :=
  decide (x <= 2 \/ k - 3 <= x)

/-- Canonical encoding of `{0, 1, 2, k - 3, k - 2, k - 1}` into `{0, 1, 2, 3, 4, 5}`. -/
def projChar (k x : Nat) : Nat :=
  if x <= 2 then x
  else if x = k - 3 then 3
  else if x = k - 2 then 4
  else 5

/-- Projection of a word over `Sigma_k` onto the 6 extremal letters. -/
def projWord (k : Nat) (w : List Nat) : List Nat :=
  (w.filter (isExtremal k)).map (projChar k)

/-- Constant length-24 extremal projection word `y` (Section 2, p. 4; `bar2=3, bar1=4, bar0=5`). -/
def yProj : List Nat :=
  [0, 1, 0, 2, 1, 2, 3, 5, 4, 3, 4, 0, 5, 1, 2, 1, 0, 2, 3, 4, 3, 5, 4, 5]

/-- `projWord` distributes over concatenation. -/
theorem projWord_append (k : Nat) (u v : List Nat) :
    projWord k (u ++ v) = projWord k u ++ projWord k v := by
  simp [projWord, List.filter_append, List.map_append]

/-- `projWord` preserves abelian squares. -/
theorem projWord_isAbelianSquare (k : Nat) {w : List Nat} (h : IsAbelianSquare w) :
    IsAbelianSquare (projWord k w) :=
  isAbelianSquare_map (projChar k) (isAbelianSquare_filter (isExtremal k) h)

/-- Helper: `uBlock 3 (k - 2) = uBlock 3 (k - 4) ++ [k - 3, k - 2]` for `k >= 8`. -/
private theorem uBlock_3_k2_split {k : Nat} (hk : 8 <= k) :
    uBlock 3 (k - 2) = uBlock 3 (k - 4) ++ [k - 3, k - 2] := by
  have hsp := uBlock_split_at (a := 3) (b := k - 2) (c := k - 4) (by omega) (by omega)
  have htail : uBlock (k - 4 + 1) (k - 2) = [k - 3, k - 2] := by
    have ha : k - 4 + 1 = k - 3 := by omega
    have hle : k - 3 <= k - 2 := by omega
    have hlen : k - 2 - (k - 3) + 1 = 2 := by omega
    have h1 : k - 3 + 1 = k - 2 := by omega
    rw [uBlock, ha]
    simp only [hle, ite_true]
    rw [hlen]
    simp [uRange, h1]
  rw [htail] at hsp
  exact hsp.symm

/-- `projWord k (bullockXkPrefix1302 k)` equals the first 18 letters of `yProj` for all `k >= 8`. -/
theorem projWord_bullockXkPrefix1302 {k : Nat} (hk : 8 <= k) :
    projWord k (bullockXkPrefix1302 k) = yProj.take 18 := by
  have hv1 : vBlock 1 (k - 4) = [1, 0, 2, 1, 3, 2] ++ vBlock 4 (k - 4) := by
    have hsp := vBlock_split_at (a := 1) (b := k - 4) (c := 3) (by omega) (by omega)
    have hv13 : vBlock 1 3 = [1, 0, 2, 1, 3, 2] := rfl
    rw [hv13] at hsp
    exact hsp.symm
  have hu3 := uBlock_3_k2_split hk
  have hu1 : uBlock 1 (k - 4) = [1, 2] ++ uBlock 3 (k - 4) := by
    have hsp := uBlock_split_at (a := 1) (b := k - 4) (c := 2) (by omega) (by omega)
    have h12 : uBlock 1 2 = [1, 2] := rfl
    rw [h12] at hsp
    exact hsp.symm
  have hfe_v : (vBlock 4 (k - 4)).filter (isExtremal k) = [] :=
    vBlock_filter_empty (by omega) (fun x h1 h2 => by
      simp only [isExtremal]; exact decide_eq_false (by omega))
  have hfe_u : (uBlock 3 (k - 4)).filter (isExtremal k) = [] :=
    uBlock_filter_empty (fun x h1 h2 => by
      simp only [isExtremal]; exact decide_eq_false (by omega))
  have hm_v : projWord k (vBlock 4 (k - 4)) = [] := by simp [projWord, hfe_v]
  have hm_u : projWord k (uBlock 3 (k - 4)) = [] := by simp [projWord, hfe_u]
  simp only [bullockXkPrefix1302]
  rw [hv1, hu3, hu1]
  repeat rw [projWord_append]
  rw [hm_v, hm_u]
  have e0 : isExtremal k 0 = true := decide_eq_true (by omega)
  have e1 : isExtremal k 1 = true := decide_eq_true (by omega)
  have e2 : isExtremal k 2 = true := decide_eq_true (by omega)
  have e3 : isExtremal k 3 = false := decide_eq_false (by omega)
  have ek4 : isExtremal k (k - 4) = false := decide_eq_false (by omega)
  have ek3 : isExtremal k (k - 3) = true := decide_eq_true (by omega)
  have ek2 : isExtremal k (k - 2) = true := decide_eq_true (by omega)
  have ek1 : isExtremal k (k - 1) = true := decide_eq_true (by omega)
  have p0 : projChar k 0 = 0 := rfl
  have p1 : projChar k 1 = 1 := rfl
  have p2 : projChar k 2 = 2 := rfl
  have pk3 : projChar k (k - 3) = 3 := by
    have h1 : Not (k - 3 <= 2) := by omega
    simp [projChar, h1]
  have pk2 : projChar k (k - 2) = 4 := by
    have h1 : Not (k - 2 <= 2) := by omega
    have h2 : Not (k - 2 = k - 3) := by omega
    simp [projChar, h1, h2]
  have pk1 : projChar k (k - 1) = 5 := by
    have h1 : Not (k - 1 <= 2) := by omega
    have h2 : Not (k - 1 = k - 3) := by omega
    have h3 : Not (k - 1 = k - 2) := by omega
    simp [projChar, h1, h2, h3]
  simp [projWord, yProj, e0, e1, e2, e3, ek4, ek3, ek2, ek1, p0, p1, p2, pk3, pk2, pk1]

/-- Decomposition of the tail `vBlock 4 (k - 1) ++ [k - 1]` into `vBlock 4 (k - 4)` plus 7 letters. -/
theorem vBlock_tail_split {k : Nat} (hk : 8 <= k) :
    vBlock 4 (k - 1) ++ [k - 1] =
      vBlock 4 (k - 4) ++ [k - 3, k - 4, k - 2, k - 3, k - 1, k - 2, k - 1] := by
  have hsp := vBlock_split_at (a := 4) (b := k - 1) (c := k - 4) (by omega) (by omega)
  have htail : vBlock (k - 4 + 1) (k - 1) = [k - 3, k - 4, k - 2, k - 3, k - 1, k - 2] := by
    have ha : k - 4 + 1 = k - 3 := by omega
    have hle : k - 3 <= k - 1 := by omega
    have hlen : k - 1 - (k - 3) + 1 = 3 := by omega
    have h1 : k - 3 - 1 = k - 4 := by omega
    have h2 : k - 3 + 1 = k - 2 := by omega
    have h3 : k - 2 - 1 = k - 3 := by omega
    have h4 : k - 2 + 1 = k - 1 := by omega
    have h5 : k - 1 - 1 = k - 2 := by omega
    rw [vBlock, ha]
    simp only [hle, ite_true]
    rw [hlen]
    simp [vRange, h1, h2, h3, h4, h5]
  rw [htail] at hsp
  rw [<- hsp, List.append_assoc]
  rfl

/-- For all `k >= 8`, `projWord k (bullockXk k) = yProj` (Section 2, p. 4). -/
theorem projWord_bullockXk {k : Nat} (hk : 8 <= k) :
    projWord k (bullockXk k) = yProj := by
  have hts := vBlock_tail_split hk
  have hfe_v : (vBlock 4 (k - 4)).filter (isExtremal k) = [] :=
    vBlock_filter_empty (by omega) (fun x h1 h2 => by
      simp only [isExtremal]; exact decide_eq_false (by omega))
  have hm_v : projWord k (vBlock 4 (k - 4)) = [] := by simp [projWord, hfe_v]
  have htail_proj :
      projWord k [k - 3, k - 4, k - 2, k - 3, k - 1, k - 2, k - 1] = [3, 4, 3, 5, 4, 5] := by
    have ek4 : isExtremal k (k - 4) = false := decide_eq_false (by omega)
    have ek3 : isExtremal k (k - 3) = true := decide_eq_true (by omega)
    have ek2 : isExtremal k (k - 2) = true := decide_eq_true (by omega)
    have ek1 : isExtremal k (k - 1) = true := decide_eq_true (by omega)
    have pk3 : projChar k (k - 3) = 3 := by
      have h1 : Not (k - 3 <= 2) := by omega
      simp [projChar, h1]
    have pk2 : projChar k (k - 2) = 4 := by
      have h1 : Not (k - 2 <= 2) := by omega
      have h2 : Not (k - 2 = k - 3) := by omega
      simp [projChar, h1, h2]
    have pk1 : projChar k (k - 1) = 5 := by
      have h1 : Not (k - 1 <= 2) := by omega
      have h2 : Not (k - 1 = k - 3) := by omega
      have h3 : Not (k - 1 = k - 2) := by omega
      simp [projChar, h1, h2, h3]
    simp [projWord, ek4, ek3, ek2, ek1, pk3, pk2, pk1]
  have hx : bullockXk k = bullockXkPrefix1302 k ++
      (vBlock 4 (k - 4) ++ [k - 3, k - 4, k - 2, k - 3, k - 1, k - 2, k - 1]) := by
    simp only [bullockXk, List.append_assoc, hts]
  rw [hx, projWord_append, projWord_append, projWord_bullockXkPrefix1302 hk, hm_v, htail_proj]
  rfl

/-- Decidable check that the only nonempty abelian squares in `yProj` are `(0, 18)` and `(6, 24)`. -/
def yProjOnlyTwoSquaresBool : Bool :=
  (List.range yProj.length).all fun i =>
    (List.range ((yProj.length - i) / 2)).all fun d =>
      let h := d + 1
      let okPair := (i == 0 && h == 9) || (i == 6 && h == 9)
      okPair || !(sameParikhOverBool 6 ((yProj.drop i).take h) ((yProj.drop (i + h)).take h))

/-- Kernel-checked classification of all nonempty abelian squares in `yProj` (Section 2, p. 4). -/
theorem yProj_only_two_squares {p s q : List Nat}
    (heq : yProj = p ++ s ++ q) (hsq : IsAbelianSquare s) (hne : Not (s = [])) :
    (p.length = 0 /\ s.length = 18) \/ (p.length = 6 /\ s.length = 18) := by
  have hb : yProjOnlyTwoSquaresBool = true := by decide
  have hyw : WordOver 6 yProj := wordOverBool_sound (by decide)
  cases hsq with
  | intro u hu =>
    cases hu with
    | intro v hv =>
        have hs_eq := hv.1
        have hpar := hv.2
        subst hs_eq
        have hulen : u.length = v.length := sameParikh_length hpar
        cases u with
        | nil =>
            cases v with
            | nil => exact absurd rfl hne
            | cons _ _ => simp at hulen
        | cons a u' =>
            let h := (a :: u').length
            have hi : p.length < yProj.length := by
              rw [heq]; simp only [List.length_append, List.length_cons]; omega
            have hd : h - 1 < (yProj.length - p.length) / 2 := by
              rw [heq]; simp only [h, List.length_append, List.length_cons] at hulen |-; omega
            have hchk1 := List.all_eq_true.mp hb p.length (List.mem_range.mpr hi)
            have hchk2 := List.all_eq_true.mp hchk1 (h - 1) (List.mem_range.mpr hd)
            have hh : h - 1 + 1 = (a :: u').length := by simp only [h, List.length_cons]; omega
            have hsub1 : (yProj.drop p.length).take (h - 1 + 1) = a :: u' := by
              rw [hh, heq, List.append_assoc, List.drop_left, List.append_assoc, List.take_left]
            have hsub2 : (yProj.drop (p.length + (h - 1 + 1))).take (h - 1 + 1) = v := by
              rw [hh, heq]
              have heq2 : p ++ (a :: u' ++ v) ++ q = (p ++ (a :: u')) ++ (v ++ q) := by
                simp [List.append_assoc]
              rw [heq2]
              have hplen : p.length + (a :: u').length = (p ++ (a :: u')).length := by simp
              rw [hplen, List.drop_left, hulen, List.take_left]
            have huw : WordOver 6 (a :: u') := by
              rw [heq] at hyw
              exact (wordOver_append.mp (wordOver_append.mp (wordOver_append.mp hyw).1).2).1
            have hvw : WordOver 6 v := by
              rw [heq] at hyw
              exact (wordOver_append.mp (wordOver_append.mp (wordOver_append.mp hyw).1).2).2
            have htrue : sameParikhOverBool 6 (a :: u') v = true :=
              (sameParikhOverBool_iff huw hvw).mpr hpar
            simp only [hsub1, hsub2, htrue, Bool.not_true, Bool.or_false] at hchk2
            cases (Bool.or_eq_true ..).mp hchk2 with
            | inl h0 =>
                have ha0 := (Bool.and_eq_true ..).mp h0
                have hp0 : p.length = 0 := eq_of_beq ha0.1
                have hh9 : h - 1 + 1 = 9 := eq_of_beq ha0.2
                exact Or.inl (And.intro hp0 (by simp only [List.length_append, <- hulen]; omega))
            | inr h6 =>
                have ha6 := (Bool.and_eq_true ..).mp h6
                have hp6 : p.length = 6 := eq_of_beq ha6.1
                have hh9 : h - 1 + 1 = 9 := eq_of_beq ha6.2
                exact Or.inr (And.intro hp6 (by simp only [List.length_append, <- hulen]; omega))

/-- Separator lemma: if `s.filter P = []` and `P x = true`, any occurrence of `s` in
    `a ++ [x] ++ b` lies entirely inside `a` or entirely inside `b`. -/
theorem subword_filter_empty_sep {P : Nat -> Bool} {a b p s q : List Nat} {x : Nat}
    (hx : P x = true) (h : a ++ [x] ++ b = p ++ s ++ q) (hs : s.filter P = []) :
    (exists p' q', a = p' ++ s ++ q') \/ (exists p' q', b = p' ++ s ++ q') := by
  by_cases hleft : p.length + s.length <= a.length
  . left
    refine Exists.intro p (Exists.intro (a.drop (p.length + s.length)) ?_)
    have htake := congrArg (List.take a.length) h
    have h1 : (a ++ [x] ++ b).take a.length = a := by simp [List.append_assoc]
    rw [h1] at htake
    have h2 : (p ++ s ++ q).take (p.length + s.length) = p ++ s := by
      have hl : (p ++ s).length = p.length + s.length := List.length_append
      rw [<- hl, List.take_left]
    have h3 : a.take (p.length + s.length) = p ++ s := by
      rw [htake, List.take_take, Nat.min_eq_left hleft, h2]
    conv => lhs; rw [<- List.take_append_drop (p.length + s.length) a]
    rw [h3, List.append_assoc]
  . by_cases hright : a.length + 1 <= p.length
    . right
      refine Exists.intro (p.drop (a.length + 1)) (Exists.intro q ?_)
      have hdrop := congrArg (List.drop (a.length + 1)) h
      have h1 : (a ++ [x] ++ b).drop (a.length + 1) = b := by
        have hl : (a ++ [x]).length = a.length + 1 := by simp
        rw [<- hl, List.drop_left]
      rw [h1, List.append_assoc, List.drop_append_of_le_length hright, <- List.append_assoc] at hdrop
      exact hdrop
    . exfalso
      have hlt1 : p.length <= a.length := by omega
      have hlt2 : a.length - p.length < s.length := by omega
      have hget : (a ++ [x] ++ b)[a.length]? = some x := by simp
      rw [h, List.append_assoc, List.getElem?_append_right hlt1, List.getElem?_append_left hlt2] at hget
      have hmem : List.Mem x s := List.mem_of_getElem? hget
      have hfmem : List.Mem x (s.filter P) := List.mem_filter.mpr (And.intro hmem hx)
      rw [hs] at hfmem
      cases hfmem

/-- Helper eliminating an abelian square-free prefix before an extremal separator. -/
private theorem subword_sep_elim {P : Nat -> Bool} {a b s : List Nat} {x : Nat}
    (hx : P x = true) (hs : s.filter P = []) (ha : IsAbelianSquareFree a) (hsq : IsAbelianSquare s)
    (h : exists p q, a ++ [x] ++ b = p ++ s ++ q) :
    s = [] \/ exists p' q', b = p' ++ s ++ q' := by
  cases h with
  | intro p hp =>
    cases hp with
    | intro q hq =>
      cases subword_filter_empty_sep hx hq hs with
      | inl hL =>
        cases hL with
        | intro p1 hp1 =>
          cases hp1 with
          | intro q1 hq1 => exact Or.inl (ha p1 s q1 hq1 hsq)
      | inr hR => exact Or.inr hR

/-- Case 0 of abelian square-freeness: any abelian square subword of `bullockXk k` containing no
    extremal letter `{0, 1, 2, k - 3, k - 2, k - 1}` is empty (Section 2, p. 4). -/
theorem bullockXk_no_extremal_asf {k : Nat} (hk : 8 <= k) {p s q : List Nat}
    (heq : bullockXk k = p ++ s ++ q) (hsq : IsAbelianSquare s)
    (hempty : s.filter (isExtremal k) = []) : s = [] := by
  have e0 : isExtremal k 0 = true := decide_eq_true (by omega)
  have e1 : isExtremal k 1 = true := decide_eq_true (by omega)
  have e2 : isExtremal k 2 = true := decide_eq_true (by omega)
  have ek3 : isExtremal k (k - 3) = true := decide_eq_true (by omega)
  have ek2 : isExtremal k (k - 2) = true := decide_eq_true (by omega)
  have ek1 : isExtremal k (k - 1) = true := decide_eq_true (by omega)
  have hu3 := uBlock_3_k2_split hk
  have hu1 : uBlock 1 (k - 4) = [1, 2] ++ uBlock 3 (k - 4) := by
    have hsp := uBlock_split_at (a := 1) (b := k - 4) (c := 2) (by omega) (by omega)
    have h12 : uBlock 1 2 = [1, 2] := rfl
    rw [h12] at hsp; exact hsp.symm
  have hasf_nil : IsAbelianSquareFree [] := fun p' s' q' h' _ => by
    cases p' <;> cases s' <;> simp at h' |-
  have hasf_sing (a : Nat) : IsAbelianSquareFree [a] :=
    isAbelianSquareFree_of_count_le_one (fun x => by simp only [count_singleton]; split <;> omega)
  have h1 : exists p0 q0, (0 :: vBlock 1 (k - 4)) ++ [k - 3] ++
      ([k - 1, k - 4, k - 2] ++ uBlock 3 (k - 2) ++ [0, k - 1] ++ uBlock 1 (k - 4) ++
        [1, 3, 0, 2] ++ vBlock 4 (k - 1) ++ [k - 1]) = p0 ++ s ++ q0 :=
    Exists.intro p (Exists.intro q (by rw [<- heq]; simp [bullockXk, bullockXkPrefix1302, List.append_assoc]))
  rcases subword_sep_elim ek3 hempty (zeroVBlock_asf (k - 4)) hsq h1 with rfl | h2
  . rfl
  have h2' : exists p1 q1, [] ++ [k - 1] ++
      ([k - 4, k - 2] ++ uBlock 3 (k - 2) ++ [0, k - 1] ++ uBlock 1 (k - 4) ++
        [1, 3, 0, 2] ++ vBlock 4 (k - 1) ++ [k - 1]) = p1 ++ s ++ q1 := by
    simpa [List.append_assoc] using h2
  rcases subword_sep_elim ek1 hempty hasf_nil hsq h2' with rfl | h3
  . rfl
  have h3' : exists p2 q2, [k - 4] ++ [k - 2] ++
      (uBlock 3 (k - 4) ++ [k - 3] ++ ([k - 2, 0, k - 1, 1, 2] ++ uBlock 3 (k - 4) ++
        [1, 3, 0, 2] ++ vBlock 4 (k - 1) ++ [k - 1])) = p2 ++ s ++ q2 := by
    rw [hu3, hu1] at h3; simpa [List.append_assoc] using h3
  rcases subword_sep_elim ek2 hempty (hasf_sing (k - 4)) hsq h3' with rfl | h4
  . rfl
  rcases subword_sep_elim ek3 hempty (uBlock_asf 3 (k - 4)) hsq h4 with rfl | h5
  . rfl
  have h5' : exists p4 q4, [k - 2, 0, k - 1, 1] ++ [2] ++
      (uBlock 3 (k - 4) ++ [1] ++ ([3, 0, 2] ++ vBlock 4 (k - 1) ++ [k - 1])) = p4 ++ s ++ q4 := by
    simpa [List.append_assoc] using h5
  have hasf_ext4 : forall p5 q5, [k - 2, 0, k - 1, 1] = p5 ++ s ++ q5 -> s = [] := by
    intro p5 q5 hq5
    cases s with
    | nil => rfl
    | cons a s' =>
        exfalso
        have hmem : List.Mem a [k - 2, 0, k - 1, 1] := by
          rw [hq5]; exact List.mem_append_left q5 (List.mem_append_right p5 (List.Mem.head s'))
        have hae : isExtremal k a = true := by
          cases hmem with
          | head => exact ek2
          | tail _ hm1 => cases hm1 with
            | head => exact e0
            | tail _ hm2 => cases hm2 with
              | head => exact ek1
              | tail _ hm3 => cases hm3 with
                | head => exact e1
                | tail _ hm4 => cases hm4
        simp [hae] at hempty
  have h6 : s = [] \/ exists p5 q5,
      uBlock 3 (k - 4) ++ [1] ++ ([3, 0, 2] ++ vBlock 4 (k - 1) ++ [k - 1]) = p5 ++ s ++ q5 := by
    cases h5' with
    | intro p4 hp4 =>
      cases hp4 with
      | intro q4 hq4 =>
        cases subword_filter_empty_sep e2 hq4 hempty with
        | inl hL =>
          cases hL with
          | intro p5 hp5 => cases hp5 with | intro q5 hq5 => exact Or.inl (hasf_ext4 p5 q5 hq5)
        | inr hR => exact Or.inr hR
  rcases h6 with rfl | h6'
  . rfl
  rcases subword_sep_elim e1 hempty (uBlock_asf 3 (k - 4)) hsq h6' with rfl | h7
  . rfl
  have h7' : exists p6 q6, [3] ++ [0] ++ ([2] ++ vBlock 4 (k - 1) ++ [k - 1]) = p6 ++ s ++ q6 := by
    simpa [List.append_assoc] using h7
  rcases subword_sep_elim e0 hempty (hasf_sing 3) hsq h7' with rfl | h8
  . rfl
  have h8' : exists p7 q7, [] ++ [2] ++ (vBlock 4 (k - 1) ++ [k - 1]) = p7 ++ s ++ q7 := by
    simpa using h8
  rcases subword_sep_elim e2 hempty hasf_nil hsq h8' with rfl | h9
  . rfl
  have h9' : exists p8 q8, vBlock 4 (k - 1) ++ [k - 1] ++ [] = p8 ++ s ++ q8 := by
    simpa using h9
  rcases subword_sep_elim ek1 hempty (vBlock_asf (by omega) (k - 1)) hsq h9' with rfl | h10
  . rfl
  cases h10 with
  | intro p9 hp9 =>
    cases hp9 with
    | intro q9 hq9 => exact hasf_nil p9 s q9 hq9 hsq

/-- Exact count of middle letters `t in {3, ..., k - 4}` in `bullockXkPrefix1302 k`:
    `5` for `t = 3`, and `4` for `4 <= t <= k - 4`. -/
theorem count_bullockXkPrefix1302_mid {k t : Nat} (hk : 8 <= k) (ht1 : 3 <= t) (ht2 : t <= k - 4) :
    count t (bullockXkPrefix1302 k) = if t = 3 then 5 else 4 := by
  simp only [bullockXkPrefix1302, count_append, count_cons, count_nil,
    count_uBlock, count_vBlock (by omega : 1 <= 1)]
  have h14 : 1 <= k - 4 := by omega
  simp only [h14, ite_true]
  repeat (first | omega | split)

/-- Odd-parity refutation for every prefix `bullockXkPrefix1302 k ++ P` where `P` is a prefix of
    `vBlock 4 (k - 4)`: either `count 3 = 5` (if `P = []`) or `count (listMax P) = 5` (if `P` is
    nonempty), so no such prefix is an abelian square. -/
theorem prefix1302_append_vBlock_not_square {k : Nat} (hk : 8 <= k) {P R : List Nat}
    (hv : vBlock 4 (k - 4) = P ++ R) :
    Not (IsAbelianSquare (bullockXkPrefix1302 k ++ P)) := by
  cases P with
  | nil =>
      rw [List.append_nil]
      apply not_isAbelianSquare_of_odd_count (x := 3)
      rw [count_bullockXkPrefix1302_mid hk (by omega) (by omega)]
      simp
  | cons a P' =>
      have ha4 : a = 4 := by
        have h4 : 4 <= k - 4 := by omega
        have hlen : k - 4 - 4 + 1 = (k - 8) + 1 := by omega
        rw [vBlock] at hv
        simp only [h4, ite_true] at hv
        rw [hlen] at hv
        simp only [vRange, List.cons_append] at hv
        exact (List.cons.inj hv).1.symm
      have hge4 : 4 <= listMax (a :: P') := by
        rw [<- ha4]
        exact le_listMax (List.Mem.head P')
      have hmemV : List.Mem (listMax (a :: P')) (vBlock 4 (k - 4)) := by
        rw [hv]
        exact List.mem_append_left R (listMax_mem (by intro h; cases h))
      have hle_k4 : listMax (a :: P') <= k - 4 := by
        have hpos := (count_pos_iff_mem _ _).mpr hmemV
        rw [count_vBlock (by omega : 1 <= 4)] at hpos
        have h4 : 4 <= k - 4 := by omega
        simp only [h4, ite_true] at hpos
        split at hpos <;> split at hpos <;> omega
      have hcntP : count (listMax (a :: P')) (a :: P') = 1 := by
        have hv' : vRange 4 (k - 4 - 4 + 1) = [] ++ (a :: P') ++ R := by
          have h4 : 4 <= k - 4 := by omega
          simpa [vBlock, h4] using hv
        exact subword_max_count_eq_one
          (fun i j hij hj heq' => vRange_between_gt (by omega) hij hj heq') hv' (by intro h; cases h)
      apply not_isAbelianSquare_of_odd_count (x := listMax (a :: P'))
      rw [count_append, count_bullockXkPrefix1302_mid hk (by omega) hle_k4, hcntP]
      have hne3 : Not (listMax (a :: P') = 3) := by omega
      simp [hne3]

/-- Case 1 of abelian square-freeness: no abelian square subword of `bullockXk k` projects to
    `yProj[0..18)`. -/
theorem bullockXk_proj_0_18_not_square {k : Nat} (hk : 8 <= k) {p s q : List Nat}
    (heq : bullockXk k = p ++ s ++ q) (hsq : IsAbelianSquare s)
    (hp0 : (projWord k p).length = 0) (hs18 : (projWord k s).length = 18) : False := by
  have e0 : isExtremal k 0 = true := decide_eq_true (by omega)
  have e2 : isExtremal k 2 = true := decide_eq_true (by omega)
  have ek3 : isExtremal k (k - 3) = true := decide_eq_true (by omega)
  have hp_nil : p = [] := by
    cases p with
    | nil => rfl
    | cons a p' =>
        exfalso
        have ha0 : a = 0 := by
          simp only [bullockXk, bullockXkPrefix1302, List.cons_append, List.nil_append] at heq
          exact (List.cons.inj heq).1.symm
        subst ha0
        simp [projWord, e0] at hp0
  subst hp_nil
  simp only [List.nil_append] at heq
  let pre := bullockXkPrefix1302 k
  let mid := vBlock 4 (k - 4)
  let tail7 := [k - 3, k - 4, k - 2, k - 3, k - 1, k - 2, k - 1]
  have hx : bullockXk k = pre ++ mid ++ tail7 := by
    simp only [bullockXk, pre, mid, tail7, List.append_assoc, vBlock_tail_split hk]
  have hpre_proj : (projWord k pre).length = 18 := by
    rw [projWord_bullockXkPrefix1302 hk]; rfl
  have hmid_proj : projWord k mid = [] := by
    have hf := vBlock_filter_empty (p := isExtremal k) (a := 4) (b := k - 4) (by omega)
      (fun x h1 h2 => by simp only [isExtremal]; exact decide_eq_false (by omega))
    simp [projWord, mid, hf]
  have hge_pre : pre.length <= s.length := by
    by_cases hlt : s.length < pre.length
    . exfalso
      have hsplit : pre = s ++ pre.drop s.length := by
        have ht := congrArg (List.take s.length) (hx.symm.trans heq)
        have h1 : (pre ++ mid ++ tail7).take s.length = pre.take s.length := by
          rw [List.append_assoc, List.take_append_of_le_length (Nat.le_of_lt hlt)]
        rw [h1, List.take_left] at ht
        conv => lhs; rw [<- List.take_append_drop s.length pre]
        rw [ht]
      have hlast2 : List.Mem 2 (pre.drop s.length) := by
        have hpre_last : exists pre', pre = pre' ++ [2] :=
          Exists.intro ([0] ++ vBlock 1 (k - 4) ++ [k - 3, k - 1, k - 4, k - 2] ++
            uBlock 3 (k - 2) ++ [0, k - 1] ++ uBlock 1 (k - 4) ++ [1, 3, 0])
            (by simp [pre, bullockXkPrefix1302, List.append_assoc])
        cases hpre_last with
        | intro pre' hpre' =>
            have hpre_pos : 1 <= pre.length := by rw [hpre']; simp
            have hpre_lt : pre.length - 1 < pre.length := by omega
            have hget : pre[pre.length - 1]'hpre_lt = 2 := by
              have hlen : pre.length - 1 = pre'.length := by rw [hpre']; simp
              have hopt : pre[pre'.length]? = some 2 := by rw [hpre']; simp
              rw [<- hlen, List.getElem?_eq_getElem hpre_lt] at hopt
              exact Option.some.inj hopt
            have hidx : pre.length - 1 - s.length < (pre.drop s.length).length := by simp; omega
            have hmem := List.getElem_mem hidx
            have heq_g : (pre.drop s.length)[pre.length - 1 - s.length]'hidx = 2 := by
              rw [List.getElem_drop]
              have hadd : s.length + (pre.length - 1 - s.length) = pre.length - 1 := by omega
              simp only [hadd, hget]
            rw [heq_g] at hmem
            exact hmem
      have hpos : 1 <= (projWord k (pre.drop s.length)).length := by
        have hf : List.Mem 2 ((pre.drop s.length).filter (isExtremal k)) :=
          List.mem_filter.mpr (And.intro hlast2 e2)
        have hm : List.Mem (projChar k 2) (projWord k (pre.drop s.length)) :=
          List.mem_map.mpr (Exists.intro 2 (And.intro hf rfl))
        cases hc : projWord k (pre.drop s.length) with
        | nil => rw [hc] at hm; cases hm
        | cons _ _ => simp
      have hsum := congrArg (fun l => (projWord k l).length) hsplit
      rw [projWord_append, List.length_append, hpre_proj, hs18] at hsum
      omega
    . omega
  have hle_pm : s.length <= (pre ++ mid).length := by
    by_cases hgt : (pre ++ mid).length < s.length
    . exfalso
      have hsplit : s = (pre ++ mid) ++ s.drop (pre ++ mid).length := by
        have ht := congrArg (List.take (pre ++ mid).length) (hx.symm.trans heq)
        rw [List.take_left, List.take_append_of_le_length (Nat.le_of_lt hgt)] at ht
        conv => lhs; rw [<- List.take_append_drop (pre ++ mid).length s]
        rw [<- ht]
      have hhd : exists r, s.drop (pre ++ mid).length = (k - 3) :: r := by
        have hd := congrArg (List.drop (pre ++ mid).length) (hx.symm.trans heq)
        rw [List.drop_left, List.drop_append_of_le_length (Nat.le_of_lt hgt)] at hd
        cases hsd : s.drop (pre ++ mid).length with
        | nil =>
            have hl := congrArg List.length hsd
            simp only [List.length_drop, List.length_nil] at hl
            omega
        | cons b r =>
            rw [hsd, List.cons_append] at hd
            simp only [tail7] at hd
            have hb : b = k - 3 := (List.cons.inj hd).1.symm
            subst hb
            exact Exists.intro r rfl
      cases hhd with
      | intro r hr =>
          have hsum := congrArg (fun l => (projWord k l).length) hsplit
          rw [projWord_append, projWord_append, List.length_append, List.length_append,
              hpre_proj, hmid_proj, hs18, hr] at hsum
          simp [projWord, ek3] at hsum
    . omega
  let P := mid.take (s.length - pre.length)
  let R := mid.drop (s.length - pre.length)
  have hmid_eq : mid = P ++ R := (List.take_append_drop _ _).symm
  have hs_eq : s = pre ++ P := by
    have ht := congrArg (List.take s.length) (hx.symm.trans heq)
    rw [List.take_left] at ht
    have h1 : (pre ++ mid ++ tail7).take s.length = (pre ++ mid).take s.length :=
      List.take_append_of_le_length hle_pm
    rw [h1, List.take_append] at ht
    have hpre_take : pre.take s.length = pre := List.take_of_length_le hge_pre
    rw [hpre_take] at ht
    exact ht.symm
  rw [hs_eq] at hsq
  exact prefix1302_append_vBlock_not_square hk hmid_eq hsq

/-- Lemma 2.2 (Part 2): for all `k >= 8`, `bullockXk k` is abelian square-free (pp. 3-4). -/
theorem bullockXk_asf {k : Nat} (hk : 8 <= k) : IsAbelianSquareFree (bullockXk k) := by
  intro p s q heq hsq
  by_cases hne : s = []
  . exact hne
  . exfalso
    by_cases hempty : s.filter (isExtremal k) = []
    . exact hne (bullockXk_no_extremal_asf hk heq hsq hempty)
    . have hproj_ne : Not (projWord k s = []) := by
        intro hnil
        simp only [projWord, List.map_eq_nil_iff] at hnil
        exact hempty hnil
      have hproj_eq : yProj = projWord k p ++ projWord k s ++ projWord k q := by
        rw [<- projWord_bullockXk hk, heq, projWord_append, projWord_append]
      have hproj_sq : IsAbelianSquare (projWord k s) := projWord_isAbelianSquare k hsq
      cases yProj_only_two_squares hproj_eq hproj_sq hproj_ne with
      | inl hcase1 =>
          exact bullockXk_proj_0_18_not_square hk heq hsq hcase1.1 hcase1.2
      | inr hcase2 =>
          let flip := fun i => k - 1 - i
          have hrev_x : bullockXk k =
              (q.reverse.map flip) ++ (s.reverse.map flip) ++ (p.reverse.map flip) := by
            have h1 := congrArg (fun l => l.reverse.map flip) heq
            rw [bullockXk_rev_eq_map_flip hk, map_permOn_inv (permOn_flip k) (bullockXk_wordOver hk)] at h1
            simp only [List.reverse_append, List.map_append, List.append_assoc] at h1
            rw [<- List.append_assoc] at h1
            exact h1
          have hsq_rev : IsAbelianSquare (s.reverse.map flip) :=
            isAbelianSquare_map flip (isAbelianSquare_reverse hsq)
          have hq_len : (projWord k q).length = 0 := by
            have hl := congrArg List.length hproj_eq
            have hy24 : yProj.length = 24 := rfl
            rw [hy24, List.length_append, List.length_append, hcase2.1, hcase2.2] at hl
            omega
          have hfilter_len : forall u, WordOver k u ->
              (projWord k (u.reverse.map flip)).length = (projWord k u).length := by
            intro u hu
            have hcomm : forall v, WordOver k v ->
                ((v.map flip).filter (isExtremal k)).length = (v.filter (isExtremal k)).length := by
              intro v hv
              induction v with
              | nil => rfl
              | cons a v ih =>
                  have hav := wordOver_cons.mp hv
                  have hext : isExtremal k (flip a) = isExtremal k a := by
                    simp only [isExtremal, flip]
                    by_cases ha : a <= 2 \/ k - 3 <= a
                    . have hf : k - 1 - a <= 2 \/ k - 3 <= k - 1 - a := by omega
                      rw [decide_eq_true hf, decide_eq_true ha]
                    . have hf : Not (k - 1 - a <= 2 \/ k - 3 <= k - 1 - a) := by omega
                      rw [decide_eq_false hf, decide_eq_false ha]
                  simp only [List.map_cons, List.filter_cons, hext]
                  cases isExtremal k a <;> simp [ih hav.2]
            simp only [projWord, List.length_map]
            rw [hcomm u.reverse (wordOver_reverse hu), List.filter_reverse, List.length_reverse]
          have hwo_all := bullockXk_wordOver hk
          rw [heq] at hwo_all
          have hwo_q : WordOver k q := (wordOver_append.mp hwo_all).2
          have hwo_s : WordOver k s := (wordOver_append.mp (wordOver_append.mp hwo_all).1).2
          have hq0' : (projWord k (q.reverse.map flip)).length = 0 := by
            rw [hfilter_len q hwo_q, hq_len]
          have hs18' : (projWord k (s.reverse.map flip)).length = 18 := by
            rw [hfilter_len s hwo_s, hcase2.2]
          exact bullockXk_proj_0_18_not_square hk hrev_x hsq_rev hq0' hs18'

/-- Lemma 2.2 (Section 2, p. 3): for every `k >= 8`, `bullockXk k` is left-maximal and
    abelian square-free over `Sigma_k`. -/
theorem lemma2_2 {k : Nat} (hk : 8 <= k) :
    IsLeftMaximal k (bullockXk k) /\ IsAbelianSquareFree (bullockXk k) :=
  And.intro (bullockXk_leftMaximal hk) (bullockXk_asf hk)

/-- Full maximal abelian square-freeness of `bullockXk k` for all `k >= 8`. -/
theorem bullockXk_maximalASF {k : Nat} (hk : 8 <= k) : IsMaximalASF k (bullockXk k) :=
  And.intro (And.intro (bullockXk_leftMaximal hk) (bullockXk_rightMaximal hk)) (bullockXk_asf hk)

/-- Theorem 2.1 (Section 2, p. 2): for every `k >= 8`, there exists a maximal abelian square-free
    word over `Sigma_k` of length `6 * k - 12`, establishing `l(k) <= 6 * k - 12`. -/
theorem theorem2_1 {k : Nat} (hk : 8 <= k) : HasMaximalASFOfLen k (6 * k - 12) :=
  Exists.intro (bullockXk k) (And.intro (bullockXk_maximalASF hk) (bullockXk_length hk))

/-- Certified boundary controls for the extremal-projection step in Lemma 2.2:
    strict prefixes `(bullockXk 8).take 27` (`P = []`, odd `count 3 = 5`) and
    `(bullockXk 8).take 28` (`P = [4]`, odd `count 4 = 5`) both project to `yProj.take 18`
    yet fail to be abelian squares. -/
theorem lemma2_2_prefix_boundary_control :
    (projWord 8 ((bullockXk 8).take 27) = yProj.take 18 /\
      count 3 ((bullockXk 8).take 27) = 5 /\
      Not (IsAbelianSquare ((bullockXk 8).take 27))) /\
    (projWord 8 ((bullockXk 8).take 28) = yProj.take 18 /\
      count 4 ((bullockXk 8).take 28) = 5 /\
      Not (IsAbelianSquare ((bullockXk 8).take 28))) := by
  refine And.intro (And.intro (by decide) (And.intro (by decide)
    (not_isAbelianSquare_of_odd_count (x := 3) (by decide)))) ?_
  exact And.intro (by decide) (And.intro (by decide)
    (not_isAbelianSquare_of_odd_count (x := 4) (by decide)))

end Bullock04
