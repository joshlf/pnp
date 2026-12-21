/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Bullock04AbelianSquareCore

/-!
# Bullock (EJC 2004) Module 3: Lower Bound Lemmas 3.2-3.6 and Theorem 3.1

This module formalizes Section 3 (pp. 4-11) of Evan M. Bullock, *"Improved bounds on the length of
maximal abelian square-free words"*, *The Electronic Journal of Combinatorics*, Vol. 11(1),
Paper R17, pp. 1-12 (2004), `doi:10.37236/1770`.

## Contents

1. **Slices, Occurrence Indices, and Lemma 3.2 (`slice`, `indicesOf`, `lemma3_2`):**
   - Contiguous slices `slice w a b = (w.drop a).take (b - a)` with additive count, monotonicity,
     and reversal laws matching `blockW` and `hBlock`.
   - Occurrence index lists `indicesOf x w` with length-count identity, reversal reflection, and
     4-point slice extraction for `IsTypicallyConfigured`.
   - **Lemma 3.2** (pp. 4-5): deletion-amplification induction from `(A, B, C)` yielding both
     `5 * (k - B + 1) + C` and `6 * (k - A + 1) + 5 * (A - B) + C`.
2. **Lemma 3.3 and `m = 2, j = 1` Negative Control (`Lemma33Result`, `lemma3_3`, `wM2J1`):**
   - Proof of `m <= 3` via `filterLt` deletion and the permutation-invariant 4-letter Korn bound
     (`korn_at_most_three_lt_four`), incremental `hBlock` localization, elimination of
     `(m = 3, j = 1)`, `(m = 3, j = 2)`, and `(m = 2, j = 1)`, full block-length structure, and
     exact occurrence locations of `m + 1, ..., k - 1`.
   - Certified `k = 7` negative control `wM2J1` (p. 8) witnessing `m = 2, j = 1`.
3. **Claims 3.3b and 3.3c (`claim3_3b`, `claim3_3c`):**
   - Unified elimination of a single `k - 1` occurring within the last 6 letters of
     `0 w_1 ... w_{k-1}` for maximal words with `count <= 4` (`k >= 8`) or `count <= 5` (`k >= 15`).
4. **Lemma 3.4 (`A = 19`, `lemma3_4`, pp. 8-9):**
   - Prefix-monotonicity under letter deletion (`deleteLetter_prefix_mono`), uniform cap-4 transfer
     across deletions, typically configured letter accounting (`>= n - 8` in both `w` and
     `w.reverse`), incompatibility, and pigeonhole contradiction for `n >= 17`.
5. **Lemma 3.5 (`B = 8`, `lemma3_5`, pp. 9-10) and `k = 7` Sharpness Witness (`w7Sharp`):**
   - Uniform `m in {1, 2, 3}` tail length bound `w.length - L 5 <= 9`, forcing `e_tilde = []` and
     `rev(w_tilde_7)` inside `0 w_1 w_2`, contradicting `sigma(7) notin {0, 1, 2}`.
   - Kernel-checked sharpness witness `w7Sharp` (length `28`, every letter occurs `4` times).
6. **Lemma 3.6 (`C = 24`, `lemma3_6`, pp. 10-11), `k = 6` Witness (`w6Sharp`), and Theorem 3.1:**
   - Complete proof of `4 * k - 4 <= w.length` for `k >= 6`, exact `l(6) = 20`, `24 <= l(7) <= 28`,
     and **Theorem 3.1**: `6 * k <= w.length + 29` (all `k`) and `5 * k <= w.length + 11` (`k >= 7`).
-/

namespace Bullock04

/-! ### Section 1: Slices, Occurrence Indices, and Lemma 3.2 -/

/-- Contiguous subword `w[a .. b)` = `(w.drop a).take (b - a)`. -/
def slice (w : List Nat) (a b : Nat) : List Nat :=
  (w.drop a).take (b - a)

/-- `slice w 0 b = w.take b`. -/
@[simp] theorem slice_zero (w : List Nat) (b : Nat) : slice w 0 b = w.take b := by
  simp [slice]

/-- Length of `slice w a b` when `a <= b <= w.length`. -/
theorem slice_length {w : List Nat} {a b : Nat} (hab : a <= b) (hb : b <= w.length) :
    (slice w a b).length = b - a := by
  simp only [slice, List.length_take, List.length_drop]
  omega

/-- Concatenating adjacent slices `slice w a b ++ slice w b c = slice w a c`. -/
theorem slice_append {w : List Nat} {a b c : Nat} (hab : a <= b) (hbc : b <= c) :
    slice w a b ++ slice w b c = slice w a c := by
  simp only [slice]
  have h1 : c - a = (b - a) + (c - b) := by omega
  have h2 : w.drop b = (w.drop a).drop (b - a) := by
    rw [List.drop_drop]
    have ha : a + (b - a) = b := by omega
    rw [ha]
  rw [h1, List.take_add, h2]

/-- Additive count law on adjacent slices. -/
theorem count_slice_add (x : Nat) (w : List Nat) {a b c : Nat} (hab : a <= b) (hbc : b <= c) :
    count x (slice w a b) + count x (slice w b c) = count x (slice w a c) := by
  rw [<- count_append, slice_append hab hbc]

/-- Monotonicity of letter counts across nested slices. -/
theorem count_slice_mono (x : Nat) (w : List Nat) {a1 b1 a2 b2 : Nat}
    (ha : a2 <= a1) (h1 : a1 <= b1) (hb : b1 <= b2) :
    count x (slice w a1 b1) <= count x (slice w a2 b2) := by
  have hL := count_slice_add x w ha h1
  have hR := count_slice_add x w (Nat.le_trans ha h1) hb
  omega

/-- `slice w a b` has count bounded by `count x w`. -/
theorem count_slice_le_count (x : Nat) (w : List Nat) (a b : Nat) :
    count x (slice w a b) <= count x w :=
  Nat.le_trans (count_take_le x (b - a) (w.drop a)) (count_drop_le x a w)

/-- `w.drop n` equals `slice w n w.length`. -/
theorem drop_eq_slice (w : List Nat) (n : Nat) : w.drop n = slice w n w.length := by
  simp only [slice]
  have hle : (w.drop n).length <= w.length - n := by simp
  exact (List.take_of_length_le hle).symm

/-- `blockW w L (i + 1)` equals `slice w (L i) (L (i + 1))`. -/
theorem blockW_succ_eq_slice (w : List Nat) (L : Nat -> Nat) (i : Nat) :
    blockW w L (i + 1) = slice w (L i) (L (i + 1)) := rfl

/-- `hBlock w L (i + 1)` equals `slice w (halfLen L i - 1) (halfLen L (i + 1) - 1)`. -/
theorem hBlock_succ_eq_slice (w : List Nat) (L : Nat -> Nat) {i : Nat}
    (h1 : 1 <= halfLen L i) (h2 : halfLen L i <= halfLen L (i + 1)) :
    hBlock w L (i + 1) = slice w (halfLen L i - 1) (halfLen L (i + 1) - 1) := by
  simp only [hBlock, slice, Nat.add_sub_cancel]
  have hd : halfLen L (i + 1) - halfLen L i = (halfLen L (i + 1) - 1) - (halfLen L i - 1) := by omega
  rw [hd]

/-- `slice w a b` inherits `WordOver k` from `w`. -/
theorem wordOver_slice {k a b : Nat} {w : List Nat} (hw : WordOver k w) :
    WordOver k (slice w a b) :=
  wordOver_take (wordOver_drop hw)

/-- `slice w a b` on `w.take n` equals `slice w a b` when `b <= n`. -/
theorem slice_take_of_le {w : List Nat} {a b n : Nat} (hbn : b <= n) :
    slice (w.take n) a b = slice w a b := by
  simp only [slice, List.drop_take, List.take_take]
  have hm : min (b - a) (n - a) = b - a := Nat.min_eq_left (by omega)
  rw [hm]

/-- Count of `x` in `slice w a b` is positive iff some index `p` in `[a, b)` has `w[p]? = some x`. -/
theorem count_slice_pos_iff_exists_index {x a b : Nat} {w : List Nat}
    (hab : a <= b) (hb : b <= w.length) :
    1 <= count x (slice w a b) <-> exists p, a <= p /\ p < b /\ w[p]? = some x := by
  constructor
  . intro hpos
    have hmem : List.Mem x (slice w a b) := mem_of_count_pos hpos
    cases List.getElem_of_mem hmem with
    | intro idx hidx =>
      cases hidx with
      | intro hlt heq =>
          have hlen := slice_length hab hb
          have hget : w[a + idx]? = some x := by
            have h1 : (slice w a b)[idx]? = some x := by
              rw [List.getElem?_eq_getElem hlt, heq]
            simp only [slice] at h1
            rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop] at h1
            exact h1
          exact Exists.intro (a + idx) (And.intro (by omega) (And.intro (by omega) hget))
  . intro hex
    cases hex with
    | intro p hp =>
        have hlt : p - a < (slice w a b).length := by rw [slice_length hab hb]; omega
        have hget : (slice w a b)[p - a]? = some x := by
          simp only [slice]
          rw [List.getElem?_take_of_lt (by omega), List.getElem?_drop]
          have hadd : a + (p - a) = p := by omega
          rw [hadd]
          exact hp.2.2
        have hmem : List.Mem x (slice w a b) := List.mem_of_getElem? hget
        exact (count_pos_iff_mem x (slice w a b)).mpr hmem

/-- Reversal transforms `slice w a b` into `slice w.reverse (w.length - b) (w.length - a)`. -/
theorem slice_reverse {w : List Nat} {a b : Nat} (hab : a <= b) (hb : b <= w.length) :
    (slice w a b).reverse = slice w.reverse (w.length - b) (w.length - a) := by
  have h1 : w = w.take a ++ slice w a b ++ w.drop b := by
    have hs := slice_append (w := w) (Nat.zero_le a) hab
    simp only [slice_zero] at hs
    rw [hs, List.take_append_drop]
  have hrev := congrArg List.reverse h1
  simp only [List.reverse_append] at hrev
  have hdlen : (w.drop b).reverse.length = w.length - b := by simp
  have hslen : (slice w a b).reverse.length = b - a := by
    rw [List.length_reverse, slice_length hab hb]
  have hsub : w.length - a - (w.length - b) = b - a := by omega
  simp only [slice, hsub]
  conv => rhs; rw [hrev, <- hdlen, List.drop_left, <- hslen, List.take_left]
  rfl

/-- Exact sorted list of all indices `i < w.length` where `w[i]? = some x`. -/
def indicesOf (x : Nat) (w : List Nat) : List Nat :=
  (List.range w.length).filter (fun i => w[i]? == some x)

/-- Strictly increasing predicate on `List Nat`. -/
def IsStrictlyInc : List Nat -> Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a < b /\ IsStrictlyInc (b :: rest)

/-- Any tail of a strictly increasing list is strictly increasing. -/
theorem isStrictlyInc_tail {a : Nat} {l : List Nat} (h : IsStrictlyInc (a :: l)) :
    IsStrictlyInc l := by
  cases l with
  | nil => trivial
  | cons _ _ => exact h.2

/-- Every element in the tail of a strictly increasing list `a :: l` is strictly greater than `a`. -/
theorem lt_of_isStrictlyInc_cons {a b : Nat} {l : List Nat}
    (h : IsStrictlyInc (a :: l)) (hb : List.Mem b l) : a < b := by
  induction l generalizing a with
  | nil => cases hb
  | cons c l ih =>
      cases hb with
      | head => exact h.1
      | tail _ ht => exact Nat.lt_trans h.1 (ih h.2 ht)

/-- Filtering a strictly increasing list preserves `IsStrictlyInc`. -/
theorem isStrictlyInc_filter {p : Nat -> Bool} {l : List Nat} (h : IsStrictlyInc l) :
    IsStrictlyInc (l.filter p) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
      have ht := ih (isStrictlyInc_tail h)
      simp only [List.filter_cons]
      cases hpa : p a with
      | false => exact ht
      | true =>
          cases hf : l.filter p with
          | nil => trivial
          | cons b rest =>
              have hmem : List.Mem b l := by
                have hm : List.Mem b (l.filter p) := by rw [hf]; exact List.Mem.head rest
                exact (List.mem_filter.mp hm).1
              rw [hf] at ht
              exact And.intro (lt_of_isStrictlyInc_cons h hmem) ht

/-- `List.range n` is strictly increasing. -/
theorem isStrictlyInc_range (n : Nat) : IsStrictlyInc (List.range n) := by
  have hgen : forall a m, IsStrictlyInc ((List.range m).map (fun i => a + i)) := by
    intro a m
    induction m generalizing a with
    | zero => trivial
    | succ m ih =>
        rw [List.range_succ_eq_map, List.map_cons, List.map_map]
        have hmap : List.map (fun i => (fun j => a + j) (Nat.succ i)) (List.range m) =
            List.map (fun i => (a + 1) + i) (List.range m) := by
          apply List.map_congr_left
          intro i _; dsimp only; omega
        change IsStrictlyInc ((a + 0) ::
          List.map (fun i => (fun j => a + j) (Nat.succ i)) (List.range m))
        rw [hmap]
        cases hm : List.map (fun i => a + 1 + i) (List.range m) with
        | nil => trivial
        | cons b rest =>
            have hmem : List.Mem b (List.map (fun i => a + 1 + i) (List.range m)) := by
              rw [hm]; exact List.Mem.head rest
            cases List.mem_map.mp hmem with
            | intro j hj =>
                have hlt : a + 0 < b := by omega
                have htail := ih (a + 1)
                rw [hm] at htail
                exact And.intro hlt htail
  have h0 := hgen 0 n
  have hid : (List.range n).map (fun i => 0 + i) = List.range n := by
    conv => rhs; rw [<- List.map_id (List.range n)]
    apply List.map_congr_left
    intro i _; simp
  rw [hid] at h0
  exact h0

/-- `indicesOf x w` is strictly increasing. -/
theorem indicesOf_strictlyInc (x : Nat) (w : List Nat) : IsStrictlyInc (indicesOf x w) :=
  isStrictlyInc_filter (isStrictlyInc_range w.length)

/-- Membership in `indicesOf x w` characterizes occurrence positions of `x` in `w`. -/
theorem mem_indicesOf_iff {x i : Nat} {w : List Nat} :
    List.Mem i (indicesOf x w) <-> i < w.length /\ w[i]? = some x := by
  constructor
  . intro h
    have hf := List.mem_filter.mp h
    exact And.intro (List.mem_range.mp hf.1) (beq_iff_eq.mp hf.2)
  . intro h
    exact List.mem_filter.mpr (And.intro (List.mem_range.mpr h.1) (beq_iff_eq.mpr h.2))

/-- Recursive relation for `indicesOf x (a :: w)`. -/
theorem indicesOf_cons (x a : Nat) (w : List Nat) :
    indicesOf x (a :: w) =
      (if a = x then [0] else []) ++ (indicesOf x w).map (fun i => i + 1) := by
  simp only [indicesOf, List.length_cons, List.range_succ_eq_map, List.filter_cons]
  have hhd : ((a :: w)[0]? == some x) = decide (a = x) := by
    simp only [List.getElem?_cons_zero]
    by_cases h : a = x <;> simp [h]
  rw [hhd, List.filter_map]
  have hcomp : List.filter (fun i => (a :: w)[Nat.succ i]? == some x) (List.range w.length) =
      List.filter (fun i => w[i]? == some x) (List.range w.length) := rfl
  change (if decide (a = x) = true then
      0 :: List.map Nat.succ
        (List.filter (fun i => (a :: w)[Nat.succ i]? == some x) (List.range w.length))
    else List.map Nat.succ
        (List.filter (fun i => (a :: w)[Nat.succ i]? == some x) (List.range w.length))) = _
  rw [hcomp]
  by_cases hax : a = x <;> simp [hax]

/-- Exact length of `indicesOf x w` equals `count x w`. -/
theorem indicesOf_length (x : Nat) (w : List Nat) : (indicesOf x w).length = count x w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      rw [indicesOf_cons, List.length_append, List.length_map, ih, count_cons]
      by_cases hax : a = x <;> simp [hax]

/-- `indicesOf x (u ++ v)` splits into `indicesOf x u` followed by shifted `indicesOf x v`. -/
theorem indicesOf_append (x : Nat) (u v : List Nat) :
    indicesOf x (u ++ v) = indicesOf x u ++ (indicesOf x v).map (fun i => u.length + i) := by
  induction u with
  | nil =>
      simp only [List.nil_append, List.length_nil, indicesOf, List.range_zero, List.filter_nil]
      conv => lhs; rw [<- List.map_id (List.filter _ _)]
      apply List.map_congr_left
      intro i _; simp
  | cons a u ih =>
      rw [List.cons_append, indicesOf_cons, indicesOf_cons, ih, List.map_append, List.map_map,
          List.append_assoc]
      congr 1; congr 1
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply, List.length_cons]
      omega

/-- Exact reversal identity for `indicesOf`: reversing `w` reflects every index `i |-> |w| - 1 - i`. -/
theorem indicesOf_reverse (x : Nat) (w : List Nat) :
    indicesOf x w.reverse = (indicesOf x w).reverse.map (fun i => w.length - 1 - i) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      rw [List.reverse_cons, indicesOf_append, ih, List.length_reverse]
      conv => rhs; rw [indicesOf_cons, List.reverse_append, List.map_append, <- List.map_reverse,
        List.map_map]
      have h1 : List.map (fun i => w.length - 1 - i) (indicesOf x w).reverse =
          List.map (fun i => (a :: w).length - 1 - (i + 1)) (indicesOf x w).reverse := by
        apply List.map_congr_left
        intro i _; simp only [List.length_cons]; omega
      change _ ++ _ = List.map (fun i => (a :: w).length - 1 - (i + 1)) (indicesOf x w).reverse ++ _
      rw [<- h1]
      congr 1
      by_cases hax : a = x
      . subst hax
        have hsing : indicesOf a [a] = [0] := by simp [indicesOf]
        simp [hsing]
      . have hsing : indicesOf x [a] = [] := by simp [indicesOf, hax]
        simp [hsing, hax]

/-- `indicesOf x (w.take n)` is a prefix of `indicesOf x w` of length `count x (w.take n)`. -/
theorem indicesOf_take_eq_take (x n : Nat) (w : List Nat) :
    indicesOf x (w.take n) = (indicesOf x w).take (count x (w.take n)) := by
  have hsplit : w = w.take n ++ w.drop n := (List.take_append_drop n w).symm
  conv => rhs; arg 2; rw [hsplit, indicesOf_append]
  rw [<- indicesOf_length x (w.take n), List.take_left]

/-- Shared helper: 4 strictly increasing occurrence indices inside `w.take b` with `count x = 4`
    equal `(indicesOf x w).take 4`. -/
private theorem indicesOf_take4_of_four_points {x b p1 p2 p3 p4 : Nat} {w : List Nat}
    (hb : b <= w.length) (htot : count x (w.take b) = 4)
    (hord : p1 < p2 /\ p2 < p3 /\ p3 < p4 /\ p4 < b)
    (g1 : w[p1]? = some x) (g2 : w[p2]? = some x)
    (g3 : w[p3]? = some x) (g4 : w[p4]? = some x) :
    (indicesOf x w).take 4 = [p1, p2, p3, p4] := by
  have htake : (indicesOf x w).take 4 = indicesOf x (w.take b) := by
    rw [<- htot, indicesOf_take_eq_take]
  have hlen4 : (indicesOf x (w.take b)).length = 4 := by rw [indicesOf_length, htot]
  have hinc := indicesOf_strictlyInc x (w.take b)
  have hmem (p : Nat) (hlt : p < b) (hg : w[p]? = some x) :
      List.Mem p (indicesOf x (w.take b)) := by
    rw [mem_indicesOf_iff]
    refine And.intro (by rw [List.length_take_of_le hb]; exact hlt) ?_
    rw [List.getElem?_take_of_lt hlt]; exact hg
  have hm1 := hmem p1 (by omega) g1
  have hm2 := hmem p2 (by omega) g2
  have hm3 := hmem p3 (by omega) g3
  have hm4 := hmem p4 hord.2.2.2 g4
  cases hl : indicesOf x (w.take b) with
  | nil => rw [hl] at hlen4; simp at hlen4
  | cons q1 r1 =>
    cases r1 with
    | nil => rw [hl] at hlen4; simp at hlen4
    | cons q2 r2 =>
      cases r2 with
      | nil => rw [hl] at hlen4; simp at hlen4
      | cons q3 r3 =>
        cases r3 with
        | nil => rw [hl] at hlen4; simp at hlen4
        | cons q4 r4 =>
          cases r4 with
          | cons _ _ => rw [hl] at hlen4; simp at hlen4
          | nil =>
              rw [hl] at hinc hm1 hm2 hm3 hm4
              have hq : q1 < q2 /\ q2 < q3 /\ q3 < q4 :=
                And.intro hinc.1 (And.intro hinc.2.1 hinc.2.2.1)
              have mem4 (p : Nat) (hm : List.Mem p [q1, q2, q3, q4]) :
                  p = q1 \/ p = q2 \/ p = q3 \/ p = q4 := by
                cases hm with
                | head => exact Or.inl rfl
                | tail _ h1' => cases h1' with
                  | head => exact Or.inr (Or.inl rfl)
                  | tail _ h2' => cases h2' with
                    | head => exact Or.inr (Or.inr (Or.inl rfl))
                    | tail _ h3' => cases h3' with
                      | head => exact Or.inr (Or.inr (Or.inr rfl))
                      | tail _ h4' => cases h4'
              have e1 := mem4 p1 hm1
              have e2 := mem4 p2 hm2
              have e3 := mem4 p3 hm3
              have e4 := mem4 p4 hm4
              have hall : q1 = p1 /\ q2 = p2 /\ q3 = p3 /\ q4 = p4 := by
                rcases e1 with rfl | rfl | rfl | rfl <;>
                  rcases e2 with h2e | h2e | h2e | h2e <;>
                  rcases e3 with h3e | h3e | h3e | h3e <;>
                  rcases e4 with h4e | h4e | h4e | h4e <;> omega
              rw [hall.1, hall.2.1, hall.2.2.1, hall.2.2.2] at hl
              rw [htake, hl]

/-- Exact 4-index extraction when 4 disjoint slices of `w.take b4` each contain `x` and
    `count x (w.take b4) = 4`. -/
theorem indicesOf_take4_of_four_slices {x a1 b1 a2 b2 a3 b3 a4 b4 : Nat} {w : List Nat}
    (h1 : a1 <= b1) (h12 : b1 <= a2) (h2 : a2 <= b2) (h23 : b2 <= a3)
    (h3 : a3 <= b3) (h34 : b3 <= a4) (h4 : a4 <= b4) (hb4 : b4 <= w.length)
    (htot : count x (w.take b4) = 4)
    (c1 : 1 <= count x (slice w a1 b1)) (c2 : 1 <= count x (slice w a2 b2))
    (c3 : 1 <= count x (slice w a3 b3)) (c4 : 1 <= count x (slice w a4 b4)) :
    exists p1 p2 p3 p4,
      (indicesOf x w).take 4 = [p1, p2, p3, p4] /\
      (a1 <= p1 /\ p1 < b1) /\ (a2 <= p2 /\ p2 < b2) /\
      (a3 <= p3 /\ p3 < b3) /\ (a4 <= p4 /\ p4 < b4) := by
  cases (count_slice_pos_iff_exists_index h1 (by omega)).mp c1 with
  | intro p1 hp1 =>
    cases (count_slice_pos_iff_exists_index h2 (by omega)).mp c2 with
    | intro p2 hp2 =>
      cases (count_slice_pos_iff_exists_index h3 (by omega)).mp c3 with
      | intro p3 hp3 =>
        cases (count_slice_pos_iff_exists_index h4 (by omega)).mp c4 with
        | intro p4 hp4 =>
            have heq := indicesOf_take4_of_four_points hb4 htot
              (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) hp4.2.1)))
              hp1.2.2 hp2.2.2 hp3.2.2 hp4.2.2
            exact Exists.intro p1 (Exists.intro p2 (Exists.intro p3 (Exists.intro p4
              (And.intro heq (And.intro (And.intro hp1.1 hp1.2.1)
                (And.intro (And.intro hp2.1 hp2.2.1)
                  (And.intro (And.intro hp3.1 hp3.2.1) (And.intro hp4.1 hp4.2.1))))))))

/-- Exact 4-index extraction when 2 disjoint slices each contain `x` and a 3rd slice contains 2
    occurrences of `x`, with `count x (w.take b3) = 4`. -/
theorem indicesOf_take4_of_three_slices {x a1 b1 a2 b2 a3 b3 : Nat} {w : List Nat}
    (h1 : a1 <= b1) (h12 : b1 <= a2) (h2 : a2 <= b2) (h23 : b2 <= a3)
    (h3 : a3 <= b3) (hb3 : b3 <= w.length)
    (htot : count x (w.take b3) = 4)
    (c1 : 1 <= count x (slice w a1 b1)) (c2 : 1 <= count x (slice w a2 b2))
    (c3 : 2 <= count x (slice w a3 b3)) :
    exists p1 p2 p3 p4,
      (indicesOf x w).take 4 = [p1, p2, p3, p4] /\
      (a1 <= p1 /\ p1 < b1) /\ (a2 <= p2 /\ p2 < b2) /\
      (a3 <= p3 /\ p3 < p4 /\ p4 < b3) := by
  cases (count_slice_pos_iff_exists_index h1 (by omega)).mp c1 with
  | intro p1 hp1 =>
    cases (count_slice_pos_iff_exists_index h2 (by omega)).mp c2 with
    | intro p2 hp2 =>
      cases (count_slice_pos_iff_exists_index h3 hb3).mp (by omega : 1 <= count x (slice w a3 b3)) with
      | intro q0 hq0 =>
          have hsp := findMinFrom_spec (fun t => decide (w[t]? = some x)) (b3 - a3) a3
            (Exists.intro q0 (And.intro hq0.1 (And.intro (by omega) (decide_eq_true hq0.2.2))))
          let p3 := findMinFrom (fun t => decide (w[t]? = some x)) a3 (b3 - a3)
          have hp3_ge : a3 <= p3 := hsp.1
          have hp3_lt : p3 < b3 := by
            by_cases hlt : p3 < b3
            . exact hlt
            . have hfalse := hsp.2.2.2 q0 hq0.1 (by omega)
              rw [decide_eq_true hq0.2.2] at hfalse; cases hfalse
          have hp3_get : w[p3]? = some x := of_decide_eq_true hsp.2.2.1
          have hzero : count x (slice w a3 p3) = 0 := by
            by_cases hpos : 1 <= count x (slice w a3 p3)
            . exfalso
              cases (count_slice_pos_iff_exists_index hp3_ge (by omega)).mp hpos with
              | intro r hr =>
                  have hfalse := hsp.2.2.2 r hr.1 hr.2.1
                  rw [decide_eq_true hr.2.2] at hfalse; cases hfalse
            . omega
          have hone : count x (slice w p3 (p3 + 1)) <= 1 := by
            have hle := count_le_length x (slice w p3 (p3 + 1))
            rw [slice_length (by omega) (by omega)] at hle; omega
          have hadd1 := count_slice_add x w hp3_ge (by omega : p3 <= p3 + 1)
          have hadd2 := count_slice_add x w (by omega : a3 <= p3 + 1) (by omega : p3 + 1 <= b3)
          cases (count_slice_pos_iff_exists_index (by omega) hb3).mp
              (by omega : 1 <= count x (slice w (p3 + 1) b3)) with
          | intro p4 hp4 =>
              have heq := indicesOf_take4_of_four_points hb3 htot
                (And.intro (by omega) (And.intro (by omega) (And.intro (by omega) hp4.2.1)))
                hp1.2.2 hp2.2.2 hp3_get hp4.2.2
              exact Exists.intro p1 (Exists.intro p2 (Exists.intro p3 (Exists.intro p4
                (And.intro heq (And.intro (And.intro hp1.1 hp1.2.1)
                  (And.intro (And.intro hp2.1 hp2.2.1)
                    (And.intro hp3_ge (And.intro (by omega) hp4.2.1))))))))

/-- Lemma 3.2 (Section 3, pp. 4-5): deletion amplification from `(A, B, C)`.
    If no maximal word over `Sigma_A` has all counts `<= 5`, no maximal word over `Sigma_B` has
    all counts `<= 4`, and every maximal word over `Sigma_{B - 1}` has length `>= C`, then every
    maximal word over `Sigma_k` (`k >= B - 1`) has length at least `5 * (k - B + 1) + C`, and
    when `k >= A`, at least `6 * (k - A + 1) + 5 * (A - B) + C`. -/
theorem lemma3_2 {A B C : Nat} (hB1 : 1 <= B) (hBA : B <= A)
    (hA : forall w, IsMaximal A w -> Not (forall a, a < A -> count a w <= 5))
    (hB : forall w, IsMaximal B w -> Not (forall a, a < B -> count a w <= 4))
    (hC : forall w, IsMaximal (B - 1) w -> C <= w.length) :
    forall k w, B - 1 <= k -> IsMaximal k w ->
      5 * (k - (B - 1)) + C <= w.length /\
      (A <= k -> 6 * (k - A + 1) + 5 * (A - B) + C <= w.length) := by
  have hfive : forall d w, IsMaximal (B - 1 + d) w -> 5 * d + C <= w.length := by
    intro d
    induction d with
    | zero => intro w hm; have := hC w (by simpa using hm); omega
    | succ d ih =>
        intro w hm
        have hex5 : exists a, a < B - 1 + (d + 1) /\ 5 <= count a w := by
          by_cases hall : forall a, a < B - 1 + (d + 1) -> count a w <= 4
          . exfalso
            cases delete_to_smaller_alphabet (by omega : d <= B - 1 + (d + 1)) hm hall with
            | intro u hu =>
                have hsub : B - 1 + (d + 1) - d = B := by omega
                rw [hsub] at hu; exact hB u hu.1 hu.2
          . exact Classical.byContradiction (fun hno =>
              hall (fun a ha => Classical.byContradiction (fun hgt =>
                hno (Exists.intro a (And.intro ha (by omega))))))
        cases hex5 with
        | intro a ha =>
            have hkeq : B - 1 + (d + 1) = (B - 1 + d) + 1 := by omega
            rw [hkeq] at hm ha
            have hih := ih (deleteLetter a w) (deleteLetter_isMaximal ha.1 hm)
            have hlen := deleteLetter_length_add a w
            omega
  have hsix : forall d w, IsMaximal (A + d) w -> 6 * (d + 1) + 5 * (A - B) + C <= w.length := by
    intro d
    induction d with
    | zero =>
        intro w hm
        have hex6 : exists a, a < A /\ 6 <= count a w := by
          by_cases hall : forall a, a < A -> count a w <= 5
          . exact absurd hall (hA w (by simpa using hm))
          . exact Classical.byContradiction (fun hno =>
              hall (fun a ha => Classical.byContradiction (fun hgt =>
                hno (Exists.intro a (And.intro ha (by omega))))))
        cases hex6 with
        | intro a ha =>
            have hAeq : A + 0 = (A - 1) + 1 := by omega
            rw [hAeq] at hm
            have hm' : IsMaximal (A - 1) (deleteLetter a w) := deleteLetter_isMaximal (by omega) hm
            have h5eq : B - 1 + (A - B) = A - 1 := by omega
            have hm5 : IsMaximal (B - 1 + (A - B)) (deleteLetter a w) := by rw [h5eq]; exact hm'
            have h5 := hfive (A - B) (deleteLetter a w) hm5
            have hlen := deleteLetter_length_add a w
            omega
    | succ d ih =>
        intro w hm
        have hex6 : exists a, a < A + (d + 1) /\ 6 <= count a w := by
          by_cases hall : forall a, a < A + (d + 1) -> count a w <= 5
          . exfalso
            cases delete_to_smaller_alphabet (by omega : d + 1 <= A + (d + 1)) hm hall with
            | intro u hu =>
                have hsub : A + (d + 1) - (d + 1) = A := by omega
                rw [hsub] at hu; exact hA u hu.1 hu.2
          . exact Classical.byContradiction (fun hno =>
              hall (fun a ha => Classical.byContradiction (fun hgt =>
                hno (Exists.intro a (And.intro ha (by omega))))))
        cases hex6 with
        | intro a ha =>
            have hkeq : A + (d + 1) = (A + d) + 1 := by omega
            rw [hkeq] at hm ha
            have hih := ih (deleteLetter a w) (deleteLetter_isMaximal ha.1 hm)
            have hlen := deleteLetter_length_add a w
            omega
  intro k w hk hm
  constructor
  . have hk5 : B - 1 + (k - (B - 1)) = k := by omega
    have hm5 : IsMaximal (B - 1 + (k - (B - 1))) w := by rw [hk5]; exact hm
    exact hfive (k - (B - 1)) w hm5
  . intro hAk
    have hk6 : A + (k - A) = k := by omega
    have hm6 : IsMaximal (A + (k - A)) w := by rw [hk6]; exact hm
    exact hsix (k - A) w hm6

/-! ### Section 2: Decomposition Shorthand, Lemma 3.3, and `m = 2, j = 1` Control -/

/-- Non-strict monotonicity of `L` (`a <= b < k -> L a <= L b`). -/
private theorem L_mono {k a b : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hab : a <= b) (hbk : b < k) : L a <= L b := by
  by_cases he : a = b
  . rw [he]; exact Nat.le_refl _
  . exact Nat.le_of_lt (d.L_strictMono a b (by omega) hbk)

/-- Non-strict monotonicity of `halfLen L` (`a <= b < k -> halfLen L a <= halfLen L b`). -/
private theorem halfLen_mono {k a b : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hab : a <= b) (hbk : b < k) : halfLen L a <= halfLen L b := by
  by_cases he : a = b
  . rw [he]; exact Nat.le_refl _
  . exact Nat.le_of_lt (halfLen_strictMono d (by omega) hbk)

/-- `blockW w L i = slice w (L (i - 1)) (L i)` for any `1 <= i`. -/
private theorem blockW_eq_slice (w : List Nat) (L : Nat -> Nat) {i : Nat} (hi : 1 <= i) :
    blockW w L i = slice w (L (i - 1)) (L i) := by
  cases i with | zero => omega | succ _ => rfl

/-- `hBlock w L i = slice w (halfLen L (i - 1) - 1) (halfLen L i - 1)` for `1 <= i < k`. -/
private theorem hBlock_eq_slice {k i : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hi1 : 1 <= i) (hik : i < k) :
    hBlock w L i = slice w (halfLen L (i - 1) - 1) (halfLen L i - 1) := by
  cases i with
  | zero => omega
  | succ i' =>
      exact hBlock_succ_eq_slice w L (by have := halfLen_ge d (i := i') (by omega); omega)
        (Nat.le_of_lt (halfLen_strictMono d (Nat.lt_succ_self i') hik))

/-- `blockW (w.take (L n)) L i = slice w (L (i - 1)) (L i)` for `1 <= i <= n < k`. -/
private theorem blockW_take_eq {k i n : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hi1 : 1 <= i) (hin : i <= n) (hnk : n < k) :
    blockW (w.take (L n)) L i = slice w (L (i - 1)) (L i) := by
  rw [blockW_eq_slice _ L hi1, slice_take_of_le (L_mono d hin hnk)]

/-- Length of `blockW w L i` equals `L i - L (i - 1)` for `1 <= i < k`. -/
private theorem blockW_len_eq {k i : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hi1 : 1 <= i) (hik : i < k) :
    (blockW w L i).length = L i - L (i - 1) := by
  rw [blockW_eq_slice w L hi1,
      slice_length (L_mono d (by omega) hik) (d.L_le_len i hik)]

/-- Prefix-plus-block count identity `count x (w.take (L (i - 1))) + count x (blockW w L i)`. -/
private theorem count_take_L_add_blockW {k i : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hi1 : 1 <= i) (hik : i < k) (x : Nat) :
    count x (w.take (L (i - 1))) + count x (blockW w L i) = count x (w.take (L i)) := by
  have h := count_slice_add x w (Nat.zero_le (L (i - 1))) (L_mono d (by omega) hik)
  simp only [slice_zero, <- blockW_eq_slice w L hi1] at h
  exact h

/-- Last-block prefix-plus-block count identity using `L (k - 2)`. -/
private theorem count_take_L_add_blockW_last {k : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hk : 2 <= k) (x : Nat) :
    count x (w.take (L (k - 2))) + count x (blockW w L (k - 1)) = count x (w.take (L (k - 1))) := by
  have h := count_take_L_add_blockW d (i := k - 1) (by omega) (by omega) x
  have hsub : k - 1 - 1 = k - 2 := by omega
  rw [hsub] at h; exact h

/-- `L` grows by at least `2` per step (`L a + 2 * (b - a) <= L b` for `a <= b < k`). -/
private theorem L_add_two_mul_le {k a b : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hab : a <= b) (hbk : b < k) :
    L a + 2 * (b - a) <= L b := by
  induction b with
  | zero =>
      have ha0 : a = 0 := by omega
      rw [ha0]; simp
  | succ b' ih =>
      by_cases heq : a = b' + 1
      . rw [heq]; omega
      . have h1 := ih (by omega) (by omega)
        have hbl := blockW_succ_length d hbk
        have hge := (blockW_length_even_ge_two d (by omega) hbk).2
        omega

/-- `halfLen L` grows by at least `1` per step (`halfLen L a + (b - a) <= halfLen L b`). -/
private theorem halfLen_add_le {k a b : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hab : a <= b) (hbk : b < k) :
    halfLen L a + (b - a) <= halfLen L b := by
  induction b with
  | zero =>
      have ha0 : a = 0 := by omega
      rw [ha0]; simp
  | succ b' ih =>
      by_cases heq : a = b' + 1
      . rw [heq]; omega
      . have h1 := ih (by omega) (by omega)
        have h2 := halfLen_strictMono d (i := b') (j := b' + 1) (Nat.lt_succ_self b') hbk
        omega

/-- Disjoint 2-block count inequality `w.take (L (a - 1))`, `w_a`, `w_b` inside `w.take (L b)`. -/
private theorem count_blocks2_le {k a b : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (ha1 : 1 <= a) (hab : a < b) (hbk : b < k) (x : Nat) :
    count x (w.take (L (a - 1))) + count x (blockW w L a) + count x (blockW w L b) <=
      count x (w.take (L b)) := by
  have s1 := count_take_L_add_blockW d ha1 (by omega) x
  have s2 := count_take_mono x (L_mono d (a := a) (b := b - 1) (by omega) (by omega)) w
  have s3 := count_take_L_add_blockW d (by omega) hbk x
  omega

/-- Disjoint 3-block count inequality `w_a`, `w_b`, `w_c` inside `w.take (L c)`. -/
private theorem count_blocks3_le {k a b c : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (ha1 : 1 <= a) (hab : a < b) (hbc : b < c) (hck : c < k) (x : Nat) :
    count x (blockW w L a) + count x (blockW w L b) + count x (blockW w L c) <=
      count x (w.take (L c)) := by
  have h1 := count_blocks2_le d ha1 hab (by omega) x
  have h2 := count_take_mono x (L_mono d (a := b) (b := c - 1) (by omega) (by omega)) w
  have h3 := count_take_L_add_blockW d (by omega) hck x
  omega

/-- Disjoint 4-block count inequality `w_a`, `w_b`, `w_c`, `w_d` inside `w`. -/
private theorem count_blocks4_le {k a b c d0 : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (ha1 : 1 <= a) (hab : a < b) (hbc : b < c) (hcd : c < d0)
    (hdk : d0 < k) (x : Nat) :
    count x (blockW w L a) + count x (blockW w L b) + count x (blockW w L c) +
      count x (blockW w L d0) <= count x w := by
  have h1 := count_blocks3_le d ha1 hab hbc (by omega) x
  have h2 := count_take_mono x (L_mono d (a := c) (b := d0 - 1) (by omega) (by omega)) w
  have h3 := count_take_L_add_blockW d (by omega) hdk x
  have h4 := count_take_le x (L d0) w
  omega

/-- Interval indicator sum `sumRange n (fun a => if lo <= a /\ a <= hi then 1 else 0)`. -/
private theorem sumRange_interval (n lo hi : Nat) (hlo : lo <= hi + 1) (hhi : hi < n) :
    sumRange n (fun a => if lo <= a /\ a <= hi then 1 else 0) = hi + 1 - lo := by
  have hstep : forall t, t <= n ->
      sumRange t (fun a => if lo <= a /\ a <= hi then 1 else 0) =
        if t <= lo then 0 else if t <= hi + 1 then t - lo else hi + 1 - lo := by
    intro t ht
    induction t with
    | zero => simp
    | succ t' ih =>
        simp only [sumRange_succ, ih (by omega)]
        repeat (first | omega | split)
  have := hstep n (Nat.le_refl n)
  repeat (first | omega | split at this)

/-- Filtering a prefix `w.take (L (m - 1))` to letters `< m` yields a left-maximal word over `Sigma_m`. -/
theorem filterLt_prefix_isLeftMaximal {k m : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hm1 : 1 <= m) (hmk : m <= k) :
    IsLeftMaximal m ((w.take (L (m - 1))).filter (fun x => decide (x < m))) := by
  refine And.intro (fun a ha => of_decide_eq_true (List.mem_filter.mp ha).2) (fun a ha => ?_)
  have hle := L_mono d (a := a) (b := m - 1) (by omega) (by omega)
  let p := (w.take (L a)).filter (fun x => decide (x < m))
  let q := ((w.take (L (m - 1))).drop (L a)).filter (fun x => decide (x < m))
  refine Exists.intro p (Exists.intro q (And.intro ?_ ?_))
  . have hsplit : w.take (L (m - 1)) = w.take (L a) ++ (w.take (L (m - 1))).drop (L a) := by
      conv => lhs; rw [<- List.take_append_drop (L a) (w.take (L (m - 1)))]
      rw [List.take_take, Nat.min_eq_left hle]
    rw [hsplit, List.filter_append]
  . have hsq := isAbelianSquare_filter (fun x => decide (x < m)) (d.isSquare a (by omega))
    have hda : decide (a < m) = true := decide_eq_true ha
    simpa [p, List.filter_cons, hda] using hsq

/-- Step 1 of Lemma 3.3 (p. 6): under `count <= 4`, the halfway-point block index satisfies `m <= 3`
    via the permutation-invariant 4-letter Korn bound on `{0, 1, 2, m - 1}`. -/
theorem lemma3_3_m_le_3 {k : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hk : 6 <= k) (hcap : forall a, count a w <= 4) :
    halfIdx k L <= 3 := by
  by_cases hm3 : halfIdx k L <= 3
  . exact hm3
  . exfalso
    let m := halfIdx k L
    have hsp : 1 <= m /\ m <= k - 1 /\ L (m - 1) < halfLen L (k - 1) - 1 /\ halfLen L (k - 1) - 1 <= L m :=
      halfIdx_spec d (by omega)
    let u := (w.take (L (m - 1))).filter (fun x => decide (x < m))
    have hlm_u : IsLeftMaximal m u := filterLt_prefix_isLeftMaximal d (by omega) (by omega)
    have hlt4_low : forall i, i <= 2 -> count i u < 4 := by
      intro i hi
      have hcnt_u : count i u = count i (w.take (L (m - 1))) := by
        simp only [u, count_filter, decide_eq_true (by omega : i < m), ite_true]
      have hsq := count_first_half_square d (i := k - 1) (by omega) i
      have hne : Not (k - 1 = i) := by omega
      simp only [hne, ite_false, prefixP] at hsq
      have hmono := count_take_mono i (Nat.le_of_lt hsp.2.2.1) w
      have hleW := Nat.le_trans (count_take_le i (L (k - 1)) w) (hcap i)
      omega
    have hlt4_mp : count (m - 1) u < 4 := by
      have hcnt_u : count (m - 1) u = count (m - 1) (w.take (L (m - 1))) := by
        simp only [u, count_filter, decide_eq_true (by omega : m - 1 < m), ite_true]
      have hbm := blockW_count_pred_ge_one d (i := m) (by omega) (by omega)
      have hadd := count_take_L_add_blockW d (i := m) (by omega) (by omega) (m - 1)
      have hle4 := Nat.le_trans (count_take_le (m - 1) (L m) w) (hcap (m - 1))
      omega
    exact korn_at_most_three_lt_four (by omega) hlm_u
      (a0 := 0) (a1 := 1) (a2 := 2) (a3 := m - 1)
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (hlt4_low 0 (by omega)) (hlt4_low 1 (by omega)) (hlt4_low 2 (by omega)) hlt4_mp

/-- Packaged structural output of Lemma 3.3 (Section 3, pp. 6-7) for an `e = []`, `count <= 4`
    left-maximal decomposition `IsLeftMaxDecomp k w L` (`k >= 6`) without an isolated `k - 1`
    in its last 6 letters. -/
structure Lemma33Result (k : Nat) (w : List Nat) (L : Nat -> Nat) : Prop where
  -- Halfway-point block index `m = halfIdx k L` satisfies `1 <= m <= 3`
  m_bounds : 1 <= halfIdx k L /\ halfIdx k L <= 3
  -- Halfway points of `s_m, ..., s_{k-1}` all lie inside `w_m`: `L (m - 1) < halfLen L m - 1`
  half_m_gt : L (halfIdx k L - 1) < halfLen L (halfIdx k L) - 1
  -- Halfway point of `s_{k-1}` is at most `L m`
  half_last_le : halfLen L (k - 1) - 1 <= L (halfIdx k L)
  -- `k - 1` occurs exactly 3 times in `w`
  count_last_eq_3 : count (k - 1) w = 3
  -- Every block `w_i` for `1 <= i < m` has exact length `2`
  low_len_two : forall i, 1 <= i -> i < halfIdx k L -> (blockW w L i).length = 2
  -- At most one `j0 > m` has `|w_{j0}| = 4` (with two `m - 1`'s); all other `i != m` have length `2`
  high_blocks :
    (forall i, halfIdx k L < i -> i < k -> (blockW w L i).length = 2) \/
    exists j0, halfIdx k L < j0 /\ j0 < k /\
      (blockW w L j0).length = 4 /\
      count (halfIdx k L - 1) (blockW w L j0) = 2 /\
      count (halfIdx k L - 1) (hBlock w L j0) = 1 /\
      (forall i, halfIdx k L < i -> i < k -> Not (i = j0) -> (blockW w L i).length = 2)
  -- Exact locations of the 4 occurrences of every `i` with `m < i < k - 1`
  mid_occ : forall i, halfIdx k L < i -> i < k - 1 ->
    count i w = 4 /\
    count i (slice w (L (halfIdx k L - 1)) (halfLen L (halfIdx k L) - 1)) = 1 /\
    count i (hBlock w L (i + 1)) = 1 /\
    count i (blockW w L i) = 1 /\
    count i (blockW w L (i + 1)) = 1
  -- Exact locations of the 3 occurrences of `k - 1`
  last_occ :
    count (k - 1) (slice w (L (halfIdx k L - 1)) (halfLen L (halfIdx k L) - 1)) = 1 /\
    count (k - 1) (slice w (halfLen L (k - 1) - 1) (L (halfIdx k L))) = 1 /\
    count (k - 1) (blockW w L (k - 1)) = 1
  -- `m` occurs in `hBlock w L (m + 1)` inside `w_m` (after `halfLen L m - 1`)
  m_in_h_succ : 1 <= count (halfIdx k L) (hBlock w L (halfIdx k L + 1))

/-- Exact count characterization of a length-2 block `blockW w L i` (`1 <= i < k`). -/
theorem blockW_len_two_counts {k i : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hi1 : 1 <= i) (hik : i < k)
    (hlen : (blockW w L i).length = 2) (x : Nat) :
    count x (blockW w L i) = if x = i - 1 \/ x = i then 1 else 0 := by
  have hc1 := blockW_count_pred_ge_one d hi1 hik
  have hc2 := blockW_count_self_ge_one d hi1 hik
  have hw : WordOver k (blockW w L i) := by rw [blockW_eq_slice w L hi1]; exact wordOver_slice d.wordOver
  have hsum : sumRange k (fun a => count a (blockW w L i)) = 2 := by
    rw [sumRange_count_eq_length hw, hlen]
  have hp1 := sumRange_pull_one (n := k) (i := i - 1) (by omega) (fun a => count a (blockW w L i))
  have hp2 := sumRange_pull_one (n := k) (i := i) (by omega)
    (fun j => if j = i - 1 then 0 else count j (blockW w L i))
  have hne : Not (i = i - 1) := by omega
  simp only [hne, ite_false] at hp2
  rw [hp1, hp2] at hsum
  have hc1_eq : count (i - 1) (blockW w L i) = 1 := by omega
  have hc2_eq : count i (blockW w L i) = 1 := by omega
  by_cases hx1 : x = i - 1
  . subst hx1; simp [hc1_eq]
  . by_cases hx2 : x = i
    . subst hx2; simp [hc2_eq]
    . simp only [hx1, hx2, or_self, ite_false]
      by_cases hxk : x < k
      . have hle := le_sumRange hxk
          (fun j => if j = i then 0 else if j = i - 1 then 0 else count j (blockW w L i))
        simp only [hx1, hx2, ite_false] at hle; omega
      . exact count_eq_zero_of_ge hw (by omega)

/-- Sum of `count x (blockW w L r)` over `r` from `0` to `3` matches `w.take (L r)`. -/
theorem count_take_L_split_3 {k : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hk : 4 <= k) (x : Nat) :
    count x (w.take (L 1)) = count x (blockW w L 0) + count x (blockW w L 1) /\
    count x (w.take (L 2)) = count x (w.take (L 1)) + count x (blockW w L 2) /\
    count x (w.take (L 3)) = count x (w.take (L 2)) + count x (blockW w L 3) := by
  have h1 := count_take_L_add_blockW d (i := 1) (by omega) (by omega) x
  have h2 := count_take_L_add_blockW d (i := 2) (by omega) (by omega) x
  have h3 := count_take_L_add_blockW d (i := 3) (by omega) (by omega) x
  exact And.intro h1.symm (And.intro h2.symm h3.symm)

/-- Helper: if `m < i < k - 1`, `count i (w.take (L m)) <= 2` when `count i w <= 4`. -/
private theorem count_high_in_prefix_m_le_two {k i : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hk : 6 <= k) (hmi : halfIdx k L < i) (hik : i < k - 1)
    (hcap : count i w <= 4) :
    count i (w.take (L (halfIdx k L))) <= 2 := by
  have h1 := blockW_count_self_ge_one d (i := i) (by omega) (by omega)
  have h2 : 1 <= count i (blockW w L (i + 1)) := by
    simpa using blockW_count_pred_ge_one d (i := i + 1) (by omega) (by omega)
  have hb := count_blocks2_le d (a := i) (b := i + 1) (by omega) (by omega) (by omega) i
  have hm := count_take_mono i (L_mono d (a := halfIdx k L) (b := i - 1) (by omega) (by omega)) w
  have hw := count_take_le i (L (i + 1)) w
  omega

/-- Helper for Lemma 3.3: exact counts for middle letters `m < i < k - 1` around `halfLen L m - 1`. -/
private theorem lemma3_3_mid_base {k : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hk : 6 <= k) (hcap : forall a, count a w <= 4)
    {i : Nat} (hmi : halfIdx k L < i) (hik1 : i < k - 1) :
    1 <= count i (hBlock w L (i + 1)) /\
    count i (w.take (L (halfIdx k L))) = 2 /\
    count i (w.take (halfLen L (halfIdx k L) - 1)) = 1 /\
    count i (slice w (halfLen L (halfIdx k L) - 1) (L (halfIdx k L))) = 1 := by
  let m := halfIdx k L
  have hmi' : m < i := hmi
  have hsp : 1 <= m /\ m <= k - 1 /\ L (m - 1) < halfLen L (k - 1) - 1 /\ halfLen L (k - 1) - 1 <= L m :=
    halfIdx_spec d (by omega)
  have hm_ge1 : 1 <= m := hsp.1; have hH_le_Lm : halfLen L (k - 1) - 1 <= L m := hsp.2.2.2
  have hhi_ge1 : 1 <= count i (hBlock w L (i + 1)) := by
    have heq := hBlock_count_eq d (i := i + 1) (by omega) (by omega) i
    have hbw : 1 <= count i (blockW w L (i + 1)) := by
      simpa using blockW_count_pred_ge_one d (i := i + 1) (by omega) (by omega)
    simp only [show Not (i = i + 1) by omega, Nat.add_sub_cancel, ite_true, ite_false] at heq; omega
  have hright_sm : 1 <= count i (slice w (halfLen L m - 1) (L m)) := by
    have hhi_sl := hBlock_eq_slice d (i := i + 1) (by omega) (by omega)
    have h1 := halfLen_mono d (a := m) (b := i) (by omega) (by omega)
    have h2 := halfLen_mono d (a := i) (b := i + 1) (by omega) (by omega)
    have h3 := halfLen_mono d (a := i + 1) (b := k - 1) (by omega) (by omega)
    rw [hhi_sl, Nat.add_sub_cancel] at hhi_ge1
    exact Nat.le_trans hhi_ge1 (count_slice_mono i w (by omega) (by omega) (by omega))
  have hsq := count_first_half_square d (i := m) (by omega) i
  simp only [show Not (m = i) by omega, ite_false, prefixP] at hsq
  have hsp_m := count_slice_add i w (Nat.zero_le (halfLen L m - 1))
    (Nat.le_of_lt (halfLen_pred_lt_L d (i := m) (by omega)))
  simp only [slice_zero] at hsp_m
  have hle2 : count i (w.take (L m)) <= 2 := count_high_in_prefix_m_le_two d hk hmi hik1 (hcap i)
  change 1 <= count i (hBlock w L (i + 1)) /\ count i (w.take (L m)) = 2 /\
    count i (w.take (halfLen L m - 1)) = 1 /\ count i (slice w (halfLen L m - 1) (L m)) = 1
  omega

/-- Helper for Lemma 3.3: eliminates the `(m = 2, j = 1)` branch using `hno_iso`. -/
private theorem lemma3_3_m2_j1_contra {k : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hk : 6 <= k) (he : w.length = L (k - 1))
    (hcap : forall a, count a w <= 4)
    (hno_iso : Not (count (k - 1) w = 1 /\ count (k - 1) (w.drop (w.length - 6)) = 1))
    (hm2 : halfIdx k L = 2) (hHk2_lt_L1 : halfLen L (k - 2) - 1 < L 1)
    (hL0_lt_H2 : L 0 < halfLen L 2 - 1) (hc2_h3 : 1 <= count 2 (hBlock w L 3))
    (hmid_in_w1 : forall i, 2 < i -> i < k - 1 -> count i (blockW w L 1) = 2) : False := by
  have hsp := halfIdx_spec d (by omega); rw [hm2] at hsp
  have hL1_lt_H : L 1 < halfLen L (k - 1) - 1 := hsp.2.2.1
  have hH_le_L2 : halfLen L (k - 1) - 1 <= L 2 := hsp.2.2.2
  have hc2_w1 : 2 <= count 2 (blockW w L 1) := by
    have hH3_le_L1 : halfLen L 3 - 1 <= L 1 := by
      have := halfLen_mono d (a := 3) (b := k - 2) (by omega) (by omega); omega
    have hc2_ge1 : 1 <= count 2 (blockW w L 1) := by
      rw [hBlock_eq_slice d (i := 3) (by omega) (by omega)] at hc2_h3
      rw [blockW_succ_eq_slice w L 0]; simp only [Nat.reduceSub] at hc2_h3
      exact Nat.le_trans hc2_h3 (count_slice_mono 2 w (by omega : L 0 <= halfLen L 2 - 1)
        (by have := halfLen_mono d (a := 2) (b := 3) (by omega) (by omega); omega) hH3_le_L1)
    have hmod2 := blockW_count_mod2 d (i := 1) (by omega) (by omega) 2
    simp only [show Not (2 = 0 \/ 2 = 1) by omega, ite_false] at hmod2; omega
  have hclast_eq1 : count (k - 1) w = 1 := by
    have hodd : count (k - 1) w % 2 = 1 := by
      have := prefixP_count_mod2 d (i := k - 1) (by omega) (k - 1)
      simp only [prefixP, <- he, List.take_length, ite_true] at this; exact this
    have hle4 := hcap (k - 1)
    by_cases hc1 : count (k - 1) w = 1
    . exact hc1
    . exfalso
      have hc3 : count (k - 1) w = 3 := by omega
      have hsqL := count_first_half_square d (i := k - 1) (by omega) (k - 1)
      simp only [ite_true, prefixP, <- he, List.take_length, hc3] at hsqL
      have haddL := count_take_L_add_blockW_last d (by omega) (k - 1)
      simp only [<- he, List.take_length] at haddL
      have hodd_l := blockW_count_mod2 d (i := k - 1) (by omega) (by omega) (k - 1)
      simp only [or_true, ite_true] at hodd_l
      have hH_le_Lk2 := L_mono d (a := 2) (b := k - 2) (by omega) (by omega)
      have hmono := count_take_mono (k - 1) (by omega : halfLen L (k - 1) - 1 <= L (k - 2)) w
      have hmono1 := count_take_mono (k - 1) (Nat.le_of_lt hL1_lt_H) w
      have hmod1 := prefixP_count_mod2 d (i := 1) (by omega) (k - 1)
      simp only [prefixP, show Not (k - 1 = 1) by omega, ite_false] at hmod1
      have haH := count_slice_add (k - 1) w (Nat.zero_le (L 1)) (Nat.le_of_lt hL1_lt_H)
      simp only [slice_zero] at haH
      have hc_hlast : 1 <= count (k - 1) (hBlock w L (k - 1)) := by
        rw [hBlock_eq_slice d (i := k - 1) (by omega) (by omega), show k - 1 - 1 = k - 2 by omega]
        exact Nat.le_trans (by omega : 1 <= count (k - 1) (slice w (L 1) (halfLen L (k - 1) - 1)))
          (count_slice_mono (k - 1) w (by omega : halfLen L (k - 2) - 1 <= L 1)
            (Nat.le_of_lt hL1_lt_H) (Nat.le_refl _))
      have heq_h := hBlock_count_eq d (i := k - 1) (by omega) (by omega) (k - 1)
      simp only [ite_true, show Not (k - 1 = k - 1 - 1) by omega, ite_false] at heq_h; omega
  have hlen_last_le6 : (blockW w L (k - 1)).length <= 6 := by
    have hw_last : WordOver k (blockW w L (k - 1)) := by
      rw [blockW_eq_slice w L (by omega)]; exact wordOver_slice d.wordOver
    rw [<- sumRange_count_eq_length hw_last]
    let ub (a : Nat) : Nat :=
      if a = 0 then 2 else if a = 1 then 2 else if a = k - 2 then 1 else if a = k - 1 then 1 else 0
    have hub_le : forall a, a < k -> count a (blockW w L (k - 1)) <= ub a := by
      intro a ha; simp only [ub]
      have haddL := count_take_L_add_blockW_last d (by omega) a
      simp only [<- he, List.take_length] at haddL; have h4 := hcap a
      by_cases ha0 : a = 0
      . subst ha0; simp only [ite_true]
        have hw0 : count 0 (blockW w L 0) = 1 := by rw [blockW_zero_eq d (by omega)]; rfl
        have hw1 : 1 <= count 0 (blockW w L 1) := by
          simpa using blockW_count_pred_ge_one d (i := 1) (by omega) (by omega)
        have ha1 : count 0 (blockW w L 0) + count 0 (blockW w L 1) = count 0 (w.take (L 1)) :=
          count_take_L_add_blockW d (i := 1) (by omega) (by omega) 0
        have hm := count_take_mono 0 (L_mono d (a := 1) (b := k - 2) (by omega) (by omega)) w; omega
      . simp only [ha0, ite_false]
        by_cases ha1 : a = 1
        . subst ha1; simp only [ite_true]
          have hw1 := blockW_count_self_ge_one d (i := 1) (by omega) (by omega)
          have hw2 : 1 <= count 1 (blockW w L 2) := by
            simpa using blockW_count_pred_ge_one d (i := 2) (by omega) (by omega)
          have hb := count_blocks2_le d (a := 1) (b := 2) (by omega) (by omega) (by omega) 1
          have hm := count_take_mono 1 (L_mono d (a := 2) (b := k - 2) (by omega) (by omega)) w; omega
        . simp only [ha1, ite_false]
          by_cases ha2 : a = 2
          . subst ha2
            simp only [show Not (2 = k - 2) by omega, show Not (2 = k - 1) by omega, ite_false]
            have hw2 := blockW_count_self_ge_one d (i := 2) (by omega) (by omega)
            have hw3 : 1 <= count 2 (blockW w L 3) := by
              simpa using blockW_count_pred_ge_one d (i := 3) (by omega) (by omega)
            have hb := count_blocks3_le d (a := 1) (b := 2) (c := 3) (by omega) (by omega)
              (by omega) (by omega) 2
            have hm := count_take_mono 2 (L_mono d (a := 3) (b := k - 2) (by omega) (by omega)) w; omega
          . by_cases hak1 : a = k - 1
            . subst hak1; simp only [show Not (k - 1 = k - 2) by omega, ite_false, ite_true]; omega
            . by_cases hak2 : a = k - 2
              . subst hak2; simp only [ite_true]
                have h1 := blockW_count_self_ge_one d (i := k - 2) (by omega) (by omega)
                have hinfo := hmid_in_w1 (k - 2) (by omega) (by omega)
                have hb := count_blocks2_le d (a := 1) (b := k - 2) (by omega) (by omega) (by omega) (k - 2); omega
              . simp only [hak2, hak1, ite_false]
                have hinfo := hmid_in_w1 a (by omega) (by omega)
                have hba := blockW_count_self_ge_one d (i := a) (by omega) (by omega)
                have hba1 : 1 <= count a (blockW w L (a + 1)) := by
                  simpa using blockW_count_pred_ge_one d (i := a + 1) (by omega) (by omega)
                have hb := count_blocks3_le d (a := 1) (b := a) (c := a + 1) (by omega)
                  (by omega) (by omega) (by omega) a
                have hm := count_take_mono a (L_mono d (a := a + 1) (b := k - 2) (by omega) (by omega)) w; omega
    have hsum_le := sumRange_mono hub_le
    let ub2 (a : Nat) : Nat :=
      (if a = 0 then 2 else 0) + (if a = 1 then 2 else 0) +
      (if a = k - 2 then 1 else 0) + (if a = k - 1 then 1 else 0)
    have hpt : forall a, a < k -> ub a <= ub2 a := by
      intro a _; simp only [ub, ub2]; repeat (first | omega | split)
    have hs := sumRange_mono hpt; simp only [ub2] at hs
    rw [sumRange_add, sumRange_add, sumRange_add, sumRange_ite_eq_rev k 0 2 (by omega),
        sumRange_ite_eq_rev k 1 2 (by omega), sumRange_ite_eq_rev k (k - 2) 1 (by omega),
        sumRange_ite_eq_rev k (k - 1) 1 (by omega)] at hs
    omega
  have hdrop_cnt : count (k - 1) (w.drop (w.length - 6)) = 1 := by
    have hlen_l := blockW_len_eq d (i := k - 1) (by omega) (by omega)
    have hge1 := blockW_count_self_ge_one d (i := k - 1) (by omega) (by omega)
    have hle_L := L_mono d (a := k - 1 - 1) (b := k - 1) (by omega) (by omega)
    rw [drop_eq_slice]
    have hmono : count (k - 1) (blockW w L (k - 1)) <= count (k - 1) (slice w (w.length - 6) w.length) := by
      rw [blockW_eq_slice w L (by omega), <- he]
      exact count_slice_mono (k - 1) w (by omega) (by omega) (Nat.le_refl _)
    have hle1 := count_slice_le_count (k - 1) w (w.length - 6) w.length; omega
  exact hno_iso (And.intro hclast_eq1 hdrop_cnt)

/-- Helper for Lemma 3.3: forces the middle-letter carrier block `w_j` to satisfy `j = m`. -/
private theorem lemma3_3_j_eq_m {k : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hk : 6 <= k) (he : w.length = L (k - 1))
    (hcap : forall a, count a w <= 4)
    (hno_iso : Not (count (k - 1) w = 1 /\ count (k - 1) (w.drop (w.length - 6)) = 1)) :
    L (halfIdx k L - 1) < halfLen L (halfIdx k L) - 1 /\
    (forall i, halfIdx k L < i -> i < k - 1 ->
      count i (blockW w L (halfIdx k L)) = 2 /\
      count i (w.take (L (halfIdx k L - 1))) = 0 /\
      count i (slice w (L (halfIdx k L - 1)) (halfLen L (halfIdx k L) - 1)) = 1 /\
      count i (hBlock w L (i + 1)) = 1) /\
    1 <= count (halfIdx k L) (hBlock w L (halfIdx k L + 1)) := by
  let m := halfIdx k L
  have hsp : 1 <= m /\ m <= k - 1 /\ L (m - 1) < halfLen L (k - 1) - 1 /\ halfLen L (k - 1) - 1 <= L m :=
    halfIdx_spec d (by omega)
  have hm_le3 : m <= 3 := lemma3_3_m_le_3 d hk hcap; have hm_ge1 : 1 <= m := hsp.1
  have hH_le_Lm : halfLen L (k - 1) - 1 <= L m := hsp.2.2.2
  have hL_pred_lt_H : L (m - 1) < halfLen L (k - 1) - 1 := hsp.2.2.1
  have hex_j : exists j, 1 <= j /\ j <= m /\ count (k - 2) (blockW w L j) = 2 /\
      L (j - 1) < halfLen L m - 1 /\ halfLen L (k - 2) - 1 < L j := by
    have hk2 : 1 <= count (k - 2) (hBlock w L (k - 2 + 1)) /\ count (k - 2) (w.take (L m)) = 2 /\
        count (k - 2) (w.take (halfLen L m - 1)) = 1 /\
        count (k - 2) (slice w (halfLen L m - 1) (L m)) = 1 :=
      lemma3_3_mid_base d hk hcap (i := k - 2) (by omega) (by omega)
    have hk2_w0 : count (k - 2) (blockW w L 0) = 0 := by
      rw [blockW_zero_eq d (by omega)]; simp only [count_singleton]; split <;> omega
    have hs3 := count_take_L_split_3 d (by omega) (k - 2)
    have hmod_r (r : Nat) (hr1 : 1 <= r) (hrm : r <= m) : count (k - 2) (blockW w L r) % 2 = 0 := by
      have hm' := blockW_count_mod2 d hr1 (by omega) (k - 2)
      simp only [show Not (k - 2 = r - 1 \/ k - 2 = r) by omega, ite_false] at hm'; exact hm'
    have hbounds (j : Nat) (hj1 : 1 <= j) (hjm : j <= m) (hcj : count (k - 2) (blockW w L j) = 2) :
        L (j - 1) < halfLen L m - 1 /\ halfLen L (k - 2) - 1 < L j := by
      have ha1 := count_take_L_add_blockW d hj1 (by omega) (k - 2)
      have ha2 := count_slice_add (k - 2) w (Nat.zero_le (L j)) (L_mono d hjm (by omega))
      simp only [slice_zero] at ha2
      have hbefore0 : count (k - 2) (w.take (L (j - 1))) = 0 := by omega
      have hafter0 : count (k - 2) (slice w (L j) (L m)) = 0 := by omega
      constructor
      . by_cases hlt : L (j - 1) < halfLen L m - 1
        . exact hlt
        . exfalso; have := count_take_mono (k - 2) (by omega : halfLen L m - 1 <= L (j - 1)) w; omega
      . by_cases hlt : halfLen L (k - 2) - 1 < L j
        . exact hlt
        . exfalso
          have hhi := hk2.1
          rw [show k - 2 + 1 = k - 1 by omega, hBlock_eq_slice d (i := k - 1) (by omega) (by omega),
              show k - 1 - 1 = k - 2 by omega] at hhi
          have hle := count_slice_mono (k - 2) w (by omega : L j <= halfLen L (k - 2) - 1)
            (by have := halfLen_mono d (a := k - 2) (b := k - 1) (by omega) (by omega); omega) hH_le_Lm
          omega
    have mk (j : Nat) (hj1 : 1 <= j) (hjm : j <= m) (hcj : count (k - 2) (blockW w L j) = 2) :
        exists j, 1 <= j /\ j <= m /\ count (k - 2) (blockW w L j) = 2 /\
          L (j - 1) < halfLen L m - 1 /\ halfLen L (k - 2) - 1 < L j :=
      Exists.intro j (And.intro hj1 (And.intro hjm (And.intro hcj (hbounds j hj1 hjm hcj))))
    have he1 := hmod_r 1 (by omega) (by omega)
    by_cases hc1 : count (k - 2) (blockW w L 1) = 2
    . exact mk 1 (by omega) (by omega) hc1
    . by_cases hm1 : m = 1
      . rw [hm1] at hk2; omega
      . have he2 := hmod_r 2 (by omega) (by omega)
        by_cases hc2 : count (k - 2) (blockW w L 2) = 2
        . exact mk 2 (by omega) (by omega) hc2
        . by_cases hm2 : m = 2
          . rw [hm2] at hk2; omega
          . have hm3 : m = 3 := by omega
            have he3 := hmod_r 3 (by omega) (by omega)
            rw [hm3] at hk2; exact mk 3 (by omega) (by omega) (by omega)
  cases hex_j with
  | intro j hj =>
      have hj1 : 1 <= j := hj.1; have hjm : j <= m := hj.2.1
      have hLj_pred_lt : L (j - 1) < halfLen L m - 1 := hj.2.2.2.1
      have hHk2_lt_Lj : halfLen L (k - 2) - 1 < L j := hj.2.2.2.2
      have hmid_in_wj : forall i, m < i -> i < k - 1 ->
          count i (blockW w L j) = 2 /\ count i (w.take (L (j - 1))) = 0 /\
          count i (slice w (L (j - 1)) (halfLen L m - 1)) = 1 /\ count i (hBlock w L (i + 1)) = 1 := by
        intro i hmi hik1
        have hb : 1 <= count i (hBlock w L (i + 1)) /\ count i (w.take (L m)) = 2 /\
            count i (w.take (halfLen L m - 1)) = 1 /\
            count i (slice w (halfLen L m - 1) (L m)) = 1 :=
          lemma3_3_mid_base d hk hcap hmi hik1
        have hhi_sl := hBlock_eq_slice d (i := i + 1) (by omega) (by omega)
        simp only [Nat.add_sub_cancel] at hhi_sl
        have hhi_in_wj : 1 <= count i (blockW w L j) := by
          by_cases hik2 : i = k - 2
          . rw [hik2]; have := hj.2.2.1; omega
          . have hHi1 := halfLen_mono d (a := i + 1) (b := k - 2) (by omega) (by omega)
            have hHm := halfLen_mono d (a := m) (b := i) (by omega) (by omega)
            have hHi := halfLen_mono d (a := i) (b := i + 1) (by omega) (by omega)
            have h1 := hb.1; rw [hhi_sl] at h1; rw [blockW_eq_slice w L hj1]
            exact Nat.le_trans h1 (count_slice_mono i w (by omega) (by omega)
              (by omega : halfLen L (i + 1) - 1 <= L j))
        have hmod_j : count i (blockW w L j) % 2 = 0 := by
          have hm' := blockW_count_mod2 d hj1 (by omega) i
          simp only [show Not (i = j - 1 \/ i = j) by omega, ite_false] at hm'; exact hm'
        have ha1 := count_take_L_add_blockW d hj1 (by omega) i
        have ha2 := count_slice_add i w (Nat.zero_le (L j)) (L_mono d hjm (by omega))
        simp only [slice_zero] at ha2
        have hcwj : count i (blockW w L j) = 2 := by omega
        have hpre0 : count i (w.take (L (j - 1))) = 0 := by omega
        have ha3 := count_slice_add i w (Nat.zero_le (L (j - 1))) (Nat.le_of_lt hLj_pred_lt)
        simp only [slice_zero] at ha3
        have hhi_le1 : count i (hBlock w L (i + 1)) <= 1 := by
          rw [hhi_sl]
          have h1 := halfLen_mono d (a := m) (b := i) (by omega) (by omega)
          have h2 := halfLen_mono d (a := i) (b := i + 1) (by omega) (by omega)
          have h3 := halfLen_mono d (a := i + 1) (b := k - 1) (by omega) (by omega)
          have hle_r := count_slice_mono i w (by omega : halfLen L m - 1 <= halfLen L i - 1)
            (by omega : halfLen L i - 1 <= halfLen L (i + 1) - 1)
            (by omega : halfLen L (i + 1) - 1 <= L m)
          omega
        exact And.intro hcwj (And.intro hpre0 (And.intro (by omega) (by omega)))
      have hLj_pred_lt_Hj : L (j - 1) < halfLen L j - 1 := by
        have hm1_info := hmid_in_wj (m + 1) (by omega) (by omega)
        have hsq_j := count_first_half_square d (i := j) (by omega) (m + 1)
        simp only [show Not (j = m + 1) by omega, ite_false, prefixP] at hsq_j
        have ha1 := count_take_L_add_blockW d hj1 (by omega) (m + 1)
        by_cases hlt : L (j - 1) < halfLen L j - 1
        . exact hlt
        . exfalso; have := count_take_mono (m + 1) (by omega : halfLen L j - 1 <= L (j - 1)) w; omega
      have hm_in_hm1 : 1 <= count m (hBlock w L (m + 1)) := by
        have heq := hBlock_count_eq d (i := m + 1) (by omega) (by omega) m
        have hbw : 1 <= count m (blockW w L (m + 1)) := by
          simpa using blockW_count_pred_ge_one d (i := m + 1) (by omega) (by omega)
        simp only [show Not (m = m + 1) by omega, Nat.add_sub_cancel, ite_true, ite_false] at heq; omega
      have hjeq : j = m := by
        by_cases hjm_eq : j = m
        . exact hjm_eq
        . exfalso
          by_cases hm3 : m = 3
          . by_cases hj_1 : j = 1
            . have hL1_gt : halfLen L (k - 2) - 1 < L 1 := by rw [hj_1] at hHk2_lt_Lj; exact hHk2_lt_Lj
              have hL2_lt : L 2 < halfLen L (k - 1) - 1 := by rw [hm3] at hL_pred_lt_H; exact hL_pred_lt_H
              have hc2_w2 := blockW_count_self_ge_one d (i := 2) (by omega) (by omega)
              have hc2_hlast : 1 <= count 2 (hBlock w L (k - 1)) := by
                rw [hBlock_eq_slice d (i := k - 1) (by omega) (by omega), show k - 1 - 1 = k - 2 by omega]
                rw [blockW_succ_eq_slice w L 1] at hc2_w2
                exact Nat.le_trans hc2_w2 (count_slice_mono 2 w (by omega : halfLen L (k - 2) - 1 <= L 1)
                  (L_mono d (a := 1) (b := 2) (by omega) (by omega)) (by omega : L 2 <= halfLen L (k - 1) - 1))
              have hc2_wlast : 2 <= count 2 (blockW w L (k - 1)) := by
                have heq := hBlock_count_eq d (i := k - 1) (by omega) (by omega) 2
                simp only [show Not (2 = k - 1) by omega, show Not (2 = k - 1 - 1) by omega, ite_false] at heq
                omega
              have hc2_w3 : 1 <= count 2 (blockW w L 3) := by
                simpa using blockW_count_pred_ge_one d (i := 3) (by omega) (by omega)
              have hadd2 := count_take_L_add_blockW d (i := 2) (by omega) (by omega) 2
              have hadd3 := count_take_L_add_blockW d (i := 3) (by omega) (by omega) 2
              simp only [Nat.reduceSub] at hadd2 hadd3
              have hmono3 := count_take_mono 2 (L_mono d (a := 3) (b := k - 2) (by omega) (by omega)) w
              have haddL := count_take_L_add_blockW_last d (by omega) 2
              have hle4 := Nat.le_trans (count_take_le 2 (L (k - 1)) w) (hcap 2)
              have hH3_le_L1 : halfLen L 3 - 1 <= L 1 := by
                have := halfLen_mono d (a := 3) (b := k - 2) (by omega) (by omega); omega
              have hsq3 := count_first_half_square d (i := 3) (by omega) 2
              have hne32 : Not (3 = 2) := by omega
              simp only [hne32, ite_false, prefixP] at hsq3
              have hmono := count_take_mono 2 hH3_le_L1 w
              omega
            . have hj2 : j = 2 := by omega
              have hL1_lt_H2 : L 1 < halfLen L 2 - 1 := by rw [hj2] at hLj_pred_lt_Hj; exact hLj_pred_lt_Hj
              have hc0_w0 : count 0 (blockW w L 0) = 1 := by rw [blockW_zero_eq d (by omega)]; rfl
              have hc0_w1 : 1 <= count 0 (blockW w L 1) := by
                simpa using blockW_count_pred_ge_one d (i := 1) (by omega) (by omega)
              have hadd1 : count 0 (blockW w L 0) + count 0 (blockW w L 1) = count 0 (w.take (L 1)) :=
                count_take_L_add_blockW d (i := 1) (by omega) (by omega) 0
              have hm1 := count_take_mono 0 (Nat.le_of_lt hL1_lt_H2) w
              have hsq2 := count_first_half_square d (i := 2) (by omega) 0
              have hne20 : Not (2 = 0) := by omega
              simp only [hne20, ite_false, prefixP] at hsq2
              have hL2_lt_H : L 2 < halfLen L (k - 1) - 1 := by rw [hm3] at hL_pred_lt_H; exact hL_pred_lt_H
              have hm2 := count_take_mono 0 (Nat.le_of_lt hL2_lt_H) w
              have hsqL := count_first_half_square d (i := k - 1) (by omega) 0
              have hneL0 : Not (k - 1 = 0) := by omega
              simp only [hneL0, ite_false, prefixP] at hsqL
              have hle4 := Nat.le_trans (count_take_le 0 (L (k - 1)) w) (hcap 0)
              omega
          . have hm2 : m = 2 := by omega
            have hj1' : j = 1 := by omega
            exact lemma3_3_m2_j1_contra d hk he hcap hno_iso hm2
              (by rw [hj1'] at hHk2_lt_Lj; exact hHk2_lt_Lj)
              (by rw [hm2, hj1'] at hLj_pred_lt; exact hLj_pred_lt)
              (by rw [hm2] at hm_in_hm1; exact hm_in_hm1)
              (fun i h2i hik1 => by have h := hmid_in_wj i (by omega) hik1; rw [hj1'] at h; exact h.1)
      rw [hjeq] at hLj_pred_lt_Hj hmid_in_wj
      exact And.intro hLj_pred_lt_Hj (And.intro hmid_in_wj hm_in_hm1)

/-- Helper for Lemma 3.3: outside `w_m`, every non-diagonal letter (other than `m - 1`) has count
    `0` in `w_r`, and both `r - 1` and `r` have count exactly `1` in `w_r`. -/
private theorem lemma3_3_block_counts {k : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hk : 6 <= k) (he : w.length = L (k - 1))
    (hcap : forall a, count a w <= 4)
    (hLj_pred_lt_Hj : L (halfIdx k L - 1) < halfLen L (halfIdx k L) - 1)
    (hmid_in_wm : forall i, halfIdx k L < i -> i < k - 1 -> count i (blockW w L (halfIdx k L)) = 2)
    (hm_in_hm1 : 1 <= count (halfIdx k L) (hBlock w L (halfIdx k L + 1))) :
    (forall r x, 1 <= r -> r < k -> Not (r = halfIdx k L) ->
      x < k -> Not (x = r - 1) -> Not (x = r) -> Not (x = halfIdx k L - 1) ->
      count x (blockW w L r) = 0) /\
    (forall r, 1 <= r -> r < k -> Not (r = halfIdx k L) ->
      count (r - 1) (blockW w L r) = 1 /\ count r (blockW w L r) = 1) := by
  let m := halfIdx k L
  have hsp : 1 <= m /\ m <= k - 1 /\ L (m - 1) < halfLen L (k - 1) - 1 /\ halfLen L (k - 1) - 1 <= L m :=
    halfIdx_spec d (by omega)
  have hm_le3 : m <= 3 := lemma3_3_m_le_3 d hk hcap
  have hm_ge1 : 1 <= m := hsp.1
  have hH_le_Lm : halfLen L (k - 1) - 1 <= L m := hsp.2.2.2
  have hL_pred_lt_H : L (m - 1) < halfLen L (k - 1) - 1 := hsp.2.2.1
  have hLj_lt : L (m - 1) < halfLen L m - 1 := hLj_pred_lt_Hj
  have hm1_in : 1 <= count m (hBlock w L (m + 1)) := hm_in_hm1
  have h0_accounted (r : Nat) (hr1 : 1 <= r) (hrk : r < k) (hrm : Not (r = m))
      (hr1' : Not (r = 1)) (hm2 : 2 <= m) : count 0 (blockW w L r) = 0 := by
    have hL1_lt_Hm : L 1 < halfLen L m - 1 :=
      Nat.lt_of_le_of_lt (L_mono d (a := 1) (b := m - 1) (by omega) (by omega)) hLj_lt
    have hc0_w0 : count 0 (blockW w L 0) = 1 := by rw [blockW_zero_eq d (by omega)]; rfl
    have hc0_w1 : 1 <= count 0 (blockW w L 1) := by
      simpa using blockW_count_pred_ge_one d (i := 1) (by omega) (by omega)
    have ha1 : count 0 (blockW w L 0) + count 0 (blockW w L 1) = count 0 (w.take (L 1)) :=
      count_take_L_add_blockW d (i := 1) (by omega) (by omega) 0
    have hmH := count_take_mono 0 (Nat.le_of_lt hL1_lt_Hm) w
    have hsq := count_first_half_square d (i := m) (by omega) 0
    have hne : Not (m = 0) := by omega
    simp only [hne, ite_false, prefixP] at hsq
    have h4 := Nat.le_trans (count_take_le 0 (L m) w) (hcap 0)
    have har := count_take_L_add_blockW d hr1 hrk 0
    by_cases hlt : r < m
    . have hm_l := count_take_mono 0 (L_mono d (a := 1) (b := r - 1) (by omega) (by omega)) w
      have hm_r := count_take_mono 0
        (Nat.le_of_lt (Nat.lt_of_le_of_lt (L_mono d (a := r) (b := m - 1) (by omega) (by omega)) hLj_lt)) w
      omega
    . have hm_l := count_take_mono 0 (L_mono d (a := m) (b := r - 1) (by omega) (by omega)) w
      have hleW := count_take_le 0 (L r) w
      have hc4 := hcap 0; omega
  have h1_accounted (r : Nat) (hr1 : 1 <= r) (hrk : r < k) (hrm : Not (r = m))
      (hr1' : Not (r = 1)) (hr2' : Not (r = 2)) (hm3 : m = 3) : count 1 (blockW w L r) = 0 := by
    have hL2_lt_H3 : L 2 < halfLen L 3 - 1 := by rw [hm3] at hLj_lt; exact hLj_lt
    have hw1 := blockW_count_self_ge_one d (i := 1) (by omega) (by omega)
    have hw2 : 1 <= count 1 (blockW w L 2) := by
      simpa using blockW_count_pred_ge_one d (i := 2) (by omega) (by omega)
    have hb := count_blocks2_le d (a := 1) (b := 2) (by omega) (by omega) (by omega) 1
    have hmH := count_take_mono 1 (Nat.le_of_lt hL2_lt_H3) w
    have hsq := count_first_half_square d (i := 3) (by omega) 1
    have hne : Not (3 = 1) := by omega
    simp only [hne, ite_false, prefixP] at hsq
    have h4 := Nat.le_trans (count_take_le 1 (L 3) w) (hcap 1)
    have har := count_take_L_add_blockW d hr1 hrk 1
    have hm_l := count_take_mono 1 (L_mono d (a := 3) (b := r - 1) (by omega) (by omega)) w
    have hleW := count_take_le 1 (L r) w
    have hc4 := hcap 1; omega
  constructor
  . intro r x hr1 hrk hrm hxk hxr1 hxr hxmp
    have hrm' : Not (r = m) := hrm
    have hxmp' : Not (x = m - 1) := hxmp
    have hmod := blockW_count_mod2 d hr1 hrk x
    have hne : Not (x = r - 1 \/ x = r) := by omega
    simp only [hne, ite_false] at hmod
    by_cases hpos : 2 <= count x (blockW w L r)
    . exfalso
      have h4 := hcap x
      by_cases hx_mid : m < x /\ x < k - 1
      . have hinfo : count x (blockW w L m) = 2 := hmid_in_wm x hx_mid.1 hx_mid.2
        have hbx := blockW_count_self_ge_one d (i := x) (by omega) (by omega)
        have hbx1 : 1 <= count x (blockW w L (x + 1)) := by
          simpa using blockW_count_pred_ge_one d (i := x + 1) (by omega) (by omega)
        by_cases hrm_lt : r < m
        . have := count_blocks4_le d (a := r) (b := m) (c := x) (d0 := x + 1)
            hr1 hrm_lt hx_mid.1 (Nat.lt_succ_self x) (by omega) x
          omega
        . by_cases hrx_lt : r < x
          . have := count_blocks4_le d (a := m) (b := r) (c := x) (d0 := x + 1)
              hm_ge1 (by omega) hrx_lt (Nat.lt_succ_self x) (by omega) x
            omega
          . have := count_blocks4_le d (a := m) (b := x) (c := x + 1) (d0 := r)
              hm_ge1 hx_mid.1 (Nat.lt_succ_self x) (by omega) hrk x
            omega
      . by_cases hx0 : x = 0
        . subst hx0; have := h0_accounted r hr1 hrk hrm' (by omega) (by omega); omega
        . by_cases hx1 : x = 1 /\ Not (m = 1)
          . rw [hx1.1] at hpos; have := h1_accounted r hr1 hrk hrm' (by omega) (by omega) (by omega); omega
          . by_cases hxm : x = m
            . subst hxm
              have hsqL := count_first_half_square d (i := k - 1) (by omega) m
              have hneLm : Not (k - 1 = m) := by omega
              simp only [hneLm, ite_false, prefixP, <- he, List.take_length] at hsqL
              by_cases hlt : r < m
              . have har := count_take_L_add_blockW d hr1 hrk m
                have hm_r := count_take_mono m (Nat.le_of_lt
                  (Nat.lt_of_le_of_lt (L_mono d (a := r) (b := m - 1) (by omega) (by omega)) hLj_lt)) w
                have hhm_sl := hBlock_eq_slice d (i := m + 1) (by omega) (by omega)
                simp only [Nat.add_sub_cancel] at hhm_sl
                have hle_mm1 : halfLen L m - 1 <= halfLen L (m + 1) - 1 := by
                  have := halfLen_mono d (a := m) (b := m + 1) (by omega) (by omega); omega
                have ha3 := count_slice_add m w (Nat.zero_le (halfLen L m - 1)) hle_mm1
                simp only [slice_zero, <- hhm_sl] at ha3
                have hle_m1k : halfLen L (m + 1) - 1 <= halfLen L (k - 1) - 1 := by
                  have := halfLen_mono d (a := m + 1) (b := k - 1) (by omega) (by omega); omega
                have hmH := count_take_mono m hle_m1k w
                omega
              . have hbm1 : 1 <= count m (blockW w L (m + 1)) := by
                  simpa using blockW_count_pred_ge_one d (i := m + 1) (by omega) (by omega)
                have hb := count_blocks2_le d (a := m + 1) (b := r) (by omega) (by omega) hrk m
                simp only [Nat.add_sub_cancel] at hb
                have hmH := count_take_mono m hH_le_Lm w
                have hmEnd := count_take_mono m (L_mono d (a := r) (b := k - 1) (by omega) (by omega)) w
                simp only [<- he, List.take_length] at hmEnd
                omega
            . have hxk1 : x = k - 1 := by omega
              subst hxk1
              have hsqL := count_first_half_square d (i := k - 1) (by omega) (k - 1)
              simp only [ite_true, prefixP, <- he, List.take_length] at hsqL
              by_cases hlt : r < m
              . have har := count_take_L_add_blockW d hr1 hrk (k - 1)
                have hleH : L r <= halfLen L (k - 1) - 1 :=
                  Nat.le_trans (L_mono d (a := r) (b := m - 1) (by omega) (by omega)) (Nat.le_of_lt hL_pred_lt_H)
                have hmH := count_take_mono (k - 1) hleH w
                omega
              . have hhr : 1 <= count (k - 1) (hBlock w L r) := by
                  have heq_h := hBlock_count_eq d hr1 hrk (k - 1)
                  simp only [hxr, hxr1, ite_false] at heq_h; omega
                have hcm_ge1 : 1 <= count (k - 1) (blockW w L m) := by
                  rw [hBlock_eq_slice d hr1 hrk] at hhr
                  rw [blockW_eq_slice w L hm_ge1]
                  have h1 : L (m - 1) <= halfLen L (r - 1) - 1 := by
                    have := halfLen_mono d (a := m) (b := r - 1) (by omega) (by omega); omega
                  have h2 : halfLen L (r - 1) - 1 <= halfLen L r - 1 := by
                    have := halfLen_mono d (a := r - 1) (b := r) (by omega) hrk; omega
                  have h3 : halfLen L r - 1 <= L m := by
                    have := halfLen_mono d (a := r) (b := k - 1) (by omega) (by omega); omega
                  exact Nat.le_trans hhr (count_slice_mono (k - 1) w h1 h2 h3)
                have hcm_mod := blockW_count_mod2 d hm_ge1 (by omega) (k - 1)
                have hnem : Not (k - 1 = m - 1 \/ k - 1 = m) := by omega
                simp only [hnem, ite_false] at hcm_mod
                have hcl := blockW_count_self_ge_one d (i := k - 1) (by omega) (by omega)
                have hb := count_blocks3_le d (a := m) (b := r) (c := k - 1)
                  hm_ge1 (by omega) (by omega) (by omega) (k - 1)
                simp only [<- he, List.take_length] at hb
                omega
    . omega
  . intro r hr1 hrk hrm
    have hrm' : Not (r = m) := hrm
    have h1ge := blockW_count_pred_ge_one d hr1 hrk
    have h2ge := blockW_count_self_ge_one d hr1 hrk
    have hm1 := blockW_count_mod2 d hr1 hrk (r - 1)
    have hm2 := blockW_count_mod2 d hr1 hrk r
    simp only [true_or, or_true, ite_true] at hm1 hm2
    have hcap3 (x : Nat) (hx1 : x = r - 1 \/ x = r) (h3 : 3 <= count x (blockW w L r)) : False := by
      have h4 := hcap x
      by_cases hlt : r < m
      . have har := count_take_L_add_blockW d hr1 hrk x
        have hmH := count_take_mono x
          (Nat.le_trans (L_mono d (a := r) (b := m - 1) (by omega) (by omega)) (Nat.le_of_lt hL_pred_lt_H)) w
        have hsqL := count_first_half_square d (i := k - 1) (by omega) x
        have hneL : Not (k - 1 = x) := by omega
        simp only [hneL, ite_false, prefixP, <- he, List.take_length] at hsqL
        omega
      . have hheq := hBlock_count_eq d hr1 hrk x
        have hle_take : count x (hBlock w L r) <= count x (w.take (L m)) := by
          rw [hBlock_eq_slice d hr1 hrk]
          have h1 : halfLen L (r - 1) - 1 <= halfLen L r - 1 := by
            have := halfLen_mono d (a := r - 1) (b := r) (by omega) hrk; omega
          have h2 : halfLen L r - 1 <= L m := by
            have := halfLen_mono d (a := r) (b := k - 1) (by omega) (by omega); omega
          have hle := count_slice_mono x w (Nat.zero_le (halfLen L (r - 1) - 1)) h1 h2
          simpa only [slice_zero] using hle
        have har := count_take_L_add_blockW d hr1 hrk x
        have hmm := count_take_mono x (L_mono d (a := m) (b := r - 1) (by omega) (by omega)) w
        cases hx1 with
        | inl hxp =>
            subst hxp
            have hne : Not (r - 1 = r) := by omega
            simp only [hne, ite_false, ite_true] at hheq
            have hleW := count_take_le (r - 1) (L r) w; omega
        | inr hxr =>
            rw [hxr] at hheq h3 har hmm h4 hle_take
            have hne : Not (r = r - 1) := by omega
            simp only [hne, ite_false, ite_true] at hheq
            by_cases hrk1 : r = k - 1
            . subst hrk1
              have hsqL := count_first_half_square d (i := k - 1) (by omega) (k - 1)
              simp only [ite_true, prefixP, <- he, List.take_length] at hsqL
              have hmH := count_take_mono (k - 1)
                (Nat.le_trans hH_le_Lm (L_mono d (a := m) (b := k - 2) (by omega) (by omega))) w
              have hsub : k - 1 - 1 = k - 2 := by omega
              simp only [<- he, List.take_length, hsub] at har; omega
            . have hbr1 : 1 <= count r (blockW w L (r + 1)) := by
                simpa using blockW_count_pred_ge_one d (i := r + 1) (by omega) (by omega)
              have ha3 := count_take_L_add_blockW d (i := r + 1) (by omega) (by omega) r
              simp only [Nat.add_sub_cancel] at ha3
              have hleW := count_take_le r (L (r + 1)) w; omega
    constructor
    . by_cases h3 : 3 <= count (r - 1) (blockW w L r)
      . exact absurd (hcap3 _ (Or.inl rfl) h3) id
      . omega
    . by_cases h3 : 3 <= count r (blockW w L r)
      . exact absurd (hcap3 _ (Or.inr rfl) h3) id
      . omega

/-- Lemma 3.3 (Section 3, pp. 6-7): full structural characterization of `<= 4` left-maximal
    words over `Sigma_k` (`k >= 6`) without a single `k - 1` in the last 6 letters. -/
theorem lemma3_3 {k : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hk : 6 <= k)
    (he : w.length = L (k - 1))
    (hcap : forall a, count a w <= 4)
    (hno_iso : Not (count (k - 1) w = 1 /\ count (k - 1) (w.drop (w.length - 6)) = 1)) :
    Lemma33Result k w L := by
  let m := halfIdx k L
  have hsp : 1 <= m /\ m <= k - 1 /\ L (m - 1) < halfLen L (k - 1) - 1 /\ halfLen L (k - 1) - 1 <= L m :=
    halfIdx_spec d (by omega)
  have hm_le3 : m <= 3 := lemma3_3_m_le_3 d hk hcap
  have hm_ge1 : 1 <= m := hsp.1
  have hH_le_Lm : halfLen L (k - 1) - 1 <= L m := hsp.2.2.2
  have hL_pred_lt_H : L (m - 1) < halfLen L (k - 1) - 1 := hsp.2.2.1
  have hjm_res := lemma3_3_j_eq_m d hk he hcap hno_iso
  have hLj_pred_lt_Hj : L (m - 1) < halfLen L m - 1 := hjm_res.1
  have hmid_in_wj := hjm_res.2.1
  have hm_in_hm1 : 1 <= count m (hBlock w L (m + 1)) := hjm_res.2.2
  have hbc := lemma3_3_block_counts d hk he hcap hLj_pred_lt_Hj
    (fun i h1 h2 => (hmid_in_wj i h1 h2).1) hm_in_hm1
  have hno_extra_other := hbc.1
  have hdiag_one := hbc.2
  have hlen_of_r (r : Nat) (hr1 : 1 <= r) (hrk : r < k) (hrm : Not (r = m)) :
      (blockW w L r).length = 2 + if r < m then 0 else count (m - 1) (blockW w L r) := by
    have hw_r : WordOver k (blockW w L r) := by
      rw [blockW_eq_slice w L hr1]; exact wordOver_slice d.wordOver
    rw [<- sumRange_count_eq_length hw_r]
    have hd := hdiag_one r hr1 hrk hrm
    by_cases hlt : r < m
    . simp only [hlt, ite_true]
      have hno_mp (hne : Not (m - 1 = r)) : count (m - 1) (blockW w L r) = 0 := by
        have hmod := blockW_count_mod2 d hr1 hrk (m - 1)
        have hne2 : Not (m - 1 = r - 1 \/ m - 1 = r) := by omega
        simp only [hne2, ite_false] at hmod
        by_cases h2 : 2 <= count (m - 1) (blockW w L r)
        . exfalso
          have hbmp := blockW_count_self_ge_one d (i := m - 1) (by omega) (by omega)
          have hb := count_blocks2_le d hr1 (by omega : r < m - 1) (by omega) (m - 1)
          have hmH := count_take_mono (m - 1) (Nat.le_of_lt hL_pred_lt_H) w
          have hsqL := count_first_half_square d (i := k - 1) (by omega) (m - 1)
          have hneL : Not (k - 1 = m - 1) := by omega
          simp only [hneL, ite_false, prefixP, <- he, List.take_length] at hsqL
          have h4 := hcap (m - 1); omega
        . omega
      have hcongr : sumRange k (fun a => count a (blockW w L r)) =
          sumRange k (fun a => (if a = r - 1 then 1 else 0) + (if a = r then 1 else 0)) := by
        apply sumRange_congr
        intro a ha
        by_cases ha1 : a = r - 1
        . subst ha1
          have hne : Not (r - 1 = r) := by omega
          simp only [hne, ite_true, ite_false, Nat.add_zero, hd.1]
        . by_cases ha2 : a = r
          . subst ha2; simp only [ha1, ite_true, ite_false, Nat.zero_add, hd.2]
          . simp only [ha1, ha2, ite_false, Nat.add_zero]
            by_cases hamp : a = m - 1
            . subst hamp; exact hno_mp ha2
            . exact hno_extra_other r a hr1 hrk hrm ha ha1 ha2 hamp
      rw [hcongr, sumRange_add, sumRange_ite_eq_rev k (r - 1) 1 (by omega),
          sumRange_ite_eq_rev k r 1 (by omega)]
    . simp only [hlt, ite_false]
      have hcongr : sumRange k (fun a => count a (blockW w L r)) =
          sumRange k (fun a => (if a = r - 1 then 1 else 0) + (if a = r then 1 else 0) +
            (if a = m - 1 then count (m - 1) (blockW w L r) else 0)) := by
        apply sumRange_congr
        intro a ha
        by_cases ha1 : a = r - 1
        . rw [ha1]
          have h1 : Not (r - 1 = r) := by omega
          have h2 : Not (r - 1 = m - 1) := by omega
          simp only [h1, h2, ite_true, ite_false, Nat.add_zero, hd.1]
        . by_cases ha2 : a = r
          . rw [ha2]
            have h1 : Not (r = r - 1) := by omega
            have h2 : Not (r = m - 1) := by omega
            simp only [h1, h2, ite_true, ite_false, Nat.zero_add, Nat.add_zero, hd.2]
          . by_cases hamp : a = m - 1
            . rw [hamp]
              have h1 : Not (m - 1 = r - 1) := by omega
              have h2 : Not (m - 1 = r) := by omega
              simp only [h1, h2, ite_true, ite_false, Nat.zero_add]
            . simp only [ha1, ha2, hamp, ite_false, Nat.add_zero]
              exact hno_extra_other r a hr1 hrk hrm ha ha1 ha2 hamp
      rw [hcongr, sumRange_add, sumRange_add,
          sumRange_ite_eq_rev k (r - 1) 1 (by omega),
          sumRange_ite_eq_rev k r 1 (by omega),
          sumRange_ite_eq_rev k (m - 1) (count (m - 1) (blockW w L r)) (by omega)]
  have hmp_take_m : 2 <= count (m - 1) (w.take (L m)) := by
    have hbm := blockW_count_pred_ge_one d hm_ge1 (by omega)
    have hbmp : 1 <= count (m - 1) (w.take (L (m - 1))) := by
      have := prefixP_count_mod2 d (i := m - 1) (by omega) (m - 1)
      simp only [prefixP, ite_true] at this; omega
    have ha := count_take_L_add_blockW d hm_ge1 (by omega) (m - 1)
    omega
  have hhigh_blocks :
      (forall i, m < i -> i < k -> (blockW w L i).length = 2) \/
      exists j0, m < j0 /\ j0 < k /\
        (blockW w L j0).length = 4 /\
        count (m - 1) (blockW w L j0) = 2 /\
        count (m - 1) (hBlock w L j0) = 1 /\
        (forall i, m < i -> i < k -> Not (i = j0) -> (blockW w L i).length = 2) := by
    by_cases hall2 : forall i, m < i -> i < k -> count (m - 1) (blockW w L i) = 0
    . left
      intro i hmi hik
      have hl := hlen_of_r i (by omega) hik (by omega)
      have hnot : Not (i < m) := by omega
      simp only [hnot, ite_false, hall2 i hmi hik] at hl; exact hl
    . right
      have hex_j0 : exists j0, m < j0 /\ j0 < k /\ Not (count (m - 1) (blockW w L j0) = 0) :=
        Classical.byContradiction (fun hno =>
          hall2 (fun i hmi hik => Classical.byContradiction (fun hne =>
            hno (Exists.intro i (And.intro hmi (And.intro hik hne))))))
      cases hex_j0 with
      | intro j0 hj0 =>
          have hmod := blockW_count_mod2 d (i := j0) (by omega) hj0.2.1 (m - 1)
          have hne : Not (m - 1 = j0 - 1 \/ m - 1 = j0) := by omega
          simp only [hne, ite_false] at hmod
          have hadd_j0 := count_take_L_add_blockW d (i := j0) (by omega) hj0.2.1 (m - 1)
          have hm_j0 := count_take_mono (m - 1) (L_mono d (a := m) (b := j0 - 1) (by omega) (by omega)) w
          have h4 := Nat.le_trans (count_take_le (m - 1) (L j0) w) (hcap (m - 1))
          have hcj0 : count (m - 1) (blockW w L j0) = 2 := by omega
          have hlenj0 : (blockW w L j0).length = 4 := by
            have hl := hlen_of_r j0 (by omega) hj0.2.1 (by omega)
            simp only [show Not (j0 < m) by omega, ite_false, hcj0] at hl; exact hl
          have hhj0 : count (m - 1) (hBlock w L j0) = 1 := by
            have heq_h := hBlock_count_eq d (i := j0) (by omega) hj0.2.1 (m - 1)
            simp only [show Not (m - 1 = j0) by omega, show Not (m - 1 = j0 - 1) by omega,
              ite_false, hcj0] at heq_h
            omega
          have hother : forall i, m < i -> i < k -> Not (i = j0) -> (blockW w L i).length = 2 := by
            intro i hmi hik hij0
            have hci0 : count (m - 1) (blockW w L i) = 0 := by
              have hcap_mp := hcap (m - 1)
              by_cases hlt : i < j0
              . have hb := count_blocks2_le d (a := i) (b := j0) (by omega) hlt hj0.2.1 (m - 1)
                have hm' := count_take_mono (m - 1) (L_mono d (a := m) (b := i - 1) (by omega) (by omega)) w
                have hleW := count_take_le (m - 1) (L j0) w; omega
              . have hb := count_blocks2_le d (a := j0) (b := i) (by omega) (by omega) hik (m - 1)
                have hm' := count_take_mono (m - 1) (L_mono d (a := m) (b := j0 - 1) (by omega) (by omega)) w
                have hleW := count_take_le (m - 1) (L i) w; omega
            have hl := hlen_of_r i (by omega) hik (by omega)
            simp only [show Not (i < m) by omega, ite_false, hci0] at hl; exact hl
          exact Exists.intro j0 (And.intro hj0.1 (And.intro hj0.2.1
            (And.intro hlenj0 (And.intro hcj0 (And.intro hhj0 hother)))))
  have hlen_last_le4 : (blockW w L (k - 1)).length <= 4 := by
    cases hhigh_blocks with
    | inl hall => have := hall (k - 1) (by omega) (by omega); omega
    | inr hex =>
        cases hex with
        | intro j0 hj0 =>
            by_cases heq : k - 1 = j0
            . rw [heq, hj0.2.2.1]; exact Nat.le_refl _
            . have := hj0.2.2.2.2.2 (k - 1) (by omega) (by omega) heq; omega
  have hclast_eq3 : count (k - 1) w = 3 := by
    have hodd : count (k - 1) w % 2 = 1 := by
      have := prefixP_count_mod2 d (i := k - 1) (by omega) (k - 1)
      simp only [prefixP, <- he, List.take_length, ite_true] at this; exact this
    have hle4 := hcap (k - 1)
    by_cases hc1 : count (k - 1) w = 1
    . exfalso
      have hlen_l := blockW_len_eq d (i := k - 1) (by omega) (by omega)
      have hge1 := blockW_count_self_ge_one d (i := k - 1) (by omega) (by omega)
      have hle_L := L_mono d (a := k - 1 - 1) (b := k - 1) (by omega) (by omega)
      have hdrop1 : count (k - 1) (w.drop (w.length - 6)) = 1 := by
        rw [drop_eq_slice]
        have hmono : count (k - 1) (blockW w L (k - 1)) <=
            count (k - 1) (slice w (w.length - 6) w.length) := by
          rw [blockW_eq_slice w L (by omega), <- he]
          exact count_slice_mono (k - 1) w (by omega) (by omega) (Nat.le_refl _)
        have hle1 : count (k - 1) (slice w (w.length - 6) w.length) <= 1 := by
          have := count_slice_le_count (k - 1) w (w.length - 6) w.length; omega
        omega
      exact hno_iso (And.intro hc1 hdrop1)
    . omega
  have hlast_occ :
      count (k - 1) (slice w (L (m - 1)) (halfLen L m - 1)) = 1 /\
      count (k - 1) (slice w (halfLen L (k - 1) - 1) (L m)) = 1 /\
      count (k - 1) (blockW w L (k - 1)) = 1 := by
    have hcl_last := (hdiag_one (k - 1) (by omega) (by omega) (by omega)).2
    have hzero_before : count (k - 1) (w.take (L (m - 1))) = 0 := by
      have h0 : count (k - 1) (blockW w L 0) = 0 := by
        rw [blockW_zero_eq d (by omega)]; simp only [count_singleton]; split <;> omega
      have hs3 := count_take_L_split_3 d (by omega) (k - 1)
      by_cases hm1 : m = 1
      . rw [hm1]; exact h0
      . have h1 := hno_extra_other 1 (k - 1) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
        by_cases hm2 : m = 2
        . rw [hm2]; simp only [Nat.reduceSub]; omega
        . have h2 := hno_extra_other 2 (k - 1) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega)
          have hm3 : m = 3 := by omega
          rw [hm3]; simp only [Nat.reduceSub]; omega
    have hzero_mid : forall t, m <= t -> t <= k - 2 -> count (k - 1) (slice w (L m) (L t)) = 0 := by
      intro t hmt htk2
      induction t with
      | zero => omega
      | succ t' ih =>
          by_cases heq : m = t' + 1
          . rw [<- heq]; simp [slice]
          . have h1 := ih (by omega) (by omega)
            have h2 := hno_extra_other (t' + 1) (k - 1) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega)
            have ha := count_slice_add (k - 1) w (L_mono d (a := m) (b := t') (by omega) (by omega))
              (L_mono d (a := t') (b := t' + 1) (by omega) (by omega))
            rw [<- blockW_succ_eq_slice] at ha; omega
    have s1 := count_take_L_add_blockW d hm_ge1 (by omega) (k - 1)
    have s2 := count_slice_add (k - 1) w (Nat.zero_le (L m)) (L_mono d (a := m) (b := k - 2) (by omega) (by omega))
    have s3 := count_take_L_add_blockW_last d (by omega) (k - 1)
    simp only [slice_zero, <- he, List.take_length] at s2 s3
    have hzm := hzero_mid (k - 2) (by omega) (Nat.le_refl _)
    have hsqm := count_first_half_square d (i := m) (by omega) (k - 1)
    simp only [show Not (m = k - 1) by omega, ite_false, prefixP] at hsqm
    have hsp1 := count_slice_add (k - 1) w (Nat.zero_le (L (m - 1))) (Nat.le_of_lt hLj_pred_lt_Hj)
    have hsqL := count_first_half_square d (i := k - 1) (by omega) (k - 1)
    simp only [ite_true, prefixP, <- he, List.take_length, hclast_eq3] at hsqL
    have hsp2 := count_slice_add (k - 1) w (Nat.zero_le (halfLen L (k - 1) - 1)) hH_le_Lm
    simp only [slice_zero] at hsp1 hsp2
    exact And.intro (by omega) (And.intro (by omega) hcl_last)
  refine
    { m_bounds := And.intro hm_ge1 hm_le3, half_m_gt := hLj_pred_lt_Hj, half_last_le := hH_le_Lm
      count_last_eq_3 := hclast_eq3
      low_len_two := fun i hi1 him => by
        have hl := hlen_of_r i hi1 (by omega) (by omega); simp only [m, him, ite_true] at hl; exact hl
      high_blocks := hhigh_blocks, mid_occ := fun i hmi hik1 => ?_
      last_occ := hlast_occ, m_in_h_succ := hm_in_hm1 }
  have hinfo := hmid_in_wj i hmi hik1
  have hdi := hdiag_one i (by omega) (by omega) (by omega)
  have hdi1 := hdiag_one (i + 1) (by omega) (by omega) (by omega)
  have h4i : count i w = 4 := by
    have hge := korn_count_ge_four_high d (by omega) hmi hik1
    simp only [prefixP, <- he, List.take_length] at hge; have hle := hcap i; omega
  exact And.intro h4i (And.intro hinfo.2.2.1 (And.intro hinfo.2.2.2 (And.intro hdi.2 (by simpa using hdi1.1))))

/-- Certified `m = 2, j = 1` negative control from Section 3 (p. 8):
    `0234512034512320430541615` over `Sigma_7` is left-maximal with `count a <= 4`, has a single
    `6` in its last 6 letters, and is NOT right-maximal (hence not maximal). -/
def wM2J1 : List Nat :=
  [0, 2, 3, 4, 5, 1, 2, 0, 3, 4, 5, 1, 2, 3, 2, 0, 4, 3, 0, 5, 4, 1, 6, 1, 5]

/-- Certification of the `m = 2, j = 1` negative control `wM2J1` (Section 3, p. 8). -/
theorem lemma3_3_m2_j1_control :
    IsLeftMaximal 7 wM2J1 /\
    (forall a, count a wM2J1 <= 4) /\
    count 6 wM2J1 = 1 /\
    count 6 (wM2J1.drop (wM2J1.length - 6)) = 1 /\
    Not (IsRightMaximal 7 wM2J1) := by
  refine And.intro (isLeftMaximalOverBool_sound (by decide)) ?_
  refine And.intro ?_ (And.intro (by decide) (And.intro (by decide) ?_))
  . intro a
    by_cases ha : a < 7
    . have hb : (List.range 7).all (fun x => decide (count x wM2J1 <= 4)) = true := by decide
      exact of_decide_eq_true (List.all_eq_true.mp hb a (List.mem_range.mpr ha))
    . have h0 := count_eq_zero_of_ge (x := a) (wordOverBool_sound (k := 7) (w := wM2J1) (by decide)) (by omega)
      omega
  . intro hrm
    have hlm := (isRightMaximal_iff_reverse 7 wM2J1).mp hrm
    cases hlm.2 6 (by omega) with
    | intro p hp =>
      cases hp with
      | intro q hq =>
          have hp_eq : p = wM2J1.reverse.take p.length := by rw [hq.1, List.take_left]
          have hplen : p.length <= wM2J1.reverse.length := by rw [hq.1, List.length_append]; omega
          have hno : (List.range (wM2J1.reverse.length + 1)).all
              (fun t => !(isAbelianSquareOverBool 7 (6 :: wM2J1.reverse.take t))) = true := by decide
          have hchk := List.all_eq_true.mp hno p.length (List.mem_range.mpr (by omega))
          have hwp : WordOver 7 (6 :: wM2J1.reverse.take p.length) :=
            wordOver_cons.mpr (And.intro (by omega) (wordOver_take hlm.1))
          have hsq : IsAbelianSquare (6 :: wM2J1.reverse.take p.length) := by rw [<- hp_eq]; exact hq.2
          have htrue := (isAbelianSquareOverBool_iff hwp).mpr hsq
          rw [htrue] at hchk; cases hchk

/-! ### Section 3: Claims 3.3b and 3.3c (Eliminating Isolated Trailing `k - 1`, p. 8) -/

/-- Unified elimination of a single `k - 1` within the last 6 letters of `0 w_1 ... w_{k-1}`:
    covers both Claim 3.3b (`cap = 4, k >= 8`) and Claim 3.3c (`cap = 5, k >= 15`). -/
theorem claim3_3_general {k cap : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hm : IsMaximal k w)
    (hcap : forall a, count a w <= cap)
    (hcap_bound : (cap = 4 /\ 8 <= k) \/ (cap = 5 /\ 15 <= k))
    (h1 : count (k - 1) (prefixP w L (k - 1)) = 1)
    (h6 : count (k - 1) ((prefixP w L (k - 1)).drop (L (k - 1) - 6)) = 1) : False := by
  have hk3 : 3 <= k := by cases hcap_bound with | inl h => omega | inr h => omega
  let m := halfIdx k L
  have hsp : 1 <= m /\ m <= k - 1 /\ L (m - 1) < halfLen L (k - 1) - 1 /\ halfLen L (k - 1) - 1 <= L m :=
    halfIdx_spec d hk3
  let w0 := prefixP w L (k - 1)
  let e := tailE k w L
  have h1 : count (k - 1) w0 = 1 := h1
  have h6 : count (k - 1) (w0.drop (L (k - 1) - 6)) = 1 := h6
  have hw_eq : w = w0 ++ e := (List.take_append_drop (L (k - 1)) w).symm
  have hw0_len : w0.length = L (k - 1) := prefixP_length d (by omega)
  have he_len_bound : e.length <= (k - 3) * (cap - 4) + 2 * (cap - 2) + count (k - 1) e := by
    have hwe : WordOver k e := wordOver_drop d.wordOver
    rw [<- sumRange_count_eq_length hwe]
    let ub (a : Nat) : Nat :=
      if a = k - 1 then count (k - 1) e
      else if a = m - 1 \/ a = m then cap - 2
      else cap - 4
    have hle : forall a, a < k -> count a e <= ub a := by
      intro a ha
      have hsum := congrArg (count a) hw_eq
      rw [count_append] at hsum
      have hc := hcap a
      simp only [ub]
      by_cases hlast : a = k - 1
      . subst hlast; simp only [ite_true]; exact Nat.le_refl _
      . simp only [hlast, ite_false]
        by_cases hmid : a = m - 1 \/ a = m
        . simp only [hmid, ite_true]
          cases hmid with
          | inl hmp =>
              rw [hmp] at hsum hc |-
              have h2 : 2 <= count (m - 1) w0 := korn_count_ge_two_m_pred d hk3; omega
          | inr hmm =>
              rw [hmm] at hsum hc |-
              have h2 : 2 <= count m w0 := korn_count_ge_two_m d hk3 (by omega); omega
        . simp only [hmid, ite_false]
          by_cases hlow : a + 1 < m
          . have h4 : 4 <= count a w0 := korn_count_ge_four_low (i := a) d hk3 hlow; omega
          . have h4 : 4 <= count a w0 := korn_count_ge_four_high (i := a) d hk3 (by omega) (by omega); omega
    have hsum_le := sumRange_mono hle
    have hcap4 : 4 <= cap := by cases hcap_bound with | inl h => omega | inr h => omega
    have hpt : forall a, a < k ->
        ub a + (if a = k - 1 then cap - 4 else 0) + (if a = m - 1 then cap - 4 else 0) +
          (if a = m then cap - 4 else 0) <=
        (cap - 4) + (if a = k - 1 then count (k - 1) e else 0) +
          (if a = m - 1 then cap - 2 else 0) + (if a = m then cap - 2 else 0) := by
      intro a _; simp only [ub]
      by_cases h1' : a = k - 1
      . simp only [h1', ite_true]; repeat (first | omega | split)
      . simp only [h1', ite_false]
        by_cases h2' : a = m - 1
        . simp only [h2', ite_true, true_or]; repeat (first | omega | split)
        . simp only [h2', ite_false, false_or]
          by_cases h3' : a = m
          . simp only [h3', ite_true]; repeat (first | omega | split)
          . simp only [h3', ite_false]; omega
    have hs := sumRange_mono hpt
    rw [sumRange_add, sumRange_add, sumRange_add,
        sumRange_add, sumRange_add, sumRange_add,
        sumRange_const,
        sumRange_ite_eq_rev k (k - 1) (cap - 4) (by omega),
        sumRange_ite_eq_rev k (m - 1) (cap - 4) (by omega),
        sumRange_ite_eq_rev k m (cap - 4) (by omega),
        sumRange_ite_eq_rev k (k - 1) (count (k - 1) e) (by omega),
        sumRange_ite_eq_rev k (m - 1) (cap - 2) (by omega),
        sumRange_ite_eq_rev k m (cap - 2) (by omega)] at hs
    have hmul : k * (cap - 4) = (k - 3) * (cap - 4) + 3 * (cap - 4) := by
      have hk3' : k = (k - 3) + 3 := by omega
      conv => lhs; rw [hk3', Nat.add_mul]
    omega
  cases exists_leftMaxDecomp ((isRightMaximal_iff_reverse k w).mp hm.2) with
  | intro fr hfr =>
    cases hfr with
    | intro gr hgr =>
      cases hgr with
      | intro Lr hLr =>
          have hpr := hLr.1
          have dr := hLr.2
          let wr := w.reverse.map fr
          have hLr_ge := korn_prefix_length_ge dr hk3
          have hHr_ge : 2 * k - 4 <= halfLen Lr (k - 1) - 1 := by
            have := two_mul_halfLen dr (i := k - 1) (by omega); omega
          have hsq_rev := count_first_half_square dr (i := k - 1) (by omega) (fr (k - 1))
          have hcnt_half : count (fr (k - 1)) (wr.take (halfLen Lr (k - 1) - 1)) =
              count (k - 1) (w.reverse.take (halfLen Lr (k - 1) - 1)) := by
            simp only [wr, <- List.map_take]
            exact count_map_permOn hpr (wordOver_take (wordOver_reverse d.wordOver)) (by omega)
          have hcnt_tot : count (fr (k - 1)) (prefixP wr Lr (k - 1)) =
              count (k - 1) (w.reverse.take (Lr (k - 1))) := by
            simp only [prefixP, wr, <- List.map_take]
            exact count_map_permOn hpr (wordOver_take (wordOver_reverse d.wordOver)) (by omega)
          change 2 * _ = _ at hsq_rev
          rw [hcnt_half, hcnt_tot] at hsq_rev
          have hce_le1 : count (k - 1) e <= 1 := by
            by_cases hge2 : 2 <= count (k - 1) e
            . exfalso
              have hs := congrArg (count (k - 1)) hw_eq; rw [count_append] at hs
              have hc := hcap (k - 1)
              have he_le_H : e.length <= halfLen Lr (k - 1) - 1 := by
                cases hcap_bound with
                | inl h4 => rw [h4.1] at he_len_bound hc; omega
                | inr h5 => rw [h5.1] at he_len_bound hc; omega
              have hrev_eq : w.reverse = e.reverse ++ w0.reverse := by rw [hw_eq, List.reverse_append]
              have htake_e : count (k - 1) e <= count (k - 1) (w.reverse.take (halfLen Lr (k - 1) - 1)) := by
                have hrl : e.reverse.length = e.length := List.length_reverse
                have h1e : w.reverse.take e.length = e.reverse := by
                  rw [hrev_eq, <- hrl, List.take_left]
                have hm' := count_take_mono (k - 1) he_le_H w.reverse
                rw [h1e, count_reverse] at hm'; exact hm'
              have htot_le : count (k - 1) (w.reverse.take (Lr (k - 1))) <= count (k - 1) e + 1 := by
                have hm' := count_take_le (k - 1) (Lr (k - 1)) w.reverse
                rw [count_reverse] at hm'; omega
              split at hsq_rev <;> omega
            . omega
          have he6_le_H : e.length + 6 <= halfLen Lr (k - 1) - 1 := by
            cases hcap_bound with
            | inl h4 => rw [h4.1] at he_len_bound; omega
            | inr h5 => rw [h5.1] at he_len_bound; omega
          have hzero_front : count (k - 1) (w0.take (L (k - 1) - 6)) = 0 := by
            have := count_take_add_drop (k - 1) (L (k - 1) - 6) w0; omega
          have hdrop_rev : count (k - 1) (w.reverse.drop (e.length + 6)) = 0 := by
            rw [List.drop_reverse, count_reverse]
            have hlen_w : w.length = L (k - 1) + e.length := by rw [hw_eq, List.length_append, hw0_len]
            have hsub : w.length - (e.length + 6) = L (k - 1) - 6 := by omega
            rw [hsub]
            have htake_eq : w.take (L (k - 1) - 6) = w0.take (L (k - 1) - 6) := by
              simp only [w0, prefixP, List.take_take]
              rw [Nat.min_eq_left (by omega)]
            rw [htake_eq]; exact hzero_front
          have hall_in_half : count (k - 1) (w.reverse.take (halfLen Lr (k - 1) - 1)) = count (k - 1) w := by
            have h1s := count_take_add_drop (k - 1) (e.length + 6) w.reverse
            rw [hdrop_rev, count_reverse] at h1s
            have hm1 := count_take_mono (k - 1) he6_le_H w.reverse
            have hm2 := count_take_le (k - 1) (halfLen Lr (k - 1) - 1) w.reverse
            rw [count_reverse] at hm2; omega
          have htot_le_w : count (k - 1) (w.reverse.take (Lr (k - 1))) <= count (k - 1) w := by
            have := count_take_le (k - 1) (Lr (k - 1)) w.reverse; rw [count_reverse] at this; exact this
          have hpos_w : 1 <= count (k - 1) w := by rw [hw_eq, count_append, h1]; omega
          split at hsq_rev <;> omega

/-- Claim 3.3b (Section 3, p. 8): for `k >= 8`, no `count <= 4` maximal word has a single `k - 1`
    in `0 w_1 ... w_{k-1}` occurring within its last 6 letters. -/
theorem claim3_3b {k : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hm : IsMaximal k w) (hk : 8 <= k)
    (hcap : forall a, count a w <= 4) :
    Not (count (k - 1) (prefixP w L (k - 1)) = 1 /\
      count (k - 1) ((prefixP w L (k - 1)).drop (L (k - 1) - 6)) = 1) :=
  fun h => claim3_3_general d hm hcap (Or.inl (And.intro rfl hk)) h.1 h.2

/-- Claim 3.3c (Section 3, p. 8): for `k >= 15`, no `count <= 5` maximal word has a single `k - 1`
    in `0 w_1 ... w_{k-1}` occurring within its last 6 letters. -/
theorem claim3_3c {k : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hm : IsMaximal k w) (hk : 15 <= k)
    (hcap : forall a, count a w <= 5) :
    Not (count (k - 1) (prefixP w L (k - 1)) = 1 /\
      count (k - 1) ((prefixP w L (k - 1)).drop (L (k - 1) - 6)) = 1) :=
  fun h => claim3_3_general d hm hcap (Or.inr (And.intro rfl hk)) h.1 h.2

/-! ### Section 4: Lemma 3.4 (`A = 19`, Typically Configured Letters, pp. 8-9) -/

/-- Prefix-monotonicity under letter deletion: deleting `a < k + 1` from a word with decomposition
    `L'` makes the new decomposition prefix `w.take (L (k - 1))` a prefix of
    `(deleteLetter a (w'.take (L' k))).map f`. -/
theorem deleteLetter_prefix_mono {k a : Nat} {w' : List Nat} {L' L : Nat -> Nat} {f g : Nat -> Nat}
    (_ha : a < k + 1) (d' : IsLeftMaxDecomp (k + 1) w' L')
    (hp : PermOn k f g) (d : IsLeftMaxDecomp k ((deleteLetter a w').map f) L) (hk : 1 <= k) :
    L (k - 1) <= (deleteLetter a (w'.take (L' k))).length := by
  let b0 := g (k - 1)
  have hb0_lt : b0 < k := hp.inv_lt (k - 1) (by omega)
  let b' := if b0 < a then b0 else b0 + 1
  have hb'_lt : b' < k + 1 := by simp only [b']; split <;> omega
  have hb'_ne : Not (b' = a) := by simp only [b']; split <;> omega
  have hrel : relabelDelete a b' = b0 := by simp only [b', relabelDelete]; repeat (first | omega | split)
  have hsq' := deleteLetter_isAbelianSquare a (d'.isSquare b' hb'_lt)
  have hbne : (b' != a) = true := bne_iff_ne.mpr hb'_ne
  have hsq1 : IsAbelianSquare (b0 :: deleteLetter a (w'.take (L' b'))) := by
    simpa [deleteLetter, List.filter_cons, hbne, hrel] using hsq'
  have hsq2 : IsAbelianSquare ((k - 1) :: (deleteLetter a (w'.take (L' b'))).map f) := by
    have hm := isAbelianSquare_map f hsq1
    simpa [b0, List.map_cons, hp.right_inv (k - 1) (by omega)] using hm
  have hpref_del : (deleteLetter a (w'.take (L' b'))).map f =
      ((deleteLetter a w').map f).take (deleteLetter a (w'.take (L' b'))).length := by
    have hsp : w' = w'.take (L' b') ++ w'.drop (L' b') := (List.take_append_drop _ _).symm
    conv => rhs; arg 2; rw [hsp, deleteLetter_append, List.map_append]
    rw [<- List.length_map (f := f), List.take_left]
  rw [hpref_del] at hsq2
  have hle_b' : L (k - 1) <= (deleteLetter a (w'.take (L' b'))).length := by
    by_cases hlt : (deleteLetter a (w'.take (L' b'))).length < L (k - 1)
    . exact absurd hsq2 (d.minimal (k - 1) (by omega) _ hlt)
    . omega
  have hL'_le := L_mono d' (a := b') (b := k) (by omega) (Nat.lt_succ_self k)
  have hpref_k : deleteLetter a (w'.take (L' k)) =
      deleteLetter a (w'.take (L' b')) ++ deleteLetter a ((w'.take (L' k)).drop (L' b')) := by
    have hs : w'.take (L' k) = w'.take (L' b') ++ (w'.take (L' k)).drop (L' b') := by
      conv => lhs; rw [<- List.take_append_drop (L' b') (w'.take (L' k))]
      rw [List.take_take, Nat.min_eq_left hL'_le]
    conv => lhs; rw [hs, deleteLetter_append]
  have hlen_le : (deleteLetter a (w'.take (L' b'))).length <= (deleteLetter a (w'.take (L' k))).length := by
    rw [hpref_k, List.length_append]; omega
  omega

/-- Generic cap-4 prefix transfer under letter deletion: if `v` over `Sigma_{n+1}` has canonical
    decomposition `d0` on `v.map f0` where every `x != f0 b` occurs `<= 4` times in
    `(v.map f0).take (L0 n)`, then in ANY canonical decomposition of `deleteLetter b v`, every
    letter occurs `<= 4` times in `((deleteLetter b v).map f).take (L (n - 1))`. -/
private theorem deleteLetter_prefix_cap4 {n b : Nat} {v : List Nat} {f0 g0 L0 f g L : Nat -> Nat}
    (hn : 1 <= n) (hb : b < n + 1) (hv : WordOver (n + 1) v)
    (hp0 : PermOn (n + 1) f0 g0) (d0 : IsLeftMaxDecomp (n + 1) (v.map f0) L0)
    (hcap4 : forall x, x < n + 1 -> Not (x = f0 b) -> count x ((v.map f0).take (L0 n)) <= 4)
    (hp : PermOn n f g) (d : IsLeftMaxDecomp n ((deleteLetter b v).map f) L) :
    forall a, count a (((deleteLetter b v).map f).take (L (n - 1))) <= 4 := by
  let fb := f0 b
  have hfb_lt : fb < n + 1 := hp0.fwd_lt b hb
  let lift (c y : Nat) : Nat := if y < c then y else y + 1
  let phi (y : Nat) : Nat := relabelDelete b (g0 (lift fb y))
  let phiInv (y : Nat) : Nat := relabelDelete fb (f0 (lift b y))
  have hl_lt (c y : Nat) (hy : y < n) : lift c y < n + 1 := by simp only [lift]; split <;> omega
  have hl_ne (c y : Nat) : Not (lift c y = c) := by simp only [lift]; split <;> omega
  have hrl_l (c y : Nat) : relabelDelete c (lift c y) = y := by
    simp only [relabelDelete, lift]; repeat (first | omega | split)
  have hlr_l (c x : Nat) (hne : Not (x = c)) : lift c (relabelDelete c x) = x := by
    simp only [relabelDelete, lift]; repeat (first | omega | split)
  have hphi : PermOn n phi phiInv := by
    refine
      { fwd_lt := fun y hy => by
          have h1 := hp0.inv_lt _ (hl_lt fb y hy)
          have hne : Not (g0 (lift fb y) = b) := fun heq => by
            have := congrArg f0 heq; rw [hp0.right_inv _ (hl_lt fb y hy)] at this
            exact hl_ne fb y this
          simp only [phi, relabelDelete]; split <;> omega
        inv_lt := fun y hy => by
          have h1 := hp0.fwd_lt _ (hl_lt b y hy)
          have hne : Not (f0 (lift b y) = fb) := fun heq => by
            have := congrArg g0 heq
            rw [hp0.left_inv _ (hl_lt b y hy), hp0.left_inv b hb] at this
            exact hl_ne b y this
          simp only [phiInv, relabelDelete]; split <;> omega
        left_inv := fun y hy => by
          have hne : Not (g0 (lift fb y) = b) := fun heq => by
            have := congrArg f0 heq; rw [hp0.right_inv _ (hl_lt fb y hy)] at this
            exact hl_ne fb y this
          simp only [phi, phiInv]
          rw [hlr_l b _ hne, hp0.right_inv _ (hl_lt fb y hy), hrl_l fb y]
        right_inv := fun y hy => by
          have hne : Not (f0 (lift b y) = fb) := fun heq => by
            have := congrArg g0 heq
            rw [hp0.left_inv _ (hl_lt b y hy), hp0.left_inv b hb] at this
            exact hl_ne b y this
          simp only [phi, phiInv]
          rw [hlr_l fb _ hne, hp0.left_inv _ (hl_lt b y hy), hrl_l b y] }
  have hcomm : (deleteLetter fb (v.map f0)).map phi = deleteLetter b v := by
    have haux : forall u, WordOver (n + 1) u -> (deleteLetter fb (u.map f0)).map phi = deleteLetter b u := by
      intro u hu
      induction u with
      | nil => rfl
      | cons x u ih =>
          have hxu := wordOver_cons.mp hu
          simp only [List.map_cons, deleteLetter, List.filter_cons]
          by_cases hxb : x = b
          . subst hxb
            simp only [fb, bne_self_eq_false, Bool.false_eq_true, ite_false]
            exact ih hxu.2
          . have hfx_ne : Not (f0 x = fb) := fun heq => by
              have := congrArg g0 heq
              rw [hp0.left_inv x hxu.1, hp0.left_inv b hb] at this; exact hxb this
            have b1 : (x != b) = true := bne_iff_ne.mpr hxb
            have b2 : (f0 x != fb) = true := bne_iff_ne.mpr hfx_ne
            simp only [b1, b2, ite_true, List.map_cons]
            congr 1
            . simp only [phi]; rw [hlr_l fb (f0 x) hfx_ne, hp0.left_inv x hxu.1]
            . exact ih hxu.2
    exact haux v hv
  let f' := fun y => f (phi y)
  let g' := fun y => phiInv (g y)
  have hp' : PermOn n f' g' := permOn_comp hphi hp
  have heq_w : (deleteLetter fb (v.map f0)).map f' = (deleteLetter b v).map f := by
    rw [<- hcomm, List.map_map]; rfl
  have d' : IsLeftMaxDecomp n ((deleteLetter fb (v.map f0)).map f') L := by rw [heq_w]; exact d
  have hpm := deleteLetter_prefix_mono hfb_lt d0 hp' d' hn
  intro a
  by_cases ha : a < n
  . have hpref : ((deleteLetter fb (v.map f0)).map f').take
        (deleteLetter fb ((v.map f0).take (L0 n))).length =
        (deleteLetter fb ((v.map f0).take (L0 n))).map f' := by
      have hsp : v.map f0 = (v.map f0).take (L0 n) ++ (v.map f0).drop (L0 n) :=
        (List.take_append_drop _ _).symm
      conv => lhs; arg 2; rw [hsp, deleteLetter_append, List.map_append]
      rw [<- List.length_map (f := f'), List.take_left]
    have hm1 := count_take_mono a hpm ((deleteLetter fb (v.map f0)).map f')
    rw [hpref, count_map_permOn_inv hp' (deleteLetter_wordOver hfb_lt (wordOver_take d0.wordOver)) ha,
        deleteLetter_count, heq_w] at hm1
    have hga_lt : g' a < n := hp'.inv_lt a ha
    by_cases hlt : g' a < fb
    . simp only [hlt, ite_true] at hm1
      exact Nat.le_trans hm1 (hcap4 (g' a) (by omega) (by omega))
    . simp only [hlt, ite_false] at hm1
      exact Nat.le_trans hm1 (hcap4 (g' a + 1) (by omega) (by omega))
  . rw [count_eq_zero_of_ge (wordOver_take d.wordOver) (by omega)]; omega

/-- A letter `x` is typically configured in `w` (Section 3, pp. 8-9) when its first 4 occurrences
    have at least 3 letters between 1st & 2nd, at least 3 between 2nd & 3rd, and at most 2 between
    3rd & 4th. -/
def IsTypicallyConfigured (w : List Nat) (x : Nat) : Prop :=
  exists p1 p2 p3 p4,
    (indicesOf x w).take 4 = [p1, p2, p3, p4] /\
    p1 + 4 <= p2 /\ p2 + 4 <= p3 /\ p4 <= p3 + 3

/-- No letter occurring at most 5 times in `w` can be typically configured in both `w` and
    `w.reverse` (p. 9). -/
theorem not_both_typically_configured {w : List Nat} {x : Nat} (hcap : count x w <= 5)
    (hL : IsTypicallyConfigured w x) (hR : IsTypicallyConfigured w.reverse x) : False := by
  match hL, hR with
  | Exists.intro p1 (Exists.intro p2 (Exists.intro p3 (Exists.intro p4
      (And.intro hp_eq (And.intro hp12 (And.intro hp23 hp34)))))),
    Exists.intro q1 (Exists.intro q2 (Exists.intro q3 (Exists.intro q4
      (And.intro hq_eq (And.intro hq12 (And.intro hq23 hq34)))))) =>
  have hlen_idx : (indicesOf x w).length = count x w := indicesOf_length x w
  have hrev_idx := indicesOf_reverse x w
  have hlt_all (i : Nat) (hi : List.Mem i (indicesOf x w)) : i < w.length :=
    (mem_indicesOf_iff.mp hi).1
  cases hl : indicesOf x w with
  | nil => rw [hl] at hp_eq; simp at hp_eq
  | cons a r1 =>
    cases r1 with
    | nil => rw [hl] at hp_eq; simp at hp_eq
    | cons b r2 =>
      cases r2 with
      | nil => rw [hl] at hp_eq; simp at hp_eq
      | cons c r3 =>
        cases r3 with
        | nil => rw [hl] at hp_eq; simp at hp_eq
        | cons d r4 =>
          have hc_lt : c < w.length :=
            hlt_all c (by rw [hl]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
          have hd_lt : d < w.length :=
            hlt_all d (by rw [hl]; exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))))
          rw [hl] at hp_eq hrev_idx hlen_idx
          simp only [List.take_succ_cons, List.take_zero, List.cons.injEq] at hp_eq
          rw [hrev_idx] at hq_eq
          cases r4 with
          | nil =>
              simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
                List.cons_append, List.map_cons, List.map_nil, List.take_succ_cons, List.take_zero,
                List.cons.injEq] at hq_eq
              omega
          | cons e r5 =>
            cases r5 with
            | cons _ _ => simp at hlen_idx; omega
            | nil =>
                simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
                  List.cons_append, List.map_cons, List.map_nil, List.take_succ_cons, List.take_zero,
                  List.cons.injEq] at hq_eq
                omega

/-- Bijective letter renaming preserves `IsTypicallyConfigured`. -/
theorem isTypicallyConfigured_map_permOn {k a : Nat} {f g : Nat -> Nat} {w : List Nat}
    (hp : PermOn k f g) (hw : WordOver k w) (ha : a < k) :
    IsTypicallyConfigured (w.map f) (f a) <-> IsTypicallyConfigured w a := by
  have hidx : indicesOf (f a) (w.map f) = indicesOf a w := by
    simp only [indicesOf, List.length_map]
    apply List.filter_congr
    intro i hi
    have hlt : i < w.length := List.mem_range.mp hi
    rw [List.getElem?_eq_getElem (by rw [List.length_map]; exact hlt),
        List.getElem?_eq_getElem hlt, List.getElem_map]
    by_cases h : w[i]'hlt = a
    . rw [h]; simp
    . have hne : Not (f (w[i]'hlt) = f a) := fun hfeq => by
        have h1 := hp.left_inv (w[i]'hlt) (hw _ (List.getElem_mem hlt))
        have h2 := hp.left_inv a ha
        rw [hfeq] at h1; exact h (h1.symm.trans h2)
      have b1 : (some (f (w[i]'hlt)) == some (f a)) = false :=
        beq_false_of_ne (fun he => hne (Option.some.inj he))
      have b2 : (some (w[i]'hlt) == some a) = false :=
        beq_false_of_ne (fun he => h (Option.some.inj he))
      rw [b1, b2]
  simp only [IsTypicallyConfigured, hidx]

/-- Counting typically configured letters in a `Lemma33Result` decomposition (`n >= 15`):
    at least `n - 8` letters of `Sigma_n` are typically configured in `w` (Section 3, p. 9). -/
theorem count_typically_configured_ge {n : Nat} {w : List Nat} {L : Nat -> Nat}
    (hn : 15 <= n) (d : IsLeftMaxDecomp n w L)
    (hcap4_w0 : forall a, count a (w.take (L (n - 1))) <= 4)
    (hres : Lemma33Result n (w.take (L (n - 1))) L) :
    n - 8 <= sumRange n (fun a => if (Classical.propDecidable (IsTypicallyConfigured w a)).decide then 1 else 0) := by
  let w0 := w.take (L (n - 1))
  let m := halfIdx n L
  have hm1 : 1 <= m := hres.m_bounds.1
  have hm3 : m <= 3 := hres.m_bounds.2
  have h_half_m_gt : L (m - 1) < halfLen L m - 1 := hres.half_m_gt
  have h_half_last_le : halfLen L (n - 1) - 1 <= L m := hres.half_last_le
  have htc_mid (i : Nat) (hi6 : 6 <= i) (hin2 : i <= n - 2)
      (hlen_i : (blockW w0 L i).length = 2) (hlen_i1 : (blockW w0 L (i + 1)).length = 2) :
      IsTypicallyConfigured w i := by
    have hmo : count i w0 = 4 /\
        count i (slice w0 (L (m - 1)) (halfLen L m - 1)) = 1 /\
        count i (hBlock w0 L (i + 1)) = 1 /\
        count i (blockW w0 L i) = 1 /\
        count i (blockW w0 L (i + 1)) = 1 := hres.mid_occ i (by omega) (by omega)
    have hbi := blockW_take_eq d (i := i) (n := n - 1) (by omega) (by omega) (by omega)
    have hbi1 := blockW_take_eq d (i := i + 1) (n := n - 1) (by omega) (by omega) (by omega)
    simp only [Nat.add_sub_cancel] at hbi1
    have hLi_diff : L i - L (i - 1) = 2 := by
      have := congrArg List.length hbi
      rw [hlen_i, slice_length (L_mono d (by omega) (by omega)) (d.L_le_len i (by omega))] at this
      exact this.symm
    have hLi1_diff : L (i + 1) - L i = 2 := by
      have := congrArg List.length hbi1
      rw [hlen_i1, slice_length (L_mono d (by omega) (by omega)) (d.L_le_len (i + 1) (by omega))] at this
      exact this.symm
    have h1 : L (m - 1) <= halfLen L m - 1 := Nat.le_of_lt h_half_m_gt
    have h12 : halfLen L m - 1 <= halfLen L i - 1 := by
      have := halfLen_add_le d (a := m) (b := i) (by omega) (by omega); omega
    have h2 : halfLen L i - 1 <= halfLen L (i + 1) - 1 := by
      have := halfLen_mono d (a := i) (b := i + 1) (by omega) (by omega); omega
    have hHi1_le_Lm : halfLen L (i + 1) - 1 <= L m := by
      have := halfLen_mono d (a := i + 1) (b := n - 1) (by omega) (by omega); omega
    have hLm_gap : L m + 4 <= L (i - 1) := by
      have := L_add_two_mul_le d (a := m) (b := i - 1) (by omega) (by omega); omega
    have h23 : halfLen L (i + 1) - 1 <= L (i - 1) := by omega
    have h3 : L (i - 1) <= L i := L_mono d (by omega) (by omega)
    have h4 : L i <= L (i + 1) := L_mono d (by omega) (by omega)
    have hc_s1 : 1 <= count i (slice w (L (m - 1)) (halfLen L m - 1)) := by
      have heq : slice w0 (L (m - 1)) (halfLen L m - 1) = slice w (L (m - 1)) (halfLen L m - 1) :=
        slice_take_of_le (by
          have := halfLen_pred_lt_L d (i := m) (by omega)
          have := L_mono d (a := m) (b := n - 1) (by omega) (by omega); omega)
      rw [<- heq]; omega
    have hc_s2 : 1 <= count i (slice w (halfLen L i - 1) (halfLen L (i + 1) - 1)) := by
      have heq : slice w0 (halfLen L i - 1) (halfLen L (i + 1) - 1) =
          slice w (halfLen L i - 1) (halfLen L (i + 1) - 1) :=
        slice_take_of_le (by have := L_mono d (a := m) (b := n - 1) (by omega) (by omega); omega)
      have hhb := hBlock_succ_eq_slice w0 L (i := i)
        (by have := halfLen_ge d (i := i) (by omega); omega)
        (halfLen_mono d (by omega) (by omega))
      rw [<- heq, <- hhb]; omega
    have hc_s3 : 1 <= count i (slice w (L (i - 1)) (L i)) := by
      change blockW w0 L i = _ at hbi; rw [<- hbi]; omega
    have hc_s4 : 1 <= count i (slice w (L i) (L (i + 1))) := by
      change blockW w0 L (i + 1) = _ at hbi1; rw [<- hbi1]; omega
    have htot4 : count i (w.take (L (i + 1))) = 4 := by
      have hle4 := Nat.le_trans (count_take_mono i (L_mono d (a := i + 1) (b := n - 1) (by omega) (by omega)) w)
        (hcap4_w0 i)
      have a1 := count_slice_add i w (Nat.zero_le (L (m - 1))) h1
      have a2 := count_slice_add i w (Nat.zero_le (halfLen L m - 1)) h12
      have a3 := count_slice_add i w (Nat.zero_le (halfLen L i - 1)) h2
      have a4 := count_slice_add i w (Nat.zero_le (halfLen L (i + 1) - 1)) h23
      have a5 := count_slice_add i w (Nat.zero_le (L (i - 1))) h3
      have a6 := count_slice_add i w (Nat.zero_le (L i)) h4
      simp only [slice_zero] at a1 a2 a3 a4 a5 a6; omega
    match indicesOf_take4_of_four_slices h1 h12 h2 h23 h3 (Nat.le_refl _) h4
        (d.L_le_len (i + 1) (by omega)) htot4 hc_s1 hc_s2 hc_s3 hc_s4 with
    | Exists.intro p1 (Exists.intro p2 (Exists.intro p3 (Exists.intro p4
        (And.intro heq (And.intro hp1 (And.intro hp2 (And.intro hp3 hp4))))))) =>
    have hHm_gap : halfLen L m + 3 <= halfLen L i := by
      have := halfLen_add_le d (a := m) (b := i) (by omega) (by omega); omega
    exact Exists.intro p1 (Exists.intro p2 (Exists.intro p3 (Exists.intro p4
      (And.intro heq (And.intro (by omega) (And.intro (by omega) (by omega)))))))
  let indTC (a : Nat) : Nat :=
    if (Classical.propDecidable (IsTypicallyConfigured w a)).decide then 1 else 0
  have hind_one (a : Nat) (h : IsTypicallyConfigured w a) : indTC a = 1 := by
    have hd : (Classical.propDecidable (IsTypicallyConfigured w a)).decide = true :=
      @decide_eq_true _ (Classical.propDecidable _) h
    simp only [indTC, hd, ite_true]
  have hinterval_case (h7 : forall a, 7 <= a -> a <= n - 1 -> (blockW w0 L a).length = 2) :
      n - 8 <= sumRange n indTC := by
    let lb (a : Nat) : Nat := if 7 <= a /\ a <= n - 2 then 1 else 0
    have hle : forall a, a < n -> lb a <= indTC a := by
      intro a ha; simp only [lb]
      by_cases hr : 7 <= a /\ a <= n - 2
      . simp only [hr.1, hr.2, and_self, ite_true]
        rw [hind_one a (htc_mid a (by omega) hr.2 (h7 a hr.1 (by omega)) (h7 (a + 1) (by omega) (by omega)))]
        exact Nat.le_refl _
      . simp only [hr, ite_false]; exact Nat.zero_le _
    have hs := sumRange_mono hle
    have hi : sumRange n lb = n - 2 + 1 - 7 := sumRange_interval n 7 (n - 2) (by omega) (by omega)
    omega
  cases hres.high_blocks with
  | inl hall2 => exact hinterval_case (fun a ha1 ha2 => hall2 a (by omega) (by omega))
  | inr hex =>
      cases hex with
      | intro j0 hj0 =>
          by_cases hj6 : j0 <= 6
          . exact hinterval_case (fun a ha1 ha2 => hj0.2.2.2.2.2 a (by omega) (by omega) (by omega))
          . have htc_mp : IsTypicallyConfigured w (m - 1) := by
              have hbwj0 : blockW w0 L j0 = slice w (L (j0 - 1)) (L j0) :=
                blockW_take_eq d (i := j0) (n := n - 1) (by omega) (by omega) (by omega)
              have hj0_len : (blockW w0 L j0).length = 4 := hj0.2.2.1
              have hj0_c : count (m - 1) (blockW w0 L j0) = 2 := hj0.2.2.2.1
              have hj0_h : count (m - 1) (hBlock w0 L j0) = 1 := hj0.2.2.2.2.1
              have hLj0_diff : L j0 - L (j0 - 1) = 4 := by
                have h := congrArg List.length hbwj0
                rw [hj0_len, slice_length (L_mono d (by omega) hj0.2.1) (d.L_le_len j0 hj0.2.1)] at h
                exact h.symm
              have hHj0_le : halfLen L j0 - 1 <= L m := by
                have := halfLen_mono d (a := j0) (b := n - 1) (by omega) (by omega); omega
              have h1 : 0 <= L (m - 1) := Nat.zero_le _
              have h12 : L (m - 1) <= halfLen L (j0 - 1) - 1 := by
                have := halfLen_add_le d (a := m) (b := j0 - 1) (by omega) (by omega); omega
              have h2 : halfLen L (j0 - 1) - 1 <= halfLen L j0 - 1 := by
                have := halfLen_mono d (a := j0 - 1) (b := j0) (by omega) hj0.2.1; omega
              have hLm_gap : L m + 6 <= L (j0 - 1) := by
                have := L_add_two_mul_le d (a := m) (b := j0 - 1) (by omega) (by omega); omega
              have h23 : halfLen L j0 - 1 <= L (j0 - 1) := by omega
              have h3 : L (j0 - 1) <= L j0 := L_mono d (by omega) hj0.2.1
              have hc1 : 1 <= count (m - 1) (slice w 0 (L (m - 1))) := by
                simp only [slice_zero]
                have := prefixP_count_mod2 d (i := m - 1) (by omega) (m - 1)
                simp only [prefixP, ite_true] at this; omega
              have hc2 : 1 <= count (m - 1) (slice w (halfLen L (j0 - 1) - 1) (halfLen L j0 - 1)) := by
                have heq : slice w0 (halfLen L (j0 - 1) - 1) (halfLen L j0 - 1) =
                    slice w (halfLen L (j0 - 1) - 1) (halfLen L j0 - 1) :=
                  slice_take_of_le (by have := L_mono d (a := m) (b := n - 1) (by omega) (by omega); omega)
                have hhb : hBlock w0 L j0 = slice w0 (halfLen L (j0 - 1) - 1) (halfLen L j0 - 1) :=
                  hBlock_eq_slice (restrictPrefix d (by omega)) (i := j0) (by omega) hj0.2.1
                rw [<- heq, <- hhb]; omega
              have hc3 : 2 <= count (m - 1) (slice w (L (j0 - 1)) (L j0)) := by rw [<- hbwj0]; omega
              have htot4 : count (m - 1) (w.take (L j0)) = 4 := by
                have hle4 := Nat.le_trans
                  (count_take_mono (m - 1) (L_mono d (a := j0) (b := n - 1) (by omega) (by omega)) w)
                  (hcap4_w0 (m - 1))
                have a1 := count_slice_add (m - 1) w h1 h12
                have a2 := count_slice_add (m - 1) w (Nat.zero_le (halfLen L (j0 - 1) - 1)) h2
                have a3 := count_slice_add (m - 1) w (Nat.zero_le (halfLen L j0 - 1)) h23
                have a4 := count_slice_add (m - 1) w (Nat.zero_le (L (j0 - 1))) h3
                simp only [slice_zero] at a1 a2 a3 a4 hc1; omega
              match indicesOf_take4_of_three_slices h1 h12 h2 h23 h3 (d.L_le_len j0 hj0.2.1)
                  htot4 hc1 hc2 hc3 with
              | Exists.intro p1 (Exists.intro p2 (Exists.intro p3 (Exists.intro p4
                  (And.intro heq (And.intro hp1 (And.intro hp2 hp34)))))) =>
              have hHm_gap : halfLen L m + 3 <= halfLen L (j0 - 1) := by
                have := halfLen_add_le d (a := m) (b := j0 - 1) (by omega) (by omega); omega
              exact Exists.intro p1 (Exists.intro p2 (Exists.intro p3 (Exists.intro p4
                (And.intro heq (And.intro (by omega) (And.intro (by omega) (by omega)))))))
            let lb (a : Nat) : Nat :=
              if a = m - 1 \/ (6 <= a /\ a <= n - 2 /\ Not (a = j0 - 1) /\ Not (a = j0)) then 1 else 0
            have hle : forall a, a < n -> lb a <= indTC a := by
              intro a ha; simp only [lb]
              by_cases hc : a = m - 1 \/ (6 <= a /\ a <= n - 2 /\ Not (a = j0 - 1) /\ Not (a = j0))
              . simp only [hc, ite_true]
                cases hc with
                | inl hmp => rw [hmp, hind_one (m - 1) htc_mp]; exact Nat.le_refl _
                | inr hr =>
                    rw [hind_one a (htc_mid a hr.1 hr.2.1
                      (hj0.2.2.2.2.2 a (by omega) (by omega) hr.2.2.2)
                      (hj0.2.2.2.2.2 (a + 1) (by omega) (by omega) (by omega)))]
                    exact Nat.le_refl _
              . simp only [hc, ite_false]; exact Nat.zero_le _
            let fAll (a : Nat) : Nat :=
              (if a = m - 1 then 1 else 0) + (if 6 <= a /\ a <= n - 2 then 1 else 0)
            let fEx (a : Nat) : Nat :=
              (if a = j0 - 1 then 1 else 0) + (if a = j0 then 1 else 0)
            have hpt : forall a, a < n -> fAll a <= lb a + fEx a := by
              intro a _; simp only [fAll, lb, fEx]
              repeat (first | omega | split)
            have hs := sumRange_mono hpt
            have h6n := sumRange_interval n 6 (n - 2) (by omega) (by omega)
            simp only [fAll, fEx] at hs
            rw [sumRange_add, sumRange_add, sumRange_add,
                sumRange_ite_eq_rev n (m - 1) 1 (by omega), h6n,
                sumRange_ite_eq_rev n (j0 - 1) 1 (by omega),
                sumRange_ite_eq_rev n j0 1 (by omega)] at hs
            have hsm := sumRange_mono hle
            change n - 8 <= sumRange n indTC
            omega

/-- Helper: transporting a `sumRange` across a bijection `PermOn n f g`. -/
theorem sumRange_bij {n : Nat} {f g : Nat -> Nat} (hp : PermOn n f g) (h : Nat -> Nat) :
    sumRange n (fun a => h (f a)) = sumRange n h := by
  have hrange_sum : forall m (F : Nat -> Nat), sumRange m F = ((List.range m).map F).sum := by
    intro m F
    induction m with
    | zero => rfl
    | succ m ih =>
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton, sumRange_succ, ih]
  rw [hrange_sum, hrange_sum]
  have hperm : List.Perm ((List.range n).map f) (List.range n) := by
    rw [<- sameParikh_iff_perm]
    intro x
    have hcnt_range (y : Nat) : count y (List.range n) = if y < n then 1 else 0 := by
      have hr : forall m, count y (List.range m) = if y < m then 1 else 0 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
            rw [List.range_succ, count_append, count_singleton, ih]
            repeat (first | omega | split)
      exact hr n
    rw [hcnt_range x]
    by_cases hx : x < n
    . simp only [hx, ite_true]
      have hinj : forall a, List.Mem a (List.range n) -> f a = x -> a = g x := by
        intro a ha hfa
        have h1 := hp.left_inv a (List.mem_range.mp ha)
        rw [hfa] at h1; exact h1.symm
      rw [count_map_of_inj (hp.right_inv x hx) hinj, hcnt_range (g x)]
      simp [hp.inv_lt x hx]
    . simp only [hx, ite_false]
      apply count_eq_zero_of_not_mem
      intro hmem
      cases List.mem_map.mp hmem with
      | intro a ha => have hlt := hp.fwd_lt a (List.mem_range.mp ha.1); omega
  have hperm2 := hperm.map h
  rw [List.map_map] at hperm2
  have hperm_sum : forall l1 l2 : List Nat, List.Perm l1 l2 -> l1.sum = l2.sum := by
    intro l1 l2 hp'
    induction hp' with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap _ _ _ => simp; omega
    | trans _ _ ih1 ih2 => omega
  exact hperm_sum _ _ hperm2

/-- Lemma 3.4 (Section 3, pp. 8-9): for `k >= 19`, no maximal word over `Sigma_k` has every letter
    occurring at most 5 times (`A = 19`). -/
theorem lemma3_4 {k : Nat} {w : List Nat} (hk : 19 <= k) (hm : IsMaximal k w) :
    Not (forall a, a < k -> count a w <= 5) := by
  intro hcap5
  cases delete_to_smaller_alphabet (k := k) (d := k - 19) (by omega) hm hcap5 with
  | intro w19 hw19 =>
      have hk19 : k - (k - 19) = 19 := by omega
      rw [hk19] at hw19
      match exists_leftMaxDecomp hw19.1.1 with
      | Exists.intro f0 (Exists.intro g0 (Exists.intro L0 (And.intro hp0 d0))) =>
      let w' := w19.map f0
      have d0 : IsLeftMaxDecomp 19 w' L0 := d0
      have hm' : IsMaximal 19 w' := isMaximal_map_permOn hp0 hw19.1
      have hcap' : forall a, count a w' <= 5 := by
        intro a
        by_cases ha : a < 19
        . rw [count_map_permOn_inv hp0 hw19.1.1.1 ha]; exact hw19.2 (g0 a) (hp0.inv_lt a ha)
        . rw [count_eq_zero_of_ge d0.wordOver (by omega)]; omega
      match exists_leftMaxDecomp ((isRightMaximal_iff_reverse 19 w').mp hm'.2) with
      | Exists.intro fr0 (Exists.intro gr0 (Exists.intro Lr0 (And.intro hpr0 dr0))) =>
      have hle4_fwd : forall x, x < 19 -> Not (x = 18) -> count x (w'.take (L0 18)) <= 4 := by
        intro x hx hne
        have hm2 := prefixP_count_mod2 d0 (i := 18) (by omega) x
        simp only [prefixP, hne, ite_false] at hm2
        have hle5 := Nat.le_trans (count_take_le x (L0 18) w') (hcap' x)
        omega
      have hle4_rev_map : forall x, x < 19 -> Not (x = 18) ->
          count x ((w'.reverse.map fr0).take (Lr0 18)) <= 4 := by
        intro x hx hne
        have hm2 := prefixP_count_mod2 dr0 (i := 18) (by omega) x
        simp only [prefixP, hne, ite_false] at hm2
        have hle5 : count x ((w'.reverse.map fr0).take (Lr0 18)) <= 5 := by
          have h1 := count_take_le x (Lr0 18) (w'.reverse.map fr0)
          rw [count_map_permOn_inv hpr0 (wordOver_reverse d0.wordOver) hx, count_reverse] at h1
          exact Nat.le_trans h1 (hcap' _)
        omega
      -- Core pigeonhole contradiction for any maximal `u` over `Sigma_n` (`n >= 17`) with cap-5
      -- and cap-4 in canonical prefixes of both `u` and `u.reverse`.
      have htc_from_dir : forall n (u : List Nat), 17 <= n -> IsMaximal n u ->
          (forall a, count a u <= 5) ->
          (forall f g L, PermOn n f g -> IsLeftMaxDecomp n (u.map f) L ->
            forall a, count a ((u.map f).take (L (n - 1))) <= 4) ->
          n - 8 <= sumRange n (fun a =>
            if (Classical.propDecidable (IsTypicallyConfigured u a)).decide then 1 else 0) := by
        intro n u hn hmu hcu hcap_dir
        match exists_leftMaxDecomp hmu.1 with
        | Exists.intro f1 (Exists.intro g1 (Exists.intro L1 (And.intro hp1 d1))) =>
        have hmu1 := isMaximal_map_permOn hp1 hmu
        have hcu1 : forall a, count a (u.map f1) <= 5 := by
          intro a
          by_cases ha : a < n
          . rw [count_map_permOn_inv hp1 hmu.1.1 ha]; exact hcu (g1 a)
          . rw [count_eq_zero_of_ge d1.wordOver (by omega)]; omega
        have hc3c := claim3_3c d1 hmu1 (by omega) hcu1
        have hcap4 := hcap_dir f1 g1 L1 hp1 d1
        have hlen_pre : ((u.map f1).take (L1 (n - 1))).length = L1 (n - 1) :=
          List.length_take_of_le (d1.L_le_len (n - 1) (by omega))
        have hres := lemma3_3 (restrictPrefix d1 (by omega)) (by omega) hlen_pre hcap4
          (by rw [hlen_pre]; exact hc3c)
        have htc := count_typically_configured_ge (by omega) d1 hcap4 hres
        have hcongr : sumRange n (fun a =>
            if (Classical.propDecidable (IsTypicallyConfigured (u.map f1) a)).decide then 1 else 0) =
            sumRange n (fun a =>
              if (Classical.propDecidable (IsTypicallyConfigured u (g1 a))).decide then 1 else 0) := by
          apply sumRange_congr
          intro a ha
          have hiff : IsTypicallyConfigured (u.map f1) a <-> IsTypicallyConfigured u (g1 a) := by
            have h := isTypicallyConfigured_map_permOn hp1 hmu.1.1 (hp1.inv_lt a ha)
            rw [hp1.right_inv a ha] at h; exact h
          by_cases h : IsTypicallyConfigured u (g1 a)
          . rw [@decide_eq_true _ (Classical.propDecidable _) (hiff.mpr h),
                @decide_eq_true _ (Classical.propDecidable _) h]
          . rw [@decide_eq_false _ (Classical.propDecidable _) (fun h' => h (hiff.mp h')),
                @decide_eq_false _ (Classical.propDecidable _) h]
        have hcongr2 : sumRange n (fun a =>
            if (Classical.propDecidable (IsTypicallyConfigured u (g1 (f1 a)))).decide then 1 else 0) =
            sumRange n (fun a =>
              if (Classical.propDecidable (IsTypicallyConfigured u a)).decide then 1 else 0) := by
          apply sumRange_congr; intro a ha; rw [hp1.left_inv a ha]
        have hbij := sumRange_bij hp1 (fun b =>
          if (Classical.propDecidable (IsTypicallyConfigured u (g1 b))).decide then 1 else 0)
        omega
      have hcontra_core (n : Nat) (u : List Nat) (hn : 17 <= n) (hmu : IsMaximal n u)
          (hcu : forall a, count a u <= 5)
          (hfwd : forall f g L, PermOn n f g -> IsLeftMaxDecomp n (u.map f) L ->
            forall a, count a ((u.map f).take (L (n - 1))) <= 4)
          (hrev : forall f g L, PermOn n f g -> IsLeftMaxDecomp n (u.reverse.map f) L ->
            forall a, count a ((u.reverse.map f).take (L (n - 1))) <= 4) : False := by
        have h1 := htc_from_dir n u hn hmu hcu hfwd
        have h2 := htc_from_dir n u.reverse hn (isMaximal_reverse hmu)
          (fun a => by rw [count_reverse]; exact hcu a) hrev
        have hpt : forall a, a < n ->
            (if (Classical.propDecidable (IsTypicallyConfigured u a)).decide then 1 else 0) +
            (if (Classical.propDecidable (IsTypicallyConfigured u.reverse a)).decide then 1 else 0) <= 1 := by
          intro a _
          by_cases hL : IsTypicallyConfigured u a
          . have hnotR : Not (IsTypicallyConfigured u.reverse a) :=
              fun hR => not_both_typically_configured (hcu a) hL hR
            rw [@decide_eq_true _ (Classical.propDecidable _) hL,
                @decide_eq_false _ (Classical.propDecidable _) hnotR]
            simp
          . rw [@decide_eq_false _ (Classical.propDecidable _) hL]
            simp only [Bool.false_eq_true, ite_false]
            split <;> omega
        have hsum := sumRange_mono hpt
        rw [sumRange_add, sumRange_const] at hsum
        omega
      -- Helper `d0` viewed on `w'.map id`
      have hpid : PermOn 19 id id := permOn_id 19
      have d0_id : IsLeftMaxDecomp 19 (w'.map id) L0 := by rw [List.map_id]; exact d0
      have hle4_fwd_id : forall x, x < 19 -> Not (x = id 18) ->
          count x ((w'.map id).take (L0 18)) <= 4 := by
        rw [List.map_id]; exact hle4_fwd
      by_cases hsame : gr0 18 = 18
      . -- Case `gr0 18 = 18`: delete `18` -> `u18` over `Sigma_18`!
        let u18 := deleteLetter 18 w'
        have hm18 : IsMaximal 18 u18 := deleteLetter_isMaximal (k := 18) (by omega) hm'
        have hcu18 : forall a, count a u18 <= 5 := by
          intro a; simp only [u18, deleteLetter_count]; split <;> exact hcap' _
        have hfwd18 : forall f g L, PermOn 18 f g -> IsLeftMaxDecomp 18 (u18.map f) L ->
            forall a, count a ((u18.map f).take (L 17)) <= 4 :=
          fun f g L hp d => deleteLetter_prefix_cap4 (by omega) (by omega) d0.wordOver hpid d0_id
            hle4_fwd_id hp d
        have hrev18 : forall f g L, PermOn 18 f g -> IsLeftMaxDecomp 18 (u18.reverse.map f) L ->
            forall a, count a ((u18.reverse.map f).take (L 17)) <= 4 := by
          intro f g L hp d
          have hfr18 : fr0 18 = 18 := by
            have := hpr0.right_inv 18 (by omega); rw [hsame] at this; exact this
          have hrev_u : u18.reverse = deleteLetter 18 w'.reverse := by simp [u18, deleteLetter_reverse]
          rw [hrev_u] at d |-
          exact deleteLetter_prefix_cap4 (by omega) (by omega) (wordOver_reverse d0.wordOver)
            hpr0 dr0 (by rw [hfr18]; exact hle4_rev_map) hp d
        exact hcontra_core 18 u18 (by omega) hm18 hcu18 hfwd18 hrev18
      . -- Case `gr0 18 != 18`: delete `18` then `b = gr0 18` -> `u17` over `Sigma_17`!
        let b := gr0 18
        have hb_lt18 : b < 18 := by have := hpr0.inv_lt 18 (by omega); omega
        let u18 := deleteLetter 18 w'
        let u17 := deleteLetter b u18
        have hm18 : IsMaximal 18 u18 := deleteLetter_isMaximal (k := 18) (by omega) hm'
        have hm17 : IsMaximal 17 u17 := deleteLetter_isMaximal (k := 17) hb_lt18 hm18
        have hcu17 : forall a, count a u17 <= 5 := by
          intro a; simp only [u17, u18, deleteLetter_count]; split <;> split <;> exact hcap' _
        have hfwd17 : forall f g L, PermOn 17 f g -> IsLeftMaxDecomp 17 (u17.map f) L ->
            forall a, count a ((u17.map f).take (L 16)) <= 4 := by
          intro f g L hp d
          match exists_leftMaxDecomp hm18.1 with
          | Exists.intro f18 (Exists.intro g18 (Exists.intro L18 (And.intro hp18 d18))) =>
          have hcap18 := deleteLetter_prefix_cap4 (by omega) (by omega) d0.wordOver hpid d0_id
            hle4_fwd_id hp18 d18
          exact deleteLetter_prefix_cap4 (by omega) hb_lt18 hm18.1.1 hp18 d18
            (fun x _ _ => hcap18 x) hp d
        have hrev17 : forall f g L, PermOn 17 f g -> IsLeftMaxDecomp 17 (u17.reverse.map f) L ->
            forall a, count a ((u17.reverse.map f).take (L 16)) <= 4 := by
          intro f g L hp d
          have hswap : u17.reverse = deleteLetter 17 (deleteLetter b w'.reverse) := by
            have haux : forall v, WordOver 19 v ->
                deleteLetter b (deleteLetter 18 v) = deleteLetter 17 (deleteLetter b v) := by
              intro v hv
              induction v with
              | nil => rfl
              | cons x v ih =>
                  have hxv := wordOver_cons.mp hv
                  simp only [deleteLetter, List.filter_cons]
                  by_cases hx18 : x = 18
                  . subst hx18
                    have bb : (18 != b) = true := bne_iff_ne.mpr (by omega)
                    have hrel : relabelDelete b 18 = 17 := by simp only [relabelDelete]; split <;> omega
                    simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, bb, ite_true,
                      List.map_cons, List.filter_cons, hrel]
                    exact ih hxv.2
                  . by_cases hxb : x = b
                    . subst hxb
                      have b18 : (b != 18) = true := bne_iff_ne.mpr (by omega)
                      have hrel : relabelDelete 18 b = b := by simp only [relabelDelete]; split <;> omega
                      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false, b18, ite_true,
                        List.map_cons, List.filter_cons, hrel]
                      exact ih hxv.2
                    . have b1 : (x != 18) = true := bne_iff_ne.mpr hx18
                      have b2 : (x != b) = true := bne_iff_ne.mpr hxb
                      have hrel1 : relabelDelete 18 x = x := by simp only [relabelDelete]; split <;> omega
                      have hrel2 : Not (relabelDelete b x = 17) := by simp only [relabelDelete]; split <;> omega
                      have b3 : (relabelDelete b x != 17) = true := bne_iff_ne.mpr hrel2
                      simp only [b1, b2, ite_true, List.map_cons, List.filter_cons, hrel1, b3]
                      congr 1
                      . simp only [relabelDelete]; repeat (first | omega | split)
                      . exact ih hxv.2
            simp only [u17, u18, <- deleteLetter_reverse]
            exact haux w'.reverse (wordOver_reverse d0.wordOver)
          let v18 := deleteLetter b w'.reverse
          have hmv18 : IsMaximal 18 v18 :=
            deleteLetter_isMaximal (k := 18) (by omega : b < 19) (isMaximal_reverse hm')
          match exists_leftMaxDecomp hmv18.1 with
          | Exists.intro f18 (Exists.intro g18 (Exists.intro L18 (And.intro hp18 d18))) =>
          have hfrb : fr0 b = 18 := hpr0.right_inv 18 (by omega)
          have hcap18 := deleteLetter_prefix_cap4 (by omega) (by omega : b < 19)
            (wordOver_reverse d0.wordOver) hpr0 dr0 (by rw [hfrb]; exact hle4_rev_map) hp18 d18
          rw [hswap] at d |-
          exact deleteLetter_prefix_cap4 (by omega) (by omega) hmv18.1.1 hp18 d18
            (fun x _ _ => hcap18 x) hp d
        exact hcontra_core 17 u17 (by omega) hm17 hcu17 hfwd17 hrev17

/-! ### Section 5: Lemma 3.5 (`B = 8`, pp. 9-10) and `k = 7` Sharpness Witness -/

/-- Uniform helper for Lemma 3.5: in a `count <= 4` canonical `Sigma_8` decomposition satisfying
    Lemma 3.3, we have `9 <= halfLen L 3 - 1` and `w.length - L 5 <= 9` uniformly across all
    `m in {1, 2, 3}`. -/
private theorem lemma3_5_k8_bounds {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp 8 w L) (hcap : forall a, count a w <= 4)
    (hres : Lemma33Result 8 (w.take (L 7)) L) :
    9 <= halfLen L 3 - 1 /\ w.length - L 5 <= 9 := by
  let w0 := w.take (L 7)
  let m := halfIdx 8 L
  have hm1 : 1 <= m := hres.m_bounds.1
  have hm3 : m <= 3 := hres.m_bounds.2
  have hcount7 : count 7 w0 = 3 := hres.count_last_eq_3
  have hbw_len (r : Nat) (hr1 : 1 <= r) (hr8 : r < 8) :
      (blockW w0 L r).length = L r - L (r - 1) := by
    rw [blockW_take_eq d hr1 (by omega) (by omega),
        slice_length (L_mono d (by omega) hr8) (d.L_le_len r hr8)]
  have hL3_ge19 : 19 <= L 3 := by
    have hlen0 : w0.length = L 7 := List.length_take_of_le (d.L_le_len 7 (by omega))
    have hsum_w0 : sumRange 8 (fun a => count a w0) = L 7 := by
      rw [<- hlen0]; exact sumRange_count_eq_length (wordOver_take d.wordOver)
    have hL7_lb (c : Nat) (hc4 : c <= 4) (hc : c <= count (m - 1) w0) : 25 + c <= L 7 := by
      let lb (a : Nat) : Nat := if a = 7 then 3 else if a = m then 2 else if a = m - 1 then c else 4
      have hle : forall a, a < 8 -> lb a <= count a w0 := by
        intro a ha; simp only [lb]
        by_cases h7 : a = 7
        . subst h7; simp only [ite_true]; omega
        . simp only [h7, ite_false]
          by_cases hmm : a = m
          . rw [hmm]; simp only [ite_true]; exact korn_count_ge_two_m d (by omega) (by omega)
          . simp only [hmm, ite_false]
            by_cases hmp : a = m - 1
            . rw [hmp]; simp only [ite_true]; exact hc
            . simp only [hmp, ite_false]
              by_cases hlow : a + 1 < m
              . exact korn_count_ge_four_low d (by omega) hlow
              . exact korn_count_ge_four_high d (by omega) (by omega) (by omega)
      have hs := sumRange_mono hle
      let defic (a : Nat) : Nat :=
        (if a = 7 then 1 else 0) + (if a = m then 2 else 0) + (if a = m - 1 then 4 - c else 0)
      have hpt : forall a, a < 8 -> 4 <= lb a + defic a := by
        intro a _; simp only [lb, defic]; repeat (first | omega | split)
      have hs2 := sumRange_mono hpt
      rw [sumRange_const, sumRange_add] at hs2
      simp only [defic] at hs2
      rw [sumRange_add, sumRange_add,
          sumRange_ite_eq_rev 8 7 1 (by omega),
          sumRange_ite_eq_rev 8 m 2 (by omega),
          sumRange_ite_eq_rev 8 (m - 1) (4 - c) (by omega)] at hs2
      omega
    have hL7_ge27 : 27 <= L 7 := hL7_lb 2 (by omega) (korn_count_ge_two_m_pred d (by omega))
    have hm34 := d.L_strictMono 3 4 (by omega) (by omega)
    have hm45 := d.L_strictMono 4 5 (by omega) (by omega)
    have hm56 := d.L_strictMono 5 6 (by omega) (by omega)
    have hm67 := d.L_strictMono 6 7 (by omega) (by omega)
    cases hres.high_blocks with
    | inl hall =>
        have h4 := hbw_len 4 (by omega) (by omega); rw [hall 4 (by omega) (by omega)] at h4
        have h5 := hbw_len 5 (by omega) (by omega); rw [hall 5 (by omega) (by omega)] at h5
        have h6 := hbw_len 6 (by omega) (by omega); rw [hall 6 (by omega) (by omega)] at h6
        have h7 := hbw_len 7 (by omega) (by omega); rw [hall 7 (by omega) (by omega)] at h7
        simp only [Nat.reduceSub] at h4 h5 h6 h7
        omega
    | inr hex =>
        cases hex with
        | intro j0 hj0 =>
            have hle_j (r : Nat) (hr4 : 4 <= r) (hr8 : r < 8) :
                L r - L (r - 1) = if r = j0 then 4 else 2 := by
              rw [<- hbw_len r (by omega) hr8]
              dsimp only [w0]
              by_cases hrj : r = j0
              . rw [hrj, hj0.2.2.1]; simp
              . rw [hj0.2.2.2.2.2 r (by omega) hr8 hrj]; simp [hrj]
            have h4 := hle_j 4 (by omega) (by omega)
            have h5 := hle_j 5 (by omega) (by omega)
            have h6 := hle_j 6 (by omega) (by omega)
            have h7 := hle_j 7 (by omega) (by omega)
            simp only [Nat.reduceSub] at h4 h5 h6 h7
            by_cases hj4 : 4 <= j0
            . have hcmp4 : 4 <= count (m - 1) w0 := by
                have hmp_p : 1 <= count (m - 1) (w.take (L (m - 1))) := by
                  have := prefixP_count_mod2 d (i := m - 1) (by omega) (m - 1)
                  simp only [prefixP, ite_true] at this; omega
                have hmp_m := blockW_count_pred_ge_one d hm1 (by omega)
                have hbwj0 := blockW_take_eq d (i := j0) (n := 7) (by omega) (by omega) (by omega)
                have hcj0 : count (m - 1) (blockW w L j0) = 2 := by
                  rw [blockW_eq_slice w L (by omega), <- hbwj0]; exact hj0.2.2.2.1
                have hb := count_blocks2_le d hm1 (by omega : m < j0) hj0.2.1 (m - 1)
                have hm := count_take_mono (m - 1) (L_mono d (a := j0) (b := 7) (by omega) (by omega)) w
                change 4 <= count (m - 1) (w.take (L 7))
                omega
              have hL7_ge29 : 29 <= L 7 := hL7_lb 4 (by omega) hcmp4
              have : L 7 - L 3 = 10 := by split at h4 <;> split at h5 <;> split at h6 <;> split at h7 <;> omega
              omega
            . simp [show Not (4 = j0) by omega, show Not (5 = j0) by omega,
                    show Not (6 = j0) by omega, show Not (7 = j0) by omega] at h4 h5 h6 h7
              omega
  have hH3_ge9 : 9 <= halfLen L 3 - 1 := by
    have := two_mul_halfLen d (i := 3) (by omega); omega
  have h_half_m_gt : L (m - 1) < halfLen L m - 1 := hres.half_m_gt
  have h_half_last_le : halfLen L 7 - 1 <= L m := hres.half_last_le
  have htail_le13 : (w.drop (L 3)).length <= 13 := by
    rw [<- sumRange_count_eq_length (wordOver_drop d.wordOver)]
    have ha_mid_take3 (a : Nat) (hm_lt : m < a) (ha7 : a < 7) : 2 <= count a (w.take (L 3)) := by
      have hmo : count a w0 = 4 /\
          count a (slice w0 (L (m - 1)) (halfLen L m - 1)) = 1 /\
          count a (hBlock w0 L (a + 1)) = 1 /\
          count a (blockW w0 L a) = 1 /\
          count a (blockW w0 L (a + 1)) = 1 := hres.mid_occ a hm_lt ha7
      have h1 : 1 <= count a (slice w (L (m - 1)) (halfLen L m - 1)) := by
        have heq : slice w0 (L (m - 1)) (halfLen L m - 1) = slice w (L (m - 1)) (halfLen L m - 1) :=
          slice_take_of_le (by
            have := halfLen_pred_lt_L d (i := m) (by omega)
            have := L_mono d (a := m) (b := 7) (by omega) (by omega); omega)
        rw [<- heq]; omega
      have h2 : 1 <= count a (slice w (halfLen L a - 1) (halfLen L (a + 1) - 1)) := by
        have hhb := hBlock_succ_eq_slice w0 L (i := a)
          (by have := halfLen_ge d (i := a) (by omega); omega)
          (halfLen_mono d (by omega) (by omega))
        have heq : slice w0 (halfLen L a - 1) (halfLen L (a + 1) - 1) =
            slice w (halfLen L a - 1) (halfLen L (a + 1) - 1) :=
          slice_take_of_le (by
            have := halfLen_pred_lt_L d (i := a + 1) (by omega)
            have := L_mono d (a := a + 1) (b := 7) (by omega) (by omega); omega)
        rw [<- heq, <- hhb]; omega
      have hHa1_le_Lm : halfLen L (a + 1) - 1 <= L m := by
        have := halfLen_mono d (a := a + 1) (b := 7) (by omega) (by omega); omega
      have hle_ma : halfLen L m - 1 <= halfLen L a - 1 := by
        have := halfLen_mono d (a := m) (b := a) (by omega) (by omega); omega
      have hle_aa1 : halfLen L a - 1 <= halfLen L (a + 1) - 1 := by
        have := halfLen_mono d (a := a) (b := a + 1) (by omega) (by omega); omega
      have s1 := count_slice_add a w (Nat.zero_le (L (m - 1))) (Nat.le_of_lt h_half_m_gt)
      have s2 := count_slice_add a w (Nat.zero_le (halfLen L m - 1)) hle_ma
      have s3 := count_slice_add a w (Nat.zero_le (halfLen L a - 1)) hle_aa1
      have hm := count_take_mono a (Nat.le_trans hHa1_le_Lm (L_mono d (a := m) (b := 3) (by omega) (by omega))) w
      simp only [slice_zero] at s1 s2 s3; omega
    have hlow3 : forall a, a < 8 ->
        count a (w.drop (L 3)) <=
          if a = m - 1 then 2
          else if a = m then (if m = 3 then 3 else 2)
          else if a = 3 then 1
          else if a < 3 then 0
          else 2 := by
      intro a ha
      have htot := count_take_add_drop a (L 3) w
      have h4 := hcap a
      by_cases hmp : a = m - 1
      . rw [hmp] at htot h4 |-; simp only [ite_true]
        have h1 : 1 <= count (m - 1) (w.take (L (m - 1))) := by
          have := prefixP_count_mod2 d (i := m - 1) (by omega) (m - 1)
          simp only [prefixP, ite_true] at this; omega
        have h2 := blockW_count_pred_ge_one d hm1 (by omega)
        have ha1 := count_take_L_add_blockW d hm1 (by omega) (m - 1)
        have hm := count_take_mono (m - 1) (L_mono d (a := m) (b := 3) (by omega) (by omega)) w
        omega
      . simp only [hmp, ite_false]
        by_cases hmm : a = m
        . rw [hmm] at htot h4 |-; simp only [ite_true]
          by_cases hm3' : m = 3
          . simp only [hm3', ite_true]
            have h1 : 1 <= count 3 (w.take (L 3)) := by
              have := prefixP_count_mod2 d (i := 3) (by omega) 3
              simp only [prefixP, ite_true] at this; omega
            rw [hm3'] at htot h4; omega
          . simp only [hm3', ite_false]
            have h1 := blockW_count_self_ge_one d hm1 (by omega)
            have h2 : 1 <= count m (blockW w L (m + 1)) := by
              simpa using blockW_count_pred_ge_one d (i := m + 1) (by omega) (by omega)
            have hb := count_blocks2_le d hm1 (by omega : m < m + 1) (by omega) m
            have hm := count_take_mono m (L_mono d (a := m + 1) (b := 3) (by omega) (by omega)) w
            omega
        . simp only [hmm, ite_false]
          by_cases ha3 : a = 3
          . subst ha3; simp only [ite_true]
            have h2 := ha_mid_take3 3 (by omega) (by omega)
            have hodd := prefixP_count_mod2 d (i := 3) (by omega) 3
            simp only [prefixP, ite_true] at hodd; omega
          . simp only [ha3, ite_false]
            by_cases ha_lt3 : a < 3
            . simp only [ha_lt3, ite_true]
              by_cases hlow : a + 1 < m
              . -- `a + 1 < m` (`m in {2, 3}`): `a` occurs `>= 2` in `w.take (L (a + 1))`, before `halfLen L m - 1`!
                have h1 : 1 <= count a (w.take (L a)) := by
                  have := prefixP_count_mod2 d (i := a) (by omega) a
                  simp only [prefixP, ite_true] at this; omega
                have h2 : 1 <= count a (blockW w L (a + 1)) := by
                  simpa using blockW_count_pred_ge_one d (i := a + 1) (by omega) (by omega)
                have ha1 := count_take_L_add_blockW d (i := a + 1) (by omega) (by omega) a
                simp only [Nat.add_sub_cancel] at ha1
                have hleH : L (a + 1) <= halfLen L m - 1 :=
                  Nat.le_trans (L_mono d (a := a + 1) (b := m - 1) (by omega) (by omega))
                    (Nat.le_of_lt h_half_m_gt)
                have hmH := count_take_mono a hleH w
                have hsqm := count_first_half_square d (i := m) (by omega) a
                have hne_ma : Not (m = a) := by omega
                simp only [hne_ma, ite_false, prefixP] at hsqm
                have hm3 := count_take_mono a (L_mono d (a := m) (b := 3) (by omega) (by omega)) w
                omega
              . -- `m = 1, a = 2`: `2` appears twice in `w_1`, once in `w_2`, once in `w_3`.
                have ha2 : a = 2 := by omega
                have hm1' : m = 1 := by omega
                subst ha2
                have hc_w2 := blockW_count_self_ge_one d (i := 2) (by omega) (by omega)
                have hc_w3 : 1 <= count 2 (blockW w L 3) := by
                  simpa using blockW_count_pred_ge_one d (i := 3) (by omega) (by omega)
                have hmo : count 2 w0 = 4 /\
                    count 2 (slice w0 (L (m - 1)) (halfLen L m - 1)) = 1 /\
                    count 2 (hBlock w0 L 3) = 1 /\
                    count 2 (blockW w0 L 2) = 1 /\
                    count 2 (blockW w0 L 3) = 1 := hres.mid_occ 2 (by omega) (by omega)
                have h2_w1 : 2 <= count 2 (w.take (L 1)) := by
                  have h1 : 1 <= count 2 (slice w (L 0) (halfLen L 1 - 1)) := by
                    have heq : slice w0 (L 0) (halfLen L 1 - 1) = slice w (L 0) (halfLen L 1 - 1) :=
                      slice_take_of_le (by
                        have := halfLen_pred_lt_L d (i := 1) (by omega)
                        have := L_mono d (a := 1) (b := 7) (by omega) (by omega); omega)
                    rw [hm1'] at hmo; simp only [Nat.sub_self] at hmo; rw [<- heq]; omega
                  have h2 : 1 <= count 2 (slice w (halfLen L 2 - 1) (halfLen L 3 - 1)) := by
                    have hhb := hBlock_succ_eq_slice w0 L (i := 2)
                      (by have := halfLen_ge d (i := 2) (by omega); omega)
                      (halfLen_mono d (by omega) (by omega))
                    have heq : slice w0 (halfLen L 2 - 1) (halfLen L 3 - 1) =
                        slice w (halfLen L 2 - 1) (halfLen L 3 - 1) :=
                      slice_take_of_le (by
                        have := halfLen_pred_lt_L d (i := 3) (by omega)
                        have := L_mono d (a := 3) (b := 7) (by omega) (by omega); omega)
                    simp only [Nat.reduceAdd] at hhb
                    rw [<- heq, <- hhb]; omega
                  have hH3_le_L1 : halfLen L 3 - 1 <= L 1 := by
                    have := halfLen_mono d (a := 3) (b := 7) (by omega) (by omega)
                    rw [hm1'] at h_half_last_le; omega
                  have hgt1 : L 0 <= halfLen L 1 - 1 := by
                    rw [hm1'] at h_half_m_gt; simp only [Nat.sub_self] at h_half_m_gt; omega
                  have hle12 : halfLen L 1 - 1 <= halfLen L 2 - 1 := by
                    have := halfLen_mono d (a := 1) (b := 2) (by omega) (by omega); omega
                  have hle23 : halfLen L 2 - 1 <= halfLen L 3 - 1 := by
                    have := halfLen_mono d (a := 2) (b := 3) (by omega) (by omega); omega
                  have s1 := count_slice_add 2 w (Nat.zero_le (L 0)) hgt1
                  have s2 := count_slice_add 2 w (Nat.zero_le (halfLen L 1 - 1)) hle12
                  have s3 := count_slice_add 2 w (Nat.zero_le (halfLen L 2 - 1)) hle23
                  have hm := count_take_mono 2 hH3_le_L1 w
                  simp only [slice_zero] at s1 s2 s3; omega
                have hs3 := count_take_L_split_3 d (by omega) 2
                omega
            . simp only [ha_lt3, ite_false]
              by_cases ha7 : a = 7
              . subst ha7
                have hlo : count 7 (slice w0 (L (m - 1)) (halfLen L m - 1)) = 1 /\
                    count 7 (slice w0 (halfLen L 7 - 1) (L m)) = 1 /\
                    count 7 (blockW w0 L 7) = 1 := hres.last_occ
                have h1 : 1 <= count 7 (slice w (L (m - 1)) (halfLen L m - 1)) := by
                  have heq : slice w0 (L (m - 1)) (halfLen L m - 1) = slice w (L (m - 1)) (halfLen L m - 1) :=
                    slice_take_of_le (by
                      have := halfLen_pred_lt_L d (i := m) (by omega)
                      have := L_mono d (a := m) (b := 7) (by omega) (by omega); omega)
                  rw [<- heq]; omega
                have h2 : 1 <= count 7 (slice w (halfLen L 7 - 1) (L m)) := by
                  have heq : slice w0 (halfLen L 7 - 1) (L m) = slice w (halfLen L 7 - 1) (L m) :=
                    slice_take_of_le (L_mono d (a := m) (b := 7) (by omega) (by omega))
                  rw [<- heq]; omega
                have hle_m7 : halfLen L m - 1 <= halfLen L 7 - 1 := by
                  have := halfLen_mono d (a := m) (b := 7) (by omega) (by omega); omega
                have s1 := count_slice_add 7 w (Nat.zero_le (L (m - 1))) (Nat.le_of_lt h_half_m_gt)
                have s2 := count_slice_add 7 w (Nat.zero_le (halfLen L m - 1)) hle_m7
                have s3 := count_slice_add 7 w (Nat.zero_le (halfLen L 7 - 1)) h_half_last_le
                simp only [slice_zero] at s1 s2 s3
                have hm := count_take_mono 7 (L_mono d (a := m) (b := 3) (by omega) (by omega)) w
                omega
              . have := ha_mid_take3 a (by omega) (by omega); omega
    have hs := sumRange_mono hlow3
    have hsum13 : sumRange 8 (fun a =>
        if a = m - 1 then 2
        else if a = m then (if m = 3 then 3 else 2)
        else if a = 3 then 1
        else if a < 3 then 0
        else 2) = 13 := by
      by_cases hm1' : m = 1
      . rw [hm1']; decide
      . by_cases hm2' : m = 2
        . rw [hm2']; decide
        . have hm3' : m = 3 := by omega
          rw [hm3']; decide
    omega
  have hL35 := L_add_two_mul_le d (a := 3) (b := 5) (by omega) (by omega)
  have hdlen : (w.drop (L 3)).length = w.length - L 3 := List.length_drop
  omega

/-- Lemma 3.5 (Section 3, pp. 9-10): for `k >= 8`, no maximal word over `Sigma_k` has every letter
    occurring at most 4 times (`B = 8`). -/
theorem lemma3_5 {k : Nat} {w : List Nat} (hk : 8 <= k) (hm : IsMaximal k w) :
    Not (forall a, a < k -> count a w <= 4) := by
  intro hcap4
  cases delete_to_smaller_alphabet (k := k) (d := k - 8) (by omega) hm hcap4 with
  | intro w8 hw8 =>
      have hk8 : k - (k - 8) = 8 := by omega
      rw [hk8] at hw8
      match exists_leftMaxDecomp hw8.1.1 with
      | Exists.intro f (Exists.intro g (Exists.intro L (And.intro hp d))) =>
      let w' := w8.map f
      have d : IsLeftMaxDecomp 8 w' L := d
      have hm' : IsMaximal 8 w' := isMaximal_map_permOn hp hw8.1
      have hcap' : forall a, count a w' <= 4 := by
        intro a
        by_cases ha : a < 8
        . rw [count_map_permOn_inv hp hw8.1.1.1 ha]; exact hw8.2 (g a) (hp.inv_lt a ha)
        . rw [count_eq_zero_of_ge d.wordOver (by omega)]; omega
      have hlen_pre : (w'.take (L 7)).length = L 7 := List.length_take_of_le (d.L_le_len 7 (by omega))
      have hres := lemma3_3 (restrictPrefix d (by omega)) (by omega) hlen_pre
        (fun a => Nat.le_trans (count_take_le a (L 7) w') (hcap' a))
        (by rw [hlen_pre]; exact claim3_3b d hm' (by omega) hcap')
      have hbd := lemma3_5_k8_bounds d hcap' hres
      match exists_leftMaxDecomp ((isRightMaximal_iff_reverse 8 w').mp hm'.2) with
      | Exists.intro fr (Exists.intro gr (Exists.intro Lr (And.intro hpr dr))) =>
      let wr := w'.reverse.map fr
      have dr : IsLeftMaxDecomp 8 wr Lr := dr
      have hmr : IsMaximal 8 wr := isMaximal_map_permOn hpr (isMaximal_reverse hm')
      have hcapr : forall a, count a wr <= 4 := by
        intro a
        by_cases ha : a < 8
        . rw [count_map_permOn_inv hpr (wordOver_reverse d.wordOver) ha, count_reverse]
          exact hcap' (gr a)
        . rw [count_eq_zero_of_ge dr.wordOver (by omega)]; omega
      have hlen_prer : (wr.take (Lr 7)).length = Lr 7 := List.length_take_of_le (dr.L_le_len 7 (by omega))
      have hresr := lemma3_3 (restrictPrefix dr (by omega)) (by omega) hlen_prer
        (fun a => Nat.le_trans (count_take_le a (Lr 7) wr) (hcapr a))
        (by rw [hlen_prer]; exact claim3_3b dr hmr (by omega) hcapr)
      have hbdr := lemma3_5_k8_bounds dr hcapr hresr
      -- Step 1: `w'.drop (L 5)` has length `<= 9 <= halfLen Lr 3 - 1` and contains two `6`'s -> all four in `Lr 3`!
      have h6_in_drop5 : 2 <= count 6 (w'.drop (L 5)) := by
        have h6a := blockW_count_self_ge_one d (i := 6) (by omega) (by omega)
        have h6b : 1 <= count 6 (blockW w' L 7) := by
          simpa using blockW_count_pred_ge_one d (i := 7) (by omega) (by omega)
        have hs := count_slice_add 6 w' (L_mono d (a := 5) (b := 6) (by omega) (by omega))
          (L_mono d (a := 6) (b := 7) (by omega) (by omega))
        rw [<- blockW_succ_eq_slice w' L 5, <- blockW_succ_eq_slice w' L 6] at hs
        simp only [Nat.reduceAdd] at hs
        rw [drop_eq_slice]
        have hm := count_slice_mono 6 w' (Nat.le_refl (L 5))
          (L_mono d (a := 5) (b := 7) (by omega) (by omega)) (d.L_le_len 7 (by omega))
        omega
      have h6_half_r : 2 <= count (fr 6) (wr.take (halfLen Lr 3 - 1)) := by
        have hcnt : count (fr 6) (wr.take (halfLen Lr 3 - 1)) =
            count 6 (w'.reverse.take (halfLen Lr 3 - 1)) := by
          simp only [wr, <- List.map_take]
          exact count_map_permOn hpr (wordOver_take (wordOver_reverse d.wordOver)) (by omega)
        rw [hcnt]
        have hrev_take : w'.reverse.take (w'.length - L 5) = (w'.drop (L 5)).reverse := by
          rw [List.take_reverse, List.reverse_inj]; congr 1
          have := d.L_le_len 5 (by omega); omega
        have hm := count_take_mono 6 (Nat.le_trans hbd.2 hbdr.1) w'.reverse
        rw [hrev_take, count_reverse] at hm; omega
      have h6_in_Lr3 : count 6 (w'.reverse.take (Lr 3)) = 4 := by
        have hsq := count_first_half_square dr (i := 3) (by omega) (fr 6)
        have hcnt : count (fr 6) (prefixP wr Lr 3) = count 6 (w'.reverse.take (Lr 3)) := by
          simp only [prefixP, wr, <- List.map_take]
          exact count_map_permOn hpr (wordOver_take (wordOver_reverse d.wordOver)) (by omega)
        change 2 * _ = _ at hsq
        rw [hcnt] at hsq
        have hle4 : count 6 (w'.reverse.take (Lr 3)) <= 4 := by
          have := count_take_le 6 (Lr 3) w'.reverse; rw [count_reverse] at this
          exact Nat.le_trans this (hcap' 6)
        split at hsq <;> omega
      -- Step 2: `tailPref = w'.take (w'.length - Lr 3)` has ZERO `6`'s, so `w'.length - Lr 3 <= halfLen L m - 1`!
      let tailPref := w'.take (w'.length - Lr 3)
      have htail_rev : tailPref = (w'.reverse.drop (Lr 3)).reverse := by
        simp only [tailPref, List.drop_reverse, List.reverse_reverse]
      have h6_tail0 : count 6 tailPref = 0 := by
        rw [htail_rev, count_reverse]
        have hs := count_take_add_drop 6 (Lr 3) w'.reverse
        have hle4 := hcap' 6; rw [count_reverse] at hs; omega
      let m := halfIdx 8 L
      have hm1 : 1 <= m := hres.m_bounds.1
      have hm3_le : m <= 3 := hres.m_bounds.2
      have h_half_m_gt : L (m - 1) < halfLen L m - 1 := hres.half_m_gt
      have htail_le_Hm : w'.length - Lr 3 <= halfLen L m - 1 := by
        by_cases hgt : halfLen L m - 1 < w'.length - Lr 3
        . exfalso
          have hmo6 : count 6 (w'.take (L 7)) = 4 /\
              count 6 (slice (w'.take (L 7)) (L (m - 1)) (halfLen L m - 1)) = 1 /\
              count 6 (hBlock (w'.take (L 7)) L 7) = 1 /\
              count 6 (blockW (w'.take (L 7)) L 6) = 1 /\
              count 6 (blockW (w'.take (L 7)) L 7) = 1 := hres.mid_occ 6 (by omega) (by omega)
          have heq := slice_take_of_le (w := w') (a := L (m - 1)) (b := halfLen L m - 1) (n := L 7)
            (by have := halfLen_pred_lt_L d (i := m) (by omega)
                have := L_mono d (a := m) (b := 7) (by omega) (by omega); omega)
          have hs := count_slice_add 6 w' (Nat.zero_le (L (m - 1))) (Nat.le_of_lt h_half_m_gt)
          simp only [slice_zero] at hs; rw [heq] at hmo6
          have hm := count_take_mono 6 (Nat.le_of_lt hgt) w'
          change count 6 (w'.take (halfLen L m - 1)) <= count 6 tailPref at hm
          omega
        . omega
      -- Step 3: Every `i >= m` occurs `<= 1` in `tailPref`, while `gr 4, gr 5, gr 6` occur `>= 2` -> `m = 3`!
      have hcnt_tail_ge_m (i : Nat) (hmi : m <= i) (hi8 : i < 8) : count i tailPref <= 1 := by
        have hle_Hm : count i tailPref <= count i (w'.take (halfLen L m - 1)) :=
          count_take_mono i htail_le_Hm w'
        have hsqm := count_first_half_square d (i := m) (by omega) i
        change 2 * _ = _ at hsqm
        by_cases him : i = m
        . subst him
          have hbm1 : 1 <= count m (blockW w' L (m + 1)) := by
            simpa using blockW_count_pred_ge_one d (i := m + 1) (by omega) (by omega)
          have hs := count_take_L_add_blockW d (i := m + 1) (by omega) (by omega) m
          simp only [Nat.add_sub_cancel] at hs
          have hle4 := Nat.le_trans (count_take_le m (L (m + 1)) w') (hcap' m)
          simp only [prefixP] at hsqm; split at hsqm <;> omega
        . by_cases hi7 : i = 7
          . subst hi7
            have hc7 := blockW_count_self_ge_one d (i := 7) (by omega) (by omega)
            have hs := count_take_L_add_blockW d (i := 7) (by omega) (by omega) 7
            simp only [Nat.reduceSub] at hs
            have hm6 := count_take_mono 7 (L_mono d (a := m) (b := 6) (by omega) (by omega)) w'
            have hle4 := Nat.le_trans (count_take_le 7 (L 7) w') (hcap' 7)
            simp only [prefixP] at hsqm; split at hsqm <;> omega
          . have hle2 : count i (w'.take (L m)) <= 2 :=
              count_high_in_prefix_m_le_two (i := i) d (by omega) (by omega) (by omega) (hcap' i)
            simp only [prefixP] at hsqm; split at hsqm <;> omega
      have hgr_in_47 (r : Nat) (hr4 : 4 <= r) (hr6 : r <= 6) :
          2 <= count r (slice wr (Lr 3) (Lr 7)) := by
        have hr1 := blockW_count_self_ge_one dr (i := r) (by omega) (by omega)
        have hr2 : 1 <= count r (blockW wr Lr (r + 1)) := by
          simpa using blockW_count_pred_ge_one dr (i := r + 1) (by omega) (by omega)
        have hs := count_slice_add r wr (L_mono dr (a := r - 1) (b := r) (by omega) (by omega))
          (L_mono dr (a := r) (b := r + 1) (by omega) (by omega))
        rw [<- blockW_eq_slice wr Lr (by omega), <- blockW_succ_eq_slice wr Lr r] at hs
        have hm := count_slice_mono r wr (L_mono dr (a := 3) (b := r - 1) (by omega) (by omega))
          (L_mono dr (a := r - 1) (b := r + 1) (by omega) (by omega))
          (L_mono dr (a := r + 1) (b := 7) (by omega) (by omega))
        omega
      have hgr_ge2 (r : Nat) (hr4 : 4 <= r) (hr6 : r <= 6) : 2 <= count (gr r) tailPref := by
        have h2 := hgr_in_47 r hr4 hr6
        have hcnt_wr : 2 <= count r (wr.drop (Lr 3)) := by
          rw [drop_eq_slice]
          have hm := count_slice_mono r wr (Nat.le_refl (Lr 3))
            (L_mono dr (a := 3) (b := 7) (by omega) (by omega)) (dr.L_le_len 7 (by omega))
          omega
        have hcnt_tr : count r (wr.drop (Lr 3)) = count (gr r) (w'.reverse.drop (Lr 3)) := by
          simp only [wr, <- List.map_drop]
          exact count_map_permOn_inv hpr (wordOver_drop (wordOver_reverse d.wordOver)) (by omega)
        rw [htail_rev, count_reverse, <- hcnt_tr]; exact hcnt_wr
      have hgr_lt_m (r : Nat) (hr4 : 4 <= r) (hr6 : r <= 6) : gr r < m := by
        by_cases hge : m <= gr r
        . have := hcnt_tail_ge_m (gr r) hge (hpr.inv_lt r (by omega))
          have := hgr_ge2 r hr4 hr6; omega
        . omega
      have hgr_inj (r1 r2 : Nat) (h1 : r1 < 8) (h2 : r2 < 8) (heq : gr r1 = gr r2) : r1 = r2 := by
        have := congrArg fr heq; rw [hpr.right_inv r1 h1, hpr.right_inv r2 h2] at this; exact this
      have hg4 := hgr_lt_m 4 (by omega) (by omega)
      have hg5 := hgr_lt_m 5 (by omega) (by omega)
      have hg6 := hgr_lt_m 6 (by omega) (by omega)
      have hd45 : Not (gr 4 = gr 5) := fun h => by have := hgr_inj 4 5 (by omega) (by omega) h; omega
      have hd46 : Not (gr 4 = gr 6) := fun h => by have := hgr_inj 4 6 (by omega) (by omega) h; omega
      have hd56 : Not (gr 5 = gr 6) := fun h => by have := hgr_inj 5 6 (by omega) (by omega) h; omega
      have hm3 : m = 3 := by omega
      have h0_in_456 : gr 4 = 0 \/ gr 5 = 0 \/ gr 6 = 0 := by omega
      -- Step 4: Force `Lr 7 = w'.length` (empty `e_tilde`), else `0` occurs `>= 3` times in `tailPref`!
      have h0_tail_le2 : count 0 tailPref <= 2 := by
        have hsq3 := count_first_half_square d (i := 3) (by omega) 0
        have hne30 : Not (3 = 0) := by omega
        simp only [hne30, ite_false, prefixP] at hsq3
        have hle4 := Nat.le_trans (count_take_le 0 (L 3) w') (hcap' 0)
        have hm := count_take_mono 0 (by rw [hm3] at htail_le_Hm; exact htail_le_Hm) w'
        change count 0 tailPref <= count 0 (w'.take (halfLen L 3 - 1)) at hm; omega
      have h0_in_47 : 2 <= count (fr 0) (slice wr (Lr 3) (Lr 7)) := by
        rcases h0_in_456 with e4 | e5 | e6
        . rw [<- e4, hpr.right_inv 4 (by omega)]; exact hgr_in_47 4 (by omega) (by omega)
        . rw [<- e5, hpr.right_inv 5 (by omega)]; exact hgr_in_47 5 (by omega) (by omega)
        . rw [<- e6, hpr.right_inv 6 (by omega)]; exact hgr_in_47 6 (by omega) (by omega)
      have hLr7_eq : Lr 7 = w'.length := by
        have hle_w : Lr 7 <= w'.length := by
          have := dr.L_le_len 7 (by omega); simp only [wr, List.length_map, List.length_reverse] at this; exact this
        by_cases hlt : Lr 7 < w'.length
        . exfalso
          have hw0_eq : w'.take 1 = [0] := by
            have := blockW_zero_eq d (by omega); simp only [blockW, d.L_zero (by omega)] at this; exact this
          have h0_rev_end : 1 <= count 0 (w'.reverse.drop (Lr 7)) := by
            rw [<- count_reverse, List.drop_reverse, List.reverse_reverse]
            have hm := count_take_mono 0 (by omega : 1 <= w'.length - Lr 7) w'
            rw [hw0_eq] at hm; simp at hm; omega
          have hcnt_47 : count (fr 0) (slice wr (Lr 3) (Lr 7)) = count 0 (slice w'.reverse (Lr 3) (Lr 7)) := by
            simp only [wr, slice, <- List.map_drop, <- List.map_take]
            exact count_map_permOn hpr (wordOver_slice (wordOver_reverse d.wordOver)) (by omega)
          have hdrop_split : count 0 (slice w'.reverse (Lr 3) (Lr 7)) + count 0 (w'.reverse.drop (Lr 7)) =
              count 0 (w'.reverse.drop (Lr 3)) := by
            rw [drop_eq_slice w'.reverse (Lr 7), drop_eq_slice w'.reverse (Lr 3), List.length_reverse]
            exact count_slice_add 0 w'.reverse (L_mono dr (a := 3) (b := 7) (by omega) (by omega)) hle_w
          rw [htail_rev, count_reverse] at h0_tail_le2
          omega
        . omega
      -- Step 5: `(w_tilde_7).reverse` (length `<= 4`) sits inside `w'.take (L 2)` (`L 2 = 5`), yet `gr 7 >= 3`!
      have hlen_w7r : Lr 7 - Lr 6 <= 4 := by
        have hresr7 : Lemma33Result 8 (wr.take (Lr 7)) Lr := hresr
        have hl7 : (blockW (wr.take (Lr 7)) Lr 7).length = Lr 7 - Lr 6 := by
          have hb7 := blockW_take_eq dr (i := 7) (n := 7) (by omega) (Nat.le_refl _) (by omega)
          simp only [Nat.reduceSub] at hb7
          rw [hb7, slice_length (L_mono dr (a := 6) (b := 7) (by omega) (by omega)) (dr.L_le_len 7 (by omega))]
        cases hresr7.high_blocks with
        | inl hall => have := hall 7 (by have := hresr7.m_bounds.2; omega) (by omega); omega
        | inr hex =>
            cases hex with
            | intro j0 hj0 =>
                by_cases he : 7 = j0
                . have h4 := hj0.2.2.1; rw [<- he] at h4; omega
                . have := hj0.2.2.2.2.2 7 (by have := hresr7.m_bounds.2; omega) (by omega) he; omega
      have hL2_eq5 : L 2 = 5 := by
        have hL0 := d.L_zero (by omega)
        have h1 := hres.low_len_two 1 (by omega) (by omega)
        have h2 := hres.low_len_two 2 (by omega) (by omega)
        have hb1 := blockW_take_eq d (i := 1) (n := 7) (by omega) (by omega) (by omega)
        have hb2 := blockW_take_eq d (i := 2) (n := 7) (by omega) (by omega) (by omega)
        simp only [Nat.reduceSub, Nat.sub_self] at hb1 hb2
        rw [hb1, slice_length (L_mono d (a := 0) (b := 1) (by omega) (by omega)) (d.L_le_len 1 (by omega))] at h1
        rw [hb2, slice_length (L_mono d (a := 1) (b := 2) (by omega) (by omega)) (d.L_le_len 2 (by omega))] at h2
        omega
      have hgr7_in_L2 : 1 <= count (gr 7) (w'.take (L 2)) := by
        have hc7 := blockW_count_self_ge_one dr (i := 7) (by omega) (by omega)
        rw [blockW_succ_eq_slice wr Lr 6] at hc7
        have hcnt : count 7 (slice wr (Lr 6) (Lr 7)) = count (gr 7) (slice w'.reverse (Lr 6) (Lr 7)) := by
          simp only [wr, slice, <- List.map_drop, <- List.map_take]
          exact count_map_permOn_inv hpr (wordOver_slice (wordOver_reverse d.wordOver)) (by omega)
        rw [hcnt] at hc7
        have hsr := slice_reverse (w := w'.reverse) (a := Lr 6) (b := Lr 7)
          (L_mono dr (a := 6) (b := 7) (by omega) (by omega)) (by simp [hLr7_eq])
        simp only [List.reverse_reverse, List.length_reverse, hLr7_eq, Nat.sub_self, slice_zero] at hsr
        rw [<- count_reverse, hLr7_eq, hsr] at hc7
        exact Nat.le_trans hc7 (count_take_mono (gr 7) (by omega) w')
      have hgr7_ge3 : 3 <= gr 7 := by
        have d4 : Not (gr 7 = gr 4) := fun h => by have := hgr_inj 7 4 (by omega) (by omega) h; omega
        have d5 : Not (gr 7 = gr 5) := fun h => by have := hgr_inj 7 5 (by omega) (by omega) h; omega
        have d6 : Not (gr 7 = gr 6) := fun h => by have := hgr_inj 7 6 (by omega) (by omega) h; omega
        omega
      have hs3 := count_take_L_split_3 d (by omega) (gr 7)
      have h0 : count (gr 7) (blockW w' L 0) = 0 := by
        rw [blockW_zero_eq d (by omega)]; simp only [count_singleton]; split <;> omega
      have h1 : count (gr 7) (blockW w' L 1) = 0 := by
        have hbw1 := blockW_take_eq d (i := 1) (n := 7) (by omega) (by omega) (by omega)
        have hl1 : (blockW w' L 1).length = 2 := by
          rw [blockW_eq_slice w' L (by omega), <- hbw1]; exact hres.low_len_two 1 (by omega) (by omega)
        rw [blockW_len_two_counts d (i := 1) (by omega) (by omega) hl1]; split <;> omega
      have h2 : count (gr 7) (blockW w' L 2) = 0 := by
        have hbw2 := blockW_take_eq d (i := 2) (n := 7) (by omega) (by omega) (by omega)
        have hl2 : (blockW w' L 2).length = 2 := by
          rw [blockW_eq_slice w' L (by omega), <- hbw2]; exact hres.low_len_two 2 (by omega) (by omega)
        rw [blockW_len_two_counts d (i := 2) (by omega) (by omega) hl2]; split <;> omega
      omega

/-- Sharpness witness for Lemma 3.5 (Section 3, p. 10): length `28` maximal abelian square-free
    word over `Sigma_7` with every letter appearing exactly `4` times. -/
def w7Sharp : List Nat :=
  [0,1,0,2,1,3,2,6,4,5,3,4,5,0,6,1,2,3,0,1,2,4,3,5,4,6,5,6]

/-- Kernel-checked certification of `w7Sharp` (`IsMaximalASF 7`, length `28`, all counts `= 4`). -/
theorem lemma3_5_sharp_k7 :
    IsMaximalASF 7 w7Sharp /\ w7Sharp.length = 28 /\ (forall a, a < 7 -> count a w7Sharp = 4) := by
  refine And.intro (isMaximalASFOverBool_sound (by decide)) (And.intro rfl ?_)
  intro a ha
  have hb : (List.range 7).all (fun x => count x w7Sharp == 4) = true := by decide
  exact eq_of_beq (List.all_eq_true.mp hb a (List.mem_range.mpr ha))

/-! ### Section 6: Lemma 3.6 (`C = 24`, pp. 10-11), `k = 6` Witness, and Theorem 3.1 -/

/-- Helper for Lemma 3.6: in a maximal word `w` over `Sigma_k` (`k >= 6`) of length `<= 4 * k - 5`
    with canonical decomposition `L`, `count (k - 1) (prefixP w L (k - 1)) = 1` is impossible. -/
private theorem lemma3_6_not_single_last {k : Nat} {w : List Nat} {L : Nat -> Nat}
    (hk : 6 <= k) (hm : IsMaximal k w) (d : IsLeftMaxDecomp k w L)
    (hlen : w.length <= 4 * k - 5) (h1 : count (k - 1) (prefixP w L (k - 1)) = 1) : False := by
  have hc_last := blockW_count_self_ge_one d (i := k - 1) (by omega) (by omega)
  have ha := count_take_L_add_blockW_last d (by omega) (k - 1)
  have hzero_k2 : count (k - 1) (w.take (L (k - 2))) = 0 := by simp only [prefixP] at h1; omega
  have hlm_k1 : IsLeftMaximal (k - 1) (w.take (L (k - 2))) := by
    refine And.intro (fun a ha' => ?_) (fun a ha' => ?_)
    . have hlt := wordOver_take d.wordOver a ha'
      have hne : Not (a = k - 1) := fun heq => by
        subst heq; have := (count_pos_iff_mem (k - 1) (w.take (L (k - 2)))).mpr ha'; omega
      omega
    . have hle := L_mono d (a := a) (b := k - 2) (by omega) (by omega)
      refine Exists.intro (w.take (L a)) (Exists.intro ((w.take (L (k - 2))).drop (L a))
        (And.intro ?_ (d.isSquare a (by omega))))
      conv => lhs; rw [<- List.take_append_drop (L a) (w.take (L (k - 2)))]
      rw [List.take_take, Nat.min_eq_left hle]
  have hLk2_ge : 4 * k - 11 <= L (k - 2) := by
    have hkl := korn_leftMaximal_lower_bound (k := k - 1) (by omega) hlm_k1
    rw [List.length_take_of_le (d.L_le_len (k - 2) (by omega))] at hkl; omega
  match exists_leftMaxDecomp ((isRightMaximal_iff_reverse k w).mp hm.2) with
  | Exists.intro fr (Exists.intro gr (Exists.intro Lr (And.intro hpr dr))) =>
  have hLr_ge := korn_prefix_length_ge dr (by omega)
  have hHr_ge : 2 * k - 4 <= halfLen Lr (k - 1) - 1 := by
    have := two_mul_halfLen dr (i := k - 1) (by omega); omega
  have hsq_rev := count_first_half_square dr (i := k - 1) (by omega) (fr (k - 1))
  have hcnt_half : count (fr (k - 1)) ((w.reverse.map fr).take (halfLen Lr (k - 1) - 1)) =
      count (k - 1) (w.reverse.take (halfLen Lr (k - 1) - 1)) := by
    rw [<- List.map_take]
    exact count_map_permOn hpr (wordOver_take (wordOver_reverse d.wordOver)) (by omega)
  have hcnt_tot : count (fr (k - 1)) (prefixP (w.reverse.map fr) Lr (k - 1)) =
      count (k - 1) (w.reverse.take (Lr (k - 1))) := by
    simp only [prefixP, <- List.map_take]
    exact count_map_permOn hpr (wordOver_take (wordOver_reverse d.wordOver)) (by omega)
  change 2 * _ = _ at hsq_rev
  rw [hcnt_half, hcnt_tot] at hsq_rev
  have hdrop_rev : count (k - 1) (w.reverse.drop (w.length - L (k - 2))) = 0 := by
    rw [List.drop_reverse, count_reverse]
    have hsub : w.length - (w.length - L (k - 2)) = L (k - 2) := by
      have := d.L_le_len (k - 2) (by omega); omega
    rw [hsub]; exact hzero_k2
  have hall_in_half : count (k - 1) (w.reverse.take (halfLen Lr (k - 1) - 1)) = count (k - 1) w := by
    have hs := count_take_add_drop (k - 1) (w.length - L (k - 2)) w.reverse
    rw [hdrop_rev, count_reverse] at hs
    have hm1 := count_take_mono (k - 1) (by omega : w.length - L (k - 2) <= halfLen Lr (k - 1) - 1) w.reverse
    have hm2 := count_take_le (k - 1) (halfLen Lr (k - 1) - 1) w.reverse
    rw [count_reverse] at hm2; omega
  have htot_le : count (k - 1) (w.reverse.take (Lr (k - 1))) <= count (k - 1) w := by
    have := count_take_le (k - 1) (Lr (k - 1)) w.reverse; rw [count_reverse] at this; exact this
  have hpos_w : 1 <= count (k - 1) w := by
    have := count_take_le (k - 1) (L (k - 1)) w; simp only [prefixP] at h1; omega
  split at hsq_rev <;> omega

/-- Helper for Lemma 3.6 Case 2: a maximal word `w` over `Sigma_k` (`k >= 6`) of length `<= 4 * k - 5`
    in canonical form `IsLeftMaxDecomp k w L` has exact length `L (k - 1) = 4 * k - 5`, exact counts
    `3` on `k - 1`, `2` on `m - 1, m`, `4` elsewhere, `|w_i| = 2` for all `i > m`, `k - 1` in the
    last 2 letters, and `k - 2` twice in the last 4 letters. -/
private theorem lemma3_6_canonical_tail {k : Nat} {w : List Nat} {L : Nat -> Nat}
    (hk : 6 <= k) (hm : IsMaximal k w) (d : IsLeftMaxDecomp k w L)
    (hlen : w.length <= 4 * k - 5) :
    w.length = 4 * k - 5 /\
    count (k - 1) w = 3 /\
    (forall a, a < k -> Not (a = k - 1) -> Not (count a w = 3)) /\
    1 <= count (k - 1) (w.drop (w.length - 2)) /\
    2 <= count (k - 2) (w.drop (w.length - 4)) /\
    Lemma33Result k w L /\
    (forall i, halfIdx k L < i -> i < k -> (blockW w L i).length = 2) /\
    (forall a, a < k -> count a w =
      if a = k - 1 then 3 else if a = halfIdx k L - 1 \/ a = halfIdx k L then 2 else 4) := by
  let m := halfIdx k L
  have hsp : 1 <= m /\ m <= k - 1 /\ L (m - 1) < halfLen L (k - 1) - 1 /\ halfLen L (k - 1) - 1 <= L m :=
    halfIdx_spec d (by omega)
  have hLk_le : L (k - 1) <= 4 * k - 5 := Nat.le_trans (d.L_le_len (k - 1) (by omega)) hlen
  have hne1 : Not (count (k - 1) (prefixP w L (k - 1)) = 1) :=
    fun h1 => lemma3_6_not_single_last hk hm d hlen h1
  have hodd_last : count (k - 1) (prefixP w L (k - 1)) % 2 = 1 := by
    have := prefixP_count_mod2 d (i := k - 1) (by omega) (k - 1)
    simp only [ite_true] at this; exact this
  have hclast_ge3 : 3 <= count (k - 1) (prefixP w L (k - 1)) := by omega
  have hmlt : m < k - 1 := by
    by_cases heq : m = k - 1
    . exfalso
      let lb (i : Nat) : Nat := if i = k - 1 then 3 else if i = k - 2 then 2 else 4
      have hle : forall i, i < k -> lb i <= count i (prefixP w L (k - 1)) := by
        intro i hi; simp only [lb]
        by_cases h1 : i = k - 1
        . subst h1; simp only [ite_true]; exact hclast_ge3
        . simp only [h1, ite_false]
          by_cases h2 : i = k - 2
          . subst h2; simp only [ite_true]
            have h2m : 2 <= count (m - 1) (prefixP w L (k - 1)) := korn_count_ge_two_m_pred d (by omega)
            rw [heq] at h2m
            have hsub : k - 1 - 1 = k - 2 := by omega
            rw [hsub] at h2m; exact h2m
          . simp only [h2, ite_false]; exact korn_count_ge_four_low d (by omega) (by omega)
      have hsum_le : sumRange k lb <= L (k - 1) := by
        rw [<- prefixP_length d (i := k - 1) (by omega)]
        simp only [prefixP]
        rw [<- sumRange_count_eq_length (wordOver_take d.wordOver)]
        exact sumRange_mono hle
      let defic (i : Nat) : Nat := (if i = k - 1 then 1 else 0) + (if i = k - 2 then 2 else 0)
      have hpt : forall i, i < k -> 4 <= lb i + defic i := by
        intro i _; simp only [lb, defic]; repeat (first | omega | split)
      have hs := sumRange_mono hpt
      rw [sumRange_const, sumRange_add] at hs; simp only [defic] at hs
      rw [sumRange_add, sumRange_ite_eq_rev k (k - 1) 1 (by omega),
          sumRange_ite_eq_rev k (k - 2) 2 (by omega)] at hs
      omega
    . omega
  let lb (i : Nat) : Nat := if i = k - 1 then 3 else if i = m - 1 \/ i = m then 2 else 4
  have hle_lb : forall i, i < k -> lb i <= count i (prefixP w L (k - 1)) := by
    intro i hi; simp only [lb]
    by_cases h1 : i = k - 1
    . subst h1; simp only [ite_true]; exact hclast_ge3
    . simp only [h1, ite_false]
      by_cases h2 : i = m - 1 \/ i = m
      . simp only [h2, ite_true]
        cases h2 with
        | inl hmp => rw [hmp]; exact korn_count_ge_two_m_pred d (by omega)
        | inr hmm => rw [hmm]; exact korn_count_ge_two_m d (by omega) hmlt
      . simp only [h2, ite_false]
        by_cases hlow : i + 1 < m
        . exact korn_count_ge_four_low d (by omega) hlow
        . exact korn_count_ge_four_high d (by omega) (by omega) (by omega)
  have hsum_lb : sumRange k lb = 4 * k - 5 := by
    let defic (i : Nat) : Nat :=
      (if i = k - 1 then 1 else 0) + (if i = m - 1 then 2 else 0) + (if i = m then 2 else 0)
    have hpt : forall i, i < k -> lb i + defic i = 4 := by
      intro i _; simp only [lb, defic]; repeat (first | omega | split)
    have h4 : sumRange k (fun i => lb i + defic i) = 4 * k := by
      rw [sumRange_congr hpt, sumRange_const]; omega
    rw [sumRange_add] at h4; simp only [defic] at h4
    rw [sumRange_add, sumRange_add,
        sumRange_ite_eq_rev k (k - 1) 1 (by omega),
        sumRange_ite_eq_rev k (m - 1) 2 (by omega),
        sumRange_ite_eq_rev k m 2 (by omega)] at h4
    omega
  have hsum_pre : sumRange k (fun i => count i (prefixP w L (k - 1))) = L (k - 1) := by
    rw [<- prefixP_length d (i := k - 1) (by omega)]
    exact sumRange_count_eq_length (wordOver_take d.wordOver)
  have hLk_eq : L (k - 1) = 4 * k - 5 := by have := sumRange_mono hle_lb; omega
  have hwlen_eq : w.length = 4 * k - 5 := by have := d.L_le_len (k - 1) (by omega); omega
  have hpre_eq_w : prefixP w L (k - 1) = w := by
    simp only [prefixP, hLk_eq, <- hwlen_eq, List.take_length]
  have hcnt_exact : forall a, a < k -> count a w = lb a := by
    intro a ha
    have heq := eq_of_le_of_sumRange_eq hle_lb (by rw [hsum_lb, hsum_pre, hLk_eq]) a ha
    rw [hpre_eq_w] at heq; exact heq.symm
  have hcap4 : forall a, count a w <= 4 := by
    intro a
    by_cases ha : a < k
    . rw [hcnt_exact a ha]; simp only [lb]; repeat (first | omega | split)
    . rw [count_eq_zero_of_ge d.wordOver (by omega)]; omega
  have hres := lemma3_3 d hk (by omega) hcap4 (by
    intro h; have := hcnt_exact (k - 1) (by omega); simp only [lb, ite_true] at this; omega)
  have hall_high2 : forall i, m < i -> i < k -> (blockW w L i).length = 2 := by
    cases hres.high_blocks with
    | inl hall => exact hall
    | inr hex =>
        exfalso
        cases hex with
        | intro j0 hj0 =>
            have hmp_eq2 : count (m - 1) w = 2 := by
              have := hcnt_exact (m - 1) (by omega)
              simp only [lb, show Not (m - 1 = k - 1) by omega, true_or, ite_true, ite_false] at this
              exact this
            have h1 : 1 <= count (m - 1) (w.take (L (m - 1))) := by
              have := prefixP_count_mod2 d (i := m - 1) (by omega) (m - 1)
              simp only [prefixP, ite_true] at this; omega
            have hadd := count_take_L_add_blockW d (i := j0) (by omega) hj0.2.1 (m - 1)
            have hm := count_take_mono (m - 1) (L_mono d (a := m - 1) (b := j0 - 1) (by omega) (by omega)) w
            have hleW := count_take_le (m - 1) (L j0) w
            have h2 : count (m - 1) (blockW w L j0) = 2 := hj0.2.2.2.1
            omega
  have hlen_k1 : L (k - 1) - L (k - 2) = 2 := by
    have hsub : k - 1 - 1 = k - 2 := by omega
    rw [<- hsub, <- blockW_len_eq d (i := k - 1) (by omega) (by omega)]
    exact hall_high2 (k - 1) (by have := hres.m_bounds.2; omega) (by omega)
  have hlen_k2 : L (k - 2) - L (k - 3) = 2 := by
    have hsub : k - 2 - 1 = k - 3 := by omega
    rw [<- hsub, <- blockW_len_eq d (i := k - 2) (by omega) (by omega)]
    exact hall_high2 (k - 2) (by have := hres.m_bounds.2; omega) (by omega)
  have hdrop2 : 1 <= count (k - 1) (w.drop (w.length - 2)) := by
    have hlt := d.L_strictMono (k - 2) (k - 1) (by omega) (by omega)
    have hsub : w.length - 2 = L (k - 2) := by omega
    have hp : k - 1 - 1 = k - 2 := by omega
    rw [hsub, drop_eq_slice, hwlen_eq, <- hLk_eq, <- hp, <- blockW_eq_slice w L (i := k - 1) (by omega)]
    exact blockW_count_self_ge_one d (i := k - 1) (by omega) (by omega)
  have hdrop4 : 2 <= count (k - 2) (w.drop (w.length - 4)) := by
    have hlt1 := d.L_strictMono (k - 3) (k - 2) (by omega) (by omega)
    have hlt2 := d.L_strictMono (k - 2) (k - 1) (by omega) (by omega)
    have hsub : w.length - 4 = L (k - 3) := by omega
    rw [hsub, drop_eq_slice, hwlen_eq, <- hLk_eq]
    have hc1 := blockW_count_self_ge_one d (i := k - 2) (by omega) (by omega)
    have hc2 : 1 <= count (k - 2) (blockW w L (k - 1)) := by
      have := blockW_count_pred_ge_one d (i := k - 1) (by omega) (by omega)
      have hp : k - 1 - 1 = k - 2 := by omega
      rw [hp] at this; exact this
    have hs := count_slice_add (k - 2) w (Nat.le_of_lt hlt1) (Nat.le_of_lt hlt2)
    have hb1 : blockW w L (k - 2) = slice w (L (k - 3)) (L (k - 2)) := by
      have h := blockW_eq_slice w L (i := k - 2) (by omega)
      have hp : k - 2 - 1 = k - 3 := by omega
      rw [hp] at h; exact h
    have hb2 : blockW w L (k - 1) = slice w (L (k - 2)) (L (k - 1)) := by
      have h := blockW_eq_slice w L (i := k - 1) (by omega)
      have hp : k - 1 - 1 = k - 2 := by omega
      rw [hp] at h; exact h
    rw [<- hb1, <- hb2] at hs; omega
  refine And.intro hwlen_eq (And.intro ?_ (And.intro ?_ (And.intro hdrop2
    (And.intro hdrop4 (And.intro hres (And.intro hall_high2 hcnt_exact))))))
  . have := hcnt_exact (k - 1) (by omega); simp only [lb, ite_true] at this; exact this
  . intro a ha hne
    have := hcnt_exact a ha; simp only [lb, hne, ite_false] at this; split at this <;> omega

/-- Lemma 3.6 (Section 3, pp. 10-11): for every `k >= 6`, every maximal word over `Sigma_k` has
    length at least `4 * k - 4` (giving `C = 24` at `k = 7`). -/
theorem lemma3_6 {k : Nat} {w : List Nat} (hk : 6 <= k) (hm : IsMaximal k w) :
    4 * k - 4 <= w.length := by
  by_cases hge : 4 * k - 4 <= w.length
  . exact hge
  . exfalso
    have hlen : w.length <= 4 * k - 5 := by omega
    match exists_leftMaxDecomp hm.1 with
    | Exists.intro f (Exists.intro g (Exists.intro L (And.intro hp d))) =>
    let w' := w.map f
    have d : IsLeftMaxDecomp k w' L := d
    have hm' : IsMaximal k w' := isMaximal_map_permOn hp hm
    have hlen' : w'.length <= 4 * k - 5 := by simp [w', hlen]
    match lemma3_6_canonical_tail hk hm' d hlen' with
    | And.intro hwlen (And.intro hc3_fwd (And.intro huniq3 (And.intro _
        (And.intro _ (And.intro hres (And.intro hall_high2 hcnt_all)))))) =>
    match exists_leftMaxDecomp ((isRightMaximal_iff_reverse k w').mp hm'.2) with
    | Exists.intro fr (Exists.intro gr (Exists.intro Lr (And.intro hpr dr))) =>
    let wr := w'.reverse.map fr
    have dr : IsLeftMaxDecomp k wr Lr := dr
    have hmr : IsMaximal k wr := isMaximal_map_permOn hpr (isMaximal_reverse hm')
    have hlenr : wr.length <= 4 * k - 5 := by simp [wr, hwlen]
    match lemma3_6_canonical_tail hk hmr dr hlenr with
    | And.intro _ (And.intro hc3_rev (And.intro _ (And.intro hdrop2_rev
        (And.intro hdrop4_rev (And.intro _ (And.intro _ _)))))) =>
    have hgr_last : gr (k - 1) = k - 1 := by
      have hc3 : count (gr (k - 1)) w' = 3 := by
        rw [<- count_reverse]
        have := count_map_permOn_inv hpr (wordOver_reverse d.wordOver) (a := k - 1) (by omega)
        rw [<- this]; exact hc3_rev
      by_cases heq : gr (k - 1) = k - 1
      . exact heq
      . exact absurd hc3 (huniq3 (gr (k - 1)) (hpr.inv_lt (k - 1) (by omega)) heq)
    have hlen_wr : wr.length = w'.length := by simp [wr]
    have hk1_first2 : 1 <= count (k - 1) (w'.take 2) := by
      rw [hlen_wr] at hdrop2_rev
      have hcnt : count (k - 1) (wr.drop (w'.length - 2)) =
          count (gr (k - 1)) (w'.reverse.drop (w'.length - 2)) := by
        simp only [wr, <- List.map_drop]
        exact count_map_permOn_inv hpr (wordOver_drop (wordOver_reverse d.wordOver)) (by omega)
      rw [hcnt, hgr_last, List.drop_reverse, count_reverse,
          show w'.length - (w'.length - 2) = 2 by omega] at hdrop2_rev
      exact hdrop2_rev
    have hm1 : halfIdx k L = 1 := by
      have hlo := hres.last_occ
      have hzero_before : count (k - 1) (w'.take (L (halfIdx k L - 1))) = 0 := by
        have hle1 : L (halfIdx k L - 1) <= halfLen L (halfIdx k L) - 1 := Nat.le_of_lt hres.half_m_gt
        have hle2 : halfLen L (halfIdx k L) - 1 <= halfLen L (k - 1) - 1 := by
          have := halfLen_mono d (a := halfIdx k L) (b := k - 1) (by have := hres.m_bounds.2; omega) (by omega)
          omega
        have hle3 : halfLen L (k - 1) - 1 <= L (halfIdx k L) := hres.half_last_le
        have hle4 := L_mono d (a := halfIdx k L) (b := k - 2) (by have := hres.m_bounds.2; omega) (by omega)
        have hle5 := L_mono d (a := k - 2) (b := k - 1) (by omega) (by omega)
        have s1 := count_slice_add (k - 1) w' (Nat.zero_le _) hle1
        have s2 := count_slice_add (k - 1) w' (Nat.zero_le _) hle2
        have s3 := count_slice_add (k - 1) w' (Nat.zero_le _) hle3
        have s4 := count_slice_add (k - 1) w' (Nat.zero_le _) hle4
        have s5 := count_take_L_add_blockW_last d (by omega) (k - 1)
        have hleW := count_take_le (k - 1) (L (k - 1)) w'
        simp only [slice_zero] at s1 s2 s3 s4
        omega
      by_cases hge2 : 2 <= halfIdx k L
      . exfalso
        have hL1_ge3 := L_ge_two_mul_add_one d (i := 1) (by omega)
        have hle_1m := L_mono d (a := 1) (b := halfIdx k L - 1) (by omega)
          (by have := hres.m_bounds.2; omega)
        have hm := count_take_mono (k - 1) (by omega : 2 <= L (halfIdx k L - 1)) w'
        omega
      . have := hres.m_bounds.1; omega
    have hrep_first4 : 2 <= count (gr (k - 2)) (w'.take 4) := by
      rw [hlen_wr] at hdrop4_rev
      have hcnt : count (k - 2) (wr.drop (w'.length - 4)) =
          count (gr (k - 2)) (w'.reverse.drop (w'.length - 4)) := by
        simp only [wr, <- List.map_drop]
        exact count_map_permOn_inv hpr (wordOver_drop (wordOver_reverse d.wordOver)) (by omega)
      rw [hcnt, List.drop_reverse, count_reverse,
          show w'.length - (w'.length - 4) = 4 by omega] at hdrop4_rev
      exact hdrop4_rev
    have hcnt_s1_le2 (a : Nat) (ha : a < k) : count a (w'.take (L 1)) <= 2 := by
      have hca := hcnt_all a ha; rw [hm1] at hca
      by_cases ha0 : a = 0
      . subst ha0; simp only [Nat.sub_self, true_or, ite_true] at hca
        have := count_take_le 0 (L 1) w'; split at hca <;> omega
      . by_cases ha1 : a = 1
        . subst ha1; simp only [Nat.sub_self, or_true, ite_true] at hca
          have := count_take_le 1 (L 1) w'; split at hca <;> omega
        . by_cases hak1 : a = k - 1
          . subst hak1
            have hc_l := blockW_count_self_ge_one d (i := k - 1) (by omega) (by omega)
            have s1 := count_take_mono (k - 1) (L_mono d (a := 1) (b := k - 2) (by omega) (by omega)) w'
            have s2 := count_take_L_add_blockW_last d (by omega) (k - 1)
            have hleW := count_take_le (k - 1) (L (k - 1)) w'; omega
          . have hle2 := count_high_in_prefix_m_le_two (i := a) d hk (by rw [hm1]; omega) (by omega)
              (by simp only [Nat.sub_self, ha0, ha1, hak1, or_self, ite_false] at hca; omega)
            rw [hm1] at hle2; exact hle2
    have hL1_ge : 2 * k - 3 <= L 1 := by
      have hL_eq : forall i, 1 <= i -> i < k -> L i = L 1 + 2 * (i - 1) := by
        intro i hi1 hik
        induction i with
        | zero => omega
        | succ i' ih =>
            by_cases he : i' = 0
            . subst he; simp
            . have h1 := ih (by omega) (by omega)
              have hbw := blockW_succ_length d hik
              have hlen2 := hall_high2 (i' + 1) (by omega) hik
              have hlt := d.L_strictMono i' (i' + 1) (Nat.lt_succ_self i') hik
              omega
      have hLk1 := hL_eq (k - 1) (by omega) (by omega)
      have hLk_ge := korn_prefix_length_ge d (by omega)
      omega
    have hH1_ge4 : 4 <= halfLen L 1 - 1 := by
      have := two_mul_halfLen d (i := 1) (by omega); omega
    have hsq1 := count_first_half_square d (i := 1) (by omega) (gr (k - 2))
    have hle2 := hcnt_s1_le2 (gr (k - 2)) (hpr.inv_lt (k - 2) (by omega))
    have hm4 := count_take_mono (gr (k - 2)) hH1_ge4 w'
    change 2 * ((if 1 = gr (k - 2) then 1 else 0) + count (gr (k - 2)) (w'.take (halfLen L 1 - 1))) =
      (if 1 = gr (k - 2) then 1 else 0) + count (gr (k - 2)) (w'.take (L 1)) at hsq1
    split at hsq1 <;> omega

/-- Sharpness witness for Lemma 3.6 (Section 3, p. 11): Korn's length-20 maximal abelian
    square-free word over `Sigma_6`. -/
def w6Sharp : List Nat :=
  [0, 1, 0, 2, 1, 4, 5, 3, 4, 0, 5, 1, 2, 0, 1, 4, 3, 5, 4, 5]

/-- Kernel-checked certification of `w6Sharp` (`IsMaximalASF 6`, length `20`). -/
theorem lemma3_6_sharp_k6 : IsMaximalASF 6 w6Sharp /\ w6Sharp.length = 20 :=
  And.intro (isMaximalASFOverBool_sound (by decide)) rfl

/-- Exact minimal maximal abelian square-free length `l(6) = 20` (Section 3, p. 11). -/
theorem exact_min_len_k6 : IsMinMaximalASFLen 6 20 :=
  And.intro (Exists.intro w6Sharp lemma3_6_sharp_k6)
    (fun _ h => by have := lemma3_6 (k := 6) (by omega) h.1; omega)

/-- Sharp bounds at `k = 7`: `24 <= l(7) <= 28` (Section 3, p. 10). -/
theorem bounds_k7 : HasMaximalASFOfLen 7 28 /\ (forall w, IsMaximal 7 w -> 24 <= w.length) :=
  And.intro (Exists.intro w7Sharp (And.intro lemma3_5_sharp_k7.1 lemma3_5_sharp_k7.2.1))
    (fun _ hm => by have := lemma3_6 (k := 7) (by omega) hm; omega)

/-- Theorem 3.1 (Five-Bound, Section 3, p. 4): for `k >= 7`, every maximal word over `Sigma_k`
    has length at least `5 * k - 11` (stated subtraction-safely as `5 * k <= w.length + 11`). -/
theorem theorem3_1_five_bound {k : Nat} {w : List Nat} (hk : 7 <= k) (hm : IsMaximal k w) :
    5 * k <= w.length + 11 := by
  have h32 := lemma3_2 (A := 19) (B := 8) (C := 24) (by omega) (by omega)
    (fun u hu => lemma3_4 (by omega) hu)
    (fun u hu => lemma3_5 (by omega) hu)
    (fun u hu => by have := lemma3_6 (k := 7) (by omega) hu; omega)
    k w (by omega) hm
  omega

/-- Theorem 3.1 (Six-Bound, Section 3, p. 4): for ALL `k : Nat`, every maximal word over `Sigma_k`
    satisfies `6 * k <= w.length + 29` (equivalently `6 * k - 29 <= w.length`). -/
theorem theorem3_1_six_bound {k : Nat} {w : List Nat} (hm : IsMaximal k w) :
    6 * k <= w.length + 29 := by
  by_cases hk7 : 7 <= k
  . have h32 := lemma3_2 (A := 19) (B := 8) (C := 24) (by omega) (by omega)
      (fun u hu => lemma3_4 (by omega) hu)
      (fun u hu => lemma3_5 (by omega) hu)
      (fun u hu => by have := lemma3_6 (k := 7) (by omega) hu; omega)
      k w (by omega) hm
    by_cases hk19 : 19 <= k
    . have := h32.2 hk19; omega
    . have := h32.1; omega
  . by_cases hk6 : k = 6
    . subst hk6; have := lemma3_6 (k := 6) (by omega) hm; omega
    . by_cases hk5 : k = 5
      . subst hk5; have := korn_leftMaximal_lower_bound (k := 5) (by omega) hm.1; omega
      . omega

/-- Theorem 3.1 (Section 3, p. 4): unified lower bounds on maximal words over `Sigma_k`. -/
theorem theorem3_1 {k : Nat} {w : List Nat} (hm : IsMaximal k w) :
    6 * k <= w.length + 29 /\ (7 <= k -> 5 * k <= w.length + 11) :=
  And.intro (theorem3_1_six_bound hm) (fun hk => theorem3_1_five_bound hk hm)

end Bullock04
