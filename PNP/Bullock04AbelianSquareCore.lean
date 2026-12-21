/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Bullock (EJC 2004) Module 1: Abelian Square-Free Core, Zimin/Korn Witnesses, & Korn Decomposition

This module provides the pure standalone `Init` (zero-Mathlib, zero-black-box) foundations for
Evan M. Bullock, *"Improved bounds on the length of maximal abelian square-free words"*,
*The Electronic Journal of Combinatorics*, Vol. 11(1), Paper R17, pp. 1-12 (2004),
`doi:10.37236/1770`.

## Contents

1. **Words, Parikh Counts, Finite Sums, and Alphabet Permutations (`WordOver`, `count`,
   `sumRange`, `SameParikh`, `PermOn`):**
   - Alphabet membership `WordOver k w` over `Sigma_k = {0, ..., k - 1}`.
   - Exact occurrence counts `count`, finite sums `sumRange`, and length-sum identity
     `sumRange_count_eq_length`.
   - Parikh equivalence `SameParikh` proved equivalent to `List.Perm` (`sameParikh_iff_perm`).
   - Bijective alphabet renamings `PermOn k f g` with exact Parikh count transport.
2. **Abelian Squares, Maximality, and Deletion Invariance (`IsAbelianSquare`,
   `IsAbelianSquareFree`, `IsLeftMaximal`, `IsRightMaximal`, `IsMaximal`, `deleteLetter`):**
   - Half-split characterization `isAbelianSquare_iff_take_drop` and odd-count refutation.
   - Equivalence of left-maximality with non-free left extensions on abelian square-free words
     (`isLeftMaximal_iff_not_free_cons`), reversal duality (`isRightMaximal_iff_reverse`),
     and letter-deletion preservation (`deleteLetter_isLeftMaximal`, `deleteLetter_isMaximal`).
3. **Sound Executable Decision Procedures (`sameParikhOverBool`, `isAbelianSquareFreeOverBool`,
   `isLeftMaximalOverBool`, `isMaximalASFOverBool`):**
   - Kernel-checked boolean checkers used to certify concrete words without `native_decide`.
4. **Zimin Words, Korn Words, and Small-Alphabet Witnesses (`ziminWord`, `kornY4..7`, `optWord3`):**
   - Recursive Zimin words `z_k` of exact length `2 ^ k - 1`, proved maximal abelian square-free
     for all `k >= 1`.
   - Korn's maximal abelian square-free words `y_4..y_7` (length `6 * k - 10`) and their optimal
     left-maximal abelian square-free `4 * k - 7` prefixes.
   - Exact minimal maximal abelian square-free witness `optWord3 = [0, 1, 0, 2, 1, 2]` for `k = 3`.
5. **Inline Korn Left-Maximal Decomposition and `4 * k - 7` Lower Bound (`IsLeftMaxDecomp`):**
   - Complete constructive decomposition `w = 0 w_1 ... w_{k-1} e` (`exists_leftMaxDecomp`),
     block parities, incremental half-blocks `hBlock` with exact count equation
     `hBlock_count_eq`, halfway-point block index `halfIdx` (`k >= 3` guard plus `k = 1, 2`
     base cases and `001` boundary witness), Korn's `4 * k - 7` lower bound
     (`korn_leftMaximal_lower_bound`), the permutation-invariant bound of at most 3 letters with
     count `< 4` (`korn_at_most_three_lt_four`), and exact minimal lengths `l(1) = 1`, `l(2) = 3`,
     and `l(3) = 6`.
-/

namespace Bullock04

/-! ### Section 1: Words, Parikh Counts, Finite Sums, and Alphabet Permutations -/

/-- A word over the `k`-letter alphabet `Sigma_k = {0, ..., k - 1}` has all letters `< k`. -/
def WordOver (k : Nat) (w : List Nat) : Prop :=
  forall a, List.Mem a w -> a < k

/-- Exact number of occurrences of letter `x` in word `w`. -/
def count (x : Nat) : List Nat -> Nat
  | [] => 0
  | a :: w => (if a = x then 1 else 0) + count x w

/-- Finite sum `f 0 + f 1 + ... + f (n - 1)`. -/
def sumRange : Nat -> (Nat -> Nat) -> Nat
  | 0, _ => 0
  | n + 1, f => sumRange n f + f n

/-- Two words are Parikh-equivalent when every letter occurs equally often in both. -/
def SameParikh (u v : List Nat) : Prop :=
  forall x, count x u = count x v

/-- A pair `(f, g)` forms a bijection on `Sigma_k = {0, ..., k - 1}`. -/
structure PermOn (k : Nat) (f g : Nat -> Nat) : Prop where
  -- Forward map lands in `Sigma_k`
  fwd_lt : forall a, a < k -> f a < k
  -- Inverse map lands in `Sigma_k`
  inv_lt : forall a, a < k -> g a < k
  -- Left inverse law on `Sigma_k`
  left_inv : forall a, a < k -> g (f a) = a
  -- Right inverse law on `Sigma_k`
  right_inv : forall a, a < k -> f (g a) = a

/-- `WordOver` on the empty word. -/
theorem wordOver_nil (k : Nat) : WordOver k [] :=
  fun _ h => nomatch h

/-- `WordOver` characterization on `a :: w`. -/
theorem wordOver_cons {k a : Nat} {w : List Nat} :
    WordOver k (a :: w) <-> a < k /\ WordOver k w := by
  constructor
  . intro h
    exact And.intro (h a (List.Mem.head w)) (fun b hb => h b (List.Mem.tail a hb))
  . intro h b hb
    cases hb with
    | head => exact h.1
    | tail _ hb' => exact h.2 b hb'

/-- `WordOver` characterization on `u ++ v`. -/
theorem wordOver_append {k : Nat} {u v : List Nat} :
    WordOver k (u ++ v) <-> WordOver k u /\ WordOver k v := by
  constructor
  . intro h
    exact And.intro
      (fun a ha => h a (List.mem_append_left v ha))
      (fun a ha => h a (List.mem_append_right u ha))
  . intro h a ha
    cases List.mem_append.mp ha with
    | inl h1 => exact h.1 a h1
    | inr h2 => exact h.2 a h2

/-- `WordOver` is preserved by `List.reverse`. -/
theorem wordOver_reverse {k : Nat} {w : List Nat} (hw : WordOver k w) :
    WordOver k w.reverse :=
  fun a ha => hw a (List.mem_reverse.mp ha)

/-- `WordOver` is preserved by `List.take`. -/
theorem wordOver_take {k n : Nat} {w : List Nat} (hw : WordOver k w) :
    WordOver k (w.take n) :=
  fun a ha => hw a (List.mem_of_mem_take ha)

/-- `WordOver` is preserved by `List.drop`. -/
theorem wordOver_drop {k n : Nat} {w : List Nat} (hw : WordOver k w) :
    WordOver k (w.drop n) :=
  fun a ha => hw a (List.mem_of_mem_drop ha)

/-- `WordOver` is preserved by `List.filter`. -/
theorem wordOver_filter {k : Nat} {p : Nat -> Bool} {w : List Nat} (hw : WordOver k w) :
    WordOver k (w.filter p) :=
  fun a ha => hw a (List.mem_filter.mp ha).1

/-- `WordOver` is monotone in the alphabet size. -/
theorem wordOver_mono {k1 k2 : Nat} {w : List Nat} (hk : k1 <= k2) (hw : WordOver k1 w) :
    WordOver k2 w :=
  fun a ha => Nat.lt_of_lt_of_le (hw a ha) hk

/-- Count in the empty word is zero. -/
@[simp] theorem count_nil (x : Nat) : count x [] = 0 := rfl

/-- Count step on `a :: w`. -/
@[simp] theorem count_cons (x a : Nat) (w : List Nat) :
    count x (a :: w) = (if a = x then 1 else 0) + count x w := rfl

/-- Count of the head element itself. -/
theorem count_cons_self (a : Nat) (w : List Nat) :
    count a (a :: w) = 1 + count a w := by
  simp

/-- Count of an element distinct from the head. -/
theorem count_cons_ne {x a : Nat} (h : Not (a = x)) (w : List Nat) :
    count x (a :: w) = count x w := by
  simp [h]

/-- Count in a singleton word. -/
@[simp] theorem count_singleton (x a : Nat) :
    count x [a] = if a = x then 1 else 0 := by
  simp

/-- Count is additive over concatenation. -/
@[simp] theorem count_append (x : Nat) (u v : List Nat) :
    count x (u ++ v) = count x u + count x v := by
  induction u with
  | nil => simp
  | cons a u ih =>
      simp only [List.cons_append, count_cons, ih]
      omega

/-- Count is invariant under reversal. -/
@[simp] theorem count_reverse (x : Nat) (w : List Nat) :
    count x w.reverse = count x w := by
  induction w with
  | nil => simp
  | cons a w ih =>
      simp only [List.reverse_cons, count_append, count_cons, count_nil, ih]
      omega

/-- A letter absent from `w` has count zero. -/
theorem count_eq_zero_of_not_mem {x : Nat} {w : List Nat} (h : Not (List.Mem x w)) :
    count x w = 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      have hne : Not (a = x) := fun heq => by subst heq; exact h (List.Mem.head w)
      have htail : Not (List.Mem x w) := fun hm => h (List.Mem.tail a hm)
      simp [hne, ih htail]

/-- Positive count is equivalent to list membership. -/
theorem count_pos_iff_mem (x : Nat) (w : List Nat) :
    0 < count x w <-> List.Mem x w := by
  induction w with
  | nil =>
      constructor
      . intro h; simp only [count_nil] at h; omega
      . intro h; cases h
  | cons a w ih =>
      constructor
      . intro h
        by_cases heq : a = x
        . subst heq; exact List.Mem.head w
        . simp [heq] at h
          exact List.Mem.tail a (ih.mp h)
      . intro h
        cases h with
        | head => simp only [count_cons, ite_true]; omega
        | tail _ ht =>
            have hp := ih.mpr ht
            simp only [count_cons]
            omega

/-- Any letter with positive count is a member of the word. -/
theorem mem_of_count_pos {x : Nat} {w : List Nat} (h : 0 < count x w) :
    List.Mem x w :=
  (count_pos_iff_mem x w).mp h

/-- Any letter out of `Sigma_k` has count zero in a `WordOver k` word. -/
theorem count_eq_zero_of_ge {k x : Nat} {w : List Nat} (hw : WordOver k w) (hx : k <= x) :
    count x w = 0 :=
  count_eq_zero_of_not_mem (fun hm => Nat.not_lt.mpr hx (hw x hm))

/-- Count of any letter is bounded by the word length. -/
theorem count_le_length (x : Nat) (w : List Nat) : count x w <= w.length := by
  induction w with
  | nil => simp
  | cons a w ih =>
      simp only [count_cons, List.length_cons]
      by_cases h : a = x <;> simp [h] <;> omega

/-- Splitting a word at `n` splits every letter's count. -/
theorem count_take_add_drop (x n : Nat) (w : List Nat) :
    count x (w.take n) + count x (w.drop n) = count x w := by
  rw [<- count_append, List.take_append_drop]

/-- Count in a prefix is at most count in the full word. -/
theorem count_take_le (x n : Nat) (w : List Nat) :
    count x (w.take n) <= count x w := by
  have h := count_take_add_drop x n w
  omega

/-- Count in a suffix is at most count in the full word. -/
theorem count_drop_le (x n : Nat) (w : List Nat) :
    count x (w.drop n) <= count x w := by
  have h := count_take_add_drop x n w
  omega

/-- Count in `w.take m` is monotone in `m`. -/
theorem count_take_mono (x : Nat) {m n : Nat} (hmn : m <= n) (w : List Nat) :
    count x (w.take m) <= count x (w.take n) := by
  have htake : (w.take n).take m = w.take m := by
    rw [List.take_take, Nat.min_eq_left hmn]
  rw [<- htake]
  exact count_take_le x m (w.take n)

/-- Count in a filtered word equals count if the predicate holds on `x`, else `0`. -/
theorem count_filter (p : Nat -> Bool) (x : Nat) (w : List Nat) :
    count x (w.filter p) = if p x = true then count x w else 0 := by
  induction w with
  | nil => simp
  | cons a w ih =>
      simp only [List.filter_cons]
      cases hpa : p a with
      | false =>
          by_cases hax : a = x
          . subst hax; simp [hpa, ih]
          . simp [hax, ih]
      | true =>
          by_cases hax : a = x
          . subst hax; simp [hpa, ih]
          . simp [hax, ih]

/-- Count after mapping by a function injective on the elements of `w`. -/
theorem count_map_of_inj {f : Nat -> Nat} {w : List Nat} {x y : Nat}
    (hxy : f x = y) (hinj : forall a, List.Mem a w -> f a = y -> a = x) :
    count y (w.map f) = count x w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      have ih' := ih (fun b hb => hinj b (List.Mem.tail a hb))
      simp only [List.map_cons, count_cons, ih']
      by_cases hax : a = x
      . subst hax; simp [hxy]
      . have hne : Not (f a = y) := fun hfa => hax (hinj a (List.Mem.head w) hfa)
        simp [hax, hne]

/-- Sum over an empty range is zero. -/
@[simp] theorem sumRange_zero (f : Nat -> Nat) : sumRange 0 f = 0 := rfl

/-- Sum step on `n + 1`. -/
@[simp] theorem sumRange_succ (n : Nat) (f : Nat -> Nat) :
    sumRange (n + 1) f = sumRange n f + f n := rfl

/-- Pointwise addition distributes over `sumRange`. -/
theorem sumRange_add (n : Nat) (f g : Nat -> Nat) :
    sumRange n (fun i => f i + g i) = sumRange n f + sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [sumRange_succ, ih]; omega

/-- Pointwise congruence for `sumRange`. -/
theorem sumRange_congr {n : Nat} {f g : Nat -> Nat} (h : forall i, i < n -> f i = g i) :
    sumRange n f = sumRange n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [sumRange_succ, ih (fun i hi => h i (Nat.lt_succ_of_lt hi)), h n (Nat.lt_succ_self n)]

/-- Pointwise monotonicity for `sumRange`. -/
theorem sumRange_mono {n : Nat} {f g : Nat -> Nat} (h : forall i, i < n -> f i <= g i) :
    sumRange n f <= sumRange n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
      have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
      have h2 := h n (Nat.lt_succ_self n)
      simp only [sumRange_succ]
      omega

/-- Sum of a constant `c` over `n` indices is `n * c`. -/
theorem sumRange_const (n c : Nat) : sumRange n (fun _ => c) = n * c := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [sumRange_succ, ih, Nat.succ_mul]

/-- Pulling out a single term `i < n` from `sumRange n f`. -/
theorem sumRange_pull_one {n i : Nat} (hi : i < n) (f : Nat -> Nat) :
    sumRange n f = f i + sumRange n (fun j => if j = i then 0 else f j) := by
  induction n with
  | zero => omega
  | succ n ih =>
      simp only [sumRange_succ]
      by_cases heq : n = i
      . subst heq
        have hzero : sumRange n (fun j => if j = n then 0 else f j) = sumRange n f :=
          sumRange_congr (fun j hj => by
            have hne : Not (j = n) := Nat.ne_of_lt hj
            simp [hne])
        simp [hzero]
        omega
      . have hlt : i < n := by omega
        simp only [heq, ite_false]
        rw [ih hlt]
        omega

/-- A single term `f i` (`i < n`) is bounded by `sumRange n f`. -/
theorem le_sumRange {n i : Nat} (hi : i < n) (f : Nat -> Nat) :
    f i <= sumRange n f := by
  rw [sumRange_pull_one hi f]
  omega

/-- If `f <= g` pointwise on `[0, n)` and their sums agree, then `f = g` pointwise on `[0, n)`. -/
theorem eq_of_le_of_sumRange_eq {n : Nat} {f g : Nat -> Nat}
    (hle : forall i, i < n -> f i <= g i) (heq : sumRange n f = sumRange n g) :
    forall i, i < n -> f i = g i := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
      have hsum_le : sumRange n f <= sumRange n g :=
        sumRange_mono (fun i hi => hle i (Nat.lt_succ_of_lt hi))
      have hlast_le : f n <= g n := hle n (Nat.lt_succ_self n)
      simp only [sumRange_succ] at heq
      have hsum_eq : sumRange n f = sumRange n g := by omega
      have hlast_eq : f n = g n := by omega
      intro i hi
      by_cases hin : i = n
      . subst hin; exact hlast_eq
      . exact ih (fun j hj => hle j (Nat.lt_succ_of_lt hj)) hsum_eq i (by omega)

/-- Indicator sum of a single index `a < n` is `1` (else `0`). -/
theorem sumRange_ite_eq (n a : Nat) :
    sumRange n (fun i => if a = i then 1 else 0) = if a < n then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [sumRange_succ, ih]
      by_cases h1 : a < n
      . have hne : Not (a = n) := Nat.ne_of_lt h1
        have hlt : a < n + 1 := Nat.lt_succ_of_lt h1
        simp [h1, hne, hlt]
      . by_cases h2 : a = n
        . subst h2; simp
        . have hge : Not (a < n + 1) := by omega
          simp [h1, h2, hge]

/-- Indicator sum of a single index `a < n` with flipped equality `i = a`. -/
theorem sumRange_ite_eq_rev (n a c : Nat) (ha : a < n) :
    sumRange n (fun i => if i = a then c else 0) = c := by
  rw [sumRange_pull_one ha]
  simp only [ite_true]
  have hz : sumRange n (fun j => if j = a then 0 else if j = a then c else 0) = 0 := by
    rw [sumRange_congr (g := fun _ => 0) (fun j _ => by by_cases hja : j = a <;> simp [hja]),
        sumRange_const]
    simp
  omega

/-- The sum of counts of all letters `< k` equals `w.length` for any `WordOver k w`. -/
theorem sumRange_count_eq_length {k : Nat} {w : List Nat} (hw : WordOver k w) :
    sumRange k (fun a => count a w) = w.length := by
  induction w with
  | nil =>
      simp only [count_nil, List.length_nil]
      rw [sumRange_const]
      simp
  | cons a w ih =>
      have hw' := wordOver_cons.mp hw
      simp only [count_cons, List.length_cons]
      rw [sumRange_add, sumRange_ite_eq, ih hw'.2]
      simp [hw'.1]
      omega

/-- Pigeonhole on `sumRange`: if `sumRange n g < sumRange n f`, some `i < n` has `g i < f i`. -/
theorem exists_gt_of_sumRange_gt {n : Nat} {f g : Nat -> Nat}
    (h : sumRange n g < sumRange n f) :
    exists i, i < n /\ g i < f i := by
  induction n with
  | zero => simp at h
  | succ n ih =>
      simp only [sumRange_succ] at h
      by_cases hlast : g n < f n
      . exact Exists.intro n (And.intro (Nat.lt_succ_self n) hlast)
      . have hsub : sumRange n g < sumRange n f := by omega
        cases ih hsub with
        | intro i hi =>
            exact Exists.intro i (And.intro (Nat.lt_succ_of_lt hi.1) hi.2)

/-- `PermOn` identity bijection. -/
theorem permOn_id (k : Nat) : PermOn k id id :=
  { fwd_lt := fun _ h => h
    inv_lt := fun _ h => h
    left_inv := fun _ _ => rfl
    right_inv := fun _ _ => rfl }

/-- `PermOn` symmetry. -/
theorem permOn_symm {k : Nat} {f g : Nat -> Nat} (h : PermOn k f g) : PermOn k g f :=
  { fwd_lt := h.inv_lt
    inv_lt := h.fwd_lt
    left_inv := h.right_inv
    right_inv := h.left_inv }

/-- `PermOn` composition. -/
theorem permOn_comp {k : Nat} {f1 g1 f2 g2 : Nat -> Nat}
    (h1 : PermOn k f1 g1) (h2 : PermOn k f2 g2) :
    PermOn k (fun x => f2 (f1 x)) (fun x => g1 (g2 x)) :=
  { fwd_lt := fun a ha => h2.fwd_lt (f1 a) (h1.fwd_lt a ha)
    inv_lt := fun a ha => h1.inv_lt (g2 a) (h2.inv_lt a ha)
    left_inv := fun a ha => by rw [h2.left_inv (f1 a) (h1.fwd_lt a ha), h1.left_inv a ha]
    right_inv := fun a ha => by rw [h1.right_inv (g2 a) (h2.inv_lt a ha), h2.right_inv a ha] }

/-- Alphabet reflection `i |-> k - 1 - i` is an involution bijection on `Sigma_k`. -/
theorem permOn_flip (k : Nat) : PermOn k (fun i => k - 1 - i) (fun i => k - 1 - i) :=
  { fwd_lt := fun a ha => by omega
    inv_lt := fun a ha => by omega
    left_inv := fun a ha => by omega
    right_inv := fun a ha => by omega }

/-- Bijection preserves `WordOver k`. -/
theorem wordOver_map_permOn {k : Nat} {f g : Nat -> Nat} {w : List Nat}
    (hp : PermOn k f g) (hw : WordOver k w) : WordOver k (w.map f) := by
  intro b hb
  cases List.mem_map.mp hb with
  | intro a ha =>
      rw [<- ha.2]
      exact hp.fwd_lt a (hw a ha.1)

/-- Bijection transports counts forward: `count (f a) (w.map f) = count a w`. -/
theorem count_map_permOn {k : Nat} {f g : Nat -> Nat} {w : List Nat} {a : Nat}
    (hp : PermOn k f g) (hw : WordOver k w) (ha : a < k) :
    count (f a) (w.map f) = count a w :=
  count_map_of_inj rfl (fun b hb hfb => by
    have h1 := hp.left_inv b (hw b hb)
    have h2 := hp.left_inv a ha
    rw [hfb] at h1
    rw [<- h1, h2])

/-- Bijection transports counts backward: `count a (w.map f) = count (g a) w`. -/
theorem count_map_permOn_inv {k : Nat} {f g : Nat -> Nat} {w : List Nat} {a : Nat}
    (hp : PermOn k f g) (hw : WordOver k w) (ha : a < k) :
    count a (w.map f) = count (g a) w := by
  have h := count_map_permOn hp hw (hp.inv_lt a ha)
  rw [hp.right_inv a ha] at h
  exact h

/-- Mapping by a bijection and then its inverse recovers the word. -/
theorem map_permOn_inv {k : Nat} {f g : Nat -> Nat} {w : List Nat}
    (hp : PermOn k f g) (hw : WordOver k w) : (w.map f).map g = w := by
  induction w with
  | nil => rfl
  | cons a w ih =>
      have hw' := wordOver_cons.mp hw
      simp only [List.map_cons, hp.left_inv a hw'.1, ih hw'.2]

/-- `SameParikh` is reflexive. -/
theorem sameParikh_refl (u : List Nat) : SameParikh u u := fun _ => rfl

/-- `SameParikh` is symmetric. -/
theorem sameParikh_symm {u v : List Nat} (h : SameParikh u v) : SameParikh v u :=
  fun x => (h x).symm

/-- `SameParikh` is transitive. -/
theorem sameParikh_trans {u v w : List Nat} (h1 : SameParikh u v) (h2 : SameParikh v w) :
    SameParikh u w :=
  fun x => (h1 x).trans (h2 x)

/-- Parikh equivalence is equivalent to list permutation (`List.Perm`). -/
theorem sameParikh_iff_perm (u v : List Nat) : SameParikh u v <-> List.Perm u v := by
  constructor
  . intro h
    induction u generalizing v with
    | nil =>
        cases v with
        | nil => exact List.Perm.nil
        | cons b v' =>
            have hb := h b
            simp only [count_nil, count_cons, ite_true] at hb
            omega
    | cons a u ih =>
        have hpos : 0 < count a v := by
          rw [<- h a]
          simp only [count_cons, ite_true]
          omega
        cases List.append_of_mem (mem_of_count_pos hpos) with
        | intro v1 hv1 =>
            cases hv1 with
            | intro v2 hv =>
                subst hv
                have hpar : SameParikh u (v1 ++ v2) := by
                  intro x
                  have hx := h x
                  simp only [count_cons, count_append] at hx |-
                  omega
                have hperm : List.Perm u (v1 ++ v2) := ih (v1 ++ v2) hpar
                exact (List.Perm.cons a hperm).trans List.perm_middle.symm
  . intro h
    induction h with
    | nil => exact sameParikh_refl []
    | cons a _ ih =>
        intro x
        simp only [count_cons, ih x]
    | swap a b l =>
        intro x
        simp only [count_cons]
        omega
    | trans _ _ ih1 ih2 =>
        exact sameParikh_trans ih1 ih2

/-- Parikh-equivalent words have the same length. -/
theorem sameParikh_length {u v : List Nat} (h : SameParikh u v) : u.length = v.length :=
  ((sameParikh_iff_perm u v).mp h).length_eq

/-- Parikh equivalence is preserved by reversal. -/
theorem sameParikh_reverse {u v : List Nat} (h : SameParikh u v) :
    SameParikh u.reverse v.reverse := by
  intro x
  rw [count_reverse, count_reverse, h x]

/-- Parikh equivalence is preserved by concatenation. -/
theorem sameParikh_append {u1 v1 u2 v2 : List Nat}
    (h1 : SameParikh u1 v1) (h2 : SameParikh u2 v2) :
    SameParikh (u1 ++ u2) (v1 ++ v2) := by
  intro x
  rw [count_append, count_append, h1 x, h2 x]

/-- Parikh equivalence is preserved by any letter mapping `List.map f`. -/
theorem sameParikh_map (f : Nat -> Nat) {u v : List Nat} (h : SameParikh u v) :
    SameParikh (u.map f) (v.map f) :=
  (sameParikh_iff_perm _ _).mpr (((sameParikh_iff_perm u v).mp h).map f)

/-- Parikh equivalence is preserved by any letter filter `List.filter p`. -/
theorem sameParikh_filter (p : Nat -> Bool) {u v : List Nat} (h : SameParikh u v) :
    SameParikh (u.filter p) (v.filter p) := by
  intro x
  rw [count_filter, count_filter, h x]

/-! ### Section 2: Abelian Squares, Maximality, and Deletion Invariance -/

/-- A word is an abelian square if it splits into two Parikh-equivalent halves. -/
def IsAbelianSquare (w : List Nat) : Prop :=
  exists u v, w = u ++ v /\ SameParikh u v

/-- A word is abelian square-free if every abelian square subword is empty. -/
def IsAbelianSquareFree (w : List Nat) : Prop :=
  forall p s q, w = p ++ s ++ q -> IsAbelianSquare s -> s = []

/-- A word `w` over `Sigma_k` is left-maximal if prepending any `a < k` creates an initial square. -/
def IsLeftMaximal (k : Nat) (w : List Nat) : Prop :=
  WordOver k w /\ forall a, a < k -> exists p q, w = p ++ q /\ IsAbelianSquare (a :: p)

/-- A word `w` over `Sigma_k` is right-maximal if appending any `a < k` creates a trailing square. -/
def IsRightMaximal (k : Nat) (w : List Nat) : Prop :=
  WordOver k w /\ forall a, a < k -> exists p q, w = p ++ q /\ IsAbelianSquare (q ++ [a])

/-- A word over `Sigma_k` is maximal if it is both left-maximal and right-maximal. -/
def IsMaximal (k : Nat) (w : List Nat) : Prop :=
  IsLeftMaximal k w /\ IsRightMaximal k w

/-- A word over `Sigma_k` is maximal abelian square-free. -/
def IsMaximalASF (k : Nat) (w : List Nat) : Prop :=
  IsMaximal k w /\ IsAbelianSquareFree w

/-- Existence of a maximal abelian square-free word over `Sigma_k` of length `n`. -/
def HasMaximalASFOfLen (k n : Nat) : Prop :=
  exists w, IsMaximalASF k w /\ w.length = n

/-- Exact minimal length characterization `l(k) = n` for maximal abelian square-free words. -/
def IsMinMaximalASFLen (k n : Nat) : Prop :=
  HasMaximalASFOfLen k n /\ forall w, IsMaximalASF k w -> n <= w.length

/-- The empty word is an abelian square. -/
theorem isAbelianSquare_nil : IsAbelianSquare [] :=
  Exists.intro [] (Exists.intro [] (And.intro rfl (sameParikh_refl [])))

/-- Canonical half-split characterization of `IsAbelianSquare`. -/
theorem isAbelianSquare_iff_take_drop (w : List Nat) :
    IsAbelianSquare w <->
      w.length % 2 = 0 /\ SameParikh (w.take (w.length / 2)) (w.drop (w.length / 2)) := by
  constructor
  . intro h
    cases h with
    | intro u hu =>
        cases hu with
        | intro v hv =>
            have hpar := hv.2
            have heq := hv.1
            subst heq
            have hlen : u.length = v.length := sameParikh_length hpar
            have hdiv : (u ++ v).length / 2 = u.length := by
              simp only [List.length_append, hlen]
              omega
            have hmod : (u ++ v).length % 2 = 0 := by
              simp only [List.length_append, hlen]
              omega
            refine And.intro hmod ?_
            rw [hdiv, List.take_left, List.drop_left]
            exact hpar
  . intro h
    exact Exists.intro (w.take (w.length / 2))
      (Exists.intro (w.drop (w.length / 2)) (And.intro (List.take_append_drop _ _).symm h.2))

/-- Every abelian square has even length. -/
theorem isAbelianSquare_length_even {w : List Nat} (h : IsAbelianSquare w) :
    w.length % 2 = 0 :=
  ((isAbelianSquare_iff_take_drop w).mp h).1

/-- Every letter occurs twice as often in an abelian square as in its first half. -/
theorem isAbelianSquare_count_eq_two_mul {w : List Nat} (h : IsAbelianSquare w) (x : Nat) :
    count x w = 2 * count x (w.take (w.length / 2)) := by
  have hpar := ((isAbelianSquare_iff_take_drop w).mp h).2 x
  have hsum := count_take_add_drop x (w.length / 2) w
  omega

/-- Every letter occurs an even number of times in an abelian square. -/
theorem isAbelianSquare_count_mod2 {w : List Nat} (h : IsAbelianSquare w) (x : Nat) :
    count x w % 2 = 0 := by
  rw [isAbelianSquare_count_eq_two_mul h x]
  omega

/-- Any word containing a letter an odd number of times is not an abelian square. -/
theorem not_isAbelianSquare_of_odd_count {w : List Nat} {x : Nat} (h : count x w % 2 = 1) :
    Not (IsAbelianSquare w) := by
  intro hsq
  have hev := isAbelianSquare_count_mod2 hsq x
  omega

/-- Reversal preserves abelian squares. -/
theorem isAbelianSquare_reverse {w : List Nat} (h : IsAbelianSquare w) :
    IsAbelianSquare w.reverse := by
  cases h with
  | intro u hu =>
      cases hu with
      | intro v hv =>
          rw [hv.1]
          exact Exists.intro v.reverse (Exists.intro u.reverse
            (And.intro (List.reverse_append ..) (sameParikh_reverse (sameParikh_symm hv.2))))

/-- Any letter map preserves abelian squares. -/
theorem isAbelianSquare_map (f : Nat -> Nat) {w : List Nat} (h : IsAbelianSquare w) :
    IsAbelianSquare (w.map f) := by
  cases h with
  | intro u hu =>
      cases hu with
      | intro v hv =>
          rw [hv.1]
          exact Exists.intro (u.map f) (Exists.intro (v.map f)
            (And.intro (List.map_append ..) (sameParikh_map f hv.2)))

/-- Any letter filter preserves abelian squares. -/
theorem isAbelianSquare_filter (p : Nat -> Bool) {w : List Nat} (h : IsAbelianSquare w) :
    IsAbelianSquare (w.filter p) := by
  cases h with
  | intro u hu =>
      cases hu with
      | intro v hv =>
          rw [hv.1]
          exact Exists.intro (u.filter p) (Exists.intro (v.filter p)
            (And.intro (List.filter_append ..) (sameParikh_filter p hv.2)))

/-- Reversal preserves abelian square-freeness. -/
theorem isAbelianSquareFree_reverse {w : List Nat} (h : IsAbelianSquareFree w) :
    IsAbelianSquareFree w.reverse := by
  intro p s q heq hsq
  have hrev : w = q.reverse ++ s.reverse ++ p.reverse := by
    have hr := congrArg List.reverse heq
    simp only [List.reverse_reverse, List.reverse_append] at hr
    rw [<- List.append_assoc] at hr
    exact hr
  have hs0 := h q.reverse s.reverse p.reverse hrev (isAbelianSquare_reverse hsq)
  have hr2 := congrArg List.reverse hs0
  simpa using hr2

/-- Any subword of an abelian square-free word is abelian square-free. -/
theorem isAbelianSquareFree_subword {w a b c : List Nat}
    (hw : IsAbelianSquareFree w) (heq : w = a ++ b ++ c) : IsAbelianSquareFree b := by
  intro p s q hb hsq
  have hfull : w = (a ++ p) ++ s ++ (q ++ c) := by
    rw [heq, hb]
    simp [List.append_assoc]
  exact hw (a ++ p) s (q ++ c) hfull hsq

/-- Any word in which every letter occurs at most once is abelian square-free. -/
theorem isAbelianSquareFree_of_count_le_one {w : List Nat}
    (hc : forall x, count x w <= 1) : IsAbelianSquareFree w := by
  intro p s q heq hsq
  cases s with
  | nil => rfl
  | cons a s' =>
      have hpos : 0 < count a (a :: s') := by simp only [count_cons, ite_true]; omega
      have hev := isAbelianSquare_count_mod2 hsq a
      have hge2 : 2 <= count a (a :: s') := by omega
      have hle : count a (a :: s') <= count a w := by
        rw [heq, count_append, count_append]
        omega
      have h1 := hc a
      omega

/-- Bijective letter renaming preserves abelian square-freeness. -/
theorem isAbelianSquareFree_map_permOn {k : Nat} {f g : Nat -> Nat} {w : List Nat}
    (hp : PermOn k f g) (hw : WordOver k w) (hasf : IsAbelianSquareFree w) :
    IsAbelianSquareFree (w.map f) := by
  intro p s q heq hsq
  have hback := congrArg (List.map g) heq
  rw [map_permOn_inv hp hw, List.map_append, List.map_append] at hback
  have hsg := hasf (p.map g) (s.map g) (q.map g) hback (isAbelianSquare_map g hsq)
  cases s with
  | nil => rfl
  | cons _ _ => simp at hsg

/-- For an abelian square-free word, left-maximality is equivalent to every left extension
    failing to be abelian square-free. -/
theorem isLeftMaximal_iff_not_free_cons {k : Nat} {w : List Nat}
    (hw : WordOver k w) (hasf : IsAbelianSquareFree w) :
    IsLeftMaximal k w <-> forall a, a < k -> Not (IsAbelianSquareFree (a :: w)) := by
  constructor
  . intro hlm a ha hfree
    cases hlm.2 a ha with
    | intro p hp =>
        cases hp with
        | intro q hq =>
            have hsplit : a :: w = [] ++ (a :: p) ++ q := by simp [hq.1]
            have hnil := hfree [] (a :: p) q hsplit hq.2
            cases hnil
  . intro hnf
    refine And.intro hw (fun a ha => ?_)
    have hne : Not (forall p s q, a :: w = p ++ s ++ q -> IsAbelianSquare s -> s = []) := hnf a ha
    have hex : exists p s q, a :: w = p ++ s ++ q /\ IsAbelianSquare s /\ Not (s = []) :=
      Classical.byContradiction (fun hno =>
        hne (fun p s q heq hsq =>
          Classical.byContradiction (fun hsne =>
            hno (Exists.intro p (Exists.intro s (Exists.intro q (And.intro heq (And.intro hsq hsne))))))))
    cases hex with
    | intro p hp =>
      cases hp with
      | intro s hs =>
        cases hs with
        | intro q hq =>
            cases p with
            | nil =>
                cases s with
                | nil => exact absurd rfl hq.2.2
                | cons b s' =>
                    have heq := hq.1
                    simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
                    rw [<- heq.1] at hq
                    exact Exists.intro s' (Exists.intro q (And.intro heq.2 hq.2.1))
            | cons c p' =>
                have heq := hq.1
                simp only [List.cons_append, List.cons.injEq] at heq
                exact absurd (hasf p' s q heq.2 hq.2.1) hq.2.2

/-- Right-maximality of `w` is equivalent to left-maximality of `w.reverse`. -/
theorem isRightMaximal_iff_reverse (k : Nat) (w : List Nat) :
    IsRightMaximal k w <-> IsLeftMaximal k w.reverse := by
  constructor
  . intro h
    refine And.intro (wordOver_reverse h.1) (fun a ha => ?_)
    cases h.2 a ha with
    | intro p hp =>
        cases hp with
        | intro q hq =>
            refine Exists.intro q.reverse (Exists.intro p.reverse (And.intro ?_ ?_))
            . rw [hq.1, List.reverse_append]
            . have hr := isAbelianSquare_reverse hq.2
              simpa [List.reverse_append] using hr
  . intro h
    have hw0 : WordOver k w := by
      simpa [List.reverse_reverse] using wordOver_reverse h.1
    refine And.intro hw0 (fun a ha => ?_)
    cases h.2 a ha with
    | intro p hp =>
        cases hp with
        | intro q hq =>
            refine Exists.intro q.reverse (Exists.intro p.reverse (And.intro ?_ ?_))
            . have hr := congrArg List.reverse hq.1
              simpa [List.reverse_reverse, List.reverse_append] using hr
            . have hr := isAbelianSquare_reverse hq.2
              simpa [List.reverse_cons] using hr

/-- Reversal preserves maximality. -/
theorem isMaximal_reverse {k : Nat} {w : List Nat} (h : IsMaximal k w) :
    IsMaximal k w.reverse :=
  And.intro ((isRightMaximal_iff_reverse k w).mp h.2)
    ((isRightMaximal_iff_reverse k w.reverse).mpr (by simpa [List.reverse_reverse] using h.1))

/-- Reversal preserves maximal abelian square-freeness. -/
theorem isMaximalASF_reverse {k : Nat} {w : List Nat} (h : IsMaximalASF k w) :
    IsMaximalASF k w.reverse :=
  And.intro (isMaximal_reverse h.1) (isAbelianSquareFree_reverse h.2)

/-- Bijective letter renaming preserves left-maximality. -/
theorem isLeftMaximal_map_permOn {k : Nat} {f g : Nat -> Nat} {w : List Nat}
    (hp : PermOn k f g) (h : IsLeftMaximal k w) : IsLeftMaximal k (w.map f) := by
  refine And.intro (wordOver_map_permOn hp h.1) (fun b hb => ?_)
  cases h.2 (g b) (hp.inv_lt b hb) with
  | intro p hp' =>
      cases hp' with
      | intro q hq =>
          refine Exists.intro (p.map f) (Exists.intro (q.map f) (And.intro ?_ ?_))
          . rw [hq.1, List.map_append]
          . have hm := isAbelianSquare_map f hq.2
            simpa [List.map_cons, hp.right_inv b hb] using hm

/-- Bijective letter renaming preserves right-maximality. -/
theorem isRightMaximal_map_permOn {k : Nat} {f g : Nat -> Nat} {w : List Nat}
    (hp : PermOn k f g) (h : IsRightMaximal k w) : IsRightMaximal k (w.map f) := by
  rw [isRightMaximal_iff_reverse, <- List.map_reverse]
  exact isLeftMaximal_map_permOn hp ((isRightMaximal_iff_reverse k w).mp h)

/-- Bijective letter renaming preserves maximality. -/
theorem isMaximal_map_permOn {k : Nat} {f g : Nat -> Nat} {w : List Nat}
    (hp : PermOn k f g) (h : IsMaximal k w) : IsMaximal k (w.map f) :=
  And.intro (isLeftMaximal_map_permOn hp h.1) (isRightMaximal_map_permOn hp h.2)

/-- Relabeling function that collapses `Sigma_{k+1} \ {a}` onto `Sigma_k`. -/
def relabelDelete (a x : Nat) : Nat :=
  if x < a then x else x - 1

/-- Delete every occurrence of letter `a` and shift larger letters down by `1`. -/
def deleteLetter (a : Nat) (w : List Nat) : List Nat :=
  (w.filter (fun x => x != a)).map (relabelDelete a)

/-- `deleteLetter` commutes with concatenation. -/
theorem deleteLetter_append (a : Nat) (u v : List Nat) :
    deleteLetter a (u ++ v) = deleteLetter a u ++ deleteLetter a v := by
  simp [deleteLetter, List.filter_append, List.map_append]

/-- `deleteLetter` commutes with reversal. -/
theorem deleteLetter_reverse (a : Nat) (w : List Nat) :
    deleteLetter a w.reverse = (deleteLetter a w).reverse := by
  simp [deleteLetter, List.filter_reverse, List.map_reverse]

/-- `deleteLetter` maps `WordOver (k + 1)` to `WordOver k` when `a < k + 1`. -/
theorem deleteLetter_wordOver {k a : Nat} {w : List Nat} (ha : a < k + 1)
    (hw : WordOver (k + 1) w) : WordOver k (deleteLetter a w) := by
  intro b hb
  cases List.mem_map.mp hb with
  | intro x hx =>
      have hxf := List.mem_filter.mp hx.1
      have hlt := hw x hxf.1
      have hne : Not (x = a) := by simpa using hxf.2
      rw [<- hx.2]
      simp only [relabelDelete]
      by_cases hxa : x < a
      . simp [hxa]; omega
      . simp [hxa]; omega

/-- Exact letter count after `deleteLetter a`. -/
theorem deleteLetter_count {a b : Nat} (w : List Nat) :
    count b (deleteLetter a w) = if b < a then count b w else count (b + 1) w := by
  induction w with
  | nil => simp [deleteLetter]
  | cons x w ih =>
      simp only [deleteLetter, List.filter_cons]
      by_cases hxa : x = a
      . subst hxa
        simp only [bne_self_eq_false]
        change count b (deleteLetter x w) = _
        rw [ih]
        by_cases hbx : b < x
        . have hne : Not (x = b) := by omega
          simp [hbx, hne]
        . have hne : Not (x = b + 1) := by omega
          simp [hbx, hne]
      . have hbne : (x != a) = true := bne_iff_ne.mpr hxa
        simp only [hbne, ite_true, List.map_cons, count_cons]
        change (if relabelDelete a x = b then 1 else 0) + count b (deleteLetter a w) = _
        rw [ih]
        simp only [relabelDelete]
        by_cases hlt : x < a <;> by_cases hblt : b < a
        . simp [hlt, hblt]
        . have h1 : Not (x = b) := by omega
          have h2 : Not (x = b + 1) := by omega
          simp [hlt, hblt, h1, h2]
        . have h1 : Not (x - 1 = b) := by omega
          have h2 : Not (x = b) := by omega
          simp [hlt, hblt, h1, h2]
        . by_cases hxb : x = b + 1
          . have hblt1 : Not (b + 1 < a) := by omega
            simp only [hblt, hblt1, hxb, Nat.add_sub_cancel, ite_false, ite_true]
          . have hxb' : Not (x - 1 = b) := by omega
            simp only [hlt, hblt, hxb, hxb', ite_false]

/-- Deleting letter `a` reduces word length by exactly `count a w`. -/
theorem deleteLetter_length_add (a : Nat) (w : List Nat) :
    (deleteLetter a w).length + count a w = w.length := by
  induction w with
  | nil => simp [deleteLetter]
  | cons x w ih =>
      simp only [deleteLetter, List.filter_cons, count_cons, List.length_cons]
      by_cases hxa : x = a
      . subst hxa
        simp only [bne_self_eq_false, ite_true]
        change (deleteLetter x w).length + (1 + count x w) = w.length + 1
        omega
      . have hbne : (x != a) = true := bne_iff_ne.mpr hxa
        simp only [hbne, ite_true, List.map_cons, List.length_cons, hxa, ite_false]
        change (deleteLetter a w).length + 1 + (0 + count a w) = w.length + 1
        omega

/-- Deleting a letter preserves abelian squares. -/
theorem deleteLetter_isAbelianSquare (a : Nat) {w : List Nat} (h : IsAbelianSquare w) :
    IsAbelianSquare (deleteLetter a w) :=
  isAbelianSquare_map (relabelDelete a) (isAbelianSquare_filter (fun x => x != a) h)

/-- Deleting any letter `a < k + 1` preserves left-maximality (Bullock Section 3, p. 4). -/
theorem deleteLetter_isLeftMaximal {k a : Nat} {w : List Nat} (ha : a < k + 1)
    (h : IsLeftMaximal (k + 1) w) : IsLeftMaximal k (deleteLetter a w) := by
  refine And.intro (deleteLetter_wordOver ha h.1) (fun b hb => ?_)
  let b' := if b < a then b else b + 1
  have hb'lt : b' < k + 1 := by
    simp only [b']
    by_cases hba : b < a <;> simp [hba] <;> omega
  have hb'ne : Not (b' = a) := by
    simp only [b']
    by_cases hba : b < a <;> simp [hba] <;> omega
  have hrel : relabelDelete a b' = b := by
    simp only [b', relabelDelete]
    by_cases hba : b < a
    . simp [hba]
    . have hnot : Not (b + 1 < a) := by omega
      simp [hba, hnot]
  cases h.2 b' hb'lt with
  | intro p hp =>
      cases hp with
      | intro q hq =>
          refine Exists.intro (deleteLetter a p) (Exists.intro (deleteLetter a q) (And.intro ?_ ?_))
          . rw [hq.1, deleteLetter_append]
          . have hdsq := deleteLetter_isAbelianSquare a hq.2
            have hbne : (b' != a) = true := bne_iff_ne.mpr hb'ne
            simpa [deleteLetter, List.filter_cons, hbne, hrel] using hdsq

/-- Deleting any letter `a < k + 1` preserves right-maximality. -/
theorem deleteLetter_isRightMaximal {k a : Nat} {w : List Nat} (ha : a < k + 1)
    (h : IsRightMaximal (k + 1) w) : IsRightMaximal k (deleteLetter a w) := by
  rw [isRightMaximal_iff_reverse, <- deleteLetter_reverse]
  exact deleteLetter_isLeftMaximal ha ((isRightMaximal_iff_reverse (k + 1) w).mp h)

/-- Deleting any letter `a < k + 1` preserves maximality. -/
theorem deleteLetter_isMaximal {k a : Nat} {w : List Nat} (ha : a < k + 1)
    (h : IsMaximal (k + 1) w) : IsMaximal k (deleteLetter a w) :=
  And.intro (deleteLetter_isLeftMaximal ha h.1) (deleteLetter_isRightMaximal ha h.2)

/-- Iterated deletion reduces any maximal word over `Sigma_k` to a maximal word over `Sigma_{k - d}`
    preserving any uniform upper bound on letter counts. -/
theorem delete_to_smaller_alphabet {k d bound : Nat} {w : List Nat}
    (hdk : d <= k) (hm : IsMaximal k w) (hb : forall a, a < k -> count a w <= bound) :
    exists u, IsMaximal (k - d) u /\ forall a, a < k - d -> count a u <= bound := by
  induction d generalizing k w with
  | zero =>
      exact Exists.intro w (And.intro hm hb)
  | succ d ih =>
      cases k with
      | zero => omega
      | succ k' =>
          have hm' : IsMaximal k' (deleteLetter k' w) :=
            deleteLetter_isMaximal (Nat.lt_succ_self k') hm
          have hb' : forall a, a < k' -> count a (deleteLetter k' w) <= bound := by
            intro a ha
            rw [deleteLetter_count]
            simp only [ha, ite_true]
            exact hb a (Nat.lt_succ_of_lt ha)
          have hsub : k' - d = k' + 1 - (d + 1) := by omega
          rw [<- hsub]
          exact ih (by omega) hm' hb'

/-! ### Section 3: Sound Executable Decision Procedures -/

/-- Decidable check for `WordOver k w`. -/
def wordOverBool (k : Nat) (w : List Nat) : Bool :=
  w.all (fun a => decide (a < k))

/-- Soundness of `wordOverBool`. -/
theorem wordOverBool_sound {k : Nat} {w : List Nat} (h : wordOverBool k w = true) :
    WordOver k w := by
  intro a ha
  have hall := List.all_eq_true.mp h a ha
  exact of_decide_eq_true hall

/-- Decidable Parikh check for words over `Sigma_k`. -/
def sameParikhOverBool (k : Nat) (u v : List Nat) : Bool :=
  (u.length == v.length) && (List.range k).all (fun a => count a u == count a v)

/-- Soundness and completeness of `sameParikhOverBool` on `WordOver k` words. -/
theorem sameParikhOverBool_iff {k : Nat} {u v : List Nat}
    (hu : WordOver k u) (hv : WordOver k v) :
    sameParikhOverBool k u v = true <-> SameParikh u v := by
  constructor
  . intro h x
    have h2 := (Bool.and_eq_true ..).mp h
    by_cases hx : x < k
    . have hall := List.all_eq_true.mp h2.2 x (List.mem_range.mpr hx)
      exact eq_of_beq hall
    . have hge : k <= x := by omega
      rw [count_eq_zero_of_ge hu hge, count_eq_zero_of_ge hv hge]
  . intro hpar
    have hlen : (u.length == v.length) = true := beq_iff_eq.mpr (sameParikh_length hpar)
    have hall : (List.range k).all (fun a => count a u == count a v) = true :=
      List.all_eq_true.mpr (fun a _ => beq_iff_eq.mpr (hpar a))
    simp [sameParikhOverBool, hlen, hall]

/-- Decidable check that `w` is an abelian square over `Sigma_k`. -/
def isAbelianSquareOverBool (k : Nat) (w : List Nat) : Bool :=
  (w.length % 2 == 0) && sameParikhOverBool k (w.take (w.length / 2)) (w.drop (w.length / 2))

/-- Soundness and completeness of `isAbelianSquareOverBool` on `WordOver k` words. -/
theorem isAbelianSquareOverBool_iff {k : Nat} {w : List Nat} (hw : WordOver k w) :
    isAbelianSquareOverBool k w = true <-> IsAbelianSquare w := by
  rw [isAbelianSquare_iff_take_drop]
  simp only [isAbelianSquareOverBool, Bool.and_eq_true, beq_iff_eq]
  rw [sameParikhOverBool_iff (wordOver_take hw) (wordOver_drop hw)]

/-- Decidable check that `w` is abelian square-free over `Sigma_k`. -/
def isAbelianSquareFreeOverBool (k : Nat) (w : List Nat) : Bool :=
  (List.range w.length).all fun i =>
    (List.range ((w.length - i) / 2)).all fun d =>
      let h := d + 1
      !(sameParikhOverBool k ((w.drop i).take h) ((w.drop (i + h)).take h))

/-- Soundness of `isAbelianSquareFreeOverBool`. -/
theorem isAbelianSquareFreeOverBool_sound {k : Nat} {w : List Nat}
    (hw : WordOver k w) (hb : isAbelianSquareFreeOverBool k w = true) :
    IsAbelianSquareFree w := by
  intro p s q heq hsq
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
            | nil => rfl
            | cons _ _ => simp at hulen
        | cons a u' =>
            let h := (a :: u').length
            have hi : p.length < w.length := by
              rw [heq]
              simp only [List.length_append, List.length_cons]
              omega
            have hd : h - 1 < (w.length - p.length) / 2 := by
              rw [heq]
              simp only [h, List.length_append, List.length_cons] at hulen |-
              omega
            have hchk1 := List.all_eq_true.mp hb p.length (List.mem_range.mpr hi)
            have hchk2 := List.all_eq_true.mp hchk1 (h - 1) (List.mem_range.mpr hd)
            have hh : h - 1 + 1 = (a :: u').length := by
              simp only [h, List.length_cons]
              omega
            have hsub1 : (w.drop p.length).take (h - 1 + 1) = a :: u' := by
              rw [hh, heq, List.append_assoc, List.drop_left, List.append_assoc, List.take_left]
            have hsub2 : (w.drop (p.length + (h - 1 + 1))).take (h - 1 + 1) = v := by
              rw [hh, heq]
              have heq2 : p ++ (a :: u' ++ v) ++ q = (p ++ (a :: u')) ++ (v ++ q) := by
                simp [List.append_assoc]
              rw [heq2]
              have hplen : p.length + (a :: u').length = (p ++ (a :: u')).length := by simp
              rw [hplen, List.drop_left, hulen, List.take_left]
            have huw : WordOver k (a :: u') := by
              rw [heq] at hw
              exact (wordOver_append.mp (wordOver_append.mp (wordOver_append.mp hw).1).2).1
            have hvw : WordOver k v := by
              rw [heq] at hw
              exact (wordOver_append.mp (wordOver_append.mp (wordOver_append.mp hw).1).2).2
            have htrue : sameParikhOverBool k (a :: u') v = true :=
              (sameParikhOverBool_iff huw hvw).mpr hpar
            simp only [hsub1, hsub2, htrue, Bool.not_true] at hchk2
            cases hchk2

/-- Decidable check for `IsLeftMaximal k w`. -/
def isLeftMaximalOverBool (k : Nat) (w : List Nat) : Bool :=
  wordOverBool k w &&
    (List.range k).all fun a =>
      (List.range w.length).any fun j =>
        isAbelianSquareOverBool k (a :: w.take (j + 1))

/-- Soundness of `isLeftMaximalOverBool`. -/
theorem isLeftMaximalOverBool_sound {k : Nat} {w : List Nat}
    (hb : isLeftMaximalOverBool k w = true) : IsLeftMaximal k w := by
  have h2 := (Bool.and_eq_true ..).mp hb
  have hw : WordOver k w := wordOverBool_sound h2.1
  refine And.intro hw (fun a ha => ?_)
  have hany := List.all_eq_true.mp h2.2 a (List.mem_range.mpr ha)
  cases List.any_eq_true.mp hany with
  | intro j hj =>
      have hwa : WordOver k (a :: w.take (j + 1)) :=
        wordOver_cons.mpr (And.intro ha (wordOver_take hw))
      exact Exists.intro (w.take (j + 1)) (Exists.intro (w.drop (j + 1))
        (And.intro (List.take_append_drop _ _).symm ((isAbelianSquareOverBool_iff hwa).mp hj.2)))

/-- Decidable check for `IsMaximal k w`. -/
def isMaximalOverBool (k : Nat) (w : List Nat) : Bool :=
  isLeftMaximalOverBool k w && isLeftMaximalOverBool k w.reverse

/-- Soundness of `isMaximalOverBool`. -/
theorem isMaximalOverBool_sound {k : Nat} {w : List Nat}
    (hb : isMaximalOverBool k w = true) : IsMaximal k w := by
  have h2 := (Bool.and_eq_true ..).mp hb
  exact And.intro (isLeftMaximalOverBool_sound h2.1)
    ((isRightMaximal_iff_reverse k w).mpr (isLeftMaximalOverBool_sound h2.2))

/-- Decidable check for `IsMaximalASF k w`. -/
def isMaximalASFOverBool (k : Nat) (w : List Nat) : Bool :=
  isMaximalOverBool k w && isAbelianSquareFreeOverBool k w

/-- Soundness of `isMaximalASFOverBool`. -/
theorem isMaximalASFOverBool_sound {k : Nat} {w : List Nat}
    (hb : isMaximalASFOverBool k w = true) : IsMaximalASF k w := by
  have h2 := (Bool.and_eq_true ..).mp hb
  have hmax := isMaximalOverBool_sound h2.1
  exact And.intro hmax (isAbelianSquareFreeOverBool_sound hmax.1.1 h2.2)

/-! ### Section 4: Zimin Words, Korn Words, and Small-Alphabet Witnesses -/

/-- Recursive Zimin word `z_k` over `Sigma_k`: `z_0 = []`, `z_{k+1} = z_k ++ [k] ++ z_k`. -/
def ziminWord : Nat -> List Nat
  | 0 => []
  | k + 1 => ziminWord k ++ [k] ++ ziminWord k

/-- Exact length of Zimin word `z_k` is `2 ^ k - 1`. -/
theorem ziminWord_length (k : Nat) : (ziminWord k).length = 2 ^ k - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hpow : 1 <= 2 ^ k := Nat.one_le_two_pow
      simp only [ziminWord, List.length_append, List.length_singleton, ih, Nat.pow_succ]
      omega

/-- `ziminWord k` uses only letters `< k`. -/
theorem ziminWord_wordOver (k : Nat) : WordOver k (ziminWord k) := by
  induction k with
  | zero => exact wordOver_nil 0
  | succ k ih =>
      have ih' : WordOver (k + 1) (ziminWord k) := wordOver_mono (Nat.le_succ k) ih
      have hmid : WordOver (k + 1) [k] :=
        wordOver_cons.mpr (And.intro (Nat.lt_succ_self k) (wordOver_nil _))
      exact wordOver_append.mpr (And.intro (wordOver_append.mpr (And.intro ih' hmid)) ih')

/-- `ziminWord k` is a palindrome. -/
theorem ziminWord_reverse (k : Nat) : (ziminWord k).reverse = ziminWord k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp [ziminWord, List.reverse_append, ih, List.append_assoc]

/-- Every Zimin word `z_k` is abelian square-free. -/
theorem ziminWord_asf (k : Nat) : IsAbelianSquareFree (ziminWord k) := by
  induction k with
  | zero =>
      intro p s q heq _
      cases p with
      | nil =>
          cases s with
          | nil => rfl
          | cons _ _ => simp [ziminWord] at heq
      | cons _ _ => simp [ziminWord] at heq
  | succ k ih =>
      intro p s q heq hsq
      have hcnt : count k (ziminWord (k + 1)) = 1 := by
        have h0 : count k (ziminWord k) = 0 :=
          count_eq_zero_of_ge (ziminWord_wordOver k) (Nat.le_refl k)
        simp [ziminWord, count_append, h0]
      have hle : count k s <= 1 := by
        rw [heq, count_append, count_append] at hcnt
        omega
      have hev := isAbelianSquare_count_mod2 hsq k
      have hcs : count k s = 0 := by omega
      have hnotmem : Not (List.Mem k s) := fun hm => by
        have hp := (count_pos_iff_mem k s).mpr hm
        omega
      by_cases hleft : p.length + s.length <= (ziminWord k).length
      . have hpref : ziminWord k = p ++ s ++ ((ziminWord k).drop (p.length + s.length)) := by
          have htake := congrArg (List.take (ziminWord k).length) heq
          have h1 : (ziminWord (k + 1)).take (ziminWord k).length = ziminWord k := by
            simp [ziminWord, List.append_assoc]
          rw [h1] at htake
          have h2 : (p ++ s ++ q).take (p.length + s.length) = p ++ s := by
            have hl : (p ++ s).length = p.length + s.length := List.length_append
            rw [<- hl, List.take_left]
          have h3 : (ziminWord k).take (p.length + s.length) = p ++ s := by
            rw [htake, List.take_take, Nat.min_eq_left hleft, h2]
          conv => lhs; rw [<- List.take_append_drop (p.length + s.length) (ziminWord k)]
          rw [h3, List.append_assoc]
        exact ih p s ((ziminWord k).drop (p.length + s.length)) hpref hsq
      . by_cases hright : (ziminWord k).length + 1 <= p.length
        . have hsuff : ziminWord k = (p.drop ((ziminWord k).length + 1)) ++ s ++ q := by
            have hdrop := congrArg (List.drop ((ziminWord k).length + 1)) heq
            have h1 : (ziminWord (k + 1)).drop ((ziminWord k).length + 1) = ziminWord k := by
              have hl : (ziminWord k ++ [k]).length = (ziminWord k).length + 1 := by simp
              rw [<- hl]
              simp [ziminWord]
            rw [h1, List.append_assoc, List.drop_append_of_le_length hright, <- List.append_assoc]
              at hdrop
            exact hdrop
          exact ih (p.drop ((ziminWord k).length + 1)) s q hsuff hsq
        . exfalso
          have hlt1 : p.length <= (ziminWord k).length := by omega
          have hlt2 : (ziminWord k).length - p.length < s.length := by omega
          have hget : (ziminWord (k + 1))[(ziminWord k).length]? = some k := by
            simp [ziminWord]
          rw [heq, List.append_assoc] at hget
          rw [List.getElem?_append_right hlt1, List.getElem?_append_left hlt2] at hget
          exact hnotmem (List.mem_of_getElem? hget)

/-- Every Zimin word `z_k` is left-maximal over `Sigma_k`. -/
theorem ziminWord_leftMaximal (k : Nat) : IsLeftMaximal k (ziminWord k) := by
  induction k with
  | zero =>
      exact And.intro (wordOver_nil 0) (fun _ ha => absurd ha (Nat.not_lt_zero _))
  | succ k ih =>
      refine And.intro (ziminWord_wordOver (k + 1)) (fun a ha => ?_)
      by_cases hak : a < k
      . cases ih.2 a hak with
        | intro p hp =>
            cases hp with
            | intro q hq =>
                refine Exists.intro p (Exists.intro (q ++ [k] ++ ziminWord k) (And.intro ?_ hq.2))
                simp [ziminWord, hq.1, List.append_assoc]
      . have heq_a : a = k := by omega
        rw [heq_a]
        refine Exists.intro (ziminWord (k + 1)) (Exists.intro [] (And.intro (List.append_nil _).symm ?_))
        refine Exists.intro (k :: ziminWord k) (Exists.intro (k :: ziminWord k)
          (And.intro ?_ (sameParikh_refl _)))
        simp [ziminWord, List.append_assoc]

/-- Every Zimin word `z_k` is maximal abelian square-free over `Sigma_k`. -/
theorem ziminWord_maximalASF (k : Nat) : IsMaximalASF k (ziminWord k) := by
  have hlm := ziminWord_leftMaximal k
  have hrm : IsRightMaximal k (ziminWord k) :=
    (isRightMaximal_iff_reverse k (ziminWord k)).mpr (by rw [ziminWord_reverse]; exact hlm)
  exact And.intro (And.intro hlm hrm) (ziminWord_asf k)

/-- Zimin's exponential upper bound `l(k) <= 2 ^ k - 1` for all `k` (Section 1, p. 2). -/
theorem zimin_upper_bound (k : Nat) : HasMaximalASFOfLen k (2 ^ k - 1) :=
  Exists.intro (ziminWord k) (And.intro (ziminWord_maximalASF k) (ziminWord_length k))

/-- First four Zimin words match Section 1 (p. 2). -/
theorem ziminWord_examples :
    ziminWord 1 = [0] /\
    ziminWord 2 = [0, 1, 0] /\
    ziminWord 3 = [0, 1, 0, 2, 0, 1, 0] /\
    ziminWord 4 = [0, 1, 0, 2, 0, 1, 0, 3, 0, 1, 0, 2, 0, 1, 0] :=
  And.intro rfl (And.intro rfl (And.intro rfl rfl))

/-- Korn's maximal abelian square-free word `y_4` of length `14 = 6 * 4 - 10` (Section 1, p. 2). -/
def kornY4 : List Nat := [0, 2, 1, 2, 0, 2, 1, 3, 2, 0, 2, 3, 2, 0]

/-- Korn's maximal abelian square-free word `y_5` of length `20 = 6 * 5 - 10` (Section 1, p. 2). -/
def kornY5 : List Nat := [0, 2, 3, 1, 2, 3, 0, 2, 1, 3, 2, 4, 3, 0, 2, 3, 4, 2, 3, 0]

/-- Korn's maximal abelian square-free word `y_6` of length `26 = 6 * 6 - 10` (Section 1, p. 2). -/
def kornY6 : List Nat :=
  [0, 2, 3, 4, 1, 2, 3, 4, 0, 2, 1, 3, 2, 4, 3, 5, 4, 0, 2, 3, 4, 5, 2, 3, 4, 0]

/-- Korn's maximal abelian square-free word `y_7` of length `32 = 6 * 7 - 10` (Section 1, p. 2). -/
def kornY7 : List Nat :=
  [0, 2, 3, 4, 5, 1, 2, 3, 4, 5, 0, 2, 1, 3, 2, 4, 3, 5, 4, 6, 5, 0, 2, 3, 4, 5, 6, 2, 3, 4, 5, 0]

/-- Optimal maximal abelian square-free word over `Sigma_3` of length `6`. -/
def optWord3 : List Nat := [0, 1, 0, 2, 1, 2]

/-- Kernel-checked certification of Korn's `y_4..y_7` (lengths `6 * k - 10`). -/
theorem korn_y4_to_y7_maximalASF :
    (IsMaximalASF 4 kornY4 /\ kornY4.length = 14) /\
    (IsMaximalASF 5 kornY5 /\ kornY5.length = 20) /\
    (IsMaximalASF 6 kornY6 /\ kornY6.length = 26) /\
    (IsMaximalASF 7 kornY7 /\ kornY7.length = 32) := by
  refine And.intro (And.intro (isMaximalASFOverBool_sound (by decide)) rfl) ?_
  refine And.intro (And.intro (isMaximalASFOverBool_sound (by decide)) rfl) ?_
  refine And.intro (And.intro (isMaximalASFOverBool_sound (by decide)) rfl) ?_
  exact And.intro (isMaximalASFOverBool_sound (by decide)) rfl

/-- Kernel-checked certification of Korn's `4 * k - 7` optimal left-maximal prefixes of `y_4..y_7`. -/
theorem korn_y4_to_y7_leftMax_prefixes :
    (IsLeftMaximal 4 (kornY4.take 9) /\ IsAbelianSquareFree (kornY4.take 9)) /\
    (IsLeftMaximal 5 (kornY5.take 13) /\ IsAbelianSquareFree (kornY5.take 13)) /\
    (IsLeftMaximal 6 (kornY6.take 17) /\ IsAbelianSquareFree (kornY6.take 17)) /\
    (IsLeftMaximal 7 (kornY7.take 21) /\ IsAbelianSquareFree (kornY7.take 21)) := by
  refine And.intro (And.intro (isLeftMaximalOverBool_sound (by decide))
    (isAbelianSquareFreeOverBool_sound (wordOverBool_sound (k := 4) (by decide)) (by decide))) ?_
  refine And.intro (And.intro (isLeftMaximalOverBool_sound (by decide))
    (isAbelianSquareFreeOverBool_sound (wordOverBool_sound (k := 5) (by decide)) (by decide))) ?_
  refine And.intro (And.intro (isLeftMaximalOverBool_sound (by decide))
    (isAbelianSquareFreeOverBool_sound (wordOverBool_sound (k := 6) (by decide)) (by decide))) ?_
  exact And.intro (isLeftMaximalOverBool_sound (by decide))
    (isAbelianSquareFreeOverBool_sound (wordOverBool_sound (k := 7) (by decide)) (by decide))

/-- `optWord3 = [0, 1, 0, 2, 1, 2]` is maximal abelian square-free over `Sigma_3` of length `6`. -/
theorem optWord3_maximalASF : IsMaximalASF 3 optWord3 /\ optWord3.length = 6 :=
  And.intro (isMaximalASFOverBool_sound (by decide)) rfl

/-! ### Section 5: Inline Korn Left-Maximal Decomposition and `4 * k - 7` Lower Bound -/

/-- Canonical Korn left-maximal decomposition `w = 0 w_1 ... w_{k-1} e` over `Sigma_k` with
    prefix end positions `L 0 < L 1 < ... < L (k - 1) <= w.length`. -/
structure IsLeftMaxDecomp (k : Nat) (w : List Nat) (L : Nat -> Nat) : Prop where
  -- All letters of `w` lie in `Sigma_k`
  wordOver : WordOver k w
  -- For `k >= 1`, the shortest left-square prefix has length `1` (`w_0 = 0`)
  L_zero : 0 < k -> L 0 = 1
  -- Strict monotonicity of prefix lengths on `Sigma_k`
  L_strictMono : forall i j, i < j -> j < k -> L i < L j
  -- Every prefix length is at most `w.length`
  L_le_len : forall i, i < k -> L i <= w.length
  -- For every `i < k`, `i :: w.take (L i)` is an abelian square
  isSquare : forall i, i < k -> IsAbelianSquare (i :: w.take (L i))
  -- Minimality: no shorter prefix yields an abelian square when `i` is prepended
  minimal : forall i, i < k -> forall t, t < L i -> Not (IsAbelianSquare (i :: w.take t))

/-- Prefix `0 w_1 ... w_i = w.take (L i)` of a Korn decomposition. -/
def prefixP (w : List Nat) (L : Nat -> Nat) (i : Nat) : List Nat :=
  w.take (L i)

/-- Block `w_i` of a Korn decomposition: `w_0 = w.take (L 0)` and `w_{i+1} = w[L i .. L (i+1))`. -/
def blockW (w : List Nat) (L : Nat -> Nat) : Nat -> List Nat
  | 0 => w.take (L 0)
  | i + 1 => (w.drop (L i)).take (L (i + 1) - L i)

/-- Unused right tail `e = w.drop (L (k - 1))` of a Korn decomposition. -/
def tailE (k : Nat) (w : List Nat) (L : Nat -> Nat) : List Nat :=
  w.drop (L (k - 1))

/-- Half-length of the abelian square `s_i = i :: w.take (L i)`. -/
def halfLen (L : Nat -> Nat) (i : Nat) : Nat :=
  (L i + 1) / 2

/-- Incremental half-block `h_i` (`1 <= i < k`) with `i h_1 ... h_i` the first half of `s_i`. -/
def hBlock (w : List Nat) (L : Nat -> Nat) (i : Nat) : List Nat :=
  (w.drop (halfLen L (i - 1) - 1)).take (halfLen L i - halfLen L (i - 1))

/-- Upward search for the minimum `t` in `[start, start + fuel]` satisfying `P t = true`. -/
def findMinFrom (P : Nat -> Bool) : Nat -> Nat -> Nat
  | start, 0 => start
  | start, fuel + 1 => if P start then start else findMinFrom P (start + 1) fuel

/-- Specification of `findMinFrom`: returns the smallest `t` in `[start, start + fuel]` with `P t`. -/
theorem findMinFrom_spec (P : Nat -> Bool) :
    forall fuel start, (exists t, start <= t /\ t <= start + fuel /\ P t = true) ->
      let m := findMinFrom P start fuel
      start <= m /\ m <= start + fuel /\ P m = true /\
        (forall t, start <= t -> t < m -> P t = false) := by
  intro fuel
  induction fuel with
  | zero =>
      intro start hex
      cases hex with
      | intro t ht =>
          have hteq : t = start := by omega
          subst hteq
          simp only [findMinFrom]
          exact And.intro (Nat.le_refl _)
            (And.intro (Nat.le_refl _) (And.intro ht.2.2 (fun _ h3 h4 => by omega)))
  | succ fuel ih =>
      intro start hex
      simp only [findMinFrom]
      cases hps : P start with
      | true =>
          simp only [ite_true]
          exact And.intro (Nat.le_refl _)
            (And.intro (by omega) (And.intro hps (fun _ h3 h4 => by omega)))
      | false =>
          simp only [Bool.false_eq_true, ite_false]
          cases hex with
          | intro t ht =>
              have hgt : start + 1 <= t := by
                by_cases hts : t = start
                . subst hts; rw [hps] at ht; cases ht.2.2
                . omega
              have hrec := ih (start + 1) (Exists.intro t (And.intro hgt (And.intro (by omega) ht.2.2)))
              refine And.intro (by omega) (And.intro (by omega) (And.intro hrec.2.2.1 ?_))
              intro u hu1 hu2
              by_cases hus : u = start
              . subst hus; exact hps
              . exact hrec.2.2.2 u (by omega) hu2

/-- Shortest prefix length `L` making `a :: w.take L` an abelian square. -/
def minSquareLen (k : Nat) (w : List Nat) (a : Nat) : Nat :=
  findMinFrom (fun t => isAbelianSquareOverBool k (a :: w.take t)) 0 w.length

/-- Specification of `minSquareLen` for any left-maximal word `w`. -/
theorem minSquareLen_spec {k a : Nat} {w : List Nat}
    (hlm : IsLeftMaximal k w) (ha : a < k) :
    minSquareLen k w a <= w.length /\
    IsAbelianSquare (a :: w.take (minSquareLen k w a)) /\
    (forall t, t < minSquareLen k w a -> Not (IsAbelianSquare (a :: w.take t))) := by
  cases hlm.2 a ha with
  | intro p hp =>
    cases hp with
    | intro q hq =>
        have hplen : p.length <= w.length := by rw [hq.1, List.length_append]; omega
        have htake : w.take p.length = p := by rw [hq.1, List.take_left]
        have hwp : WordOver k (a :: w.take p.length) :=
          wordOver_cons.mpr (And.intro ha (wordOver_take hlm.1))
        have hpB : isAbelianSquareOverBool k (a :: w.take p.length) = true :=
          (isAbelianSquareOverBool_iff hwp).mpr (by rw [htake]; exact hq.2)
        have hsp := findMinFrom_spec (fun t => isAbelianSquareOverBool k (a :: w.take t)) w.length 0
          (Exists.intro p.length (And.intro (Nat.zero_le _) (And.intro (by omega) hpB)))
        have hwm : WordOver k (a :: w.take (minSquareLen k w a)) :=
          wordOver_cons.mpr (And.intro ha (wordOver_take hlm.1))
        refine And.intro (by simpa [minSquareLen] using hsp.2.1)
          (And.intro ((isAbelianSquareOverBool_iff hwm).mp hsp.2.2.1) ?_)
        intro t ht htsq
        have hwt : WordOver k (a :: w.take t) :=
          wordOver_cons.mpr (And.intro ha (wordOver_take hlm.1))
        have htB := (isAbelianSquareOverBool_iff hwt).mpr htsq
        have hfalse := hsp.2.2.2 t (Nat.zero_le t) ht
        rw [htB] at hfalse
        cases hfalse

/-- For any letter `a`, `a :: w.take L` being an abelian square implies `count x (w.take L)` is
    odd iff `x = a`. -/
theorem count_take_mod2_of_cons_square {a L : Nat} {w : List Nat}
    (h : IsAbelianSquare (a :: w.take L)) (x : Nat) :
    count x (w.take L) % 2 = if x = a then 1 else 0 := by
  have hev := isAbelianSquare_count_mod2 h x
  simp only [count_cons] at hev
  by_cases hxa : x = a
  . subst hxa; simp only [ite_true] at hev |-; omega
  . have hne : Not (a = x) := fun heq => hxa heq.symm
    simp only [hxa, hne, ite_false] at hev |-; omega

/-- Distinct letters have distinct `minSquareLen` values. -/
theorem minSquareLen_inj {k a b : Nat} {w : List Nat}
    (hlm : IsLeftMaximal k w) (ha : a < k) (hb : b < k)
    (heq : minSquareLen k w a = minSquareLen k w b) : a = b := by
  have hsqA := (minSquareLen_spec hlm ha).2.1
  have hsqB := (minSquareLen_spec hlm hb).2.1
  have h1 := count_take_mod2_of_cons_square hsqA a
  have h2 := count_take_mod2_of_cons_square hsqB a
  rw [heq] at h1
  by_cases hab : a = b
  . exact hab
  . simp [hab] at h1 h2
    omega

/-- Number of letters `b < k` with `key b < key a` (the rank of `a` under an injective `key`). -/
def rankUnder (k : Nat) (key : Nat -> Nat) (a : Nat) : Nat :=
  sumRange k (fun b => if key b < key a then 1 else 0)

/-- `rankUnder` is strictly monotone in `key`. -/
theorem rankUnder_lt_of_key_lt {k a b : Nat} {key : Nat -> Nat}
    (ha : a < k) (h : key a < key b) :
    rankUnder k key a < rankUnder k key b := by
  simp only [rankUnder]
  rw [sumRange_pull_one ha (fun c => if key c < key a then 1 else 0)]
  rw [sumRange_pull_one ha (fun c => if key c < key b then 1 else 0)]
  have hself : (if key a < key a then 1 else 0) = 0 := by simp
  have hab : (if key a < key b then 1 else 0) = 1 := by simp [h]
  rw [hself, hab]
  have hle : sumRange k (fun j => if j = a then 0 else if key j < key a then 1 else 0) <=
      sumRange k (fun j => if j = a then 0 else if key j < key b then 1 else 0) := by
    apply sumRange_mono
    intro j _
    by_cases hja : j = a
    . simp [hja]
    . simp only [hja, ite_false]
      by_cases hlt : key j < key a
      . have hlt' : key j < key b := Nat.lt_trans hlt h
        simp [hlt, hlt']
      . simp [hlt]
  omega

/-- `rankUnder k key a < k` for every `a < k`. -/
theorem rankUnder_lt {k a : Nat} {key : Nat -> Nat} (ha : a < k) :
    rankUnder k key a < k := by
  simp only [rankUnder]
  rw [sumRange_pull_one ha]
  have hself : (if key a < key a then 1 else 0) = 0 := by simp
  rw [hself]
  have hbound : sumRange k (fun j => if j = a then 0 else if key j < key a then 1 else 0) <=
      sumRange k (fun j => if j = a then 0 else 1) := by
    apply sumRange_mono
    intro j _
    by_cases hja : j = a
    . simp [hja]
    . simp only [hja, ite_false]
      by_cases hlt : key j < key a <;> simp [hlt]
  have htot := sumRange_pull_one ha (fun _ => 1)
  rw [sumRange_const] at htot
  omega

/-- An injective map `f : Sigma_k -> Sigma_k` is surjective on `Sigma_k`. -/
theorem exists_preimage_of_inj {k : Nat} {f : Nat -> Nat}
    (hlt : forall a, a < k -> f a < k)
    (hinj : forall a b, a < k -> b < k -> f a = f b -> a = b) :
    forall y, y < k -> exists a, a < k /\ f a = y := by
  intro y hy
  let hits (z : Nat) : Nat := sumRange k (fun a => if f a = z then 1 else 0)
  have hle1 : forall z, z < k -> hits z <= 1 := by
    intro z _
    by_cases hex : exists a, a < k /\ f a = z
    . cases hex with
      | intro a0 ha0 =>
          simp only [hits]
          rw [sumRange_pull_one ha0.1]
          simp only [ha0.2, ite_true]
          have hzero : sumRange k (fun j => if j = a0 then 0 else if f j = z then 1 else 0) = 0 := by
            have hle : sumRange k (fun j => if j = a0 then 0 else if f j = z then 1 else 0) =
                sumRange k (fun _ => 0) :=
              sumRange_congr (fun j hj => by
                by_cases hja : j = a0
                . simp [hja]
                . have hne : Not (f j = z) := fun hfz => hja (hinj j a0 hj ha0.1 (hfz.trans ha0.2.symm))
                  simp [hja, hne])
            rw [hle, sumRange_const]
            simp
          omega
    . simp only [hits]
      have hzero : sumRange k (fun a => if f a = z then 1 else 0) = 0 := by
        have hle : sumRange k (fun a => if f a = z then 1 else 0) = sumRange k (fun _ => 0) :=
          sumRange_congr (fun a ha => by
            have hne : Not (f a = z) := fun hfz => hex (Exists.intro a (And.intro ha hfz))
            simp [hne])
        rw [hle, sumRange_const]
        simp
      omega
  have hsum : sumRange k hits = k := by
    have hswap : forall m, sumRange k (fun z => sumRange m (fun a => if f a = z then 1 else 0)) =
        sumRange m (fun a => sumRange k (fun z => if f a = z then 1 else 0)) := by
      intro m
      induction m with
      | zero =>
          simp only [sumRange_zero]
          rw [sumRange_const]
          simp
      | succ m ihm =>
          simp only [sumRange_succ]
          rw [sumRange_add, ihm]
    have h1 := hswap k
    simp only [hits]
    rw [h1]
    have h2 : sumRange k (fun a => sumRange k (fun z => if f a = z then 1 else 0)) =
        sumRange k (fun _ => 1) :=
      sumRange_congr (fun a ha => by rw [sumRange_ite_eq]; simp [hlt a ha])
    rw [h2, sumRange_const]
    omega
  have h1eq : hits y = 1 := by
    have hconst : sumRange k (fun _ => 1) = k := by rw [sumRange_const]; omega
    exact eq_of_le_of_sumRange_eq hle1 (hsum.trans hconst.symm) y hy
  have hgt : sumRange k (fun _ => 0) < hits y := by
    rw [sumRange_const, h1eq]
    simp
  cases exists_gt_of_sumRange_gt hgt with
  | intro a ha =>
      by_cases hfa : f a = y
      . exact Exists.intro a (And.intro ha.1 hfa)
      . have hp := ha.2
        simp [hfa] at hp

/-- Explicit inverse of an injective `f : Sigma_k -> Sigma_k`. -/
def invOn (k : Nat) (f : Nat -> Nat) (y : Nat) : Nat :=
  findMinFrom (fun a => decide (f a = y)) 0 k

/-- Any injective map `f : Sigma_k -> Sigma_k` extends to `PermOn k f (invOn k f)`. -/
theorem permOn_of_inj {k : Nat} {f : Nat -> Nat}
    (hlt : forall a, a < k -> f a < k)
    (hinj : forall a b, a < k -> b < k -> f a = f b -> a = b) :
    PermOn k f (invOn k f) := by
  have hsurj := exists_preimage_of_inj hlt hinj
  have hspec : forall y, y < k -> invOn k f y < k /\ f (invOn k f y) = y := by
    intro y hy
    cases hsurj y hy with
    | intro a ha =>
        have hsp := findMinFrom_spec (fun b => decide (f b = y)) k 0
          (Exists.intro a (And.intro (Nat.zero_le _) (And.intro (by omega) (decide_eq_true ha.2))))
        have hlt_m : invOn k f y < k := by
          by_cases hmk : invOn k f y < k
          . exact hmk
          . have hlt_a : a < invOn k f y := by omega
            have hfalse := hsp.2.2.2 a (Nat.zero_le a) hlt_a
            rw [decide_eq_true ha.2] at hfalse
            cases hfalse
        exact And.intro hlt_m (of_decide_eq_true hsp.2.2.1)
  exact
    { fwd_lt := hlt
      inv_lt := fun y hy => (hspec y hy).1
      left_inv := fun a ha =>
        hinj (invOn k f (f a)) a (hspec (f a) (hlt a ha)).1 ha (hspec (f a) (hlt a ha)).2
      right_inv := fun y hy => (hspec y hy).2 }

/-- Every left-maximal word over `Sigma_k` can be letter-permuted into canonical Korn form
    `IsLeftMaxDecomp k (w.map f) L` (Section 3, p. 5). -/
theorem exists_leftMaxDecomp {k : Nat} {w : List Nat} (hlm : IsLeftMaximal k w) :
    exists f g L, PermOn k f g /\ IsLeftMaxDecomp k (w.map f) L := by
  let key := minSquareLen k w
  let f := rankUnder k key
  have hflt : forall a, a < k -> f a < k := fun a ha => rankUnder_lt ha
  have hfinj : forall a b, a < k -> b < k -> f a = f b -> a = b := by
    intro a b ha hb hfab
    by_cases hlt : key a < key b
    . have hlt' : f a < f b := rankUnder_lt_of_key_lt ha hlt
      omega
    . by_cases hgt : key b < key a
      . have hgt' : f b < f a := rankUnder_lt_of_key_lt hb hgt
        omega
      . have heq : minSquareLen k w a = minSquareLen k w b := by
          change key a = key b
          omega
        exact minSquareLen_inj hlm ha hb heq
  have hp : PermOn k f (invOn k f) := permOn_of_inj hflt hfinj
  let g := invOn k f
  let w' := w.map f
  let L := fun i => key (g i)
  have hLmono : forall i j, i < j -> j < k -> L i < L j := by
    intro i j hij hjk
    have hi : i < k := Nat.lt_trans hij hjk
    by_cases hle : key (g j) <= key (g i)
    . by_cases heq : key (g j) = key (g i)
      . have hgj := minSquareLen_inj hlm (hp.inv_lt j hjk) (hp.inv_lt i hi) heq
        have hf := congrArg f hgj
        rw [hp.right_inv j hjk, hp.right_inv i hi] at hf
        omega
      . have hlt := rankUnder_lt_of_key_lt (hp.inv_lt j hjk) (by omega : key (g j) < key (g i))
        change f (g j) < f (g i) at hlt
        rw [hp.right_inv j hjk, hp.right_inv i hi] at hlt
        omega
    . change key (g i) < key (g j)
      omega
  have hLle : forall i, i < k -> L i <= w'.length := by
    intro i hi
    have hsp := (minSquareLen_spec hlm (hp.inv_lt i hi)).1
    have hlen : w'.length = w.length := List.length_map ..
    rw [hlen]
    exact hsp
  have hSq : forall i, i < k -> IsAbelianSquare (i :: w'.take (L i)) := by
    intro i hi
    have hsp := (minSquareLen_spec hlm (hp.inv_lt i hi)).2.1
    have hm := isAbelianSquare_map f hsp
    simpa [w', L, key, List.map_take, hp.right_inv i hi] using hm
  have hMin : forall i, i < k -> forall t, t < L i -> Not (IsAbelianSquare (i :: w'.take t)) := by
    intro i hi t ht htsq
    have hm := isAbelianSquare_map g htsq
    have hback : (w'.take t).map g = w.take t := by
      simp only [w', g, List.map_take]
      rw [map_permOn_inv hp hlm.1]
    simp only [List.map_cons, hback] at hm
    exact (minSquareLen_spec hlm (hp.inv_lt i hi)).2.2 t ht hm
  have hL0 : 0 < k -> L 0 = 1 := by
    intro hk
    have hpos : 0 < L 0 := by
      by_cases h0 : L 0 = 0
      . have hsq0 := hSq 0 hk
        rw [h0] at hsq0
        have hev := isAbelianSquare_length_even hsq0
        simp at hev
      . omega
    have hwne : Not (w' = []) := by
      have hl0 := hLle 0 hk
      intro hnil
      rw [hnil] at hl0
      simp at hl0
      omega
    cases hwc : w' with
    | nil => exact absurd hwc hwne
    | cons c rest =>
        have hck : c < k := (wordOver_cons.mp (by rw [<- hwc]; exact wordOver_map_permOn hp hlm.1)).1
        have hsq_c : IsAbelianSquare (c :: w'.take 1) := by
          rw [hwc]
          exact Exists.intro [c] (Exists.intro [c] (And.intro rfl (sameParikh_refl [c])))
        have hLc_le : L c <= 1 := by
          by_cases hgt : 1 < L c
          . exact absurd hsq_c (hMin c hck 1 hgt)
          . omega
        by_cases hc0 : c = 0
        . subst hc0; omega
        . have hlt := hLmono 0 c (by omega) hck
          omega
  exact Exists.intro f (Exists.intro g (Exists.intro L (And.intro hp
    { wordOver := wordOver_map_permOn hp hlm.1
      L_zero := hL0
      L_strictMono := hLmono
      L_le_len := hLle
      isSquare := hSq
      minimal := hMin })))

/-- `prefixP w L i` has length `L i`. -/
theorem prefixP_length {k i : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hi : i < k) :
    (prefixP w L i).length = L i :=
  List.length_take_of_le (d.L_le_len i hi)

/-- Exact parity of every letter in `prefixP w L i` (`1` iff `x = i`). -/
theorem prefixP_count_mod2 {k i : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hi : i < k) (x : Nat) :
    count x (prefixP w L i) % 2 = if x = i then 1 else 0 :=
  count_take_mod2_of_cons_square (d.isSquare i hi) x

/-- Every `prefixP w L i` has odd length (`L i % 2 = 1`). -/
theorem L_mod2 {k i : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hi : i < k) : L i % 2 = 1 := by
  have hev := isAbelianSquare_length_even (d.isSquare i hi)
  simp only [List.length_cons, List.length_take_of_le (d.L_le_len i hi)] at hev
  omega

/-- `prefixP w L (i + 1) = prefixP w L i ++ blockW w L (i + 1)`. -/
theorem prefixP_succ_eq {k i : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hi : i + 1 < k) :
    prefixP w L (i + 1) = prefixP w L i ++ blockW w L (i + 1) := by
  have hlt : L i < L (i + 1) := d.L_strictMono i (i + 1) (Nat.lt_succ_self i) hi
  simp only [prefixP, blockW]
  have h1 : L (i + 1) = L i + (L (i + 1) - L i) := by omega
  conv => lhs; rw [h1]
  exact List.take_add

/-- Length of `blockW w L (i + 1)` is `L (i + 1) - L i`. -/
theorem blockW_succ_length {k i : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hi : i + 1 < k) :
    (blockW w L (i + 1)).length = L (i + 1) - L i := by
  have h1 := congrArg List.length (prefixP_succ_eq d hi)
  rw [List.length_append, prefixP_length d (Nat.lt_of_succ_lt hi), prefixP_length d hi] at h1
  have hlt := d.L_strictMono i (i + 1) (Nat.lt_succ_self i) hi
  omega

/-- For `k >= 1`, `blockW w L 0 = [0]`. -/
theorem blockW_zero_eq {k : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hk : 0 < k) :
    blockW w L 0 = [0] := by
  have hlen : (blockW w L 0).length = 1 := by
    simp only [blockW, d.L_zero hk]
    have hle := d.L_le_len 0 hk
    rw [d.L_zero hk] at hle
    exact List.length_take_of_le hle
  cases hb : blockW w L 0 with
  | nil => simp [hb] at hlen
  | cons a rest =>
      cases rest with
      | cons _ _ => simp [hb] at hlen
      | nil =>
          have hmod := prefixP_count_mod2 d hk 0
          change count 0 (blockW w L 0) % 2 = _ at hmod
          rw [hb] at hmod
          simp only [ite_true, count_singleton] at hmod
          by_cases ha : a = 0
          . subst ha; rfl
          . simp [ha] at hmod

/-- Exact parity of every letter in `blockW w L i` for `1 <= i < k`: odd for `i - 1` and `i`, even
    for all other letters. -/
theorem blockW_count_mod2 {k i : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hi1 : 1 <= i) (hik : i < k) (x : Nat) :
    count x (blockW w L i) % 2 =
      if x = i - 1 \/ x = i then 1 else 0 := by
  cases i with
  | zero => omega
  | succ i' =>
      have heq := prefixP_succ_eq d hik
      have hcnt := congrArg (count x) heq
      rw [count_append] at hcnt
      have hm1 := prefixP_count_mod2 d (Nat.lt_of_succ_lt hik) x
      have hm2 := prefixP_count_mod2 d hik x
      simp only [Nat.add_sub_cancel]
      by_cases hx1 : x = i'
      . rw [hx1] at hcnt hm1 hm2 |-
        have hne : Not (i' = i' + 1) := by omega
        simp only [ite_true] at hm1
        simp only [hne, ite_false] at hm2
        simp only [true_or, ite_true]
        omega
      . by_cases hx2 : x = i' + 1
        . rw [hx2] at hcnt hm1 hm2 |-
          have hne : Not (i' + 1 = i') := by omega
          simp only [hne, ite_false] at hm1
          simp only [ite_true] at hm2
          simp only [or_true, ite_true]
          omega
        . simp only [hx1, hx2, ite_false, or_self] at hm1 hm2 |-
          omega

/-- Every block `blockW w L i` (`1 <= i < k`) contains `i - 1` at least once. -/
theorem blockW_count_pred_ge_one {k i : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hi1 : 1 <= i) (hik : i < k) :
    1 <= count (i - 1) (blockW w L i) := by
  have hm := blockW_count_mod2 d hi1 hik (i - 1)
  simp only [true_or, ite_true] at hm
  omega

/-- Every block `blockW w L i` (`1 <= i < k`) contains `i` at least once. -/
theorem blockW_count_self_ge_one {k i : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hi1 : 1 <= i) (hik : i < k) :
    1 <= count i (blockW w L i) := by
  have hm := blockW_count_mod2 d hi1 hik i
  simp only [or_true, ite_true] at hm
  omega

/-- Every block `blockW w L i` (`1 <= i < k`) has even length at least `2`. -/
theorem blockW_length_even_ge_two {k i : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hi1 : 1 <= i) (hik : i < k) :
    (blockW w L i).length % 2 = 0 /\ 2 <= (blockW w L i).length := by
  cases i with
  | zero => omega
  | succ i' =>
      have hlen := blockW_succ_length d hik
      have hm1 := L_mod2 d (Nat.lt_of_succ_lt hik)
      have hm2 := L_mod2 d hik
      have hlt := d.L_strictMono i' (i' + 1) (Nat.lt_succ_self i') hik
      omega

/-- Lower bound `L i >= 2 * i + 1` for every `i < k`. -/
theorem L_ge_two_mul_add_one {k i : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hi : i < k) : 2 * i + 1 <= L i := by
  induction i with
  | zero =>
      rw [d.L_zero hi]
      omega
  | succ i ih =>
      have h1 := ih (Nat.lt_of_succ_lt hi)
      have hlen := blockW_succ_length d hi
      have hge := (blockW_length_even_ge_two d (Nat.succ_pos i) hi).2
      simp only [Nat.succ_eq_add_one] at hge
      omega

/-- Exact half-length relation `2 * halfLen L i = L i + 1`. -/
theorem two_mul_halfLen {k i : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hi : i < k) :
    2 * halfLen L i = L i + 1 := by
  have hm := L_mod2 d hi
  simp only [halfLen]
  omega

/-- `halfLen L i >= i + 1` for every `i < k`. -/
theorem halfLen_ge {k i : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hi : i < k) :
    i + 1 <= halfLen L i := by
  have h1 := L_ge_two_mul_add_one d hi
  have h2 := two_mul_halfLen d hi
  omega

/-- Strict monotonicity of `halfLen L` on `Sigma_k`. -/
theorem halfLen_strictMono {k i j : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hij : i < j) (hjk : j < k) :
    halfLen L i < halfLen L j := by
  have h1 := two_mul_halfLen d (Nat.lt_trans hij hjk)
  have h2 := two_mul_halfLen d hjk
  have h3 := d.L_strictMono i j hij hjk
  omega

/-- `halfLen L i - 1 < L i` for every `i < k`. -/
theorem halfLen_pred_lt_L {k i : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hi : i < k) :
    halfLen L i - 1 < L i := by
  have h1 := two_mul_halfLen d hi
  have h2 := L_ge_two_mul_add_one d hi
  omega

/-- Count of `x` in `w.take (halfLen L i - 1)` vs `prefixP w L i`. -/
theorem count_first_half_square {k i : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hi : i < k) (x : Nat) :
    2 * ((if i = x then 1 else 0) + count x (w.take (halfLen L i - 1))) =
      (if i = x then 1 else 0) + count x (prefixP w L i) := by
  have hsq := d.isSquare i hi
  have hcnt := isAbelianSquare_count_eq_two_mul hsq x
  have hlen : (i :: w.take (L i)).length / 2 = halfLen L i := by
    simp only [List.length_cons, List.length_take_of_le (d.L_le_len i hi), halfLen]
  rw [hlen] at hcnt
  have hpos : 1 <= halfLen L i := by have := halfLen_ge d hi; omega
  have htake : (i :: w.take (L i)).take (halfLen L i) = i :: w.take (halfLen L i - 1) := by
    cases hh : halfLen L i with
    | zero => omega
    | succ h' =>
        simp only [List.take_succ_cons, List.take_take, Nat.add_sub_cancel]
        have hle : h' <= L i := by
          have := halfLen_pred_lt_L d hi
          omega
        rw [Nat.min_eq_left hle]
  rw [htake] at hcnt
  simpa [prefixP, count_cons] using hcnt.symm

/-- Incremental decomposition `w.take (halfLen L (i + 1) - 1) = w.take (halfLen L i - 1) ++ hBlock w L (i + 1)`. -/
theorem take_halfLen_succ_eq {k i : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hi : i + 1 < k) :
    w.take (halfLen L (i + 1) - 1) = w.take (halfLen L i - 1) ++ hBlock w L (i + 1) := by
  have hlt : halfLen L i < halfLen L (i + 1) := halfLen_strictMono d (Nat.lt_succ_self i) hi
  have hp1 : i + 1 <= halfLen L i := halfLen_ge d (Nat.lt_of_succ_lt hi)
  simp only [hBlock, Nat.add_sub_cancel]
  have heq : halfLen L (i + 1) - 1 = (halfLen L i - 1) + (halfLen L (i + 1) - halfLen L i) := by
    omega
  conv => lhs; rw [heq]
  exact List.take_add

/-- Length of `hBlock w L i` is half the length of `blockW w L i` (`1 <= i < k`). -/
theorem hBlock_length {k i : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hi1 : 1 <= i) (hik : i < k) :
    2 * (hBlock w L i).length = (blockW w L i).length := by
  cases i with
  | zero => omega
  | succ i' =>
      have heq := congrArg List.length (take_halfLen_succ_eq d hik)
      have hle1 : halfLen L i' - 1 <= w.length := by
        have := halfLen_pred_lt_L d (Nat.lt_of_succ_lt hik)
        have := d.L_le_len i' (Nat.lt_of_succ_lt hik)
        omega
      have hle2 : halfLen L (i' + 1) - 1 <= w.length := by
        have := halfLen_pred_lt_L d hik
        have := d.L_le_len (i' + 1) hik
        omega
      rw [List.length_append, List.length_take_of_le hle1, List.length_take_of_le hle2] at heq
      have ht1 := two_mul_halfLen d (Nat.lt_of_succ_lt hik)
      have ht2 := two_mul_halfLen d hik
      have hbl := blockW_succ_length d hik
      have hp1 := halfLen_ge d (Nat.lt_of_succ_lt hik)
      have hlt := halfLen_strictMono d (Nat.lt_succ_self i') hik
      simp only [Nat.succ_eq_add_one] at hlt |-
      omega

/-- Exact Parikh equation for incremental half-blocks `hBlock w L i` (Section 3, p. 6):
    `2 * count x (hBlock w L i) + [x = i] = count x (blockW w L i) + [x = i - 1]`. -/
theorem hBlock_count_eq {k i : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hi1 : 1 <= i) (hik : i < k) (x : Nat) :
    2 * count x (hBlock w L i) + (if x = i then 1 else 0) =
      count x (blockW w L i) + (if x = i - 1 then 1 else 0) := by
  cases i with
  | zero => omega
  | succ i' =>
      have h1 := count_first_half_square d (Nat.lt_of_succ_lt hik) x
      have h2 := count_first_half_square d hik x
      have hp := congrArg (count x) (prefixP_succ_eq d hik)
      rw [count_append] at hp
      have hh := congrArg (count x) (take_halfLen_succ_eq d hik)
      rw [count_append] at hh
      simp only [Nat.add_sub_cancel]
      by_cases hx1 : x = i'
      . rw [hx1] at hp hh h1 h2 |-
        have hne1 : Not (i' + 1 = i') := by omega
        have hne2 : Not (i' = i' + 1) := by omega
        simp only [ite_true] at h1
        simp only [hne1, ite_false] at h2
        simp only [hne2, ite_false, ite_true]
        omega
      . by_cases hx2 : x = i' + 1
        . rw [hx2] at hp hh h1 h2 |-
          have hne1 : Not (i' = i' + 1) := by omega
          have hne2 : Not (i' + 1 = i') := by omega
          simp only [hne1, ite_false] at h1
          simp only [ite_true] at h2
          simp only [hne2, ite_false, ite_true]
          omega
        . have hne1 : Not (i' = x) := fun h => hx1 h.symm
          have hne2 : Not (i' + 1 = x) := fun h => hx2 h.symm
          simp only [hne1, ite_false] at h1
          simp only [hne2, ite_false] at h2
          simp only [hx1, hx2, ite_false]
          omega

/-- Restricting a Korn decomposition to `w.take (L (k - 1))` yields an `e = []` decomposition. -/
theorem restrictPrefix {k : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hk : 0 < k) :
    IsLeftMaxDecomp k (w.take (L (k - 1))) L :=
  { wordOver := wordOver_take d.wordOver
    L_zero := d.L_zero
    L_strictMono := d.L_strictMono
    L_le_len := fun i hi => by
      rw [List.length_take_of_le (d.L_le_len (k - 1) (by omega))]
      by_cases heq : i = k - 1
      . subst heq; exact Nat.le_refl _
      . exact Nat.le_of_lt (d.L_strictMono i (k - 1) (by omega) (by omega))
    isSquare := fun i hi => by
      have hle : L i <= L (k - 1) := by
        by_cases heq : i = k - 1
        . subst heq; exact Nat.le_refl _
        . exact Nat.le_of_lt (d.L_strictMono i (k - 1) (by omega) (by omega))
      rw [List.take_take, Nat.min_eq_left hle]
      exact d.isSquare i hi
    minimal := fun i hi t ht => by
      have hle : t <= L (k - 1) := by
        by_cases heq : i = k - 1
        . subst heq; exact Nat.le_of_lt ht
        . exact Nat.le_of_lt (Nat.lt_trans ht (d.L_strictMono i (k - 1) (by omega) (by omega)))
      rw [List.take_take, Nat.min_eq_left hle]
      exact d.minimal i hi t ht }

/-- Base bound for `k = 1`: every left-maximal word over `Sigma_1` has length `>= 1`. -/
theorem korn_lower_k1 {w : List Nat} (h : IsLeftMaximal 1 w) : 1 <= w.length := by
  cases exists_leftMaxDecomp h with
  | intro f hf =>
    cases hf with
    | intro g hg =>
      cases hg with
      | intro L hL =>
          have h1 : L 0 <= (w.map f).length := hL.2.L_le_len 0 Nat.zero_lt_one
          rw [hL.2.L_zero Nat.zero_lt_one, List.length_map] at h1
          exact h1

/-- Base bound for `k = 2`: every left-maximal word over `Sigma_2` has length `>= 3`. -/
theorem korn_lower_k2 {w : List Nat} (h : IsLeftMaximal 2 w) : 3 <= w.length := by
  cases exists_leftMaxDecomp h with
  | intro f hf =>
    cases hf with
    | intro g hg =>
      cases hg with
      | intro L hL =>
          have h1 : 3 <= L 1 := L_ge_two_mul_add_one hL.2 (i := 1) (by omega)
          have h2 : L 1 <= (w.map f).length := hL.2.L_le_len 1 (by omega)
          rw [List.length_map] at h2
          omega

/-- Negative control at `k = 2`: `[0, 0, 1]` is left-maximal over `Sigma_2` with `s_1 = [1, 0, 0, 1]`
    whose halfway point lies before `w_1 = [0, 1]` (`t_1 = []`), justifying the `k >= 3` guard. -/
theorem k2_empty_t1_control :
    IsLeftMaximal 2 [0, 0, 1] /\
    Not (IsAbelianSquareFree [0, 0, 1]) /\
    IsAbelianSquare [1, 0, 0, 1] /\
    ([1, 0, 0, 1].take 2 = [1, 0]) := by
  refine And.intro (isLeftMaximalOverBool_sound (by decide)) ?_
  refine And.intro (fun hfree => ?_) (And.intro (Exists.intro [1, 0] (Exists.intro [0, 1]
    (And.intro rfl (fun x => by simp [count]; omega)))) rfl)
  have hnil := hfree [] [0, 0] [1] rfl (Exists.intro [0] (Exists.intro [0]
    (And.intro rfl (sameParikh_refl [0]))))
  cases hnil

/-- Halfway-point block index `m` (`1 <= m <= k - 1`) of `s_{k-1}` for `k >= 3`. -/
def halfIdx (k : Nat) (L : Nat -> Nat) : Nat :=
  findMinFrom (fun i => decide (halfLen L (k - 1) - 1 <= L i)) 1 (k - 2)

/-- Specification of `halfIdx k L` for `k >= 3`: unique `m` with `1 <= m <= k - 1` and
    `L (m - 1) < halfLen L (k - 1) - 1 <= L m` (ensuring nonempty `t_1`). -/
theorem halfIdx_spec {k : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hk : 3 <= k) :
    let m := halfIdx k L
    1 <= m /\ m <= k - 1 /\
    L (m - 1) < halfLen L (k - 1) - 1 /\ halfLen L (k - 1) - 1 <= L m := by
  have hlt_last := halfLen_pred_lt_L d (i := k - 1) (by omega)
  have hex : exists t, 1 <= t /\ t <= 1 + (k - 2) /\
      decide (halfLen L (k - 1) - 1 <= L t) = true :=
    Exists.intro (k - 1) (And.intro (by omega) (And.intro (by omega)
      (decide_eq_true (Nat.le_of_lt hlt_last))))
  have hsp := findMinFrom_spec
    (fun i => decide (halfLen L (k - 1) - 1 <= L i)) (k - 2) 1 hex
  change 1 <= halfIdx k L /\ halfIdx k L <= 1 + (k - 2) /\
      decide (halfLen L (k - 1) - 1 <= L (halfIdx k L)) = true /\
      (forall t, 1 <= t -> t < halfIdx k L ->
        decide (halfLen L (k - 1) - 1 <= L t) = false) at hsp
  have hm_ge : 1 <= halfIdx k L := hsp.1
  have hm_le : halfIdx k L <= k - 1 := by omega
  have hle_m : halfLen L (k - 1) - 1 <= L (halfIdx k L) := of_decide_eq_true hsp.2.2.1
  have hgt_pred : L (halfIdx k L - 1) < halfLen L (k - 1) - 1 := by
    by_cases hm1 : halfIdx k L = 1
    . rw [hm1, d.L_zero (by omega)]
      have hh := halfLen_ge d (i := k - 1) (by omega)
      omega
    . have hfalse := hsp.2.2.2 (halfIdx k L - 1) (by omega) (by omega)
      have hnot : Not (halfLen L (k - 1) - 1 <= L (halfIdx k L - 1)) :=
        fun h => by rw [decide_eq_true h] at hfalse; cases hfalse
      omega
  exact And.intro hm_ge (And.intro hm_le (And.intro hgt_pred hle_m))

/-- Every letter `i < m - 1` appears at least 4 times in `prefixP w L (k - 1)`. -/
theorem korn_count_ge_four_low {k i : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hk : 3 <= k) (hi : i + 1 < halfIdx k L) :
    4 <= count i (prefixP w L (k - 1)) := by
  have hsp := halfIdx_spec d hk
  have hi1k : i + 1 < k := by omega
  have hle_H : L (i + 1) <= halfLen L (k - 1) - 1 := by
    by_cases heq : i + 1 = halfIdx k L - 1
    . rw [heq]; exact Nat.le_of_lt hsp.2.2.1
    . have hlt := d.L_strictMono (i + 1) (halfIdx k L - 1) (by omega) (by omega)
      omega
  have hc1 : 1 <= count i (prefixP w L i) := by
    have hm := prefixP_count_mod2 d (i := i) (by omega) i
    simp only [ite_true] at hm
    omega
  have hc2 : 1 <= count i (blockW w L (i + 1)) := by
    simpa using blockW_count_pred_ge_one d (i := i + 1) (Nat.succ_pos i) hi1k
  have hc_pref : 2 <= count i (prefixP w L (i + 1)) := by
    rw [prefixP_succ_eq d hi1k, count_append]
    omega
  have hc_half : 2 <= count i (w.take (halfLen L (k - 1) - 1)) :=
    Nat.le_trans hc_pref (count_take_mono i hle_H w)
  have hsq := count_first_half_square d (i := k - 1) (by omega) i
  have hne : Not (k - 1 = i) := by omega
  simp only [hne, ite_false] at hsq
  omega

/-- Every letter `m < i < k - 1` appears at least 4 times in `prefixP w L (k - 1)`. -/
theorem korn_count_ge_four_high {k i : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hk : 3 <= k) (hmi : halfIdx k L < i) (hik : i < k - 1) :
    4 <= count i (prefixP w L (k - 1)) := by
  have hsp := halfIdx_spec d hk
  have hle_im : L (halfIdx k L) <= L (i - 1) := by
    by_cases heq : halfIdx k L = i - 1
    . rw [heq]; exact Nat.le_refl _
    . exact Nat.le_of_lt (d.L_strictMono (halfIdx k L) (i - 1) (by omega) (by omega))
  have hle_H : halfLen L (k - 1) - 1 <= L (i - 1) := Nat.le_trans hsp.2.2.2 hle_im
  have hc_i : 1 <= count i (blockW w L i) :=
    blockW_count_self_ge_one d (i := i) (by omega) (by omega)
  have hc_i1 : 1 <= count i (blockW w L (i + 1)) := by
    simpa using blockW_count_pred_ge_one d (i := i + 1) (by omega) (by omega)
  have hpre : prefixP w L (i + 1) = prefixP w L (i - 1) ++ (blockW w L i ++ blockW w L (i + 1)) := by
    have h1 := prefixP_succ_eq d (i := i) (by omega)
    have h2 : prefixP w L i = prefixP w L (i - 1) ++ blockW w L i := by
      cases i with
      | zero => omega
      | succ i' => exact prefixP_succ_eq d (i := i') (by omega)
    rw [h1, h2, List.append_assoc]
  have hle_end : L (i + 1) <= L (k - 1) := by
    by_cases heq : i + 1 = k - 1
    . rw [heq]; exact Nat.le_refl _
    . exact Nat.le_of_lt (d.L_strictMono (i + 1) (k - 1) (by omega) (by omega))
  have hc_diff : 2 <= count i (prefixP w L (k - 1)) - count i (w.take (halfLen L (k - 1) - 1)) := by
    have hm1 := count_take_mono i hle_H w
    have hm2 := count_take_mono i hle_end w
    have hsum := congrArg (count i) hpre
    rw [count_append, count_append] at hsum
    simp only [prefixP] at hsum hm2 |-
    omega
  have hsq := count_first_half_square d (i := k - 1) (by omega) i
  have hne : Not (k - 1 = i) := by omega
  simp only [hne, ite_false] at hsq
  omega

/-- The letter `m - 1` appears at least 2 times in `prefixP w L (k - 1)`. -/
theorem korn_count_ge_two_m_pred {k : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hk : 3 <= k) :
    2 <= count (halfIdx k L - 1) (prefixP w L (k - 1)) := by
  have hsp := halfIdx_spec d hk
  have hc1 : 1 <= count (halfIdx k L - 1) (blockW w L (halfIdx k L)) :=
    blockW_count_pred_ge_one d hsp.1 (by omega)
  have hle : L (halfIdx k L) <= L (k - 1) := by
    by_cases heq : halfIdx k L = k - 1
    . rw [heq]; exact Nat.le_refl _
    . exact Nat.le_of_lt (d.L_strictMono (halfIdx k L) (k - 1) (by omega) (by omega))
  have hc_pos : 1 <= count (halfIdx k L - 1) (prefixP w L (k - 1)) := by
    have hpre : prefixP w L (halfIdx k L) =
        prefixP w L (halfIdx k L - 1) ++ blockW w L (halfIdx k L) := by
      cases hm : halfIdx k L with
      | zero => omega
      | succ m' => exact prefixP_succ_eq d (i := m') (by omega)
    have hcnt := congrArg (count (halfIdx k L - 1)) hpre
    rw [count_append] at hcnt
    have hmono := count_take_mono (halfIdx k L - 1) hle w
    simp only [prefixP] at hcnt hmono |-
    omega
  have hev := prefixP_count_mod2 d (i := k - 1) (by omega) (halfIdx k L - 1)
  have hne : Not (halfIdx k L - 1 = k - 1) := by omega
  simp only [hne, ite_false] at hev
  omega

/-- If `m < k - 1`, the letter `m` appears at least 2 times in `prefixP w L (k - 1)`. -/
theorem korn_count_ge_two_m {k : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hk : 3 <= k) (hmlt : halfIdx k L < k - 1) :
    2 <= count (halfIdx k L) (prefixP w L (k - 1)) := by
  have hsp := halfIdx_spec d hk
  have hc1 : 1 <= count (halfIdx k L) (blockW w L (halfIdx k L)) :=
    blockW_count_self_ge_one d hsp.1 (by omega)
  have hle : L (halfIdx k L) <= L (k - 1) :=
    Nat.le_of_lt (d.L_strictMono (halfIdx k L) (k - 1) hmlt (by omega))
  have hc_pos : 1 <= count (halfIdx k L) (prefixP w L (k - 1)) := by
    have hpre : prefixP w L (halfIdx k L) =
        prefixP w L (halfIdx k L - 1) ++ blockW w L (halfIdx k L) := by
      cases hm : halfIdx k L with
      | zero => omega
      | succ m' => exact prefixP_succ_eq d (i := m') (by omega)
    have hcnt := congrArg (count (halfIdx k L)) hpre
    rw [count_append] at hcnt
    have hmono := count_take_mono (halfIdx k L) hle w
    simp only [prefixP] at hcnt hmono |-
    omega
  have hev := prefixP_count_mod2 d (i := k - 1) (by omega) (halfIdx k L)
  have hne : Not (halfIdx k L = k - 1) := Nat.ne_of_lt hmlt
  simp only [hne, ite_false] at hev
  omega

/-- The letter `k - 1` appears at least once in `prefixP w L (k - 1)`. -/
theorem korn_count_ge_one_last {k : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hk : 1 <= k) : 1 <= count (k - 1) (prefixP w L (k - 1)) := by
  have hm := prefixP_count_mod2 d (i := k - 1) (by omega) (k - 1)
  simp only [ite_true] at hm
  omega

/-- Pointwise lower bound sum for `prefixP w L (k - 1)` when `k >= 3`:
    `L (k - 1) >= 4 * k - 7`. -/
theorem korn_prefix_length_ge {k : Nat} {w : List Nat} {L : Nat -> Nat}
    (d : IsLeftMaxDecomp k w L) (hk : 3 <= k) : 4 * k - 7 <= L (k - 1) := by
  have hsp := halfIdx_spec d hk
  let m := halfIdx k L
  let lb (i : Nat) : Nat :=
    if i = k - 1 then 1 else if i = m - 1 \/ i = m then 2 else 4
  have hle : forall i, i < k -> lb i <= count i (prefixP w L (k - 1)) := by
    intro i hi
    simp only [lb]
    by_cases hlast : i = k - 1
    . subst hlast; simp only [ite_true]; exact korn_count_ge_one_last d (by omega)
    . simp only [hlast, ite_false]
      by_cases hmid : i = m - 1 \/ i = m
      . simp only [hmid, ite_true]
        cases hmid with
        | inl h1 => rw [h1]; exact korn_count_ge_two_m_pred d hk
        | inr h2 => rw [h2]; exact korn_count_ge_two_m d hk (by omega)
      . simp only [hmid, ite_false]
        by_cases hlow : i + 1 < m
        . exact korn_count_ge_four_low d hk hlow
        . exact korn_count_ge_four_high d hk (by omega) (by omega)
  have hsum_le : sumRange k lb <= L (k - 1) := by
    have hlen := prefixP_length d (i := k - 1) (by omega)
    have hsum := sumRange_count_eq_length (wordOver_take (n := L (k - 1)) d.wordOver)
    change sumRange k (fun a => count a (prefixP w L (k - 1))) = (prefixP w L (k - 1)).length at hsum
    rw [<- hlen, <- hsum]
    exact sumRange_mono hle
  have hlb_ge : 4 * k - 7 <= sumRange k lb := by
    have h4 : sumRange k (fun _ => 4) = 4 * k := by rw [sumRange_const]; omega
    let defic (i : Nat) : Nat :=
      (if i = k - 1 then 3 else 0) + (if i = m - 1 then 2 else 0) + (if i = m then 2 else 0)
    have hpt : forall i, i < k -> 4 <= lb i + defic i := by
      intro i _
      simp only [lb, defic]
      by_cases h1 : i = k - 1
      . simp only [h1, ite_true]; omega
      . simp only [h1, ite_false]
        by_cases h2 : i = m - 1
        . simp only [h2, ite_true, true_or]; omega
        . simp only [h2, ite_false, false_or]
          by_cases h3 : i = m
          . simp only [h3, ite_true]; omega
          . simp only [h3, ite_false]; omega
    have hsum_pt := sumRange_mono hpt
    rw [h4, sumRange_add] at hsum_pt
    have hdef : sumRange k defic <= 7 := by
      simp only [defic]
      rw [sumRange_add, sumRange_add,
          sumRange_ite_eq_rev k (k - 1) 3 (by omega),
          sumRange_ite_eq_rev k (m - 1) 2 (by omega),
          sumRange_ite_eq_rev k m 2 (by omega)]
      omega
    omega
  omega

/-- Inline Korn lower bound: every left-maximal word over `Sigma_k` (`k >= 2`) has length
    at least `4 * k - 7` (Section 1 p. 2 & Section 3 pp. 5-6). -/
theorem korn_leftMaximal_lower_bound {k : Nat} {w : List Nat}
    (hk : 2 <= k) (h : IsLeftMaximal k w) : 4 * k - 7 <= w.length := by
  by_cases hk2 : k = 2
  . subst hk2; have := korn_lower_k2 h; omega
  . cases exists_leftMaxDecomp h with
    | intro f hf =>
      cases hf with
      | intro g hg =>
        cases hg with
        | intro L hL =>
            have h1 : 4 * k - 7 <= L (k - 1) := korn_prefix_length_ge hL.2 (by omega)
            have h2 : L (k - 1) <= (w.map f).length := hL.2.L_le_len (k - 1) (by omega)
            rw [List.length_map] at h2
            omega

/-- Subtraction-safe Korn lower bound for all `k >= 1`: `4 * k <= w.length + 7`. -/
theorem korn_leftMaximal_lower_bound_safe {k : Nat} {w : List Nat}
    (hk : 1 <= k) (h : IsLeftMaximal k w) : 4 * k <= w.length + 7 := by
  by_cases hk1 : k = 1
  . subst hk1; have := korn_lower_k1 h; omega
  . have := korn_leftMaximal_lower_bound (by omega) h
    omega

/-- Permutation-invariant Korn count corollary (used in Lemma 3.3 `m <= 3`): in any
    left-maximal word over `Sigma_k` (`k >= 3`), no 4 distinct letters can all occur `< 4` times. -/
theorem korn_at_most_three_lt_four {k : Nat} {w : List Nat}
    (hk : 3 <= k) (hlm : IsLeftMaximal k w)
    {a0 a1 a2 a3 : Nat}
    (h0 : a0 < k) (h1 : a1 < k) (h2 : a2 < k) (h3 : a3 < k)
    (d01 : Not (a0 = a1)) (d02 : Not (a0 = a2)) (d03 : Not (a0 = a3))
    (d12 : Not (a1 = a2)) (d13 : Not (a1 = a3)) (d23 : Not (a2 = a3))
    (c0 : count a0 w < 4) (c1 : count a1 w < 4)
    (c2 : count a2 w < 4) (c3 : count a3 w < 4) : False := by
  cases exists_leftMaxDecomp hlm with
  | intro f hf =>
    cases hf with
    | intro g hg =>
      cases hg with
      | intro L hL =>
          have hp := hL.1
          have d := hL.2
          let m := halfIdx k L
          have htr : forall a, a < k -> count a w < 4 ->
              f a = m - 1 \/ f a = m \/ f a = k - 1 := by
            intro a ha hca
            have hcm : count (f a) (w.map f) < 4 := by
              rw [count_map_permOn hp hlm.1 ha]; exact hca
            have hcp : count (f a) (prefixP (w.map f) L (k - 1)) < 4 :=
              Nat.lt_of_le_of_lt (count_take_le (f a) (L (k - 1)) (w.map f)) hcm
            by_cases hlast : f a = k - 1
            . exact Or.inr (Or.inr hlast)
            . by_cases hm0 : f a = m - 1
              . exact Or.inl hm0
              . by_cases hm1 : f a = m
                . exact Or.inr (Or.inl hm1)
                . exfalso
                  have hflt := hp.fwd_lt a ha
                  by_cases hlow : f a + 1 < m
                  . have := korn_count_ge_four_low d hk (i := f a) hlow; omega
                  . have := korn_count_ge_four_high d hk (i := f a) (by omega) (by omega); omega
          have hinj : forall x y, x < k -> y < k -> f x = f y -> x = y := fun x y hx hy heq => by
            have hinv := congrArg g heq
            rw [hp.left_inv x hx, hp.left_inv y hy] at hinv
            exact hinv
          have t0 := htr a0 h0 c0
          have t1 := htr a1 h1 c1
          have t2 := htr a2 h2 c2
          have t3 := htr a3 h3 c3
          rcases t0 with e0 | e0 | e0 <;> rcases t1 with e1 | e1 | e1 <;>
            rcases t2 with e2 | e2 | e2 <;> rcases t3 with e3 | e3 | e3
          all_goals first
            | exact d01 (hinj a0 a1 h0 h1 (e0.trans e1.symm))
            | exact d02 (hinj a0 a2 h0 h2 (e0.trans e2.symm))
            | exact d03 (hinj a0 a3 h0 h3 (e0.trans e3.symm))
            | exact d12 (hinj a1 a2 h1 h2 (e1.trans e2.symm))
            | exact d13 (hinj a1 a3 h1 h3 (e1.trans e3.symm))
            | exact d23 (hinj a2 a3 h2 h3 (e2.trans e3.symm))

/-- Every maximal word over `Sigma_3` has length at least `6`. -/
theorem maximal_lower_k3 {w : List Nat} (hm : IsMaximal 3 w) : 6 <= w.length := by
  by_cases hge : 6 <= w.length
  . exact hge
  . exfalso
    cases exists_leftMaxDecomp hm.1 with
    | intro f hf =>
      cases hf with
      | intro g hg =>
        cases hg with
        | intro L hL =>
            have hp := hL.1
            have d := hL.2
            let w' := w.map f
            have hm' : IsMaximal 3 w' := isMaximal_map_permOn hp hm
            have hlen_ge : 5 <= w'.length := by
              have := korn_leftMaximal_lower_bound (k := 3) (by omega) hm'.1
              omega
            have hlen_eq : w'.length = 5 := by
              have hlm : w'.length = w.length := List.length_map ..
              omega
            have hL2_ge : 5 <= L 2 := korn_prefix_length_ge d (by omega)
            have hL2_le : L 2 <= 5 := by rw [<- hlen_eq]; exact d.L_le_len 2 (by omega)
            have hL2 : L 2 = 5 := by omega
            have hL1_ge : 3 <= L 1 := L_ge_two_mul_add_one d (i := 1) (by omega)
            have hL1_lt : L 1 < 5 := by rw [<- hL2]; exact d.L_strictMono 1 2 (by omega) (by omega)
            have hL1_mod := L_mod2 d (i := 1) (by omega)
            have hL1 : L 1 = 3 := by omega
            have hpre2 : prefixP w' L 2 = w' := by
              simp only [prefixP, hL2, <- hlen_eq, List.take_length]
            have hc0 : 2 <= count 0 w' := by
              have h0 := prefixP_count_mod2 d (i := 2) (by omega) 0
              change count 0 (prefixP w' L 2) % 2 = _ at h0
              rw [hpre2] at h0
              have h0' : count 0 w' % 2 = 0 := by simpa using h0
              have hb0 := blockW_zero_eq d (by omega)
              have hc0pos : 1 <= count 0 w' := by
                have h1 : count 0 (blockW w' L 0) <= count 0 w' := count_take_le 0 (L 0) w'
                rw [hb0] at h1; simp only [count_singleton, ite_true] at h1; omega
              omega
            have hc1 : 2 <= count 1 w' := by
              have h1 := prefixP_count_mod2 d (i := 2) (by omega) 1
              change count 1 (prefixP w' L 2) % 2 = _ at h1
              rw [hpre2] at h1
              have h1' : count 1 w' % 2 = 0 := by simpa using h1
              have hb1 : 1 <= count 1 (blockW w' L 1) :=
                blockW_count_self_ge_one d (i := 1) (by omega) (by omega)
              have hc1pos : 1 <= count 1 w' := by
                have hp1 := prefixP_succ_eq d (i := 0) (by omega)
                have hcnt := congrArg (count 1) hp1
                rw [count_append] at hcnt
                have hle := count_take_le 1 (L 1) w'
                change count 1 (w'.take (L 1)) = count 1 (w'.take (L 0)) + count 1 (blockW w' L 1) at hcnt
                omega
              omega
            have hc2 : 1 <= count 2 w' := by
              rw [<- hpre2]; exact korn_count_ge_one_last d (by omega)
            have hsum := sumRange_count_eq_length hm'.1.1
            simp only [sumRange_succ, sumRange_zero, hlen_eq] at hsum
            have hc2_eq : count 2 w' = 1 := by omega
            have hc2_b2 : 1 <= count 2 (blockW w' L 2) :=
              blockW_count_self_ge_one d (i := 2) (by omega) (by omega)
            have hpre2_split := prefixP_succ_eq d (i := 1) (by omega)
            have hc2_pre1 : count 2 (w'.take 3) = 0 := by
              have hcnt := congrArg (count 2) hpre2_split
              rw [hpre2, count_append] at hcnt
              change count 2 w' = count 2 (w'.take (L 1)) + count 2 (blockW w' L 2) at hcnt
              rw [hL1] at hcnt
              omega
            cases exists_leftMaxDecomp ((isRightMaximal_iff_reverse 3 w').mp hm'.2) with
            | intro fr hfr =>
              cases hfr with
              | intro gr hgr =>
                cases hgr with
                | intro Lr hLr =>
                    have hpr := hLr.1
                    have dr := hLr.2
                    have hdr_len : (w'.reverse.map fr).length = 5 := by simp [hlen_eq]
                    have hdrL2_ge : 5 <= Lr 2 := korn_prefix_length_ge dr (by omega)
                    have hdrL2_le : Lr 2 <= 5 := by
                      rw [<- hdr_len]; exact dr.L_le_len 2 (by omega)
                    have hdrL2 : Lr 2 = 5 := by omega
                    have hsq_rev : IsAbelianSquare (gr 2 :: w'.reverse) := by
                      have hs := isAbelianSquare_map gr (dr.isSquare 2 (by omega))
                      have htake : (w'.reverse.map fr).take (Lr 2) = w'.reverse.map fr := by
                        rw [hdrL2, <- hdr_len, List.take_length]
                      rw [htake, List.map_cons, map_permOn_inv hpr (wordOver_reverse hm'.1.1)] at hs
                      exact hs
                    have hpar := ((isAbelianSquare_iff_take_drop (gr 2 :: w'.reverse)).mp hsq_rev).2 2
                    have hlen6 : (gr 2 :: w'.reverse).length / 2 = 3 := by simp [hlen_eq]
                    rw [hlen6] at hpar
                    have hdrop : (gr 2 :: w'.reverse).drop 3 = w'.reverse.drop 2 := rfl
                    have htake2 : (gr 2 :: w'.reverse).take 3 = gr 2 :: w'.reverse.take 2 := rfl
                    rw [hdrop, htake2] at hpar
                    have hrev_drop : w'.reverse.drop 2 = (w'.take 3).reverse := by
                      rw [List.drop_reverse, hlen_eq]
                    rw [hrev_drop, count_reverse, hc2_pre1] at hpar
                    have htot_rev := count_take_add_drop 2 2 w'.reverse
                    rw [hrev_drop, count_reverse, hc2_pre1, count_reverse, hc2_eq] at htot_rev
                    simp only [count_cons] at hpar
                    omega

/-- Exact minimal maximal abelian square-free length `l(1) = 1`. -/
theorem exact_min_len_k1 : IsMinMaximalASFLen 1 1 :=
  And.intro (zimin_upper_bound 1) (fun _ h => korn_lower_k1 h.1.1)

/-- Exact minimal maximal abelian square-free length `l(2) = 3`. -/
theorem exact_min_len_k2 : IsMinMaximalASFLen 2 3 :=
  And.intro (zimin_upper_bound 2) (fun _ h => korn_lower_k2 h.1.1)

/-- Exact minimal maximal abelian square-free length `l(3) = 6`. -/
theorem exact_min_len_k3 : IsMinMaximalASFLen 3 6 :=
  And.intro (Exists.intro optWord3 optWord3_maximalASF) (fun _ h => maximal_lower_k3 h.1)

end Bullock04
