/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Glen, Halldorsson, & Kitaev (DMTCS 2010) Module 1: Abelian Power Core, Normalization, & Theorems 1, 10

This module provides the pure standalone `Init` (zero-Mathlib, zero-black-box) foundations for
Amy Glen, Bjarni V. Halldorsson, and Sergey Kitaev, *"Crucial abelian k-power-free words"*,
*Discrete Mathematics and Theoretical Computer Science (DMTCS)*, Vol. 12:5, pp. 83-96 (2010),
`doi:10.46298/dmtcs.513`.

## Contents

1. **Words, Parikh Counts, and Permutation Equivalence (`WordOver`, `count`, `SameParikh`):**
   - Alphabet predicates `WordOver n` and `UsesAlphabet n` over `{1, ..., n}`.
   - Exact letter occurrence counts `count`, finite sums `sum0To`/`sum1To`, and exact length-sum
     identities `sum1To_count_eq_length`.
   - Parikh equivalence `SameParikh` proved equivalent to `List.Perm` (`sameParikh_iff_perm`),
     plus closure under `List.map` and `List.filter`.
2. **Factors, Prefixes, Suffixes, and Crossing Lemmas (`IsFactor`, `IsPrefix`, `IsSuffix`):**
   - Prefix and suffix totality (`prefix_total`, `suffix_total`) and monotonicity crossing lemmas
     (`prefix_le_of_count_lt`, `suffix_le_of_count_lt`, `no_prefix_crossing`, `no_suffix_crossing`).
3. **Abelian `k`-Powers and Crucial Words (`IsAbelianKPower`, `AbelianKPowerFree`, `IsCrucial`):**
   - Block-permutation definition of `IsAbelianKPower`, equivalence with `List.Perm`, divisibility
     of letter counts modulo `k`, and exact cube characterization `isAbelianCube_iff`.
   - `IsCrucial n k w`, equivalence with non-free right extensions (`isCrucial_iff_not_free_ext`),
     automatic full-alphabet coverage (`isCrucial_usesAlphabet`), and `IsMinimalCrucialLen`.
4. **Right-Cube-Crucial Normalization (`RightCubeCrucial`):**
   - Constructive suffix-length sorting and letter-renaming normalization plus tail-3 block
     extraction (`isCrucial_to_rightCubeCrucial`) transforming any crucial abelian `k`-power-free
     word (`k >= 3`) into a `RightCubeCrucial` word `S` with `S.length + 1 = 3 * B` and
     `k * B - 1 <= X.length`, unifying Theorems 8, 12, and Remark 1 without extra cube-freeness
     hypotheses.
5. **Generalized Zimin Words (`ziminWord`, Section 1):**
   - Exact length `k ^ n - 1` and crucial abelian `k`-power-freeness for all `n >= 1, k >= 2`.
6. **Exponential Upper Bounds (Theorems 1 and 10, Sections 2.1 and 3.1):**
   - Construction `expCrucialWord n k` of length `k * (k - 1) ^ (n - 1) - 1` for `k >= 3, n >= 1`,
     complete freeness proof (including explicit `1^k` run-length bound), and complete cruciality
     proof with exact spillover block slicing (`theorem10_exp_upper_bound`,
     `theorem1_cube_exp_upper_bound`).
-/

namespace GlenH10

/-! ### Section 1: Words, Parikh Counts, Sums, and Permutation Equivalence -/

/-- A word over the `n`-letter alphabet `{1, ..., n}` has all entries in `[1, n]`. -/
def WordOver (n : Nat) (w : List Nat) : Prop :=
  forall a, List.Mem a w -> 1 <= a /\ a <= n

/-- A word uses the full alphabet `{1, ..., n}` when it lies in `WordOver n` and contains every letter. -/
def UsesAlphabet (n : Nat) (w : List Nat) : Prop :=
  WordOver n w /\ forall a, 1 <= a -> a <= n -> List.Mem a w

/-- Count of occurrences of letter `x` in word `w`. -/
def count (x : Nat) : List Nat -> Nat
  | [] => 0
  | a :: w => (if a = x then 1 else 0) + count x w

/-- Count in the empty word is zero. -/
@[simp] theorem count_nil (x : Nat) : count x [] = 0 := rfl

/-- Count on a cons cell. -/
@[simp] theorem count_cons (x a : Nat) (w : List Nat) :
    count x (a :: w) = (if a = x then 1 else 0) + count x w := rfl

/-- Count of the head letter increases by one. -/
theorem count_cons_self (x : Nat) (w : List Nat) :
    count x (x :: w) = 1 + count x w := by simp

/-- Count of a letter distinct from the head is unchanged. -/
theorem count_cons_ne {x a : Nat} (h : Not (a = x)) (w : List Nat) :
    count x (a :: w) = count x w := by simp [h]

/-- Count distributes additively over concatenation. -/
@[simp] theorem count_append (x : Nat) (u v : List Nat) :
    count x (u ++ v) = count x u + count x v := by
  induction u with
  | nil => simp
  | cons a rest ih => simp [ih]; omega

/-- Count in a singleton word. -/
@[simp] theorem count_singleton (x a : Nat) :
    count x [a] = if a = x then 1 else 0 := by simp

/-- Replicating `m + n` copies equals concatenating `m` copies and `n` copies. -/
theorem replicate_add (m n a : Nat) :
    List.replicate (m + n) a = List.replicate m a ++ List.replicate n a := by
  induction m with
  | zero => simp
  | succ r ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih]; rfl

/-- Count in a repeated letter word. -/
@[simp] theorem count_replicate (x c a : Nat) :
    count x (List.replicate c a) = if a = x then c else 0 := by
  induction c with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, ih]; split <;> omega

/-- Positive count is equivalent to list membership. -/
theorem count_pos_iff_mem (x : Nat) (w : List Nat) :
    0 < count x w <-> List.Mem x w := by
  induction w with
  | nil => exact Iff.intro (fun h => by simp at h) (fun h => by cases h)
  | cons a rest ih =>
    constructor
    . intro h
      by_cases hax : a = x
      . subst hax; exact List.Mem.head rest
      . simp [hax] at h; exact List.Mem.tail a (ih.mp h)
    . intro h
      cases h with
      | head _ => simp only [count_cons, ite_true]; omega
      | tail _ hm => have hp := ih.mpr hm; simp only [count_cons]; omega

/-- Zero count is equivalent to non-membership. -/
theorem count_eq_zero_iff_not_mem (x : Nat) (w : List Nat) :
    count x w = 0 <-> Not (List.Mem x w) := by
  constructor
  . intro hz hm; have hp := (count_pos_iff_mem x w).mpr hm; omega
  . intro hnm
    cases hc : count x w with
    | zero => rfl
    | succ m => exact absurd ((count_pos_iff_mem x w).mp (by omega)) hnm

/-- Count of any letter is bounded by word length. -/
theorem count_le_length (x : Nat) (w : List Nat) : count x w <= w.length := by
  induction w with
  | nil => simp
  | cons a rest ih => simp only [count_cons, List.length_cons]; split <;> omega

/-- Count after filtering out a specific letter `c`. -/
theorem count_filter_ne (c x : Nat) (w : List Nat) :
    count x (w.filter (fun a => a != c)) = if x = c then 0 else count x w := by
  induction w with
  | nil => split <;> rfl
  | cons a rest ih =>
    by_cases hac : a = c
    . subst hac
      have hbf : (a != a) = false := by simp
      rw [List.filter_cons, hbf]
      simp only [Bool.false_eq_true, ite_false, ih]
      by_cases hxa : x = a
      . subst hxa; simp
      . have hax : Not (a = x) := fun h => hxa h.symm; simp [hxa, hax]
    . have hbt : (a != c) = true := bne_iff_ne.mpr hac
      rw [List.filter_cons, hbt]
      simp only [ite_true, count_cons, ih]
      by_cases hxc : x = c
      . subst hxc; simp [hac]
      . simp [hxc]

/-- Filtering out `c` from `List.replicate m c` produces the empty list. -/
theorem filter_ne_replicate_self (m c : Nat) :
    (List.replicate m c).filter (fun a => a != c) = [] := by
  induction m with
  | zero => rfl
  | succ r ih =>
    rw [List.replicate_succ, List.filter_cons]
    have hbf : (c != c) = false := by simp
    rw [hbf]
    simp [ih]

/-- Count after mapping by an injective function. -/
theorem count_map_of_inj {f : Nat -> Nat} (hinj : forall a b, f a = f b -> a = b)
    (x : Nat) (w : List Nat) :
    count (f x) (w.map f) = count x w := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons, count_cons, ih]
    by_cases hax : a = x
    . subst hax; simp
    . have hfa : Not (f a = f x) := fun h => hax (hinj a x h); simp [hax, hfa]

/-- Count of `x + 1` after incrementing all letters by `1`. -/
theorem count_map_succ (x : Nat) (w : List Nat) :
    count (x + 1) (w.map (fun a => a + 1)) = count x w :=
  count_map_of_inj (fun _ _ h => Nat.succ.inj h) x w

/-- Count in a flattened list when every block has the same count `c`. -/
theorem count_flatten_const (x c : Nat) (blocks : List (List Nat))
    (h : forall b, List.Mem b blocks -> count x b = c) :
    count x blocks.flatten = blocks.length * c := by
  induction blocks with
  | nil => simp
  | cons b rest ih =>
    simp only [List.flatten_cons, count_append, List.length_cons]
    rw [h b (List.Mem.head rest), ih (fun b' hb' => h b' (List.Mem.tail b hb'))]
    rw [Nat.succ_mul, Nat.add_comm]

/-- Length of a flattened list when every block has the same length `L`. -/
theorem length_flatten_const (L : Nat) (blocks : List (List Nat))
    (h : forall b, List.Mem b blocks -> b.length = L) :
    blocks.flatten.length = blocks.length * L := by
  induction blocks with
  | nil => simp
  | cons b rest ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    rw [h b (List.Mem.head rest), ih (fun b' hb' => h b' (List.Mem.tail b hb'))]
    rw [Nat.succ_mul, Nat.add_comm]

/-- Sum `f 0 + f 1 + ... + f m`. -/
def sum0To : Nat -> (Nat -> Nat) -> Nat
  | 0, f => f 0
  | m + 1, f => sum0To m f + f (m + 1)

/-- Sum `f 1 + f 2 + ... + f n` (equals `0` when `n = 0`). -/
def sum1To : Nat -> (Nat -> Nat) -> Nat
  | 0, _ => 0
  | m + 1, f => sum1To m f + f (m + 1)

/-- Relation between `sum0To` and `sum1To`. -/
theorem sum0To_eq_add_sum1To (n : Nat) (f : Nat -> Nat) :
    sum0To n f = f 0 + sum1To n f := by
  induction n with
  | zero => simp [sum0To, sum1To]
  | succ m ih => simp only [sum0To, sum1To, ih]; omega

/-- Pointwise equality implies equal `sum0To`. -/
theorem sum0To_congr (n : Nat) {f g : Nat -> Nat} (h : forall i, i <= n -> f i = g i) :
    sum0To n f = sum0To n g := by
  induction n with
  | zero => exact h 0 (Nat.le_refl 0)
  | succ m ih =>
    simp only [sum0To]
    rw [ih (fun i hi => h i (Nat.le_succ_of_le hi)), h (m + 1) (Nat.le_refl (m + 1))]

/-- Pointwise equality on `[1, n]` implies equal `sum1To`. -/
theorem sum1To_congr (n : Nat) {f g : Nat -> Nat}
    (h : forall i, 1 <= i -> i <= n -> f i = g i) :
    sum1To n f = sum1To n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sum1To]
    rw [ih (fun i hi1 him => h i hi1 (Nat.le_succ_of_le him))]
    rw [h (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) (Nat.le_refl (m + 1))]

/-- Pointwise inequality on `[1, n]` implies `sum1To` inequality. -/
theorem sum1To_le_sum1To (n : Nat) {f g : Nat -> Nat}
    (h : forall i, 1 <= i -> i <= n -> f i <= g i) :
    sum1To n f <= sum1To n g := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    simp only [sum1To]
    have h1 := ih (fun i hi1 him => h i hi1 (Nat.le_succ_of_le him))
    have h2 := h (m + 1) (Nat.succ_le_succ (Nat.zero_le m)) (Nat.le_refl (m + 1))
    omega

/-- Additivity of `sum1To` in the summand. -/
theorem sum1To_add (n : Nat) (f g : Nat -> Nat) :
    sum1To n (fun i => f i + g i) = sum1To n f + sum1To n g := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sum1To, ih]; omega

/-- `sum1To` of a constant function `c` is `n * c`. -/
theorem sum1To_const (n c : Nat) : sum1To n (fun _ => c) = n * c := by
  induction n with
  | zero => simp [sum1To]
  | succ m ih => simp only [sum1To, ih, Nat.succ_mul]

/-- Maximum element of a list (or `0` for the empty list). -/
def maxElem : List Nat -> Nat
  | [] => 0
  | a :: rest => Nat.max a (maxElem rest)

/-- Every element of `w` is at most `maxElem w`. -/
theorem le_maxElem {a : Nat} {w : List Nat} (h : List.Mem a w) : a <= maxElem w := by
  induction h with
  | head rest => exact Nat.le_max_left a (maxElem rest)
  | tail b _ ih => exact Nat.le_trans ih (Nat.le_max_right b _)

private theorem sum0To_zero (M : Nat) : sum0To M (fun _ => 0) = 0 := by
  induction M with
  | zero => rfl
  | succ m ih => simp [sum0To, ih]

private theorem sum0To_add (M : Nat) (f g : Nat -> Nat) :
    sum0To M (fun x => f x + g x) = sum0To M f + sum0To M g := by
  induction M with
  | zero => rfl
  | succ m ih => simp only [sum0To, ih]; omega

private theorem sum0To_ite_eq (M a : Nat) (ha : a <= M) :
    sum0To M (fun x => if a = x then 1 else 0) = 1 := by
  induction M with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    rfl
  | succ m ih =>
    simp only [sum0To]
    by_cases ham : a = m + 1
    . subst ham
      have hz : sum0To m (fun x => if m + 1 = x then 1 else 0) = 0 := by
        rw [sum0To_congr m (g := fun _ => 0) (fun i hi => by
          have hne : Not (m + 1 = i) := by omega
          simp [hne])]
        exact sum0To_zero m
      simp [hz]
    . rw [ih (by omega)]; simp [ham]

/-- Summing `count x w` over `0 <= x <= M` equals `w.length` when all letters are `<= M`. -/
theorem sum0To_count_eq_length (M : Nat) (w : List Nat)
    (hb : forall a, List.Mem a w -> a <= M) :
    sum0To M (fun x => count x w) = w.length := by
  induction w with
  | nil => simp only [count_nil, List.length_nil]; exact sum0To_zero M
  | cons a rest ih =>
    simp only [count_cons, List.length_cons]
    rw [sum0To_add, sum0To_ite_eq M a (hb a (List.Mem.head rest)),
      ih (fun b hm => hb b (List.Mem.tail a hm))]
    omega

/-- Summing `count x w` over `1 <= x <= n` equals `w.length` for any word over `{1, ..., n}`. -/
theorem sum1To_count_eq_length (n : Nat) (w : List Nat) (hw : WordOver n w) :
    sum1To n (fun x => count x w) = w.length := by
  have h0 : count 0 w = 0 :=
    (count_eq_zero_iff_not_mem 0 w).mpr (fun hm => by have := (hw 0 hm).1; omega)
  have hsum := sum0To_count_eq_length n w (fun a hm => (hw a hm).2)
  rw [sum0To_eq_add_sum1To, h0] at hsum
  omega

/-- Two words have the same Parikh vector when every letter occurs equally often in both. -/
def SameParikh (u v : List Nat) : Prop :=
  forall x, count x u = count x v

/-- Reflexivity of `SameParikh`. -/
theorem SameParikh.refl (u : List Nat) : SameParikh u u := fun _ => rfl

/-- Symmetry of `SameParikh`. -/
theorem SameParikh.symm {u v : List Nat} (h : SameParikh u v) : SameParikh v u :=
  fun x => (h x).symm

/-- Transitivity of `SameParikh`. -/
theorem SameParikh.trans {u v w : List Nat} (h1 : SameParikh u v) (h2 : SameParikh v w) :
    SameParikh u w :=
  fun x => Eq.trans (h1 x) (h2 x)

/-- `SameParikh` is preserved by concatenation. -/
theorem SameParikh.append {u1 v1 u2 v2 : List Nat}
    (h1 : SameParikh u1 v1) (h2 : SameParikh u2 v2) :
    SameParikh (u1 ++ u2) (v1 ++ v2) := fun x => by simp [h1 x, h2 x]

/-- Words with identical Parikh vectors have equal length. -/
theorem SameParikh.length_eq {u v : List Nat} (h : SameParikh u v) : u.length = v.length := by
  let M := Nat.max (maxElem u) (maxElem v)
  have hu := sum0To_count_eq_length M u
    (fun a ha => Nat.le_trans (le_maxElem ha) (Nat.le_max_left _ _))
  have hv := sum0To_count_eq_length M v
    (fun a ha => Nat.le_trans (le_maxElem ha) (Nat.le_max_right _ _))
  rw [<- hu, <- hv]
  exact sum0To_congr M (fun i _ => h i)

/-- Every permutation preserves Parikh counts. -/
theorem perm_implies_sameParikh {u v : List Nat} (h : List.Perm u v) : SameParikh u v := by
  induction h with
  | nil => exact SameParikh.refl []
  | cons a _ ih => intro x; simp [ih x]
  | swap a b rest => intro x; simp only [count_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem mem_split_nat {a : Nat} {v : List Nat} (hm : List.Mem a v) :
    exists v1 v2, v = v1 ++ a :: v2 := by
  induction hm with
  | head rest => exact Exists.intro [] (Exists.intro rest rfl)
  | tail b _ ih =>
    cases ih with
    | intro v1 h =>
      cases h with
      | intro v2 hv => exact Exists.intro (b :: v1) (Exists.intro v2 (by rw [hv]; rfl))

/-- Identical Parikh counts imply `List.Perm` (bijective equivalence with permutations). -/
theorem sameParikh_implies_perm {u v : List Nat} (h : SameParikh u v) : List.Perm u v := by
  induction u generalizing v with
  | nil =>
    have hlen : v.length = 0 := h.length_eq.symm
    cases v with
    | nil => exact List.Perm.nil
    | cons _ _ => simp at hlen
  | cons a rest ih =>
    have hpos : 0 < count a v := by rw [<- h a]; simp only [count_cons, ite_true]; omega
    cases mem_split_nat ((count_pos_iff_mem a v).mp hpos) with
    | intro v1 hv1 =>
      cases hv1 with
      | intro v2 hv =>
        subst hv
        have hsp : SameParikh rest (v1 ++ v2) := fun x => by
          have hx := h x
          simp only [count_cons, count_append] at hx |-
          omega
        exact (List.Perm.cons a (ih hsp)).trans List.perm_middle.symm

/-- Parikh equivalence is equivalent to being a permutation (`List.Perm`). -/
theorem sameParikh_iff_perm (u v : List Nat) : SameParikh u v <-> List.Perm u v :=
  Iff.intro sameParikh_implies_perm perm_implies_sameParikh

/-- `SameParikh` is preserved by any letter mapping `f`. -/
theorem SameParikh.map (f : Nat -> Nat) {u v : List Nat} (h : SameParikh u v) :
    SameParikh (u.map f) (v.map f) :=
  perm_implies_sameParikh ((sameParikh_implies_perm h).map f)

/-- `SameParikh` is preserved by any predicate filter `p`. -/
theorem SameParikh.filter (p : Nat -> Bool) {u v : List Nat} (h : SameParikh u v) :
    SameParikh (u.filter p) (v.filter p) :=
  perm_implies_sameParikh ((sameParikh_implies_perm h).filter p)

/-! ### Section 2: Factors, Prefixes, Suffixes, and Crossing Lemmas -/

/-- `p` is a contiguous factor (subword) of `w`. -/
def IsFactor (p w : List Nat) : Prop :=
  exists pre suf, pre ++ p ++ suf = w

/-- `p` is a prefix of `w`. -/
def IsPrefix (p w : List Nat) : Prop :=
  exists suf, p ++ suf = w

/-- `s` is a suffix of `w`. -/
def IsSuffix (s w : List Nat) : Prop :=
  exists pre, pre ++ s = w

/-- A prefix is a factor. -/
theorem isFactor_of_isPrefix {p w : List Nat} (h : IsPrefix p w) : IsFactor p w := by
  cases h with | intro suf hs => exact Exists.intro [] (Exists.intro suf (by simpa using hs))

/-- A suffix is a factor. -/
theorem isFactor_of_isSuffix {s w : List Nat} (h : IsSuffix s w) : IsFactor s w := by
  cases h with | intro pre hp => exact Exists.intro pre (Exists.intro [] (by simpa using hp))

/-- Transitivity of `IsFactor`. -/
theorem isFactor_trans {p q w : List Nat} (h1 : IsFactor p q) (h2 : IsFactor q w) :
    IsFactor p w := by
  cases h1 with
  | intro pre1 h1 =>
    cases h1 with
    | intro suf1 hq =>
      cases h2 with
      | intro pre2 h2 =>
        cases h2 with
        | intro suf2 hw =>
          subst hq; subst hw
          exact Exists.intro (pre2 ++ pre1) (Exists.intro (suf1 ++ suf2) (by simp [List.append_assoc]))

/-- Transitivity of `IsSuffix`. -/
theorem isSuffix_trans {s t w : List Nat} (h1 : IsSuffix s t) (h2 : IsSuffix t w) :
    IsSuffix s w := by
  cases h1 with
  | intro pre1 ht =>
    cases h2 with
    | intro pre2 hw =>
      subst ht; subst hw
      exact Exists.intro (pre2 ++ pre1) (by simp [List.append_assoc])

/-- Letter counts are monotone under `IsFactor`. -/
theorem count_le_of_isFactor {p w : List Nat} (h : IsFactor p w) (x : Nat) :
    count x p <= count x w := by
  cases h with
  | intro pre h =>
    cases h with
    | intro suf hw => subst hw; simp only [count_append]; omega

/-- Letter counts are monotone under `IsPrefix`. -/
theorem count_le_of_isPrefix {p w : List Nat} (h : IsPrefix p w) (x : Nat) :
    count x p <= count x w :=
  count_le_of_isFactor (isFactor_of_isPrefix h) x

/-- Letter counts are monotone under `IsSuffix`. -/
theorem count_le_of_isSuffix {s w : List Nat} (h : IsSuffix s w) (x : Nat) :
    count x s <= count x w :=
  count_le_of_isFactor (isFactor_of_isSuffix h) x

/-- `WordOver n` is inherited by any factor. -/
theorem wordOver_of_isFactor {n : Nat} {p w : List Nat}
    (hw : WordOver n w) (hf : IsFactor p w) : WordOver n p := by
  intro a hm
  have hpos := (count_pos_iff_mem a p).mpr hm
  have hle := count_le_of_isFactor hf a
  exact hw a ((count_pos_iff_mem a w).mp (by omega))

/-- `WordOver n` is inherited by any suffix. -/
theorem wordOver_of_isSuffix {n : Nat} {s w : List Nat}
    (hw : WordOver n w) (hs : IsSuffix s w) : WordOver n s :=
  wordOver_of_isFactor hw (isFactor_of_isSuffix hs)

/-- `IsFactor` is preserved by `List.map`. -/
theorem isFactor_map (f : Nat -> Nat) {p w : List Nat} (h : IsFactor p w) :
    IsFactor (p.map f) (w.map f) := by
  cases h with
  | intro pre h =>
    cases h with
    | intro suf hw =>
      subst hw; exact Exists.intro (pre.map f) (Exists.intro (suf.map f) (by simp))

/-- `IsFactor` is preserved by `List.filter`. -/
theorem isFactor_filter (q : Nat -> Bool) {p w : List Nat} (h : IsFactor p w) :
    IsFactor (p.filter q) (w.filter q) := by
  cases h with
  | intro pre h =>
    cases h with
    | intro suf hw =>
      subst hw; exact Exists.intro (pre.filter q) (Exists.intro (suf.filter q) (by simp))

/-- `IsSuffix` is preserved by `List.map`. -/
theorem isSuffix_map (f : Nat -> Nat) {s w : List Nat} (h : IsSuffix s w) :
    IsSuffix (s.map f) (w.map f) := by
  cases h with | intro pre hw => subst hw; exact Exists.intro (pre.map f) (by simp)

/-- Among two prefixes of the same word, the shorter is a prefix of the longer. -/
theorem isPrefix_of_length_le {p1 p2 w : List Nat}
    (h1 : IsPrefix p1 w) (h2 : IsPrefix p2 w) (hlen : p1.length <= p2.length) :
    IsPrefix p1 p2 := by
  cases h1 with
  | intro suf1 hw1 =>
    cases h2 with
    | intro suf2 hw2 =>
      have heq : p1 ++ suf1 = p2 ++ suf2 := hw1.trans hw2.symm
      have htake := congrArg (List.take p2.length) heq
      rw [List.take_left, List.take_append, List.take_of_length_le hlen] at htake
      exact Exists.intro (suf1.take (p2.length - p1.length)) htake

/-- Two prefixes of the same word are comparable under `IsPrefix`. -/
theorem prefix_total {p1 p2 w : List Nat}
    (h1 : IsPrefix p1 w) (h2 : IsPrefix p2 w) :
    IsPrefix p1 p2 \/ IsPrefix p2 p1 := by
  by_cases hlen : p1.length <= p2.length
  . exact Or.inl (isPrefix_of_length_le h1 h2 hlen)
  . exact Or.inr (isPrefix_of_length_le h2 h1 (by omega))

/-- Among two suffixes of the same word, the shorter is a suffix of the longer. -/
theorem isSuffix_of_length_le {s1 s2 w : List Nat}
    (h1 : IsSuffix s1 w) (h2 : IsSuffix s2 w) (hlen : s1.length <= s2.length) :
    IsSuffix s1 s2 := by
  cases h1 with
  | intro pre1 hw1 =>
    cases h2 with
    | intro pre2 hw2 =>
      have heq : pre1 ++ s1 = pre2 ++ s2 := hw1.trans hw2.symm
      have hprelen : pre2.length <= pre1.length := by
        have hlen1 := congrArg List.length hw1
        have hlen2 := congrArg List.length hw2
        simp only [List.length_append] at hlen1 hlen2
        omega
      have hdrop := congrArg (List.drop pre2.length) heq
      rw [List.drop_left, List.drop_append] at hdrop
      have hzero : pre2.length - pre1.length = 0 := by omega
      rw [hzero, List.drop_zero] at hdrop
      exact Exists.intro (pre1.drop pre2.length) hdrop

/-- Two suffixes of equal length of the same word are equal. -/
theorem eq_of_isSuffix_of_length_eq {s1 s2 w : List Nat}
    (h1 : IsSuffix s1 w) (h2 : IsSuffix s2 w) (hlen : s1.length = s2.length) :
    s1 = s2 := by
  cases isSuffix_of_length_le h1 h2 (by omega) with
  | intro pre hpre =>
    have hlenp := congrArg List.length hpre
    simp only [List.length_append] at hlenp
    have hpz : pre = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hpz
    simpa using hpre

/-- Two suffixes of the same word are comparable under `IsSuffix`. -/
theorem suffix_total {s1 s2 w : List Nat}
    (h1 : IsSuffix s1 w) (h2 : IsSuffix s2 w) :
    IsSuffix s1 s2 \/ IsSuffix s2 s1 := by
  by_cases hlen : s1.length <= s2.length
  . exact Or.inl (isSuffix_of_length_le h1 h2 hlen)
  . exact Or.inr (isSuffix_of_length_le h2 h1 (by omega))

/-- Prefix Crossing Lemma: if two prefixes of `w` satisfy `count x p1 < count x p2`, then `p1` is a prefix of `p2`. -/
theorem prefix_le_of_count_lt {p1 p2 w : List Nat} {x : Nat}
    (h1 : IsPrefix p1 w) (h2 : IsPrefix p2 w) (hlt : count x p1 < count x p2) :
    IsPrefix p1 p2 := by
  cases prefix_total h1 h2 with
  | inl hle => exact hle
  | inr hge => have := count_le_of_isPrefix hge x; omega

/-- Prefix Crossing impossibility: two prefixes of `w` cannot invert letter counts across `x` and `y`. -/
theorem no_prefix_crossing {p1 p2 w : List Nat} {x y : Nat}
    (h1 : IsPrefix p1 w) (h2 : IsPrefix p2 w)
    (hx : count x p1 < count x p2) (hy : count y p2 < count y p1) : False := by
  have hle := count_le_of_isPrefix (prefix_le_of_count_lt h1 h2 hx) y
  omega

/-- Suffix Crossing Lemma: if two suffixes of `w` satisfy `count x s1 < count x s2`, then `s1` is a suffix of `s2`. -/
theorem suffix_le_of_count_lt {s1 s2 w : List Nat} {x : Nat}
    (h1 : IsSuffix s1 w) (h2 : IsSuffix s2 w) (hlt : count x s1 < count x s2) :
    IsSuffix s1 s2 := by
  cases suffix_total h1 h2 with
  | inl hle => exact hle
  | inr hge => have := count_le_of_isSuffix hge x; omega

/-- Suffix Crossing impossibility: two suffixes of `w` cannot invert letter counts across `x` and `y`. -/
theorem no_suffix_crossing {s1 s2 w : List Nat} {x y : Nat}
    (h1 : IsSuffix s1 w) (h2 : IsSuffix s2 w)
    (hx : count x s1 < count x s2) (hy : count y s2 < count y s1) : False := by
  have hle := count_le_of_isSuffix (suffix_le_of_count_lt h1 h2 hx) y
  omega

/-! ### Section 3: Abelian `k`-Powers and Crucial Words -/

/-- A word `w` is an abelian `k`-th power if it splits into `k` nonempty blocks with identical Parikh vectors. -/
def IsAbelianKPower (k : Nat) (w : List Nat) : Prop :=
  exists (blocks : List (List Nat)) (b0 : List Nat),
    blocks.length = k /\
    0 < b0.length /\
    (forall b, List.Mem b blocks -> SameParikh b b0) /\
    blocks.flatten = w

/-- Equivalence between `IsAbelianKPower` and the permutation-based block definition. -/
theorem isAbelianKPower_iff_perm (k : Nat) (w : List Nat) :
    IsAbelianKPower k w <->
      exists (blocks : List (List Nat)) (b0 : List Nat),
        blocks.length = k /\
        0 < b0.length /\
        (forall b, List.Mem b blocks -> List.Perm b b0) /\
        blocks.flatten = w := by
  constructor
  . intro h
    cases h with
    | intro blocks h =>
      cases h with
      | intro b0 h =>
        exact Exists.intro blocks (Exists.intro b0 (And.intro h.1 (And.intro h.2.1
          (And.intro (fun b hb => sameParikh_implies_perm (h.2.2.1 b hb)) h.2.2.2))))
  . intro h
    cases h with
    | intro blocks h =>
      cases h with
      | intro b0 h =>
        exact Exists.intro blocks (Exists.intro b0 (And.intro h.1 (And.intro h.2.1
          (And.intro (fun b hb => perm_implies_sameParikh (h.2.2.1 b hb)) h.2.2.2))))

/-- Explicit three-block characterization of abelian cubes (`k = 3`). -/
theorem isAbelianCube_iff (w : List Nat) :
    IsAbelianKPower 3 w <->
      exists u1 u2 u3 : List Nat,
        0 < u1.length /\ SameParikh u2 u1 /\ SameParikh u3 u1 /\ u1 ++ u2 ++ u3 = w := by
  constructor
  . intro h
    cases h with
    | intro blocks h =>
      cases h with
      | intro b0 h =>
        let .intro hlen (.intro hpos (.intro hsp hflat)) := h
        match blocks, hlen, hsp, hflat with
        | [u1, u2, u3], _, hsp, hflat =>
          have h1 : SameParikh u1 b0 := hsp u1 (List.Mem.head _)
          have h2 : SameParikh u2 b0 := hsp u2 (List.Mem.tail _ (List.Mem.head _))
          have h3 : SameParikh u3 b0 := hsp u3 (List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _)))
          refine Exists.intro u1 (Exists.intro u2 (Exists.intro u3 (And.intro ?_
            (And.intro (h2.trans h1.symm) (And.intro (h3.trans h1.symm) ?_)))))
          . rw [h1.length_eq]; exact hpos
          . simpa [List.append_assoc] using hflat
  . intro h
    cases h with
    | intro u1 h =>
      cases h with
      | intro u2 h =>
        cases h with
        | intro u3 h =>
          let .intro hpos (.intro h2 (.intro h3 hflat)) := h
          refine Exists.intro [u1, u2, u3] (Exists.intro u1 (And.intro rfl (And.intro hpos
            (And.intro ?_ ?_))))
          . intro b hb
            cases hb with
            | head => exact SameParikh.refl u1
            | tail _ hb =>
              cases hb with
              | head => exact h2
              | tail _ hb =>
                cases hb with
                | head => exact h3
                | tail _ hb => cases hb
          . simpa [List.append_assoc] using hflat

/-- Every abelian `k`-power has block length `B > 0` with `w.length = k * B` and all counts multiples of `k`. -/
theorem isAbelianKPower_counts {k : Nat} {w : List Nat} (h : IsAbelianKPower k w) :
    exists b0 : List Nat,
      0 < b0.length /\ w.length = k * b0.length /\ forall x, count x w = k * count x b0 := by
  cases h with
  | intro blocks h =>
    cases h with
    | intro b0 h =>
      let .intro hlen (.intro hpos (.intro hsp hflat)) := h
      subst hflat
      refine Exists.intro b0 (And.intro hpos (And.intro ?_ ?_))
      . rw [length_flatten_const b0.length blocks (fun b hb => (hsp b hb).length_eq), hlen]
      . intro x
        rw [count_flatten_const x (count x b0) blocks (fun b hb => hsp b hb x), hlen]

/-- Every letter count in an abelian `k`-power is divisible by `k`. -/
theorem isAbelianKPower_count_mod {k : Nat} {w : List Nat} (h : IsAbelianKPower k w) (x : Nat) :
    count x w % k = 0 := by
  cases isAbelianKPower_counts h with
  | intro b0 hb => rw [hb.2.2 x]; exact Nat.mul_mod_right k (count x b0)

/-- Every abelian `k`-power has length at least `k`. -/
theorem isAbelianKPower_length_ge {k : Nat} {w : List Nat} (h : IsAbelianKPower k w) :
    k <= w.length := by
  cases isAbelianKPower_counts h with
  | intro b0 hb => rw [hb.2.1]; exact Nat.le_mul_of_pos_right k hb.1

/-- Any `k`-fold repetition of a single letter is an abelian `k`-power. -/
theorem isAbelianKPower_replicate (k a : Nat) :
    IsAbelianKPower k (List.replicate k a) := by
  refine Exists.intro (List.replicate k [a]) (Exists.intro [a]
    (And.intro List.length_replicate (And.intro (by simp) (And.intro ?_ ?_))))
  . intro b hb; rw [List.eq_of_mem_replicate hb]; exact SameParikh.refl [a]
  . induction k with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ, ih]

/-- Any `k`-fold repetition of a nonempty block `u` is an abelian `k`-power. -/
theorem isAbelianKPower_replicate_block {k : Nat} {u : List Nat} (hpos : 0 < u.length) :
    IsAbelianKPower k (List.replicate k u).flatten := by
  refine Exists.intro (List.replicate k u) (Exists.intro u
    (And.intro List.length_replicate (And.intro hpos (And.intro ?_ rfl))))
  intro b hb
  rw [List.eq_of_mem_replicate hb]
  exact SameParikh.refl u

/-- Mapping letters preserves `IsAbelianKPower`. -/
theorem isAbelianKPower_map (f : Nat -> Nat) {k : Nat} {w : List Nat}
    (h : IsAbelianKPower k w) : IsAbelianKPower k (w.map f) := by
  cases h with
  | intro blocks h =>
    cases h with
    | intro b0 h =>
      let .intro hlen (.intro hpos (.intro hsp hflat)) := h
      subst hflat
      refine Exists.intro (blocks.map (List.map f)) (Exists.intro (b0.map f)
        (And.intro (by simp [hlen]) (And.intro (by simp [hpos]) (And.intro ?_ ?_))))
      . intro b hb
        cases List.mem_map.mp hb with
        | intro b' hb' => rw [<- hb'.2]; exact (hsp b' hb'.1).map f
      . induction blocks with
        | nil => rfl
        | cons b rest ih => simp

/-- Filtering preserves `IsAbelianKPower` whenever the filtered word remains nonempty. -/
theorem isAbelianKPower_filter (q : Nat -> Bool) {k : Nat} {w : List Nat}
    (h : IsAbelianKPower k w) (hne : 0 < (w.filter q).length) :
    IsAbelianKPower k (w.filter q) := by
  cases h with
  | intro blocks h =>
    cases h with
    | intro b0 h =>
      let .intro hlen (.intro _ (.intro hsp hflat)) := h
      subst hflat
      have hflatq : (blocks.map (List.filter q)).flatten = blocks.flatten.filter q := by
        induction blocks with
        | nil => rfl
        | cons b rest ih => simp
      have hb0_pos : 0 < (b0.filter q).length := by
        cases hlen0 : (b0.filter q).length with
        | succ _ => exact Nat.succ_pos _
        | zero =>
          exfalso
          have hfl0 : (blocks.map (List.filter q)).flatten.length = 0 := by
            rw [length_flatten_const 0 (blocks.map (List.filter q))]
            . simp
            . intro b hb
              cases List.mem_map.mp hb with
              | intro b' hb' =>
                rw [<- hb'.2, ((hsp b' hb'.1).filter q).length_eq, hlen0]
          rw [hflatq] at hfl0
          omega
      refine Exists.intro (blocks.map (List.filter q)) (Exists.intro (b0.filter q)
        (And.intro (by simp [hlen]) (And.intro hb0_pos (And.intro ?_ hflatq))))
      intro b hb
      cases List.mem_map.mp hb with
      | intro b' hb' => rw [<- hb'.2]; exact (hsp b' hb'.1).filter q

/-- A word is abelian `k`-power-free if no factor is an abelian `k`-power. -/
def AbelianKPowerFree (k : Nat) (w : List Nat) : Prop :=
  forall p, IsFactor p w -> Not (IsAbelianKPower k p)

/-- A word ends with an abelian `k`-power if some suffix is an abelian `k`-power. -/
def EndsWithAbelianKPower (k : Nat) (w : List Nat) : Prop :=
  exists s, IsSuffix s w /\ IsAbelianKPower k s

/-- A word `w` over `{1, ..., n}` is crucial for abelian `k`-powers if it avoids them
    and every right extension `w ++ [x]` (`1 <= x <= n`) ends with an abelian `k`-power. -/
def IsCrucial (n k : Nat) (w : List Nat) : Prop :=
  WordOver n w /\
  AbelianKPowerFree k w /\
  forall x, 1 <= x -> x <= n -> EndsWithAbelianKPower k (w ++ [x])

private theorem list_split_last {alpha : Type} {l : List alpha} (hpos : 0 < l.length) :
    exists init a, l = init ++ [a] := by
  induction l with
  | nil => simp at hpos
  | cons x rest ih =>
    cases rest with
    | nil => exact Exists.intro [] (Exists.intro x rfl)
    | cons y rest' =>
      cases ih (by simp) with
      | intro init h =>
        cases h with
        | intro a ha => exact Exists.intro (x :: init) (Exists.intro a (by rw [ha]; rfl))

private theorem append_singleton_inj {alpha : Type} {u v : List alpha} {a b : alpha}
    (h : u ++ [a] = v ++ [b]) : u = v /\ a = b := by
  have hr : (u ++ [a]).reverse = (v ++ [b]).reverse := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.cons.injEq] at hr
  exact And.intro (by have := congrArg List.reverse hr.2; simpa using this) hr.1

private theorem factor_append_singleton {p w : List Nat} {x : Nat}
    (hf : IsFactor p (w ++ [x])) :
    IsFactor p w \/ IsSuffix p (w ++ [x]) := by
  cases hf with
  | intro pre h =>
    cases h with
    | intro suf heq =>
      cases suf with
      | nil => exact Or.inr (Exists.intro pre (by simpa using heq))
      | cons a rest =>
        left
        cases list_split_last (l := a :: rest) (by simp) with
        | intro sinit h =>
          cases h with
          | intro slast hs =>
            rw [hs, <- List.append_assoc] at heq
            exact Exists.intro pre (Exists.intro sinit (append_singleton_inj heq).1)

/-- `IsCrucial` is equivalent to avoiding abelian `k`-powers while every `w ++ [x]` contains one. -/
theorem isCrucial_iff_not_free_ext (n k : Nat) (w : List Nat) :
    IsCrucial n k w <->
      WordOver n w /\
      AbelianKPowerFree k w /\
      forall x, 1 <= x -> x <= n -> Not (AbelianKPowerFree k (w ++ [x])) := by
  constructor
  . intro h
    refine And.intro h.1 (And.intro h.2.1 (fun x hx1 hxn hnf => ?_))
    cases h.2.2 x hx1 hxn with
    | intro s hs => exact hnf s (isFactor_of_isSuffix hs.1) hs.2
  . intro h
    refine And.intro h.1 (And.intro h.2.1 (fun x hx1 hxn => ?_))
    exact Classical.byContradiction (fun hno =>
      h.2.2 x hx1 hxn (fun p hf hpow =>
        match factor_append_singleton hf with
        | Or.inl hfw => h.2.1 p hfw hpow
        | Or.inr hsuf => hno (Exists.intro p (And.intro hsuf hpow))))

/-- Any nonempty suffix of `w ++ [x]` decomposes as `s ++ [x]` for a suffix `s` of `w`. -/
theorem suffix_append_singleton_of_pos {t w : List Nat} {x : Nat}
    (hs : IsSuffix t (w ++ [x])) (hpos : 0 < t.length) :
    exists s, IsSuffix s w /\ t = s ++ [x] := by
  cases hs with
  | intro pre heq =>
    cases list_split_last hpos with
    | intro init h =>
      cases h with
      | intro last ht =>
        rw [ht, <- List.append_assoc] at heq
        have hinj := append_singleton_inj heq
        have hlast : last = x := hinj.2
        subst hlast
        exact Exists.intro init (And.intro (Exists.intro pre hinj.1) ht)

/-- Every crucial abelian `k`-power-free word (`k >= 2`) automatically uses all `n` letters. -/
theorem isCrucial_usesAlphabet {n k : Nat} {w : List Nat}
    (hk : 2 <= k) (hc : IsCrucial n k w) : UsesAlphabet n w := by
  refine And.intro hc.1 (fun x hx1 hxn => ?_)
  cases hc.2.2 x hx1 hxn with
  | intro t ht =>
    have htpos : 0 < t.length := by have := isAbelianKPower_length_ge ht.2; omega
    cases suffix_append_singleton_of_pos ht.1 htpos with
    | intro s hs =>
      have hpow := ht.2
      rw [hs.2] at hpow
      have hmod := isAbelianKPower_count_mod hpow x
      simp only [count_append, count_singleton, ite_true] at hmod
      have hpos_s : 0 < count x s := by
        cases hcnt : count x s with
        | succ _ => exact Nat.succ_pos _
        | zero =>
          rw [hcnt, Nat.zero_add] at hmod
          have h1m : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
          omega
      have hle := count_le_of_isSuffix hs.1 x
      exact (count_pos_iff_mem x w).mp (by omega)

/-- `L` is the minimal length `l_k(n)` of a crucial abelian `k`-power-free word over `{1, ..., n}`. -/
def IsMinimalCrucialLen (n k L : Nat) : Prop :=
  (exists w, IsCrucial n k w /\ w.length = L) /\
  (forall w, IsCrucial n k w -> L <= w.length)

/-! ### Section 4: `RightCubeCrucial` and Constructive Suffix Normalization -/

/-- A word `S` over `{1, ..., n}` is right-cube-crucial if it admits strictly nested suffixes
    `delta 1 < delta 2 < ... < delta n = S` such that every `delta i ++ [i]` is an abelian cube.
    Notably, abelian cube-freeness of `S` is NOT required. -/
def RightCubeCrucial (n : Nat) (S : List Nat) : Prop :=
  WordOver n S /\
  exists delta : Nat -> List Nat,
    delta n = S /\
    (forall i, 1 <= i -> i <= n -> IsSuffix (delta i) S) /\
    (forall i j, 1 <= i -> i < j -> j <= n -> (delta i).length < (delta j).length) /\
    (forall i, 1 <= i -> i <= n -> IsAbelianKPower 3 (delta i ++ [i]))

private theorem finite_choice_range {P : Nat -> List Nat -> Prop} (m : Nat)
    (h : forall i, 1 <= i -> i <= m -> exists s, P i s) :
    exists f : Nat -> List Nat, forall i, 1 <= i -> i <= m -> P i (f i) := by
  induction m with
  | zero => exact Exists.intro (fun _ => []) (fun i hi1 hi0 => by omega)
  | succ r ih =>
    cases ih (fun i hi1 hir => h i hi1 (Nat.le_succ_of_le hir)) with
    | intro f hf =>
      cases h (r + 1) (Nat.succ_le_succ (Nat.zero_le r)) (Nat.le_refl (r + 1)) with
      | intro s hs =>
        refine Exists.intro (fun i => if i = r + 1 then s else f i) (fun i hi1 hi => ?_)
        by_cases heq : i = r + 1
        . subst heq; simp [hs]
        . simp [heq]; exact hf i hi1 (by omega)

/-- Tail-3 block extraction: from an abelian `k`-power (`k >= 3`), extract a suffix that is an abelian cube
    of length `3 * B` where `w.length = k * B`. -/
theorem extract_tail3_cube {k : Nat} {w : List Nat}
    (hk : 3 <= k) (hpow : IsAbelianKPower k w) :
    exists t B, IsSuffix t w /\ 0 < B /\ w.length = k * B /\ t.length = 3 * B /\ IsAbelianKPower 3 t := by
  cases hpow with
  | intro blocks h =>
    cases h with
    | intro b0 h =>
      let .intro hlen (.intro hpos (.intro hsp hflat)) := h
      subst hflat
      let pre := blocks.take (k - 3)
      let tail3 := blocks.drop (k - 3)
      have hsplit : pre ++ tail3 = blocks := List.take_append_drop (k - 3) blocks
      have htlen : tail3.length = 3 := by simp only [tail3, List.length_drop, hlen]; omega
      have hsub : forall b, List.Mem b tail3 -> List.Mem b blocks := fun b hb => by
        rw [<- hsplit]; exact List.mem_append_right pre hb
      have hcube : IsAbelianKPower 3 tail3.flatten :=
        Exists.intro tail3 (Exists.intro b0 (And.intro htlen
          (And.intro hpos (And.intro (fun b hb => hsp b (hsub b hb)) rfl))))
      have hsuf : IsSuffix tail3.flatten blocks.flatten :=
        Exists.intro pre.flatten (by rw [<- List.flatten_append, hsplit])
      have hwlen : blocks.flatten.length = k * b0.length := by
        rw [length_flatten_const b0.length blocks (fun b hb => (hsp b hb).length_eq), hlen]
      have htl : tail3.flatten.length = 3 * b0.length := by
        rw [length_flatten_const b0.length tail3 (fun b hb => (hsp b (hsub b hb)).length_eq), htlen]
      exact Exists.intro tail3.flatten (Exists.intro b0.length
        (And.intro hsuf (And.intro hpos (And.intro hwlen (And.intro htl hcube)))))

private def insertBy (key : Nat -> Nat) (a : Nat) : List Nat -> List Nat
  | [] => [a]
  | b :: rest => if key a <= key b then a :: b :: rest else b :: insertBy key a rest

private def sortBy (key : Nat -> Nat) : List Nat -> List Nat
  | [] => []
  | a :: rest => insertBy key a (sortBy key rest)

private theorem insertBy_perm (key : Nat -> Nat) (a : Nat) (xs : List Nat) :
    List.Perm (insertBy key a xs) (a :: xs) := by
  induction xs with
  | nil => exact List.Perm.refl [a]
  | cons b rest ih =>
    simp only [insertBy]
    split
    . exact List.Perm.refl _
    . exact (List.Perm.cons b ih).trans (List.Perm.swap a b rest)

private theorem sortBy_perm (key : Nat -> Nat) (xs : List Nat) :
    List.Perm (sortBy key xs) xs := by
  induction xs with
  | nil => exact List.Perm.nil
  | cons a rest ih => exact (insertBy_perm key a (sortBy key rest)).trans (List.Perm.cons a ih)

private def SortedBy (key : Nat -> Nat) : List Nat -> Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => key a <= key b /\ SortedBy key (b :: rest)

private theorem sortedBy_insertBy (key : Nat -> Nat) (a : Nat) {xs : List Nat}
    (hs : SortedBy key xs) : SortedBy key (insertBy key a xs) := by
  induction xs with
  | nil => trivial
  | cons b rest ih =>
    simp only [insertBy]
    by_cases hab : key a <= key b
    . simp only [hab, ite_true]; exact And.intro hab hs
    . simp only [hab, ite_false]
      cases rest with
      | nil => exact And.intro (by omega) trivial
      | cons c rest' =>
        simp only [SortedBy] at hs
        have hih := ih hs.2
        simp only [insertBy] at hih |-
        by_cases hac : key a <= key c
        . simp only [hac, ite_true] at hih |-; exact And.intro (by omega) hih
        . simp only [hac, ite_false] at hih |-; exact And.intro hs.1 hih

private theorem sortedBy_sortBy (key : Nat -> Nat) (xs : List Nat) :
    SortedBy key (sortBy key xs) := by
  induction xs with
  | nil => trivial
  | cons a rest ih => exact sortedBy_insertBy key a ih

private theorem sortedBy_getElem {key : Nat -> Nat} {xs : List Nat} (hs : SortedBy key xs)
    {i j : Nat} (hi : i < j) (hj : j < xs.length) :
    key (xs[i]'(Nat.lt_trans hi hj)) <= key (xs[j]'hj) := by
  induction xs generalizing i j with
  | nil => simp at hj
  | cons a rest ih =>
    cases rest with
    | nil => simp at hj; omega
    | cons b rest' =>
      simp only [SortedBy] at hs
      cases i with
      | zero =>
        cases j with
        | zero => omega
        | succ j' =>
          cases j' with
          | zero => exact hs.1
          | succ j'' =>
            exact Nat.le_trans hs.1 (ih hs.2 (i := 0) (j := j'' + 1) (by omega) (by simpa using hj))
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' => exact ih hs.2 (i := i') (j := j') (by omega) (by simpa using hj)

private def range1To : Nat -> List Nat
  | 0 => []
  | m + 1 => range1To m ++ [m + 1]

private theorem range1To_length (n : Nat) : (range1To n).length = n := by
  induction n with
  | zero => rfl
  | succ m ih => simp [range1To, ih]

private theorem mem_range1To_iff (n a : Nat) :
    List.Mem a (range1To n) <-> (1 <= a /\ a <= n) := by
  induction n with
  | zero => exact Iff.intro (fun h => by cases h) (fun h => by omega)
  | succ m ih =>
    simp only [range1To]
    constructor
    . intro hm
      cases List.mem_append.mp hm with
      | inl h1 => have := ih.mp h1; omega
      | inr h2 =>
        cases h2 with
        | head => omega
        | tail _ h => cases h
    . intro ha
      by_cases heq : a = m + 1
      . subst heq; exact List.mem_append_right _ (List.Mem.head [])
      . exact List.mem_append_left _ (ih.mpr (And.intro ha.1 (by omega)))

private theorem count_range1To (n a : Nat) :
    count a (range1To n) = if 1 <= a /\ a <= n then 1 else 0 := by
  induction n with
  | zero =>
    simp only [range1To, count_nil]
    split
    . omega
    . rfl
  | succ m ih =>
    simp only [range1To, count_append, count_singleton, ih]
    split <;> split <;> split <;> omega

private def indexOf1 (a : Nat) : List Nat -> Nat
  | [] => 0
  | b :: rest => if a = b then 1 else match indexOf1 a rest with | 0 => 0 | k + 1 => k + 2

private theorem indexOf1_getElem_of_count_one {xs : List Nat}
    (hcnt : forall x, count x xs <= 1) {i : Nat} (hi : i < xs.length) :
    indexOf1 (xs[i]'hi) xs = i + 1 := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons b rest ih =>
    have hrest : forall x, count x rest <= 1 := fun x => by
      have := hcnt x; simp only [count_cons] at this; omega
    cases i with
    | zero => simp [indexOf1]
    | succ i' =>
      have hi' : i' < rest.length := by simpa using hi
      have hne : Not (rest[i']'hi' = b) := fun heq => by
        have hmem : List.Mem b rest := by rw [<- heq]; exact List.getElem_mem hi'
        have hpos := (count_pos_iff_mem b rest).mpr hmem
        have hb := hcnt b; simp only [count_cons, ite_true] at hb; omega
      simp only [List.getElem_cons_succ, indexOf1, hne, ite_false]
      rw [ih hrest hi']

private theorem indexOf1_bounds_of_mem {xs : List Nat} {a : Nat} (hm : List.Mem a xs) :
    1 <= indexOf1 a xs /\ indexOf1 a xs <= xs.length := by
  induction xs with
  | nil => cases hm
  | cons b rest ih =>
    by_cases hab : a = b
    . subst hab; simp [indexOf1]
    . cases hm with
      | head => exact absurd rfl hab
      | tail _ hmr =>
        have hih := ih hmr
        cases hidx : indexOf1 a rest with
        | zero => rw [hidx] at hih; omega
        | succ k => rw [hidx] at hih; simp [indexOf1, hab, hidx]; omega

/-- Crucial normalization and tail-3 extraction: any crucial abelian `k`-power-free word `X`
    (`n >= 1, k >= 3`) yields a `RightCubeCrucial n S` word `S` and block length `B > 0`
    with `S.length + 1 = 3 * B` and `k * B - 1 <= X.length`. -/
theorem isCrucial_to_rightCubeCrucial {n k : Nat} {X : List Nat}
    (hn : 1 <= n) (hk : 3 <= k) (hc : IsCrucial n k X) :
    exists S B,
      RightCubeCrucial n S /\ 0 < B /\ S.length + 1 = 3 * B /\ k * B - 1 <= X.length := by
  have hraw : forall a, 1 <= a -> a <= n ->
      exists s, IsSuffix s X /\ IsAbelianKPower k (s ++ [a]) := by
    intro a ha1 han
    cases hc.2.2 a ha1 han with
    | intro t ht =>
      have htpos : 0 < t.length := by have := isAbelianKPower_length_ge ht.2; omega
      cases suffix_append_singleton_of_pos ht.1 htpos with
      | intro s hs =>
        have hpow := ht.2; rw [hs.2] at hpow
        exact Exists.intro s (And.intro hs.1 hpow)
  cases finite_choice_range n hraw with
  | intro sOf hsOf =>
    let key : Nat -> Nat := fun a => (sOf a).length
    have hkey_inj : forall a b, 1 <= a -> a <= n -> 1 <= b -> b <= n ->
        key a = key b -> a = b := by
      intro a b ha1 han hb1 hbn hkeq
      by_cases hab : a = b
      . exact hab
      . exfalso
        have hseq : sOf a = sOf b :=
          eq_of_isSuffix_of_length_eq (hsOf a ha1 han).1 (hsOf b hb1 hbn).1 hkeq
        have hma := isAbelianKPower_count_mod (hsOf a ha1 han).2 a
        have hmb := isAbelianKPower_count_mod (hsOf b hb1 hbn).2 a
        simp only [count_append, count_singleton, ite_true] at hma
        have hba : Not (b = a) := fun h => hab h.symm
        simp only [count_append, count_singleton, hba, ite_false, Nat.add_zero] at hmb
        rw [<- hseq] at hmb
        have h1m : 1 % k = 1 := Nat.mod_eq_of_lt (by omega)
        have h1 : (count a (sOf a) + 1) % k = (count a (sOf a) % k + 1 % k) % k :=
          Nat.add_mod _ _ _
        rw [hmb, Nat.zero_add, h1m, h1m] at h1
        omega
    let ord := sortBy key (range1To n)
    have hperm : List.Perm ord (range1To n) := sortBy_perm key (range1To n)
    have hord_len : ord.length = n := by rw [hperm.length_eq, range1To_length]
    have hord_cnt : forall x, count x ord = if 1 <= x /\ x <= n then 1 else 0 := fun x => by
      rw [perm_implies_sameParikh hperm x, count_range1To]
    have hord_sorted : SortedBy key ord := sortedBy_sortBy key (range1To n)
    let perm : Nat -> Nat := fun i =>
      if h : 1 <= i /\ i <= n then ord[i - 1]'(by rw [hord_len]; omega) else 0
    let invPerm : Nat -> Nat := fun a => indexOf1 a ord
    have hperm_range : forall i, 1 <= i -> i <= n -> 1 <= perm i /\ perm i <= n := by
      intro i hi1 hin
      simp only [perm, hi1, hin, and_self, dite_true]
      exact (mem_range1To_iff n _).mp (hperm.subset (List.getElem_mem _))
    have hinv_perm : forall i, 1 <= i -> i <= n -> invPerm (perm i) = i := by
      intro i hi1 hin
      simp only [perm, invPerm, hi1, hin, and_self, dite_true]
      have hle1 : forall x, count x ord <= 1 := fun x => by rw [hord_cnt x]; split <;> omega
      have hidx := indexOf1_getElem_of_count_one hle1 (i := i - 1) (by rw [hord_len]; omega)
      omega
    have hinv_range : forall a, 1 <= a -> a <= n -> 1 <= invPerm a /\ invPerm a <= n := by
      intro a ha1 han
      have hmem : List.Mem a ord := hperm.symm.subset ((mem_range1To_iff n a).mpr (And.intro ha1 han))
      have hb := indexOf1_bounds_of_mem hmem
      rw [hord_len] at hb
      exact hb
    have hkey_strict : forall i j, 1 <= i -> i < j -> j <= n -> key (perm i) < key (perm j) := by
      intro i j hi1 hij hjn
      have hle : key (perm i) <= key (perm j) := by
        simp only [perm, hi1, hjn, Nat.le_of_lt (Nat.lt_of_lt_of_le hij hjn),
          Nat.le_trans hi1 (Nat.le_of_lt hij), and_self, dite_true]
        exact sortedBy_getElem hord_sorted (i := i - 1) (j := j - 1) (by omega)
          (by rw [hord_len]; omega)
      have hne : Not (perm i = perm j) := fun heq => by
        have hinv := congrArg invPerm heq
        rw [hinv_perm i hi1 (by omega), hinv_perm j (by omega) hjn] at hinv
        omega
      have hr_i := hperm_range i hi1 (by omega)
      have hr_j := hperm_range j (by omega) hjn
      have hkne : Not (key (perm i) = key (perm j)) := fun heq =>
        hne (hkey_inj _ _ hr_i.1 hr_i.2 hr_j.1 hr_j.2 heq)
      omega
    let X' := X.map invPerm
    have hX'_word : WordOver n X' := fun a hm => by
      cases List.mem_map.mp hm with
      | intro b hb =>
        rw [<- hb.2]
        have hbr := hc.1 b hb.1
        exact hinv_range b hbr.1 hbr.2
    have htail_ex : forall i, 1 <= i -> i <= n ->
        exists td, IsSuffix td X' /\
          (exists B, 0 < B /\ key (perm i) + 1 = k * B /\ td.length + 1 = 3 * B) /\
          IsAbelianKPower 3 (td ++ [i]) := by
      intro i hi1 hin
      have hri := hperm_range i hi1 hin
      have hsi := hsOf (perm i) hri.1 hri.2
      have hsuf' : IsSuffix ((sOf (perm i)).map invPerm) X' := isSuffix_map invPerm hsi.1
      have hpow' : IsAbelianKPower k ((sOf (perm i)).map invPerm ++ [i]) := by
        have hmap := isAbelianKPower_map invPerm hsi.2
        simp only [List.map_append, List.map_cons, List.map_nil, hinv_perm i hi1 hin] at hmap
        exact hmap
      cases extract_tail3_cube hk hpow' with
      | intro t ht =>
        cases ht with
        | intro B hB =>
          let .intro htsuf (.intro hBpos (.intro hwlen (.intro htlen hcube))) := hB
          cases suffix_append_singleton_of_pos htsuf (by omega) with
          | intro td htd =>
            rw [htd.2] at hcube htlen
            simp only [List.length_append, List.length_map, List.length_singleton] at hwlen htlen
            exact Exists.intro td (And.intro (isSuffix_trans htd.1 hsuf')
              (And.intro (Exists.intro B (And.intro hBpos (And.intro hwlen htlen))) hcube))
    cases finite_choice_range n htail_ex with
    | intro td htd =>
      let S := td n
      cases (htd n hn (Nat.le_refl n)).2.1 with
      | intro Bn hBn =>
        let .intro hBn_pos (.intro hBn_k hBn_3) := hBn
        have hS_word : WordOver n S := wordOver_of_isSuffix hX'_word (htd n hn (Nat.le_refl n)).1
        have htd_len_lt : forall i j, 1 <= i -> i < j -> j <= n -> (td i).length < (td j).length := by
          intro i j hi1 hij hjn
          cases (htd i hi1 (by omega)).2.1 with
          | intro Bi hBi =>
            cases (htd j (by omega) hjn).2.1 with
            | intro Bj hBj =>
              have hkl := hkey_strict i j hi1 hij hjn
              have hBi_lt_Bj : Bi < Bj := by
                by_cases hlt : Bi < Bj
                . exact hlt
                . have hmul : k * Bj <= k * Bi := Nat.mul_le_mul_left k (by omega)
                  omega
              omega
        have htd_suf_S : forall i, 1 <= i -> i <= n -> IsSuffix (td i) S := by
          intro i hi1 hin
          by_cases heq : i = n
          . subst heq; exact Exists.intro [] rfl
          . have hlt := htd_len_lt i n hi1 (by omega) (Nat.le_refl n)
            exact isSuffix_of_length_le (htd i hi1 hin).1 (htd n hn (Nat.le_refl n)).1 (Nat.le_of_lt hlt)
        have hRCC : RightCubeCrucial n S :=
          And.intro hS_word (Exists.intro td (And.intro rfl
            (And.intro htd_suf_S (And.intro htd_len_lt (fun i hi1 hin => (htd i hi1 hin).2.2)))))
        have hkey_le_X : key (perm n) <= X.length := by
          have hrn := hperm_range n hn (Nat.le_refl n)
          cases (hsOf (perm n) hrn.1 hrn.2).1 with
          | intro pre hpre =>
            have hl := congrArg List.length hpre
            simp only [List.length_append] at hl
            show (sOf (perm n)).length <= X.length
            omega
        exact Exists.intro S (Exists.intro Bn
          (And.intro hRCC (And.intro hBn_pos (And.intro hBn_3 (by omega)))))

/-- Specialized cube normalization (`k = 3`): any crucial abelian cube-free word `X`
    yields a `RightCubeCrucial n S` word `S` with `S.length <= X.length`. -/
theorem isCrucial_cube_to_rightCubeCrucial {n : Nat} {X : List Nat}
    (hn : 1 <= n) (hc : IsCrucial n 3 X) :
    exists S, RightCubeCrucial n S /\ S.length <= X.length := by
  cases isCrucial_to_rightCubeCrucial hn (Nat.le_refl 3) hc with
  | intro S h =>
    cases h with
    | intro B hB => exact Exists.intro S (And.intro hB.1 (by omega))

/-! ### Section 5: Generalized Zimin Words (`Z_{n,k}`, Section 1) -/

/-- The `k`-generalized Zimin word `Z_{n,k}` over `{1, ..., n}` (Section 1, p. 84):
    `Z_{1,k} = 1^{k-1}`, `Z_{n+1,k} = (Z_{n,k} (n+1))^{k-1} Z_{n,k}`. -/
def ziminWord : Nat -> Nat -> List Nat
  | 0, _ => []
  | 1, k => List.replicate (k - 1) 1
  | n + 2, k =>
    (List.replicate (k - 1) (ziminWord (n + 1) k ++ [n + 2])).flatten ++ ziminWord (n + 1) k

/-- The generalized Zimin word `Z_{n,k}` lies over `{1, ..., n}`. -/
theorem ziminWord_wordOver (n k : Nat) : WordOver n (ziminWord n k) := by
  induction n with
  | zero => intro a hm; cases hm
  | succ m ih =>
    cases m with
    | zero => intro a hm; rw [List.eq_of_mem_replicate hm]; omega
    | succ r =>
      intro a hm
      simp only [ziminWord] at hm
      cases List.mem_append.mp hm with
      | inl h1 =>
        cases List.mem_flatten.mp h1 with
        | intro blk hblk =>
          have hab := hblk.2; rw [List.eq_of_mem_replicate hblk.1] at hab
          cases List.mem_append.mp hab with
          | inl ha1 => have := ih a ha1; omega
          | inr ha2 => cases ha2 with | head => omega | tail _ h => cases h
      | inr h2 => have := ih a h2; omega

/-- Length of `Z_{n,k}` is `k ^ n - 1` for all `n >= 1, k >= 2`. -/
theorem ziminWord_length {n k : Nat} (hn : 1 <= n) (hk : 2 <= k) :
    (ziminWord n k).length = k ^ n - 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [ziminWord]
    | succ r =>
      have ihr := ih (by omega)
      simp only [ziminWord, List.length_append]
      rw [length_flatten_const ((ziminWord (r + 1) k).length + 1) _
        (fun b hb => by rw [List.eq_of_mem_replicate hb]; simp)]
      rw [List.length_replicate, ihr]
      have hpow_pos : 1 <= k ^ (r + 1) := Nat.one_le_pow (r + 1) k (by omega)
      have h1 : k ^ (r + 1) - 1 + 1 = k ^ (r + 1) := by omega
      rw [h1, Nat.pow_succ k (r + 1)]
      have hmul : (k - 1) * k ^ (r + 1) + k ^ (r + 1) = k * k ^ (r + 1) := by
        cases k with | zero => omega | succ k' => simp [Nat.succ_mul]
      have hcomm : k * k ^ (r + 1) = k ^ (r + 1) * k := Nat.mul_comm _ _
      omega

private theorem factor_of_sep_blocks {a : Nat} {u p : List Nat} {m : Nat}
    (hf : IsFactor p ((List.replicate m (u ++ [a])).flatten ++ u))
    (hnoa : count a p = 0) :
    IsFactor p u := by
  induction m generalizing p with
  | zero => simpa using hf
  | succ r ih =>
    simp only [List.replicate_succ, List.flatten_cons, List.append_assoc] at hf
    cases hf with
    | intro pre h =>
      cases h with
      | intro suf heq =>
        have hsplit : pre ++ p ++ suf = u ++ (a :: ((List.replicate r (u ++ [a])).flatten ++ u)) := by
          simpa [List.append_assoc] using heq
        by_cases hle : pre.length + p.length <= u.length
        . have htake := congrArg (List.take u.length) hsplit
          rw [List.take_left, List.take_append, List.take_of_length_le (by simp; omega),
            List.length_append] at htake
          exact Exists.intro pre (Exists.intro (suf.take (u.length - (pre.length + p.length))) htake)
        . by_cases hge : u.length + 1 <= pre.length
          . have hdrop := congrArg (List.drop (u.length + 1)) hsplit
            have hrhs : (u ++ a :: ((List.replicate r (u ++ [a])).flatten ++ u)).drop (u.length + 1) =
                (List.replicate r (u ++ [a])).flatten ++ u := by
              rw [List.drop_append, List.drop_of_length_le (by omega)]
              have h2 : u.length + 1 - u.length = 1 := by omega
              rw [h2, List.nil_append]; rfl
            rw [hrhs] at hdrop
            have hlhs : (pre ++ p ++ suf).drop (u.length + 1) = pre.drop (u.length + 1) ++ p ++ suf := by
              rw [List.append_assoc, List.drop_append]
              have h0 : u.length + 1 - pre.length = 0 := by omega
              rw [h0, List.drop_zero, List.append_assoc]
            rw [hlhs] at hdrop
            exact ih (Exists.intro (pre.drop (u.length + 1)) (Exists.intro suf hdrop)) hnoa
          . exfalso
            have hidx : u.length < (pre ++ p).length := by simp; omega
            have hget1 : (pre ++ p ++ suf)[u.length]'(by rw [hsplit]; simp) = a := by
              have hq := congrArg (fun l => l[u.length]?) hsplit
              have hl : (pre ++ p ++ suf)[u.length]? =
                  some ((pre ++ p ++ suf)[u.length]'(by rw [hsplit]; simp)) :=
                List.getElem?_eq_getElem (by rw [hsplit]; simp)
              have hr : (u ++ a :: ((List.replicate r (u ++ [a])).flatten ++ u))[u.length]? = some a := by
                rw [List.getElem?_append_right (Nat.le_refl u.length)]; simp
              rw [hl, hr] at hq
              exact Option.some.inj hq
            have hget2 : (pre ++ p ++ suf)[u.length]'(by rw [hsplit]; simp) =
                p[u.length - pre.length]'(by simp at hidx; omega) := by
              rw [List.getElem_append_left hidx, List.getElem_append_right (by omega)]
            rw [hget2] at hget1
            have hpos := (count_pos_iff_mem a p).mpr (by rw [<- hget1]; exact List.getElem_mem _)
            omega

/-- Every generalized Zimin word `Z_{n,k}` (`n >= 1, k >= 2`) is crucial for abelian `k`-powers. -/
theorem ziminWord_crucial {n k : Nat} (hn : 1 <= n) (hk : 2 <= k) :
    IsCrucial n k (ziminWord n k) := by
  refine And.intro (ziminWord_wordOver n k) (And.intro ?_ ?_)
  . induction n with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        intro p hf hpow
        have hge := isAbelianKPower_length_ge hpow
        cases hf with
        | intro pre h =>
          cases h with
          | intro suf heq =>
            have hl := congrArg List.length heq
            simp only [ziminWord, List.length_append, List.length_replicate] at hl
            omega
      | succ r =>
        intro p hf hpow
        have hcnt_all : count (r + 2) (ziminWord (r + 2) k) = k - 1 := by
          simp only [ziminWord, count_append]
          have hno : count (r + 2) (ziminWord (r + 1) k) = 0 :=
            (count_eq_zero_iff_not_mem _ _).mpr (fun hm => by
              have := (ziminWord_wordOver (r + 1) k (r + 2) hm).2; omega)
          rw [count_flatten_const (r + 2) 1 _ (fun b hb => by rw [List.eq_of_mem_replicate hb]; simp [hno])]
          rw [List.length_replicate, hno]; omega
        have hle := count_le_of_isFactor hf (r + 2)
        rw [hcnt_all] at hle
        have hmod := isAbelianKPower_count_mod hpow (r + 2)
        have hzero : count (r + 2) p = 0 := by rw [Nat.mod_eq_of_lt (by omega)] at hmod; exact hmod
        exact ih (by omega) p (factor_of_sep_blocks hf hzero) hpow
  . induction n with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        intro x hx1 hx2
        have hx : x = 1 := by omega
        subst hx
        refine Exists.intro (ziminWord 1 k ++ [1]) (And.intro (Exists.intro [] rfl) ?_)
        have heq : ziminWord 1 k ++ [1] = List.replicate k 1 := by
          simp only [ziminWord]; rw [<- List.replicate_succ', Nat.sub_add_cancel (by omega)]
        rw [heq]; exact isAbelianKPower_replicate k 1
      | succ r =>
        intro x hx1 hxle
        by_cases htop : x = r + 2
        . subst htop
          refine Exists.intro (ziminWord (r + 2) k ++ [r + 2]) (And.intro (Exists.intro [] rfl) ?_)
          have heq : ziminWord (r + 2) k ++ [r + 2] =
              (List.replicate k (ziminWord (r + 1) k ++ [r + 2])).flatten := by
            simp only [ziminWord, List.append_assoc]
            have hrep : List.replicate k (ziminWord (r + 1) k ++ [r + 2]) =
                List.replicate (k - 1) (ziminWord (r + 1) k ++ [r + 2]) ++
                  [ziminWord (r + 1) k ++ [r + 2]] := by
              rw [<- List.replicate_succ', Nat.sub_add_cancel (by omega)]
            rw [hrep, List.flatten_append]; simp
          rw [heq]; exact isAbelianKPower_replicate_block (by simp)
        . cases ih (by omega) x hx1 (by omega) with
          | intro s hs =>
            exact Exists.intro s (And.intro (isSuffix_trans hs.1
              (Exists.intro (List.replicate (k - 1) (ziminWord (r + 1) k ++ [r + 2])).flatten
                (by simp [ziminWord, List.append_assoc]))) hs.2)

/-! ### Section 6: Theorems 1 and 10 - Exponential Upper Bounds -/

/-- Insert `(k - 2)` ones after each letter except the last `(k - 2)` letters, which receive `(k - 1)` ones. -/
def interleaveOnes (k : Nat) : List Nat -> List Nat
  | [] => []
  | a :: rest =>
    a :: List.replicate (if rest.length < k - 2 then k - 1 else k - 2) 1 ++ interleaveOnes k rest

/-- Helper interleaving for a prefix `u` followed by a suffix of length `tailLen`. -/
def preInterleave (k tailLen : Nat) : List Nat -> List Nat
  | [] => []
  | a :: rest =>
    a :: List.replicate (if rest.length + tailLen < k - 2 then k - 1 else k - 2) 1 ++
      preInterleave k tailLen rest

/-- `interleaveOnes k` agrees with `preInterleave k 0`. -/
theorem interleaveOnes_eq_preInterleave_zero (k : Nat) (w : List Nat) :
    interleaveOnes k w = preInterleave k 0 w := by
  induction w with
  | nil => rfl
  | cons a rest ih => simp [interleaveOnes, preInterleave, ih]

/-- Splitting `interleaveOnes k (u ++ v)` into `preInterleave k v.length u` and `interleaveOnes k v`. -/
theorem interleaveOnes_append (k : Nat) (u v : List Nat) :
    interleaveOnes k (u ++ v) = preInterleave k v.length u ++ interleaveOnes k v := by
  induction u with
  | nil => rfl
  | cons a rest ih => simp [interleaveOnes, preInterleave, ih, List.append_assoc]

/-- Exact count of `1`s in `preInterleave k tailLen u` when `u` contains no `1`. -/
theorem count_one_preInterleave {k tailLen : Nat} {u : List Nat}
    (hk : 3 <= k) (hno1 : forall a, List.Mem a u -> 2 <= a) :
    count 1 (preInterleave k tailLen u) =
      u.length * (k - 2) + Nat.min u.length ((k - 2) - tailLen) := by
  induction u with
  | nil => simp [preInterleave]
  | cons a rest ih =>
    have ha : Not (a = 1) := by have := hno1 a (List.Mem.head rest); omega
    have hih := ih (fun b hb => hno1 b (List.Mem.tail a hb))
    simp only [preInterleave, List.cons_append, count_cons, ha, ite_false, Nat.zero_add,
      count_append, count_replicate, ite_true, hih, List.length_cons, Nat.min_def]
    have hmul : (rest.length + 1) * (k - 2) = rest.length * (k - 2) + (k - 2) := Nat.succ_mul _ _
    split <;> split <;> split <;> omega

/-- Filtering out `1`s from `preInterleave k tailLen u` recovers `u` when all entries of `u` are `>= 2`. -/
theorem filter_ne_one_preInterleave {k tailLen : Nat} {u : List Nat}
    (hno1 : forall a, List.Mem a u -> 2 <= a) :
    (preInterleave k tailLen u).filter (fun a => a != 1) = u := by
  induction u with
  | nil => rfl
  | cons a rest ih =>
    have ha : (a != 1) = true := bne_iff_ne.mpr (by have := hno1 a (List.Mem.head rest); omega)
    simp only [preInterleave, List.cons_append, List.filter_cons, ha, ite_true,
      List.filter_append, filter_ne_replicate_self, List.nil_append]
    rw [ih (fun b hb => hno1 b (List.Mem.tail a hb))]

/-- Any nonempty `preInterleave k tailLen u` ends with `List.replicate r 1` where
    `r = if tailLen < k - 2 then k - 1 else k - 2`. -/
theorem preInterleave_ends_with_ones {k tailLen : Nat} {u : List Nat} (hne : 0 < u.length) :
    exists pref,
      preInterleave k tailLen u =
        pref ++ List.replicate (if tailLen < k - 2 then k - 1 else k - 2) 1 := by
  induction u with
  | nil => simp at hne
  | cons a rest ih =>
    cases rest with
    | nil => exact Exists.intro [a] (by simp [preInterleave])
    | cons b rest' =>
      cases ih (by simp) with
      | intro pref hpref =>
        refine Exists.intro
          (a :: List.replicate (if (b :: rest').length + tailLen < k - 2 then k - 1 else k - 2) 1 ++ pref) ?_
        change a :: List.replicate (if (b :: rest').length + tailLen < k - 2 then k - 1 else k - 2) 1 ++
            preInterleave k tailLen (b :: rest') = _
        rw [hpref]
        simp [List.append_assoc]

/-- Length of `interleaveOnes k w` when `k - 2 <= w.length` and `k >= 3`. -/
theorem length_interleaveOnes {k : Nat} {w : List Nat}
    (hk : 3 <= k) (hlen : k - 2 <= w.length) :
    (interleaveOnes k w).length = w.length * (k - 1) + (k - 2) := by
  induction w with
  | nil => simp at hlen; omega
  | cons a rest ih =>
    by_cases hlt : rest.length < k - 2
    . have hlen_eq : rest.length + 1 = k - 2 := by simp at hlen; omega
      have hall : forall v : List Nat, v.length < k - 2 -> (interleaveOnes k v).length = v.length * k := by
        intro v hv
        induction v with
        | nil => simp [interleaveOnes]
        | cons x xs ihx =>
          simp only [List.length_cons] at hv |-
          have hxs : xs.length < k - 2 := by omega
          simp only [interleaveOnes, hxs, ite_true, List.cons_append, List.length_cons,
            List.length_append, List.length_replicate, ihx hxs]
          have : (xs.length + 1) * k = xs.length * k + k := Nat.succ_mul _ _
          omega
      simp only [interleaveOnes, hlt, ite_true, List.cons_append, List.length_cons,
        List.length_append, List.length_replicate, hall rest hlt]
      have h1 : (rest.length + 1) * (k - 1) + (k - 2) = (k - 2) * k := by
        rw [hlen_eq]
        have heq : (k - 2) * (k - 1 + 1) = (k - 2) * (k - 1) + (k - 2) := Nat.mul_succ _ _
        have hk1 : k - 1 + 1 = k := by omega
        rw [hk1] at heq; omega
      have h2 : (rest.length + 1) * k = rest.length * k + k := Nat.succ_mul _ _
      rw [hlen_eq] at h2; omega
    . simp only [interleaveOnes, hlt, ite_false, List.cons_append, List.length_cons,
        List.length_append, List.length_replicate, ih (by omega)]
      have h1 : (rest.length + 1) * (k - 1) = rest.length * (k - 1) + (k - 1) := Nat.succ_mul _ _
      omega

/-- Every element of `interleaveOnes k w` is `1` or an element of `w`. -/
theorem wordOver_interleaveOnes {n k : Nat} {w : List Nat}
    (hn : 1 <= n) (hw : WordOver n w) : WordOver n (interleaveOnes k w) := by
  induction w with
  | nil => intro a hm; cases hm
  | cons a rest ih =>
    intro x hm
    simp only [interleaveOnes, List.cons_append] at hm
    cases hm with
    | head => exact hw a (List.Mem.head rest)
    | tail _ h1 =>
      cases List.mem_append.mp h1 with
      | inl hrep => rw [List.eq_of_mem_replicate hrep]; omega
      | inr hrest => exact ih (fun b hb => hw b (List.Mem.tail a hb)) x hrest

/-- Every consecutive run of `1`s inside `interleaveOnes k w` has length at most `k - 1`
    when `k >= 2` and all letters of `w` are `>= 2`. -/
theorem no_ones_k_factor_interleaveOnes {k : Nat} {w : List Nat}
    (hk : 2 <= k) (hno1 : forall a, List.Mem a w -> 2 <= a) :
    Not (IsFactor (List.replicate k 1) (interleaveOnes k w)) := by
  induction w with
  | nil =>
    intro hf
    cases hf with
    | intro pre h =>
      cases h with
      | intro suf heq => have hl := congrArg List.length heq; simp [interleaveOnes] at hl; omega
  | cons a rest ih =>
    intro hf
    have ha : 2 <= a := hno1 a (List.Mem.head rest)
    have hrest : forall b, List.Mem b rest -> 2 <= b := fun b hb => hno1 b (List.Mem.tail a hb)
    let r := if rest.length < k - 2 then k - 1 else k - 2
    have hr_lt : r < k := by simp only [r]; split <;> omega
    cases hf with
    | intro pre h =>
      cases h with
      | intro suf heq =>
        have heq' : pre ++ List.replicate k 1 ++ suf = a :: (List.replicate r 1 ++ interleaveOnes k rest) := by
          simpa [interleaveOnes, r, List.append_assoc] using heq
        cases pre with
        | nil =>
          cases hk_eq : k with
          | zero => omega
          | succ k' =>
            rw [hk_eq, List.replicate_succ] at heq'
            simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq'
            omega
        | cons p0 pre' =>
          simp only [List.cons_append, List.cons.injEq] at heq'
          have htail : pre' ++ List.replicate k 1 ++ suf = List.replicate r 1 ++ interleaveOnes k rest :=
            heq'.2
          by_cases hge : r <= pre'.length
          . have hdrop := congrArg (List.drop r) htail
            have hrhs : (List.replicate r 1 ++ interleaveOnes k rest).drop r = interleaveOnes k rest := by
              rw [List.drop_append, List.drop_of_length_le (by simp), List.length_replicate,
                Nat.sub_self, List.drop_zero, List.nil_append]
            have hlhs : (pre' ++ List.replicate k 1 ++ suf).drop r = pre'.drop r ++ List.replicate k 1 ++ suf := by
              rw [List.append_assoc, List.drop_append]
              have h0 : r - pre'.length = 0 := by omega
              rw [h0, List.drop_zero, List.append_assoc]
            rw [hlhs, hrhs] at hdrop
            exact ih hrest (Exists.intro (pre'.drop r) (Exists.intro suf hdrop))
          . cases rest with
            | nil => have hl := congrArg List.length htail; simp [interleaveOnes] at hl; omega
            | cons b rest' =>
              have hb : 2 <= b := hrest b (List.Mem.head rest')
              have htail2 : pre' ++ List.replicate k 1 ++ suf =
                  List.replicate r 1 ++ (b :: (List.replicate (if rest'.length < k - 2 then k - 1 else k - 2) 1 ++
                    interleaveOnes k rest')) := by
                simpa [interleaveOnes, List.append_assoc] using htail
              have hidx_lt : r < (pre' ++ List.replicate k 1 ++ suf).length := by rw [htail2]; simp
              have hget_rhs : (pre' ++ List.replicate k 1 ++ suf)[r]'hidx_lt = b := by
                have hq := congrArg (fun l => l[r]?) htail2
                have hl : (pre' ++ List.replicate k 1 ++ suf)[r]? =
                    some ((pre' ++ List.replicate k 1 ++ suf)[r]'hidx_lt) :=
                  List.getElem?_eq_getElem hidx_lt
                have hr : (List.replicate r 1 ++
                    (b :: (List.replicate (if rest'.length < k - 2 then k - 1 else k - 2) 1 ++
                      interleaveOnes k rest')))[r]? = some b := by
                  rw [List.getElem?_append_right (by simp)]; simp
                rw [hl, hr] at hq
                exact Option.some.inj hq
              have hidx_mid : r < (pre' ++ List.replicate k 1).length := by simp; omega
              have hget_lhs : (pre' ++ List.replicate k 1 ++ suf)[r]'hidx_lt = 1 := by
                rw [List.getElem_append_left hidx_mid, List.getElem_append_right (by omega)]; simp
              omega

private theorem build_spillover_blocks
    {k m : Nat} (hk : 3 <= k) (hm : 1 <= m)
    (initBlocks : List (List Nat)) (lastInit : List Nat) (x : Nat)
    (hlen_init : forall b, List.Mem b initBlocks -> b.length = m)
    (hlen_last : lastInit.length + 1 = m)
    (hno1_init : forall b, List.Mem b initBlocks -> forall a, List.Mem a b -> 2 <= a)
    (hno1_last : forall a, List.Mem a lastInit -> 2 <= a)
    (hx : 2 <= x) :
    exists newBlocks : List (List Nat),
      newBlocks.length = initBlocks.length + 1 /\
      newBlocks.flatten =
        List.replicate ((k - 2) - (initBlocks.flatten.length + lastInit.length)) 1 ++
        interleaveOnes k (initBlocks.flatten ++ lastInit) ++ [x] /\
      (forall b, List.Mem b newBlocks -> count 1 b = m * (k - 2)) /\
      newBlocks.map (List.filter (fun a => a != 1)) = initBlocks ++ [lastInit ++ [x]] := by
  induction initBlocks with
  | nil =>
    let bLast := List.replicate ((k - 2) - lastInit.length) 1 ++ interleaveOnes k lastInit ++ [x]
    refine Exists.intro [bLast] (And.intro rfl (And.intro (by simp [bLast]) (And.intro ?_ ?_)))
    . intro b hb
      cases hb with
      | head =>
        have hcnt_int : count 1 (interleaveOnes k lastInit) =
            lastInit.length * (k - 2) + Nat.min lastInit.length (k - 2) := by
          rw [interleaveOnes_eq_preInterleave_zero]
          simpa using count_one_preInterleave (tailLen := 0) hk hno1_last
        have hx1 : Not (x = 1) := by omega
        simp only [bLast, count_append, count_replicate, ite_true, count_singleton, hx1,
          ite_false, Nat.add_zero, hcnt_int, Nat.min_def]
        have hm_mul : m * (k - 2) = lastInit.length * (k - 2) + (k - 2) := by
          rw [<- hlen_last, Nat.succ_mul]
        split <;> omega
      | tail _ h => cases h
    . have hfilt_int : (interleaveOnes k lastInit).filter (fun a => a != 1) = lastInit := by
        rw [interleaveOnes_eq_preInterleave_zero]; exact filter_ne_one_preInterleave hno1_last
      have hfx : (x != 1) = true := bne_iff_ne.mpr (by omega)
      simp [bLast, hfilt_int, hfx]
  | cons b rest ih =>
    have hb_len : b.length = m := hlen_init b (List.Mem.head rest)
    have hb_no1 : forall a, List.Mem a b -> 2 <= a := hno1_init b (List.Mem.head rest)
    cases ih (fun b' hb' => hlen_init b' (List.Mem.tail b hb'))
      (fun b' hb' => hno1_init b' (List.Mem.tail b hb')) with
    | intro restNew hrest =>
      let .intro hrest_len (.intro hrest_flat (.intro hrest_cnt hrest_filt)) := hrest
      let tailLen := rest.flatten.length + lastInit.length
      have hsplit_int : interleaveOnes k ((b :: rest).flatten ++ lastInit) =
          preInterleave k tailLen b ++ interleaveOnes k (rest.flatten ++ lastInit) := by
        simp only [List.flatten_cons, List.append_assoc]
        rw [interleaveOnes_append]; simp [tailLen]
      let r := if tailLen < k - 2 then k - 1 else k - 2
      cases preInterleave_ends_with_ones (k := k) (tailLen := tailLen) (u := b) (by omega) with
      | intro p hp =>
        let carryIn := (k - 2) - (b.length + tailLen)
        let carryOut := (k - 2) - tailLen
        have hcarry_le_r : carryOut <= r := by simp only [carryOut, r]; split <;> omega
        have hrep_split : List.replicate r 1 =
            List.replicate (r - carryOut) 1 ++ List.replicate carryOut 1 := by
          rw [<- replicate_add]; congr 1; omega
        let bNew := List.replicate carryIn 1 ++ p ++ List.replicate (r - carryOut) 1
        refine Exists.intro (bNew :: restNew) (And.intro (by simp [hrest_len])
          (And.intro ?_ (And.intro ?_ ?_)))
        . rw [hsplit_int, hp, hrep_split]
          have hlen_eq : (b :: rest).flatten.length + lastInit.length = b.length + tailLen := by
            simp [tailLen, Nat.add_assoc]
          rw [hlen_eq]
          simp only [List.flatten_cons, hrest_flat, bNew, carryIn, carryOut, tailLen, List.append_assoc]
        . intro u hu
          cases hu with
          | head =>
            have hcnt_pre : count 1 (preInterleave k tailLen b) =
                m * (k - 2) + Nat.min m carryOut := by
              rw [count_one_preInterleave hk hb_no1, hb_len]
            have hcnt_p : count 1 p + r = m * (k - 2) + Nat.min m carryOut := by
              have h1 := congrArg (count 1) hp
              simp only [count_append, count_replicate, ite_true] at h1
              rw [hcnt_pre] at h1; exact h1.symm
            simp only [bNew, count_append, count_replicate, ite_true, carryIn, carryOut,
              hb_len, Nat.min_def] at hcnt_p |-
            split at hcnt_p <;> omega
          | tail _ hmr => exact hrest_cnt u hmr
        . have hfilt_pre : (preInterleave k tailLen b).filter (fun a => a != 1) = b :=
            filter_ne_one_preInterleave hb_no1
          have hfilt_p : p.filter (fun a => a != 1) = b := by
            have h1 := congrArg (List.filter (fun a => a != 1)) hp
            simp only [List.filter_append, filter_ne_replicate_self, List.append_nil] at h1
            rw [<- h1, hfilt_pre]
          simp [bNew, hfilt_p, hrest_filt]

/-- Recursive construction of the Theorem 10 word `X_{n,k}` (`k >= 3`, `n >= 1`). -/
def expCrucialWord : Nat -> Nat -> List Nat
  | 0, _ => []
  | 1, k => List.replicate (k - 1) 1
  | n + 2, k => interleaveOnes k ((expCrucialWord (n + 1) k).map (fun a => a + 1))

/-- `expCrucialWord n k` lies over `{1, ..., n}` for `n >= 1`. -/
theorem expCrucialWord_wordOver {n k : Nat} (hn : 1 <= n) :
    WordOver n (expCrucialWord n k) := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => intro a hm; rw [List.eq_of_mem_replicate hm]; omega
    | succ r =>
      have hw1 : WordOver (r + 2) ((expCrucialWord (r + 1) k).map (fun a => a + 1)) := by
        intro a hm
        cases List.mem_map.mp hm with
        | intro b hb => rw [<- hb.2]; have := ih (by omega) b hb.1; omega
      exact wordOver_interleaveOnes (by omega) hw1

/-- Exact length of `expCrucialWord n k`: `k * (k - 1) ^ (n - 1) - 1` for `n >= 1, k >= 3`. -/
theorem expCrucialWord_length {n k : Nat} (hn : 1 <= n) (hk : 3 <= k) :
    (expCrucialWord n k).length = k * (k - 1) ^ (n - 1) - 1 := by
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => simp [expCrucialWord]
    | succ r =>
      have ihr := ih (by omega)
      simp only [Nat.add_sub_cancel] at ihr |-
      have hpow_ge : 1 <= (k - 1) ^ r := Nat.one_le_pow r (k - 1) (by omega)
      have hlen_ge : k - 2 <= ((expCrucialWord (r + 1) k).map (fun a => a + 1)).length := by
        rw [List.length_map, ihr]
        have := Nat.le_mul_of_pos_right k (by omega : 0 < (k - 1) ^ r)
        omega
      simp only [expCrucialWord]
      rw [length_interleaveOnes hk hlen_ge, List.length_map, ihr]
      have hpow_succ : (k - 1) ^ (r + 1) = (k - 1) ^ r * (k - 1) := Nat.pow_succ _ _
      have hge1 : 1 <= k * (k - 1) ^ r := by
        have := Nat.le_mul_of_pos_right k hpow_ge; omega
      have hmul : (k * (k - 1) ^ r - 1) * (k - 1) + (k - 1) = k * (k - 1) ^ (r + 1) := by
        have hks : (k * (k - 1) ^ r - 1) + 1 = k * (k - 1) ^ r := Nat.sub_add_cancel hge1
        rw [<- Nat.add_one_mul, hks, hpow_succ, Nat.mul_assoc]
      omega

/-- Every `expCrucialWord n k` (`n >= 1, k >= 3`) is crucial for abelian `k`-powers. -/
theorem expCrucialWord_crucial {n k : Nat} (hn : 1 <= n) (hk : 3 <= k) :
    IsCrucial n k (expCrucialWord n k) := by
  refine And.intro (expCrucialWord_wordOver hn) (And.intro ?_ ?_)
  . induction n with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        intro p hf hpow
        have hge := isAbelianKPower_length_ge hpow
        cases hf with
        | intro pre h =>
          cases h with
          | intro suf heq =>
            have hl := congrArg List.length heq
            simp only [expCrucialWord, List.length_append, List.length_replicate] at hl
            omega
      | succ r =>
        intro p hf hpow
        let Y := (expCrucialWord (r + 1) k).map (fun a => a + 1)
        have hY_no1 : forall a, List.Mem a Y -> 2 <= a := fun a hm => by
          cases List.mem_map.mp hm with
          | intro b hb =>
            rw [<- hb.2]
            have := (expCrucialWord_wordOver (k := k) (by omega) b hb.1).1; omega
        by_cases hfilt_pos : 0 < (p.filter (fun a => a != 1)).length
        . have hfilt_pow := isAbelianKPower_filter (fun a => a != 1) hpow hfilt_pos
          have hfilt_fac : IsFactor (p.filter (fun a => a != 1)) Y := by
            have h1 := isFactor_filter (fun a => a != 1) hf
            have hYeq : (interleaveOnes k Y).filter (fun a => a != 1) = Y := by
              rw [interleaveOnes_eq_preInterleave_zero]; exact filter_ne_one_preInterleave hY_no1
            simpa [expCrucialWord, Y, hYeq] using h1
          have hmap_pow := isAbelianKPower_map (fun a => a - 1) hfilt_pow
          have hmap_fac : IsFactor ((p.filter (fun a => a != 1)).map (fun a => a - 1))
              (expCrucialWord (r + 1) k) := by
            have h1 := isFactor_map (fun a => a - 1) hfilt_fac
            have hYback : Y.map (fun a => a - 1) = expCrucialWord (r + 1) k := by
              simp only [Y, List.map_map]
              have hcomp : (fun x => (fun a : Nat => a - 1) ((fun a : Nat => a + 1) x)) = id := by
                funext a; simp
              have hid : (expCrucialWord (r + 1) k).map id = expCrucialWord (r + 1) k := List.map_id _
              rw [Function.comp_def, hcomp]
              exact hid
            rw [hYback] at h1; exact h1
          exact ih (by omega) _ hmap_fac hmap_pow
        . have hfilt_zero : (p.filter (fun a => a != 1)).length = 0 := by omega
          have hall1 : forall a, List.Mem a p -> a = 1 := fun a hm => by
            by_cases ha1 : a = 1
            . exact ha1
            . exfalso
              have hne : (a != 1) = true := bne_iff_ne.mpr ha1
              have hmf : List.Mem a (p.filter (fun z => z != 1)) := List.mem_filter.mpr (And.intro hm hne)
              have hpos := (count_pos_iff_mem a (p.filter (fun z => z != 1))).mpr hmf
              have hle := count_le_length a (p.filter (fun z => z != 1))
              omega
          have hp_eq : p = List.replicate p.length 1 :=
            List.eq_replicate_iff.mpr (And.intro rfl hall1)
          have hp_ge : k <= p.length := isAbelianKPower_length_ge hpow
          have hrep_fac : IsFactor (List.replicate k 1) p :=
            Exists.intro [] (Exists.intro (List.replicate (p.length - k) 1) (by
              rw [List.nil_append, <- replicate_add]
              have : k + (p.length - k) = p.length := by omega
              rw [this]; exact hp_eq.symm))
          exact no_ones_k_factor_interleaveOnes (by omega) hY_no1 (isFactor_trans hrep_fac hf)
  . induction n with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        intro x hx1 hxle
        have hx : x = 1 := by omega
        subst hx
        refine Exists.intro (expCrucialWord 1 k ++ [1]) (And.intro (Exists.intro [] rfl) ?_)
        have heq : expCrucialWord 1 k ++ [1] = List.replicate k 1 := by
          simp only [expCrucialWord]; rw [<- List.replicate_succ', Nat.sub_add_cancel (by omega)]
        rw [heq]; exact isAbelianKPower_replicate k 1
      | succ r =>
        intro x hx1 hxle
        let Y := (expCrucialWord (r + 1) k).map (fun a => a + 1)
        have hY_pos : 0 < Y.length := by
          rw [List.length_map, expCrucialWord_length (by omega) hk]
          simp only [Nat.add_sub_cancel]
          have hpow := Nat.one_le_pow r (k - 1) (by omega)
          have := Nat.le_mul_of_pos_right k hpow; omega
        by_cases hx1_eq : x = 1
        . subst hx1_eq
          have hends := preInterleave_ends_with_ones (k := k) (tailLen := 0) (u := Y) hY_pos
          have hlt : 0 < k - 2 := by omega
          simp only [hlt, ite_true] at hends
          cases hends with
          | intro pref hpref =>
            rw [<- interleaveOnes_eq_preInterleave_zero] at hpref
            refine Exists.intro (List.replicate k 1) (And.intro (Exists.intro pref ?_)
              (isAbelianKPower_replicate k 1))
            show pref ++ List.replicate k 1 = interleaveOnes k Y ++ [1]
            rw [hpref, List.append_assoc]
            congr 1
            rw [<- List.replicate_succ', Nat.sub_add_cancel (by omega)]
        . have hx_ge2 : 2 <= x := by omega
          cases ih (by omega) (x - 1) (by omega) (by omega) with
          | intro t ht =>
            have ht_pos : 0 < t.length := by have := isAbelianKPower_length_ge ht.2; omega
            cases suffix_append_singleton_of_pos ht.1 ht_pos with
            | intro s hs =>
              have hpow_s := ht.2; rw [hs.2] at hpow_s
              have hpow_up : IsAbelianKPower k (s.map (fun a => a + 1) ++ [x]) := by
                have hmap := isAbelianKPower_map (fun a => a + 1) hpow_s
                have hx_eq : (x - 1) + 1 = x := by omega
                simpa [hx_eq] using hmap
              cases hpow_up with
              | intro blocks hbl =>
                cases hbl with
                | intro b0 hb0 =>
                  let .intro hblen (.intro hb0_pos (.intro hbsp hbflat)) := hb0
                  cases list_split_last (l := blocks) (by omega) with
                  | intro initBlocks hinit =>
                    cases hinit with
                    | intro lastBlock hblocks_eq =>
                      have hinit_len : initBlocks.length = k - 1 := by
                        have hl := congrArg List.length hblocks_eq; simp at hl; omega
                      have hlast_mem : List.Mem lastBlock blocks := by
                        rw [hblocks_eq]; exact List.mem_append_right _ (List.Mem.head [])
                      have hlast_len : lastBlock.length = b0.length := (hbsp lastBlock hlast_mem).length_eq
                      have hflat_split : initBlocks.flatten ++ lastBlock = s.map (fun a => a + 1) ++ [x] := by
                        rw [<- hbflat, hblocks_eq, List.flatten_append]; simp
                      cases suffix_append_singleton_of_pos (Exists.intro initBlocks.flatten hflat_split)
                        (by omega) with
                      | intro lastInit hlast =>
                        have hlast_eq : lastBlock = lastInit ++ [x] := hlast.2
                        have hs_eq : s.map (fun a => a + 1) = initBlocks.flatten ++ lastInit := by
                          rw [hlast_eq, <- List.append_assoc] at hflat_split
                          exact (append_singleton_inj hflat_split).1.symm
                        have hinit_mem : forall b, List.Mem b initBlocks -> List.Mem b blocks := fun b hb => by
                          rw [hblocks_eq]; exact List.mem_append_left [lastBlock] hb
                        have hno1_s : forall a, List.Mem a (s.map (fun z => z + 1)) -> 2 <= a := fun a hm => by
                          cases List.mem_map.mp hm with
                          | intro b hb =>
                            rw [<- hb.2]
                            have hws := wordOver_of_isSuffix (expCrucialWord_wordOver (k := k) (by omega)) hs.1
                            have := (hws b hb.1).1; omega
                        have hno1_init : forall b, List.Mem b initBlocks -> forall a, List.Mem a b -> 2 <= a :=
                          fun b hb a ha => hno1_s a (by
                            rw [hs_eq]
                            exact List.mem_append_left lastInit
                              (List.mem_flatten.mpr (Exists.intro b (And.intro hb ha))))
                        have hno1_last : forall a, List.Mem a lastInit -> 2 <= a := fun a ha =>
                          hno1_s a (by rw [hs_eq]; exact List.mem_append_right initBlocks.flatten ha)
                        have hlen_lastInit : lastInit.length + 1 = b0.length := by
                          have hl := congrArg List.length hlast_eq; simp at hl; omega
                        cases build_spillover_blocks hk hb0_pos initBlocks lastInit x
                          (fun b hb => (hbsp b (hinit_mem b hb)).length_eq)
                          hlen_lastInit hno1_init hno1_last hx_ge2 with
                        | intro newBlocks hnb =>
                          let .intro hnb_len (.intro hnb_flat (.intro hnb_cnt hnb_filt)) := hnb
                          have htot_len : initBlocks.flatten.length + lastInit.length = k * b0.length - 1 := by
                            rw [length_flatten_const b0.length initBlocks
                              (fun b hb => (hbsp b (hinit_mem b hb)).length_eq), hinit_len]
                            have hmul : (k - 1) * b0.length + b0.length = k * b0.length := by
                              rw [<- Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
                            omega
                          have hcarry_zero : (k - 2) - (initBlocks.flatten.length + lastInit.length) = 0 := by
                            rw [htot_len]; have := Nat.le_mul_of_pos_right k hb0_pos; omega
                          rw [hcarry_zero, List.replicate_zero, List.nil_append, <- hs_eq] at hnb_flat
                          have hnb_len_k : newBlocks.length = k := by omega
                          have hnb_ne : Not (newBlocks = []) := fun hnil => by subst hnil; simp at hnb_len_k; omega
                          let nb0 := newBlocks.head hnb_ne
                          have hnb_sp : forall b, List.Mem b newBlocks -> SameParikh b nb0 := by
                            have hall_filt : forall b, List.Mem b newBlocks ->
                                SameParikh (b.filter (fun a => a != 1)) b0 := fun b hb => by
                              have hmem_map :
                                  List.Mem (b.filter (fun a => a != 1)) (initBlocks ++ [lastInit ++ [x]]) := by
                                rw [<- hnb_filt]; exact List.mem_map.mpr (Exists.intro b (And.intro hb rfl))
                              rw [<- hlast_eq, <- hblocks_eq] at hmem_map
                              exact hbsp _ hmem_map
                            intro b hb a
                            by_cases ha1 : a = 1
                            . subst ha1; rw [hnb_cnt b hb, hnb_cnt nb0 (List.head_mem hnb_ne)]
                            . have h1 := count_filter_ne 1 a b
                              have h2 := count_filter_ne 1 a nb0
                              simp only [ha1, ite_false] at h1 h2
                              rw [<- h1, <- h2]
                              exact ((hall_filt b hb).trans (hall_filt nb0 (List.head_mem hnb_ne)).symm) a
                          have hnb0_pos : 0 < nb0.length := by
                            have h1 := hnb_cnt nb0 (List.head_mem hnb_ne)
                            have hle := count_le_length 1 nb0
                            have hmul_pos := Nat.mul_pos hb0_pos (by omega : 0 < k - 2)
                            omega
                          have hpow_res : IsAbelianKPower k (interleaveOnes k (s.map (fun a => a + 1)) ++ [x]) :=
                            Exists.intro newBlocks (Exists.intro nb0
                              (And.intro hnb_len_k (And.intro hnb0_pos (And.intro hnb_sp hnb_flat))))
                          refine Exists.intro (interleaveOnes k (s.map (fun a => a + 1)) ++ [x])
                            (And.intro ?_ hpow_res)
                          cases hs.1 with
                          | intro pre_s hpre_s =>
                            refine Exists.intro
                              (preInterleave k (s.map (fun a => a + 1)).length (pre_s.map (fun a => a + 1))) ?_
                            simp only [expCrucialWord, <- List.append_assoc]
                            congr 1
                            rw [<- interleaveOnes_append, <- List.map_append, hpre_s]

/-- Theorem 10 (Section 3.1, p. 90): for all `n >= 1` and `k >= 3`, there exists a crucial
    abelian `k`-power-free word over `{1, ..., n}` of length `k * (k - 1) ^ (n - 1) - 1`. -/
theorem theorem10_exp_upper_bound {n k : Nat} (hn : 1 <= n) (hk : 3 <= k) :
    exists w, IsCrucial n k w /\ w.length = k * (k - 1) ^ (n - 1) - 1 :=
  Exists.intro (expCrucialWord n k) (And.intro (expCrucialWord_crucial hn hk) (expCrucialWord_length hn hk))

/-- Theorem 1 (Section 2.1, p. 85): for all `n >= 1`, there exists a crucial abelian
    cube-free word over `{1, ..., n}` of length `3 * 2 ^ (n - 1) - 1`. -/
theorem theorem1_cube_exp_upper_bound {n : Nat} (hn : 1 <= n) :
    exists w, IsCrucial n 3 w /\ w.length = 3 * 2 ^ (n - 1) - 1 :=
  theorem10_exp_upper_bound hn (Nat.le_refl 3)

end GlenH10
