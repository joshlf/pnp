/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Prefix-Sum Words and the Free Monoid of Zero-Sum Words (Saarela, STACS 2017)

This module provides the standalone, pure-`Int` Lean 4 stdlib foundation for:
- Aleksi Saarela, *"Word Equations Where a Power Equals a Product of Powers"*,
  *34th Symposium on Theoretical Aspects of Computer Science (STACS 2017)*,
  LIPIcs Vol. 66, Article 55, pp. 55:1-55:9 (`doi:10.4230/LIPIcs.STACS.2017.55`).

## Contents

1. **Words, Powers, Products, Commutation, and Injective Relabeling (Section 1):**
   - `wordPow`, `wordProd`, `powerProd`, `WordsCommute`, `AllCommute`, `SatisfiesPowerEq`,
     and finite-vocabulary injective indexing `idxIn` preserving word equations and commutation.
2. **Weight Sums, Word Extrema, and Prefix-Sum Words `psw_r` (Section 2):**
   - Pure `Int` weight sum `weightSum`, zero-sum predicate `IsZeroSum`, all-zeros predicate
     `IsAllZeros`, nonempty extrema `wordMax` and `wordMin`, and shifted prefix-sum transform
     `pswShift` / `psw` with injectivity (on words and on shifts of nonempty words),
     concatenation, power, and power-product formulas (Eqs. (4) and (6)).
3. **Integer-Scaled Zero-Sum Normalization (Lemma 3, Section 3):**
   - Exact integer scaling `h(a) = |w| * a - weightSum w` (`zeroSumMapLetter`, `zeroSumNormalize`),
     eliminating real and rational arithmetic while preserving equations, lengths, and commutation.
4. **Constructive Free Monoid of Zero-Sum Words (Lemma 4, Section 4):**
   - Minimal zero-sum basis `IsMinimalZeroSum`, prefix-code uniqueness
     (`minimalZeroSum_prefix_code`, `zeroSum_factorization_unique`), and computable left-to-right
     factorization `zeroSumFactor` forming a monoid isomorphism onto lists of minimal factors.
5. **Finite-Vocabulary Zero-Sum Compression (Lemma 6, Section 5):**
   - `compressWord` and `lemma6_zeroSum_compression`, compressing non-unary zero-sum tuples into
     pure `Int` words with strictly smaller length `|y_0| < |x_0|` while preserving the solution
     set `K(x_0, ..., x_n)` and pairwise commutation.
-/

set_option autoImplicit false

namespace PNP.Saarela17PrefixSumAndZeroSumMonoidCore

/-! ## Section 1: Words, Powers, Products, Commutation, and Injective Relabeling -/

/-- The `k`-th power `w^k` of a word `w`, defined by repeated left concatenation. -/
def wordPow {alpha : Type} (w : List alpha) : Nat -> List alpha
  | 0 => []
  | k + 1 => w ++ wordPow w k

/-- Concatenation `x_1 ... x_n` of a list of words. -/
def wordProd {alpha : Type} : List (List alpha) -> List alpha
  | [] => []
  | x :: xs => x ++ wordProd xs

/-- Power product `x_1^k ... x_n^k` of a list of words at exponent `k`. -/
def powerProd {alpha : Type} : List (List alpha) -> Nat -> List alpha
  | [], _ => []
  | x :: xs, k => wordPow x k ++ powerProd xs k

/-- Two words `u` and `v` commute when `u ++ v = v ++ u`. -/
def WordsCommute {alpha : Type} (u v : List alpha) : Prop :=
  u ++ v = v ++ u

/-- A list of words pairwise commutes when every pair of members commutes. -/
def AllCommute {alpha : Type} (ws : List (List alpha)) : Prop :=
  forall u, Membership.mem ws u -> forall v, Membership.mem ws v -> WordsCommute u v

/-- Positive-exponent membership `k in K(x_0, x_1, ..., x_n)`: `k >= 1` and `x_0^k = x_1^k ... x_n^k`. -/
def SatisfiesPowerEq {alpha : Type} (x0 : List alpha) (xs : List (List alpha)) (k : Nat) : Prop :=
  1 <= k /\ wordPow x0 k = powerProd xs k

/-- The first power of any word is the word itself. -/
theorem wordPow_one {alpha : Type} (w : List alpha) : wordPow w 1 = w := by
  simp [wordPow]

/-- Any power of the empty word is empty. -/
theorem wordPow_nil {alpha : Type} (k : Nat) : wordPow ([] : List alpha) k = [] := by
  induction k with
  | zero => rfl
  | succ k ih => simp [wordPow, ih]

/-- Exponent addition law `w^(a + b) = w^a ++ w^b`. -/
theorem wordPow_add {alpha : Type} (w : List alpha) (a b : Nat) :
    wordPow w (a + b) = wordPow w a ++ wordPow w b := by
  induction a with
  | zero => simp [wordPow]
  | succ a ih => rw [Nat.succ_add, wordPow, ih, wordPow, List.append_assoc]

/-- Right-unfolding of `wordPow`: `w^(k + 1) = w^k ++ w`. -/
theorem wordPow_succ_right {alpha : Type} (w : List alpha) (k : Nat) :
    wordPow w (k + 1) = wordPow w k ++ w := by
  rw [wordPow_add, wordPow_one]

/-- Every word commutes with all of its own powers. -/
theorem wordPow_comm_self {alpha : Type} (w : List alpha) (k : Nat) :
    w ++ wordPow w k = wordPow w k ++ w := by
  rw [<- wordPow_succ_right]; rfl

/-- Length of `w^k` is `k * |w|`. -/
theorem wordPow_length {alpha : Type} (w : List alpha) (k : Nat) :
    (wordPow w k).length = k * w.length := by
  induction k with
  | zero => simp [wordPow]
  | succ k ih => rw [wordPow, List.length_append, ih, Nat.succ_mul]; omega

/-- A positive power `w^k` (`k >= 1`) is empty if and only if `w` is empty. -/
theorem wordPow_eq_nil_iff {alpha : Type} (w : List alpha) {k : Nat} (hk : 1 <= k) :
    wordPow w k = [] <-> w = [] := by
  constructor
  . intro h
    cases k with
    | zero => omega
    | succ k' => exact (List.append_eq_nil_iff.mp h).1
  . intro h; subst h; exact wordPow_nil k

/-- Letter morphisms commute with `wordPow`. -/
theorem wordPow_map {alpha beta : Type} (f : alpha -> beta) (w : List alpha) (k : Nat) :
    (wordPow w k).map f = wordPow (w.map f) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [wordPow, List.map_append, ih, wordPow]

/-- Iterated power law `(w^a)^b = w^(a * b)`. -/
theorem wordPow_mul {alpha : Type} (w : List alpha) (a b : Nat) :
    wordPow (wordPow w a) b = wordPow w (a * b) := by
  induction b with
  | zero => simp [wordPow]
  | succ b ih => rw [wordPow, ih, Nat.mul_succ, Nat.add_comm, wordPow_add]

/-- Letter membership in `w^k` for `k >= 1` coincides with membership in `w`. -/
theorem mem_wordPow_iff {alpha : Type} (w : List alpha) {k : Nat} (hk : 1 <= k) (a : alpha) :
    Membership.mem (wordPow w k) a <-> Membership.mem w a := by
  cases k with
  | zero => omega
  | succ k' =>
    induction k' with
    | zero => simp [wordPow]
    | succ m ih =>
      rw [wordPow, List.mem_append, ih (by omega)]
      exact or_self_iff

/-- Concatenation law for `wordProd`. -/
theorem wordProd_append {alpha : Type} (xs ys : List (List alpha)) :
    wordProd (xs ++ ys) = wordProd xs ++ wordProd ys := by
  induction xs with
  | nil => simp [wordProd]
  | cons x xs ih => simp [wordProd, ih, List.append_assoc]

/-- Letter morphisms distribute over `wordProd`. -/
theorem wordProd_map {alpha beta : Type} (f : alpha -> beta) (xs : List (List alpha)) :
    (wordProd xs).map f = wordProd (xs.map (List.map f)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [wordProd, List.map_append, ih]

/-- Membership in `wordProd xs` is equivalent to membership in some factor `x in xs`. -/
theorem mem_wordProd_iff {alpha : Type} (xs : List (List alpha)) (a : alpha) :
    Membership.mem (wordProd xs) a <-> exists x, Membership.mem xs x /\ Membership.mem x a := by
  induction xs with
  | nil => simp [wordProd]
  | cons x xs ih =>
    rw [wordProd, List.mem_append, ih]
    constructor
    . intro h
      cases h with
      | inl hx => exact Exists.intro x (And.intro List.mem_cons_self hx)
      | inr hxs =>
        cases hxs with
        | intro y hy => exact Exists.intro y (And.intro (List.mem_cons_of_mem x hy.1) hy.2)
    . intro h
      cases h with
      | intro y hy =>
        cases List.mem_cons.mp hy.1 with
        | inl heq => subst heq; exact Or.inl hy.2
        | inr hmem => exact Or.inr (Exists.intro y (And.intro hmem hy.2))

/-- Length of `wordProd xs` equals the sum of factor lengths. -/
theorem wordProd_length {alpha : Type} (xs : List (List alpha)) :
    (wordProd xs).length = (xs.map List.length).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [wordProd, List.length_append, ih]

/-- Power product at exponent `0` is always empty. -/
theorem powerProd_zero {alpha : Type} (xs : List (List alpha)) : powerProd xs 0 = [] := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [powerProd, wordPow, ih]

/-- Power product at exponent `1` equals `wordProd`. -/
theorem powerProd_one {alpha : Type} (xs : List (List alpha)) : powerProd xs 1 = wordProd xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [powerProd, wordProd, wordPow_one, ih]

/-- Concatenation law for `powerProd`. -/
theorem powerProd_append {alpha : Type} (xs ys : List (List alpha)) (k : Nat) :
    powerProd (xs ++ ys) k = powerProd xs k ++ powerProd ys k := by
  induction xs with
  | nil => simp [powerProd]
  | cons x xs ih => simp [powerProd, ih, List.append_assoc]

/-- Letter morphisms commute with `powerProd`. -/
theorem powerProd_map {alpha beta : Type} (f : alpha -> beta)
    (xs : List (List alpha)) (k : Nat) :
    (powerProd xs k).map f = powerProd (xs.map (List.map f)) k := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [powerProd, List.map_append, wordPow_map, ih]

/-- Letter membership in `powerProd xs k` for `k >= 1` coincides with membership in `wordProd xs`. -/
theorem mem_powerProd_iff {alpha : Type} (xs : List (List alpha)) {k : Nat} (hk : 1 <= k)
    (a : alpha) :
    Membership.mem (powerProd xs k) a <->
      exists x, Membership.mem xs x /\ Membership.mem x a := by
  induction xs with
  | nil => simp [powerProd]
  | cons x xs ih =>
    rw [powerProd, List.mem_append, mem_wordPow_iff x hk, ih]
    constructor
    . intro h
      cases h with
      | inl hx => exact Exists.intro x (And.intro List.mem_cons_self hx)
      | inr hxs =>
        cases hxs with
        | intro y hy => exact Exists.intro y (And.intro (List.mem_cons_of_mem x hy.1) hy.2)
    . intro h
      cases h with
      | intro y hy =>
        cases List.mem_cons.mp hy.1 with
        | inl heq => subst heq; exact Or.inl hy.2
        | inr hmem => exact Or.inr (Exists.intro y (And.intro hmem hy.2))

/-- Injectivity of `List.map f` on two words when `f` separates their letters. -/
theorem list_map_inj_on {alpha beta : Type} (f : alpha -> beta) (u v : List alpha)
    (hinj : forall a b, Membership.mem u a -> Membership.mem v b -> f a = f b -> a = b)
    (heq : u.map f = v.map f) :
    u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => simp at heq
  | cons a as ih =>
    cases v with
    | nil => simp at heq
    | cons b bs =>
      simp only [List.map_cons, List.cons.injEq] at heq
      have hab : a = b := hinj a b List.mem_cons_self List.mem_cons_self heq.1
      have htail : as = bs := ih bs
        (fun x y hx hy hxy => hinj x y (List.mem_cons_of_mem a hx) (List.mem_cons_of_mem b hy) hxy)
        heq.2
      rw [hab, htail]

/-- Equality of mapped words over a vocabulary where `f` is injective. -/
theorem list_map_eq_iff_of_inj_on {alpha beta : Type} (f : alpha -> beta)
    (vocab u v : List alpha)
    (hu : forall a, Membership.mem u a -> Membership.mem vocab a)
    (hv : forall b, Membership.mem v b -> Membership.mem vocab b)
    (hinj : forall a b, Membership.mem vocab a -> Membership.mem vocab b -> f a = f b -> a = b) :
    u.map f = v.map f <-> u = v := by
  constructor
  . exact list_map_inj_on f u v (fun a b ha hb hab => hinj a b (hu a ha) (hv b hb) hab)
  . intro h; rw [h]

/-- First-occurrence 0-based index of `a` in a finite vocabulary list `vocab`. -/
def idxIn {alpha : Type} [DecidableEq alpha] : List alpha -> alpha -> Nat
  | [], _ => 0
  | x :: xs, a => if a = x then 0 else 1 + idxIn xs a

/-- `idxIn vocab` is injective on all elements belonging to `vocab`. -/
theorem idxIn_inj {alpha : Type} [DecidableEq alpha] (vocab : List alpha) (a b : alpha)
    (ha : Membership.mem vocab a) (hb : Membership.mem vocab b)
    (heq : idxIn vocab a = idxIn vocab b) :
    a = b := by
  induction vocab with
  | nil => cases ha
  | cons x xs ih =>
    simp only [idxIn] at heq
    by_cases hax : a = x
    . by_cases hbx : b = x
      . exact hax.trans hbx.symm
      . simp [hax, hbx] at heq; omega
    . by_cases hbx : b = x
      . simp [hax, hbx] at heq
      . simp [hax, hbx] at heq
        have ha' : Membership.mem xs a := by
          cases List.mem_cons.mp ha with
          | inl h => exact absurd h hax
          | inr h => exact h
        have hb' : Membership.mem xs b := by
          cases List.mem_cons.mp hb with
          | inl h => exact absurd h hbx
          | inr h => exact h
        exact ih ha' hb' (by omega)

/-- Any letter map injective on the letters of `x0 :: xs` preserves `wordPow x0 k = powerProd xs k`. -/
theorem powerEq_map_iff {alpha beta : Type} (f : alpha -> beta)
    (vocab : List alpha) (x0 : List alpha) (xs : List (List alpha)) (k : Nat)
    (hsub : forall w, Membership.mem (x0 :: xs) w ->
      forall a, Membership.mem w a -> Membership.mem vocab a)
    (hinj : forall a b, Membership.mem vocab a -> Membership.mem vocab b -> f a = f b -> a = b) :
    wordPow (x0.map f) k = powerProd (xs.map (List.map f)) k <->
      wordPow x0 k = powerProd xs k := by
  rw [<- wordPow_map, <- powerProd_map]
  cases k with
  | zero => simp [wordPow, powerProd_zero]
  | succ k' =>
    apply list_map_eq_iff_of_inj_on f vocab
    . intro a ha
      exact hsub x0 List.mem_cons_self a ((mem_wordPow_iff x0 (by omega) a).mp ha)
    . intro b hb
      cases (mem_powerProd_iff xs (by omega) b).mp hb with
      | intro w hw => exact hsub w (List.mem_cons_of_mem x0 hw.1) b hw.2
    . exact hinj

/-- Any letter map injective on the letters of `x0 :: xs` preserves `SatisfiesPowerEq`. -/
theorem satisfiesPowerEq_map_iff {alpha beta : Type} (f : alpha -> beta)
    (vocab : List alpha) (x0 : List alpha) (xs : List (List alpha)) (k : Nat)
    (hsub : forall w, Membership.mem (x0 :: xs) w ->
      forall a, Membership.mem w a -> Membership.mem vocab a)
    (hinj : forall a b, Membership.mem vocab a -> Membership.mem vocab b -> f a = f b -> a = b) :
    SatisfiesPowerEq (x0.map f) (xs.map (List.map f)) k <-> SatisfiesPowerEq x0 xs k := by
  unfold SatisfiesPowerEq
  rw [powerEq_map_iff f vocab x0 xs k hsub hinj]

/-- Any letter map injective on the letters of `ws` preserves pairwise commutation `AllCommute`. -/
theorem allCommute_map_iff {alpha beta : Type} (f : alpha -> beta)
    (vocab : List alpha) (ws : List (List alpha))
    (hsub : forall w, Membership.mem ws w ->
      forall a, Membership.mem w a -> Membership.mem vocab a)
    (hinj : forall a b, Membership.mem vocab a -> Membership.mem vocab b -> f a = f b -> a = b) :
    AllCommute (ws.map (List.map f)) <-> AllCommute ws := by
  constructor
  . intro h u hu v hv
    have hmap : u.map f ++ v.map f = v.map f ++ u.map f :=
      h (u.map f) (List.mem_map_of_mem hu) (v.map f) (List.mem_map_of_mem hv)
    rw [<- List.map_append, <- List.map_append] at hmap
    exact (list_map_eq_iff_of_inj_on f vocab (u ++ v) (v ++ u)
      (fun a ha => by
        cases List.mem_append.mp ha with
        | inl h1 => exact hsub u hu a h1
        | inr h2 => exact hsub v hv a h2)
      (fun b hb => by
        cases List.mem_append.mp hb with
        | inl h1 => exact hsub v hv b h1
        | inr h2 => exact hsub u hu b h2)
      hinj).mp hmap
  . intro h u' hu' v' hv'
    cases List.mem_map.mp hu' with
    | intro u hu =>
      cases List.mem_map.mp hv' with
      | intro v hv =>
        rw [<- hu.2, <- hv.2]
        unfold WordsCommute
        rw [<- List.map_append, <- List.map_append, h u hu.1 v hv.1]

/-! ## Section 2: Weight Sums, Word Extrema, and Prefix-Sum Words `psw_r` -/

/-- Sum `Sigma(w)` of the integer letters of a word `w : List Int`. -/
def weightSum : List Int -> Int
  | [] => 0
  | a :: w => a + weightSum w

/-- A word `w : List Int` is zero-sum when `weightSum w = 0`. -/
def IsZeroSum (w : List Int) : Prop :=
  weightSum w = 0

/-- A word `w : List Int` is unary over `0` (`w in 0*`) when all of its letters equal `0`. -/
def IsAllZeros (w : List Int) : Prop :=
  forall a, Membership.mem w a -> a = 0

/-- `weightSum` is a monoid homomorphism from concatenation to integer addition. -/
theorem weightSum_append (u v : List Int) :
    weightSum (u ++ v) = weightSum u + weightSum v := by
  induction u with
  | nil => simp [weightSum]
  | cons a u ih => simp [weightSum, ih, Int.add_assoc]

/-- Weight sum of `w^k` is `k * weightSum w`. -/
theorem weightSum_wordPow (w : List Int) (k : Nat) :
    weightSum (wordPow w k) = (k : Int) * weightSum w := by
  induction k with
  | zero => simp [wordPow, weightSum]
  | succ k ih =>
    rw [wordPow, weightSum_append, ih, Int.natCast_add, Int.natCast_one,
      Int.add_mul, Int.one_mul, Int.add_comm]

/-- Weight sum of a power product `x_1^k ... x_n^k` is `k * weightSum (wordProd xs)`. -/
theorem weightSum_powerProd (xs : List (List Int)) (k : Nat) :
    weightSum (powerProd xs k) = (k : Int) * weightSum (wordProd xs) := by
  induction xs with
  | nil => simp [powerProd, wordProd, weightSum]
  | cons x xs ih =>
    rw [powerProd, weightSum_append, weightSum_wordPow, ih, wordProd, weightSum_append, Int.mul_add]

/-- A product of zero-sum words is zero-sum. -/
theorem weightSum_wordProd_eq_zero (xs : List (List Int))
    (hxs : forall x, Membership.mem xs x -> weightSum x = 0) :
    weightSum (wordProd xs) = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [wordProd, weightSum_append, hxs x List.mem_cons_self, Int.zero_add]
    exact ih (fun y hy => hxs y (List.mem_cons_of_mem x hy))

/-- Effect of an affine integer map `a |-> c * a - s` on `weightSum`. -/
theorem weightSum_map_affine (c s : Int) (w : List Int) :
    weightSum (w.map (fun a => c * a - s)) = c * weightSum w - (w.length : Int) * s := by
  induction w with
  | nil => simp [weightSum]
  | cons a w ih =>
    rw [List.map_cons, weightSum, ih, weightSum, List.length_cons,
      Int.mul_add, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    omega

/-- Right-unitarity of the zero-sum submonoid: `Sigma(u) = 0` and `Sigma(uv) = 0` imply `Sigma(v) = 0`. -/
theorem isZeroSum_right_unitary (u v : List Int)
    (hu : weightSum u = 0) (huv : weightSum (u ++ v) = 0) :
    weightSum v = 0 := by
  rw [weightSum_append, hu] at huv; omega

/-- Helper: concatenating two `List.replicate` lists adds their counts. -/
private theorem replicate_append_eq {alpha : Type} (a b : Nat) (x : alpha) :
    List.replicate a x ++ List.replicate b x = List.replicate (a + b) x := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

/-- Every all-zeros word equals `List.replicate w.length 0`. -/
theorem isAllZeros_eq_replicate (w : List Int) (h : IsAllZeros w) :
    w = List.replicate w.length 0 := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have ha : a = 0 := h a List.mem_cons_self
    have hw : IsAllZeros w := fun b hb => h b (List.mem_cons_of_mem a hb)
    rw [ha, List.length_cons, List.replicate_succ]
    exact congrArg (List.cons 0) (ih hw)

/-- Any two all-zeros words commute. -/
theorem wordsCommute_of_isAllZeros (u v : List Int) (hu : IsAllZeros u) (hv : IsAllZeros v) :
    WordsCommute u v := by
  unfold WordsCommute
  rw [isAllZeros_eq_replicate u hu, isAllZeros_eq_replicate v hv,
    replicate_append_eq, replicate_append_eq, Nat.add_comm]

/-- Maximum letter of a nonempty `List Int` (returns `0` on `[]`). -/
def wordMax : List Int -> Int
  | [] => 0
  | [a] => a
  | a :: b :: rest => max a (wordMax (b :: rest))

/-- Minimum letter of a nonempty `List Int` (returns `0` on `[]`). -/
def wordMin : List Int -> Int
  | [] => 0
  | [a] => a
  | a :: b :: rest => min a (wordMin (b :: rest))

/-- `wordMax w` belongs to `w` whenever `w` is nonempty. -/
theorem wordMax_mem (w : List Int) (hne : w != []) :
    Membership.mem w (wordMax w) := by
  induction w with
  | nil => simp at hne
  | cons a rest ih =>
    cases rest with
    | nil => simp [wordMax]
    | cons b tail =>
      simp only [wordMax]
      by_cases hle : a <= wordMax (b :: tail)
      . have hmax : max a (wordMax (b :: tail)) = wordMax (b :: tail) := by omega
        rw [hmax]
        exact List.mem_cons_of_mem a (ih (by simp))
      . have hmax : max a (wordMax (b :: tail)) = a := by omega
        rw [hmax]
        exact List.mem_cons_self

/-- Every letter of `w` is at most `wordMax w`. -/
theorem le_wordMax (w : List Int) (a : Int) (ha : Membership.mem w a) :
    a <= wordMax w := by
  induction w with
  | nil => cases ha
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at ha; subst ha; simp [wordMax]
    | cons y tail =>
      simp only [wordMax]
      cases List.mem_cons.mp ha with
      | inl h => subst h; exact Int.le_max_left a (wordMax (y :: tail))
      | inr h => exact Int.le_trans (ih h) (Int.le_max_right x (wordMax (y :: tail)))

/-- Characterization of `wordMax w`: any member `m` that upper-bounds all members equals `wordMax w`. -/
theorem wordMax_eq_of_mem_and_ub (w : List Int) (m : Int)
    (hmem : Membership.mem w m) (hub : forall a, Membership.mem w a -> a <= m) :
    wordMax w = m := by
  have hne : w != [] := by
    cases w with
    | nil => cases hmem
    | cons _ _ => simp
  have h1 : m <= wordMax w := le_wordMax w m hmem
  have h2 : wordMax w <= m := hub (wordMax w) (wordMax_mem w hne)
  omega

/-- Shifting every letter by `+ r` shifts `wordMax` by `+ r` on nonempty words. -/
theorem wordMax_map_add (r : Int) (w : List Int) (hne : w != []) :
    wordMax (w.map (fun b => r + b)) = r + wordMax w := by
  apply wordMax_eq_of_mem_and_ub
  . exact List.mem_map_of_mem (wordMax_mem w hne)
  . intro a ha
    cases List.mem_map.mp ha with
    | intro b hb =>
      have hle := le_wordMax w b hb.1
      omega

/-- `wordMin w` belongs to `w` whenever `w` is nonempty. -/
theorem wordMin_mem (w : List Int) (hne : w != []) :
    Membership.mem w (wordMin w) := by
  induction w with
  | nil => simp at hne
  | cons a rest ih =>
    cases rest with
    | nil => simp [wordMin]
    | cons b tail =>
      simp only [wordMin]
      by_cases hle : a <= wordMin (b :: tail)
      . have hmin : min a (wordMin (b :: tail)) = a := by omega
        rw [hmin]
        exact List.mem_cons_self
      . have hmin : min a (wordMin (b :: tail)) = wordMin (b :: tail) := by omega
        rw [hmin]
        exact List.mem_cons_of_mem a (ih (by simp))

/-- Every letter of `w` is at least `wordMin w`. -/
theorem wordMin_le (w : List Int) (a : Int) (ha : Membership.mem w a) :
    wordMin w <= a := by
  induction w with
  | nil => cases ha
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at ha; subst ha; simp [wordMin]
    | cons y tail =>
      simp only [wordMin]
      cases List.mem_cons.mp ha with
      | inl h => subst h; exact Int.min_le_left a (wordMin (y :: tail))
      | inr h => exact Int.le_trans (Int.min_le_right x (wordMin (y :: tail))) (ih h)

/-- Shifted prefix-sum word `psw_r(w)`: the `i`-th letter is `r + Sigma(w[0..i])`. -/
def pswShift (r : Int) : List Int -> List Int
  | [] => []
  | a :: w => (r + a) :: pswShift (r + a) w

/-- Prefix-sum word `psw(w) = psw_0(w)`. -/
def psw (w : List Int) : List Int :=
  pswShift 0 w

/-- `pswShift` preserves word length. -/
theorem pswShift_length (r : Int) (w : List Int) :
    (pswShift r w).length = w.length := by
  induction w generalizing r with
  | nil => rfl
  | cons a w ih => simp [pswShift, ih]

/-- `psw` preserves word length. -/
theorem psw_length (w : List Int) : (psw w).length = w.length :=
  pswShift_length 0 w

/-- `pswShift r w` is empty if and only if `w` is empty. -/
theorem pswShift_eq_nil_iff (r : Int) (w : List Int) :
    pswShift r w = [] <-> w = [] := by
  cases w <;> simp [pswShift]

/-- Shift-composition law: `psw_{r1 + r2}(w)` adds `r1` to every letter of `psw_{r2}(w)`. -/
theorem pswShift_add (r1 r2 : Int) (w : List Int) :
    pswShift (r1 + r2) w = (pswShift r2 w).map (fun b => r1 + b) := by
  induction w generalizing r2 with
  | nil => rfl
  | cons a w ih =>
    simp only [pswShift, List.map_cons, Int.add_assoc]
    exact congrArg (List.cons (r1 + (r2 + a))) (ih (r2 + a))

/-- `psw_r(w)` is `psw(w)` shifted uniformly by `+ r`. -/
theorem pswShift_eq_map_psw (r : Int) (w : List Int) :
    pswShift r w = (psw w).map (fun b => r + b) := by
  have h := pswShift_add r 0 w
  rw [Int.add_zero] at h
  exact h

/-- Concatenation law for `pswShift`: `psw_r(u ++ v) = psw_r(u) ++ psw_{r + Sigma(u)}(v)`. -/
theorem pswShift_append (r : Int) (u v : List Int) :
    pswShift r (u ++ v) = pswShift r u ++ pswShift (r + weightSum u) v := by
  induction u generalizing r with
  | nil => simp [pswShift, weightSum]
  | cons a u ih =>
    simp only [List.cons_append, pswShift, weightSum]
    rw [ih (r + a), Int.add_assoc]

/-- Concatenation law for `psw`: `psw(u ++ v) = psw(u) ++ psw_{Sigma(u)}(v)`. -/
theorem psw_append (u v : List Int) :
    psw (u ++ v) = psw u ++ pswShift (weightSum u) v := by
  unfold psw; rw [pswShift_append, Int.zero_add]

/-- On zero-sum prefixes, `psw` behaves as a morphism: `psw(u ++ v) = psw(u) ++ psw(v)`. -/
theorem psw_append_zeroSum (u v : List Int) (hu : weightSum u = 0) :
    psw (u ++ v) = psw u ++ psw v := by
  rw [psw_append, hu]; rfl

/-- Fixed-shift injectivity: `psw_r(u) = psw_r(v)` implies `u = v`. -/
theorem pswShift_injective (r : Int) (u v : List Int)
    (heq : pswShift r u = pswShift r v) :
    u = v := by
  induction u generalizing v r with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => simp [pswShift] at heq
  | cons a u' ih =>
    cases v with
    | nil => simp [pswShift] at heq
    | cons b v' =>
      simp only [pswShift, List.cons.injEq] at heq
      have hab : a = b := by omega
      subst hab
      exact congrArg (List.cons a) (ih (r + a) v' heq.2)

/-- `psw` is injective on all integer words. -/
theorem psw_injective (u v : List Int) (heq : psw u = psw v) : u = v :=
  pswShift_injective 0 u v heq

/-- Shift injectivity on nonempty words: if `w != []` and `psw_{r1}(w) = psw_{r2}(w)`, then `r1 = r2`. -/
theorem pswShift_shift_injective (w : List Int) (hne : w != []) (r1 r2 : Int)
    (heq : pswShift r1 w = pswShift r2 w) :
    r1 = r2 := by
  cases w with
  | nil => simp at hne
  | cons a w' =>
    simp only [pswShift, List.cons.injEq] at heq; omega

/-- Power formula (Saarela Eq. (4)): `psw_r(w^k) = prod_{i=0}^{k-1} psw_{r + i*Sigma(w)}(w)`. -/
theorem pswShift_wordPow (r : Int) (w : List Int) (k : Nat) :
    pswShift r (wordPow w k) =
      (List.range k).flatMap (fun (i : Nat) => pswShift (r + (i : Int) * weightSum w) w) := by
  induction k with
  | zero => simp [wordPow, pswShift]
  | succ k ih =>
    rw [wordPow_succ_right, pswShift_append, ih, weightSum_wordPow,
      List.range_succ, List.flatMap_append, List.flatMap_singleton]

/-- Power formula for `psw(w^k)` at shift `0`. -/
theorem psw_wordPow (w : List Int) (k : Nat) :
    psw (wordPow w k) =
      (List.range k).flatMap (fun (i : Nat) => pswShift ((i : Int) * weightSum w) w) := by
  unfold psw
  rw [pswShift_wordPow]
  simp only [Int.zero_add]

/-- Shifted power of a zero-sum word repeats the shifted prefix-sum word: `psw_r(w^k) = psw_r(w)^k`. -/
theorem pswShift_wordPow_zeroSum (r : Int) (w : List Int) (k : Nat) (hw : weightSum w = 0) :
    pswShift r (wordPow w k) = wordPow (pswShift r w) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [wordPow, pswShift_append, hw, Int.add_zero, ih, wordPow]

/-- For a zero-sum word `w`, `psw(w^k) = psw(w)^k`. -/
theorem psw_wordPow_zeroSum (w : List Int) (k : Nat) (hw : weightSum w = 0) :
    psw (wordPow w k) = wordPow (psw w) k :=
  pswShift_wordPow_zeroSum 0 w k hw

/-- Prefix weight `s_i = Sigma(x_0 ... x_{i-1})` of the first `i` words of `xs`. -/
def prefixWeight (xs : List (List Int)) (i : Nat) : Int :=
  weightSum (wordProd (xs.take i))

/-- Prefix weight at index `0` is `0`. -/
theorem prefixWeight_zero (xs : List (List Int)) : prefixWeight xs 0 = 0 := rfl

/-- Prefix weight recurrence on a cons list: `s_{j+1}(x :: xs) = Sigma(x) + s_j(xs)`. -/
theorem prefixWeight_cons_succ (x : List Int) (xs : List (List Int)) (j : Nat) :
    prefixWeight (x :: xs) (j + 1) = weightSum x + prefixWeight xs j := by
  unfold prefixWeight
  rw [List.take_succ_cons, wordProd, weightSum_append]

/-- Shifted power-product formula: `psw_r(x_1^k ... x_n^k) = prod_i psw_{r + k*s_i}(x_i^k)`. -/
theorem pswShift_powerProd (r : Int) (xs : List (List Int)) (k : Nat) :
    pswShift r (powerProd xs k) =
      (List.range xs.length).flatMap (fun (i : Nat) =>
        pswShift (r + (k : Int) * prefixWeight xs i) (wordPow (xs.getD i []) k)) := by
  induction xs generalizing r with
  | nil => simp [powerProd, pswShift]
  | cons x xs ih =>
    rw [powerProd, pswShift_append, weightSum_wordPow, ih (r + (k : Int) * weightSum x)]
    rw [List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    simp only [prefixWeight_zero, Int.mul_zero, Int.add_zero, List.getD_cons_zero]
    apply congrArg (List.append (pswShift r (wordPow x k)))
    congr 1
    funext j
    simp only [prefixWeight_cons_succ, List.getD_cons_succ]
    rw [Int.mul_add, Int.add_assoc]

/-- Power-product prefix-sum decomposition (Saarela Eq. (6)). -/
theorem psw_powerProd (xs : List (List Int)) (k : Nat) :
    psw (powerProd xs k) =
      (List.range xs.length).flatMap (fun (i : Nat) =>
        pswShift ((k : Int) * prefixWeight xs i) (wordPow (xs.getD i []) k)) := by
  unfold psw
  rw [pswShift_powerProd]
  simp only [Int.zero_add]

/-! ## Section 3: Integer-Scaled Zero-Sum Normalization (Lemma 3) -/

/-- Pure-`Int` letter normalization `h(a) = |w| * a - Sigma(w)` (identity when `w = []`). -/
def zeroSumMapLetter (w : List Int) (a : Int) : Int :=
  if w.length = 0 then a else (w.length : Int) * a - weightSum w

/-- Apply the integer-scaled zero-sum normalization induced by `w` to a word `u`. -/
def zeroSumNormalize (w u : List Int) : List Int :=
  u.map (zeroSumMapLetter w)

/-- `zeroSumMapLetter w` is injective on all integers. -/
theorem zeroSumMapLetter_injective (w : List Int) (a b : Int)
    (heq : zeroSumMapLetter w a = zeroSumMapLetter w b) :
    a = b := by
  unfold zeroSumMapLetter at heq
  by_cases hlen : w.length = 0
  . simp [hlen] at heq; exact heq
  . simp [hlen] at heq
    have hmul : (w.length : Int) * a = (w.length : Int) * b := by omega
    exact Int.eq_of_mul_eq_mul_left (by omega) hmul

/-- Normalizing `w` with respect to itself always produces a zero-sum word. -/
theorem weightSum_zeroSumNormalize_self (w : List Int) :
    weightSum (zeroSumNormalize w w) = 0 := by
  unfold zeroSumNormalize zeroSumMapLetter
  by_cases hlen : w.length = 0
  . have hw : w = [] := List.eq_nil_of_length_eq_zero hlen
    subst hw; rfl
  . simp only [hlen, ite_false]
    rw [weightSum_map_affine]; omega

/-- Normalization preserves word length. -/
theorem zeroSumNormalize_length (w u : List Int) :
    (zeroSumNormalize w u).length = u.length :=
  List.length_map _

/-- Normalization preserves `wordPow x0 k = powerProd xs k` for every `k`. -/
theorem zeroSumNormalize_powerEq_iff (w x0 : List Int) (xs : List (List Int)) (k : Nat) :
    wordPow (zeroSumNormalize w x0) k = powerProd (xs.map (zeroSumNormalize w)) k <->
      wordPow x0 k = powerProd xs k := by
  unfold zeroSumNormalize
  exact powerEq_map_iff (zeroSumMapLetter w) (wordProd (x0 :: xs)) x0 xs k
    (fun u hu a ha => (mem_wordProd_iff (x0 :: xs) a).mpr (Exists.intro u (And.intro hu ha)))
    (fun a b _ _ hab => zeroSumMapLetter_injective w a b hab)

/-- Normalization preserves `SatisfiesPowerEq`. -/
theorem zeroSumNormalize_satisfiesPowerEq_iff (w x0 : List Int) (xs : List (List Int)) (k : Nat) :
    SatisfiesPowerEq (zeroSumNormalize w x0) (xs.map (zeroSumNormalize w)) k <->
      SatisfiesPowerEq x0 xs k := by
  unfold SatisfiesPowerEq
  rw [zeroSumNormalize_powerEq_iff]

/-- Normalization preserves pairwise commutation `AllCommute`. -/
theorem zeroSumNormalize_allCommute_iff (w : List Int) (ws : List (List Int)) :
    AllCommute (ws.map (zeroSumNormalize w)) <-> AllCommute ws := by
  unfold zeroSumNormalize
  exact allCommute_map_iff (zeroSumMapLetter w) (wordProd ws) ws
    (fun u hu a ha => (mem_wordProd_iff ws a).mpr (Exists.intro u (And.intro hu ha)))
    (fun a b _ _ hab => zeroSumMapLetter_injective w a b hab)

/-- Saarela Lemma 3 (integer-scaled pure-`Int` form): for any word `w : List Int`, there exists
an injective letter morphism `h : Int -> Int` making `w.map h` zero-sum. -/
theorem lemma3_zeroSum_isomorphism (w : List Int) :
    exists h : Int -> Int,
      (forall a b, h a = h b -> a = b) /\ weightSum (w.map h) = 0 :=
  Exists.intro (zeroSumMapLetter w)
    (And.intro (zeroSumMapLetter_injective w) (weightSum_zeroSumNormalize_self w))

/-! ## Section 4: Constructive Free Monoid of Zero-Sum Words (Lemma 4) -/

/-- A word `z : List Int` is a minimal zero-sum word (in the free basis `Z`) when it is nonempty,
zero-sum, and has no proper nonempty zero-sum prefix. -/
def IsMinimalZeroSum (z : List Int) : Prop :=
  z != [] /\ weightSum z = 0 /\
    forall u v : List Int, u != [] -> v != [] -> u ++ v = z -> weightSum u != 0

/-- Prefix-code property: no minimal zero-sum word is a proper prefix of another, so matching
leading factors in `z1 ++ r1 = z2 ++ r2` forces `z1 = z2` and `r1 = r2`. -/
theorem minimalZeroSum_prefix_code (z1 z2 r1 r2 : List Int)
    (hz1 : IsMinimalZeroSum z1) (hz2 : IsMinimalZeroSum z2)
    (heq : z1 ++ r1 = z2 ++ r2) :
    z1 = z2 /\ r1 = r2 := by
  cases List.append_eq_append_iff.mp heq with
  | inl h =>
    cases h with
    | intro t ht =>
      cases t with
      | nil =>
        simp only [List.append_nil, List.nil_append] at ht
        exact And.intro ht.1.symm ht.2
      | cons a t' =>
        have hbad := hz2.2.2 z1 (a :: t') hz1.1 (by simp) ht.1.symm
        exact absurd hz1.2.1 (by simpa using hbad)
  | inr h =>
    cases h with
    | intro t ht =>
      cases t with
      | nil =>
        simp only [List.append_nil, List.nil_append] at ht
        exact And.intro ht.1 ht.2.symm
      | cons a t' =>
        have hbad := hz1.2.2 z2 (a :: t') hz2.1 (by simp) ht.1.symm
        exact absurd hz2.2.1 (by simpa using hbad)

/-- Uniqueness of factorization into minimal zero-sum words. -/
theorem zeroSum_factorization_unique (zs1 zs2 : List (List Int))
    (h1 : forall z, Membership.mem zs1 z -> IsMinimalZeroSum z)
    (h2 : forall z, Membership.mem zs2 z -> IsMinimalZeroSum z)
    (heq : wordProd zs1 = wordProd zs2) :
    zs1 = zs2 := by
  induction zs1 generalizing zs2 with
  | nil =>
    cases zs2 with
    | nil => rfl
    | cons z2 rest2 =>
      simp only [wordProd] at heq
      have hnil : z2 = [] := (List.append_eq_nil_iff.mp heq.symm).1
      have hmin := h2 z2 List.mem_cons_self
      exact absurd hnil (by simpa using hmin.1)
  | cons z1 rest1 ih =>
    cases zs2 with
    | nil =>
      simp only [wordProd] at heq
      have hnil : z1 = [] := (List.append_eq_nil_iff.mp heq).1
      have hmin := h1 z1 List.mem_cons_self
      exact absurd hnil (by simpa using hmin.1)
    | cons z2 rest2 =>
      simp only [wordProd] at heq
      have hsplit := minimalZeroSum_prefix_code z1 z2 (wordProd rest1) (wordProd rest2)
        (h1 z1 List.mem_cons_self) (h2 z2 List.mem_cons_self) heq
      have htail := ih rest2
        (fun z hz => h1 z (List.mem_cons_of_mem z1 hz))
        (fun z hz => h2 z (List.mem_cons_of_mem z2 hz))
        hsplit.2
      rw [hsplit.1, htail]

/-- Accumulator-based left-to-right scan for the shortest nonempty zero-sum prefix. -/
def firstZeroSumPrefixAux (acc : List Int) (s : Int) :
    List Int -> Option (Prod (List Int) (List Int))
  | [] => none
  | a :: rest =>
    let s' := s + a
    let acc' := a :: acc
    if s' = 0 then some (acc'.reverse, rest)
    else firstZeroSumPrefixAux acc' s' rest

/-- Split a word into its shortest nonempty zero-sum prefix and the remaining suffix, if any. -/
def firstZeroSumPrefix (w : List Int) : Option (Prod (List Int) (List Int)) :=
  firstZeroSumPrefixAux [] 0 w

/-- Proper nonempty prefixes of `p ++ [a]` are nonempty prefixes of `p`. -/
private theorem proper_prefix_append_singleton (p : List Int) (a : Int) (u v : List Int)
    (hv : v != []) (heq : u ++ v = p ++ [a]) :
    exists v' : List Int, u ++ v' = p := by
  cases hrev : v.reverse with
  | nil =>
    have hvnil : v = [] := List.reverse_eq_nil_iff.mp hrev
    simp [hvnil] at hv
  | cons b vrev =>
    have hv_eq : v = vrev.reverse ++ [b] := by
      have h1 := congrArg List.reverse hrev
      rw [List.reverse_reverse, List.reverse_cons] at h1
      exact h1
    rw [hv_eq, <- List.append_assoc] at heq
    exact Exists.intro vrev.reverse (List.append_inj_left' heq rfl)

/-- Soundness invariant for `firstZeroSumPrefixAux` returning `some (z, rest)`. -/
private theorem firstZeroSumPrefixAux_some (acc rem z rest : List Int) (s : Int)
    (hs : s = weightSum acc.reverse)
    (hpref : forall u v : List Int, u != [] -> u ++ v = acc.reverse -> weightSum u != 0)
    (hres : firstZeroSumPrefixAux acc s rem = some (z, rest)) :
    z ++ rest = acc.reverse ++ rem /\ IsMinimalZeroSum z := by
  induction rem generalizing acc s with
  | nil => simp [firstZeroSumPrefixAux] at hres
  | cons a rem' ih =>
    simp only [firstZeroSumPrefixAux] at hres
    by_cases hzero : s + a = 0
    . simp only [hzero, ite_true, Option.some.injEq, Prod.mk.injEq] at hres
      cases hres with
      | intro hz hrest =>
        subst hz hrest
        constructor
        . rw [List.reverse_cons, List.append_assoc, List.singleton_append]
        . refine And.intro ?_ (And.intro ?_ ?_)
          . rw [List.reverse_cons]; simp
          . rw [List.reverse_cons, weightSum_append, weightSum, weightSum, Int.add_zero, <- hs]
            exact hzero
          . intro u v hu hv huv
            rw [List.reverse_cons] at huv
            cases proper_prefix_append_singleton acc.reverse a u v hv huv with
            | intro v' hv' => exact hpref u v' hu hv'
    . simp only [hzero, ite_false] at hres
      have hs' : s + a = weightSum (a :: acc).reverse := by
        rw [List.reverse_cons, weightSum_append, weightSum, weightSum, Int.add_zero, <- hs]
      have hpref' : forall u v : List Int, u != [] -> u ++ v = (a :: acc).reverse ->
          weightSum u != 0 := by
        intro u v hu huv
        cases v with
        | nil => rw [List.append_nil] at huv; rw [huv, <- hs']; simp [hzero]
        | cons b v' =>
          rw [List.reverse_cons] at huv
          cases proper_prefix_append_singleton acc.reverse a u (b :: v') (by simp) huv with
          | intro v'' hv'' => exact hpref u v'' hu hv''
      have hih := ih (a :: acc) (s + a) hs' hpref' hres
      rw [List.reverse_cons, List.append_assoc, List.singleton_append] at hih
      exact hih

/-- Completeness invariant for `firstZeroSumPrefixAux` returning `none`. -/
private theorem firstZeroSumPrefixAux_none (acc rem : List Int) (s : Int)
    (hs : s = weightSum acc.reverse)
    (hpref : forall u v : List Int, u != [] -> u ++ v = acc.reverse -> weightSum u != 0)
    (hres : firstZeroSumPrefixAux acc s rem = none) :
    forall u v : List Int, u != [] -> u ++ v = acc.reverse ++ rem -> weightSum u != 0 := by
  induction rem generalizing acc s with
  | nil => simpa [List.append_nil] using hpref
  | cons a rem' ih =>
    simp only [firstZeroSumPrefixAux] at hres
    by_cases hzero : s + a = 0
    . simp [hzero] at hres
    . simp only [hzero, ite_false] at hres
      have hs' : s + a = weightSum (a :: acc).reverse := by
        rw [List.reverse_cons, weightSum_append, weightSum, weightSum, Int.add_zero, <- hs]
      have hpref' : forall u v : List Int, u != [] -> u ++ v = (a :: acc).reverse ->
          weightSum u != 0 := by
        intro u v hu huv
        cases v with
        | nil => rw [List.append_nil] at huv; rw [huv, <- hs']; simp [hzero]
        | cons b v' =>
          rw [List.reverse_cons] at huv
          cases proper_prefix_append_singleton acc.reverse a u (b :: v') (by simp) huv with
          | intro v'' hv'' => exact hpref u v'' hu hv''
      have hih := ih (a :: acc) (s + a) hs' hpref' hres
      intro u v hu huv
      apply hih u v hu
      rw [List.reverse_cons, List.append_assoc, List.singleton_append]
      exact huv

/-- When `firstZeroSumPrefix w = some (z, rest)`, `z` is a minimal zero-sum prefix of `w`. -/
theorem firstZeroSumPrefix_some (w z rest : List Int)
    (h : firstZeroSumPrefix w = some (z, rest)) :
    z ++ rest = w /\ IsMinimalZeroSum z := by
  have haux := firstZeroSumPrefixAux_some [] w z rest 0 rfl
    (fun u v hu huv => by
      simp only [List.reverse_nil, List.append_eq_nil_iff] at huv; simp [huv.1] at hu)
    h
  simpa using haux

/-- A nonempty word with `firstZeroSumPrefix w = none` cannot be zero-sum. -/
theorem firstZeroSumPrefix_none_ne_zero (w : List Int) (hne : w != [])
    (h : firstZeroSumPrefix w = none) :
    weightSum w != 0 := by
  have haux := firstZeroSumPrefixAux_none [] w 0 rfl
    (fun u v hu huv => by
      simp only [List.reverse_nil, List.append_eq_nil_iff] at huv; simp [huv.1] at hu)
    h
  exact haux w [] hne (by simp)

/-- Fueled computable factorization of a zero-sum word into minimal zero-sum factors. -/
def zeroSumFactorAux : Nat -> List Int -> List (List Int)
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, w =>
    match firstZeroSumPrefix w with
    | none => []
    | some (z, rest) => z :: zeroSumFactorAux fuel rest

/-- Canonical computable factorization of a zero-sum word into minimal zero-sum words. -/
def zeroSumFactor (w : List Int) : List (List Int) :=
  zeroSumFactorAux w.length w

/-- Correctness of `zeroSumFactorAux` for any zero-sum word within fuel budget. -/
private theorem zeroSumFactorAux_spec (fuel : Nat) (w : List Int)
    (hlen : w.length <= fuel) (hzero : weightSum w = 0) :
    wordProd (zeroSumFactorAux fuel w) = w /\
      forall z, Membership.mem (zeroSumFactorAux fuel w) z -> IsMinimalZeroSum z := by
  induction fuel generalizing w with
  | zero =>
    have hw : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hw; simp [zeroSumFactorAux, wordProd]
  | succ fuel ih =>
    cases w with
    | nil => simp [zeroSumFactorAux, wordProd]
    | cons a w' =>
      simp only [zeroSumFactorAux]
      cases hsplit : firstZeroSumPrefix (a :: w') with
      | none =>
        have hbad := firstZeroSumPrefix_none_ne_zero (a :: w') (by simp) hsplit
        exact absurd hzero (by simpa using hbad)
      | some zr =>
        cases zr with
        | mk z rest =>
          have hpair := firstZeroSumPrefix_some (a :: w') z rest hsplit
          have happ := hpair.1
          have hmin := hpair.2
          have hzlen : 1 <= z.length := by
            cases z with
            | nil => have hne := hmin.1; simp at hne
            | cons _ _ => simp
          have hlen_app : z.length + rest.length = (a :: w').length := by
            rw [<- List.length_append, happ]
          have hrest_zero : weightSum rest = 0 :=
            isZeroSum_right_unitary z rest hmin.2.1 (by rw [happ]; exact hzero)
          have hrec := ih rest (by omega) hrest_zero
          constructor
          . rw [wordProd, hrec.1, happ]
          . intro u hu
            cases List.mem_cons.mp hu with
            | inl heq => subst heq; exact hmin
            | inr hm => exact hrec.2 u hm

/-- Multiplying the minimal factors of a zero-sum word recovers the original word. -/
theorem zeroSumFactor_wordProd (w : List Int) (hw : weightSum w = 0) :
    wordProd (zeroSumFactor w) = w :=
  (zeroSumFactorAux_spec w.length w (Nat.le_refl _) hw).1

/-- Every factor produced by `zeroSumFactor` on a zero-sum word is minimal zero-sum. -/
theorem zeroSumFactor_mem_minimal (w : List Int) (hw : weightSum w = 0)
    (z : List Int) (hz : Membership.mem (zeroSumFactor w) z) :
    IsMinimalZeroSum z :=
  (zeroSumFactorAux_spec w.length w (Nat.le_refl _) hw).2 z hz

/-- Any decomposition of a zero-sum word into minimal zero-sum words equals `zeroSumFactor w`. -/
theorem zeroSumFactor_eq_of_decomp (w : List Int) (zs : List (List Int))
    (hmin : forall z, Membership.mem zs z -> IsMinimalZeroSum z)
    (hprod : wordProd zs = w) :
    zs = zeroSumFactor w := by
  have hw : weightSum w = 0 := by
    rw [<- hprod]
    exact weightSum_wordProd_eq_zero zs (fun z hz => (hmin z hz).2.1)
  exact zeroSum_factorization_unique zs (zeroSumFactor w) hmin
    (zeroSumFactor_mem_minimal w hw)
    (hprod.trans (zeroSumFactor_wordProd w hw).symm)

/-- Saarela Lemma 4: every zero-sum word has a unique factorization into minimal zero-sum words. -/
theorem lemma4_zeroSum_free_monoid (w : List Int) (hw : weightSum w = 0) :
    exists zs : List (List Int),
      wordProd zs = w /\
      (forall z, Membership.mem zs z -> IsMinimalZeroSum z) /\
      (forall zs' : List (List Int),
        wordProd zs' = w ->
        (forall z, Membership.mem zs' z -> IsMinimalZeroSum z) ->
        zs' = zs) :=
  Exists.intro (zeroSumFactor w)
    (And.intro (zeroSumFactor_wordProd w hw)
      (And.intro (zeroSumFactor_mem_minimal w hw)
        (fun zs' hprod hmin => zeroSumFactor_eq_of_decomp w zs' hmin hprod)))

/-- `zeroSumFactor` is a monoid homomorphism on zero-sum words. -/
theorem zeroSumFactor_append (u v : List Int) (hu : weightSum u = 0) (hv : weightSum v = 0) :
    zeroSumFactor (u ++ v) = zeroSumFactor u ++ zeroSumFactor v := by
  symm
  apply zeroSumFactor_eq_of_decomp (u ++ v)
  . intro z hz
    cases List.mem_append.mp hz with
    | inl h => exact zeroSumFactor_mem_minimal u hu z h
    | inr h => exact zeroSumFactor_mem_minimal v hv z h
  . rw [wordProd_append, zeroSumFactor_wordProd u hu, zeroSumFactor_wordProd v hv]

/-- `zeroSumFactor` commutes with `wordPow` on zero-sum words. -/
theorem zeroSumFactor_wordPow (w : List Int) (hw : weightSum w = 0) (k : Nat) :
    zeroSumFactor (wordPow w k) = wordPow (zeroSumFactor w) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hwk : weightSum (wordPow w k) = 0 := by rw [weightSum_wordPow, hw, Int.mul_zero]
    rw [wordPow, zeroSumFactor_append w (wordPow w k) hw hwk, ih, wordPow]

/-- `zeroSumFactor` commutes with `powerProd` on tuples of zero-sum words. -/
theorem zeroSumFactor_powerProd (xs : List (List Int))
    (hxs : forall x, Membership.mem xs x -> weightSum x = 0) (k : Nat) :
    zeroSumFactor (powerProd xs k) = powerProd (xs.map zeroSumFactor) k := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : weightSum x = 0 := hxs x List.mem_cons_self
    have htail : forall y, Membership.mem xs y -> weightSum y = 0 :=
      fun y hy => hxs y (List.mem_cons_of_mem x hy)
    have hxk : weightSum (wordPow x k) = 0 := by rw [weightSum_wordPow, hx, Int.mul_zero]
    have hprod : weightSum (powerProd xs k) = 0 := by
      rw [weightSum_powerProd, weightSum_wordProd_eq_zero xs htail, Int.mul_zero]
    rw [powerProd, zeroSumFactor_append (wordPow x k) (powerProd xs k) hxk hprod,
      zeroSumFactor_wordPow x hx k, ih htail, List.map_cons, powerProd]

/-- `zeroSumFactor` is injective on zero-sum words. -/
theorem zeroSumFactor_injective (u v : List Int) (hu : weightSum u = 0) (hv : weightSum v = 0)
    (heq : zeroSumFactor u = zeroSumFactor v) :
    u = v := by
  rw [<- zeroSumFactor_wordProd u hu, <- zeroSumFactor_wordProd v hv, heq]

/-! ## Section 5: Finite-Vocabulary Zero-Sum Compression (Lemma 6) -/

/-- Compress a zero-sum word into a `List Int` by mapping each minimal zero-sum factor to its
0-based integer index inside a finite vocabulary `vocab : List (List Int)`. -/
def compressWord (vocab : List (List Int)) (w : List Int) : List Int :=
  (zeroSumFactor w).map (fun z => Int.ofNat (idxIn vocab z))

/-- A minimal zero-sum word containing a nonzero letter has length at least `2`. -/
theorem minimalZeroSum_length_ge_two_of_nonzero (z : List Int) (hz : IsMinimalZeroSum z)
    (a : Int) (ha : Membership.mem z a) (hne : a != 0) :
    2 <= z.length := by
  cases z with
  | nil => cases ha
  | cons x rest =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at ha; subst ha
      have hsum : a = 0 := by
        have h0 := hz.2.1; simp [weightSum] at h0; exact h0
      exact absurd hsum (by simpa using hne)
    | cons _ _ => simp

/-- Helper: if every list in `zs` has length >= 1, then `zs.length <= sum lengths`. -/
private theorem list_length_le_sum_lengths (zs : List (List Int))
    (hall : forall z, Membership.mem zs z -> 1 <= z.length) :
    zs.length <= (zs.map List.length).sum := by
  induction zs with
  | nil => simp
  | cons z rest ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have hz1 : 1 <= z.length := hall z List.mem_cons_self
    have hrest := ih (fun u hu => hall u (List.mem_cons_of_mem z hu))
    omega

/-- Helper: if every list in `zs` has length >= 1 and one has length >= 2, then `zs.length < sum lengths`. -/
private theorem list_length_lt_sum_lengths (zs : List (List Int))
    (hall : forall z, Membership.mem zs z -> 1 <= z.length)
    (hgt : exists z, Membership.mem zs z /\ 2 <= z.length) :
    zs.length < (zs.map List.length).sum := by
  induction zs with
  | nil =>
    cases hgt with
    | intro z hz => cases hz.1
  | cons z rest ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have hrest_le := list_length_le_sum_lengths rest (fun u hu => hall u (List.mem_cons_of_mem z hu))
    cases hgt with
    | intro w hw =>
      cases List.mem_cons.mp hw.1 with
      | inl heq => subst heq; omega
      | inr hmem =>
        have hz1 : 1 <= z.length := hall z List.mem_cons_self
        have hih := ih (fun u hu => hall u (List.mem_cons_of_mem z hu))
          (Exists.intro w (And.intro hmem hw.2))
        omega

/-- A non-all-zeros zero-sum word strictly shrinks in length under minimal zero-sum factorization. -/
theorem zeroSumFactor_length_lt_of_not_allZeros (w : List Int)
    (hw : weightSum w = 0) (hnot : Not (IsAllZeros w)) :
    (zeroSumFactor w).length < w.length := by
  have hex : exists a, Membership.mem w a /\ a != 0 := by
    by_cases h : exists a, Membership.mem w a /\ a != 0
    . exact h
    . exfalso; apply hnot; intro a ha
      by_cases ha0 : a = 0
      . exact ha0
      . exact absurd (Exists.intro a (And.intro ha (by simp [ha0]))) h
  cases hex with
  | intro a ha =>
    have hprod := zeroSumFactor_wordProd w hw
    have ha_prod : Membership.mem (wordProd (zeroSumFactor w)) a := by rw [hprod]; exact ha.1
    cases (mem_wordProd_iff (zeroSumFactor w) a).mp ha_prod with
    | intro z hz =>
      have hz2 : 2 <= z.length :=
        minimalZeroSum_length_ge_two_of_nonzero z (zeroSumFactor_mem_minimal w hw z hz.1)
          a hz.2 ha.2
      have hall : forall u, Membership.mem (zeroSumFactor w) u -> 1 <= u.length := by
        intro u hu
        have hmin := zeroSumFactor_mem_minimal w hw u hu
        cases u with
        | nil => have hne := hmin.1; simp at hne
        | cons _ _ => simp
      have hlt := list_length_lt_sum_lengths (zeroSumFactor w) hall
        (Exists.intro z (And.intro hz.1 hz2))
      rw [<- wordProd_length, hprod] at hlt
      exact hlt

/-- Saarela Lemma 6 (finite-vocabulary pure-`Int` compression): if `x_0, x_1, ..., x_n` are
zero-sum words and `x_0` is not all-zeros, then there exist compressed words `y_0, y_1, ..., y_n`
over `Int` with `|y_0| < |x_0|`, identical power-equation solutions, and equivalent commutation. -/
theorem lemma6_zeroSum_compression (x0 : List Int) (xs : List (List Int))
    (hx0 : weightSum x0 = 0)
    (hxs : forall x, Membership.mem xs x -> weightSum x = 0)
    (hnot : Not (IsAllZeros x0)) :
    exists y0 : List Int, exists ys : List (List Int),
      ys.length = xs.length /\
      y0.length < x0.length /\
      (forall k : Nat, wordPow y0 k = powerProd ys k <-> wordPow x0 k = powerProd xs k) /\
      (forall k : Nat, SatisfiesPowerEq y0 ys k <-> SatisfiesPowerEq x0 xs k) /\
      (AllCommute (y0 :: ys) <-> AllCommute (x0 :: xs)) := by
  let vocab : List (List Int) := wordProd ((x0 :: xs).map zeroSumFactor)
  let enc : List Int -> Int := fun z => Int.ofNat (idxIn vocab z)
  let y0 : List Int := compressWord vocab x0
  let ys : List (List Int) := xs.map (compressWord vocab)
  have hall_zero : forall w, Membership.mem (x0 :: xs) w -> weightSum w = 0 := by
    intro w hw
    cases List.mem_cons.mp hw with
    | inl h => subst h; exact hx0
    | inr h => exact hxs w h
  have hsub : forall z0, Membership.mem ((x0 :: xs).map zeroSumFactor) z0 ->
      forall z, Membership.mem z0 z -> Membership.mem vocab z := fun z0 hz0 z hz =>
    (mem_wordProd_iff ((x0 :: xs).map zeroSumFactor) z).mpr (Exists.intro z0 (And.intro hz0 hz))
  have hinj : forall z1 z2, Membership.mem vocab z1 -> Membership.mem vocab z2 ->
      enc z1 = enc z2 -> z1 = z2 := fun z1 z2 h1 h2 heq =>
    idxIn_inj vocab z1 z2 h1 h2 (Int.ofNat.inj heq)
  have hy0_eq : y0 = (zeroSumFactor x0).map enc := rfl
  have hys_eq : ys = (xs.map zeroSumFactor).map (List.map enc) := by
    show xs.map (compressWord vocab) = (xs.map zeroSumFactor).map (List.map enc)
    rw [List.map_map]; rfl
  have hpow_iff : forall k : Nat,
      wordPow y0 k = powerProd ys k <-> wordPow x0 k = powerProd xs k := by
    intro k
    rw [hy0_eq, hys_eq,
      powerEq_map_iff enc vocab (zeroSumFactor x0) (xs.map zeroSumFactor) k hsub hinj,
      <- zeroSumFactor_wordPow x0 hx0 k, <- zeroSumFactor_powerProd xs hxs k]
    have hwk : weightSum (wordPow x0 k) = 0 := by rw [weightSum_wordPow, hx0, Int.mul_zero]
    have hpk : weightSum (powerProd xs k) = 0 := by
      rw [weightSum_powerProd, weightSum_wordProd_eq_zero xs hxs, Int.mul_zero]
    exact Iff.intro (zeroSumFactor_injective (wordPow x0 k) (powerProd xs k) hwk hpk)
      (fun h => by rw [h])
  have hcomm_iff : AllCommute (y0 :: ys) <-> AllCommute (x0 :: xs) := by
    have hlist : (y0 :: ys) = ((x0 :: xs).map zeroSumFactor).map (List.map enc) := by
      rw [hy0_eq, hys_eq, List.map_cons, List.map_cons]
    rw [hlist, allCommute_map_iff enc vocab ((x0 :: xs).map zeroSumFactor) hsub hinj]
    constructor
    . intro h u hu v hv
      have hu0 := hall_zero u hu
      have hv0 := hall_zero v hv
      have hfc : zeroSumFactor u ++ zeroSumFactor v = zeroSumFactor v ++ zeroSumFactor u :=
        h (zeroSumFactor u) (List.mem_map_of_mem hu) (zeroSumFactor v) (List.mem_map_of_mem hv)
      rw [<- zeroSumFactor_append u v hu0 hv0, <- zeroSumFactor_append v u hv0 hu0] at hfc
      exact zeroSumFactor_injective (u ++ v) (v ++ u)
        (by rw [weightSum_append, hu0, hv0]; rfl)
        (by rw [weightSum_append, hv0, hu0]; rfl) hfc
    . intro h fu hfu fv hfv
      cases List.mem_map.mp hfu with
      | intro u hu =>
        cases List.mem_map.mp hfv with
        | intro v hv =>
          rw [<- hu.2, <- hv.2]
          unfold WordsCommute
          rw [<- zeroSumFactor_append u v (hall_zero u hu.1) (hall_zero v hv.1),
            <- zeroSumFactor_append v u (hall_zero v hv.1) (hall_zero u hu.1),
            h u hu.1 v hv.1]
  have hlen_lt : y0.length < x0.length := by
    show ((zeroSumFactor x0).map enc).length < x0.length
    rw [List.length_map]
    exact zeroSumFactor_length_lt_of_not_allZeros x0 hx0 hnot
  exact Exists.intro y0 (Exists.intro ys
    (And.intro (List.length_map _)
      (And.intro hlen_lt
        (And.intro hpow_iff
          (And.intro (fun k => by unfold SatisfiesPowerEq; rw [hpow_iff k]) hcomm_iff)))))

end PNP.Saarela17PrefixSumAndZeroSumMonoidCore
