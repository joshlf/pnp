/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.Saarela17PrefixSumAndZeroSumMonoidCore

/-!
# Power-Product Word Equation Commutation Theorem (Saarela, STACS 2017)

This module completes the core proof of Conjecture 1 / Theorem 9 from:
- Aleksi Saarela, *"Word Equations Where a Power Equals a Product of Powers"*,
  *34th Symposium on Theoretical Aspects of Computer Science (STACS 2017)*,
  LIPIcs Vol. 66, Article 55, pp. 55:1-55:9 (`doi:10.4230/LIPIcs.STACS.2017.55`).

## Contents

1. **Abelian Letter Counts and Abelian Equivalence (Section 1):**
   - `countLetter`, `AbelianEquiv`, concatenation/power/flatMap additivity, and sum partitioning.
2. **Repaired Lemma 7 and Eq. (5) Maximum Formula (Section 2):**
   - `pswScaledPow`, exact Eq. (5) maximum identity for nonempty `x`, and universally bounded
     `lemma7_count_ge` dispatching the empty-word edge case `x = []` explicitly before Eq. (5).
3. **Subtraction-Free Lemma 8 (Section 3):**
   - Index partition `indexI0` / `indexI1`, additive Eq. (8) (`lemma8_eq8_additive`) avoiding `Nat`
     subtraction truncation, and `lemma8_at_most_two_abelian`.
4. **Theorem 9 (Conjecture 1), Eq. (3) Corollary, and Boundary Cases (Section 4):**
   - Constructive length-induction `theorem9_int`, arbitrary-alphabet ordered and unordered
     `theorem9_commute`, `theorem9_conjecture1`, `theorem9_eq3_corollary`, and explicit boundary
     cases `n = 0`, `n = 1`, and `x_0 = []`.
5. **Common-Root and Primitive-Root Equivalence plus Sharpness Witnesses (Section 5):**
   - Standalone `0`-Mathlib `IsPrimitive`, `wordsCommute_iff_common_root`, `commute_of_commute_pow`,
     `exists_primitive_root`, `primitive_root_unique`, `allCommute_iff_common_root`,
     `allCommute_iff_common_primitive_root`, `theorem9_common_root`, and sharpness / `k = 0`
     counterexamples `(ababa)^k = (ab)^k a^k (ba)^k`.
-/

set_option autoImplicit false

namespace PNP.Saarela17PowerProductCommutationTheorem

open PNP.Saarela17PrefixSumAndZeroSumMonoidCore

/-! ## Section 1: Abelian Letter Counts and Abelian Equivalence -/

/-- Number of occurrences `|w|_a` of a letter `a` in a word `w`. -/
def countLetter {alpha : Type} [DecidableEq alpha] : List alpha -> alpha -> Nat
  | [], _ => 0
  | b :: w, a => (if b = a then 1 else 0) + countLetter w a

/-- Two words `u` and `v` are abelian equivalent when every letter occurs equally often in both. -/
def AbelianEquiv {alpha : Type} [DecidableEq alpha] (u v : List alpha) : Prop :=
  forall a : alpha, countLetter u a = countLetter v a

/-- Equal words are abelian equivalent. -/
theorem abelianEquiv_of_eq {alpha : Type} [DecidableEq alpha] {u v : List alpha} (h : u = v) :
    AbelianEquiv u v := fun _ => by rw [h]

/-- Letter counts are additive over concatenation. -/
theorem countLetter_append {alpha : Type} [DecidableEq alpha] (u v : List alpha) (a : alpha) :
    countLetter (u ++ v) a = countLetter u a + countLetter v a := by
  induction u with
  | nil => simp [countLetter]
  | cons b u ih => simp only [List.cons_append, countLetter, ih]; omega

/-- Letter counts scale linearly under word powers: `|w^k|_a = k * |w|_a`. -/
theorem countLetter_wordPow {alpha : Type} [DecidableEq alpha] (w : List alpha) (k : Nat) (a : alpha) :
    countLetter (wordPow w k) a = k * countLetter w a := by
  induction k with
  | zero => simp [wordPow, countLetter]
  | succ k ih => rw [wordPow, countLetter_append, ih, Nat.succ_mul]; omega

/-- Letter count of a `List.flatMap` equals the sum of letter counts of its blocks. -/
theorem countLetter_flatMap {alpha beta : Type} [DecidableEq beta]
    (l : List alpha) (f : alpha -> List beta) (a : beta) :
    countLetter (l.flatMap f) a = (l.map (fun x => countLetter (f x) a)).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [List.flatMap_cons, countLetter_append, ih]

/-- Positive letter count is equivalent to list membership. -/
theorem countLetter_pos_iff {alpha : Type} [DecidableEq alpha] (w : List alpha) (a : alpha) :
    0 < countLetter w a <-> Membership.mem w a := by
  induction w with
  | nil => simp [countLetter]
  | cons b w ih =>
    simp only [countLetter, List.mem_cons]
    by_cases hba : b = a
    . simp [hba]; omega
    . simp [hba, Ne.symm hba, ih]

/-- Zero letter count is equivalent to non-membership. -/
theorem countLetter_eq_zero_iff {alpha : Type} [DecidableEq alpha] (w : List alpha) (a : alpha) :
    countLetter w a = 0 <-> Not (Membership.mem w a) := by
  rw [<- countLetter_pos_iff]
  omega

/-- If every letter of `w : List Int` is strictly less than `a`, then `|w|_a = 0`. -/
theorem countLetter_eq_zero_of_lt (w : List Int) (a : Int)
    (hlt : forall b, Membership.mem w b -> b < a) :
    countLetter w a = 0 := by
  rw [countLetter_eq_zero_iff]
  intro ha
  have h := hlt a ha
  omega

/-- Partitioning a list sum by a Boolean predicate `p`. -/
theorem list_sum_filter_add {alpha : Type} (l : List alpha) (p : alpha -> Bool) (f : alpha -> Nat) :
    (l.map f).sum = ((l.filter p).map f).sum + ((l.filter (fun x => !(p x))).map f).sum := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    cases hp : p x with
    | true =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, hp, Bool.not_true,
        Bool.false_eq_true, ite_true, ite_false]
      omega
    | false =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons, hp, Bool.not_false,
        Bool.false_eq_true, ite_true, ite_false]
      omega

/-- Factoring a constant multiplier out of a list sum. -/
theorem list_sum_mul_left {alpha : Type} (k : Nat) (l : List alpha) (f : alpha -> Nat) :
    (l.map (fun x => k * f x)).sum = k * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

/-- Pointwise inequality on list members lifts to list sums. -/
theorem list_sum_le_of_pointwise {alpha : Type} (l : List alpha) (f g : alpha -> Nat)
    (hle : forall x, Membership.mem l x -> f x <= g x) :
    (l.map f).sum <= (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx := hle x List.mem_cons_self
    have hl := ih (fun y hy => hle y (List.mem_cons_of_mem x hy))
    omega

/-- A list sum is positive whenever some member has a positive term. -/
theorem list_sum_pos_of_mem {alpha : Type} (l : List alpha) (f : alpha -> Nat)
    (x : alpha) (hx : Membership.mem l x) (hpos : 0 < f x) :
    0 < (l.map f).sum := by
  induction l with
  | nil => cases hx
  | cons y l ih =>
    simp only [List.map_cons, List.sum_cons]
    cases List.mem_cons.mp hx with
    | inl h => subst h; omega
    | inr h => have hl := ih h; omega

/-! ## Section 2: Repaired Lemma 7 and Eq. (5) Maximum Formula -/

/-- Shifted power word `w_k = psw_{k*s}(x^k)` appearing in Saarela Lemma 7 and Eq. (6). -/
def pswScaledPow (s : Int) (x : List Int) (k : Nat) : List Int :=
  pswShift ((k : Int) * s) (wordPow x k)

/-- Integer monotonicity: `a < b` and `0 < c` imply `a * c < b * c`. -/
private theorem int_mul_lt_mul_right_of_pos {a b c : Int} (hab : a < b) (hc : 0 < c) :
    a * c < b * c := by
  have h := Int.mul_pos (a := b - a) (b := c) (by omega) hc
  rw [Int.sub_mul] at h
  omega

/-- Integer anti-monotonicity: `a < b` and `c < 0` imply `b * c < a * c`. -/
private theorem int_mul_lt_mul_right_of_neg {a b c : Int} (hab : a < b) (hc : c < 0) :
    b * c < a * c := by
  have h := Int.mul_pos (a := b - a) (b := -c) (by omega) (by omega)
  rw [Int.mul_neg, Int.sub_mul] at h
  omega

/-- Non-negative times non-positive is non-positive on `Int`. -/
private theorem int_mul_nonpos_of_nonneg_nonpos {a b : Int} (ha : 0 <= a) (hb : b <= 0) :
    a * b <= 0 := by
  have h := Int.mul_nonneg ha (b := -b) (by omega)
  rw [Int.mul_neg] at h
  omega

/-- Membership characterization for `pswShift r (wordPow x k)` via Eq. (4). -/
theorem mem_pswShift_wordPow_iff (r : Int) (x : List Int) (k : Nat) (b : Int) :
    Membership.mem (pswShift r (wordPow x k)) b <->
      exists i : Nat, i < k /\
        exists c : Int, Membership.mem (psw x) c /\
          b = (r + (i : Int) * weightSum x) + c := by
  rw [pswShift_wordPow, List.mem_flatMap]
  constructor
  . intro h
    cases h with
    | intro i hi =>
      rw [List.mem_range] at hi
      rw [pswShift_eq_map_psw, List.mem_map] at hi
      cases hi.2 with
      | intro c hc =>
        exact Exists.intro i (And.intro hi.1 (Exists.intro c (And.intro hc.1 hc.2.symm)))
  . intro h
    cases h with
    | intro i hi =>
      cases hi.2 with
      | intro c hc =>
        refine Exists.intro i (And.intro (List.mem_range.mpr hi.1) ?_)
        rw [pswShift_eq_map_psw, List.mem_map]
        exact Exists.intro c (And.intro hc.1 hc.2.symm)

/-- Membership characterization for `pswScaledPow s x k`. -/
theorem mem_pswScaledPow_iff (s : Int) (x : List Int) (k : Nat) (b : Int) :
    Membership.mem (pswScaledPow s x k) b <->
      exists i : Nat, i < k /\
        exists c : Int, Membership.mem (psw x) c /\
          b = ((k : Int) * s + (i : Int) * weightSum x) + c :=
  mem_pswShift_wordPow_iff ((k : Int) * s) x k b

/-- Saarela Eq. (5) for `Sigma(x) <= 0`: `max(psw_{k*s}(x^k)) = k*s + max(psw(x))` for nonempty `x`. -/
theorem lemma7_eq5_wordMax_nonpos (x : List Int) (s : Int) (k : Nat)
    (hne : x != []) (hk : 1 <= k) (hsum : weightSum x <= 0) :
    wordMax (pswScaledPow s x k) = (k : Int) * s + wordMax (psw x) := by
  have hpsw_ne : psw x != [] := by
    cases x with
    | nil => simp at hne
    | cons _ _ => simp [psw, pswShift]
  apply wordMax_eq_of_mem_and_ub
  . rw [mem_pswScaledPow_iff]
    refine Exists.intro 0 (And.intro (by omega)
      (Exists.intro (wordMax (psw x)) (And.intro (wordMax_mem (psw x) hpsw_ne) ?_)))
    simp
  . intro b hb
    rw [mem_pswScaledPow_iff] at hb
    cases hb with
    | intro i hi =>
      cases hi.2 with
      | intro c hc =>
        have hcle := le_wordMax (psw x) c hc.1
        have hmul := int_mul_nonpos_of_nonneg_nonpos (Int.natCast_nonneg i) hsum
        omega

/-- Saarela Eq. (5) for `Sigma(x) >= 0`: `max(psw_{k*s}(x^k)) = k*(s+Sigma(x)) - Sigma(x) + max(psw(x))`. -/
theorem lemma7_eq5_wordMax_nonneg (x : List Int) (s : Int) (k : Nat)
    (hne : x != []) (hk : 1 <= k) (hsum : 0 <= weightSum x) :
    wordMax (pswScaledPow s x k) =
      (k : Int) * (s + weightSum x) - weightSum x + wordMax (psw x) := by
  have hpsw_ne : psw x != [] := by
    cases x with
    | nil => simp at hne
    | cons _ _ => simp [psw, pswShift]
  apply wordMax_eq_of_mem_and_ub
  . rw [mem_pswScaledPow_iff]
    refine Exists.intro (k - 1) (And.intro (by omega)
      (Exists.intro (wordMax (psw x)) (And.intro (wordMax_mem (psw x) hpsw_ne) ?_)))
    have hkcast : ((k - 1 : Nat) : Int) = (k : Int) - 1 := by omega
    rw [hkcast, Int.sub_mul, Int.one_mul, Int.mul_add]
    omega
  . intro b hb
    rw [mem_pswScaledPow_iff] at hb
    cases hb with
    | intro i hi =>
      cases hi.2 with
      | intro c hc =>
        have hcle := le_wordMax (psw x) c hc.1
        have hdiff : 0 <= ((k : Int) - 1 - (i : Int)) * weightSum x :=
          Int.mul_nonneg (by omega) hsum
        rw [Int.sub_mul, Int.sub_mul, Int.one_mul] at hdiff
        rw [Int.mul_add]
        omega

/-- Combined Saarela Eq. (5) for nonempty `x` and `k >= 1`. -/
theorem lemma7_eq5_wordMax (x : List Int) (s : Int) (k : Nat)
    (hne : x != []) (hk : 1 <= k) :
    wordMax (pswScaledPow s x k) =
      if weightSum x <= 0 then (k : Int) * s + wordMax (psw x)
      else (k : Int) * (s + weightSum x) - weightSum x + wordMax (psw x) := by
  by_cases hsum : weightSum x <= 0
  . simp only [hsum, ite_true]
    exact lemma7_eq5_wordMax_nonpos x s k hne hk hsum
  . simp only [hsum, ite_false]
    exact lemma7_eq5_wordMax_nonneg x s k hne hk (by omega)

/-- Boundary case `s = 0`, `Sigma(x) < 0`: occurrences of `a >= max(psw(x))` come solely from block `i = 0`. -/
private theorem countLetter_pswScaledPow_zero_neg (x : List Int) (a : Int) (k : Nat)
    (hk : 1 <= k) (hneg : weightSum x < 0) (ha : wordMax (psw x) <= a) :
    countLetter (pswScaledPow 0 x k) a = countLetter (psw x) a := by
  cases k with
  | zero => omega
  | succ k' =>
    unfold pswScaledPow
    rw [Int.mul_zero, wordPow, pswShift_append, Int.zero_add, countLetter_append]
    have hrest : countLetter (pswShift (weightSum x) (wordPow x k')) a = 0 := by
      apply countLetter_eq_zero_of_lt
      intro b hb
      rw [mem_pswShift_wordPow_iff] at hb
      cases hb with
      | intro i hi =>
        cases hi.2 with
        | intro c hc =>
          have hcle := le_wordMax (psw x) c hc.1
          have hmul := int_mul_nonpos_of_nonneg_nonpos (b := weightSum x) (Int.natCast_nonneg i) (by omega)
          omega
    rw [hrest, Nat.add_zero]
    rfl

/-- Boundary case `s + Sigma(x) = 0`, `Sigma(x) > 0`: occurrences of `a >= -Sigma(x) + max(psw(x))`
come solely from the final block `i = k - 1`. -/
private theorem countLetter_pswScaledPow_neg_pos (x : List Int) (s a : Int) (k : Nat)
    (hk : 1 <= k) (hpos : 0 < weightSum x) (hs : s + weightSum x = 0)
    (ha : -weightSum x + wordMax (psw x) <= a) :
    countLetter (pswScaledPow s x k) a = countLetter (pswShift (-weightSum x) x) a := by
  cases k with
  | zero => omega
  | succ k' =>
    unfold pswScaledPow
    rw [wordPow_succ_right, pswShift_append, weightSum_wordPow, countLetter_append]
    have hseq : s = -weightSum x := by omega
    have hlast_shift : ((k' + 1 : Nat) : Int) * s + (k' : Int) * weightSum x = -weightSum x := by
      rw [hseq, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, Int.mul_neg]
      omega
    have hpref : countLetter (pswShift (((k' + 1 : Nat) : Int) * s) (wordPow x k')) a = 0 := by
      apply countLetter_eq_zero_of_lt
      intro b hb
      rw [mem_pswShift_wordPow_iff] at hb
      cases hb with
      | intro i hi =>
        cases hi.2 with
        | intro c hc =>
          have hcle := le_wordMax (psw x) c hc.1
          have hstep : 0 < ((k' : Int) - (i : Int)) * weightSum x :=
            Int.mul_pos (by omega) hpos
          rw [Int.sub_mul] at hstep
          have hshift : ((k' + 1 : Nat) : Int) * s + (i : Int) * weightSum x < -weightSum x := by
            rw [hseq, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, Int.mul_neg]
            omega
          omega
    rw [hlast_shift, hpref, Nat.zero_add]

/-- Repaired Saarela Lemma 7: for `x : List Int`, `s, a : Int` with `Sigma(x) != 0 \/ s != 0`,
`1 <= k1 < k2 < k3`, and universal upper bound `forall b in w_{k1} ++ w_{k2} ++ w_{k3}, b <= a`,
we have `|w_{k2}|_a <= |w_{k1}|_a` (explicitly handling the empty-word case `x = []`). -/
theorem lemma7_count_ge (x : List Int) (s a : Int) (k1 k2 k3 : Nat)
    (hne_param : weightSum x != 0 \/ s != 0)
    (hk1 : 1 <= k1) (h12 : k1 < k2) (h23 : k2 < k3)
    (hub : forall b,
      Membership.mem (pswScaledPow s x k1 ++ pswScaledPow s x k2 ++ pswScaledPow s x k3) b ->
        b <= a) :
    countLetter (pswScaledPow s x k2) a <= countLetter (pswScaledPow s x k1) a := by
  cases x with
  | nil =>
    simp [pswScaledPow, wordPow_nil, pswShift, countLetter]
  | cons hd tl =>
    let x' : List Int := hd :: tl
    have hxne : x' != [] := by simp [x']
    have hwk_ne : forall k, 1 <= k -> pswScaledPow s x' k != [] := by
      intro k hk
      cases k with
      | zero => omega
      | succ k' => simp [pswScaledPow, wordPow, x', pswShift]
    have hmax1 : wordMax (pswScaledPow s x' k1) <= a :=
      hub _ (List.mem_append_left _ (List.mem_append_left _ (wordMax_mem _ (hwk_ne k1 hk1))))
    have hmax2 : wordMax (pswScaledPow s x' k2) <= a :=
      hub _ (List.mem_append_left _ (List.mem_append_right _ (wordMax_mem _ (hwk_ne k2 (by omega)))))
    have hmax3 : wordMax (pswScaledPow s x' k3) <= a :=
      hub _ (List.mem_append_right _ (wordMax_mem _ (hwk_ne k3 (by omega))))
    have hzero_of_lt : wordMax (pswScaledPow s x' k2) < a ->
        countLetter (pswScaledPow s x' k2) a <= countLetter (pswScaledPow s x' k1) a := by
      intro hlt
      have h0 : countLetter (pswScaledPow s x' k2) a = 0 :=
        countLetter_eq_zero_of_lt _ a (fun b hb => Int.lt_of_le_of_lt (le_wordMax _ b hb) hlt)
      omega
    by_cases hsum : weightSum x' <= 0
    . have hm1 := lemma7_eq5_wordMax_nonpos x' s k1 hxne hk1 hsum
      have hm2 := lemma7_eq5_wordMax_nonpos x' s k2 hxne (by omega) hsum
      have hm3 := lemma7_eq5_wordMax_nonpos x' s k3 hxne (by omega) hsum
      by_cases hs_pos : 0 < s
      . apply hzero_of_lt
        have hlt := int_mul_lt_mul_right_of_pos (a := (k2 : Int)) (b := (k3 : Int)) (by omega) hs_pos
        omega
      . by_cases hs_neg : s < 0
        . apply hzero_of_lt
          have hlt := int_mul_lt_mul_right_of_neg (a := (k1 : Int)) (b := (k2 : Int)) (by omega) hs_neg
          omega
        . have hs0 : s = 0 := by omega
          have hneg : weightSum x' < 0 := by
            cases hne_param with
            | inl h =>
              have hne' : Not (weightSum x' = 0) := by simpa using h
              omega
            | inr h => exact absurd hs0 (by simpa using h)
          have hwa : wordMax (psw x') <= a := by rw [hm1, hs0, Int.mul_zero, Int.zero_add] at hmax1; exact hmax1
          rw [hs0, countLetter_pswScaledPow_zero_neg x' a k1 hk1 hneg hwa,
            countLetter_pswScaledPow_zero_neg x' a k2 (by omega) hneg hwa]
          exact Nat.le_refl _
    . have hpos : 0 < weightSum x' := by omega
      have hm1 := lemma7_eq5_wordMax_nonneg x' s k1 hxne hk1 (by omega)
      have hm2 := lemma7_eq5_wordMax_nonneg x' s k2 hxne (by omega) (by omega)
      have hm3 := lemma7_eq5_wordMax_nonneg x' s k3 hxne (by omega) (by omega)
      by_cases hsp : 0 < s + weightSum x'
      . apply hzero_of_lt
        have hlt := int_mul_lt_mul_right_of_pos (a := (k2 : Int)) (b := (k3 : Int)) (by omega) hsp
        omega
      . by_cases hsn : s + weightSum x' < 0
        . apply hzero_of_lt
          have hlt := int_mul_lt_mul_right_of_neg (a := (k1 : Int)) (b := (k2 : Int)) (by omega) hsn
          omega
        . have hsz : s + weightSum x' = 0 := by omega
          have hwa : -weightSum x' + wordMax (psw x') <= a := by
            rw [hm1, hsz, Int.mul_zero] at hmax1; omega
          rw [countLetter_pswScaledPow_neg_pos x' s a k1 hk1 hpos hsz hwa,
            countLetter_pswScaledPow_neg_pos x' s a k2 (by omega) hpos hsz hwa]
          exact Nat.le_refl _

/-! ## Section 3: Subtraction-Free Lemma 8 -/

/-- Decidable membership predicate for Saarela's index class `I_0 = { i | s_i = 0 /\ Sigma(x_i) = 0 }`. -/
def inI0 (xs : List (List Int)) (i : Nat) : Bool :=
  decide (prefixWeight xs i = 0 /\ weightSum (xs.getD i []) = 0)

/-- The index list `I_0` of factors with `s_i = 0` and `Sigma(x_i) = 0`. -/
def indexI0 (xs : List (List Int)) : List Nat :=
  (List.range xs.length).filter (fun i => inI0 xs i)

/-- The complementary index list `I_1 = {0, ..., n-1} \ I_0`. -/
def indexI1 (xs : List (List Int)) : List Nat :=
  (List.range xs.length).filter (fun i => !(inI0 xs i))

/-- Subtraction-free additive form of Saarela Eq. (8):
`k * |psw(x_0)|_a = k * sum_{i in I_0} |psw(x_i)|_a + sum_{i in I_1} |psw_{k*s_i}(x_i^k)|_a`. -/
theorem lemma8_eq8_additive (x0 : List Int) (xs : List (List Int)) (k : Nat) (a : Int)
    (hx0 : weightSum x0 = 0)
    (hab : AbelianEquiv (psw (wordPow x0 k)) (psw (powerProd xs k))) :
    k * countLetter (psw x0) a =
      k * ((indexI0 xs).map (fun i => countLetter (psw (xs.getD i [])) a)).sum +
        ((indexI1 xs).map (fun i =>
          countLetter (pswScaledPow (prefixWeight xs i) (xs.getD i []) k) a)).sum := by
  have h1 := hab a
  rw [psw_wordPow_zeroSum x0 k hx0, countLetter_wordPow] at h1
  rw [psw_powerProd, countLetter_flatMap] at h1
  rw [list_sum_filter_add (List.range xs.length) (inI0 xs)] at h1
  have hI0 : ((indexI0 xs).map (fun i =>
      countLetter (pswShift ((k : Int) * prefixWeight xs i) (wordPow (xs.getD i []) k)) a)).sum =
      k * ((indexI0 xs).map (fun i => countLetter (psw (xs.getD i [])) a)).sum := by
    rw [<- list_sum_mul_left]
    congr 1
    apply List.map_congr_left
    intro i hi
    have hcond : prefixWeight xs i = 0 /\ weightSum (xs.getD i []) = 0 := by
      have hf := (List.mem_filter.mp hi).2
      unfold inI0 at hf
      exact of_decide_eq_true hf
    rw [hcond.1, Int.mul_zero]
    show countLetter (psw (wordPow (xs.getD i []) k)) a = k * countLetter (psw (xs.getD i [])) a
    rw [psw_wordPow_zeroSum _ k hcond.2, countLetter_wordPow]
  rw [h1]
  change ((indexI0 xs).map (fun i =>
      countLetter (pswShift ((k : Int) * prefixWeight xs i) (wordPow (xs.getD i []) k)) a)).sum +
      ((indexI1 xs).map (fun i =>
        countLetter (pswScaledPow (prefixWeight xs i) (xs.getD i []) k) a)).sum = _
  rw [hI0]

/-- Helper: any member `x` of `xs` occurs at some index `j < xs.length` with `xs.getD j [] = x`. -/
private theorem exists_index_getD_of_mem {alpha : Type} (xs : List (List alpha)) (x : List alpha)
    (hx : Membership.mem xs x) :
    exists j : Nat, j < xs.length /\ xs.getD j [] = x := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    cases List.mem_cons.mp hx with
    | inl h =>
      subst h
      exact Exists.intro 0 (And.intro (by simp) rfl)
    | inr h =>
      cases ih h with
      | intro j hj =>
        exact Exists.intro (j + 1) (And.intro (by simp; omega) hj.2)

/-- Saarela Lemma 8: if `x_0` is zero-sum and some `x_i` is not zero-sum, then `psw(x_0^k)` and
`psw(x_1^k ... x_n^k)` cannot be abelian equivalent for three distinct positive exponents `k1 < k2 < k3`. -/
theorem lemma8_at_most_two_abelian (x0 : List Int) (xs : List (List Int)) (k1 k2 k3 : Nat)
    (hx0 : weightSum x0 = 0)
    (hnotall : exists x, Membership.mem xs x /\ weightSum x != 0)
    (hk1 : 1 <= k1) (h12 : k1 < k2) (h23 : k2 < k3)
    (heq1 : AbelianEquiv (psw (wordPow x0 k1)) (psw (powerProd xs k1)))
    (heq2 : AbelianEquiv (psw (wordPow x0 k2)) (psw (powerProd xs k2)))
    (heq3 : AbelianEquiv (psw (wordPow x0 k3)) (psw (powerProd xs k3))) :
    False := by
  let blockOf : Nat -> List Int := fun i =>
    pswScaledPow (prefixWeight xs i) (xs.getD i []) k1 ++
    pswScaledPow (prefixWeight xs i) (xs.getD i []) k2 ++
    pswScaledPow (prefixWeight xs i) (xs.getD i []) k3
  let allI1 : List Int := (indexI1 xs).flatMap blockOf
  have hall_ne : allI1 != [] := by
    cases hnotall with
    | intro x hx =>
      cases exists_index_getD_of_mem xs x hx.1 with
      | intro j hj =>
        have hjI1 : Membership.mem (indexI1 xs) j := by
          unfold indexI1
          rw [List.mem_filter]
          refine And.intro (List.mem_range.mpr hj.1) ?_
          unfold inI0
          have hne0 : weightSum (xs.getD j []) != 0 := by rw [hj.2]; exact hx.2
          have hnot : Not (prefixWeight xs j = 0 /\ weightSum (xs.getD j []) = 0) := by
            intro h; exact absurd h.2 (bne_iff_ne.mp hne0)
          rw [decide_eq_false_iff_not.mpr hnot]; rfl
        have hxne : xs.getD j [] != [] := by
          rw [hj.2]
          cases x with
          | nil => have h0 := hx.2; simp [weightSum] at h0
          | cons _ _ => simp
        have hbk_ne : pswScaledPow (prefixWeight xs j) (xs.getD j []) k1 != [] := by
          cases k1 with
          | zero => omega
          | succ k1' =>
            cases hxj : xs.getD j [] with
            | nil => rw [hxj] at hxne; simp at hxne
            | cons _ _ => simp [pswScaledPow, wordPow, pswShift]
        have hmem_all : Membership.mem allI1 (wordMax (pswScaledPow (prefixWeight xs j) (xs.getD j []) k1)) := by
          rw [List.mem_flatMap]
          refine Exists.intro j (And.intro hjI1 ?_)
          exact List.mem_append_left _ (List.mem_append_left _ (wordMax_mem _ hbk_ne))
        cases h_all : allI1 with
        | nil => rw [h_all] at hmem_all; cases hmem_all
        | cons _ _ => simp
  let a : Int := wordMax allI1
  have ha_mem : Membership.mem allI1 a := wordMax_mem allI1 hall_ne
  let c0 : Nat := countLetter (psw x0) a
  let cI0 : Nat := ((indexI0 xs).map (fun i => countLetter (psw (xs.getD i [])) a)).sum
  let cI1 : Nat -> Nat := fun k =>
    ((indexI1 xs).map (fun i =>
      countLetter (pswScaledPow (prefixWeight xs i) (xs.getD i []) k) a)).sum
  have h8_1 : k1 * c0 = k1 * cI0 + cI1 k1 := lemma8_eq8_additive x0 xs k1 a hx0 heq1
  have h8_2 : k2 * c0 = k2 * cI0 + cI1 k2 := lemma8_eq8_additive x0 xs k2 a hx0 heq2
  have h8_3 : k3 * c0 = k3 * cI0 + cI1 k3 := lemma8_eq8_additive x0 xs k3 a hx0 heq3
  have hlt_c : cI0 < c0 := by
    rw [List.mem_flatMap] at ha_mem
    cases ha_mem with
    | intro j hj =>
      have hpos_disj : 0 < cI1 k1 \/ 0 < cI1 k2 \/ 0 < cI1 k3 := by
        cases List.mem_append.mp hj.2 with
        | inl h12m =>
          cases List.mem_append.mp h12m with
          | inl hm1 =>
            exact Or.inl (list_sum_pos_of_mem (indexI1 xs) _ j hj.1 ((countLetter_pos_iff _ a).mpr hm1))
          | inr hm2 =>
            exact Or.inr (Or.inl (list_sum_pos_of_mem (indexI1 xs) _ j hj.1 ((countLetter_pos_iff _ a).mpr hm2)))
        | inr hm3 =>
          exact Or.inr (Or.inr (list_sum_pos_of_mem (indexI1 xs) _ j hj.1 ((countLetter_pos_iff _ a).mpr hm3)))
      have hmul_lt : forall k, 1 <= k -> k * c0 = k * cI0 + cI1 k -> 0 < cI1 k -> cI0 < c0 := by
        intro k hk heq hpos
        by_cases hle : c0 <= cI0
        . have hm := Nat.mul_le_mul_left k hle
          omega
        . omega
      cases hpos_disj with
      | inl hp1 => exact hmul_lt k1 hk1 h8_1 hp1
      | inr h23p =>
        cases h23p with
        | inl hp2 => exact hmul_lt k2 (by omega) h8_2 hp2
        | inr hp3 => exact hmul_lt k3 (by omega) h8_3 hp3
  have hI1_le : cI1 k2 <= cI1 k1 := by
    apply list_sum_le_of_pointwise
    intro i hi
    have hnotI0 : weightSum (xs.getD i []) != 0 \/ prefixWeight xs i != 0 := by
      have hf := (List.mem_filter.mp hi).2
      have hfalse : inI0 xs i = false := by
        cases h : inI0 xs i with
        | false => rfl
        | true => simp [h] at hf
      unfold inI0 at hfalse
      have hnot : Not (prefixWeight xs i = 0 /\ weightSum (xs.getD i []) = 0) :=
        of_decide_eq_false hfalse
      by_cases h1 : weightSum (xs.getD i []) = 0
      . by_cases h2 : prefixWeight xs i = 0
        . exact absurd (And.intro h2 h1) hnot
        . exact Or.inr (bne_iff_ne.mpr h2)
      . exact Or.inl (bne_iff_ne.mpr h1)
    have hub_i : forall b, Membership.mem (blockOf i) b -> b <= a := by
      intro b hb
      exact le_wordMax allI1 b (List.mem_flatMap.mpr (Exists.intro i (And.intro hi hb)))
    exact lemma7_count_ge (xs.getD i []) (prefixWeight xs i) a k1 k2 k3 hnotI0 hk1 h12 h23 hub_i
  cases Nat.exists_eq_add_of_lt hlt_c with
  | intro d hd =>
    have hc1 : cI1 k1 = k1 * (d + 1) := by
      rw [hd, Nat.add_assoc, Nat.mul_add] at h8_1
      omega
    have hc2 : cI1 k2 = k2 * (d + 1) := by
      rw [hd, Nat.add_assoc, Nat.mul_add] at h8_2
      omega
    have hstrict : k1 * (d + 1) < k2 * (d + 1) :=
      Nat.mul_lt_mul_of_pos_right h12 (by omega)
    omega

/-! ## Section 4: Theorem 9 (Conjecture 1), Eq. (3) Corollary, and Boundary Cases -/

/-- Strong length-induction core of Theorem 9 over `List Int`. -/
private theorem theorem9_int_aux (N : Nat) :
    forall (x0 : List Int) (xs : List (List Int)) (k1 k2 k3 : Nat),
      x0.length <= N ->
      1 <= k1 -> k1 < k2 -> k2 < k3 ->
      wordPow x0 k1 = powerProd xs k1 ->
      wordPow x0 k2 = powerProd xs k2 ->
      wordPow x0 k3 = powerProd xs k3 ->
      AllCommute (x0 :: xs) := by
  induction N with
  | zero =>
    intro x0 xs k1 k2 k3 hlen hk1 _ _ heq1 _ _
    have hx0 : x0 = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx0
    rw [wordPow_nil] at heq1
    have hall : forall x, Membership.mem xs x -> x = [] := by
      intro x hx
      cases x with
      | nil => rfl
      | cons a rest =>
        have hmem : Membership.mem (powerProd xs k1) a :=
          (mem_powerProd_iff xs hk1 a).mpr (Exists.intro (a :: rest) (And.intro hx List.mem_cons_self))
        rw [<- heq1] at hmem
        cases hmem
    intro u hu v hv
    have hu0 : u = [] := by
      cases List.mem_cons.mp hu with
      | inl h => exact h
      | inr h => exact hall u h
    have hv0 : v = [] := by
      cases List.mem_cons.mp hv with
      | inl h => exact h
      | inr h => exact hall v h
    subst hu0 hv0
    rfl
  | succ M ih =>
    intro x0 xs k1 k2 k3 hlen hk1 h12 h23 heq1 heq2 heq3
    let x0' : List Int := zeroSumNormalize x0 x0
    let xs' : List (List Int) := xs.map (zeroSumNormalize x0)
    have hlist_norm : (x0' :: xs') = (x0 :: xs).map (zeroSumNormalize x0) := rfl
    rw [<- zeroSumNormalize_allCommute_iff x0 (x0 :: xs), <- hlist_norm]
    have hx0'_zero : weightSum x0' = 0 := weightSum_zeroSumNormalize_self x0
    have hlen' : x0'.length <= M + 1 := by rw [zeroSumNormalize_length]; exact hlen
    have heq1' : wordPow x0' k1 = powerProd xs' k1 :=
      (zeroSumNormalize_powerEq_iff x0 x0 xs k1).mpr heq1
    have heq2' : wordPow x0' k2 = powerProd xs' k2 :=
      (zeroSumNormalize_powerEq_iff x0 x0 xs k2).mpr heq2
    have heq3' : wordPow x0' k3 = powerProd xs' k3 :=
      (zeroSumNormalize_powerEq_iff x0 x0 xs k3).mpr heq3
    by_cases hall_zero : forall x, Membership.mem xs' x -> weightSum x = 0
    . by_cases hall0 : IsAllZeros x0'
      . have hxs0 : forall x, Membership.mem xs' x -> IsAllZeros x := by
          intro x hx a ha
          have hm1 : Membership.mem (powerProd xs' k1) a :=
            (mem_powerProd_iff xs' hk1 a).mpr (Exists.intro x (And.intro hx ha))
          rw [<- heq1'] at hm1
          exact hall0 a ((mem_wordPow_iff x0' hk1 a).mp hm1)
        intro u hu v hv
        have hu0 : IsAllZeros u := by
          cases List.mem_cons.mp hu with
          | inl h => subst h; exact hall0
          | inr h => exact hxs0 u h
        have hv0 : IsAllZeros v := by
          cases List.mem_cons.mp hv with
          | inl h => subst h; exact hall0
          | inr h => exact hxs0 v h
        exact wordsCommute_of_isAllZeros u v hu0 hv0
      . cases lemma6_zeroSum_compression x0' xs' hx0'_zero hall_zero hall0 with
        | intro y0 hy =>
          cases hy with
          | intro ys hys =>
            have hpow := hys.2.2.1
            have hcomm := hys.2.2.2.2
            have hy_comm : AllCommute (y0 :: ys) :=
              ih y0 ys k1 k2 k3 (by omega) hk1 h12 h23
                ((hpow k1).mpr heq1') ((hpow k2).mpr heq2') ((hpow k3).mpr heq3')
            exact hcomm.mp hy_comm
    . exfalso
      have hnotall : exists x, Membership.mem xs' x /\ weightSum x != 0 := by
        by_cases hex : exists x, Membership.mem xs' x /\ weightSum x != 0
        . exact hex
        . exfalso; apply hall_zero; intro x hx
          by_cases hx0 : weightSum x = 0
          . exact hx0
          . exact absurd (Exists.intro x (And.intro hx (by simp [hx0]))) hex
      exact lemma8_at_most_two_abelian x0' xs' k1 k2 k3 hx0'_zero hnotall hk1 h12 h23
        (abelianEquiv_of_eq (congrArg psw heq1'))
        (abelianEquiv_of_eq (congrArg psw heq2'))
        (abelianEquiv_of_eq (congrArg psw heq3'))

/-- Saarela Theorem 9 over `List Int` for ordered positive exponents `1 <= k1 < k2 < k3`. -/
theorem theorem9_int (x0 : List Int) (xs : List (List Int)) (k1 k2 k3 : Nat)
    (hk1 : 1 <= k1) (h12 : k1 < k2) (h23 : k2 < k3)
    (heq1 : wordPow x0 k1 = powerProd xs k1)
    (heq2 : wordPow x0 k2 = powerProd xs k2)
    (heq3 : wordPow x0 k3 = powerProd xs k3) :
    AllCommute (x0 :: xs) :=
  theorem9_int_aux x0.length x0 xs k1 k2 k3 (Nat.le_refl _) hk1 h12 h23 heq1 heq2 heq3

/-- Saarela Theorem 9 over any alphabet with `[DecidableEq alpha]` for ordered `1 <= k1 < k2 < k3`. -/
theorem theorem9_ordered {alpha : Type} [DecidableEq alpha]
    (x0 : List alpha) (xs : List (List alpha)) (k1 k2 k3 : Nat)
    (hk1 : 1 <= k1) (h12 : k1 < k2) (h23 : k2 < k3)
    (heq1 : wordPow x0 k1 = powerProd xs k1)
    (heq2 : wordPow x0 k2 = powerProd xs k2)
    (heq3 : wordPow x0 k3 = powerProd xs k3) :
    AllCommute (x0 :: xs) := by
  let vocab : List alpha := wordProd (x0 :: xs)
  let enc : alpha -> Int := fun a => Int.ofNat (idxIn vocab a)
  have hsub : forall w, Membership.mem (x0 :: xs) w ->
      forall a, Membership.mem w a -> Membership.mem vocab a := fun w hw a ha =>
    (mem_wordProd_iff (x0 :: xs) a).mpr (Exists.intro w (And.intro hw ha))
  have hinj : forall a b, Membership.mem vocab a -> Membership.mem vocab b ->
      enc a = enc b -> a = b := fun a b ha hb heq =>
    idxIn_inj vocab a b ha hb (Int.ofNat.inj heq)
  have hcomm_int : AllCommute ((x0.map enc) :: (xs.map (List.map enc))) :=
    theorem9_int (x0.map enc) (xs.map (List.map enc)) k1 k2 k3 hk1 h12 h23
      ((powerEq_map_iff enc vocab x0 xs k1 hsub hinj).mpr heq1)
      ((powerEq_map_iff enc vocab x0 xs k2 hsub hinj).mpr heq2)
      ((powerEq_map_iff enc vocab x0 xs k3 hsub hinj).mpr heq3)
  exact (allCommute_map_iff enc vocab (x0 :: xs) hsub hinj).mp hcomm_int

/-- Saarela Theorem 9 (Conjecture 1): if `x_0^k = x_1^k ... x_n^k` holds for three pairwise
distinct positive integers `k1, k2, k3 >= 1`, then `x_0, x_1, ..., x_n` pairwise commute. -/
theorem theorem9_commute {alpha : Type} [DecidableEq alpha]
    (x0 : List alpha) (xs : List (List alpha)) (k1 k2 k3 : Nat)
    (hk1 : 1 <= k1) (hk2 : 1 <= k2) (hk3 : 1 <= k3)
    (hne12 : k1 != k2) (hne13 : k1 != k3) (hne23 : k2 != k3)
    (heq1 : wordPow x0 k1 = powerProd xs k1)
    (heq2 : wordPow x0 k2 = powerProd xs k2)
    (heq3 : wordPow x0 k3 = powerProd xs k3) :
    AllCommute (x0 :: xs) := by
  have hn12 : Not (k1 = k2) := bne_iff_ne.mp hne12
  have hn13 : Not (k1 = k3) := bne_iff_ne.mp hne13
  have hn23 : Not (k2 = k3) := bne_iff_ne.mp hne23
  by_cases c12 : k1 < k2
  . by_cases c23 : k2 < k3
    . exact theorem9_ordered x0 xs k1 k2 k3 hk1 c12 c23 heq1 heq2 heq3
    . by_cases c13 : k1 < k3
      . exact theorem9_ordered x0 xs k1 k3 k2 hk1 c13 (by omega) heq1 heq3 heq2
      . exact theorem9_ordered x0 xs k3 k1 k2 hk3 (by omega) c12 heq3 heq1 heq2
  . by_cases c13 : k1 < k3
    . exact theorem9_ordered x0 xs k2 k1 k3 hk2 (by omega) c13 heq2 heq1 heq3
    . by_cases c23 : k2 < k3
      . exact theorem9_ordered x0 xs k2 k3 k1 hk2 c23 (by omega) heq2 heq3 heq1
      . exact theorem9_ordered x0 xs k3 k2 k1 hk3 (by omega) (by omega) heq3 heq2 heq1

/-- Conjecture 1 stated directly in terms of `SatisfiesPowerEq` (`K(x_0, ..., x_n)`). -/
theorem theorem9_conjecture1 {alpha : Type} [DecidableEq alpha]
    (x0 : List alpha) (xs : List (List alpha)) (k1 k2 k3 : Nat)
    (hne12 : k1 != k2) (hne13 : k1 != k3) (hne23 : k2 != k3)
    (h1 : SatisfiesPowerEq x0 xs k1)
    (h2 : SatisfiesPowerEq x0 xs k2)
    (h3 : SatisfiesPowerEq x0 xs k3) :
    AllCommute (x0 :: xs) :=
  theorem9_commute x0 xs k1 k2 k3 h1.1 h2.1 h3.1 hne12 hne13 hne23 h1.2 h2.2 h3.2

/-- Saarela Eq. (3) corollary: if `(x_1 ... x_n)^k = x_1^k ... x_n^k` holds for two distinct
exponents `k1, k2 >= 2`, then `x_1, ..., x_n` (and `x_1 ... x_n`) pairwise commute. -/
theorem theorem9_eq3_corollary {alpha : Type} [DecidableEq alpha]
    (xs : List (List alpha)) (k1 k2 : Nat)
    (hk1 : 2 <= k1) (hk2 : 2 <= k2) (hne : k1 != k2)
    (heq1 : wordPow (wordProd xs) k1 = powerProd xs k1)
    (heq2 : wordPow (wordProd xs) k2 = powerProd xs k2) :
    AllCommute (wordProd xs :: xs) /\ AllCommute xs := by
  have heq0 : wordPow (wordProd xs) 1 = powerProd xs 1 := by
    rw [wordPow_one, powerProd_one]
  have hall : AllCommute (wordProd xs :: xs) :=
    theorem9_commute (wordProd xs) xs 1 k1 k2 (by omega) (by omega) (by omega)
      (by simp; omega) (by simp; omega) hne heq0 heq1 heq2
  exact And.intro hall
    (fun u hu v hv => hall u (List.mem_cons_of_mem _ hu) v (List.mem_cons_of_mem _ hv))

/-- Boundary case `n = 0`: `x_0^k = []` for any `k >= 1` forces `x_0 = []` and commutation. -/
theorem theorem9_boundary_n0 {alpha : Type} (x0 : List alpha) (k : Nat)
    (hk : 1 <= k) (heq : wordPow x0 k = powerProd [] k) :
    x0 = [] /\ AllCommute [x0] := by
  have hx0 : x0 = [] := (wordPow_eq_nil_iff x0 hk).mp heq
  subst hx0
  refine And.intro rfl ?_
  intro u hu v hv
  simp only [List.mem_singleton] at hu hv
  subst hu hv; rfl

/-- Helper: positive word powers are injective (`u^k = v^k` with `k >= 1` implies `u = v`). -/
theorem wordPow_injective_of_pos {alpha : Type} (u v : List alpha) (k : Nat)
    (hk : 1 <= k) (heq : wordPow u k = wordPow v k) :
    u = v := by
  have hlen : u.length = v.length := by
    have h1 := congrArg List.length heq
    rw [wordPow_length, wordPow_length] at h1
    exact Nat.eq_of_mul_eq_mul_left (by omega) h1
  cases k with
  | zero => omega
  | succ k' =>
    rw [wordPow, wordPow] at heq
    exact (List.append_inj heq hlen).1

/-- Boundary case `n = 1`: `x_0^k = x_1^k` for any `k >= 1` forces `x_0 = x_1` and commutation. -/
theorem theorem9_boundary_n1 {alpha : Type} (x0 x1 : List alpha) (k : Nat)
    (hk : 1 <= k) (heq : wordPow x0 k = powerProd [x1] k) :
    x0 = x1 /\ AllCommute [x0, x1] := by
  simp only [powerProd, List.append_nil] at heq
  have hx : x0 = x1 := wordPow_injective_of_pos x0 x1 k hk heq
  subst hx
  refine And.intro rfl ?_
  intro u hu v hv
  have hu' : u = x0 := by
    cases List.mem_cons.mp hu with
    | inl h => exact h
    | inr h => exact List.mem_singleton.mp h
  have hv' : v = x0 := by
    cases List.mem_cons.mp hv with
    | inl h => exact h
    | inr h => exact List.mem_singleton.mp h
  subst hu' hv'; rfl

/-- Boundary case `x_0 = []`: `[]^k = powerProd xs k` for any `k >= 1` forces every `x in xs`
to be empty and all words to commute. -/
theorem theorem9_boundary_x0_empty {alpha : Type} (xs : List (List alpha)) (k : Nat)
    (hk : 1 <= k) (heq : wordPow ([] : List alpha) k = powerProd xs k) :
    (forall x, Membership.mem xs x -> x = []) /\ AllCommute ([] :: xs) := by
  rw [wordPow_nil] at heq
  have hall : forall x, Membership.mem xs x -> x = [] := by
    intro x hx
    cases x with
    | nil => rfl
    | cons a rest =>
      have hm : Membership.mem (powerProd xs k) a :=
        (mem_powerProd_iff xs hk a).mpr (Exists.intro (a :: rest) (And.intro hx List.mem_cons_self))
      rw [<- heq] at hm
      cases hm
  refine And.intro hall ?_
  intro u hu v hv
  have hu0 : u = [] := by
    cases List.mem_cons.mp hu with
    | inl h => exact h
    | inr h => exact hall u h
  have hv0 : v = [] := by
    cases List.mem_cons.mp hv with
    | inl h => exact h
    | inr h => exact hall v h
  subst hu0 hv0; rfl

/-! ## Section 5: Common-Root / Primitive-Root Equivalence and Sharpness Witnesses -/

/-- A word `r` is primitive when it is nonempty and cannot be written as `t^m` for `m != 1`. -/
def IsPrimitive {alpha : Type} (r : List alpha) : Prop :=
  Not (r = []) /\ forall t : List alpha, forall m : Nat, r = wordPow t m -> m = 1

/-- Strong-induction helper for pairwise commutation implying a common root. -/
private theorem wordsCommute_common_root_aux {alpha : Type} (N : Nat) :
    forall u v : List alpha, u.length + v.length <= N ->
      WordsCommute u v ->
      exists r : List alpha, exists p q : Nat, u = wordPow r p /\ v = wordPow r q := by
  induction N with
  | zero =>
    intro u v hlen _
    have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hv : v = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hu hv
    exact Exists.intro [] (Exists.intro 0 (Exists.intro 0 (And.intro rfl rfl)))
  | succ M ih =>
    intro u v hlen hcomm
    cases u with
    | nil =>
      exact Exists.intro v (Exists.intro 0 (Exists.intro 1 (And.intro rfl (wordPow_one v).symm)))
    | cons a u' =>
      cases v with
      | nil =>
        exact Exists.intro (a :: u')
          (Exists.intro 1 (Exists.intro 0 (And.intro (wordPow_one _).symm rfl)))
      | cons b v' =>
        let U : List alpha := a :: u'
        let V : List alpha := b :: v'
        have hlenUV : U.length + V.length <= M + 1 := hlen
        have hcomm' : U ++ V = V ++ U := hcomm
        by_cases hle : U.length <= V.length
        . have htake : U = V.take U.length := by
            have ht := congrArg (List.take U.length) hcomm'
            rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length,
              List.take_append_of_le_length hle] at ht
            exact ht
          let W : List alpha := V.drop U.length
          have hV : V = U ++ W := by
            calc
              V = V.take U.length ++ V.drop U.length := (List.take_append_drop _ _).symm
              _ = U ++ W := by rw [<- htake]
          have hW_len : W.length < V.length := by
            have h1 := congrArg List.length hV
            rw [List.length_append] at h1
            have hUpos : 1 <= U.length := by simp [U]
            omega
          have hUW : WordsCommute U W := by
            unfold WordsCommute
            have h2 : U ++ (U ++ W) = U ++ (W ++ U) := by
              rw [<- hV, hcomm', hV, List.append_assoc]
            exact (List.append_inj h2 rfl).2
          cases ih U W (by omega) hUW with
          | intro r hr =>
            cases hr with
            | intro p hp =>
              cases hp with
              | intro q hq =>
                refine Exists.intro r (Exists.intro p (Exists.intro (p + q) (And.intro hq.1 ?_)))
                show V = wordPow r (p + q)
                rw [hV, hq.1, hq.2, wordPow_add]
        . have hlt : V.length <= U.length := by omega
          have htake : V = U.take V.length := by
            have ht := congrArg (List.take V.length) hcomm'.symm
            rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length,
              List.take_append_of_le_length hlt] at ht
            exact ht
          let W : List alpha := U.drop V.length
          have hU : U = V ++ W := by
            calc
              U = U.take V.length ++ U.drop V.length := (List.take_append_drop _ _).symm
              _ = V ++ W := by rw [<- htake]
          have hW_len : W.length < U.length := by
            have h1 := congrArg List.length hU
            rw [List.length_append] at h1
            have hVpos : 1 <= V.length := by simp [V]
            omega
          have hWV : WordsCommute W V := by
            unfold WordsCommute
            have h2 : V ++ (W ++ V) = V ++ (V ++ W) := by
              rw [<- List.append_assoc, <- hU, hcomm', hU]
            exact (List.append_inj h2 rfl).2
          cases ih W V (by omega) hWV with
          | intro r hr =>
            cases hr with
            | intro p hp =>
              cases hp with
              | intro q hq =>
                refine Exists.intro r (Exists.intro (q + p) (Exists.intro q (And.intro ?_ hq.2)))
                show U = wordPow r (q + p)
                rw [hU, hq.1, hq.2, wordPow_add]

/-- Two words commute if and only if they are powers of a common word. -/
theorem wordsCommute_iff_common_root {alpha : Type} (u v : List alpha) :
    WordsCommute u v <->
      exists r : List alpha, exists p q : Nat, u = wordPow r p /\ v = wordPow r q := by
  constructor
  . exact wordsCommute_common_root_aux (u.length + v.length) u v (Nat.le_refl _)
  . intro h
    cases h with
    | intro r hr =>
      cases hr with
      | intro p hp =>
        cases hp with
        | intro q hq =>
          unfold WordsCommute
          rw [hq.1, hq.2, <- wordPow_add, <- wordPow_add, Nat.add_comm]

/-- Helper: strong induction on `|x|` proving `x ++ y^q = y^q ++ x` (`q >= 1`) implies `x ++ y = y ++ x`. -/
private theorem commute_of_commute_pow_aux {alpha : Type} (N : Nat) :
    forall (x y : List alpha) (q : Nat), x.length <= N -> 1 <= q ->
      x ++ wordPow y q = wordPow y q ++ x -> WordsCommute x y := by
  induction N with
  | zero =>
    intro x y _ hlen _ _
    have hx : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hx; simp [WordsCommute]
  | succ M ih =>
    intro x y q hlen hq hcomm
    by_cases hle : x.length <= y.length
    . cases q with
      | zero => omega
      | succ q' =>
        cases q' with
        | zero =>
          simpa [wordPow, WordsCommute] using hcomm
        | succ q'' =>
          have htake_x : x = y.take x.length := by
            have ht := congrArg (List.take x.length) hcomm
            rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length,
              wordPow, List.append_assoc, List.take_append_of_le_length hle] at ht
            exact ht
          have hy_split : y = x ++ y.drop x.length := by
            calc
              y = y.take x.length ++ y.drop x.length := (List.take_append_drop _ _).symm
              _ = x ++ y.drop x.length := by rw [<- htake_x]
          have h2 : (x ++ y) ++ wordPow y (q'' + 1) =
              (y ++ x) ++ (y.drop x.length ++ wordPow y q'' ++ x) := by
            have h1 : x ++ (y ++ wordPow y (q'' + 1)) = (y ++ (y ++ wordPow y q'')) ++ x := hcomm
            calc
              (x ++ y) ++ wordPow y (q'' + 1)
                  = x ++ (y ++ wordPow y (q'' + 1)) := by rw [List.append_assoc]
              _ = (y ++ (y ++ wordPow y q'')) ++ x := h1
              _ = (y ++ ((x ++ y.drop x.length) ++ wordPow y q'')) ++ x := by rw [<- hy_split]
              _ = (y ++ x) ++ (y.drop x.length ++ wordPow y q'' ++ x) := by
                    simp only [List.append_assoc]
          have ht2 := congrArg (List.take (x.length + y.length)) h2
          have hlen1 : (x ++ y).length = x.length + y.length := List.length_append
          have hlen2 : (y ++ x).length = x.length + y.length := by rw [List.length_append]; omega
          have htake1 : ((x ++ y) ++ wordPow y (q'' + 1)).take (x.length + y.length) = x ++ y := by
            rw [<- hlen1, List.take_left]
          have htake2 :
              ((y ++ x) ++ (y.drop x.length ++ wordPow y q'' ++ x)).take (x.length + y.length) =
                y ++ x := by
            rw [<- hlen2, List.take_left]
          rw [htake1, htake2] at ht2
          exact ht2
    . have hlt : y.length < x.length := by omega
      cases y with
      | nil => simp [WordsCommute]
      | cons b y' =>
        let Y : List alpha := b :: y'
        have hYle : Y.length <= x.length := by show (b :: y').length <= x.length; omega
        have htake_Y : Y = x.take Y.length := by
          cases q with
          | zero => omega
          | succ q' =>
            have ht := congrArg (List.take Y.length) hcomm.symm
            rw [wordPow, List.append_assoc, List.take_left,
              List.take_append_of_le_length hYle] at ht
            exact ht
        let x' : List alpha := x.drop Y.length
        have hx_split : x = Y ++ x' := by rw [htake_Y, List.take_append_drop]
        have hx'_len : x'.length <= M := by
          have h1 := congrArg List.length hx_split
          rw [List.length_append] at h1
          have hYpos : 1 <= Y.length := by simp [Y]
          omega
        have hcomm' : x' ++ wordPow Y q = wordPow Y q ++ x' := by
          have hbig : Y ++ (x' ++ wordPow Y q) = Y ++ (wordPow Y q ++ x') := by
            calc
              Y ++ (x' ++ wordPow Y q) = (Y ++ x') ++ wordPow Y q := by rw [List.append_assoc]
              _ = x ++ wordPow Y q := by rw [<- hx_split]
              _ = wordPow Y q ++ x := hcomm
              _ = wordPow Y q ++ (Y ++ x') := by rw [hx_split]
              _ = (wordPow Y q ++ Y) ++ x' := by rw [List.append_assoc]
              _ = (Y ++ wordPow Y q) ++ x' := by rw [wordPow_comm_self]
              _ = Y ++ (wordPow Y q ++ x') := by rw [List.append_assoc]
          exact (List.append_inj hbig rfl).2
        have hcx' : WordsCommute x' Y := ih x' Y q hx'_len hq hcomm'
        unfold WordsCommute
        rw [hx_split, List.append_assoc, hcx', <- List.append_assoc]

/-- If `x` commutes with `y^q` for some `q >= 1`, then `x` commutes with `y`. -/
theorem commute_of_commute_pow {alpha : Type} (x y : List alpha) (q : Nat)
    (hq : 1 <= q) (hcomm : x ++ wordPow y q = wordPow y q ++ x) :
    WordsCommute x y :=
  commute_of_commute_pow_aux x.length x y q (Nat.le_refl _) hq hcomm

/-- If `u^p = v^q` for positive `p, q >= 1`, then `u` and `v` commute. -/
theorem commute_of_pow_eq_pow {alpha : Type} (u v : List alpha) (p q : Nat)
    (_hp : 1 <= p) (hq : 1 <= q) (heq : wordPow u p = wordPow v q) :
    WordsCommute u v := by
  have hcomm : u ++ wordPow v q = wordPow v q ++ u := by
    rw [<- heq, wordPow_comm_self]
  exact commute_of_commute_pow u v q hq hcomm

/-- Strong-induction helper for primitive root existence. -/
private theorem exists_primitive_root_aux {alpha : Type} (N : Nat) :
    forall w : List alpha, w.length <= N -> Not (w = []) ->
      exists r : List alpha, exists m : Nat, IsPrimitive r /\ 1 <= m /\ w = wordPow r m := by
  induction N with
  | zero =>
    intro w hlen hne
    exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hne
  | succ M ih =>
    intro w hlen hne
    by_cases hprim : IsPrimitive w
    . exact Exists.intro w (Exists.intro 1 (And.intro hprim (And.intro (by omega) (wordPow_one w).symm)))
    . have hnot : Not (forall t : List alpha, forall m : Nat, w = wordPow t m -> m = 1) :=
        fun hall => hprim (And.intro hne hall)
      have hex : exists t : List alpha, exists m : Nat, w = wordPow t m /\ Not (m = 1) := by
        by_cases h : exists t : List alpha, exists m : Nat, w = wordPow t m /\ Not (m = 1)
        . exact h
        . exfalso; apply hnot; intro t m htm
          by_cases hm1 : m = 1
          . exact hm1
          . exact absurd (Exists.intro t (Exists.intro m (And.intro htm hm1))) h
      cases hex with
      | intro t ht =>
        cases ht with
        | intro m hm =>
          have hm2 : 2 <= m := by
            cases m with
            | zero => rw [wordPow] at hm; exact absurd hm.1 hne
            | succ m' => have hmne1 := hm.2; omega
          have htne : Not (t = []) := by
            intro htnil
            rw [htnil, wordPow_nil] at hm
            exact hne hm.1
          have htlen : t.length <= M := by
            have h1 := congrArg List.length hm.1
            rw [wordPow_length] at h1
            have htpos : 1 <= t.length := by
              cases t with
              | nil => exact absurd rfl htne
              | cons _ _ => simp
            have hmul : 2 * t.length <= m * t.length := Nat.mul_le_mul_right t.length hm2
            omega
          cases ih t htlen htne with
          | intro r hr =>
            cases hr with
            | intro k hk =>
              refine Exists.intro r (Exists.intro (k * m) (And.intro hk.1 (And.intro ?_ ?_)))
              . have hk1 := hk.2.1
                have hm1 : 1 <= m := by omega
                calc
                  1 = 1 * 1 := rfl
                  _ <= k * m := Nat.mul_le_mul hk1 hm1
              . rw [hm.1, hk.2.2, wordPow_mul]

/-- Every nonempty word is a positive power of a primitive word. -/
theorem exists_primitive_root {alpha : Type} (w : List alpha) (hne : Not (w = [])) :
    exists r : List alpha, exists m : Nat, IsPrimitive r /\ 1 <= m /\ w = wordPow r m :=
  exists_primitive_root_aux w.length w (Nat.le_refl _) hne

/-- Uniqueness of primitive root: two positive powers of primitive words coincide only if their roots do. -/
theorem primitive_root_unique {alpha : Type} (r1 r2 : List alpha) (p q : Nat)
    (h1 : IsPrimitive r1) (h2 : IsPrimitive r2) (hp : 1 <= p) (hq : 1 <= q)
    (heq : wordPow r1 p = wordPow r2 q) :
    r1 = r2 := by
  have hcomm := commute_of_pow_eq_pow r1 r2 p q hp hq heq
  cases (wordsCommute_iff_common_root r1 r2).mp hcomm with
  | intro t ht =>
    cases ht with
    | intro a ha =>
      cases ha with
      | intro b hb =>
        have ha1 : a = 1 := h1.2 t a hb.1
        have hb1 : b = 1 := h2.2 t b hb.2
        rw [hb.1, hb.2, ha1, hb1]

/-- A tuple of words pairwise commutes if and only if all of its words are powers of a common word. -/
theorem allCommute_iff_common_root {alpha : Type} (ws : List (List alpha)) :
    AllCommute ws <->
      exists r : List alpha, forall w, Membership.mem ws w -> exists m : Nat, w = wordPow r m := by
  constructor
  . intro hcomm
    by_cases hall_nil : forall w, Membership.mem ws w -> w = []
    . refine Exists.intro [] ?_
      intro w hw
      exact Exists.intro 0 (hall_nil w hw)
    . have hex_ne : exists w0, Membership.mem ws w0 /\ Not (w0 = []) := by
        by_cases h : exists w0, Membership.mem ws w0 /\ Not (w0 = [])
        . exact h
        . exfalso; apply hall_nil; intro w hw
          cases w with
          | nil => rfl
          | cons a rest =>
            exact absurd (Exists.intro (a :: rest) (And.intro hw (by simp))) h
      cases hex_ne with
      | intro w0 hw0 =>
        cases exists_primitive_root w0 hw0.2 with
        | intro r hr =>
          cases hr with
          | intro p hp =>
            refine Exists.intro r ?_
            intro w hw
            have hcw : w ++ wordPow r p = wordPow r p ++ w := by
              rw [<- hp.2.2]; exact hcomm w hw w0 hw0.1
            have hcr : WordsCommute w r := commute_of_commute_pow w r p hp.2.1 hcw
            cases (wordsCommute_iff_common_root w r).mp hcr with
            | intro t ht =>
              cases ht with
              | intro a ha =>
                cases ha with
                | intro b hb =>
                  have hb1 : b = 1 := hp.1.2 t b hb.2
                  rw [hb1, wordPow_one] at hb
                  exact Exists.intro a (by rw [hb.1, hb.2])
  . intro h
    cases h with
    | intro r hr =>
      intro u hu v hv
      cases hr u hu with
      | intro p hp =>
        cases hr v hv with
        | intro q hq =>
          unfold WordsCommute
          rw [hp, hq, <- wordPow_add, <- wordPow_add, Nat.add_comm]

/-- When a tuple contains a nonempty word, pairwise commutation is equivalent to sharing a common
primitive root. -/
theorem allCommute_iff_common_primitive_root {alpha : Type} (ws : List (List alpha))
    (hne : exists w0, Membership.mem ws w0 /\ Not (w0 = [])) :
    AllCommute ws <->
      exists r : List alpha, IsPrimitive r /\
        forall w, Membership.mem ws w -> exists m : Nat, w = wordPow r m := by
  constructor
  . intro hcomm
    cases hne with
    | intro w0 hw0 =>
      cases exists_primitive_root w0 hw0.2 with
      | intro r hr =>
        cases hr with
        | intro p hp =>
          refine Exists.intro r (And.intro hp.1 ?_)
          intro w hw
          have hcw : w ++ wordPow r p = wordPow r p ++ w := by
            rw [<- hp.2.2]; exact hcomm w hw w0 hw0.1
          have hcr : WordsCommute w r := commute_of_commute_pow w r p hp.2.1 hcw
          cases (wordsCommute_iff_common_root w r).mp hcr with
          | intro t ht =>
            cases ht with
            | intro a ha =>
              cases ha with
              | intro b hb =>
                have hb1 : b = 1 := hp.1.2 t b hb.2
                rw [hb1, wordPow_one] at hb
                exact Exists.intro a (by rw [hb.1, hb.2])
  . intro h
    cases h with
    | intro r hr =>
      exact (allCommute_iff_common_root ws).mpr (Exists.intro r hr.2)

/-- Common-root form of Saarela Theorem 9: three distinct positive solutions force all words
`x_0, x_1, ..., x_n` to be powers of a single common word `r`. -/
theorem theorem9_common_root {alpha : Type} [DecidableEq alpha]
    (x0 : List alpha) (xs : List (List alpha)) (k1 k2 k3 : Nat)
    (hk1 : 1 <= k1) (hk2 : 1 <= k2) (hk3 : 1 <= k3)
    (hne12 : k1 != k2) (hne13 : k1 != k3) (hne23 : k2 != k3)
    (heq1 : wordPow x0 k1 = powerProd xs k1)
    (heq2 : wordPow x0 k2 = powerProd xs k2)
    (heq3 : wordPow x0 k3 = powerProd xs k3) :
    exists r : List alpha,
      forall w, Membership.mem (x0 :: xs) w -> exists m : Nat, w = wordPow r m :=
  (allCommute_iff_common_root (x0 :: xs)).mp
    (theorem9_commute x0 xs k1 k2 k3 hk1 hk2 hk3 hne12 hne13 hne23 heq1 heq2 heq3)

/-- Canonical sharpness word `x_0 = ababa` (`a = 0, b = 1`) from Saarela Section 1. -/
def sharpnessX0 : List Nat := [0, 1, 0, 1, 0]

/-- Canonical sharpness right-hand tuple `[ab, a, ba]` (`a = 0, b = 1`) from Saarela Section 1. -/
def sharpnessXs : List (List Nat) := [[0, 1], [0], [1, 0]]

/-- Sharpness of three exponents: `(ababa)^k = (ab)^k a^k (ba)^k` holds for `k = 1` and `k = 2`,
fails at `k = 3`, and the words do not commute. -/
theorem saarela17_sharpness_two_exponents :
    SatisfiesPowerEq sharpnessX0 sharpnessXs 1 /\
    SatisfiesPowerEq sharpnessX0 sharpnessXs 2 /\
    Not (SatisfiesPowerEq sharpnessX0 sharpnessXs 3) /\
    Not (AllCommute (sharpnessX0 :: sharpnessXs)) := by
  refine And.intro (And.intro (by omega) (by decide))
    (And.intro (And.intro (by omega) (by decide)) (And.intro ?_ ?_))
  . intro h
    have hbad : wordPow sharpnessX0 3 != powerProd sharpnessXs 3 := by decide
    exact absurd h.2 (by simpa using hbad)
  . intro hcomm
    have hc := hcomm [0, 1] (by simp [sharpnessXs]) [0] (by simp [sharpnessXs])
    have hbad : Not (WordsCommute ([0, 1] : List Nat) [0]) := by
      unfold WordsCommute
      decide
    exact hbad hc

/-- Positivity necessity (`k >= 1`): `(ababa)^k = (ab)^k a^k (ba)^k` holds for three distinct
natural numbers `k = 0, 1, 2`, yet the words do not commute. -/
theorem saarela17_k0_counterexample :
    wordPow sharpnessX0 0 = powerProd sharpnessXs 0 /\
    wordPow sharpnessX0 1 = powerProd sharpnessXs 1 /\
    wordPow sharpnessX0 2 = powerProd sharpnessXs 2 /\
    Not (AllCommute (sharpnessX0 :: sharpnessXs)) :=
  And.intro (by decide)
    (And.intro (by decide)
      (And.intro (by decide) saarela17_sharpness_two_exponents.2.2.2))

end PNP.Saarela17PowerProductCommutationTheorem
