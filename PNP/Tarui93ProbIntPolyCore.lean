/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Probabilistic Integer Polynomials and Dyadic Isolation (`PNP.Tarui93ProbIntPolyCore`)

This module develops the combinatorial core of Jun Tarui, *Probabilistic polynomials, `AC⁰`
functions, and the polynomial-time hierarchy*, *Theoretical Computer Science* 113(1), pp. 167–183,
1993 (`doi:10.1016/0304-3975(93)90214-e`): exact `{0, 1}`-valued probabilistic polynomials over
`ℤ` for unbounded fan-in `OR` and `AND`, built from Valiant–Vazirani isolation with
pairwise-independent `GF(2)`-affine hash functions and no modular arithmetic.

## Core Contents

1. **Formal integer polynomials (`IntPolyExpr`)**: an explicit expression syntax with `eval`,
   `totalDeg`, and `termCount`, finite sums/products (`sumList`, `prodList`), and `oneMinus`.
2. **Coin words (`allWords`, `wcount`)**: the list of all `2 ^ n` bit words of length `n` and the
   exact counting function `wcount n P`, with splitting lemmas for independent blocks of coins.
3. **Abstract isolation (`isolation_card_bound`)**: for any pairwise-independent hit family with
   range `M` and any target set `T` with `M / 4 ≤ |T| ≤ M / 2 + 1`, at least a `1 / 8` fraction of
   seeds hit exactly one element of `T` (pure finite counting, no real analysis).
4. **Affine `GF(2)` hash rows (`rowWalk`, `rowBit`, `hitRows`)**: a concrete stream-walking
   inner-product hash on bit words, with exact one-point and two-point hit counts
   (`hitRows_count`, `hitRows_pair_count`), giving `tarui93_vv_isolation_prob` and its `t`-trial
   amplification `tarui93_vv_amplified` with failure probability at most `(7 / 8) ^ t`.
5. **Tarui's gadgets (`hashedSumPoly`, `trialProdPoly`, `taruiOrPoly`, `taruiAndPoly`)**: the
   polynomial `1 - ∏ (1 - L)` over hashed linear forms `L`, with degree bound, zero false
   positives, and exact value `1` whenever some trial isolates (`tarui93_or_poly`,
   `tarui93_and_poly`).
-/

set_option autoImplicit false

namespace PNP.Tarui93ProbIntPolyCore

/-! ## Section 1: Formal Integer Polynomial Expressions -/

/-- Formal integer polynomial expressions in `n` variables: integer constants, variables, binary
sums, and binary products. -/
inductive IntPolyExpr (n : ℕ) : Type
  | const (c : ℤ)
  | var (i : Fin n)
  | add (p q : IntPolyExpr n)
  | mul (p q : IntPolyExpr n)
  deriving DecidableEq, Repr

namespace IntPolyExpr

variable {n : ℕ}

/-- Evaluate a polynomial expression at an integer point `x`. -/
def eval : IntPolyExpr n → (Fin n → ℤ) → ℤ
  | const c, _ => c
  | var i, x => x i
  | add p q, x => p.eval x + q.eval x
  | mul p q, x => p.eval x * q.eval x

/-- Syntactic total degree: constants `0`, variables `1`, sums take `max`, products add. -/
def totalDeg : IntPolyExpr n → ℕ
  | const _ => 0
  | var _ => 1
  | add p q => max p.totalDeg q.totalDeg
  | mul p q => p.totalDeg + q.totalDeg

/-- Number of terms in the fully distributed expansion: sums add, products multiply. -/
def termCount : IntPolyExpr n → ℕ
  | const _ => 1
  | var _ => 1
  | add p q => p.termCount + q.termCount
  | mul p q => p.termCount * q.termCount

/-- The polynomial `1 - p`. -/
def oneMinus (p : IntPolyExpr n) : IntPolyExpr n := add (const 1) (mul (const (-1)) p)

/-- Sum of a list of polynomial expressions (the empty sum is `0`). -/
def sumList : List (IntPolyExpr n) → IntPolyExpr n
  | [] => const 0
  | p :: ps => add p (sumList ps)

/-- Product of a list of polynomial expressions (the empty product is `1`). -/
def prodList : List (IntPolyExpr n) → IntPolyExpr n
  | [] => const 1
  | p :: ps => mul p (prodList ps)

/-- Evaluation of `oneMinus p` is `1 - p.eval x`. -/
@[simp] theorem eval_oneMinus (p : IntPolyExpr n) (x : Fin n → ℤ) :
    (oneMinus p).eval x = 1 - p.eval x := by
  simp [oneMinus, eval]; ring

/-- `oneMinus` preserves the syntactic total degree. -/
@[simp] theorem totalDeg_oneMinus (p : IntPolyExpr n) : (oneMinus p).totalDeg = p.totalDeg := by
  simp [oneMinus, totalDeg]

/-- Evaluation commutes with `sumList`. -/
theorem eval_sumList (ps : List (IntPolyExpr n)) (x : Fin n → ℤ) :
    (sumList ps).eval x = (ps.map fun p => p.eval x).sum := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [sumList, eval, ih]

/-- Evaluation commutes with `prodList`. -/
theorem eval_prodList (ps : List (IntPolyExpr n)) (x : Fin n → ℤ) :
    (prodList ps).eval x = (ps.map fun p => p.eval x).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [prodList, eval, ih]

/-- A sum of polynomials of degree at most `D` has degree at most `D`. -/
theorem totalDeg_sumList_le {ps : List (IntPolyExpr n)} {D : ℕ}
    (h : ∀ p ∈ ps, p.totalDeg ≤ D) : (sumList ps).totalDeg ≤ D := by
  induction ps with
  | nil => simp [sumList, totalDeg]
  | cons p ps ih =>
    simp only [sumList, totalDeg]
    exact max_le (h p (by simp)) (ih fun q hq => h q (by simp [hq]))

/-- A product of `k` polynomials of degree at most `D` has degree at most `k * D`. -/
theorem totalDeg_prodList_le {ps : List (IntPolyExpr n)} {D : ℕ}
    (h : ∀ p ∈ ps, p.totalDeg ≤ D) : (prodList ps).totalDeg ≤ ps.length * D := by
  induction ps with
  | nil => simp [prodList, totalDeg]
  | cons p ps ih =>
    simp only [prodList, totalDeg, List.length_cons]
    have h1 := h p (by simp)
    have h2 := ih fun q hq => h q (by simp [hq])
    calc p.totalDeg + (prodList ps).totalDeg ≤ D + ps.length * D := Nat.add_le_add h1 h2
      _ = (ps.length + 1) * D := by ring

/-- Simultaneous substitution of polynomials `gs` for the variables of `p`. -/
def subst {m k : ℕ} : IntPolyExpr m → (Fin m → IntPolyExpr k) → IntPolyExpr k
  | const c, _ => const c
  | var i, gs => gs i
  | add p q, gs => add (p.subst gs) (q.subst gs)
  | mul p q, gs => mul (p.subst gs) (q.subst gs)

/-- Evaluation of a substituted polynomial equals outer evaluation on the substituted values. -/
theorem eval_subst {m k : ℕ} (p : IntPolyExpr m) (gs : Fin m → IntPolyExpr k) (x : Fin k → ℤ) :
    (p.subst gs).eval x = p.eval fun i => (gs i).eval x := by
  induction p with
  | const c => rfl
  | var i => rfl
  | add p q ihp ihq => simp [subst, eval, ihp, ihq]
  | mul p q ihp ihq => simp [subst, eval, ihp, ihq]

/-- Substituting polynomials of degree at most `D` multiplies total degree by at most `D`. -/
theorem totalDeg_subst_le {m k : ℕ} (p : IntPolyExpr m) (gs : Fin m → IntPolyExpr k) {D : ℕ}
    (hgs : ∀ i, (gs i).totalDeg ≤ D) : (p.subst gs).totalDeg ≤ p.totalDeg * D := by
  induction p with
  | const _ => simp [subst, totalDeg]
  | var i => simpa [subst, totalDeg] using hgs i
  | add p q ihp ihq =>
    simp only [subst, totalDeg]
    exact max_le (ihp.trans (Nat.mul_le_mul_right D (le_max_left _ _)))
      (ihq.trans (Nat.mul_le_mul_right D (le_max_right _ _)))
  | mul p q ihp ihq =>
    simp only [subst, totalDeg]
    calc (p.subst gs).totalDeg + (q.subst gs).totalDeg
        ≤ p.totalDeg * D + q.totalDeg * D := Nat.add_le_add ihp ihq
      _ = (p.totalDeg + q.totalDeg) * D := by ring

end IntPolyExpr

/-- A finite-seed probabilistic integer polynomial in `n` variables, parameterized by coin words
of length `coinLen`, with uniform degree bound `degBound`. -/
structure ProbIntPoly (n : ℕ) where
  -- Number of random coin bits consumed by the polynomial distribution.
  coinLen : ℕ
  -- The integer polynomial emitted for each coin word.
  poly : List Bool → IntPolyExpr n
  -- Uniform upper bound on the syntactic total degree across all coin words.
  degBound : ℕ
  -- Every emitted polynomial has total degree at most `degBound`.
  deg_le : ∀ w, (poly w).totalDeg ≤ degBound

/-- The integer point `{0, 1}^n ⊆ ℤ^n` associated with a Boolean assignment. -/
def boolPt {n : ℕ} (x : Fin n → Bool) : Fin n → ℤ := fun i => if x i then 1 else 0

/-! ## Section 2: Coin Words and Exact Counting -/

/-- All `2 ^ n` bit words of length `n`, in the order produced by prepending one bit at a time. -/
def allWords : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (allWords n).flatMap fun w => [false :: w, true :: w]

/-- Membership in `allWords n` is exactly having length `n`. -/
theorem mem_allWords {n : ℕ} {w : List Bool} : w ∈ allWords n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [allWords]
  | succ n ih =>
    simp only [allWords, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨u, hu, rfl | rfl⟩ <;> simp [ih.mp hu]
    · intro hw
      cases w with
      | nil => simp at hw
      | cons b u =>
        refine ⟨u, ih.mpr (by simpa using hw), ?_⟩
        cases b <;> simp

/-- Summing over a `flatMap` is summing the inner sums. -/
theorem sum_map_flatMap {α β M : Type} [AddCommMonoid M] (l : List α) (g : α → List β)
    (f : β → M) : ((l.flatMap g).map f).sum = (l.map fun a => ((g a).map f).sum).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

/-- One-step recursion for sums over `allWords (n + 1)`: split on the leading bit. -/
theorem sum_allWords_succ {M : Type} [AddCommMonoid M] (n : ℕ) (f : List Bool → M) :
    ((allWords (n + 1)).map f).sum =
      ((allWords n).map fun w => f (false :: w) + f (true :: w)).sum := by
  rw [allWords, sum_map_flatMap]
  simp

/-- Sums over `allWords (a + b)` split as iterated sums over a prefix and a suffix. -/
theorem sum_allWords_add {M : Type} [AddCommMonoid M] (a b : ℕ) (f : List Bool → M) :
    ((allWords (a + b)).map f).sum =
      ((allWords a).map fun u => ((allWords b).map fun v => f (u ++ v)).sum).sum := by
  induction a generalizing f with
  | zero => simp [allWords]
  | succ a ih =>
    have hab : a + 1 + b = (a + b) + 1 := by omega
    rw [hab, sum_allWords_succ, ih, sum_allWords_succ]
    simp [List.sum_map_add]

/-- Summing a constant natural number over a list. -/
theorem sum_map_const_nat {α : Type} (l : List α) (c : ℕ) :
    (l.map fun _ => c).sum = l.length * c := by
  induction l with
  | nil => simp
  | cons a l _ => simp [Nat.succ_mul, Nat.add_comm]

/-- `allWords n` has exactly `2 ^ n` elements. -/
theorem length_allWords (n : ℕ) : (allWords n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h := sum_allWords_succ (M := ℕ) n (fun _ => 1)
    rw [sum_map_const_nat, sum_map_const_nat, ih] at h
    rw [pow_succ]; omega

/-- `allWords n` has no duplicates. -/
theorem nodup_allWords (n : ℕ) : (allWords n).Nodup := by
  induction n with
  | zero => simp [allWords]
  | succ n ih =>
    rw [allWords, List.nodup_flatMap]
    refine ⟨fun w _ => by simp, ih.pairwise_of_forall_ne fun a _ b _ hab => ?_⟩
    simp only [Function.onFun, List.disjoint_left, List.mem_cons, List.not_mem_nil, or_false]
    rintro w (rfl | rfl) (h | h) <;> simp_all

/-- Number of words `w` of length `n` with `P w = true`. -/
def wcount (n : ℕ) (P : List Bool → Bool) : ℕ := (allWords n).countP P

/-- `countP` as a sum of `0/1` indicators. -/
theorem countP_eq_sum_ite {α : Type} (l : List α) (P : α → Bool) :
    l.countP P = (l.map fun a => if P a then 1 else 0).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : P a <;> simp [h, ih, Nat.add_comm]

/-- `wcount` as a sum of indicators over `allWords n`. -/
theorem wcount_eq_sum (n : ℕ) (P : List Bool → Bool) :
    wcount n P = ((allWords n).map fun w => if P w then 1 else 0).sum :=
  countP_eq_sum_ite _ _

/-- `wcount` only depends on the predicate on words of the right length. -/
theorem wcount_congr {n : ℕ} {P Q : List Bool → Bool}
    (h : ∀ w, w.length = n → P w = Q w) : wcount n P = wcount n Q := by
  unfold wcount
  exact List.countP_congr fun w hw => by rw [h w (mem_allWords.mp hw)]

/-- `wcount` is monotone under pointwise implication on words of the right length. -/
theorem wcount_mono {n : ℕ} {P Q : List Bool → Bool}
    (h : ∀ w, w.length = n → P w = true → Q w = true) : wcount n P ≤ wcount n Q := by
  unfold wcount
  exact List.countP_mono_left fun w hw => h w (mem_allWords.mp hw)

/-- At most `2 ^ n` words satisfy any predicate. -/
theorem wcount_le (n : ℕ) (P : List Bool → Bool) : wcount n P ≤ 2 ^ n := by
  unfold wcount
  exact (List.countP_le_length).trans_eq (length_allWords n)

/-- Every word satisfies the constantly-true predicate. -/
theorem wcount_true (n : ℕ) : wcount n (fun _ => true) = 2 ^ n := by
  unfold wcount
  rw [List.countP_true, length_allWords]

/-- Complementary predicates partition the `2 ^ n` words. -/
theorem wcount_add_not (n : ℕ) (P : List Bool → Bool) :
    wcount n P + wcount n (fun w => !P w) = 2 ^ n := by
  rw [← length_allWords n]
  unfold wcount
  have := List.length_eq_countP_add_countP (l := allWords n) P
  simp only [Bool.not_eq_true] at this
  rw [this]
  congr 1
  exact List.countP_congr fun w _ => by cases P w <;> simp

/-- Union bound for `wcount`. -/
theorem wcount_or_le (n : ℕ) (P Q : List Bool → Bool) :
    wcount n (fun w => P w || Q w) ≤ wcount n P + wcount n Q := by
  unfold wcount
  induction allWords n with
  | nil => simp
  | cons w l ih =>
    simp only [List.countP_cons]
    cases P w <;> cases Q w <;> simp <;> omega

/-- Counting over `allWords (a + b)` splits over prefixes of length `a`. -/
theorem wcount_add_split (a b : ℕ) (P : List Bool → Bool) :
    wcount (a + b) P = ((allWords a).map fun u => wcount b fun v => P (u ++ v)).sum := by
  rw [wcount_eq_sum, sum_allWords_add]
  simp only [wcount_eq_sum]

/-- Independent prefix and suffix events multiply. -/
theorem wcount_mul_of_split {a b : ℕ} {P Q R : List Bool → Bool}
    (h : ∀ u v, u.length = a → v.length = b → P (u ++ v) = (Q u && R v)) :
    wcount (a + b) P = wcount a Q * wcount b R := by
  rw [wcount_add_split, wcount_eq_sum a Q, ← List.sum_map_mul_right]
  refine congrArg List.sum (List.map_congr_left fun u hu => ?_)
  by_cases hQ : Q u
  · simp only [hQ, ↓reduceIte, one_mul]
    exact wcount_congr fun v hv => by rw [h u v (mem_allWords.mp hu) hv, hQ, Bool.true_and]
  · simp only [hQ]
    have : wcount b (fun v => P (u ++ v)) = wcount b (fun _ => false) :=
      wcount_congr fun v hv => by
        rw [h u v (mem_allWords.mp hu) hv]; simp [hQ]
    rw [this]; simp [wcount]

/-- An event depending only on the first `a` coins has probability unchanged by extra coins. -/
theorem wcount_prefix {a b : ℕ} {P Q : List Bool → Bool}
    (h : ∀ u v, u.length = a → v.length = b → P (u ++ v) = Q u) :
    wcount (a + b) P = wcount a Q * 2 ^ b := by
  rw [← wcount_true b]
  exact wcount_mul_of_split fun u v hu hv => by rw [h u v hu hv]; simp

/-! ## Section 3: Abstract Pairwise-Independent Scale-Isolation Bound -/

/-- Elementary pointwise lower bound for the indicator `[c = 1]` in terms of `c` and `c * (c - 1)`.
Holds with equality for `c ∈ {0, 1}` and strictly (`0 ≥ c * (2 - c)`) for `c ≥ 2`. -/
theorem indicator_eq_one_ge_int (c : ℕ) :
    (c : ℤ) - (c : ℤ) * ((c : ℤ) - 1) ≤ if c = 1 then (1 : ℤ) else 0 := by
  match c with
  | 0 => norm_num
  | 1 => norm_num
  | n + 2 =>
    have h1 : ¬ (n + 2 = 1) := by omega
    simp only [h1, ↓reduceIte]
    push_cast
    have hn : (0 : ℤ) ≤ n := Nat.cast_nonneg n
    nlinarith

/-- Number of elements of `T` hit by seed `s`. -/
def hitCount {α β : Type} (hit : β → α → Bool) (s : β) (T : Finset α) : ℕ :=
  (T.filter fun i => hit s i).card

/-- Double-counting the sum of hit counts over a finite seed space `S`. -/
theorem sum_hitCount_eq {α β : Type} [DecidableEq α] [DecidableEq β]
    (S : Finset β) (T : Finset α) (hit : β → α → Bool) :
    ∑ s ∈ S, hitCount hit s T = ∑ i ∈ T, (S.filter fun s => hit s i).card := by
  unfold hitCount
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]

/-- Double-counting ordered distinct hit pairs `hitCount * (hitCount - 1)` over `S`. -/
theorem sum_hitCount_mul_pred_eq {α β : Type} [DecidableEq α] [DecidableEq β]
    (S : Finset β) (T : Finset α) (hit : β → α → Bool) :
    ∑ s ∈ S, hitCount hit s T * (hitCount hit s T - 1) =
      ∑ p ∈ T.offDiag, (S.filter fun s => hit s p.1 && hit s p.2).card := by
  have hcard : ∀ s, hitCount hit s T * (hitCount hit s T - 1) =
      ((T.filter fun i => hit s i).offDiag).card := by
    intro s
    rw [Finset.offDiag_card, hitCount]
    cases (T.filter fun i => hit s i).card with
    | zero => simp
    | succ k =>
      have : (k + 1) * (k + 1) - (k + 1) = (k + 1) * k := by
        rw [Nat.mul_succ]; omega
      simpa using this.symm
  simp_rw [hcard]
  have hfilt : ∀ s, (T.filter fun i => hit s i).offDiag =
      T.offDiag.filter fun p => hit s p.1 && hit s p.2 := by
    intro s
    ext ⟨a, b⟩
    simp only [Finset.mem_offDiag, Finset.mem_filter, Bool.and_eq_true]
    tauto
  simp_rw [hfilt, Finset.card_filter]
  rw [Finset.sum_comm]

/-- **Abstract Pairwise-Independent Isolation Bound (`isolation_card_bound`):**
Let `hit : β → α → Bool` be pairwise independent with range `M ≥ 1` on a finite seed space `S`.
For any target set `T` with `M ≤ 4 * T.card` and `2 * T.card ≤ M + 1` (e.g., `M = 2 ^ (log₂ |T| + 2)`),
at least `1 / 8` of all seeds in `S` hit a unique element of `T`. -/
theorem isolation_card_bound {α β : Type} [DecidableEq α] [DecidableEq β]
    (S : Finset β) (T : Finset α) (hit : β → α → Bool) (M : ℕ) (hM : 0 < M)
    (h1 : ∀ i ∈ T, (S.filter fun s => hit s i).card * M = S.card)
    (h2 : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      (S.filter fun s => hit s i && hit s j).card * M ^ 2 = S.card)
    (hlo : M ≤ 4 * T.card) (hhi : 2 * T.card ≤ M + 1) :
    S.card ≤ 8 * (S.filter fun s => hitCount hit s T = 1).card := by
  have hsum_ind :
      ∑ s ∈ S, ((hitCount hit s T : ℤ) - (hitCount hit s T : ℤ) * ((hitCount hit s T : ℤ) - 1)) ≤
        ((S.filter fun s => hitCount hit s T = 1).card : ℤ) := by
    have hcard_eq : ((S.filter fun s => hitCount hit s T = 1).card : ℤ) =
        ∑ s ∈ S, if hitCount hit s T = 1 then (1 : ℤ) else 0 := by
      rw [Finset.card_filter]; push_cast; rfl
    rw [hcard_eq]
    exact Finset.sum_le_sum fun s _ => indicator_eq_one_ge_int (hitCount hit s T)
  have hpred_cast : ∀ k : ℕ, ((k * (k - 1) : ℕ) : ℤ) = (k : ℤ) * ((k : ℤ) - 1) := by
    intro k
    cases k with
    | zero => simp
    | succ m => push_cast; ring
  have hsum1 : (∑ s ∈ S, hitCount hit s T) * M = T.card * S.card := by
    rw [sum_hitCount_eq, Finset.sum_mul]
    calc ∑ i ∈ T, (S.filter fun s => hit s i).card * M
        = ∑ _i ∈ T, S.card := Finset.sum_congr rfl fun i hi => h1 i hi
      _ = T.card * S.card := by simp
  have hsum2 : (∑ s ∈ S, hitCount hit s T * (hitCount hit s T - 1)) * M ^ 2 =
      T.card * (T.card - 1) * S.card := by
    rw [sum_hitCount_mul_pred_eq, Finset.sum_mul]
    have hpair : ∑ p ∈ T.offDiag, (S.filter fun s => hit s p.1 && hit s p.2).card * M ^ 2 =
        T.offDiag.card * S.card := by
      calc ∑ p ∈ T.offDiag, (S.filter fun s => hit s p.1 && hit s p.2).card * M ^ 2
          = ∑ _p ∈ T.offDiag, S.card := Finset.sum_congr rfl fun p hp => by
              rw [Finset.mem_offDiag] at hp
              exact h2 p.1 hp.1 p.2 hp.2.1 hp.2.2
        _ = T.offDiag.card * S.card := by simp
    rw [hpair, Finset.offDiag_card]
    congr 1
    cases T.card with
    | zero => simp
    | succ k => rw [Nat.mul_succ]; simp
  set U := (S.filter fun s => hitCount hit s T = 1).card
  set A := ∑ s ∈ S, hitCount hit s T
  set B := ∑ s ∈ S, hitCount hit s T * (hitCount hit s T - 1)
  have hAB : (A : ℤ) - (B : ℤ) ≤ (U : ℤ) := by
    have hA : (A : ℤ) = ∑ s ∈ S, (hitCount hit s T : ℤ) := by push_cast [A]; rfl
    have hB : (B : ℤ) = ∑ s ∈ S, (hitCount hit s T : ℤ) * ((hitCount hit s T : ℤ) - 1) := by
      simp only [B, Nat.cast_sum, hpred_cast]
    rw [hA, hB, ← Finset.sum_sub_distrib]
    exact hsum_ind
  have hM2_pos : (0 : ℤ) < (M : ℤ) ^ 2 := by positivity
  have hmul : ((A : ℤ) - (B : ℤ)) * (M : ℤ) ^ 2 ≤ (U : ℤ) * (M : ℤ) ^ 2 :=
    mul_le_mul_of_nonneg_right hAB (le_of_lt hM2_pos)
  have hsum1Z : (A : ℤ) * (M : ℤ) = (T.card : ℤ) * (S.card : ℤ) := by exact_mod_cast hsum1
  have hsum2Z : (B : ℤ) * (M : ℤ) ^ 2 = (T.card : ℤ) * ((T.card - 1 : ℕ) : ℤ) * (S.card : ℤ) := by
    exact_mod_cast hsum2
  have hTpos : 1 ≤ T.card := by omega
  have hTpred : ((T.card - 1 : ℕ) : ℤ) = (T.card : ℤ) - 1 := Nat.cast_sub hTpos
  have hmain : (T.card : ℤ) * ((M : ℤ) - (T.card : ℤ) + 1) * (S.card : ℤ) ≤
      (U : ℤ) * (M : ℤ) ^ 2 := by
    have hcalc : ((A : ℤ) - (B : ℤ)) * (M : ℤ) ^ 2 =
        (T.card : ℤ) * ((M : ℤ) - (T.card : ℤ) + 1) * (S.card : ℤ) := by
      rw [sub_mul, show (A : ℤ) * (M : ℤ) ^ 2 = ((A : ℤ) * (M : ℤ)) * (M : ℤ) by ring,
        hsum1Z, hsum2Z, hTpred]
      ring
    linarith
  have h8 : (M : ℤ) ^ 2 ≤ 8 * ((T.card : ℤ) * ((M : ℤ) - (T.card : ℤ) + 1)) := by
    have hloZ : (M : ℤ) ≤ 4 * (T.card : ℤ) := by exact_mod_cast hlo
    have hhiZ : 2 * (T.card : ℤ) ≤ (M : ℤ) + 1 := by exact_mod_cast hhi
    have hrem : (M : ℤ) ≤ 2 * ((M : ℤ) - (T.card : ℤ) + 1) := by linarith
    have hMnn : (0 : ℤ) ≤ M := Nat.cast_nonneg M
    nlinarith
  have hSnn : (0 : ℤ) ≤ S.card := Nat.cast_nonneg S.card
  have hfinal : (M : ℤ) ^ 2 * (S.card : ℤ) ≤ (M : ℤ) ^ 2 * (8 * (U : ℤ)) := by
    nlinarith
  have hcancel : (S.card : ℤ) ≤ 8 * (U : ℤ) :=
    le_of_mul_le_mul_left hfinal hM2_pos
  exact_mod_cast hcancel

/-! ## Section 4: Concrete `GF(2)`-Affine Hash Rows & Valiant–Vazirani Scale Isolation -/

/-- One-step recursion for `wcount (n + 1)` by splitting on the leading coin bit. -/
theorem wcount_succ (n : ℕ) (P : List Bool → Bool) :
    wcount (n + 1) P = wcount n (fun u => P (false :: u)) + wcount n (fun u => P (true :: u)) := by
  rw [wcount_eq_sum, sum_allWords_succ, List.sum_map_add]
  simp only [wcount_eq_sum]

/-- Splitting a conjunction count along an auxiliary Boolean predicate `P`. -/
theorem wcount_split_bool (n : ℕ) (P Q : List Bool → Bool) :
    wcount n (fun u => P u && Q u) + wcount n (fun u => !P u && Q u) = wcount n Q := by
  rw [wcount_eq_sum, wcount_eq_sum, wcount_eq_sum, ← List.sum_map_add]
  refine congrArg List.sum (List.map_congr_left fun u _ => ?_)
  cases P u <;> cases Q u <;> rfl

/-- The `L` least-significant bits of a natural number `i`. -/
def natToBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | L + 1, i => (i % 2 == 1) :: natToBits L (i / 2)

/-- Decode a least-significant-first bit string back to a natural number. -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- `natToBits L i` always has exact length `L`. -/
@[simp] theorem natToBits_length (L i : ℕ) : (natToBits L i).length = L := by
  induction L generalizing i with
  | zero => rfl
  | succ L ih => simp [natToBits, ih]

/-- `bitsToNat (natToBits L i)` recovers `i % 2 ^ L`. -/
theorem bitsToNat_natToBits (L i : ℕ) : bitsToNat (natToBits L i) = i % 2 ^ L := by
  induction L generalizing i with
  | zero => simp [natToBits, bitsToNat, Nat.mod_one]
  | succ L ih =>
    simp only [natToBits, bitsToNat, ih]
    rw [pow_succ', Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h]

/-- `natToBits L` is injective on `{0, ..., 2 ^ L - 1}`. -/
theorem natToBits_inj_of_lt {L i j : ℕ} (hi : i < 2 ^ L) (hj : j < 2 ^ L)
    (heq : natToBits L i = natToBits L j) : i = j := by
  have h1 := congrArg bitsToNat heq
  rw [bitsToNat_natToBits, bitsToNat_natToBits, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at h1
  exact h1

/-- One `GF(2)`-affine hash row `⟨a, x⟩ ⊕ b`, reading `|x|` slope bits `a` and one bias bit `b`
from the front of the coin word `w`. -/
def rowBit : List Bool → List Bool → Bool
  | [], b :: _ => b
  | [], [] => false
  | xi :: xs, ai :: ws => xor (xi && ai) (rowBit xs ws)
  | _ :: _, [] => false

/-- `rowBit x w` depends only on the first `x.length + 1` coin bits of `w`. -/
theorem rowBit_append (x u v : List Bool) (hu : u.length = x.length + 1) :
    rowBit x (u ++ v) = rowBit x u := by
  induction x generalizing u with
  | nil =>
    cases u with
    | nil => simp at hu
    | cons b bs => rfl
  | cons xi xs ih =>
    cases u with
    | nil => simp at hu
    | cons a ws =>
      simp only [List.cons_append, rowBit]
      congr 1
      exact ih ws (by simpa using hu)

/-- Exact 1-point uniformity of a single `GF(2)`-affine row: for every `x` and target bit `c`,
exactly half of the `2 ^ (|x| + 1)` coin words satisfy `rowBit x w = c`. -/
theorem rowBit_count (x : List Bool) (c : Bool) :
    wcount (x.length + 1) (fun w => rowBit x w == c) = 2 ^ x.length := by
  induction x generalizing c with
  | nil =>
    cases c <;> rfl
  | cons xi xs ih =>
    simp only [List.length_cons]
    rw [wcount_succ]
    cases xi
    · have h0 : wcount (xs.length + 1) (fun u => rowBit (false :: xs) (false :: u) == c) =
          2 ^ xs.length := by
        simpa [rowBit] using ih c
      have h1 : wcount (xs.length + 1) (fun u => rowBit (false :: xs) (true :: u) == c) =
          2 ^ xs.length := by
        simpa [rowBit] using ih c
      rw [h0, h1, pow_succ]; omega
    · have h0 : wcount (xs.length + 1) (fun u => rowBit (true :: xs) (false :: u) == c) =
          2 ^ xs.length := by
        simpa [rowBit] using ih c
      have h1 : wcount (xs.length + 1) (fun u => rowBit (true :: xs) (true :: u) == c) =
          2 ^ xs.length := by
        have heq : (fun u => rowBit (true :: xs) (true :: u) == c) =
            (fun u => rowBit xs u == !c) := by
          funext u
          simp only [rowBit, Bool.true_and]
          cases rowBit xs u <;> cases c <;> rfl
        rw [heq]; exact ih (!c)
      rw [h0, h1, pow_succ]; omega

/-- Exact 2-point independence of a single `GF(2)`-affine row: for any distinct equal-length bit
words `x ≠ y` and any target bits `c₁, c₂`, exactly a `1 / 4` fraction of the `2 ^ (|x| + 1)` coin
words satisfy `rowBit x w = c₁ ∧ rowBit y w = c₂`. -/
theorem rowBit_pair_count {x y : List Bool} (hlen : x.length = y.length) (hne : x ≠ y)
    (c₁ c₂ : Bool) :
    wcount (x.length + 1) (fun w => (rowBit x w == c₁) && (rowBit y w == c₂)) =
      2 ^ (x.length - 1) := by
  induction x generalizing y c₁ c₂ with
  | nil =>
    cases y with
    | nil => exact False.elim (hne rfl)
    | cons _ _ => simp at hlen
  | cons xi xs ih =>
    cases y with
    | nil => simp at hlen
    | cons yi ys =>
      have hxs : xs.length = ys.length := by simpa using hlen
      simp only [List.length_cons, Nat.add_sub_cancel]
      rw [wcount_succ]
      cases xi <;> cases yi
      · have hne' : xs ≠ ys := fun h => hne (by rw [h])
        have hpos : 1 ≤ xs.length := by
          cases xs with
          | nil =>
            cases ys with
            | nil => exact False.elim (hne' rfl)
            | cons _ _ => simp at hxs
          | cons _ _ => simp
        have h0 : wcount (xs.length + 1)
            (fun u => (rowBit (false :: xs) (false :: u) == c₁) &&
              (rowBit (false :: ys) (false :: u) == c₂)) = 2 ^ (xs.length - 1) := by
          simpa [rowBit] using ih hxs hne' c₁ c₂
        have h1 : wcount (xs.length + 1)
            (fun u => (rowBit (false :: xs) (true :: u) == c₁) &&
              (rowBit (false :: ys) (true :: u) == c₂)) = 2 ^ (xs.length - 1) := by
          simpa [rowBit] using ih hxs hne' c₁ c₂
        rw [h0, h1]
        have hpow : 2 ^ xs.length = 2 * 2 ^ (xs.length - 1) := by
          conv_lhs => rw [show xs.length = (xs.length - 1) + 1 by omega, pow_succ]
          omega
        omega
      · have h0 : (fun u => (rowBit (false :: xs) (false :: u) == c₁) &&
            (rowBit (true :: ys) (false :: u) == c₂)) =
            (fun u => (rowBit ys u == c₂) && (rowBit xs u == c₁)) := by
          funext u; simp [rowBit, Bool.and_comm]
        have h1 : (fun u => (rowBit (false :: xs) (true :: u) == c₁) &&
            (rowBit (true :: ys) (true :: u) == c₂)) =
            (fun u => !(rowBit ys u == c₂) && (rowBit xs u == c₁)) := by
          funext u
          simp only [rowBit, Bool.false_and, Bool.true_and, Bool.false_xor]
          cases rowBit xs u <;> cases rowBit ys u <;> cases c₁ <;> cases c₂ <;> rfl
        rw [h0, h1, wcount_split_bool, rowBit_count]
      · have h0 : (fun u => (rowBit (true :: xs) (false :: u) == c₁) &&
            (rowBit (false :: ys) (false :: u) == c₂)) =
            (fun u => (rowBit xs u == c₁) && (rowBit ys u == c₂)) := by
          funext u; simp only [rowBit, Bool.and_false, Bool.false_xor]
        have h1 : (fun u => (rowBit (true :: xs) (true :: u) == c₁) &&
            (rowBit (false :: ys) (true :: u) == c₂)) =
            (fun u => !(rowBit xs u == c₁) && (rowBit ys u == c₂)) := by
          funext u
          simp only [rowBit, Bool.false_and, Bool.true_and, Bool.false_xor]
          cases rowBit xs u <;> cases rowBit ys u <;> cases c₁ <;> cases c₂ <;> rfl
        rw [h0, h1, wcount_split_bool, hxs, rowBit_count]
      · have hne' : xs ≠ ys := fun h => hne (by rw [h])
        have hpos : 1 ≤ xs.length := by
          cases xs with
          | nil =>
            cases ys with
            | nil => exact False.elim (hne' rfl)
            | cons _ _ => simp at hxs
          | cons _ _ => simp
        have h0 : wcount (xs.length + 1)
            (fun u => (rowBit (true :: xs) (false :: u) == c₁) &&
              (rowBit (true :: ys) (false :: u) == c₂)) = 2 ^ (xs.length - 1) := by
          simpa [rowBit] using ih hxs hne' c₁ c₂
        have h1 : wcount (xs.length + 1)
            (fun u => (rowBit (true :: xs) (true :: u) == c₁) &&
              (rowBit (true :: ys) (true :: u) == c₂)) = 2 ^ (xs.length - 1) := by
          have heq : (fun u => (rowBit (true :: xs) (true :: u) == c₁) &&
              (rowBit (true :: ys) (true :: u) == c₂)) =
              (fun u => (rowBit xs u == !c₁) && (rowBit ys u == !c₂)) := by
            funext u
            simp only [rowBit, Bool.true_and]
            cases rowBit xs u <;> cases rowBit ys u <;> cases c₁ <;> cases c₂ <;> rfl
          rw [heq]; exact ih hxs hne' (!c₁) (!c₂)
        rw [h0, h1]
        have hpow : 2 ^ xs.length = 2 * 2 ^ (xs.length - 1) := by
          conv_lhs => rw [show xs.length = (xs.length - 1) + 1 by omega, pow_succ]
          omega
        omega

/-- Stacked `r`-row `GF(2)`-affine hash hit predicate: returns `true` iff all `r` independent rows
in `w` (each of length `L + 1`) map `x` to `false` (i.e., `h(x) = 0 ∈ {0, 1}^r`). -/
def hitRows : ℕ → ℕ → List Bool → List Bool → Bool
  | 0, _, _, _ => true
  | r + 1, L, w, x => (!rowBit x w) && hitRows r L (w.drop (L + 1)) x

/-- `hitRows r L w x` depends only on the first `r * (L + 1)` bits of `w`. -/
theorem hitRows_append (r L : ℕ) (x u v : List Bool) (hx : x.length = L)
    (hu : u.length = r * (L + 1)) : hitRows r L (u ++ v) x = hitRows r L u x := by
  induction r generalizing u with
  | zero => rfl
  | succ r ih =>
    have hsplit : u.length = (L + 1) + r * (L + 1) := by
      rw [hu, Nat.succ_mul]; omega
    have htake : (u.take (L + 1)).length = L + 1 := by
      rw [List.length_take]; omega
    have hdrop : (u.drop (L + 1)).length = r * (L + 1) := by
      rw [List.length_drop]; omega
    have hrow : rowBit x (u ++ v) = rowBit x u := by
      have h1 : u ++ v = u.take (L + 1) ++ (u.drop (L + 1) ++ v) := by
        rw [← List.append_assoc, List.take_append_drop]
      have h2 : u = u.take (L + 1) ++ u.drop (L + 1) := (List.take_append_drop (L + 1) u).symm
      rw [h1, rowBit_append x _ _ (by rw [htake, hx])]
      conv_rhs => rw [h2, rowBit_append x _ _ (by rw [htake, hx])]
    have hdrop_eq : (u ++ v).drop (L + 1) = u.drop (L + 1) ++ v := by
      rw [List.drop_append_of_le_length (by omega)]
    simp only [hitRows, hrow, hdrop_eq]
    rw [ih (u.drop (L + 1)) hdrop]

/-- Exact 1-point hit count for `hitRows r L`: `(2 ^ L) ^ r` out of `2 ^ (r * (L + 1))` seeds. -/
theorem hitRows_count (r L : ℕ) (x : List Bool) (hx : x.length = L) :
    wcount (r * (L + 1)) (fun w => hitRows r L w x) = (2 ^ L) ^ r := by
  induction r with
  | zero => simp [hitRows, wcount_true]
  | succ r ih =>
    have hlen : (r + 1) * (L + 1) = (L + 1) + r * (L + 1) := by ring
    rw [hlen, wcount_mul_of_split (Q := fun u => !rowBit x u) (R := fun v => hitRows r L v x)]
    · have h1 : wcount (L + 1) (fun u => !rowBit x u) = 2 ^ L := by
        have heq : (fun u => !rowBit x u) = (fun u => rowBit x u == false) := by
          funext u; cases rowBit x u <;> rfl
        rw [heq, ← hx]; exact rowBit_count x false
      rw [h1, ih, pow_succ']
    · intro u v hu _
      simp only [hitRows]
      rw [rowBit_append x u v (by omega), List.drop_left' hu]

/-- Exact 2-point hit count for `hitRows r L`: `(2 ^ (L - 1)) ^ r` out of `2 ^ (r * (L + 1))` seeds
for any distinct `x ≠ y` of length `L`. -/
theorem hitRows_pair_count (r L : ℕ) (x y : List Bool) (hx : x.length = L) (hy : y.length = L)
    (hne : x ≠ y) :
    wcount (r * (L + 1)) (fun w => hitRows r L w x && hitRows r L w y) = (2 ^ (L - 1)) ^ r := by
  induction r with
  | zero => simp [hitRows, wcount_true]
  | succ r ih =>
    have hlen : (r + 1) * (L + 1) = (L + 1) + r * (L + 1) := by ring
    rw [hlen, wcount_mul_of_split
      (Q := fun u => !rowBit x u && !rowBit y u)
      (R := fun v => hitRows r L v x && hitRows r L v y)]
    · have h1 : wcount (L + 1) (fun u => !rowBit x u && !rowBit y u) = 2 ^ (L - 1) := by
        have heq : (fun u => !rowBit x u && !rowBit y u) =
            (fun u => (rowBit x u == false) && (rowBit y u == false)) := by
          funext u; cases rowBit x u <;> cases rowBit y u <;> rfl
        rw [heq, ← hx]
        exact rowBit_pair_count (hx.trans hy.symm) hne false false
      rw [h1, ih, pow_succ']
    · intro u v hu _
      simp only [hitRows]
      rw [rowBit_append x u v (by omega), rowBit_append y u v (by omega), List.drop_left' hu]
      cases rowBit x u <;> cases rowBit y u <;> cases hitRows r L v x <;>
        cases hitRows r L v y <;> rfl

/-- Bit width used to encode indices `Fin m` injectively (`≥ 1` and `m < 2 ^ hashBits m`). -/
def hashBits (m : ℕ) : ℕ := max 1 (Nat.log 2 m + 1)

/-- `hashBits m` is always at least `1`. -/
theorem one_le_hashBits (m : ℕ) : 1 ≤ hashBits m := le_max_left _ _

/-- Every index `i < m` fits strictly below `2 ^ hashBits m`. -/
theorem lt_two_pow_hashBits {m : ℕ} (i : Fin m) : i.val < 2 ^ hashBits m := by
  have hm : m < 2 ^ (Nat.log 2 m + 1) := Nat.lt_pow_succ_log_self (by decide) m
  have hle : Nat.log 2 m + 1 ≤ hashBits m := le_max_right _ _
  exact lt_of_lt_of_le (lt_trans i.isLt hm) (Nat.pow_le_pow_right (by decide) hle)

/-- Hash hit predicate for indices `Fin m` at `r` rows. -/
def indexHit (m r : ℕ) (w : List Bool) (i : Fin m) : Bool :=
  hitRows r (hashBits m) w (natToBits (hashBits m) i.val)

/-- Linking `wcount` with `Finset.card` on `(allWords n).toFinset`. -/
theorem card_filter_allWords_toFinset (n : ℕ) (P : List Bool → Bool) :
    ((allWords n).toFinset.filter fun w => P w = true).card = wcount n P := by
  have hnd := nodup_allWords n
  unfold wcount
  rw [List.countP_eq_length_filter]
  have hfilt_nd : ((allWords n).filter P).Nodup := hnd.filter P
  have hset : (allWords n).toFinset.filter (fun w => P w = true) =
      ((allWords n).filter P).toFinset := by
    ext w
    simp [List.mem_toFinset]
  rw [hset, List.toFinset_card_of_nodup hfilt_nd]

/-- **Exact Valiant–Vazirani Dyadic Scale-Isolation Lemma (`tarui93_vv_isolation_prob`):**
For any nonempty subset `T ⊆ Fin m` (`1 ≤ T.card`), at dyadic scale `r := Nat.log 2 T.card + 2`,
at least `1 / 8` of all `2 ^ (r * (hashBits m + 1))` affine hash seeds isolate a unique element of
`T` (`hitCount (indexHit m r) w T = 1`). -/
theorem tarui93_vv_isolation_prob {m : ℕ} (T : Finset (Fin m)) (hT : 1 ≤ T.card) :
    let r := Nat.log 2 T.card + 2
    2 ^ (r * (hashBits m + 1)) ≤
      8 * wcount (r * (hashBits m + 1))
        (fun w => decide (hitCount (indexHit m r) w T = 1)) := by
  intro r
  set L := hashBits m
  set N := r * (L + 1)
  set S := (allWords N).toFinset
  have hScard : S.card = 2 ^ N := by
    rw [List.toFinset_card_of_nodup (nodup_allWords N), length_allWords]
  have hLpos : 1 ≤ L := one_le_hashBits m
  have h1 : ∀ i ∈ T, (S.filter fun s => indexHit m r s i).card * 2 ^ r = S.card := by
    intro i _
    rw [card_filter_allWords_toFinset, hScard]
    change wcount (r * (L + 1)) (fun w => hitRows r L w (natToBits L i.val)) * 2 ^ r = _
    rw [hitRows_count r L _ (natToBits_length L i.val), ← mul_pow, ← pow_succ, ← pow_mul,
      mul_comm]
  have h2 : ∀ i ∈ T, ∀ j ∈ T, i ≠ j →
      (S.filter fun s => indexHit m r s i && indexHit m r s j).card * (2 ^ r) ^ 2 = S.card := by
    intro i _ j _ hij
    rw [card_filter_allWords_toFinset, hScard]
    have hne : natToBits L i.val ≠ natToBits L j.val := fun heq =>
      hij (Fin.ext (natToBits_inj_of_lt (lt_two_pow_hashBits i) (lt_two_pow_hashBits j) heq))
    change wcount (r * (L + 1))
        (fun w => hitRows r L w (natToBits L i.val) && hitRows r L w (natToBits L j.val)) *
      (2 ^ r) ^ 2 = _
    rw [hitRows_pair_count r L _ _ (natToBits_length L i.val) (natToBits_length L j.val) hne]
    have hpow4 : (2 ^ r) ^ 2 = 4 ^ r := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hpow4, ← mul_pow]
    have hbase : 2 ^ (L - 1) * 4 = 2 ^ (L + 1) := by
      have hsplit : L + 1 = (L - 1) + 2 := by omega
      rw [hsplit, pow_add]; norm_num
    rw [hbase, ← pow_mul, mul_comm]
  have hlo : 2 ^ r ≤ 4 * T.card := by
    have hlog : 2 ^ Nat.log 2 T.card ≤ T.card := Nat.pow_log_le_self 2 (by omega)
    have hr : 2 ^ r = 4 * 2 ^ Nat.log 2 T.card := by
      change 2 ^ (Nat.log 2 T.card + 2) = _; rw [pow_add]; ring
    omega
  have hhi : 2 * T.card ≤ 2 ^ r + 1 := by
    have hlt : T.card < 2 ^ (Nat.log 2 T.card + 1) := Nat.lt_pow_succ_log_self (by decide) T.card
    have hr : 2 ^ r = 2 * 2 ^ (Nat.log 2 T.card + 1) := by
      change 2 ^ (Nat.log 2 T.card + 2) = _
      rw [show Nat.log 2 T.card + 2 = (Nat.log 2 T.card + 1) + 1 by omega, pow_succ]
      ring
    omega
  have hbound := isolation_card_bound S T (indexHit m r) (2 ^ r) (by positivity) h1 h2 hlo hhi
  rw [hScard] at hbound
  have hfilt : (S.filter fun s => hitCount (indexHit m r) s T = 1).card =
      wcount N (fun w => decide (hitCount (indexHit m r) w T = 1)) := by
    rw [← card_filter_allWords_toFinset]
    congr 1; ext s; simp [S]
  simpa [hfilt] using hbound

/-- Maximum scale index `Nat.log 2 m + 2` needed to cover every nonempty subset of `Fin m`. -/
def maxScale (m : ℕ) : ℕ := Nat.log 2 m + 2

/-- Number of random coin bits consumed by one full scale-sweep trial on `m` inputs. -/
def trialCoins (m : ℕ) : ℕ := maxScale m * (hashBits m + 1)

/-- One scale-sweep trial isolates `T` iff some scale `r ∈ {2, ..., Nat.log 2 m + 2}` hits a unique
element of `T` using the prefix of `w`. -/
def trialIsolates (m : ℕ) (T : Finset (Fin m)) (w : List Bool) : Bool :=
  (List.range' 2 (Nat.log 2 m + 1)).any fun r =>
    decide (hitCount (indexHit m r) w T = 1)

/-- Single-trial failure probability bound: for any nonempty `T ⊆ Fin m`, at most `7 / 8` of all
`trialCoins m`-bit seeds fail to isolate `T` at every scale in `{2, ..., Nat.log 2 m + 2}`. -/
theorem trialIsolates_fail_bound {m : ℕ} (T : Finset (Fin m)) (hT : 1 ≤ T.card) :
    8 * wcount (trialCoins m) (fun w => !trialIsolates m T w) ≤ 7 * 2 ^ trialCoins m := by
  set r := Nat.log 2 T.card + 2
  have hTle : T.card ≤ m := by
    simpa [Fintype.card_fin] using Finset.card_le_univ T
  have hlog_le : Nat.log 2 T.card ≤ Nat.log 2 m := Nat.log_mono_right hTle
  have hr_le : r ≤ maxScale m := by unfold maxScale; dsimp only [r]; omega
  have hr_mem : r ∈ List.range' 2 (Nat.log 2 m + 1) := by
    rw [List.mem_range']
    exact ⟨Nat.log 2 T.card, by omega, by dsimp only [r]; omega⟩
  have hsplit : trialCoins m = r * (hashBits m + 1) + (maxScale m - r) * (hashBits m + 1) := by
    unfold trialCoins
    rw [← Nat.add_mul, Nat.add_sub_of_le hr_le]
  have hmono : wcount (trialCoins m) (fun w => decide (hitCount (indexHit m r) w T = 1)) ≤
      wcount (trialCoins m) (trialIsolates m T) := by
    refine wcount_mono fun w _ hw => ?_
    unfold trialIsolates
    rw [List.any_eq_true]
    exact ⟨r, hr_mem, hw⟩
  have hpref : wcount (trialCoins m) (fun w => decide (hitCount (indexHit m r) w T = 1)) =
      wcount (r * (hashBits m + 1)) (fun u => decide (hitCount (indexHit m r) u T = 1)) *
        2 ^ ((maxScale m - r) * (hashBits m + 1)) := by
    rw [hsplit]
    refine wcount_prefix fun u v hu _ => ?_
    congr 1; congr 1
    unfold hitCount
    congr 1
    refine Finset.filter_congr fun i _ => ?_
    simp only [indexHit]
    rw [hitRows_append r (hashBits m) _ u v (natToBits_length _ _) hu]
  have hiso := tarui93_vv_isolation_prob T hT
  have hsucc : 2 ^ trialCoins m ≤ 8 * wcount (trialCoins m) (trialIsolates m T) := by
    have hpow : 2 ^ trialCoins m =
        2 ^ (r * (hashBits m + 1)) * 2 ^ ((maxScale m - r) * (hashBits m + 1)) := by
      rw [← pow_add, ← hsplit]
    calc 2 ^ trialCoins m
        = 2 ^ (r * (hashBits m + 1)) * 2 ^ ((maxScale m - r) * (hashBits m + 1)) := hpow
      _ ≤ (8 * wcount (r * (hashBits m + 1))
            (fun u => decide (hitCount (indexHit m r) u T = 1))) *
            2 ^ ((maxScale m - r) * (hashBits m + 1)) :=
          Nat.mul_le_mul_right _ hiso
      _ = 8 * wcount (trialCoins m) (fun w => decide (hitCount (indexHit m r) w T = 1)) := by
          rw [hpref]; ring
      _ ≤ 8 * wcount (trialCoins m) (trialIsolates m T) := Nat.mul_le_mul_left 8 hmono
  have hcomp := wcount_add_not (trialCoins m) (trialIsolates m T)
  omega

/-- Multi-trial isolation predicate: returns `true` iff at least one of `t` independent
`trialCoins m`-bit trials isolates `T`. -/
def anyTrialIsolates (m : ℕ) : ℕ → Finset (Fin m) → List Bool → Bool
  | 0, _, _ => false
  | t + 1, T, w =>
      trialIsolates m T (w.take (trialCoins m)) ||
        anyTrialIsolates m t T (w.drop (trialCoins m))

/-- **Multi-Trial Valiant–Vazirani Amplification (`tarui93_vv_amplified`):**
Repeating independent scale-sweep trials `t` times reduces the isolation failure probability on
every nonempty `T ⊆ Fin m` to at most `(7 / 8) ^ t`. -/
theorem tarui93_vv_amplified {m : ℕ} (t : ℕ) (T : Finset (Fin m)) (hT : 1 ≤ T.card) :
    8 ^ t * wcount (t * trialCoins m) (fun w => !anyTrialIsolates m t T w) ≤
      7 ^ t * 2 ^ (t * trialCoins m) := by
  induction t with
  | zero => simp [anyTrialIsolates, wcount_true]
  | succ t ih =>
    have hlen : (t + 1) * trialCoins m = trialCoins m + t * trialCoins m := by ring
    rw [hlen, wcount_mul_of_split
      (Q := fun u => !trialIsolates m T u)
      (R := fun v => !anyTrialIsolates m t T v)]
    · have h1 := trialIsolates_fail_bound T hT
      have hpow : 2 ^ (trialCoins m + t * trialCoins m) =
          2 ^ trialCoins m * 2 ^ (t * trialCoins m) := pow_add _ _ _
      rw [hpow, pow_succ', pow_succ']
      calc 8 * 8 ^ t * (wcount (trialCoins m) (fun u => !trialIsolates m T u) *
              wcount (t * trialCoins m) (fun v => !anyTrialIsolates m t T v))
          = (8 * wcount (trialCoins m) (fun u => !trialIsolates m T u)) *
            (8 ^ t * wcount (t * trialCoins m) (fun v => !anyTrialIsolates m t T v)) := by ring
        _ ≤ (7 * 2 ^ trialCoins m) * (7 ^ t * 2 ^ (t * trialCoins m)) :=
            Nat.mul_le_mul h1 ih
        _ = 7 * 7 ^ t * (2 ^ trialCoins m * 2 ^ (t * trialCoins m)) := by ring
    · intro u v hu _
      simp only [anyTrialIsolates]
      rw [List.take_left' hu, List.drop_left' hu, Bool.not_or]

/-! ## Section 5: Tarui's Exact `{0, 1}`-Valued Probabilistic `OR_m` and `AND_m` Polynomials -/

/-- Support finset of a Boolean vector `x : Fin m → Bool`. -/
def supportFinset {m : ℕ} (x : Fin m → Bool) : Finset (Fin m) :=
  Finset.univ.filter fun i => x i = true

/-- Linear form `L_{r, w}(x) = ∑_{i : indexHit m r w i} x_i` (degree at most `1`). -/
def hashedSumPoly (m r : ℕ) (w : List Bool) : IntPolyExpr m :=
  IntPolyExpr.sumList ((List.finRange m).filterMap fun i =>
    if indexHit m r w i then some (.var i) else none)

/-- `hashedSumPoly m r w` has syntactic total degree at most `1`. -/
theorem totalDeg_hashedSumPoly_le (m r : ℕ) (w : List Bool) :
    (hashedSumPoly m r w).totalDeg ≤ 1 := by
  refine IntPolyExpr.totalDeg_sumList_le fun p hp => ?_
  rw [List.mem_filterMap] at hp
  rcases hp with ⟨i, _, hi⟩
  split_ifs at hi
  cases hi
  simp [IntPolyExpr.totalDeg]

/-- Evaluating `hashedSumPoly m r w` on `boolPt x` equals the integer count of hit `1`-bits in
`supportFinset x`. -/
theorem eval_hashedSumPoly (m r : ℕ) (w : List Bool) (x : Fin m → Bool) :
    (hashedSumPoly m r w).eval (boolPt x) =
      (hitCount (indexHit m r) w (supportFinset x) : ℤ) := by
  unfold hashedSumPoly
  rw [IntPolyExpr.eval_sumList]
  have hlist : ∀ (l : List (Fin m)),
      ((l.filterMap fun i => if indexHit m r w i then some (IntPolyExpr.var i) else none).map
        fun p => p.eval (boolPt x)).sum =
      ((l.countP fun i => indexHit m r w i && x i) : ℤ) := by
    intro l
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.filterMap_cons, List.countP_cons]
      by_cases hh : indexHit m r w i = true
      · simp only [hh, ↓reduceIte, List.map_cons, List.sum_cons, ih, IntPolyExpr.eval, boolPt,
          Bool.true_and]
        cases x i
        · simp
        · simp; ring
      · have hhf : indexHit m r w i = false := Bool.eq_false_iff.mpr hh
        simp only [hhf, Bool.false_eq_true, ↓reduceIte, Bool.false_and, ih]
        simp
  rw [hlist]
  congr 1
  unfold hitCount supportFinset
  have hnd : (List.finRange m).Nodup := List.nodup_finRange m
  rw [List.countP_eq_length_filter]
  have hfilt_nd : ((List.finRange m).filter fun i => indexHit m r w i && x i).Nodup := hnd.filter _
  rw [← List.toFinset_card_of_nodup hfilt_nd]
  congr 1
  ext i
  simp [Bool.and_eq_true, and_comm]

/-- Single-trial product `∏_{r ∈ {2, ..., Nat.log 2 m + 2}} (1 - L_{r, w}(x))`. -/
def trialProdPoly (m : ℕ) (w : List Bool) : IntPolyExpr m :=
  IntPolyExpr.prodList ((List.range' 2 (Nat.log 2 m + 1)).map fun r =>
    (hashedSumPoly m r w).oneMinus)

/-- `trialProdPoly m w` has total degree at most `Nat.log 2 m + 1`. -/
theorem totalDeg_trialProdPoly_le (m : ℕ) (w : List Bool) :
    (trialProdPoly m w).totalDeg ≤ Nat.log 2 m + 1 := by
  have h := IntPolyExpr.totalDeg_prodList_le (D := 1)
    (ps := (List.range' 2 (Nat.log 2 m + 1)).map fun r => (hashedSumPoly m r w).oneMinus)
    (fun p hp => by
      rw [List.mem_map] at hp
      rcases hp with ⟨r, _, rfl⟩
      simpa [IntPolyExpr.totalDeg_oneMinus] using totalDeg_hashedSumPoly_le m r w)
  simpa [trialProdPoly, List.length_range'] using h

/-- On the all-zero Boolean vector, `trialProdPoly m w` evaluates to `1`. -/
theorem eval_trialProdPoly_zero (m : ℕ) (w : List Bool) (x : Fin m → Bool)
    (hx : ∀ i, x i = false) : (trialProdPoly m w).eval (boolPt x) = 1 := by
  unfold trialProdPoly
  rw [IntPolyExpr.eval_prodList, List.map_map]
  have hall : ∀ r ∈ List.range' 2 (Nat.log 2 m + 1),
      ((hashedSumPoly m r w).oneMinus).eval (boolPt x) = 1 := by
    intro r _
    rw [IntPolyExpr.eval_oneMinus, eval_hashedSumPoly]
    have hempty : supportFinset x = ∅ := by
      ext i; simp [supportFinset, hx i]
    simp [hitCount, hempty]
  have hmap : ((List.range' 2 (Nat.log 2 m + 1)).map
      ((fun p : IntPolyExpr m => p.eval (boolPt x)) ∘ fun r => (hashedSumPoly m r w).oneMinus)) =
      (List.range' 2 (Nat.log 2 m + 1)).map (fun _ => (1 : ℤ)) :=
    List.map_congr_left fun r hr => hall r hr
  rw [hmap]
  induction List.range' 2 (Nat.log 2 m + 1) with
  | nil => rfl
  | cons _ l _ => simp

/-- Whenever `trialIsolates m (supportFinset x) w = true`, one factor `(1 - L_{r, w}(x))` is `0`,
annihilating the entire `trialProdPoly m w` product over `ℤ`. -/
theorem eval_trialProdPoly_eq_zero_of_isolates (m : ℕ) (w : List Bool) (x : Fin m → Bool)
    (hiso : trialIsolates m (supportFinset x) w = true) :
    (trialProdPoly m w).eval (boolPt x) = 0 := by
  unfold trialIsolates at hiso
  rw [List.any_eq_true] at hiso
  rcases hiso with ⟨r, hr, hhit⟩
  rw [decide_eq_true_eq] at hhit
  unfold trialProdPoly
  rw [IntPolyExpr.eval_prodList]
  have hmem : (0 : ℤ) ∈ ((List.range' 2 (Nat.log 2 m + 1)).map fun r =>
      (hashedSumPoly m r w).oneMinus).map (fun p => p.eval (boolPt x)) := by
    rw [List.mem_map]
    refine ⟨(hashedSumPoly m r w).oneMinus, List.mem_map.mpr ⟨r, hr, rfl⟩, ?_⟩
    rw [IntPolyExpr.eval_oneMinus, eval_hashedSumPoly, hhit]
    norm_num
  exact List.prod_eq_zero hmem

/-- `t`-trial product `∏_{u < t} trialProdPoly m (trial_u w)`. -/
def multiTrialProdPoly (m : ℕ) : ℕ → List Bool → IntPolyExpr m
  | 0, _ => .const 1
  | t + 1, w =>
      .mul (trialProdPoly m (w.take (trialCoins m)))
        (multiTrialProdPoly m t (w.drop (trialCoins m)))

/-- Total degree of `multiTrialProdPoly m t w` is at most `t * (Nat.log 2 m + 1)`. -/
theorem totalDeg_multiTrialProdPoly_le (m t : ℕ) (w : List Bool) :
    (multiTrialProdPoly m t w).totalDeg ≤ t * (Nat.log 2 m + 1) := by
  induction t generalizing w with
  | zero => simp [multiTrialProdPoly, IntPolyExpr.totalDeg]
  | succ t ih =>
    simp only [multiTrialProdPoly, IntPolyExpr.totalDeg]
    have h1 := totalDeg_trialProdPoly_le m (w.take (trialCoins m))
    have h2 := ih (w.drop (trialCoins m))
    calc (trialProdPoly m (w.take (trialCoins m))).totalDeg +
          (multiTrialProdPoly m t (w.drop (trialCoins m))).totalDeg
        ≤ (Nat.log 2 m + 1) + t * (Nat.log 2 m + 1) := Nat.add_le_add h1 h2
      _ = (t + 1) * (Nat.log 2 m + 1) := by ring

/-- On the all-zero Boolean vector, `multiTrialProdPoly m t w` evaluates to `1` for every seed. -/
theorem eval_multiTrialProdPoly_zero (m t : ℕ) (w : List Bool) (x : Fin m → Bool)
    (hx : ∀ i, x i = false) : (multiTrialProdPoly m t w).eval (boolPt x) = 1 := by
  induction t generalizing w with
  | zero => rfl
  | succ t ih =>
    simp only [multiTrialProdPoly, IntPolyExpr.eval]
    rw [eval_trialProdPoly_zero m _ x hx, ih, one_mul]

/-- Whenever any trial isolates `supportFinset x`, `multiTrialProdPoly m t w` evaluates to `0`. -/
theorem eval_multiTrialProdPoly_eq_zero_of_any (m t : ℕ) (w : List Bool) (x : Fin m → Bool)
    (hiso : anyTrialIsolates m t (supportFinset x) w = true) :
    (multiTrialProdPoly m t w).eval (boolPt x) = 0 := by
  induction t generalizing w with
  | zero => simp [anyTrialIsolates] at hiso
  | succ t ih =>
    simp only [anyTrialIsolates, Bool.or_eq_true] at hiso
    simp only [multiTrialProdPoly, IntPolyExpr.eval]
    rcases hiso with hhead | htail
    · rw [eval_trialProdPoly_eq_zero_of_isolates m _ x hhead, zero_mul]
    · rw [ih _ htail, mul_zero]

/-- **Tarui's Probabilistic Integer `OR_m` Polynomial (`taruiOrPoly m t`):**
`P_OR(w, x) := 1 - ∏_{u < t} ∏_{r ∈ {2, ..., Nat.log 2 m + 2}} (1 - L_{u, r}(x))`. -/
def taruiOrPoly (m t : ℕ) : ProbIntPoly m where
  coinLen := t * trialCoins m
  poly w := (multiTrialProdPoly m t w).oneMinus
  degBound := t * (Nat.log 2 m + 1)
  deg_le w := by
    simpa [IntPolyExpr.totalDeg_oneMinus] using totalDeg_multiTrialProdPoly_le m t w

/-- **Tarui's Exact `{0, 1}` Probabilistic Integer `OR_m` Theorem (`tarui93_or_poly`):**
For every `m, t : ℕ`:
1. Every realization has syntactic total degree `≤ t * (Nat.log 2 m + 1) ≤ t * (Nat.log 2 m + 2)`.
2. **Zero false positives:** if `∀ i, x i = false`, then `P_OR(w, x) = 0` for EVERY seed `w`.
3. **High-probability exact `1`:** if `∃ i, x i = true`, then `P_OR(w, x) ≠ 1` on at most a
   `(7 / 8) ^ t` fraction of all `2 ^ (t * trialCoins m)` seeds.
4. **Unified error bound:** for every `x : Fin m → Bool`, `P_OR(w, x)` disagrees with
   `if ∃ i, x i = true then 1 else 0` on at most a `(7 / 8) ^ t` fraction of seeds. -/
theorem tarui93_or_poly (m t : ℕ) :
    (∀ w, ((taruiOrPoly m t).poly w).totalDeg ≤ t * (Nat.log 2 m + 2)) ∧
    (∀ (x : Fin m → Bool), (∀ i, x i = false) →
      ∀ w, ((taruiOrPoly m t).poly w).eval (boolPt x) = 0) ∧
    (∀ (x : Fin m → Bool), (∃ i, x i = true) →
      8 ^ t * wcount (taruiOrPoly m t).coinLen
        (fun w => decide (((taruiOrPoly m t).poly w).eval (boolPt x) ≠ 1)) ≤
        7 ^ t * 2 ^ (taruiOrPoly m t).coinLen) ∧
    (∀ (x : Fin m → Bool),
      8 ^ t * wcount (taruiOrPoly m t).coinLen
        (fun w => decide (((taruiOrPoly m t).poly w).eval (boolPt x) ≠
          if ∃ i, x i = true then (1 : ℤ) else 0)) ≤
        7 ^ t * 2 ^ (taruiOrPoly m t).coinLen) := by
  have hdeg : ∀ w, ((taruiOrPoly m t).poly w).totalDeg ≤ t * (Nat.log 2 m + 2) := fun w =>
    ((taruiOrPoly m t).deg_le w).trans (Nat.mul_le_mul_left t (by omega))
  have hzero : ∀ (x : Fin m → Bool), (∀ i, x i = false) →
      ∀ w, ((taruiOrPoly m t).poly w).eval (boolPt x) = 0 := by
    intro x hx w
    change (multiTrialProdPoly m t w).oneMinus.eval (boolPt x) = 0
    rw [IntPolyExpr.eval_oneMinus, eval_multiTrialProdPoly_zero m t w x hx]
    norm_num
  have hone : ∀ (x : Fin m → Bool), (∃ i, x i = true) →
      8 ^ t * wcount (taruiOrPoly m t).coinLen
        (fun w => decide (((taruiOrPoly m t).poly w).eval (boolPt x) ≠ 1)) ≤
        7 ^ t * 2 ^ (taruiOrPoly m t).coinLen := by
    intro x ⟨i₀, hi₀⟩
    have hT : 1 ≤ (supportFinset x).card :=
      Finset.card_pos.mpr ⟨i₀, by simp [supportFinset, hi₀]⟩
    have hmono : wcount (t * trialCoins m)
        (fun w => decide (((taruiOrPoly m t).poly w).eval (boolPt x) ≠ 1)) ≤
        wcount (t * trialCoins m) (fun w => !anyTrialIsolates m t (supportFinset x) w) := by
      refine wcount_mono fun w _ hw => ?_
      rw [decide_eq_true_eq] at hw
      cases hiso : anyTrialIsolates m t (supportFinset x) w
      · rfl
      · exfalso
        apply hw
        change (multiTrialProdPoly m t w).oneMinus.eval (boolPt x) = 1
        rw [IntPolyExpr.eval_oneMinus, eval_multiTrialProdPoly_eq_zero_of_any m t w x hiso]
        norm_num
    exact (Nat.mul_le_mul_left (8 ^ t) hmono).trans (tarui93_vv_amplified t (supportFinset x) hT)
  refine ⟨hdeg, hzero, hone, fun x => ?_⟩
  by_cases hex : ∃ i, x i = true
  · simpa [hex] using hone x hex
  · have hfalse : ∀ i, x i = false := fun i =>
      Bool.eq_false_iff.mpr fun hi => hex ⟨i, hi⟩
    have hwc : wcount (taruiOrPoly m t).coinLen
        (fun w => decide (((taruiOrPoly m t).poly w).eval (boolPt x) ≠
          if ∃ i, x i = true then (1 : ℤ) else 0)) = 0 := by
      have h0 : wcount (taruiOrPoly m t).coinLen
          (fun w => decide (((taruiOrPoly m t).poly w).eval (boolPt x) ≠
            if ∃ i, x i = true then (1 : ℤ) else 0)) =
          wcount (taruiOrPoly m t).coinLen (fun _ => false) :=
        wcount_congr fun w _ => by simp [hex, hzero x hfalse w]
      rw [h0]; simp [wcount]
    rw [hwc]; simp

/-- **Tarui's Probabilistic Integer `AND_m` Polynomial (`taruiAndPoly m t`):**
Constructed by De Morgan duality `P_AND(w, x) := 1 - P_OR(w, 1 - x)`. -/
def taruiAndPoly (m t : ℕ) : ProbIntPoly m where
  coinLen := t * trialCoins m
  poly w := (((taruiOrPoly m t).poly w).subst fun i => IntPolyExpr.oneMinus (.var i)).oneMinus
  degBound := t * (Nat.log 2 m + 1)
  deg_le w := by
    rw [IntPolyExpr.totalDeg_oneMinus]
    have hsub := IntPolyExpr.totalDeg_subst_le ((taruiOrPoly m t).poly w)
      (fun i => IntPolyExpr.oneMinus (.var i)) (D := 1)
      (fun i => by simp [IntPolyExpr.totalDeg_oneMinus, IntPolyExpr.totalDeg])
    rw [Nat.mul_one] at hsub
    exact hsub.trans ((taruiOrPoly m t).deg_le w)

/-- **Tarui's Exact `{0, 1}` Probabilistic Integer `AND_m` Theorem (`tarui93_and_poly`):**
By De Morgan duality over `ℤ`:
1. Every realization has total degree `≤ t * (Nat.log 2 m + 1) ≤ t * (Nat.log 2 m + 2)`.
2. **Zero false negatives:** if `∀ i, x i = true`, then `P_AND(w, x) = 1` for EVERY seed `w`.
3. **High-probability exact `0`:** if `∃ i, x i = false`, then `P_AND(w, x) ≠ 0` on at most a
   `(7 / 8) ^ t` fraction of seeds.
4. **Unified error bound:** for every `x : Fin m → Bool`, `P_AND(w, x)` disagrees with
   `if ∀ i, x i = true then 1 else 0` on at most a `(7 / 8) ^ t` fraction of seeds. -/
theorem tarui93_and_poly (m t : ℕ) :
    (∀ w, ((taruiAndPoly m t).poly w).totalDeg ≤ t * (Nat.log 2 m + 2)) ∧
    (∀ (x : Fin m → Bool), (∀ i, x i = true) →
      ∀ w, ((taruiAndPoly m t).poly w).eval (boolPt x) = 1) ∧
    (∀ (x : Fin m → Bool), (∃ i, x i = false) →
      8 ^ t * wcount (taruiAndPoly m t).coinLen
        (fun w => decide (((taruiAndPoly m t).poly w).eval (boolPt x) ≠ 0)) ≤
        7 ^ t * 2 ^ (taruiAndPoly m t).coinLen) ∧
    (∀ (x : Fin m → Bool),
      8 ^ t * wcount (taruiAndPoly m t).coinLen
        (fun w => decide (((taruiAndPoly m t).poly w).eval (boolPt x) ≠
          if ∀ i, x i = true then (1 : ℤ) else 0)) ≤
        7 ^ t * 2 ^ (taruiAndPoly m t).coinLen) := by
  have hor := tarui93_or_poly m t
  have heval : ∀ w (x : Fin m → Bool),
      ((taruiAndPoly m t).poly w).eval (boolPt x) =
        1 - ((taruiOrPoly m t).poly w).eval (boolPt fun i => !x i) := by
    intro w x
    change (((taruiOrPoly m t).poly w).subst
      fun i => IntPolyExpr.oneMinus (.var i)).oneMinus.eval (boolPt x) = _
    rw [IntPolyExpr.eval_oneMinus, IntPolyExpr.eval_subst]
    congr 1; congr 1
    funext i
    simp only [IntPolyExpr.eval_oneMinus, IntPolyExpr.eval, boolPt]
    by_cases hxi : x i = true <;> simp [hxi]
  have hdeg : ∀ w, ((taruiAndPoly m t).poly w).totalDeg ≤ t * (Nat.log 2 m + 2) := fun w =>
    ((taruiAndPoly m t).deg_le w).trans (Nat.mul_le_mul_left t (by omega))
  have hone : ∀ (x : Fin m → Bool), (∀ i, x i = true) →
      ∀ w, ((taruiAndPoly m t).poly w).eval (boolPt x) = 1 := by
    intro x hx w
    rw [heval, hor.2.1 (fun i => !x i) (fun i => by simp [hx i]) w]
    norm_num
  have hzero : ∀ (x : Fin m → Bool), (∃ i, x i = false) →
      8 ^ t * wcount (taruiAndPoly m t).coinLen
        (fun w => decide (((taruiAndPoly m t).poly w).eval (boolPt x) ≠ 0)) ≤
        7 ^ t * 2 ^ (taruiAndPoly m t).coinLen := by
    intro x ⟨i₀, hi₀⟩
    have hcongr : wcount (taruiAndPoly m t).coinLen
        (fun w => decide (((taruiAndPoly m t).poly w).eval (boolPt x) ≠ 0)) =
        wcount (taruiOrPoly m t).coinLen
          (fun w => decide (((taruiOrPoly m t).poly w).eval (boolPt fun i => !x i) ≠ 1)) := by
      refine wcount_congr fun w _ => ?_
      rw [heval]
      by_cases h : ((taruiOrPoly m t).poly w).eval (boolPt fun i => !x i) = 1
      · simp [h]
      · have hne : 1 - ((taruiOrPoly m t).poly w).eval (boolPt fun i => !x i) ≠ 0 := by omega
        simp [h, hne]
    rw [hcongr]
    exact hor.2.2.1 (fun i => !x i) ⟨i₀, by simp [hi₀]⟩
  refine ⟨hdeg, hone, hzero, fun x => ?_⟩
  by_cases hall : ∀ i, x i = true
  · have hwc : wcount (taruiAndPoly m t).coinLen
        (fun w => decide (((taruiAndPoly m t).poly w).eval (boolPt x) ≠
          if ∀ i, x i = true then (1 : ℤ) else 0)) = 0 := by
      have h0 : wcount (taruiAndPoly m t).coinLen
          (fun w => decide (((taruiAndPoly m t).poly w).eval (boolPt x) ≠
            if ∀ i, x i = true then (1 : ℤ) else 0)) =
          wcount (taruiAndPoly m t).coinLen (fun _ => false) :=
        wcount_congr fun w _ => by simp [hall, hone x hall w]
      rw [h0]; simp [wcount]
    rw [hwc]; simp
  · have hex : ∃ i, x i = false := by
      by_contra hno
      apply hall
      intro i
      cases hx : x i
      · exact False.elim (hno ⟨i, hx⟩)
      · rfl
    simpa [hall] using hzero x hex

end PNP.Tarui93ProbIntPolyCore
