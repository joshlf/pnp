/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Sublists
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Order-3 Davenport–Schinzel Sequences, Ackermann Hierarchy, and Path Compression

This module formalizes the foundational theory of Davenport–Schinzel sequences of orders `1`, `2`,
and `3`, including exact linear bounds for orders `1` and `2`, the two-parameter Ackermann table
and inverse Ackermann hierarchy `α(n)`, Klazar's block-decomposition upper-bound recurrence for
`λ_3(n) = O(n α(n))`, Nivasch and Hart–Sharir's matching `Ω(n α(n))` lower-bound family, and
Hart–Sharir's postorder path-compression correspondence on rooted ordered trees.

## Main Results

1. **Alternation-Free & `2`-Sparse Calculus (`Section 1`):**
   - Formalizes alternating pattern words `altWord a b k` (`a, b, a, b, ...` of length `k`),
     linear-time executable sublist detection `isSublistB` (`isSublistB_eq_true_iff`), `2`-sparse
     adjacent-repetition freedom `IsAdjFree`, alternation freedom `IsAltFree s w`, full order-`s`
     Davenport–Schinzel sequences `IsDSSeq s w`, adjacent-duplicate compression `compressAdj`, and
     `Nodup`-blocked sequences `IsNodupBlocked B` with exact seam-loss bounds.
2. **Exact Order-1 and Order-2 Extremal Lengths (`Davenport–Schinzel 1965`, `Section 2`):**
   - Proves `λ_1(n) = n` (`ds1_length_le_card`, `ds1Witness_isDSSeq`, `dsLambda_one_eq`) and
     `λ_1(n, m) ≤ n + m - 1`, together with `λ_2(n) = 2n - 1` for `n ≥ 1`
     (`ds2_length_le_two_mul_card_sub_one`, `ds2Witness_isDSSeq`, `dsLambda_two_eq`) via rightmost
     first-appearance singleton isolation (`exists_unique_split_of_ds2`), plus concrete `decide`
     witnesses separating `λ_1`, `λ_2`, and `λ_3` (`ds_small_order_decide_witnesses`), from
     Harold Davenport and Andrzej Schinzel, *A combinatorial problem connected with differential
     equations*, *American Journal of Mathematics* 87(3):684–694 (1965), `doi:10.2307/2373068`.
3. **Ackermann Hierarchy & Klazar Block-Decomposition Upper Bound (`Klazar 1999`, `Section 3`):**
   - Defines the two-parameter multiplicative Ackermann table `ackP i j` and inverse Ackermann
     function `invAck n`, proves greedy segment reduction into at most `2n - 1` blocks
     (`greedyAltSegments_spec_and_bound`, `ds_greedy_blocked_reduction`), proves the general
     order-`s` local/first/last/middle superblock decomposition
     (`pettie_nivasch_superblock_decomposition`), and derives `ds3_blocked_ack_bound` and
     `λ_3(n) = O(n α(n))` (`hart_sharir_lambda3_upper`) following Martin Klazar, *On the maximum
     lengths of Davenport-Schinzel sequences*, *DIMACS Series in Discrete Mathematics and
     Theoretical Computer Science* 49:169–178 (1999), `doi:10.1090/dimacs/049/11`, and Sergiu Hart
     and Micha Sharir, *Nonlinearity of Davenport–Schinzel sequences and of generalized path
     compression schemes*, *Combinatorica* 6(2):151–177 (1986), `doi:10.1007/BF02579170`.
4. **Matching `Ω(n α(n))` Lower Bound & Postorder Path Compression (`Hart–Sharir 1986`,
   `Nivasch 2010`, `Section 4`):**
   - Proves that postorder partial path compression on a rooted tree emits an `n`-block
     `ababa`-free operation trace (`ordered_path_compression_isAltFree3`,
     `ordered_path_compression_total_work_le`), and constructs the special-block sequence family
     `nivBuild d m` of uniform multiplicity `2d + 3` avoiding `ababa` (`nivBuild_spec`,
     `hart_sharir_lambda3_lower_family`, `hart_sharir_lambda3_lower`, `hart_sharir_lambda3_theta`)
     from Gabriel Nivasch, *Improved bounds and new techniques for Davenport--Schinzel sequences
     and their generalizations*, *Journal of the ACM* 57(3):1–44 (2010),
     `doi:10.1145/1706591.1706597`.

## Prior-Art Attribution

Related Lean 4 developments on inverse Ackermann functions, disjoint-set path compression, and
Davenport–Schinzel definitions are credited without code overlap:
- `https://github.com/cslib-community/cslib-frontier` (`InverseAckermann.lean`, `Tarjan.lean`);
- `https://github.com/google-deepmind/atlas-lean` (`DavenportSchinzel.lean`, `128`-line
  specification-only definitions).
-/

set_option autoImplicit false

namespace PNP.DavenportSchinzelOrder3HartSharirCore

open Finset
open scoped BigOperators

/-! ## Section 1: Alternating Subsequences, `2`-Sparsity, Compression, and Blocked Sequences -/

/-- Alternating two-letter word `a, b, a, b, ...` of exact length `k`. -/
def altWord {α : Type*} (a b : α) : Nat → List α
  | 0 => []
  | k + 1 => a :: altWord b a k

/-- Exact length of `altWord a b k`. -/
@[simp] theorem altWord_length {α : Type*} (a b : α) (k : Nat) : (altWord a b k).length = k := by
  induction k generalizing a b with | zero => rfl | succ k ih => simp [altWord, ih]

/-- Appending one matching trailing symbol extends `altWord a b k` to `altWord a b (k + 1)`. -/
theorem altWord_snoc {α : Type*} :
    ∀ (k : Nat) (a b : α), altWord a b (k + 1) = altWord a b k ++ [if k % 2 = 0 then a else b]
  | 0, _, _ => rfl
  | k + 1, a, b => by
      have ih := altWord_snoc k b a
      have hlast : (if (k + 1) % 2 = 0 then a else b) = (if k % 2 = 0 then b else a) := by
        split_ifs <;> first | rfl | omega
      rw [altWord, ih]; simp [altWord, hlast]

/-- Linear-time executable greedy sublist test `isSublistB u w`. -/
def isSublistB {α : Type*} [DecidableEq α] : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: us, y :: ws => if x = y then isSublistB us ws else isSublistB (x :: us) ws

/-- `isSublistB u w = true` holds if and only if `u` is a `List.Sublist` of `w`. -/
theorem isSublistB_eq_true_iff {α : Type*} [DecidableEq α] (u w : List α) :
    isSublistB u w = true ↔ u.Sublist w := by
  induction w generalizing u with
  | nil => cases u <;> simp [isSublistB]
  | cons y ws ih =>
      cases u with
      | nil => simp [isSublistB]
      | cons x us =>
          by_cases hxy : x = y
          · subst hxy; simp only [isSublistB, ↓reduceIte, ih]
            exact ⟨List.Sublist.cons_cons x, fun h => by
              cases h with | cons _ hs => exact (List.sublist_cons_self x us).trans hs | cons_cons _ hs => exact hs⟩
          · simp only [isSublistB, hxy, ↓reduceIte, ih]
            exact ⟨List.Sublist.cons y, fun h => by
              cases h with | cons _ hs => exact hs | cons_cons _ _ => exact absurd rfl hxy⟩

/-- Executable Boolean test for `2`-sparsity (no two adjacent symbols equal). -/
def isAdjFreeB {α : Type*} [DecidableEq α] : List α → Bool
  | [] => true | [_] => true | x :: y :: xs => (x != y) && isAdjFreeB (y :: xs)

/-- Propositional `2`-sparsity predicate: no two consecutive elements of `w` are equal. -/
def IsAdjFree {α : Type*} (w : List α) : Prop := w.IsChain (· ≠ ·)

/-- Equivalence between executable `isAdjFreeB` and propositional `IsAdjFree`. -/
theorem isAdjFreeB_eq_true_iff {α : Type*} [DecidableEq α] : ∀ w : List α, isAdjFreeB w = true ↔ IsAdjFree w
  | [] => by simp [isAdjFreeB, IsAdjFree]
  | [x] => by simp [isAdjFreeB, IsAdjFree]
  | x :: y :: xs => by have ih := isAdjFreeB_eq_true_iff (y :: xs); simp [isAdjFreeB, IsAdjFree, ih, bne_iff_ne]

/-- Order-`s` alternation freedom: no distinct symbols `a ≠ b` form an alternating subsequence
`altWord a b (s + 2)` of length `s + 2` inside `w`. -/
def IsAltFree {α : Type*} (s : Nat) (w : List α) : Prop := ∀ a b : α, a ≠ b → ¬ (altWord a b (s + 2)).Sublist w

/-- Order-`s` Davenport–Schinzel sequence predicate: `2`-sparse and `(s + 2)`-alternation-free. -/
def IsDSSeq {α : Type*} (s : Nat) (w : List α) : Prop := IsAdjFree w ∧ IsAltFree s w

/-- Executable Boolean checker for `IsAltFree s w` over `Fin n`. -/
def isAltFreeFinB (n s : Nat) (w : List (Fin n)) : Bool :=
  (List.finRange n).all fun a =>
    (List.finRange n).all fun b => if a = b then true else !isSublistB (altWord a b (s + 2)) w

/-- Executable Boolean checker for `IsDSSeq s w` over `Fin n`. -/
def isDSSeqFinB (n s : Nat) (w : List (Fin n)) : Bool :=
  isAdjFreeB w && isAltFreeFinB n s w

/-- Soundness and completeness of `isAltFreeFinB` against `IsAltFree`. -/
theorem isAltFreeFinB_eq_true_iff (n s : Nat) (w : List (Fin n)) :
    isAltFreeFinB n s w = true ↔ IsAltFree s w := by
  unfold isAltFreeFinB IsAltFree; simp only [List.all_eq_true, List.mem_finRange, true_implies]; constructor
  · intro h a b hab hsub; have h1 := h a b; simp only [hab, ↓reduceIte, Bool.not_eq_true'] at h1
    have h2 : isSublistB (altWord a b (s + 2)) w = true := (isSublistB_eq_true_iff _ _).mpr hsub; rw [h1] at h2
    exact Bool.false_ne_true h2
  · intro h a b
    by_cases hab : a = b
    · simp [hab]
    · simp only [hab, ↓reduceIte, Bool.not_eq_true']; by_contra htr
      simp only [Bool.not_eq_false] at htr; exact h a b hab ((isSublistB_eq_true_iff _ _).mp htr)

/-- Soundness and completeness of `isDSSeqFinB` against `IsDSSeq`. -/
theorem isDSSeqFinB_eq_true_iff (n s : Nat) (w : List (Fin n)) :
    isDSSeqFinB n s w = true ↔ IsDSSeq s w := by
  unfold isDSSeqFinB IsDSSeq; rw [Bool.and_eq_true, isAdjFreeB_eq_true_iff, isAltFreeFinB_eq_true_iff]

/-- Alternation freedom is hereditary under taking sublists. -/
theorem IsAltFree.sublist {α : Type*} {s : Nat} {u w : List α}
    (hw : IsAltFree s w) (hsub : u.Sublist w) : IsAltFree s u :=
  fun a b hab ha => hw a b hab (ha.trans hsub)

/-- Prefix sublist monotonicity of `altWord a b`. -/
theorem altWord_sublist_add {α : Type*} (a b : α) (m : Nat) :
    ∀ d : Nat, (altWord a b m).Sublist (altWord a b (m + d))
  | 0 => List.Sublist.refl _
  | d + 1 => by
      rw [← Nat.add_assoc, altWord_snoc]; exact (altWord_sublist_add a b m d).trans (List.sublist_append_left _ _)

/-- Alternation freedom is monotone in the order `s`. -/
theorem IsAltFree.mono {α : Type*} {s₁ s₂ : Nat} (hs : s₁ ≤ s₂) {w : List α}
    (hw : IsAltFree s₁ w) : IsAltFree s₂ w := by
  intro a b hab hsub; have hd : s₂ + 2 = (s₁ + 2) + (s₂ - s₁) := by omega
  rw [hd] at hsub; exact hw a b hab ((altWord_sublist_add a b (s₁ + 2) (s₂ - s₁)).trans hsub)

/-- Monotonicity of `IsDSSeq` in the order `s`. -/
theorem IsDSSeq.mono {α : Type*} {s₁ s₂ : Nat} (hs : s₁ ≤ s₂) {w : List α}
    (hw : IsDSSeq s₁ w) : IsDSSeq s₂ w :=
  ⟨hw.1, hw.2.mono hs⟩

/-- Any `List.Nodup` word is automatically `2`-sparse (`IsAdjFree`). -/
theorem IsAdjFree.of_nodup {α : Type*} {w : List α} (h : w.Nodup) : IsAdjFree w := by
  induction w with
  | nil => simp [IsAdjFree]
  | cons x xs ih =>
      rw [List.nodup_cons] at h
      cases xs with
      | nil => simp [IsAdjFree]
      | cons y ys =>
          have hxy : x ≠ y := fun hEq => h.1 (hEq ▸ List.mem_cons_self); exact List.IsChain.cons_cons hxy (ih h.2)

/-- Adjacent-duplicate compression (`destutter`): merges consecutive identical symbols. -/
def compressAdj {α : Type*} [DecidableEq α] : List α → List α
  | [] => []
  | [x] => [x]
  | x :: y :: xs => if x = y then compressAdj (y :: xs) else x :: compressAdj (y :: xs)

/-- `compressAdj w` is always a sublist of `w`. -/
theorem compressAdj_sublist {α : Type*} [DecidableEq α] : ∀ w : List α, (compressAdj w).Sublist w
  | [] => List.Sublist.refl []
  | [x] => List.Sublist.refl [x]
  | x :: y :: xs => by
      simp only [compressAdj]
      split_ifs with hxy
      · exact (compressAdj_sublist (y :: xs)).cons x
      · exact (compressAdj_sublist (y :: xs)).cons_cons x

/-- `compressAdj w` preserves symbol membership (`a ∈ compressAdj w ↔ a ∈ w`). -/
@[simp] theorem mem_compressAdj {α : Type*} [DecidableEq α] :
    ∀ (w : List α) (a : α), a ∈ compressAdj w ↔ a ∈ w
  | [], _ => Iff.rfl
  | [x], _ => Iff.rfl
  | x :: y :: xs, a => by
      have ih := mem_compressAdj (y :: xs) a; simp only [compressAdj]
      split_ifs with hxy
      · subst hxy; rw [ih]; simp
      · simp [ih]

/-- `compressAdj w` is empty if and only if `w` is empty. -/
@[simp] theorem compressAdj_eq_nil_iff {α : Type*} [DecidableEq α] :
    ∀ w : List α, compressAdj w = [] ↔ w = []
  | [] => by simp [compressAdj]
  | [_] => by simp [compressAdj]
  | _ :: y :: xs => by simp only [compressAdj]; split_ifs <;> simp [compressAdj_eq_nil_iff (y :: xs)]

/-- When `w` is non-empty, `compressAdj (x :: w)` begins with `x`? In fact, `compressAdj w`
always preserves the head element of any non-empty list `x :: xs`. -/
theorem compressAdj_head {α : Type*} [DecidableEq α] :
    ∀ (x : α) (xs : List α), ∃ tl, compressAdj (x :: xs) = x :: tl
  | x, [] => ⟨[], rfl⟩
  | x, y :: ys => by
      simp only [compressAdj]
      split_ifs with hxy
      · subst hxy; exact compressAdj_head x ys
      · exact ⟨compressAdj (y :: ys), rfl⟩

/-- `compressAdj w` is always `2`-sparse (`IsAdjFree`). -/
theorem compressAdj_isAdjFree {α : Type*} [DecidableEq α] : ∀ w : List α, IsAdjFree (compressAdj w)
  | [] => by simp [compressAdj, IsAdjFree]
  | [x] => by simp [compressAdj, IsAdjFree]
  | x :: y :: xs => by
      have ih := compressAdj_isAdjFree (y :: xs); simp only [compressAdj]
      split_ifs with hxy
      · exact ih
      · obtain ⟨tl, htl⟩ := compressAdj_head y xs; rw [htl] at ih ⊢; exact List.IsChain.cons_cons hxy ih

/-- Compressing an already `2`-sparse word leaves it unchanged. -/
theorem compressAdj_eq_self_of_isAdjFree {α : Type*} [DecidableEq α] :
    ∀ {w : List α}, IsAdjFree w → compressAdj w = w
  | [], _ => rfl
  | [x], _ => rfl
  | x :: y :: xs, h => by
      cases h with
      | cons_cons hxy hrest =>
          have ih := compressAdj_eq_self_of_isAdjFree hrest; simp [compressAdj, hxy, ih]

/-- Compressing adjacent duplicates turns any order-`s` alternation-free word into a valid
order-`s` Davenport–Schinzel sequence (`IsDSSeq s`). -/
theorem compressAdj_isDSSeq {α : Type*} [DecidableEq α] {s : Nat} {w : List α}
    (hw : IsAltFree s w) : IsDSSeq s (compressAdj w) :=
  ⟨compressAdj_isAdjFree w, hw.sublist (compressAdj_sublist w)⟩

/-- Appending any suffix `v` after a `2`-sparse prefix `u` loses at most `1` symbol at the seam
under `compressAdj`. -/
theorem length_add_compressAdj_le_seam {α : Type*} [DecidableEq α] : ∀ (u v : List α), IsAdjFree u →
      u.length + (compressAdj v).length ≤ (compressAdj (u ++ v)).length + 1
  | [], v, _ => by simp
  | [x], [], _ => by simp [compressAdj]
  | [x], y :: ys, _ => by
      simp only [List.singleton_append, compressAdj, List.length_singleton]
      split_ifs
      · omega
      · simp only [List.length_cons]; omega
  | x :: x' :: us, v, hu => by
      cases hu with
      | cons_cons hxx' hrest =>
          have ih := length_add_compressAdj_le_seam (x' :: us) v hrest
          have hstep : compressAdj (x :: x' :: (us ++ v)) = x :: compressAdj (x' :: (us ++ v)) := by
            simp [compressAdj, hxx']
          simp only [List.cons_append, List.length_cons] at ih hstep ⊢; rw [hstep]
          simp only [List.length_cons]; omega

/-- A blocked sequence `B : List (List α)` is `Nodup`-blocked if every constituent block contains
pairwise distinct symbols. -/
def IsNodupBlocked {α : Type*} (B : List (List α)) : Prop :=
  ∀ b ∈ B, b.Nodup

/-- **Block-Boundary Seam Compression Bound (`Pettie Lemma 3.1(1)`):**
Flattening `m` `Nodup` blocks and applying `compressAdj` drops at most `m - 1` boundary duplicates
(stated subtraction-free: for `B ≠ []`, `B.flatten.length ≤ (compressAdj B.flatten).length + (B.length - 1)`). -/
theorem nodupBlocked_flatten_length_le_compressAdj {α : Type*} [DecidableEq α] :
    ∀ (B : List (List α)), IsNodupBlocked B → B ≠ [] →
      B.flatten.length ≤ (compressAdj B.flatten).length + (B.length - 1)
  | [], _, hne => absurd rfl hne
  | [b], hB, _ => by
      have hb : IsAdjFree b := IsAdjFree.of_nodup (hB b List.mem_cons_self)
      simp [compressAdj_eq_self_of_isAdjFree hb]
  | b₁ :: b₂ :: bs, hB, _ => by
      have hb₁ : IsAdjFree b₁ := IsAdjFree.of_nodup (hB b₁ List.mem_cons_self)
      have hrestB : IsNodupBlocked (b₂ :: bs) := fun b hb => hB b (List.mem_cons_of_mem b₁ hb)
      have ih := nodupBlocked_flatten_length_le_compressAdj (b₂ :: bs) hrestB (List.cons_ne_nil _ _)
      have hseam := length_add_compressAdj_le_seam b₁ (b₂ :: bs).flatten hb₁
      simp only [List.flatten_cons, List.length_append, List.length_cons] at ih hseam ⊢; omega

/-- Unconditional form of the block-boundary seam bound (valid even for `B = []`). -/
theorem nodupBlocked_flatten_length_le_compressAdj_add {α : Type*} [DecidableEq α]
    (B : List (List α)) (hB : IsNodupBlocked B) :
    B.flatten.length ≤ (compressAdj B.flatten).length + B.length := by
  cases B with
  | nil => simp [compressAdj]
  | cons b bs =>
      have h := nodupBlocked_flatten_length_le_compressAdj (b :: bs) hB (List.cons_ne_nil _ _)
      simp only [List.length_cons] at h ⊢; omega

/-! ## Section 2: Exact `λ_1(n) = n` and `λ_2(n) = 2n - 1` (`Davenport–Schinzel 1965`) -/

/-- **Davenport–Schinzel (1965) Order-1 Structural Theorem (`ds1_nodup`):**
Every order-1 Davenport–Schinzel sequence (`2`-sparse and `aba`-free) has pairwise distinct
elements (`w.Nodup`). -/
theorem ds1_nodup {α : Type*} {w : List α} (hw : IsDSSeq 1 w) : w.Nodup := by
  rcases hw with ⟨hadj, halt⟩; induction w with
  | nil => exact List.nodup_nil
  | cons a ws ih => cases ws with
      | nil => exact List.nodup_singleton a
      | cons b ws' => cases hadj with | cons_cons hab hrest =>
          refine List.nodup_cons.mpr ⟨fun ha_mem => ?_, ih hrest (halt.sublist (List.sublist_cons_self a _))⟩
          rcases List.mem_cons.mp ha_mem with hEq | ha_in
          · exact hab hEq
          · exact halt a b hab (by simpa [altWord] using ((List.singleton_sublist.mpr ha_in).cons_cons b).cons_cons a)

/-- Order-1 upper bound over an arbitrary finite alphabet `S`: `|w| ≤ |S|`. -/
theorem ds1_length_le_card {α : Type*} [DecidableEq α] {w : List α} {S : Finset α}
    (hw : IsDSSeq 1 w) (hS : w.toFinset ⊆ S) : w.length ≤ S.card := by
  have hnd : w.Nodup := ds1_nodup hw; have hlen : w.toFinset.card = w.length := List.toFinset_card_of_nodup hnd
  rw [← hlen]; exact Finset.card_le_card hS

/-- Order-1 upper bound over `Fin n`: every `DS(n, 1)` sequence has length at most `n`. -/
theorem ds1_fin_length_le (n : Nat) (w : List (Fin n)) (hw : IsDSSeq 1 w) :
    w.length ≤ n := by
  have h := ds1_length_le_card hw (Finset.subset_univ w.toFinset); simpa using h

/-- Canonical order-1 extremal witness `[0, 1, ..., n - 1]` of length `n`. -/
def ds1Witness (n : Nat) : List (Fin n) :=
  List.finRange n

/-- `ds1Witness n` is a valid `DS(n, 1)` sequence of exact length `n`. -/
theorem ds1Witness_isDSSeq (n : Nat) :
    IsDSSeq 1 (ds1Witness n) ∧ (ds1Witness n).length = n := by
  have hnd : (ds1Witness n).Nodup := List.nodup_finRange n
  refine ⟨⟨IsAdjFree.of_nodup hnd, ?_⟩, List.length_finRange⟩
  intro a b _ hsub; have hnd_sub : (altWord a b 3).Nodup := hnd.sublist hsub; simp [altWord] at hnd_sub

/-- Blocked order-1 upper bound (`Pettie Lemma 2.1(a)`): `|B.flatten| ≤ n + m - 1` for `m ≥ 1`. -/
theorem ds1_blocked_length_le {α : Type*} [DecidableEq α] {B : List (List α)} {S : Finset α}
    (hB : IsNodupBlocked B) (halt : IsAltFree 1 B.flatten)
    (hS : B.flatten.toFinset ⊆ S) (hne : B ≠ []) :
    B.flatten.length ≤ S.card + (B.length - 1) := by
  have hds : IsDSSeq 1 (compressAdj B.flatten) := compressAdj_isDSSeq halt
  have hsubS : (compressAdj B.flatten).toFinset ⊆ S := by
    intro x hx; rw [List.mem_toFinset, mem_compressAdj] at hx; exact hS (List.mem_toFinset.mpr hx)
  have h1 := ds1_length_le_card hds hsubS; have h2 := nodupBlocked_flatten_length_le_compressAdj B hB hne; omega

/-- Elementary maximizer of a `Nat`-valued key over any non-empty list. -/
theorem list_exists_max_nat {α : Type*} (f : α → Nat) : ∀ {l : List α}, l ≠ [] → ∃ x ∈ l, ∀ y ∈ l, f y ≤ f x
  | [], hne => absurd rfl hne
  | [x], _ => ⟨x, List.mem_cons_self, fun _ hy => by rcases List.mem_singleton.mp hy with rfl; exact Nat.le_refl _⟩
  | x :: z :: zs, _ => by
      obtain ⟨m, hm_mem, hm_max⟩ := list_exists_max_nat f (List.cons_ne_nil z zs)
      by_cases hxm : f m ≤ f x
      · exact ⟨x, List.mem_cons_self, fun y hy => (List.mem_cons.mp hy).elim (fun h => h ▸ Nat.le_refl _)
          fun ht => Nat.le_trans (hm_max y ht) hxm⟩
      · exact ⟨m, List.mem_cons_of_mem x hm_mem, fun y hy =>
          (List.mem_cons.mp hy).elim (fun h => by subst h; omega) (hm_max y)⟩

/-- Extracting the suffix of an `IsAdjFree` concatenation `u ++ v`. -/
theorem IsAdjFree.of_append_right {α : Type*} : ∀ {u v : List α}, IsAdjFree (u ++ v) → IsAdjFree v
  | [], _, h => h
  | [_], [], _ => by simp [IsAdjFree]
  | [_], _ :: _, h => by cases h with | cons_cons _ htl => exact htl
  | _ :: z₂ :: zs, _, h => by cases h with | cons_cons _ htl => exact IsAdjFree.of_append_right (u := z₂ :: zs) htl

/-- Extracting the prefix of an `IsAdjFree` concatenation `u ++ v`. -/
theorem IsAdjFree.of_append_left {α : Type*} : ∀ {u v : List α}, IsAdjFree (u ++ v) → IsAdjFree u
  | [], _, _ => by simp [IsAdjFree]
  | [_], _, _ => by simp [IsAdjFree]
  | _ :: y :: us, _, h => by cases h with | cons_cons hxy htl =>
      exact List.IsChain.cons_cons hxy (IsAdjFree.of_append_left (u := y :: us) htl)

/-- `IsAdjFree` is preserved under any injective map. -/
theorem IsAdjFree.map_of_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    ∀ {w : List α}, IsAdjFree w → IsAdjFree (w.map f)
  | [], _ => by simp [IsAdjFree]
  | [_], _ => by simp [IsAdjFree]
  | _ :: _ :: _, h => by cases h with | cons_cons hxy htl =>
      exact List.IsChain.cons_cons (fun hEq => hxy (hf hEq)) (IsAdjFree.map_of_injective hf htl)

/-- **Rightmost First-Appearance Singleton Isolation (`Davenport–Schinzel 1965`):**
In any non-empty `DS(*, 2)` sequence `w`, the symbol whose first appearance in `w` occurs latest
appears **only once** in `w`, splitting `w = u ++ [x] ++ v` with `x ∉ u` and `x ∉ v`. -/
theorem exists_unique_split_of_ds2 {α : Type*} [DecidableEq α] {w : List α}
    (hw : IsDSSeq 2 w) (hne : w ≠ []) :
    ∃ (u v : List α) (x : α), w = u ++ x :: v ∧ x ∉ u ∧ x ∉ v := by
  obtain ⟨x, hx_mem, hx_max⟩ := list_exists_max_nat (fun a => w.idxOf a) hne
  let k := w.idxOf x; have hk_lt : k < w.length := List.idxOf_lt_length_of_mem hx_mem
  let u := w.take k; let v := w.drop (k + 1)
  have hw_split : w = u ++ x :: v := by
    have h2 := List.drop_eq_getElem_cons hk_lt; rw [List.getElem_idxOf hk_lt] at h2
    simpa [u, v] using (List.take_append_drop k w).symm.trans (congrArg (w.take k ++ ·) h2)
  have hx_not_u : x ∉ u := fun h_in_u => by
    have hlt : (u ++ x :: v).idxOf x < u.length := by
      rw [List.idxOf_append_of_mem h_in_u]; exact List.idxOf_lt_length_of_mem h_in_u
    rw [← hw_split] at hlt; have hul : u.length = k := List.length_take_of_le (Nat.le_of_lt hk_lt); omega
  refine ⟨u, v, x, hw_split, hx_not_u, fun hx_in_v => ?_⟩
  cases hv : v with
  | nil => rw [hv] at hx_in_v; simp at hx_in_v
  | cons b v' =>
      rw [hv] at hx_in_v hw_split
      have hxb : x ≠ b := by
        cases IsAdjFree.of_append_right (u := u) (hw_split ▸ hw.1) with | cons_cons h _ => exact h
      have hx_in_v' : x ∈ v' := (List.mem_cons.mp hx_in_v).resolve_left hxb
      have hb_mem : b ∈ w := hw_split ▸ List.mem_append_right u (List.mem_cons_of_mem x List.mem_cons_self)
      have hb_lt_len : w.idxOf b < w.length := List.idxOf_lt_length_of_mem hb_mem
      have hb_ne_k : w.idxOf b ≠ k := fun hEq => hxb (by
        have hget : w[w.idxOf b] = w[k] := by simp [hEq]
        rw [List.getElem_idxOf hb_lt_len, List.getElem_idxOf hk_lt] at hget; exact hget.symm)
      have hb_idx_le : w.idxOf b ≤ k := hx_max b hb_mem
      have hb_in_u : b ∈ u := by
        have hget_u : u[w.idxOf b]'(by rw [List.length_take_of_le (Nat.le_of_lt hk_lt)]; omega) = b := by
          simp [u, List.getElem_take, List.getElem_idxOf hb_lt_len]
        exact hget_u ▸ List.getElem_mem _
      exact hw.2 b x hxb.symm (by
        rw [hw_split]; simpa [altWord] using List.Sublist.append (List.singleton_sublist.mpr hb_in_u)
          (((List.singleton_sublist.mpr hx_in_v').cons_cons b).cons_cons x))

/-- A `2`-sparse word over at most `1` distinct symbol has length at most `1`. -/
theorem isAdjFree_length_le_one_of_card_le_one {α : Type*} [DecidableEq α] {w : List α}
    {S : Finset α} (hadj : IsAdjFree w) (hS : w.toFinset ⊆ S) (hcard : S.card ≤ 1) :
    w.length ≤ 1 := by
  cases w with
  | nil => simp
  | cons a ws =>
      cases ws with
      | nil => simp
      | cons b ws' =>
          cases hadj with
          | cons_cons hab _ =>
              have ha : a ∈ S := hS (List.mem_toFinset.mpr List.mem_cons_self)
              have hb : b ∈ S := hS (List.mem_toFinset.mpr (List.mem_cons_of_mem a List.mem_cons_self))
              have hEq : a = b := Finset.card_le_one.mp hcard a ha b hb; exact absurd hEq hab

/-- **Davenport–Schinzel (1965) Order-2 Upper Bound (`λ_2(n) ≤ 2n - 1` for `n ≥ 1`):**
Every `DS(*, 2)` sequence whose symbols lie in a finite alphabet `S` of size `n ≥ 1` has length
at most `2n - 1` (and length `0` when `n = 0`). -/
theorem ds2_length_le_two_mul_card_sub_one {α : Type*} [DecidableEq α] : ∀ (n : Nat) {w : List α} {S : Finset α},
      S.card = n → IsDSSeq 2 w → w.toFinset ⊆ S →
      w.length ≤ if n = 0 then 0 else 2 * n - 1
  | 0, w, S, hcard, _, hS => by
      cases w with
      | nil => simp
      | cons a _ => have := Finset.card_pos.mpr ⟨a, hS (List.mem_toFinset.mpr List.mem_cons_self)⟩; omega
  | 1, w, S, hcard, hw, hS => by simpa using isAdjFree_length_le_one_of_card_le_one hw.1 hS (by omega)
  | n + 2, w, S, hcard, hw, hS => by
      by_cases hne : w = []
      · simp [hne]
      · obtain ⟨u, v, x, rfl, hx_u, hx_v⟩ := exists_unique_split_of_ds2 hw hne
        have hx_S : x ∈ S := hS (List.mem_toFinset.mpr (List.mem_append_right u List.mem_cons_self))
        let w' := compressAdj (u ++ v)
        have hw'_ds : IsDSSeq 2 w' := compressAdj_isDSSeq
          (hw.2.sublist (List.Sublist.append (List.Sublist.refl u) (List.sublist_cons_self x v)))
        have hw'_S' : w'.toFinset ⊆ S.erase x := fun a ha => by
          rw [List.mem_toFinset, mem_compressAdj, List.mem_append] at ha
          refine Finset.mem_erase.mpr ⟨fun h => ha.elim (h ▸ hx_u) (h ▸ hx_v), hS (List.mem_toFinset.mpr ?_)⟩
          exact List.mem_append.mpr (ha.imp id (List.mem_cons_of_mem x))
        have ih := ds2_length_le_two_mul_card_sub_one (n + 1) (by rw [Finset.card_erase_of_mem hx_S, hcard]; omega)
          hw'_ds hw'_S'
        have hv_comp : compressAdj v = v := compressAdj_eq_self_of_isAdjFree
          (IsAdjFree.of_append_right (u := [x]) (IsAdjFree.of_append_right (u := u) hw.1))
        have hseam := length_add_compressAdj_le_seam u v (IsAdjFree.of_append_left (v := x :: v) hw.1)
        rw [hv_comp] at hseam
        simp only [Nat.add_eq_zero_iff, one_ne_zero, OfNat.ofNat_ne_zero, and_false, ↓reduceIte,
          List.length_append, List.length_cons] at ih ⊢
        have hw'_len : u.length + v.length ≤ w'.length + 1 := hseam; omega

/-- Order-2 upper bound over `Fin n`: `w.length ≤ 2n - 1` for `n ≥ 1` (and `≤ 2n` for all `n`). -/
theorem ds2_fin_length_le (n : Nat) (w : List (Fin n)) (hw : IsDSSeq 2 w) :
    w.length ≤ if n = 0 then 0 else 2 * n - 1 :=
  ds2_length_le_two_mul_card_sub_one n (Fintype.card_fin n) hw (Finset.subset_univ _)

/-- Subtraction-free order-2 upper bound `w.length ≤ 2 * S.card` valid for all `S`. -/
theorem ds2_length_le_two_mul_card {α : Type*} [DecidableEq α] {w : List α} {S : Finset α}
    (hw : IsDSSeq 2 w) (hS : w.toFinset ⊆ S) : w.length ≤ 2 * S.card := by
  have h := ds2_length_le_two_mul_card_sub_one S.card rfl hw hS
  by_cases h0 : S.card = 0
  · simp [h0] at h ⊢; exact h
  · simp [h0] at h; omega

/-- Blocked order-2 upper bound (`Pettie Lemma 2.1(b)`): `|B.flatten| ≤ 2|S| + m - 2` for
`|S| ≥ 1, m ≥ 1`, and subtraction-free `|B.flatten| ≤ 2|S| + m` for all `S, B`. -/
theorem ds2_blocked_length_le_add {α : Type*} [DecidableEq α] {B : List (List α)} {S : Finset α}
    (hB : IsNodupBlocked B) (halt : IsAltFree 2 B.flatten) (hS : B.flatten.toFinset ⊆ S) :
    B.flatten.length ≤ 2 * S.card + B.length := by
  have hds : IsDSSeq 2 (compressAdj B.flatten) := compressAdj_isDSSeq halt
  have hsubS : (compressAdj B.flatten).toFinset ⊆ S := by
    intro x hx; rw [List.mem_toFinset, mem_compressAdj] at hx; exact hS (List.mem_toFinset.mpr hx)
  have h1 := ds2_length_le_two_mul_card hds hsubS; have h2 := nodupBlocked_flatten_length_le_compressAdj_add B hB
  omega

/-- Sharp blocked order-2 upper bound `|B.flatten| ≤ 2|S| + B.length - 2` when `S.Nonempty`
and `B ≠ []`. -/
theorem ds2_blocked_length_le_sharp {α : Type*} [DecidableEq α] {B : List (List α)} {S : Finset α}
    (hB : IsNodupBlocked B) (halt : IsAltFree 2 B.flatten)
    (hS : B.flatten.toFinset ⊆ S) (hSne : S.Nonempty) (hBne : B ≠ []) :
    B.flatten.length ≤ 2 * S.card + B.length - 2 := by
  have hds : IsDSSeq 2 (compressAdj B.flatten) := compressAdj_isDSSeq halt
  have hsubS : (compressAdj B.flatten).toFinset ⊆ S := by
    intro x hx; rw [List.mem_toFinset, mem_compressAdj] at hx; exact hS (List.mem_toFinset.mpr hx)
  have hpos : S.card ≠ 0 := Nat.ne_of_gt (Finset.card_pos.mpr hSne)
  have h1 := ds2_length_le_two_mul_card_sub_one S.card rfl hds hsubS; simp only [hpos, ↓reduceIte] at h1
  have h2 := nodupBlocked_flatten_length_le_compressAdj B hB hBne
  have hposB : 1 ≤ B.length := List.length_pos_of_ne_nil hBne; have hposS : 1 ≤ S.card := Nat.pos_of_ne_zero hpos
  omega

/-- Canonical palindrome witness `[0, 1, ..., n - 1, n - 2, ..., 0]` on `Nat` achieving
`2n - 1` for `DS(n, 2)`. -/
def ds2PalindromeNat : Nat → List Nat
  | 0 => []
  | 1 => [0]
  | n + 1 => 0 :: (ds2PalindromeNat n).map (· + 1) ++ [0]

/-- Exact length `2n - 1` of `ds2PalindromeNat n` for `n ≥ 1`. -/
theorem ds2PalindromeNat_length : ∀ n : Nat, (ds2PalindromeNat n).length = if n = 0 then 0 else 2 * n - 1
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
      have ih := ds2PalindromeNat_length (n + 1); have hn1 : n + 1 ≠ 0 := (by omega); have hn2 : n + 2 ≠ 0 := (by omega)
      simp only [hn1, ↓reduceIte] at ih
      simp only [ds2PalindromeNat, List.cons_append, List.length_cons, List.length_append,
        List.length_map, List.length_nil, hn2, ↓reduceIte, ih]
      omega

/-- Every element of `ds2PalindromeNat n` is strictly less than `n`. -/
theorem ds2PalindromeNat_mem_lt : ∀ {n x : Nat}, x ∈ ds2PalindromeNat n → x < n
  | 0, _, h => by simp [ds2PalindromeNat] at h
  | 1, x, h => by simp [ds2PalindromeNat] at h; omega
  | n + 2, x, h => by
      simp only [ds2PalindromeNat, List.cons_append, List.mem_cons, List.mem_append,
        List.mem_map, List.not_mem_nil, or_false] at h
      rcases h with rfl | ⟨y, hy, rfl⟩ | rfl
      · omega
      · have := ds2PalindromeNat_mem_lt hy; omega
      · omega

/-- Every non-empty `ds2PalindromeNat (n + 1)` only contains `+ 1` values strictly positive in
its middle `(ds2PalindromeNat n).map (· + 1)`. -/
theorem ds2PalindromeNat_isDSSeq : ∀ n : Nat, IsDSSeq 2 (ds2PalindromeNat n)
  | 0 => ⟨by simp [ds2PalindromeNat, IsAdjFree], fun _ _ _ h => by cases h⟩
  | 1 => ⟨by simp [ds2PalindromeNat, IsAdjFree], fun _ _ _ h => by
      have hlen := h.length_le; simp [ds2PalindromeNat] at hlen⟩
  | n + 2 => by
      obtain ⟨hadj_n, halt_n⟩ := ds2PalindromeNat_isDSSeq (n + 1)
      let mid := (ds2PalindromeNat (n + 1)).map (· + 1)
      have hmid_ne : mid ≠ [] := List.ne_nil_of_length_pos (by
        have hlen := ds2PalindromeNat_length (n + 1); simp [mid, hlen]; omega)
      have h0_not_mid : (0 : Nat) ∉ mid := fun h => by rcases List.mem_map.mp h with ⟨_, _, h0⟩; omega
      have hmid_adj : IsAdjFree mid := IsAdjFree.map_of_injective (fun _ _ h => by omega) hadj_n
      have hadj_all : IsAdjFree (0 :: mid ++ [0]) := by
        have hsnoc : ∀ m : List Nat, m ≠ [] → IsAdjFree m → 0 ∉ m → IsAdjFree (m ++ [0]) := by
          intro m; induction m with
          | nil => intro h; exact absurd rfl h
          | cons u us ih =>
              intro _ ha h0; cases us with
              | nil => exact List.IsChain.cons_cons (fun h => h0 (h ▸ List.mem_cons_self)) (List.IsChain.singleton 0)
              | cons v vs => cases ha with | cons_cons huv htl =>
                  exact List.IsChain.cons_cons huv
                    (ih (List.cons_ne_nil _ _) htl fun h => h0 (List.mem_cons_of_mem u h))
        cases hmid : mid with
        | nil => exact absurd hmid hmid_ne
        | cons u us =>
            have htl := hsnoc mid hmid_ne hmid_adj h0_not_mid; rw [hmid] at htl h0_not_mid
            exact List.IsChain.cons_cons (fun h => h0_not_mid (h ▸ List.mem_cons_self)) htl
      refine ⟨hadj_all, fun a b hab hsub => ?_⟩
      change [a, b, a, b].Sublist (0 :: mid ++ [0]) at hsub
      have hno_0z : ∀ z : Nat, z ≠ 0 → ¬ [0, z].Sublist (mid ++ [0]) := by
        intro z hz0 h0z; rcases List.sublist_append_iff.mp h0z with ⟨l₁, l₂, heq, hl₁, hl₂⟩
        cases l₂ with
        | nil => rw [List.append_nil] at heq; exact h0_not_mid (hl₁.subset (heq ▸ List.mem_cons_self))
        | cons w ws =>
            have hws : ws = [] := by cases ws with | nil => rfl | cons _ _ => have := hl₂.length_le; simp at this
            subst hws; have hw0 : w = 0 := (by simpa using hl₂.subset List.mem_cons_self); subst hw0
            have hlast : ([0, z]).getLast (by simp) = (l₁ ++ [0]).getLast (by simp) := by simp [heq]
            simp at hlast; exact hz0 hlast
      by_cases ha0 : a = 0
      · subst ha0
        have h1 : [b, 0, b].Sublist (mid ++ [0]) := by
          cases hsub with | cons _ hs => exact (List.sublist_cons_self 0 _).trans hs | cons_cons _ hs => exact hs
        exact hno_0z b hab.symm ((List.sublist_cons_self b [0, b]).trans h1)
      · have h1 : [a, b, a, b].Sublist (mid ++ [0]) := by
          cases hsub with | cons _ hs => exact hs | cons_cons _ _ => exact absurd rfl ha0
        by_cases hb0 : b = 0
        · subst hb0
          exact hno_0z a ha0 ((((List.sublist_append_left [a] [0]).cons_cons 0).cons a).trans h1)
        · rcases List.sublist_append_iff.mp h1 with ⟨l₁, l₂, hl_eq, hl₁, hl₂⟩
          have hl₂_nil : l₂ = [] := by
            cases l₂ with
            | nil => rfl
            | cons z _ =>
                have hz0 : z = 0 := (by simpa using hl₂.subset List.mem_cons_self); subst hz0
                have h0_in : 0 ∈ [a, b, a, b] := hl_eq ▸ List.mem_append_right l₁ List.mem_cons_self
                simp only [List.mem_cons, List.not_mem_nil, or_false] at h0_in
                rcases h0_in with h | h | h | h <;> omega
          subst hl₂_nil; rw [List.append_nil] at hl_eq; subst hl_eq
          rcases Nat.exists_eq_succ_of_ne_zero ha0 with ⟨a', rfl⟩
          rcases Nat.exists_eq_succ_of_ne_zero hb0 with ⟨b', rfl⟩
          have hpred := hl₁.map (· - 1)
          have hcomp : ((fun k : Nat => k - 1) ∘ (· + 1)) = id := funext fun _ => rfl
          simp only [mid, List.map_map, hcomp, List.map_id] at hpred; exact halt_n a' b' (by omega) hpred

/-- Canonical `Fin n` witness achieving `λ_2(n) = 2n - 1` for `n ≥ 1`. -/
def ds2Witness (n : Nat) : List (Fin n) :=
  (ds2PalindromeNat n).attach.map fun ⟨x, hx⟩ => ⟨x, ds2PalindromeNat_mem_lt hx⟩

/-- `ds2Witness n` is a valid `DS(n, 2)` sequence of exact length `2n - 1` (for `n ≥ 1`). -/
theorem ds2Witness_isDSSeq (n : Nat) : IsDSSeq 2 (ds2Witness n) ∧
      (ds2Witness n).length = if n = 0 then 0 else 2 * n - 1 := by
  have hval : (ds2Witness n).map Fin.val = ds2PalindromeNat n := by
    unfold ds2Witness; rw [List.map_map]; simp [Function.comp]
  have hds_nat := ds2PalindromeNat_isDSSeq n
  refine ⟨⟨?_, fun a b hab hsub => ?_⟩, by simp [ds2Witness, ds2PalindromeNat_length]⟩
  · have hadj := hds_nat.1; rw [← hval] at hadj; generalize ds2Witness n = l at hadj
    induction l with
    | nil => simp [IsAdjFree]
    | cons u us ih => cases us with
        | nil => simp [IsAdjFree]
        | cons _ _ => cases hadj with | cons_cons huv htl =>
            exact List.IsChain.cons_cons (fun h => huv (congrArg Fin.val h)) (ih htl)
  · have hmap := hsub.map Fin.val; rw [hval] at hmap
    exact hds_nat.2 a.val b.val (fun h => hab (Fin.ext h)) hmap

/-- Directed adjacent-transition counter: counts consecutive pairs `x :: y` in `w` with
`x = a` and `y = b`. -/
def countAB {α : Type*} [DecidableEq α] (a b : α) : List α → Nat
  | [] => 0
  | [_] => 0
  | x :: y :: xs => (if x = a ∧ y = b then 1 else 0) + countAB a b (y :: xs)

/-- Boolean two-symbol membership predicate `c = a ∨ c = b`. -/
def pairPred {α : Type*} [DecidableEq α] (a b c : α) : Bool := decide (c = a ∨ c = b)

/-- Every `t = countAB a b w` adjacent `a → b` steps (`a ≠ b`) form `altWord a b (2 * t) ⊆ w`. -/
theorem altWord_two_mul_countAB_sublist {α : Type*} [DecidableEq α] {a b : α} (hab : a ≠ b) :
    ∀ w : List α, (altWord a b (2 * countAB a b w)).Sublist w
  | [] => List.Sublist.refl []
  | [_] => List.nil_sublist _
  | x :: y :: xs => by
      by_cases hxy : x = a ∧ y = b
      · rcases hxy with ⟨rfl, rfl⟩
        cases xs with
        | nil => simp [countAB, altWord]
        | cons z xs' =>
            have hnot : ¬ (y = x ∧ z = y) := fun h => hab h.1.symm
            have ih := altWord_two_mul_countAB_sublist hab (z :: xs')
            have hc : countAB x y (x :: y :: z :: xs') = countAB x y (z :: xs') + 1 := by
              simp only [countAB, and_self, ↓reduceIte, hnot]; omega
            rw [hc, Nat.mul_add, Nat.mul_one]; exact (ih.cons_cons y).cons_cons x
      · simp only [countAB, hxy, ↓reduceIte, Nat.zero_add]
        exact (altWord_two_mul_countAB_sublist hab (y :: xs)).cons x

/-- In any `IsAltFree s` word `w`, every distinct pair `a ≠ b` makes at most `s + 1` steps `a → b`. -/
theorem countAB_le_of_isAltFree {α : Type*} [DecidableEq α] {s : Nat} {w : List α}
    (hw : IsAltFree s w) {a b : α} (hab : a ≠ b) : countAB a b w ≤ s + 1 := by
  by_contra hgt; have hd : 2 * countAB a b w = (s + 2) + (2 * countAB a b w - (s + 2)) := by omega
  have hp : (altWord a b (s + 2)).Sublist (altWord a b (2 * countAB a b w)) := by
    rw [hd]; exact altWord_sublist_add a b (s + 2) _
  exact hw a b hab (hp.trans (altWord_two_mul_countAB_sublist hab w))

/-- In a `2`-sparse word `w`, `countAB a a w = 0` for every symbol `a`. -/
theorem countAB_self_eq_zero_of_isAdjFree {α : Type*} [DecidableEq α] (a : α) :
    ∀ {w : List α}, IsAdjFree w → countAB a a w = 0
  | [], _ => rfl
  | [_], _ => rfl
  | x :: y :: xs, h => by
      cases h with
      | cons_cons hxy htl =>
          have hnot : ¬ (x = a ∧ y = a) := fun ⟨h1, h2⟩ => hxy (h1.trans h2.symm)
          simp [countAB, hnot, countAB_self_eq_zero_of_isAdjFree a htl]

/-- Exact transition-counting identity for any list `w : List (Fin n)`:
`w.length ≤ 1 + ∑ a : Fin n, ∑ b : Fin n, countAB a b w`. -/
theorem length_le_one_add_sum_countAB (n : Nat) : ∀ w : List (Fin n),
      w.length ≤ 1 + ∑ a : Fin n, ∑ b : Fin n, countAB a b w
  | [] => by simp
  | [_] => by simp
  | x :: y :: xs => by
      have ih := length_le_one_add_sum_countAB n (y :: xs)
      have hstep : (∑ a : Fin n, ∑ b : Fin n, countAB a b (x :: y :: xs)) =
            1 + ∑ a : Fin n, ∑ b : Fin n, countAB a b (y :: xs) := by
        simp only [countAB, Finset.sum_add_distrib]; congr 1; rw [Finset.sum_eq_single x]
        · rw [Finset.sum_eq_single y]
          · simp
          · intro b _ hby; simp [hby.symm]
          · intro hy; exact absurd (Finset.mem_univ y) hy
        · intro a _ hax; apply Finset.sum_eq_zero; intro b _; simp [hax.symm]
        · intro hx; exact absurd (Finset.mem_univ x) hx
      rw [hstep]; simp only [List.length_cons] at ih ⊢; omega

/-- Elementary polynomial finiteness bound on every `DS(n, s)` sequence over `Fin n`:
`w.length ≤ (s + 1) * n * n + 1`. -/
theorem ds_fin_length_bdd (s n : Nat) (w : List (Fin n)) (hw : IsDSSeq s w) :
    w.length ≤ (s + 1) * n * n + 1 := by
  have h1 := length_le_one_add_sum_countAB n w
  have hsum : (∑ a : Fin n, ∑ b : Fin n, countAB a b w) ≤ ∑ _a : Fin n, ∑ _b : Fin n, (s + 1) :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => by
      by_cases hab : a = b
      · subst hab; rw [countAB_self_eq_zero_of_isAdjFree a hw.1]; exact Nat.zero_le _
      · exact countAB_le_of_isAltFree hw.2 hab
  simp [Finset.sum_const, Fintype.card_fin] at hsum
  have : n * (n * (s + 1)) = (s + 1) * n * n := (by ring); omega

/-- Existence of a finite uniform length bound over all `DS(n, s)` sequences on `Fin n`. -/
theorem ds_exists_upper_bound (s n : Nat) : ∃ B : Nat, ∀ w : List (Fin n), IsDSSeq s w → w.length ≤ B :=
  ⟨(s + 1) * n * n + 1, ds_fin_length_bdd s n⟩

/-- Exact extremal Davenport–Schinzel length function `λ_s(n)` over `Fin n`, defined as the least
uniform upper bound over all valid `DS(n, s)` sequences. -/
noncomputable def dsLambda (s n : Nat) : Nat := by
  classical
  exact Nat.find (ds_exists_upper_bound s n)

/-- Every valid `DS(n, s)` sequence `w : List (Fin n)` satisfies `w.length ≤ dsLambda s n`. -/
theorem le_dsLambda_of_isDSSeq (s n : Nat) (w : List (Fin n)) (hw : IsDSSeq s w) :
    w.length ≤ dsLambda s n := by
  classical
  unfold dsLambda; exact Nat.find_spec (ds_exists_upper_bound s n) w hw

/-- Universal upper-bound characterization of `dsLambda s n ≤ B`. -/
theorem dsLambda_le_iff (s n B : Nat) :
    dsLambda s n ≤ B ↔ ∀ w : List (Fin n), IsDSSeq s w → w.length ≤ B := by
  classical
  constructor
  · intro hB w hw; exact Nat.le_trans (le_dsLambda_of_isDSSeq s n w hw) hB
  · intro hB; unfold dsLambda; exact Nat.find_min' (ds_exists_upper_bound s n) hB

/-- Attainment of `dsLambda s n` by an extremal `DS(n, s)` witness `w : List (Fin n)`. -/
theorem exists_dsLambda_witness (s n : Nat) :
    ∃ w : List (Fin n), IsDSSeq s w ∧ w.length = dsLambda s n := by
  classical
  cases hL : dsLambda s n with
  | zero => exact ⟨[], ⟨by simp [IsAdjFree], fun _ _ _ h => by cases h⟩, rfl⟩
  | succ k =>
      have hnot : ¬ (∀ w : List (Fin n), IsDSSeq s w → w.length ≤ k) := fun hk => by
        have := (dsLambda_le_iff s n k).mpr hk; omega
      rcases Classical.not_forall.mp hnot with ⟨w, hwnot⟩
      have hw : IsDSSeq s w := Classical.byContradiction fun hnds => hwnot fun hds => absurd hds hnds
      have hgt : ¬ (w.length ≤ k) := fun hle => hwnot fun _ => hle
      have hle : w.length ≤ k + 1 := hL ▸ le_dsLambda_of_isDSSeq s n w hw; exact ⟨w, hw, by omega⟩

/-- Exact evaluation helper for `dsLambda s n = L` from an upper bound and a matching witness. -/
theorem dsLambda_eq_of_bound_and_witness (s n L : Nat)
    (hub : ∀ w : List (Fin n), IsDSSeq s w → w.length ≤ L)
    (hwit : ∃ w : List (Fin n), IsDSSeq s w ∧ w.length = L) :
    dsLambda s n = L := by
  apply Nat.le_antisymm
  · exact (dsLambda_le_iff s n L).mpr hub
  · rcases hwit with ⟨w, hw, rfl⟩; exact le_dsLambda_of_isDSSeq s n w hw

/-- Monotonicity of `dsLambda s n` in the order `s`. -/
theorem dsLambda_mono_order {s₁ s₂ : Nat} (hs : s₁ ≤ s₂) (n : Nat) :
    dsLambda s₁ n ≤ dsLambda s₂ n := by
  rcases exists_dsLambda_witness s₁ n with ⟨w, hw, hlen⟩; rw [← hlen]
  exact le_dsLambda_of_isDSSeq s₂ n w (hw.mono hs)

/-- Exact evaluation `λ_1(n) = n` (`Davenport–Schinzel 1965`, `doi:10.2307/2373068`). -/
theorem dsLambda_one_eq (n : Nat) : dsLambda 1 n = n :=
  dsLambda_eq_of_bound_and_witness 1 n n (ds1_fin_length_le n)
    ⟨ds1Witness n, (ds1Witness_isDSSeq n).1, (ds1Witness_isDSSeq n).2⟩

/-- Exact evaluation `λ_2(n) = 2n - 1` for `n ≥ 1` and `0` at `n = 0`
(`Davenport–Schinzel 1965`, `doi:10.2307/2373068`). -/
theorem dsLambda_two_eq (n : Nat) : dsLambda 2 n = if n = 0 then 0 else 2 * n - 1 :=
  dsLambda_eq_of_bound_and_witness 2 n (if n = 0 then 0 else 2 * n - 1) (ds2_fin_length_le n)
    ⟨ds2Witness n, (ds2Witness_isDSSeq n).1, (ds2Witness_isDSSeq n).2⟩

/-- Kernel-checked `decide` witness certifying `λ_1(4) = 4`, `λ_2(4) = 7`, and concrete
super-`λ_2` order-3 witnesses of length `8 > 5` at `n = 3` and length `12 > 7` at `n = 4`. -/
theorem ds_small_order_decide_witnesses : let w1 : List (Fin 4) := [0, 1, 2, 3]
    let w2 : List (Fin 4) := [0, 1, 0, 2, 0, 3, 0]; let w3_3 : List (Fin 3) := [0, 1, 0, 2, 0, 2, 1, 2]
    let w3_4 : List (Fin 4) := [0, 1, 0, 2, 0, 3, 0, 3, 1, 3, 2, 3]
    isDSSeqFinB 4 1 w1 = true ∧ w1.length = 4 ∧
    isDSSeqFinB 4 2 w2 = true ∧ w2.length = 7 ∧
    isDSSeqFinB 3 3 w3_3 = true ∧ isDSSeqFinB 3 2 w3_3 = false ∧ w3_3.length = 8 ∧
    isDSSeqFinB 4 3 w3_4 = true ∧ isDSSeqFinB 4 2 w3_4 = false ∧ w3_4.length = 12 := by
  decide

/-! ## Section 3: Ackermann Table, Greedy `2n - 1` Decomposition, and `O(n α(n))` Upper Bound -/

/-- Zero-indexed multiplicative two-parameter Ackermann table (`Pettie 2015`, `doi:10.1145/2794075`,
Section 2): `ackP 0 j = 2^{j + 1}`, `ackP (i + 1) 0 = 2`, and
`ackP (i + 1) (j + 1) = w * ackP i (w - 1)` where `w = ackP (i + 1) j`. -/
def ackP : Nat → Nat → Nat
  | 0, j => 2 ^ (j + 1)
  | _ + 1, 0 => 2
  | i + 1, j + 1 =>
      let w := ackP (i + 1) j
      w * ackP i (w - 1)

/-- Row-zero equation `ackP 0 j = 2 ^ (j + 1)`. -/
@[simp] theorem ackP_zero (j : Nat) : ackP 0 j = 2 ^ (j + 1) := by simp [ackP]

/-- Column-zero equation `ackP (i + 1) 0 = 2`. -/
@[simp] theorem ackP_succ_zero (i : Nat) : ackP (i + 1) 0 = 2 := by simp [ackP]

/-- Recursive equation `ackP (i + 1) (j + 1) = ackP (i + 1) j * ackP i (ackP (i + 1) j - 1)`. -/
@[simp] theorem ackP_succ_succ (i j : Nat) :
    ackP (i + 1) (j + 1) = ackP (i + 1) j * ackP i (ackP (i + 1) j - 1) := by
  simp [ackP]

/-- Every entry of `ackP i j` is at least `2`. -/
theorem ackP_ge_two : ∀ i j : Nat, 2 ≤ ackP i j
  | 0, j => by simpa using Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ j + 1)
  | _ + 1, 0 => by simp
  | i + 1, j + 1 => by
      rw [ackP_succ_succ]
      exact Nat.le_trans (by decide : 2 ≤ 2 * 2) (Nat.mul_le_mul (ackP_ge_two (i + 1) j) (ackP_ge_two i _))

/-- Every entry `ackP 0 j` satisfies `j + 2 ≤ ackP 0 j`. -/
theorem add_two_le_ackP_zero : ∀ j : Nat, j + 2 ≤ ackP 0 j
  | 0 => by simp
  | j + 1 => by
      have ih := add_two_le_ackP_zero j; have : ackP 0 (j + 1) = 2 * ackP 0 j := by simp [Nat.pow_succ]; ring
      omega

/-- Column linear lower bound `j + 1 ≤ ackP i j` for all `i, j`. -/
theorem add_one_le_ackP : ∀ i j : Nat, j + 1 ≤ ackP i j
  | 0, j => by have := add_two_le_ackP_zero j; omega
  | _ + 1, 0 => by simp
  | i + 1, j + 1 => by
      have ih := add_one_le_ackP (i + 1) j; have hprev := ackP_ge_two i (ackP (i + 1) j - 1); rw [ackP_succ_succ]
      exact Nat.le_trans (by omega : j + 2 ≤ 2 * (j + 1)) (Nat.le_trans (Nat.mul_le_mul_left 2 ih)
        (by rw [Nat.mul_comm 2]; exact Nat.mul_le_mul_left _ hprev))

/-- Strict column monotonicity `ackP i j < ackP i (j + 1)`. -/
theorem ackP_lt_succ_right : ∀ i j : Nat, ackP i j < ackP i (j + 1)
  | 0, j => by
      have hpos : 0 < 2 ^ (j + 1) := Nat.pow_pos (by omega)
      have : ackP 0 (j + 1) = 2 * ackP 0 j := by simp [Nat.pow_succ]; ring
      simp only [ackP_zero] at this ⊢; omega
  | i + 1, j => by
      have hw := ackP_ge_two (i + 1) j; have hp := ackP_ge_two i (ackP (i + 1) j - 1); rw [ackP_succ_succ]
      exact Nat.lt_of_lt_of_le (by omega : ackP (i + 1) j < ackP (i + 1) j * 2) (Nat.mul_le_mul_left _ hp)

/-- Column monotonicity `j₁ ≤ j₂ → ackP i j₁ ≤ ackP i j₂`. -/
theorem ackP_mono_right (i : Nat) {j₁ j₂ : Nat} (hj : j₁ ≤ j₂) : ackP i j₁ ≤ ackP i j₂ := by
  have hd : j₂ = j₁ + (j₂ - j₁) := (by omega); rw [hd]; generalize j₂ - j₁ = d
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => exact Nat.le_trans ih (Nat.le_of_lt (ackP_lt_succ_right i (j₁ + d)))

/-- Row step monotonicity `ackP i j ≤ ackP (i + 1) j`. -/
theorem ackP_le_succ_left : ∀ i j : Nat, ackP i j ≤ ackP (i + 1) j
  | 0, 0 => by simp
  | _ + 1, 0 => by simp
  | 0, j + 1 => by
      have hcol := ackP_mono_right 0 (by have := add_one_le_ackP 1 j; omega : j ≤ ackP 1 j - 1)
      have h0 : ackP 0 (j + 1) = 2 * ackP 0 j := by simp [Nat.pow_succ]; ring
      rw [h0, ackP_succ_succ 0 j]; exact Nat.mul_le_mul (ackP_ge_two 1 j) hcol
  | i + 1, j + 1 => by
      have ih_w := ackP_le_succ_left (i + 1) j
      rw [ackP_succ_succ i j, ackP_succ_succ (i + 1) j]
      exact Nat.mul_le_mul ih_w (Nat.le_trans (ackP_le_succ_left i _) (ackP_mono_right (i + 1) (by omega)))

/-- Row monotonicity `i₁ ≤ i₂ → ackP i₁ j ≤ ackP i₂ j`. -/
theorem ackP_mono_left {i₁ i₂ : Nat} (hi : i₁ ≤ i₂) (j : Nat) : ackP i₁ j ≤ ackP i₂ j := by
  have hd : i₂ = i₁ + (i₂ - i₁) := (by omega); rw [hd]; generalize i₂ - i₁ = d
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => exact Nat.le_trans ih (ackP_le_succ_left (i₁ + d) j)

/-- Exact closed form `ackP i 1 = 2 ^ (i + 2)` in column `j = 1` (`a_{i+1, 2} = 2^{i+2}`). -/
theorem ackP_col_one : ∀ i : Nat, ackP i 1 = 2 ^ (i + 2)
  | 0 => by simp
  | i + 1 => by
      rw [ackP_succ_succ i 0, ackP_succ_zero]; change 2 * ackP i 1 = 2 ^ ((i + 2) + 1)
      rw [ackP_col_one i, Nat.pow_succ]; ring

/-- Diagonal column `j = 2` exponential lower bound `2 ^ (i + 2) ≤ ackP i 2`, ensuring
`n ≤ ackP n 2` for every `n : Nat`. -/
theorem pow_le_ackP_col_two (i : Nat) : 2 ^ (i + 2) ≤ ackP i 2 := by
  rw [← ackP_col_one i]; exact ackP_mono_right i (by omega)

/-- Existence of a finite row `i` with `n ≤ ackP i 2` for every `n : Nat`. -/
theorem exists_ackP_col_two_ge (n : Nat) : ∃ i : Nat, n ≤ ackP i 2 := by
  refine ⟨n, Nat.le_trans (Nat.le_of_lt ?_) (pow_le_ackP_col_two n)⟩
  induction n with | zero => decide | succ k ih => rw [Nat.pow_succ]; omega

/-- Computable single-parameter inverse Ackermann function `α(n) := min { i | n ≤ ackP i 2 } + 1`
(always `≥ 1`, non-decreasing, and satisfying `n ≤ ackP (invAck n - 1) 2`). -/
def invAck (n : Nat) : Nat :=
  Nat.find (exists_ackP_col_two_ge n) + 1

/-- `invAck n` is strictly positive (`1 ≤ invAck n`). -/
theorem invAck_pos (n : Nat) : 1 ≤ invAck n := by unfold invAck; omega

/-- Defining domination property `n ≤ ackP (invAck n - 1) 2`. -/
theorem le_ackP_invAck (n : Nat) : n ≤ ackP (invAck n - 1) 2 := by
  unfold invAck; simpa using Nat.find_spec (exists_ackP_col_two_ge n)

/-- Upper-bound characterization `invAck n ≤ i + 1 ↔ n ≤ ackP i 2`. -/
theorem invAck_le_succ_iff (n i : Nat) : invAck n ≤ i + 1 ↔ n ≤ ackP i 2 := by
  unfold invAck; constructor
  · intro h; have hfind : Nat.find (exists_ackP_col_two_ge n) ≤ i := by omega
    exact Nat.le_trans (Nat.find_spec (exists_ackP_col_two_ge n)) (ackP_mono_left hfind 2)
  · intro hi; have hfind : Nat.find (exists_ackP_col_two_ge n) ≤ i := Nat.find_min' (exists_ackP_col_two_ge n) hi
    omega

/-- Monotonicity of `invAck`: `n₁ ≤ n₂ → invAck n₁ ≤ invAck n₂`. -/
theorem invAck_mono {n₁ n₂ : Nat} (h : n₁ ≤ n₂) : invAck n₁ ≤ invAck n₂ := by
  have hspec := le_ackP_invAck n₂; have hpos := invAck_pos n₂
  have hle : invAck n₁ ≤ (invAck n₂ - 1) + 1 := (invAck_le_succ_iff n₁ (invAck n₂ - 1)).mpr (Nat.le_trans h hspec)
  omega

/-- Structural fuel-bounded uniform list chunker: splits `l` into at most `K` non-empty chunks of
width `W` whenever `l.length ≤ K * W`. -/
def chunkByFuel {α : Type*} : Nat → Nat → List α → List (List α)
  | 0, _, _ => []
  | _ + 1, _, [] => []
  | K + 1, W, x :: xs => (x :: xs).take W :: chunkByFuel K W ((x :: xs).drop W)

/-- `chunkByFuel K W l` reconstructs `l` under `.flatten` whenever `W ≥ 1` and `l.length ≤ K * W`. -/
theorem chunkByFuel_flatten {α : Type*} : ∀ (K W : Nat) (l : List α), 1 ≤ W → l.length ≤ K * W →
      (chunkByFuel K W l).flatten = l
  | 0, _, l, _, hlen => by
      simp only [Nat.zero_mul, Nat.le_zero, List.length_eq_zero_iff] at hlen; simp [hlen, chunkByFuel]
  | _ + 1, _, [], _, _ => rfl
  | K + 1, W, x :: xs, hW, hlen => by
      have hdrop : ((x :: xs).drop W).length ≤ K * W := by
        simp only [List.length_drop, List.length_cons] at hlen ⊢; have hmul : (K + 1) * W = K * W + W := by ring
        omega
      have ih := chunkByFuel_flatten K W ((x :: xs).drop W) hW hdrop; simp [chunkByFuel, ih, List.take_append_drop]

/-- `chunkByFuel K W l` produces at most `K` chunks. -/
theorem chunkByFuel_length_le {α : Type*} : ∀ (K W : Nat) (l : List α), (chunkByFuel K W l).length ≤ K
  | 0, _, _ => Nat.le_refl 0
  | _ + 1, _, [] => Nat.zero_le _
  | K + 1, W, x :: xs => by
      have ih := chunkByFuel_length_le K W ((x :: xs).drop W); simp only [chunkByFuel, List.length_cons]; omega

/-- Every chunk in `chunkByFuel K W l` is non-empty (`c ≠ []`) and has length at most `W`
when `1 ≤ W`. -/
theorem chunkByFuel_mem_spec {α : Type*} : ∀ (K W : Nat) (l : List α) (c : List α),
      1 ≤ W → c ∈ chunkByFuel K W l → c ≠ [] ∧ c.length ≤ W
  | 0, _, _, _, _, hmem => by simp [chunkByFuel] at hmem
  | _ + 1, _, [], _, _, hmem => by simp [chunkByFuel] at hmem
  | K + 1, W, x :: xs, c, hW, hmem => by
      simp only [chunkByFuel, List.mem_cons] at hmem; rcases hmem with rfl | htl
      · refine ⟨?_, List.length_take_le W (x :: xs)⟩
        cases W with
        | zero => omega
        | succ w' => simp
      · exact chunkByFuel_mem_spec K W ((x :: xs).drop W) c hW htl

/-- Exact non-last full-width inequality of `chunkByFuel`: when `l ≠ []`, `1 ≤ W`, and
`l.length ≤ K * W`, the chunk count `m̂ = (chunkByFuel K W l).length` satisfies
`1 ≤ m̂` and `W * (m̂ - 1) ≤ l.length - 1`. -/
theorem chunkByFuel_width_mul_pred_le {α : Type*} : ∀ (K W : Nat) (l : List α),
      1 ≤ W → l ≠ [] → l.length ≤ K * W →
      1 ≤ (chunkByFuel K W l).length ∧ W * ((chunkByFuel K W l).length - 1) ≤ l.length - 1
  | 0, _, _, _, hne, hlen => absurd (by simpa using hlen) hne
  | _ + 1, _, [], _, hne, _ => absurd rfl hne
  | K + 1, W, x :: xs, hW, _, hlen => by
      cases hrem : (x :: xs).drop W with
      | nil =>
          have hchunk : chunkByFuel (K + 1) W (x :: xs) = [(x :: xs).take W] := by
            simp only [chunkByFuel, hrem]; cases K <;> rfl
          rw [hchunk]; simp
      | cons y ys =>
          have hW_lt : W < (x :: xs).length := Classical.byContradiction fun hge =>
            List.cons_ne_nil y ys (hrem.symm.trans (List.drop_eq_nil_of_le (by omega)))
          have hd : (y :: ys).length = (x :: xs).length - W := hrem ▸ List.length_drop
          have hdrop_len : (y :: ys).length ≤ K * W := by
            have : (K + 1) * W = K * W + W := (by ring); omega
          obtain ⟨hpos, hmul_ih⟩ := chunkByFuel_width_mul_pred_le K W (y :: ys) hW (List.cons_ne_nil _ _) hdrop_len
          simp only [chunkByFuel, hrem, List.length_cons]
          refine ⟨by omega, ?_⟩
          rw [show (chunkByFuel K W (y :: ys)).length + 1 - 1 = ((chunkByFuel K W (y :: ys)).length - 1) + 1 by omega,
            Nat.mul_add, Nat.mul_one]
          simp only [List.length_cons] at hd hW_lt hmul_ih ⊢; omega

/-- Executable alternation-freedom checker over an explicit finite candidate alphabet `alph`. -/
def isAltFreeOnB {α : Type*} [DecidableEq α] (alph : List α) (r : Nat) (seg : List α) : Bool :=
  alph.all fun a =>
    alph.all fun b =>
      if a = b then true else !isSublistB (altWord a b (r + 2)) seg

/-- Soundness and completeness of `isAltFreeOnB alph r seg` whenever `seg ⊆ alph`. -/
theorem isAltFreeOnB_eq_true_iff {α : Type*} [DecidableEq α] {alph : List α} (r : Nat)
    {seg : List α} (hsub_alph : ∀ x ∈ seg, x ∈ alph) :
    isAltFreeOnB alph r seg = true ↔ IsAltFree r seg := by
  unfold isAltFreeOnB IsAltFree; simp only [List.all_eq_true]; constructor
  · intro h a b hab hsub
    have ha_in : a ∈ altWord a b (r + 2) := by
      cases r <;> simp [altWord]
    have hb_in : b ∈ altWord a b (r + 2) := by
      cases r <;> simp [altWord]
    have ha : a ∈ alph := hsub_alph a (hsub.subset ha_in); have hb : b ∈ alph := hsub_alph b (hsub.subset hb_in)
    have h1 := h a ha b hb; simp only [hab, ↓reduceIte, Bool.not_eq_true'] at h1
    have h2 : isSublistB (altWord a b (r + 2)) seg = true := (isSublistB_eq_true_iff _ _).mpr hsub; rw [h1] at h2
    exact Bool.false_ne_true h2
  · intro h a _ b _
    by_cases hab : a = b
    · simp [hab]
    · simp only [hab, ↓reduceIte, Bool.not_eq_true']; by_contra htr
      simp only [Bool.not_eq_false] at htr; exact h a b hab ((isSublistB_eq_true_iff _ _).mp htr)

/-- Left-to-right greedy accumulator partitioning a sequence into maximal order-`r` segments. -/
def greedySegAux {α : Type*} [DecidableEq α] (alph : List α) (r : Nat)
    (cur : List α) : List α → List (List α)
  | [] => if cur = [] then [] else [cur]
  | x :: xs =>
      if isAltFreeOnB alph r (cur ++ [x]) then
        greedySegAux alph r (cur ++ [x]) xs
      else
        cur :: greedySegAux alph r [x] xs

/-- Top-level greedy partition of `w` into maximal order-`r` contiguous segments. -/
def greedyAltSegments {α : Type*} [DecidableEq α] (r : Nat) (w : List α) : List (List α) :=
  greedySegAux w.dedup r [] w

/-- `greedySegAux` preserves the flattened sequence (`flatten = cur ++ rem`). -/
theorem greedySegAux_flatten {α : Type*} [DecidableEq α] (alph : List α) (r : Nat) :
    ∀ (rem cur : List α), (greedySegAux alph r cur rem).flatten = cur ++ rem
  | [], cur => by
      by_cases h : cur = [] <;> simp [greedySegAux, h]
  | x :: xs, cur => by
      simp only [greedySegAux]
      split_ifs
      · rw [greedySegAux_flatten alph r xs (cur ++ [x])]; simp [List.append_assoc]
      · simp [greedySegAux_flatten alph r xs [x]]

/-- Any singleton `[x]` is unconditionally `isAltFreeOnB alph r [x] = true`. -/
theorem isAltFreeOnB_singleton {α : Type*} [DecidableEq α] (alph : List α) (r : Nat) (x : α) :
    isAltFreeOnB alph r [x] = true := by
  unfold isAltFreeOnB; simp only [List.all_eq_true]; intro a _ b _
  by_cases hab : a = b
  · simp [hab]
  · simp only [hab, ↓reduceIte, Bool.not_eq_true']; by_contra htr
    simp only [Bool.not_eq_false] at htr; have hlen := ((isSublistB_eq_true_iff _ _).mp htr).length_le; simp at hlen

/-- Invariant of `greedySegAux` when `cur ≠ []` and `isAltFreeOnB alph r cur = true`:
every output segment is non-empty and satisfies `isAltFreeOnB`, the result is non-empty, and
every adjacent pair `s₁ :: s₂` fails `isAltFreeOnB` when extended by `s₂.head`. -/
theorem greedySegAux_spec {α : Type*} [DecidableEq α] (alph : List α) (r : Nat) : ∀ (rem cur : List α),
      cur ≠ [] → isAltFreeOnB alph r cur = true →
      let out := greedySegAux alph r cur rem
      out ≠ [] ∧ (∀ seg ∈ out, seg ≠ [] ∧ isAltFreeOnB alph r seg = true) ∧
      out.IsChain (fun s₁ s₂ => ∀ x tl, s₂ = x :: tl → isAltFreeOnB alph r (s₁ ++ [x]) = false)
  | [], cur, hne, hcur => by simp [greedySegAux, hne, hcur]
  | x :: xs, cur, hne, hcur => by
      simp only [greedySegAux]; by_cases hok : isAltFreeOnB alph r (cur ++ [x]) = true
      · simp only [hok, ↓reduceIte]; exact greedySegAux_spec alph r xs (cur ++ [x]) (by simp) hok
      · have hfalse : isAltFreeOnB alph r (cur ++ [x]) = false := Bool.eq_false_iff.mpr hok
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        obtain ⟨hout_ne, hall, hchain⟩ := greedySegAux_spec alph r xs [x] (List.cons_ne_nil x [])
          (isAltFreeOnB_singleton alph r x)
        refine ⟨List.cons_ne_nil _ _, fun _ hm => (List.mem_cons.mp hm).elim (fun h => h ▸ ⟨hne, hcur⟩) (hall _), ?_⟩
        cases htl_eq : greedySegAux alph r [x] xs with
        | nil => exact absurd htl_eq hout_ne
        | cons s₂ rest =>
            rw [htl_eq] at hchain; refine List.IsChain.cons_cons (fun y tl hs₂ => ?_) hchain
            have hflat := greedySegAux_flatten alph r xs [x]; rw [htl_eq, hs₂] at hflat
            simp only [List.flatten_cons, List.cons_append] at hflat
            exact (List.cons.inj hflat).1 ▸ hfalse

/-- If `u.Sublist (l ++ [x])` and `¬ u.Sublist l`, then `u` is non-empty and splits as
`u = u' ++ [x]` with `u'.Sublist l`. -/
theorem sublist_snoc_of_not_sublist {α : Type*} {u l : List α} {x : α}
    (hsub : u.Sublist (l ++ [x])) (hnot : ¬ u.Sublist l) :
    ∃ u' : List α, u = u' ++ [x] ∧ u'.Sublist l := by
  rcases List.sublist_append_iff.mp hsub with ⟨u₁, u₂, hu_eq, hu₁, hu₂⟩
  cases u₂ with
  | nil =>
      rw [List.append_nil] at hu_eq; rw [← hu_eq] at hu₁; exact absurd hu₁ hnot
  | cons y ys =>
      have hlen : (y :: ys).length ≤ 1 := hu₂.length_le
      have hys : ys = [] := by
        cases ys with
        | nil => rfl
        | cons _ _ => simp at hlen
      subst hys; have hyx : y = x := by have hm := hu₂.subset List.mem_cons_self; simpa using hm
      subst hyx; exact ⟨u₁, hu_eq, hu₁⟩

/-- **Sharir / Hart–Sharir / Pettie Greedy Segment Bound (`Pettie 2015`, Lemma 3.1(2)):**
For any order `s ≥ 3` and any non-empty `IsAltFree s` sequence `w` over a finite alphabet `S`
(`w.toFinset ⊆ S`), `greedyAltSegments (s - 2) w` partitions `w` into `m ≤ 2 * S.card - 1`
non-empty contiguous segments, each of which is `IsAltFree (s - 2)`. -/
theorem greedyAltSegments_spec_and_bound {α : Type*} [DecidableEq α] {s : Nat} (hs : 3 ≤ s)
    {w : List α} {S : Finset α} (hw_alt : IsAltFree s w) (hS : w.toFinset ⊆ S) (hne : w ≠ []) :
    let segs := greedyAltSegments (s - 2) w
    segs ≠ [] ∧ segs.flatten = w ∧ (∀ seg ∈ segs, seg ≠ [] ∧ IsAltFree (s - 2) seg) ∧
    segs.length ≤ 2 * S.card - 1 := by
  cases hw_eq : w with
  | nil => exact absurd hw_eq hne
  | cons x₀ xs₀ =>
      rw [← hw_eq]; let segs := greedyAltSegments (s - 2) w
      have hsegs_def : segs = greedySegAux w.dedup (s - 2) [x₀] xs₀ := by
        simp [segs, greedyAltSegments, hw_eq, greedySegAux, isAltFreeOnB_singleton]
      have hflat : segs.flatten = w := by rw [hsegs_def, greedySegAux_flatten, hw_eq]; rfl
      obtain ⟨hout_ne, hall_b, hchain⟩ := greedySegAux_spec w.dedup (s - 2) xs₀ [x₀] (List.cons_ne_nil _ _)
          (isAltFreeOnB_singleton _ _ _)
      rw [← hsegs_def] at hout_ne hall_b hchain
      have hall_prop : ∀ seg ∈ segs, seg ≠ [] ∧ IsAltFree (s - 2) seg := by
        intro seg hmem; obtain ⟨hseg_ne, hseg_b⟩ := hall_b seg hmem
        have hsub_w : seg.Sublist w := by
          rw [← hflat]; rcases List.mem_iff_append.mp hmem with ⟨l₁, l₂, hl⟩
          rw [hl, List.flatten_append, List.flatten_cons]
          exact (List.sublist_append_left seg _).trans (List.sublist_append_right _ _)
        exact ⟨hseg_ne, (isAltFreeOnB_eq_true_iff (s - 2) fun z hz => List.mem_dedup.mpr (hsub_w.subset hz)).mp hseg_b⟩
      refine ⟨hout_ne, hflat, hall_prop, ?_⟩; change segs.length ≤ 2 * S.card - 1
      have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨x₀, hS (List.mem_toFinset.mpr (hw_eq ▸ List.mem_cons_self))⟩
      by_cases hm1 : segs.length ≤ 1
      · omega
      · have hm_ge2 : 2 ≤ segs.length := (by omega); let m := segs.length; change m ≤ 2 * S.card - 1
        let pref : Fin m → List α := fun i => (segs.take i.val).flatten
        let suff : Fin m → List α := fun i => (segs.drop (i.val + 1)).flatten
        have hsplit_i : ∀ i : Fin m, w = pref i ++ segs[i.val] ++ suff i := fun i => by
          have h3 : segs = segs.take i.val ++ (segs[i.val] :: segs.drop (i.val + 1)) := by
            rw [← List.drop_eq_getElem_cons i.isLt]; exact (List.take_append_drop i.val segs).symm
          have h4 := congrArg List.flatten h3
          simp only [List.flatten_append, List.flatten_cons] at h4
          exact hflat.symm.trans (by simpa [pref, suff, List.append_assoc] using h4)
        let firstSet : Fin m → Finset α := fun i => S.filter (fun c => c ∈ segs[i.val] ∧ c ∉ pref i)
        let lastSet : Fin m → Finset α := fun i => S.filter (fun c => c ∈ segs[i.val] ∧ c ∉ suff i)
        have hsum_first : (∑ i : Fin m, (firstSet i).card) ≤ S.card := by
          have hin_take : ∀ {i j : Fin m}, i.val < j.val → ∀ {c : α}, c ∈ segs[i.val] → c ∈ pref j := by
            intro i j hlt c hci
            have hget : (segs.take j.val)[i.val]'(by rw [List.length_take_of_le (Nat.le_of_lt j.isLt)]; exact hlt) =
                segs[i.val] := List.getElem_take
            exact List.mem_flatten.mpr ⟨segs[i.val], hget ▸ List.getElem_mem _, hci⟩
          have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m))) firstSet := fun i _ j _ hij =>
            Finset.disjoint_left.mpr fun c hci hcj => by
              simp only [firstSet, Finset.mem_filter] at hci hcj
              rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
              · exact hcj.2.2 (hin_take hlt hci.2.1)
              · exact hci.2.2 (hin_take hgt hcj.2.1)
          rw [← Finset.card_biUnion hdisj]
          exact Finset.card_le_card fun c hc => by
            rcases Finset.mem_biUnion.mp hc with ⟨i, _, hci⟩; exact (Finset.mem_filter.mp hci).1
        have hsum_last : (∑ i : Fin m, (lastSet i).card) ≤ S.card := by
          have hin_drop : ∀ {i j : Fin m}, i.val < j.val → ∀ {c : α}, c ∈ segs[j.val] → c ∈ suff i := by
            intro i j hlt c hcj
            have hk : j.val - (i.val + 1) < (segs.drop (i.val + 1)).length := by simp only [List.length_drop]; omega
            have hget : (segs.drop (i.val + 1))[j.val - (i.val + 1)]'hk = segs[j.val] := by
              rw [List.getElem_drop]; congr 1; omega
            exact List.mem_flatten.mpr ⟨segs[j.val], hget ▸ List.getElem_mem _, hcj⟩
          have hdisj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m))) lastSet := fun i _ j _ hij =>
            Finset.disjoint_left.mpr fun c hci hcj => by
              simp only [lastSet, Finset.mem_filter] at hci hcj
              rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
              · exact hci.2.2 (hin_drop hlt hcj.2.1)
              · exact hcj.2.2 (hin_drop hgt hci.2.1)
          rw [← Finset.card_biUnion hdisj]
          exact Finset.card_le_card fun c hc => by
            rcases Finset.mem_biUnion.mp hc with ⟨i, _, hci⟩; exact (Finset.mem_filter.mp hci).1
        have hstep_fail : ∀ (i : Fin m) (hi : i.val + 1 < m),
            ∃ x rest, suff i = x :: rest ∧ ¬ IsAltFree (s - 2) (segs[i.val] ++ [x]) := by
          intro i hi; cases hnext : segs[i.val + 1] with
          | nil => exact absurd hnext (hall_prop segs[i.val + 1] (List.getElem_mem hi)).1
          | cons x tl =>
              have hsuff_eq : suff i = x :: (tl ++ (segs.drop (i.val + 2)).flatten) := by
                simp [suff, List.drop_eq_getElem_cons hi, hnext]
              have hfalse := (List.isChain_iff_getElem.mp hchain i.val hi) x tl hnext
              have halph_ext : ∀ z ∈ segs[i.val] ++ [x], z ∈ w.dedup := fun z hz => by
                rw [List.mem_dedup, hsplit_i i, hsuff_eq]
                exact (List.mem_append.mp hz).elim (fun hz1 => List.mem_append_left _ (List.mem_append_right _ hz1))
                  fun h2 => by rcases List.mem_singleton.mp h2 with rfl
                               exact List.mem_append_right _ List.mem_cons_self
              exact ⟨x, tl ++ (segs.drop (i.val + 2)).flatten, hsuff_eq, fun halt_ok =>
                Bool.false_ne_true (hfalse ▸ (isAltFreeOnB_eq_true_iff (s - 2) halph_ext).mpr halt_ok)⟩
        let i0 : Fin m := ⟨0, by omega⟩
        have hbound_each : ∀ i : Fin m, (if i = i0 then 2 else 1) ≤ (firstSet i).card + (lastSet i).card := by
          intro i; by_cases hi_last : i.val + 1 < m
          · obtain ⟨x, rest, hsuff_eq, hnot_alt⟩ := hstep_fail i hi_last
            have hseg_alt := (hall_prop segs[i.val] (List.getElem_mem i.isLt)).2
            have hex_pair : ∃ a b : α, a ≠ b ∧ (altWord a b ((s - 2) + 2)).Sublist (segs[i.val] ++ [x]) := by
              classical
              exact Classical.byContradiction fun h => hnot_alt fun a b hab hsub => h ⟨a, b, hab, hsub⟩
            rcases hex_pair with ⟨a, b, hab, hsub_s⟩; have hs_eq : (s - 2) + 2 = s := (by omega); rw [hs_eq] at hsub_s
            obtain ⟨u', hu'_eq, hu'_sub⟩ := sublist_snoc_of_not_sublist hsub_s
              (fun hin => hseg_alt a b hab (hs_eq.symm ▸ hin))
            have hsnoc_s : altWord a b s = altWord a b (s - 1) ++ [if (s - 1) % 2 = 0 then a else b] := by
              conv_lhs => rw [(by omega : s = (s - 1) + 1)]
              exact altWord_snoc (s - 1) a b
            have heq_snoc := hu'_eq.symm.trans hsnoc_s
            have hx_eq : x = (if (s - 1) % 2 = 0 then a else b) := by simpa using List.append_inj_right' heq_snoc rfl
            rw [List.append_inj_left' heq_snoc rfl] at hu'_sub
            have h2_sub : (altWord a b 2).Sublist segs[i.val] :=
              ((show (altWord a b 2).Sublist (altWord a b (s - 1)) by
                rw [(by omega : s - 1 = 2 + (s - 3))]; exact altWord_sublist_add a b 2 (s - 3))).trans hu'_sub
            have ha_in_seg : a ∈ segs[i.val] := h2_sub.subset (by simp [altWord])
            have hb_in_seg : b ∈ segs[i.val] := h2_sub.subset (by simp [altWord])
            have ha_S : a ∈ S := hS (List.mem_toFinset.mpr ((hsplit_i i).symm ▸
              List.mem_append_left _ (List.mem_append_right _ ha_in_seg)))
            have hb_S : b ∈ S := hS (List.mem_toFinset.mpr ((hsplit_i i).symm ▸
              List.mem_append_left _ (List.mem_append_right _ hb_in_seg)))
            by_cases hi0 : i = i0
            · subst hi0; simp only [↓reduceIte]
              have hpair_sub : ({a, b} : Finset α) ⊆ firstSet i0 := fun z hz => by
                rcases Finset.mem_insert.mp hz with rfl | hz2
                · simp [firstSet, pref, i0, ha_S, ha_in_seg]
                · rcases Finset.mem_singleton.mp hz2 with rfl; simp [firstSet, pref, i0, hb_S, hb_in_seg]
              have hle_f : 2 ≤ (firstSet i0).card := (Finset.card_pair hab) ▸ Finset.card_le_card hpair_sub; omega
            · simp only [hi0, ↓reduceIte]; let y : α := if s % 2 = 0 then a else b
              have hy_in_seg : y ∈ segs[i.val] := by dsimp [y]; split_ifs <;> assumption
              have hy_S : y ∈ S := by dsimp [y]; split_ifs <;> assumption
              have hy_ne_x : y ≠ x := by
                rw [hx_eq]; dsimp [y]; by_cases hpar : s % 2 = 0
                · have hp1 : (s - 1) % 2 ≠ 0 := (by omega); simp [hpar, hp1, hab]
                · have hp1 : (s - 1) % 2 = 0 := (by omega); simp [hpar, hp1, hab.symm]
              have hor : b ∉ pref i ∨ y ∉ suff i := Classical.byContradiction fun hboth => by
                have hb_pref : b ∈ pref i := Classical.byContradiction fun h => hboth (Or.inl h)
                have hy_suff : y ∈ suff i := Classical.byContradiction fun h => hboth (Or.inr h)
                rw [hsuff_eq] at hy_suff
                have hcomb : ([b] ++ (altWord a b s ++ [y])).Sublist (pref i ++ ((segs[i.val] ++ [x]) ++ rest)) :=
                  List.Sublist.append (List.singleton_sublist.mpr hb_pref) (List.Sublist.append hsub_s
                    (List.singleton_sublist.mpr ((List.mem_cons.mp hy_suff).resolve_left hy_ne_x)))
                have hw_re : pref i ++ ((segs[i.val] ++ [x]) ++ rest) = w := by
                  have hw_i := hsplit_i i; rw [hsuff_eq] at hw_i
                  simp only [List.append_assoc, List.cons_append] at hw_i ⊢; exact hw_i.symm
                rw [hw_re, ← altWord_snoc s a b] at hcomb; exact hw_alt b a hab.symm hcomb
              rcases hor with hb_np | hy_ns
              · have : 1 ≤ (firstSet i).card :=
                  Finset.card_pos.mpr ⟨b, Finset.mem_filter.mpr ⟨hb_S, hb_in_seg, hb_np⟩⟩
                omega
              · have : 1 ≤ (lastSet i).card :=
                  Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨hy_S, hy_in_seg, hy_ns⟩⟩
                omega
          · have hi_ne0 : i ≠ i0 := fun hEq => by have : i.val = 0 := congrArg Fin.val hEq; omega
            simp only [hi_ne0, ↓reduceIte]
            cases hseg_eq : segs[i.val] with
            | nil => exact absurd hseg_eq (hall_prop segs[i.val] (List.getElem_mem i.isLt)).1
            | cons z zs =>
                have hz_in : z ∈ segs[i.val] := hseg_eq ▸ List.mem_cons_self
                have hz_S : z ∈ S := hS (List.mem_toFinset.mpr ((hsplit_i i).symm ▸
                  List.mem_append_left _ (List.mem_append_right _ hz_in)))
                have hsuff_nil : suff i = [] := by
                  simp [suff, List.drop_eq_nil_of_le (by omega : segs.length ≤ i.val + 1)]
                have : 1 ≤ (lastSet i).card :=
                  Finset.card_pos.mpr ⟨z, by simp [lastSet, hz_S, hz_in, hsuff_nil]⟩
                omega
        have hsum_low := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) fun i _ => hbound_each i
        have hsum_lhs : (∑ i : Fin m, (if i = i0 then 2 else 1)) = m + 1 := by
          rw [show (∑ i : Fin m, (if i = i0 then 2 else 1)) = ∑ i : Fin m, (1 + (if i = i0 then 1 else 0)) from
            Finset.sum_congr rfl fun i _ => by split_ifs <;> rfl, Finset.sum_add_distrib,
            Finset.sum_eq_single (f := fun i => if i = i0 then 1 else 0) i0 (fun _ _ hb => by simp [hb])
              (fun h => absurd (Finset.mem_univ i0) h)]
          simp [Finset.sum_const, Fintype.card_fin]
        rw [hsum_lhs, Finset.sum_add_distrib] at hsum_low; omega

/-- Deduplicating each block of `L` yields a sublist under `.flatten`. -/
theorem map_dedup_flatten_sublist {α : Type*} [DecidableEq α] :
    ∀ L : List (List α), (L.map List.dedup).flatten.Sublist L.flatten
  | [] => List.Sublist.refl []
  | seg :: rest => by
      simp only [List.map_cons, List.flatten_cons]
      exact List.Sublist.append (List.dedup_sublist seg) (map_dedup_flatten_sublist rest)

/-- Summing per-segment `seg.length ≤ γ * seg.toFinset.card` bounds `L.flatten.length` by
`γ * (L.map List.dedup).flatten.length`. -/
theorem flatten_length_le_mul_map_dedup {α : Type*} [DecidableEq α] (γ : Nat) : ∀ (L : List (List α)),
      (∀ seg ∈ L, seg.length ≤ γ * seg.toFinset.card) →
      L.flatten.length ≤ γ * (L.map List.dedup).flatten.length
  | [], _ => by simp
  | seg :: rest, hbd => by
      have h1 : seg.length ≤ γ * seg.toFinset.card := hbd seg List.mem_cons_self
      have hcard : seg.toFinset.card = seg.dedup.length := by
        have htf : seg.dedup.toFinset = seg.toFinset := by ext z; simp
        rw [← htf]; exact List.toFinset_card_of_nodup (List.nodup_dedup seg)
      rw [hcard] at h1
      have ih := flatten_length_le_mul_map_dedup γ rest
        (fun x hx => hbd x (List.mem_cons_of_mem seg hx))
      simp only [List.map_cons, List.flatten_cons, List.length_append, Nat.mul_add]; omega

/-- **Pettie Lemma 3.1(2) Blocked Reduction (`s ≥ 3`):**
For any `DS(*, s)` sequence `w` over `S` (`w ≠ []`, `3 ≤ s`), deduplicating each greedy order-`(s - 2)`
segment produces a `Nodup`-blocked sequence `B` with `B.length ≤ 2 * S.card - 1`,
`B.flatten.Sublist w` (hence `IsAltFree s B.flatten`), and if every `DS(*, s - 2)` segment `seg`
satisfies `seg.length ≤ γ * seg.toFinset.card`, then `w.length ≤ γ * B.flatten.length`. -/
theorem ds_greedy_blocked_reduction {α : Type*} [DecidableEq α] {s : Nat} (hs : 3 ≤ s)
    {w : List α} {S : Finset α} (hw : IsDSSeq s w) (hS : w.toFinset ⊆ S) (hne : w ≠ []) (γ : Nat)
    (hγ : ∀ seg : List α, IsDSSeq (s - 2) seg → seg.toFinset ⊆ S → seg.length ≤ γ * seg.toFinset.card) :
    ∃ B : List (List α), B ≠ [] ∧ IsNodupBlocked B ∧ IsAltFree s B.flatten ∧
      B.flatten.toFinset ⊆ S ∧ B.length ≤ 2 * S.card - 1 ∧ w.length ≤ γ * B.flatten.length := by
  obtain ⟨hsegs_ne, hflat, hall, hlen_le⟩ := greedyAltSegments_spec_and_bound hs hw.2 hS hne
  let segs := greedyAltSegments (s - 2) w; change segs.flatten = w at hflat; let B := segs.map List.dedup
  have hB_sub : B.flatten.Sublist w := hflat ▸ map_dedup_flatten_sublist segs
  refine ⟨B, fun h => hsegs_ne (List.map_eq_nil_iff.mp h),
    fun b hb => by rcases List.mem_map.mp hb with ⟨_, _, rfl⟩; exact List.nodup_dedup _,
    hw.2.sublist hB_sub, fun z hz => hS (List.mem_toFinset.mpr (hB_sub.subset (List.mem_toFinset.mp hz))),
    by simpa [B] using hlen_le, ?_⟩
  rw [← hflat]; refine flatten_length_le_mul_map_dedup γ segs fun seg hmem => ?_
  rcases List.mem_iff_append.mp hmem with ⟨l₁, l₂, hl⟩
  have hw_adj := hw.1; rw [← hflat, hl, List.flatten_append, List.flatten_cons] at hw_adj
  exact hγ seg ⟨IsAdjFree.of_append_left (v := l₂.flatten) (IsAdjFree.of_append_right (u := l₁.flatten) hw_adj),
    (hall seg hmem).2⟩ fun z hz =>
      hS (List.mem_toFinset.mpr (hflat ▸ List.mem_flatten.mpr ⟨seg, hmem, List.mem_toFinset.mp hz⟩))

/-- Exact `2 × 2` Boolean partition of any list's length under two predicates `P, N : α → Bool`. -/
theorem fourWayFilter_length {α : Type*} (P N : α → Bool) : ∀ l : List α,
      l.length = (l.filter fun x => !P x && !N x).length + (l.filter fun x => !P x && N x).length +
        (l.filter fun x => P x && !N x).length +
        (l.filter fun x => P x && N x).length
  | [] => rfl
  | x :: xs => by
      have ih := fourWayFilter_length P N xs
      cases hxP : P x <;> cases hxN : N x <;>
        · simp only [List.filter, hxP, hxN, Bool.not_true, Bool.not_false, Bool.and_self,
            Bool.false_and, Bool.and_false, List.length_cons]
          omega

/-- Flattening a blockwise `List.filter f` commutes with `.flatten`. -/
theorem map_filter_flatten {α : Type*} (f : α → Bool) :
    ∀ C : List (List α), (C.map (List.filter f)).flatten = C.flatten.filter f
  | [] => rfl
  | b :: bs => by simp only [List.map_cons, List.flatten_cons, List.filter_append, map_filter_flatten f bs]

/-- Boolean test whether `x` appears in some strictly earlier superblock `q₁ < q` of `G`. -/
def hasPrevSup {α : Type*} [DecidableEq α] (G : List (List (List α)))
    (q : Fin G.length) (x : α) : Bool :=
  decide (∃ q₁ : Fin G.length, q₁ < q ∧ x ∈ G[q₁.val].flatten)

/-- Boolean test whether `x` appears in some strictly later superblock `q₂ > q` of `G`. -/
def hasNextSup {α : Type*} [DecidableEq α] (G : List (List (List α)))
    (q : Fin G.length) (x : α) : Bool :=
  decide (∃ q₂ : Fin G.length, q < q₂ ∧ x ∈ G[q₂.val].flatten)

/-- Superblock `q` restricted to symbols local to `q` (`!hasPrevSup` and `!hasNextSup`). -/
def supLoc {α : Type*} [DecidableEq α] (G : List (List (List α)))
    (q : Fin G.length) : List (List α) :=
  G[q.val].map (List.filter fun x => !hasPrevSup G q x && !hasNextSup G q x)

/-- Superblock `q` restricted to global first occurrences (`!hasPrevSup` and `hasNextSup`). -/
def supFst {α : Type*} [DecidableEq α] (G : List (List (List α)))
    (q : Fin G.length) : List (List α) :=
  G[q.val].map (List.filter fun x => !hasPrevSup G q x && hasNextSup G q x)

/-- Superblock `q` restricted to global last occurrences (`hasPrevSup` and `!hasNextSup`). -/
def supLst {α : Type*} [DecidableEq α] (G : List (List (List α)))
    (q : Fin G.length) : List (List α) :=
  G[q.val].map (List.filter fun x => hasPrevSup G q x && !hasNextSup G q x)

/-- Superblock `q` restricted to global middle occurrences (`hasPrevSup` and `hasNextSup`). -/
def supMid {α : Type*} [DecidableEq α] (G : List (List (List α)))
    (q : Fin G.length) : List (List α) :=
  G[q.val].map (List.filter fun x => hasPrevSup G q x && hasNextSup G q x)

/-- Helper: if `u ∉ L` and `v ∉ R`, then `[u, v, u]` is not a sublist of `L ++ R`. -/
theorem not_aba_sublist_of_left_right {α : Type*} {u v : α} {L R : List α}
    (huL : u ∉ L) (hvR : v ∉ R) :
    ¬ [u, v, u].Sublist (L ++ R) := by
  intro hsub; rcases List.sublist_append_iff.mp hsub with ⟨l₁, l₂, heq, hl₁, hl₂⟩
  cases l₁ with
  | nil =>
      simp only [List.nil_append] at heq; rw [← heq] at hl₂
      exact hvR (hl₂.subset (List.mem_cons_of_mem u List.mem_cons_self))
  | cons z zs =>
      have hhd : z = u := by simp only [List.cons_append] at heq; exact (List.cons.inj heq).1.symm
      subst hhd; exact huL (hl₁.subset List.mem_cons_self)

/-- Two symbols separated across `L ++ R` (one absent from `L` and the other absent from `R`)
cannot form `[u, v, u]`. -/
theorem not_aba_sublist_of_separated {α : Type*} {u v : α} {L R : List α}
    (hsep : (v ∉ L ∧ u ∉ R) ∨ (u ∉ L ∧ v ∉ R)) :
    ¬ [u, v, u].Sublist (L ++ R) := by
  rcases hsep with ⟨hvL, huR⟩ | ⟨huL, hvR⟩
  · intro hsub; have hrev : [u, v, u].reverse.Sublist (L ++ R).reverse := List.reverse_sublist.mpr hsub
    simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      List.reverse_append] at hrev
    have huR' : u ∉ R.reverse := (by simpa using huR); have hvL' : v ∉ L.reverse := (by simpa using hvL)
    exact not_aba_sublist_of_left_right huR' hvL' hrev
  · exact not_aba_sublist_of_left_right huL hvR

/-- **Unique-Slice Alternation Localization Lemma:**
Suppose `H : Fin m → List α` assigns a word to each slice `q : Fin m`, and two symbols `u, v`
appear in at most one slice each (`∀ q, u ∈ H q → q = q_u` and `∀ q, v ∈ H q → q = q_v`).
If `(altWord u v k).Sublist ((List.finRange m).flatMap H)` with `3 ≤ k`, then `q_u = q_v` and
`(altWord u v k).Sublist (H q_u)`. -/
theorem unique_slice_altWord_sublist {α : Type*} [DecidableEq α] {m k : Nat} (hk : 3 ≤ k)
    (H : Fin m → List α) {u v : α} {q_u q_v : Fin m}
    (hu : ∀ q : Fin m, u ∈ H q → q = q_u)
    (hv : ∀ q : Fin m, v ∈ H q → q = q_v)
    (hsub : (altWord u v k).Sublist ((List.finRange m).flatMap H)) :
    q_u = q_v ∧ (altWord u v k).Sublist (H q_u) := by
  have h3 : [u, v, u].Sublist ((List.finRange m).flatMap H) :=
    ((show (altWord u v 3).Sublist (altWord u v k) by
      rw [(by omega : k = 3 + (k - 3))]; exact altWord_sublist_add u v 3 (k - 3))).trans hsub
  by_cases hq : q_u = q_v
  · subst hq; refine ⟨rfl, ?_⟩
    have hfilt_sub := hsub.filter (pairPred u v)
    have hmem_alt : ∀ (r : Nat) (a b z : α), z ∈ altWord a b r → z = a ∨ z = b := by
      intro r; induction r with
      | zero => intros _ _ _ h; simp [altWord] at h
      | succ r' ih => intros a b z h; rcases List.mem_cons.mp h with rfl | htl
                      · exact Or.inl rfl
                      · exact (ih b a z htl).symm
    have hfl : (altWord u v k).filter (pairPred u v) = altWord u v k :=
      List.filter_eq_self.mpr fun z hz => by simpa [pairPred] using hmem_alt k u v z hz
    rw [hfl] at hfilt_sub
    have hfilt_rhs : ((List.finRange m).flatMap H).filter (pairPred u v) = (H q_u).filter (pairPred u v) := by
      have hmap : ((List.finRange m).flatMap H).filter (pairPred u v) =
          ((List.finRange m).map fun q => (H q).filter (pairPred u v)).flatten := by
        rw [List.flatMap_def, ← map_filter_flatten, List.map_map]; rfl
      have hsplit_fr : List.finRange m =
          (List.finRange m).take q_u.val ++ q_u :: (List.finRange m).drop (q_u.val + 1) := by
        have hlen : q_u.val < (List.finRange m).length := by simp [q_u.isLt]
        have h2 := List.drop_eq_getElem_cons hlen
        rw [show (List.finRange m)[q_u.val]'hlen = q_u by simp] at h2
        rw [← h2]; exact (List.take_append_drop q_u.val _).symm
      have hzero : ∀ l : List (Fin m), q_u ∉ l → (l.map fun q => (H q).filter (pairPred u v)).flatten = [] := by
        intro l; induction l with
        | nil => intro _; rfl
        | cons q qs ih =>
            intro hnot; have hq_ne : q ≠ q_u := fun h => hnot (h ▸ List.mem_cons_self)
            have hnil : (H q).filter (pairPred u v) = [] := List.filter_eq_nil_iff.mpr fun z hz => by
              simp only [pairPred, decide_eq_true_eq, not_or]
              exact ⟨fun h => hq_ne (hu q (h ▸ hz)), fun h => hq_ne (hv q (h ▸ hz))⟩
            simp [hnil, ih fun hm => hnot (List.mem_cons_of_mem q hm)]
      have hnd := List.nodup_finRange m; rw [hsplit_fr] at hnd
      have hna := List.nodup_append.mp hnd
      rw [hmap]; conv_lhs => rw [hsplit_fr]
      simp only [List.map_append, List.map_cons, List.flatten_append, List.flatten_cons,
        hzero _ (fun hm => hna.2.2 q_u hm q_u List.mem_cons_self rfl),
        hzero _ (List.nodup_cons.mp hna.2.1).1, List.nil_append, List.append_nil]
    rw [hfilt_rhs] at hfilt_sub; exact hfilt_sub.trans List.filter_sublist
  · exfalso; let cut := max q_u.val q_v.val
    have hsplit : (List.finRange m).flatMap H =
        ((List.finRange m).take cut).flatMap H ++ ((List.finRange m).drop cut).flatMap H := by
      conv_lhs => rw [← List.take_append_drop cut (List.finRange m), List.flatMap_append]
    rw [hsplit] at h3
    have hnt : ∀ (z : α) (q_z : Fin m), (∀ q, z ∈ H q → q = q_z) → cut ≤ q_z.val →
        z ∉ ((List.finRange m).take cut).flatMap H := by
      intro z q_z hz hle hmem; rcases List.mem_flatMap.mp hmem with ⟨q, hq_m, hzq⟩
      obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hq_m; rw [List.length_take] at hidx
      rw [List.getElem_take, List.getElem_finRange] at hget
      have : idx = q_z.val := congrArg Fin.val (hget.trans (hz q hzq)); omega
    have hnd : ∀ (z : α) (q_z : Fin m), (∀ q, z ∈ H q → q = q_z) → q_z.val < cut →
        z ∉ ((List.finRange m).drop cut).flatMap H := by
      intro z q_z hz hlt hmem; rcases List.mem_flatMap.mp hmem with ⟨q, hq_m, hzq⟩
      obtain ⟨idx, _, hget⟩ := List.getElem_of_mem hq_m; rw [List.getElem_drop, List.getElem_finRange] at hget
      have : cut + idx = q_z.val := congrArg Fin.val (hget.trans (hz q hzq)); omega
    rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hq) with hlt | hgt
    · exact not_aba_sublist_of_separated
        (Or.inl ⟨hnt v q_v hv (by omega), hnd u q_u hu (by omega)⟩) h3
    · exact not_aba_sublist_of_separated
        (Or.inr ⟨hnt u q_u hu (by omega), hnd v q_v hv (by omega)⟩) h3

/-- Mapping `i ↦ L[i.val]` across `List.finRange L.length` recovers `L`. -/
theorem map_getElem_finRange_eq {β : Type*} (L : List β) :
    (List.finRange L.length).map (fun i => L[i.val]) = L :=
  List.ext_getElem (by simp) (fun _ _ _ => by simp)

/-- Global alphabet of a superblock partition `G`: symbols of `S` appearing in at least two
distinct superblocks `q₁ < q₂`. -/
def supGlobSet {α : Type*} [DecidableEq α] (G : List (List (List α))) (S : Finset α) : Finset α :=
  S.filter fun x => ∃ q₁ q₂ : Fin G.length, q₁ < q₂ ∧ x ∈ G[q₁.val].flatten ∧ x ∈ G[q₂.val].flatten

/-- Local alphabet of superblock `q`: symbols of `S` appearing in `G[q]` and no other superblock. -/
def supLocSet {α : Type*} [DecidableEq α] (G : List (List (List α))) (S : Finset α)
    (q : Fin G.length) : Finset α :=
  S.filter fun x => x ∈ G[q.val].flatten ∧ (!hasPrevSup G q x && !hasNextSup G q x) = true

/-- Concatenated `m`-block sequence of global first occurrences across all superblocks. -/
def supFstBlocks {α : Type*} [DecidableEq α] (G : List (List (List α))) : List (List α) :=
  (List.finRange G.length).flatMap (supFst G)

/-- Concatenated `m`-block sequence of global last occurrences across all superblocks. -/
def supLstBlocks {α : Type*} [DecidableEq α] (G : List (List (List α))) : List (List α) :=
  (List.finRange G.length).flatMap (supLst G)

/-- Contracted `m̂`-block sequence `Ŝ'` recording deduplicated global symbols per superblock. -/
def supHatBlocks {α : Type*} [DecidableEq α] (G : List (List (List α)))
    (S : Finset α) : List (List α) :=
  (List.finRange G.length).map fun q => (G[q.val].flatten.filter (· ∈ supGlobSet G S)).dedup

/-- Tagged alphabet of global middle occurrences `(q, x)` across all superblocks `q`. -/
def supMidTaggedSet {α : Type*} [DecidableEq α] (G : List (List (List α)))
    (S : Finset α) : Finset (Fin G.length × α) :=
  Finset.univ.biUnion fun q =>
    (S.filter fun x => x ∈ (supMid G q).flatten).map ⟨(q, ·), fun _ _ h => (Prod.mk.inj h).2⟩

/-- Tagged `m`-block sequence of global middle occurrences `(q, x)` across all superblocks `q`. -/
def supMidTaggedBlocks {α : Type*} [DecidableEq α] (G : List (List (List α))) : List (List (Fin G.length × α)) :=
  (List.finRange G.length).flatMap fun q => (supMid G q).map (List.map (q, ·))

/-- Three-way decomposition of `G.flatten.flatten` around superblock `q : Fin G.length`. -/
theorem superblock_three_way_split {α : Type*} (G : List (List (List α))) (q : Fin G.length) : G.flatten.flatten =
      (G.take q.val).flatten.flatten ++ G[q.val].flatten ++ (G.drop (q.val + 1)).flatten.flatten := by
  have h1 : G = G.take q.val ++ (G[q.val] :: G.drop (q.val + 1)) := by
    have ha := (List.take_append_drop q.val G).symm; have hb := List.drop_eq_getElem_cons q.isLt; rw [← hb]; exact ha
  conv_lhs => rw [h1]
  simp only [List.flatten_append, List.flatten_cons, List.append_assoc]

/-- If `q₁ < q`, then `G[q₁.val].flatten` is contained in `(G.take q.val).flatten.flatten`. -/
theorem mem_superblock_take_of_lt {α : Type*} (G : List (List (List α)))
    {q₁ q : Fin G.length} (hlt : q₁ < q) {x : α} (hx : x ∈ G[q₁.val].flatten) :
    x ∈ (G.take q.val).flatten.flatten := by
  have hmem_G : G[q₁.val] ∈ G.take q.val := by
    have hk : q₁.val < (G.take q.val).length := by rw [List.length_take_of_le (Nat.le_of_lt q.isLt)]; exact hlt
    have hget : (G.take q.val)[q₁.val]'hk = G[q₁.val] := List.getElem_take; exact hget ▸ List.getElem_mem _
  rcases List.mem_flatten.mp hx with ⟨b, hb, hxb⟩
  exact List.mem_flatten.mpr ⟨b, List.mem_flatten.mpr ⟨G[q₁.val], hmem_G, hb⟩, hxb⟩

/-- If `q < q₂`, then `G[q₂.val].flatten` is contained in `(G.drop (q.val + 1)).flatten.flatten`. -/
theorem mem_superblock_drop_of_gt {α : Type*} (G : List (List (List α)))
    {q q₂ : Fin G.length} (hgt : q < q₂) {x : α} (hx : x ∈ G[q₂.val].flatten) :
    x ∈ (G.drop (q.val + 1)).flatten.flatten := by
  have hmem_G : G[q₂.val] ∈ G.drop (q.val + 1) := by
    have hk : q₂.val - (q.val + 1) < (G.drop (q.val + 1)).length := by rw [List.length_drop]; omega
    have hget : (G.drop (q.val + 1))[q₂.val - (q.val + 1)]'hk = G[q₂.val] := by
      rw [List.getElem_drop]; congr 1; omega
    exact hget ▸ List.getElem_mem _
  rcases List.mem_flatten.mp hx with ⟨b, hb, hxb⟩
  exact List.mem_flatten.mpr ⟨b, List.mem_flatten.mpr ⟨G[q₂.val], hmem_G, hb⟩, hxb⟩

/-- Flattening a blockwise `List.map f` commutes with `.flatten`. -/
theorem map_map_flatten {α β : Type*} (f : α → β) :
    ∀ C : List (List α), (C.map (List.map f)).flatten = C.flatten.map f
  | [] => rfl
  | b :: bs => by simp only [List.map_cons, List.flatten_cons, List.map_append, map_map_flatten f bs]

/-- Flattening `L.flatMap H` equals `L.flatMap (fun q => (H q).flatten)`. -/
theorem flatMap_flatten_eq {ι β : Type*} (H : ι → List (List β)) :
    ∀ L : List ι, (L.flatMap H).flatten = L.flatMap (fun q => (H q).flatten)
  | [] => rfl
  | q :: qs => by simp [List.flatMap_cons, List.flatten_append, flatMap_flatten_eq H qs]

/-- Block-count preservation across `(List.finRange G.length).flatMap H`. -/
theorem flatMap_finRange_length_eq {α β : Type*} (G : List (List (List α)))
    (H : Fin G.length → List (List β))
    (hlen : ∀ q : Fin G.length, (H q).length = G[q.val].length) :
    ((List.finRange G.length).flatMap H).length = G.flatten.length := by
  rw [List.length_flatMap, List.length_flatten]; congr 1
  conv_rhs => rw [← map_getElem_finRange_eq G, List.map_map]
  apply List.map_congr_left; intro q _; exact hlen q

/-- **Klazar / Nivasch / Pettie Superblock Decomposition (`Pettie 2015`, Recurrence 3.3):**
Decomposes any `Nodup`-blocked `IsAltFree s` sequence `B = G.flatten` (`s ≥ 3`) across superblocks
`G` into local pieces `supLoc G q`, global-first `supFstBlocks G` (`IsAltFree (s - 1)`),
global-last `supLstBlocks G` (`IsAltFree (s - 1)`), contracted `supHatBlocks G S` (`IsAltFree s`),
and tagged global-middle `supMidTaggedBlocks G` (`IsAltFree (s - 2)`). -/
theorem pettie_nivasch_superblock_decomposition {α : Type*} [DecidableEq α] {s : Nat} (hs : 3 ≤ s)
    (G : List (List (List α))) (S : Finset α)
    (hB_nd : IsNodupBlocked G.flatten) (hB_alt : IsAltFree s G.flatten.flatten)
    (hB_S : G.flatten.flatten.toFinset ⊆ S) :
    G.flatten.flatten.length = (∑ q : Fin G.length, (supLoc G q).flatten.length) +
      (supFstBlocks G).flatten.length + (supLstBlocks G).flatten.length + (supMidTaggedBlocks G).flatten.length ∧
    (∀ q : Fin G.length, IsNodupBlocked (supLoc G q) ∧ IsAltFree s (supLoc G q).flatten ∧
      (supLoc G q).length = G[q.val].length ∧ (supLoc G q).flatten.toFinset ⊆ supLocSet G S q) ∧
    (supGlobSet G S).card + (∑ q : Fin G.length, (supLocSet G S q).card) ≤ S.card ∧
    (IsNodupBlocked (supFstBlocks G) ∧ IsAltFree (s - 1) (supFstBlocks G).flatten ∧
      (supFstBlocks G).length = G.flatten.length ∧ (supFstBlocks G).flatten.toFinset ⊆ supGlobSet G S) ∧
    (IsNodupBlocked (supLstBlocks G) ∧ IsAltFree (s - 1) (supLstBlocks G).flatten ∧
      (supLstBlocks G).length = G.flatten.length ∧ (supLstBlocks G).flatten.toFinset ⊆ supGlobSet G S) ∧
    (IsNodupBlocked (supHatBlocks G S) ∧ IsAltFree s (supHatBlocks G S).flatten ∧
      (supHatBlocks G S).length = G.length ∧ (supHatBlocks G S).flatten.toFinset ⊆ supGlobSet G S) ∧
    (IsNodupBlocked (supMidTaggedBlocks G) ∧ IsAltFree (s - 2) (supMidTaggedBlocks G).flatten ∧
      (supMidTaggedBlocks G).length = G.flatten.length ∧ (supMidTaggedBlocks G).flatten.toFinset ⊆ supMidTaggedSet G S ∧
      2 * (supGlobSet G S).card + (supMidTaggedSet G S).card ≤ (supHatBlocks G S).flatten.length) := by
  have hsum_finRange : ∀ f : Fin G.length → Nat, ((List.finRange G.length).map f).sum = ∑ q : Fin G.length, f q := by
    intro f; rw [← show (List.finRange G.length).toFinset = Finset.univ by ext q; simp,
      List.sum_toFinset f (List.nodup_finRange G.length)]
  have hG_mem : ∀ (q : Fin G.length) (b : List α), b ∈ G[q.val] → b ∈ G.flatten :=
    fun q b hb => List.mem_flatten.mpr ⟨G[q.val], List.getElem_mem q.isLt, hb⟩
  have hG_sym_S : ∀ (q : Fin G.length) (x : α), x ∈ G[q.val].flatten → x ∈ S := fun q x hx => by
    rcases List.mem_flatten.mp hx with ⟨b, hb, hxb⟩
    exact hB_S (List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨b, hG_mem q b hb, hxb⟩))
  have hlen_4way : G.flatten.flatten.length = (∑ q : Fin G.length, (supLoc G q).flatten.length) +
        (supFstBlocks G).flatten.length + (supLstBlocks G).flatten.length + (supMidTaggedBlocks G).flatten.length := by
    have htot : G.flatten.flatten.length = ∑ q : Fin G.length, G[q.val].flatten.length := by
      conv_lhs => rw [← map_getElem_finRange_eq G]
      rw [← List.flatMap_def, flatMap_flatten_eq, List.length_flatMap, hsum_finRange]
    have hmid_len : (supMidTaggedBlocks G).flatten.length = ∑ q : Fin G.length, (supMid G q).flatten.length := by
      unfold supMidTaggedBlocks; rw [flatMap_flatten_eq, List.length_flatMap, hsum_finRange]
      exact Finset.sum_congr rfl fun q _ => by rw [map_map_flatten, List.length_map]
    rw [htot, show (supFstBlocks G).flatten.length = ∑ q : Fin G.length, (supFst G q).flatten.length by
        unfold supFstBlocks; rw [flatMap_flatten_eq, List.length_flatMap, hsum_finRange],
      show (supLstBlocks G).flatten.length = ∑ q : Fin G.length, (supLst G q).flatten.length by
        unfold supLstBlocks; rw [flatMap_flatten_eq, List.length_flatMap, hsum_finRange], hmid_len]
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by
      simp only [supLoc, supFst, supLst, supMid, map_filter_flatten]
      exact fourWayFilter_length (hasPrevSup G q) (hasNextSup G q) G[q.val].flatten
  have hloc_all : ∀ q : Fin G.length, IsNodupBlocked (supLoc G q) ∧ IsAltFree s (supLoc G q).flatten ∧
      (supLoc G q).length = G[q.val].length ∧ (supLoc G q).flatten.toFinset ⊆ supLocSet G S q := fun q =>
    ⟨fun b' hb' => by rcases List.mem_map.mp hb' with ⟨b, hb, rfl⟩; exact (hB_nd b (hG_mem q b hb)).filter _,
     hB_alt.sublist ((show (supLoc G q).flatten.Sublist G[q.val].flatten by
       rw [supLoc, map_filter_flatten]; exact List.filter_sublist).trans (by
         rw [superblock_three_way_split G q]
         exact (List.sublist_append_right _ _).trans (List.sublist_append_left _ _))),
     by simp [supLoc], fun x hx => by
       rw [List.mem_toFinset, supLoc, map_filter_flatten, List.mem_filter] at hx
       exact Finset.mem_filter.mpr ⟨hG_sym_S q x hx.1, hx.1, hx.2⟩⟩
  have halph_card : (supGlobSet G S).card + (∑ q : Fin G.length, (supLocSet G S q).card) ≤ S.card := by
    have hdisj_loc : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin G.length))) (supLocSet G S) :=
      fun q₁ _ q₂ _ hne =>
      Finset.disjoint_left.mpr fun x hx₁ hx₂ => by
        simp only [supLocSet, Finset.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
          hasPrevSup, hasNextSup, decide_eq_false_iff_not, not_exists, not_and] at hx₁ hx₂
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · exact hx₁.2.2.2 q₂ hlt hx₂.2.1
        · exact hx₂.2.2.2 q₁ hgt hx₁.2.1
    rw [← Finset.card_biUnion hdisj_loc]
    have hdisj_gl : Disjoint (supGlobSet G S) (Finset.univ.biUnion (supLocSet G S)) :=
      Finset.disjoint_left.mpr fun x hxg hxl => by
        rcases Finset.mem_biUnion.mp hxl with ⟨q, _, hxq⟩; simp only [supGlobSet, Finset.mem_filter] at hxg
        simp only [supLocSet, Finset.mem_filter, Bool.and_eq_true, Bool.not_eq_true',
          hasPrevSup, hasNextSup, decide_eq_false_iff_not, not_exists, not_and] at hxq
        rcases hxg.2 with ⟨q₁, q₂, h12, hq1, hq2⟩
        by_cases hqq1 : q₁ < q
        · exact hxq.2.2.1 q₁ hqq1 hq1
        · exact hxq.2.2.2 q₂ (lt_of_le_of_lt (Fin.not_lt.mp hqq1) h12) hq2
    rw [← Finset.card_union_of_disjoint hdisj_gl]; refine Finset.card_le_card fun x hx => ?_
    rcases Finset.mem_union.mp hx with hg | hl
    · exact (Finset.mem_filter.mp hg).1
    · rcases Finset.mem_biUnion.mp hl with ⟨q, _, hxq⟩; exact (Finset.mem_filter.mp hxq).1
  have h2_in_alt : ∀ {k : Nat}, 2 ≤ k → ∀ a b : α, a ∈ altWord a b k ∧ b ∈ altWord a b k := fun {k} hk a b => by
    have h2 : (altWord a b 2).Sublist (altWord a b k) := by
      rw [(by omega : k = 2 + (k - 2))]; exact altWord_sublist_add a b 2 (k - 2)
    exact ⟨h2.subset (by simp [altWord]), h2.subset (by simp [altWord])⟩
  have hfst_nd : IsNodupBlocked (supFstBlocks G) := fun b' hb' => by
    rcases List.mem_flatMap.mp hb' with ⟨q, _, hbq⟩; rcases List.mem_map.mp hbq with ⟨b, hb, rfl⟩
    exact (hB_nd b (hG_mem q b hb)).filter _
  have hfst_S : (supFstBlocks G).flatten.toFinset ⊆ supGlobSet G S := fun x hx => by
    rw [List.mem_toFinset, supFstBlocks, flatMap_flatten_eq, List.mem_flatMap] at hx
    rcases hx with ⟨q, _, hxq⟩; rw [supFst, map_filter_flatten, List.mem_filter] at hxq
    rcases of_decide_eq_true ((Bool.and_eq_true _ _).mp hxq.2).2 with ⟨q₂, hqq2, hxq2⟩
    exact Finset.mem_filter.mpr ⟨hG_sym_S q x hxq.1, q, q₂, hqq2, hxq.1, hxq2⟩
  have hfst_alt : IsAltFree (s - 1) (supFstBlocks G).flatten := by
    have hfst_uniq : ∀ q₁ q₂ x, x ∈ (supFst G q₁).flatten → x ∈ (supFst G q₂).flatten → q₁ = q₂ := by
      intro q₁ q₂ x h1 h2; rw [supFst, map_filter_flatten, List.mem_filter] at h1 h2
      have np1 : hasPrevSup G q₁ x = false := by simpa using ((Bool.and_eq_true _ _).mp h1.2).1
      have np2 : hasPrevSup G q₂ x = false := by simpa using ((Bool.and_eq_true _ _).mp h2.2).1
      simp only [hasPrevSup, decide_eq_false_iff_not, not_exists, not_and] at np1 np2
      by_contra hne; rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact np2 q₁ hlt h1.1
      · exact np1 q₂ hgt h2.1
    intro a b hab hsub; rw [supFstBlocks, flatMap_flatten_eq, (by omega : (s - 1) + 2 = s + 1)] at hsub
    have hmem2 := h2_in_alt (by omega : 2 ≤ s + 1) a b
    rcases List.mem_flatMap.mp (hsub.subset hmem2.1) with ⟨q_a, _, ha_qa⟩
    rcases List.mem_flatMap.mp (hsub.subset hmem2.2) with ⟨q_b, _, hb_qb⟩
    obtain ⟨rfl, hsub_q⟩ := unique_slice_altWord_sublist (by omega) (fun q => (supFst G q).flatten)
      (fun q hq => hfst_uniq q q_a a hq ha_qa) (fun q hq => hfst_uniq q q_b b hq hb_qb) hsub
    let y : α := if (s + 1) % 2 = 0 then a else b
    have hy_in : y ∈ (supFst G q_a).flatten := by dsimp [y]; split_ifs <;> assumption
    rw [supFst, map_filter_flatten, List.mem_filter] at hy_in
    rcases of_decide_eq_true ((Bool.and_eq_true _ _).mp hy_in.2).2 with ⟨q₂, hgt, hy_q2⟩
    have hfull : (altWord a b (s + 1) ++ [y]).Sublist G.flatten.flatten := by
      rw [superblock_three_way_split G q_a]
      have hGq : (altWord a b (s + 1)).Sublist G[q_a.val].flatten := by
        rw [supFst, map_filter_flatten] at hsub_q; exact hsub_q.trans List.filter_sublist
      exact List.Sublist.append (hGq.trans (List.sublist_append_right _ _))
        (List.singleton_sublist.mpr (mem_superblock_drop_of_gt G hgt hy_q2))
    rw [← altWord_snoc (s + 1) a b] at hfull; exact hB_alt a b hab hfull
  have hlst_nd : IsNodupBlocked (supLstBlocks G) := fun b' hb' => by
    rcases List.mem_flatMap.mp hb' with ⟨q, _, hbq⟩; rcases List.mem_map.mp hbq with ⟨b, hb, rfl⟩
    exact (hB_nd b (hG_mem q b hb)).filter _
  have hlst_S : (supLstBlocks G).flatten.toFinset ⊆ supGlobSet G S := fun x hx => by
    rw [List.mem_toFinset, supLstBlocks, flatMap_flatten_eq, List.mem_flatMap] at hx
    rcases hx with ⟨q, _, hxq⟩; rw [supLst, map_filter_flatten, List.mem_filter] at hxq
    rcases of_decide_eq_true ((Bool.and_eq_true _ _).mp hxq.2).1 with ⟨q₁, hq1q, hxq1⟩
    exact Finset.mem_filter.mpr ⟨hG_sym_S q x hxq.1, q₁, q, hq1q, hxq1, hxq.1⟩
  have hlst_alt : IsAltFree (s - 1) (supLstBlocks G).flatten := by
    have hlst_uniq : ∀ q₁ q₂ x, x ∈ (supLst G q₁).flatten → x ∈ (supLst G q₂).flatten → q₁ = q₂ := by
      intro q₁ q₂ x h1 h2; rw [supLst, map_filter_flatten, List.mem_filter] at h1 h2
      have nn1 : hasNextSup G q₁ x = false := by simpa using ((Bool.and_eq_true _ _).mp h1.2).2
      have nn2 : hasNextSup G q₂ x = false := by simpa using ((Bool.and_eq_true _ _).mp h2.2).2
      simp only [hasNextSup, decide_eq_false_iff_not, not_exists, not_and] at nn1 nn2
      by_contra hne; rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact nn1 q₂ hlt h2.1
      · exact nn2 q₁ hgt h1.1
    intro a b hab hsub; rw [supLstBlocks, flatMap_flatten_eq, (by omega : (s - 1) + 2 = s + 1)] at hsub
    have hmem2 := h2_in_alt (by omega : 2 ≤ s + 1) a b
    rcases List.mem_flatMap.mp (hsub.subset hmem2.1) with ⟨q_a, _, ha_qa⟩
    rcases List.mem_flatMap.mp (hsub.subset hmem2.2) with ⟨q_b, _, hb_qb⟩
    obtain ⟨rfl, hsub_q⟩ := unique_slice_altWord_sublist (by omega) (fun q => (supLst G q).flatten)
      (fun q hq => hlst_uniq q q_a a hq ha_qa) (fun q hq => hlst_uniq q q_b b hq hb_qb) hsub
    rw [supLst, map_filter_flatten, List.mem_filter] at hb_qb
    rcases of_decide_eq_true ((Bool.and_eq_true _ _).mp hb_qb.2).1 with ⟨q₁, hlt, hb_q1⟩
    have hfull : ([b] ++ altWord a b (s + 1)).Sublist G.flatten.flatten := by
      rw [superblock_three_way_split G q_a, List.append_assoc]
      have hGq : (altWord a b (s + 1)).Sublist G[q_a.val].flatten := by
        rw [supLst, map_filter_flatten] at hsub_q; exact hsub_q.trans List.filter_sublist
      exact List.Sublist.append (List.singleton_sublist.mpr (mem_superblock_take_of_lt G hlt hb_q1))
        (hGq.trans (List.sublist_append_left _ _))
    exact hB_alt b a hab.symm hfull
  have hhat_sub : (supHatBlocks G S).flatten.Sublist G.flatten.flatten := by
    unfold supHatBlocks
    rw [show G.flatten.flatten = (List.finRange G.length).flatMap (fun q => G[q.val].flatten) by
      conv_lhs => rw [← map_getElem_finRange_eq G, ← List.flatMap_def]
      exact flatMap_flatten_eq _ _]
    clear hB_nd hB_alt hB_S; induction (List.finRange G.length) with
    | nil => exact List.Sublist.refl []
    | cons q qs ih =>
        simp only [List.map_cons, List.flatten_cons, List.flatMap_cons]
        exact List.Sublist.append ((List.dedup_sublist _).trans List.filter_sublist) ih
  have hhat_S : (supHatBlocks G S).flatten.toFinset ⊆ supGlobSet G S := fun x hx => by
    rcases List.mem_flatten.mp (List.mem_toFinset.mp hx) with ⟨b, hb, hxb⟩
    rcases List.mem_map.mp hb with ⟨q, _, rfl⟩; exact of_decide_eq_true (List.mem_filter.mp (List.mem_dedup.mp hxb)).2
  have hmid_nd : IsNodupBlocked (supMidTaggedBlocks G) := fun b' hb' => by
    rcases List.mem_flatMap.mp hb' with ⟨q, _, hbq⟩; rcases List.mem_map.mp hbq with ⟨bm, hbm, rfl⟩
    rcases List.mem_map.mp hbm with ⟨b, hb, rfl⟩
    exact ((hB_nd b (hG_mem q b hb)).filter _).map (fun _ _ h => (Prod.mk.inj h).2)
  have hmid_S : (supMidTaggedBlocks G).flatten.toFinset ⊆ supMidTaggedSet G S := fun p hp => by
    rw [List.mem_toFinset, supMidTaggedBlocks, flatMap_flatten_eq, List.mem_flatMap] at hp
    rcases hp with ⟨q, _, hpq⟩; rw [map_map_flatten, List.mem_map] at hpq; rcases hpq with ⟨x, hx, rfl⟩
    have hx_in_Gq : x ∈ G[q.val].flatten := (List.mem_filter.mp (by rwa [supMid, map_filter_flatten] at hx)).1
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_univ q,
      Finset.mem_map.mpr ⟨x, Finset.mem_filter.mpr ⟨hG_sym_S q x hx_in_Gq, hx⟩, rfl⟩⟩
  have hmid_alt : IsAltFree (s - 2) (supMidTaggedBlocks G).flatten := by
    intro u v huv hsub; rw [supMidTaggedBlocks, flatMap_flatten_eq, (by omega : (s - 2) + 2 = s)] at hsub
    let H_tag : Fin G.length → List (Fin G.length × α) := fun q => ((supMid G q).map (List.map (q, ·))).flatten
    have hmap_fl : ∀ q, H_tag q = (supMid G q).flatten.map (q, ·) := fun q => map_map_flatten (q, ·) (supMid G q)
    have hunique_tag : ∀ (p : Fin G.length × α) q, p ∈ H_tag q → q = p.1 := fun p q hp => by
      rw [hmap_fl q, List.mem_map] at hp; rcases hp with ⟨_, _, rfl⟩; rfl
    obtain ⟨hq_eq, hsub_q⟩ := unique_slice_altWord_sublist hs H_tag (hunique_tag u) (hunique_tag v) hsub
    rcases u with ⟨q_u, a⟩; rcases v with ⟨q_v, b⟩; dsimp only at hq_eq hsub_q; subst hq_eq
    have hab : a ≠ b := fun h => huv (by simp [h]); rw [hmap_fl q_u] at hsub_q; have hsnd := hsub_q.map Prod.snd
    have hsnd_lhs : ∀ (r : Nat) (x₁ x₂ : α), (altWord (q_u, x₁) (q_u, x₂) r).map Prod.snd = altWord x₁ x₂ r := by
      intro r; induction r with | zero => intros; rfl | succ r' ih => intros x₁ x₂; simp [altWord, ih]
    rw [hsnd_lhs s a b, show ((supMid G q_u).flatten.map (q_u, ·)).map Prod.snd = (supMid G q_u).flatten by
      rw [List.map_map]; simp] at hsnd
    have h2 := h2_in_alt (by omega : 2 ≤ s) a b
    have ha_mid := hsnd.subset h2.1; have hb_mid := hsnd.subset h2.2
    rw [supMid, map_filter_flatten, List.mem_filter] at ha_mid hb_mid
    rcases of_decide_eq_true ((Bool.and_eq_true _ _).mp hb_mid.2).1 with ⟨q₁, hlt, hb_q1⟩
    let y : α := if s % 2 = 0 then a else b
    have hy_next : hasNextSup G q_u y = true := by
      dsimp [y]; split_ifs
      · exact ((Bool.and_eq_true _ _).mp ha_mid.2).2
      · exact ((Bool.and_eq_true _ _).mp hb_mid.2).2
    rcases of_decide_eq_true hy_next with ⟨q₂, hgt, hy_q2⟩
    have hfull : ([b] ++ (altWord a b s ++ [y])).Sublist G.flatten.flatten := by
      rw [superblock_three_way_split G q_u, List.append_assoc]
      exact List.Sublist.append (List.singleton_sublist.mpr (mem_superblock_take_of_lt G hlt hb_q1))
        (List.Sublist.append (by rw [supMid, map_filter_flatten] at hsnd; exact hsnd.trans List.filter_sublist)
          (List.singleton_sublist.mpr (mem_superblock_drop_of_gt G hgt hy_q2)))
    rw [← altWord_snoc s a b] at hfull; exact hB_alt b a hab.symm hfull
  have hmid_card : 2 * (supGlobSet G S).card + (supMidTaggedSet G S).card ≤ (supHatBlocks G S).flatten.length := by
    let A : Fin G.length → Finset α := fun q => (supGlobSet G S).filter fun x => x ∈ G[q.val].flatten
    let F_set : Fin G.length → Finset α := fun q => (A q).filter fun x => (!hasPrevSup G q x) = true
    let L_set : Fin G.length → Finset α := fun q => (A q).filter fun x => (hasPrevSup G q x && !hasNextSup G q x) = true
    let M_set : Fin G.length → Finset α := fun q => (A q).filter fun x => (hasPrevSup G q x && hasNextSup G q x) = true
    have hhat_len : (supHatBlocks G S).flatten.length = ∑ q : Fin G.length, (A q).card := by
      unfold supHatBlocks; rw [← List.flatMap_def, List.length_flatMap, hsum_finRange]
      exact Finset.sum_congr rfl fun q _ => by
        rw [← List.toFinset_card_of_nodup (List.nodup_dedup _)]; congr 1; ext x
        simp only [A, Finset.mem_filter, List.mem_toFinset, List.mem_dedup, List.mem_filter,
          decide_eq_true_eq, And.comm]
    have hFLM_le : ∀ q, (F_set q).card + (L_set q).card + (M_set q).card ≤ (A q).card := fun q => by
      have hd1 : Disjoint (F_set q) (L_set q) := Finset.disjoint_left.mpr fun x h1 h2 => by
        simp only [F_set, L_set, Finset.mem_filter] at h1 h2; cases h : hasPrevSup G q x <;> simp [h] at h1 h2
      have hd2 : Disjoint (F_set q ∪ L_set q) (M_set q) := Finset.disjoint_left.mpr fun x h12 h3 => by
        simp only [M_set, Finset.mem_filter] at h3; rcases Finset.mem_union.mp h12 with h1 | h2
        · simp only [F_set, Finset.mem_filter] at h1; cases h : hasPrevSup G q x <;> simp [h] at h1 h3
        · simp only [L_set, Finset.mem_filter] at h2; cases h : hasNextSup G q x <;> simp [h] at h2 h3
      rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2]
      refine Finset.card_le_card fun x hx => ?_
      rcases Finset.mem_union.mp hx with h12 | h3
      · rcases Finset.mem_union.mp h12 with h1 | h2 <;> exact (Finset.mem_filter.mp ‹_›).1
      · exact (Finset.mem_filter.mp h3).1
    have hF_cov : (supGlobSet G S).card ≤ ∑ q, (F_set q).card :=
      Nat.le_trans (Finset.card_le_card fun x hx => by
        have hex : ∃ k : Nat, ∃ _ : k < G.length, x ∈ G[k].flatten := by
          rcases (Finset.mem_filter.mp hx).2 with ⟨q₁, _, _, hq1, _⟩; exact ⟨q₁.val, q₁.isLt, hq1⟩
        classical
        obtain ⟨hk₀, hxk₀⟩ := Nat.find_spec hex
        refine Finset.mem_biUnion.mpr ⟨⟨Nat.find hex, hk₀⟩, Finset.mem_univ _, ?_⟩
        simp only [F_set, A, Finset.mem_filter, hx, true_and, Bool.not_eq_true',
          hasPrevSup, decide_eq_false_iff_not, not_exists, not_and]
        exact ⟨hxk₀, fun q' hlt hxq' => Nat.find_min hex hlt ⟨q'.isLt, hxq'⟩⟩) Finset.card_biUnion_le
    have hL_cov : (supGlobSet G S).card ≤ ∑ q, (L_set q).card :=
      Nat.le_trans (Finset.card_le_card fun x hx => by
        rcases (Finset.mem_filter.mp hx).2 with ⟨q₁, q₂, h12, hq1, hq2⟩
        let cand := (List.finRange G.length).filter fun q => decide (x ∈ G[q.val].flatten)
        have hcand_ne : cand ≠ [] := List.ne_nil_of_mem (a := q₂) (by
          simp only [cand, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]; exact hq2)
        obtain ⟨q_max, hqm_mem, hqm_ge⟩ := list_exists_max_nat Fin.val hcand_ne
        simp only [cand, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hqm_mem hqm_ge
        refine Finset.mem_biUnion.mpr ⟨q_max, Finset.mem_univ q_max, ?_⟩
        simp only [L_set, A, Finset.mem_filter, hx, hqm_mem, true_and, Bool.and_eq_true, Bool.not_eq_true',
          hasPrevSup, hasNextSup, decide_eq_true_eq, decide_eq_false_iff_not, not_exists, not_and]
        exact ⟨⟨q₁, lt_of_lt_of_le h12 (hqm_ge q₂ hq2), hq1⟩, fun q' hgt hxq' => by have := hqm_ge q' hxq'; omega⟩)
        Finset.card_biUnion_le
    have hM_cov : (supMidTaggedSet G S).card ≤ ∑ q, (M_set q).card :=
      Nat.le_trans Finset.card_biUnion_le (Finset.sum_le_sum fun q _ => by
        rw [Finset.card_map]; refine Finset.card_le_card fun x hx => ?_
        rcases Finset.mem_filter.mp hx with ⟨hxS, hx_mid⟩; rw [supMid, map_filter_flatten, List.mem_filter] at hx_mid
        have hp := ((Bool.and_eq_true _ _).mp hx_mid.2).1; have hn := ((Bool.and_eq_true _ _).mp hx_mid.2).2
        rcases of_decide_eq_true hp with ⟨q₁, hq1, hxq1⟩; rcases of_decide_eq_true hn with ⟨q₂, hq2, hxq2⟩
        have hxg : x ∈ supGlobSet G S := Finset.mem_filter.mpr ⟨hxS, q₁, q₂, lt_trans hq1 hq2, hxq1, hxq2⟩
        simp only [M_set, A, Finset.mem_filter, hxg, hx_mid.1, hp, hn, Bool.and_self, true_and])
    have hsum_FLM : (∑ q, (F_set q).card) + (∑ q, (L_set q).card) + (∑ q, (M_set q).card) ≤ ∑ q, (A q).card := by
      simp only [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun q _ => hFLM_le q
    rw [hhat_len]; omega
  exact ⟨hlen_4way, hloc_all, halph_card,
    ⟨hfst_nd, hfst_alt, flatMap_finRange_length_eq G _ (fun q => by simp [supFst]), hfst_S⟩,
    ⟨hlst_nd, hlst_alt, flatMap_finRange_length_eq G _ (fun q => by simp [supLst]), hlst_S⟩,
    ⟨fun b hb => by rcases List.mem_map.mp hb with ⟨_, _, rfl⟩; exact List.nodup_dedup _,
      hB_alt.sublist hhat_sub, by simp [supHatBlocks], hhat_S⟩,
    ⟨hmid_nd, hmid_alt, flatMap_finRange_length_eq G _ (fun q => by simp [supMid]), hmid_S, hmid_card⟩⟩

/-- Any `Nodup`-blocked sequence of at most `2` blocks over `S` has flattened length `≤ 2 * |S|`. -/
theorem ds_blocked_le_two_blocks {α : Type*} [DecidableEq α] {B : List (List α)} {S : Finset α}
    (hB : IsNodupBlocked B) (hS : B.flatten.toFinset ⊆ S) (h2 : B.length ≤ 2) :
    B.flatten.length ≤ 2 * S.card := by
  have hblk : ∀ b ∈ B, b.length ≤ S.card := fun b hb => by
    rw [← List.toFinset_card_of_nodup (hB b hb)]
    exact Finset.card_le_card fun x hx =>
      hS (List.mem_toFinset.mpr (List.mem_flatten.mpr ⟨b, hb, List.mem_toFinset.mp hx⟩))
  match B with
  | [] => simp
  | [b₁] => have := hblk b₁ List.mem_cons_self; simp; omega
  | [b₁, b₂] =>
      have := hblk b₁ List.mem_cons_self; have := hblk b₂ (List.mem_cons_of_mem b₁ List.mem_cons_self); simp; omega
  | _ :: _ :: _ :: _ => simp at h2

/-- Any list whose `.toFinset` is contained in `∅` is `[]`. -/
theorem eq_nil_of_toFinset_subset_empty {α : Type*} [DecidableEq α] {w : List α}
    (h : w.toFinset ⊆ ∅) : w = [] := by
  cases w with | nil => rfl | cons x _ => exact absurd (h (List.mem_toFinset.mpr List.mem_cons_self)) (by simp)

/-- **Pettie Lemma B.1 (`i = 0` Exponential Block-Count Base Bound for All Orders `s ≥ 2`):**
For any `s ≥ 2`, `j₀ ≥ 1`, and non-empty `Nodup`-blocked `IsAltFree s` sequence `B` over `S`
with `B.length ≤ 2 ^ j₀`, `B.flatten.length ≤ 2 ^ (s - 1) * S.card + j₀ ^ (s - 2) * (B.length - 1)`. -/
theorem ds_blocked_base_row_bound : ∀ (s : Nat), 2 ≤ s →
      ∀ (j₀ : Nat), 1 ≤ j₀ → ∀ {α : Type*} [DecidableEq α] (B : List (List α)) (S : Finset α),
          B ≠ [] → IsNodupBlocked B → IsAltFree s B.flatten →
          B.flatten.toFinset ⊆ S → B.length ≤ 2 ^ j₀ →
          B.flatten.length ≤ 2 ^ (s - 1) * S.card + j₀ ^ (s - 2) * (B.length - 1)
  | 0, hs, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | 1, hs, _, _, _, _, _, _, _, _, _, _, _ => by omega
  | 2, _, j₀, _, α, _, B, S, hBne, hB, halt, hS, _ => by
      by_cases hSne : S.Nonempty
      · have h := ds2_blocked_length_le_sharp hB halt hS hSne hBne
        have hpos : 1 ≤ B.length := List.length_pos_of_ne_nil hBne
        have hposS : 1 ≤ S.card := Finset.card_pos.mpr hSne; simp only [Nat.sub_self, Nat.pow_zero, Nat.one_mul]
        omega
      · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSne
        subst hSe; rw [eq_nil_of_toFinset_subset_empty hS]; simp
  | s' + 3, _, j₀, hj₀, α, _, B, S, hBne, hB, halt, hS, hlen => by
      induction j₀ generalizing B S with
      | zero => omega
      | succ j ih_j =>
          by_cases hj0 : j = 0
          · subst hj0
            have hle2 := ds_blocked_le_two_blocks hB hS (by simpa using hlen)
            have hpow : 2 ≤ 2 ^ (s' + 2) := by
              simpa using Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ s' + 2)
            have hmul := Nat.mul_le_mul_right S.card hpow; rw [(by omega : (s' + 3) - 1 = s' + 2)]; omega
          · have hj_ge1 : 1 ≤ j := by omega
            by_cases hhalf : B.length ≤ 2 ^ j
            · have hprev := ih_j hj_ge1 B S hBne hB halt hS hhalf
              have hpow_j := Nat.pow_le_pow_left (by omega : j ≤ j + 1) (s' + 1)
              rw [(by omega : (s' + 3) - 1 = s' + 2), (by omega : (s' + 3) - 2 = s' + 1)] at hprev ⊢
              exact Nat.le_trans hprev (Nat.add_le_add_left (Nat.mul_le_mul_right _ hpow_j) _)
            · let C₀ := B.take (2 ^ j); let C₁ := B.drop (2 ^ j); let G : List (List (List α)) := [C₀, C₁]
              have hG_fl : G.flatten = B := by simp [G, C₀, C₁, List.take_append_drop]
              have hC₀_len : C₀.length = 2 ^ j := List.length_take_of_le (by omega)
              have hC₁_len : C₁.length = B.length - 2 ^ j := List.length_drop
              have hpow_pos : 1 ≤ 2 ^ j := Nat.one_le_pow j 2 (by omega)
              have hC₁_le : C₁.length ≤ 2 ^ j := by
                have : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := (by rw [Nat.pow_succ]; ring); omega
              obtain ⟨hlen_4, hloc, halph, hfst, hlst, _, _⟩ :=
                pettie_nivasch_superblock_decomposition (s := s' + 3) (by omega) G S
                  (hG_fl.symm ▸ hB) (by simpa [hG_fl] using halt) (by simpa [hG_fl] using hS)
              let q0 : Fin G.length := ⟨0, by simp [G]⟩; let q1 : Fin G.length := ⟨1, by simp [G]⟩
              have hG_len : G.length = 2 := rfl
              have hmid_zero : (supMidTaggedBlocks G).flatten.length = 0 := by
                suffices h : (supMidTaggedBlocks G).flatten = [] by simp [h]
                rw [supMidTaggedBlocks, flatMap_flatten_eq, List.flatMap_eq_nil_iff]; intro q _
                rw [map_map_flatten, List.map_eq_nil_iff, supMid, map_filter_flatten, List.filter_eq_nil_iff]
                intro x _; simp only [Bool.and_eq_true, hasPrevSup, hasNextSup, decide_eq_true_eq, not_and]
                rintro ⟨qa, hqa, _⟩ ⟨qb, hqb, _⟩
                have : qa.val < q.val := hqa; have : q.val < qb.val := hqb; have := qb.isLt; omega
              have hfst_q0 : (supFstBlocks G).flatten = (supFst G q0).flatten := by
                unfold supFstBlocks; rw [flatMap_flatten_eq, (rfl : List.finRange G.length = [q0, q1])]
                have hq1_nil : (supFst G q1).flatten = [] := by
                  rw [supFst, map_filter_flatten, List.filter_eq_nil_iff]; intro x _
                  simp only [Bool.and_eq_true, hasNextSup, decide_eq_true_eq, not_and]
                  rintro _ ⟨qb, hqb, _⟩; have : 1 < qb.val := hqb; have := qb.isLt; omega
                change (supFst G q0).flatten ++ ((supFst G q1).flatten ++ []) = (supFst G q0).flatten; simp [hq1_nil]
              have hlst_q1 : (supLstBlocks G).flatten = (supLst G q1).flatten := by
                unfold supLstBlocks; rw [flatMap_flatten_eq, (rfl : List.finRange G.length = [q0, q1])]
                have hq0_nil : (supLst G q0).flatten = [] := by
                  rw [supLst, map_filter_flatten, List.filter_eq_nil_iff]; intro x _
                  simp only [Bool.and_eq_true, hasPrevSup, decide_eq_true_eq, not_and]
                  rintro ⟨qa, hqa, _⟩; have : qa.val < 0 := hqa; omega
                change (supLst G q0).flatten ++ ((supLst G q1).flatten ++ []) = (supLst G q1).flatten; simp [hq0_nil]
              have hb_loc0 := ih_j hj_ge1 (supLoc G q0) (supLocSet G S q0)
                (List.ne_nil_of_length_pos (by simp [supLoc, G, q0, hC₀_len]))
                (hloc q0).1 (hloc q0).2.1 (hloc q0).2.2.2 (by simp [supLoc, G, q0, hC₀_len])
              have hb_loc1 := ih_j hj_ge1 (supLoc G q1) (supLocSet G S q1)
                (List.ne_nil_of_length_pos (by simp [supLoc, G, q1, hC₁_len]; omega))
                (hloc q1).1 (hloc q1).2.1 (hloc q1).2.2.2 (by simp [supLoc, G, q1]; exact hC₁_le)
              have hb_fst := ds_blocked_base_row_bound (s' + 2) (by omega) j hj_ge1 (supFst G q0) (supGlobSet G S)
                (List.ne_nil_of_length_pos (by simp [supFst, G, q0, hC₀_len]))
                (fun b hb => hfst.1 b (List.mem_flatMap.mpr ⟨q0, by simp, hb⟩))
                (by simpa [hfst_q0] using hfst.2.1) (by simpa [hfst_q0] using hfst.2.2.2)
                (by simp [supFst, G, q0, hC₀_len])
              have hb_lst := ds_blocked_base_row_bound (s' + 2) (by omega) j hj_ge1 (supLst G q1) (supGlobSet G S)
                (List.ne_nil_of_length_pos (by simp [supLst, G, q1, hC₁_len]; omega))
                (fun b hb => hlst.1 b (List.mem_flatMap.mpr ⟨q1, by simp, hb⟩))
                (by simpa [hlst_q1] using hlst.2.1) (by simpa [hlst_q1] using hlst.2.2.2)
                (by simp [supLst, G, q1]; exact hC₁_le)
              have hsum_fin2 : ∀ f : Fin G.length → Nat, (∑ q : Fin G.length, f q) = f q0 + f q1 := fun f => by
                have hu : (Finset.univ : Finset (Fin G.length)) = {q0, q1} := by
                  ext ⟨k, hk⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Fin.mk.injEq,
                    q0, q1, true_iff]; omega
                rw [hu, Finset.sum_pair (by intro h; have := congrArg Fin.val h; simp [q0, q1] at this)]
              rw [hsum_fin2] at hlen_4 halph; rw [hG_fl, hfst_q0, hlst_q1, hmid_zero] at hlen_4
              rw [show (supLoc G q0).length = C₀.length by simp [supLoc, G, q0]] at hb_loc0
              rw [show (supLoc G q1).length = C₁.length by simp [supLoc, G, q1]] at hb_loc1
              rw [show (supFst G q0).length = C₀.length by simp [supFst, G, q0]] at hb_fst
              rw [show (supLst G q1).length = C₁.length by simp [supLst, G, q1]] at hb_lst
              rw [(by omega : (s' + 3) - 1 = s' + 2), (by omega : (s' + 3) - 2 = s' + 1)] at hb_loc0 hb_loc1 ⊢
              rw [(by omega : (s' + 2) - 1 = s' + 1), (by omega : (s' + 2) - 2 = s')] at hb_fst hb_lst
              have hpow_step : j ^ (s' + 1) + j ^ s' ≤ (j + 1) ^ (s' + 1) := by
                rw [(by rw [Nat.pow_succ]; ring : j ^ (s' + 1) + j ^ s' = j ^ s' * (j + 1)), Nat.pow_succ (j + 1) s']
                exact Nat.mul_le_mul_right (j + 1) (Nat.pow_le_pow_left (by omega) s')
              have hcomb_m := Nat.mul_le_mul hpow_step (by omega : (C₀.length - 1) + (C₁.length - 1) ≤ B.length - 1)
              have hcomb_n : 2 ^ (s' + 2) * ((supLocSet G S q0).card + (supLocSet G S q1).card) +
                  2 * (2 ^ (s' + 1) * (supGlobSet G S).card) ≤ 2 ^ (s' + 2) * S.card := by
                rw [(by rw [Nat.pow_succ]; ring :
                  2 ^ (s' + 2) * ((supLocSet G S q0).card + (supLocSet G S q1).card) +
                  2 * (2 ^ (s' + 1) * (supGlobSet G S).card) =
                  2 ^ (s' + 2) * ((supGlobSet G S).card + ((supLocSet G S q0).card + (supLocSet G S q1).card)))]
                exact Nat.mul_le_mul_left _ halph
              linarith

/-- Elementary distributivity `(∑ x ∈ s, k * f x) = k * ∑ x ∈ s, f x` on `Nat`. -/
theorem nat_sum_mul_left {ι : Type*} [DecidableEq ι] (s : Finset ι) (k : Nat) (f : ι → Nat) :
    (∑ x ∈ s, k * f x) = k * ∑ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, Nat.mul_add]

/-- Sum of `(G[q].length - 1)` across non-empty superblocks `G` (`G.length ≥ 1`) never exceeds
`G.flatten.length - 1`. -/
theorem sum_superblock_length_pred_le {β : Type*} (G : List (List β))
    (hpos : 1 ≤ G.length) (hne : ∀ q : Fin G.length, G[q.val] ≠ []) :
    (∑ q : Fin G.length, (G[q.val].length - 1)) ≤ G.flatten.length - 1 := by
  have hsum : (∑ q : Fin G.length, G[q.val].length) = G.flatten.length := by
    rw [List.length_flatten]
    conv_rhs => rw [← map_getElem_finRange_eq G, List.map_map]
    have hnd : (List.finRange G.length).Nodup := List.nodup_finRange G.length
    have htf : (List.finRange G.length).toFinset = Finset.univ := by ext q; simp
    rw [← htf, List.sum_toFinset _ hnd]; rfl
  have h1 : (∑ q : Fin G.length, (G[q.val].length - 1)) +
      (∑ _q : Fin G.length, 1) = ∑ q : Fin G.length, G[q.val].length := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl
    intro q _; have := List.length_pos_of_ne_nil (hne q); omega
  simp [Finset.sum_const, Fintype.card_fin] at h1; omega

/-- **Klazar (1999) / Hart–Sharir (1986) / Pettie Lemma B.2 (`s = 3` Blocked Upper Bound):**
For any `c ≥ 1`, any `(i, j)`, and any non-empty `Nodup`-blocked `IsAltFree 3` sequence `B` over
`S` with `B.length ≤ (ackP i j) ^ c`,
`B.flatten.length ≤ (2 * i + 4) * S.card + (3 * i + 1) * c * (j + 1) * (B.length - 1)`. -/
theorem ds3_blocked_ack_bound {c : Nat} (hc : 1 ≤ c) :
    ∀ (i j : Nat) {α : Type*} [DecidableEq α] (B : List (List α)) (S : Finset α),
      B ≠ [] → IsNodupBlocked B → IsAltFree 3 B.flatten →
      B.flatten.toFinset ⊆ S → B.length ≤ (ackP i j) ^ c →
      B.flatten.length ≤ (2 * i + 4) * S.card + (3 * i + 1) * c * (j + 1) * (B.length - 1)
  | 0, j, _, _, B, S, hBne, hB, halt, hS, hlen => by
      rw [ackP_zero, ← Nat.pow_mul] at hlen
      have hb := ds_blocked_base_row_bound 3 (by omega) ((j + 1) * c) (Nat.mul_le_mul (by omega : 1 ≤ j + 1) hc)
        B S hBne hB halt hS hlen
      simpa only [(by ring : 2 ^ (3 - 1) * S.card + ((j + 1) * c) ^ (3 - 2) * (B.length - 1) =
        (2 * 0 + 4) * S.card + (3 * 0 + 1) * c * (j + 1) * (B.length - 1))] using hb
  | i + 1, 0, _, _, B, S, hBne, hB, halt, hS, hlen => by
      rw [ackP_succ_zero] at hlen
      have hb := ds_blocked_base_row_bound 3 (by omega) c hc B S hBne hB halt hS hlen
      have h1 : 2 ^ (3 - 1) * S.card ≤ (2 * (i + 1) + 4) * S.card := Nat.mul_le_mul_right _ (by omega)
      have h2 : c ^ (3 - 2) * (B.length - 1) ≤ (3 * (i + 1) + 1) * c * 1 * (B.length - 1) :=
        Nat.mul_le_mul_right _ (by simpa using Nat.mul_le_mul_right c (by omega : 1 ≤ 3 * (i + 1) + 1))
      exact Nat.le_trans hb (Nat.add_le_add h1 h2)
  | i + 1, j + 1, α, _, B, S, hBne, hB, halt, hS, hlen => by
      let w := ackP (i + 1) j; have hw_ge2 : 2 ≤ w := ackP_ge_two (i + 1) j
      let W := w ^ c; have hW_pos : 1 ≤ W := Nat.one_le_pow c w (by omega); let K := (ackP i (w - 1)) ^ c
      have hBKW : B.length ≤ K * W := by
        rwa [← (by rw [ackP_succ_succ, Nat.mul_pow, Nat.mul_comm] : (ackP (i + 1) (j + 1)) ^ c = K * W)]
      let G := chunkByFuel K W B; have hG_fl : G.flatten = B := chunkByFuel_flatten K W B hW_pos hBKW
      obtain ⟨hG_pos, hW_pred⟩ := chunkByFuel_width_mul_pred_le K W B hW_pos hBne hBKW
      have hw_pred : w * (G.length - 1) ≤ B.length - 1 :=
        Nat.le_trans (Nat.mul_le_mul_right _ (by simpa [W] using Nat.pow_le_pow_right (by omega : 0 < w) hc)) hW_pred
      obtain ⟨hlen_4, hloc, halph, hfst, hlst, hhat, hmid⟩ :=
        pettie_nivasch_superblock_decomposition (s := 3) (by omega) G S
          (hG_fl.symm ▸ hB) (by simpa [hG_fl] using halt) (by simpa [hG_fl] using hS)
      rw [hG_fl] at hlen_4 hfst hlst hmid
      have hGq_spec : ∀ q : Fin G.length, G[q.val] ≠ [] ∧ G[q.val].length ≤ W :=
        fun q => chunkByFuel_mem_spec K W B G[q.val] hW_pos (List.getElem_mem q.isLt)
      have hloc_each : ∀ q : Fin G.length, (supLoc G q).flatten.length ≤
          (2 * (i + 1) + 4) * (supLocSet G S q).card + (3 * (i + 1) + 1) * c * (j + 1) * (G[q.val].length - 1) := by
        intro q
        have h := ds3_blocked_ack_bound hc (i + 1) j (supLoc G q) (supLocSet G S q)
          (List.ne_nil_of_length_pos (by rw [(hloc q).2.2.1]; exact List.length_pos_of_ne_nil (hGq_spec q).1))
          (hloc q).1 (hloc q).2.1 (hloc q).2.2.2 (by rw [(hloc q).2.2.1]; exact (hGq_spec q).2)
        rwa [(hloc q).2.2.1] at h
      have hsum_Gq_pred : (∑ q : Fin G.length, (G[q.val].length - 1)) ≤ B.length - 1 := by
        simpa [hG_fl] using sum_superblock_length_pred_le G hG_pos (fun q => (hGq_spec q).1)
      have hloc_sum : (∑ q : Fin G.length, (supLoc G q).flatten.length) ≤
            (2 * (i + 1) + 4) * (∑ q : Fin G.length, (supLocSet G S q).card) +
            (3 * (i + 1) + 1) * c * (j + 1) * (B.length - 1) := by
        refine Nat.le_trans (Finset.sum_le_sum fun q _ => hloc_each q) ?_
        rw [Finset.sum_add_distrib, nat_sum_mul_left, nat_sum_mul_left]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hsum_Gq_pred) _
      by_cases hgn : (supGlobSet G S).Nonempty
      · have hB_pos : 1 ≤ B.length := List.length_pos_of_ne_nil hBne
        have hb_fst := ds2_blocked_length_le_sharp hfst.1 hfst.2.1 hfst.2.2.2 hgn
          (List.ne_nil_of_length_pos (by rw [hfst.2.2.1]; exact hB_pos))
        have hb_lst := ds2_blocked_length_le_sharp hlst.1 hlst.2.1 hlst.2.2.2 hgn
          (List.ne_nil_of_length_pos (by rw [hlst.2.2.1]; exact hB_pos))
        rw [hfst.2.2.1] at hb_fst; rw [hlst.2.2.1] at hb_lst
        have hb_hat := ds3_blocked_ack_bound hc i (w - 1) (supHatBlocks G S) (supGlobSet G S)
          (List.ne_nil_of_length_pos (by rw [hhat.2.2.1]; exact hG_pos))
          hhat.1 hhat.2.1 hhat.2.2.2 (by rw [hhat.2.2.1]; exact chunkByFuel_length_le K W B)
        rw [hhat.2.2.1, (by omega : (w - 1) + 1 = w),
          (by ring : (3 * i + 1) * c * w * (G.length - 1) = (3 * i + 1) * c * (w * (G.length - 1)))] at hb_hat
        have hb_hat' := Nat.le_trans hb_hat (Nat.add_le_add_left (Nat.mul_le_mul_left _ hw_pred) _)
        have hb_mid := ds1_blocked_length_le hmid.1 hmid.2.1 hmid.2.2.2.1
          (List.ne_nil_of_length_pos (by rw [hmid.2.2.1]; exact hB_pos))
        rw [hmid.2.2.1] at hb_mid
        have hgn_pos : 1 ≤ (supGlobSet G S).card := Finset.card_pos.mpr hgn
        have hn_comb : (2 * (i + 1) + 4) * (∑ q, (supLocSet G S q).card) +
            (2 * (i + 1) + 4) * (supGlobSet G S).card ≤ (2 * (i + 1) + 4) * S.card := by
          rw [← Nat.mul_add, Nat.add_comm (∑ q, _)]; exact Nat.mul_le_mul_left _ halph
        have hm_comb : ((3 * (i + 1) + 1) * c * (j + 1) + 2 + (3 * i + 1) * c + 1) * (B.length - 1) ≤
            (3 * (i + 1) + 1) * c * (j + 2) * (B.length - 1) :=
          Nat.mul_le_mul_right _ (by nlinarith)
        have h0_mid := hmid.2.2.2.2
        have hfst_ub : (supFstBlocks G).flatten.length ≤ 2 * (supGlobSet G S).card + (B.length - 1) := by omega
        have hlst_ub : (supLstBlocks G).flatten.length ≤ 2 * (supGlobSet G S).card + (B.length - 1) := by omega
        have hstep1 : B.flatten.length ≤ ((2 * (i + 1) + 4) * (∑ q, (supLocSet G S q).card) +
            (3 * (i + 1) + 1) * c * (j + 1) * (B.length - 1)) + (2 * (supGlobSet G S).card + (B.length - 1)) +
            (2 * (supGlobSet G S).card + (B.length - 1)) +
            ((2 * i + 2) * (supGlobSet G S).card + ((3 * i + 1) * c + 1) * (B.length - 1)) := by linarith
        rw [(by ring : ((2 * (i + 1) + 4) * (∑ q, (supLocSet G S q).card) +
            (3 * (i + 1) + 1) * c * (j + 1) * (B.length - 1)) + (2 * (supGlobSet G S).card + (B.length - 1)) +
            (2 * (supGlobSet G S).card + (B.length - 1)) +
            ((2 * i + 2) * (supGlobSet G S).card + ((3 * i + 1) * c + 1) * (B.length - 1)) =
            ((2 * (i + 1) + 4) * (∑ q, (supLocSet G S q).card) + (2 * (i + 1) + 4) * (supGlobSet G S).card) +
            ((3 * (i + 1) + 1) * c * (j + 1) + 2 + (3 * i + 1) * c + 1) * (B.length - 1))] at hstep1
        exact Nat.le_trans hstep1 (Nat.add_le_add hn_comb hm_comb)
      · have hg_emp : supGlobSet G S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hgn
        have hfst_z : (supFstBlocks G).flatten.length = 0 := by
          simp [eq_nil_of_toFinset_subset_empty (w := (supFstBlocks G).flatten) (hg_emp ▸ hfst.2.2.2)]
        have hlst_z : (supLstBlocks G).flatten.length = 0 := by
          simp [eq_nil_of_toFinset_subset_empty (w := (supLstBlocks G).flatten) (hg_emp ▸ hlst.2.2.2)]
        have hhat_z : (supHatBlocks G S).flatten.length = 0 := by
          simp [eq_nil_of_toFinset_subset_empty (w := (supHatBlocks G S).flatten) (hg_emp ▸ hhat.2.2.2)]
        have hmid_emp : supMidTaggedSet G S = ∅ := by have h0 := hmid.2.2.2.2; rw [hg_emp, hhat_z] at h0; simpa using h0
        have hmid_z : (supMidTaggedBlocks G).flatten.length = 0 := by
          simp [eq_nil_of_toFinset_subset_empty (w := (supMidTaggedBlocks G).flatten) (hmid_emp ▸ hmid.2.2.2.1)]
        rw [hlen_4, hfst_z, hlst_z, hmid_z, Nat.add_zero, Nat.add_zero, Nat.add_zero]
        exact Nat.le_trans hloc_sum (Nat.add_le_add
          (Nat.mul_le_mul_left _ (by rw [hg_emp] at halph; simpa using halph))
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))))

/-- **Hart–Sharir (1986) / Klazar (1999) `O(n α(n))` Order-3 Davenport–Schinzel Upper Bound
(`doi:10.1007/BF02579170`, `doi:10.1090/dimacs/049/11`):**
Every `DS(n, 3)` sequence `w : List (Fin n)` has length at most `22 * n * invAck (2 * n)`, and
hence `dsLambda 3 n ≤ 22 * n * invAck (2 * n)` for all `n : Nat`. -/
theorem hart_sharir_lambda3_upper (n : Nat) :
    (∀ w : List (Fin n), IsDSSeq 3 w → w.length ≤ 22 * n * invAck (2 * n)) ∧
    dsLambda 3 n ≤ 22 * n * invAck (2 * n) := by
  have hall : ∀ w : List (Fin n), IsDSSeq 3 w → w.length ≤ 22 * n * invAck (2 * n) := by
    intro w hw
    by_cases hne : w = []
    · simp [hne]
    · obtain ⟨B, hBne, hBnd, hBalt, hBS, hBlen, hw_le⟩ :=
        ds_greedy_blocked_reduction (s := 3) (by omega) hw (Finset.subset_univ _) hne 1
          (fun seg hseg _ => by
            have hnd := ds1_nodup hseg; rw [List.toFinset_card_of_nodup hnd]; omega)
      simp only [Finset.card_univ, Fintype.card_fin, Nat.one_mul] at hBlen hw_le; let i := invAck (2 * n) - 1
      have hi_pos : 1 ≤ invAck (2 * n) := invAck_pos (2 * n)
      have hB_ack : B.length ≤ (ackP i 2) ^ 1 := by
        rw [Nat.pow_one]; exact Nat.le_trans (by omega : B.length ≤ 2 * n) (le_ackP_invAck (2 * n))
      have hub := ds3_blocked_ack_bound (c := 1) (Nat.le_refl 1) i 2 B Finset.univ
        hBne hBnd hBalt hBS hB_ack
      simp only [Finset.card_univ, Fintype.card_fin, Nat.mul_one] at hub
      have hm_pred : B.length - 1 ≤ 2 * n := by omega
      have hmul_m : (3 * i + 1) * 3 * (B.length - 1) ≤ (3 * i + 1) * 3 * (2 * n) := Nat.mul_le_mul_left _ hm_pred
      have hcomb : (2 * i + 4) * n + (3 * i + 1) * 3 * (2 * n) ≤ 22 * n * (i + 1) := by
        have hlin : (2 * i + 4) * n + (3 * i + 1) * 3 * (2 * n) = (20 * i + 10) * n := by ring
        have hrhs : 22 * n * (i + 1) = (22 * i + 22) * n := by ring
        rw [hlin, hrhs]; exact Nat.mul_le_mul_right n (by omega)
      have hi_eq : i + 1 = invAck (2 * n) := (by omega); rw [hi_eq] at hcomb
      exact Nat.le_trans hw_le (Nat.le_trans (Nat.le_trans hub (Nat.add_le_add_left hmul_m _)) hcomb)
  exact ⟨hall, (dsLambda_le_iff 3 n _).mpr hall⟩

/-! ## Section 4: `Ω(n α(n))` Lower Bound (`Nivasch 2010` / `Hart–Sharir 1986`) and Path Compression -/

/-- Any `2`-sparse sublist `u` of `v` remains a sublist of `compressAdj v`. -/
theorem IsAdjFree.sublist_compressAdj {α : Type*} [DecidableEq α] :
    ∀ (u v : List α), IsAdjFree u → u.Sublist v → u.Sublist (compressAdj v)
  | _, [], _, h => h
  | _, [_], _, h => h
  | _, c₁ :: c₂ :: cs, hu, h => by
      simp only [compressAdj]; split_ifs with heq
      · subst heq; cases h with
        | cons _ h' => exact IsAdjFree.sublist_compressAdj _ (c₁ :: cs) hu h'
        | @cons_cons u' _ _ h' => cases u' with
            | nil => exact IsAdjFree.sublist_compressAdj _ (c₁ :: cs) hu (List.singleton_sublist.mpr List.mem_cons_self)
            | cons _ _ => have hu0 := hu; cases hu with | cons_cons hcd _ => cases h' with
                | cons _ h'' => exact IsAdjFree.sublist_compressAdj _ (c₁ :: cs) hu0 (h''.cons_cons c₁)
                | cons_cons _ _ => exact absurd rfl hcd
      · cases h with
        | cons _ h' => exact (IsAdjFree.sublist_compressAdj _ (c₂ :: cs) hu h').cons c₁
        | @cons_cons u' _ _ h' =>
            have hu_tl : IsAdjFree u' := by
              cases u' with | nil => simp [IsAdjFree] | cons _ _ => cases hu with | cons_cons _ htl => exact htl
            exact (IsAdjFree.sublist_compressAdj _ (c₂ :: cs) hu_tl h').cons_cons c₁
termination_by _ v _ _ => v.length

/-- Subadditivity of `compressAdj` length across concatenation. -/
theorem compressAdj_append_length_le {α : Type*} [DecidableEq α] :
    ∀ A B : List α, (compressAdj (A ++ B)).length ≤ (compressAdj A).length + (compressAdj B).length
  | [], _ => by simp
  | [_], [] => by simp [compressAdj]
  | [_], _ :: _ => by simp only [List.singleton_append, compressAdj]; split_ifs <;> (simp; try omega)
  | _ :: y :: xs, B => by
      have ih := compressAdj_append_length_le (y :: xs) B; simp only [List.cons_append] at ih
      simp only [List.cons_append, compressAdj]; split_ifs
      · exact ih
      · simp only [List.length_cons]; omega

/-- Compressing any monochromatic list (`∀ z ∈ l, z = c`) produces a list of length at most `1`. -/
theorem compressAdj_const_length_le_one {α : Type*} [DecidableEq α] (c : α) :
    ∀ {l : List α}, (∀ z ∈ l, z = c) → (compressAdj l).length ≤ 1
  | [], _ => Nat.zero_le 1
  | [_], _ => Nat.le_refl 1
  | x :: y :: xs, hc => by
      have hx : x = c := hc x List.mem_cons_self
      have hy : y = c := hc y (List.mem_cons_of_mem x List.mem_cons_self); have hxy : x = y := hx.trans hy.symm
      simp only [compressAdj, hxy, ↓reduceIte]
      exact compressAdj_const_length_le_one c fun z hz => hc z (List.mem_cons_of_mem x hz)

/-- Postorder-numbered rooted tree on `Fin n` (`Hart–Sharir 1986`, `doi:10.1007/BF02579170`):
every vertex `v` roots the contiguous postorder interval `[subMin v, v]`, and every proper
descendant `u ∈ [subMin v, v)` has its initial parent `par₀ u ≤ v`. -/
structure PostorderTree (n : Nat) where
  -- Initial parent pointer (`par₀ root = root`, `v ≤ par₀ v`).
  par₀ : Fin n → Fin n
  -- Minimum postorder vertex in the subtree rooted at `v`.
  subMin : Fin n → Fin n
  -- `v` lies at the right endpoint of `[subMin v, v]`.
  subMin_le : ∀ v : Fin n, subMin v ≤ v
  -- Parent pointers move monotonically upward in postorder.
  par₀_ge : ∀ v : Fin n, v ≤ par₀ v
  -- Subtree intervals nest along parent edges.
  par₀_nested : ∀ v : Fin n, subMin (par₀ v) ≤ subMin v
  -- Proper descendants inside `[subMin v, v)` point within `[subMin v, v]`.
  par₀_exit_within : ∀ u v : Fin n, subMin v ≤ u → u < v → par₀ u ≤ v

/-- Canonical `n`-vertex chain `PostorderTree n` (`0 → 1 → ... → n - 1`). -/
def chainPostorderTree (n : Nat) : PostorderTree n where
  par₀ i := if h : i.val + 1 < n then ⟨i.val + 1, h⟩ else i
  subMin v := if h : 0 < n then ⟨0, h⟩ else v
  subMin_le v := by
    have hn : 0 < n := Nat.zero_lt_of_lt v.isLt; simp only [hn, ↓reduceDIte, Fin.le_def]; exact Nat.zero_le _
  par₀_ge v := by split_ifs <;> simp only [Fin.le_def] <;> omega
  par₀_nested v := by
    have hn : 0 < n := Nat.zero_lt_of_lt v.isLt; simp only [hn, ↓reduceDIte, Fin.le_def]; exact Nat.le_refl 0
  par₀_exit_within u v _ huv := by
    rw [Fin.lt_def] at huv
    split_ifs <;> simp only [Fin.le_def] <;> omega

/-- Partial path-compression update along a non-empty rootward path `p`: redirects every non-top
vertex `x ∈ p.dropLast` directly to `p.getLast`. -/
def compressPathStep {n : Nat} (p : List (Fin n)) (par : Fin n → Fin n) : Fin n → Fin n :=
  match p with
  | [] => par
  | hd :: tl =>
      let top := (hd :: tl).getLast (List.cons_ne_nil hd tl)
      fun x => if x ∈ (hd :: tl).dropLast then top else par x

/-- Iterated parent state after the first `t` partial path-compression steps of `ops`. -/
def parStateAt {n m : Nat} (T : PostorderTree n) (ops : Fin m → List (Fin n)) : ∀ t : Nat, t ≤ m → Fin n → Fin n
  | 0, _ => T.par₀
  | t + 1, ht => compressPathStep (ops ⟨t, ht⟩) (parStateAt T ops t (Nat.le_of_succ_le ht))

/-- A non-empty vertex list `p` is a valid upward path along `par` if consecutive vertices satisfy
`x < y ∧ par x = y`. -/
def IsValidUpPath {n : Nat} (par : Fin n → Fin n) (p : List (Fin n)) : Prop :=
  p ≠ [] ∧ p.IsChain (fun x y => x < y ∧ par x = y)

/-- Postorder vertex-indexed operation trace (`n` blocks over `Fin m`): for each vertex `v` in
postorder `0 .. n - 1`, lists all operations `i` that compressed `v` (`v ∈ (ops i).dropLast`) in
strictly decreasing order of `i`. -/
def postorderOpBlocks {n m : Nat} (ops : Fin m → List (Fin n)) : List (List (Fin m)) :=
  (List.finRange n).map fun v =>
    (List.finRange m).reverse.filter fun i => decide (v ∈ (ops i).dropLast)

/-- Every block of `postorderOpBlocks ops` is `List.Nodup` of length `n`. -/
theorem postorderOpBlocks_nodup {n m : Nat} (ops : Fin m → List (Fin n)) :
    IsNodupBlocked (postorderOpBlocks ops) ∧ (postorderOpBlocks ops).length = n := by
  refine ⟨?_, by simp [postorderOpBlocks]⟩
  intro b hb; unfold postorderOpBlocks at hb
  rcases List.mem_map.mp hb with ⟨v, _, rfl⟩; exact (List.nodup_reverse.mpr (List.nodup_finRange m)).filter _

/-- Structural properties of any valid upward path `p = u :: tl` under a monotone nested `par`:
every `w ∈ p` satisfies `T.subMin w ≤ u ∧ u ≤ w`; every `x ∈ p.dropLast` satisfies
`x < p.getLast`; and if `u ≤ z < v` with `v ∈ p`, some `x ∈ p.dropLast` crosses `z`
(`u ≤ x ∧ x ≤ z ∧ z < par x ∧ par x ≤ v`). -/
theorem validUpPath_properties {n : Nat} (T : PostorderTree n) (par : Fin n → Fin n)
    (hpar : ∀ v : Fin n, T.subMin (par v) ≤ T.subMin v ∧ v ≤ par v) :
    ∀ {p : List (Fin n)} {u : Fin n}, (∃ tl, p = u :: tl) → p.IsChain (fun x y => x < y ∧ par x = y) →
      (∀ w ∈ p, T.subMin w ≤ T.subMin u ∧ u ≤ w) ∧
      (∀ (hne : p ≠ []) (x : Fin n), x ∈ p.dropLast → x < p.getLast hne) ∧
      (∀ z v : Fin n, v ∈ p → u ≤ z → z < v → ∃ x ∈ p.dropLast, u ≤ x ∧ x ≤ z ∧ z < par x ∧ par x ≤ v) := by
  intro p; induction p with
  | nil => rintro _ ⟨_, h⟩; simp at h
  | cons a rest ih =>
      rintro u ⟨_, hcons⟩ hch; rcases List.cons.inj hcons with ⟨rfl, rfl⟩
      cases rest with
      | nil => exact ⟨fun _ hw => by rcases List.mem_singleton.mp hw with rfl; exact ⟨le_refl _, le_refl _⟩,
          fun _ _ hx => by simp at hx,
          fun _ _ hv huz hzv => by
            rcases List.mem_singleton.mp hv with rfl; exact absurd (lt_of_le_of_lt huz hzv) (lt_irrefl _)⟩
      | cons b rs => cases hch with | cons_cons hab htl =>
          obtain ⟨hmem_b, hlast_b, hcross_b⟩ := ih ⟨rs, rfl⟩ htl
          refine ⟨fun w hw => (List.mem_cons.mp hw).elim (fun h => h ▸ ⟨le_refl _, le_refl _⟩)
              fun hwb => ⟨le_trans (hmem_b w hwb).1 (hab.2 ▸ (hpar a).1), le_trans (le_of_lt hab.1) (hmem_b w hwb).2⟩,
            fun _ x hx => by
              simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b rs), List.mem_cons] at hx
              exact hx.elim (fun h => h.symm ▸ lt_of_lt_of_le hab.1 (hmem_b _ (List.getLast_mem _)).2)
                (hlast_b (List.cons_ne_nil b rs) x),
            fun z v hv haz hzv => (List.mem_cons.mp hv).elim
              (fun h => absurd (lt_of_le_of_lt haz (h ▸ hzv)) (lt_irrefl _)) fun hvb => by
                by_cases hbz : b ≤ z
                · obtain ⟨x, hx_dl, hbx, hxz, hzp, hpv⟩ := hcross_b z v hvb hbz hzv
                  exact ⟨x, by simp [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b rs), hx_dl],
                    le_trans (le_of_lt hab.1) hbx, hxz, hzp, hpv⟩
                · exact ⟨a, by simp [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b rs)],
                    le_refl a, haz, hab.2.symm ▸ Fin.not_le.mp hbz, hab.2.symm ▸ (hmem_b v hvb).2⟩⟩

/-- **Postorder Partial Path-Compression Alternation Freedom (`Hart–Sharir 1986`,
`doi:10.1007/BF02579170`):**
On any `PostorderTree n`, executing `m` valid partial path-compression operations `ops` whose
starting vertices `u : Fin m → Fin n` are non-decreasing in postorder (`i ≤ j → u i ≤ u j`)
produces an `n`-block `Nodup`-blocked trace `postorderOpBlocks ops` over `Fin m` that is
`[j, i, j, i]`-free for all `i < j`, and therefore order-3 alternation-free (`IsAltFree 3`). -/
theorem ordered_path_compression_isAltFree3 {n m : Nat} (T : PostorderTree n)
    (ops : Fin m → List (Fin n)) (u : Fin m → Fin n)
    (hu_mono : ∀ {i j : Fin m}, i ≤ j → u i ≤ u j)
    (hu_head : ∀ i : Fin m, ∃ tl, ops i = u i :: tl)
    (hvalid : ∀ i : Fin m, IsValidUpPath (parStateAt T ops i.val (Nat.le_of_lt i.isLt)) (ops i)) :
    IsAltFree 3 (postorderOpBlocks ops).flatten := by
  have hpar_inv : ∀ (t : Nat) (ht : t ≤ m) (v : Fin n),
      T.subMin (parStateAt T ops t ht v) ≤ T.subMin v ∧ v ≤ parStateAt T ops t ht v := by
    intro t; induction t with
    | zero => intro _ v; exact ⟨T.par₀_nested v, T.par₀_ge v⟩
    | succ t ih =>
        intro ht v; let idx : Fin m := ⟨t, ht⟩; have ht' : t ≤ m := Nat.le_of_succ_le ht
        simp only [parStateAt, compressPathStep]
        cases hp : ops idx with
        | nil => exact absurd hp (hvalid idx).1
        | cons hd tl =>
            dsimp only; split_ifs with hv_dl
            · have hv_in := (List.dropLast_sublist (hd :: tl)).subset hv_dl
              have hch : ∀ {l : List (Fin n)}, l.IsChain (fun x y => x < y ∧ parStateAt T ops t ht' x = y) →
                  ∀ (hne : l ≠ []), ∀ z ∈ l, T.subMin (l.getLast hne) ≤ T.subMin z ∧ z ≤ l.getLast hne := by
                intro l hcl; induction l with
                | nil => intro h; exact absurd rfl h
                | cons a rs ihr =>
                    intro _ z hz; cases rs with
                    | nil => rcases List.mem_singleton.mp hz with rfl; exact ⟨le_refl _, le_refl _⟩
                    | cons b rs' => cases hcl with | cons_cons hab htl =>
                        have hr := ihr htl (List.cons_ne_nil b rs'); rcases List.mem_cons.mp hz with rfl | hzb
                        · exact ⟨le_trans (hr b List.mem_cons_self).1 (hab.2 ▸ (ih ht' _).1),
                            le_trans (le_of_lt hab.1) (hr b List.mem_cons_self).2⟩
                        · exact hr z hzb
              exact hch (hp ▸ (hvalid idx).2) (List.cons_ne_nil hd tl) v hv_in
            · exact ih ht' v
  have hlast_eq : ∀ {l₁ l₂ : List (Fin n)} (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []), l₁ = l₂ → l₁.getLast h₁ = l₂.getLast h₂ := by
    rintro l₁ _ h₁ _ rfl; rfl
  let topOf : ∀ i : Fin m, Fin n := fun i => (ops i).getLast (hvalid i).1
  have hexit_floor : ∀ (t : Nat) (ht : t ≤ m) (i : Fin m), i.val < t →
      ∀ v ∈ (ops i).dropLast, ∀ w : Fin n, u i ≤ w → w ≤ v →
        parStateAt T ops t ht w ≤ v ∨ topOf i ≤ parStateAt T ops t ht w := by
    intro t; induction t using Nat.strongRecOn with
    | ind t ih_t =>
        intro ht i hit v hv_dl w huiw hwv; cases t with
        | zero => omega
        | succ t' =>
            let stepIdx : Fin m := ⟨t', ht⟩; have ht' : t' ≤ m := Nat.le_of_succ_le ht
            by_cases hit' : i.val < t'
            · have hprev := ih_t t' (Nat.lt_succ_self t') ht' i hit' v hv_dl w huiw hwv
              simp only [parStateAt, compressPathStep]
              cases hp : ops stepIdx with
              | nil => exact absurd hp (hvalid stepIdx).1
              | cons hd tl =>
                  dsimp only; split_ifs with hw_dl
                  · rw [hlast_eq _ (hvalid stepIdx).1 hp.symm]
                    by_cases htv : topOf stepIdx ≤ v
                    · exact Or.inl htv
                    · have hprops := validUpPath_properties T (parStateAt T ops t' ht') (hpar_inv t' ht')
                        (hu_head stepIdx) (hvalid stepIdx).2
                      have hw_mem : w ∈ ops stepIdx := hp ▸ (List.dropLast_sublist (hd :: tl)).subset hw_dl
                      obtain ⟨z, _, huz, hzv, hvp, hptop⟩ := hprops.2.2 v (topOf stepIdx)
                        (List.getLast_mem (hvalid stepIdx).1) (le_trans (hprops.1 w hw_mem).2 hwv) (Fin.not_le.mp htv)
                      have hstep_le : i ≤ stepIdx := Fin.le_def.mpr (by dsimp [stepIdx]; omega)
                      rcases ih_t t' (Nat.lt_succ_self t') ht' i hit' v hv_dl z
                        (le_trans (hu_mono hstep_le) huz) hzv with hle | hge
                      · exact absurd (lt_of_lt_of_le hvp hle) (lt_irrefl _)
                      · exact Or.inr (le_trans hge hptop)
                  · exact hprev
            · have hi_eq : stepIdx = i := Fin.ext (by dsimp [stepIdx]; omega); subst hi_eq
              simp only [parStateAt, compressPathStep]
              cases hp : ops stepIdx with
              | nil => exact absurd hp (hvalid stepIdx).1
              | cons hd tl =>
                  dsimp only; split_ifs with hw_dl
                  · exact Or.inr (le_of_eq (hlast_eq _ _ hp))
                  · have hw_lt_v : w < v := lt_of_le_of_ne hwv fun hEq => hw_dl (hp ▸ hEq ▸ hv_dl)
                    refine Or.inl (Classical.byContradiction fun hnot_le => ?_)
                    have hv_lt_pw : v < parStateAt T ops t' ht' w := Fin.not_le.mp hnot_le
                    have hprops_i := validUpPath_properties T (parStateAt T ops t' ht') (hpar_inv t' ht')
                      (hu_head stepIdx) (hvalid stepIdx).2
                    have hv_mem := (List.dropLast_sublist (ops stepIdx)).subset hv_dl
                    have hpar0_le := T.par₀_exit_within w v
                      (le_trans (le_trans (hprops_i.1 v hv_mem).1 (T.subMin_le _)) huiw) hw_lt_v
                    have hex_chg : ∀ (k : Nat) (hk : k ≤ m), v < parStateAt T ops k hk w →
                        ∃ r, ∃ hr : r < k, w ∈ (ops ⟨r, Nat.lt_of_lt_of_le hr hk⟩).dropLast ∧
                          topOf ⟨r, Nat.lt_of_lt_of_le hr hk⟩ = parStateAt T ops k hk w := by
                      intro k; induction k with
                      | zero => intro hk h0; exact absurd (lt_of_lt_of_le h0 hpar0_le) (lt_irrefl _)
                      | succ s ihs =>
                          intro hk hlts; let sIdx : Fin m := ⟨s, hk⟩; have hs_le := Nat.le_of_succ_le hk
                          change v < compressPathStep (ops sIdx) (parStateAt T ops s hs_le) w at hlts
                          change ∃ r, ∃ hr : r < s + 1, _ ∧ _ = compressPathStep (ops sIdx) _ w
                          unfold compressPathStep at hlts ⊢
                          cases hps : ops sIdx with
                          | nil => exact absurd hps (hvalid sIdx).1
                          | cons a as =>
                              rw [hps] at hlts; dsimp only at hlts ⊢
                              by_cases hmem : w ∈ (a :: as).dropLast
                              · simp only [hmem, ↓reduceIte] at hlts ⊢
                                exact ⟨s, Nat.lt_succ_self s, hps ▸ hmem, hlast_eq _ _ hps⟩
                              · simp only [hmem, ↓reduceIte] at hlts ⊢
                                obtain ⟨r, hr, h1, h2⟩ := ihs hs_le hlts; exact ⟨r, Nat.lt_succ_of_lt hr, h1, h2⟩
                    rcases hex_chg t' ht' hv_lt_pw with ⟨r, hrt', hw_in_r, htop_r⟩
                    let rIdx : Fin m := ⟨r, Nat.lt_of_lt_of_le hrt' ht'⟩
                    obtain ⟨z, _, huz, hzw, hwp, hpv⟩ := hprops_i.2.2 w v hv_mem huiw hw_lt_v
                    rcases ih_t t' (Nat.lt_succ_self t') ht' rIdx hrt' w hw_in_r z
                      (le_trans (hu_mono (Fin.le_def.mpr (Nat.le_of_lt hrt'))) huz) hzw with hle | hge
                    · exact absurd (lt_of_lt_of_le hwp hle) (lt_irrefl _)
                    · rw [htop_r] at hge; exact absurd (lt_of_lt_of_le hv_lt_pw (le_trans hge hpv)) (lt_irrefl _)
  have htwo_blocks : ∀ {a b : Fin m} {L : List (List (Fin m))}, [a, b].Sublist L.flatten →
      ∃ k₁ k₂ : Fin L.length, k₁ ≤ k₂ ∧ a ∈ L[k₁.val] ∧ b ∈ L[k₂.val] := by
    intro a b L; induction L with
    | nil => intro h; simp at h
    | cons hd tl ih =>
        intro h; rcases List.sublist_append_iff.mp (by simpa [List.flatten_cons] using h) with ⟨l₁, l₂, heq, hl₁, hl₂⟩
        cases l₁ with
        | nil =>
            obtain ⟨k₁, k₂, hle, ha1, hb2⟩ := ih (heq ▸ hl₂)
            exact ⟨⟨k₁.val + 1, Nat.succ_lt_succ k₁.isLt⟩, ⟨k₂.val + 1, Nat.succ_lt_succ k₂.isLt⟩,
              Fin.le_def.mpr (Nat.add_le_add_right hle 1), ha1, hb2⟩
        | cons x xs =>
            rcases List.cons.inj heq with ⟨rfl, heq'⟩; have ha0 : a ∈ hd := hl₁.subset List.mem_cons_self
            cases xs with
            | nil =>
                subst heq'; rcases List.mem_flatten.mp (hl₂.subset List.mem_cons_self) with ⟨blk, hblk, hb_blk⟩
                obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hblk
                exact ⟨⟨0, Nat.zero_lt_succ _⟩, ⟨idx + 1, Nat.succ_lt_succ hidx⟩,
                  Fin.le_def.mpr (Nat.zero_le _), ha0, hget ▸ hb_blk⟩
            | cons y ys =>
                have hlen := congrArg List.length heq'; simp at hlen
                cases ys with
                | cons _ _ => simp at hlen
                | nil => cases l₂ with
                    | cons _ _ => simp at hlen
                    | nil => simp at heq'; subst heq'
                             exact ⟨⟨0, Nat.zero_lt_succ _⟩, ⟨0, Nat.zero_lt_succ _⟩, le_refl _,
                               ha0, hl₁.subset (List.mem_cons_of_mem a List.mem_cons_self)⟩
  have hno_local_ij : ∀ {i j : Fin m}, i < j → ∀ b ∈ postorderOpBlocks ops, ¬ [i, j].Sublist b := by
    intro i j hij b hb hsub; rcases List.mem_map.mp hb with ⟨v, _, rfl⟩
    have hpw : List.Pairwise (· > ·) (List.finRange m).reverse := List.pairwise_reverse.mpr
      (List.pairwise_iff_getElem.mpr fun _ _ _ _ hac => by simpa [Fin.lt_def] using hac)
    cases ((hpw.filter _).sublist hsub) with
    | cons h1 _ => exact absurd (h1 j List.mem_cons_self) (not_lt_of_gt hij)
  have hno_jiji : ∀ {i j : Fin m}, i < j → ¬ [j, i, j, i].Sublist (postorderOpBlocks ops).flatten := by
    intro i j hij hsub; let Bs := postorderOpBlocks ops
    have hex_r : ∃ r : Nat, r ≤ Bs.length ∧ [j, i].Sublist (Bs.take r).flatten :=
      ⟨Bs.length, le_refl _, by rw [List.take_of_length_le (le_refl _)]
                                exact (List.sublist_append_left [j, i] [j, i]).trans hsub⟩
    classical
    obtain ⟨hr_le, hji_take⟩ := Nat.find_spec hex_r
    have hr_min : ∀ k < Nat.find hex_r, ¬ [j, i].Sublist (Bs.take k).flatten := fun k hk hp =>
      Nat.find_min hex_r hk ⟨Nat.le_trans (Nat.le_of_lt hk) hr_le, hp⟩
    generalize hr_eq : Nat.find hex_r = r at hr_le hji_take hr_min
    have hr_pos : 1 ≤ r := Classical.byContradiction fun hz => by
      have h0 : r = 0 := (by omega); rw [h0] at hji_take; simp at hji_take
    have hnot_jij : ¬ [j, i, j].Sublist (Bs.take r).flatten := by
      intro hjij
      have htake_eq : Bs.take r = Bs.take (r - 1) ++ [Bs[r - 1]'(by omega)] := by
        conv_lhs => rw [(by omega : r = (r - 1) + 1)]
        exact List.take_succ_eq_append_getElem (by omega)
      rw [htake_eq, List.flatten_append, List.flatten_cons, List.flatten_nil, List.append_nil] at hjij
      rcases List.sublist_append_iff.mp hjij with ⟨u₁, u₂, hueq, hu₁, hu₂⟩
      cases u₁ with
      | nil =>
          simp only [List.nil_append] at hueq; rw [← hueq] at hu₂
          exact hno_local_ij hij (Bs[r - 1]'(by omega)) (List.getElem_mem _)
            ((List.sublist_cons_self j [i, j]).trans hu₂)
      | cons a₁ r₁ => cases r₁ with
          | nil => rcases List.cons.inj hueq with ⟨_, rfl⟩
                   exact hno_local_ij hij (Bs[r - 1]'(by omega)) (List.getElem_mem _) hu₂
          | cons a₂ r₂ => rcases List.cons.inj hueq with ⟨rfl, h2⟩; rcases List.cons.inj h2 with ⟨rfl, _⟩
                          exact hr_min (r - 1) (by omega) ((List.sublist_append_left [j, i] r₂).trans hu₁)
    rw [show (postorderOpBlocks ops).flatten = (Bs.take r).flatten ++ (Bs.drop r).flatten by
      rw [← List.flatten_append, List.take_append_drop]] at hsub
    rcases List.sublist_append_iff.mp hsub with ⟨w₁, w₂, hweq, hw₁, hw₂⟩
    have hji_drop : [j, i].Sublist (Bs.drop r).flatten := by
      have hw₁_le2 : w₁.length ≤ 2 := Classical.byContradiction fun hgt2 => hnot_jij (by
        have h3 : [j, i, j].Sublist w₁ := by
          have ht3 : [j, i, j] = [j, i, j, i].take 3 := rfl
          rw [ht3, hweq, List.take_append_of_le_length (by omega)]; exact List.take_sublist 3 w₁
        exact h3.trans hw₁)
      have hsub_w2 : ([j, i, j, i].drop w₁.length).Sublist w₂ := by
        rw [hweq, List.drop_append_of_le_length (le_refl _)]; simp
      exact ((List.drop_sublist_drop_left [j, i, j, i] hw₁_le2).trans hsub_w2).trans hw₂
    obtain ⟨k₁, k₂, hk12, hj1, hi2⟩ := htwo_blocks hji_take; obtain ⟨k₃, k₄, hk34, hj3, hi4⟩ := htwo_blocks hji_drop
    have hlen_Bs : Bs.length = n := (postorderOpBlocks_nodup ops).2; have hrn : r ≤ n := hlen_Bs ▸ hr_le
    have hk1_lt := lt_of_lt_of_eq k₁.isLt (List.length_take_of_le hr_le)
    have hk2_lt := lt_of_lt_of_eq k₂.isLt (List.length_take_of_le hr_le)
    have hk3_lt := lt_of_lt_of_eq k₃.isLt (by simp [List.length_drop, hlen_Bs] : (Bs.drop r).length = n - r)
    have hk4_lt := lt_of_lt_of_eq k₄.isLt (by simp [List.length_drop, hlen_Bs] : (Bs.drop r).length = n - r)
    let v₁ : Fin n := ⟨k₁.val, Nat.lt_of_lt_of_le hk1_lt hrn⟩; let v₂ : Fin n := ⟨k₂.val, Nat.lt_of_lt_of_le hk2_lt hrn⟩
    let v₃ : Fin n := ⟨r + k₃.val, by omega⟩; let v₄ : Fin n := ⟨r + k₄.val, by omega⟩
    have hmem_op : ∀ (v : Fin n) (op : Fin m), op ∈ Bs[v.val]'(hlen_Bs.symm ▸ v.isLt) → v ∈ (ops op).dropLast := by
      intro v op hop; simp only [Bs, postorderOpBlocks, List.getElem_map, List.getElem_finRange] at hop
      exact of_decide_eq_true (List.mem_filter.mp hop).2
    have hj_v1 := hmem_op v₁ j (by simpa [List.getElem_take] using hj1)
    have hi_v2 := hmem_op v₂ i (by simpa [List.getElem_take] using hi2)
    have hj_v3 := hmem_op v₃ j (by simpa [List.getElem_drop] using hj3)
    have hi_v4 := hmem_op v₄ i (by simpa [List.getElem_drop] using hi4)
    have hprops_j := validUpPath_properties T (parStateAt T ops j.val (Nat.le_of_lt j.isLt))
      (hpar_inv j.val (Nat.le_of_lt j.isLt)) (hu_head j) (hvalid j).2
    have hprops_i := validUpPath_properties T (parStateAt T ops i.val (Nat.le_of_lt i.isLt))
      (hpar_inv i.val (Nat.le_of_lt i.isLt)) (hu_head i) (hvalid i).2
    have huj_le_v2 : u j ≤ v₂ :=
      le_trans (hprops_j.1 v₁ ((List.dropLast_sublist _).subset hj_v1)).2 (Fin.le_def.mpr hk12)
    have hv3_lt_topi : v₃ < topOf i := lt_of_le_of_lt
      (Fin.le_def.mpr (by dsimp [v₃, v₄]; have : k₃.val ≤ k₄.val := hk34; omega)) (hprops_i.2.1 (hvalid i).1 v₄ hi_v4)
    obtain ⟨z, _, huz, hzv2, hv2_lt_pz, hpz_le_v3⟩ := hprops_j.2.2 v₂ v₃
      ((List.dropLast_sublist _).subset hj_v3) huj_le_v2 (Fin.lt_def.mpr (by dsimp [v₂, v₃]; omega))
    rcases hexit_floor j.val (Nat.le_of_lt j.isLt) i hij v₂ hi_v2 z
      (le_trans (hu_mono (le_of_lt hij)) huz) hzv2 with hle | hge
    · exact absurd (lt_of_lt_of_le hv2_lt_pz hle) (lt_irrefl _)
    · exact absurd (lt_of_lt_of_le hv3_lt_topi (le_trans hge hpz_le_v3)) (lt_irrefl _)
  intro a b hab hsub; rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact hno_jiji hlt ((List.sublist_cons_self a [b, a, b, a]).trans hsub)
  · exact hno_jiji hgt ((altWord_sublist_add a b 4 1).trans hsub)

/-- **Hart–Sharir (1986) Postorder Partial Path-Compression Work Upper Bound
(`doi:10.1007/BF02579170`):**
For any `PostorderTree n` (`1 ≤ n`) and `m` postorder partial path-compression operations `ops`
satisfying `n ≤ ackP row col`, the total number of non-top path-compression edge updates
`(postorderOpBlocks ops).flatten.length` is at most
`(2 * row + 4) * m + (3 * row + 1) * (col + 1) * (n - 1)`. -/
theorem ordered_path_compression_total_work_le {n m : Nat} (hn : 1 ≤ n)
    (T : PostorderTree n) (ops : Fin m → List (Fin n)) (u : Fin m → Fin n)
    (hu_mono : ∀ {i j : Fin m}, i ≤ j → u i ≤ u j)
    (hu_head : ∀ i : Fin m, ∃ tl, ops i = u i :: tl)
    (hvalid : ∀ i : Fin m, IsValidUpPath (parStateAt T ops i.val (Nat.le_of_lt i.isLt)) (ops i))
    {row col : Nat} (hrow : n ≤ ackP row col) :
    (postorderOpBlocks ops).flatten.length ≤
      (2 * row + 4) * m + (3 * row + 1) * (col + 1) * (n - 1) := by
  obtain ⟨hnd, hlen⟩ := postorderOpBlocks_nodup ops
  have halt := ordered_path_compression_isAltFree3 T ops u hu_mono hu_head hvalid
  have hne : postorderOpBlocks ops ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hb := ds3_blocked_ack_bound (c := 1) (Nat.le_refl 1) row col
    (postorderOpBlocks ops) (Finset.univ : Finset (Fin m))
    hne hnd halt (Finset.subset_univ _) (by rw [Nat.pow_one, hlen]; exact hrow)
  simpa [Finset.card_univ, Fintype.card_fin, hlen] using hb


/-! ### Section 4A: Nivasch–Hart–Sharir Order-3 Lower Bound `Ω(n α(n))` -/

/-- Mapping an `altWord` through `f` commutes with `altWord`. -/
theorem altWord_map {α β : Type*} (f : α → β) :
    ∀ (k : Nat) (x y : α), (altWord x y k).map f = altWord (f x) (f y) k
  | 0, _, _ => rfl
  | k + 1, x, y => by simp [altWord, altWord_map f k y x]

/-- Every symbol of `altWord x y k` equals `x` or `y`. -/
theorem mem_altWord {α : Type*} :
    ∀ {k : Nat} {x y z : α}, z ∈ altWord x y k → z = x ∨ z = y
  | 0, _, _, _, h => by simp [altWord] at h
  | _ + 1, _, _, _, h => by
      rcases List.mem_cons.mp h with rfl | htl
      · exact Or.inl rfl
      · exact (mem_altWord htl).symm

/-- `IsAltFree s` is preserved under any injective map `f`. -/
theorem IsAltFree.map_of_injective {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {s : Nat} {w : List α} (hw : IsAltFree s w) : IsAltFree s (w.map f) := by
  intro a b hab hsub
  have ha_mem : a ∈ altWord a b (s + 2) := by
    change a ∈ a :: b :: altWord a b s; exact List.mem_cons_self
  have hb_mem : b ∈ altWord a b (s + 2) := by
    change b ∈ a :: b :: altWord a b s; exact List.mem_cons_of_mem a List.mem_cons_self
  rcases List.mem_map.mp (hsub.subset ha_mem) with ⟨a₀, _, rfl⟩
  rcases List.mem_map.mp (hsub.subset hb_mem) with ⟨b₀, _, rfl⟩
  rcases List.sublist_map_iff.mp hsub with ⟨l, hl_sub, hl_eq⟩; rw [← altWord_map f (s + 2) a₀ b₀] at hl_eq
  exact hw a₀ b₀ (fun h => hab (congrArg f h)) ((List.map_injective_iff.mpr hf hl_eq) ▸ hl_sub)

/-- Monotonicity of `dsLambda s n` in the alphabet size `n`. -/
theorem dsLambda_mono_n (s : Nat) {n₁ n₂ : Nat} (hn : n₁ ≤ n₂) :
    dsLambda s n₁ ≤ dsLambda s n₂ := by
  rcases exists_dsLambda_witness s n₁ with ⟨w, hw, hlen⟩
  have hf : Function.Injective (Fin.castLE hn) := fun x₁ x₂ h =>
    Fin.ext (by simpa using congrArg Fin.val h)
  rw [← hlen, ← List.length_map (Fin.castLE hn)]
  exact le_dsLambda_of_isDSSeq s n₂ _ ⟨hw.1.map_of_injective hf, hw.2.map_of_injective hf⟩

/-- Superadditivity `dsLambda s m + dsLambda s n ≤ dsLambda s (m + n)` for `1 ≤ s`. -/
theorem dsLambda_add_le {s : Nat} (hs : 1 ≤ s) (m n : Nat) :
    dsLambda s m + dsLambda s n ≤ dsLambda s (m + n) := by
  rcases exists_dsLambda_witness s m with ⟨u, hu, hlu⟩; rcases exists_dsLambda_witness s n with ⟨v, hv, hlv⟩
  let fL : Fin m → Fin (m + n) := fun x => ⟨x.val, by omega⟩
  let fR : Fin n → Fin (m + n) := fun y => ⟨m + y.val, by omega⟩
  have hfL : Function.Injective fL := fun _ _ h => Fin.ext (by simpa [fL] using congrArg Fin.val h)
  have hfR : Function.Injective fR := fun y₁ y₂ h =>
    Fin.ext (by have : m + y₁.val = m + y₂.val := congrArg Fin.val h; omega)
  let u' := u.map fL; let v' := v.map fR
  have hu'_lt : ∀ z ∈ u', z.val < m := fun _ hz => by rcases List.mem_map.mp hz with ⟨x, _, rfl⟩; exact x.isLt
  have hv'_ge : ∀ z ∈ v', m ≤ z.val := fun _ hz => by rcases List.mem_map.mp hz with ⟨y, _, rfl⟩; dsimp [fR]; omega
  have hadj_app : ∀ A B : List (Fin (m + n)), IsAdjFree A → IsAdjFree B → (∀ x ∈ A, ∀ y ∈ B, x ≠ y) →
      IsAdjFree (A ++ B) := by
    intro A; induction A with
    | nil => intro _ _ hB _; exact hB
    | cons a as ih =>
        intro B hA hB hne; cases as with
        | nil => cases B with
            | nil => simp [IsAdjFree]
            | cons b _ => exact List.IsChain.cons_cons (hne a List.mem_cons_self b List.mem_cons_self) hB
        | cons a₂ as' => cases hA with | cons_cons ha12 htl =>
            exact List.IsChain.cons_cons ha12 (ih B htl hB fun x hx y hy => hne x (List.mem_cons_of_mem a hx) y hy)
  have hadj : IsAdjFree (u' ++ v') := hadj_app u' v' (hu.1.map_of_injective hfL) (hv.1.map_of_injective hfR)
    fun x hx y hy hEq => by have h1 := hu'_lt x hx; have h2 := hv'_ge y hy; rw [hEq] at h1; omega
  have halt : IsAltFree s (u' ++ v') := by
    intro a b hab hsub
    have h3 : [a, b, a].Sublist (u' ++ v') :=
      ((show (altWord a b 3).Sublist _ by
        rw [(by omega : s + 2 = 3 + (s - 1))]; exact altWord_sublist_add a b 3 (s - 1))).trans hsub
    by_cases ha : a.val < m <;> by_cases hb : b.val < m
    · have hf := hsub.filter (fun z => decide (z.val < m))
      rw [List.filter_append,
          List.filter_eq_self.mpr fun z hz => by rcases mem_altWord hz with rfl | rfl <;> simp [ha, hb],
          List.filter_eq_self.mpr fun z hz => by simp [hu'_lt z hz],
          List.filter_eq_nil_iff.mpr fun z hz => by have := hv'_ge z hz; simp; omega, List.append_nil] at hf
      exact (hu.2.map_of_injective hfL) a b hab hf
    · exact not_aba_sublist_of_separated (Or.inl ⟨fun h => hb (hu'_lt b h), fun h => Nat.not_lt.mpr (hv'_ge a h) ha⟩) h3
    · exact not_aba_sublist_of_separated (Or.inr ⟨fun h => ha (hu'_lt a h), fun h => Nat.not_lt.mpr (hv'_ge b h) hb⟩) h3
    · have hf := hsub.filter (fun z => decide (m ≤ z.val))
      rw [List.filter_append,
          List.filter_eq_self.mpr fun z hz => by rcases mem_altWord hz with rfl | rfl <;> (simp; omega),
          List.filter_eq_nil_iff.mpr fun z hz => by have := hu'_lt z hz; simp; omega,
          List.filter_eq_self.mpr fun z hz => by simp [hv'_ge z hz], List.nil_append] at hf
      exact (hv.2.map_of_injective hfR) a b hab hf
  rw [← (by simp [u', v', hlu, hlv] : (u' ++ v').length = dsLambda s m + dsLambda s n)]
  exact le_dsLambda_of_isDSSeq s (m + n) (u' ++ v') ⟨hadj, halt⟩

/-- Disjoint-alphabet tiling lower bound `q * dsLambda s N ≤ dsLambda s n` when `q * N ≤ n`. -/
theorem dsLambda_mul_le {s : Nat} (hs : 1 ≤ s) (N : Nat) :
    ∀ {q n : Nat}, q * N ≤ n → q * dsLambda s N ≤ dsLambda s n
  | 0, _, _ => by simp
  | q + 1, n, hqn => by
      have ih := dsLambda_mul_le hs N (Nat.le_refl (q * N)); have hadd := dsLambda_add_le hs (q * N) N
      have hmono := dsLambda_mono_n s hqn; rw [Nat.succ_mul] at hmono ⊢; omega

/-- Adjacent duplication `a ↦ a, a` of every element in a list. -/
def dupEach {α : Type*} : List α → List α
  | [] => []
  | a :: as => a :: a :: dupEach as

/-- Right congruence of `compressAdj` under prefixing `L`. -/
theorem compressAdj_append_congr_right {α : Type*} [DecidableEq α] :
    ∀ (L : List α) {u v : List α}, compressAdj u = compressAdj v →
      compressAdj (L ++ u) = compressAdj (L ++ v)
  | [], _, _, h => h
  | [_], [], v, h => by
      simp only [compressAdj] at h; have hv := (compressAdj_eq_nil_iff v).mp h.symm; subst hv; rfl
  | [_], _ :: _, [], h => by simp only [compressAdj] at h; have := (compressAdj_eq_nil_iff _).mp h; simp at this
  | [x], a :: us, b :: vs, h => by
      obtain ⟨_, ht₁⟩ := compressAdj_head a us; obtain ⟨_, ht₂⟩ := compressAdj_head b vs
      have hab : a = b := (List.cons.inj (ht₁.symm.trans (h.trans ht₂))).1
      subst hab; simp only [List.singleton_append, compressAdj]; split_ifs
      · exact h
      · exact congrArg (x :: ·) h
  | x :: y :: ls, _, _, h => by
      have ih := compressAdj_append_congr_right (y :: ls) h; simp only [List.cons_append] at ih
      simp only [List.cons_append, compressAdj]; split_ifs
      · exact ih
      · exact congrArg (x :: ·) ih

/-- `compressAdj` collapses `dupEach l ++ R` identically to `compressAdj (l ++ R)`. -/
theorem compressAdj_dupEach_append {α : Type*} [DecidableEq α] :
    ∀ (l R : List α), compressAdj (dupEach l ++ R) = compressAdj (l ++ R)
  | [], _ => rfl
  | a :: as, R => by
      simp only [dupEach, List.cons_append, compressAdj, ↓reduceIte]
      exact compressAdj_append_congr_right [a] (compressAdj_dupEach_append as R)

/-- Four monochromatic runs `R₁ ++ R₂ ++ R₃ ++ R₄` cannot contain `[x, y, x, y, x]` for `x ≠ y`. -/
theorem not_alt5_of_four_runs {α : Type*} [DecidableEq α] {x y : α} (hxy : x ≠ y)
    {R₁ R₂ R₃ R₄ : List α} {c₁ c₂ c₃ c₄ : α}
    (h1 : ∀ z ∈ R₁, z = c₁) (h2 : ∀ z ∈ R₂, z = c₂)
    (h3 : ∀ z ∈ R₃, z = c₃) (h4 : ∀ z ∈ R₄, z = c₄) :
    ¬ [x, y, x, y, x].Sublist (R₁ ++ R₂ ++ R₃ ++ R₄) := by
  intro hsub; have hadj : IsAdjFree [x, y, x, y, x] := by simp [IsAdjFree, hxy, hxy.symm]
  have hle := (IsAdjFree.sublist_compressAdj _ _ hadj hsub).length_le
  have ha1 := compressAdj_append_length_le R₁ (R₂ ++ R₃ ++ R₄)
  have ha2 := compressAdj_append_length_le R₂ (R₃ ++ R₄); have ha3 := compressAdj_append_length_le R₃ R₄
  have hc1 := compressAdj_const_length_le_one c₁ h1; have hc2 := compressAdj_const_length_le_one c₂ h2
  have hc3 := compressAdj_const_length_le_one c₃ h3; have hc4 := compressAdj_const_length_le_one c₄ h4
  simp only [List.append_assoc, List.length_cons, List.length_nil] at hle ha1 ha2 ha3; omega

/-- Special-block count `S_d(m)` in Nivasch's order-3 lower-bound family (`doi:10.1145/1706591.1706597`). -/
def nivS3 : Nat → Nat → Nat
  | 0, _ => 2
  | _ + 1, 0 => 2
  | d + 1, m + 1 => let f := nivS3 (d + 1) m; f * nivS3 d (f - 1)

/-- Every `nivS3 d m` is at least `2` and even (`2 ∣ nivS3 d m`). -/
theorem nivS3_ge_two_and_even : ∀ d m : Nat, 2 ≤ nivS3 d m ∧ 2 ∣ nivS3 d m
  | 0, _ => by simp [nivS3]
  | _ + 1, 0 => by simp [nivS3]
  | d + 1, m + 1 => by
      obtain ⟨hf2, hfd⟩ := nivS3_ge_two_and_even (d + 1) m
      obtain ⟨hg2, _⟩ := nivS3_ge_two_and_even d (nivS3 (d + 1) m - 1); simp only [nivS3]
      exact ⟨Nat.le_trans (by omega : 2 ≤ 2 * 2) (Nat.mul_le_mul hf2 hg2), dvd_mul_of_dvd_left hfd _⟩

/-- Exact Ackermann bridge `nivS3 (i + 1) j = ackP i j`. -/
theorem nivS3_succ_eq_ackP : ∀ i j : Nat, nivS3 (i + 1) j = ackP i j
  | 0, 0 => by simp [nivS3]
  | 0, j + 1 => by
      simp only [nivS3, nivS3_succ_eq_ackP 0 j, ackP_zero]; rw [Nat.pow_succ]; ring
  | _ + 1, 0 => by simp [nivS3]
  | i + 1, j + 1 => by
      simp only [nivS3, nivS3_succ_eq_ackP (i + 1) j,
        nivS3_succ_eq_ackP i (ackP (i + 1) j - 1), ackP_succ_succ]

/-- Block item in `Z_d(m)`: regular block `reg b` or flanked special block `spec L D R`. -/
inductive NivItem where
  | reg (b : List Nat)
  | spec (L : List Nat) (D : List (Nat × Bool)) (R : List Nat)

/-- Constituent `List Nat` blocks of a `NivItem`. -/
def nivItemBlocks : NivItem → List (List Nat)
  | .reg b => [b]
  | .spec L D R => [L, D.map Prod.fst, R]

/-- Block list of `its : List NivItem`. -/
def nivBlocks (its : List NivItem) : List (List Nat) := its.flatMap nivItemBlocks

/-- Flattened symbol sequence of `its : List NivItem`. -/
def nivWord (its : List NivItem) : List Nat := (nivBlocks its).flatten

/-- Extracted list of tagged special blocks `D` from `its : List NivItem`. -/
def nivSpecs : List NivItem → List (List (Nat × Bool))
  | [] => []
  | .reg _ :: tl => nivSpecs tl
  | .spec _ D _ :: tl => D :: nivSpecs tl

/-- Alphabet shift by `+ off` on a single `NivItem`. -/
def shiftNivItem (off : Nat) : NivItem → NivItem
  | .reg b => .reg (b.map (· + off))
  | .spec L D R => .spec (L.map (· + off)) (D.map fun p => (p.1 + off, p.2)) (R.map (· + off))

/-- Alphabet shift by `+ off` across `List NivItem`. -/
def shiftNiv (off : Nat) (its : List NivItem) : List NivItem := its.map (shiftNivItem off)

/-- Single-`spec` injection of `(a, isF)` into `.spec L D R`. -/
def injectSpec (L : List Nat) (D : List (Nat × Bool)) (R : List Nat) (a : Nat) (isF : Bool) : NivItem :=
  if isF then .spec L (D ++ [(a, true)]) (a :: R) else .spec (L ++ [a]) ((a, false) :: D) R

/-- Injects one tagged symbol `(a, isFirst)` from `cs` into each `spec` item of `Z0`. -/
def injectZ0 : List NivItem → List (Nat × Bool) → List NivItem
  | [], _ => []
  | .reg b :: its, cs => .reg b :: injectZ0 its cs
  | .spec L D R :: its, [] => .spec L D R :: its
  | .spec L D R :: its, (a, isF) :: cs => injectSpec L D R a isF :: injectZ0 its cs

/-- Expands every `spec L D R` of `Zs` by a fresh shifted copy of `Z0` injected with `D`. -/
def expandZs (curN N0 : Nat) (Z0 : List NivItem) : List NivItem → List NivItem
  | [] => []
  | .reg b :: rest => .reg b :: expandZs curN N0 Z0 rest
  | .spec L D R :: rest =>
      .reg L :: injectZ0 (shiftNiv curN Z0) D ++ .reg R :: expandZs (curN + N0) N0 Z0 rest

/-- Recursive constructor `(N_d(m), Z_d(m))` of Nivasch's `DS(*, 3)` lower-bound family
(`Nivasch 2010`, Section 6, `doi:10.1145/1706591.1706597`). -/
def nivBuild : Nat → Nat → Nat × List NivItem
  | 0, m =>
      let N := m + 1
      (N, [.spec [] ((List.range N).map (fun x => (x, true))) (List.range N).reverse,
           .spec [] ((List.range N).map (fun x => (x, false))) []])
  | d + 1, 0 =>
      (1, [.spec [] [(0, true)] [0]] ++ List.replicate (2 * (d + 1)) (.reg [0]) ++ [.spec [] [(0, false)] []])
  | d + 1, m + 1 =>
      let p0 := nivBuild (d + 1) m; let f := nivS3 (d + 1) m; let ps := nivBuild d (f - 1)
      (ps.1 + nivS3 d (f - 1) * p0.1, expandZs ps.1 p0.1 p0.2 ps.2)

/-- Structural first/last special-block boundary invariant with external context `(lAcc, rAcc)`. -/
def NivBndOk : List Nat → List Nat → List NivItem → Prop
  | _, _, [] => True
  | lAcc, rAcc, .reg b :: tl => NivBndOk (lAcc ++ b) rAcc tl
  | lAcc, rAcc, .spec L D R :: tl =>
      (D.map Prod.fst).Nodup ∧ (∀ u, (u, true) ∈ D → u ∉ lAcc ++ L) ∧
      (∀ u, (u, false) ∈ D → u ∉ R ++ nivWord tl ++ rAcc) ∧
      NivBndOk (lAcc ++ L ++ D.map Prod.fst ++ R) rAcc tl

/-- Structural validity invariant of `its : List NivItem` over alphabet `< N`. -/
structure NivValid (N : Nat) (its : List NivItem) : Prop where
  -- Every block in `nivBlocks its` is `Nodup`.
  nodup : IsNodupBlocked (nivBlocks its)
  -- Flattened word `nivWord its` avoids `ababa` (`IsAltFree 3`).
  altFree : IsAltFree 3 (nivWord its)
  -- Every symbol in `nivWord its` is strictly less than `N`.
  lt_N : ∀ x ∈ nivWord its, x < N
  -- First/last boundary invariant across all `spec` items.
  bnd : NivBndOk [] [] its

/-- Cons expansion for `nivBlocks`. -/
theorem nivBlocks_cons (it : NivItem) (tl : List NivItem) :
    nivBlocks (it :: tl) = nivItemBlocks it ++ nivBlocks tl := rfl

/-- Concatenation and cons equations for `nivBlocks`, `nivWord`, and `nivSpecs`. -/
theorem niv_simps (A B : List NivItem) (b L R : List Nat) (D : List (Nat × Bool)) :
    nivBlocks (A ++ B) = nivBlocks A ++ nivBlocks B ∧ nivWord (A ++ B) = nivWord A ++ nivWord B ∧
    nivSpecs (A ++ B) = nivSpecs A ++ nivSpecs B ∧ nivWord (.reg b :: B) = b ++ nivWord B ∧
    nivWord (.spec L D R :: B) = L ++ D.map Prod.fst ++ R ++ nivWord B := by
  refine ⟨List.flatMap_append, by simp [nivWord, nivBlocks, List.flatMap_append], ?_,
    by simp [nivWord, nivBlocks, nivItemBlocks], by simp [nivWord, nivBlocks, nivItemBlocks, List.append_assoc]⟩
  induction A with | nil => rfl | cons it tl ih => cases it <;> simp [nivSpecs, ih]

/-- Append decomposition and context congruence for `NivBndOk`. -/
theorem nivBndOk_append_and_congr :
    (∀ (A B : List NivItem) (lAcc rAcc : List Nat),
      NivBndOk lAcc rAcc (A ++ B) ↔ NivBndOk lAcc (nivWord B ++ rAcc) A ∧ NivBndOk (lAcc ++ nivWord A) rAcc B) ∧
    (∀ (its : List NivItem) (P : Nat → Prop), (∀ x ∈ nivWord its, P x) →
      ∀ {l₁ l₂ r₁ r₂ : List Nat}, (∀ x, P x → (x ∈ l₁ ↔ x ∈ l₂) ∧ (x ∈ r₁ ↔ x ∈ r₂)) →
        NivBndOk l₁ r₁ its → NivBndOk l₂ r₂ its) := by
  refine ⟨?_, ?_⟩
  · intro A; induction A with
    | nil => intros; simp [NivBndOk, nivWord, nivBlocks]
    | cons it tl ih =>
        intro B lAcc rAcc; cases it with
        | reg b =>
            rw [List.cons_append, NivBndOk, NivBndOk, ih B (lAcc ++ b) rAcc,
              (niv_simps [] tl b [] [] []).2.2.2.1, List.append_assoc]
        | spec L D R =>
            rw [List.cons_append, NivBndOk, NivBndOk, ih B (lAcc ++ L ++ D.map Prod.fst ++ R) rAcc,
              (niv_simps tl B [] [] [] []).2.1, (niv_simps [] tl [] L R D).2.2.2.2]
            simp only [List.append_assoc, and_assoc]
  · intro its; induction its with
    | nil => intros; trivial
    | cons it tl ih =>
        intro P hP l₁ l₂ r₁ r₂ heqv hb; cases it with
        | reg b =>
            exact ih P (fun x hx => hP x (by
              rw [(niv_simps [] tl b [] [] []).2.2.2.1]; exact List.mem_append_right _ hx))
              (fun x hx => ⟨by simp [(heqv x hx).1], (heqv x hx).2⟩) hb
        | spec L D R =>
            rcases hb with ⟨hnd, ht, hf, htl_b⟩
            have hD : ∀ u b_u, (u, b_u) ∈ D → P u := fun u _ hu =>
              hP u (by rw [(niv_simps [] tl [] L R D).2.2.2.2]; simp [List.mem_append, List.mem_map_of_mem hu])
            refine ⟨hnd, fun u hu hm => ht u hu ?_, fun u hu hm => hf u hu ?_,
              ih P (fun x hx => hP x (by rw [(niv_simps [] tl [] L R D).2.2.2.2]; simp [List.mem_append, hx]))
                (fun x hx => ⟨by simp [List.mem_append, (heqv x hx).1], (heqv x hx).2⟩) htl_b⟩
            · simp only [List.mem_append] at hm ⊢; exact hm.imp (((heqv u (hD u true hu)).1).mpr) id
            · simp only [List.mem_append] at hm ⊢; exact hm.imp id (((heqv u (hD u false hu)).2).mpr)

/-- Shift preservation for `shiftNiv off its`. -/
theorem shiftNiv_full (off : Nat) :
    ∀ (its : List NivItem),
      nivBlocks (shiftNiv off its) = (nivBlocks its).map (List.map (· + off)) ∧
      nivWord (shiftNiv off its) = (nivWord its).map (· + off) ∧
      (nivSpecs (shiftNiv off its)).length = (nivSpecs its).length ∧
      (∀ k, (∀ S ∈ nivSpecs its, S.length = k) → ∀ S' ∈ nivSpecs (shiftNiv off its), S'.length = k) ∧
      (∀ l₀ r₀ lAcc rAcc, (∀ x ∈ lAcc, x < off) → (∀ x ∈ rAcc, x < off) →
        NivBndOk l₀ r₀ its → NivBndOk (lAcc ++ l₀.map (· + off)) (r₀.map (· + off) ++ rAcc) (shiftNiv off its))
  | [] => ⟨rfl, rfl, rfl, fun _ _ _ h => by simp [shiftNiv, nivSpecs] at h, fun _ _ _ _ _ _ _ => trivial⟩
  | .reg b :: tl => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := shiftNiv_full off tl
      have hsc : shiftNiv off (.reg b :: tl) = .reg (b.map (· + off)) :: shiftNiv off tl := rfl
      refine ⟨by rw [hsc, nivBlocks_cons, nivBlocks_cons, h1]; simp [nivItemBlocks],
        by rw [hsc, (niv_simps [] _ _ [] [] []).2.2.2.1, (niv_simps [] tl b [] [] []).2.2.2.1, h2, List.map_append],
        by rw [hsc]; exact h3, by rw [hsc]; exact h4, fun l₀ r₀ lAcc rAcc hl hr hb => by
          rw [hsc]; dsimp only [NivBndOk]
          simpa [List.map_append, List.append_assoc] using h5 (l₀ ++ b) r₀ lAcc rAcc hl hr hb⟩
  | .spec L D R :: tl => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := shiftNiv_full off tl
      have hinj : Function.Injective (· + off) := fun (x₁ x₂ : Nat) (h : x₁ + off = x₂ + off) => by omega
      have hfst : (D.map fun p => (p.1 + off, p.2)).map Prod.fst = (D.map Prod.fst).map (· + off) := by
        rw [List.map_map, List.map_map]; rfl
      have hsc : shiftNiv off (.spec L D R :: tl) =
          .spec (L.map (· + off)) (D.map fun p => (p.1 + off, p.2)) (R.map (· + off)) :: shiftNiv off tl := rfl
      refine ⟨by rw [hsc, nivBlocks_cons, nivBlocks_cons, h1]; simp [nivItemBlocks, hfst],
        by rw [hsc, (niv_simps [] _ [] _ _ _).2.2.2.2, (niv_simps [] tl [] L R D).2.2.2.2, h2]
           simp [hfst, List.map_append, List.append_assoc],
        by rw [hsc]; simp [nivSpecs, h3], fun k hk S' hS' => by
          rw [hsc] at hS'; simp only [nivSpecs, List.mem_cons] at hS'
          exact hS'.elim (fun h => by rw [h]; simp [hk D (by simp [nivSpecs])])
            (h4 k (fun S hS => hk S (List.mem_cons_of_mem _ hS)) S'),
        fun l₀ r₀ lAcc rAcc hl hr ⟨hnd, ht, hf, htl_b⟩ => ?_⟩
      rw [hsc]; simp only [NivBndOk, hfst]
      refine ⟨hnd.map hinj, fun u hu hm => ?_, fun u hu hm => ?_,
        by simpa [List.map_append, List.append_assoc] using
             h5 (l₀ ++ L ++ D.map Prod.fst ++ R) r₀ lAcc rAcc hl hr htl_b⟩
      · rcases List.mem_map.mp hu with ⟨⟨u₀, _⟩, hu₀, hp⟩; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
        rcases List.mem_append.mp (show u₀ + off ∈ lAcc ++ (l₀ ++ L).map (· + off) by
          simpa [List.map_append, List.append_assoc] using hm) with hlt_l | hmap_l
        · have := hl _ hlt_l; omega
        · rcases List.mem_map.mp hmap_l with ⟨z, hz, hEq⟩; exact ht u₀ hu₀ ((hinj hEq).symm ▸ hz)
      · rcases List.mem_map.mp hu with ⟨⟨u₀, _⟩, hu₀, hp⟩; rcases Prod.mk.inj hp with ⟨rfl, rfl⟩; rw [h2] at hm
        rcases List.mem_append.mp (show u₀ + off ∈ (R ++ nivWord tl ++ r₀).map (· + off) ++ rAcc by
          simpa [List.map_append, List.append_assoc] using hm) with hmap_r | hlt_r
        · rcases List.mem_map.mp hmap_r with ⟨z, hz, hEq⟩; exact hf u₀ hu₀ ((hinj hEq).symm ▸ hz)
        · have := hr _ hlt_r; omega

/-- Single-`spec` properties of `injectSpec L D R a isF` (`L, D, R ≥ curN`, `a < curN`). -/
theorem injectSpec_props {curN a : Nat} {L R : List Nat} {D : List (Nat × Bool)} (isF : Bool)
    (ha : a < curN) (hge : ∀ x ∈ L ++ D.map Prod.fst ++ R, curN ≤ x) :
    let it := injectSpec L D R a isF; let W := nivWord [it]; let W₀ := L ++ D.map Prod.fst ++ R
    (∃ D', nivSpecs [it] = [D'] ∧ D'.length = D.length + 1) ∧ (nivBlocks [it]).length = 3 ∧
    W.length = W₀.length + 2 ∧ (∀ tl, nivWord (it :: tl) = W ++ nivWord tl) ∧
    (∀ x, x ∈ W ↔ x ∈ W₀ ∨ x = a) ∧ W.filter (fun x => decide (x < curN)) = [a, a] ∧
    W.filter (fun x => decide (curN ≤ x)) = W₀ ∧ (∃ A₁ A₂, W = A₁ ++ [a, a] ++ A₂ ∧ a ∉ A₁ ∧ a ∉ A₂) ∧
    (L.Nodup → (D.map Prod.fst).Nodup → R.Nodup → ∀ b ∈ nivBlocks [it], b.Nodup) := by
  have haL : a ∉ L := fun h => by have := hge a (by simp [h]); omega
  have haD : a ∉ D.map Prod.fst := fun h => by have := hge a (by simp [h]); omega
  have haR : a ∉ R := fun h => by have := hge a (by simp [h]); omega
  have hfL : L.filter (fun x => decide (x < curN)) = [] :=
    List.filter_eq_nil_iff.mpr fun x h => by have := hge x (by simp [h]); simp; omega
  have hfD : (D.map Prod.fst).filter (fun x => decide (x < curN)) = [] :=
    List.filter_eq_nil_iff.mpr fun x h => by have := hge x (by simp [h]); simp; omega
  have hfR : R.filter (fun x => decide (x < curN)) = [] :=
    List.filter_eq_nil_iff.mpr fun x h => by have := hge x (by simp [h]); simp; omega
  have hgL : L.filter (fun x => decide (curN ≤ x)) = L :=
    List.filter_eq_self.mpr fun x h => by simp [hge x (by simp [h])]
  have hgD : (D.map Prod.fst).filter (fun x => decide (curN ≤ x)) = D.map Prod.fst :=
    List.filter_eq_self.mpr fun x h => by simp [hge x (by simp [h])]
  have hgR : R.filter (fun x => decide (curN ≤ x)) = R :=
    List.filter_eq_self.mpr fun x h => by simp [hge x (by simp [h])]
  have hna : decide (curN ≤ a) = false := decide_eq_false (by omega)
  cases isF <;> dsimp only [injectSpec] <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · refine ⟨⟨(a, false) :: D, rfl, rfl⟩, rfl, by simp [nivWord, nivBlocks, nivItemBlocks]; omega,
      fun _ => by simp [nivWord, nivBlocks, nivItemBlocks, List.append_assoc],
      fun _ => by simp [nivWord, nivBlocks, nivItemBlocks]; tauto,
      by simp [nivWord, nivBlocks, nivItemBlocks, List.filter_append, hfL, hfD, hfR, ha],
      by simp [nivWord, nivBlocks, nivItemBlocks, List.filter_append, hgL, hgD, hgR, hna],
      ⟨L, D.map Prod.fst ++ R, by simp [nivWord, nivBlocks, nivItemBlocks, List.append_assoc], haL, by simp [haD, haR]⟩,
      fun hL hD hR b hb => by
        simp only [nivBlocks, List.flatMap_singleton, nivItemBlocks, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · exact List.nodup_append.mpr ⟨hL, List.nodup_singleton a,
            fun _ hx _ hy hEq => haL (by rw [← List.mem_singleton.mp hy, ← hEq]; exact hx)⟩
        · simp [List.nodup_cons, haD, hD]
        · exact hR⟩
  · refine ⟨⟨D ++ [(a, true)], rfl, by simp⟩, rfl, by simp [nivWord, nivBlocks, nivItemBlocks]; omega,
      fun _ => by simp [nivWord, nivBlocks, nivItemBlocks, List.append_assoc],
      fun _ => by simp [nivWord, nivBlocks, nivItemBlocks]; tauto,
      by simp [nivWord, nivBlocks, nivItemBlocks, List.filter_append, hfL, hfD, hfR, ha],
      by simp [nivWord, nivBlocks, nivItemBlocks, List.filter_append, hgL, hgD, hgR, hna],
      ⟨L ++ D.map Prod.fst, R, by simp [nivWord, nivBlocks, nivItemBlocks, List.append_assoc], by simp [haL, haD], haR⟩,
      fun hL hD hR b hb => by
        simp only [nivBlocks, List.flatMap_singleton, nivItemBlocks, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl
        · exact hL
        · rw [List.map_append]; exact List.nodup_append.mpr ⟨hD, List.nodup_singleton a,
            fun _ hx _ hy hEq => haD (by simp at hy; subst hy; subst hEq; exact hx)⟩
        · simp [List.nodup_cons, haR, hR]⟩

/-- Complete structural induction for `injectZ0 its cs` (`its ≥ curN`, `cs < curN`). -/
theorem injectZ0_full (curN : Nat) :
    ∀ (its : List NivItem) (cs : List (Nat × Bool)),
      (∀ x ∈ nivWord its, curN ≤ x) → (∀ p ∈ cs, p.1 < curN) →
      (nivSpecs (injectZ0 its cs)).length = (nivSpecs its).length ∧
      (nivBlocks (injectZ0 its cs)).length = (nivBlocks its).length ∧
      (cs.length = (nivSpecs its).length →
        (nivWord (injectZ0 its cs)).length = (nivWord its).length + 2 * cs.length ∧
        (∀ k, (∀ S ∈ nivSpecs its, S.length = k) → ∀ S' ∈ nivSpecs (injectZ0 its cs), S'.length = k + 1) ∧
        (nivWord (injectZ0 its cs)).filter (fun x => decide (x < curN)) = dupEach (cs.map Prod.fst)) ∧
      (IsNodupBlocked (nivBlocks its) → IsNodupBlocked (nivBlocks (injectZ0 its cs))) ∧
      (cs.length ≤ (nivSpecs its).length →
        ∀ x, x ∈ nivWord (injectZ0 its cs) ↔ x ∈ nivWord its ∨ x ∈ cs.map Prod.fst) ∧
      (nivWord (injectZ0 its cs)).filter (fun x => decide (curN ≤ x)) = nivWord its ∧
      (cs.length ≤ (nivSpecs its).length → (cs.map Prod.fst).Nodup →
        ∀ u < curN, u ∈ nivWord (injectZ0 its cs) →
          ∃ isF M₁ M₂, (u, isF) ∈ cs ∧ nivWord (injectZ0 its cs) = M₁ ++ [u, u] ++ M₂ ∧ u ∉ M₁ ∧ u ∉ M₂) ∧
      (cs.length ≤ (nivSpecs its).length → (cs.map Prod.fst).Nodup →
        ∀ l₀ r₀ lAcc rAcc, (∀ x, curN ≤ x → (x ∈ lAcc ↔ x ∈ l₀) ∧ (x ∈ rAcc ↔ x ∈ r₀)) →
          (∀ u, (u, true) ∈ cs → u ∉ lAcc) → (∀ u, (u, false) ∈ cs → u ∉ rAcc) →
          NivBndOk l₀ r₀ its → NivBndOk lAcc rAcc (injectZ0 its cs))
  | [], cs, _, _ => by
      refine ⟨rfl, rfl, fun hc => ?_, id, fun hle x => ?_, rfl,
        fun _ _ _ _ h => by simp [injectZ0, nivWord, nivBlocks] at h, fun _ _ _ _ _ _ _ _ _ _ => trivial⟩
      · have h0 := List.length_eq_zero_iff.mp hc; subst h0
        exact ⟨rfl, fun _ _ _ h => by simp [injectZ0, nivSpecs] at h, rfl⟩
      · have h0 := List.length_eq_zero_iff.mp (Nat.le_zero.mp hle); subst h0; simp [injectZ0, nivWord, nivBlocks]
  | .reg b :: tl, cs, hge, hlt => by
      have hb_ge : ∀ x ∈ b, curN ≤ x := fun x hx =>
        hge x (by rw [(niv_simps [] tl b [] [] []).2.2.2.1]; exact List.mem_append_left _ hx)
      have htl_ge : ∀ x ∈ nivWord tl, curN ≤ x := fun x hx =>
        hge x (by rw [(niv_simps [] tl b [] [] []).2.2.2.1]; exact List.mem_append_right _ hx)
      obtain ⟨hsL, hbL, hEqC, hndC, hmemC, hfge, hspC, hbndC⟩ := injectZ0_full curN tl cs htl_ge hlt
      have hw_c : nivWord (.reg b :: injectZ0 tl cs) = b ++ nivWord (injectZ0 tl cs) :=
        (niv_simps [] _ b [] [] []).2.2.2.1
      have hw_o : nivWord (.reg b :: tl) = b ++ nivWord tl := (niv_simps [] tl b [] [] []).2.2.2.1
      have hbl_c : (nivBlocks (.reg b :: injectZ0 tl cs)).length = 1 + (nivBlocks (injectZ0 tl cs)).length := by
        rw [nivBlocks_cons, List.length_append]; rfl
      have hbl_o : (nivBlocks (.reg b :: tl)).length = 1 + (nivBlocks tl).length := by
        rw [nivBlocks_cons, List.length_append]; rfl
      refine ⟨hsL, by dsimp [injectZ0]; rw [hbl_c, hbl_o, hbL], fun hc => ?_,
        fun hnd blk hblk => ?_, fun hle x => by simp [injectZ0, hw_c, hw_o, hmemC hle x, or_assoc],
        by dsimp [injectZ0]; rw [hw_c, hw_o, List.filter_append, hfge,
             List.filter_eq_self.mpr (fun x hx => decide_eq_true (hb_ge x hx))],
        fun hle hnd_cs u hu hm => ?_, fun hle hnd_cs l₀ r₀ lAcc rAcc heqv ht_cs hf_cs hb0 => ?_⟩
      · obtain ⟨hwl, hsk, hflt⟩ := hEqC hc
        refine ⟨by dsimp [injectZ0]; rw [hw_c, hw_o, List.length_append, List.length_append, hwl]; omega, hsk, ?_⟩
        dsimp [injectZ0]; rw [hw_c, List.filter_append, hflt,
          List.filter_eq_nil_iff.mpr (fun x hx => by have := hb_ge x hx; simp; omega), List.nil_append]
      · dsimp [injectZ0] at hblk; rw [nivBlocks_cons, List.mem_append] at hblk; rcases hblk with h1 | hr
        · exact hnd blk (by rw [nivBlocks_cons]; exact List.mem_append_left _ h1)
        · exact hndC (fun x hx => hnd x (by rw [nivBlocks_cons]; exact List.mem_append_right _ hx)) blk hr
      · simp only [injectZ0, hw_c, List.mem_append] at hm; rcases hm with hub | hutl
        · exact absurd (hb_ge u hub) (by omega)
        · obtain ⟨isF, M₁, M₂, hcs, heq, hn1, hn2⟩ := hspC hle hnd_cs u hu hutl
          exact ⟨isF, b ++ M₁, M₂, hcs, by simp [injectZ0, hw_c, heq, List.append_assoc],
            by simp only [List.mem_append, not_or]; exact ⟨fun hub => absurd (hb_ge u hub) (by omega), hn1⟩, hn2⟩
      · exact hbndC hle hnd_cs (l₀ ++ b) r₀ (lAcc ++ b) rAcc
          (fun x hx => ⟨by simp [(heqv x hx).1], (heqv x hx).2⟩)
          (fun u hu => by simp only [List.mem_append, not_or]
                          exact ⟨ht_cs u hu, fun hub => absurd (hb_ge u hub) (by have := hlt (u, true) hu; omega)⟩)
          hf_cs hb0
  | .spec L₁ D₁ R₁ :: tl, [], hge, _ =>
      ⟨rfl, rfl, fun hc => by simp [nivSpecs] at hc, id, fun _ _ => by simp [injectZ0],
       by simp only [injectZ0]; exact List.filter_eq_self.mpr fun x hx => by simp [hge x hx],
       fun _ _ u hu hm => absurd (hge u (by simpa [injectZ0] using hm)) (by omega),
       fun _ _ _ _ _ _ heqv _ _ hb0 =>
         nivBndOk_append_and_congr.2 (.spec L₁ D₁ R₁ :: tl) (curN ≤ ·) hge
           (fun x hx => ⟨(heqv x hx).1.symm, (heqv x hx).2.symm⟩) hb0⟩
  | .spec L₁ D₁ R₁ :: tl, (a, isF) :: cs', hge, hlt => by
      have ha_lt : a < curN := hlt (a, isF) List.mem_cons_self
      have hcs'_lt : ∀ p ∈ cs', p.1 < curN := fun p hp => hlt p (List.mem_cons_of_mem _ hp)
      have hhd_ge : ∀ x ∈ L₁ ++ D₁.map Prod.fst ++ R₁, curN ≤ x := fun x hx =>
        hge x (by rw [(niv_simps [] tl [] L₁ R₁ D₁).2.2.2.2]; exact List.mem_append_left _ hx)
      have htl_ge : ∀ x ∈ nivWord tl, curN ≤ x := fun x hx =>
        hge x (by rw [(niv_simps [] tl [] L₁ R₁ D₁).2.2.2.2]; exact List.mem_append_right _ hx)
      obtain ⟨hsL, hbL, hEqC, hndC, hmemC, hfge, hspC, hbndC⟩ := injectZ0_full curN tl cs' htl_ge hcs'_lt
      obtain ⟨⟨D', hsp_it, hD'_len⟩, hblk_it, hw_it_len, hw_it_cons, hw_it_mem, hflt_it, hfge_it,
        ⟨A₁, A₂, hw_it_split, ha_nA1, ha_nA2⟩, hnd_it⟩ := injectSpec_props isF ha_lt hhd_ge
      have hsp_cons : nivSpecs (injectSpec L₁ D₁ R₁ a isF :: injectZ0 tl cs') = D' :: nivSpecs (injectZ0 tl cs') := by
        simpa [nivSpecs] using (niv_simps [injectSpec L₁ D₁ R₁ a isF] (injectZ0 tl cs') [] [] [] []).2.2.1.trans
          (by simp [hsp_it])
      have hblk_cons : nivBlocks (injectSpec L₁ D₁ R₁ a isF :: injectZ0 tl cs') =
          nivBlocks [injectSpec L₁ D₁ R₁ a isF] ++ nivBlocks (injectZ0 tl cs') :=
        (niv_simps [injectSpec L₁ D₁ R₁ a isF] (injectZ0 tl cs') [] [] [] []).1
      have hw_orig_cons : nivWord (.spec L₁ D₁ R₁ :: tl) = (L₁ ++ D₁.map Prod.fst ++ R₁) ++ nivWord tl := by
        simpa [List.append_assoc] using (niv_simps [] tl [] L₁ R₁ D₁).2.2.2.2
      refine ⟨by dsimp [injectZ0]; rw [hsp_cons]; simp [nivSpecs, hsL],
        by dsimp [injectZ0]; rw [hblk_cons, List.length_append, hblk_it, hbL]
           conv_rhs => rw [nivBlocks_cons, List.length_append]
           rfl,
        fun hc => ?_, fun hnd blk hblk => ?_, fun hle x => ?_,
        by dsimp [injectZ0]; rw [hw_it_cons, hw_orig_cons, List.filter_append, hfge_it, hfge],
        fun hle hnd_cs u hu hm => ?_, fun hle hnd_cs l₀ r₀ lAcc rAcc heqv ht_cs hf_cs hb0 => ?_⟩
      · simp only [nivSpecs, List.length_cons, Nat.add_right_cancel_iff] at hc; obtain ⟨hwl, hsk, hflt⟩ := hEqC hc
        refine ⟨by dsimp [injectZ0]; rw [hw_it_cons, hw_orig_cons]; simp [hw_it_len, hwl]; omega,
          fun k hk S' hS' => ?_,
          by dsimp [injectZ0]; rw [hw_it_cons, List.filter_append, hflt_it, hflt]; rfl⟩
        dsimp [injectZ0] at hS'; rw [hsp_cons, List.mem_cons] at hS'; rcases hS' with rfl | htlS
        · rw [hD'_len, hk D₁ (by simp [nivSpecs])]
        · exact hsk k (fun S hS => hk S (List.mem_cons_of_mem _ hS)) S' htlS
      · dsimp [injectZ0] at hblk; rw [hblk_cons, List.mem_append] at hblk; rcases hblk with h1 | h2
        · exact hnd_it (hnd L₁ (by simp [nivBlocks, nivItemBlocks]))
            (hnd _ (by simp [nivBlocks, nivItemBlocks])) (hnd R₁ (by simp [nivBlocks, nivItemBlocks])) blk h1
        · exact hndC (fun b hb => hnd b (by rw [nivBlocks_cons]; exact List.mem_append_right _ hb)) blk h2
      · simp only [nivSpecs, List.length_cons, Nat.add_le_add_iff_right] at hle
        dsimp [injectZ0]; rw [hw_it_cons, hw_orig_cons]
        simp only [List.mem_append, hw_it_mem, hmemC hle x, List.map_cons, List.mem_cons]
        exact ⟨fun | Or.inl (Or.inl h) => Or.inl (Or.inl h) | Or.inl (Or.inr h) => Or.inr (Or.inl h)
                   | Or.inr (Or.inl h) => Or.inl (Or.inr h) | Or.inr (Or.inr h) => Or.inr (Or.inr h),
               fun | Or.inl (Or.inl h) => Or.inl (Or.inl h) | Or.inl (Or.inr h) => Or.inr (Or.inl h)
                   | Or.inr (Or.inl h) => Or.inl (Or.inr h) | Or.inr (Or.inr h) => Or.inr (Or.inr h)⟩
      · simp only [nivSpecs, List.length_cons, Nat.add_le_add_iff_right] at hle
        rw [List.map_cons, List.nodup_cons] at hnd_cs; dsimp [injectZ0] at hm ⊢; rw [hw_it_cons] at hm ⊢
        rcases List.mem_append.mp hm with hu_hd | hu_tl
        · rcases (hw_it_mem u).mp hu_hd with hge_u | rfl
          · exact absurd (hhd_ge u hge_u) (by omega)
          · have hu_ntl : u ∉ nivWord (injectZ0 tl cs') := fun h => by
              rcases (hmemC hle u).mp h with h1 | h2
              · exact absurd (htl_ge u h1) (by omega)
              · exact hnd_cs.1 h2
            exact ⟨isF, A₁, A₂ ++ nivWord (injectZ0 tl cs'), List.mem_cons_self,
              by rw [hw_it_split]; simp [List.append_assoc], ha_nA1, by simp [ha_nA2, hu_ntl]⟩
        · obtain ⟨bF, M₁, M₂, hcs', heq, hn1, hn2⟩ := hspC hle hnd_cs.2 u hu hu_tl
          have hua : u ≠ a := fun hEq => hnd_cs.1 (hEq ▸ List.mem_map.mpr ⟨(u, bF), hcs', rfl⟩)
          have hu_nW : u ∉ nivWord [injectSpec L₁ D₁ R₁ a isF] := fun h =>
            ((hw_it_mem u).mp h).elim (fun h1 => absurd (hhd_ge u h1) (by omega)) hua
          exact ⟨bF, nivWord [injectSpec L₁ D₁ R₁ a isF] ++ M₁, M₂, List.mem_cons_of_mem _ hcs',
            by simp [heq, List.append_assoc], by simp [hu_nW, hn1], hn2⟩
      · simp only [nivSpecs, List.length_cons, Nat.add_le_add_iff_right] at hle
        rw [List.map_cons, List.nodup_cons] at hnd_cs; rcases hb0 with ⟨hD1_nd, hD1_t, hD1_f, htl_b⟩
        have ha_nL : a ∉ L₁ := fun h => by have := hhd_ge a (by simp [h]); omega
        have ha_nD : a ∉ D₁.map Prod.fst := fun h => by have := hhd_ge a (by simp [h]); omega
        have ha_nR : a ∉ R₁ := fun h => by have := hhd_ge a (by simp [h]); omega
        have hD1_ge : ∀ u b_u, (u, b_u) ∈ D₁ → curN ≤ u := fun u _ hu => hhd_ge u (by simp [List.mem_map_of_mem hu])
        have hrec : ∀ W' : List Nat, (∀ x, x ∈ W' ↔ x ∈ L₁ ++ D₁.map Prod.fst ++ R₁ ∨ x = a) →
            NivBndOk (lAcc ++ W') rAcc (injectZ0 tl cs') := fun W' hW' =>
          hbndC hle hnd_cs.2 (l₀ ++ L₁ ++ D₁.map Prod.fst ++ R₁) r₀ (lAcc ++ W') rAcc
            (fun x hx => ⟨by have hxa : x ≠ a := (by omega)
                             simp only [List.mem_append, hW', (heqv x hx).1, hxa, or_false, or_assoc], (heqv x hx).2⟩)
            (fun u hu hm => by
              have hu_lt := hcs'_lt (u, true) hu
              have hua : u ≠ a := fun hEq => hnd_cs.1 (hEq ▸ List.mem_map.mpr ⟨(u, true), hu, rfl⟩)
              rcases List.mem_append.mp hm with hl | hw'
              · exact ht_cs u (List.mem_cons_of_mem _ hu) hl
              · exact ((hW' u).mp hw').elim (fun h1 => absurd (hhd_ge u h1) (by omega)) hua)
            (fun u hu => hf_cs u (List.mem_cons_of_mem _ hu)) htl_b
        dsimp [injectZ0, injectSpec]
        cases isF <;> simp only [Bool.false_eq_true, ↓reduceIte, NivBndOk, List.map_cons, List.map_append]
        · have hr := hrec ((L₁ ++ [a]) ++ (a :: D₁.map Prod.fst) ++ R₁) (fun x => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
            exact ⟨fun h => by rcases h with (((h | h) | (h | h)) | h) <;> simp [h],
              fun h => by rcases h with (((h | h) | h) | h) <;> simp [h]⟩)
          refine ⟨by simp [List.nodup_cons, ha_nD, hD1_nd], fun u hu hm => ?_, fun u hu hm => ?_,
            by simpa [List.append_assoc] using hr⟩
          · rcases List.mem_cons.mp hu with hEq | hu1
            · simp at hEq
            · have huge := hD1_ge u true hu1; simp only [List.mem_append, List.mem_singleton] at hm
              rcases hm with hl | hwL | rfl
              · exact hD1_t u hu1 (List.mem_append_left _ (((heqv u huge).1).mp hl))
              · exact hD1_t u hu1 (List.mem_append_right _ hwL)
              · omega
          · simp only [List.mem_append, hmemC hle] at hm; rcases List.mem_cons.mp hu with hEq | hu1
            · rcases Prod.mk.inj hEq with ⟨rfl, _⟩; rcases hm with (huR | hu_tl | hu_cs') | hur
              · exact ha_nR huR
              · exact absurd (htl_ge u hu_tl) (by omega)
              · exact hnd_cs.1 hu_cs'
              · exact hf_cs u List.mem_cons_self hur
            · have huge := hD1_ge u false hu1; rcases hm with (huR | hu_tl | hu_cs') | hur
              · exact hD1_f u hu1 (by simp [huR])
              · exact hD1_f u hu1 (by simp [hu_tl])
              · rcases List.mem_map.mp hu_cs' with ⟨p, hp, rfl⟩; exact absurd (hcs'_lt p hp) (by omega)
              · exact hD1_f u hu1 (by simp [((heqv u huge).2).mp hur])
        · have hr := hrec (L₁ ++ (D₁.map Prod.fst ++ [a]) ++ (a :: R₁)) (fun x => by
            simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
            exact ⟨fun h => by rcases h with ((h | (h | h)) | (h | h)) <;> simp [h],
              fun h => by rcases h with (((h | h) | h) | h) <;> simp [h]⟩)
          refine ⟨List.nodup_append.mpr ⟨hD1_nd, List.nodup_singleton a,
            fun x hx y hy hEq => ha_nD (by rw [← List.mem_singleton.mp hy, ← hEq]; exact hx)⟩,
            fun u hu hm => ?_, fun u hu hm => ?_, by simpa [List.append_assoc] using hr⟩
          · rcases List.mem_append.mp hu with hu1 | hEq
            · have huge := hD1_ge u true hu1; rcases List.mem_append.mp hm with hl | hL
              · exact hD1_t u hu1 (List.mem_append_left _ (((heqv u huge).1).mp hl))
              · exact hD1_t u hu1 (List.mem_append_right _ hL)
            · rcases Prod.mk.inj (List.mem_singleton.mp hEq) with ⟨rfl, _⟩
              exact (List.mem_append.mp hm).elim (ht_cs u List.mem_cons_self) ha_nL
          · rcases List.mem_append.mp hu with hu1 | hEq
            · have huge := hD1_ge u false hu1
              simp only [List.cons_append, List.mem_cons, List.mem_append, hmemC hle u] at hm
              rcases hm with rfl | ((huR | hu_tl | hu_cs') | hur)
              · omega
              · exact hD1_f u hu1 (by simp [huR])
              · exact hD1_f u hu1 (by simp [hu_tl])
              · rcases List.mem_map.mp hu_cs' with ⟨p, hp, rfl⟩; exact absurd (hcs'_lt p hp) (by omega)
              · exact hD1_f u hu1 (by simp [((heqv u huge).2).mp hur])
            · simp at hEq

/-- One-hole substitution: replacing a single `spec L D R` in `pre ++ .spec L D R :: post` by
`.reg L :: injectZ0 (shiftNiv curN Z0) D ++ [.reg R]` preserves `NivValid`. -/
theorem nivValid_subst_one_spec {curN N0 : Nat} {pre post : List NivItem}
    {L R : List Nat} {D : List (Nat × Bool)} {Z0 : List NivItem}
    (hcur : NivValid curN (pre ++ .spec L D R :: post))
    (hZ0 : NivValid N0 Z0) (hlenD : D.length = (nivSpecs Z0).length) :
    NivValid (curN + N0) (pre ++ (.reg L :: injectZ0 (shiftNiv curN Z0) D ++ [.reg R]) ++ post) := by
  let Z0s := shiftNiv curN Z0; let mid := injectZ0 Z0s D
  obtain ⟨hZ0s_blk, hZ0s_wrd, hZ0s_sp, _, hZ0s_bnd0⟩ := shiftNiv_full curN Z0
  have hZ0s_ge : ∀ x ∈ nivWord Z0s, curN ≤ x := fun x hx => by
    rw [hZ0s_wrd, List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; omega
  have hZ0s_lt : ∀ x ∈ nivWord Z0s, x < curN + N0 := fun x hx => by
    rw [hZ0s_wrd, List.mem_map] at hx; rcases hx with ⟨x₀, hx₀, rfl⟩; have := hZ0.lt_N x₀ hx₀; omega
  have hZ0s_nd : IsNodupBlocked (nivBlocks Z0s) := fun b hb => by
    rw [hZ0s_blk, List.mem_map] at hb; rcases hb with ⟨b₀, hb₀, rfl⟩
    exact (hZ0.nodup b₀ hb₀).map (fun _ _ h => by omega)
  have hZ0s_alt : IsAltFree 3 (nivWord Z0s) := hZ0s_wrd ▸ hZ0.altFree.map_of_injective (fun _ _ h => by omega)
  have hw_orig : nivWord (pre ++ .spec L D R :: post) =
      (nivWord pre ++ L) ++ D.map Prod.fst ++ (R ++ nivWord post) := by
    simp [(niv_simps pre _ [] [] [] []).2.1, (niv_simps [] post [] L R D).2.2.2.2, List.append_assoc]
  have hw_new : nivWord (pre ++ (.reg L :: mid ++ [.reg R]) ++ post) =
      (nivWord pre ++ L) ++ nivWord mid ++ (R ++ nivWord post) := by
    simp [nivWord, nivBlocks, nivItemBlocks, List.append_assoc]
  have hLeft_lt : ∀ x ∈ nivWord pre ++ L, x < curN := fun x hx =>
    hcur.lt_N x (by rw [hw_orig]; exact List.mem_append_left _ (List.mem_append_left _ hx))
  have hD_lt : ∀ p ∈ D, p.1 < curN := fun p hp =>
    hcur.lt_N p.1 (by rw [hw_orig]; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hp)))
  have hRight_lt : ∀ x ∈ R ++ nivWord post, x < curN := fun x hx =>
    hcur.lt_N x (by rw [hw_orig]; exact List.mem_append_right _ hx)
  obtain ⟨hbnd_pre, hbnd_sp⟩ := (nivBndOk_append_and_congr.1 pre (.spec L D R :: post) [] []).mp hcur.bnd
  simp only [List.nil_append, List.append_nil, NivBndOk] at hbnd_pre hbnd_sp
  rcases hbnd_sp with ⟨hD_nd, hD_t, hD_f, hbnd_post⟩
  have hlenDs : D.length = (nivSpecs Z0s).length := hlenD.trans hZ0s_sp.symm
  obtain ⟨_, _, hEqC, hmid_nd0, hmid_mem0, hfge, hspC, hbndC⟩ := injectZ0_full curN Z0s D hZ0s_ge hD_lt
  have hmid_mem : ∀ x, x ∈ nivWord mid ↔ x ∈ nivWord Z0s ∨ x ∈ D.map Prod.fst := hmid_mem0 (Nat.le_of_eq hlenDs)
  let W_L := nivWord pre ++ L; let W_R := R ++ nivWord post
  change ∀ x ∈ W_L, x < curN at hLeft_lt; change ∀ x ∈ W_R, x < curN at hRight_lt
  change nivWord (pre ++ .spec L D R :: post) = W_L ++ D.map Prod.fst ++ W_R at hw_orig
  change nivWord (pre ++ (.reg L :: mid ++ [.reg R]) ++ post) = W_L ++ nivWord mid ++ W_R at hw_new
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro blk hblk; have horig_blks := hcur.nodup
    rw [show nivBlocks (pre ++ .spec L D R :: post) = nivBlocks pre ++ [L, D.map Prod.fst, R] ++ nivBlocks post by
      simp [nivBlocks, nivItemBlocks, List.append_assoc]] at horig_blks
    rw [show nivBlocks (pre ++ (.reg L :: mid ++ [.reg R]) ++ post) =
      nivBlocks pre ++ (L :: nivBlocks mid ++ [R]) ++ nivBlocks post by
      simp [nivBlocks, nivItemBlocks, List.append_assoc]] at hblk
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hblk
    rcases hblk with (hb_pre | ((rfl | hb_mid) | rfl)) | hb_post
    · exact horig_blks blk (by simp [hb_pre])
    · exact horig_blks blk (by simp)
    · exact hmid_nd0 hZ0s_nd blk hb_mid
    · exact horig_blks blk (by simp)
    · exact horig_blks blk (by simp [hb_post])
  · rw [hw_new]; intro x y hxy hsub; change [x, y, x, y, x].Sublist (W_L ++ nivWord mid ++ W_R) at hsub
    have hcross : ∀ (u v : Nat), u < curN → curN ≤ v →
        [x, y, x, y, x].filter (pairPred u v) = [x, y, x, y, x] → False := by
      intro u v hu_lt hv_ge h5; have hf := hsub.filter (pairPred u v)
      rw [h5, show (W_L ++ nivWord mid ++ W_R).filter (pairPred u v) =
        W_L.filter (pairPred u v) ++ (nivWord mid).filter (pairPred u v) ++ W_R.filter (pairPred u v) by
        rw [List.filter_append, List.filter_append]] at hf
      have hL_u : ∀ z ∈ W_L.filter (pairPred u v), z = u := fun z hz =>
        (of_decide_eq_true (List.mem_filter.mp hz).2).resolve_right fun h => by
          have := hLeft_lt z (List.mem_filter.mp hz).1; omega
      have hR_u : ∀ z ∈ W_R.filter (pairPred u v), z = u := fun z hz =>
        (of_decide_eq_true (List.mem_filter.mp hz).2).resolve_right fun h => by
          have := hRight_lt z (List.mem_filter.mp hz).1; omega
      by_cases hum : u ∈ nivWord mid
      · obtain ⟨isF, M₁, M₂, huD, hmid_eq, hun1, hun2⟩ := hspC (Nat.le_of_eq hlenDs) hD_nd u hu_lt hum
        have hM1_v : ∀ z ∈ M₁.filter (pairPred u v), z = v := fun z hz =>
          (of_decide_eq_true (List.mem_filter.mp hz).2).resolve_left fun h => hun1 (h ▸ (List.mem_filter.mp hz).1)
        have hM2_v : ∀ z ∈ M₂.filter (pairPred u v), z = v := fun z hz =>
          (of_decide_eq_true (List.mem_filter.mp hz).2).resolve_left fun h => hun2 (h ▸ (List.mem_filter.mp hz).1)
        have huu_u : ∀ z ∈ ([u, u] : List Nat).filter (pairPred u v), z = u := fun z hz => by
          simpa using (List.mem_filter.mp hz).1
        rw [show (nivWord mid).filter (pairPred u v) = M₁.filter (pairPred u v) ++
          ([u, u] : List Nat).filter (pairPred u v) ++ M₂.filter (pairPred u v) by
          rw [show nivWord mid = M₁ ++ [u, u] ++ M₂ from hmid_eq, List.filter_append, List.filter_append]] at hf
        cases isF
        · rw [(List.filter_eq_nil_iff (l := W_R).mpr fun z hz => by
            simp only [pairPred, decide_eq_true_eq, not_or]
            exact ⟨fun h => hD_f u huD (h ▸ hz), fun h => by have := hRight_lt z hz; omega⟩), List.append_nil] at hf
          exact not_alt5_of_four_runs hxy hL_u hM1_v huu_u hM2_v (by simpa [List.append_assoc] using hf)
        · rw [(List.filter_eq_nil_iff (l := W_L).mpr fun z hz => by
            simp only [pairPred, decide_eq_true_eq, not_or]
            exact ⟨fun h => hD_t u huD (h ▸ hz), fun h => by have := hLeft_lt z hz; omega⟩), List.nil_append] at hf
          exact not_alt5_of_four_runs hxy hM1_v huu_u hM2_v hR_u (by simpa [List.append_assoc] using hf)
      · have hM_v : ∀ z ∈ (nivWord mid).filter (pairPred u v), z = v := fun z hz =>
          (of_decide_eq_true (List.mem_filter.mp hz).2).resolve_left fun h => hum (h ▸ (List.mem_filter.mp hz).1)
        exact not_alt5_of_four_runs hxy hL_u hM_v hR_u (c₄ := u) (R₄ := [])
          (fun _ h => by simp at h) (by simpa [List.append_assoc] using hf)
    by_cases hx : x < curN <;> by_cases hy : y < curN
    · have hf := hsub.filter (fun z => decide (z < curN))
      rw [show [x, y, x, y, x].filter (fun z => decide (z < curN)) = [x, y, x, y, x] by simp [hx, hy],
        List.filter_append, List.filter_append, (hEqC hlenDs).2.2,
        List.filter_eq_self.mpr (fun z hz => by simp [hLeft_lt z hz]),
        List.filter_eq_self.mpr (fun z hz => by simp [hRight_lt z hz]), List.append_assoc] at hf
      have hc := IsAdjFree.sublist_compressAdj _ _ (by simp [IsAdjFree, hxy, hxy.symm]) hf
      rw [compressAdj_append_congr_right _ (compressAdj_dupEach_append _ _), ← List.append_assoc] at hc
      exact hcur.altFree x y hxy (hw_orig ▸ hc.trans (compressAdj_sublist _))
    · exact hcross x y hx (Nat.not_lt.mp hy) (by simp [pairPred])
    · exact hcross y x hy (Nat.not_lt.mp hx) (by simp [pairPred])
    · have hf := hsub.filter (fun z => decide (curN ≤ z))
      rw [show [x, y, x, y, x].filter (fun z => decide (curN ≤ z)) = [x, y, x, y, x] by
            simp [Nat.not_lt.mp hx, Nat.not_lt.mp hy],
        List.filter_append, List.filter_append, hfge,
        List.filter_eq_nil_iff.mpr (fun z hz => by have := hLeft_lt z hz; simp; omega),
        List.filter_eq_nil_iff.mpr (fun z hz => by have := hRight_lt z hz; simp; omega),
        List.nil_append, List.append_nil] at hf
      exact hZ0s_alt x y hxy hf
  · rw [hw_new]; intro x hx; simp only [List.mem_append, hmid_mem] at hx; rcases hx with (hL | (hZ | hD_in)) | hR
    · have := hLeft_lt x hL; omega
    · exact hZ0s_lt x hZ
    · rcases List.mem_map.mp hD_in with ⟨p, hp, rfl⟩; have := hD_lt p hp; omega
    · have := hRight_lt x hR; omega
  · have heqv_mid : ∀ x < curN, x ∈ nivWord mid ↔ x ∈ D.map Prod.fst := fun x hx => by
      rw [hmid_mem]; exact ⟨fun h => h.resolve_left fun hz => by have := hZ0s_ge x hz; omega, Or.inr⟩
    rw [List.append_assoc]; refine (nivBndOk_append_and_congr.1 pre _ [] []).mpr ⟨?_, ?_⟩
    · refine nivBndOk_append_and_congr.2 pre (· < curN) (fun x hx => hLeft_lt x (List.mem_append_left _ hx))
        (fun x hx => ⟨Iff.rfl, ?_⟩) hbnd_pre
      rw [show nivWord (.spec L D R :: post) = L ++ D.map Prod.fst ++ W_R by
          simp [W_R, (niv_simps [] post [] L R D).2.2.2.2, List.append_assoc], List.append_nil,
        show nivWord ((.reg L :: mid ++ [.reg R]) ++ post) = L ++ nivWord mid ++ W_R by
          simp [W_R, nivWord, nivBlocks, nivItemBlocks, List.append_assoc]]
      simp [List.mem_append, heqv_mid x hx]
    · simp only [List.nil_append, List.cons_append, NivBndOk]; rw [List.append_assoc]
      refine (nivBndOk_append_and_congr.1 mid (.reg R :: post) _ []).mpr ⟨?_, ?_⟩
      · rw [show nivWord (.reg R :: post) ++ [] = W_R by simp [W_R, (niv_simps [] post R [] [] []).2.2.2.1]]
        exact hbndC (Nat.le_of_eq hlenDs) hD_nd W_L W_R W_L W_R (fun _ _ => ⟨Iff.rfl, Iff.rfl⟩) hD_t hD_f
          (by simpa using hZ0s_bnd0 [] [] W_L W_R hLeft_lt hRight_lt hZ0.bnd)
      · exact nivBndOk_append_and_congr.2 post (· < curN) (fun x hx => hRight_lt x (List.mem_append_right _ hx))
          (fun x hx => ⟨by simp [List.mem_append, heqv_mid x hx], Iff.rfl⟩) hbnd_post

/-- Inductive specification of `expandZs curN N0 Z0 todo` given a valid `Z0` with `f` specs of length `w0`. -/
theorem expandZs_spec {N0 f w0 : Nat} {Z0 : List NivItem}
    (hZ0_sp : (nivSpecs Z0).length = f) (hZ0_Dlen : ∀ D ∈ nivSpecs Z0, D.length = w0) (hZ0_val : NivValid N0 Z0) :
    ∀ (todo done : List NivItem) (curN : Nat), (∀ D ∈ nivSpecs todo, D.length = f) → NivValid curN (done ++ todo) →
      let k := (nivSpecs todo).length
      (nivSpecs (expandZs curN N0 Z0 todo)).length = k * f ∧
      (∀ D' ∈ nivSpecs (expandZs curN N0 Z0 todo), D'.length = w0 + 1) ∧
      (nivBlocks (expandZs curN N0 Z0 todo)).length + k = (nivBlocks todo).length + k * (nivBlocks Z0).length ∧
      (nivWord (expandZs curN N0 Z0 todo)).length = (nivWord todo).length + k * f + k * (nivWord Z0).length ∧
      NivValid (curN + k * N0) (done ++ expandZs curN N0 Z0 todo)
  | [], _, _, _, hval => by simpa [expandZs, nivSpecs, nivBlocks, nivWord] using hval
  | .reg b :: rest, done, curN, hD_todo, hval => by
      obtain ⟨h1, h2, h3, h4, h5⟩ := expandZs_spec hZ0_sp hZ0_Dlen hZ0_val rest (done ++ [.reg b]) curN
        hD_todo (by simpa using hval)
      refine ⟨h1, h2, ?_, ?_, by simpa [expandZs, nivSpecs, List.append_assoc] using h5⟩
      · dsimp only [expandZs, nivSpecs]; rw [nivBlocks_cons, nivBlocks_cons, List.length_append, List.length_append]
        dsimp [nivItemBlocks]; omega
      · dsimp only [expandZs, nivSpecs]
        rw [(niv_simps [] _ b [] [] []).2.2.2.1, (niv_simps [] rest b [] [] []).2.2.2.1,
          List.length_append, List.length_append]; omega
  | .spec L D R :: rest, done, curN, hD_todo, hval => by
      have hDf : D.length = f := hD_todo D (by simp [nivSpecs])
      obtain ⟨hZ0s_blk, hZ0s_wrd, hZ0s_sp, hZ0s_k, _⟩ := shiftNiv_full curN Z0
      have hZ0s_ge : ∀ x ∈ nivWord (shiftNiv curN Z0), curN ≤ x := fun _ hx => by
        rw [hZ0s_wrd, List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; omega
      have hD_lt : ∀ p ∈ D, p.1 < curN := fun p hp => hval.lt_N p.1 (by
        rw [(niv_simps done _ [] [] [] []).2.1, (niv_simps [] rest [] L R D).2.2.2.2]
        simp [List.mem_append, List.mem_map_of_mem hp])
      obtain ⟨hinj_sp, hinj_blk, hinj_eq, _, _, _, _, _⟩ := injectZ0_full curN (shiftNiv curN Z0) D hZ0s_ge hD_lt
      obtain ⟨hinj_wrd, hinj_Dlen, _⟩ := hinj_eq ((hDf.trans hZ0_sp.symm).trans hZ0s_sp.symm)
      obtain ⟨ih1, ih2, ih3, ih4, ih5⟩ := expandZs_spec hZ0_sp hZ0_Dlen hZ0_val rest
        (done ++ (.reg L :: injectZ0 (shiftNiv curN Z0) D ++ [.reg R])) (curN + N0)
        (fun E hE => hD_todo E (List.mem_cons_of_mem _ hE))
        (nivValid_subst_one_spec hval hZ0_val (hDf.trans hZ0_sp.symm))
      have hkr : (nivSpecs (.spec L D R :: rest)).length = (nivSpecs rest).length + 1 := rfl
      refine ⟨by dsimp only [expandZs]; rw [hkr, List.cons_append, nivSpecs, (niv_simps _ _ [] [] [] []).2.2.1,
                   List.length_append, hinj_sp, hZ0s_sp, hZ0_sp]; dsimp only [nivSpecs]
                 rw [ih1, Nat.add_mul, Nat.one_mul, Nat.add_comm],
        fun D' hD' => by
          dsimp only [expandZs] at hD'
          rw [List.cons_append, nivSpecs, (niv_simps _ _ [] [] [] []).2.2.1, List.mem_append] at hD'
          exact hD'.elim (hinj_Dlen w0 (hZ0s_k w0 hZ0_Dlen) D') (ih2 D'), ?_, ?_,
        by rw [hkr, (by ring : curN + ((nivSpecs rest).length + 1) * N0 = (curN + N0) + (nivSpecs rest).length * N0)]
           simpa [expandZs, List.append_assoc] using ih5⟩
      · dsimp only [expandZs]; rw [hkr, List.cons_append, nivBlocks_cons, (niv_simps _ _ [] [] [] []).1,
          nivBlocks_cons, nivBlocks_cons, List.length_append, List.length_append, List.length_append,
          List.length_append, hinj_blk, show (nivBlocks (shiftNiv curN Z0)).length = (nivBlocks Z0).length by
            rw [hZ0s_blk, List.length_map], Nat.add_mul, Nat.one_mul]
        dsimp only [nivItemBlocks]; simp only [List.length_cons, List.length_nil]; omega
      · dsimp only [expandZs]; rw [hkr, List.cons_append, (niv_simps [] _ L [] [] []).2.2.2.1,
          (niv_simps _ _ [] [] [] []).2.1, (niv_simps [] _ R [] [] []).2.2.2.1, (niv_simps [] rest [] L R D).2.2.2.2,
          List.length_append, List.length_append, List.length_append, List.length_append, List.length_append,
          List.length_append, List.length_map, hinj_wrd,
          show (nivWord (shiftNiv curN Z0)).length = (nivWord Z0).length by rw [hZ0s_wrd, List.length_map],
          hDf, Nat.add_mul, Nat.one_mul, Nat.add_mul, Nat.one_mul]; omega

/-- Complete specification and numerical recurrences for `(N, Z) = nivBuild d m`. -/
theorem nivBuild_spec :
    ∀ d m : Nat,
      1 ≤ (nivBuild d m).1 ∧ 2 * (nivBuild d m).1 = (m + 1) * nivS3 d m ∧
      (nivSpecs (nivBuild d m).2).length = nivS3 d m ∧
      (∀ D ∈ nivSpecs (nivBuild d m).2, D.length = m + 1) ∧
      (nivBlocks (nivBuild d m).2).length + 4 * d ≤ (3 * d + 3) * nivS3 d m ∧
      (nivWord (nivBuild d m).2).length = (2 * d + 3) * (nivBuild d m).1 ∧
      NivValid (nivBuild d m).1 (nivBuild d m).2
  | 0, m => by
      unfold nivBuild; dsimp only
      have hfst1 : ((List.range (m + 1)).map (fun x => (x, true))).map Prod.fst = List.range (m + 1) := by
        rw [List.map_map]; exact List.map_id _
      have hfst2 : ((List.range (m + 1)).map (fun x => (x, false))).map Prod.fst = List.range (m + 1) := by
        rw [List.map_map]; exact List.map_id _
      have hw : nivWord [.spec [] ((List.range (m + 1)).map (fun x => (x, true))) (List.range (m + 1)).reverse,
          .spec [] ((List.range (m + 1)).map (fun x => (x, false))) []] =
          List.range (m + 1) ++ (List.range (m + 1)).reverse ++ List.range (m + 1) := by
        simp [nivWord, nivBlocks, nivItemBlocks, hfst1, hfst2, List.append_assoc]
      refine ⟨by omega, by simp [nivS3]; omega, by simp [nivSpecs, nivS3],
        fun D hD => by simp only [nivSpecs, List.mem_cons, List.not_mem_nil, or_false] at hD
                       rcases hD with rfl | rfl <;> simp,
        by simp [nivBlocks, nivItemBlocks, nivS3], by rw [hw]; simp; omega, ⟨?_, ?_, ?_, ?_⟩⟩
      · intro b hb; simp only [nivBlocks, List.flatMap_cons, List.flatMap_nil, nivItemBlocks, hfst1, hfst2,
          List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [List.nodup_range, List.nodup_reverse]
      · rw [hw]; intro x y hxy hsub
        change [x, y, x, y, x].Sublist
          (List.range (m + 1) ++ (List.range (m + 1)).reverse ++ List.range (m + 1)) at hsub
        let a := min x y; let b := max x y
        let A := ((List.range (m + 1)).take b).filter (pairPred x y)
        let B := ((List.range (m + 1)).drop b).filter (pairPred x y)
        have hA : ∀ z ∈ A, z = a := fun z hz => by
          obtain ⟨hz_tk, hxy_z⟩ := List.mem_filter.mp hz; obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hz_tk
          rw [List.length_take] at hidx; rw [List.getElem_take, List.getElem_range] at hget; subst hget
          rcases of_decide_eq_true hxy_z with rfl | rfl <;> (dsimp [a, b] at hidx ⊢; omega)
        have hB : ∀ z ∈ B, z = b := fun z hz => by
          obtain ⟨hz_dp, hxy_z⟩ := List.mem_filter.mp hz; obtain ⟨idx, _, hget⟩ := List.getElem_of_mem hz_dp
          rw [List.getElem_drop, List.getElem_range] at hget
          rcases of_decide_eq_true hxy_z with rfl | rfl <;> (dsimp [a, b] at hget ⊢; omega)
        have hrng : (List.range (m + 1)).filter (pairPred x y) = A ++ B := by
          conv_lhs => rw [← List.take_append_drop b (List.range (m + 1)), List.filter_append]
        have hf := hsub.filter (pairPred x y)
        rw [show [x, y, x, y, x].filter (pairPred x y) = [x, y, x, y, x] by simp [pairPred],
          List.filter_append, List.filter_append, hrng, List.filter_reverse, hrng, List.reverse_append,
          show (A ++ B) ++ (B.reverse ++ A.reverse) ++ (A ++ B) = A ++ (B ++ B.reverse) ++ (A.reverse ++ A) ++ B by
            simp [List.append_assoc]] at hf
        exact not_alt5_of_four_runs hxy hA
          (fun z hz => (List.mem_append.mp hz).elim (hB z) fun h => hB z (List.mem_reverse.mp h))
          (fun z hz => (List.mem_append.mp hz).elim (fun h => hA z (List.mem_reverse.mp h)) (hA z)) hB hf
      · rw [hw]; intro x hx; simp only [List.mem_append, List.mem_reverse, List.mem_range] at hx
        rcases hx with (h | h) | h <;> exact h
      · simp only [NivBndOk, hfst1, hfst2, List.nodup_range, true_and, List.nil_append,
          List.append_nil, nivWord, nivBlocks, List.flatMap_nil, List.flatten_nil]
        exact ⟨fun _ _ h => by simp at h, fun _ h _ => by simp at h,
          fun _ h _ => by simp at h, fun _ _ h => by simp at h, trivial⟩
  | d + 1, 0 => by
      unfold nivBuild; dsimp only; let rep := List.replicate (2 * (d + 1)) (NivItem.reg [0])
      have hrep : nivSpecs rep = [] ∧ nivBlocks rep = List.replicate (2 * (d + 1)) [0] ∧
          nivWord rep = List.replicate (2 * (d + 1)) 0 ∧ ∀ l r, NivBndOk l r rep := by
        dsimp [rep]; generalize 2 * (d + 1) = k; induction k with
        | zero => exact ⟨rfl, rfl, rfl, fun _ _ => trivial⟩
        | succ k ih => exact ⟨by rw [List.replicate_succ]; exact ih.1,
            by rw [List.replicate_succ, nivBlocks_cons, ih.2.1]; rfl,
            by rw [List.replicate_succ, (niv_simps [] _ [0] [] [] []).2.2.2.1, ih.2.2.1]; rfl,
            fun l r => by rw [List.replicate_succ]; exact ih.2.2.2 (l ++ [0]) r⟩
      have hsp_all : nivSpecs ([.spec [] [(0, true)] [0]] ++ rep ++ [.spec [] [(0, false)] []]) =
          [[(0, true)], [(0, false)]] := by simp [(niv_simps _ _ [] [] [] []).2.2.1, hrep.1, nivSpecs]
      have hblk_len : (nivBlocks ([.spec [] [(0, true)] [0]] ++ rep ++ [.spec [] [(0, false)] []])).length =
          2 * (d + 1) + 6 := by
        rw [(niv_simps _ _ [] [] [] []).1, (niv_simps _ _ [] [] [] []).1, hrep.2.1]; simp [nivBlocks, nivItemBlocks]
      have hw_all : nivWord ([.spec [] [(0, true)] [0]] ++ rep ++ [.spec [] [(0, false)] []]) =
          [0, 0] ++ List.replicate (2 * (d + 1)) 0 ++ [0] := by
        rw [(niv_simps _ _ [] [] [] []).2.1, (niv_simps _ _ [] [] [] []).2.1, hrep.2.2.1]
        simp [nivWord, nivBlocks, nivItemBlocks]
      refine ⟨Nat.le_refl 1, by simp [nivS3], by rw [hsp_all]; simp [nivS3],
        (fun D hD => by rw [hsp_all] at hD; simp only [List.mem_cons, List.not_mem_nil, or_false] at hD
                        rcases hD with rfl | rfl <;> rfl),
        by rw [hblk_len]; simp [nivS3]; omega, by rw [hw_all]; simp, ⟨?_, ?_, ?_, ?_⟩⟩
      · intro b hb; rw [(niv_simps _ _ [] [] [] []).1, (niv_simps _ _ [] [] [] []).1, hrep.2.1] at hb
        simp only [nivBlocks, nivItemBlocks, List.flatMap_singleton, List.mem_append,
          List.mem_replicate, List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with ((rfl | rfl | rfl) | ⟨_, rfl⟩) | (rfl | rfl | rfl) <;> simp
      · rw [hw_all]; intro x y hxy hsub
        have hx0 : x = 0 := by simpa using hsub.subset (show x ∈ x :: y :: altWord x y 3 from List.mem_cons_self)
        have hy0 : y = 0 := by
          simpa using hsub.subset (show y ∈ x :: y :: altWord x y 3 from List.mem_cons_of_mem x List.mem_cons_self)
        exact hxy (hx0.trans hy0.symm)
      · rw [hw_all]; intro x hx; simp at hx; omega
      · rw [List.append_assoc]
        exact (nivBndOk_append_and_congr.1 [.spec [] [(0, true)] [0]] _ [] []).mpr
          ⟨by simp [NivBndOk], (nivBndOk_append_and_congr.1 rep _ _ []).mpr
            ⟨hrep.2.2.2 _ _, by simp [NivBndOk, nivWord, nivBlocks]⟩⟩
  | d + 1, m + 1 => by
      let f := nivS3 (d + 1) m; let g := nivS3 d (f - 1); have hf2 := (nivS3_ge_two_and_even (d + 1) m).1
      have hg2 := (nivS3_ge_two_and_even d (f - 1)).1
      have ih0 := nivBuild_spec (d + 1) m; have ihs := nivBuild_spec d (f - 1)
      rcases h0_eq : nivBuild (d + 1) m with ⟨N0, Z0⟩; rcases hs_eq : nivBuild d (f - 1) with ⟨Ns, Zs⟩
      rw [h0_eq] at ih0; rw [hs_eq] at ihs; dsimp only at ih0 ihs
      rcases ih0 with ⟨hN0_pos, h2N0, hZ0_sp, hZ0_Dlen, hZ0_blk, hZ0_wrd, hZ0_val⟩
      rcases ihs with ⟨hNs_pos, h2Ns, hZs_sp, hZs_Dlen, hZs_blk, hZs_wrd, hZs_val⟩
      rw [(by omega : (f - 1) + 1 = f)] at h2Ns hZs_Dlen; unfold nivBuild; dsimp only; rw [h0_eq, hs_eq]; dsimp only
      obtain ⟨hsp1, hsp2, hblk_eq, hwrd_eq, hval_out⟩ :=
        expandZs_spec hZ0_sp hZ0_Dlen hZ0_val Zs [] Ns hZs_Dlen hZs_val
      simp only [List.nil_append] at hval_out; rw [hZs_sp] at hsp1 hblk_eq hwrd_eq hval_out
      have hS_eq : nivS3 (d + 1) (m + 1) = f * g := by simp [nivS3, f, g]
      refine ⟨by omega, ?_, by rw [hsp1, hS_eq, Nat.mul_comm], hsp2, ?_, ?_, hval_out⟩
      · rw [hS_eq]; change 2 * (Ns + g * N0) = (m + 1 + 1) * (f * g); nlinarith
      · change (nivBlocks (expandZs Ns N0 Z0 Zs)).length + g =
          (nivBlocks Zs).length + g * (nivBlocks Z0).length at hblk_eq
        change (nivBlocks Z0).length + 4 * (d + 1) ≤ (3 * (d + 1) + 3) * f at hZ0_blk
        change (nivBlocks Zs).length + 4 * d ≤ (3 * d + 3) * g at hZs_blk
        have hg_mul := Nat.mul_le_mul_left g hZ0_blk; rw [hS_eq]; nlinarith
      · change (nivWord (expandZs Ns N0 Z0 Zs)).length =
          (nivWord Zs).length + g * f + g * (nivWord Z0).length at hwrd_eq
        change (nivWord (expandZs Ns N0 Z0 Zs)).length = (2 * (d + 1) + 3) * (Ns + g * N0)
        rw [hwrd_eq, hZs_wrd, hZ0_wrd]; nlinarith

/-- Diagonal alphabet size `N_d = (3d + 3) * nivS3 d (6d + 5)` of Nivasch's order-3 family. -/
def nivDiagN (d : Nat) : Nat := (3 * d + 3) * nivS3 d (6 * d + 5)

/-- At `m = 6d + 5`, `nivBuild d (6d + 5)` compresses to a valid `DS(N_d, 3)` sequence of length
at least `(2d + 2) * N_d`. -/
theorem nivDiag_dsLambda_ge (d : Nat) :
    1 ≤ nivDiagN d ∧ (2 * d + 2) * nivDiagN d ≤ dsLambda 3 (nivDiagN d) := by
  have hspec := nivBuild_spec d (6 * d + 5); rcases h_eq : nivBuild d (6 * d + 5) with ⟨N, Z⟩
  rw [h_eq] at hspec; dsimp only at hspec; rcases hspec with ⟨hN_pos, h2N, _, _, hM_le, hW_len, hval⟩
  have hN_eq : N = nivDiagN d := by
    have : (6 * d + 5 + 1) * nivS3 d (6 * d + 5) = 2 * nivDiagN d := (by unfold nivDiagN; ring); omega
  subst hN_eq; have hM_N : (nivBlocks Z).length ≤ nivDiagN d := by unfold nivDiagN; omega
  let w := compressAdj (nivWord Z); have hw_ds : IsDSSeq 3 w := compressAdj_isDSSeq hval.altFree
  have hw_lt : ∀ x ∈ w, x < nivDiagN d := fun x hx => hval.lt_N x ((mem_compressAdj _ _).mp hx)
  have hseam : (nivWord Z).length ≤ w.length + (nivBlocks Z).length :=
    nodupBlocked_flatten_length_le_compressAdj_add (nivBlocks Z) hval.nodup
  have hw_len : (2 * d + 2) * nivDiagN d ≤ w.length := by
    have : (2 * d + 3) * nivDiagN d = (2 * d + 2) * nivDiagN d + nivDiagN d := (by ring); omega
  let wf : List (Fin (nivDiagN d)) := w.attach.map fun ⟨x, hx⟩ => ⟨x, hw_lt x hx⟩
  have hval_map : wf.map Fin.val = w := by dsimp [wf]; rw [List.map_map]; simp [Function.comp]
  have hwf_adj : IsAdjFree wf := by
    have hadj := hw_ds.1; rw [← hval_map] at hadj; generalize wf = l at hadj
    induction l with
    | nil => simp [IsAdjFree]
    | cons _ ls ih => cases ls with
        | nil => simp [IsAdjFree]
        | cons _ _ => cases hadj with | cons_cons hab htl =>
            exact List.IsChain.cons_cons (fun h => hab (congrArg Fin.val h)) (ih htl)
  exact ⟨hN_pos, Nat.le_trans hw_len ((by simp [wf] : wf.length = w.length) ▸
    le_dsLambda_of_isDSSeq 3 _ wf ⟨hwf_adj, fun a b hab hsub => by
      have hm := hsub.map Fin.val; rw [hval_map, altWord_map] at hm
      exact hw_ds.2 a.val b.val (fun h => hab (Fin.ext h)) hm⟩)⟩

/-- Upper bound `nivDiagN d ≤ ackP d 2` for all `d ≥ 3` (`invAck (nivDiagN d) ≤ d + 1`). -/
theorem nivDiagN_le_ackP_col_two {d : Nat} (hd : 3 ≤ d) : nivDiagN d ≤ ackP d 2 := by
  have hpow : 6 * d + 6 ≤ 2 ^ (d + 2) := by
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 3 := ⟨d - 3, by omega⟩
    clear hd; induction k with
    | zero => decide
    | succ k ih =>
        have h1 : 32 ≤ 2 ^ (k + 5) := Nat.le_trans (by decide : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by omega) (by omega))
        have ih' : 6 * (k + 3) + 6 ≤ 2 ^ (k + 5) := (by simpa [Nat.add_assoc] using ih)
        rw [show k + 1 + 3 + 2 = (k + 5) + 1 by omega, Nat.pow_succ]; omega
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  rw [nivDiagN, nivS3_succ_eq_ackP, ackP_succ_succ d' 1, ackP_col_one (d' + 1)]
  exact Nat.mul_le_mul (by omega) (ackP_mono_right d' (by omega))

/-- **Nivasch (2010) Sharp Coefficient-`2` Infinite Lower-Bound Family (`doi:10.1145/1706591.1706597`):**
For every `d ≥ 3`, `N = nivDiagN d ≥ 2 ^ (d + 2)` satisfies `2 * N * invAck N ≤ dsLambda 3 N`. -/
theorem hart_sharir_lambda3_lower_family {d : Nat} (hd : 3 ≤ d) :
    ∃ N : Nat, 2 ^ (d + 2) ≤ N ∧ 2 * N * invAck N ≤ dsLambda 3 N := by
  refine ⟨nivDiagN d, ?_, ?_⟩
  · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
    rw [nivDiagN, nivS3_succ_eq_ackP]
    have hcol : 2 ^ (d' + 2) ≤ ackP d' (6 * (d' + 1) + 5) := by
      rw [← ackP_col_one d']; exact ackP_mono_right d' (by omega)
    rw [show 2 ^ (d' + 1 + 2) = 2 * 2 ^ (d' + 2) by rw [Nat.pow_succ]; ring]; exact Nat.mul_le_mul (by omega) hcol
  · have hinv : invAck (nivDiagN d) ≤ d + 1 := (invAck_le_succ_iff _ d).mpr (nivDiagN_le_ackP_col_two hd)
    have hmul : 2 * nivDiagN d * invAck (nivDiagN d) ≤ (2 * d + 2) * nivDiagN d := by
      rw [(by ring : (2 * d + 2) * nivDiagN d = 2 * nivDiagN d * (d + 1))]; exact Nat.mul_le_mul_left _ hinv
    exact Nat.le_trans hmul (nivDiag_dsLambda_ge d).2

/-- **Hart–Sharir (1986) / Nivasch (2010) Universal All-`n` Order-3 Lower Bound
(`doi:10.1007/BF02579170`, `doi:10.1145/1706591.1706597`):**
For every `n : Nat`, `n * invAck n ≤ 4 * dsLambda 3 n`. -/
theorem hart_sharir_lambda3_lower (n : Nat) : n * invAck n ≤ 4 * dsLambda 3 n := by
  by_cases hsmall : invAck n ≤ 4
  · have h1 : n ≤ dsLambda 3 n := by
      have h := dsLambda_mono_order (by decide : 1 ≤ 3) n; rw [dsLambda_one_eq] at h; exact h
    nlinarith
  · let d := invAck n - 2; have hd3 : 3 ≤ d := by omega
    have hgt_ack : ackP d 2 < n := by
      by_contra hle; have := (invAck_le_succ_iff n d).mpr (Nat.not_lt.mp hle); omega
    have hN_lt_n : nivDiagN d < n := Nat.lt_of_le_of_lt (nivDiagN_le_ackP_col_two hd3) hgt_ack
    obtain ⟨hN_pos, hN_lb⟩ := nivDiag_dsLambda_ge d; let q := n / nivDiagN d
    have hqn_le : q * nivDiagN d ≤ n := Nat.div_mul_le_self n (nivDiagN d)
    have hn_lt_2q : n < 2 * (q * nivDiagN d) := by
      have hq_pos : 1 ≤ q := (Nat.le_div_iff_mul_le hN_pos).mpr (by omega)
      have hmod := Nat.div_add_mod n (nivDiagN d); have hrem := Nat.mod_lt n hN_pos; dsimp [q] at *; nlinarith
    have htile : q * ((2 * d + 2) * nivDiagN d) ≤ dsLambda 3 n :=
      Nat.le_trans (Nat.mul_le_mul_left q hN_lb) (dsLambda_mul_le (by omega) (nivDiagN d) hqn_le)
    rw [(by omega : invAck n = d + 2)]; nlinarith

/-- **Hart–Sharir (1986) / Klazar (1999) / Nivasch (2010) Two-Sided `λ_3(n) = Θ(n α(n))` Theorem
(`doi:10.1007/BF02579170`, `doi:10.1090/dimacs/049/11`, `doi:10.1145/1706591.1706597`):**
For every `n : Nat`, `n * invAck n ≤ 4 * dsLambda 3 n` and `dsLambda 3 n ≤ 22 * n * invAck (2 * n)`. -/
theorem hart_sharir_lambda3_theta (n : Nat) :
    n * invAck n ≤ 4 * dsLambda 3 n ∧ dsLambda 3 n ≤ 22 * n * invAck (2 * n) :=
  ⟨hart_sharir_lambda3_lower n, (hart_sharir_lambda3_upper n).2⟩

end PNP.DavenportSchinzelOrder3HartSharirCore
