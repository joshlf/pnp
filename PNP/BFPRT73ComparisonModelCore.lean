/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.List.Sort
import Mathlib.Data.List.FinRange
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Comparison Decision Trees, 5-Element Networks, and 3-Way Partition (`BFPRT73ComparisonModelCore`)

This module establishes the foundational comparison-model definitions and small-input sorting,
median, and partitioning primitives needed for the Blum–Floyd–Pratt–Rivest–Tarjan (`1973`)
worst-case linear-time selection algorithm and adversary lower bounds (*Time bounds for
selection*, J. Comput. System Sci. **7**(4):448–461, `doi:10.1016/s0022-0000(73)80033-9`).

## Contents

1. **Comparison decision-tree model (`DecisionTree`, `CompTree`):** Binary decision trees whose
   internal nodes query `v i < v j` on a vector `v : Fin n → α` over any `[LinearOrder α]`,
   equipped with worst-case comparison depth (`DecisionTree.depth`), leaf enumeration, monadic
   composition (`DecisionTree.bind`), static tie-breaking (`DecisionTree.cmpLex` via `α ×ₗ Fin n`),
   and path-query congruence lemmas (`DecisionTree.eval_congr_of_path`).
2. **Order-statistic specifications:** `sortedList`, `SelectsKth`, `SelectsMinMax`, and `SortsAll`,
   plus exact rank characterizations for injective vectors.
3. **Comparison-counted result wrapper (`CompRes`):** Explicit computable comparison counting for
   algorithms operating on arbitrary lists `List α` over `[LinearOrder α]`.
4. **Exact 5-element median and sorting networks:**
   - `median5Part` & `median5`: computes the median of `≤ 5` elements in **at most 6 comparisons**
     (`median5_compCount_le_six`), while partitioning 5 elements as `(lo₁, lo₂, med, hi₁, hi₂)`
     with `lo₁, lo₂ ≤ med ≤ hi₁, hi₂` at zero extra cost, and obeying `5 * comps ≤ 6 * xs.length`.
   - `sort5`: Ford–Johnson merge-insertion sort of `≤ 5` elements in **at most 7 comparisons**
     (`sort5_compCount_le_seven`).
   - Compiled decision-tree counterparts `median5PartTree`, `median5Tree`, and `sort5Tree` using
     `DecisionTree.cmpLex` (depth `≤ 6` and `≤ 7`, respectively).
5. **Exact 3-way partition (`partition3`) and 5-group partition (`partition5Group`):**
   3-way partitioning of `xs` against a pivot in `xs.length` three-way comparisons, and
   5-group partitioning exploiting `lo₁, lo₂ ≤ m ≤ hi₁, hi₂` in `3` comparisons whenever `m ≠ p`
   (and `5` comparisons when `m = p`), together with the strict-index decision-tree counterpart
   `partition5GroupTree` (at most `3` binary comparisons per 5-group, `0` for the pivot's group).
-/

namespace PNP.BFPRT73ComparisonModelCore

open scoped List

/-! ### Section 1: Comparison Decision-Tree Model -/

/-- A binary comparison decision tree over `n` indexed inputs returning a value of type `β`.
An internal node `.node i j lt ge` compares input `i` against input `j`, taking `lt` when
`v i < v j` and `ge` otherwise. -/
inductive DecisionTree (n : ℕ) (β : Type*) where
  -- Leaf returning a final output `out`.
  | leaf (out : β) : DecisionTree n β
  -- Internal comparison node querying whether `v i < v j`.
  | node (i j : Fin n) (lt ge : DecisionTree n β) : DecisionTree n β

/-- A comparison decision tree for selection on `n` inputs, outputting an index in `Fin n`. -/
abbrev CompTree (n : ℕ) := DecisionTree n (Fin n)

/-- Worst-case comparison depth (maximum root-to-leaf query count) of a `DecisionTree`. -/
def DecisionTree.depth {n : ℕ} {β : Type*} : DecisionTree n β → ℕ
  | .leaf _ => 0
  | .node _ _ l r => 1 + max l.depth r.depth

/-- Evaluates a comparison decision tree on a vector `v : Fin n → α` over a `LinearOrder`. -/
def DecisionTree.eval {n : ℕ} {α β : Type*} [LinearOrder α] (v : Fin n → α) :
    DecisionTree n β → β
  | .leaf out => out
  | .node i j l r => if v i < v j then l.eval v else r.eval v

/-- Lists all leaf outputs of a comparison decision tree from left to right. -/
def DecisionTree.leaves {n : ℕ} {β : Type*} : DecisionTree n β → List β
  | .leaf out => [out]
  | .node _ _ l r => l.leaves ++ r.leaves

/-- Every evaluated output of a decision tree occurs in its list of leaves. -/
theorem DecisionTree.eval_mem_leaves {n : ℕ} {α β : Type*} [LinearOrder α]
    (v : Fin n → α) (T : DecisionTree n β) : T.eval v ∈ T.leaves := by
  induction T with
  | leaf out => simp [DecisionTree.eval, DecisionTree.leaves]
  | node i j l r ihl ihr =>
      simp only [DecisionTree.eval, DecisionTree.leaves, List.mem_append]
      split_ifs
      · exact Or.inl ihl
      · exact Or.inr ihr

/-- A binary decision tree of depth `d` has at most `2 ^ d` leaves. -/
theorem DecisionTree.leaves_length_le_two_pow_depth {n : ℕ} {β : Type*}
    (T : DecisionTree n β) : T.leaves.length ≤ 2 ^ T.depth := by
  induction T with
  | leaf out => simp [DecisionTree.leaves, DecisionTree.depth]
  | node i j l r ihl ihr =>
      simp only [DecisionTree.leaves, DecisionTree.depth, List.length_append]
      have hl : 2 ^ l.depth ≤ 2 ^ max l.depth r.depth :=
        Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      have hr : 2 ^ r.depth ≤ 2 ^ max l.depth r.depth :=
        Nat.pow_le_pow_right (by omega) (le_max_right _ _)
      calc l.leaves.length + r.leaves.length
          ≤ 2 ^ l.depth + 2 ^ r.depth := Nat.add_le_add ihl ihr
        _ ≤ 2 ^ max l.depth r.depth + 2 ^ max l.depth r.depth := Nat.add_le_add hl hr
        _ = 2 ^ (1 + max l.depth r.depth) := by
            rw [Nat.add_comm 1, Nat.pow_succ]; omega

/-- Maps a pure function over the leaf outputs of a decision tree. -/
def DecisionTree.map {n : ℕ} {β γ : Type*} (f : β → γ) : DecisionTree n β → DecisionTree n γ
  | .leaf out => .leaf (f out)
  | .node i j l r => .node i j (l.map f) (r.map f)

/-- Mapping a function over leaves preserves evaluation. -/
theorem DecisionTree.map_eval {n : ℕ} {α β γ : Type*} [LinearOrder α]
    (v : Fin n → α) (f : β → γ) (T : DecisionTree n β) :
    (T.map f).eval v = f (T.eval v) := by
  induction T with
  | leaf out => rfl
  | node i j l r ihl ihr =>
      simp only [DecisionTree.map, DecisionTree.eval]
      split_ifs <;> assumption

/-- Mapping a function over leaves preserves comparison depth. -/
theorem DecisionTree.map_depth {n : ℕ} {β γ : Type*} (f : β → γ) (T : DecisionTree n β) :
    (T.map f).depth = T.depth := by
  induction T with
  | leaf out => rfl
  | node i j l r ihl ihr => simp [DecisionTree.map, DecisionTree.depth, ihl, ihr]

/-- Monadic composition of decision trees: runs `t` and feeds its leaf output into `f`. -/
def DecisionTree.bind {n : ℕ} {β γ : Type*} :
    DecisionTree n β → (β → DecisionTree n γ) → DecisionTree n γ
  | .leaf out, f => f out
  | .node i j l r, f => .node i j (l.bind f) (r.bind f)

/-- Evaluation of a composed decision tree equals sequential evaluation. -/
theorem DecisionTree.bind_eval {n : ℕ} {α β γ : Type*} [LinearOrder α]
    (v : Fin n → α) (t : DecisionTree n β) (f : β → DecisionTree n γ) :
    (t.bind f).eval v = (f (t.eval v)).eval v := by
  induction t with
  | leaf out => rfl
  | node i j l r ihl ihr =>
      simp only [DecisionTree.bind, DecisionTree.eval]
      split_ifs <;> assumption

/-- Depth bound for `DecisionTree.bind` when every reachable continuation has depth `≤ d`. -/
theorem DecisionTree.bind_depth_le_of_mem {n : ℕ} {β γ : Type*}
    (t : DecisionTree n β) (f : β → DecisionTree n γ) (d : ℕ)
    (hd : ∀ b ∈ t.leaves, (f b).depth ≤ d) :
    (t.bind f).depth ≤ t.depth + d := by
  induction t with
  | leaf out =>
      simpa [DecisionTree.bind, DecisionTree.depth, DecisionTree.leaves] using hd out
  | node i j l r ihl ihr =>
      simp only [DecisionTree.bind, DecisionTree.depth]
      have hl := ihl (fun b hb => hd b (by simp [DecisionTree.leaves, hb]))
      have hr := ihr (fun b hb => hd b (by simp [DecisionTree.leaves, hb]))
      omega

/-- Uniform depth bound for `DecisionTree.bind`. -/
theorem DecisionTree.bind_depth_le {n : ℕ} {β γ : Type*}
    (t : DecisionTree n β) (f : β → DecisionTree n γ) (d : ℕ)
    (hd : ∀ b, (f b).depth ≤ d) :
    (t.bind f).depth ≤ t.depth + d :=
  DecisionTree.bind_depth_le_of_mem t f d (fun b _ => hd b)

/-- Every leaf output of `t.bind f` comes from some continuation `f b` with `b ∈ t.leaves`. -/
theorem DecisionTree.mem_leaves_bind {n : ℕ} {β γ : Type*}
    {t : DecisionTree n β} {f : β → DecisionTree n γ} {c : γ}
    (hc : c ∈ (t.bind f).leaves) : ∃ b ∈ t.leaves, c ∈ (f b).leaves := by
  induction t with
  | leaf out => exact ⟨out, by simp [DecisionTree.leaves], hc⟩
  | node i j l r ihl ihr =>
      simp only [DecisionTree.bind, DecisionTree.leaves, List.mem_append] at hc ⊢
      rcases hc with hl | hr
      · rcases ihl hl with ⟨b, hb, hcb⟩
        exact ⟨b, Or.inl hb, hcb⟩
      · rcases ihr hr with ⟨b, hb, hcb⟩
        exact ⟨b, Or.inr hb, hcb⟩

/-- Single binary `<` comparison tree querying `v i < v j`. -/
def DecisionTree.cmp {n : ℕ} (i j : Fin n) : DecisionTree n Bool :=
  .node i j (.leaf true) (.leaf false)

/-- Evaluates `DecisionTree.cmp` to `decide (v i < v j)`. -/
theorem DecisionTree.cmp_eval {n : ℕ} {α : Type*} [LinearOrder α]
    (v : Fin n → α) (i j : Fin n) :
    (DecisionTree.cmp i j).eval v = decide (v i < v j) := by
  by_cases h : v i < v j <;> simp [DecisionTree.cmp, DecisionTree.eval, h]

/-- Depth of a single comparison node is `1`. -/
theorem DecisionTree.cmp_depth {n : ℕ} (i j : Fin n) :
    (DecisionTree.cmp i j).depth = 1 := rfl

/-- Lexicographic key `toLex (v i, i)` in `α ×ₗ Fin n`, turning any `v : Fin n → α`
(even with duplicates) into an injective map into a `LinearOrder`. -/
def lexKey {n : ℕ} {α : Type*} (v : Fin n → α) (i : Fin n) : α ×ₗ Fin n :=
  toLex (v i, i)

/-- `lexKey v` is always injective for every vector `v : Fin n → α`. -/
theorem lexKey_injective {n : ℕ} {α : Type*} (v : Fin n → α) : Function.Injective (lexKey v) := by
  intro i j h
  have h' : (v i, i) = (v j, j) := congrArg ofLex h
  exact (Prod.mk.inj h').2

/-- Static tie-breaking comparison tree deciding `lexKey v i < lexKey v j` in at most `1`
binary `<` query (and `0` queries when `i = j`). -/
def DecisionTree.cmpLex {n : ℕ} (i j : Fin n) : DecisionTree n Bool :=
  if i = j then .leaf false
  else if i < j then .node j i (.leaf false) (.leaf true)
  else .node i j (.leaf true) (.leaf false)

/-- `DecisionTree.cmpLex i j` has depth at most `1`. -/
theorem DecisionTree.cmpLex_depth_le {n : ℕ} (i j : Fin n) :
    (DecisionTree.cmpLex i j).depth ≤ 1 := by
  unfold DecisionTree.cmpLex
  split_ifs <;> simp [DecisionTree.depth]

/-- `DecisionTree.cmpLex i j` evaluates to `decide (lexKey v i < lexKey v j)` for every
vector `v : Fin n → α` (with or without duplicates). -/
theorem DecisionTree.cmpLex_eval {n : ℕ} {α : Type*} [LinearOrder α]
    (v : Fin n → α) (i j : Fin n) :
    (DecisionTree.cmpLex i j).eval v = decide (lexKey v i < lexKey v j) := by
  unfold DecisionTree.cmpLex
  by_cases heq : i = j
  · subst heq; simp [DecisionTree.eval]
  · simp only [heq, ↓reduceIte]
    by_cases hij : i < j
    · simp only [hij, ↓reduceIte, DecisionTree.eval]
      by_cases hji : v j < v i
      · have hnot : ¬ (lexKey v i < lexKey v j) := by
          rw [lexKey, lexKey, Prod.Lex.lt_iff]; push Not
          exact ⟨le_of_lt hji, fun h => absurd h (ne_of_gt hji)⟩
        simp [hji, hnot]
      · have hlt : lexKey v i < lexKey v j := by
          rw [lexKey, lexKey, Prod.Lex.lt_iff]
          rcases lt_or_eq_of_le (not_lt.mp hji) with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h, hij⟩
        simp [hji, hlt]
    · simp only [hij, ↓reduceIte, DecisionTree.eval]
      by_cases hlt : v i < v j
      · have hlex : lexKey v i < lexKey v j := by
          rw [lexKey, lexKey, Prod.Lex.lt_iff]; exact Or.inl hlt
        simp [hlt, hlex]
      · have hnot : ¬ (lexKey v i < lexKey v j) := by
          rw [lexKey, lexKey, Prod.Lex.lt_iff]; push Not
          exact ⟨not_lt.mp hlt, fun _ => not_lt.mp hij⟩
        simp [hlt, hnot]

/-- Lists the pairs `(i, j)` queried along the execution path of `T` on input `v`. -/
def DecisionTree.pathQueries {n : ℕ} {α β : Type*} [LinearOrder α] (v : Fin n → α) :
    DecisionTree n β → List (Fin n × Fin n)
  | .leaf _ => []
  | .node i j l r =>
      (i, j) :: (if v i < v j then l.pathQueries v else r.pathQueries v)

/-- The number of queries along any execution path is at most the tree depth. -/
theorem DecisionTree.pathQueries_length_le_depth {n : ℕ} {α β : Type*} [LinearOrder α]
    (v : Fin n → α) (T : DecisionTree n β) :
    (T.pathQueries v).length ≤ T.depth := by
  induction T with
  | leaf _ => simp [DecisionTree.pathQueries, DecisionTree.depth]
  | node i j l r ihl ihr =>
      simp only [DecisionTree.pathQueries, DecisionTree.depth, List.length_cons]
      split_ifs <;> omega

/-- If two vectors `v` and `w` agree on the strict `<` outcome of every pair queried along
`T`'s execution path on `v`, then `T` returns the same output on `w` as on `v`. -/
theorem DecisionTree.eval_congr_of_path {n : ℕ} {α γ β : Type*}
    [LinearOrder α] [LinearOrder γ]
    (v : Fin n → α) (w : Fin n → γ) (T : DecisionTree n β)
    (hagree : ∀ p ∈ T.pathQueries v, (v p.1 < v p.2 ↔ w p.1 < w p.2)) :
    T.eval w = T.eval v := by
  induction T with
  | leaf out => rfl
  | node i j l r ihl ihr =>
      have hroot : v i < v j ↔ w i < w j :=
        hagree (i, j) (by simp [DecisionTree.pathQueries])
      simp only [DecisionTree.eval]
      by_cases h : v i < v j
      · have hw : w i < w j := hroot.mp h
        simp only [h, hw, ↓reduceIte]
        exact ihl (fun p hp => hagree p (by simp [DecisionTree.pathQueries, h, hp]))
      · have hw : ¬ (w i < w j) := mt hroot.mpr h
        simp only [h, hw, ↓reduceIte]
        exact ihr (fun p hp => hagree p (by simp [DecisionTree.pathQueries, h, hp]))

/-! ### Section 2: Order-Statistic Specifications -/

/-- Canonical ascending sorted permutation of a list over any `[LinearOrder α]`. -/
def sortedList {α : Type*} [LinearOrder α] (xs : List α) : List α :=
  xs.mergeSort (· ≤ ·)

/-- `sortedList xs` is a permutation of `xs`. -/
theorem sortedList_perm {α : Type*} [LinearOrder α] (xs : List α) :
    sortedList xs ~ xs :=
  List.mergeSort_perm xs (· ≤ ·)

/-- `sortedList xs` has the same length as `xs`. -/
@[simp]
theorem sortedList_length {α : Type*} [LinearOrder α] (xs : List α) :
    (sortedList xs).length = xs.length :=
  (sortedList_perm xs).length_eq

/-- `sortedList xs` is pairwise nondecreasing (`≤`). -/
theorem sortedList_pairwise {α : Type*} [LinearOrder α] (xs : List α) :
    (sortedList xs).Pairwise (· ≤ ·) := by
  simpa [sortedList] using List.pairwise_mergeSort' (· ≤ ·) xs

/-- Uniqueness of the sorted permutation: any nondecreasing permutation of `xs` equals
`sortedList xs`. -/
theorem eq_sortedList_of_perm_pairwise {α : Type*} [LinearOrder α] {xs ys : List α}
    (hperm : ys ~ xs) (hpair : ys.Pairwise (· ≤ ·)) :
    ys = sortedList xs :=
  (hperm.trans (sortedList_perm xs).symm).eq_of_pairwise' hpair (sortedList_pairwise xs)

/-- Two permutations of each other have identical `sortedList`. -/
theorem sortedList_eq_of_perm {α : Type*} [LinearOrder α] {xs ys : List α}
    (h : xs ~ ys) : sortedList xs = sortedList ys :=
  eq_sortedList_of_perm_pairwise ((sortedList_perm xs).trans h) (sortedList_pairwise xs)

/-- Monotonicity of indexing into a `Pairwise (· ≤ ·)` list. -/
theorem pairwise_le_getElem {α : Type*} [LinearOrder α] {xs : List α}
    (hp : xs.Pairwise (· ≤ ·)) {i j : ℕ} (hi : i < xs.length) (hj : j < xs.length)
    (hij : i ≤ j) : xs[i] ≤ xs[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hp i j hi hj hlt

/-- Every element of `sortedList xs` at index `k` is characterized by counts:
there are at most `k` elements strictly smaller than `x` and at most `xs.length - 1 - k`
elements strictly greater than `x`. -/
theorem sortedList_getElem_eq_of_counts {α : Type*} [LinearOrder α] {xs : List α}
    {k : ℕ} (hk : k < xs.length) {x : α}
    (h1 : (xs.filter (fun y => decide (y < x))).length ≤ k)
    (h2 : k < (xs.filter (fun y => decide (y ≤ x))).length) :
    (sortedList xs)[k]'(by simp [hk]) = x := by
  set s := sortedList xs
  have hs_len : s.length = xs.length := sortedList_length xs
  have hs_pair : s.Pairwise (· ≤ ·) := sortedList_pairwise xs
  have hs_perm : s ~ xs := sortedList_perm xs
  have hk' : k < s.length := by omega
  set m := s[k]'hk'
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · -- `m < x`: indices `0..k` are all `< x`, giving at least `k + 1` elements `< x`.
    have hcnt : k + 1 ≤ (s.filter (fun y => decide (y < x))).length := by
      have htake : (s.take (k + 1)).filter (fun y => decide (y < x)) = s.take (k + 1) := by
        rw [List.filter_eq_self]
        intro y hy
        rw [List.mem_iff_getElem] at hy
        rcases hy with ⟨i, hi, rfl⟩
        rw [List.length_take] at hi
        have hi' : i < s.length := by omega
        rw [List.getElem_take]
        have hle : s[i]'hi' ≤ s[k]'hk' := pairwise_le_getElem hs_pair hi' hk' (by omega)
        exact decide_eq_true (lt_of_le_of_lt hle hlt)
      have hsub : (s.take (k + 1)).length ≤ (s.filter (fun y => decide (y < x))).length := by
        rw [← htake]
        have hsp : s = s.take (k + 1) ++ s.drop (k + 1) := (List.take_append_drop (k + 1) s).symm
        conv_rhs => rw [hsp]
        rw [List.filter_append, List.length_append]
        exact Nat.le_add_right _ _
      rw [List.length_take] at hsub
      omega
    have hpeq : (s.filter (fun y => decide (y < x))).length =
        (xs.filter (fun y => decide (y < x))).length :=
      (hs_perm.filter _).length_eq
    omega
  · -- `x < m`: indices `k..s.length-1` are all `> x`, so at most `k` elements are `≤ x`.
    have hdrop : (s.drop k).filter (fun y => decide (y ≤ x)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro y hy
      rw [List.mem_iff_getElem] at hy
      rcases hy with ⟨i, hi, rfl⟩
      rw [List.length_drop] at hi
      have hi' : k + i < s.length := by omega
      rw [List.getElem_drop]
      have hle : s[k]'hk' ≤ s[k + i]'hi' := pairwise_le_getElem hs_pair hk' hi' (by omega)
      have : ¬ (s[k + i]'hi' ≤ x) := not_le.mpr (lt_of_lt_of_le hgt hle)
      simpa using this
    have hcnt : (s.filter (fun y => decide (y ≤ x))).length ≤ k := by
      have hsp : s = s.take k ++ s.drop k := (List.take_append_drop k s).symm
      conv_lhs => rw [hsp]
      rw [List.filter_append, hdrop, List.append_nil]
      calc ((s.take k).filter (fun y => decide (y ≤ x))).length
          ≤ (s.take k).length := List.length_filter_le _ _
        _ ≤ k := by rw [List.length_take]; exact Nat.min_le_left _ _
    have hpeq : (s.filter (fun y => decide (y ≤ x))).length =
        (xs.filter (fun y => decide (y ≤ x))).length :=
      (hs_perm.filter _).length_eq
    omega

/-- Counting lemma for `List.ofFn`: filtering `List.ofFn v` matches `Finset.univ.filter`. -/
theorem length_filter_ofFn_eq_card {n : ℕ} {α : Type*} (v : Fin n → α) (p : α → Bool) :
    ((List.ofFn v).filter p).length = (Finset.univ.filter (fun i : Fin n => p (v i) = true)).card := by
  have hof : List.ofFn v = (List.finRange n).map v := List.ofFn_eq_map
  rw [hof, List.filter_map, List.length_map]
  have hnd : ((List.finRange n).filter (p ∘ v)).Nodup :=
    (List.nodup_finRange n).filter _
  rw [← List.toFinset_card_of_nodup hnd]
  congr 1
  ext i
  simp [Function.comp]

/-- For an injective vector `v : Fin n → α`, `v idx` equals the `k`-th order statistic
`(sortedList (List.ofFn v))[k]` if and only if exactly `k` indices `j` satisfy `v j < v idx`. -/
theorem ofFn_sortedList_getElem_iff_card_lt {n : ℕ} {α : Type*} [LinearOrder α]
    {v : Fin n → α} (hinj : Function.Injective v) {k : ℕ} (hk : k < n) (idx : Fin n) :
    (sortedList (List.ofFn v))[k]'(by simp [hk]) = v idx ↔
      (Finset.univ.filter (fun j : Fin n => v j < v idx)).card = k := by
  have hfilt_le :
      (Finset.univ.filter (fun j : Fin n => v j ≤ v idx)).card =
      (Finset.univ.filter (fun j : Fin n => v j < v idx)).card + 1 := by
    have hsplit : Finset.univ.filter (fun j : Fin n => v j ≤ v idx) =
        insert idx (Finset.univ.filter (fun j : Fin n => v j < v idx)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · exact Or.inl (hinj heq)
        · exact Or.inr hlt
      · rintro (rfl | hlt)
        · exact le_rfl
        · exact le_of_lt hlt
    rw [hsplit, Finset.card_insert_of_notMem]
    simp
  constructor
  · intro heq
    set s := sortedList (List.ofFn v)
    have hs_perm : s ~ List.ofFn v := sortedList_perm (List.ofFn v)
    have hs_nd : s.Nodup := hs_perm.nodup_iff.mpr (by
      rw [List.ofFn_eq_map]
      exact (List.nodup_finRange n).map hinj)
    have hs_pair : s.Pairwise (· < ·) := by
      have hle := sortedList_pairwise (List.ofFn v)
      exact (List.pairwise_iff_getElem.mpr fun i j hi hj hij => by
        have h1 := List.pairwise_iff_getElem.mp hle i j hi hj hij
        have hne : s[i] ≠ s[j] := fun h => by
          have hfin : (⟨i, hi⟩ : Fin s.length) = ⟨j, hj⟩ :=
            List.nodup_iff_injective_getElem.mp hs_nd h
          exact Nat.ne_of_lt hij (congrArg Fin.val hfin)
        exact lt_of_le_of_ne h1 hne)
    have hlt_eq : (s.filter (fun y => decide (y < v idx))).length = k := by
      have hk' : k < s.length := by simp [s, hk]
      have htake : (s.take k).filter (fun y => decide (y < v idx)) = s.take k := by
        rw [List.filter_eq_self]
        intro y hy
        rw [List.mem_iff_getElem] at hy
        rcases hy with ⟨i, hi, rfl⟩
        rw [List.length_take] at hi
        rw [List.getElem_take]
        have hi' : i < s.length := by omega
        have hlt : s[i]'hi' < s[k]'hk' := List.pairwise_iff_getElem.mp hs_pair i k hi' hk' (by omega)
        rw [heq] at hlt
        exact decide_eq_true hlt
      have hdrop : (s.drop k).filter (fun y => decide (y < v idx)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro y hy
        rw [List.mem_iff_getElem] at hy
        rcases hy with ⟨i, hi, rfl⟩
        rw [List.length_drop] at hi
        rw [List.getElem_drop]
        have hi' : k + i < s.length := by omega
        have hle' : s[k]'hk' ≤ s[k + i]'hi' :=
          pairwise_le_getElem (sortedList_pairwise (List.ofFn v)) hk' hi' (by omega)
        rw [heq] at hle'
        simpa using not_lt.mpr hle'
      have hsp : s = s.take k ++ s.drop k := (List.take_append_drop k s).symm
      conv_lhs => rw [hsp]
      rw [List.filter_append, htake, hdrop, List.append_nil, List.length_take]
      omega
    have hpeq : (s.filter (fun y => decide (y < v idx))).length =
        ((List.ofFn v).filter (fun y => decide (y < v idx))).length :=
      (hs_perm.filter _).length_eq
    rw [hpeq, length_filter_ofFn_eq_card] at hlt_eq
    simpa using hlt_eq
  · intro hcard
    apply sortedList_getElem_eq_of_counts (by simp [hk])
    · rw [length_filter_ofFn_eq_card]
      simp [hcard]
    · rw [length_filter_ofFn_eq_card]
      have : (Finset.univ.filter (fun j : Fin n => decide (v j ≤ v idx) = true)).card = k + 1 := by
        simpa [hcard] using hfilt_le
      omega

/-- Exact correctness specification for a comparison decision tree selecting the `k`-th order
statistic (`0`-indexed) over every `[LinearOrder α]` and every vector `v : Fin n → α`. -/
def SelectsKth {n : ℕ} (T : CompTree n) (k : ℕ) (hk : k < n) : Prop :=
  ∀ (α : Type) [LinearOrder α] (v : Fin n → α),
    v (T.eval v) = (sortedList (List.ofFn v))[k]'(by simp [hk])

/-- Weakened selection specification restricted to injective integer vectors `v : Fin n → ℤ`.
Every tree satisfying `SelectsKth` satisfies `SelectsKthOnIntInj`, so lower bounds proved
under `SelectsKthOnIntInj` automatically apply to all `SelectsKth` trees. -/
def SelectsKthOnIntInj {n : ℕ} (T : CompTree n) (k : ℕ) (hk : k < n) : Prop :=
  ∀ (v : Fin n → ℤ), Function.Injective v →
    v (T.eval v) = (sortedList (List.ofFn v))[k]'(by simp [hk])

/-- Every `SelectsKth` tree satisfies `SelectsKthOnIntInj`. -/
theorem SelectsKth.toIntInj {n : ℕ} {T : CompTree n} {k : ℕ} {hk : k < n}
    (h : SelectsKth T k hk) : SelectsKthOnIntInj T k hk :=
  fun v _ => h ℤ v

/-- Exact correctness specification for a simultaneous minimum-and-maximum comparison tree. -/
def SelectsMinMax {n : ℕ} (T : DecisionTree n (Fin n × Fin n)) : Prop :=
  ∀ (α : Type) [LinearOrder α] (v : Fin n → α),
    (∀ j : Fin n, v (T.eval v).1 ≤ v j) ∧ (∀ j : Fin n, v j ≤ v (T.eval v).2)

/-- Weakened simultaneous min-and-max specification on injective integer vectors. -/
def SelectsMinMaxOnIntInj {n : ℕ} (T : DecisionTree n (Fin n × Fin n)) : Prop :=
  ∀ (v : Fin n → ℤ), Function.Injective v →
    (∀ j : Fin n, v (T.eval v).1 ≤ v j) ∧ (∀ j : Fin n, v j ≤ v (T.eval v).2)

/-- Every `SelectsMinMax` tree satisfies `SelectsMinMaxOnIntInj`. -/
theorem SelectsMinMax.toIntInj {n : ℕ} {T : DecisionTree n (Fin n × Fin n)}
    (h : SelectsMinMax T) : SelectsMinMaxOnIntInj T :=
  fun v _ => h ℤ v

/-- Exact correctness specification for a full comparison-sorting decision tree returning
a permutation `σ : Equiv.Perm (Fin n)` sorting the input (`v ∘ σ` is monotone). -/
def SortsAll {n : ℕ} (T : DecisionTree n (Equiv.Perm (Fin n))) : Prop :=
  ∀ (α : Type) [LinearOrder α] (v : Fin n → α), Monotone (fun i => v (T.eval v i))

/-- Sorting `List.finRange n` by `lexKey v` and mapping `v` gives `sortedList (List.ofFn v)`. -/
theorem map_sortedList_lexKey {n : ℕ} {α : Type*} [LinearOrder α] (v : Fin n → α) :
    ((sortedList ((List.finRange n).map (lexKey v))).map (fun p => (ofLex p).1)) =
      sortedList (List.ofFn v) := by
  apply eq_sortedList_of_perm_pairwise
  · have hp := (sortedList_perm ((List.finRange n).map (lexKey v))).map (fun p => (ofLex p).1)
    rw [List.map_map] at hp
    have hfn : (fun p : α ×ₗ Fin n => (ofLex p).1) ∘ lexKey v = v := by
      funext i; rfl
    rw [hfn] at hp
    simpa [List.ofFn_eq_map] using hp
  · have hpair := sortedList_pairwise ((List.finRange n).map (lexKey v))
    rw [List.pairwise_map]
    refine hpair.imp fun {a b} hab => ?_
    rcases Prod.Lex.le_iff.mp hab with hlt | ⟨heq, _⟩
    · exact le_of_lt hlt
    · exact le_of_eq heq

/-! ### Section 3: Comparison-Counted Result Wrapper (`CompRes`) -/

/-- Value paired with an exact comparison counter. -/
structure CompRes (β : Type*) where
  -- Computed return value.
  val : β
  -- Exact number of element comparisons performed.
  comps : ℕ
  deriving Repr, DecidableEq

/-- Returns a pure value with `0` comparisons. -/
def CompRes.pure {β : Type*} (x : β) : CompRes β := ⟨x, 0⟩

/-- Sequences two comparison-counted computations, summing their comparison counts. -/
def CompRes.bind {β γ : Type*} (r : CompRes β) (f : β → CompRes γ) : CompRes γ :=
  let r' := f r.val
  ⟨r'.val, r.comps + r'.comps⟩

/-- Performs one binary `≤` comparison. -/
def cmpLe {α : Type*} [LinearOrder α] (x y : α) : CompRes Bool :=
  ⟨decide (x ≤ y), 1⟩

/-- Performs one three-way `Ordering` comparison. -/
def cmp3 {α : Type*} [LinearOrder α] (x y : α) : CompRes Ordering :=
  ⟨compare x y, 1⟩

/-! ### Section 4: Exact 5-Element Median (`≤ 6` Comparisons) & Sort (`≤ 7` Comparisons) -/

/-- Partitioned 5-element tuple `(lo₁, lo₂, med, hi₁, hi₂)` certifying `lo₁, lo₂ ≤ med ≤ hi₁, hi₂`. -/
structure Part5 (α : Type*) where
  -- First element `≤ med`.
  lo₁ : α
  -- Second element `≤ med`.
  lo₂ : α
  -- Exact median (3rd smallest element).
  med : α
  -- First element `≥ med`.
  hi₁ : α
  -- Second element `≥ med`.
  hi₂ : α
  deriving Repr, DecidableEq

/-- Converts a `Part5` into its 5-element list `[lo₁, lo₂, med, hi₁, hi₂]`. -/
def Part5.toList {α : Type*} (p : Part5 α) : List α :=
  [p.lo₁, p.lo₂, p.med, p.hi₁, p.hi₂]

/-- Exact 6-comparison 5-element median-and-partition network (`median5Part`).
Compares `(a, b)`, `(c, d)`, compares the two smaller endpoints to discard the smallest of those
four, replaces it with `e`, compares the new pair, and extracts the 2nd smallest of the remaining
four in 2 more comparisons — yielding `(lo₁, lo₂, med, hi₁, hi₂)` with `lo₁, lo₂ ≤ med ≤ hi₁, hi₂`
in exactly `6` comparisons. -/
def median5Part {α : Type*} [LinearOrder α] (a b c d e : α) : CompRes (Part5 α) :=
  -- Comp 1: sort (a, b) -> (a₁ ≤ b₁)
  let (a₁, b₁) := if a ≤ b then (a, b) else (b, a)
  -- Comp 2: sort (c, d) -> (c₁ ≤ d₁)
  let (c₁, d₁) := if c ≤ d then (c, d) else (d, c)
  -- Comp 3: orient pairs so u₁ ≤ u₂, v₁ ≤ v₂, and u₁ ≤ v₁
  let (u₁, u₂, v₁, v₂) := if a₁ ≤ c₁ then (a₁, b₁, c₁, d₁) else (c₁, d₁, a₁, b₁)
  -- Comp 4: sort (u₂, e) -> (x ≤ y)
  let (x, y) := if u₂ ≤ e then (u₂, e) else (e, u₂)
  -- Comp 5 & 6: find 2nd smallest of {x ≤ y, v₁ ≤ v₂}
  let res : Part5 α :=
    if x ≤ v₁ then
      if y ≤ v₁ then ⟨u₁, x, y, v₁, v₂⟩ else ⟨u₁, x, v₁, y, v₂⟩
    else
      if x ≤ v₂ then ⟨u₁, v₁, x, y, v₂⟩ else ⟨u₁, v₁, v₂, x, y⟩
  ⟨res, 6⟩

/-- `median5Part` performs exactly `6` comparisons. -/
theorem median5Part_comps {α : Type*} [LinearOrder α] (a b c d e : α) :
    (median5Part a b c d e).comps = 6 := rfl

/-- `median5Part` returns a permutation of `[a, b, c, d, e]` partitioned around its median. -/
theorem median5Part_spec {α : Type*} [LinearOrder α] (a b c d e : α) :
    let p := (median5Part a b c d e).val
    p.toList ~ [a, b, c, d, e] ∧
    p.lo₁ ≤ p.med ∧ p.lo₂ ≤ p.med ∧ p.med ≤ p.hi₁ ∧ p.med ≤ p.hi₂ := by
  unfold median5Part
  dsimp only
  -- Helper lemmas for each stage
  have h1 : ∀ x y : α,
      let p := if x ≤ y then (x, y) else (y, x)
      p.1 ≤ p.2 ∧ [p.1, p.2] ~ [x, y] := by
    intro x y
    split_ifs with h
    · exact ⟨h, List.Perm.refl _⟩
    · exact ⟨le_of_not_ge h, List.Perm.swap _ _ _⟩
  rcases h1 a b with ⟨hab_le, hab_perm⟩
  rcases h1 c d with ⟨hcd_le, hcd_perm⟩
  set ab := if a ≤ b then (a, b) else (b, a)
  set cd := if c ≤ d then (c, d) else (d, c)
  have h2 :
      let q := if ab.1 ≤ cd.1 then (ab.1, ab.2, cd.1, cd.2) else (cd.1, cd.2, ab.1, ab.2)
      q.1 ≤ q.2.1 ∧ q.2.2.1 ≤ q.2.2.2 ∧ q.1 ≤ q.2.2.1 ∧
      [q.1, q.2.1, q.2.2.1, q.2.2.2] ~ [a, b, c, d] := by
    split_ifs with h
    · refine ⟨hab_le, hcd_le, h, ?_⟩
      exact hab_perm.append hcd_perm
    · refine ⟨hcd_le, hab_le, le_of_not_ge h, ?_⟩
      exact (hcd_perm.append hab_perm).trans (by
        change [c, d] ++ [a, b] ~ [a, b] ++ [c, d]
        exact List.perm_append_comm)
  rcases h2 with ⟨hu_le, hv_le, huv_le, h4_perm⟩
  set q := if ab.1 ≤ cd.1 then (ab.1, ab.2, cd.1, cd.2) else (cd.1, cd.2, ab.1, ab.2)
  set u₁ := q.1; set u₂ := q.2.1; set v₁ := q.2.2.1; set v₂ := q.2.2.2
  rcases h1 u₂ e with ⟨hxy_le, hxy_perm⟩
  set xy := if u₂ ≤ e then (u₂, e) else (e, u₂)
  set x := xy.1; set y := xy.2
  have hu1_le_y : u₁ ≤ y := by
    have : u₂ ≤ y := by
      dsimp only [y, xy]
      split_ifs with h
      · exact h
      · exact le_rfl
    exact le_trans hu_le this
  have h5_perm : [u₁, x, y, v₁, v₂] ~ [a, b, c, d, e] := by
    have p1 : [u₁, x, y, v₁, v₂] ~ [u₁, u₂, e, v₁, v₂] := by
      apply List.Perm.cons
      exact hxy_perm.append_right [v₁, v₂]
    have p2 : [u₁, u₂, e, v₁, v₂] ~ [u₁, u₂, v₁, v₂, e] := by
      apply List.Perm.cons; apply List.Perm.cons
      exact (List.Perm.swap v₁ e [v₂]).trans (List.Perm.cons v₁ (List.Perm.swap v₂ e []))
    have p3 : [u₁, u₂, v₁, v₂, e] ~ [a, b, c, d, e] := h4_perm.append_right [e]
    exact p1.trans (p2.trans p3)
  split_ifs with hxv1 hyv1 hxv2
  · refine ⟨?_, hu1_le_y, hxy_le, hyv1, le_trans hyv1 hv_le⟩
    simpa [Part5.toList] using h5_perm
  · refine ⟨?_, huv_le, hxv1, le_of_not_ge hyv1, hv_le⟩
    have ps : [u₁, x, v₁, y, v₂] ~ [u₁, x, y, v₁, v₂] :=
      List.Perm.cons u₁ (List.Perm.cons x (List.Perm.swap y v₁ [v₂]))
    exact ps.trans h5_perm
  · refine ⟨?_, le_trans huv_le (le_of_not_ge hxv1), le_of_not_ge hxv1, hxy_le, hxv2⟩
    have ps : [u₁, v₁, x, y, v₂] ~ [u₁, x, y, v₁, v₂] :=
      List.Perm.cons u₁ ((List.Perm.swap x v₁ [y, v₂]).trans
        (List.Perm.cons x (List.Perm.swap y v₁ [v₂])))
    exact ps.trans h5_perm
  · refine ⟨?_, le_trans huv_le hv_le, hv_le, le_of_not_ge hxv2, le_trans (le_of_not_ge hxv2) hxy_le⟩
    have ps : [u₁, v₁, v₂, x, y] ~ [u₁, x, y, v₁, v₂] := by
      have : [v₁, v₂] ++ [x, y] ~ [x, y] ++ [v₁, v₂] := List.perm_append_comm
      exact List.Perm.cons u₁ this
    exact ps.trans h5_perm

/-- The `med` field of any valid `Part5` equals index `2` of `sortedList`. -/
theorem part5_med_eq_sorted {α : Type*} [LinearOrder α] {xs : List α} {p : Part5 α}
    (hperm : p.toList ~ xs)
    (hlo₁ : p.lo₁ ≤ p.med) (hlo₂ : p.lo₂ ≤ p.med)
    (hhi₁ : p.med ≤ p.hi₁) (hhi₂ : p.med ≤ p.hi₂) :
    p.med = (sortedList xs)[2]'(by rw [sortedList_length, ← hperm.length_eq]; simp [Part5.toList]) := by
  have hlen : xs.length = 5 := by rw [← hperm.length_eq]; rfl
  symm
  apply sortedList_getElem_eq_of_counts (by omega)
  · rw [← (hperm.filter _).length_eq]
    simp only [Part5.toList, List.filter_cons, List.filter_nil]
    have h1 : decide (p.med < p.med) = false := by simp
    have h2 : decide (p.hi₁ < p.med) = false := by simp [not_lt.mpr hhi₁]
    have h3 : decide (p.hi₂ < p.med) = false := by simp [not_lt.mpr hhi₂]
    rw [h1, h2, h3]
    cases decide (p.lo₁ < p.med) <;> cases decide (p.lo₂ < p.med) <;> simp
  · rw [← (hperm.filter _).length_eq]
    simp only [Part5.toList, List.filter_cons, List.filter_nil]
    have h1 : decide (p.lo₁ ≤ p.med) = true := decide_eq_true hlo₁
    have h2 : decide (p.lo₂ ≤ p.med) = true := decide_eq_true hlo₂
    have h3 : decide (p.med ≤ p.med) = true := decide_eq_true le_rfl
    rw [h1, h2, h3]
    cases decide (p.hi₁ ≤ p.med) <;> cases decide (p.hi₂ ≤ p.med) <;> simp

/-- Exact lower-median of a non-empty list of length `≤ 5` (`(xs.length - 1) / 2`-th smallest
element), using `0, 1, 3, 4, 6` comparisons for lengths `1, 2, 3, 4, 5` respectively. -/
def median5 {α : Type*} [LinearOrder α] : (xs : List α) → xs ≠ [] → CompRes α
  | [a], _ => ⟨a, 0⟩
  | [a, b], _ => ⟨if a ≤ b then a else b, 1⟩
  | [a, b, c], _ =>
      let (x, y) := if a ≤ b then (a, b) else (b, a)
      let m := if y ≤ c then y else if x ≤ c then c else x
      ⟨m, 3⟩
  | [a, b, c, d], _ =>
      let (a₁, b₁) := if a ≤ b then (a, b) else (b, a)
      let (c₁, d₁) := if c ≤ d then (c, d) else (d, c)
      let m := if a₁ ≤ c₁ then (if b₁ ≤ c₁ then b₁ else c₁) else (if a₁ ≤ d₁ then a₁ else d₁)
      ⟨m, 4⟩
  | [a, b, c, d, e], _ =>
      let r := median5Part a b c d e
      ⟨r.val.med, r.comps⟩
  | a :: b :: c :: d :: e :: _ :: _, _ =>
      let r := median5Part a b c d e
      ⟨r.val.med, r.comps⟩

/-- `median5` uses at most `6` comparisons on every nonempty list. -/
theorem median5_compCount_le_six {α : Type*} [LinearOrder α] (xs : List α) (hne : xs ≠ []) :
    (median5 xs hne).comps ≤ 6 := by
  match xs with
  | [_] => simp [median5]
  | [_, _] => simp [median5]
  | [_, _, _] => simp [median5]
  | [_, _, _, _] => simp [median5]
  | [_, _, _, _, _] => simp [median5, median5Part]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [median5, median5Part]

/-- Exact linear ratio bound `5 * (median5 xs hne).comps ≤ 6 * xs.length` for every nonempty list
of length `≤ 5`. -/
theorem median5_compCount_ratio {α : Type*} [LinearOrder α] (xs : List α) (hne : xs ≠ []) :
    5 * (median5 xs hne).comps ≤ 6 * xs.length := by
  match xs with
  | [_] => simp [median5]
  | [_, _] => simp [median5]
  | [_, _, _] => simp [median5]
  | [_, _, _, _] => simp [median5]
  | [_, _, _, _, _] => simp [median5, median5Part]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [median5, median5Part]; omega

/-- `median5` returns the exact lower median `(sortedList xs)[(xs.length - 1) / 2]` for every
nonempty list of length `≤ 5` over any `[LinearOrder α]`. -/
theorem median5_val_eq_sorted {α : Type*} [LinearOrder α] (xs : List α)
    (hne : xs ≠ []) (hle : xs.length ≤ 5) :
    (median5 xs hne).val =
      (sortedList xs)[(xs.length - 1) / 2]'(by
        have hpos : 0 < xs.length := List.length_pos_of_ne_nil hne
        simp only [sortedList_length]; omega) := by
  match xs with
  | [a] =>
      simp [median5, sortedList]
  | [a, b] =>
      simp only [median5, List.length_cons, List.length_nil]
      symm
      apply sortedList_getElem_eq_of_counts (by simp)
      · split_ifs with h
        · simp [not_lt.mpr h]
        · have hba : b ≤ a := le_of_not_ge h
          simp [not_lt.mpr hba]
      · split_ifs with h
        · simp
        · simp
  | [a, b, c] =>
      simp only [median5, List.length_cons, List.length_nil]
      have hpair : ∀ x y : α,
          let p := if x ≤ y then (x, y) else (y, x)
          p.1 ≤ p.2 ∧ [p.1, p.2] ~ [x, y] := fun x y => by
        split_ifs with h
        · exact ⟨h, List.Perm.refl _⟩
        · exact ⟨le_of_not_ge h, List.Perm.swap _ _ _⟩
      rcases hpair a b with ⟨hab_le, hab_perm⟩
      set ab := if a ≤ b then (a, b) else (b, a)
      have h3perm : [ab.1, ab.2, c] ~ [a, b, c] := hab_perm.append_right [c]
      symm
      apply sortedList_getElem_eq_of_counts (by simp)
      · rw [← (h3perm.filter _).length_eq]
        split_ifs with h1 h2 <;> simp only [List.filter_cons, List.filter_nil]
        · have hn1 : decide (ab.2 < ab.2) = false := by simp
          have hn2 : decide (c < ab.2) = false := by simp [not_lt.mpr h1]
          rw [hn1, hn2]; cases decide (ab.1 < ab.2) <;> simp
        · have hn1 : decide (ab.2 < c) = false := by simp [not_lt.mpr (le_of_not_ge h1)]
          have hn2 : decide (c < c) = false := by simp
          rw [hn1, hn2]; cases decide (ab.1 < c) <;> simp
        · have hn1 : decide (ab.1 < ab.1) = false := by simp
          have hn2 : decide (ab.2 < ab.1) = false := by simp [not_lt.mpr hab_le]
          rw [hn1, hn2]; cases decide (c < ab.1) <;> simp
      · rw [← (h3perm.filter _).length_eq]
        split_ifs with h1 h2 <;> simp only [List.filter_cons, List.filter_nil]
        · have hy1 : decide (ab.1 ≤ ab.2) = true := decide_eq_true hab_le
          have hy2 : decide (ab.2 ≤ ab.2) = true := decide_eq_true le_rfl
          rw [hy1, hy2]; cases decide (c ≤ ab.2) <;> simp
        · have hy1 : decide (ab.1 ≤ c) = true := decide_eq_true h2
          have hy2 : decide (c ≤ c) = true := decide_eq_true le_rfl
          rw [hy1, hy2]; cases decide (ab.2 ≤ c) <;> simp
        · have hy1 : decide (ab.1 ≤ ab.1) = true := decide_eq_true le_rfl
          have hy2 : decide (c ≤ ab.1) = true := decide_eq_true (le_of_not_ge h2)
          rw [hy1, hy2]; cases decide (ab.2 ≤ ab.1) <;> simp
  | [a, b, c, d] =>
      simp only [median5, List.length_cons, List.length_nil]
      have hpair : ∀ x y : α,
          let p := if x ≤ y then (x, y) else (y, x)
          p.1 ≤ p.2 ∧ [p.1, p.2] ~ [x, y] := fun x y => by
        split_ifs with h
        · exact ⟨h, List.Perm.refl _⟩
        · exact ⟨le_of_not_ge h, List.Perm.swap _ _ _⟩
      rcases hpair a b with ⟨hab_le, hab_perm⟩
      rcases hpair c d with ⟨hcd_le, hcd_perm⟩
      set ab := if a ≤ b then (a, b) else (b, a)
      set cd := if c ≤ d then (c, d) else (d, c)
      have h4perm : [ab.1, ab.2, cd.1, cd.2] ~ [a, b, c, d] := hab_perm.append hcd_perm
      symm
      apply sortedList_getElem_eq_of_counts (by simp)
      · rw [← (h4perm.filter _).length_eq]
        split_ifs with h1 h2 h3 <;> simp only [List.filter_cons, List.filter_nil]
        · have hnot1 : decide (ab.2 < ab.2) = false := by simp
          have hnot2 : decide (cd.1 < ab.2) = false := by simp [not_lt.mpr h2]
          have hnot3 : decide (cd.2 < ab.2) = false := by simp [not_lt.mpr (le_trans h2 hcd_le)]
          rw [hnot1, hnot2, hnot3]; cases decide (ab.1 < ab.2) <;> simp
        · have hnot1 : decide (ab.2 < cd.1) = false := by simp [not_lt.mpr (le_of_not_ge h2)]
          have hnot2 : decide (cd.1 < cd.1) = false := by simp
          have hnot3 : decide (cd.2 < cd.1) = false := by simp [not_lt.mpr hcd_le]
          rw [hnot1, hnot2, hnot3]; cases decide (ab.1 < cd.1) <;> simp
        · have hnot1 : decide (ab.1 < ab.1) = false := by simp
          have hnot2 : decide (ab.2 < ab.1) = false := by simp [not_lt.mpr hab_le]
          have hnot3 : decide (cd.2 < ab.1) = false := by simp [not_lt.mpr h3]
          rw [hnot1, hnot2, hnot3]; cases decide (cd.1 < ab.1) <;> simp
        · have hnot1 : decide (ab.1 < cd.2) = false := by simp [not_lt.mpr (le_of_not_ge h3)]
          have hnot2 : decide (ab.2 < cd.2) = false := by
            simp [not_lt.mpr (le_trans (le_of_not_ge h3) hab_le)]
          have hnot3 : decide (cd.2 < cd.2) = false := by simp
          rw [hnot1, hnot2, hnot3]; cases decide (cd.1 < cd.2) <;> simp
      · rw [← (h4perm.filter _).length_eq]
        split_ifs with h1 h2 h3 <;> simp only [List.filter_cons, List.filter_nil]
        · have hy1 : decide (ab.1 ≤ ab.2) = true := decide_eq_true hab_le
          have hy2 : decide (ab.2 ≤ ab.2) = true := decide_eq_true le_rfl
          rw [hy1, hy2]; cases decide (cd.1 ≤ ab.2) <;> cases decide (cd.2 ≤ ab.2) <;> simp
        · have hy1 : decide (ab.1 ≤ cd.1) = true := decide_eq_true h1
          have hy2 : decide (cd.1 ≤ cd.1) = true := decide_eq_true le_rfl
          rw [hy1, hy2]; cases decide (ab.2 ≤ cd.1) <;> cases decide (cd.2 ≤ cd.1) <;> simp
        · have hy1 : decide (ab.1 ≤ ab.1) = true := decide_eq_true le_rfl
          have hy2 : decide (cd.1 ≤ ab.1) = true := decide_eq_true (le_of_not_ge h1)
          rw [hy1, hy2]; cases decide (ab.2 ≤ ab.1) <;> cases decide (cd.2 ≤ ab.1) <;> simp
        · have hy1 : decide (cd.1 ≤ cd.2) = true := decide_eq_true hcd_le
          have hy2 : decide (cd.2 ≤ cd.2) = true := decide_eq_true le_rfl
          rw [hy1, hy2]; cases decide (ab.1 ≤ cd.2) <;> cases decide (ab.2 ≤ cd.2) <;> simp
  | [a, b, c, d, e] =>
      rcases median5Part_spec a b c d e with ⟨hp, h1, h2, h3, h4⟩
      simpa [median5] using part5_med_eq_sorted hp h1 h2 h3 h4
  | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      simp at hle

/-- Every value returned by `median5 xs hne` (when `xs.length ≤ 5`) is an element of `xs`. -/
theorem median5_val_mem {α : Type*} [LinearOrder α] (xs : List α)
    (hne : xs ≠ []) (hle : xs.length ≤ 5) :
    (median5 xs hne).val ∈ xs := by
  rw [median5_val_eq_sorted xs hne hle]
  exact (sortedList_perm xs).subset (List.getElem_mem _)

/-- Binary insertion of `x` into a sorted 2-element list `[a, b]` in `2` comparisons. -/
def insert2 {α : Type*} [LinearOrder α] (x a b : α) : CompRes (List α) :=
  ⟨if x ≤ a then [x, a, b] else if x ≤ b then [a, x, b] else [a, b, x], 2⟩

/-- Binary insertion of `x` into a sorted 3-element list `[a, b, c]` in `2` comparisons. -/
def insert3 {α : Type*} [LinearOrder α] (x a b c : α) : CompRes (List α) :=
  ⟨if x ≤ b then
     if x ≤ a then [x, a, b, c] else [a, x, b, c]
   else
     if x ≤ c then [a, b, x, c] else [a, b, c, x], 2⟩

/-- `insert2` produces a sorted permutation of `[x, a, b]` whenever `a ≤ b`. -/
theorem insert2_spec {α : Type*} [LinearOrder α] {x a b : α} (hab : a ≤ b) :
    (insert2 x a b).val ~ [x, a, b] ∧ (insert2 x a b).val.Pairwise (· ≤ ·) := by
  unfold insert2
  split_ifs with h1 h2
  · exact ⟨List.Perm.refl _, by simp [h1, hab, le_trans h1 hab]⟩
  · have hax : a ≤ x := le_of_not_ge h1
    exact ⟨List.Perm.swap x a [b], by simp [hax, h2, hab]⟩
  · have hax : a ≤ x := le_of_not_ge h1
    have hbx : b ≤ x := le_of_not_ge h2
    have hp : [a, b, x] ~ [x, a, b] :=
      (List.Perm.cons a (List.Perm.swap x b [])).trans (List.Perm.swap x a [b])
    exact ⟨hp, by simp [hab, hax, hbx]⟩

/-- `insert3` produces a sorted permutation of `[x, a, b, c]` whenever `a ≤ b ≤ c`. -/
theorem insert3_spec {α : Type*} [LinearOrder α] {x a b c : α} (hab : a ≤ b) (hbc : b ≤ c) :
    (insert3 x a b c).val ~ [x, a, b, c] ∧ (insert3 x a b c).val.Pairwise (· ≤ ·) := by
  unfold insert3
  have hac : a ≤ c := le_trans hab hbc
  split_ifs with h1 h2 h3
  · exact ⟨List.Perm.refl _, by simp [h2, h1, hab, hbc, hac, le_trans h1 hbc]⟩
  · have hax : a ≤ x := le_of_not_ge h2
    exact ⟨List.Perm.swap x a [b, c], by simp [hax, h1, hab, hbc, hac, le_trans h1 hbc]⟩
  · have hbx : b ≤ x := le_of_not_ge h1
    have hax : a ≤ x := le_trans hab hbx
    have hp : [a, b, x, c] ~ [x, a, b, c] :=
      (List.Perm.cons a (List.Perm.swap x b [c])).trans (List.Perm.swap x a [b, c])
    exact ⟨hp, by simp [hab, hax, hac, hbx, hbc, h3]⟩
  · have hbx : b ≤ x := le_of_not_ge h1
    have hcx : c ≤ x := le_of_not_ge h3
    have hax : a ≤ x := le_trans hab hbx
    have hp : [a, b, c, x] ~ [x, a, b, c] :=
      (List.Perm.cons a (List.Perm.cons b (List.Perm.swap x c []))).trans
        ((List.Perm.cons a (List.Perm.swap x b [c])).trans (List.Perm.swap x a [b, c]))
    exact ⟨hp, by simp [hab, hac, hax, hbc, hbx, hcx]⟩

/-- Ford–Johnson merge-insertion sort of 5 elements in exactly `7` comparisons. -/
def sort5Exact {α : Type*} [LinearOrder α] (a b c d e : α) : CompRes (List α) :=
  -- Comp 1 & 2: sort pairs (a, b) and (c, d)
  let (a₁, b₁) := if a ≤ b then (a, b) else (b, a)
  let (c₁, d₁) := if c ≤ d then (c, d) else (d, c)
  -- Comp 3: orient so u₁ ≤ u₂ ≤ v₂ and v₁ ≤ v₂
  let (u₁, u₂, v₁, v₂) := if b₁ ≤ d₁ then (a₁, b₁, c₁, d₁) else (c₁, d₁, a₁, b₁)
  -- Comp 4 & 5: binary-insert e into [u₁, u₂, v₂] (2 comps), then insert v₁ into the prefix before v₂ (2 comps)
  let sorted : List α :=
    if e ≤ u₂ then
      if e ≤ u₁ then
        (insert3 v₁ e u₁ u₂).val ++ [v₂]
      else
        (insert3 v₁ u₁ e u₂).val ++ [v₂]
    else
      if e ≤ v₂ then
        (insert3 v₁ u₁ u₂ e).val ++ [v₂]
      else
        (insert2 v₁ u₁ u₂).val ++ [v₂, e]
  ⟨sorted, 7⟩

/-- `sort5Exact` performs exactly `7` comparisons. -/
theorem sort5Exact_comps {α : Type*} [LinearOrder α] (a b c d e : α) :
    (sort5Exact a b c d e).comps = 7 := rfl

/-- `sort5Exact` produces a nondecreasing permutation of `[a, b, c, d, e]`. -/
theorem sort5Exact_spec {α : Type*} [LinearOrder α] (a b c d e : α) :
    (sort5Exact a b c d e).val ~ [a, b, c, d, e] ∧ (sort5Exact a b c d e).val.Pairwise (· ≤ ·) := by
  unfold sort5Exact
  dsimp only
  have hpair : ∀ x y : α,
      let p := if x ≤ y then (x, y) else (y, x)
      p.1 ≤ p.2 ∧ [p.1, p.2] ~ [x, y] := fun x y => by
    split_ifs with h
    · exact ⟨h, List.Perm.refl _⟩
    · exact ⟨le_of_not_ge h, List.Perm.swap _ _ _⟩
  rcases hpair a b with ⟨hab_le, hab_perm⟩
  rcases hpair c d with ⟨hcd_le, hcd_perm⟩
  set ab := if a ≤ b then (a, b) else (b, a)
  set cd := if c ≤ d then (c, d) else (d, c)
  have h2 :
      let q := if ab.2 ≤ cd.2 then (ab.1, ab.2, cd.1, cd.2) else (cd.1, cd.2, ab.1, ab.2)
      q.1 ≤ q.2.1 ∧ q.2.1 ≤ q.2.2.2 ∧ q.2.2.1 ≤ q.2.2.2 ∧
      [q.1, q.2.1, q.2.2.1, q.2.2.2] ~ [a, b, c, d] := by
    split_ifs with h
    · exact ⟨hab_le, h, hcd_le, hab_perm.append hcd_perm⟩
    · exact ⟨hcd_le, le_of_not_ge h, hab_le, (hcd_perm.append hab_perm).trans (by
        change [c, d] ++ [a, b] ~ [a, b] ++ [c, d]; exact List.perm_append_comm)⟩
  rcases h2 with ⟨hu_le, hu2v2, hv1v2, h4_perm⟩
  set q := if ab.2 ≤ cd.2 then (ab.1, ab.2, cd.1, cd.2) else (cd.1, cd.2, ab.1, ab.2)
  set u₁ := q.1; set u₂ := q.2.1; set v₁ := q.2.2.1; set v₂ := q.2.2.2
  have hu1v2 : u₁ ≤ v₂ := le_trans hu_le hu2v2
  have hperm_helper : ∀ (l : List α), l ~ [v₁, e, u₁, u₂] → l ++ [v₂] ~ [a, b, c, d, e] := by
    intro l hl
    have p1 : l ++ [v₂] ~ [v₁, e, u₁, u₂, v₂] := hl.append_right [v₂]
    have p2 : [v₁, e, u₁, u₂, v₂] ~ [u₁, u₂, v₁, v₂, e] := by
      have s1 : [v₁, e, u₁, u₂, v₂] ~ [u₁, u₂, v₁, e, v₂] := by
        have : [v₁, e] ++ [u₁, u₂] ~ [u₁, u₂] ++ [v₁, e] := List.perm_append_comm
        exact this.append_right [v₂]
      exact s1.trans (List.Perm.cons u₁ (List.Perm.cons u₂ (List.Perm.cons v₁
        (List.Perm.swap v₂ e []))))
    exact p1.trans (p2.trans (h4_perm.append_right [e]))
  split_ifs with h1 h2 h3
  · rcases insert3_spec (x := v₁) h2 hu_le with ⟨hp, hpw⟩
    refine ⟨hperm_helper _ hp, ?_⟩
    rw [List.pairwise_append]
    refine ⟨hpw, by simp, fun x hx y hy => ?_⟩
    simp only [List.mem_singleton] at hy; subst hy
    have hmem : x ∈ [v₁, e, u₁, u₂] := hp.subset hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact hv1v2
    · exact le_trans h1 hu2v2
    · exact hu1v2
    · exact hu2v2
  · have hu1e : u₁ ≤ e := le_of_not_ge h2
    rcases insert3_spec (x := v₁) hu1e h1 with ⟨hp, hpw⟩
    have hp' : (insert3 v₁ u₁ e u₂).val ~ [v₁, e, u₁, u₂] :=
      hp.trans (List.Perm.cons v₁ (List.Perm.swap e u₁ [u₂]))
    refine ⟨hperm_helper _ hp', ?_⟩
    rw [List.pairwise_append]
    refine ⟨hpw, by simp, fun x hx y hy => ?_⟩
    simp only [List.mem_singleton] at hy; subst hy
    have hmem : x ∈ [v₁, e, u₁, u₂] := hp'.subset hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact hv1v2
    · exact le_trans h1 hu2v2
    · exact hu1v2
    · exact hu2v2
  · have hu2e : u₂ ≤ e := le_of_not_ge h1
    rcases insert3_spec (x := v₁) hu_le hu2e with ⟨hp, hpw⟩
    have hp' : (insert3 v₁ u₁ u₂ e).val ~ [v₁, e, u₁, u₂] :=
      hp.trans (List.Perm.cons v₁ ((List.Perm.cons u₁ (List.Perm.swap e u₂ [])).trans
        (List.Perm.swap e u₁ [u₂])))
    refine ⟨hperm_helper _ hp', ?_⟩
    rw [List.pairwise_append]
    refine ⟨hpw, by simp, fun x hx y hy => ?_⟩
    simp only [List.mem_singleton] at hy; subst hy
    have hmem : x ∈ [v₁, e, u₁, u₂] := hp'.subset hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with rfl | rfl | rfl | rfl
    · exact hv1v2
    · exact h3
    · exact hu1v2
    · exact hu2v2
  · have hv2e : v₂ ≤ e := le_of_not_ge h3
    rcases insert2_spec (x := v₁) hu_le with ⟨hp, hpw⟩
    refine ⟨?_, ?_⟩
    · have p1 : (insert2 v₁ u₁ u₂).val ++ [v₂, e] ~ [v₁, u₁, u₂, v₂, e] := hp.append_right [v₂, e]
      have p2 : [v₁, u₁, u₂, v₂, e] ~ [u₁, u₂, v₁, v₂, e] :=
        ((List.Perm.swap u₁ v₁ [u₂]).trans
          (List.Perm.cons u₁ (List.Perm.swap u₂ v₁ []))).append_right [v₂, e]
      exact p1.trans (p2.trans (h4_perm.append_right [e]))
    · rw [List.pairwise_append]
      refine ⟨hpw, by simp [hv2e], fun x hx y hy => ?_⟩
      have hmem : x ∈ [v₁, u₁, u₂] := hp.subset hx
      have hxv2 : x ≤ v₂ := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl
        · exact hv1v2
        · exact hu1v2
        · exact hu2v2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact hxv2
      · exact le_trans hxv2 hv2e

/-- Exact full comparison sort of any list of length `≤ 5`, performing at most `0, 0, 1, 3, 5, 7`
comparisons for lengths `0, 1, 2, 3, 4, 5` respectively (falls back to `sortedList` if `> 5`). -/
def sort5 {α : Type*} [LinearOrder α] : List α → CompRes (List α)
  | [] => ⟨[], 0⟩
  | [a] => ⟨[a], 0⟩
  | [a, b] => ⟨if a ≤ b then [a, b] else [b, a], 1⟩
  | [a, b, c] =>
      let (x, y) := if a ≤ b then (a, b) else (b, a)
      let r := insert2 c x y
      ⟨r.val, 1 + r.comps⟩
  | [a, b, c, d] =>
      let (a₁, b₁) := if a ≤ b then (a, b) else (b, a)
      let (c₁, d₁) := if c ≤ d then (c, d) else (d, c)
      let (u₁, u₂, v₁, v₂) := if b₁ ≤ d₁ then (a₁, b₁, c₁, d₁) else (c₁, d₁, a₁, b₁)
      let r := insert2 v₁ u₁ u₂
      ⟨r.val ++ [v₂], 3 + r.comps⟩
  | [a, b, c, d, e] => sort5Exact a b c d e
  | xs => ⟨sortedList xs, 7⟩

/-- `sort5` uses at most `7` comparisons. -/
theorem sort5_compCount_le_seven {α : Type*} [LinearOrder α] (xs : List α) :
    (sort5 xs).comps ≤ 7 := by
  match xs with
  | [] => simp [sort5]
  | [_] => simp [sort5]
  | [_, _] => simp [sort5]
  | [_, _, _] => simp [sort5, insert2]
  | [_, _, _, _] => simp [sort5, insert2]
  | [_, _, _, _, _] => simp [sort5, sort5Exact]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [sort5]

/-- `sort5` uses at most `2 * xs.length` comparisons on every list of length `≤ 5`. -/
theorem sort5_compCount_le_two_mul {α : Type*} [LinearOrder α] (xs : List α) :
    (sort5 xs).comps ≤ 2 * xs.length := by
  match xs with
  | [] => simp [sort5]
  | [_] => simp [sort5]
  | [_, _] => simp [sort5]
  | [_, _, _] => simp [sort5, insert2]
  | [_, _, _, _] => simp [sort5, insert2]
  | [_, _, _, _, _] => simp [sort5, sort5Exact]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [sort5]; omega

/-- `sort5 xs` computes `sortedList xs` for every list `xs` over any `[LinearOrder α]`. -/
theorem sort5_val_eq_sortedList {α : Type*} [LinearOrder α] :
    ∀ xs : List α, (sort5 xs).val = sortedList xs
  | [] => by simp [sort5, sortedList]
  | [a] => by simp [sort5, sortedList]
  | [a, b] => by
      apply eq_sortedList_of_perm_pairwise
      · simp only [sort5]; split_ifs
        · exact List.Perm.refl _
        · exact List.Perm.swap _ _ _
      · simp only [sort5]; split_ifs with h
        · simp [h]
        · simp [le_of_not_ge h]
  | [a, b, c] => by
      simp only [sort5]
      have hpair : ∀ x y : α,
          let p := if x ≤ y then (x, y) else (y, x)
          p.1 ≤ p.2 ∧ [p.1, p.2] ~ [x, y] := fun x y => by
        split_ifs with h
        · exact ⟨h, List.Perm.refl _⟩
        · exact ⟨le_of_not_ge h, List.Perm.swap _ _ _⟩
      rcases hpair a b with ⟨hab_le, hab_perm⟩
      set ab := if a ≤ b then (a, b) else (b, a)
      rcases insert2_spec (x := c) hab_le with ⟨hp, hpw⟩
      apply eq_sortedList_of_perm_pairwise _ hpw
      have p1 : [c, ab.1, ab.2] ~ [c, a, b] := List.Perm.cons c hab_perm
      have p2 : [c, a, b] ~ [a, b, c] :=
        (List.Perm.swap a c [b]).trans (List.Perm.cons a (List.Perm.swap b c []))
      exact hp.trans (p1.trans p2)
  | [a, b, c, d] => by
      simp only [sort5]
      have hpair : ∀ x y : α,
          let p := if x ≤ y then (x, y) else (y, x)
          p.1 ≤ p.2 ∧ [p.1, p.2] ~ [x, y] := fun x y => by
        split_ifs with h
        · exact ⟨h, List.Perm.refl _⟩
        · exact ⟨le_of_not_ge h, List.Perm.swap _ _ _⟩
      rcases hpair a b with ⟨hab_le, hab_perm⟩
      rcases hpair c d with ⟨hcd_le, hcd_perm⟩
      set ab := if a ≤ b then (a, b) else (b, a)
      set cd := if c ≤ d then (c, d) else (d, c)
      have h2 :
          let q := if ab.2 ≤ cd.2 then (ab.1, ab.2, cd.1, cd.2) else (cd.1, cd.2, ab.1, ab.2)
          q.1 ≤ q.2.1 ∧ q.2.1 ≤ q.2.2.2 ∧ q.2.2.1 ≤ q.2.2.2 ∧
          [q.1, q.2.1, q.2.2.1, q.2.2.2] ~ [a, b, c, d] := by
        split_ifs with h
        · exact ⟨hab_le, h, hcd_le, hab_perm.append hcd_perm⟩
        · exact ⟨hcd_le, le_of_not_ge h, hab_le, (hcd_perm.append hab_perm).trans (by
            change [c, d] ++ [a, b] ~ [a, b] ++ [c, d]; exact List.perm_append_comm)⟩
      rcases h2 with ⟨hu_le, hu2v2, hv1v2, h4_perm⟩
      set q := if ab.2 ≤ cd.2 then (ab.1, ab.2, cd.1, cd.2) else (cd.1, cd.2, ab.1, ab.2)
      rcases insert2_spec (x := q.2.2.1) hu_le with ⟨hp, hpw⟩
      apply eq_sortedList_of_perm_pairwise
      · have p1 : (insert2 q.2.2.1 q.1 q.2.1).val ++ [q.2.2.2] ~
            [q.2.2.1, q.1, q.2.1, q.2.2.2] := hp.append_right [q.2.2.2]
        have p2 : [q.2.2.1, q.1, q.2.1, q.2.2.2] ~ [q.1, q.2.1, q.2.2.1, q.2.2.2] :=
          ((List.Perm.swap q.1 q.2.2.1 [q.2.1]).trans
            (List.Perm.cons q.1 (List.Perm.swap q.2.1 q.2.2.1 []))).append_right [q.2.2.2]
        exact p1.trans (p2.trans h4_perm)
      · rw [List.pairwise_append]
        refine ⟨hpw, by simp, fun x hx y hy => ?_⟩
        simp only [List.mem_singleton] at hy; subst hy
        have hmem : x ∈ [q.2.2.1, q.1, q.2.1] := hp.subset hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl
        · exact hv1v2
        · exact le_trans hu_le hu2v2
        · exact hu2v2
  | [a, b, c, d, e] => by
      rcases sort5Exact_spec a b c d e with ⟨hp, hpw⟩
      exact eq_sortedList_of_perm_pairwise hp hpw
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => rfl

/-! ### Section 5: Exact 3-Way Partition & 5-Group Smart Partition -/

/-- Exact 3-way partition of `xs` against `pivot` into `(L, E, G)` where elements in `L` are
`< pivot`, elements in `E` are `= pivot`, and elements in `G` are `> pivot`, costing exactly
`xs.length` three-way comparisons. -/
def partition3 {α : Type*} [LinearOrder α] (pivot : α) :
    List α → CompRes (List α × List α × List α)
  | [] => ⟨([], [], []), 0⟩
  | x :: xs =>
      let r := partition3 pivot xs
      let (l, e, g) := r.val
      match compare x pivot with
      | .lt => ⟨(x :: l, e, g), r.comps + 1⟩
      | .eq => ⟨(l, x :: e, g), r.comps + 1⟩
      | .gt => ⟨(l, e, x :: g), r.comps + 1⟩

/-- `partition3` performs exactly `xs.length` three-way comparisons. -/
theorem partition3_comps {α : Type*} [LinearOrder α] (pivot : α) (xs : List α) :
    (partition3 pivot xs).comps = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [partition3, List.length_cons]
      cases compare x pivot <;> simp [ih]

/-- Exact filter characterization of `partition3`. -/
theorem partition3_eq_filters {α : Type*} [LinearOrder α] (pivot : α) (xs : List α) :
    (partition3 pivot xs).val =
      (xs.filter (fun x => decide (x < pivot)),
       xs.filter (fun x => decide (x = pivot)),
       xs.filter (fun x => decide (pivot < x))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [partition3, ih, List.filter_cons]
      rcases lt_trichotomy x pivot with hlt | rfl | hgt
      · have hc : compare x pivot = .lt := compare_lt_iff_lt.mpr hlt
        rw [hc]
        simp [hlt, ne_of_lt hlt, not_lt.mpr (le_of_lt hlt)]
      · have hc : compare x x = .eq := compare_eq_iff_eq.mpr rfl
        rw [hc]
        simp
      · have hc : compare x pivot = .gt := compare_gt_iff_gt.mpr hgt
        rw [hc]
        simp [hgt, ne_of_gt hgt, not_lt.mpr (le_of_lt hgt)]

/-- The concatenation `L ++ E ++ G` returned by `partition3` is a permutation of `xs`. -/
theorem partition3_perm {α : Type*} [LinearOrder α] (pivot : α) (xs : List α) :
    let p := (partition3 pivot xs).val
    p.1 ++ p.2.1 ++ p.2.2 ~ xs := by
  induction xs with
  | nil => simp [partition3]
  | cons x xs ih =>
      simp only [partition3]
      cases h : compare x pivot
      · dsimp only
        exact List.Perm.cons x ih
      · dsimp only
        have : (partition3 pivot xs).val.1 ++ x :: (partition3 pivot xs).val.2.1 ++
            (partition3 pivot xs).val.2.2 ~
            x :: ((partition3 pivot xs).val.1 ++ (partition3 pivot xs).val.2.1 ++
              (partition3 pivot xs).val.2.2) := by
          simp only [List.append_assoc]
          exact List.perm_middle
        exact this.trans (List.Perm.cons x ih)
      · dsimp only
        have : (partition3 pivot xs).val.1 ++ (partition3 pivot xs).val.2.1 ++
            x :: (partition3 pivot xs).val.2.2 ~
            x :: ((partition3 pivot xs).val.1 ++ (partition3 pivot xs).val.2.1 ++
              (partition3 pivot xs).val.2.2) :=
          List.perm_middle
        exact this.trans (List.Perm.cons x ih)

/-- 3-way partition of a `Part5` group `(lo₁, lo₂, med, hi₁, hi₂)` against `pivot`.
When `med < pivot`, `lo₁, lo₂, med` are immediately routed to `L` with zero comparisons and only
`hi₁, hi₂` are compared (`3` comparisons total); symmetrically when `med > pivot` (`3` comparisons
total); when `med = pivot`, `med` goes to `E` and the remaining four elements are compared (`5`
comparisons total). -/
def partition5Group {α : Type*} [LinearOrder α] (pivot : α) (p : Part5 α) :
    CompRes (List α × List α × List α) :=
  match compare p.med pivot with
  | .lt =>
      let r := partition3 pivot [p.hi₁, p.hi₂]
      ⟨(p.lo₁ :: p.lo₂ :: p.med :: r.val.1, r.val.2.1, r.val.2.2), 1 + r.comps⟩
  | .gt =>
      let r := partition3 pivot [p.lo₁, p.lo₂]
      ⟨(r.val.1, r.val.2.1, p.med :: p.hi₁ :: p.hi₂ :: r.val.2.2), 1 + r.comps⟩
  | .eq =>
      let r := partition3 pivot [p.lo₁, p.lo₂, p.hi₁, p.hi₂]
      ⟨(r.val.1, p.med :: r.val.2.1, r.val.2.2), 1 + r.comps⟩

/-- Comparison count of `partition5Group`: `5` when `p.med = pivot` and `3` otherwise. -/
theorem partition5Group_comps {α : Type*} [LinearOrder α] (pivot : α) (p : Part5 α) :
    (partition5Group pivot p).comps = if p.med = pivot then 5 else 3 := by
  unfold partition5Group
  rcases lt_trichotomy p.med pivot with hlt | heq | hgt
  · rw [compare_lt_iff_lt.mpr hlt]
    simp [ne_of_lt hlt, partition3_comps]
  · rw [compare_eq_iff_eq.mpr heq]
    simp [heq, partition3_comps]
  · rw [compare_gt_iff_gt.mpr hgt]
    simp [ne_of_gt hgt, partition3_comps]

/-- Exact correctness of `partition5Group`: its three buckets are permutations of the exact
`<`, `=`, and `>` filters of `p.toList`. -/
theorem partition5Group_spec {α : Type*} [LinearOrder α] (pivot : α) (p : Part5 α)
    (hlo₁ : p.lo₁ ≤ p.med) (hlo₂ : p.lo₂ ≤ p.med)
    (hhi₁ : p.med ≤ p.hi₁) (hhi₂ : p.med ≤ p.hi₂) :
    let r := (partition5Group pivot p).val
    r.1 ~ p.toList.filter (fun x => decide (x < pivot)) ∧
    r.2.1 ~ p.toList.filter (fun x => decide (x = pivot)) ∧
    r.2.2 ~ p.toList.filter (fun x => decide (pivot < x)) := by
  unfold partition5Group
  rcases lt_trichotomy p.med pivot with hlt | heq | hgt
  · rw [compare_lt_iff_lt.mpr hlt]
    simp only [partition3_eq_filters, Part5.toList, List.filter_cons]
    have h1 : p.lo₁ < pivot := lt_of_le_of_lt hlo₁ hlt
    have h2 : p.lo₂ < pivot := lt_of_le_of_lt hlo₂ hlt
    simp [h1, h2, hlt, ne_of_lt h1, ne_of_lt h2, ne_of_lt hlt,
      not_lt.mpr (le_of_lt h1), not_lt.mpr (le_of_lt h2), not_lt.mpr (le_of_lt hlt)]
  · rw [compare_eq_iff_eq.mpr heq]
    simp only [partition3_eq_filters, Part5.toList]
    have hsplit : [p.lo₁, p.lo₂, p.med, p.hi₁, p.hi₂] =
        [p.lo₁, p.lo₂] ++ p.med :: [p.hi₁, p.hi₂] := rfl
    have hsplit4 : [p.lo₁, p.lo₂, p.hi₁, p.hi₂] = [p.lo₁, p.lo₂] ++ [p.hi₁, p.hi₂] := rfl
    rw [hsplit, hsplit4, List.filter_append, List.filter_append, List.filter_append,
      List.filter_append, List.filter_append, List.filter_append]
    simp only [List.filter_cons, heq, lt_self_iff_false, decide_false, decide_true,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨List.Perm.refl _, List.perm_middle.symm, List.Perm.refl _⟩
  · rw [compare_gt_iff_gt.mpr hgt]
    simp only [partition3_eq_filters, Part5.toList]
    have h1 : pivot < p.hi₁ := lt_of_lt_of_le hgt hhi₁
    have h2 : pivot < p.hi₂ := lt_of_lt_of_le hgt hhi₂
    have hsplit : [p.lo₁, p.lo₂, p.med, p.hi₁, p.hi₂] =
        [p.lo₁, p.lo₂] ++ [p.med, p.hi₁, p.hi₂] := rfl
    rw [hsplit, List.filter_append, List.filter_append, List.filter_append]
    have hlt_tail : [p.med, p.hi₁, p.hi₂].filter (fun x => decide (x < pivot)) = [] := by
      simp [not_lt.mpr (le_of_lt hgt), not_lt.mpr (le_of_lt h1), not_lt.mpr (le_of_lt h2)]
    have heq_tail : [p.med, p.hi₁, p.hi₂].filter (fun x => decide (x = pivot)) = [] := by
      simp [ne_of_gt hgt, ne_of_gt h1, ne_of_gt h2]
    have hgt_tail : [p.med, p.hi₁, p.hi₂].filter (fun x => decide (pivot < x)) =
        [p.med, p.hi₁, p.hi₂] := by
      simp [hgt, h1, h2]
    rw [hlt_tail, heq_tail, hgt_tail, List.append_nil, List.append_nil]
    refine ⟨List.Perm.refl _, List.Perm.refl _, ?_⟩
    exact (show [p.med, p.hi₁, p.hi₂] ++ [p.lo₁, p.lo₂].filter (fun x => decide (pivot < x)) ~
        [p.lo₁, p.lo₂].filter (fun x => decide (pivot < x)) ++ [p.med, p.hi₁, p.hi₂] from
      List.perm_append_comm)

/-! ### Section 6: Compiled Decision-Tree 5-Element Primitives -/

/-- Helper tree sorting a pair `(i, j)` under `lexKey v` in at most `1` comparison. -/
def sort2Tree {n : ℕ} (i j : Fin n) : DecisionTree n (Fin n × Fin n) :=
  (DecisionTree.cmpLex i j).map fun b => if b then (i, j) else (j, i)

/-- Depth of `sort2Tree` is at most `1`. -/
theorem sort2Tree_depth_le {n : ℕ} (i j : Fin n) : (sort2Tree i j).depth ≤ 1 := by
  rw [sort2Tree, DecisionTree.map_depth]
  exact DecisionTree.cmpLex_depth_le i j

/-- `sort2Tree` orders `(i, j)` by `lexKey v` and preserves the pair as a permutation. -/
theorem sort2Tree_spec {n : ℕ} {α : Type*} [LinearOrder α] (v : Fin n → α) (i j : Fin n) :
    let p := (sort2Tree i j).eval v
    lexKey v p.1 ≤ lexKey v p.2 ∧ [p.1, p.2] ~ [i, j] := by
  simp only [sort2Tree, DecisionTree.map_eval, DecisionTree.cmpLex_eval]
  by_cases h : lexKey v i < lexKey v j
  · simp [h, le_of_lt h]
  · simp [h, not_lt.mp h, List.Perm.swap]

/-- Compiled 6-comparison `DecisionTree` implementing `median5Part` under the strict total order
`lexKey v`. -/
def median5PartTree {n : ℕ} (a b c d e : Fin n) : DecisionTree n (Part5 (Fin n)) :=
  (sort2Tree a b).bind fun (a₁, b₁) =>
  (sort2Tree c d).bind fun (c₁, d₁) =>
  (DecisionTree.cmpLex a₁ c₁).bind fun h_ac =>
    let (u₁, u₂, v₁, v₂) := if h_ac then (a₁, b₁, c₁, d₁) else (c₁, d₁, a₁, b₁)
    (sort2Tree u₂ e).bind fun (x, y) =>
    (DecisionTree.cmpLex x v₁).bind fun h_xv1 =>
      if h_xv1 then
        (DecisionTree.cmpLex y v₁).map fun h_yv1 =>
          if h_yv1 then ⟨u₁, x, y, v₁, v₂⟩ else ⟨u₁, x, v₁, y, v₂⟩
      else
        (DecisionTree.cmpLex x v₂).map fun h_xv2 =>
          if h_xv2 then ⟨u₁, v₁, x, y, v₂⟩ else ⟨u₁, v₁, v₂, x, y⟩

/-- `median5PartTree` has worst-case comparison depth at most `6`. -/
theorem median5PartTree_depth_le_six {n : ℕ} (a b c d e : Fin n) :
    (median5PartTree a b c d e).depth ≤ 6 := by
  unfold median5PartTree
  refine le_trans (DecisionTree.bind_depth_le _ _ 5 fun ⟨a₁, b₁⟩ => ?_)
    (Nat.add_le_add_right (sort2Tree_depth_le a b) 5)
  refine le_trans (DecisionTree.bind_depth_le _ _ 4 fun ⟨c₁, d₁⟩ => ?_)
    (Nat.add_le_add_right (sort2Tree_depth_le c d) 4)
  refine le_trans (DecisionTree.bind_depth_le _ _ 3 fun h_ac => ?_)
    (Nat.add_le_add_right (DecisionTree.cmpLex_depth_le a₁ c₁) 3)
  dsimp only
  refine le_trans (DecisionTree.bind_depth_le _ _ 2 fun ⟨x, y⟩ => ?_)
    (Nat.add_le_add_right (sort2Tree_depth_le _ _) 2)
  refine le_trans (DecisionTree.bind_depth_le _ _ 1 fun h_xv1 => ?_)
    (Nat.add_le_add_right (DecisionTree.cmpLex_depth_le _ _) 1)
  cases h_xv1
  · simp only [Bool.false_eq_true, ↓reduceIte, DecisionTree.map_depth]
    exact DecisionTree.cmpLex_depth_le _ _
  · simp only [↓reduceIte, DecisionTree.map_depth]
    exact DecisionTree.cmpLex_depth_le _ _

/-- `median5PartTree` produces a `lexKey`-partitioned permutation of `[a, b, c, d, e]`. -/
theorem median5PartTree_spec {n : ℕ} {α : Type*} [LinearOrder α]
    (v : Fin n → α) (a b c d e : Fin n) :
    let p := (median5PartTree a b c d e).eval v
    p.toList ~ [a, b, c, d, e] ∧
    lexKey v p.lo₁ ≤ lexKey v p.med ∧ lexKey v p.lo₂ ≤ lexKey v p.med ∧
    lexKey v p.med ≤ lexKey v p.hi₁ ∧ lexKey v p.med ≤ lexKey v p.hi₂ := by
  unfold median5PartTree
  simp only [DecisionTree.bind_eval, DecisionTree.cmpLex_eval]
  have hab := sort2Tree_spec v a b
  have hcd := sort2Tree_spec v c d
  set p1 := (sort2Tree a b).eval v
  set p2 := (sort2Tree c d).eval v
  rcases p1 with ⟨a₁, b₁⟩
  rcases p2 with ⟨c₁, d₁⟩
  dsimp only at hab hcd ⊢
  have h2 :
      let q := if decide (lexKey v a₁ < lexKey v c₁) then (a₁, b₁, c₁, d₁) else (c₁, d₁, a₁, b₁)
      lexKey v q.1 ≤ lexKey v q.2.1 ∧ lexKey v q.2.2.1 ≤ lexKey v q.2.2.2 ∧
      lexKey v q.1 ≤ lexKey v q.2.2.1 ∧
      [q.1, q.2.1, q.2.2.1, q.2.2.2] ~ [a, b, c, d] := by
    by_cases h : lexKey v a₁ < lexKey v c₁
    · simp only [h, decide_true, ↓reduceIte]
      exact ⟨hab.1, hcd.1, le_of_lt h, hab.2.append hcd.2⟩
    · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hcd.1, hab.1, not_lt.mp h, (hcd.2.append hab.2).trans (by
        change [c, d] ++ [a, b] ~ [a, b] ++ [c, d]; exact List.perm_append_comm)⟩
  rcases h2 with ⟨hu_le, hv_le, huv_le, h4_perm⟩
  set q := if decide (lexKey v a₁ < lexKey v c₁) then (a₁, b₁, c₁, d₁) else (c₁, d₁, a₁, b₁)
  set u₁ := q.1; set u₂ := q.2.1; set v₁ := q.2.2.1; set v₂ := q.2.2.2
  have hxy := sort2Tree_spec v u₂ e
  set pxy := (sort2Tree u₂ e).eval v
  rcases pxy with ⟨x, y⟩
  dsimp only at hxy ⊢
  have hu1_le_y : lexKey v u₁ ≤ lexKey v y := by
    have hu2y : lexKey v u₂ ≤ lexKey v y := by
      have : u₂ ∈ [x, y] := hxy.2.symm.subset (by simp)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with rfl | rfl
      · exact hxy.1
      · exact le_rfl
    exact le_trans hu_le hu2y
  have h5_perm : [u₁, x, y, v₁, v₂] ~ [a, b, c, d, e] := by
    have p1 : [u₁, x, y, v₁, v₂] ~ [u₁, u₂, e, v₁, v₂] :=
      List.Perm.cons u₁ (hxy.2.append_right [v₁, v₂])
    have p2 : [u₁, u₂, e, v₁, v₂] ~ [u₁, u₂, v₁, v₂, e] :=
      List.Perm.cons u₁ (List.Perm.cons u₂
        ((List.Perm.swap v₁ e [v₂]).trans (List.Perm.cons v₁ (List.Perm.swap v₂ e []))))
    exact p1.trans (p2.trans (h4_perm.append_right [e]))
  by_cases hxv1 : lexKey v x < lexKey v v₁
  · simp only [hxv1, decide_true, ↓reduceIte, DecisionTree.map_eval, DecisionTree.cmpLex_eval]
    by_cases hyv1 : lexKey v y < lexKey v v₁
    · simp only [hyv1, decide_true, ↓reduceIte, Part5.toList]
      exact ⟨h5_perm, hu1_le_y, hxy.1, le_of_lt hyv1, le_trans (le_of_lt hyv1) hv_le⟩
    · simp only [hyv1, decide_false, Bool.false_eq_true, ↓reduceIte, Part5.toList]
      have ps : [u₁, x, v₁, y, v₂] ~ [u₁, x, y, v₁, v₂] :=
        List.Perm.cons u₁ (List.Perm.cons x (List.Perm.swap y v₁ [v₂]))
      exact ⟨ps.trans h5_perm, huv_le, le_of_lt hxv1, not_lt.mp hyv1, hv_le⟩
  · simp only [hxv1, decide_false, Bool.false_eq_true, ↓reduceIte, DecisionTree.map_eval,
      DecisionTree.cmpLex_eval]
    have hv1x : lexKey v v₁ ≤ lexKey v x := not_lt.mp hxv1
    by_cases hxv2 : lexKey v x < lexKey v v₂
    · simp only [hxv2, decide_true, ↓reduceIte, Part5.toList]
      have ps : [u₁, v₁, x, y, v₂] ~ [u₁, x, y, v₁, v₂] :=
        List.Perm.cons u₁ ((List.Perm.swap x v₁ [y, v₂]).trans
          (List.Perm.cons x (List.Perm.swap y v₁ [v₂])))
      exact ⟨ps.trans h5_perm, le_trans huv_le hv1x, hv1x, hxy.1, le_of_lt hxv2⟩
    · simp only [hxv2, decide_false, Bool.false_eq_true, ↓reduceIte, Part5.toList]
      have hv2x : lexKey v v₂ ≤ lexKey v x := not_lt.mp hxv2
      have ps : [u₁, v₁, v₂, x, y] ~ [u₁, x, y, v₁, v₂] :=
        List.Perm.cons u₁ (show [v₁, v₂] ++ [x, y] ~ [x, y] ++ [v₁, v₂] from List.perm_append_comm)
      exact ⟨ps.trans h5_perm, le_trans huv_le hv_le, hv_le, hv2x, le_trans hv2x hxy.1⟩

/-- Compiled binary insertion of index `x` into sorted `[a, b]` under `lexKey v` in depth `≤ 2`. -/
def insert2Tree {n : ℕ} (x a b : Fin n) : DecisionTree n (List (Fin n)) :=
  (DecisionTree.cmpLex x a).bind fun h1 =>
    if h1 then .leaf [x, a, b]
    else (DecisionTree.cmpLex x b).map fun h2 =>
      if h2 then [a, x, b] else [a, b, x]

/-- `insert2Tree` has depth at most `2`. -/
theorem insert2Tree_depth_le {n : ℕ} (x a b : Fin n) : (insert2Tree x a b).depth ≤ 2 := by
  unfold insert2Tree
  refine le_trans (DecisionTree.bind_depth_le _ _ 1 fun h1 => ?_) ?_
  · split_ifs
    · simp [DecisionTree.depth]
    · rw [DecisionTree.map_depth]; exact DecisionTree.cmpLex_depth_le x b
  · have := DecisionTree.cmpLex_depth_le x a; omega

/-- `insert2Tree` sorts `[x, a, b]` by `lexKey v` whenever `lexKey v a ≤ lexKey v b`. -/
theorem insert2Tree_spec {n : ℕ} {α : Type*} [LinearOrder α] (v : Fin n → α)
    {x a b : Fin n} (hab : lexKey v a ≤ lexKey v b) :
    (insert2Tree x a b).eval v ~ [x, a, b] ∧
    ((insert2Tree x a b).eval v).Pairwise (fun i j => lexKey v i ≤ lexKey v j) := by
  unfold insert2Tree
  simp only [DecisionTree.bind_eval, DecisionTree.cmpLex_eval]
  by_cases h1 : lexKey v x < lexKey v a
  · simp only [h1, decide_true, ↓reduceIte, DecisionTree.eval]
    exact ⟨List.Perm.refl _, by simp [le_of_lt h1, hab, le_trans (le_of_lt h1) hab]⟩
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, DecisionTree.map_eval,
      DecisionTree.cmpLex_eval]
    have hax : lexKey v a ≤ lexKey v x := not_lt.mp h1
    by_cases h2 : lexKey v x < lexKey v b
    · simp only [h2, decide_true, ↓reduceIte]
      exact ⟨List.Perm.swap x a [b], by simp [hax, le_of_lt h2, hab]⟩
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hbx : lexKey v b ≤ lexKey v x := not_lt.mp h2
      have hp : [a, b, x] ~ [x, a, b] :=
        (List.Perm.cons a (List.Perm.swap x b [])).trans (List.Perm.swap x a [b])
      exact ⟨hp, by simp [hab, hax, hbx]⟩

/-- Compiled binary insertion of index `x` into sorted `[a, b, c]` under `lexKey v` in depth `≤ 2`. -/
def insert3Tree {n : ℕ} (x a b c : Fin n) : DecisionTree n (List (Fin n)) :=
  (DecisionTree.cmpLex x b).bind fun h1 =>
    if h1 then
      (DecisionTree.cmpLex x a).map fun h2 =>
        if h2 then [x, a, b, c] else [a, x, b, c]
    else
      (DecisionTree.cmpLex x c).map fun h3 =>
        if h3 then [a, b, x, c] else [a, b, c, x]

/-- `insert3Tree` has depth at most `2`. -/
theorem insert3Tree_depth_le {n : ℕ} (x a b c : Fin n) : (insert3Tree x a b c).depth ≤ 2 := by
  unfold insert3Tree
  refine le_trans (DecisionTree.bind_depth_le _ _ 1 fun h1 => ?_) ?_
  · split_ifs
    · rw [DecisionTree.map_depth]; exact DecisionTree.cmpLex_depth_le x a
    · rw [DecisionTree.map_depth]; exact DecisionTree.cmpLex_depth_le x c
  · have := DecisionTree.cmpLex_depth_le x b; omega

/-- `insert3Tree` sorts `[x, a, b, c]` by `lexKey v` whenever `lexKey v a ≤ lexKey v b ≤ lexKey v c`. -/
theorem insert3Tree_spec {n : ℕ} {α : Type*} [LinearOrder α] (v : Fin n → α)
    {x a b c : Fin n} (hab : lexKey v a ≤ lexKey v b) (hbc : lexKey v b ≤ lexKey v c) :
    (insert3Tree x a b c).eval v ~ [x, a, b, c] ∧
    ((insert3Tree x a b c).eval v).Pairwise (fun i j => lexKey v i ≤ lexKey v j) := by
  unfold insert3Tree
  simp only [DecisionTree.bind_eval, DecisionTree.cmpLex_eval]
  have hac : lexKey v a ≤ lexKey v c := le_trans hab hbc
  by_cases h1 : lexKey v x < lexKey v b
  · simp only [h1, decide_true, ↓reduceIte, DecisionTree.map_eval, DecisionTree.cmpLex_eval]
    by_cases h2 : lexKey v x < lexKey v a
    · simp only [h2, decide_true, ↓reduceIte]
      exact ⟨List.Perm.refl _,
        by simp [le_of_lt h2, le_of_lt h1, hab, hbc, hac, le_trans (le_of_lt h1) hbc]⟩
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hax : lexKey v a ≤ lexKey v x := not_lt.mp h2
      exact ⟨List.Perm.swap x a [b, c],
        by simp [hax, le_of_lt h1, hab, hbc, hac, le_trans (le_of_lt h1) hbc]⟩
  · simp only [h1, decide_false, Bool.false_eq_true, ↓reduceIte, DecisionTree.map_eval,
      DecisionTree.cmpLex_eval]
    have hbx : lexKey v b ≤ lexKey v x := not_lt.mp h1
    have hax : lexKey v a ≤ lexKey v x := le_trans hab hbx
    by_cases h3 : lexKey v x < lexKey v c
    · simp only [h3, decide_true, ↓reduceIte]
      have hp : [a, b, x, c] ~ [x, a, b, c] :=
        (List.Perm.cons a (List.Perm.swap x b [c])).trans (List.Perm.swap x a [b, c])
      exact ⟨hp, by simp [hab, hax, hac, hbx, hbc, le_of_lt h3]⟩
    · simp only [h3, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hcx : lexKey v c ≤ lexKey v x := not_lt.mp h3
      have hp : [a, b, c, x] ~ [x, a, b, c] :=
        (List.Perm.cons a (List.Perm.cons b (List.Perm.swap x c []))).trans
          ((List.Perm.cons a (List.Perm.swap x b [c])).trans (List.Perm.swap x a [b, c]))
      exact ⟨hp, by simp [hab, hac, hax, hbc, hbx, hcx]⟩

/-- Compiled `DecisionTree` sorting up to `5` indices by `lexKey v` in depth `≤ 7`
(and `≤ 2 * idxs.length`). -/
def sort5Tree {n : ℕ} : List (Fin n) → DecisionTree n (List (Fin n))
  | [] => .leaf []
  | [a] => .leaf [a]
  | [a, b] => (sort2Tree a b).map fun p => [p.1, p.2]
  | [a, b, c] => (sort2Tree a b).bind fun p => insert2Tree c p.1 p.2
  | [a, b, c, d] =>
      (sort2Tree a b).bind fun (a₁, b₁) =>
      (sort2Tree c d).bind fun (c₁, d₁) =>
      (DecisionTree.cmpLex b₁ d₁).bind fun h_bd =>
        let (u₁, u₂, v₁, v₂) := if h_bd then (a₁, b₁, c₁, d₁) else (c₁, d₁, a₁, b₁)
        (insert2Tree v₁ u₁ u₂).map fun l => l ++ [v₂]
  | [a, b, c, d, e] =>
      (sort2Tree a b).bind fun (a₁, b₁) =>
      (sort2Tree c d).bind fun (c₁, d₁) =>
      (DecisionTree.cmpLex b₁ d₁).bind fun h_bd =>
        let (u₁, u₂, v₁, v₂) := if h_bd then (a₁, b₁, c₁, d₁) else (c₁, d₁, a₁, b₁)
        (DecisionTree.cmpLex e u₂).bind fun h_eu2 =>
          if h_eu2 then
            (DecisionTree.cmpLex e u₁).bind fun h_eu1 =>
              if h_eu1 then (insert3Tree v₁ e u₁ u₂).map (· ++ [v₂])
              else (insert3Tree v₁ u₁ e u₂).map (· ++ [v₂])
          else
            (DecisionTree.cmpLex e v₂).bind fun h_ev2 =>
              if h_ev2 then (insert3Tree v₁ u₁ u₂ e).map (· ++ [v₂])
              else (insert2Tree v₁ u₁ u₂).map (· ++ [v₂, e])
  | xs => .leaf xs

/-- `sort5Tree` has comparison depth at most `7` and at most `2 * xs.length`. -/
theorem sort5Tree_depth_le {n : ℕ} (xs : List (Fin n)) :
    (sort5Tree xs).depth ≤ 7 ∧ (sort5Tree xs).depth ≤ 2 * xs.length := by
  match xs with
  | [] => simp [sort5Tree, DecisionTree.depth]
  | [_] => simp [sort5Tree, DecisionTree.depth]
  | [a, b] =>
      have h := sort2Tree_depth_le a b
      simp [sort5Tree, DecisionTree.map_depth]; omega
  | [a, b, c] =>
      unfold sort5Tree
      have h1 := sort2Tree_depth_le a b
      have h2 := DecisionTree.bind_depth_le (sort2Tree a b) (fun p => insert2Tree c p.1 p.2) 2
        (fun p => insert2Tree_depth_le c p.1 p.2)
      simp only [List.length_cons, List.length_nil]; omega
  | [a, b, c, d] =>
      have h5 : (sort5Tree [a, b, c, d]).depth ≤ 5 := by
        simp only [sort5Tree]
        have h0 : (sort2Tree a b).depth ≤ 1 := sort2Tree_depth_le a b
        refine le_trans (DecisionTree.bind_depth_le (sort2Tree a b) _ 4 fun ⟨a₁, b₁⟩ => ?_)
          (by omega)
        have h1 : (sort2Tree c d).depth ≤ 1 := sort2Tree_depth_le c d
        refine le_trans (DecisionTree.bind_depth_le (sort2Tree c d) _ 3 fun ⟨c₁, d₁⟩ => ?_)
          (by omega)
        have h2 : (DecisionTree.cmpLex b₁ d₁).depth ≤ 1 := DecisionTree.cmpLex_depth_le b₁ d₁
        refine le_trans (DecisionTree.bind_depth_le (DecisionTree.cmpLex b₁ d₁) _ 2
          fun h_bd => ?_) (by omega)
        dsimp only; rw [DecisionTree.map_depth]; exact insert2Tree_depth_le _ _ _
      simp only [List.length_cons, List.length_nil]; omega
  | [a, b, c, d, e] =>
      have h7 : (sort5Tree [a, b, c, d, e]).depth ≤ 7 := by
        simp only [sort5Tree]
        refine le_trans (DecisionTree.bind_depth_le (sort2Tree a b) _ 6 fun ⟨a₁, b₁⟩ => ?_)
          (Nat.add_le_add_right (sort2Tree_depth_le a b) 6)
        refine le_trans (DecisionTree.bind_depth_le (sort2Tree c d) _ 5 fun ⟨c₁, d₁⟩ => ?_)
          (Nat.add_le_add_right (sort2Tree_depth_le c d) 5)
        refine le_trans (DecisionTree.bind_depth_le (DecisionTree.cmpLex b₁ d₁) _ 4
          fun h_bd => ?_) (Nat.add_le_add_right (DecisionTree.cmpLex_depth_le b₁ d₁) 4)
        dsimp only
        refine le_trans (DecisionTree.bind_depth_le _ _ 3 fun h_eu2 => ?_)
          (Nat.add_le_add_right (DecisionTree.cmpLex_depth_le _ _) 3)
        cases h_eu2
        · simp only [Bool.false_eq_true, ↓reduceIte]
          refine le_trans (DecisionTree.bind_depth_le _ _ 2 fun h_ev2 => ?_)
            (Nat.add_le_add_right (DecisionTree.cmpLex_depth_le _ _) 2)
          cases h_ev2
          · simp only [Bool.false_eq_true, ↓reduceIte, DecisionTree.map_depth]
            exact insert2Tree_depth_le _ _ _
          · simp only [↓reduceIte, DecisionTree.map_depth]
            exact insert3Tree_depth_le _ _ _ _
        · simp only [↓reduceIte]
          refine le_trans (DecisionTree.bind_depth_le _ _ 2 fun h_eu1 => ?_)
            (Nat.add_le_add_right (DecisionTree.cmpLex_depth_le _ _) 2)
          cases h_eu1
          · simp only [Bool.false_eq_true, ↓reduceIte, DecisionTree.map_depth]
            exact insert3Tree_depth_le _ _ _ _
          · simp only [↓reduceIte, DecisionTree.map_depth]
            exact insert3Tree_depth_le _ _ _ _
      simp only [List.length_cons, List.length_nil]; omega
  | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      simp [sort5Tree, DecisionTree.depth]

private theorem mem_leaves_map_aux {n : ℕ} {β γ : Type*} (f : β → γ)
    (t : DecisionTree n β) {y : γ} (hy : y ∈ (t.map f).leaves) :
    ∃ x ∈ t.leaves, f x = y := by
  induction t with
  | leaf a =>
      simp only [DecisionTree.map, DecisionTree.leaves, List.mem_singleton] at hy
      exact ⟨a, by simp [DecisionTree.leaves], hy.symm⟩
  | node i j l r ihl ihr =>
      simp only [DecisionTree.map, DecisionTree.leaves, List.mem_append] at hy ⊢
      rcases hy with hl | hr
      · rcases ihl hl with ⟨x, hx, rfl⟩; exact ⟨x, Or.inl hx, rfl⟩
      · rcases ihr hr with ⟨x, hx, rfl⟩; exact ⟨x, Or.inr hx, rfl⟩

private theorem sort2Tree_leaves_perm_aux {n : ℕ} (x y : Fin n) {p : Fin n × Fin n}
    (hp : p ∈ (sort2Tree x y).leaves) : [p.1, p.2] ~ [x, y] := by
  simp only [sort2Tree, DecisionTree.cmpLex] at hp
  split_ifs at hp <;> simp [DecisionTree.map, DecisionTree.leaves] at hp
  · subst hp; exact List.Perm.swap _ _ _
  · rcases hp with rfl | rfl
    · exact List.Perm.swap _ _ _
    · exact List.Perm.refl _
  · rcases hp with rfl | rfl
    · exact List.Perm.refl _
    · exact List.Perm.swap _ _ _

private theorem insert2Tree_leaves_perm_aux {n : ℕ} (x y z : Fin n) {r : List (Fin n)}
    (hr : r ∈ (insert2Tree x y z).leaves) : r ~ [x, y, z] := by
  rcases DecisionTree.mem_leaves_bind hr with ⟨b1, _, hr1⟩
  cases b1
  · simp only [Bool.false_eq_true, ↓reduceIte] at hr1
    have : r = [y, x, z] ∨ r = [y, z, x] := by
      simp only [DecisionTree.cmpLex] at hr1
      split_ifs at hr1 <;> simp [DecisionTree.map, DecisionTree.leaves] at hr1 <;> tauto
    rcases this with rfl | rfl
    · exact List.Perm.swap _ _ _
    · exact (List.Perm.cons y (List.Perm.swap x z [])).trans (List.Perm.swap x y [z])
  · simp only [↓reduceIte, DecisionTree.leaves, List.mem_singleton] at hr1
    subst hr1; exact List.Perm.refl _

private theorem insert3Tree_leaves_perm_aux {n : ℕ} (x y z w : Fin n) {r : List (Fin n)}
    (hr : r ∈ (insert3Tree x y z w).leaves) : r ~ [x, y, z, w] := by
  rcases DecisionTree.mem_leaves_bind hr with ⟨b1, _, hr1⟩
  cases b1
  · simp only [Bool.false_eq_true, ↓reduceIte] at hr1
    have : r = [y, z, x, w] ∨ r = [y, z, w, x] := by
      simp only [DecisionTree.cmpLex] at hr1
      split_ifs at hr1 <;> simp [DecisionTree.map, DecisionTree.leaves] at hr1 <;> tauto
    rcases this with rfl | rfl
    · exact (List.Perm.cons y (List.Perm.swap x z [w])).trans (List.Perm.swap x y [z, w])
    · exact (List.Perm.cons y (List.Perm.cons z (List.Perm.swap x w []))).trans
        ((List.Perm.cons y (List.Perm.swap x z [w])).trans (List.Perm.swap x y [z, w]))
  · simp only [↓reduceIte] at hr1
    have : r = [x, y, z, w] ∨ r = [y, x, z, w] := by
      simp only [DecisionTree.cmpLex] at hr1
      split_ifs at hr1 <;> simp [DecisionTree.map, DecisionTree.leaves] at hr1 <;> tauto
    rcases this with rfl | rfl
    · exact List.Perm.refl _
    · exact List.Perm.swap _ _ _

/-- Every leaf of `sort5Tree xs` is a permutation of `xs`. -/
theorem sort5Tree_leaves_perm {n : ℕ} (xs : List (Fin n)) :
    ∀ l ∈ (sort5Tree xs).leaves, l ~ xs := by
  intro l hl
  match xs with
  | [] =>
      simp only [sort5Tree, DecisionTree.leaves, List.mem_singleton] at hl
      subst hl; exact List.Perm.refl _
  | [a] =>
      simp only [sort5Tree, DecisionTree.leaves, List.mem_singleton] at hl
      subst hl; exact List.Perm.refl _
  | [a, b] =>
      rcases mem_leaves_map_aux _ _ hl with ⟨p, hp, rfl⟩
      exact sort2Tree_leaves_perm_aux a b hp
  | [a, b, c] =>
      rcases DecisionTree.mem_leaves_bind hl with ⟨p, hp, hlp⟩
      have hp1 := insert2Tree_leaves_perm_aux c p.1 p.2 hlp
      have hp2 := List.Perm.cons c (sort2Tree_leaves_perm_aux a b hp)
      have hp3 : [c, a, b] ~ [a, b, c] :=
        (List.Perm.swap a c [b]).trans (List.Perm.cons a (List.Perm.swap b c []))
      exact hp1.trans (hp2.trans hp3)
  | [a, b, c, d] =>
      rcases DecisionTree.mem_leaves_bind hl with ⟨p1, hp1, hl1⟩
      rcases DecisionTree.mem_leaves_bind hl1 with ⟨p2, hp2, hl2⟩
      rcases DecisionTree.mem_leaves_bind hl2 with ⟨hbd, _, hl3⟩
      rcases mem_leaves_map_aux _ _ hl3 with ⟨r, hr, rfl⟩
      have hrp := insert2Tree_leaves_perm_aux _ _ _ hr
      have h4 : [p1.1, p1.2, p2.1, p2.2] ~ [a, b, c, d] :=
        (sort2Tree_leaves_perm_aux a b hp1).append (sort2Tree_leaves_perm_aux c d hp2)
      cases hbd
      · dsimp only at hrp ⊢
        have p_1 := hrp.append_right [p1.2]
        have p_2 : [p1.1, p2.1, p2.2, p1.2] ~ [p1.1, p1.2, p2.1, p2.2] :=
          List.Perm.cons p1.1 ((List.Perm.cons p2.1 (List.Perm.swap p1.2 p2.2 [])).trans
            (List.Perm.swap p1.2 p2.1 [p2.2]))
        exact p_1.trans (p_2.trans h4)
      · dsimp only at hrp ⊢
        have p_1 := hrp.append_right [p2.2]
        have p_2 : [p2.1, p1.1, p1.2, p2.2] ~ [p1.1, p1.2, p2.1, p2.2] :=
          ((List.Perm.swap p1.1 p2.1 [p1.2]).trans
            (List.Perm.cons p1.1 (List.Perm.swap p1.2 p2.1 []))).append_right [p2.2]
        exact p_1.trans (p_2.trans h4)
  | [a, b, c, d, e] =>
      rcases DecisionTree.mem_leaves_bind hl with ⟨p1, hp1, hl1⟩
      rcases DecisionTree.mem_leaves_bind hl1 with ⟨p2, hp2, hl2⟩
      rcases DecisionTree.mem_leaves_bind hl2 with ⟨hbd, _, hl3⟩
      rcases DecisionTree.mem_leaves_bind hl3 with ⟨heu2, _, hl4⟩
      have h4 : [p1.1, p1.2, p2.1, p2.2] ~ [a, b, c, d] :=
        (sort2Tree_leaves_perm_aux a b hp1).append (sort2Tree_leaves_perm_aux c d hp2)
      have hq :
          let q := if hbd then (p1.1, p1.2, p2.1, p2.2) else (p2.1, p2.2, p1.1, p1.2)
          [q.1, q.2.1, q.2.2.1, q.2.2.2] ~ [a, b, c, d] := by
        cases hbd
        · exact ((show [p2.1, p2.2] ++ [p1.1, p1.2] ~ [p1.1, p1.2] ++ [p2.1, p2.2] from
            List.perm_append_comm)).trans h4
        · exact h4
      set q := if hbd then (p1.1, p1.2, p2.1, p2.2) else (p2.1, p2.2, p1.1, p1.2)
      have hperm_h : ∀ r : List (Fin n), r ~ [q.2.2.1, e, q.1, q.2.1] →
          r ++ [q.2.2.2] ~ [a, b, c, d, e] := by
        intro r hr
        have s1 : [q.2.2.1, e, q.1, q.2.1, q.2.2.2] ~ [q.1, q.2.1, q.2.2.1, e, q.2.2.2] :=
          (show [q.2.2.1, e] ++ [q.1, q.2.1] ~ [q.1, q.2.1] ++ [q.2.2.1, e] from
            List.perm_append_comm).append_right [q.2.2.2]
        have s2 : [q.1, q.2.1, q.2.2.1, e, q.2.2.2] ~ [q.1, q.2.1, q.2.2.1, q.2.2.2, e] :=
          List.Perm.cons q.1 (List.Perm.cons q.2.1 (List.Perm.cons q.2.2.1
            (List.Perm.swap q.2.2.2 e [])))
        exact (hr.append_right [q.2.2.2]).trans (s1.trans (s2.trans (hq.append_right [e])))
      cases heu2
      · rcases DecisionTree.mem_leaves_bind hl4 with ⟨hev2, _, hl5⟩
        cases hev2
        · rcases mem_leaves_map_aux _ _ hl5 with ⟨r, hr, rfl⟩
          have hrp := insert2Tree_leaves_perm_aux _ _ _ hr
          have p1 : r ++ [q.2.2.2, e] ~ [q.2.2.1, q.1, q.2.1, q.2.2.2, e] :=
            hrp.append_right [q.2.2.2, e]
          have p2 : [q.2.2.1, q.1, q.2.1, q.2.2.2, e] ~ [q.1, q.2.1, q.2.2.1, q.2.2.2, e] :=
            ((List.Perm.swap q.1 q.2.2.1 [q.2.1]).trans
              (List.Perm.cons q.1 (List.Perm.swap q.2.1 q.2.2.1 []))).append_right [q.2.2.2, e]
          exact p1.trans (p2.trans (hq.append_right [e]))
        · rcases mem_leaves_map_aux _ _ hl5 with ⟨r, hr, rfl⟩
          have hrp := insert3Tree_leaves_perm_aux _ _ _ _ hr
          exact hperm_h r (hrp.trans (List.Perm.cons q.2.2.1
            ((List.Perm.cons q.1 (List.Perm.swap e q.2.1 [])).trans (List.Perm.swap e q.1 [q.2.1]))))
      · rcases DecisionTree.mem_leaves_bind hl4 with ⟨heu1, _, hl5⟩
        cases heu1
        · rcases mem_leaves_map_aux _ _ hl5 with ⟨r, hr, rfl⟩
          have hrp := insert3Tree_leaves_perm_aux _ _ _ _ hr
          exact hperm_h r (hrp.trans (List.Perm.cons q.2.2.1 (List.Perm.swap e q.1 [q.2.1])))
        · rcases mem_leaves_map_aux _ _ hl5 with ⟨r, hr, rfl⟩
          exact hperm_h r (insert3Tree_leaves_perm_aux _ _ _ _ hr)
  | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      simp only [sort5Tree, DecisionTree.leaves, List.mem_singleton] at hl
      subst hl; exact List.Perm.refl _

/-- `sort5Tree` sorts any list of `≤ 5` indices in nondecreasing `lexKey v` order. -/
theorem sort5Tree_spec {n : ℕ} {α : Type*} [LinearOrder α] (v : Fin n → α)
    (xs : List (Fin n)) (hle : xs.length ≤ 5) :
    (sort5Tree xs).eval v ~ xs ∧
    ((sort5Tree xs).eval v).Pairwise (fun i j => lexKey v i ≤ lexKey v j) := by
  refine ⟨sort5Tree_leaves_perm xs _ (DecisionTree.eval_mem_leaves v _), ?_⟩
  match xs with
  | [] => simp [sort5Tree, DecisionTree.eval]
  | [a] => simp [sort5Tree, DecisionTree.eval]
  | [a, b] =>
      have h := sort2Tree_spec v a b
      simp [sort5Tree, DecisionTree.map_eval, h.1]
  | [a, b, c] =>
      unfold sort5Tree
      simp only [DecisionTree.bind_eval]
      exact (insert2Tree_spec v (sort2Tree_spec v a b).1).2
  | [a, b, c, d] =>
      unfold sort5Tree
      simp only [DecisionTree.bind_eval, DecisionTree.cmpLex_eval]
      have hab := sort2Tree_spec v a b
      have hcd := sort2Tree_spec v c d
      set p1 := (sort2Tree a b).eval v; set p2 := (sort2Tree c d).eval v
      rcases p1 with ⟨a₁, b₁⟩; rcases p2 with ⟨c₁, d₁⟩
      dsimp only at hab hcd ⊢
      have h2 :
          let q := if decide (lexKey v b₁ < lexKey v d₁) then (a₁, b₁, c₁, d₁) else (c₁, d₁, a₁, b₁)
          lexKey v q.1 ≤ lexKey v q.2.1 ∧ lexKey v q.2.1 ≤ lexKey v q.2.2.2 ∧
          lexKey v q.2.2.1 ≤ lexKey v q.2.2.2 := by
        by_cases h : lexKey v b₁ < lexKey v d₁
        · simp [h, hab.1, hcd.1, le_of_lt h]
        · simp [h, hab.1, hcd.1, not_lt.mp h]
      rcases h2 with ⟨hu_le, hu2v2, hv1v2⟩
      set q := if decide (lexKey v b₁ < lexKey v d₁) then (a₁, b₁, c₁, d₁) else (c₁, d₁, a₁, b₁)
      rcases insert2Tree_spec v (x := q.2.2.1) hu_le with ⟨hp, hpw⟩
      simp only [DecisionTree.map_eval]
      rw [List.pairwise_append]
      refine ⟨hpw, by simp, fun x hx y hy => ?_⟩
      simp only [List.mem_singleton] at hy; subst hy
      have hmem : x ∈ [q.2.2.1, q.1, q.2.1] := hp.subset hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact hv1v2
      · exact le_trans hu_le hu2v2
      · exact hu2v2
  | [a, b, c, d, e] =>
      unfold sort5Tree
      simp only [DecisionTree.bind_eval, DecisionTree.cmpLex_eval]
      have hab := sort2Tree_spec v a b
      have hcd := sort2Tree_spec v c d
      set p1 := (sort2Tree a b).eval v; set p2 := (sort2Tree c d).eval v
      rcases p1 with ⟨a₁, b₁⟩; rcases p2 with ⟨c₁, d₁⟩
      dsimp only at hab hcd ⊢
      have h2 :
          let q := if decide (lexKey v b₁ < lexKey v d₁) then (a₁, b₁, c₁, d₁) else (c₁, d₁, a₁, b₁)
          lexKey v q.1 ≤ lexKey v q.2.1 ∧ lexKey v q.2.1 ≤ lexKey v q.2.2.2 ∧
          lexKey v q.2.2.1 ≤ lexKey v q.2.2.2 := by
        by_cases h : lexKey v b₁ < lexKey v d₁
        · simp [h, hab.1, hcd.1, le_of_lt h]
        · simp [h, hab.1, hcd.1, not_lt.mp h]
      rcases h2 with ⟨hu_le, hu2v2, hv1v2⟩
      set q := if decide (lexKey v b₁ < lexKey v d₁) then (a₁, b₁, c₁, d₁) else (c₁, d₁, a₁, b₁)
      have hu1v2 : lexKey v q.1 ≤ lexKey v q.2.2.2 := le_trans hu_le hu2v2
      by_cases h_eu2 : lexKey v e < lexKey v q.2.1
      · simp only [h_eu2, decide_true, ↓reduceIte, DecisionTree.bind_eval, DecisionTree.cmpLex_eval]
        by_cases h_eu1 : lexKey v e < lexKey v q.1
        · simp only [h_eu1, decide_true, ↓reduceIte, DecisionTree.map_eval]
          rcases insert3Tree_spec v (x := q.2.2.1) (le_of_lt h_eu1) hu_le with ⟨hp, hpw⟩
          rw [List.pairwise_append]
          refine ⟨hpw, by simp, fun x hx y hy => ?_⟩
          simp only [List.mem_singleton] at hy; subst hy
          have hmem : x ∈ [q.2.2.1, e, q.1, q.2.1] := hp.subset hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl
          · exact hv1v2
          · exact le_trans (le_of_lt h_eu2) hu2v2
          · exact hu1v2
          · exact hu2v2
        · simp only [h_eu1, decide_false, Bool.false_eq_true, ↓reduceIte, DecisionTree.map_eval]
          rcases insert3Tree_spec v (x := q.2.2.1) (not_lt.mp h_eu1) (le_of_lt h_eu2) with ⟨hp, hpw⟩
          rw [List.pairwise_append]
          refine ⟨hpw, by simp, fun x hx y hy => ?_⟩
          simp only [List.mem_singleton] at hy; subst hy
          have hmem : x ∈ [q.2.2.1, q.1, e, q.2.1] := hp.subset hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl
          · exact hv1v2
          · exact hu1v2
          · exact le_trans (le_of_lt h_eu2) hu2v2
          · exact hu2v2
      · simp only [h_eu2, decide_false, Bool.false_eq_true, ↓reduceIte, DecisionTree.bind_eval,
          DecisionTree.cmpLex_eval]
        have hu2e : lexKey v q.2.1 ≤ lexKey v e := not_lt.mp h_eu2
        by_cases h_ev2 : lexKey v e < lexKey v q.2.2.2
        · simp only [h_ev2, decide_true, ↓reduceIte, DecisionTree.map_eval]
          rcases insert3Tree_spec v (x := q.2.2.1) hu_le hu2e with ⟨hp, hpw⟩
          rw [List.pairwise_append]
          refine ⟨hpw, by simp, fun x hx y hy => ?_⟩
          simp only [List.mem_singleton] at hy; subst hy
          have hmem : x ∈ [q.2.2.1, q.1, q.2.1, e] := hp.subset hx
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl | rfl
          · exact hv1v2
          · exact hu1v2
          · exact hu2v2
          · exact le_of_lt h_ev2
        · simp only [h_ev2, decide_false, Bool.false_eq_true, ↓reduceIte, DecisionTree.map_eval]
          have hv2e : lexKey v q.2.2.2 ≤ lexKey v e := not_lt.mp h_ev2
          rcases insert2Tree_spec v (x := q.2.2.1) hu_le with ⟨hp, hpw⟩
          rw [List.pairwise_append]
          refine ⟨hpw, by simp [hv2e], fun x hx y hy => ?_⟩
          have hmem : x ∈ [q.2.2.1, q.1, q.2.1] := hp.subset hx
          have hxv2 : lexKey v x ≤ lexKey v q.2.2.2 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
            rcases hmem with rfl | rfl | rfl
            · exact hv1v2
            · exact hu1v2
            · exact hu2v2
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
          rcases hy with rfl | rfl
          · exact hxv2
          · exact le_trans hxv2 hv2e
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp at hle

end PNP.BFPRT73ComparisonModelCore
