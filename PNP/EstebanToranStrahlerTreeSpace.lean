/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BlackboardFregeSpaceCore

/-!
# Esteban–Torán (2001) Strahler Number & Tree-Like Proof Space Equivalence

This module formalizes the exact combinatorial characterization of **tree-like blackboard proof
space** via the **Strahler number** (Horton–Strahler / register allocation rank) following
Esteban and Torán (2001):

1. **Binary Derivation Trees & Strahler Rank (`Section 1`):**
   - `BinDerivTree α`, `strahlerRank`, `two_pow_strahlerRank_sub_one_le_leaves`,
     `strahlerRank_le_log2_leaves`, and the complete binary tree family `completeBinTree`
     attaining `strahlerRank (completeBinTree k) = k + 1` on `2 ^ k` leaves.
2. **Operational Tree-Blackboard Proofs & Strahler Scheduling (`Section 2`):**
   - `TreeBBStep α` (`download`, consumptive `infer`, `drop`), `TreeBBDeriv`, and
     `treeProof_scheduled_in_strahler_space`, scheduling any valid derivation tree `T` in
     exact blackboard formula space `≤ strahlerRank T ≤ Nat.log2 T.leaves + 1` (`100%`
     choice-free).
3. **Esteban–Torán Strahler Lower Bound & Exact Equivalence (`Section 3`):**
   - Choice-free creation-history conservation invariant proving
     `strahler_lower_bound_treeBlackboard` (`strahlerRank T ≤ π.formulaSpace` for every
     extracted derivation tree `T`) and exact equivalence `treeLike_formula_space_eq_strahler`.
4. **Logarithmic Tree-Space Simulation for `TreeFregeProof` & `TreeResProof` (`Section 4`):**
   - `treeFrege_space_le_log_size` compiling any `TreeFregeProof φ` to `FregeBlackboardDeriv [] φ`
     with `formulaSpace ≤ slotFormulaSpace ≤ strahlerRank + 1 ≤ Nat.log2 treeSize + 2`, plus
     `treeRes_space_le_log_size` compiling `TreeResProof cnf` to `ResSpaceProof cnf` with
     `resClauseSpace ≤ strahlerRank + 1 ≤ Nat.log2 leaves + 2`.
5. **Tight Logarithmic Lower Bound on Complete Binary Trees (`Section 5`):**
   - `completeFregeTree` (`2 ^ k` leaves, `strahlerRank = k + 1`) and
     `completeBinaryTree_requires_log_treeSpace` matching upper and lower bounds at
     `Nat.log2 (2 ^ k) + 1 = k + 1`.

## Prior-Art Attribution

Propositional Resolution clause space and tree-like Resolution space bounds were formalized
independently in `cslib-community/cslib-frontier` (`TreeLikeSpace.lean`). Our development
provides a unified choice-free Strahler rank equivalence across generic binary derivation
trees, consumptive blackboard machines, Hilbert `TreeFregeProof`, and `TreeResProof`.

## References

- Juan Luis Esteban and Jacobo Torán (2001), *Space bounds for resolution*,
  Inform. and Comput. 171(1), 84–97.
- Yuval Filmus, Massimo Lauria, Jakob Nordström, Alexander Razborov, and Neil Thapen (2015),
  *Space complexity in polynomial calculus*, SIAM J. Comput. 44(4), 1119–1153.
-/

namespace PNP.EstebanToranStrahlerTreeSpace

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.FregeTreeAndDepth
open PNP.FregeTreeAndLogDepth
open PNP.BlackboardProofSpaceCore
open PNP.BlackboardFregeSpaceCore

/-! ## Section 1: Binary Derivation Trees, Strahler Number & Leaf Bounds -/

/-- Polymorphic binary derivation tree with leaf axioms and binary inference nodes. -/
inductive BinDerivTree (α : Type) where
  | leaf (val : α)
  | node (val : α) (left right : BinDerivTree α)
  deriving DecidableEq, Repr

/-- Formula/clause label stored at the root of a `BinDerivTree`. -/
def BinDerivTree.root {α : Type} : BinDerivTree α → α
  | .leaf v => v
  | .node v _ _ => v

/-- Apply `f` uniformly to every node label of a `BinDerivTree`. -/
def BinDerivTree.map {α β : Type} (f : α → β) : BinDerivTree α → BinDerivTree β
  | .leaf v => .leaf (f v)
  | .node v l r => .node (f v) (l.map f) (r.map f)

/-- Mapping commutes with extracting the root label. -/
theorem BinDerivTree.map_root {α β : Type} (f : α → β) (t : BinDerivTree α) :
    (t.map f).root = f t.root := by
  cases t <;> rfl

/-- Number of leaves in a `BinDerivTree`. -/
def BinDerivTree.leaves {α : Type} : BinDerivTree α → Nat
  | .leaf _ => 1
  | .node _ l r => l.leaves + r.leaves

/-- Total node count (leaves plus internal nodes) of a `BinDerivTree`. -/
def BinDerivTree.nodeCount {α : Type} : BinDerivTree α → Nat
  | .leaf _ => 1
  | .node _ l r => 1 + l.nodeCount + r.nodeCount

/-- Every `BinDerivTree` has at least one leaf. -/
theorem BinDerivTree.leaves_pos {α : Type} : ∀ t : BinDerivTree α, 1 ≤ t.leaves
  | .leaf _ => le_refl 1
  | .node _ l _ => Nat.le_trans (leaves_pos l) (Nat.le_add_right _ _)

/-- Leaf count never exceeds total node count. -/
theorem BinDerivTree.leaves_le_nodeCount {α : Type} : ∀ t : BinDerivTree α, t.leaves ≤ t.nodeCount
  | .leaf _ => le_refl 1
  | .node _ l r => by
      have h1 := leaves_le_nodeCount l
      have h2 := leaves_le_nodeCount r
      dsimp only [BinDerivTree.leaves, BinDerivTree.nodeCount]
      omega

/-- Local validity of a `BinDerivTree` under axiom predicate `isLeaf` and binary inference
predicate `isNode left right concl`. -/
def BinDerivTree.isValid {α : Type} (isLeaf : α → Bool) (isNode : α → α → α → Bool) :
    BinDerivTree α → Bool
  | .leaf v => isLeaf v
  | .node v l r =>
      l.isValid isLeaf isNode && r.isValid isLeaf isNode && isNode l.root r.root v

/-- Strahler (Horton–Strahler / register) rank of a binary derivation tree. -/
def strahlerRank {α : Type} : BinDerivTree α → Nat
  | .leaf _ => 1
  | .node _ l r =>
      if strahlerRank l = strahlerRank r then strahlerRank l + 1
      else max (strahlerRank l) (strahlerRank r)

/-- Strahler rank is invariant under relabeling nodes via `BinDerivTree.map`. -/
theorem strahlerRank_map {α β : Type} (f : α → β) :
    ∀ t : BinDerivTree α, strahlerRank (t.map f) = strahlerRank t
  | .leaf _ => rfl
  | .node _ l r => by
      simp only [BinDerivTree.map, strahlerRank, strahlerRank_map f l, strahlerRank_map f r]

/-- Every `BinDerivTree` has Strahler rank at least `1`. -/
theorem strahlerRank_pos {α : Type} : ∀ t : BinDerivTree α, 1 ≤ strahlerRank t
  | .leaf _ => le_refl 1
  | .node _ l r => by
      have hl := strahlerRank_pos l
      dsimp only [strahlerRank]
      split
      · omega
      · exact Nat.le_trans hl (Nat.le_max_left _ _)

/-- Strahler rank satisfies `2 ^ (strahlerRank t - 1) ≤ t.leaves`. -/
theorem two_pow_strahlerRank_sub_one_le_leaves {α : Type} :
    ∀ t : BinDerivTree α, 2 ^ (strahlerRank t - 1) ≤ t.leaves
  | .leaf _ => by simp [strahlerRank, BinDerivTree.leaves]
  | .node _ l r => by
      have ihl := two_pow_strahlerRank_sub_one_le_leaves l
      have ihr := two_pow_strahlerRank_sub_one_le_leaves r
      have hl := strahlerRank_pos l
      have hr := strahlerRank_pos r
      dsimp only [strahlerRank, BinDerivTree.leaves]
      split
      case isTrue heq =>
        have hsub : strahlerRank l + 1 - 1 = (strahlerRank l - 1) + 1 := by omega
        rw [hsub, Nat.pow_succ, Nat.mul_two]
        have heq1 : strahlerRank l - 1 = strahlerRank r - 1 := by omega
        rw [← heq1] at ihr
        exact Nat.add_le_add ihl ihr
      case isFalse hne =>
        by_cases hle : strahlerRank l ≤ strahlerRank r
        · have hm : max (strahlerRank l) (strahlerRank r) = strahlerRank r := Nat.max_eq_right hle
          rw [hm]
          exact Nat.le_trans ihr (Nat.le_add_left _ _)
        · have hm : max (strahlerRank l) (strahlerRank r) = strahlerRank l :=
            Nat.max_eq_left (Nat.le_of_not_ge hle)
          rw [hm]
          exact Nat.le_trans ihl (Nat.le_add_right _ _)

private theorem pow_two_le_imp_le_log2 : ∀ (k n : Nat), 1 ≤ n → 2 ^ k ≤ n → k ≤ Nat.log2 n
  | 0, _, _, _ => Nat.zero_le _
  | k + 1, n, _, hpow => by
      have hk : 2 ^ 1 ≤ 2 ^ (k + 1) :=
        Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (Nat.zero_le k))
      have hn2 : 2 ≤ n := Nat.le_trans hk hpow
      have hdivPos : 1 ≤ n / 2 := Nat.div_pos hn2 (by decide)
      have hpowDiv : 2 ^ k ≤ n / 2 := by
        rw [Nat.pow_succ] at hpow
        exact (Nat.le_div_iff_mul_le (by decide)).mpr hpow
      have ih := pow_two_le_imp_le_log2 k (n / 2) hdivPos hpowDiv
      rw [Nat.log2_def]
      split
      · exact Nat.succ_le_succ ih
      · omega

private theorem log2_lt_of_lt_pow_two : ∀ (k n : Nat), 1 ≤ n → n < 2 ^ k → Nat.log2 n < k
  | 0, n, hn, hlt => by simp at hlt; omega
  | k + 1, n, hn, hlt => by
      by_cases h2 : 2 ≤ n
      · have hdivPos : 1 ≤ n / 2 := Nat.div_pos h2 (by decide)
        have hltDiv : n / 2 < 2 ^ k := by
          rw [Nat.pow_succ] at hlt
          exact Nat.div_lt_of_lt_mul (by omega)
        have ih := log2_lt_of_lt_pow_two k (n / 2) hdivPos hltDiv
        rw [Nat.log2_def]
        split
        · exact Nat.succ_lt_succ ih
        · omega
      · rw [Nat.log2_def]
        split
        · omega
        · exact Nat.succ_pos k

/-- Fundamental Esteban–Torán bound: `strahlerRank t ≤ Nat.log2 t.leaves + 1`. -/
theorem strahlerRank_le_log2_leaves {α : Type} (t : BinDerivTree α) :
    strahlerRank t ≤ Nat.log2 t.leaves + 1 := by
  have h1 := pow_two_le_imp_le_log2 (strahlerRank t - 1) t.leaves t.leaves_pos
    (two_pow_strahlerRank_sub_one_le_leaves t)
  have hpos := strahlerRank_pos t
  omega

/-- Consequence in terms of total tree size: `strahlerRank t ≤ Nat.log2 t.nodeCount + 1`. -/
theorem strahlerRank_le_log2_nodeCount {α : Type} (t : BinDerivTree α) :
    strahlerRank t ≤ Nat.log2 t.nodeCount + 1 := by
  have hle : t.leaves ≤ t.nodeCount := t.leaves_le_nodeCount
  have h1 := pow_two_le_imp_le_log2 (strahlerRank t - 1) t.nodeCount
    (Nat.le_trans t.leaves_pos hle) (Nat.le_trans (two_pow_strahlerRank_sub_one_le_leaves t) hle)
  have hpos := strahlerRank_pos t
  omega

/-- Complete binary tree of height `k` with `2 ^ k` leaves and Strahler rank `k + 1`. -/
def completeBinTree : Nat → BinDerivTree Nat
  | 0 => .leaf 0
  | k + 1 => .node (k + 1) (completeBinTree k) (completeBinTree k)

/-- Leaf count of `completeBinTree k` equals `2 ^ k`. -/
theorem completeBinTree_leaves : ∀ k : Nat, (completeBinTree k).leaves = 2 ^ k
  | 0 => rfl
  | k + 1 => by
      simp only [completeBinTree, BinDerivTree.leaves, completeBinTree_leaves k,
        Nat.pow_succ, Nat.mul_two]

/-- Strahler rank of `completeBinTree k` equals `k + 1`. -/
theorem completeBinTree_strahlerRank : ∀ k : Nat, strahlerRank (completeBinTree k) = k + 1
  | 0 => rfl
  | k + 1 => by
      simp only [completeBinTree, strahlerRank, completeBinTree_strahlerRank k, ↓reduceIte]

/-! ## Section 2: Operational Tree-Blackboard Derivations & Strahler Scheduling -/

/-- Remove element at index `i` from a list (`xs` unchanged when `xs` is too short). -/
def listRemoveIdx {α : Type} : Nat → List α → List α
  | 0, [] => []
  | 0, _ :: xs => xs
  | _ + 1, [] => []
  | i' + 1, x :: xs => x :: listRemoveIdx i' xs

/-- Length of `listRemoveIdx i xs` drops by `1` whenever `i < xs.length`. -/
theorem listRemoveIdx_length {α : Type} :
    ∀ (i : Nat) (xs : List α), i < xs.length → (listRemoveIdx i xs).length = xs.length - 1
  | 0, [], hi => nomatch hi
  | _ + 1, [], hi => nomatch hi
  | 0, _ :: _, _ => rfl
  | i' + 1, x :: xs, hi => by
      have ih := listRemoveIdx_length i' xs (Nat.lt_of_succ_lt_succ hi)
      change (x :: listRemoveIdx i' xs).length = (x :: xs).length - 1
      simp only [List.length_cons] at hi ⊢
      omega

/-- `listRemoveIdx` at `p.length` removes the element immediately after `p`. -/
theorem listRemoveIdx_append_cons {α : Type} :
    ∀ (p : List α) (x : α) (s : List α), listRemoveIdx p.length (p ++ x :: s) = p ++ s
  | [], _, _ => rfl
  | _ :: _, _, _ => by
      simp only [List.length_cons, List.cons_append, listRemoveIdx, listRemoveIdx_append_cons]

/-- Membership in `listRemoveIdx idx xs` implies membership in `xs`. -/
theorem mem_of_mem_listRemoveIdx {α : Type} :
    ∀ (idx : Nat) (xs : List α) {t : α}, t ∈ listRemoveIdx idx xs → t ∈ xs
  | 0, [], _, h => nomatch h
  | _ + 1, [], _, h => nomatch h
  | 0, _ :: _, _, h => List.mem_cons_of_mem _ h
  | idx' + 1, x :: xs, t, h => by
      rcases List.mem_cons.mp h with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (mem_of_mem_listRemoveIdx idx' xs hr)

private theorem listRemoveIdx_map {α β : Type} (f : α → β) :
    ∀ (i : Nat) (xs : List α), listRemoveIdx i (xs.map f) = (listRemoveIdx i xs).map f
  | 0, [] => rfl
  | _ + 1, [] => rfl
  | 0, _ :: _ => rfl
  | i' + 1, x :: xs => by simp [listRemoveIdx, listRemoveIdx_map f i' xs]

/-- Consume both indices `i ≠ j` from a blackboard list cleanly. -/
def listDropTwo {α : Type} (i j : Nat) (xs : List α) : List α :=
  if i < j then listRemoveIdx i (listRemoveIdx j xs)
  else listRemoveIdx j (listRemoveIdx i xs)

private theorem listDropTwo_map {α β : Type} (f : α → β) (i j : Nat) (xs : List α) :
    listDropTwo i j (xs.map f) = (listDropTwo i j xs).map f := by
  dsimp only [listDropTwo]
  split <;> simp only [listRemoveIdx_map]

/-- Membership in `listDropTwo i j xs` implies membership in `xs`. -/
theorem mem_of_mem_listDropTwo {α : Type} (i j : Nat) (xs : List α) {t : α}
    (ht : t ∈ listDropTwo i j xs) : t ∈ xs := by
  dsimp only [listDropTwo] at ht
  split at ht <;> exact mem_of_mem_listRemoveIdx _ _ (mem_of_mem_listRemoveIdx _ _ ht)

/-- Dropping the two newly appended conclusions `(p.length, p.length + 1)` leaves `p`. -/
theorem listDropTwo_prefix_two {α : Type} (p : List α) (a b : α) :
    listDropTwo p.length (p.length + 1) (p ++ [a, b]) = p := by
  simp only [listDropTwo, Nat.lt_succ_self, ↓reduceIte]
  have h1 : p ++ [a, b] = (p ++ [a]) ++ [b] := by simp
  have hlen : p.length + 1 = (p ++ [a]).length := by simp
  rw [h1, hlen, listRemoveIdx_append_cons (p ++ [a]) b []]
  simpa using listRemoveIdx_append_cons p a []

/-- Swapped operand order `(p.length + 1, p.length)` also leaves `p`. -/
theorem listDropTwo_prefix_two_swap {α : Type} (p : List α) (a b : α) :
    listDropTwo (p.length + 1) p.length (p ++ [a, b]) = p := by
  simp only [listDropTwo, Nat.not_lt_of_gt (Nat.lt_succ_self _), ↓reduceIte]
  have h1 : p ++ [a, b] = (p ++ [a]) ++ [b] := by simp
  have hlen : p.length + 1 = (p ++ [a]).length := by simp
  rw [h1, hlen, listRemoveIdx_append_cons (p ++ [a]) b []]
  simpa using listRemoveIdx_append_cons p a []

/-- Single step in a tree-like consumptive blackboard proof machine: axiom download
(`download`), binary consumptive inference (`infer` consuming `i ≠ j`), or explicit discard
(`drop`). -/
inductive TreeBBStep (α : Type) where
  | download (val : α)
  | infer (i j : Nat) (concl : α)
  | drop (i : Nat)
  deriving DecidableEq, Repr

/-- Apply a `TreeBBStep` to active tree-blackboard configuration `cfg`. -/
def TreeBBStep.next {α : Type} (cfg : List α) : TreeBBStep α → List α
  | .download val => cfg ++ [val]
  | .infer i j concl => listDropTwo i j cfg ++ [concl]
  | .drop i => listRemoveIdx i cfg

/-- Decidable local validity of a `TreeBBStep` under `(isLeaf, isNode)`. -/
def TreeBBStep.isValid {α : Type} (isLeaf : α → Bool) (isNode : α → α → α → Bool)
    (cfg : List α) : TreeBBStep α → Bool
  | .download val => isLeaf val
  | .infer i j concl =>
      if h : i < cfg.length ∧ j < cfg.length ∧ i ≠ j then
        isNode (cfg[i]'h.1) (cfg[j]'h.2.1) concl
      else false
  | .drop i => decide (i < cfg.length)

/-- Execute a `TreeBBStep` sequence starting from `cfg`. -/
def treeBBRun {α : Type} (cfg : List α) : List (TreeBBStep α) → List α
  | [] => cfg
  | s :: ss => treeBBRun (s.next cfg) ss

/-- Configuration trace `[M₀, M₁, ..., M_T]` of `ss` starting from `cfg`. -/
def treeBBTrace {α : Type} (cfg : List α) : List (TreeBBStep α) → List (List α)
  | [] => [cfg]
  | s :: ss => cfg :: treeBBTrace (s.next cfg) ss

/-- Sequential validity checker for `TreeBBStep` sequences starting from `cfg`. -/
def treeBBValid {α : Type} (isLeaf : α → Bool) (isNode : α → α → α → Bool)
    (cfg : List α) : List (TreeBBStep α) → Bool
  | [] => true
  | s :: ss => s.isValid isLeaf isNode cfg && treeBBValid isLeaf isNode (s.next cfg) ss

/-- `treeBBRun` distributes over step-list concatenation. -/
theorem treeBBRun_append {α : Type} (cfg : List α) (s₁ s₂ : List (TreeBBStep α)) :
    treeBBRun cfg (s₁ ++ s₂) = treeBBRun (treeBBRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append, treeBBRun, ih]

/-- `treeBBValid` splits across step-list concatenation. -/
theorem treeBBValid_append {α : Type} (isLeaf : α → Bool) (isNode : α → α → α → Bool)
    (cfg : List α) (s₁ s₂ : List (TreeBBStep α)) :
    treeBBValid isLeaf isNode cfg (s₁ ++ s₂) =
      (treeBBValid isLeaf isNode cfg s₁ && treeBBValid isLeaf isNode (treeBBRun cfg s₁) s₂) := by
  induction s₁ generalizing cfg with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append, treeBBValid, treeBBRun, ih, Bool.and_assoc]

/-- Splitting `treeBBTrace` along `s₁ ++ s₂`. -/
theorem mem_treeBBTrace_append {α : Type} (cfg : List α) (s₁ s₂ : List (TreeBBStep α))
    {m : List α} (hm : m ∈ treeBBTrace cfg (s₁ ++ s₂)) :
    m ∈ treeBBTrace cfg s₁ ∨ m ∈ treeBBTrace (treeBBRun cfg s₁) s₂ := by
  induction s₁ generalizing cfg with
  | nil => exact Or.inr hm
  | cons _ _ ih =>
      simp only [List.cons_append, treeBBTrace] at hm
      rcases List.mem_cons.mp hm with rfl | hrest
      · exact Or.inl List.mem_cons_self
      · rcases ih _ hrest with h1 | h2
        · exact Or.inl (List.mem_cons_of_mem _ h1)
        · exact Or.inr h2

/-- Left inclusion into `treeBBTrace cfg (s₁ ++ s₂)`. -/
theorem mem_treeBBTrace_append_left {α : Type} :
    ∀ (cfg : List α) (s₁ s₂ : List (TreeBBStep α)) {m : List α},
      m ∈ treeBBTrace cfg s₁ → m ∈ treeBBTrace cfg (s₁ ++ s₂)
  | cfg, [], s₂, m, hm => by
      simp only [treeBBTrace, List.mem_singleton] at hm; subst hm
      cases s₂ <;> exact List.mem_cons_self
  | cfg, s :: ss, s₂, m, hm => by
      simp only [List.cons_append, treeBBTrace, List.mem_cons] at hm ⊢
      rcases hm with rfl | hr
      · exact Or.inl rfl
      · exact Or.inr (mem_treeBBTrace_append_left (s.next cfg) ss s₂ hr)

/-- Right inclusion into `treeBBTrace cfg (s₁ ++ s₂)`. -/
theorem mem_treeBBTrace_append_right {α : Type} :
    ∀ (cfg : List α) (s₁ s₂ : List (TreeBBStep α)) {m : List α},
      m ∈ treeBBTrace (treeBBRun cfg s₁) s₂ → m ∈ treeBBTrace cfg (s₁ ++ s₂)
  | _, [], _, _, hm => hm
  | cfg, s :: ss, s₂, _, hm => by
      simp only [List.cons_append, treeBBTrace, List.mem_cons]
      exact Or.inr (mem_treeBBTrace_append_right (s.next cfg) ss s₂ hm)

/-- Operational tree-like blackboard proof deriving `goal` under `(isLeaf, isNode)`. -/
structure TreeBBDeriv {α : Type} (isLeaf : α → Bool) (isNode : α → α → α → Bool) (goal : α) where
  steps : List (TreeBBStep α)
  valid : treeBBValid isLeaf isNode [] steps = true
  derives_goal : goal ∈ treeBBRun [] steps

/-- Formula space (peak active slot count `max_t |M_t|`) of a `TreeBBDeriv`. -/
def TreeBBDeriv.formulaSpace {α : Type} {isLeaf : α → Bool} {isNode : α → α → α → Bool}
    {goal : α} (π : TreeBBDeriv isLeaf isNode goal) : Nat :=
  bbTraceMax List.length (treeBBTrace [] π.steps)

/-- Distinct formula space (`max_t |distinct M_t|`) of a `TreeBBDeriv`. -/
def TreeBBDeriv.distinctFormulaSpace {α : Type} [DecidableEq α] {isLeaf : α → Bool}
    {isNode : α → α → α → Bool} {goal : α} (π : TreeBBDeriv isLeaf isNode goal) : Nat :=
  bbTraceMax bbDistinctSpace (treeBBTrace [] π.steps)

/-- Step count (`T`) of a `TreeBBDeriv`. -/
def TreeBBDeriv.stepTime {α : Type} {isLeaf : α → Bool} {isNode : α → α → α → Bool}
    {goal : α} (π : TreeBBDeriv isLeaf isNode goal) : Nat :=
  π.steps.length

/-- Distinct formula space never exceeds `TreeBBDeriv.formulaSpace`. -/
theorem TreeBBDeriv.distinct_le_formulaSpace {α : Type} [DecidableEq α]
    {isLeaf : α → Bool} {isNode : α → α → α → Bool} {goal : α}
    (π : TreeBBDeriv isLeaf isNode goal) :
    π.distinctFormulaSpace ≤ π.formulaSpace :=
  bbTraceMax_mono bbDistinctSpace List.length bbDistinctSpace_le_length _

/-- Optimal Esteban–Torán bottom-up post-order schedule of `t : BinDerivTree α`, always
evaluating the child of strictly larger Strahler rank first. -/
def scheduleBinTree {α : Type} (off : Nat) : BinDerivTree α → List (TreeBBStep α)
  | .leaf v => [.download v]
  | .node v l r =>
      if strahlerRank l < strahlerRank r then
        scheduleBinTree off r ++ scheduleBinTree (off + 1) l ++ [.infer (off + 1) off v]
      else
        scheduleBinTree off l ++ scheduleBinTree (off + 1) r ++ [.infer off (off + 1) v]

/-- Step count of `scheduleBinTree off t` equals `t.nodeCount`. -/
theorem scheduleBinTree_length {α : Type} :
    ∀ (off : Nat) (t : BinDerivTree α), (scheduleBinTree off t).length = t.nodeCount
  | _, .leaf _ => rfl
  | off, .node _ l r => by
      dsimp only [scheduleBinTree, BinDerivTree.nodeCount]
      split
      · simp only [List.length_append, List.length_singleton,
          scheduleBinTree_length off r, scheduleBinTree_length (off + 1) l]; omega
      · simp only [List.length_append, List.length_singleton,
          scheduleBinTree_length off l, scheduleBinTree_length (off + 1) r]; omega

private theorem scheduleBinTree_spec {α : Type} (isLeaf : α → Bool) (isNode : α → α → α → Bool) :
    ∀ (t : BinDerivTree α) (p : List α), t.isValid isLeaf isNode = true →
      treeBBValid isLeaf isNode p (scheduleBinTree p.length t) = true ∧
      treeBBRun p (scheduleBinTree p.length t) = p ++ [t.root] ∧
      ∀ m ∈ treeBBTrace p (scheduleBinTree p.length t), m.length ≤ p.length + strahlerRank t
  | .leaf v, p, ht => by
      dsimp only [BinDerivTree.isValid] at ht
      refine ⟨by simp [scheduleBinTree, treeBBValid, TreeBBStep.isValid, ht],
        by simp [scheduleBinTree, treeBBRun, TreeBBStep.next, BinDerivTree.root], fun m hm => ?_⟩
      simp only [scheduleBinTree, treeBBTrace, TreeBBStep.next, List.mem_cons,
        List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · exact Nat.le_succ _
      · simp [strahlerRank]
  | .node v l r, p, ht => by
      simp only [BinDerivTree.isValid, Bool.and_eq_true] at ht
      rcases ht with ⟨⟨hlv, hrv⟩, hnd⟩
      dsimp only [scheduleBinTree]
      split
      case isTrue hlt =>
        have ihr := scheduleBinTree_spec isLeaf isNode r p hrv
        have hlen1 : (p ++ [r.root]).length = p.length + 1 := by simp
        have ihl := scheduleBinTree_spec isLeaf isNode l (p ++ [r.root]) hlv
        rw [hlen1] at ihl
        let sR := scheduleBinTree p.length r
        let sL := scheduleBinTree (p.length + 1) l
        let step := TreeBBStep.infer (p.length + 1) p.length v
        let xs := p ++ [r.root, l.root]
        have hrun12 : treeBBRun p (sR ++ sL) = xs := by
          rw [treeBBRun_append, ihr.2.1, ihl.2.1, List.append_assoc]; rfl
        have hstepVal : step.isValid isLeaf isNode xs = true := by
          have h1 : p.length + 1 < xs.length := by simp [xs]
          have h2 : p.length < xs.length := by simp [xs]
          have hne : p.length + 1 ≠ p.length := by omega
          have hstepEq : step.isValid isLeaf isNode xs =
              isNode (xs[p.length + 1]'h1) (xs[p.length]'h2) v := by
            dsimp only [step, TreeBBStep.isValid]
            split
            · rfl
            · next hbad => exact absurd ⟨h1, h2, hne⟩ hbad
          rw [hstepEq]
          have hgL : xs[p.length + 1]'h1 = l.root := by
            have h' : xs = (p ++ [r.root]) ++ [l.root] := by simp [xs]
            simp [h', List.getElem_append_right]
          have hgR : xs[p.length]'h2 = r.root := by
            simp [xs, List.getElem_append_right]
          rw [hgL, hgR]; exact hnd
        have hvalAll : treeBBValid isLeaf isNode p (sR ++ sL ++ [step]) = true := by
          have heq12 : treeBBRun (p ++ [r.root]) sL = xs := by rw [ihl.2.1]; simp [xs]
          rw [treeBBValid_append, treeBBValid_append, treeBBRun_append, ihr.1, ihr.2.1, ihl.1, heq12]
          simp only [Bool.true_and, treeBBValid, Bool.and_true]
          exact hstepVal
        have hrunAll : treeBBRun p (sR ++ sL ++ [step]) = p ++ [v] := by
          rw [treeBBRun_append, hrun12]
          simp only [treeBBRun, TreeBBStep.next, step, xs, listDropTwo_prefix_two_swap]
        refine ⟨hvalAll, hrunAll, fun m hm => ?_⟩
        have hne_sr : strahlerRank l ≠ strahlerRank r := Nat.ne_of_lt hlt
        have hstr : strahlerRank (.node v l r) = strahlerRank r := by
          simp only [strahlerRank, hne_sr, ↓reduceIte, Nat.max_eq_right (Nat.le_of_lt hlt)]
        rw [hstr]
        have hrPos := strahlerRank_pos r
        have hlPos := strahlerRank_pos l
        rcases mem_treeBBTrace_append p (sR ++ sL) [step] hm with h12 | h3
        · rcases mem_treeBBTrace_append p sR sL h12 with h1 | h2
          · exact ihr.2.2 m h1
          · rw [ihr.2.1] at h2; have hm2 := ihl.2.2 m h2; omega
        · rw [hrun12] at h3
          simp only [treeBBTrace, TreeBBStep.next, step, xs, listDropTwo_prefix_two_swap,
            List.mem_cons, List.not_mem_nil, or_false] at h3
          rcases h3 with rfl | rfl
          · simp only [List.length_append, List.length_cons, List.length_nil]; omega
          · simp only [List.length_append, List.length_cons, List.length_nil]; omega
      case isFalse hlt =>
        have ihl := scheduleBinTree_spec isLeaf isNode l p hlv
        have hlen1 : (p ++ [l.root]).length = p.length + 1 := by simp
        have ihr := scheduleBinTree_spec isLeaf isNode r (p ++ [l.root]) hrv
        rw [hlen1] at ihr
        let sL := scheduleBinTree p.length l
        let sR := scheduleBinTree (p.length + 1) r
        let step := TreeBBStep.infer p.length (p.length + 1) v
        let xs := p ++ [l.root, r.root]
        have hrun12 : treeBBRun p (sL ++ sR) = xs := by
          rw [treeBBRun_append, ihl.2.1, ihr.2.1, List.append_assoc]; rfl
        have hstepVal : step.isValid isLeaf isNode xs = true := by
          have h1 : p.length < xs.length := by simp [xs]
          have h2 : p.length + 1 < xs.length := by simp [xs]
          have hne : p.length ≠ p.length + 1 := by omega
          have hstepEq : step.isValid isLeaf isNode xs =
              isNode (xs[p.length]'h1) (xs[p.length + 1]'h2) v := by
            dsimp only [step, TreeBBStep.isValid]
            split
            · rfl
            · next hbad => exact absurd ⟨h1, h2, hne⟩ hbad
          rw [hstepEq]
          have hgL : xs[p.length]'h1 = l.root := by
            simp [xs, List.getElem_append_right]
          have hgR : xs[p.length + 1]'h2 = r.root := by
            have h' : xs = (p ++ [l.root]) ++ [r.root] := by simp [xs]
            simp [h', List.getElem_append_right]
          rw [hgL, hgR]; exact hnd
        have hvalAll : treeBBValid isLeaf isNode p (sL ++ sR ++ [step]) = true := by
          have heq12 : treeBBRun (p ++ [l.root]) sR = xs := by rw [ihr.2.1]; simp [xs]
          rw [treeBBValid_append, treeBBValid_append, treeBBRun_append, ihl.1, ihl.2.1, ihr.1, heq12]
          simp only [Bool.true_and, treeBBValid, Bool.and_true]
          exact hstepVal
        have hrunAll : treeBBRun p (sL ++ sR ++ [step]) = p ++ [v] := by
          rw [treeBBRun_append, hrun12]
          simp only [treeBBRun, TreeBBStep.next, step, xs, listDropTwo_prefix_two]
        refine ⟨hvalAll, hrunAll, fun m hm => ?_⟩
        have hlPos := strahlerRank_pos l; have hrPos := strahlerRank_pos r
        have hge : strahlerRank r ≤ strahlerRank l := Nat.le_of_not_lt hlt
        have hstrL : strahlerRank l ≤ strahlerRank (.node v l r) := by
          dsimp only [strahlerRank]; split <;> omega
        have hstrR : 1 + strahlerRank r ≤ strahlerRank (.node v l r) := by
          dsimp only [strahlerRank]; split <;> omega
        have hstr2 : 2 ≤ strahlerRank (.node v l r) := by omega
        rcases mem_treeBBTrace_append p (sL ++ sR) [step] hm with h12 | h3
        · rcases mem_treeBBTrace_append p sL sR h12 with h1 | h2
          · exact Nat.le_trans (ihl.2.2 m h1) (by omega)
          · rw [ihl.2.1] at h2; exact Nat.le_trans (ihr.2.2 m h2) (by omega)
        · rw [hrun12] at h3
          simp only [treeBBTrace, TreeBBStep.next, step, xs, listDropTwo_prefix_two,
            List.mem_cons, List.not_mem_nil, or_false] at h3
          rcases h3 with rfl | rfl
          · simp only [List.length_append, List.length_cons, List.length_nil]; omega
          · simp only [List.length_append, List.length_cons, List.length_nil]; omega

/-- **Strahler Scheduling Theorem (`treeProof_scheduled_in_strahler_space`, `[propext, Quot.sound]`):**
every valid `BinDerivTree` `t` compiles to a valid `TreeBBDeriv` deriving `t.root` in exact
time `t.nodeCount` and formula space `≤ strahlerRank t ≤ Nat.log2 t.leaves + 1`. -/
def treeProof_scheduled_in_strahler_space {α : Type} (isLeaf : α → Bool)
    (isNode : α → α → α → Bool) (t : BinDerivTree α) (ht : t.isValid isLeaf isNode = true) :
    { π : TreeBBDeriv isLeaf isNode t.root //
      π.stepTime = t.nodeCount ∧
      π.formulaSpace ≤ strahlerRank t ∧
      π.formulaSpace ≤ Nat.log2 t.leaves + 1 } := by
  have hspec := scheduleBinTree_spec isLeaf isNode t [] ht
  simp only [List.length_nil, List.nil_append, Nat.zero_add] at hspec
  let π : TreeBBDeriv isLeaf isNode t.root :=
    { steps := scheduleBinTree 0 t
      valid := hspec.1
      derives_goal := by rw [hspec.2.1]; exact List.mem_singleton.mpr rfl }
  have hsp : π.formulaSpace ≤ strahlerRank t := bbTraceMax_le List.length _ _ hspec.2.2
  exact ⟨π, scheduleBinTree_length 0 t, hsp, Nat.le_trans hsp (strahlerRank_le_log2_leaves t)⟩

/-! ## Section 3: Exact Esteban–Torán Strahler Lower Bound & Equivalence -/

/-- All unique creation timestamps inside a ghost `IdTree` (`BinDerivTree (α × Nat)`). -/
def idTreeSubIds {α : Type} : BinDerivTree (α × Nat) → List Nat
  | .leaf (_, cid) => [cid]
  | .node (_, cid) l r => cid :: (idTreeSubIds l ++ idTreeSubIds r)

/-- Root creation ID always belongs to `idTreeSubIds`. -/
theorem mem_idTreeSubIds_root {α : Type} :
    ∀ t : BinDerivTree (α × Nat), t.root.2 ∈ idTreeSubIds t
  | .leaf _ => List.mem_cons_self
  | .node _ _ _ => List.mem_cons_self

/-- Ghost forest transition executing step `cid` on active `IdTree` list `f`. -/
def treeBBForestStep {α : Type} (cid : Nat) (f : List (BinDerivTree (α × Nat))) :
    TreeBBStep α → List (BinDerivTree (α × Nat))
  | .download x => f ++ [.leaf (x, cid)]
  | .infer i j z =>
      listDropTwo i j f ++ [.node (z, cid) (f.getD i (.leaf (z, 0))) (f.getD j (.leaf (z, 0)))]
  | .drop i => listRemoveIdx i f

/-- Ghost `IdTree` forest after executing the first `k` steps of `ss`. -/
def treeBBForestState {α : Type} (ss : List (TreeBBStep α)) :
    Nat → List (BinDerivTree (α × Nat))
  | 0 => []
  | k + 1 =>
      match ss[k]? with
      | some s => treeBBForestStep (k + 1) (treeBBForestState ss k) s
      | none => treeBBForestState ss k

/-- Taking `k` steps from `cfg` always stays in `treeBBTrace cfg ss`. -/
theorem treeBBRun_take_mem_trace {α : Type} :
    ∀ (cfg : List α) (ss : List (TreeBBStep α)) (k : Nat),
      k ≤ ss.length → treeBBRun cfg (ss.take k) ∈ treeBBTrace cfg ss
  | cfg, _, 0, _ => by cases ‹List (TreeBBStep α)› <;> exact List.mem_cons_self
  | _, [], k + 1, hk => absurd hk (by simp)
  | cfg, s :: ss, k + 1, hk => by
      simp only [List.take_succ_cons, treeBBRun, treeBBTrace]
      exact List.mem_cons_of_mem _ (treeBBRun_take_mem_trace (s.next cfg) ss k (Nat.le_of_succ_le_succ hk))

private theorem listTake_append_getElem {α : Type} (xs : List α) {k : Nat} (hk : k < xs.length) :
    xs.take (k + 1) = xs.take k ++ [xs[k]] := by
  induction xs generalizing k with
  | nil => nomatch hk
  | cons x xs ih =>
      cases k with
      | zero => rfl
      | succ k' =>
          rw [List.take_succ_cons, List.take_succ_cons, ih (Nat.lt_of_succ_lt_succ hk)]
          rfl

private theorem treeBBValid_take_at {α : Type} (isLeaf : α → Bool) (isNode : α → α → α → Bool) :
    ∀ (cfg : List α) (ss : List (TreeBBStep α)) (k : Nat) (hk : k < ss.length),
      treeBBValid isLeaf isNode cfg ss = true →
        (ss[k]'hk).isValid isLeaf isNode (treeBBRun cfg (ss.take k)) = true ∧
        treeBBValid isLeaf isNode cfg (ss.take k) = true
  | _, [], _, hk, _ => nomatch hk
  | cfg, s :: ss, 0, _, hv => by simp only [treeBBValid, Bool.and_eq_true] at hv; exact ⟨hv.1, rfl⟩
  | cfg, s :: ss, k + 1, hk, hv => by
      simp only [treeBBValid, Bool.and_eq_true] at hv
      have ih := treeBBValid_take_at isLeaf isNode (s.next cfg) ss k (Nat.lt_of_succ_lt_succ hk) hv.2
      simp only [List.getElem_cons_succ, List.take_succ_cons, treeBBRun, treeBBValid,
        Bool.and_eq_true]
      exact ⟨ih.1, hv.1, ih.2⟩

private theorem nodup_flatMap_listRemoveIdx {α : Type} (idx : Nat) (xs : List (BinDerivTree (α × Nat)))
    (hnd : (xs.flatMap idTreeSubIds).Nodup) :
    ((listRemoveIdx idx xs).flatMap idTreeSubIds).Nodup ∧
      ∀ (hidx : idx < xs.length) z, z ∈ idTreeSubIds (xs[idx]'hidx) →
        z ∉ (listRemoveIdx idx xs).flatMap idTreeSubIds := by
  induction xs generalizing idx with
  | nil => cases idx <;> exact ⟨List.nodup_nil, fun h => nomatch h⟩
  | cons y ys ihy =>
      simp only [List.flatMap_cons, List.nodup_append] at hnd
      cases idx with
      | zero =>
          dsimp only [listRemoveIdx]
          exact ⟨hnd.2.1, fun _ z hz hmem => hnd.2.2 z hz z hmem rfl⟩
      | succ idx' =>
          have ih := ihy idx' hnd.2.1
          let ys1 := y :: ys
          change ((y :: listRemoveIdx idx' ys).flatMap idTreeSubIds).Nodup ∧
            ∀ (hidx : idx' + 1 < ys1.length) z,
              z ∈ idTreeSubIds (ys1[idx' + 1]'hidx) →
              z ∉ (y :: listRemoveIdx idx' ys).flatMap idTreeSubIds
          refine ⟨?_, ?_⟩
          · simp only [List.flatMap_cons, List.nodup_append]
            refine ⟨hnd.1, ih.1, fun a ha b hb heq => ?_⟩
            subst heq
            obtain ⟨t, ht, hzt⟩ := List.mem_flatMap.mp hb
            exact hnd.2.2 a ha a
              (List.mem_flatMap.mpr ⟨t, mem_of_mem_listRemoveIdx idx' ys ht, hzt⟩) rfl
          · intro hidx z hz1 hz2
            simp only [List.flatMap_cons, List.mem_append] at hz2
            have hlt' : idx' < ys.length := Nat.lt_of_succ_lt_succ hidx
            rcases hz2 with hyz | hrest
            · exact hnd.2.2 z hyz z
                (List.mem_flatMap.mpr ⟨ys[idx']'hlt', List.getElem_mem _, hz1⟩) rfl
            · exact ih.2 hlt' z hz1 hrest

private theorem listRemoveIdx_getElem_lt {α : Type} (a b : Nat) (xs : List α)
    (ha : a < xs.length) (hb : b < xs.length) (hab : a < b) :
    ∃ _ : a < (listRemoveIdx b xs).length,
      (listRemoveIdx b xs).getD a (xs[a]'ha) = xs[a] := by
  have hlen := listRemoveIdx_length b xs hb
  have ha' : a < (listRemoveIdx b xs).length := by omega
  refine ⟨ha', ?_⟩
  induction xs generalizing a b with
  | nil => nomatch ha
  | cons y ys ihy =>
      cases b with
      | zero => omega
      | succ b' =>
          cases a with
          | zero => rfl
          | succ a' =>
              have ha1 : a' < ys.length := Nat.lt_of_succ_lt_succ ha
              have hb1 : b' < ys.length := Nat.lt_of_succ_lt_succ hb
              have hlen' := listRemoveIdx_length b' ys hb1
              simpa [listRemoveIdx] using
                ihy a' b' ha1 hb1 (Nat.lt_of_succ_lt_succ hab) hlen' (by omega)

private theorem listDropTwo_subIds_spec {α : Type} (i j : Nat) (xs : List (BinDerivTree (α × Nat)))
    (hi : i < xs.length) (hj : j < xs.length) (hne : i ≠ j)
    (hnd : (xs.flatMap idTreeSubIds).Nodup) :
    ((listDropTwo i j xs).flatMap idTreeSubIds).Nodup ∧
    (∀ z ∈ idTreeSubIds (xs[i]'hi), z ∉ (listDropTwo i j xs).flatMap idTreeSubIds) ∧
    (∀ z ∈ idTreeSubIds (xs[j]'hj), z ∉ (listDropTwo i j xs).flatMap idTreeSubIds) ∧
    (∀ z ∈ idTreeSubIds (xs[i]'hi), z ∉ idTreeSubIds (xs[j]'hj)) := by
  have hordered : ∀ (a b : Nat) (ha : a < xs.length) (hb : b < xs.length), a < b →
      ((listRemoveIdx a (listRemoveIdx b xs)).flatMap idTreeSubIds).Nodup ∧
      (∀ z ∈ idTreeSubIds (xs[a]'ha),
        z ∉ (listRemoveIdx a (listRemoveIdx b xs)).flatMap idTreeSubIds) ∧
      (∀ z ∈ idTreeSubIds (xs[b]'hb),
        z ∉ (listRemoveIdx a (listRemoveIdx b xs)).flatMap idTreeSubIds) ∧
      (∀ z ∈ idTreeSubIds (xs[a]'ha), z ∉ idTreeSubIds (xs[b]'hb)) := by
    intro a b ha hb hab
    have hb1 := nodup_flatMap_listRemoveIdx b xs hnd
    have hlt := listRemoveIdx_getElem_lt a b xs ha hb hab
    let ys := listRemoveIdx b xs
    have hget : ys[a]'hlt.1 = xs[a]'ha := by
      have h' := hlt.2
      rwa [bb_list_getD_eq_getElem ys hlt.1] at h'
    have ha1 := nodup_flatMap_listRemoveIdx a ys hb1.1
    refine ⟨ha1.1, fun z hz => ha1.2 hlt.1 z (hget.symm ▸ hz),
      fun z hz hmem => hb1.2 hb z hz (by
        obtain ⟨t, ht, hzt⟩ := List.mem_flatMap.mp hmem
        exact List.mem_flatMap.mpr ⟨t, mem_of_mem_listRemoveIdx a _ ht, hzt⟩),
      fun z hzA hzB => hb1.2 hb z hzB (List.mem_flatMap.mpr
        ⟨ys[a]'hlt.1, List.getElem_mem hlt.1, hget.symm ▸ hzA⟩)⟩
  dsimp only [listDropTwo]
  split
  case isTrue hij => exact hordered i j hi hj hij
  case isFalse hji =>
    have hr := hordered j i hj hi (by omega)
    exact ⟨hr.1, hr.2.2.1, hr.2.1, fun z hz1 hz2 => hr.2.2.2 z hz2 hz1⟩

private theorem forestState_spec {α : Type} (isLeaf : α → Bool) (isNode : α → α → α → Bool)
    (ss : List (TreeBBStep α)) (hv : treeBBValid isLeaf isNode [] ss = true) :
    ∀ (k : Nat), k ≤ ss.length →
      (treeBBForestState ss k).map (fun t => t.root.1) = treeBBRun [] (ss.take k) ∧
      (∀ t ∈ treeBBForestState ss k, (t.map Prod.fst).isValid isLeaf isNode = true) ∧
      (∀ t ∈ treeBBForestState ss k, ∀ x ∈ idTreeSubIds t, 1 ≤ x ∧ x ≤ k) ∧
      ((treeBBForestState ss k).flatMap idTreeSubIds).Nodup
  | 0, _ => ⟨rfl, fun _ h => absurd h (List.not_mem_nil),
      fun _ h => absurd h (List.not_mem_nil), List.nodup_nil⟩
  | k + 1, hk => by
      have hkLt : k < ss.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk
      rcases forestState_spec isLeaf isNode ss hv k (Nat.le_of_lt hkLt) with
        ⟨hmap, hval, hlt, hnd⟩
      have htake := treeBBValid_take_at isLeaf isNode [] ss k hkLt hv
      have hsValid : ss[k].isValid isLeaf isNode ((treeBBForestState ss k).map (fun t => t.root.1)) = true := by
        rw [hmap]; exact htake.1
      have hnextEq : treeBBRun [] (ss.take (k + 1)) =
          (ss[k]).next ((treeBBForestState ss k).map (fun t => t.root.1)) := by
        rw [listTake_append_getElem ss hkLt, treeBBRun_append, ← hmap]; rfl
      dsimp only [treeBBForestState]
      rw [List.getElem?_eq_getElem hkLt, hnextEq]
      cases hs : ss[k] with
      | download x =>
          rw [hs] at hsValid
          refine ⟨by simp [treeBBForestStep, TreeBBStep.next, BinDerivTree.root], ?_, ?_, ?_⟩
          · intro t ht
            simp only [treeBBForestStep, List.mem_append, List.mem_singleton] at ht
            rcases ht with h1 | rfl
            · exact hval t h1
            · simpa [BinDerivTree.map, BinDerivTree.isValid, TreeBBStep.isValid] using hsValid
          · intro t ht cid hc
            simp only [treeBBForestStep, List.mem_append, List.mem_singleton] at ht
            rcases ht with h1 | rfl
            · have h1' := hlt t h1 cid hc; omega
            · simp only [idTreeSubIds, List.mem_singleton] at hc; subst hc; omega
          · simp only [treeBBForestStep, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
              List.append_nil, idTreeSubIds, List.nodup_append, List.nodup_cons, List.not_mem_nil,
              not_false_eq_true, and_true, List.nodup_nil]
            refine ⟨hnd, trivial, fun a ha b hb heq => ?_⟩
            subst heq
            simp only [List.mem_singleton] at hb; subst hb
            obtain ⟨t, ht, hzc⟩ := List.mem_flatMap.mp ha
            have := (hlt t ht (k + 1) hzc).2; omega
      | drop i =>
          refine ⟨by simp [treeBBForestStep, TreeBBStep.next, listRemoveIdx_map],
            fun t ht => hval t (mem_of_mem_listRemoveIdx i _ ht),
            fun t ht cid hc => ⟨(hlt t (mem_of_mem_listRemoveIdx i _ ht) cid hc).1,
              Nat.le_trans (hlt t (mem_of_mem_listRemoveIdx i _ ht) cid hc).2 (Nat.le_succ _)⟩,
            (nodup_flatMap_listRemoveIdx i _ hnd).1⟩
      | infer i j z =>
          rw [hs] at hsValid
          dsimp only [TreeBBStep.isValid] at hsValid
          have hlenEq : (treeBBForestState ss k).length =
              ((treeBBForestState ss k).map (fun t => t.root.1)).length := (List.length_map _).symm
          split at hsValid
          case isFalse => cases hsValid
          case isTrue hbounds =>
            have hiLt : i < (treeBBForestState ss k).length := by rw [hlenEq]; exact hbounds.1
            have hjLt : j < (treeBBForestState ss k).length := by rw [hlenEq]; exact hbounds.2.1
            let F := treeBBForestState ss k
            let L := F[i]'hiLt; let R := F[j]'hjLt
            have hLget : F.getD i (.leaf (z, 0)) = L := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiLt, Option.getD_some]
            have hRget : F.getD j (.leaf (z, 0)) = R := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLt, Option.getD_some]
            have hds := listDropTwo_subIds_spec i j F hiLt hjLt hbounds.2.2 hnd
            refine ⟨by simp [treeBBForestStep, TreeBBStep.next, listDropTwo_map, BinDerivTree.root],
              ?_, ?_, ?_⟩
            · intro t ht
              simp only [treeBBForestStep, List.mem_append, List.mem_singleton] at ht
              rcases ht with h1 | rfl
              · exact hval t (mem_of_mem_listDropTwo i j F h1)
              · rw [hLget, hRget]
                simp only [BinDerivTree.map, BinDerivTree.isValid, Bool.and_eq_true, BinDerivTree.map_root]
                refine ⟨⟨hval L (List.getElem_mem hiLt), hval R (List.getElem_mem hjLt)⟩, ?_⟩
                simpa [L, R, F, List.getElem_map] using hsValid
            · intro t ht cid hc
              simp only [treeBBForestStep, List.mem_append, List.mem_singleton] at ht
              rcases ht with h1 | rfl
              · have h1' := hlt t (mem_of_mem_listDropTwo i j F h1) cid hc; omega
              · rw [hLget, hRget] at hc
                simp only [idTreeSubIds, List.mem_cons, List.mem_append] at hc
                rcases hc with rfl | hL | hR
                · omega
                · exact ⟨(hlt L (List.getElem_mem hiLt) cid hL).1,
                    Nat.le_trans (hlt L (List.getElem_mem hiLt) cid hL).2 (Nat.le_succ _)⟩
                · exact ⟨(hlt R (List.getElem_mem hjLt) cid hR).1,
                    Nat.le_trans (hlt R (List.getElem_mem hjLt) cid hR).2 (Nat.le_succ _)⟩
            · dsimp only [treeBBForestStep]
              rw [hLget, hRget, List.flatMap_append, List.flatMap_cons,
                List.flatMap_nil, List.append_nil, List.nodup_append]
              have hLnd := (List.nodup_flatMap.mp hnd).1 L (List.getElem_mem hiLt)
              have hRnd := (List.nodup_flatMap.mp hnd).1 R (List.getElem_mem hjLt)
              refine ⟨hds.1, ?_, fun x hx1 y hx2 heq => ?_⟩
              · simp only [idTreeSubIds, List.nodup_cons, List.mem_append, not_or, List.nodup_append]
                exact ⟨⟨fun hc => by have := (hlt L (List.getElem_mem hiLt) (k+1) hc).2; omega,
                  fun hc => by have := (hlt R (List.getElem_mem hjLt) (k+1) hc).2; omega⟩,
                  hLnd, hRnd, fun a ha b hb h => hds.2.2.2 a ha (h ▸ hb)⟩
              · subst heq
                simp only [idTreeSubIds, List.mem_cons, List.mem_append] at hx2
                rcases hx2 with rfl | hL | hR
                · obtain ⟨t, ht, hxt⟩ := List.mem_flatMap.mp hx1
                  have := (hlt t (mem_of_mem_listDropTwo i j F ht) (k + 1) hxt).2; omega
                · exact hds.2.1 x hL hx1
                · exact hds.2.2.1 x hR hx1

private theorem forestState_disjoint_root_sub {α : Type} (isLeaf : α → Bool)
    (isNode : α → α → α → Bool) (ss : List (TreeBBStep α))
    (hv : treeBBValid isLeaf isNode [] ss = true) :
    ∀ (k : Nat) (_ : k ≤ ss.length) {t₁ t₂ : BinDerivTree (α × Nat)},
      t₁ ∈ treeBBForestState ss k → t₂ ∈ treeBBForestState ss k →
      t₁ ≠ t₂ → ∀ z ∈ idTreeSubIds t₁, z ∉ idTreeSubIds t₂ := by
  intro k hk t₁ t₂ h1 h2 hne z hz1 hz2
  have hnd := (forestState_spec isLeaf isNode ss hv k hk).2.2.2
  generalize treeBBForestState ss k = xs at h1 h2 hnd
  induction xs with
  | nil => cases h1
  | cons x xs ih =>
      simp only [List.flatMap_cons, List.nodup_append] at hnd
      rcases List.mem_cons.mp h1 with rfl | hx1 <;> rcases List.mem_cons.mp h2 with rfl | hx2
      · exact absurd rfl hne
      · exact hnd.2.2 z hz1 z (List.mem_flatMap.mpr ⟨t₂, hx2, hz2⟩) rfl
      · exact hnd.2.2 z hz2 z (List.mem_flatMap.mpr ⟨t₁, hx1, hz1⟩) rfl
      · exact ih hx1 hx2 hnd.2.1

private theorem forestState_root_eq_of_mem_sub {α : Type} (isLeaf : α → Bool)
    (isNode : α → α → α → Bool) (ss : List (TreeBBStep α))
    (hv : treeBBValid isLeaf isNode [] ss = true) {k : Nat} (hk : k ≤ ss.length)
    {t₁ t₂ : BinDerivTree (α × Nat)} (h1 : t₁ ∈ treeBBForestState ss k)
    (h2 : t₂ ∈ treeBBForestState ss k) (hsub : t₁.root.2 ∈ idTreeSubIds t₂) : t₁ = t₂ := by
  by_contra hne
  exact forestState_disjoint_root_sub isLeaf isNode ss hv k hk h1 h2 hne t₁.root.2
    (mem_idTreeSubIds_root t₁) hsub

private theorem forestState_mem_interval {α : Type} (isLeaf : α → Bool) (isNode : α → α → α → Bool)
    (ss : List (TreeBBStep α)) (hv : treeBBValid isLeaf isNode [] ss = true) :
    ∀ k (_hk : k ≤ ss.length) (u : BinDerivTree (α × Nat)), u ∈ treeBBForestState ss k →
      (∀ t, u.root.2 ≤ t → t ≤ k → u ∈ treeBBForestState ss t) ∧
      (∀ v c L R, u = .node (v, c) L R →
        L ∈ treeBBForestState ss (c - 1) ∧ R ∈ treeBBForestState ss (c - 1) ∧ L ≠ R)
  | 0, _, _, hu => nomatch hu
  | k + 1, hk, u, hu => by
      have hkLt : k < ss.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self k) hk
      have hspecK := forestState_spec isLeaf isNode ss hv k (Nat.le_of_lt hkLt)
      dsimp only [treeBBForestState] at hu
      rw [List.getElem?_eq_getElem hkLt] at hu
      have hstep : u ∈ treeBBForestState ss k ∨ u.root.2 = k + 1 := by
        cases hs : ss[k] with
        | download x =>
            rw [hs] at hu
            simp only [treeBBForestStep, List.mem_append, List.mem_singleton] at hu
            rcases hu with h1 | rfl
            · exact Or.inl h1
            · exact Or.inr rfl
        | drop i =>
            rw [hs] at hu; exact Or.inl (mem_of_mem_listRemoveIdx i _ hu)
        | infer i j z =>
            rw [hs] at hu
            simp only [treeBBForestStep, List.mem_append, List.mem_singleton] at hu
            rcases hu with h1 | rfl
            · exact Or.inl (mem_of_mem_listDropTwo i j _ h1)
            · exact Or.inr rfl
      cases hstep with
      | inl hprev =>
          have ih := forestState_mem_interval isLeaf isNode ss hv k (Nat.le_of_lt hkLt) u hprev
          refine ⟨fun t hlo hhi => ?_, ih.2⟩
          by_cases htk : t = k + 1
          · subst htk; dsimp only [treeBBForestState]; rw [List.getElem?_eq_getElem hkLt]; exact hu
          · exact ih.1 t hlo (by omega)
      | inr hnew =>
          have hle := (forestState_spec isLeaf isNode ss hv (k + 1) hk).2.2.1
            u (by dsimp only [treeBBForestState]; rw [List.getElem?_eq_getElem hkLt]; exact hu)
            u.root.2 (mem_idTreeSubIds_root u)
          refine ⟨fun t hlo hhi => ?_, fun v c L R huEq => ?_⟩
          · have htEq : t = k + 1 := by omega
            subst htEq; dsimp only [treeBBForestState]; rw [List.getElem?_eq_getElem hkLt]; exact hu
          · have htake := treeBBValid_take_at isLeaf isNode [] ss k hkLt hv
            cases hs : ss[k] with
            | download x =>
                rw [hs] at hu
                simp only [treeBBForestStep, List.mem_append, List.mem_singleton] at hu
                rcases hu with h1 | h1
                · have := (hspecK.2.2.1 u h1 u.root.2 (mem_idTreeSubIds_root u)).2; omega
                · rw [h1] at huEq; cases huEq
            | drop i =>
                rw [hs] at hu
                have h1 := mem_of_mem_listRemoveIdx i _ hu
                have := (hspecK.2.2.1 u h1 u.root.2 (mem_idTreeSubIds_root u)).2; omega
            | infer i j z =>
                rw [hs] at hu
                simp only [treeBBForestStep, List.mem_append, List.mem_singleton] at hu
                rcases hu with h1 | h1
                · have h1' := mem_of_mem_listDropTwo i j _ h1
                  have := (hspecK.2.2.1 u h1' u.root.2 (mem_idTreeSubIds_root u)).2; omega
                · rw [h1] at huEq; cases huEq
                  have hsValid := htake.1
                  rw [hs, ← hspecK.1] at hsValid
                  dsimp only [TreeBBStep.isValid] at hsValid
                  split at hsValid
                  case isFalse => cases hsValid
                  case isTrue hbounds =>
                    let F := treeBBForestState ss k
                    have hlenF : (F.map (fun t => t.root.1)).length = F.length := List.length_map _
                    have hiLt : i < F.length := hlenF ▸ hbounds.1
                    have hjLt : j < F.length := hlenF ▸ hbounds.2.1
                    have hL : F.getD i (.leaf (v, 0)) = F[i]'hiLt := by
                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiLt, Option.getD_some]
                    have hR : F.getD j (.leaf (v, 0)) = F[j]'hjLt := by
                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLt, Option.getD_some]
                    rw [Nat.add_sub_cancel, hL, hR]
                    refine ⟨List.getElem_mem hiLt, List.getElem_mem hjLt, fun hLR => ?_⟩
                    have hds := listDropTwo_subIds_spec i j F hiLt hjLt hbounds.2.2 hspecK.2.2.2
                    exact hds.2.2.2 _ (mem_idTreeSubIds_root _)
                      (hLR ▸ mem_idTreeSubIds_root _)

private theorem forest_children_subIds {α : Type} (isLeaf : α → Bool) (isNode : α → α → α → Bool)
    (ss : List (TreeBBStep α)) (hv : treeBBValid isLeaf isNode [] ss = true)
    (k : Nat) (hk : k < ss.length) :
    ∀ t (ht : t ≤ ss.length), k < t → ∀ w ∈ treeBBForestState ss t,
      (∀ i (hi : i < (treeBBForestState ss k).length), ss[k] = .drop i →
        let F := treeBBForestState ss k
        (F[i]'hi).root.2 ∉ idTreeSubIds w) ∧
      (∀ i j c (hi : i < (treeBBForestState ss k).length)
        (hj : j < (treeBBForestState ss k).length),
        ss[k] = .infer i j c → i ≠ j →
        let F := treeBBForestState ss k
        let L := F[i]'hi
        let R := F[j]'hj
        ((k + 1) ∈ idTreeSubIds w ↔ L.root.2 ∈ idTreeSubIds w ∨ R.root.2 ∈ idTreeSubIds w) ∧
        (L.root.2 ∈ idTreeSubIds w ↔ R.root.2 ∈ idTreeSubIds w)) := by
  intro t ht hlt
  induction t with
  | zero => cases hlt
  | succ t' ih =>
      have hltK := (forestState_spec isLeaf isNode ss hv k (Nat.le_of_lt hk)).2.2.1
      have hndK := (forestState_spec isLeaf isNode ss hv k (Nat.le_of_lt hk)).2.2.2
      by_cases heq : k = t'
      · subst heq
        intro w hw
        dsimp only [treeBBForestState] at hw
        rw [List.getElem?_eq_getElem hk] at hw
        cases hs : ss[k] with
        | download x =>
            exact ⟨fun _ _ hbad => (by cases hbad), fun _ _ _ _ _ hbad _ => (by cases hbad)⟩
        | drop i =>
            rw [hs] at hw; dsimp only [treeBBForestStep] at hw
            refine ⟨fun i' hi' heq' hzIn => ?_, fun _ _ _ _ _ hbad _ => (by cases hbad)⟩
            cases heq'
            let F := treeBBForestState ss k
            have hrem := (nodup_flatMap_listRemoveIdx i _ hndK).2 hi'
              (F[i]'hi').root.2 (mem_idTreeSubIds_root _)
            exact hrem (List.mem_flatMap.mpr ⟨w, hw, hzIn⟩)
        | infer i j c =>
            rw [hs] at hw; dsimp only [treeBBForestStep] at hw
            refine ⟨fun _ _ hbad => (by cases hbad), fun i' j' c' hi' hj' heq' hne' => ?_⟩
            cases heq'
            let F := treeBBForestState ss k
            have hLget : F.getD i (.leaf (c, 0)) = F[i]'hi' := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
            have hRget : F.getD j (.leaf (c, 0)) = F[j]'hj' := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
            simp only [List.mem_append, List.mem_singleton] at hw
            rcases hw with hwDrop | rfl
            · have hwInK := mem_of_mem_listDropTwo i j F hwDrop
              have hkNot : (k + 1) ∉ idTreeSubIds w := fun hkMem => by
                have := (hltK w hwInK (k + 1) hkMem).2; omega
              have hds := listDropTwo_subIds_spec i j F hi' hj' hne' hndK
              have hLNot : (F[i]'hi').root.2 ∉ idTreeSubIds w := fun hmem =>
                hds.2.1 _ (mem_idTreeSubIds_root _) (List.mem_flatMap.mpr ⟨w, hwDrop, hmem⟩)
              have hRNot : (F[j]'hj').root.2 ∉ idTreeSubIds w := fun hmem =>
                hds.2.2.1 _ (mem_idTreeSubIds_root _) (List.mem_flatMap.mpr ⟨w, hwDrop, hmem⟩)
              exact ⟨⟨fun h => absurd h hkNot, fun h => by rcases h with h | h <;> contradiction⟩,
                ⟨fun h => absurd h hLNot, fun h => absurd h hRNot⟩⟩
            · rw [hLget, hRget]
              simp only [idTreeSubIds, List.mem_cons, List.mem_append]
              exact ⟨⟨fun _ => Or.inl (Or.inr (Or.inl (mem_idTreeSubIds_root _))), fun _ => Or.inl trivial⟩,
                ⟨fun _ => Or.inr (Or.inr (mem_idTreeSubIds_root _)),
                 fun _ => Or.inr (Or.inl (mem_idTreeSubIds_root _))⟩⟩
      · have hkLt' : k < t' := by omega
        have ht' : t' < ss.length := Nat.lt_of_lt_of_le (Nat.lt_succ_self t') ht
        have ih' := ih (Nat.le_of_lt ht') hkLt'
        have hspecT := forestState_spec isLeaf isNode ss hv t' (Nat.le_of_lt ht')
        intro w hw
        dsimp only [treeBBForestState] at hw
        rw [List.getElem?_eq_getElem ht'] at hw
        have hfrom : w ∈ treeBBForestState ss t' ∨
            (w = .leaf (w.root.1, t' + 1) ∨
              ∃ A ∈ treeBBForestState ss t', ∃ B ∈ treeBBForestState ss t',
                w = .node (w.root.1, t' + 1) A B) := by
          cases hs' : ss[t'] with
          | download x =>
              rw [hs'] at hw
              simp only [treeBBForestStep, List.mem_append, List.mem_singleton] at hw
              rcases hw with h1 | rfl
              · exact Or.inl h1
              · exact Or.inr (Or.inl rfl)
          | drop idx =>
              rw [hs'] at hw; exact Or.inl (mem_of_mem_listRemoveIdx idx _ hw)
          | infer a b z =>
              rw [hs'] at hw
              simp only [treeBBForestStep, List.mem_append, List.mem_singleton] at hw
              rcases hw with h1 | rfl
              · exact Or.inl (mem_of_mem_listDropTwo a b _ h1)
              · have htake := treeBBValid_take_at isLeaf isNode [] ss t' ht' hv
                have hsVal := htake.1
                rw [hs', ← hspecT.1] at hsVal
                dsimp only [TreeBBStep.isValid] at hsVal
                split at hsVal
                case isFalse => cases hsVal
                case isTrue hbd =>
                  let Ft := treeBBForestState ss t'
                  have hlenFt : (Ft.map (fun t => t.root.1)).length = Ft.length :=
                    List.length_map _
                  have haLt : a < Ft.length := hlenFt ▸ hbd.1
                  have hbLt : b < Ft.length := hlenFt ▸ hbd.2.1
                  have hA : Ft.getD a (.leaf (z, 0)) = Ft[a]'haLt := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem haLt, Option.getD_some]
                  have hB : Ft.getD b (.leaf (z, 0)) = Ft[b]'hbLt := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hbLt, Option.getD_some]
                  rw [hA, hB]
                  exact Or.inr (Or.inr ⟨Ft[a]'haLt, List.getElem_mem haLt,
                    Ft[b]'hbLt, List.getElem_mem hbLt, rfl⟩)
        rcases hfrom with hprev | hleaf | ⟨A, hA, B, hB, hwEq⟩
        · exact ih' w hprev
        · rw [hleaf]
          simp only [idTreeSubIds, List.mem_singleton]
          refine ⟨fun i hi' heq' hEq => ?_, fun i j c hi' hj' heq' hne' => ?_⟩
          · let F := treeBBForestState ss k
            have := (hltK _ (List.getElem_mem (show i < F.length from hi'))
              (t' + 1) (hEq ▸ mem_idTreeSubIds_root _)).2; omega
          · let F := treeBBForestState ss k
            refine ⟨⟨fun h => by omega, fun h => by
              rcases h with h | h <;>
                have := (hltK _ (List.getElem_mem ‹_›) (t' + 1) (h ▸ mem_idTreeSubIds_root _)).2 <;> omega⟩,
              ⟨fun h => by have := (hltK _ (List.getElem_mem hi') (t' + 1) (h ▸ mem_idTreeSubIds_root _)).2; omega,
               fun h => by have := (hltK _ (List.getElem_mem hj') (t' + 1) (h ▸ mem_idTreeSubIds_root _)).2; omega⟩⟩
        · rw [hwEq]
          have ihA := ih' A hA; have ihB := ih' B hB
          simp only [idTreeSubIds, List.mem_cons, List.mem_append]
          refine ⟨fun i hi' heq' hMem => ?_, fun i j c hi' hj' heq' hne' => ?_⟩
          · rcases hMem with hTop | hA' | hB'
            · have := (hltK _ (List.getElem_mem hi') (t' + 1) (hTop ▸ mem_idTreeSubIds_root _)).2
              omega
            · exact ihA.1 i hi' heq' hA'
            · exact ihB.1 i hi' heq' hB'
          · have cA := ihA.2 i j c hi' hj' heq' hne'
            have cB := ihB.2 i j c hi' hj' heq' hne'
            have hkNe : k + 1 ≠ t' + 1 := by omega
            let F := treeBBForestState ss k
            have hLNe : (F[i]'hi').root.2 ≠ t' + 1 := fun h => by
              have := (hltK _ (List.getElem_mem hi') (t' + 1) (h ▸ mem_idTreeSubIds_root _)).2; omega
            have hRNe : (F[j]'hj').root.2 ≠ t' + 1 := fun h => by
              have := (hltK _ (List.getElem_mem hj') (t' + 1) (h ▸ mem_idTreeSubIds_root _)).2; omega
            refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
            · rcases h with hTop | hInA | hInB
              · exact absurd hTop hkNe
              · rcases cA.1.mp hInA with hL | hR
                · exact Or.inl (Or.inr (Or.inl hL))
                · exact Or.inr (Or.inr (Or.inl hR))
              · rcases cB.1.mp hInB with hL | hR
                · exact Or.inl (Or.inr (Or.inr hL))
                · exact Or.inr (Or.inr (Or.inr hR))
            · rcases h with (hTop | hInA | hInB) | (hTop | hInA | hInB)
              · exact absurd hTop hLNe
              · exact Or.inr (Or.inl (cA.1.mpr (Or.inl hInA)))
              · exact Or.inr (Or.inr (cB.1.mpr (Or.inl hInB)))
              · exact absurd hTop hRNe
              · exact Or.inr (Or.inl (cA.1.mpr (Or.inr hInA)))
              · exact Or.inr (Or.inr (cB.1.mpr (Or.inr hInB)))
            · rcases h with hTop | hInA | hInB
              · exact absurd hTop hLNe
              · exact Or.inr (Or.inl (cA.2.mp hInA))
              · exact Or.inr (Or.inr (cB.2.mp hInB))
            · rcases h with hTop | hInA | hInB
              · exact absurd hTop hRNe
              · exact Or.inr (Or.inl (cA.2.mpr hInA))
              · exact Or.inr (Or.inr (cB.2.mpr hInB))

/-- Active tree count in `f` whose roots appear as subnodes of target tree `u`. -/
def liveInTree {α : Type} (u : BinDerivTree (α × Nat)) (f : List (BinDerivTree (α × Nat))) : Nat :=
  (f.filter (fun x => decide (x.root.2 ∈ idTreeSubIds u))).length

private theorem liveInTree_le_length {α : Type} (u : BinDerivTree (α × Nat))
    (f : List (BinDerivTree (α × Nat))) : liveInTree u f ≤ f.length :=
  List.length_filter_le _ _

private theorem liveInTree_pos_of_mem {α : Type} {u : BinDerivTree (α × Nat)}
    {f : List (BinDerivTree (α × Nat))} (hu : u ∈ f) : 1 ≤ liveInTree u f :=
  List.length_pos_of_mem (List.mem_filter.mpr ⟨hu, decide_eq_true (mem_idTreeSubIds_root u)⟩)

private theorem filter_listRemoveIdx_false {β : Type} (p : β → Bool) (idx : Nat) (xs : List β)
    (hfalse : ∀ h : idx < xs.length, p (xs[idx]'h) = false) :
    (listRemoveIdx idx xs).filter p = xs.filter p := by
  induction xs generalizing idx with
  | nil => cases idx <;> rfl
  | cons y ys ih =>
      cases idx with
      | zero =>
          have hy : p y = false := hfalse (by simp)
          simp [listRemoveIdx, hy]
      | succ idx' =>
          have hfalse' : ∀ h' : idx' < ys.length, p (ys[idx']'h') = false := fun h' =>
            hfalse (Nat.succ_lt_succ h')
          simp only [listRemoveIdx, List.filter_cons]
          split <;> simp [ih idx' hfalse']

private theorem filter_listRemoveIdx_true {β : Type} (p : β → Bool) (idx : Nat) (xs : List β)
    (hidx : idx < xs.length) (htrue : p (xs[idx]'hidx) = true) :
    1 ≤ (xs.filter p).length ∧ ((listRemoveIdx idx xs).filter p).length + 1 = (xs.filter p).length := by
  induction xs generalizing idx with
  | nil => nomatch hidx
  | cons y ys ih =>
      cases idx with
      | zero =>
          simp only [List.getElem_cons_zero] at htrue
          simp [listRemoveIdx, htrue]
      | succ idx' =>
          have hlt' : idx' < ys.length := Nat.lt_of_succ_lt_succ hidx
          have ih' := ih idx' hlt' (by simpa using htrue)
          simp only [listRemoveIdx, List.filter_cons]
          split
          · simp only [List.length_cons]; omega
          · exact ih'

private theorem filter_listDropTwo_false {β : Type} (p : β → Bool) (i j : Nat) (xs : List β)
    (hi : i < xs.length) (hj : j < xs.length) (hne : i ≠ j)
    (hfi : p (xs[i]'hi) = false) (hfj : p (xs[j]'hj) = false) :
    (listDropTwo i j xs).filter p = xs.filter p := by
  have hordered : ∀ (a b : Nat) (ha : a < xs.length) (hb : b < xs.length), a < b →
      p (xs[a]'ha) = false → p (xs[b]'hb) = false →
      (listRemoveIdx a (listRemoveIdx b xs)).filter p = xs.filter p := by
    intro a b ha hb hab hfa hfb
    have hlt := listRemoveIdx_getElem_lt a b xs ha hb hab
    let ys := listRemoveIdx b xs
    have hget : ys[a]'hlt.1 = xs[a]'ha := by
      have h' := hlt.2; rwa [bb_list_getD_eq_getElem ys hlt.1] at h'
    rw [filter_listRemoveIdx_false p a ys (fun ha' => by
      have : ha' = hlt.1 := rfl; rw [hget]; exact hfa)]
    exact filter_listRemoveIdx_false p b xs (fun _ => hfb)
  dsimp only [listDropTwo]
  split
  case isTrue hij => exact hordered i j hi hj hij hfi hfj
  case isFalse hji => exact hordered j i hj hi (by omega) hfj hfi

private theorem filter_listDropTwo_true {β : Type} (p : β → Bool) (i j : Nat) (xs : List β)
    (hi : i < xs.length) (hj : j < xs.length) (hne : i ≠ j)
    (hti : p (xs[i]'hi) = true) (htj : p (xs[j]'hj) = true) :
    2 ≤ (xs.filter p).length ∧ ((listDropTwo i j xs).filter p).length + 2 = (xs.filter p).length := by
  have hordered : ∀ (a b : Nat) (ha : a < xs.length) (hb : b < xs.length), a < b →
      p (xs[a]'ha) = true → p (xs[b]'hb) = true →
      2 ≤ (xs.filter p).length ∧
        ((listRemoveIdx a (listRemoveIdx b xs)).filter p).length + 2 = (xs.filter p).length := by
    intro a b ha hb hab hta htb
    have hremb := filter_listRemoveIdx_true p b xs hb htb
    have hlt := listRemoveIdx_getElem_lt a b xs ha hb hab
    let ys := listRemoveIdx b xs
    have hget : ys[a]'hlt.1 = xs[a]'ha := by
      have h' := hlt.2; rwa [bb_list_getD_eq_getElem ys hlt.1] at h'
    have hrema := filter_listRemoveIdx_true p a ys hlt.1 (hget.symm ▸ hta)
    dsimp only [ys] at hrema
    exact ⟨by omega, by omega⟩
  dsimp only [listDropTwo]
  split
  case isTrue hij => exact hordered i j hi hj hij hti htj
  case isFalse hji => exact hordered j i hj hi (by omega) htj hti

private theorem liveInTree_step {α : Type} (isLeaf : α → Bool) (isNode : α → α → α → Bool)
    (ss : List (TreeBBStep α)) (hv : treeBBValid isLeaf isNode [] ss = true)
    (k₀ : Nat) (hk₀ : k₀ ≤ ss.length) (u : BinDerivTree (α × Nat))
    (hu : u ∈ treeBBForestState ss k₀) (k : Nat) (hk : k < k₀) :
    (∀ s, ss[k]? = some s →
      match s with
      | .download _ =>
          liveInTree u (treeBBForestState ss (k + 1)) =
            liveInTree u (treeBBForestState ss k) + (if k + 1 ∈ idTreeSubIds u then 1 else 0)
      | .drop _ => liveInTree u (treeBBForestState ss (k + 1)) = liveInTree u (treeBBForestState ss k)
      | .infer _ _ _ =>
          (k + 1 ∈ idTreeSubIds u →
            2 ≤ liveInTree u (treeBBForestState ss k) ∧
            liveInTree u (treeBBForestState ss (k + 1)) + 1 = liveInTree u (treeBBForestState ss k)) ∧
          (k + 1 ∉ idTreeSubIds u →
            liveInTree u (treeBBForestState ss (k + 1)) = liveInTree u (treeBBForestState ss k))) := by
  have hkLt : k < ss.length := Nat.lt_of_lt_of_le hk hk₀
  have hfc := forest_children_subIds isLeaf isNode ss hv k hkLt k₀ hk₀ hk u hu
  have hspecK := forestState_spec isLeaf isNode ss hv k (Nat.le_of_lt hkLt)
  have htake := treeBBValid_take_at isLeaf isNode [] ss k hkLt hv
  intro s hsEq
  dsimp only [treeBBForestState]
  rw [List.getElem?_eq_getElem hkLt] at hsEq ⊢
  cases hsEq
  cases hs : ss[k] with
  | download x =>
      simp only [treeBBForestStep, liveInTree, List.filter_append, List.length_append,
        List.filter_cons, List.filter_nil, BinDerivTree.root]
      by_cases hmem : k + 1 ∈ idTreeSubIds u <;> simp [hmem]
  | drop i =>
      have hsVal := htake.1
      rw [hs, ← hspecK.1] at hsVal
      simp only [TreeBBStep.isValid, List.length_map, decide_eq_true_eq] at hsVal
      let F := treeBBForestState ss k
      have hfalse : ∀ h : i < F.length,
          decide ((F[i]'h).root.2 ∈ idTreeSubIds u) = false := fun h =>
        decide_eq_false (hfc.1 i h hs)
      dsimp only [F] at hfalse
      dsimp only [treeBBForestStep, liveInTree]
      rw [filter_listRemoveIdx_false _ i _ hfalse]
  | infer i j c =>
      have hsVal := htake.1
      rw [hs, ← hspecK.1] at hsVal
      dsimp only [TreeBBStep.isValid] at hsVal
      split at hsVal
      case isFalse => cases hsVal
      case isTrue hbd =>
        let F := treeBBForestState ss k
        have hlenF : (F.map (fun t => t.root.1)).length = F.length := List.length_map _
        have hiLt : i < F.length := hlenF ▸ hbd.1
        have hjLt : j < F.length := hlenF ▸ hbd.2.1
        let p : BinDerivTree (α × Nat) → Bool := fun x => decide (x.root.2 ∈ idTreeSubIds u)
        have hrel := hfc.2 i j c hiLt hjLt hs hbd.2.2
        refine ⟨fun hIn => ?_, fun hNot => ?_⟩
        · have hOR := hrel.1.mp hIn
          have hL : (F[i]'hiLt).root.2 ∈ idTreeSubIds u := by
            rcases hOR with h | h; exact h; exact hrel.2.mpr h
          have hR : (F[j]'hjLt).root.2 ∈ idTreeSubIds u := hrel.2.mp hL
          have hd2 := filter_listDropTwo_true p i j F hiLt hjLt hbd.2.2
            (decide_eq_true hL) (decide_eq_true hR)
          dsimp only [treeBBForestStep, liveInTree]
          rw [List.filter_append, List.length_append]
          have hpnode : ([BinDerivTree.node (c, k + 1) (F.getD i (.leaf (c, 0)))
              (F.getD j (.leaf (c, 0)))].filter p).length = 1 := by
            simp [p, BinDerivTree.root, hIn]
          rw [hpnode]; dsimp only [p, F, liveInTree] at hd2 ⊢; omega
        · have hNotOR : ¬ ((F[i]'hiLt).root.2 ∈ idTreeSubIds u ∨
              (F[j]'hjLt).root.2 ∈ idTreeSubIds u) := fun h => absurd (hrel.1.mpr h) hNot
          have hL : p (F[i]'hiLt) = false := decide_eq_false (fun h => hNotOR (Or.inl h))
          have hR : p (F[j]'hjLt) = false := decide_eq_false (fun h => hNotOR (Or.inr h))
          dsimp only [treeBBForestStep, liveInTree]
          rw [List.filter_append, List.length_append,
            filter_listDropTwo_false p i j F hiLt hjLt hbd.2.2 hL hR]
          have hpnode : ([BinDerivTree.node (c, k + 1) (F.getD i (.leaf (c, 0)))
              (F.getD j (.leaf (c, 0)))].filter p).length = 0 := by
            simp [p, BinDerivTree.root, hNot]
          rw [hpnode]; dsimp only [p, F, liveInTree]; omega

private theorem liveInTree_zero_to_pos_is_download {α : Type} (isLeaf : α → Bool)
    (isNode : α → α → α → Bool) (ss : List (TreeBBStep α))
    (hv : treeBBValid isLeaf isNode [] ss = true) (k₀ : Nat) (hk₀ : k₀ ≤ ss.length)
    (u : BinDerivTree (α × Nat)) (hu : u ∈ treeBBForestState ss k₀) (k : Nat) (hk : k < k₀)
    (h0 : liveInTree u (treeBBForestState ss k) = 0)
    (h1 : 1 ≤ liveInTree u (treeBBForestState ss (k + 1))) :
    ∃ x, ss[k]? = some (.download x) ∧ k + 1 ∈ idTreeSubIds u := by
  have hkLt : k < ss.length := Nat.lt_of_lt_of_le hk hk₀
  have hstep := liveInTree_step isLeaf isNode ss hv k₀ hk₀ u hu k hk
  cases hs : ss[k] with
  | download x =>
      have hst := hstep (.download x) (by rw [List.getElem?_eq_getElem hkLt, hs])
      rw [h0] at hst
      by_cases hmem : k + 1 ∈ idTreeSubIds u
      · exact ⟨x, by rw [List.getElem?_eq_getElem hkLt, hs], hmem⟩
      · simp only [hmem, ↓reduceIte] at hst; omega
  | drop i =>
      have hst := hstep (.drop i) (by rw [List.getElem?_eq_getElem hkLt, hs])
      omega
  | infer i j c =>
      have hst := hstep (.infer i j c) (by rw [List.getElem?_eq_getElem hkLt, hs])
      by_cases hmem : k + 1 ∈ idTreeSubIds u
      · have := (hst.1 hmem).1; omega
      · have := hst.2 hmem; omega

private def lastZeroNat (P : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => if P (m + 1) then lastZeroNat P m else m + 1

private theorem lastZeroNat_spec (P : Nat → Bool) :
    ∀ m : Nat, P 0 = false →
      lastZeroNat P m ≤ m ∧
      P (lastZeroNat P m) = false ∧
      (∀ t, lastZeroNat P m < t → t ≤ m → P t = true) ∧
      (∀ e, e ≤ m → P e = false → e ≤ lastZeroNat P m)
  | 0, h0 => ⟨le_refl 0, h0, fun _ h1 h2 => by omega, fun _ he _ => he⟩
  | m + 1, h0 => by
      dsimp only [lastZeroNat]
      by_cases hpm : P (m + 1) = true
      · simp only [hpm, ↓reduceIte]
        have ih := lastZeroNat_spec P m h0
        refine ⟨Nat.le_trans ih.1 (Nat.le_succ m), ih.2.1, fun t ht1 ht2 => ?_, fun e he1 he2 => ?_⟩
        · by_cases hteq : t = m + 1
          · subst hteq; exact hpm
          · exact ih.2.2.1 t ht1 (by omega)
        · have heM : e ≤ m := by
            by_cases hee : e = m + 1
            · subst hee; rw [hpm] at he2; cases he2
            · omega
          exact ih.2.2.2 e heM he2
      · have hfalse : P (m + 1) = false := Bool.eq_false_iff.mpr hpm
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        exact ⟨le_refl _, trivial, fun _ h1 h2 => by omega, fun e he _ => he⟩

private theorem liveInTree_node_split {α : Type} (isLeaf : α → Bool) (isNode : α → α → α → Bool)
    (ss : List (TreeBBStep α)) (hv : treeBBValid isLeaf isNode [] ss = true)
    (v : α) (c : Nat) (L R : BinDerivTree (α × Nat))
    (hdisj : ∀ z ∈ idTreeSubIds L, z ∉ idTreeSubIds R)
    (t : Nat) (ht : t < c) (htLe : t ≤ ss.length) :
    liveInTree (.node (v, c) L R) (treeBBForestState ss t) =
      liveInTree L (treeBBForestState ss t) + liveInTree R (treeBBForestState ss t) := by
  have hltT := (forestState_spec isLeaf isNode ss hv t htLe).2.2.1
  dsimp only [liveInTree]
  revert hltT
  generalize treeBBForestState ss t = xs
  intro hltT
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hxt : ∀ z ∈ idTreeSubIds x, 1 ≤ z ∧ z ≤ t := hltT x List.mem_cons_self
      have hxne : x.root.2 ≠ c := fun h => by
        have := (hxt x.root.2 (mem_idTreeSubIds_root x)).2; omega
      have ih' := ih (fun y hy => hltT y (List.mem_cons_of_mem x hy))
      have hinRoot : (decide (x.root.2 ∈ idTreeSubIds (.node (v, c) L R))) =
          (decide (x.root.2 ∈ idTreeSubIds L) || decide (x.root.2 ∈ idTreeSubIds R)) := by
        simp [idTreeSubIds, hxne]
      simp only [List.filter_cons, hinRoot]
      cases hbl : decide (x.root.2 ∈ idTreeSubIds L) <;> cases hbr : decide (x.root.2 ∈ idTreeSubIds R)
      · simp [ih']
      · simp [ih']; omega
      · simp [ih']; omega
      · exact absurd (decide_eq_true_eq.mp hbr) (hdisj _ (decide_eq_true_eq.mp hbl))

private theorem strahler_le_max_liveIn {α : Type} (isLeaf : α → Bool) (isNode : α → α → α → Bool)
    (ss : List (TreeBBStep α)) (hv : treeBBValid isLeaf isNode [] ss = true) :
    ∀ (u : BinDerivTree (α × Nat)) (k₀ : Nat), k₀ ≤ ss.length →
      u ∈ treeBBForestState ss k₀ →
      ∀ (e : Nat), e < u.root.2 → liveInTree u (treeBBForestState ss e) = 0 →
      ∃ t, e < t ∧ t ≤ u.root.2 ∧ strahlerRank u ≤ liveInTree u (treeBBForestState ss t)
  | .leaf (v, c), k₀, hk₀, hu, e, he, _ => by
      have hint := (forestState_mem_interval isLeaf isNode ss hv k₀ hk₀ (.leaf (v, c)) hu).1
      have hcLe : c ≤ k₀ := (forestState_spec isLeaf isNode ss hv k₀ hk₀).2.2.1
        _ hu c (mem_idTreeSubIds_root _) |>.2
      exact ⟨c, he, le_refl c, liveInTree_pos_of_mem (hint c (le_refl c) hcLe)⟩
  | .node (v, c) L R, k₀, hk₀, hu, e, he, he0 => by
      dsimp only [BinDerivTree.root] at he
      have hmem := forestState_mem_interval isLeaf isNode ss hv k₀ hk₀ (.node (v, c) L R) hu
      have hcSpec := (forestState_spec isLeaf isNode ss hv k₀ hk₀).2.2.1
        _ hu c (mem_idTreeSubIds_root _)
      have hcPos : 1 ≤ c := hcSpec.1
      have hcLe : c ≤ k₀ := hcSpec.2
      have hcs := hmem.2 v c L R rfl
      have hLmem := hcs.1; have hRmem := hcs.2.1; have hLRne := hcs.2.2
      have hcSubLt : c - 1 < ss.length := by omega
      have hdisj : ∀ z ∈ idTreeSubIds L, z ∉ idTreeSubIds R :=
        forestState_disjoint_root_sub isLeaf isNode ss hv (c - 1) (Nat.le_of_lt hcSubLt) hLmem hRmem hLRne
      have heLt : e ≤ c - 1 := by omega
      have heLe : e ≤ ss.length := by omega
      have hsplitE := liveInTree_node_split isLeaf isNode ss hv v c L R hdisj e (by omega) heLe
      rw [he0] at hsplitE
      have heL0 : liveInTree L (treeBBForestState ss e) = 0 := by omega
      have heR0 : liveInTree R (treeBBForestState ss e) = 0 := by omega
      let PL : Nat → Bool := fun t => decide (1 ≤ liveInTree L (treeBBForestState ss t))
      let PR : Nat → Bool := fun t => decide (1 ≤ liveInTree R (treeBBForestState ss t))
      have hPL0 : PL 0 = false := by simp [PL, liveInTree, treeBBForestState]
      have hPR0 : PR 0 = false := by simp [PR, liveInTree, treeBBForestState]
      let eL := lastZeroNat PL (c - 1)
      let eR := lastZeroNat PR (c - 1)
      have hsL := lastZeroNat_spec PL (c - 1) hPL0
      have hsR := lastZeroNat_spec PR (c - 1) hPR0
      have he_le_eL : e ≤ eL := hsL.2.2.2 e heLt (by simp [PL, heL0])
      have he_le_eR : e ≤ eR := hsR.2.2.2 e heLt (by simp [PR, heR0])
      have hL1 : 1 ≤ liveInTree L (treeBBForestState ss (c - 1)) := liveInTree_pos_of_mem hLmem
      have hR1 : 1 ≤ liveInTree R (treeBBForestState ss (c - 1)) := liveInTree_pos_of_mem hRmem
      have heL_lt_c1 : eL < c - 1 := by
        have hle : eL ≤ c - 1 := hsL.1
        by_contra hge
        have hEq : eL = c - 1 := by omega
        have hpf : PL eL = false := hsL.2.1
        rw [hEq] at hpf; simp [PL] at hpf; omega
      have heR_lt_c1 : eR < c - 1 := by
        have hle : eR ≤ c - 1 := hsR.1
        by_contra hge
        have hEq : eR = c - 1 := by omega
        have hpf : PR eR = false := hsR.2.1
        rw [hEq] at hpf; simp [PR] at hpf; omega
      have hLint := forestState_mem_interval isLeaf isNode ss hv (c - 1) (Nat.le_of_lt hcSubLt) L hLmem
      have hRint := forestState_mem_interval isLeaf isNode ss hv (c - 1) (Nat.le_of_lt hcSubLt) R hRmem
      have hLrootLe : L.root.2 ≤ c - 1 :=
        ((forestState_spec isLeaf isNode ss hv (c - 1) (Nat.le_of_lt hcSubLt)).2.2.1
          L hLmem L.root.2 (mem_idTreeSubIds_root L)).2
      have hRrootLe : R.root.2 ≤ c - 1 :=
        ((forestState_spec isLeaf isNode ss hv (c - 1) (Nat.le_of_lt hcSubLt)).2.2.1
          R hRmem R.root.2 (mem_idTreeSubIds_root R)).2
      have heL_lt_root : eL < L.root.2 := by
        by_contra hge
        have hleL : eL ≤ c - 1 := hsL.1
        have hmemL := hLint.1 eL (by omega) hleL
        have hpf : PL eL = false := hsL.2.1
        have hposL := liveInTree_pos_of_mem hmemL
        simp [PL] at hpf; omega
      have heR_lt_root : eR < R.root.2 := by
        by_contra hge
        have hleR : eR ≤ c - 1 := hsR.1
        have hmemR := hRint.1 eR (by omega) hleR
        have hpf : PR eR = false := hsR.2.1
        have hposR := liveInTree_pos_of_mem hmemR
        simp [PR] at hpf; omega
      have heL0' : liveInTree L (treeBBForestState ss eL) = 0 := by
        have hpf : PL eL = false := hsL.2.1
        simp [PL] at hpf; omega
      have heR0' : liveInTree R (treeBBForestState ss eR) = 0 := by
        have hpf : PR eR = false := hsR.2.1
        simp [PR] at hpf; omega
      have hL_succ : 1 ≤ liveInTree L (treeBBForestState ss (eL + 1)) := by
        have hpt := hsL.2.2.1 (eL + 1) (Nat.lt_succ_self _) heL_lt_c1
        simpa [PL] using hpt
      have hR_succ : 1 ≤ liveInTree R (treeBBForestState ss (eR + 1)) := by
        have hpt := hsR.2.2.1 (eR + 1) (Nat.lt_succ_self _) heR_lt_c1
        simpa [PR] using hpt
      have hdlL := liveInTree_zero_to_pos_is_download isLeaf isNode ss hv (c - 1)
        (Nat.le_of_lt hcSubLt) L hLmem eL heL_lt_c1 heL0' hL_succ
      have hdlR := liveInTree_zero_to_pos_is_download isLeaf isNode ss hv (c - 1)
        (Nat.le_of_lt hcSubLt) R hRmem eR heR_lt_c1 heR0' hR_succ
      have heLR_ne : eL ≠ eR := fun heq => by
        obtain ⟨x1, hx1, hm1⟩ := hdlL
        obtain ⟨x2, hx2, hm2⟩ := hdlR
        rw [heq] at hm1
        exact hdisj (eR + 1) hm1 hm2
      obtain ⟨tL, htL1, htL2, hstrL⟩ := strahler_le_max_liveIn isLeaf isNode ss hv L (c - 1)
        (Nat.le_of_lt hcSubLt) hLmem eL heL_lt_root heL0'
      obtain ⟨tR, htR1, htR2, hstrR⟩ := strahler_le_max_liveIn isLeaf isNode ss hv R (c - 1)
        (Nat.le_of_lt hcSubLt) hRmem eR heR_lt_root heR0'
      have hsplitL := liveInTree_node_split isLeaf isNode ss hv v c L R hdisj tL
        (by omega) (by omega)
      have hsplitR := liveInTree_node_split isLeaf isNode ss hv v c L R hdisj tR
        (by omega) (by omega)
      by_cases horder : eL < eR
      · have htR_gt_eL : eL < tR := Nat.lt_trans horder htR1
        have htR_le_c1 : tR ≤ c - 1 := Nat.le_trans htR2 hRrootLe
        have hLlive_tR : 1 ≤ liveInTree L (treeBBForestState ss tR) := by
          have hpt := hsL.2.2.1 tR htR_gt_eL htR_le_c1
          simpa [PL] using hpt
        have hu_tL : strahlerRank L ≤ liveInTree (.node (v, c) L R) (treeBBForestState ss tL) := by
          omega
        have hu_tR : 1 + strahlerRank R ≤ liveInTree (.node (v, c) L R) (treeBBForestState ss tR) := by
          omega
        by_cases hpick : liveInTree (.node (v, c) L R) (treeBBForestState ss tL) ≤
            liveInTree (.node (v, c) L R) (treeBBForestState ss tR)
        · refine ⟨tR, by omega, by dsimp only [BinDerivTree.root]; omega, ?_⟩
          dsimp only [strahlerRank]; split <;> omega
        · refine ⟨tL, by omega, by dsimp only [BinDerivTree.root]; omega, ?_⟩
          dsimp only [strahlerRank]; split <;> omega
      · have horder' : eR < eL := by omega
        have htL_gt_eR : eR < tL := Nat.lt_trans horder' htL1
        have htL_le_c1 : tL ≤ c - 1 := Nat.le_trans htL2 hLrootLe
        have hRlive_tL : 1 ≤ liveInTree R (treeBBForestState ss tL) := by
          have hpt := hsR.2.2.1 tL htL_gt_eR htL_le_c1
          simpa [PR] using hpt
        have hu_tL : 1 + strahlerRank L ≤ liveInTree (.node (v, c) L R) (treeBBForestState ss tL) := by
          omega
        have hu_tR : strahlerRank R ≤ liveInTree (.node (v, c) L R) (treeBBForestState ss tR) := by
          omega
        by_cases hpick : liveInTree (.node (v, c) L R) (treeBBForestState ss tL) ≤
            liveInTree (.node (v, c) L R) (treeBBForestState ss tR)
        · refine ⟨tR, by omega, by dsimp only [BinDerivTree.root]; omega, ?_⟩
          dsimp only [strahlerRank]; split <;> omega
        · refine ⟨tL, by omega, by dsimp only [BinDerivTree.root]; omega, ?_⟩
          dsimp only [strahlerRank]; split <;> omega

/-- Extract the existence of an underlying valid `BinDerivTree` witnessing `goal` from any
`TreeBBDeriv`, together with its creation-tagged ghost `IdTree` in the final forest. -/
private theorem existsGhostTree {α : Type} {isLeaf : α → Bool} {isNode : α → α → α → Bool}
    {goal : α} (π : TreeBBDeriv isLeaf isNode goal) :
    ∃ u : BinDerivTree (α × Nat),
      u ∈ treeBBForestState π.steps π.steps.length ∧ u.root.1 = goal ∧
      (u.map Prod.fst).isValid isLeaf isNode = true := by
  have hspec := forestState_spec isLeaf isNode π.steps π.valid π.steps.length (le_refl _)
  have hgoal := π.derives_goal
  rw [← List.take_length (l := π.steps), ← hspec.1] at hgoal
  obtain ⟨u, hu, hroot⟩ := List.mem_map.mp hgoal
  exact ⟨u, hu, hroot, hspec.2.1 u hu⟩

/-- **Esteban–Torán Strahler Lower Bound (`strahler_lower_bound_treeBlackboard`,
`[propext, Quot.sound]`):** every valid `TreeBBDeriv` deriving `goal` realizes an explicit
valid `BinDerivTree α` derivation `t` of `goal` whose Strahler rank is at most
`π.formulaSpace`. -/
theorem strahler_lower_bound_treeBlackboard {α : Type} {isLeaf : α → Bool}
    {isNode : α → α → α → Bool} {goal : α} (π : TreeBBDeriv isLeaf isNode goal) :
    ∃ t : BinDerivTree α,
      t.isValid isLeaf isNode = true ∧
      t.root = goal ∧
      strahlerRank t ≤ π.formulaSpace := by
  obtain ⟨u, hu, hroot, hval⟩ := existsGhostTree π
  have huPos : 1 ≤ u.root.2 :=
    (forestState_spec isLeaf isNode π.steps π.valid π.steps.length (le_refl _)).2.2.1
      u hu u.root.2 (mem_idTreeSubIds_root u) |>.1
  have huLe : u.root.2 ≤ π.steps.length :=
    (forestState_spec isLeaf isNode π.steps π.valid π.steps.length (le_refl _)).2.2.1
      u hu u.root.2 (mem_idTreeSubIds_root u) |>.2
  have he0 : liveInTree u (treeBBForestState π.steps 0) = 0 := rfl
  obtain ⟨k, _, hk2, hlive⟩ := strahler_le_max_liveIn isLeaf isNode π.steps π.valid
    u π.steps.length (le_refl _) hu 0 huPos he0
  have hkLe : k ≤ π.steps.length := Nat.le_trans hk2 huLe
  have hspecK := forestState_spec isLeaf isNode π.steps π.valid k hkLe
  have hmemTr := treeBBRun_take_mem_trace [] π.steps k hkLe
  have hlenEq : (treeBBForestState π.steps k).length = (treeBBRun [] (π.steps.take k)).length := by
    rw [← hspecK.1, List.length_map]
  have hsp : (treeBBRun [] (π.steps.take k)).length ≤ π.formulaSpace :=
    mem_le_bbTraceMax List.length hmemTr
  have hliveLe := liveInTree_le_length u (treeBBForestState π.steps k)
  refine ⟨u.map Prod.fst, hval, by simpa [BinDerivTree.map_root] using hroot, ?_⟩
  rw [strahlerRank_map]
  omega

/-- Peak trace configuration under `scheduleBinTree` actually achieves `p.length + strahlerRank t`. -/
private theorem scheduleBinTree_peak {α : Type} (isLeaf : α → Bool) (isNode : α → α → α → Bool) :
    ∀ (t : BinDerivTree α) (p : List α), t.isValid isLeaf isNode = true →
      ∃ m ∈ treeBBTrace p (scheduleBinTree p.length t), m.length = p.length + strahlerRank t
  | .leaf v, p, _ =>
      ⟨p ++ [v], by simp [scheduleBinTree, treeBBTrace, TreeBBStep.next], by simp [strahlerRank]⟩
  | .node v l r, p, ht => by
      simp only [BinDerivTree.isValid, Bool.and_eq_true] at ht
      rcases ht with ⟨⟨hlv, hrv⟩, _⟩
      dsimp only [scheduleBinTree]
      split
      case isTrue hlt =>
        obtain ⟨m, hm, hlen⟩ := scheduleBinTree_peak isLeaf isNode r p hrv
        have hmAll : m ∈ treeBBTrace p (scheduleBinTree p.length r ++
            scheduleBinTree (p.length + 1) l ++ [.infer (p.length + 1) p.length v]) := by
          rw [List.append_assoc]
          exact mem_treeBBTrace_append_left p _ _ hm
        have hstr : strahlerRank (.node v l r) = strahlerRank r := by
          simp only [strahlerRank, Nat.ne_of_lt hlt, ↓reduceIte,
            Nat.max_eq_right (Nat.le_of_lt hlt)]
        exact ⟨m, hmAll, hlen.trans (by rw [hstr])⟩
      case isFalse hlt =>
        have hspecL := scheduleBinTree_spec isLeaf isNode l p hlv
        by_cases heq : strahlerRank l = strahlerRank r
        · have hlen1 : (p ++ [l.root]).length = p.length + 1 := by simp
          obtain ⟨m, hm, hlen⟩ := scheduleBinTree_peak isLeaf isNode r (p ++ [l.root]) hrv
          rw [hlen1] at hm hlen
          rw [← hspecL.2.1] at hm
          have hmAll : m ∈ treeBBTrace p (scheduleBinTree p.length l ++
              scheduleBinTree (p.length + 1) r ++ [.infer p.length (p.length + 1) v]) :=
            mem_treeBBTrace_append_left p _ _ (mem_treeBBTrace_append_right p _ _ hm)
          have hstr : strahlerRank (.node v l r) = strahlerRank r + 1 := by
            simp only [strahlerRank, heq, ↓reduceIte]
          exact ⟨m, hmAll, by rw [hlen, hstr]; omega⟩
        · have hgt : strahlerRank r < strahlerRank l := by omega
          obtain ⟨m, hm, hlen⟩ := scheduleBinTree_peak isLeaf isNode l p hlv
          have hmAll : m ∈ treeBBTrace p (scheduleBinTree p.length l ++
              scheduleBinTree (p.length + 1) r ++ [.infer p.length (p.length + 1) v]) := by
            rw [List.append_assoc]
            exact mem_treeBBTrace_append_left p _ _ hm
          have hstr : strahlerRank (.node v l r) = strahlerRank l := by
            simp only [strahlerRank, heq, ↓reduceIte, Nat.max_eq_left (Nat.le_of_lt hgt)]
          exact ⟨m, hmAll, hlen.trans (by rw [hstr])⟩

/-- **Exact Esteban–Torán Tree-Like Space Equivalence (`treeLike_formula_space_eq_strahler`,
`[propext, Quot.sound]`):**
1. *(Schedule / Upper Bound)* Every valid `BinDerivTree α` `t` compiles to a `TreeBBDeriv`
   of formula space **literally equal** to `strahlerRank t` (at most `Nat.log2 t.leaves + 1`).
2. *(Optimality / Lower Bound)* Every `TreeBBDeriv` deriving `goal` embeds a valid
   `BinDerivTree α` deriving `goal` with `strahlerRank t ≤ π.formulaSpace`. -/
theorem treeLike_formula_space_eq_strahler {α : Type} (isLeaf : α → Bool)
    (isNode : α → α → α → Bool) :
    (∀ t : BinDerivTree α, t.isValid isLeaf isNode = true →
      ∃ π : TreeBBDeriv isLeaf isNode t.root,
        π.formulaSpace = strahlerRank t ∧
        π.stepTime = t.nodeCount) ∧
    (∀ (goal : α) (π : TreeBBDeriv isLeaf isNode goal),
      ∃ t : BinDerivTree α, t.isValid isLeaf isNode = true ∧ t.root = goal ∧
        strahlerRank t ≤ π.formulaSpace) := by
  refine ⟨fun t ht => ?_, fun _ π => strahler_lower_bound_treeBlackboard π⟩
  let r := treeProof_scheduled_in_strahler_space isLeaf isNode t ht
  obtain ⟨m, hm, hmlen⟩ := scheduleBinTree_peak isLeaf isNode t [] ht
  simp only [List.length_nil, Nat.zero_add] at hm hmlen
  have hge : strahlerRank t ≤ r.1.formulaSpace :=
    calc strahlerRank t = m.length := hmlen.symm
      _ ≤ r.1.formulaSpace := mem_le_bbTraceMax List.length hm
  exact ⟨r.1, Nat.le_antisymm r.2.2.1 hge, r.2.1⟩

/-! ## Section 4: Logarithmic Tree-Space Simulation for `TreeFregeProof` & `TreeResProof` -/

private theorem range_append_two_nodup (n : Nat) : (List.range n ++ [n + 2]).Nodup := by
  rw [List.nodup_append]
  refine ⟨List.nodup_range, List.nodup_singleton _, fun x hx y hy heq => ?_⟩
  subst heq
  simp only [List.mem_singleton] at hy
  rw [List.mem_range] at hx
  omega

private theorem map_getD_range_append {α : Type} (p xs : List α) (d : α) :
    (List.range p.length).map (fun i => (p ++ xs).getD i d) = p := by
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    simp only [List.length_map, List.length_range] at hk1
    simp only [List.getElem_map, List.getElem_range]
    rw [bb_list_getD_append_left p xs hk1 d, bb_list_getD_eq_getElem p hk1 d]

/-- Forgetful conversion of a Hilbert `TreeFregeProof φ` to its underlying `BinDerivTree BForm`. -/
def treeFregeToBinTree : {φ : BForm} → TreeFregeProof φ → BinDerivTree BForm
  | _, .ax a => .leaf a.formula
  | ψ, .mp d₁ d₂ => .node ψ (treeFregeToBinTree d₁) (treeFregeToBinTree d₂)

/-- The root label of `treeFregeToBinTree π` is its proved formula `φ`. -/
theorem treeFregeToBinTree_root :
    ∀ {φ : BForm} (π : TreeFregeProof φ), (treeFregeToBinTree π).root = φ
  | _, .ax _ => rfl
  | _, .mp _ _ => rfl

/-- Leaf count of `treeFregeToBinTree π` never exceeds total tree symbol size `π.treeSize`. -/
theorem treeFregeToBinTree_leaves_le_treeSize :
    ∀ {φ : BForm} (π : TreeFregeProof φ), (treeFregeToBinTree π).leaves ≤ π.treeSize
  | _, .ax a => by simpa [treeFregeToBinTree, BinDerivTree.leaves, TreeFregeProof.treeSize]
      using a.formula.bSize_pos
  | _, .mp d₁ d₂ => by
      have ih1 := treeFregeToBinTree_leaves_le_treeSize d₁
      have ih2 := treeFregeToBinTree_leaves_le_treeSize d₂
      simp only [treeFregeToBinTree, BinDerivTree.leaves, TreeFregeProof.treeSize]
      omega

/-- Node count of `treeFregeToBinTree π` never exceeds total tree symbol size `π.treeSize`. -/
theorem treeFregeToBinTree_nodeCount_le_treeSize :
    ∀ {φ : BForm} (π : TreeFregeProof φ), (treeFregeToBinTree π).nodeCount ≤ π.treeSize
  | _, .ax a => by simpa [treeFregeToBinTree, BinDerivTree.nodeCount, TreeFregeProof.treeSize]
      using a.formula.bSize_pos
  | ψ, .mp d₁ d₂ => by
      have ih1 := treeFregeToBinTree_nodeCount_le_treeSize d₁
      have ih2 := treeFregeToBinTree_nodeCount_le_treeSize d₂
      have hpos := ψ.bSize_pos
      simp only [treeFregeToBinTree, BinDerivTree.nodeCount, TreeFregeProof.treeSize]
      omega

/-- Strahler-optimal blackboard schedule compiling `TreeFregeProof φ` into `FregeBBStep`s. -/
def scheduleTreeFrege (off : Nat) : {φ : BForm} → TreeFregeProof φ → List FregeBBStep
  | _, .ax a => [.ax a]
  | ψ, .mp d₁ d₂ =>
      let t₁ := treeFregeToBinTree d₁
      let t₂ := treeFregeToBinTree d₂
      let keep := List.range off ++ [off + 2]
      if strahlerRank t₁ < strahlerRank t₂ then
        scheduleTreeFrege off d₂ ++ scheduleTreeFrege (off + 1) d₁ ++
          [.mp (off + 1) off ψ, .erase keep]
      else
        scheduleTreeFrege off d₁ ++ scheduleTreeFrege (off + 1) d₂ ++
          [.mp off (off + 1) ψ, .erase keep]

/-- Step length bound `≤ 2 * (treeFregeToBinTree π).nodeCount`. -/
theorem scheduleTreeFrege_length_le :
    ∀ (off : Nat) {φ : BForm} (π : TreeFregeProof φ),
      (scheduleTreeFrege off π).length ≤ 2 * (treeFregeToBinTree π).nodeCount
  | _, _, .ax _ => by simp [scheduleTreeFrege, treeFregeToBinTree, BinDerivTree.nodeCount]
  | off, _, .mp d₁ d₂ => by
      have ih1 := scheduleTreeFrege_length_le off d₁
      have ih2 := scheduleTreeFrege_length_le (off + 1) d₂
      have ih1' := scheduleTreeFrege_length_le (off + 1) d₁
      have ih2' := scheduleTreeFrege_length_le off d₂
      dsimp only [scheduleTreeFrege, treeFregeToBinTree, BinDerivTree.nodeCount]
      split
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega

private theorem scheduleTreeFrege_spec :
    ∀ {φ : BForm} (π : TreeFregeProof φ) (p : List BForm),
      fregeBBValid [] p (scheduleTreeFrege p.length π) = true ∧
      fregeBBRun p (scheduleTreeFrege p.length π) = p ++ [φ] ∧
      ∀ m ∈ fregeBBTrace p (scheduleTreeFrege p.length π),
        m.length ≤ p.length + strahlerRank (treeFregeToBinTree π) + 1
  | _, .ax a, p => by
      refine ⟨by simp [scheduleTreeFrege, fregeBBValid, FregeBBStep.isValid],
        by simp [scheduleTreeFrege, fregeBBRun, FregeBBStep.next], fun m hm => ?_⟩
      simp only [scheduleTreeFrege, fregeBBTrace, FregeBBStep.next, List.mem_cons,
        List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · simp [treeFregeToBinTree, strahlerRank]; omega
      · simp [treeFregeToBinTree, strahlerRank]
  | ψ, .mp (φ := φ) d₁ d₂, p => by
      let t₁ := treeFregeToBinTree d₁
      let t₂ := treeFregeToBinTree d₂
      let keep := List.range p.length ++ [p.length + 2]
      have hkeepND : decide keep.Nodup = true := decide_eq_true (range_append_two_nodup p.length)
      have hkeepAll : ∀ cfg : List BForm, cfg.length = p.length + 3 →
          keep.all (fun i => decide (i < cfg.length)) = true := by
        intro cfg hcfg
        rw [List.all_eq_true]
        intro i hi
        simp only [keep, List.mem_append, List.mem_range, List.mem_singleton] at hi
        rw [decide_eq_true_eq]
        rcases hi with hi | rfl <;> omega
      have hkeepNext : ∀ a b : BForm,
          (FregeBBStep.erase keep).next (p ++ [a, b, ψ]) = p ++ [ψ] := by
        intro a b
        dsimp only [FregeBBStep.next, keep]
        rw [List.map_append, List.map_singleton]
        have h1 : (p ++ [a, b, ψ]).getD (p.length + 2) .bot = ψ := by
          have h' : p ++ [a, b, ψ] = (p ++ [a, b]) ++ [ψ] := by simp
          rw [h', show p.length + 2 = (p ++ [a, b]).length by simp,
            bb_list_getD_append_self_nil (p ++ [a, b]) ψ BForm.bot]
        rw [map_getD_range_append p [a, b, ψ] .bot, h1]
      dsimp only [scheduleTreeFrege]
      split
      case isTrue hlt =>
        have ih2 := scheduleTreeFrege_spec d₂ p
        have hlen1 : (p ++ [φ]).length = p.length + 1 := by simp
        have ih1 := scheduleTreeFrege_spec d₁ (p ++ [φ])
        rw [hlen1] at ih1
        let s₂ := scheduleTreeFrege p.length d₂
        let s₁ := scheduleTreeFrege (p.length + 1) d₁
        let sMP := FregeBBStep.mp (p.length + 1) p.length ψ
        let sEr := FregeBBStep.erase keep
        let xs := p ++ [φ, φ.imp ψ]
        have hrun12 : fregeBBRun p (s₂ ++ s₁) = xs := by
          rw [fregeBBRun_append, ih2.2.1, ih1.2.1, List.append_assoc]; rfl
        have hmpVal : sMP.isValid [] xs = true := by
          have hi : xs[p.length + 1]? = some (φ.imp ψ) := by
            have h' : xs = (p ++ [φ]) ++ [φ.imp ψ] := by simp [xs]
            rw [h', List.getElem?_append_right (by simp)]
            simp
          have hj : xs[p.length]? = some φ := by
            rw [List.getElem?_append_right (by simp)]
            simp
          simp only [sMP, FregeBBStep.isValid, hi, hj, and_self, decide_true]
        have hvalAll : fregeBBValid [] p (s₂ ++ s₁ ++ [sMP, sEr]) = true := by
          rw [fregeBBValid_append, fregeBBValid_append, fregeBBRun_append, ih2.1, ih2.2.1, ih1.1]
          have heq12 : fregeBBRun (p ++ [φ]) s₁ = p ++ [φ, φ.imp ψ] := by
            rw [ih1.2.1, List.append_assoc]; rfl
          rw [heq12]
          dsimp only [fregeBBValid]
          change (sMP.isValid [] xs && (sEr.isValid [] (sMP.next xs) && true)) = true
          rw [hmpVal]; dsimp only [sEr, sMP, xs, FregeBBStep.next, FregeBBStep.isValid]
          have hlen3 : (p ++ [φ, φ.imp ψ] ++ [ψ]).length = p.length + 3 := by simp
          rw [hkeepND, hkeepAll _ hlen3]; rfl
        have hrunAll : fregeBBRun p (s₂ ++ s₁ ++ [sMP, sEr]) = p ++ [ψ] := by
          rw [fregeBBRun_append, hrun12]
          simp only [fregeBBRun, FregeBBStep.next, xs, List.append_assoc, List.cons_append,
            List.nil_append]
          exact hkeepNext φ (φ.imp ψ)
        refine ⟨hvalAll, hrunAll, fun m hm => ?_⟩
        have hne : strahlerRank (treeFregeToBinTree d₁) ≠
            strahlerRank (treeFregeToBinTree d₂) := Nat.ne_of_lt hlt
        have hstr : strahlerRank (treeFregeToBinTree (.mp d₁ d₂)) =
            strahlerRank (treeFregeToBinTree d₂) := by
          simp only [treeFregeToBinTree, strahlerRank, hne, ↓reduceIte,
            Nat.max_eq_right (Nat.le_of_lt hlt)]
        rw [hstr]
        have hr1 := strahlerRank_pos (treeFregeToBinTree d₁)
        have hr2 := strahlerRank_pos (treeFregeToBinTree d₂)
        have h2 : 2 ≤ strahlerRank (treeFregeToBinTree d₂) := by omega
        rcases mem_fregeBBTrace_append p (s₂ ++ s₁) [sMP, sEr] hm with h12 | h34
        · rcases mem_fregeBBTrace_append p s₂ s₁ h12 with ha | hb
          · exact ih2.2.2 m ha
          · rw [ih2.2.1] at hb; have hb' := ih1.2.2 m hb; omega
        · rw [hrun12] at h34
          simp only [fregeBBTrace, FregeBBStep.next, sMP, sEr, xs, List.append_assoc,
            List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h34
          rcases h34 with rfl | rfl | rfl
          · simp; omega
          · simp; omega
          · have hln : (List.map (fun i => (p ++ [φ, φ.imp ψ, ψ]).getD i .bot) keep).length =
                (p ++ [ψ]).length := by
              simpa [FregeBBStep.next, List.append_assoc] using congrArg List.length (hkeepNext φ (φ.imp ψ))
            rw [hln]; simp only [List.length_append, List.length_singleton]; omega
      case isFalse hlt =>
        have ih1 := scheduleTreeFrege_spec d₁ p
        have hlen1 : (p ++ [φ.imp ψ]).length = p.length + 1 := by simp
        have ih2 := scheduleTreeFrege_spec d₂ (p ++ [φ.imp ψ])
        rw [hlen1] at ih2
        let s₁ := scheduleTreeFrege p.length d₁
        let s₂ := scheduleTreeFrege (p.length + 1) d₂
        let sMP := FregeBBStep.mp p.length (p.length + 1) ψ
        let sEr := FregeBBStep.erase keep
        let xs := p ++ [φ.imp ψ, φ]
        have hrun12 : fregeBBRun p (s₁ ++ s₂) = xs := by
          rw [fregeBBRun_append, ih1.2.1, ih2.2.1, List.append_assoc]; rfl
        have hmpVal : sMP.isValid [] xs = true := by
          have hi : xs[p.length]? = some (φ.imp ψ) := by
            rw [List.getElem?_append_right (by simp)]; simp
          have hj : xs[p.length + 1]? = some φ := by
            have h' : xs = (p ++ [φ.imp ψ]) ++ [φ] := by simp [xs]
            rw [h', List.getElem?_append_right (by simp)]; simp
          simp only [sMP, FregeBBStep.isValid, hi, hj, and_self, decide_true]
        have hvalAll : fregeBBValid [] p (s₁ ++ s₂ ++ [sMP, sEr]) = true := by
          rw [fregeBBValid_append, fregeBBValid_append, fregeBBRun_append, ih1.1, ih1.2.1, ih2.1]
          have heq12 : fregeBBRun (p ++ [φ.imp ψ]) s₂ = p ++ [φ.imp ψ, φ] := by
            rw [ih2.2.1, List.append_assoc]; rfl
          rw [heq12]
          dsimp only [fregeBBValid]
          change (sMP.isValid [] xs && (sEr.isValid [] (sMP.next xs) && true)) = true
          rw [hmpVal]; dsimp only [sEr, sMP, xs, FregeBBStep.next, FregeBBStep.isValid]
          have hlen3 : (p ++ [φ.imp ψ, φ] ++ [ψ]).length = p.length + 3 := by simp
          rw [hkeepND, hkeepAll _ hlen3]; rfl
        have hrunAll : fregeBBRun p (s₁ ++ s₂ ++ [sMP, sEr]) = p ++ [ψ] := by
          rw [fregeBBRun_append, hrun12]
          simp only [fregeBBRun, FregeBBStep.next, sMP, sEr, xs, List.append_assoc,
            List.cons_append, List.nil_append]
          exact hkeepNext (φ.imp ψ) φ
        refine ⟨hvalAll, hrunAll, fun m hm => ?_⟩
        have hlPos := strahlerRank_pos (treeFregeToBinTree d₁)
        have hrPos := strahlerRank_pos (treeFregeToBinTree d₂)
        have hge : strahlerRank (treeFregeToBinTree d₂) ≤
            strahlerRank (treeFregeToBinTree d₁) := Nat.le_of_not_lt hlt
        have hstrL : strahlerRank (treeFregeToBinTree d₁) ≤
            strahlerRank (treeFregeToBinTree (.mp d₁ d₂)) := by
          dsimp only [treeFregeToBinTree, strahlerRank]; split <;> omega
        have hstrR : 1 + strahlerRank (treeFregeToBinTree d₂) ≤
            strahlerRank (treeFregeToBinTree (.mp d₁ d₂)) := by
          dsimp only [treeFregeToBinTree, strahlerRank]; split <;> omega
        have h2 : 2 ≤ strahlerRank (treeFregeToBinTree (.mp d₁ d₂)) := by omega
        rcases mem_fregeBBTrace_append p (s₁ ++ s₂) [sMP, sEr] hm with h12 | h34
        · rcases mem_fregeBBTrace_append p s₁ s₂ h12 with ha | hb
          · have ha' := ih1.2.2 m ha; omega
          · rw [ih1.2.1] at hb; have hb' := ih2.2.2 m hb; omega
        · rw [hrun12] at h34
          simp only [fregeBBTrace, FregeBBStep.next, sMP, sEr, xs, List.append_assoc,
            List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h34
          rcases h34 with rfl | rfl | rfl
          · simp; omega
          · simp; omega
          · have hln : (List.map (fun i => (p ++ [φ.imp ψ, φ, ψ]).getD i .bot) keep).length =
                (p ++ [ψ]).length := by
              simpa [FregeBBStep.next, List.append_assoc] using
                congrArg List.length (hkeepNext (φ.imp ψ) φ)
            rw [hln]; simp only [List.length_append, List.length_singleton]; omega

/-- **Esteban–Torán Logarithmic Space for Tree-Like Frege (`treeFrege_space_le_log_size`,
`[propext, Quot.sound]`):** every `TreeFregeProof φ` compiles to a `FregeBlackboardDeriv [] φ`
with `formulaSpace ≤ slotFormulaSpace ≤ strahlerRank + 1 ≤ Nat.log2 π.treeSize + 2`
and step count `≤ 2 * π.treeSize`. -/
def treeFrege_space_le_log_size {φ : BForm} (π : TreeFregeProof φ) :
    { b : FregeBlackboardDeriv [] φ //
      b.formulaSpace ≤ b.slotFormulaSpace ∧
      b.slotFormulaSpace ≤ strahlerRank (treeFregeToBinTree π) + 1 ∧
      b.slotFormulaSpace ≤ Nat.log2 π.treeSize + 2 ∧
      b.stepTime ≤ 2 * π.treeSize } := by
  have hspec := scheduleTreeFrege_spec π []
  simp only [List.length_nil, List.nil_append, Nat.zero_add] at hspec
  let b : FregeBlackboardDeriv [] φ :=
    { steps := scheduleTreeFrege 0 π
      valid := hspec.1
      derives_goal := by rw [hspec.2.1]; exact List.mem_singleton.mpr rfl }
  have hslot : b.slotFormulaSpace ≤ strahlerRank (treeFregeToBinTree π) + 1 :=
    bbTraceMax_le List.length (fregeBBTrace [] b.steps) _ hspec.2.2
  have hstrLog : strahlerRank (treeFregeToBinTree π) ≤ Nat.log2 π.treeSize + 1 := by
    have hpow := two_pow_strahlerRank_sub_one_le_leaves (treeFregeToBinTree π)
    have hlv : (treeFregeToBinTree π).leaves ≤ π.treeSize := treeFregeToBinTree_leaves_le_treeSize π
    have hpos : 1 ≤ π.treeSize := Nat.le_trans (BinDerivTree.leaves_pos _) hlv
    have hlg := pow_two_le_imp_le_log2 (strahlerRank (treeFregeToBinTree π) - 1) π.treeSize hpos
      (Nat.le_trans hpow hlv)
    have hrp := strahlerRank_pos (treeFregeToBinTree π)
    omega
  have htime : b.stepTime ≤ 2 * π.treeSize := by
    have h1 := scheduleTreeFrege_length_le 0 π
    have h2 := treeFregeToBinTree_nodeCount_le_treeSize π
    dsimp only [b, FregeBlackboardDeriv.stepTime]; omega
  exact ⟨b, b.formulaSpace_le_slot, hslot, by omega, htime⟩

/-- Forgetful conversion of a `TreeResTree n` into `BinDerivTree (Clause n)`. -/
def treeResToBinTree {n : Nat} : TreeResTree n → BinDerivTree (Clause n)
  | .leaf c => .leaf c
  | .resolve _ c l r => .node c (treeResToBinTree l) (treeResToBinTree r)

/-- `treeResToBinTree` preserves leaf count (`leaves`) and total node count (`nodeCount = size`). -/
theorem treeResToBinTree_counts {n : Nat} :
    ∀ t : TreeResTree n,
      (treeResToBinTree t).leaves = t.leaves ∧ (treeResToBinTree t).nodeCount = t.size
  | .leaf _ => ⟨rfl, rfl⟩
  | .resolve _ _ l r => by
      have ihl := treeResToBinTree_counts l
      have ihr := treeResToBinTree_counts r
      simp [treeResToBinTree, BinDerivTree.leaves, BinDerivTree.nodeCount,
        TreeResTree.leaves, TreeResTree.size, ihl.1, ihl.2, ihr.1, ihr.2]

/-- Strahler-optimal blackboard Resolution schedule compiling `TreeResTree n` to `ResSpaceStep`. -/
def scheduleTreeRes {n : Nat} (off : Nat) : TreeResTree n → List (ResSpaceStep n)
  | .leaf c => [.axiomClause c]
  | .resolve v c l r =>
      let tl := treeResToBinTree l
      let tr := treeResToBinTree r
      let keep := List.range off ++ [off + 2]
      if strahlerRank tl < strahlerRank tr then
        scheduleTreeRes off r ++ scheduleTreeRes (off + 1) l ++
          [.resolve v (off + 1) off c, .erase keep]
      else
        scheduleTreeRes off l ++ scheduleTreeRes (off + 1) r ++
          [.resolve v off (off + 1) c, .erase keep]

/-- Step length bound `≤ 2 * t.size`. -/
theorem scheduleTreeRes_length_le {n : Nat} :
    ∀ (off : Nat) (t : TreeResTree n), (scheduleTreeRes off t).length ≤ 2 * t.size
  | _, .leaf _ => by simp [scheduleTreeRes, TreeResTree.size]
  | off, .resolve _ _ l r => by
      have ihl := scheduleTreeRes_length_le off l
      have ihr := scheduleTreeRes_length_le (off + 1) r
      have ihl' := scheduleTreeRes_length_le (off + 1) l
      have ihr' := scheduleTreeRes_length_le off r
      dsimp only [scheduleTreeRes, TreeResTree.size]
      split
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega

private theorem scheduleTreeRes_spec {n : Nat} (cnf : CNF n) :
    ∀ (t : TreeResTree n) (p : List (Clause n)), t.isValid cnf = true →
      resSpaceValid cnf p (scheduleTreeRes p.length t) = true ∧
      resSpaceRun p (scheduleTreeRes p.length t) = p ++ [t.rootClause] ∧
      ∀ m ∈ resSpaceTrace p (scheduleTreeRes p.length t),
        m.length ≤ p.length + strahlerRank (treeResToBinTree t) + 1
  | .leaf c, p, ht => by
      dsimp only [TreeResTree.isValid] at ht
      refine ⟨by simp [scheduleTreeRes, resSpaceValid, ResSpaceStep.isValid, ht],
        by simp [scheduleTreeRes, resSpaceRun, ResSpaceStep.next, TreeResTree.rootClause], fun m hm => ?_⟩
      simp only [scheduleTreeRes, resSpaceTrace, ResSpaceStep.next, List.mem_cons,
        List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl
      · simp [treeResToBinTree, strahlerRank]; omega
      · simp [treeResToBinTree, strahlerRank]
  | .resolve v c l r, p, ht => by
      simp only [TreeResTree.isValid, Bool.and_eq_true] at ht
      rcases ht with ⟨⟨⟨⟨⟨hlv, hrv⟩, hvL⟩, hvR⟩, hsubL⟩, hsubR⟩
      let tl := treeResToBinTree l
      let tr := treeResToBinTree r
      let keep := List.range p.length ++ [p.length + 2]
      have hkeepND : decide keep.Nodup = true := decide_eq_true (range_append_two_nodup p.length)
      have hkeepAll : ∀ cfg : List (Clause n), cfg.length = p.length + 3 →
          keep.all (fun i => decide (i < cfg.length)) = true := by
        intro cfg hcfg
        rw [List.all_eq_true]
        intro i hi
        simp only [keep, List.mem_append, List.mem_range, List.mem_singleton] at hi
        rw [decide_eq_true_eq]
        rcases hi with hi | rfl <;> omega
      have hkeepNext : ∀ a b : Clause n,
          (ResSpaceStep.erase keep).next (p ++ [a, b, c]) = p ++ [c] := by
        intro a b
        dsimp only [ResSpaceStep.next, keep]
        rw [List.map_append, List.map_singleton]
        have h1 : (p ++ [a, b, c]).getD (p.length + 2) [] = c := by
          have h' : p ++ [a, b, c] = (p ++ [a, b]) ++ [c] := by simp
          rw [h', show p.length + 2 = (p ++ [a, b]).length by simp,
            bb_list_getD_append_self_nil _ _ []]
        rw [map_getD_range_append p [a, b, c] [], h1]
      dsimp only [scheduleTreeRes]
      split
      case isTrue hlt =>
        have ihr := scheduleTreeRes_spec cnf r p hrv
        have hlen1 : (p ++ [r.rootClause]).length = p.length + 1 := by simp
        have ihl := scheduleTreeRes_spec cnf l (p ++ [r.rootClause]) hlv
        rw [hlen1] at ihl
        let sR := scheduleTreeRes p.length r
        let sL := scheduleTreeRes (p.length + 1) l
        let sRes := ResSpaceStep.resolve v (p.length + 1) p.length c
        let sEr : ResSpaceStep n := .erase keep
        let xs := p ++ [r.rootClause, l.rootClause]
        have hrun12 : resSpaceRun p (sR ++ sL) = xs := by
          rw [resSpaceRun_append, ihr.2.1, ihl.2.1, List.append_assoc]; rfl
        have hresVal : sRes.isValid cnf xs = true := by
          have hiL : xs[p.length + 1]? = some l.rootClause := by
            have h' : xs = (p ++ [r.rootClause]) ++ [l.rootClause] := by simp [xs]
            rw [h', List.getElem?_append_right (by simp)]; simp
          have hiR : xs[p.length]? = some r.rootClause := by
            rw [List.getElem?_append_right (by simp)]; simp
          simp only [sRes, ResSpaceStep.isValid, hiL, hiR, hvL, hvR, hsubL, hsubR, Bool.and_self]
        have hvalAll : resSpaceValid cnf p (sR ++ sL ++ [sRes, sEr]) = true := by
          rw [resSpaceValid_append, resSpaceValid_append, resSpaceRun_append, ihr.1, ihr.2.1, ihl.1]
          have heq12 : resSpaceRun (p ++ [r.rootClause]) sL = p ++ [r.rootClause, l.rootClause] := by
            rw [ihl.2.1, List.append_assoc]; rfl
          rw [heq12]
          dsimp only [resSpaceValid]
          change (sRes.isValid cnf xs && (sEr.isValid cnf (sRes.next xs) && true)) = true
          rw [hresVal]; dsimp only [sEr, sRes, xs, ResSpaceStep.next, ResSpaceStep.isValid]
          have hlen3 : (p ++ [r.rootClause, l.rootClause] ++ [c]).length = p.length + 3 := by simp
          rw [hkeepND, hkeepAll _ hlen3]; rfl
        have hrunAll : resSpaceRun p (sR ++ sL ++ [sRes, sEr]) = p ++ [c] := by
          rw [resSpaceRun_append, hrun12]
          simp only [resSpaceRun, ResSpaceStep.next, sRes, sEr, xs, List.append_assoc,
            List.cons_append, List.nil_append]
          exact hkeepNext r.rootClause l.rootClause
        refine ⟨hvalAll, hrunAll, fun m hm => ?_⟩
        have hne : strahlerRank (treeResToBinTree l) ≠ strahlerRank (treeResToBinTree r) :=
          Nat.ne_of_lt hlt
        have hstr : strahlerRank (treeResToBinTree (.resolve v c l r)) =
            strahlerRank (treeResToBinTree r) := by
          simp only [treeResToBinTree, strahlerRank, hne, ↓reduceIte,
            Nat.max_eq_right (Nat.le_of_lt hlt)]
        rw [hstr]
        have hr1 := strahlerRank_pos (treeResToBinTree l)
        have hr2 := strahlerRank_pos (treeResToBinTree r)
        have h2 : 2 ≤ strahlerRank (treeResToBinTree r) := by omega
        rcases mem_resSpaceTrace_append p (sR ++ sL) [sRes, sEr] hm with h12 | h34
        · rcases mem_resSpaceTrace_append p sR sL h12 with ha | hb
          · exact ihr.2.2 m ha
          · rw [ihr.2.1] at hb; have hb' := ihl.2.2 m hb; omega
        · rw [hrun12] at h34
          simp only [resSpaceTrace, ResSpaceStep.next, sRes, sEr, xs, List.append_assoc,
            List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h34
          rcases h34 with rfl | rfl | rfl
          · simp; omega
          · simp; omega
          · have hln :
                (List.map (fun i => (p ++ [r.rootClause, l.rootClause, c]).getD i []) keep).length =
                (p ++ [c]).length := by
              simpa [ResSpaceStep.next, List.append_assoc] using
                congrArg List.length (hkeepNext r.rootClause l.rootClause)
            rw [hln]; simp only [List.length_append, List.length_singleton]; omega
      case isFalse hlt =>
        have ihl := scheduleTreeRes_spec cnf l p hlv
        have hlen1 : (p ++ [l.rootClause]).length = p.length + 1 := by simp
        have ihr := scheduleTreeRes_spec cnf r (p ++ [l.rootClause]) hrv
        rw [hlen1] at ihr
        let sL := scheduleTreeRes p.length l
        let sR := scheduleTreeRes (p.length + 1) r
        let sRes := ResSpaceStep.resolve v p.length (p.length + 1) c
        let sEr : ResSpaceStep n := .erase keep
        let xs := p ++ [l.rootClause, r.rootClause]
        have hrun12 : resSpaceRun p (sL ++ sR) = xs := by
          rw [resSpaceRun_append, ihl.2.1, ihr.2.1, List.append_assoc]; rfl
        have hresVal : sRes.isValid cnf xs = true := by
          have hiL : xs[p.length]? = some l.rootClause := by
            rw [List.getElem?_append_right (by simp)]; simp
          have hiR : xs[p.length + 1]? = some r.rootClause := by
            have h' : xs = (p ++ [l.rootClause]) ++ [r.rootClause] := by simp [xs]
            rw [h', List.getElem?_append_right (by simp)]; simp
          simp only [sRes, ResSpaceStep.isValid, hiL, hiR, hvL, hvR, hsubL, hsubR, Bool.and_self]
        have hvalAll : resSpaceValid cnf p (sL ++ sR ++ [sRes, sEr]) = true := by
          rw [resSpaceValid_append, resSpaceValid_append, resSpaceRun_append, ihl.1, ihl.2.1, ihr.1]
          have heq12 : resSpaceRun (p ++ [l.rootClause]) sR = p ++ [l.rootClause, r.rootClause] := by
            rw [ihr.2.1, List.append_assoc]; rfl
          rw [heq12]
          dsimp only [resSpaceValid]
          change (sRes.isValid cnf xs && (sEr.isValid cnf (sRes.next xs) && true)) = true
          rw [hresVal]; dsimp only [sEr, sRes, xs, ResSpaceStep.next, ResSpaceStep.isValid]
          have hlen3 : (p ++ [l.rootClause, r.rootClause] ++ [c]).length = p.length + 3 := by simp
          rw [hkeepND, hkeepAll _ hlen3]; rfl
        have hrunAll : resSpaceRun p (sL ++ sR ++ [sRes, sEr]) = p ++ [c] := by
          rw [resSpaceRun_append, hrun12]
          simp only [resSpaceRun, ResSpaceStep.next, sRes, sEr, xs, List.append_assoc,
            List.cons_append, List.nil_append]
          exact hkeepNext l.rootClause r.rootClause
        refine ⟨hvalAll, hrunAll, fun m hm => ?_⟩
        have hlPos := strahlerRank_pos (treeResToBinTree l)
        have hrPos := strahlerRank_pos (treeResToBinTree r)
        have hge : strahlerRank (treeResToBinTree r) ≤ strahlerRank (treeResToBinTree l) :=
          Nat.le_of_not_lt hlt
        have hstrL : strahlerRank (treeResToBinTree l) ≤
            strahlerRank (treeResToBinTree (.resolve v c l r)) := by
          dsimp only [treeResToBinTree, strahlerRank]; split <;> omega
        have hstrR : 1 + strahlerRank (treeResToBinTree r) ≤
            strahlerRank (treeResToBinTree (.resolve v c l r)) := by
          dsimp only [treeResToBinTree, strahlerRank]; split <;> omega
        have h2 : 2 ≤ strahlerRank (treeResToBinTree (.resolve v c l r)) := by omega
        rcases mem_resSpaceTrace_append p (sL ++ sR) [sRes, sEr] hm with h12 | h34
        · rcases mem_resSpaceTrace_append p sL sR h12 with ha | hb
          · have ha' := ihl.2.2 m ha; omega
          · rw [ihl.2.1] at hb; have hb' := ihr.2.2 m hb; omega
        · rw [hrun12] at h34
          simp only [resSpaceTrace, ResSpaceStep.next, sRes, sEr, xs, List.append_assoc,
            List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h34
          rcases h34 with rfl | rfl | rfl
          · simp; omega
          · simp; omega
          · have hln :
                (List.map (fun i => (p ++ [l.rootClause, r.rootClause, c]).getD i []) keep).length =
                (p ++ [c]).length := by
              simpa [ResSpaceStep.next, List.append_assoc] using
                congrArg List.length (hkeepNext l.rootClause r.rootClause)
            rw [hln]; simp only [List.length_append, List.length_singleton]; omega

/-- **Esteban–Torán Logarithmic Clause Space for Tree-Resolution (`treeRes_space_le_log_size`,
`[propext, Quot.sound]`):** every `TreeResProof cnf` compiles to a `ResSpaceProof cnf` of
clause space `≤ strahlerRank (treeResToBinTree π.tree) + 1 ≤ Nat.log2 π.tree.leaves + 2`
and step count `≤ 2 * π.tree.size`. -/
def treeRes_space_le_log_size {n : Nat} {cnf : CNF n} (π : TreeResProof cnf) :
    { b : ResSpaceProof cnf //
      resClauseSpace b ≤ strahlerRank (treeResToBinTree π.tree) + 1 ∧
      resClauseSpace b ≤ Nat.log2 π.tree.leaves + 2 ∧
      resClauseSpace b ≤ Nat.log2 π.tree.size + 2 ∧
      b.steps.length ≤ 2 * π.tree.size } := by
  have hspec := scheduleTreeRes_spec cnf π.tree [] π.valid
  simp only [List.length_nil, List.nil_append, Nat.zero_add] at hspec
  let b : ResSpaceProof cnf :=
    { steps := scheduleTreeRes 0 π.tree
      valid := hspec.1
      derives_nil := by rw [hspec.2.1, π.root_nil]; exact List.mem_singleton.mpr rfl }
  have hcl : resClauseSpace b ≤ strahlerRank (treeResToBinTree π.tree) + 1 := by
    apply resTraceClauseSpace_le
    intro m hm
    exact Nat.le_trans (cfgResClauseSpace_le_length m) (hspec.2.2 m hm)
  have hcnt := treeResToBinTree_counts π.tree
  have hlogL : strahlerRank (treeResToBinTree π.tree) ≤ Nat.log2 π.tree.leaves + 1 := by
    rw [← hcnt.1]; exact strahlerRank_le_log2_leaves (treeResToBinTree π.tree)
  have hlogS : strahlerRank (treeResToBinTree π.tree) ≤ Nat.log2 π.tree.size + 1 := by
    rw [← hcnt.2]; exact strahlerRank_le_log2_nodeCount (treeResToBinTree π.tree)
  exact ⟨b, hcl, by omega, by omega, scheduleTreeRes_length_le 0 π.tree⟩

/-! ## Section 5: Tight Logarithmic Lower Bound on Complete Binary Trees -/

/-- Leaf axiom predicate for complete binary derivation trees of target height `k`:
only height-`0` nodes `(0, idx)` with `idx < 2 ^ k` are valid leaves. -/
def completeIsLeaf (k : Nat) (x : Nat × Nat) : Bool :=
  decide (x.1 = 0 ∧ x.2 < 2 ^ k)

/-- Binary heap-indexing inference predicate forcing left child `(h, 2 * idx)` and right
child `(h, 2 * idx + 1)` for every parent `(h + 1, idx)`. -/
def completeIsNode (l r p : Nat × Nat) : Bool :=
  decide (l.1 = r.1 ∧ p.1 = l.1 + 1 ∧ l.2 = 2 * p.2 ∧ r.2 = 2 * p.2 + 1)

/-- Canonical complete binary derivation tree rooted at `(h, idx)` with `2 ^ h` leaves. -/
def completeTreeAt : Nat → Nat → BinDerivTree (Nat × Nat)
  | 0, idx => .leaf (0, idx)
  | h + 1, idx => .node (h + 1, idx) (completeTreeAt h (2 * idx)) (completeTreeAt h (2 * idx + 1))

private theorem completeTreeAt_root :
    ∀ (h idx : Nat), (completeTreeAt h idx).root = (h, idx)
  | 0, _ => rfl
  | _ + 1, _ => rfl

private theorem completeTreeAt_leaves :
    ∀ (h idx : Nat), (completeTreeAt h idx).leaves = 2 ^ h
  | 0, _ => rfl
  | h + 1, idx => by
      simp only [completeTreeAt, BinDerivTree.leaves, completeTreeAt_leaves h, Nat.pow_succ,
        Nat.mul_two]

private theorem completeTreeAt_strahler :
    ∀ (h idx : Nat), strahlerRank (completeTreeAt h idx) = h + 1
  | 0, _ => rfl
  | h + 1, idx => by
      simp only [completeTreeAt, strahlerRank, completeTreeAt_strahler h, ↓reduceIte]

private theorem completeTreeAt_valid (k : Nat) :
    ∀ (h idx : Nat), idx < 2 ^ (k - h) → h ≤ k →
      (completeTreeAt h idx).isValid (completeIsLeaf k) completeIsNode = true
  | 0, idx, hidx, _ => by
      simp only [completeTreeAt, BinDerivTree.isValid, completeIsLeaf, decide_eq_true_eq]
      exact ⟨trivial, by simpa using hidx⟩
  | h + 1, idx, hidx, hle => by
      have hksub : k - (h + 1) + 1 = k - h := by omega
      have hidx' : 2 * idx < 2 ^ (k - h) ∧ 2 * idx + 1 < 2 ^ (k - h) := by
        rw [← hksub, Nat.pow_succ, Nat.mul_two]; omega
      have ihl := completeTreeAt_valid k h (2 * idx) hidx'.1 (by omega)
      have ihr := completeTreeAt_valid k h (2 * idx + 1) hidx'.2 (by omega)
      simp [completeTreeAt, BinDerivTree.isValid, ihl, ihr, completeIsNode, completeTreeAt_root]

private theorem completeTree_unique_strahler (k : Nat) :
    ∀ (t : BinDerivTree (Nat × Nat)) (h idx : Nat),
      t.isValid (completeIsLeaf k) completeIsNode = true → t.root = (h, idx) →
      strahlerRank t = h + 1 ∧ t.leaves = 2 ^ h
  | .leaf v, h, idx, hv, hroot => by
      simp only [BinDerivTree.root] at hroot; subst hroot
      simp only [BinDerivTree.isValid, completeIsLeaf, decide_eq_true_eq] at hv
      rw [hv.1]; exact ⟨rfl, rfl⟩
  | .node v l r, h, idx, hv, hroot => by
      simp only [BinDerivTree.root] at hroot; subst hroot
      simp only [BinDerivTree.isValid, Bool.and_eq_true, completeIsNode, decide_eq_true_eq] at hv
      rcases hv with ⟨⟨hlv, hrv⟩, ⟨hlr, hph, hl2, hr2⟩⟩
      cases h with
      | zero => simp at hph
      | succ h' =>
          have hl1 : l.root.1 = h' := by omega
          have hr1 : r.root.1 = h' := by omega
          have hlroot : l.root = (h', 2 * idx) := Prod.ext hl1 hl2
          have hrroot : r.root = (h', 2 * idx + 1) := Prod.ext hr1 hr2
          have ihl := completeTree_unique_strahler k l h' (2 * idx) hlv hlroot
          have ihr := completeTree_unique_strahler k r h' (2 * idx + 1) hrv hrroot
          simp [strahlerRank, BinDerivTree.leaves, ihl.1, ihr.1, ihl.2, ihr.2, Nat.pow_succ, Nat.mul_two]

private theorem log2_pow_two : ∀ k : Nat, Nat.log2 (2 ^ k) = k
  | 0 => by decide
  | k + 1 => by
      have hge : 2 ≤ 2 ^ (k + 1) := by
        rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := k); omega
      rw [Nat.log2_def]
      split
      · have hdiv : 2 ^ (k + 1) / 2 = 2 ^ k := by rw [Nat.pow_succ, Nat.mul_div_cancel _ (by decide)]
        rw [hdiv, log2_pow_two k]
      · omega

/-- **Tight Logarithmic Lower Bound on Complete Binary Trees
(`completeBinaryTree_requires_log_treeSpace`, `[propext, Quot.sound]`):**
1. *(Exact Lower Bound)* Every valid `TreeBBDeriv (completeIsLeaf k) completeIsNode (k, 0)`
   must use blackboard formula space at least `k + 1 = Nat.log2 (2 ^ k) + 1`.
2. *(Exact Upper Bound)* `completeTreeAt k 0` compiles to a valid `TreeBBDeriv` on `2 ^ k`
   leaves attaining `formulaSpace = k + 1 = Nat.log2 (2 ^ k) + 1`. -/
theorem completeBinaryTree_requires_log_treeSpace (k : Nat) :
    (∀ π : TreeBBDeriv (completeIsLeaf k) completeIsNode (k, 0),
      k + 1 ≤ π.formulaSpace ∧ Nat.log2 (2 ^ k) + 1 ≤ π.formulaSpace) ∧
    (∃ π₀ : TreeBBDeriv (completeIsLeaf k) completeIsNode (k, 0),
      π₀.formulaSpace = k + 1 ∧ π₀.formulaSpace = Nat.log2 (2 ^ k) + 1 ∧
      (completeTreeAt k 0).leaves = 2 ^ k) := by
  refine ⟨fun π => ?_, ?_⟩
  · obtain ⟨t, ht, hroot, hsp⟩ := strahler_lower_bound_treeBlackboard π
    have hu := completeTree_unique_strahler k t k 0 ht hroot
    rw [hu.1] at hsp
    exact ⟨hsp, by rw [log2_pow_two k]; exact hsp⟩
  · have hv : (completeTreeAt k 0).isValid (completeIsLeaf k) completeIsNode = true :=
      completeTreeAt_valid k k 0 (by simp) (le_refl k)
    obtain ⟨π₀, hsp, _⟩ := (treeLike_formula_space_eq_strahler
      (completeIsLeaf k) completeIsNode).1 (completeTreeAt k 0) hv
    rw [← completeTreeAt_root k 0]
    rw [completeTreeAt_strahler k 0] at hsp
    exact ⟨π₀, hsp, by rw [log2_pow_two k]; exact hsp, completeTreeAt_leaves k 0⟩

/-- Concrete Hilbert `TreeFregeProof` witnessing complete-binary-tree Strahler rank `k + 1`
with `2 ^ (k + 1) - 1` leaves (so `strahlerRank = Nat.log2 leaves + 1 = k + 1`). -/
def completeFregeProof : Nat → TreeFregeProof (.imp .bot .bot)
  | 0 => .ax (.axBotE .bot)
  | k + 1 =>
      let t := completeFregeProof k
      .mp (.mp (.ax (.axK (.imp .bot .bot) (.imp .bot .bot))) t) t

/-- Exact Strahler rank `k + 1` and leaf count `2 ^ (k + 1) - 1` (hence
`strahlerRank = Nat.log2 leaves + 1 = k + 1`) for `completeFregeProof k`. -/
theorem completeFregeProof_strahler_and_leaves :
    ∀ k : Nat,
      strahlerRank (treeFregeToBinTree (completeFregeProof k)) = k + 1 ∧
      (treeFregeToBinTree (completeFregeProof k)).leaves = 2 ^ (k + 1) - 1 ∧
      Nat.log2 (treeFregeToBinTree (completeFregeProof k)).leaves + 1 = k + 1
  | 0 => by
      dsimp only [completeFregeProof, treeFregeToBinTree, FregeAxiom.formula, strahlerRank,
        BinDerivTree.leaves]
      exact ⟨rfl, rfl, by decide⟩
  | k + 1 => by
      have ih := completeFregeProof_strahler_and_leaves k
      have hleaf : (treeFregeToBinTree (completeFregeProof (k + 1))).leaves = 2 ^ (k + 2) - 1 := by
        dsimp only [completeFregeProof, treeFregeToBinTree, BinDerivTree.leaves]
        rw [ih.2.1]
        have hp : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
        rw [Nat.pow_succ 2 (k + 1), Nat.mul_two]
        omega
      have hrank : strahlerRank (treeFregeToBinTree (completeFregeProof (k + 1))) = k + 2 := by
        simp only [completeFregeProof, treeFregeToBinTree, strahlerRank, ih.1]
        cases k with
        | zero => rfl
        | succ k' =>
            have hne1 : 1 ≠ k' + 2 := by omega
            have hmax1 : max 1 (k' + 2) = k' + 2 := Nat.max_eq_right (by omega)
            simp only [hne1, ↓reduceIte, hmax1]
      have hlog : Nat.log2 (2 ^ (k + 2) - 1) = k + 1 := by
        have hlo : 2 ^ (k + 1) ≤ 2 ^ (k + 2) - 1 := by
          have hp : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow
          rw [Nat.pow_succ 2 (k + 1), Nat.mul_two]; omega
        have hhi : 2 ^ (k + 2) - 1 < 2 ^ (k + 2) := by
          have hp : 1 ≤ 2 ^ (k + 2) := Nat.one_le_two_pow; omega
        have hge : k + 1 ≤ Nat.log2 (2 ^ (k + 2) - 1) :=
          pow_two_le_imp_le_log2 (k + 1) (2 ^ (k + 2) - 1)
            (Nat.le_trans Nat.one_le_two_pow hlo) hlo
        have hle : Nat.log2 (2 ^ (k + 2) - 1) ≤ k + 1 := by
          have hp : 1 ≤ 2 ^ (k + 2) - 1 := Nat.le_trans Nat.one_le_two_pow hlo
          have hltLog := log2_lt_of_lt_pow_two (k + 2) (2 ^ (k + 2) - 1) hp hhi
          omega
        omega
      exact ⟨hrank, hleaf, by rw [hleaf, hlog]⟩

end PNP.EstebanToranStrahlerTreeSpace
