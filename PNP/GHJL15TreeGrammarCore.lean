/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Nodup
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ranked Tree Straight-Line Programs, `TreeBiSection`, and DAG Size Bounds (`GHJL 2015`)

This module formalizes the core combinatorial foundations of Moses Ganardi, Danny Hucke, Artur Jeż,
Markus Lohrey, and Eric Noeth, *Constructing Small Tree Grammars and Small Circuits for Formulas*
(*FSTTCS 2014*, LIPIcs 29:457–468, `doi:10.4230/lipics.fsttcs.2014.457`; *JCSS* 86:136–158, 2017,
`doi:10.1016/j.jcss.2016.12.007`; `arXiv:1407.4286v3`), restricted to purely combinatorial bounds
without logspace or Turing-machine models:

1. **Ranked Ordered Trees & Valid Patterns (`RTree`, `PatCtx`, `composeAt`):**
   - Parameterized ordered trees whose size `|t|` excludes parameter leaves, preorder parameter
     lists `paramList`, valid pattern predicate `IsValid`, canonical renumbering `renumberParams`,
     single-slot composition `composeAt`, and one-hole pattern contexts `PatCtx`.
2. **Tree Counting Bound (`Lemma 2`):**
   - Catalan-free balanced-parenthesis + preorder-label injection proving that any finite set `S`
     of parameter-free trees with `1 ≤ |t| ≤ n` over an alphabet of size `σ` satisfies
     `3 * S.card ≤ 4 * (4 * σ) ^ n`, and for full binary trees with `≤ k` leaves,
     `S.card ≤ (16 * σ ^ 2) ^ k`.
3. **Balanced Splitting (`Lemma 6`) & Ruzzo Rank-Reduction Splitting:**
   - Pure-`ℕ` proof of `Lemma 6` (`|t| ≤ 2 * (r + 2) * |sub|` and `(r + 2) * |sub| ≤ (r + 1) * |t|`)
     for arbitrary max arity `r ≥ 1`, paired with Ruzzo's minimal-`≥ 2`-parameter split reducing
     rank `r + 1` patterns to two patterns of rank `≤ r`.
4. **Minimal DAG Size of Weakly Balanced Binary Trees (`Theorem 10`):**
   - Pure-`ℕ` proof for any rational balance factor `β = 1 / q` (`q ≥ 1`) via `(q + 1)^i / q^i`
     unary-chain growth (including explicit `q = 7`, `8^15 ≥ 7^16` for binary `TreeBiSection` and
     general `ℓ(q) = q * (Nat.log 2 q + 1)`), recording the explicit `4c` top-tree factor and
     guarded `k = max 1 (Nat.log d n / 2)`.
5. **Chomsky-Normal-Form TSLPs, Modified Derivation Trees (`DerivLabel`), & `Lemma 8`:**
   - Acyclic `CNFTSLP`, exact congruence of isomorphic subtrees in `D_t^*` (`Lemma 8`), and
     constructive minimal-DAG compaction `compactDerivToCNFTSLP` preserving evaluation, depth,
     slot validity, and exact minimal DAG size.
-/

set_option autoImplicit false

namespace PNP.GHJL15TreeGrammarCore

open scoped BigOperators

/-! ## Section 1: Pure-`ℕ` Arithmetic & Logarithm Utilities -/

/-- Pure-`ℕ` Bernoulli inequality: `(q + 1) ^ m ≥ q ^ m + m * q ^ (m - 1)` for `m ≥ 1`. -/
theorem pow_succ_ge_bernoulli (q : Nat) :
    ∀ m : Nat, 1 ≤ m → q ^ m + m * q ^ (m - 1) ≤ (q + 1) ^ m
  | 0, hm => by omega
  | 1, _ => by simp
  | m + 2, _ => by
    have ih := pow_succ_ge_bernoulli q (m + 1) (by omega)
    simp only [Nat.add_sub_cancel] at ih
    have hmul : (q + 1) * (q ^ (m + 1) + (m + 1) * q ^ m) ≤ (q + 1) ^ (m + 2) := by
      conv_rhs => rw [pow_succ']
      exact Nat.mul_le_mul_left (q + 1) ih
    have h1 : q ^ (m + 2) = q * q ^ (m + 1) := by rw [pow_succ']
    have h2 : q ^ (m + 1) = q * q ^ m := by rw [pow_succ']
    have hexp :
        q ^ (m + 2) + (m + 2) * q ^ (m + 1) ≤ (q + 1) * (q ^ (m + 1) + (m + 1) * q ^ m) := by
      have hid : (q + 1) * (q ^ (m + 1) + (m + 1) * q ^ m) =
          q * q ^ (m + 1) + (m + 2) * q ^ (m + 1) + (m + 1) * q ^ m := by
        rw [h2]; ring
      rw [h1, hid]
      omega
    exact le_trans hexp hmul

/-- Doubling step: for every `q ≥ 1`, `2 * q ^ q ≤ (q + 1) ^ q`. -/
theorem two_mul_pow_le_succ_pow {q : Nat} (hq : 1 ≤ q) : 2 * q ^ q ≤ (q + 1) ^ q := by
  have hb := pow_succ_ge_bernoulli q q hq
  have hqpow : q * q ^ (q - 1) = q ^ q := by
    have h1 : q ^ q = q ^ (q - 1 + 1) := by rw [Nat.sub_add_cancel hq]
    rw [h1, pow_succ']
  linarith

/-- Explicit pure-`ℕ` exponent `ℓ(q) = q * (Nat.log 2 q + 1)` satisfying
`q ^ (ℓ + 1) ≤ (q + 1) ^ ℓ` for every `q ≥ 1`. -/
def balanceChainStep (q : Nat) : Nat :=
  q * (Nat.log 2 q + 1)

/-- For every `q ≥ 1`, `q ^ (balanceChainStep q + 1) ≤ (q + 1) ^ balanceChainStep q`. -/
theorem pow_le_succ_pow_balanceChainStep {q : Nat} (hq : 1 ≤ q) :
    q ^ (balanceChainStep q + 1) ≤ (q + 1) ^ balanceChainStep q := by
  unfold balanceChainStep
  set b := Nat.log 2 q + 1
  have h2b : q ≤ 2 ^ b := le_of_lt (Nat.lt_pow_succ_log_self (by omega : 1 < 2) q)
  have hstep : 2 * q ^ q ≤ (q + 1) ^ q := two_mul_pow_le_succ_pow hq
  have hpow : (2 * q ^ q) ^ b ≤ ((q + 1) ^ q) ^ b := Nat.pow_le_pow_left hstep b
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
  have hqmul : q ^ (q * b + 1) = q * q ^ (q * b) := by rw [pow_succ']
  rw [hqmul]
  exact le_trans (Nat.mul_le_mul_right _ h2b) hpow

/-- Sharp `q = 7` constant for binary `TreeBiSection` (`β = 1/7`): `7 ^ 16 ≤ 8 ^ 15`. -/
theorem seven_pow_16_le_eight_pow_15 : 7 ^ 16 ≤ 8 ^ 15 := by decide

/-- For every `s ≥ 1`, `(s + 1) ^ 2 ≤ 16 ^ s`. -/
theorem sq_succ_le_sixteen_pow : ∀ s : Nat, 1 ≤ s → (s + 1) ^ 2 ≤ 16 ^ s
  | 0, hs => by omega
  | 1, _ => by decide
  | s + 2, _ => by
    have ih := sq_succ_le_sixteen_pow (s + 1) (by omega)
    have h1 : (s + 3) ^ 2 ≤ 4 * (s + 2) ^ 2 := by nlinarith
    have h2 : 4 * 16 ^ (s + 1) ≤ 16 ^ (s + 2) := by
      conv_rhs => rw [pow_succ']
      omega
    exact le_trans h1 (le_trans (Nat.mul_le_mul_left 4 ih) h2)

/-- For any base `d ≥ 16` and any `n : Nat`, `Nat.log d n ≤ Nat.sqrt n`. -/
theorem log_le_sqrt_of_ge_16 {d : Nat} (hd : 16 ≤ d) (n : Nat) : Nat.log d n ≤ Nat.sqrt n := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hs : 1 ≤ Nat.sqrt n := by
      rw [Nat.le_sqrt]
      omega
    have hlt : n < (Nat.sqrt n + 1) ^ 2 := by
      simpa [sq] using Nat.lt_succ_sqrt n
    have hpow : (Nat.sqrt n + 1) ^ 2 ≤ d ^ Nat.sqrt n :=
      le_trans (sq_succ_le_sixteen_pow (Nat.sqrt n) hs) (Nat.pow_le_pow_left hd _)
    exact le_of_lt (Nat.log_lt_of_lt_pow hn (lt_of_lt_of_le hlt hpow))

/-- For any base `d ≥ 16` and any `n : Nat`, `Nat.sqrt n * Nat.log d n ≤ n`. -/
theorem sqrt_mul_log_le {d : Nat} (hd : 16 ≤ d) (n : Nat) : Nat.sqrt n * Nat.log d n ≤ n := by
  have h1 : Nat.sqrt n * Nat.log d n ≤ Nat.sqrt n * Nat.sqrt n :=
    Nat.mul_le_mul_left _ (log_le_sqrt_of_ge_16 hd n)
  exact le_trans h1 (Nat.sqrt_le n)

/-- Change-of-base upper bound: if `d ≤ 2 ^ B` with `d ≥ 2`, then
`Nat.log 2 n ≤ 2 * B * max 1 (Nat.log d n)` for all `n`. -/
theorem log2_le_change_base {d B : Nat} (hd : 2 ≤ d) (hB : d ≤ 2 ^ B) (n : Nat) :
    Nat.log 2 n ≤ 2 * B * max 1 (Nat.log d n) := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hlt : n < d ^ (Nat.log d n + 1) := Nat.lt_pow_succ_log_self (by omega) n
    have hpow : d ^ (Nat.log d n + 1) ≤ 2 ^ (B * (Nat.log d n + 1)) := by
      rw [Nat.pow_mul]
      exact Nat.pow_le_pow_left hB _
    have hlog : Nat.log 2 n < B * (Nat.log d n + 1) :=
      Nat.log_lt_of_lt_pow hn (lt_of_lt_of_le hlt hpow)
    have hmax : Nat.log d n + 1 ≤ 2 * max 1 (Nat.log d n) := by omega
    calc
      Nat.log 2 n ≤ B * (Nat.log d n + 1) := le_of_lt hlog
      _ ≤ B * (2 * max 1 (Nat.log d n)) := Nat.mul_le_mul_left B hmax
      _ = 2 * B * max 1 (Nat.log d n) := by ring

/-- Integer ceiling binary logarithm `⌈log₂ n⌉`. -/
def ceilLog2 (n : Nat) : Nat :=
  if n ≤ 1 then 0 else Nat.log 2 (n - 1) + 1

/-- Every `n` satisfies `n ≤ 2 ^ ceilLog2 n`. -/
theorem le_pow_ceilLog2 (n : Nat) : n ≤ 2 ^ ceilLog2 n := by
  unfold ceilLog2
  split_ifs with h
  · simpa using h
  · have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (n - 1)
    omega

/-- `ceilLog2 n ≤ Nat.log 2 n + 1`. -/
theorem ceilLog2_le_log2_succ (n : Nat) : ceilLog2 n ≤ Nat.log 2 n + 1 := by
  unfold ceilLog2
  split_ifs with h
  · omega
  · exact Nat.succ_le_succ (Nat.log_mono_right (by omega))

/-- Characterization: if `n ≤ 2 ^ k`, then `ceilLog2 n ≤ k`. -/
theorem ceilLog2_le_of_le_pow {n k : Nat} (h : n ≤ 2 ^ k) : ceilLog2 n ≤ k := by
  unfold ceilLog2
  split_ifs with hn
  · exact Nat.zero_le _
  · have hk : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp at h; omega
      · exact hk
    have hlt : n - 1 < 2 ^ k := by omega
    have hlog : Nat.log 2 (n - 1) < k := Nat.log_lt_of_lt_pow (by omega) hlt
    omega

/-- Halving bound for `ceilLog2`: for `m ≥ 2`, `ceilLog2 ((m + 1) / 2) + 1 ≤ ceilLog2 m`. -/
theorem ceilLog2_half_add_one_le {m : Nat} (hm : 2 ≤ m) :
    ceilLog2 ((m + 1) / 2) + 1 ≤ ceilLog2 m := by
  have hpos : 1 ≤ ceilLog2 m := by
    unfold ceilLog2
    split_ifs <;> omega
  have hpow := le_pow_ceilLog2 m
  have h2 : 2 ^ ceilLog2 m = 2 * 2 ^ (ceilLog2 m - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hpos]
  have hhalf : (m + 1) / 2 ≤ 2 ^ (ceilLog2 m - 1) := by omega
  have hcle := ceilLog2_le_of_le_pow hhalf
  omega

/-- Monotonicity of `ceilLog2`. -/
theorem ceilLog2_mono {a b : Nat} (h : a ≤ b) : ceilLog2 a ≤ ceilLog2 b := by
  unfold ceilLog2
  split_ifs with ha hb hb
  · exact Nat.le_refl 0
  · exact Nat.zero_le _
  · omega
  · exact Nat.succ_le_succ (Nat.log_mono_right (Nat.sub_le_sub_right h 1))

/-! ## Section 2: Ranked Ordered Trees, Valid Patterns, Renumbering, and `PatCtx` -/

/-- A finite rooted ordered tree over node alphabet `α` with `0`-indexed parameter leaves
`.param idx` (representing `x_{idx + 1}` in term notation). -/
inductive RTree (α : Type) where
  | param (idx : Nat)
  | node (sym : α) (children : List (RTree α))
  deriving Repr

/-- Mutual structural induction principle for `RTree α` and `List (RTree α)`. -/
theorem RTree.ind {α : Type} {P : RTree α → Prop} {Q : List (RTree α) → Prop}
    (hparam : ∀ i, P (.param i))
    (hnode : ∀ f cs, Q cs → P (.node f cs))
    (hnil : Q [])
    (hcons : ∀ t ts, P t → Q ts → Q (t :: ts)) :
    ∀ t, P t
  | .param i => hparam i
  | .node f cs => hnode f cs (indList cs)
where
  -- List companion for `RTree.ind`.
  indList : ∀ cs, Q cs
    | [] => hnil
    | t :: ts => hcons t ts (RTree.ind hparam hnode hnil hcons t) (indList ts)

/-- Computable decidable equality on `RTree α`. -/
def RTree.decEq {α : Type} [DecidableEq α] : (t₁ t₂ : RTree α) → Decidable (t₁ = t₂)
  | .param i, .param j =>
    if h : i = j then isTrue (by subst h; rfl)
    else isFalse (by intro heq; injection heq; exact h ‹_›)
  | .node f cs, .node g ds =>
    if hf : f = g then
      match decEqList cs ds with
      | isTrue hcs => isTrue (by subst hf; subst hcs; rfl)
      | isFalse hcs => isFalse (by intro heq; injection heq; exact hcs ‹_›)
    else isFalse (by intro heq; injection heq; exact hf ‹_›)
  | .param _, .node _ _ => isFalse (by intro h; cases h)
  | .node _ _, .param _ => isFalse (by intro h; cases h)
where
  -- List companion for `RTree.decEq`.
  decEqList : (cs ds : List (RTree α)) → Decidable (cs = ds)
    | [], [] => isTrue rfl
    | t :: ts, u :: us =>
      match RTree.decEq t u, decEqList ts us with
      | isTrue h1, isTrue h2 => isTrue (by subst h1; subst h2; rfl)
      | isFalse h1, _ => isFalse (by intro h; injection h; exact h1 ‹_›)
      | _, isFalse h2 => isFalse (by intro h; injection h; exact h2 ‹_›)
    | [], _ :: _ => isFalse (by intro h; cases h)
    | _ :: _, [] => isFalse (by intro h; cases h)

instance {α : Type} [DecidableEq α] : DecidableEq (RTree α) := RTree.decEq

/-- Number of non-parameter nodes `|t|` in `t` (parameters are excluded per GHJL15 Section 4). -/
def RTree.size {α : Type} : RTree α → Nat
  | .param _ => 0
  | .node _ cs => 1 + sizeList cs
where
  -- Sum of `size` over a list of sibling trees.
  sizeList : List (RTree α) → Nat
    | [] => 0
    | t :: ts => t.size + sizeList ts

/-- Total node count including parameter leaves (weight `|p| + rank(p)` in `BU-Shrink`). -/
def RTree.totalNodes {α : Type} : RTree α → Nat
  | .param _ => 1
  | .node _ cs => 1 + totalNodesList cs
where
  -- Sum of `totalNodes` over a list of sibling trees.
  totalNodesList : List (RTree α) → Nat
    | [] => 0
    | t :: ts => t.totalNodes + totalNodesList ts

/-- Preorder list of parameter indices occurring at parameter leaves of `t`. -/
def RTree.paramList {α : Type} : RTree α → List Nat
  | .param i => [i]
  | .node _ cs => paramListList cs
where
  -- Concatenation of `paramList` across sibling trees.
  paramListList : List (RTree α) → List Nat
    | [] => []
    | t :: ts => t.paramList ++ paramListList ts

/-- Number of parameter occurrences in `t` (equals pattern rank when `t` is valid). -/
def RTree.rank {α : Type} (t : RTree α) : Nat :=
  t.paramList.length

/-- A tree is a valid pattern iff its parameter leaves in depth-first preorder are precisely
`0, 1, ..., rank(t) - 1` without repetition. -/
def RTree.IsValid {α : Type} (t : RTree α) : Prop :=
  t.paramList = List.range t.rank

/-- Maximum branching arity among all non-parameter nodes in `t`. -/
def RTree.maxArity {α : Type} : RTree α → Nat
  | .param _ => 0
  | .node _ cs => max cs.length (maxArityList cs)
where
  -- Maximum `maxArity` over a list of sibling trees.
  maxArityList : List (RTree α) → Nat
    | [] => 0
    | t :: ts => max t.maxArity (maxArityList ts)

/-- Every non-parameter node `f` in `t` has exactly `arity f` children. -/
def RTree.IsRanked {α : Type} (arity : α → Nat) : RTree α → Prop
  | .param _ => True
  | .node f cs => cs.length = arity f ∧ IsRankedList arity cs
where
  -- Pointwise `IsRanked` on a list of sibling trees.
  IsRankedList (arity : α → Nat) : List (RTree α) → Prop
    | [] => True
    | t :: ts => t.IsRanked arity ∧ IsRankedList arity ts

/-- Edge depth of `t` (maximal number of edges from the root to a leaf). -/
def RTree.depth {α : Type} : RTree α → Nat
  | .param _ => 0
  | .node _ [] => 0
  | .node _ (c :: cs) => max c.depth (depthList cs) + 1
where
  -- Maximum `depth` over a list of sibling trees.
  depthList : List (RTree α) → Nat
    | [] => 0
    | t :: ts => max t.depth (depthList ts)

/-- Set of non-parameter node labels occurring in `t`. -/
def RTree.labels {α : Type} [DecidableEq α] : RTree α → Finset α
  | .param _ => ∅
  | .node f cs => insert f (labelsList cs)
where
  -- Union of `labels` over a list of sibling trees.
  labelsList : List (RTree α) → Finset α
    | [] => ∅
    | t :: ts => t.labels ∪ labelsList ts

/-- Exact relation `totalNodes = size + rank`. -/
theorem RTree.totalNodes_eq_size_add_rank {α : Type} (t : RTree α) :
    t.totalNodes = t.size + t.rank := by
  refine RTree.ind
    (P := fun t => t.totalNodes = t.size + t.rank)
    (Q := fun cs => RTree.totalNodes.totalNodesList cs =
      RTree.size.sizeList cs + (RTree.paramList.paramListList cs).length)
    ?_ ?_ ?_ ?_ t
  · intro _; simp [RTree.totalNodes, RTree.size, RTree.rank, RTree.paramList]
  · intro f cs ih
    simp [RTree.totalNodes, RTree.size, RTree.rank, RTree.paramList, ih, Nat.add_assoc]
  · simp [RTree.totalNodes.totalNodesList, RTree.size.sizeList, RTree.paramList.paramListList]
  · intro t ts iht ihts
    simp [RTree.totalNodes.totalNodesList, RTree.size.sizeList, RTree.paramList.paramListList,
      RTree.rank, iht, ihts]
    omega

/-- Helper: `sizeList` distributes over list append. -/
theorem RTree.sizeList_append {α : Type} (xs ys : List (RTree α)) :
    RTree.size.sizeList (xs ++ ys) = RTree.size.sizeList xs + RTree.size.sizeList ys := by
  induction xs with
  | nil => simp [RTree.size.sizeList]
  | cons x xs ih => simp [RTree.size.sizeList, ih, Nat.add_assoc]

/-- Helper: `paramListList` distributes over list append. -/
theorem RTree.paramListList_append {α : Type} (xs ys : List (RTree α)) :
    RTree.paramList.paramListList (xs ++ ys) =
      RTree.paramList.paramListList xs ++ RTree.paramList.paramListList ys := by
  induction xs with
  | nil => simp [RTree.paramList.paramListList]
  | cons x xs ih => simp [RTree.paramList.paramListList, ih, List.append_assoc]

/-- Helper: `maxArityList` distributes over list append. -/
theorem RTree.maxArityList_append {α : Type} (xs ys : List (RTree α)) :
    RTree.maxArity.maxArityList (xs ++ ys) =
      max (RTree.maxArity.maxArityList xs) (RTree.maxArity.maxArityList ys) := by
  induction xs with
  | nil => simp [RTree.maxArity.maxArityList]
  | cons x xs ih => simp [RTree.maxArity.maxArityList, ih, Nat.max_assoc]

/-- Helper: `IsRankedList` distributes over list append. -/
theorem RTree.isRankedList_append {α : Type} (arity : α → Nat) (xs ys : List (RTree α)) :
    RTree.IsRanked.IsRankedList arity (xs ++ ys) ↔
      RTree.IsRanked.IsRankedList arity xs ∧ RTree.IsRanked.IsRankedList arity ys := by
  induction xs with
  | nil => simp [RTree.IsRanked.IsRankedList]
  | cons x xs ih => simp [RTree.IsRanked.IsRankedList, ih, and_assoc]

/-- Helper: `labelsList` distributes over list append. -/
theorem RTree.labelsList_append {α : Type} [DecidableEq α] (xs ys : List (RTree α)) :
    RTree.labels.labelsList (xs ++ ys) =
      RTree.labels.labelsList xs ∪ RTree.labels.labelsList ys := by
  induction xs with
  | nil => simp [RTree.labels.labelsList]
  | cons x xs ih => simp [RTree.labels.labelsList, ih, Finset.union_assoc]

/-- Every node in a tree with `maxArity ≤ 1` has at most one parameter leaf. -/
theorem RTree.rank_le_one_of_maxArity_le_one {α : Type} (t : RTree α) :
    t.maxArity ≤ 1 → t.rank ≤ 1 := by
  refine RTree.ind
    (P := fun t => t.maxArity ≤ 1 → t.rank ≤ 1)
    (Q := fun cs => cs.length ≤ 1 → RTree.maxArity.maxArityList cs ≤ 1 →
      (RTree.paramList.paramListList cs).length ≤ 1)
    ?_ ?_ ?_ ?_ t
  · intro _ _; simp [RTree.rank, RTree.paramList]
  · intro f cs ih hm
    simp only [RTree.maxArity, Nat.max_le] at hm
    exact ih hm.1 hm.2
  · intros; simp [RTree.paramList.paramListList]
  · intro c cs ihc _ hlen hma
    cases cs with
    | nil =>
      simp only [RTree.maxArity.maxArityList, Nat.max_le] at hma
      simpa [RTree.paramList.paramListList, RTree.rank] using ihc hma.1
    | cons _ _ =>
      simp at hlen

/-- Shift every parameter index in `t` upward by `δ`. -/
def RTree.shiftParams {α : Type} (δ : Nat) : RTree α → RTree α
  | .param j => .param (j + δ)
  | .node f cs => .node f (shiftParamsList δ cs)
where
  -- Map `shiftParams δ` over a list of sibling trees.
  shiftParamsList (δ : Nat) : List (RTree α) → List (RTree α)
    | [] => []
    | t :: ts => t.shiftParams δ :: shiftParamsList δ ts

/-- `shiftParams` preserves `size`. -/
theorem RTree.size_shiftParams {α : Type} (δ : Nat) (t : RTree α) :
    (t.shiftParams δ).size = t.size := by
  refine RTree.ind
    (P := fun t => (t.shiftParams δ).size = t.size)
    (Q := fun cs => RTree.size.sizeList (RTree.shiftParams.shiftParamsList δ cs) =
      RTree.size.sizeList cs)
    ?_ ?_ ?_ ?_ t
  · intro _; rfl
  · intro f cs ih; simp [RTree.shiftParams, RTree.size, ih]
  · rfl
  · intro t ts iht ihts; simp [RTree.shiftParams.shiftParamsList, RTree.size.sizeList, iht, ihts]

/-- `shiftParams` maps every index in `paramList` by `(· + δ)`. -/
theorem RTree.paramList_shiftParams {α : Type} (δ : Nat) (t : RTree α) :
    (t.shiftParams δ).paramList = t.paramList.map (· + δ) := by
  refine RTree.ind
    (P := fun t => (t.shiftParams δ).paramList = t.paramList.map (· + δ))
    (Q := fun cs => RTree.paramList.paramListList (RTree.shiftParams.shiftParamsList δ cs) =
      (RTree.paramList.paramListList cs).map (· + δ))
    ?_ ?_ ?_ ?_ t
  · intro _; rfl
  · intro f cs ih; simp [RTree.shiftParams, RTree.paramList, ih]
  · rfl
  · intro t ts iht ihts
    simp [RTree.shiftParams.shiftParamsList, RTree.paramList.paramListList, iht, ihts]

/-- `shiftParams 0` is the identity. -/
theorem RTree.shiftParams_zero {α : Type} (t : RTree α) :
    t.shiftParams 0 = t := by
  refine RTree.ind
    (P := fun t => t.shiftParams 0 = t)
    (Q := fun cs => RTree.shiftParams.shiftParamsList 0 cs = cs)
    ?_ ?_ ?_ ?_ t
  · intro _; simp [RTree.shiftParams]
  · intro f cs ih; simp [RTree.shiftParams, ih]
  · rfl
  · intro t ts iht ihts; simp [RTree.shiftParams.shiftParamsList, iht, ihts]

/-- Composition of `shiftParams`. -/
theorem RTree.shiftParams_shiftParams {α : Type} (δ₁ δ₂ : Nat) (t : RTree α) :
    (t.shiftParams δ₁).shiftParams δ₂ = t.shiftParams (δ₁ + δ₂) := by
  refine RTree.ind
    (P := fun t => (t.shiftParams δ₁).shiftParams δ₂ = t.shiftParams (δ₁ + δ₂))
    (Q := fun cs =>
      RTree.shiftParams.shiftParamsList δ₂ (RTree.shiftParams.shiftParamsList δ₁ cs) =
        RTree.shiftParams.shiftParamsList (δ₁ + δ₂) cs)
    ?_ ?_ ?_ ?_ t
  · intro j; simp [RTree.shiftParams, Nat.add_assoc]
  · intro f cs ih; simp [RTree.shiftParams, ih]
  · rfl
  · intro t ts iht ihts; simp [RTree.shiftParams.shiftParamsList, iht, ihts]

/-- Substitute a list of argument trees `args` simultaneously for parameters `0, 1, ...` in `t`. -/
def RTree.subst {α : Type} (args : List (RTree α)) : RTree α → RTree α
  | .param j => args[j]?.getD (.param j)
  | .node f cs => .node f (substList args cs)
where
  -- Apply `subst args` to every tree in a list.
  substList (args : List (RTree α)) : List (RTree α) → List (RTree α)
    | [] => []
    | t :: ts => t.subst args :: substList args ts

/-- Single-slot pattern composition `p(x_0, ..., x_{slot - 1}, q(x_{slot}, ...), ...)`,
re-indexing parameters strictly to preserve valid patterns whenever `p, q` are valid and
`slot < p.rank`. -/
def RTree.composeAt {α : Type} (p q : RTree α) (slot : Nat) : RTree α :=
  composeAtGo q q.rank slot p
where
  -- Recursive worker for `composeAt`.
  composeAtGo (q : RTree α) (qRank slot : Nat) : RTree α → RTree α
    | .param j =>
      if j < slot then .param j
      else if j = slot then q.shiftParams slot
      else .param (j - 1 + qRank)
    | .node f cs => .node f (composeAtGoList q qRank slot cs)
  -- List worker for `composeAt`.
  composeAtGoList (q : RTree α) (qRank slot : Nat) : List (RTree α) → List (RTree α)
    | [] => []
    | t :: ts => composeAtGo q qRank slot t :: composeAtGoList q qRank slot ts

/-- Preorder renumbering of all parameter leaves starting at index `next`, returning the renumbered
tree together with the updated counter. -/
def RTree.renumberFrom {α : Type} (next : Nat) : RTree α → RTree α × Nat
  | .param _ => (.param next, next + 1)
  | .node f cs =>
    let res := renumberFromList next cs
    (.node f res.1, res.2)
where
  -- List worker for `renumberFrom`.
  renumberFromList (next : Nat) : List (RTree α) → List (RTree α) × Nat
    | [] => ([], next)
    | t :: ts =>
      let r1 := t.renumberFrom next
      let r2 := renumberFromList r1.2 ts
      (r1.1 :: r2.1, r2.2)

/-- Canonical valid pattern `valid(t)` obtained by renumbering parameter leaves in preorder. -/
def RTree.renumberParams {α : Type} (t : RTree α) : RTree α :=
  (t.renumberFrom 0).1

/-- `renumberFrom` advances the counter by exactly `t.rank` and sets `paramList` to
`(List.range t.rank).map (· + next)`. -/
theorem RTree.renumberFrom_spec {α : Type} (t : RTree α) :
    ∀ next : Nat,
      (t.renumberFrom next).2 = next + t.rank ∧
      (t.renumberFrom next).1.paramList = (List.range t.rank).map (· + next) ∧
      (t.renumberFrom next).1.size = t.size ∧
      (t.renumberFrom next).1.maxArity = t.maxArity := by
  refine RTree.ind
    (P := fun t => ∀ next : Nat,
      (t.renumberFrom next).2 = next + t.rank ∧
      (t.renumberFrom next).1.paramList = (List.range t.rank).map (· + next) ∧
      (t.renumberFrom next).1.size = t.size ∧
      (t.renumberFrom next).1.maxArity = t.maxArity)
    (Q := fun cs => ∀ next : Nat,
      (RTree.renumberFrom.renumberFromList next cs).2 =
        next + (RTree.paramList.paramListList cs).length ∧
      RTree.paramList.paramListList (RTree.renumberFrom.renumberFromList next cs).1 =
        (List.range (RTree.paramList.paramListList cs).length).map (· + next) ∧
      RTree.size.sizeList (RTree.renumberFrom.renumberFromList next cs).1 =
        RTree.size.sizeList cs ∧
      RTree.maxArity.maxArityList (RTree.renumberFrom.renumberFromList next cs).1 =
        RTree.maxArity.maxArityList cs ∧
      (RTree.renumberFrom.renumberFromList next cs).1.length = cs.length)
    ?_ ?_ ?_ ?_ t
  · intro _ next
    simp [RTree.renumberFrom, RTree.rank, RTree.paramList, RTree.size, RTree.maxArity]
  · intro f cs ih next
    rcases ih next with ⟨h2, hp, hs, hm, hl⟩
    refine ⟨h2, hp, ?_, ?_⟩
    · simp [RTree.renumberFrom, RTree.size, hs]
    · simp [RTree.renumberFrom, RTree.maxArity, hm, hl]
  · intro next
    simp [RTree.renumberFrom.renumberFromList, RTree.paramList.paramListList,
      RTree.size.sizeList, RTree.maxArity.maxArityList]
  · intro t ts iht ihts next
    rcases iht next with ⟨h2t, hpt, hst, hmt⟩
    rcases ihts (t.renumberFrom next).2 with ⟨h2ts, hpts, hsts, hmts, hlts⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [RTree.renumberFrom.renumberFromList]
      rw [h2ts, h2t]
      simp only [RTree.paramList.paramListList, List.length_append, RTree.rank]
      omega
    · simp only [RTree.renumberFrom.renumberFromList, RTree.paramList.paramListList]
      rw [hpt, hpts, h2t]
      simp only [List.length_append, RTree.rank]
      rw [List.range_add, List.map_append, List.map_map]
      congr 1
      apply List.map_congr_left
      intro x _
      dsimp only [Function.comp_apply]
      omega
    · simp [RTree.renumberFrom.renumberFromList, RTree.size.sizeList, hst, hsts]
    · simp [RTree.renumberFrom.renumberFromList, RTree.maxArity.maxArityList, hmt, hmts]
    · simp [RTree.renumberFrom.renumberFromList, hlts]

/-- `renumberFrom` preserves `IsRanked`. -/
theorem RTree.renumberFrom_isRanked {α : Type} (arity : α → Nat) (t : RTree α) :
    ∀ next : Nat, t.IsRanked arity → (t.renumberFrom next).1.IsRanked arity := by
  refine RTree.ind
    (P := fun t => ∀ next : Nat, t.IsRanked arity → (t.renumberFrom next).1.IsRanked arity)
    (Q := fun cs => ∀ next : Nat, RTree.IsRanked.IsRankedList arity cs →
      RTree.IsRanked.IsRankedList arity (RTree.renumberFrom.renumberFromList next cs).1 ∧
      (RTree.renumberFrom.renumberFromList next cs).1.length = cs.length)
    ?_ ?_ ?_ ?_ t
  · intro _ _ _; trivial
  · intro f cs ih next ⟨hlen, hcs⟩
    rcases ih next hcs with ⟨h1, h2⟩
    exact ⟨by simp [h2, hlen], h1⟩
  · intro _ _; exact ⟨trivial, rfl⟩
  · intro t ts iht ihts next ⟨ht, hts⟩
    rcases ihts (t.renumberFrom next).2 hts with ⟨h1, h2⟩
    exact ⟨⟨iht next ht, h1⟩, by simp [RTree.renumberFrom.renumberFromList, h2]⟩

/-- `renumberFrom` preserves `labels`. -/
theorem RTree.renumberFrom_labels {α : Type} [DecidableEq α] (t : RTree α) :
    ∀ next : Nat, (t.renumberFrom next).1.labels = t.labels := by
  refine RTree.ind
    (P := fun t => ∀ next : Nat, (t.renumberFrom next).1.labels = t.labels)
    (Q := fun cs => ∀ next : Nat,
      RTree.labels.labelsList (RTree.renumberFrom.renumberFromList next cs).1 =
        RTree.labels.labelsList cs)
    ?_ ?_ ?_ ?_ t
  · intro _ _; rfl
  · intro f cs ih next; simp [RTree.renumberFrom, RTree.labels, ih]
  · intro _; rfl
  · intro t ts iht ihts next
    simp [RTree.renumberFrom.renumberFromList, RTree.labels.labelsList, iht, ihts]

/-- Shifting a renumbered tree by `δ` equals starting renumbering at `next + δ`. -/
theorem RTree.shiftParams_renumberFrom {α : Type} (δ : Nat) (t : RTree α) :
    ∀ next : Nat,
      (t.renumberFrom next).1.shiftParams δ = (t.renumberFrom (next + δ)).1 := by
  refine RTree.ind
    (P := fun t => ∀ next : Nat,
      (t.renumberFrom next).1.shiftParams δ = (t.renumberFrom (next + δ)).1)
    (Q := fun cs => ∀ next : Nat,
      RTree.shiftParams.shiftParamsList δ (RTree.renumberFrom.renumberFromList next cs).1 =
        (RTree.renumberFrom.renumberFromList (next + δ) cs).1 ∧
      (RTree.renumberFrom.renumberFromList (next + δ) cs).2 =
        (RTree.renumberFrom.renumberFromList next cs).2 + δ)
    ?_ ?_ ?_ ?_ t
  · intro _ next; rfl
  · intro f cs ih next; simp [RTree.renumberFrom, RTree.shiftParams, (ih next).1]
  · intro next; simp [RTree.renumberFrom.renumberFromList, RTree.shiftParams.shiftParamsList]
  · intro t ts iht ihts next
    have ht := iht next
    have h2 : (t.renumberFrom (next + δ)).2 = (t.renumberFrom next).2 + δ := by
      have s1 := (t.renumberFrom_spec (next + δ)).1
      have s2 := (t.renumberFrom_spec next).1
      omega
    rcases ihts (t.renumberFrom next).2 with ⟨h1, h3⟩
    refine ⟨?_, ?_⟩
    · simp only [RTree.renumberFrom.renumberFromList, RTree.shiftParams.shiftParamsList, ht, h2, h1]
    · simp only [RTree.renumberFrom.renumberFromList, h2, h3]

/-- `renumberParams t` is always a valid pattern of the same `size`, `rank`, and `maxArity`. -/
theorem RTree.renumberParams_isValid {α : Type} (t : RTree α) :
    (t.renumberParams).IsValid ∧
    (t.renumberParams).rank = t.rank ∧
    (t.renumberParams).size = t.size ∧
    (t.renumberParams).maxArity = t.maxArity := by
  rcases t.renumberFrom_spec 0 with ⟨_, hp, hs, hm⟩
  have hpl : (t.renumberParams).paramList = List.range t.rank := by
    simpa [RTree.renumberParams] using hp
  have hrk : (t.renumberParams).rank = t.rank := by
    simp [RTree.rank, hpl]
  exact ⟨by simp [RTree.IsValid, hpl, hrk], hrk, hs, hm⟩

/-- If `t.paramList = (List.range t.rank).map (· + next)`, then `(t.renumberFrom next).1 = t`. -/
theorem RTree.renumberFrom_eq_self {α : Type} (t : RTree α) :
    ∀ next : Nat,
      t.paramList = (List.range t.rank).map (· + next) →
      (t.renumberFrom next).1 = t := by
  refine RTree.ind
    (P := fun t => ∀ next : Nat,
      t.paramList = (List.range t.rank).map (· + next) →
      (t.renumberFrom next).1 = t)
    (Q := fun cs => ∀ next : Nat,
      RTree.paramList.paramListList cs =
        (List.range (RTree.paramList.paramListList cs).length).map (· + next) →
      (RTree.renumberFrom.renumberFromList next cs).1 = cs)
    ?_ ?_ ?_ ?_ t
  · intro i next h
    simp [RTree.paramList, RTree.rank] at h
    simp [RTree.renumberFrom, h]
  · intro f cs ih next h
    simp only [RTree.renumberFrom]
    congr 1
    exact ih next h
  · intro _ _; rfl
  · intro t ts iht ihts next h
    simp only [RTree.paramList.paramListList, List.length_append] at h
    rw [List.range_add, List.map_append, List.map_map] at h
    have hlen : t.paramList.length = ((List.range t.paramList.length).map (· + next)).length := by
      simp
    have hsplit := List.append_inj h hlen
    have ht : (t.renumberFrom next).1 = t := iht next hsplit.1
    have h2 : (t.renumberFrom next).2 = next + t.paramList.length := (t.renumberFrom_spec next).1
    have hts_eq : RTree.paramList.paramListList ts =
        (List.range (RTree.paramList.paramListList ts).length).map
          (· + (t.renumberFrom next).2) := by
      conv_lhs => rw [hsplit.2]
      rw [h2]
      congr 1
      funext x
      dsimp only [Function.comp_apply]
      omega
    have hts : (RTree.renumberFrom.renumberFromList (t.renumberFrom next).2 ts).1 = ts :=
      ihts (t.renumberFrom next).2 hts_eq
    simp [RTree.renumberFrom.renumberFromList, ht, hts]

/-- Renumbering a valid pattern leaves it unchanged. -/
theorem RTree.renumberParams_eq_self {α : Type} {t : RTree α} (hv : t.IsValid) :
    t.renumberParams = t := by
  apply RTree.renumberFrom_eq_self t 0
  simpa [RTree.IsValid] using hv

/-- `composeAtGo` leaves trees whose parameters are all `< slot` unchanged. -/
theorem RTree.composeAtGo_of_lt {α : Type} (q : RTree α) (qRank slot : Nat) (t : RTree α) :
    (∀ j ∈ t.paramList, j < slot) →
      RTree.composeAt.composeAtGo q qRank slot t = t := by
  refine RTree.ind
    (P := fun t => (∀ j ∈ t.paramList, j < slot) →
      RTree.composeAt.composeAtGo q qRank slot t = t)
    (Q := fun cs => (∀ j ∈ RTree.paramList.paramListList cs, j < slot) →
      RTree.composeAt.composeAtGoList q qRank slot cs = cs)
    ?_ ?_ ?_ ?_ t
  · intro j hj
    have hlt : j < slot := hj j (by simp [RTree.paramList])
    simp [RTree.composeAt.composeAtGo, hlt]
  · intro f cs ih h
    simp [RTree.composeAt.composeAtGo, ih h]
  · intro _; rfl
  · intro t ts iht ihts h
    simp only [RTree.paramList.paramListList, List.mem_append] at h
    simp [RTree.composeAt.composeAtGoList, iht (fun j hj => h j (Or.inl hj)),
      ihts (fun j hj => h j (Or.inr hj))]

/-- `composeAtGo` shifts trees whose parameters are all `> slot` by `qRank - 1`. -/
theorem RTree.composeAtGo_of_gt {α : Type} (q : RTree α) (qRank slot : Nat) (t : RTree α) :
    ∀ next : Nat, slot < next →
      RTree.composeAt.composeAtGo q qRank slot (t.renumberFrom next).1 =
        (t.renumberFrom (next - 1 + qRank)).1 := by
  refine RTree.ind
    (P := fun t => ∀ next : Nat, slot < next →
      RTree.composeAt.composeAtGo q qRank slot (t.renumberFrom next).1 =
        (t.renumberFrom (next - 1 + qRank)).1)
    (Q := fun cs => ∀ next : Nat, slot < next →
      RTree.composeAt.composeAtGoList q qRank slot
          (RTree.renumberFrom.renumberFromList next cs).1 =
        (RTree.renumberFrom.renumberFromList (next - 1 + qRank) cs).1)
    ?_ ?_ ?_ ?_ t
  · intro _ next hlt
    have h1 : ¬ next < slot := by omega
    have h2 : next ≠ slot := by omega
    simp [RTree.renumberFrom, RTree.composeAt.composeAtGo, h1, h2]
  · intro f cs ih next hlt
    simp [RTree.renumberFrom, RTree.composeAt.composeAtGo, ih next hlt]
  · intro _ _; rfl
  · intro t ts iht ihts next hlt
    have h2a := (t.renumberFrom_spec next).1
    have h2b := (t.renumberFrom_spec (next - 1 + qRank)).1
    have hstep : (t.renumberFrom (next - 1 + qRank)).2 = (t.renumberFrom next).2 - 1 + qRank := by
      omega
    simp only [RTree.renumberFrom.renumberFromList, RTree.composeAt.composeAtGoList,
      iht next hlt, hstep]
    congr 1
    exact ihts (t.renumberFrom next).2 (by omega)

/-- One-hole context inside an `RTree α`, used to split valid patterns at arbitrary non-root
subtrees. -/
inductive PatCtx (α : Type) where
  | hole
  | node (sym : α) (left : List (RTree α)) (ctx : PatCtx α) (right : List (RTree α))
  deriving DecidableEq, Repr

/-- Plug `sub` into the unique hole of `ctx`. -/
def PatCtx.fill {α : Type} : PatCtx α → RTree α → RTree α
  | .hole, sub => sub
  | .node f l c r, sub => .node f (l ++ c.fill sub :: r)

/-- Number of parameter leaves strictly to the left of the hole in preorder. -/
def PatCtx.slot {α : Type} : PatCtx α → Nat
  | .hole => 0
  | .node _ l c _ => (RTree.paramList.paramListList l).length + c.slot

/-- Top pattern obtained by replacing the hole of `ctx` with a parameter and renumbering. -/
def PatCtx.toTop {α : Type} (ctx : PatCtx α) : RTree α :=
  (ctx.fill (.param 0)).renumberParams

/-- `fill` is additive in `size`. -/
theorem PatCtx.size_fill {α : Type} (ctx : PatCtx α) (sub : RTree α) :
    (ctx.fill sub).size = (ctx.fill (.param 0)).size + sub.size := by
  induction ctx with
  | hole => simp [PatCtx.fill, RTree.size]
  | node f l c r ih =>
    simp only [PatCtx.fill, RTree.size, RTree.sizeList_append, RTree.size.sizeList, ih]
    omega

/-- `toTop.size + sub.size = (ctx.fill sub).size`. -/
theorem PatCtx.size_toTop_add {α : Type} (ctx : PatCtx α) (sub : RTree α) :
    ctx.toTop.size + sub.size = (ctx.fill sub).size := by
  rw [PatCtx.toTop, (RTree.renumberParams_isValid _).2.2.1]
  exact (PatCtx.size_fill ctx sub).symm

/-- Any non-hole context has `toTop.size ≥ 1`. -/
theorem PatCtx.toTop_size_pos {α : Type} {ctx : PatCtx α} (h : ctx ≠ .hole) :
    1 ≤ ctx.toTop.size := by
  cases ctx with
  | hole => exact absurd rfl h
  | node f l c r =>
    rw [PatCtx.toTop, (RTree.renumberParams_isValid _).2.2.1]
    simp [PatCtx.fill, RTree.size]

/-- `slot < toTop.rank` and `toTop.rank + sub.rank = (ctx.fill sub).rank + 1`. -/
theorem PatCtx.rank_spec {α : Type} (ctx : PatCtx α) (sub : RTree α) :
    ctx.slot < ctx.toTop.rank ∧ ctx.toTop.rank + sub.rank = (ctx.fill sub).rank + 1 := by
  have haux :
      ctx.slot < (ctx.fill (.param 0)).rank ∧
      (ctx.fill (.param 0)).rank + sub.rank = (ctx.fill sub).rank + 1 := by
    induction ctx with
    | hole =>
      simp [PatCtx.slot, PatCtx.fill, RTree.rank, RTree.paramList]
      omega
    | node f l c r ih =>
      simp only [PatCtx.slot, PatCtx.fill, RTree.rank, RTree.paramList,
        RTree.paramListList_append, RTree.paramList.paramListList, List.length_append] at ih ⊢
      omega
  rw [PatCtx.toTop, (RTree.renumberParams_isValid _).2.1]
  exact haux

/-- `PatCtx.fill` preserves `maxArity ≤ r` downward to `toTop` and `sub`. -/
theorem PatCtx.maxArity_le {α : Type} {r : Nat} (ctx : PatCtx α) (sub : RTree α)
    (h : (ctx.fill sub).maxArity ≤ r) :
    ctx.toTop.maxArity ≤ r ∧ sub.maxArity ≤ r := by
  have haux : (ctx.fill (.param 0)).maxArity ≤ r ∧ sub.maxArity ≤ r := by
    induction ctx with
    | hole =>
      exact ⟨by simp [PatCtx.fill, RTree.maxArity], h⟩
    | node f l c r ih =>
      simp only [PatCtx.fill, RTree.maxArity, RTree.maxArityList_append,
        RTree.maxArity.maxArityList, List.length_append, List.length_cons, Nat.max_le] at h ⊢
      rcases ih h.2.2.1 with ⟨hc1, hc2⟩
      exact ⟨⟨h.1, h.2.1, hc1, h.2.2.2⟩, hc2⟩
  rw [PatCtx.toTop, (RTree.renumberParams_isValid _).2.2.2]
  exact haux

/-- `PatCtx.fill` preserves `IsRanked` downward to `toTop` and `sub`. -/
theorem PatCtx.isRanked_split {α : Type} (arity : α → Nat) (ctx : PatCtx α) (sub : RTree α)
    (h : (ctx.fill sub).IsRanked arity) :
    ctx.toTop.IsRanked arity ∧ sub.IsRanked arity := by
  have haux : (ctx.fill (.param 0)).IsRanked arity ∧ sub.IsRanked arity := by
    induction ctx with
    | hole => exact ⟨trivial, h⟩
    | node f l c r ih =>
      simp only [PatCtx.fill, RTree.IsRanked, RTree.isRankedList_append,
        RTree.IsRanked.IsRankedList, List.length_append, List.length_cons] at h ⊢
      rcases ih h.2.2.1 with ⟨hc1, hc2⟩
      exact ⟨⟨h.1, h.2.1, hc1, h.2.2.2⟩, hc2⟩
  exact ⟨RTree.renumberFrom_isRanked arity _ 0 haux.1, haux.2⟩

/-- `PatCtx.fill` preserves label subsets downward to `toTop` and `sub`. -/
theorem PatCtx.labels_subset {α : Type} [DecidableEq α] (ctx : PatCtx α) (sub : RTree α) :
    ctx.toTop.labels ⊆ (ctx.fill sub).labels ∧ sub.labels ⊆ (ctx.fill sub).labels := by
  have haux : (ctx.fill (.param 0)).labels ⊆ (ctx.fill sub).labels ∧
      sub.labels ⊆ (ctx.fill sub).labels := by
    induction ctx with
    | hole => simp [PatCtx.fill, RTree.labels]
    | node f l c r ih =>
      simp only [PatCtx.fill, RTree.labels, RTree.labelsList_append, RTree.labels.labelsList]
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_union] at hx ⊢
        rcases hx with rfl | hl | hc | hr
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hl)
        · exact Or.inr (Or.inr (Or.inl (ih.1 hc)))
        · exact Or.inr (Or.inr (Or.inr hr))
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_union]
        exact Or.inr (Or.inr (Or.inl (ih.2 hx)))
  rw [PatCtx.toTop, RTree.renumberParams, RTree.renumberFrom_labels]
  exact haux

/-- Helper: `renumberFromList` splits cleanly across `l ++ x :: r`. -/
theorem RTree.renumberFromList_append {α : Type} (next : Nat) (xs ys : List (RTree α)) :
    let r1 := RTree.renumberFrom.renumberFromList next xs
    let r2 := RTree.renumberFrom.renumberFromList r1.2 ys
    RTree.renumberFrom.renumberFromList next (xs ++ ys) = (r1.1 ++ r2.1, r2.2) := by
  induction xs generalizing next with
  | nil => simp [RTree.renumberFrom.renumberFromList]
  | cons x xs ih =>
    simp only [List.cons_append, RTree.renumberFrom.renumberFromList]
    have h := ih (x.renumberFrom next).2
    simp only [h]

/-- Core algebraic identity: composing `ctx.toTop` with `renumberParams sub` at `ctx.slot`
reconstructs `renumberParams (ctx.fill sub)` exactly. -/
theorem PatCtx.composeAt_toTop_renumber {α : Type} (ctx : PatCtx α) (sub : RTree α) :
    ctx.toTop.composeAt sub.renumberParams ctx.slot = (ctx.fill sub).renumberParams := by
  have hgen : ∀ next : Nat,
      RTree.composeAt.composeAtGo sub.renumberParams sub.renumberParams.rank
          (next + ctx.slot) ((ctx.fill (.param 0)).renumberFrom next).1 =
        ((ctx.fill sub).renumberFrom next).1 := by
    induction ctx with
    | hole =>
      intro next
      have hsh := RTree.shiftParams_renumberFrom next sub 0
      simp only [Nat.zero_add] at hsh
      simp [PatCtx.fill, PatCtx.slot, RTree.renumberFrom, RTree.composeAt.composeAtGo,
        RTree.renumberParams, hsh]
    | node f l c r ih =>
      intro next
      simp only [PatCtx.fill, PatCtx.slot, RTree.renumberFrom]
      rw [RTree.renumberFromList_append, RTree.renumberFromList_append]
      simp only [RTree.renumberFrom.renumberFromList, RTree.composeAt.composeAtGo]
      congr 1
      have hcomp_append : ∀ xs ys : List (RTree α),
          RTree.composeAt.composeAtGoList sub.renumberParams sub.renumberParams.rank
              (next + ((RTree.paramList.paramListList l).length + c.slot)) (xs ++ ys) =
            RTree.composeAt.composeAtGoList sub.renumberParams sub.renumberParams.rank
              (next + ((RTree.paramList.paramListList l).length + c.slot)) xs ++
            RTree.composeAt.composeAtGoList sub.renumberParams sub.renumberParams.rank
              (next + ((RTree.paramList.paramListList l).length + c.slot)) ys := by
        intro xs ys
        induction xs with
        | nil => rfl
        | cons x xs ihx => simp [RTree.composeAt.composeAtGoList, ihx]
      rw [hcomp_append]
      simp only [RTree.composeAt.composeAtGoList]
      have hl_next : (RTree.renumberFrom.renumberFromList next l).2 =
          next + (RTree.paramList.paramListList l).length := by
        have hsp := (RTree.renumberFrom_spec (.node f l) next).1
        simpa [RTree.renumberFrom, RTree.rank, RTree.paramList] using hsp
      have hl_lt : RTree.composeAt.composeAtGoList sub.renumberParams sub.renumberParams.rank
          (next + ((RTree.paramList.paramListList l).length + c.slot))
          (RTree.renumberFrom.renumberFromList next l).1 =
          (RTree.renumberFrom.renumberFromList next l).1 := by
        have hnode := RTree.composeAtGo_of_lt sub.renumberParams sub.renumberParams.rank
          (next + ((RTree.paramList.paramListList l).length + c.slot))
          ((RTree.node f l).renumberFrom next).1 (by
            have hp := (RTree.renumberFrom_spec (RTree.node f l) next).2.1
            intro j hj
            rw [hp] at hj
            simp only [List.mem_map, List.mem_range, RTree.rank, RTree.paramList] at hj
            rcases hj with ⟨k, hk, rfl⟩
            omega)
        simpa [RTree.renumberFrom, RTree.composeAt.composeAtGo] using hnode
      have hslot_eq : next + ((RTree.paramList.paramListList l).length + c.slot) =
          (RTree.renumberFrom.renumberFromList next l).2 + c.slot := by omega
      have hc_eq := ih (RTree.renumberFrom.renumberFromList next l).2
      rw [← hslot_eq] at hc_eq
      have hnext_c0 : ((c.fill (.param 0)).renumberFrom
          (RTree.renumberFrom.renumberFromList next l).2).2 =
          (RTree.renumberFrom.renumberFromList next l).2 + (c.fill (.param 0)).rank :=
        ((c.fill (.param 0)).renumberFrom_spec _).1
      have hnext_cs : ((c.fill sub).renumberFrom
          (RTree.renumberFrom.renumberFromList next l).2).2 =
          (RTree.renumberFrom.renumberFromList next l).2 + (c.fill sub).rank :=
        ((c.fill sub).renumberFrom_spec _).1
      have hcr := c.rank_spec sub
      rw [PatCtx.toTop, (RTree.renumberParams_isValid _).2.1] at hcr
      have hrk_sub : sub.renumberParams.rank = sub.rank := (sub.renumberParams_isValid).2.1
      have hr_gt_lt : next + ((RTree.paramList.paramListList l).length + c.slot) <
          ((c.fill (.param 0)).renumberFrom
            (RTree.renumberFrom.renumberFromList next l).2).2 := by
        omega
      have hr_gt_eq : ((c.fill (.param 0)).renumberFrom
            (RTree.renumberFrom.renumberFromList next l).2).2 - 1 + sub.renumberParams.rank =
          ((c.fill sub).renumberFrom
            (RTree.renumberFrom.renumberFromList next l).2).2 := by
        omega
      have hr_eq : RTree.composeAt.composeAtGoList sub.renumberParams sub.renumberParams.rank
          (next + ((RTree.paramList.paramListList l).length + c.slot))
          (RTree.renumberFrom.renumberFromList
            ((c.fill (.param 0)).renumberFrom
              (RTree.renumberFrom.renumberFromList next l).2).2 r).1 =
          (RTree.renumberFrom.renumberFromList
            ((c.fill sub).renumberFrom
              (RTree.renumberFrom.renumberFromList next l).2).2 r).1 := by
        have hnode := RTree.composeAtGo_of_gt sub.renumberParams sub.renumberParams.rank
          (next + ((RTree.paramList.paramListList l).length + c.slot))
          (.node f r)
          ((c.fill (.param 0)).renumberFrom
            (RTree.renumberFrom.renumberFromList next l).2).2 hr_gt_lt
        rw [hr_gt_eq] at hnode
        simpa [RTree.renumberFrom, RTree.composeAt.composeAtGo] using hnode
      rw [hl_lt, hc_eq, hr_eq]
  simpa [PatCtx.toTop, RTree.composeAt, RTree.renumberParams] using hgen 0

/-- For any valid `t = ctx.fill sub`, `ctx.toTop.composeAt sub.renumberParams ctx.slot = t`. -/
theorem PatCtx.composeAt_toTop_of_valid {α : Type} {ctx : PatCtx α} {sub : RTree α}
    (hv : (ctx.fill sub).IsValid) :
    ctx.toTop.composeAt sub.renumberParams ctx.slot = ctx.fill sub := by
  rw [ctx.composeAt_toTop_renumber sub, RTree.renumberParams_eq_self hv]

/-- Exact parameter-list formula for `composeAt` on valid patterns. -/
theorem RTree.paramList_composeAt {α : Type} {p q : RTree α} {slot : Nat}
    (hp : p.IsValid) (hq : q.IsValid) (hslot : slot < p.rank) :
    (p.composeAt q slot).paramList = List.range (p.rank + q.rank - 1) ∧
    (p.composeAt q slot).size = p.size + q.size := by
  have hgo : ∀ t : RTree α,
      (RTree.composeAt.composeAtGo q q.rank slot t).paramList =
        t.paramList.flatMap (fun j =>
          if j < slot then [j]
          else if j = slot then (List.range q.rank).map (· + slot)
          else [j - 1 + q.rank]) ∧
      (RTree.composeAt.composeAtGo q q.rank slot t).size =
        t.size + t.paramList.count slot * q.size := by
    intro t
    refine RTree.ind
      (P := fun t =>
        (RTree.composeAt.composeAtGo q q.rank slot t).paramList =
          t.paramList.flatMap (fun j =>
            if j < slot then [j]
            else if j = slot then (List.range q.rank).map (· + slot)
            else [j - 1 + q.rank]) ∧
        (RTree.composeAt.composeAtGo q q.rank slot t).size =
          t.size + t.paramList.count slot * q.size)
      (Q := fun cs =>
        RTree.paramList.paramListList (RTree.composeAt.composeAtGoList q q.rank slot cs) =
          (RTree.paramList.paramListList cs).flatMap (fun j =>
            if j < slot then [j]
            else if j = slot then (List.range q.rank).map (· + slot)
            else [j - 1 + q.rank]) ∧
        RTree.size.sizeList (RTree.composeAt.composeAtGoList q q.rank slot cs) =
          RTree.size.sizeList cs + (RTree.paramList.paramListList cs).count slot * q.size)
      ?_ ?_ ?_ ?_ t
    · intro j
      refine ⟨?_, ?_⟩
      · by_cases h1 : j < slot
        · simp [RTree.composeAt.composeAtGo, RTree.paramList, h1]
        · by_cases h2 : j = slot
          · subst h2
            simp [RTree.composeAt.composeAtGo, RTree.paramList, RTree.paramList_shiftParams,
              show q.paramList = List.range q.rank from hq]
          · simp [RTree.composeAt.composeAtGo, RTree.paramList, h1, h2]
      · by_cases h1 : j < slot
        · have hne : j ≠ slot := by omega
          simp [RTree.composeAt.composeAtGo, RTree.size, RTree.paramList, h1, hne]
        · by_cases h2 : j = slot
          · subst h2
            simp [RTree.composeAt.composeAtGo, RTree.size, RTree.paramList,
              RTree.size_shiftParams]
          · simp [RTree.composeAt.composeAtGo, RTree.size, RTree.paramList, h1, h2]
    · intro f cs ih
      refine ⟨ih.1, ?_⟩
      simp [RTree.composeAt.composeAtGo, RTree.size, RTree.paramList, ih.2, Nat.add_assoc]
    · simp [RTree.composeAt.composeAtGoList, RTree.paramList.paramListList, RTree.size.sizeList]
    · intro t ts iht ihts
      refine ⟨?_, ?_⟩
      · simp [RTree.composeAt.composeAtGoList, RTree.paramList.paramListList, iht.1, ihts.1]
      · simp [RTree.composeAt.composeAtGoList, RTree.size.sizeList,
          RTree.paramList.paramListList, iht.2, ihts.2, List.count_append, Nat.add_mul]
        omega
  rcases hgo p with ⟨hpl, hsz⟩
  rw [RTree.composeAt]
  refine ⟨?_, ?_⟩
  · rw [hpl, hp]
    have hsplit : List.range p.rank =
        List.range slot ++ [slot] ++ (List.range (p.rank - slot - 1)).map (· + (slot + 1)) := by
      have h1 : p.rank = (slot + 1) + (p.rank - slot - 1) := by omega
      conv_lhs => rw [h1, List.range_add, List.range_succ]
      simp only [List.append_assoc]
      congr 2
      apply List.map_congr_left
      intro x _; omega
    rw [hsplit, List.flatMap_append, List.flatMap_append]
    have hf1 : (List.range slot).flatMap (fun j =>
        if j < slot then [j]
        else if j = slot then (List.range q.rank).map (· + slot)
        else [j - 1 + q.rank]) = List.range slot := by
      have hcongr : ∀ j ∈ List.range slot,
          (if j < slot then [j]
          else if j = slot then (List.range q.rank).map (· + slot)
          else [j - 1 + q.rank]) = [j] := by
        intro j hj; simp [List.mem_range.mp hj]
      rw [List.flatMap_congr hcongr]
      induction slot with
      | zero => rfl
      | succ k _ => simp [List.range_succ]
    have hf2 : [slot].flatMap (fun j =>
        if j < slot then [j]
        else if j = slot then (List.range q.rank).map (· + slot)
        else [j - 1 + q.rank]) = (List.range q.rank).map (· + slot) := by
      simp
    have hf3 : ((List.range (p.rank - slot - 1)).map (· + (slot + 1))).flatMap (fun j =>
        if j < slot then [j]
        else if j = slot then (List.range q.rank).map (· + slot)
        else [j - 1 + q.rank]) = (List.range (p.rank - slot - 1)).map (· + (slot + q.rank)) := by
      rw [List.flatMap_map]
      have hcongr : ∀ k ∈ List.range (p.rank - slot - 1),
          (if k + (slot + 1) < slot then [k + (slot + 1)]
          else if k + (slot + 1) = slot then (List.range q.rank).map (· + slot)
          else [k + (slot + 1) - 1 + q.rank]) = [k + (slot + q.rank)] := by
        intro k _
        have h1 : ¬ k + (slot + 1) < slot := by omega
        have h2 : k + (slot + 1) ≠ slot := by omega
        have h3 : k + (slot + 1) - 1 + q.rank = k + (slot + q.rank) := by omega
        simp only [h1, h2, ↓reduceIte, h3]
      rw [List.flatMap_congr hcongr]
      clear hcongr
      induction (p.rank - slot - 1) with
      | zero => rfl
      | succ k ihk => simp [List.range_succ, ihk]
    rw [hf1, hf2, hf3]
    have hlen : p.rank + q.rank - 1 = (slot + q.rank) + (p.rank - slot - 1) := by omega
    rw [hlen, List.range_add, List.range_add]
    simp only [List.append_assoc]
    congr 1
    congr 1
    · apply List.map_congr_left; intro x _; omega
    · apply List.map_congr_left; intro x _; omega
  · rw [hsz, hp]
    have hcnt : (List.range p.rank).count slot = 1 := by
      rw [List.count_eq_one_of_mem List.nodup_range (List.mem_range.mpr hslot)]
    simp [hcnt]

/-- `composeAt` preserves `IsValid`, adds sizes, and has rank `p.rank + q.rank - 1`. -/
theorem RTree.composeAt_spec {α : Type} {p q : RTree α} {slot : Nat}
    (hp : p.IsValid) (hq : q.IsValid) (hslot : slot < p.rank) :
    (p.composeAt q slot).IsValid ∧
    (p.composeAt q slot).rank = p.rank + q.rank - 1 ∧
    (p.composeAt q slot).size = p.size + q.size := by
  rcases RTree.paramList_composeAt hp hq hslot with ⟨hpl, hsz⟩
  have hrk : (p.composeAt q slot).rank = p.rank + q.rank - 1 := by
    simp [RTree.rank, hpl]
  exact ⟨by simp [RTree.IsValid, hpl, hrk], hrk, hsz⟩

/-- `composeAt` preserves `maxArity ≤ r`. -/
theorem RTree.maxArity_composeAt_le {α : Type} {p q : RTree α} {r slot : Nat}
    (hp : p.maxArity ≤ r) (hq : q.maxArity ≤ r) :
    (p.composeAt q slot).maxArity ≤ r := by
  have hsh : (q.shiftParams slot).maxArity = q.maxArity := by
    refine RTree.ind
      (P := fun q => (q.shiftParams slot).maxArity = q.maxArity)
      (Q := fun cs =>
        RTree.maxArity.maxArityList (RTree.shiftParams.shiftParamsList slot cs) =
          RTree.maxArity.maxArityList cs ∧
        (RTree.shiftParams.shiftParamsList slot cs).length = cs.length)
      ?_ ?_ ?_ ?_ q
    · intro _; rfl
    · intro f cs ih; simp [RTree.shiftParams, RTree.maxArity, ih.1, ih.2]
    · exact ⟨rfl, rfl⟩
    · intro t ts iht ihts
      simp [RTree.shiftParams.shiftParamsList, RTree.maxArity.maxArityList, iht, ihts.1, ihts.2]
  have hgo : ∀ t : RTree α, t.maxArity ≤ r →
      (RTree.composeAt.composeAtGo q q.rank slot t).maxArity ≤ r := by
    intro t
    refine RTree.ind
      (P := fun t => t.maxArity ≤ r →
        (RTree.composeAt.composeAtGo q q.rank slot t).maxArity ≤ r)
      (Q := fun cs => RTree.maxArity.maxArityList cs ≤ r →
        RTree.maxArity.maxArityList (RTree.composeAt.composeAtGoList q q.rank slot cs) ≤ r ∧
        (RTree.composeAt.composeAtGoList q q.rank slot cs).length = cs.length)
      ?_ ?_ ?_ ?_ t
    · intro j _
      simp only [RTree.composeAt.composeAtGo]
      split_ifs
      · simp [RTree.maxArity]
      · rw [hsh]; exact hq
      · simp [RTree.maxArity]
    · intro f cs ih h
      simp only [RTree.maxArity, Nat.max_le] at h
      rcases ih h.2 with ⟨h1, h2⟩
      simp [RTree.composeAt.composeAtGo, RTree.maxArity, h1, h2, h.1]
    · intro _; exact ⟨Nat.zero_le _, rfl⟩
    · intro t ts iht ihts h
      simp only [RTree.maxArity.maxArityList, Nat.max_le] at h
      rcases ihts h.2 with ⟨h1, h2⟩
      exact ⟨by simp [RTree.composeAt.composeAtGoList, RTree.maxArity.maxArityList,
        iht h.1, h1], by simp [RTree.composeAt.composeAtGoList, h2]⟩
  exact hgo p hp

/-- Substitution commutes with `shiftParams` when slicing `args` from index `δ`. -/
theorem RTree.subst_shiftParams {α : Type} (args : List (RTree α)) (δ : Nat) (t : RTree α) :
    (∀ j ∈ t.paramList, j + δ < args.length) →
      (t.shiftParams δ).subst args = t.subst (args.drop δ) := by
  refine RTree.ind
    (P := fun t => (∀ j ∈ t.paramList, j + δ < args.length) →
      (t.shiftParams δ).subst args = t.subst (args.drop δ))
    (Q := fun cs => (∀ j ∈ RTree.paramList.paramListList cs, j + δ < args.length) →
      RTree.subst.substList args (RTree.shiftParams.shiftParamsList δ cs) =
        RTree.subst.substList (args.drop δ) cs)
    ?_ ?_ ?_ ?_ t
  · intro j h
    have hlt : j + δ < args.length := h j (by simp [RTree.paramList])
    have hlt' : j < (args.drop δ).length := by simp; omega
    simp only [RTree.shiftParams, RTree.subst, List.getElem?_eq_getElem hlt,
      List.getElem?_eq_getElem hlt', Option.getD_some, List.getElem_drop]
    congr 1
    omega
  · intro f cs ih h; simp [RTree.shiftParams, RTree.subst, ih h]
  · intro _; rfl
  · intro t ts iht ihts h
    simp only [RTree.paramList.paramListList, List.mem_append] at h
    simp [RTree.shiftParams.shiftParamsList, RTree.subst.substList,
      iht (fun j hj => h j (Or.inl hj)), ihts (fun j hj => h j (Or.inr hj))]

/-- Substitution commutes with `composeAt`: substituting `args` into `p.composeAt q slot` equals
substituting the slice of `args` into `q` and plugging the result into `p`. -/
theorem RTree.subst_composeAt {α : Type} {p q : RTree α} {slot : Nat} {args : List (RTree α)}
    (hp : p.IsValid) (hq : q.IsValid) (hslot : slot < p.rank)
    (hlen : args.length = p.rank + q.rank - 1) :
    (p.composeAt q slot).subst args =
      p.subst (args.take slot ++ [q.subst ((args.drop slot).take q.rank)] ++
        args.drop (slot + q.rank)) := by
  set slice := args.take slot ++ [q.subst ((args.drop slot).take q.rank)] ++
    args.drop (slot + q.rank)
  have hgo : ∀ t : RTree α, (∀ j ∈ t.paramList, j < p.rank) →
      (RTree.composeAt.composeAtGo q q.rank slot t).subst args = t.subst slice := by
    intro t
    refine RTree.ind
      (P := fun t => (∀ j ∈ t.paramList, j < p.rank) →
        (RTree.composeAt.composeAtGo q q.rank slot t).subst args = t.subst slice)
      (Q := fun cs => (∀ j ∈ RTree.paramList.paramListList cs, j < p.rank) →
        RTree.subst.substList args (RTree.composeAt.composeAtGoList q q.rank slot cs) =
          RTree.subst.substList slice cs)
      ?_ ?_ ?_ ?_ t
    · intro j hj
      have hjp : j < p.rank := hj j (by simp [RTree.paramList])
      have htk_len : (args.take slot).length = slot := by
        rw [List.length_take]; omega
      by_cases h1 : j < slot
      · have hja : j < args.length := by omega
        have hjs : j < slice.length := by
          simp only [slice, List.length_append, List.length_singleton, htk_len]; omega
        simp only [RTree.composeAt.composeAtGo, h1, ↓reduceIte, RTree.subst,
          List.getElem?_eq_getElem hja, List.getElem?_eq_getElem hjs, Option.getD_some]
        simp only [slice, List.append_assoc]
        rw [List.getElem_append_left (by omega)]
        exact (List.getElem_take).symm
      · by_cases h2 : j = slot
        · subst h2
          simp only [RTree.composeAt.composeAtGo, h1, ↓reduceIte, RTree.subst]
          have hjs : j < slice.length := by
            simp only [slice, List.length_append, List.length_singleton, htk_len]; omega
          rw [List.getElem?_eq_getElem hjs, Option.getD_some]
          have hsl : slice[j] = q.subst ((args.drop j).take q.rank) := by
            simp only [slice, List.append_assoc]
            rw [List.getElem_append_right (by omega)]
            simp [htk_len]
          rw [hsl]
          rw [RTree.subst_shiftParams args j q (by
            intro k hk; rw [hq] at hk; simp only [List.mem_range] at hk; omega)]
          have hqeq : ∀ u : RTree α, (∀ k ∈ u.paramList, k < q.rank) →
              u.subst (args.drop j) = u.subst ((args.drop j).take q.rank) := by
            intro u
            refine RTree.ind
              (P := fun u => (∀ k ∈ u.paramList, k < q.rank) →
                u.subst (args.drop j) = u.subst ((args.drop j).take q.rank))
              (Q := fun cs => (∀ k ∈ RTree.paramList.paramListList cs, k < q.rank) →
                RTree.subst.substList (args.drop j) cs =
                  RTree.subst.substList ((args.drop j).take q.rank) cs)
              ?_ ?_ ?_ ?_ u
            · intro k hk
              have hkq : k < q.rank := hk k (by simp [RTree.paramList])
              have h1k : k < (args.drop j).length := by simp; omega
              have h2k : k < ((args.drop j).take q.rank).length := by simp; omega
              simp [RTree.subst, List.getElem?_eq_getElem h1k, List.getElem?_eq_getElem h2k]
            · intro f cs ihu hk; simp [RTree.subst, ihu hk]
            · intro _; rfl
            · intro u us ihu ihus hk
              simp only [RTree.paramList.paramListList, List.mem_append] at hk
              simp [RTree.subst.substList, ihu (fun k h => hk k (Or.inl h)),
                ihus (fun k h => hk k (Or.inr h))]
          exact hqeq q (fun k hk => by rw [hq] at hk; exact List.mem_range.mp hk)
        · have hja : j - 1 + q.rank < args.length := by omega
          have hjs : j < slice.length := by
            simp only [slice, List.length_append, List.length_singleton, List.length_drop,
              htk_len]; omega
          simp only [RTree.composeAt.composeAtGo, h1, h2, ↓reduceIte, RTree.subst,
            List.getElem?_eq_getElem hja, List.getElem?_eq_getElem hjs, Option.getD_some]
          simp only [slice]
          rw [List.getElem_append_right (by simp [htk_len]; omega)]
          simp only [List.length_append, htk_len, List.length_singleton, List.getElem_drop]
          congr 1
          omega
    · intro f cs ih h; simp [RTree.composeAt.composeAtGo, RTree.subst, ih h]
    · intro _; rfl
    · intro t ts iht ihts h
      simp only [RTree.paramList.paramListList, List.mem_append] at h
      simp [RTree.composeAt.composeAtGoList, RTree.subst.substList,
        iht (fun j hj => h j (Or.inl hj)), ihts (fun j hj => h j (Or.inr hj))]
  exact hgo p (fun j hj => by rw [hp] at hj; exact List.mem_range.mp hj)

/-! ## Section 3: Tree Counting Bound (`Lemma 2`) via Catalan-Free Binary Encoding -/

/-- Euler-tour balanced-parenthesis encoding of the ordered shape of a parameter-free `RTree`. -/
def RTree.encodeShape {α : Type} : RTree α → List Bool
  | .param _ => []
  | .node _ cs => true :: encodeShapeList cs ++ [false]
where
  -- Concatenation of `encodeShape` across sibling trees.
  encodeShapeList : List (RTree α) → List Bool
    | [] => []
    | t :: ts => t.encodeShape ++ encodeShapeList ts

/-- Preorder list of node labels of a parameter-free `RTree`. -/
def RTree.encodeLabels {α : Type} : RTree α → List α
  | .param _ => []
  | .node f cs => f :: encodeLabelsList cs
where
  -- Concatenation of `encodeLabels` across sibling trees.
  encodeLabelsList : List (RTree α) → List α
    | [] => []
    | t :: ts => t.encodeLabels ++ encodeLabelsList ts

/-- Length invariants of `encodeShape` and `encodeLabels` on parameter-free trees. -/
theorem RTree.encode_length {α : Type} (t : RTree α) :
    t.paramList = [] →
      t.encodeShape.length = 2 * t.size ∧ t.encodeLabels.length = t.size := by
  refine RTree.ind
    (P := fun t => t.paramList = [] →
      t.encodeShape.length = 2 * t.size ∧ t.encodeLabels.length = t.size)
    (Q := fun cs => RTree.paramList.paramListList cs = [] →
      (RTree.encodeShape.encodeShapeList cs).length = 2 * RTree.size.sizeList cs ∧
      (RTree.encodeLabels.encodeLabelsList cs).length = RTree.size.sizeList cs)
    ?_ ?_ ?_ ?_ t
  · intro _ h; simp [RTree.paramList] at h
  · intro f cs ih h
    rcases ih h with ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · simp [RTree.encodeShape, RTree.size, h1]; omega
    · simp [RTree.encodeLabels, RTree.size, h2]; omega
  · intro _; simp [RTree.encodeShape.encodeShapeList, RTree.encodeLabels.encodeLabelsList,
      RTree.size.sizeList]
  · intro t ts iht ihts h
    simp only [RTree.paramList.paramListList, List.append_eq_nil_iff] at h
    rcases iht h.1 with ⟨h1t, h2t⟩
    rcases ihts h.2 with ⟨h1ts, h2ts⟩
    refine ⟨?_, ?_⟩
    · simp [RTree.encodeShape.encodeShapeList, RTree.size.sizeList, h1t, h1ts]; omega
    · simp [RTree.encodeLabels.encodeLabelsList, RTree.size.sizeList, h2t, h2ts]

/-- Every element of `encodeLabels t` belongs to `t.labels`. -/
theorem RTree.mem_encodeLabels_mem_labels {α : Type} [DecidableEq α] (t : RTree α) :
    ∀ a ∈ t.encodeLabels, a ∈ t.labels := by
  refine RTree.ind
    (P := fun t => ∀ a ∈ t.encodeLabels, a ∈ t.labels)
    (Q := fun cs => ∀ a ∈ RTree.encodeLabels.encodeLabelsList cs,
      a ∈ RTree.labels.labelsList cs)
    ?_ ?_ ?_ ?_ t
  · intro _ _ ha; simp [RTree.encodeLabels] at ha
  · intro f cs ih a ha
    simp only [RTree.encodeLabels, List.mem_cons] at ha
    simp only [RTree.labels, Finset.mem_insert]
    rcases ha with rfl | hcs
    · exact Or.inl rfl
    · exact Or.inr (ih a hcs)
  · intro _ ha; simp [RTree.encodeLabels.encodeLabelsList] at ha
  · intro t ts iht ihts a ha
    simp only [RTree.encodeLabels.encodeLabelsList, List.mem_append] at ha
    simp only [RTree.labels.labelsList, Finset.mem_union]
    rcases ha with ht | hts
    · exact Or.inl (iht a ht)
    · exact Or.inr (ihts a hts)

/-- Fuel-bounded decoder for `(encodeShape, encodeLabels)` proving injectivity without needing
Catalan numbers. -/
def RTree.decodeList {α : Type} :
    Nat → List Bool → List α → Option (List (RTree α) × List Bool × List α)
  | 0, _, _ => none
  | _ + 1, [], syms => some ([], [], syms)
  | _ + 1, false :: bs, syms => some ([], false :: bs, syms)
  | fuel + 1, true :: bs, a :: syms =>
    match decodeList fuel bs syms with
    | some (cs, false :: bs', syms') =>
      match decodeList fuel bs' syms' with
      | some (rest, bs'', syms'') => some (.node a cs :: rest, bs'', syms'')
      | none => none
    | _ => none
  | _ + 1, true :: _, [] => none

/-- Exact decoding of `encodeShapeList cs ++ false :: rb` and `encodeLabelsList cs ++ rs`. -/
theorem RTree.decodeList_encode {α : Type} :
    ∀ cs : List (RTree α), RTree.paramList.paramListList cs = [] →
      ∀ (fuel : Nat) (rb : List Bool) (rs : List α),
        (RTree.encodeShape.encodeShapeList cs).length < fuel →
        RTree.decodeList fuel (RTree.encodeShape.encodeShapeList cs ++ false :: rb)
          (RTree.encodeLabels.encodeLabelsList cs ++ rs) = some (cs, false :: rb, rs) := by
  have htree : ∀ t : RTree α,
      t.paramList = [] →
        ∀ (fuel : Nat) (ts : List (RTree α)) (rb : List Bool) (rs : List α),
          RTree.paramList.paramListList ts = [] →
          (∀ f rb' rs', (RTree.encodeShape.encodeShapeList ts).length < f →
            RTree.decodeList f (RTree.encodeShape.encodeShapeList ts ++ false :: rb')
              (RTree.encodeLabels.encodeLabelsList ts ++ rs') = some (ts, false :: rb', rs')) →
          t.encodeShape.length + (RTree.encodeShape.encodeShapeList ts).length < fuel →
          RTree.decodeList fuel
            (t.encodeShape ++ RTree.encodeShape.encodeShapeList ts ++ false :: rb)
            (t.encodeLabels ++ RTree.encodeLabels.encodeLabelsList ts ++ rs) =
            some (t :: ts, false :: rb, rs) := by
    intro t
    refine RTree.ind
      (P := fun t => t.paramList = [] →
        ∀ (fuel : Nat) (ts : List (RTree α)) (rb : List Bool) (rs : List α),
          RTree.paramList.paramListList ts = [] →
          (∀ f rb' rs', (RTree.encodeShape.encodeShapeList ts).length < f →
            RTree.decodeList f (RTree.encodeShape.encodeShapeList ts ++ false :: rb')
              (RTree.encodeLabels.encodeLabelsList ts ++ rs') = some (ts, false :: rb', rs')) →
          t.encodeShape.length + (RTree.encodeShape.encodeShapeList ts).length < fuel →
          RTree.decodeList fuel
            (t.encodeShape ++ RTree.encodeShape.encodeShapeList ts ++ false :: rb)
            (t.encodeLabels ++ RTree.encodeLabels.encodeLabelsList ts ++ rs) =
            some (t :: ts, false :: rb, rs))
      (Q := fun cs => RTree.paramList.paramListList cs = [] →
        ∀ (fuel : Nat) (rb : List Bool) (rs : List α),
          (RTree.encodeShape.encodeShapeList cs).length < fuel →
          RTree.decodeList fuel (RTree.encodeShape.encodeShapeList cs ++ false :: rb)
            (RTree.encodeLabels.encodeLabelsList cs ++ rs) = some (cs, false :: rb, rs))
      ?_ ?_ ?_ ?_ t
    · intro _ h; simp [RTree.paramList] at h
    · intro f cs ih h fuel ts rb rs _ ihts hfuel
      cases fuel with
      | zero => omega
      | succ m =>
        simp only [RTree.encodeShape, RTree.encodeLabels] at hfuel ⊢
        simp only [List.cons_append, List.append_assoc, List.nil_append] at hfuel ⊢
        have hlen1 : (RTree.encodeShape.encodeShapeList cs).length < m := by
          simp only [List.length_cons, List.length_append] at hfuel
          omega
        have hlen2 : (RTree.encodeShape.encodeShapeList ts).length < m := by
          simp only [List.length_cons, List.length_append] at hfuel
          omega
        have h1 := ih h m (RTree.encodeShape.encodeShapeList ts ++ false :: rb)
          (RTree.encodeLabels.encodeLabelsList ts ++ rs) hlen1
        have h2 := ihts m rb rs hlen2
        simp only [RTree.decodeList]
        rw [h1]
        dsimp only
        rw [h2]
    · intro _ fuel rb rs hfuel
      cases fuel with
      | zero => omega
      | succ m =>
        simp [RTree.encodeShape.encodeShapeList, RTree.encodeLabels.encodeLabelsList,
          RTree.decodeList]
    · intro t ts iht ihts h fuel rb rs hfuel
      simp only [RTree.paramList.paramListList, List.append_eq_nil_iff] at h
      simp only [RTree.encodeShape.encodeShapeList, List.length_append] at hfuel
      have hstep := iht h.1 fuel ts rb rs h.2 (ihts h.2) hfuel
      simpa [RTree.encodeShape.encodeShapeList, RTree.encodeLabels.encodeLabelsList,
        List.append_assoc] using hstep
  intro cs
  induction cs with
  | nil =>
    intro _ fuel rb rs hfuel
    cases fuel with
    | zero => omega
    | succ m =>
      simp [RTree.encodeShape.encodeShapeList, RTree.encodeLabels.encodeLabelsList,
        RTree.decodeList]
  | cons t ts ihts =>
    intro h fuel rb rs hfuel
    simp only [RTree.paramList.paramListList, List.append_eq_nil_iff] at h
    simp only [RTree.encodeShape.encodeShapeList, List.length_append] at hfuel
    have hstep := htree t h.1 fuel ts rb rs h.2 (ihts h.2) hfuel
    simpa [RTree.encodeShape.encodeShapeList, RTree.encodeLabels.encodeLabelsList,
      List.append_assoc] using hstep

/-- Injectivity of `(encodeShape, encodeLabels)` on parameter-free trees. -/
theorem RTree.encode_injective {α : Type} {t₁ t₂ : RTree α}
    (h₁ : t₁.paramList = []) (h₂ : t₂.paramList = [])
    (hs : t₁.encodeShape = t₂.encodeShape) (hl : t₁.encodeLabels = t₂.encodeLabels) :
    t₁ = t₂ := by
  set fuel := t₁.encodeShape.length + 1
  have d1 := RTree.decodeList_encode [t₁] (by simp [RTree.paramList.paramListList, h₁])
    fuel [] [] (by simp [RTree.encodeShape.encodeShapeList, fuel])
  have d2 := RTree.decodeList_encode [t₂] (by simp [RTree.paramList.paramListList, h₂])
    fuel [] [] (by simp [RTree.encodeShape.encodeShapeList, ← hs, fuel])
  simp only [RTree.encodeShape.encodeShapeList, RTree.encodeLabels.encodeLabelsList,
    List.append_nil, hs, hl] at d1 d2
  rw [d1] at d2
  injection d2 with hp
  injection hp with hlist _
  injection hlist

/-- Finite set of all lists of length `len` with entries in `A`. -/
def allListsOfLen {α : Type} [DecidableEq α] (A : Finset α) : Nat → Finset (List α)
  | 0 => {[]}
  | k + 1 => (A ×ˢ allListsOfLen A k).image (fun p => p.1 :: p.2)

/-- Membership in `allListsOfLen A k` for any list of length `k` over `A`. -/
theorem mem_allListsOfLen {α : Type} [DecidableEq α] (A : Finset α) :
    ∀ (l : List α), (∀ a ∈ l, a ∈ A) → l ∈ allListsOfLen A l.length
  | [], _ => by simp [allListsOfLen]
  | a :: l, h => by
    simp only [List.length_cons, allListsOfLen, Finset.mem_image, Finset.mem_product]
    exact ⟨(a, l), ⟨h a (by simp), mem_allListsOfLen A l (fun b hb => h b (by simp [hb]))⟩, rfl⟩

/-- Cardinality upper bound `(allListsOfLen A k).card ≤ A.card ^ k`. -/
theorem card_allListsOfLen_le {α : Type} [DecidableEq α] (A : Finset α) :
    ∀ k : Nat, (allListsOfLen A k).card ≤ A.card ^ k
  | 0 => by simp [allListsOfLen]
  | k + 1 => by
    simp only [allListsOfLen]
    calc
      ((A ×ˢ allListsOfLen A k).image (fun p => p.1 :: p.2)).card
          ≤ (A ×ˢ allListsOfLen A k).card := Finset.card_image_le
      _ = A.card * (allListsOfLen A k).card := Finset.card_product _ _
      _ ≤ A.card * A.card ^ k := Nat.mul_le_mul_left _ (card_allListsOfLen_le A k)
      _ = A.card ^ (k + 1) := by rw [pow_succ']

/-- Geometric-sum bound for `Lemma 2`: `3 * ∑_{k=0}^{n-1} (4 * σ) ^ (k + 1) ≤ 4 * (4 * σ) ^ n`. -/
theorem three_mul_sum_four_sigma_pow_le (σ : Nat) :
    ∀ n : Nat, 3 * (∑ k ∈ Finset.range n, (4 * σ) ^ (k + 1)) ≤ 4 * (4 * σ) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := three_mul_sum_four_sigma_pow_le σ n
    rw [Finset.sum_range_succ, Nat.mul_add]
    by_cases hσ : σ = 0
    · subst hσ; simp
    · have h4 : 4 ≤ 4 * σ := by omega
      have hpow : 4 * (4 * σ) ^ n ≤ (4 * σ) ^ (n + 1) := by
        conv_rhs => rw [pow_succ']
        exact Nat.mul_le_mul_right _ h4
      omega

/-- **GHJL15 Lemma 2** (`lemma-counting`): any finite set `S` of parameter-free ranked ordered
trees with `1 ≤ |t| ≤ n` and labels drawn from `alph` (`|alph| = σ`) satisfies
`3 * S.card ≤ 4 * (4 * σ) ^ n`. -/
theorem ghjl15_lemma2_tree_counting {α : Type} [DecidableEq α]
    (alph : Finset α) (n : Nat) (S : Finset (RTree α))
    (hS : ∀ t ∈ S, t.paramList = [] ∧ 1 ≤ t.size ∧ t.size ≤ n ∧ t.labels ⊆ alph) :
    3 * S.card ≤ 4 * (4 * alph.card) ^ n := by
  let boolSet : Finset Bool := {false, true}
  have hbool : boolSet.card = 2 := by decide
  let codes : Finset (List Bool × List α) :=
    (Finset.range n).biUnion (fun k =>
      allListsOfLen boolSet (2 * (k + 1)) ×ˢ allListsOfLen alph (k + 1))
  let enc : RTree α → List Bool × List α := fun t => (t.encodeShape, t.encodeLabels)
  have hsub : S.image enc ⊆ codes := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨t, ht, rfl⟩
    rcases hS t ht with ⟨hp0, hs1, hs2, hlab⟩
    rcases RTree.encode_length t hp0 with ⟨hl1, hl2⟩
    simp only [codes, Finset.mem_biUnion, Finset.mem_range, Finset.mem_product]
    refine ⟨t.size - 1, by omega, ?_, ?_⟩
    · have hlen1 : t.encodeShape.length = 2 * (t.size - 1 + 1) := by omega
      rw [← hlen1]
      exact mem_allListsOfLen boolSet t.encodeShape (fun b _ => by cases b <;> simp [boolSet])
    · have hlen2 : t.encodeLabels.length = t.size - 1 + 1 := by omega
      rw [← hlen2]
      exact mem_allListsOfLen alph t.encodeLabels
        (fun a ha => hlab (RTree.mem_encodeLabels_mem_labels t a ha))
  have hinj : Set.InjOn enc S := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 := (hS t₁ ht₁).1
    have h2 := (hS t₂ ht₂).1
    have hs : t₁.encodeShape = t₂.encodeShape := congrArg Prod.fst heq
    have hl : t₁.encodeLabels = t₂.encodeLabels := congrArg Prod.snd heq
    exact RTree.encode_injective h1 h2 hs hl
  have hcard : S.card ≤ codes.card := by
    rw [← Finset.card_image_of_injOn hinj]
    exact Finset.card_le_card hsub
  have hsum_le : ∀ (s : Finset Nat) (f g : Nat → Nat),
      (∀ k ∈ s, f k ≤ g k) → ∑ k ∈ s, f k ≤ ∑ k ∈ s, g k := by
    intro s f g hfg
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ihs =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact Nat.add_le_add (hfg a (Finset.mem_insert_self a s))
        (ihs (fun k hk => hfg k (Finset.mem_insert_of_mem hk)))
  have hcodes : codes.card ≤ ∑ k ∈ Finset.range n, (4 * alph.card) ^ (k + 1) := by
    calc
      codes.card ≤ ∑ k ∈ Finset.range n,
          (allListsOfLen boolSet (2 * (k + 1)) ×ˢ allListsOfLen alph (k + 1)).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ k ∈ Finset.range n, (4 * alph.card) ^ (k + 1) := by
        apply hsum_le
        intro k _
        rw [Finset.card_product]
        have h1 := card_allListsOfLen_le boolSet (2 * (k + 1))
        have h2 := card_allListsOfLen_le alph (k + 1)
        rw [hbool, Nat.pow_mul, show (2 : Nat) ^ 2 = 4 by rfl] at h1
        rw [Nat.mul_pow]
        exact Nat.mul_le_mul h1 h2
  exact le_trans (Nat.mul_le_mul_left 3 (le_trans hcard hcodes))
    (three_mul_sum_four_sigma_pow_le alph.card n)

/-! ## Section 4: Balanced Tree Splitting (`Lemma 6`) and Ruzzo Rank-Reduction Splitting -/

/-- Split a nonempty list of trees at a child of maximum `size`. -/
def listSplitMaxSize {α : Type} :
    List (RTree α) → Option (List (RTree α) × RTree α × List (RTree α))
  | [] => none
  | x :: xs =>
    match listSplitMaxSize xs with
    | none => some ([], x, [])
    | some (l, y, r) =>
      if y.size ≤ x.size then some ([], x, xs)
      else some (x :: l, y, r)

/-- Specification of `listSplitMaxSize`: reconstructs the list and maximizes `size`. -/
theorem listSplitMaxSize_spec {α : Type} :
    ∀ cs : List (RTree α), cs ≠ [] →
      ∃ l v r, listSplitMaxSize cs = some (l, v, r) ∧
        cs = l ++ v :: r ∧
        (∀ x ∈ cs, x.size ≤ v.size) ∧
        RTree.size.sizeList cs ≤ cs.length * v.size
  | [], h => absurd rfl h
  | x :: [], _ => by
    refine ⟨[], x, [], rfl, rfl, ?_, ?_⟩
    · intro y hy; simp at hy; subst hy; exact Nat.le_refl _
    · simp [RTree.size.sizeList]
  | x :: y :: rest, _ => by
    rcases listSplitMaxSize_spec (y :: rest) (List.cons_ne_nil _ _) with
      ⟨l, v, r, hrec, hcs, hmax, hsum⟩
    rw [listSplitMaxSize]
    simp only [hrec]
    split_ifs with hvx
    · refine ⟨[], x, y :: rest, rfl, rfl, ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hrest
        · exact Nat.le_refl _
        · exact le_trans (hmax z hrest) hvx
      · have hmul : (y :: rest).length * v.size ≤ (y :: rest).length * x.size :=
          Nat.mul_le_mul_left _ hvx
        have hlen : (x :: y :: rest).length = (y :: rest).length + 1 := rfl
        have hsz : RTree.size.sizeList (x :: y :: rest) =
            x.size + RTree.size.sizeList (y :: rest) := rfl
        rw [hlen, hsz]
        nlinarith
    · refine ⟨x :: l, v, r, rfl, by simp [hcs], ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hrest
        · omega
        · exact hmax z hrest
      · have hlen : (x :: y :: rest).length = (y :: rest).length + 1 := rfl
        have hsz : RTree.size.sizeList (x :: y :: rest) =
            x.size + RTree.size.sizeList (y :: rest) := rfl
        rw [hlen, hsz]
        nlinarith

/-- Internal recursive worker for `Lemma 6`: descends from a heavy node `u` until encountering
a child `v` whose size satisfies `(dv + 2) * |v| ≤ (dv + 1) * totalSize`. -/
def findBalancedSplitGo {α : Type} (totalSize : Nat) : RTree α → PatCtx α × RTree α
  | .param i => (.hole, .param i)
  | .node f cs =>
    match h : listSplitMaxSize cs with
    | none => (.hole, .node f cs)
    | some (left, v, right) =>
      have hv_lt : v.size < (RTree.node f cs).size := by
        have hne : cs ≠ [] := by
          intro he; subst he; simp [listSplitMaxSize] at h
        rcases listSplitMaxSize_spec cs hne with ⟨l', v', r', h', hcs, _, _⟩
        rw [h] at h'
        injection h' with hp
        injection hp with _ hp2
        injection hp2 with hv _
        subst hv
        rw [hcs]
        simp [RTree.size, RTree.sizeList_append, RTree.size.sizeList]
        omega
      match v with
      | .param i => (.node f left .hole right, .param i)
      | .node g ds =>
        if (ds.length + 2) * (RTree.node g ds).size ≤ (ds.length + 1) * totalSize then
          (.node f left .hole right, .node g ds)
        else
          let res := findBalancedSplitGo totalSize (.node g ds)
          (.node f left res.1 right, res.2)
termination_by u => u.size

/-- Helper predicate: `u` is a non-parameter node exceeding the `Lemma 6` threshold relative to
`totalSize`. -/
def RTree.IsHeavy {α : Type} (totalSize : Nat) : RTree α → Prop
  | .param _ => False
  | .node f cs => (cs.length + 1) * totalSize < (cs.length + 2) * (RTree.node f cs).size

/-- Inductively verified specification of `findBalancedSplitGo`. -/
theorem findBalancedSplitGo_spec {α : Type} (r totalSize : Nat)
    (htot : 2 ≤ totalSize) :
    ∀ u : RTree α,
      u.maxArity ≤ r →
      u.IsHeavy totalSize →
      let res := findBalancedSplitGo totalSize u
      res.1 ≠ .hole ∧
      res.1.fill res.2 = u ∧
      totalSize ≤ 2 * (r + 2) * res.2.size ∧
      (r + 2) * res.2.size ≤ (r + 1) * totalSize := by
  intro u
  induction hsz : u.size using Nat.strong_induction_on generalizing u with
  | h k ih =>
    intro hma hheavy
    cases u with
    | param _ => exact hheavy.elim
    | node f cs =>
      simp only [RTree.IsHeavy] at hheavy
      have husz : 2 ≤ (RTree.node f cs).size := by
        by_contra hc
        have hle1 : (RTree.node f cs).size ≤ 1 := by omega
        have h1 : (cs.length + 2) * (RTree.node f cs).size ≤ cs.length + 2 := by
          simpa using Nat.mul_le_mul_left (cs.length + 2) hle1
        have h2 : (cs.length + 1) * 2 ≤ (cs.length + 1) * totalSize :=
          Nat.mul_le_mul_left _ htot
        nlinarith
      have hne : cs ≠ [] := by
        intro he; subst he; simp [RTree.size, RTree.size.sizeList] at husz
      rcases listSplitMaxSize_spec cs hne with ⟨left, v, right, hsp, hcs, _, hsum⟩
      have hcs_len : 1 ≤ cs.length := by
        cases cs with
        | nil => exact absurd rfl hne
        | cons _ _ => simp
      have hcs_r : cs.length ≤ r := by
        simp only [RTree.maxArity, Nat.max_le] at hma; exact hma.1
      have hma_v : v.maxArity ≤ r := by
        simp only [RTree.maxArity, hcs, RTree.maxArityList_append,
          RTree.maxArity.maxArityList, Nat.max_le] at hma
        exact hma.2.2.1
      have hv_lb : totalSize ≤ 2 * (r + 2) * v.size := by
        have husz_eq : (RTree.node f cs).size = 1 + RTree.size.sizeList cs := rfl
        have hmul1 : (cs.length + 1) * totalSize + 1 ≤
            (cs.length + 2) * (cs.length * v.size + 1) := by
          have : (RTree.node f cs).size ≤ cs.length * v.size + 1 := by omega
          exact le_trans (Nat.succ_le_of_lt hheavy) (Nat.mul_le_mul_left (cs.length + 2) this)
        have hstep : cs.length * totalSize ≤ 2 * cs.length * (cs.length + 2) * v.size := by
          nlinarith
        have hcancel : totalSize ≤ 2 * (cs.length + 2) * v.size := by
          have hstep' : cs.length * totalSize ≤ cs.length * (2 * (cs.length + 2) * v.size) := by
            linarith
          exact Nat.le_of_mul_le_mul_left hstep' (by omega)
        exact le_trans hcancel (Nat.mul_le_mul_right _ (by omega))
      have hv_pos : 1 ≤ v.size := by
        by_contra h0
        have : v.size = 0 := by omega
        rw [this] at hv_lb
        omega
      have hv_lt : v.size < k := by
        rw [← hsz, hcs]
        simp [RTree.size, RTree.sizeList_append, RTree.size.sizeList]
        omega
      cases v with
      | param _ => simp [RTree.size] at hv_pos
      | node g ds =>
        unfold findBalancedSplitGo
        split
        · rename_i heq; rw [hsp] at heq; cases heq
        · rename_i left' v' right' heq
          rw [hsp] at heq
          injection heq with hp
          injection hp with hl' hp2
          injection hp2 with hv' hr'
          subst hl'; subst hv'; subst hr'
          dsimp only
          split_ifs with hstop
          · refine ⟨by simp, by simp [PatCtx.fill, hcs], hv_lb, ?_⟩
            have hds_r : ds.length ≤ r := by
              simp only [RTree.maxArity, Nat.max_le] at hma_v; exact hma_v.1
            have hcross : (r + 2) * (ds.length + 1) ≤ (r + 1) * (ds.length + 2) := by nlinarith
            have h1 : (ds.length + 2) * ((r + 2) * (RTree.node g ds).size) ≤
                (ds.length + 2) * ((r + 1) * totalSize) := by
              calc
                (ds.length + 2) * ((r + 2) * (RTree.node g ds).size)
                    = (r + 2) * ((ds.length + 2) * (RTree.node g ds).size) := by ring
                _ ≤ (r + 2) * ((ds.length + 1) * totalSize) := Nat.mul_le_mul_left _ hstop
                _ = ((r + 2) * (ds.length + 1)) * totalSize := by ring
                _ ≤ ((r + 1) * (ds.length + 2)) * totalSize := Nat.mul_le_mul_right _ hcross
                _ = (ds.length + 2) * ((r + 1) * totalSize) := by ring
            exact Nat.le_of_mul_le_mul_left h1 (by omega)
          · have hrec := ih (RTree.node g ds).size hv_lt (RTree.node g ds) rfl hma_v
              (by simp only [RTree.IsHeavy]; omega)
            rcases hrec with ⟨_, hfill, hlb, hub⟩
            refine ⟨by simp, ?_, hlb, hub⟩
            simp [PatCtx.fill, hfill, hcs]

/-- **GHJL15 Lemma 6** (`lemma:r-lemma`): every tree `t` with `|t| ≥ 2` and `maxArity ≤ r`
(`r ≥ 1`) admits a proper non-root split `(ctx, sub)` with `ctx.fill sub = t`,
`|t| ≤ 2 * (r + 2) * |sub|`, and `(r + 2) * |sub| ≤ (r + 1) * |t|`. -/
theorem ghjl15_lemma6_balanced_split {α : Type} {r : Nat} (_hr : 1 ≤ r) (t : RTree α)
    (hsz : 2 ≤ t.size) (hma : t.maxArity ≤ r) :
    let res := findBalancedSplitGo t.size t
    res.1 ≠ .hole ∧
    res.1.fill res.2 = t ∧
    1 ≤ res.1.toTop.size ∧
    1 ≤ res.2.size ∧
    res.1.toTop.size + res.2.size = t.size ∧
    t.size ≤ 2 * (r + 2) * res.2.size ∧
    (r + 2) * res.2.size ≤ (r + 1) * t.size := by
  have hheavy : t.IsHeavy t.size := by
    cases t with
    | param _ => simp [RTree.size] at hsz
    | node f cs => simp only [RTree.IsHeavy]; nlinarith
  rcases findBalancedSplitGo_spec r t.size hsz t hma hheavy with ⟨hne, hfill, hlb, hub⟩
  have htop : 1 ≤ (findBalancedSplitGo t.size t).1.toTop.size := PatCtx.toTop_size_pos hne
  have hsub : 1 ≤ (findBalancedSplitGo t.size t).2.size := by
    by_contra h0; have : (findBalancedSplitGo t.size t).2.size = 0 := by omega
    rw [this] at hlb; omega
  have hadd : (findBalancedSplitGo t.size t).1.toTop.size +
      (findBalancedSplitGo t.size t).2.size = t.size := by
    rw [PatCtx.size_toTop_add, hfill]
  exact ⟨hne, hfill, htop, hsub, hadd, hlb, hub⟩

/-- Find the first child in `cs` containing at least `2` parameters. -/
def listFindRankGe2 {α : Type} :
    List (RTree α) → Option (List (RTree α) × RTree α × List (RTree α))
  | [] => none
  | x :: xs =>
    if 2 ≤ x.rank then some ([], x, xs)
    else
      match listFindRankGe2 xs with
      | none => none
      | some (l, v, r) => some (x :: l, v, r)

/-- Specification of `listFindRankGe2`: returns a child of rank `≥ 2` iff one exists. -/
theorem listFindRankGe2_spec {α : Type} :
    ∀ cs : List (RTree α),
      (match listFindRankGe2 cs with
       | some (l, v, r) => cs = l ++ v :: r ∧ 2 ≤ v.rank
       | none => ∀ x ∈ cs, x.rank ≤ 1)
  | [] => by simp [listFindRankGe2]
  | x :: xs => by
    simp only [listFindRankGe2]
    split_ifs with hx
    · exact ⟨rfl, hx⟩
    · have ih := listFindRankGe2_spec xs
      cases h : listFindRankGe2 xs with
      | none =>
        rw [h] at ih
        intro z hz
        simp only [List.mem_cons] at hz
        rcases hz with rfl | hxs
        · omega
        · exact ih z hxs
      | some res =>
        rcases res with ⟨l, v, r⟩
        rw [h] at ih
        exact ⟨by simp [ih.1], ih.2⟩

/-- If every tree in `cs` has rank `≤ 1`, then `(paramListList cs).length ≤ cs.length`. -/
theorem paramListList_length_le_of_all_rank_le_one {α : Type} :
    ∀ cs : List (RTree α), (∀ x ∈ cs, x.rank ≤ 1) →
      (RTree.paramList.paramListList cs).length ≤ cs.length
  | [], _ => by simp [RTree.paramList.paramListList]
  | x :: xs, h => by
    have hx : x.rank ≤ 1 := h x (by simp)
    have hxs := paramListList_length_le_of_all_rank_le_one xs (fun y hy => h y (by simp [hy]))
    simp only [RTree.paramList.paramListList, List.length_append, List.length_cons, RTree.rank]
      at hx ⊢
    omega

/-- Ruzzo's minimal `≥ 2`-parameter subtree finder for rank-reduction splitting. -/
def findMinimalRankGe2 {α : Type} : RTree α → PatCtx α × RTree α
  | .param i => (.hole, .param i)
  | .node f cs =>
    match h : listFindRankGe2 cs with
    | none => (.hole, .node f cs)
    | some (left, v, right) =>
      have hv_lt : v.size < (RTree.node f cs).size := by
        have hsp := listFindRankGe2_spec cs
        rw [h] at hsp
        rw [hsp.1]
        simp [RTree.size, RTree.sizeList_append, RTree.size.sizeList]
        omega
      let res := findMinimalRankGe2 v
      (.node f left res.1 right, res.2)
termination_by u => u.size

/-- Specification of `findMinimalRankGe2`: when `u.rank ≥ 2` and `u.maxArity ≤ r`, finds a
subtree `sub` with `1 ≤ sub.size` and `2 ≤ sub.rank ≤ r`. -/
theorem findMinimalRankGe2_spec {α : Type} (r : Nat) :
    ∀ u : RTree α, 2 ≤ u.rank → u.maxArity ≤ r →
      let res := findMinimalRankGe2 u
      res.1.fill res.2 = u ∧
      1 ≤ res.2.size ∧
      2 ≤ res.2.rank ∧
      res.2.rank ≤ r := by
  intro u
  induction hsz : u.size using Nat.strong_induction_on generalizing u with
  | h k ih =>
    intro hrk hma
    cases u with
    | param _ => simp [RTree.rank, RTree.paramList] at hrk
    | node f cs =>
      unfold findMinimalRankGe2
      split
      · rename_i hnone
        have hsp := listFindRankGe2_spec cs
        rw [hnone] at hsp
        have hcs_r : cs.length ≤ r := by
          simp only [RTree.maxArity, Nat.max_le] at hma; exact hma.1
        have hle := paramListList_length_le_of_all_rank_le_one cs hsp
        refine ⟨rfl, by simp [RTree.size], hrk, ?_⟩
        simp only [RTree.rank, RTree.paramList] at hrk ⊢
        omega
      · rename_i left v right hsome
        have hsp := listFindRankGe2_spec cs
        rw [hsome] at hsp
        have hv_lt : v.size < k := by
          rw [← hsz, hsp.1]
          simp [RTree.size, RTree.sizeList_append, RTree.size.sizeList]
          omega
        have hma_v : v.maxArity ≤ r := by
          simp only [RTree.maxArity, hsp.1, RTree.maxArityList_append,
            RTree.maxArity.maxArityList, Nat.max_le] at hma
          exact hma.2.2.1
        rcases ih v.size hv_lt v rfl hsp.2 hma_v with ⟨hfill, hvs, hvr1, hvr2⟩
        exact ⟨by simp [PatCtx.fill, hfill, hsp.1], hvs, hvr1, hvr2⟩

/-- Ruzzo rank-reduction split (GHJL15 Section 5.1 / 5.5): any tree `t` with `1 ≤ r`,
`t.maxArity ≤ r`, and `t.rank = r + 1` splits strictly into two non-empty patterns `toTop` and
`sub` both of rank `≤ r`. -/
theorem ruzzo_rank_reduce_split {α : Type} {r : Nat} (hr : 1 ≤ r) (t : RTree α)
    (hrk : t.rank = r + 1) (hma : t.maxArity ≤ r) :
    let res := findMinimalRankGe2 t
    res.1 ≠ .hole ∧
    res.1.fill res.2 = t ∧
    1 ≤ res.1.toTop.size ∧
    1 ≤ res.2.size ∧
    res.1.toTop.size + res.2.size = t.size ∧
    res.1.toTop.rank ≤ r ∧
    res.2.rank ≤ r := by
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hle1 : t.maxArity ≤ 1 := by omega
    have h1 := RTree.rank_le_one_of_maxArity_le_one t hle1
    omega
  have hrk2 : 2 ≤ t.rank := by omega
  rcases findMinimalRankGe2_spec r t hrk2 hma with ⟨hfill, hsub_sz, hsub_r1, hsub_r2⟩
  have hne : (findMinimalRankGe2 t).1 ≠ .hole := by
    cases t with
    | param _ => simp [RTree.rank, RTree.paramList] at hrk2
    | node f cs =>
      unfold findMinimalRankGe2
      split
      · rename_i hnone
        have hsp := listFindRankGe2_spec cs
        rw [hnone] at hsp
        have hle := paramListList_length_le_of_all_rank_le_one cs hsp
        have hcs_r : cs.length ≤ r := by
          simp only [RTree.maxArity, Nat.max_le] at hma; exact hma.1
        simp only [RTree.rank, RTree.paramList] at hrk
        omega
      · simp
  have htop_sz : 1 ≤ (findMinimalRankGe2 t).1.toTop.size := PatCtx.toTop_size_pos hne
  have hadd : (findMinimalRankGe2 t).1.toTop.size + (findMinimalRankGe2 t).2.size = t.size := by
    rw [PatCtx.size_toTop_add, hfill]
  have hrk_add := ((findMinimalRankGe2 t).1.rank_spec (findMinimalRankGe2 t).2).2
  rw [hfill] at hrk_add
  exact ⟨hne, hfill, htop_sz, hsub_sz, hadd, by omega, hsub_r2⟩

/-! ## Section 5: Weakly Balanced Binary Trees and Minimal DAG Size (`Theorem 10`) -/

/-- A full binary tree whose leaves and binary internal nodes carry labels from `β`. -/
inductive FullBinTree (β : Type) where
  | leaf (lbl : β)
  | branch (lbl : β) (left right : FullBinTree β)
  deriving DecidableEq, Repr

/-- Number of leaves of a `FullBinTree`. -/
def FullBinTree.leafCount {β : Type} : FullBinTree β → Nat
  | .leaf _ => 1
  | .branch _ l r => l.leafCount + r.leafCount

/-- Every `FullBinTree` has at least one leaf. -/
theorem FullBinTree.leafCount_pos {β : Type} : ∀ t : FullBinTree β, 1 ≤ t.leafCount
  | .leaf _ => Nat.le_refl 1
  | .branch _ l r => by
    have hl := l.leafCount_pos
    have hr := r.leafCount_pos
    simp [FullBinTree.leafCount]; omega

/-- Total number of nodes of a `FullBinTree`. -/
def FullBinTree.size {β : Type} : FullBinTree β → Nat
  | .leaf _ => 1
  | .branch _ l r => 1 + l.size + r.size

/-- Exact full-binary-tree identity: `t.size = 2 * t.leafCount - 1`. -/
theorem FullBinTree.size_eq_two_mul_leafCount_sub_one {β : Type} :
    ∀ t : FullBinTree β, t.size + 1 = 2 * t.leafCount
  | .leaf _ => rfl
  | .branch _ l r => by
    have hl := l.size_eq_two_mul_leafCount_sub_one
    have hr := r.size_eq_two_mul_leafCount_sub_one
    simp only [FullBinTree.size, FullBinTree.leafCount]
    omega

/-- Edge depth of a `FullBinTree`. -/
def FullBinTree.depth {β : Type} : FullBinTree β → Nat
  | .leaf _ => 0
  | .branch _ l r => max l.depth r.depth + 1

/-- Set of all node labels occurring in a `FullBinTree`. -/
def FullBinTree.labels {β : Type} [DecidableEq β] : FullBinTree β → Finset β
  | .leaf a => {a}
  | .branch a l r => insert a (l.labels ∪ r.labels)

/-- Set of all distinct subtrees of a `FullBinTree` (isomorphism classes = nodes of the minimal
DAG). -/
def FullBinTree.subtrees {β : Type} [DecidableEq β] : FullBinTree β → Finset (FullBinTree β)
  | .leaf a => {.leaf a}
  | .branch a l r => insert (.branch a l r) (l.subtrees ∪ r.subtrees)

/-- Exact size of the unique minimal DAG of `t`. -/
def FullBinTree.dagSize {β : Type} [DecidableEq β] (t : FullBinTree β) : Nat :=
  t.subtrees.card

/-- Every subtree `s ∈ t.subtrees` has `s.labels ⊆ t.labels`. -/
theorem FullBinTree.labels_subset_of_mem_subtrees {β : Type} [DecidableEq β] :
    ∀ {t s : FullBinTree β}, s ∈ t.subtrees → s.labels ⊆ t.labels
  | .leaf a, s, hs => by
    simp only [FullBinTree.subtrees, Finset.mem_singleton] at hs
    subst hs; exact Finset.Subset.rfl
  | .branch a l r, s, hs => by
    simp only [FullBinTree.subtrees, Finset.mem_insert, Finset.mem_union] at hs
    rcases hs with rfl | hl | hr
    · exact Finset.Subset.rfl
    · exact Finset.Subset.trans (labels_subset_of_mem_subtrees hl)
        (Finset.Subset.trans Finset.subset_union_left (Finset.subset_insert _ _))
    · exact Finset.Subset.trans (labels_subset_of_mem_subtrees hr)
        (Finset.Subset.trans Finset.subset_union_right (Finset.subset_insert _ _))

/-- Minimal DAG size never exceeds total node count `t.size`. -/
theorem FullBinTree.dagSize_le_size {β : Type} [DecidableEq β] :
    ∀ t : FullBinTree β, t.dagSize ≤ t.size
  | .leaf _ => by simp [FullBinTree.dagSize, FullBinTree.subtrees, FullBinTree.size]
  | .branch a l r => by
    have hl := l.dagSize_le_size
    have hr := r.dagSize_le_size
    simp only [FullBinTree.dagSize, FullBinTree.subtrees, FullBinTree.size] at hl hr ⊢
    calc
      (insert (FullBinTree.branch a l r) (l.subtrees ∪ r.subtrees)).card
          ≤ 1 + (l.subtrees ∪ r.subtrees).card := by
            have := Finset.card_insert_le (FullBinTree.branch a l r) (l.subtrees ∪ r.subtrees)
            omega
      _ ≤ 1 + (l.subtrees.card + r.subtrees.card) :=
            Nat.add_le_add_left (Finset.card_union_le _ _) 1
      _ ≤ 1 + l.size + r.size := by omega

/-- Canonical embedding of `FullBinTree β` into parameter-free `RTree β`. -/
def FullBinTree.toRTree {β : Type} : FullBinTree β → RTree β
  | .leaf a => .node a []
  | .branch a l r => .node a [l.toRTree, r.toRTree]

/-- `FullBinTree.toRTree` is injective. -/
theorem FullBinTree.toRTree_injective {β : Type} :
    Function.Injective (@FullBinTree.toRTree β) := by
  intro t₁
  induction t₁ with
  | leaf a =>
    intro t₂ h
    cases t₂ with
    | leaf b => simp [FullBinTree.toRTree] at h; rw [h]
    | branch _ _ _ => simp [FullBinTree.toRTree] at h
  | branch a l₁ r₁ ihl ihr =>
    intro t₂ h
    cases t₂ with
    | leaf _ => simp [FullBinTree.toRTree] at h
    | branch b l₂ r₂ =>
      simp only [FullBinTree.toRTree, RTree.node.injEq, List.cons.injEq, and_true] at h
      rcases h with ⟨rfl, hl, hr⟩
      rw [ihl hl, ihr hr]

/-- Invariants of `FullBinTree.toRTree`: parameter-free, same `size`, same `labels`. -/
theorem FullBinTree.toRTree_spec {β : Type} [DecidableEq β] :
    ∀ t : FullBinTree β,
      t.toRTree.paramList = [] ∧ t.toRTree.size = t.size ∧ t.toRTree.labels = t.labels
  | .leaf a => by
    simp [FullBinTree.toRTree, RTree.paramList, RTree.paramList.paramListList, RTree.size,
      RTree.size.sizeList, FullBinTree.size, RTree.labels, RTree.labels.labelsList,
      FullBinTree.labels]
  | .branch a l r => by
    rcases l.toRTree_spec with ⟨hp1, hs1, hl1⟩
    rcases r.toRTree_spec with ⟨hp2, hs2, hl2⟩
    refine ⟨?_, ?_, ?_⟩
    · simp [FullBinTree.toRTree, RTree.paramList, RTree.paramList.paramListList, hp1, hp2]
    · simp [FullBinTree.toRTree, RTree.size, RTree.size.sizeList, FullBinTree.size, hs1, hs2]
      omega
    · simp [FullBinTree.toRTree, RTree.labels, RTree.labels.labelsList, FullBinTree.labels,
        hl1, hl2]

/-- **GHJL15 Theorem 10, Claim 1**: the number of distinct subtrees of `t` with at most `k`
leaves and labels in `alph` (`|alph| = σ`) is at most `(16 * σ ^ 2) ^ k`. -/
theorem ghjl15_theorem10_claim1 {β : Type} [DecidableEq β]
    (alph : Finset β) (k : Nat) (S : Finset (FullBinTree β))
    (hS : ∀ s ∈ S, s.leafCount ≤ k ∧ s.labels ⊆ alph) :
    S.card ≤ (16 * alph.card ^ 2) ^ k := by
  by_cases hne : S.Nonempty
  · rcases hne with ⟨s₀, hs₀⟩
    rcases hS s₀ hs₀ with ⟨hlc₀, hlab₀⟩
    have hk : 1 ≤ k := le_trans s₀.leafCount_pos hlc₀
    have hσ : 1 ≤ alph.card := by
      cases s₀ with
      | leaf a => exact Finset.card_pos.mpr ⟨a, hlab₀ (by simp [FullBinTree.labels])⟩
      | branch a _ _ => exact Finset.card_pos.mpr ⟨a, hlab₀ (by simp [FullBinTree.labels])⟩
    have hcard_eq : S.card = (S.image FullBinTree.toRTree).card :=
      (Finset.card_image_of_injective S FullBinTree.toRTree_injective).symm
    have hcnt := ghjl15_lemma2_tree_counting alph (2 * k - 1) (S.image FullBinTree.toRTree) (by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨s, hs, rfl⟩
      rcases hS s hs with ⟨hlc, hlab⟩
      rcases s.toRTree_spec with ⟨hp, hsz, hlb⟩
      have hbin := s.size_eq_two_mul_leafCount_sub_one
      have hpos := s.leafCount_pos
      refine ⟨hp, ?_, ?_, ?_⟩
      · omega
      · omega
      · rw [hlb]; exact hlab)
    rw [← hcard_eq] at hcnt
    have hmul : 3 * alph.card * S.card ≤ 4 * alph.card * (4 * alph.card) ^ (2 * k - 1) := by
      calc
        3 * alph.card * S.card = alph.card * (3 * S.card) := by ring
        _ ≤ alph.card * (4 * (4 * alph.card) ^ (2 * k - 1)) := Nat.mul_le_mul_left _ hcnt
        _ = 4 * alph.card * (4 * alph.card) ^ (2 * k - 1) := by ring
    have hpow : 4 * alph.card * (4 * alph.card) ^ (2 * k - 1) = (16 * alph.card ^ 2) ^ k := by
      have hexp : 2 * k - 1 + 1 = 2 * k := by omega
      calc
        4 * alph.card * (4 * alph.card) ^ (2 * k - 1)
            = (4 * alph.card) ^ (2 * k - 1 + 1) := by rw [pow_succ']
        _ = (4 * alph.card) ^ (2 * k) := by rw [hexp]
        _ = ((4 * alph.card) ^ 2) ^ k := by rw [Nat.pow_mul]
        _ = (16 * alph.card ^ 2) ^ k := by ring
    have hle : S.card ≤ 3 * alph.card * S.card := by
      have : 1 ≤ 3 * alph.card := by omega
      simpa using Nat.mul_le_mul_right S.card this
    exact le_trans hle (hpow ▸ hmul)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    exact Nat.zero_le _

/-- Rational `(1 / q)`-balance at a single internal node of a `FullBinTree`:
`r.leafCount ≤ q * l.leafCount ∧ l.leafCount ≤ q * r.leafCount`. -/
def FullBinTree.NodeBalanced {β : Type} (q : Nat) : FullBinTree β → Prop
  | .leaf _ => True
  | .branch _ l r => r.leafCount ≤ q * l.leafCount ∧ l.leafCount ≤ q * r.leafCount

/-- A `FullBinTree` is weakly `(1 / q)`-balanced iff for every parent–child pair of internal nodes,
at least one of the two is `NodeBalanced q`. -/
def FullBinTree.WeaklyBalanced {β : Type} (q : Nat) : FullBinTree β → Prop
  | .leaf _ => True
  | .branch a l r =>
    ((match l with
      | .leaf _ => True
      | .branch _ _ _ =>
          FullBinTree.NodeBalanced q (.branch a l r) ∨ FullBinTree.NodeBalanced q l) ∧
     (match r with
      | .leaf _ => True
      | .branch _ _ _ =>
          FullBinTree.NodeBalanced q (.branch a l r) ∨ FullBinTree.NodeBalanced q r)) ∧
    l.WeaklyBalanced q ∧ r.WeaklyBalanced q

/-- Number of nodes in `top(t, k)` (nodes of `t` with `leafCount > k`). -/
def FullBinTree.topTreeCount {β : Type} (k : Nat) : FullBinTree β → Nat
  | .leaf _ => if k < 1 then 1 else 0
  | .branch _ l r =>
    if k < l.leafCount + r.leafCount then
      1 + l.topTreeCount k + r.topTreeCount k
    else 0

/-- Number of leaves of `top(t, k)` (nodes with `leafCount > k` whose children both have
`leafCount ≤ k`). -/
def FullBinTree.topLeaves {β : Type} (k : Nat) : FullBinTree β → Nat
  | .leaf _ => if k < 1 then 1 else 0
  | .branch _ l r =>
    if k < l.leafCount + r.leafCount then
      if l.leafCount ≤ k ∧ r.leafCount ≤ k then 1
      else l.topLeaves k + r.topLeaves k
    else 0

/-- Length of the downward unary chain in `top(t, k)` starting from the root of `t`. -/
def FullBinTree.topRunLen {β : Type} (k : Nat) : FullBinTree β → Nat
  | .leaf _ => 0
  | .branch _ l r =>
    if k < l.leafCount + r.leafCount then
      if k < l.leafCount ∧ r.leafCount ≤ k then 1 + l.topRunLen k
      else if l.leafCount ≤ k ∧ k < r.leafCount then 1 + r.topRunLen k
      else 0
    else 0

/-- `topTreeCount k t = 0` whenever `t.leafCount ≤ k`. -/
theorem FullBinTree.topTreeCount_eq_zero {β : Type} (k : Nat) :
    ∀ t : FullBinTree β, t.leafCount ≤ k → t.topTreeCount k = 0
  | .leaf _, h => by simp [FullBinTree.leafCount] at h; simp [FullBinTree.topTreeCount]; omega
  | .branch _ l r, h => by
    simp only [FullBinTree.leafCount] at h
    simp [FullBinTree.topTreeCount]; omega

/-- `topLeaves k t = 0` whenever `t.leafCount ≤ k`. -/
theorem FullBinTree.topLeaves_eq_zero {β : Type} (k : Nat) :
    ∀ t : FullBinTree β, t.leafCount ≤ k → t.topLeaves k = 0
  | .leaf _, h => by simp [FullBinTree.leafCount] at h; simp [FullBinTree.topLeaves]; omega
  | .branch _ l r, h => by
    simp only [FullBinTree.leafCount] at h
    simp [FullBinTree.topLeaves]; omega

/-- Every `t` with `k < t.leafCount` has at least one leaf in `top(t, k)`. -/
theorem FullBinTree.topLeaves_pos {β : Type} (k : Nat) :
    ∀ t : FullBinTree β, k < t.leafCount → 1 ≤ t.topLeaves k
  | .leaf _, h => by simp [FullBinTree.leafCount] at h; simp [FullBinTree.topLeaves, h]
  | .branch _ l r, h => by
    simp only [FullBinTree.leafCount] at h
    simp only [FullBinTree.topLeaves, h, ↓reduceIte]
    split_ifs with hboth
    · exact Nat.le_refl 1
    · by_cases hl : k < l.leafCount
      · have := l.topLeaves_pos k hl; omega
      · have hr : k < r.leafCount := by omega
        have := r.topLeaves_pos k hr; omega

/-- Disjointness of `top(t, k)` leaves: `topLeaves k t * (k + 1) ≤ t.leafCount`. -/
theorem FullBinTree.topLeaves_mul_le {β : Type} (k : Nat) :
    ∀ t : FullBinTree β, t.topLeaves k * (k + 1) ≤ t.leafCount
  | .leaf _ => by
    simp only [FullBinTree.topLeaves, FullBinTree.leafCount]
    split_ifs <;> omega
  | .branch _ l r => by
    simp only [FullBinTree.topLeaves, FullBinTree.leafCount]
    split_ifs with h1 h2
    · omega
    · have hl := l.topLeaves_mul_le k
      have hr := r.topLeaves_mul_le k
      rw [Nat.add_mul]
      omega
    · omega

/-- Splitting `t.subtrees` into small subtrees (`leafCount ≤ k`) and top-tree subtrees
(`leafCount > k`). -/
theorem FullBinTree.dagSize_le_small_add_top {β : Type} [DecidableEq β] (k : Nat) :
    ∀ t : FullBinTree β,
      t.dagSize ≤ (t.subtrees.filter (fun s => s.leafCount ≤ k)).card + t.topTreeCount k := by
  have hlarge : ∀ t : FullBinTree β,
      (t.subtrees.filter (fun s => ¬ s.leafCount ≤ k)).card ≤ t.topTreeCount k := by
    intro t
    induction t with
    | leaf a =>
      simp only [FullBinTree.subtrees, FullBinTree.topTreeCount]
      by_cases h : k < 1
      · have hnot : ¬ (FullBinTree.leaf a).leafCount ≤ k := by
          simp [FullBinTree.leafCount]; omega
        rw [Finset.filter_singleton]
        simp [h, hnot]
      · have hle : (FullBinTree.leaf a).leafCount ≤ k := by
          simp [FullBinTree.leafCount]; omega
        rw [Finset.filter_singleton]
        simp [h, hle]
    | branch a l r ihl ihr =>
      by_cases hgt : k < l.leafCount + r.leafCount
      · simp only [FullBinTree.topTreeCount, hgt, ↓reduceIte]
        have hsub : (FullBinTree.branch a l r).subtrees.filter (fun s => ¬ s.leafCount ≤ k) ⊆
            insert (.branch a l r)
              (l.subtrees.filter (fun s => ¬ s.leafCount ≤ k) ∪
               r.subtrees.filter (fun s => ¬ s.leafCount ≤ k)) := by
          intro s hs
          simp only [FullBinTree.subtrees, Finset.mem_filter, Finset.mem_insert,
            Finset.mem_union] at hs ⊢
          rcases hs with ⟨rfl | hl | hr, hnk⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl ⟨hl, hnk⟩)
          · exact Or.inr (Or.inr ⟨hr, hnk⟩)
        calc
          ((FullBinTree.branch a l r).subtrees.filter (fun s => ¬ s.leafCount ≤ k)).card
              ≤ (insert (FullBinTree.branch a l r)
                  (l.subtrees.filter (fun s => ¬ s.leafCount ≤ k) ∪
                   r.subtrees.filter (fun s => ¬ s.leafCount ≤ k))).card :=
                Finset.card_le_card hsub
          _ ≤ 1 + (l.subtrees.filter (fun s => ¬ s.leafCount ≤ k) ∪
                   r.subtrees.filter (fun s => ¬ s.leafCount ≤ k)).card := by
                have := Finset.card_insert_le (FullBinTree.branch a l r)
                  (l.subtrees.filter (fun s => ¬ s.leafCount ≤ k) ∪
                   r.subtrees.filter (fun s => ¬ s.leafCount ≤ k))
                omega
          _ ≤ 1 + ((l.subtrees.filter (fun s => ¬ s.leafCount ≤ k)).card +
                   (r.subtrees.filter (fun s => ¬ s.leafCount ≤ k)).card) :=
                Nat.add_le_add_left (Finset.card_union_le _ _) 1
          _ ≤ 1 + l.topTreeCount k + r.topTreeCount k := by omega
      · have hle : (FullBinTree.branch a l r).leafCount ≤ k := by
          simp [FullBinTree.leafCount]; omega
        have hempty : (FullBinTree.branch a l r).subtrees.filter (fun s => ¬ s.leafCount ≤ k) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro s hs
          have hmono : ∀ {u v : FullBinTree β}, v ∈ u.subtrees → v.leafCount ≤ u.leafCount := by
            intro u
            induction u with
            | leaf b =>
              intro v hv; simp [FullBinTree.subtrees] at hv; subst hv; exact Nat.le_refl _
            | branch b ul ur ihul ihur =>
              intro v hv
              simp only [FullBinTree.subtrees, Finset.mem_insert, Finset.mem_union] at hv
              rcases hv with rfl | h1 | h2
              · exact Nat.le_refl _
              · have := ihul h1; simp [FullBinTree.leafCount]; omega
              · have := ihur h2; simp [FullBinTree.leafCount]; omega
          have := hmono hs
          omega
        rw [hempty]
        exact Nat.zero_le _
  intro t
  have hsub : t.subtrees ⊆
      t.subtrees.filter (fun s => s.leafCount ≤ k) ∪
      t.subtrees.filter (fun s => ¬ s.leafCount ≤ k) := by
    intro s hs
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases h : s.leafCount ≤ k
    · exact Or.inl ⟨hs, h⟩
    · exact Or.inr ⟨hs, h⟩
  have hpart : t.dagSize ≤
      (t.subtrees.filter (fun s => s.leafCount ≤ k)).card +
      (t.subtrees.filter (fun s => ¬ s.leafCount ≤ k)).card :=
    le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hlg := hlarge t
  omega

/-- Helper predicate capturing the parent-or-child `NodeBalanced` disjunction in a unary chain. -/
def FullBinTree.ChildOrParentBalanced {β : Type} (q : Nat) (u u' : FullBinTree β) : Prop :=
  match u with
  | .leaf _ => True
  | .branch _ _ _ =>
      (u'.leafCount ≤ q * u.leafCount ∧ u.leafCount ≤ q * u'.leafCount) ∨
      FullBinTree.NodeBalanced q u

/-- Pure-`ℕ` exponential leaf-count growth along a unary chain in `top(t, k)` of a weakly
`(1 / q)`-balanced tree: every `2` unary steps multiply `leafCount` by `(q + 1) / q`. -/
theorem FullBinTree.unary_chain_growth {β : Type} (q k : Nat) :
    ∀ (i : Nat) (t : FullBinTree β),
      t.WeaklyBalanced q → k < t.leafCount → 2 * i ≤ t.topRunLen k →
      (q + 1) ^ i * (k + 1) ≤ q ^ i * t.leafCount
  | 0, t, _, hgt, _ => by simp; omega
  | i + 1, t, hwb, hgt, hrun => by
    cases t with
    | leaf _ => simp [FullBinTree.topRunLen] at hrun
    | branch a l r =>
      simp only [FullBinTree.leafCount] at hgt
      simp only [FullBinTree.topRunLen, hgt, ↓reduceIte] at hrun
      rcases hwb with ⟨⟨hbl, hbr⟩, hwbl, hwbr⟩
      have hstep_branch : ∀ (u u' : FullBinTree β),
          u.WeaklyBalanced q →
          k < u.leafCount →
          u'.leafCount ≤ k →
          FullBinTree.ChildOrParentBalanced q u u' →
          2 * i + 1 ≤ u.topRunLen k →
          (q + 1) ^ (i + 1) * (k + 1) ≤ q ^ (i + 1) * (u.leafCount + u'.leafCount) := by
        intro u u' hwbu hgtu hleu hbal hrunu
        cases u with
        | leaf _ => simp [FullBinTree.topRunLen] at hrunu
        | branch a' w1 w2 =>
          simp only [FullBinTree.leafCount] at hgtu
          simp only [FullBinTree.topRunLen, hgtu, ↓reduceIte] at hrunu
          simp only [FullBinTree.ChildOrParentBalanced] at hbal
          rcases hwbu with ⟨_, hwb1, hwb2⟩
          have htwo : ∀ (w w' : FullBinTree β),
              w.WeaklyBalanced q →
              k < w.leafCount →
              w'.leafCount ≤ k →
              w.leafCount + w'.leafCount = w1.leafCount + w2.leafCount →
              ((w'.leafCount ≤ q * w.leafCount ∧ w.leafCount ≤ q * w'.leafCount) ↔
                FullBinTree.NodeBalanced q (.branch a' w1 w2)) →
              2 * i ≤ w.topRunLen k →
              (q + 1) ^ (i + 1) * (k + 1) ≤
                q ^ (i + 1) * (w1.leafCount + w2.leafCount + u'.leafCount) := by
            intro w w' hwbw hgtw _ hsum hnb hrunw
            have ih := FullBinTree.unary_chain_growth q k i w hwbw hgtw hrunw
            have hqmul : (q + 1) * w.leafCount ≤
                q * (w1.leafCount + w2.leafCount + u'.leafCount) := by
              rcases hbal with ⟨_, hu_le⟩ | hnbu
              · simp only [FullBinTree.leafCount] at hu_le
                nlinarith
              · have hww := hnb.mpr hnbu
                nlinarith
            calc
              (q + 1) ^ (i + 1) * (k + 1)
                  = (q + 1) * ((q + 1) ^ i * (k + 1)) := by rw [pow_succ']; ring
              _ ≤ (q + 1) * (q ^ i * w.leafCount) := Nat.mul_le_mul_left _ ih
              _ = q ^ i * ((q + 1) * w.leafCount) := by ring
              _ ≤ q ^ i * (q * (w1.leafCount + w2.leafCount + u'.leafCount)) :=
                  Nat.mul_le_mul_left _ hqmul
              _ = q ^ (i + 1) * (w1.leafCount + w2.leafCount + u'.leafCount) := by
                  rw [pow_succ']; ring
          split_ifs at hrunu with h1 h2
          · exact htwo w1 w2 hwb1 h1.1 h1.2 rfl
              (by simp [FullBinTree.NodeBalanced]) (by omega)
          · exact htwo w2 w1 hwb2 h2.2 h2.1 (Nat.add_comm _ _)
              (by simp [FullBinTree.NodeBalanced, and_comm]) (by omega)
          · omega
      split_ifs at hrun with h1 h2
      · have hbal' : FullBinTree.ChildOrParentBalanced q l r := by
          cases l with
          | leaf _ => trivial
          | branch _ _ _ => simpa [FullBinTree.ChildOrParentBalanced, FullBinTree.NodeBalanced] using hbl
        exact hstep_branch l r hwbl h1.1 h1.2 hbal' (by omega)
      · have hbal' : FullBinTree.ChildOrParentBalanced q r l := by
          cases r with
          | leaf _ => trivial
          | branch _ _ _ =>
              simpa [FullBinTree.ChildOrParentBalanced, FullBinTree.NodeBalanced, and_comm] using hbr
        have hres := hstep_branch r l hwbr h2.2 h2.1 hbal' (by omega)
        simpa [FullBinTree.leafCount, Nat.add_comm] using hres
      · omega

/-- Unary chain length upper bound in `top(t, k)`: if `q ^ (ℓ + 1) ≤ (q + 1) ^ ℓ` (`q ≥ 1`),
then `t.topRunLen k ≤ 2 * ℓ + 1`. -/
theorem FullBinTree.topRunLen_le {β : Type} {q ℓ : Nat} (hq : 1 ≤ q)
    (hpow : q ^ (ℓ + 1) ≤ (q + 1) ^ ℓ) (k : Nat) (t : FullBinTree β)
    (hwb : t.WeaklyBalanced q) :
    t.topRunLen k ≤ 2 * ℓ + 1 := by
  by_contra hgt_run
  have hge : 2 * ℓ + 2 ≤ t.topRunLen k := by omega
  cases t with
  | leaf _ => simp [FullBinTree.topRunLen] at hge
  | branch a l r =>
    have hgt : k < l.leafCount + r.leafCount := by
      by_contra hc; simp [FullBinTree.topRunLen, hc] at hge
    simp only [FullBinTree.topRunLen, hgt, ↓reduceIte] at hge
    rcases hwb with ⟨⟨hbl, hbr⟩, hwbl, hwbr⟩
    have hcontra : ∀ (u u' : FullBinTree β),
        u.WeaklyBalanced q → k < u.leafCount → u'.leafCount ≤ k →
        FullBinTree.ChildOrParentBalanced q u u' →
        2 * ℓ + 1 ≤ u.topRunLen k → False := by
      intro u u' hwbu hgtu hleu hbal hrunu
      cases u with
      | leaf _ => simp [FullBinTree.topRunLen] at hrunu
      | branch a' w1 w2 =>
        simp only [FullBinTree.leafCount] at hgtu
        simp only [FullBinTree.topRunLen, hgtu, ↓reduceIte] at hrunu
        simp only [FullBinTree.ChildOrParentBalanced] at hbal
        rcases hwbu with ⟨_, hwb1, hwb2⟩
        have hkill : ∀ (w w' : FullBinTree β),
            w.WeaklyBalanced q → k < w.leafCount → w'.leafCount ≤ k →
            w.leafCount ≤ w1.leafCount + w2.leafCount →
            ((w'.leafCount ≤ q * w.leafCount ∧ w.leafCount ≤ q * w'.leafCount) ↔
              FullBinTree.NodeBalanced q (.branch a' w1 w2)) →
            2 * ℓ ≤ w.topRunLen k → False := by
          intro w w' hwbw hgtw hlew' hle_sum hnb hrunw
          have hgr := FullBinTree.unary_chain_growth q k ℓ w hwbw hgtw hrunw
          have hw_le : w.leafCount ≤ q * k := by
            rcases hbal with ⟨_, hu_le⟩ | hnbu
            · simp only [FullBinTree.leafCount] at hu_le
              calc
                w.leafCount ≤ w1.leafCount + w2.leafCount := hle_sum
                _ ≤ q * u'.leafCount := hu_le
                _ ≤ q * k := Nat.mul_le_mul_left q hleu
            · have hww := hnb.mpr hnbu
              exact le_trans hww.2 (Nat.mul_le_mul_left q hlew')
          have h1 : q ^ (ℓ + 1) * (k + 1) ≤ q ^ (ℓ + 1) * k := by
            calc
              q ^ (ℓ + 1) * (k + 1) ≤ (q + 1) ^ ℓ * (k + 1) := Nat.mul_le_mul_right _ hpow
              _ ≤ q ^ ℓ * w.leafCount := hgr
              _ ≤ q ^ ℓ * (q * k) := Nat.mul_le_mul_left _ hw_le
              _ = q ^ (ℓ + 1) * k := by rw [pow_succ']; ring
          have hqpos : 1 ≤ q ^ (ℓ + 1) := Nat.one_le_pow _ _ hq
          nlinarith
        split_ifs at hrunu with h1 h2
        · exact hkill w1 w2 hwb1 h1.1 h1.2 (by omega)
            (by simp [FullBinTree.NodeBalanced]) (by omega)
        · exact hkill w2 w1 hwb2 h2.2 h2.1 (by omega)
            (by simp [FullBinTree.NodeBalanced, and_comm]) (by omega)
        · omega
    split_ifs at hge with h1 h2
    · have hbal' : FullBinTree.ChildOrParentBalanced q l r := by
        cases l with
        | leaf _ => trivial
        | branch _ _ _ => simpa [FullBinTree.ChildOrParentBalanced, FullBinTree.NodeBalanced] using hbl
      exact hcontra l r hwbl h1.1 h1.2 hbal' (by omega)
    · have hbal' : FullBinTree.ChildOrParentBalanced q r l := by
        cases r with
        | leaf _ => trivial
        | branch _ _ _ =>
            simpa [FullBinTree.ChildOrParentBalanced, FullBinTree.NodeBalanced, and_comm] using hbr
      exact hcontra r l hwbr h2.2 h2.1 hbal' (by omega)
    · omega

/-- Exact inductive top-tree size bound from uniform unary-chain cap `U`:
`topTreeCount k t + (U - topRunLen k t) ≤ (U + 1) * (2 * topLeaves k t - 1)`. -/
theorem FullBinTree.topTreeCount_add_slack_le {β : Type} {q ℓ : Nat} (hq : 1 ≤ q)
    (hpow : q ^ (ℓ + 1) ≤ (q + 1) ^ ℓ) (k : Nat) :
    ∀ t : FullBinTree β, t.WeaklyBalanced q → k < t.leafCount →
      t.topTreeCount k + ((2 * ℓ + 1) - t.topRunLen k) ≤
        (2 * ℓ + 2) * (2 * t.topLeaves k - 1)
  | .leaf _, _, hgt => by
    simp only [FullBinTree.leafCount] at hgt
    simp only [FullBinTree.topTreeCount, FullBinTree.topRunLen, FullBinTree.topLeaves, hgt,
      ↓reduceIte]
    omega
  | .branch a l r, hwb, hgt => by
    rcases hwb with ⟨_, hwbl, hwbr⟩
    have hrun_le := FullBinTree.topRunLen_le hq hpow k (.branch a l r) ⟨‹_›, hwbl, hwbr⟩
    simp only [FullBinTree.leafCount] at hgt
    by_cases hl : k < l.leafCount
    · by_cases hr : k < r.leafCount
      · -- Branching node in `top(t, k)`
        have ihl := FullBinTree.topTreeCount_add_slack_le hq hpow k l hwbl hl
        have ihr := FullBinTree.topTreeCount_add_slack_le hq hpow k r hwbr hr
        have hLl := l.topLeaves_pos k hl
        have hLr := r.topLeaves_pos k hr
        have hnot1 : ¬ (l.leafCount ≤ k ∧ r.leafCount ≤ k) := by omega
        have hnot2 : ¬ (k < l.leafCount ∧ r.leafCount ≤ k) := by omega
        have hnot3 : ¬ (l.leafCount ≤ k ∧ k < r.leafCount) := by omega
        simp only [FullBinTree.topTreeCount, FullBinTree.topLeaves, FullBinTree.topRunLen,
          hgt, hnot1, hnot2, hnot3, ↓reduceIte, Nat.sub_zero]
        have hcomb : (2 * ℓ + 2) + (2 * ℓ + 2) * (2 * l.topLeaves k - 1) +
            (2 * ℓ + 2) * (2 * r.topLeaves k - 1) =
            (2 * ℓ + 2) * (2 * (l.topLeaves k + r.topLeaves k) - 1) := by
          have h1 : 1 + (2 * l.topLeaves k - 1) + (2 * r.topLeaves k - 1) =
              2 * (l.topLeaves k + r.topLeaves k) - 1 := by omega
          calc
            (2 * ℓ + 2) + (2 * ℓ + 2) * (2 * l.topLeaves k - 1) +
                (2 * ℓ + 2) * (2 * r.topLeaves k - 1)
                = (2 * ℓ + 2) * (1 + (2 * l.topLeaves k - 1) + (2 * r.topLeaves k - 1)) := by ring
            _ = (2 * ℓ + 2) * (2 * (l.topLeaves k + r.topLeaves k) - 1) := by rw [h1]
        omega
      · -- Unary node in `top(t, k)`, left child heavy
        have hrl : r.leafCount ≤ k := by omega
        have ihl := FullBinTree.topTreeCount_add_slack_le hq hpow k l hwbl hl
        have hrt0 := r.topTreeCount_eq_zero k hrl
        have hrl0 := r.topLeaves_eq_zero k hrl
        have hnot1 : ¬ (l.leafCount ≤ k ∧ r.leafCount ≤ k) := by omega
        have hcond : k < l.leafCount ∧ r.leafCount ≤ k := ⟨hl, hrl⟩
        simp only [FullBinTree.topRunLen, hgt, hcond, and_self, ↓reduceIte] at hrun_le ⊢
        simp only [FullBinTree.topTreeCount, FullBinTree.topLeaves, hgt, hnot1, hrt0, hrl0,
          ↓reduceIte, Nat.add_zero]
        omega
    · by_cases hr : k < r.leafCount
      · -- Unary node in `top(t, k)`, right child heavy
        have hll : l.leafCount ≤ k := by omega
        have ihr := FullBinTree.topTreeCount_add_slack_le hq hpow k r hwbr hr
        have hlt0 := l.topTreeCount_eq_zero k hll
        have hll0 := l.topLeaves_eq_zero k hll
        have hnot1 : ¬ (l.leafCount ≤ k ∧ r.leafCount ≤ k) := by omega
        have hnot2 : ¬ (k < l.leafCount ∧ r.leafCount ≤ k) := by omega
        have hcond : l.leafCount ≤ k ∧ k < r.leafCount := ⟨hll, hr⟩
        simp only [FullBinTree.topRunLen, hgt, hnot2, hcond, and_self, ↓reduceIte] at hrun_le ⊢
        simp only [FullBinTree.topTreeCount, FullBinTree.topLeaves, hgt, hnot1, hlt0, hll0,
          ↓reduceIte, Nat.add_zero, Nat.zero_add]
        omega
      · -- Leaf of `top(t, k)`
        have hboth : l.leafCount ≤ k ∧ r.leafCount ≤ k := ⟨by omega, by omega⟩
        have hlt0 := l.topTreeCount_eq_zero k hboth.1
        have hrt0 := r.topTreeCount_eq_zero k hboth.2
        have hnl : ¬ k < l.leafCount := by omega
        have hnr : ¬ k < r.leafCount := by omega
        simp only [FullBinTree.topTreeCount, FullBinTree.topLeaves, FullBinTree.topRunLen,
          hgt, hboth, hnl, hnr, hlt0, hrt0, and_self, false_and, and_false, ↓reduceIte]
        omega

/-- **GHJL15 Theorem 10, Claim 2**: `top(t, k)` has at most `2 * c * (n / (k + 1))` nodes,
where `c = 2 * ℓ + 2` is the unary-chain cap parameter. -/
theorem ghjl15_theorem10_claim2 {β : Type} {q ℓ : Nat} (hq : 1 ≤ q)
    (hpow : q ^ (ℓ + 1) ≤ (q + 1) ^ ℓ) (k : Nat) (t : FullBinTree β)
    (hwb : t.WeaklyBalanced q) :
    t.topTreeCount k ≤ 2 * (2 * ℓ + 2) * (t.leafCount / (k + 1)) := by
  by_cases hgt : k < t.leafCount
  · have hbound := FullBinTree.topTreeCount_add_slack_le hq hpow k t hwb hgt
    have hL : t.topLeaves k ≤ t.leafCount / (k + 1) :=
      (Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr (t.topLeaves_mul_le k)
    calc
      t.topTreeCount k ≤ (2 * ℓ + 2) * (2 * t.topLeaves k - 1) := by omega
      _ ≤ (2 * ℓ + 2) * (2 * t.topLeaves k) := Nat.mul_le_mul_left _ (by omega)
      _ = 2 * (2 * ℓ + 2) * t.topLeaves k := by ring
      _ ≤ 2 * (2 * ℓ + 2) * (t.leafCount / (k + 1)) := Nat.mul_le_mul_left _ hL
  · rw [t.topTreeCount_eq_zero k (by omega)]
    exact Nat.zero_le _

/-- **GHJL15 Theorem 10** (`thm-small-dag`, pure-`ℕ` with explicit `4c` top-tree factor and
guarded `k = max 1 (Nat.log d n / 2)`): for any weakly `(1 / q)`-balanced full binary tree `t`
with `n = t.leafCount` leaves and labels in `alph` (`σ = alph.card ≥ 1`), and any `ℓ` satisfying
`q ^ (ℓ + 1) ≤ (q + 1) ^ ℓ`, setting `c = 2 * ℓ + 2` and `d = 16 * σ ^ 2`:
1. `t.dagSize * max 1 (Nat.log d n) ≤ (4 * c + 1) * n`, and
2. `t.dagSize * Nat.log 2 n ≤ 2 * (4 * c + 1) * (2 * Nat.log 2 σ + 6) * n`. -/
theorem ghjl15_theorem10_small_dag {β : Type} [DecidableEq β]
    {q ℓ : Nat} (hq : 1 ≤ q) (hpow : q ^ (ℓ + 1) ≤ (q + 1) ^ ℓ)
    (alph : Finset β) (t : FullBinTree β)
    (hlab : t.labels ⊆ alph) (hwb : t.WeaklyBalanced q) :
    let c := 2 * ℓ + 2
    let d := 16 * alph.card ^ 2
    t.dagSize * max 1 (Nat.log d t.leafCount) ≤ (4 * c + 1) * t.leafCount ∧
    t.dagSize * Nat.log 2 t.leafCount ≤
      2 * (4 * c + 1) * (2 * Nat.log 2 alph.card + 6) * t.leafCount := by
  intro c d
  have hσ : 1 ≤ alph.card := by
    cases t with
    | leaf a => exact Finset.card_pos.mpr ⟨a, hlab (by simp [FullBinTree.labels])⟩
    | branch a _ _ => exact Finset.card_pos.mpr ⟨a, hlab (by simp [FullBinTree.labels])⟩
  have hd16 : 16 ≤ d := by
    have : 1 ≤ alph.card ^ 2 := by nlinarith
    dsimp only [d]; omega
  have hlogd_bound : t.dagSize * max 1 (Nat.log d t.leafCount) ≤ (4 * c + 1) * t.leafCount := by
    by_cases hlog : Nat.log d t.leafCount < 2
    · have hmax : max 1 (Nat.log d t.leafCount) = 1 := by omega
      rw [hmax, Nat.mul_one]
      have hds := t.dagSize_le_size
      have hsz := t.size_eq_two_mul_leafCount_sub_one
      have hc2 : 2 ≤ c := by dsimp only [c]; omega
      nlinarith
    · have hlog2 : 2 ≤ Nat.log d t.leafCount := by omega
      have hmax : max 1 (Nat.log d t.leafCount) = Nat.log d t.leafCount := by omega
      rw [hmax]
      let k := max 1 (Nat.log d t.leafCount / 2)
      have hk_eq : k = Nat.log d t.leafCount / 2 := by dsimp only [k]; omega
      have hsplit := t.dagSize_le_small_add_top k
      have hc1 : (t.subtrees.filter (fun s => s.leafCount ≤ k)).card ≤ d ^ k := by
        apply ghjl15_theorem10_claim1 alph k
        intro s hs
        simp only [Finset.mem_filter] at hs
        exact ⟨hs.2, Finset.Subset.trans (FullBinTree.labels_subset_of_mem_subtrees hs.1) hlab⟩
      have hc2 := ghjl15_theorem10_claim2 hq hpow k t hwb
      have hdk_sqrt : d ^ k ≤ Nat.sqrt t.leafCount := by
        rw [Nat.le_sqrt]
        have h2k : 2 * k ≤ Nat.log d t.leafCount := by omega
        calc
          d ^ k * d ^ k = d ^ (2 * k) := by rw [← Nat.pow_add, show k + k = 2 * k by omega]
          _ ≤ d ^ Nat.log d t.leafCount := Nat.pow_le_pow_right (by omega) h2k
          _ ≤ t.leafCount := Nat.pow_log_le_self d (by have := t.leafCount_pos; omega)
      have hpart1 : (t.subtrees.filter (fun s => s.leafCount ≤ k)).card *
          Nat.log d t.leafCount ≤ t.leafCount :=
        le_trans (Nat.mul_le_mul_right _ (le_trans hc1 hdk_sqrt))
          (sqrt_mul_log_le hd16 t.leafCount)
      have hpart2 : t.topTreeCount k * Nat.log d t.leafCount ≤ 4 * c * t.leafCount := by
        have hdiv_mul : (t.leafCount / (k + 1)) * Nat.log d t.leafCount ≤ 2 * t.leafCount := by
          have h2k1 : Nat.log d t.leafCount ≤ 2 * (k + 1) := by omega
          calc
            (t.leafCount / (k + 1)) * Nat.log d t.leafCount
                ≤ (t.leafCount / (k + 1)) * (2 * (k + 1)) := Nat.mul_le_mul_left _ h2k1
            _ = 2 * ((t.leafCount / (k + 1)) * (k + 1)) := by ring
            _ ≤ 2 * t.leafCount := Nat.mul_le_mul_left 2 (Nat.div_mul_le_self _ _)
        calc
          t.topTreeCount k * Nat.log d t.leafCount
              ≤ (2 * c * (t.leafCount / (k + 1))) * Nat.log d t.leafCount :=
                Nat.mul_le_mul_right _ hc2
          _ = 2 * c * ((t.leafCount / (k + 1)) * Nat.log d t.leafCount) := by ring
          _ ≤ 2 * c * (2 * t.leafCount) := Nat.mul_le_mul_left _ hdiv_mul
          _ = 4 * c * t.leafCount := by ring
      calc
        t.dagSize * Nat.log d t.leafCount
            ≤ ((t.subtrees.filter (fun s => s.leafCount ≤ k)).card + t.topTreeCount k) *
                Nat.log d t.leafCount := Nat.mul_le_mul_right _ hsplit
        _ = (t.subtrees.filter (fun s => s.leafCount ≤ k)).card * Nat.log d t.leafCount +
            t.topTreeCount k * Nat.log d t.leafCount := Nat.add_mul _ _ _
        _ ≤ t.leafCount + 4 * c * t.leafCount := Nat.add_le_add hpart1 hpart2
        _ = (4 * c + 1) * t.leafCount := by ring
  refine ⟨hlogd_bound, ?_⟩
  have hd_pow2 : d ≤ 2 ^ (2 * Nat.log 2 alph.card + 6) := by
    have hσ_lt : alph.card < 2 ^ (Nat.log 2 alph.card + 1) :=
      Nat.lt_pow_succ_log_self (by omega : 1 < 2) alph.card
    have hsq : alph.card ^ 2 ≤ (2 ^ (Nat.log 2 alph.card + 1)) ^ 2 :=
      Nat.pow_le_pow_left (le_of_lt hσ_lt) 2
    have h16 : (16 : Nat) = 2 ^ 4 := by rfl
    dsimp only [d]
    calc
      16 * alph.card ^ 2 ≤ 2 ^ 4 * (2 ^ (Nat.log 2 alph.card + 1)) ^ 2 :=
        Nat.mul_le_mul_left 16 hsq
      _ = 2 ^ 4 * 2 ^ ((Nat.log 2 alph.card + 1) * 2) := by rw [← Nat.pow_mul]
      _ = 2 ^ (4 + (Nat.log 2 alph.card + 1) * 2) := by rw [← Nat.pow_add]
      _ = 2 ^ (2 * Nat.log 2 alph.card + 6) := by congr 1; omega
  have hcb := log2_le_change_base (by omega : 2 ≤ d) hd_pow2 t.leafCount
  calc
    t.dagSize * Nat.log 2 t.leafCount
        ≤ t.dagSize * (2 * (2 * Nat.log 2 alph.card + 6) * max 1 (Nat.log d t.leafCount)) :=
          Nat.mul_le_mul_left _ hcb
    _ = 2 * (2 * Nat.log 2 alph.card + 6) * (t.dagSize * max 1 (Nat.log d t.leafCount)) := by ring
    _ ≤ 2 * (2 * Nat.log 2 alph.card + 6) * ((4 * c + 1) * t.leafCount) :=
          Nat.mul_le_mul_left _ hlogd_bound
    _ = 2 * (4 * c + 1) * (2 * Nat.log 2 alph.card + 6) * t.leafCount := by ring

/-- Concrete `β = 1/7` specialization of `Theorem 10` (`q = 7`, `ℓ = 15`, `c = 32`,
`4 * c + 1 = 129`) for binary `TreeBiSection`. -/
theorem ghjl15_theorem10_beta_one_seventh {β : Type} [DecidableEq β]
    (alph : Finset β) (t : FullBinTree β)
    (hlab : t.labels ⊆ alph) (hwb : t.WeaklyBalanced 7) :
    t.dagSize * max 1 (Nat.log (16 * alph.card ^ 2) t.leafCount) ≤ 129 * t.leafCount ∧
    t.dagSize * Nat.log 2 t.leafCount ≤ 258 * (2 * Nat.log 2 alph.card + 6) * t.leafCount := by
  simpa using ghjl15_theorem10_small_dag (q := 7) (ℓ := 15) (by omega)
    seven_pow_16_le_eight_pow_15 alph t hlab hwb

/-! ## Section 6: CNF TSLPs, Modified Derivation Trees (`Lemma 8`), and `TreeBiSection` -/

/-- A single production rule in a Chomsky-normal-form Tree Straight-Line Program over `α`:
either a terminal rule `A(x_0, ..., x_{a - 1}) → sym(x_0, ..., x_{a - 1})` or a binary composition
rule `A → left(..., right(...), ...)` substituting `right` at parameter index `slot` of `left`. -/
inductive CNFRule (α : Type) where
  | term (sym : α) (arity : Nat)
  | comp (left right slot : Nat)
  deriving DecidableEq, Repr

/-- Acyclicity predicate for rule index `idx`: binary compositions must reference earlier
nonterminals `left < idx` and `right < idx`. -/
def CNFRule.ValidBelow {α : Type} (rule : CNFRule α) (idx : Nat) : Prop :=
  match rule with
  | .term _ _ => True
  | .comp l r _ => l < idx ∧ r < idx

/-- Acyclic Chomsky-normal-form Tree Straight-Line Program (CNF TSLP) over alphabet `α`. -/
structure CNFTSLP (α : Type) where
  -- Topologically ordered production rules.
  rules : List (CNFRule α)
  -- Index of the start nonterminal `S`.
  start : Nat
  -- Start nonterminal is in bounds.
  start_lt : start < rules.length
  -- Topological acyclicity of all composition rules.
  wf : ∀ {i : Nat} {r : CNFRule α}, rules[i]? = some r → r.ValidBelow i

/-- Fuel-based rank computation for nonterminal `i` in a rule list. -/
def cnfRuleRankFuel {α : Type} (rules : List (CNFRule α)) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, i =>
    match rules[i]? with
    | some (.term _ a) => a
    | some (.comp l r _) => cnfRuleRankFuel rules fuel l + cnfRuleRankFuel rules fuel r - 1
    | none => 0

/-- Rank of nonterminal `i` in `G`. -/
def CNFTSLP.ruleRank {α : Type} (G : CNFTSLP α) (i : Nat) : Nat :=
  cnfRuleRankFuel G.rules (i + 1) i

/-- Fuel-based derivation-tree edge depth for nonterminal `i` in a rule list. -/
def cnfRuleDepthFuel {α : Type} (rules : List (CNFRule α)) : Nat → Nat → Nat
  | 0, _ => 0
  | fuel + 1, i =>
    match rules[i]? with
    | some (.term _ _) => 0
    | some (.comp l r _) =>
      max (cnfRuleDepthFuel rules fuel l) (cnfRuleDepthFuel rules fuel r) + 1
    | none => 0

/-- Derivation depth of nonterminal `i` in `G`. -/
def CNFTSLP.ruleDepth {α : Type} (G : CNFTSLP α) (i : Nat) : Nat :=
  cnfRuleDepthFuel G.rules (i + 1) i

/-- Fuel-based evaluation of nonterminal `i` in a rule list. -/
def cnfEvalFuel {α : Type} (rules : List (CNFRule α)) : Nat → Nat → RTree α
  | 0, _ => .param 0
  | fuel + 1, i =>
    match rules[i]? with
    | some (.term sym a) => .node sym ((List.range a).map RTree.param)
    | some (.comp l r slot) =>
      (cnfEvalFuel rules fuel l).composeAt (cnfEvalFuel rules fuel r) slot
    | none => .param 0

/-- Pattern derived by nonterminal `i` in `G`. -/
def CNFTSLP.evalRule {α : Type} (G : CNFTSLP α) (i : Nat) : RTree α :=
  cnfEvalFuel G.rules (i + 1) i

/-- Tree `val(G)` derived from the start nonterminal of `G`. -/
def CNFTSLP.eval {α : Type} (G : CNFTSLP α) : RTree α :=
  G.evalRule G.start

/-- Depth `depth(G)` of the modified derivation tree of `G`. -/
def CNFTSLP.depth {α : Type} (G : CNFTSLP α) : Nat :=
  G.ruleDepth G.start

/-- Total RHS grammar size `|G| = 2 * n_1 + n_2` (each terminal rule has size `1`, each
composition rule has size `2`). -/
def CNFTSLP.tslpSize {α : Type} (G : CNFTSLP α) : Nat :=
  (G.rules.map fun r => match r with | .term _ _ => 1 | .comp _ _ _ => 2).sum

/-- Grammar size is at most twice the number of rules (`|G| ≤ 2 * G.rules.length`). -/
theorem CNFTSLP.tslpSize_le_two_mul_rules {α : Type} (G : CNFTSLP α) :
    G.tslpSize ≤ 2 * G.rules.length := by
  unfold CNFTSLP.tslpSize
  induction G.rules with
  | nil => simp
  | cons r rs ih =>
    cases r <;> simp at ih ⊢ <;> omega

/-- Fuel stability for `cnfRuleRankFuel`, `cnfRuleDepthFuel`, and `cnfEvalFuel` on acyclic rule
lists: any fuel `> i` produces the exact same value. -/
theorem cnfFuel_indep {α : Type} (rules : List (CNFRule α))
    (hwf : ∀ {i : Nat} {r : CNFRule α}, rules[i]? = some r → r.ValidBelow i) :
    ∀ i f₁ f₂, i < f₁ → i < f₂ →
      cnfRuleRankFuel rules f₁ i = cnfRuleRankFuel rules f₂ i ∧
      cnfRuleDepthFuel rules f₁ i = cnfRuleDepthFuel rules f₂ i ∧
      cnfEvalFuel rules f₁ i = cnfEvalFuel rules f₂ i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h k ih =>
    intro f₁ f₂ hf₁ hf₂
    cases f₁ with
    | zero => omega
    | succ m₁ =>
      cases f₂ with
      | zero => omega
      | succ m₂ =>
        simp only [cnfRuleRankFuel, cnfRuleDepthFuel, cnfEvalFuel]
        cases hget : rules[k]? with
        | none => exact ⟨rfl, rfl, rfl⟩
        | some r =>
          cases r with
          | term sym a => exact ⟨rfl, rfl, rfl⟩
          | comp l r slot =>
            have hvb := hwf hget
            rcases hvb with ⟨hl, hr⟩
            rcases ih l hl m₁ m₂ (by omega) (by omega) with ⟨h1l, h2l, h3l⟩
            rcases ih r hr m₁ m₂ (by omega) (by omega) with ⟨h1r, h2r, h3r⟩
            dsimp only
            exact ⟨by rw [h1l, h1r], by rw [h2l, h2r], by rw [h3l, h3r]⟩

/-- Unfolding equation for `CNFTSLP.evalRule`, `ruleRank`, and `ruleDepth` on a composition rule. -/
theorem CNFTSLP.evalRule_comp {α : Type} (G : CNFTSLP α) {i l r slot : Nat}
    (hget : G.rules[i]? = some (.comp l r slot)) :
    G.evalRule i = (G.evalRule l).composeAt (G.evalRule r) slot ∧
    G.ruleRank i = G.ruleRank l + G.ruleRank r - 1 ∧
    G.ruleDepth i = max (G.ruleDepth l) (G.ruleDepth r) + 1 := by
  rcases G.wf hget with ⟨hl, hr⟩
  rcases cnfFuel_indep G.rules G.wf l i (l + 1) hl (by omega) with ⟨h1l, h2l, h3l⟩
  rcases cnfFuel_indep G.rules G.wf r i (r + 1) hr (by omega) with ⟨h1r, h2r, h3r⟩
  simp only [CNFTSLP.evalRule, CNFTSLP.ruleRank, CNFTSLP.ruleDepth, cnfEvalFuel, cnfRuleRankFuel,
    cnfRuleDepthFuel, hget, h1l, h2l, h3l, h1r, h2r, h3r, and_self]

/-- Unfolding equation for a terminal rule in `CNFTSLP`. -/
theorem CNFTSLP.evalRule_term {α : Type} (G : CNFTSLP α) {i : Nat} {sym : α} {a : Nat}
    (hget : G.rules[i]? = some (.term sym a)) :
    G.evalRule i = .node sym ((List.range a).map RTree.param) ∧
    G.ruleRank i = a ∧
    G.ruleDepth i = 0 := by
  simp [CNFTSLP.evalRule, CNFTSLP.ruleRank, CNFTSLP.ruleDepth, cnfEvalFuel, cnfRuleRankFuel,
    cnfRuleDepthFuel, hget]

/-- Slot-validity invariant for a `CNFTSLP`: every composition `.comp l r slot` satisfies
`slot < G.ruleRank l`. -/
def CNFTSLP.SlotValid {α : Type} (G : CNFTSLP α) : Prop :=
  ∀ {i l r slot : Nat}, G.rules[i]? = some (.comp l r slot) → slot < G.ruleRank l

/-- Labels of a modified derivation tree `D_t^*` (GHJL15 Section 5.1): leaves store terminal
symbols with arity, and binary internal nodes store the substitution slot index. -/
inductive DerivLabel (α : Type) where
  | term (sym : α) (arity : Nat)
  | slot (idx : Nat)
  deriving DecidableEq, Repr

/-- Semantics `evalDeriv` of a modified derivation tree `D_t^*` as a valid `RTree α` pattern. -/
def evalDeriv {α : Type} : FullBinTree (DerivLabel α) → RTree α
  | .leaf (.term sym a) => .node sym ((List.range a).map RTree.param)
  | .leaf (.slot _) => .param 0
  | .branch (.slot s) l r => (evalDeriv l).composeAt (evalDeriv r) s
  | .branch (.term _ _) _ _ => .param 0

/-- Well-formedness of a modified derivation tree `D_t^*`: every leaf is `.term sym a` and every
branch is `.slot s` with `s < (evalDeriv l).rank`. -/
def IsValidDeriv {α : Type} : FullBinTree (DerivLabel α) → Prop
  | .leaf (.term _ _) => True
  | .leaf (.slot _) => False
  | .branch (.slot s) l r => IsValidDeriv l ∧ IsValidDeriv r ∧ s < (evalDeriv l).rank
  | .branch (.term _ _) _ _ => False

/-- Every valid modified derivation tree evaluates to a valid pattern of `size = leafCount`. -/
theorem evalDeriv_isValid_and_size {α : Type} :
    ∀ D : FullBinTree (DerivLabel α), IsValidDeriv D →
      (evalDeriv D).IsValid ∧ (evalDeriv D).size = D.leafCount
  | .leaf (.term sym a), _ => by
    have hpl : (RTree.node sym ((List.range a).map RTree.param)).paramList = List.range a := by
      have h : ∀ k, RTree.paramList.paramListList ((List.range k).map (@RTree.param α)) =
          List.range k := by
        intro k; induction k with
        | zero => rfl
        | succ m ihm =>
          simp [List.range_succ, RTree.paramListList_append, ihm,
            RTree.paramList.paramListList, RTree.paramList]
      exact h a
    have hsz : (RTree.node sym ((List.range a).map RTree.param)).size = 1 := by
      have h : ∀ k, RTree.size.sizeList ((List.range k).map (@RTree.param α)) = 0 := by
        intro k; induction k with
        | zero => rfl
        | succ m ihm =>
          simp [List.range_succ, RTree.sizeList_append, ihm, RTree.size.sizeList, RTree.size]
      simp [RTree.size, h a]
    exact ⟨by simp [evalDeriv, RTree.IsValid, RTree.rank, hpl], by simp [evalDeriv, hsz, FullBinTree.leafCount]⟩
  | .leaf (.slot _), h => h.elim
  | .branch (.term _ _) _ _, h => h.elim
  | .branch (.slot s) l r, ⟨hl, hr, hs⟩ => by
    rcases evalDeriv_isValid_and_size l hl with ⟨hvl, hsl⟩
    rcases evalDeriv_isValid_and_size r hr with ⟨hvr, hsr⟩
    rcases RTree.composeAt_spec hvl hvr hs with ⟨hv, _, hsz⟩
    exact ⟨hv, by simp [evalDeriv, hsz, hsl, hsr, FullBinTree.leafCount]⟩

/-- **GHJL15 Lemma 8** (`lemma:subtrees-nonterm`): isomorphic subtrees of the modified derivation
tree `D_t^*` derive the exact same valid pattern. -/
theorem ghjl15_lemma8_deriv_congruence {α : Type}
    {D₁ D₂ : FullBinTree (DerivLabel α)} (h : D₁ = D₂) :
    evalDeriv D₁ = evalDeriv D₂ :=
  congrArg evalDeriv h

/-- Post-order DAG compaction state `(seen, rules)` compiling `D_t^*` into its minimal-DAG
`CNFTSLP`. -/
def compileDerivGo {α : Type} [DecidableEq α] :
    FullBinTree (DerivLabel α) →
      List (FullBinTree (DerivLabel α)) × List (CNFRule α) →
      List (FullBinTree (DerivLabel α)) × List (CNFRule α)
  | u, (seen, rules) =>
    if u ∈ seen then (seen, rules)
    else
      match u with
      | .leaf (.term sym a) => (seen ++ [u], rules ++ [.term sym a])
      | .leaf (.slot _) => (seen, rules)
      | .branch (.term _ _) _ _ => (seen, rules)
      | .branch (.slot s) l r =>
        let st1 := compileDerivGo l (seen, rules)
        let st2 := compileDerivGo r st1
        let il := st2.1.idxOf l
        let ir := st2.1.idxOf r
        (st2.1 ++ [u], st2.2 ++ [.comp il ir s])

/-- Invariant maintained by `compileDerivGo` at every step. -/
def CompileStateInv {α : Type} [DecidableEq α]
    (D : FullBinTree (DerivLabel α))
    (st : List (FullBinTree (DerivLabel α)) × List (CNFRule α)) : Prop :=
  st.1.Nodup ∧
  st.1.length = st.2.length ∧
  (∀ v ∈ st.1, v ∈ D.subtrees ∧ IsValidDeriv v ∧ ∀ w ∈ v.subtrees, w ∈ st.1) ∧
  (∀ {i : Nat} {r : CNFRule α}, st.2[i]? = some r → r.ValidBelow i) ∧
  (∀ (i : Nat) (hi : i < st.1.length),
    cnfEvalFuel st.2 (i + 1) i = evalDeriv st.1[i] ∧
    cnfRuleRankFuel st.2 (i + 1) i = (evalDeriv st.1[i]).rank ∧
    cnfRuleDepthFuel st.2 (i + 1) i = st.1[i].depth) ∧
  (∀ {i l r s : Nat}, st.2[i]? = some (.comp l r s) → s < cnfRuleRankFuel st.2 (l + 1) l)

/-- Helper: fuel evaluation on an extended rule list agrees with the prefix on indices `< len`. -/
theorem cnfFuel_append {α : Type} (rules ext : List (CNFRule α))
    (hwf : ∀ {i : Nat} {r : CNFRule α}, rules[i]? = some r → r.ValidBelow i) :
    ∀ i f, i < rules.length → i < f →
      cnfRuleRankFuel (rules ++ ext) f i = cnfRuleRankFuel rules f i ∧
      cnfRuleDepthFuel (rules ++ ext) f i = cnfRuleDepthFuel rules f i ∧
      cnfEvalFuel (rules ++ ext) f i = cnfEvalFuel rules f i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h k ih =>
    intro f hk hf
    cases f with
    | zero => omega
    | succ m =>
      have hget : (rules ++ ext)[k]? = rules[k]? := List.getElem?_append_left hk
      simp only [cnfRuleRankFuel, cnfRuleDepthFuel, cnfEvalFuel, hget]
      cases hr : rules[k]? with
      | none => exact ⟨rfl, rfl, rfl⟩
      | some rule =>
        cases rule with
        | term _ _ => exact ⟨rfl, rfl, rfl⟩
        | comp l r slot =>
          rcases hwf hr with ⟨hl, hrt⟩
          rcases ih l hl m (by omega) (by omega) with ⟨h1l, h2l, h3l⟩
          rcases ih r hrt m (by omega) (by omega) with ⟨h1r, h2r, h3r⟩
          dsimp only
          exact ⟨by rw [h1l, h1r], by rw [h2l, h2r], by rw [h3l, h3r]⟩

/-- Correctness and preservation of `CompileStateInv` through `compileDerivGo`. -/
theorem compileDerivGo_spec {α : Type} [DecidableEq α]
    (D : FullBinTree (DerivLabel α)) :
    ∀ u : FullBinTree (DerivLabel α), u ∈ D.subtrees → IsValidDeriv u →
      ∀ st, CompileStateInv D st →
        let st' := compileDerivGo u st
        CompileStateInv D st' ∧
        (∀ v ∈ st.1, v ∈ st'.1) ∧
        (∀ v ∈ u.subtrees, v ∈ st'.1) := by
  have hsub_trans : ∀ {a b c : FullBinTree (DerivLabel α)},
      a ∈ b.subtrees → b ∈ c.subtrees → a ∈ c.subtrees := by
    intro a b c hab hbc
    induction c with
    | leaf x =>
      simp only [FullBinTree.subtrees, Finset.mem_singleton] at hbc; subst hbc; exact hab
    | branch x l r ihl ihr =>
      simp only [FullBinTree.subtrees, Finset.mem_insert, Finset.mem_union] at hbc ⊢
      rcases hbc with rfl | hl | hr
      · simpa [FullBinTree.subtrees] using hab
      · exact Or.inr (Or.inl (ihl hl))
      · exact Or.inr (Or.inr (ihr hr))
  intro u
  induction u with
  | leaf lbl =>
    intro hu hval st hinv
    rcases st with ⟨seen, rules⟩
    cases lbl with
    | slot _ => exact hval.elim
    | term sym a =>
      simp only [compileDerivGo]
      split_ifs with hmem
      · exact ⟨hinv, fun v hv => hv, (hinv.2.2.1 _ hmem).2.2⟩
      · rcases hinv with ⟨hnodup, hlen, hsub, hwf, hev, hslot⟩
        dsimp only at hnodup hlen hsub hwf hev hslot
        have hwf' : ∀ {i : Nat} {r : CNFRule α},
            (rules ++ [.term sym a])[i]? = some r → r.ValidBelow i := by
          intro i r hr
          by_cases hi : i < rules.length
          · rw [List.getElem?_append_left hi] at hr; exact hwf hr
          · rw [List.getElem?_append_right (by omega)] at hr
            cases hi0 : i - rules.length with
            | zero =>
              rw [hi0] at hr; simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
              subst hr; trivial
            | succ k => rw [hi0] at hr; simp at hr
        refine ⟨⟨?_, ?_, ?_, hwf', ?_, ?_⟩, ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hnodup, List.nodup_singleton _, ?_⟩
          intro x hx y hy hxy
          simp only [List.mem_singleton] at hy; subst hy; subst hxy; exact hmem hx
        · simp [hlen]
        · intro v hv
          simp only [List.mem_append, List.mem_singleton] at hv
          rcases hv with h1 | rfl
          · rcases hsub v h1 with ⟨ha, hb, hc⟩
            exact ⟨ha, hb, fun w hw => by simp [hc w hw]⟩
          · exact ⟨hu, hval, fun w hw => by simp [FullBinTree.subtrees] at hw; subst hw; simp⟩
        · intro i hi
          dsimp only at hi
          simp only [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < seen.length
          · have hlt' : i < rules.length := by omega
            rcases cnfFuel_append rules [.term sym a] hwf i (i + 1) hlt' (by omega) with
              ⟨h1, h2, h3⟩
            rw [h1, h2, h3, List.getElem_append_left hlt]
            exact hev i hlt
          · have heq : i = seen.length := by omega
            subst heq
            have hget : (rules ++ [.term sym a])[seen.length]? = some (.term sym a) := by
              rw [List.getElem?_append_right (by omega), show seen.length - rules.length = 0 by omega]
              rfl
            have hsget : (seen ++ [.leaf (.term sym a)])[seen.length] = .leaf (.term sym a) := by
              rw [List.getElem_append_right (Nat.le_refl _)]; simp
            have hpl : (evalDeriv (.leaf (.term sym a))).rank = a := by
              have h : ∀ k, RTree.paramList.paramListList ((List.range k).map (@RTree.param α)) =
                  List.range k := by
                intro k; induction k with
                | zero => rfl
                | succ m ihm =>
                  simp [List.range_succ, RTree.paramListList_append, ihm,
                    RTree.paramList.paramListList, RTree.paramList]
              simp [evalDeriv, RTree.rank, RTree.paramList, h a]
            rw [hsget, hpl]
            simp [cnfEvalFuel, cnfRuleRankFuel, cnfRuleDepthFuel, hget, evalDeriv,
              FullBinTree.depth]
        · intro i l r s hr
          by_cases hi : i < rules.length
          · rw [List.getElem?_append_left hi] at hr
            rcases hwf hr with ⟨hl, _⟩
            rw [(cnfFuel_append rules [.term sym a] hwf l (l + 1) (by omega) (by omega)).1]
            exact hslot hr
          · rw [List.getElem?_append_right (by omega)] at hr
            cases hi0 : i - rules.length with
            | zero => rw [hi0] at hr; simp at hr
            | succ k => rw [hi0] at hr; simp at hr
        · intro v hv; simp [hv]
        · intro v hv
          simp only [FullBinTree.subtrees, Finset.mem_singleton] at hv
          subst hv; simp
  | branch lbl l r ihl ihr =>
    intro hu hval st hinv
    rcases st with ⟨seen, rules⟩
    cases lbl with
    | term _ _ => exact hval.elim
    | slot s =>
      simp only [compileDerivGo]
      split_ifs with hmem
      · exact ⟨hinv, fun v hv => hv, (hinv.2.2.1 _ hmem).2.2⟩
      · have hl_sub : l ∈ D.subtrees :=
          hsub_trans (by
            simp only [FullBinTree.subtrees, Finset.mem_insert, Finset.mem_union]
            exact Or.inr (Or.inl (by cases l <;> simp [FullBinTree.subtrees]))) hu
        have hr_sub : r ∈ D.subtrees :=
          hsub_trans (by
            simp only [FullBinTree.subtrees, Finset.mem_insert, Finset.mem_union]
            exact Or.inr (Or.inr (by cases r <;> simp [FullBinTree.subtrees]))) hu
        rcases hval with ⟨hvl, hvr, hs_lt⟩
        rcases ihl hl_sub hvl (seen, rules) hinv with ⟨hinv1, hmono1, hcov1⟩
        set st1 := compileDerivGo l (seen, rules)
        rcases ihr hr_sub hvr st1 hinv1 with ⟨hinv2, hmono2, hcov2⟩
        set st2 := compileDerivGo r st1
        rcases hinv2 with ⟨hnodup2, hlen2, hsub2, hwf2, hev2, hslot2⟩
        have hl_in : l ∈ st2.1 := hmono2 l (hcov1 l (by cases l <;> simp [FullBinTree.subtrees]))
        have hr_in : r ∈ st2.1 := hcov2 r (by cases r <;> simp [FullBinTree.subtrees])
        have hu_notin : FullBinTree.branch (.slot s) l r ∉ st2.1 := by
          intro hin
          have hbig : ∀ v ∈ st2.1, v ∉ seen → v.size ≤ max l.size r.size := by
            have hsz_mono : ∀ {a b : FullBinTree (DerivLabel α)},
                a ∈ b.subtrees → a.size ≤ b.size := by
              intro a b hab
              induction b with
              | leaf _ => simp [FullBinTree.subtrees] at hab; subst hab; exact Nat.le_refl _
              | branch _ bl br ihbl ihbr =>
                simp only [FullBinTree.subtrees, Finset.mem_insert, Finset.mem_union] at hab
                rcases hab with rfl | h1 | h2
                · exact Nat.le_refl _
                · have := ihbl h1; simp [FullBinTree.size]; omega
                · have := ihbr h2; simp [FullBinTree.size]; omega
            have honly : ∀ (w : FullBinTree (DerivLabel α))
                (st0 : List (FullBinTree (DerivLabel α)) × List (CNFRule α)),
                ∀ x ∈ (compileDerivGo w st0).1, x ∈ st0.1 ∨ x ∈ w.subtrees := by
              intro w
              induction w with
              | leaf lw =>
                intro st0 x hx
                rcases st0 with ⟨s0, r0⟩
                unfold compileDerivGo at hx
                split_ifs at hx with hm
                · exact Or.inl hx
                · cases lw with
                  | slot _ => exact Or.inl hx
                  | term _ _ =>
                    simp only [List.mem_append, List.mem_singleton] at hx
                    rcases hx with h1 | rfl
                    · exact Or.inl h1
                    · exact Or.inr (by simp [FullBinTree.subtrees])
              | branch lw wl wr ihwl ihwr =>
                intro st0 x hx
                rcases st0 with ⟨s0, r0⟩
                unfold compileDerivGo at hx
                split_ifs at hx with hm
                · exact Or.inl hx
                · cases lw with
                  | term _ _ => exact Or.inl hx
                  | slot _ =>
                    simp only [List.mem_append, List.mem_singleton] at hx
                    rcases hx with h1 | rfl
                    · rcases ihwr _ x h1 with h2 | h3
                      · rcases ihwl _ x h2 with h4 | h5
                        · exact Or.inl h4
                        · exact Or.inr (by simp [FullBinTree.subtrees, h5])
                      · exact Or.inr (by simp [FullBinTree.subtrees, h3])
                    · exact Or.inr (by simp [FullBinTree.subtrees])
            intro v hv hvn
            rcases honly r st1 v hv with h1 | h2
            · rcases honly l (seen, rules) v h1 with h3 | h4
              · exact absurd h3 hvn
              · exact le_trans (hsz_mono h4) (Nat.le_max_left _ _)
            · exact le_trans (hsz_mono h2) (Nat.le_max_right _ _)
          have hle := hbig _ hin hmem
          simp [FullBinTree.size] at hle
          omega
        set il := st2.1.idxOf l
        set ir := st2.1.idxOf r
        have hil : il < st2.1.length := List.idxOf_lt_length_iff.mpr hl_in
        have hir : ir < st2.1.length := List.idxOf_lt_length_iff.mpr hr_in
        have hgl : st2.1[il] = l := List.getElem_idxOf hil
        have hgr : st2.1[ir] = r := List.getElem_idxOf hir
        have hwf' : ∀ {i : Nat} {rule : CNFRule α},
            (st2.2 ++ [.comp il ir s])[i]? = some rule → rule.ValidBelow i := by
          intro i rule hr
          by_cases hi : i < st2.2.length
          · rw [List.getElem?_append_left hi] at hr; exact hwf2 hr
          · rw [List.getElem?_append_right (by omega)] at hr
            cases hi0 : i - st2.2.length with
            | zero =>
              rw [hi0] at hr; simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
              subst hr; exact ⟨by omega, by omega⟩
            | succ k => rw [hi0] at hr; simp at hr
        refine ⟨⟨?_, ?_, ?_, hwf', ?_, ?_⟩, ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hnodup2, List.nodup_singleton _, ?_⟩
          intro x hx y hy hxy
          simp only [List.mem_singleton] at hy; subst hy; subst hxy; exact hu_notin hx
        · simp [hlen2]
        · intro v hv
          simp only [List.mem_append, List.mem_singleton] at hv
          rcases hv with h1 | rfl
          · rcases hsub2 v h1 with ⟨ha, hb, hc⟩
            exact ⟨ha, hb, fun w hw => by simp [hc w hw]⟩
          · refine ⟨hu, ⟨hvl, hvr, hs_lt⟩, ?_⟩
            intro w hw
            simp only [FullBinTree.subtrees, Finset.mem_insert, Finset.mem_union] at hw
            rcases hw with rfl | hwl | hwr
            · simp
            · exact List.mem_append_left _ (hmono2 w (hcov1 w hwl))
            · exact List.mem_append_left _ (hcov2 w hwr)
        · intro i hi
          simp only [List.length_append, List.length_singleton] at hi
          by_cases hlt : i < st2.1.length
          · have hlt' : i < st2.2.length := by omega
            rcases cnfFuel_append st2.2 [.comp il ir s] hwf2 i (i + 1) hlt' (by omega) with
              ⟨h1, h2, h3⟩
            rw [h1, h2, h3, List.getElem_append_left hlt]
            exact hev2 i hlt
          · have heq : i = st2.1.length := by omega
            subst heq
            have hget : (st2.2 ++ [.comp il ir s])[st2.1.length]? = some (.comp il ir s) := by
              rw [List.getElem?_append_right (by omega), show st2.1.length - st2.2.length = 0 by omega]
              rfl
            have hsget : (st2.1 ++ [.branch (.slot s) l r])[st2.1.length] =
                .branch (.slot s) l r := by
              rw [List.getElem_append_right (Nat.le_refl _)]; simp
            rw [hsget]
            rcases cnfFuel_indep (st2.2 ++ [.comp il ir s]) hwf' il st2.1.length (il + 1)
              hil (by omega) with ⟨h1l, h2l, h3l⟩
            rcases cnfFuel_indep (st2.2 ++ [.comp il ir s]) hwf' ir st2.1.length (ir + 1)
              hir (by omega) with ⟨h1r, h2r, h3r⟩
            rcases cnfFuel_append st2.2 [.comp il ir s] hwf2 il (il + 1) (by omega) (by omega) with
              ⟨a1l, a2l, a3l⟩
            rcases cnfFuel_append st2.2 [.comp il ir s] hwf2 ir (ir + 1) (by omega) (by omega) with
              ⟨a1r, a2r, a3r⟩
            rcases hev2 il hil with ⟨el, rl, dl⟩
            rcases hev2 ir hir with ⟨er, rr, dr⟩
            rw [hgl] at el rl dl
            rw [hgr] at er rr dr
            have hvl' := (evalDeriv_isValid_and_size l hvl).1
            have hvr' := (evalDeriv_isValid_and_size r hvr).1
            have hcs := (RTree.composeAt_spec hvl' hvr' hs_lt).2.1
            simp only [cnfEvalFuel, cnfRuleRankFuel, cnfRuleDepthFuel, hget, evalDeriv,
              FullBinTree.depth]
            rw [h1l, h1r, h2l, h2r, h3l, h3r, a1l, a1r, a2l, a2r, a3l, a3r, el, er, rl, rr, dl, dr]
            exact ⟨rfl, hcs.symm, rfl⟩
        · intro i l' r' s' hr
          by_cases hi : i < st2.2.length
          · rw [List.getElem?_append_left hi] at hr
            rcases hwf2 hr with ⟨hl', _⟩
            rw [(cnfFuel_append st2.2 [.comp il ir s] hwf2 l' (l' + 1) (by omega) (by omega)).1]
            exact hslot2 hr
          · rw [List.getElem?_append_right (by omega)] at hr
            cases hi0 : i - st2.2.length with
            | zero =>
              rw [hi0] at hr; simp only [List.getElem?_cons_zero, Option.some.injEq] at hr
              injection hr with h1 h2 h3; subst h1; subst h2; subst h3
              rw [(cnfFuel_append st2.2 [.comp il ir s] hwf2 il (il + 1) (by omega) (by omega)).1]
              have rl := (hev2 il hil).2.1; rw [hgl] at rl; rw [rl]; exact hs_lt
            | succ k => rw [hi0] at hr; simp at hr
        · intro v hv; exact List.mem_append_left _ (hmono2 v (hmono1 v hv))
        · intro v hv
          simp only [FullBinTree.subtrees, Finset.mem_insert, Finset.mem_union] at hv
          rcases hv with rfl | hwl | hwr
          · simp
          · exact List.mem_append_left _ (hmono2 v (hcov1 v hwl))
          · exact List.mem_append_left _ (hcov2 v hwr)

/-- Constructive minimal-DAG compaction of a valid modified derivation tree `D` into a `CNFTSLP`. -/
def compactDerivToCNFTSLP {α : Type} [DecidableEq α]
    (D : FullBinTree (DerivLabel α)) (hval : IsValidDeriv D) : CNFTSLP α :=
  let st := compileDerivGo D ([], [])
  have hinv0 : CompileStateInv D ([], []) :=
    ⟨List.nodup_nil, rfl, (by intro v hv; cases hv), (by intro i r hr; simp at hr),
      (by intro i hi; simp at hi), (by intro i l r s hr; simp at hr)⟩
  have hsp := compileDerivGo_spec D D (by cases D <;> simp [FullBinTree.subtrees]) hval ([], []) hinv0
  have hDmem : D ∈ st.1 := hsp.2.2 D (by cases D <;> simp [FullBinTree.subtrees])
  { rules := st.2
    start := st.1.idxOf D
    start_lt := by rw [← hsp.1.2.1]; exact List.idxOf_lt_length_iff.mpr hDmem
    wf := hsp.1.2.2.2.1 }

/-- Exact specification of `compactDerivToCNFTSLP`: preserves semantics, depth, and max rank,
with `rules.length = D.dagSize` and `tslpSize ≤ 2 * D.dagSize`. -/
theorem compactDerivToCNFTSLP_spec {α : Type} [DecidableEq α]
    (D : FullBinTree (DerivLabel α)) (hval : IsValidDeriv D) :
    let G := compactDerivToCNFTSLP D hval
    G.eval = evalDeriv D ∧
    G.rules.length = D.dagSize ∧
    G.tslpSize ≤ 2 * D.dagSize ∧
    G.depth = D.depth ∧
    G.SlotValid ∧
    (∀ i < G.rules.length, ∃ s ∈ D.subtrees, G.ruleRank i = (evalDeriv s).rank ∧
      G.evalRule i = evalDeriv s) := by
  have hinv0 : CompileStateInv D ([], []) :=
    ⟨List.nodup_nil, rfl, (by intro v hv; cases hv), (by intro i r hr; simp at hr),
      (by intro i hi; simp at hi), (by intro i l r s hr; simp at hr)⟩
  have hsp := compileDerivGo_spec D D (by cases D <;> simp [FullBinTree.subtrees]) hval ([], []) hinv0
  set st := compileDerivGo D ([], [])
  rcases hsp with ⟨⟨hnodup, hlen, hsub, hwf, hev, hslot⟩, _, hcov⟩
  have hDmem : D ∈ st.1 := hcov D (by cases D <;> simp [FullBinTree.subtrees])
  have hidx : st.1.idxOf D < st.1.length := List.idxOf_lt_length_iff.mpr hDmem
  have hgetD : st.1[st.1.idxOf D] = D := List.getElem_idxOf hidx
  have heq_set : st.1.toFinset = D.subtrees := by
    ext v
    simp only [List.mem_toFinset]
    exact ⟨fun hv => (hsub v hv).1, fun hv => hcov v hv⟩
  have hcard : st.2.length = D.dagSize := by
    rw [← hlen, ← List.toFinset_card_of_nodup hnodup, heq_set]; rfl
  rcases hev (st.1.idxOf D) hidx with ⟨heD, _, hdD⟩
  rw [hgetD] at heD hdD
  refine ⟨heD, hcard, ?_, hdD, hslot, ?_⟩
  · rw [← hcard]
    exact (compactDerivToCNFTSLP D hval).tslpSize_le_two_mul_rules
  · intro i hi
    have hi1 : i < st.1.length := by simpa [compactDerivToCNFTSLP, hlen] using hi
    refine ⟨st.1[i], (hsub _ (List.getElem_mem hi1)).1, (hev i hi1).2.1, (hev i hi1).1⟩


end PNP.GHJL15TreeGrammarCore
