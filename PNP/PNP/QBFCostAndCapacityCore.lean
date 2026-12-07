/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QBFProofComplexityCore
import PNP.QBFStrategyLowerBounds

/-!
# Universal Winning-Strategy Cost and Semantic Capacity for QBFs (`PNP.QBFCostAndCapacityCore`)

This module formalizes the semantic universal winning-strategy cost `qbfCost Φ` and block-response
capacity framework of Olaf Beyersdorff, Joshua Blinkhorn, and Luke Hinde (*STACS 2018* /
*Log. Methods Comput. Sci. (LMCS)* 15(1):13, 2019, DOI `10.23638/LMCS-15(1:13)2019`,
*"Size, cost, and capacity: A semantic technique for hard random QBFs"*) and Beyersdorff, Blinkhorn,
and Meena Mahajan (*STACS 2019* / *TOCT*), 100% computably over arbitrary prenex CNF QBFs (`PCNF`).

## Prior-Art Context

Propositional resolution and QBF syntax foundations in Lean 4 appear in
`cslib-community/cslib-frontier` (`Logics/Propositional/Resolution/*`,
`Logics/Propositional/QBF/*`). Within this codebase, our QBF resolution–expansion and Frege
foundations build on Beyersdorff–Chew–Janota (*ACM Trans. Comput. Theory (TOCT)* 11(4):26, 2019,
DOI `10.1145/3352155`) and Beyersdorff–Bonacina–Chew–Pich (*J. ACM* 67(2):9, 2020) in
`PNP.QBFProofComplexityCore` and `PNP.QBFStrategyLowerBounds`. This module introduces the general
quantifier-block cost/capacity layer over arbitrary quantifier alternation:

1. **Maximal Contiguous Quantifier Block Decomposition (`prefixBlocks`, `univBlocks`):**
   Partitions any `Prefix` into alternating maximal contiguous blocks of existential and universal
   variables, proving exact prefix reconstruction, contiguity, and `Σ_3` / multi-block alignment.
2. **Exact Finite Range Size of Universal Countermodel Strategies (`strategyBlockResponses`,
   `strategyBlockCost`, `strategyCost`, `strategyTotalCost`):**
   Computes the exact deduplicated set of `U`-response vectors emitted by any `S : UnivStrategy Φ`
   across all existential plays via finite enumeration of `existVars Φ.qprefix`.
3. **Choice-Free Computable Universal Strategy Cost (`qbfCost`, `qbfBlockCost`, `qbfTotalCost`):**
   Enumerates canonical finite causal strategy tables over `precExistVars Φ.qprefix u`, defines
   `qbfCost Φ := min_{S winning} max_{U ∈ univBlocks Φ.qprefix} |range(S|_U)|` with zero
   `Classical.choice`, and proves exact characterization (`qbfCost_ge_iff`,
   `exists_min_cost_winning_strategy`), uniqueness lower bounds (`qbfCost_mono_of_unique_response`),
   and the general semantic capacity principle (`qbfCost_le_of_winning_block_capacity`).
-/

namespace PNP.QBFCostAndCapacityCore

open PNP.OracleCircuit
open PNP.ConstructiveKarpLipton
open PNP.QBFProofComplexityCore
open PNP.QBFStrategyLowerBounds

/-! ## Section 1: Deduplication, Minima, and Binary Indexing Utilities -/

/-- Computable duplicate elimination preserving exact membership. -/
def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: as =>
      let rest := dedupList as
      if a ∈ rest then rest else a :: rest

/-- `dedupList xs` preserves exact element membership. -/
theorem mem_dedupList_iff {α : Type} [DecidableEq α] (xs : List α) (x : α) :
    x ∈ dedupList xs ↔ x ∈ xs := by
  induction xs generalizing x with
  | nil => simp [dedupList]
  | cons a as ih =>
      dsimp only [dedupList]
      by_cases ha : a ∈ dedupList as
      · simp only [ha, ↓reduceIte, ih, List.mem_cons]
        exact ⟨fun h => Or.inr h, fun h => h.elim (fun hxa => hxa ▸ (ih a).mp ha) id⟩
      · simp only [ha, ↓reduceIte, List.mem_cons, ih]

/-- `dedupList xs` is always duplicate-free. -/
theorem dedupList_nodup {α : Type} [DecidableEq α] (xs : List α) : (dedupList xs).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a as ih =>
      dsimp only [dedupList]
      by_cases ha : a ∈ dedupList as
      · simp only [ha, ↓reduceIte]; exact ih
      · simp only [ha, ↓reduceIte]; exact List.nodup_cons.mpr ⟨ha, ih⟩

/-- If `xs` is duplicate-free and every element of `xs` lies in `ys`, then `xs.length ≤ ys.length`. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | a :: t, ys, hnd, hsub => by
      obtain ⟨ha_nin, ht_nd⟩ := List.nodup_cons.mp hnd
      have ha_in : a ∈ ys := hsub a List.mem_cons_self
      have hsub_t : ∀ x ∈ t, x ∈ ys.erase a := fun x hx =>
        (List.mem_erase_of_ne (fun (h : x = a) => ha_nin (h ▸ hx))).mpr
          (hsub x (List.mem_cons_of_mem _ hx))
      have hle := nodup_length_le_of_subset t (ys.erase a) ht_nd hsub_t
      have her := List.length_erase_of_mem ha_in
      have hpos : 1 ≤ ys.length := List.length_pos_of_mem ha_in
      simp only [List.length_cons]
      omega

/-- If every element of `xs` belongs to `ys`, then `(dedupList xs).length ≤ ys.length`. -/
theorem dedupList_length_le_of_subset {α : Type} [DecidableEq α] {xs ys : List α}
    (hsub : ∀ x ∈ xs, x ∈ ys) : (dedupList xs).length ≤ ys.length :=
  nodup_length_le_of_subset (dedupList xs) ys (dedupList_nodup xs)
    (fun x hx => hsub x ((mem_dedupList_iff xs x).mp hx))

/-- If `xs` is duplicate-free and every element of `xs` lies in `ys`, then `xs.length ≤ (dedupList ys).length`. -/
theorem nodup_length_le_dedupList {α : Type} [DecidableEq α] {xs ys : List α}
    (hnd : xs.Nodup) (hsub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ (dedupList ys).length :=
  nodup_length_le_of_subset xs (dedupList ys) hnd
    (fun x hx => (mem_dedupList_iff ys x).mpr (hsub x hx))

/-- Two lists with identical element membership have equal `dedupList` lengths. -/
theorem dedupList_length_eq_of_mem_iff {α : Type} [DecidableEq α] {xs ys : List α}
    (hiff : ∀ x, x ∈ xs ↔ x ∈ ys) : (dedupList xs).length = (dedupList ys).length :=
  Nat.le_antisymm
    (nodup_length_le_dedupList (dedupList_nodup xs) fun x hx => (hiff x).mp ((mem_dedupList_iff xs x).mp hx))
    (nodup_length_le_dedupList (dedupList_nodup ys) fun x hx => (hiff x).mpr ((mem_dedupList_iff ys x).mp hx))

/-- Mapping a list through any function cannot increase deduplicated cardinality. -/
theorem dedupList_map_length_le {α β : Type} [DecidableEq α] [DecidableEq β]
    (f : α → β) (xs : List α) : (dedupList (xs.map f)).length ≤ (dedupList xs).length := by
  have hsub : ∀ y ∈ xs.map f, y ∈ (dedupList xs).map f := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact List.mem_map_of_mem ((mem_dedupList_iff xs x).mpr hx)
  exact Nat.le_trans (dedupList_length_le_of_subset hsub) (by rw [List.length_map])

/-- Minimum value of `f` over a list (`0` on the empty list). -/
def minOverList {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => xs.foldl (fun acc y => min acc (f y)) (f x)

private theorem foldl_min_le_init {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    xs.foldl (fun acc y => min acc (f y)) init ≤ init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons y ys ih =>
      exact Nat.le_trans (ih (min init (f y))) (Nat.min_le_left _ _)

private theorem foldl_min_le_mem {α : Type} (f : α → Nat) (xs : List α) (init : Nat)
    {x : α} (hx : x ∈ xs) : xs.foldl (fun acc y => min acc (f y)) init ≤ f x := by
  induction xs generalizing init with
  | nil => cases hx
  | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hy
      · exact Nat.le_trans (foldl_min_le_init f ys (min init (f x))) (Nat.min_le_right _ _)
      · exact ih (min init (f y)) hy

private theorem foldl_min_ge_of_all {α : Type} (f : α → Nat) (xs : List α) (init c : Nat)
    (hinit : c ≤ init) (hall : ∀ x ∈ xs, c ≤ f x) :
    c ≤ xs.foldl (fun acc y => min acc (f y)) init := by
  induction xs generalizing init with
  | nil => exact hinit
  | cons y ys ih =>
      exact ih (min init (f y)) (Nat.le_min.mpr ⟨hinit, hall y List.mem_cons_self⟩)
        (fun x hx => hall x (List.mem_cons_of_mem _ hx))

private theorem foldl_min_attained {α : Type} (f : α → Nat) (xs : List α) (init : Nat) :
    xs.foldl (fun acc y => min acc (f y)) init = init ∨
    ∃ x ∈ xs, f x = xs.foldl (fun acc y => min acc (f y)) init := by
  induction xs generalizing init with
  | nil => exact Or.inl rfl
  | cons y ys ih =>
      dsimp only [List.foldl]
      rcases ih (min init (f y)) with heq | ⟨x, hx, hfx⟩
      · by_cases hle : init ≤ f y
        · rw [Nat.min_eq_left hle] at heq ⊢; exact Or.inl heq
        · rw [Nat.min_eq_right (Nat.le_of_not_le hle)] at heq ⊢
          exact Or.inr ⟨y, List.mem_cons_self, heq.symm⟩
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

/-- `minOverList f xs` is at most `f x` for every `x ∈ xs`. -/
theorem minOverList_le_of_mem {α : Type} (f : α → Nat) {xs : List α} {x : α} (hx : x ∈ xs) :
    minOverList f xs ≤ f x := by
  cases xs with
  | nil => cases hx
  | cons a as =>
      dsimp only [minOverList]
      rcases List.mem_cons.mp hx with rfl | hmem
      · exact foldl_min_le_init f as (f x)
      · exact foldl_min_le_mem f as (f a) hmem

/-- On a nonempty list, `minOverList f xs` is attained by some element `x ∈ xs`. -/
theorem exists_mem_minOverList_eq {α : Type} (f : α → Nat) {xs : List α} (hne : xs ≠ []) :
    ∃ x ∈ xs, f x = minOverList f xs := by
  cases xs with
  | nil => exact False.elim (hne rfl)
  | cons a as =>
      dsimp only [minOverList]
      rcases foldl_min_attained f as (f a) with heq | ⟨x, hx, hfx⟩
      · exact ⟨a, List.mem_cons_self, heq.symm⟩
      · exact ⟨x, List.mem_cons_of_mem _ hx, hfx⟩

/-- On a nonempty list, a uniform lower bound `∀ x ∈ xs, c ≤ f x` implies `c ≤ minOverList f xs`. -/
theorem le_minOverList_of_forall {α : Type} (f : α → Nat) {xs : List α} (hne : xs ≠ [])
    {c : Nat} (hall : ∀ x ∈ xs, c ≤ f x) : c ≤ minOverList f xs := by
  obtain ⟨x, hx, hfx⟩ := exists_mem_minOverList_eq f hne
  exact hfx ▸ hall x hx

/-- Maximum value in a list of natural numbers (`0` on the empty list). -/
def maxNatList (xs : List Nat) : Nat :=
  xs.foldl max 0

private theorem foldl_max_ge_init (xs : List Nat) (init : Nat) :
    init ≤ xs.foldl max init := by
  induction xs generalizing init with
  | nil => exact Nat.le_refl _
  | cons a as ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih (max init a))

/-- Every element of `xs` is at most `maxNatList xs`. -/
theorem le_maxNatList_of_mem {xs : List Nat} {x : Nat} (hx : x ∈ xs) :
    x ≤ maxNatList xs := by
  suffices h : ∀ (ys : List Nat) (init : Nat), x ∈ ys → x ≤ ys.foldl max init from h xs 0 hx
  intro ys
  induction ys with
  | nil => intro _ h; cases h
  | cons a as ih =>
      intro init hmem
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact Nat.le_trans (Nat.le_max_right _ _) (foldl_max_ge_init as (max init x))
      · exact ih (max init a) hrest

/-- If every element of `xs` is at most `B`, then `maxNatList xs ≤ B`. -/
theorem maxNatList_le_of_forall {xs : List Nat} {B : Nat} (h : ∀ x ∈ xs, x ≤ B) :
    maxNatList xs ≤ B := by
  suffices haux : ∀ (ys : List Nat) (init : Nat), init ≤ B → (∀ x ∈ ys, x ≤ B) →
      ys.foldl max init ≤ B from haux xs 0 (Nat.zero_le B) h
  intro ys
  induction ys with
  | nil => intro init hinit _; exact hinit
  | cons a as ih =>
      intro init hinit hall
      exact ih (max init a) (Nat.max_le.mpr ⟨hinit, hall a List.mem_cons_self⟩)
        (fun x hx => hall x (List.mem_cons_of_mem _ hx))

/-- Little-endian binary decoding of a bit list into a natural number `< 2 ^ bs.length`. -/
def bitsToNat : List Bool → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- Little-endian binary encoding of `n : Nat` into a bit list of exact length `k`. -/
def natToBits : Nat → Nat → List Bool
  | 0, _ => []
  | k + 1, n => (n % 2 == 1) :: natToBits k (n / 2)

/-- `natToBits k n` has exact length `k`. -/
@[simp] theorem natToBits_length (k n : Nat) : (natToBits k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp only [natToBits, List.length_cons, ih]

/-- `bitsToNat bs` lies strictly below `2 ^ bs.length`. -/
theorem bitsToNat_lt (bs : List Bool) : bitsToNat bs < 2 ^ bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
      simp only [bitsToNat, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- `natToBits` is a left inverse to `bitsToNat` at length `bs.length`. -/
theorem natToBits_bitsToNat (bs : List Bool) : natToBits bs.length (bitsToNat bs) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      simp only [List.length_cons, bitsToNat, natToBits]
      cases b with
      | false =>
          have hmod : (0 + 2 * bitsToNat bs) % 2 = 0 := by omega
          have hdiv : (0 + 2 * bitsToNat bs) / 2 = bitsToNat bs := by omega
          simp only [Bool.false_eq_true, ↓reduceIte, hmod, hdiv, ih]; rfl
      | true =>
          have hmod : (1 + 2 * bitsToNat bs) % 2 = 1 := by omega
          have hdiv : (1 + 2 * bitsToNat bs) / 2 = bitsToNat bs := by omega
          simp only [↓reduceIte, hmod, hdiv, ih]; rfl

/-- `bitsToNat` is a left inverse to `natToBits k` on `0 .. 2 ^ k - 1`. -/
theorem bitsToNat_natToBits (k n : Nat) (hn : n < 2 ^ k) : bitsToNat (natToBits k n) = n := by
  induction k generalizing n with
  | zero =>
      simp only [Nat.pow_zero] at hn
      simp only [natToBits, bitsToNat]; omega
  | succ k ih =>
      simp only [Nat.pow_succ] at hn
      have hdiv_lt : n / 2 < 2 ^ k := by omega
      simp only [natToBits, bitsToNat, ih (n / 2) hdiv_lt]
      by_cases hm : n % 2 = 1
      · simp only [hm, beq_self_eq_true, ↓reduceIte]; omega
      · have hm0 : n % 2 = 0 := by omega
        have hbeq : ((n % 2) == 1) = false := by rw [hm0]; rfl
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]; omega

/-! ## Section 2: Quantifier Block Decomposition (`prefixBlocks`, `univBlocks`) -/

/-- All existential variables in prefix `P` in quantifier order. -/
def existVars (P : Prefix) : List Nat :=
  (P.filter fun p => p.1 == .exist).map Prod.snd

/-- All universal variables in prefix `P` in quantifier order. -/
def univVars (P : Prefix) : List Nat :=
  (P.filter fun p => p.1 == .univ).map Prod.snd

/-- All existential variables in prefix `P` strictly preceding variable `u`. -/
def precExistVars (P : Prefix) (u : Nat) : List Nat :=
  (P.filter fun p => (p.1 == .exist) && decide (levelOf P p.2 < levelOf P u)).map Prod.snd

/-- Partition a quantifier prefix `P` into maximal contiguous same-quantifier blocks. -/
def prefixBlocks : Prefix → List (Quant × List Nat)
  | [] => []
  | (q, v) :: rest =>
      match prefixBlocks rest with
      | [] => [(q, [v])]
      | (q', vs) :: bs =>
          if q == q' then (q, v :: vs) :: bs
          else (q, [v]) :: (q', vs) :: bs

/-- Flatten a list of quantifier blocks back into a `Prefix`. -/
def blocksToPrefix (bs : List (Quant × List Nat)) : Prefix :=
  bs.flatMap fun b => b.2.map (b.1, ·)

/-- Extract all maximal contiguous universal quantifier blocks from prefix `P`. -/
def univBlocks (P : Prefix) : List (List Nat) :=
  (prefixBlocks P).filterMap fun b => if b.1 == .univ then some b.2 else none

/-- `blocksToPrefix (prefixBlocks P)` reconstructs `P` identically. -/
theorem blocksToPrefix_prefixBlocks (P : Prefix) : blocksToPrefix (prefixBlocks P) = P := by
  induction P with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨q, v⟩
      dsimp only [prefixBlocks]
      cases hpb : prefixBlocks rest with
      | nil =>
          rw [hpb] at ih
          dsimp only [blocksToPrefix] at ih ⊢
          simp only [List.flatMap_nil] at ih
          subst ih; rfl
      | cons b bs =>
          rcases b with ⟨q', vs⟩
          rw [hpb] at ih
          by_cases hqq : q = q'
          · subst hqq
            simp only [beq_self_eq_true, ↓reduceIte, blocksToPrefix, List.flatMap_cons,
              List.map_cons, List.cons_append] at ih ⊢
            exact congrArg ((q, v) :: ·) ih
          · simp only [beq_false_of_ne hqq, Bool.false_eq_true, ↓reduceIte, blocksToPrefix,
              List.flatMap_cons, List.map_cons, List.map_nil, List.singleton_append] at ih ⊢
            exact congrArg ((q, v) :: ·) ih

/-- Every block in `prefixBlocks P` is nonempty. -/
theorem mem_prefixBlocks_nonempty {P : Prefix} {b : Quant × List Nat} (hb : b ∈ prefixBlocks P) :
    b.2 ≠ [] := by
  induction P with
  | nil => cases hb
  | cons hd rest ih =>
      rcases hd with ⟨q, v⟩
      dsimp only [prefixBlocks] at hb
      cases hpb : prefixBlocks rest with
      | nil =>
          rw [hpb] at hb
          obtain rfl := List.mem_singleton.mp hb
          exact List.cons_ne_nil _ _
      | cons b0 bs =>
          rcases b0 with ⟨q', vs⟩
          rw [hpb] at hb
          by_cases hqq : q = q'
          · simp only [hqq, beq_self_eq_true, ↓reduceIte, List.mem_cons] at hb
            rcases hb with rfl | hrest
            · exact List.cons_ne_nil _ _
            · exact ih (hpb ▸ List.mem_cons_of_mem _ hrest)
          · simp only [beq_false_of_ne hqq, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hb
            rcases hb with rfl | hrest
            · exact List.cons_ne_nil _ _
            · exact ih (hpb ▸ List.mem_cons.mpr hrest)

/-- Every element `(q, v)` of a block in `prefixBlocks P` belongs to `P`. -/
theorem mem_prefix_of_mem_prefixBlocks {P : Prefix} {q : Quant} {vs : List Nat}
    (hb : (q, vs) ∈ prefixBlocks P) {v : Nat} (hv : v ∈ vs) : (q, v) ∈ P := by
  rw [← blocksToPrefix_prefixBlocks P]
  exact List.mem_flatMap.mpr ⟨(q, vs), hb, List.mem_map.mpr ⟨v, hv, rfl⟩⟩

/-- Every `(q, v) ∈ P` belongs to some block `(q, vs) ∈ prefixBlocks P`. -/
theorem exists_mem_prefixBlocks_of_mem_prefix {P : Prefix} {q : Quant} {v : Nat} (h : (q, v) ∈ P) :
    ∃ vs, (q, vs) ∈ prefixBlocks P ∧ v ∈ vs := by
  rw [← blocksToPrefix_prefixBlocks P] at h
  obtain ⟨⟨q', vs⟩, hb, hm⟩ := List.mem_flatMap.mp h
  obtain ⟨w, hw, heq⟩ := List.mem_map.mp hm
  cases heq
  exact ⟨vs, hb, hw⟩

/-- `quantOf P v = some q` whenever `(q, v) ∈ P` and `(prefixVars P).Nodup`. -/
theorem quantOf_eq_some_of_mem_prefix {P : Prefix} (hnd : (prefixVars P).Nodup)
    {q : Quant} {v : Nat} (hm : (q, v) ∈ P) : quantOf P v = some q := by
  induction P with
  | nil => cases hm
  | cons hd rest ih =>
      obtain ⟨hw_nin, hrest_nd⟩ := List.nodup_cons.mp hnd
      rcases hd with ⟨q₀, w₀⟩
      rcases List.mem_cons.mp hm with hhead | htail
      · cases hhead; simp only [quantOf, ↓reduceIte]
      · have hne : v ≠ w₀ := fun h => hw_nin (h ▸ List.mem_map.mpr ⟨(q, v), htail, rfl⟩)
        simpa only [quantOf, hne, ↓reduceIte] using ih hrest_nd htail

/-- Membership in `existVars P` characterizes `quantOf P v = some .exist`. -/
theorem mem_existVars_iff {P : Prefix} (hnd : (prefixVars P).Nodup) {v : Nat} :
    v ∈ existVars P ↔ quantOf P v = some .exist := by
  dsimp only [existVars]
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨q, w⟩, hmem, rfl⟩
    obtain ⟨hp, hq⟩ := List.mem_filter.mp hmem
    have hqe : q = .exist := beq_iff_eq.mp hq
    subst hqe
    exact quantOf_eq_some_of_mem_prefix hnd hp
  · intro hq
    exact ⟨(.exist, v), List.mem_filter.mpr ⟨mem_prefix_of_quantOf hq, rfl⟩, rfl⟩

/-- Membership in `univVars P` characterizes `quantOf P v = some .univ`. -/
theorem mem_univVars_iff {P : Prefix} (hnd : (prefixVars P).Nodup) {v : Nat} :
    v ∈ univVars P ↔ quantOf P v = some .univ := by
  dsimp only [univVars]
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨q, w⟩, hmem, rfl⟩
    obtain ⟨hp, hq⟩ := List.mem_filter.mp hmem
    have hqu : q = .univ := beq_iff_eq.mp hq
    subst hqu
    exact quantOf_eq_some_of_mem_prefix hnd hp
  · intro hq
    exact ⟨(.univ, v), List.mem_filter.mpr ⟨mem_prefix_of_quantOf hq, rfl⟩, rfl⟩

/-- Membership in `precExistVars P u` characterizes existential variables strictly preceding `u`. -/
theorem mem_precExistVars_iff {P : Prefix} (hnd : (prefixVars P).Nodup) {u x : Nat} :
    x ∈ precExistVars P u ↔ quantOf P x = some .exist ∧ levelOf P x < levelOf P u := by
  dsimp only [precExistVars]
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨q, w⟩, hmem, rfl⟩
    obtain ⟨hp, hcond⟩ := List.mem_filter.mp hmem
    obtain ⟨hqb, hlt⟩ := Bool.and_eq_true_iff.mp hcond
    have hqe : q = .exist := beq_iff_eq.mp hqb
    subst hqe
    exact ⟨quantOf_eq_some_of_mem_prefix hnd hp, of_decide_eq_true hlt⟩
  · rintro ⟨hqx, hlt⟩
    exact ⟨(.exist, x), List.mem_filter.mpr ⟨mem_prefix_of_quantOf hqx,
      Bool.and_eq_true_iff.mpr ⟨rfl, decide_eq_true hlt⟩⟩, rfl⟩

/-- `existVars P` is duplicate-free whenever `(prefixVars P).Nodup`. -/
theorem existVars_nodup {P : Prefix} (hnd : (prefixVars P).Nodup) : (existVars P).Nodup :=
  nodup_map_filter' _ Prod.snd hnd

/-- `univVars P` is duplicate-free whenever `(prefixVars P).Nodup`. -/
theorem univVars_nodup {P : Prefix} (hnd : (prefixVars P).Nodup) : (univVars P).Nodup :=
  nodup_map_filter' _ Prod.snd hnd

/-- `precExistVars P u` is duplicate-free whenever `(prefixVars P).Nodup`. -/
theorem precExistVars_nodup {P : Prefix} (hnd : (prefixVars P).Nodup) (u : Nat) :
    (precExistVars P u).Nodup :=
  nodup_map_filter' _ Prod.snd hnd

/-- Every universal block `U ∈ univBlocks P` is nonempty. -/
theorem mem_univBlocks_nonempty {P : Prefix} {U : List Nat} (hU : U ∈ univBlocks P) : U ≠ [] := by
  obtain ⟨⟨q, vs⟩, hb, hsome⟩ := List.mem_filterMap.mp hU
  cases q with
  | exist => simp at hsome
  | univ =>
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hsome
      subst hsome
      exact mem_prefixBlocks_nonempty hb

/-- Every variable in `U ∈ univBlocks P` is bound universally in `P`. -/
theorem mem_univBlocks_quantOf {P : Prefix} (hnd : (prefixVars P).Nodup) {U : List Nat}
    (hU : U ∈ univBlocks P) {u : Nat} (hu : u ∈ U) : quantOf P u = some .univ := by
  obtain ⟨⟨q, vs⟩, hb, hsome⟩ := List.mem_filterMap.mp hU
  cases q with
  | exist => simp at hsome
  | univ =>
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hsome
      subst hsome
      exact quantOf_eq_some_of_mem_prefix hnd (mem_prefix_of_mem_prefixBlocks hb hu)

/-- Every universal variable in `P` belongs to some block `U ∈ univBlocks P`. -/
theorem exists_univBlock_of_quantOf_univ {P : Prefix} {u : Nat} (hu : quantOf P u = some .univ) :
    ∃ U ∈ univBlocks P, u ∈ U := by
  obtain ⟨vs, hb, hu_vs⟩ := exists_mem_prefixBlocks_of_mem_prefix (mem_prefix_of_quantOf hu)
  exact ⟨vs, List.mem_filterMap.mpr ⟨(.univ, vs), hb, by simp⟩, hu_vs⟩

/-- Every block `U ∈ univBlocks P` is duplicate-free whenever `(prefixVars P).Nodup`. -/
theorem mem_univBlocks_nodup {P : Prefix} (hnd : (prefixVars P).Nodup) {U : List Nat}
    (hU : U ∈ univBlocks P) : U.Nodup := by
  obtain ⟨⟨q, vs⟩, hb, hsome⟩ := List.mem_filterMap.mp hU
  cases q with
  | exist => simp at hsome
  | univ =>
      simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hsome
      subst hsome
      obtain ⟨l₁, l₂, heq⟩ := List.append_of_mem hb
      have hflat : P = blocksToPrefix l₁ ++ vs.map (Quant.univ, ·) ++ blocksToPrefix l₂ := by
        rw [← blocksToPrefix_prefixBlocks P, heq]
        simp only [blocksToPrefix, List.flatMap_append, List.flatMap_cons, List.append_assoc]
      rw [hflat] at hnd
      simp only [prefixVars, List.map_append, List.map_map, Function.comp_def, List.map_id'] at hnd
      exact (List.nodup_append.mp (List.nodup_append.mp hnd).1).2.1

/-- Explicit `prefixBlocks` computation for uniform-quantifier prefix segments. -/
theorem prefixBlocks_map_const (q : Quant) (vs : List Nat) (hne : vs ≠ []) :
    prefixBlocks (vs.map (q, ·)) = [(q, vs)] := by
  induction vs with
  | nil => exact False.elim (hne rfl)
  | cons v rest ih =>
      cases rest with
      | nil => rfl
      | cons w ws =>
          have hne' : w :: ws ≠ [] := List.cons_ne_nil _ _
          have hstep : prefixBlocks ((q, v) :: (w :: ws).map (q, ·)) =
              match prefixBlocks ((w :: ws).map (q, ·)) with
              | [] => [(q, [v])]
              | (q', vs') :: bs' =>
                  if q == q' then (q, v :: vs') :: bs' else (q, [v]) :: (q', vs') :: bs' := rfl
          rw [List.map_cons, hstep, ih hne']
          simp only [beq_self_eq_true, ↓reduceIte]

private theorem prefixBlocks_cons (q : Quant) (v : Nat) (rest : Prefix) :
    prefixBlocks ((q, v) :: rest) =
      match prefixBlocks rest with
      | [] => [(q, [v])]
      | (q', vs) :: bs =>
          if q == q' then (q, v :: vs) :: bs
          else (q, [v]) :: (q', vs) :: bs := rfl

/-- Appending two prefixes whose boundary quantifiers differ concatenates their `prefixBlocks`. -/
theorem prefixBlocks_append_ne_quant (P₁ P₂ : Prefix)
    (hdiff : ∀ q₁ vs₁ bs₁ q₂ vs₂ bs₂,
      prefixBlocks P₁ = bs₁ ++ [(q₁, vs₁)] →
      prefixBlocks P₂ = (q₂, vs₂) :: bs₂ → q₁ ≠ q₂) :
    prefixBlocks (P₁ ++ P₂) = prefixBlocks P₁ ++ prefixBlocks P₂ := by
  induction P₁ with
  | nil => rfl
  | cons hd rest ih =>
      rcases hd with ⟨q, v⟩
      cases rest with
      | nil =>
          rw [List.cons_append, List.nil_append, prefixBlocks_cons]
          cases h2 : prefixBlocks P₂ with
          | nil => rfl
          | cons b2 bs2 =>
              rcases b2 with ⟨q₂, vs₂⟩
              have hne : q ≠ q₂ := hdiff q [v] [] q₂ vs₂ bs2 rfl h2
              simp only [beq_false_of_ne hne, Bool.false_eq_true, ↓reduceIte]
              rfl
      | cons hd' rest' =>
          have hdiff' : ∀ q₁ vs₁ bs₁ q₂ vs₂ bs₂,
              prefixBlocks (hd' :: rest') = bs₁ ++ [(q₁, vs₁)] →
              prefixBlocks P₂ = (q₂, vs₂) :: bs₂ → q₁ ≠ q₂ := by
            intro q₁ vs₁ bs₁ q₂ vs₂ bs₂ h1 h2
            have hpb1 := prefixBlocks_cons q v (hd' :: rest')
            rw [h1] at hpb1
            cases bs₁ with
            | nil =>
                simp only [List.nil_append] at hpb1
                by_cases hqq : q = q₁
                · subst hqq
                  simp only [beq_self_eq_true, ↓reduceIte] at hpb1
                  exact hdiff q (v :: vs₁) [] q₂ vs₂ bs₂ hpb1 h2
                · simp only [beq_false_of_ne hqq, Bool.false_eq_true, ↓reduceIte] at hpb1
                  exact hdiff q₁ vs₁ [(q, [v])] q₂ vs₂ bs₂ hpb1 h2
            | cons b0 bs0 =>
                rcases b0 with ⟨q0, vs0⟩
                simp only [List.cons_append] at hpb1
                by_cases hqq : q = q0
                · subst hqq
                  simp only [beq_self_eq_true, ↓reduceIte] at hpb1
                  exact hdiff q₁ vs₁ ((q, v :: vs0) :: bs0) q₂ vs₂ bs₂ hpb1 h2
                · simp only [beq_false_of_ne hqq, Bool.false_eq_true, ↓reduceIte] at hpb1
                  exact hdiff q₁ vs₁ ((q, [v]) :: (q0, vs0) :: bs0) q₂ vs₂ bs₂ hpb1 h2
          have hrec := ih hdiff'
          have hrest_ne : prefixBlocks (hd' :: rest') ≠ [] := by
            intro hnil
            have := blocksToPrefix_prefixBlocks (hd' :: rest')
            rw [hnil] at this; cases this
          rw [List.cons_append, prefixBlocks_cons, hrec]
          conv => rhs; arg 1; rw [prefixBlocks_cons]
          cases hpb : prefixBlocks (hd' :: rest') with
          | nil => exact False.elim (hrest_ne hpb)
          | cons b0 bs0 =>
              rcases b0 with ⟨q', vs'⟩
              simp only [List.cons_append]
              by_cases hqq : q = q'
              · subst hqq; simp only [beq_self_eq_true, ↓reduceIte, List.cons_append]
              · simp only [beq_false_of_ne hqq, Bool.false_eq_true, ↓reduceIte, List.cons_append]

/-- Helper computing `univBlocks` for a `Σ_3` (`∃ X ∀ U ∃ T`) prefix when `U ≠ []`. -/
theorem univBlocks_sigma3 {Φ : PCNF} (sp : Sigma3Split Φ) (hU : sp.varsU ≠ []) :
    univBlocks Φ.qprefix = [sp.varsU] := by
  have hPU : prefixBlocks (sp.varsU.map (Quant.univ, ·)) = [(.univ, sp.varsU)] :=
    prefixBlocks_map_const .univ sp.varsU hU
  have hpb_XU : prefixBlocks (sp.varsX.map (Quant.exist, ·) ++ sp.varsU.map (Quant.univ, ·)) =
      prefixBlocks (sp.varsX.map (Quant.exist, ·)) ++ [(.univ, sp.varsU)] := by
    cases hX : sp.varsX with
    | nil => simp [prefixBlocks, hPU]
    | cons x xs =>
        have hPX := prefixBlocks_map_const .exist (x :: xs) (List.cons_ne_nil _ _)
        rw [prefixBlocks_append_ne_quant, hPU]
        intro q₁ vs₁ bs₁ q₂ vs₂ bs₂ h1 h2
        rw [hPX] at h1; rw [hPU] at h2
        have hq₁ : q₁ = .exist := by
          cases bs₁ with
          | nil => injection h1 with hhead _; cases hhead; rfl
          | cons b0 bs0 =>
              have hlen := congrArg List.length h1
              simp only [List.length_cons, List.length_append, List.length_nil] at hlen; omega
        have hq₂ : q₂ = .univ := by injection h2 with hhead _; cases hhead; rfl
        rw [hq₁, hq₂]; decide
  have hpb_all : prefixBlocks Φ.qprefix =
      prefixBlocks (sp.varsX.map (Quant.exist, ·)) ++ [(.univ, sp.varsU)] ++
      prefixBlocks (sp.varsT.map (Quant.exist, ·)) := by
    rw [sp.qprefix_eq]
    cases hT : sp.varsT with
    | nil => simp [prefixBlocks, hpb_XU]
    | cons t ts =>
        have hPT := prefixBlocks_map_const .exist (t :: ts) (List.cons_ne_nil _ _)
        rw [prefixBlocks_append_ne_quant, hpb_XU]
        intro q₁ vs₁ bs₁ q₂ vs₂ bs₂ h1 h2
        rw [hpb_XU] at h1; rw [hPT] at h2
        have hq₁ : q₁ = .univ := by
          have hlast := congrArg (fun l => l.getLast?) h1
          simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _),
            List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hlast
          exact hlast.1.symm
        have hq₂ : q₂ = .exist := by injection h2 with hhead _; cases hhead; rfl
        rw [hq₁, hq₂]; decide
  dsimp only [univBlocks]
  rw [hpb_all, List.filterMap_append, List.filterMap_append]
  have hnoU : ∀ (vs : List Nat),
      (prefixBlocks (vs.map (Quant.exist, ·))).filterMap
        (fun b => if b.1 == .univ then some b.2 else none) = [] := by
    intro vs
    cases vs with
    | nil => rfl
    | cons v rest => rw [prefixBlocks_map_const .exist (v :: rest) (List.cons_ne_nil _ _)]; rfl
  rw [hnoU sp.varsX, hnoU sp.varsT]
  rfl

/-- `univBlocks` of a `Σ_3` prefix with empty `varsU` is `[]`. -/
theorem univBlocks_sigma3_nil {Φ : PCNF} (sp : Sigma3Split Φ) (hU : sp.varsU = []) :
    univBlocks Φ.qprefix = [] := by
  have hP : Φ.qprefix = (sp.varsX ++ sp.varsT).map (Quant.exist, ·) := by
    rw [sp.qprefix_eq, hU, List.map_nil, List.append_nil, List.map_append]
  dsimp only [univBlocks]
  rw [hP]
  cases hxt : sp.varsX ++ sp.varsT with
  | nil => rfl
  | cons v rest => rw [prefixBlocks_map_const .exist (v :: rest) (List.cons_ne_nil _ _)]; rfl

/-! ## Section 3: Finite Existential Enumeration & Strategy Block Cost -/

/-- Build a `QAssign` mapping each variable in `xs` to the matching bit in `bs` (`false` elsewhere). -/
def assignFromVars : List Nat → List Bool → QAssign
  | [], _ => fun _ => false
  | _, [] => fun _ => false
  | x :: xs, b :: bs => updateAssign (assignFromVars xs bs) x b

/-- Reading a variable `x` from `assignFromVars xs (xs.map e)` recovers `e x` when `xs.Nodup`. -/
theorem assignFromVars_map_eq_self {xs : List Nat} (hnd : xs.Nodup) (e : QAssign)
    {x : Nat} (hx : x ∈ xs) : assignFromVars xs (xs.map e) x = e x := by
  induction xs with
  | nil => cases hx
  | cons w ws ih =>
      obtain ⟨hw_nin, hws_nd⟩ := List.nodup_cons.mp hnd
      dsimp only [List.map, assignFromVars]
      by_cases hxw : x = w
      · subst hxw; exact updateAssign_self _ _ _
      · rw [updateAssign_ne _ hxw]
        exact ih hws_nd ((List.mem_cons.mp hx).resolve_left hxw)

/-- Reading `assignFromVars xs bs` on `xs` recovers `bs` whenever `xs.Nodup` and `bs.length = xs.length`. -/
theorem map_assignFromVars_eq {xs : List Nat} (hnd : xs.Nodup) :
    ∀ {bs : List Bool}, bs.length = xs.length → xs.map (assignFromVars xs bs) = bs := by
  induction xs with
  | nil =>
      intro bs hlen
      cases bs with
      | nil => rfl
      | cons _ _ => simp at hlen
  | cons w ws ih =>
      obtain ⟨hw_nin, hws_nd⟩ := List.nodup_cons.mp hnd
      intro bs hlen
      cases bs with
      | nil => simp at hlen
      | cons b rest =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          simp only [List.map_cons, assignFromVars, updateAssign_self]
          congr 1
          have hcongr : ws.map (updateAssign (assignFromVars ws rest) w b) =
              ws.map (assignFromVars ws rest) := by
            refine List.map_congr_left fun z hz => ?_
            exact updateAssign_ne _ (fun (h : z = w) => hw_nin (h ▸ hz)) b
          rw [hcongr, ih hws_nd hlen]

/-- Complete finite list of canonical existential assignments covering all plays on `existVars Φ.qprefix`. -/
def allExistAssigns (Φ : PCNF) : List QAssign :=
  (wordsOfLen (existVars Φ.qprefix).length).map (assignFromVars (existVars Φ.qprefix))

/-- `allExistAssigns Φ` is always nonempty (`length = 2 ^ (existVars Φ.qprefix).length ≥ 1`). -/
theorem allExistAssigns_nonempty (Φ : PCNF) : allExistAssigns Φ ≠ [] := by
  intro hnil
  have hlen : (allExistAssigns Φ).length = 2 ^ (existVars Φ.qprefix).length := by
    simp only [allExistAssigns, List.length_map, wordsOfLen_length]
  rw [hnil, List.length_nil] at hlen
  have hpos : 0 < 2 ^ (existVars Φ.qprefix).length := Nat.two_pow_pos _
  omega

/-- Every `e : QAssign` agrees on all existential variables of `Φ` with some `e' ∈ allExistAssigns Φ`. -/
theorem exists_mem_allExistAssigns_agree (Φ : PCNF) (e : QAssign) :
    ∃ e' ∈ allExistAssigns Φ,
      ∀ x : Nat, quantOf Φ.qprefix x = some .exist → e' x = e x := by
  let w : List Bool := (existVars Φ.qprefix).map e
  have hw_mem : w ∈ wordsOfLen (existVars Φ.qprefix).length :=
    (mem_wordsOfLen_iff _ w).mpr (List.length_map _)
  refine ⟨assignFromVars (existVars Φ.qprefix) w,
    List.mem_map_of_mem hw_mem, fun x hqx => ?_⟩
  exact assignFromVars_map_eq_self (existVars_nodup Φ.wf_prefix) e
    ((mem_existVars_iff Φ.wf_prefix).mpr hqx)

/-- Response vector emitted by universal strategy `S` on variable block `U` under play `e`. -/
def strategyBlockResponse {Φ : PCNF} (S : UnivStrategy Φ) (U : List Nat) (e : QAssign) : List Bool :=
  U.map fun u => S.resp u e

/-- Deduplicated finite list of all distinct `U`-response vectors emitted by `S`. -/
def strategyBlockResponses (Φ : PCNF) (S : UnivStrategy Φ) (U : List Nat) : List (List Bool) :=
  dedupList ((allExistAssigns Φ).map (strategyBlockResponse S U))

/-- Exact cardinality `|range(S|_U)|` of distinct `U`-response vectors emitted by `S`. -/
def strategyBlockCost (Φ : PCNF) (S : UnivStrategy Φ) (U : List Nat) : Nat :=
  (strategyBlockResponses Φ S U).length

/-- Beyersdorff–Blinkhorn–Hinde strategy cost `max_{U ∈ univBlocks Φ.qprefix} |range(S|_U)|`. -/
def strategyCost (Φ : PCNF) (S : UnivStrategy Φ) : Nat :=
  maxNatList ((univBlocks Φ.qprefix).map (strategyBlockCost Φ S))

/-- Total response cardinality `|range(S|_{univVars Φ.qprefix})|` across all universal blocks jointly. -/
def strategyTotalCost (Φ : PCNF) (S : UnivStrategy Φ) : Nat :=
  strategyBlockCost Φ S (univVars Φ.qprefix)

/-- Exact membership characterization of `strategyBlockResponses Φ S U` over all `e : QAssign`. -/
theorem mem_strategyBlockResponses_iff {Φ : PCNF} (S : UnivStrategy Φ) {U : List Nat}
    (hU : ∀ u ∈ U, quantOf Φ.qprefix u = some .univ) (v : List Bool) :
    v ∈ strategyBlockResponses Φ S U ↔ ∃ e : QAssign, strategyBlockResponse S U e = v := by
  dsimp only [strategyBlockResponses]
  rw [mem_dedupList_iff, List.mem_map]
  constructor
  · rintro ⟨e, _, rfl⟩; exact ⟨e, rfl⟩
  · rintro ⟨e, rfl⟩
    obtain ⟨e', he'_mem, he'_ag⟩ := exists_mem_allExistAssigns_agree Φ e
    refine ⟨e', he'_mem, ?_⟩
    dsimp only [strategyBlockResponse]
    refine List.map_congr_left fun u hu => ?_
    exact S.respects_prefix u (hU u hu) e' e (fun x hqx _ => he'_ag x hqx)

/-- `strategyBlockResponses Φ S U` is duplicate-free. -/
theorem strategyBlockResponses_nodup (Φ : PCNF) (S : UnivStrategy Φ) (U : List Nat) :
    (strategyBlockResponses Φ S U).Nodup :=
  dedupList_nodup _

/-- Upper bound on `strategyBlockCost Φ S U` from any finite cover of `S`'s `U`-responses. -/
theorem strategyBlockCost_le_of_cover {Φ : PCNF} (S : UnivStrategy Φ) {U : List Nat}
    (hU : ∀ u ∈ U, quantOf Φ.qprefix u = some .univ) {cover : List (List Bool)}
    (hcov : ∀ e : QAssign, strategyBlockResponse S U e ∈ cover) :
    strategyBlockCost Φ S U ≤ cover.length := by
  refine nodup_length_le_of_subset _ cover (strategyBlockResponses_nodup Φ S U) fun v hv => ?_
  obtain ⟨e, rfl⟩ := (mem_strategyBlockResponses_iff S hU v).mp hv
  exact hcov e

/-- Lower bound on `strategyBlockCost Φ S U` from any list of plays producing distinct `U`-responses. -/
theorem strategyBlockCost_ge_of_distinct {Φ : PCNF} (S : UnivStrategy Φ) {U : List Nat}
    (hU : ∀ u ∈ U, quantOf Φ.qprefix u = some .univ) {inputs : List QAssign}
    (hdist : ∀ i j : Fin inputs.length, i ≠ j →
      strategyBlockResponse S U (inputs[i.val]'i.isLt) ≠
        strategyBlockResponse S U (inputs[j.val]'j.isLt)) :
    inputs.length ≤ strategyBlockCost Φ S U := by
  let outs := inputs.map (strategyBlockResponse S U)
  have hnd : outs.Nodup := by
    rw [List.nodup_iff_injective_getElem]
    intro i j hij
    have hi : i.val < inputs.length := by simpa [outs] using i.isLt
    have hj : j.val < inputs.length := by simpa [outs] using j.isLt
    by_contra hne
    have hfin_ne : (⟨i.val, hi⟩ : Fin inputs.length) ≠ ⟨j.val, hj⟩ :=
      fun heq => hne (Fin.ext (by simpa using congrArg Fin.val heq))
    have heq : strategyBlockResponse S U (inputs[i.val]'hi) =
        strategyBlockResponse S U (inputs[j.val]'hj) := by
      simpa [outs] using hij
    exact hdist ⟨i.val, hi⟩ ⟨j.val, hj⟩ hfin_ne heq
  have hsub : ∀ v ∈ outs, v ∈ strategyBlockResponses Φ S U := by
    intro v hv
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hv
    exact (mem_strategyBlockResponses_iff S hU _).mpr ⟨e, rfl⟩
  have hle := nodup_length_le_of_subset outs (strategyBlockResponses Φ S U) hnd hsub
  simpa only [strategyBlockCost, outs, List.length_map] using hle

/-- Every strategy emits at most `2 ^ U.length` distinct Boolean vectors on block `U`. -/
theorem strategyBlockCost_le_two_pow (Φ : PCNF) (S : UnivStrategy Φ) (U : List Nat) :
    strategyBlockCost Φ S U ≤ 2 ^ U.length := by
  have hsub : ∀ v ∈ (allExistAssigns Φ).map (strategyBlockResponse S U), v ∈ wordsOfLen U.length := by
    intro v hv
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hv
    exact (mem_wordsOfLen_iff U.length _).mpr (List.length_map _)
  have hle := dedupList_length_le_of_subset hsub
  simpa only [strategyBlockCost, strategyBlockResponses, wordsOfLen_length] using hle

/-- `strategyBlockCost Φ S U` is always at least `1` (since existential play space is nonempty). -/
theorem one_le_strategyBlockCost (Φ : PCNF) (S : UnivStrategy Φ) (U : List Nat) :
    1 ≤ strategyBlockCost Φ S U := by
  have hne := allExistAssigns_nonempty Φ
  cases hall : allExistAssigns Φ with
  | nil => exact False.elim (hne hall)
  | cons e0 rest =>
      have hm : strategyBlockResponse S U e0 ∈ strategyBlockResponses Φ S U := by
        dsimp only [strategyBlockResponses]
        rw [mem_dedupList_iff, hall]
        exact List.mem_cons_self
      exact List.length_pos_of_mem hm

/-- `strategyBlockCost` for any universal block `U ∈ univBlocks Φ.qprefix` is bounded by `strategyCost`. -/
theorem strategyBlockCost_le_strategyCost {Φ : PCNF} (S : UnivStrategy Φ) {U : List Nat}
    (hU : U ∈ univBlocks Φ.qprefix) : strategyBlockCost Φ S U ≤ strategyCost Φ S :=
  le_maxNatList_of_mem (List.mem_map_of_mem hU)

/-- Uniform upper bound across all universal blocks bounds `strategyCost Φ S`. -/
theorem strategyCost_le_of_all_blocks {Φ : PCNF} (S : UnivStrategy Φ) {B : Nat}
    (h : ∀ U ∈ univBlocks Φ.qprefix, strategyBlockCost Φ S U ≤ B) :
    strategyCost Φ S ≤ B := by
  refine maxNatList_le_of_forall fun c hc => ?_
  obtain ⟨U, hU, rfl⟩ := List.mem_map.mp hc
  exact h U hU

/-- Projecting from a list `V` onto a subset `U` cannot increase `strategyBlockCost`. -/
theorem strategyBlockCost_le_of_subset {Φ : PCNF} (S : UnivStrategy Φ) {U V : List Nat}
    (hsub : ∀ u ∈ U, u ∈ V) :
    strategyBlockCost Φ S U ≤ strategyBlockCost Φ S V := by
  let idxOf (u : Nat) : Nat := ((List.range V.length).find? (fun i => V.getD i 0 == u)).getD 0
  let proj (vec : List Bool) : List Bool := U.map fun u => vec.getD (idxOf u) false
  have hproj_eq : ∀ e : QAssign, proj (strategyBlockResponse S V e) = strategyBlockResponse S U e := by
    intro e
    dsimp only [proj, strategyBlockResponse]
    refine List.map_congr_left fun u hu => ?_
    have huV : u ∈ V := hsub u hu
    obtain ⟨i₀, hi₀, hi₀_eq⟩ := List.mem_iff_getElem.mp huV
    rcases hf : (List.range V.length).find? (fun i => V.getD i 0 == u) with _ | iFound
    · exfalso
      refine (List.find?_eq_none.mp hf) i₀ (List.mem_range.mpr hi₀) ?_
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₀, Option.getD_some,
        hi₀_eq, beq_self_eq_true]
    · have hiF_lt : iFound < V.length := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      have hiF_ok := List.find?_some (p := fun i => V.getD i 0 == u) hf
      have hiF_eq : V[iFound]'hiF_lt = u := by
        simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiF_lt,
          Option.getD_some, beq_iff_eq] using hiF_ok
      have hidx : idxOf u = iFound := by dsimp only [idxOf]; rw [hf]; rfl
      rw [hidx]
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hiF_lt,
        Option.map_some, Option.getD_some, hiF_eq]
  have hmap_eq : (allExistAssigns Φ).map (strategyBlockResponse S U) =
      ((allExistAssigns Φ).map (strategyBlockResponse S V)).map proj := by
    rw [List.map_map]
    refine List.map_congr_left fun e _ => (hproj_eq e).symm
  dsimp only [strategyBlockCost, strategyBlockResponses]
  rw [hmap_eq]
  exact dedupList_map_length_le proj _

/-- Every universal block cost, and hence `strategyCost Φ S`, is bounded by `strategyTotalCost Φ S`. -/
theorem strategyCost_le_strategyTotalCost (Φ : PCNF) (S : UnivStrategy Φ) :
    strategyCost Φ S ≤ strategyTotalCost Φ S := by
  refine strategyCost_le_of_all_blocks S fun U hU => ?_
  refine strategyBlockCost_le_of_subset S fun u hu => ?_
  exact (mem_univVars_iff Φ.wf_prefix).mpr (mem_univBlocks_quantOf Φ.wf_prefix hU hu)

/-- Extensional invariance of `strategyBlockCost`, `strategyCost`, and `strategyTotalCost`. -/
theorem strategyCost_congr {Φ : PCNF} {S₁ S₂ : UnivStrategy Φ}
    (hag : ∀ u, quantOf Φ.qprefix u = some .univ → ∀ e, S₁.resp u e = S₂.resp u e) :
    (∀ U, (∀ u ∈ U, quantOf Φ.qprefix u = some .univ) →
      strategyBlockCost Φ S₁ U = strategyBlockCost Φ S₂ U) ∧
    strategyCost Φ S₁ = strategyCost Φ S₂ ∧
    strategyTotalCost Φ S₁ = strategyTotalCost Φ S₂ := by
  have hblk : ∀ U, (∀ u ∈ U, quantOf Φ.qprefix u = some .univ) →
      strategyBlockCost Φ S₁ U = strategyBlockCost Φ S₂ U := by
    intro U hU
    dsimp only [strategyBlockCost, strategyBlockResponses]
    congr 2
    refine List.map_congr_left fun e _ => ?_
    dsimp only [strategyBlockResponse]
    exact List.map_congr_left fun u hu => hag u (hU u hu) e
  have hcost : strategyCost Φ S₁ = strategyCost Φ S₂ := by
    dsimp only [strategyCost]
    congr 1
    exact List.map_congr_left fun U hU => hblk U (fun u hu => mem_univBlocks_quantOf Φ.wf_prefix hU hu)
  have htot : strategyTotalCost Φ S₁ = strategyTotalCost Φ S₂ :=
    hblk (univVars Φ.qprefix) (fun u hu => (mem_univVars_iff Φ.wf_prefix).mp hu)
  exact ⟨hblk, hcost, htot⟩

/-! ## Section 4: Choice-Free Computable Universal Strategy Enumeration & `qbfCost Φ` -/

/-- Decidable check whether `S : UnivStrategy Φ` falsifies `Φ` on every canonical existential play. -/
def isWinningStrategyBool (Φ : PCNF) (S : UnivStrategy Φ) : Bool :=
  (allExistAssigns Φ).all fun e => !evalMatrix Φ.matrix (S.playAssign e)

/-- `isWinningStrategyBool Φ S = true` iff `S.falsifies`. -/
theorem isWinningStrategyBool_eq_true_iff (Φ : PCNF) (S : UnivStrategy Φ) :
    isWinningStrategyBool Φ S = true ↔ S.falsifies := by
  simp only [isWinningStrategyBool, List.all_eq_true, Bool.not_eq_true', UnivStrategy.falsifies]
  constructor
  · intro hall e
    obtain ⟨e', he'_mem, he'_ag⟩ := exists_mem_allExistAssigns_agree Φ e
    have hplay : ∀ c ∈ Φ.matrix, ∀ l ∈ c, S.playAssign e l.var = S.playAssign e' l.var := by
      intro c hc l hl
      have hv_mem := Φ.wf_matrix c hc l hl
      dsimp only [UnivStrategy.playAssign]
      cases hq : quantOf Φ.qprefix l.var with
      | none => exact False.elim ((quantOf_eq_none_iff_not_mem.mp hq) hv_mem)
      | some q =>
          cases q with
          | exist =>
              simp only [show (some Quant.exist == some Quant.univ) = false from rfl,
                Bool.false_eq_true, ↓reduceIte]
              exact (he'_ag l.var hq).symm
          | univ =>
              simp only [beq_self_eq_true, ↓reduceIte]
              exact S.respects_prefix l.var hq e e' (fun x hqx _ => (he'_ag x hqx).symm)
    rw [evalMatrix_congr hplay]
    exact hall e' he'_mem
  · intro hf e _
    exact hf e

/-- Look up the truth table for universal variable `u` in an association list. -/
def lookupStrategyTable (tbl : List (Nat × List Bool)) (u : Nat) : List Bool :=
  ((tbl.find? fun p => p.1 == u).map Prod.snd).getD []

/-- Convert a finite causal truth-table association list into a `UnivStrategy Φ`. -/
def tableToUnivStrategy (Φ : PCNF) (tbl : List (Nat × List Bool)) : UnivStrategy Φ where
  resp u e := (lookupStrategyTable tbl u).getD (bitsToNat ((precExistVars Φ.qprefix u).map e)) false
  respects_prefix u _ a₁ a₂ hag := by
    have hmap : (precExistVars Φ.qprefix u).map a₁ = (precExistVars Φ.qprefix u).map a₂ := by
      refine List.map_congr_left fun x hx => ?_
      obtain ⟨hqx, hlt⟩ := (mem_precExistVars_iff Φ.wf_prefix).mp hx
      exact hag x hqx hlt
    rw [hmap]

/-- Recursively enumerate all causal truth-table assignments for universal variables `us`. -/
def allStrategyTablesAux (P : Prefix) : List Nat → List (List (Nat × List Bool))
  | [] => [[]]
  | u :: us =>
      (wordsOfLen (2 ^ (precExistVars P u).length)).flatMap fun tab =>
        (allStrategyTablesAux P us).map fun rest => (u, tab) :: rest

/-- Build the canonical truth table encoding `S : UnivStrategy Φ` on universal variables `us`. -/
def strategyToTable (Φ : PCNF) (S : UnivStrategy Φ) : List Nat → List (Nat × List Bool)
  | [] => []
  | u :: us =>
      let pVars := precExistVars Φ.qprefix u
      let tab := (List.range (2 ^ pVars.length)).map fun idx =>
        S.resp u (assignFromVars pVars (natToBits pVars.length idx))
      (u, tab) :: strategyToTable Φ S us

private theorem strategyToTable_mem_allStrategyTablesAux (Φ : PCNF) (S : UnivStrategy Φ)
    (us : List Nat) :
    strategyToTable Φ S us ∈ allStrategyTablesAux Φ.qprefix us := by
  induction us with
  | nil => exact List.mem_singleton.mpr rfl
  | cons u us ih =>
      dsimp only [strategyToTable, allStrategyTablesAux]
      refine List.mem_flatMap.mpr ⟨_, ?_, List.mem_map_of_mem ih⟩
      exact (mem_wordsOfLen_iff _ _).mpr (by simp)

private theorem lookupStrategyTable_strategyToTable {Φ : PCNF} (S : UnivStrategy Φ)
    {us : List Nat} {u : Nat} (hu : u ∈ us) :
    lookupStrategyTable (strategyToTable Φ S us) u =
      (List.range (2 ^ (precExistVars Φ.qprefix u).length)).map fun idx =>
        S.resp u (assignFromVars (precExistVars Φ.qprefix u)
          (natToBits (precExistVars Φ.qprefix u).length idx)) := by
  induction us with
  | nil => cases hu
  | cons w ws ih =>
      dsimp only [strategyToTable, lookupStrategyTable, List.find?]
      by_cases hwu : w = u
      · subst hwu; simp only [beq_self_eq_true, Option.map_some, Option.getD_some]
      · simp only [beq_false_of_ne hwu]
        exact ih ((List.mem_cons.mp hu).resolve_left (Ne.symm hwu))

/-- Every `S : UnivStrategy Φ` agrees on all universal variables with `tableToUnivStrategy Φ tbl`
for its canonical table `tbl = strategyToTable Φ S (univVars Φ.qprefix)`. -/
theorem tableToUnivStrategy_strategyToTable_eq {Φ : PCNF} (S : UnivStrategy Φ) :
    let tbl := strategyToTable Φ S (univVars Φ.qprefix)
    tbl ∈ allStrategyTablesAux Φ.qprefix (univVars Φ.qprefix) ∧
    ∀ u : Nat, quantOf Φ.qprefix u = some .univ → ∀ e : QAssign,
      (tableToUnivStrategy Φ tbl).resp u e = S.resp u e := by
  refine ⟨strategyToTable_mem_allStrategyTablesAux Φ S (univVars Φ.qprefix), fun u hu e => ?_⟩
  have hu_mem : u ∈ univVars Φ.qprefix := (mem_univVars_iff Φ.wf_prefix).mpr hu
  dsimp only [tableToUnivStrategy]
  rw [lookupStrategyTable_strategyToTable S hu_mem]
  have hidx_lt : bitsToNat ((precExistVars Φ.qprefix u).map e) <
      2 ^ (precExistVars Φ.qprefix u).length := by
    have h := bitsToNat_lt ((precExistVars Φ.qprefix u).map e)
    simpa only [List.length_map] using h
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hidx_lt]
  dsimp only [Option.map_some, Option.getD_some]
  have hbits : natToBits (precExistVars Φ.qprefix u).length
      (bitsToNat ((precExistVars Φ.qprefix u).map e)) = (precExistVars Φ.qprefix u).map e := by
    have h := natToBits_bitsToNat ((precExistVars Φ.qprefix u).map e)
    simpa only [List.length_map] using h
  rw [hbits]
  refine S.respects_prefix u hu _ e fun x hqx hlt => ?_
  have hx_mem : x ∈ precExistVars Φ.qprefix u := (mem_precExistVars_iff Φ.wf_prefix).mpr ⟨hqx, hlt⟩
  exact assignFromVars_map_eq_self (precExistVars_nodup Φ.wf_prefix u) e hx_mem

/-- Finite computable enumeration of all canonical winning universal strategies of `Φ`. -/
def allWinningStrategies (Φ : PCNF) : List (UnivStrategy Φ) :=
  ((allStrategyTablesAux Φ.qprefix (univVars Φ.qprefix)).map (tableToUnivStrategy Φ)).filter
    (isWinningStrategyBool Φ)

/-- Every strategy in `allWinningStrategies Φ` is winning (`S.falsifies`). -/
theorem falsifies_of_mem_allWinningStrategies {Φ : PCNF} {S : UnivStrategy Φ}
    (hS : S ∈ allWinningStrategies Φ) : S.falsifies :=
  (isWinningStrategyBool_eq_true_iff Φ S).mp (List.mem_filter.mp hS).2

/-- Every winning `S : UnivStrategy Φ` has an extensionally equal copy in `allWinningStrategies Φ`. -/
theorem exists_mem_allWinningStrategies_congr {Φ : PCNF} {S : UnivStrategy Φ} (hS : S.falsifies) :
    ∃ S' ∈ allWinningStrategies Φ,
      ∀ u : Nat, quantOf Φ.qprefix u = some .univ → ∀ e : QAssign, S'.resp u e = S.resp u e := by
  obtain ⟨htbl_mem, hag⟩ := tableToUnivStrategy_strategyToTable_eq S
  let S' := tableToUnivStrategy Φ (strategyToTable Φ S (univVars Φ.qprefix))
  have hS'_fal : S'.falsifies := by
    intro e
    have hplay : ∀ c ∈ Φ.matrix, ∀ l ∈ c, S'.playAssign e l.var = S.playAssign e l.var := by
      intro c hc l hl
      dsimp only [UnivStrategy.playAssign]
      cases hq : quantOf Φ.qprefix l.var with
      | none => exact False.elim ((quantOf_eq_none_iff_not_mem.mp hq) (Φ.wf_matrix c hc l hl))
      | some q =>
          cases q with
          | exist => rfl
          | univ => simp only [beq_self_eq_true, ↓reduceIte]; exact hag l.var hq e
    rw [evalMatrix_congr hplay]
    exact hS e
  refine ⟨S', List.mem_filter.mpr ⟨List.mem_map_of_mem htbl_mem,
    (isWinningStrategyBool_eq_true_iff Φ S').mpr hS'_fal⟩, hag⟩

/-- `allWinningStrategies Φ` is nonempty iff `evalPCNF Φ = false`. -/
theorem allWinningStrategies_nonempty_iff (Φ : PCNF) :
    allWinningStrategies Φ ≠ [] ↔ evalPCNF Φ = false := by
  rw [evalPCNF_eq_false_iff_exists_strategy]
  constructor
  · intro hne
    cases hall : allWinningStrategies Φ with
    | nil => exact False.elim (hne hall)
    | cons S rest =>
        exact ⟨S, falsifies_of_mem_allWinningStrategies (hall ▸ List.mem_cons_self)⟩
  · rintro ⟨S, hS⟩
    obtain ⟨S', hS'_mem, _⟩ := exists_mem_allWinningStrategies_congr hS
    exact List.ne_nil_of_mem hS'_mem

/-- **Beyersdorff–Blinkhorn–Hinde Universal Winning-Strategy Cost (`qbfCost Φ`):**
Minimum over all winning universal countermodel strategies `S` of `strategyCost Φ S`
(`max_{U ∈ univBlocks Φ.qprefix} |range(S|_U)|`), returning `0` if `Φ` is true. -/
def qbfCost (Φ : PCNF) : Nat :=
  minOverList (strategyCost Φ) (allWinningStrategies Φ)

/-- Minimum over all winning universal countermodel strategies `S` of `strategyBlockCost Φ S U`. -/
def qbfBlockCost (Φ : PCNF) (U : List Nat) : Nat :=
  minOverList (fun S => strategyBlockCost Φ S U) (allWinningStrategies Φ)

/-- Minimum over all winning universal countermodel strategies `S` of `strategyTotalCost Φ S`. -/
def qbfTotalCost (Φ : PCNF) : Nat :=
  minOverList (strategyTotalCost Φ) (allWinningStrategies Φ)

/-! ## Section 5: Fundamental Properties of `qbfCost` & Semantic Capacity Principle -/

/-- For every winning strategy `S`, `qbfCost Φ ≤ strategyCost Φ S`. -/
theorem qbfCost_le_strategyCost_of_winning {Φ : PCNF} {S : UnivStrategy Φ} (hS : S.falsifies) :
    qbfCost Φ ≤ strategyCost Φ S := by
  obtain ⟨S', hS'_mem, hag⟩ := exists_mem_allWinningStrategies_congr hS
  rw [← (strategyCost_congr hag).2.1]
  exact minOverList_le_of_mem (strategyCost Φ) hS'_mem

/-- For every winning strategy `S` and universal block `U`, `qbfBlockCost Φ U ≤ strategyBlockCost Φ S U`. -/
theorem qbfBlockCost_le_of_winning {Φ : PCNF} {S : UnivStrategy Φ} (hS : S.falsifies)
    {U : List Nat} (hU : ∀ u ∈ U, quantOf Φ.qprefix u = some .univ) :
    qbfBlockCost Φ U ≤ strategyBlockCost Φ S U := by
  obtain ⟨S', hS'_mem, hag⟩ := exists_mem_allWinningStrategies_congr hS
  rw [← (strategyCost_congr hag).1 U hU]
  exact minOverList_le_of_mem (fun T => strategyBlockCost Φ T U) hS'_mem

/-- For every winning strategy `S`, `qbfTotalCost Φ ≤ strategyTotalCost Φ S`. -/
theorem qbfTotalCost_le_of_winning {Φ : PCNF} {S : UnivStrategy Φ} (hS : S.falsifies) :
    qbfTotalCost Φ ≤ strategyTotalCost Φ S := by
  obtain ⟨S', hS'_mem, hag⟩ := exists_mem_allWinningStrategies_congr hS
  rw [← (strategyCost_congr hag).2.2]
  exact minOverList_le_of_mem (strategyTotalCost Φ) hS'_mem

/-- Every false `PCNF` attains `qbfCost Φ` at some explicit winning `UnivStrategy Φ`. -/
theorem exists_min_cost_winning_strategy {Φ : PCNF} (hf : evalPCNF Φ = false) :
    ∃ S : UnivStrategy Φ, S.falsifies ∧ strategyCost Φ S = qbfCost Φ := by
  have hne := (allWinningStrategies_nonempty_iff Φ).mpr hf
  obtain ⟨S, hS_mem, hS_eq⟩ := exists_mem_minOverList_eq (strategyCost Φ) hne
  exact ⟨S, falsifies_of_mem_allWinningStrategies hS_mem, hS_eq⟩

/-- Every false `PCNF` attains `qbfTotalCost Φ` at some explicit winning `UnivStrategy Φ`. -/
theorem exists_min_totalCost_winning_strategy {Φ : PCNF} (hf : evalPCNF Φ = false) :
    ∃ S : UnivStrategy Φ, S.falsifies ∧ strategyTotalCost Φ S = qbfTotalCost Φ := by
  have hne := (allWinningStrategies_nonempty_iff Φ).mpr hf
  obtain ⟨S, hS_mem, hS_eq⟩ := exists_mem_minOverList_eq (strategyTotalCost Φ) hne
  exact ⟨S, falsifies_of_mem_allWinningStrategies hS_mem, hS_eq⟩

/-- Exact lower-bound characterization of `qbfCost Φ` for false QBFs. -/
theorem qbfCost_ge_iff {Φ : PCNF} (hf : evalPCNF Φ = false) (c : Nat) :
    c ≤ qbfCost Φ ↔ ∀ S : UnivStrategy Φ, S.falsifies → c ≤ strategyCost Φ S := by
  constructor
  · intro hle S hS
    exact Nat.le_trans hle (qbfCost_le_strategyCost_of_winning hS)
  · intro hall
    obtain ⟨S, hS, hEq⟩ := exists_min_cost_winning_strategy hf
    exact hEq ▸ hall S hS

/-- Exact lower-bound characterization of `qbfTotalCost Φ` for false QBFs. -/
theorem qbfTotalCost_ge_iff {Φ : PCNF} (hf : evalPCNF Φ = false) (c : Nat) :
    c ≤ qbfTotalCost Φ ↔ ∀ S : UnivStrategy Φ, S.falsifies → c ≤ strategyTotalCost Φ S := by
  constructor
  · intro hle S hS
    exact Nat.le_trans hle (qbfTotalCost_le_of_winning hS)
  · intro hall
    obtain ⟨S, hS, hEq⟩ := exists_min_totalCost_winning_strategy hf
    exact hEq ▸ hall S hS

/-- For any universal block `U ∈ univBlocks Φ.qprefix`, `qbfBlockCost Φ U ≤ qbfCost Φ`. -/
theorem qbfBlockCost_le_qbfCost {Φ : PCNF} {U : List Nat} (hU : U ∈ univBlocks Φ.qprefix) :
    qbfBlockCost Φ U ≤ qbfCost Φ := by
  cases hev : evalPCNF Φ with
  | true =>
      have hnil : allWinningStrategies Φ = [] := by
        cases hall : allWinningStrategies Φ with
        | nil => rfl
        | cons S _ =>
            have hf := (allWinningStrategies_nonempty_iff Φ).mp (by rw [hall]; exact List.cons_ne_nil _ _)
            rw [hf] at hev; cases hev
      simp [qbfBlockCost, qbfCost, hnil, minOverList]
  | false =>
      obtain ⟨S, hS, hEq⟩ := exists_min_cost_winning_strategy hev
      calc
        qbfBlockCost Φ U ≤ strategyBlockCost Φ S U :=
          qbfBlockCost_le_of_winning hS (fun u hu => mem_univBlocks_quantOf Φ.wf_prefix hU hu)
        _ ≤ strategyCost Φ S := strategyBlockCost_le_strategyCost S hU
        _ = qbfCost Φ := hEq

/-- Block cost `qbfCost Φ` never exceeds joint total universal cost `qbfTotalCost Φ`. -/
theorem qbfCost_le_qbfTotalCost (Φ : PCNF) : qbfCost Φ ≤ qbfTotalCost Φ := by
  cases hev : evalPCNF Φ with
  | true =>
      have hnil : allWinningStrategies Φ = [] := by
        cases hall : allWinningStrategies Φ with
        | nil => rfl
        | cons S _ =>
            have hf := (allWinningStrategies_nonempty_iff Φ).mp (by rw [hall]; exact List.cons_ne_nil _ _)
            rw [hf] at hev; cases hev
      simp [qbfCost, qbfTotalCost, hnil, minOverList]
  | false =>
      obtain ⟨S, hS, hEq⟩ := exists_min_totalCost_winning_strategy hev
      exact Nat.le_trans (qbfCost_le_strategyCost_of_winning hS)
        (hEq ▸ strategyCost_le_strategyTotalCost Φ S)

/-- On any true `PCNF`, `qbfCost Φ = 0` and `qbfTotalCost Φ = 0`. -/
theorem qbfCost_eq_zero_of_true {Φ : PCNF} (ht : evalPCNF Φ = true) :
    qbfCost Φ = 0 ∧ qbfTotalCost Φ = 0 := by
  have hnil : allWinningStrategies Φ = [] := by
    cases hall : allWinningStrategies Φ with
    | nil => rfl
    | cons S _ =>
        have hf := (allWinningStrategies_nonempty_iff Φ).mp (by rw [hall]; exact List.cons_ne_nil _ _)
        rw [hf] at ht; cases ht
  simp [qbfCost, qbfTotalCost, hnil, minOverList]

/-- Every false `PCNF` with at least one universal block has `1 ≤ qbfCost Φ`. -/
theorem qbfCost_pos_of_false_univ {Φ : PCNF} (hf : evalPCNF Φ = false)
    (hU : univBlocks Φ.qprefix ≠ []) : 1 ≤ qbfCost Φ := by
  cases hbl : univBlocks Φ.qprefix with
  | nil => exact False.elim (hU hbl)
  | cons U rest =>
      refine (qbfCost_ge_iff hf 1).mpr fun S _ => ?_
      exact Nat.le_trans (one_le_strategyBlockCost Φ S U)
        (strategyBlockCost_le_strategyCost S (hbl ▸ List.mem_cons_self))

/-- Upper bound `qbfCost Φ ≤ 2 ^ U.length` when `Φ` has a single universal block `U`. -/
theorem qbfCost_le_two_pow_of_single_block {Φ : PCNF} {U : List Nat}
    (hU : univBlocks Φ.qprefix = [U]) : qbfCost Φ ≤ 2 ^ U.length := by
  cases hev : evalPCNF Φ with
  | true => rw [(qbfCost_eq_zero_of_true hev).1]; exact Nat.zero_le _
  | false =>
      obtain ⟨S, hS, hEq⟩ := exists_min_cost_winning_strategy hev
      rw [← hEq]
      refine strategyCost_le_of_all_blocks S fun U' hU' => ?_
      rw [hU] at hU'
      obtain rfl := List.mem_singleton.mp hU'
      exact strategyBlockCost_le_two_pow Φ S U'

/-- Upper bound `qbfTotalCost Φ ≤ 2 ^ (univVars Φ.qprefix).length`. -/
theorem qbfTotalCost_le_two_pow_univVars (Φ : PCNF) :
    qbfTotalCost Φ ≤ 2 ^ (univVars Φ.qprefix).length := by
  cases hev : evalPCNF Φ with
  | true => rw [(qbfCost_eq_zero_of_true hev).2]; exact Nat.zero_le _
  | false =>
      obtain ⟨S, hS, hEq⟩ := exists_min_totalCost_winning_strategy hev
      rw [← hEq]
      exact strategyBlockCost_le_two_pow Φ S (univVars Φ.qprefix)

/-- **Unique-Response Lower Bound for `qbfCost Φ` (`qbfCost_mono_of_unique_response`):**
If `U ∈ univBlocks Φ.qprefix` and every winning strategy `S` is uniquely forced to emit `winU e`
on `U` for each `e ∈ inputs`, with pairwise distinct forced responses across `inputs`, then
`inputs.length ≤ qbfBlockCost Φ U ≤ qbfCost Φ`. -/
theorem qbfCost_mono_of_unique_response {Φ : PCNF} (hf : evalPCNF Φ = false)
    {U : List Nat} (hU : U ∈ univBlocks Φ.qprefix)
    (inputs : List QAssign) (winU : QAssign → List Bool)
    (hforce : ∀ S : UnivStrategy Φ, S.falsifies →
      ∀ e ∈ inputs, strategyBlockResponse S U e = winU e)
    (hdist : ∀ i j : Fin inputs.length, i ≠ j →
      winU (inputs[i.val]'i.isLt) ≠ winU (inputs[j.val]'j.isLt)) :
    inputs.length ≤ qbfBlockCost Φ U ∧ inputs.length ≤ qbfCost Φ := by
  have hU_univ : ∀ u ∈ U, quantOf Φ.qprefix u = some .univ :=
    fun u hu => mem_univBlocks_quantOf Φ.wf_prefix hU hu
  have hne := (allWinningStrategies_nonempty_iff Φ).mpr hf
  have hblk : inputs.length ≤ qbfBlockCost Φ U := by
    refine le_minOverList_of_forall (fun S => strategyBlockCost Φ S U) hne fun S hS_mem => ?_
    have hS := falsifies_of_mem_allWinningStrategies hS_mem
    refine strategyBlockCost_ge_of_distinct S hU_univ fun i j hij => ?_
    rw [hforce S hS _ (List.getElem_mem i.isLt), hforce S hS _ (List.getElem_mem j.isLt)]
    exact hdist i j hij
  exact ⟨hblk, Nat.le_trans hblk (qbfBlockCost_le_qbfCost hU)⟩

/-- **Unique-Response Lower Bound for `qbfTotalCost Φ`:**
If every winning strategy `S` is uniquely forced to emit `winAll e` on `univVars Φ.qprefix` across
`inputs` with pairwise distinct forced tuples, then `inputs.length ≤ qbfTotalCost Φ`. -/
theorem qbfTotalCost_mono_of_unique_response {Φ : PCNF} (hf : evalPCNF Φ = false)
    (inputs : List QAssign) (winAll : QAssign → List Bool)
    (hforce : ∀ S : UnivStrategy Φ, S.falsifies →
      ∀ e ∈ inputs, strategyBlockResponse S (univVars Φ.qprefix) e = winAll e)
    (hdist : ∀ i j : Fin inputs.length, i ≠ j →
      winAll (inputs[i.val]'i.isLt) ≠ winAll (inputs[j.val]'j.isLt)) :
    inputs.length ≤ qbfTotalCost Φ := by
  refine (qbfTotalCost_ge_iff hf inputs.length).mpr fun S hS => ?_
  refine strategyBlockCost_ge_of_distinct S
    (fun u hu => (mem_univVars_iff Φ.wf_prefix).mp hu) fun i j hij => ?_
  rw [hforce S hS _ (List.getElem_mem i.isLt), hforce S hS _ (List.getElem_mem j.isLt)]
  exact hdist i j hij

/-- **General Semantic Capacity Principle (Beyersdorff–Blinkhorn–Hinde):**
Any winning universal strategy `S : UnivStrategy Φ` whose responses on every universal block
`U ∈ univBlocks Φ.qprefix` lie inside a finite response set of cardinality `≤ cap` certifies
`qbfCost Φ ≤ cap`. -/
theorem qbfCost_le_of_winning_block_capacity {Φ : PCNF} {S : UnivStrategy Φ} (hS : S.falsifies)
    {cap : Nat}
    (hcap : ∀ U ∈ univBlocks Φ.qprefix, ∃ cover : List (List Bool),
      cover.length ≤ cap ∧ ∀ e : QAssign, strategyBlockResponse S U e ∈ cover) :
    qbfCost Φ ≤ cap := by
  refine Nat.le_trans (qbfCost_le_strategyCost_of_winning hS) ?_
  refine strategyCost_le_of_all_blocks S fun U hU => ?_
  obtain ⟨cover, hlen, hcov⟩ := hcap U hU
  exact Nat.le_trans
    (strategyBlockCost_le_of_cover S (fun u hu => mem_univBlocks_quantOf Φ.wf_prefix hU hu) hcov)
    hlen

/-- **General Joint-Response Capacity Principle:**
Any winning universal strategy `S : UnivStrategy Φ` whose joint universal responses across all
`univVars Φ.qprefix` lie in a finite cover of length `≤ cap` certifies `qbfCost Φ ≤ qbfTotalCost Φ ≤ cap`. -/
theorem qbfTotalCost_le_of_winning_total_capacity {Φ : PCNF} {S : UnivStrategy Φ} (hS : S.falsifies)
    {cap : Nat} {cover : List (List Bool)} (hlen : cover.length ≤ cap)
    (hcov : ∀ e : QAssign, strategyBlockResponse S (univVars Φ.qprefix) e ∈ cover) :
    qbfCost Φ ≤ cap ∧ qbfTotalCost Φ ≤ cap := by
  have htot : qbfTotalCost Φ ≤ cap :=
    Nat.le_trans (qbfTotalCost_le_of_winning hS)
      (Nat.le_trans (strategyBlockCost_le_of_cover S
        (fun u hu => (mem_univVars_iff Φ.wf_prefix).mp hu) hcov) hlen)
  exact ⟨Nat.le_trans (qbfCost_le_qbfTotalCost Φ) htot, htot⟩

end PNP.QBFCostAndCapacityCore
