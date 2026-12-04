/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import PNP.Hop71PartitionRefinementCore

/-!
# Hopcroft (`1971`) Smaller-Half Worklist Algorithm Core (`Hop71SmallerHalfWorklistCore`)

This module formalizes Hopcroft's worklist partition-refinement algorithm and its full correctness
and termination proof from John Hopcroft, *An `n log n` Algorithm for Minimizing States in a Finite
Automaton*, in *Theory of Machines and Computations* (Z. Kohavi & A. Paz, eds.), Academic Press,
pp. 189–196 (1971), `doi:10.1016/b978-0-12-417750-5.50022-1`.

## Main Components

1. **Block Splitting & Partition Refinement (`smallerHalf`, `splitPieces`, `refinePartition`):**
   - Given a partition `P` and inverse image `X = δ_a⁻¹(C)`, splits every block `Y ∈ P` with
     `Y ∩ X ≠ ∅` and `Y \ X ≠ ∅` into `(Y ∩ X, Y \ X)`, proving exact refinement, pointwise
     `blockOf` characterization, stability with respect to `(C, a)`, and exact block-count increase
     `(refinePartition P X).blocks.card = P.blocks.card + (splitBlocks P X).card`.
2. **Smaller-Half Worklist Rule (`HopState`, `initState`, `updateWorklist`, `hopcroftStep`):**
   - Maintains `(P, W)` with `W ⊆ P.blocks × α`.
   - On popping `(C, a) ∈ W`, removes `(C, a)` to form `W₀ = W.erase (C, a)` and for every split
     block `Y` and every symbol `b : α`:
     - if `(Y, b) ∈ W₀`, replaces `(Y, b)` by both `(Y ∩ X, b)` and `(Y \ X, b)`;
     - otherwise, enqueues strictly `smallerHalf (Y ∩ X) (Y \ X)` paired with `b`.
3. **Three-Part Correctness Invariant & Exact Potential (`HopcroftInvariant`, `hopcroftMeasure`):**
   - Preserves `Refines (nerodePartition A) P`, `Refines P (acceptPartition A)`, worklist validity
     `W ⊆ P.blocks × α`, and the exact splitter-coverage invariant: whenever `P.Equiv q₁ q₂` yet
     `P.blockOf (A.step q₁ b) ≠ P.blockOf (A.step q₂ b)`, at least one of those two target blocks
     is queued in `W` for letter `b`.
   - Proves the exact potential identity `hopcroftMeasure (hopcroftStep A st C a) + 1 =
     hopcroftMeasure st`, guaranteeing unconditional termination for every pop order.
4. **Order-Independent Traces & Correctness (`HopRun`, `hopcroftLoop`, `hopcroftRefine`):**
   - Proves that every valid execution trace terminating with `W = ∅` — and in particular the
     functional algorithms `hopcroftLoopWith` and `hopcroftRefine` — returns the exact Nerode
     partition (`hopcroft_returns_nerode_partition`).
-/

namespace PNP.Hop71SmallerHalfWorklistCore

open PNP.Hop71PartitionRefinementCore

section Splitting

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- Selects the smaller half of two finite sets (breaking ties toward the first set). -/
def smallerHalf (Y₁ Y₂ : Finset Q) : Finset Q :=
  if Y₁.card ≤ Y₂.card then Y₁ else Y₂

omit [Fintype Q] [DecidableEq Q] in
/-- `smallerHalf Y₁ Y₂` is always either `Y₁` or `Y₂`. -/
theorem smallerHalf_eq_left_or_right (Y₁ Y₂ : Finset Q) :
    smallerHalf Y₁ Y₂ = Y₁ ∨ smallerHalf Y₁ Y₂ = Y₂ := by
  unfold smallerHalf
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

omit [Fintype Q] [DecidableEq Q] in
/-- The cardinality of `smallerHalf Y₁ Y₂` is at most `Y₁.card`. -/
theorem smallerHalf_card_le_left (Y₁ Y₂ : Finset Q) :
    (smallerHalf Y₁ Y₂).card ≤ Y₁.card := by
  unfold smallerHalf
  split_ifs with h
  · exact le_rfl
  · omega

omit [Fintype Q] [DecidableEq Q] in
/-- The cardinality of `smallerHalf Y₁ Y₂` is at most `Y₂.card`. -/
theorem smallerHalf_card_le_right (Y₁ Y₂ : Finset Q) :
    (smallerHalf Y₁ Y₂).card ≤ Y₂.card := by
  unfold smallerHalf
  split_ifs with h
  · exact h
  · exact le_rfl

omit [Fintype Q] [DecidableEq Q] in
/-- Halving bound: twice the smaller half never exceeds the sum of the two halves. -/
theorem two_mul_smallerHalf_card_le (Y₁ Y₂ : Finset Q) :
    2 * (smallerHalf Y₁ Y₂).card ≤ Y₁.card + Y₂.card := by
  have h1 := smallerHalf_card_le_left Y₁ Y₂
  have h2 := smallerHalf_card_le_right Y₁ Y₂
  omega

omit [Fintype Q] [DecidableEq Q] in
/-- If both halves are nonempty, then `smallerHalf Y₁ Y₂` is nonempty. -/
theorem smallerHalf_nonempty {Y₁ Y₂ : Finset Q} (h₁ : Y₁.Nonempty) (h₂ : Y₂.Nonempty) :
    (smallerHalf Y₁ Y₂).Nonempty := by
  unfold smallerHalf
  split_ifs
  · exact h₁
  · exact h₂

omit [Fintype Q] [DecidableEq Q] in
/-- When `Y₁.card < Y₂.card`, `smallerHalf Y₁ Y₂` strictly equals `Y₁`. -/
theorem smallerHalf_eq_left_of_lt {Y₁ Y₂ : Finset Q} (h : Y₁.card < Y₂.card) :
    smallerHalf Y₁ Y₂ = Y₁ := by
  unfold smallerHalf
  have hle : Y₁.card ≤ Y₂.card := Nat.le_of_lt h
  simp only [hle, ↓reduceIte]

omit [Fintype Q] [DecidableEq Q] in
/-- When `Y₂.card < Y₁.card`, `smallerHalf Y₁ Y₂` strictly equals `Y₂`. -/
theorem smallerHalf_eq_right_of_lt {Y₁ Y₂ : Finset Q} (h : Y₂.card < Y₁.card) :
    smallerHalf Y₁ Y₂ = Y₂ := by
  unfold smallerHalf
  have hnot : ¬ Y₁.card ≤ Y₂.card := Nat.not_le_of_gt h
  simp only [hnot, ↓reduceIte]

/-- Predicate holding when splitter preimage `X` properly splits block `Y` into two nonempty
parts `Y ∩ X` and `Y \ X`. -/
def splitsBlock (Y X : Finset Q) : Prop :=
  (Y ∩ X).Nonempty ∧ (Y \ X).Nonempty

instance decidableSplitsBlock (Y X : Finset Q) : Decidable (splitsBlock Y X) :=
  inferInstanceAs (Decidable ((Y ∩ X).Nonempty ∧ (Y \ X).Nonempty))

/-- The nonempty pieces obtained by splitting `Y` against `X`. -/
def splitPieces (Y X : Finset Q) : Finset (Finset Q) :=
  ({Y ∩ X, Y \ X} : Finset (Finset Q)).filter Finset.Nonempty

omit [Fintype Q] in
/-- `Y ∩ X` and `Y \ X` are disjoint. -/
theorem disjoint_inter_sdiff (Y X : Finset Q) : Disjoint (Y ∩ X) (Y \ X) := by
  rw [Finset.disjoint_left]
  intro q h1 h2
  exact (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2

omit [Fintype Q] in
/-- If `splitsBlock Y X`, then `Y ∩ X ≠ Y \ X`. -/
theorem inter_ne_sdiff_of_splits {Y X : Finset Q} (h : splitsBlock Y X) :
    Y ∩ X ≠ Y \ X := by
  intro heq
  obtain ⟨q, hq⟩ := h.1
  have hq2 : q ∈ Y \ X := heq ▸ hq
  exact Finset.disjoint_left.mp (disjoint_inter_sdiff Y X) hq hq2

omit [Fintype Q] in
/-- When `splitsBlock Y X`, `splitPieces Y X = {Y ∩ X, Y \ X}`. -/
theorem splitPieces_of_splits {Y X : Finset Q} (h : splitsBlock Y X) :
    splitPieces Y X = {Y ∩ X, Y \ X} := by
  ext B
  simp only [splitPieces, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · exact And.left
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, h.1⟩
    · exact ⟨Or.inr rfl, h.2⟩

omit [Fintype Q] in
/-- When `Y` is nonempty and `¬ splitsBlock Y X`, `splitPieces Y X = {Y}`. -/
theorem splitPieces_of_not_splits {Y X : Finset Q} (hY : Y.Nonempty) (h : ¬ splitsBlock Y X) :
    splitPieces Y X = {Y} := by
  unfold splitsBlock at h
  by_cases h1 : (Y ∩ X).Nonempty
  · have h2 : ¬ (Y \ X).Nonempty := fun h2 => h ⟨h1, h2⟩
    have hsdiff : Y \ X = ∅ := Finset.not_nonempty_iff_eq_empty.mp h2
    have hinter : Y ∩ X = Y := by
      ext q
      simp only [Finset.mem_inter, and_iff_left_iff_imp]
      intro hq
      by_contra hqx
      have : q ∈ Y \ X := Finset.mem_sdiff.mpr ⟨hq, hqx⟩
      rw [hsdiff] at this
      exact Finset.notMem_empty q this
    ext B
    simp only [splitPieces, hinter, hsdiff, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hBne⟩
      · rfl
      · exact absurd hBne Finset.not_nonempty_empty
    · rintro rfl
      exact ⟨Or.inl rfl, hY⟩
  · have hinter : Y ∩ X = ∅ := Finset.not_nonempty_iff_eq_empty.mp h1
    have hsdiff : Y \ X = Y := by
      ext q
      simp only [Finset.mem_sdiff, and_iff_left_iff_imp]
      intro hq hqx
      have : q ∈ Y ∩ X := Finset.mem_inter.mpr ⟨hq, hqx⟩
      rw [hinter] at this
      exact Finset.notMem_empty q this
    ext B
    simp only [splitPieces, hinter, hsdiff, Finset.mem_filter, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hBne⟩
      · exact absurd hBne Finset.not_nonempty_empty
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, hY⟩

omit [Fintype Q] in
/-- Cardinality of `splitPieces Y X` is `2` if `splitsBlock Y X` and `1` otherwise (for nonempty
`Y`). -/
theorem card_splitPieces {Y X : Finset Q} (hY : Y.Nonempty) :
    (splitPieces Y X).card = if splitsBlock Y X then 2 else 1 := by
  split_ifs with h
  · rw [splitPieces_of_splits h, Finset.card_pair (inter_ne_sdiff_of_splits h)]
  · rw [splitPieces_of_not_splits hY h, Finset.card_singleton]

omit [Fintype Q] in
/-- Every piece in `splitPieces Y X` is a subset of `Y`. -/
theorem subset_of_mem_splitPieces {Y X B : Finset Q} (hB : B ∈ splitPieces Y X) : B ⊆ Y := by
  simp only [splitPieces, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hB
  rcases hB.1 with rfl | rfl
  · exact Finset.inter_subset_left
  · exact Finset.sdiff_subset

omit [Fintype Q] in
/-- Every piece in `splitPieces Y X` is nonempty. -/
theorem nonempty_of_mem_splitPieces {Y X B : Finset Q} (hB : B ∈ splitPieces Y X) : B.Nonempty :=
  (Finset.mem_filter.mp hB).2

/-- Refines a finite partition `P` by splitting every block against `X`. -/
def refinePartition (P : FinPartition Q) (X : Finset Q) : FinPartition Q where
  blocks := P.blocks.biUnion (fun Y => splitPieces Y X)
  nonempty := by
    intro B hB
    obtain ⟨Y, _, hBY⟩ := Finset.mem_biUnion.mp hB
    exact nonempty_of_mem_splitPieces hBY
  pairwiseDisjoint := by
    intro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨Y₁, hY₁, hBY₁⟩ := Finset.mem_biUnion.mp hB₁
    obtain ⟨Y₂, hY₂, hBY₂⟩ := Finset.mem_biUnion.mp hB₂
    change Disjoint B₁ B₂
    by_cases hYeq : Y₁ = Y₂
    · subst hYeq
      simp only [splitPieces, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_singleton] at hBY₁ hBY₂
      rcases hBY₁.1 with rfl | rfl <;> rcases hBY₂.1 with rfl | rfl
      · exact absurd rfl hne
      · exact disjoint_inter_sdiff Y₁ X
      · exact (disjoint_inter_sdiff Y₁ X).symm
      · exact absurd rfl hne
    · have hdisjY : Disjoint Y₁ Y₂ := P.pairwiseDisjoint hY₁ hY₂ hYeq
      exact Disjoint.mono
        (subset_of_mem_splitPieces hBY₁) (subset_of_mem_splitPieces hBY₂) hdisjY
  covers := by
    intro q
    by_cases hqX : q ∈ X
    · refine ⟨P.blockOf q ∩ X, Finset.mem_biUnion.mpr ⟨P.blockOf q, P.blockOf_mem q, ?_⟩,
        Finset.mem_inter.mpr ⟨P.mem_blockOf_self q, hqX⟩⟩
      exact Finset.mem_filter.mpr ⟨by simp, ⟨q, Finset.mem_inter.mpr ⟨P.mem_blockOf_self q, hqX⟩⟩⟩
    · refine ⟨P.blockOf q \ X, Finset.mem_biUnion.mpr ⟨P.blockOf q, P.blockOf_mem q, ?_⟩,
        Finset.mem_sdiff.mpr ⟨P.mem_blockOf_self q, hqX⟩⟩
      exact Finset.mem_filter.mpr ⟨by simp, ⟨q, Finset.mem_sdiff.mpr ⟨P.mem_blockOf_self q, hqX⟩⟩⟩

/-- Membership characterization for `(refinePartition P X).blocks`. -/
theorem mem_refinePartition_iff (P : FinPartition Q) (X B : Finset Q) :
    B ∈ (refinePartition P X).blocks ↔ ∃ Y ∈ P.blocks, B ∈ splitPieces Y X :=
  Finset.mem_biUnion

/-- `refinePartition P X` always refines `P`. -/
theorem refinePartition_refines (P : FinPartition Q) (X : Finset Q) :
    Refines (refinePartition P X) P := by
  intro B hB
  obtain ⟨Y, hY, hBY⟩ := (mem_refinePartition_iff P X B).mp hB
  exact ⟨Y, hY, subset_of_mem_splitPieces hBY⟩

/-- Exact formula for `(refinePartition P X).blockOf q`. -/
theorem refinePartition_blockOf (P : FinPartition Q) (X : Finset Q) (q : Q) :
    (refinePartition P X).blockOf q =
      if q ∈ X then P.blockOf q ∩ X else P.blockOf q \ X := by
  split_ifs with hqX
  · apply FinPartition.blockOf_eq_of_mem
    · exact (mem_refinePartition_iff P X _).mpr ⟨P.blockOf q, P.blockOf_mem q,
        Finset.mem_filter.mpr ⟨by simp, ⟨q, Finset.mem_inter.mpr ⟨P.mem_blockOf_self q, hqX⟩⟩⟩⟩
    · exact Finset.mem_inter.mpr ⟨P.mem_blockOf_self q, hqX⟩
  · apply FinPartition.blockOf_eq_of_mem
    · exact (mem_refinePartition_iff P X _).mpr ⟨P.blockOf q, P.blockOf_mem q,
        Finset.mem_filter.mpr ⟨by simp, ⟨q, Finset.mem_sdiff.mpr ⟨P.mem_blockOf_self q, hqX⟩⟩⟩⟩
    · exact Finset.mem_sdiff.mpr ⟨P.mem_blockOf_self q, hqX⟩

/-- Two states remain equivalent in `refinePartition P X` iff they were equivalent in `P` and
agree on membership in `X`. -/
theorem refinePartition_equiv_iff (P : FinPartition Q) (X : Finset Q) (q₁ q₂ : Q) :
    (refinePartition P X).Equiv q₁ q₂ ↔ P.Equiv q₁ q₂ ∧ (q₁ ∈ X ↔ q₂ ∈ X) := by
  constructor
  · intro heq
    have hP : P.Equiv q₁ q₂ :=
      (refines_iff_equiv (refinePartition P X) P).mp (refinePartition_refines P X) q₁ q₂ heq
    have hmem : q₂ ∈ (refinePartition P X).blockOf q₁ :=
      ((refinePartition P X).mem_blockOf_iff q₁ q₂).mpr heq
    rw [refinePartition_blockOf] at hmem
    refine ⟨hP, ?_⟩
    by_cases hq₁ : q₁ ∈ X
    · simp only [hq₁, ↓reduceIte] at hmem
      exact iff_of_true hq₁ (Finset.mem_inter.mp hmem).2
    · simp only [hq₁, ↓reduceIte] at hmem
      exact iff_of_false hq₁ (Finset.mem_sdiff.mp hmem).2
  · rintro ⟨hP, hX⟩
    unfold FinPartition.Equiv
    rw [refinePartition_blockOf, refinePartition_blockOf, hP]
    by_cases hq₁ : q₁ ∈ X
    · have hq₂ : q₂ ∈ X := hX.mp hq₁
      simp only [hq₁, hq₂, ↓reduceIte]
    · have hq₂ : q₂ ∉ X := fun h => hq₁ (hX.mpr h)
      simp only [hq₁, hq₂, ↓reduceIte]

/-- Refining `P` by `preimage A a C` makes the resulting partition stable with respect to
`(C, a)`. -/
theorem refinePartition_stableWrt (A : HopDFA Q α) (P : FinPartition Q)
    (C : Finset Q) (a : α) :
    StableWrt (refinePartition P (preimage A a C)) A C a := by
  rw [stableWrt_iff_equiv]
  intro q₁ q₂ heq
  have hX := ((refinePartition_equiv_iff P (preimage A a C) q₁ q₂).mp heq).2
  simpa only [mem_preimage] using hX

/-- The subset of blocks in `P` that are properly split by `X`. -/
def splitBlocks (P : FinPartition Q) (X : Finset Q) : Finset (Finset Q) :=
  P.blocks.filter (fun Y => splitsBlock Y X)

/-- `splitPieces Y₁ X` and `splitPieces Y₂ X` are disjoint for distinct blocks `Y₁, Y₂ ∈ P`. -/
theorem disjoint_splitPieces_of_ne (P : FinPartition Q) (X : Finset Q)
    {Y₁ Y₂ : Finset Q} (hY₁ : Y₁ ∈ P.blocks) (hY₂ : Y₂ ∈ P.blocks) (hne : Y₁ ≠ Y₂) :
    Disjoint (splitPieces Y₁ X) (splitPieces Y₂ X) := by
  rw [Finset.disjoint_left]
  intro B hB₁ hB₂
  obtain ⟨q, hq⟩ := nonempty_of_mem_splitPieces hB₁
  have hq₁ : q ∈ Y₁ := subset_of_mem_splitPieces hB₁ hq
  have hq₂ : q ∈ Y₂ := subset_of_mem_splitPieces hB₂ hq
  exact hne (P.eq_of_mem_of_mem hY₁ hY₂ hq₁ hq₂)

/-- Exact block-count formula for `refinePartition P X`: each split block increases the block
count by exactly `1`. -/
theorem refinePartition_card (P : FinPartition Q) (X : Finset Q) :
    (refinePartition P X).blocks.card = P.blocks.card + (splitBlocks P X).card := by
  change (P.blocks.biUnion (fun Y => splitPieces Y X)).card = _
  rw [Finset.card_biUnion (by
    intro Y₁ hY₁ Y₂ hY₂ hne
    exact disjoint_splitPieces_of_ne P X hY₁ hY₂ hne)]
  calc ∑ Y ∈ P.blocks, (splitPieces Y X).card
      = ∑ Y ∈ P.blocks, (1 + if splitsBlock Y X then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro Y hY
        rw [card_splitPieces (P.nonempty Y hY)]
        split_ifs <;> rfl
    _ = (∑ _Y ∈ P.blocks, 1) + ∑ Y ∈ P.blocks, (if splitsBlock Y X then 1 else 0) :=
        Finset.sum_add_distrib
    _ = P.blocks.card + (splitBlocks P X).card := by
        simp [splitBlocks]

/-- If no block of `P` is split by `X`, then `refinePartition P X = P`. -/
theorem refinePartition_eq_self_of_splitBlocks_empty (P : FinPartition Q) (X : Finset Q)
    (hempty : splitBlocks P X = ∅) : refinePartition P X = P := by
  ext B
  rw [mem_refinePartition_iff]
  constructor
  · rintro ⟨Y, hY, hBY⟩
    have hnot : ¬ splitsBlock Y X := by
      intro hsp
      have hmem : Y ∈ splitBlocks P X := Finset.mem_filter.mpr ⟨hY, hsp⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty Y hmem
    rw [splitPieces_of_not_splits (P.nonempty Y hY) hnot, Finset.mem_singleton] at hBY
    exact hBY ▸ hY
  · intro hB
    have hnot : ¬ splitsBlock B X := by
      intro hsp
      have hmem : B ∈ splitBlocks P X := Finset.mem_filter.mpr ⟨hB, hsp⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty B hmem
    refine ⟨B, hB, ?_⟩
    rw [splitPieces_of_not_splits (P.nonempty B hB) hnot]
    exact Finset.mem_singleton_self B

end Splitting

section WorklistAlgorithm

variable {Q α : Type*} [Fintype Q] [DecidableEq Q] [Fintype α] [DecidableEq α]

/-- State of Hopcroft's partition-refinement worklist algorithm: current partition `P` and active
splitter worklist `W ⊆ P.blocks × α`. -/
structure HopState (Q α : Type*) [Fintype Q] [DecidableEq Q] [DecidableEq α] where
  -- Current partition of the state space `Q`.
  P : FinPartition Q
  -- Active worklist of `(block, symbol)` splitters.
  W : Finset (Finset Q × α)

/-- Initial state of Hopcroft's algorithm: `P = {F, Q \ F}`, and if both `F` and `Q \ F` are
nonempty, `W` is initialized with ONLY the smaller half paired with every alphabet symbol. -/
def initState (A : HopDFA Q α) : HopState Q α where
  P := acceptPartition A
  W :=
    if (acceptFinset A).Nonempty ∧ (rejectFinset A).Nonempty then
      Finset.univ.image (fun a : α => (smallerHalf (acceptFinset A) (rejectFinset A), a))
    else
      ∅

/-- Worklist contribution of a single block `Y ∈ P.blocks` after splitting `P` against `X`:
- If `Y` splits into `(Y ∩ X, Y \ X)`: when `(Y, b) ∈ W₀`, replace with both `(Y ∩ X, b)` and
  `(Y \ X, b)`; otherwise enqueue ONLY `(smallerHalf (Y ∩ X) (Y \ X), b)`.
- If `Y` does not split: retain `(Y, b)` iff `(Y, b) ∈ W₀`. -/
def updateBlockWorklist (W₀ : Finset (Finset Q × α)) (X Y : Finset Q) :
    Finset (Finset Q × α) :=
  Finset.univ.biUnion fun b : α =>
    if splitsBlock Y X then
      if (Y, b) ∈ W₀ then {(Y ∩ X, b), (Y \ X, b)}
      else {(smallerHalf (Y ∩ X) (Y \ X), b)}
    else
      if (Y, b) ∈ W₀ then {(Y, b)} else ∅

/-- Updates the entire worklist `W₀` across all blocks `Y ∈ P.blocks` for splitter preimage `X`. -/
def updateWorklist (P : FinPartition Q) (W₀ : Finset (Finset Q × α)) (X : Finset Q) :
    Finset (Finset Q × α) :=
  P.blocks.biUnion (updateBlockWorklist W₀ X)

/-- One step of Hopcroft's algorithm popping splitter `(C, a)` from `st.W`. -/
def hopcroftStep (A : HopDFA Q α) (st : HopState Q α) (C : Finset Q) (a : α) : HopState Q α :=
  let X := preimage A a C
  { P := refinePartition st.P X
    W := updateWorklist st.P (st.W.erase (C, a)) X }

omit [Fintype Q] in
/-- Exact membership characterization for `updateBlockWorklist W₀ X Y`. -/
theorem mem_updateBlockWorklist_iff (W₀ : Finset (Finset Q × α)) (X Y B' : Finset Q) (b : α) :
    (B', b) ∈ updateBlockWorklist W₀ X Y ↔
      (splitsBlock Y X ∧
        (((Y, b) ∈ W₀ ∧ (B' = Y ∩ X ∨ B' = Y \ X)) ∨
         ((Y, b) ∉ W₀ ∧ B' = smallerHalf (Y ∩ X) (Y \ X)))) ∨
      (¬ splitsBlock Y X ∧ (Y, b) ∈ W₀ ∧ B' = Y) := by
  unfold updateBlockWorklist
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨b', _, hb'⟩
    by_cases hsp : splitsBlock Y X
    · simp only [hsp, ↓reduceIte] at hb'
      by_cases hmem : (Y, b') ∈ W₀
      · simp only [hmem, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton,
          Prod.mk.injEq] at hb'
        rcases hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨hsp, Or.inl ⟨hmem, Or.inl rfl⟩⟩
        · exact Or.inl ⟨hsp, Or.inl ⟨hmem, Or.inr rfl⟩⟩
      · simp only [hmem, ↓reduceIte, Finset.mem_singleton, Prod.mk.injEq] at hb'
        rcases hb' with ⟨rfl, rfl⟩
        exact Or.inl ⟨hsp, Or.inr ⟨hmem, rfl⟩⟩
    · simp only [hsp, ↓reduceIte] at hb'
      by_cases hmem : (Y, b') ∈ W₀
      · simp only [hmem, ↓reduceIte, Finset.mem_singleton, Prod.mk.injEq] at hb'
        rcases hb' with ⟨rfl, rfl⟩
        exact Or.inr ⟨hsp, hmem, rfl⟩
      · simp only [hmem, ↓reduceIte] at hb'
        exact absurd hb' (Finset.notMem_empty _)
  · intro h
    refine ⟨b, Finset.mem_univ b, ?_⟩
    rcases h with ⟨hsp, ⟨hmem, rfl | rfl⟩ | ⟨hnot, rfl⟩⟩ | ⟨hnot, hmem, rfl⟩
    · simp [hsp, hmem]
    · simp [hsp, hmem]
    · simp [hsp, hnot]
    · simp [hnot, hmem]

omit [Fintype Q] in
/-- Every `(B', b) ∈ updateBlockWorklist W₀ X Y` has `B' ∈ splitPieces Y X` (for nonempty `Y`). -/
theorem mem_splitPieces_of_mem_updateBlockWorklist {W₀ : Finset (Finset Q × α)}
    {X Y B' : Finset Q} {b : α} (hY : Y.Nonempty)
    (h : (B', b) ∈ updateBlockWorklist W₀ X Y) : B' ∈ splitPieces Y X := by
  rw [mem_updateBlockWorklist_iff] at h
  rcases h with ⟨hsp, ⟨_, rfl | rfl⟩ | ⟨_, rfl⟩⟩ | ⟨hnot, _, rfl⟩
  · rw [splitPieces_of_splits hsp]; simp
  · rw [splitPieces_of_splits hsp]; simp
  · rw [splitPieces_of_splits hsp]
    rcases smallerHalf_eq_left_or_right (Y ∩ X) (Y \ X) with heq | heq <;> rw [heq] <;> simp
  · rw [splitPieces_of_not_splits hY hnot]; simp

/-- `updateBlockWorklist` outputs for distinct blocks `Y₁ ≠ Y₂` in `P` are disjoint. -/
theorem disjoint_updateBlockWorklist (P : FinPartition Q) (W₀ : Finset (Finset Q × α))
    (X : Finset Q) {Y₁ Y₂ : Finset Q} (hY₁ : Y₁ ∈ P.blocks) (hY₂ : Y₂ ∈ P.blocks)
    (hne : Y₁ ≠ Y₂) :
    Disjoint (updateBlockWorklist W₀ X Y₁) (updateBlockWorklist W₀ X Y₂) := by
  rw [Finset.disjoint_left]
  rintro ⟨B', b⟩ h1 h2
  have hp1 := mem_splitPieces_of_mem_updateBlockWorklist (P.nonempty Y₁ hY₁) h1
  have hp2 := mem_splitPieces_of_mem_updateBlockWorklist (P.nonempty Y₂ hY₂) h2
  exact Finset.disjoint_left.mp (disjoint_splitPieces_of_ne P X hY₁ hY₂ hne) hp1 hp2

omit [Fintype Q] in
/-- Exact cardinality of `updateBlockWorklist W₀ X Y`. -/
theorem card_updateBlockWorklist (W₀ : Finset (Finset Q × α)) (X Y : Finset Q) :
    (updateBlockWorklist W₀ X Y).card =
      (Finset.univ.filter (fun b : α => (Y, b) ∈ W₀)).card +
        if splitsBlock Y X then Fintype.card α else 0 := by
  unfold updateBlockWorklist
  rw [Finset.card_biUnion (by
    intro b₁ _ b₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    rintro ⟨B', b⟩ h1 h2
    have hb1 : b = b₁ := by
      by_cases hsp : splitsBlock Y X
      · by_cases hm : (Y, b₁) ∈ W₀
        · simp only [hsp, hm, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton,
            Prod.mk.injEq] at h1
          rcases h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
        · simp only [hsp, hm, ↓reduceIte, Finset.mem_singleton, Prod.mk.injEq] at h1
          exact h1.2
      · by_cases hm : (Y, b₁) ∈ W₀
        · simp only [hsp, hm, ↓reduceIte, Finset.mem_singleton, Prod.mk.injEq] at h1
          exact h1.2
        · simp only [hsp, hm, ↓reduceIte] at h1
          exact absurd h1 (Finset.notMem_empty _)
    have hb2 : b = b₂ := by
      by_cases hsp : splitsBlock Y X
      · by_cases hm : (Y, b₂) ∈ W₀
        · simp only [hsp, hm, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton,
            Prod.mk.injEq] at h2
          rcases h2 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> rfl
        · simp only [hsp, hm, ↓reduceIte, Finset.mem_singleton, Prod.mk.injEq] at h2
          exact h2.2
      · by_cases hm : (Y, b₂) ∈ W₀
        · simp only [hsp, hm, ↓reduceIte, Finset.mem_singleton, Prod.mk.injEq] at h2
          exact h2.2
        · simp only [hsp, hm, ↓reduceIte] at h2
          exact absurd h2 (Finset.notMem_empty _)
    exact hne (hb1.symm.trans hb2))]
  have hpoint : ∀ b : α,
      (if splitsBlock Y X then
        if (Y, b) ∈ W₀ then ({(Y ∩ X, b), (Y \ X, b)} : Finset (Finset Q × α))
        else {(smallerHalf (Y ∩ X) (Y \ X), b)}
      else if (Y, b) ∈ W₀ then {(Y, b)} else ∅).card =
      (if (Y, b) ∈ W₀ then 1 else 0) + (if splitsBlock Y X then 1 else 0) := by
    intro b
    by_cases hsp : splitsBlock Y X
    · by_cases hmem : (Y, b) ∈ W₀
      · simp only [hsp, hmem, ↓reduceIte]
        rw [Finset.card_pair]
        intro heq
        exact inter_ne_sdiff_of_splits hsp (Prod.mk.inj heq).1
      · simp only [hsp, hmem, ↓reduceIte, Finset.card_singleton]
    · by_cases hmem : (Y, b) ∈ W₀
      · simp only [hsp, hmem, ↓reduceIte, Finset.card_singleton]
      · simp only [hsp, hmem, ↓reduceIte, Finset.card_empty]
  calc ∑ b : α, _
      = ∑ b : α, ((if (Y, b) ∈ W₀ then 1 else 0) + (if splitsBlock Y X then 1 else 0)) :=
        Finset.sum_congr rfl (fun b _ => hpoint b)
    _ = (∑ b : α, if (Y, b) ∈ W₀ then 1 else 0) + ∑ _b : α, (if splitsBlock Y X then 1 else 0) :=
        Finset.sum_add_distrib
    _ = (Finset.univ.filter (fun b : α => (Y, b) ∈ W₀)).card +
          if splitsBlock Y X then Fintype.card α else 0 := by
        have h1 : (∑ b : α, if (Y, b) ∈ W₀ then 1 else 0) =
            (Finset.univ.filter (fun b : α => (Y, b) ∈ W₀)).card := by
          simp
        rw [h1]
        split_ifs <;> simp

/-- Exact cardinality of `updateWorklist P W₀ X` whenever every entry of `W₀` comes from `P`. -/
theorem card_updateWorklist (P : FinPartition Q) (W₀ : Finset (Finset Q × α)) (X : Finset Q)
    (hvalid : ∀ p ∈ W₀, p.1 ∈ P.blocks) :
    (updateWorklist P W₀ X).card = W₀.card + Fintype.card α * (splitBlocks P X).card := by
  unfold updateWorklist
  rw [Finset.card_biUnion (by
    intro Y₁ hY₁ Y₂ hY₂ hne
    exact disjoint_updateBlockWorklist P W₀ X hY₁ hY₂ hne)]
  have hsum_valid :
      ∑ Y ∈ P.blocks, (Finset.univ.filter (fun b : α => (Y, b) ∈ W₀)).card = W₀.card := by
    have hbi : W₀ = P.blocks.biUnion (fun Y =>
        (Finset.univ.filter (fun b : α => (Y, b) ∈ W₀)).image (fun b => (Y, b))) := by
      ext ⟨Y, b⟩
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and, Prod.mk.injEq]
      constructor
      · intro hmem
        exact ⟨Y, hvalid (Y, b) hmem, b, hmem, rfl, rfl⟩
      · rintro ⟨Y', _, b', hmem, rfl, rfl⟩
        exact hmem
    conv_rhs => rw [hbi]
    rw [Finset.card_biUnion (by
      intro Y₁ _ Y₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      rintro ⟨Y, b⟩ h1 h2
      obtain ⟨_, _, h1'⟩ := Finset.mem_image.mp h1
      obtain ⟨_, _, h2'⟩ := Finset.mem_image.mp h2
      exact hne ((Prod.mk.inj h1').1.trans (Prod.mk.inj h2').1.symm))]
    apply Finset.sum_congr rfl
    intro Y _
    symm
    apply Finset.card_image_of_injective
    intro b₁ b₂ h
    exact (Prod.mk.inj h).2
  calc ∑ Y ∈ P.blocks, (updateBlockWorklist W₀ X Y).card
      = ∑ Y ∈ P.blocks, ((Finset.univ.filter (fun b : α => (Y, b) ∈ W₀)).card +
          if splitsBlock Y X then Fintype.card α else 0) :=
        Finset.sum_congr rfl (fun Y _ => card_updateBlockWorklist W₀ X Y)
    _ = (∑ Y ∈ P.blocks, (Finset.univ.filter (fun b : α => (Y, b) ∈ W₀)).card) +
          ∑ Y ∈ P.blocks, (if splitsBlock Y X then Fintype.card α else 0) :=
        Finset.sum_add_distrib
    _ = W₀.card + Fintype.card α * (splitBlocks P X).card := by
        rw [hsum_valid, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
          nsmul_eq_mul, mul_comm]
        rfl

/-- Exact characterization of when a state `q`'s new block is queued in `updateWorklist` for `b`. -/
theorem blockOf_mem_updateWorklist_iff (P : FinPartition Q) (W₀ : Finset (Finset Q × α))
    (X : Finset Q) (q : Q) (b : α) :
    ((refinePartition P X).blockOf q, b) ∈ updateWorklist P W₀ X ↔
      (splitsBlock (P.blockOf q) X ∧
        ((P.blockOf q, b) ∈ W₀ ∨
         (refinePartition P X).blockOf q =
           smallerHalf (P.blockOf q ∩ X) (P.blockOf q \ X))) ∨
      (¬ splitsBlock (P.blockOf q) X ∧ (P.blockOf q, b) ∈ W₀) := by
  unfold updateWorklist
  rw [Finset.mem_biUnion]
  have huniq : ∀ Y ∈ P.blocks,
      ((refinePartition P X).blockOf q, b) ∈ updateBlockWorklist W₀ X Y → Y = P.blockOf q := by
    intro Y hY hmem
    have hsub : (refinePartition P X).blockOf q ⊆ Y :=
      subset_of_mem_splitPieces (mem_splitPieces_of_mem_updateBlockWorklist (P.nonempty Y hY) hmem)
    exact (P.blockOf_eq_of_mem hY (hsub ((refinePartition P X).mem_blockOf_self q))).symm
  constructor
  · rintro ⟨Y, hY, hmem⟩
    have hYeq : Y = P.blockOf q := huniq Y hY hmem
    subst hYeq
    rw [mem_updateBlockWorklist_iff] at hmem
    rcases hmem with ⟨hsp, ⟨hw, _⟩ | ⟨_, hsh⟩⟩ | ⟨hnot, hw, _⟩
    · exact Or.inl ⟨hsp, Or.inl hw⟩
    · exact Or.inl ⟨hsp, Or.inr hsh⟩
    · exact Or.inr ⟨hnot, hw⟩
  · intro h
    refine ⟨P.blockOf q, P.blockOf_mem q, ?_⟩
    rw [mem_updateBlockWorklist_iff]
    rcases h with ⟨hsp, hw | hsh⟩ | ⟨hnot, hw⟩
    · refine Or.inl ⟨hsp, Or.inl ⟨hw, ?_⟩⟩
      rw [refinePartition_blockOf]
      split_ifs
      · exact Or.inl rfl
      · exact Or.inr rfl
    · by_cases hw : (P.blockOf q, b) ∈ W₀
      · refine Or.inl ⟨hsp, Or.inl ⟨hw, ?_⟩⟩
        rw [refinePartition_blockOf]
        split_ifs
        · exact Or.inl rfl
        · exact Or.inr rfl
      · exact Or.inl ⟨hsp, Or.inr ⟨hw, hsh⟩⟩
    · refine Or.inr ⟨hnot, hw, ?_⟩
      have hpiece : (refinePartition P X).blockOf q ∈ splitPieces (P.blockOf q) X := by
        rw [refinePartition_blockOf]
        split_ifs with hqX
        · exact Finset.mem_filter.mpr ⟨by simp,
            ⟨q, Finset.mem_inter.mpr ⟨P.mem_blockOf_self q, hqX⟩⟩⟩
        · exact Finset.mem_filter.mpr ⟨by simp,
            ⟨q, Finset.mem_sdiff.mpr ⟨P.mem_blockOf_self q, hqX⟩⟩⟩
      rw [splitPieces_of_not_splits (P.blockOf_nonempty q) hnot, Finset.mem_singleton] at hpiece
      exact hpiece

/-- The exact termination potential of a Hopcroft state:
`Φ(P, W) = |W| + |α| · (|Q| - |P|)`. It decreases by strictly `1` on every valid pop! -/
def hopcroftMeasure (st : HopState Q α) : ℕ :=
  st.W.card + Fintype.card α * (Fintype.card Q - st.P.blocks.card)

/-- Exact potential decrease: every valid pop `(C, a) ∈ st.W` decreases `hopcroftMeasure` by `1`. -/
theorem hopcroftStep_measure (A : HopDFA Q α) (st : HopState Q α)
    (hvalid : ∀ p ∈ st.W, p.1 ∈ st.P.blocks) {C : Finset Q} {a : α}
    (hmem : (C, a) ∈ st.W) :
    hopcroftMeasure (hopcroftStep A st C a) + 1 = hopcroftMeasure st := by
  unfold hopcroftMeasure hopcroftStep
  dsimp only
  set X := preimage A a C
  set s := (splitBlocks st.P X).card
  have hvalid0 : ∀ p ∈ st.W.erase (C, a), p.1 ∈ st.P.blocks :=
    fun p hp => hvalid p (Finset.mem_of_mem_erase hp)
  have hWcard : (updateWorklist st.P (st.W.erase (C, a)) X).card =
      (st.W.erase (C, a)).card + Fintype.card α * s :=
    card_updateWorklist st.P (st.W.erase (C, a)) X hvalid0
  have herase : (st.W.erase (C, a)).card + 1 = st.W.card :=
    Finset.card_erase_add_one hmem
  have hPcard : (refinePartition st.P X).blocks.card = st.P.blocks.card + s :=
    refinePartition_card st.P X
  have hPle : st.P.blocks.card + s ≤ Fintype.card Q := by
    rw [← hPcard]
    exact (refinePartition st.P X).card_blocks_le
  rw [hWcard, hPcard]
  have hmul : Fintype.card α * s + Fintype.card α * (Fintype.card Q - (st.P.blocks.card + s)) =
      Fintype.card α * (Fintype.card Q - st.P.blocks.card) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  omega

/-- Lexicographic progress per step: either the number of blocks strictly increases, or the
partition stays unchanged while `|W|` decreases by `1`. -/
theorem hopcroftStep_lex_progress (A : HopDFA Q α) (st : HopState Q α)
    (hvalid : ∀ p ∈ st.W, p.1 ∈ st.P.blocks) {C : Finset Q} {a : α}
    (hmem : (C, a) ∈ st.W) :
    st.P.blocks.card < (hopcroftStep A st C a).P.blocks.card ∨
      ((hopcroftStep A st C a).P = st.P ∧ (hopcroftStep A st C a).W.card + 1 = st.W.card) := by
  set X := preimage A a C
  by_cases hsp : (splitBlocks st.P X).Nonempty
  · left
    change st.P.blocks.card < (refinePartition st.P X).blocks.card
    rw [refinePartition_card]
    have hpos : 0 < (splitBlocks st.P X).card := Finset.card_pos.mpr hsp
    omega
  · right
    have hempty : splitBlocks st.P X = ∅ := Finset.not_nonempty_iff_eq_empty.mp hsp
    have hPeq : (hopcroftStep A st C a).P = st.P :=
      refinePartition_eq_self_of_splitBlocks_empty st.P X hempty
    have hvalid0 : ∀ p ∈ st.W.erase (C, a), p.1 ∈ st.P.blocks :=
      fun p hp => hvalid p (Finset.mem_of_mem_erase hp)
    have hW : (hopcroftStep A st C a).W.card = (st.W.erase (C, a)).card := by
      change (updateWorklist st.P (st.W.erase (C, a)) X).card = _
      rw [card_updateWorklist st.P (st.W.erase (C, a)) X hvalid0, hempty, Finset.card_empty,
        mul_zero, add_zero]
    exact ⟨hPeq, hW.symm ▸ Finset.card_erase_add_one hmem⟩

/-- The initial measure `hopcroftMeasure (initState A)` is at most `|α| · |Q|`. -/
theorem hopcroftMeasure_init_le (A : HopDFA Q α) :
    hopcroftMeasure (initState A) ≤ Fintype.card α * Fintype.card Q := by
  unfold hopcroftMeasure initState
  dsimp only
  split_ifs with h
  · have hWle : (Finset.univ.image
        (fun a : α => (smallerHalf (acceptFinset A) (rejectFinset A), a))).card ≤
        Fintype.card α :=
      Finset.card_image_le.trans (by simp)
    have hPpos : 1 ≤ (acceptPartition A).blocks.card := by
      have hmem : acceptFinset A ∈ (acceptPartition A).blocks :=
        Finset.mem_filter.mpr ⟨by simp, h.1⟩
      exact Finset.card_pos.mpr ⟨acceptFinset A, hmem⟩
    have hQpos : 1 ≤ Fintype.card Q :=
      le_trans hPpos (acceptPartition A).card_blocks_le
    calc (Finset.univ.image
            (fun a : α => (smallerHalf (acceptFinset A) (rejectFinset A), a))).card +
            Fintype.card α * (Fintype.card Q - (acceptPartition A).blocks.card)
        ≤ Fintype.card α + Fintype.card α * (Fintype.card Q - 1) := by
          have hsub : Fintype.card Q - (acceptPartition A).blocks.card ≤ Fintype.card Q - 1 := by
            omega
          exact Nat.add_le_add hWle (Nat.mul_le_mul_left _ hsub)
      _ = Fintype.card α * (1 + (Fintype.card Q - 1)) := by
          rw [Nat.mul_add, mul_one]
      _ = Fintype.card α * Fintype.card Q := by
          congr 1; omega
  · simp only [Finset.card_empty, zero_add]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)

/-- **Hopcroft Loop Invariant (`HopcroftInvariant A st`):**
1. Every worklist entry `(B, a) ∈ W` references a live block `B ∈ P.blocks`;
2. `P` refines `acceptPartition A` and is refined by `nerodePartition A` (no two Nerode-equivalent
   states are ever separated);
3. Splitter-coverage invariant: whenever two `P`-equivalent states `q₁, q₂` transition under `b`
   into distinct blocks `B₁ ≠ B₂` of `P`, at least one of `(B₁, b)` or `(B₂, b)` is in `W`. -/
structure HopcroftInvariant (A : HopDFA Q α) (st : HopState Q α) : Prop where
  -- Every worklist pair `(B, a)` belongs to `st.P.blocks × α`.
  worklist_valid : ∀ p ∈ st.W, p.1 ∈ st.P.blocks
  -- Current partition refines the initial accepting/rejecting partition.
  refines_accept : Refines st.P (acceptPartition A)
  -- No two Nerode-equivalent states are ever placed in different blocks.
  nerode_refines : Refines (nerodePartition A) st.P
  -- Every pair of `P`-equivalent states split by letter `b` is covered by `W`.
  worklist_covers : ∀ (q₁ q₂ : Q) (b : α),
    st.P.Equiv q₁ q₂ →
    st.P.blockOf (A.step q₁ b) ≠ st.P.blockOf (A.step q₂ b) →
    (st.P.blockOf (A.step q₁ b), b) ∈ st.W ∨ (st.P.blockOf (A.step q₂ b), b) ∈ st.W

/-- The initial state `initState A` satisfies `HopcroftInvariant A`. -/
theorem hopcroftInvariant_init (A : HopDFA Q α) : HopcroftInvariant A (initState A) where
  worklist_valid := by
    unfold initState
    dsimp only
    split_ifs with h
    · intro p hp
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
      rcases smallerHalf_eq_left_or_right (acceptFinset A) (rejectFinset A) with hsh | hsh
      · rw [hsh]
        exact Finset.mem_filter.mpr ⟨by simp, h.1⟩
      · rw [hsh]
        exact Finset.mem_filter.mpr ⟨by simp, h.2⟩
    · intro p hp
      exact absurd hp (Finset.notMem_empty p)
  refines_accept := Refines.refl (acceptPartition A)
  nerode_refines := nerodePartition_refines_accept A
  worklist_covers := by
    intro q₁ q₂ b _ hne
    unfold initState
    dsimp only at hne ⊢
    have hF_ne : (acceptFinset A).Nonempty := by
      by_contra hF
      have hF0 : acceptFinset A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hF
      have hall : ∀ q : Q, A.accept q = false := by
        intro q
        cases hq : A.accept q with
        | false => rfl
        | true =>
            have : q ∈ acceptFinset A := (mem_acceptFinset A q).mpr hq
            rw [hF0] at this
            exact absurd this (Finset.notMem_empty q)
      have heq : (acceptPartition A).Equiv (A.step q₁ b) (A.step q₂ b) :=
        (acceptPartition_equiv_iff A _ _).mpr (by rw [hall, hall])
      exact hne heq
    have hFc_ne : (rejectFinset A).Nonempty := by
      by_contra hFc
      have hFc0 : rejectFinset A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hFc
      have hall : ∀ q : Q, A.accept q = true := by
        intro q
        cases hq : A.accept q with
        | true => rfl
        | false =>
            have : q ∈ rejectFinset A := (mem_rejectFinset A q).mpr hq
            rw [hFc0] at this
            exact absurd this (Finset.notMem_empty q)
      have heq : (acceptPartition A).Equiv (A.step q₁ b) (A.step q₂ b) :=
        (acceptPartition_equiv_iff A _ _).mpr (by rw [hall, hall])
      exact hne heq
    have hboth : (acceptFinset A).Nonempty ∧ (rejectFinset A).Nonempty := ⟨hF_ne, hFc_ne⟩
    simp only [hboth]
    have h1 := (acceptPartition A).blockOf_mem (A.step q₁ b)
    have h2 := (acceptPartition A).blockOf_mem (A.step q₂ b)
    change _ ∈ ({acceptFinset A, rejectFinset A} : Finset (Finset Q)).filter Finset.Nonempty at h1 h2
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases smallerHalf_eq_left_or_right (acceptFinset A) (rejectFinset A) with hsh | hsh
    · rw [hsh]
      rcases h1.1 with hb1 | hb1 <;> rcases h2.1 with hb2 | hb2
      · exact absurd (hb1.trans hb2.symm) hne
      · exact Or.inl (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, by rw [hb1]⟩)
      · exact Or.inr (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, by rw [hb2]⟩)
      · exact absurd (hb1.trans hb2.symm) hne
    · rw [hsh]
      rcases h1.1 with hb1 | hb1 <;> rcases h2.1 with hb2 | hb2
      · exact absurd (hb1.trans hb2.symm) hne
      · exact Or.inr (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, by rw [hb2]⟩)
      · exact Or.inl (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, by rw [hb1]⟩)
      · exact absurd (hb1.trans hb2.symm) hne

/-- Preservation of `HopcroftInvariant A` across every valid Hopcroft pop `(C, a) ∈ st.W`. -/
theorem hopcroftInvariant_step (A : HopDFA Q α) {st : HopState Q α}
    (hinv : HopcroftInvariant A st) {C : Finset Q} {a : α} (hmem : (C, a) ∈ st.W) :
    HopcroftInvariant A (hopcroftStep A st C a) := by
  set X := preimage A a C
  set W₀ := st.W.erase (C, a)
  set P' := refinePartition st.P X
  set W' := updateWorklist st.P W₀ X
  have hC_blk : C ∈ st.P.blocks := hinv.worklist_valid (C, a) hmem
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) worklist_valid
    intro p hp
    obtain ⟨B', b⟩ := p
    obtain ⟨Y, hY, hBY⟩ := Finset.mem_biUnion.mp hp
    exact (mem_refinePartition_iff st.P X B').mpr
      ⟨Y, hY, mem_splitPieces_of_mem_updateBlockWorklist (st.P.nonempty Y hY) hBY⟩
  · -- (2) refines_accept
    exact (refinePartition_refines st.P X).trans hinv.refines_accept
  · -- (3) nerode_refines
    rw [refines_iff_equiv]
    intro q₁ q₂ hner
    have hner' : nerodeEquiv A q₁ q₂ := (nerodePartition_equiv_iff A q₁ q₂).mp hner
    have hP : st.P.Equiv q₁ q₂ :=
      (refines_iff_equiv (nerodePartition A) st.P).mp hinv.nerode_refines q₁ q₂ hner
    have hstep_ner : (nerodePartition A).Equiv (A.step q₁ a) (A.step q₂ a) :=
      (nerodePartition_equiv_iff A _ _).mpr (nerodeEquiv_step hner' a)
    have hstep_P : st.P.Equiv (A.step q₁ a) (A.step q₂ a) :=
      (refines_iff_equiv (nerodePartition A) st.P).mp hinv.nerode_refines _ _ hstep_ner
    change (refinePartition st.P X).Equiv q₁ q₂
    rw [refinePartition_equiv_iff]
    refine ⟨hP, ?_⟩
    simp only [X, mem_preimage]
    constructor
    · intro h1
      have hblk : st.P.blockOf (A.step q₁ a) = C := st.P.blockOf_eq_of_mem hC_blk h1
      rw [← hblk, hstep_P]
      exact st.P.mem_blockOf_self _
    · intro h2
      have hblk : st.P.blockOf (A.step q₂ a) = C := st.P.blockOf_eq_of_mem hC_blk h2
      rw [← hblk, ← hstep_P]
      exact st.P.mem_blockOf_self _
  · -- (4) worklist_covers
    intro q₁ q₂ b hP'eq hne'
    have hPeq : st.P.Equiv q₁ q₂ :=
      (refines_iff_equiv P' st.P).mp (refinePartition_refines st.P X) q₁ q₂ hP'eq
    set s₁ := A.step q₁ b
    set s₂ := A.step q₂ b
    by_cases hsame : st.P.blockOf s₁ = st.P.blockOf s₂
    · -- Case 1: `s₁` and `s₂` were in the same block `Y`, which got split into two pieces.
      set Y := st.P.blockOf s₁
      have hXdiff : ¬ (s₁ ∈ X ↔ s₂ ∈ X) := by
        intro hiff
        exact hne' ((refinePartition_equiv_iff st.P X s₁ s₂).mpr ⟨hsame, hiff⟩)
      have hsp : splitsBlock Y X := by
        by_cases h1 : s₁ ∈ X
        · have h2 : s₂ ∉ X := fun h2 => hXdiff (iff_of_true h1 h2)
          exact ⟨⟨s₁, Finset.mem_inter.mpr ⟨st.P.mem_blockOf_self s₁, h1⟩⟩,
            ⟨s₂, Finset.mem_sdiff.mpr ⟨by rw [hsame]; exact st.P.mem_blockOf_self s₂, h2⟩⟩⟩
        · have h2 : s₂ ∈ X := by
            by_contra h2
            exact hXdiff (iff_of_false h1 h2)
          exact ⟨⟨s₂, Finset.mem_inter.mpr ⟨by rw [hsame]; exact st.P.mem_blockOf_self s₂, h2⟩⟩,
            ⟨s₁, Finset.mem_sdiff.mpr ⟨st.P.mem_blockOf_self s₁, h1⟩⟩⟩
      rcases smallerHalf_eq_left_or_right (Y ∩ X) (Y \ X) with hsh | hsh
      · by_cases h1 : s₁ ∈ X
        · left
          change (P'.blockOf s₁, b) ∈ W'
          rw [blockOf_mem_updateWorklist_iff]
          refine Or.inl ⟨hsp, Or.inr ?_⟩
          rw [refinePartition_blockOf]
          simp only [h1, ↓reduceIte]
          exact hsh.symm
        · have h2 : s₂ ∈ X := by
            by_contra h2
            exact hXdiff (iff_of_false h1 h2)
          right
          change (P'.blockOf s₂, b) ∈ W'
          rw [blockOf_mem_updateWorklist_iff, ← hsame]
          refine Or.inl ⟨hsp, Or.inr ?_⟩
          rw [refinePartition_blockOf]
          simp only [h2, ↓reduceIte, ← hsame]
          exact hsh.symm
      · by_cases h1 : s₁ ∈ X
        · have h2 : s₂ ∉ X := fun h2 => hXdiff (iff_of_true h1 h2)
          right
          change (P'.blockOf s₂, b) ∈ W'
          rw [blockOf_mem_updateWorklist_iff, ← hsame]
          refine Or.inl ⟨hsp, Or.inr ?_⟩
          rw [refinePartition_blockOf]
          simp only [h2, ↓reduceIte, ← hsame]
          exact hsh.symm
        · left
          change (P'.blockOf s₁, b) ∈ W'
          rw [blockOf_mem_updateWorklist_iff]
          refine Or.inl ⟨hsp, Or.inr ?_⟩
          rw [refinePartition_blockOf]
          simp only [h1, ↓reduceIte]
          exact hsh.symm
    · -- Case 2: `s₁` and `s₂` were already in distinct blocks `B₁ ≠ B₂` of `st.P`.
      have hcov := hinv.worklist_covers q₁ q₂ b hPeq hsame
      have h_of_W0 : ∀ s : Q, (st.P.blockOf s, b) ∈ W₀ → (P'.blockOf s, b) ∈ W' := by
        intro s hsW0
        rw [blockOf_mem_updateWorklist_iff]
        by_cases hsp : splitsBlock (st.P.blockOf s) X
        · exact Or.inl ⟨hsp, Or.inl hsW0⟩
        · exact Or.inr ⟨hsp, hsW0⟩
      have hXeq : q₁ ∈ X ↔ q₂ ∈ X :=
        ((refinePartition_equiv_iff st.P X q₁ q₂).mp hP'eq).2
      rcases hcov with h1 | h2
      · left
        apply h_of_W0 s₁
        refine Finset.mem_erase.mpr ⟨?_, h1⟩
        intro heq
        obtain ⟨hB1, hba⟩ := Prod.mk.inj heq
        subst hba
        have hq1X : q₁ ∈ X := by
          rw [mem_preimage, ← hB1]
          exact st.P.mem_blockOf_self s₁
        have hq2X : q₂ ∈ X := hXeq.mp hq1X
        have hs2C : s₂ ∈ C := (mem_preimage A b C q₂).mp hq2X
        have hB2 : st.P.blockOf s₂ = C := st.P.blockOf_eq_of_mem hC_blk hs2C
        exact hsame (hB1.trans hB2.symm)
      · right
        apply h_of_W0 s₂
        refine Finset.mem_erase.mpr ⟨?_, h2⟩
        intro heq
        obtain ⟨hB2, hba⟩ := Prod.mk.inj heq
        subst hba
        have hq2X : q₂ ∈ X := by
          rw [mem_preimage, ← hB2]
          exact st.P.mem_blockOf_self s₂
        have hq1X : q₁ ∈ X := hXeq.mpr hq2X
        have hs1C : s₁ ∈ C := (mem_preimage A b C q₁).mp hq1X
        have hB1 : st.P.blockOf s₁ = C := st.P.blockOf_eq_of_mem hC_blk hs1C
        exact hsame (hB1.trans hB2.symm)

omit [Fintype α] in
/-- When the worklist is empty, any state satisfying `HopcroftInvariant A` is stable. -/
theorem isStable_of_worklist_empty (A : HopDFA Q α) {st : HopState Q α}
    (hinv : HopcroftInvariant A st) (hempty : st.W = ∅) : IsStable st.P A := by
  rw [isStable_iff_congruence]
  intro q₁ q₂ b hPeq
  by_contra hne
  have hcov := hinv.worklist_covers q₁ q₂ b hPeq hne
  rw [hempty] at hcov
  rcases hcov with h1 | h2
  · exact Finset.notMem_empty _ h1
  · exact Finset.notMem_empty _ h2

omit [Fintype α] in
/-- When the worklist is empty, any state satisfying `HopcroftInvariant A` has `st.P =
nerodePartition A`! -/
theorem eq_nerodePartition_of_worklist_empty (A : HopDFA Q α) {st : HopState Q α}
    (hinv : HopcroftInvariant A st) (hempty : st.W = ∅) : st.P = nerodePartition A :=
  eq_nerodePartition_of_sandwiched A st.P hinv.nerode_refines hinv.refines_accept
    (isStable_of_worklist_empty A hinv hempty)

/-- Valid nondeterministic execution trace of Hopcroft's algorithm recording the exact sequence of
popped splitters `(C, a)` from `st₁` to `st₂`. -/
inductive HopRun (A : HopDFA Q α) :
    HopState Q α → HopState Q α → List (Finset Q × α) → Prop
  | nil (st : HopState Q α) : HopRun A st st []
  | cons {st st_f : HopState Q α} {C : Finset Q} {a : α} {rest : List (Finset Q × α)}
      (hmem : (C, a) ∈ st.W)
      (hrest : HopRun A (hopcroftStep A st C a) st_f rest) :
      HopRun A st st_f ((C, a) :: rest)

/-- `HopRun` preserves `HopcroftInvariant A` across an arbitrary trace. -/
theorem HopRun.invariant {A : HopDFA Q α} {st₁ st₂ : HopState Q α}
    {trace : List (Finset Q × α)} (hrun : HopRun A st₁ st₂ trace)
    (hinv : HopcroftInvariant A st₁) : HopcroftInvariant A st₂ := by
  induction hrun with
  | nil => exact hinv
  | cons hmem _ ih => exact ih (hopcroftInvariant_step A hinv hmem)

/-- `HopRun` preserves worklist validity across an arbitrary trace. -/
theorem HopRun.worklist_valid {A : HopDFA Q α} {st₁ st₂ : HopState Q α}
    {trace : List (Finset Q × α)} (hrun : HopRun A st₁ st₂ trace)
    (hvalid : ∀ p ∈ st₁.W, p.1 ∈ st₁.P.blocks) : ∀ p ∈ st₂.W, p.1 ∈ st₂.P.blocks := by
  induction hrun with
  | nil => exact hvalid
  | cons _ _ ih =>
      apply ih
      intro ⟨B', b⟩ hp
      obtain ⟨Y, hY, hBY⟩ := Finset.mem_biUnion.mp hp
      exact (mem_refinePartition_iff _ _ B').mpr
        ⟨Y, hY, mem_splitPieces_of_mem_updateBlockWorklist (FinPartition.nonempty _ Y hY) hBY⟩

/-- Every `HopRun` refines the starting partition. -/
theorem HopRun.refines {A : HopDFA Q α} {st₁ st₂ : HopState Q α}
    {trace : List (Finset Q × α)} (hrun : HopRun A st₁ st₂ trace) :
    Refines st₂.P st₁.P := by
  induction hrun with
  | nil => exact Refines.refl _
  | cons _ _ ih => exact ih.trans (refinePartition_refines _ _)

/-- Exact trace-length conservation law: `hopcroftMeasure st₂ + trace.length =
hopcroftMeasure st₁`. -/
theorem HopRun.measure_eq {A : HopDFA Q α} {st₁ st₂ : HopState Q α}
    {trace : List (Finset Q × α)} (hrun : HopRun A st₁ st₂ trace)
    (hvalid : ∀ p ∈ st₁.W, p.1 ∈ st₁.P.blocks) :
    hopcroftMeasure st₂ + trace.length = hopcroftMeasure st₁ := by
  induction hrun with
  | nil => simp
  | @cons st _ C a _ hmem _ ih =>
      have hvalid' :
          ∀ p ∈ (hopcroftStep A st C a).W, p.1 ∈ (hopcroftStep A st C a).P.blocks := by
        intro ⟨B', b⟩ hp
        obtain ⟨Y, hY, hBY⟩ := Finset.mem_biUnion.mp hp
        exact (mem_refinePartition_iff st.P _ B').mpr
          ⟨Y, hY, mem_splitPieces_of_mem_updateBlockWorklist (st.P.nonempty Y hY) hBY⟩
      have h1 := ih hvalid'
      have h2 := hopcroftStep_measure A st hvalid hmem
      simp only [List.length_cons]
      omega

/-- Every complete `HopRun` starting from `initState A` executes at most `|α| · |Q|` pops. -/
theorem HopRun.length_le {A : HopDFA Q α} {st_f : HopState Q α}
    {trace : List (Finset Q × α)} (hrun : HopRun A (initState A) st_f trace) :
    trace.length ≤ Fintype.card α * Fintype.card Q := by
  have heq := hrun.measure_eq (hopcroftInvariant_init A).worklist_valid
  have hinit := hopcroftMeasure_init_le A
  omega

/-- **Order-Independent Correctness Theorem:** Every `HopRun` from `initState A` terminating with
an empty worklist produces the exact Nerode partition `nerodePartition A`. -/
theorem HopRun.returns_nerode_partition {A : HopDFA Q α} {st_f : HopState Q α}
    {trace : List (Finset Q × α)} (hrun : HopRun A (initState A) st_f trace)
    (hempty : st_f.W = ∅) : st_f.P = nerodePartition A :=
  eq_nerodePartition_of_worklist_empty A (hrun.invariant (hopcroftInvariant_init A)) hempty

/-- Parametric deterministic worklist loop driven by any nonempty-worklist selector `pick`,
terminating unconditionally by `hopcroftMeasure st`. -/
def hopcroftLoopWith
    (pick : (W : Finset (Finset Q × α)) → W.Nonempty → {p : Finset Q × α // p ∈ W})
    (A : HopDFA Q α) (st : HopState Q α) (hvalid : ∀ p ∈ st.W, p.1 ∈ st.P.blocks) :
    HopState Q α × List (Finset Q × α) :=
  if hne : st.W.Nonempty then
    let chosen := pick st.W hne
    let st' := hopcroftStep A st chosen.1.1 chosen.1.2
    have hvalid' : ∀ p ∈ st'.W, p.1 ∈ st'.P.blocks := by
      intro ⟨B', b⟩ hp
      obtain ⟨Y, hY, hBY⟩ := Finset.mem_biUnion.mp hp
      exact (mem_refinePartition_iff st.P _ B').mpr
        ⟨Y, hY, mem_splitPieces_of_mem_updateBlockWorklist (st.P.nonempty Y hY) hBY⟩
    have _hdec : hopcroftMeasure st' < hopcroftMeasure st := by
      have h := hopcroftStep_measure A st hvalid chosen.2
      change hopcroftMeasure st' + 1 = hopcroftMeasure st at h
      omega
    let res := hopcroftLoopWith pick A st' hvalid'
    (res.1, chosen.1 :: res.2)
  else
    (st, [])
termination_by hopcroftMeasure st

/-- `hopcroftLoopWith` produces a valid `HopRun` terminating with an empty worklist. -/
theorem hopcroftLoopWith_spec
    (pick : (W : Finset (Finset Q × α)) → W.Nonempty → {p : Finset Q × α // p ∈ W})
    (A : HopDFA Q α) (st : HopState Q α) (hvalid : ∀ p ∈ st.W, p.1 ∈ st.P.blocks) :
    HopRun A st (hopcroftLoopWith pick A st hvalid).1 (hopcroftLoopWith pick A st hvalid).2 ∧
      (hopcroftLoopWith pick A st hvalid).1.W = ∅ := by
  unfold hopcroftLoopWith
  split_ifs with hne
  · set chosen := pick st.W hne
    set st' := hopcroftStep A st chosen.1.1 chosen.1.2
    have hvalid' : ∀ p ∈ st'.W, p.1 ∈ st'.P.blocks := by
      intro ⟨B', b⟩ hp
      obtain ⟨Y, hY, hBY⟩ := Finset.mem_biUnion.mp hp
      exact (mem_refinePartition_iff st.P _ B').mpr
        ⟨Y, hY, mem_splitPieces_of_mem_updateBlockWorklist (st.P.nonempty Y hY) hBY⟩
    have _hdec : hopcroftMeasure st' < hopcroftMeasure st := by
      have h := hopcroftStep_measure A st hvalid chosen.2
      change hopcroftMeasure st' + 1 = hopcroftMeasure st at h
      omega
    have ih := hopcroftLoopWith_spec pick A st' hvalid'
    exact ⟨HopRun.cons chosen.2 ih.1, ih.2⟩
  · exact ⟨HopRun.nil st, Finset.not_nonempty_iff_eq_empty.mp hne⟩
termination_by hopcroftMeasure st

/-- Running `hopcroftLoopWith` from `initState A` returns the exact Nerode partition for every
worklist selector `pick`. -/
theorem hopcroftLoopWith_returns_nerode
    (pick : (W : Finset (Finset Q × α)) → W.Nonempty → {p : Finset Q × α // p ∈ W})
    (A : HopDFA Q α) :
    (hopcroftLoopWith pick A (initState A) (hopcroftInvariant_init A).worklist_valid).1.P =
      nerodePartition A := by
  have hspec := hopcroftLoopWith_spec pick A (initState A) (hopcroftInvariant_init A).worklist_valid
  exact hspec.1.returns_nerode_partition hspec.2

/-- Canonical classical selector choosing an arbitrary element from any nonempty worklist. -/
noncomputable def classicalPick :
    (W : Finset (Finset Q × α)) → W.Nonempty → {p : Finset Q × α // p ∈ W} :=
  fun _ hne => ⟨Classical.choose hne, Classical.choose_spec hne⟩

/-- Canonical Hopcroft worklist refinement loop returning the final state and splitter trace. -/
noncomputable def hopcroftLoop (A : HopDFA Q α) : HopState Q α × List (Finset Q × α) :=
  hopcroftLoopWith classicalPick A (initState A) (hopcroftInvariant_init A).worklist_valid

/-- Hopcroft's partition refinement algorithm `hopcroftRefine A`. -/
noncomputable def hopcroftRefine (A : HopDFA Q α) : FinPartition Q :=
  (hopcroftLoop A).1.P

/-- `hopcroftLoop A` executes a valid terminating `HopRun` from `initState A`. -/
theorem hopcroftLoop_run (A : HopDFA Q α) :
    HopRun A (initState A) (hopcroftLoop A).1 (hopcroftLoop A).2 ∧ (hopcroftLoop A).1.W = ∅ :=
  hopcroftLoopWith_spec classicalPick A (initState A) (hopcroftInvariant_init A).worklist_valid

/-- **Hopcroft Partition-Refinement Correctness (`hopcroft_returns_nerode_partition`):**
Upon termination (`W = ∅`), Hopcroft's smaller-half worklist algorithm returns the exact Nerode
equivalence partition of `A`. -/
theorem hopcroft_returns_nerode_partition (A : HopDFA Q α) :
    hopcroftRefine A = nerodePartition A :=
  hopcroftLoopWith_returns_nerode classicalPick A

/-- `hopcroftRefine A` refines `acceptPartition A`. -/
theorem hopcroftRefine_refines_accept (A : HopDFA Q α) :
    Refines (hopcroftRefine A) (acceptPartition A) := by
  rw [hopcroft_returns_nerode_partition]
  exact nerodePartition_refines_accept A

/-- `hopcroftRefine A` is stable with respect to `A`. -/
theorem hopcroftRefine_isStable (A : HopDFA Q α) :
    IsStable (hopcroftRefine A) A := by
  rw [hopcroft_returns_nerode_partition]
  exact nerodePartition_isStable A

/-- Key helper for the Smaller-Half Halving Lemma: if `(st.P.blockOf q, a) ∉ st.W.erase (C, a₀)`
yet `((hopcroftStep A st C a₀).P.blockOf q, a) ∈ (hopcroftStep A st C a₀).W`, then `q`'s block
strictly halved: `2 * ((hopcroftStep A st C a₀).P.blockOf q).card ≤ (st.P.blockOf q).card`. -/
theorem two_mul_card_le_of_fresh_enqueue (A : HopDFA Q α) (st : HopState Q α)
    (C : Finset Q) (a₀ a : α) (q : Q)
    (hnot : (st.P.blockOf q, a) ∉ st.W.erase (C, a₀))
    (hin : ((hopcroftStep A st C a₀).P.blockOf q, a) ∈ (hopcroftStep A st C a₀).W) :
    2 * ((hopcroftStep A st C a₀).P.blockOf q).card ≤ (st.P.blockOf q).card := by
  set X := preimage A a₀ C
  change ((refinePartition st.P X).blockOf q, a) ∈
    updateWorklist st.P (st.W.erase (C, a₀)) X at hin
  rw [blockOf_mem_updateWorklist_iff] at hin
  rcases hin with ⟨_, hmem0 | hsh⟩ | ⟨_, hmem0⟩
  · exact absurd hmem0 hnot
  · change 2 * ((refinePartition st.P X).blockOf q).card ≤ (st.P.blockOf q).card
    rw [hsh]
    calc 2 * (smallerHalf (st.P.blockOf q ∩ X) (st.P.blockOf q \ X)).card
        ≤ (st.P.blockOf q ∩ X).card + (st.P.blockOf q \ X).card :=
          two_mul_smallerHalf_card_le _ _
      _ = (st.P.blockOf q).card := Finset.card_inter_add_card_sdiff _ _
  · exact absurd hmem0 hnot

end WorklistAlgorithm

end PNP.Hop71SmallerHalfWorklistCore
