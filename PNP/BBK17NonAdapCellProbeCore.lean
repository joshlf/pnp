/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Log
import PNP.GM07SuccinctCellProbeCore

/-!
# Non-Adaptive and Memoryless Dynamic Cell-Probe Model (Boninger–Brody–Kephart, 2017)

This module formalizes the dynamic $w$-bit cell-probe data structure models, target specifications,
coding lower bound, and static snapshot bridge underlying:
- Joseph Boninger, Joshua Brody, and Owen Kephart, *Non-Adaptive Data Structure Bounds for Dynamic
  Predecessor Search*, FSTTCS 2017, LIPIcs Vol. 93, Art. 20, pp. 20:1–20:12 (2018),
  `doi:10.4230/LIPIcs.FSTTCS.2017.20`.

## Contents

1. **Dynamic Predecessor and Max Target Specifications (`Section 1`):**
   - Universe `Fin m` representing `{1, ..., m}` (shifted by `1`) with `none` denoting `⊥`.
   - Dynamic update operations `UpdateOp m` (`insert` and `delete`), state transitions `applyOps`,
     and capacity invariant `RespectsCapacity n`.
   - Standard predecessor `predStd`, maximum `maxOp`, and wrap-around predecessor `predWrap`.
2. **Non-Adaptive and Memoryless Dynamic Cell-Probe Data Structures (`Section 2`):**
   - `NonAdapDynDS`: general non-adaptive dynamic cell-probe data structure where each update
     probes a fixed input-dependent set of at most `t_u` cells and writes arbitrary functions of
     those cells' contents, and each query probes a fixed input-dependent set of at most `t_q`
     cells.
   - `MemorylessDynDS`: memoryless specialization where the new content written to each probed
     cell depends only on the update operation and that cell's own previous content.
   - Locality, frame, non-adaptive partial-memory simulation (`evalQuery_overwrite_eq_of_satisfies`),
     and memoryless agreement-preservation lemmas (`stepUpdate_agrees_on`).
3. **Correctness Predicates and Problem Reductions (`Section 3`):**
   - `SolvesInsertOnlyPredecessor`, `SolvesPredecessor`, `SolvesWrapPredecessor`, and `SolvesMax`.
   - Non-adaptive and memoryless reductions from `Predecessor` to `Max`, and the factor-2
     non-adaptive reduction from wrap-around predecessor to standard predecessor.
4. **Deterministic Coding Procedures (`Section 4`, Definition 5 & Fact 6):**
   - `CodingProcedure S k` with `enc : S → (Fin k → Bool)` and `dec : (Fin k → Bool) → S`.
   - Pure natural-number proof of `Fact 6` (`Fintype.card S ≤ 2 ^ k`, `Nat.clog 2 |S| ≤ k`) and
     constructive bit-packing from memory cell contents (`CodingProcedure.ofCellContents`).
5. **Anchor Bridge to `PNP.GM07SuccinctCellProbeCore` (`Section 5`):**
   - Constructive embedding of non-adaptive queries into adaptive `CellProbeTree` (`queryToGM07Tree`)
     preserving exact probe depth, static probed cell set, and evaluation semantics.
   - Snapshot embedding `NonAdapDynDS.toGM07SuccinctDS` into `GM07SuccinctCellProbeCore.SuccinctDS`
     and direct derivation of `Fact 6` via `SuccinctDS.card_le_mem_card`.
-/

set_option autoImplicit false

namespace PNP.BBK17NonAdapCellProbeCore

open PNP.GM07SuccinctCellProbeCore

/-! ### Section 1: Dynamic Predecessor and Max Target Specifications -/

/-- A dynamic update operation on a subset of the universe `Fin m`: either inserting or deleting
a single element. -/
inductive UpdateOp (m : ℕ) where
  | insert (j : Fin m) : UpdateOp m
  | delete (j : Fin m) : UpdateOp m
  deriving DecidableEq, Repr

/-- Apply a single update operation to a finite subset `T ⊆ Fin m`. -/
def applyUpdateOp {m : ℕ} (T : Finset (Fin m)) : UpdateOp m → Finset (Fin m)
  | .insert j => insert j T
  | .delete j => T.erase j

/-- Apply a list of update operations sequentially starting from an initial set `T`. -/
def applyOpsFrom {m : ℕ} (T : Finset (Fin m)) : List (UpdateOp m) → Finset (Fin m)
  | [] => T
  | op :: rest => applyOpsFrom (applyUpdateOp T op) rest

/-- Apply a list of update operations starting from the empty set `∅`. -/
def applyOps {m : ℕ} (ops : List (UpdateOp m)) : Finset (Fin m) :=
  applyOpsFrom ∅ ops

/-- Applying concatenated update lists composes `applyOpsFrom`. -/
theorem applyOpsFrom_append {m : ℕ} (T : Finset (Fin m)) (ops₁ ops₂ : List (UpdateOp m)) :
    applyOpsFrom T (ops₁ ++ ops₂) = applyOpsFrom (applyOpsFrom T ops₁) ops₂ := by
  induction ops₁ generalizing T with
  | nil => rfl
  | cons op rest ih => exact ih (applyUpdateOp T op)

/-- Applying `ops₁ ++ ops₂` from `∅` equals continuing from `applyOps ops₁`. -/
theorem applyOps_append {m : ℕ} (ops₁ ops₂ : List (UpdateOp m)) :
    applyOps (ops₁ ++ ops₂) = applyOpsFrom (applyOps ops₁) ops₂ :=
  applyOpsFrom_append ∅ ops₁ ops₂

/-- Capacity invariant: starting from `T`, every intermediate set encountered while executing `ops`
(including both the initial and final sets) has cardinality at most `n`. -/
def RespectsCapacity {m : ℕ} (n : ℕ) : Finset (Fin m) → List (UpdateOp m) → Prop
  | T, [] => T.card ≤ n
  | T, op :: rest => T.card ≤ n ∧ RespectsCapacity n (applyUpdateOp T op) rest

/-- Concatenating two capacity-respecting operation sequences respects capacity. -/
theorem respectsCapacity_append {m : ℕ} {n : ℕ} {T : Finset (Fin m)}
    {ops₁ ops₂ : List (UpdateOp m)}
    (h₁ : RespectsCapacity n T ops₁)
    (h₂ : RespectsCapacity n (applyOpsFrom T ops₁) ops₂) :
    RespectsCapacity n T (ops₁ ++ ops₂) := by
  induction ops₁ generalizing T with
  | nil => exact h₂
  | cons op rest ih =>
      exact ⟨h₁.1, ih h₁.2 h₂⟩

/-- Every capacity-respecting sequence leaves the final set with cardinality at most `n`. -/
theorem card_applyOpsFrom_le_of_respectsCapacity {m : ℕ} {n : ℕ} {T : Finset (Fin m)}
    {ops : List (UpdateOp m)} (h : RespectsCapacity n T ops) :
    (applyOpsFrom T ops).card ≤ n := by
  induction ops generalizing T with
  | nil => exact h
  | cons op rest ih => exact ih h.2

/-- Appending a single deletion to a capacity-respecting sequence preserves capacity. -/
theorem respectsCapacity_append_delete {m : ℕ} {n : ℕ} {T : Finset (Fin m)}
    {ops : List (UpdateOp m)} (h : RespectsCapacity n T ops) (j : Fin m) :
    RespectsCapacity n T (ops ++ [.delete j]) := by
  refine respectsCapacity_append h ?_
  have hcard : (applyOpsFrom T ops).card ≤ n := card_applyOpsFrom_le_of_respectsCapacity h
  refine ⟨hcard, ?_⟩
  exact Nat.le_trans (Finset.card_erase_le) hcard

/-- Predicate asserting that every operation in `ops` is an insertion. -/
def IsInsertOnly {m : ℕ} (ops : List (UpdateOp m)) : Prop :=
  ∀ op ∈ ops, ∃ j : Fin m, op = .insert j

/-- Canonical insertion list for a finite subset `T ⊆ Fin m`, ordered increasingly. -/
def insertListOfFinset {m : ℕ} (T : Finset (Fin m)) : List (UpdateOp m) :=
  (T.sort (· ≤ ·)).map UpdateOp.insert

/-- Applying a list of insertions from `L` adds `L.toFinset` to the starting set `T`. -/
theorem applyOpsFrom_map_insert {m : ℕ} (T : Finset (Fin m)) (L : List (Fin m)) :
    applyOpsFrom T (L.map UpdateOp.insert) = T ∪ L.toFinset := by
  induction L generalizing T with
  | nil => simp [applyOpsFrom]
  | cons x rest ih =>
      simp only [List.map_cons, applyOpsFrom, applyUpdateOp, List.toFinset_cons]
      rw [ih (insert x T)]
      ext y
      simp only [Finset.mem_union, Finset.mem_insert]
      tauto

/-- Executing `insertListOfFinset T` from `∅` produces `T`. -/
theorem applyOps_insertListOfFinset {m : ℕ} (T : Finset (Fin m)) :
    applyOps (insertListOfFinset T) = T := by
  unfold applyOps insertListOfFinset
  rw [applyOpsFrom_map_insert, Finset.empty_union]
  ext x
  simp

/-- Inserting elements from a list `L` whose union with `T` has cardinality at most `n` respects
capacity `n` at every step. -/
theorem respectsCapacity_map_insert {m : ℕ} {n : ℕ} (T : Finset (Fin m)) (L : List (Fin m))
    (hcard : (T ∪ L.toFinset).card ≤ n) :
    RespectsCapacity n T (L.map UpdateOp.insert) := by
  induction L generalizing T with
  | nil =>
      simpa [RespectsCapacity] using hcard
  | cons x rest ih =>
      have hTle : T.card ≤ n :=
        Nat.le_trans (Finset.card_le_card Finset.subset_union_left) hcard
      refine ⟨hTle, ?_⟩
      apply ih (insert x T)
      have heq : insert x T ∪ rest.toFinset = T ∪ (x :: rest).toFinset := by
        ext y
        simp only [Finset.mem_union, Finset.mem_insert, List.toFinset_cons]
        tauto
      rw [heq]
      exact hcard

/-- Executing `insertListOfFinset T` respects capacity `n` whenever `T.card ≤ n`. -/
theorem respectsCapacity_insertListOfFinset {m : ℕ} {n : ℕ} (T : Finset (Fin m))
    (hT : T.card ≤ n) :
    RespectsCapacity n ∅ (insertListOfFinset T) := by
  apply respectsCapacity_map_insert ∅ (T.sort (· ≤ ·))
  have heq : (∅ : Finset (Fin m)) ∪ (T.sort (· ≤ ·)).toFinset = T := by
    ext x
    simp
  rw [heq]
  exact hT

/-- Every operation in `insertListOfFinset T` is an insertion. -/
theorem isInsertOnly_insertListOfFinset {m : ℕ} (T : Finset (Fin m)) :
    IsInsertOnly (insertListOfFinset T) := by
  intro op hop
  simp only [insertListOfFinset, List.mem_map] at hop
  obtain ⟨j, _, rfl⟩ := hop
  exact ⟨j, rfl⟩

/-- Standard predecessor query: returns the largest `x ∈ T` with `x ≤ i`, or `none` (`⊥`) if no
such element exists. -/
def predStd {m : ℕ} (T : Finset (Fin m)) (i : Fin m) : Option (Fin m) :=
  if h : (T.filter (· ≤ i)).Nonempty then some ((T.filter (· ≤ i)).max' h) else none

/-- Characterization of `predStd T i = none`: every element of `T` strictly exceeds `i`. -/
theorem predStd_eq_none_iff {m : ℕ} (T : Finset (Fin m)) (i : Fin m) :
    predStd T i = none ↔ ∀ x ∈ T, i < x := by
  unfold predStd
  split_ifs with h
  · constructor
    · intro hEq; cases hEq
    · intro hall
      obtain ⟨x, hx⟩ := h
      have hx' := Finset.mem_filter.1 hx
      exact absurd (hall x hx'.1) (not_lt.2 hx'.2)
  · constructor
    · intro _ x hx
      by_contra hnot
      exact h ⟨x, Finset.mem_filter.2 ⟨hx, not_lt.1 hnot⟩⟩
    · intro _; rfl

/-- Characterization of `predStd T i = some y`: `y` is the maximum element of `T` bounded by `i`. -/
theorem predStd_eq_some_iff {m : ℕ} (T : Finset (Fin m)) (i y : Fin m) :
    predStd T i = some y ↔ y ∈ T ∧ y ≤ i ∧ ∀ x ∈ T, x ≤ i → x ≤ y := by
  unfold predStd
  split_ifs with h
  · constructor
    · intro hEq
      have hy : (T.filter (· ≤ i)).max' h = y := Option.some.inj hEq
      have hmem : y ∈ T.filter (· ≤ i) := hy ▸ Finset.max'_mem _ h
      refine ⟨(Finset.mem_filter.1 hmem).1, (Finset.mem_filter.1 hmem).2, ?_⟩
      intro x hx hxi
      rw [← hy]
      exact Finset.le_max' _ x (Finset.mem_filter.2 ⟨hx, hxi⟩)
    · rintro ⟨hyT, hyi, hmax⟩
      congr 1
      apply le_antisymm
      · exact Finset.max'_le _ h y (fun x hx => hmax x (Finset.mem_filter.1 hx).1
          (Finset.mem_filter.1 hx).2)
      · exact Finset.le_max' _ y (Finset.mem_filter.2 ⟨hyT, hyi⟩)
  · constructor
    · intro hEq; cases hEq
    · rintro ⟨hyT, hyi, _⟩
      exact absurd ⟨y, Finset.mem_filter.2 ⟨hyT, hyi⟩⟩ h

/-- On the empty set, `predStd` always returns `none`. -/
theorem predStd_empty {m : ℕ} (i : Fin m) : predStd ∅ i = none :=
  (predStd_eq_none_iff ∅ i).2 (fun _ hx => (Finset.notMem_empty _ hx).elim)

/-- On a singleton `{j}` with `j ≤ i`, `predStd` returns `some j`. -/
theorem predStd_singleton_le {m : ℕ} {j i : Fin m} (hji : j ≤ i) :
    predStd {j} i = some j := by
  refine (predStd_eq_some_iff {j} i j).2 ⟨Finset.mem_singleton_self j, hji, ?_⟩
  intro x hx _
  rw [Finset.mem_singleton.1 hx]

/-- On a singleton `{j}` with `i < j`, `predStd` returns `none`. -/
theorem predStd_singleton_gt {m : ℕ} {j i : Fin m} (hij : i < j) :
    predStd {j} i = none := by
  refine (predStd_eq_none_iff {j} i).2 ?_
  intro x hx
  rw [Finset.mem_singleton.1 hx]
  exact hij

/-- Any element returned by `predStd T i` belongs to `T`. -/
theorem mem_of_predStd_eq_some {m : ℕ} {T : Finset (Fin m)} {i y : Fin m}
    (h : predStd T i = some y) : y ∈ T :=
  ((predStd_eq_some_iff T i y).1 h).1

/-- Maximum query: returns the largest element of `T`, or `none` (`⊥`) if `T` is empty. -/
def maxOp {m : ℕ} (T : Finset (Fin m)) : Option (Fin m) :=
  if h : T.Nonempty then some (T.max' h) else none

/-- Characterization of `maxOp T = none`: `T` is empty. -/
theorem maxOp_eq_none_iff {m : ℕ} (T : Finset (Fin m)) :
    maxOp T = none ↔ T = ∅ := by
  unfold maxOp
  split_ifs with h
  · constructor
    · intro hEq; cases hEq
    · intro hEmp; exact absurd (hEmp ▸ h) Finset.not_nonempty_empty
  · exact ⟨fun _ => Finset.not_nonempty_iff_eq_empty.1 h, fun _ => rfl⟩

/-- Characterization of `maxOp T = some y`: `y` is the maximum element of `T`. -/
theorem maxOp_eq_some_iff {m : ℕ} (T : Finset (Fin m)) (y : Fin m) :
    maxOp T = some y ↔ y ∈ T ∧ ∀ x ∈ T, x ≤ y := by
  unfold maxOp
  split_ifs with h
  · constructor
    · intro hEq
      have hy : T.max' h = y := Option.some.inj hEq
      exact ⟨hy ▸ Finset.max'_mem T h, fun x hx => hy ▸ Finset.le_max' T x hx⟩
    · rintro ⟨hyT, hmax⟩
      congr 1
      exact le_antisymm (Finset.max'_le T h y hmax) (Finset.le_max' T y hyT)
  · constructor
    · intro hEq; cases hEq
    · rintro ⟨hyT, _⟩; exact absurd ⟨y, hyT⟩ h

/-- On the empty set, `maxOp` returns `none`. -/
theorem maxOp_empty {m : ℕ} : maxOp (∅ : Finset (Fin m)) = none :=
  (maxOp_eq_none_iff ∅).2 rfl

/-- `maxOp T` coincides with `predStd T (m - 1)` for every nonempty universe `m > 0`. -/
theorem maxOp_eq_predStd_last {m : ℕ} (hm : 0 < m) (T : Finset (Fin m)) :
    maxOp T = predStd T ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ := by
  have hfilt : T.filter (· ≤ ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) = T := by
    ext x
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro _
    exact Nat.le_sub_one_of_lt x.2
  unfold maxOp predStd
  simp [hfilt]

/-- Wrap-around predecessor query (Boninger–Brody–Kephart, Section 2): returns `predStd T i` if
an element `≤ i` exists in `T`, otherwise `maxOp T` (and `none` iff `T = ∅`). -/
def predWrap {m : ℕ} (T : Finset (Fin m)) (i : Fin m) : Option (Fin m) :=
  match predStd T i with
  | some y => some y
  | none => maxOp T

/-- On the empty set, `predWrap` returns `none`. -/
theorem predWrap_empty {m : ℕ} (i : Fin m) : predWrap ∅ i = none := by
  simp [predWrap, predStd_empty, maxOp_empty]

/-- On any singleton `{j}`, `predWrap {j} i = some j` for every query `i : Fin m`. -/
theorem predWrap_singleton {m : ℕ} (j i : Fin m) : predWrap {j} i = some j := by
  unfold predWrap
  by_cases hji : j ≤ i
  · rw [predStd_singleton_le hji]
  · rw [predStd_singleton_gt (lt_of_not_ge hji)]
    exact (maxOp_eq_some_iff {j} j).2 ⟨Finset.mem_singleton_self j,
      fun x hx => by rw [Finset.mem_singleton.1 hx]⟩

/-! ### Section 2: Non-Adaptive and Memoryless Dynamic Cell-Probe Models -/

/-- A memory configuration consisting of `s` cells, each holding a `w`-bit word (`Fin (2 ^ w)`). -/
abbrev Mem (s w : ℕ) : Type := Fin s → Fin (2 ^ w)

/-- A deterministic **non-adaptive** dynamic cell-probe data structure over `s` memory cells of
word size `w` bits, supporting updates `U` in at most `t_u` non-adaptive cell probes and queries
`Q` returning `A` in at most `t_q` non-adaptive cell probes.

Both `updateCells u` and `queryCells q` are fixed functions of the operation alone, independent of
memory contents. During an update `u`, the new values written to `updateCells u` may depend
arbitrarily on all cells in `updateCells u`, while cells outside `updateCells u` remain unchanged. -/
structure NonAdapDynDS (U Q A : Type) (s w t_u t_q : ℕ) where
  -- Initial memory configuration representing the empty dataset.
  initMem : Mem s w
  -- Fixed set of cells probed (read/written) by update `u`.
  updateCells : U → Finset (Fin s)
  -- Worst-case update probe bound `t_u`.
  updateCells_card_le : ∀ u : U, (updateCells u).card ≤ t_u
  -- Transition function writing new contents to `updateCells u` from their prior contents.
  updateVal : ∀ u : U, (updateCells u → Fin (2 ^ w)) → (updateCells u → Fin (2 ^ w))
  -- Fixed set of cells probed by query `q`.
  queryCells : Q → Finset (Fin s)
  -- Worst-case query probe bound `t_q`.
  queryCells_card_le : ∀ q : Q, (queryCells q).card ≤ t_q
  -- Query answer function depending only on the contents of `queryCells q`.
  queryEval : ∀ q : Q, (queryCells q → Fin (2 ^ w)) → A

/-- Execute a single non-adaptive update `u` on memory `mem`, modifying only cells in
`ds.updateCells u`. -/
def NonAdapDynDS.stepUpdate {U Q A : Type} {s w t_u t_q : ℕ}
    (ds : NonAdapDynDS U Q A s w t_u t_q) (u : U) (mem : Mem s w) : Mem s w :=
  fun c =>
    if hc : c ∈ ds.updateCells u then
      ds.updateVal u (fun x => mem x.1) ⟨c, hc⟩
    else
      mem c

/-- Execute a list of non-adaptive updates sequentially starting from `mem`. -/
def NonAdapDynDS.runOpsFrom {U Q A : Type} {s w t_u t_q : ℕ}
    (ds : NonAdapDynDS U Q A s w t_u t_q) (mem : Mem s w) : List U → Mem s w
  | [] => mem
  | u :: rest => ds.runOpsFrom (ds.stepUpdate u mem) rest

/-- Execute a list of non-adaptive updates starting from `ds.initMem`. -/
def NonAdapDynDS.runOps {U Q A : Type} {s w t_u t_q : ℕ}
    (ds : NonAdapDynDS U Q A s w t_u t_q) (ops : List U) : Mem s w :=
  ds.runOpsFrom ds.initMem ops

/-- Evaluate non-adaptive query `q` on memory `mem`. -/
def NonAdapDynDS.evalQuery {U Q A : Type} {s w t_u t_q : ℕ}
    (ds : NonAdapDynDS U Q A s w t_u t_q) (q : Q) (mem : Mem s w) : A :=
  ds.queryEval q (fun x => mem x.1)

/-- Executing concatenated update lists composes `runOpsFrom`. -/
theorem NonAdapDynDS.runOpsFrom_append {U Q A : Type} {s w t_u t_q : ℕ}
    (ds : NonAdapDynDS U Q A s w t_u t_q) (mem : Mem s w) (ops₁ ops₂ : List U) :
    ds.runOpsFrom mem (ops₁ ++ ops₂) = ds.runOpsFrom (ds.runOpsFrom mem ops₁) ops₂ := by
  induction ops₁ generalizing mem with
  | nil => rfl
  | cons u rest ih => exact ih (ds.stepUpdate u mem)

/-- Executing `ops₁ ++ ops₂` from `initMem` equals continuing from `ds.runOps ops₁`. -/
theorem NonAdapDynDS.runOps_append {U Q A : Type} {s w t_u t_q : ℕ}
    (ds : NonAdapDynDS U Q A s w t_u t_q) (ops₁ ops₂ : List U) :
    ds.runOps (ops₁ ++ ops₂) = ds.runOpsFrom (ds.runOps ops₁) ops₂ :=
  ds.runOpsFrom_append ds.initMem ops₁ ops₂

/-- Frame lemma: a non-adaptive update `u` leaves every cell outside `ds.updateCells u` unchanged. -/
theorem NonAdapDynDS.stepUpdate_eq_of_not_mem {U Q A : Type} {s w t_u t_q : ℕ}
    (ds : NonAdapDynDS U Q A s w t_u t_q) (u : U) (mem : Mem s w) {c : Fin s}
    (hc : c ∉ ds.updateCells u) :
    ds.stepUpdate u mem c = mem c := by
  simp [NonAdapDynDS.stepUpdate, hc]

/-- Iterated frame lemma: if no update in `ops` probes cell `c`, then `runOpsFrom` preserves `mem c`. -/
theorem NonAdapDynDS.runOpsFrom_eq_of_not_mem {U Q A : Type} {s w t_u t_q : ℕ}
    (ds : NonAdapDynDS U Q A s w t_u t_q) (mem : Mem s w) (ops : List U) {c : Fin s}
    (hdisj : ∀ u ∈ ops, c ∉ ds.updateCells u) :
    ds.runOpsFrom mem ops c = mem c := by
  induction ops generalizing mem with
  | nil => rfl
  | cons u rest ih =>
      simp only [NonAdapDynDS.runOpsFrom]
      rw [ih (ds.stepUpdate u mem) (fun v hv => hdisj v (List.mem_cons_of_mem u hv))]
      exact ds.stepUpdate_eq_of_not_mem u mem (hdisj u (List.mem_cons_self ..))

/-- Query locality: if `mem₁` and `mem₂` agree on `ds.queryCells q`, then `evalQuery q` returns
the exact same answer on both memories. -/
theorem NonAdapDynDS.evalQuery_eq_of_agrees_on {U Q A : Type} {s w t_u t_q : ℕ}
    (ds : NonAdapDynDS U Q A s w t_u t_q) (q : Q) {mem₁ mem₂ : Mem s w}
    (hagree : ∀ c ∈ ds.queryCells q, mem₁ c = mem₂ c) :
    ds.evalQuery q mem₁ = ds.evalQuery q mem₂ := by
  unfold NonAdapDynDS.evalQuery
  congr 1
  funext x
  exact hagree x.1 x.2

/-- Overwrite a base memory `base` on a cell subset `C` using contents `msg : C → Fin (2 ^ w)`. -/
def overwriteCells {s w : ℕ} (C : Finset (Fin s)) (base : Mem s w)
    (msg : C → Fin (2 ^ w)) : Mem s w :=
  fun c => if hc : c ∈ C then msg ⟨c, hc⟩ else base c

/-- Restrict a memory configuration `mem` to a subset of cells `C`. -/
def restrictCells {s w : ℕ} (C : Finset (Fin s)) (mem : Mem s w) : C → Fin (2 ^ w) :=
  fun x => mem x.1

/-- A cell set `C` **satisfies** the pair `(u, q)` (Boninger–Brody–Kephart, Section 2.1) if
`C` contains every cell probed by both update `u` and query `q`. -/
def NonAdapDynDS.CellSetSatisfies {U Q A : Type} {s w t_u t_q : ℕ}
    (ds : NonAdapDynDS U Q A s w t_u t_q) (C : Finset (Fin s)) (u : U) (q : Q) : Prop :=
  ds.updateCells u ∩ ds.queryCells q ⊆ C

/-- Non-adaptive partial-memory simulation lemma (core of Lemma 9 decoding): if `C` satisfies
`(u, q)` for every update `u` in `ops`, then overwriting `ds.initMem` on `C` with the final
contents of `C` after `ops` yields the exact same answer to query `q` as running `ops` on the
full memory. -/
theorem NonAdapDynDS.evalQuery_overwrite_eq_of_satisfies {U Q A : Type} {s w t_u t_q : ℕ}
    (ds : NonAdapDynDS U Q A s w t_u t_q) (C : Finset (Fin s)) (ops : List U) (q : Q)
    (hsat : ∀ u ∈ ops, ds.CellSetSatisfies C u q) :
    ds.evalQuery q (overwriteCells C ds.initMem (restrictCells C (ds.runOps ops))) =
      ds.evalQuery q (ds.runOps ops) := by
  apply ds.evalQuery_eq_of_agrees_on q
  intro c hcQ
  unfold overwriteCells restrictCells
  by_cases hcC : c ∈ C
  · simp [hcC]
  · simp only [hcC, dite_false]
    have hnot : ∀ u ∈ ops, c ∉ ds.updateCells u := by
      intro u hu hcu
      exact hcC (hsat u hu (Finset.mem_inter.2 ⟨hcu, hcQ⟩))
    exact (ds.runOpsFrom_eq_of_not_mem ds.initMem ops hnot).symm

/-- A deterministic **memoryless** dynamic cell-probe data structure (Boninger–Brody–Kephart,
Section 1.2): queries and updates are non-adaptive, and during an update `u`, the new content
written to each probed cell `c ∈ updateCells u` depends only on `u`, `c`, and the prior content
of cell `c` alone (independent of all other cells probed during `u`). -/
structure MemorylessDynDS (U Q A : Type) (s w t_u t_q : ℕ) where
  -- Initial memory configuration representing the empty dataset.
  initMem : Mem s w
  -- Fixed set of cells probed by update `u`.
  updateCells : U → Finset (Fin s)
  -- Worst-case update probe bound `t_u`.
  updateCells_card_le : ∀ u : U, (updateCells u).card ≤ t_u
  -- Per-cell memoryless update function depending only on `u`, `c`, and cell `c`'s prior value.
  cellUpdate : U → Fin s → Fin (2 ^ w) → Fin (2 ^ w)
  -- Fixed set of cells probed by query `q`.
  queryCells : Q → Finset (Fin s)
  -- Worst-case query probe bound `t_q`.
  queryCells_card_le : ∀ q : Q, (queryCells q).card ≤ t_q
  -- Query answer function depending only on the contents of `queryCells q`.
  queryEval : ∀ q : Q, (queryCells q → Fin (2 ^ w)) → A

/-- Every memoryless dynamic data structure is a non-adaptive dynamic data structure with the exact
same cell space, word size, and probe bounds. -/
def MemorylessDynDS.toNonAdapDynDS {U Q A : Type} {s w t_u t_q : ℕ}
    (ds : MemorylessDynDS U Q A s w t_u t_q) : NonAdapDynDS U Q A s w t_u t_q where
  initMem := ds.initMem
  updateCells := ds.updateCells
  updateCells_card_le := ds.updateCells_card_le
  updateVal u view c := ds.cellUpdate u c.1 (view c)
  queryCells := ds.queryCells
  queryCells_card_le := ds.queryCells_card_le
  queryEval := ds.queryEval

/-- Key memoryless invariance property: if two memory configurations `mem₁` and `mem₂` agree on an
arbitrary fixed subset of cells `C`, then after executing any memoryless update `u` they still
agree on `C` (regardless of arbitrary differences outside `C`). -/
theorem MemorylessDynDS.stepUpdate_agrees_on {U Q A : Type} {s w t_u t_q : ℕ}
    (ds : MemorylessDynDS U Q A s w t_u t_q) (C : Finset (Fin s)) (u : U)
    {mem₁ mem₂ : Mem s w} (hagree : ∀ c ∈ C, mem₁ c = mem₂ c) :
    ∀ c ∈ C, ds.toNonAdapDynDS.stepUpdate u mem₁ c = ds.toNonAdapDynDS.stepUpdate u mem₂ c := by
  intro c hc
  by_cases hcu : c ∈ ds.updateCells u <;>
    simp [NonAdapDynDS.stepUpdate, MemorylessDynDS.toNonAdapDynDS, hcu, hagree c hc]

/-- Iterated memoryless agreement preservation across any update sequence `ops`. -/
theorem MemorylessDynDS.runOpsFrom_agrees_on {U Q A : Type} {s w t_u t_q : ℕ}
    (ds : MemorylessDynDS U Q A s w t_u t_q) (C : Finset (Fin s)) (ops : List U)
    {mem₁ mem₂ : Mem s w} (hagree : ∀ c ∈ C, mem₁ c = mem₂ c) :
    ∀ c ∈ C, ds.toNonAdapDynDS.runOpsFrom mem₁ ops c = ds.toNonAdapDynDS.runOpsFrom mem₂ ops c := by
  induction ops generalizing mem₁ mem₂ with
  | nil => exact hagree
  | cons u rest ih =>
      exact ih (ds.stepUpdate_agrees_on C u hagree)

/-! ### Section 3: Correctness Predicates and Problem Reductions -/

/-- A non-adaptive data structure solves **insert-only** standard predecessor search on universe
`Fin m` with capacity `n` if every insert-only capacity-respecting sequence answers every
`Pred(i)` query with `predStd (applyOps ops) i`. -/
def NonAdapDynDS.SolvesInsertOnlyPredecessor {m s w t_u t_q : ℕ}
    (ds : NonAdapDynDS (UpdateOp m) (Fin m) (Option (Fin m)) s w t_u t_q) (n : ℕ) : Prop :=
  ∀ (ops : List (UpdateOp m)),
    IsInsertOnly ops → RespectsCapacity n ∅ ops →
      ∀ i : Fin m, ds.evalQuery i (ds.runOps ops) = predStd (applyOps ops) i

/-- A non-adaptive data structure solves full dynamic standard predecessor search (`Insert`,
`Delete`, `Pred`) on universe `Fin m` with capacity `n`. -/
def NonAdapDynDS.SolvesPredecessor {m s w t_u t_q : ℕ}
    (ds : NonAdapDynDS (UpdateOp m) (Fin m) (Option (Fin m)) s w t_u t_q) (n : ℕ) : Prop :=
  ∀ (ops : List (UpdateOp m)),
    RespectsCapacity n ∅ ops →
      ∀ i : Fin m, ds.evalQuery i (ds.runOps ops) = predStd (applyOps ops) i

/-- A non-adaptive data structure solves dynamic wrap-around predecessor search (`predWrap`) on
universe `Fin m` with capacity `n`. -/
def NonAdapDynDS.SolvesWrapPredecessor {m s w t_u t_q : ℕ}
    (ds : NonAdapDynDS (UpdateOp m) (Fin m) (Option (Fin m)) s w t_u t_q) (n : ℕ) : Prop :=
  ∀ (ops : List (UpdateOp m)),
    RespectsCapacity n ∅ ops →
      ∀ i : Fin m, ds.evalQuery i (ds.runOps ops) = predWrap (applyOps ops) i

/-- A non-adaptive data structure solves the dynamic `Max` problem (`Insert`, `Delete`, `Max()`)
on universe `Fin m` with capacity `n`. -/
def NonAdapDynDS.SolvesMax {m s w t_u t_q : ℕ}
    (ds : NonAdapDynDS (UpdateOp m) Unit (Option (Fin m)) s w t_u t_q) (n : ℕ) : Prop :=
  ∀ (ops : List (UpdateOp m)),
    RespectsCapacity n ∅ ops →
      ds.evalQuery () (ds.runOps ops) = maxOp (applyOps ops)

/-- Any data structure solving full dynamic predecessor search solves insert-only predecessor
search. -/
theorem NonAdapDynDS.SolvesPredecessor.toInsertOnly {m s w t_u t_q n : ℕ}
    {ds : NonAdapDynDS (UpdateOp m) (Fin m) (Option (Fin m)) s w t_u t_q}
    (h : ds.SolvesPredecessor n) : ds.SolvesInsertOnlyPredecessor n :=
  fun ops _ hcap i => h ops hcap i

/-- Reduce dynamic `Predecessor` to dynamic `Max` by fixing the query to the maximum universe
element `m - 1`, preserving `s`, `w`, `t_u`, and `t_q`. -/
def NonAdapDynDS.predToMax {m s w t_u t_q : ℕ} (hm : 0 < m)
    (ds : NonAdapDynDS (UpdateOp m) (Fin m) (Option (Fin m)) s w t_u t_q) :
    NonAdapDynDS (UpdateOp m) Unit (Option (Fin m)) s w t_u t_q where
  initMem := ds.initMem
  updateCells := ds.updateCells
  updateCells_card_le := ds.updateCells_card_le
  updateVal := ds.updateVal
  queryCells _ := ds.queryCells ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
  queryCells_card_le _ := ds.queryCells_card_le ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
  queryEval _ := ds.queryEval ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩

/-- Correctness of `NonAdapDynDS.predToMax`. -/
theorem NonAdapDynDS.SolvesPredecessor.toMax {m s w t_u t_q n : ℕ} (hm : 0 < m)
    {ds : NonAdapDynDS (UpdateOp m) (Fin m) (Option (Fin m)) s w t_u t_q}
    (h : ds.SolvesPredecessor n) :
    (ds.predToMax hm).SolvesMax n := by
  have haux : ∀ (ops : List (UpdateOp m)) (mem : Mem s w),
      (ds.predToMax hm).runOpsFrom mem ops = ds.runOpsFrom mem ops := by
    intro ops
    induction ops with
    | nil => intro mem; rfl
    | cons u rest ih =>
        intro mem
        exact ih (ds.stepUpdate u mem)
  intro ops hcap
  change ds.evalQuery ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
    ((ds.predToMax hm).runOpsFrom ds.initMem ops) = _
  rw [haux ops ds.initMem]
  exact (h ops hcap ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩).trans (maxOp_eq_predStd_last hm _).symm

/-- Memoryless reduction from dynamic `Predecessor` to dynamic `Max`, preserving memorylessness
and all complexity parameters. -/
def MemorylessDynDS.predToMax {m s w t_u t_q : ℕ} (hm : 0 < m)
    (ds : MemorylessDynDS (UpdateOp m) (Fin m) (Option (Fin m)) s w t_u t_q) :
    MemorylessDynDS (UpdateOp m) Unit (Option (Fin m)) s w t_u t_q where
  initMem := ds.initMem
  updateCells := ds.updateCells
  updateCells_card_le := ds.updateCells_card_le
  cellUpdate := ds.cellUpdate
  queryCells _ := ds.queryCells ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
  queryCells_card_le _ := ds.queryCells_card_le ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
  queryEval _ := ds.queryEval ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩

/-- Correctness of `MemorylessDynDS.predToMax`. -/
theorem MemorylessDynDS.SolvesPredecessor.toMax {m s w t_u t_q n : ℕ} (hm : 0 < m)
    {ds : MemorylessDynDS (UpdateOp m) (Fin m) (Option (Fin m)) s w t_u t_q}
    (h : ds.toNonAdapDynDS.SolvesPredecessor n) :
    (ds.predToMax hm).toNonAdapDynDS.SolvesMax n := by
  exact NonAdapDynDS.SolvesPredecessor.toMax hm h

/-- Non-adaptive factor-2 reduction from wrap-around predecessor (`predWrap`) to standard
predecessor (`predStd`): query `i` probes `queryCells i ∪ queryCells (m - 1)` (at most `2 * t_q`
cells) while keeping update complexity `t_u` identical. -/
def NonAdapDynDS.toWrapAround {m s w t_u t_q : ℕ} (hm : 0 < m)
    (ds : NonAdapDynDS (UpdateOp m) (Fin m) (Option (Fin m)) s w t_u t_q) :
    NonAdapDynDS (UpdateOp m) (Fin m) (Option (Fin m)) s w t_u (2 * t_q) where
  initMem := ds.initMem
  updateCells := ds.updateCells
  updateCells_card_le := ds.updateCells_card_le
  updateVal := ds.updateVal
  queryCells i := ds.queryCells i ∪ ds.queryCells ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
  queryCells_card_le i := by
    calc (ds.queryCells i ∪ ds.queryCells ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩).card
        ≤ (ds.queryCells i).card + (ds.queryCells ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩).card :=
          Finset.card_union_le _ _
      _ ≤ t_q + t_q := Nat.add_le_add (ds.queryCells_card_le i) (ds.queryCells_card_le _)
      _ = 2 * t_q := by omega
  queryEval i view :=
    match ds.queryEval i (fun x => view ⟨x.1, Finset.mem_union_left _ x.2⟩) with
    | some y => some y
    | none =>
        ds.queryEval ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
          (fun x => view ⟨x.1, Finset.mem_union_right _ x.2⟩)

/-- Correctness of the factor-2 wrap-around reduction `NonAdapDynDS.toWrapAround`. -/
theorem NonAdapDynDS.SolvesPredecessor.toWrapAround {m s w t_u t_q n : ℕ} (hm : 0 < m)
    {ds : NonAdapDynDS (UpdateOp m) (Fin m) (Option (Fin m)) s w t_u t_q}
    (h : ds.SolvesPredecessor n) :
    (ds.toWrapAround hm).SolvesWrapPredecessor n := by
  have haux : ∀ (ops : List (UpdateOp m)) (mem : Mem s w),
      (ds.toWrapAround hm).runOpsFrom mem ops = ds.runOpsFrom mem ops := by
    intro ops
    induction ops with
    | nil => intro mem; rfl
    | cons u rest ih =>
        intro mem
        exact ih (ds.stepUpdate u mem)
  intro ops hcap i
  have hrun : (ds.toWrapAround hm).runOps ops = ds.runOps ops := haux ops ds.initMem
  unfold NonAdapDynDS.evalQuery
  rw [hrun]
  change (match ds.evalQuery i (ds.runOps ops) with
      | some y => some y
      | none => ds.evalQuery ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ (ds.runOps ops)) =
    predWrap (applyOps ops) i
  rw [h ops hcap i, h ops hcap ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩, ← maxOp_eq_predStd_last hm]
  rfl

/-! ### Section 4: Deterministic Coding Procedures (Definition 5 & Fact 6) -/

/-- **Definition 5 (Encoding Procedure, Boninger–Brody–Kephart 2017):** A deterministic `k`-bit
encoding procedure for a type `S` consists of an encoder `enc : S → (Fin k → Bool)` and a decoder
`dec : (Fin k → Bool) → S` satisfying exact recovery `dec (enc x) = x` for all `x : S`. -/
structure CodingProcedure (S : Type) (k : ℕ) where
  -- Encoder mapping each element of `S` to a `k`-bit string.
  enc : S → (Fin k → Bool)
  -- Decoder mapping each `k`-bit string back to `S`.
  dec : (Fin k → Bool) → S
  -- Exact recovery invariant: decoding an encoded element recovers the input.
  dec_enc : ∀ x : S, dec (enc x) = x

/-- Any deterministic encoding procedure has an injective encoder. -/
theorem CodingProcedure.enc_injective {S : Type} {k : ℕ} (cp : CodingProcedure S k) :
    Function.Injective cp.enc := by
  intro x₁ x₂ h
  have h' := congrArg cp.dec h
  rw [cp.dec_enc, cp.dec_enc] at h'
  exact h'

/-- **Fact 6 (Coding Lower Bound, Boninger–Brody–Kephart 2017):** In any `k`-bit encoding
procedure for a finite set `S`, `|S| ≤ 2 ^ k`. -/
theorem fact6_coding_lower_bound {S : Type} [Fintype S] {k : ℕ} (cp : CodingProcedure S k) :
    Fintype.card S ≤ 2 ^ k := by
  have h := Fintype.card_le_of_injective cp.enc cp.enc_injective
  simpa [Fintype.card_pi, Fintype.card_bool, Fintype.card_fin] using h

/-- Ceiling-logarithm form of Fact 6: `⌈log₂ |S|⌉ ≤ k`. -/
theorem fact6_coding_clog_le {S : Type} [Fintype S] {k : ℕ} (cp : CodingProcedure S k) :
    Nat.clog 2 (Fintype.card S) ≤ k :=
  Nat.clog_le_of_le_pow (fact6_coding_lower_bound cp)

/-- Floor-logarithm form of Fact 6: `⌊log₂ |S|⌋ ≤ k`. -/
theorem fact6_coding_log_le {S : Type} [Fintype S] {k : ℕ} (cp : CodingProcedure S k) :
    Nat.log 2 (Fintype.card S) ≤ k :=
  Nat.le_trans (Nat.log_le_clog 2 (Fintype.card S)) (fact6_coding_clog_le cp)

/-- Extract the `w`-bit little-endian binary representation of a word `x : Fin (2 ^ w)`. -/
def wordToBits {w : ℕ} (x : Fin (2 ^ w)) : Fin w → Bool :=
  fun i => x.1.testBit i.1

/-- Reconstruct a natural number from its `w`-bit little-endian binary representation. -/
def bitsToNat : {w : ℕ} → (Fin w → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, b => (if b 0 then 1 else 0) + 2 * bitsToNat (fun i => b i.succ)

/-- Every `w`-bit vector decodes to a natural number strictly less than `2 ^ w`. -/
theorem bitsToNat_lt {w : ℕ} (b : Fin w → Bool) : bitsToNat b < 2 ^ w := by
  induction w with
  | zero => simp [bitsToNat]
  | succ k ih =>
      simp only [bitsToNat, pow_succ']
      have h := ih (fun i => b i.succ)
      cases b 0 <;> simp <;> omega

/-- Reconstruct a `w`-bit word `Fin (2 ^ w)` from its `w`-bit vector. -/
def bitsToWord {w : ℕ} (b : Fin w → Bool) : Fin (2 ^ w) :=
  ⟨bitsToNat b, bitsToNat_lt b⟩

/-- Binary decoding inverts binary encoding on `ℕ` for every `x < 2 ^ w`. -/
theorem bitsToNat_testBit_eq {w : ℕ} :
    ∀ (x : ℕ), x < 2 ^ w → bitsToNat (fun i : Fin w => x.testBit i.1) = x := by
  induction w with
  | zero =>
      intro x hx
      simp only [pow_zero] at hx
      simp only [bitsToNat]
      omega
  | succ k ih =>
      intro x hx
      simp only [bitsToNat, Fin.val_zero, Fin.val_succ]
      have hdiv : x / 2 < 2 ^ k := by
        rw [pow_succ'] at hx
        omega
      have htb : (fun i : Fin k => x.testBit (i.1 + 1)) = (fun i : Fin k => (x / 2).testBit i.1) := by
        funext i
        rw [Nat.testBit_succ]
      rw [htb, ih (x / 2) hdiv]
      simp only [Nat.testBit_zero]
      have hmod : (if decide (x % 2 = 1) = true then 1 else 0) = x % 2 := by
        rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]
      rw [hmod]
      omega

/-- `bitsToWord` is a left inverse to `wordToBits`. -/
theorem bitsToWord_wordToBits {w : ℕ} (x : Fin (2 ^ w)) : bitsToWord (wordToBits x) = x := by
  apply Fin.ext
  exact bitsToNat_testBit_eq x.1 x.2

/-- Constructively pack cell contents `C → Fin (2 ^ w)` into a `(w * C.card)`-bit string. -/
def packCellContents {s w : ℕ} (C : Finset (Fin s)) (msg : C → Fin (2 ^ w)) :
    Fin (w * C.card) → Bool :=
  fun idx =>
    have hwpos : 0 < w := by
      cases w with
      | zero => exact False.elim (Nat.not_lt_zero idx.1 (by simpa using idx.2))
      | succ _ => exact Nat.succ_pos _
    let cellIdx : Fin C.card := ⟨idx.1 / w, Nat.div_lt_of_lt_mul idx.2⟩
    let bitIdx : Fin w := ⟨idx.1 % w, Nat.mod_lt idx.1 hwpos⟩
    let emb := C.orderEmbOfFin rfl
    wordToBits (msg ⟨emb cellIdx, Finset.orderEmbOfFin_mem C rfl cellIdx⟩) bitIdx

/-- Constructively unpack a `(w * C.card)`-bit string back into cell contents `C → Fin (2 ^ w)`. -/
def unpackCellContents {s w : ℕ} (C : Finset (Fin s)) (bits : Fin (w * C.card) → Bool) :
    C → Fin (2 ^ w) :=
  fun x =>
    let rank : Fin C.card :=
      ⟨(C.filter (· < x.1)).card, by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ C)]
        exact ⟨x.1, x.2, by simp⟩⟩
    bitsToWord fun bitIdx : Fin w =>
      bits ⟨rank.1 * w + bitIdx.1, by
        have h1 : (rank.1 + 1) * w ≤ C.card * w := Nat.mul_le_mul_right w rank.2
        have h2 : rank.1 * w + bitIdx.1 < (rank.1 + 1) * w := by
          rw [Nat.add_mul, Nat.one_mul]
          exact Nat.add_lt_add_left bitIdx.2 _
        exact Nat.lt_of_lt_of_le h2 (by simpa [Nat.mul_comm] using h1)⟩

/-- Helper lemma: the `orderEmbOfFin` rank of `x ∈ C` equals `(C.filter (· < x)).card`. -/
theorem orderEmbOfFin_filter_lt_card {s : ℕ} (C : Finset (Fin s)) (x : C) :
    C.orderEmbOfFin rfl
      ⟨(C.filter (· < x.1)).card, by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ C)]
        exact ⟨x.1, x.2, by simp⟩⟩ = x.1 := by
  have hmem : x.1 ∈ Set.range (C.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact x.2
  obtain ⟨r, hr⟩ := hmem
  have hcard : (C.filter (· < x.1)).card = r.1 := by
    have hbij : C.filter (· < x.1) =
        (Finset.univ.filter (fun u : Fin C.card => u < r)).image (C.orderEmbOfFin rfl) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hyC, hylt⟩
        have hyr : y ∈ Set.range (C.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]
          exact hyC
        obtain ⟨u, hu⟩ := hyr
        refine ⟨u, ?_, hu⟩
        rw [← hu, ← hr] at hylt
        exact (C.orderEmbOfFin rfl).lt_iff_lt.1 hylt
      · rintro ⟨u, hur, rfl⟩
        refine ⟨Finset.orderEmbOfFin_mem C rfl u, ?_⟩
        rw [← hr]
        exact (C.orderEmbOfFin rfl).lt_iff_lt.2 hur
    rw [hbij, Finset.card_image_of_injective _ (C.orderEmbOfFin rfl).injective]
    have hfin : (Finset.univ.filter (fun u : Fin C.card => u < r)).card = r.1 := by
      have himg : Finset.univ.filter (fun u : Fin C.card => u < r) =
          (Finset.range r.1).attach.image
            (fun i => (⟨i.1, Nat.lt_trans (Finset.mem_range.1 i.2) r.2⟩ : Fin C.card)) := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
          Finset.mem_attach, Subtype.exists, Finset.mem_range]
        constructor
        · intro hur
          exact ⟨u.1, hur, Fin.ext rfl⟩
        · rintro ⟨k, hkr, rfl⟩
          exact hkr
      rw [himg, Finset.card_image_of_injective]
      · rw [Finset.card_attach, Finset.card_range]
      · intro a b hab
        exact Subtype.ext (congrArg Fin.val hab)
    exact hfin
  have hfinEq :
      (⟨(C.filter (· < x.1)).card, by
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ C)]
        exact ⟨x.1, x.2, by simp⟩⟩ : Fin C.card) = r :=
    Fin.ext hcard
  rw [hfinEq, hr]

/-- Unpacking packed cell contents recovers the exact cell-content vector. -/
theorem unpackCellContents_packCellContents {s w : ℕ} (C : Finset (Fin s))
    (msg : C → Fin (2 ^ w)) :
    unpackCellContents C (packCellContents C msg) = msg := by
  funext x
  unfold unpackCellContents packCellContents
  suffices hbits :
      (fun bitIdx : Fin w =>
        wordToBits
          (msg ⟨C.orderEmbOfFin rfl
              ⟨((C.filter (· < x.1)).card * w + bitIdx.1) / w,
                Nat.div_lt_of_lt_mul (by
                  have hlt : (C.filter (· < x.1)).card < C.card := by
                    apply Finset.card_lt_card
                    rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ C)]
                    exact ⟨x.1, x.2, by simp⟩
                  have h1 : ((C.filter (· < x.1)).card + 1) * w ≤ C.card * w :=
                    Nat.mul_le_mul_right w hlt
                  have h2 : (C.filter (· < x.1)).card * w + bitIdx.1 <
                      ((C.filter (· < x.1)).card + 1) * w := by
                    rw [Nat.add_mul, Nat.one_mul]
                    exact Nat.add_lt_add_left bitIdx.2 _
                  exact Nat.lt_of_lt_of_le h2 (by simpa [Nat.mul_comm] using h1))⟩,
            Finset.orderEmbOfFin_mem C rfl _⟩)
          ⟨((C.filter (· < x.1)).card * w + bitIdx.1) % w,
            Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) bitIdx.2)⟩) =
      wordToBits (msg x) by
    dsimp only
    rw [hbits, bitsToWord_wordToBits]
  funext bitIdx
  have hwpos : 0 < w := Nat.lt_of_le_of_lt (Nat.zero_le _) bitIdx.2
  have hdiv : ((C.filter (· < x.1)).card * w + bitIdx.1) / w = (C.filter (· < x.1)).card := by
    rw [Nat.mul_comm, Nat.mul_add_div hwpos, Nat.div_eq_of_lt bitIdx.2, Nat.add_zero]
  have hmod : ((C.filter (· < x.1)).card * w + bitIdx.1) % w = bitIdx.1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt bitIdx.2]
  have hcell :
      (⟨C.orderEmbOfFin rfl
          ⟨((C.filter (· < x.1)).card * w + bitIdx.1) / w, by
            rw [hdiv]
            apply Finset.card_lt_card
            rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ C)]
            exact ⟨x.1, x.2, by simp⟩⟩,
        Finset.orderEmbOfFin_mem C rfl _⟩ : C) = x := by
    apply Subtype.ext
    have hidx :
        (⟨((C.filter (· < x.1)).card * w + bitIdx.1) / w, by
          rw [hdiv]
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ C)]
          exact ⟨x.1, x.2, by simp⟩⟩ : Fin C.card) =
        ⟨(C.filter (· < x.1)).card, by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset (Finset.filter_subset _ C)]
          exact ⟨x.1, x.2, by simp⟩⟩ := Fin.ext hdiv
    rw [hidx]
    exact orderEmbOfFin_filter_lt_card C x
  have hbit :
      (⟨((C.filter (· < x.1)).card * w + bitIdx.1) % w,
        Nat.mod_lt _ hwpos⟩ : Fin w) = bitIdx := Fin.ext hmod
  rw [hcell, hbit]

/-- Turn any cell-content encoder/decoder over `C : Finset (Fin s)` into a `(w * C.card)`-bit
`CodingProcedure`. -/
def CodingProcedure.ofCellContents {S : Type} {s w : ℕ} (C : Finset (Fin s))
    (enc : S → (C → Fin (2 ^ w))) (dec : (C → Fin (2 ^ w)) → S)
    (hdec : ∀ x : S, dec (enc x) = x) : CodingProcedure S (w * C.card) where
  enc x := packCellContents C (enc x)
  dec bits := dec (unpackCellContents C bits)
  dec_enc x := by rw [unpackCellContents_packCellContents, hdec]

/-- Direct cell-content form of Fact 6: any invertible encoding into `C → Fin (2 ^ w)` implies
`Fintype.card S ≤ 2 ^ (w * C.card)`. -/
theorem card_le_pow_of_cell_coding {S : Type} [Fintype S] {s w : ℕ} (C : Finset (Fin s))
    (enc : S → (C → Fin (2 ^ w))) (dec : (C → Fin (2 ^ w)) → S)
    (hdec : ∀ x : S, dec (enc x) = x) :
    Fintype.card S ≤ 2 ^ (w * C.card) :=
  fact6_coding_lower_bound (CodingProcedure.ofCellContents C enc dec hdec)

/-! ### Section 5: Anchor Bridge to `PNP.GM07SuccinctCellProbeCore` -/

/-- Build a `GM07SuccinctCellProbeCore.CellProbeTree` that non-adaptively reads the cells listed
in `L` in fixed order, records their contents in an accumulator memory, and applies `f` at every
leaf. -/
def buildNonAdapTree {s : ℕ} {W A : Type} :
    List (Fin s) → (Fin s → W) → ((Fin s → W) → A) → CellProbeTree s W A
  | [], acc, f => .leaf (f acc)
  | c :: rest, acc, f =>
      .branch c (fun v => buildNonAdapTree rest (Function.update acc c v) f)

/-- `buildNonAdapTree L acc f` has probe depth at most `L.length`. -/
theorem buildNonAdapTree_hasDepthLe {s : ℕ} {W A : Type}
    (L : List (Fin s)) (acc : Fin s → W) (f : (Fin s → W) → A) :
    (buildNonAdapTree L acc f).HasDepthLe L.length := by
  induction L generalizing acc with
  | nil => exact .leaf (f acc) 0
  | cons c rest ih =>
      exact .branch c _ rest.length (fun v => ih (Function.update acc c v))

/-- `buildNonAdapTree L acc f` probes the exact static cell set `L.toFinset`, independent of `mem`. -/
theorem buildNonAdapTree_probedCells {s : ℕ} {W A : Type}
    (L : List (Fin s)) (acc : Fin s → W) (f : (Fin s → W) → A) (mem : Fin s → W) :
    (buildNonAdapTree L acc f).probedCells mem = L.toFinset := by
  induction L generalizing acc with
  | nil => simp [buildNonAdapTree, CellProbeTree.probedCells]
  | cons c rest ih =>
      simp only [buildNonAdapTree, CellProbeTree.probedCells, List.toFinset_cons]
      rw [ih (Function.update acc c (mem c))]

/-- Evaluating `buildNonAdapTree L acc f` on `mem` applies `f` to the memory obtained by
overwriting `acc` with `mem` on every cell in `L`. -/
theorem buildNonAdapTree_eval {s : ℕ} {W A : Type}
    (L : List (Fin s)) (acc : Fin s → W) (f : (Fin s → W) → A) (mem : Fin s → W) :
    (buildNonAdapTree L acc f).eval mem =
      f (fun i => if i ∈ L then mem i else acc i) := by
  induction L generalizing acc with
  | nil =>
      simp [buildNonAdapTree, CellProbeTree.eval]
  | cons c rest ih =>
      simp only [buildNonAdapTree, CellProbeTree.eval]
      rw [ih (Function.update acc c (mem c))]
      congr 1
      funext i
      by_cases hir : i ∈ rest
      · simp [hir]
      · by_cases hic : i = c
        · subst hic; simp [hir]
        · simp [hir, hic]

/-- Embed a non-adaptive query `q` of `ds` into a `GM07SuccinctCellProbeCore.CellProbeTree`. -/
def NonAdapDynDS.queryToGM07Tree {U Q A : Type} {s w t_u t_q : ℕ}
    (ds : NonAdapDynDS U Q A s w t_u t_q) (q : Q) :
    CellProbeTree s (Fin (2 ^ w)) A :=
  buildNonAdapTree ((ds.queryCells q).sort (· ≤ ·)) ds.initMem (ds.evalQuery q)

/-- The embedded `CellProbeTree` for query `q` has depth at most `t_q`. -/
theorem NonAdapDynDS.queryToGM07Tree_hasDepthLe {U Q A : Type} {s w t_u t_q : ℕ}
    (ds : NonAdapDynDS U Q A s w t_u t_q) (q : Q) :
    (ds.queryToGM07Tree q).HasDepthLe t_q := by
  refine (buildNonAdapTree_hasDepthLe _ _ _).mono ?_
  rw [Finset.length_sort]
  exact ds.queryCells_card_le q

/-- The embedded `CellProbeTree` for query `q` probes the exact static cell set `ds.queryCells q`
on every memory configuration `mem`. -/
theorem NonAdapDynDS.queryToGM07Tree_probedCells {U Q A : Type} {s w t_u t_q : ℕ}
    (ds : NonAdapDynDS U Q A s w t_u t_q) (q : Q) (mem : Mem s w) :
    (ds.queryToGM07Tree q).probedCells mem = ds.queryCells q := by
  unfold NonAdapDynDS.queryToGM07Tree
  rw [buildNonAdapTree_probedCells]
  ext c
  simp

/-- Evaluating the embedded `CellProbeTree` for query `q` agrees identically with `ds.evalQuery q`. -/
theorem NonAdapDynDS.queryToGM07Tree_eval {U Q A : Type} {s w t_u t_q : ℕ}
    (ds : NonAdapDynDS U Q A s w t_u t_q) (q : Q) (mem : Mem s w) :
    (ds.queryToGM07Tree q).eval mem = ds.evalQuery q mem := by
  unfold NonAdapDynDS.queryToGM07Tree
  rw [buildNonAdapTree_eval]
  apply ds.evalQuery_eq_of_agrees_on q
  intro c hc
  have hmem : c ∈ (ds.queryCells q).sort (· ≤ ·) := (Finset.mem_sort (· ≤ ·)).2 hc
  simp [hmem]

/-- Static snapshot embedding: for any dataset type `D` realized via update sequences `opsOf : D →
List U`, a `NonAdapDynDS` induces a `GM07SuccinctCellProbeCore.SuccinctDS` with identical cell
space `s`, word alphabet `Fin (2 ^ w)`, and query probe bound `t_q`. -/
def NonAdapDynDS.toGM07SuccinctDS {U Q A D : Type} {s w t_u t_q : ℕ}
    (ds : NonAdapDynDS U Q A s w t_u t_q) (opsOf : D → List U) :
    SuccinctDS D Q A s (Fin (2 ^ w)) t_q
      (fun d q => ds.evalQuery q (ds.runOps (opsOf d))) where
  encode d := ds.runOps (opsOf d)
  query q := ds.queryToGM07Tree q
  depth_le q := ds.queryToGM07Tree_hasDepthLe q
  correct d q := ds.queryToGM07Tree_eval q (ds.runOps (opsOf d))

/-- Embed a `k`-bit `CodingProcedure S k` as a `GM07SuccinctCellProbeCore.SuccinctDS` over `k`
Boolean cells with a single identity-recovery query, directly bridging Fact 6 to
`GM07SuccinctCellProbeCore.SuccinctDS.card_le_mem_card`. -/
def CodingProcedure.toGM07SuccinctDS {S : Type} {k : ℕ} (cp : CodingProcedure S k) :
    SuccinctDS S Unit S k Bool k (fun x _ => x) where
  encode := cp.enc
  query _ := buildNonAdapTree ((Finset.univ : Finset (Fin k)).sort (· ≤ ·)) (fun _ => false) cp.dec
  depth_le _ := by
    refine (buildNonAdapTree_hasDepthLe _ _ _).mono ?_
    rw [Finset.length_sort, Finset.card_univ, Fintype.card_fin]
  correct x _ := by
    rw [buildNonAdapTree_eval]
    have heq : (fun i : Fin k =>
        if i ∈ (Finset.univ : Finset (Fin k)).sort (· ≤ ·) then cp.enc x i else false) =
        cp.enc x := by
      funext i
      have hi : i ∈ (Finset.univ : Finset (Fin k)).sort (· ≤ ·) :=
        (Finset.mem_sort (· ≤ ·)).2 (Finset.mem_univ i)
      simp [hi]
    rw [heq, cp.dec_enc]

/-- Alternate proof of Fact 6 directly via `GM07SuccinctCellProbeCore.SuccinctDS.card_le_mem_card`. -/
theorem fact6_via_gm07 {S : Type} [Fintype S] {k : ℕ} (cp : CodingProcedure S k) :
    Fintype.card S ≤ 2 ^ k := by
  have hsep : IsSeparating (fun (x : S) (_ : Unit) => x) := fun _ _ h => h ()
  have h := cp.toGM07SuccinctDS.card_le_mem_card hsep
  simpa [Fintype.card_bool] using h

end PNP.BBK17NonAdapCellProbeCore
