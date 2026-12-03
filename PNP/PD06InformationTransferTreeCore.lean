/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Pǎtraşcu–Demaine Information Transfer Tree Core (PD06 §2)

This module formalizes the dynamic cell-probe data structure model and the
information transfer tree framework of Mihai Pǎtraşcu and Erik D. Demaine
(*Logarithmic Lower Bounds in the Cell-Probe Model*, *SIAM J. Comput.*
35(4):932–963, 2006, `doi:10.1137/s0097539705447256`):

1. **Dynamic Cell-Probe Data Structure Model (`CellProbeDS`):**
   Unbounded memory `Mem w := ℕ → Fin (2 ^ w)` of `w`-bit cells, adaptive
   decision trees `ProbeTree w Ans` issuing cell reads and writes, exact
   per-operation and block probe traces (`opTrace`, `totalProbes`, `totalReads`),
   and read/write address sets.
2. **Complete Binary Information Transfer Tree (`TreeNode k`):**
   Internal nodes of the height-`k` complete binary tree over `2 ^ k` operations,
   left/right subtrees `L(v)` and `R(v)`, lowest-common-ancestor uniqueness
   (`treeNode_lca_unique`), and level-disjointness of right subtrees.
3. **Information Transfer Sets & Fundamental Disjointness
   (`pd06_info_transfer_sum_le_probes`):**
   `infoTransferSet ds ops v` is the set of cells written during `L(v)` and
   subsequently read during `R(v)` before being overwritten in `R(v)`.
   Injecting every `(v, a)` pair into the global read-event index yields the
   double-counting inequality `∑ v, |IT(v)| ≤ totalReads ≤ totalProbes`.
4. **Space-Independent Read-Index Encoding Bound
   (`pd06_node_info_transfer_lb`):**
   A decoder holding only the prefix memory before `L(v)` and the fixed `R(v)`
   operations can simulate `R(v)` verbatim from the `|IT(v)|` pairs
   `(stepIdx, val)` of first fresh reads from `IT(v)`—with zero dependence on
   memory size `S`. Counting bounded encodings yields
   `M ≤ ∑_{r ≤ q} C(T, r) · (2 ^ w) ^ r ≤ (4 · (T / q) · 2 ^ w) ^ q`,
   paired with an elementary log-sum inequality for summing across all nodes.
-/

namespace PNP.PD06InformationTransferTreeCore

open scoped BigOperators

/-! ## Section 1: Dynamic Cell-Probe Data Structure Model -/

/-- Memory state of a cell-probe data structure with `w`-bit words and
unbounded natural-number cell addresses (space-independent model). -/
abbrev Mem (w : ℕ) : Type := ℕ → Fin (2 ^ w)

/-- Pointwise memory update writing `val` to cell `addr`. -/
def memUpdate {w : ℕ} (m : Mem w) (addr : ℕ) (val : Fin (2 ^ w)) : Mem w :=
  Function.update m addr val

/-- Evaluating a memory update at the written address returns the new word. -/
theorem memUpdate_same {w : ℕ} (m : Mem w) (addr : ℕ) (val : Fin (2 ^ w)) :
    memUpdate m addr val addr = val := by
  simp [memUpdate]

/-- Evaluating a memory update at any other address leaves it unchanged. -/
theorem memUpdate_other {w : ℕ} (m : Mem w) (addr a : ℕ) (val : Fin (2 ^ w))
    (h : a ≠ addr) :
    memUpdate m addr val a = m a := by
  simp [memUpdate, h]

/-- A single elementary probe event recorded during cell-probe execution:
either a read of cell `addr` observing `val`, or a write of `val` to `addr`. -/
inductive ProbeEvent (w : ℕ) : Type where
  | read (addr : ℕ) (val : Fin (2 ^ w))
  | write (addr : ℕ) (val : Fin (2 ^ w))
  deriving DecidableEq

/-- The cell address accessed by a probe event. -/
def ProbeEvent.addr {w : ℕ} : ProbeEvent w → ℕ
  | .read a _ => a
  | .write a _ => a

/-- Whether a probe event is a cell read. -/
def ProbeEvent.isRead {w : ℕ} : ProbeEvent w → Bool
  | .read _ _ => true
  | .write _ _ => false

/-- Whether a probe event is a cell write. -/
def ProbeEvent.isWrite {w : ℕ} : ProbeEvent w → Bool
  | .read _ _ => false
  | .write _ _ => true

/-- Adaptive decision tree for a single cell-probe operation with word size `w`
and answer type `Ans`. Each internal node either reads a cell and branches on
its `w`-bit contents or writes a `w`-bit word to a cell. -/
inductive ProbeTree (w : ℕ) (Ans : Type) : Type where
  | done (ans : Ans)
  | read (addr : ℕ) (next : Fin (2 ^ w) → ProbeTree w Ans)
  | write (addr : ℕ) (val : Fin (2 ^ w)) (next : ProbeTree w Ans)

/-- A deterministic dynamic cell-probe data structure with word size `w`,
supporting operations `Op` and returning answers `Ans`. -/
structure CellProbeDS (Op Ans : Type) (w : ℕ) : Type where
  -- Initial memory configuration prior to operation `0`.
  initMem : Mem w
  -- Adaptive probe decision tree assigned to each operation.
  prog : Op → ProbeTree w Ans

/-- Execute a single adaptive probe tree on memory `m`, returning the answer
and updated memory state. -/
def evalTree {w : ℕ} {Ans : Type} : ProbeTree w Ans → Mem w → Ans × Mem w
  | .done ans, m => (ans, m)
  | .read addr next, m => evalTree (next (m addr)) m
  | .write addr val next, m => evalTree next (memUpdate m addr val)

/-- Exact ordered trace of probe events executed by `t` on memory `m`. -/
def treeTrace {w : ℕ} {Ans : Type} : ProbeTree w Ans → Mem w → List (ProbeEvent w)
  | .done _, _ => []
  | .read addr next, m => .read addr (m addr) :: treeTrace (next (m addr)) m
  | .write addr val next, m => .write addr val :: treeTrace next (memUpdate m addr val)

/-- Number of cell probes performed by executing `t` on memory `m`. -/
def treeProbes {w : ℕ} {Ans : Type} (t : ProbeTree w Ans) (m : Mem w) : ℕ :=
  (treeTrace t m).length

/-- Set of cell addresses read by a probe trace. -/
def traceReadSet {w : ℕ} (tr : List (ProbeEvent w)) : Finset ℕ :=
  (tr.filterMap fun e => match e with | .read a _ => some a | .write _ _ => none).toFinset

/-- Set of cell addresses written by a probe trace. -/
def traceWriteSet {w : ℕ} (tr : List (ProbeEvent w)) : Finset ℕ :=
  (tr.filterMap fun e => match e with | .write a _ => some a | .read _ _ => none).toFinset

/-- Set of cell addresses read during execution of `t` on `m`. -/
def treeReadSet {w : ℕ} {Ans : Type} (t : ProbeTree w Ans) (m : Mem w) : Finset ℕ :=
  traceReadSet (treeTrace t m)

/-- Set of cell addresses written during execution of `t` on `m`. -/
def treeWriteSet {w : ℕ} {Ans : Type} (t : ProbeTree w Ans) (m : Mem w) : Finset ℕ :=
  traceWriteSet (treeTrace t m)

/-- Membership in `traceWriteSet` characterizes existence of a write event to `a`. -/
theorem mem_traceWriteSet_iff {w : ℕ} {tr : List (ProbeEvent w)} {a : ℕ} :
    a ∈ traceWriteSet tr ↔ ∃ v, ProbeEvent.write a v ∈ tr := by
  induction tr with
  | nil => simp [traceWriteSet]
  | cons e rest ih =>
    cases e with
    | read b v =>
      change a ∈ traceWriteSet rest ↔ ∃ u, ProbeEvent.write a u ∈ ProbeEvent.read b v :: rest
      simp [ih]
    | write b v =>
      simp only [traceWriteSet, List.filterMap_cons, List.toFinset_cons, Finset.mem_insert,
        List.mem_cons, ProbeEvent.write.injEq]
      constructor
      · rintro (rfl | h)
        · exact ⟨v, Or.inl ⟨rfl, rfl⟩⟩
        · obtain ⟨u, hu⟩ := ih.mp h
          exact ⟨u, Or.inr hu⟩
      · rintro ⟨u, ⟨rfl, rfl⟩ | hu⟩
        · exact Or.inl rfl
        · exact Or.inr (ih.mpr ⟨u, hu⟩)

/-- `traceWriteSet` distributes over list append. -/
theorem traceWriteSet_append {w : ℕ} (tr₁ tr₂ : List (ProbeEvent w)) :
    traceWriteSet (tr₁ ++ tr₂) = traceWriteSet tr₁ ∪ traceWriteSet tr₂ := by
  ext a
  simp only [Finset.mem_union, mem_traceWriteSet_iff, List.mem_append, exists_or]

/-- Any cell address not written in `treeTrace t m` retains its value after `evalTree t m`. -/
theorem evalTree_mem_unchanged_of_not_written {w : ℕ} {Ans : Type}
    (t : ProbeTree w Ans) (m : Mem w) (a : ℕ)
    (h : a ∉ treeWriteSet t m) :
    (evalTree t m).2 a = m a := by
  induction t generalizing m with
  | done ans => rfl
  | read addr next ih =>
    simp only [evalTree]
    apply ih (m addr) m
    simpa [treeWriteSet, treeTrace, traceWriteSet] using h
  | write addr val next ih =>
    simp only [evalTree]
    have h' : a ≠ addr ∧ a ∉ treeWriteSet next (memUpdate m addr val) := by
      simpa [treeWriteSet, treeTrace, traceWriteSet] using h
    rw [ih (memUpdate m addr val) h'.2, memUpdate_other m addr a val h'.1]

/-- Memory state of `ds` after executing the first `t` operations of `ops : Fin N → Op`. -/
def memAt {Op Ans : Type} {w N : ℕ} (ds : CellProbeDS Op Ans w) (ops : Fin N → Op) :
    ℕ → Mem w
  | 0 => ds.initMem
  | t + 1 =>
    if h : t < N then
      (evalTree (ds.prog (ops ⟨t, h⟩)) (memAt ds ops t)).2
    else
      memAt ds ops t

/-- Answer produced by `ds` on operation `t : Fin N` of `ops`. -/
def ansAt {Op Ans : Type} {w N : ℕ} (ds : CellProbeDS Op Ans w) (ops : Fin N → Op)
    (t : Fin N) : Ans :=
  (evalTree (ds.prog (ops t)) (memAt ds ops t.val)).1

/-- Probe trace of `ds` during operation `t : Fin N` of `ops`. -/
def opTrace {Op Ans : Type} {w N : ℕ} (ds : CellProbeDS Op Ans w) (ops : Fin N → Op)
    (t : Fin N) : List (ProbeEvent w) :=
  treeTrace (ds.prog (ops t)) (memAt ds ops t.val)

/-- Number of cell probes performed by `ds` during operation `t : Fin N`. -/
def opProbes {Op Ans : Type} {w N : ℕ} (ds : CellProbeDS Op Ans w) (ops : Fin N → Op)
    (t : Fin N) : ℕ :=
  (opTrace ds ops t).length

/-- Number of read probes performed by `ds` during operation `t : Fin N`. -/
def opReads {Op Ans : Type} {w N : ℕ} (ds : CellProbeDS Op Ans w) (ops : Fin N → Op)
    (t : Fin N) : ℕ :=
  ((opTrace ds ops t).filter ProbeEvent.isRead).length

/-- Total number of cell probes performed by `ds` across all `N` operations in `ops`. -/
def totalProbes {Op Ans : Type} {w N : ℕ} (ds : CellProbeDS Op Ans w) (ops : Fin N → Op) : ℕ :=
  ∑ t : Fin N, opProbes ds ops t

/-- Total number of read probes performed by `ds` across all `N` operations in `ops`. -/
def totalReads {Op Ans : Type} {w N : ℕ} (ds : CellProbeDS Op Ans w) (ops : Fin N → Op) : ℕ :=
  ∑ t : Fin N, opReads ds ops t

/-- Total reads never exceed total probes. -/
theorem totalReads_le_totalProbes {Op Ans : Type} {w N : ℕ}
    (ds : CellProbeDS Op Ans w) (ops : Fin N → Op) :
    totalReads ds ops ≤ totalProbes ds ops := by
  unfold totalReads totalProbes opReads opProbes
  exact Finset.sum_le_sum fun t _ => List.length_filter_le _ _

/-- Memory state at time `t₀` depends only on operations strictly before `t₀`. -/
theorem memAt_eq_of_prefix_eq {Op Ans : Type} {w N : ℕ}
    (ds : CellProbeDS Op Ans w) (ops₁ ops₂ : Fin N → Op) (t₀ : ℕ)
    (hpre : ∀ i : Fin N, i.val < t₀ → ops₁ i = ops₂ i) :
    memAt ds ops₁ t₀ = memAt ds ops₂ t₀ := by
  induction t₀ with
  | zero => rfl
  | succ t ih =>
    simp only [memAt]
    split_ifs with ht
    · have heq : ops₁ ⟨t, ht⟩ = ops₂ ⟨t, ht⟩ := hpre ⟨t, ht⟩ (Nat.lt_succ_self t)
      have hmem : memAt ds ops₁ t = memAt ds ops₂ t :=
        ih fun i hi => hpre i (Nat.lt_succ_of_lt hi)
      rw [heq, hmem]
    · exact ih fun i hi => hpre i (Nat.lt_succ_of_lt hi)

/-- Running a list of operations sequentially from an arbitrary starting memory `m`,
returning the list of answers and the final memory. -/
def runOps {Op Ans : Type} {w : ℕ} (ds : CellProbeDS Op Ans w) :
    List Op → Mem w → List Ans × Mem w
  | [], m => ([], m)
  | op :: rest, m =>
    let r := evalTree (ds.prog op) m
    let r' := runOps ds rest r.2
    (r.1 :: r'.1, r'.2)

/-- Concatenated probe trace of running a list of operations from starting memory `m`. -/
def runTrace {Op Ans : Type} {w : ℕ} (ds : CellProbeDS Op Ans w) :
    List Op → Mem w → List (ProbeEvent w)
  | [], _ => []
  | op :: rest, m =>
    treeTrace (ds.prog op) m ++ runTrace ds rest (evalTree (ds.prog op) m).2

/-- Slice of operations `[lo, lo + len)` from `ops : Fin N → Op` as a list. -/
def sliceOps {Op : Type} {N : ℕ} (ops : Fin N → Op) (lo len : ℕ) (h : lo + len ≤ N) : List Op :=
  (List.finRange len).map fun i => ops ⟨lo + i.val, by omega⟩

/-- Slice of answers `[lo, lo + len)` produced by `ds` on `ops`. -/
def sliceAns {Op Ans : Type} {w N : ℕ} (ds : CellProbeDS Op Ans w) (ops : Fin N → Op)
    (lo len : ℕ) (h : lo + len ≤ N) : List Ans :=
  (List.finRange len).map fun i => ansAt ds ops ⟨lo + i.val, by omega⟩

/-- Concatenated probe trace over the operation interval `[lo, lo + len)`. -/
def sliceTrace {Op Ans : Type} {w N : ℕ} (ds : CellProbeDS Op Ans w) (ops : Fin N → Op)
    (lo len : ℕ) (h : lo + len ≤ N) : List (ProbeEvent w) :=
  (List.finRange len).flatMap fun i => opTrace ds ops ⟨lo + i.val, by omega⟩

/-- Length of `sliceTrace` equals the sum of `opProbes` over the slice. -/
theorem sliceTrace_length {Op Ans : Type} {w N : ℕ}
    (ds : CellProbeDS Op Ans w) (ops : Fin N → Op) (lo len : ℕ) (h : lo + len ≤ N) :
    (sliceTrace ds ops lo len h).length =
      ∑ i : Fin len, opProbes ds ops ⟨lo + i.val, by omega⟩ := by
  unfold sliceTrace opProbes
  rw [List.length_flatMap, ← Fin.sum_univ_def]

/-- `runOps` on `sliceOps` matches `sliceAns` and `memAt` at the end of the slice. -/
theorem runOps_sliceOps {Op Ans : Type} {w N : ℕ}
    (ds : CellProbeDS Op Ans w) (ops : Fin N → Op) (lo len : ℕ) (h : lo + len ≤ N) :
    runOps ds (sliceOps ops lo len h) (memAt ds ops lo) =
      (sliceAns ds ops lo len h, memAt ds ops (lo + len)) := by
  induction len generalizing lo with
  | zero =>
    simp [sliceOps, sliceAns, runOps]
  | succ len ih =>
    have hlo : lo < N := by omega
    have hstep : memAt ds ops (lo + 1) = (evalTree (ds.prog (ops ⟨lo, hlo⟩)) (memAt ds ops lo)).2 := by
      simp [memAt, hlo]
    have h1 : (lo + 1) + len ≤ N := by omega
    have ih' := ih (lo + 1) h1
    have hslice_op : sliceOps ops lo (len + 1) h =
        ops ⟨lo, hlo⟩ :: sliceOps ops (lo + 1) len h1 := by
      unfold sliceOps
      rw [List.finRange_succ, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      dsimp only [Function.comp_apply, Fin.succ_mk]
      exact congrArg ops (Fin.ext (by dsimp; omega))
    have hslice_ans : sliceAns ds ops lo (len + 1) h =
        ansAt ds ops ⟨lo, hlo⟩ :: sliceAns ds ops (lo + 1) len h1 := by
      unfold sliceAns
      rw [List.finRange_succ, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      dsimp only [Function.comp_apply]
      exact congrArg (ansAt ds ops) (Fin.ext (by dsimp; omega))
    rw [hslice_op, hslice_ans, runOps]
    rw [← hstep, ih']
    have hadd : lo + 1 + len = lo + (len + 1) := by omega
    rw [hadd]
    rfl

/-- `runTrace` on `sliceOps` matches `sliceTrace`. -/
theorem runTrace_sliceOps {Op Ans : Type} {w N : ℕ}
    (ds : CellProbeDS Op Ans w) (ops : Fin N → Op) (lo len : ℕ) (h : lo + len ≤ N) :
    runTrace ds (sliceOps ops lo len h) (memAt ds ops lo) =
      sliceTrace ds ops lo len h := by
  induction len generalizing lo with
  | zero =>
    simp [sliceOps, sliceTrace, runTrace]
  | succ len ih =>
    have hlo : lo < N := by omega
    have hstep : memAt ds ops (lo + 1) = (evalTree (ds.prog (ops ⟨lo, hlo⟩)) (memAt ds ops lo)).2 := by
      simp [memAt, hlo]
    have h1 : (lo + 1) + len ≤ N := by omega
    have ih' := ih (lo + 1) h1
    have hslice_op : sliceOps ops lo (len + 1) h =
        ops ⟨lo, hlo⟩ :: sliceOps ops (lo + 1) len h1 := by
      unfold sliceOps
      rw [List.finRange_succ, List.map_cons, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      dsimp only [Function.comp_apply]
      exact congrArg ops (Fin.ext (by dsimp; omega))
    have hslice_tr : sliceTrace ds ops lo (len + 1) h =
        opTrace ds ops ⟨lo, hlo⟩ ++ sliceTrace ds ops (lo + 1) len h1 := by
      unfold sliceTrace
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
      congr 1
      apply List.flatMap_congr
      intro i _
      exact congrArg (opTrace ds ops) (Fin.ext (by dsimp; omega))
    rw [hslice_op, hslice_tr, runTrace, ← hstep, ih']
    rfl

/-- Any cell not written during `runTrace ds ops m` retains its value after `runOps ds ops m`. -/
theorem runOps_mem_unchanged_of_not_written {Op Ans : Type} {w : ℕ}
    (ds : CellProbeDS Op Ans w) (ops : List Op) (m : Mem w) (a : ℕ)
    (h : a ∉ traceWriteSet (runTrace ds ops m)) :
    (runOps ds ops m).2 a = m a := by
  induction ops generalizing m with
  | nil => rfl
  | cons op rest ih =>
    simp only [runTrace, traceWriteSet_append, Finset.mem_union, not_or] at h
    simp only [runOps]
    rw [ih _ h.2]
    exact evalTree_mem_unchanged_of_not_written (ds.prog op) m a h.1

/-- Any cell not written during `sliceTrace ds ops lo len h` retains its value from
`memAt ds ops lo` to `memAt ds ops (lo + len)`. -/
theorem memAt_unchanged_of_not_written_slice {Op Ans : Type} {w N : ℕ}
    (ds : CellProbeDS Op Ans w) (ops : Fin N → Op) (lo len : ℕ) (h : lo + len ≤ N)
    (a : ℕ) (hnot : a ∉ traceWriteSet (sliceTrace ds ops lo len h)) :
    memAt ds ops (lo + len) a = memAt ds ops lo a := by
  have h1 := runOps_sliceOps ds ops lo len h
  have h2 := runTrace_sliceOps ds ops lo len h
  have h3 := runOps_mem_unchanged_of_not_written ds (sliceOps ops lo len h) (memAt ds ops lo) a
    (by rwa [h2])
  have h4 : (runOps ds (sliceOps ops lo len h) (memAt ds ops lo)).2 = memAt ds ops (lo + len) :=
    congrArg Prod.snd h1
  rwa [h4] at h3

/-! ## Section 2: Complete Binary Information Transfer Tree `T_k` -/

/-- Internal node of the complete binary information transfer tree `T_k` of height `k`
over `2 ^ k` operations. Level `0` is the root (half-size `2 ^ (k - 1)`), and level
`k - 1` holds the lowest internal nodes (half-size `1`). -/
structure TreeNode (k : ℕ) : Type where
  -- Depth of the node from the root (`0 ≤ level < k`).
  level : Fin k
  -- Zero-based horizontal index of the node within its level (`0 ≤ idx < 2 ^ level`).
  idx : Fin (2 ^ level.val)
  deriving DecidableEq

/-- Equivalence between `TreeNode k` and the dependent pair `Σ ℓ : Fin k, Fin (2 ^ ℓ.val)`. -/
def treeNodeEquivSigma (k : ℕ) : TreeNode k ≃ Σ ℓ : Fin k, Fin (2 ^ ℓ.val) where
  toFun v := ⟨v.level, v.idx⟩
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (k : ℕ) : Fintype (TreeNode k) :=
  Fintype.ofEquiv (Σ ℓ : Fin k, Fin (2 ^ ℓ.val)) (treeNodeEquivSigma k).symm

/-- Number of leaves in each child (`L(v)` and `R(v)`) of internal node `v`. -/
def TreeNode.half {k : ℕ} (v : TreeNode k) : ℕ :=
  2 ^ (k - 1 - v.level.val)

/-- Block size `2 * v.half = 2 ^ (k - v.level)` covered by node `v`. -/
theorem TreeNode.two_mul_half {k : ℕ} (v : TreeNode k) :
    2 * v.half = 2 ^ (k - v.level.val) := by
  unfold TreeNode.half
  have hle : v.level.val < k := v.level.isLt
  have heq : k - v.level.val = (k - 1 - v.level.val) + 1 := by omega
  rw [heq, pow_succ, mul_comm]

/-- Product of the number of nodes at `v.level` and the block size equals `2 ^ k`. -/
theorem TreeNode.level_mul_block {k : ℕ} (v : TreeNode k) :
    2 ^ v.level.val * (2 * v.half) = 2 ^ k := by
  rw [v.two_mul_half, ← pow_add]
  have hle : v.level.val < k := v.level.isLt
  congr 1
  omega

/-- Start index (inclusive) of the left subtree `L(v)` in `[0, 2 ^ k)`. -/
def TreeNode.leftStart {k : ℕ} (v : TreeNode k) : ℕ :=
  v.idx.val * (2 * v.half)

/-- Midpoint index separating `L(v)` (before) and `R(v)` (at and after). -/
def TreeNode.midPoint {k : ℕ} (v : TreeNode k) : ℕ :=
  v.leftStart + v.half

/-- End index (exclusive) of the right subtree `R(v)` in `[0, 2 ^ k]`. -/
def TreeNode.rightEnd {k : ℕ} (v : TreeNode k) : ℕ :=
  v.midPoint + v.half

/-- `v.rightEnd = (v.idx + 1) * (2 * v.half)`. -/
theorem TreeNode.rightEnd_eq {k : ℕ} (v : TreeNode k) :
    v.rightEnd = (v.idx.val + 1) * (2 * v.half) := by
  unfold TreeNode.rightEnd TreeNode.midPoint TreeNode.leftStart
  ring

/-- `v.rightEnd ≤ 2 ^ k`. -/
theorem TreeNode.rightEnd_le {k : ℕ} (v : TreeNode k) :
    v.rightEnd ≤ 2 ^ k := by
  rw [v.rightEnd_eq, ← v.level_mul_block]
  exact Nat.mul_le_mul_right _ v.idx.isLt

/-- `v.leftStart + v.half ≤ 2 ^ k`. -/
theorem TreeNode.midPoint_le {k : ℕ} (v : TreeNode k) :
    v.leftStart + v.half ≤ 2 ^ k := by
  have h := v.rightEnd_le
  unfold TreeNode.rightEnd TreeNode.midPoint at h
  omega

/-- `v.midPoint + v.half ≤ 2 ^ k`. -/
theorem TreeNode.midPoint_add_half_le {k : ℕ} (v : TreeNode k) :
    v.midPoint + v.half ≤ 2 ^ k :=
  v.rightEnd_le

/-- `v.half` is always positive. -/
theorem TreeNode.half_pos {k : ℕ} (v : TreeNode k) : 0 < v.half :=
  Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))

/-- Predicate asserting that time step `t` lies in the left subtree `L(v)`. -/
def TreeNode.inLeft {k : ℕ} (v : TreeNode k) (t : Fin (2 ^ k)) : Prop :=
  v.leftStart ≤ t.val ∧ t.val < v.midPoint

/-- Predicate asserting that time step `t` lies in the right subtree `R(v)`. -/
def TreeNode.inRight {k : ℕ} (v : TreeNode k) (t : Fin (2 ^ k)) : Prop :=
  v.midPoint ≤ t.val ∧ t.val < v.rightEnd

instance {k : ℕ} (v : TreeNode k) (t : Fin (2 ^ k)) : Decidable (v.inLeft t) :=
  inferInstanceAs (Decidable (_ ∧ _))

instance {k : ℕ} (v : TreeNode k) (t : Fin (2 ^ k)) : Decidable (v.inRight t) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Helper: if `v₁.level < v₂.level`, then `2 * v₂.half` divides `v₁.midPoint`. -/
private theorem block_dvd_midPoint_of_lt_level {k : ℕ} {v₁ v₂ : TreeNode k}
    (hlt : v₁.level.val < v₂.level.val) :
    (2 * v₂.half) ∣ v₁.midPoint := by
  have hdiv : (2 * v₂.half) ∣ v₁.half := by
    rw [v₂.two_mul_half]
    unfold TreeNode.half
    apply Nat.pow_dvd_pow 2
    have h2 : v₂.level.val < k := v₂.level.isLt
    omega
  unfold TreeNode.midPoint TreeNode.leftStart
  exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right hdiv 2) _) hdiv

/-- **LCA Uniqueness (`treeNode_lca_unique`):**
If `t_w ∈ L(v₁) ∩ L(v₂)` and `t_r ∈ R(v₁) ∩ R(v₂)`, then `v₁ = v₂`. -/
theorem treeNode_lca_unique {k : ℕ} {v₁ v₂ : TreeNode k} {t_w t_r : Fin (2 ^ k)}
    (hw₁ : v₁.inLeft t_w) (hr₁ : v₁.inRight t_r)
    (hw₂ : v₂.inLeft t_w) (hr₂ : v₂.inRight t_r) :
    v₁ = v₂ := by
  have hlevel : v₁.level = v₂.level := by
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have hdiv := block_dvd_midPoint_of_lt_level hlt
      obtain ⟨c, hc⟩ := hdiv
      have hBpos : 0 < 2 * v₂.half := Nat.mul_pos (by decide) v₂.half_pos
      have h1 : v₂.idx.val * (2 * v₂.half) ≤ t_w.val := hw₂.1
      have h2 : t_w.val < c * (2 * v₂.half) := by
        have := hw₁.2; rw [hc, mul_comm] at this; exact this
      have h3 : c * (2 * v₂.half) ≤ t_r.val := by
        have := hr₁.1; rw [hc, mul_comm] at this; exact this
      have h4 : t_r.val < (v₂.idx.val + 1) * (2 * v₂.half) := by
        have := hr₂.2; rwa [v₂.rightEnd_eq] at this
      have hlt1 : v₂.idx.val < c :=
        (Nat.mul_lt_mul_right hBpos).mp (lt_of_le_of_lt h1 h2)
      have hlt2 : c < v₂.idx.val + 1 :=
        (Nat.mul_lt_mul_right hBpos).mp (lt_of_le_of_lt h3 h4)
      omega
    · have hdiv := block_dvd_midPoint_of_lt_level hgt
      obtain ⟨c, hc⟩ := hdiv
      have hBpos : 0 < 2 * v₁.half := Nat.mul_pos (by decide) v₁.half_pos
      have h1 : v₁.idx.val * (2 * v₁.half) ≤ t_w.val := hw₁.1
      have h2 : t_w.val < c * (2 * v₁.half) := by
        have := hw₂.2; rw [hc, mul_comm] at this; exact this
      have h3 : c * (2 * v₁.half) ≤ t_r.val := by
        have := hr₂.1; rw [hc, mul_comm] at this; exact this
      have h4 : t_r.val < (v₁.idx.val + 1) * (2 * v₁.half) := by
        have := hr₁.2; rwa [v₁.rightEnd_eq] at this
      have hlt1 : v₁.idx.val < c :=
        (Nat.mul_lt_mul_right hBpos).mp (lt_of_le_of_lt h1 h2)
      have hlt2 : c < v₁.idx.val + 1 :=
        (Nat.mul_lt_mul_right hBpos).mp (lt_of_le_of_lt h3 h4)
      omega
  cases v₁ with | mk l₁ i₁ =>
  cases v₂ with | mk l₂ i₂ =>
  dsimp only at hlevel
  subst hlevel
  have hBpos : 0 < 2 * (TreeNode.mk l₁ i₁).half :=
    Nat.mul_pos (by decide) (TreeNode.mk l₁ i₁).half_pos
  have hsame : (TreeNode.mk l₁ i₂).half = (TreeNode.mk l₁ i₁).half := rfl
  have h1 : i₁.val * (2 * (TreeNode.mk l₁ i₁).half) ≤ t_w.val := hw₁.1
  have h2 : t_w.val < (i₁.val + 1) * (2 * (TreeNode.mk l₁ i₁).half) := by
    have hlt := hw₁.2
    have hle : (TreeNode.mk l₁ i₁).midPoint ≤ (TreeNode.mk l₁ i₁).rightEnd :=
      Nat.le_add_right _ _
    have hre := (TreeNode.mk l₁ i₁).rightEnd_eq
    exact lt_of_lt_of_le hlt (by rwa [hre] at hle)
  have h3 : i₂.val * (2 * (TreeNode.mk l₁ i₁).half) ≤ t_w.val := hw₂.1
  have h4 : t_w.val < (i₂.val + 1) * (2 * (TreeNode.mk l₁ i₁).half) := by
    have hlt := hw₂.2
    have hle : (TreeNode.mk l₁ i₂).midPoint ≤ (TreeNode.mk l₁ i₂).rightEnd :=
      Nat.le_add_right _ _
    have hre := (TreeNode.mk l₁ i₂).rightEnd_eq
    exact lt_of_lt_of_le hlt (by rw [hre] at hle; simpa [hsame] using hle)
  have hi1 : i₁.val < i₂.val + 1 :=
    (Nat.mul_lt_mul_right hBpos).mp (lt_of_le_of_lt h1 h4)
  have hi2 : i₂.val < i₁.val + 1 :=
    (Nat.mul_lt_mul_right hBpos).mp (lt_of_le_of_lt h3 h2)
  have hi : i₁ = i₂ := Fin.ext (by omega)
  subst hi
  rfl

/-- Sum of `v.half` across all internal nodes of `T_k` equals `k * 2 ^ (k - 1)`
(equivalently, `2 * ∑ v, v.half = k * 2 ^ k`). -/
theorem two_mul_sum_treeNode_half (k : ℕ) :
    2 * ∑ v : TreeNode k, v.half = k * 2 ^ k := by
  rw [Finset.mul_sum]
  have heq : ∑ v : TreeNode k, 2 * v.half =
      ∑ ℓ : Fin k, ∑ j : Fin (2 ^ ℓ.val), 2 * (TreeNode.mk ℓ j).half := by
    calc
      ∑ v : TreeNode k, 2 * v.half
          = ∑ p : (Σ ℓ : Fin k, Fin (2 ^ ℓ.val)), 2 * (TreeNode.mk p.1 p.2).half :=
        Fintype.sum_equiv (treeNodeEquivSigma k) _ _ (fun _ => rfl)
      _ = ∑ ℓ : Fin k, ∑ j : Fin (2 ^ ℓ.val), 2 * (TreeNode.mk ℓ j).half :=
        Fintype.sum_sigma (fun p : (Σ ℓ : Fin k, Fin (2 ^ ℓ.val)) => 2 * (TreeNode.mk p.1 p.2).half)
  rw [heq]
  have hinner : ∀ ℓ : Fin k, ∑ j : Fin (2 ^ ℓ.val), 2 * (TreeNode.mk ℓ j).half = 2 ^ k := by
    intro ℓ
    have h0 : 0 < 2 ^ ℓ.val := Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))
    have hconst : ∀ j : Fin (2 ^ ℓ.val),
        2 * (TreeNode.mk ℓ j).half = 2 * (TreeNode.mk ℓ ⟨0, h0⟩).half := fun _ => rfl
    simp_rw [hconst]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    exact (TreeNode.mk ℓ ⟨0, h0⟩).level_mul_block
  simp_rw [hinner]
  simp [Finset.sum_const, smul_eq_mul]

/-- Right subtrees at the same level `ℓ` are pairwise disjoint. -/
theorem level_inRight_disjoint {k : ℕ} {ℓ : Fin k} {j₁ j₂ : Fin (2 ^ ℓ.val)}
    (hne : j₁ ≠ j₂) (t : Fin (2 ^ k)) :
    ¬ ((TreeNode.mk ℓ j₁).inRight t ∧ (TreeNode.mk ℓ j₂).inRight t) := by
  rintro ⟨h₁, h₂⟩
  have hBpos : 0 < 2 * (TreeNode.mk ℓ j₁).half :=
    Nat.mul_pos (by decide) (TreeNode.mk ℓ j₁).half_pos
  have ha1 : j₁.val * (2 * (TreeNode.mk ℓ j₁).half) ≤ t.val :=
    le_trans (Nat.le_add_right _ _) h₁.1
  have hb1 : t.val < (j₁.val + 1) * (2 * (TreeNode.mk ℓ j₁).half) := by
    have := h₁.2; rwa [(TreeNode.mk ℓ j₁).rightEnd_eq] at this
  have ha2 : j₂.val * (2 * (TreeNode.mk ℓ j₁).half) ≤ t.val :=
    le_trans (Nat.le_add_right _ _) h₂.1
  have hb2 : t.val < (j₂.val + 1) * (2 * (TreeNode.mk ℓ j₁).half) := by
    have := h₂.2; rwa [(TreeNode.mk ℓ j₂).rightEnd_eq] at this
  have h12 : j₁.val < j₂.val + 1 :=
    (Nat.mul_lt_mul_right hBpos).mp (lt_of_le_of_lt ha1 hb2)
  have h21 : j₂.val < j₁.val + 1 :=
    (Nat.mul_lt_mul_right hBpos).mp (lt_of_le_of_lt ha2 hb1)
  exact hne (Fin.ext (by omega))

/-! ## Section 3: Information Transfer Sets & Double-Counting Identity -/

/-- Concatenated probe trace of `L(v)`. -/
def traceInL {Op Ans : Type} {w k : ℕ} (ds : CellProbeDS Op Ans w)
    (ops : Fin (2 ^ k) → Op) (v : TreeNode k) : List (ProbeEvent w) :=
  sliceTrace ds ops v.leftStart v.half v.midPoint_le

/-- Concatenated probe trace of `R(v)`. -/
def traceInR {Op Ans : Type} {w k : ℕ} (ds : CellProbeDS Op Ans w)
    (ops : Fin (2 ^ k) → Op) (v : TreeNode k) : List (ProbeEvent w) :=
  sliceTrace ds ops v.midPoint v.half v.midPoint_add_half_le

/-- Operations executed in `R(v)` as a list. -/
def opsInR {Op : Type} {k : ℕ} (ops : Fin (2 ^ k) → Op) (v : TreeNode k) : List Op :=
  sliceOps ops v.midPoint v.half v.midPoint_add_half_le

/-- Answers produced during `R(v)` as a list. -/
def answersInR {Op Ans : Type} {w k : ℕ} (ds : CellProbeDS Op Ans w)
    (ops : Fin (2 ^ k) → Op) (v : TreeNode k) : List Ans :=
  sliceAns ds ops v.midPoint v.half v.midPoint_add_half_le

/-- Number of cell probes performed during `R(v)`. -/
def probesInR {Op Ans : Type} {w k : ℕ} (ds : CellProbeDS Op Ans w)
    (ops : Fin (2 ^ k) → Op) (v : TreeNode k) : ℕ :=
  (traceInR ds ops v).length

/-- Set of cell addresses written during `L(v)`. -/
def writtenInL {Op Ans : Type} {w k : ℕ} (ds : CellProbeDS Op Ans w)
    (ops : Fin (2 ^ k) → Op) (v : TreeNode k) : Finset ℕ :=
  traceWriteSet (traceInL ds ops v)

/-- Sum of `probesInR` across all nodes at a single level `ℓ` is at most `totalProbes`. -/
theorem sum_probesInR_level_le {Op Ans : Type} {w k : ℕ}
    (ds : CellProbeDS Op Ans w) (ops : Fin (2 ^ k) → Op) (ℓ : Fin k) :
    ∑ j : Fin (2 ^ ℓ.val), probesInR ds ops ⟨ℓ, j⟩ ≤ totalProbes ds ops := by
  have hrewrite : ∀ j : Fin (2 ^ ℓ.val),
      probesInR ds ops ⟨ℓ, j⟩ =
        ∑ t ∈ Finset.univ.filter (fun t : Fin (2 ^ k) => (TreeNode.mk ℓ j).inRight t),
          opProbes ds ops t := by
    intro j
    unfold probesInR traceInR
    rw [sliceTrace_length]
    symm
    refine Finset.sum_bij (fun (t : Fin (2 ^ k)) (ht : t ∈ Finset.univ.filter _) =>
        ⟨t.val - (TreeNode.mk ℓ j).midPoint, by
          have ht' : (TreeNode.mk ℓ j).inRight t := (Finset.mem_filter.mp ht).2
          unfold TreeNode.inRight TreeNode.rightEnd at ht'
          omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro t₁ ht₁ t₂ ht₂ heq
      have h1 : (TreeNode.mk ℓ j).inRight t₁ := (Finset.mem_filter.mp ht₁).2
      have h2 : (TreeNode.mk ℓ j).inRight t₂ := (Finset.mem_filter.mp ht₂).2
      unfold TreeNode.inRight at h1 h2
      have hv := congrArg Fin.val heq
      dsimp only at hv
      exact Fin.ext (by omega)
    · intro i _
      refine ⟨⟨(TreeNode.mk ℓ j).midPoint + i.val, by
        have := (TreeNode.mk ℓ j).midPoint_add_half_le; omega⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ⟨Nat.le_add_right _ _, by dsimp only; unfold TreeNode.rightEnd; omega⟩⟩
      · ext; dsimp; omega
    · intro t ht
      have ht' : (TreeNode.mk ℓ j).inRight t := (Finset.mem_filter.mp ht).2
      unfold TreeNode.inRight at ht'
      congr 1
      ext
      dsimp
      omega
  simp_rw [hrewrite]
  rw [← Finset.sum_biUnion]
  · exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  · intro j₁ _ j₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro t ht₁ ht₂
    exact level_inRight_disjoint hne t
      ⟨(Finset.mem_filter.mp ht₁).2, (Finset.mem_filter.mp ht₂).2⟩

/-- Extract the list of first-fresh-read transfer events `(stepIdx, addr, val)` from
a trace `tr` given write-set `W`, already-touched set `seen`, and starting step `step`. -/
def extractTransferEvents {w : ℕ} (W seen : Finset ℕ) (step : ℕ) :
    List (ProbeEvent w) → List (ℕ × ℕ × Fin (2 ^ w))
  | [] => []
  | .write a _ :: rest => extractTransferEvents W (insert a seen) (step + 1) rest
  | .read a val :: rest =>
    if a ∈ W ∧ a ∉ seen then
      (step, a, val) :: extractTransferEvents W (insert a seen) (step + 1) rest
    else
      extractTransferEvents W seen (step + 1) rest

/-- Full list of transfer events `(stepIdx, addr, val)` for internal node `v`. -/
def nodeTransferEvents {Op Ans : Type} {w k : ℕ} (ds : CellProbeDS Op Ans w)
    (ops : Fin (2 ^ k) → Op) (v : TreeNode k) : List (ℕ × ℕ × Fin (2 ^ w)) :=
  extractTransferEvents (writtenInL ds ops v) ∅ 0 (traceInR ds ops v)

/-- **Information Transfer Set `IT(v)`:** the set of cell addresses written during `L(v)`
and read during `R(v)` prior to being overwritten in `R(v)`. -/
def infoTransferSet {Op Ans : Type} {w k : ℕ} (ds : CellProbeDS Op Ans w)
    (ops : Fin (2 ^ k) → Op) (v : TreeNode k) : Finset ℕ :=
  ((nodeTransferEvents ds ops v).map fun p => p.2.1).toFinset

/-- **Space-Independent Read-Index Encoding:** list of `(stepIdx, val)` pairs recording
which probe steps inside `R(v)` perform the first fresh read of a cell in `IT(v)`,
together with the `w`-bit word read. Contains zero cell addresses. -/
def readIndexEncoding {Op Ans : Type} {w k : ℕ} (ds : CellProbeDS Op Ans w)
    (ops : Fin (2 ^ k) → Op) (v : TreeNode k) : List (ℕ × Fin (2 ^ w)) :=
  (nodeTransferEvents ds ops v).map fun p => (p.1, p.2.2)

/-- Every extracted triple `(s, a, val)` satisfies `a ∈ W`, `a ∉ seen`, and
`step ≤ s < step + tr.length`. -/
theorem extractTransferEvents_mem_spec {w : ℕ} (W seen : Finset ℕ) (step : ℕ)
    (tr : List (ProbeEvent w)) {s a : ℕ} {val : Fin (2 ^ w)}
    (hmem : (s, a, val) ∈ extractTransferEvents W seen step tr) :
    a ∈ W ∧ a ∉ seen ∧ step ≤ s ∧ s < step + tr.length ∧
      tr[s - step]? = some (.read a val) ∧
      (∀ i, i < s - step → ∀ u, tr[i]? ≠ some (.write a u)) := by
  induction tr generalizing seen step with
  | nil => simp [extractTransferEvents] at hmem
  | cons e rest ih =>
    cases e with
    | write b u =>
      simp only [extractTransferEvents] at hmem
      obtain ⟨hW, hns, hge, hlt, hget, hnowr⟩ := ih (insert b seen) (step + 1) hmem
      have hab : a ≠ b := fun heq => hns (by subst heq; exact Finset.mem_insert_self _ _)
      have hns' : a ∉ seen := fun h => hns (Finset.mem_insert_of_mem h)
      refine ⟨hW, hns', by omega, by simp; omega, ?_, ?_⟩
      · have hpos : s - step = (s - (step + 1)) + 1 := by omega
        rw [hpos]
        exact hget
      · intro i hi v'
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, ne_eq, Option.some.injEq, ProbeEvent.write.injEq]
          rintro ⟨hba, _⟩
          exact hab hba.symm
        | succ i' =>
          simp only [List.getElem?_cons_succ]
          exact hnowr i' (by omega) v'
    | read b u =>
      simp only [extractTransferEvents] at hmem
      split_ifs at hmem with hcond
      · simp only [List.mem_cons, Prod.mk.injEq] at hmem
        rcases hmem with ⟨rfl, rfl, rfl⟩ | htail
        · refine ⟨hcond.1, hcond.2, le_refl _, by simp, by simp, ?_⟩
          intro i hi; omega
        · obtain ⟨hW, hns, hge, hlt, hget, hnowr⟩ := ih (insert b seen) (step + 1) htail
          have hns' : a ∉ seen := fun h => hns (Finset.mem_insert_of_mem h)
          refine ⟨hW, hns', by omega, by simp; omega, ?_, ?_⟩
          · have hpos : s - step = (s - (step + 1)) + 1 := by omega
            rw [hpos]
            exact hget
          · intro i hi v'
            cases i with
            | zero => simp
            | succ i' =>
              simp only [List.getElem?_cons_succ]
              exact hnowr i' (by omega) v'
      · obtain ⟨hW, hns, hge, hlt, hget, hnowr⟩ := ih seen (step + 1) hmem
        refine ⟨hW, hns, by omega, by simp; omega, ?_, ?_⟩
        · have hpos : s - step = (s - (step + 1)) + 1 := by omega
          rw [hpos]
          exact hget
        · intro i hi v'
          cases i with
          | zero => simp
          | succ i' =>
            simp only [List.getElem?_cons_succ]
            exact hnowr i' (by omega) v'

/-- Extracted transfer events have strictly increasing step indices. -/
theorem extractTransferEvents_pairwise_lt {w : ℕ} (W seen : Finset ℕ) (step : ℕ)
    (tr : List (ProbeEvent w)) :
    ((extractTransferEvents W seen step tr).map Prod.fst).Pairwise (· < ·) := by
  induction tr generalizing seen step with
  | nil => simp [extractTransferEvents]
  | cons e rest ih =>
    cases e with
    | write b u =>
      simpa [extractTransferEvents] using ih (insert b seen) (step + 1)
    | read b u =>
      simp only [extractTransferEvents]
      split_ifs with hcond
      · simp only [List.map_cons, List.pairwise_cons]
        refine ⟨?_, ih (insert b seen) (step + 1)⟩
        intro s' hs'
        rw [List.mem_map] at hs'
        obtain ⟨⟨s, a, val⟩, hmem, rfl⟩ := hs'
        have hspec := extractTransferEvents_mem_spec W (insert b seen) (step + 1) rest hmem
        omega
      · exact ih seen (step + 1)

/-- Extracted transfer events have pairwise distinct cell addresses. -/
theorem extractTransferEvents_addrs_nodup {w : ℕ} (W seen : Finset ℕ) (step : ℕ)
    (tr : List (ProbeEvent w)) :
    ((extractTransferEvents W seen step tr).map fun p => p.2.1).Nodup := by
  induction tr generalizing seen step with
  | nil => simp [extractTransferEvents]
  | cons e rest ih =>
    cases e with
    | write b u =>
      simpa [extractTransferEvents] using ih (insert b seen) (step + 1)
    | read b u =>
      simp only [extractTransferEvents]
      split_ifs with hcond
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih (insert b seen) (step + 1)⟩
        intro hmem
        rw [List.mem_map] at hmem
        obtain ⟨⟨s, a, val⟩, hmem', heq⟩ := hmem
        dsimp only at heq
        subst heq
        have hspec := extractTransferEvents_mem_spec W (insert a seen) (step + 1) rest hmem'
        exact hspec.2.1 (Finset.mem_insert_self _ _)
      · exact ih seen (step + 1)

/-- The length of `nodeTransferEvents` equals `(infoTransferSet ds ops v).card`. -/
theorem nodeTransferEvents_length_eq_card {Op Ans : Type} {w k : ℕ}
    (ds : CellProbeDS Op Ans w) (ops : Fin (2 ^ k) → Op) (v : TreeNode k) :
    (nodeTransferEvents ds ops v).length = (infoTransferSet ds ops v).card := by
  unfold infoTransferSet nodeTransferEvents
  rw [List.toFinset_card_of_nodup (extractTransferEvents_addrs_nodup _ _ _ _), List.length_map]

/-- The length of `readIndexEncoding` equals `(infoTransferSet ds ops v).card`. -/
theorem readIndexEncoding_length_eq_card {Op Ans : Type} {w k : ℕ}
    (ds : CellProbeDS Op Ans w) (ops : Fin (2 ^ k) → Op) (v : TreeNode k) :
    (readIndexEncoding ds ops v).length = (infoTransferSet ds ops v).card := by
  unfold readIndexEncoding
  rw [List.length_map, nodeTransferEvents_length_eq_card]

/-- `(infoTransferSet ds ops v).card ≤ probesInR ds ops v`. -/
theorem infoTransferSet_card_le_probesInR {Op Ans : Type} {w k : ℕ}
    (ds : CellProbeDS Op Ans w) (ops : Fin (2 ^ k) → Op) (v : TreeNode k) :
    (infoTransferSet ds ops v).card ≤ probesInR ds ops v := by
  rw [← nodeTransferEvents_length_eq_card]
  unfold nodeTransferEvents probesInR
  have hle : ∀ (W seen : Finset ℕ) (step : ℕ) (tr : List (ProbeEvent w)),
      (extractTransferEvents W seen step tr).length ≤ tr.length := by
    intro W seen step tr
    induction tr generalizing seen step with
    | nil => simp [extractTransferEvents]
    | cons e rest ih =>
      cases e with
      | write b u =>
        simp only [extractTransferEvents, List.length_cons]
        exact Nat.le_succ_of_le (ih _ _)
      | read b u =>
        simp only [extractTransferEvents, List.length_cons]
        split_ifs
        · simp only [List.length_cons]
          exact Nat.succ_le_succ (ih _ _)
        · exact Nat.le_succ_of_le (ih _ _)
  exact hle _ _ _ _

/-- Full concatenated probe trace across all `2 ^ k` operations. -/
def fullTrace {Op Ans : Type} {w k : ℕ} (ds : CellProbeDS Op Ans w)
    (ops : Fin (2 ^ k) → Op) : List (ProbeEvent w) :=
  sliceTrace ds ops 0 (2 ^ k) (by simp)

/-- Prefix probe count before operation `t` (`t ≤ 2 ^ k`). -/
def prefixProbes {Op Ans : Type} {w N : ℕ} (ds : CellProbeDS Op Ans w)
    (ops : Fin N → Op) (t : ℕ) (h : t ≤ N) : ℕ :=
  (sliceTrace ds ops 0 t (by omega)).length

/-- Congruence lemma for `sliceTrace` when start and length agree. -/
theorem sliceTrace_congr {Op Ans : Type} {w N : ℕ}
    (ds : CellProbeDS Op Ans w) (ops : Fin N → Op)
    {lo₁ lo₂ len₁ len₂ : ℕ} (h₁ : lo₁ + len₁ ≤ N) (h₂ : lo₂ + len₂ ≤ N)
    (hlo : lo₁ = lo₂) (hlen : len₁ = len₂) :
    sliceTrace ds ops lo₁ len₁ h₁ = sliceTrace ds ops lo₂ len₂ h₂ := by
  subst hlo
  subst hlen
  rfl

/-- Splitting `sliceTrace` at an intermediate offset. -/
theorem sliceTrace_split {Op Ans : Type} {w N : ℕ}
    (ds : CellProbeDS Op Ans w) (ops : Fin N → Op) (lo a b : ℕ) (h : lo + (a + b) ≤ N) :
    sliceTrace ds ops lo (a + b) h =
      sliceTrace ds ops lo a (by omega) ++ sliceTrace ds ops (lo + a) b (by omega) := by
  induction a generalizing lo with
  | zero =>
    have hnil : sliceTrace ds ops lo 0 (by omega) = [] := by simp [sliceTrace]
    rw [hnil, List.nil_append]
    exact sliceTrace_congr ds ops h (by omega) (by omega) (by omega)
  | succ a ih =>
    have hlo : lo < N := by omega
    have h1 : lo + 1 + (a + b) ≤ N := by omega
    have hrec : ∀ (len : ℕ) (hl : lo + (len + 1) ≤ N),
        sliceTrace ds ops lo (len + 1) hl =
          opTrace ds ops ⟨lo, by omega⟩ ++ sliceTrace ds ops (lo + 1) len (by omega) := by
      intro len hl
      unfold sliceTrace
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
      congr 1
      apply List.flatMap_congr
      intro i _
      congr 1
      ext
      dsimp
      omega
    have hsum : a + 1 + b = (a + b) + 1 := by omega
    have hleft : sliceTrace ds ops lo (a + 1 + b) h =
        opTrace ds ops ⟨lo, hlo⟩ ++ sliceTrace ds ops (lo + 1) (a + b) h1 :=
      (sliceTrace_congr ds ops h (by omega) rfl hsum).trans (hrec (a + b) (by omega))
    rw [hleft, ih (lo + 1) h1, hrec a (by omega), List.append_assoc]
    congr 2
    have hidx : lo + (a + 1) = lo + 1 + a := by omega
    unfold sliceTrace
    apply List.flatMap_congr
    intro i _
    congr 1
    ext
    dsimp
    omega

/-- Total length of `fullTrace` equals `totalProbes ds ops`. -/
theorem fullTrace_length {Op Ans : Type} {w k : ℕ}
    (ds : CellProbeDS Op Ans w) (ops : Fin (2 ^ k) → Op) :
    (fullTrace ds ops).length = totalProbes ds ops := by
  unfold fullTrace totalProbes
  rw [sliceTrace_length]
  refine Finset.sum_congr rfl fun t _ => ?_
  congr 1
  ext
  simp

/-- Relating an index inside `sliceTrace ds ops lo len h` to the corresponding index in `fullTrace`. -/
theorem fullTrace_getElem?_offset {Op Ans : Type} {w k : ℕ}
    (ds : CellProbeDS Op Ans w) (ops : Fin (2 ^ k) → Op)
    (lo len : ℕ) (h : lo + len ≤ 2 ^ k) (s : ℕ) (hs : s < (sliceTrace ds ops lo len h).length) :
    (fullTrace ds ops)[prefixProbes ds ops lo (by omega) + s]? =
      (sliceTrace ds ops lo len h)[s]? := by
  have h1 : fullTrace ds ops =
      sliceTrace ds ops 0 (lo + len) (by omega) ++
        sliceTrace ds ops (lo + len) (2 ^ k - (lo + len)) (by omega) := by
    have hsp := sliceTrace_split ds ops 0 (lo + len) (2 ^ k - (lo + len)) (by omega)
    have heq : lo + len + (2 ^ k - (lo + len)) = 2 ^ k := by omega
    unfold fullTrace
    simpa [heq] using hsp
  have h2 : sliceTrace ds ops 0 (lo + len) (by omega) =
      sliceTrace ds ops 0 lo (by omega) ++ sliceTrace ds ops lo len (by omega) := by
    have hsp := sliceTrace_split ds ops 0 lo len (by omega)
    simpa using hsp
  rw [h1, h2, List.append_assoc]
  unfold prefixProbes
  rw [List.getElem?_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]
  exact List.getElem?_append_left hs

/-- Every global index `g < (fullTrace ds ops).length` lies in a unique operation `t : Fin (2^k)`
with `prefixProbes ds ops t ≤ g < prefixProbes ds ops (t + 1)`. -/
theorem exists_op_of_global_idx {Op Ans : Type} {w k : ℕ}
    (ds : CellProbeDS Op Ans w) (ops : Fin (2 ^ k) → Op)
    (g : ℕ) (hg : g < (fullTrace ds ops).length) :
    ∃ t : Fin (2 ^ k),
      prefixProbes ds ops t.val (Nat.le_of_lt t.isLt) ≤ g ∧
      g < prefixProbes ds ops (t.val + 1) t.isLt := by
  have haux : ∀ (n : ℕ) (hn : n ≤ 2 ^ k), g < prefixProbes ds ops n hn →
      ∃ t : Fin (2 ^ k), t.val < n ∧
        prefixProbes ds ops t.val (Nat.le_of_lt t.isLt) ≤ g ∧
        g < prefixProbes ds ops (t.val + 1) t.isLt := by
    intro n
    induction n with
    | zero =>
      intro hn hlt
      simp [prefixProbes, sliceTrace] at hlt
    | succ n ih =>
      intro hn hlt
      by_cases hprev : g < prefixProbes ds ops n (by omega)
      · obtain ⟨t, ht1, ht2, ht3⟩ := ih (by omega) hprev
        exact ⟨t, Nat.lt_succ_of_lt ht1, ht2, ht3⟩
      · refine ⟨⟨n, hn⟩, Nat.lt_succ_self n, Nat.le_of_not_lt hprev, hlt⟩
  obtain ⟨t, _, ht1, ht2⟩ := haux (2 ^ k) (le_refl _) hg
  exact ⟨t, ht1, ht2⟩

/-- `prefixProbes` is monotone in its argument. -/
theorem prefixProbes_mono {Op Ans : Type} {w N : ℕ}
    (ds : CellProbeDS Op Ans w) (ops : Fin N → Op) {a b : ℕ} (hab : a ≤ b) (hb : b ≤ N) :
    prefixProbes ds ops a (le_trans hab hb) ≤ prefixProbes ds ops b hb := by
  unfold prefixProbes
  have hsp := sliceTrace_split ds ops 0 a (b - a) (by omega)
  have heq : a + (b - a) = b := by omega
  have hlen : (sliceTrace ds ops 0 b (by omega)).length =
      (sliceTrace ds ops 0 a (by omega)).length +
        (sliceTrace ds ops a (b - a) (by omega)).length := by
    have htr : sliceTrace ds ops 0 b (by omega) =
        sliceTrace ds ops 0 a (by omega) ++ sliceTrace ds ops a (b - a) (by omega) := by
      simpa [heq] using hsp
    rw [htr, List.length_append]
  omega

/-- If `prefixProbes ds ops a ≤ g < prefixProbes ds ops b` and `t` is the operation
owning `g`, then `a ≤ t.val < b`. -/
theorem op_bounds_of_prefixProbes {Op Ans : Type} {w N : ℕ}
    (ds : CellProbeDS Op Ans w) (ops : Fin N → Op) {a b g : ℕ} {t : Fin N}
    (ha : a ≤ N) (hb : b ≤ N)
    (ha_g : prefixProbes ds ops a ha ≤ g)
    (hg_b : g < prefixProbes ds ops b hb)
    (ht1 : prefixProbes ds ops t.val (Nat.le_of_lt t.isLt) ≤ g)
    (ht2 : g < prefixProbes ds ops (t.val + 1) t.isLt) :
    a ≤ t.val ∧ t.val < b := by
  constructor
  · by_contra hlt
    have hle : t.val + 1 ≤ a := by omega
    have hm := prefixProbes_mono ds ops hle ha
    omega
  · by_contra hge
    have hle : b ≤ t.val := by omega
    have hm := prefixProbes_mono ds ops hle (Nat.le_of_lt t.isLt)
    omega

/-- **Fundamental Disjointness / Double-Counting Identity (`pd06_info_transfer_sum_le_probes`):**
Every information transfer element `(v, a)` with `a ∈ IT(v)` maps injectively to a
distinct read event in the global execution trace. Consequently,
`∑ v : TreeNode k, |IT(v)| ≤ totalReads ds ops ≤ totalProbes ds ops`. -/
theorem pd06_info_transfer_sum_le_reads {Op Ans : Type} {w k : ℕ}
    (ds : CellProbeDS Op Ans w) (ops : Fin (2 ^ k) → Op) :
    ∑ v : TreeNode k, (infoTransferSet ds ops v).card ≤ totalReads ds ops := by
  -- Map each `(v, i : Fin (nodeTransferEvents ds ops v).length)` to a global index `g`
  -- in `Fin (fullTrace ds ops).length` whose event is a `.read`.
  let readIndices : Finset (Fin (fullTrace ds ops).length) :=
    Finset.univ.filter fun g => ((fullTrace ds ops)[g.val]).isRead
  have hread_card : readIndices.card = totalReads ds ops := by
    have hcount : readIndices.card = ((fullTrace ds ops).filter ProbeEvent.isRead).length := by
      have h1 : ∀ (L : List (ProbeEvent w)),
          (Finset.univ.filter (fun g : Fin L.length => (L[g.val]).isRead)).card =
            (L.filter ProbeEvent.isRead).length := by
        intro L
        induction L with
        | nil => simp
        | cons e rest ih =>
          rw [Finset.card_filter, List.filter_cons]
          have hsum : ∑ g : Fin (e :: rest).length, (if ((e :: rest)[g.val]).isRead then 1 else 0) =
              (if e.isRead then 1 else 0) +
                ∑ g : Fin rest.length, (if (rest[g.val]).isRead then 1 else 0) :=
            Fin.sum_univ_succ (fun g : Fin (rest.length + 1) =>
              if ((e :: rest)[g.val]).isRead then 1 else 0)
          rw [hsum, ← Finset.card_filter, ih]
          by_cases he : e.isRead
          · simp [he, Nat.add_comm]
          · simp [he]
      exact h1 (fullTrace ds ops)
    rw [hcount]
    unfold fullTrace sliceTrace totalReads opReads
    rw [List.filter_flatMap, List.length_flatMap, ← Fin.sum_univ_def]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 2
    ext
    simp
  rw [← hread_card]
  have hsum_eq : ∑ v : TreeNode k, (infoTransferSet ds ops v).card =
      Fintype.card (Σ v : TreeNode k, Fin (nodeTransferEvents ds ops v).length) := by
    rw [Fintype.card_sigma]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Fintype.card_fin, nodeTransferEvents_length_eq_card]
  rw [hsum_eq]
  -- Construct the injection from `Σ v, Fin (nodeTransferEvents v).length` into `readIndices`.
  let f : (Σ v : TreeNode k, Fin (nodeTransferEvents ds ops v).length) →
      Fin (fullTrace ds ops).length := fun ⟨v, i⟩ =>
    let ev := (nodeTransferEvents ds ops v)[i.val]
    have hmem : ev ∈ nodeTransferEvents ds ops v := List.getElem_mem i.isLt
    have hspec := extractTransferEvents_mem_spec _ _ 0 _ hmem
    have hbound : prefixProbes ds ops v.midPoint (by have := v.midPoint_le; unfold TreeNode.midPoint; omega) +
        ev.1 < (fullTrace ds ops).length := by
      have hlen_le : prefixProbes ds ops v.midPoint (by have := v.midPoint_le; unfold TreeNode.midPoint; omega) +
          (traceInR ds ops v).length ≤ (fullTrace ds ops).length := by
        have h1 : prefixProbes ds ops v.midPoint (by have := v.midPoint_le; unfold TreeNode.midPoint; omega) +
            (traceInR ds ops v).length =
            prefixProbes ds ops v.rightEnd v.rightEnd_le := by
          unfold prefixProbes traceInR TreeNode.rightEnd
          have hsp := sliceTrace_split ds ops 0 v.midPoint v.half
            (by have := v.midPoint_add_half_le; omega)
          have hcongr := sliceTrace_congr ds ops (lo₁ := 0 + v.midPoint) (lo₂ := v.midPoint)
            (len₁ := v.half) (len₂ := v.half) (by have := v.midPoint_add_half_le; omega)
            v.midPoint_add_half_le (Nat.zero_add _) rfl
          rw [hsp, hcongr, List.length_append]
        rw [h1]
        exact prefixProbes_mono ds ops v.rightEnd_le (le_refl _)
      have hlt : ev.1 < (traceInR ds ops v).length := by simpa using hspec.2.2.2.1
      omega
    ⟨prefixProbes ds ops v.midPoint (by have := v.midPoint_le; unfold TreeNode.midPoint; omega) + ev.1,
      hbound⟩
  have hf_mem : ∀ x, f x ∈ readIndices := by
    rintro ⟨v, i⟩
    simp only [readIndices, Finset.mem_filter, Finset.mem_univ, true_and]
    let ev := (nodeTransferEvents ds ops v)[i.val]
    have hmem : ev ∈ nodeTransferEvents ds ops v := List.getElem_mem i.isLt
    have hspec := extractTransferEvents_mem_spec _ _ 0 _ hmem
    have hlt : ev.1 < (traceInR ds ops v).length := by simpa using hspec.2.2.2.1
    have hget := fullTrace_getElem?_offset ds ops v.midPoint v.half v.midPoint_add_half_le ev.1 hlt
    have hspec_get : (traceInR ds ops v)[ev.1]? = some (.read ev.2.1 ev.2.2) := by
      simpa [ev] using hspec.2.2.2.2.1
    have hget' : (fullTrace ds ops)[(f ⟨v, i⟩).val]? = some (.read ev.2.1 ev.2.2) := by
      exact hget.trans hspec_get
    rw [List.getElem?_eq_getElem (f ⟨v, i⟩).isLt] at hget'
    have heq := Option.some.inj hget'
    rw [heq]
    rfl
  have hf_inj : Function.Injective f := by
    rintro ⟨v₁, i₁⟩ ⟨v₂, i₂⟩ hfeq
    let ev₁ := (nodeTransferEvents ds ops v₁)[i₁.val]
    let ev₂ := (nodeTransferEvents ds ops v₂)[i₂.val]
    have hmem₁ : ev₁ ∈ nodeTransferEvents ds ops v₁ := List.getElem_mem i₁.isLt
    have hmem₂ : ev₂ ∈ nodeTransferEvents ds ops v₂ := List.getElem_mem i₂.isLt
    have hspec₁ := extractTransferEvents_mem_spec _ _ 0 _ hmem₁
    have hspec₂ := extractTransferEvents_mem_spec _ _ 0 _ hmem₂
    have hlt₁ : ev₁.1 < (traceInR ds ops v₁).length := by simpa using hspec₁.2.2.2.1
    have hlt₂ : ev₂.1 < (traceInR ds ops v₂).length := by simpa using hspec₂.2.2.2.1
    set g := (f ⟨v₁, i₁⟩).val
    have hg_eq : g = (f ⟨v₂, i₂⟩).val := congrArg Fin.val hfeq
    have hg_lt : g < (fullTrace ds ops).length := (f ⟨v₁, i₁⟩).isLt
    -- Extract the read address `a` at global index `g` (must agree for both `ev₁` and `ev₂`).
    have hget₁ : (fullTrace ds ops)[g]? = some (.read ev₁.2.1 ev₁.2.2) := by
      have h := fullTrace_getElem?_offset ds ops v₁.midPoint v₁.half v₁.midPoint_add_half_le ev₁.1 hlt₁
      have hs1 : (traceInR ds ops v₁)[ev₁.1]? = some (.read ev₁.2.1 ev₁.2.2) := by
        simpa [ev₁] using hspec₁.2.2.2.2.1
      exact h.trans hs1
    have hget₂ : (fullTrace ds ops)[g]? = some (.read ev₂.2.1 ev₂.2.2) := by
      have h := fullTrace_getElem?_offset ds ops v₂.midPoint v₂.half v₂.midPoint_add_half_le ev₂.1 hlt₂
      have hs2 : (traceInR ds ops v₂)[ev₂.1]? = some (.read ev₂.2.1 ev₂.2.2) := by
        simpa [ev₂] using hspec₂.2.2.2.2.1
      rw [hg_eq]
      exact h.trans hs2
    have ha_eq : ev₁.2.1 = ev₂.2.1 := by
      rw [hget₁] at hget₂
      injection hget₂ with h1
      injection h1
    set a := ev₁.2.1
    -- Find the operation `t_r` owning global index `g`.
    obtain ⟨t_r, htr1, htr2⟩ := exists_op_of_global_idx ds ops g hg_lt
    -- Show `v₁.inRight t_r` and `v₂.inRight t_r`.
    have hright : ∀ (v : TreeNode k) (s : ℕ) (hs : s < (traceInR ds ops v).length),
        prefixProbes ds ops v.midPoint (by have := v.midPoint_le; unfold TreeNode.midPoint; omega) + s = g →
        v.inRight t_r := by
      intro v s hs hsg
      have hmid_le : prefixProbes ds ops v.midPoint
          (by have := v.midPoint_le; unfold TreeNode.midPoint; omega) ≤ g := by omega
      have hlt_end : g < prefixProbes ds ops v.rightEnd v.rightEnd_le := by
        have hsum : prefixProbes ds ops v.midPoint
            (by have := v.midPoint_le; unfold TreeNode.midPoint; omega) + (traceInR ds ops v).length =
            prefixProbes ds ops v.rightEnd v.rightEnd_le := by
          unfold prefixProbes traceInR TreeNode.rightEnd
          have hsp := sliceTrace_split ds ops 0 v.midPoint v.half
            (by have := v.midPoint_add_half_le; omega)
          have hcongr := sliceTrace_congr ds ops (lo₁ := 0 + v.midPoint) (lo₂ := v.midPoint)
            (len₁ := v.half) (len₂ := v.half) (by have := v.midPoint_add_half_le; omega)
            v.midPoint_add_half_le (Nat.zero_add _) rfl
          rw [hsp, hcongr, List.length_append]
        omega
      exact op_bounds_of_prefixProbes ds ops
        (by have := v.midPoint_le; unfold TreeNode.midPoint; omega) v.rightEnd_le hmid_le hlt_end htr1 htr2
    have hr₁ : v₁.inRight t_r := hright v₁ ev₁.1 hlt₁ rfl
    have hr₂ : v₂.inRight t_r := hright v₂ ev₂.1 hlt₂ hg_eq.symm
    -- Show that for any `v` with `a ∈ writtenInL v`, `a` is written at some index in
    -- `[prefixProbes v.leftStart, prefixProbes v.midPoint)`.
    have hwrite_in_L : ∀ (v : TreeNode k), a ∈ writtenInL ds ops v →
        ∃ gw < (fullTrace ds ops).length,
          prefixProbes ds ops v.leftStart (by have := v.midPoint_le; omega) ≤ gw ∧
          gw < prefixProbes ds ops v.midPoint (by have := v.midPoint_le; unfold TreeNode.midPoint; omega) ∧
          ∃ u, (fullTrace ds ops)[gw]? = some (.write a u) := by
      intro v haW
      rw [writtenInL, mem_traceWriteSet_iff] at haW
      obtain ⟨u, hu⟩ := haW
      rw [List.mem_iff_getElem] at hu
      obtain ⟨j, hj, hgetj⟩ := hu
      have hgl : prefixProbes ds ops v.leftStart (by have := v.midPoint_le; omega) + j <
          prefixProbes ds ops v.midPoint (by have := v.midPoint_le; unfold TreeNode.midPoint; omega) := by
        have hsum : prefixProbes ds ops v.leftStart (by have := v.midPoint_le; omega) +
            (traceInL ds ops v).length =
            prefixProbes ds ops v.midPoint (by have := v.midPoint_le; unfold TreeNode.midPoint; omega) := by
          unfold prefixProbes traceInL TreeNode.midPoint
          have hsp := sliceTrace_split ds ops 0 v.leftStart v.half
            (by have := v.midPoint_le; omega)
          have hcongr := sliceTrace_congr ds ops (lo₁ := 0 + v.leftStart) (lo₂ := v.leftStart)
            (len₁ := v.half) (len₂ := v.half) (by have := v.midPoint_le; omega)
            v.midPoint_le (Nat.zero_add _) rfl
          rw [hsp, hcongr, List.length_append]
        omega
      have hgl_tot : prefixProbes ds ops v.leftStart (by have := v.midPoint_le; omega) + j <
          (fullTrace ds ops).length :=
        lt_of_lt_of_le hgl (prefixProbes_mono ds ops
          (by have := v.midPoint_le; unfold TreeNode.midPoint; omega) (le_refl _))
      refine ⟨prefixProbes ds ops v.leftStart (by have := v.midPoint_le; omega) + j,
        hgl_tot, Nat.le_add_right _ _, hgl, u, ?_⟩
      have hget := fullTrace_getElem?_offset ds ops v.leftStart v.half v.midPoint_le j hj
      have hgetj' : (sliceTrace ds ops v.leftStart v.half v.midPoint_le)[j]? = some (.write a u) := by
        change (traceInL ds ops v)[j]? = some (.write a u)
        rw [List.getElem?_eq_getElem hj, hgetj]
      exact hget.trans hgetj'
    -- Show that no index in `[prefixProbes v.midPoint, g)` writes `a`.
    have hno_write_R : ∀ (v : TreeNode k) (s : ℕ) (hs : s < (traceInR ds ops v).length)
        (hsg : prefixProbes ds ops v.midPoint (by have := v.midPoint_le; unfold TreeNode.midPoint; omega) + s = g)
        (hnowr : ∀ j, j < s → ∀ u, (traceInR ds ops v)[j]? ≠ some (.write a u)),
        ∀ idx, prefixProbes ds ops v.midPoint (by have := v.midPoint_le; unfold TreeNode.midPoint; omega) ≤ idx →
          idx < g → ∀ u, (fullTrace ds ops)[idx]? ≠ some (.write a u) := by
      intro v s hs hsg hnowr idx hlo hhi u
      set j := idx - prefixProbes ds ops v.midPoint (by have := v.midPoint_le; unfold TreeNode.midPoint; omega)
      have hj : j < s := by omega
      have hidx :
          prefixProbes ds ops v.midPoint
            (by have := v.midPoint_le; unfold TreeNode.midPoint; omega) + j = idx := by
        omega
      rw [← hidx, fullTrace_getElem?_offset ds ops v.midPoint v.half v.midPoint_add_half_le j (lt_trans hj hs)]
      exact hnowr j hj u
    have hnw₁ := hno_write_R v₁ ev₁.1 hlt₁ rfl (by simpa [ev₁, a] using hspec₁.2.2.2.2.2)
    have hnw₂ := hno_write_R v₂ ev₂.1 hlt₂ hg_eq.symm (by
      intro j hj u
      have h := hspec₂.2.2.2.2.2 j (by simpa [ev₂] using hj) u
      simpa [ev₂, ← ha_eq, a] using h)
    -- Take the maximum index `g_w < g` writing `a`.
    let writeSet : Finset ℕ := (Finset.range g).filter fun idx =>
      ∃ u, (fullTrace ds ops)[idx]? = some (.write a u)
    have hne_ws : writeSet.Nonempty := by
      obtain ⟨gw, _, _, hgw_mid, u, hget_u⟩ := hwrite_in_L v₁ hspec₁.1
      have hgw_lt : gw < g := by
        have : prefixProbes ds ops v₁.midPoint (by have := v₁.midPoint_le; unfold TreeNode.midPoint; omega) ≤ g :=
          Nat.le_add_right _ _
        omega
      exact ⟨gw, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hgw_lt, u, hget_u⟩⟩
    let gw := writeSet.max' hne_ws
    have hgw_mem : gw ∈ writeSet := Finset.max'_mem writeSet hne_ws
    have hgw_lt_g : gw < g := Finset.mem_range.mp (Finset.mem_filter.mp hgw_mem).1
    have hgw_wr : ∃ u, (fullTrace ds ops)[gw]? = some (.write a u) := (Finset.mem_filter.mp hgw_mem).2
    obtain ⟨t_w, htw1, htw2⟩ := exists_op_of_global_idx ds ops gw (lt_trans hgw_lt_g hg_lt)
    -- Show `v₁.inLeft t_w` and `v₂.inLeft t_w`.
    have hleft : ∀ (v : TreeNode k), a ∈ writtenInL ds ops v →
        (∀ idx, prefixProbes ds ops v.midPoint (by have := v.midPoint_le; unfold TreeNode.midPoint; omega) ≤ idx →
          idx < g → ∀ u, (fullTrace ds ops)[idx]? ≠ some (.write a u)) →
        (prefixProbes ds ops v.midPoint (by have := v.midPoint_le; unfold TreeNode.midPoint; omega) ≤ g) →
        v.inLeft t_w := by
      intro v haW hnw hmid_le_g
      obtain ⟨gw0, _, hlo0, hhi0, u0, hget0⟩ := hwrite_in_L v haW
      have hgw0_mem : gw0 ∈ writeSet :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (lt_of_lt_of_le hhi0 hmid_le_g), u0, hget0⟩
      have hgw0_le : gw0 ≤ gw := Finset.le_max' writeSet gw0 hgw0_mem
      have hlo : prefixProbes ds ops v.leftStart (by have := v.midPoint_le; omega) ≤ gw :=
        le_trans hlo0 hgw0_le
      have hhi : gw < prefixProbes ds ops v.midPoint
          (by have := v.midPoint_le; unfold TreeNode.midPoint; omega) := by
        by_contra hge
        obtain ⟨u, hu⟩ := hgw_wr
        exact hnw gw (Nat.le_of_not_lt hge) hgw_lt_g u hu
      exact op_bounds_of_prefixProbes ds ops
        (by have := v.midPoint_le; omega)
        (by have := v.midPoint_le; unfold TreeNode.midPoint; omega) hlo hhi htw1 htw2
    have hl₁ : v₁.inLeft t_w := hleft v₁ hspec₁.1 hnw₁ (Nat.le_add_right _ _)
    have ha_in_W₂ : a ∈ writtenInL ds ops v₂ := by
      have h := hspec₂.1
      change ev₂.2.1 ∈ writtenInL ds ops v₂ at h
      rwa [← ha_eq] at h
    have hl₂ : v₂.inLeft t_w :=
      hleft v₂ ha_in_W₂ hnw₂ (by rw [hg_eq]; exact Nat.le_add_right _ _)
    have hv_eq : v₁ = v₂ := treeNode_lca_unique hl₁ hr₁ hl₂ hr₂
    subst hv_eq
    have hs_eq : ev₁.1 = ev₂.1 := by
      have : prefixProbes ds ops v₁.midPoint (by have := v₁.midPoint_le; unfold TreeNode.midPoint; omega) + ev₁.1 =
          prefixProbes ds ops v₁.midPoint (by have := v₁.midPoint_le; unfold TreeNode.midPoint; omega) + ev₂.1 :=
        hg_eq
      omega
    have hnodup : ((nodeTransferEvents ds ops v₁).map Prod.fst).Nodup :=
      (extractTransferEvents_pairwise_lt _ _ 0 _).imp ne_of_lt
    have hi_eq : i₁.val = i₂.val := by
      have h1 : ((nodeTransferEvents ds ops v₁).map Prod.fst)[i₁.val]'(by simp) =
          ((nodeTransferEvents ds ops v₁).map Prod.fst)[i₂.val]'(by simp) := by
        simpa [ev₁, ev₂] using hs_eq
      exact (List.Nodup.getElem_inj_iff hnodup).mp h1
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hi_eq))
  -- Apply cardinality injection bound.
  have hcard : Fintype.card (Σ v : TreeNode k, Fin (nodeTransferEvents ds ops v).length) ≤
      readIndices.card := by
    let g : (Σ v : TreeNode k, Fin (nodeTransferEvents ds ops v).length) → readIndices :=
      fun x => ⟨f x, hf_mem x⟩
    have hg_inj : Function.Injective g := fun x y h => hf_inj (congrArg Subtype.val h)
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective g hg_inj
  exact hcard

/-- **Fundamental Disjointness Identity (`pd06_info_transfer_sum_le_probes`):**
`∑ v : TreeNode k, |IT(v)| ≤ totalProbes ds ops`. -/
theorem pd06_info_transfer_sum_le_probes {Op Ans : Type} {w k : ℕ}
    (ds : CellProbeDS Op Ans w) (ops : Fin (2 ^ k) → Op) :
    ∑ v : TreeNode k, (infoTransferSet ds ops v).card ≤ totalProbes ds ops :=
  le_trans (pd06_info_transfer_sum_le_reads ds ops) (totalReads_le_totalProbes ds ops)

/-! ## Section 4: Space-Independent Read-Index Simulation & Encoding Bound -/

/-- Lookup helper for an association list of `(stepIdx, word)` pairs. -/
def lookupStep {w : ℕ} (enc : List (ℕ × Fin (2 ^ w))) (step : ℕ) : Option (Fin (2 ^ w)) :=
  match enc.find? (fun p => p.1 == step) with
  | some p => some p.2
  | none => none

/-- Lookup returns `none` when every key in `enc` is strictly greater than `step`. -/
theorem lookupStep_none_of_forall_gt {w : ℕ} (enc : List (ℕ × Fin (2 ^ w))) (step : ℕ)
    (h : ∀ p ∈ enc, step < p.1) :
    lookupStep enc step = none := by
  unfold lookupStep
  have hf : enc.find? (fun p => p.1 == step) = none := by
    rw [List.find?_eq_none]
    intro p hp
    have := h p hp
    simp only [beq_iff_eq]
    omega
  rw [hf]

/-- Lookup finds `(step, val)` when `(step, val)` is in `enc` and keys are strictly increasing. -/
theorem lookupStep_eq_some_of_mem {w : ℕ} (enc : List (ℕ × Fin (2 ^ w)))
    (hinc : (enc.map Prod.fst).Pairwise (· < ·)) {step : ℕ} {val : Fin (2 ^ w)}
    (hmem : (step, val) ∈ enc) :
    lookupStep enc step = some val := by
  induction enc with
  | nil => simp at hmem
  | cons p rest ih =>
    simp only [List.map_cons, List.pairwise_cons] at hinc
    simp only [List.mem_cons] at hmem
    unfold lookupStep
    rcases hmem with rfl | htail
    · simp
    · have hlt : p.1 < step := hinc.1 step (List.mem_map.mpr ⟨(step, val), htail, rfl⟩)
      have hne : (p.1 == step) = false := by
        simp only [beq_eq_false_iff_ne]
        omega
      simpa [List.find?_cons, hne, lookupStep] using ih hinc.2 htail

/-- Decoder simulator for a single `ProbeTree`, reading overrides from `enc` at
matching step indices without knowing any cell addresses in advance. -/
def simulateTree {w : ℕ} {Ans : Type} (enc : List (ℕ × Fin (2 ^ w))) :
    ℕ → ProbeTree w Ans → Mem w → Ans × Mem w × ℕ
  | step, .done ans, m => (ans, m, step)
  | step, .write addr val next, m =>
    simulateTree enc (step + 1) next (memUpdate m addr val)
  | step, .read addr next, m =>
    match lookupStep enc step with
    | some val => simulateTree enc (step + 1) (next val) (memUpdate m addr val)
    | none => simulateTree enc (step + 1) (next (m addr)) m

/-- Decoder simulator for a sequence of operations `ops : List Op`. -/
def simulateOps {Op Ans : Type} {w : ℕ} (ds : CellProbeDS Op Ans w)
    (enc : List (ℕ × Fin (2 ^ w))) : ℕ → List Op → Mem w → List Ans × Mem w × ℕ
  | step, [], m => ([], m, step)
  | step, op :: rest, m =>
    let r := simulateTree enc step (ds.prog op) m
    let r' := simulateOps ds enc r.2.2 rest r.2.1
    (r.1 :: r'.1, r'.2.1, r'.2.2)

/-- Helper: extracting transfer events over a concatenated trace `tr₁ ++ tr₂`
splits cleanly by threading the updated `seen` set and step counter. -/
def advanceSeen {w : ℕ} (W seen : Finset ℕ) : List (ProbeEvent w) → Finset ℕ
  | [] => seen
  | .write a _ :: rest => advanceSeen W (insert a seen) rest
  | .read a _ :: rest =>
    if a ∈ W ∧ a ∉ seen then advanceSeen W (insert a seen) rest
    else advanceSeen W seen rest

/-- `extractTransferEvents` splits over `tr₁ ++ tr₂`. -/
theorem extractTransferEvents_append {w : ℕ} (W seen : Finset ℕ) (step : ℕ)
    (tr₁ tr₂ : List (ProbeEvent w)) :
    extractTransferEvents W seen step (tr₁ ++ tr₂) =
      extractTransferEvents W seen step tr₁ ++
        extractTransferEvents W (advanceSeen W seen tr₁) (step + tr₁.length) tr₂ := by
  induction tr₁ generalizing seen step with
  | nil => simp [extractTransferEvents, advanceSeen]
  | cons e rest ih =>
    cases e with
    | write a val =>
      simp only [List.cons_append, extractTransferEvents, advanceSeen, List.length_cons]
      rw [ih (insert a seen) (step + 1)]
      have h : step + 1 + rest.length = step + (rest.length + 1) := by omega
      rw [h]
    | read a val =>
      simp only [List.cons_append, extractTransferEvents, advanceSeen, List.length_cons]
      split_ifs with hcond
      · simp only [List.cons_append]
        rw [ih (insert a seen) (step + 1)]
        have h : step + 1 + rest.length = step + (rest.length + 1) := by omega
        rw [h]
      · rw [ih seen (step + 1)]
        have h : step + 1 + rest.length = step + (rest.length + 1) := by omega
        rw [h]

/-- Exact single-tree simulation lemma: if `m_sim` agrees with `m_real` on `seen ∪ Wᶜ`,
and `enc` agrees with `extractTransferEvents` on steps `≥ step` (with strictly increasing
keys), then `simulateTree` reproduces `evalTree` verbatim and preserves the invariant. -/
theorem simulateTree_eq_evalTree {w : ℕ} {Ans : Type}
    (W : Finset ℕ) (enc : List (ℕ × Fin (2 ^ w)))
    (hinc : (enc.map Prod.fst).Pairwise (· < ·))
    (t : ProbeTree w Ans) (seen : Finset ℕ) (step : ℕ) (m_real m_sim : Mem w)
    (hinv : ∀ a, (a ∈ seen ∨ a ∉ W) → m_sim a = m_real a)
    (henc : ∀ s, step ≤ s → s < step + (treeTrace t m_real).length →
      (∀ val, (s, val) ∈ enc ↔
        ∃ a, (s, a, val) ∈ extractTransferEvents W seen step (treeTrace t m_real))) :
    let res := simulateTree enc step t m_sim
    let real := evalTree t m_real
    res.1 = real.1 ∧
    res.2.2 = step + (treeTrace t m_real).length ∧
    (∀ a, (a ∈ advanceSeen W seen (treeTrace t m_real) ∨ a ∉ W) → res.2.1 a = real.2 a) := by
  induction t generalizing seen step m_real m_sim with
  | done ans =>
    exact ⟨rfl, by simp [simulateTree, treeTrace], hinv⟩
  | write addr val next ih =>
    simp only [simulateTree, evalTree, treeTrace, advanceSeen, List.length_cons]
    have hinv' : ∀ a, (a ∈ insert addr seen ∨ a ∉ W) →
        memUpdate m_sim addr val a = memUpdate m_real addr val a := by
      intro a ha
      by_cases h : a = addr
      · subst h; simp [memUpdate]
      · rw [memUpdate_other _ _ _ _ h, memUpdate_other _ _ _ _ h]
        apply hinv
        rcases ha with ha | ha
        · exact Or.inl ((Finset.mem_insert.mp ha).resolve_left h)
        · exact Or.inr ha
    have henc' : ∀ s, step + 1 ≤ s → s < step + 1 + (treeTrace next (memUpdate m_real addr val)).length →
        (∀ v', (s, v') ∈ enc ↔
          ∃ a, (s, a, v') ∈ extractTransferEvents W (insert addr seen) (step + 1)
            (treeTrace next (memUpdate m_real addr val))) := by
      intro s hs1 hs2 v'
      have h := henc s (by omega) (by simp [treeTrace]; omega) v'
      simpa [treeTrace, extractTransferEvents] using h
    obtain ⟨h1, h2, h3⟩ := ih (insert addr seen) (step + 1) (memUpdate m_real addr val)
      (memUpdate m_sim addr val) hinv' henc'
    refine ⟨h1, by omega, h3⟩
  | read addr next ih =>
    simp only [simulateTree, evalTree, treeTrace, advanceSeen, List.length_cons]
    by_cases hcond : addr ∈ W ∧ addr ∉ seen
    · -- Fresh read from `W`: `(step, m_real addr)` is in `enc`!
      have hmem_tr : (step, addr, m_real addr) ∈
          extractTransferEvents W seen step (.read addr (m_real addr) :: treeTrace (next (m_real addr)) m_real) := by
        simp [extractTransferEvents, hcond]
      have hmem_enc : (step, m_real addr) ∈ enc :=
        (henc step (le_refl _) (by simp [treeTrace]) (m_real addr)).mpr ⟨addr, hmem_tr⟩
      rw [lookupStep_eq_some_of_mem enc hinc hmem_enc]
      simp only [hcond]
      have hinv' : ∀ a, (a ∈ insert addr seen ∨ a ∉ W) →
          memUpdate m_sim addr (m_real addr) a = m_real a := by
        intro a ha
        by_cases h : a = addr
        · subst h; simp [memUpdate]
        · rw [memUpdate_other _ _ _ _ h]
          apply hinv
          rcases ha with ha | ha
          · exact Or.inl ((Finset.mem_insert.mp ha).resolve_left h)
          · exact Or.inr ha
      have henc' : ∀ s, step + 1 ≤ s → s < step + 1 + (treeTrace (next (m_real addr)) m_real).length →
          (∀ v', (s, v') ∈ enc ↔
            ∃ a, (s, a, v') ∈ extractTransferEvents W (insert addr seen) (step + 1)
              (treeTrace (next (m_real addr)) m_real)) := by
        intro s hs1 hs2 v'
        have h := henc s (by omega) (by simp [treeTrace]; omega) v'
        rw [h]
        have hstep_tr : extractTransferEvents W seen step
            (treeTrace (.read addr next) m_real) =
            (step, addr, m_real addr) ::
              extractTransferEvents W (insert addr seen) (step + 1)
                (treeTrace (next (m_real addr)) m_real) := by
          simp [treeTrace, extractTransferEvents, hcond]
        rw [hstep_tr]
        simp only [List.mem_cons, Prod.mk.injEq]
        constructor
        · rintro ⟨a, ⟨hse, _, _⟩ | htail⟩
          · omega
          · exact ⟨a, htail⟩
        · rintro ⟨a, htail⟩
          exact ⟨a, Or.inr htail⟩
      obtain ⟨h1, h2, h3⟩ := ih (m_real addr) (insert addr seen) (step + 1) m_real
        (memUpdate m_sim addr (m_real addr)) hinv' henc'
      refine ⟨h1, by omega, h3⟩
    · -- Not a fresh read from `W`: `step` is absent from `enc` and `m_sim addr = m_real addr`!
      have hnot_mem : ∀ v', (step, v') ∉ enc := by
        intro v' hv'
        obtain ⟨a, ha⟩ := (henc step (le_refl _) (by simp [treeTrace]) v').mp hv'
        have hstep_tr : extractTransferEvents W seen step
            (treeTrace (.read addr next) m_real) =
            extractTransferEvents W seen (step + 1)
              (treeTrace (next (m_real addr)) m_real) := by
          simp [treeTrace, extractTransferEvents, hcond]
        rw [hstep_tr] at ha
        have hspec := extractTransferEvents_mem_spec W seen (step + 1)
          (treeTrace (next (m_real addr)) m_real) ha
        omega
      have hnone : lookupStep enc step = none := by
        unfold lookupStep
        have hf : enc.find? (fun p => p.1 == step) = none := by
          rw [List.find?_eq_none]
          intro p hp
          simp only [beq_iff_eq]
          intro hpeq
          exact hnot_mem p.2 (by rwa [← hpeq])
        rw [hf]
      rw [hnone]
      simp only [hcond, ↓reduceIte]
      have hm_eq : m_sim addr = m_real addr := by
        apply hinv
        by_cases hW : addr ∈ W
        · left
          by_contra hns
          exact hcond ⟨hW, hns⟩
        · exact Or.inr hW
      rw [hm_eq]
      have henc' : ∀ s, step + 1 ≤ s → s < step + 1 + (treeTrace (next (m_real addr)) m_real).length →
          (∀ v', (s, v') ∈ enc ↔
            ∃ a, (s, a, v') ∈ extractTransferEvents W seen (step + 1)
              (treeTrace (next (m_real addr)) m_real)) := by
        intro s hs1 hs2 v'
        have h := henc s (by omega) (by simp [treeTrace]; omega) v'
        simpa [treeTrace, extractTransferEvents, hcond] using h
      obtain ⟨h1, h2, h3⟩ := ih (m_real addr) seen (step + 1) m_real m_sim hinv henc'
      refine ⟨h1, by omega, h3⟩

/-- Exact multi-operation simulation lemma: `simulateOps` reproduces `runOps` verbatim. -/
theorem simulateOps_eq_runOps {Op Ans : Type} {w : ℕ}
    (ds : CellProbeDS Op Ans w) (W : Finset ℕ) (enc : List (ℕ × Fin (2 ^ w)))
    (hinc : (enc.map Prod.fst).Pairwise (· < ·))
    (ops : List Op) (seen : Finset ℕ) (step : ℕ) (m_real m_sim : Mem w)
    (hinv : ∀ a, (a ∈ seen ∨ a ∉ W) → m_sim a = m_real a)
    (henc : ∀ s, step ≤ s → s < step + (runTrace ds ops m_real).length →
      (∀ val, (s, val) ∈ enc ↔
        ∃ a, (s, a, val) ∈ extractTransferEvents W seen step (runTrace ds ops m_real))) :
    (simulateOps ds enc step ops m_sim).1 = (runOps ds ops m_real).1 := by
  induction ops generalizing seen step m_real m_sim with
  | nil => simp [simulateOps, runOps]
  | cons op rest ih =>
    simp only [simulateOps, runOps]
    have htr_eq : runTrace ds (op :: rest) m_real =
        treeTrace (ds.prog op) m_real ++ runTrace ds rest (evalTree (ds.prog op) m_real).2 := rfl
    have henc1 : ∀ s, step ≤ s → s < step + (treeTrace (ds.prog op) m_real).length →
        (∀ val, (s, val) ∈ enc ↔
          ∃ a, (s, a, val) ∈ extractTransferEvents W seen step (treeTrace (ds.prog op) m_real)) := by
      intro s hs1 hs2 val
      have h := henc s hs1 (by rw [htr_eq, List.length_append]; omega) val
      rw [h, htr_eq, extractTransferEvents_append]
      simp only [List.mem_append, exists_or]
      constructor
      · rintro (hL | ⟨a, hR⟩)
        · exact hL
        · have hsp := extractTransferEvents_mem_spec _ _ _ _ hR
          omega
      · exact Or.inl
    obtain ⟨h1, h2, h3⟩ := simulateTree_eq_evalTree W enc hinc (ds.prog op) seen step
      m_real m_sim hinv henc1
    set m1 := (evalTree (ds.prog op) m_real).2
    set seen1 := advanceSeen W seen (treeTrace (ds.prog op) m_real)
    set step1 := step + (treeTrace (ds.prog op) m_real).length
    have henc2 : ∀ s, step1 ≤ s → s < step1 + (runTrace ds rest m1).length →
        (∀ val, (s, val) ∈ enc ↔
          ∃ a, (s, a, val) ∈ extractTransferEvents W seen1 step1 (runTrace ds rest m1)) := by
      intro s hs1 hs2 val
      have h := henc s (by omega) (by rw [htr_eq, List.length_append]; omega) val
      rw [h, htr_eq, extractTransferEvents_append]
      simp only [List.mem_append, exists_or]
      constructor
      · rintro (⟨a, hL⟩ | hR)
        · have hsp := extractTransferEvents_mem_spec _ _ _ _ hL
          omega
        · exact hR
      · exact Or.inr
    have hrest := ih seen1 step1 m1 (simulateTree enc step (ds.prog op) m_sim).2.1 h3 henc2
    rw [h1, h2, hrest]

/-- **Exact `R(v)` Reconstruction Theorem (`simulateOps_readIndexEncoding_eq_answersInR`):**
Running `simulateOps` on the fixed `R(v)` operations starting from the pre-`L(v)` memory
`memAt ds ops v.leftStart` with the address-free `readIndexEncoding ds ops v` recovers
the exact `R(v)` answer vector `answersInR ds ops v`. -/
theorem simulateOps_readIndexEncoding_eq_answersInR {Op Ans : Type} {w k : ℕ}
    (ds : CellProbeDS Op Ans w) (ops : Fin (2 ^ k) → Op) (v : TreeNode k) :
    (simulateOps ds (readIndexEncoding ds ops v) 0 (opsInR ops v) (memAt ds ops v.leftStart)).1 =
      answersInR ds ops v := by
  have hrun := runOps_sliceOps ds ops v.midPoint v.half v.midPoint_add_half_le
  have htr := runTrace_sliceOps ds ops v.midPoint v.half v.midPoint_add_half_le
  have hans : (runOps ds (opsInR ops v) (memAt ds ops v.midPoint)).1 = answersInR ds ops v :=
    congrArg Prod.fst hrun
  rw [← hans]
  refine simulateOps_eq_runOps ds (writtenInL ds ops v) (readIndexEncoding ds ops v) ?_
    (opsInR ops v) ∅ 0 (memAt ds ops v.midPoint) (memAt ds ops v.leftStart) ?_ ?_
  · unfold readIndexEncoding nodeTransferEvents
    rw [List.map_map]
    exact extractTransferEvents_pairwise_lt _ _ 0 _
  · intro a ha
    rcases ha with ha | ha
    · exact absurd ha (Finset.notMem_empty a)
    · symm
      exact memAt_unchanged_of_not_written_slice ds ops v.leftStart v.half v.midPoint_le a ha
  · intro s _ _ val
    change (s, val) ∈ readIndexEncoding ds ops v ↔
      ∃ a, (s, a, val) ∈ extractTransferEvents (writtenInL ds ops v) ∅ 0
        (runTrace ds (sliceOps ops v.midPoint v.half v.midPoint_add_half_le)
          (memAt ds ops v.midPoint))
    rw [htr]
    unfold readIndexEncoding nodeTransferEvents traceInR
    simp only [List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨s', a, val'⟩, hmem, rfl, rfl⟩
      exact ⟨a, hmem⟩
    · rintro ⟨a, hmem⟩
      exact ⟨(s, a, val), hmem, rfl, rfl⟩

/-- **Space-Independent Encoding Injectivity (`readIndexEncoding_ne_of_answersInR_ne`):**
If two operation sequences `ops₁, ops₂` agree on `[0, v.leftStart)` and on `R(v)`,
yet produce distinct `R(v)` answers, then their address-free `readIndexEncoding`s MUST differ. -/
theorem readIndexEncoding_ne_of_answersInR_ne {Op Ans : Type} {w k : ℕ}
    (ds : CellProbeDS Op Ans w) (ops₁ ops₂ : Fin (2 ^ k) → Op) (v : TreeNode k)
    (hpre : ∀ i : Fin (2 ^ k), i.val < v.leftStart → ops₁ i = ops₂ i)
    (hR : ∀ i : Fin (2 ^ k), v.inRight i → ops₁ i = ops₂ i)
    (hdiff : answersInR ds ops₁ v ≠ answersInR ds ops₂ v) :
    readIndexEncoding ds ops₁ v ≠ readIndexEncoding ds ops₂ v := by
  intro heq
  apply hdiff
  have hmem : memAt ds ops₁ v.leftStart = memAt ds ops₂ v.leftStart :=
    memAt_eq_of_prefix_eq ds ops₁ ops₂ v.leftStart hpre
  have hopsR : opsInR ops₁ v = opsInR ops₂ v := by
    unfold opsInR sliceOps
    apply List.map_congr_left
    intro i _
    exact hR ⟨v.midPoint + i.val, by have := v.midPoint_add_half_le; omega⟩
      ⟨Nat.le_add_right _ _, by dsimp only; unfold TreeNode.rightEnd; omega⟩
  rw [← simulateOps_readIndexEncoding_eq_answersInR ds ops₁ v,
      ← simulateOps_readIndexEncoding_eq_answersInR ds ops₂ v,
      heq, hmem, hopsR]

/-! ## Section 5: Space-Independent Counting Bound & Log-Sum Inequality -/

/-- Canonical finite representation of a bounded read-index encoding with at most `q`
entries and strictly increasing step indices in `Fin T`: a subset `S ⊆ Fin T` of size `≤ q`
together with a `w`-bit word for each chosen step index. -/
abbrev BoundedEncoding (T q w : ℕ) : Type :=
  Σ (S : { S : Finset (Fin T) // S.card ≤ q }), (S.1 → Fin (2 ^ w))

/-- Exact cardinality of `BoundedEncoding T q w` equals `∑_{r ≤ q} C(T, r) · (2 ^ w) ^ r`. -/
theorem card_boundedEncoding (T q w : ℕ) :
    Fintype.card (BoundedEncoding T q w) =
      ∑ r ∈ Finset.range (q + 1), T.choose r * (2 ^ w) ^ r := by
  rw [Fintype.card_sigma]
  have h1 : ∑ S : { S : Finset (Fin T) // S.card ≤ q }, Fintype.card (S.1 → Fin (2 ^ w)) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin T) => S.card ≤ q), (2 ^ w) ^ S.card := by
    have hcard_fn : ∀ S : { S : Finset (Fin T) // S.card ≤ q },
        Fintype.card (S.1 → Fin (2 ^ w)) = (2 ^ w) ^ S.1.card := by
      intro S
      simp [Fintype.card_pi, Finset.prod_const]
    simp_rw [hcard_fn]
    exact (Finset.sum_subtype (Finset.univ.filter (fun S : Finset (Fin T) => S.card ≤ q))
      (fun S => by simp) (fun S => (2 ^ w) ^ S.card)).symm
  rw [h1]
  have hpart : Finset.univ.filter (fun S : Finset (Fin T) => S.card ≤ q) =
      (Finset.range (q + 1)).biUnion (fun r => Finset.powersetCard r (Finset.univ : Finset (Fin T))) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · intro hle; exact ⟨S.card, Nat.lt_succ_of_le hle, rfl⟩
    · rintro ⟨r, hr, rfl⟩; omega
  rw [hpart, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun r _ => ?_
    have hconst : ∀ S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin T)),
        (2 ^ w) ^ S.card = (2 ^ w) ^ r := by
      intro S hS
      rw [(Finset.mem_powersetCard.mp hS).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · intro r₁ _ r₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro S h1 h2
    exact hne ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)

/-- Convert a strictly-increasing encoding list of length `≤ q` with keys `< T`
into a `BoundedEncoding T q w`. -/
def toBoundedEncoding {T q w : ℕ} (enc : List (ℕ × Fin (2 ^ w)))
    (hlen : enc.length ≤ q) (hinc : (enc.map Prod.fst).Pairwise (· < ·))
    (hlt : ∀ p ∈ enc, p.1 < T) : BoundedEncoding T q w :=
  let S : Finset (Fin T) :=
    (enc.attach.map fun ⟨p, hp⟩ => (⟨p.1, hlt p hp⟩ : Fin T)).toFinset
  have hnodup : (enc.attach.map fun ⟨p, hp⟩ => (⟨p.1, hlt p hp⟩ : Fin T)).Nodup := by
    have hnd : (enc.map Prod.fst).Nodup := hinc.imp ne_of_lt
    rw [List.nodup_iff_injective_getElem] at hnd ⊢
    intro i j hij
    have hi : i < enc.length := by simpa using i.isLt
    have hj : j < enc.length := by simpa using j.isLt
    have hval : (enc.map Prod.fst)[i.val]'(by simpa using hi) =
        (enc.map Prod.fst)[j.val]'(by simpa using hj) := by
      simpa using congrArg Fin.val hij
    have heq := @hnd ⟨i.val, by simpa using hi⟩ ⟨j.val, by simpa using hj⟩ hval
    have hveq : i.val = j.val := by simpa using congrArg Fin.val heq
    exact Fin.ext hveq
  have hcard : S.card ≤ q := by
    have hc : S.card = enc.length := by
      simp [S, List.toFinset_card_of_nodup hnodup]
    omega
  ⟨⟨S, hcard⟩, fun s => (lookupStep enc s.1.val).getD ⟨0, Nat.pos_of_ne_zero (pow_ne_zero _ (by decide))⟩⟩

/-- Helper extracting pointwise equality from equality of `BoundedEncoding` sigma pairs. -/
private theorem boundedEncoding_snd_eq {T q w : ℕ} {b₁ b₂ : BoundedEncoding T q w}
    (h : b₁ = b₂) (x : Fin T) (hx₁ : x ∈ b₁.1.1) (hx₂ : x ∈ b₂.1.1) :
    b₁.2 ⟨x, hx₁⟩ = b₂.2 ⟨x, hx₂⟩ := by
  subst h
  rfl

/-- `toBoundedEncoding` is injective on valid strictly-increasing encodings. -/
theorem toBoundedEncoding_injective {T q w : ℕ}
    {enc₁ enc₂ : List (ℕ × Fin (2 ^ w))}
    (hlen₁ : enc₁.length ≤ q) (hinc₁ : (enc₁.map Prod.fst).Pairwise (· < ·))
    (hlt₁ : ∀ p ∈ enc₁, p.1 < T)
    (hlen₂ : enc₂.length ≤ q) (hinc₂ : (enc₂.map Prod.fst).Pairwise (· < ·))
    (hlt₂ : ∀ p ∈ enc₂, p.1 < T)
    (heq : toBoundedEncoding enc₁ hlen₁ hinc₁ hlt₁ = toBoundedEncoding enc₂ hlen₂ hinc₂ hlt₂) :
    enc₁ = enc₂ := by
  have hS : (toBoundedEncoding enc₁ hlen₁ hinc₁ hlt₁).1.1 =
      (toBoundedEncoding enc₂ hlen₂ hinc₂ hlt₂).1.1 :=
    congrArg (fun x => x.1.1) heq
  -- Show both lists have the exact same membership, then use strict sortedness on keys.
  have hmem_iff : ∀ p : ℕ × Fin (2 ^ w), p ∈ enc₁ ↔ p ∈ enc₂ := by
    have hdir : ∀ (e₁ e₂ : List (ℕ × Fin (2 ^ w)))
        (hl₁ : e₁.length ≤ q) (hi₁ : (e₁.map Prod.fst).Pairwise (· < ·))
        (hb₁ : ∀ p ∈ e₁, p.1 < T)
        (hl₂ : e₂.length ≤ q) (hi₂ : (e₂.map Prod.fst).Pairwise (· < ·))
        (hb₂ : ∀ p ∈ e₂, p.1 < T),
        toBoundedEncoding e₁ hl₁ hi₁ hb₁ = toBoundedEncoding e₂ hl₂ hi₂ hb₂ →
        ∀ p, p ∈ e₁ → p ∈ e₂ := by
      intro e₁ e₂ hl₁ hi₁ hb₁ hl₂ hi₂ hb₂ hEq p hp
      have hp_lt : p.1 < T := hb₁ p hp
      have hfin_mem₁ : (⟨p.1, hp_lt⟩ : Fin T) ∈ (toBoundedEncoding e₁ hl₁ hi₁ hb₁).1.1 := by
        simp only [toBoundedEncoding, List.mem_toFinset, List.mem_map, List.mem_attach,
          true_and, Subtype.exists]
        exact ⟨p, hp, rfl⟩
      have hfin_mem₂ : (⟨p.1, hp_lt⟩ : Fin T) ∈ (toBoundedEncoding e₂ hl₂ hi₂ hb₂).1.1 := by
        rwa [hEq] at hfin_mem₁
      -- Extract some `p' ∈ e₂` with `p'.1 = p.1`.
      have hfin_mem₂' := hfin_mem₂
      simp only [toBoundedEncoding, List.mem_toFinset, List.mem_map, List.mem_attach,
        true_and, Subtype.exists] at hfin_mem₂'
      obtain ⟨p', hp', hp'_fst⟩ := hfin_mem₂'
      have hfst : p'.1 = p.1 := congrArg Fin.val hp'_fst
      -- Compare values at `⟨p.1, hp_lt⟩` using `hEq`.
      have hval_eq := boundedEncoding_snd_eq hEq ⟨p.1, hp_lt⟩ hfin_mem₁ hfin_mem₂
      dsimp only [toBoundedEncoding] at hval_eq
      rw [lookupStep_eq_some_of_mem e₁ hi₁ hp] at hval_eq
      have hp'2 : (p.1, p'.2) ∈ e₂ := by
        have : p' = (p.1, p'.2) := Prod.ext hfst rfl
        rwa [← this]
      rw [lookupStep_eq_some_of_mem e₂ hi₂ hp'2] at hval_eq
      simp only [Option.getD_some] at hval_eq
      have : p = (p.1, p'.2) := Prod.ext rfl hval_eq
      rwa [this]
    intro p
    exact ⟨hdir enc₁ enc₂ hlen₁ hinc₁ hlt₁ hlen₂ hinc₂ hlt₂ heq p,
           hdir enc₂ enc₁ hlen₂ hinc₂ hlt₂ hlen₁ hinc₁ hlt₁ heq.symm p⟩
  -- Two lists with strictly increasing keys and identical elements must be equal.
  clear heq hS hlen₁ hlen₂ hlt₁ hlt₂
  induction enc₁ generalizing enc₂ with
  | nil =>
    cases enc₂ with
    | nil => rfl
    | cons p rest =>
      have := (hmem_iff p).mpr List.mem_cons_self
      simp at this
  | cons p₁ rest₁ ih =>
    cases enc₂ with
    | nil =>
      have := (hmem_iff p₁).mp List.mem_cons_self
      simp at this
    | cons p₂ rest₂ =>
      simp only [List.map_cons, List.pairwise_cons] at hinc₁ hinc₂
      have hp₁_in : p₁ ∈ p₂ :: rest₂ := (hmem_iff p₁).mp List.mem_cons_self
      have hp₂_in : p₂ ∈ p₁ :: rest₁ := (hmem_iff p₂).mpr List.mem_cons_self
      have hp_eq : p₁ = p₂ := by
        rcases List.mem_cons.mp hp₁_in with h1 | h1
        · exact h1
        · rcases List.mem_cons.mp hp₂_in with h2 | h2
          · exact h2.symm
          · have hlt1 : p₂.1 < p₁.1 := hinc₂.1 p₁.1 (List.mem_map.mpr ⟨p₁, h1, rfl⟩)
            have hlt2 : p₁.1 < p₂.1 := hinc₁.1 p₂.1 (List.mem_map.mpr ⟨p₂, h2, rfl⟩)
            omega
      subst hp_eq
      congr 1
      refine ih hinc₁.2 hinc₂.2 ?_
      intro q
      have h1 := hmem_iff q
      simp only [List.mem_cons] at h1
      constructor
      · intro hq
        rcases h1.mp (Or.inr hq) with rfl | hq'
        · exfalso
          have := hinc₁.1 q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
          omega
        · exact hq'
      · intro hq
        rcases h1.mpr (Or.inr hq) with rfl | hq'
        · exfalso
          have := hinc₂.1 q.1 (List.mem_map.mpr ⟨q, hq, rfl⟩)
          omega
        · exact hq'

/-- **Exact Counting Bound on Forced `R(v)` Answers (`pd06_node_info_transfer_counting_lb`):**
Suppose a finite subset `S` of instances (agreeing outside `L(v)`) produces pairwise
distinct `R(v)` answer vectors, and every instance `x ∈ S` has `|IT(v, x)| ≤ q` and
`probesInR(v, x) ≤ T`. Then `S.card ≤ ∑_{r ≤ q} C(T, r) · (2 ^ w) ^ r`. -/
theorem pd06_node_info_transfer_counting_lb {Op Ans ι : Type} [DecidableEq ι] {w k : ℕ}
    (ds : CellProbeDS Op Ans w) (v : TreeNode k)
    (opsOf : ι → (Fin (2 ^ k) → Op)) (S : Finset ι) (T q : ℕ)
    (hpre : ∀ x ∈ S, ∀ y ∈ S, ∀ i : Fin (2 ^ k), i.val < v.leftStart → opsOf x i = opsOf y i)
    (hR : ∀ x ∈ S, ∀ y ∈ S, ∀ i : Fin (2 ^ k), v.inRight i → opsOf x i = opsOf y i)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, answersInR ds (opsOf x) v = answersInR ds (opsOf y) v → x = y)
    (hIT : ∀ x ∈ S, (infoTransferSet ds (opsOf x) v).card ≤ q)
    (hT : ∀ x ∈ S, probesInR ds (opsOf x) v ≤ T) :
    S.card ≤ ∑ r ∈ Finset.range (q + 1), T.choose r * (2 ^ w) ^ r := by
  rw [← card_boundedEncoding T q w]
  let encode : S → BoundedEncoding T q w := fun ⟨x, hx⟩ =>
    toBoundedEncoding (readIndexEncoding ds (opsOf x) v)
      (by rw [readIndexEncoding_length_eq_card]; exact hIT x hx)
      (by
        unfold readIndexEncoding nodeTransferEvents
        rw [List.map_map]
        exact extractTransferEvents_pairwise_lt _ _ 0 _)
      (by
        intro p hp
        unfold readIndexEncoding nodeTransferEvents at hp
        rw [List.mem_map] at hp
        obtain ⟨⟨s, a, val⟩, hmem, rfl⟩ := hp
        have hspec := extractTransferEvents_mem_spec _ _ 0 _ hmem
        have hlt : s < probesInR ds (opsOf x) v := by simpa [probesInR] using hspec.2.2.2.1
        exact lt_of_lt_of_le hlt (hT x hx))
  have henc_inj : Function.Injective encode := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ heq
    have hlist_eq : readIndexEncoding ds (opsOf x) v = readIndexEncoding ds (opsOf y) v :=
      toBoundedEncoding_injective _ _ _ _ _ _ heq
    apply Subtype.ext
    apply hinj x hx y hy
    by_contra hdiff
    exact readIndexEncoding_ne_of_answersInR_ne ds (opsOf x) (opsOf y) v
      (hpre x hx y hy) (hR x hx y hy) hdiff hlist_eq
  simpa [Fintype.card_coe] using Fintype.card_le_of_injective encode henc_inj

/-- **Elementary Binomial-Entropy Upper Bound (`sum_choose_mul_pow_le`):**
For `1 ≤ q ≤ T`,
`∑_{r ≤ q} C(T, r) · (2 ^ w) ^ r ≤ (4 · (T / q) · 2 ^ w) ^ q`. -/
theorem sum_choose_mul_pow_le {T q w : ℕ} (hq : 1 ≤ q) (hqT : q ≤ T) :
    ((∑ r ∈ Finset.range (q + 1), T.choose r * (2 ^ w) ^ r : ℕ) : ℝ) ≤
      (4 * ((T : ℝ) / (q : ℝ)) * (2 ^ w : ℝ)) ^ q := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  set x : ℝ := (q : ℝ) / (T : ℝ)
  have hx_pos : 0 < x := div_pos hq_pos hT_pos
  have hx_le_one : x ≤ 1 := (div_le_one hT_pos).mpr (Nat.cast_le.mpr hqT)
  have h2w_pos : (0 : ℝ) < (2 ^ w : ℝ) := by positivity
  -- Step 1: Bound `∑_{r ≤ q} C(T, r) * (2^w)^r ≤ (2^w)^q * ∑_{r ≤ q} C(T, r)`.
  have hstep1 : ((∑ r ∈ Finset.range (q + 1), T.choose r * (2 ^ w) ^ r : ℕ) : ℝ) ≤
      (2 ^ w : ℝ) ^ q * ∑ r ∈ Finset.range (q + 1), (T.choose r : ℝ) := by
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    have hrq : r ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hpow : (2 ^ w : ℝ) ^ r ≤ (2 ^ w : ℝ) ^ q :=
      pow_le_pow_right₀ (by norm_cast; exact Nat.one_le_pow w 2 (by decide)) hrq
    rw [mul_comm ((2 ^ w : ℝ) ^ q)]
    exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
  -- Step 2: `x ^ q * ∑_{r ≤ q} C(T, r) ≤ (1 + x) ^ T ≤ exp(q) ≤ 4 ^ q`.
  have hstep2 : x ^ q * ∑ r ∈ Finset.range (q + 1), (T.choose r : ℝ) ≤ (4 : ℝ) ^ q := by
    have h1 : x ^ q * ∑ r ∈ Finset.range (q + 1), (T.choose r : ℝ) ≤
        ∑ r ∈ Finset.range (q + 1), (T.choose r : ℝ) * x ^ r := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun r hr => ?_
      have hrq : r ≤ q := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
      have hxpow : x ^ q ≤ x ^ r := pow_le_pow_of_le_one (le_of_lt hx_pos) hx_le_one hrq
      rw [mul_comm (x ^ q)]
      exact mul_le_mul_of_nonneg_left hxpow (Nat.cast_nonneg _)
    have h2 : ∑ r ∈ Finset.range (q + 1), (T.choose r : ℝ) * x ^ r ≤
        ∑ r ∈ Finset.range (T + 1), (T.choose r : ℝ) * x ^ r := by
      refine Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (Nat.succ_le_succ hqT)) ?_
      intro r _ _
      positivity
    have h3 : ∑ r ∈ Finset.range (T + 1), (T.choose r : ℝ) * x ^ r = (x + 1) ^ T := by
      rw [add_pow]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    have h4 : (x + 1) ^ T ≤ (Real.exp x) ^ T :=
      pow_le_pow_left₀ (by linarith) (Real.add_one_le_exp x) T
    have h5 : (Real.exp x) ^ T = Real.exp (q : ℝ) := by
      rw [← Real.exp_nat_mul]
      congr 1
      simp only [x]
      field_simp [ne_of_gt hT_pos]
    have h6 : Real.exp (q : ℝ) ≤ (4 : ℝ) ^ q := by
      have hexp1 : Real.exp 1 ≤ 4 := le_trans (le_of_lt Real.exp_one_lt_d9) (by norm_num)
      have hqexp : Real.exp (q : ℝ) = (Real.exp 1) ^ q := by
        rw [← Real.exp_nat_mul, mul_one]
      rw [hqexp]
      exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos 1)) hexp1 q
    linarith
  -- Step 3: Divide by `x ^ q = (q / T) ^ q` and combine.
  have hstep3 : ∑ r ∈ Finset.range (q + 1), (T.choose r : ℝ) ≤
      (4 * ((T : ℝ) / (q : ℝ))) ^ q := by
    have hxq_pos : 0 < x ^ q := pow_pos hx_pos q
    have hdiv : ∑ r ∈ Finset.range (q + 1), (T.choose r : ℝ) ≤ (4 : ℝ) ^ q / x ^ q :=
      (le_div_iff₀ hxq_pos).mpr (by linarith)
    have hrhs : (4 : ℝ) ^ q / x ^ q = (4 * ((T : ℝ) / (q : ℝ))) ^ q := by
      rw [← div_pow]
      congr 1
      simp only [x]
      field_simp [ne_of_gt hq_pos, ne_of_gt hT_pos]
    rwa [hrhs] at hdiv
  calc
    ((∑ r ∈ Finset.range (q + 1), T.choose r * (2 ^ w) ^ r : ℕ) : ℝ)
        ≤ (2 ^ w : ℝ) ^ q * ∑ r ∈ Finset.range (q + 1), (T.choose r : ℝ) := hstep1
    _ ≤ (2 ^ w : ℝ) ^ q * (4 * ((T : ℝ) / (q : ℝ))) ^ q :=
        mul_le_mul_of_nonneg_left hstep3 (by positivity)
    _ = (4 * ((T : ℝ) / (q : ℝ)) * (2 ^ w : ℝ)) ^ q := by
        rw [← mul_pow, mul_comm]

/-- **Node-Level Space-Independent Information Transfer Lower Bound
(`pd06_node_info_transfer_lb`):**
Under the hypotheses of `pd06_node_info_transfer_counting_lb` with `1 ≤ q ≤ T`,
`log |S| ≤ q · (w · log 2 + log 4) + q · log (T / q)`. -/
theorem pd06_node_info_transfer_lb {Op Ans ι : Type} [DecidableEq ι] {w k : ℕ}
    (ds : CellProbeDS Op Ans w) (v : TreeNode k)
    (opsOf : ι → (Fin (2 ^ k) → Op)) (S : Finset ι) (T q : ℕ)
    (hS : 0 < S.card) (hq : 1 ≤ q) (hqT : q ≤ T)
    (hpre : ∀ x ∈ S, ∀ y ∈ S, ∀ i : Fin (2 ^ k), i.val < v.leftStart → opsOf x i = opsOf y i)
    (hR : ∀ x ∈ S, ∀ y ∈ S, ∀ i : Fin (2 ^ k), v.inRight i → opsOf x i = opsOf y i)
    (hinj : ∀ x ∈ S, ∀ y ∈ S, answersInR ds (opsOf x) v = answersInR ds (opsOf y) v → x = y)
    (hIT : ∀ x ∈ S, (infoTransferSet ds (opsOf x) v).card ≤ q)
    (hT : ∀ x ∈ S, probesInR ds (opsOf x) v ≤ T) :
    Real.log (S.card : ℝ) ≤
      (q : ℝ) * ((w : ℝ) * Real.log 2 + Real.log 4) + (q : ℝ) * Real.log ((T : ℝ) / (q : ℝ)) := by
  have hcnt := pd06_node_info_transfer_counting_lb ds v opsOf S T q hpre hR hinj hIT hT
  have hcnt_real : (S.card : ℝ) ≤ (4 * ((T : ℝ) / (q : ℝ)) * (2 ^ w : ℝ)) ^ q :=
    le_trans (Nat.cast_le.mpr hcnt) (sum_choose_mul_pow_le hq hqT)
  have hS_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS
  have hlog := Real.log_le_log hS_pos hcnt_real
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiv_pos : (0 : ℝ) < (T : ℝ) / (q : ℝ) := div_pos hT_pos hq_pos
  have h2w_pos : (0 : ℝ) < (2 ^ w : ℝ) := by positivity
  rw [Real.log_pow, Real.log_mul (by positivity) (ne_of_gt h2w_pos),
      Real.log_mul (by norm_num) (ne_of_gt hdiv_pos), Real.log_pow] at hlog
  linarith

/-- **Elementary Log-Sum Inequality (`pd06_log_sum_ineq`):**
For any finite index set `I` and positive weights `a i > 0`, `b i > 0`,
`∑ i ∈ I, a i * log (b i / a i) ≤ (∑ i ∈ I, a i) * log ((∑ i ∈ I, b i) / (∑ i ∈ I, a i))`. -/
theorem pd06_log_sum_ineq {ι : Type*} (I : Finset ι) (a b : ι → ℝ)
    (ha : ∀ i ∈ I, 0 < a i) (hb : ∀ i ∈ I, 0 < b i) (hne : I.Nonempty) :
    ∑ i ∈ I, a i * Real.log (b i / a i) ≤
      (∑ i ∈ I, a i) * Real.log ((∑ i ∈ I, b i) / (∑ i ∈ I, a i)) := by
  set A := ∑ i ∈ I, a i
  set B := ∑ i ∈ I, b i
  have hA : 0 < A := Finset.sum_pos ha hne
  have hB : 0 < B := Finset.sum_pos hb hne
  have hterm : ∀ i ∈ I,
      a i * (Real.log (b i / a i) - Real.log (B / A)) ≤ b i * (A / B) - a i := by
    intro i hi
    have hai := ha i hi
    have hbi := hb i hi
    have hratio : 0 < (b i / a i) / (B / A) := div_pos (div_pos hbi hai) (div_pos hB hA)
    have hlog_sub : Real.log (b i / a i) - Real.log (B / A) = Real.log ((b i / a i) / (B / A)) :=
      (Real.log_div (ne_of_gt (div_pos hbi hai)) (ne_of_gt (div_pos hB hA))).symm
    rw [hlog_sub]
    have hle := Real.log_le_sub_one_of_pos hratio
    have hmul := mul_le_mul_of_nonneg_left hle (le_of_lt hai)
    have hsimp : a i * ((b i / a i) / (B / A) - 1) = b i * (A / B) - a i := by
      field_simp [ne_of_gt hai, ne_of_gt hA, ne_of_gt hB]
    linarith
  have hsum := Finset.sum_le_sum hterm
  have hLHS : ∑ i ∈ I, a i * (Real.log (b i / a i) - Real.log (B / A)) =
      (∑ i ∈ I, a i * Real.log (b i / a i)) - A * Real.log (B / A) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    rfl
  have hRHS : ∑ i ∈ I, (b i * (A / B) - a i) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
    have : B * (A / B) = A := by field_simp [ne_of_gt hB]
    linarith
  linarith

/-- **Elementary Entropy-Product Bound (`pd06_mul_log_div_le`):**
For `0 < Q ≤ C`, `0 < T`, and `T ≤ K * C` with `1 ≤ K`,
`Q * log (T / Q) ≤ C * (log K + 1)`. -/
theorem pd06_mul_log_div_le {Q C T K : ℝ}
    (hQ : 0 < Q) (hQC : Q ≤ C) (hT : 0 < T) (hTK : T ≤ K * C) (hK : 1 ≤ K) :
    Q * Real.log (T / Q) ≤ C * (Real.log K + 1) := by
  have hC : 0 < C := lt_of_lt_of_le hQ hQC
  have hKpos : 0 < K := by linarith
  have h1 : Real.log (T / Q) ≤ Real.log (K * C / Q) :=
    Real.log_le_log (div_pos hT hQ) (div_le_div_of_nonneg_right hTK (le_of_lt hQ))
  have h2 : Real.log (K * C / Q) = Real.log K + Real.log (C / Q) := by
    rw [mul_div_assoc, Real.log_mul (ne_of_gt hKpos) (ne_of_gt (div_pos hC hQ))]
  have h3 : Real.log (C / Q) ≤ C / Q - 1 := Real.log_le_sub_one_of_pos (div_pos hC hQ)
  have h4 : Q * Real.log (C / Q) ≤ C - Q := by
    have := mul_le_mul_of_nonneg_left h3 (le_of_lt hQ)
    have hsimp : Q * (C / Q - 1) = C - Q := by field_simp [ne_of_gt hQ]
    linarith
  have h5 : Q * Real.log K ≤ C * Real.log K :=
    mul_le_mul_of_nonneg_right hQC (Real.log_nonneg hK)
  have h6 : Q * Real.log (T / Q) ≤ Q * Real.log K + Q * Real.log (C / Q) := by
    have := mul_le_mul_of_nonneg_left (h1.trans_eq h2) (le_of_lt hQ)
    linarith
  linarith

end PNP.PD06InformationTransferTreeCore
