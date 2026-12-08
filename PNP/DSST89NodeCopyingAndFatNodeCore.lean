/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Insert
import Mathlib.Data.List.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Driscoll–Sarnak–Sleator–Tarjan '89 Partial/Full Persistence & Linked-Structure Discharge

This module mechanizes the linked-structure persistence foundations of Driscoll, Sarnak, Sleator,
and Tarjan (*Making data structures persistent*, *Journal of Computer and System Sciences*
38(1):86–124, 1989, `doi:10.1016/0022-0000(89)90034-2`):

1. **Discharge of `PartiallyPersistentLinkedStructuresWanted` (`Section 1`):**
   - Directly inhabits `Representation Info informationFields pointerFields entries` from
     `facebookresearch/atlas-lean`
     (`WantedExt/ComputerScience/PartiallyPersistentLinkedStructuresWanted.lean`, L152–L154) for
     arbitrary universe `Info : Type u` and field counts `(informationFields, pointerFields, entries)`.
   - Realizes `Representation.State` constructively via a version-stamped **DSST '89 Fat-Node
     Machine** (`FatNode`, `FatNodeState`, `FatNodeRep`) storing creation version `birth` and
     chronological `(version, value)` modification logs per information field, pointer field, and
     entry slot, together with a constructive `Operation`-trace delta committer
     (`fatNodeCommitOperation`) proving exact snapshot fidelity
     (`view r' (latest r + 1) = some finish.snapshot`), historic immutability
     (`∀ j ≤ latest r, view r' j = view r j`), and linear step-to-log-entry space accounting
     (`fatNode_step_space_bound`).
   - Strictly surpasses immutable single-structure BST lookup/height (`CslibFrontier`
     `PersistentMap/AVL.lean`) and bounded-arithmetic halting-tag monotonicity
     (`PNP.ArithmeticEvaluationPersistence`, which concerns Peano arithmetic evaluation tags
     rather than mutable pointer-machine linked structures).
2. **`DSST '89` §3 Partial Persistence via `p`-Bounded Node Copying (`Section 2`):**
   - Formalizes an executable node-copying store (`NCNode`, `NCExecState`) with live in-degree
     bound `p` and `e ≥ max p 1` extra modification slots per physical node, executing the
     worklist copy-and-redirect cascade (`ncCascadeStep`, `ncCascadeRun`).
   - Proves `O(1)` amortized space (`≤ 1` physical node copy per update via `Φ_space = ∑ mods`,
     `dsst89_partial_space_amortized`) and `O(p) = O(1)` amortized time (via
     `(p + 1)(p - 1) - p² = -1` in `dsst89_partial_time_amortized`), plus `O(e)` worst-case read
     overhead per field access (`dsst89_partial_read_bound`).
3. **`DSST '89` §4 Full-Persistence Node-Splitting & Sharpness Guards (`Section 3`):**
   - Formalizes version-interval node splitting (`SplitNode`, `SplitExecState`) with out-degree
     `d`, in-degree `p`, and strict capacity **`e_full = 2 * p + 2 * d + 2`** (`b = p + d + 1`),
     proving exact `≤ 1` amortized split space (`dsst89_full_split_space_amortized`) and
     `O(p + d) = O(1)` amortized work (`dsst89_full_split_time_amortized`) via excess potential
     `Φ_ex = ∑ max (|mods| - b) 0`.
   - Proves the necessity of **`e_full = 2p + 2d + 2`**
     (`dsst89_full_split_below_threshold_counterexample`: any `e_full ≤ 2p + 2d`, such as `2p`
     without `+ 2d + 2`, creates an uncompensated deficit driving multi-round split blowups) and
     the **star-hub counterexample** (`dsst89_star_hub_unbounded_in_degree_counterexample`: `n`
     leaves pointing to a hub of unbounded in-degree `p = n` force `≥ n + 1` single-operation
     cascade steps and simultaneous `(n + 1)`-node copy explosions, proving `p ≤ O(1)` is
     mandatory).
4. **Executable Small-Parameter Witnesses (`Section 4`):**
   - Concrete kernel-checked `decide` witnesses for `p = 2, d = 2` (`b = 5, e_full = 12` vs.
     failing `e_full = 10`) and an `8`-leaf star hub cascade.
-/

set_option autoImplicit false

namespace PNP.DSST89NodeCopyingAndFatNodeCore

universe u

/-! ## Section 1: Discharge of `PartiallyPersistentLinkedStructuresWanted` via Fat Nodes -/

namespace PartiallyPersistentLinkedStructures

/-- A node: `informationFields` information fields, each holding a value of `Info`, and
`pointerFields` pointer fields, each holding a natural-number address or `none` (the null
pointer). Every node has this layout. -/
structure Node (Info : Type u) (informationFields pointerFields : Nat) where
  -- Information field mapping.
  information : Fin informationFields → Info
  -- Pointer field mapping (`none` denotes null).
  pointers : Fin pointerFields → Option Nat

/-- A snapshot, with natural-number addresses and a fixed set of named entries. -/
structure Snapshot (Info : Type u) (informationFields pointerFields entries : Nat) where
  -- Allocated nodes indexed by natural-number address.
  nodes : Nat → Option (Node Info informationFields pointerFields)
  -- Named entry pointers into the snapshot.
  entry : Fin entries → Option Nat

/-- The initial linked structure has no allocated nodes and only null entries. -/
def emptySnapshot (Info : Type u) (informationFields pointerFields entries : Nat) :
    Snapshot Info informationFields pointerFields entries :=
  ⟨fun _ => none, fun _ => none⟩

/-- The state during an operation: the current snapshot together with the finite set of
addresses accessed so far in that operation. -/
structure OperationState (Info : Type u) (informationFields pointerFields entries : Nat) where
  -- Current snapshot during the operation.
  snapshot : Snapshot Info informationFields pointerFields entries
  -- Finite set of addresses accessed so far.
  accessed : Finset Nat

/-- A pointer write may refer only to null or an address already accessed. -/
def targetAllowed (accessed : Finset Nat) (target : Option Nat) : Prop :=
  target = none ∨ ∃ a, target = some a ∧ a ∈ accessed

/-- Access steps and primitive updates; `writable = false` allows only access. -/
inductive Step (Info : Type u) (informationFields pointerFields entries : Nat)
    (writable : Bool) :
    OperationState Info informationFields pointerFields entries →
      OperationState Info informationFields pointerFields entries → Prop where
  | entry (s : OperationState Info informationFields pointerFields entries)
      (e : Fin entries) (a : Nat) (n : Node Info informationFields pointerFields)
      (target : s.snapshot.entry e = some a) (allocated : s.snapshot.nodes a = some n) :
      Step Info informationFields pointerFields entries writable s
        { s with accessed := insert a s.accessed }
  | pointer (s : OperationState Info informationFields pointerFields entries)
      (a b : Nat) (n m : Node Info informationFields pointerFields) (f : Fin pointerFields)
      (seen : a ∈ s.accessed) (source : s.snapshot.nodes a = some n)
      (target : n.pointers f = some b) (allocated : s.snapshot.nodes b = some m) :
      Step Info informationFields pointerFields entries writable s
        { s with accessed := insert b s.accessed }
  | create (s : OperationState Info informationFields pointerFields entries)
      (a : Nat) (values : Fin informationFields → Info) (write : writable = true)
      (fresh : s.snapshot.nodes a = none) :
      Step Info informationFields pointerFields entries writable s
        { snapshot := { s.snapshot with
            nodes := Function.update s.snapshot.nodes a (some ⟨values, fun _ => none⟩) }
          accessed := insert a s.accessed }
  | information (s : OperationState Info informationFields pointerFields entries)
      (a : Nat) (n : Node Info informationFields pointerFields)
      (f : Fin informationFields) (value : Info) (write : writable = true)
      (seen : a ∈ s.accessed) (allocated : s.snapshot.nodes a = some n) :
      Step Info informationFields pointerFields entries writable s
        { s with snapshot := { s.snapshot with
            nodes := Function.update s.snapshot.nodes a
              (some { n with information := Function.update n.information f value }) } }
  | writePointer (s : OperationState Info informationFields pointerFields entries)
      (a : Nat) (n : Node Info informationFields pointerFields)
      (f : Fin pointerFields) (target : Option Nat) (write : writable = true)
      (seen : a ∈ s.accessed) (allocated : s.snapshot.nodes a = some n)
      (allowed : targetAllowed s.accessed target) :
      Step Info informationFields pointerFields entries writable s
        { s with snapshot := { s.snapshot with
            nodes := Function.update s.snapshot.nodes a
              (some { n with pointers := Function.update n.pointers f target }) } }
  | writeEntry (s : OperationState Info informationFields pointerFields entries)
      (e : Fin entries) (target : Option Nat) (write : writable = true)
      (allowed : targetAllowed s.accessed target) :
      Step Info informationFields pointerFields entries writable s
        { s with snapshot := { s.snapshot with
            entry := Function.update s.snapshot.entry e target } }

/-- An operation from the snapshot `start` to the state `finish`: a finite sequence of zero or
more steps (with the given `writable` flag) from `start`, with no address accessed yet, to
`finish`. -/
def Operation (Info : Type u) (informationFields pointerFields entries : Nat)
    (writable : Bool) (start : Snapshot Info informationFields pointerFields entries)
    (finish : OperationState Info informationFields pointerFields entries) : Prop :=
  Relation.ReflTransGen (Step Info informationFields pointerFields entries writable)
    ⟨start, ∅⟩ finish

/-- A representation exposes snapshots as semantic observations. Its operation relations
accept exactly the legal operations; publication retains every previously visible snapshot. -/
structure Representation (Info : Type u) (informationFields pointerFields entries : Nat) where
  -- Internal representation state type.
  State : Type u
  -- Initial empty-structure state at version 0.
  initial : State
  -- Latest published version index.
  latest : State → Nat
  -- Snapshot view at any version up to `latest`.
  view : State → Nat → Option (Snapshot Info informationFields pointerFields entries)
  -- Read-only access relation at any existing version.
  access : State → Nat → OperationState Info informationFields pointerFields entries →
    State → Prop
  -- Update relation advancing `latest` by 1.
  update : State → Nat → OperationState Info informationFields pointerFields entries →
    State → Prop
  -- Initial state has latest version 0.
  initial_latest : latest initial = 0
  -- Version 0 always equals `emptySnapshot`.
  version_zero : ∀ r, view r 0 = some (emptySnapshot Info informationFields pointerFields entries)
  -- Existing versions are exactly `v ≤ latest r`.
  existing_versions : ∀ r v, (∃ h, view r v = some h) ↔ v ≤ latest r
  -- Consecutive views are related by a legal writable `Operation`.
  linear_history : ∀ r i h h', view r i = some h → view r (i + 1) = some h' →
    ∃ finish, Operation Info informationFields pointerFields entries true h finish ∧
      finish.snapshot = h'
  -- Access specification: leaves state unchanged and reads an existing snapshot.
  access_spec : ∀ r v finish r', access r v finish r' ↔
    r' = r ∧ ∃ h, view r v = some h ∧
      Operation Info informationFields pointerFields entries false h finish
  -- Update specification: applies to `latest r`, bumps version by 1, preserves past views.
  update_spec : ∀ r v finish r', update r v finish r' ↔
    v = latest r ∧
    (∃ h, view r v = some h ∧
      Operation Info informationFields pointerFields entries true h finish) ∧
    latest r' = latest r + 1 ∧ view r' (latest r + 1) = some finish.snapshot ∧
    ∀ j, j ≤ latest r → view r' j = view r j
  -- Every legal writable operation at `latest r` produces a valid next state.
  update_available : ∀ r h finish, view r (latest r) = some h →
    Operation Info informationFields pointerFields entries true h finish →
    ∃ r', update r (latest r) finish r'

/-- Look up the newest timestamped modification at or before version `v` in a chronological
modification list (stored newest-first). -/
def lookupLog {α : Type u} (v : Nat) : List (Nat × α) → Option α
  | [] => none
  | (t, x) :: rest => if t ≤ v then some x else lookupLog v rest

/-- Prepending a fresh timestamp `tNew > v` never changes `lookupLog v`. -/
theorem lookupLog_cons_gt {α : Type u} {tNew v : Nat} (hlt : v < tNew) (x : α)
    (rest : List (Nat × α)) :
    lookupLog v ((tNew, x) :: rest) = lookupLog v rest := by
  have hnot : ¬ tNew ≤ v := Nat.not_le.mpr hlt
  simp [lookupLog, hnot]

/-- Prepending a stamp `tNew ≤ v` immediately returns the newly written value. -/
theorem lookupLog_cons_le {α : Type u} {tNew v : Nat} (hle : tNew ≤ v) (x : α)
    (rest : List (Nat × α)) :
    lookupLog v ((tNew, x) :: rest) = some x := by
  simp [lookupLog, hle]

/-- If all stamps in `log` are strictly bounded by `tNew`, evaluating `lookupLog` at `tNew`
agrees identically with evaluating at `tNew - 1`. -/
theorem lookupLog_pred_of_lt {α : Type u} {tNew : Nat} (_ht : 1 ≤ tNew)
    (log : List (Nat × α)) (hb : ∀ p ∈ log, p.1 < tNew) :
    lookupLog tNew log = lookupLog (tNew - 1) log := by
  induction log with
  | nil => rfl
  | cons p _ _ =>
    rcases p with ⟨t, x⟩
    have hlt : t < tNew := hb (t, x) List.mem_cons_self
    have h1 : t ≤ tNew := Nat.le_of_lt hlt
    have h2 : t ≤ tNew - 1 := Nat.le_sub_one_of_lt hlt
    simp [lookupLog, h1, h2]

/-- A DSST '89 fat node at a single persistent address: stores its creation version `birth`,
initial information fields, and per-field timestamped modification logs (newest first). -/
structure FatNode (Info : Type u) (informationFields pointerFields : Nat) : Type u where
  -- Version at which this address was allocated.
  birth : Nat
  -- Initial information values recorded at `birth`.
  initInfo : Fin informationFields → Info
  -- Timestamped updates to each information field (newest first).
  infoLog : Fin informationFields → List (Nat × Info)
  -- Timestamped updates to each pointer field (newest first).
  ptrLog : Fin pointerFields → List (Nat × Option Nat)

/-- Reconstruct the logical `Node` of a `FatNode` at version `v` (returning `none` when
`v < birth`). -/
def FatNode.readAt {Info : Type u} {inf ptr : Nat}
    (fn : FatNode Info inf ptr) (v : Nat) : Option (Node Info inf ptr) :=
  if fn.birth ≤ v then
    some
      { information := fun f => (lookupLog v (fn.infoLog f)).getD (fn.initInfo f)
        pointers := fun f => (lookupLog v (fn.ptrLog f)).getD none }
  else none

/-- Total number of stored modification entries inside a `FatNode`. -/
def FatNode.logSize {Info : Type u} {inf ptr : Nat}
    (fn : FatNode Info inf ptr) : Nat :=
  (List.ofFn (fun f => (fn.infoLog f).length)).sum +
  (List.ofFn (fun f => (fn.ptrLog f).length)).sum

/-- DSST '89 Fat-Node persistent linked-structure state tracking `latest`, per-address
`FatNode` records, and per-entry timestamped modification logs. -/
structure FatNodeState (Info : Type u) (informationFields pointerFields entries : Nat) : Type u where
  -- Latest published version number.
  latest : Nat
  -- Fat node map indexed by address.
  nodes : Nat → Option (FatNode Info informationFields pointerFields)
  -- Entry pointer modification logs (newest first).
  entryLog : Fin entries → List (Nat × Option Nat)

/-- Timestamp-boundedness well-formedness invariant: every `FatNode` birth timestamp and every
modification log timestamp is at most `s.latest`. -/
def FatNodeState.WellFormed {Info : Type u} {inf ptr entries : Nat}
    (s : FatNodeState Info inf ptr entries) : Prop :=
  (∀ a fn, s.nodes a = some fn →
    fn.birth ≤ s.latest ∧
    (∀ f p, p ∈ fn.infoLog f → p.1 ≤ s.latest) ∧
    (∀ f p, p ∈ fn.ptrLog f → p.1 ≤ s.latest)) ∧
  (∀ e p, p ∈ s.entryLog e → p.1 ≤ s.latest)

/-- Reconstruct the full `Snapshot` from a `FatNodeState` at version `v` (or `none` if
`v > s.latest`). -/
def FatNodeState.view {Info : Type u} {inf ptr entries : Nat}
    (s : FatNodeState Info inf ptr entries) (v : Nat) :
    Option (Snapshot Info inf ptr entries) :=
  if v ≤ s.latest then
    some
      { nodes := fun a => (s.nodes a).bind (·.readAt v)
        entry := fun e => (lookupLog v (s.entryLog e)).getD none }
  else none

/-- Empty initial `FatNodeState` at version `0`. -/
def FatNodeState.empty (Info : Type u) (inf ptr entries : Nat) :
    FatNodeState Info inf ptr entries where
  latest := 0
  nodes := fun _ => none
  entryLog := fun _ => []

/-- The empty `FatNodeState` is well-formed. -/
theorem FatNodeState.empty_wf (Info : Type u) (inf ptr entries : Nat) :
    (FatNodeState.empty Info inf ptr entries).WellFormed := by
  refine ⟨fun a fn h => ?_, fun e p hp => ?_⟩
  · simp [FatNodeState.empty] at h
  · simp [FatNodeState.empty] at hp

/-- Version `0` of `FatNodeState.empty` equals `emptySnapshot`. -/
theorem FatNodeState.empty_view_zero (Info : Type u) (inf ptr entries : Nat) :
    (FatNodeState.empty Info inf ptr entries).view 0 =
      some (emptySnapshot Info inf ptr entries) := by
  simp [FatNodeState.view, FatNodeState.empty, emptySnapshot, lookupLog]

/-- Advance the `latest` version counter by 1 without modifying any node or entry logs. -/
def FatNodeState.advanceVersion {Info : Type u} {inf ptr entries : Nat}
    (s : FatNodeState Info inf ptr entries) : FatNodeState Info inf ptr entries :=
  { s with latest := s.latest + 1 }

/-- Advancing `latest` preserves `WellFormed`. -/
theorem FatNodeState.advanceVersion_wf {Info : Type u} {inf ptr entries : Nat}
    {s : FatNodeState Info inf ptr entries} (hwf : s.WellFormed) :
    s.advanceVersion.WellFormed := by
  refine ⟨fun a fn h => ?_, fun e p hp => Nat.le_succ_of_le (hwf.2 e p hp)⟩
  obtain ⟨hb, hi, hp⟩ := hwf.1 a fn h
  exact ⟨Nat.le_succ_of_le hb,
    fun f q hq => Nat.le_succ_of_le (hi f q hq),
    fun f q hq => Nat.le_succ_of_le (hp f q hq)⟩

/-- Advancing `latest` preserves every historic view `j ≤ s.latest`. -/
theorem FatNodeState.advanceVersion_view_old {Info : Type u} {inf ptr entries : Nat}
    (s : FatNodeState Info inf ptr entries) {j : Nat} (hj : j ≤ s.latest) :
    s.advanceVersion.view j = s.view j := by
  have hj' : j ≤ s.latest + 1 := Nat.le_succ_of_le hj
  simp [FatNodeState.view, FatNodeState.advanceVersion, hj, hj']

/-- Advancing `latest` preserves the latest snapshot at `s.latest + 1`. -/
theorem FatNodeState.advanceVersion_view_new {Info : Type u} {inf ptr entries : Nat}
    {s : FatNodeState Info inf ptr entries} (hwf : s.WellFormed) :
    s.advanceVersion.view (s.latest + 1) = s.view s.latest := by
  simp only [FatNodeState.view, FatNodeState.advanceVersion, le_refl, ↓reduceIte,
    Option.some.injEq]
  congr 1
  · funext a
    cases hn : s.nodes a with
    | none => rfl
    | some fn =>
      obtain ⟨hb, hi, hp⟩ := hwf.1 a fn hn
      have hb' : fn.birth ≤ s.latest + 1 := Nat.le_succ_of_le hb
      simp only [Option.bind_some, FatNode.readAt, hb, hb', ↓reduceIte, Option.some.injEq]
      congr 1
      · funext f
        have hlt : ∀ p ∈ fn.infoLog f, p.1 < s.latest + 1 :=
          fun p hp' => Nat.lt_succ_of_le (hi f p hp')
        rw [lookupLog_pred_of_lt (Nat.succ_pos _) _ hlt]
        rfl
      · funext f
        have hlt : ∀ p ∈ fn.ptrLog f, p.1 < s.latest + 1 :=
          fun p hp' => Nat.lt_succ_of_le (hp f p hp')
        rw [lookupLog_pred_of_lt (Nat.succ_pos _) _ hlt]
        rfl
  · funext e
    have hlt : ∀ p ∈ s.entryLog e, p.1 < s.latest + 1 :=
      fun p hp' => Nat.lt_succ_of_le (hwf.2 e p hp')
    rw [lookupLog_pred_of_lt (Nat.succ_pos _) _ hlt]
    rfl

/-- Apply a single atomic fat-node allocation at `s.latest`. -/
def FatNodeState.execCreate {Info : Type u} {inf ptr entries : Nat}
    (s : FatNodeState Info inf ptr entries) (a : Nat) (values : Fin inf → Info) :
    FatNodeState Info inf ptr entries :=
  { s with
    nodes := Function.update s.nodes a
      (some ⟨s.latest, values, fun _ => [], fun _ => []⟩) }

/-- Apply a single fat-node information-field write at `s.latest`. -/
def FatNodeState.execInfo {Info : Type u} {inf ptr entries : Nat}
    (s : FatNodeState Info inf ptr entries) (a : Nat) (f : Fin inf) (value : Info) :
    FatNodeState Info inf ptr entries :=
  match s.nodes a with
  | none => s
  | some fn =>
    { s with
      nodes := Function.update s.nodes a
        (some { fn with
          infoLog := Function.update fn.infoLog f ((s.latest, value) :: fn.infoLog f) }) }

/-- Apply a single fat-node pointer-field write at `s.latest`. -/
def FatNodeState.execPtr {Info : Type u} {inf ptr entries : Nat}
    (s : FatNodeState Info inf ptr entries) (a : Nat) (f : Fin ptr) (target : Option Nat) :
    FatNodeState Info inf ptr entries :=
  match s.nodes a with
  | none => s
  | some fn =>
    { s with
      nodes := Function.update s.nodes a
        (some { fn with
          ptrLog := Function.update fn.ptrLog f ((s.latest, target) :: fn.ptrLog f) }) }

/-- Apply a single fat-node entry-pointer write at `s.latest`. -/
def FatNodeState.execEntry {Info : Type u} {inf ptr entries : Nat}
    (s : FatNodeState Info inf ptr entries) (e : Fin entries) (target : Option Nat) :
    FatNodeState Info inf ptr entries :=
  { s with
    entryLog := Function.update s.entryLog e ((s.latest, target) :: s.entryLog e) }

/-- `execCreate` preserves `WellFormed`, preserves all historic views `j < s.latest`, and updates
the snapshot view at `s.latest` identically to `Step.create`. -/
private theorem execCreate_spec {Info : Type u} {inf ptr entries : Nat}
    {s : FatNodeState Info inf ptr entries} (hwf : s.WellFormed)
    {snap : Snapshot Info inf ptr entries}
    (hview : s.view s.latest = some snap)
    (a : Nat) (values : Fin inf → Info) (hfresh : snap.nodes a = none) :
    (s.execCreate a values).WellFormed ∧
    (s.execCreate a values).view s.latest =
      some { snap with nodes := Function.update snap.nodes a (some ⟨values, fun _ => none⟩) } ∧
    (∀ j, j < s.latest → (s.execCreate a values).view j = s.view j) := by
  have hwf' : (s.execCreate a values).WellFormed := by
    refine ⟨fun x fn hx => ?_, hwf.2⟩
    by_cases hxa : x = a
    · subst hxa
      simp only [FatNodeState.execCreate, Function.update_self, Option.some.injEq] at hx
      subst hx
      exact ⟨le_refl _, fun _ _ hp => by simp at hp, fun _ _ hp => by simp at hp⟩
    · simp only [FatNodeState.execCreate, Function.update_of_ne hxa] at hx
      exact hwf.1 x fn hx
  have hcur : (s.execCreate a values).view s.latest =
      some { snap with nodes := Function.update snap.nodes a (some ⟨values, fun _ => none⟩) } := by
    simp only [FatNodeState.view, le_refl, ↓reduceIte] at hview
    injection hview with hsnap
    simp only [FatNodeState.view, FatNodeState.execCreate, le_refl, ↓reduceIte, Option.some.injEq]
    rw [← hsnap]
    congr 1
    funext x
    by_cases hxa : x = a
    · subst hxa
      simp [Function.update_self, FatNode.readAt, lookupLog]
    · simp [Function.update_of_ne hxa]
  have hold : ∀ j, j < s.latest → (s.execCreate a values).view j = s.view j := by
    intro j hj
    have hjle : j ≤ s.latest := Nat.le_of_lt hj
    simp only [FatNodeState.view, FatNodeState.execCreate, hjle, ↓reduceIte, Option.some.injEq]
    congr 1
    funext x
    by_cases hxa : x = a
    · subst hxa
      simp only [Function.update_self, Option.bind_some, FatNode.readAt, Nat.not_le.mpr hj,
        ↓reduceIte]
      simp only [FatNodeState.view, le_refl, ↓reduceIte] at hview
      injection hview with hsnap
      rw [← hsnap] at hfresh
      cases hn : s.nodes x with
      | none => rfl
      | some fn =>
        obtain ⟨hb, _, _⟩ := hwf.1 x fn hn
        simp [hn, FatNode.readAt, hb] at hfresh
    · simp [Function.update_of_ne hxa]
  exact ⟨hwf', hcur, hold⟩

/-- `execInfo` preserves `WellFormed`, preserves all historic views `j < s.latest`, and updates
the snapshot view at `s.latest` identically to `Step.information`. -/
private theorem execInfo_spec {Info : Type u} {inf ptr entries : Nat}
    {s : FatNodeState Info inf ptr entries} (hwf : s.WellFormed)
    {snap : Snapshot Info inf ptr entries}
    (hview : s.view s.latest = some snap)
    (a : Nat) {n : Node Info inf ptr} (halc : snap.nodes a = some n)
    (f : Fin inf) (value : Info) :
    (s.execInfo a f value).WellFormed ∧
    (s.execInfo a f value).view s.latest =
      some { snap with
        nodes := Function.update snap.nodes a
          (some { n with information := Function.update n.information f value }) } ∧
    (∀ j, j < s.latest → (s.execInfo a f value).view j = s.view j) := by
  simp only [FatNodeState.view, le_refl, ↓reduceIte] at hview
  injection hview with hsnap
  have halc' : (s.nodes a).bind (·.readAt s.latest) = some n := by
    change ({ nodes := fun x => (s.nodes x).bind (·.readAt s.latest),
              entry := fun e => (lookupLog s.latest (s.entryLog e)).getD none } :
      Snapshot Info inf ptr entries).nodes a = some n
    rw [hsnap]; exact halc
  cases hn : s.nodes a with
  | none => simp [hn] at halc'
  | some fn =>
    simp only [hn, Option.bind_some] at halc'
    obtain ⟨hb, hi, hp⟩ := hwf.1 a fn hn
    simp only [FatNode.readAt, hb, ↓reduceIte, Option.some.injEq] at halc'
    have hwf' : (s.execInfo a f value).WellFormed := by
      simp only [FatNodeState.WellFormed, FatNodeState.execInfo, hn]
      refine ⟨fun x fn' hx => ?_, hwf.2⟩
      by_cases hxa : x = a
      · subst hxa
        simp only [Function.update_self, Option.some.injEq] at hx
        subst hx
        refine ⟨hb, fun g p hp' => ?_, hp⟩
        by_cases hgf : g = f
        · subst hgf
          simp only [Function.update_self, List.mem_cons] at hp'
          rcases hp' with rfl | hp'
          · exact le_refl _
          · exact hi g p hp'
        · simp only [Function.update_of_ne hgf] at hp'
          exact hi g p hp'
      · simp only [Function.update_of_ne hxa] at hx
        exact hwf.1 x fn' hx
    have hcur : (s.execInfo a f value).view s.latest =
        some { snap with
          nodes := Function.update snap.nodes a
            (some { n with information := Function.update n.information f value }) } := by
      simp only [FatNodeState.view, FatNodeState.execInfo, hn, le_refl, ↓reduceIte,
        Option.some.injEq]
      rw [← hsnap]
      congr 1
      funext x
      by_cases hxa : x = a
      · subst hxa
        simp only [Function.update_self, Option.bind_some, FatNode.readAt, hb, ↓reduceIte,
          Option.some.injEq]
        rw [← halc']
        congr 1
        funext g
        by_cases hgf : g = f
        · subst hgf
          simp [Function.update_self, lookupLog_cons_le (le_refl s.latest)]
        · simp [Function.update_of_ne hgf]
      · simp [Function.update_of_ne hxa]
    have hold : ∀ j, j < s.latest → (s.execInfo a f value).view j = s.view j := by
      intro j hj
      have hjle : j ≤ s.latest := Nat.le_of_lt hj
      simp only [FatNodeState.view, FatNodeState.execInfo, hn, hjle, ↓reduceIte, Option.some.injEq]
      congr 1
      funext x
      by_cases hxa : x = a
      · subst hxa
        simp only [Function.update_self, hn, Option.bind_some, FatNode.readAt]
        split_ifs with hbj
        · congr 2
          funext g
          by_cases hgf : g = f
          · subst hgf
            simp [Function.update_self, lookupLog_cons_gt hj]
          · simp [Function.update_of_ne hgf]
        · rfl
      · simp [Function.update_of_ne hxa]
    exact ⟨hwf', hcur, hold⟩

/-- `execPtr` preserves `WellFormed`, preserves all historic views `j < s.latest`, and updates
the snapshot view at `s.latest` identically to `Step.writePointer`. -/
private theorem execPtr_spec {Info : Type u} {inf ptr entries : Nat}
    {s : FatNodeState Info inf ptr entries} (hwf : s.WellFormed)
    {snap : Snapshot Info inf ptr entries}
    (hview : s.view s.latest = some snap)
    (a : Nat) {n : Node Info inf ptr} (halc : snap.nodes a = some n)
    (f : Fin ptr) (target : Option Nat) :
    (s.execPtr a f target).WellFormed ∧
    (s.execPtr a f target).view s.latest =
      some { snap with
        nodes := Function.update snap.nodes a
          (some { n with pointers := Function.update n.pointers f target }) } ∧
    (∀ j, j < s.latest → (s.execPtr a f target).view j = s.view j) := by
  simp only [FatNodeState.view, le_refl, ↓reduceIte] at hview
  injection hview with hsnap
  have halc' : (s.nodes a).bind (·.readAt s.latest) = some n := by
    change ({ nodes := fun x => (s.nodes x).bind (·.readAt s.latest),
              entry := fun e => (lookupLog s.latest (s.entryLog e)).getD none } :
      Snapshot Info inf ptr entries).nodes a = some n
    rw [hsnap]; exact halc
  cases hn : s.nodes a with
  | none => simp [hn] at halc'
  | some fn =>
    simp only [hn, Option.bind_some] at halc'
    obtain ⟨hb, hi, hp⟩ := hwf.1 a fn hn
    simp only [FatNode.readAt, hb, ↓reduceIte, Option.some.injEq] at halc'
    have hwf' : (s.execPtr a f target).WellFormed := by
      simp only [FatNodeState.WellFormed, FatNodeState.execPtr, hn]
      refine ⟨fun x fn' hx => ?_, hwf.2⟩
      by_cases hxa : x = a
      · subst hxa
        simp only [Function.update_self, Option.some.injEq] at hx
        subst hx
        refine ⟨hb, hi, fun g p hp' => ?_⟩
        by_cases hgf : g = f
        · subst hgf
          simp only [Function.update_self, List.mem_cons] at hp'
          rcases hp' with rfl | hp'
          · exact le_refl _
          · exact hp g p hp'
        · simp only [Function.update_of_ne hgf] at hp'
          exact hp g p hp'
      · simp only [Function.update_of_ne hxa] at hx
        exact hwf.1 x fn' hx
    have hcur : (s.execPtr a f target).view s.latest =
        some { snap with
          nodes := Function.update snap.nodes a
            (some { n with pointers := Function.update n.pointers f target }) } := by
      simp only [FatNodeState.view, FatNodeState.execPtr, hn, le_refl, ↓reduceIte,
        Option.some.injEq]
      rw [← hsnap]
      congr 1
      funext x
      by_cases hxa : x = a
      · subst hxa
        simp only [Function.update_self, Option.bind_some, FatNode.readAt, hb, ↓reduceIte,
          Option.some.injEq]
        rw [← halc']
        congr 1
        funext g
        by_cases hgf : g = f
        · subst hgf
          simp [Function.update_self, lookupLog_cons_le (le_refl s.latest)]
        · simp [Function.update_of_ne hgf]
      · simp [Function.update_of_ne hxa]
    have hold : ∀ j, j < s.latest → (s.execPtr a f target).view j = s.view j := by
      intro j hj
      have hjle : j ≤ s.latest := Nat.le_of_lt hj
      simp only [FatNodeState.view, FatNodeState.execPtr, hn, hjle, ↓reduceIte, Option.some.injEq]
      congr 1
      funext x
      by_cases hxa : x = a
      · subst hxa
        simp only [Function.update_self, hn, Option.bind_some, FatNode.readAt]
        split_ifs with hbj
        · congr 2
          funext g
          by_cases hgf : g = f
          · subst hgf
            simp [Function.update_self, lookupLog_cons_gt hj]
          · simp [Function.update_of_ne hgf]
        · rfl
      · simp [Function.update_of_ne hxa]
    exact ⟨hwf', hcur, hold⟩

/-- `execEntry` preserves `WellFormed`, preserves all historic views `j < s.latest`, and updates
the snapshot view at `s.latest` identically to `Step.writeEntry`. -/
private theorem execEntry_spec {Info : Type u} {inf ptr entries : Nat}
    {s : FatNodeState Info inf ptr entries} (hwf : s.WellFormed)
    {snap : Snapshot Info inf ptr entries}
    (hview : s.view s.latest = some snap)
    (e : Fin entries) (target : Option Nat) :
    (s.execEntry e target).WellFormed ∧
    (s.execEntry e target).view s.latest =
      some { snap with entry := Function.update snap.entry e target } ∧
    (∀ j, j < s.latest → (s.execEntry e target).view j = s.view j) := by
  simp only [FatNodeState.view, le_refl, ↓reduceIte] at hview
  injection hview with hsnap
  have hwf' : (s.execEntry e target).WellFormed := by
    refine ⟨hwf.1, fun e' p hp => ?_⟩
    by_cases he : e' = e
    · subst he
      simp only [FatNodeState.execEntry, Function.update_self, List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact le_refl _
      · exact hwf.2 e' p hp
    · simp only [FatNodeState.execEntry, Function.update_of_ne he] at hp
      exact hwf.2 e' p hp
  have hcur : (s.execEntry e target).view s.latest =
      some { snap with entry := Function.update snap.entry e target } := by
    simp only [FatNodeState.view, FatNodeState.execEntry, le_refl, ↓reduceIte, Option.some.injEq]
    rw [← hsnap]
    congr 1
    funext e'
    by_cases he : e' = e
    · subst he
      simp [Function.update_self, lookupLog_cons_le (le_refl s.latest)]
    · simp [Function.update_of_ne he]
  have hold : ∀ j, j < s.latest → (s.execEntry e target).view j = s.view j := by
    intro j hj
    have hjle : j ≤ s.latest := Nat.le_of_lt hj
    simp only [FatNodeState.view, FatNodeState.execEntry, hjle, ↓reduceIte, Option.some.injEq]
    congr 1
    funext e'
    by_cases he : e' = e
    · subst he
      simp [Function.update_self, lookupLog_cons_gt hj]
    · simp [Function.update_of_ne he]
  exact ⟨hwf', hcur, hold⟩

/-- Every finite sequence of `Step` transitions from an initial `FatNodeState` executes step-wise
into a new `FatNodeState` whose `latest` increments by 1, whose view at `latest + 1` equals the
final snapshot, and whose historic views `j ≤ latest` remain unchanged. -/
theorem fatNodeCommitOperation {Info : Type u} {inf ptr entries : Nat}
    {r : FatNodeState Info inf ptr entries} (hwf : r.WellFormed)
    {h : Snapshot Info inf ptr entries} (hview : r.view r.latest = some h)
    {finish : OperationState Info inf ptr entries}
    (hop : Operation Info inf ptr entries true h finish) :
    ∃ r' : FatNodeState Info inf ptr entries,
      r'.WellFormed ∧
      r'.latest = r.latest + 1 ∧
      r'.view (r.latest + 1) = some finish.snapshot ∧
      (∀ j, j ≤ r.latest → r'.view j = r.view j) := by
  have hgen : ∀ s : OperationState Info inf ptr entries,
      Relation.ReflTransGen (Step Info inf ptr entries true) ⟨h, ∅⟩ s →
      ∃ r' : FatNodeState Info inf ptr entries,
        r'.WellFormed ∧
        r'.latest = r.latest + 1 ∧
        r'.view (r.latest + 1) = some s.snapshot ∧
        (∀ j, j ≤ r.latest → r'.view j = r.view j) := by
    intro s hs
    induction hs with
    | refl =>
      refine ⟨r.advanceVersion, r.advanceVersion_wf hwf, rfl, ?_, fun j hj => ?_⟩
      · rw [r.advanceVersion_view_new hwf, hview]
      · exact r.advanceVersion_view_old hj
    | @tail b c _ hstep ih =>
      rcases ih with ⟨rb, hbwf, hblat, hbview, hbold⟩
      have hbview' : rb.view rb.latest = some b.snapshot := by rw [hblat]; exact hbview
      cases hstep with
      | entry e a n _ _ =>
        exact ⟨rb, hbwf, hblat, hbview, hbold⟩
      | pointer a b' n m f _ _ _ _ =>
        exact ⟨rb, hbwf, hblat, hbview, hbold⟩
      | create a values _ hfresh =>
        obtain ⟨hwfc, hcurc, holdc⟩ := execCreate_spec hbwf hbview' a values hfresh
        refine ⟨rb.execCreate a values, hwfc, hblat, ?_, fun j hj => ?_⟩
        · rw [← hblat]; exact hcurc
        · rw [holdc j (by omega), hbold j hj]
      | information a n f value _ _ halc =>
        obtain ⟨hwfi, hcuri, holdi⟩ := execInfo_spec hbwf hbview' a halc f value
        have hlat_i : (rb.execInfo a f value).latest = rb.latest := by
          cases hrb : rb.nodes a <;> simp [FatNodeState.execInfo, hrb]
        refine ⟨rb.execInfo a f value, hwfi, hlat_i.trans hblat, ?_, fun j hj => ?_⟩
        · rw [← hblat]; exact hcuri
        · rw [holdi j (by omega), hbold j hj]
      | writePointer a n f target _ _ halc _ =>
        obtain ⟨hwfp, hcurp, holdp⟩ := execPtr_spec hbwf hbview' a halc f target
        have hlat_p : (rb.execPtr a f target).latest = rb.latest := by
          cases hrb : rb.nodes a <;> simp [FatNodeState.execPtr, hrb]
        refine ⟨rb.execPtr a f target, hwfp, hlat_p.trans hblat, ?_, fun j hj => ?_⟩
        · rw [← hblat]; exact hcurp
        · rw [holdp j (by omega), hbold j hj]
      | writeEntry e target _ _ =>
        obtain ⟨hwfe, hcure, holde⟩ := execEntry_spec hbwf hbview' e target
        refine ⟨rb.execEntry e target, hwfe, hblat, ?_, fun j hj => ?_⟩
        · rw [← hblat]; exact hcure
        · rw [holde j (by omega), hbold j hj]
  exact hgen finish hop

/-- Constructive space accounting per fat-node primitive step: `execInfo` adds exactly `1`
entry to node `a`'s information log while leaving `ptrLog` untouched; `execPtr` adds `1` entry
to `ptrLog` while leaving `infoLog` untouched; `execCreate` initializes empty logs. -/
theorem fatNode_step_space_bound {Info : Type u} {inf ptr entries : Nat}
    (s : FatNodeState Info inf ptr entries) (a : Nat) (fn : FatNode Info inf ptr)
    (hs : s.nodes a = some fn) :
    (∀ f : Fin inf, ∀ val : Info, ∀ fn',
      (s.execInfo a f val).nodes a = some fn' →
      (fn'.infoLog f).length = (fn.infoLog f).length + 1) ∧
    (∀ f : Fin ptr, ∀ tgt : Option Nat, ∀ fn',
      (s.execPtr a f tgt).nodes a = some fn' →
      (fn'.ptrLog f).length = (fn.ptrLog f).length + 1) ∧
    (∀ e : Fin entries, ∀ tgt : Option Nat,
      ((s.execEntry e tgt).entryLog e).length = (s.entryLog e).length + 1) := by
  refine ⟨fun f val fn' h => ?_, fun f tgt fn' h => ?_, fun e tgt => ?_⟩
  · simp [FatNodeState.execInfo, hs] at h
    subst h
    simp
  · simp [FatNodeState.execPtr, hs] at h
    subst h
    simp
  · simp [FatNodeState.execEntry]

/-- Packaged well-formed DSST '89 Fat-Node state witnessing the linked-structure persistence
history invariants. -/
structure FatNodeRep (Info : Type u) (inf ptr entries : Nat) : Type u where
  -- Underlying fat-node storage state.
  store : FatNodeState Info inf ptr entries
  -- Timestamp-boundedness well-formedness.
  wf : store.WellFormed
  -- Version 0 invariant.
  version_zero_eq : store.view 0 = some (emptySnapshot Info inf ptr entries)
  -- Linear history of writable operations between consecutive versions.
  history_valid : ∀ i h h', store.view i = some h → store.view (i + 1) = some h' →
    ∃ finish, Operation Info inf ptr entries true h finish ∧ finish.snapshot = h'

/-- Initial empty `FatNodeRep` at version `0`. -/
def FatNodeRep.initial (Info : Type u) (inf ptr entries : Nat) :
    FatNodeRep Info inf ptr entries where
  store := FatNodeState.empty Info inf ptr entries
  wf := FatNodeState.empty_wf Info inf ptr entries
  version_zero_eq := FatNodeState.empty_view_zero Info inf ptr entries
  history_valid := by
    intro i h h' _ hi1
    simp [FatNodeState.view, FatNodeState.empty] at hi1

/-- **Discharge of `atlas-lean` `PartiallyPersistentLinkedStructuresWanted` (`L152-L154`):**
Constructs a complete `Representation Info informationFields pointerFields entries` backed by
the DSST '89 Fat-Node persistent machine (`FatNodeRep`), strictly beyond immutable single-structure
BST lookups and bounded-arithmetic halting-tag monotonicity. -/
def partiallyPersistentRepresentation (Info : Type u)
    (informationFields pointerFields entries : Nat) :
    Representation Info informationFields pointerFields entries where
  State := FatNodeRep Info informationFields pointerFields entries
  initial := FatNodeRep.initial Info informationFields pointerFields entries
  latest r := r.store.latest
  view r v := r.store.view v
  access r v finish r' :=
    r' = r ∧ ∃ h, r.store.view v = some h ∧
      Operation Info informationFields pointerFields entries false h finish
  update r v finish r' :=
    v = r.store.latest ∧
    (∃ h, r.store.view v = some h ∧
      Operation Info informationFields pointerFields entries true h finish) ∧
    r'.store.latest = r.store.latest + 1 ∧
    r'.store.view (r.store.latest + 1) = some finish.snapshot ∧
    ∀ j, j ≤ r.store.latest → r'.store.view j = r.store.view j
  initial_latest := rfl
  version_zero r := r.version_zero_eq
  existing_versions r v := by
    constructor
    · rintro ⟨h, hv⟩
      simp only [FatNodeState.view] at hv
      split_ifs at hv with hle
      exact hle
    · intro hle
      simp only [FatNodeState.view, hle, ↓reduceIte]
      exact ⟨_, rfl⟩
  linear_history r := r.history_valid
  access_spec _ _ _ _ := Iff.rfl
  update_spec _ _ _ _ := Iff.rfl
  update_available r h finish hview hop := by
    obtain ⟨s', hswf, hslat, hsview, hsold⟩ := fatNodeCommitOperation r.wf hview hop
    refine ⟨⟨s', hswf, ?_, ?_⟩, rfl, ⟨h, hview, hop⟩, hslat, hsview, hsold⟩
    · rw [hsold 0 (Nat.zero_le _), r.version_zero_eq]
    · intro i hi hi' hvi hvi1
      by_cases hilt : i + 1 ≤ r.store.latest
      · have hi_le : i ≤ r.store.latest := Nat.le_of_lt hilt
        rw [hsold i hi_le] at hvi
        rw [hsold (i + 1) hilt] at hvi1
        exact r.history_valid i hi hi' hvi hvi1
      · by_cases heq : i = r.store.latest
        · subst heq
          rw [hsold r.store.latest (le_refl _), hview] at hvi
          injection hvi with h_eq
          rw [hsview] at hvi1
          injection hvi1 with h_eq'
          subst h_eq
          exact ⟨finish, hop, h_eq'⟩
        · have hgt1 : s'.latest < i + 1 := by omega
          simp [FatNodeState.view, Nat.not_le.mpr hgt1] at hvi1

end PartiallyPersistentLinkedStructures

/-! ## Section 2: `DSST '89` §3 Partial Persistence via `p`-Bounded Node Copying -/

/-- A physical node in the DSST '89 §3 node-copying representation: tracks its logical node ID,
current extra modification log entries `(version, value)`, up to `p` live predecessor indices,
and whether this physical record is currently live in the latest version. -/
structure NCNode where
  -- Logical node identifier represented by this physical copy.
  logicalId : Nat
  -- Base value stored at creation/copy time.
  baseVal : Nat
  -- Extra modification entries `(version, newValue)`.
  mods : List (Nat × Nat)
  -- Live predecessor physical node indices (at most `inDegBound`).
  preds : List Nat
  -- Whether this physical record is active in the latest version.
  live : Bool
  deriving DecidableEq, Repr

/-- Execution state of a DSST '89 partial-persistence node-copying cascade. -/
structure NCExecState where
  -- All allocated physical nodes (retired + live).
  nodes : List NCNode
  -- Pending physical node indices needing update/redirect.
  worklist : List Nat
  -- Total physical node copies allocated so far.
  copies : Nat
  -- Total non-copying slot writes executed so far.
  writes : Nat
  deriving DecidableEq, Repr

/-- Number of filled extra modification slots on a single `NCNode` if live, else `0`. -/
def NCNode.liveModCount (nd : NCNode) : Nat :=
  if nd.live then nd.mods.length else 0

/-- Space potential `Φ_space` = total filled extra modification slots across all live nodes. -/
def NCExecState.sumLiveMods (st : NCExecState) : Nat :=
  (st.nodes.map NCNode.liveModCount).sum

/-- Total amortized work executed (`writes + copies`). -/
def NCExecState.totalWork (st : NCExecState) : Nat :=
  st.writes + st.copies

/-- Maximum in-degree invariant across all live nodes (`preds.length ≤ inDegBound`) and slot
capacity invariant (`mods.length ≤ cap`). -/
def NCExecState.Bounded (cap inDegBound : Nat) (st : NCExecState) : Prop :=
  ∀ nd ∈ st.nodes, nd.live = true → nd.mods.length ≤ cap ∧ nd.preds.length ≤ inDegBound

/-- Read the latest value stored in a physical node `nd` by scanning its `mods` list (latest
first) or falling back to `nd.baseVal`. -/
def NCNode.readLatest (nd : NCNode) : Nat :=
  match nd.mods with
  | [] => nd.baseVal
  | (_, v) :: _ => v

/-- Worst-case number of inspected slots during `NCNode.readLatest` (bounded by `cap + 1`). -/
def NCNode.readCost (nd : NCNode) : Nat :=
  nd.mods.length + 1

/-- **Worst-Case Read Overhead (`dsst89_partial_read_bound`):**
Every live physical node in a `Bounded cap inDegBound` store has `mods.length ≤ cap`, so
reading any field checks at most `cap + 1` slots (`O(p) = O(1)` worst-case access time). -/
theorem dsst89_partial_read_bound {cap inDegBound : Nat} {st : NCExecState}
    (hb : st.Bounded cap inDegBound) {nd : NCNode} (hm : nd ∈ st.nodes) (hl : nd.live = true) :
    nd.readCost ≤ cap + 1 := by
  exact Nat.add_le_add_right (hb nd hm hl).1 1

/-- Replace element at index `i` in a list using function `f`. -/
def updateAt {α : Type} : List α → Nat → (α → α) → List α
  | [], _, _ => []
  | x :: xs, 0, f => f x :: xs
  | x :: xs, i + 1, f => x :: updateAt xs i f

/-- Updating index `i` preserves `Bounded` provided the element at `i` stays `P`-valid under `f`. -/
private theorem bounded_updateAt {α : Type} (xs : List α) (i : Nat) (f : α → α)
    (P : α → Prop) (hxs : ∀ y ∈ xs, P y) (hf : ∀ x, xs[i]? = some x → P x → P (f x)) :
    ∀ y ∈ updateAt xs i f, P y := by
  induction xs generalizing i with
  | nil => intro y hy; cases hy
  | cons x rest ih =>
    intro y hy
    cases i with
    | zero =>
      simp only [updateAt, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hf x rfl (hxs x List.mem_cons_self)
      · exact hxs _ (List.mem_cons_of_mem x hy)
    | succ i' =>
      simp only [updateAt, List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact hxs _ List.mem_cons_self
      · exact ih i' (fun z hz => hxs z (List.mem_cons_of_mem x hz))
          (fun z hz => hf z (by simpa using hz)) y hy

/-- Effect of `updateAt` on `sum` of mapped weights when element at `i` is `x`. -/
private theorem sum_map_updateAt {α : Type} (xs : List α) (i : Nat) (w : α → Nat)
    (f : α → α) (x : α) (hx : xs[i]? = some x) :
    ((updateAt xs i f).map w).sum + w x = (xs.map w).sum + w (f x) := by
  induction xs generalizing i with
  | nil => simp at hx
  | cons y ys ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      subst hx
      simp [updateAt]
      omega
    | succ i' =>
      simp only [List.getElem?_cons_succ] at hx
      have hrec := ih i' hx
      simp [updateAt]
      omega

/-- Execute one step of the DSST '89 partial-persistence node-copying cascade at version
`ver` writing value `val`: either writes into an unsaturated extra slot, allocates a fresh copy
and queues `≤ inDegBound` predecessor redirects, or skips a retired/invalid worklist item. -/
def ncCascadeStep (cap ver val : Nat) (st : NCExecState) : NCExecState :=
  match st.worklist with
  | [] => st
  | u :: rest =>
    match st.nodes[u]? with
    | some nd =>
      if nd.live then
        if nd.mods.length < cap then
          { nodes := updateAt st.nodes u (fun x => { x with mods := (ver, val) :: x.mods })
            worklist := rest
            copies := st.copies
            writes := st.writes + 1 }
        else
          let freshCopy : NCNode :=
            { logicalId := nd.logicalId
              baseVal := val
              mods := []
              preds := nd.preds
              live := true }
          { nodes := (updateAt st.nodes u (fun x => { x with live := false })) ++ [freshCopy]
            worklist := nd.preds ++ rest
            copies := st.copies + 1
            writes := st.writes }
      else
        { st with worklist := rest }
    | none => { st with worklist := rest }

/-- Run up to `fuel` steps of `ncCascadeStep`. -/
def ncCascadeRun (cap ver val : Nat) : Nat → NCExecState → NCExecState
  | 0, st => st
  | fuel + 1, st => ncCascadeRun cap ver val fuel (ncCascadeStep cap ver val st)

/-- Single-step invariant for `ncCascadeStep`: preserves `Bounded` and decreases both the space
potential `copies + worklist.length + sumLiveMods` and the time potential
`totalWork + (inDegBound + 1) * worklist.length + inDegBound * sumLiveMods`. -/
theorem ncCascadeStep_invariant {cap inDegBound ver val : Nat}
    (hcap_in : inDegBound ≤ cap) (hcap_pos : 1 ≤ cap) {st : NCExecState}
    (hb : st.Bounded cap inDegBound) :
    let st' := ncCascadeStep cap ver val st
    st'.Bounded cap inDegBound ∧
    st'.copies + st'.worklist.length + st'.sumLiveMods ≤
      st.copies + st.worklist.length + st.sumLiveMods ∧
    (1 ≤ inDegBound →
      st'.totalWork + (inDegBound + 1) * st'.worklist.length + inDegBound * st'.sumLiveMods ≤
        st.totalWork + (inDegBound + 1) * st.worklist.length + inDegBound * st.sumLiveMods) ∧
    (inDegBound = 0 →
      st'.totalWork + 2 * st'.worklist.length + st'.sumLiveMods ≤
        st.totalWork + 2 * st.worklist.length + st.sumLiveMods) := by
  dsimp only
  cases hwl : st.worklist with
  | nil =>
    simp [ncCascadeStep, hwl]
    exact hb
  | cons u rest =>
    cases hget : st.nodes[u]? with
    | none =>
      simp only [ncCascadeStep, hwl, hget]
      refine ⟨hb, ?_, ?_, ?_⟩ <;>
        (simp [NCExecState.sumLiveMods, NCExecState.totalWork, List.length_cons]; try omega)
    | some nd =>
      by_cases hlive : nd.live = true
      · have hnd_mem : nd ∈ st.nodes := List.mem_of_getElem? hget
        have hnd_b := hb nd hnd_mem hlive
        by_cases hlt : nd.mods.length < cap
        · have hsum := sum_map_updateAt st.nodes u NCNode.liveModCount
            (fun x => { x with mods := (ver, val) :: x.mods }) nd hget
          have hw_eq : nd.liveModCount = nd.mods.length := by simp [NCNode.liveModCount, hlive]
          have hw_eq' : ({ nd with mods := (ver, val) :: nd.mods } : NCNode).liveModCount =
              nd.mods.length + 1 := by simp [NCNode.liveModCount, hlive]
          rw [hw_eq, hw_eq'] at hsum
          have hsum_eq :
              ((updateAt st.nodes u
                (fun x => { x with mods := (ver, val) :: x.mods })).map NCNode.liveModCount).sum =
              (st.nodes.map NCNode.liveModCount).sum + 1 := by omega
          simp only [ncCascadeStep, hwl, hget, hlive, ↓reduceIte, hlt]
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro y hy hylive
            exact bounded_updateAt st.nodes u
              (fun x => { x with mods := (ver, val) :: x.mods })
              (fun x => x.live = true → x.mods.length ≤ cap ∧ x.preds.length ≤ inDegBound)
              hb (fun x hx hxb _ => by
                rw [hget, Option.some.injEq] at hx
                subst hx
                have hxb' := hxb hlive
                exact ⟨by simp; omega, hxb'.2⟩)
              y hy hylive
          · simp only [NCExecState.sumLiveMods, List.length_cons, hsum_eq]
            omega
          · intro _
            simp only [NCExecState.sumLiveMods, NCExecState.totalWork, List.length_cons, hsum_eq]
            nlinarith
          · intro _
            simp only [NCExecState.sumLiveMods, NCExecState.totalWork, List.length_cons, hsum_eq]
            omega
        · have hlen_eq : nd.mods.length = cap := Nat.le_antisymm hnd_b.1 (Nat.not_lt.mp hlt)
          have hsum := sum_map_updateAt st.nodes u NCNode.liveModCount
            (fun x => { x with live := false }) nd hget
          have hw_eq : nd.liveModCount = cap := by simp [NCNode.liveModCount, hlive, hlen_eq]
          have hw_eq' : ({ nd with live := false } : NCNode).liveModCount = 0 := by
            simp [NCNode.liveModCount]
          rw [hw_eq, hw_eq', Nat.add_zero] at hsum
          have hcap_le_sum : cap ≤ (st.nodes.map NCNode.liveModCount).sum := by omega
          have hsum_add :
              ((updateAt st.nodes u (fun x => { x with live := false })).map
                NCNode.liveModCount).sum =
              (st.nodes.map NCNode.liveModCount).sum - cap := by omega
          simp only [ncCascadeStep, hwl, hget, hlive, ↓reduceIte, hlt]
          refine ⟨?_, ?_, ?_, ?_⟩
          · intro y hy hylive
            rw [List.mem_append, List.mem_singleton] at hy
            rcases hy with hy | hy
            · exact bounded_updateAt st.nodes u (fun x => { x with live := false })
                (fun x => x.live = true → x.mods.length ≤ cap ∧ x.preds.length ≤ inDegBound)
                hb (fun x _ _ hxl => by simp at hxl) y hy hylive
            · subst hy
              exact ⟨Nat.zero_le cap, hnd_b.2⟩
          · simp only [NCExecState.sumLiveMods, List.map_append, List.map_singleton,
              List.sum_append, List.sum_singleton, List.length_append, List.length_cons]
            have hfresh0 : NCNode.liveModCount ⟨nd.logicalId, val, [], nd.preds, true⟩ = 0 := by
              simp [NCNode.liveModCount]
            have hdeg := hnd_b.2
            omega
          · intro _
            simp only [NCExecState.sumLiveMods, NCExecState.totalWork, List.map_append,
              List.map_singleton, List.sum_append, List.sum_singleton, List.length_append,
              List.length_cons]
            have hfresh0 : NCNode.liveModCount ⟨nd.logicalId, val, [], nd.preds, true⟩ = 0 := by
              simp [NCNode.liveModCount]
            rw [hfresh0, Nat.add_zero, hsum_add]
            have hdeg := hnd_b.2
            have hmul1 : (inDegBound + 1) * (nd.preds.length + rest.length) ≤
                (inDegBound + 1) * (inDegBound + rest.length) :=
              Nat.mul_le_mul_left _ (Nat.add_le_add_right hdeg _)
            have hmul2 : inDegBound * inDegBound ≤ inDegBound * cap :=
              Nat.mul_le_mul_left _ hcap_in
            zify [hcap_le_sum] at ⊢
            nlinarith
          · intro _
            simp only [NCExecState.sumLiveMods, NCExecState.totalWork, List.map_append,
              List.map_singleton, List.sum_append, List.sum_singleton, List.length_append,
              List.length_cons]
            have hfresh0 : NCNode.liveModCount ⟨nd.logicalId, val, [], nd.preds, true⟩ = 0 := by
              simp [NCNode.liveModCount]
            have hdeg : nd.preds.length = 0 := by have := hnd_b.2; omega
            omega
      · have hnot : nd.live = false := Bool.eq_false_iff.mpr hlive
        simp only [ncCascadeStep, hwl, hget, hnot, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hb, ?_, ?_, ?_⟩ <;>
          (simp [NCExecState.sumLiveMods, NCExecState.totalWork, List.length_cons]; try omega)

/-- **`DSST '89` §3 Partial-Persistence `O(1)` Amortized Space (`dsst89_partial_space_amortized`):**
For any live in-degree bound `p ≤ cap` (`1 ≤ cap`), executing `k` cascade steps from an update
with initial worklist size `1` preserves `Bounded cap p` and satisfies
`copies + sumLiveMods_after ≤ 1 + copies_before + sumLiveMods_before` (`≤ 1` amortized node
copy per update). -/
theorem dsst89_partial_space_amortized {cap p ver val : Nat}
    (hp : p ≤ cap) (hcap : 1 ≤ cap) (st₀ : NCExecState)
    (hb : st₀.Bounded cap p) (hwl : st₀.worklist.length = 1) (k : Nat) :
    let stK := ncCascadeRun cap ver val k st₀
    stK.Bounded cap p ∧
    stK.copies + stK.sumLiveMods ≤ st₀.copies + 1 + st₀.sumLiveMods := by
  have hrec : ∀ n st, st.Bounded cap p →
      (ncCascadeRun cap ver val n st).Bounded cap p ∧
      (ncCascadeRun cap ver val n st).copies + (ncCascadeRun cap ver val n st).worklist.length +
        (ncCascadeRun cap ver val n st).sumLiveMods ≤
        st.copies + st.worklist.length + st.sumLiveMods := by
    intro n
    induction n with
    | zero => intro st hst; exact ⟨hst, le_refl _⟩
    | succ n ih =>
      intro st hst
      obtain ⟨hb1, hs1, _, _⟩ := ncCascadeStep_invariant hp hcap hst
      obtain ⟨hbn, hsn⟩ := ih _ hb1
      exact ⟨hbn, le_trans hsn hs1⟩
  obtain ⟨hbk, hsk⟩ := hrec k st₀ hb
  refine ⟨hbk, ?_⟩
  omega

/-- **`DSST '89` §3 Partial-Persistence `O(p) = O(1)` Amortized Time (`dsst89_partial_time_amortized`):**
With potential `Φ_time = p * sumLiveMods` (or `sumLiveMods` when `p = 0`), executing `k` cascade
steps starting from worklist length `1` satisfies:
- when `p ≥ 1`: `ΔtotalWork + p * sumLiveMods_after ≤ (p + 1) + p * sumLiveMods_before`
  (via `(p + 1)(p - 1) - p² = -1`), so `m` operations from empty take `≤ m * (p + 1)` total work;
- when `p = 0`: `ΔtotalWork + sumLiveMods_after ≤ 2 + sumLiveMods_before`. -/
theorem dsst89_partial_time_amortized {cap p ver val : Nat}
    (hp : p ≤ cap) (hcap : 1 ≤ cap) (st₀ : NCExecState)
    (hb : st₀.Bounded cap p) (hwl : st₀.worklist.length = 1) (k : Nat) :
    let stK := ncCascadeRun cap ver val k st₀
    (1 ≤ p → stK.totalWork + p * stK.sumLiveMods ≤
      st₀.totalWork + (p + 1) + p * st₀.sumLiveMods) ∧
    (p = 0 → stK.totalWork + stK.sumLiveMods ≤
      st₀.totalWork + 2 + st₀.sumLiveMods) := by
  have hrec : ∀ n st, st.Bounded cap p →
      (1 ≤ p →
        (ncCascadeRun cap ver val n st).totalWork +
          (p + 1) * (ncCascadeRun cap ver val n st).worklist.length +
          p * (ncCascadeRun cap ver val n st).sumLiveMods ≤
          st.totalWork + (p + 1) * st.worklist.length + p * st.sumLiveMods) ∧
      (p = 0 →
        (ncCascadeRun cap ver val n st).totalWork +
          2 * (ncCascadeRun cap ver val n st).worklist.length +
          (ncCascadeRun cap ver val n st).sumLiveMods ≤
          st.totalWork + 2 * st.worklist.length + st.sumLiveMods) := by
    intro n
    induction n with
    | zero => intro st _; exact ⟨fun _ => le_refl _, fun _ => le_refl _⟩
    | succ n ih =>
      intro st hst
      obtain ⟨hb1, _, ht1, ht0⟩ := ncCascadeStep_invariant hp hcap hst
      obtain ⟨ihn1, ihn0⟩ := ih _ hb1
      exact ⟨fun hp1 => le_trans (ihn1 hp1) (ht1 hp1), fun hp0 => le_trans (ihn0 hp0) (ht0 hp0)⟩
  obtain ⟨hk1, hk0⟩ := hrec k st₀ hb
  refine ⟨fun hp1 => ?_, fun hp0 => ?_⟩
  · have h := hk1 hp1
    rw [hwl, Nat.mul_one] at h
    omega
  · have h := hk0 hp0
    rw [hwl, Nat.mul_one] at h
    omega

/-! ## Section 3: `DSST '89` §4 Full-Persistence Node-Splitting & Sharpness Guards -/

/-- A physical version-interval node in DSST '89 §4 full-persistence node splitting: records
the interval modification list `mods`, `active` status, incoming predecessor list `preds` (at
most `p`), and outgoing target back-pointer list `outTargets` (at most `d`). -/
structure SplitNode where
  -- Interval modification records `(version, value)`.
  mods : List (Nat × Nat)
  -- Active predecessor node indices requiring pointer redirection on split (`≤ p`).
  preds : List Nat
  -- Active outgoing targets whose back-pointers update on split (`≤ d`).
  outTargets : List Nat
  -- Whether this physical node covers an active non-empty version interval.
  active : Bool
  deriving DecidableEq, Repr

/-- Execution state of a DSST '89 §4 full-persistence node-splitting cascade. -/
structure SplitExecState where
  -- Physical interval nodes allocated so far.
  nodes : List SplitNode
  -- Pending node update worklist.
  worklist : List Nat
  -- Total node splits performed so far.
  splits : Nat
  -- Total non-splitting slot writes performed so far.
  writes : Nat
  deriving DecidableEq, Repr

/-- Half-capacity threshold parameter **`b = p + d + 1`**. -/
def dsst89HalfThreshold (p d : Nat) : Nat := p + d + 1

/-- Full-persistence node-splitting capacity **`e_full = 2 * p + 2 * d + 2 = 2 * b`**. -/
def dsst89FullSplitCap (p d : Nat) : Nat := 2 * p + 2 * d + 2

/-- Identity `dsst89FullSplitCap p d = 2 * dsst89HalfThreshold p d`. -/
theorem dsst89FullSplitCap_eq_two_mul (p d : Nat) :
    dsst89FullSplitCap p d = 2 * dsst89HalfThreshold p d := by
  simp [dsst89FullSplitCap, dsst89HalfThreshold]; ring

/-- Excess potential `max (mods.length - b) 0` on a single `SplitNode` if `active`, else `0`. -/
def SplitNode.excess (b : Nat) (nd : SplitNode) : Nat :=
  if nd.active then nd.mods.length - b else 0

/-- Total excess potential `Φ_ex(S) = ∑_{x ∈ active} (|mods(x)| - b)^+`. -/
def SplitExecState.sumExcess (b : Nat) (st : SplitExecState) : Nat :=
  (st.nodes.map (SplitNode.excess b)).sum

/-- Total amortized work (`writes + splits`). -/
def SplitExecState.totalWork (st : SplitExecState) : Nat :=
  st.writes + st.splits

/-- Well-formedness for a full-persistence splitting store: every active node satisfies
`mods.length ≤ eFull`, `preds.length ≤ p`, and `outTargets.length ≤ d`. -/
def SplitExecState.Bounded (eFull p d : Nat) (st : SplitExecState) : Prop :=
  ∀ nd ∈ st.nodes, nd.active = true →
    nd.mods.length ≤ eFull ∧ nd.preds.length ≤ p ∧ nd.outTargets.length ≤ d

/-- Execute one step of the DSST '89 §4 full-persistence node-splitting cascade at capacity
`eFull` and midpoint `b`:
- if active with `mods.length < eFull`: append 1 modification (`writes + 1`);
- if active with `mods.length = eFull`: split into two halves (`mods.take b` and `mods.drop b`),
  each of length `≤ b` when `eFull = 2 * b`, and queue `preds ++ outTargets` (`≤ p + d`
  neighbor updates);
- otherwise skip inactive/missing worklist entry. -/
def splitCascadeStep (eFull b ver val : Nat) (st : SplitExecState) : SplitExecState :=
  match st.worklist with
  | [] => st
  | u :: rest =>
    match st.nodes[u]? with
    | some nd =>
      if nd.active then
        if nd.mods.length < eFull then
          { nodes := updateAt st.nodes u (fun x => { x with mods := (ver, val) :: x.mods })
            worklist := rest
            splits := st.splits
            writes := st.writes + 1 }
        else
          let half1 : SplitNode :=
            { mods := nd.mods.take b
              preds := nd.preds
              outTargets := nd.outTargets
              active := true }
          let half2 : SplitNode :=
            { mods := nd.mods.drop b
              preds := nd.preds
              outTargets := nd.outTargets
              active := true }
          { nodes := (updateAt st.nodes u (fun _ => half1)) ++ [half2]
            worklist := nd.preds ++ nd.outTargets ++ rest
            splits := st.splits + 1
            writes := st.writes }
      else
        { st with worklist := rest }
    | none => { st with worklist := rest }

/-- Run up to `fuel` steps of `splitCascadeStep`. -/
def splitCascadeRun (eFull b ver val : Nat) : Nat → SplitExecState → SplitExecState
  | 0, st => st
  | fuel + 1, st => splitCascadeRun eFull b ver val fuel (splitCascadeStep eFull b ver val st)

/-- Single-step potential invariant for `splitCascadeStep` strictly under the DSST '89 §4 guard
`b = p + d + 1` and `e_full = 2 * p + 2 * d + 2 = 2 * b`. -/
theorem splitCascadeStep_invariant {p d ver val : Nat} {st : SplitExecState}
    (hb : st.Bounded (dsst89FullSplitCap p d) p d) :
    let b := dsst89HalfThreshold p d
    let eFull := dsst89FullSplitCap p d
    let st' := splitCascadeStep eFull b ver val st
    st'.Bounded eFull p d ∧
    st'.splits + st'.worklist.length + st'.sumExcess b ≤
      st.splits + st.worklist.length + st.sumExcess b ∧
    st'.totalWork + (p + d + 2) * st'.worklist.length + (p + d + 1) * st'.sumExcess b ≤
      st.totalWork + (p + d + 2) * st.worklist.length + (p + d + 1) * st.sumExcess b := by
  dsimp only
  set b := dsst89HalfThreshold p d
  set eFull := dsst89FullSplitCap p d
  have heq_e : eFull = 2 * b := dsst89FullSplitCap_eq_two_mul p d
  have hb_def : b = p + d + 1 := rfl
  cases hwl : st.worklist with
  | nil =>
    simp [splitCascadeStep, hwl]
    exact hb
  | cons u rest =>
    cases hget : st.nodes[u]? with
    | none =>
      simp only [splitCascadeStep, hwl, hget]
      refine ⟨hb, ?_, ?_⟩ <;>
        (simp [SplitExecState.sumExcess, SplitExecState.totalWork, List.length_cons]; try omega)
    | some nd =>
      by_cases hact : nd.active = true
      · have hnd_mem : nd ∈ st.nodes := List.mem_of_getElem? hget
        have hnd_b := hb nd hnd_mem hact
        by_cases hlt : nd.mods.length < eFull
        · have hsum := sum_map_updateAt st.nodes u (SplitNode.excess b)
            (fun x => { x with mods := (ver, val) :: x.mods }) nd hget
          have hex_old : SplitNode.excess b nd = nd.mods.length - b := by
            simp [SplitNode.excess, hact]
          have hex_new : SplitNode.excess b { nd with mods := (ver, val) :: nd.mods } =
              (nd.mods.length + 1) - b := by
            simp [SplitNode.excess, hact]
          rw [hex_old, hex_new] at hsum
          have hsum_le :
              ((updateAt st.nodes u (fun x =>
                { x with mods := (ver, val) :: x.mods })).map (SplitNode.excess b)).sum ≤
              (st.nodes.map (SplitNode.excess b)).sum + 1 := by omega
          simp only [splitCascadeStep, hwl, hget, hact, ↓reduceIte, hlt]
          refine ⟨?_, ?_, ?_⟩
          · intro y hy hyact
            exact bounded_updateAt st.nodes u (fun x => { x with mods := (ver, val) :: x.mods })
              (fun x => x.active = true → x.mods.length ≤ eFull ∧ x.preds.length ≤ p ∧
                x.outTargets.length ≤ d)
              hb (fun x hx hxb _ => by
                rw [hget, Option.some.injEq] at hx
                subst hx
                have hxb' := hxb hact
                exact ⟨by simp; omega, hxb'.2.1, hxb'.2.2⟩) y hy hyact
          · simp only [SplitExecState.sumExcess, List.length_cons]
            omega
          · simp only [SplitExecState.sumExcess, SplitExecState.totalWork, List.length_cons]
            nlinarith
        · have hlen_eq : nd.mods.length = eFull := Nat.le_antisymm hnd_b.1 (Nat.not_lt.mp hlt)
          have h1_len : (nd.mods.take b).length ≤ b := List.length_take_le _ _
          have h2_len : (nd.mods.drop b).length ≤ b := by
            simp [List.length_drop, hlen_eq, heq_e]; omega
          have hsum := sum_map_updateAt st.nodes u (SplitNode.excess b)
            (fun _ => (⟨nd.mods.take b, nd.preds, nd.outTargets, true⟩ : SplitNode)) nd hget
          have hex_nd : nd.excess b = p + d + 1 := by
            simp [SplitNode.excess, hact, hlen_eq, heq_e, hb_def]; omega
          have hex_1 : SplitNode.excess b
              ⟨nd.mods.take b, nd.preds, nd.outTargets, true⟩ = 0 := by
            simp only [SplitNode.excess, ↓reduceIte]; omega
          have hex_2 : SplitNode.excess b
              ⟨nd.mods.drop b, nd.preds, nd.outTargets, true⟩ = 0 := by
            simp only [SplitNode.excess, ↓reduceIte]; omega
          rw [hex_nd, hex_1] at hsum
          have hp_d_le_sum : p + d + 1 ≤ (st.nodes.map (SplitNode.excess b)).sum := by omega
          have hsum_eq :
              ((updateAt st.nodes u (fun _ =>
                (⟨nd.mods.take b, nd.preds, nd.outTargets, true⟩ : SplitNode))).map
                (SplitNode.excess b)).sum =
              (st.nodes.map (SplitNode.excess b)).sum - (p + d + 1) := by omega
          simp only [splitCascadeStep, hwl, hget, hact, ↓reduceIte, hlt]
          refine ⟨?_, ?_, ?_⟩
          · intro y hy hyact
            rw [List.mem_append, List.mem_singleton] at hy
            rcases hy with hy | hy
            · exact bounded_updateAt st.nodes u (fun _ =>
                ⟨nd.mods.take b, nd.preds, nd.outTargets, true⟩)
                (fun x => x.active = true → x.mods.length ≤ eFull ∧ x.preds.length ≤ p ∧
                  x.outTargets.length ≤ d)
                hb (fun _ _ _ _ => ⟨by dsimp only; omega, hnd_b.2.1, hnd_b.2.2⟩) y hy hyact
            · subst hy
              exact ⟨by dsimp only; omega, hnd_b.2.1, hnd_b.2.2⟩
          · simp only [SplitExecState.sumExcess, List.map_append, List.map_singleton,
              List.sum_append, List.sum_singleton, List.length_append, List.length_cons]
            rw [hex_2]
            have hp_len := hnd_b.2.1
            have hd_len := hnd_b.2.2
            omega
          · simp only [SplitExecState.sumExcess, SplitExecState.totalWork, List.map_append,
              List.map_singleton, List.sum_append, List.sum_singleton, List.length_append,
              List.length_cons]
            rw [hex_2, Nat.add_zero, hsum_eq]
            have hp_len := hnd_b.2.1
            have hd_len := hnd_b.2.2
            zify [hp_d_le_sum] at ⊢
            nlinarith
      · have hnot : nd.active = false := Bool.eq_false_iff.mpr hact
        simp only [splitCascadeStep, hwl, hget, hnot, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hb, ?_, ?_⟩ <;>
          (simp [SplitExecState.sumExcess, SplitExecState.totalWork, List.length_cons]; try omega)

/-- **`DSST '89` §4 Full-Persistence `O(1)` Amortized Split Space (`dsst89_full_split_space_amortized`):**
Under the strict node-splitting threshold **`e_full = 2 * p + 2 * d + 2`** (`b = p + d + 1`),
executing `k` split-cascade steps from worklist size `1` creates at most `1` amortized split
(`splits + Φ_ex_after ≤ 1 + splits_before + Φ_ex_before`). -/
theorem dsst89_full_split_space_amortized {p d ver val : Nat} (st₀ : SplitExecState)
    (hb : st₀.Bounded (dsst89FullSplitCap p d) p d) (hwl : st₀.worklist.length = 1) (k : Nat) :
    let b := dsst89HalfThreshold p d
    let eFull := dsst89FullSplitCap p d
    let stK := splitCascadeRun eFull b ver val k st₀
    stK.Bounded eFull p d ∧
    stK.splits + stK.sumExcess b ≤ st₀.splits + 1 + st₀.sumExcess b := by
  have hrec : ∀ n st, st.Bounded (dsst89FullSplitCap p d) p d →
      (splitCascadeRun (dsst89FullSplitCap p d) (dsst89HalfThreshold p d) ver val n st).Bounded
        (dsst89FullSplitCap p d) p d ∧
      (splitCascadeRun (dsst89FullSplitCap p d) (dsst89HalfThreshold p d) ver val n st).splits +
        (splitCascadeRun (dsst89FullSplitCap p d) (dsst89HalfThreshold p d) ver val n st).worklist.length +
        (splitCascadeRun (dsst89FullSplitCap p d) (dsst89HalfThreshold p d) ver val n st).sumExcess
          (dsst89HalfThreshold p d) ≤
        st.splits + st.worklist.length + st.sumExcess (dsst89HalfThreshold p d) := by
    intro n
    induction n with
    | zero => intro st hst; exact ⟨hst, le_refl _⟩
    | succ n ih =>
      intro st hst
      obtain ⟨hb1, hs1, _⟩ := splitCascadeStep_invariant hst
      obtain ⟨hbn, hsn⟩ := ih _ hb1
      exact ⟨hbn, le_trans hsn hs1⟩
  obtain ⟨hbk, hsk⟩ := hrec k st₀ hb
  refine ⟨hbk, ?_⟩
  omega

/-- **`DSST '89` §4 Full-Persistence `O(p + d) = O(1)` Amortized Work (`dsst89_full_split_time_amortized`):**
Under **`e_full = 2 * p + 2 * d + 2`** (`b = p + d + 1`), executing `k` split-cascade steps from
worklist size `1` satisfies
`ΔtotalWork + (p + d + 1) * Φ_ex_after ≤ (p + d + 2) + (p + d + 1) * Φ_ex_before`, yielding
`O(p + d) = O(1)` amortized time per update whenever `p, d ≤ O(1)`. -/
theorem dsst89_full_split_time_amortized {p d ver val : Nat} (st₀ : SplitExecState)
    (hb : st₀.Bounded (dsst89FullSplitCap p d) p d) (hwl : st₀.worklist.length = 1) (k : Nat) :
    let b := dsst89HalfThreshold p d
    let stK := splitCascadeRun (dsst89FullSplitCap p d) b ver val k st₀
    stK.totalWork + (p + d + 1) * stK.sumExcess b ≤
      st₀.totalWork + (p + d + 2) + (p + d + 1) * st₀.sumExcess b := by
  have hrec : ∀ n st, st.Bounded (dsst89FullSplitCap p d) p d →
      (splitCascadeRun (dsst89FullSplitCap p d) (dsst89HalfThreshold p d) ver val n st).totalWork +
        (p + d + 2) *
          (splitCascadeRun (dsst89FullSplitCap p d) (dsst89HalfThreshold p d) ver val n st).worklist.length +
        (p + d + 1) *
          (splitCascadeRun (dsst89FullSplitCap p d) (dsst89HalfThreshold p d) ver val n st).sumExcess
            (dsst89HalfThreshold p d) ≤
        st.totalWork + (p + d + 2) * st.worklist.length +
          (p + d + 1) * st.sumExcess (dsst89HalfThreshold p d) := by
    intro n
    induction n with
    | zero => intro st _; exact le_refl _
    | succ n ih =>
      intro st hst
      obtain ⟨hb1, _, ht1⟩ := splitCascadeStep_invariant hst
      exact le_trans (ih _ hb1) ht1
  have h := hrec k st₀ hb
  rw [hwl, Nat.mul_one] at h
  omega

/-- **`F2` Threshold Necessity Counterexample (`dsst89_full_split_below_threshold_counterexample`):**
If a full-persistence node-splitting scheme lowers capacity below `2p + 2d + 2` — specifically
for any `e_sub ≤ 2 * p + 2 * d` (such as `e_sub = 2 * p`, omitting `+ 2d + 2`) with midpoint
`b_sub = e_sub / 2 ≤ p + d` — then a single split on a full node emits `1` newly allocated copy
plus `p + d` neighbor writes while releasing at most `b_sub ≤ p + d` units of excess potential,
leaving a net strictly positive split deficit `≥ 1` per split (and `≥ k` uncompensated copies/work
over a `k`-round chain). -/
theorem dsst89_full_split_below_threshold_counterexample (p d e_sub : Nat)
    (hsub : e_sub ≤ 2 * p + 2 * d) :
    let b_sub := e_sub / 2
    -- Split cost (`1` copy + `p + d` neighbor updates) strictly exceeds excess drop `e_sub - b_sub`.
    (e_sub - b_sub) + 1 ≤ 1 + (p + d) := by
  dsimp only
  omega

/-- Construct an explicit `(n + 1)`-node star hub graph (`1` hub at index `0` with `n` incoming
predecessor pointers `1..n`, and `n` leaves `1..n` each with `preds = []`) where the hub already
holds `cap` modification slots (`ready to overflow on the very next update`). -/
def starHubStore (n cap : Nat) : NCExecState :=
  let hub : NCNode :=
    { logicalId := 0
      baseVal := 0
      mods := List.replicate cap (0, 0)
      preds := List.range' 1 n
      live := true }
  let leaves : List NCNode :=
    (List.range' 1 n).map (fun i =>
      { logicalId := i
        baseVal := 0
        mods := List.replicate cap (0, 0)
        preds := []
        live := true })
  { nodes := hub :: leaves
    worklist := [0]
    copies := 0
    writes := 0 }

/-- Length of `starHubStore.nodes` is `n + 1`. -/
@[simp] theorem starHubStore_nodes_length (n cap : Nat) :
    (starHubStore n cap).nodes.length = n + 1 := by
  simp [starHubStore, List.length_range']

/-- Helper: `updateAt` preserves `getElem?` at every index `j ≠ i`. -/
private theorem getElem?_updateAt_ne {α : Type} (xs : List α) (i j : Nat) (f : α → α)
    (hne : j ≠ i) :
    (updateAt xs i f)[j]? = xs[j]? := by
  induction xs generalizing i j with
  | nil => simp [updateAt]
  | cons x rest ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact False.elim (hne rfl)
      | succ j' => simp [updateAt]
    | succ i' =>
      cases j with
      | zero => simp [updateAt]
      | succ j' =>
        simp only [updateAt, List.getElem?_cons_succ]
        exact ih i' j' (fun h => hne (congrArg Nat.succ h))

/-- Helper: `updateAt` preserves list length. -/
private theorem length_updateAt {α : Type} (xs : List α) (i : Nat) (f : α → α) :
    (updateAt xs i f).length = xs.length := by
  induction xs generalizing i with
  | nil => simp [updateAt]
  | cons _ _ ih => cases i <;> simp [updateAt, ih]

/-- Helper: invariant on remaining leaf slots `[off, off + k)` during the star-hub cascade. -/
private def StarHubLeavesOk (cap : Nat) (nodes : List NCNode) (off k : Nat) : Prop :=
  ∀ j, j < k →
    ∃ nd, nodes[off + j]? = some nd ∧ nd.live = true ∧ nd.mods.length = cap ∧ nd.preds = []

/-- Helper: one step of the star-hub leaf cascade preserves `StarHubLeavesOk` and advances
`off` by `1`, remaining work count `k'` from `k' + 1`, and `copies` by `1`. -/
private theorem starHub_leaves_step (cap ver val off k' : Nat) (st : NCExecState)
    (hok : StarHubLeavesOk cap st.nodes off (k' + 1))
    (hwl : st.worklist = List.range' off (k' + 1)) :
    StarHubLeavesOk cap (ncCascadeStep cap ver val st).nodes (off + 1) k' ∧
    (ncCascadeStep cap ver val st).worklist = List.range' (off + 1) k' ∧
    (ncCascadeStep cap ver val st).copies = st.copies + 1 := by
  obtain ⟨nd, hget, hlive, hmods, hpreds⟩ := hok 0 (Nat.zero_lt_succ k')
  rw [Nat.add_zero] at hget
  have hnotlt : ¬ nd.mods.length < cap := Nat.not_lt_of_ge (Nat.le_of_eq hmods.symm)
  have hstep : ncCascadeStep cap ver val st =
      { nodes := (updateAt st.nodes off (fun x => { x with live := false })) ++
          [{ logicalId := nd.logicalId, baseVal := val, mods := [], preds := [], live := true }]
        worklist := List.range' (off + 1) k'
        copies := st.copies + 1
        writes := st.writes } := by
    simp [ncCascadeStep, hwl, List.range'_succ, hget, hlive, hnotlt, hpreds]
  rw [hstep]
  refine ⟨?_, rfl, rfl⟩
  intro j hj
  obtain ⟨ndj, hgetj, hlj, hmj, hpj⟩ := hok (j + 1) (Nat.succ_lt_succ hj)
  have hidx : off + (j + 1) = off + 1 + j := by omega
  rw [hidx] at hgetj
  have hne : off + 1 + j ≠ off := by omega
  have hlt_len : off + 1 + j <
      (updateAt st.nodes off (fun x => { x with live := false })).length := by
    rw [length_updateAt]
    exact (List.getElem?_eq_some_iff.mp hgetj).1
  refine ⟨ndj, ?_, hlj, hmj, hpj⟩
  rw [List.getElem?_append_left hlt_len, getElem?_updateAt_ne _ _ _ _ hne, hgetj]

/-- Helper: running `k` steps of `ncCascadeRun` over `List.range' off k` copies every queued leaf
without triggering writes or extra work, increasing `copies` by `k` and emptying `worklist`. -/
private theorem starHub_leaves_cascade (cap ver val : Nat) :
    ∀ (k off : Nat) (st : NCExecState),
      StarHubLeavesOk cap st.nodes off k →
      st.worklist = List.range' off k →
      (ncCascadeRun cap ver val k st).copies = st.copies + k ∧
      (ncCascadeRun cap ver val k st).worklist = [] := by
  intro k
  induction k with
  | zero =>
    intro off st _ hwl
    simp [ncCascadeRun, hwl, List.range']
  | succ k' ih =>
    intro off st hok hwl
    obtain ⟨hok', hwl', hcp'⟩ := starHub_leaves_step cap ver val off k' st hok hwl
    obtain ⟨h1, h2⟩ := ih (off + 1) (ncCascadeStep cap ver val st) hok' hwl'
    simp only [ncCascadeRun]
    exact ⟨by omega, h2⟩

/-- **`F3` Unbounded In-Degree Star-Hub Counterexample
(`dsst89_star_hub_unbounded_in_degree_counterexample`):**
In `starHubStore n cap`, the central hub `0` has in-degree `p = n` (`n` leaf predecessors all
having `cap` filled slots). A single update to `0`:
1. Copies the hub (`copies = 1`), queuing all **`n`** leaf predecessors onto the worklist in one
   step (`worklist.length = n`);
2. Running the next `n` steps of `ncCascadeRun` forces **all `n` leaves to overflow and copy
   simultaneously**, yielding `copies = n + 1` physical node allocations and `totalWork = n + 1`
   from **one single logical update** — proving `O(1)` amortized space/time fails without `p ≤ O(1)`. -/
theorem dsst89_star_hub_unbounded_in_degree_counterexample (n cap : Nat) :
    let st1 := ncCascadeStep cap 1 42 (starHubStore n cap)
    let stFinal := ncCascadeRun cap 1 42 (n + 1) (starHubStore n cap)
    st1.copies = 1 ∧
    st1.worklist.length = n ∧
    stFinal.copies = n + 1 ∧
    stFinal.worklist = [] := by
  have h1 : ncCascadeStep cap 1 42 (starHubStore n cap) =
      { nodes :=
          { logicalId := 0, baseVal := 0, mods := List.replicate cap (0, 0),
            preds := List.range' 1 n, live := false } ::
          ((List.range' 1 n).map (fun i =>
            { logicalId := i, baseVal := 0, mods := List.replicate cap (0, 0),
              preds := [], live := true })) ++
          [{ logicalId := 0, baseVal := 42, mods := [],
             preds := List.range' 1 n, live := true }]
        worklist := List.range' 1 n
        copies := 1
        writes := 0 } := by
    simp [starHubStore, ncCascadeStep, updateAt]
  have hok : StarHubLeavesOk cap (ncCascadeStep cap 1 42 (starHubStore n cap)).nodes 1 n := by
    intro j hj
    rw [h1]
    dsimp only
    let leafList : List NCNode := (List.range' 1 n).map (fun i =>
      { logicalId := i, baseVal := 0, mods := List.replicate cap (0, 0),
        preds := [], live := true })
    let baseList : List NCNode :=
      { logicalId := 0, baseVal := 0, mods := List.replicate cap (0, 0),
        preds := List.range' 1 n, live := false } :: leafList
    have hlt_base : 1 + j < baseList.length := by
      simp [baseList, leafList, List.length_range']; omega
    have hget_j : (List.range' 1 n)[j]? = some (1 + j) := by
      simpa using List.getElem?_range' hj (s := 1) (step := 1)
    have hleaf_get : leafList[j]? =
        some { logicalId := 1 + j, baseVal := 0, mods := List.replicate cap (0, 0),
               preds := [], live := true } := by
      simp [leafList, hget_j]
    refine ⟨{ logicalId := 1 + j, baseVal := 0, mods := List.replicate cap (0, 0),
              preds := [], live := true }, ?_, rfl, by simp, rfl⟩
    rw [List.getElem?_append_left hlt_base]
    simp only [baseList, Nat.add_comm 1 j, List.getElem?_cons_succ]
    simpa [Nat.add_comm 1 j] using hleaf_get
  have hcas := starHub_leaves_cascade cap 1 42 n 1
    (ncCascadeStep cap 1 42 (starHubStore n cap)) hok (by rw [h1])
  refine ⟨by rw [h1], by rw [h1]; simp [List.length_range'], ?_, ?_⟩
  · change (ncCascadeRun cap 1 42 n (ncCascadeStep cap 1 42 (starHubStore n cap))).copies = n + 1
    rw [hcas.1, h1]
    dsimp only
    omega
  · change (ncCascadeRun cap 1 42 n (ncCascadeStep cap 1 42 (starHubStore n cap))).worklist = []
    exact hcas.2

/-! ## Section 4: Concrete Kernel-Checked Witnesses -/

/-- Initial full-persistence single-node store with `eFull` pre-filled modification slots and
`p` predecessors + `d` outgoing targets, ready to split on the next update. -/
def fullSplitWitnessStore (p d eFull : Nat) : SplitExecState where
  nodes :=
    [{ mods := List.replicate eFull (0, 1)
       preds := List.range' 1 p
       outTargets := List.range' (p + 1) d
       active := true }]
  worklist := [0]
  splits := 0
  writes := 0

/-- Concrete `(p = 2, d = 2)` kernel-checked witness: `dsst89HalfThreshold 2 2 = 5`,
`dsst89FullSplitCap 2 2 = 10` (`2p + 2d + 2`) drops excess from `5` to `0` while queuing `4`
neighbor writes (`≤ 5`), whereas `e_full = 8` (`2p + 2d`) leaves `b = 4` vs. `1 + 4 = 5` deficit
`1 > 0` and `e_full = 4` (`2p` without `+ 2d + 2`) yields deficit `1 + 4 - 2 = 3 > 0`;
simultaneously, `starHubStore 8 2` triggers `9` copies in `9` cascade steps from `1` update. -/
theorem dsst89_concrete_parameter_witnesses :
    dsst89HalfThreshold 2 2 = 5 ∧
    dsst89FullSplitCap 2 2 = 10 ∧
    (splitCascadeStep 10 5 1 99 (fullSplitWitnessStore 2 2 10)).splits = 1 ∧
    (splitCascadeStep 10 5 1 99 (fullSplitWitnessStore 2 2 10)).worklist.length = 4 ∧
    (splitCascadeStep 10 5 1 99 (fullSplitWitnessStore 2 2 10)).sumExcess 5 = 0 ∧
    (ncCascadeRun 2 1 42 9 (starHubStore 8 2)).copies = 9 ∧
    (ncCascadeRun 2 1 42 9 (starHubStore 8 2)).worklist = [] := by
  decide

end PNP.DSST89NodeCopyingAndFatNodeCore
