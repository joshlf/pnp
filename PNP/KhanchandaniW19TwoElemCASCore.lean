/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Ovens23SwapModelCore
import PNP.FLP85AsyncConsensusCore

/-!
# Two-Primitive Wait-Free Compare-and-Swap Core (Khanchandani & Wattenhofer 2019/2020)

Core shared-memory primitive specifications, standalone `ObjSpec` Herlihy–Wing linearizability
infrastructure, Algorithm 1 state-machine semantics (both single-CAS over `2n + 2` registers and
the Section 8 multi-CAS shared-`A/R` generalization over `2m + 2n` registers), wait-freedom and
bit-width bounds, and global monotonicity invariants (`Lemmas 2–4`) for:
- Pankaj Khanchandani and Roger Wattenhofer, *"Reducing Compare-and-Swap to Consensus Number One
  Primitives"* / *"Two Elementary Instructions Make Compare-and-Swap"*, *IEEE IPDPS 2019*
  (`doi:10.1109/ipdps.2019.00046`), *Journal of Parallel and Distributed Computing* **145**:176–187
  (2020, `doi:10.1016/j.jpdc.2020.06.005`), `arXiv:1802.03844v3`.

## Main Components and Proof-Repair Invariants

1. **Primitive Register and `CAS` Specifications (`ObjSpec`):**
   - `rwRegObjSpec` (`{read, write}`), `rwMaxWriteObjSpec` (`{read, write, max-write}` with `≤`),
     `rwHalfMaxObjSpec` (`{read, write, half-max}` with `≤`), `fullRegObjSpec` (`{read, write,
     half-max, max-write}`), `strictMaxWriteObjSpec` (strict `<` negative-control variant), and
     `casObjSpec` (`{read, cas}`).
2. **Standalone `ObjSpec` Concurrent History & Linearizability Layer:**
   - `CallRecord`, `CallRecord.Precedes`, `seqCASExec`, `LinKey`, and Herlihy–Wing `IsLinearizable`
     built directly over `Ovens23SwapModelCore.ObjSpec` without `RWOp`-only constraints.
3. **Single-CAS and Multi-CAS Algorithm 1 State Machine (`CASSimState`, `alg1Objs`):**
   - Formalizes `m ≥ 1` `CAS` objects shared among `n ≥ 1` processes using `2 * m + 2 * n`
     registers (`V`, `P`, `A`, `R`), explicitly enforcing `P[o].seq = 0` at initialization.
   - `remainingSteps`, `read_takes_1_step`, `cas_finishes_within_10_steps` (wait-free `O(1)` step
     bounds), and pure-`ℕ` `Nat.log 2` register bit-width bound `O(log T + log n + W)`.
4. **Global Monotonicity & Even-Step Invariants (`SimInv`, `Lemmas 2–4`):**
   - `SimInv` establishes `V[o].seq % 2 = 0` (`Lemma 2`), the explicit global invariant
     `P[o].seq ≤ V[o].seq + 2`, step-by-2 increases of `V[o].seq` (`Lemma 3`), and existence of
     unique first Line 19 writes for all even `x ∈ [2, V[o].seq]` (`Lemma 4`).
-/

set_option autoImplicit false

namespace PNP.KhanchandaniW19TwoElemCASCore

open PNP.Ovens23SwapModelCore
open PNP.FLP85AsyncConsensusCore

/-! ## Section 1: Primitive Register and Compare-and-Swap `ObjSpec`s -/

section PrimitiveSpecs

/-- Operations supported by a read-write register over domain `Dom`. -/
inductive RWOp (Dom : Type) where
  | read : RWOp Dom
  | write (v : Dom) : RWOp Dom
  deriving DecidableEq, Repr

/-- Read-write register specification (`{read, write}`) over `Dom` with initial value `init`.
`read` returns `some cur` without modifying state; `write v` overwrites state to `v` and
returns `none`. -/
@[reducible]
def rwRegObjSpec (Dom : Type) (init : Dom) : ObjSpec where
  Dom := Dom
  init := init
  Op := RWOp Dom
  Resp := Option Dom
  spec := fun cur op =>
    match op with
    | .read => (cur, some cur)
    | .write v => (v, none)

/-- Operations supported by a `{read, write, max-write}` register over `First × Second`. -/
inductive RWMwOp (First Second : Type) where
  | read : RWMwOp First Second
  | write (v : First × Second) : RWMwOp First Second
  | maxWrite (x : First) (y : Second) : RWMwOp First Second
  deriving DecidableEq, Repr

/-- Register specification supporting `{read, write, max-write}` over `First × Second`:
`maxWrite x y` updates both halves to `(x, y)` iff `cur.1 ≤ x`, returning `none`. -/
@[reducible]
def rwMaxWriteObjSpec (First Second : Type) [LE First]
    [DecidableRel (· ≤ · : First → First → Prop)] (init : First × Second) : ObjSpec where
  Dom := First × Second
  init := init
  Op := RWMwOp First Second
  Resp := Option (First × Second)
  spec := fun cur op =>
    match op with
    | .read => (cur, some cur)
    | .write v => (v, none)
    | .maxWrite x y => if cur.1 ≤ x then ((x, y), none) else (cur, none)

/-- Negative-control register specification using strict `<` (`cur.1 < x`) instead of `≤` in
`maxWrite`. -/
@[reducible]
def strictMaxWriteObjSpec (First Second : Type) [LT First]
    [DecidableRel (· < · : First → First → Prop)] (init : First × Second) : ObjSpec where
  Dom := First × Second
  init := init
  Op := RWMwOp First Second
  Resp := Option (First × Second)
  spec := fun cur op =>
    match op with
    | .read => (cur, some cur)
    | .write v => (v, none)
    | .maxWrite x y => if cur.1 < x then ((x, y), none) else (cur, none)

/-- Operations supported by a `{read, write, half-max}` register over `First × Second`. -/
inductive RWHmOp (First Second : Type) where
  | read : RWHmOp First Second
  | write (v : First × Second) : RWHmOp First Second
  | halfMax (x : First) : RWHmOp First Second
  deriving DecidableEq, Repr

/-- Register specification supporting `{read, write, half-max}` over `First × Second`:
`halfMax x` replaces the first half with `max x cur.1` and preserves `cur.2`, returning `none`. -/
@[reducible]
def rwHalfMaxObjSpec (First Second : Type) [LE First]
    [DecidableRel (· ≤ · : First → First → Prop)] (init : First × Second) : ObjSpec where
  Dom := First × Second
  init := init
  Op := RWHmOp First Second
  Resp := Option (First × Second)
  spec := fun cur op =>
    match op with
    | .read => (cur, some cur)
    | .write v => (v, none)
    | .halfMax x => if cur.1 ≤ x then ((x, cur.2), none) else (cur, none)

/-- Operations supported by a register with all four primitives `{read, write, half-max,
max-write}` over `First × Second`. -/
inductive FullRegOp (First Second : Type) where
  | read : FullRegOp First Second
  | write (v : First × Second) : FullRegOp First Second
  | halfMax (x : First) : FullRegOp First Second
  | maxWrite (x : First) (y : Second) : FullRegOp First Second
  deriving DecidableEq, Repr

/-- Register specification supporting `{read, write, half-max, max-write}` over
`First × Second`. -/
@[reducible]
def fullRegObjSpec (First Second : Type) [LE First]
    [DecidableRel (· ≤ · : First → First → Prop)] (init : First × Second) : ObjSpec where
  Dom := First × Second
  init := init
  Op := FullRegOp First Second
  Resp := Option (First × Second)
  spec := fun cur op =>
    match op with
    | .read => (cur, some cur)
    | .write v => (v, none)
    | .halfMax x => if cur.1 ≤ x then ((x, cur.2), none) else (cur, none)
    | .maxWrite x y => if cur.1 ≤ x then ((x, y), none) else (cur, none)

/-- Operations supported by a compare-and-swap register over value type `Val`. -/
inductive CASOp (Val : Type) where
  | read : CASOp Val
  | cas (expected newVal : Val) : CASOp Val
  deriving DecidableEq, Repr

/-- Responses returned by a compare-and-swap register over value type `Val`. -/
inductive CASResp (Val : Type) where
  | readVal (v : Val) : CASResp Val
  | casAck (ok : Bool) : CASResp Val
  deriving DecidableEq, Repr

/-- Sequential `ObjSpec` for a compare-and-swap register over `Val` with initial value `init`. -/
@[reducible]
def casObjSpec (Val : Type) [DecidableEq Val] (init : Val) : ObjSpec where
  Dom := Val
  init := init
  Op := CASOp Val
  Resp := CASResp Val
  spec := fun cur op =>
    match op with
    | .read => (cur, .readVal cur)
    | .cas a b => if cur = a then (b, .casAck true) else (cur, .casAck false)

/-- Single sequential transition step of `CAS` object `o` in an `m`-object array `state`. -/
def applyCASStep {m : ℕ} {Val : Type} [DecidableEq Val]
    (state : Fin m → Val) (o : Fin m) (op : CASOp Val) :
    (Fin m → Val) × CASResp Val :=
  let res := (casObjSpec Val (state o)).spec (state o) op
  (Function.update state o res.1, res.2)

/-- Sequential execution of a list of `(obj, op, resp)` steps from `state`, returning `some final`
iff every expected response matches the sequential `casObjSpec` semantics. -/
def seqCASExec {m : ℕ} {Val : Type} [DecidableEq Val] :
    (Fin m → Val) → List (Fin m × CASOp Val × CASResp Val) → Option (Fin m → Val)
  | state, [] => some state
  | state, (o, op, resp) :: rest =>
    let res := applyCASStep state o op
    if res.2 = resp then seqCASExec res.1 rest else none

/-- Sequential `seqCASExec` distributes over list concatenation. -/
theorem seqCASExec_append {m : ℕ} {Val : Type} [DecidableEq Val]
    (state : Fin m → Val) (xs ys : List (Fin m × CASOp Val × CASResp Val)) :
    seqCASExec state (xs ++ ys) =
      match seqCASExec state xs with
      | none => none
      | some mid => seqCASExec mid ys := by
  induction xs generalizing state with
  | nil => rfl
  | cons x xs ih =>
    rcases x with ⟨o, op, resp⟩
    dsimp only [List.cons_append, seqCASExec]
    split_ifs
    · exact ih (applyCASStep state o op).1
    · rfl

/-- Executing an operation on object `o' ≠ o` leaves `state o` unchanged. -/
theorem applyCASStep_ne {m : ℕ} {Val : Type} [DecidableEq Val]
    (state : Fin m → Val) {o o' : Fin m} (hne : o ≠ o') (op : CASOp Val) :
    (applyCASStep state o' op).1 o = state o := by
  simp [applyCASStep, Function.update_of_ne hne]

end PrimitiveSpecs

/-! ## Section 2: Standalone `ObjSpec` Concurrent Histories and Herlihy–Wing Linearizability -/

section LinearizabilityLayer

/-- A concurrent method call interval recorded along an execution trace over `m` `CAS` objects
and `n` processes (`Fin n`). `startStep` is the step index of the first register operation;
`endStep` and `ret` are populated when the last register operation completes. -/
structure CallRecord (m n : ℕ) (Val : Type) where
  -- Unique zero-based call identifier in the execution's call list.
  callId : ℕ
  -- Process executing the call.
  proc : Fin n
  -- Target `CAS` object index.
  obj : Fin m
  -- High-level operation invoked (`read` or `cas expected newVal`).
  op : CASOp Val
  -- Step index of the first shared-register operation (`Line 2` or `Line 5`).
  startStep : ℕ
  -- Step index of the last shared-register operation if finished (`none` if pending).
  endStep : Option ℕ
  -- Return value observed at completion (`none` if pending).
  ret : Option (CASResp Val)
  deriving DecidableEq, Repr

/-- Real-time precedence order `PO(E)`: `c₁` precedes `c₂` iff `c₁` finishes strictly before
`c₂` starts. -/
def CallRecord.Precedes {m n : ℕ} {Val : Type} (c₁ c₂ : CallRecord m n Val) : Prop :=
  ∃ t₁ : ℕ, c₁.endStep = some t₁ ∧ t₁ < c₂.startStep

/-- Lexicographic timestamp `(stepIdx, subOrder, pid)` used to order linearization points
totally without ambiguity across concurrent `read()` and `CAS` calls. -/
structure LinKey where
  -- Execution step index of the linearization point (`Line 2`, `Line 5`, or `Line 19`).
  stepIdx : ℕ
  -- Sub-step tie-breaker (`0` for `read`/Case 1/Case 2/Case 3a; `1` for Case 3b after `p`).
  subOrder : ℕ
  -- Process ID tie-breaker within the same `(stepIdx, subOrder)` bucket.
  pid : ℕ
  deriving DecidableEq, Repr

/-- Strict lexicographic order on `LinKey`. -/
def LinKey.lt (k₁ k₂ : LinKey) : Prop :=
  k₁.stepIdx < k₂.stepIdx ∨
    (k₁.stepIdx = k₂.stepIdx ∧
      (k₁.subOrder < k₂.subOrder ∨ (k₁.subOrder = k₂.subOrder ∧ k₁.pid < k₂.pid)))

/-- Decidable instance for `LinKey.lt`. -/
instance : DecidableRel LinKey.lt := fun k₁ k₂ => by
  unfold LinKey.lt
  infer_instance

/-- `LinKey.lt` is irreflexive. -/
theorem linKey_lt_irrefl (k : LinKey) : ¬ LinKey.lt k k := by
  unfold LinKey.lt
  omega

/-- `LinKey.lt` is transitive. -/
theorem linKey_lt_trans {a b c : LinKey} (hab : LinKey.lt a b) (hbc : LinKey.lt b c) :
    LinKey.lt a c := by
  unfold LinKey.lt at *
  omega

/-- `LinKey.lt` is trichotomous on keys. -/
theorem linKey_lt_total (a b : LinKey) : LinKey.lt a b ∨ a = b ∨ LinKey.lt b a := by
  rcases a with ⟨s1, u1, p1⟩
  rcases b with ⟨s2, u2, p2⟩
  unfold LinKey.lt
  dsimp only
  rcases Nat.lt_trichotomy s1 s2 with h | rfl | h
  · exact Or.inl (Or.inl h)
  · rcases Nat.lt_trichotomy u1 u2 with hu | rfl | hu
    · exact Or.inl (Or.inr ⟨rfl, Or.inl hu⟩)
    · rcases Nat.lt_trichotomy p1 p2 with hp | rfl | hp
      · exact Or.inl (Or.inr ⟨rfl, Or.inr ⟨rfl, hp⟩⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inr ⟨rfl, hp⟩⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, Or.inl hu⟩))
  · exact Or.inr (Or.inr (Or.inl h))

/-- Insert a keyed element into a list sorted strictly by `LinKey.lt`. -/
def insertByLinKey {α : Type} (keyOf : α → LinKey) (x : α) : List α → List α
  | [] => [x]
  | y :: ys =>
    if LinKey.lt (keyOf x) (keyOf y) then x :: y :: ys else y :: insertByLinKey keyOf x ys

/-- Insertion sort by `LinKey.lt`. -/
def sortByLinKey {α : Type} (keyOf : α → LinKey) : List α → List α
  | [] => []
  | x :: xs => insertByLinKey keyOf x (sortByLinKey keyOf xs)

/-- Membership in `insertByLinKey` equals membership in `x :: xs`. -/
theorem mem_insertByLinKey {α : Type} (keyOf : α → LinKey) (x z : α) (xs : List α) :
    z ∈ insertByLinKey keyOf x xs ↔ z = x ∨ z ∈ xs := by
  induction xs with
  | nil => simp [insertByLinKey]
  | cons y ys ih =>
    unfold insertByLinKey
    split_ifs
    · simp [List.mem_cons]
    · rw [List.mem_cons, ih, List.mem_cons]
      tauto

/-- Membership in `sortByLinKey` equals membership in the input list. -/
theorem mem_sortByLinKey {α : Type} (keyOf : α → LinKey) (z : α) (xs : List α) :
    z ∈ sortByLinKey keyOf xs ↔ z ∈ xs := by
  induction xs with
  | nil => simp [sortByLinKey]
  | cons x xs ih =>
    simp [sortByLinKey, mem_insertByLinKey, ih]

/-- Inserting preserves `List.Pairwise` strict ordering when `keyOf` is distinct from elements of
`xs`. -/
theorem pairwise_insertByLinKey {α : Type} (keyOf : α → LinKey) (x : α) (xs : List α)
    (hxs : xs.Pairwise (fun a b => LinKey.lt (keyOf a) (keyOf b)))
    (hdisj : ∀ y ∈ xs, keyOf x ≠ keyOf y) :
    (insertByLinKey keyOf x xs).Pairwise (fun a b => LinKey.lt (keyOf a) (keyOf b)) := by
  induction xs with
  | nil => simp [insertByLinKey]
  | cons y ys ih =>
    rcases List.pairwise_cons.1 hxs with ⟨hy, hys⟩
    unfold insertByLinKey
    split_ifs with hlt
    · refine List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨hy, hys⟩⟩
      intro z hz
      rcases List.mem_cons.1 hz with rfl | hz
      · exact hlt
      · exact linKey_lt_trans hlt (hy z hz)
    · have hne : keyOf x ≠ keyOf y := hdisj y List.mem_cons_self
      have hyx : LinKey.lt (keyOf y) (keyOf x) := by
        rcases linKey_lt_total (keyOf x) (keyOf y) with h | heq | h
        · exact False.elim (hlt h)
        · exact False.elim (hne heq)
        · exact h
      refine List.pairwise_cons.2 ⟨?_, ih hys (fun z hz => hdisj z (List.mem_cons_of_mem y hz))⟩
      intro z hz
      rw [mem_insertByLinKey] at hz
      rcases hz with rfl | hz
      · exact hyx
      · exact hy z hz

/-- `sortByLinKey` yields a strictly `Pairwise`-ordered list whenever keys are injective on `xs`. -/
theorem pairwise_sortByLinKey {α : Type} (keyOf : α → LinKey) (xs : List α)
    (hnodup : (xs.map keyOf).Nodup) :
    (sortByLinKey keyOf xs).Pairwise (fun a b => LinKey.lt (keyOf a) (keyOf b)) := by
  induction xs with
  | nil => simp [sortByLinKey]
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnodup
    rcases hnodup with ⟨hxnot, hnodup'⟩
    refine pairwise_insertByLinKey keyOf x (sortByLinKey keyOf xs) (ih hnodup') ?_
    intro y hy heq
    rw [mem_sortByLinKey] at hy
    exact hxnot (heq ▸ List.mem_map_of_mem hy)

/-- `insertByLinKey` preserves `Nodup` after mapping `f`. -/
theorem nodup_map_insertByLinKey {α β : Type} (keyOf : α → LinKey) (f : α → β)
    (x : α) (xs : List α) (hnot : f x ∉ xs.map f) (hnodup : (xs.map f).Nodup) :
    ((insertByLinKey keyOf x xs).map f).Nodup := by
  induction xs with
  | nil => simp [insertByLinKey]
  | cons y ys ih =>
    unfold insertByLinKey
    split_ifs
    · simpa [List.map_cons] using List.nodup_cons.2 ⟨hnot, hnodup⟩
    · simp only [List.map_cons] at hnot hnodup ⊢
      rcases List.nodup_cons.1 hnodup with ⟨hynot, hys⟩
      have hnot_ys : f x ∉ ys.map f := fun h => hnot (List.mem_cons_of_mem _ h)
      refine List.nodup_cons.2 ⟨?_, ih hnot_ys hys⟩
      intro hmem
      rcases List.mem_map.1 hmem with ⟨z, hz, hfz⟩
      rw [mem_insertByLinKey] at hz
      rcases hz with rfl | hz
      · exact hnot (hfz ▸ List.mem_cons_self)
      · exact hynot (hfz ▸ List.mem_map_of_mem hz)

/-- `sortByLinKey` preserves `Nodup` after mapping `f`. -/
theorem nodup_map_sortByLinKey {α β : Type} (keyOf : α → LinKey) (f : α → β)
    (xs : List α) (hnodup : (xs.map f).Nodup) :
    ((sortByLinKey keyOf xs).map f).Nodup := by
  induction xs with
  | nil => simp [sortByLinKey]
  | cons x xs ih =>
    simp only [List.map_cons] at hnodup
    rcases List.nodup_cons.1 hnodup with ⟨hxnot, hnodup'⟩
    refine nodup_map_insertByLinKey keyOf f x (sortByLinKey keyOf xs) ?_ (ih hnodup')
    intro hmem
    rcases List.mem_map.1 hmem with ⟨y, hy, hfy⟩
    rw [mem_sortByLinKey] at hy
    exact hxnot (hfy ▸ List.mem_map_of_mem hy)

/-- In a `Pairwise`-ordered list, earlier elements have strictly smaller keys than later ones. -/
theorem pairwise_getElem_lt {α : Type} {R : α → α → Prop} {l : List α}
    (hp : l.Pairwise R) {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i < j) :
    R (l[i]'hi) (l[j]'hj) := by
  induction l generalizing i j with
  | nil => cases hi
  | cons a l ih =>
    rcases List.pairwise_cons.1 hp with ⟨ha, hl⟩
    cases i with
    | zero =>
      cases j with
      | zero => cases hij
      | succ j => exact ha _ (List.getElem_mem _)
    | succ i =>
      cases j with
      | zero => cases hij
      | succ j =>
        exact ih hl (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj)
          (Nat.lt_of_succ_lt_succ hij)

/-- Certificate witnessing Herlihy–Wing linearizability of `calls` with respect to `m`
`casObjSpec` objects initialized to `init`. -/
structure LinearizationWitness {m n : ℕ} {Val : Type} [DecidableEq Val]
    (init : Fin m → Val) (calls : List (CallRecord m n Val)) where
  -- Linearized sequence of `(call, chosenResponse)` pairs (dropping unselected pending calls).
  seq : List (CallRecord m n Val × CASResp Val)
  -- Every linearized call belongs to `calls`, and finished calls retain their actual responses.
  valid_members : ∀ x ∈ seq, x.1 ∈ calls ∧
    (x.1.endStep.isSome → x.1.ret = some x.2)
  -- Every finished call in `calls` appears in `seq`.
  all_finished : ∀ c ∈ calls, c.endStep.isSome → ∃ r, (c, r) ∈ seq
  -- Each call appears at most once (by `callId`).
  nodup_ids : (seq.map (fun x => x.1.callId)).Nodup
  -- Real-time precedence `PO(E)` is preserved in `seq`.
  respects_precedes : ∀ (i j : ℕ) (hi : i < seq.length) (hj : j < seq.length),
    seq[i].1.Precedes seq[j].1 → i < j
  -- The resulting sequence of operations and responses is legal for `casObjSpec`.
  seq_valid : (seqCASExec init (seq.map (fun x => (x.1.obj, x.1.op, x.2)))).isSome

/-- Herlihy–Wing linearizability predicate: existence of a `LinearizationWitness`. -/
def IsLinearizable {m n : ℕ} {Val : Type} [DecidableEq Val]
    (init : Fin m → Val) (calls : List (CallRecord m n Val)) : Prop :=
  Nonempty (LinearizationWitness init calls)

/-- Lift a `sortByLinKey`-ordered completion with injective interval-contained `LinKey`s into
Herlihy–Wing `IsLinearizable`. -/
theorem linearizable_of_sorted_keys {m n : ℕ} {Val : Type} [DecidableEq Val]
    {init : Fin m → Val} {calls : List (CallRecord m n Val)}
    (kept : List (CallRecord m n Val × CASResp Val))
    (keyOf : CallRecord m n Val × CASResp Val → LinKey)
    (hmem : ∀ x ∈ kept, x.1 ∈ calls ∧ (x.1.endStep.isSome → x.1.ret = some x.2))
    (hfin : ∀ c ∈ calls, c.endStep.isSome → ∃ r, (c, r) ∈ kept)
    (hnodup_id : (kept.map (fun x => x.1.callId)).Nodup)
    (hnodup_key : (kept.map keyOf).Nodup)
    (hin_interval : ∀ x ∈ kept,
      x.1.startStep ≤ (keyOf x).stepIdx ∧
      (∀ t, x.1.endStep = some t → (keyOf x).stepIdx ≤ t))
    (hseq : (seqCASExec init
      ((sortByLinKey keyOf kept).map (fun x => (x.1.obj, x.1.op, x.2)))).isSome) :
    IsLinearizable init calls := by
  let sorted := sortByLinKey keyOf kept
  have hpair : sorted.Pairwise (fun a b => LinKey.lt (keyOf a) (keyOf b)) :=
    pairwise_sortByLinKey keyOf kept hnodup_key
  refine ⟨{
    seq := sorted
    valid_members := fun x hx => hmem x ((mem_sortByLinKey keyOf x kept).1 hx)
    all_finished := fun c hc hfin_c => by
      obtain ⟨r, hr⟩ := hfin c hc hfin_c
      exact ⟨r, (mem_sortByLinKey keyOf (c, r) kept).2 hr⟩
    nodup_ids := nodup_map_sortByLinKey keyOf (fun x => x.1.callId) kept hnodup_id
    respects_precedes := ?_
    seq_valid := hseq
  }⟩
  intro i j hi hj hprec
  rcases hprec with ⟨t₁, hend₁, hlt₁⟩
  have hmem_i : sorted[i] ∈ kept := (mem_sortByLinKey keyOf _ kept).1 (List.getElem_mem hi)
  have hmem_j : sorted[j] ∈ kept := (mem_sortByLinKey keyOf _ kept).1 (List.getElem_mem hj)
  have hi_le : (keyOf sorted[i]).stepIdx ≤ t₁ := (hin_interval _ hmem_i).2 t₁ hend₁
  have hj_le : sorted[j].1.startStep ≤ (keyOf sorted[j]).stepIdx := (hin_interval _ hmem_j).1
  have hstep_lt : (keyOf sorted[i]).stepIdx < (keyOf sorted[j]).stepIdx :=
    Nat.lt_of_le_of_lt hi_le (Nat.lt_of_lt_of_le hlt₁ hj_le)
  have hkey_lt : LinKey.lt (keyOf sorted[i]) (keyOf sorted[j]) := Or.inl hstep_lt
  by_contra hnot
  rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hnot) with hji | heq
  · have hrev := pairwise_getElem_lt hpair hj hi hji
    exact linKey_lt_irrefl _ (linKey_lt_trans hkey_lt hrev)
  · subst heq
    exact linKey_lt_irrefl _ hkey_lt

end LinearizabilityLayer

/-! ## Section 3: Algorithm 1 & Multi-CAS State Machine (`2m + 2n` Registers) -/

section Algorithm1StateMachine

/-- Value stored in shared register `V[o]`: even version `seq` and current object value `val`. -/
structure VReg (Val : Type) where
  -- Version counter (`seq = 0` initially; always even).
  seq : ℕ
  -- Current abstract value stored in the `CAS` object.
  val : Val
  deriving DecidableEq, Repr

/-- Value stored in shared register `P[o]`: competition version `seq`, winning `pid`, and
announcement counter `cp`. -/
structure PReg (n : ℕ) where
  -- Competition sequence number (`0` initially).
  seq : ℕ
  -- Winning process identifier (`Fin n`).
  pid : Fin n
  -- Call counter `c` of the winning process (`cp`).
  cp : ℕ
  deriving DecidableEq, Repr

/-- Value stored in shared announcement register `A[p]`: counter `c` and proposed `val`. -/
structure AReg (Val : Type) where
  -- Process `p`'s announcement sequence number (`0` initially).
  c : ℕ
  -- Announced second argument `b` of `cas(a, b)`.
  val : Val
  deriving DecidableEq, Repr

/-- Value stored in shared result register `R[p]`: counter `c` and return Boolean `ret`. -/
structure RReg where
  -- Process `p`'s return-slot counter (`0` initially).
  c : ℕ
  -- Return value (`false` until a winning Line 18 sets it to `true`).
  ret : Bool
  deriving DecidableEq, Repr

/-- Program counter of process `p` within Algorithm 1. `idle` indicates no active call; all
other states correspond to the next shared-memory instruction (`Lines 11–20`). -/
inductive ProcPC (m n : ℕ) (Val : Type) where
  | idle : ProcPC m n Val
  | casL11 (callId : ℕ) (o : Fin m) (b : Val) (seq5 ci : ℕ) : ProcPC m n Val
  | casL12 (callId : ℕ) (o : Fin m) (seq5 ci : ℕ) : ProcPC m n Val
  | casL13 (callId : ℕ) (o : Fin m) (seq5 ci : ℕ) : ProcPC m n Val
  | casL14 (callId : ℕ) (o : Fin m) (seq5 ci : ℕ) : ProcPC m n Val
  | casL15 (callId : ℕ) (o : Fin m) (seq5 ci : ℕ) : ProcPC m n Val
  | casL16 (callId : ℕ) (o : Fin m) (seq5 ci seq15 : ℕ) (pid15 : Fin n) (cp15 : ℕ) :
      ProcPC m n Val
  | casL18 (callId : ℕ) (o : Fin m) (seq5 ci seq15 : ℕ) (pid15 : Fin n)
      (cp15 ca16 : ℕ) (val16 : Val) : ProcPC m n Val
  | casL19 (callId : ℕ) (o : Fin m) (seq5 ci seq15 : ℕ) (val16 : Val) : ProcPC m n Val
  | casL20 (callId : ℕ) (o : Fin m) (seq5 ci : ℕ) : ProcPC m n Val
  deriving DecidableEq, Repr

/-- Remaining shared-memory steps until the current `CAS` call finishes (`0` when `idle`). -/
def remainingSteps {m n : ℕ} {Val : Type} : ProcPC m n Val → ℕ
  | .idle => 0
  | .casL11 _ _ _ _ _ => 9
  | .casL12 _ _ _ _ => 8
  | .casL13 _ _ _ _ => 7
  | .casL14 _ _ _ _ => 6
  | .casL15 _ _ _ _ => 5
  | .casL16 _ _ _ _ _ _ _ => 4
  | .casL18 _ _ _ _ _ _ _ _ _ => 3
  | .casL19 _ _ _ _ _ _ => 2
  | .casL20 _ _ _ _ => 1

/-- `remainingSteps` is at most `9` for every program counter (so total steps per `CAS` ≤ 10). -/
theorem remainingSteps_le_9 {m n : ℕ} {Val : Type} (pc : ProcPC m n Val) :
    remainingSteps pc ≤ 9 := by
  cases pc <;> simp [remainingSteps]

/-- Schedule action for one atomic step of Algorithm 1: either an idle process invokes a new
`CASOp` on object `o` (executing `Line 2` or `Line 5` immediately), or an active process advances
its next shared-memory instruction. -/
inductive SchedAct (m n : ℕ) (Val : Type) where
  | invoke (p : Fin n) (o : Fin m) (op : CASOp Val) : SchedAct m n Val
  | advance (p : Fin n) : SchedAct m n Val
  deriving DecidableEq, Repr

/-- Process targeted by a schedule action. -/
def SchedAct.proc {m n : ℕ} {Val : Type} : SchedAct m n Val → Fin n
  | .invoke p _ _ => p
  | .advance p => p

/-- Global configuration of the `m`-object, `n`-process Algorithm 1 simulation over `2m + 2n`
shared registers (`V`, `P`, `A`, `R`). -/
structure CASSimState (m n : ℕ) (Val : Type) where
  -- `m` value/version registers `V[o]`.
  V : Fin m → VReg Val
  -- `m` competition registers `P[o]`.
  P : Fin m → PReg n
  -- `n` announcement registers `A[p]`.
  A : Fin n → AReg Val
  -- `n` result registers `R[p]`.
  R : Fin n → RReg
  -- Per-process program counters.
  pc : Fin n → ProcPC m n Val
  -- Per-process monotonic call counters `c`.
  localC : Fin n → ℕ
  -- Chronological list of call records (`callId` equals index).
  calls : List (CallRecord m n Val)
  -- Elapsed schedule steps (`stepCount`).
  stepCount : ℕ

/-- Total shared-register count `2 * m + 2 * n` (`2 * n + 2` at `m = 1`). -/
def regCount (m n : ℕ) : ℕ := 2 * m + 2 * n

/-- At `m = 1`, `regCount 1 n` specializes to `2 * n + 2`. -/
theorem regCount_single (n : ℕ) : regCount 1 n = 2 * n + 2 := by
  unfold regCount
  omega

/-- Concrete `ObjSpec` array of length `2 * m + 2 * n` matching Algorithm 1's shared registers:
indices `[0, m)` are `V[o]` (`rwMaxWriteObjSpec`), `[m, 2m)` are `P[o]` (`fullRegObjSpec`),
`[2m, 2m+n)` are `A[p]` (`rwRegObjSpec`), and `[2m+n, 2m+2n)` are `R[p]` (`rwMaxWriteObjSpec`). -/
def alg1Objs (m n : ℕ) (hn : 1 ≤ n) (Val : Type) (initVal : Fin m → Val) (defaultVal : Val) :
    Fin (regCount m n) → ObjSpec :=
  fun idx =>
    if h1 : idx.val < m then
      rwMaxWriteObjSpec ℕ Val (0, initVal ⟨idx.val, h1⟩)
    else if idx.val < 2 * m then
      fullRegObjSpec ℕ (Fin n × ℕ) (0, ⟨0, hn⟩, 0)
    else if idx.val < 2 * m + n then
      rwRegObjSpec (ℕ × Val) (0, defaultVal)
    else
      rwMaxWriteObjSpec ℕ Bool (0, false)

/-- Initial configuration of Algorithm 1 with `P[o].seq = 0`, `V[o] = (0, initVal o)`, `c = 0`,
`A[p] = (0, defaultVal)`, and `R[p] = (0, false)`. -/
def initCfg {m n : ℕ} (hn : 1 ≤ n) {Val : Type}
    (initVal : Fin m → Val) (defaultVal : Val) : CASSimState m n Val where
  V := fun o => ⟨0, initVal o⟩
  P := fun _ => ⟨0, ⟨0, hn⟩, 0⟩
  A := fun _ => ⟨0, defaultVal⟩
  R := fun _ => ⟨0, false⟩
  pc := fun _ => .idle
  localC := fun _ => 0
  calls := []
  stepCount := 0

/-- Initial state with explicit `P.seq` override (used for negative controls showing
`P.seq ≠ 0` breaks linearizability). -/
def initCfgWithP {m n : ℕ} {Val : Type}
    (initVal : Fin m → Val) (defaultVal : Val) (initP : Fin m → PReg n) :
    CASSimState m n Val where
  V := fun o => ⟨0, initVal o⟩
  P := initP
  A := fun _ => ⟨0, defaultVal⟩
  R := fun _ => ⟨0, false⟩
  pc := fun _ => .idle
  localC := fun _ => 0
  calls := []
  stepCount := 0

/-- Mark call `cid` as finished at step `t` with return value `r`. -/
def finishCall {m n : ℕ} {Val : Type}
    (calls : List (CallRecord m n Val)) (cid t : ℕ) (r : CASResp Val) :
    List (CallRecord m n Val) :=
  calls.map (fun cr =>
    if cr.callId = cid then { cr with endStep := some t, ret := some r } else cr)

/-- Single atomic transition of Algorithm 1 (`useStrictMaxWrite = false` gives the paper's `≤`
semantics; `true` models the strict-`<` negative control on Line 18). -/
def stepCfgWith {m n : ℕ} {Val : Type} [DecidableEq Val]
    (useStrictMaxWrite : Bool)
    (s : CASSimState m n Val) (act : SchedAct m n Val) : CASSimState m n Val :=
  let t := s.stepCount
  match act with
  | .invoke p o op =>
    match s.pc p with
    | .idle =>
      let cid := s.calls.length
      match op with
      | .read =>
        let v := (s.V o).val
        let recNew : CallRecord m n Val :=
          { callId := cid, proc := p, obj := o, op := .read
            startStep := t, endStep := some t, ret := some (.readVal v) }
        { s with calls := s.calls ++ [recNew], stepCount := t + 1 }
      | .cas a b =>
        let vo := s.V o
        if a ≠ vo.val then
          let recNew : CallRecord m n Val :=
            { callId := cid, proc := p, obj := o, op := .cas a b
              startStep := t, endStep := some t, ret := some (.casAck false) }
          { s with calls := s.calls ++ [recNew], stepCount := t + 1 }
        else if a = b then
          let recNew : CallRecord m n Val :=
            { callId := cid, proc := p, obj := o, op := .cas a b
              startStep := t, endStep := some t, ret := some (.casAck true) }
          { s with calls := s.calls ++ [recNew], stepCount := t + 1 }
        else
          let ci := s.localC p + 1
          let recNew : CallRecord m n Val :=
            { callId := cid, proc := p, obj := o, op := .cas a b
              startStep := t, endStep := none, ret := none }
          { s with
            pc := Function.update s.pc p (.casL11 cid o b vo.seq ci)
            localC := Function.update s.localC p ci
            calls := s.calls ++ [recNew]
            stepCount := t + 1 }
    | _ => { s with stepCount := t + 1 }
  | .advance p =>
    match s.pc p with
    | .idle => { s with stepCount := t + 1 }
    | .casL11 cid o b seq5 ci =>
      { s with
        A := Function.update s.A p ⟨ci, b⟩
        pc := Function.update s.pc p (.casL12 cid o seq5 ci)
        stepCount := t + 1 }
    | .casL12 cid o seq5 ci =>
      { s with
        R := Function.update s.R p ⟨ci, false⟩
        pc := Function.update s.pc p (.casL13 cid o seq5 ci)
        stepCount := t + 1 }
    | .casL13 cid o seq5 ci =>
      let po := s.P o
      let po' := if po.seq ≤ seq5 + 1 then ⟨seq5 + 1, p, ci⟩ else po
      { s with
        P := Function.update s.P o po'
        pc := Function.update s.pc p (.casL14 cid o seq5 ci)
        stepCount := t + 1 }
    | .casL14 cid o seq5 ci =>
      let po := s.P o
      let po' := if po.seq ≤ seq5 + 2 then { po with seq := seq5 + 2 } else po
      { s with
        P := Function.update s.P o po'
        pc := Function.update s.pc p (.casL15 cid o seq5 ci)
        stepCount := t + 1 }
    | .casL15 cid o seq5 ci =>
      let po := s.P o
      { s with
        pc := Function.update s.pc p (.casL16 cid o seq5 ci po.seq po.pid po.cp)
        stepCount := t + 1 }
    | .casL16 cid o seq5 ci seq15 pid15 cp15 =>
      let ap := s.A pid15
      let pc' :=
        if seq15 % 2 = 0 ∧ cp15 = ap.c then
          .casL18 cid o seq5 ci seq15 pid15 cp15 ap.c ap.val
        else
          .casL20 cid o seq5 ci
      { s with
        pc := Function.update s.pc p pc'
        stepCount := t + 1 }
    | .casL18 cid o seq5 ci seq15 pid15 _ ca16 val16 =>
      let rp := s.R pid15
      let cond := if useStrictMaxWrite then rp.c < ca16 else rp.c ≤ ca16
      let rp' := if cond then ⟨ca16, true⟩ else rp
      { s with
        R := Function.update s.R pid15 rp'
        pc := Function.update s.pc p (.casL19 cid o seq5 ci seq15 val16)
        stepCount := t + 1 }
    | .casL19 cid o seq5 ci seq15 val16 =>
      let vo := s.V o
      let vo' := if vo.seq ≤ seq15 then ⟨seq15, val16⟩ else vo
      { s with
        V := Function.update s.V o vo'
        pc := Function.update s.pc p (.casL20 cid o seq5 ci)
        stepCount := t + 1 }
    | .casL20 cid _ _ _ =>
      let ret := (s.R p).ret
      { s with
        pc := Function.update s.pc p .idle
        calls := finishCall s.calls cid t (.casAck ret)
        stepCount := t + 1 }

/-- Standard single-step transition of Algorithm 1 (`useStrictMaxWrite = false`). -/
abbrev stepCfg {m n : ℕ} {Val : Type} [DecidableEq Val]
    (s : CASSimState m n Val) (act : SchedAct m n Val) : CASSimState m n Val :=
  stepCfgWith false s act

/-- Execute a finite schedule `sched` sequentially from `s`. -/
def execCfgWith {m n : ℕ} {Val : Type} [DecidableEq Val]
    (useStrictMaxWrite : Bool) (s : CASSimState m n Val) :
    List (SchedAct m n Val) → CASSimState m n Val
  | [] => s
  | act :: rest => execCfgWith useStrictMaxWrite (stepCfgWith useStrictMaxWrite s act) rest

/-- Standard multi-step execution of Algorithm 1. -/
abbrev execCfg {m n : ℕ} {Val : Type} [DecidableEq Val]
    (s : CASSimState m n Val) (sched : List (SchedAct m n Val)) : CASSimState m n Val :=
  execCfgWith false s sched

/-- `execCfgWith` on empty schedule is the identity. -/
@[simp]
theorem execCfgWith_nil {m n : ℕ} {Val : Type} [DecidableEq Val]
    (useStrict : Bool) (s : CASSimState m n Val) :
    execCfgWith useStrict s [] = s := rfl

/-- `execCfgWith` on a cons schedule steps once and recurses. -/
@[simp]
theorem execCfgWith_cons {m n : ℕ} {Val : Type} [DecidableEq Val]
    (useStrict : Bool) (s : CASSimState m n Val) (a : SchedAct m n Val)
    (rest : List (SchedAct m n Val)) :
    execCfgWith useStrict s (a :: rest) =
      execCfgWith useStrict (stepCfgWith useStrict s a) rest := rfl

/-- `execCfgWith` distributes over schedule concatenation. -/
theorem execCfgWith_append {m n : ℕ} {Val : Type} [DecidableEq Val]
    (useStrict : Bool) (s : CASSimState m n Val)
    (xs ys : List (SchedAct m n Val)) :
    execCfgWith useStrict s (xs ++ ys) =
      execCfgWith useStrict (execCfgWith useStrict s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => exact ih (stepCfgWith useStrict s a)

/-- `stepCount` advances by exact `+ 1` on every `stepCfgWith` transition. -/
@[simp]
theorem stepCfgWith_stepCount {m n : ℕ} {Val : Type} [DecidableEq Val]
    (useStrict : Bool) (s : CASSimState m n Val) (act : SchedAct m n Val) :
    (stepCfgWith useStrict s act).stepCount = s.stepCount + 1 := by
  cases act with
  | invoke p o op =>
    cases hpc : s.pc p <;> cases op <;> simp [stepCfgWith, hpc]
    · split_ifs <;> rfl
  | advance p =>
    cases hpc : s.pc p <;> simp [stepCfgWith, hpc]

/-- `execCfgWith` increments `stepCount` by `sched.length`. -/
@[simp]
theorem execCfgWith_stepCount {m n : ℕ} {Val : Type} [DecidableEq Val]
    (useStrict : Bool) (s : CASSimState m n Val) (sched : List (SchedAct m n Val)) :
    (execCfgWith useStrict s sched).stepCount = s.stepCount + sched.length := by
  induction sched generalizing s with
  | nil => simp
  | cons a rest ih =>
    simp only [execCfgWith_cons, List.length_cons, ih, stepCfgWith_stepCount]
    omega

/-- Advancing a distinct process `q ≠ act.proc` preserves `pc q` and `localC q`. -/
theorem stepCfgWith_pc_localC_ne {m n : ℕ} {Val : Type} [DecidableEq Val]
    (useStrict : Bool) (s : CASSimState m n Val) (act : SchedAct m n Val)
    {q : Fin n} (hne : q ≠ act.proc) :
    (stepCfgWith useStrict s act).pc q = s.pc q ∧
    (stepCfgWith useStrict s act).localC q = s.localC q := by
  cases act with
  | invoke p o op =>
    change q ≠ p at hne
    cases hpc : s.pc p <;> cases op <;>
      simp [stepCfgWith, hpc]
    · split_ifs <;> simp [Function.update_of_ne hne]
  | advance p =>
    change q ≠ p at hne
    cases hpc : s.pc p <;>
      simp [stepCfgWith, hpc, Function.update_of_ne hne]

end Algorithm1StateMachine

/-! ## Section 4: Wait-Freedom (`O(1)` Step Bound) and Register Bit-Width (`O(log T + log n + W)`) -/

section WaitFreedomAndBitWidth

/-- Each `advance p` step strictly reduces `remainingSteps (s.pc p)` whenever `s.pc p ≠ .idle`. -/
theorem remainingSteps_advance_lt {m n : ℕ} {Val : Type} [DecidableEq Val]
    (useStrict : Bool) (s : CASSimState m n Val) (p : Fin n) (hbusy : s.pc p ≠ .idle) :
    remainingSteps ((stepCfgWith useStrict s (.advance p)).pc p) < remainingSteps (s.pc p) := by
  cases hpc : s.pc p with
  | idle => exact False.elim (hbusy hpc)
  | casL11 _ _ _ _ _ => simp [stepCfgWith, hpc, remainingSteps]
  | casL12 _ _ _ _ => simp [stepCfgWith, hpc, remainingSteps]
  | casL13 _ _ _ _ => simp [stepCfgWith, hpc, remainingSteps]
  | casL14 _ _ _ _ => simp [stepCfgWith, hpc, remainingSteps]
  | casL15 _ _ _ _ => simp [stepCfgWith, hpc, remainingSteps]
  | casL16 _ _ _ _ _ _ _ =>
    simp only [stepCfgWith, hpc, Function.update_self]
    split_ifs <;> simp [remainingSteps]
  | casL18 _ _ _ _ _ _ _ _ _ => simp [stepCfgWith, hpc, remainingSteps]
  | casL19 _ _ _ _ _ _ => simp [stepCfgWith, hpc, remainingSteps]
  | casL20 _ _ _ _ => simp [stepCfgWith, hpc, remainingSteps]

/-- Once `s.pc p = .idle`, any schedule without `.invoke p` keeps `pc p = .idle`. -/
private theorem execCfgWith_stay_idle {m n : ℕ} {Val : Type} [DecidableEq Val]
    (useStrict : Bool) (s : CASSimState m n Val) (p : Fin n) (sched : List (SchedAct m n Val))
    (hidle : s.pc p = .idle) (hnoinv : ∀ a ∈ sched, a.proc = p → a = .advance p) :
    (execCfgWith useStrict s sched).pc p = .idle := by
  induction sched generalizing s with
  | nil => exact hidle
  | cons a rest ih =>
    by_cases hap : a.proc = p
    · have ha : a = .advance p := hnoinv a List.mem_cons_self hap
      subst ha
      exact ih _ (by simp [stepCfgWith, hidle])
        (fun b hb => hnoinv b (List.mem_cons_of_mem _ hb))
    · have hpc' : (stepCfgWith useStrict s a).pc p = .idle := by
        rw [(stepCfgWith_pc_localC_ne useStrict s a (Ne.symm hap)).1, hidle]
      exact ih _ hpc' (fun b hb => hnoinv b (List.mem_cons_of_mem _ hb))

/-- Wait-free helper: any schedule containing at least `remainingSteps (s.pc p)` steps of
`.advance p` (with no `.invoke p` while `p` is busy) returns `p` to `.idle`. -/
theorem advance_wait_free_aux {m n : ℕ} {Val : Type} [DecidableEq Val]
    (useStrict : Bool) (k : ℕ) :
    ∀ (s : CASSimState m n Val) (p : Fin n) (sched : List (SchedAct m n Val)),
      remainingSteps (s.pc p) ≤ k →
      (∀ a ∈ sched, a.proc = p → a = .advance p) →
      k ≤ sched.count (.advance p) →
      (execCfgWith useStrict s sched).pc p = .idle := by
  induction k with
  | zero =>
    intro s p sched hle hnoinv _
    have hrem0 : remainingSteps (s.pc p) = 0 := by omega
    have hidle : s.pc p = .idle := by
      cases hpc : s.pc p <;> simp [hpc, remainingSteps] at hrem0 ⊢
    exact execCfgWith_stay_idle useStrict s p sched hidle hnoinv
  | succ k ih =>
    intro s p sched hle hnoinv hcnt
    induction sched generalizing s with
    | nil => simp at hcnt
    | cons a rest ih_sched =>
      by_cases hidle : s.pc p = .idle
      · exact execCfgWith_stay_idle useStrict s p (a :: rest) hidle hnoinv
      · by_cases hap : a.proc = p
        · have ha : a = .advance p := hnoinv a List.mem_cons_self hap
          subst ha
          have hlt := remainingSteps_advance_lt useStrict s p hidle
          have hle' : remainingSteps ((stepCfgWith useStrict s (.advance p)).pc p) ≤ k := by
            omega
          have hcnt' : k ≤ rest.count (.advance p) := by
            rw [List.count_cons_self] at hcnt
            omega
          exact ih (stepCfgWith useStrict s (.advance p)) p rest hle'
            (fun b hb => hnoinv b (List.mem_cons_of_mem _ hb)) hcnt'
        · have hne : p ≠ a.proc := Ne.symm hap
          have hpc_eq : (stepCfgWith useStrict s a).pc p = s.pc p :=
            (stepCfgWith_pc_localC_ne useStrict s a hne).1
          have hne_act : a ≠ .advance p := fun h => hap (by simp [h, SchedAct.proc])
          have hcnt' : k + 1 ≤ rest.count (.advance p) := by
            rw [List.count_cons_of_ne hne_act] at hcnt
            exact hcnt
          exact ih_sched (stepCfgWith useStrict s a) (by rw [hpc_eq]; exact hle)
            (fun b hb => hnoinv b (List.mem_cons_of_mem _ hb)) hcnt'

/-- **Wait-Free `O(1)` Step Bound for `read()`:** When idle process `p` invokes `.read`,
Algorithm 1 completes in `1` step (`pc p` remains `.idle`). -/
theorem read_takes_1_step {m n : ℕ} {Val : Type} [DecidableEq Val]
    (useStrict : Bool) (s : CASSimState m n Val) (p : Fin n) (o : Fin m)
    (hidle : s.pc p = .idle) :
    (stepCfgWith useStrict s (.invoke p o .read)).pc p = .idle := by
  simp [stepCfgWith, hidle]

/-- **Wait-Free `O(1)` Step Bound for `compare-and-swap(a, b)`:** Starting from `invoke p o
(.cas a b)` on an idle process `p`, any continuation schedule `rest` containing at least `9`
`.advance p` steps (and no `.invoke p`) returns `p` to `.idle` (at most `10` steps of `p` total,
regardless of how other processes are scheduled). -/
theorem cas_finishes_within_10_steps {m n : ℕ} {Val : Type} [DecidableEq Val]
    (useStrict : Bool) (s : CASSimState m n Val) (p : Fin n) (o : Fin m) (a b : Val)
    (rest : List (SchedAct m n Val))
    (hnoinv : ∀ act ∈ rest, act.proc = p → act = .advance p)
    (hcnt : 9 ≤ rest.count (.advance p)) :
    (execCfgWith useStrict (stepCfgWith useStrict s (.invoke p o (.cas a b))) rest).pc p = .idle :=
  advance_wait_free_aux useStrict 9
    (stepCfgWith useStrict s (.invoke p o (.cas a b))) p rest
    (remainingSteps_le_9 _) hnoinv hcnt

end WaitFreedomAndBitWidth

/-! ## Section 5: Global Invariants (`SimInv`, `P.seq ≤ V.seq + 2`) and `Lemmas 2–4` -/

section GlobalInvariants

/-- Per-PC structural invariants linking local process state to global registers `V, P, A, R`. -/
def pcInv {m n : ℕ} {Val : Type} (s : CASSimState m n Val) (p : Fin n) : Prop :=
  match s.pc p with
  | .idle => True
  | .casL11 _ o _ seq5 ci =>
    ci = s.localC p ∧ 1 ≤ ci ∧ seq5 ≤ (s.V o).seq ∧ seq5 % 2 = 0
  | .casL12 _ o seq5 ci =>
    ci = s.localC p ∧ 1 ≤ ci ∧ seq5 ≤ (s.V o).seq ∧ seq5 % 2 = 0 ∧ (s.A p).c = ci
  | .casL13 _ o seq5 ci =>
    ci = s.localC p ∧ 1 ≤ ci ∧ seq5 ≤ (s.V o).seq ∧ seq5 % 2 = 0 ∧
      (s.A p).c = ci ∧ (s.R p).c = ci
  | .casL14 _ o seq5 ci =>
    ci = s.localC p ∧ 1 ≤ ci ∧ seq5 ≤ (s.V o).seq ∧ seq5 % 2 = 0 ∧
      (s.A p).c = ci ∧ (s.R p).c = ci ∧ seq5 + 1 ≤ (s.P o).seq
  | .casL15 _ o seq5 ci =>
    ci = s.localC p ∧ 1 ≤ ci ∧ seq5 ≤ (s.V o).seq ∧ seq5 % 2 = 0 ∧
      (s.A p).c = ci ∧ (s.R p).c = ci ∧ seq5 + 2 ≤ (s.P o).seq
  | .casL16 _ o seq5 ci seq15 pid15 cp15 =>
    ci = s.localC p ∧ 1 ≤ ci ∧ seq5 ≤ (s.V o).seq ∧ seq5 % 2 = 0 ∧
      (s.A p).c = ci ∧ (s.R p).c = ci ∧ seq5 + 2 ≤ seq15 ∧ seq15 ≤ (s.P o).seq ∧
      cp15 ≤ s.localC pid15
  | .casL18 _ o seq5 ci seq15 pid15 cp15 ca16 _ =>
    ci = s.localC p ∧ 1 ≤ ci ∧ seq5 ≤ (s.V o).seq ∧ seq5 % 2 = 0 ∧
      (s.A p).c = ci ∧ (s.R p).c = ci ∧ seq5 + 2 ≤ seq15 ∧ seq15 ≤ (s.P o).seq ∧
      seq15 % 2 = 0 ∧ cp15 = ca16 ∧ ca16 ≤ (s.A pid15).c ∧ (pid15 = p → ca16 = ci)
  | .casL19 _ o seq5 ci seq15 _ =>
    ci = s.localC p ∧ 1 ≤ ci ∧ seq5 ≤ (s.V o).seq ∧ seq5 % 2 = 0 ∧
      (s.A p).c = ci ∧ (s.R p).c = ci ∧ seq5 + 2 ≤ seq15 ∧ seq15 ≤ (s.P o).seq ∧
      seq15 % 2 = 0
  | .casL20 _ o seq5 ci =>
    ci = s.localC p ∧ 1 ≤ ci ∧ seq5 ≤ (s.V o).seq ∧ seq5 % 2 = 0 ∧
      (s.A p).c = ci ∧ (s.R p).c = ci

/-- Global inductive invariant for Algorithm 1 across all `m` `CAS` objects and `n` processes. -/
structure SimInv {m n : ℕ} {Val : Type} (s : CASSimState m n Val) : Prop where
  -- `Lemma 2`: `V[o].seq` is always even.
  vSeq_even : ∀ o : Fin m, (s.V o).seq % 2 = 0
  -- Repaired global invariant: `P[o].seq` never outpaces `V[o].seq + 2`.
  pSeq_le_vSeq_add_two : ∀ o : Fin m, (s.P o).seq ≤ (s.V o).seq + 2
  -- Bit-width invariant: `V[o].seq ≤ 2 * s.stepCount`.
  vSeq_le_two_step : ∀ o : Fin m, (s.V o).seq ≤ 2 * s.stepCount
  -- Announcement counter never exceeds process `p`'s local counter.
  aC_le_localC : ∀ p : Fin n, (s.A p).c ≤ s.localC p
  -- Result counter never exceeds process `p`'s local counter.
  rC_le_localC : ∀ p : Fin n, (s.R p).c ≤ s.localC p
  -- Process local counter never exceeds elapsed steps.
  localC_le_step : ∀ p : Fin n, s.localC p ≤ s.stepCount
  -- `P[o].cp` never exceeds `localC (P[o].pid)`.
  pCp_le_localC : ∀ o : Fin m, (s.P o).cp ≤ s.localC (s.P o).pid
  -- Every process satisfies its program-counter invariant.
  pc_ok : ∀ p : Fin n, pcInv s p

/-- `SimInv` holds in the initial configuration `initCfg` (`P.seq = 0`). -/
theorem simInv_init {m n : ℕ} (hn : 1 ≤ n) {Val : Type}
    (initVal : Fin m → Val) (defaultVal : Val) :
    SimInv (initCfg hn initVal defaultVal) where
  vSeq_even := fun _ => by simp [initCfg]
  pSeq_le_vSeq_add_two := fun _ => by simp [initCfg]
  vSeq_le_two_step := fun _ => by simp [initCfg]
  aC_le_localC := fun _ => by simp [initCfg]
  rC_le_localC := fun _ => by simp [initCfg]
  localC_le_step := fun _ => by simp [initCfg]
  pCp_le_localC := fun _ => by simp [initCfg]
  pc_ok := fun _ => by simp [pcInv, initCfg]

/-- Helper: `pcInv` is preserved when registers only grow and `pc q` does not change. -/
private theorem pcInv_mono {m n : ℕ} {Val : Type} {s s' : CASSimState m n Val} {q : Fin n}
    (hq : pcInv s q) (hpc : s'.pc q = s.pc q) (hlc : s'.localC q = s.localC q)
    (haq : (s'.A q).c = (s.A q).c)
    (hrq : (s.R q).c = (s.A q).c → (s'.R q).c = (s.R q).c)
    (hv : ∀ o, (s.V o).seq ≤ (s'.V o).seq)
    (hp : ∀ o, (s.P o).seq ≤ (s'.P o).seq)
    (hlcAll : ∀ r, s.localC r ≤ s'.localC r)
    (haAll : ∀ r, (s.A r).c ≤ (s'.A r).c) :
    pcInv s' q := by
  unfold pcInv at hq ⊢
  rw [hpc]
  cases hc : s.pc q with
  | idle => trivial
  | casL11 cid o b seq5 ci =>
    rw [hc] at hq
    rcases hq with ⟨h1, h2, h3, h4⟩
    exact ⟨h1.trans hlc.symm, h2, le_trans h3 (hv o), h4⟩
  | casL12 cid o seq5 ci =>
    rw [hc] at hq
    rcases hq with ⟨h1, h2, h3, h4, h5⟩
    exact ⟨h1.trans hlc.symm, h2, le_trans h3 (hv o), h4, haq.trans h5⟩
  | casL13 cid o seq5 ci =>
    rw [hc] at hq
    rcases hq with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1.trans hlc.symm, h2, le_trans h3 (hv o), h4, haq.trans h5,
      (hrq (h6.trans h5.symm)).trans h6⟩
  | casL14 cid o seq5 ci =>
    rw [hc] at hq
    rcases hq with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h1.trans hlc.symm, h2, le_trans h3 (hv o), h4, haq.trans h5,
      (hrq (h6.trans h5.symm)).trans h6, le_trans h7 (hp o)⟩
  | casL15 cid o seq5 ci =>
    rw [hc] at hq
    rcases hq with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨h1.trans hlc.symm, h2, le_trans h3 (hv o), h4, haq.trans h5,
      (hrq (h6.trans h5.symm)).trans h6, le_trans h7 (hp o)⟩
  | casL16 cid o seq5 ci seq15 pid15 cp15 =>
    rw [hc] at hq
    rcases hq with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨h1.trans hlc.symm, h2, le_trans h3 (hv o), h4, haq.trans h5,
      (hrq (h6.trans h5.symm)).trans h6, h7, le_trans h8 (hp o), le_trans h9 (hlcAll pid15)⟩
  | casL18 cid o seq5 ci seq15 pid15 cp15 ca16 val16 =>
    rw [hc] at hq
    rcases hq with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨h1.trans hlc.symm, h2, le_trans h3 (hv o), h4, haq.trans h5,
      (hrq (h6.trans h5.symm)).trans h6, h7, le_trans h8 (hp o), h9, h10,
      le_trans h11 (haAll pid15), h12⟩
  | casL19 cid o seq5 ci seq15 val16 =>
    rw [hc] at hq
    rcases hq with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
    exact ⟨h1.trans hlc.symm, h2, le_trans h3 (hv o), h4, haq.trans h5,
      (hrq (h6.trans h5.symm)).trans h6, h7, le_trans h8 (hp o), h9⟩
  | casL20 cid o seq5 ci =>
    rw [hc] at hq
    rcases hq with ⟨h1, h2, h3, h4, h5, h6⟩
    exact ⟨h1.trans hlc.symm, h2, le_trans h3 (hv o), h4, haq.trans h5,
      (hrq (h6.trans h5.symm)).trans h6⟩

/-- Helper: `SimInv` is preserved whenever only `calls` and `stepCount := s.stepCount + 1`
change. -/
private theorem simInv_bump_stepCount {m n : ℕ} {Val : Type} {s s' : CASSimState m n Val}
    (hinv : SimInv s) (hV : s'.V = s.V) (hP : s'.P = s.P) (hA : s'.A = s.A) (hR : s'.R = s.R)
    (hpc : s'.pc = s.pc) (hlc : s'.localC = s.localC) (hsc : s'.stepCount = s.stepCount + 1) :
    SimInv s' where
  vSeq_even := fun o => by rw [hV]; exact hinv.vSeq_even o
  pSeq_le_vSeq_add_two := fun o => by rw [hP, hV]; exact hinv.pSeq_le_vSeq_add_two o
  vSeq_le_two_step := fun o => by rw [hV, hsc]; have := hinv.vSeq_le_two_step o; omega
  aC_le_localC := fun q => by rw [hA, hlc]; exact hinv.aC_le_localC q
  rC_le_localC := fun q => by rw [hR, hlc]; exact hinv.rC_le_localC q
  localC_le_step := fun q => by rw [hlc, hsc]; have := hinv.localC_le_step q; omega
  pCp_le_localC := fun o => by rw [hP, hlc]; exact hinv.pCp_le_localC o
  pc_ok := fun q =>
    pcInv_mono (hinv.pc_ok q) (congrFun hpc q) (congrFun hlc q)
      (by rw [hA]) (fun _ => by rw [hR]) (fun o => by rw [hV]) (fun o => by rw [hP])
      (fun r => by rw [hlc]) (fun r => by rw [hA])

/-- One-step monotonicity of `V.seq`, `P.seq`, `A.c`, `R.c`, and `localC` under `SimInv`. -/
theorem stepCfgWith_reg_mono {m n : ℕ} {Val : Type} [DecidableEq Val]
    (useStrict : Bool) {s : CASSimState m n Val} (hinv : SimInv s)
    (act : SchedAct m n Val) :
    (∀ o, (s.V o).seq ≤ ((stepCfgWith useStrict s act).V o).seq) ∧
    (∀ o, (s.P o).seq ≤ ((stepCfgWith useStrict s act).P o).seq) ∧
    (∀ q, (s.A q).c ≤ ((stepCfgWith useStrict s act).A q).c) ∧
    (∀ q, (s.R q).c ≤ ((stepCfgWith useStrict s act).R q).c) ∧
    (∀ q, s.localC q ≤ (stepCfgWith useStrict s act).localC q) := by
  cases act with
  | invoke p o op =>
    cases hpc : s.pc p <;> cases op
    all_goals dsimp only [stepCfgWith]; rw [hpc]; dsimp only
    all_goals try exact ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl,
      fun _ => le_rfl, fun _ => le_rfl⟩
    · split_ifs
      · exact ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl,
          fun _ => le_rfl, fun _ => le_rfl⟩
      · exact ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl,
          fun _ => le_rfl, fun _ => le_rfl⟩
      · refine ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl, ?_⟩
        intro q
        by_cases hqp : q = p <;> simp [hqp, Function.update]
  | advance p =>
    have hpc_p := hinv.pc_ok p
    unfold pcInv at hpc_p
    cases hpc : s.pc p with
    | idle | casL15 _ _ _ _ | casL16 _ _ _ _ _ _ _ | casL20 _ _ _ _ =>
      dsimp only [stepCfgWith]; rw [hpc]; dsimp only
      exact ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl,
        fun _ => le_rfl, fun _ => le_rfl⟩
    | casL11 cid o b seq5 ci =>
      rw [hpc] at hpc_p
      dsimp only [stepCfgWith]; rw [hpc]; dsimp only
      refine ⟨fun _ => le_rfl, fun _ => le_rfl, ?_, fun _ => le_rfl, fun _ => le_rfl⟩
      intro q
      by_cases hqp : q = p
      · subst hqp; simp only [Function.update_self]; have := hinv.aC_le_localC q; omega
      · simp [Function.update_of_ne hqp]
    | casL12 cid o seq5 ci =>
      rw [hpc] at hpc_p
      dsimp only [stepCfgWith]; rw [hpc]; dsimp only
      refine ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl, ?_, fun _ => le_rfl⟩
      intro q
      by_cases hqp : q = p
      · subst hqp; simp only [Function.update_self]; have := hinv.rC_le_localC q; omega
      · simp [Function.update_of_ne hqp]
    | casL13 cid o seq5 ci =>
      dsimp only [stepCfgWith]; rw [hpc]; dsimp only
      refine ⟨fun _ => le_rfl, ?_, fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl⟩
      intro o'
      by_cases hoo : o' = o
      · subst hoo; simp only [Function.update_self]; split_ifs <;> omega
      · simp [Function.update_of_ne hoo]
    | casL14 cid o seq5 ci =>
      dsimp only [stepCfgWith]; rw [hpc]; dsimp only
      refine ⟨fun _ => le_rfl, ?_, fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl⟩
      intro o'
      by_cases hoo : o' = o
      · subst hoo; simp only [Function.update_self]; split_ifs <;> omega
      · simp [Function.update_of_ne hoo]
    | casL18 cid o seq5 ci seq15 pid15 cp15 ca16 val16 =>
      dsimp [stepCfgWith]; rw [hpc]; dsimp
      refine ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl, ?_, fun _ => le_rfl⟩
      intro q
      by_cases hqp : q = pid15
      · subst hqp; simp only [Function.update_self]
        cases useStrict <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
          split_ifs <;> (try dsimp) <;> omega
      · simp [Function.update_of_ne hqp]
    | casL19 cid o seq5 ci seq15 val16 =>
      dsimp only [stepCfgWith]; rw [hpc]; dsimp only
      refine ⟨?_, fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl⟩
      intro o'
      by_cases hoo : o' = o
      · subst hoo; simp only [Function.update_self]; split_ifs <;> omega
      · simp [Function.update_of_ne hoo]

/-- Helper to unpack `SimInv` over a record constructor so `V`, `P`, `A`, `R`, `pc`, `localC`,
and `stepCount` appear directly without field-projection wrappers. -/
private theorem simInv_mk {m n : ℕ} {Val : Type}
    (V : Fin m → VReg Val) (P : Fin m → PReg n) (A : Fin n → AReg Val) (R : Fin n → RReg)
    (pc : Fin n → ProcPC m n Val) (localC : Fin n → ℕ) (calls : List (CallRecord m n Val))
    (stepCount : ℕ)
    (h1 : ∀ o, (V o).seq % 2 = 0)
    (h2 : ∀ o, (P o).seq ≤ (V o).seq + 2)
    (h3 : ∀ o, (V o).seq ≤ 2 * stepCount)
    (h4 : ∀ p, (A p).c ≤ localC p)
    (h5 : ∀ p, (R p).c ≤ localC p)
    (h6 : ∀ p, localC p ≤ stepCount)
    (h7 : ∀ o, (P o).cp ≤ localC (P o).pid)
    (h8 : ∀ p, pcInv ⟨V, P, A, R, pc, localC, calls, stepCount⟩ p) :
    SimInv ⟨V, P, A, R, pc, localC, calls, stepCount⟩ :=
  ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩

/-- `SimInv` is preserved by every `stepCfgWith` transition. -/
theorem simInv_step {m n : ℕ} {Val : Type} [DecidableEq Val]
    (useStrict : Bool) {s : CASSimState m n Val} (hinv : SimInv s)
    (act : SchedAct m n Val) :
    SimInv (stepCfgWith useStrict s act) := by
  obtain ⟨hmV, hmP, hmA, hmR, hmLC⟩ := stepCfgWith_reg_mono useStrict hinv act
  cases act with
  | invoke p o op =>
    cases hpc : s.pc p
    · cases op with
      | read =>
        exact simInv_bump_stepCount hinv
          (by simp [stepCfgWith, hpc]) (by simp [stepCfgWith, hpc])
          (by simp [stepCfgWith, hpc]) (by simp [stepCfgWith, hpc])
          (by simp [stepCfgWith, hpc]) (by simp [stepCfgWith, hpc])
          (by simp [stepCfgWith, hpc])
      | cas a b =>
        by_cases hneq : a ≠ (s.V o).val
        · exact simInv_bump_stepCount hinv
            (by simp [stepCfgWith, hpc, hneq]) (by simp [stepCfgWith, hpc, hneq])
            (by simp [stepCfgWith, hpc, hneq]) (by simp [stepCfgWith, hpc, hneq])
            (by simp [stepCfgWith, hpc, hneq]) (by simp [stepCfgWith, hpc, hneq])
            (by simp [stepCfgWith, hpc, hneq])
        · by_cases heq : a = b
          · exact simInv_bump_stepCount hinv
              (by simp [stepCfgWith, hpc, ite_eq_right hneq, ite_eq_left heq])
              (by simp [stepCfgWith, hpc, ite_eq_right hneq, ite_eq_left heq])
              (by simp [stepCfgWith, hpc, ite_eq_right hneq, ite_eq_left heq])
              (by simp [stepCfgWith, hpc, ite_eq_right hneq, ite_eq_left heq])
              (by simp [stepCfgWith, hpc, ite_eq_right hneq, ite_eq_left heq])
              (by simp [stepCfgWith, hpc, ite_eq_right hneq, ite_eq_left heq])
              (by simp [stepCfgWith, hpc, ite_eq_right hneq, ite_eq_left heq])
          · dsimp [stepCfgWith] at hmV hmP hmA hmR hmLC ⊢
            rw [hpc] at hmV hmP hmA hmR hmLC ⊢
            dsimp at hmV hmP hmA hmR hmLC ⊢
            rw [ite_eq_right hneq, ite_eq_right heq] at hmV hmP hmA hmR hmLC ⊢
            try dsimp at hmV hmP hmA hmR hmLC ⊢
            apply simInv_mk
            · exact hinv.vSeq_even
            · exact hinv.pSeq_le_vSeq_add_two
            · intro o'; have := hinv.vSeq_le_two_step o'; omega
            · intro q
              by_cases hqp : q = p
              · subst hqp; rw [Function.update_self]; have := hinv.aC_le_localC q; omega
              · rw [Function.update_of_ne hqp]; exact hinv.aC_le_localC q
            · intro q
              by_cases hqp : q = p
              · subst hqp; rw [Function.update_self]; have := hinv.rC_le_localC q; omega
              · rw [Function.update_of_ne hqp]; exact hinv.rC_le_localC q
            · intro q
              by_cases hqp : q = p
              · subst hqp; rw [Function.update_self]; have := hinv.localC_le_step q; omega
              · rw [Function.update_of_ne hqp]; have := hinv.localC_le_step q; omega
            · intro o'
              have := hinv.pCp_le_localC o'
              by_cases hqp : (s.P o').pid = p
              · rw [hqp, Function.update_self]; rw [hqp] at this; omega
              · rw [Function.update_of_ne hqp]; exact this
            · intro q
              by_cases hqp : q = p
              · subst hqp
                unfold pcInv
                dsimp; rw [Function.update_self, Function.update_self]; try dsimp
                exact ⟨rfl, by omega, le_rfl, hinv.vSeq_even o⟩
              · exact pcInv_mono (hinv.pc_ok q)
                  (by simp [Function.update_of_ne hqp])
                  (by simp [Function.update_of_ne hqp])
                  rfl (fun _ => rfl) hmV hmP hmLC hmA
    all_goals
      exact simInv_bump_stepCount hinv
        (by simp [stepCfgWith, hpc]) (by simp [stepCfgWith, hpc])
        (by simp [stepCfgWith, hpc]) (by simp [stepCfgWith, hpc])
        (by simp [stepCfgWith, hpc]) (by simp [stepCfgWith, hpc])
        (by simp [stepCfgWith, hpc])
  | advance p =>
    have hpc_p := hinv.pc_ok p
    unfold pcInv at hpc_p
    cases hpc : s.pc p with
    | idle =>
      exact simInv_bump_stepCount hinv
        (by simp [stepCfgWith, hpc]) (by simp [stepCfgWith, hpc])
        (by simp [stepCfgWith, hpc]) (by simp [stepCfgWith, hpc])
        (by simp [stepCfgWith, hpc]) (by simp [stepCfgWith, hpc])
        (by simp [stepCfgWith, hpc])
    | casL11 cid o b seq5 ci =>
      rw [hpc] at hpc_p
      rcases hpc_p with ⟨hlc, hci1, hseq5, heven5⟩
      dsimp [stepCfgWith] at hmV hmP hmA hmR hmLC ⊢
      rw [hpc] at hmV hmP hmA hmR hmLC ⊢
      dsimp at hmV hmP hmA hmR hmLC ⊢
      apply simInv_mk
      · exact hinv.vSeq_even
      · exact hinv.pSeq_le_vSeq_add_two
      · intro o'; have := hinv.vSeq_le_two_step o'; omega
      · intro q
        by_cases hqp : q = p
        · subst hqp; rw [Function.update_self]; dsimp; omega
        · rw [Function.update_of_ne hqp]; exact hinv.aC_le_localC q
      · exact hinv.rC_le_localC
      · intro q; have := hinv.localC_le_step q; omega
      · exact hinv.pCp_le_localC
      · intro q
        by_cases hqp : q = p
        · subst hqp
          unfold pcInv
          dsimp; rw [Function.update_self, Function.update_self]; dsimp
          exact ⟨hlc, hci1, hseq5, heven5, rfl⟩
        · exact pcInv_mono (hinv.pc_ok q) (by simp [Function.update_of_ne hqp])
            rfl (by simp [Function.update_of_ne hqp]) (fun _ => rfl) hmV hmP hmLC hmA
    | casL12 cid o seq5 ci =>
      rw [hpc] at hpc_p
      rcases hpc_p with ⟨hlc, hci1, hseq5, heven5, hac⟩
      dsimp [stepCfgWith] at hmV hmP hmA hmR hmLC ⊢
      rw [hpc] at hmV hmP hmA hmR hmLC ⊢
      dsimp at hmV hmP hmA hmR hmLC ⊢
      apply simInv_mk
      · exact hinv.vSeq_even
      · exact hinv.pSeq_le_vSeq_add_two
      · intro o'; have := hinv.vSeq_le_two_step o'; omega
      · exact hinv.aC_le_localC
      · intro q
        by_cases hqp : q = p
        · subst hqp; rw [Function.update_self]; dsimp; omega
        · rw [Function.update_of_ne hqp]; exact hinv.rC_le_localC q
      · intro q; have := hinv.localC_le_step q; omega
      · exact hinv.pCp_le_localC
      · intro q
        by_cases hqp : q = p
        · subst hqp
          unfold pcInv
          dsimp; rw [Function.update_self, Function.update_self]; dsimp
          exact ⟨hlc, hci1, hseq5, heven5, hac, rfl⟩
        · exact pcInv_mono (hinv.pc_ok q) (by simp [Function.update_of_ne hqp])
            rfl rfl (fun _ => by simp [Function.update_of_ne hqp]) hmV hmP hmLC hmA
    | casL13 cid o seq5 ci =>
      rw [hpc] at hpc_p
      rcases hpc_p with ⟨hlc, hci1, hseq5, heven5, hac, hrc⟩
      dsimp [stepCfgWith] at hmV hmP hmA hmR hmLC ⊢
      rw [hpc] at hmV hmP hmA hmR hmLC ⊢
      dsimp at hmV hmP hmA hmR hmLC ⊢
      apply simInv_mk
      · exact hinv.vSeq_even
      · intro o'
        by_cases hoo : o' = o
        · subst hoo; rw [Function.update_self]; split_ifs <;> (try dsimp)
          · omega
          · exact hinv.pSeq_le_vSeq_add_two o'
        · rw [Function.update_of_ne hoo]; exact hinv.pSeq_le_vSeq_add_two o'
      · intro o'; have := hinv.vSeq_le_two_step o'; omega
      · exact hinv.aC_le_localC
      · exact hinv.rC_le_localC
      · intro q; have := hinv.localC_le_step q; omega
      · intro o'
        by_cases hoo : o' = o
        · subst hoo; rw [Function.update_self]; split_ifs <;> (try dsimp)
          · rw [← hlc]
          · exact hinv.pCp_le_localC o'
        · rw [Function.update_of_ne hoo]; exact hinv.pCp_le_localC o'
      · intro q
        by_cases hqp : q = p
        · subst hqp
          unfold pcInv
          dsimp; rw [Function.update_self]; try dsimp
          refine ⟨hlc, hci1, hseq5, heven5, hac, hrc, ?_⟩
          rw [Function.update_self]; split_ifs <;> (try dsimp) <;> omega
        · exact pcInv_mono (hinv.pc_ok q) (by simp [Function.update_of_ne hqp])
            rfl rfl (fun _ => rfl) hmV hmP hmLC hmA
    | casL14 cid o seq5 ci =>
      rw [hpc] at hpc_p
      rcases hpc_p with ⟨hlc, hci1, hseq5, heven5, hac, hrc, _⟩
      dsimp [stepCfgWith] at hmV hmP hmA hmR hmLC ⊢
      rw [hpc] at hmV hmP hmA hmR hmLC ⊢
      dsimp at hmV hmP hmA hmR hmLC ⊢
      apply simInv_mk
      · exact hinv.vSeq_even
      · intro o'
        by_cases hoo : o' = o
        · subst hoo; rw [Function.update_self]; split_ifs <;> (try dsimp)
          · omega
          · exact hinv.pSeq_le_vSeq_add_two o'
        · rw [Function.update_of_ne hoo]; exact hinv.pSeq_le_vSeq_add_two o'
      · intro o'; have := hinv.vSeq_le_two_step o'; omega
      · exact hinv.aC_le_localC
      · exact hinv.rC_le_localC
      · intro q; have := hinv.localC_le_step q; omega
      · intro o'
        by_cases hoo : o' = o
        · subst hoo; rw [Function.update_self]; split_ifs <;> (try dsimp)
          · exact hinv.pCp_le_localC o'
          · exact hinv.pCp_le_localC o'
        · rw [Function.update_of_ne hoo]; exact hinv.pCp_le_localC o'
      · intro q
        by_cases hqp : q = p
        · subst hqp
          unfold pcInv
          dsimp; rw [Function.update_self]; try dsimp
          refine ⟨hlc, hci1, hseq5, heven5, hac, hrc, ?_⟩
          rw [Function.update_self]; split_ifs <;> (try dsimp) <;> omega
        · exact pcInv_mono (hinv.pc_ok q) (by simp [Function.update_of_ne hqp])
            rfl rfl (fun _ => rfl) hmV hmP hmLC hmA
    | casL15 cid o seq5 ci =>
      rw [hpc] at hpc_p
      rcases hpc_p with ⟨hlc, hci1, hseq5, heven5, hac, hrc, hp2⟩
      dsimp [stepCfgWith] at hmV hmP hmA hmR hmLC ⊢
      rw [hpc] at hmV hmP hmA hmR hmLC ⊢
      dsimp at hmV hmP hmA hmR hmLC ⊢
      apply simInv_mk
      · exact hinv.vSeq_even
      · exact hinv.pSeq_le_vSeq_add_two
      · intro o'; have := hinv.vSeq_le_two_step o'; omega
      · exact hinv.aC_le_localC
      · exact hinv.rC_le_localC
      · intro q; have := hinv.localC_le_step q; omega
      · exact hinv.pCp_le_localC
      · intro q
        by_cases hqp : q = p
        · subst hqp
          unfold pcInv
          dsimp; rw [Function.update_self]; try dsimp
          exact ⟨hlc, hci1, hseq5, heven5, hac, hrc, hp2, le_rfl, hinv.pCp_le_localC o⟩
        · exact pcInv_mono (hinv.pc_ok q) (by simp [Function.update_of_ne hqp])
            rfl rfl (fun _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
            (fun _ => le_rfl)
    | casL16 cid o seq5 ci seq15 pid15 cp15 =>
      rw [hpc] at hpc_p
      rcases hpc_p with ⟨hlc, hci1, hseq5, heven5, hac, hrc, hle1, hle2, _⟩
      dsimp [stepCfgWith] at hmV hmP hmA hmR hmLC ⊢
      rw [hpc] at hmV hmP hmA hmR hmLC ⊢
      dsimp at hmV hmP hmA hmR hmLC ⊢
      apply simInv_mk
      · exact hinv.vSeq_even
      · exact hinv.pSeq_le_vSeq_add_two
      · intro o'; have := hinv.vSeq_le_two_step o'; omega
      · exact hinv.aC_le_localC
      · exact hinv.rC_le_localC
      · intro q; have := hinv.localC_le_step q; omega
      · exact hinv.pCp_le_localC
      · intro q
        by_cases hqp : q = p
        · subst hqp
          unfold pcInv
          dsimp; rw [Function.update_self]; try dsimp
          split_ifs with hguard
          · exact ⟨hlc, hci1, hseq5, heven5, hac, hrc, hle1, hle2,
              hguard.1, hguard.2, le_rfl, fun h => by rw [h]; exact hac⟩
          · exact ⟨hlc, hci1, hseq5, heven5, hac, hrc⟩
        · exact pcInv_mono (hinv.pc_ok q) (by simp [Function.update_of_ne hqp])
            rfl rfl (fun _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
            (fun _ => le_rfl)
    | casL18 cid o seq5 ci seq15 pid15 cp15 ca16 val16 =>
      rw [hpc] at hpc_p
      rcases hpc_p with ⟨hlc, hci1, hseq5, heven5, hac, hrc, hle1, hle2, hev15, _, hca, hca_eq⟩
      dsimp [stepCfgWith] at hmV hmP hmA hmR hmLC ⊢
      rw [hpc] at hmV hmP hmA hmR hmLC ⊢
      dsimp at hmV hmP hmA hmR hmLC ⊢
      apply simInv_mk
      · exact hinv.vSeq_even
      · exact hinv.pSeq_le_vSeq_add_two
      · intro o'; have := hinv.vSeq_le_two_step o'; omega
      · exact hinv.aC_le_localC
      · intro q
        by_cases hqp : q = pid15
        · rw [hqp, Function.update_self]
          have hca_le := le_trans hca (hinv.aC_le_localC pid15)
          have hrc_le := hinv.rC_le_localC pid15
          cases useStrict <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
            split_ifs <;> (try dsimp) <;> omega
        · rw [Function.update_of_ne hqp]; exact hinv.rC_le_localC q
      · intro q; have := hinv.localC_le_step q; omega
      · exact hinv.pCp_le_localC
      · intro q
        by_cases hqp : q = p
        · rw [hqp]
          unfold pcInv
          dsimp; rw [Function.update_self]; try dsimp
          refine ⟨hlc, hci1, hseq5, heven5, hac, ?_, hle1, hle2, hev15⟩
          by_cases hpq : pid15 = p
          · have hca_ci : ca16 = ci := hca_eq hpq
            rw [hpq, Function.update_self]
            cases useStrict <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
              split_ifs <;> (try dsimp) <;> omega
          · rw [Function.update_of_ne (Ne.symm hpq)]; exact hrc
        · refine pcInv_mono (hinv.pc_ok q) (by simp [Function.update_of_ne hqp])
            rfl rfl ?_ (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
            (fun _ => le_rfl)
          intro hreq
          dsimp
          by_cases hpq : q = pid15
          · rw [hpq, Function.update_self]
            have hreq' : (s.A pid15).c = (s.R pid15).c := by rw [← hpq]; exact hreq.symm
            have hca_r : ca16 ≤ (s.R pid15).c := hca.trans hreq'.le
            cases useStrict <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
              split_ifs <;> (try dsimp) <;> omega
          · rw [Function.update_of_ne hpq]
    | casL19 cid o seq5 ci seq15 val16 =>
      rw [hpc] at hpc_p
      rcases hpc_p with ⟨hlc, hci1, hseq5, heven5, hac, hrc, hle1, hle2, hev15⟩
      dsimp [stepCfgWith] at hmV hmP hmA hmR hmLC ⊢
      rw [hpc] at hmV hmP hmA hmR hmLC ⊢
      dsimp at hmV hmP hmA hmR hmLC ⊢
      apply simInv_mk
      · intro o'
        by_cases hoo : o' = o
        · subst hoo; rw [Function.update_self]; split_ifs <;> (try dsimp)
          · exact hev15
          · exact hinv.vSeq_even o'
        · rw [Function.update_of_ne hoo]; exact hinv.vSeq_even o'
      · intro o'
        by_cases hoo : o' = o
        · subst hoo; rw [Function.update_self]
          have := hinv.pSeq_le_vSeq_add_two o'
          split_ifs <;> (try dsimp) <;> omega
        · rw [Function.update_of_ne hoo]; exact hinv.pSeq_le_vSeq_add_two o'
      · intro o'
        by_cases hoo : o' = o
        · subst hoo; rw [Function.update_self]
          have h1 := hinv.pSeq_le_vSeq_add_two o'
          have h2 := hinv.vSeq_le_two_step o'
          split_ifs <;> (try dsimp) <;> omega
        · rw [Function.update_of_ne hoo]; have := hinv.vSeq_le_two_step o'; omega
      · exact hinv.aC_le_localC
      · exact hinv.rC_le_localC
      · intro q; have := hinv.localC_le_step q; omega
      · exact hinv.pCp_le_localC
      · intro q
        by_cases hqp : q = p
        · subst hqp
          unfold pcInv
          dsimp; rw [Function.update_self]; try dsimp
          refine ⟨hlc, hci1, ?_, heven5, hac, hrc⟩
          rw [Function.update_self]; split_ifs <;> (try dsimp) <;> omega
        · exact pcInv_mono (hinv.pc_ok q) (by simp [Function.update_of_ne hqp])
            rfl rfl (fun _ => rfl) hmV (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
    | casL20 cid o seq5 ci =>
      rw [hpc] at hpc_p
      dsimp [stepCfgWith] at hmV hmP hmA hmR hmLC ⊢
      rw [hpc] at hmV hmP hmA hmR hmLC ⊢
      dsimp at hmV hmP hmA hmR hmLC ⊢
      apply simInv_mk
      · exact hinv.vSeq_even
      · exact hinv.pSeq_le_vSeq_add_two
      · intro o'; have := hinv.vSeq_le_two_step o'; omega
      · exact hinv.aC_le_localC
      · exact hinv.rC_le_localC
      · intro q; have := hinv.localC_le_step q; omega
      · exact hinv.pCp_le_localC
      · intro q
        by_cases hqp : q = p
        · subst hqp; simp [pcInv, Function.update_self]
        · exact pcInv_mono (hinv.pc_ok q) (by simp [Function.update_of_ne hqp])
            rfl rfl (fun _ => rfl) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ => le_rfl)
            (fun _ => le_rfl)

/-- `SimInv` holds after executing any schedule `sched` from `initCfg`. -/
theorem simInv_exec {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val)
    (useStrict : Bool) (sched : List (SchedAct m n Val)) :
    SimInv (execCfgWith useStrict (initCfg hn initVal defaultVal) sched) := by
  have hgen : ∀ (s : CASSimState m n Val), SimInv s →
      SimInv (execCfgWith useStrict s sched) := by
    induction sched with
    | nil => intro s hs; exact hs
    | cons a rest ih =>
      intro s hs
      exact ih (stepCfgWith useStrict s a) (simInv_step useStrict hs a)
  exact hgen _ (simInv_init hn initVal defaultVal)

/-- Multi-step monotonicity of `V.seq`, `P.seq`, `A.c`, `R.c`, and `localC`. -/
theorem execCfgWith_mono {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (useStrict : Bool)
    (sched : List (SchedAct m n Val)) {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    let s₁ := execCfgWith useStrict (initCfg hn initVal defaultVal) (sched.take t₁)
    let s₂ := execCfgWith useStrict (initCfg hn initVal defaultVal) (sched.take t₂)
    (∀ o, (s₁.V o).seq ≤ (s₂.V o).seq) ∧
    (∀ o, (s₁.P o).seq ≤ (s₂.P o).seq) ∧
    (∀ q, (s₁.A q).c ≤ (s₂.A q).c) ∧
    (∀ q, (s₁.R q).c ≤ (s₂.R q).c) ∧
    (∀ q, s₁.localC q ≤ s₂.localC q) := by
  have hstep : ∀ (t : ℕ),
      let s := execCfgWith useStrict (initCfg hn initVal defaultVal) (sched.take t)
      let s' := execCfgWith useStrict (initCfg hn initVal defaultVal) (sched.take (t + 1))
      (∀ o, (s.V o).seq ≤ (s'.V o).seq) ∧
      (∀ o, (s.P o).seq ≤ (s'.P o).seq) ∧
      (∀ q, (s.A q).c ≤ (s'.A q).c) ∧
      (∀ q, (s.R q).c ≤ (s'.R q).c) ∧
      (∀ q, s.localC q ≤ s'.localC q) := by
    intro t
    by_cases ht : t < sched.length
    · have htake : sched.take (t + 1) = sched.take t ++ [sched[t]] :=
        List.take_succ_eq_append_getElem ht
      rw [htake, execCfgWith_append]
      exact stepCfgWith_reg_mono useStrict (simInv_exec hn initVal defaultVal useStrict _) _
    · have h1 : sched.take t = sched := List.take_of_length_le (by omega)
      have h2 : sched.take (t + 1) = sched := List.take_of_length_le (by omega)
      rw [h1, h2]
      exact ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl,
        fun _ => le_rfl, fun _ => le_rfl⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction k with
  | zero =>
    exact ⟨fun _ => le_rfl, fun _ => le_rfl, fun _ => le_rfl,
      fun _ => le_rfl, fun _ => le_rfl⟩
  | succ k ih =>
    have hprev := ih (Nat.le_add_right t₁ k)
    have hs := hstep (t₁ + k)
    refine ⟨fun o => le_trans (hprev.1 o) (hs.1 o),
      fun o => le_trans (hprev.2.1 o) (hs.2.1 o),
      fun q => le_trans (hprev.2.2.1 q) (hs.2.2.1 q),
      fun q => le_trans (hprev.2.2.2.1 q) (hs.2.2.2.1 q),
      fun q => le_trans (hprev.2.2.2.2 q) (hs.2.2.2.2 q)⟩

/-- **Lemma 2 (`V.seq` Always Even):** In any reachable state from `initCfg`, `V[o].seq` is even. -/
theorem lemma2_vSeq_even {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (useStrict : Bool)
    (sched : List (SchedAct m n Val)) (o : Fin m) :
    ((execCfgWith useStrict (initCfg hn initVal defaultVal) sched).V o).seq % 2 = 0 :=
  (simInv_exec hn initVal defaultVal useStrict sched).vSeq_even o

/-- **Repaired Global Invariant:** `P[o].seq ≤ V[o].seq + 2` holds at every step. -/
theorem pSeq_le_vSeq_add_two_exec {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (useStrict : Bool)
    (sched : List (SchedAct m n Val)) (o : Fin m) :
    ((execCfgWith useStrict (initCfg hn initVal defaultVal) sched).P o).seq ≤
      ((execCfgWith useStrict (initCfg hn initVal defaultVal) sched).V o).seq + 2 :=
  (simInv_exec hn initVal defaultVal useStrict sched).pSeq_le_vSeq_add_two o

/-- **Bit-Width Bounds (`O(log T + log n + W)`):** Every sequence and process-counter register
field after `T = sched.length` steps has pure-`ℕ` bit-width `O(log T + log n)`. -/
theorem bitWidth_bounds_exec {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (useStrict : Bool)
    (sched : List (SchedAct m n Val)) :
    let s := execCfgWith useStrict (initCfg hn initVal defaultVal) sched
    let T := sched.length
    (∀ o, (s.V o).seq ≤ 2 * T ∧ Nat.log 2 ((s.V o).seq + 1) ≤ Nat.log 2 (T + 1) + 1) ∧
    (∀ o, (s.P o).seq ≤ 2 * T + 2 ∧ Nat.log 2 ((s.P o).seq + 1) ≤ Nat.log 2 (T + 2) + 1) ∧
    (∀ o, (s.P o).cp ≤ T ∧ Nat.log 2 ((s.P o).cp + 1) ≤ Nat.log 2 (T + 1)) ∧
    (∀ p, (s.A p).c ≤ T ∧ (s.R p).c ≤ T ∧ Nat.log 2 ((s.A p).c + 1) ≤ Nat.log 2 (T + 1)) ∧
    (∀ o, Nat.log 2 ((s.P o).pid.val + 1) ≤ Nat.log 2 n) := by
  have hinv := simInv_exec hn initVal defaultVal useStrict sched
  have hsc : (execCfgWith useStrict (initCfg hn initVal defaultVal) sched).stepCount =
      sched.length := by simp [initCfg]
  have hlog2_mul : ∀ k : ℕ, 1 ≤ k → Nat.log 2 (2 * k) = Nat.log 2 k + 1 := by
    intro k hk
    rw [mul_comm, Nat.log_mul_base (by omega) (by omega)]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro o
    have hv := hinv.vSeq_le_two_step o
    rw [hsc] at hv
    have hlog :
        Nat.log 2 (((execCfgWith useStrict (initCfg hn initVal defaultVal) sched).V o).seq + 1) ≤
          Nat.log 2 (2 * (sched.length + 1)) := Nat.log_mono_right (by omega)
    rw [hlog2_mul _ (by omega)] at hlog
    exact ⟨hv, hlog⟩
  · intro o
    have hp := hinv.pSeq_le_vSeq_add_two o
    have hv := hinv.vSeq_le_two_step o
    rw [hsc] at hv
    have hlog :
        Nat.log 2 (((execCfgWith useStrict (initCfg hn initVal defaultVal) sched).P o).seq + 1) ≤
          Nat.log 2 (2 * (sched.length + 2)) := Nat.log_mono_right (by omega)
    rw [hlog2_mul _ (by omega)] at hlog
    exact ⟨by omega, hlog⟩
  · intro o
    have hcp := le_trans (hinv.pCp_le_localC o) (hinv.localC_le_step _)
    rw [hsc] at hcp
    exact ⟨hcp, Nat.log_mono_right (by omega)⟩
  · intro p
    have ha := le_trans (hinv.aC_le_localC p) (hinv.localC_le_step p)
    have hr := le_trans (hinv.rC_le_localC p) (hinv.localC_le_step p)
    rw [hsc] at ha hr
    exact ⟨ha, hr, Nat.log_mono_right (by omega)⟩
  · intro o
    exact Nat.log_mono_right ((execCfgWith useStrict (initCfg hn initVal defaultVal) sched).P o).pid.isLt

/-- **Lemma 3 (Single-Step `V[o].seq` Increase by `2`):** Whenever a step `act` strictly
increases `(s.V o).seq` under `SimInv s`, the step is an `.advance p` at `casL19` on object `o`,
the resulting `V[o].seq` equals `(s.V o).seq + 2`, and `seq15 = (s.V o).seq + 2`. -/
theorem lemma3_vSeq_step_by_two {m n : ℕ} {Val : Type} [DecidableEq Val]
    (useStrict : Bool) {s : CASSimState m n Val} (hinv : SimInv s)
    (act : SchedAct m n Val) {o : Fin m}
    (hlt : (s.V o).seq < ((stepCfgWith useStrict s act).V o).seq) :
    ∃ p cid seq5 ci val16,
      act = .advance p ∧
      s.pc p = .casL19 cid o seq5 ci ((s.V o).seq + 2) val16 ∧
      ((stepCfgWith useStrict s act).V o).seq = (s.V o).seq + 2 := by
  cases act with
  | invoke p o' op =>
    cases hpc : s.pc p <;> cases op <;> simp [stepCfgWith, hpc] at hlt
    · split_ifs at hlt <;> simp at hlt
  | advance p =>
    have hpc_p := hinv.pc_ok p
    unfold pcInv at hpc_p
    cases hpc : s.pc p with
    | idle | casL11 _ _ _ _ _ | casL12 _ _ _ _ | casL13 _ _ _ _ | casL14 _ _ _ _
    | casL15 _ _ _ _ | casL16 _ _ _ _ _ _ _ | casL18 _ _ _ _ _ _ _ _ _ | casL20 _ _ _ _ =>
      simp [stepCfgWith, hpc] at hlt
    | casL19 cid o' seq5 ci seq15 val16 =>
      rw [hpc] at hpc_p
      rcases hpc_p with ⟨_, _, _, _, _, _, _, hleP, hev15⟩
      dsimp [stepCfgWith] at hlt
      rw [hpc] at hlt
      dsimp at hlt
      by_cases hoo : o' = o
      · subst o'
        simp only [Function.update_self] at hlt
        split_ifs at hlt with hle
        · have hlt' : (s.V o).seq < seq15 := hlt
          have hleV : seq15 ≤ (s.V o).seq + 2 := le_trans hleP (hinv.pSeq_le_vSeq_add_two o)
          have hevV := hinv.vSeq_even o
          have hseq_eq : seq15 = (s.V o).seq + 2 := by omega
          subst seq15
          refine ⟨p, cid, seq5, ci, val16, rfl, hpc, ?_⟩
          simp [stepCfgWith, hpc, hle]
        · exact False.elim (lt_irrefl _ hlt)
      · simp [Function.update_of_ne (Ne.symm hoo)] at hlt

/-- **Lemma 4 (Existence & Uniqueness of First `V[o].seq = x` Write):** For every even `x`
with `2 ≤ x ≤ (execCfgWith useStrict (initCfg hn initVal defaultVal) sched).V o |>.seq`,
there exists a unique step `t < sched.length` where `V[o].seq` transitions from `x - 2` to `x`. -/
theorem lemma4_first_vSeq_write {m n : ℕ} (hn : 1 ≤ n) {Val : Type} [DecidableEq Val]
    (initVal : Fin m → Val) (defaultVal : Val) (useStrict : Bool)
    (sched : List (SchedAct m n Val)) (o : Fin m) {x : ℕ}
    (hx2 : 2 ≤ x) (hxeven : x % 2 = 0)
    (hxle : x ≤ ((execCfgWith useStrict (initCfg hn initVal defaultVal) sched).V o).seq) :
    ∃ t < sched.length,
      let sBefore := execCfgWith useStrict (initCfg hn initVal defaultVal) (sched.take t)
      let sAfter := execCfgWith useStrict (initCfg hn initVal defaultVal) (sched.take (t + 1))
      (sBefore.V o).seq = x - 2 ∧ (sAfter.V o).seq = x ∧
      (∀ t' < t,
        ((execCfgWith useStrict (initCfg hn initVal defaultVal) (sched.take (t' + 1))).V o).seq < x) := by
  classical
  let sAt : ℕ → CASSimState m n Val := fun k =>
    execCfgWith useStrict (initCfg hn initVal defaultVal) (sched.take k)
  let P : ℕ → Prop := fun k => x ≤ ((sAt k).V o).seq
  have hex : ∃ k, P k := ⟨sched.length, by simpa [P, sAt, List.take_length] using hxle⟩
  let k₀ := Nat.find hex
  have hk₀_le : k₀ ≤ sched.length := Nat.find_le (by simpa [P, sAt, List.take_length] using hxle)
  have hk₀_ge : x ≤ ((sAt k₀).V o).seq := Nat.find_spec hex
  have hk₀_pos : 1 ≤ k₀ := by
    by_contra h0
    have hz : k₀ = 0 := by omega
    rw [hz] at hk₀_ge
    simp [sAt, initCfg] at hk₀_ge
    omega
  let t := k₀ - 1
  have ht_lt : t < sched.length := by omega
  have ht_succ : t + 1 = k₀ := by omega
  have ht_lt_k0 : t < Nat.find hex := by change t < k₀; omega
  have hprev_lt : ((sAt t).V o).seq < x := Nat.lt_of_not_le (Nat.find_min hex ht_lt_k0)
  have htake : sched.take (t + 1) = sched.take t ++ [sched[t]] :=
    List.take_succ_eq_append_getElem ht_lt
  have hsAfter_eq : sAt (t + 1) = stepCfgWith useStrict (sAt t) (sched[t]) := by
    simp only [sAt, htake, execCfgWith_append, execCfgWith_cons, execCfgWith_nil]
  have hge_after : x ≤ ((sAt (t + 1)).V o).seq := by
    rw [ht_succ]; exact hk₀_ge
  have hlt_step : ((sAt t).V o).seq < ((stepCfgWith useStrict (sAt t) (sched[t])).V o).seq := by
    rw [← hsAfter_eq]; omega
  obtain ⟨_, _, _, _, _, _, _, hnew⟩ :=
    lemma3_vSeq_step_by_two useStrict (simInv_exec hn initVal defaultVal useStrict _) _ hlt_step
  have hnew' : ((sAt (t + 1)).V o).seq = ((sAt t).V o).seq + 2 := by
    rw [hsAfter_eq]; exact hnew
  have hev : ((sAt t).V o).seq % 2 = 0 :=
    (simInv_exec hn initVal defaultVal useStrict (sched.take t)).vSeq_even o
  have hprev_eq : ((sAt t).V o).seq = x - 2 := by omega
  have hafter_eq : ((sAt (t + 1)).V o).seq = x := by omega
  refine ⟨t, ht_lt, hprev_eq, hafter_eq, ?_⟩
  intro t' ht'
  have ht'1 : t' + 1 < Nat.find hex := by change t' + 1 < k₀; omega
  exact Nat.lt_of_not_le (Nat.find_min hex ht'1)

end GlobalInvariants

end PNP.KhanchandaniW19TwoElemCASCore
