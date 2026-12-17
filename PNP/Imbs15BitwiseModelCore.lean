/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Ovens23SwapModelCore

/-!
# Atomic Bitwise Shared-Memory Model & Critical Configuration Lemma (Imbs 2015 Core)

Wait-free asynchronous shared-memory model, atomic bitwise register specifications,
consensus solvability predicates, and an inline self-contained proof of Herlihy's
critical-configuration **Lemma 8** for:
- Damien Imbs, *"The Synchronization Power of Atomic Bitwise Operations"*,
  *19th International Conference on Principles of Distributed Systems (OPODIS 2015)*,
  LIPIcs Vol. 46, Art. 26, pp. 26:1–26:17, `doi:10.4230/LIPIcs.OPODIS.2015.26`.

## Contents

1. **Atomic Read/Write and Bitwise Register Specifications (`Section 1`):**
   - `RegOp`, `rwRegSpec`: atomic read/write registers returning `some old` on `.read` and
     `none` (`ok`) on `.write v`.
   - `PureBitOpKind`, `applyBit`, `applyBitVec`, `AndOrRegSpec`, `AndOrXorRegSpec`,
     `OrXorRegSpec`, `AndXorRegSpec`, and `PureBitOpSpec` over `Fin x → Bool`
     (`and`/`or`/`xor` return `none`, and only `read` observes the bit array).
   - `IsRWLikeSpec` and `BitwiseView` / `BitwiseSystem`: uniform interface characterizing
     arbitrary heterogeneous mixes of read/write registers and `x`-bit bitwise objects.
2. **Wait-Free Consensus Semantics (`Section 2`):**
   - `schedPrefix`, `InfinitelyOften`, infinite pigeonhole (`exists_infinitelyOften_of_pos`),
     `DetAlgo.Agreement`, `DetAlgo.WaitFree`, `DetAlgo.SolvesWaitFreeConsensus`,
     `DetAlgo.BoundedWaitFree`, and `trivialOneProcConsensus` (`x = 0` boundary support).
3. **Valency, Indistinguishability, and Inline `Lemma 8` (`Section 3`):**
   - `CanDecide`, `Multivalent`, `Univalent`, `init_multivalent`,
     `exists_critical_multivalent`, and `lemma8_critical_configuration`: every multivalent
     initial configuration of a wait-free consensus protocol over read/write registers and
     bitwise registers reaches a critical multivalent configuration `E` in which every process's
     next step forces a decision and modifies the same bitwise object `X`.
-/

set_option autoImplicit false

namespace PNP.Imbs15BitwiseModelCore

open PNP.Ovens23SwapModelCore

/-! ## Section 1: Atomic Read/Write and Bitwise Register Specifications -/

section BitwiseObjectSpecs

/-- Operations supported by an atomic read/write register over domain `V`. -/
inductive RegOp (V : Type) where
  | read : RegOp V
  | write (val : V) : RegOp V
  deriving DecidableEq, Repr

/-- Atomic read/write register specification over domain `V` with initial value `init`:
`read` returns `some cur` without modifying state; `write v` overwrites state to `v` and
returns `none` (`ok`). -/
def rwRegSpec (V : Type) (init : V) : ObjSpec where
  Dom := V
  init := init
  Op := RegOp V
  Resp := Option V
  spec := fun old op =>
    match op with
    | .read => (old, some old)
    | .write v => (v, none)

/-- Primitive bitwise modifier operation kind (`and`, `or`, or `xor`). -/
inductive PureBitOpKind where
  | and : PureBitOpKind
  | or : PureBitOpKind
  | xor : PureBitOpKind
  deriving DecidableEq, Repr

/-- Apply a single primitive bitwise modifier operation to one bit. -/
def applyBit : PureBitOpKind → Bool → Bool → Bool
  | .and, cur, mask => cur && mask
  | .or, cur, mask => cur || mask
  | .xor, cur, mask => Bool.xor cur mask

/-- Apply a primitive bitwise modifier operation pointwise across an `x`-bit array. -/
def applyBitVec {x : ℕ} (k : PureBitOpKind) (cur mask : Fin x → Bool) : Fin x → Bool :=
  fun y => applyBit k (cur y) (mask y)

/-- `applyBit .and` with mask bit `true` preserves the current bit. -/
@[simp]
theorem applyBit_and_true (c : Bool) : applyBit .and c true = c := by
  cases c <;> rfl

/-- `applyBit .and` with mask bit `false` forces the bit to `false`. -/
@[simp]
theorem applyBit_and_false (c : Bool) : applyBit .and c false = false := by
  cases c <;> rfl

/-- `applyBit .or` with mask bit `false` preserves the current bit. -/
@[simp]
theorem applyBit_or_false (c : Bool) : applyBit .or c false = c := by
  cases c <;> rfl

/-- `applyBit .or` with mask bit `true` forces the bit to `true`. -/
@[simp]
theorem applyBit_or_true (c : Bool) : applyBit .or c true = true := by
  cases c <;> rfl

/-- `applyBit .xor` with mask bit `false` preserves the current bit. -/
@[simp]
theorem applyBit_xor_false (c : Bool) : applyBit .xor c false = c := by
  cases c <;> rfl

/-- `applyBit .xor` with mask bit `true` flips the current bit. -/
@[simp]
theorem applyBit_xor_true (c : Bool) : applyBit .xor c true = !c := by
  cases c <;> rfl

/-- Any two applications of the same pure bitwise operation commute on every bit. -/
theorem applyBit_comm (k : PureBitOpKind) (d a b : Bool) :
    applyBit k (applyBit k d a) b = applyBit k (applyBit k d b) a := by
  cases k <;> cases d <;> cases a <;> cases b <;> rfl

/-- Any two applications of the same pure bitwise operation commute pointwise on `Fin x → Bool`. -/
theorem applyBitVec_comm {x : ℕ} (k : PureBitOpKind) (d a b : Fin x → Bool) :
    applyBitVec k (applyBitVec k d a) b = applyBitVec k (applyBitVec k d b) a := by
  funext y
  exact applyBit_comm k (d y) (a y) (b y)

/-- Operations supported by an `x`-bit shared `AND/OR` register. -/
inductive AndOrOp (x : ℕ) where
  | and (mask : Fin x → Bool) : AndOrOp x
  | or (mask : Fin x → Bool) : AndOrOp x
  | read : AndOrOp x

/-- Shared `x`-bit `AND/OR` register specification (`and` and `or` return `none`; `read`
returns `some state`). -/
def AndOrRegSpec (x : ℕ) (init : Fin x → Bool) : ObjSpec where
  Dom := Fin x → Bool
  init := init
  Op := AndOrOp x
  Resp := Option (Fin x → Bool)
  spec := fun old op =>
    match op with
    | .and mask => (applyBitVec .and old mask, none)
    | .or mask => (applyBitVec .or old mask, none)
    | .read => (old, some old)

/-- Operations supported by an `x`-bit shared `AND/OR/XOR` register. -/
inductive AndOrXorOp (x : ℕ) where
  | and (mask : Fin x → Bool) : AndOrXorOp x
  | or (mask : Fin x → Bool) : AndOrXorOp x
  | xor (mask : Fin x → Bool) : AndOrXorOp x
  | read : AndOrXorOp x

/-- Shared `x`-bit `AND/OR/XOR` register specification. -/
def AndOrXorRegSpec (x : ℕ) (init : Fin x → Bool) : ObjSpec where
  Dom := Fin x → Bool
  init := init
  Op := AndOrXorOp x
  Resp := Option (Fin x → Bool)
  spec := fun old op =>
    match op with
    | .and mask => (applyBitVec .and old mask, none)
    | .or mask => (applyBitVec .or old mask, none)
    | .xor mask => (applyBitVec .xor old mask, none)
    | .read => (old, some old)

/-- Operations supported by an `x`-bit shared `OR/XOR` register. -/
inductive OrXorOp (x : ℕ) where
  | or (mask : Fin x → Bool) : OrXorOp x
  | xor (mask : Fin x → Bool) : OrXorOp x
  | read : OrXorOp x

/-- Shared `x`-bit `OR/XOR` register specification. -/
def OrXorRegSpec (x : ℕ) (init : Fin x → Bool) : ObjSpec where
  Dom := Fin x → Bool
  init := init
  Op := OrXorOp x
  Resp := Option (Fin x → Bool)
  spec := fun old op =>
    match op with
    | .or mask => (applyBitVec .or old mask, none)
    | .xor mask => (applyBitVec .xor old mask, none)
    | .read => (old, some old)

/-- Operations supported by an `x`-bit shared `AND/XOR` register. -/
inductive AndXorOp (x : ℕ) where
  | and (mask : Fin x → Bool) : AndXorOp x
  | xor (mask : Fin x → Bool) : AndXorOp x
  | read : AndXorOp x

/-- Shared `x`-bit `AND/XOR` register specification. -/
def AndXorRegSpec (x : ℕ) (init : Fin x → Bool) : ObjSpec where
  Dom := Fin x → Bool
  init := init
  Op := AndXorOp x
  Resp := Option (Fin x → Bool)
  spec := fun old op =>
    match op with
    | .and mask => (applyBitVec .and old mask, none)
    | .xor mask => (applyBitVec .xor old mask, none)
    | .read => (old, some old)

/-- Operations supported by a pure single-operation `x`-bit register (`AND`, `OR`, or `XOR`
plus `read`). -/
inductive PureBitOp (x : ℕ) where
  | op (mask : Fin x → Bool) : PureBitOp x
  | read : PureBitOp x

/-- Shared `x`-bit pure bitwise register specification for modifier `kind`. -/
def PureBitOpSpec (kind : PureBitOpKind) (x : ℕ) (init : Fin x → Bool) : ObjSpec where
  Dom := Fin x → Bool
  init := init
  Op := PureBitOp x
  Resp := Option (Fin x → Bool)
  spec := fun old op =>
    match op with
    | .op mask => (applyBitVec kind old mask, none)
    | .read => (old, some old)

/-- Capability flags specifying which bitwise modifier operations a register family provides. -/
structure BitOpsAllowed where
  -- Whether `and` is supported.
  hasAnd : Bool
  -- Whether `or` is supported.
  hasOr : Bool
  -- Whether `xor` is supported.
  hasXor : Bool
  deriving DecidableEq, Repr

/-- Membership test for a primitive operation kind in a `BitOpsAllowed` capability record. -/
def BitOpsAllowed.allows (a : BitOpsAllowed) : PureBitOpKind → Bool
  | .and => a.hasAnd
  | .or => a.hasOr
  | .xor => a.hasXor

/-- Capability record for `AND/OR` registers. -/
def andOrAllowed : BitOpsAllowed := ⟨true, true, false⟩

/-- Capability record for `AND/OR/XOR` registers. -/
def andOrXorAllowed : BitOpsAllowed := ⟨true, true, true⟩

/-- Capability record for `OR/XOR` registers. -/
def orXorAllowed : BitOpsAllowed := ⟨false, true, true⟩

/-- Capability record for `AND/XOR` registers. -/
def andXorAllowed : BitOpsAllowed := ⟨true, false, true⟩

/-- Capability record for pure single-operation bitwise registers. -/
def pureAllowed : PureBitOpKind → BitOpsAllowed
  | .and => ⟨true, false, false⟩
  | .or => ⟨false, true, false⟩
  | .xor => ⟨false, false, true⟩

/-- Read/write-like object predicate: every operation is either state-preserving (`read`) or
state-independent overwriting with a state-independent response (`write`). -/
structure IsRWLikeSpec (S : ObjSpec) : Prop where
  -- Each operation either preserves every state or overwrites to a fixed `(w, r)` pair.
  classify : ∀ op : S.Op, (∀ d, (S.spec d op).1 = d) ∨ (∃ w r, ∀ d, S.spec d op = (w, r))

/-- Every `rwRegSpec V init` satisfies `IsRWLikeSpec`. -/
theorem rwRegSpec_isRWLikeSpec (V : Type) (init : V) : IsRWLikeSpec (rwRegSpec V init) where
  classify op := by
    cases op with
    | read => left; intro d; rfl
    | write v => right; exact ⟨v, none, fun _ => rfl⟩

/-- Classification of an operation on an `x`-bit bitwise register into either `read` or a
primitive bitwise modifier `bitOp kind mask`. -/
inductive BitwiseAction (x : ℕ) where
  | read : BitwiseAction x
  | bitOp (kind : PureBitOpKind) (mask : Fin x → Bool) : BitwiseAction x

/-- Witness interface certifying that an `ObjSpec` behaves as an `x`-bit bitwise register with
permitted operations `allowed`. -/
structure BitwiseView (allowed : BitOpsAllowed) (x : ℕ) (S : ObjSpec) where
  -- Bijection between the object domain and `x`-bit arrays `Fin x → Bool`.
  domEquiv : S.Dom ≃ (Fin x → Bool)
  -- Classification of every operation as `read` or `bitOp kind mask`.
  opKind : S.Op → BitwiseAction x
  -- Every modifier operation is enabled by `allowed`.
  opAllowed : ∀ op, match opKind op with | .read => True | .bitOp k _ => allowed.allows k = true
  -- Read operations leave the state unchanged.
  spec_read : ∀ op d, opKind op = .read → (S.spec d op).1 = d
  -- Modifier operations return a state-independent response and update bits pointwise.
  spec_bitOp : ∀ op k mask, opKind op = .bitOp k mask →
    ∃ r : S.Resp, ∀ d, (S.spec d op).2 = r ∧
      domEquiv (S.spec d op).1 = applyBitVec k (domEquiv d) mask

/-- Canonical `BitwiseView` for `AndOrRegSpec x init`. -/
def andOrRegSpecView (x : ℕ) (init : Fin x → Bool) :
    BitwiseView andOrAllowed x (AndOrRegSpec x init) where
  domEquiv := Equiv.refl _
  opKind
    | .and m => .bitOp .and m
    | .or m => .bitOp .or m
    | .read => .read
  opAllowed op := by cases op <;> trivial
  spec_read op d h := by cases op with | read => rfl | _ => cases h
  spec_bitOp op k mask h := by
    cases op with
    | and m => cases h; exact ⟨none, fun _ => ⟨rfl, rfl⟩⟩
    | or m => cases h; exact ⟨none, fun _ => ⟨rfl, rfl⟩⟩
    | read => cases h

/-- Canonical `BitwiseView` for `AndOrXorRegSpec x init`. -/
def andOrXorRegSpecView (x : ℕ) (init : Fin x → Bool) :
    BitwiseView andOrXorAllowed x (AndOrXorRegSpec x init) where
  domEquiv := Equiv.refl _
  opKind
    | .and m => .bitOp .and m
    | .or m => .bitOp .or m
    | .xor m => .bitOp .xor m
    | .read => .read
  opAllowed op := by cases op <;> trivial
  spec_read op d h := by cases op with | read => rfl | _ => cases h
  spec_bitOp op k mask h := by
    cases op with
    | and m => cases h; exact ⟨none, fun _ => ⟨rfl, rfl⟩⟩
    | or m => cases h; exact ⟨none, fun _ => ⟨rfl, rfl⟩⟩
    | xor m => cases h; exact ⟨none, fun _ => ⟨rfl, rfl⟩⟩
    | read => cases h

/-- Canonical `BitwiseView` for `OrXorRegSpec x init`. -/
def orXorRegSpecView (x : ℕ) (init : Fin x → Bool) :
    BitwiseView orXorAllowed x (OrXorRegSpec x init) where
  domEquiv := Equiv.refl _
  opKind
    | .or m => .bitOp .or m
    | .xor m => .bitOp .xor m
    | .read => .read
  opAllowed op := by cases op <;> trivial
  spec_read op d h := by cases op with | read => rfl | _ => cases h
  spec_bitOp op k mask h := by
    cases op with
    | or m => cases h; exact ⟨none, fun _ => ⟨rfl, rfl⟩⟩
    | xor m => cases h; exact ⟨none, fun _ => ⟨rfl, rfl⟩⟩
    | read => cases h

/-- Canonical `BitwiseView` for `AndXorRegSpec x init`. -/
def andXorRegSpecView (x : ℕ) (init : Fin x → Bool) :
    BitwiseView andXorAllowed x (AndXorRegSpec x init) where
  domEquiv := Equiv.refl _
  opKind
    | .and m => .bitOp .and m
    | .xor m => .bitOp .xor m
    | .read => .read
  opAllowed op := by cases op <;> trivial
  spec_read op d h := by cases op with | read => rfl | _ => cases h
  spec_bitOp op k mask h := by
    cases op with
    | and m => cases h; exact ⟨none, fun _ => ⟨rfl, rfl⟩⟩
    | xor m => cases h; exact ⟨none, fun _ => ⟨rfl, rfl⟩⟩
    | read => cases h

/-- Canonical `BitwiseView` for `PureBitOpSpec kind x init`. -/
def pureBitOpSpecView (kind : PureBitOpKind) (x : ℕ) (init : Fin x → Bool) :
    BitwiseView (pureAllowed kind) x (PureBitOpSpec kind x init) where
  domEquiv := Equiv.refl _
  opKind
    | .op m => .bitOp kind m
    | .read => .read
  opAllowed op := by cases op with | op _ => cases kind <;> rfl | read => trivial
  spec_read op d h := by cases op with | read => rfl | _ => cases h
  spec_bitOp op k mask h := by
    cases op with
    | op m => cases h; exact ⟨none, fun _ => ⟨rfl, rfl⟩⟩
    | read => cases h

/-- A shared-memory system of `numObj` objects where every object is either an atomic read/write
register (`IsRWLikeSpec`) or an `x`-bit bitwise register with capabilities `allowed`. -/
def BitwiseSystem (allowed : BitOpsAllowed) (x : ℕ) {numObj : ℕ}
    (obj : Fin numObj → ObjSpec) : Prop :=
  ∀ o : Fin numObj, IsRWLikeSpec (obj o) ∨ Nonempty (BitwiseView allowed x (obj o))

end BitwiseObjectSpecs

/-! ## Section 2: Asynchronous Wait-Free Consensus Semantics -/

section WaitFreeConsensus

/-- Finite prefix of length `t` of an infinite process schedule `sched : ℕ → Fin n`. -/
def schedPrefix {n : ℕ} (sched : ℕ → Fin n) (t : ℕ) : List (Fin n) :=
  List.ofFn (fun i : Fin t => sched i.val)

/-- Length of `schedPrefix sched t` equals `t`. -/
@[simp]
theorem schedPrefix_length {n : ℕ} (sched : ℕ → Fin n) (t : ℕ) :
    (schedPrefix sched t).length = t := by
  simp [schedPrefix]

/-- Empty prefix of an infinite schedule. -/
@[simp]
theorem schedPrefix_zero {n : ℕ} (sched : ℕ → Fin n) :
    schedPrefix sched 0 = [] := by
  simp [schedPrefix]

/-- Advancing an infinite-schedule prefix by one step appends `sched t`. -/
theorem schedPrefix_succ {n : ℕ} (sched : ℕ → Fin n) (t : ℕ) :
    schedPrefix sched (t + 1) = schedPrefix sched t ++ [sched t] := by
  apply List.ext_getElem
  · simp [schedPrefix]
  · intro i h1 _
    simp only [schedPrefix, List.length_ofFn] at h1
    by_cases hit : i < t
    · rw [List.getElem_append_left (by simpa [schedPrefix] using hit)]
      simp only [schedPrefix, List.getElem_ofFn]
    · have hieq : i = t := by omega
      subst hieq
      rw [List.getElem_append_right (by simp [schedPrefix])]
      simp only [schedPrefix, List.length_ofFn, Nat.sub_self, List.getElem_cons_zero,
        List.getElem_ofFn]

/-- Process `p` takes infinitely many steps in the infinite schedule `sched`. -/
def InfinitelyOften {n : ℕ} (sched : ℕ → Fin n) (p : Fin n) : Prop :=
  ∀ k : ℕ, ∃ m : ℕ, k ≤ m ∧ sched m = p

/-- Infinite pigeonhole principle on `Fin n` (`1 ≤ n`): every infinite schedule assigns
infinitely many steps to at least one process `p : Fin n`. -/
theorem exists_infinitelyOften_of_pos {n : ℕ} (_hn : 1 ≤ n) (sched : ℕ → Fin n) :
    ∃ p : Fin n, InfinitelyOften sched p := by
  by_contra hnone
  have hbound : ∀ p : Fin n, ∃ k : ℕ, ∀ m : ℕ, k ≤ m → sched m ≠ p := by
    intro p
    have hnot : ¬ InfinitelyOften sched p := fun hp => hnone ⟨p, hp⟩
    unfold InfinitelyOften at hnot
    push Not at hnot
    exact hnot
  choose B hB using hbound
  let M : ℕ := (Finset.univ : Finset (Fin n)).sup B
  have hM : B (sched M) ≤ M := Finset.le_sup (f := B) (Finset.mem_univ (sched M))
  exact hB (sched M) M hM rfl

/-- In any infinite schedule where `p` appears infinitely often, `p` appears at least `b` times
in some finite prefix `schedPrefix sched t`. -/
theorem exists_prefix_count_ge {n : ℕ} (sched : ℕ → Fin n) {p : Fin n}
    (hinf : InfinitelyOften sched p) (b : ℕ) :
    ∃ t : ℕ, b ≤ (schedPrefix sched t).count p := by
  induction b with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ b ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨m, htm, hmp⟩ := hinf t
    refine ⟨m + 1, ?_⟩
    rw [schedPrefix_succ, List.count_append, List.count_singleton, hmp]
    have hpre : (schedPrefix sched t).count p ≤ (schedPrefix sched m).count p := by
      have hsplit : schedPrefix sched m =
          schedPrefix sched t ++ List.ofFn (fun i : Fin (m - t) => sched (t + i.val)) := by
        apply List.ext_getElem
        · simp [schedPrefix]; omega
        · intro i h1 h2
          simp only [schedPrefix, List.length_ofFn] at h1
          by_cases hit : i < t
          · rw [List.getElem_append_left (by simpa [schedPrefix] using hit)]
            simp [schedPrefix]
          · rw [List.getElem_append_right (by simpa [schedPrefix] using Nat.le_of_not_lt hit)]
            simp only [schedPrefix, List.length_ofFn, List.getElem_ofFn]
            congr 1
            omega
      rw [hsplit, List.count_append]
      exact Nat.le_add_right _ _
    simp only [beq_self_eq_true, ↓reduceIte]
    omega

/-- Agreement for an arbitrary-value consensus protocol `A`: no two processes ever decide
different values in any reachable configuration. -/
def AlgoAgreement {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {Val : Type}
    (A : DetAlgo n numObj obj Val Val) : Prop :=
  ∀ C : DetConfig A, A.Reachable C → ∀ (p q : Fin n) (u v : Val),
    A.decided (C.procState p) = some u → A.decided (C.procState q) = some v → u = v

/-- Wait-free termination for a deterministic algorithm `A`: in every infinite schedule in which
process `p` takes infinitely many steps, `p` decides in some finite prefix. -/
def AlgoWaitFree {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : DetAlgo n numObj obj InVal OutVal) : Prop :=
  ∀ (inp : Fin n → InVal) (sched : ℕ → Fin n) (p : Fin n),
    InfinitelyOften sched p →
    ∃ t : ℕ, (A.decided ((A.exec (A.initConfig inp) (schedPrefix sched t)).procState p)).isSome

/-- Full correctness of a wait-free deterministic consensus protocol over value domain `Val`. -/
structure SolvesWaitFreeConsensus {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {Val : Type} (A : DetAlgo n numObj obj Val Val) : Prop where
  -- Every decided value is the input of some process.
  validity : A.Validity
  -- All deciding processes agree on the same value.
  agreement : AlgoAgreement A
  -- Every correct process decides.
  waitFree : AlgoWaitFree A

/-- A uniform step bound `B` on each process's own steps implies `AlgoWaitFree`. -/
theorem waitFree_of_bounded {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {InVal OutVal : Type} (A : DetAlgo n numObj obj InVal OutVal) (B : ℕ)
    (hbnd : ∀ (inp : Fin n → InVal) (α : List (Fin n)) (p : Fin n),
      B ≤ α.count p → (A.decided ((A.exec (A.initConfig inp) α).procState p)).isSome) :
    AlgoWaitFree A := by
  intro inp sched p hinf
  obtain ⟨t, ht⟩ := exists_prefix_count_ge sched hinf B
  exact ⟨t, hbnd inp (schedPrefix sched t) p ht⟩

/-- Wait-free termination implies `ObstructionFree`: from every reachable configuration `C`,
every process `p` decides in finitely many solo steps. -/
theorem SolvesWaitFreeConsensus.toObstructionFree {n numObj : ℕ}
    {obj : Fin numObj → ObjSpec} {Val : Type} {A : DetAlgo n numObj obj Val Val}
    (hsol : SolvesWaitFreeConsensus A) : A.ObstructionFree := by
  intro C hC p
  rcases hC with ⟨inp, α, rfl⟩
  let sched : ℕ → Fin n := fun i => if h : i < α.length then α[i]'h else p
  have hinf : InfinitelyOften sched p := by
    intro k
    refine ⟨max k α.length, le_max_left _ _, ?_⟩
    have hge : ¬ (max k α.length < α.length) := Nat.not_lt.2 (le_max_right _ _)
    simp [sched, hge]
  obtain ⟨t, ht⟩ := hsol.waitFree inp sched p hinf
  have hpre_split : ∀ m, α.length ≤ m →
      schedPrefix sched m = α ++ List.replicate (m - α.length) p := by
    intro m hm
    apply List.ext_getElem
    · simp [schedPrefix]; omega
    · intro i h1 h2
      simp only [schedPrefix, List.length_ofFn] at h1
      by_cases hi : i < α.length
      · rw [List.getElem_append_left hi]
        simp [schedPrefix, sched, hi]
      · rw [List.getElem_append_right (Nat.le_of_not_lt hi)]
        simp [schedPrefix, sched, hi]
  let m := max t α.length
  have htm : t ≤ m := le_max_left _ _
  have hmα : α.length ≤ m := le_max_right _ _
  have hprefix_sub : schedPrefix sched m =
      schedPrefix sched t ++ List.ofFn (fun i : Fin (m - t) => sched (t + i.val)) := by
    apply List.ext_getElem
    · simp [schedPrefix]; omega
    · intro i h1 h2
      simp only [schedPrefix, List.length_ofFn] at h1
      by_cases hit : i < t
      · rw [List.getElem_append_left (by simpa [schedPrefix] using hit)]
        simp [schedPrefix]
      · rw [List.getElem_append_right (by simpa [schedPrefix] using Nat.le_of_not_lt hit)]
        simp only [schedPrefix, List.length_ofFn, List.getElem_ofFn]
        congr 1
        omega
  refine ⟨m - α.length, ?_⟩
  rw [← A.exec_append (A.initConfig inp) α (List.replicate (m - α.length) p),
    ← hpre_split m hmα, hprefix_sub, A.exec_append]
  cases hdec : A.decided ((A.exec (A.initConfig inp) (schedPrefix sched t)).procState p) with
  | none => simp [hdec] at ht
  | some v =>
    rw [A.exec_decided_mono _ _ hdec]
    rfl

/-- Trivial wait-free consensus protocol for `n = 1` process over any object array `obj`:
process `0` decides its own input in one local step without touching any shared object. -/
def trivialOneProcConsensus (numObj : ℕ) (obj : Fin numObj → ObjSpec) (Val : Type) :
    DetAlgo 1 numObj obj Val Val where
  State := Val × Bool
  initState := fun _ v => (v, false)
  decided := fun s => if s.2 then some s.1 else none
  nextAct := fun _ _ => none
  stepLocal := fun _ s => (s.1, true)
  stepObj := fun _ s _ _ => s
  stepLocal_decided_mono := fun _ s v h => by
    cases hb : s.2
    · simp [hb] at h
    · simp [hb] at h ⊢; exact h
  stepObj_decided_mono := fun _ s _ _ v h => h

/-- `trivialOneProcConsensus` solves wait-free consensus for `1` process over any `obj`. -/
theorem trivialOneProcConsensus_solves (numObj : ℕ) (obj : Fin numObj → ObjSpec) (Val : Type) :
    SolvesWaitFreeConsensus (trivialOneProcConsensus numObj obj Val) where
  validity := fun inp α p v hdec => by
    have hp0 : p = 0 := Subsingleton.elim p 0
    subst hp0
    have hfst : ∀ (β : List (Fin 1)) (C : DetConfig (trivialOneProcConsensus numObj obj Val)),
        (((trivialOneProcConsensus numObj obj Val).exec C β).procState 0).1 = (C.procState 0).1 := by
      intro β
      induction β with
      | nil => intro C; rfl
      | cons q β ih =>
        intro C
        have hq0 : q = 0 := Subsingleton.elim q 0
        subst hq0
        rw [DetAlgo.exec_cons, ih]
        unfold DetAlgo.step trivialOneProcConsensus
        cases hb : (C.procState 0).2 <;> simp [hb]
    have hst1 := hfst α ((trivialOneProcConsensus numObj obj Val).initConfig inp)
    have hinit0 : (((trivialOneProcConsensus numObj obj Val).initConfig inp).procState 0).1 =
        inp 0 := rfl
    rw [hinit0] at hst1
    have hdec' : (if (((trivialOneProcConsensus numObj obj Val).exec
        ((trivialOneProcConsensus numObj obj Val).initConfig inp) α).procState 0).2 then
        some (((trivialOneProcConsensus numObj obj Val).exec
          ((trivialOneProcConsensus numObj obj Val).initConfig inp) α).procState 0).1 else none) =
        some v := hdec
    rw [hst1] at hdec'
    split_ifs at hdec'
    exact ⟨0, Option.some.inj hdec'⟩
  agreement := fun C hC p q u v hp hq => by
    have hpq : p = q := Subsingleton.elim p q
    subst hpq
    rw [hp] at hq
    exact Option.some.inj hq
  waitFree := by
    apply waitFree_of_bounded (B := 1)
    intro inp α p hcnt
    have hst : (α.length ≥ 1) := by
      have : α.count p ≤ α.length := List.count_le_length
      omega
    have hne : α ≠ [] := by
      intro hemp; subst hemp; simp at hst
    cases α with
    | nil => exact absurd rfl hne
    | cons q β =>
      have hp0 : p = 0 := Subsingleton.elim p 0
      have hq0 : q = 0 := Subsingleton.elim q 0
      subst hp0 hq0
      have hdec1 : (trivialOneProcConsensus numObj obj Val).decided
          (((trivialOneProcConsensus numObj obj Val).step
            ((trivialOneProcConsensus numObj obj Val).initConfig inp) 0).procState 0) =
          some (inp 0) := by
        unfold DetAlgo.step trivialOneProcConsensus DetAlgo.initConfig
        simp [Function.update]
      rw [DetAlgo.exec_cons,
        (trivialOneProcConsensus numObj obj Val).exec_decided_mono _ β hdec1]
      rfl

/-- `n`-process wait-free consensus over `Val` is solvable using read/write registers and
`x`-bit bitwise registers with capabilities `allowed`. -/
def BitwiseConsensusSolvable (allowed : BitOpsAllowed) (x n : ℕ) (Val : Type) : Prop :=
  ∃ (numObj : ℕ) (obj : Fin numObj → ObjSpec),
    BitwiseSystem allowed x obj ∧ ∃ A : DetAlgo n numObj obj Val Val, SolvesWaitFreeConsensus A

/-- Consensus for `1` process is always solvable for any bitwise capability `allowed` and width `x`. -/
theorem bitwiseConsensusSolvable_one (allowed : BitOpsAllowed) (x : ℕ) (Val : Type) :
    BitwiseConsensusSolvable allowed x 1 Val :=
  ⟨0, Fin.elim0, fun o => o.elim0, trivialOneProcConsensus 0 Fin.elim0 Val,
    trivialOneProcConsensus_solves 0 Fin.elim0 Val⟩

/-- Exact consensus number predicate `HasConsensusNumber allowed x c`: for every value domain `Val`,
`x`-bit `allowed` registers plus read/write registers solve wait-free consensus for all
`1 ≤ n ≤ c` and cannot solve it for any `n > c` whenever `Val` has at least two elements. -/
def HasConsensusNumber (allowed : BitOpsAllowed) (x c : ℕ) : Prop :=
  (∀ (Val : Type) {n : ℕ}, 1 ≤ n → n ≤ c → BitwiseConsensusSolvable allowed x n Val) ∧
  (∀ (Val : Type) {n : ℕ}, c < n → (∃ v₀ v₁ : Val, v₀ ≠ v₁) →
    ¬ BitwiseConsensusSolvable allowed x n Val)

end WaitFreeConsensus

/-! ## Section 3: Valency, Indistinguishability, and Inline `Lemma 8` -/

section CriticalConfiguration

/-- Value `v` can be decided by some process in a finite extension from configuration `C`. -/
def CanDecide {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : DetAlgo n numObj obj InVal OutVal) (C : DetConfig A) (v : OutVal) : Prop :=
  ∃ (α : List (Fin n)) (p : Fin n), A.decided ((A.exec C α).procState p) = some v

/-- Configuration `C` is multivalent if at least two distinct values can be decided from `C`. -/
def Multivalent {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : DetAlgo n numObj obj InVal OutVal) (C : DetConfig A) : Prop :=
  ∃ u v : OutVal, u ≠ v ∧ CanDecide A C u ∧ CanDecide A C v

/-- Configuration `C` is `v`-univalent if `v` can be decided from `C` and no distinct value can. -/
def Univalent {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : DetAlgo n numObj obj InVal OutVal) (C : DetConfig A) (v : OutVal) : Prop :=
  CanDecide A C v ∧ ∀ w : OutVal, CanDecide A C w → w = v

/-- Reachability of configuration `D` from configuration `C` via a finite schedule. -/
def ReachableFrom {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : DetAlgo n numObj obj InVal OutVal) (C D : DetConfig A) : Prop :=
  ∃ α : List (Fin n), A.exec C α = D

/-- Every configuration reachable from a reachable configuration is reachable. -/
theorem ReachableFrom.reachable {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    {A : DetAlgo n numObj obj InVal OutVal} {C D : DetConfig A}
    (hC : A.Reachable C) (hCD : ReachableFrom A C D) : A.Reachable D := by
  rcases hCD with ⟨α, rfl⟩
  exact A.reachable_exec hC α

/-- If process `p` has already decided `v` in reachable `C`, then `C` is `v`-univalent and not
multivalent. -/
theorem univalent_of_decided {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {Val : Type}
    {A : DetAlgo n numObj obj Val Val} (hsol : SolvesWaitFreeConsensus A)
    {C : DetConfig A} (hC : A.Reachable C) {p : Fin n} {v : Val}
    (hdec : A.decided (C.procState p) = some v) :
    Univalent A C v ∧ ¬ Multivalent A C := by
  have hcan : CanDecide A C v := ⟨[], p, hdec⟩
  have huniq : ∀ w : Val, CanDecide A C w → w = v := by
    rintro w ⟨α, q, hq⟩
    have hp' : A.decided ((A.exec C α).procState p) = some v := A.exec_decided_mono C α hdec
    exact hsol.agreement (A.exec C α) (A.reachable_exec hC α) q p w v hq hp'
  refine ⟨⟨hcan, huniq⟩, ?_⟩
  rintro ⟨u, w, hne, hu, hw⟩
  exact hne ((huniq u hu).trans (huniq w hw).symm)

/-- In any reachable non-multivalent configuration (`1 ≤ n`), some unique value `v` is forced. -/
theorem exists_univalent_of_not_multivalent {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {Val : Type} {A : DetAlgo n numObj obj Val Val}
    (hn : 1 ≤ n) (hsol : SolvesWaitFreeConsensus A)
    {C : DetConfig A} (hC : A.Reachable C) (hnot : ¬ Multivalent A C) :
    ∃ v : Val, Univalent A C v := by
  let p0 : Fin n := ⟨0, hn⟩
  obtain ⟨t, ht⟩ := hsol.toObstructionFree C hC p0
  cases hdec : A.decided ((A.exec C (List.replicate t p0)).procState p0) with
  | none => simp [hdec] at ht
  | some v =>
    have hcan : CanDecide A C v := ⟨List.replicate t p0, p0, hdec⟩
    refine ⟨v, hcan, ?_⟩
    intro w hw
    by_contra hne
    exact hnot ⟨w, v, hne, hw, hcan⟩

/-- Any initial configuration where processes `0` and `1` propose distinct values is multivalent. -/
theorem init_multivalent {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {Val : Type}
    {A : DetAlgo n numObj obj Val Val} (hn : 2 ≤ n) (hsol : SolvesWaitFreeConsensus A)
    (inp : Fin n → Val) (hne : inp ⟨0, by omega⟩ ≠ inp ⟨1, by omega⟩) :
    Multivalent A (A.initConfig inp) := by
  let p0 : Fin n := ⟨0, by omega⟩
  let p1 : Fin n := ⟨1, by omega⟩
  have hdec_solo : ∀ p : Fin n, CanDecide A (A.initConfig inp) (inp p) := by
    intro p
    let inp' : Fin n → Val := fun _ => inp p
    obtain ⟨t, ht⟩ := hsol.toObstructionFree (A.initConfig inp') (A.reachable_init inp') p
    cases hdec : A.decided
        ((A.exec (A.initConfig inp') (List.replicate t p)).procState p) with
    | none => simp [hdec] at ht
    | some v =>
      obtain ⟨q, hq⟩ := hsol.validity inp' (List.replicate t p) p v hdec
      have hv : v = inp p := hq.symm
      subst hv
      have hind := A.exec_indist_all_obj (A.initConfig inp') (A.initConfig inp)
        (List.replicate t p) (P := fun r => r = p)
        (fun r hr => by subst hr; rfl) rfl (fun r hr => List.eq_of_mem_replicate hr)
      refine ⟨List.replicate t p, p, ?_⟩
      rw [← hind.1 p rfl]
      exact hdec
  exact ⟨inp p0, inp p1, hne, hdec_solo p0, hdec_solo p1⟩

/-- Every reachable multivalent configuration `C` has a reachable multivalent extension `E` such
that the next step of every process renders the configuration non-multivalent (univalent). -/
theorem exists_critical_multivalent {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {Val : Type}
    {A : DetAlgo n numObj obj Val Val} (hn : 1 ≤ n) (hsol : SolvesWaitFreeConsensus A)
    {C : DetConfig A} (hC : A.Reachable C) (hbiv : Multivalent A C) :
    ∃ E : DetConfig A, ReachableFrom A C E ∧ Multivalent A E ∧
      ∀ p : Fin n, ¬ Multivalent A (A.step E p) := by
  by_contra hnone
  have hstep : ∀ D : DetConfig A, ReachableFrom A C D → Multivalent A D →
      ∃ p : Fin n, Multivalent A (A.step D p) := by
    intro D hCD hDbiv
    by_contra hno
    push Not at hno
    exact hnone ⟨D, hCD, hDbiv, hno⟩
  let nextRec : {D : DetConfig A // ReachableFrom A C D ∧ Multivalent A D} →
      Σ p : Fin n, {D' : DetConfig A // ReachableFrom A C D' ∧ Multivalent A D'} :=
    fun cur =>
      let p := Classical.choose (hstep cur.1 cur.2.1 cur.2.2)
      have hp := Classical.choose_spec (hstep cur.1 cur.2.1 cur.2.2)
      have hCD' : ReachableFrom A C (A.step cur.1 p) := by
        rcases cur.2.1 with ⟨α, hα⟩
        exact ⟨α ++ [p], by rw [A.exec_append, hα]; rfl⟩
      ⟨p, ⟨A.step cur.1 p, hCD', hp⟩⟩
  let seq : ℕ → {D : DetConfig A // ReachableFrom A C D ∧ Multivalent A D} :=
    Nat.rec ⟨C, ⟨[], rfl⟩, hbiv⟩ (fun _ cur => (nextRec cur).2)
  let sched : ℕ → Fin n := fun t => (nextRec (seq t)).1
  have hseq_eq : ∀ t : ℕ, (seq t).1 = A.exec C (schedPrefix sched t) := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      rw [schedPrefix_succ, A.exec_append, ← ih]
      rfl
  obtain ⟨p, hinf⟩ := exists_infinitelyOften_of_pos hn sched
  rcases hC with ⟨inp, α, rfl⟩
  let sched' : ℕ → Fin n := fun i => if h : i < α.length then α[i]'h else sched (i - α.length)
  have hinf' : InfinitelyOften sched' p := by
    intro k
    obtain ⟨m, hm, hmp⟩ := hinf k
    refine ⟨α.length + m, by omega, ?_⟩
    have hge : ¬ (α.length + m < α.length) := by omega
    simpa [sched', hge] using hmp
  obtain ⟨t, ht⟩ := hsol.waitFree inp sched' p hinf'
  let m := max t α.length
  have htm : t ≤ m := le_max_left _ _
  have hprefix_sub : schedPrefix sched' m =
      schedPrefix sched' t ++ List.ofFn (fun i : Fin (m - t) => sched' (t + i.val)) := by
    apply List.ext_getElem
    · simp [schedPrefix]; omega
    · intro i h1 h2
      simp only [schedPrefix, List.length_ofFn] at h1
      by_cases hit : i < t
      · rw [List.getElem_append_left (by simpa [schedPrefix] using hit)]
        simp [schedPrefix]
      · rw [List.getElem_append_right (by simpa [schedPrefix] using Nat.le_of_not_lt hit)]
        simp only [schedPrefix, List.length_ofFn, List.getElem_ofFn]
        congr 1
        omega
  have hm_split : schedPrefix sched' m = α ++ schedPrefix sched (m - α.length) := by
    apply List.ext_getElem
    · simp [schedPrefix]; omega
    · intro i h1 h2
      simp only [schedPrefix, List.length_ofFn] at h1
      by_cases hi : i < α.length
      · rw [List.getElem_append_left hi]
        simp [schedPrefix, sched', hi]
      · rw [List.getElem_append_right (Nat.le_of_not_lt hi)]
        simp [schedPrefix, sched', hi]
  have hdec_m : (A.decided ((A.exec (A.exec (A.initConfig inp) α)
      (schedPrefix sched (m - α.length))).procState p)).isSome = true := by
    rw [← A.exec_append, ← hm_split, hprefix_sub, A.exec_append]
    cases hdec : A.decided ((A.exec (A.initConfig inp) (schedPrefix sched' t)).procState p) with
    | none => simp [hdec] at ht
    | some v => rw [A.exec_decided_mono _ _ hdec]; rfl
  cases hdec : A.decided ((seq (m - α.length)).1.procState p) with
  | none =>
    rw [hseq_eq (m - α.length)] at hdec
    simp [hdec] at hdec_m
  | some v =>
    have hreach_m : A.Reachable (seq (m - α.length)).1 :=
      (seq (m - α.length)).2.1.reachable ⟨inp, α, rfl⟩
    exact (univalent_of_decided hsol hreach_m hdec).2 (seq (m - α.length)).2.2

/-- In a critical multivalent configuration `E`, not all one-step extensions can force the same
decision value: there exist two processes forcing distinct values. -/
theorem exists_ne_forcedVal_of_critical {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {Val : Type}
    {A : DetAlgo n numObj obj Val Val} (hn : 1 ≤ n) (hsol : SolvesWaitFreeConsensus A)
    {E : DetConfig A} (hE : A.Reachable E) (hbiv : Multivalent A E)
    (hcrit : ∀ p : Fin n, ¬ Multivalent A (A.step E p)) :
    ∃ (valOf : Fin n → Val),
      (∀ p : Fin n, Univalent A (A.step E p) (valOf p)) ∧
      (∃ p₀ p₁ : Fin n, valOf p₀ ≠ valOf p₁) := by
  have huni : ∀ p : Fin n, ∃ v : Val, Univalent A (A.step E p) v := fun p =>
    exists_univalent_of_not_multivalent hn hsol (A.reachable_exec hE [p]) (hcrit p)
  choose valOf hvalOf using huni
  refine ⟨valOf, hvalOf, ?_⟩
  by_contra hsame
  push Not at hsame
  let p0 : Fin n := ⟨0, hn⟩
  let v0 : Val := valOf p0
  have hsame' : ∀ p : Fin n, valOf p = v0 := fun p => hsame p p0
  rcases hbiv with ⟨u, w, hne, ⟨αu, qu, hqu⟩, ⟨αw, qw, hqw⟩⟩
  have hEq : ∀ (α : List (Fin n)) (q : Fin n) (z : Val),
      A.decided ((A.exec E α).procState q) = some z → z = v0 := by
    intro α q z hzq
    cases α with
    | nil =>
      have hnot := (univalent_of_decided hsol hE hzq).2
      exact absurd ⟨u, w, hne, ⟨αu, qu, hqu⟩, ⟨αw, qw, hqw⟩⟩ hnot
    | cons p β =>
      have hcan : CanDecide A (A.step E p) z := ⟨β, q, hzq⟩
      rw [(hvalOf p).2 z hcan, hsame' p]
  exact hne ((hEq αu qu u hqu).trans (hEq αw qw w hqw).symm)

/-- In any configuration `E`, if process `p`'s step leaves all shared object values unchanged
(in particular if `p` is already decided, takes a local step, or executes a non-modifying operation),
then `A.step E p` and `E` are indistinguishable to every process `q ≠ p`. -/
private theorem forcedVal_eq_of_nonmodifying_step {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {Val : Type} {A : DetAlgo n numObj obj Val Val} (hsol : SolvesWaitFreeConsensus A)
    {E : DetConfig A} (hE : A.Reachable E)
    {valOf : Fin n → Val} (hvalOf : ∀ r : Fin n, Univalent A (A.step E r) (valOf r))
    {p q : Fin n} (hpq : q ≠ p) (hobj : (A.step E p).objVal = E.objVal) :
    valOf p = valOf q := by
  obtain ⟨t, ht⟩ := hsol.toObstructionFree (A.step E q) (A.reachable_exec hE [q]) q
  cases hdec : A.decided ((A.exec (A.step E q) (List.replicate t q)).procState q) with
  | none => simp [hdec] at ht
  | some vq =>
    have hvq : vq = valOf q := (hvalOf q).2 vq ⟨List.replicate t q, q, hdec⟩
    rw [hvq] at hdec
    have hP : ∀ r : Fin n, r = q → (A.step E p).procState r = E.procState r := by
      intro r hr
      subst hr
      exact A.step_procState_ne E p hpq
    have hind := A.exec_indist_all_obj (A.step E p) E (q :: List.replicate t q)
      hP hobj (by simp; exact fun r hr => List.eq_of_mem_replicate hr)
    have hcan_p : CanDecide A (A.step E p) (valOf q) := by
      refine ⟨q :: List.replicate t q, q, ?_⟩
      rw [hind.1 q rfl]
      exact hdec
    exact ((hvalOf p).2 (valOf q) hcan_p).symm

/-- Shared object update of a step poised on `(o, op)` at the target object `o`. -/
private theorem step_objVal_self_of_act {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {InVal OutVal : Type} {A : DetAlgo n numObj obj InVal OutVal}
    {C : DetConfig A} {p : Fin n} {o : Fin numObj} {op : (obj o).Op}
    (hdec : A.decided (C.procState p) = none)
    (hact : A.nextAct p (C.procState p) = some ⟨o, op⟩) :
    (A.step C p).objVal o = ((obj o).spec (C.objVal o) op).1 := by
  unfold DetAlgo.step
  rw [hdec, hact]
  simp

/-- Shared object preservation of a step poised on `(o, op)` at any distinct object `o' ≠ o`. -/
private theorem step_objVal_ne_of_act {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {InVal OutVal : Type} {A : DetAlgo n numObj obj InVal OutVal}
    {C : DetConfig A} {p : Fin n} {o o' : Fin numObj} {op : (obj o).Op}
    (hdec : A.decided (C.procState p) = none)
    (hact : A.nextAct p (C.procState p) = some ⟨o, op⟩) (hne : o' ≠ o) :
    (A.step C p).objVal o' = C.objVal o' := by
  unfold DetAlgo.step
  rw [hdec, hact]
  simp [hne]

/-- Local state update of a step poised on `(o, op)`. -/
private theorem step_procState_self_of_act {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {InVal OutVal : Type} {A : DetAlgo n numObj obj InVal OutVal}
    {C : DetConfig A} {p : Fin n} {o : Fin numObj} {op : (obj o).Op}
    (hdec : A.decided (C.procState p) = none)
    (hact : A.nextAct p (C.procState p) = some ⟨o, op⟩) :
    (A.step C p).procState p =
      A.stepObj p (C.procState p) o ((obj o).spec (C.objVal o) op).2 := by
  unfold DetAlgo.step
  rw [hdec, hact]
  simp [Function.update]

/-- **Inline `0`-BB Herlihy Critical-Configuration Lemma (Imbs 2015 Lemma 8):**
Starting from any reachable multivalent configuration `C` of a wait-free consensus protocol over
read/write-like registers (`IsRWLikeSpec`) and `x`-bit bitwise registers (`BitwiseSystem`),
there exists a reachable multivalent critical extension `E` such that:
1. every process `p`'s next step forces a decision `valOf p` (with at least two distinct forced
   values `valOf p₀ ≠ valOf p₁`),
2. all processes are undecided in `E` and poised on the exact same shared object `X`,
3. every process's next step modifies the state of `X`, and
4. `X` is a bitwise register (not a read/write-like register). -/
theorem lemma8_critical_configuration {n numObj x : ℕ} {obj : Fin numObj → ObjSpec} {Val : Type}
    {allowed : BitOpsAllowed} {A : DetAlgo n numObj obj Val Val} (hn : 2 ≤ n)
    (hsol : SolvesWaitFreeConsensus A) (hsys : BitwiseSystem allowed x obj)
    {C : DetConfig A} (hC : A.Reachable C) (hbiv : Multivalent A C) :
    ∃ (E : DetConfig A) (X : Fin numObj) (_ : BitwiseView allowed x (obj X))
      (valOf : Fin n → Val),
      ReachableFrom A C E ∧
      Multivalent A E ∧
      (∀ p : Fin n, Univalent A (A.step E p) (valOf p)) ∧
      (∃ p₀ p₁ : Fin n, valOf p₀ ≠ valOf p₁) ∧
      (∀ p : Fin n, ∃ op : (obj X).Op,
        A.decided (E.procState p) = none ∧
        A.nextAct p (E.procState p) = some ⟨X, op⟩ ∧
        (A.step E p).objVal X ≠ E.objVal X) := by
  obtain ⟨E, hCE, hEbiv, hcrit⟩ := exists_critical_multivalent (by omega) hsol hC hbiv
  have hE : A.Reachable E := hCE.reachable hC
  obtain ⟨valOf, hvalOf, p₀, p₁, hdiff⟩ :=
    exists_ne_forcedVal_of_critical (by omega) hsol hE hEbiv hcrit
  have hpoised : ∀ p : Fin n, ∃ (o : Fin numObj) (op : (obj o).Op),
      A.decided (E.procState p) = none ∧
      A.nextAct p (E.procState p) = some ⟨o, op⟩ ∧
      (A.step E p).objVal o ≠ E.objVal o := by
    intro p
    have hexq : ∃ q : Fin n, valOf p ≠ valOf q := by
      by_cases h0 : valOf p = valOf p₀
      · exact ⟨p₁, h0 ▸ hdiff⟩
      · exact ⟨p₀, h0⟩
    obtain ⟨q, hpq_val⟩ := hexq
    have hqp : q ≠ p := fun h => hpq_val (congrArg valOf h.symm)
    cases hdec : A.decided (E.procState p) with
    | some _ =>
      have hobj : (A.step E p).objVal = E.objVal := by
        unfold DetAlgo.step; rw [hdec]
      exact absurd (forcedVal_eq_of_nonmodifying_step hsol hE hvalOf hqp hobj) hpq_val
    | none =>
      cases hact : A.nextAct p (E.procState p) with
      | none =>
        have hobj : (A.step E p).objVal = E.objVal := by
          unfold DetAlgo.step; rw [hdec, hact]
        exact absurd (forcedVal_eq_of_nonmodifying_step hsol hE hvalOf hqp hobj) hpq_val
      | some act =>
        rcases act with ⟨o, op⟩
        by_cases hmod : (A.step E p).objVal o = E.objVal o
        · have hobj : (A.step E p).objVal = E.objVal := by
            funext o'
            by_cases heq : o' = o
            · subst heq; exact hmod
            · exact step_objVal_ne_of_act hdec hact heq
          exact absurd (forcedVal_eq_of_nonmodifying_step hsol hE hvalOf hqp hobj) hpq_val
        · exact ⟨o, op, rfl, rfl, hmod⟩
  choose objOf opOf hpoisedSpec using hpoised
  have hsame_obj_ne : ∀ p q : Fin n, valOf p ≠ valOf q → objOf p = objOf q := by
    intro p q hval_ne
    by_contra hobj_ne
    obtain ⟨hdecp, hactp, _⟩ := hpoisedSpec p
    obtain ⟨hdecq, hactq, _⟩ := hpoisedSpec q
    have hne_pq : p ≠ q := fun h => hval_ne (congrArg valOf h)
    have hp_st_q : (A.step E p).procState q = E.procState q :=
      A.step_procState_ne E p (Ne.symm hne_pq)
    have hq_st_p : (A.step E q).procState p = E.procState p :=
      A.step_procState_ne E q hne_pq
    have hp_obj_q : (A.step E p).objVal (objOf q) = E.objVal (objOf q) :=
      step_objVal_ne_of_act hdecp hactp (Ne.symm hobj_ne)
    have hq_obj_p : (A.step E q).objVal (objOf p) = E.objVal (objOf p) :=
      step_objVal_ne_of_act hdecq hactq hobj_ne
    have hpq_eq : (A.step (A.step E p) q) = (A.step (A.step E q) p) := by
      have hp_st_q : (A.step E p).procState q = E.procState q :=
        A.step_procState_ne E p (Ne.symm hne_pq)
      have hq_st_p : (A.step E q).procState p = E.procState p :=
        A.step_procState_ne E q hne_pq
      have hdecp' : A.decided ((A.step E q).procState p) = none := by rw [hq_st_p]; exact hdecp
      have hactp' : A.nextAct p ((A.step E q).procState p) = some ⟨objOf p, opOf p⟩ := by
        rw [hq_st_p]; exact hactp
      have hdecq' : A.decided ((A.step E p).procState q) = none := by rw [hp_st_q]; exact hdecq
      have hactq' : A.nextAct q ((A.step E p).procState q) = some ⟨objOf q, opOf q⟩ := by
        rw [hp_st_q]; exact hactq
      apply DetConfig.ext
      · funext o
        by_cases hop : o = objOf p
        · subst hop
          rw [step_objVal_ne_of_act hdecq' hactq' hobj_ne,
            step_objVal_self_of_act hdecp' hactp',
            step_objVal_self_of_act hdecp hactp, hq_obj_p]
        · by_cases hoq : o = objOf q
          · subst hoq
            rw [step_objVal_self_of_act hdecq' hactq',
              step_objVal_ne_of_act hdecp' hactp' (Ne.symm hobj_ne),
              step_objVal_self_of_act hdecq hactq, hp_obj_q]
          · rw [step_objVal_ne_of_act hdecq' hactq' hoq,
              step_objVal_ne_of_act hdecp hactp hop,
              step_objVal_ne_of_act hdecp' hactp' hop,
              step_objVal_ne_of_act hdecq hactq hoq]
      · funext r
        by_cases hrp : r = p
        · subst hrp
          rw [A.step_procState_ne (A.step E r) q hne_pq,
            step_procState_self_of_act hdecp' hactp',
            step_procState_self_of_act hdecp hactp, hq_st_p, hq_obj_p]
        · by_cases hrq : r = q
          · subst hrq
            rw [step_procState_self_of_act hdecq' hactq',
              A.step_procState_ne (A.step E r) p (Ne.symm hne_pq),
              step_procState_self_of_act hdecq hactq, hp_st_q, hp_obj_q]
          · rw [A.step_procState_ne _ q hrq, A.step_procState_ne _ p hrp,
              A.step_procState_ne _ p hrp, A.step_procState_ne _ q hrq]
    obtain ⟨t, ht⟩ := hsol.toObstructionFree (A.step (A.step E p) q)
      (A.reachable_exec hE [p, q]) p
    cases hdec : A.decided
        ((A.exec (A.step (A.step E p) q) (List.replicate t p)).procState p) with
    | none => simp [hdec] at ht
    | some vp =>
      have hcan_p : CanDecide A (A.step E p) vp := ⟨q :: List.replicate t p, p, hdec⟩
      have hcan_q : CanDecide A (A.step E q) vp :=
        ⟨p :: List.replicate t p, p, by rw [DetAlgo.exec_cons, ← hpq_eq]; exact hdec⟩
      exact hval_ne (((hvalOf p).2 vp hcan_p).symm.trans ((hvalOf q).2 vp hcan_q))
  let X : Fin numObj := objOf p₀
  have hsame_obj : ∀ p : Fin n, objOf p = X := by
    intro p
    by_cases hp0 : valOf p = valOf p₀
    · exact (hsame_obj_ne p p₁ (hp0 ▸ hdiff)).trans (hsame_obj_ne p₀ p₁ hdiff).symm
    · exact hsame_obj_ne p p₀ hp0
  have hX_spec : ∀ p : Fin n, ∃ op : (obj X).Op,
      A.decided (E.procState p) = none ∧
      A.nextAct p (E.procState p) = some ⟨X, op⟩ ∧
      (A.step E p).objVal X ≠ E.objVal X := by
    intro p
    have hXp : objOf p = X := hsame_obj p
    obtain ⟨hdec, hact, hmod⟩ := hpoisedSpec p
    rw [← hXp]
    exact ⟨opOf p, hdec, hact, hmod⟩
  have hnot_rw : ¬ IsRWLikeSpec (obj X) := by
    intro hrw
    obtain ⟨op0, hdecp0, hactp0, hmodp0⟩ := hX_spec p₀
    obtain ⟨op1, hdecp1, hactp1, hmodp1⟩ := hX_spec p₁
    have hp01 : p₀ ≠ p₁ := fun h => hdiff (congrArg valOf h)
    have hop0_over : ∃ w₀ r₀, ∀ d, (obj X).spec d op0 = (w₀, r₀) := by
      rcases hrw.classify op0 with hpres | hover
      · exfalso
        apply hmodp0
        rw [step_objVal_self_of_act hdecp0 hactp0, hpres]
      · exact hover
    have hop1_over : ∃ w₁ r₁, ∀ d, (obj X).spec d op1 = (w₁, r₁) := by
      rcases hrw.classify op1 with hpres | hover
      · exfalso
        apply hmodp1
        rw [step_objVal_self_of_act hdecp1 hactp1, hpres]
      · exact hover
    rcases hop0_over with ⟨w₀, r₀, hw₀⟩
    rcases hop1_over with ⟨w₁, r₁, hw₁⟩
    have hp0_st_p1 : (A.step E p₀).procState p₁ = E.procState p₁ :=
      A.step_procState_ne E p₀ (Ne.symm hp01)
    have hdec1' : A.decided ((A.step E p₀).procState p₁) = none := by rw [hp0_st_p1]; exact hdecp1
    have hact1' : A.nextAct p₁ ((A.step E p₀).procState p₁) = some ⟨X, op1⟩ := by
      rw [hp0_st_p1]; exact hactp1
    have hobj_eq : (A.step (A.step E p₀) p₁).objVal = (A.step E p₁).objVal := by
      funext o
      by_cases ho : o = X
      · subst ho
        rw [step_objVal_self_of_act hdec1' hact1',
          step_objVal_self_of_act hdecp1 hactp1,
          congrArg Prod.fst (hw₁ _), congrArg Prod.fst (hw₁ _)]
      · rw [step_objVal_ne_of_act hdec1' hact1' ho,
          step_objVal_ne_of_act hdecp0 hactp0 ho,
          step_objVal_ne_of_act hdecp1 hactp1 ho]
    have hp1_st : (A.step (A.step E p₀) p₁).procState p₁ = (A.step E p₁).procState p₁ := by
      rw [step_procState_self_of_act hdec1' hact1',
        step_procState_self_of_act hdecp1 hactp1, hp0_st_p1,
        congrArg Prod.snd (hw₁ _), congrArg Prod.snd (hw₁ _)]
    obtain ⟨t, ht⟩ := hsol.toObstructionFree (A.step E p₁) (A.reachable_exec hE [p₁]) p₁
    cases hdec : A.decided ((A.exec (A.step E p₁) (List.replicate t p₁)).procState p₁) with
    | none => simp [hdec] at ht
    | some v1 =>
      have hv1 : v1 = valOf p₁ := (hvalOf p₁).2 v1 ⟨List.replicate t p₁, p₁, hdec⟩
      have hind := A.exec_indist_all_obj (A.step (A.step E p₀) p₁) (A.step E p₁)
        (List.replicate t p₁) (P := fun r => r = p₁)
        (fun r hr => by subst hr; exact hp1_st) hobj_eq (fun r hr => List.eq_of_mem_replicate hr)
      have hcan0 : CanDecide A (A.step E p₀) v1 := by
        refine ⟨p₁ :: List.replicate t p₁, p₁, ?_⟩
        rw [DetAlgo.exec_cons, hind.1 p₁ rfl]
        exact hdec
      exact hdiff (((hvalOf p₀).2 v1 hcan0).symm.trans hv1)
  have hview : Nonempty (BitwiseView allowed x (obj X)) := by
    rcases hsys X with hrw | hbv
    · exact absurd hrw hnot_rw
    · exact hbv
  obtain ⟨V⟩ := hview
  exact ⟨E, X, V, valOf, hCE, hEbiv, hvalOf, ⟨p₀, p₁, hdiff⟩, hX_spec⟩

end CriticalConfiguration

end PNP.Imbs15BitwiseModelCore
