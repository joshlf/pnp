/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import PNP.BenBaruchHR20RecoverableModelCore
import PNP.BenBaruchHR20DetectableRWTheorem
import PNP.IRT22AnonElectionModelCore
import PNP.ChenWei16RegisterModelCore
import PNP.AspnesHT18AbortableLockCore

/-!
# Wait-Free Bounded-Space Detectable RW and CAS Algorithms (BBHR 2020, Sections 3–4.1)

Unified interface re-exporting Algorithm 1 (`PNP.BenBaruchHR20DetectableRWTheorem`) and
formalizing Algorithm 2 (`alg2DetectableCAS`, wait-freedom bound `8`, durable linearizability and
detectability `Lemma 2`, `Fintype.card Shared = Fintype.card Val * 2 ^ N`, and `[BBHR20-E2]`
`alg2Published` `Cas(0, 0)` counterexample):
- Ohad Ben-Baruch, Danny Hendler, and Matan Rusanovsky,
  *"Upper and Lower Bounds on the Space Complexity of Detectable Objects"*,
  `arXiv:2002.11378v1` (Feb 2020) / *PODC 2020* (`https://doi.org/10.1145/3382734.3405725`).
-/

set_option autoImplicit false

namespace PNP.BenBaruchHR20BoundedDetectableAlgsTheorem

open PNP.BenBaruchHR20RecoverableModelCore
open PNP.BenBaruchHR20DetectableRWTheorem
open PNP.IRT22AnonElectionModelCore
open PNP.ChenWei16RegisterModelCore
open PNP.AspnesHT18AbortableLockCore

export PNP.BenBaruchHR20DetectableRWTheorem (Alg1Shared Alg1Priv Alg1Local Alg1PC Alg1Phase
  alg1OpStep alg1OpInitPC alg1RecStep liftAlg1Action alg1With alg1DetectableRW Alg1Obj
  alg1ObjEquiv instFintypeAlg1Obj fintype_card_alg1Obj alg1SharedEquiv instFintypeAlg1Shared
  fintype_card_alg1Shared alg1ClassifyShared alg1_allocateOnUseSpace_le alg1Published
  alg1AThenRBody alg1AThenR bug_BBHR20_P2_2_alg1Published_solo_n1
  bug_BBHR20_E1_alg1Published_not_dlin bug_BBHR20_P2_1_alg1AThenR_not_dlin
  alg1StatusRank alg1_boundedWaitFree alg1_dlin_and_detectable)

/-! ## Section 2: Algorithm 2 — Wait-Free Bounded-Space Detectable CAS Object -/

section Algorithm2

/-- Shared CAS word for Algorithm 2: `(val, vec)` storing the object value and one toggle bit
per process (`[BBHR20-E2]`: `O(log |Val| + N)` bits). -/
structure Alg2Shared (N : ℕ) (Val : Type) where
  val : Val
  vec : Fin N → Bool

/-- Per-process private NVM state for Algorithm 2: `rd` (toggled bit), checkpoint `cp`, and
`result`. -/
structure Alg2Priv (Val : Type) where
  rd : Bool
  cp : ℕ
  result : Option (CASObjResp Val)

/-- Process-local state for Algorithm 2 (`rval`, `cval`, `cvec`, `flipBit`, `cres`). -/
structure Alg2Local (N : ℕ) (Val : Type) where
  rval : Val
  cval : Val
  cvec : Fin N → Bool
  flipBit : Bool
  cres : Bool

/-- Program counter for normal and recovery executions of Algorithm 2. -/
inductive Alg2PC
  | rReadC | rSetRes | rRet | rrCheckRes
  | cReadC | cFlipBit | cPersistToggle | cSetCP1 | cExecCAS | cSetRes | cRet
  | crCheckRes | crCheckCP | crReadC | crSetResTrue | crRetOk | crRetFail
  deriving DecidableEq

/-- Execution phase of Algorithm 2 (`opEntry`, `recEntry`, or inner `body` PC). -/
inductive Alg2Phase
  | opEntry | recEntry | body (pc : Alg2PC)
  deriving DecidableEq

/-- Entry PC for normal-mode operations of Algorithm 2. -/
def alg2OpInitPC {Val : Type} : CASObjOp Val → Alg2PC
  | .read => .rReadC | .cas _ _ => .cReadC

/-- Normal-mode transition function of Algorithm 2 (`skipNoOp = true` enables `[BBHR20-E2]`
fast-path returning `true` when `old = new` matches `val`, without toggling `vec[p]`). -/
def alg2OpStep (skipNoOp : Bool) {N : ℕ} {Val : Type} [DecidableEq Val] (p : Fin N)
    (op : CASObjOp Val) (_ : Unit) (pc : Alg2PC) (_loc : Alg2Local N Val) :
    StepAction (Alg2Shared N Val) (Alg2Priv Val) (Alg2Local N Val) Alg2PC (CASObjResp Val) :=
  match op, pc with
  | .read, .rReadC => .shared fun sh l => (sh, { l with rval := sh.val }, .rSetRes)
  | .read, .rSetRes => .priv fun pv l => ({ pv with result := some (.readVal l.rval) }, l, .rRet)
  | .read, .rRet => .ret fun l => .readVal l.rval
  | .cas old new, .cReadC => .shared fun sh l =>
      if sh.val ≠ old then (sh, { l with cres := false }, .cSetRes)
      else if skipNoOp && (old == new) then (sh, { l with cres := true }, .cSetRes)
      else (sh, { l with cval := sh.val, cvec := sh.vec }, .cFlipBit)
  | .cas _ _, .cFlipBit => .localStep fun l => ({ l with flipBit := !l.cvec p }, .cPersistToggle)
  | .cas _ _, .cPersistToggle => .priv fun pv l => ({ pv with rd := l.flipBit }, l, .cSetCP1)
  | .cas _ _, .cSetCP1 => .priv fun pv l => ({ pv with cp := 1 }, l, .cExecCAS)
  | .cas _ new, .cExecCAS => .shared fun sh l =>
      if sh.val = l.cval ∧ (List.finRange N).all (fun i => sh.vec i == l.cvec i) = true then
        ({ val := new, vec := fun i => if i = p then l.flipBit else l.cvec i },
         { l with cres := true }, .cSetRes)
      else (sh, { l with cres := false }, .cSetRes)
  | .cas _ _, .cSetRes => .priv fun pv l => ({ pv with result := some (.casRes l.cres) }, l, .cRet)
  | .cas _ _, .cRet => .ret fun l => .casRes l.cres
  | _, _ => .ret fun l => .casRes l.cres

/-- Recovery-mode transition function of Algorithm 2. -/
def alg2RecStep {N : ℕ} {Val : Type} (p : Fin N) (op : CASObjOp Val) (_ : Unit) (pc : Alg2PC)
    (_loc : Alg2Local N Val) : StepAction (Alg2Shared N Val) (Alg2Priv Val) (Alg2Local N Val)
      Alg2PC (RecOutcome (CASObjResp Val)) :=
  match op, pc with
  | .read, .rrCheckRes => .priv fun pv l => match pv.result with
      | some (.readVal v) => (pv, { l with rval := v }, .rRet) | _ => (pv, l, .rReadC)
  | .read, .rReadC => .shared fun sh l => (sh, { l with rval := sh.val }, .rSetRes)
  | .read, .rSetRes => .priv fun pv l => ({ pv with result := some (.readVal l.rval) }, l, .rRet)
  | .read, .rRet => .ret fun l => .ok (.readVal l.rval)
  | .cas _ _, .crCheckRes => .priv fun pv l => match pv.result with
      | some (.casRes b) => (pv, { l with cres := b }, .crRetOk)
      | _ => (pv, { l with flipBit := pv.rd }, .crCheckCP)
  | .cas _ _, .crCheckCP => .priv fun pv l =>
      if pv.cp == 0 then (pv, l, .crRetFail) else (pv, l, .crReadC)
  | .cas _ _, .crReadC => .shared fun sh l =>
      if sh.vec p != l.flipBit then (sh, l, .crRetFail) else (sh, l, .crSetResTrue)
  | .cas _ _, .crSetResTrue =>
      .priv fun pv l => ({ pv with result := some (.casRes true) }, { l with cres := true }, .crRetOk)
  | .cas _ _, .crRetOk => .ret fun l => .ok (.casRes l.cres)
  | .cas _ _, .crRetFail => .ret fun _ => .fail
  | _, _ => .ret fun _ => .fail

/-- Lift an inner `Alg2PC` step action into `Alg2Phase`. -/
def liftAlg2Action {Shared Priv Local RespOut : Type} :
    StepAction Shared Priv Local Alg2PC RespOut → StepAction Shared Priv Local Alg2Phase RespOut
  | .shared fn => .shared fun sh l => let r := fn sh l; (r.1, r.2.1, .body r.2.2)
  | .priv fn => .priv fun pv l => let r := fn pv l; (r.1, r.2.1, .body r.2.2)
  | .localStep fn => .localStep fun l => let r := fn l; (r.1, .body r.2)
  | .ret res => .ret res

/-- Parameterized constructor for Algorithm 2 variants (`skipNoOp = true` repaired vs `false`
published). -/
def alg2With (skipNoOp : Bool) (N : ℕ) (Val : Type) [DecidableEq Val] (vInit : Val) :
    RecImpl N (casAbsObj Val vInit) where
  Shared := Alg2Shared N Val
  PrivNVM := Alg2Priv Val
  Local := Alg2Local N Val
  PC := Alg2Phase
  Arg := Unit
  initShared := { val := vInit, vec := fun _ => false }
  initPrivNVM := { rd := false, cp := 0, result := none }
  initLocal := { rval := vInit, cval := vInit, cvec := fun _ => false, flipBit := false, cres := false }
  opInitPC := .opEntry
  recInitPC := .recEntry
  onInvokeShared := fun _ _ _ sh => sh
  onInvokePriv := fun _ _ _ pv => { pv with cp := 0, result := none }
  opStep := fun p op _ ph loc =>
    let pc := match ph with | .opEntry => alg2OpInitPC op | .recEntry => alg2OpInitPC op | .body c => c
    liftAlg2Action (alg2OpStep skipNoOp p op () pc loc)
  recStep := fun p op _ ph loc =>
    let pc := match ph with
      | .opEntry | .recEntry => match op with | .read => .rrCheckRes | .cas _ _ => .crCheckRes
      | .body c => c
    liftAlg2Action (alg2RecStep p op () pc loc)

/-- Repaired **Algorithm 2** (`RecImpl` of `casAbsObj Val vInit`): includes the `old = new`
fast path returning `true` without toggling `vec[p]` (`[BBHR20-E2]`). -/
def alg2DetectableCAS (N : ℕ) (Val : Type) [DecidableEq Val] (vInit : Val) :
    RecImpl N (casAbsObj Val vInit) := alg2With true N Val vInit

/-- **Published Buggy Variant (`[BBHR20-E2]`):** omits the `old = new` fast path, allowing a
concurrent `cas(old, old)` to flip `vec[q]` and spuriously fail a concurrent `cas(old, new)`. -/
def alg2Published (N : ℕ) (hN : 0 < N) (Val : Type) [DecidableEq Val] (vInit : Val) :
    RecImpl N (casAbsObj Val vInit) :=
  let _ := hN; alg2With false N Val vInit

/-- Shared object identifier for Algorithm 2: a single shared multi-writer CAS word `C`. -/
inductive Alg2Obj | regC deriving DecidableEq

/-- `Fintype` equivalence `Alg2Obj ≃ Unit`. -/
def alg2ObjEquiv : Alg2Obj ≃ Unit where
  toFun := fun | .regC => ()
  invFun := fun _ => .regC
  left_inv x := by cases x; rfl
  right_inv _ := rfl

/-- Finite instance on `Alg2Obj`. -/
instance instFintypeAlg2Obj : Fintype Alg2Obj := Fintype.ofEquiv Unit alg2ObjEquiv.symm

/-- Exact object count of Algorithm 2: `1` shared CAS register. -/
theorem fintype_card_alg2Obj : Fintype.card Alg2Obj = 1 := by
  rw [Fintype.card_congr alg2ObjEquiv]; simp

/-- Equivalence decomposing `Alg2Shared N Val` into `Val × (Fin N → Bool)`. -/
def alg2SharedEquiv (N : ℕ) (Val : Type) : Alg2Shared N Val ≃ Val × (Fin N → Bool) where
  toFun s := (s.val, s.vec)
  invFun x := { val := x.1, vec := x.2 }
  left_inv s := by cases s; rfl
  right_inv x := by cases x; rfl

/-- Finite instance on `Alg2Shared N Val`. -/
instance instFintypeAlg2Shared (N : ℕ) (Val : Type) [Fintype Val] : Fintype (Alg2Shared N Val) :=
  Fintype.ofEquiv _ (alg2SharedEquiv N Val).symm

/-- Exact state count of `Alg2Shared N Val`: `|Val| * 2 ^ N` states (`log |Val| + N` bits). -/
theorem fintype_card_alg2Shared (N : ℕ) (Val : Type) [Fintype Val] :
    Fintype.card (Alg2Shared N Val) = Fintype.card Val * 2 ^ N := by
  rw [Fintype.card_congr (alg2SharedEquiv N Val)]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- Step-level shared-object classifier for `alg2DetectableCAS`, mapping `C` accesses to
`SharedStep`s. -/
def alg2ClassifyShared {N : ℕ} {Val : Type} (_ : Fin N) (op : CASObjOp Val) (_ : Unit)
    (isRec : Bool) (ph : Alg2Phase) (_ : Alg2Local N Val) : Option (Alg2Obj × OpKind) :=
  let pc := match ph with
    | .opEntry => alg2OpInitPC op
    | .recEntry => match op with | .read => .rrCheckRes | .cas _ _ => .crCheckRes
    | .body c => c
  if !isRec then match op, pc with
    | .read, .rReadC | .cas _ _, .cReadC => some (.regC, .read)
    | .cas _ _, .cExecCAS => some (.regC, .update)
    | _, _ => none
  else match op, pc with
    | .read, .rReadC | .cas _ _, .crReadC => some (.regC, .read)
    | _, _ => none

/-- Allocate-on-use shared-object count of `alg2DetectableCAS` is bounded by `1`. -/
theorem alg2_allocateOnUseSpace_le {N : ℕ} {Val : Type} [DecidableEq Val] (vInit : Val)
    (st : ExecState (alg2DetectableCAS N Val vInit)) (s : List (SchedEvent N (CASObjOp Val) Unit)) :
    allocateOnUseSpace (execSharedSteps (alg2DetectableCAS N Val vInit) alg2ClassifyShared st s) ≤ 1 := by
  rw [← fintype_card_alg2Obj]; exact allocateOnUseSpace_execSharedSteps_le _ alg2ClassifyShared st s

/-! ### `[BBHR20-E2]` Published Algorithm 2 Counterexample -/

private def e2Pair {α : Type} (x0 x1 : α) (i : Fin 2) : α := if i.1 = 0 then x0 else x1

private theorem e2Pair_zero {α : Type} (x0 x1 : α) : e2Pair x0 x1 0 = x0 := rfl

private theorem e2Pair_one {α : Type} (x0 x1 : α) : e2Pair x0 x1 1 = x1 := rfl

private theorem e2Pair_upd0 {α : Type} (x0 x1 x0' : α) :
    Function.update (e2Pair x0 x1) 0 x0' = e2Pair x0' x1 := by
  funext i; fin_cases i <;> rfl

private theorem e2Pair_upd1 {α : Type} (x0 x1 x1' : α) :
    Function.update (e2Pair x0 x1) 1 x1' = e2Pair x0 x1' := by
  funext i; fin_cases i <;> rfl

private theorem e2FinRangeAll (a b c d : Bool) :
    (List.finRange 2).all (fun i => e2Pair a b i == e2Pair c d i) = (a == c && b == d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- **`[BBHR20-E2]` Counterexample:** Without the `old = new` fast path, `alg2Published`
is **not** durably linearizable: on `N = 2`, a winning `cas(0, 0)` flips `vec[1]` and causes a
concurrent `cas(0, 1)` to fail even though `C.val = 0` throughout. -/
theorem bug_BBHR20_E2_alg2Published_not_dlin :
    ¬ DLinAndDetectable (alg2Published 2 (by decide) ℕ 0) := by
  let A := alg2Published 2 (by decide) ℕ 0
  let s1 : List (SchedEvent 2 (CASObjOp ℕ) Unit) :=
    [.inv 0 (.cas 0 1) (), .step 0, .step 0, .step 0, .step 0]
  let s2 : List (SchedEvent 2 (CASObjOp ℕ) Unit) :=
    [.inv 1 (.cas 0 0) ()] ++ List.replicate 7 (.step 1)
  let s3 : List (SchedEvent 2 (CASObjOp ℕ) Unit) := [.step 0, .step 0, .step 0]
  let sched := s1 ++ s2 ++ s3
  let l0 : Alg2Local 2 ℕ := ⟨0, 0, e2Pair false false, false, false⟩
  let l0w : Alg2Local 2 ℕ := ⟨0, 0, e2Pair false false, true, false⟩
  let l1f : Alg2Local 2 ℕ := ⟨0, 0, e2Pair false false, true, true⟩
  let l0f : Alg2Local 2 ℕ := ⟨0, 0, e2Pair false false, true, false⟩
  let p0 : Alg2Priv ℕ := ⟨false, 0, none⟩
  let p0t : Alg2Priv ℕ := ⟨true, 1, none⟩
  let p1d : Alg2Priv ℕ := ⟨true, 1, some (.casRes true)⟩
  let p0f : Alg2Priv ℕ := ⟨true, 1, some (.casRes false)⟩
  let hvec0 : (fun _ : Fin 2 => false) = e2Pair false false := by
    funext i; fin_cases i <;> rfl
  let st1 : ExecState A :=
    ⟨⟨⟨0, e2Pair false false⟩, e2Pair p0t p0, e2Pair l0w l0,
      e2Pair (.running (.cas 0 1) () 0 (.body .cExecCAS)) .idle⟩,
     [⟨0, 0, .cas 0 1, 0, none, none⟩], 5⟩
  let st2 : ExecState A :=
    ⟨⟨⟨0, e2Pair false true⟩, e2Pair p0t p1d, e2Pair l0w l1f,
      e2Pair (.running (.cas 0 1) () 0 (.body .cExecCAS)) .idle⟩,
     [⟨0, 0, .cas 0 1, 0, none, none⟩, ⟨1, 1, .cas 0 0, 5, some (.ok (.casRes true)), some 13⟩],
     13⟩
  let st3 : ExecState A :=
    ⟨⟨⟨0, e2Pair false true⟩, e2Pair p0f p1d, e2Pair l0f l1f, e2Pair .idle .idle⟩,
     [⟨0, 0, .cas 0 1, 0, some (.ok (.casRes false)), some 16⟩,
      ⟨1, 1, .cas 0 0, 5, some (.ok (.casRes true)), some 13⟩], 16⟩
  have hrun1 : runSched A (initExecState A) s1 = some st1 := by
    have hinit : initExecState A =
        ⟨⟨⟨0, e2Pair false false⟩, e2Pair p0 p0, e2Pair l0 l0, e2Pair .idle .idle⟩, [], 0⟩ := by
      dsimp only [initExecState, initRecConfig, alg2Published, alg2With, A]
      rw [hvec0]
      congr 1; congr 1 <;> first | rfl | (funext i; fin_cases i <;> rfl)
    rw [hinit]; simp [A, s1, runSched, execEvent, applyStepAction, alg2Published, alg2With,
      alg2OpInitPC, alg2OpStep, liftAlg2Action, hvec0, e2Pair_upd0, e2Pair_zero, st1,
      p0t, p0, l0w, l0]
  have hrun2 : runSched A st1 s2 = some st2 := by
    simp [A, s2, List.replicate, runSched, execEvent, applyStepAction, alg2Published, alg2With,
      alg2OpInitPC, alg2OpStep, liftAlg2Action, e2Pair_upd1, e2Pair_one,
      st1, st2, p0t, p1d, p0, l0w, l1f, l0]
    funext i; fin_cases i <;> rfl
  have hrun3 : runSched A st2 s3 = some st3 := by
    simp [A, s3, runSched, execEvent, applyStepAction, alg2Published, alg2With, alg2OpStep,
      liftAlg2Action, e2Pair_upd0, e2Pair_zero, e2Pair_one, st2, st3,
      p0t, p0f, p1d, l0w, l0f, l1f]
  have hrun : runSched A (initExecState A) sched = some st3 := by
    have h12 : runSched A (initExecState A) (s1 ++ s2) = some st2 := by
      erw [runSched_append, hrun1]; dsimp only; exact hrun2
    dsimp only [sched]; erw [runSched_append, h12]; dsimp only; exact hrun3
  intro hdlin; rcases hdlin st3 ⟨sched, hrun⟩ with ⟨L, hnd, hlt, hout, _⟩
  have hq0 : st3.hist[0]? = some ⟨0, 0, .cas 0 1, 0, some (.ok (.casRes false)), some 16⟩ := rfl
  have hq1 : st3.hist[1]? = some ⟨1, 1, .cas 0 0, 5, some (.ok (.casRes true)), some 13⟩ := rfl
  have hres0 : st3.hist[(⟨0, by simp [st3]⟩ : Fin st3.hist.length)].outcome =
      some (.ok (.casRes false)) := rfl
  have hres1 : st3.hist[(⟨1, by simp [st3]⟩ : Fin st3.hist.length)].outcome =
      some (.ok (.casRes true)) := rfl
  have ho0 := hout ⟨0, by simp [st3]⟩; have ho1 := hout ⟨1, by simp [st3]⟩
  rw [hres0] at ho0; rw [hres1] at ho1; dsimp only at ho0 ho1
  have hm0 : 0 ∈ L := mem_of_mem_seqEval ho0; have hm1 : 1 ∈ L := mem_of_mem_seqEval ho1
  have hL : L = [0, 1] ∨ L = [1, 0] := by
    rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩
    · cases hm0
    · simp only [List.mem_singleton] at hm0 hm1; omega
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm0 hm1
      simp only [List.nodup_cons, List.mem_singleton, List.nodup_nil, and_true] at hnd
      rcases hm0 with rfl | rfl <;> rcases hm1 with h1 | h1 <;> simp_all
    · have ha := hlt a (by simp); have hb := hlt b (by simp); have hc := hlt c (by simp)
      simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
      simp only [st3, List.length_cons, List.length_nil] at ha hb hc
      omega
  rcases hL with rfl | rfl <;> (
    simp only [seqEval, casAbsObj] at ho0
    erw [hq0, hq1] at ho0
    simp at ho0
    rcases List.mem_cons.1 ho0 with h | h
    · cases h
    · rcases List.mem_cons.1 h with h | h <;> cases h)

/-! ### Algorithm 2 Wait-Freedom (`BoundedWaitFree 8`) -/

/-- Exact remaining-step rank of an Algorithm 2 process status (uniformly bounded by `8`). -/
def alg2StatusRank {Val : Type} : ProcStatus (CASObjOp Val) Unit Alg2Phase → ℕ
  | .idle => 0
  | .crashed _ _ _ => 6
  | .running .read _ _ ph => match ph with
    | .opEntry | .recEntry | .body .rReadC => 3 | .body .rSetRes => 2 | _ => 1
  | .running (.cas _ _) _ _ ph => match ph with
    | .opEntry | .recEntry | .body .cReadC => 7 | .body .cFlipBit => 6
    | .body .cPersistToggle => 5 | .body .cSetCP1 => 4 | .body .cExecCAS => 3
    | .body .cSetRes => 2 | _ => 1
  | .recovering .read _ _ ph => match ph with
    | .opEntry | .recEntry | .body .rrCheckRes => 4 | .body .rReadC => 3
    | .body .rSetRes => 2 | _ => 1
  | .recovering (.cas _ _) _ _ ph => match ph with
    | .opEntry | .recEntry | .body .crCheckRes => 5 | .body .crCheckCP => 4
    | .body .crReadC => 3 | .body .crSetResTrue => 2 | _ => 1

private theorem alg2StatusRank_le {Val : Type} (s : ProcStatus (CASObjOp Val) Unit Alg2Phase) :
    alg2StatusRank s ≤ 8 := by
  cases s with
  | idle | crashed _ _ _ => simp [alg2StatusRank]
  | running op _ _ ph | recovering op _ _ ph => cases op <;> cases ph with
      | opEntry | recEntry => simp [alg2StatusRank]
      | body pc => cases pc <;> simp [alg2StatusRank]

private theorem alg2StatusRank_zero_iff {Val : Type} (s : ProcStatus (CASObjOp Val) Unit Alg2Phase) :
    alg2StatusRank s = 0 ↔ s = .idle := by
  cases s with
  | idle | crashed _ _ _ => simp [alg2StatusRank]
  | running op _ _ ph | recovering op _ _ ph => cases op <;> cases ph with
      | opEntry | recEntry => simp [alg2StatusRank]
      | body pc => cases pc <;> simp [alg2StatusRank]

/-- Repaired **Algorithm 2** is bounded wait-free with uniform `8`-step bound per operation. -/
theorem alg2_boundedWaitFree (N : ℕ) (Val : Type) [DecidableEq Val] (vInit : Val) :
    BoundedWaitFree (alg2DetectableCAS N Val vInit) 8 := by
  refine ⟨⟨fun st p => alg2StatusRank (st.cfg.status p),
    fun _ _ _ => alg2StatusRank_le _, fun _ _ _ => alg2StatusRank_zero_iff _, ?_, ?_⟩⟩
  · intro st _ p st' hstep; cases hs : st.cfg.status p with
    | idle | crashed _ _ _ => simp [execEvent, hs] at hstep
    | running op u _ ph =>
        cases u; simp only [execEvent, hs, Option.some.injEq] at hstep; subst hstep; cases op with
        | read => cases ph with
          | opEntry | recEntry => simp [applyStepAction, alg2DetectableCAS, alg2With, alg2OpInitPC,
              alg2OpStep, liftAlg2Action, alg2StatusRank]
          | body pc => cases pc <;> simp [applyStepAction, alg2DetectableCAS, alg2With, alg2OpStep,
              liftAlg2Action, alg2StatusRank]
        | cas _ _ => cases ph with
          | opEntry | recEntry =>
              simp only [applyStepAction, alg2DetectableCAS, alg2With, alg2OpInitPC, alg2OpStep,
                liftAlg2Action]; split_ifs <;> simp [alg2StatusRank]
          | body pc => cases pc with
            | cReadC | cExecCAS =>
                simp only [applyStepAction, alg2DetectableCAS, alg2With, alg2OpStep, liftAlg2Action]
                split_ifs <;> simp [alg2StatusRank]
            | _ => simp [applyStepAction, alg2DetectableCAS, alg2With, alg2OpStep,
                liftAlg2Action, alg2StatusRank]
    | recovering op u _ ph =>
        cases u; simp only [execEvent, hs, Option.some.injEq] at hstep; subst hstep; cases op with
        | read => cases ph with
          | opEntry | recEntry =>
              simp only [applyStepAction, alg2DetectableCAS, alg2With, alg2RecStep, liftAlg2Action]
              cases hres : (st.cfg.priv p).result with
              | none => simp [alg2StatusRank] | some rv => cases rv <;> simp [alg2StatusRank]
          | body pc => cases pc with
            | rrCheckRes =>
                simp only [applyStepAction, alg2DetectableCAS, alg2With, alg2RecStep, liftAlg2Action]
                cases hres : (st.cfg.priv p).result with
                | none => simp [alg2StatusRank] | some rv => cases rv <;> simp [alg2StatusRank]
            | _ => simp [applyStepAction, alg2DetectableCAS, alg2With, alg2RecStep,
                liftAlg2Action, alg2StatusRank]
        | cas _ _ => cases ph with
          | opEntry | recEntry =>
              simp only [applyStepAction, alg2DetectableCAS, alg2With, alg2RecStep, liftAlg2Action]
              cases hres : (st.cfg.priv p).result with
              | none => simp [alg2StatusRank] | some rv => cases rv <;> simp [alg2StatusRank]
          | body pc => cases pc with
            | crCheckRes =>
                simp only [applyStepAction, alg2DetectableCAS, alg2With, alg2RecStep, liftAlg2Action]
                cases hres : (st.cfg.priv p).result with
                | none => simp [alg2StatusRank] | some rv => cases rv <;> simp [alg2StatusRank]
            | crCheckCP | crReadC =>
                simp only [applyStepAction, alg2DetectableCAS, alg2With, alg2RecStep, liftAlg2Action]
                split_ifs <;> simp [alg2StatusRank]
            | _ => simp [applyStepAction, alg2DetectableCAS, alg2With, alg2RecStep,
                liftAlg2Action, alg2StatusRank]
  · intro st _ p ev st' hnc hne hev; have hqp : ∀ q, ev.proc? = some q → p ≠ q := fun q hq heq => hne (heq ▸ hq)
    cases ev with
    | crash => exact False.elim (hnc rfl)
    | inv q _ _ | recover q => have hne' := hqp q rfl; cases hs : st.cfg.status q <;>
        simp [execEvent, hs] at hev; subst hev; simp [Function.update_of_ne hne']
    | step q =>
        have hne' := hqp q rfl; cases hs : st.cfg.status q <;> simp [execEvent, hs] at hev <;> subst hev
        · cases (alg2DetectableCAS N Val vInit).opStep q _ _ _ (st.cfg.localVar q) <;>
            simp [applyStepAction, Function.update_of_ne hne']
        · cases (alg2DetectableCAS N Val vInit).recStep q _ _ _ (st.cfg.localVar q) <;>
            simp [applyStepAction, Function.update_of_ne hne']

/-! ### Lemma 2: Durable Linearizability and Detectability of `alg2DetectableCAS` -/

private def casStep {Val : Type} [DecidableEq Val] (v : Val) :
    CASObjOp Val → Val × CASObjResp Val
  | .read => (v, .readVal v)
  | .cas old new => if v = old then (new, .casRes true) else (v, .casRes false)

private def casFold {Val : Type} [DecidableEq Val] (s : Val)
    (l : List (KeyedLinItem (CASObjOp Val) (CASObjResp Val))) : Val :=
  l.foldl (fun st x => (casStep st x.op).1) s

private def CASSeqStepOK {Val : Type} [DecidableEq Val] :
    Val → List (KeyedLinItem (CASObjOp Val) (CASObjResp Val)) → Prop
  | _, [] => True
  | s, x :: xs => (casStep s x.op).2 = x.resp ∧ CASSeqStepOK (casStep s x.op).1 xs

private def CASStatePres {Val : Type} (item : KeyedLinItem (CASObjOp Val) (CASObjResp Val)) : Prop :=
  match item.op, item.resp with
  | .read, _ => True
  | .cas old new, .casRes ok => ok = false ∨ old = new
  | _, _ => False

private theorem casStep_pres {Val : Type} [DecidableEq Val] (s : Val)
    {item : KeyedLinItem (CASObjOp Val) (CASObjResp Val)} (hp : CASStatePres item)
    (hresp : (casStep s item.op).2 = item.resp) : (casStep s item.op).1 = s := by
  cases hop : item.op with
  | read => simp [casStep]
  | cas old new =>
      cases hrsp : item.resp with
      | readVal _ => simp [CASStatePres, hop, hrsp] at hp
      | casRes ok =>
          simp only [CASStatePres, hop, hrsp] at hp
          rw [hop] at hresp; simp only [casStep] at hresp ⊢; split_ifs at hresp ⊢ with hvo
          · rw [hrsp] at hresp; injection hresp with hok; rcases hp with hf | heq
            · rw [← hok] at hf; cases hf
            · rw [hvo, ← heq]
          · rfl

private theorem casSeqStepOK_to_take {Val : Type} [DecidableEq Val] (s : Val)
    (l : List (KeyedLinItem (CASObjOp Val) (CASObjResp Val)))
    (h : CASSeqStepOK s l) (i : ℕ) (hi : i < l.length) :
    (casStep ((l.take i).foldl (fun st x => (casStep st x.op).1) s) l[i].op).2 = l[i].resp := by
  induction l generalizing s i with
  | nil => simp at hi
  | cons x xs ih =>
      cases i with
      | zero => exact h.1
      | succ i' =>
          have ih' := ih (casStep s x.op).1 h.2 i' (Nat.lt_of_succ_lt_succ hi)
          simpa [List.take_succ_cons, List.foldl_cons] using ih'

private theorem casSeqStepOK_append {Val : Type} [DecidableEq Val] (s : Val)
    (l : List (KeyedLinItem (CASObjOp Val) (CASObjResp Val)))
    (item : KeyedLinItem (CASObjOp Val) (CASObjResp Val))
    (h : CASSeqStepOK s l) (hitem : (casStep (casFold s l) item.op).2 = item.resp) :
    CASSeqStepOK s (l ++ [item]) ∧ casFold s (l ++ [item]) = (casStep (casFold s l) item.op).1 := by
  induction l generalizing s with
  | nil => exact ⟨⟨hitem, trivial⟩, rfl⟩
  | cons x xs ih => have ⟨h1, h2⟩ := ih (casStep s x.op).1 h.2 hitem; exact ⟨⟨h.1, h1⟩, h2⟩

private theorem casSeqStepOK_erase_pres {Val : Type} [DecidableEq Val] (s : Val) (tid : ℕ)
    (l : List (KeyedLinItem (CASObjOp Val) (CASObjResp Val))) (h : CASSeqStepOK s l)
    (hp : ∀ x ∈ l, x.id = tid → CASStatePres x) :
    CASSeqStepOK s (eraseById tid l) ∧ casFold s (eraseById tid l) = casFold s l := by
  induction l generalizing s with
  | nil => exact ⟨trivial, rfl⟩
  | cons x xs ih =>
      unfold eraseById; split_ifs with heq
      · simp only [beq_iff_eq] at heq
        have hps : (casStep s x.op).1 = s := casStep_pres s (hp x (by simp) heq) h.1
        have hr := ih s (hps ▸ h.2) (fun y hy => hp y (by simp [hy]))
        exact ⟨hr.1, hr.2.trans (by simp [casFold, hps])⟩
      · have hr := ih (casStep s x.op).1 h.2 (fun y hy => hp y (by simp [hy]))
        exact ⟨⟨h.1, hr.1⟩, hr.2⟩

private theorem casSeqStepOK_insert_pres {Val : Type} [DecidableEq Val] (s : Val)
    (item : KeyedLinItem (CASObjOp Val) (CASObjResp Val)) (hpres : CASStatePres item) :
    ∀ l : List (KeyedLinItem (CASObjOp Val) (CASObjResp Val)), KeyedSorted l → CASSeqStepOK s l →
      (∀ x ∈ l, x.key ≠ item.key) →
      (casStep ((l.filter fun x => LinKey.lt x.key item.key).foldl
        (fun st x => (casStep st x.op).1) s) item.op).2 = item.resp →
      CASSeqStepOK s (insertKeyed item l) ∧ casFold s (insertKeyed item l) = casFold s l := by
  intro l; induction l generalizing s with
  | nil => intro _ _ _ hst; have h1 := casStep_pres s hpres hst
           exact ⟨⟨hst, trivial⟩, by simp [insertKeyed, casFold, h1]⟩
  | cons x xs ih =>
      intro hsort hok huniq hst
      unfold KeyedSorted at hsort; rw [List.pairwise_cons] at hsort
      unfold insertKeyed; split_ifs with hlt
      · have hltx : LinKey.Lt item.key x.key := (linKey_lt_iff _ _).1 hlt
        have hfalse : ∀ y ∈ x :: xs, LinKey.lt y.key item.key = false := by
          intro y hy
          cases hdec : LinKey.lt y.key item.key with
          | false => rfl
          | true =>
              exfalso; apply linKey_not_lt_self item.key
              have hy' := (linKey_lt_iff _ _).1 hdec
              rcases List.mem_cons.1 hy with rfl | hys
              · exact linKey_lt_trans hltx hy'
              · exact linKey_lt_trans hltx (linKey_lt_trans (hsort.1 y hys) hy')
        have hfil : (x :: xs).filter (fun z => LinKey.lt z.key item.key) = [] := by
          rw [List.filter_eq_nil_iff]; intro y hy; simp [hfalse y hy]
        rw [hfil, List.foldl_nil] at hst; have h1 := casStep_pres s hpres hst
        exact ⟨⟨hst, h1.symm ▸ hok⟩, by simp [casFold, h1]⟩
      · have hltx : LinKey.Lt x.key item.key := by
          rcases linKey_lt_trichotomy x.key item.key with h | h | h
          · exact h
          · exact False.elim (huniq x (by simp) h)
          · exact False.elim (hlt ((linKey_lt_iff _ _).2 h))
        have hdec : LinKey.lt x.key item.key = true := (linKey_lt_iff _ _).2 hltx
        simp only [List.filter_cons, hdec, ↓reduceIte, List.foldl_cons] at hst
        have hrec := ih (casStep s x.op).1 hsort.2 hok.2 (fun y hy => huniq y (by simp [hy])) hst
        exact ⟨⟨hok.1, hrec.1⟩, hrec.2⟩

private theorem casFold_after_win {Val : Type} [DecidableEq Val] (tw t : ℕ) (oldw neww : Val)
    (w : KeyedLinItem (CASObjOp Val) (CASObjResp Val))
    (hwk : w.key = (tw, 1, 0)) (hwop : w.op = .cas oldw neww) (hwresp : w.resp = .casRes true) :
    ∀ (s : Val) (l : List (KeyedLinItem (CASObjOp Val) (CASObjResp Val))),
      KeyedSorted l → CASSeqStepOK s l → w ∈ l →
      (∀ x ∈ l, LinKey.Lt (tw, 1, 0) x.key → LinKey.Lt x.key (tw, 2, t) → CASStatePres x) →
      (l.filter fun x => LinKey.lt x.key (tw, 2, t)).foldl
        (fun st x => (casStep st x.op).1) s = neww := by
  intro s l hsort hok hwm hpres; induction l generalizing s with
  | nil => cases hwm
  | cons x xs ih =>
      unfold KeyedSorted at hsort; rw [List.pairwise_cons] at hsort
      rcases List.mem_cons.1 hwm with hxw | hxs
      · subst hxw
        have hlt : LinKey.lt w.key (tw, 2, t) = true :=
          (linKey_lt_iff _ _).2 (by rw [hwk]; exact Or.inr ⟨rfl, Or.inl (by simp)⟩)
        have hfold_x : (casStep s w.op).1 = neww := by
          have hstep := hok.1; simp only [casStep, hwop, hwresp] at hstep ⊢
          split_ifs at hstep ⊢ with hvo <;> [rfl; cases hstep]
        simp only [List.filter_cons, hlt, ↓reduceIte, List.foldl_cons, hfold_x]
        suffices hinv : ∀ (acc : Val) (ys : List (KeyedLinItem (CASObjOp Val) (CASObjResp Val))),
            KeyedSorted ys → CASSeqStepOK acc ys → (∀ y ∈ ys, LinKey.Lt (tw, 1, 0) y.key) →
            (∀ y ∈ ys, LinKey.Lt (tw, 1, 0) y.key → LinKey.Lt y.key (tw, 2, t) → CASStatePres y) →
            (ys.filter fun y => LinKey.lt y.key (tw, 2, t)).foldl
              (fun st y => (casStep st y.op).1) acc = acc from
          hinv neww xs hsort.2 (hfold_x ▸ hok.2) (fun y hy => hwk ▸ hsort.1 y hy)
            (fun y hy => hpres y (by simp [hy]))
        intro acc ys hys hok' hgt hp'; induction ys generalizing acc with
        | nil => rfl
        | cons y ys' ihy =>
            unfold KeyedSorted at hys; rw [List.pairwise_cons] at hys
            simp only [List.filter_cons]; split_ifs with hlt2
            · have hpy := casStep_pres acc (hp' y (by simp) (hgt y (by simp))
                ((linKey_lt_iff _ _).1 hlt2)) hok'.1
              simp only [List.foldl_cons, hpy]
              exact ihy acc hys.2 (hpy ▸ hok'.2) (fun z hz => hgt z (by simp [hz]))
                (fun z hz => hp' z (by simp [hz]))
            · have hnil : ys'.filter (fun y => LinKey.lt y.key (tw, 2, t)) = [] := by
                rw [List.filter_eq_nil_iff]; intro z hz heqz; apply hlt2
                exact (linKey_lt_iff _ _).2 (linKey_lt_trans (hys.1 z hz) ((linKey_lt_iff _ _).1 heqz))
              rw [hnil, List.foldl_nil]
      · have hxw : LinKey.Lt x.key (tw, 1, 0) := hwk ▸ hsort.1 w hxs
        have h12 : LinKey.Lt (tw, 1, 0) (tw, 2, t) := Or.inr ⟨rfl, Or.inl (by simp)⟩
        have hxlt : LinKey.lt x.key (tw, 2, t) = true :=
          (linKey_lt_iff _ _).2 (linKey_lt_trans hxw h12)
        simp only [List.filter_cons, hxlt, ↓reduceIte, List.foldl_cons]
        exact ih (casStep s x.op).1 hsort.2 hok.2 hxs (fun y hy => hpres y (by simp [hy]))

private def invTimeLt {Op Resp : Type} (hist : List (OpHistEntry Op Resp)) (opId tw : ℕ) : Prop :=
  ∀ e, hist[opId]? = some e → e.invTime < tw

private structure Alg2Ghost (N : ℕ) (Val : Type) where
  lin : List (KeyedLinItem (CASObjOp Val) (CASObjResp Val))
  cVer : ℕ
  c1Ver : Fin N → ℕ
  c1Snap : Fin N → Alg2Shared N Val
  firstChange : Fin N → Option ℕ
  curKey : Fin N → Option LinKey

private def Alg2PreCASProp {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    (st : ExecState (alg2DetectableCAS N Val vInit)) (g : Alg2Ghost N Val) (p : Fin N) (opId : ℕ) : Prop :=
  ∀ tw, g.firstChange p = some tw → invTimeLt st.hist opId tw

private def Alg2ReadInv {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    (st : ExecState (alg2DetectableCAS N Val vInit)) (g : Alg2Ghost N Val) (p : Fin N) (opId : ℕ) : Prop :=
  ((st.cfg.priv p).result = none ∧ (g.curKey p = none → opId ∉ g.lin.map KeyedLinItem.id) ∧
    (∀ k, g.curKey p = some k → ∃ item ∈ g.lin, item.id = opId ∧ item.key = k ∧ item.op = .read)) ∨
  (∃ v item, (st.cfg.priv p).result = some (.readVal v) ∧ item ∈ g.lin ∧ item.id = opId ∧
    item.op = .read ∧ item.resp = .readVal v)

private def Alg2CASCrashedInv {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    (st : ExecState (alg2DetectableCAS N Val vInit)) (g : Alg2Ghost N Val) (p : Fin N)
    (old new : Val) (opId : ℕ) : Prop :=
  (∃ b item, (st.cfg.priv p).result = some (.casRes b) ∧ item ∈ g.lin ∧ item.id = opId ∧
    item.op = .cas old new ∧ item.resp = .casRes b) ∨
  ((st.cfg.priv p).result = none ∧
    (((g.curKey p = none → opId ∉ g.lin.map KeyedLinItem.id) ∧
      (∀ k, g.curKey p = some k → ∃ item ∈ g.lin, item.id = opId ∧ item.key = k ∧
        item.op = .cas old new ∧ k.2.1 ≠ 1 ∧ CASStatePres item) ∧
      ((st.cfg.priv p).cp = 1 → (st.cfg.priv p).rd = !st.cfg.shared.vec p)) ∨
     ((st.cfg.priv p).cp = 1 ∧ (st.cfg.priv p).rd = st.cfg.shared.vec p ∧
      ∃ k item, g.curKey p = some k ∧ item ∈ g.lin ∧ item.id = opId ∧ item.key = k ∧
        item.op = .cas old new ∧ item.resp = .casRes true ∧ k.2.1 = 1)))

private def Alg2ProcInv {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    (st : ExecState (alg2DetectableCAS N Val vInit)) (g : Alg2Ghost N Val) (p : Fin N) : Prop :=
  g.c1Ver p ≤ g.cVer ∧
  match st.cfg.status p with
  | .idle => True
  | .running .read () opId ph =>
      ph ≠ .recEntry ∧
      match ph with
      | .opEntry | .body .rReadC =>
          (st.cfg.priv p).result = none ∧ g.curKey p = none ∧ opId ∉ g.lin.map KeyedLinItem.id
      | .body .rSetRes => (st.cfg.priv p).result = none ∧
          ∃ tr item, g.curKey p = some (tr, 0, 0) ∧ item ∈ g.lin ∧ item.id = opId ∧
            item.key = (tr, 0, 0) ∧ item.op = .read ∧ item.resp = .readVal (st.cfg.localVar p).rval
      | .body .rRet => (st.cfg.priv p).result = some (.readVal (st.cfg.localVar p).rval) ∧
          ∃ item ∈ g.lin, item.id = opId ∧ item.op = .read ∧
            item.resp = .readVal (st.cfg.localVar p).rval
      | _ => False
  | .running (.cas old new) () opId ph =>
      ph ≠ .recEntry ∧
      match ph with
      | .opEntry | .body .cReadC =>
          (st.cfg.priv p).cp = 0 ∧ (st.cfg.priv p).result = none ∧ g.curKey p = none ∧
          opId ∉ g.lin.map KeyedLinItem.id
      | .body .cFlipBit =>
          (st.cfg.priv p).cp = 0 ∧ (st.cfg.priv p).result = none ∧ g.curKey p = none ∧
          opId ∉ g.lin.map KeyedLinItem.id ∧ old ≠ new ∧ (st.cfg.localVar p).cval = old ∧
          (st.cfg.localVar p).cval = (g.c1Snap p).val ∧ (st.cfg.localVar p).cvec = (g.c1Snap p).vec ∧
          (st.cfg.localVar p).cvec p = st.cfg.shared.vec p ∧ Alg2PreCASProp st g p opId
      | .body .cPersistToggle =>
          (st.cfg.priv p).cp = 0 ∧ (st.cfg.priv p).result = none ∧ g.curKey p = none ∧
          opId ∉ g.lin.map KeyedLinItem.id ∧ old ≠ new ∧ (st.cfg.localVar p).cval = old ∧
          (st.cfg.localVar p).cval = (g.c1Snap p).val ∧ (st.cfg.localVar p).cvec = (g.c1Snap p).vec ∧
          (st.cfg.localVar p).flipBit = !st.cfg.shared.vec p ∧ Alg2PreCASProp st g p opId
      | .body .cSetCP1 =>
          (st.cfg.priv p).cp = 0 ∧ (st.cfg.priv p).result = none ∧ g.curKey p = none ∧
          opId ∉ g.lin.map KeyedLinItem.id ∧ old ≠ new ∧ (st.cfg.localVar p).cval = old ∧
          (st.cfg.localVar p).cval = (g.c1Snap p).val ∧ (st.cfg.localVar p).cvec = (g.c1Snap p).vec ∧
          (st.cfg.priv p).rd = !st.cfg.shared.vec p ∧ (st.cfg.localVar p).flipBit = (st.cfg.priv p).rd ∧
          Alg2PreCASProp st g p opId
      | .body .cExecCAS =>
          (st.cfg.priv p).cp = 1 ∧ (st.cfg.priv p).result = none ∧ g.curKey p = none ∧
          opId ∉ g.lin.map KeyedLinItem.id ∧ old ≠ new ∧ (st.cfg.localVar p).cval = old ∧
          (st.cfg.localVar p).cval = (g.c1Snap p).val ∧ (st.cfg.localVar p).cvec = (g.c1Snap p).vec ∧
          (st.cfg.priv p).rd = !st.cfg.shared.vec p ∧ (st.cfg.localVar p).flipBit = (st.cfg.priv p).rd ∧
          Alg2PreCASProp st g p opId
      | .body .cSetRes =>
          (st.cfg.priv p).result = none ∧ ((st.cfg.priv p).cp = 0 ∨ (st.cfg.priv p).cp = 1) ∧
          ∃ k item, g.curKey p = some k ∧ item ∈ g.lin ∧ item.id = opId ∧ item.key = k ∧
            item.op = .cas old new ∧ item.resp = .casRes (st.cfg.localVar p).cres ∧
            ((st.cfg.priv p).cp = 0 → k.2.1 ≠ 1 ∧ CASStatePres item) ∧
            ((st.cfg.priv p).cp = 1 →
              (k.2.1 = 1 ∧ (st.cfg.localVar p).cres = true ∧ (st.cfg.priv p).rd = st.cfg.shared.vec p) ∨
              (k.2.1 ≠ 1 ∧ CASStatePres item ∧ (st.cfg.localVar p).cres = false ∧
                (st.cfg.priv p).rd = !st.cfg.shared.vec p))
      | .body .cRet => (st.cfg.priv p).result = some (.casRes (st.cfg.localVar p).cres) ∧
          ∃ item, item ∈ g.lin ∧ item.id = opId ∧ item.op = .cas old new ∧
            item.resp = .casRes (st.cfg.localVar p).cres
      | _ => False
  | .crashed .read () opId => Alg2ReadInv st g p opId
  | .crashed (.cas old new) () opId => Alg2CASCrashedInv st g p old new opId
  | .recovering .read () opId ph =>
      ph ≠ .opEntry ∧
      match ph with
      | .recEntry | .body .rrCheckRes => Alg2ReadInv st g p opId
      | .body .rReadC => (st.cfg.priv p).result = none ∧ (g.curKey p = none → opId ∉ g.lin.map KeyedLinItem.id) ∧
          (∀ k, g.curKey p = some k → ∃ item ∈ g.lin, item.id = opId ∧ item.key = k ∧ item.op = .read)
      | .body .rSetRes => (st.cfg.priv p).result = none ∧
          ∃ tr item, g.curKey p = some (tr, 0, 0) ∧ item ∈ g.lin ∧ item.id = opId ∧
            item.key = (tr, 0, 0) ∧ item.op = .read ∧ item.resp = .readVal (st.cfg.localVar p).rval
      | .body .rRet => (st.cfg.priv p).result = some (.readVal (st.cfg.localVar p).rval) ∧
          ∃ item ∈ g.lin, item.id = opId ∧ item.op = .read ∧
            item.resp = .readVal (st.cfg.localVar p).rval
      | _ => False
  | .recovering (.cas old new) () opId ph =>
      ph ≠ .opEntry ∧
      match ph with
      | .recEntry | .body .crCheckRes => Alg2CASCrashedInv st g p old new opId
      | .body .crCheckCP =>
          (st.cfg.priv p).result = none ∧ (st.cfg.localVar p).flipBit = (st.cfg.priv p).rd ∧
          (((g.curKey p = none → opId ∉ g.lin.map KeyedLinItem.id) ∧
            (∀ k, g.curKey p = some k → ∃ item ∈ g.lin, item.id = opId ∧ item.key = k ∧
              item.op = .cas old new ∧ k.2.1 ≠ 1 ∧ CASStatePres item) ∧
            ((st.cfg.priv p).cp = 1 → (st.cfg.priv p).rd = !st.cfg.shared.vec p)) ∨
           ((st.cfg.priv p).cp = 1 ∧ (st.cfg.priv p).rd = st.cfg.shared.vec p ∧
            ∃ k item, g.curKey p = some k ∧ item ∈ g.lin ∧ item.id = opId ∧ item.key = k ∧
              item.op = .cas old new ∧ item.resp = .casRes true ∧ k.2.1 = 1))
      | .body .crReadC =>
          (st.cfg.priv p).result = none ∧ (st.cfg.priv p).cp = 1 ∧
          (st.cfg.localVar p).flipBit = (st.cfg.priv p).rd ∧
          (((g.curKey p = none → opId ∉ g.lin.map KeyedLinItem.id) ∧
            (∀ k, g.curKey p = some k → ∃ item ∈ g.lin, item.id = opId ∧ item.key = k ∧
              item.op = .cas old new ∧ k.2.1 ≠ 1 ∧ CASStatePres item) ∧
            (st.cfg.priv p).rd = !st.cfg.shared.vec p) ∨
           ((st.cfg.priv p).rd = st.cfg.shared.vec p ∧
            ∃ k item, g.curKey p = some k ∧ item.id = opId ∧ item ∈ g.lin ∧ item.key = k ∧
              item.op = .cas old new ∧ item.resp = .casRes true ∧ k.2.1 = 1))
      | .body .crSetResTrue =>
          (st.cfg.priv p).result = none ∧ (st.cfg.priv p).cp = 1 ∧
          (st.cfg.priv p).rd = st.cfg.shared.vec p ∧
          ∃ k item, g.curKey p = some k ∧ item ∈ g.lin ∧ item.id = opId ∧ item.key = k ∧
            item.op = .cas old new ∧ item.resp = .casRes true ∧ k.2.1 = 1
      | .body .crRetOk =>
          ∃ b item, (st.cfg.priv p).result = some (.casRes b) ∧ (st.cfg.localVar p).cres = b ∧
            item ∈ g.lin ∧ item.id = opId ∧ item.op = .cas old new ∧ item.resp = .casRes b
      | .body .crRetFail =>
          (st.cfg.priv p).result = none ∧
          ((st.cfg.priv p).cp = 1 → (st.cfg.priv p).rd = !st.cfg.shared.vec p) ∧
          g.curKey p = none ∧ opId ∉ g.lin.map KeyedLinItem.id
      | _ => False

private structure Alg2Inv {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    (st : ExecState (alg2DetectableCAS N Val vInit)) (g : Alg2Ghost N Val) : Prop where
  wf : WellFormedState (alg2DetectableCAS N Val vInit) st
  lin_sorted : KeyedSorted g.lin
  lin_nodup : (g.lin.map KeyedLinItem.id).Nodup
  lin_stepOK : CASSeqStepOK vInit g.lin
  lin_fold : casFold vInit g.lin = st.cfg.shared.val
  lin_items : ∀ item ∈ g.lin, ∃ hlt : item.id < st.hist.length,
    st.hist[item.id].op = item.op ∧ st.hist[item.id].invTime < item.key.1 ∧
    item.key.1 < st.time ∧ item.key.2.2 < st.time ∧
    (∀ et, st.hist[item.id].endTime = some et →
      item.key.1 < et ∧ st.hist[item.id].outcome = some (.ok item.resp)) ∧
    (item.key.2.1 = 1 → item.key.2.2 = 0 ∧ ∃ old new, item.op = .cas old new ∧ old ≠ new ∧
      item.resp = .casRes true) ∧
    (item.key.2.1 ≠ 1 → CASStatePres item)
  hist_ok : ∀ i (hi : i < st.hist.length) r, st.hist[i].outcome = some (.ok r) →
    ∃ item ∈ g.lin, item.id = i ∧ item.resp = r
  hist_fail : ∀ i (hi : i < st.hist.length), st.hist[i].outcome = some .fail →
    i ∉ g.lin.map KeyedLinItem.id
  hist_incomplete : ∀ i (hi : i < st.hist.length), st.hist[i].endTime = none →
    st.hist[i].outcome = none
  priv_cp : ∀ q, (st.cfg.priv q).cp = 0 ∨ (st.cfg.priv q).cp = 1
  cVer_eq : ∀ q, g.c1Ver q = g.cVer → st.cfg.shared = g.c1Snap q ∧ g.firstChange q = none
  cVer_lt : ∀ q, g.c1Ver q < g.cVer → ∃ tw, g.firstChange q = some tw ∧
    ∃ w ∈ g.lin, w.key = (tw, 1, 0) ∧ ∃ neww, w.op = .cas (g.c1Snap q).val neww ∧
      (g.c1Snap q).val ≠ neww ∧ w.resp = .casRes true
  proc_inv : ∀ p, Alg2ProcInv st g p

private theorem alg2_opId?_inj {N : ℕ} {O : AbsObj} {A : RecImpl N O} {st : ExecState A}
    (hwf : WellFormedState A st) {p q : Fin N} {id : ℕ}
    (hp : (st.cfg.status p).opId? = some id) (hq : (st.cfg.status q).opId? = some id) : p = q := by
  have := hwf.active_inj p q
  cases hsp : st.cfg.status p <;> cases hsq : st.cfg.status q <;> simp [hsp, hsq, ProcStatus.opId?] at hp hq this
  all_goals (subst hp; exact this hq.symm)

private theorem cas_win_not_pres {Val : Type} {x : KeyedLinItem (CASObjOp Val) (CASObjResp Val)}
    (h : ∃ old new, x.op = .cas old new ∧ old ≠ new ∧ x.resp = .casRes true) : ¬ CASStatePres x := by
  rintro hp; rcases h with ⟨o, n, ho, hne, hr⟩; simp [CASStatePres, ho, hr] at hp; exact hne hp

private theorem alg2Inv_init (N : ℕ) (Val : Type) [DecidableEq Val] (vInit : Val) :
    Alg2Inv (initExecState (alg2DetectableCAS N Val vInit))
      { lin := [], cVer := 0, c1Ver := fun _ => 0,
        c1Snap := fun _ => (alg2DetectableCAS N Val vInit).initShared,
        firstChange := fun _ => none, curKey := fun _ => none } :=
  { wf := wellFormed_init _, lin_sorted := List.Pairwise.nil, lin_nodup := List.nodup_nil,
    lin_stepOK := trivial, lin_fold := rfl, lin_items := (fun _ h => by cases h),
    hist_ok := (fun _ hi => by simp [initExecState] at hi),
    hist_fail := (fun _ hi => by simp [initExecState] at hi),
    hist_incomplete := (fun _ hi => by simp [initExecState] at hi),
    priv_cp := (fun _ => Or.inl rfl), cVer_eq := (fun _ _ => ⟨rfl, rfl⟩),
    cVer_lt := (fun _ h => by cases h), proc_inv := (fun _ => ⟨le_rfl, trivial⟩) }

private theorem alg2PreCAS_frame {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg2DetectableCAS N Val vInit)} {g g' : Alg2Ghost N Val} {q : Fin N} {idq : ℕ}
    (hpre : Alg2PreCASProp st g q idq) (hfc : g'.firstChange q = g.firstChange q)
    (hhist : ∀ tw, invTimeLt st.hist idq tw → invTimeLt st'.hist idq tw) :
    Alg2PreCASProp st' g' q idq := fun tw htw => hhist tw (hpre tw (hfc ▸ htw))

private theorem alg2Inv_frame_proc {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg2DetectableCAS N Val vInit)} {g g' : Alg2Ghost N Val} {q : Fin N}
    (hprev : Alg2ProcInv st g q) (hqs : st'.cfg.status q = st.cfg.status q)
    (hqp : st'.cfg.priv q = st.cfg.priv q) (hql : st'.cfg.localVar q = st.cfg.localVar q)
    (hvec : st'.cfg.shared.vec q = st.cfg.shared.vec q)
    (hc1v : g'.c1Ver q = g.c1Ver q) (hc1s : g'.c1Snap q = g.c1Snap q) (hck : g'.curKey q = g.curKey q)
    (hcver : g.cVer ≤ g'.cVer)
    (hmem : ∀ x ∈ g.lin, (st.cfg.status q).opId? = some x.id → x ∈ g'.lin)
    (hback : ∀ x ∈ g'.lin, (st.cfg.status q).opId? = some x.id → x ∈ g.lin)
    (hpre_up : ∀ idq, (st.cfg.status q).opId? = some idq →
      Alg2PreCASProp st g q idq → Alg2PreCASProp st' g' q idq) :
    Alg2ProcInv st' g' q := by
  refine ⟨hc1v ▸ le_trans hprev.1 hcver, ?_⟩
  have hm : ∀ idq, (st.cfg.status q).opId? = some idq → ∀ x ∈ g.lin, x.id = idq → x ∈ g'.lin :=
    fun idq hid x hx hxi => hmem x hx (hxi ▸ hid)
  have hni : ∀ idq, (st.cfg.status q).opId? = some idq → idq ∉ g.lin.map KeyedLinItem.id →
      idq ∉ g'.lin.map KeyedLinItem.id := fun idq hid hnot h => by
    rcases List.mem_map.1 h with ⟨x, hx, hxi⟩; exact hnot (hxi ▸ List.mem_map_of_mem (hback x hx (hxi ▸ hid)))
  cases hsq : st.cfg.status q with
  | idle => simp only [Alg2ProcInv, hsq, hqs] at hprev ⊢
  | crashed opq argq idq =>
      cases argq; have hidq : (st.cfg.status q).opId? = some idq := by simp [hsq, ProcStatus.opId?]
      cases opq <;> simp only [Alg2ProcInv, hsq, hqs] at hprev ⊢
      · rcases hprev.2 with ⟨h1, h2, h3⟩ | ⟨v, x, h1, h2, h3, h4, h5⟩
        · exact Or.inl ⟨hqp ▸ h1, fun hk => hni idq hidq (h2 (hck ▸ hk)), fun k hk =>
            let ⟨x, hx, hid, hxk, hop⟩ := h3 k (hck ▸ hk)
            ⟨x, hm idq hidq x hx hid, hid, hxk, hop⟩⟩
        · exact Or.inr ⟨v, x, hqp ▸ h1, hm idq hidq x h2 h3, h3, h4, h5⟩
      · rcases hprev.2 with ⟨b, x, h1, h2, h3, h4, h5⟩ | ⟨h1, hdisj⟩
        · exact Or.inl ⟨b, x, hqp ▸ h1, hm idq hidq x h2 h3, h3, h4, h5⟩
        · refine Or.inr ⟨hqp ▸ h1, hdisj.elim (fun ⟨ha, hb, hc⟩ => Or.inl
              ⟨fun hk => hni idq hidq (ha (hck ▸ hk)), fun k hk =>
                let ⟨x, hx, hid, hxk, hop, hk1, hp⟩ := hb k (hck ▸ hk)
                ⟨x, hm idq hidq x hx hid, hid, hxk, hop, hk1, hp⟩,
               fun hc1 => by simpa [hqp, hvec] using hc (hqp ▸ hc1)⟩)
            (fun ⟨ha, hb, k, x, hk, hx, hid, hxk, hop, hr, hk1⟩ => Or.inr
              ⟨hqp ▸ ha, by simpa [hqp, hvec] using hb, k, x, hck ▸ hk, hm idq hidq x hx hid, hid, hxk, hop, hr, hk1⟩)⟩
  | running opq argq idq phq =>
      cases argq; have hidq : (st.cfg.status q).opId? = some idq := by simp [hsq, ProcStatus.opId?]
      cases opq with
      | read =>
          simp only [Alg2ProcInv, hsq, hqs] at hprev ⊢; refine ⟨hprev.2.1, ?_⟩; have hp := hprev.2.2
          cases phq with
          | opEntry => exact ⟨hqp ▸ hp.1, hck ▸ hp.2.1, hni idq hidq hp.2.2⟩
          | recEntry => exact False.elim hp
          | body pc => cases pc <;> simp only at hp ⊢ <;> first
              | exact False.elim hp | exact ⟨hqp ▸ hp.1, hck ▸ hp.2.1, hni idq hidq hp.2.2⟩
              | (rcases hp with ⟨h1, tr, x, hk, hx, hid, hxk, hop, hrsp⟩; rw [hqp, hck, hql]
                 exact ⟨h1, tr, x, hk, hm idq hidq x hx hid, hid, hxk, hop, hrsp⟩)
              | (rcases hp with ⟨h1, x, hx, hid, hop, hrsp⟩; rw [hqp, hql]
                 exact ⟨h1, x, hm idq hidq x hx hid, hid, hop, hrsp⟩)
      | cas old new =>
          simp only [Alg2ProcInv, hsq, hqs] at hprev ⊢; refine ⟨hprev.2.1, ?_⟩; have hp := hprev.2.2
          cases phq with
          | recEntry => exact False.elim hp
          | opEntry => exact ⟨hqp ▸ hp.1, hqp ▸ hp.2.1, hck ▸ hp.2.2.1, hni idq hidq hp.2.2.2⟩
          | body pc => cases pc with
            | cReadC => exact ⟨hqp ▸ hp.1, hqp ▸ hp.2.1, hck ▸ hp.2.2.1, hni idq hidq hp.2.2.2⟩
            | cFlipBit =>
                rcases hp with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hpre⟩
                exact ⟨hqp ▸ h1, hqp ▸ h2, hck ▸ h3, hni idq hidq h4, h5, hql ▸ h6, by simpa [hql, hc1s] using h7,
                  by simpa [hql, hc1s] using h8, by simpa [hql, hvec] using h9, hpre_up idq hidq hpre⟩
            | cPersistToggle =>
                rcases hp with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hpre⟩
                exact ⟨hqp ▸ h1, hqp ▸ h2, hck ▸ h3, hni idq hidq h4, h5, hql ▸ h6, by simpa [hql, hc1s] using h7,
                  by simpa [hql, hc1s] using h8, by simpa [hql, hvec] using h9, hpre_up idq hidq hpre⟩
            | cSetCP1 | cExecCAS =>
                rcases hp with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hpre⟩
                exact ⟨hqp ▸ h1, hqp ▸ h2, hck ▸ h3, hni idq hidq h4, h5, hql ▸ h6, by simpa [hql, hc1s] using h7,
                  by simpa [hql, hc1s] using h8, by simpa [hqp, hvec] using h9, by simpa [hql, hqp] using h10,
                  hpre_up idq hidq hpre⟩
            | cSetRes =>
                rcases hp with ⟨h1, h2, k, x, hk, hx, hid, hxk, hop, hrsp, h0, h1p⟩
                exact ⟨hqp ▸ h1, hqp ▸ h2, k, x, hck ▸ hk, hm idq hidq x hx hid, hid, hxk, hop,
                  hql ▸ hrsp, fun h => h0 (hqp ▸ h), fun h => by simpa [hqp, hql, hvec] using h1p (hqp ▸ h)⟩
            | cRet => rcases hp with ⟨h1, x, hx, hid, hop, hrsp⟩
                      exact ⟨by simpa [hqp, hql] using h1, x, hm idq hidq x hx hid, hid, hop, hql ▸ hrsp⟩
            | _ => exact False.elim hp
  | recovering opq argq idq phq =>
      cases argq; have hidq : (st.cfg.status q).opId? = some idq := by simp [hsq, ProcStatus.opId?]
      cases opq with
      | read =>
          simp only [Alg2ProcInv, hsq, hqs] at hprev ⊢; refine ⟨hprev.2.1, ?_⟩; have hp := hprev.2.2
          cases phq with
          | opEntry => exact False.elim hp
          | recEntry => rcases hp with ⟨h1, h2, h3⟩ | ⟨v, x, h1, h2, h3, h4, h5⟩
                        · exact Or.inl ⟨hqp ▸ h1, fun hk => hni idq hidq (h2 (hck ▸ hk)), fun k hk =>
                            let ⟨x, hx, hid, hxk, hop⟩ := h3 k (hck ▸ hk); ⟨x, hm idq hidq x hx hid, hid, hxk, hop⟩⟩
                        · exact Or.inr ⟨v, x, hqp ▸ h1, hm idq hidq x h2 h3, h3, h4, h5⟩
          | body pc => cases pc with
            | rrCheckRes => rcases hp with ⟨h1, h2, h3⟩ | ⟨v, x, h1, h2, h3, h4, h5⟩
                            · exact Or.inl ⟨hqp ▸ h1, fun hk => hni idq hidq (h2 (hck ▸ hk)), fun k hk =>
                                let ⟨x, hx, hid, hxk, hop⟩ := h3 k (hck ▸ hk); ⟨x, hm idq hidq x hx hid, hid, hxk, hop⟩⟩
                            · exact Or.inr ⟨v, x, hqp ▸ h1, hm idq hidq x h2 h3, h3, h4, h5⟩
            | rReadC => exact ⟨hqp ▸ hp.1, fun hk => hni idq hidq (hp.2.1 (hck ▸ hk)), fun k hk =>
                let ⟨x, hx, hid, hxk, hop⟩ := hp.2.2 k (hck ▸ hk); ⟨x, hm idq hidq x hx hid, hid, hxk, hop⟩⟩
            | rSetRes => rcases hp with ⟨h1, tr, x, hk, hx, hid, hxk, hop, hrsp⟩; rw [hqp, hck, hql]
                         exact ⟨h1, tr, x, hk, hm idq hidq x hx hid, hid, hxk, hop, hrsp⟩
            | rRet => rcases hp with ⟨h1, x, hx, hid, hop, hrsp⟩; rw [hqp, hql]
                      exact ⟨h1, x, hm idq hidq x hx hid, hid, hop, hrsp⟩
            | _ => exact False.elim hp
      | cas old new =>
          simp only [Alg2ProcInv, hsq, hqs] at hprev ⊢; refine ⟨hprev.2.1, ?_⟩; have hp := hprev.2.2
          cases phq with
          | opEntry => exact False.elim hp
          | recEntry =>
              rcases hp with ⟨b, x, h1, h2, h3, h4, h5⟩ | ⟨h1, hdisj⟩
              · exact Or.inl ⟨b, x, hqp ▸ h1, hm idq hidq x h2 h3, h3, h4, h5⟩
              · refine Or.inr ⟨hqp ▸ h1, hdisj.elim (fun ⟨ha, hb, hc⟩ => Or.inl
                    ⟨fun hk => hni idq hidq (ha (hck ▸ hk)), fun k hk =>
                       let ⟨x, hx, hid, hxk, hop, hk1, hp'⟩ := hb k (hck ▸ hk)
                       ⟨x, hm idq hidq x hx hid, hid, hxk, hop, hk1, hp'⟩,
                     fun hc1 => by simpa [hqp, hvec] using hc (hqp ▸ hc1)⟩)
                  (fun ⟨ha, hb, k, x, hk, hx, hid, hxk, hop, hr, hk1⟩ => Or.inr
                    ⟨hqp ▸ ha, by simpa [hqp, hvec] using hb, k, x, hck ▸ hk, hm idq hidq x hx hid,
                     hid, hxk, hop, hr, hk1⟩)⟩
          | body pc => cases pc with
            | crCheckRes =>
                rcases hp with ⟨b, x, h1, h2, h3, h4, h5⟩ | ⟨h1, hdisj⟩
                · exact Or.inl ⟨b, x, hqp ▸ h1, hm idq hidq x h2 h3, h3, h4, h5⟩
                · refine Or.inr ⟨hqp ▸ h1, hdisj.elim (fun ⟨ha, hb, hc⟩ => Or.inl
                      ⟨fun hk => hni idq hidq (ha (hck ▸ hk)), fun k hk =>
                         let ⟨x, hx, hid, hxk, hop, hk1, hp'⟩ := hb k (hck ▸ hk)
                         ⟨x, hm idq hidq x hx hid, hid, hxk, hop, hk1, hp'⟩,
                       fun hc1 => by simpa [hqp, hvec] using hc (hqp ▸ hc1)⟩)
                    (fun ⟨ha, hb, k, x, hk, hx, hid, hxk, hop, hr, hk1⟩ => Or.inr
                      ⟨hqp ▸ ha, by simpa [hqp, hvec] using hb, k, x, hck ▸ hk, hm idq hidq x hx hid,
                       hid, hxk, hop, hr, hk1⟩)⟩
            | crCheckCP =>
                rcases hp with ⟨h1, h2, hdisj⟩
                refine ⟨hqp ▸ h1, by simpa [hql, hqp] using h2, hdisj.elim (fun ⟨ha, hb, hc⟩ => Or.inl
                    ⟨fun hk => hni idq hidq (ha (hck ▸ hk)), fun k hk =>
                       let ⟨x, hx, hid, hxk, hop, hk1, hp'⟩ := hb k (hck ▸ hk)
                       ⟨x, hm idq hidq x hx hid, hid, hxk, hop, hk1, hp'⟩,
                     fun hc1 => by simpa [hqp, hvec] using hc (hqp ▸ hc1)⟩)
                  (fun ⟨ha, hb, k, x, hk, hx, hid, hxk, hop, hr, hk1⟩ => Or.inr
                    ⟨hqp ▸ ha, by simpa [hqp, hvec] using hb, k, x, hck ▸ hk, hm idq hidq x hx hid,
                     hid, hxk, hop, hr, hk1⟩)⟩
            | crReadC =>
                rcases hp with ⟨h1, h2, h3, hdisj⟩
                refine ⟨hqp ▸ h1, hqp ▸ h2, by simpa [hql, hqp] using h3, hdisj.elim (fun ⟨ha, hb, hc⟩ => Or.inl
                    ⟨fun hk => hni idq hidq (ha (hck ▸ hk)), fun k hk =>
                       let ⟨x, hx, hid, hxk, hop, hk1, hp'⟩ := hb k (hck ▸ hk)
                       ⟨x, hm idq hidq x hx hid, hid, hxk, hop, hk1, hp'⟩,
                     by simpa [hqp, hvec] using hc⟩)
                  (fun ⟨hb, k, x, hk, hid, hx, hxk, hop, hr, hk1⟩ => Or.inr
                    ⟨by simpa [hqp, hvec] using hb, k, x, hck ▸ hk, hid, hm idq hidq x hx hid,
                     hxk, hop, hr, hk1⟩)⟩
            | crSetResTrue =>
                rcases hp with ⟨h1, h2, h3, k, x, hk, hx, hid, hxk, hop, hr, hk1⟩
                exact ⟨hqp ▸ h1, hqp ▸ h2, by simpa [hqp, hvec] using h3, k, x, hck ▸ hk,
                  hm idq hidq x hx hid, hid, hxk, hop, hr, hk1⟩
            | crRetOk => rcases hp with ⟨b, x, h1, h2, hx, hid, hop, hr⟩
                         exact ⟨b, x, hqp ▸ h1, hql ▸ h2, hm idq hidq x hx hid, hid, hop, hr⟩
            | crRetFail => exact ⟨hqp ▸ hp.1, fun hc1 => by simpa [hqp, hvec] using hp.2.1 (hqp ▸ hc1),
                hck ▸ hp.2.2.1, hni idq hidq hp.2.2.2⟩
            | _ => exact False.elim hp

private theorem alg2Inv_sameMem {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg2DetectableCAS N Val vInit)} {g g' : Alg2Ghost N Val} (p : Fin N) (hinv : Alg2Inv st g)
    (hwf' : WellFormedState (alg2DetectableCAS N Val vInit) st')
    (htime : st.time ≤ st'.time) (hhist : st'.hist = st.hist) (hsh : st'.cfg.shared = st.cfg.shared)
    (hlin : g'.lin = g.lin) (hcver : g'.cVer = g.cVer)
    (hq : ∀ q ≠ p, st'.cfg.priv q = st.cfg.priv q ∧ st'.cfg.localVar q = st.cfg.localVar q ∧
      st'.cfg.status q = st.cfg.status q ∧ g'.c1Ver q = g.c1Ver q ∧ g'.c1Snap q = g.c1Snap q ∧
      g'.firstChange q = g.firstChange q ∧ g'.curKey q = g.curKey q)
    (hcp_p : (st'.cfg.priv p).cp = 0 ∨ (st'.cfg.priv p).cp = 1)
    (hp_eq : g'.c1Ver p = g'.cVer → st'.cfg.shared = g'.c1Snap p ∧ g'.firstChange p = none)
    (hp_lt : g'.c1Ver p < g'.cVer → ∃ tw, g'.firstChange p = some tw ∧
      ∃ w ∈ g'.lin, w.key = (tw, 1, 0) ∧ ∃ neww, w.op = .cas (g'.c1Snap p).val neww ∧
        (g'.c1Snap p).val ≠ neww ∧ w.resp = .casRes true)
    (hproc_p : Alg2ProcInv st' g' p) : Alg2Inv st' g' := by
  refine ⟨hwf', hlin ▸ hinv.lin_sorted, hlin ▸ hinv.lin_nodup, hlin ▸ hinv.lin_stepOK,
    by simpa [hlin, hsh] using hinv.lin_fold,
    (fun item hm => let ⟨hlt, h1, h2, h3, h4, h5, h6, h7⟩ := hinv.lin_items item (hlin ▸ hm)
      ⟨hhist ▸ hlt, by simpa [hhist] using h1, by simpa [hhist] using h2, lt_of_lt_of_le h3 htime,
        lt_of_lt_of_le h4 htime, by simpa [hhist] using h5, h6, h7⟩),
    (fun i hi r hr => by simpa [hlin] using hinv.hist_ok i (hhist ▸ hi) r (by simpa [hhist] using hr)),
    (fun i hi hf => by simpa [hlin] using hinv.hist_fail i (hhist ▸ hi) (by simpa [hhist] using hf)),
    (fun i hi he => by simpa [hhist] using hinv.hist_incomplete i (hhist ▸ hi) (by simpa [hhist] using he)),
    (fun q => by by_cases hqp : q = p; subst q; exact hcp_p; rw [(hq q hqp).1]; exact hinv.priv_cp q),
    (fun q heq => by
      by_cases hqp : q = p; subst q; exact hp_eq heq
      rcases hq q hqp with ⟨_, _, _, hc1v, hc1s, hfcq, _⟩
      have ⟨hs, hf⟩ := hinv.cVer_eq q (by omega)
      exact ⟨hsh.trans (hs.trans hc1s.symm), hfcq.trans hf⟩),
    (fun q hlt => by
      by_cases hqp : q = p; subst q; exact hp_lt hlt
      rcases hq q hqp with ⟨_, _, _, hc1v, hc1s, hfcq, _⟩
      rcases hinv.cVer_lt q (by omega) with ⟨tw, h1, w, hm, hk, nw, ho, hne, hr⟩
      exact ⟨tw, hfcq.trans h1, w, hlin ▸ hm, hk, nw, hc1s ▸ ho, hc1s ▸ hne, hr⟩),
    fun q => by
      by_cases hqp : q = p; subst q; exact hproc_p
      rcases hq q hqp with ⟨hpv, hloc, hst, hc1v, hc1s, hfcq, hck⟩
      exact alg2Inv_frame_proc (hinv.proc_inv q) hst hpv hloc (congrArg (fun x => x.vec q) hsh)
        hc1v hc1s hck (le_of_eq hcver.symm) (fun x hx _ => hlin ▸ hx) (fun x hx _ => hlin ▸ hx)
        fun _ _ hpre => alg2PreCAS_frame hpre hfcq (fun _ h => by simpa [hhist] using h)⟩

private theorem alg2Inv_inv {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg2DetectableCAS N Val vInit)} {g : Alg2Ghost N Val} (hinv : Alg2Inv st g)
    {p : Fin N} {op : CASObjOp Val}
    (hev : execEvent (alg2DetectableCAS N Val vInit) st (.inv p op ()) = some st') :
    ∃ g', Alg2Inv st' g' := by
  have hwf' := execEvent_wellFormed hinv.wf hev
  cases hsp : st.cfg.status p with
  | running _ _ _ _ | crashed _ _ _ | recovering _ _ _ _ => simp [execEvent, hsp] at hev
  | idle =>
      simp only [execEvent, hsp] at hev; injection hev with hev; subst hev
      let g' : Alg2Ghost N Val := { g with curKey := Function.update g.curKey p none }
      have hnotin : st.hist.length ∉ g.lin.map KeyedLinItem.id := fun hm => by
        rcases List.mem_map.1 hm with ⟨x, hx, hid⟩; exact Nat.lt_irrefl _ (hid ▸ (hinv.lin_items x hx).1)
      have hlt_h : ∀ {i}, i < st.hist.length + 1 → i < st.hist.length ∨ i = st.hist.length := fun hi => by omega
      refine ⟨g', hwf', hinv.lin_sorted, hinv.lin_nodup, hinv.lin_stepOK, hinv.lin_fold,
        (fun item hm => let ⟨hlt, h1, h2, h3, h4, h5, h6, h7⟩ := hinv.lin_items item hm
          ⟨by simp; omega, by simpa [List.getElem_append_left hlt] using h1,
           by simpa [List.getElem_append_left hlt] using h2, Nat.lt_succ_of_lt h3, Nat.lt_succ_of_lt h4,
           fun et het => by
             simpa [List.getElem_append_left hlt] using h5 et (by simpa [List.getElem_append_left hlt] using het),
           h6, h7⟩),
        (fun i hi r hr => (hlt_h (by simpa using hi)).elim
          (fun hlt => hinv.hist_ok i hlt r (by simpa [List.getElem_append_left hlt] using hr))
          (fun heq => by subst heq; simp at hr)),
        (fun i hi hf => (hlt_h (by simpa using hi)).elim
          (fun hlt => hinv.hist_fail i hlt (by simpa [List.getElem_append_left hlt] using hf))
          (fun heq => by subst heq; simp at hf)),
        (fun i hi he => (hlt_h (by simpa using hi)).elim
          (fun hlt => by dsimp only at he ⊢; rw [List.getElem_append_left hlt] at he ⊢
                         exact hinv.hist_incomplete i hlt he)
          (fun heq => by subst heq; simp)),
        (fun q => by
          by_cases hqp : q = p
          · subst q; left; dsimp only [alg2DetectableCAS, alg2With]; rw [Function.update_self]
          · dsimp only [alg2DetectableCAS, alg2With]; rw [Function.update_of_ne hqp]; exact hinv.priv_cp q),
        hinv.cVer_eq, hinv.cVer_lt, ?_⟩
      intro q; by_cases hqp : q = p
      · subst q; refine ⟨(hinv.proc_inv p).1, ?_⟩; cases op <;> (
          dsimp only [Alg2ProcInv, alg2DetectableCAS, alg2With, g']
          rw [Function.update_self, Function.update_self, Function.update_self]; simp [hnotin])
      · have hltq : ∀ idq, (st.cfg.status q).opId? = some idq → idq < st.hist.length := fun idq hid => by
          have hsv := hinv.wf.status_valid q; cases hsq' : st.cfg.status q <;>
            simp [hsq', ProcStatus.opId?] at hid hsv <;> (subst hid; exact hsv.1)
        exact alg2Inv_frame_proc (hinv.proc_inv q) (Function.update_of_ne hqp _ _)
          (Function.update_of_ne hqp _ _) (Function.update_of_ne hqp _ _) rfl rfl rfl
          (Function.update_of_ne hqp _ _) le_rfl (fun _ hx _ => hx) (fun _ hx _ => hx)
          fun idq hid hpre => alg2PreCAS_frame hpre rfl fun _ h e he => by
            rw [List.getElem?_append_left (hltq idq hid)] at he; exact h e he

private theorem alg2Inv_crash {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg2DetectableCAS N Val vInit)} {g : Alg2Ghost N Val} (hinv : Alg2Inv st g)
    (hev : execEvent (alg2DetectableCAS N Val vInit) st .crash = some st') : Alg2Inv st' g := by
  have hwf' := execEvent_wellFormed hinv.wf hev
  let st1 : ExecState (alg2DetectableCAS N Val vInit) :=
    { cfg :=
        { st.cfg with
          localVar := fun _ => (alg2DetectableCAS N Val vInit).initLocal,
          status := fun r => match st.cfg.status r with
            | .idle => .idle
            | .running op arg id _ | .crashed op arg id | .recovering op arg id _ => .crashed op arg id },
      hist := st.hist, time := st.time + 1 }
  simp only [execEvent] at hev; injection hev with hst1
  have hst_eq : st1 = st' := by rw [← hst1]; dsimp only [st1]; congr 1; congr 1; funext r; cases st.cfg.status r <;> rfl
  rw [← hst_eq] at hwf' ⊢
  refine ⟨hwf', hinv.lin_sorted, hinv.lin_nodup, hinv.lin_stepOK, hinv.lin_fold,
    (fun item hm => let ⟨hlt, h1, h2, h3, h4, h5, h6, h7⟩ := hinv.lin_items item hm
      ⟨hlt, h1, h2, Nat.lt_succ_of_lt h3, Nat.lt_succ_of_lt h4, h5, h6, h7⟩),
    hinv.hist_ok, hinv.hist_fail, hinv.hist_incomplete, hinv.priv_cp, hinv.cVer_eq, hinv.cVer_lt, ?_⟩
  intro q; have hp := hinv.proc_inv q; refine ⟨hp.1, ?_⟩
  cases hsq : st.cfg.status q with
  | idle => simp [st1, hsq]
  | crashed op arg _ => cases arg; cases op <;> simp only [Alg2ProcInv, st1, hsq] at hp ⊢ <;> exact hp.2
  | running op arg idq ph =>
      cases arg; simp only [Alg2ProcInv, hsq] at hp; cases op with
      | read =>
          simp only [Alg2ReadInv, st1, hsq]; have h2 := hp.2.2; cases ph with
          | recEntry => exact False.elim h2
          | opEntry => exact Or.inl ⟨h2.1, fun _ => h2.2.2, fun k hk => by rw [h2.2.1] at hk; cases hk⟩
          | body pc => cases pc with
            | rReadC => exact Or.inl ⟨h2.1, fun _ => h2.2.2, fun k hk => by rw [h2.2.1] at hk; cases hk⟩
            | rSetRes => rcases h2 with ⟨hres, tr, x, hk, hxm, hid, hkey, hop, _⟩
                         exact Or.inl ⟨hres, (fun h => by rw [hk] at h; cases h), (fun k hk' => by
                           rw [hk, Option.some.injEq] at hk'; subst hk'; exact ⟨x, hxm, hid, hkey, hop⟩)⟩
            | rRet => rcases h2 with ⟨hres, x, hxm, hid, hop, hrsp⟩
                      exact Or.inr ⟨_, x, hres, hxm, hid, hop, hrsp⟩
            | _ => exact False.elim h2
      | cas old new =>
          simp only [Alg2CASCrashedInv, st1, hsq]; have h2 := hp.2.2; cases ph with
          | recEntry => exact False.elim h2
          | opEntry =>
              exact Or.inr ⟨h2.2.1, Or.inl ⟨(fun _ => h2.2.2.2), (fun k hk => by rw [h2.2.2.1] at hk; cases hk),
                (fun h1 => by rw [h2.1] at h1; cases h1)⟩⟩
          | body pc => cases pc with
            | cReadC =>
                exact Or.inr ⟨h2.2.1, Or.inl ⟨(fun _ => h2.2.2.2), (fun k hk => by rw [h2.2.2.1] at hk; cases hk),
                  (fun h1 => by rw [h2.1] at h1; cases h1)⟩⟩
            | cFlipBit | cPersistToggle | cSetCP1 =>
                exact Or.inr ⟨h2.2.1, Or.inl ⟨(fun _ => h2.2.2.2.1), (fun k hk => by rw [h2.2.2.1] at hk; cases hk),
                  (fun h1 => by rw [h2.1] at h1; cases h1)⟩⟩
            | cExecCAS =>
                exact Or.inr ⟨h2.2.1, Or.inl ⟨(fun _ => h2.2.2.2.1), (fun k hk => by rw [h2.2.2.1] at hk; cases hk),
                  (fun _ => h2.2.2.2.2.2.2.2.2.1)⟩⟩
            | cSetRes =>
                rcases h2 with ⟨hres, hcp, k, x, hk, hxm, hid, hkey, hop, hrsp, hc0, hc1⟩
                rcases hcp with h0 | h1
                · exact Or.inr ⟨hres, Or.inl ⟨(fun h => by rw [hk] at h; cases h), (fun k' hk' => by
                      rw [hk, Option.some.injEq] at hk'; subst hk'; exact ⟨x, hxm, hid, hkey, hop, hc0 h0⟩),
                      (fun hc1' => by rw [h0] at hc1'; cases hc1')⟩⟩
                · rcases hc1 h1 with ⟨hk1, hcr, hrd⟩ | ⟨hk1, hpres, hcr, hrd⟩
                  · exact Or.inr ⟨hres, Or.inr ⟨h1, hrd, k, x, hk, hxm, hid, hkey, hop, hcr ▸ hrsp, hk1⟩⟩
                  · exact Or.inr ⟨hres, Or.inl ⟨(fun h => by rw [hk] at h; cases h), (fun k' hk' => by
                        rw [hk, Option.some.injEq] at hk'; subst hk'; exact ⟨x, hxm, hid, hkey, hop, hk1, hpres⟩),
                        (fun _ => hrd)⟩⟩
            | cRet => rcases h2 with ⟨hres, x, hxm, hid, hop, hrsp⟩; exact Or.inl ⟨_, x, hres, hxm, hid, hop, hrsp⟩
            | _ => exact False.elim h2
  | recovering op arg idq ph =>
      cases arg; simp only [Alg2ProcInv, hsq] at hp; cases op with
      | read =>
          simp only [Alg2ReadInv, st1, hsq]; have h2 := hp.2.2; cases ph with
          | opEntry => exact False.elim h2
          | recEntry => exact h2
          | body pc => cases pc with
            | rrCheckRes => exact h2
            | rReadC => exact Or.inl h2
            | rSetRes => rcases h2 with ⟨hres, tr, x, hk, hxm, hid, hkey, hop, _⟩
                         exact Or.inl ⟨hres, (fun h => by rw [hk] at h; cases h), (fun k hk' => by
                           rw [hk, Option.some.injEq] at hk'; subst hk'; exact ⟨x, hxm, hid, hkey, hop⟩)⟩
            | rRet =>
                rcases h2 with ⟨hres, x, hxm, hid, hop, hrsp⟩
                exact Or.inr ⟨_, x, hres, hxm, hid, hop, hrsp⟩
            | _ => exact False.elim h2
      | cas old new =>
          simp only [Alg2CASCrashedInv, st1, hsq]; have h2 := hp.2.2; cases ph with
          | opEntry => exact False.elim h2
          | recEntry => exact h2
          | body pc => cases pc with
            | crCheckRes => exact h2
            | crCheckCP => exact Or.inr ⟨h2.1, h2.2.2⟩
            | crReadC => exact Or.inr ⟨h2.1, h2.2.2.2.elim
                (fun ⟨ha, hb, hc⟩ => Or.inl ⟨ha, hb, fun _ => hc⟩)
                (fun ⟨hb, k, x, hk, hid, hx, hkey, hop, hr, hk1⟩ =>
                  Or.inr ⟨h2.2.1, hb, k, x, hk, hx, hid, hkey, hop, hr, hk1⟩)⟩
            | crSetResTrue => exact Or.inr ⟨h2.1, Or.inr h2.2⟩
            | crRetOk => rcases h2 with ⟨b, x, hres, _, hxm, hid, hop, hrsp⟩
                         exact Or.inl ⟨b, x, hres, hxm, hid, hop, hrsp⟩
            | crRetFail =>
                exact Or.inr ⟨h2.1, Or.inl ⟨(fun _ => h2.2.2.2),
                  (fun k hk => by rw [h2.2.2.1] at hk; cases hk), h2.2.1⟩⟩
            | _ => exact False.elim h2

private theorem alg2Inv_recover {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg2DetectableCAS N Val vInit)} {g : Alg2Ghost N Val} (hinv : Alg2Inv st g)
    {p : Fin N} (hev : execEvent (alg2DetectableCAS N Val vInit) st (.recover p) = some st') : Alg2Inv st' g := by
  have hwf' := execEvent_wellFormed hinv.wf hev
  cases hsp : st.cfg.status p with
  | idle | running _ _ _ _ | recovering _ _ _ _ => simp [execEvent, hsp] at hev
  | crashed op arg opId =>
      cases arg; simp only [execEvent, hsp] at hev; injection hev with hev; subst hev
      refine alg2Inv_sameMem p hinv hwf' (Nat.le_succ _) rfl rfl rfl rfl (fun _ h =>
        ⟨rfl, Function.update_of_ne h _ _, Function.update_of_ne h _ _, rfl, rfl, rfl, rfl⟩)
        (hinv.priv_cp p) (fun h => hinv.cVer_eq p h) (fun h => hinv.cVer_lt p h)
        ⟨(hinv.proc_inv p).1, by have hp := (hinv.proc_inv p).2; cases op <;> (
          dsimp only [Alg2ProcInv]; rw [Function.update_self]; simp only [hsp] at hp
          exact ⟨(fun h => by cases h), hp⟩)⟩

private theorem alg2Inv_ret {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st : ExecState (alg2DetectableCAS N Val vInit)} {g : Alg2Ghost N Val}
    (hinv : Alg2Inv st g) {p : Fin N} {opId : ℕ} (hop : (st.cfg.status p).opId? = some opId)
    (hlt_id : opId < st.hist.length) (out : RecOutcome (CASObjResp Val))
    (hout : match out with
      | .ok r => ∃ item ∈ g.lin, item.id = opId ∧ item.resp = r | .fail => opId ∉ g.lin.map KeyedLinItem.id) :
    let st' : ExecState (alg2DetectableCAS N Val vInit) :=
      { cfg := { st.cfg with status := Function.update st.cfg.status p .idle }
        hist := st.hist.set opId { st.hist[opId]'hlt_id with outcome := some out, endTime := some (st.time + 1) }
        time := st.time + 1 }
    WellFormedState (alg2DetectableCAS N Val vInit) st' → Alg2Inv st' g := by
  intro st' hwf'
  have hne : ∀ i ≠ opId, ∀ h1 h2, st'.hist[i]'h1 = st.hist[i]'h2 := fun _ h _ _ => by dsimp [st']; simp [h.symm]
  have hqne : ∀ i ≠ opId, st'.hist[i]? = st.hist[i]? := fun _ h => by dsimp [st']; simp [h.symm]
  refine ⟨hwf', hinv.lin_sorted, hinv.lin_nodup, hinv.lin_stepOK, hinv.lin_fold,
    ?_, ?_, ?_, ?_, hinv.priv_cp, hinv.cVer_eq, hinv.cVer_lt, ?_⟩
  · intro item hm; rcases hinv.lin_items item hm with ⟨hlt, h1, h2, h3, h4, h5, h6, h7⟩
    have hlt' : item.id < st'.hist.length := by simpa [st'] using hlt
    refine ⟨hlt',
      (by by_cases heq : item.id = opId
          · subst heq; simpa [st'] using h1
          · simpa [st', hne _ heq hlt' hlt] using h1),
      (by by_cases heq : item.id = opId
          · subst heq; simpa [st'] using h2
          · simpa [st', hne _ heq hlt' hlt] using h2),
      Nat.lt_succ_of_lt h3, Nat.lt_succ_of_lt h4, ?_, h6, h7⟩
    intro et het; by_cases heq : item.id = opId
    · subst heq; simp only [st', List.getElem_set_self, Option.some.injEq] at het ⊢
      rcases het with rfl; refine ⟨Nat.lt_succ_of_lt h3, ?_⟩; cases out with
      | fail => exact False.elim (hout (List.mem_map_of_mem hm))
      | ok r => rcases hout with ⟨x, hxm, hxid, hxr⟩
                rw [keyed_mem_eq_of_id_nodup hinv.lin_nodup hm hxm hxid.symm, hxr]; rfl
    · simpa [hne item.id heq hlt' hlt] using h5 et (by simpa [hne item.id heq hlt' hlt] using het)
  · intro i hi r hr; by_cases heq : i = opId
    · subst heq; simp only [st', List.getElem_set_self] at hr; cases out <;> [cases hr; (cases hr; exact hout)]
    · have hi' : i < st.hist.length := by simpa [st'] using hi
      rw [hne i heq hi hi'] at hr; exact hinv.hist_ok i hi' r hr
  · intro i hi hf; by_cases heq : i = opId
    · subst heq; simp only [st', List.getElem_set_self] at hf; cases out <;> [exact hout; cases hf]
    · have hi' : i < st.hist.length := by simpa [st'] using hi
      rw [hne i heq hi hi'] at hf; exact hinv.hist_fail i hi' hf
  · intro i hi he; by_cases heq : i = opId; subst heq; simp [st'] at he
    have hi' : i < st.hist.length := by simpa [st'] using hi
    rw [hne i heq hi hi'] at he ⊢; exact hinv.hist_incomplete i hi' he
  · intro q; by_cases hqp : q = p; subst q; exact ⟨(hinv.proc_inv p).1, by simp [st', Function.update_self]⟩
    have hidq : ∀ idq, (st.cfg.status q).opId? = some idq → idq ≠ opId :=
      fun _ hid heq => hqp (alg2_opId?_inj hinv.wf hid (heq ▸ hop))
    exact alg2Inv_frame_proc (hinv.proc_inv q) (Function.update_of_ne hqp _ _) rfl rfl rfl rfl rfl rfl le_rfl
      (fun _ hx _ => hx) (fun _ hx _ => hx)
      fun idq hid hpre => alg2PreCAS_frame hpre rfl fun _ h e he => by
        rw [hqne idq (hidq idq hid)] at he; exact h e he

private theorem id_nodup_eraseById {Op Resp : Type} (tid : ℕ)
    (l : List (KeyedLinItem Op Resp)) (hnd : (l.map KeyedLinItem.id).Nodup) :
    ((eraseById tid l).map KeyedLinItem.id).Nodup := by
  induction l with
  | nil => simp [eraseById]
  | cons y ys ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd; unfold eraseById; split_ifs
      · exact ih hnd.2
      · simp only [List.map_cons, List.nodup_cons]; refine ⟨?_, ih hnd.2⟩
        intro hmem; rcases List.mem_map.1 hmem with ⟨z, hz, hid⟩
        exact hnd.1 (hid ▸ List.mem_map_of_mem ((mem_eraseById_iff tid z ys).1 hz).1)

private theorem alg2Inv_insert_pres_end {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st : ExecState (alg2DetectableCAS N Val vInit)} {g : Alg2Ghost N Val}
    (hinv : Alg2Inv st g) {p : Fin N} (item : KeyedLinItem (CASObjOp Val) (CASObjResp Val))
    (hkey : item.key = (st.time, 0, 0)) (hpres : CASStatePres item)
    (hstep_ok : (casStep st.cfg.shared.val item.op).2 = item.resp)
    (hlt_id : item.id < st.hist.length) (hop_id : st.hist[item.id].op = item.op)
    (hend_id : st.hist[item.id].endTime = none) (hinvt : st.hist[item.id].invTime < st.time)
    (herase : ∀ x ∈ g.lin, x.id = item.id → CASStatePres x) (hact : (st.cfg.status p).opId? = some item.id) :
    let l₁ := eraseById item.id g.lin
    let lin' := insertKeyed item l₁
    ∀ (st' : ExecState (alg2DetectableCAS N Val vInit)) (g' : Alg2Ghost N Val),
      WellFormedState (alg2DetectableCAS N Val vInit) st' →
      st'.time = st.time + 1 → st'.hist = st.hist → st'.cfg.shared = st.cfg.shared →
      (st'.cfg.priv p).cp = 0 ∨ (st'.cfg.priv p).cp = 1 →
      (∀ q ≠ p, st'.cfg.priv q = st.cfg.priv q ∧ st'.cfg.localVar q = st.cfg.localVar q ∧
        st'.cfg.status q = st.cfg.status q) →
      g' = { g with lin := lin', curKey := Function.update g.curKey p (some (st.time, 0, 0)) } →
      Alg2ProcInv st' g' p → Alg2Inv st' g' := by
  intro l₁ lin' st' g' hwf' htime hhist hsh hcp_p hq hg' hproc_p; subst hg'
  have hlt_all : ∀ y ∈ l₁, LinKey.Lt y.key item.key := fun y hy =>
    Or.inl (hkey ▸ (hinv.lin_items y ((mem_eraseById_iff item.id y g.lin).1 hy).1).2.2.2.1)
  have heq_app : lin' = l₁ ++ [item] := insertKeyed_eq_append item l₁ hlt_all
  have he1 := casSeqStepOK_erase_pres vInit item.id g.lin hinv.lin_stepOK herase
  have he2 : CASSeqStepOK vInit lin' ∧ casFold vInit lin' = st.cfg.shared.val := by
    rw [heq_app]; have hs := casSeqStepOK_append vInit l₁ item he1.1 (by rw [he1.2, hinv.lin_fold]; exact hstep_ok)
    exact ⟨hs.1, hs.2.trans (by rw [he1.2, hinv.lin_fold]; exact casStep_pres _ hpres hstep_ok)⟩
  have hkeep : ∀ w ∈ g.lin, w.key.2.1 = 1 → w ∈ lin' := fun w hw hw1 => by
    have hwin := (hinv.lin_items w hw).2.2.2.2.2.2.1 hw1
    have hne : w.id ≠ item.id := fun h => cas_win_not_pres hwin.2 (herase w hw h)
    rw [mem_insertKeyed_iff, mem_eraseById_iff]; exact Or.inr ⟨hw, hne⟩
  refine ⟨hwf', insertKeyed_sorted item (eraseById_sorted item.id hinv.lin_sorted)
      (fun y hy heq => by have := hlt_all y hy; rw [heq] at this; exact linKey_not_lt_self _ this),
    id_nodup_insertKeyed_erase item g.lin hinv.lin_nodup, he2.1, hsh ▸ he2.2,
    ?_, ?_, ?_, (fun i hi => by
      have hi' : i < st.hist.length := hhist ▸ hi
      simp only [hhist] at hi ⊢; exact hinv.hist_incomplete i hi'),
    (fun q => by by_cases hqp : q = p; subst q; exact hcp_p; rw [(hq q hqp).1]; exact hinv.priv_cp q),
    (fun q heq => by have ⟨hs, hf⟩ := hinv.cVer_eq q heq; exact ⟨hsh.trans hs, hf⟩),
    (fun q hlt => by
      rcases hinv.cVer_lt q hlt with ⟨tw, h1, w, hm, hk, nw, ho, hne, hr⟩
      exact ⟨tw, h1, w, hkeep w hm (by simp [hk]), hk, nw, ho, hne, hr⟩), ?_⟩
  · intro x hx; rw [mem_insertKeyed_iff, mem_eraseById_iff] at hx; rcases hx with rfl | ⟨hx, _⟩
    · refine ⟨hhist ▸ hlt_id, (by simp only [hhist]; exact hop_id),
        (by simp only [hhist, hkey]; exact hinvt), (by simp [htime, hkey]), (by simp [htime, hkey]),
        (fun et het => by simp only [hhist] at het; rw [hend_id] at het; cases het),
        (fun h1 => by simp [hkey] at h1), (fun _ => hpres)⟩
    · rcases hinv.lin_items x hx with ⟨hlt, h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨hhist ▸ hlt, (by simp only [hhist]; exact h1), (by simp only [hhist]; exact h2),
        (by omega), (by omega), (fun et het => by simp only [hhist] at het ⊢; exact h5 et het), h6, h7⟩
  · intro i hi r hr
    have hi' : i < st.hist.length := hhist ▸ hi
    simp only [hhist] at hr
    have hne : i ≠ item.id := fun heq => by
      subst heq; rw [hinv.hist_incomplete item.id hi' hend_id] at hr; cases hr
    rcases hinv.hist_ok i hi' r hr with ⟨x, hxm, hxid, hxr⟩
    exact ⟨x, (by rw [mem_insertKeyed_iff, mem_eraseById_iff]; exact Or.inr ⟨hxm, hxid.symm ▸ hne⟩), hxid, hxr⟩
  · intro i hi hf hm
    have hi' : i < st.hist.length := hhist ▸ hi
    simp only [hhist] at hf
    rcases List.mem_map.1 hm with ⟨x, hx, hid⟩
    rw [mem_insertKeyed_iff, mem_eraseById_iff] at hx; rcases hx with hxi | ⟨hx, _⟩
    · rw [hxi] at hid; subst hid; rw [hinv.hist_incomplete item.id hi' hend_id] at hf; cases hf
    · exact hinv.hist_fail i hi' hf (hid ▸ List.mem_map_of_mem hx)
  · intro q; by_cases hqp : q = p; subst q; exact hproc_p
    rcases hq q hqp with ⟨hpv, hloc, hst⟩
    have hne_id : ∀ x : KeyedLinItem (CASObjOp Val) (CASObjResp Val),
        (st.cfg.status q).opId? = some x.id → x.id ≠ item.id := fun x hid heq =>
      hqp (alg2_opId?_inj hinv.wf hid (heq ▸ hact))
    exact alg2Inv_frame_proc (hinv.proc_inv q) hst hpv hloc (congrArg (fun x => x.vec q) hsh)
      rfl rfl (Function.update_of_ne hqp _ _) le_rfl
      (fun x hx hid => by rw [mem_insertKeyed_iff, mem_eraseById_iff]; exact Or.inr ⟨hx, hne_id x hid⟩)
      (fun x hx hid => by rw [mem_insertKeyed_iff, mem_eraseById_iff] at hx; rcases hx with hxi | ⟨hx, _⟩
                          · exact False.elim (hne_id x hid (congrArg KeyedLinItem.id hxi))
                          · exact hx)
      (fun _ _ hpre => alg2PreCAS_frame hpre rfl (fun _ h => by simpa [hhist] using h))

private theorem alg2Inv_erase_ret {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st : ExecState (alg2DetectableCAS N Val vInit)} {g : Alg2Ghost N Val}
    (hinv : Alg2Inv st g) {p : Fin N} {opId : ℕ}
    (hlt_id : opId < st.hist.length) (hend_id : st.hist[opId].endTime = none)
    (herase : ∀ x ∈ g.lin, x.id = opId → CASStatePres x) (hact : (st.cfg.status p).opId? = some opId) :
    let lin' := eraseById opId g.lin
    ∀ (st' : ExecState (alg2DetectableCAS N Val vInit)) (g' : Alg2Ghost N Val),
      WellFormedState (alg2DetectableCAS N Val vInit) st' →
      st'.time = st.time + 1 → st'.hist = st.hist → st'.cfg.shared = st.cfg.shared →
      (st'.cfg.priv p).cp = 0 ∨ (st'.cfg.priv p).cp = 1 →
      (∀ q ≠ p, st'.cfg.priv q = st.cfg.priv q ∧ st'.cfg.localVar q = st.cfg.localVar q ∧
        st'.cfg.status q = st.cfg.status q) →
      g' = { g with lin := lin', curKey := Function.update g.curKey p none } →
      Alg2ProcInv st' g' p → Alg2Inv st' g' := by
  intro lin' st' g' hwf' htime hhist hsh hcp_p hq hg' hproc_p; subst hg'
  have he := casSeqStepOK_erase_pres vInit opId g.lin hinv.lin_stepOK herase
  have hkeep : ∀ w ∈ g.lin, w.key.2.1 = 1 → w ∈ lin' := fun w hw hw1 => by
    have hwin := (hinv.lin_items w hw).2.2.2.2.2.2.1 hw1
    rw [mem_eraseById_iff]; exact ⟨hw, fun h => cas_win_not_pres hwin.2 (herase w hw h)⟩
  refine ⟨hwf', eraseById_sorted opId hinv.lin_sorted,
    id_nodup_eraseById opId g.lin hinv.lin_nodup, he.1, by rw [he.2, hinv.lin_fold, hsh],
    ?_, ?_, ?_, (fun i hi => by
      have hi' : i < st.hist.length := hhist ▸ hi
      simp only [hhist] at hi ⊢; exact hinv.hist_incomplete i hi'),
    (fun q => by by_cases hqp : q = p; subst q; exact hcp_p; rw [(hq q hqp).1]; exact hinv.priv_cp q),
    (fun q heq => by have ⟨hs, hf⟩ := hinv.cVer_eq q heq; exact ⟨hsh.trans hs, hf⟩),
    (fun q hlt => by
      rcases hinv.cVer_lt q hlt with ⟨tw, h1, w, hm, hk, nw, ho, hne, hr⟩
      exact ⟨tw, h1, w, hkeep w hm (by simp [hk]), hk, nw, ho, hne, hr⟩), ?_⟩
  · intro x hx; rw [mem_eraseById_iff] at hx
    rcases hinv.lin_items x hx.1 with ⟨hlt, h1, h2, h3, h4, h5, h6, h7⟩
    exact ⟨hhist ▸ hlt, (by simp only [hhist]; exact h1), (by simp only [hhist]; exact h2),
      (by omega), (by omega), (fun et het => by simp only [hhist] at het ⊢; exact h5 et het), h6, h7⟩
  · intro i hi r hr
    have hi' : i < st.hist.length := hhist ▸ hi
    simp only [hhist] at hr
    have hne : i ≠ opId := fun h => by
      subst h; rw [hinv.hist_incomplete i hi' hend_id] at hr; cases hr
    rcases hinv.hist_ok i hi' r hr with ⟨x, hxm, hxid, hxr⟩
    exact ⟨x, (by rw [mem_eraseById_iff]; exact ⟨hxm, hxid.symm ▸ hne⟩), hxid, hxr⟩
  · intro i hi hf hm
    have hi' : i < st.hist.length := hhist ▸ hi
    simp only [hhist] at hf
    rcases List.mem_map.1 hm with ⟨x, hx, hid⟩
    rw [mem_eraseById_iff] at hx; exact hinv.hist_fail i hi' hf (hid ▸ List.mem_map_of_mem hx.1)
  · intro q; by_cases hqp : q = p; subst q; exact hproc_p
    rcases hq q hqp with ⟨hpv, hloc, hst⟩
    exact alg2Inv_frame_proc (hinv.proc_inv q) hst hpv hloc (congrArg (fun x => x.vec q) hsh)
      rfl rfl (Function.update_of_ne hqp _ _) le_rfl
      (fun x hx hid => by rw [mem_eraseById_iff]; exact ⟨hx, fun h => hqp (alg2_opId?_inj hinv.wf hid (h ▸ hact))⟩)
      (fun x hx _ => by rw [mem_eraseById_iff] at hx; exact hx.1)
      fun _ _ hpre => alg2PreCAS_frame hpre rfl fun _ h => by simpa [hhist] using h

private theorem alg2Inv_rReadC {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st : ExecState (alg2DetectableCAS N Val vInit)} {g : Alg2Ghost N Val}
    (hinv : Alg2Inv st g) {p : Fin N} {opId : ℕ} (isRec : Bool)
    (hrec_id : if isRec = true then st.cfg.status p = .recovering .read () opId (.body .rReadC)
      else ∃ ph, st.cfg.status p = .running .read () opId ph ∧ (ph = .opEntry ∨ ph = .body .rReadC)) :
    let st' : ExecState (alg2DetectableCAS N Val vInit) :=
      { cfg :=
          { st.cfg with
            localVar := Function.update st.cfg.localVar p
              ({ (st.cfg.localVar p : Alg2Local N Val) with rval := st.cfg.shared.val } :
                (alg2DetectableCAS N Val vInit).Local),
            status := Function.update st.cfg.status p
              (if isRec = true then .recovering .read () opId (.body .rSetRes)
               else .running .read () opId (.body .rSetRes)) }
        hist := st.hist, time := st.time + 1 }
    WellFormedState (alg2DetectableCAS N Val vInit) st' → ∃ g', Alg2Inv st' g' := by
  intro st' hwf'
  let item : KeyedLinItem (CASObjOp Val) (CASObjResp Val) :=
    ⟨(st.time, 0, 0), opId, .read, .readVal st.cfg.shared.val⟩
  let g' : Alg2Ghost N Val :=
    { g with lin := insertKeyed item (eraseById opId g.lin),
             curKey := Function.update g.curKey p (some (st.time, 0, 0)) }
  have hact : (st.cfg.status p).opId? = some opId := by
    cases isRec <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrec_id
    · rcases hrec_id with ⟨_, hsp, _⟩; simp [hsp, ProcStatus.opId?]
    · simp [hrec_id, ProcStatus.opId?]
  have ⟨hlt_id, hop_id, hend_id⟩ :
      ∃ hlt : opId < st.hist.length, st.hist[opId].op = .read ∧ st.hist[opId].endTime = none := by
    have hsv := hinv.wf.status_valid p; cases isRec <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrec_id
    · rcases hrec_id with ⟨_, hsp, _⟩; simp only [hsp] at hsv; exact ⟨hsv.1, hsv.2.2.1, hsv.2.2.2⟩
    · simp only [hrec_id] at hsv; exact ⟨hsv.1, hsv.2.2.1, hsv.2.2.2⟩
  have ⟨hres_p, herase⟩ :
      (st.cfg.priv p).result = none ∧ ∀ x ∈ g.lin, x.id = opId → CASStatePres x := by
    have hp := hinv.proc_inv p; cases isRec <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrec_id
    · rcases hrec_id with ⟨_, hsp, hph⟩; simp only [Alg2ProcInv, hsp] at hp
      have hn : (st.cfg.priv p).result = none ∧ opId ∉ g.lin.map KeyedLinItem.id := by
        rcases hph with rfl | rfl <;> exact ⟨hp.2.2.1, hp.2.2.2.2⟩
      exact ⟨hn.1, fun x hx hid => False.elim (hn.2 (hid ▸ List.mem_map_of_mem hx))⟩
    · simp only [Alg2ProcInv, hrec_id] at hp
      refine ⟨hp.2.2.1, fun x hx hid => ?_⟩
      by_cases hck : g.curKey p = none
      · exact False.elim (hp.2.2.2.1 hck (hid ▸ List.mem_map_of_mem hx))
      · obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hck
        rcases hp.2.2.2.2 k hk with ⟨y, hym, hyid, _, hyop⟩
        have hxop : x.op = .read :=
          (congrArg KeyedLinItem.op (keyed_mem_eq_of_id_nodup hinv.lin_nodup hx hym
            (hid.trans hyid.symm))).trans hyop
        simp [CASStatePres, hxop]
  refine ⟨g', alg2Inv_insert_pres_end hinv item rfl trivial (by simp [item, casStep])
    hlt_id hop_id hend_id (hinv.wf.hist_valid opId hlt_id).2.1 herase hact st' g' hwf' rfl rfl rfl
    (hinv.priv_cp p) (fun _ hr => ⟨rfl, Function.update_of_ne hr _ _, Function.update_of_ne hr _ _⟩) rfl ?_⟩
  refine ⟨(hinv.proc_inv p).1, ?_⟩
  cases isRec <;> (
    dsimp only [Alg2ProcInv, st', g', alg2DetectableCAS, alg2With]
    erw [Function.update_self]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ⟨(fun h => by cases h), hres_p, st.time, item, Function.update_self _ _ _,
      (mem_insertKeyed_iff _ _ _).2 (Or.inl rfl), rfl, rfl, rfl, by simp [item, Function.update_self]⟩)

private theorem alg2Inv_step_read {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg2DetectableCAS N Val vInit)} {g : Alg2Ghost N Val}
    (hinv : Alg2Inv st g) {p : Fin N} {opId : ℕ} {ph : Alg2Phase}
    (hsp : st.cfg.status p = .running .read () opId ph)
    (hev : execEvent (alg2DetectableCAS N Val vInit) st (.step p) = some st') : ∃ g', Alg2Inv st' g' := by
  have hwf' := execEvent_wellFormed hinv.wf hev; have hprev := hinv.proc_inv p; simp only [Alg2ProcInv, hsp] at hprev
  have hsv := hinv.wf.status_valid p; simp only [hsp] at hsv; rcases hprev.2 with ⟨hne_rec, hp2⟩
  rcases ph with _ | _ | pc
  · simp only [execEvent, hsp, applyStepAction, alg2DetectableCAS, alg2With, alg2OpInitPC, alg2OpStep,
      liftAlg2Action] at hev; injection hev with hev; subst hev
    exact alg2Inv_rReadC hinv false ⟨.opEntry, hsp, Or.inl rfl⟩ hwf'
  · exact False.elim (hne_rec rfl)
  · cases pc with
    | rReadC =>
        simp only [execEvent, hsp, applyStepAction, alg2DetectableCAS, alg2With, alg2OpStep, liftAlg2Action] at hev
        injection hev with hev; subst hev; exact alg2Inv_rReadC hinv false ⟨.body .rReadC, hsp, Or.inr rfl⟩ hwf'
    | rSetRes =>
        rcases hp2 with ⟨_, tr, item, hk, hmem, hid, hkey, hop, hrsp⟩
        simp only [execEvent, hsp, applyStepAction, alg2DetectableCAS, alg2With, alg2OpStep,
          liftAlg2Action, Function.update_eq_self] at hev; injection hev with hev; subst hev
        refine ⟨g, alg2Inv_sameMem p hinv hwf' (Nat.le_succ _) rfl rfl rfl rfl
          (fun _ h => ⟨Function.update_of_ne h _ _, rfl, Function.update_of_ne h _ _, rfl, rfl, rfl, rfl⟩)
          (by simp [Function.update_self]; exact hinv.priv_cp p) (hinv.cVer_eq p) (hinv.cVer_lt p)
          ⟨hprev.1, by
            dsimp only [Alg2ProcInv]; erw [Function.update_self]
            exact ⟨(fun h => by cases h), by simp [Function.update_self], item, hmem, hid, hop, hrsp⟩⟩⟩
    | rRet =>
        rcases hp2 with ⟨_, item, hmem, hid, _, hrsp⟩
        simp only [execEvent, hsp, applyStepAction, alg2DetectableCAS, alg2With, alg2OpStep, liftAlg2Action,
          List.getElem?_eq_getElem hsv.1] at hev; injection hev with hev; subst hev
        exact ⟨g, alg2Inv_ret hinv (by simp [hsp, ProcStatus.opId?]) hsv.1
          (.ok (.readVal (st.cfg.localVar p).rval)) ⟨item, hmem, hid, hrsp⟩ hwf'⟩
    | _ => exact False.elim hp2

private theorem alg2Inv_cExecCAS_win {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg2DetectableCAS N Val vInit)} {g : Alg2Ghost N Val}
    (hinv : Alg2Inv st g) {p : Fin N} {old new : Val} {opId : ℕ}
    (hsp : st.cfg.status p = .running (.cas old new) () opId (.body .cExecCAS))
    (hcp1 : (st.cfg.priv p).cp = 1) (hres : (st.cfg.priv p).result = none) (hnotin : opId ∉ g.lin.map KeyedLinItem.id)
    (hne : old ≠ new) (hcval : (st.cfg.localVar p).cval = old)
    (_hrd : (st.cfg.priv p).rd = !st.cfg.shared.vec p) (hfb : (st.cfg.localVar p).flipBit = (st.cfg.priv p).rd)
    (hwin : st.cfg.shared.val = (st.cfg.localVar p).cval ∧
      (List.finRange N).all (fun i => st.cfg.shared.vec i == (st.cfg.localVar p).cvec i) = true)
    (hev : execEvent (alg2DetectableCAS N Val vInit) st (.step p) = some st') :
    ∃ g', Alg2Inv st' g' := by
  have hwf' := execEvent_wellFormed hinv.wf hev; have hsv := hinv.wf.status_valid p; simp only [hsp] at hsv
  have hvec_eq : ∀ i, st.cfg.shared.vec i = (st.cfg.localVar p).cvec i := fun i => by
    have := List.all_eq_true.1 hwin.2 i (List.mem_finRange i); simpa using this
  simp only [execEvent, hsp, applyStepAction, alg2DetectableCAS, alg2With, alg2OpStep, hwin, and_self, ite_true,
    liftAlg2Action] at hev; injection hev with hev; subst hev
  let item : KeyedLinItem (CASObjOp Val) (CASObjResp Val) := ⟨(st.time, 1, 0), opId, .cas old new, .casRes true⟩
  let g' : Alg2Ghost N Val :=
    { lin := insertKeyed item g.lin, cVer := g.cVer + 1, c1Ver := g.c1Ver, c1Snap := g.c1Snap,
      firstChange := fun q => if g.c1Ver q = g.cVer then some st.time else g.firstChange q,
      curKey := Function.update g.curKey p (some (st.time, 1, 0)) }
  have hlt_all : ∀ y ∈ g.lin, LinKey.Lt y.key item.key := fun y hy => Or.inl (hinv.lin_items y hy).2.2.2.1
  have heq_app : g'.lin = g.lin ++ [item] := insertKeyed_eq_append item g.lin hlt_all
  have hstep : CASSeqStepOK vInit g'.lin ∧ casFold vInit g'.lin = new := by
    rw [heq_app]
    have ⟨h1, h2⟩ := casSeqStepOK_append vInit g.lin item hinv.lin_stepOK
      (by simp only [item, casStep, hinv.lin_fold, hwin.1, hcval, ite_true])
    exact ⟨h1, h2.trans (by simp only [item, casStep, hinv.lin_fold, hwin.1, hcval, ite_true])⟩
  refine ⟨g', hwf', insertKeyed_sorted item hinv.lin_sorted
      (fun y hy heq => by have := hlt_all y hy; rw [heq] at this; exact linKey_not_lt_self _ this),
    id_nodup_insertKeyed item g.lin hinv.lin_nodup hnotin, hstep.1, hstep.2, ?_, ?_, ?_,
    (fun i hi => by simpa using hinv.hist_incomplete i hi), hinv.priv_cp,
    (fun q h => by have := (hinv.proc_inv q).1; dsimp [g'] at h; omega), ?_, ?_⟩
  · intro x hx; rw [mem_insertKeyed_iff] at hx; rcases hx with rfl | hxg
    · refine ⟨hsv.1, hsv.2.2.1, (hinv.wf.hist_valid opId hsv.1).2.1, Nat.lt_succ_self _, Nat.zero_lt_succ _,
        (fun _ het => by rw [hsv.2.2.2] at het; cases het), (fun _ => ⟨rfl, old, new, rfl, hne, rfl⟩),
        (fun h1 => False.elim (h1 rfl))⟩
    · rcases hinv.lin_items x hxg with ⟨hlt, h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨hlt, h1, h2, Nat.lt_succ_of_lt h3, Nat.lt_succ_of_lt h4, h5, h6, h7⟩
  · intro i hi r hr; rcases hinv.hist_ok i hi r hr with ⟨x, hxm, hxid, hxr⟩
    exact ⟨x, (mem_insertKeyed_iff _ _ _).2 (Or.inr hxm), hxid, hxr⟩
  · intro i hi hf hm; rcases List.mem_map.1 hm with ⟨x, hx, hid⟩
    rw [mem_insertKeyed_iff] at hx; rcases hx with rfl | hxg
    · subst hid; rw [hinv.hist_incomplete opId hi hsv.2.2.2] at hf; cases hf
    · exact hinv.hist_fail i hi hf (hid ▸ List.mem_map_of_mem hxg)
  · intro q _; by_cases heq : g.c1Ver q = g.cVer
    · have ⟨hsq, _⟩ := hinv.cVer_eq q heq
      refine ⟨st.time, by simp [g', heq], item, (mem_insertKeyed_iff _ _ _).2 (Or.inl rfl), rfl, new, ?_, ?_, rfl⟩
      · rw [← hsq, hwin.1, hcval]
      · rw [← hsq, hwin.1, hcval]; exact hne
    · rcases hinv.cVer_lt q (Nat.lt_of_le_of_ne (hinv.proc_inv q).1 heq) with ⟨tw, h1, w, hm, hk, nw, ho, hn, hr⟩
      exact ⟨tw, by simp [g', heq, h1], w, (mem_insertKeyed_iff _ _ _).2 (Or.inr hm), hk, nw, ho, hn, hr⟩
  · intro q; by_cases hqp : q = p
    · subst q; refine ⟨Nat.le_succ_of_le (hinv.proc_inv p).1, ?_⟩
      dsimp only [Alg2ProcInv, g']; erw [Function.update_self]
      refine ⟨(fun h => by cases h), hres, Or.inr hcp1, (st.time, 1, 0), item,
        Function.update_self _ _ _, (mem_insertKeyed_iff _ _ _).2 (Or.inl rfl), rfl, rfl, rfl,
        (by simp [item, Function.update_self]), (fun h => by rw [hcp1] at h; cases h),
        (fun _ => Or.inl ⟨rfl, by simp [Function.update_self], by simp [hfb]⟩)⟩
    · have hvec_q : (fun i => if i = p then (st.cfg.localVar p).flipBit else (st.cfg.localVar p).cvec i) q =
          st.cfg.shared.vec q := by simp [hqp, hvec_eq q]
      have hne_id : ∀ x : KeyedLinItem (CASObjOp Val) (CASObjResp Val),
          (st.cfg.status q).opId? = some x.id → x.id ≠ opId := fun x hid heq =>
        hqp (alg2_opId?_inj hinv.wf hid (by simp [hsp, ProcStatus.opId?, heq]))
      have hltq : ∀ {idq}, (st.cfg.status q).opId? = some idq → idq < st.hist.length := fun {idq} hid => by
        have hsvq := hinv.wf.status_valid q; cases hsq' : st.cfg.status q <;>
          simp [hsq', ProcStatus.opId?] at hid hsvq <;> (subst hid; exact hsvq.1)
      refine alg2Inv_frame_proc (hinv.proc_inv q) (Function.update_of_ne hqp _ _) rfl
        (Function.update_of_ne hqp _ _) hvec_q rfl rfl (Function.update_of_ne hqp _ _) (Nat.le_succ _)
        (fun x hx _ => (mem_insertKeyed_iff _ _ _).2 (Or.inr hx))
        (fun x hx hid => by
          rw [mem_insertKeyed_iff] at hx; rcases hx with rfl | hxg
          · exact False.elim (hne_id item hid rfl)
          · exact hxg)
        fun idq hid hpre tw htw => by
          by_cases heq : g.c1Ver q = g.cVer
          · simp only [g', heq, ite_true, Option.some.injEq] at htw; subst htw
            intro e he; rw [List.getElem?_eq_getElem (hltq hid)] at he; cases he
            exact (hinv.wf.hist_valid idq (hltq hid)).2.1
          · simp only [g', heq, ite_false] at htw; exact hpre tw htw

private theorem alg2Inv_cExecCAS_lose {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg2DetectableCAS N Val vInit)} {g : Alg2Ghost N Val}
    (hinv : Alg2Inv st g) {p : Fin N} {old new : Val} {opId : ℕ}
    (hsp : st.cfg.status p = .running (.cas old new) () opId (.body .cExecCAS))
    (hcp1 : (st.cfg.priv p).cp = 1) (hres : (st.cfg.priv p).result = none) (hnotin : opId ∉ g.lin.map KeyedLinItem.id)
    (hcval : (st.cfg.localVar p).cval = old) (hcsval : (st.cfg.localVar p).cval = (g.c1Snap p).val)
    (hcsvec : (st.cfg.localVar p).cvec = (g.c1Snap p).vec) (hrd : (st.cfg.priv p).rd = !st.cfg.shared.vec p)
    (hpre : Alg2PreCASProp st g p opId)
    (hlose : ¬ (st.cfg.shared.val = (st.cfg.localVar p).cval ∧
      (List.finRange N).all (fun i => st.cfg.shared.vec i == (st.cfg.localVar p).cvec i) = true))
    (hev : execEvent (alg2DetectableCAS N Val vInit) st (.step p) = some st') :
    ∃ g', Alg2Inv st' g' := by
  have hwf' := execEvent_wellFormed hinv.wf hev; have hsv := hinv.wf.status_valid p; simp only [hsp] at hsv
  have hne_snap : st.cfg.shared ≠ g.c1Snap p := fun h => by
    apply hlose; refine ⟨by rw [h, hcsval], List.all_eq_true.mpr fun i _ => ?_⟩
    simp [h, hcsvec]
  have hc1lt : g.c1Ver p < g.cVer := by
    by_contra hge; exact hne_snap (hinv.cVer_eq p (Nat.le_antisymm (hinv.proc_inv p).1 (Nat.le_of_not_lt hge))).1
  rcases hinv.cVer_lt p hc1lt with ⟨tw, hfc, w, hwm, hwk, neww, hwop, hwne, hwrsp⟩
  have hinvt_tw := hpre tw hfc
  have hwt_lt : tw < st.time := by have := (hinv.lin_items w hwm).2.2.2.1; simpa [hwk] using this
  let item : KeyedLinItem (CASObjOp Val) (CASObjResp Val) := ⟨(tw, 2, st.time), opId, .cas old new, .casRes false⟩
  let g' : Alg2Ghost N Val :=
    { g with lin := insertKeyed item g.lin, curKey := Function.update g.curKey p (some item.key) }
  have hpres : CASStatePres item := Or.inl rfl
  have hbtw : ∀ x ∈ g.lin, LinKey.Lt (tw, 1, 0) x.key → LinKey.Lt x.key (tw, 2, st.time) → CASStatePres x := by
    intro x hx h1 h2
    have hkx1 : x.key.1 = tw := by
      rcases h1 with hlt | ⟨heq, _⟩
      · rcases h2 with hlt' | ⟨heq', _⟩; exact False.elim (Nat.lt_irrefl _ (Nat.lt_trans hlt hlt')); omega
      · omega
    have hne1 : x.key.2.1 ≠ 1 := fun hx1 => by
      have hx2 := ((hinv.lin_items x hx).2.2.2.2.2.2.1 hx1).1
      rcases h1 with hlt | ⟨_, hlt | ⟨_, hlt⟩⟩
      · exact Nat.lt_irrefl _ (hlt.trans_eq hkx1)
      · rw [hx1] at hlt; exact Nat.lt_irrefl _ hlt
      · rw [hx2] at hlt; exact Nat.lt_irrefl _ hlt
    exact (hinv.lin_items x hx).2.2.2.2.2.2.2 hne1
  have hfold_tw := casFold_after_win tw st.time (g.c1Snap p).val neww w hwk hwop hwrsp vInit g.lin
    hinv.lin_sorted hinv.lin_stepOK hwm hbtw
  have hstep_ok : (casStep ((g.lin.filter fun x => LinKey.lt x.key item.key).foldl
      (fun acc x => (casStep acc x.op).1) vInit) item.op).2 = item.resp := by
    dsimp only [item]; rw [hfold_tw]; simp only [casStep]
    have hold : (g.c1Snap p).val = old := hcsval.symm.trans hcval
    rw [← hold]; simp only [hwne.symm, ↓reduceIte]
  have hins := casSeqStepOK_insert_pres vInit item hpres g.lin hinv.lin_sorted hinv.lin_stepOK
    (fun y hy heq => by have := (hinv.lin_items y hy).2.2.2.2.1; rw [heq] at this; exact Nat.lt_irrefl _ this)
    hstep_ok
  simp only [execEvent, hsp, applyStepAction, alg2DetectableCAS, alg2With, alg2OpStep, liftAlg2Action] at hev
  simp only [hlose, ↓reduceIte] at hev; injection hev with hev; subst hev
  refine ⟨g', hwf', insertKeyed_sorted item hinv.lin_sorted
      (fun y hy heq => by have := (hinv.lin_items y hy).2.2.2.2.1; rw [heq] at this; exact Nat.lt_irrefl _ this),
    id_nodup_insertKeyed item g.lin hinv.lin_nodup hnotin, hins.1, hins.2.trans hinv.lin_fold, ?_, ?_, ?_,
    (fun i hi => by simpa using hinv.hist_incomplete i hi), hinv.priv_cp, hinv.cVer_eq,
    (fun q hlt => by rcases hinv.cVer_lt q hlt with ⟨t', h1, z, hm, hk, nw, ho, hn, hr⟩
                     exact ⟨t', h1, z, (mem_insertKeyed_iff _ _ _).2 (Or.inr hm), hk, nw, ho, hn, hr⟩), ?_⟩
  · intro x hx; rw [mem_insertKeyed_iff] at hx; rcases hx with rfl | hxg
    · refine ⟨hsv.1, hsv.2.2.1, hinvt_tw (st.hist[opId]'hsv.1) (List.getElem?_eq_getElem hsv.1),
        Nat.lt_trans hwt_lt (Nat.lt_succ_self _), Nat.lt_succ_self _,
        (fun _ het => by rw [hsv.2.2.2] at het; cases het), (fun h1 => by simp [item] at h1), (fun _ => hpres)⟩
    · rcases hinv.lin_items x hxg with ⟨hlt, h1, h2, h3, h4, h5, h6, h7⟩
      exact ⟨hlt, h1, h2, Nat.lt_succ_of_lt h3, Nat.lt_succ_of_lt h4, h5, h6, h7⟩
  · intro i hi r hr; rcases hinv.hist_ok i hi r hr with ⟨x, hxm, hxid, hxr⟩
    exact ⟨x, (mem_insertKeyed_iff _ _ _).2 (Or.inr hxm), hxid, hxr⟩
  · intro i hi hf hm; rcases List.mem_map.1 hm with ⟨x, hx, hid⟩
    rw [mem_insertKeyed_iff] at hx; rcases hx with rfl | hxg
    · subst hid; rw [hinv.hist_incomplete opId hi hsv.2.2.2] at hf; cases hf
    · exact hinv.hist_fail i hi hf (hid ▸ List.mem_map_of_mem hxg)
  · intro q; by_cases hqp : q = p
    · subst q; refine ⟨(hinv.proc_inv p).1, ?_⟩
      dsimp only [Alg2ProcInv, g']; erw [Function.update_self]
      refine ⟨(fun h => by cases h), hres, Or.inr hcp1, item.key, item,
        Function.update_self _ _ _, (mem_insertKeyed_iff _ _ _).2 (Or.inl rfl), rfl, rfl, rfl,
        (by simp [item, Function.update_self]), (fun h => by rw [hcp1] at h; cases h),
        (fun _ => Or.inr ⟨by simp [item], hpres, by simp [Function.update_self], hrd⟩)⟩
    · exact alg2Inv_frame_proc (hinv.proc_inv q) (Function.update_of_ne hqp _ _) rfl
        (Function.update_of_ne hqp _ _) rfl rfl rfl (Function.update_of_ne hqp _ _) le_rfl
        (fun x hx _ => (mem_insertKeyed_iff _ _ _).2 (Or.inr hx))
        (fun x hx hid => by
          rw [mem_insertKeyed_iff] at hx; rcases hx with hxi | hxg
          · exact False.elim (hqp (alg2_opId?_inj hinv.wf hid (by simp [hsp, ProcStatus.opId?, hxi, item])))
          · exact hxg)
        fun _ _ hpre => alg2PreCAS_frame hpre rfl fun _ h => h

private theorem alg2Inv_step_cas {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg2DetectableCAS N Val vInit)} {g : Alg2Ghost N Val}
    (hinv : Alg2Inv st g) {p : Fin N} {old new : Val} {opId : ℕ} {ph : Alg2Phase}
    (hsp : st.cfg.status p = .running (.cas old new) () opId ph)
    (hev : execEvent (alg2DetectableCAS N Val vInit) st (.step p) = some st') : ∃ g', Alg2Inv st' g' := by
  have hwf' := execEvent_wellFormed hinv.wf hev; have hprev := hinv.proc_inv p; simp only [Alg2ProcInv, hsp] at hprev
  have hsv := hinv.wf.status_valid p; simp only [hsp] at hsv; rcases hprev.2 with ⟨hne_rec, hp2⟩
  have hdo_cReadC : (ph = .opEntry ∨ ph = .body .cReadC) →
      (st.cfg.priv p).cp = 0 ∧ (st.cfg.priv p).result = none ∧ g.curKey p = none ∧
        opId ∉ g.lin.map KeyedLinItem.id →
      ∃ g', Alg2Inv st' g' := fun hpc ⟨hcp0, hres, _, hnotin⟩ => by
    have herase : ∀ x ∈ g.lin, x.id = opId → CASStatePres x := fun x hx h =>
      False.elim (hnotin (h ▸ List.mem_map_of_mem hx))
    rcases hpc with rfl | rfl <;> (
    by_cases hval : st.cfg.shared.val = old
    · by_cases heq : old = new
      · simp only [execEvent, hsp, applyStepAction, alg2DetectableCAS, alg2With, alg2OpInitPC, alg2OpStep,
          hval, heq, ne_eq, not_true_eq_false, ite_false, Bool.true_and, beq_self_eq_true, ite_true,
          liftAlg2Action] at hev; injection hev with hev; subst hev
        let item : KeyedLinItem (CASObjOp Val) (CASObjResp Val) :=
          ⟨(st.time, 0, 0), opId, .cas old new, .casRes true⟩
        let g' : Alg2Ghost N Val :=
          { g with
            lin := insertKeyed item (eraseById opId g.lin),
            curKey := Function.update g.curKey p (some (st.time, 0, 0)) }
        refine ⟨g', alg2Inv_insert_pres_end hinv item rfl (Or.inr heq) (by simp [item, casStep, hval])
          hsv.1 hsv.2.2.1 hsv.2.2.2 (hinv.wf.hist_valid opId hsv.1).2.1 herase
          (by simp [item, hsp, ProcStatus.opId?]) _ g' hwf' rfl rfl rfl (Or.inl hcp0)
          (fun _ h => ⟨rfl, Function.update_of_ne h _ _, Function.update_of_ne h _ _⟩) rfl ?_⟩
        refine ⟨(hinv.proc_inv p).1, ?_⟩; dsimp only [Alg2ProcInv, g', alg2DetectableCAS, alg2With]
        erw [Function.update_self]
        exact ⟨(fun h => by cases h), hres, Or.inl hcp0, (st.time, 0, 0), item, Function.update_self _ _ _,
          (mem_insertKeyed_iff _ _ _).2 (Or.inl rfl), rfl, rfl, (by simp [item, heq]),
          by simp [item, Function.update_self],
          (fun _ => ⟨by simp, Or.inr heq⟩), (fun h => by rw [hcp0] at h; cases h)⟩
      · have hne_beq : (old == new) = false := beq_false_of_ne heq
        simp only [execEvent, hsp, applyStepAction, alg2DetectableCAS, alg2With, alg2OpInitPC, alg2OpStep,
          hval, hne_beq, ne_eq, not_true_eq_false, ite_false, Bool.true_and, Bool.false_eq_true,
          liftAlg2Action] at hev; injection hev with hev; subst hev
        let g' : Alg2Ghost N Val :=
          { g with
            c1Ver := Function.update g.c1Ver p g.cVer,
            c1Snap := Function.update g.c1Snap p st.cfg.shared,
            firstChange := Function.update g.firstChange p none }
        refine ⟨g', alg2Inv_sameMem p hinv hwf' (Nat.le_succ _) rfl rfl rfl rfl
          (fun _ h => ⟨rfl, Function.update_of_ne h _ _, Function.update_of_ne h _ _,
            Function.update_of_ne h _ _, Function.update_of_ne h _ _, Function.update_of_ne h _ _, rfl⟩)
          (Or.inl hcp0)
          (fun _ => ⟨by dsimp only [g', alg2DetectableCAS, alg2With]; rw [Function.update_self],
            Function.update_self _ _ _⟩)
          (fun h => by simp [g', Function.update_self] at h) ⟨by simp [g', Function.update_self], by
            dsimp only [Alg2ProcInv, g', alg2DetectableCAS, alg2With]; erw [Function.update_self]
            exact ⟨(fun h => by cases h), hcp0, hres, by assumption, hnotin, heq,
              by rw [Function.update_self], by rw [Function.update_self, Function.update_self]; exact hval.symm,
              by rw [Function.update_self, Function.update_self], by rw [Function.update_self],
              fun tw h => by dsimp only at h; rw [Function.update_self] at h; cases h⟩⟩⟩
    · simp only [execEvent, hsp, applyStepAction, alg2DetectableCAS, alg2With, alg2OpInitPC, alg2OpStep,
        ne_eq, hval, not_false_eq_true, ite_true, liftAlg2Action] at hev
      injection hev with hev; subst hev
      let item : KeyedLinItem (CASObjOp Val) (CASObjResp Val) :=
        ⟨(st.time, 0, 0), opId, .cas old new, .casRes false⟩
      let g' : Alg2Ghost N Val :=
        { g with
          lin := insertKeyed item (eraseById opId g.lin),
          curKey := Function.update g.curKey p (some (st.time, 0, 0)) }
      refine ⟨g', alg2Inv_insert_pres_end hinv item rfl (Or.inl rfl) (by simp [item, casStep, hval])
        hsv.1 hsv.2.2.1 hsv.2.2.2 (hinv.wf.hist_valid opId hsv.1).2.1 herase
        (by simp [item, hsp, ProcStatus.opId?]) _ g' hwf' rfl rfl rfl (Or.inl hcp0)
        (fun _ h => ⟨rfl, Function.update_of_ne h _ _, Function.update_of_ne h _ _⟩) rfl ?_⟩
      refine ⟨(hinv.proc_inv p).1, ?_⟩; dsimp only [Alg2ProcInv, g', alg2DetectableCAS, alg2With]
      erw [Function.update_self]
      exact ⟨(fun h => by cases h), hres, Or.inl hcp0, (st.time, 0, 0), item, Function.update_self _ _ _,
        (mem_insertKeyed_iff _ _ _).2 (Or.inl rfl), rfl, rfl, rfl, by simp [item, Function.update_self],
        (fun _ => ⟨by simp, Or.inl rfl⟩), (fun h => by rw [hcp0] at h; cases h)⟩)
  rcases ph with _ | _ | pc
  · exact hdo_cReadC (Or.inl rfl) hp2
  · exact False.elim (hne_rec rfl)
  · cases pc with
    | cReadC => exact hdo_cReadC (Or.inr rfl) hp2
    | cFlipBit =>
        rcases hp2 with ⟨hcp0, hres, hck, hnotin, hne, hcval, hcs1, hcs2, hcvp, hpre⟩
        simp only [execEvent, hsp, applyStepAction, alg2DetectableCAS, alg2With, alg2OpStep,
          liftAlg2Action] at hev; injection hev with hev; subst hev
        refine ⟨g, alg2Inv_sameMem p hinv hwf' (Nat.le_succ _) rfl rfl rfl rfl
          (fun _ h => ⟨rfl, Function.update_of_ne h _ _, Function.update_of_ne h _ _, rfl, rfl, rfl, rfl⟩)
          (Or.inl hcp0) (hinv.cVer_eq p) (hinv.cVer_lt p) ⟨hprev.1, by
            dsimp only [Alg2ProcInv]; erw [Function.update_self, Function.update_self]
            exact ⟨(fun h => by cases h), hcp0, hres, hck, hnotin, hne, hcval, hcs1, hcs2, by rw [hcvp], hpre⟩⟩⟩
    | cPersistToggle =>
        rcases hp2 with ⟨hcp0, hres, hck, hnotin, hne, hcval, hcs1, hcs2, hfb, hpre⟩
        simp only [execEvent, hsp, applyStepAction, alg2DetectableCAS, alg2With, alg2OpStep, liftAlg2Action,
          Function.update_eq_self] at hev; injection hev with hev; subst hev
        refine ⟨g, alg2Inv_sameMem p hinv hwf' (Nat.le_succ _) rfl rfl rfl rfl
          (fun _ h => ⟨Function.update_of_ne h _ _, rfl, Function.update_of_ne h _ _, rfl, rfl, rfl, rfl⟩)
          (by simp [Function.update_self]; exact Or.inl hcp0) (hinv.cVer_eq p) (hinv.cVer_lt p) ⟨hprev.1, by
            dsimp only [Alg2ProcInv]; erw [Function.update_self, Function.update_self]
            exact ⟨(fun h => by cases h), hcp0, hres, hck, hnotin, hne, hcval, hcs1, hcs2, hfb, rfl, hpre⟩⟩⟩
    | cSetCP1 =>
        rcases hp2 with ⟨hcp0, hres, hck, hnotin, hne, hcval, hcs1, hcs2, hrd, hfb, hpre⟩
        simp only [execEvent, hsp, applyStepAction, alg2DetectableCAS, alg2With, alg2OpStep, liftAlg2Action,
          Function.update_eq_self] at hev; injection hev with hev; subst hev
        refine ⟨g, alg2Inv_sameMem p hinv hwf' (Nat.le_succ _) rfl rfl rfl rfl
          (fun _ h => ⟨Function.update_of_ne h _ _, rfl, Function.update_of_ne h _ _, rfl, rfl, rfl, rfl⟩)
          (by simp [Function.update_self]) (hinv.cVer_eq p) (hinv.cVer_lt p) ⟨hprev.1, by
            dsimp only [Alg2ProcInv]; erw [Function.update_self, Function.update_self]
            exact ⟨(fun h => by cases h), rfl, hres, hck, hnotin, hne, hcval, hcs1, hcs2, hrd, hfb, hpre⟩⟩⟩
    | cExecCAS =>
        rcases hp2 with ⟨hcp1, hres, _, hnotin, hne, hcval, hcs1, hcs2, hrd, hfb, hpre⟩
        by_cases hwin : st.cfg.shared.val = (st.cfg.localVar p).cval ∧
            (List.finRange N).all (fun i => st.cfg.shared.vec i == (st.cfg.localVar p).cvec i) = true
        · exact alg2Inv_cExecCAS_win hinv hsp hcp1 hres hnotin hne hcval hrd hfb hwin hev
        · exact alg2Inv_cExecCAS_lose hinv hsp hcp1 hres hnotin hcval hcs1 hcs2 hrd hpre hwin hev
    | cSetRes =>
        rcases hp2 with ⟨_, hcp, k, item, hk, hmem, hid, hkey, hop, hrsp, _, _⟩
        simp only [execEvent, hsp, applyStepAction, alg2DetectableCAS, alg2With, alg2OpStep, liftAlg2Action,
          Function.update_eq_self] at hev; injection hev with hev; subst hev
        refine ⟨g, alg2Inv_sameMem p hinv hwf' (Nat.le_succ _) rfl rfl rfl rfl
          (fun _ h => ⟨Function.update_of_ne h _ _, rfl, Function.update_of_ne h _ _, rfl, rfl, rfl, rfl⟩)
          (by simp [Function.update_self]; exact hinv.priv_cp p) (hinv.cVer_eq p) (hinv.cVer_lt p) ⟨hprev.1, by
            dsimp only [Alg2ProcInv]; erw [Function.update_self]
            exact ⟨(fun h => by cases h), by simp [Function.update_self], item, hmem, hid, hop, hrsp⟩⟩⟩
    | cRet =>
        rcases hp2 with ⟨_, item, hmem, hid, _, hrsp⟩
        simp only [execEvent, hsp, applyStepAction, alg2DetectableCAS, alg2With, alg2OpStep, liftAlg2Action,
          List.getElem?_eq_getElem hsv.1] at hev; injection hev with hev; subst hev
        exact ⟨g, alg2Inv_ret hinv (by simp [hsp, ProcStatus.opId?]) hsv.1
          (.ok (.casRes (st.cfg.localVar p).cres)) ⟨item, hmem, hid, hrsp⟩ hwf'⟩
    | _ => exact False.elim hp2

private theorem alg2Inv_step_rec {N : ℕ} {Val : Type} [DecidableEq Val] {vInit : Val}
    {st st' : ExecState (alg2DetectableCAS N Val vInit)} {g : Alg2Ghost N Val}
    (hinv : Alg2Inv st g) {p : Fin N} {op : CASObjOp Val} {opId : ℕ} {ph : Alg2Phase}
    (hsp : st.cfg.status p = .recovering op () opId ph)
    (hev : execEvent (alg2DetectableCAS N Val vInit) st (.step p) = some st') :
    ∃ g', Alg2Inv st' g' := by
  have hwf' := execEvent_wellFormed hinv.wf hev; have hprev := hinv.proc_inv p
  have hsv := hinv.wf.status_valid p; simp only [hsp] at hsv
  cases op with
  | read =>
      simp only [Alg2ProcInv, hsp] at hprev; rcases hprev.2 with ⟨hne_op, hp2⟩
      have hdo_rr : (ph = .recEntry ∨ ph = .body .rrCheckRes) → Alg2ReadInv st g p opId →
          ∃ g', Alg2Inv st' g' := fun hpc hri => by
        rcases hpc with rfl | rfl <;> (
        cases hres : (st.cfg.priv p).result with
        | none =>
            simp only [execEvent, hsp, applyStepAction, alg2DetectableCAS, alg2With, alg2RecStep,
              liftAlg2Action, hres, Function.update_eq_self] at hev
            injection hev with hev; subst hev
            rcases hri with ⟨_, h2, h3⟩ | ⟨_, _, h1, _⟩
            · exact ⟨g, alg2Inv_sameMem p hinv hwf' (Nat.le_succ _) rfl rfl rfl rfl
                (fun _ h => ⟨rfl, rfl, Function.update_of_ne h _ _, rfl, rfl, rfl, rfl⟩)
                (hinv.priv_cp p) (hinv.cVer_eq p) (hinv.cVer_lt p) ⟨hprev.1, by
                  dsimp only [Alg2ProcInv]; erw [Function.update_self]
                  exact ⟨(fun h => by cases h), hres, h2, h3⟩⟩⟩
            · rw [hres] at h1; cases h1
        | some rv => cases rv with
          | casRes _ =>
              rcases hri with ⟨h1, _⟩ | ⟨_, _, h1, _⟩ <;> rw [hres] at h1 <;> cases h1
          | readVal v =>
              rcases hri with ⟨h1, _⟩ | ⟨v', x, h1, hxm, hid, hop, hrsp⟩
              · rw [hres] at h1; cases h1
              · rw [hres, Option.some.injEq] at h1; cases h1
                simp only [execEvent, hsp, applyStepAction, alg2DetectableCAS, alg2With,
                  alg2RecStep, liftAlg2Action, hres, Function.update_eq_self] at hev
                injection hev with hev; subst hev
                exact ⟨g, alg2Inv_sameMem p hinv hwf' (Nat.le_succ _) rfl rfl rfl rfl
                  (fun _ h => ⟨rfl, Function.update_of_ne h _ _, Function.update_of_ne h _ _,
                    rfl, rfl, rfl, rfl⟩)
                  (hinv.priv_cp p) (hinv.cVer_eq p) (hinv.cVer_lt p) ⟨hprev.1, by
                    dsimp only [Alg2ProcInv]; erw [Function.update_self, Function.update_self]
                    exact ⟨(fun h => by cases h), hres, x, hxm, hid, hop, hrsp⟩⟩⟩)
      rcases ph with _ | _ | pc
      · exact False.elim (hne_op rfl)
      · exact hdo_rr (Or.inl rfl) hp2
      · cases pc with
        | rrCheckRes => exact hdo_rr (Or.inr rfl) hp2
        | rReadC =>
            simp only [execEvent, hsp, applyStepAction, alg2DetectableCAS, alg2With, alg2RecStep,
              liftAlg2Action] at hev
            injection hev with hev; subst hev
            exact alg2Inv_rReadC hinv true hsp hwf'
        | rSetRes =>
            rcases hp2 with ⟨_, tr, item, hk, hmem, hid, hkey, hop, hrsp⟩
            simp only [execEvent, hsp, applyStepAction, alg2DetectableCAS, alg2With, alg2RecStep,
              liftAlg2Action, Function.update_eq_self] at hev
            injection hev with hev; subst hev
            refine ⟨g, alg2Inv_sameMem p hinv hwf' (Nat.le_succ _) rfl rfl rfl rfl
              (fun _ h => ⟨Function.update_of_ne h _ _, rfl, Function.update_of_ne h _ _,
                rfl, rfl, rfl, rfl⟩)
              (by simp [Function.update_self]; exact hinv.priv_cp p)
              (hinv.cVer_eq p) (hinv.cVer_lt p) ⟨hprev.1, by
                dsimp only [Alg2ProcInv]; erw [Function.update_self]
                exact ⟨(fun h => by cases h), by simp [Function.update_self],
                  item, hmem, hid, hop, hrsp⟩⟩⟩
        | rRet =>
            rcases hp2 with ⟨_, item, hmem, hid, _, hrsp⟩
            simp only [execEvent, hsp, applyStepAction, alg2DetectableCAS, alg2With, alg2RecStep,
              liftAlg2Action, List.getElem?_eq_getElem hsv.1] at hev
            injection hev with hev; subst hev
            exact ⟨g, alg2Inv_ret hinv (by simp [hsp, ProcStatus.opId?]) hsv.1
              (.ok (.readVal (st.cfg.localVar p).rval)) ⟨item, hmem, hid, hrsp⟩ hwf'⟩
        | _ => exact False.elim hp2
  | cas old new =>
      simp only [Alg2ProcInv, hsp] at hprev; rcases hprev.2 with ⟨hne_op, hp2⟩
      have hdo_cr : (ph = .recEntry ∨ ph = .body .crCheckRes) →
          Alg2CASCrashedInv st g p old new opId → ∃ g', Alg2Inv st' g' := fun hpc hci => by
        rcases hpc with rfl | rfl <;> (
        cases hres : (st.cfg.priv p).result with
        | none =>
            simp only [execEvent, hsp, applyStepAction, alg2DetectableCAS, alg2With, alg2RecStep,
              liftAlg2Action, hres, Function.update_eq_self] at hev
            injection hev with hev; subst hev
            rcases hci with ⟨_, _, h1, _⟩ | ⟨_, hdisj⟩
            · rw [hres] at h1; cases h1
            · exact ⟨g, alg2Inv_sameMem p hinv hwf' (Nat.le_succ _) rfl rfl rfl rfl
                (fun _ h => ⟨rfl, Function.update_of_ne h _ _, Function.update_of_ne h _ _,
                  rfl, rfl, rfl, rfl⟩)
                (hinv.priv_cp p) (hinv.cVer_eq p) (hinv.cVer_lt p) ⟨hprev.1, by
                  dsimp only [Alg2ProcInv]; erw [Function.update_self, Function.update_self]
                  exact ⟨(fun h => by cases h), hres, rfl, hdisj⟩⟩⟩
        | some rv => cases rv with
          | readVal _ =>
              rcases hci with ⟨_, _, h1, _⟩ | ⟨h1, _⟩ <;> rw [hres] at h1 <;> cases h1
          | casRes b =>
              rcases hci with ⟨b', x, h1, hxm, hid, hop, hrsp⟩ | ⟨h1, _⟩
              · rw [hres, Option.some.injEq] at h1; cases h1
                simp only [execEvent, hsp, applyStepAction, alg2DetectableCAS, alg2With,
                  alg2RecStep, liftAlg2Action, hres, Function.update_eq_self] at hev
                injection hev with hev; subst hev
                exact ⟨g, alg2Inv_sameMem p hinv hwf' (Nat.le_succ _) rfl rfl rfl rfl
                  (fun _ h => ⟨rfl, Function.update_of_ne h _ _, Function.update_of_ne h _ _,
                    rfl, rfl, rfl, rfl⟩)
                  (hinv.priv_cp p) (hinv.cVer_eq p) (hinv.cVer_lt p) ⟨hprev.1, by
                    dsimp only [Alg2ProcInv]; erw [Function.update_self, Function.update_self]
                    exact ⟨(fun h => by cases h), b, x, hres, rfl, hxm, hid, hop, hrsp⟩⟩⟩
              · rw [hres] at h1; cases h1)
      rcases ph with _ | _ | pc
      · exact False.elim (hne_op rfl)
      · exact hdo_cr (Or.inl rfl) hp2
      · cases pc with
        | crCheckRes => exact hdo_cr (Or.inr rfl) hp2
        | crCheckCP =>
            rcases hp2 with ⟨hres, hfb, hdisj⟩
            rcases hinv.priv_cp p with hcp0 | hcp1
            · have hbeq : ((st.cfg.priv p).cp == 0) = true := by rw [hcp0]; rfl
              simp only [execEvent, hsp, applyStepAction, alg2DetectableCAS, alg2With, alg2RecStep,
                liftAlg2Action, hbeq, ↓reduceIte, Function.update_eq_self] at hev
              injection hev with hev; subst hev
              rcases hdisj with ⟨hnot, hsome, _⟩ | ⟨hc1, _⟩
              · let g' : Alg2Ghost N Val :=
                  { g with lin := eraseById opId g.lin, curKey := Function.update g.curKey p none }
                have herase : ∀ x ∈ g.lin, x.id = opId → CASStatePres x := fun x hx hid => by
                  by_cases hck : g.curKey p = none
                  · exact False.elim (hnot hck (hid ▸ List.mem_map_of_mem hx))
                  · obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hck
                    rcases hsome k hk with ⟨y, hym, hyid, _, _, _, hpres⟩
                    rw [keyed_mem_eq_of_id_nodup hinv.lin_nodup hx hym (hid.trans hyid.symm)]
                    exact hpres
                refine ⟨g', alg2Inv_erase_ret hinv hsv.1 hsv.2.2.2 herase
                  (by simp [hsp, ProcStatus.opId?]) _ g' hwf' rfl rfl rfl (Or.inl hcp0)
                  (fun _ hr => ⟨rfl, rfl, Function.update_of_ne hr _ _⟩) rfl ⟨hprev.1, ?_⟩⟩
                dsimp only [Alg2ProcInv]; erw [Function.update_self]
                exact ⟨(fun h => by cases h), hres, (fun hc1 => by rw [hcp0] at hc1; cases hc1),
                  Function.update_self _ _ _, fun h => by
                    rcases List.mem_map.1 h with ⟨z, hz, hid⟩
                    exact ((mem_eraseById_iff opId z g.lin).1 hz).2 hid⟩
              · rw [hcp0] at hc1; cases hc1
            · have hbeq : ((st.cfg.priv p).cp == 0) = false := by rw [hcp1]; rfl
              simp only [execEvent, hsp, applyStepAction, alg2DetectableCAS, alg2With, alg2RecStep,
                liftAlg2Action, hbeq, Bool.false_eq_true, ↓reduceIte,
                Function.update_eq_self] at hev
              injection hev with hev; subst hev
              refine ⟨g, alg2Inv_sameMem p hinv hwf' (Nat.le_succ _) rfl rfl rfl rfl
                (fun _ h => ⟨rfl, rfl, Function.update_of_ne h _ _, rfl, rfl, rfl, rfl⟩)
                (Or.inr hcp1) (hinv.cVer_eq p) (hinv.cVer_lt p) ⟨hprev.1, by
                  dsimp only [Alg2ProcInv]; erw [Function.update_self]
                  rcases hdisj with ⟨hnot, hsome, hrd⟩ | ⟨_, hrd, k, item, hk, hmem, hid, hkey,
                      hop, hrsp, hk1⟩
                  · exact ⟨(fun h => by cases h), hres, hcp1, hfb, Or.inl ⟨hnot, hsome, hrd hcp1⟩⟩
                  · exact ⟨(fun h => by cases h), hres, hcp1, hfb,
                      Or.inr ⟨hrd, k, item, hk, hid, hmem, hkey, hop, hrsp, hk1⟩⟩⟩⟩
        | crReadC =>
            rcases hp2 with ⟨hres, hcp1, hfb, hdisj⟩
            rcases hdisj with ⟨hnot, hsome, hrd⟩ | ⟨hrd, k, item, hk, hid, hmem, hkey, hop,
                hrsp, hk1⟩
            · have hne_fb : (st.cfg.shared.vec p != (st.cfg.localVar p).flipBit) = true := by
                rw [hfb, hrd]; cases st.cfg.shared.vec p <;> rfl
              simp only [execEvent, hsp, applyStepAction, alg2DetectableCAS, alg2With, alg2RecStep,
                liftAlg2Action, hne_fb, ↓reduceIte, Function.update_eq_self] at hev
              injection hev with hev; subst hev
              let g' : Alg2Ghost N Val :=
                { g with lin := eraseById opId g.lin, curKey := Function.update g.curKey p none }
              have herase : ∀ x ∈ g.lin, x.id = opId → CASStatePres x := fun x hx hid => by
                by_cases hck : g.curKey p = none
                · exact False.elim (hnot hck (hid ▸ List.mem_map_of_mem hx))
                · obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.mp hck
                  rcases hsome k hk with ⟨y, hym, hyid, _, _, _, hpres⟩
                  rw [keyed_mem_eq_of_id_nodup hinv.lin_nodup hx hym (hid.trans hyid.symm)]
                  exact hpres
              refine ⟨g', alg2Inv_erase_ret hinv hsv.1 hsv.2.2.2 herase
                (by simp [hsp, ProcStatus.opId?]) _ g' hwf' rfl rfl rfl (Or.inr hcp1)
                (fun _ hr => ⟨rfl, rfl, Function.update_of_ne hr _ _⟩) rfl ⟨hprev.1, ?_⟩⟩
              dsimp only [Alg2ProcInv]; erw [Function.update_self]
              exact ⟨(fun h => by cases h), hres, fun _ => hrd, Function.update_self _ _ _,
                fun h => by
                  rcases List.mem_map.1 h with ⟨z, hz, hid⟩
                  exact ((mem_eraseById_iff opId z g.lin).1 hz).2 hid⟩
            · have heq_fb : (st.cfg.shared.vec p != (st.cfg.localVar p).flipBit) = false := by
                rw [hfb, hrd]; cases st.cfg.shared.vec p <;> rfl
              simp only [execEvent, hsp, applyStepAction, alg2DetectableCAS, alg2With, alg2RecStep,
                liftAlg2Action, heq_fb, Bool.false_eq_true, ↓reduceIte,
                Function.update_eq_self] at hev
              injection hev with hev; subst hev
              refine ⟨g, alg2Inv_sameMem p hinv hwf' (Nat.le_succ _) rfl rfl rfl rfl
                (fun _ h => ⟨rfl, rfl, Function.update_of_ne h _ _, rfl, rfl, rfl, rfl⟩)
                (Or.inr hcp1) (hinv.cVer_eq p) (hinv.cVer_lt p) ⟨hprev.1, by
                  dsimp only [Alg2ProcInv]; erw [Function.update_self]
                  exact ⟨(fun h => by cases h), hres, hcp1, hrd, k, item, hk, hmem, hid, hkey,
                    hop, hrsp, hk1⟩⟩⟩
        | crSetResTrue =>
            rcases hp2 with ⟨_, hcp1, _, _, item, _, hmem, hid, _, hop, hrsp, _⟩
            simp only [execEvent, hsp, applyStepAction, alg2DetectableCAS, alg2With, alg2RecStep,
              liftAlg2Action] at hev
            injection hev with hev; subst hev
            refine ⟨g, alg2Inv_sameMem p hinv hwf' (Nat.le_succ _) rfl rfl rfl rfl
              (fun _ h => ⟨Function.update_of_ne h _ _, Function.update_of_ne h _ _,
                Function.update_of_ne h _ _, rfl, rfl, rfl, rfl⟩)
              (by simp [Function.update_self]; exact Or.inr hcp1)
              (hinv.cVer_eq p) (hinv.cVer_lt p) ⟨hprev.1, by
                dsimp only [Alg2ProcInv]; erw [Function.update_self]
                exact ⟨(fun h => by cases h), true, item, by simp [Function.update_self],
                  by simp [Function.update_self], hmem, hid, hop, hrsp⟩⟩⟩
        | crRetOk =>
            rcases hp2 with ⟨b, item, _, hcres, hmem, hid, _, hrsp⟩
            simp only [execEvent, hsp, applyStepAction, alg2DetectableCAS, alg2With, alg2RecStep,
              liftAlg2Action, List.getElem?_eq_getElem hsv.1] at hev
            injection hev with hev; subst hev
            exact ⟨g, alg2Inv_ret hinv (by simp [hsp, ProcStatus.opId?]) hsv.1
              (.ok (.casRes (st.cfg.localVar p).cres)) ⟨item, hmem, hid, hcres.symm ▸ hrsp⟩ hwf'⟩
        | crRetFail =>
            rcases hp2 with ⟨_, _, _, hnotin⟩
            simp only [execEvent, hsp, applyStepAction, alg2DetectableCAS, alg2With, alg2RecStep,
              liftAlg2Action, List.getElem?_eq_getElem hsv.1] at hev
            injection hev with hev; subst hev
            exact ⟨g, alg2Inv_ret hinv (by simp [hsp, ProcStatus.opId?]) hsv.1 .fail hnotin hwf'⟩
        | _ => exact False.elim hp2

private theorem alg2Inv_reachable (N : ℕ) (Val : Type) [DecidableEq Val] (vInit : Val)
    {st : ExecState (alg2DetectableCAS N Val vInit)}
    (hreach : Reachable (alg2DetectableCAS N Val vInit) st) :
    ∃ g : Alg2Ghost N Val, Alg2Inv st g := by
  rcases hreach with ⟨s, hs⟩
  have hgen : ∀ (s' : List (SchedEvent N (CASObjOp Val) Unit))
      (st₀ : ExecState (alg2DetectableCAS N Val vInit)),
      (∃ g₀, Alg2Inv st₀ g₀) → runSched (alg2DetectableCAS N Val vInit) st₀ s' = some st →
      ∃ g, Alg2Inv st g := by
    intro s'; induction s' with
    | nil =>
        intro st₀ hg₀ hrun; simp only [runSched, Option.some.injEq] at hrun; subst hrun; exact hg₀
    | cons ev rest ih =>
        intro st₀ ⟨g₀, hg₀⟩ hrun; simp only [runSched] at hrun
        cases hev : execEvent (alg2DetectableCAS N Val vInit) st₀ ev with
        | none => rw [hev] at hrun; cases hrun
        | some st₁ =>
            rw [hev] at hrun; refine ih st₁ ?_ hrun
            cases ev with
            | inv p op arg => exact alg2Inv_inv hg₀ hev
            | crash => exact ⟨g₀, alg2Inv_crash hg₀ hev⟩
            | recover p => exact ⟨g₀, alg2Inv_recover hg₀ hev⟩
            | step p => cases hsp : st₀.cfg.status p with
              | idle | crashed _ _ _ => simp [execEvent, hsp] at hev
              | running op arg _ _ =>
                  cases arg; cases op with
                  | read => exact alg2Inv_step_read hg₀ hsp hev
                  | cas _ _ => exact alg2Inv_step_cas hg₀ hsp hev
              | recovering op arg _ _ =>
                  cases arg; exact alg2Inv_step_rec hg₀ hsp hev
  exact hgen s (initExecState (alg2DetectableCAS N Val vInit)) ⟨_, alg2Inv_init N Val vInit⟩ hs

/-- **Lemma 2 (Ben-Baruch, Hendler, Rusanovsky 2020 — Repaired Algorithm 2 Correctness):**
`alg2DetectableCAS N Val vInit` (with the `[BBHR20-E2]` `old = new` no-op fast path) is
durably linearizable and detectable (`DLinAndDetectable`). -/
theorem alg2_dlin_and_detectable (N : ℕ) (Val : Type) [DecidableEq Val] (vInit : Val) :
    DLinAndDetectable (alg2DetectableCAS N Val vInit) := by
  intro st hreach; rcases alg2Inv_reachable N Val vInit hreach with ⟨g, hinv⟩
  refine ⟨g.lin.map KeyedLinItem.id, hinv.lin_nodup,
    fun _ hm => let ⟨_, hmem, hid⟩ := List.mem_map.1 hm; hid ▸ (hinv.lin_items _ hmem).1, ?_, ?_⟩
  · intro i; cases hout : st.hist[i].outcome with
    | none => trivial
    | some out => have hout' : st.hist[i.1].outcome = some out := hout; cases out with
      | fail => dsimp only; exact hinv.hist_fail i.1 i.isLt hout'
      | ok r =>
          rcases hinv.hist_ok i.1 i.isLt r hout' with ⟨item, hmem, hid, hresp⟩
          have hseq := seqEval_keyed_correct
            (fun j => match st.hist[j]? with | some e => e.op | none => st.hist[i].op)
            g.lin (casAbsObj Val vInit).init
            (fun x hx => by
              have ⟨hlt, hop, _⟩ := hinv.lin_items x hx
              simp [List.getElem?_eq_getElem hlt, hop])
            (fun j hj => casSeqStepOK_to_take vInit g.lin hinv.lin_stepOK j hj) item hmem
          rw [hid, hresp] at hseq
          dsimp only; convert hseq <;> first | rfl | (rename_i j; cases st.hist[j]? <;> rfl)
  · intro a b ha hb hab h₁ h₂ ⟨et, het, hle⟩
    have ha' : a < g.lin.length := by simpa using ha
    have hb' : b < g.lin.length := by simpa using hb
    have ⟨_, _, hinv_lt, _⟩ := hinv.lin_items g.lin[a] (List.getElem_mem ha')
    have ⟨_, _, _, _, _, hend_fn, _⟩ := hinv.lin_items g.lin[b] (List.getElem_mem hb')
    have hkey_le := keyedSorted_lt_fst_of_idx_lt hinv.lin_sorted ha' hb' hab
    have hlt_et := (hend_fn et (by
      simpa [(List.getElem_map _ : (g.lin.map KeyedLinItem.id)[b] = g.lin[b].id)] using het)).1
    have hle' : et ≤ st.hist[g.lin[a].id].invTime := by
      simpa [(List.getElem_map _ : (g.lin.map KeyedLinItem.id)[a] = g.lin[a].id)] using hle
    omega

end Algorithm2

end PNP.BenBaruchHR20BoundedDetectableAlgsTheorem
