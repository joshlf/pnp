/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Linarith
import PNP.Ovens23SwapModelCore

/-!
# Asynchronous Shared-Memory Object Model, Linearizability, and Consensus Hierarchy Core (Qadri 2016)

Foundational model for:
- Ammar Qadri, *"m-Consensus Objects Are Pretty Powerful"*,
  *20th International Conference on Principles of Distributed Systems (OPODIS 2016)*,
  LIPIcs Vol. 70, Article No. 27, pp. 27:1–27:14,
  `https://doi.org/10.4230/LIPIcs.OPODIS.2016.27`;
- Ammar Qadri, *"On the viability of the deterministic consensus hierarchy"*,
  *Theoretical Computer Science*, Vol. 826–827, pp. 2–11, 2020,
  `https://doi.org/10.1016/j.tcs.2018.02.004`.

## Contents

1. **Sequential Object Specifications (`Section 1`):**
   - `registerObjSpec`, `mConsensusObjSpec`, `testAndSetObjSpec`, `faiObjSpec`,
     `cappedFAIObjSpec`, `qrObjSpec` (with caller `pid : Fin n` embedded in `QrOp.compete`),
     and `omkObjSpec` (`O_{m,k}`) instantiated as `PNP.Ovens23SwapModelCore.ObjSpec`.
2. **Wait-Free Consensus & Inline Herlihy `(r + 2)`-Consensus Impossibility (`Section 2`):**
   - `WaitFreeTerm`, `BoundedWaitFree`, `SolvesWaitFreeConsensus`,
     and the self-contained Herlihy critical-configuration impossibility theorem
     `not_waitFreeConsensus_mConsensus_succ` showing `(r + 2)`-consensus objects and registers
     cannot solve wait-free consensus for `n ≥ r + 3` processes.
3. **Asynchronous Object Implementations & Linearizability (`Section 3`):**
   - `ObjImpl`, `ImplTraceState`, `stepTrace`, `execTrace`, `ValidSched`, `TraceInv`,
     `ValidSeqHistory`, `IsLinearization`, `LinearizableImpl`, `sortByKey`,
     `isLinearization_of_lp`, `BoundedWaitFreeImpl`, `WaitFreeImpl`, and
     `boundedWaitFreeImpl_implies_waitFreeImpl`.
4. **Object Flattening & Compositional Wrappers (`Section 4`):**
   - `flatSum`, `flatPack`, `flatUnpack`, `flatBaseObj`, `idObjImpl`,
     `idObjImpl_boundedWaitFreeLinImpl`, `CompImplState`, `composeImpl`,
     `composeImpl_isConsOrReg`, `CompDetAlgoState`, `composeDetAlgoWithImpl`,
     `unitObjSpec`, and `detAlgoAsObjImpl`.
-/

set_option autoImplicit false

namespace PNP.Qadri16AsyncObjectModelCore

open PNP.Ovens23SwapModelCore

/-! ## Section 1: Sequential Object Specifications -/

section ObjectSpecifications

/-- Operations supported by an atomic read/write register holding `Option V`
(`none` represents the initial sentinel `⊥`). -/
inductive RegOp (V : Type) where
  | read : RegOp V
  | write (val : Option V) : RegOp V
  deriving DecidableEq, Repr

/-- Atomic read/write register specification over value type `V`, initialized to `none` (`⊥`). -/
def registerObjSpec (V : Type) : ObjSpec where
  Dom := Option V
  init := none
  Op := RegOp V
  Resp := Option V
  spec := fun old op =>
    match op with
    | .read => (old, old)
    | .write w => (w, none)

/-- Internal state of an `m`-consensus object over proposal type `V`:
either `.fresh` (no proposal yet), `.active v k` (decided `v` with `k + 1` non-`⊥` responses
remaining), or `.exhausted` (all `m` non-`⊥` responses already returned). -/
inductive MConsDom (V : Type) where
  | fresh : MConsDom V
  | active (val : V) (remPred : ℕ) : MConsDom V
  | exhausted : MConsDom V
  deriving DecidableEq, Repr

/-- Number of non-`⊥` responses remaining in an `m`-consensus state. -/
def MConsDom.rem {V : Type} (m : ℕ) : MConsDom V → ℕ
  | .fresh => m
  | .active _ k => k + 1
  | .exhausted => 0

/-- Deterministic `m`-consensus object specification: the first `m` `propose` operations return
the argument of the first `propose`, and all subsequent operations return `none` (`⊥`). -/
def mConsensusObjSpec (m : ℕ) (V : Type) : ObjSpec where
  Dom := MConsDom V
  init := if m = 0 then .exhausted else .fresh
  Op := V
  Resp := Option V
  spec := fun st v =>
    match st with
    | .exhausted => (.exhausted, none)
    | .fresh =>
      match m with
      | 0 => (.exhausted, none)
      | 1 => (.exhausted, some v)
      | k + 2 => (.active v k, some v)
    | .active d 0 => (.exhausted, some d)
    | .active d (k + 1) => (.active d k, some d)

/-- Stepping an exhausted `m`-consensus object leaves it exhausted and returns `none`. -/
@[simp]
theorem mConsensus_spec_exhausted (m : ℕ) {V : Type} (v : V) :
    (mConsensusObjSpec m V).spec .exhausted v = (.exhausted, none) := rfl

/-- The remaining non-`⊥` response count drops by `1` (clamped at `0`) on every `propose`. -/
theorem mConsensus_rem_step (m : ℕ) {V : Type} (st : MConsDom V) (v : V) :
    MConsDom.rem m ((mConsensusObjSpec m V).spec st v).1 = MConsDom.rem m st - 1 := by
  cases st with
  | exhausted => rfl
  | fresh =>
    rcases m with _ | _ | k
    · rfl
    · rfl
    · rfl
  | active d k =>
    cases k <;> rfl

/-- A `propose` operation returns `some _` iff `MConsDom.rem m st > 0`. -/
theorem mConsensus_resp_isSome_iff (m : ℕ) {V : Type} (st : MConsDom V) (v : V) :
    ((mConsensusObjSpec m V).spec st v).2.isSome ↔ 0 < MConsDom.rem m st := by
  cases st with
  | exhausted => simp [MConsDom.rem, mConsensusObjSpec]
  | fresh =>
    rcases m with _ | _ | k <;> simp [MConsDom.rem, mConsensusObjSpec]
  | active d k =>
    cases k <;> simp [MConsDom.rem, mConsensusObjSpec]

/-- A state of `m`-consensus with `rem = 0` (when `m > 0`) is necessarily `.exhausted`. -/
theorem mConsensus_eq_exhausted_of_rem_zero {m : ℕ} (hm : 0 < m) {V : Type}
    {st : MConsDom V} (hrem : MConsDom.rem m st = 0) : st = .exhausted := by
  cases st with
  | exhausted => rfl
  | fresh => simp [MConsDom.rem] at hrem; omega
  | active d k => simp [MConsDom.rem] at hrem

/-- Starting from `.active d k`, any two consecutive `propose` operations leave the exact same
domain state regardless of their arguments or order. -/
theorem mConsensus_active_two_comm (m : ℕ) {V : Type} (d v₀ v₁ w₀ w₁ : V) (k : ℕ) :
    ((mConsensusObjSpec m V).spec ((mConsensusObjSpec m V).spec (.active d k) v₀).1 v₁).1 =
    ((mConsensusObjSpec m V).spec ((mConsensusObjSpec m V).spec (.active d k) w₀).1 w₁).1 := by
  rcases k with _ | _ | k' <;> rfl

/-- After `t` sequential `propose` operations from `st`, `rem` drops by `t`. -/
def mConsensusRun {V : Type} (m : ℕ) : MConsDom V → List V → MConsDom V
  | st, [] => st
  | st, v :: vs => mConsensusRun m ((mConsensusObjSpec m V).spec st v).1 vs

/-- Remaining count after running `vs` on `m`-consensus equals `rem - vs.length`. -/
theorem mConsensus_rem_run (m : ℕ) {V : Type} (st : MConsDom V) (vs : List V) :
    MConsDom.rem m (mConsensusRun m st vs) = MConsDom.rem m st - vs.length := by
  induction vs generalizing st with
  | nil => simp [mConsensusRun]
  | cons v vs ih =>
    have hih := ih (((mConsensusObjSpec m V).spec st v).1)
    change MConsDom.rem m (mConsensusRun m ((mConsensusObjSpec m V).spec st v).1 vs) =
      MConsDom.rem m st - (vs.length + 1)
    rw [hih, mConsensus_rem_step]
    omega

/-- After `m` proposals from `.fresh` (`m > 0`), an `m`-consensus object is `.exhausted`. -/
theorem mConsensus_run_fresh_exhausted {m : ℕ} (hm : 0 < m) {V : Type} (vs : List V)
    (hlen : m ≤ vs.length) : mConsensusRun m .fresh vs = .exhausted := by
  apply mConsensus_eq_exhausted_of_rem_zero hm
  rw [mConsensus_rem_run]
  simp [MConsDom.rem]
  omega

/-- Test-and-set object specification: first invocation returns `true`, all others `false`. -/
def testAndSetObjSpec : ObjSpec where
  Dom := Bool
  init := false
  Op := Unit
  Resp := Bool
  spec := fun b _ => (true, !b)

/-- Unbounded fetch-and-increment object specification initialized to `1`. -/
def faiObjSpec : ObjSpec where
  Dom := ℕ
  init := 1
  Op := Unit
  Resp := ℕ
  spec := fun c _ => (c + 1, c)

/-- `cap`-capped fetch-and-increment object specification initialized to `1`:
returns `1, ..., cap` to the first `cap` calls and `cap + 1` to all subsequent calls. -/
def cappedFAIObjSpec (cap : ℕ) : ObjSpec where
  Dom := ℕ
  init := 1
  Op := Unit
  Resp := ℕ
  spec := fun c _ => if c ≤ cap then (c + 1, c) else (cap + 1, cap + 1)

/-- Operations supported by a `Q_r` object in an `n`-process system:
`compete pid` carries the caller's `pid : Fin n` so `query` can return the winner's identity. -/
inductive QrOp (n : ℕ) where
  | compete (pid : Fin n) : QrOp n
  | query : QrOp n
  deriving DecidableEq, Repr

/-- Responses returned by a `Q_r` object in an `n`-process system. -/
inductive QrResp (n : ℕ) where
  | compete (won : Bool) : QrResp n
  | query (winner : Option (Fin n)) : QrResp n
  deriving DecidableEq, Repr

/-- Sequential state of a `Q_r` object: optional winner `pid` and count of `query` calls served
after the first `compete`. -/
structure QrState (n : ℕ) where
  -- Winner `pid`, or `none` if no `compete` has executed yet.
  winner : Option (Fin n)
  -- Number of post-winner `query` operations that have already returned the winner.
  queriesUsed : ℕ
  deriving DecidableEq, Repr

/-- Sequential specification of Qadri's `Q_r` object for `n` processes (`r ≥ 0`). -/
def qrObjSpec (r n : ℕ) : ObjSpec where
  Dom := QrState n
  init := ⟨none, 0⟩
  Op := QrOp n
  Resp := QrResp n
  spec := fun st op =>
    match op with
    | .compete pid =>
      match st.winner with
      | none => (⟨some pid, st.queriesUsed⟩, .compete true)
      | some _ => (st, .compete false)
    | .query =>
      match st.winner with
      | none => (st, .query none)
      | some w =>
        if st.queriesUsed < r then
          (⟨some w, st.queriesUsed + 1⟩, .query (some w))
        else
          (st, .query none)

/-- Sequential state of an Afek–Ellen–Gafni `O_{m,k}` object over value type `V`. -/
structure OmkState (k : ℕ) (V : Type) where
  -- Total number of `suggest` operations processed so far.
  count : ℕ
  -- First argument `a_g` recorded for each 0-indexed group `g : Fin k`.
  groupVal : Fin k → Option V

/-- Sequential specification of Afek–Ellen–Gafni's `O_{m,k}` object (`m, k ≥ 2`) over `V`:
processes `k` prefix blocks of `m` operations (`A_1^m ... A_k^m`) followed by `k - 1`
suffix operations (`A_{k-1} ... A_1`), then returns `none` (`⊥`). -/
def omkObjSpec (m k : ℕ) (V : Type) : ObjSpec where
  Dom := OmkState k V
  init := ⟨0, fun _ => none⟩
  Op := V
  Resp := Option V
  spec := fun st v =>
    if hmk : 0 < m ∧ 0 < k then
      if hc : st.count < k * m then
        let g : Fin k := ⟨st.count / m, Nat.div_lt_of_lt_mul (by linarith)⟩
        if st.count % m = 0 then
          (⟨st.count + 1, Function.update st.groupVal g (some v)⟩, some v)
        else
          (⟨st.count + 1, st.groupVal⟩, st.groupVal g)
      else if hs : st.count < k * m + (k - 1) then
        let idx := st.count - k * m
        let g : Fin k := ⟨k - 2 - idx, by omega⟩
        (⟨st.count + 1, st.groupVal⟩, st.groupVal g)
      else
        (⟨st.count + 1, st.groupVal⟩, none)
    else
      (st, none)

/-- Classification of primitive shared objects used in Qadri's constructions:
either a read/write register over some type `V` or an `M`-consensus object over some type `V`. -/
def IsConsOrReg (M : ℕ) (S : ObjSpec) : Prop :=
  (∃ V : Type, S = registerObjSpec V) ∨ (∃ V : Type, S = mConsensusObjSpec M V)

end ObjectSpecifications

/-! ## Section 2: Wait-Free Consensus & Herlihy `(r + 2)`-Consensus Impossibility -/

section WaitFreeConsensus

/-- Agreement for an arbitrary-value `DetAlgo` consensus algorithm: all decided processes
in any reachable configuration agree on the same decision value. -/
def Agreement {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : DetAlgo n numObj obj InVal OutVal) : Prop :=
  ∀ (C : DetConfig A), A.Reachable C →
    ∀ (p q : Fin n) (u v : OutVal),
      A.decided (C.procState p) = some u →
      A.decided (C.procState q) = some v → u = v

/-- Process `p` appears infinitely often in the infinite step schedule `f : ℕ → Fin n`. -/
def InfOften {n : ℕ} (f : ℕ → Fin n) (p : Fin n) : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ f k = p

/-- Unbounded asynchronous wait-free termination: from any input assignment, any process `p`
that takes infinitely many steps in an arbitrary interleaved schedule `f : ℕ → Fin n` decides
after finitely many steps. -/
def WaitFreeTerm {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : DetAlgo n numObj obj InVal OutVal) : Prop :=
  ∀ (inp : Fin n → InVal) (p : Fin n) (f : ℕ → Fin n),
    InfOften f p →
    ∃ k : ℕ, (A.decided ((A.exec (A.initConfig inp) (List.ofFn (fun i : Fin k => f i))).procState p)).isSome

/-- Bounded wait-free termination: for every input and process `p`, there exists a step bound `B`
such that `p` has decided in any finite schedule containing at least `B` steps of `p`. -/
def BoundedWaitFree {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    (A : DetAlgo n numObj obj InVal OutVal) : Prop :=
  ∀ (inp : Fin n → InVal) (p : Fin n),
    ∃ B : ℕ, ∀ α : List (Fin n),
      B ≤ α.count p → (A.decided ((A.exec (A.initConfig inp) α).procState p)).isSome

/-- Full correctness of a wait-free consensus algorithm over value type `Val`. -/
structure SolvesWaitFreeConsensus {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {Val : Type} (A : DetAlgo n numObj obj Val Val) : Prop where
  -- All deciding processes agree on the same value.
  agreement : Agreement A
  -- Every decided value equals some process's input.
  validity : A.Validity
  -- Every process taking infinitely many steps decides in finite time.
  waitFree : WaitFreeTerm A

/-- Full correctness of a step-bounded wait-free consensus algorithm over value type `Val`. -/
structure SolvesBoundedWaitFreeConsensus {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    {Val : Type} (A : DetAlgo n numObj obj Val Val) : Prop where
  -- All deciding processes agree on the same value.
  agreement : Agreement A
  -- Every decided value equals some process's input.
  validity : A.Validity
  -- Every process decides within a fixed number of its own steps.
  boundedWaitFree : BoundedWaitFree A

/-- Split `List.ofFn` at `m + 1` into prefix `m` and final element. -/
theorem ofFn_succ_eq_append {α : Type} (f : ℕ → α) (m : ℕ) :
    List.ofFn (fun i : Fin (m + 1) => f i.val) =
    List.ofFn (fun i : Fin m => f i.val) ++ [f m] := by
  rw [List.ofFn_succ', List.concat_eq_append]
  simp

-- Helper: find the k-th occurrence of `p` in an `InfOften` schedule `f`.
private theorem infOften_count_ge {n : ℕ} {f : ℕ → Fin n} {p : Fin n} (hf : InfOften f p) :
    ∀ B : ℕ, ∃ k : ℕ, B ≤ (List.ofFn (fun i : Fin k => f i)).count p := by
  intro B
  induction B with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ b ih =>
    rcases ih with ⟨k, hk⟩
    obtain ⟨m, hkm, hfm⟩ := hf k
    refine ⟨m + 1, ?_⟩
    have hsplit := ofFn_succ_eq_append f m
    have hsplit2 : ∀ t : ℕ, k ≤ t →
        (List.ofFn (fun i : Fin k => f i)).count p ≤
        (List.ofFn (fun i : Fin t => f i)).count p := by
      intro t hkt
      induction t with
      | zero =>
        have hk0 : k = 0 := Nat.eq_zero_of_le_zero hkt
        subst hk0
        exact Nat.le_refl _
      | succ t' iht =>
        by_cases hkt' : k ≤ t'
        · have hs := ofFn_succ_eq_append f t'
          rw [hs, List.count_append]
          exact Nat.le_trans (iht hkt') (Nat.le_add_right _ _)
        · have hkt_eq : k = t' + 1 := by omega
          subst hkt_eq
          exact Nat.le_refl _
    have hkm_count := hsplit2 m hkm
    rw [hsplit, List.count_append, List.count_cons, List.count_nil]
    simp only [hfm, beq_self_eq_true, ↓reduceIte]
    omega

/-- Bounded wait-free termination implies general wait-free termination. -/
theorem boundedWaitFree_implies_waitFreeTerm {n numObj : ℕ}
    {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    {A : DetAlgo n numObj obj InVal OutVal} (hb : BoundedWaitFree A) : WaitFreeTerm A := by
  intro inp p f hf
  obtain ⟨B, hB⟩ := hb inp p
  obtain ⟨k, hk⟩ := infOften_count_ge hf B
  exact ⟨k, hB _ hk⟩

/-- Every bounded wait-free consensus solver solves general wait-free consensus. -/
theorem solvesWaitFreeConsensus_of_bounded {n numObj : ℕ}
    {obj : Fin numObj → ObjSpec} {Val : Type} {A : DetAlgo n numObj obj Val Val}
    (h : SolvesBoundedWaitFreeConsensus A) : SolvesWaitFreeConsensus A where
  agreement := h.agreement
  validity := h.validity
  waitFree := boundedWaitFree_implies_waitFreeTerm h.boundedWaitFree

/-- General wait-free termination implies obstruction-freedom (`SoloTerm`). -/
theorem waitFreeTerm_implies_obstructionFree {n numObj : ℕ}
    {obj : Fin numObj → ObjSpec} {InVal OutVal : Type}
    {A : DetAlgo n numObj obj InVal OutVal} (hwf : WaitFreeTerm A) : A.ObstructionFree := by
  intro C hC p
  rcases hC with ⟨inp, α, rfl⟩
  let f : ℕ → Fin n := fun i => if h : i < α.length then α[i] else p
  have hinf : InfOften f p := fun N => ⟨max N α.length, Nat.le_max_left _ _, by
    have hge : ¬ max N α.length < α.length := by omega
    simp [f, hge]⟩
  obtain ⟨k, hk⟩ := hwf inp p f hinf
  by_cases hka : k ≤ α.length
  · have hpref : List.ofFn (fun i : Fin k => f i) ++ α.drop k = α := by
      apply List.ext_getElem
      · simp [List.length_append, List.length_ofFn, List.length_drop]; omega
      · intro i hi1 hi2
        by_cases hik : i < k
        · rw [List.getElem_append_left (by simp [List.length_ofFn]; exact hik)]
          simp [f, Nat.lt_of_lt_of_le hik hka]
        · rw [List.getElem_append_right (by simp [List.length_ofFn]; omega)]
          simp [List.length_ofFn, List.getElem_drop]
          congr 1; omega
    have hdec : (A.decided ((A.exec (A.initConfig inp) α).procState p)).isSome := by
      cases hdv : A.decided ((A.exec (A.initConfig inp) (List.ofFn (fun i : Fin k => f i))).procState p) with
      | none => simp [hdv] at hk
      | some v =>
        rw [← hpref, A.exec_append, A.exec_decided_mono _ _ hdv]
        rfl
    exact ⟨0, by simpa using hdec⟩
  · have hsuf : List.ofFn (fun i : Fin k => f i) = α ++ List.replicate (k - α.length) p := by
      apply List.ext_getElem
      · simp [List.length_append, List.length_ofFn, List.length_replicate]; omega
      · intro i hi1 hi2
        by_cases hia : i < α.length
        · rw [List.getElem_append_left hia]
          simp [f, hia]
        · rw [List.getElem_append_right (by omega), List.getElem_replicate]
          simp [f, hia]
    rw [hsuf, A.exec_append] at hk
    exact ⟨k - α.length, hk⟩

/-- `v` is reachable as some process's decision from configuration `C`. -/
def CanDecide {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal : Type}
    (A : DetAlgo n numObj obj InVal Bool) (C : DetConfig A) (v : Bool) : Prop :=
  ∃ (α : List (Fin n)) (p : Fin n), A.decided ((A.exec C α).procState p) = some v

/-- Configuration `C` is bivalent (`false` and `true` are both reachable). -/
def Bivalent {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal : Type}
    (A : DetAlgo n numObj obj InVal Bool) (C : DetConfig A) : Prop :=
  CanDecide A C false ∧ CanDecide A C true

/-- Configuration `C` is `v`-univalent (`v` is reachable and `!v` is unreachable). -/
def Univalent {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal : Type}
    (A : DetAlgo n numObj obj InVal Bool) (C : DetConfig A) (v : Bool) : Prop :=
  CanDecide A C v ∧ ¬ CanDecide A C (!v)

-- Helper: `CanDecide` transfers along solo/subset indistinguishability.
private theorem canDecide_of_indist {n numObj : ℕ} {obj : Fin numObj → ObjSpec} {InVal : Type}
    (A : DetAlgo n numObj obj InVal Bool) {C₁ C₂ : DetConfig A} {p : Fin n}
    (hp : C₁.procState p = C₂.procState p) (hO : C₁.objVal = C₂.objVal)
    {t : ℕ} {v : Bool} (hdec : A.decided ((A.exec C₁ (List.replicate t p)).procState p) = some v) :
    CanDecide A C₂ v := by
  have hrep := A.exec_indist_all_obj C₁ C₂ (List.replicate t p) (P := fun q => q = p)
    (fun q hq => hq ▸ hp) hO (fun q hq => List.eq_of_mem_replicate hq)
  exact ⟨List.replicate t p, p, by rw [← hrep.1 p rfl]; exact hdec⟩

-- Helper: any finite schedule `f : ℕ → Fin n` on nonempty `Fin n` hits some process infinitely often.
private theorem pigeonhole_infOften {n : ℕ} (f : ℕ → Fin n) :
    ∃ p : Fin n, InfOften f p := by
  by_contra hnone
  have hbound : ∀ p : Fin n, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → f k ≠ p := by
    intro p
    by_contra hinf
    apply hnone
    exact ⟨p, fun N => by
      by_contra hno
      apply hinf
      exact ⟨N, fun k hk heq => hno ⟨k, hk, heq⟩⟩⟩
  choose N hN using hbound
  let M : ℕ := (List.finRange n).foldl (fun acc p => max acc (N p)) 0
  have hle : ∀ p : Fin n, N p ≤ M := by
    intro p
    have hfold : ∀ (acc : ℕ) (xs : List (Fin n)),
        (∀ q ∈ xs, N q ≤ xs.foldl (fun a x => max a (N x)) acc) ∧
        acc ≤ xs.foldl (fun a x => max a (N x)) acc := by
      intro acc xs
      induction xs generalizing acc with
      | nil =>
        constructor
        · intro _ h; cases h
        · exact Nat.le_refl _
      | cons x xs ih =>
        obtain ⟨ih1, ih2⟩ := ih (max acc (N x))
        constructor
        · intro q hq
          rcases List.mem_cons.1 hq with rfl | hq
          · exact Nat.le_trans (Nat.le_max_right _ _) ih2
          · exact ih1 q hq
        · exact Nat.le_trans (Nat.le_max_left _ _) ih2
    exact (hfold 0 (List.finRange n)).1 p (List.mem_finRange p)
  exact hN (f M) M (hle (f M)) rfl

-- Helper: if `A.decided (C.procState p) = some v`, then `C` is not bivalent.
private theorem not_bivalent_of_decided {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    (A : DetAlgo n numObj obj Bool Bool) (hsol : SolvesWaitFreeConsensus A)
    {C : DetConfig A} (hC : A.Reachable C) {p : Fin n} {v : Bool}
    (hdec : A.decided (C.procState p) = some v) : ¬ Bivalent A C := by
  rintro ⟨hf, ht⟩
  have hneg : CanDecide A C (!v) := by
    cases v
    · exact ht
    · exact hf
  rcases hneg with ⟨α, q, hq⟩
  have hp := A.exec_decided_mono C α hdec
  have heq := hsol.agreement (A.exec C α) (A.reachable_exec hC α) p q v (!v) hp hq
  cases v <;> simp at heq

-- Helper: in any reachable configuration, `CanDecide A C` holds for at least one Bool.
private theorem exists_canDecide_reachable {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    (hn : 0 < n) (A : DetAlgo n numObj obj Bool Bool) (hsol : SolvesWaitFreeConsensus A)
    {C : DetConfig A} (hC : A.Reachable C) : ∃ v : Bool, CanDecide A C v := by
  let p0 : Fin n := ⟨0, hn⟩
  obtain ⟨t, ht⟩ := waitFreeTerm_implies_obstructionFree hsol.waitFree C hC p0
  cases hd : A.decided ((A.exec C (List.replicate t p0)).procState p0) with
  | none => simp [hd] at ht
  | some v => exact ⟨v, List.replicate t p0, p0, hd⟩

-- Helper: existence of a bivalent initial configuration for `n ≥ 2`.
private theorem exists_bivalent_init {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    (hn : 2 ≤ n) (A : DetAlgo n numObj obj Bool Bool) (hsol : SolvesWaitFreeConsensus A) :
    ∃ inp : Fin n → Bool, Bivalent A (A.initConfig inp) := by
  let inpK : ℕ → Fin n → Bool := fun k p => if p.val < k then true else false
  have hnot0 : ¬ CanDecide A (A.initConfig (inpK 0)) true := by
    rintro ⟨α, p, hp⟩
    obtain ⟨q, hq⟩ := hsol.validity (inpK 0) α p true hp
    simp [inpK] at hq
  have hnotN : ¬ CanDecide A (A.initConfig (inpK n)) false := by
    rintro ⟨α, p, hp⟩
    obtain ⟨q, hq⟩ := hsol.validity (inpK n) α p false hp
    simp [inpK, q.isLt] at hq
  by_contra hnone
  have huni : ∀ k : ℕ, ∃ v : Bool, Univalent A (A.initConfig (inpK k)) v := by
    intro k
    obtain ⟨v, hv⟩ := exists_canDecide_reachable (by omega) A hsol (A.reachable_init (inpK k))
    refine ⟨v, hv, fun hneg => hnone ⟨inpK k, ?_⟩⟩
    cases v
    · exact ⟨hv, hneg⟩
    · exact ⟨hneg, hv⟩
  let valK : ℕ → Bool := fun k => Classical.choose (huni k)
  have hval0 : valK 0 = false := by
    have hv := (Classical.choose_spec (huni 0)).1
    change CanDecide A (A.initConfig (inpK 0)) (valK 0) at hv
    cases hcv : valK 0
    · rfl
    · rw [hcv] at hv; exact False.elim (hnot0 hv)
  have hvalN : valK n = true := by
    have hv := (Classical.choose_spec (huni n)).1
    change CanDecide A (A.initConfig (inpK n)) (valK n) at hv
    cases hcv : valK n
    · rw [hcv] at hv; exact False.elim (hnotN hv)
    · rfl
  have hex : ∃ k : ℕ, k < n ∧ valK k = false ∧ valK (k + 1) = true := by
    clear hnone hnot0 hnotN
    suffices ∀ m : ℕ, valK m = true → valK 0 = false →
        ∃ k : ℕ, k < m ∧ valK k = false ∧ valK (k + 1) = true by
      exact this n hvalN hval0
    intro m hm h0
    induction m with
    | zero => rw [h0] at hm; cases hm
    | succ m' ih =>
      cases hvm : valK m' with
      | false => exact ⟨m', Nat.lt_succ_self m', hvm, hm⟩
      | true =>
        obtain ⟨k, hkm, hk1, hk2⟩ := ih hvm
        exact ⟨k, Nat.lt_trans hkm (Nat.lt_succ_self m'), hk1, hk2⟩
  rcases hex with ⟨k, hkn, hk0, hk1⟩
  let pstar : Fin n := ⟨k, hkn⟩
  let qother : Fin n := if h : k = 0 then ⟨1, hn⟩ else ⟨0, by omega⟩
  have hne : qother ≠ pstar := by
    by_cases hk : k = 0
    · simp [qother, pstar, hk, Fin.ext_iff]
    · simp [qother, pstar, hk, Fin.ext_iff]; omega
  have hinit_eq : (A.initConfig (inpK k)).procState qother =
      (A.initConfig (inpK (k + 1))).procState qother := by
    simp only [DetAlgo.initConfig]
    congr 1
    simp only [inpK]
    have hqne : qother.val ≠ k := fun h => hne (Fin.ext h)
    have hiff : (qother.val < k) ↔ (qother.val < k + 1) := by omega
    by_cases hlt : qother.val < k
    · have hlt1 : qother.val < k + 1 := hiff.1 hlt
      simp [hlt, hlt1]
    · have hlt1 : ¬ qother.val < k + 1 := fun h => hlt (hiff.2 h)
      simp [hlt, hlt1]
  have hof := waitFreeTerm_implies_obstructionFree hsol.waitFree
    (A.initConfig (inpK k)) (A.reachable_init _) qother
  obtain ⟨t, ht⟩ := hof
  cases hdec : A.decided ((A.exec (A.initConfig (inpK k)) (List.replicate t qother)).procState qother) with
  | none => simp [hdec] at ht
  | some v =>
    have hcan1 : CanDecide A (A.initConfig (inpK k)) v := ⟨List.replicate t qother, qother, hdec⟩
    have hcan2 : CanDecide A (A.initConfig (inpK (k + 1))) v :=
      canDecide_of_indist A hinit_eq rfl hdec
    have hspec0 := Classical.choose_spec (huni k)
    have hspec1 := Classical.choose_spec (huni (k + 1))
    change Univalent A (A.initConfig (inpK k)) (valK k) at hspec0
    change Univalent A (A.initConfig (inpK (k + 1))) (valK (k + 1)) at hspec1
    rw [hk0] at hspec0
    rw [hk1] at hspec1
    cases v
    · exact hspec1.2 hcan2
    · exact hspec0.2 hcan1

-- Helper: any bivalent reachable configuration reaches a critical bivalent configuration.
private theorem exists_critical_bivalent {n numObj : ℕ} {obj : Fin numObj → ObjSpec}
    (A : DetAlgo n numObj obj Bool Bool) (hsol : SolvesWaitFreeConsensus A)
    {C₀ : DetConfig A} (hC₀ : A.Reachable C₀) (hbiv₀ : Bivalent A C₀) :
    ∃ C : DetConfig A, A.Reachable C ∧ Bivalent A C ∧ ∀ p : Fin n, ¬ Bivalent A (A.step C p) := by
  by_contra hnocrit
  have hstep : ∀ C : DetConfig A, A.Reachable C → Bivalent A C →
      ∃ p : Fin n, Bivalent A (A.step C p) := by
    intro C hC hbiv
    by_contra hnone
    apply hnocrit
    exact ⟨C, hC, hbiv, fun p hp => hnone ⟨p, hp⟩⟩
  let nextCfg : (C : {C : DetConfig A // A.Reachable C ∧ Bivalent A C}) →
      {p : Fin n // ∃ C' : DetConfig A, C' = A.step C.1 p ∧ A.Reachable C' ∧ Bivalent A C'} :=
    fun C =>
      let p := Classical.choose (hstep C.1 C.2.1 C.2.2)
      ⟨p, A.step C.1 p, rfl, A.reachable_exec C.2.1 [p], Classical.choose_spec (hstep C.1 C.2.1 C.2.2)⟩
  let seq : ℕ → {C : DetConfig A // A.Reachable C ∧ Bivalent A C} :=
    Nat.rec ⟨C₀, hC₀, hbiv₀⟩ (fun _ cur =>
      let nxt := nextCfg cur
      ⟨A.step cur.1 nxt.1, A.reachable_exec cur.2.1 [nxt.1], by
        rcases nxt.2 with ⟨C', hC', _, hb'⟩
        rw [← hC']; exact hb'⟩)
  let stepP : ℕ → Fin n := fun t => (nextCfg (seq t)).1
  obtain ⟨pstar, hpinf⟩ := pigeonhole_infOften stepP
  have hC0_copy := hC₀
  rcases hC0_copy with ⟨inp, α, hα⟩
  let f : ℕ → Fin n := fun t => if h : t < α.length then α[t] else stepP (t - α.length)
  have hf_inf : InfOften f pstar := by
    intro N
    obtain ⟨k, hkN, hfk⟩ := hpinf N
    refine ⟨α.length + k, by omega, ?_⟩
    have hge : ¬ α.length + k < α.length := by omega
    simp [f, hge, hfk]
  obtain ⟨K, hK⟩ := hsol.waitFree inp pstar f hf_inf
  have hexec_seq : ∀ m : ℕ, A.exec C₀ (List.ofFn (fun i : Fin m => stepP i)) = (seq m).1 := by
    intro m
    induction m with
    | zero => simp [seq]
    | succ m ih =>
      have hsplit := ofFn_succ_eq_append stepP m
      rw [hsplit, A.exec_append, ih]
      rfl
  by_cases hKa : K ≤ α.length
  · have hpref : List.ofFn (fun i : Fin K => f i) ++ α.drop K = α := by
      apply List.ext_getElem
      · simp [List.length_append, List.length_ofFn, List.length_drop]; omega
      · intro i hi1 hi2
        by_cases hik : i < K
        · rw [List.getElem_append_left (by simp [List.length_ofFn]; exact hik)]
          simp [f, Nat.lt_of_lt_of_le hik hKa]
        · rw [List.getElem_append_right (by simp [List.length_ofFn]; omega)]
          simp [List.length_ofFn, List.getElem_drop]
          congr 1; omega
    cases hdv : A.decided ((A.exec (A.initConfig inp) (List.ofFn (fun i : Fin K => f i))).procState pstar) with
    | none => simp [hdv] at hK
    | some v =>
      have hC0dec : A.decided (C₀.procState pstar) = some v := by
        rw [← hα, ← hpref, A.exec_append]
        exact A.exec_decided_mono _ _ hdv
      exact not_bivalent_of_decided A hsol hC₀ hC0dec hbiv₀
  · have hsplit : List.ofFn (fun i : Fin K => f i) =
        α ++ List.ofFn (fun i : Fin (K - α.length) => stepP i) := by
      apply List.ext_getElem
      · simp [List.length_append, List.length_ofFn]; omega
      · intro i hi1 hi2
        by_cases hia : i < α.length
        · rw [List.getElem_append_left hia]
          simp [f, hia]
        · rw [List.getElem_append_right (by omega)]
          simp [f, hia]
    rw [hsplit, A.exec_append, hα, hexec_seq] at hK
    cases hdv : A.decided ((seq (K - α.length)).1.procState pstar) with
    | none => simp [hdv] at hK
    | some v =>
      exact not_bivalent_of_decided A hsol (seq (K - α.length)).2.1 hdv (seq (K - α.length)).2.2

-- Helpers for casting `ObjSpec` fields along `S₁ = S₂`.
private def castDom {S₁ S₂ : ObjSpec} (h : S₁ = S₂) : S₁.Dom → S₂.Dom := fun d => h ▸ d
private def castOp {S₁ S₂ : ObjSpec} (h : S₁ = S₂) : S₁.Op → S₂.Op := fun op => h ▸ op
private def castOpInv {S₁ S₂ : ObjSpec} (h : S₁ = S₂) : S₂.Op → S₁.Op := fun op => h.symm ▸ op

private theorem spec_fst_cast {S₁ S₂ : ObjSpec} (h : S₁ = S₂) (d : S₁.Dom) (op : S₁.Op) :
    castDom h (S₁.spec d op).1 = (S₂.spec (castDom h d) (castOp h op)).1 := by
  cases h; rfl

private theorem castOp_inv {S₁ S₂ : ObjSpec} (h : S₁ = S₂) (op : S₂.Op) :
    castOp h (castOpInv h op) = op := by
  cases h; rfl

private theorem castOpInv_castOp {S₁ S₂ : ObjSpec} (h : S₁ = S₂) (op : S₁.Op) :
    castOpInv h (castOp h op) = op := by
  cases h; rfl

private theorem sigma_eq_of_fst_eq {α : Type} {β : α → Type} (x : Σ a, β a) (a₀ : α)
    (h : x.1 = a₀) : x = ⟨a₀, h ▸ x.2⟩ := by
  cases x; cases h; rfl

private theorem reg_spec_snd_read {S : ObjSpec} {V : Type} (h : S = registerObjSpec V)
    (d : S.Dom) (opa opb : S.Op) (hread : castOp h opa = RegOp.read) :
    (S.spec (S.spec d opa).1 opb).2 = (S.spec d opb).2 := by
  subst h; cases hread; rfl

private theorem reg_spec_snd_write {S : ObjSpec} {V : Type} (h : S = registerObjSpec V)
    (d : S.Dom) (opa opb : S.Op) {w : Option V} (hw : castOp h opb = RegOp.write w) :
    (S.spec (S.spec d opa).1 opb).2 = (S.spec d opb).2 := by
  subst h; cases hw; rfl

private theorem castDom_inj {S₁ S₂ : ObjSpec} (h : S₁ = S₂) {d₁ d₂ : S₁.Dom}
    (heq : castDom h d₁ = castDom h d₂) : d₁ = d₂ := by
  cases h; exact heq

-- Helper: execute steps when every step applies `propose` to the same `m`-consensus object `o`.
private theorem exec_propose_mConsensus {n numObj r : ℕ} {obj : Fin numObj → ObjSpec}
    {V : Type} (A : DetAlgo n numObj obj Bool Bool)
    (o : Fin numObj) (ho : obj o = mConsensusObjSpec (r + 2) V)
    (C : DetConfig A) (ps : List (Fin n)) (hnodup : ps.Nodup)
    (hpoised : ∀ p ∈ ps, A.decided (C.procState p) = none ∧
      ∃ v : V, A.nextAct p (C.procState p) = some ⟨o, castOpInv ho v⟩) :
    ∃ (vs : List V), vs.length = ps.length ∧
      (∀ o' : Fin numObj, o' ≠ o → (A.exec C ps).objVal o' = C.objVal o') ∧
      (∀ q : Fin n, q ∉ ps → (A.exec C ps).procState q = C.procState q) ∧
      castDom ho ((A.exec C ps).objVal o) =
        mConsensusRun (r + 2) (castDom ho (C.objVal o)) vs := by
  induction ps generalizing C with
  | nil =>
    exact ⟨[], rfl, fun _ _ => rfl, fun _ _ => rfl, rfl⟩
  | cons p ps ih =>
    rcases List.nodup_cons.1 hnodup with ⟨hpnot, hnodup'⟩
    obtain ⟨hpdec, vp, hpact⟩ := hpoised p List.mem_cons_self
    have hstep_o' : ∀ o' : Fin numObj, o' ≠ o → (A.step C p).objVal o' = C.objVal o' := by
      intro o' ho'
      unfold DetAlgo.step
      rw [hpdec, hpact]
      simp [ho']
    have hstep_q : ∀ q : Fin n, q ≠ p → (A.step C p).procState q = C.procState q :=
      fun q hq => A.step_procState_ne C p hq
    have hstep_o : castDom ho ((A.step C p).objVal o) =
        ((mConsensusObjSpec (r + 2) V).spec (castDom ho (C.objVal o)) vp).1 := by
      unfold DetAlgo.step
      rw [hpdec, hpact]
      dsimp only
      simp only [↓reduceDIte]
      have hinv := castOp_inv ho vp
      rw [spec_fst_cast ho (C.objVal o) (castOpInv ho vp), hinv]
    have hpoised' : ∀ q ∈ ps, A.decided ((A.step C p).procState q) = none ∧
        ∃ v : V, A.nextAct q ((A.step C p).procState q) = some ⟨o, castOpInv ho v⟩ := by
      intro q hq
      have hne : q ≠ p := fun h => hpnot (h ▸ hq)
      rw [hstep_q q hne]
      exact hpoised q (List.mem_cons_of_mem p hq)
    obtain ⟨vs, hvlen, ih_o', ih_q, ih_o⟩ := ih (A.step C p) hnodup' hpoised'
    refine ⟨vp :: vs, by simp [hvlen], ?_, ?_, ?_⟩
    · intro o' ho'
      rw [A.exec_cons, ih_o' o' ho', hstep_o' o' ho']
    · intro q hq
      have hqp : q ≠ p := fun h => hq (h ▸ List.mem_cons_self)
      have hqps : q ∉ ps := fun h => hq (List.mem_cons_of_mem p h)
      rw [A.exec_cons, ih_q q hqps, hstep_q q hqp]
    · rw [A.exec_cons, ih_o, hstep_o]
      rfl

-- Helper: pick a list of `m` distinct elements from a Finset `S` of size `≥ m`.
private theorem finset_exists_nodup_list {α : Type} {S : Finset α} {m : ℕ}
    (hm : m ≤ S.card) : ∃ l : List α, l.Nodup ∧ l.length = m ∧ ∀ x ∈ l, x ∈ S := by
  classical
  induction m generalizing S with
  | zero => exact ⟨[], List.nodup_nil, rfl, fun _ h => by cases h⟩
  | succ m ih =>
    have hpos : 0 < S.card := by omega
    obtain ⟨x, hx⟩ := Finset.card_pos.1 hpos
    have hcard : m ≤ (S.erase x).card := by
      rw [Finset.card_erase_of_mem hx]
      omega
    obtain ⟨l, hnodup, hlen, hsub⟩ := ih hcard
    refine ⟨x :: l, List.nodup_cons.2 ⟨fun h => ?_, hnodup⟩, by simp [hlen], ?_⟩
    · exact (Finset.mem_erase.1 (hsub x h)).1 rfl
    · intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hx
      · exact Finset.mem_of_mem_erase (hsub y hy)

/-- **Herlihy `(r + 2)`-Consensus Impossibility (Inline `0`-BB):**
No deterministic algorithm using only `(r + 2)`-consensus objects and read/write registers
can solve wait-free binary consensus among `n ≥ r + 3` processes. -/
theorem not_waitFreeConsensus_mConsensus_succ (r n numObj : ℕ) (hn : r + 3 ≤ n)
    (obj : Fin numObj → ObjSpec) (hobj : ∀ o : Fin numObj, IsConsOrReg (r + 2) (obj o))
    (A : DetAlgo n numObj obj Bool Bool) : ¬ SolvesWaitFreeConsensus A := by
  intro hsol
  obtain ⟨inp, hbiv₀⟩ := exists_bivalent_init (by omega) A hsol
  obtain ⟨C, hC, hbiv, hcrit⟩ := exists_critical_bivalent A hsol (A.reachable_init inp) hbiv₀
  have hnotdec : ∀ p : Fin n, A.decided (C.procState p) = none := by
    intro p
    cases hd : A.decided (C.procState p) with
    | none => rfl
    | some v => exact False.elim (not_bivalent_of_decided A hsol hC hd hbiv)
  have huniStep : ∀ p : Fin n, ∃ v : Bool, Univalent A (A.step C p) v := by
    intro p
    obtain ⟨v, hv⟩ := exists_canDecide_reachable (by omega) A hsol (A.reachable_exec hC [p])
    refine ⟨v, hv, fun hneg => hcrit p ?_⟩
    cases v
    · exact ⟨hv, hneg⟩
    · exact ⟨hneg, hv⟩
  let valOf : Fin n → Bool := fun p => Classical.choose (huniStep p)
  have hvalOf : ∀ p : Fin n, Univalent A (A.step C p) (valOf p) :=
    fun p => Classical.choose_spec (huniStep p)
  have hex0 : ∃ p0 : Fin n, valOf p0 = false := by
    by_contra hnone
    rcases hbiv.1 with ⟨α, q, hq⟩
    cases α with
    | nil => simp [hnotdec q] at hq
    | cons p α' =>
      have htrue : valOf p = true := by
        cases hv : valOf p
        · exact False.elim (hnone ⟨p, hv⟩)
        · rfl
      have hspec := hvalOf p
      rw [htrue] at hspec
      exact hspec.2 ⟨α', q, hq⟩
  have hex1 : ∃ p1 : Fin n, valOf p1 = true := by
    by_contra hnone
    rcases hbiv.2 with ⟨α, q, hq⟩
    cases α with
    | nil => simp [hnotdec q] at hq
    | cons p α' =>
      have hfalse : valOf p = false := by
        cases hv : valOf p
        · rfl
        · exact False.elim (hnone ⟨p, hv⟩)
      have hspec := hvalOf p
      rw [hfalse] at hspec
      exact hspec.2 ⟨α', q, hq⟩
  rcases hex0 with ⟨p0, hp0⟩
  rcases hex1 with ⟨p1, hp1⟩
  have hp01 : p0 ≠ p1 := fun h => by rw [h, hp1] at hp0; cases hp0
  have hsolo_contra : ∀ (p q z : Fin n), valOf p ≠ valOf q →
      (A.exec C [p, q]).objVal = (A.exec C [q, p]).objVal →
      (∀ u : Fin n, u ≠ p → u ≠ q → (A.exec C [p, q]).procState u = (A.exec C [q, p]).procState u) →
      z ≠ p → z ≠ q → False := by
    intro p q z hvpq hO hst hzp hzq
    obtain ⟨t, ht⟩ := waitFreeTerm_implies_obstructionFree hsol.waitFree
      (A.exec C [p, q]) (A.reachable_exec hC [p, q]) z
    cases hd : A.decided ((A.exec (A.exec C [p, q]) (List.replicate t z)).procState z) with
    | none => rw [hd] at ht; simp at ht
    | some v =>
      have hcan1 : CanDecide A (A.exec C [p, q]) v := ⟨List.replicate t z, z, hd⟩
      have hcan2 : CanDecide A (A.exec C [q, p]) v :=
        canDecide_of_indist A (hst z hzp hzq) hO hd
      have hcan_p : CanDecide A (A.step C p) v := by
        rcases hcan1 with ⟨α, w, hw⟩
        exact ⟨q :: α, w, hw⟩
      have hcan_q : CanDecide A (A.step C q) v := by
        rcases hcan2 with ⟨α, w, hw⟩
        exact ⟨p :: α, w, hw⟩
      have hsp := hvalOf p
      have hsq := hvalOf q
      cases hvp : valOf p <;> cases hvq : valOf q
      · exact hvpq (hvp.trans hvq.symm)
      · cases v
        · rw [hvq] at hsq; exact hsq.2 hcan_q
        · rw [hvp] at hsp; exact hsp.2 hcan_p
      · cases v
        · rw [hvp] at hsp; exact hsp.2 hcan_p
        · rw [hvq] at hsq; exact hsq.2 hcan_q
      · exact hvpq (hvp.trans hvq.symm)
  have hact_some : ∀ p : Fin n, ∃ act : Σ o : Fin numObj, (obj o).Op,
      A.nextAct p (C.procState p) = some act := by
    intro p
    cases hact : A.nextAct p (C.procState p) with
    | some act => exact ⟨act, rfl⟩
    | none =>
      let q := if valOf p = false then p1 else p0
      have hvpq : valOf p ≠ valOf q := by
        by_cases h : valOf p = false
        · simp [q, h, hp1]
        · simp [q, h, hp0]
      have hqp : q ≠ p := fun h => hvpq (congrArg valOf h.symm)
      have hcomm : A.exec C [p, q] = A.exec C [q, p] := by
        simp only [DetAlgo.exec_cons, DetAlgo.exec_nil]
        unfold DetAlgo.step
        rw [hnotdec p, hnotdec q, hact]
        have hqp1 : Function.update C.procState p (A.stepLocal p (C.procState p)) q = C.procState q := by
          simp [Function.update, hqp]
        cases hqact : A.nextAct q (C.procState q) with
        | none =>
          have hpq1 : Function.update C.procState q (A.stepLocal q (C.procState q)) p = C.procState p := by
            simp [Function.update, hqp.symm]
          simp only [hqp1, hqact, hnotdec, hact, hpq1]
          ext o'
          · rfl
          · by_cases hzp : o' = p
            · subst hzp; simp [Function.update, hqp.symm]
            · by_cases hzq : o' = q
              · subst hzq; simp [Function.update, hqp]
              · simp [Function.update, hzp, hzq]
        | some qact =>
          rcases qact with ⟨oq, opq⟩
          have hpq1 : Function.update C.procState q
              (A.stepObj q (C.procState q) oq ((obj oq).spec (C.objVal oq) opq).2) p =
              C.procState p := by simp [Function.update, hqp.symm]
          have hdecq : A.decided (Function.update C.procState p (A.stepLocal p (C.procState p)) q) = none := by
            rw [hqp1]; exact hnotdec q
          have hdecp : A.decided (Function.update C.procState q
              (A.stepObj q (C.procState q) oq ((obj oq).spec (C.objVal oq) opq).2) p) = none := by
            rw [hpq1]; exact hnotdec p
          have hactp2 : A.nextAct p (Function.update C.procState q
              (A.stepObj q (C.procState q) oq ((obj oq).spec (C.objVal oq) opq).2) p) = none := by
            rw [hpq1]; exact hact
          have hactq2 : A.nextAct q (Function.update C.procState p (A.stepLocal p (C.procState p)) q) =
              some ⟨oq, opq⟩ := by
            rw [hqp1]; exact hqact
          simp only [hdecq, hdecp, hactp2, hactq2]
          ext o'
          · rfl
          · by_cases hzp : o' = p
            · subst hzp; simp [Function.update, hqp.symm]
            · by_cases hzq : o' = q
              · subst hzq; simp [Function.update, hqp]
              · simp [Function.update, hzp, hzq]
      have hthird : ∃ z : Fin n, z ≠ p ∧ z ≠ q := by
        have hsub : ({p, q} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
        have hlt : ({p, q} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
          rw [Finset.card_univ, Fintype.card_fin]; omega
        obtain ⟨z, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨z, fun h => hz.2 (by simp [h]), fun h => hz.2 (by simp [h])⟩
      rcases hthird with ⟨z, hzp, hzq⟩
      exact False.elim (hsolo_contra p q z hvpq (congrArg DetConfig.objVal hcomm)
        (fun u _ _ => congrArg (fun cfg => cfg.procState u) hcomm) hzp hzq)
  let objOf : Fin n → Fin numObj := fun p => (Classical.choose (hact_some p)).1
  have hobj_eq_diff : ∀ p q : Fin n, valOf p ≠ valOf q → objOf p = objOf q := by
    intro p q hvpq
    by_contra ho_ne
    have hactp : A.nextAct p (C.procState p) = some (Classical.choose (hact_some p)) :=
      Classical.choose_spec (hact_some p)
    have hactq : A.nextAct q (C.procState q) = some (Classical.choose (hact_some q)) :=
      Classical.choose_spec (hact_some q)
    have ho_ne' : (Classical.choose (hact_some p)).1 ≠ (Classical.choose (hact_some q)).1 := ho_ne
    rcases hcp : Classical.choose (hact_some p) with ⟨op, opp⟩
    rcases hcq : Classical.choose (hact_some q) with ⟨oq, opq⟩
    rw [hcp] at hactp
    rw [hcq] at hactq
    rw [hcp, hcq] at ho_ne'
    dsimp only at ho_ne'
    have hqp : q ≠ p := fun h => hvpq (congrArg valOf h.symm)
    have hcomm : A.exec C [p, q] = A.exec C [q, p] := by
      simp only [DetAlgo.exec_cons, DetAlgo.exec_nil]
      unfold DetAlgo.step
      rw [hnotdec p, hnotdec q, hactp, hactq]
      dsimp only
      have hqp_st : Function.update C.procState p
          (A.stepObj p (C.procState p) op ((obj op).spec (C.objVal op) opp).2) q =
          C.procState q := by simp [Function.update, hqp]
      have hpq_st : Function.update C.procState q
          (A.stepObj q (C.procState q) oq ((obj oq).spec (C.objVal oq) opq).2) p =
          C.procState p := by simp [Function.update, hqp.symm]
      rw [hqp_st, hpq_st, hnotdec q, hnotdec p, hactq, hactp]
      dsimp only
      ext o'
      · by_cases h1 : o' = oq <;> by_cases h2 : o' = op
        · exact False.elim (ho_ne' (h2.symm.trans h1))
        · subst h1; simp [ho_ne'.symm]
        · subst h2; simp [ho_ne']
        · simp [h1, h2]
      · by_cases hzp : o' = p
        · subst hzp; simp [Function.update, hqp.symm, ho_ne']
        · by_cases hzq : o' = q
          · subst hzq; simp [Function.update, hqp, ho_ne'.symm]
          · simp [Function.update, hzp, hzq]
    have hthird : ∃ z : Fin n, z ≠ p ∧ z ≠ q := by
      have hlt : ({p, q} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
        rw [Finset.card_univ, Fintype.card_fin]
        have : ({p, q} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
        omega
      obtain ⟨z, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
      exact ⟨z, fun h => hz.2 (by simp [h]), fun h => hz.2 (by simp [h])⟩
    rcases hthird with ⟨z, hzp, hzq⟩
    exact hsolo_contra p q z hvpq (congrArg DetConfig.objVal hcomm)
      (fun u _ _ => congrArg (fun cfg => cfg.procState u) hcomm) hzp hzq
  let oStar : Fin numObj := objOf p0
  have hall_oStar : ∀ p : Fin n, objOf p = oStar := by
    intro p
    cases hv : valOf p
    · have h1 := hobj_eq_diff p p1 (by rw [hv, hp1]; decide)
      have h2 := hobj_eq_diff p0 p1 (by rw [hp0, hp1]; decide)
      exact h1.trans h2.symm
    · exact hobj_eq_diff p p0 (by rw [hv, hp0]; decide)
  rcases hobj oStar with ⟨V, hreg⟩ | ⟨V, hmcons⟩
  · have hact0_raw := Classical.choose_spec (hact_some p0)
    have hact1_raw := Classical.choose_spec (hact_some p1)
    have ho0 : (Classical.choose (hact_some p0)).1 = oStar := hall_oStar p0
    have ho1 : (Classical.choose (hact_some p1)).1 = oStar := hall_oStar p1
    let opp0 : (obj oStar).Op := ho0 ▸ (Classical.choose (hact_some p0)).2
    let opp1 : (obj oStar).Op := ho1 ▸ (Classical.choose (hact_some p1)).2
    have hact0_eq : Classical.choose (hact_some p0) = ⟨oStar, opp0⟩ :=
      sigma_eq_of_fst_eq _ oStar ho0
    have hact1_eq : Classical.choose (hact_some p1) = ⟨oStar, opp1⟩ :=
      sigma_eq_of_fst_eq _ oStar ho1
    have hact0 : A.nextAct p0 (C.procState p0) = some ⟨oStar, opp0⟩ := by
      rw [← hact0_eq]; exact hact0_raw
    have hact1 : A.nextAct p1 (C.procState p1) = some ⟨oStar, opp1⟩ := by
      rw [← hact1_eq]; exact hact1_raw
    let cop0 : RegOp V := castOp hreg opp0
    let cop1 : RegOp V := castOp hreg opp1
    have hsolo_one : ∀ (a b : Fin n) (opa opb : (obj oStar).Op),
        valOf a ≠ valOf b → a ≠ b →
        A.nextAct a (C.procState a) = some ⟨oStar, opa⟩ →
        A.nextAct b (C.procState b) = some ⟨oStar, opb⟩ →
        castDom hreg ((A.exec C [a, b]).objVal oStar) = castDom hreg ((A.step C b).objVal oStar) →
        (A.exec C [a, b]).procState b = (A.step C b).procState b → False := by
      intro a b opa opb hvab hab haa hbb hOab hstab
      obtain ⟨t, ht⟩ := waitFreeTerm_implies_obstructionFree hsol.waitFree
        (A.step C b) (A.reachable_exec hC [b]) b
      cases hd : A.decided ((A.exec (A.step C b) (List.replicate t b)).procState b) with
      | none => simp [hd] at ht
      | some v =>
        have hO_eq : (A.exec C [a, b]).objVal = (A.step C b).objVal := by
          funext o'
          by_cases ho' : o' = oStar
          · exact ho' ▸ castDom_inj hreg hOab
          · simp only [DetAlgo.exec_cons, DetAlgo.exec_nil]
            unfold DetAlgo.step
            rw [hnotdec a, haa]
            dsimp only
            have hba : Function.update C.procState a
                (A.stepObj a (C.procState a) oStar ((obj oStar).spec (C.objVal oStar) opa).2) b =
                C.procState b := by simp [Function.update, hab.symm]
            rw [hba, hnotdec b, hbb]
            simp [ho']
        have hcan_b : CanDecide A (A.step C b) v := ⟨List.replicate t b, b, hd⟩
        have hcan2 : CanDecide A (A.exec C [a, b]) v :=
          canDecide_of_indist A hstab.symm hO_eq.symm hd
        have hcan_a : CanDecide A (A.step C a) v := by
          rcases hcan2 with ⟨α, w, hw⟩
          exact ⟨b :: α, w, hw⟩
        have hsa := hvalOf a
        have hsb := hvalOf b
        cases hva : valOf a <;> cases hvb : valOf b
        · exact hvab (hva.trans hvb.symm)
        · cases v
          · rw [hvb] at hsb; exact hsb.2 hcan_b
          · rw [hva] at hsa; exact hsa.2 hcan_a
        · cases v
          · rw [hva] at hsa; exact hsa.2 hcan_a
          · rw [hvb] at hsb; exact hsb.2 hcan_b
        · exact hvab (hva.trans hvb.symm)
    have hreg_step_obj : ∀ (a b : Fin n) (opa opb : (obj oStar).Op),
        a ≠ b →
        A.nextAct a (C.procState a) = some ⟨oStar, opa⟩ →
        A.nextAct b (C.procState b) = some ⟨oStar, opb⟩ →
        castDom hreg ((A.exec C [a, b]).objVal oStar) =
          ((registerObjSpec V).spec ((registerObjSpec V).spec (castDom hreg (C.objVal oStar))
            (castOp hreg opa)).1 (castOp hreg opb)).1 ∧
        castDom hreg ((A.step C b).objVal oStar) =
          ((registerObjSpec V).spec (castDom hreg (C.objVal oStar)) (castOp hreg opb)).1 ∧
        ((castOp hreg opa = RegOp.read) →
          (A.exec C [a, b]).procState b = (A.step C b).procState b) ∧
        ((∃ w, castOp hreg opb = RegOp.write w) →
          (A.exec C [a, b]).procState b = (A.step C b).procState b) := by
      intro a b opa opb hab haa hbb
      simp only [DetAlgo.exec_cons, DetAlgo.exec_nil]
      unfold DetAlgo.step
      rw [hnotdec a, haa]
      dsimp only
      have hba : Function.update C.procState a
          (A.stepObj a (C.procState a) oStar ((obj oStar).spec (C.objVal oStar) opa).2) b =
          C.procState b := by simp [Function.update, hab.symm]
      rw [hba, hnotdec b, hbb]
      dsimp only
      simp only [↓reduceDIte, Function.update_self]
      have hf1 : castDom hreg ((obj oStar).spec (C.objVal oStar) opa).1 =
          ((registerObjSpec V).spec (castDom hreg (C.objVal oStar)) (castOp hreg opa)).1 :=
        spec_fst_cast hreg _ _
      have hf2 := spec_fst_cast hreg ((obj oStar).spec (C.objVal oStar) opa).1 opb
      rw [hf1] at hf2
      have hf3 := spec_fst_cast hreg (C.objVal oStar) opb
      refine ⟨hf2, hf3, ?_, ?_⟩
      · intro hread
        rw [reg_spec_snd_read hreg (C.objVal oStar) opa opb hread]
      · rintro ⟨w, hw⟩
        rw [reg_spec_snd_write hreg (C.objVal oStar) opa opb hw]
    cases h0c : cop0 with
    | read =>
      obtain ⟨h1, h2, h3, _⟩ := hreg_step_obj p0 p1 opp0 opp1 hp01 hact0 hact1
      apply hsolo_one p0 p1 opp0 opp1 (by rw [hp0, hp1]; decide) hp01 hact0 hact1
      · rw [h1, h2]
        have h0c' : castOp hreg opp0 = RegOp.read := h0c
        rw [h0c']
        cases castOp hreg opp1 <;> rfl
      · exact h3 h0c
    | write w0 =>
      cases h1c : cop1 with
      | read =>
        obtain ⟨h1, h2, h3, _⟩ := hreg_step_obj p1 p0 opp1 opp0 hp01.symm hact1 hact0
        apply hsolo_one p1 p0 opp1 opp0 (by rw [hp0, hp1]; decide) hp01.symm hact1 hact0
        · rw [h1, h2]
          have h1c' : castOp hreg opp1 = RegOp.read := h1c
          rw [h1c']
          rfl
        · exact h3 h1c
      | write w1 =>
        obtain ⟨h1, h2, _, h4⟩ := hreg_step_obj p0 p1 opp0 opp1 hp01 hact0 hact1
        apply hsolo_one p0 p1 opp0 opp1 (by rw [hp0, hp1]; decide) hp01 hact0 hact1
        · rw [h1, h2]
          have h0c' : castOp hreg opp0 = RegOp.write w0 := h0c
          have h1c' : castOp hreg opp1 = RegOp.write w1 := h1c
          rw [h0c', h1c']
          rfl
        · exact h4 ⟨w1, h1c⟩
  · have hpoised_oStar : ∀ p : Fin n, A.decided (C.procState p) = none ∧
        ∃ v : V, A.nextAct p (C.procState p) = some ⟨oStar, castOpInv hmcons v⟩ := by
      intro p
      refine ⟨hnotdec p, ?_⟩
      have hactp_raw := Classical.choose_spec (hact_some p)
      have ho : (Classical.choose (hact_some p)).1 = oStar := hall_oStar p
      let opp : (obj oStar).Op := ho ▸ (Classical.choose (hact_some p)).2
      have hactp_eq : Classical.choose (hact_some p) = ⟨oStar, opp⟩ :=
        sigma_eq_of_fst_eq _ oStar ho
      have hactp : A.nextAct p (C.procState p) = some ⟨oStar, opp⟩ := by
        rw [← hactp_eq]; exact hactp_raw
      refine ⟨castOp hmcons opp, ?_⟩
      rw [hactp]
      congr 2
      exact (castOpInv_castOp hmcons opp).symm
    cases hst_o : (castDom hmcons (C.objVal oStar) : MConsDom V) with
    | exhausted =>
      have hthird : ∃ z : Fin n, z ≠ p0 ∧ z ≠ p1 := by
        have hlt : ({p0, p1} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          have : ({p0, p1} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
          omega
        obtain ⟨z, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨z, fun h => hz.2 (by simp [h]), fun h => hz.2 (by simp [h])⟩
      rcases hthird with ⟨z, hzp0, hzp1⟩
      obtain ⟨vs1, hlen1, h1o', h1q, h1o⟩ := exec_propose_mConsensus A oStar hmcons C [p0, p1]
        (List.nodup_cons.2 ⟨fun h => hp01 (List.mem_singleton.1 h), List.nodup_singleton _⟩)
        (fun p _ => hpoised_oStar p)
      obtain ⟨vs2, hlen2, h2o', h2q, h2o⟩ := exec_propose_mConsensus A oStar hmcons C [p1, p0]
        (List.nodup_cons.2 ⟨fun h => hp01.symm (List.mem_singleton.1 h), List.nodup_singleton _⟩)
        (fun p _ => hpoised_oStar p)
      have hO_eq : (A.exec C [p0, p1]).objVal = (A.exec C [p1, p0]).objVal := by
        funext o'
        by_cases ho' : o' = oStar
        · subst ho'
          apply castDom_inj hmcons
          rw [h1o, h2o, hst_o]
          rcases vs1 with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hlen1
          rcases vs2 with _ | ⟨c1, _ | ⟨c2, _ | _⟩⟩ <;> simp at hlen2
          rfl
        · rw [h1o' o' ho', h2o' o' ho']
      apply hsolo_contra p0 p1 z (by rw [hp0, hp1]; decide) hO_eq
      · intro u hup0 hup1
        rw [h1q u (by simp [hup0, hup1]), h2q u (by simp [hup1, hup0])]
      · exact hzp0
      · exact hzp1
    | active d k =>
      have hthird : ∃ z : Fin n, z ≠ p0 ∧ z ≠ p1 := by
        have hlt : ({p0, p1} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
          rw [Finset.card_univ, Fintype.card_fin]
          have : ({p0, p1} : Finset (Fin n)).card ≤ 2 := Finset.card_le_two
          omega
        obtain ⟨z, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
        exact ⟨z, fun h => hz.2 (by simp [h]), fun h => hz.2 (by simp [h])⟩
      rcases hthird with ⟨z, hzp0, hzp1⟩
      obtain ⟨vs1, hlen1, h1o', h1q, h1o⟩ := exec_propose_mConsensus A oStar hmcons C [p0, p1]
        (List.nodup_cons.2 ⟨fun h => hp01 (List.mem_singleton.1 h), List.nodup_singleton _⟩)
        (fun p _ => hpoised_oStar p)
      obtain ⟨vs2, hlen2, h2o', h2q, h2o⟩ := exec_propose_mConsensus A oStar hmcons C [p1, p0]
        (List.nodup_cons.2 ⟨fun h => hp01.symm (List.mem_singleton.1 h), List.nodup_singleton _⟩)
        (fun p _ => hpoised_oStar p)
      have hO_eq : (A.exec C [p0, p1]).objVal = (A.exec C [p1, p0]).objVal := by
        funext o'
        by_cases ho' : o' = oStar
        · subst ho'
          apply castDom_inj hmcons
          rw [h1o, h2o, hst_o]
          rcases vs1 with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> simp at hlen1
          rcases vs2 with _ | ⟨c1, _ | ⟨c2, _ | _⟩⟩ <;> simp at hlen2
          change ((mConsensusObjSpec (r + 2) V).spec
            ((mConsensusObjSpec (r + 2) V).spec (MConsDom.active d k) a).1 b).1 =
            ((mConsensusObjSpec (r + 2) V).spec
            ((mConsensusObjSpec (r + 2) V).spec (MConsDom.active d k) c1).1 c2).1
          exact mConsensus_active_two_comm (r + 2) d a b c1 c2 k
        · rw [h1o' o' ho', h2o' o' ho']
      apply hsolo_contra p0 p1 z (by rw [hp0, hp1]; decide) hO_eq
      · intro u hup0 hup1
        rw [h1q u (by simp [hup0, hup1]), h2q u (by simp [hup1, hup0])]
      · exact hzp0
      · exact hzp1
    | fresh =>
      classical
      let Srem : Finset (Fin n) := (Finset.univ : Finset (Fin n)) \ {p0, p1}
      have hScard : r + 1 ≤ Srem.card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
          Finset.card_pair hp01]
        omega
      obtain ⟨pool, hpool_nd, hpool_len, hpool_sub⟩ := finset_exists_nodup_list (S := Srem) hScard
      rcases pool with _ | ⟨z, rest⟩
      · simp at hpool_len
      · have hrest_nd : rest.Nodup := (List.nodup_cons.1 hpool_nd).2
        have hz_not_rest : z ∉ rest := (List.nodup_cons.1 hpool_nd).1
        have hlen_rest : rest.length = r := by simp at hpool_len; exact hpool_len
        have hp0_not : p0 ∉ rest := fun h => by
          have := (Finset.mem_sdiff.1 (hpool_sub p0 (List.mem_cons_of_mem z h))).2
          simp at this
        have hp1_not : p1 ∉ rest := fun h => by
          have := (Finset.mem_sdiff.1 (hpool_sub p1 (List.mem_cons_of_mem z h))).2
          simp at this
        have hzp0 : z ≠ p0 := fun h => by
          have := (Finset.mem_sdiff.1 (hpool_sub z List.mem_cons_self)).2
          simp [h] at this
        have hzp1 : z ≠ p1 := fun h => by
          have := (Finset.mem_sdiff.1 (hpool_sub z List.mem_cons_self)).2
          simp [h] at this
        let α := p0 :: p1 :: rest
        let β := p1 :: p0 :: rest
        have hα_nd : α.Nodup :=
          List.nodup_cons.2 ⟨fun h => by rcases List.mem_cons.1 h with h | h; exact hp01 h; exact hp0_not h,
            List.nodup_cons.2 ⟨hp1_not, hrest_nd⟩⟩
        have hβ_nd : β.Nodup :=
          List.nodup_cons.2 ⟨fun h => by rcases List.mem_cons.1 h with h | h; exact hp01.symm h; exact hp1_not h,
            List.nodup_cons.2 ⟨hp0_not, hrest_nd⟩⟩
        obtain ⟨vs1, hlen1, h1o', h1q, h1o⟩ := exec_propose_mConsensus A oStar hmcons C α hα_nd
          (fun p _ => hpoised_oStar p)
        obtain ⟨vs2, hlen2, h2o', h2q, h2o⟩ := exec_propose_mConsensus A oStar hmcons C β hβ_nd
          (fun p _ => hpoised_oStar p)
        have hO_eq : (A.exec C α).objVal = (A.exec C β).objVal := by
          funext o'
          by_cases ho' : o' = oStar
          · subst ho'
            apply castDom_inj hmcons
            rw [h1o, h2o, hst_o]
            have h1ex : mConsensusRun (r + 2) .fresh vs1 = .exhausted :=
              mConsensus_run_fresh_exhausted (by omega) vs1 (by
                rw [hlen1]; simp [α, hlen_rest])
            have h2ex : mConsensusRun (r + 2) .fresh vs2 = .exhausted :=
              mConsensus_run_fresh_exhausted (by omega) vs2 (by
                rw [hlen2]; simp [β, hlen_rest])
            rw [h1ex, h2ex]
          · rw [h1o' o' ho', h2o' o' ho']
        have hz_not_α : z ∉ α := by simp [α, hzp0, hzp1, hz_not_rest]
        have hz_not_β : z ∉ β := by simp [β, hzp0, hzp1, hz_not_rest]
        obtain ⟨t, ht⟩ := waitFreeTerm_implies_obstructionFree hsol.waitFree
          (A.exec C α) (A.reachable_exec hC α) z
        cases hd : A.decided ((A.exec (A.exec C α) (List.replicate t z)).procState z) with
        | none => simp [hd] at ht
        | some v =>
          have hcan1 : CanDecide A (A.exec C α) v := ⟨List.replicate t z, z, hd⟩
          have hcan2 : CanDecide A (A.exec C β) v :=
            canDecide_of_indist A (by rw [h1q z hz_not_α, h2q z hz_not_β]) hO_eq hd
          have hcan_p0 : CanDecide A (A.step C p0) v := by
            rcases hcan1 with ⟨γ, w, hw⟩
            exact ⟨p1 :: rest ++ γ, w, by simpa [α, A.exec_append] using hw⟩
          have hcan_p1 : CanDecide A (A.step C p1) v := by
            rcases hcan2 with ⟨γ, w, hw⟩
            exact ⟨p0 :: rest ++ γ, w, by simpa [β, A.exec_append] using hw⟩
          cases v
          · have hs1 := hvalOf p1; rw [hp1] at hs1; exact hs1.2 hcan_p1
          · have hs0 := hvalOf p0; rw [hp0] at hs0; exact hs0.2 hcan_p0

end WaitFreeConsensus

/-! ## Section 3: Multi-Call Object Implementations, Linearizability, and Wait-Freedom -/

section ObjectImplementations

/-- A deterministic multi-invocation implementation of sequential target object `Target` on `n`
processes using `numBase` base objects `baseObj`. -/
structure ObjImpl (n numBase : ℕ) (baseObj : Fin numBase → ObjSpec) (Target : ObjSpec) where
  -- Per-invocation local state type.
  State : Type
  -- Initial local state upon invoking `op`.
  startOp : Fin n → Target.Op → State
  -- Output response once the invocation returns (`none` while still in progress).
  result : State → Option Target.Resp
  -- Next base object and operation (`none` for a local-only transition).
  nextAct : Fin n → State → Option (Σ o : Fin numBase, (baseObj o).Op)
  -- Local transition when `nextAct` is `none`.
  stepLocal : Fin n → State → State
  -- Local transition upon receiving `resp` from base object `o`.
  stepObj : (p : Fin n) → State → (o : Fin numBase) → (baseObj o).Resp → State
  -- Every freshly started invocation is still pending (`result = none`).
  startOp_pending : ∀ p op, result (startOp p op) = none

/-- Active invocation state held by a process in an `ObjImpl` configuration. -/
structure ActiveInv {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n numBase baseObj Target) where
  -- Step index at which this invocation started (also its unique identifier).
  opId : ℕ
  -- Target operation invoked.
  op : Target.Op
  -- Current local state of the invocation.
  localSt : I.State

/-- Record of an invocation in an execution of an implementation of `Target`. -/
structure OpRecord (n : ℕ) (Target : ObjSpec) where
  -- Unique invocation identifier (equal to `startTime`).
  opId : ℕ
  -- Invoking process.
  proc : Fin n
  -- Target operation invoked.
  op : Target.Op
  -- Step index of the `.invoke` action.
  startTime : ℕ
  -- Optional `(retTime, resp)` if the invocation completed during the execution.
  retInfo : Option (ℕ × Target.Resp)

/-- End time of an invocation relative to total schedule length `totalLen`
(`retTime` if completed, `totalLen` if incomplete). -/
def OpRecord.endTime {n : ℕ} {Target : ObjSpec} (totalLen : ℕ) (r : OpRecord n Target) : ℕ :=
  match r.retInfo with
  | some (t, _) => t
  | none => totalLen

/-- Atomic step log entry recorded at step index `t` of an `ObjImpl` execution. -/
inductive StepLog {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n numBase baseObj Target) where
  | invoke (t : ℕ) (p : Fin n) (op : Target.Op)
  | localStep (t opId : ℕ) (p : Fin n) (sBefore sAfter : I.State) (ret : Option Target.Resp)
  | objStep (t opId : ℕ) (p : Fin n) (o : Fin numBase) (bop : (baseObj o).Op)
      (bresp : (baseObj o).Resp) (sBefore sAfter : I.State) (ret : Option Target.Resp)
  | noop (t : ℕ)

/-- Step index recorded by a `StepLog` entry. -/
def StepLog.stepIdx {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec} {Target : ObjSpec}
    {I : ObjImpl n numBase baseObj Target} : StepLog I → ℕ
  | .invoke t _ _ => t
  | .localStep t _ _ _ _ _ => t
  | .objStep t _ _ _ _ _ _ _ _ => t
  | .noop t => t

/-- Full execution state (base memory, active processes, operation records, step log)
of an `ObjImpl`. -/
structure ImplTraceState {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n numBase baseObj Target) where
  -- Next step index (`= log.length`).
  stepIdx : ℕ
  -- Current value of each base object.
  baseVal : (o : Fin numBase) → (baseObj o).Dom
  -- Currently active invocation of each process (`none` when idle).
  proc : Fin n → Option (ActiveInv I)
  -- Number of `.step p` steps taken by `p` since its current invocation started.
  activeSteps : Fin n → ℕ
  -- Invocation records created during the execution.
  records : List (OpRecord n Target)
  -- Chronological log of atomic steps executed so far.
  log : List (StepLog I)

/-- Initial trace state of an `ObjImpl`. -/
def initTraceState {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n numBase baseObj Target) : ImplTraceState I where
  stepIdx := 0
  baseVal := fun o => (baseObj o).init
  proc := fun _ => none
  activeSteps := fun _ => 0
  records := []
  log := []

/-- Asynchronous schedule action on an `ObjImpl` over `n` processes. -/
inductive ImplAction (n : ℕ) (Target : ObjSpec) where
  | invoke (p : Fin n) (op : Target.Op)
  | step (p : Fin n)

/-- Single-step operational semantics of `ImplAction` on `ImplTraceState`. -/
def stepTrace {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n numBase baseObj Target) (st : ImplTraceState I)
    (act : ImplAction n Target) : ImplTraceState I :=
  let t := st.stepIdx
  match act with
  | .invoke p op =>
    match st.proc p with
    | some _ =>
      { st with
        stepIdx := t + 1
        log := st.log ++ [.noop t] }
    | none =>
      let s0 := I.startOp p op
      { stepIdx := t + 1
        baseVal := st.baseVal
        proc := Function.update st.proc p (some ⟨t, op, s0⟩)
        activeSteps := Function.update st.activeSteps p 0
        records := st.records ++ [{ opId := t, proc := p, op := op, startTime := t, retInfo := none }]
        log := st.log ++ [.invoke t p op] }
  | .step p =>
    match st.proc p with
    | none =>
      { st with
        stepIdx := t + 1
        log := st.log ++ [.noop t] }
    | some inv =>
      let sBefore := inv.localSt
      match I.nextAct p sBefore with
      | none =>
        let sAfter := I.stepLocal p sBefore
        let ret := I.result sAfter
        let proc' := match ret with
          | none => Function.update st.proc p (some ⟨inv.opId, inv.op, sAfter⟩)
          | some _ => Function.update st.proc p none
        let steps' := match ret with
          | none => Function.update st.activeSteps p (st.activeSteps p + 1)
          | some _ => Function.update st.activeSteps p 0
        let recs' := match ret with
          | none => st.records
          | some r => st.records.map (fun rec =>
              if rec.opId = inv.opId then { rec with retInfo := some (t, r) } else rec)
        { stepIdx := t + 1
          baseVal := st.baseVal
          proc := proc'
          activeSteps := steps'
          records := recs'
          log := st.log ++ [.localStep t inv.opId p sBefore sAfter ret] }
      | some ⟨o, bop⟩ =>
        let res := (baseObj o).spec (st.baseVal o) bop
        let baseVal' : (o' : Fin numBase) → (baseObj o').Dom :=
          fun o' => if h : o' = o then h ▸ res.1 else st.baseVal o'
        let sAfter := I.stepObj p sBefore o res.2
        let ret := I.result sAfter
        let proc' := match ret with
          | none => Function.update st.proc p (some ⟨inv.opId, inv.op, sAfter⟩)
          | some _ => Function.update st.proc p none
        let steps' := match ret with
          | none => Function.update st.activeSteps p (st.activeSteps p + 1)
          | some _ => Function.update st.activeSteps p 0
        let recs' := match ret with
          | none => st.records
          | some r => st.records.map (fun rec =>
              if rec.opId = inv.opId then { rec with retInfo := some (t, r) } else rec)
        { stepIdx := t + 1
          baseVal := baseVal'
          proc := proc'
          activeSteps := steps'
          records := recs'
          log := st.log ++ [.objStep t inv.opId p o bop res.2 sBefore sAfter ret] }

/-- Execute a finite `ImplAction` schedule from `st`. -/
def execTraceFrom {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n numBase baseObj Target) :
    ImplTraceState I → List (ImplAction n Target) → ImplTraceState I
  | st, [] => st
  | st, a :: rest => execTraceFrom I (stepTrace I st a) rest

/-- Execute a finite `ImplAction` schedule from `initTraceState I`. -/
def execTrace {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n numBase baseObj Target) (sched : List (ImplAction n Target)) :
    ImplTraceState I :=
  execTraceFrom I (initTraceState I) sched

/-- Valid-action predicate enforcing well-formed invoke/step alternation and `validOp`. -/
def ValidAction {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec} {Target : ObjSpec}
    {I : ObjImpl n numBase baseObj Target} (validOp : Fin n → Target.Op → Prop)
    (st : ImplTraceState I) : ImplAction n Target → Prop
  | .invoke p op => st.proc p = none ∧ validOp p op
  | .step p => (st.proc p).isSome

/-- Schedule validity starting from `st`: every action is valid when executed. -/
def ValidScheduleFrom {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n numBase baseObj Target) (validOp : Fin n → Target.Op → Prop) :
    ImplTraceState I → List (ImplAction n Target) → Prop
  | _, [] => True
  | st, a :: rest => ValidAction validOp st a ∧ ValidScheduleFrom I validOp (stepTrace I st a) rest

/-- Schedule validity from `initTraceState I`. -/
def ValidSched {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n numBase baseObj Target) (validOp : Fin n → Target.Op → Prop)
    (sched : List (ImplAction n Target)) : Prop :=
  ValidScheduleFrom I validOp (initTraceState I) sched

/-- `execTraceFrom` composes over list concatenation. -/
theorem execTraceFrom_append {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n numBase baseObj Target) (st : ImplTraceState I)
    (α β : List (ImplAction n Target)) :
    execTraceFrom I st (α ++ β) = execTraceFrom I (execTraceFrom I st α) β := by
  induction α generalizing st with
  | nil => rfl
  | cons a α ih => exact ih (stepTrace I st a)

/-- `ValidScheduleFrom` splits over list concatenation. -/
theorem validScheduleFrom_append {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec}
    {Target : ObjSpec} (I : ObjImpl n numBase baseObj Target)
    (validOp : Fin n → Target.Op → Prop) (st : ImplTraceState I)
    (α β : List (ImplAction n Target)) :
    ValidScheduleFrom I validOp st (α ++ β) ↔
      ValidScheduleFrom I validOp st α ∧ ValidScheduleFrom I validOp (execTraceFrom I st α) β := by
  induction α generalizing st with
  | nil => simp [ValidScheduleFrom, execTraceFrom]
  | cons a α ih =>
    simp only [List.cons_append, ValidScheduleFrom, execTraceFrom, ih]
    tauto

/-- Per-step record consistency invariant for `.localStep` and `.objStep` log entries. -/
def StepRecordBound {n : ℕ} {Target : ObjSpec} (t opId : ℕ) (p : Fin n)
    (ret : Option Target.Resp) (stepIdx : ℕ) (rec : OpRecord n Target) : Prop :=
  rec.opId = opId ∧ rec.proc = p ∧ rec.startTime < t ∧ t ≤ rec.endTime stepIdx ∧
  (∀ r, ret = some r → rec.retInfo = some (t, r)) ∧
  (ret = none → match rec.retInfo with | some (tr, _) => t < tr | none => True)

-- Helper: unique element in a record list with `opId`-nodup.
private theorem opRecord_eq_of_opId_eq {n : ℕ} {Target : ObjSpec}
    {l : List (OpRecord n Target)} (hnd : (l.map OpRecord.opId).Nodup)
    {r1 r2 : OpRecord n Target} (hr1 : r1 ∈ l) (hr2 : r2 ∈ l) (hid : r1.opId = r2.opId) :
    r1 = r2 := by
  induction l with
  | nil => cases hr1
  | cons x xs ih =>
    rcases List.nodup_cons.1 hnd with ⟨hxnot, hxs⟩
    rcases List.mem_cons.1 hr1 with rfl | hr1' <;>
    rcases List.mem_cons.1 hr2 with rfl | hr2'
    · rfl
    · exact False.elim (hxnot (hid ▸ List.mem_map_of_mem hr2'))
    · exact False.elim (hxnot (hid.symm ▸ List.mem_map_of_mem hr1'))
    · exact ih hxs hr1' hr2'

-- Helper: `StepRecordBound` is preserved when `stepIdx` increases to `stepIdx + 1`.
private theorem stepRecordBound_succ {n : ℕ} {Target : ObjSpec} {t opId stepIdx : ℕ}
    {p : Fin n} {ret : Option Target.Resp} {rec : OpRecord n Target}
    (h : StepRecordBound t opId p ret stepIdx rec) :
    StepRecordBound t opId p ret (stepIdx + 1) rec := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  refine ⟨h1, h2, h3, ?_, h5, h6⟩
  unfold OpRecord.endTime at h4 ⊢
  cases hri : rec.retInfo <;> simp [hri] at h4 ⊢
  · omega
  · exact h4

-- Helper: `StepRecordBound` is preserved when record `invId` completes at `stepIdx`.
private theorem stepRecordBound_complete {n : ℕ} {Target : ObjSpec} {t opId stepIdx invId : ℕ}
    {p : Fin n} {ret : Option Target.Resp} {rNew : Target.Resp} {rec : OpRecord n Target}
    (h : StepRecordBound t opId p ret stepIdx rec)
    (ht : t < stepIdx)
    (hnot : rec.opId = invId → rec.retInfo = none) :
    StepRecordBound t opId p ret (stepIdx + 1)
      (if rec.opId = invId then { rec with retInfo := some (stepIdx, rNew) } else rec) := by
  by_cases hid : rec.opId = invId
  · have hif : (if rec.opId = invId then { rec with retInfo := some (stepIdx, rNew) } else rec) =
        { rec with retInfo := some (stepIdx, rNew) } := by simp [hid]
    rw [hif]
    rcases h with ⟨h1, h2, h3, _, h5, h6⟩
    have hnone := hnot hid
    refine ⟨h1, h2, h3, ?_, ?_, ?_⟩
    · simp [OpRecord.endTime]; omega
    · intro r hr; have hfalse := h5 r hr; rw [hnone] at hfalse; cases hfalse
    · intro _; simp [ht]
  · have hif : (if rec.opId = invId then { rec with retInfo := some (stepIdx, rNew) } else rec) =
        rec := by simp [hid]
    rw [hif]
    exact stepRecordBound_succ h

/-- Structural invariants satisfied by every valid `ImplTraceState`. -/
structure TraceInv {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec} {Target : ObjSpec}
    {I : ObjImpl n numBase baseObj Target} (validOp : Fin n → Target.Op → Prop)
    (st : ImplTraceState I) : Prop where
  -- `stepIdx` equals `log.length`.
  stepIdx_eq_log_len : st.stepIdx = st.log.length
  -- Every log entry at index `t` has `stepIdx = t`, and no entry is `.noop`.
  log_indices : ∀ (i : ℕ) (h : i < st.log.length),
    st.log[i].stepIdx = i ∧ ∀ t, st.log[i] ≠ .noop t
  -- Every log entry's `opId` corresponds to a valid `OpRecord` in `st.records` with bounds.
  log_records : ∀ e ∈ st.log, match e with
    | .invoke t p op => ∃ rec ∈ st.records, rec.opId = t ∧ rec.proc = p ∧ rec.op = op ∧
        rec.startTime = t ∧ validOp p op
    | .localStep t opId p _ _ ret =>
      t < st.stepIdx ∧ ∃ rec ∈ st.records, StepRecordBound t opId p ret st.stepIdx rec
    | .objStep t opId p _ _ _ _ _ ret =>
      t < st.stepIdx ∧ ∃ rec ∈ st.records, StepRecordBound t opId p ret st.stepIdx rec
    | .noop _ => False
  -- Invocation IDs are pairwise distinct.
  records_nodup : (st.records.map OpRecord.opId).Nodup
  -- Every record satisfies `opId = startTime < stepIdx` and `retInfo` time bounds.
  records_bounds : ∀ rec ∈ st.records,
    rec.opId = rec.startTime ∧ rec.startTime < st.stepIdx ∧ validOp rec.proc rec.op ∧
    (∀ t r, rec.retInfo = some (t, r) → rec.startTime < t ∧ t < st.stepIdx)
  -- Active invocations correspond to pending records with `I.result localSt = none`.
  proc_active : ∀ (p : Fin n) (inv : ActiveInv I), st.proc p = some inv →
    I.result inv.localSt = none ∧
    ∃ rec ∈ st.records, rec.opId = inv.opId ∧ rec.proc = p ∧ rec.op = inv.op ∧
      rec.retInfo = none

/-- `initTraceState I` satisfies `TraceInv`. -/
theorem traceInv_init {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n numBase baseObj Target) (validOp : Fin n → Target.Op → Prop) :
    TraceInv validOp (initTraceState I) where
  stepIdx_eq_log_len := rfl
  log_indices := fun _ h => by simp [initTraceState] at h
  log_records := fun _ h => by simp [initTraceState] at h
  records_nodup := by simp [initTraceState]
  records_bounds := fun _ h => by simp [initTraceState] at h
  proc_active := fun _ _ h => by simp [initTraceState] at h

/-- `stepTrace` preserves `TraceInv` whenever `ValidAction` holds. -/
theorem traceInv_step {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec}
    {Target : ObjSpec} {I : ObjImpl n numBase baseObj Target}
    {validOp : Fin n → Target.Op → Prop} {st : ImplTraceState I}
    (hinv : TraceInv validOp st) {a : ImplAction n Target} (ha : ValidAction validOp st a) :
    TraceInv validOp (stepTrace I st a) := by
  have hlen : st.stepIdx = st.log.length := hinv.stepIdx_eq_log_len
  cases a with
  | invoke p op =>
    rcases ha with ⟨hp_none, hop_valid⟩
    unfold stepTrace
    simp only [hp_none]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [List.length_append, hlen]
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hil : i < st.log.length
      · rw [List.getElem_append_left hil]
        exact hinv.log_indices i hil
      · have hieq : i = st.log.length := by omega
        subst hieq
        rw [List.getElem_append_right (Nat.le_refl _)]
        simp [StepLog.stepIdx, hlen]
    · intro e he
      rcases List.mem_append.1 he with he | he
      · have hprev := hinv.log_records e he
        cases e with
        | invoke t q opq =>
          rcases hprev with ⟨rec, hrec, h1, h2, h3, h4, h5⟩
          exact ⟨rec, List.mem_append_left _ hrec, h1, h2, h3, h4, h5⟩
        | localStep t opId q s1 s2 ret =>
          rcases hprev with ⟨ht, rec, hrec, hbound⟩
          exact ⟨by dsimp only; omega, rec, List.mem_append_left _ hrec, stepRecordBound_succ hbound⟩
        | objStep t opId q o bop br s1 s2 ret =>
          rcases hprev with ⟨ht, rec, hrec, hbound⟩
          exact ⟨by dsimp only; omega, rec, List.mem_append_left _ hrec, stepRecordBound_succ hbound⟩
        | noop _ => exact False.elim hprev
      · rcases List.mem_singleton.1 he with rfl
        refine ⟨_, List.mem_append_right _ List.mem_cons_self, rfl, rfl, rfl, rfl, hop_valid⟩
    · simp only [List.map_append, List.map_cons, List.map_nil]
      rw [List.nodup_append]
      refine ⟨hinv.records_nodup, List.nodup_singleton _, ?_⟩
      intro x hx y hy heq
      rw [List.mem_singleton] at hy
      subst hy
      rcases List.mem_map.1 hx with ⟨rec, hrec, hrx⟩
      have hb := hinv.records_bounds rec hrec
      rw [← hrx, hb.1] at heq
      omega
    · intro rec hrec
      rcases List.mem_append.1 hrec with hrec | hrec
      · rcases hinv.records_bounds rec hrec with ⟨h1, h2, h3, h4⟩
        refine ⟨h1, by dsimp only; omega, h3, fun t r htr => ?_⟩
        obtain ⟨ht1, ht2⟩ := h4 t r htr
        exact ⟨ht1, by dsimp only; omega⟩
      · rcases List.mem_singleton.1 hrec with rfl
        exact ⟨rfl, Nat.lt_succ_self _, hop_valid, fun _ _ h => by cases h⟩
    · intro q inv hq
      by_cases hqp : q = p
      · subst hqp
        simp [Function.update] at hq
        subst hq
        exact ⟨I.startOp_pending q op, _, List.mem_append_right _ List.mem_cons_self,
          rfl, rfl, rfl, rfl⟩
      · simp [Function.update, hqp] at hq
        obtain ⟨hr, rec, hrec, h1, h2, h3, h4⟩ := hinv.proc_active q inv hq
        exact ⟨hr, rec, List.mem_append_left _ hrec, h1, h2, h3, h4⟩
  | step p =>
    cases hp : st.proc p with
    | none => simp [ValidAction, hp] at ha
    | some inv =>
      obtain ⟨hinv_res, rec0, hrec0, hrec0_id, hrec0_p, hrec0_op, hrec0_ret⟩ :=
        hinv.proc_active p inv hp
      have hrec0_b := hinv.records_bounds rec0 hrec0
      have hrec_eq_of_id : ∀ rec ∈ st.records, rec.opId = inv.opId → rec = rec0 :=
        fun rec hrec hid => opRecord_eq_of_opId_eq hinv.records_nodup hrec hrec0
          (hid.trans hrec0_id.symm)
      have hstepIdx_eq : ∀ q : Fin n, q ≠ p → ∀ invq, st.proc q = some invq →
          invq.opId ≠ inv.opId := by
        intro q hqp invq hq heq
        obtain ⟨_, recq, hrecq, hq_id, hq_p, _, _⟩ := hinv.proc_active q invq hq
        have hrec_eq := hrec_eq_of_id recq hrecq (hq_id.trans heq)
        rw [hrec_eq, hrec0_p] at hq_p
        exact hqp hq_p.symm
      have hmap_id : ∀ f : OpRecord n Target → OpRecord n Target,
          (∀ rec, (f rec).opId = rec.opId) →
          ((st.records.map f).map OpRecord.opId) = st.records.map OpRecord.opId := by
        intro f hf
        induction st.records with
        | nil => rfl
        | cons x xs ih => simp [hf, ih]
      have hupd_step_none : ∀ (sAfter : I.State) (mkLog : StepLog I)
          (hret : I.result sAfter = none)
          (hmkLog : mkLog.stepIdx = st.stepIdx ∧ ∀ t, mkLog ≠ .noop t)
          (baseVal' : (o : Fin numBase) → (baseObj o).Dom),
          let st' : ImplTraceState I := {
            stepIdx := st.stepIdx + 1
            baseVal := baseVal'
            proc := Function.update st.proc p (some ⟨inv.opId, inv.op, sAfter⟩)
            activeSteps := Function.update st.activeSteps p (st.activeSteps p + 1)
            records := st.records
            log := st.log ++ [mkLog] }
          (match mkLog with
            | .invoke _ _ _ => False
            | .localStep t opId q _ _ rret => opId = inv.opId ∧ q = p ∧ t = st.stepIdx ∧ rret = none
            | .objStep t opId q _ _ _ _ _ rret => opId = inv.opId ∧ q = p ∧ t = st.stepIdx ∧ rret = none
            | .noop _ => False) →
          TraceInv validOp st' := by
        intro sAfter mkLog hret hmkLog baseVal' st' hlog_shape
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [st', List.length_append, hlen]
        · intro i hi
          simp only [st', List.length_append, List.length_singleton] at hi
          by_cases hil : i < st.log.length
          · rw [List.getElem_append_left hil]; exact hinv.log_indices i hil
          · have hieq : i = st.log.length := by omega
            subst hieq
            rw [List.getElem_append_right (Nat.le_refl _)]
            simpa [hlen] using hmkLog
        · intro e he
          rcases List.mem_append.1 he with he | he
          · have hprev := hinv.log_records e he
            cases e with
            | invoke t q opq => exact hprev
            | localStep t opId q s1 s2 rret =>
              rcases hprev with ⟨ht, rec, hrec, hbound⟩
              exact ⟨by dsimp only [st']; omega, rec, hrec, stepRecordBound_succ hbound⟩
            | objStep t opId q o bop br s1 s2 rret =>
              rcases hprev with ⟨ht, rec, hrec, hbound⟩
              exact ⟨by dsimp only [st']; omega, rec, hrec, stepRecordBound_succ hbound⟩
            | noop _ => exact False.elim hprev
          · have heq := List.mem_singleton.1 he
            rw [heq]
            have hbound : StepRecordBound st.stepIdx inv.opId p none (st.stepIdx + 1) rec0 := by
              refine ⟨hrec0_id, hrec0_p, hrec0_b.2.1, ?_, ?_, ?_⟩
              · simp [OpRecord.endTime, hrec0_ret]
              · intro r hr; cases hr
              · intro _; simp [hrec0_ret]
            cases mkLog with
            | invoke _ _ _ => simp at hlog_shape
            | noop _ => simp at hlog_shape
            | localStep t opId q s1 s2 rret =>
              rcases hlog_shape with ⟨rfl, rfl, rfl, rfl⟩
              exact ⟨by dsimp only [st']; exact Nat.lt_succ_self _, rec0, hrec0, hbound⟩
            | objStep t opId q o bop br s1 s2 rret =>
              rcases hlog_shape with ⟨rfl, rfl, rfl, rfl⟩
              exact ⟨by dsimp only [st']; exact Nat.lt_succ_self _, rec0, hrec0, hbound⟩
        · exact hinv.records_nodup
        · intro rec hrec
          rcases hinv.records_bounds rec hrec with ⟨h1, h2, h3, h4⟩
          exact ⟨h1, Nat.lt_succ_of_lt h2, h3,
            fun t r htr => ⟨(h4 t r htr).1, Nat.lt_succ_of_lt (h4 t r htr).2⟩⟩
        · intro q invq hq
          dsimp only [st'] at hq
          by_cases hqp : q = p
          · subst hqp
            simp [Function.update] at hq
            subst hq
            exact ⟨hret, rec0, hrec0, hrec0_id, hrec0_p, hrec0_op, hrec0_ret⟩
          · simp [Function.update, hqp] at hq
            exact hinv.proc_active q invq hq
      have hupd_step_some : ∀ (sAfter : I.State) (r : Target.Resp) (mkLog : StepLog I)
          (hmkLog : mkLog.stepIdx = st.stepIdx ∧ ∀ t, mkLog ≠ .noop t)
          (baseVal' : (o : Fin numBase) → (baseObj o).Dom),
          let recs' := st.records.map (fun rec =>
            if rec.opId = inv.opId then { rec with retInfo := some (st.stepIdx, r) } else rec)
          let st' : ImplTraceState I := {
            stepIdx := st.stepIdx + 1
            baseVal := baseVal'
            proc := Function.update st.proc p none
            activeSteps := Function.update st.activeSteps p 0
            records := recs'
            log := st.log ++ [mkLog] }
          (match mkLog with
            | .invoke _ _ _ => False
            | .localStep t opId q _ _ rret => opId = inv.opId ∧ q = p ∧ t = st.stepIdx ∧ rret = some r
            | .objStep t opId q _ _ _ _ _ rret => opId = inv.opId ∧ q = p ∧ t = st.stepIdx ∧ rret = some r
            | .noop _ => False) →
          TraceInv validOp st' := by
        intro sAfter r mkLog hmkLog baseVal' recs' st' hlog_shape
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [st', List.length_append, hlen]
        · intro i hi
          simp only [st', List.length_append, List.length_singleton] at hi
          by_cases hil : i < st.log.length
          · rw [List.getElem_append_left hil]; exact hinv.log_indices i hil
          · have hieq : i = st.log.length := by omega
            subst hieq
            rw [List.getElem_append_right (Nat.le_refl _)]
            simpa [hlen] using hmkLog
        · intro e he
          rcases List.mem_append.1 he with he | he
          · have hprev := hinv.log_records e he
            cases e with
            | invoke t q opq =>
              rcases hprev with ⟨rec, hrec, h1, h2, h3, h4, h5⟩
              refine ⟨_, List.mem_map_of_mem hrec, ?_⟩
              by_cases hid : rec.opId = inv.opId
              · have hif : (if rec.opId = inv.opId then { rec with retInfo := some (st.stepIdx, r) } else rec) =
                    { rec with retInfo := some (st.stepIdx, r) } := by simp [hid]
                rw [hif]; exact ⟨h1, h2, h3, h4, h5⟩
              · have hif : (if rec.opId = inv.opId then { rec with retInfo := some (st.stepIdx, r) } else rec) =
                    rec := by simp [hid]
                rw [hif]; exact ⟨h1, h2, h3, h4, h5⟩
            | localStep t opId q s1 s2 rret =>
              rcases hprev with ⟨ht, rec, hrec, hbound⟩
              exact ⟨by dsimp only [st']; omega, _, List.mem_map_of_mem hrec,
                stepRecordBound_complete hbound ht (fun hid => (hrec_eq_of_id rec hrec hid) ▸ hrec0_ret)⟩
            | objStep t opId q o bop br s1 s2 rret =>
              rcases hprev with ⟨ht, rec, hrec, hbound⟩
              exact ⟨by dsimp only [st']; omega, _, List.mem_map_of_mem hrec,
                stepRecordBound_complete hbound ht (fun hid => (hrec_eq_of_id rec hrec hid) ▸ hrec0_ret)⟩
            | noop _ => exact False.elim hprev
          · have heq := List.mem_singleton.1 he
            rw [heq]
            have hif : (if rec0.opId = inv.opId then { rec0 with retInfo := some (st.stepIdx, r) } else rec0) =
                { rec0 with retInfo := some (st.stepIdx, r) } := by simp [hrec0_id]
            have hmem0 : { rec0 with retInfo := some (st.stepIdx, r) } ∈ recs' := by
              rw [← hif]; exact List.mem_map_of_mem hrec0
            have hbound : StepRecordBound st.stepIdx inv.opId p (some r) (st.stepIdx + 1)
                { rec0 with retInfo := some (st.stepIdx, r) } := by
              refine ⟨hrec0_id, hrec0_p, hrec0_b.2.1, ?_, ?_, ?_⟩
              · simp [OpRecord.endTime]
              · intro r' hr'; cases hr'; rfl
              · intro hnone; cases hnone
            cases mkLog with
            | invoke _ _ _ => simp at hlog_shape
            | noop _ => simp at hlog_shape
            | localStep t opId q s1 s2 rret =>
              rcases hlog_shape with ⟨rfl, rfl, rfl, rfl⟩
              exact ⟨by dsimp only [st']; exact Nat.lt_succ_self _, _, hmem0, hbound⟩
            | objStep t opId q o bop br s1 s2 rret =>
              rcases hlog_shape with ⟨rfl, rfl, rfl, rfl⟩
              exact ⟨by dsimp only [st']; exact Nat.lt_succ_self _, _, hmem0, hbound⟩
        · dsimp only [st', recs']
          rw [hmap_id _ (fun rec => by by_cases hid : rec.opId = inv.opId <;> simp [hid])]
          exact hinv.records_nodup
        · intro rec' hrec'
          simp only [st', recs', List.mem_map] at hrec'
          rcases hrec' with ⟨rec, hrec, rfl⟩
          rcases hinv.records_bounds rec hrec with ⟨h1, h2, h3, h4⟩
          by_cases hid : rec.opId = inv.opId
          · have hif : (if rec.opId = inv.opId then { rec with retInfo := some (st.stepIdx, r) } else rec) =
                { rec with retInfo := some (st.stepIdx, r) } := by simp [hid]
            rw [hif]
            refine ⟨h1, Nat.lt_succ_of_lt h2, h3, fun t' r' htr' => ?_⟩
            simp only [Option.some.injEq, Prod.mk.injEq] at htr'
            rcases htr' with ⟨rfl, rfl⟩
            exact ⟨h2, Nat.lt_succ_self _⟩
          · have hif : (if rec.opId = inv.opId then { rec with retInfo := some (st.stepIdx, r) } else rec) =
                rec := by simp [hid]
            rw [hif]
            exact ⟨h1, Nat.lt_succ_of_lt h2, h3,
              fun t' r' htr' => ⟨(h4 t' r' htr').1, Nat.lt_succ_of_lt (h4 t' r' htr').2⟩⟩
        · intro q invq hq
          dsimp only [st'] at hq
          by_cases hqp : q = p
          · subst hqp; simp [Function.update] at hq
          · simp [Function.update, hqp] at hq
            obtain ⟨hqr, recq, hrecq, h1, h2, h3, h4⟩ := hinv.proc_active q invq hq
            have hne : recq.opId ≠ inv.opId := by
              rw [h1]; exact hstepIdx_eq q hqp invq hq
            refine ⟨hqr, recq, ?_, h1, h2, h3, h4⟩
            simp only [st', recs', List.mem_map]
            exact ⟨recq, hrecq, by simp [hne]⟩
      unfold stepTrace
      simp only [hp]
      cases hact : I.nextAct p inv.localSt with
      | none =>
        let sAfter := I.stepLocal p inv.localSt
        cases hret : I.result sAfter with
        | none =>
          have := hupd_step_none sAfter
            (.localStep st.stepIdx inv.opId p inv.localSt sAfter none) hret
            ⟨rfl, fun t h => by cases h⟩ st.baseVal ⟨rfl, rfl, rfl, rfl⟩
          simpa [sAfter, hret] using this
        | some r =>
          have := hupd_step_some sAfter r
            (.localStep st.stepIdx inv.opId p inv.localSt sAfter (some r))
            ⟨rfl, fun t h => by cases h⟩ st.baseVal ⟨rfl, rfl, rfl, rfl⟩
          simpa [sAfter, hret] using this
      | some act =>
        rcases act with ⟨o, bop⟩
        let res := (baseObj o).spec (st.baseVal o) bop
        let sAfter := I.stepObj p inv.localSt o res.2
        let baseVal' : (o' : Fin numBase) → (baseObj o').Dom :=
          fun o' => if h : o' = o then h ▸ res.1 else st.baseVal o'
        cases hret : I.result sAfter with
        | none =>
          have := hupd_step_none sAfter
            (.objStep st.stepIdx inv.opId p o bop res.2 inv.localSt sAfter none) hret
            ⟨rfl, fun t h => by cases h⟩ baseVal' ⟨rfl, rfl, rfl, rfl⟩
          simpa [res, sAfter, baseVal', hret] using this
        | some r =>
          have := hupd_step_some sAfter r
            (.objStep st.stepIdx inv.opId p o bop res.2 inv.localSt sAfter (some r))
            ⟨rfl, fun t h => by cases h⟩ baseVal' ⟨rfl, rfl, rfl, rfl⟩
          simpa [res, sAfter, baseVal', hret] using this

/-- Every valid schedule preserves `TraceInv`. -/
theorem traceInv_execFrom {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n numBase baseObj Target) (validOp : Fin n → Target.Op → Prop)
    {st : ImplTraceState I} (hinv : TraceInv validOp st)
    {sched : List (ImplAction n Target)} (hv : ValidScheduleFrom I validOp st sched) :
    TraceInv validOp (execTraceFrom I st sched) := by
  induction sched generalizing st with
  | nil => exact hinv
  | cons a rest ih => exact ih (traceInv_step hinv hv.1) hv.2

/-- Every execution of a valid schedule from `initTraceState I` satisfies `TraceInv`. -/
theorem traceInv_exec {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n numBase baseObj Target) (validOp : Fin n → Target.Op → Prop)
    {sched : List (ImplAction n Target)} (hv : ValidSched I validOp sched) :
    TraceInv validOp (execTrace I sched) :=
  traceInv_execFrom I validOp (traceInv_init I validOp) hv

/-- A linearized operation entry `(opId, op, resp)` in a sequential witness list. -/
structure LinEntry (Target : ObjSpec) where
  -- Identifier matching `OpRecord.opId` in the execution.
  opId : ℕ
  -- Operation applied to `Target`.
  op : Target.Op
  -- Linearized response (must equal actual response if the invocation completed).
  resp : Target.Resp

/-- Sequential consistency of a list of `LinEntry Target` starting from state `d`. -/
def ValidSeqHistory (Target : ObjSpec) : Target.Dom → List (LinEntry Target) → Prop
  | _, [] => True
  | d, e :: rest =>
    let res := Target.spec d e.op
    e.resp = res.2 ∧ ValidSeqHistory Target res.1 rest

/-- Herlihy–Wing linearizability predicate for a witness list `L` relative to execution
records `recs` and total schedule length `totalLen`. -/
structure IsLinearization {n : ℕ} (Target : ObjSpec) (totalLen : ℕ)
    (recs : List (OpRecord n Target)) (L : List (LinEntry Target)) : Prop where
  -- No invocation is linearized more than once.
  nodup : (L.map LinEntry.opId).Nodup
  -- Each linearized item matches an invocation record (and its actual return value if completed).
  matches_records : ∀ e ∈ L, ∃ rec ∈ recs,
    e.opId = rec.opId ∧ e.op = rec.op ∧
    (∀ t r, rec.retInfo = some (t, r) → e.resp = r)
  -- Every completed invocation in `recs` appears in `L`.
  completed_included : ∀ rec ∈ recs, rec.retInfo.isSome → rec.opId ∈ L.map LinEntry.opId
  -- Real-time precedence: if `L[i]` appears before `L[j]`, `L[j]` did not finish before `L[i]` started.
  real_time_order : ∀ (i j : ℕ) (hi : i < L.length) (hj : j < L.length), i < j →
    ∀ recI ∈ recs, ∀ recJ ∈ recs,
      recI.opId = L[i].opId → recJ.opId = L[j].opId →
      recI.startTime ≤ recJ.endTime totalLen
  -- The responses in `L` match `Target.spec` sequentially from `Target.init`.
  seq_valid : ValidSeqHistory Target Target.init L

/-- An implementation `I` is linearizable (under caller precondition `validOp`) if every valid
finite schedule admits an `IsLinearization` witness. -/
def LinearizableImpl {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n numBase baseObj Target) (validOp : Fin n → Target.Op → Prop) : Prop :=
  ∀ sched : List (ImplAction n Target), ValidSched I validOp sched →
    ∃ L : List (LinEntry Target),
      IsLinearization Target sched.length (execTrace I sched).records L

/-- Insertion helper for deterministic sorting by `ℕ` key. -/
def insertSorted {α : Type} (key : α → ℕ) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if key x ≤ key y then x :: y :: ys else y :: insertSorted key x ys

/-- Deterministic insertion sort by `key : α → ℕ`. -/
def sortByKey {α : Type} (key : α → ℕ) : List α → List α
  | [] => []
  | x :: xs => insertSorted key x (sortByKey key xs)

/-- Membership in `insertSorted` equals membership in `x :: l`. -/
theorem mem_insertSorted {α : Type} (key : α → ℕ) (x z : α) (l : List α) :
    z ∈ insertSorted key x l ↔ z = x ∨ z ∈ l := by
  induction l with
  | nil => simp [insertSorted]
  | cons y ys ih =>
    unfold insertSorted
    by_cases h : key x ≤ key y
    · simp [h]
    · simp [h, ih, or_left_comm]

/-- Membership in `sortByKey` equals membership in the input list. -/
theorem mem_sortByKey {α : Type} (key : α → ℕ) (z : α) (l : List α) :
    z ∈ sortByKey key l ↔ z ∈ l := by
  induction l with
  | nil => simp [sortByKey]
  | cons x xs ih => simp [sortByKey, mem_insertSorted, ih]

/-- `insertSorted` preserves key-nondecreasing order. -/
theorem chain_insertSorted {α : Type} (key : α → ℕ) (x : α) (l : List α)
    (hl : List.Pairwise (fun a b => key a ≤ key b) l) :
    List.Pairwise (fun a b => key a ≤ key b) (insertSorted key x l) := by
  induction l with
  | nil => exact List.pairwise_singleton _ _
  | cons y ys ih =>
    rcases List.pairwise_cons.1 hl with ⟨hy, hys⟩
    unfold insertSorted
    by_cases h : key x ≤ key y
    · simp only [h, ↓reduceIte]
      refine List.pairwise_cons.2 ⟨fun z hz => ?_, hl⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact h
      · exact Nat.le_trans h (hy z hz)
    · simp only [h, ↓reduceIte]
      refine List.pairwise_cons.2 ⟨fun z hz => ?_, ih hys⟩
      rcases (mem_insertSorted key x z ys).1 hz with rfl | hz
      · omega
      · exact hy z hz

/-- `sortByKey` always produces a key-nondecreasing list. -/
theorem pairwise_sortByKey {α : Type} (key : α → ℕ) (l : List α) :
    List.Pairwise (fun a b => key a ≤ key b) (sortByKey key l) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons x xs ih => exact chain_insertSorted key x (sortByKey key xs) ih

/-- `sortByKey` preserves `List.Nodup` when mapped through any function `proj` whose original
mapped list was `Nodup`. -/
theorem nodup_map_insertSorted {α β : Type} (key : α → ℕ) (proj : α → β) (x : α) (l : List α)
    (hnd : (l.map proj).Nodup) (hx : proj x ∉ l.map proj) :
    ((insertSorted key x l).map proj).Nodup := by
  induction l with
  | nil => exact List.nodup_singleton _
  | cons y ys ih =>
    rcases List.nodup_cons.1 hnd with ⟨hynot, hys⟩
    unfold insertSorted
    by_cases h : key x ≤ key y
    · simp only [h, ↓reduceIte, List.map_cons]
      exact List.nodup_cons.2 ⟨hx, hnd⟩
    · simp only [h, ↓reduceIte, List.map_cons]
      refine List.nodup_cons.2 ⟨fun hmem => ?_, ?_⟩
      · rcases List.mem_map.1 hmem with ⟨z, hz, hzx⟩
        rcases (mem_insertSorted key x z ys).1 hz with rfl | hz
        · exact hx (hzx ▸ List.mem_cons_self)
        · exact hynot (hzx ▸ List.mem_map_of_mem hz)
      · exact ih hys (fun hmem => hx (List.mem_cons_of_mem (proj y) hmem))

/-- `sortByKey` preserves `Nodup` of any projection `proj`. -/
theorem nodup_map_sortByKey {α β : Type} (key : α → ℕ) (proj : α → β) (l : List α)
    (hnd : (l.map proj).Nodup) : ((sortByKey key l).map proj).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    rcases List.nodup_cons.1 hnd with ⟨hxnot, hxs⟩
    refine nodup_map_insertSorted key proj x (sortByKey key xs) (ih hxs) ?_
    intro hmem
    rcases List.mem_map.1 hmem with ⟨z, hz, hzx⟩
    rw [mem_sortByKey] at hz
    exact hxnot (hzx ▸ List.mem_map_of_mem hz)

/-- A linearization point entry pairing a step-index timestamp `lp` with a `LinEntry Target`. -/
structure LPEntry (Target : ObjSpec) where
  -- Atomic linearization step index inside `[rec.startTime, rec.endTime]`.
  lp : ℕ
  -- Linearized entry.
  entry : LinEntry Target

/-- Bridge from distinct atomic step-index linearization points (`LPEntry Target`) to
`IsLinearization` (`[Qadri16-E3]`). -/
theorem isLinearization_of_lp {n : ℕ} (Target : ObjSpec) (totalLen : ℕ)
    (recs : List (OpRecord n Target)) (lps : List (LPEntry Target))
    (hnd_recs : (recs.map OpRecord.opId).Nodup)
    (hnd_id : (lps.map (fun x => x.entry.opId)).Nodup)
    (hnd_lp : (lps.map LPEntry.lp).Nodup)
    (hbounds : ∀ x ∈ lps, ∃ rec ∈ recs,
      x.entry.opId = rec.opId ∧ x.entry.op = rec.op ∧
      (∀ t r, rec.retInfo = some (t, r) → x.entry.resp = r) ∧
      rec.startTime ≤ x.lp ∧ x.lp ≤ rec.endTime totalLen)
    (hcompl : ∀ rec ∈ recs, rec.retInfo.isSome → rec.opId ∈ lps.map (fun x => x.entry.opId))
    (hseq : ValidSeqHistory Target Target.init ((sortByKey LPEntry.lp lps).map LPEntry.entry)) :
    IsLinearization Target totalLen recs ((sortByKey LPEntry.lp lps).map LPEntry.entry) := by
  let sorted := sortByKey LPEntry.lp lps
  let L := sorted.map LPEntry.entry
  have hmem_sorted : ∀ x, x ∈ sorted ↔ x ∈ lps := fun x => mem_sortByKey LPEntry.lp x lps
  have hpair : List.Pairwise (fun a b : LPEntry Target => a.lp ≤ b.lp) sorted :=
    pairwise_sortByKey LPEntry.lp lps
  have hnd_lp_s : (sorted.map LPEntry.lp).Nodup := nodup_map_sortByKey LPEntry.lp LPEntry.lp lps hnd_lp
  refine ⟨?_, ?_, ?_, ?_, hseq⟩
  · have hmap : L.map LinEntry.opId = sorted.map (fun x => x.entry.opId) := by
      simp [L, List.map_map, Function.comp_def]
    rw [hmap]
    exact nodup_map_sortByKey LPEntry.lp (fun x => x.entry.opId) lps hnd_id
  · intro e he
    rcases List.mem_map.1 he with ⟨x, hx, rfl⟩
    obtain ⟨rec, hrec, h1, h2, h3, _⟩ := hbounds x ((hmem_sorted x).1 hx)
    exact ⟨rec, hrec, h1, h2, h3⟩
  · intro rec hrec hcomp
    have hin := hcompl rec hrec hcomp
    rcases List.mem_map.1 hin with ⟨x, hx, hxeq⟩
    refine List.mem_map.2 ⟨x.entry, List.mem_map_of_mem ((hmem_sorted x).2 hx), hxeq⟩
  · intro i j hi hj hij recI hrecI recJ hrecJ hidI hidJ
    have hi' : i < sorted.length := by simpa [L, List.length_map] using hi
    have hj' : j < sorted.length := by simpa [L, List.length_map] using hj
    have hxI := hbounds sorted[i] ((hmem_sorted _).1 (List.getElem_mem hi'))
    have hxJ := hbounds sorted[j] ((hmem_sorted _).1 (List.getElem_mem hj'))
    rcases hxI with ⟨recI', hrecI', hidI', _, _, hstartI, _⟩
    rcases hxJ with ⟨recJ', hrecJ', hidJ', _, _, _, hendJ⟩
    have hrec_eq_I : recI = recI' := by
      apply opRecord_eq_of_opId_eq hnd_recs hrecI hrecI'
      simp only [List.getElem_map] at hidI
      exact hidI.trans hidI'
    have hrec_eq_J : recJ = recJ' := by
      apply opRecord_eq_of_opId_eq hnd_recs hrecJ hrecJ'
      simp only [List.getElem_map] at hidJ
      exact hidJ.trans hidJ'
    have hlp_le : sorted[i].lp ≤ sorted[j].lp :=
      (List.pairwise_iff_getElem.1 hpair) i j hi' hj' hij
    have hlp_ne : sorted[i].lp ≠ sorted[j].lp := by
      intro heq
      have hinj := List.nodup_iff_injective_getElem.1 hnd_lp_s
      have h1 : (⟨i, by simpa using hi'⟩ : Fin (sorted.map LPEntry.lp).length) =
          ⟨j, by simpa using hj'⟩ := by
        apply hinj
        simpa [List.getElem_map] using heq
      have hij_eq : i = j := Fin.val_eq_of_eq h1
      omega
    rw [hrec_eq_I, hrec_eq_J]
    omega

/-- Bounded wait-free step bound for an `ObjImpl`: every active invocation has taken strictly
fewer than `B` steps of the invoking process. -/
def BoundedWaitFreeImpl {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n numBase baseObj Target) (validOp : Fin n → Target.Op → Prop) : Prop :=
  ∃ B : ℕ, ∀ sched : List (ImplAction n Target), ValidSched I validOp sched →
    ∀ p : Fin n, (execTrace I sched).proc p |>.isSome → (execTrace I sched).activeSteps p < B

/-- General wait-free termination for an `ObjImpl`: in any infinite schedule extending a valid
prefix where process `p` has an active invocation and takes infinitely many `.step p` steps,
that invocation eventually completes. -/
def WaitFreeImpl {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n numBase baseObj Target) (validOp : Fin n → Target.Op → Prop) : Prop :=
  ∀ (prefixSched : List (ImplAction n Target)), ValidSched I validOp prefixSched →
    ∀ (p : Fin n) (inv : ActiveInv I), (execTrace I prefixSched).proc p = some inv →
      ∀ (f : ℕ → ImplAction n Target),
        (∀ k : ℕ, ValidAction validOp
          (execTraceFrom I (execTrace I prefixSched) (List.ofFn (fun i : Fin k => f i))) (f k)) →
        (∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ f k = .step p) →
        ∃ k : ℕ, ∀ inv', (execTraceFrom I (execTrace I prefixSched)
          (List.ofFn (fun i : Fin k => f i))).proc p = some inv' → inv'.opId ≠ inv.opId

/-- Bounded wait-free linearizable implementation bundle. -/
structure BoundedWaitFreeLinImpl {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec}
    {Target : ObjSpec} (I : ObjImpl n numBase baseObj Target)
    (validOp : Fin n → Target.Op → Prop) : Prop where
  -- Every valid finite execution is linearizable to `Target`.
  linearizable : LinearizableImpl I validOp
  -- Every invocation completes within a uniform bounded number of its own steps.
  boundedWaitFree : BoundedWaitFreeImpl I validOp

/-- General wait-free linearizable implementation bundle. -/
structure WaitFreeLinImpl {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec}
    {Target : ObjSpec} (I : ObjImpl n numBase baseObj Target)
    (validOp : Fin n → Target.Op → Prop) : Prop where
  -- Every valid finite execution is linearizable to `Target`.
  linearizable : LinearizableImpl I validOp
  -- Every invocation completes in finitely many of its own steps in any valid extension.
  waitFree : WaitFreeImpl I validOp

-- Helper: a valid step preserves `activeSteps p` monotonicity while `proc p` stays active.
private theorem stepTrace_activeSteps_of_still_active {n numBase : ℕ}
    {baseObj : Fin numBase → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n numBase baseObj Target) (validOp : Fin n → Target.Op → Prop)
    (st : ImplTraceState I) (p : Fin n) (a : ImplAction n Target)
    (hact : (st.proc p).isSome) (hval : ValidAction validOp st a)
    (hstill : ((stepTrace I st a).proc p).isSome) :
    (a = .step p → (stepTrace I st a).activeSteps p = st.activeSteps p + 1) ∧
    (a ≠ .step p → (stepTrace I st a).activeSteps p = st.activeSteps p) := by
  cases a with
  | invoke q op =>
    have hqp : q ≠ p := by
      rintro rfl
      rw [hval.1] at hact
      simp at hact
    simp only [stepTrace]
    rw [hval.1]
    constructor
    · intro h; cases h
    · intro _; dsimp only; rw [Function.update_of_ne hqp.symm]
  | step q =>
    by_cases hqp : q = p
    · subst hqp
      simp only [ne_eq, not_true_eq_false, false_implies, and_true]
      intro _
      rw [Option.isSome_iff_exists] at hact
      rcases hact with ⟨inv, hinv⟩
      simp only [stepTrace, hinv] at hstill ⊢
      cases hna : I.nextAct q inv.localSt with
      | none =>
        simp only [hna] at hstill ⊢
        cases hres : I.result (I.stepLocal q inv.localSt) with
        | none => simp [Function.update]
        | some r => simp [hres, Function.update] at hstill
      | some act =>
        simp only [hna] at hstill ⊢
        cases hres : I.result (I.stepObj q inv.localSt act.1
            ((baseObj act.1).spec (st.baseVal act.1) act.2).2) with
        | none => simp [Function.update]
        | some r => simp [hres, Function.update] at hstill
    · constructor
      · intro h; exact False.elim (hqp (ImplAction.step.inj h))
      · intro _
        simp only [stepTrace]
        cases hq : st.proc q with
        | none => simp
        | some inv =>
          dsimp only
          cases hna : I.nextAct q inv.localSt with
          | none =>
            dsimp only
            cases I.result (I.stepLocal q inv.localSt) <;>
              simp [Function.update_of_ne (Ne.symm hqp)]
          | some act =>
            dsimp only
            cases I.result (I.stepObj q inv.localSt act.1
                ((baseObj act.1).spec (st.baseVal act.1) act.2).2) <;>
              simp [Function.update_of_ne (Ne.symm hqp)]

/-- Bounded wait-freedom for `ObjImpl` implies general wait-freedom. -/
theorem boundedWaitFreeImpl_implies_waitFreeImpl {n numBase : ℕ}
    {baseObj : Fin numBase → ObjSpec} {Target : ObjSpec}
    {I : ObjImpl n numBase baseObj Target} {validOp : Fin n → Target.Op → Prop}
    (hb : BoundedWaitFreeImpl I validOp) : WaitFreeImpl I validOp := by
  intro prefixSched hpref p inv hpinv f hfval hfinf
  obtain ⟨B, hB⟩ := hb
  by_contra hstay
  push Not at hstay
  let hpref_st := fun k : ℕ =>
    execTraceFrom I (execTrace I prefixSched) (List.ofFn (fun i : Fin k => f i))
  have hstay_some : ∀ k : ℕ, ((hpref_st k).proc p).isSome := by
    intro k
    obtain ⟨inv', hinv', _⟩ := hstay k
    simp [hpref_st, hinv']
  have hsched_val : ∀ k : ℕ,
      ValidSched I validOp (prefixSched ++ List.ofFn (fun i : Fin k => f i)) := by
    intro k
    rw [ValidSched, validScheduleFrom_append]
    refine ⟨hpref, ?_⟩
    clear hstay hstay_some hB hpinv hfinf
    induction k with
    | zero => simp [ValidScheduleFrom]
    | succ m ih =>
      rw [ofFn_succ_eq_append f m, validScheduleFrom_append]
      exact ⟨ih, hfval m, trivial⟩
  have hgrow : ∀ m : ℕ, ∃ k : ℕ, m ≤ (hpref_st k).activeSteps p := by
    intro m
    induction m with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨k0, hk0⟩ := ih
      have hmono : ∀ t : ℕ, k0 ≤ t → (hpref_st k0).activeSteps p ≤ (hpref_st t).activeSteps p := by
        intro t hkt
        induction t with
        | zero =>
          have h0 : k0 = 0 := Nat.eq_zero_of_le_zero hkt
          subst h0; exact Nat.le_refl _
        | succ t' iht =>
          by_cases hle : k0 ≤ t'
          · have hs1 : hpref_st (t' + 1) = stepTrace I (hpref_st t') (f t') := by
              change execTraceFrom I (execTrace I prefixSched) (List.ofFn fun i : Fin (t' + 1) => f i) = _
              rw [ofFn_succ_eq_append f t', execTraceFrom_append]
              rfl
            have hstep := stepTrace_activeSteps_of_still_active I validOp (hpref_st t') p (f t')
              (hstay_some t') (hfval t') (hs1 ▸ hstay_some (t' + 1))
            rw [hs1]
            by_cases heq : f t' = .step p
            · rw [hstep.1 heq]; exact Nat.le_trans (iht hle) (Nat.le_succ _)
            · rw [hstep.2 heq]; exact iht hle
          · have hteq : k0 = t' + 1 := by omega
            subst hteq; exact Nat.le_refl _
      obtain ⟨j, hkj, hfj⟩ := hfinf k0
      refine ⟨j + 1, ?_⟩
      have hs1 : hpref_st (j + 1) = stepTrace I (hpref_st j) (f j) := by
        change execTraceFrom I (execTrace I prefixSched) (List.ofFn fun i : Fin (j + 1) => f i) = _
        rw [ofFn_succ_eq_append f j, execTraceFrom_append]
        rfl
      have hstep := stepTrace_activeSteps_of_still_active I validOp (hpref_st j) p (f j)
        (hstay_some j) (hfval j) (hs1 ▸ hstay_some (j + 1))
      rw [hs1, hstep.1 hfj]
      have := hmono j hkj
      omega
  obtain ⟨k, hk⟩ := hgrow B
  have hk_bound := hB (prefixSched ++ List.ofFn (fun i : Fin k => f i)) (hsched_val k) p
    (by
      have := hstay_some k
      simpa [hpref_st, execTrace, execTraceFrom_append] using this)
  have hk_act : (execTrace I (prefixSched ++ List.ofFn (fun i : Fin k => f i))).activeSteps p =
      (hpref_st k).activeSteps p := by
    simp [hpref_st, execTrace, execTraceFrom_append]
  omega

/-- Every bounded wait-free linearizable implementation is wait-free linearizable. -/
theorem boundedWaitFreeLinImpl_implies_waitFreeLinImpl {n numBase : ℕ}
    {baseObj : Fin numBase → ObjSpec} {Target : ObjSpec}
    {I : ObjImpl n numBase baseObj Target} {validOp : Fin n → Target.Op → Prop}
    (hb : BoundedWaitFreeLinImpl I validOp) : WaitFreeLinImpl I validOp where
  linearizable := hb.linearizable
  waitFree := boundedWaitFreeImpl_implies_waitFreeImpl hb.boundedWaitFree

end ObjectImplementations

section Composition

/-! ## Section 4: Compositional Linearizability & Algorithm Composition -/

/-- Total number of flattened base objects summed across an outer array of `subNum`. -/
def flatSum : {k : ℕ} → (Fin k → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, f => f 0 + flatSum (fun i => f i.succ)

/-- Pack `(b, j)` into its flattened index in `Fin (flatSum subNum)`. -/
def flatPack : {k : ℕ} → {subNum : Fin k → ℕ} →
    (b : Fin k) → Fin (subNum b) → Fin (flatSum subNum)
  | _ + 1, _, ⟨0, _⟩, j => ⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩
  | _ + 1, subNum, ⟨m + 1, hm⟩, j =>
    let r := flatPack (subNum := fun i => subNum i.succ) ⟨m, Nat.lt_of_succ_lt_succ hm⟩ j
    ⟨subNum 0 + r.val, Nat.add_lt_add_left r.isLt _⟩

/-- Unpack a flattened index in `Fin (flatSum subNum)` back into `(b, j)`. -/
def flatUnpack : {k : ℕ} → {subNum : Fin k → ℕ} →
    Fin (flatSum subNum) → Σ b : Fin k, Fin (subNum b)
  | _ + 1, subNum, idx =>
    if h : idx.val < subNum 0 then
      ⟨0, ⟨idx.val, h⟩⟩
    else
      let rest := flatUnpack (subNum := fun i => subNum i.succ)
        ⟨idx.val - subNum 0, by have := idx.isLt; dsimp [flatSum] at this; omega⟩
      ⟨rest.1.succ, rest.2⟩

-- Helper: index arithmetic for `flatPack b'.succ j'`.
private theorem flatPack_succ_val {k : ℕ} {subNum : Fin (k + 1) → ℕ}
    (b' : Fin k) (j' : Fin (subNum b'.succ)) :
    (flatPack (subNum := subNum) b'.succ j').val =
      subNum 0 + (flatPack (subNum := fun i => subNum i.succ) b' j').val := by
  have hb : b'.succ = ⟨b'.val + 1, Nat.succ_lt_succ b'.isLt⟩ := rfl
  cases b' with | mk m hm => rfl

/-- `flatUnpack` is a left inverse of `flatPack`. -/
theorem flatUnpack_flatPack : {k : ℕ} → {subNum : Fin k → ℕ} →
    ∀ (b : Fin k) (j : Fin (subNum b)), flatUnpack (flatPack b j) = ⟨b, j⟩
  | 0, _, b, _ => Fin.elim0 b
  | k + 1, subNum, ⟨0, h0⟩, j => by
    have hj : (⟨j.val, Nat.lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩ :
        Fin (flatSum subNum)).val < subNum 0 := j.isLt
    change flatUnpack (k := k + 1) (subNum := subNum) ⟨j.val, _⟩ = _
    rw [flatUnpack, dite_eq_left hj]
    rfl
  | k + 1, subNum, ⟨m + 1, hm⟩, j => by
    let r := flatPack (subNum := fun i => subNum i.succ) ⟨m, Nat.lt_of_succ_lt_succ hm⟩ j
    change flatUnpack (k := k + 1) (subNum := subNum) ⟨subNum 0 + r.val, _⟩ = _
    have hnot : ¬ (⟨subNum 0 + r.val, Nat.add_lt_add_left r.isLt _⟩ :
        Fin (flatSum subNum)).val < subNum 0 := by dsimp; omega
    rw [flatUnpack, dite_eq_right hnot]
    have hsub : (⟨subNum 0 + r.val - subNum 0, by omega⟩ :
        Fin (flatSum (fun i => subNum i.succ))) = r := by
      ext; simp
    dsimp only
    rw [hsub]
    change (let rest := flatUnpack r; ⟨rest.1.succ, rest.2⟩ :
        Σ b : Fin (k + 1), Fin (subNum b)) = ⟨⟨m + 1, hm⟩, j⟩
    rw [flatUnpack_flatPack (k := k) (subNum := fun i => subNum i.succ)
      ⟨m, Nat.lt_of_succ_lt_succ hm⟩ j]
    rfl

/-- `flatPack` is a left inverse of `flatUnpack`. -/
theorem flatPack_flatUnpack : {k : ℕ} → {subNum : Fin k → ℕ} →
    ∀ idx : Fin (flatSum subNum),
      flatPack (flatUnpack idx).1 (flatUnpack idx).2 = idx
  | 0, _, idx => False.elim (Nat.not_lt_zero idx.val idx.isLt)
  | k + 1, subNum, idx => by
    by_cases h : idx.val < subNum 0
    · have hunp : flatUnpack (k := k + 1) (subNum := subNum) idx = ⟨0, ⟨idx.val, h⟩⟩ := by
        rw [flatUnpack, dite_eq_left h]
      rw [hunp]
      ext; rfl
    · let idx' : Fin (flatSum (fun i => subNum i.succ)) :=
        ⟨idx.val - subNum 0, by have := idx.isLt; dsimp [flatSum] at this; omega⟩
      have hunp : flatUnpack (k := k + 1) (subNum := subNum) idx =
          ⟨(flatUnpack idx').1.succ, (flatUnpack idx').2⟩ := by
        rw [flatUnpack, dite_eq_right h]
      rw [hunp]
      have ih := flatPack_flatUnpack (k := k) (subNum := fun i => subNum i.succ) idx'
      dsimp only
      generalize flatUnpack idx' = u at ih ⊢
      rcases u with ⟨b', j'⟩
      ext
      rw [flatPack_succ_val]
      have hv : (flatPack (subNum := fun i => subNum i.succ) b' j').val = idx.val - subNum 0 := by
        simpa [idx'] using congrArg Fin.val ih
      rw [hv]
      omega

/-- Flattened array of base object specifications indexed by `Fin (flatSum subNum)`. -/
def flatBaseObj {k : ℕ} (subNum : Fin k → ℕ)
    (subBase : (b : Fin k) → Fin (subNum b) → ObjSpec) (idx : Fin (flatSum subNum)) : ObjSpec :=
  let u := flatUnpack idx
  subBase u.1 u.2

/-- Base object at `flatPack b j` equals `subBase b j`. -/
theorem flatBaseObj_pack {k : ℕ} {subNum : Fin k → ℕ}
    {subBase : (b : Fin k) → Fin (subNum b) → ObjSpec} (b : Fin k) (j : Fin (subNum b)) :
    flatBaseObj subNum subBase (flatPack b j) = subBase b j := by
  have hu := flatUnpack_flatPack b j
  dsimp only [flatBaseObj]
  generalize flatUnpack (flatPack b j) = u at hu
  subst hu
  rfl

/-- `ObjSpec.spec` commutes with specification equality casts. -/
theorem objSpec_cast_eq {A B : ObjSpec} (h : A = B)
    (v : B.Dom) (u : A.Dom) (hu : u = cast (congrArg ObjSpec.Dom h.symm) v) (op : A.Op) :
    let resB := B.spec v (cast (congrArg ObjSpec.Op h) op)
    let resA := A.spec u op
    resB.1 = cast (congrArg ObjSpec.Dom h) resA.1 ∧
    resB.2 = cast (congrArg ObjSpec.Resp h) resA.2 := by
  subst h; subst hu; exact ⟨rfl, rfl⟩

/-- Two strictly key-sorted lists with identical membership are equal. -/
theorem list_eq_of_pairwise_lt_of_mem_iff {α : Type*} (key : α → ℕ)
    {l₁ l₂ : List α} (hp₁ : List.Pairwise (fun a b => key a < key b) l₁)
    (hp₂ : List.Pairwise (fun a b => key a < key b) l₂)
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons y _ => exact nomatch (hmem y).2 List.mem_cons_self
  | cons x xs ih =>
    cases l₂ with
    | nil => exact nomatch (hmem x).1 List.mem_cons_self
    | cons y ys =>
      rw [List.pairwise_cons] at hp₁ hp₂
      have hxy : x = y := by
        by_contra hne
        have hxys : x ∈ ys := by
          rcases List.mem_cons.1 ((hmem x).1 List.mem_cons_self) with rfl | h
          · exact False.elim (hne rfl)
          · exact h
        have hyxs : y ∈ xs := by
          rcases List.mem_cons.1 ((hmem y).2 List.mem_cons_self) with rfl | h
          · exact False.elim (hne rfl)
          · exact h
        have h1 := hp₂.1 x hxys
        have h2 := hp₁.1 y hyxs
        omega
      subst hxy
      congr 1
      apply ih hp₁.2 hp₂.2
      intro z
      constructor <;> intro hz
      · rcases List.mem_cons.1 ((hmem z).1 (List.mem_cons_of_mem x hz)) with rfl | h
        · exact False.elim (Nat.lt_irrefl _ (hp₁.1 z hz))
        · exact h
      · rcases List.mem_cons.1 ((hmem z).2 (List.mem_cons_of_mem x hz)) with rfl | h
        · exact False.elim (Nat.lt_irrefl _ (hp₂.1 z hz))
        · exact h

/-- `Pairwise (≤)` combined with `Nodup` of keys implies `Pairwise (<)`. -/
theorem pairwise_lt_of_pairwise_le_nodup {α : Type*} (key : α → ℕ) {l : List α}
    (hp : List.Pairwise (fun a b => key a ≤ key b) l) (hnd : (l.map key).Nodup) :
    List.Pairwise (fun a b => key a < key b) l := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.pairwise_cons] at hp ⊢
    rcases List.nodup_cons.1 hnd with ⟨hxnot, hxs⟩
    refine ⟨fun y hy => ?_, ih hp.2 hxs⟩
    have hle := hp.1 y hy
    have hne : key x ≠ key y := fun heq => hxnot (heq ▸ List.mem_map_of_mem hy)
    omega

/-- Attach the running prefix maximum of `startOf` to each element of a list. -/
def attachScanMax {α : Type*} (startOf : α → ℕ) : ℕ → List α → List (ℕ × α)
  | _, [] => []
  | curMax, x :: xs =>
    let m := max curMax (startOf x)
    (m, x) :: attachScanMax startOf m xs

/-- Recover the underlying list from `attachScanMax`. -/
theorem attachScanMax_map_snd {α : Type*} (startOf : α → ℕ) (m : ℕ) (l : List α) :
    (attachScanMax startOf m l).map Prod.snd = l := by
  induction l generalizing m with
  | nil => rfl
  | cons x xs ih => simp [attachScanMax, ih]

/-- Prefix maxima in `attachScanMax` bound both `m` and `startOf`. -/
theorem attachScanMax_ge {α : Type*} (startOf : α → ℕ) (m : ℕ) (l : List α) :
    ∀ p ∈ attachScanMax startOf m l, m ≤ p.1 ∧ startOf p.2 ≤ p.1 := by
  induction l generalizing m with
  | nil => intro _ h; cases h
  | cons x xs ih =>
    intro p hp
    simp only [attachScanMax, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact ⟨Nat.le_max_left _ _, Nat.le_max_right _ _⟩
    · obtain ⟨h1, h2⟩ := ih (max m (startOf x)) p hp'
      exact ⟨Nat.le_trans (Nat.le_max_left _ _) h1, h2⟩

/-- Prefix maxima produced by `attachScanMax` are non-decreasing. -/
theorem attachScanMax_pairwise {α : Type*} (startOf : α → ℕ) (m : ℕ) (l : List α) :
    List.Pairwise (fun a b : ℕ × α => a.1 ≤ b.1) (attachScanMax startOf m l) := by
  induction l generalizing m with
  | nil => simp [attachScanMax]
  | cons x xs ih =>
    simp only [attachScanMax, List.pairwise_cons]
    exact ⟨fun p hp => (attachScanMax_ge startOf (max m (startOf x)) xs p hp).1,
      ih (max m (startOf x))⟩

/-- If `startOf l[i] < endOf l[j]` for all `i ≤ j`, then each `attachScanMax` timestamp stays
strictly below `endOf`. -/
theorem attachScanMax_lt_end {α : Type*} (startOf endOf : α → ℕ)
    (m : ℕ) (l : List α)
    (hm : ∀ j : ℕ, (hj : j < l.length) → m < endOf l[j])
    (hord : ∀ i j : ℕ, (hi : i < l.length) → (hj : j < l.length) →
      i ≤ j → startOf l[i] < endOf l[j]) :
    ∀ p ∈ attachScanMax startOf m l, p.1 < endOf p.2 := by
  induction l generalizing m with
  | nil => intro _ h; cases h
  | cons x xs ih =>
    intro p hp
    simp only [attachScanMax, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · have h1 := hm 0 (Nat.zero_lt_succ _)
      have h2 := hord 0 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _) (Nat.le_refl _)
      exact Nat.max_lt.2 ⟨h1, h2⟩
    · apply ih (max m (startOf x))
      · intro j hj
        have h1 := hm (j + 1) (Nat.succ_lt_succ hj)
        have h2 := hord 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) (Nat.zero_le _)
        exact Nat.max_lt.2 ⟨h1, h2⟩
      · intro i j hi hj hij
        exact hord (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (Nat.succ_le_succ hij)
      · exact hp'

/-- Local state of the single-step identity wrapper `idObjImpl`. -/
inductive IdImplState (S : ObjSpec) where
  | pending (op : S.Op)
  | done (resp : S.Resp)

/-- Single-step identity `ObjImpl` wrapping a primitive base object `S`. -/
def idObjImpl (n : ℕ) (S : ObjSpec) : ObjImpl n 1 (fun _ => S) S where
  State := IdImplState S
  startOp := fun _ op => .pending op
  result := fun st => match st with | .pending _ => none | .done r => some r
  nextAct := fun _ st => match st with | .pending op => some ⟨0, op⟩ | .done _ => none
  stepLocal := fun _ st => st
  stepObj := fun _ st _ resp => match st with | .pending _ => .done resp | .done r => .done r
  startOp_pending := fun _ _ => rfl

/-- Result state obtained by running a list of `LinEntry S` through `S.spec` from `d`. -/
def runSeqHistory (S : ObjSpec) : S.Dom → List (LinEntry S) → S.Dom
  | d, [] => d
  | d, e :: rest => runSeqHistory S (S.spec d e.op).1 rest

/-- `runSeqHistory` distributes over list concatenation. -/
theorem runSeqHistory_append {S : ObjSpec} (s : S.Dom)
    (l₁ l₂ : List (LinEntry S)) :
    runSeqHistory S s (l₁ ++ l₂) = runSeqHistory S (runSeqHistory S s l₁) l₂ := by
  induction l₁ generalizing s with
  | nil => rfl
  | cons x xs ih => exact ih (S.spec s x.op).1

/-- Appending one sequentially valid entry preserves `ValidSeqHistory`. -/
theorem validSeqHistory_append_singleton {S : ObjSpec} (s : S.Dom)
    (l : List (LinEntry S)) (e : LinEntry S)
    (hl : ValidSeqHistory S s l)
    (hlast : (S.spec (runSeqHistory S s l) e.op).2 = e.resp) :
    ValidSeqHistory S s (l ++ [e]) := by
  induction l generalizing s with
  | nil => exact ⟨hlast.symm, trivial⟩
  | cons x xs ih => exact ⟨hl.1, ih (S.spec s x.op).1 hl.2 hlast⟩

-- Helper: extract linearizable history entries from `idObjImpl`'s log.
private def idEntryOf {n : ℕ} {S : ObjSpec} : StepLog (idObjImpl n S) → Option (LPEntry S)
  | .objStep t opId _ _ bop bresp _ _ _ => some ⟨t, ⟨opId, bop, bresp⟩⟩
  | _ => none

-- Helper: invariant maintained along valid `idObjImpl` schedules.
private structure IdExecInv {n : ℕ} {S : ObjSpec} (st : ImplTraceState (idObjImpl n S)) : Prop where
  trace : TraceInv (fun (_ : Fin n) (_ : S.Op) => True) st
  active_pending : ∀ p inv, st.proc p = some inv →
    inv.localSt = .pending inv.op ∧ st.activeSteps p = 0
  entries : let lps := st.log.filterMap idEntryOf
    ValidSeqHistory S S.init (lps.map LPEntry.entry) ∧
    runSeqHistory S S.init (lps.map LPEntry.entry) = st.baseVal 0 ∧
    (lps.map LPEntry.lp).Nodup ∧
    (lps.map (fun x => x.entry.opId)).Nodup ∧
    (∀ x ∈ lps, x.lp < st.stepIdx ∧ ∃ rec ∈ st.records,
      x.entry.opId = rec.opId ∧ x.entry.op = rec.op ∧
      rec.retInfo = some (x.lp, x.entry.resp) ∧
      rec.startTime ≤ x.lp ∧ x.lp ≤ rec.endTime st.stepIdx) ∧
    (∀ rec ∈ st.records, rec.retInfo.isSome → rec.opId ∈ lps.map (fun x => x.entry.opId))

/-- `validOp` weakening for `TraceInv`. -/
theorem traceInv_mono_valid {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec}
    {Target : ObjSpec} {I : ObjImpl n numBase baseObj Target}
    {v1 v2 : Fin n → Target.Op → Prop} (himpl : ∀ p op, v1 p op → v2 p op)
    {st : ImplTraceState I} (h : TraceInv v1 st) : TraceInv v2 st where
  stepIdx_eq_log_len := h.stepIdx_eq_log_len
  log_indices := h.log_indices
  log_records := fun e he => by
    have hr := h.log_records e he
    cases e with
    | invoke t p op =>
      rcases hr with ⟨rec, hmem, h1, h2, h3, h4, h5⟩
      exact ⟨rec, hmem, h1, h2, h3, h4, himpl p op h5⟩
    | localStep _ _ _ _ _ _ => exact hr
    | objStep _ _ _ _ _ _ _ _ _ => exact hr
    | noop _ => exact hr
  records_nodup := h.records_nodup
  records_bounds := fun rec hrec =>
    let ⟨h1, h2, h3, h4⟩ := h.records_bounds rec hrec
    ⟨h1, h2, himpl rec.proc rec.op h3, h4⟩
  proc_active := fun p inv hp =>
    let ⟨h1, r, h2, h3, h4, h5, h6⟩ := h.proc_active p inv hp
    ⟨h1, r, h2, h3, h4, h5, h6⟩

/-- `ValidScheduleFrom` weakens monotonically in `validOp`. -/
theorem validScheduleFrom_mono {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec}
    {Target : ObjSpec} (I : ObjImpl n numBase baseObj Target)
    {v1 v2 : Fin n → Target.Op → Prop} (himpl : ∀ p op, v1 p op → v2 p op)
    {st : ImplTraceState I} {sched : List (ImplAction n Target)}
    (h : ValidScheduleFrom I v1 st sched) : ValidScheduleFrom I v2 st sched := by
  induction sched generalizing st with
  | nil => trivial
  | cons a rest ih =>
    rcases h with ⟨ha, hrest⟩
    refine ⟨?_, ih hrest⟩
    cases a with
    | invoke p op => exact ⟨ha.1, himpl p op ha.2⟩
    | step p => exact ha

/-- `stepTrace` always increments `stepIdx` by `1`. -/
theorem stepTrace_stepIdx {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec}
    {Target : ObjSpec} (I : ObjImpl n numBase baseObj Target)
    (st : ImplTraceState I) (a : ImplAction n Target) :
    (stepTrace I st a).stepIdx = st.stepIdx + 1 := by
  cases a with
  | invoke p op =>
    cases hsp : st.proc p <;> simp [stepTrace, hsp]
  | step p =>
    cases hsp : st.proc p with
    | none => simp [stepTrace, hsp]
    | some inv =>
      simp only [stepTrace, hsp]
      cases I.nextAct p inv.localSt <;> rfl

/-- `execTraceFrom` increases `stepIdx` by the schedule length. -/
theorem execTraceFrom_stepIdx {n numBase : ℕ} {baseObj : Fin numBase → ObjSpec}
    {Target : ObjSpec} (I : ObjImpl n numBase baseObj Target)
    (st : ImplTraceState I) (sched : List (ImplAction n Target)) :
    (execTraceFrom I st sched).stepIdx = st.stepIdx + sched.length := by
  induction sched generalizing st with
  | nil => simp [execTraceFrom]
  | cons a rest ih =>
    rw [execTraceFrom, ih, stepTrace_stepIdx, List.length_cons]
    omega

-- Helper: preserve `IdExecInv` over any valid action.
private theorem idExecInv_step {n : ℕ} {S : ObjSpec}
    {st : ImplTraceState (idObjImpl n S)} (hinv : IdExecInv st)
    {a : ImplAction n S} (ha : ValidAction (fun _ _ => True) st a) :
    IdExecInv (stepTrace (idObjImpl n S) st a) := by
  have htr' := traceInv_step hinv.trace ha
  rcases hinv with ⟨htr, hact, hseq, hrun, hnd_lp, hnd_id, hxb, hcompl⟩
  cases a with
  | invoke p op =>
    let recNew : OpRecord n S :=
      { opId := st.stepIdx, proc := p, op := op, startTime := st.stepIdx, retInfo := none }
    have hstep_inv : stepTrace (idObjImpl n S) st (.invoke p op) =
        { stepIdx := st.stepIdx + 1
          baseVal := st.baseVal
          proc := Function.update st.proc p (some ⟨st.stepIdx, op, .pending op⟩)
          activeSteps := Function.update st.activeSteps p 0
          records := st.records ++ [recNew]
          log := st.log ++ [StepLog.invoke st.stepIdx p op] } := by
      simp [stepTrace, ha.1, idObjImpl, recNew]
    have hlps : (st.log ++ [StepLog.invoke st.stepIdx p op]).filterMap idEntryOf =
        st.log.filterMap idEntryOf := by
      simp [List.filterMap_append, idEntryOf]
    rw [hstep_inv]
    refine ⟨hstep_inv ▸ htr', ?_, ?_⟩
    · intro q inv hq
      by_cases hqp : q = p
      · subst hqp
        simp only [Function.update_self, Option.some.injEq] at hq
        subst hq
        exact ⟨rfl, by simp [Function.update]⟩
      · simp only [Function.update_of_ne hqp] at hq ⊢
        exact hact q inv hq
    · rw [hlps]
      refine ⟨hseq, hrun, hnd_lp, hnd_id, ?_, ?_⟩
      · intro x hx
        rcases hxb x hx with ⟨hxlt, rec, hrec, h1, h2, h3, h4, h5⟩
        refine ⟨Nat.lt_succ_of_lt hxlt, rec, List.mem_append_left _ hrec, h1, h2, h3, h4, ?_⟩
        unfold OpRecord.endTime at h5 ⊢
        cases hr : rec.retInfo <;> simp [hr] at h5 ⊢ <;> omega
      · intro rec hrec hsome
        rcases List.mem_append.1 hrec with hrec | hrec
        · exact hcompl rec hrec hsome
        · rcases List.mem_singleton.1 hrec with rfl
          simp [recNew] at hsome
  | step p =>
    have hpsome : (st.proc p).isSome = true := ha
    rw [Option.isSome_iff_exists] at hpsome
    rcases hpsome with ⟨inv, hpinv⟩
    obtain ⟨hloc, hstep0⟩ := hact p inv hpinv
    obtain ⟨hret, rec0, hrec0, hrec0_id, hrec0_p, hrec0_op, hrec0_ret⟩ :=
      htr.proc_active p inv hpinv
    have hrec0_b := htr.records_bounds rec0 hrec0
    have heq_rec : ∀ r ∈ st.records, r.opId = inv.opId → r = rec0 :=
      fun r hr hid => opRecord_eq_of_opId_eq htr.records_nodup hr hrec0 (hid.trans hrec0_id.symm)
    let res := S.spec (st.baseVal 0) inv.op
    let recs' := st.records.map (fun rec =>
      if rec.opId = inv.opId then { rec with retInfo := some (st.stepIdx, res.2) } else rec)
    have hif0 : (if rec0.opId = inv.opId then
        { rec0 with retInfo := some (st.stepIdx, res.2) } else rec0) =
        { rec0 with retInfo := some (st.stepIdx, res.2) } := by simp [hrec0_id]
    have hmem0 : { rec0 with retInfo := some (st.stepIdx, res.2) } ∈ recs' := by
      rw [← hif0]; exact List.mem_map_of_mem hrec0
    let entryNew : LPEntry S := ⟨st.stepIdx, ⟨inv.opId, inv.op, res.2⟩⟩
    let logNew : StepLog (idObjImpl n S) :=
      .objStep st.stepIdx inv.opId p 0 inv.op res.2 (.pending inv.op) (.done res.2) (some res.2)
    have hlps : (st.log ++ [logNew]).filterMap idEntryOf =
        st.log.filterMap idEntryOf ++ [entryNew] := by
      simp [List.filterMap_append, idEntryOf, entryNew, logNew]
    have hstep_sim : stepTrace (idObjImpl n S) st (.step p) =
        { stepIdx := st.stepIdx + 1
          baseVal := fun _ => res.1
          proc := Function.update st.proc p none
          activeSteps := Function.update st.activeSteps p 0
          records := recs'
          log := st.log ++ [logNew] } := by
      simp only [stepTrace, hpinv, hloc, idObjImpl, res, recs', logNew]
      congr 1
      funext o'
      have h0 : o' = 0 := Subsingleton.elim o' 0
      subst h0
      simp
    rw [hstep_sim]
    refine ⟨hstep_sim ▸ htr', ?_, ?_⟩
    · intro q invq hq
      dsimp only at hq
      by_cases hqp : q = p
      · subst hqp; simp [Function.update] at hq
      · simp only [Function.update_of_ne hqp] at hq ⊢
        exact hact q invq hq
    · rw [hlps]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.map_append]
        exact validSeqHistory_append_singleton S.init _ entryNew.entry hseq (by rw [hrun])
      · rw [List.map_append, runSeqHistory_append, hrun]
        simp [runSeqHistory, entryNew, res]
      · rw [List.map_append, List.nodup_append]
        refine ⟨hnd_lp, List.nodup_singleton _, fun t ht1 t' ht2 heq => ?_⟩
        rcases List.mem_map.1 ht1 with ⟨x, hx, rfl⟩
        rcases List.mem_singleton.1 ht2 with rfl
        have := (hxb x hx).1
        dsimp [entryNew] at heq
        omega
      · rw [List.map_append, List.nodup_append]
        refine ⟨hnd_id, List.nodup_singleton _, fun id hid1 id' hid2 heq => ?_⟩
        rcases List.mem_map.1 hid1 with ⟨x, hx, rfl⟩
        rcases List.mem_singleton.1 hid2 with rfl
        dsimp [entryNew] at heq
        obtain ⟨_, rec, hrec, hrid, _, hret_some, _⟩ := hxb x hx
        have hreq := heq_rec rec hrec (hrid.symm.trans heq)
        rw [hreq, hrec0_ret] at hret_some
        cases hret_some
      · intro x hx
        rcases List.mem_append.1 hx with hx | hx
        · obtain ⟨hxlt, rec, hrec, h1, h2, h3, h4, h5⟩ := hxb x hx
          have hne : rec.opId ≠ inv.opId := by
            intro heq
            have hreq := heq_rec rec hrec heq
            rw [hreq, hrec0_ret] at h3
            cases h3
          have hif : (if rec.opId = inv.opId then
              { rec with retInfo := some (st.stepIdx, res.2) } else rec) = rec := by simp [hne]
          refine ⟨Nat.lt_succ_of_lt hxlt, rec, ?_, h1, h2, h3, h4, ?_⟩
          · rw [← hif]; exact List.mem_map_of_mem hrec
          · unfold OpRecord.endTime at h5 ⊢
            rw [h3] at h5 ⊢
        · rcases List.mem_singleton.1 hx with rfl
          refine ⟨Nat.lt_succ_self _, { rec0 with retInfo := some (st.stepIdx, res.2) }, hmem0,
            hrec0_id.symm, hrec0_op.symm, rfl, hrec0_b.2.1.le, ?_⟩
          simp [OpRecord.endTime, entryNew]
      · intro rec' hrec' hsome
        simp only [recs', List.mem_map] at hrec'
        rcases hrec' with ⟨rec, hrec, rfl⟩
        by_cases hid : rec.opId = inv.opId
        · have hif : (if rec.opId = inv.opId then
              { rec with retInfo := some (st.stepIdx, res.2) } else rec) =
              { rec with retInfo := some (st.stepIdx, res.2) } := by simp [hid]
          rw [hif]
          simp [hid, entryNew]
        · have hif : (if rec.opId = inv.opId then
              { rec with retInfo := some (st.stepIdx, res.2) } else rec) = rec := by simp [hid]
          rw [hif] at hsome ⊢
          rw [List.map_append]
          exact List.mem_append_left _ (hcompl rec hrec hsome)

/-- `idObjImpl n S` is a bounded wait-free linearizable implementation of `S` for any `validOp`. -/
theorem idObjImpl_boundedWaitFreeLinImpl (n : ℕ) (S : ObjSpec)
    (validOp : Fin n → S.Op → Prop) :
    BoundedWaitFreeLinImpl (idObjImpl n S) validOp := by
  have hrun : ∀ sched : List (ImplAction n S), ValidSched (idObjImpl n S) validOp sched →
      IdExecInv (execTrace (idObjImpl n S) sched) := by
    intro sched hs
    have hs' : ValidScheduleFrom (idObjImpl n S) (fun _ _ => True)
        (initTraceState (idObjImpl n S)) sched :=
      validScheduleFrom_mono (idObjImpl n S) (fun _ _ _ => trivial) hs
    suffices ∀ (sc : List (ImplAction n S)) (st : ImplTraceState (idObjImpl n S)),
        IdExecInv st → ValidScheduleFrom (idObjImpl n S) (fun _ _ => True) st sc →
        IdExecInv (execTraceFrom (idObjImpl n S) st sc) by
      apply this sched (initTraceState (idObjImpl n S))
      · refine ⟨traceInv_init _ _, ?_, ?_⟩
        · intro p inv h; simp [initTraceState] at h
        · refine ⟨trivial, rfl, List.nodup_nil, List.nodup_nil, ?_, ?_⟩
          · intro x hx; simp [initTraceState] at hx
          · intro r hr; simp [initTraceState] at hr
      · exact hs'
    intro sc
    induction sc with
    | nil => intro st hinv _; exact hinv
    | cons a rest ih =>
      intro st hinv hval
      exact ih (stepTrace (idObjImpl n S) st a) (idExecInv_step hinv hval.1) hval.2
  refine ⟨?_, ?_⟩
  · intro sched hs
    have hinv := hrun sched hs
    let st := execTrace (idObjImpl n S) sched
    let lps := st.log.filterMap idEntryOf
    have hpair : List.Pairwise (fun a b : LPEntry S => a.lp ≤ b.lp) lps := by
      have hlog_idx : ∀ i (hi : i < st.log.length), st.log[i].stepIdx = i :=
        fun i hi => (hinv.trace.log_indices i hi).1
      have hsub : ∀ (l : List (StepLog (idObjImpl n S))) (off : ℕ),
          (∀ i (hi : i < l.length), l[i].stepIdx = off + i) →
          ∀ x ∈ l.filterMap idEntryOf, off ≤ x.lp := by
        intro l off hidx x hx
        induction l generalizing off with
        | nil => simp at hx
        | cons e es ih =>
          have hes : ∀ i (hi : i < es.length), es[i].stepIdx = (off + 1) + i := by
            intro i hi
            have := hidx (i + 1) (Nat.succ_lt_succ hi)
            change es[i].stepIdx = off + (i + 1) at this
            omega
          cases e with
          | invoke _ _ _ | localStep _ _ _ _ _ _ | noop _ =>
            simp only [List.filterMap_cons, idEntryOf] at hx
            exact Nat.le_trans (Nat.le_succ off) (ih (off + 1) hes hx)
          | objStep t opId q o bop bresp s1 s2 ret =>
            simp only [List.filterMap_cons, idEntryOf] at hx
            rcases List.mem_cons.1 hx with rfl | hx'
            · have h0 := hidx 0 (Nat.zero_lt_succ _)
              change t = off + 0 at h0
              dsimp only
              omega
            · exact Nat.le_trans (Nat.le_succ off) (ih (off + 1) hes hx')
      suffices ∀ (l : List (StepLog (idObjImpl n S))) (off : ℕ),
          (∀ i (hi : i < l.length), l[i].stepIdx = off + i) →
          List.Pairwise (fun a b : LPEntry S => a.lp ≤ b.lp) (l.filterMap idEntryOf) by
        exact this st.log 0 (fun i hi => by simpa using hlog_idx i hi)
      intro l off hidx
      induction l generalizing off with
      | nil => simp
      | cons e es ih =>
        have hes : ∀ i (hi : i < es.length), es[i].stepIdx = (off + 1) + i := by
          intro i hi
          have := hidx (i + 1) (Nat.succ_lt_succ hi)
          change es[i].stepIdx = off + (i + 1) at this
          omega
        cases e with
        | invoke _ _ _ | localStep _ _ _ _ _ _ | noop _ =>
          simpa [List.filterMap_cons, idEntryOf] using ih (off + 1) hes
        | objStep t opId q o bop bresp s1 s2 ret =>
          simp only [List.filterMap_cons, idEntryOf, List.pairwise_cons]
          refine ⟨fun z hz => ?_, ih (off + 1) hes⟩
          have h0 := hidx 0 (Nat.zero_lt_succ _)
          have hle := hsub es (off + 1) hes z hz
          change t = off + 0 at h0
          omega
    have hsorted_eq : sortByKey LPEntry.lp lps = lps := by
      have hnd := hinv.entries.2.2.1
      exact list_eq_of_pairwise_lt_of_mem_iff LPEntry.lp
        (pairwise_lt_of_pairwise_le_nodup LPEntry.lp (pairwise_sortByKey LPEntry.lp lps)
          (nodup_map_sortByKey LPEntry.lp LPEntry.lp lps hnd))
        (pairwise_lt_of_pairwise_le_nodup LPEntry.lp hpair hnd)
        (fun x => mem_sortByKey LPEntry.lp x lps)
    have hlen : st.stepIdx = sched.length := by
      simpa [st, execTrace, initTraceState] using
        execTraceFrom_stepIdx (idObjImpl n S) (initTraceState (idObjImpl n S)) sched
    refine ⟨(sortByKey LPEntry.lp lps).map LPEntry.entry, ?_⟩
    rw [← hlen]
    apply isLinearization_of_lp S st.stepIdx st.records lps hinv.trace.records_nodup
      hinv.entries.2.2.2.1 hinv.entries.2.2.1
    · intro x hx
      obtain ⟨_, rec, hrec, h1, h2, h3, h4, h5⟩ := hinv.entries.2.2.2.2.1 x hx
      exact ⟨rec, hrec, h1, h2, fun t r htr => by rw [htr] at h3; cases h3; rfl, h4, h5⟩
    · exact hinv.entries.2.2.2.2.2
    · rw [hsorted_eq]
      exact hinv.entries.1
  · refine ⟨1, fun sched hs p hsome => ?_⟩
    rw [Option.isSome_iff_exists] at hsome
    rcases hsome with ⟨inv, hinv⟩
    rw [((hrun sched hs).active_pending p inv hinv).2]
    omega

/-- Local state of a composed implementation `composeImpl`: either at an outer state of `I`
or inside an active sub-invocation of `Sub b`. -/
inductive CompImplState {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b)) where
  | outer (s : I.State)
  | inner (s : I.State) (b : Fin midNum) (sub : (Sub b).State)

/-- Execute `Sub b`'s object step inside `composeImpl` after unpacking a flattened index. -/
def compStepObjSigma {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (p : Fin n) (s : I.State) (b : Fin midNum) (sub : (Sub b).State)
    (u : Σ b' : Fin midNum, Fin (subNum b')) (r : (subBase u.1 u.2).Resp) :
    CompImplState I subNum subBase Sub :=
  match u with
  | ⟨b', j⟩ =>
    if h : b' = b then by
      subst h
      let sub' := (Sub b').stepObj p sub j r
      exact match (Sub b').result sub' with
        | none => .inner s b' sub'
        | some res => .outer (I.stepObj p s b' res)
    else
      .inner s b sub

/-- Specialization of `compStepObjSigma` at a packed index `flatPack b j`. -/
theorem compStepObjSigma_pack {n midNum : ℕ} {midObj : Fin midNum → ObjSpec}
    {Target : ObjSpec} (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (p : Fin n) (s : I.State) (b : Fin midNum) (sub : (Sub b).State)
    (j : Fin (subNum b)) (bresp : (subBase b j).Resp) :
    compStepObjSigma I subNum subBase Sub p s b sub (flatUnpack (flatPack b j))
      (cast (congrArg ObjSpec.Resp (flatBaseObj_pack b j).symm) bresp) =
    let sub' := (Sub b).stepObj p sub j bresp
    match (Sub b).result sub' with
    | none => .inner s b sub'
    | some res => .outer (I.stepObj p s b res) := by
  have hu := flatUnpack_flatPack b j
  have hcast : ∀ (u : Σ b' : Fin midNum, Fin (subNum b')) (he : u = ⟨b, j⟩)
      (r : (subBase u.1 u.2).Resp)
      (hr : r = cast (congrArg (fun x : Σ b', Fin (subNum b') =>
        (subBase x.1 x.2).Resp) he.symm) bresp),
      compStepObjSigma I subNum subBase Sub p s b sub u r =
        let sub' := (Sub b).stepObj p sub j bresp
        match (Sub b).result sub' with
        | none => .inner s b sub'
        | some res => .outer (I.stepObj p s b res) := by
    intro u he r hr
    subst he; subst hr
    simp [compStepObjSigma]
  exact hcast (flatUnpack (flatPack b j)) hu _ rfl

/-- Compose an outer implementation `I` over `midObj` with sub-implementations `Sub b` for each
intermediate object `b : Fin midNum`. -/
def composeImpl {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Target : ObjSpec}
    (I : ObjImpl n midNum midObj Target) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b)) :
    ObjImpl n (flatSum subNum) (flatBaseObj subNum subBase) Target where
  State := CompImplState I subNum subBase Sub
  startOp := fun p op => .outer (I.startOp p op)
  result := fun st => match st with | .outer s => I.result s | .inner _ _ _ => none
  nextAct := fun p st => match st with
    | .outer _ => none
    | .inner _ b sub =>
      match (Sub b).nextAct p sub with
      | none => none
      | some ⟨j, sop⟩ =>
        some ⟨flatPack b j, cast (congrArg ObjSpec.Op (flatBaseObj_pack b j).symm) sop⟩
  stepLocal := fun p st => match st with
    | .outer s =>
      match I.nextAct p s with
      | none => .outer (I.stepLocal p s)
      | some ⟨b, mop⟩ => .inner s b ((Sub b).startOp p mop)
    | .inner s b sub =>
      let sub' := (Sub b).stepLocal p sub
      match (Sub b).result sub' with
      | none => .inner s b sub'
      | some res => .outer (I.stepObj p s b res)
  stepObj := fun p st idx bresp => match st with
    | .outer s => .outer s
    | .inner s b sub =>
      compStepObjSigma I subNum subBase Sub p s b sub (flatUnpack idx) bresp
  startOp_pending := fun p op => I.startOp_pending p op

/-- Every flattened base object of `composeImpl` satisfies `IsConsOrReg M` if every `subBase b j` does. -/
theorem composeImpl_isConsOrReg {k M : ℕ} {subNum : Fin k → ℕ}
    {subBase : (b : Fin k) → Fin (subNum b) → ObjSpec}
    (h : ∀ b j, IsConsOrReg M (subBase b j)) :
    ∀ idx, IsConsOrReg M (flatBaseObj subNum subBase idx) :=
  fun idx => h (flatUnpack idx).1 (flatUnpack idx).2

/-- Injectivity of `flatPack` on dependent pairs `⟨b, j⟩`. -/
theorem flatPack_eq_iff {k : ℕ} {subNum : Fin k → ℕ}
    {b₁ b₂ : Fin k} {j₁ : Fin (subNum b₁)} {j₂ : Fin (subNum b₂)}
    (heq : flatPack b₁ j₁ = flatPack b₂ j₂) :
    (⟨b₁, j₁⟩ : Σ b : Fin k, Fin (subNum b)) = ⟨b₂, j₂⟩ := by
  have h1 := flatUnpack_flatPack b₁ j₁
  have h2 := flatUnpack_flatPack b₂ j₂
  rw [← h1, ← h2, heq]

/-- Local state of a composed deterministic algorithm `composeDetAlgoWithImpl`: either at an
outer state of `A` or executing inside `Sub b`. -/
inductive CompDetAlgoState {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Input Output : Type}
    (A : DetAlgo n midNum midObj Input Output) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b)) where
  | outer (s : A.State)
  | inner (s : A.State) (b : Fin midNum) (sub : (Sub b).State)

/-- Execute `Sub b`'s object step inside `composeDetAlgoWithImpl` after unpacking a flattened index. -/
def compDetStepObjSigma {n midNum : ℕ} {midObj : Fin midNum → ObjSpec}
    {Input Output : Type} (A : DetAlgo n midNum midObj Input Output)
    (subNum : Fin midNum → ℕ) (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (p : Fin n) (s : A.State) (b : Fin midNum) (sub : (Sub b).State)
    (u : Σ b' : Fin midNum, Fin (subNum b')) (r : (subBase u.1 u.2).Resp) :
    CompDetAlgoState A subNum subBase Sub :=
  match u with
  | ⟨b', j⟩ =>
    if h : b' = b then by
      subst h
      let sub' := (Sub b').stepObj p sub j r
      exact match (Sub b').result sub' with
        | none => .inner s b' sub'
        | some res => .outer (A.stepObj p s b' res)
    else
      .inner s b sub

/-- Specialization of `compDetStepObjSigma` at a packed index `flatPack b j`. -/
theorem compDetStepObjSigma_pack {n midNum : ℕ} {midObj : Fin midNum → ObjSpec}
    {Input Output : Type} (A : DetAlgo n midNum midObj Input Output)
    (subNum : Fin midNum → ℕ) (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b))
    (p : Fin n) (s : A.State) (b : Fin midNum) (sub : (Sub b).State)
    (j : Fin (subNum b)) (bresp : (subBase b j).Resp) :
    compDetStepObjSigma A subNum subBase Sub p s b sub (flatUnpack (flatPack b j))
      (cast (congrArg ObjSpec.Resp (flatBaseObj_pack b j).symm) bresp) =
    let sub' := (Sub b).stepObj p sub j bresp
    match (Sub b).result sub' with
    | none => .inner s b sub'
    | some res => .outer (A.stepObj p s b res) := by
  have hu := flatUnpack_flatPack b j
  have hcast : ∀ (u : Σ b' : Fin midNum, Fin (subNum b')) (he : u = ⟨b, j⟩)
      (r : (subBase u.1 u.2).Resp)
      (hr : r = cast (congrArg (fun x : Σ b', Fin (subNum b') =>
        (subBase x.1 x.2).Resp) he.symm) bresp),
      compDetStepObjSigma A subNum subBase Sub p s b sub u r =
        let sub' := (Sub b).stepObj p sub j bresp
        match (Sub b).result sub' with
        | none => .inner s b sub'
        | some res => .outer (A.stepObj p s b res) := by
    intro u he r hr
    subst he; subst hr
    simp [compDetStepObjSigma]
  exact hcast (flatUnpack (flatPack b j)) hu _ rfl

/-- Compose a deterministic algorithm `A` over `midObj` with implementations `Sub b` for each
intermediate object `b : Fin midNum`. -/
def composeDetAlgoWithImpl {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Input Output : Type}
    (A : DetAlgo n midNum midObj Input Output) (subNum : Fin midNum → ℕ)
    (subBase : (b : Fin midNum) → Fin (subNum b) → ObjSpec)
    (Sub : ∀ b : Fin midNum, ObjImpl n (subNum b) (subBase b) (midObj b)) :
    DetAlgo n (flatSum subNum) (flatBaseObj subNum subBase) Input Output where
  State := CompDetAlgoState A subNum subBase Sub
  initState := fun p inp => .outer (A.initState p inp)
  decided := fun st => match st with | .outer s => A.decided s | .inner _ _ _ => none
  nextAct := fun p st => match st with
    | .outer _ => none
    | .inner _ b sub =>
      match (Sub b).nextAct p sub with
      | none => none
      | some ⟨j, sop⟩ =>
        some ⟨flatPack b j, cast (congrArg ObjSpec.Op (flatBaseObj_pack b j).symm) sop⟩
  stepLocal := fun p st => match st with
    | .outer s =>
      match A.decided s with
      | some _ => .outer s
      | none =>
        match A.nextAct p s with
        | none => .outer (A.stepLocal p s)
        | some ⟨b, mop⟩ => .inner s b ((Sub b).startOp p mop)
    | .inner s b sub =>
      let sub' := (Sub b).stepLocal p sub
      match (Sub b).result sub' with
      | none => .inner s b sub'
      | some res => .outer (A.stepObj p s b res)
  stepObj := fun p st idx bresp => match st with
    | .outer s => .outer s
    | .inner s b sub =>
      compDetStepObjSigma A subNum subBase Sub p s b sub (flatUnpack idx) bresp
  stepLocal_decided_mono := fun p st v hdec => by
    cases st with
    | outer s =>
      dsimp only at hdec ⊢
      cases hds : A.decided s with
      | none => rw [hds] at hdec; cases hdec
      | some w => simpa [hds] using hdec
    | inner s b sub => dsimp only at hdec; cases hdec
  stepObj_decided_mono := fun p st idx bresp v hdec => by
    cases st with
    | outer s => exact hdec
    | inner s b sub => dsimp only at hdec; cases hdec

/-- Trivial unit sequential specification used to represent deterministic algorithm schedules
as non-returning `ObjImpl` traces. -/
def unitObjSpec : ObjSpec where
  Dom := Unit
  init := ()
  Op := Unit
  Resp := Unit
  spec := fun _ _ => ((), ())

/-- View a deterministic algorithm `A` on fixed input as a non-returning `ObjImpl` over
`unitObjSpec`. -/
def detAlgoAsObjImpl {n midNum : ℕ} {midObj : Fin midNum → ObjSpec} {Input Output : Type}
    (A : DetAlgo n midNum midObj Input Output) (input : Fin n → Input) :
    ObjImpl n midNum midObj unitObjSpec where
  State := A.State
  startOp := fun p _ => A.initState p (input p)
  result := fun _ => none
  nextAct := fun p s => match A.decided s with | some _ => none | none => A.nextAct p s
  stepLocal := fun p s => match A.decided s with | some _ => s | none => A.stepLocal p s
  stepObj := fun p s b r => match A.decided s with | some _ => s | none => A.stepObj p s b r
  startOp_pending := fun _ _ => rfl

end Composition

end PNP.Qadri16AsyncObjectModelCore

