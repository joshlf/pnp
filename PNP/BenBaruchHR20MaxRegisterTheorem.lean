/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import PNP.BenBaruchHR20RecoverableModelCore
import PNP.AspnesHT18AbortableLockCore

/-!
# Auxiliary-State-Free Detectable Max-Register (`Algorithm 3`, BBHR 2020)

Formalizes the auxiliary-state-free, obstruction-free, durably linearizable, and detectable
Max-Register implementation (`Algorithm 3`) over `Val := ℕ` (`maxRegAbsObj`), together with its
non-wait-freedom counterexample (`[BBHR20-P2-4]`), from:
- Ohad Ben-Baruch, Danny Hendler, and Matan Rusanovsky,
  *"Upper and Lower Bounds on the Space Complexity of Detectable Objects"*,
  `arXiv:2002.11378v1` (Feb 2020) / *PODC 2020* (`https://doi.org/10.1145/3382734.3405725`).

## Contents

1. **Algorithm 3 Specification (`alg3MaxReg`, Section 5):**
   - `N` single-writer shared registers (`Fin N → ℕ`), zero private NVM (`Unit`), and zero
     invocation arguments (`Unit`) satisfying `UsesNoAuxState` (`alg3_usesNoAuxState`) and
     `allocateOnUseSpace ≤ N` (`alg3_allocateOnUseSpace_le`).
   - Re-invoking recovery from `.opEntry` (`[BBHR20-E3]`).
2. **Progress & Non-Wait-Freedom (`[BBHR20-P2-4]`):**
   - `alg3_obstructionFree`: every solo crash-free run of `Write-Max` or `Read` terminates.
   - `alg3_not_boundedWaitFree`: for every `B`, `alg3MaxReg 2` fails `BoundedWaitFree` due to
     double-collect starvation under alternating writes `Write-Max (k + 1)`.
3. **Durable Linearizability & Detectability (`alg3_dlin_and_detectable`):**
   - Ghost state (`Alg3Ghost`) tracking the monotonically non-decreasing array history `shAt`,
     double-collect squeeze bounds `c1 ≤ shAt c2Start ≤ c2`, and keyed linearization order.
-/

set_option autoImplicit false

namespace PNP.BenBaruchHR20MaxRegisterTheorem

open PNP.BenBaruchHR20RecoverableModelCore
open PNP.AspnesHT18AbortableLockCore

/-! ## Section 1: Algorithm 3 Definition, Auxiliary-State Absence, and Space Bound -/

section Alg3Def

/-- Volatile per-process local state of `Algorithm 3` (`alg3MaxReg`): cached entry `curP` for
`Write-Max`, previous/current array collects `c1`/`c2`, and snapped maximum `res` for `Read`. -/
structure Alg3Local (N : ℕ) where
  -- Last observed `MR[p]` in `Write-Max`.
  curP : ℕ
  -- Previous double-collect snapshot `a`.
  c1 : Fin N → ℕ
  -- Current double-collect scan `a'`.
  c2 : Fin N → ℕ
  -- Maximum value computed upon successful double collect.
  res : ℕ

/-- Program counter locations for `Algorithm 3` (`alg3MaxReg`). -/
inductive Alg3PC
  | opEntry
  | wWrite
  | wDone
  | rScan (idx : ℕ)
  | rDone
  deriving DecidableEq, Repr

/-- Pure array-maximum fold over all `N` registers `0 .. N - 1`. -/
def foldMax {N : ℕ} (arr : Fin N → ℕ) : ℕ :=
  (List.finRange N).foldl (fun acc k => max acc (arr k)) 0

/-- Normal-mode atomic step function of `Algorithm 3` (`alg3MaxReg`), implementing `Write-Max`
and double-collect `Read` over `N` single-writer shared registers `MR : Fin N → ℕ`. -/
def alg3OpStep (N : ℕ) (p : Fin N) (op : MaxRegOp) (_ : Unit) (pc : Alg3PC)
    (loc : Alg3Local N) : StepAction (Fin N → ℕ) Unit (Alg3Local N) Alg3PC MaxRegResp :=
  match op, pc with
  | .writeMax _, .opEntry =>
      .shared fun sh l => (sh, { l with curP := sh p }, .wWrite)
  | .writeMax v, .wWrite =>
      if loc.curP < v then
        .shared fun sh l => (Function.update sh p v, l, .wDone)
      else
        .localStep fun l => (l, .wDone)
  | .writeMax _, .wDone => .ret fun _ => .ack
  | .read, .opEntry =>
      .localStep fun l => ({ l with c1 := fun _ => 0, c2 := fun _ => 0 }, .rScan 0)
  | .read, .rScan idx =>
      if h : idx < N then
        .shared fun sh l => (sh, { l with c2 := Function.update l.c2 ⟨idx, h⟩ (sh ⟨idx, h⟩) },
          .rScan (idx + 1))
      else
        .localStep fun l =>
          if (List.finRange N).all (fun k => l.c1 k == l.c2 k) then
            ({ l with res := foldMax l.c2 }, .rDone)
          else
            ({ l with c1 := l.c2, c2 := fun _ => 0 }, .rScan 0)
  | .read, .rDone => .ret fun l => .readVal l.res
  | _, _ => .ret fun _ => .ack

/-- Recovery-mode step function of `Algorithm 3`: re-invokes the same operation code from
`.opEntry` without private NVM or recovery-specific auxiliary state (`[BBHR20-E3]`). -/
def alg3RecStep (N : ℕ) (p : Fin N) (op : MaxRegOp) (arg : Unit) (pc : Alg3PC)
    (loc : Alg3Local N) :
    StepAction (Fin N → ℕ) Unit (Alg3Local N) Alg3PC (RecOutcome MaxRegResp) :=
  match alg3OpStep N p op arg pc loc with
  | .shared fn => .shared fn
  | .priv fn => .priv fn
  | .localStep fn => .localStep fn
  | .ret res => .ret fun l => .ok (res l)

/-- **`Algorithm 3` (Ben-Baruch, Hendler, Rusanovsky 2020 — Detectable Max-Register):**
Auxiliary-state-free (`UsesNoAuxState`), obstruction-free (`ObstructionFree`), durably linearizable
and detectable (`DLinAndDetectable`) implementation of `maxRegAbsObj` (`Val := ℕ`,
`[BBHR20-E3]`). -/
def alg3MaxReg (N : ℕ) : RecImpl N maxRegAbsObj where
  Shared := Fin N → ℕ
  PrivNVM := Unit
  Local := Alg3Local N
  PC := Alg3PC
  Arg := Unit
  initShared := fun _ => 0
  initPrivNVM := ()
  initLocal := { curP := 0, c1 := fun _ => 0, c2 := fun _ => 0, res := 0 }
  opInitPC := .opEntry
  recInitPC := .opEntry
  onInvokeShared := fun _ _ _ sh => sh
  onInvokePriv := fun _ _ _ pv => pv
  opStep := alg3OpStep N
  recStep := alg3RecStep N

/-- Exact shared-register count of `alg3MaxReg N`: `N` single-writer shared registers. -/
theorem fintype_card_alg3Obj (N : ℕ) : Fintype.card (Fin N) = N :=
  Fintype.card_fin N

/-- Static shared-step classification mapping each shared step of `alg3MaxReg N` to its target
register `Fin N`. -/
def alg3ClassifyShared (N : ℕ) (p : Fin N) (op : MaxRegOp) (_ : Unit) (_ : Bool)
    (pc : Alg3PC) (_ : Alg3Local N) : Option (Fin N × OpKind) :=
  match op, pc with
  | .writeMax _, .opEntry => some (p, .read)
  | .writeMax _, .wWrite => some (p, .update)
  | .read, .rScan idx => if h : idx < N then some (⟨idx, h⟩, .read) else none
  | _, _ => none

/-- Every shared-step trace of `alg3MaxReg N` touches at most `N` distinct shared objects (`Fin N`),
bounding allocate-on-use object count (`[AspnesHT18]`). -/
theorem alg3_allocateOnUseSpace_le (N : ℕ) (st : ExecState (alg3MaxReg N))
    (s : List (SchedEvent N MaxRegOp Unit)) :
    allocateOnUseSpace (execSharedSteps (alg3MaxReg N) (alg3ClassifyShared N) st s) ≤ N := by
  simpa [fintype_card_alg3Obj N] using
    allocateOnUseSpace_execSharedSteps_le _ (alg3ClassifyShared N) st s

/-- `alg3MaxReg N` uses zero external auxiliary state (`UsesNoAuxState`, `[BBHR20-E3]`). -/
theorem alg3_usesNoAuxState (N : ℕ) : UsesNoAuxState (alg3MaxReg N) :=
  ⟨⟨fun _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩, ⟨()⟩, (inferInstance : Subsingleton Unit)⟩

end Alg3Def

/-! ## Section 2: Obstruction-Freedom of `Algorithm 3` -/

section Alg3Progress

private def alg3MkStatus (isRec : Bool) (op : MaxRegOp) (id : ℕ) (pc : Alg3PC) :
    ProcStatus MaxRegOp Unit Alg3PC :=
  if isRec then .recovering op () id pc else .running op () id pc

private theorem alg3_step_common_nonret {N : ℕ} (st : ExecState (alg3MaxReg N)) (p : Fin N)
    (isRec : Bool) (op : MaxRegOp) (opId : ℕ) (pc : Alg3PC)
    (hst : st.cfg.status p = alg3MkStatus isRec op opId pc) :
    execEvent (alg3MaxReg N) st (.step p) =
      some (match alg3OpStep N p op () pc (st.cfg.localVar p) with
        | .shared fn =>
            let (sh', loc', pc') := fn st.cfg.shared (st.cfg.localVar p)
            { cfg := {
                shared := sh', priv := st.cfg.priv,
                localVar := Function.update st.cfg.localVar p loc',
                status := Function.update st.cfg.status p (alg3MkStatus isRec op opId pc') },
              hist := st.hist, time := st.time + 1 }
        | .priv fn =>
            let (pv', loc', pc') := fn (st.cfg.priv p) (st.cfg.localVar p)
            { cfg := {
                shared := st.cfg.shared, priv := Function.update st.cfg.priv p pv',
                localVar := Function.update st.cfg.localVar p loc',
                status := Function.update st.cfg.status p (alg3MkStatus isRec op opId pc') },
              hist := st.hist, time := st.time + 1 }
        | .localStep fn =>
            let (loc', pc') := fn (st.cfg.localVar p)
            { cfg := {
                shared := st.cfg.shared, priv := st.cfg.priv,
                localVar := Function.update st.cfg.localVar p loc',
                status := Function.update st.cfg.status p (alg3MkStatus isRec op opId pc') },
              hist := st.hist, time := st.time + 1 }
        | .ret res =>
            let out : RecOutcome MaxRegResp := .ok (res (st.cfg.localVar p))
            let hist' := match st.hist[opId]? with
              | some e => st.hist.set opId
                  { e with outcome := some out, endTime := some (st.time + 1) }
              | none => st.hist
            { cfg := {
                shared := st.cfg.shared, priv := st.cfg.priv, localVar := st.cfg.localVar,
                status := Function.update st.cfg.status p .idle },
              hist := hist', time := st.time + 1 }) := by
  cases isRec
  · simp only [alg3MkStatus, Bool.false_eq_true, ↓reduceIte] at hst ⊢
    simp only [execEvent, hst, alg3MaxReg]
    cases alg3OpStep N p op () pc (st.cfg.localVar p)
    · rfl
    · rfl
    · rfl
    · simp only [applyStepAction]; cases st.hist[opId]? <;> simp [maxRegAbsObj]
  · simp only [alg3MkStatus, ↓reduceIte] at hst ⊢
    simp only [execEvent, hst, alg3MaxReg, alg3RecStep]
    cases alg3OpStep N p op () pc (st.cfg.localVar p)
    · rfl
    · rfl
    · rfl
    · simp only [applyStepAction, _root_.id]; cases st.hist[opId]? <;> simp [maxRegAbsObj]

private theorem alg3_solo_write_done {N : ℕ} {st : ExecState (alg3MaxReg N)} {p : Fin N}
    {isRec : Bool} {v id : ℕ} {pc : Alg3PC}
    (hst : st.cfg.status p = alg3MkStatus isRec (.writeMax v) id pc) :
    ∃ k ≤ 3, ∃ st', runSched (alg3MaxReg N) st (List.replicate k (.step p)) = some st' ∧
      st'.cfg.status p = .idle := by
  cases pc with
  | opEntry =>
      have h1 := alg3_step_common_nonret st p isRec (.writeMax v) id .opEntry hst
      dsimp only [alg3OpStep] at h1
      set st1 : ExecState (alg3MaxReg N) :=
        { cfg := {
          shared := st.cfg.shared, priv := st.cfg.priv,
          localVar := Function.update st.cfg.localVar p
            { st.cfg.localVar p with curP := st.cfg.shared p },
          status := Function.update st.cfg.status p
            (alg3MkStatus isRec (.writeMax v) id .wWrite) },
          hist := st.hist, time := st.time + 1 }
      have hs1 : st1.cfg.status p = alg3MkStatus isRec (.writeMax v) id .wWrite := by
        dsimp only [st1, alg3MaxReg]; erw [Function.update_self]
      have h2 := alg3_step_common_nonret st1 p isRec (.writeMax v) id .wWrite hs1
      dsimp only [alg3OpStep] at h2
      by_cases hlt : (st1.cfg.localVar p).curP < v
      · simp only [hlt, ↓reduceIte] at h2
        set st2 : ExecState (alg3MaxReg N) :=
          { cfg := {
            shared := Function.update st1.cfg.shared p v, priv := st1.cfg.priv,
            localVar := Function.update st1.cfg.localVar p (st1.cfg.localVar p),
            status := Function.update st1.cfg.status p
              (alg3MkStatus isRec (.writeMax v) id .wDone) },
            hist := st1.hist, time := st1.time + 1 }
        have hs2 : st2.cfg.status p = alg3MkStatus isRec (.writeMax v) id .wDone := by
          dsimp only [st2, alg3MaxReg]; erw [Function.update_self]
        have h3 := alg3_step_common_nonret st2 p isRec (.writeMax v) id .wDone hs2
        dsimp only [alg3OpStep] at h3
        refine ⟨3, le_rfl, ?_⟩
        simp only [List.replicate_succ, List.replicate_zero, runSched, h1, h2, h3]
        exact ⟨_, rfl, by dsimp only [alg3MaxReg]; erw [Function.update_self]⟩
      · simp only [hlt, ↓reduceIte] at h2
        set st2 : ExecState (alg3MaxReg N) :=
          { cfg := {
            shared := st1.cfg.shared, priv := st1.cfg.priv,
            localVar := Function.update st1.cfg.localVar p (st1.cfg.localVar p),
            status := Function.update st1.cfg.status p
              (alg3MkStatus isRec (.writeMax v) id .wDone) },
            hist := st1.hist, time := st1.time + 1 }
        have hs2 : st2.cfg.status p = alg3MkStatus isRec (.writeMax v) id .wDone := by
          dsimp only [st2, alg3MaxReg]; erw [Function.update_self]
        have h3 := alg3_step_common_nonret st2 p isRec (.writeMax v) id .wDone hs2
        dsimp only [alg3OpStep] at h3
        refine ⟨3, le_rfl, ?_⟩
        simp only [List.replicate_succ, List.replicate_zero, runSched, h1, h2, h3]
        exact ⟨_, rfl, by dsimp only [alg3MaxReg]; erw [Function.update_self]⟩
  | wWrite =>
      have h1 := alg3_step_common_nonret st p isRec (.writeMax v) id .wWrite hst
      dsimp only [alg3OpStep] at h1
      by_cases hlt : (st.cfg.localVar p).curP < v
      · simp only [hlt, ↓reduceIte] at h1
        set st1 : ExecState (alg3MaxReg N) :=
          { cfg := {
            shared := Function.update st.cfg.shared p v, priv := st.cfg.priv,
            localVar := Function.update st.cfg.localVar p (st.cfg.localVar p),
            status := Function.update st.cfg.status p
              (alg3MkStatus isRec (.writeMax v) id .wDone) },
            hist := st.hist, time := st.time + 1 }
        have hs1 : st1.cfg.status p = alg3MkStatus isRec (.writeMax v) id .wDone := by
          dsimp only [st1, alg3MaxReg]; erw [Function.update_self]
        have h2 := alg3_step_common_nonret st1 p isRec (.writeMax v) id .wDone hs1
        dsimp only [alg3OpStep] at h2
        refine ⟨2, by omega, ?_⟩
        simp only [List.replicate_succ, List.replicate_zero, runSched, h1, h2]
        exact ⟨_, rfl, by dsimp only [alg3MaxReg]; erw [Function.update_self]⟩
      · simp only [hlt, ↓reduceIte] at h1
        set st1 : ExecState (alg3MaxReg N) :=
          { cfg := {
            shared := st.cfg.shared, priv := st.cfg.priv,
            localVar := Function.update st.cfg.localVar p (st.cfg.localVar p),
            status := Function.update st.cfg.status p
              (alg3MkStatus isRec (.writeMax v) id .wDone) },
            hist := st.hist, time := st.time + 1 }
        have hs1 : st1.cfg.status p = alg3MkStatus isRec (.writeMax v) id .wDone := by
          dsimp only [st1, alg3MaxReg]; erw [Function.update_self]
        have h2 := alg3_step_common_nonret st1 p isRec (.writeMax v) id .wDone hs1
        dsimp only [alg3OpStep] at h2
        refine ⟨2, by omega, ?_⟩
        simp only [List.replicate_succ, List.replicate_zero, runSched, h1, h2]
        exact ⟨_, rfl, by dsimp only [alg3MaxReg]; erw [Function.update_self]⟩
  | wDone | rScan _ | rDone =>
      have h1 := alg3_step_common_nonret st p isRec (.writeMax v) id _ hst
      dsimp only [alg3OpStep] at h1
      refine ⟨1, by omega, ?_⟩
      simp only [List.replicate_succ, List.replicate_zero, runSched, h1]
      exact ⟨_, rfl, by dsimp only [alg3MaxReg]; erw [Function.update_self]⟩

private theorem alg3_solo_rScan_to_N {N : ℕ} (p : Fin N) (isRec : Bool) (id : ℕ) :
    ∀ (d idx : ℕ) (st : ExecState (alg3MaxReg N)),
      idx + d = N →
      st.cfg.status p = alg3MkStatus isRec .read id (.rScan idx) →
      ∃ st', runSched (alg3MaxReg N) st (List.replicate d (.step p)) = some st' ∧
        st'.cfg.shared = st.cfg.shared ∧
        st'.cfg.status p = alg3MkStatus isRec .read id (.rScan N) ∧
        (st'.cfg.localVar p).c1 = (st.cfg.localVar p).c1 ∧
        (∀ k : Fin N, idx ≤ k.val → (st'.cfg.localVar p).c2 k = st.cfg.shared k) ∧
        (∀ k : Fin N, k.val < idx → (st'.cfg.localVar p).c2 k = (st.cfg.localVar p).c2 k) := by
  intro d
  induction d with
  | zero =>
      intro idx st hsum hst
      have hidx : idx = N := by omega
      subst hidx
      exact ⟨st, rfl, rfl, hst, rfl, fun k hk => False.elim (by omega), fun _ _ => rfl⟩
  | succ d ih =>
      intro idx st hsum hst
      have hlt : idx < N := by omega
      have h1 := alg3_step_common_nonret st p isRec .read id (.rScan idx) hst
      simp only [alg3OpStep, hlt, ↓reduceDIte] at h1
      set loc1 : Alg3Local N :=
        { st.cfg.localVar p with
          c2 := Function.update (st.cfg.localVar p).c2 ⟨idx, hlt⟩ (st.cfg.shared ⟨idx, hlt⟩) }
      set st1 : ExecState (alg3MaxReg N) :=
        { cfg := {
            shared := st.cfg.shared, priv := st.cfg.priv,
            localVar := Function.update st.cfg.localVar p loc1,
            status := Function.update st.cfg.status p
              (alg3MkStatus isRec .read id (.rScan (idx + 1))) },
          hist := st.hist, time := st.time + 1 }
      have hs1 : st1.cfg.status p = alg3MkStatus isRec .read id (.rScan (idx + 1)) := by
        dsimp only [st1, alg3MaxReg]; erw [Function.update_self]
      rcases ih (idx + 1) st1 (by omega) hs1 with ⟨st', hrun, hsh, hst', hc1, hc2_ge, hc2_lt⟩
      refine ⟨st', ?_, hsh, hst', ?_, ?_, ?_⟩
      · simp only [List.replicate_succ, runSched, h1]; exact hrun
      · rw [hc1]; dsimp only [st1, alg3MaxReg]; erw [Function.update_self]
      · intro k hk
        by_cases hkeq : k.val = idx
        · have hkf : k = ⟨idx, hlt⟩ := Fin.ext hkeq
          have h1' := hc2_lt k (by omega)
          rw [h1']; dsimp only [st1, alg3MaxReg]; erw [Function.update_self]; simp [loc1, hkf]
        · exact hc2_ge k (by omega)
      · intro k hk
        rw [hc2_lt k (by omega)]
        have hne : k ≠ ⟨idx, hlt⟩ := fun h => by rw [h] at hk; simp at hk
        dsimp only [st1, alg3MaxReg]; erw [Function.update_self]; simp [loc1, Function.update_of_ne hne]

private theorem alg3_solo_from_rScan0_eq {N : ℕ} {st : ExecState (alg3MaxReg N)} {p : Fin N}
    {isRec : Bool} {id : ℕ} (hst : st.cfg.status p = alg3MkStatus isRec .read id (.rScan 0))
    (hc1 : (st.cfg.localVar p).c1 = st.cfg.shared) :
    ∃ k st', runSched (alg3MaxReg N) st (List.replicate k (.step p)) = some st' ∧
      st'.cfg.status p = .idle := by
  rcases alg3_solo_rScan_to_N p isRec id N 0 st (by simp) hst with
    ⟨stN, hrunN, hshN, hsN, hc1N, hc2N, _⟩
  have h1 := alg3_step_common_nonret stN p isRec .read id (.rScan N) hsN
  have hnot : ¬ N < N := Nat.lt_irrefl N
  have hall : (List.finRange N).all
      (fun k => (stN.cfg.localVar p).c1 k == (stN.cfg.localVar p).c2 k) = true := by
    rw [List.all_eq_true]
    intro k _
    rw [beq_iff_eq, hc1N, hc1, hc2N k (Nat.zero_le _)]
  simp only [alg3OpStep, hnot, ↓reduceDIte, hall, ↓reduceIte] at h1
  set stDone : ExecState (alg3MaxReg N) :=
    { cfg := {
        shared := stN.cfg.shared, priv := stN.cfg.priv,
        localVar := Function.update stN.cfg.localVar p
          { stN.cfg.localVar p with res := foldMax (stN.cfg.localVar p).c2 },
        status := Function.update stN.cfg.status p (alg3MkStatus isRec .read id .rDone) },
      hist := stN.hist, time := stN.time + 1 }
  have hsD : stDone.cfg.status p = alg3MkStatus isRec .read id .rDone := by
    dsimp only [stDone, alg3MaxReg]; erw [Function.update_self]
  have h2 := alg3_step_common_nonret stDone p isRec .read id .rDone hsD
  dsimp only [alg3OpStep] at h2
  refine ⟨N + 2, ?_⟩
  have hadd : List.replicate (N + 2) (SchedEvent.step p : SchedEvent N maxRegAbsObj.Op (alg3MaxReg N).Arg) =
      List.replicate N (.step p) ++ [.step p, .step p] := by
    rw [List.replicate_add]
    simp [List.replicate_succ]
  simp only [hadd, runSched_append, hrunN, runSched, h1, h2]
  exact ⟨_, rfl, by dsimp only [alg3MaxReg]; erw [Function.update_self]⟩

private theorem alg3_solo_from_rScan_ge {N : ℕ} {st : ExecState (alg3MaxReg N)} {p : Fin N}
    {isRec : Bool} {id idx : ℕ} (hge : N ≤ idx)
    (hst : st.cfg.status p = alg3MkStatus isRec .read id (.rScan idx))
    (hc2 : (st.cfg.localVar p).c2 = st.cfg.shared) :
    ∃ k st', runSched (alg3MaxReg N) st (List.replicate k (.step p)) = some st' ∧
      st'.cfg.status p = .idle := by
  have h1 := alg3_step_common_nonret st p isRec .read id (.rScan idx) hst
  have hnot : ¬ idx < N := by omega
  simp only [alg3OpStep, hnot, ↓reduceDIte] at h1
  by_cases hall : (List.finRange N).all
      (fun k => (st.cfg.localVar p).c1 k == (st.cfg.localVar p).c2 k) = true
  · simp only [hall, ↓reduceIte] at h1
    set stD : ExecState (alg3MaxReg N) :=
      { cfg := {
          shared := st.cfg.shared, priv := st.cfg.priv,
          localVar := Function.update st.cfg.localVar p
            { st.cfg.localVar p with res := foldMax (st.cfg.localVar p).c2 },
          status := Function.update st.cfg.status p (alg3MkStatus isRec .read id .rDone) },
        hist := st.hist, time := st.time + 1 }
    have hsD : stD.cfg.status p = alg3MkStatus isRec .read id .rDone := by
      dsimp only [stD, alg3MaxReg]; erw [Function.update_self]
    have h2 := alg3_step_common_nonret stD p isRec .read id .rDone hsD
    dsimp only [alg3OpStep] at h2
    refine ⟨2, ?_⟩
    simp only [List.replicate_succ, List.replicate_zero, runSched, h1, h2]
    exact ⟨_, rfl, by dsimp only [alg3MaxReg]; erw [Function.update_self]⟩
  · have hallf : (List.finRange N).all
        (fun k => (st.cfg.localVar p).c1 k == (st.cfg.localVar p).c2 k) = false :=
      Bool.eq_false_iff.2 hall
    simp only [hallf, Bool.false_eq_true, ↓reduceIte] at h1
    set st0 : ExecState (alg3MaxReg N) :=
      { cfg := {
          shared := st.cfg.shared, priv := st.cfg.priv,
          localVar := Function.update st.cfg.localVar p
            { st.cfg.localVar p with c1 := (st.cfg.localVar p).c2, c2 := fun _ => 0 },
          status := Function.update st.cfg.status p (alg3MkStatus isRec .read id (.rScan 0)) },
        hist := st.hist, time := st.time + 1 }
    have hs0 : st0.cfg.status p = alg3MkStatus isRec .read id (.rScan 0) := by
      dsimp only [st0, alg3MaxReg]; erw [Function.update_self]
    have hc1_0 : (st0.cfg.localVar p).c1 = st0.cfg.shared := by
      dsimp only [st0, alg3MaxReg]; erw [Function.update_self]; exact hc2
    rcases alg3_solo_from_rScan0_eq hs0 hc1_0 with ⟨k, st', hrun', hidle'⟩
    refine ⟨k + 1, st', ?_, hidle'⟩
    simp only [List.replicate_succ, runSched, h1]
    exact hrun'

private theorem alg3_solo_read_any_rScan {N : ℕ} {st : ExecState (alg3MaxReg N)} {p : Fin N}
    {isRec : Bool} {id idx : ℕ}
    (hst : st.cfg.status p = alg3MkStatus isRec .read id (.rScan idx)) :
    ∃ k st', runSched (alg3MaxReg N) st (List.replicate k (.step p)) = some st' ∧
      st'.cfg.status p = .idle := by
  by_cases hlt : idx < N
  · rcases alg3_solo_rScan_to_N p isRec id (N - idx) idx st (by omega) hst with
      ⟨stN, hrunN, _, hsN, _, _, _⟩
    have h1 := alg3_step_common_nonret stN p isRec .read id (.rScan N) hsN
    have hnot : ¬ N < N := Nat.lt_irrefl N
    simp only [alg3OpStep, hnot, ↓reduceDIte] at h1
    by_cases hall : (List.finRange N).all
        (fun k => (stN.cfg.localVar p).c1 k == (stN.cfg.localVar p).c2 k) = true
    · simp only [hall, ↓reduceIte] at h1
      set stD : ExecState (alg3MaxReg N) :=
        { cfg := {
            shared := stN.cfg.shared, priv := stN.cfg.priv,
            localVar := Function.update stN.cfg.localVar p
              { stN.cfg.localVar p with res := foldMax (stN.cfg.localVar p).c2 },
            status := Function.update stN.cfg.status p (alg3MkStatus isRec .read id .rDone) },
          hist := stN.hist, time := stN.time + 1 }
      have hsD : stD.cfg.status p = alg3MkStatus isRec .read id .rDone := by
        dsimp only [stD, alg3MaxReg]; erw [Function.update_self]
      have h2 := alg3_step_common_nonret stD p isRec .read id .rDone hsD
      dsimp only [alg3OpStep] at h2
      refine ⟨(N - idx) + 2, ?_⟩
      have hadd : List.replicate ((N - idx) + 2) (SchedEvent.step p : SchedEvent N maxRegAbsObj.Op (alg3MaxReg N).Arg) =
          List.replicate (N - idx) (.step p) ++ [.step p, .step p] := by
        rw [List.replicate_add]; simp [List.replicate_succ]
      simp only [hadd, runSched_append, hrunN, runSched, h1, h2]
      exact ⟨_, rfl, by dsimp only [alg3MaxReg]; erw [Function.update_self]⟩
    · have hallf : (List.finRange N).all
          (fun k => (stN.cfg.localVar p).c1 k == (stN.cfg.localVar p).c2 k) = false :=
        Bool.eq_false_iff.2 hall
      simp only [hallf, Bool.false_eq_true, ↓reduceIte] at h1
      set st0 : ExecState (alg3MaxReg N) :=
        { cfg := {
            shared := stN.cfg.shared, priv := stN.cfg.priv,
            localVar := Function.update stN.cfg.localVar p
              { stN.cfg.localVar p with c1 := (stN.cfg.localVar p).c2, c2 := fun _ => 0 },
            status := Function.update stN.cfg.status p (alg3MkStatus isRec .read id (.rScan 0)) },
          hist := stN.hist, time := stN.time + 1 }
      have hs0 : st0.cfg.status p = alg3MkStatus isRec .read id (.rScan 0) := by
        dsimp only [st0, alg3MaxReg]; erw [Function.update_self]
      rcases alg3_solo_rScan_to_N p isRec id N 0 st0 (by simp) hs0 with
        ⟨stN2, hrunN2, hshN2, hsN2, _, hc2N2, _⟩
      have hc2_eq : (stN2.cfg.localVar p).c2 = stN2.cfg.shared := by
        funext k; rw [hc2N2 k (Nat.zero_le _), hshN2]
      rcases alg3_solo_from_rScan_ge (le_rfl : N ≤ N) hsN2 hc2_eq with ⟨k2, st', hrun2, hidle2⟩
      refine ⟨(N - idx) + 1 + N + k2, st', ?_, hidle2⟩
      have hadd1 : List.replicate ((N - idx) + 1 + N + k2)
          (SchedEvent.step p : SchedEvent N maxRegAbsObj.Op (alg3MaxReg N).Arg) =
          (List.replicate (N - idx) (.step p) ++ [.step p]) ++
            (List.replicate N (.step p) ++ List.replicate k2 (.step p)) := by
        rw [List.replicate_add, List.replicate_add, List.replicate_add]
        simp [List.replicate_succ, List.append_assoc]
      rw [hadd1, runSched_append, runSched_append, hrunN]
      simp only [runSched, h1, hrunN2, runSched_append, hrun2]
  · have hge : N ≤ idx := by omega
    have h1 := alg3_step_common_nonret st p isRec .read id (.rScan idx) hst
    have hnot : ¬ idx < N := by omega
    simp only [alg3OpStep, hnot, ↓reduceDIte] at h1
    by_cases hall : (List.finRange N).all
        (fun k => (st.cfg.localVar p).c1 k == (st.cfg.localVar p).c2 k) = true
    · simp only [hall, ↓reduceIte] at h1
      set stD : ExecState (alg3MaxReg N) :=
        { cfg := {
            shared := st.cfg.shared, priv := st.cfg.priv,
            localVar := Function.update st.cfg.localVar p
              { st.cfg.localVar p with res := foldMax (st.cfg.localVar p).c2 },
            status := Function.update st.cfg.status p (alg3MkStatus isRec .read id .rDone) },
          hist := st.hist, time := st.time + 1 }
      have hsD : stD.cfg.status p = alg3MkStatus isRec .read id .rDone := by
        dsimp only [stD, alg3MaxReg]; erw [Function.update_self]
      have h2 := alg3_step_common_nonret stD p isRec .read id .rDone hsD
      dsimp only [alg3OpStep] at h2
      refine ⟨2, ?_⟩
      simp only [List.replicate_succ, List.replicate_zero, runSched, h1, h2]
      exact ⟨_, rfl, by dsimp only [alg3MaxReg]; erw [Function.update_self]⟩
    · have hallf : (List.finRange N).all
          (fun k => (st.cfg.localVar p).c1 k == (st.cfg.localVar p).c2 k) = false :=
        Bool.eq_false_iff.2 hall
      simp only [hallf, Bool.false_eq_true, ↓reduceIte] at h1
      set st0 : ExecState (alg3MaxReg N) :=
        { cfg := {
            shared := st.cfg.shared, priv := st.cfg.priv,
            localVar := Function.update st.cfg.localVar p
              { st.cfg.localVar p with c1 := (st.cfg.localVar p).c2, c2 := fun _ => 0 },
            status := Function.update st.cfg.status p (alg3MkStatus isRec .read id (.rScan 0)) },
          hist := st.hist, time := st.time + 1 }
      have hs0 : st0.cfg.status p = alg3MkStatus isRec .read id (.rScan 0) := by
        dsimp only [st0, alg3MaxReg]; erw [Function.update_self]
      rcases alg3_solo_rScan_to_N p isRec id N 0 st0 (by simp) hs0 with
        ⟨stN2, hrunN2, hshN2, hsN2, _, hc2N2, _⟩
      have hc2_eq : (stN2.cfg.localVar p).c2 = stN2.cfg.shared := by
        funext k; rw [hc2N2 k (Nat.zero_le _), hshN2]
      rcases alg3_solo_from_rScan_ge (le_rfl : N ≤ N) hsN2 hc2_eq with ⟨k2, st', hrun2, hidle2⟩
      refine ⟨1 + N + k2, st', ?_, hidle2⟩
      have hadd1 : List.replicate (1 + N + k2) (SchedEvent.step p : SchedEvent N maxRegAbsObj.Op (alg3MaxReg N).Arg) =
          .step p :: (List.replicate N (.step p) ++ List.replicate k2 (.step p)) := by
        rw [List.replicate_add, List.replicate_add]
        simp [List.replicate_succ]
      rw [hadd1]
      simp only [runSched, h1, runSched_append, hrunN2, hrun2]

private theorem alg3_solo_active_done {N : ℕ} {st : ExecState (alg3MaxReg N)} {p : Fin N}
    {isRec : Bool} {op : MaxRegOp} {id : ℕ} {pc : Alg3PC}
    (hst : st.cfg.status p = alg3MkStatus isRec op id pc) :
    ∃ k st', runSched (alg3MaxReg N) st (List.replicate k (.step p)) = some st' ∧
      st'.cfg.status p = .idle := by
  cases op with
  | writeMax v =>
      rcases alg3_solo_write_done hst with ⟨k, _, st', hrun, hidle⟩
      exact ⟨k, st', hrun, hidle⟩
  | read =>
      cases pc with
      | opEntry =>
          have h1 := alg3_step_common_nonret st p isRec .read id .opEntry hst
          dsimp only [alg3OpStep] at h1
          set st0 : ExecState (alg3MaxReg N) :=
            { cfg := {
                shared := st.cfg.shared, priv := st.cfg.priv,
                localVar := Function.update st.cfg.localVar p
                  { st.cfg.localVar p with c1 := fun _ => 0, c2 := fun _ => 0 },
                status := Function.update st.cfg.status p
                  (alg3MkStatus isRec .read id (.rScan 0)) },
              hist := st.hist, time := st.time + 1 }
          have hs0 : st0.cfg.status p = alg3MkStatus isRec .read id (.rScan 0) := by
            dsimp only [st0, alg3MaxReg]; erw [Function.update_self]
          rcases alg3_solo_read_any_rScan hs0 with ⟨k, st', hrun, hidle⟩
          refine ⟨k + 1, st', ?_, hidle⟩
          simp only [List.replicate_succ, runSched, h1]; exact hrun
      | rScan idx => exact alg3_solo_read_any_rScan hst
      | rDone | wWrite | wDone =>
          have h1 := alg3_step_common_nonret st p isRec .read id _ hst
          dsimp only [alg3OpStep] at h1
          refine ⟨1, ?_⟩
          simp only [List.replicate_succ, List.replicate_zero, runSched, h1]
          exact ⟨_, rfl, by dsimp only [alg3MaxReg]; erw [Function.update_self]⟩

/-- `alg3MaxReg N` is obstruction-free (`ObstructionFree`): every process running solo without
crashes terminates (`[BBHR20-E3]`). -/
theorem alg3_obstructionFree (N : ℕ) : ObstructionFree (alg3MaxReg N) := by
  intro st _ p
  refine ⟨?_, ?_, ?_⟩
  · intro hidle op arg
    cases arg
    have hinv : ∃ st₁, execEvent (alg3MaxReg N) st (.inv p op ()) = some st₁ := by
      simp [execEvent, hidle]
    rcases hinv with ⟨st₁, hinv⟩
    have hs1 : st₁.cfg.status p = alg3MkStatus false op st.hist.length .opEntry := by
      simp only [execEvent, hidle, Option.some.injEq] at hinv
      subst hinv
      dsimp only [alg3MkStatus, alg3MaxReg]; erw [Function.update_self]; rfl
    rcases alg3_solo_active_done hs1 with ⟨k, st₂, hrun, hidle₂⟩
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hk : k = 0 := by omega
      subst hk
      simp [runSched] at hrun
      subst hrun
      simp [alg3MkStatus] at hs1
      rw [hs1] at hidle₂
      cases hidle₂
    refine ⟨k, hk_pos, st₂, ?_, hidle₂⟩
    simp only [runSched, hinv]
    exact hrun
  · intro hact
    rcases hact with ⟨op, arg, id, pc, h | h⟩
    · cases arg; exact alg3_solo_active_done (isRec := false) h
    · cases arg; exact alg3_solo_active_done (isRec := true) h
  · intro hcr
    rcases hcr with ⟨op, arg, id, hcr⟩
    cases arg
    have hrec : ∃ st₁, execEvent (alg3MaxReg N) st (.recover p) = some st₁ := by
      simp [execEvent, hcr]
    rcases hrec with ⟨st₁, hrec⟩
    have hs1 : st₁.cfg.status p = alg3MkStatus true op id .opEntry := by
      simp only [execEvent, hcr, Option.some.injEq] at hrec
      subst hrec
      dsimp only [alg3MkStatus, alg3MaxReg]; erw [Function.update_self]; rfl
    rcases alg3_solo_active_done hs1 with ⟨k, st₂, hrun, hidle₂⟩
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have hk : k = 0 := by omega
      subst hk
      simp [runSched] at hrun
      subst hrun
      simp [alg3MkStatus] at hs1
      rw [hs1] at hidle₂
      cases hidle₂
    refine ⟨k, hk_pos, st₂, ?_, hidle₂⟩
    simp only [runSched, hrec]
    exact hrun

end Alg3Progress

/-! ## Section 3: Non-Wait-Freedom Starvation Counterexample (`[BBHR20-P2-4]`) -/

section Alg3NonWaitFree

private def alg3StarveRound (k : ℕ) : List (SchedEvent 2 MaxRegOp Unit) :=
  [.inv 1 (.writeMax (k + 1)) (), .step 1, .step 1, .step 1, .step 0, .step 0, .step 0]

private theorem alg3_rank_run_non0 {N B : ℕ} (W : BoundedWaitFreeWitness (alg3MaxReg N) B)
    (p : Fin N) :
    ∀ (s : List (SchedEvent N MaxRegOp Unit)) (st st' : ExecState (alg3MaxReg N)),
      Reachable (alg3MaxReg N) st →
      (∀ ev ∈ s, ev ≠ .crash ∧ ev.proc? ≠ some p) →
      runSched (alg3MaxReg N) st s = some st' →
      Reachable (alg3MaxReg N) st' ∧ W.rank st' p ≤ W.rank st p := by
  intro s
  induction s with
  | nil =>
      intro st st' hr _ hrun
      simp only [runSched, Option.some.injEq] at hrun; subst hrun
      exact ⟨hr, le_rfl⟩
  | cons ev rest ih =>
      intro st st' hr hcond hrun
      simp only [runSched] at hrun
      cases hev : execEvent (alg3MaxReg N) st ev with
      | none => rw [hev] at hrun; cases hrun
      | some st1 =>
          rw [hev] at hrun
          have hr1 : Reachable (alg3MaxReg N) st1 :=
            hr.extend (s := [ev]) (by dsimp [runSched]; rw [hev])
          have h1 := hcond ev (by simp)
          have hle := W.other_le st hr p ev st1 h1.1 h1.2 hev
          have ⟨hr', hle'⟩ := ih st1 st' hr1 (fun e he => hcond e (by simp [he])) hrun
          exact ⟨hr', le_trans hle' hle⟩

private theorem alg3_starve_step {B : ℕ} (W : BoundedWaitFreeWitness (alg3MaxReg 2) B) :
    ∀ (m : ℕ), ∃ st : ExecState (alg3MaxReg 2), Reachable (alg3MaxReg 2) st ∧
      st.cfg.status 0 = .running .read () 0 (.rScan 0) ∧
      (st.cfg.localVar 0).c1 1 = m ∧
      st.cfg.status 1 = .idle ∧
      st.cfg.shared 1 = m ∧
      W.rank st 0 + m ≤ B := by
  intro m
  induction m with
  | zero =>
      let s0 : List (SchedEvent 2 MaxRegOp Unit) := [.inv 0 .read (), .step 0]
      have h0 : ∃ st0, runSched (alg3MaxReg 2) (initExecState (alg3MaxReg 2)) s0 = some st0 ∧
          st0.cfg.status 0 = .running .read () 0 (.rScan 0) ∧
          (st0.cfg.localVar 0).c1 1 = 0 ∧
          st0.cfg.status 1 = .idle ∧
          st0.cfg.shared 1 = 0 := by
        refine ⟨_, rfl, ?_, ?_, ?_, rfl⟩
        · simp [initExecState, initRecConfig, alg3MaxReg, applyStepAction, alg3OpStep]
        · simp [initExecState, initRecConfig, alg3MaxReg, applyStepAction, alg3OpStep]
        · simp [initExecState, initRecConfig, alg3MaxReg, applyStepAction, alg3OpStep]
      rcases h0 with ⟨st0, hrun0, hs0, hc1, hs1, hsh1⟩
      have hr0 : Reachable (alg3MaxReg 2) st0 := ⟨s0, hrun0⟩
      exact ⟨st0, hr0, hs0, hc1, hs1, hsh1, by simpa using W.rank_le st0 hr0 0⟩
  | succ m ih =>
      rcases ih with ⟨st, hr, hs0, hc1, hs1, hsh1, hrank⟩
      let evW : List (SchedEvent 2 MaxRegOp Unit) :=
        [.inv 1 (.writeMax (m + 1)) (), .step 1, .step 1, .step 1]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      have hw : ∃ stW, runSched (alg3MaxReg 2) st evW = some stW ∧
          stW.cfg.status 0 = .running .read () 0 (.rScan 0) ∧
          (stW.cfg.localVar 0).c1 = (st.cfg.localVar 0).c1 ∧
          stW.cfg.status 1 = .idle ∧
          stW.cfg.shared 0 = st.cfg.shared 0 ∧
          stW.cfg.shared 1 = m + 1 := by
        have hlt : st.cfg.shared 1 < m + 1 := by omega
        simp only [evW, runSched, execEvent, hs1, alg3MaxReg, applyStepAction, alg3OpStep,
          Function.update_self, hlt, ↓reduceIte]
        refine ⟨_, rfl, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp only; erw [Function.update_of_ne h01]; exact hs0
        · dsimp only; repeat' erw [Function.update_of_ne h01]
        · dsimp only; erw [Function.update_self]
        · dsimp only; erw [Function.update_of_ne h01]
        · dsimp only; erw [Function.update_self]
      rcases hw with ⟨stW, hrunW, hs0W, hc1W, hs1W, hsh0W, hsh1W⟩
      have hcond : ∀ ev ∈ evW, ev ≠ .crash ∧ ev.proc? ≠ some 0 := by
        intro ev hev
        simp only [evW, List.mem_cons, List.not_mem_nil, or_false] at hev
        rcases hev with rfl | rfl | rfl | rfl <;>
          exact ⟨by simp, by simp [SchedEvent.proc?, h10]⟩
      have ⟨hrW, hrankW⟩ := alg3_rank_run_non0 W 0 evW st stW hr hcond hrunW
      have h02 : (0 : ℕ) < 2 := by decide
      have hstep0_1 : ∃ stA, execEvent (alg3MaxReg 2) stW (.step 0) = some stA ∧
          stA.cfg.status 0 = .running .read () 0 (.rScan 1) ∧
          stA.cfg.shared = stW.cfg.shared ∧
          stA.cfg.status 1 = .idle ∧
          (stA.cfg.localVar 0).c1 = (stW.cfg.localVar 0).c1 ∧
          (stA.cfg.localVar 0).c2 0 = stW.cfg.shared 0 := by
        simp only [execEvent, hs0W, alg3MaxReg, applyStepAction, alg3OpStep, h02, ↓reduceDIte]
        refine ⟨_, rfl, ?_, rfl, ?_, ?_, ?_⟩
        · dsimp only; erw [Function.update_self]
        · dsimp only; erw [Function.update_of_ne h10]; exact hs1W
        · dsimp only; erw [Function.update_self]
        · change Function.update (stW.cfg.localVar 0).c2 ⟨0, h02⟩ (stW.cfg.shared ⟨0, h02⟩)
              ⟨0, h02⟩ = stW.cfg.shared ⟨0, h02⟩
          exact Function.update_self (⟨0, h02⟩ : Fin 2) _ _
      rcases hstep0_1 with ⟨stA, hsA, hs0A, hshA, hs1A, hc1A, hc20A⟩
      have hrA : Reachable (alg3MaxReg 2) stA :=
        hrW.extend (s := [.step 0]) (by dsimp [runSched]; rw [hsA])
      have hrankA : W.rank stA 0 < W.rank stW 0 := W.step_self_lt stW hrW 0 stA hsA
      have h12 : (1 : ℕ) < 2 := by decide
      have hstep0_2 : ∃ stB, execEvent (alg3MaxReg 2) stA (.step 0) = some stB ∧
          stB.cfg.status 0 = .running .read () 0 (.rScan 2) ∧
          stB.cfg.shared = stA.cfg.shared ∧
          stB.cfg.status 1 = .idle ∧
          (stB.cfg.localVar 0).c1 = (stA.cfg.localVar 0).c1 ∧
          (stB.cfg.localVar 0).c2 1 = stA.cfg.shared 1 := by
        simp only [execEvent, hs0A, alg3MaxReg, applyStepAction, alg3OpStep, h12, ↓reduceDIte]
        refine ⟨_, rfl, ?_, rfl, ?_, ?_, ?_⟩
        · dsimp only; erw [Function.update_self]
        · dsimp only; erw [Function.update_of_ne h10]; exact hs1A
        · dsimp only; erw [Function.update_self]
        · change Function.update (stA.cfg.localVar 0).c2 ⟨1, h12⟩ (stA.cfg.shared ⟨1, h12⟩)
              ⟨1, h12⟩ = stA.cfg.shared ⟨1, h12⟩
          exact Function.update_self (⟨1, h12⟩ : Fin 2) _ _
      rcases hstep0_2 with ⟨stB, hsB, hs0B, hshB, hs1B, hc1B, hc21B⟩
      have hrB : Reachable (alg3MaxReg 2) stB :=
        hrA.extend (s := [.step 0]) (by dsimp [runSched]; rw [hsB])
      have hrankB : W.rank stB 0 < W.rank stA 0 := W.step_self_lt stA hrA 0 stB hsB
      have hnot2 : ¬ (2 : ℕ) < 2 := by omega
      have hall_false : (List.finRange 2).all
          (fun k => (stB.cfg.localVar 0).c1 k == (stB.cfg.localVar 0).c2 k) = false := by
        apply Bool.eq_false_iff.2
        intro hall
        rw [List.all_eq_true] at hall
        have h1 := hall 1 (List.mem_finRange 1)
        rw [beq_iff_eq, hc1B, hc1A, hc1W, hc1, hc21B, hshA, hsh1W] at h1
        omega
      have hstep0_3 : ∃ stC, execEvent (alg3MaxReg 2) stB (.step 0) = some stC ∧
          stC.cfg.status 0 = .running .read () 0 (.rScan 0) ∧
          (stC.cfg.localVar 0).c1 1 = m + 1 ∧
          stC.cfg.status 1 = .idle ∧
          stC.cfg.shared 1 = m + 1 := by
        simp only [execEvent, hs0B, alg3MaxReg, applyStepAction, alg3OpStep, hnot2, ↓reduceDIte,
          hall_false, Bool.false_eq_true, ↓reduceIte]
        refine ⟨_, rfl, ?_, ?_, ?_, ?_⟩
        · dsimp only; erw [Function.update_self]
        · dsimp only; erw [Function.update_self]; simp [hc21B, hshA, hsh1W]
        · dsimp only; erw [Function.update_of_ne h10]; exact hs1B
        · rw [hshB, hshA, hsh1W]
      rcases hstep0_3 with ⟨stC, hsC, hs0C, hc1C, hs1C, hsh1C⟩
      have hrC : Reachable (alg3MaxReg 2) stC :=
        hrB.extend (s := [.step 0]) (by dsimp [runSched]; rw [hsC])
      have hrankC : W.rank stC 0 < W.rank stB 0 := W.step_self_lt stB hrB 0 stC hsC
      exact ⟨stC, hrC, hs0C, hc1C, hs1C, hsh1C, by omega⟩

/-- **`[BBHR20-P2-4]` Non-Wait-Freedom Witness:** `alg3MaxReg 2` is obstruction-free
(`alg3_obstructionFree`) yet is NOT bounded wait-free for any step bound `B` (`∀ B, ¬
BoundedWaitFree (alg3MaxReg 2) B`), as process `0`'s `Read` double-collect loop can be starved
indefinitely by alternating `Write-Max (k + 1)` operations by process `1`. -/
theorem alg3_not_boundedWaitFree (B : ℕ) : ¬ BoundedWaitFree (alg3MaxReg 2) B := by
  rintro ⟨W⟩
  rcases alg3_starve_step W (B + 1) with ⟨_, _, _, _, _, _, hbad⟩
  omega

end Alg3NonWaitFree

/-! ## Section 4: Durable Linearizability & Detectability of `Algorithm 3` -/

section Alg3DLin

private theorem foldl_max_le_iff {N : ℕ} (arr : Fin N → ℕ) (a m : ℕ) (ks : List (Fin N)) :
    ks.foldl (fun acc k => max acc (arr k)) a ≤ m ↔ a ≤ m ∧ ∀ k ∈ ks, arr k ≤ m := by
  induction ks generalizing a with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp, ih]
      constructor
      · rintro ⟨h1, h2⟩
        have h1a : a ≤ m := le_trans (Nat.le_max_left _ _) h1
        have h1x : arr x ≤ m := le_trans (Nat.le_max_right _ _) h1
        exact ⟨h1a, h1x, h2⟩
      · rintro ⟨ha, hx, hxs⟩
        exact ⟨Nat.max_le.2 ⟨ha, hx⟩, hxs⟩

private theorem foldMax_le_iff {N : ℕ} (arr : Fin N → ℕ) (m : ℕ) :
    foldMax arr ≤ m ↔ ∀ k : Fin N, arr k ≤ m := by
  simp only [foldMax, foldl_max_le_iff, Nat.zero_le, true_and]
  exact ⟨fun h k => h k (List.mem_finRange k), fun h k _ => h k⟩

private theorem le_foldMax {N : ℕ} (arr : Fin N → ℕ) (k : Fin N) : arr k ≤ foldMax arr :=
  (foldMax_le_iff arr (foldMax arr)).1 le_rfl k

private theorem foldMax_update_of_le {N : ℕ} {arr : Fin N → ℕ} {p : Fin N} {v : ℕ}
    (hle : arr p ≤ v) : foldMax (Function.update arr p v) = max (foldMax arr) v := by
  apply Nat.le_antisymm
  · rw [foldMax_le_iff]
    intro k
    by_cases hkp : k = p
    · subst hkp; simp [Function.update_self]
    · simp only [Function.update_of_ne hkp]
      exact le_trans (le_foldMax arr k) (Nat.le_max_left _ _)
  · refine Nat.max_le.2 ⟨?_, ?_⟩
    · rw [foldMax_le_iff]
      intro k
      by_cases hkp : k = p
      · subst hkp
        have hk := le_foldMax (Function.update arr k v) k
        simp only [Function.update_self] at hk
        exact le_trans hle hk
      · have hk := le_foldMax (Function.update arr p v) k
        simpa [Function.update_of_ne hkp] using hk
    · have hp := le_foldMax (Function.update arr p v) p
      simpa [Function.update_self] using hp

private theorem foldMax_zero (N : ℕ) : foldMax (fun _ : Fin N => 0) = 0 := by
  apply Nat.le_zero.1
  rw [foldMax_le_iff]
  intro _; exact le_rfl

private def maxRegFold (s : ℕ) (l : List (KeyedLinItem MaxRegOp MaxRegResp)) : ℕ :=
  l.foldl (fun st x => (maxRegAbsObj.step st x.op).1) s

private theorem maxRegFold_cons (s : ℕ) (x : KeyedLinItem MaxRegOp MaxRegResp)
    (xs : List (KeyedLinItem MaxRegOp MaxRegResp)) :
    maxRegFold s (x :: xs) = maxRegFold (maxRegAbsObj.step s x.op).1 xs := rfl

private def MaxRegSeqStepOK : ℕ → List (KeyedLinItem MaxRegOp MaxRegResp) → Prop
  | _, [] => True
  | s, x :: xs => (maxRegAbsObj.step s x.op).2 = x.resp ∧
      MaxRegSeqStepOK (maxRegAbsObj.step s x.op).1 xs

private theorem maxRegSeqStepOK_to_take (s : ℕ) (l : List (KeyedLinItem MaxRegOp MaxRegResp))
    (h : MaxRegSeqStepOK s l) : ∀ (i : ℕ) (hi : i < l.length),
      (maxRegAbsObj.step ((l.take i).foldl (fun st x => (maxRegAbsObj.step st x.op).1) s)
        l[i].op).2 = l[i].resp := by
  induction l generalizing s with
  | nil => intro _ hi; simp at hi
  | cons x xs ih =>
      intro i hi
      cases i with
      | zero => exact h.1
      | succ i' =>
          have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
          change (maxRegAbsObj.step (maxRegFold s (x :: xs.take i')) (xs[i']'hi').op).2 =
            (xs[i']'hi').resp
          rw [maxRegFold_cons]
          exact ih (maxRegAbsObj.step s x.op).1 h.2 i' hi'

private theorem maxRegSeqStepOK_append_write (s v tid t : ℕ)
    (l : List (KeyedLinItem MaxRegOp MaxRegResp)) (h : MaxRegSeqStepOK s l) :
    let item : KeyedLinItem MaxRegOp MaxRegResp := ⟨(t, 1, tid), tid, .writeMax v, .ack⟩
    MaxRegSeqStepOK s (l ++ [item]) ∧
      maxRegFold s (l ++ [item]) = max (maxRegFold s l) v := by
  induction l generalizing s with
  | nil => exact ⟨⟨rfl, trivial⟩, rfl⟩
  | cons x xs ih =>
      have ⟨h1, h2⟩ := ih (maxRegAbsObj.step s x.op).1 h.2
      refine ⟨⟨h.1, h1⟩, ?_⟩
      rw [maxRegFold_cons]; exact h2

private theorem maxRegFold_erase_read (s tid : ℕ) (l : List (KeyedLinItem MaxRegOp MaxRegResp))
    (hr : ∀ x ∈ l, x.id = tid → x.op = .read) :
    maxRegFold s (eraseById tid l) = maxRegFold s l := by
  induction l generalizing s with
  | nil => rfl
  | cons x xs ih =>
      unfold eraseById; split_ifs with heq
      · simp only [beq_iff_eq] at heq
        have hx : x.op = .read := hr x (by simp) heq
        have hstep1 : (maxRegAbsObj.step s x.op).1 = s := by simp [hx, maxRegAbsObj]
        rw [maxRegFold_cons, hstep1]
        exact ih s (fun y hy => hr y (by simp [hy]))
      · rw [maxRegFold_cons, maxRegFold_cons]
        exact ih (maxRegAbsObj.step s x.op).1 (fun y hy => hr y (by simp [hy]))

private theorem maxRegSeqStepOK_erase_read (s tid : ℕ)
    (l : List (KeyedLinItem MaxRegOp MaxRegResp))
    (h : MaxRegSeqStepOK s l) (hr : ∀ x ∈ l, x.id = tid → x.op = .read) :
    MaxRegSeqStepOK s (eraseById tid l) := by
  induction l generalizing s with
  | nil => trivial
  | cons x xs ih =>
      unfold eraseById; split_ifs with heq
      · simp only [beq_iff_eq] at heq
        have hx : x.op = .read := hr x (by simp) heq
        have hstep1 : (maxRegAbsObj.step s x.op).1 = s := by simp [hx, maxRegAbsObj]
        exact ih s (by simpa [hstep1] using h.2) (fun y hy => hr y (by simp [hy]))
      · exact ⟨h.1, ih (maxRegAbsObj.step s x.op).1 h.2 (fun y hy => hr y (by simp [hy]))⟩

private theorem filter_eraseById {Op Resp : Type} (tid : ℕ) (P : KeyedLinItem Op Resp → Bool)
    (l : List (KeyedLinItem Op Resp)) :
    (eraseById tid l).filter P = eraseById tid (l.filter P) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      conv_lhs => unfold eraseById
      by_cases heq : (x.id == tid) = true
      · simp only [heq, ↓reduceIte, List.filter_cons]
        by_cases hpx : P x = true
        · simp only [hpx, ↓reduceIte]
          conv_rhs => unfold eraseById
          simp only [heq, ↓reduceIte]; exact ih
        · have hpxf : P x = false := Bool.eq_false_iff.2 hpx
          simp only [hpxf, Bool.false_eq_true, ↓reduceIte]; exact ih
      · have heqf : (x.id == tid) = false := Bool.eq_false_iff.2 heq
        simp only [heqf, Bool.false_eq_true, ↓reduceIte, List.filter_cons]
        by_cases hpx : P x = true
        · simp only [hpx, ↓reduceIte]
          conv_rhs => unfold eraseById
          simp only [heqf, Bool.false_eq_true, ↓reduceIte, List.cons.injEq, true_and]; exact ih
        · have hpxf : P x = false := Bool.eq_false_iff.2 hpx
          simp only [hpxf, Bool.false_eq_true, ↓reduceIte]; exact ih

private theorem maxRegSeqStepOK_insert_read (s : ℕ) (item : KeyedLinItem MaxRegOp MaxRegResp)
    (hop : item.op = .read) (l : List (KeyedLinItem MaxRegOp MaxRegResp))
    (hsort : KeyedSorted l) (huniq : ∀ y ∈ l, y.key ≠ item.key) (hok : MaxRegSeqStepOK s l)
    (hresp : item.resp = .readVal (maxRegFold s (l.filter fun y => LinKey.lt y.key item.key))) :
    MaxRegSeqStepOK s (insertKeyed item l) ∧
      ∀ (P : KeyedLinItem MaxRegOp MaxRegResp → Bool) (s0 : ℕ),
        maxRegFold s0 ((insertKeyed item l).filter P) = maxRegFold s0 (l.filter P) := by
  induction l generalizing s with
  | nil =>
      refine ⟨?_, fun P s0 => ?_⟩
      · simp [insertKeyed] at hresp ⊢
        exact ⟨by simpa [hop, maxRegAbsObj, maxRegFold] using hresp.symm, trivial⟩
      · simp only [insertKeyed, List.filter_cons, List.filter_nil]
        split_ifs
        · simp [maxRegFold, hop, maxRegAbsObj]
        · rfl
  | cons y ys ih =>
      unfold KeyedSorted at hsort; rw [List.pairwise_cons] at hsort
      unfold insertKeyed; split_ifs with hlt
      · have hnil : (y :: ys).filter (fun z => LinKey.lt z.key item.key) = [] := by
          rw [List.filter_eq_nil_iff]
          intro z hz hzl
          have hklt : LinKey.Lt item.key y.key := (linKey_lt_iff _ _).1 hlt
          have hzlt : LinKey.Lt z.key item.key := (linKey_lt_iff _ _).1 hzl
          rcases List.mem_cons.1 hz with rfl | hzs
          · exact linKey_not_lt_self _ (linKey_lt_trans hklt hzlt)
          · exact linKey_not_lt_self _ (linKey_lt_trans hklt (linKey_lt_trans (hsort.1 z hzs) hzlt))
        rw [hnil] at hresp
        have hitem_step : (maxRegAbsObj.step s item.op).2 = item.resp := by
          rw [hop]; dsimp only [maxRegAbsObj]; rw [hresp]; rfl
        have hitem_state : (maxRegAbsObj.step s item.op).1 = s := by simp [hop, maxRegAbsObj]
        refine ⟨⟨hitem_step, by simpa [hitem_state] using hok⟩, fun P s0 => ?_⟩
        simp only [List.filter_cons]
        split_ifs <;> simp [maxRegFold, hop, maxRegAbsObj]
      · have hnot : ¬ LinKey.Lt item.key y.key := fun h => hlt ((linKey_lt_iff _ _).2 h)
        have hylt : LinKey.Lt y.key item.key := by
          rcases linKey_lt_trichotomy y.key item.key with h | heq | h
          · exact h
          · exact False.elim (huniq y (by simp) heq)
          · exact False.elim (hnot h)
        have hyltb : LinKey.lt y.key item.key = true := (linKey_lt_iff _ _).2 hylt
        simp only [List.filter_cons, hyltb, ↓reduceIte] at hresp
        rw [maxRegFold_cons] at hresp
        have ⟨hok', hfil'⟩ := ih (maxRegAbsObj.step s y.op).1 hsort.2
          (fun z hz => huniq z (by simp [hz])) hok.2 hresp
        refine ⟨⟨hok.1, hok'⟩, fun P s0 => ?_⟩
        simp only [List.filter_cons]
        split_ifs with hpy
        · rw [maxRegFold_cons]; exact hfil' P (maxRegAbsObj.step s0 y.op).1
        · exact hfil' P s0

private def alg3InvTimeLt {Op Resp : Type} (hist : List (OpHistEntry Op Resp))
    (opId t : ℕ) : Prop :=
  ∀ e, hist[opId]? = some e → e.invTime < t

private theorem alg3MkStatus_false (op : MaxRegOp) (opId : ℕ) (pc : Alg3PC) :
    alg3MkStatus false op opId pc = .running op () opId pc := rfl

private theorem alg3MkStatus_true (op : MaxRegOp) (opId : ℕ) (pc : Alg3PC) :
    alg3MkStatus true op opId pc = .recovering op () opId pc := rfl

private structure Alg3Ghost (N : ℕ) where
  lin : List (KeyedLinItem MaxRegOp MaxRegResp)
  shAt : ℕ → Fin N → ℕ
  c2Start : Fin N → ℕ
  c2Times : Fin N → Fin N → ℕ
  curKey : Fin N → Option LinKey

private def Alg3ReadKeyInv {N : ℕ} (st : ExecState (alg3MaxReg N)) (g : Alg3Ghost N)
    (p : Fin N) (opId : ℕ) : Prop :=
  (g.curKey p = none ∧ opId ∉ g.lin.map KeyedLinItem.id) ∨
  (∃ t item, g.curKey p = some (t, 0, opId) ∧ item ∈ g.lin ∧ item.id = opId ∧
    item.key = (t, 0, opId) ∧ item.op = .read ∧ t < st.time)

private def Alg3WriteKeyInv {N : ℕ} (st : ExecState (alg3MaxReg N)) (g : Alg3Ghost N)
    (p : Fin N) (v opId : ℕ) : Prop :=
  (g.curKey p = none ∧ opId ∉ g.lin.map KeyedLinItem.id) ∨
  (∃ t item, g.curKey p = some (t, 1, opId) ∧ item ∈ g.lin ∧ item.id = opId ∧
    item.key = (t, 1, opId) ∧ item.op = .writeMax v ∧ item.resp = .ack ∧ t < st.time ∧
    v ≤ st.cfg.shared p)

private def Alg3ProcInv {N : ℕ} (st : ExecState (alg3MaxReg N)) (g : Alg3Ghost N)
    (p : Fin N) : Prop :=
  match st.cfg.status p with
  | .idle => g.curKey p = none
  | .crashed .read () opId => Alg3ReadKeyInv st g p opId
  | .crashed (.writeMax v) () opId => Alg3WriteKeyInv st g p v opId
  | .running .read () opId pc | .recovering .read () opId pc =>
      match pc with
      | .opEntry => Alg3ReadKeyInv st g p opId
      | .rScan idx =>
          Alg3ReadKeyInv st g p opId ∧
          alg3InvTimeLt st.hist opId (g.c2Start p) ∧
          g.c2Start p ≤ st.time ∧
          (∀ k : Fin N, (st.cfg.localVar p).c1 k ≤ g.shAt (g.c2Start p) k) ∧
          (∀ k : Fin N, k.val < idx →
            g.c2Start p ≤ g.c2Times p k ∧ g.c2Times p k < st.time ∧
            (st.cfg.localVar p).c2 k = g.shAt (g.c2Times p k) k)
      | .rDone =>
          ∃ t item, g.curKey p = some (t, 0, opId) ∧ item ∈ g.lin ∧ item.id = opId ∧
            item.key = (t, 0, opId) ∧ item.op = .read ∧
            item.resp = .readVal (st.cfg.localVar p).res ∧ t < st.time
      | _ => False
  | .running (.writeMax v) () opId pc | .recovering (.writeMax v) () opId pc =>
      match pc with
      | .opEntry => Alg3WriteKeyInv st g p v opId
      | .wWrite => (st.cfg.localVar p).curP = st.cfg.shared p ∧ Alg3WriteKeyInv st g p v opId
      | .wDone =>
          ∃ t item, g.curKey p = some (t, 1, opId) ∧ item ∈ g.lin ∧ item.id = opId ∧
            item.key = (t, 1, opId) ∧ item.op = .writeMax v ∧ item.resp = .ack ∧ t < st.time ∧
            v ≤ st.cfg.shared p
      | _ => False

private structure Alg3Inv {N : ℕ} (st : ExecState (alg3MaxReg N)) (g : Alg3Ghost N) : Prop where
  wf : WellFormedState (alg3MaxReg N) st
  lin_sorted : KeyedSorted g.lin
  lin_nodup : (g.lin.map KeyedLinItem.id).Nodup
  lin_stepOK : MaxRegSeqStepOK 0 g.lin
  lin_keys : ∀ item ∈ g.lin,
    (item.op = .read ∧ item.key.2.1 = 0 ∧ item.key.2.2 = item.id) ∨
    (∃ v, item.op = .writeMax v ∧ item.key.2.1 = 1 ∧ item.key.2.2 = item.id ∧ item.resp = .ack)
  shAt_cur : g.shAt st.time = st.cfg.shared
  shAt_mono : ∀ t₁ t₂, t₁ ≤ t₂ → t₂ ≤ st.time → ∀ k : Fin N, g.shAt t₁ k ≤ g.shAt t₂ k
  lin_fold_before : ∀ t u, t ≤ st.time →
    maxRegFold 0 (g.lin.filter fun y => LinKey.lt y.key (t, 0, u)) = foldMax (g.shAt t)
  lin_items : ∀ item ∈ g.lin, ∃ hlt : item.id < st.hist.length,
    st.hist[item.id].op = item.op ∧ st.hist[item.id].invTime < item.key.1 ∧
    item.key.1 < st.time ∧
    (∀ et, st.hist[item.id].endTime = some et →
      item.key.1 < et ∧ st.hist[item.id].outcome = some (.ok item.resp))
  hist_ok : ∀ i (hi : i < st.hist.length) r, st.hist[i].outcome = some (.ok r) →
    ∃ item ∈ g.lin, item.id = i ∧ item.resp = r
  hist_fail : ∀ i (hi : i < st.hist.length), st.hist[i].outcome = some .fail → False
  hist_incomplete : ∀ i (hi : i < st.hist.length), st.hist[i].endTime = none →
    st.hist[i].outcome = none
  proc_inv : ∀ p, Alg3ProcInv st g p

private theorem alg3_opId?_inj {N : ℕ} {O : AbsObj} {A : RecImpl N O} {st : ExecState A}
    (hwf : WellFormedState A st) {p q : Fin N} {id : ℕ}
    (hp : (st.cfg.status p).opId? = some id) (hq : (st.cfg.status q).opId? = some id) :
    p = q := by
  have := hwf.active_inj p q
  cases hsp : st.cfg.status p <;> cases hsq : st.cfg.status q <;>
    simp [hsp, hsq, ProcStatus.opId?] at hp hq this
  all_goals (subst hp; exact this hq.symm)

private theorem alg3Inv_init (N : ℕ) :
    Alg3Inv (initExecState (alg3MaxReg N))
      { lin := [], shAt := fun _ _ => 0, c2Start := fun _ => 0,
        c2Times := fun _ _ => 0, curKey := fun _ => none } :=
  { wf := wellFormed_init _,
    lin_sorted := List.Pairwise.nil,
    lin_nodup := List.nodup_nil,
    lin_stepOK := trivial,
    lin_keys := fun _ h => (by cases h),
    shAt_cur := rfl,
    shAt_mono := fun _ _ _ _ _ => le_rfl,
    lin_fold_before := fun _ _ _ => (foldMax_zero N).symm,
    lin_items := fun _ h => (by cases h),
    hist_ok := fun _ hi => (by simp [initExecState] at hi),
    hist_fail := fun _ hi => (by simp [initExecState] at hi),
    hist_incomplete := fun _ hi => (by simp [initExecState] at hi),
    proc_inv := fun _ => rfl }

private theorem alg3_readKey_lift {N : ℕ} {st st' : ExecState (alg3MaxReg N)} {g g' : Alg3Ghost N}
    {p : Fin N} {opId : ℕ} (h : Alg3ReadKeyInv st g p opId)
    (hmem : ∀ x ∈ g.lin, x.id = opId → x ∈ g'.lin)
    (hnot : opId ∉ g.lin.map KeyedLinItem.id → opId ∉ g'.lin.map KeyedLinItem.id)
    (hcur : g'.curKey p = g.curKey p) (ht : st.time ≤ st'.time) :
    Alg3ReadKeyInv st' g' p opId := by
  rcases h with ⟨hc, hn⟩ | ⟨t, item, hc, hm, hid, hk, hop, hlt⟩
  · exact Or.inl ⟨hcur.trans hc, hnot hn⟩
  · exact Or.inr ⟨t, item, hcur.trans hc, hmem item hm hid, hid, hk, hop, Nat.lt_of_lt_of_le hlt ht⟩

private theorem alg3_writeKey_lift {N : ℕ} {st st' : ExecState (alg3MaxReg N)} {g g' : Alg3Ghost N}
    {p : Fin N} {v opId : ℕ} (h : Alg3WriteKeyInv st g p v opId)
    (hmem : ∀ x ∈ g.lin, x.id = opId → x ∈ g'.lin)
    (hnot : opId ∉ g.lin.map KeyedLinItem.id → opId ∉ g'.lin.map KeyedLinItem.id)
    (hcur : g'.curKey p = g.curKey p) (ht : st.time ≤ st'.time)
    (hsh : st.cfg.shared p ≤ st'.cfg.shared p) :
    Alg3WriteKeyInv st' g' p v opId := by
  rcases h with ⟨hc, hn⟩ | ⟨t, item, hc, hm, hid, hk, hop, hrsp, hlt, hv⟩
  · exact Or.inl ⟨hcur.trans hc, hnot hn⟩
  · exact Or.inr ⟨t, item, hcur.trans hc, hmem item hm hid, hid, hk, hop, hrsp,
      Nat.lt_of_lt_of_le hlt ht, le_trans hv hsh⟩

private theorem alg3_procInv_lift_ne {N : ℕ} {st st' : ExecState (alg3MaxReg N)}
    {g g' : Alg3Ghost N} {q : Fin N} (hwf : WellFormedState (alg3MaxReg N) st)
    (hprev : Alg3ProcInv st g q) (htime : st'.time = st.time + 1)
    (hst : st'.cfg.status q = st.cfg.status q)
    (hloc : st'.cfg.localVar q = st.cfg.localVar q)
    (hshq : st'.cfg.shared q = st.cfg.shared q)
    (hshAt : ∀ t ≤ st.time, g'.shAt t = g.shAt t)
    (hcur : g'.curKey q = g.curKey q) (hc2s : g'.c2Start q = g.c2Start q)
    (hc2t : g'.c2Times q = g.c2Times q)
    (hmem : ∀ id, (st.cfg.status q).opId? = some id → ∀ x ∈ g.lin, x.id = id → x ∈ g'.lin)
    (hnot : ∀ id, (st.cfg.status q).opId? = some id →
      id ∉ g.lin.map KeyedLinItem.id → id ∉ g'.lin.map KeyedLinItem.id)
    (hhist : ∀ id, (st.cfg.status q).opId? = some id → id < st.hist.length →
      st'.hist[id]? = st.hist[id]?) :
    Alg3ProcInv st' g' q := by
  cases hsq : st.cfg.status q with
  | idle => simpa [Alg3ProcInv, hst, hsq, hcur] using hprev
  | crashed opq argq idq =>
      have hm' := hmem idq (by simp [hsq, ProcStatus.opId?])
      have hn' := hnot idq (by simp [hsq, ProcStatus.opId?])
      cases argq; cases opq <;> simp only [Alg3ProcInv, hst, hsq] at hprev ⊢
      · exact alg3_writeKey_lift hprev hm' hn' hcur (by omega) (le_of_eq hshq.symm)
      · exact alg3_readKey_lift hprev hm' hn' hcur (by omega)
  | running opq argq idq pcq | recovering opq argq idq pcq =>
      have hsv := hwf.status_valid q
      simp only [hsq] at hsv
      have hm' := hmem idq (by simp [hsq, ProcStatus.opId?])
      have hn' := hnot idq (by simp [hsq, ProcStatus.opId?])
      have hh' := hhist idq (by simp [hsq, ProcStatus.opId?]) hsv.1
      cases argq; cases opq with
      | writeMax v => cases pcq with
        | opEntry =>
            simp only [Alg3ProcInv, hst, hsq] at hprev ⊢
            exact alg3_writeKey_lift hprev hm' hn' hcur (by omega) (le_of_eq hshq.symm)
        | wWrite =>
            simp only [Alg3ProcInv, hst, hsq] at hprev ⊢
            exact ⟨by rw [hloc, hshq]; exact hprev.1,
              alg3_writeKey_lift hprev.2 hm' hn' hcur (by omega) (le_of_eq hshq.symm)⟩
        | wDone =>
            simp only [Alg3ProcInv, hst, hsq] at hprev ⊢
            rcases hprev with ⟨t, item, hc, hm, hid, hk, hop, hrsp, hlt, hv⟩
            exact ⟨t, item, hcur.trans hc, hm' item hm hid, hid, hk, hop, hrsp,
              by omega, le_trans hv (le_of_eq hshq.symm)⟩
        | _ => simp only [Alg3ProcInv, hsq] at hprev
      | read => cases pcq with
        | opEntry =>
            simp only [Alg3ProcInv, hst, hsq] at hprev ⊢
            exact alg3_readKey_lift hprev hm' hn' hcur (by omega)
        | rScan idx =>
            simp only [Alg3ProcInv, hst, hsq] at hprev ⊢
            refine ⟨alg3_readKey_lift hprev.1 hm' hn' hcur (by omega), ?_, ?_, ?_, ?_⟩
            · intro e he; rw [hc2s]; rw [hh'] at he; exact hprev.2.1 e he
            · rw [hc2s]; exact Nat.le_trans hprev.2.2.1 (by omega)
            · intro k; rw [hloc, hc2s, hshAt _ hprev.2.2.1]; exact hprev.2.2.2.1 k
            · intro k hk
              rcases hprev.2.2.2.2 k hk with ⟨hc2a, hc2b, hc2v⟩
              refine ⟨by rw [hc2s, hc2t]; exact hc2a, by rw [hc2t]; omega, ?_⟩
              rw [hloc, hc2t, hshAt _ (Nat.le_of_lt hc2b)]; exact hc2v
        | rDone =>
            simp only [Alg3ProcInv, hst, hsq] at hprev ⊢
            rcases hprev with ⟨t, item, hc, hm, hid, hk, hop, hrsp, hlt⟩
            exact ⟨t, item, hcur.trans hc, hm' item hm hid, hid, hk, hop, by rw [hloc]; exact hrsp,
              by omega⟩
        | _ => simp only [Alg3ProcInv, hsq] at hprev

private theorem alg3Inv_sameMem_core {N : ℕ} {st st' : ExecState (alg3MaxReg N)}
    {g : Alg3Ghost N} (hinv : Alg3Inv st g) (hwf' : WellFormedState (alg3MaxReg N) st')
    (htime : st'.time = st.time + 1)
    (hsh : st'.cfg.shared = st.cfg.shared)
    (hhist : st'.hist = st.hist)
    {c2s : Fin N → ℕ} {c2t : Fin N → Fin N → ℕ} {ck : Fin N → Option LinKey}
    (hproc : ∀ p, Alg3ProcInv st'
      { lin := g.lin, shAt := fun t => if t ≤ st.time then g.shAt t else st'.cfg.shared,
        c2Start := c2s, c2Times := c2t, curKey := ck } p) :
    Alg3Inv st'
      { lin := g.lin, shAt := fun t => if t ≤ st.time then g.shAt t else st'.cfg.shared,
        c2Start := c2s, c2Times := c2t, curKey := ck } := by
  let shAt' := fun t => if t ≤ st.time then g.shAt t else st'.cfg.shared
  have hsh_cur : shAt' st'.time = st'.cfg.shared := by
    simp only [shAt', htime, show ¬ st.time + 1 ≤ st.time from by omega, ↓reduceIte]; rfl
  have hsh_mono : ∀ t₁ t₂, t₁ ≤ t₂ → t₂ ≤ st'.time → ∀ k : Fin N, shAt' t₁ k ≤ shAt' t₂ k := by
    intro t₁ t₂ h12 h2t k
    by_cases ht1 : t₁ ≤ st.time <;> by_cases ht2 : t₂ ≤ st.time
    · simp only [shAt', ht1, ht2, ↓reduceIte]; exact hinv.shAt_mono t₁ t₂ h12 ht2 k
    · have hlt2 : t₂ = st'.time := by omega
      simp only [shAt', ht1, ht2, ↓reduceIte, hsh]
      rw [← hinv.shAt_cur]
      exact hinv.shAt_mono t₁ st.time ht1 le_rfl k
    · omega
    · simp only [shAt', ht1, ht2, ↓reduceIte]; exact le_rfl
  have hlin_fold : ∀ t u, t ≤ st'.time →
      maxRegFold 0 (g.lin.filter fun y => LinKey.lt y.key (t, 0, u)) = foldMax (shAt' t) := by
    intro t u ht
    by_cases hle : t ≤ st.time
    · simp only [shAt', hle, ↓reduceIte]; exact hinv.lin_fold_before t u hle
    · have hteq : t = st.time + 1 := by omega
      simp only [shAt', hle, ↓reduceIte, hsh]
      rw [← hinv.shAt_cur, ← hinv.lin_fold_before st.time u le_rfl]
      congr 1
      apply List.filter_congr
      intro y hy
      have hy_lt : y.key.1 < st.time := (hinv.lin_items y hy).2.2.2.1
      have ha : LinKey.lt y.key (t, 0, u) = true := (linKey_lt_iff _ _).2 (Or.inl (by omega))
      have hb : LinKey.lt y.key (st.time, 0, u) = true := (linKey_lt_iff _ _).2 (Or.inl hy_lt)
      rw [ha, hb]
  refine ⟨hwf', hinv.lin_sorted, hinv.lin_nodup, hinv.lin_stepOK, hinv.lin_keys, hsh_cur,
    hsh_mono, hlin_fold, ?_, ?_, ?_, ?_, hproc⟩
  · intro item hmem
    rcases hinv.lin_items item hmem with ⟨hlt, hop, h1, h2, h3⟩
    rw [hhist]
    exact ⟨hlt, hop, h1, by omega, h3⟩
  · intro i hi r hout; revert hi hout; rw [hhist]; intro hi hout; exact hinv.hist_ok i hi r hout
  · intro i hi hfail; revert hi hfail; rw [hhist]; intro hi hfail; exact hinv.hist_fail i hi hfail
  · intro i hi hend; revert hi hend; rw [hhist]; intro hi hend; exact hinv.hist_incomplete i hi hend

private theorem alg3Inv_sameMem {N : ℕ} {st st' : ExecState (alg3MaxReg N)}
    {g : Alg3Ghost N} (hinv : Alg3Inv st g) (hwf' : WellFormedState (alg3MaxReg N) st')
    (htime : st'.time = st.time + 1) (hsh : st'.cfg.shared = st.cfg.shared)
    (hhist : st'.hist = st.hist)
    (hproc : ∀ p, Alg3ProcInv st' { g with shAt := fun t => if t ≤ st.time then g.shAt t
      else st'.cfg.shared } p) :
    Alg3Inv st' { g with
  shAt := fun t => if t ≤ st.time then g.shAt t else st'.cfg.shared } :=
  alg3Inv_sameMem_core hinv hwf' htime hsh hhist hproc

private theorem alg3Inv_inv {N : ℕ} {st st' : ExecState (alg3MaxReg N)} {g : Alg3Ghost N}
    {p : Fin N} {op : MaxRegOp} (hinv : Alg3Inv st g)
    (hev : execEvent (alg3MaxReg N) st (.inv p op ()) = some st') :
    Alg3Inv st' { g with shAt := fun t => if t ≤ st.time then g.shAt t else st'.cfg.shared } := by
  have hwf' := execEvent_wellFormed hinv.wf hev
  cases hsp : st.cfg.status p <;> simp only [execEvent, hsp] at hev <;> cases hev
  let shAt' := fun t => if t ≤ st.time then g.shAt t else st.cfg.shared
  have hnotin : st.hist.length ∉ g.lin.map KeyedLinItem.id := by
    intro hmem
    rcases List.mem_map.1 hmem with ⟨item, hm, hid⟩
    exact absurd (hid ▸ (hinv.lin_items item hm).1) (Nat.lt_irrefl _)
  have hsh_cur : shAt' (st.time + 1) = st.cfg.shared := by
    simp only [shAt', show ¬ st.time + 1 ≤ st.time from by omega, ↓reduceIte]; rfl
  have hsh_mono : ∀ t₁ t₂, t₁ ≤ t₂ → t₂ ≤ st.time + 1 → ∀ k : Fin N, shAt' t₁ k ≤ shAt' t₂ k := by
    intro t₁ t₂ h12 h2t k
    by_cases ht1 : t₁ ≤ st.time <;> by_cases ht2 : t₂ ≤ st.time
    · simp only [shAt', ht1, ht2, ↓reduceIte]; exact hinv.shAt_mono t₁ t₂ h12 ht2 k
    · simp only [shAt', ht1, ht2, ↓reduceIte]
      rw [← hinv.shAt_cur]; exact hinv.shAt_mono t₁ st.time ht1 le_rfl k
    · omega
    · simp only [shAt', ht1, ht2, ↓reduceIte]; exact le_rfl
  have hlin_fold : ∀ t u, t ≤ st.time + 1 →
      maxRegFold 0 (g.lin.filter fun y => LinKey.lt y.key (t, 0, u)) = foldMax (shAt' t) := by
    intro t u ht
    by_cases hle : t ≤ st.time
    · simp only [shAt', hle, ↓reduceIte]; exact hinv.lin_fold_before t u hle
    · simp only [shAt', hle, ↓reduceIte]
      rw [← hinv.shAt_cur, ← hinv.lin_fold_before st.time u le_rfl]
      congr 1; apply List.filter_congr; intro y hy
      have hy_lt : y.key.1 < st.time := (hinv.lin_items y hy).2.2.2.1
      rw [(linKey_lt_iff _ _).2 (Or.inl (by omega)), (linKey_lt_iff _ _).2 (Or.inl hy_lt)]
  refine ⟨hwf', hinv.lin_sorted, hinv.lin_nodup, hinv.lin_stepOK, hinv.lin_keys, hsh_cur,
    hsh_mono, hlin_fold, ?_, ?_, ?_, ?_, ?_⟩
  · intro item hmem
    rcases hinv.lin_items item hmem with ⟨hlt, hop, h1, h2, h3⟩
    refine ⟨?_, ?_, ?_, Nat.lt_succ_of_lt h2, ?_⟩
    · simp only [alg3MaxReg, List.length_append, List.length_singleton]; exact Nat.lt_succ_of_lt hlt
    · simp only [alg3MaxReg, List.getElem_append_left hlt]; exact hop
    · simp only [alg3MaxReg, List.getElem_append_left hlt]; exact h1
    · intro et het
      simp only [alg3MaxReg, List.getElem_append_left hlt] at het ⊢
      exact h3 et het
  · intro i hi r hout
    by_cases hil : i < st.hist.length
    · simp only [alg3MaxReg, List.getElem_append_left hil] at hout
      exact hinv.hist_ok i hil r hout
    · have hie : i = st.hist.length := by simp [alg3MaxReg] at hi; omega
      subst hie; simp [alg3MaxReg] at hout
  · intro i hi hfail
    by_cases hil : i < st.hist.length
    · simp only [alg3MaxReg, List.getElem_append_left hil] at hfail
      exact hinv.hist_fail i hil hfail
    · have hie : i = st.hist.length := by simp [alg3MaxReg] at hi; omega
      subst hie; simp [alg3MaxReg] at hfail
  · intro i hi hend
    by_cases hil : i < st.hist.length
    · simp only [alg3MaxReg, List.getElem_append_left hil] at hend ⊢
      exact hinv.hist_incomplete i hil hend
    · have hie : i = st.hist.length := by simp [alg3MaxReg] at hi; omega
      subst hie; simp [alg3MaxReg]
  · intro q
    have hprev := hinv.proc_inv q
    by_cases hqp : q = p
    · subst hqp
      simp only [Alg3ProcInv, hsp] at hprev
      cases op with
      | read =>
          simp only [Alg3ProcInv, alg3MaxReg, Function.update_self]
          exact Or.inl ⟨hprev, hnotin⟩
      | writeMax v =>
          simp only [Alg3ProcInv, alg3MaxReg, Function.update_self]
          exact Or.inl ⟨hprev, hnotin⟩
    · exact alg3_procInv_lift_ne hinv.wf hprev rfl
        (by simp [alg3MaxReg, Function.update_of_ne hqp])
        (by simp [alg3MaxReg, Function.update_of_ne hqp])
        rfl (fun _ ht => by simp only [ht, ↓reduceIte])
        rfl rfl rfl (fun _ _ _ hm _ => hm) (fun _ _ hn => hn)
        (fun _ _ hid => by simp only [alg3MaxReg, List.getElem?_append_left hid])

private theorem alg3Inv_crash {N : ℕ} {st st' : ExecState (alg3MaxReg N)} {g : Alg3Ghost N}
    (hinv : Alg3Inv st g) (hev : execEvent (alg3MaxReg N) st .crash = some st') :
    Alg3Inv st' { g with shAt := fun t => if t ≤ st.time then g.shAt t else st'.cfg.shared } := by
  have hwf' := execEvent_wellFormed hinv.wf hev
  simp only [execEvent, Option.some.injEq] at hev; subst hev
  refine alg3Inv_sameMem hinv hwf' rfl rfl rfl (fun q => ?_)
  have hprev := hinv.proc_inv q
  cases hsq : st.cfg.status q with
  | idle => simpa [Alg3ProcInv, hsq] using hprev
  | crashed opq argq idq =>
      cases argq; cases opq <;> simp only [Alg3ProcInv, hsq] at hprev ⊢
      · exact alg3_writeKey_lift hprev (fun _ hm _ => hm) id rfl (Nat.le_succ _) le_rfl
      · exact alg3_readKey_lift hprev (fun _ hm _ => hm) id rfl (Nat.le_succ _)
  | running opq argq idq pcq | recovering opq argq idq pcq =>
      cases argq; cases opq with
      | writeMax v => cases pcq with
        | opEntry =>
            simp only [Alg3ProcInv, hsq] at hprev ⊢
            exact alg3_writeKey_lift hprev (fun _ hm _ => hm) id rfl (Nat.le_succ _) le_rfl
        | wWrite =>
            simp only [Alg3ProcInv, hsq] at hprev ⊢
            exact alg3_writeKey_lift hprev.2 (fun _ hm _ => hm) id rfl (Nat.le_succ _) le_rfl
        | wDone =>
            simp only [Alg3ProcInv, hsq] at hprev ⊢
            rcases hprev with ⟨t, item, hc, hm, hid, hk, hop, hrsp, hlt, hv⟩
            exact Or.inr ⟨t, item, hc, hm, hid, hk, hop, hrsp, Nat.lt_succ_of_lt hlt, hv⟩
        | _ => simp only [Alg3ProcInv, hsq] at hprev
      | read => cases pcq with
        | opEntry =>
            simp only [Alg3ProcInv, hsq] at hprev ⊢
            exact alg3_readKey_lift hprev (fun _ hm _ => hm) id rfl (Nat.le_succ _)
        | rScan _ =>
            simp only [Alg3ProcInv, hsq] at hprev ⊢
            exact alg3_readKey_lift hprev.1 (fun _ hm _ => hm) id rfl (Nat.le_succ _)
        | rDone =>
            simp only [Alg3ProcInv, hsq] at hprev ⊢
            rcases hprev with ⟨t, item, hc, hm, hid, hk, hop, _, hlt⟩
            exact Or.inr ⟨t, item, hc, hm, hid, hk, hop, Nat.lt_succ_of_lt hlt⟩
        | _ => simp only [Alg3ProcInv, hsq] at hprev

private theorem alg3Inv_recover {N : ℕ} {st st' : ExecState (alg3MaxReg N)} {g : Alg3Ghost N}
    {p : Fin N} (hinv : Alg3Inv st g)
    (hev : execEvent (alg3MaxReg N) st (.recover p) = some st') :
    Alg3Inv st' { g with shAt := fun t => if t ≤ st.time then g.shAt t else st'.cfg.shared } := by
  have hwf' := execEvent_wellFormed hinv.wf hev
  cases hsp : st.cfg.status p <;> simp only [execEvent, hsp] at hev <;> cases hev
  refine alg3Inv_sameMem hinv hwf' rfl rfl rfl (fun q => ?_)
  have hprev := hinv.proc_inv q
  by_cases hqp : q = p
  · subst hqp
    rename_i op arg opId
    cases arg; cases op with
    | read =>
        simp only [Alg3ProcInv, hsp] at hprev
        simp only [Alg3ProcInv, alg3MaxReg, Function.update_self]
        exact alg3_readKey_lift hprev (fun _ hm _ => hm) id rfl (Nat.le_succ _)
    | writeMax v =>
        simp only [Alg3ProcInv, hsp] at hprev
        simp only [Alg3ProcInv, alg3MaxReg, Function.update_self]
        exact alg3_writeKey_lift hprev (fun _ hm _ => hm) id rfl (Nat.le_succ _) le_rfl
  · exact alg3_procInv_lift_ne hinv.wf hprev rfl
      (by dsimp only [alg3MaxReg]; erw [Function.update_of_ne hqp])
      (by dsimp only [alg3MaxReg]; erw [Function.update_of_ne hqp])
      rfl (fun _ ht => by simp only [ht, ↓reduceIte]) rfl rfl rfl
      (fun _ _ _ hm _ => hm) (fun _ _ hn => hn) (fun _ _ _ => rfl)

private theorem alg3Inv_ret {N : ℕ} {st st' : ExecState (alg3MaxReg N)} {g : Alg3Ghost N}
    {p : Fin N} {opId t_lin sub : ℕ} {resp : MaxRegResp}
    {item : KeyedLinItem MaxRegOp MaxRegResp}
    (hinv : Alg3Inv st g) (hwf' : WellFormedState (alg3MaxReg N) st')
    (hid : (st.cfg.status p).opId? = some opId) (hlt : opId < st.hist.length)
    (htime : st'.time = st.time + 1) (hsh : st'.cfg.shared = st.cfg.shared)
    (hloc : ∀ q ≠ p, st'.cfg.localVar q = st.cfg.localVar q)
    (hst_p : st'.cfg.status p = .idle) (hst_ne : ∀ q ≠ p, st'.cfg.status q = st.cfg.status q)
    (hhist : st'.hist = st.hist.set opId
      { st.hist[opId] with outcome := some (.ok resp), endTime := some (st.time + 1) })
    (hmem : item ∈ g.lin) (hitemid : item.id = opId) (hitemkey : item.key = (t_lin, sub, opId))
    (hitemresp : item.resp = resp) (htlt : t_lin < st.time) :
    Alg3Inv st'
      { g with
        shAt := fun t => if t ≤ st.time then g.shAt t else st'.cfg.shared,
        curKey := Function.update g.curKey p none } := by
  let shAt' := fun t => if t ≤ st.time then g.shAt t else st'.cfg.shared
  have hsh_cur : shAt' st'.time = st'.cfg.shared := by
    simp only [shAt', htime, show ¬ st.time + 1 ≤ st.time from by omega, ↓reduceIte]; rfl
  have hsh_mono : ∀ t₁ t₂, t₁ ≤ t₂ → t₂ ≤ st'.time → ∀ k : Fin N, shAt' t₁ k ≤ shAt' t₂ k := by
    intro t₁ t₂ h12 h2t k
    by_cases ht1 : t₁ ≤ st.time <;> by_cases ht2 : t₂ ≤ st.time
    · simp only [shAt', ht1, ht2, ↓reduceIte]; exact hinv.shAt_mono t₁ t₂ h12 ht2 k
    · simp only [shAt', ht1, ht2, ↓reduceIte, hsh]
      rw [← hinv.shAt_cur]; exact hinv.shAt_mono t₁ st.time ht1 le_rfl k
    · omega
    · simp only [shAt', ht1, ht2, ↓reduceIte]; exact le_rfl
  have hlin_fold : ∀ t u, t ≤ st'.time →
      maxRegFold 0 (g.lin.filter fun y => LinKey.lt y.key (t, 0, u)) = foldMax (shAt' t) := by
    intro t u ht
    by_cases hle : t ≤ st.time
    · simp only [shAt', hle, ↓reduceIte]; exact hinv.lin_fold_before t u hle
    · simp only [shAt', hle, ↓reduceIte, hsh]
      rw [← hinv.shAt_cur, ← hinv.lin_fold_before st.time u le_rfl]
      congr 1; apply List.filter_congr; intro y hy
      have hy_lt : y.key.1 < st.time := (hinv.lin_items y hy).2.2.2.1
      rw [(linKey_lt_iff _ _).2 (Or.inl (by omega)), (linKey_lt_iff _ _).2 (Or.inl hy_lt)]
  refine ⟨hwf', hinv.lin_sorted, hinv.lin_nodup, hinv.lin_stepOK, hinv.lin_keys, hsh_cur,
    hsh_mono, hlin_fold, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases hinv.lin_items x hx with ⟨hx_lt, hx_op, hx_inv, hx_t, hx_end⟩
    have hx_lt' : x.id < st'.hist.length := by rw [hhist, List.length_set]; exact hx_lt
    by_cases hid_x : x.id = opId
    · have hxeq : x = item := keyed_mem_eq_of_id_nodup hinv.lin_nodup hx hmem
        (hid_x.trans hitemid.symm)
      subst hxeq
      have hset : st'.hist[x.id] =
          { st.hist[opId] with outcome := some (.ok resp), endTime := some (st.time + 1) } := by
        simp only [hhist, hitemid, List.getElem_set_self]
      refine ⟨hx_lt', ?_, ?_, by omega, ?_⟩
      · rw [hset]; simpa [hitemid] using hx_op
      · rw [hset]; simpa [hitemid] using hx_inv
      · intro et het
        rw [hset] at het ⊢
        cases het
        exact ⟨by rw [hitemkey]; omega, by rw [hitemresp]⟩
    · have hset : st'.hist[x.id] = st.hist[x.id] := by
        simp only [hhist, List.getElem_set_ne (Ne.symm hid_x)]
      refine ⟨hx_lt', ?_, ?_, by omega, ?_⟩
      · rw [hset]; exact hx_op
      · rw [hset]; exact hx_inv
      · intro et het; rw [hset] at het ⊢; exact hx_end et het
  · intro i hi r hout
    revert hi hout; rw [hhist]; intro hi hout
    by_cases hi_op : i = opId
    · subst hi_op
      simp only [List.getElem_set_self] at hout
      cases hout
      exact ⟨item, hmem, hitemid, hitemresp⟩
    · simp only [List.getElem_set_ne (Ne.symm hi_op)] at hout
      exact hinv.hist_ok i (by simpa [List.length_set] using hi) r hout
  · intro i hi hfail
    revert hi hfail; rw [hhist]; intro hi hfail
    by_cases hi_op : i = opId
    · subst hi_op; simp only [List.getElem_set_self] at hfail; cases hfail
    · simp only [List.getElem_set_ne (Ne.symm hi_op)] at hfail
      exact hinv.hist_fail i (by simpa [List.length_set] using hi) hfail
  · intro i hi hend
    revert hi hend; rw [hhist]; intro hi hend
    by_cases hi_op : i = opId
    · subst hi_op; simp only [List.getElem_set_self] at hend; cases hend
    · simp only [List.getElem_set_ne (Ne.symm hi_op)] at hend ⊢
      exact hinv.hist_incomplete i (by simpa [List.length_set] using hi) hend
  · intro q
    by_cases hqp : q = p
    · subst hqp; simp [Alg3ProcInv, hst_p, Function.update_self]
    · have hprev := hinv.proc_inv q
      refine alg3_procInv_lift_ne hinv.wf hprev htime (hst_ne q hqp) (hloc q hqp)
        (by rw [hsh]) (fun _ ht => by simp only [ht, ↓reduceIte])
        (Function.update_of_ne hqp _ _) rfl rfl (fun _ _ _ hm _ => hm) (fun _ _ hn => hn) ?_
      intro qid hqid hqlt
      have hne : qid ≠ opId := fun h => hqp (alg3_opId?_inj hinv.wf (h ▸ hqid) hid)
      simp only [hhist, List.getElem?_set_ne (Ne.symm hne)]

private theorem alg3Inv_write_append {N : ℕ} {st st' : ExecState (alg3MaxReg N)}
    {g : Alg3Ghost N} {p : Fin N} {v opId : ℕ}
    (hinv : Alg3Inv st g) (hwf' : WellFormedState (alg3MaxReg N) st')
    (hid : (st.cfg.status p).opId? = some opId)
    (hlt_hist : opId < st.hist.length) (hop_hist : st.hist[opId].op = .writeMax v)
    (hend_hist : st.hist[opId].endTime = none)
    (hnotin : opId ∉ g.lin.map KeyedLinItem.id)
    (htime : st'.time = st.time + 1) (hhist : st'.hist = st.hist)
    (hsh_ne : ∀ q ≠ p, st'.cfg.shared q = st.cfg.shared q)
    (hsh_p : st.cfg.shared p ≤ st'.cfg.shared p)
    (hv : v ≤ st'.cfg.shared p)
    (hfold : foldMax st'.cfg.shared = max (foldMax st.cfg.shared) v)
    (hst_p : ∃ isRec, st'.cfg.status p = alg3MkStatus isRec (.writeMax v) opId .wDone)
    (hst_ne : ∀ q ≠ p, st'.cfg.status q = st.cfg.status q)
    (hloc_ne : ∀ q ≠ p, st'.cfg.localVar q = st.cfg.localVar q) :
    let item : KeyedLinItem MaxRegOp MaxRegResp := ⟨(st.time, 1, opId), opId, .writeMax v, .ack⟩
    Alg3Inv st'
      { g with
        lin := g.lin ++ [item],
        shAt := fun t => if t ≤ st.time then g.shAt t else st'.cfg.shared,
        curKey := Function.update g.curKey p (some item.key) } := by
  intro item
  let shAt' := fun t => if t ≤ st.time then g.shAt t else st'.cfg.shared
  have hsh_cur : shAt' st'.time = st'.cfg.shared := by
    simp only [shAt', htime, show ¬ st.time + 1 ≤ st.time from by omega, ↓reduceIte]; rfl
  have hsh_mono : ∀ t₁ t₂, t₁ ≤ t₂ → t₂ ≤ st'.time → ∀ k : Fin N, shAt' t₁ k ≤ shAt' t₂ k := by
    intro t₁ t₂ h12 h2t k
    by_cases ht1 : t₁ ≤ st.time <;> by_cases ht2 : t₂ ≤ st.time
    · simp only [shAt', ht1, ht2, ↓reduceIte]; exact hinv.shAt_mono t₁ t₂ h12 ht2 k
    · simp only [shAt', ht1, ht2, ↓reduceIte]
      have hst_k : st.cfg.shared k ≤ st'.cfg.shared k := by
        by_cases hkp : k = p
        · subst hkp; exact hsh_p
        · rw [hsh_ne k hkp]
      have h1 := hinv.shAt_mono t₁ st.time ht1 le_rfl k
      rw [hinv.shAt_cur] at h1
      exact le_trans h1 hst_k
    · omega
    · simp only [shAt', ht1, ht2, ↓reduceIte]; exact le_rfl
  have hlin_sorted : KeyedSorted (g.lin ++ [item]) := by
    unfold KeyedSorted
    rw [List.pairwise_append]
    refine ⟨hinv.lin_sorted, List.pairwise_singleton _ _, fun y hy _ hm => ?_⟩
    simp only [List.mem_singleton] at hm; subst hm
    exact Or.inl (hinv.lin_items y hy).2.2.2.1
  have hlin_nodup : ((g.lin ++ [item]).map KeyedLinItem.id).Nodup := by
    rw [List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨hinv.lin_nodup, List.nodup_singleton _, fun a ha b hb => ?_⟩
    simp only [List.mem_singleton] at hb; subst hb
    exact fun hab => hnotin (hab ▸ ha)
  have hstep_app := maxRegSeqStepOK_append_write 0 v opId st.time g.lin hinv.lin_stepOK
  have hlin_keys : ∀ x ∈ g.lin ++ [item],
      (x.op = .read ∧ x.key.2.1 = 0 ∧ x.key.2.2 = x.id) ∨
      (∃ v', x.op = .writeMax v' ∧ x.key.2.1 = 1 ∧ x.key.2.2 = x.id ∧ x.resp = .ack) := by
    intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hm | rfl
    · exact hinv.lin_keys x hm
    · exact Or.inr ⟨v, rfl, rfl, rfl, rfl⟩
  have hlin_fold : ∀ t u, t ≤ st'.time →
      maxRegFold 0 ((g.lin ++ [item]).filter fun y => LinKey.lt y.key (t, 0, u)) =
        foldMax (shAt' t) := by
    intro t u ht
    by_cases hle : t ≤ st.time
    · simp only [shAt', hle, ↓reduceIte]
      have hitem_f : LinKey.lt item.key (t, 0, u) = false := by
        apply Bool.eq_false_iff.2
        intro hlt
        rcases (linKey_lt_iff _ _).1 hlt with h1 | ⟨h1, h2 | ⟨h2, _⟩⟩
        · simp [item] at h1; omega
        · simp [item] at h1 h2
        · simp [item] at h1 h2
      rw [List.filter_append, List.filter_cons, hitem_f, List.filter_nil]
      simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
      exact hinv.lin_fold_before t u hle
    · have hteq : t = st.time + 1 := by omega
      simp only [shAt', hle, ↓reduceIte]
      have hfil_self : (g.lin ++ [item]).filter (fun y => LinKey.lt y.key (t, 0, u)) =
          g.lin ++ [item] := by
        rw [List.filter_eq_self]
        intro y hy
        simp only [List.mem_append, List.mem_singleton] at hy
        rcases hy with hm | rfl
        · have hy_lt := (hinv.lin_items y hm).2.2.2.1
          exact (linKey_lt_iff _ _).2 (Or.inl (by omega))
        · exact (linKey_lt_iff _ _).2 (Or.inl (by simp [item]; omega))
      rw [hfil_self]
      have hfil_old : g.lin.filter (fun y => LinKey.lt y.key (st.time, 0, 0)) = g.lin := by
        rw [List.filter_eq_self]
        intro y hy
        exact (linKey_lt_iff _ _).2 (Or.inl (hinv.lin_items y hy).2.2.2.1)
      have hfold_old : maxRegFold 0 g.lin = foldMax st.cfg.shared := by
        rw [← hfil_old, hinv.lin_fold_before st.time 0 le_rfl, hinv.shAt_cur]
      change maxRegFold 0 (g.lin ++ [item]) = foldMax st'.cfg.shared
      rw [hstep_app.2, hfold_old, hfold]
  refine ⟨hwf', hlin_sorted, hlin_nodup, hstep_app.1, hlin_keys, hsh_cur, hsh_mono, hlin_fold,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hm | rfl
    · rcases hinv.lin_items x hm with ⟨hx_lt, hx_op, hx_inv, hx_t, hx_end⟩
      rw [hhist]
      exact ⟨hx_lt, hx_op, hx_inv, by omega, hx_end⟩
    · rw [hhist]
      have hval := (hinv.wf.hist_valid opId hlt_hist).2.1
      refine ⟨hlt_hist, hop_hist, hval, by simp [item]; omega, fun et het => ?_⟩
      rw [hend_hist] at het; cases het
  · intro i hi r hout; revert hi hout; rw [hhist]; intro hi hout
    rcases hinv.hist_ok i hi r hout with ⟨x, hx, h1, h2⟩
    exact ⟨x, List.mem_append_left _ hx, h1, h2⟩
  · intro i hi hfail; revert hi hfail; rw [hhist]; intro hi hfail; exact hinv.hist_fail i hi hfail
  · intro i hi hend; revert hi hend; rw [hhist]; intro hi hend; exact hinv.hist_incomplete i hi hend
  · intro q
    by_cases hqp : q = p
    · subst hqp
      rcases hst_p with ⟨isRec, hs⟩
      cases isRec <;> simp only [Alg3ProcInv, alg3MkStatus] at hs ⊢ <;> rw [hs] <;>
        exact ⟨st.time, item, by dsimp only [alg3MaxReg]; erw [Function.update_self], by simp, rfl, rfl, rfl, rfl,
          by omega, hv⟩
    · have hprev := hinv.proc_inv q
      refine alg3_procInv_lift_ne hinv.wf hprev htime (hst_ne q hqp) (hloc_ne q hqp)
        (hsh_ne q hqp) (fun _ ht => by simp only [ht, ↓reduceIte])
        (Function.update_of_ne hqp _ _) rfl rfl
        (fun _ _ _ hm _ => List.mem_append_left _ hm) ?_ (fun _ _ _ => by rw [hhist])
      intro qid hqid hnot
      have hne : qid ≠ opId := fun h => hqp (alg3_opId?_inj hinv.wf (h ▸ hqid) hid)
      simp only [List.map_append, List.map_singleton, List.mem_append, List.mem_singleton, not_or]
      exact ⟨hnot, hne⟩

private theorem alg3Inv_step_write {N : ℕ} {st st' : ExecState (alg3MaxReg N)}
    {g : Alg3Ghost N} {p : Fin N} {isRec : Bool} {v opId : ℕ} {pc : Alg3PC}
    (hinv : Alg3Inv st g) (hwf' : WellFormedState (alg3MaxReg N) st')
    (hst : st.cfg.status p = alg3MkStatus isRec (.writeMax v) opId pc)
    (hev : execEvent (alg3MaxReg N) st (.step p) = some st') :
    ∃ g', Alg3Inv st' g' := by
  have hcmn := alg3_step_common_nonret st p isRec (.writeMax v) opId pc hst
  rw [hev, Option.some.injEq] at hcmn
  have hid : (st.cfg.status p).opId? = some opId := by
    cases isRec <;> simp [alg3MkStatus] at hst <;> simp [hst, ProcStatus.opId?]
  have hsv := hinv.wf.status_valid p
  have hsv_lt : opId < st.hist.length := by
    cases isRec <;> simp only [alg3MkStatus_false, alg3MkStatus_true] at hst <;>
      simp only [hst] at hsv <;> exact hsv.1
  have hsv_e : st.hist[opId].op = .writeMax v ∧ st.hist[opId].endTime = none := by
    cases isRec <;> simp only [alg3MkStatus_false, alg3MkStatus_true] at hst <;>
      simp only [hst] at hsv <;> exact ⟨hsv.2.2.1, hsv.2.2.2⟩
  have hprev := hinv.proc_inv p
  have hprev_w : match pc with
      | .opEntry => Alg3WriteKeyInv st g p v opId
      | .wWrite => (st.cfg.localVar p).curP = st.cfg.shared p ∧ Alg3WriteKeyInv st g p v opId
      | .wDone => ∃ t item, g.curKey p = some (t, 1, opId) ∧ item ∈ g.lin ∧ item.id = opId ∧
          item.key = (t, 1, opId) ∧ item.op = .writeMax v ∧ item.resp = .ack ∧ t < st.time ∧
          v ≤ st.cfg.shared p
      | _ => False := by
    cases isRec <;> simp only [alg3MkStatus_false, alg3MkStatus_true] at hst <;>
      simp only [Alg3ProcInv, hst] at hprev <;> cases pc <;> exact hprev
  cases pc with
  | opEntry =>
      dsimp only [alg3OpStep] at hcmn
      have htime' : st'.time = st.time + 1 := by rw [hcmn]
      have hsh' : st'.cfg.shared = st.cfg.shared := by rw [hcmn]
      have hhist' : st'.hist = st.hist := by rw [hcmn]
      have hst_p : st'.cfg.status p = alg3MkStatus isRec (.writeMax v) opId .wWrite := by
        rw [hcmn]; exact Function.update_self p _ _
      have hloc_p : st'.cfg.localVar p = { st.cfg.localVar p with curP := st.cfg.shared p } := by
        rw [hcmn]; exact Function.update_self p _ _
      refine ⟨_, alg3Inv_sameMem hinv hwf' htime' hsh' hhist' (fun q => ?_)⟩
      by_cases hqp : q = p
      · subst hqp
        cases isRec <;> simp only [Alg3ProcInv, hst_p, alg3MkStatus_false, alg3MkStatus_true] <;>
          exact ⟨by rw [hloc_p, hsh'],
            alg3_writeKey_lift hprev_w (fun _ hm _ => hm) id rfl
              (by rw [htime']; exact Nat.le_succ _) (by rw [hsh'])⟩
      · exact alg3_procInv_lift_ne hinv.wf (hinv.proc_inv q) htime'
          (by rw [hcmn]; exact Function.update_of_ne hqp _ _)
          (by rw [hcmn]; exact Function.update_of_ne hqp _ _)
          (by rw [hsh']) (fun _ ht => by simp only [ht, ↓reduceIte]) rfl rfl rfl
          (fun _ _ _ hm _ => hm) (fun _ _ hn => hn) (fun _ _ _ => by rw [hhist'])
  | wWrite =>
      dsimp only [alg3OpStep] at hcmn
      by_cases hlt : (st.cfg.localVar p).curP < v
      · simp only [hlt, ↓reduceIte] at hcmn
        have hnotin : opId ∉ g.lin.map KeyedLinItem.id := by
          rcases hprev_w.2 with ⟨_, hn⟩ | ⟨_, _, _, _, _, _, _, _, _, hv⟩
          · exact hn
          · omega
        have hsh_p_eq : st'.cfg.shared p = v := by rw [hcmn]; exact Function.update_self p _ _
        have hsh_ne' : ∀ q ≠ p, st'.cfg.shared q = st.cfg.shared q := fun q hqp => by
          rw [hcmn]; exact Function.update_of_ne hqp _ _
        have hsh_upd : st'.cfg.shared = Function.update st.cfg.shared p v := by rw [hcmn]
        refine ⟨_, alg3Inv_write_append hinv hwf' hid hsv_lt hsv_e.1 hsv_e.2 hnotin
          (by rw [hcmn]) (by rw [hcmn]) hsh_ne'
          (by rw [hsh_p_eq]; omega) (by rw [hsh_p_eq])
          (by rw [hsh_upd]; simpa only [Nat.max_comm] using
            foldMax_update_of_le (by omega : st.cfg.shared p ≤ v))
          ⟨isRec, by rw [hcmn]; exact Function.update_self p _ _⟩
          (fun q hqp => by rw [hcmn]; exact Function.update_of_ne hqp _ _)
          (fun q hqp => by rw [hcmn]; exact Function.update_of_ne hqp _ _)⟩
      · simp only [hlt, ↓reduceIte] at hcmn
        have hv_le : v ≤ st.cfg.shared p := by omega
        rcases hprev_w.2 with ⟨hcur, hnotin⟩ | ⟨t, item, hcur, hmem, hid_i, hk, hop, hrsp, ht, _⟩
        · refine ⟨_, alg3Inv_write_append hinv hwf' hid hsv_lt hsv_e.1 hsv_e.2 hnotin
            (by rw [hcmn]) (by rw [hcmn])
            (fun _ _ => by rw [hcmn]) (by rw [hcmn])
            (by rw [hcmn]; exact hv_le)
            (by rw [hcmn]; symm; exact Nat.max_eq_left (le_trans hv_le (le_foldMax st.cfg.shared p)))
            ⟨isRec, by rw [hcmn]; exact Function.update_self p _ _⟩
            (fun q hqp => by rw [hcmn]; exact Function.update_of_ne hqp _ _)
            (fun q hqp => by rw [hcmn]; exact Function.update_of_ne hqp _ _)⟩
        · have htime' : st'.time = st.time + 1 := by rw [hcmn]
          have hsh' : st'.cfg.shared = st.cfg.shared := by rw [hcmn]
          have hhist' : st'.hist = st.hist := by rw [hcmn]
          have hst_p : st'.cfg.status p = alg3MkStatus isRec (.writeMax v) opId .wDone := by
            rw [hcmn]; exact Function.update_self p _ _
          refine ⟨_, alg3Inv_sameMem hinv hwf' htime' hsh' hhist' (fun q => ?_)⟩
          by_cases hqp : q = p
          · subst hqp
            cases isRec <;> simp only [Alg3ProcInv, hst_p, alg3MkStatus_false, alg3MkStatus_true] <;>
              exact ⟨t, item, hcur, hmem, hid_i, hk, hop, hrsp, by omega, by rw [hsh']; exact hv_le⟩
          · exact alg3_procInv_lift_ne hinv.wf (hinv.proc_inv q) htime'
              (by rw [hcmn]; exact Function.update_of_ne hqp _ _)
              (by rw [hcmn]; exact Function.update_of_ne hqp _ _)
              (by rw [hsh']) (fun _ ht' => by simp only [ht', ↓reduceIte]) rfl rfl rfl
              (fun _ _ _ hm _ => hm) (fun _ _ hn => hn) (fun _ _ _ => by rw [hhist'])
  | wDone =>
      dsimp only [alg3OpStep] at hcmn
      rcases hprev_w with ⟨t_lin, item, _, hmem, hitemid, hitemkey, _, hitemresp, htlt, _⟩
      have hst_e : st.hist[opId]? = some st.hist[opId] := List.getElem?_eq_getElem hsv_lt
      refine ⟨_, alg3Inv_ret hinv hwf' hid hsv_lt (by rw [hcmn]) (by rw [hcmn])
        (fun _ _ => by rw [hcmn])
        (by rw [hcmn]; exact Function.update_self p _ _)
        (fun q hqp => by rw [hcmn]; exact Function.update_of_ne hqp _ _)
        (by rw [hcmn, hst_e]; rfl) hmem hitemid hitemkey hitemresp htlt⟩
  | rScan _ | rDone => exact False.elim hprev_w

private theorem alg3Inv_step_read {N : ℕ} {st st' : ExecState (alg3MaxReg N)}
    {g : Alg3Ghost N} {p : Fin N} {isRec : Bool} {opId : ℕ} {pc : Alg3PC}
    (hinv : Alg3Inv st g) (hwf' : WellFormedState (alg3MaxReg N) st')
    (hst : st.cfg.status p = alg3MkStatus isRec .read opId pc)
    (hev : execEvent (alg3MaxReg N) st (.step p) = some st') :
    ∃ g', Alg3Inv st' g' := by
  have hcmn := alg3_step_common_nonret st p isRec .read opId pc hst
  rw [hev, Option.some.injEq] at hcmn
  have hid : (st.cfg.status p).opId? = some opId := by
    cases isRec <;> simp [alg3MkStatus] at hst <;> simp [hst, ProcStatus.opId?]
  have hsv := hinv.wf.status_valid p
  have hsv_lt : opId < st.hist.length := by
    cases isRec <;> simp only [alg3MkStatus_false, alg3MkStatus_true] at hst <;>
      simp only [hst] at hsv <;> exact hsv.1
  have hsv_e : st.hist[opId].op = .read ∧ st.hist[opId].endTime = none := by
    cases isRec <;> simp only [alg3MkStatus_false, alg3MkStatus_true] at hst <;>
      simp only [hst] at hsv <;> exact ⟨hsv.2.2.1, hsv.2.2.2⟩
  have hprev := hinv.proc_inv p
  have hprev_r : match pc with
      | .opEntry => Alg3ReadKeyInv st g p opId
      | .rScan idx => Alg3ReadKeyInv st g p opId ∧ alg3InvTimeLt st.hist opId (g.c2Start p) ∧
          g.c2Start p ≤ st.time ∧
          (∀ k : Fin N, (st.cfg.localVar p).c1 k ≤ g.shAt (g.c2Start p) k) ∧
          (∀ k : Fin N, k.val < idx →
            g.c2Start p ≤ g.c2Times p k ∧ g.c2Times p k < st.time ∧
            (st.cfg.localVar p).c2 k = g.shAt (g.c2Times p k) k)
      | .rDone => ∃ t item, g.curKey p = some (t, 0, opId) ∧ item ∈ g.lin ∧ item.id = opId ∧
          item.key = (t, 0, opId) ∧ item.op = .read ∧
          item.resp = .readVal (st.cfg.localVar p).res ∧ t < st.time
      | _ => False := by
    cases isRec <;> simp only [alg3MkStatus_false, alg3MkStatus_true] at hst <;>
      simp only [Alg3ProcInv, hst] at hprev <;> cases pc <;> exact hprev
  cases pc with
  | opEntry =>
      dsimp only [alg3OpStep] at hcmn
      have htime' : st'.time = st.time + 1 := by rw [hcmn]
      have hsh' : st'.cfg.shared = st.cfg.shared := by rw [hcmn]
      have hhist' : st'.hist = st.hist := by rw [hcmn]
      have hst_p : st'.cfg.status p = alg3MkStatus isRec .read opId (.rScan 0) := by
        rw [hcmn]; exact Function.update_self p _ _
      have hloc_p : st'.cfg.localVar p =
          { st.cfg.localVar p with c1 := fun _ => 0, c2 := fun _ => 0 } := by
        rw [hcmn]; exact Function.update_self p _ _
      let g' : Alg3Ghost N :=
        { lin := g.lin, shAt := fun t => if t ≤ st.time then g.shAt t else st'.cfg.shared,
          c2Start := Function.update g.c2Start p (st.time + 1),
          c2Times := g.c2Times, curKey := g.curKey }
      refine ⟨g', alg3Inv_sameMem_core hinv hwf' htime' hsh' hhist' (fun q => ?_)⟩
      by_cases hqp : q = p
      · subst hqp
        have hinv_lt : alg3InvTimeLt st'.hist opId (st.time + 1) := fun e he => by
          have hget : st.hist[opId]? = some st.hist[opId] := List.getElem?_eq_getElem hsv_lt
          rw [hhist', hget] at he; cases he
          exact Nat.lt_succ_of_lt (hinv.wf.hist_valid opId hsv_lt).2.1
        cases isRec <;> simp only [Alg3ProcInv, hst_p, alg3MkStatus_false, alg3MkStatus_true] <;>
          exact ⟨alg3_readKey_lift hprev_r (fun _ hm _ => hm) id rfl (by rw [htime']; exact Nat.le_succ _),
            by simp only [Function.update_self]; exact hinv_lt,
            by simp only [Function.update_self, htime']; exact le_rfl,
            fun _ => by rw [hloc_p]; exact Nat.zero_le _, fun _ hk => False.elim (by omega)⟩
      · exact alg3_procInv_lift_ne hinv.wf (hinv.proc_inv q) htime'
          (by rw [hcmn]; exact Function.update_of_ne hqp _ _)
          (by rw [hcmn]; exact Function.update_of_ne hqp _ _)
          (by rw [hsh']) (fun _ ht => by simp only [ht, ↓reduceIte]) rfl
          (Function.update_of_ne hqp _ _) rfl
          (fun _ _ _ hm _ => hm) (fun _ _ hn => hn) (fun _ _ _ => by rw [hhist'])
  | rScan idx =>
      dsimp only [alg3OpStep] at hcmn
      by_cases hidx : idx < N
      · simp only [hidx, ↓reduceDIte] at hcmn
        have htime' : st'.time = st.time + 1 := by rw [hcmn]
        have hsh' : st'.cfg.shared = st.cfg.shared := by rw [hcmn]
        have hhist' : st'.hist = st.hist := by rw [hcmn]
        have hst_p : st'.cfg.status p = alg3MkStatus isRec .read opId (.rScan (idx + 1)) := by
          rw [hcmn]; exact Function.update_self p _ _
        have hloc_p : st'.cfg.localVar p = { st.cfg.localVar p with
            c2 := Function.update (st.cfg.localVar p).c2 ⟨idx, hidx⟩ (st.cfg.shared ⟨idx, hidx⟩) } := by
          rw [hcmn]; exact Function.update_self p _ _
        let g' : Alg3Ghost N :=
          { lin := g.lin, shAt := fun t => if t ≤ st.time then g.shAt t else st'.cfg.shared,
            c2Start := g.c2Start,
            c2Times := Function.update g.c2Times p (Function.update (g.c2Times p) ⟨idx, hidx⟩ st.time),
            curKey := g.curKey }
        refine ⟨g', alg3Inv_sameMem_core hinv hwf' htime' hsh' hhist' (fun q => ?_)⟩
        by_cases hqp : q = p
        · subst hqp
          rcases hprev_r with ⟨hk1, hlt1, hle1, hc1_le, hc2_lt⟩
          have hfin : ∀ k : Fin N, k.val < idx + 1 →
              g'.c2Start q ≤ g'.c2Times q k ∧ g'.c2Times q k < st.time + 1 ∧
              (st'.cfg.localVar q).c2 k = g'.shAt (g'.c2Times q k) k := by
            intro k hk
            rw [hloc_p]
            by_cases hke : k.val = idx
            · have hkf : k = ⟨idx, hidx⟩ := Fin.ext hke
              subst hkf
              dsimp only [g']; simp only [Function.update_self]
              refine ⟨hle1, Nat.lt_succ_self st.time, ?_⟩
              simp [hinv.shAt_cur]
            · have hne : k ≠ ⟨idx, hidx⟩ := fun h => by rw [h] at hke; exact hke rfl
              rcases hc2_lt k (by omega) with ⟨ha, hb, hc⟩
              have hc2k : g'.c2Times q k = g.c2Times q k := by
                dsimp only [g']; erw [Function.update_self, Function.update_of_ne hne]
              rw [hc2k]; dsimp only [g']
              simp only [Nat.le_of_lt hb, ↓reduceIte, Function.update_of_ne hne]
              exact ⟨ha, Nat.lt_succ_of_lt hb, hc⟩
          cases isRec <;> simp only [Alg3ProcInv, hst_p, alg3MkStatus_false, alg3MkStatus_true] <;>
            refine ⟨alg3_readKey_lift hk1 (fun _ hm _ => hm) id rfl (by rw [htime']; exact Nat.le_succ _),
              by rw [hhist']; exact hlt1, by rw [htime']; exact Nat.le_succ_of_le hle1,
              fun k => ?_, fun k hk => by simpa only [g', htime'] using hfin k hk⟩ <;>
            (rw [hloc_p]; simp only [hle1, ↓reduceIte]; exact hc1_le k)
        · exact alg3_procInv_lift_ne hinv.wf (hinv.proc_inv q) htime'
            (by rw [hcmn]; exact Function.update_of_ne hqp _ _)
            (by rw [hcmn]; exact Function.update_of_ne hqp _ _)
            (by rw [hsh']) (fun _ ht => by simp only [ht, ↓reduceIte]) rfl rfl
            (Function.update_of_ne hqp _ _)
            (fun _ _ _ hm _ => hm) (fun _ _ hn => hn) (fun _ _ _ => by rw [hhist'])
      · simp only [hidx, ↓reduceDIte] at hcmn
        have hnot_lt : ¬ idx < N := hidx
        have hge : N ≤ idx := by omega
        by_cases hall : (List.finRange N).all
            (fun k => (st.cfg.localVar p).c1 k == (st.cfg.localVar p).c2 k) = true
        · simp only [hall, ↓reduceIte] at hcmn; subst hcmn
          rcases hprev_r with ⟨_, hlt1, hle1, hc1_le, hc2_lt⟩
          have hsqueeze : ∀ k : Fin N, (st.cfg.localVar p).c2 k = g.shAt (g.c2Start p) k := by
            intro k
            have hk := hc2_lt k (Nat.lt_of_lt_of_le k.isLt hge)
            have hc1eq : (st.cfg.localVar p).c1 k = (st.cfg.localVar p).c2 k := by
              rw [List.all_eq_true] at hall
              exact beq_iff_eq.1 (hall k (List.mem_finRange k))
            have hmono := hinv.shAt_mono (g.c2Start p) (g.c2Times p k) hk.1 (Nat.le_of_lt hk.2.1) k
            have hc1' := hc1_le k
            rw [hc1eq] at hc1'
            omega
          have hfold_eq : foldMax (st.cfg.localVar p).c2 = foldMax (g.shAt (g.c2Start p)) := by
            congr 1; funext k; exact hsqueeze k
          let l_er := eraseById opId g.lin
          let item : KeyedLinItem MaxRegOp MaxRegResp :=
            ⟨(g.c2Start p, 0, opId), opId, .read, .readVal (foldMax (st.cfg.localVar p).c2)⟩
          let lin' := insertKeyed item l_er
          let shAt' := fun t => if t ≤ st.time then g.shAt t else st.cfg.shared
          have hr_op : ∀ x ∈ g.lin, x.id = opId → x.op = .read := by
            intro x hx hid_x
            have ⟨hlt_x, hx_op, _⟩ := hinv.lin_items x hx
            have hg1 : (st.hist[x.id]?).map OpHistEntry.op = some x.op := by
              rw [List.getElem?_eq_getElem hlt_x]; simp [hx_op]; rfl
            have hg2 : (st.hist[opId]?).map OpHistEntry.op = some .read := by
              rw [List.getElem?_eq_getElem hsv_lt]; simp [hsv_e.1]
            rw [hid_x, hg2] at hg1
            exact (Option.some.inj hg1).symm
          have huniq : ∀ y ∈ l_er, y.key ≠ item.key := by
            intro y hy heq
            rw [mem_eraseById_iff] at hy
            rcases hinv.lin_keys y hy.1 with ⟨_, h21, h22⟩ | ⟨_, _, h21, _⟩
            · have : y.key.2.2 = item.key.2.2 := by rw [heq]
              simp only [item] at this; exact hy.2 (h22.symm.trans this)
            · have : y.key.2.1 = item.key.2.1 := by rw [heq]
              simp only [item] at this; omega
          have hresp_val : item.resp = .readVal
              (maxRegFold 0 (l_er.filter fun y => LinKey.lt y.key item.key)) := by
            rw [filter_eraseById, maxRegFold_erase_read 0 opId _ (fun y hy =>
              hr_op y (List.mem_filter.1 hy).1)]
            dsimp only [item]
            rw [hinv.lin_fold_before (g.c2Start p) opId hle1, hfold_eq]
          have hsort_er : KeyedSorted l_er := eraseById_sorted opId hinv.lin_sorted
          have hsort' : KeyedSorted lin' := insertKeyed_sorted item hsort_er huniq
          have hnodup' : (lin'.map KeyedLinItem.id).Nodup :=
            id_nodup_insertKeyed_erase item g.lin hinv.lin_nodup
          have hstep_er : MaxRegSeqStepOK 0 l_er :=
            maxRegSeqStepOK_erase_read 0 opId g.lin hinv.lin_stepOK hr_op
          have hstep_ins := maxRegSeqStepOK_insert_read 0 item rfl l_er hsort_er huniq hstep_er
            hresp_val
          have hlin_keys : ∀ x ∈ lin',
              (x.op = .read ∧ x.key.2.1 = 0 ∧ x.key.2.2 = x.id) ∨
              (∃ v, x.op = .writeMax v ∧ x.key.2.1 = 1 ∧ x.key.2.2 = x.id ∧ x.resp = .ack) := by
            intro x hx
            rw [mem_insertKeyed_iff] at hx
            rcases hx with rfl | hx_er
            · exact Or.inl ⟨rfl, rfl, rfl⟩
            · exact hinv.lin_keys x ((mem_eraseById_iff opId x g.lin).1 hx_er).1
          have hsh_cur : shAt' (st.time + 1) = st.cfg.shared := by
            simp only [shAt', show ¬ st.time + 1 ≤ st.time from by omega, ↓reduceIte]; rfl
          have hsh_mono : ∀ t₁ t₂, t₁ ≤ t₂ → t₂ ≤ st.time + 1 → ∀ k : Fin N,
              shAt' t₁ k ≤ shAt' t₂ k := by
            intro t₁ t₂ h12 h2t k
            by_cases ht1 : t₁ ≤ st.time <;> by_cases ht2 : t₂ ≤ st.time
            · simp only [shAt', ht1, ht2, ↓reduceIte]; exact hinv.shAt_mono t₁ t₂ h12 ht2 k
            · simp only [shAt', ht1, ht2, ↓reduceIte]
              rw [← hinv.shAt_cur]; exact hinv.shAt_mono t₁ st.time ht1 le_rfl k
            · omega
            · simp only [shAt', ht1, ht2, ↓reduceIte]; exact le_rfl
          have hlin_fold : ∀ t u, t ≤ st.time + 1 →
              maxRegFold 0 (lin'.filter fun y => LinKey.lt y.key (t, 0, u)) =
                foldMax (shAt' t) := by
            intro t u ht
            rw [hstep_ins.2, filter_eraseById, maxRegFold_erase_read 0 opId _ (fun y hy =>
              hr_op y (List.mem_filter.1 hy).1)]
            by_cases ht_le : t ≤ st.time
            · simp only [shAt', ht_le, ↓reduceIte]; exact hinv.lin_fold_before t u ht_le
            · simp only [shAt', ht_le, ↓reduceIte]
              rw [← hinv.shAt_cur, ← hinv.lin_fold_before st.time u le_rfl]
              congr 1; apply List.filter_congr; intro y hy
              have hy_lt := (hinv.lin_items y hy).2.2.2.1
              rw [(linKey_lt_iff _ _).2 (Or.inl (by omega)), (linKey_lt_iff _ _).2 (Or.inl hy_lt)]
          refine ⟨{ g with
              lin := lin', shAt := shAt',
              curKey := Function.update g.curKey p (some item.key) },
            ⟨hwf', hsort', hnodup', hstep_ins.1, hlin_keys, hsh_cur, hsh_mono, hlin_fold,
              ?_, ?_, hinv.hist_fail, hinv.hist_incomplete, ?_⟩⟩
          · intro x hx
            rw [mem_insertKeyed_iff] at hx
            rcases hx with rfl | hx_er
            · refine ⟨hsv_lt, hsv_e.1, ?_, by dsimp only [item]; exact Nat.lt_succ_of_le hle1,
                  fun et het => ?_⟩
              · exact hlt1 st.hist[opId] (List.getElem?_eq_getElem hsv_lt)
              · rw [hsv_e.2] at het; cases het
            · rcases hinv.lin_items x ((mem_eraseById_iff opId x g.lin).1 hx_er).1 with
                ⟨hx_lt, hx_op, hx_inv, hx_t, hx_end⟩
              exact ⟨hx_lt, hx_op, hx_inv, Nat.lt_succ_of_lt hx_t, hx_end⟩
          · intro i hi r hout
            rcases hinv.hist_ok i hi r hout with ⟨x, hx, hid_x, hr_x⟩
            have hne_op : i ≠ opId := by
              intro heq; subst heq
              have := hinv.hist_incomplete i hi hsv_e.2
              rw [this] at hout; cases hout
            refine ⟨x, (mem_insertKeyed_iff item x l_er).2 (Or.inr
              ((mem_eraseById_iff opId x g.lin).2 ⟨hx, hid_x ▸ hne_op⟩)), hid_x, hr_x⟩
          · intro q
            by_cases hqp : q = p
            · subst hqp
              cases isRec
              · simp only [Alg3ProcInv, alg3MkStatus_false]
                dsimp only [alg3MaxReg]; erw [Function.update_self]
                exact ⟨g.c2Start q, item, by simp only [Function.update_self]; rfl,
                  (mem_insertKeyed_iff item item l_er).2 (Or.inl rfl),
                  rfl, rfl, rfl, by erw [Function.update_self], Nat.lt_succ_of_le hle1⟩
              · simp only [Alg3ProcInv, alg3MkStatus_true]
                dsimp only [alg3MaxReg]; erw [Function.update_self]
                exact ⟨g.c2Start q, item, by simp only [Function.update_self]; rfl,
                  (mem_insertKeyed_iff item item l_er).2 (Or.inl rfl),
                  rfl, rfl, rfl, by erw [Function.update_self], Nat.lt_succ_of_le hle1⟩
            · refine alg3_procInv_lift_ne hinv.wf (hinv.proc_inv q) rfl
                (by exact Function.update_of_ne hqp _ _)
                (by exact Function.update_of_ne hqp _ _)
                rfl (fun _ ht => by simp only [shAt', ht, ↓reduceIte])
                (Function.update_of_ne hqp _ _) rfl rfl ?_ ?_ (fun _ _ _ => rfl)
              · intro qid hqid x hx hx_id
                have hne : qid ≠ opId := fun h => hqp (alg3_opId?_inj hinv.wf (h ▸ hqid) hid)
                exact (mem_insertKeyed_iff item x l_er).2 (Or.inr
                  ((mem_eraseById_iff opId x g.lin).2 ⟨hx, hx_id ▸ hne⟩))
              · intro qid hqid hn hmem_id
                have hne : qid ≠ opId := fun h => hqp (alg3_opId?_inj hinv.wf (h ▸ hqid) hid)
                simp only [List.mem_map] at hmem_id
                rcases hmem_id with ⟨x, hx, rfl⟩
                rw [mem_insertKeyed_iff] at hx
                rcases hx with rfl | hx_er
                · exact hne rfl
                · exact hn (List.mem_map_of_mem ((mem_eraseById_iff opId x g.lin).1 hx_er).1)
        · have hallf : (List.finRange N).all
              (fun k => (st.cfg.localVar p).c1 k == (st.cfg.localVar p).c2 k) = false :=
            Bool.eq_false_iff.2 hall
          simp only [hallf, Bool.false_eq_true, ↓reduceIte] at hcmn; subst hcmn
          rcases hprev_r with ⟨hk1, hlt1, hle1, _, hc2_lt⟩
          let g' : Alg3Ghost N :=
            { lin := g.lin, shAt := fun t => if t ≤ st.time then g.shAt t else st.cfg.shared,
              c2Start := Function.update g.c2Start p (st.time + 1),
              c2Times := g.c2Times, curKey := g.curKey }
          refine ⟨g', alg3Inv_sameMem_core hinv hwf' rfl rfl rfl (fun q => ?_)⟩
          by_cases hqp : q = p
          · subst hqp
            have hc1_new : ∀ k : Fin N, (st.cfg.localVar q).c2 k ≤ st.cfg.shared k := by
              intro k
              rcases hc2_lt k (Nat.lt_of_lt_of_le k.isLt hge) with ⟨_, hb, hv⟩
              rw [hv, ← hinv.shAt_cur]
              exact hinv.shAt_mono (g.c2Times q k) st.time (Nat.le_of_lt hb) le_rfl k
            have hlt_new : alg3InvTimeLt st.hist opId (st.time + 1) := by
              intro e he; exact Nat.lt_trans (hlt1 e he) (by omega)
            have hnot_le : ¬ st.time + 1 ≤ st.time := by omega
            cases isRec
            · simp only [Alg3ProcInv]; dsimp only [alg3MaxReg]
              erw [Function.update_self]; simp only [alg3MkStatus, Bool.false_eq_true, ↓reduceIte]
              exact ⟨alg3_readKey_lift hk1 (fun _ hm _ => hm) id rfl (Nat.le_succ _),
                by simp only [Function.update_self]; exact hlt_new,
                by simp only [Function.update_self]; exact le_rfl,
                fun k => by
                  erw [Function.update_self]; simp only [Function.update_self, hnot_le, ↓reduceIte]; exact hc1_new k,
                fun _ hk => False.elim (by omega)⟩
            · simp only [Alg3ProcInv]; dsimp only [alg3MaxReg]
              erw [Function.update_self]; simp only [alg3MkStatus, ↓reduceIte]
              exact ⟨alg3_readKey_lift hk1 (fun _ hm _ => hm) id rfl (Nat.le_succ _),
                by simp only [Function.update_self]; exact hlt_new,
                by simp only [Function.update_self]; exact le_rfl,
                fun k => by
                  erw [Function.update_self]; simp only [Function.update_self, hnot_le, ↓reduceIte]; exact hc1_new k,
                fun _ hk => False.elim (by omega)⟩
          · exact alg3_procInv_lift_ne hinv.wf (hinv.proc_inv q) rfl
              (by dsimp only [alg3MaxReg]; erw [Function.update_of_ne hqp])
              (by dsimp only [alg3MaxReg]; erw [Function.update_of_ne hqp])
              rfl (fun _ ht => by simp only [ht, ↓reduceIte]) rfl
              (Function.update_of_ne hqp _ _) rfl
              (fun _ _ _ hm _ => hm) (fun _ _ hn => hn) (fun _ _ _ => rfl)
  | rDone =>
      dsimp only [alg3OpStep] at hcmn; subst hcmn
      rcases hprev_r with ⟨t_lin, item, _, hmem, hitemid, hitemkey, _, hitemresp, htlt⟩
      have hst_e : st.hist[opId]? = some st.hist[opId] := List.getElem?_eq_getElem hsv_lt
      refine ⟨_, alg3Inv_ret (resp := .readVal (st.cfg.localVar p).res) hinv hwf' hid hsv_lt rfl
        rfl (fun _ _ => rfl) (by exact Function.update_self p _ _)
        (fun q hqp => by exact Function.update_of_ne hqp _ _)
        (by rw [hst_e]; rfl) hmem hitemid hitemkey hitemresp htlt⟩
  | wWrite | wDone => exact False.elim hprev_r

private theorem alg3Inv_reachable (N : ℕ) {st : ExecState (alg3MaxReg N)}
    (hreach : Reachable (alg3MaxReg N) st) :
    ∃ g : Alg3Ghost N, Alg3Inv st g := by
  rcases hreach with ⟨s, hs⟩
  have hgen : ∀ (s' : List (SchedEvent N MaxRegOp Unit)) (st₀ : ExecState (alg3MaxReg N)),
      (∃ g₀, Alg3Inv st₀ g₀) → runSched (alg3MaxReg N) st₀ s' = some st →
      ∃ g, Alg3Inv st g := by
    intro s'
    induction s' with
    | nil =>
        intro st₀ hg₀ hrun
        simp only [runSched, Option.some.injEq] at hrun; subst hrun; exact hg₀
    | cons ev rest ih =>
        intro st₀ ⟨g₀, hg₀⟩ hrun
        simp only [runSched] at hrun
        cases hev : execEvent (alg3MaxReg N) st₀ ev with
        | none => rw [hev] at hrun; cases hrun
        | some st₁ =>
            rw [hev] at hrun
            refine ih st₁ ?_ hrun
            have hwf₁ := execEvent_wellFormed hg₀.wf hev
            cases ev with
            | inv p op arg =>
                cases arg
                exact ⟨_, alg3Inv_inv hg₀ hev⟩
            | crash => exact ⟨_, alg3Inv_crash hg₀ hev⟩
            | recover p => exact ⟨_, alg3Inv_recover hg₀ hev⟩
            | step p =>
                cases hsp : st₀.cfg.status p with
                | idle | crashed _ _ _ => simp [execEvent, hsp] at hev
                | running op arg opId pc =>
                    cases arg; cases op with
                    | writeMax v =>
                        exact alg3Inv_step_write (isRec := false) hg₀ hwf₁
                          (by rw [hsp]; rfl) hev
                    | read =>
                        exact alg3Inv_step_read (isRec := false) hg₀ hwf₁
                          (by rw [hsp]; rfl) hev
                | recovering op arg opId pc =>
                    cases arg; cases op with
                    | writeMax v =>
                        exact alg3Inv_step_write (isRec := true) hg₀ hwf₁
                          (by rw [hsp]; rfl) hev
                    | read =>
                        exact alg3Inv_step_read (isRec := true) hg₀ hwf₁
                          (by rw [hsp]; rfl) hev
  exact hgen s (initExecState (alg3MaxReg N)) ⟨_, alg3Inv_init N⟩ hs

/-- `alg3MaxReg N` is durably linearizable and detectable (`DLinAndDetectable`, `[BBHR20-E3]`). -/
theorem alg3_dlin_and_detectable (N : ℕ) : DLinAndDetectable (alg3MaxReg N) := by
  intro st hreach
  rcases alg3Inv_reachable N hreach with ⟨g, hinv⟩
  refine ⟨g.lin.map KeyedLinItem.id, hinv.lin_nodup,
    fun _ hm => let ⟨_, hmem, hid⟩ := List.mem_map.1 hm; hid ▸ (hinv.lin_items _ hmem).1, ?_, ?_⟩
  · intro i
    cases hout : st.hist[i].outcome with
    | none => trivial
    | some out =>
        have hout' : st.hist[i.1].outcome = some out := hout
        cases out with
        | fail => exact False.elim (hinv.hist_fail i.1 i.isLt hout')
        | ok r =>
            rcases hinv.hist_ok i.1 i.isLt r hout' with ⟨item, hmem, hid, hresp⟩
            have hseq := seqEval_keyed_correct
              (fun j => match st.hist[j]? with | some e => e.op | none => st.hist[i].op)
              g.lin maxRegAbsObj.init
              (fun x hx => by
                have ⟨hlt, hop, _⟩ := hinv.lin_items x hx
                simp [List.getElem?_eq_getElem hlt, hop])
              (fun j hj => maxRegSeqStepOK_to_take maxRegAbsObj.init g.lin hinv.lin_stepOK j hj)
              item hmem
            rw [hid, hresp] at hseq
            dsimp only
            convert hseq <;> first | rfl | (rename_i j; cases st.hist[j]? <;> rfl)
  · intro a b ha hb hab h₁ h₂ ⟨et, het, hle⟩
    have ha' : a < g.lin.length := by simpa using ha
    have hb' : b < g.lin.length := by simpa using hb
    have ⟨_, _, hinv_lt, _⟩ := hinv.lin_items g.lin[a] (List.getElem_mem ha')
    have ⟨_, _, _, _, hend_fn⟩ := hinv.lin_items g.lin[b] (List.getElem_mem hb')
    have hkey_le := keyedSorted_lt_fst_of_idx_lt hinv.lin_sorted ha' hb' hab
    have hlt_et := (hend_fn et (by
      simpa [(List.getElem_map _ : (g.lin.map KeyedLinItem.id)[b] = g.lin[b].id)] using het)).1
    have hle' : et ≤ st.hist[g.lin[a].id].invTime := by
      simpa [(List.getElem_map _ : (g.lin.map KeyedLinItem.id)[a] = g.lin[a].id)] using hle
    omega

end Alg3DLin

end PNP.BenBaruchHR20MaxRegisterTheorem
