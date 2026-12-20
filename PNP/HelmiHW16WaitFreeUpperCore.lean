/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.HelmiHW16WaitFreeAtomicCore

/-!
# Wait-Free Adaptive Renaming Bounded MWMR Upper Bound & Erratum (Helmi-Higham-Woelfel 2014/2016)

This module completes the formalization of Section 5 (Section 5.2, Algorithms 2 and 3, Lemmas
5.12-5.16, Theorem 5.1, Corollary 5.1, and the published Algorithm 2 Line 8 duplicate-name erratum
witness) of:

- Maryam Helmi, Lisa Higham, and Philipp Woelfel,
  *"Space Bounds for Adaptive Renaming"*,
  *DISC 2014* (`doi:10.1007/978-3-662-45174-8_21`), full version `arXiv:1603.04067v6`.

## Main Results

1. **Repaired Bounded-Register Wait-Free Algorithms 2 and 3 (Section 1):**
   - `WFRegVal`, `WFRegBuf`, `WFMWMRState`, `wfMWMRAlg`: concrete deterministic `SharedMemAlg`
     over `b >= 2` bounded MWMR registers implementing Algorithms 2 and 3 with `\cup S` restored
     on Algorithm 2 Line 8.
   - `wfMWMR_stamp_fresh` and `wfMWMR_double_collect_no_write`: monotonic per-writer sequence
     stamps guarantee that consecutive identical collects linearize to an atomic register view.
   - `wfMWMR_linearize_sim`: simulation to atomic-scan Algorithm 1 (`HelmiHW16WaitFreeAtomicCore`),
     giving bounded register sequence numbers (`seq <= totalWriteBound b`), name uniqueness, and
     abort soundness (Lemma 5.12).
   - `wfMWMR_scan_read_bound` and `wfMWMR_stepBounded_waitFree`: Lemmas 5.13-5.16 establishing
     `IsStepBoundedWaitFree` with `<= wfTotalStepBound b <= 31 * b^10 * (Nat.log2 b + 1)^2` steps.
   - `theorem_5_1_waitFree_bounded_mwmr` and `corollary_5_1_waitFree_quadratic`:
     `(b - 1)`-bounded `(k(k + 1)/2)`-adaptive renaming from `b` bounded registers, and
     `(3 * k^2) / 2`-adaptive renaming from `ceilSqrt n + 1` bounded registers.
2. **Published Algorithm 2 Line 8 Erratum Witness (Section 2):**
   - `pubWFMWMRAlg` and `erratum_alg2_line8_dup_name_ce`: reachable 30-step `b = 3, n = 2`
     execution of published Algorithm 2 (omitting `\cup S` on Line 8) in which both distinct
     processes `p = 1` and `q = 0` return the duplicate name `1`, refuting `IsRenamingSpec`.
-/

set_option autoImplicit false

namespace PNP.HelmiHW16WaitFreeUpperCore

open PNP.HelmiHW16RenamingModelCore
open PNP.HelmiHW16WaitFreeAtomicCore

/-! ## Section 1: Repaired Bounded-Register Algorithms 2 and 3, Theorem 5.1, and Corollary 5.1 -/

/-- Bounded MWMR register value `(set, writer, seq)` stored by Algorithms 2 and 3. -/
structure WFRegVal (n : Nat) where
  -- Participating process set written to the register.
  set : NatSet
  -- Writer process identifier (`none` initially, `some p` after any write).
  writer : Option (Fin n)
  -- Per-writer write sequence counter (`0` initially, `1 .. totalWriteBound b` after writes).
  seq : Nat

/-- Non-transporting decidable equality on `WFRegVal n`. -/
instance {n : Nat} : DecidableEq (WFRegVal n) := fun a b =>
  match decEq a.set b.set, decEq a.writer b.writer, decEq a.seq b.seq with
  | isTrue h1, isTrue h2, isTrue h3 =>
    isTrue (by cases a; cases b; cases h1; cases h2; cases h3; rfl)
  | isFalse h, _, _ => isFalse (fun heq => h (by cases heq; rfl))
  | _, isFalse h, _ => isFalse (fun heq => h (by cases heq; rfl))
  | _, _, isFalse h => isFalse (fun heq => h (by cases heq; rfl))

/-- Initial register value `(empty, none, 0)` (Figure 2, Section 5.2). -/
def initWFRegVal {n : Nat} : WFRegVal n := WFRegVal.mk NatSet.empty none 0

/-- Local array of `b` register snapshots collected during `newScan`. -/
structure WFRegBuf (n b : Nat) where
  -- Collected register value at index `j : Fin b`.
  get : Fin b -> WFRegVal n

/-- Extensionality for `WFRegBuf`. -/
theorem WFRegBuf.ext {n b : Nat} {u v : WFRegBuf n b}
    (h : forall j : Fin b, u.get j = v.get j) : u = v := by
  cases u; cases v; congr; exact funext h

/-- Decidable equality on `WFRegBuf n b` via finite enumeration of `Fin b`. -/
instance {n b : Nat} : DecidableEq (WFRegBuf n b) := fun u v =>
  if h : (List.finRange b).all (fun j => decide (u.get j = v.get j)) = true then
    isTrue (WFRegBuf.ext (fun j =>
      of_decide_eq_true (List.all_eq_true.mp h j (List.mem_finRange j))))
  else
    isFalse (fun heq => h (List.all_eq_true.mpr (fun j _ => by
      subst heq; exact decide_eq_true rfl)))

/-- Initial empty collect buffer filled with `initWFRegVal`. -/
def WFRegBuf.empty {n b : Nat} : WFRegBuf n b := WFRegBuf.mk (fun _ => initWFRegVal)

/-- Update entry `j` of a `WFRegBuf` to `v`. -/
def WFRegBuf.set {n b : Nat} (buf : WFRegBuf n b) (j : Fin b) (v : WFRegVal n) : WFRegBuf n b :=
  WFRegBuf.mk (updateFn buf.get j v)

/-- Local process state for concrete MWMR Algorithms 2 and 3. -/
inductive WFMWMRState (n b : Nat) where
  -- Process has not yet invoked `getName()`.
  | idle
  -- Process is poised to write `(S, some p, seq + 1)` into `R[pos]`.
  | poisedWrite (S : NatSet) (pos : Fin b) (seq : Nat)
  -- Process is inside `newScan(S)` after write `seq`, with local `sScan`, previous collect `prev`,
  -- next register index `idx`, and in-progress collect buffer `cur`.
  | scan (S : NatSet) (pos : Fin b) (seq : Nat) (sScan : NatSet)
      (prev : Option (WFRegBuf n b)) (idx : Fin b) (cur : WFRegBuf n b)
  -- Process has completed `getName()` and owns name `ret`.
  | done (ret : Nat) (seq : Nat)

/-- Monotonic per-process write sequence counter carried by `WFMWMRState`. -/
def WFMWMRState.seqOf {n b : Nat} : WFMWMRState n b -> Nat
  | WFMWMRState.idle => 0
  | WFMWMRState.poisedWrite _ _ seq => seq
  | WFMWMRState.scan _ _ seq _ _ _ _ => seq
  | WFMWMRState.done _ seq => seq

/-- Operational phase of a process in `wfMWMRAlg`. -/
def wfMWMRPhase {n b : Nat} : WFMWMRState n b -> ProcPhase
  | WFMWMRState.idle => ProcPhase.idle
  | WFMWMRState.done ret _ => ProcPhase.ownsName ret
  | _ => ProcPhase.inGetName

/-- Convert an `applyWFScan` outcome into the next `WFMWMRState` after a clean double-collect. -/
def wfMWMRFromAtomScan {n b : Nat} (hb : 0 < b) (p : Fin n) (S : NatSet) (pos : Fin b)
    (seq : Nat) (view : Fin b -> NatSet) : WFMWMRState n b :=
  match applyWFScan hb p S pos view with
  | WFAtomState.done _ ret => WFMWMRState.done ret seq
  | WFAtomState.poisedWrite S' pos' => WFMWMRState.poisedWrite S' pos' seq
  | _ => WFMWMRState.poisedWrite S pos seq

/-- Next atomic step poised by process `p` in repaired Algorithms 2 and 3 (restoring `\cup S` on
Algorithm 2 Line 8 via `applyWFScan`). -/
def wfMWMRAction {n b : Nat} (hb : 0 < b) (p : Fin n) :
    WFMWMRState n b -> StepAction b (WFMWMRState n b) (WFRegVal n) Unit
  | WFMWMRState.idle =>
    StepAction.invokeGetName (fun _ =>
      WFMWMRState.poisedWrite (NatSet.singleton p.val) (Fin.mk 0 hb) 0)
  | WFMWMRState.poisedWrite S pos seq =>
    StepAction.writeReg pos (WFRegVal.mk S (some p) (seq + 1)) (fun _ =>
      WFMWMRState.scan S pos (seq + 1) S none (Fin.mk 0 hb) WFRegBuf.empty)
  | WFMWMRState.scan S pos seq sScan prev idx cur =>
    StepAction.readReg idx (fun v _ =>
      let cur' := cur.set idx v
      if h : idx.val + 1 < b then
        WFMWMRState.scan S pos seq sScan prev (Fin.mk (idx.val + 1) h) cur'
      else
        let sScan' := (unionRegs (fun j => (cur'.get j).set)).union sScan
        if b <= sScan'.card then
          WFMWMRState.done (b * (b - 1) / 2 + p.val + 1) seq
        else
          match prev with
          | some prevBuf =>
            if prevBuf = cur' then
              wfMWMRFromAtomScan hb p S pos seq (fun j => (cur'.get j).set)
            else
              WFMWMRState.scan S pos seq sScan' (some cur') (Fin.mk 0 hb) WFRegBuf.empty
          | none =>
            WFMWMRState.scan S pos seq sScan' (some cur') (Fin.mk 0 hb) WFRegBuf.empty)
  | WFMWMRState.done _ _ => StepAction.halt

/-- Concrete deterministic `SharedMemAlg` implementing repaired wait-free Algorithms 2 and 3 over
`b` bounded MWMR registers. -/
def wfMWMRAlg (n b : Nat) (hb : 0 < b) :
    SharedMemAlg n b (WFMWMRState n b) (WFRegVal n) Unit where
  initState := fun _ => WFMWMRState.idle
  initReg := fun _ => initWFRegVal
  phase := wfMWMRPhase
  action := wfMWMRAction hb
  init_idle := fun _ => rfl
  idle_action := fun _ s hs => by
    cases s with
    | idle => exact Exists.intro _ rfl
    | poisedWrite _ _ _ => cases hs
    | scan _ _ _ _ _ _ _ => cases hs
    | done _ _ => cases hs
  invokeGetName_phase := fun _ s next tau hact => by
    cases s with
    | idle => dsimp only [wfMWMRAction] at hact; injection hact with hn; rw [<- hn]; exact Or.inl rfl
    | poisedWrite _ _ _ => cases hact
    | scan _ _ _ _ _ _ _ => cases hact
    | done _ _ => cases hact
  inGetName_action := fun _ s hs => by
    cases s with
    | idle => cases hs
    | poisedWrite _ _ _ => exact Or.inr (Exists.intro _ (Exists.intro _ (Exists.intro _ rfl)))
    | scan _ _ _ _ _ _ _ => exact Or.inl (Exists.intro _ (Exists.intro _ rfl))
    | done _ _ => cases hs
  inGetName_read_phase := fun _ s _ next v tau hs hact => by
    cases s with
    | idle => cases hs
    | poisedWrite _ _ _ => cases hact
    | done _ _ => cases hs
    | scan S pos seq sScan prev idx cur =>
      dsimp only [wfMWMRAction] at hact; injection hact with _ hn; rw [<- hn]
      dsimp only
      by_cases hlt : idx.val + 1 < b
      . simp only [hlt, dite_true]; exact Or.inl rfl
      . simp only [hlt, dite_false]
        by_cases hab : b <= ((unionRegs (fun j => ((cur.set idx v).get j).set)).union sScan).card
        . simp only [hab, ite_true]; exact Or.inr (Exists.intro _ rfl)
        . simp only [hab, ite_false]
          cases prev with
          | none => exact Or.inl rfl
          | some prevBuf =>
            by_cases heq : prevBuf = cur.set idx v
            . simp only [heq, ite_true]; dsimp only [wfMWMRFromAtomScan]
              cases applyWFScan hb _ S pos (fun j => ((cur.set idx v).get j).set) with
              | done _ ret => exact Or.inr (Exists.intro ret rfl)
              | poisedWrite _ _ => exact Or.inl rfl
              | idle => exact Or.inl rfl
              | poisedScan _ _ => exact Or.inl rfl
            . simp only [heq, ite_false]; exact Or.inl rfl
  inGetName_write_phase := fun _ s _ _ next tau hs hact => by
    cases s with
    | idle => cases hs
    | scan _ _ _ _ _ _ _ => cases hact
    | done _ _ => cases hs
    | poisedWrite _ _ _ =>
      dsimp only [wfMWMRAction] at hact; injection hact with _ _ hn; rw [<- hn]
      exact Or.inl rfl
  ownsName_action := fun _ s _ hs => by
    cases s with
    | idle => cases hs
    | poisedWrite _ _ _ => cases hs
    | scan _ _ _ _ _ _ _ => cases hs
    | done _ _ => exact Or.inl rfl
  invokeRelName_phase := fun _ s _ _ hact => by
    cases s <;> cases hact
  inRelName_action := fun _ s hs => by
    cases s <;> cases hs
  inRelName_read_phase := fun _ s _ _ _ _ hs _ => by
    cases s <;> cases hs
  inRelName_write_phase := fun _ s _ _ _ _ hs _ => by
    cases s <;> cases hs

/-- `wfMWMRAlg n b hb` is a one-shot algorithm. -/
theorem wfMWMRAlg_oneShot (n b : Nat) (hb : 0 < b) : IsOneShot (wfMWMRAlg n b hb) := by
  intro _ s _ hs
  cases s <;> cases hs
  rfl

/-- Configuration of `wfMWMRAlg` after the first `t` steps of concrete schedule `sigma`. -/
def wfMWMRCfgAt {n b : Nat} (hb : 0 < b) (sigma : Schedule n Unit) (t : Nat) :
    Config n b (WFMWMRState n b) (WFRegVal n) :=
  exec (wfMWMRAlg n b hb) (initCfg (wfMWMRAlg n b hb)) (sigma.take t)

/-- One-step recurrence for `wfMWMRCfgAt`. -/
theorem wfMWMRCfgAt_succ {n b : Nat} (hb : 0 < b) (sigma : Schedule n Unit) {t : Nat}
    (ht : t < sigma.length) :
    wfMWMRCfgAt hb sigma (t + 1) =
      stepCfg (wfMWMRAlg n b hb) (wfMWMRCfgAt hb sigma t) (sigma[t]'ht) := by
  unfold wfMWMRCfgAt
  rw [List.take_succ_eq_append_getElem ht, exec_append]
  rfl

/-- Sequence-counter monotonicity across one step of `wfMWMRAlg`. -/
theorem wfMWMR_seq_step_mono {n b : Nat} (hb : 0 < b)
    (C : Config n b (WFMWMRState n b) (WFRegVal n)) (st : Prod (Fin n) Unit) (q : Fin n) :
    (C.proc q).seqOf <= ((stepCfg (wfMWMRAlg n b hb) C st).proc q).seqOf := by
  by_cases hqp : q = st.1
  . subst hqp
    dsimp only [stepCfg, wfMWMRAlg]
    cases hst : C.proc st.1 with
    | idle => dsimp only [wfMWMRAction]; rw [updateFn_same]; exact Nat.le_refl 0
    | poisedWrite S pos seq => dsimp only [wfMWMRAction]; rw [updateFn_same]; exact Nat.le_succ seq
    | done ret seq => dsimp only [wfMWMRAction]; rw [hst]; exact Nat.le_refl seq
    | scan S pos seq sScan prev idx cur =>
      dsimp only [wfMWMRAction]; rw [updateFn_same]
      by_cases hlt : idx.val + 1 < b
      . simp only [hlt, dite_true]; exact Nat.le_refl seq
      . simp only [hlt, dite_false]
        by_cases hab : b <= ((unionRegs (fun j => ((cur.set idx (C.reg idx)).get j).set)).union sScan).card
        . simp only [hab, ite_true]; exact Nat.le_refl seq
        . simp only [hab, ite_false]
          cases prev with
          | none => exact Nat.le_refl seq
          | some prevBuf =>
            by_cases heq : prevBuf = cur.set idx (C.reg idx)
            . simp only [heq, ite_true]; dsimp only [wfMWMRFromAtomScan]
              cases applyWFScan hb st.1 S pos (fun j => ((cur.set idx (C.reg idx)).get j).set) <;>
                exact Nat.le_refl seq
            . simp only [heq, ite_false]; exact Nat.le_refl seq
  . rw [stepCfg_proc_other (wfMWMRAlg n b hb) C st hqp]; exact Nat.le_refl _

/-- Monotonicity of `seqOf` across schedule prefixes `t1 <= t2`. -/
theorem wfMWMR_seq_mono {n b : Nat} (hb : 0 < b) (sigma : Schedule n Unit) (q : Fin n)
    {t1 t2 : Nat} (hle : t1 <= t2) (ht2 : t2 <= sigma.length) :
    ((wfMWMRCfgAt hb sigma t1).proc q).seqOf <= ((wfMWMRCfgAt hb sigma t2).proc q).seqOf := by
  induction t2 with
  | zero =>
    have h0 : t1 = 0 := by omega
    subst h0; exact Nat.le_refl _
  | succ k ih =>
    by_cases heq : t1 = k + 1
    . subst heq; exact Nat.le_refl _
    . rw [wfMWMRCfgAt_succ hb sigma (by omega : k < sigma.length)]
      exact Nat.le_trans (ih (by omega) (by omega)) (wfMWMR_seq_step_mono hb _ _ q)

/-- Stamp freshness invariant: in every reachable configuration of `wfMWMRAlg`, any register
written by `q` carries `1 <= seq <= (C.proc q).seqOf`. -/
theorem wfMWMR_stamp_fresh {n b : Nat} (hb : 0 < b) (sigma : Schedule n Unit) :
    forall t : Nat, t <= sigma.length ->
      forall r : Fin b,
        match (wfMWMRCfgAt hb sigma t).reg r with
        | WFRegVal.mk _ none s => s = 0
        | WFRegVal.mk _ (some q) s => 1 <= s /\ s <= ((wfMWMRCfgAt hb sigma t).proc q).seqOf := by
  intro t ht
  induction t with
  | zero => intro _; rfl
  | succ k ih =>
    have hk : k < sigma.length := by omega
    have ihk := ih (by omega)
    intro r
    rw [wfMWMRCfgAt_succ hb sigma hk]
    let C := wfMWMRCfgAt hb sigma k
    let st := sigma[k]'hk
    have hprev : forall r' : Fin b,
        match C.reg r' with
        | WFRegVal.mk _ none s => s = 0
        | WFRegVal.mk _ (some q) s =>
          1 <= s /\ s <= ((stepCfg (wfMWMRAlg n b hb) C st).proc q).seqOf := by
      intro r'
      have hr := ihk r'
      cases hcr : C.reg r' with
      | mk set w s =>
        rw [hcr] at hr
        cases w with
        | none => exact hr
        | some q => exact And.intro hr.1 (Nat.le_trans hr.2 (wfMWMR_seq_step_mono hb C st q))
    cases hst : C.proc st.1 with
    | idle =>
      have hreg : (stepCfg (wfMWMRAlg n b hb) C st).reg r = C.reg r := by
        dsimp only [stepCfg, wfMWMRAlg]; rw [hst]; rfl
      rw [hreg]; exact hprev r
    | scan _ _ _ _ _ _ _ =>
      have hreg : (stepCfg (wfMWMRAlg n b hb) C st).reg r = C.reg r := by
        dsimp only [stepCfg, wfMWMRAlg]; rw [hst]; rfl
      rw [hreg]; exact hprev r
    | done _ _ =>
      have hreg : (stepCfg (wfMWMRAlg n b hb) C st).reg r = C.reg r := by
        dsimp only [stepCfg, wfMWMRAlg]; rw [hst]; rfl
      rw [hreg]; exact hprev r
    | poisedWrite S pos seq =>
      dsimp only [stepCfg, wfMWMRAlg]; rw [hst]; dsimp only [wfMWMRAction]
      by_cases hrp : r = pos
      . subst hrp; rw [updateFn_same]; dsimp only
        have hproc : (stepCfg (wfMWMRAlg n b hb) C st).proc st.1 =
            WFMWMRState.scan S r (seq + 1) S none (Fin.mk 0 hb) WFRegBuf.empty := by
          dsimp only [stepCfg, wfMWMRAlg]; rw [hst]; simp only [wfMWMRAction, updateFn_same]
        dsimp only [stepCfg, wfMWMRAlg] at hproc; rw [hst] at hproc; dsimp only [wfMWMRAction] at hproc
        rw [hproc]; exact And.intro (Nat.succ_pos seq) (Nat.le_refl (seq + 1))
      . rw [updateFn_other _ _ hrp]
        have hp := hprev r
        dsimp only [stepCfg, wfMWMRAlg] at hp; rw [hst] at hp; exact hp

/-- Double-collect no-write lemma: if register `r` holds the same stamped `WFRegVal` at `t1` and
`t2` (`t1 <= t2`), then no write modified `r` in `[t1, t2)`, so `C_k.reg r = C_{t1}.reg r` for
every `t1 <= k <= t2`. -/
theorem wfMWMR_double_collect_no_write {n b : Nat} (hb : 0 < b) (sigma : Schedule n Unit)
    {t1 k t2 : Nat} (h1 : t1 <= k) (h2 : k <= t2) (ht2 : t2 <= sigma.length) (r : Fin b)
    (heq : (wfMWMRCfgAt hb sigma t1).reg r = (wfMWMRCfgAt hb sigma t2).reg r) :
    (wfMWMRCfgAt hb sigma k).reg r = (wfMWMRCfgAt hb sigma t1).reg r := by
  have hno_write : forall (tw : Nat), t1 <= tw -> forall (htw2 : tw < t2),
      forall S seq, Not ((wfMWMRCfgAt hb sigma tw).proc (sigma[tw]'(by omega)).1 =
        WFMWMRState.poisedWrite S r seq) := by
    intro tw htw1 htw2 S seq hpw
    have htw_lt : tw < sigma.length := by omega
    let q := (sigma[tw]'htw_lt).1
    have hfresh1 := wfMWMR_stamp_fresh hb sigma t1 (by omega) r
    have hnext_reg : (wfMWMRCfgAt hb sigma (tw + 1)).reg r = WFRegVal.mk S (some q) (seq + 1) := by
      rw [wfMWMRCfgAt_succ hb sigma htw_lt]; dsimp only [stepCfg, wfMWMRAlg]; rw [hpw]
      dsimp only [wfMWMRAction]; exact updateFn_same _ _ _
    have hseq_gt : forall set0 w0 s0, (wfMWMRCfgAt hb sigma t1).reg r = WFRegVal.mk set0 w0 s0 ->
        w0 = some q -> s0 < seq + 1 := by
      intro set0 w0 s0 hreg hw0
      rw [hreg, hw0] at hfresh1
      have hm := wfMWMR_seq_mono hb sigma q htw1 (by omega)
      rw [hpw] at hm
      have hseq_le : ((wfMWMRCfgAt hb sigma t1).proc q).seqOf <= seq := hm
      omega
    have hnever_back : forall m, tw + 1 <= m -> m <= t2 ->
        Not ((wfMWMRCfgAt hb sigma m).reg r = (wfMWMRCfgAt hb sigma t1).reg r) := by
      intro m hm1 hm2
      induction m with
      | zero => omega
      | succ j ih =>
        by_cases hj : j = tw
        . subst hj; rw [hnext_reg]
          intro hbad
          cases hreg : (wfMWMRCfgAt hb sigma t1).reg r with
          | mk set0 w0 s0 =>
            rw [hreg] at hbad; injection hbad with _ hw0 hs0
            have hlt := hseq_gt set0 w0 s0 hreg hw0.symm
            omega
        . have hj_lt : j < sigma.length := by omega
          rw [wfMWMRCfgAt_succ hb sigma hj_lt]
          dsimp only [stepCfg, wfMWMRAlg]
          cases hstj : (wfMWMRCfgAt hb sigma j).proc (sigma[j]'hj_lt).1 with
          | idle => exact ih (by omega) (by omega)
          | scan _ _ _ _ _ _ _ => exact ih (by omega) (by omega)
          | done _ _ => exact ih (by omega) (by omega)
          | poisedWrite S' pos' seq' =>
            dsimp only [wfMWMRAction]
            by_cases hrr : r = pos'
            . subst hrr; rw [updateFn_same]
              intro hbad
              cases hreg : (wfMWMRCfgAt hb sigma t1).reg r with
              | mk set0 w0 s0 =>
                rw [hreg] at hbad; injection hbad with _ hw0 hs0
                have hf1 := wfMWMR_stamp_fresh hb sigma t1 (by omega) r
                rw [hreg, <- hw0] at hf1
                have hm := wfMWMR_seq_mono hb sigma (sigma[j]'hj_lt).1 (by omega : t1 <= j) (by omega)
                rw [hstj] at hm
                have hseq_le : ((wfMWMRCfgAt hb sigma t1).proc (sigma[j]'hj_lt).1).seqOf <= seq' := hm
                omega
            . rw [updateFn_other _ _ hrr]; exact ih (by omega) (by omega)
    exact hnever_back t2 (by omega) (Nat.le_refl t2) heq.symm
  induction k with
  | zero =>
    have h0 : t1 = 0 := by omega
    subst h0; rfl
  | succ j ih =>
    by_cases heq1 : t1 = j + 1
    . subst heq1; rfl
    . have hj_lt : j < sigma.length := by omega
      rw [wfMWMRCfgAt_succ hb sigma hj_lt]
      dsimp only [stepCfg, wfMWMRAlg]
      cases hstj : (wfMWMRCfgAt hb sigma j).proc (sigma[j]'hj_lt).1 with
      | idle => dsimp only [wfMWMRAction]; exact ih (by omega) (by omega) hno_write
      | scan _ _ _ _ _ _ _ => dsimp only [wfMWMRAction]; exact ih (by omega) (by omega) hno_write
      | done _ _ => dsimp only [wfMWMRAction]; exact ih (by omega) (by omega) hno_write
      | poisedWrite S' pos' seq' =>
        dsimp only [wfMWMRAction]
        by_cases hrr : r = pos'
        . subst hrr; exact False.elim (hno_write j (by omega) (by omega) S' seq' hstj)
        . rw [updateFn_other _ _ hrr]; exact ih (by omega) (by omega) hno_write

/-- Lookahead for the end of `p`'s currently active collect inside `newScan`: returns
`some (k_end, cur_final, aborted)` if `p` finishes its current collect at step `k_end >= t`, or
`none` if the schedule ends first. -/
def nextCollectEndAux {n b : Nat} (hb : 0 < b) (sigma : Schedule n Unit) (p : Fin n) :
    Nat -> Nat -> Option (Prod Nat (Prod (WFRegBuf n b) Bool))
  | 0, _ => none
  | fuel + 1, k =>
    if hk : k < sigma.length then
      if (sigma[k]'hk).1 = p then
        match (wfMWMRCfgAt hb sigma k).proc p with
        | WFMWMRState.scan _ _ _ sScan _ idx cur =>
          if idx.val + 1 = b then
            let cur' := cur.set idx ((wfMWMRCfgAt hb sigma k).reg idx)
            let sScan' := (unionRegs (fun j => (cur'.get j).set)).union sScan
            some (k, (cur', decide (b <= sScan'.card)))
          else nextCollectEndAux hb sigma p fuel (k + 1)
        | _ => none
      else nextCollectEndAux hb sigma p fuel (k + 1)
    else none

/-- Lookahead for the end of `p`'s active collect starting from step `k`. -/
def nextCollectEnd {n b : Nat} (hb : 0 < b) (sigma : Schedule n Unit) (p : Fin n) (k : Nat) :
    Option (Prod Nat (Prod (WFRegBuf n b) Bool)) :=
  nextCollectEndAux hb sigma p (sigma.length - k) k

/-- One-step unfolding of `nextCollectEnd` for `k < sigma.length`. -/
theorem nextCollectEnd_step {n b : Nat} (hb : 0 < b) (sigma : Schedule n Unit) (p : Fin n)
    {k : Nat} (hk : k < sigma.length) :
    nextCollectEnd hb sigma p k =
      if (sigma[k]'hk).1 = p then
        match (wfMWMRCfgAt hb sigma k).proc p with
        | WFMWMRState.scan _ _ _ sScan _ idx cur =>
          if idx.val + 1 = b then
            let cur' := cur.set idx ((wfMWMRCfgAt hb sigma k).reg idx)
            let sScan' := (unionRegs (fun j => (cur'.get j).set)).union sScan
            some (k, (cur', decide (b <= sScan'.card)))
          else nextCollectEnd hb sigma p (k + 1)
        | _ => none
      else nextCollectEnd hb sigma p (k + 1) := by
  unfold nextCollectEnd
  have hsub : sigma.length - k = (sigma.length - (k + 1)) + 1 := by omega
  rw [hsub]
  simp only [nextCollectEndAux, hk, dite_true]

/-- Soundness of `nextCollectEnd`: whenever `p` is in `scan` at step `k` and `nextCollectEnd`
returns `some (kend, c_next, aborted)`, every entry `j >= idx` of `c_next` was read from register
`j` at some step `t2 in [k, kend]`. -/
theorem nextCollectEnd_reads {n b : Nat} (hb : 0 < b) (sigma : Schedule n Unit) (p : Fin n) :
    forall (fuel k : Nat) (S : NatSet) (pos : Fin b) (seq : Nat) (sScan : NatSet)
      (prev : Option (WFRegBuf n b)) (idx : Fin b) (cur : WFRegBuf n b)
      (kend : Nat) (cnext : WFRegBuf n b) (ab : Bool),
      sigma.length - k <= fuel -> k <= sigma.length ->
      (wfMWMRCfgAt hb sigma k).proc p = WFMWMRState.scan S pos seq sScan prev idx cur ->
      nextCollectEnd hb sigma p k = some (kend, (cnext, ab)) ->
      k <= kend /\ kend < sigma.length /\
      (forall j : Fin b, j.val < idx.val -> cnext.get j = cur.get j) /\
      (forall j : Fin b, idx.val <= j.val ->
        Exists fun t2 => k <= t2 /\ t2 <= kend /\ (wfMWMRCfgAt hb sigma t2).reg j = cnext.get j) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k _ _ _ _ _ _ _ _ _ _ hle hk _ hnext
    have hkeq : k = sigma.length := by omega
    subst hkeq; unfold nextCollectEnd at hnext
    have h0 : sigma.length - sigma.length = 0 := by omega
    rw [h0] at hnext; cases hnext
  | succ f ih =>
    intro k S pos seq sScan prev idx cur kend cnext ab hle hk hst hnext
    by_cases hklt : k < sigma.length
    . rw [nextCollectEnd_step hb sigma p hklt] at hnext
      by_cases hp : (sigma[k]'hklt).1 = p
      . simp only [hp, ite_true, hst] at hnext
        by_cases hlast : idx.val + 1 = b
        . simp only [hlast, ite_true] at hnext
          injection hnext with hpair
          have hke : k = kend := congrArg Prod.fst hpair
          have hce : cur.set idx ((wfMWMRCfgAt hb sigma k).reg idx) = cnext :=
            congrArg (fun x => x.2.1) hpair
          subst hke; subst hce
          refine And.intro (Nat.le_refl k) (And.intro hklt (And.intro ?_ ?_))
          . intro j hj
            have hjne : Not (j = idx) := fun h => by subst h; omega
            exact updateFn_other cur.get _ hjne
          . intro j hj
            have hjeq : j = idx := Fin.ext (by omega)
            subst hjeq
            exact Exists.intro k (And.intro (Nat.le_refl k) (And.intro (Nat.le_refl k)
              (updateFn_same cur.get j _).symm))
        . simp only [hlast, ite_false] at hnext
          have hidx_lt : idx.val + 1 < b := by omega
          have hst1 : (wfMWMRCfgAt hb sigma (k + 1)).proc p =
              WFMWMRState.scan S pos seq sScan prev (Fin.mk (idx.val + 1) hidx_lt)
                (cur.set idx ((wfMWMRCfgAt hb sigma k).reg idx)) := by
            rw [wfMWMRCfgAt_succ hb sigma hklt]; dsimp only [stepCfg, wfMWMRAlg]
            rw [hp, hst]; simp only [wfMWMRAction, updateFn_same, hidx_lt, dite_true]
          have hrec := ih (k + 1) S pos seq sScan prev (Fin.mk (idx.val + 1) hidx_lt)
            (cur.set idx ((wfMWMRCfgAt hb sigma k).reg idx)) kend cnext ab (by omega) (by omega) hst1 hnext
          refine And.intro (by omega) (And.intro hrec.2.1 (And.intro ?_ ?_))
          . intro j hj
            have hjne : Not (j = idx) := fun h => by subst h; omega
            exact (hrec.2.2.1 j (show j.val < idx.val + 1 by omega)).trans (updateFn_other cur.get _ hjne)
          . intro j hj
            by_cases hjeq : j.val = idx.val
            . have hjidx : j = idx := Fin.ext hjeq
              subst hjidx
              have hval := hrec.2.2.1 j (show j.val < j.val + 1 by omega)
              simp only [WFRegBuf.set, updateFn_same] at hval
              exact Exists.intro k (And.intro (Nat.le_refl k) (And.intro (by omega) hval.symm))
            . cases hrec.2.2.2 j (show idx.val + 1 <= j.val by omega) with | intro t2 ht2 =>
                exact Exists.intro t2 (And.intro (by omega) ht2.2)
      . simp only [hp, ite_false] at hnext
        have hst1 : (wfMWMRCfgAt hb sigma (k + 1)).proc p =
            WFMWMRState.scan S pos seq sScan prev idx cur := by
          rw [wfMWMRCfgAt_succ hb sigma hklt]
          rw [stepCfg_proc_other (wfMWMRAlg n b hb) _ _ (Ne.symm hp)]
          exact hst
        have hrec := ih (k + 1) S pos seq sScan prev idx cur kend cnext ab (by omega) (by omega) hst1 hnext
        refine And.intro (by omega) (And.intro hrec.2.1 (And.intro hrec.2.2.1 (fun j hj => ?_)))
        cases hrec.2.2.2 j hj with | intro t2 ht2 =>
          exact Exists.intro t2 (And.intro (by omega) ht2.2)
    . have hkeq : k = sigma.length := by omega
      subst hkeq; unfold nextCollectEnd at hnext
      have h0 : sigma.length - sigma.length = 0 := by omega
      rw [h0] at hnext; cases hnext

/-- Atomic-scan Algorithm 1 step(s) emitted at concrete step `k < sigma.length` by the
linearization map for `wfMWMRAlg`. -/
def wfLinStepAt {n b : Nat} (hb : 0 < b) (sigma : Schedule n Unit) (k : Nat) : List (Fin n) :=
  if hk : k < sigma.length then
    let p := (sigma[k]'hk).1
    match (wfMWMRCfgAt hb sigma k).proc p with
    | WFMWMRState.idle => [p]
    | WFMWMRState.poisedWrite _ _ _ => [p]
    | WFMWMRState.scan _ _ _ sScan prev idx cur =>
      if idx.val + 1 = b then
        let cur' := cur.set idx ((wfMWMRCfgAt hb sigma k).reg idx)
        let sScan' := (unionRegs (fun j => (cur'.get j).set)).union sScan
        if b <= sScan'.card then []
        else
          let alreadyClean :=
            match prev with
            | some prevBuf => decide (prevBuf = cur')
            | none => false
          if alreadyClean then []
          else
            match nextCollectEnd hb sigma p (k + 1) with
            | some (_, (cnext, false)) => if cur' = cnext then [p] else []
            | _ => []
      else []
    | WFMWMRState.done _ _ => []
  else []

/-- Linearized atomic-scan trace extracted from the first `t` steps of `sigma`. -/
def wfLinPrefix {n b : Nat} (hb : 0 < b) (sigma : Schedule n Unit) : Nat -> List (Fin n)
  | 0 => []
  | t + 1 => wfLinPrefix hb sigma t ++ wfLinStepAt hb sigma t

/-- Per-process simulation relation linking concrete `WFMWMRState` at step `t` with linearized
`WFAtomState` after `wfLinPrefix hb sigma t`. -/
def WFSyncProc {n b : Nat} (hb : 0 < b) (sigma : Schedule n Unit) (t : Nat) (p : Fin n)
    (ms : WFMWMRState n b) (as : WFAtomState n b) : Prop :=
  match ms with
  | WFMWMRState.idle => as = WFAtomState.idle
  | WFMWMRState.poisedWrite S pos _ => as = WFAtomState.poisedWrite S pos
  | WFMWMRState.scan S pos _ _ prev idx cur =>
    (forall j : Fin b, j.val < idx.val ->
      Exists fun t1 => t1 < t /\ (wfMWMRCfgAt hb sigma t1).reg j = cur.get j) /\
    match prev, nextCollectEnd hb sigma p t with
    | some prevBuf, some (_, (cnext, false)) =>
      if prevBuf = cnext then as = applyWFScan hb p S pos (fun j => (prevBuf.get j).set)
      else as = WFAtomState.poisedScan S pos
    | _, _ => as = WFAtomState.poisedScan S pos
  | WFMWMRState.done ret _ =>
    (Exists fun S => as = WFAtomState.done S ret) \/
    (ret = b * (b - 1) / 2 + p.val + 1 /\
      Exists fun S => Exists fun pos => as = WFAtomState.poisedScan S pos)

/-- Linearization simulation theorem: at every prefix `t <= sigma.length`, the linearized
atomic-scan configuration matches `(wfMWMRCfgAt hb sigma t).reg` (projected to `.set`) and
satisfies `WFSyncProc` for every process `p`. -/
theorem wfMWMR_linearize_sim {n b : Nat} (hb : 0 < b) (sigma : Schedule n Unit) :
    forall t : Nat, t <= sigma.length ->
      let Cm := wfMWMRCfgAt hb sigma t
      let Ca := wfAtomExec hb (wfAtomInitCfg n b) (wfLinPrefix hb sigma t)
      (forall j : Fin b, Ca.reg j = (Cm.reg j).set) /\
      (forall p : Fin n, WFSyncProc hb sigma t p (Cm.proc p) (Ca.proc p)) := by
  intro t ht
  induction t with
  | zero => refine And.intro (fun _ => rfl) (fun _ => rfl)
  | succ k ih =>
    have hk_lt : k < sigma.length := by omega
    have ihk := ih (by omega)
    let p := (sigma[k]'hk_lt).1
    let Cm := wfMWMRCfgAt hb sigma k
    let Ca := wfAtomExec hb (wfAtomInitCfg n b) (wfLinPrefix hb sigma k)
    have hlin_succ : wfAtomExec hb (wfAtomInitCfg n b) (wfLinPrefix hb sigma (k + 1)) =
        wfAtomExec hb Ca (wfLinStepAt hb sigma k) := by
      simp only [wfLinPrefix, wfAtomExec_append, Ca]
    have hnext_other : forall q : Fin n, Not (q = p) ->
        nextCollectEnd hb sigma q k = nextCollectEnd hb sigma q (k + 1) := by
      intro q hqp
      rw [nextCollectEnd_step hb sigma q hk_lt]
      have hne : Not ((sigma[k]'hk_lt).1 = q) := fun h => hqp h.symm
      simp only [hne, ite_false]
    have hsync_other_unchanged : forall q : Fin n, Not (q = p) ->
        (wfMWMRCfgAt hb sigma (k + 1)).proc q = Cm.proc q := fun q hqp => by
      rw [wfMWMRCfgAt_succ hb sigma hk_lt]
      exact stepCfg_proc_other (wfMWMRAlg n b hb) Cm (sigma[k]'hk_lt) hqp
    have hCa_oth : forall q : Fin n, Not (q = p) ->
        (wfAtomExec hb Ca (wfLinStepAt hb sigma k)).proc q = Ca.proc q := by
      intro q hqp
      unfold wfLinStepAt; simp only [hk_lt, dite_true]
      cases (wfMWMRCfgAt hb sigma k).proc (sigma[k]'hk_lt).1 with
      | idle => exact wfAtomStep_proc_other hb Ca hqp
      | poisedWrite _ _ _ => exact wfAtomStep_proc_other hb Ca hqp
      | done _ _ => rfl
      | scan _ _ _ sScan prev idx cur =>
        dsimp only
        by_cases h1 : idx.val + 1 = b
        . simp only [h1, ite_true]
          by_cases h2 : b <= ((unionRegs (fun j =>
              ((cur.set idx ((wfMWMRCfgAt hb sigma k).reg idx)).get j).set)).union sScan).card
          . simp only [h2, ite_true]; rfl
          . simp only [h2, ite_false]
            by_cases h3 : (match prev with
                | some prevBuf => decide (prevBuf = cur.set idx ((wfMWMRCfgAt hb sigma k).reg idx))
                | none => false) = true
            . simp only [h3, ite_true]; rfl
            . simp only [h3]
              cases nextCollectEnd hb sigma (sigma[k]'hk_lt).1 (k + 1) with
              | none => rfl
              | some res =>
                cases res with | mk _ pair => cases pair with | mk cnext ab =>
                  cases ab with
                  | true => rfl
                  | false =>
                    by_cases h4 : cur.set idx ((wfMWMRCfgAt hb sigma k).reg idx) = cnext
                    . simp only [h4, ite_true]; exact wfAtomStep_proc_other hb Ca hqp
                    . simp only [h4, ite_false]; rfl
        . simp only [h1, ite_false]; rfl
    have hsync_other : forall q : Fin n, Not (q = p) ->
        WFSyncProc hb sigma (k + 1) q ((wfMWMRCfgAt hb sigma (k + 1)).proc q)
          ((wfAtomExec hb Ca (wfLinStepAt hb sigma k)).proc q) := by
      intro q hqp
      rw [hsync_other_unchanged q hqp, hCa_oth q hqp]
      have hsq := ihk.2 q
      cases hmq : Cm.proc q with
      | idle => rw [hmq] at hsq; exact hsq
      | poisedWrite _ _ _ => rw [hmq] at hsq; exact hsq
      | done _ _ => rw [hmq] at hsq; exact hsq
      | scan S pos seq sScan prev idx cur =>
        rw [hmq] at hsq; dsimp only [WFSyncProc] at hsq |-
        refine And.intro (fun j hj => ?_) ?_
        . cases hsq.1 j hj with | intro t1 ht1 => exact Exists.intro t1 (And.intro (by omega) ht1.2)
        . rw [<- hnext_other q hqp]; exact hsq.2
    rw [hlin_succ]
    have hsp := ihk.2 p
    cases hmp : Cm.proc p with
    | idle =>
      have hlin_k : wfLinStepAt hb sigma k = [p] := by
        unfold wfLinStepAt; simp only [hk_lt, dite_true]; dsimp only [p] at hmp |-; rw [hmp]
      rw [hmp] at hsp; dsimp only [WFSyncProc] at hsp
      have hreg1 : forall j, (wfMWMRCfgAt hb sigma (k + 1)).reg j = Cm.reg j := fun j => by
        rw [wfMWMRCfgAt_succ hb sigma hk_lt]; dsimp only [stepCfg, wfMWMRAlg, p] at hmp |-
        rw [hmp]; rfl
      have hCa1 : wfAtomExec hb Ca (wfLinStepAt hb sigma k) = wfAtomStep hb Ca p := by rw [hlin_k]; rfl
      refine And.intro (fun j => ?_) (fun q => ?_)
      . rw [hCa1, hreg1 j]; dsimp only [wfAtomStep]; rw [hsp]; exact ihk.1 j
      . by_cases hqp : q = p
        . subst hqp; rw [hCa1, wfMWMRCfgAt_succ hb sigma hk_lt]
          dsimp only [stepCfg, wfMWMRAlg, wfAtomStep, p] at hmp |-
          rw [hmp, hsp]; simp only [wfMWMRAction, updateFn_same, WFSyncProc]
        . exact hsync_other q hqp
    | poisedWrite S pos seq =>
      have hlin_k : wfLinStepAt hb sigma k = [p] := by
        unfold wfLinStepAt; simp only [hk_lt, dite_true]; dsimp only [p] at hmp |-; rw [hmp]
      rw [hmp] at hsp; dsimp only [WFSyncProc] at hsp
      have hCa1 : wfAtomExec hb Ca (wfLinStepAt hb sigma k) = wfAtomStep hb Ca p := by rw [hlin_k]; rfl
      refine And.intro (fun j => ?_) (fun q => ?_)
      . rw [hCa1, wfMWMRCfgAt_succ hb sigma hk_lt]
        dsimp only [stepCfg, wfMWMRAlg, wfAtomStep, p] at hmp |-
        rw [hmp, hsp]; dsimp only [wfMWMRAction]
        by_cases hjp : j = pos
        . subst hjp; simp [updateFn_same]
        . simp only [updateFn_other _ _ hjp]; exact ihk.1 j
      . by_cases hqp : q = p
        . subst hqp; rw [hCa1, wfMWMRCfgAt_succ hb sigma hk_lt]
          dsimp only [stepCfg, wfMWMRAlg, wfAtomStep, p] at hmp |-
          rw [hmp, hsp]; simp only [wfMWMRAction, updateFn_same, WFSyncProc]
          exact And.intro (fun j hj => by omega) True.intro
        . exact hsync_other q hqp
    | done ret seq =>
      have hlin_k : wfLinStepAt hb sigma k = [] := by
        unfold wfLinStepAt; simp only [hk_lt, dite_true]; dsimp only [p] at hmp |-; rw [hmp]
      have hreg1 : forall j, (wfMWMRCfgAt hb sigma (k + 1)).reg j = Cm.reg j := fun j => by
        rw [wfMWMRCfgAt_succ hb sigma hk_lt]; dsimp only [stepCfg, wfMWMRAlg, p] at hmp |-
        rw [hmp]; rfl
      rw [hmp] at hsp
      refine And.intro (fun j => by rw [hlin_k, hreg1 j]; exact ihk.1 j) (fun q => ?_)
      by_cases hqp : q = p
      . subst hqp
        have hm1 : (wfMWMRCfgAt hb sigma (k + 1)).proc p = WFMWMRState.done ret seq := by
          rw [wfMWMRCfgAt_succ hb sigma hk_lt]; dsimp only [stepCfg, wfMWMRAlg, p] at hmp |-
          rw [hmp]; dsimp only [wfMWMRAction]; exact hmp
        rw [hlin_k, hm1]; exact hsp
      . exact hsync_other q hqp
    | scan S pos seq sScan prev idx cur =>
      rw [hmp] at hsp; dsimp only [WFSyncProc] at hsp
      have hreg1 : forall j, (wfMWMRCfgAt hb sigma (k + 1)).reg j = Cm.reg j := fun j => by
        rw [wfMWMRCfgAt_succ hb sigma hk_lt]; dsimp only [stepCfg, wfMWMRAlg, p] at hmp |-
        rw [hmp]; rfl
      have hnk := nextCollectEnd_step hb sigma p hk_lt
      have hpp : (sigma[k]'hk_lt).1 = p := rfl
      simp only [hpp, ite_true] at hnk
      have hmp' : (wfMWMRCfgAt hb sigma k).proc p =
          WFMWMRState.scan S pos seq sScan prev idx cur := hmp
      rw [hmp'] at hnk
      by_cases hlast : idx.val + 1 = b
      . simp only [hlast, ite_true] at hnk
        let cur' := cur.set idx (Cm.reg idx)
        let sScan' := (unionRegs (fun j => (cur'.get j).set)).union sScan
        have hnot_lt : Not (idx.val + 1 < b) := by omega
        by_cases hab : b <= sScan'.card
        . have hlin_k : wfLinStepAt hb sigma k = [] := by
            unfold wfLinStepAt; simp only [hk_lt, dite_true]
            dsimp only [p, Cm, cur', sScan'] at hmp hab |-
            rw [hmp]; simp only [hlast, ite_true, hab, ite_true]
          have hm1 : (wfMWMRCfgAt hb sigma (k + 1)).proc p =
              WFMWMRState.done (b * (b - 1) / 2 + p.val + 1) seq := by
            rw [wfMWMRCfgAt_succ hb sigma hk_lt]; dsimp only [stepCfg, wfMWMRAlg, p] at hmp |-
            rw [hmp]; simp only [wfMWMRAction, updateFn_same, hnot_lt, dite_false]
            have hab' : b <= ((unionRegs (fun j =>
                ((cur.set idx ((wfMWMRCfgAt hb sigma k).reg idx)).get j).set)).union sScan).card := hab
            simp only [hab', ite_true]
          have has_ps : Ca.proc p = WFAtomState.poisedScan S pos := by
            have hdec : decide (b <= ((unionRegs (fun j =>
                ((cur.set idx ((wfMWMRCfgAt hb sigma k).reg idx)).get j).set)).union sScan).card) = true :=
              decide_eq_true hab
            rw [hnk, hdec] at hsp
            cases prev with
            | none => exact hsp.2
            | some _ => exact hsp.2
          refine And.intro (fun j => by rw [hlin_k, hreg1 j]; exact ihk.1 j) (fun q => ?_)
          by_cases hqp : q = p
          . subst hqp; rw [hlin_k, hm1]; dsimp only [wfAtomExec, WFSyncProc]
            exact Or.inr (And.intro rfl (Exists.intro S (Exists.intro pos has_ps)))
          . exact hsync_other q hqp
        . have hdec_f : decide (b <= ((unionRegs (fun j =>
              ((cur.set idx ((wfMWMRCfgAt hb sigma k).reg idx)).get j).set)).union sScan).card) = false :=
            decide_eq_false hab
          rw [hnk, hdec_f] at hsp
          by_cases hclean_now : Exists fun prevBuf => prev = some prevBuf /\ prevBuf = cur'
          . cases hclean_now with | intro prevBuf hpb =>
              cases hpb with | intro hp_eq hbc =>
                subst hp_eq
                have hlin_k : wfLinStepAt hb sigma k = [] := by
                  unfold wfLinStepAt; simp only [hk_lt, dite_true]
                  dsimp only [p, Cm, cur', sScan'] at hmp hab hbc |-
                  rw [hmp]; simp only [hlast, ite_true, hab, ite_false, hbc, decide_true, ite_true]
                have hm1 : (wfMWMRCfgAt hb sigma (k + 1)).proc p =
                    wfMWMRFromAtomScan hb p S pos seq (fun j => (cur'.get j).set) := by
                  rw [wfMWMRCfgAt_succ hb sigma hk_lt]; dsimp only [stepCfg, wfMWMRAlg, p] at hmp |-
                  rw [hmp]; simp only [wfMWMRAction, updateFn_same, hnot_lt, dite_false]
                  have hab' : Not (b <= ((unionRegs (fun j =>
                      ((cur.set idx ((wfMWMRCfgAt hb sigma k).reg idx)).get j).set)).union sScan).card) := hab
                  have hbc' : prevBuf = cur.set idx ((wfMWMRCfgAt hb sigma k).reg idx) := hbc
                  simp only [hab', ite_false, hbc', ite_true]; rfl
                have hsp2 := hsp.2
                have hbc' : prevBuf = cur.set idx ((wfMWMRCfgAt hb sigma k).reg idx) := hbc
                dsimp only at hsp2
                rw [ite_eq_left_of_eq_true _ _ (eq_true hbc')] at hsp2
                rw [hbc] at hsp2
                refine And.intro (fun j => by rw [hlin_k, hreg1 j]; exact ihk.1 j) (fun q => ?_)
                by_cases hqp : q = p
                . subst hqp; rw [hlin_k, hm1]; dsimp only [wfAtomExec, wfMWMRFromAtomScan]
                  cases hsc : applyWFScan hb p S pos (fun j => (cur'.get j).set) with
                  | done Sd ret =>
                    rw [hsc] at hsp2; exact Or.inl (Exists.intro Sd hsp2)
                  | poisedWrite S' pos' => rw [hsc] at hsp2; exact hsp2
                  | idle =>
                    exfalso; unfold applyWFScan at hsc; dsimp only at hsc; split at hsc <;> cases hsc
                  | poisedScan _ _ =>
                    exfalso; unfold applyWFScan at hsc; dsimp only at hsc; split at hsc <;> cases hsc
                . exact hsync_other q hqp
          . have has_ps : Ca.proc p = WFAtomState.poisedScan S pos := by
              cases prev with
              | none => exact hsp.2
              | some prevBuf =>
                have hne : Not (prevBuf = cur.set idx ((wfMWMRCfgAt hb sigma k).reg idx)) := fun e =>
                  hclean_now (Exists.intro prevBuf (And.intro rfl e))
                have hsp2 := hsp.2; dsimp only at hsp2
                rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at hsp2
                exact hsp2
            have hm1 : (wfMWMRCfgAt hb sigma (k + 1)).proc p =
                WFMWMRState.scan S pos seq sScan' (some cur') (Fin.mk 0 hb) WFRegBuf.empty := by
              rw [wfMWMRCfgAt_succ hb sigma hk_lt]; dsimp only [stepCfg, wfMWMRAlg, p] at hmp |-
              rw [hmp]; simp only [wfMWMRAction, updateFn_same, hnot_lt, dite_false]
              have hab' : Not (b <= ((unionRegs (fun j =>
                  ((cur.set idx ((wfMWMRCfgAt hb sigma k).reg idx)).get j).set)).union sScan).card) := hab
              simp only [hab', ite_false]
              cases prev with
              | none => rfl
              | some prevBuf =>
                have hne : Not (prevBuf = cur.set idx ((wfMWMRCfgAt hb sigma k).reg idx)) := fun e =>
                  hclean_now (Exists.intro prevBuf (And.intro rfl e))
                simp only [hne, ite_false]; rfl
            have hlin_tail : wfLinStepAt hb sigma k =
                match nextCollectEnd hb sigma p (k + 1) with
                | some (_, (cnext, false)) => if cur' = cnext then [p] else []
                | _ => [] := by
              unfold wfLinStepAt; simp only [hk_lt, dite_true]
              dsimp only [p, Cm, cur', sScan'] at hmp hab hclean_now |-
              rw [hmp]; dsimp only
              simp only [hlast, ite_true, hab, ite_false]
              cases prev with
              | none => simp only [Bool.false_eq_true, ite_false]
              | some prevBuf =>
                have hne : Not (prevBuf = cur.set idx ((wfMWMRCfgAt hb sigma k).reg idx)) := fun e =>
                  hclean_now (Exists.intro prevBuf (And.intro rfl e))
                simp only [hne, decide_false, Bool.false_eq_true, ite_false]
            cases hnext : nextCollectEnd hb sigma p (k + 1) with
            | none =>
              have hlin_k : wfLinStepAt hb sigma k = [] := by
                rw [hlin_tail, hnext]
              refine And.intro (fun j => by rw [hlin_k, hreg1 j]; exact ihk.1 j) (fun q => ?_)
              by_cases hqp : q = p
              . subst hqp; rw [hlin_k, hm1]; dsimp only [wfAtomExec, WFSyncProc]; rw [hnext]
                exact And.intro (fun j hj => by omega) has_ps
              . exact hsync_other q hqp
            | some res =>
              cases res with | mk kend pair => cases pair with | mk cnext ab =>
                cases ab with
                | true =>
                  have hlin_k : wfLinStepAt hb sigma k = [] := by
                    rw [hlin_tail, hnext]
                  refine And.intro (fun j => by rw [hlin_k, hreg1 j]; exact ihk.1 j) (fun q => ?_)
                  by_cases hqp : q = p
                  . subst hqp; rw [hlin_k, hm1]; dsimp only [wfAtomExec, WFSyncProc]; rw [hnext]
                    exact And.intro (fun j hj => by omega) has_ps
                  . exact hsync_other q hqp
                | false =>
                  by_cases hmatch : cur' = cnext
                  . have hlin_k : wfLinStepAt hb sigma k = [p] := by
                      rw [hlin_tail, hnext]; simp only [hmatch, ite_true]
                    have hCa1 : wfAtomExec hb Ca (wfLinStepAt hb sigma k) = wfAtomStep hb Ca p := by
                      rw [hlin_k]; rfl
                    have hreads2 := nextCollectEnd_reads hb sigma p (sigma.length - (k + 1)) (k + 1)
                      S pos seq sScan' (some cur') (Fin.mk 0 hb) WFRegBuf.empty kend cnext false
                      (Nat.le_refl _) (by omega) hm1 hnext
                    have hsnap : forall j : Fin b, Cm.reg j = cur'.get j := fun j => by
                      by_cases hj_idx : j = idx
                      . subst hj_idx; simp [cur', WFRegBuf.set]
                      . have hj_lt : j.val < idx.val := by omega
                        cases hsp.1 j hj_lt with | intro t1 ht1 =>
                          cases hreads2.2.2.2 j (Nat.zero_le j.val) with | intro t2 ht2 =>
                            have hcurj : cur'.get j = cur.get j := updateFn_other cur.get _ hj_idx
                            have h12 : (wfMWMRCfgAt hb sigma t1).reg j = (wfMWMRCfgAt hb sigma t2).reg j := by
                              rw [ht1.2, ht2.2.2, <- hmatch, hcurj]
                            have hsj := wfMWMR_double_collect_no_write hb sigma (by omega : t1 <= k)
                              (by omega : k <= t2) (by omega) j h12
                            rw [hsj, ht1.2, hcurj]
                    have hreg_view : Ca.reg = fun j => (cur'.get j).set :=
                      funext (fun j => (ihk.1 j).trans (congrArg WFRegVal.set (hsnap j)))
                    refine And.intro (fun j => ?_) (fun q => ?_)
                    . rw [hCa1, hreg1 j]; dsimp only [wfAtomStep]; rw [has_ps]; exact ihk.1 j
                    . by_cases hqp : q = p
                      . subst hqp; rw [hCa1, hm1]
                        dsimp only [wfAtomStep, WFSyncProc]; rw [has_ps]; dsimp only
                        rw [updateFn_same, hnext]
                        refine And.intro (fun j hj => by omega) ?_
                        dsimp only
                        rw [ite_eq_left_of_eq_true _ _ (eq_true hmatch), hreg_view]
                      . exact hsync_other q hqp
                  . have hlin_k : wfLinStepAt hb sigma k = [] := by
                      rw [hlin_tail, hnext]; simp only [hmatch, ite_false]
                    refine And.intro (fun j => by rw [hlin_k, hreg1 j]; exact ihk.1 j) (fun q => ?_)
                    by_cases hqp : q = p
                    . subst hqp; rw [hlin_k, hm1]; dsimp only [wfAtomExec, WFSyncProc]; rw [hnext]
                      refine And.intro (fun j hj => by omega) ?_
                      dsimp only
                      rw [ite_eq_right_of_eq_false _ _ (eq_false hmatch)]; exact has_ps
                    . exact hsync_other q hqp
      . simp only [hlast, ite_false] at hnk
        have hidx_lt : idx.val + 1 < b := by omega
        have hlin_k : wfLinStepAt hb sigma k = [] := by
          unfold wfLinStepAt; simp only [hk_lt, dite_true]; dsimp only [p] at hmp |-
          rw [hmp]; simp only [hlast, ite_false]
        have hm1 : (wfMWMRCfgAt hb sigma (k + 1)).proc p =
            WFMWMRState.scan S pos seq sScan prev (Fin.mk (idx.val + 1) hidx_lt)
              (cur.set idx (Cm.reg idx)) := by
          rw [wfMWMRCfgAt_succ hb sigma hk_lt]; dsimp only [stepCfg, wfMWMRAlg, p] at hmp |-
          rw [hmp]; simp only [wfMWMRAction, updateFn_same, hidx_lt, dite_true]; rfl
        refine And.intro (fun j => by rw [hlin_k, hreg1 j]; exact ihk.1 j) (fun q => ?_)
        by_cases hqp : q = p
        . subst hqp; rw [hlin_k, hm1]; dsimp only [wfAtomExec, WFSyncProc]
          refine And.intro (fun j hj => ?_) (by rw [<- hnk]; exact hsp.2)
          by_cases hjeq : j = idx
          . subst hjeq; exact Exists.intro k (And.intro (Nat.lt_succ_self k) (updateFn_same _ _ _).symm)
          . cases hsp.1 j (by omega) with | intro t1 ht1 =>
              exact Exists.intro t1 (And.intro (by omega) (ht1.2.trans (updateFn_other _ _ hjeq).symm))
        . exact hsync_other q hqp

/-- Exact correspondence between concrete `seqOf` in `wfMWMRAlg` and `wfWriteCount` in the
linearized atomic-scan trace `wfLinPrefix`. -/
theorem wfMWMR_seqOf_eq_wfWriteCount {n b : Nat} (hb : 0 < b) (sigma : Schedule n Unit) :
    forall t : Nat, t <= sigma.length ->
      forall q : Fin n,
        ((wfMWMRCfgAt hb sigma t).proc q).seqOf =
          wfWriteCount hb (wfLinPrefix hb sigma t) q (wfLinPrefix hb sigma t).length := by
  intro t ht
  induction t with
  | zero => intro _; rfl
  | succ k ih =>
    have hk : k < sigma.length := by omega
    have hsim := wfMWMR_linearize_sim hb sigma k (by omega)
    have hwc_append : forall (tr : List (Fin n)) (x : Fin n) (q : Fin n),
        wfWriteCount hb (tr ++ [x]) q (tr ++ [x]).length =
          wfWriteCount hb tr q tr.length +
            if (x = q &&
              match (wfAtomCfgAt hb tr tr.length).proc q with
              | WFAtomState.poisedWrite _ _ => true
              | _ => false) then 1 else 0 := by
      intro tr x q
      have hlen : (tr ++ [x]).length = tr.length + 1 := by simp
      have hpre : forall m : Nat, m <= tr.length ->
          wfWriteCount hb (tr ++ [x]) q m = wfWriteCount hb tr q m := by
        intro m hm
        induction m with
        | zero => rfl
        | succ j ihj =>
          simp only [wfWriteCount, ihj (by omega)]
          congr 1
          have hj : j < tr.length := by omega
          have hj2 : j < (tr ++ [x]).length := by simp; omega
          have hget : (tr ++ [x])[j]'hj2 = tr[j]'hj := List.getElem_append_left hj
          have hcfg : wfAtomCfgAt hb (tr ++ [x]) j = wfAtomCfgAt hb tr j := by
            unfold wfAtomCfgAt; rw [List.take_append_of_le_length (by omega)]
          unfold isWFWriteBy
          simp only [hj, hj2, dite_true, hget, hcfg]
      rw [hlen, wfWriteCount, hpre tr.length (Nat.le_refl _)]
      congr 1
      have hlt : tr.length < (tr ++ [x]).length := by simp
      have hget : (tr ++ [x])[tr.length]'hlt = x := by simp
      have hcfg : wfAtomCfgAt hb (tr ++ [x]) tr.length = wfAtomCfgAt hb tr tr.length := by
        unfold wfAtomCfgAt; rw [List.take_append_of_le_length (Nat.le_refl _)]
      unfold isWFWriteBy
      simp only [hlt, dite_true, hget, hcfg]
      by_cases hxq : x = q
      . simp only [hxq, ite_true, decide_true, Bool.true_and]; rfl
      . simp only [hxq, ite_false, decide_false, Bool.false_and, Bool.false_eq_true]
    intro q
    let p := (sigma[k]'hk).1
    have hsp := hsim.2 p
    have hlin_app : wfLinPrefix hb sigma (k + 1) = wfLinPrefix hb sigma k ++ wfLinStepAt hb sigma k := rfl
    have hcase_nil : wfLinStepAt hb sigma k = [] ->
        ((wfMWMRCfgAt hb sigma (k + 1)).proc q).seqOf = ((wfMWMRCfgAt hb sigma k).proc q).seqOf ->
        ((wfMWMRCfgAt hb sigma (k + 1)).proc q).seqOf =
          wfWriteCount hb (wfLinPrefix hb sigma (k + 1)) q (wfLinPrefix hb sigma (k + 1)).length := by
      intro hnil hseq
      rw [hlin_app, hnil, List.append_nil, hseq]; exact ih (by omega) q
    cases hmp : (wfMWMRCfgAt hb sigma k).proc p with
    | idle =>
      have hlin_k : wfLinStepAt hb sigma k = [p] := by
        unfold wfLinStepAt; simp only [hk, dite_true]; dsimp only [p] at hmp |-; rw [hmp]
      rw [hlin_app, hlin_k, hwc_append, <- ih (by omega) q]
      have has : (wfAtomCfgAt hb (wfLinPrefix hb sigma k) (wfLinPrefix hb sigma k).length).proc p =
          WFAtomState.idle := by
        unfold wfAtomCfgAt; rw [List.take_length]; rw [hmp] at hsp; exact hsp
      by_cases hqp : q = p
      . subst hqp; rw [has]; simp only [decide_true, Bool.true_and, Bool.false_eq_true, ite_false, Nat.add_zero]
        rw [wfMWMRCfgAt_succ hb sigma hk]; dsimp only [stepCfg, wfMWMRAlg, p] at hmp |-
        rw [hmp]; simp only [wfMWMRAction, updateFn_same, WFMWMRState.seqOf]
      . have hpq : Not (p = q) := fun h => hqp h.symm
        simp only [decide_eq_false hpq, Bool.false_and, Bool.false_eq_true, ite_false, Nat.add_zero]
        rw [wfMWMRCfgAt_succ hb sigma hk, stepCfg_proc_other (wfMWMRAlg n b hb) _ _ hqp]
    | poisedWrite S pos seq =>
      have hlin_k : wfLinStepAt hb sigma k = [p] := by
        unfold wfLinStepAt; simp only [hk, dite_true]; dsimp only [p] at hmp |-; rw [hmp]
      rw [hlin_app, hlin_k, hwc_append, <- ih (by omega) q]
      have has : (wfAtomCfgAt hb (wfLinPrefix hb sigma k) (wfLinPrefix hb sigma k).length).proc p =
          WFAtomState.poisedWrite S pos := by
        unfold wfAtomCfgAt; rw [List.take_length]; rw [hmp] at hsp; exact hsp
      by_cases hqp : q = p
      . subst hqp; rw [has]; simp only [decide_true, Bool.true_and, ite_true]
        rw [wfMWMRCfgAt_succ hb sigma hk]; dsimp only [stepCfg, wfMWMRAlg, p] at hmp |-
        rw [hmp]; simp only [wfMWMRAction, updateFn_same, WFMWMRState.seqOf]
      . have hpq : Not (p = q) := fun h => hqp h.symm
        simp only [decide_eq_false hpq, Bool.false_and, Bool.false_eq_true, ite_false, Nat.add_zero]
        rw [wfMWMRCfgAt_succ hb sigma hk, stepCfg_proc_other (wfMWMRAlg n b hb) _ _ hqp]
    | done ret seq =>
      apply hcase_nil
      . unfold wfLinStepAt; simp only [hk, dite_true]; dsimp only [p] at hmp |-; rw [hmp]
      . rw [wfMWMRCfgAt_succ hb sigma hk]
        by_cases hqp : q = p
        . subst hqp; dsimp only [stepCfg, wfMWMRAlg, p] at hmp |-; rw [hmp]; dsimp only [wfMWMRAction]; rw [hmp]
        . rw [stepCfg_proc_other (wfMWMRAlg n b hb) _ _ hqp]
    | scan S pos seq sScan prev idx cur =>
      have hseq_same : ((wfMWMRCfgAt hb sigma (k + 1)).proc q).seqOf =
          ((wfMWMRCfgAt hb sigma k).proc q).seqOf := by
        rw [wfMWMRCfgAt_succ hb sigma hk]
        by_cases hqp : q = p
        . subst hqp; dsimp only [stepCfg, wfMWMRAlg, p] at hmp |-
          rw [hmp]; simp only [wfMWMRAction, updateFn_same]
          by_cases hlt : idx.val + 1 < b
          . simp only [hlt, dite_true, WFMWMRState.seqOf]
          . simp only [hlt, dite_false]
            split
            . rfl
            . cases prev with
              | none => rfl
              | some prevBuf =>
                by_cases hpc : prevBuf = cur.set idx ((wfMWMRCfgAt hb sigma k).reg idx)
                . simp only [hpc, ite_true]
                  dsimp only [wfMWMRFromAtomScan]; cases applyWFScan hb _ S pos _ <;> rfl
                . simp only [hpc, ite_false]; rfl
        . rw [stepCfg_proc_other (wfMWMRAlg n b hb) _ _ hqp]
      by_cases hnil : wfLinStepAt hb sigma k = []
      . exact hcase_nil hnil hseq_same
      . have hlin_eq : wfLinStepAt hb sigma k = [p] := by
          unfold wfLinStepAt at hnil |-; simp only [hk, dite_true] at hnil |-
          dsimp only [p] at hmp hnil |-; rw [hmp] at hnil |-; dsimp only at hnil |-
          by_cases h1 : idx.val + 1 = b
          . simp only [h1, ite_true] at hnil |-
            by_cases h2 : b <= ((unionRegs (fun j =>
                ((cur.set idx ((wfMWMRCfgAt hb sigma k).reg idx)).get j).set)).union sScan).card
            . simp only [h2, ite_true] at hnil; exact False.elim (hnil True.intro)
            . simp only [h2, ite_false] at hnil |-
              have hfin : forall (h0 : Not ((match nextCollectEnd hb sigma (sigma[k]'hk).1 (k + 1) with
                  | some (_, (cnext, false)) =>
                    if cur.set idx ((wfMWMRCfgAt hb sigma k).reg idx) = cnext then [(sigma[k]'hk).1] else []
                  | _ => []) = [])),
                  (match nextCollectEnd hb sigma (sigma[k]'hk).1 (k + 1) with
                    | some (_, (cnext, false)) =>
                      if cur.set idx ((wfMWMRCfgAt hb sigma k).reg idx) = cnext then [(sigma[k]'hk).1] else []
                    | _ => []) = [(sigma[k]'hk).1] := by
                intro hnil2
                cases hnx : nextCollectEnd hb sigma (sigma[k]'hk).1 (k + 1) with
                | none => rw [hnx] at hnil2; exact False.elim (hnil2 rfl)
                | some res =>
                  rw [hnx] at hnil2
                  cases res with | mk _ pr => cases pr with | mk cn ab =>
                    cases ab with
                    | true => exact False.elim (hnil2 rfl)
                    | false =>
                      by_cases h4 : cur.set idx ((wfMWMRCfgAt hb sigma k).reg idx) = cn
                      . simp only [h4, ite_true]
                      . simp only [h4, ite_false] at hnil2; exact False.elim (hnil2 True.intro)
              cases prev with
              | none =>
                simp only [Bool.false_eq_true, ite_false] at hnil |-
                exact hfin hnil
              | some prevBuf =>
                dsimp only at hnil |-
                by_cases hpc : prevBuf = cur.set idx ((wfMWMRCfgAt hb sigma k).reg idx)
                . simp only [hpc, decide_true, ite_true] at hnil; exact False.elim (hnil True.intro)
                . simp only [hpc, decide_false, Bool.false_eq_true, ite_false] at hnil |-
                  exact hfin hnil
          . simp only [h1, ite_false] at hnil; exact False.elim (hnil True.intro)
        have hnot_pw : forall S0 pos0, Not ((wfAtomCfgAt hb (wfLinPrefix hb sigma k)
            (wfLinPrefix hb sigma k).length).proc p = WFAtomState.poisedWrite S0 pos0) := by
          intro S0 pos0 hbad
          unfold wfAtomCfgAt at hbad; rw [List.take_length] at hbad
          rw [hmp] at hsp; dsimp only [WFSyncProc] at hsp
          have hnk := nextCollectEnd_step hb sigma p hk
          have hpp : (sigma[k]'hk).1 = p := rfl
          simp only [hpp, ite_true, hmp] at hnk
          have hlast : idx.val + 1 = b := by
            unfold wfLinStepAt at hlin_eq; simp only [hk, dite_true] at hlin_eq
            dsimp only [p] at hmp hlin_eq; rw [hmp] at hlin_eq; dsimp only at hlin_eq
            by_cases hl : idx.val + 1 = b
            . exact hl
            . simp only [hl, ite_false] at hlin_eq; cases hlin_eq
          have hnot_ab : Not (b <= ((unionRegs (fun j =>
              ((cur.set idx ((wfMWMRCfgAt hb sigma k).reg idx)).get j).set)).union sScan).card) := by
            unfold wfLinStepAt at hlin_eq; simp only [hk, dite_true] at hlin_eq
            dsimp only [p] at hmp hlin_eq; rw [hmp] at hlin_eq; dsimp only at hlin_eq
            simp only [hlast, ite_true] at hlin_eq
            intro hab; simp only [hab, ite_true] at hlin_eq; cases hlin_eq
          have hnot_clean : (match prev with
              | some prevBuf => decide (prevBuf = cur.set idx ((wfMWMRCfgAt hb sigma k).reg idx))
              | none => false) = false := by
            unfold wfLinStepAt at hlin_eq; simp only [hk, dite_true] at hlin_eq
            dsimp only [p] at hmp hlin_eq; rw [hmp] at hlin_eq; dsimp only at hlin_eq
            simp only [hlast, ite_true, hnot_ab, ite_false] at hlin_eq
            cases prev with
            | none => rfl
            | some prevBuf =>
              dsimp only at hlin_eq
              by_cases hpc : prevBuf = cur.set idx ((wfMWMRCfgAt hb sigma k).reg idx)
              . simp only [hpc, decide_true, ite_true] at hlin_eq; cases hlin_eq
              . exact decide_eq_false hpc
          simp only [hlast, ite_true, decide_eq_false hnot_ab] at hnk
          rw [hnk] at hsp
          cases prev with
          | none => have h2 := hsp.2; rw [hbad] at h2; cases h2
          | some prevBuf =>
            have hne : Not (prevBuf = cur.set idx ((wfMWMRCfgAt hb sigma k).reg idx)) :=
              of_decide_eq_false hnot_clean
            have h2 := hsp.2; dsimp only at h2
            rw [ite_eq_right_of_eq_false _ _ (eq_false hne)] at h2
            rw [hbad] at h2; cases h2
        rw [hlin_app, hlin_eq, hwc_append, hseq_same, <- ih (by omega) q]
        by_cases hqp : q = p
        . subst hqp
          cases hst : (wfAtomCfgAt hb (wfLinPrefix hb sigma k) (wfLinPrefix hb sigma k).length).proc p with
          | poisedWrite S0 pos0 => exact False.elim (hnot_pw S0 pos0 hst)
          | idle => simp
          | poisedScan _ _ => simp
          | done _ _ => simp
        . have hpq : Not (p = q) := fun h => hqp h.symm
          simp only [decide_eq_false hpq, Bool.false_and, Bool.false_eq_true, ite_false, Nat.add_zero]

/-- Concrete write bound and register-space bound for `wfMWMRAlg`: in every reachable configuration
(`2 <= b`), every process has `seqOf <= totalWriteBound b` and every register stores a triple with
`seq <= totalWriteBound b`, `set.card < b`, and all elements `< n`. -/
theorem wfMWMR_bounded_register_space {n b : Nat} (hb : 2 <= b)
    {C : Config n b (WFMWMRState n b) (WFRegVal n)}
    (hC : Reachable (wfMWMRAlg n b (by omega)) C) :
    (forall q : Fin n, (C.proc q).seqOf <= totalWriteBound b) /\
    (forall r : Fin b,
      (C.reg r).seq <= totalWriteBound b /\
      (C.reg r).set.card < b /\
      forall x : Nat, (C.reg r).set.mem x -> x < n) := by
  have hb0 : 0 < b := by omega
  cases hC with | intro sigma hsig =>
    subst hsig
    have htake : wfMWMRCfgAt hb0 sigma sigma.length =
        exec (wfMWMRAlg n b hb0) (initCfg (wfMWMRAlg n b hb0)) sigma := by
      unfold wfMWMRCfgAt; rw [List.take_length]
    have hseq : forall q : Fin n, ((exec (wfMWMRAlg n b hb0) (initCfg (wfMWMRAlg n b hb0)) sigma).proc q).seqOf <=
        totalWriteBound b := by
      intro q
      rw [<- htake, wfMWMR_seqOf_eq_wfWriteCount hb0 sigma sigma.length (Nat.le_refl _) q]
      exact lemma_5_11_all_writes hb (wfLinPrefix hb0 sigma sigma.length) q
    have hsim := wfMWMR_linearize_sim hb0 sigma sigma.length (Nat.le_refl _)
    have hfresh := wfMWMR_stamp_fresh hb0 sigma sigma.length (Nat.le_refl _)
    have hinv := wfAtom_invariants hb (wfLinPrefix hb0 sigma sigma.length)
      (wfLinPrefix hb0 sigma sigma.length).length (Nat.le_refl _)
    have hatom_take : wfAtomCfgAt hb0 (wfLinPrefix hb0 sigma sigma.length)
        (wfLinPrefix hb0 sigma sigma.length).length =
        wfAtomExec hb0 (wfAtomInitCfg n b) (wfLinPrefix hb0 sigma sigma.length) := by
      unfold wfAtomCfgAt; rw [List.take_length]
    refine And.intro hseq (fun r => ?_)
    have hreg_eq : ((exec (wfMWMRAlg n b hb0) (initCfg (wfMWMRAlg n b hb0)) sigma).reg r).set =
        (wfAtomCfgAt hb0 (wfLinPrefix hb0 sigma sigma.length)
          (wfLinPrefix hb0 sigma sigma.length).length).reg r := by
      rw [hatom_take, <- htake]; exact (hsim.1 r).symm
    refine And.intro ?_ (And.intro ?_ ?_)
    . have hf := hfresh r; rw [htake] at hf
      cases hcr : (exec (wfMWMRAlg n b hb0) (initCfg (wfMWMRAlg n b hb0)) sigma).reg r with
      | mk set w s =>
        rw [hcr] at hf
        cases w with
        | none => dsimp only; omega
        | some q => dsimp only; exact Nat.le_trans hf.2 (hseq q)
    . rw [hreg_eq]; exact hinv.2.1 r
    . intro x hx; rw [hreg_eq] at hx
      cases hinv.2.2.2.2.1 r x hx with | intro q hq => rw [<- hq.1]; exact q.isLt

/-- Participation invariant for `wfMWMRAlg`: every element appearing in any register's `.set`,
any active process's `S`, `sScan`, `prev`, or in-progress `cur` belongs to a participating process. -/
theorem wfMWMR_mem_participates {n b : Nat} (hb : 0 < b) (sigma : Schedule n Unit) :
    let A := wfMWMRAlg n b hb
    forall t : Nat, t <= sigma.length ->
      let C := wfMWMRCfgAt hb sigma t
      (forall r x, (C.reg r).set.mem x -> Exists fun q : Fin n => q.val = x /\ participates A C q = true) /\
      (forall p S pos seq x, C.proc p = WFMWMRState.poisedWrite S pos seq -> S.mem x ->
        Exists fun q : Fin n => q.val = x /\ participates A C q = true) /\
      (forall p S pos seq sScan prev idx cur x, C.proc p = WFMWMRState.scan S pos seq sScan prev idx cur ->
        (S.mem x \/ sScan.mem x \/
          (Exists fun j : Fin b => (cur.get j).set.mem x) \/
          (Exists fun pb => prev = some pb /\ Exists fun j : Fin b => (pb.get j).set.mem x)) ->
        Exists fun q : Fin n => q.val = x /\ participates A C q = true) := by
  intro A t ht
  induction t with
  | zero =>
    refine And.intro (fun _ _ hx => False.elim (NatSet.not_mem_empty _ hx))
      (And.intro (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ _ _ _ h => by cases h))
  | succ k ih =>
    have hk : k < sigma.length := by omega
    have ihk := ih (by omega)
    let Ck := wfMWMRCfgAt hb sigma k
    have hreach : Reachable A Ck := Exists.intro (sigma.take k) rfl
    have hpart_step : forall q : Fin n, participates A Ck q = true ->
        participates A (wfMWMRCfgAt hb sigma (k + 1)) q = true := fun q hq => by
      rw [wfMWMRCfgAt_succ hb sigma hk]
      exact oneShot_participates_reachable_step A (wfMWMRAlg_oneShot n b hb) hreach (sigma[k]'hk) q hq
    have hlift : forall x, (Exists fun q : Fin n => q.val = x /\ participates A Ck q = true) ->
        Exists fun q : Fin n => q.val = x /\ participates A (wfMWMRCfgAt hb sigma (k + 1)) q = true :=
      fun _ h => by cases h with | intro q hq => exact Exists.intro q (And.intro hq.1 (hpart_step q hq.2))
    let pk := (sigma[k]'hk).1
    have hpk_part : forall S' pos' seq',
        (wfMWMRCfgAt hb sigma (k + 1)).proc pk = WFMWMRState.poisedWrite S' pos' seq' ->
        participates A (wfMWMRCfgAt hb sigma (k + 1)) pk = true := fun _ _ _ h => by
      unfold participates; dsimp only [A, wfMWMRAlg]; rw [h]; rfl
    refine And.intro ?_ (And.intro ?_ ?_)
    . intro r x hx
      rw [wfMWMRCfgAt_succ hb sigma hk] at hx; dsimp only [stepCfg, wfMWMRAlg] at hx
      cases hst : Ck.proc pk with
      | idle => rw [hst] at hx; exact hlift x (ihk.1 r x hx)
      | scan _ _ _ _ _ _ _ => rw [hst] at hx; exact hlift x (ihk.1 r x hx)
      | done _ _ => rw [hst] at hx; exact hlift x (ihk.1 r x hx)
      | poisedWrite S pos seq =>
        rw [hst] at hx; dsimp only [wfMWMRAction] at hx
        by_cases hrr : r = pos
        . subst hrr; rw [updateFn_same] at hx; exact hlift x (ihk.2.1 pk S r seq x hst hx)
        . rw [updateFn_other _ _ hrr] at hx; exact hlift x (ihk.1 r x hx)
    . intro p S pos seq x hpst hx
      rw [wfMWMRCfgAt_succ hb sigma hk] at hpst
      by_cases hqp : p = pk
      . subst hqp; dsimp only [stepCfg, wfMWMRAlg] at hpst
        cases hst : Ck.proc pk with
        | idle =>
          rw [hst] at hpst; dsimp only [wfMWMRAction] at hpst; rw [updateFn_same] at hpst
          injection hpst with hS hpos hseq; subst hS; subst hpos; subst hseq
          have hxp : x = pk.val := (NatSet.mem_singleton pk.val x).mp hx
          have hpp : (wfMWMRCfgAt hb sigma (k + 1)).proc pk =
              WFMWMRState.poisedWrite (NatSet.singleton pk.val) (Fin.mk 0 hb) 0 := by
            rw [wfMWMRCfgAt_succ hb sigma hk]; dsimp only [stepCfg, wfMWMRAlg, pk] at hst |-
            rw [hst]; simp only [wfMWMRAction, updateFn_same]
          exact Exists.intro pk (And.intro hxp.symm (hpk_part _ _ _ hpp))
        | poisedWrite _ _ _ =>
          rw [hst] at hpst; dsimp only [wfMWMRAction] at hpst; rw [updateFn_same] at hpst; cases hpst
        | done _ _ =>
          rw [hst] at hpst; dsimp only [wfMWMRAction] at hpst; rw [hst] at hpst; cases hpst
        | scan S0 pos0 seq0 sScan0 prev0 idx0 cur0 =>
          rw [hst] at hpst; dsimp only [wfMWMRAction] at hpst; rw [updateFn_same] at hpst
          split at hpst
          . cases hpst
          . split at hpst
            . cases hpst
            . cases prev0 with
              | none => cases hpst
              | some prevBuf =>
                by_cases hpc : prevBuf = cur0.set idx0 ((wfMWMRCfgAt hb sigma k).reg idx0)
                . simp only [hpc, ite_true] at hpst
                  dsimp only [wfMWMRFromAtomScan] at hpst
                  cases hsc : applyWFScan hb pk S0 pos0
                      (fun j => ((cur0.set idx0 ((wfMWMRCfgAt hb sigma k).reg idx0)).get j).set) with
                  | done _ _ => rw [hsc] at hpst; cases hpst
                  | idle =>
                    rw [hsc] at hpst; injection hpst with hS _ _; subst hS
                    exact hlift x (ihk.2.2 pk S0 pos0 seq0 sScan0 (some prevBuf) idx0 cur0 x hst (Or.inl hx))
                  | poisedScan _ _ =>
                    rw [hsc] at hpst; injection hpst with hS _ _; subst hS
                    exact hlift x (ihk.2.2 pk S0 pos0 seq0 sScan0 (some prevBuf) idx0 cur0 x hst (Or.inl hx))
                  | poisedWrite S' pos' =>
                    rw [hsc] at hpst; injection hpst with hS _ _; subst hS
                    have hx' : ((unionRegs (fun j =>
                        ((cur0.set idx0 ((wfMWMRCfgAt hb sigma k).reg idx0)).get j).set)).union S0).mem x := by
                      unfold applyWFScan at hsc; dsimp only at hsc
                      split at hsc
                      . cases hsc
                      . injection hsc with hS' _; rw [hS']; exact hx
                    cases (NatSet.mem_union x _ _).mp hx' with
                    | inr hS0 =>
                      exact hlift x (ihk.2.2 pk S0 pos0 seq0 sScan0 (some prevBuf) idx0 cur0 x hst (Or.inl hS0))
                    | inl hreg =>
                      cases (mem_unionRegs _ x).mp hreg with | intro j hj =>
                        by_cases hji : j = idx0
                        . subst hji; simp only [WFRegBuf.set, updateFn_same] at hj
                          exact hlift x (ihk.1 j x hj)
                        . simp only [WFRegBuf.set, updateFn_other _ _ hji] at hj
                          exact hlift x (ihk.2.2 pk S0 pos0 seq0 sScan0 (some prevBuf) idx0 cur0 x hst
                            (Or.inr (Or.inr (Or.inl (Exists.intro j hj)))))
                . simp only [hpc, ite_false] at hpst; cases hpst
      . rw [stepCfg_proc_other (wfMWMRAlg n b hb) Ck (sigma[k]'hk) hqp] at hpst
        exact hlift x (ihk.2.1 p S pos seq x hpst hx)
    . intro p S pos seq sScan prev idx cur x hpst hx
      rw [wfMWMRCfgAt_succ hb sigma hk] at hpst
      by_cases hqp : p = pk
      . subst hqp; dsimp only [stepCfg, wfMWMRAlg] at hpst
        cases hst : Ck.proc pk with
        | idle =>
          rw [hst] at hpst; dsimp only [wfMWMRAction] at hpst; rw [updateFn_same] at hpst; cases hpst
        | done _ _ =>
          rw [hst] at hpst; dsimp only [wfMWMRAction] at hpst; rw [hst] at hpst; cases hpst
        | poisedWrite S0 pos0 seq0 =>
          rw [hst] at hpst; dsimp only [wfMWMRAction] at hpst; rw [updateFn_same] at hpst
          injection hpst with hS hpos hseq hsSc hpr hidx hcur
          subst hS; subst hpos; subst hseq; subst hsSc; subst hpr; subst hidx; subst hcur
          cases hx with
          | inl h1 => exact hlift x (ihk.2.1 pk S0 pos0 seq0 x hst h1)
          | inr h2 =>
            cases h2 with
            | inl h3 => exact hlift x (ihk.2.1 pk S0 pos0 seq0 x hst h3)
            | inr h4 =>
              cases h4 with
              | inl h5 => cases h5 with | intro _ hj => exact False.elim (NatSet.not_mem_empty _ hj)
              | inr h6 => cases h6 with | intro _ hpb => cases hpb.1
        | scan S0 pos0 seq0 sScan0 prev0 idx0 cur0 =>
          rw [hst] at hpst; dsimp only [wfMWMRAction] at hpst; rw [updateFn_same] at hpst
          have hcur'_mem : forall j : Fin b, ((cur0.set idx0 (Ck.reg idx0)).get j).set.mem x ->
              Exists fun q : Fin n => q.val = x /\ participates A (wfMWMRCfgAt hb sigma (k + 1)) q = true := by
            intro j hj
            by_cases hji : j = idx0
            . subst hji; simp only [WFRegBuf.set, updateFn_same] at hj; exact hlift x (ihk.1 j x hj)
            . simp only [WFRegBuf.set, updateFn_other _ _ hji] at hj
              exact hlift x (ihk.2.2 pk S0 pos0 seq0 sScan0 prev0 idx0 cur0 x hst
                (Or.inr (Or.inr (Or.inl (Exists.intro j hj)))))
          split at hpst
          . injection hpst with hS hpos hseq hsSc hpr hidx hcur
            subst hS; subst hpos; subst hseq; subst hsSc; subst hpr; subst hidx; subst hcur
            cases hx with
            | inl h1 => exact hlift x (ihk.2.2 pk S0 pos0 seq0 sScan0 prev0 idx0 cur0 x hst (Or.inl h1))
            | inr h2 =>
              cases h2 with
              | inl h3 => exact hlift x (ihk.2.2 pk S0 pos0 seq0 sScan0 prev0 idx0 cur0 x hst (Or.inr (Or.inl h3)))
              | inr h4 =>
                cases h4 with
                | inl h5 => cases h5 with | intro j hj => exact hcur'_mem j hj
                | inr h6 =>
                  exact hlift x (ihk.2.2 pk S0 pos0 seq0 sScan0 prev0 idx0 cur0 x hst
                    (Or.inr (Or.inr (Or.inr h6))))
          . split at hpst
            . cases hpst
            . have hcont_case : S = S0 /\
                  sScan = (unionRegs (fun j => ((cur0.set idx0 (Ck.reg idx0)).get j).set)).union sScan0 /\
                  prev = some (cur0.set idx0 (Ck.reg idx0)) /\ cur = WFRegBuf.empty := by
                cases prev0 with
                | none =>
                  injection hpst with hS _ _ hsSc hpr _ hcur
                  exact And.intro hS.symm (And.intro hsSc.symm (And.intro hpr.symm hcur.symm))
                | some prevBuf =>
                  by_cases hpc : prevBuf = cur0.set idx0 ((wfMWMRCfgAt hb sigma k).reg idx0)
                  . simp only [hpc, ite_true] at hpst
                    dsimp only [wfMWMRFromAtomScan] at hpst
                    cases hsc : applyWFScan hb pk S0 pos0
                        (fun j => ((cur0.set idx0 ((wfMWMRCfgAt hb sigma k).reg idx0)).get j).set) with
                    | done _ _ => rw [hsc] at hpst; cases hpst
                    | poisedWrite _ _ => rw [hsc] at hpst; cases hpst
                    | idle => rw [hsc] at hpst; cases hpst
                    | poisedScan _ _ => rw [hsc] at hpst; cases hpst
                  . simp only [hpc, ite_false] at hpst
                    injection hpst with hS _ _ hsSc hpr _ hcur
                    exact And.intro hS.symm (And.intro hsSc.symm (And.intro hpr.symm hcur.symm))
              rw [hcont_case.1, hcont_case.2.1, hcont_case.2.2.1, hcont_case.2.2.2] at hx
              cases hx with
              | inl h1 => exact hlift x (ihk.2.2 pk S0 pos0 seq0 sScan0 prev0 idx0 cur0 x hst (Or.inl h1))
              | inr h2 =>
                cases h2 with
                | inl h3 =>
                  cases (NatSet.mem_union x _ _).mp h3 with
                  | inl hr => cases (mem_unionRegs _ x).mp hr with | intro j hj => exact hcur'_mem j hj
                  | inr hs => exact hlift x (ihk.2.2 pk S0 pos0 seq0 sScan0 prev0 idx0 cur0 x hst (Or.inr (Or.inl hs)))
                | inr h4 =>
                  cases h4 with
                  | inl h5 => cases h5 with | intro _ hj => exact False.elim (NatSet.not_mem_empty _ hj)
                  | inr h6 =>
                    cases h6 with | intro pb hpb =>
                      injection hpb.1 with hpe; subst hpe
                      cases hpb.2 with | intro j hj => exact hcur'_mem j hj
      . rw [stepCfg_proc_other (wfMWMRAlg n b hb) Ck (sigma[k]'hk) hqp] at hpst
        exact hlift x (ihk.2.2 p S pos seq sScan prev idx cur x hpst hx)

/-- Lemma 5.12 (`lem:abort`): whenever `p` aborts inside `newScan` at step `k` (returning
`b * (b - 1) / 2 + p.val + 1`), at least `b` processes participate in `wfMWMRCfgAt hb sigma (k + 1)`. -/
theorem lemma_5_12_abort {n b : Nat} (hb : 0 < b) (sigma : Schedule n Unit) {k : Nat}
    (hk : k < sigma.length) {p : Fin n} {S : NatSet} {pos : Fin b} {seq : Nat}
    {sScan : NatSet} {prev : Option (WFRegBuf n b)} {idx : Fin b} {cur : WFRegBuf n b}
    (hp : (sigma[k]'hk).1 = p)
    (hst : (wfMWMRCfgAt hb sigma k).proc p = WFMWMRState.scan S pos seq sScan prev idx cur)
    (hab : b <= ((unionRegs (fun j =>
      ((cur.set idx ((wfMWMRCfgAt hb sigma k).reg idx)).get j).set)).union sScan).card) :
    b <= numParticipants (wfMWMRAlg n b hb) (wfMWMRCfgAt hb sigma (k + 1)) := by
  let A := wfMWMRAlg n b hb
  let Ck := wfMWMRCfgAt hb sigma k
  let sScan' := (unionRegs (fun j => ((cur.set idx (Ck.reg idx)).get j).set)).union sScan
  have hpart_k := wfMWMR_mem_participates hb sigma k (Nat.le_of_lt hk)
  have hreach : Reachable A Ck := Exists.intro (sigma.take k) rfl
  have hmem_part : forall x : Nat, sScan'.mem x ->
      Exists fun q : Fin n => q.val = x /\ participates A (wfMWMRCfgAt hb sigma (k + 1)) q = true := by
    intro x hx
    have hex_k : Exists fun q : Fin n => q.val = x /\ participates A Ck q = true := by
      cases (NatSet.mem_union x _ _).mp hx with
      | inr hs => exact hpart_k.2.2 p S pos seq sScan prev idx cur x hst (Or.inr (Or.inl hs))
      | inl hr =>
        cases (mem_unionRegs _ x).mp hr with | intro j hj =>
          by_cases hji : j = idx
          . subst hji; simp only [WFRegBuf.set, updateFn_same] at hj; exact hpart_k.1 j x hj
          . simp only [WFRegBuf.set, updateFn_other _ _ hji] at hj
            exact hpart_k.2.2 p S pos seq sScan prev idx cur x hst (Or.inr (Or.inr (Or.inl (Exists.intro j hj))))
    cases hex_k with | intro q hq =>
      rw [wfMWMRCfgAt_succ hb sigma hk]
      exact Exists.intro q (And.intro hq.1
        (oneShot_participates_reachable_step A (wfMWMRAlg_oneShot n b hb) hreach (sigma[k]'hk) q hq.2))
  have hcard_le : sScan'.card <= numParticipants A (wfMWMRCfgAt hb sigma (k + 1)) := by
    let P := (List.finRange n).filter (fun q => participates A (wfMWMRCfgAt hb sigma (k + 1)) q)
    have hmap : sScan'.elems.length <= (P.map Fin.val).length := by
      apply nodup_subset_length_le sScan'.nodup
      intro x hx
      cases hmem_part x hx with | intro q hq =>
        exact List.mem_map.mpr (Exists.intro q (And.intro
          (List.mem_filter.mpr (And.intro (List.mem_finRange q) hq.2)) hq.1))
    simp only [List.length_map] at hmap
    exact hmap
  have _ := hp
  exact Nat.le_trans hab hcard_le

/-- If `p` owns `ret` in `wfMWMRCfgAt hb sigma t` and its linearized atomic state is `poisedScan`,
then `p` aborted inside `newScan` at some step `< t`, so `b <= numParticipants`. -/
theorem wfMWMR_abort_implies_ge_b {n b : Nat} (hb : 0 < b) (sigma : Schedule n Unit) :
    forall t : Nat, t <= sigma.length ->
      forall p ret S pos,
        OwnsName (wfMWMRAlg n b hb) (wfMWMRCfgAt hb sigma t) p ret ->
        (wfAtomExec hb (wfAtomInitCfg n b) (wfLinPrefix hb sigma t)).proc p = WFAtomState.poisedScan S pos ->
        b <= numParticipants (wfMWMRAlg n b hb) (wfMWMRCfgAt hb sigma t) := by
  intro t ht
  induction t with
  | zero =>
    intro p ret _ _ hown _
    unfold OwnsName wfMWMRCfgAt at hown; simp [wfMWMRAlg, initCfg, wfMWMRPhase] at hown
  | succ k ih =>
    intro p ret S pos hown hps
    have hk : k < sigma.length := by omega
    let A := wfMWMRAlg n b hb
    have hreach : Reachable A (wfMWMRCfgAt hb sigma k) := Exists.intro (sigma.take k) rfl
    have hmono : numParticipants A (wfMWMRCfgAt hb sigma k) <=
        numParticipants A (wfMWMRCfgAt hb sigma (k + 1)) := by
      rw [wfMWMRCfgAt_succ hb sigma hk]
      exact oneShot_numParticipants_mono A (wfMWMRAlg_oneShot n b hb) hreach [sigma[k]'hk]
    have hsimk := wfMWMR_linearize_sim hb sigma k (by omega)
    by_cases hprev_done : Exists fun r0 => OwnsName A (wfMWMRCfgAt hb sigma k) p r0
    . cases hprev_done with | intro r0 hr0 =>
        have hsp := hsimk.2 p
        have hdone_k : Exists fun seq0 => (wfMWMRCfgAt hb sigma k).proc p = WFMWMRState.done r0 seq0 := by
          cases hmp : (wfMWMRCfgAt hb sigma k).proc p with
          | done r' s' =>
            unfold OwnsName at hr0; rw [hmp] at hr0; dsimp only [A, wfMWMRAlg, wfMWMRPhase] at hr0
            injection hr0 with heq; subst heq; exact Exists.intro s' rfl
          | idle => unfold OwnsName at hr0; rw [hmp] at hr0; cases hr0
          | poisedWrite _ _ _ => unfold OwnsName at hr0; rw [hmp] at hr0; cases hr0
          | scan _ _ _ _ _ _ _ => unfold OwnsName at hr0; rw [hmp] at hr0; cases hr0
        cases hdone_k with | intro seq0 hdk =>
          rw [hdk] at hsp
          cases hsp with
          | inl hda =>
            exfalso
            cases hda with | intro Sd hSd =>
              have hstay : (wfAtomExec hb (wfAtomInitCfg n b) (wfLinPrefix hb sigma (k + 1))).proc p =
                  WFAtomState.done Sd r0 := by
                simp only [wfLinPrefix, wfAtomExec_append]
                have hstep_done : forall xs C, C.proc p = WFAtomState.done Sd r0 ->
                    (wfAtomExec hb C xs).proc p = WFAtomState.done Sd r0 := by
                  intro xs
                  induction xs with
                  | nil => intro _ h; exact h
                  | cons q rest ihx =>
                    intro C hC; dsimp only [wfAtomExec]
                    apply ihx
                    by_cases hqp : p = q
                    . subst hqp; unfold wfAtomStep; rw [hC]; exact hC
                    . rw [wfAtomStep_proc_other hb C hqp]; exact hC
                exact hstep_done _ _ hSd
              rw [hstay] at hps; cases hps
          | inr hab =>
            cases hab.2 with | intro Sa hSa => cases hSa with | intro posa hpsa =>
              exact Nat.le_trans (ih (by omega) p r0 Sa posa hr0 hpsa) hmono
    . have hp_step : (sigma[k]'hk).1 = p := by
        by_cases heq : (sigma[k]'hk).1 = p
        . exact heq
        . exfalso; apply hprev_done; refine Exists.intro ret ?_
          unfold OwnsName at hown |-
          rw [wfMWMRCfgAt_succ hb sigma hk, stepCfg_proc_other A _ _ (Ne.symm heq)] at hown
          exact hown
      cases hmp : (wfMWMRCfgAt hb sigma k).proc p with
      | done r0 _ =>
        exfalso; apply hprev_done; refine Exists.intro r0 ?_
        unfold OwnsName; dsimp only [A, wfMWMRAlg]; rw [hmp]; rfl
      | idle =>
        exfalso; unfold OwnsName at hown; rw [wfMWMRCfgAt_succ hb sigma hk] at hown
        dsimp only [A, stepCfg, wfMWMRAlg] at hown; rw [hp_step, hmp] at hown
        simp only [wfMWMRAction, updateFn_same, wfMWMRPhase] at hown; cases hown
      | poisedWrite _ _ _ =>
        exfalso; unfold OwnsName at hown; rw [wfMWMRCfgAt_succ hb sigma hk] at hown
        dsimp only [A, stepCfg, wfMWMRAlg] at hown; rw [hp_step, hmp] at hown
        simp only [wfMWMRAction, updateFn_same, wfMWMRPhase] at hown; cases hown
      | scan S0 pos0 seq0 sScan0 prev0 idx0 cur0 =>
        unfold OwnsName at hown; rw [wfMWMRCfgAt_succ hb sigma hk] at hown
        dsimp only [A, stepCfg, wfMWMRAlg] at hown; rw [hp_step, hmp] at hown
        simp only [wfMWMRAction, updateFn_same] at hown
        by_cases hlt : idx0.val + 1 < b
        . simp only [hlt, dite_true, wfMWMRPhase] at hown; cases hown
        . simp only [hlt, dite_false] at hown
          by_cases hab : b <= ((unionRegs (fun j =>
              ((cur0.set idx0 ((wfMWMRCfgAt hb sigma k).reg idx0)).get j).set)).union sScan0).card
          . exact lemma_5_12_abort hb sigma hk hp_step hmp hab
          . exfalso
            simp only [hab, ite_false] at hown
            cases prev0 with
            | none => cases hown
            | some prevBuf =>
              by_cases heq : prevBuf = cur0.set idx0 ((wfMWMRCfgAt hb sigma k).reg idx0)
              . have hlast : idx0.val + 1 = b := by omega
                have hnk := nextCollectEnd_step hb sigma p hk
                simp only [hp_step, ite_true, hmp, hlast, ite_true, decide_eq_false hab] at hnk
                have hsp := hsimk.2 p; rw [hmp] at hsp; dsimp only [WFSyncProc] at hsp
                rw [hnk] at hsp; have hsp2 := hsp.2; dsimp only at hsp2
                rw [ite_eq_left_of_eq_true _ _ (eq_true heq)] at hsp2
                simp only [heq, ite_true] at hown
                dsimp only [wfMWMRFromAtomScan] at hown
                cases hsc : applyWFScan hb p S0 pos0
                    (fun j => ((cur0.set idx0 ((wfMWMRCfgAt hb sigma k).reg idx0)).get j).set) with
                | done Sd rd =>
                  rw [<- heq] at hsc; rw [hsc] at hsp2
                  have hstay : (wfAtomExec hb (wfAtomInitCfg n b) (wfLinPrefix hb sigma (k + 1))).proc p =
                      WFAtomState.done Sd rd := by
                    simp only [wfLinPrefix, wfAtomExec_append]
                    have hlin0 : wfLinStepAt hb sigma k = [] := by
                      unfold wfLinStepAt; simp only [hk, dite_true, hp_step, hmp, hlast, ite_true,
                        hab, ite_false, heq, decide_true, ite_true]
                    rw [hlin0]; exact hsp2
                  rw [hstay] at hps; cases hps
                | poisedWrite _ _ => rw [hsc] at hown; cases hown
                | idle => rw [hsc] at hown; cases hown
                | poisedScan _ _ => rw [hsc] at hown; cases hown
              . simp only [heq, ite_false] at hown; cases hown

/-- Helper: every process in `wfLinPrefix hb sigma t` participates at step `t` in `wfMWMRAlg`. -/
theorem wfLinPrefix_mem_participates {n b : Nat} (hb : 0 < b) (sigma : Schedule n Unit)
    {t : Nat} (ht : t <= sigma.length) (q : Fin n)
    (hm : Membership.mem (wfLinPrefix hb sigma t) q) :
    participates (wfMWMRAlg n b hb) (wfMWMRCfgAt hb sigma t) q = true := by
  induction t with
  | zero => cases hm
  | succ k ih =>
    have hk : k < sigma.length := by omega
    have hreach : Reachable (wfMWMRAlg n b hb) (wfMWMRCfgAt hb sigma k) :=
      Exists.intro (sigma.take k) rfl
    rw [wfLinPrefix] at hm
    cases List.mem_append.mp hm with
    | inl hm_prev =>
      rw [wfMWMRCfgAt_succ hb sigma hk]
      exact oneShot_participates_reachable_step (wfMWMRAlg n b hb)
        (wfMWMRAlg_oneShot n b hb) hreach (sigma[k]'hk) q (ih (by omega) hm_prev)
    | inr hm_step =>
      have hqp : q = (sigma[k]'hk).1 := by
        unfold wfLinStepAt at hm_step; simp only [hk, dite_true] at hm_step
        cases hmp : (wfMWMRCfgAt hb sigma k).proc (sigma[k]'hk).1 with
        | idle => rw [hmp] at hm_step; cases hm_step with | head => rfl | tail _ h => cases h
        | poisedWrite _ _ _ => rw [hmp] at hm_step; cases hm_step with | head => rfl | tail _ h => cases h
        | done _ _ => rw [hmp] at hm_step; cases hm_step
        | scan _ _ _ sScan prev idx cur =>
          rw [hmp] at hm_step; dsimp only at hm_step
          by_cases h1 : idx.val + 1 = b
          . simp only [h1, ite_true] at hm_step
            by_cases h2 : b <= ((unionRegs (fun j =>
                ((cur.set idx ((wfMWMRCfgAt hb sigma k).reg idx)).get j).set)).union sScan).card
            . simp only [h2, ite_true] at hm_step; cases hm_step
            . simp only [h2, ite_false] at hm_step
              have hm_tail : Membership.mem (match nextCollectEnd hb sigma (sigma[k]'hk).1 (k + 1) with
                  | some (_, (cnext, false)) =>
                    if cur.set idx ((wfMWMRCfgAt hb sigma k).reg idx) = cnext then [(sigma[k]'hk).1] else []
                  | _ => []) q := by
                cases prev with
                | none => simp only [Bool.false_eq_true, ite_false] at hm_step; exact hm_step
                | some prevBuf =>
                  dsimp only at hm_step
                  by_cases hpc : prevBuf = cur.set idx ((wfMWMRCfgAt hb sigma k).reg idx)
                  . simp only [hpc, decide_true, ite_true] at hm_step; cases hm_step
                  . simp only [hpc, decide_false, Bool.false_eq_true, ite_false] at hm_step; exact hm_step
              cases hnx : nextCollectEnd hb sigma (sigma[k]'hk).1 (k + 1) with
              | none => rw [hnx] at hm_tail; cases hm_tail
              | some res =>
                rw [hnx] at hm_tail
                cases res with | mk _ pr => cases pr with | mk cn ab =>
                  cases ab with
                  | true => cases hm_tail
                  | false =>
                    by_cases h4 : cur.set idx ((wfMWMRCfgAt hb sigma k).reg idx) = cn
                    . simp only [h4, ite_true] at hm_tail
                      cases hm_tail with | head => rfl | tail _ h => cases h
                    . simp only [h4, ite_false] at hm_tail; cases hm_tail
          . simp only [h1, ite_false] at hm_step; cases hm_step
      subst hqp
      rw [wfMWMRCfgAt_succ hb sigma hk]
      unfold participates; dsimp only [stepCfg, wfMWMRAlg]
      cases hmp : (wfMWMRCfgAt hb sigma k).proc (sigma[k]'hk).1 with
      | idle => simp [wfMWMRAction, wfMWMRPhase, ProcPhase.participates]
      | poisedWrite _ _ _ => simp [wfMWMRAction, wfMWMRPhase, ProcPhase.participates]
      | done _ _ => dsimp only [wfMWMRAction]; rw [hmp]; rfl
      | scan S pos seq sScan prev idx cur =>
        simp only [wfMWMRAction, updateFn_same]
        split
        . rfl
        . split
          . rfl
          . cases prev with
            | none => rfl
            | some prevBuf =>
              by_cases hpc : prevBuf = cur.set idx ((wfMWMRCfgAt hb sigma k).reg idx)
              . simp only [hpc, ite_true]
                dsimp only [wfMWMRFromAtomScan]; cases applyWFScan hb _ S pos _ <;> rfl
              . simp only [hpc, ite_false]; rfl

/-- Step-bounded wait-freedom helper (Lemmas 5.13-5.15 unified): during a single `newScan` episode
(fixed `seq`), process `p` can execute at most `3 * b * ((b - 1) * totalWriteBound b + 1) - 1`
read steps without leaving `scan`. -/
def wfScanStepBound (b : Nat) : Nat :=
  3 * b * ((b - 1) * totalWriteBound b + 1)

/-- Total per-process step bound for `wfMWMRAlg`:
`1 + totalWriteBound b * (1 + wfScanStepBound b)`. -/
def wfTotalStepBound (b : Nat) : Nat :=
  1 + totalWriteBound b * (1 + wfScanStepBound b)

/-- Lemmas 5.13-5.15 (`lem:3mRead`, `lem:mWriter`, `lem:allScans`): for any fixed write sequence
number `s`, process `p` takes fewer than `wfScanStepBound b` steps in state `scan _ _ s _ _ _ _`
across any schedule `sigma` of `wfMWMRAlg` (`2 <= b`). -/
theorem wfMWMR_scan_read_bound {n b : Nat} (hb : 2 <= b) (sigma : Schedule n Unit)
    (p : Fin n) (s : Nat) :
    let hb0 : 0 < b := by omega
    let scanSteps := (List.range sigma.length).filter (fun t =>
      if ht : t < sigma.length then
        if (sigma[t]'ht).1 = p then
          match (wfMWMRCfgAt hb0 sigma t).proc p with
          | WFMWMRState.scan _ _ seq _ _ _ _ => decide (seq = s)
          | _ => false
        else false
      else false)
    scanSteps.length < wfScanStepBound b := by
  intro hb0 scanSteps
  by_cases hlt : scanSteps.length < wfScanStepBound b
  . exact hlt
  . exfalso
    let M := (b - 1) * totalWriteBound b + 1
    have hlen_ge : 3 * b * M <= scanSteps.length := by
      dsimp only [wfScanStepBound, M] at *; omega
    have hsorted_scan : isSortedLT scanSteps := by
      have hfilt_sorted : forall (xs : List Nat) (f : Nat -> Bool),
          isSortedLT xs -> isSortedLT (xs.filter f) := by
        intro xs f hs
        induction xs with
        | nil => trivial
        | cons a rest ih =>
          simp only [List.filter_cons]
          cases f a with
          | false => exact ih (isSortedLT_tail hs)
          | true =>
            have hrec := ih (isSortedLT_tail hs)
            cases hfr : rest.filter f with
            | nil => trivial
            | cons y ys =>
              rw [hfr] at hrec
              refine And.intro (isSortedLT_head_lt hs y ?_) hrec
              have hy : Membership.mem (rest.filter f) y := by rw [hfr]; exact List.mem_cons_self
              exact (List.mem_filter.mp hy).1
      have hrange_sorted : forall m off : Nat, isSortedLT ((List.range m).map (fun i => i + off)) := by
        intro m
        induction m with
        | zero => intro _; trivial
        | succ m' ih =>
          intro off
          cases m' with
          | zero => simp [List.range_succ]; trivial
          | succ m'' =>
            have h1 : (List.range (m'' + 2)).map (fun i => i + off) =
                off :: (List.range (m'' + 1)).map (fun i => i + (off + 1)) := by
              rw [List.range_succ_eq_map, List.map_cons, List.map_map]
              simp only [Nat.zero_add]
              congr 1
              apply List.map_congr_left; intro x _; dsimp only [Function.comp]; omega
            have h2 : (List.range (m'' + 1)).map (fun i => i + (off + 1)) =
                (off + 1) :: (List.range m'').map (fun i => i + (off + 2)) := by
              rw [List.range_succ_eq_map, List.map_cons, List.map_map]
              simp only [Nat.zero_add]
              congr 1
              apply List.map_congr_left; intro x _; dsimp only [Function.comp]; omega
            have htail := ih (off + 1)
            rw [h1]; rw [h2] at htail |-; exact And.intro (Nat.lt_succ_self off) htail
      have hr : List.range sigma.length = (List.range sigma.length).map (fun i => i + 0) := by
        simp
      dsimp only [scanSteps]; rw [hr]; exact hfilt_sorted _ _ (hrange_sorted sigma.length 0)
    have hmono_scan : forall i j : Nat, (hi : i < scanSteps.length) -> (hj : j < scanSteps.length) ->
        i < j -> scanSteps[i]'hi < scanSteps[j]'hj := by
      have hgen : forall xs : List Nat, isSortedLT xs ->
          forall i j : Nat, (hi : i < xs.length) -> (hj : j < xs.length) ->
            i < j -> xs[i]'hi < xs[j]'hj := by
        intro xs hs
        induction xs with
        | nil => intro _ _ hi; cases hi
        | cons a rest ih =>
          intro i j hi hj hij
          cases i with
          | zero =>
            cases j with
            | zero => omega
            | succ j' =>
              simp only [List.getElem_cons_zero, List.getElem_cons_succ]
              exact isSortedLT_head_lt hs _ (List.getElem_mem _)
          | succ i' =>
            cases j with
            | zero => omega
            | succ j' =>
              simp only [List.getElem_cons_succ]
              exact ih (isSortedLT_tail hs) i' j' (by simp at hi; omega) (by simp at hj; omega) (by omega)
      exact hgen scanSteps hsorted_scan
    have hscan_mem_spec : forall i : Nat, (hi : i < scanSteps.length) ->
        let t := scanSteps[i]'hi
        Exists fun ht : t < sigma.length =>
          (sigma[t]'ht).1 = p /\
          Exists fun S => Exists fun pos => Exists fun sScan =>
            Exists fun prev => Exists fun idx => Exists fun cur =>
              (wfMWMRCfgAt hb0 sigma t).proc p = WFMWMRState.scan S pos s sScan prev idx cur := by
      intro i hi
      have hmem := List.mem_filter.mp (List.getElem_mem hi)
      have hpred := hmem.2
      split at hpred
      . next ht =>
        split at hpred
        . next hp =>
          cases hst : (wfMWMRCfgAt hb0 sigma (scanSteps[i]'hi)).proc p with
          | scan S pos seq sScan prev idx cur =>
            rw [hst] at hpred
            have hseq : seq = s := of_decide_eq_true hpred
            subst hseq
            exact Exists.intro ht (And.intro hp (Exists.intro S (Exists.intro pos
              (Exists.intro sScan (Exists.intro prev (Exists.intro idx (Exists.intro cur hst)))))))
          | idle => rw [hst] at hpred; cases hpred
          | poisedWrite _ _ _ => rw [hst] at hpred; cases hpred
          | done _ _ => rw [hst] at hpred; cases hpred
        . cases hpred
      . cases hpred
    have hbetween_no_p : forall i : Nat, (hi1 : i + 1 < scanSteps.length) ->
        forall t, scanSteps[i]'(by omega) < t -> t <= scanSteps[i + 1]'hi1 ->
          (wfMWMRCfgAt hb0 sigma t).proc p =
            (wfMWMRCfgAt hb0 sigma (scanSteps[i]'(by omega) + 1)).proc p := by
      intro i hi1 t ht1 ht2
      have hst_i := hscan_mem_spec i (by omega)
      have hst_n := hscan_mem_spec (i + 1) hi1
      cases hst_i with | intro hti h1 => cases hst_n with | intro htn h2 =>
        have hstep_seq_eq : ((wfMWMRCfgAt hb0 sigma (scanSteps[i]'(by omega) + 1)).proc p).seqOf = s := by
          have hm1 := wfMWMR_seq_mono hb0 sigma p
            (by omega : scanSteps[i]'(by omega) <= scanSteps[i]'(by omega) + 1) (by omega)
          have hm2 := wfMWMR_seq_mono hb0 sigma p
            (by omega : scanSteps[i]'(by omega) + 1 <= scanSteps[i + 1]'hi1) (by omega)
          cases h1.2 with | intro S hS => cases hS with | intro pos hpos => cases hpos with | intro sSc hsSc =>
            cases hsSc with | intro pr hpr => cases hpr with | intro id hid => cases hid with | intro cr hcr =>
              cases h2.2 with | intro S2 hS2 => cases hS2 with | intro pos2 hpos2 =>
                cases hpos2 with | intro sSc2 hsSc2 => cases hsSc2 with | intro pr2 hpr2 =>
                  cases hpr2 with | intro id2 hid2 => cases hid2 with | intro cr2 hcr2 =>
                    rw [hcr] at hm1; rw [hcr2] at hm2
                    have hm1' : s <= ((wfMWMRCfgAt hb0 sigma (scanSteps[i]'(by omega) + 1)).proc p).seqOf := hm1
                    have hm2' : ((wfMWMRCfgAt hb0 sigma (scanSteps[i]'(by omega) + 1)).proc p).seqOf <= s := hm2
                    omega
        have hno_p : forall (m : Nat), scanSteps[i]'(by omega) < m ->
            forall (hm2 : m < scanSteps[i + 1]'hi1),
              Not ((sigma[m]'(by omega)).1 = p) := by
          intro m hm1 hm2 hpm
          have hm_lt : m < sigma.length := by omega
          have hm_seq : ((wfMWMRCfgAt hb0 sigma m).proc p).seqOf = s := by
            have h1' := wfMWMR_seq_mono hb0 sigma p (by omega : scanSteps[i]'(by omega) + 1 <= m) (by omega)
            have h2' := wfMWMR_seq_mono hb0 sigma p (by omega : m <= scanSteps[i + 1]'hi1) (by omega)
            cases h2.2 with | intro _ ha => cases ha with | intro _ hb' => cases hb' with | intro _ hc =>
              cases hc with | intro _ hd => cases hd with | intro _ he => cases he with | intro _ hf =>
                rw [hf] at h2'
                have h2'' : ((wfMWMRCfgAt hb0 sigma m).proc p).seqOf <= s := h2'
                omega
          have hm_scan : Exists fun S => Exists fun pos => Exists fun sSc =>
              Exists fun pr => Exists fun id => Exists fun cr =>
                (wfMWMRCfgAt hb0 sigma m).proc p = WFMWMRState.scan S pos s sSc pr id cr := by
            cases hstm : (wfMWMRCfgAt hb0 sigma m).proc p with
            | scan S pos seq sSc pr id cr =>
              rw [hstm] at hm_seq; dsimp only [WFMWMRState.seqOf] at hm_seq; subst hm_seq
              exact Exists.intro S (Exists.intro pos (Exists.intro sSc
                (Exists.intro pr (Exists.intro id (Exists.intro cr rfl)))))
            | idle =>
              have hmono0 : forall u, scanSteps[i]'(by omega) <= u -> u <= sigma.length ->
                  Not ((wfMWMRCfgAt hb0 sigma u).proc p = WFMWMRState.idle) := by
                intro u hu1 hu2 hi_u
                have hpart := oneShot_participates_exec (wfMWMRAlg n b hb0) (wfMWMRAlg_oneShot n b hb0)
                  (Exists.intro (sigma.take (scanSteps[i]'(by omega))) rfl)
                  ((sigma.take u).drop (scanSteps[i]'(by omega))) p
                have hpart_i : participates (wfMWMRAlg n b hb0)
                    (wfMWMRCfgAt hb0 sigma (scanSteps[i]'(by omega))) p = true := by
                  cases h1.2 with | intro _ h1a => cases h1a with | intro _ h1b => cases h1b with | intro _ h1c =>
                    cases h1c with | intro _ h1d => cases h1d with | intro _ h1e => cases h1e with | intro _ h1f =>
                      unfold participates; dsimp only [wfMWMRAlg]; rw [h1f]; rfl
                have htake_eq : sigma.take (scanSteps[i]'(by omega)) ++
                    (sigma.take u).drop (scanSteps[i]'(by omega)) = sigma.take u := by
                  have hpre : (sigma.take u).take (scanSteps[i]'(by omega)) =
                      sigma.take (scanSteps[i]'(by omega)) := by
                    rw [List.take_take, Nat.min_eq_left hu1]
                  rw [<- hpre, List.take_append_drop]
                have hpart_u := hpart hpart_i
                unfold wfMWMRCfgAt at hpart_u; rw [<- exec_append, htake_eq] at hpart_u
                unfold participates at hpart_u; dsimp only [wfMWMRAlg] at hpart_u
                change (wfMWMRPhase ((wfMWMRCfgAt hb0 sigma u).proc p)).participates = true at hpart_u
                rw [hi_u] at hpart_u; cases hpart_u
              exact False.elim (hmono0 m (by omega) (by omega) hstm)
            | poisedWrite _ _ _ =>
              have hm_next : ((wfMWMRCfgAt hb0 sigma (m + 1)).proc p).seqOf = s + 1 := by
                rw [wfMWMRCfgAt_succ hb0 sigma hm_lt]; dsimp only [stepCfg, wfMWMRAlg]
                rw [hpm, hstm]; simp only [wfMWMRAction, updateFn_same]
                rw [hstm] at hm_seq; dsimp only [WFMWMRState.seqOf] at hm_seq |-; omega
              have hle_n := wfMWMR_seq_mono hb0 sigma p (by omega : m + 1 <= scanSteps[i + 1]'hi1) (by omega)
              cases h2.2 with | intro _ h2a => cases h2a with | intro _ h2b => cases h2b with | intro _ h2c =>
                cases h2c with | intro _ h2d => cases h2d with | intro _ h2e => cases h2e with | intro _ h2f =>
                  rw [h2f] at hle_n
                  have hle_n' : ((wfMWMRCfgAt hb0 sigma (m + 1)).proc p).seqOf <= s := hle_n
                  omega
            | done ret seq =>
              have hstay := oneShot_ownsName_persist (wfMWMRAlg n b hb0) (wfMWMRAlg_oneShot n b hb0)
                (wfMWMRCfgAt hb0 sigma m)
                ((sigma.take (scanSteps[i + 1]'hi1)).drop m) p ret
                (by unfold OwnsName; dsimp only [wfMWMRAlg]; rw [hstm]; rfl)
              have htake_eq : sigma.take m ++ (sigma.take (scanSteps[i + 1]'hi1)).drop m =
                  sigma.take (scanSteps[i + 1]'hi1) := by
                have hpre : (sigma.take (scanSteps[i + 1]'hi1)).take m = sigma.take m := by
                  rw [List.take_take, Nat.min_eq_left (by omega)]
                rw [<- hpre, List.take_append_drop]
              unfold wfMWMRCfgAt at hstay; rw [<- exec_append, htake_eq] at hstay
              unfold OwnsName at hstay; dsimp only [wfMWMRAlg] at hstay
              change wfMWMRPhase ((wfMWMRCfgAt hb0 sigma (scanSteps[i + 1]'hi1)).proc p) =
                ProcPhase.ownsName ret at hstay
              cases h2.2 with | intro _ h2a => cases h2a with | intro _ h2b => cases h2b with | intro _ h2c =>
                cases h2c with | intro _ h2d => cases h2d with | intro _ h2e => cases h2e with | intro _ h2f =>
                  rw [h2f] at hstay; cases hstay
          have hm_in : Membership.mem scanSteps m := by
            apply List.mem_filter.mpr
            refine And.intro (List.mem_range.mpr hm_lt) ?_
            simp only [hm_lt, dite_true, hpm, ite_true]
            cases hm_scan with | intro _ ha => cases ha with | intro _ hb' => cases hb' with | intro _ hc =>
              cases hc with | intro _ hd => cases hd with | intro _ he => cases he with | intro _ hf =>
                rw [hf]; exact decide_eq_true rfl
          cases List.getElem_of_mem hm_in with | intro j hj =>
            cases hj with | intro hjlt hjeq =>
              by_cases hji : j <= i
              . by_cases hje : j = i
                . subst hje; omega
                . have hlt' := hmono_scan j i hjlt (by omega) (by omega); omega
              . by_cases hje : j = i + 1
                . subst hje; omega
                . have hlt' := hmono_scan (i + 1) j hi1 hjlt (by omega); omega
        have hstay_t : forall u : Nat, scanSteps[i]'(by omega) < u -> u <= scanSteps[i + 1]'hi1 ->
            (wfMWMRCfgAt hb0 sigma u).proc p =
              (wfMWMRCfgAt hb0 sigma (scanSteps[i]'(by omega) + 1)).proc p := by
          intro u
          induction u with
          | zero => intro h; omega
          | succ u' ihu =>
            intro hu1 hu2
            by_cases hu : u' = scanSteps[i]'(by omega)
            . rw [hu]
            . rw [wfMWMRCfgAt_succ hb0 sigma (by omega : u' < sigma.length)]
              rw [stepCfg_proc_other (wfMWMRAlg n b hb0) _ _ (Ne.symm (hno_p u' (by omega) (by omega)))]
              exact ihu (by omega) (by omega)
        exact hstay_t t ht1 ht2
    have hstep_scan : forall i : Nat, (hi1 : i + 1 < scanSteps.length) ->
        let t := scanSteps[i]'(by omega)
        let t' := scanSteps[i + 1]'hi1
        forall S pos sScan prev idx cur,
          (wfMWMRCfgAt hb0 sigma t).proc p = WFMWMRState.scan S pos s sScan prev idx cur ->
          let cur' := cur.set idx ((wfMWMRCfgAt hb0 sigma t).reg idx)
          (if h : idx.val + 1 < b then
            (wfMWMRCfgAt hb0 sigma t').proc p =
              WFMWMRState.scan S pos s sScan prev (Fin.mk (idx.val + 1) h) cur'
           else
            let sScan' := (unionRegs (fun j => (cur'.get j).set)).union sScan
            sScan'.card < b /\
            (forall pb, prev = some pb -> Not (pb = cur')) /\
            (wfMWMRCfgAt hb0 sigma t').proc p =
              WFMWMRState.scan S pos s sScan' (some cur') (Fin.mk 0 hb0) WFRegBuf.empty) := by
      intro i hi1 t t' S pos sScan prev idx cur hst cur'
      have hti_sp := hscan_mem_spec i (by omega)
      have htn_sp := hscan_mem_spec (i + 1) hi1
      cases hti_sp with | intro hti h1 => cases htn_sp with | intro htn h2 =>
        have hlt_tt' : t < t' := hmono_scan i (i + 1) (by omega) hi1 (Nat.lt_succ_self i)
        have hst_next : (wfMWMRCfgAt hb0 sigma t').proc p =
            (wfMWMRCfgAt hb0 sigma (t + 1)).proc p := by
          by_cases h1eq : t + 1 = t'
          . rw [h1eq]
          . exact hbetween_no_p i hi1 t' (by omega) (by omega)
        rw [hst_next, wfMWMRCfgAt_succ hb0 sigma hti]
        dsimp only [stepCfg, wfMWMRAlg]
        rw [h1.1, hst]; simp only [wfMWMRAction, updateFn_same]
        by_cases hlt : idx.val + 1 < b
        . simp only [hlt, dite_true]; rfl
        . simp only [hlt, dite_false]
          have hst_t'_scan : Exists fun S2 => Exists fun pos2 => Exists fun sSc2 =>
              Exists fun pr2 => Exists fun id2 => Exists fun cr2 =>
                (wfMWMRCfgAt hb0 sigma (t + 1)).proc p = WFMWMRState.scan S2 pos2 s sSc2 pr2 id2 cr2 := by
            rw [<- hst_next]; exact h2.2
          have hnot_ab : ((unionRegs (fun j => (cur'.get j).set)).union sScan).card < b := by
            by_cases hab : b <= ((unionRegs (fun j => (cur'.get j).set)).union sScan).card
            . exfalso
              have hdone1 : (wfMWMRCfgAt hb0 sigma (t + 1)).proc p =
                  WFMWMRState.done (b * (b - 1) / 2 + p.val + 1) s := by
                rw [wfMWMRCfgAt_succ hb0 sigma hti]; dsimp only [stepCfg, wfMWMRAlg]
                rw [h1.1, hst]; simp only [wfMWMRAction, updateFn_same, hlt, dite_false]
                have hab' : b <= ((unionRegs (fun j =>
                    ((cur.set idx ((wfMWMRCfgAt hb0 sigma (scanSteps[i]'(by omega))).reg idx)).get j).set)).union
                      sScan).card := hab
                simp only [hab', ite_true]
              cases hst_t'_scan with | intro _ ha => cases ha with | intro _ hb' => cases hb' with | intro _ hc =>
                cases hc with | intro _ hd => cases hd with | intro _ he => cases he with | intro _ hf =>
                  rw [hdone1] at hf; cases hf
            . omega
          have hne_prev : forall pb, prev = some pb -> Not (pb = cur') := by
            intro pb hpb heq
            have hnot_sc : (wfMWMRCfgAt hb0 sigma (t + 1)).proc p =
                wfMWMRFromAtomScan hb0 p S pos s (fun j => (cur'.get j).set) := by
              rw [wfMWMRCfgAt_succ hb0 sigma hti]; dsimp only [stepCfg, wfMWMRAlg]
              rw [h1.1, hst]; simp only [wfMWMRAction, updateFn_same, hlt, dite_false]
              have hnab : Not (b <= ((unionRegs (fun j =>
                  ((cur.set idx ((wfMWMRCfgAt hb0 sigma (scanSteps[i]'(by omega))).reg idx)).get j).set)).union
                    sScan).card) := Nat.not_le.mpr hnot_ab
              have hpb' : prev = some pb := hpb
              have heq' : pb = cur.set idx ((wfMWMRCfgAt hb0 sigma (scanSteps[i]'(by omega))).reg idx) := heq
              simp only [hnab, ite_false, hpb', heq', ite_true]; rfl
            cases hst_t'_scan with | intro _ ha => cases ha with | intro _ hb' => cases hb' with | intro _ hc =>
              cases hc with | intro _ hd => cases hd with | intro _ he => cases he with | intro _ hf =>
                rw [hnot_sc] at hf; dsimp only [wfMWMRFromAtomScan] at hf
                cases hsc : applyWFScan hb0 p S pos (fun j => (cur'.get j).set) with
                | done _ _ => rw [hsc] at hf; cases hf
                | poisedWrite _ _ => rw [hsc] at hf; cases hf
                | idle => rw [hsc] at hf; cases hf
                | poisedScan _ _ => rw [hsc] at hf; cases hf
          have hnab : Not (b <= ((unionRegs (fun j =>
              ((cur.set idx ((wfMWMRCfgAt hb0 sigma (scanSteps[i]'(by omega))).reg idx)).get j).set)).union
                sScan).card) := Nat.not_le.mpr hnot_ab
          refine And.intro hnot_ab (And.intro hne_prev ?_)
          simp only [hnab, ite_false]
          cases prev with
          | none => rfl
          | some pb =>
            have hne' : Not (pb = cur.set idx ((wfMWMRCfgAt hb0 sigma (scanSteps[i]'(by omega))).reg idx)) :=
              hne_prev pb rfl
            simp only [hne', ite_false]; rfl
    have hidx_step : forall i : Nat, (hi1 : i + 1 < scanSteps.length) ->
        forall S pos sScan prev idx cur S' pos' sScan' prev' idx' cur',
          (wfMWMRCfgAt hb0 sigma (scanSteps[i]'(by omega))).proc p =
            WFMWMRState.scan S pos s sScan prev idx cur ->
          (wfMWMRCfgAt hb0 sigma (scanSteps[i + 1]'hi1)).proc p =
            WFMWMRState.scan S' pos' s sScan' prev' idx' cur' ->
          idx'.val = (idx.val + 1) % b /\ sScan.subset sScan' := by
      intro i hi1 S pos sScan prev idx cur S' pos' sScan' prev' idx' cur' h1 h2
      have hst := hstep_scan i hi1 S pos sScan prev idx cur h1
      by_cases hlt : idx.val + 1 < b
      . simp only [hlt, dite_true] at hst
        rw [hst] at h2; injection h2 with _ _ _ hs _ hidx _
        rw [<- hs, <- hidx]; dsimp only
        exact And.intro (Nat.mod_eq_of_lt hlt).symm (natSet_subset_refl _)
      . simp only [hlt, dite_false] at hst
        rw [hst.2.2] at h2; injection h2 with _ _ _ hs _ hidx _
        rw [<- hs, <- hidx]; dsimp only
        have heq : idx.val + 1 = b := by omega
        rw [heq, Nat.mod_self]
        exact And.intro rfl (natSet_subset_union_right _ _)
    have hsScan_mono : forall i j : Nat, (hi : i < scanSteps.length) -> (hj : j < scanSteps.length) ->
        i <= j ->
        forall S1 pos1 sSc1 pr1 id1 cr1 S2 pos2 sSc2 pr2 id2 cr2,
          (wfMWMRCfgAt hb0 sigma (scanSteps[i]'hi)).proc p = WFMWMRState.scan S1 pos1 s sSc1 pr1 id1 cr1 ->
          (wfMWMRCfgAt hb0 sigma (scanSteps[j]'hj)).proc p = WFMWMRState.scan S2 pos2 s sSc2 pr2 id2 cr2 ->
          sSc1.subset sSc2 := by
      intro i j hi hj hij
      induction j with
      | zero =>
        have hi0 : i = 0 := by omega
        subst hi0; intro S1 pos1 sSc1 pr1 id1 cr1 S2 pos2 sSc2 pr2 id2 cr2 h1 h2
        rw [h1] at h2; injection h2 with _ _ _ hs _ _ _; subst hs; exact natSet_subset_refl _
      | succ k ihk =>
        intro S1 pos1 sSc1 pr1 id1 cr1 S2 pos2 sSc2 pr2 id2 cr2 h1 h2
        by_cases heq : i = k + 1
        . subst heq; rw [h1] at h2; injection h2 with _ _ _ hs _ _ _; subst hs; exact natSet_subset_refl _
        . cases hscan_mem_spec k (by omega) with | intro _ hk_sp =>
            cases hk_sp.2 with | intro Sk hSk => cases hSk with | intro posk hposk =>
              cases hposk with | intro sSck hsSck => cases hsSck with | intro prk hprk =>
                cases hprk with | intro idk hidk => cases hidk with | intro crk hcrk =>
                  have hrec := ihk (by omega) (by omega) S1 pos1 sSc1 pr1 id1 cr1 Sk posk sSck prk idk crk h1 hcrk
                  have h1step := (hidx_step k hj Sk posk sSck prk idk crk S2 pos2 sSc2 pr2 id2 cr2 hcrk h2).2
                  exact natSet_subset_trans hrec h1step
    have hcollect_run : forall i0 : Nat, (hi_end : i0 + b < scanSteps.length) ->
        forall S pos sSc pr cr,
          (wfMWMRCfgAt hb0 sigma (scanSteps[i0]'(by omega))).proc p =
            WFMWMRState.scan S pos s sSc pr (Fin.mk 0 hb0) cr ->
          Exists fun c_out : WFRegBuf n b => Exists fun sSc_out : NatSet =>
            (wfMWMRCfgAt hb0 sigma (scanSteps[i0 + b]'hi_end)).proc p =
              WFMWMRState.scan S pos s sSc_out (some c_out) (Fin.mk 0 hb0) WFRegBuf.empty /\
            (forall pb, pr = some pb -> Not (pb = c_out)) /\
            (forall j : Fin b, c_out.get j = (wfMWMRCfgAt hb0 sigma (scanSteps[i0 + j.val]'(by omega))).reg j) /\
            (unionRegs (fun j => (c_out.get j).set)).subset sSc_out := by
      intro i0 hi_end S pos sSc pr cr hst0
      have hmid : forall (d : Nat) (hd : d < b),
          Exists fun cur_d : WFRegBuf n b =>
            (wfMWMRCfgAt hb0 sigma (scanSteps[i0 + d]'(by omega))).proc p =
              WFMWMRState.scan S pos s sSc pr (Fin.mk d hd) cur_d /\
            forall j : Fin b, j.val < d ->
              cur_d.get j = (wfMWMRCfgAt hb0 sigma (scanSteps[i0 + j.val]'(by omega))).reg j := by
        intro d
        induction d with
        | zero => intro _; exact Exists.intro cr (And.intro hst0 (fun _ h => by omega))
        | succ d' ihd =>
          intro hd
          cases ihd (by omega) with | intro cur_d hcd =>
            have hst := hstep_scan (i0 + d') (by omega) S pos sSc pr (Fin.mk d' (by omega)) cur_d hcd.1
            have hlt : d' + 1 < b := by omega
            simp only [hlt, dite_true] at hst
            refine Exists.intro (cur_d.set (Fin.mk d' (by omega))
              ((wfMWMRCfgAt hb0 sigma (scanSteps[i0 + d']'(by omega))).reg (Fin.mk d' (by omega))))
              (And.intro hst (fun j hj => ?_))
            by_cases hjd : j.val = d'
            . have hje : j = Fin.mk d' (by omega) := Fin.ext hjd
              rw [hje]; simp [WFRegBuf.set]
            . have hne : Not (j = Fin.mk d' (by omega)) := fun h => hjd (congrArg Fin.val h)
              simp only [WFRegBuf.set, updateFn_other _ _ hne]
              exact hcd.2 j (by omega)
      cases hmid (b - 1) (by omega) with | intro cur_last hcl =>
        have hst := hstep_scan (i0 + (b - 1)) (by omega) S pos sSc pr (Fin.mk (b - 1) (by omega)) cur_last hcl.1
        have hnot_lt : Not ((b - 1) + 1 < b) := by omega
        simp only [hnot_lt, dite_false] at hst
        let c_out := cur_last.set (Fin.mk (b - 1) (by omega))
          ((wfMWMRCfgAt hb0 sigma (scanSteps[i0 + (b - 1)]'(by omega))).reg (Fin.mk (b - 1) (by omega)))
        let sSc_out := (unionRegs (fun j => (c_out.get j).set)).union sSc
        have heq_idx : i0 + (b - 1) + 1 = i0 + b := by omega
        have hproc_b : (wfMWMRCfgAt hb0 sigma (scanSteps[i0 + b]'hi_end)).proc p =
            WFMWMRState.scan S pos s sSc_out (some c_out) (Fin.mk 0 hb0) WFRegBuf.empty := by
          have h22 := hst.2.2; simp only [heq_idx] at h22; exact h22
        refine Exists.intro c_out (Exists.intro sSc_out (And.intro hproc_b (And.intro hst.2.1 (And.intro ?_ ?_))))
        . intro j
          by_cases hjl : j.val = b - 1
          . have hje : j = Fin.mk (b - 1) (by omega) := Fin.ext hjl
            rw [hje]; simp [c_out, WFRegBuf.set]
          . have hne : Not (j = Fin.mk (b - 1) (by omega)) := fun h => hjl (congrArg Fin.val h)
            simp only [c_out, WFRegBuf.set, updateFn_other _ _ hne]
            exact hcl.2 j (by omega)
        . exact natSet_subset_union_left _ _
    let tLastIdx := 3 * b * M - 1
    have htLast_lt : tLastIdx < scanSteps.length := by
      have hMpos : 1 <= M := by dsimp only [M]; omega
      have h3b : 1 <= 3 * b * M := by
        have h1 : 3 * b <= 3 * b * M := Nat.le_mul_of_pos_right _ hMpos
        omega
      dsimp only [tLastIdx]; omega
    cases hscan_mem_spec tLastIdx htLast_lt with | intro _ hlast_sp =>
      cases hlast_sp.2 with | intro SL hSL => cases hSL with | intro posL hposL =>
        cases hposL with | intro sScanL hsScanL => cases hsScanL with | intro prevL hprevL =>
          cases hprevL with | intro idxL hidxL => cases hidxL with | intro curL hcurL =>
            have hsScanL_lt : sScanL.card < b := by
              by_cases hlt_b : sScanL.card < b
              . exact hlt_b
              . exfalso
                have hstep_all : forall i : Nat, (hi : i < scanSteps.length) ->
                    forall S0 pos0 sSc0 pr0 id0 cr0,
                      (wfMWMRCfgAt hb0 sigma (scanSteps[i]'hi)).proc p =
                        WFMWMRState.scan S0 pos0 s sSc0 pr0 id0 cr0 ->
                      sSc0.card < b := by
                  intro i hi S0 pos0 sSc0 pr0 id0 cr0 hst
                  have hsc_lt : forall u : Nat, u <= sigma.length ->
                      forall S1 pos1 seq1 sSc1 pr1 id1 cr1,
                        (wfMWMRCfgAt hb0 sigma u).proc p =
                          WFMWMRState.scan S1 pos1 seq1 sSc1 pr1 id1 cr1 ->
                        sSc1.card < b := by
                    intro u hu
                    induction u with
                    | zero => intro _ _ _ _ _ _ _ h; cases h
                    | succ v ihv =>
                      intro S1 pos1 seq1 sSc1 pr1 id1 cr1 hst_v
                      have hv : v < sigma.length := by omega
                      rw [wfMWMRCfgAt_succ hb0 sigma hv] at hst_v
                      by_cases hvp : p = (sigma[v]'hv).1
                      . dsimp only [stepCfg, wfMWMRAlg] at hst_v
                        rw [<- hvp] at hst_v
                        cases hsv : (wfMWMRCfgAt hb0 sigma v).proc p with
                        | idle =>
                          rw [hsv] at hst_v; dsimp only [wfMWMRAction] at hst_v
                          rw [updateFn_same] at hst_v; cases hst_v
                        | done _ _ =>
                          rw [hsv] at hst_v; dsimp only [wfMWMRAction] at hst_v
                          rw [hsv] at hst_v; cases hst_v
                        | poisedWrite Sw posw seqw =>
                          rw [hsv] at hst_v; dsimp only [wfMWMRAction] at hst_v
                          rw [updateFn_same] at hst_v
                          injection hst_v with _ _ _ hs _ _ _; subst hs
                          have hsimv := wfMWMR_linearize_sim hb0 sigma v (by omega)
                          have hspv := hsimv.2 p; rw [hsv] at hspv; dsimp only [WFSyncProc] at hspv
                          have hinvv := wfAtom_invariants hb (wfLinPrefix hb0 sigma v)
                            (wfLinPrefix hb0 sigma v).length (Nat.le_refl _)
                          have hpw_a : (wfAtomCfgAt hb0 (wfLinPrefix hb0 sigma v)
                              (wfLinPrefix hb0 sigma v).length).proc p = WFAtomState.poisedWrite Sw posw := by
                            unfold wfAtomCfgAt; rw [List.take_length]; exact hspv
                          exact (hinvv.2.2.1 p Sw posw hpw_a).1
                        | scan S2 pos2 seq2 sSc2 pr2 id2 cr2 =>
                          rw [hsv] at hst_v; dsimp only [wfMWMRAction] at hst_v
                          rw [updateFn_same] at hst_v
                          split at hst_v
                          . injection hst_v with _ _ _ hs _ _ _; subst hs
                            exact ihv (by omega) S2 pos2 seq2 sSc2 pr2 id2 cr2 hsv
                          . split at hst_v
                            . cases hst_v
                            . next hnab =>
                              cases pr2 with
                              | none =>
                                injection hst_v with _ _ _ hs _ _ _; subst hs; omega
                              | some pb =>
                                by_cases hpc : pb = cr2.set id2 ((wfMWMRCfgAt hb0 sigma v).reg id2)
                                . simp only [hpc, ite_true] at hst_v
                                  dsimp only [wfMWMRFromAtomScan] at hst_v
                                  cases hsc : applyWFScan hb0 p S2 pos2 _ with
                                  | done _ _ => rw [hsc] at hst_v; cases hst_v
                                  | poisedWrite _ _ => rw [hsc] at hst_v; cases hst_v
                                  | idle => rw [hsc] at hst_v; cases hst_v
                                  | poisedScan _ _ => rw [hsc] at hst_v; cases hst_v
                                . simp only [hpc, ite_false] at hst_v
                                  injection hst_v with _ _ _ hs _ _ _; subst hs; omega
                      . rw [stepCfg_proc_other (wfMWMRAlg n b hb0) _ _ hvp] at hst_v
                        exact ihv (by omega) S1 pos1 seq1 sSc1 pr1 id1 cr1 hst_v
                  have ht_lt := (hscan_mem_spec i hi).1
                  exact hsc_lt (scanSteps[i]'hi) (Nat.le_of_lt ht_lt) S0 pos0 s sSc0 pr0 id0 cr0 hst
                exact hlt_b (hstep_all tLastIdx htLast_lt SL posL sScanL prevL idxL curL hcurL)
            have hblock_write : forall l : Fin M,
                Exists fun tw : Nat => Exists fun q : Fin n =>
                  scanSteps[3 * b * l.val]'(by
                    have hm : 3 * b * (l.val + 1) <= 3 * b * M := Nat.mul_le_mul_left (3 * b) (by omega)
                    rw [Nat.mul_add, Nat.mul_one] at hm; omega) <= tw /\
                  tw < scanSteps[3 * b * l.val + 3 * b - 1]'(by
                    have hm : 3 * b * (l.val + 1) <= 3 * b * M := Nat.mul_le_mul_left (3 * b) (by omega)
                    rw [Nat.mul_add, Nat.mul_one] at hm; omega) /\
                  Exists fun r => Exists fun Vw => Exists fun sw =>
                    Exists fun htw : tw < sigma.length =>
                      (sigma[tw]'htw).1 = q /\
                      (wfMWMRCfgAt hb0 sigma tw).proc q = WFMWMRState.poisedWrite Vw r sw /\
                      sScanL.mem q.val := by
              intro l
              have hhm : 3 * b * l.val + 3 * b <= 3 * b * M := by
                have hm := Nat.mul_le_mul_left (3 * b) (show l.val + 1 <= M by omega)
                rw [Nat.mul_add, Nat.mul_one] at hm; exact hm
              let base := 3 * b * l.val
              have hbase_lt : base < scanSteps.length := by omega
              cases hscan_mem_spec base hbase_lt with | intro _ hbsp =>
                cases hbsp.2 with | intro Sb hSb => cases hSb with | intro posb hposb =>
                  cases hposb with | intro sScb hsScb => cases hsScb with | intro prb hprb =>
                    cases hprb with | intro idxb hidxb => cases hidxb with | intro crb hcrb =>
                      let off := (b - idxb.val) % b
                      have hoff_lt : off < b := Nat.mod_lt _ hb0
                      have hidx_at_off : forall (d : Nat) (hd : d <= off),
                          Exists fun S1 => Exists fun pos1 => Exists fun sSc1 =>
                            Exists fun pr1 => Exists fun idx1 => Exists fun cr1 =>
                              (wfMWMRCfgAt hb0 sigma (scanSteps[base + d]'(by omega))).proc p =
                                WFMWMRState.scan S1 pos1 s sSc1 pr1 idx1 cr1 /\
                              idx1.val = (idxb.val + d) % b := by
                        intro d
                        induction d with
                        | zero =>
                          intro _
                          exact Exists.intro Sb (Exists.intro posb (Exists.intro sScb (Exists.intro prb
                            (Exists.intro idxb (Exists.intro crb (And.intro hcrb
                              (by simp [Nat.mod_eq_of_lt idxb.isLt])))))))
                        | succ d' ihd =>
                          intro hd
                          cases ihd (by omega) with | intro S1 h1 => cases h1 with | intro pos1 h2 =>
                            cases h2 with | intro sSc1 h3 => cases h3 with | intro pr1 h4 =>
                              cases h4 with | intro idx1 h5 => cases h5 with | intro cr1 h6 =>
                                cases hscan_mem_spec (base + d' + 1) (by omega) with | intro _ hns =>
                                  cases hns.2 with | intro S2 h2a => cases h2a with | intro pos2 h2b =>
                                    cases h2b with | intro sSc2 h2c => cases h2c with | intro pr2 h2d =>
                                      cases h2d with | intro idx2 h2e => cases h2e with | intro cr2 h2f =>
                                        have his := hidx_step (base + d') (by omega) S1 pos1 sSc1 pr1 idx1 cr1
                                          S2 pos2 sSc2 pr2 idx2 cr2 h6.1 h2f
                                        refine Exists.intro S2 (Exists.intro pos2 (Exists.intro sSc2
                                          (Exists.intro pr2 (Exists.intro idx2 (Exists.intro cr2
                                            (And.intro h2f ?_))))))
                                        rw [his.1, h6.2]
                                        have ha : idxb.val + d' + 1 = idxb.val + (d' + 1) := by omega
                                        rw [Nat.mod_add_mod, ha]
                      cases hidx_at_off off (Nat.le_refl off) with | intro S1 h1 =>
                        cases h1 with | intro pos1 h2 => cases h2 with | intro sSc1 h3 =>
                          cases h3 with | intro pr1 h4 => cases h4 with | intro idx1 h5 =>
                            cases h5 with | intro cr1 h6 =>
                              have hidx1_zero : idx1 = Fin.mk 0 hb0 := by
                                apply Fin.ext; rw [h6.2]; dsimp only [off]
                                have h1' : (idxb.val + (b - idxb.val) % b) % b = (idxb.val + (b - idxb.val)) % b := by
                                  simp only [Nat.add_mod, Nat.mod_mod]
                                have h2' : idxb.val + (b - idxb.val) = b := by omega
                                rw [h1', h2', Nat.mod_self]
                              rw [hidx1_zero] at h6
                              cases hcollect_run (base + off) (by omega) S1 pos1 sSc1 pr1 cr1 h6.1 with
                              | intro c1 hc1 => cases hc1 with | intro sSc2 hc1' =>
                                cases hcollect_run (base + off + b) (by omega) S1 pos1 sSc2 (some c1)
                                    WFRegBuf.empty hc1'.1 with | intro c2 hc2 =>
                                  cases hc2 with | intro sSc3 hc2' =>
                                    have hne12 : Not (c1 = c2) := hc2'.2.1 c1 rfl
                                    have hex_j : Exists fun j : Fin b => Not (c1.get j = c2.get j) := by
                                      by_cases h : Exists fun j : Fin b => Not (c1.get j = c2.get j)
                                      . exact h
                                      . exfalso; apply hne12; apply WFRegBuf.ext; intro j
                                        by_cases he : c1.get j = c2.get j
                                        . exact he
                                        . exact False.elim (h (Exists.intro j he))
                                    cases hex_j with | intro j hj =>
                                      let o1 := scanSteps[base + off + j.val]'(by omega)
                                      let o2 := scanSteps[base + off + b + j.val]'(by omega)
                                      have ho12 : o1 < o2 := hmono_scan _ _ (by omega) (by omega) (by omega)
                                      have hreg_ne : Not ((wfMWMRCfgAt hb0 sigma o1).reg j =
                                          (wfMWMRCfgAt hb0 sigma o2).reg j) := by
                                        rw [<- hc1'.2.2.1 j, <- hc2'.2.2.1 j]; exact hj
                                      have hlast_w : forall u : Nat, o1 < u -> u <= o2 ->
                                          Not ((wfMWMRCfgAt hb0 sigma o1).reg j = (wfMWMRCfgAt hb0 sigma u).reg j) ->
                                          Exists fun tw => o1 <= tw /\ tw < u /\
                                            Exists fun htw : tw < sigma.length =>
                                              Exists fun Vw => Exists fun sw =>
                                                (wfMWMRCfgAt hb0 sigma tw).proc (sigma[tw]'htw).1 =
                                                  WFMWMRState.poisedWrite Vw j sw /\
                                                ((wfMWMRCfgAt hb0 sigma u).reg j).set = Vw /\
                                                ((wfMWMRCfgAt hb0 sigma u).reg j).writer = some (sigma[tw]'htw).1 := by
                                        intro u
                                        induction u with
                                        | zero => intro h; omega
                                        | succ v ihv =>
                                          intro h1' h2' hne'
                                          have hv_lt : v < sigma.length := by
                                            have ho2_lt := (hscan_mem_spec (base + off + b + j.val) (by omega)).1
                                            omega
                                          rw [wfMWMRCfgAt_succ hb0 sigma hv_lt] at hne' |-
                                          dsimp only [stepCfg, wfMWMRAlg] at hne' |-
                                          cases hstv : (wfMWMRCfgAt hb0 sigma v).proc (sigma[v]'hv_lt).1 with
                                          | poisedWrite Vw posw sw =>
                                            rw [hstv] at hne'; dsimp only [wfMWMRAction] at hne' |-
                                            by_cases hjp : j = posw
                                            . subst hjp; rw [updateFn_same]
                                              exact Exists.intro v (And.intro (by omega) (And.intro (Nat.lt_succ_self v)
                                                (Exists.intro hv_lt (Exists.intro Vw (Exists.intro sw
                                                  (And.intro hstv (And.intro rfl rfl)))))))
                                            . rw [updateFn_other _ _ hjp] at hne' |-
                                              by_cases hvo : v = o1
                                              . subst hvo; exact False.elim (hne' rfl)
                                              . cases ihv (by omega) (by omega) hne' with | intro tw htw =>
                                                  exact Exists.intro tw (And.intro htw.1 (And.intro (by omega) htw.2.2))
                                          | idle =>
                                            rw [hstv] at hne'; dsimp only [wfMWMRAction] at hne' |-
                                            by_cases hvo : v = o1
                                            . subst hvo; exact False.elim (hne' rfl)
                                            . cases ihv (by omega) (by omega) hne' with | intro tw htw =>
                                                exact Exists.intro tw (And.intro htw.1 (And.intro (by omega) htw.2.2))
                                          | scan _ _ _ _ _ _ _ =>
                                            rw [hstv] at hne'; dsimp only [wfMWMRAction] at hne' |-
                                            by_cases hvo : v = o1
                                            . subst hvo; exact False.elim (hne' rfl)
                                            . cases ihv (by omega) (by omega) hne' with | intro tw htw =>
                                                exact Exists.intro tw (And.intro htw.1 (And.intro (by omega) htw.2.2))
                                          | done _ _ =>
                                            rw [hstv] at hne'; dsimp only [wfMWMRAction] at hne' |-
                                            by_cases hvo : v = o1
                                            . subst hvo; exact False.elim (hne' rfl)
                                            . cases ihv (by omega) (by omega) hne' with | intro tw htw =>
                                                exact Exists.intro tw (And.intro htw.1 (And.intro (by omega) htw.2.2))
                                      cases hlast_w o2 ho12 (Nat.le_refl o2) hreg_ne with | intro tw htw =>
                                        cases htw.2.2 with | intro htw_lt h3' =>
                                          cases h3' with | intro Vw h4' => cases h4' with | intro sw h5' =>
                                            let q := (sigma[tw]'htw_lt).1
                                            have hq_in_Vw : Vw.mem q.val := by
                                              have hsim_tw := wfMWMR_linearize_sim hb0 sigma tw (Nat.le_of_lt htw_lt)
                                              have hsp_tw := hsim_tw.2 q; rw [h5'.1] at hsp_tw
                                              have hinv_tw := wfAtom_invariants hb (wfLinPrefix hb0 sigma tw)
                                                (wfLinPrefix hb0 sigma tw).length (Nat.le_refl _)
                                              have h1q := hinv_tw.1 q
                                              unfold wfAtomCfgAt at h1q; rw [List.take_length] at h1q
                                              rw [hsp_tw] at h1q; exact h1q
                                            have hq_sSc3 : sSc3.mem q.val := by
                                              apply hc2'.2.2.2
                                              rw [mem_unionRegs]
                                              refine Exists.intro j ?_
                                              rw [hc2'.2.2.1 j, h5'.2.1]; exact hq_in_Vw
                                            have hidx_end : base + off + b + b <= tLastIdx := by
                                              have : off + b + b <= 3 * b - 1 := by omega
                                              have h1' : base + (3 * b - 1) <= 3 * b * M - 1 := by
                                                dsimp only [base]; omega
                                              dsimp only [tLastIdx]; omega
                                            have hq_sScanL : sScanL.mem q.val :=
                                              hsScan_mono (base + off + b + b) tLastIdx (by omega) htLast_lt
                                                hidx_end S1 pos1 sSc3 (some c2) (Fin.mk 0 hb0) WFRegBuf.empty
                                                SL posL sScanL prevL idxL curL hc2'.1 hcurL q.val hq_sSc3
                                            have ho1_ge : scanSteps[base]'hbase_lt <= o1 := by
                                              by_cases he : off + j.val = 0
                                              . have h0' : base + off + j.val = base := by omega
                                                dsimp only [o1]; simp only [h0']; exact Nat.le_refl _
                                              . exact Nat.le_of_lt (hmono_scan base (base + off + j.val)
                                                  hbase_lt (by omega) (by omega))
                                            have ho2_le : o2 <= scanSteps[base + 3 * b - 1]'(by omega) := by
                                              by_cases he : base + off + b + j.val = base + 3 * b - 1
                                              . dsimp only [o2]; simp only [he]; exact Nat.le_refl _
                                              . exact Nat.le_of_lt (hmono_scan (base + off + b + j.val)
                                                  (base + 3 * b - 1) (by omega) (by omega) (by omega))
                                            exact Exists.intro tw (Exists.intro q
                                              (And.intro (Nat.le_trans ho1_ge htw.1)
                                                (And.intro (Nat.lt_of_lt_of_le htw.2.1 ho2_le)
                                                  (Exists.intro j (Exists.intro Vw (Exists.intro sw
                                                    (Exists.intro htw_lt
                                                      (And.intro rfl (And.intro h5'.1 hq_sScanL)))))))))
            let twOf (l : Fin M) : Nat := Classical.choose (hblock_write l)
            have htw_spec : forall l : Fin M,
                Exists fun q : Fin n =>
                  scanSteps[3 * b * l.val]'(by
                    have hm := Nat.mul_le_mul_left (3 * b) (show l.val + 1 <= M by omega)
                    rw [Nat.mul_add, Nat.mul_one] at hm; omega) <= twOf l /\
                  twOf l < scanSteps[3 * b * l.val + 3 * b - 1]'(by
                    have hm := Nat.mul_le_mul_left (3 * b) (show l.val + 1 <= M by omega)
                    rw [Nat.mul_add, Nat.mul_one] at hm; omega) /\
                  Exists fun r => Exists fun Vw => Exists fun sw =>
                    Exists fun htw : twOf l < sigma.length =>
                      (sigma[twOf l]'htw).1 = q /\
                      (wfMWMRCfgAt hb0 sigma (twOf l)).proc q = WFMWMRState.poisedWrite Vw r sw /\
                      sScanL.mem q.val :=
              fun l => Classical.choose_spec (hblock_write l)
            let keyOf (l : Fin M) : Prod Nat Nat :=
              let tw := twOf l
              if htw : tw < sigma.length then
                let q := (sigma[tw]'htw).1
                (q.val, ((wfMWMRCfgAt hb0 sigma tw).proc q).seqOf)
              else (0, 0)
            let pairs : List (Prod Nat Nat) :=
              sScanL.elems.flatMap (fun x => (List.range (totalWriteBound b)).map (fun j => (x, j)))
            have hpairs_len : pairs.length = sScanL.card * totalWriteBound b :=
              length_flatMap_eq sScanL.elems
                (fun x => (List.range (totalWriteBound b)).map (fun j => (x, j)))
                (totalWriteBound b) (fun _ _ => by simp)
            have hM_le : M <= pairs.length := by
              have hlen := nodup_card_le_of_inj (ys := pairs) keyOf (List.nodup_finRange M)
                (fun l _ => by
                  cases htw_spec l with | intro q hq =>
                    cases hq.2.2 with | intro r hr => cases hr with | intro Vw hVw =>
                      cases hVw with | intro sw hsw0 =>
                        cases hsw0 with | intro htw hsw =>
                          dsimp only [keyOf]; simp only [htw, dite_true, hsw.1]
                          rw [hsw.2.1]; dsimp only [WFMWMRState.seqOf]
                          have hsw_lt : sw < totalWriteBound b := by
                            have hnext_seq : ((wfMWMRCfgAt hb0 sigma (twOf l + 1)).proc q).seqOf = sw + 1 := by
                              rw [wfMWMRCfgAt_succ hb0 sigma htw]; dsimp only [stepCfg, wfMWMRAlg]
                              rw [hsw.1, hsw.2.1]; simp only [wfMWMRAction, updateFn_same]; rfl
                            have hbd := (wfMWMR_bounded_register_space hb
                              (Exists.intro (sigma.take (twOf l + 1)) rfl)).1 q
                            change ((wfMWMRCfgAt hb0 sigma (twOf l + 1)).proc q).seqOf <= totalWriteBound b at hbd
                            omega
                          dsimp only [pairs]
                          rw [List.mem_flatMap]
                          refine Exists.intro q.val (And.intro hsw.2.2 ?_)
                          rw [List.mem_map]
                          exact Exists.intro sw (And.intro (List.mem_range.mpr hsw_lt) rfl))
                (fun l1 l2 _ _ hkeq => by
                  by_cases heq : l1 = l2
                  . exact heq
                  . exfalso
                    cases htw_spec l1 with | intro q1 hq1 =>
                      cases hq1.2.2 with | intro r1 hr1 => cases hr1 with | intro V1 hV1 =>
                        cases hV1 with | intro sw1 hsw10 => cases hsw10 with | intro htw1 hsw1 =>
                          cases htw_spec l2 with | intro q2 hq2 =>
                            cases hq2.2.2 with | intro r2 hr2 => cases hr2 with | intro V2 hV2 =>
                              cases hV2 with | intro sw2 hsw20 => cases hsw20 with | intro htw2 hsw2 =>
                                dsimp only [keyOf] at hkeq
                                simp only [htw1, htw2, dite_true, hsw1.1, hsw2.1] at hkeq
                                have hqeq : q1 = q2 := Fin.ext (congrArg Prod.fst hkeq)
                                subst hqeq
                                rw [hsw1.2.1, hsw2.2.1] at hkeq
                                have hsweq : sw1 = sw2 := congrArg Prod.snd hkeq
                                have h1m : 3 * b * l1.val + 3 * b <= 3 * b * M := by
                                  have hm := Nat.mul_le_mul_left (3 * b) (show l1.val + 1 <= M by omega)
                                  rw [Nat.mul_add, Nat.mul_one] at hm; exact hm
                                have h2m : 3 * b * l2.val + 3 * b <= 3 * b * M := by
                                  have hm := Nat.mul_le_mul_left (3 * b) (show l2.val + 1 <= M by omega)
                                  rw [Nat.mul_add, Nat.mul_one] at hm; exact hm
                                have hlt_or : l1.val < l2.val \/ l2.val < l1.val := by
                                  have : Not (l1.val = l2.val) := fun h => heq (Fin.ext h); omega
                                cases hlt_or with
                                | inl h12 =>
                                  have hidx_lt : 3 * b * l1.val + 3 * b - 1 < 3 * b * l2.val := by
                                    have hm := Nat.mul_le_mul_left (3 * b) (show l1.val + 1 <= l2.val by omega)
                                    rw [Nat.mul_add, Nat.mul_one] at hm; omega
                                  have htw_lt : twOf l1 < twOf l2 := by
                                    have hsc := hmono_scan (3 * b * l1.val + 3 * b - 1) (3 * b * l2.val)
                                      (by omega) (by omega) hidx_lt
                                    omega
                                  have hinc : ((wfMWMRCfgAt hb0 sigma (twOf l1 + 1)).proc q1).seqOf = sw1 + 1 := by
                                    rw [wfMWMRCfgAt_succ hb0 sigma htw1]; dsimp only [stepCfg, wfMWMRAlg]
                                    rw [hsw1.1, hsw1.2.1]; simp only [wfMWMRAction, updateFn_same]; rfl
                                  have hm := wfMWMR_seq_mono hb0 sigma q1 (by omega : twOf l1 + 1 <= twOf l2) (by omega)
                                  rw [hinc, hsw2.2.1] at hm; dsimp only [WFMWMRState.seqOf] at hm; omega
                                | inr h21 =>
                                  have hidx_lt : 3 * b * l2.val + 3 * b - 1 < 3 * b * l1.val := by
                                    have hm := Nat.mul_le_mul_left (3 * b) (show l2.val + 1 <= l1.val by omega)
                                    rw [Nat.mul_add, Nat.mul_one] at hm; omega
                                  have htw_lt : twOf l2 < twOf l1 := by
                                    have hsc := hmono_scan (3 * b * l2.val + 3 * b - 1) (3 * b * l1.val)
                                      (by omega) (by omega) hidx_lt
                                    omega
                                  have hinc : ((wfMWMRCfgAt hb0 sigma (twOf l2 + 1)).proc q1).seqOf = sw2 + 1 := by
                                    rw [wfMWMRCfgAt_succ hb0 sigma htw2]; dsimp only [stepCfg, wfMWMRAlg]
                                    rw [hsw2.1, hsw2.2.1]; simp only [wfMWMRAction, updateFn_same]; rfl
                                  have hm := wfMWMR_seq_mono hb0 sigma q1 (by omega : twOf l2 + 1 <= twOf l1) (by omega)
                                  rw [hinc, hsw1.2.1] at hm; dsimp only [WFMWMRState.seqOf] at hm; omega)
              simp only [List.length_finRange] at hlen; exact hlen
            have hle_prod : sScanL.card * totalWriteBound b <= (b - 1) * totalWriteBound b :=
              Nat.mul_le_mul_right _ (by omega : sScanL.card <= b - 1)
            dsimp only [M] at hM_le; omega

/-- Lemma 5.16 (`lem:allSteps`): `wfMWMRAlg n b` is step-bounded wait-free with explicit step
bound `wfTotalStepBound b`. -/
theorem wfMWMR_stepBounded_waitFree (n b : Nat) (hb : 2 <= b) :
    IsStepBoundedWaitFree (wfMWMRAlg n b (by omega)) (wfTotalStepBound b) := by
  have hb0 : 0 < b := by omega
  intro sigma p hpSteps hgt
  by_cases hdone : Exists fun x => OwnsName (wfMWMRAlg n b hb0)
      (exec (wfMWMRAlg n b hb0) (initCfg (wfMWMRAlg n b hb0)) sigma) p x
  . exact hdone
  . exfalso
    have htake : wfMWMRCfgAt hb0 sigma sigma.length =
        exec (wfMWMRAlg n b hb0) (initCfg (wfMWMRAlg n b hb0)) sigma := by
      unfold wfMWMRCfgAt; rw [List.take_length]
    let pIdxs : List Nat := (List.range sigma.length).filter (fun t =>
      if ht : t < sigma.length then decide ((sigma[t]'ht).1 = p) else false)
    have hpIdxs_len : pIdxs.length = (sigma.filter (fun st => decide (st.1 = p))).length := by
      have hgen : forall xs : List (Prod (Fin n) Unit),
          ((List.range xs.length).filter (fun t =>
            if ht : t < xs.length then decide ((xs[t]'ht).1 = p) else false)).length =
            (xs.filter (fun st => decide (st.1 = p))).length := by
        intro xs
        induction xs with
        | nil => simp
        | cons a rest ih =>
          have h0 : List.range (a :: rest).length = 0 :: (List.range rest.length).map Nat.succ := by
            rw [List.length_cons, List.range_succ_eq_map]
          rw [h0, List.filter_cons, List.filter_cons]
          simp only [List.length_cons, Nat.zero_lt_succ, dite_true, List.getElem_cons_zero]
          have hmap_f : ((List.range rest.length).map Nat.succ).filter (fun t =>
              if ht : t < (a :: rest).length then decide (((a :: rest)[t]'ht).1 = p) else false) =
              ((List.range rest.length).filter (fun t =>
                if ht : t < rest.length then decide ((rest[t]'ht).1 = p) else false)).map Nat.succ := by
            rw [List.filter_map]
            congr 1; apply List.filter_congr
            intro t ht
            have ht' : t < rest.length := List.mem_range.mp ht
            have ht1 : t + 1 < (a :: rest).length := by simp; omega
            simp only [Function.comp, ht', ht1, dite_true, List.getElem_cons_succ]
          simp only [List.length_cons] at hmap_f
          rw [hmap_f]
          cases decide (a.fst = p) <;> simp [ih]
      exact hgen sigma
    have hnd_p : pIdxs.Nodup := List.nodup_range.filter _
    let idleIdxs := pIdxs.filter (fun t =>
      match (wfMWMRCfgAt hb0 sigma t).proc p with | WFMWMRState.idle => true | _ => false)
    let writeIdxs := pIdxs.filter (fun t =>
      match (wfMWMRCfgAt hb0 sigma t).proc p with | WFMWMRState.poisedWrite _ _ _ => true | _ => false)
    let scanIdxs (s : Nat) := (List.range sigma.length).filter (fun t =>
      if ht : t < sigma.length then
        if (sigma[t]'ht).1 = p then
          match (wfMWMRCfgAt hb0 sigma t).proc p with
          | WFMWMRState.scan _ _ seq _ _ _ _ => decide (seq = s)
          | _ => false
        else false
      else false)
    let allScanIdxs := (List.range (totalWriteBound b)).flatMap (fun s => scanIdxs (s + 1))
    let covered := idleIdxs ++ writeIdxs ++ allScanIdxs
    have hcov_sub : forall t, Membership.mem pIdxs t -> Membership.mem covered t := by
      intro t ht
      have hm := List.mem_filter.mp ht
      have ht_lt : t < sigma.length := List.mem_range.mp hm.1
      have htp : (sigma[t]'ht_lt).1 = p := by
        have hpred := hm.2; simp only [ht_lt, dite_true] at hpred; exact of_decide_eq_true hpred
      cases hst : (wfMWMRCfgAt hb0 sigma t).proc p with
      | idle =>
        apply List.mem_append.mpr; left; apply List.mem_append.mpr; left
        exact List.mem_filter.mpr (And.intro ht (by rw [hst]))
      | poisedWrite _ _ _ =>
        apply List.mem_append.mpr; left; apply List.mem_append.mpr; right
        exact List.mem_filter.mpr (And.intro ht (by rw [hst]))
      | done ret seq =>
        exfalso; apply hdone; refine Exists.intro ret ?_
        have hstay := oneShot_ownsName_persist (wfMWMRAlg n b hb0) (wfMWMRAlg_oneShot n b hb0)
          (wfMWMRCfgAt hb0 sigma t) (sigma.drop t) p ret
          (by unfold OwnsName; dsimp only [wfMWMRAlg]; rw [hst]; rfl)
        unfold wfMWMRCfgAt at hstay; rw [<- exec_append, List.take_append_drop] at hstay; exact hstay
      | scan S pos seq sScan prev idx cur =>
        apply List.mem_append.mpr; right
        rw [List.mem_flatMap]
        have hseq_pos : 1 <= seq := by
          have hge1 : forall u : Nat, u <= sigma.length ->
              forall S1 pos1 seq1 sSc1 pr1 id1 cr1,
                (wfMWMRCfgAt hb0 sigma u).proc p = WFMWMRState.scan S1 pos1 seq1 sSc1 pr1 id1 cr1 ->
                1 <= seq1 := by
            intro u hu
            induction u with
            | zero => intro _ _ _ _ _ _ _ h; cases h
            | succ v ihv =>
              intro S1 pos1 seq1 sSc1 pr1 id1 cr1 hstv
              have hv : v < sigma.length := by omega
              rw [wfMWMRCfgAt_succ hb0 sigma hv] at hstv
              by_cases hvp : p = (sigma[v]'hv).1
              . dsimp only [stepCfg, wfMWMRAlg] at hstv; rw [<- hvp] at hstv
                cases hsv : (wfMWMRCfgAt hb0 sigma v).proc p with
                | idle => rw [hsv] at hstv; simp only [wfMWMRAction, updateFn_same] at hstv; cases hstv
                | done _ _ => rw [hsv] at hstv; dsimp only [wfMWMRAction] at hstv; rw [hsv] at hstv; cases hstv
                | poisedWrite _ _ seqw =>
                  rw [hsv] at hstv; simp only [wfMWMRAction, updateFn_same] at hstv
                  injection hstv with _ _ hs _ _ _ _; omega
                | scan S2 pos2 seq2 sSc2 pr2 id2 cr2 =>
                  rw [hsv] at hstv; simp only [wfMWMRAction, updateFn_same] at hstv
                  split at hstv
                  . injection hstv with _ _ hs _ _ _ _; subst hs
                    exact ihv (by omega) S2 pos2 seq2 sSc2 pr2 id2 cr2 hsv
                  . split at hstv
                    . cases hstv
                    . cases pr2 with
                      | none =>
                        injection hstv with _ _ hs _ _ _ _; subst hs
                        exact ihv (by omega) S2 pos2 seq2 sSc2 none id2 cr2 hsv
                      | some pb =>
                        by_cases hpc : pb = cr2.set id2 ((wfMWMRCfgAt hb0 sigma v).reg id2)
                        . simp only [hpc, ite_true] at hstv
                          dsimp only [wfMWMRFromAtomScan] at hstv
                          cases hsc : applyWFScan hb0 p S2 pos2 _ with
                          | done _ _ => rw [hsc] at hstv; cases hstv
                          | poisedWrite _ _ => rw [hsc] at hstv; cases hstv
                          | idle => rw [hsc] at hstv; cases hstv
                          | poisedScan _ _ => rw [hsc] at hstv; cases hstv
                        . simp only [hpc, ite_false] at hstv
                          injection hstv with _ _ hs _ _ _ _; subst hs
                          exact ihv (by omega) S2 pos2 seq2 sSc2 (some pb) id2 cr2 hsv
              . rw [stepCfg_proc_other (wfMWMRAlg n b hb0) _ _ hvp] at hstv
                exact ihv (by omega) S1 pos1 seq1 sSc1 pr1 id1 cr1 hstv
          exact hge1 t (Nat.le_of_lt ht_lt) S pos seq sScan prev idx cur hst
        have hseq_le : seq <= totalWriteBound b := by
          have hbd := (wfMWMR_bounded_register_space hb (Exists.intro (sigma.take t) rfl)).1 p
          change ((wfMWMRCfgAt hb0 sigma t).proc p).seqOf <= totalWriteBound b at hbd
          rw [hst] at hbd; exact hbd
        refine Exists.intro (seq - 1) (And.intro (List.mem_range.mpr (by omega)) ?_)
        apply List.mem_filter.mpr
        refine And.intro (List.mem_range.mpr ht_lt) ?_
        simp only [ht_lt, dite_true, htp, ite_true, hst]
        exact decide_eq_true (by omega)
    have hidle_le : idleIdxs.length <= 1 := by
      have hnd_i : idleIdxs.Nodup := hnd_p.filter _
      cases hli : idleIdxs with
      | nil => exact Nat.zero_le 1
      | cons t1 rest =>
        cases rest with
        | nil => exact Nat.le_refl 1
        | cons t2 _ =>
          exfalso
          rw [hli] at hnd_i
          have hnd_c := List.nodup_cons.mp hnd_i
          have hm1 : Membership.mem idleIdxs t1 := by rw [hli]; exact List.mem_cons_self
          have hm2 : Membership.mem idleIdxs t2 := by rw [hli]; exact List.mem_cons_of_mem t1 List.mem_cons_self
          have hne : Not (t1 = t2) := fun e => hnd_c.1 (by rw [e]; exact List.mem_cons_self)
          have hget_i : forall t, Membership.mem idleIdxs t ->
              Exists fun ht : t < sigma.length => (sigma[t]'ht).1 = p /\
                (wfMWMRCfgAt hb0 sigma t).proc p = WFMWMRState.idle := fun t hm => by
            have h1 := List.mem_filter.mp hm
            have h2 := List.mem_filter.mp h1.1
            have ht : t < sigma.length := List.mem_range.mp h2.1
            have htp : (sigma[t]'ht).1 = p := by
              have hp' := h2.2; simp only [ht, dite_true] at hp'; exact of_decide_eq_true hp'
            cases hst : (wfMWMRCfgAt hb0 sigma t).proc p with
            | idle => exact Exists.intro ht (And.intro htp rfl)
            | poisedWrite _ _ _ => have h := h1.2; rw [hst] at h; cases h
            | scan _ _ _ _ _ _ _ => have h := h1.2; rw [hst] at h; cases h
            | done _ _ => have h := h1.2; rw [hst] at h; cases h
          cases hget_i t1 hm1 with | intro ht1 h1 => cases hget_i t2 hm2 with | intro ht2 h2 =>
            have hnot_idle_after : forall (u v : Nat) (huv : u < v) (hv : v <= sigma.length),
                (sigma[u]'(by omega)).1 = p -> (wfMWMRCfgAt hb0 sigma u).proc p = WFMWMRState.idle ->
                Not ((wfMWMRCfgAt hb0 sigma v).proc p = WFMWMRState.idle) := by
              intro u v huv hv hup hui hvi
              have hpart1 : participates (wfMWMRAlg n b hb0) (wfMWMRCfgAt hb0 sigma (u + 1)) p = true := by
                rw [wfMWMRCfgAt_succ hb0 sigma (by omega : u < sigma.length)]
                unfold participates; dsimp only [stepCfg, wfMWMRAlg]
                rw [hup, hui]; simp only [wfMWMRAction, updateFn_same]; rfl
              have hpartv := oneShot_participates_exec (wfMWMRAlg n b hb0) (wfMWMRAlg_oneShot n b hb0)
                (Exists.intro (sigma.take (u + 1)) rfl) ((sigma.take v).drop (u + 1)) p hpart1
              have htake_eq : sigma.take (u + 1) ++ (sigma.take v).drop (u + 1) = sigma.take v := by
                have hpre : (sigma.take v).take (u + 1) = sigma.take (u + 1) := by
                  rw [List.take_take, Nat.min_eq_left (by omega)]
                rw [<- hpre, List.take_append_drop]
              unfold wfMWMRCfgAt at hpartv; rw [<- exec_append, htake_eq] at hpartv
              unfold participates at hpartv; dsimp only [wfMWMRAlg] at hpartv
              change (wfMWMRPhase ((wfMWMRCfgAt hb0 sigma v).proc p)).participates = true at hpartv
              rw [hvi] at hpartv; cases hpartv
            by_cases h12 : t1 < t2
            . exact hnot_idle_after t1 t2 h12 (Nat.le_of_lt ht2) h1.1 h1.2 h2.2
            . exact hnot_idle_after t2 t1 (by omega) (Nat.le_of_lt ht1) h2.1 h2.2 h1.2
    have hwrite_le : writeIdxs.length <= totalWriteBound b := by
      have hnd_w : writeIdxs.Nodup := hnd_p.filter _
      have hlen := nodup_card_le_of_inj (ys := List.range (totalWriteBound b))
        (fun t => ((wfMWMRCfgAt hb0 sigma t).proc p).seqOf) hnd_w
        (fun t ht => by
          have h1 := List.mem_filter.mp ht; have h2 := List.mem_filter.mp h1.1
          have ht_lt : t < sigma.length := List.mem_range.mp h2.1
          have htp : (sigma[t]'ht_lt).1 = p := by
            have hp' := h2.2; simp only [ht_lt, dite_true] at hp'; exact of_decide_eq_true hp'
          cases hst : (wfMWMRCfgAt hb0 sigma t).proc p with
          | poisedWrite S pos seq =>
            have hinc : ((wfMWMRCfgAt hb0 sigma (t + 1)).proc p).seqOf = seq + 1 := by
              rw [wfMWMRCfgAt_succ hb0 sigma ht_lt]; dsimp only [stepCfg, wfMWMRAlg]
              rw [htp, hst]; simp only [wfMWMRAction, updateFn_same]; rfl
            have hbd := (wfMWMR_bounded_register_space hb (Exists.intro (sigma.take (t + 1)) rfl)).1 p
            change ((wfMWMRCfgAt hb0 sigma (t + 1)).proc p).seqOf <= totalWriteBound b at hbd
            dsimp only [WFMWMRState.seqOf]
            exact List.mem_range.mpr (by omega)
          | idle => have h := h1.2; rw [hst] at h; cases h
          | scan _ _ _ _ _ _ _ => have h := h1.2; rw [hst] at h; cases h
          | done _ _ => have h := h1.2; rw [hst] at h; cases h)
        (fun t1 t2 ht1 ht2 hseq_eq => by
          by_cases heq : t1 = t2
          . exact heq
          . exfalso
            have hget_w : forall t, Membership.mem writeIdxs t ->
                Exists fun ht : t < sigma.length => (sigma[t]'ht).1 = p /\
                  Exists fun S => Exists fun pos => Exists fun seq =>
                    (wfMWMRCfgAt hb0 sigma t).proc p = WFMWMRState.poisedWrite S pos seq := fun t hm => by
              have h1 := List.mem_filter.mp hm; have h2 := List.mem_filter.mp h1.1
              have ht_lt : t < sigma.length := List.mem_range.mp h2.1
              have htp : (sigma[t]'ht_lt).1 = p := by
                have hp' := h2.2; simp only [ht_lt, dite_true] at hp'; exact of_decide_eq_true hp'
              cases hst : (wfMWMRCfgAt hb0 sigma t).proc p with
              | poisedWrite S pos seq =>
                exact Exists.intro ht_lt (And.intro htp (Exists.intro S (Exists.intro pos (Exists.intro seq rfl))))
              | idle => have h := h1.2; rw [hst] at h; cases h
              | scan _ _ _ _ _ _ _ => have h := h1.2; rw [hst] at h; cases h
              | done _ _ => have h := h1.2; rw [hst] at h; cases h
            cases hget_w t1 ht1 with | intro ht1' h1 => cases h1.2 with | intro S1 h1a =>
              cases h1a with | intro pos1 h1b => cases h1b with | intro seq1 hst1 =>
                cases hget_w t2 ht2 with | intro ht2' h2 => cases h2.2 with | intro S2 h2a =>
                  cases h2a with | intro pos2 h2b => cases h2b with | intro seq2 hst2 =>
                    rw [hst1, hst2] at hseq_eq; dsimp only [WFMWMRState.seqOf] at hseq_eq
                    by_cases h12 : t1 < t2
                    . have hinc : ((wfMWMRCfgAt hb0 sigma (t1 + 1)).proc p).seqOf = seq1 + 1 := by
                        rw [wfMWMRCfgAt_succ hb0 sigma ht1']; dsimp only [stepCfg, wfMWMRAlg]
                        rw [h1.1, hst1]; simp only [wfMWMRAction, updateFn_same]; rfl
                      have hm := wfMWMR_seq_mono hb0 sigma p (by omega : t1 + 1 <= t2) (Nat.le_of_lt ht2')
                      rw [hinc, hst2] at hm; dsimp only [WFMWMRState.seqOf] at hm; omega
                    . have hinc : ((wfMWMRCfgAt hb0 sigma (t2 + 1)).proc p).seqOf = seq2 + 1 := by
                        rw [wfMWMRCfgAt_succ hb0 sigma ht2']; dsimp only [stepCfg, wfMWMRAlg]
                        rw [h2.1, hst2]; simp only [wfMWMRAction, updateFn_same]; rfl
                      have hm := wfMWMR_seq_mono hb0 sigma p (by omega : t2 + 1 <= t1) (Nat.le_of_lt ht1')
                      rw [hinc, hst1] at hm; dsimp only [WFMWMRState.seqOf] at hm; omega)
      simp only [List.length_range] at hlen; exact hlen
    have hscan_le : allScanIdxs.length <= totalWriteBound b * wfScanStepBound b := by
      have hfm : forall (xs : List Nat) (f : Nat -> List Nat) (K : Nat),
          (forall x, Membership.mem xs x -> (f x).length <= K) ->
          (xs.flatMap f).length <= xs.length * K := by
        intro xs f K hle
        induction xs with
        | nil => simp
        | cons a rest ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have ha := hle a List.mem_cons_self
          have hr := ih (fun x hx => hle x (List.mem_cons_of_mem a hx))
          rw [Nat.add_mul, Nat.one_mul]; omega
      have h := hfm (List.range (totalWriteBound b)) (fun s => scanIdxs (s + 1)) (wfScanStepBound b)
        (fun s _ => Nat.le_of_lt (wfMWMR_scan_read_bound hb sigma p (s + 1)))
      simp only [List.length_range] at h; exact h
    have hp_le : pIdxs.length <= covered.length := nodup_subset_length_le hnd_p hcov_sub
    have hcov_len : covered.length = idleIdxs.length + writeIdxs.length + allScanIdxs.length := by
      simp [covered, List.length_append]; omega
    have htot : wfTotalStepBound b = 1 + totalWriteBound b + totalWriteBound b * wfScanStepBound b := by
      unfold wfTotalStepBound; rw [Nat.mul_add, Nat.mul_one]; omega
    dsimp only [hpSteps] at hgt; omega

/-- Elementary `O(b^10 log^2 b)` upper bound matching Lemma 5.16's constant `31 b^10 (log2 b + 1)^2`
for all `b >= 2`. -/
theorem wfTotalStepBound_le_polylog (b : Nat) (hb : 2 <= b) :
    wfTotalStepBound b <= 31 * b ^ 10 * (Nat.log2 b + 1) ^ 2 := by
  let L := Nat.log2 b + 1
  have hL : 1 <= L := by omega
  have hW : totalWriteBound b <= 2 * b ^ 4 * L := totalWriteBound_le_log2 b hb
  have hb_pos : 1 <= b := by omega
  have hb_pow_mono : forall i j : Nat, i <= j -> b ^ i <= b ^ j :=
    fun i j h => Nat.pow_le_pow_right hb_pos h
  have h4 : b ^ 4 <= b ^ 10 := hb_pow_mono 4 10 (by decide)
  have h5 : b ^ 5 <= b ^ 10 := hb_pow_mono 5 10 (by decide)
  have hL_le : L <= L ^ 2 := by
    rw [Nat.pow_succ, Nat.pow_one]; exact Nat.le_mul_of_pos_right L hL
  have h1_le : 1 <= b ^ 10 * L ^ 2 := by
    have ha : 1 <= b ^ 10 := Nat.one_le_pow 10 b hb_pos
    have hb' : 1 <= L ^ 2 := Nat.one_le_pow 2 L hL
    have hm := Nat.mul_le_mul ha hb'; simp at hm; exact hm
  have hscan : wfScanStepBound b <= 6 * b ^ 6 * L + 3 * b := by
    unfold wfScanStepBound
    rw [Nat.mul_add, Nat.mul_one]
    have hmul1 : (b - 1) * totalWriteBound b <= b * (2 * b ^ 4 * L) :=
      Nat.mul_le_mul (by omega) hW
    have hmul2 : 3 * b * ((b - 1) * totalWriteBound b) <= 3 * b * (b * (2 * b ^ 4 * L)) :=
      Nat.mul_le_mul_left (3 * b) hmul1
    have hsimp : 3 * b * (b * (2 * b ^ 4 * L)) = 6 * b ^ 6 * L := by
      have hp6 : b ^ 6 = b * (b * b ^ 4) := by
        simp [Nat.pow_succ, Nat.mul_comm]
      rw [hp6]
      calc
        3 * b * (b * (2 * b ^ 4 * L)) = (3 * 2) * (b * (b * b ^ 4)) * L := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = 6 * (b * (b * b ^ 4)) * L := rfl
    omega
  have hprod : totalWriteBound b * (1 + wfScanStepBound b) <=
      2 * b ^ 4 * L * (1 + (6 * b ^ 6 * L + 3 * b)) :=
    Nat.mul_le_mul hW (by omega)
  have hexp : 2 * b ^ 4 * L * (1 + (6 * b ^ 6 * L + 3 * b)) =
      2 * b ^ 4 * L + 12 * b ^ 10 * L ^ 2 + 6 * b ^ 5 * L := by
    have hp10 : b ^ 4 * b ^ 6 = b ^ 10 := by rw [<- Nat.pow_add]
    have hp5 : b ^ 4 * b = b ^ 5 := by rw [<- Nat.pow_succ]
    have hL2 : L * L = L ^ 2 := by rw [Nat.pow_succ, Nat.pow_one]
    have hdist : forall x y z : Nat, x * (1 + (y + z)) = x + x * y + x * z := fun x y z => by
      rw [Nat.mul_add, Nat.mul_one, Nat.mul_add, Nat.add_assoc]
    rw [hdist]
    have ht1 : 2 * b ^ 4 * L * (6 * b ^ 6 * L) = 12 * b ^ 10 * L ^ 2 := by
      rw [<- hp10, <- hL2]
      calc
        2 * b ^ 4 * L * (6 * b ^ 6 * L) = 2 * 6 * (b ^ 4 * b ^ 6) * (L * L) := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = 12 * (b ^ 4 * b ^ 6) * (L * L) := rfl
    have ht2 : 2 * b ^ 4 * L * (3 * b) = 6 * b ^ 5 * L := by
      rw [<- hp5]
      calc
        2 * b ^ 4 * L * (3 * b) = 2 * 3 * (b ^ 4 * b) * L := by
          simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
        _ = 6 * (b ^ 4 * b) * L := rfl
    rw [ht1, ht2]
  have ha1 : 2 * b ^ 4 * L <= 2 * (b ^ 10 * L ^ 2) := by
    have hm := Nat.mul_le_mul h4 hL_le
    have hm2 := Nat.mul_le_mul_left 2 hm
    rw [<- Nat.mul_assoc] at hm2; exact hm2
  have ha2 : 6 * b ^ 5 * L <= 6 * (b ^ 10 * L ^ 2) := by
    have hm := Nat.mul_le_mul h5 hL_le
    have hm2 := Nat.mul_le_mul_left 6 hm
    rw [<- Nat.mul_assoc] at hm2; exact hm2
  have h12 : 12 * b ^ 10 * L ^ 2 = 12 * (b ^ 10 * L ^ 2) := Nat.mul_assoc 12 _ _
  have h31 : 31 * b ^ 10 * L ^ 2 = 31 * (b ^ 10 * L ^ 2) := Nat.mul_assoc 31 _ _
  unfold wfTotalStepBound
  rw [h12] at hexp
  change 1 + totalWriteBound b * (1 + wfScanStepBound b) <= 31 * b ^ 10 * L ^ 2
  rw [h31]; omega

/-- Theorem 5.1: for any `n : Nat` and `b >= 2`, `wfMWMRAlg n b` is a deterministic wait-free
one-shot `(b - 1)`-bounded `(k(k + 1)/2)`-adaptive renaming algorithm over `b` bounded MWMR
registers that returns names in `{1, ..., n + b * (b - 1) / 2}` when `k >= b`. -/
theorem theorem_5_1_waitFree_bounded_mwmr (n b : Nat) (hb : 2 <= b) :
    let hb0 : 0 < b := by omega
    let A := wfMWMRAlg n b hb0
    IsOneShot A /\
    IsStepBoundedWaitFree A (wfTotalStepBound b) /\
    IsRenamingSpec A (b - 1) (fun k => k * (k + 1) / 2) /\
    IsRenamingSpec A n (fun k => if k <= b - 1 then k * (k + 1) / 2 else n + b * (b - 1) / 2) /\
    (forall C r, Reachable A C ->
      (C.reg r).seq <= totalWriteBound b /\
      (C.reg r).set.card < b /\
      forall x, (C.reg r).set.mem x -> x < n) := by
  have hb0 : 0 < b := by omega
  let A := wfMWMRAlg n b hb0
  have hos : IsOneShot A := wfMWMRAlg_oneShot n b hb0
  have hwf : IsStepBoundedWaitFree A (wfTotalStepBound b) := wfMWMR_stepBounded_waitFree n b hb
  have huniq : forall C p q x y, Reachable A C ->
      OwnsName A C p x -> OwnsName A C q y -> Not (p = q) -> Not (x = y) := by
    intro C p q x y hC hpx hqy hne
    cases hC with | intro sigma hsig =>
      subst hsig
      have hsim := wfMWMR_linearize_sim hb0 sigma sigma.length (Nat.le_refl _)
      have htake : wfMWMRCfgAt hb0 sigma sigma.length = exec A (initCfg A) sigma := by
        unfold wfMWMRCfgAt; rw [List.take_length]
      rw [htake] at hsim
      have hsync_done : forall u v, OwnsName A (exec A (initCfg A) sigma) u v ->
          (Exists fun Su => (wfAtomCfgAt hb0 (wfLinPrefix hb0 sigma sigma.length)
            (wfLinPrefix hb0 sigma sigma.length).length).proc u = WFAtomState.done Su v) \/
          v = b * (b - 1) / 2 + u.val + 1 := by
        intro u v huv
        have hsu := hsim.2 u
        cases hmu : (exec A (initCfg A) sigma).proc u with
        | done r _ =>
          unfold OwnsName at huv; rw [hmu] at huv; dsimp only [A, wfMWMRAlg, wfMWMRPhase] at huv
          injection huv with hr; subst hr
          rw [hmu] at hsu; dsimp only [WFSyncProc] at hsu
          cases hsu with
          | inl hda =>
            left; unfold wfAtomCfgAt; rw [List.take_length]; exact hda
          | inr hab => exact Or.inr hab.1
        | idle => unfold OwnsName at huv; rw [hmu] at huv; cases huv
        | poisedWrite _ _ _ => unfold OwnsName at huv; rw [hmu] at huv; cases huv
        | scan _ _ _ _ _ _ _ => unfold OwnsName at huv; rw [hmu] at huv; cases huv
      have hlow_le : forall u v Su,
          (wfAtomCfgAt hb0 (wfLinPrefix hb0 sigma sigma.length)
            (wfLinPrefix hb0 sigma sigma.length).length).proc u = WFAtomState.done Su v ->
          v <= b * (b - 1) / 2 \/ v = b * (b - 1) / 2 + u.val + 1 := by
        intro u v Su hdu
        have hret := (wfAtom_done_low_witness hb0 (wfLinPrefix hb0 sigma sigma.length)
          (Nat.le_refl _) hdu).1
        have hpm : Su.mem u.val := by
          have h := (wfAtom_invariants hb (wfLinPrefix hb0 sigma sigma.length)
            (wfLinPrefix hb0 sigma sigma.length).length (Nat.le_refl _)).1 u
          rw [hdu] at h; exact h
        rw [hret]; unfold wfReturnName
        by_cases hle : Su.card <= b - 1
        . left; simp only [hle, ite_true]
          have hrb := NatSet.rank_bounds hpm
          have hsep := tri_strict_sep (by omega : 1 <= Su.card) (by omega : Su.card < b)
          omega
        . right; simp only [hle, ite_false]
      cases hsync_done p x hpx with
      | inl hp =>
        cases hsync_done q y hqy with
        | inl hq =>
          cases hp with | intro Sp hSp => cases hq with | intro Sq hSq =>
            exact lemma_5_3_atom_distinct hb (wfLinPrefix hb0 sigma sigma.length)
              (Nat.le_refl _) hne hSp hSq
        | inr hy_hi =>
          cases hp with | intro Sp hSp =>
            cases hlow_le p x Sp hSp with
            | inl hx_lo => omega
            | inr hx_hi => intro hxy; exact hne (Fin.ext (by omega))
      | inr hx_hi =>
        cases hsync_done q y hqy with
        | inl hq =>
          cases hq with | intro Sq hSq =>
            cases hlow_le q y Sq hSq with
            | inl hy_lo => omega
            | inr hy_hi => intro hxy; exact hne (Fin.ext (by omega))
        | inr hy_hi => intro hxy; exact hne (Fin.ext (by omega))
  have hbounds : forall C p x, Reachable A C -> OwnsName A C p x ->
      1 <= x /\ (numParticipants A C <= b - 1 -> x <= numParticipants A C * (numParticipants A C + 1) / 2) /\
      x <= n + b * (b - 1) / 2 := by
    intro C p x hC hpx
    cases hC with | intro sigma hsig =>
      subst hsig
      have hsim := wfMWMR_linearize_sim hb0 sigma sigma.length (Nat.le_refl _)
      have htake : wfMWMRCfgAt hb0 sigma sigma.length = exec A (initCfg A) sigma := by
        unfold wfMWMRCfgAt; rw [List.take_length]
      have hsp := hsim.2 p
      rw [htake] at hsp
      cases hmp : (exec A (initCfg A) sigma).proc p with
      | idle => unfold OwnsName at hpx; rw [hmp] at hpx; cases hpx
      | poisedWrite _ _ _ => unfold OwnsName at hpx; rw [hmp] at hpx; cases hpx
      | scan _ _ _ _ _ _ _ => unfold OwnsName at hpx; rw [hmp] at hpx; cases hpx
      | done r _ =>
        unfold OwnsName at hpx; rw [hmp] at hpx; dsimp only [A, wfMWMRAlg, wfMWMRPhase] at hpx
        injection hpx with hr; subst hr
        rw [hmp] at hsp; dsimp only [WFSyncProc] at hsp
        cases hsp with
        | inl hda =>
          cases hda with | intro Sp hSp =>
            have hpa : (wfAtomCfgAt hb0 (wfLinPrefix hb0 sigma sigma.length)
                (wfLinPrefix hb0 sigma sigma.length).length).proc p = WFAtomState.done Sp r := by
              unfold wfAtomCfgAt; rw [List.take_length]; exact hSp
            let P := (List.finRange n).filter (fun q => participates A (exec A (initCfg A) sigma) q)
            have hP : forall q, Membership.mem ((wfLinPrefix hb0 sigma sigma.length).take
                (wfLinPrefix hb0 sigma sigma.length).length) q -> Membership.mem P q := by
              intro q hq
              rw [List.take_length] at hq
              have hpart := wfLinPrefix_mem_participates hb0 sigma (Nat.le_refl _) q hq
              rw [htake] at hpart
              exact List.mem_filter.mpr (And.intro (List.mem_finRange q) hpart)
            have hns := lemma_5_4_atom_namespace hb (wfLinPrefix hb0 sigma sigma.length)
              (Nat.le_refl _) hpa P hP
            have hPlen : P.length = numParticipants A (exec A (initCfg A) sigma) := rfl
            rw [hPlen] at hns
            refine And.intro hns.1 (And.intro (fun hle => hns.2.1 (by omega)) hns.2.2)
        | inr hab =>
          cases hab.2 with | intro Sa hSa => cases hSa with | intro posa hpsa =>
            have hge_b := wfMWMR_abort_implies_ge_b hb0 sigma sigma.length (Nat.le_refl _) p r Sa posa
              (by
                rw [htake]
                change wfMWMRPhase ((exec A (initCfg A) sigma).proc p) = ProcPhase.ownsName r
                rw [hmp]; rfl)
              hpsa
            rw [htake] at hge_b
            have hge_b' : b <= numParticipants A (exec A (initCfg A) sigma) := hge_b
            have hpn : p.val + 1 <= n := p.isLt
            refine And.intro (by omega) (And.intro (fun hle => by omega) (by omega))
  refine And.intro hos (And.intro hwf (And.intro ?_ (And.intro ?_ (fun C r hC =>
    (wfMWMR_bounded_register_space hb hC).2 r))))
  . refine IsRenamingSpec.mk huniq (fun C p x hC hpx => (hbounds C p x hC hpx).1) ?_
    intro C_start sigma p x hCs hsingle hmax
    have hend := oneShot_maxParticipants_eq_end A hos hCs sigma
    rw [hend] at hmax |-
    cases hsingle.2 with | intro st h1 => cases h1 with | intro rest h2 =>
      exact (hbounds _ p x (reachable_exec A hCs sigma) h2.2.2.1).2.1 hmax
  . refine IsRenamingSpec.mk huniq (fun C p x hC hpx => (hbounds C p x hC hpx).1) ?_
    intro C_start sigma p x hCs hsingle _
    have hend := oneShot_maxParticipants_eq_end A hos hCs sigma
    rw [hend]
    cases hsingle.2 with | intro st h1 => cases h1 with | intro rest h2 =>
      have hbnd := hbounds _ p x (reachable_exec A hCs sigma) h2.2.2.1
      split
      . next hle => exact hbnd.2.1 hle
      . exact hbnd.2.2

/-- Integer ceiling square root `ceil(sqrt(n))` in pure `Nat`. -/
def ceilSqrt (n : Nat) : Nat :=
  let r := Nat.sqrt n
  if r * r = n then r else r + 1

/-- Specification of `ceilSqrt`: `n <= ceilSqrt n * ceilSqrt n`, and for `1 <= n`, `1 <= ceilSqrt n`. -/
theorem ceilSqrt_spec (n : Nat) (hn : 1 <= n) :
    1 <= ceilSqrt n /\ n <= ceilSqrt n * ceilSqrt n := by
  unfold ceilSqrt
  have hlt := Nat.lt_succ_sqrt n
  by_cases heq : Nat.sqrt n * Nat.sqrt n = n
  . simp only [heq, ite_true]
    have hpos : 1 <= Nat.sqrt n := by
      cases hs : Nat.sqrt n with
      | zero => rw [hs] at heq; omega
      | succ _ => exact Nat.succ_pos _
    exact And.intro hpos (Nat.le_refl n)
  . simp only [heq, ite_false]
    exact And.intro (Nat.succ_pos _) (Nat.le_of_lt hlt)

/-- Corollary 5.1: for every `n >= 1`, setting `b = ceilSqrt n + 1` gives a wait-free one-shot
`(3 * k^2) / 2`-adaptive renaming algorithm implemented from `ceilSqrt n + 1` bounded MWMR
registers. -/
theorem corollary_5_1_waitFree_quadratic (n : Nat) (hn : 1 <= n) :
    let b := ceilSqrt n + 1
    let hb : 0 < b := Nat.succ_pos _
    let A := wfMWMRAlg n b hb
    IsOneShot A /\
    IsStepBoundedWaitFree A (wfTotalStepBound b) /\
    IsRenamingSpec A n (fun k => 3 * k * k / 2) /\
    (forall C r, Reachable A C ->
      (C.reg r).seq <= totalWriteBound b /\
      (C.reg r).set.card < b /\
      forall x, (C.reg r).set.mem x -> x < n) := by
  have hcs := ceilSqrt_spec n hn
  let s := ceilSqrt n
  let b := s + 1
  have hb2 : 2 <= b := by dsimp only [b, s]; omega
  have h51 := theorem_5_1_waitFree_bounded_mwmr n b hb2
  refine And.intro h51.1 (And.intro h51.2.1 (And.intro ?_ h51.2.2.2.2))
  refine IsRenamingSpec.mk h51.2.2.2.1.unique_names h51.2.2.2.1.pos_names ?_
  intro C_start sigma p x hCs hsingle hmax
  have hx := h51.2.2.2.1.adaptive_names C_start sigma p x hCs hsingle hmax
  let k := maxParticipants (wfMWMRAlg n b (Nat.succ_pos _)) C_start sigma
  have hk1 : 1 <= k := by
    dsimp only [k]
    have hend := oneShot_maxParticipants_eq_end (wfMWMRAlg n b (Nat.succ_pos _)) h51.1 hCs sigma
    rw [hend]
    cases hsingle.2 with | intro st h1 => cases h1 with | intro rest h2 =>
      exact length_filter_pos _ (List.mem_finRange p) (by
        unfold participates; rw [h2.2.2.1]; rfl)
  change x <= if k <= b - 1 then k * (k + 1) / 2 else n + b * (b - 1) / 2 at hx
  change x <= 3 * k * k / 2
  by_cases hlo : k <= b - 1
  . simp only [hlo, ite_true] at hx
    have hle : k * (k + 1) <= 3 * k * k := by
      have h1 : k * (k + 1) = k * k + k := by rw [Nat.mul_add, Nat.mul_one]
      have h2 : k <= k * k := Nat.le_mul_of_pos_right k hk1
      have h3 : 3 * k * k = k * k + k * k + k * k := by
        rw [Nat.mul_assoc]; simp [Nat.succ_mul, Nat.add_assoc]
      omega
    exact Nat.le_trans hx (Nat.div_le_div_right hle)
  . simp only [hlo, ite_false] at hx
    have hks : s + 1 <= k := by dsimp only [b] at hlo; omega
    have hnum : 2 * n + b * (b - 1) <= 3 * k * k := by
      have hbb : b * (b - 1) = s * s + s := by
        dsimp only [b]; simp only [Nat.add_sub_cancel]; rw [Nat.add_mul, Nat.one_mul]
      have hns : n <= s * s := hcs.2
      have hkk : (s + 1) * (s + 1) <= k * k := Nat.mul_le_mul hks hks
      have hss1 : (s + 1) * (s + 1) = s * s + 2 * s + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      have h3k : 3 * k * k = 3 * (k * k) := Nat.mul_assoc 3 k k
      omega
    have hdiv : n + b * (b - 1) / 2 = (2 * n + b * (b - 1)) / 2 := by
      rw [Nat.mul_add_div (by decide : 0 < 2)]
    rw [hdiv] at hx
    exact Nat.le_trans hx (Nat.div_le_div_right hnum)

/-! ## Section 2: Published Algorithm 2 Line 8 Duplicate-Name Counterexample -/

/-- Post-scan transition of published Algorithm 2 Line 8 (`WaitFreeUB.tex` Line 459), which sets
`S := \bigcup_{i=0}^{b-1} r[i].set` WITHOUT `\cup S`. -/
def pubWFApplyScan {n b : Nat} (hb : 0 < b) (p : Fin n) (pos : Fin b) (seq : Nat)
    (view : Fin b -> NatSet) : WFMWMRState n b :=
  let S' := unionRegs view
  let allEq := (List.finRange b).all (fun j => decide (view j = S'))
  if b <= S'.card || allEq then
    WFMWMRState.done (wfReturnName b p S') seq
  else
    WFMWMRState.poisedWrite S' (nextPos hb pos) seq

/-- Next atomic step poised by process `p` in published Algorithm 2 + 3 (omitting `\cup S` on
Algorithm 2 Line 8). -/
def pubWFMWMRAction {n b : Nat} (hb : 0 < b) (p : Fin n) :
    WFMWMRState n b -> StepAction b (WFMWMRState n b) (WFRegVal n) Unit
  | WFMWMRState.idle =>
    StepAction.invokeGetName (fun _ =>
      WFMWMRState.poisedWrite (NatSet.singleton p.val) (Fin.mk 0 hb) 0)
  | WFMWMRState.poisedWrite S pos seq =>
    StepAction.writeReg pos (WFRegVal.mk S (some p) (seq + 1)) (fun _ =>
      WFMWMRState.scan S pos (seq + 1) S none (Fin.mk 0 hb) WFRegBuf.empty)
  | WFMWMRState.scan S pos seq sScan prev idx cur =>
    StepAction.readReg idx (fun v _ =>
      let cur' := cur.set idx v
      if h : idx.val + 1 < b then
        WFMWMRState.scan S pos seq sScan prev (Fin.mk (idx.val + 1) h) cur'
      else
        let sScan' := (unionRegs (fun j => (cur'.get j).set)).union sScan
        if b <= sScan'.card then
          WFMWMRState.done (b * (b - 1) / 2 + p.val + 1) seq
        else
          match prev with
          | some prevBuf =>
            if prevBuf = cur' then
              pubWFApplyScan hb p pos seq (fun j => (cur'.get j).set)
            else
              WFMWMRState.scan S pos seq sScan' (some cur') (Fin.mk 0 hb) WFRegBuf.empty
          | none =>
            WFMWMRState.scan S pos seq sScan' (some cur') (Fin.mk 0 hb) WFRegBuf.empty)
  | WFMWMRState.done _ _ => StepAction.halt

/-- Concrete `SharedMemAlg` modeling published Algorithm 2 + 3 (omitting `\cup S` on Line 8). -/
def pubWFMWMRAlg (n b : Nat) (hb : 0 < b) :
    SharedMemAlg n b (WFMWMRState n b) (WFRegVal n) Unit where
  initState := fun _ => WFMWMRState.idle
  initReg := fun _ => initWFRegVal
  phase := wfMWMRPhase
  action := pubWFMWMRAction hb
  init_idle := fun _ => rfl
  idle_action := fun _ s hs => by
    cases s with
    | idle => exact Exists.intro _ rfl
    | poisedWrite _ _ _ => cases hs
    | scan _ _ _ _ _ _ _ => cases hs
    | done _ _ => cases hs
  invokeGetName_phase := fun _ s next tau hact => by
    cases s with
    | idle => dsimp only [pubWFMWMRAction] at hact; injection hact with hn; rw [<- hn]; exact Or.inl rfl
    | poisedWrite _ _ _ => cases hact
    | scan _ _ _ _ _ _ _ => cases hact
    | done _ _ => cases hact
  inGetName_action := fun _ s hs => by
    cases s with
    | idle => cases hs
    | poisedWrite _ _ _ => exact Or.inr (Exists.intro _ (Exists.intro _ (Exists.intro _ rfl)))
    | scan _ _ _ _ _ _ _ => exact Or.inl (Exists.intro _ (Exists.intro _ rfl))
    | done _ _ => cases hs
  inGetName_read_phase := fun _ s _ next v tau hs hact => by
    cases s with
    | idle => cases hs
    | poisedWrite _ _ _ => cases hact
    | done _ _ => cases hs
    | scan S pos seq sScan prev idx cur =>
      dsimp only [pubWFMWMRAction] at hact; injection hact with _ hn; rw [<- hn]
      dsimp only
      by_cases hlt : idx.val + 1 < b
      . simp only [hlt, dite_true]; exact Or.inl rfl
      . simp only [hlt, dite_false]
        by_cases hab : b <= ((unionRegs (fun j => ((cur.set idx v).get j).set)).union sScan).card
        . simp only [hab, ite_true]; exact Or.inr (Exists.intro _ rfl)
        . simp only [hab, ite_false]
          cases prev with
          | none => exact Or.inl rfl
          | some prevBuf =>
            by_cases heq : prevBuf = cur.set idx v
            . simp only [heq, ite_true]; unfold pubWFApplyScan; dsimp only
              split
              . exact Or.inr (Exists.intro _ rfl)
              . exact Or.inl rfl
            . simp only [heq, ite_false]; exact Or.inl rfl
  inGetName_write_phase := fun _ s _ _ next tau hs hact => by
    cases s with
    | idle => cases hs
    | scan _ _ _ _ _ _ _ => cases hact
    | done _ _ => cases hs
    | poisedWrite _ _ _ =>
      dsimp only [pubWFMWMRAction] at hact; injection hact with _ _ hn; rw [<- hn]
      exact Or.inl rfl
  ownsName_action := fun _ s _ hs => by
    cases s with
    | idle => cases hs
    | poisedWrite _ _ _ => cases hs
    | scan _ _ _ _ _ _ _ => cases hs
    | done _ _ => exact Or.inl rfl
  invokeRelName_phase := fun _ s _ _ hact => by
    cases s <;> cases hact
  inRelName_action := fun _ s hs => by
    cases s <;> cases hs
  inRelName_read_phase := fun _ s _ _ _ _ hs _ => by
    cases s <;> cases hs
  inRelName_write_phase := fun _ s _ _ _ _ hs _ => by
    cases s <;> cases hs

/-- Helper: 3 consecutive solo reads of `p` from `scan` at index `0` complete one collect buffer
equal to `C.reg`, updating `prev` / `sScan` or invoking `pubWFApplyScan` on match. -/
theorem pubWF_solo_collect3 {n : Nat} (p : Fin n)
    (C : Config n 3 (WFMWMRState n 3) (WFRegVal n))
    (S : NatSet) (pos : Fin 3) (seq : Nat) (sScan : NatSet) (prev : Option (WFRegBuf n 3))
    (cur : WFRegBuf n 3)
    (hst : C.proc p = WFMWMRState.scan S pos seq sScan prev (Fin.mk 0 (by decide)) cur) :
    let hb3 : 0 < 3 := by decide
    let A := pubWFMWMRAlg n 3 hb3
    let cfull : WFRegBuf n 3 := WFRegBuf.mk C.reg
    let sScan' := (unionRegs (fun j => (C.reg j).set)).union sScan
    (exec A C [(p, ()), (p, ()), (p, ())]).reg = C.reg /\
    (exec A C [(p, ()), (p, ()), (p, ())]).proc p =
      if 3 <= sScan'.card then
        WFMWMRState.done (3 * (3 - 1) / 2 + p.val + 1) seq
      else
        match prev with
        | some prevBuf =>
          if prevBuf = cfull then pubWFApplyScan hb3 p pos seq (fun j => (C.reg j).set)
          else WFMWMRState.scan S pos seq sScan' (some cfull) (Fin.mk 0 hb3) WFRegBuf.empty
        | none =>
          WFMWMRState.scan S pos seq sScan' (some cfull) (Fin.mk 0 hb3) WFRegBuf.empty := by
  intro hb3 A cfull sScan'
  let r0 : Fin 3 := Fin.mk 0 (by decide)
  let r1 : Fin 3 := Fin.mk 1 (by decide)
  let r2 : Fin 3 := Fin.mk 2 (by decide)
  have h1_reg : (stepCfg A C (p, ())).reg = C.reg := by
    dsimp only [stepCfg, A, pubWFMWMRAlg]; rw [hst]; rfl
  have h1_proc : (stepCfg A C (p, ())).proc p =
      WFMWMRState.scan S pos seq sScan prev r1 (cur.set r0 (C.reg r0)) := by
    dsimp only [stepCfg, A, pubWFMWMRAlg]; rw [hst]; simp [pubWFMWMRAction, r0, r1]
  let C1 := stepCfg A C (p, ())
  have h2_reg : (stepCfg A C1 (p, ())).reg = C.reg := by
    dsimp only [stepCfg, A, pubWFMWMRAlg]; rw [h1_proc]; exact h1_reg
  have h2_proc : (stepCfg A C1 (p, ())).proc p =
      WFMWMRState.scan S pos seq sScan prev r2 ((cur.set r0 (C.reg r0)).set r1 (C.reg r1)) := by
    dsimp only [stepCfg, A, pubWFMWMRAlg]; rw [h1_proc, h1_reg]; simp [pubWFMWMRAction, r1, r2]
  let C2 := stepCfg A C1 (p, ())
  have hbuf_eq : ((cur.set r0 (C.reg r0)).set r1 (C.reg r1)).set r2 (C.reg r2) = WFRegBuf.mk C.reg := by
    apply WFRegBuf.ext; intro j
    match j with
    | Fin.mk 0 _ => simp [WFRegBuf.set, updateFn, r0, r1, r2]
    | Fin.mk 1 _ => simp [WFRegBuf.set, updateFn, r0, r1, r2]
    | Fin.mk 2 _ => simp [WFRegBuf.set, updateFn, r0, r1, r2]
  have h3_eq : exec A C [(p, ()), (p, ()), (p, ())] = stepCfg A C2 (p, ()) := rfl
  rw [h3_eq]
  refine And.intro ?_ ?_
  . dsimp only [stepCfg, A, pubWFMWMRAlg]; rw [h2_proc]; exact h2_reg
  . dsimp only [stepCfg, A, pubWFMWMRAlg]; rw [h2_proc, h2_reg]
    simp only [pubWFMWMRAction, updateFn_same]
    have hnot : Not (r2.val + 1 < 3) := by decide
    simp only [hnot, dite_false]
    rw [hbuf_eq]; dsimp only [cfull, sScan']
    by_cases hab : 3 <= ((unionRegs (fun j => (C.reg j).set)).union sScan).card
    . simp only [hab, ite_true]
    . simp only [hab, ite_false]
      cases prev with
      | none => rfl
      | some pb =>
        by_cases heq : pb = WFRegBuf.mk C.reg
        . simp only [heq, ite_true]
        . simp only [heq, ite_false]

/-- Helper: 6 consecutive solo reads of `p` from `scan` with `prev = none` and `idx = 0` perform a
clean double-collect returning `pubWFApplyScan` whenever `|sScan'| < 3`. -/
theorem pubWF_solo_scan6 {n : Nat} (p : Fin n)
    (C : Config n 3 (WFMWMRState n 3) (WFRegVal n))
    (S : NatSet) (pos : Fin 3) (seq : Nat) (sScan : NatSet) (cur : WFRegBuf n 3)
    (hst : C.proc p = WFMWMRState.scan S pos seq sScan none (Fin.mk 0 (by decide)) cur)
    (hsmall : ((unionRegs (fun j => (C.reg j).set)).union sScan).card < 3) :
    let hb3 : 0 < 3 := by decide
    let A := pubWFMWMRAlg n 3 hb3
    (exec A C (List.replicate 6 (p, ()))).reg = C.reg /\
    (exec A C (List.replicate 6 (p, ()))).proc p =
      pubWFApplyScan hb3 p pos seq (fun j => (C.reg j).set) := by
  intro hb3 A
  have hrep : List.replicate 6 (p, ()) = [(p, ()), (p, ()), (p, ())] ++ [(p, ()), (p, ()), (p, ())] := rfl
  have hc1 := pubWF_solo_collect3 p C S pos seq sScan none cur hst
  dsimp only at hc1
  have hnot3 : Not (3 <= ((unionRegs (fun j => (C.reg j).set)).union sScan).card) := by omega
  have hp1 : (exec A C [(p, ()), (p, ()), (p, ())]).proc p =
      WFMWMRState.scan S pos seq ((unionRegs (fun j => (C.reg j).set)).union sScan)
        (some (WFRegBuf.mk C.reg)) (Fin.mk 0 hb3) WFRegBuf.empty := by
    have h := hc1.2; simp only [hnot3, ite_false] at h; exact h
  let C1 := exec A C [(p, ()), (p, ()), (p, ())]
  have hc2 := pubWF_solo_collect3 p C1 S pos seq
    ((unionRegs (fun j => (C.reg j).set)).union sScan) (some (WFRegBuf.mk C.reg)) WFRegBuf.empty hp1
  dsimp only at hc2
  have hunion_idemp : (unionRegs (fun j => (C1.reg j).set)).union
      ((unionRegs (fun j => (C.reg j).set)).union sScan) =
      (unionRegs (fun j => (C.reg j).set)).union sScan := by
    rw [hc1.1]
    apply NatSet.ext; intro x
    simp only [NatSet.mem_union]
    constructor
    . intro h
      cases h with
      | inl h1 => exact Or.inl h1
      | inr h2 => exact h2
    . intro h; exact Or.inr h
  rw [hrep, exec_append]
  refine And.intro (hc2.1.trans hc1.1) ?_
  have h2 := hc2.2
  rw [hunion_idemp, hc1.1] at h2
  simp only [hnot3, ite_false, ite_true] at h2
  exact h2

/-- 30-step `b = 3, n = 2` schedule witnessing the published Algorithm 2 Line 8 duplicate-name bug
(`p0 = 0`, `p1 = 1`): `p1` writes `R[0]`, `p0` overwrites `R[0]`, `p1` scans and drops itself via
Line 8 (`S := {0}`), writes `{0}` to `R[1]` and `R[2]`, returns `1`, and `p0` scans and returns `1`. -/
def dupNameSched : Schedule 2 Unit :=
  let p0 : Fin 2 := Fin.mk 0 (by decide)
  let p1 : Fin 2 := Fin.mk 1 (by decide)
  [(p1, ()), (p1, ()), (p0, ()), (p0, ())] ++
    List.replicate 6 (p1, ()) ++
    [(p1, ())] ++ List.replicate 6 (p1, ()) ++
    [(p1, ())] ++ List.replicate 6 (p1, ()) ++
    List.replicate 6 (p0, ())

/-- Erratum witness: published Algorithm 2 Line 8 (`WaitFreeUB.tex` Line 459, omitting `\cup S`)
violates renaming uniqueness on `b = 3` registers and `n = 2` processes: after the 30-step
reachable execution `dupNameSched`, BOTH distinct processes `p0 = 0` and `p1 = 1` simultaneously
own name `1`, refuting `IsRenamingSpec (pubWFMWMRAlg 2 3 _) b' f` for every `b'` and `f`. -/
theorem erratum_alg2_line8_dup_name_ce :
    let hb3 : 0 < 3 := by decide
    let A := pubWFMWMRAlg 2 3 hb3
    let p0 : Fin 2 := Fin.mk 0 (by decide)
    let p1 : Fin 2 := Fin.mk 1 (by decide)
    let Cend := exec A (initCfg A) dupNameSched
    Reachable A Cend /\
    Not (p0 = p1) /\
    OwnsName A Cend p0 1 /\
    OwnsName A Cend p1 1 /\
    forall (b' : Nat) (f : Nat -> Nat), Not (IsRenamingSpec A b' f) := by
  intro hb3 A p0 p1 Cend
  have hne : Not (p0 = p1) := by decide
  let s0 : NatSet := NatSet.singleton 0
  let s1 : NatSet := NatSet.singleton 1
  let r0 : Fin 3 := Fin.mk 0 (by decide)
  let r1 : Fin 3 := Fin.mk 1 (by decide)
  let r2 : Fin 3 := Fin.mk 2 (by decide)
  let v01 : WFRegVal 2 := WFRegVal.mk s0 (some p0) 1
  let v12 : WFRegVal 2 := WFRegVal.mk s0 (some p1) 2
  let v13 : WFRegVal 2 := WFRegVal.mk s0 (some p1) 3
  have hne_emp_s0 : Not (NatSet.empty = s0) := fun h =>
    NatSet.not_mem_empty 0 (by rw [h]; exact (NatSet.mem_singleton 0 0).mpr rfl)
  have hs0_card : s0.card = 1 := rfl
  have hsm_s01 : (s0.union s1).card < 3 := by decide
  have hsm_s00 : (s0.union s0).card < 3 := by decide
  have hchain :
      forall (C_pre C1 C2 C3 C4 C5 C6 : Config 2 3 (WFMWMRState 2 3) (WFRegVal 2)),
        C_pre = exec A (initCfg A) [(p1, ()), (p1, ()), (p0, ()), (p0, ())] ->
        C1 = exec A C_pre (List.replicate 6 (p1, ())) ->
        C2 = stepCfg A C1 (p1, ()) ->
        C3 = exec A C2 (List.replicate 6 (p1, ())) ->
        C4 = stepCfg A C3 (p1, ()) ->
        C5 = exec A C4 (List.replicate 6 (p1, ())) ->
        C6 = exec A C5 (List.replicate 6 (p0, ())) ->
        C6.proc p0 = WFMWMRState.done 1 1 /\ C6.proc p1 = WFMWMRState.done 1 3 := by
    intro C_pre C1 C2 C3 C4 C5 C6 hCpre_def hC1_def hC2_def hC3_def hC4_def hC5_def hC6_def
    have hpre_p1 : C_pre.proc p1 =
        WFMWMRState.scan s1 r0 1 s1 none r0 WFRegBuf.empty := by
      rw [hCpre_def]; dsimp only [exec, stepCfg, A, pubWFMWMRAlg, initCfg]
      simp [pubWFMWMRAction, updateFn, p0, p1, s1, r0]
    have hpre_p0 : C_pre.proc p0 =
        WFMWMRState.scan s0 r0 1 s0 none r0 WFRegBuf.empty := by
      rw [hCpre_def]; dsimp only [exec, stepCfg, A, pubWFMWMRAlg, initCfg]
      simp [pubWFMWMRAction, updateFn, p0, p1, s0, r0]
    have hpre_reg : C_pre.reg = fun j : Fin 3 => if j = r0 then v01 else initWFRegVal := by
      funext j; rw [hCpre_def]
      dsimp only [exec, stepCfg, A, pubWFMWMRAlg, initCfg]
      simp only [pubWFMWMRAction, updateFn, p0, p1, s0, r0, v01]
      match j with
      | Fin.mk 0 _ => rfl
      | Fin.mk 1 _ => rfl
      | Fin.mk 2 _ => rfl
    have hu1 : unionRegs (fun j => (C_pre.reg j).set) = s0 := by
      rw [hpre_reg]; apply NatSet.ext; intro x; rw [mem_unionRegs]
      constructor
      . intro h; cases h with | intro j hj =>
          match j with
          | Fin.mk 0 _ => exact hj
          | Fin.mk 1 _ => exact False.elim (NatSet.not_mem_empty _ hj)
          | Fin.mk 2 _ => exact False.elim (NatSet.not_mem_empty _ hj)
      . intro hx; exact Exists.intro r0 hx
    have hsm1 : ((unionRegs (fun j => (C_pre.reg j).set)).union s1).card < 3 := by
      rw [hu1]; exact hsm_s01
    have hc1 := pubWF_solo_scan6 p1 C_pre s1 r0 1 s1 WFRegBuf.empty hpre_p1 hsm1
    have hC1_reg : C1.reg = fun j : Fin 3 => if j = r0 then v01 else initWFRegVal := by
      rw [hC1_def]; exact hc1.1.trans hpre_reg
    have hC1_p0 : C1.proc p0 = WFMWMRState.scan s0 r0 1 s0 none r0 WFRegBuf.empty := by
      rw [hC1_def]
      have huna := exec_proc_unaffected A C_pre (sigma := List.replicate 6 (p1, ())) (q := p0)
        (fun st hm => by have hst := List.eq_of_mem_replicate hm; rw [hst]; exact Ne.symm hne)
      exact huna.trans hpre_p0
    have hC1_p1 : C1.proc p1 = WFMWMRState.poisedWrite s0 r1 1 := by
      rw [hC1_def, hc1.2]; unfold pubWFApplyScan; dsimp only
      rw [hu1, hpre_reg, hs0_card]
      have hall : (List.finRange 3).all (fun j =>
          decide (((if j = r0 then v01 else initWFRegVal).set) = s0)) = false := by
        simp [List.finRange, r0, v01, initWFRegVal, hne_emp_s0]
      rw [hall]; rfl
    have hC2_p1 : C2.proc p1 = WFMWMRState.scan s0 r1 2 s0 none r0 WFRegBuf.empty := by
      rw [hC2_def]; dsimp only [stepCfg, A, pubWFMWMRAlg]; rw [hC1_p1]; simp [pubWFMWMRAction, r0]
    have hC2_p0 : C2.proc p0 = WFMWMRState.scan s0 r0 1 s0 none r0 WFRegBuf.empty := by
      rw [hC2_def, stepCfg_proc_other A C1 (p1, ()) hne]; exact hC1_p0
    have hC2_reg : C2.reg = fun j : Fin 3 =>
        if j = r1 then v12 else if j = r0 then v01 else initWFRegVal := by
      funext j; rw [hC2_def]; dsimp only [stepCfg, A, pubWFMWMRAlg]; rw [hC1_p1]
      dsimp only [pubWFMWMRAction]; rw [hC1_reg]
      by_cases hj1 : j = r1
      . subst hj1; simp [updateFn, v12]
      . simp [updateFn, hj1]
    have hu2 : unionRegs (fun j => (C2.reg j).set) = s0 := by
      rw [hC2_reg]; apply NatSet.ext; intro x; rw [mem_unionRegs]
      constructor
      . intro h; cases h with | intro j hj =>
          match j with
          | Fin.mk 0 _ => exact hj
          | Fin.mk 1 _ => exact hj
          | Fin.mk 2 _ => exact False.elim (NatSet.not_mem_empty _ hj)
      . intro hx; exact Exists.intro r0 hx
    have hsm2 : ((unionRegs (fun j => (C2.reg j).set)).union s0).card < 3 := by
      rw [hu2]; exact hsm_s00
    have hc2 := pubWF_solo_scan6 p1 C2 s0 r1 2 s0 WFRegBuf.empty hC2_p1 hsm2
    have hC3_reg : C3.reg = fun j : Fin 3 =>
        if j = r1 then v12 else if j = r0 then v01 else initWFRegVal := by
      rw [hC3_def]; exact hc2.1.trans hC2_reg
    have hC3_p0 : C3.proc p0 = WFMWMRState.scan s0 r0 1 s0 none r0 WFRegBuf.empty := by
      rw [hC3_def]
      have huna := exec_proc_unaffected A C2 (sigma := List.replicate 6 (p1, ())) (q := p0)
        (fun st hm => by have hst := List.eq_of_mem_replicate hm; rw [hst]; exact Ne.symm hne)
      exact huna.trans hC2_p0
    have hC3_p1 : C3.proc p1 = WFMWMRState.poisedWrite s0 r2 2 := by
      rw [hC3_def, hc2.2]; unfold pubWFApplyScan; dsimp only
      rw [hu2, hC2_reg, hs0_card]
      have hall : (List.finRange 3).all (fun j =>
          decide (((if j = r1 then v12 else if j = r0 then v01 else initWFRegVal).set) = s0)) = false := by
        simp [List.finRange, r0, r1, v01, v12, initWFRegVal, hne_emp_s0]
      rw [hall]; rfl
    have hC4_p1 : C4.proc p1 = WFMWMRState.scan s0 r2 3 s0 none r0 WFRegBuf.empty := by
      rw [hC4_def]; dsimp only [stepCfg, A, pubWFMWMRAlg]; rw [hC3_p1]; simp [pubWFMWMRAction, r0]
    have hC4_p0 : C4.proc p0 = WFMWMRState.scan s0 r0 1 s0 none r0 WFRegBuf.empty := by
      rw [hC4_def, stepCfg_proc_other A C3 (p1, ()) hne]; exact hC3_p0
    have hC4_reg : C4.reg = fun j : Fin 3 =>
        if j = r2 then v13 else if j = r1 then v12 else v01 := by
      funext j; rw [hC4_def]; dsimp only [stepCfg, A, pubWFMWMRAlg]; rw [hC3_p1]
      dsimp only [pubWFMWMRAction]; rw [hC3_reg]
      match j with
      | Fin.mk 0 _ => simp [updateFn, r0, r1, r2, v01]
      | Fin.mk 1 _ => simp [updateFn, r1, r2, v12]
      | Fin.mk 2 _ => simp [updateFn, r2, v13]
    have hu4 : unionRegs (fun j => (C4.reg j).set) = s0 := by
      rw [hC4_reg]; apply NatSet.ext; intro x; rw [mem_unionRegs]
      constructor
      . intro h; cases h with | intro j hj =>
          match j with
          | Fin.mk 0 _ => exact hj
          | Fin.mk 1 _ => exact hj
          | Fin.mk 2 _ => exact hj
      . intro hx; exact Exists.intro r0 hx
    have hsm4 : ((unionRegs (fun j => (C4.reg j).set)).union s0).card < 3 := by
      rw [hu4]; exact hsm_s00
    have hc4 := pubWF_solo_scan6 p1 C4 s0 r2 3 s0 WFRegBuf.empty hC4_p1 hsm4
    have hC5_reg : C5.reg = fun j : Fin 3 =>
        if j = r2 then v13 else if j = r1 then v12 else v01 := by
      rw [hC5_def]; exact hc4.1.trans hC4_reg
    have hC5_p0 : C5.proc p0 = WFMWMRState.scan s0 r0 1 s0 none r0 WFRegBuf.empty := by
      rw [hC5_def]
      have huna := exec_proc_unaffected A C4 (sigma := List.replicate 6 (p1, ())) (q := p0)
        (fun st hm => by have hst := List.eq_of_mem_replicate hm; rw [hst]; exact Ne.symm hne)
      exact huna.trans hC4_p0
    have hC5_p1 : C5.proc p1 = WFMWMRState.done 1 3 := by
      rw [hC5_def, hc4.2]; unfold pubWFApplyScan; dsimp only
      rw [hu4, hC4_reg, hs0_card]
      have hall : (List.finRange 3).all (fun j =>
          decide (((if j = r2 then v13 else if j = r1 then v12 else v01).set) = s0)) = true := by
        simp [List.finRange, r1, r2, v01, v12, v13]
      rw [hall]; simp only [Bool.or_true, ite_true]; congr 1; decide
    have hu5 : unionRegs (fun j => (C5.reg j).set) = s0 := by
      rw [hC5_def, hc4.1]; exact hu4
    have hsm5 : ((unionRegs (fun j => (C5.reg j).set)).union s0).card < 3 := by
      rw [hu5]; exact hsm_s00
    have hc5 := pubWF_solo_scan6 p0 C5 s0 r0 1 s0 WFRegBuf.empty hC5_p0 hsm5
    have hC6_p0 : C6.proc p0 = WFMWMRState.done 1 1 := by
      rw [hC6_def, hc5.2]; unfold pubWFApplyScan; dsimp only
      rw [hu5, hC5_reg, hs0_card]
      have hall : (List.finRange 3).all (fun j =>
          decide (((if j = r2 then v13 else if j = r1 then v12 else v01).set) = s0)) = true := by
        simp [List.finRange, r1, r2, v01, v12, v13]
      rw [hall]; simp only [Bool.or_true, ite_true]; congr 1; decide
    have hC6_p1 : C6.proc p1 = WFMWMRState.done 1 3 := by
      rw [hC6_def]
      have huna := exec_proc_unaffected A C5 (sigma := List.replicate 6 (p0, ())) (q := p1)
        (fun st hm => by have hst := List.eq_of_mem_replicate hm; rw [hst]; exact hne)
      exact huna.trans hC5_p1
    exact And.intro hC6_p0 hC6_p1
  let C_pre := exec A (initCfg A) [(p1, ()), (p1, ()), (p0, ()), (p0, ())]
  let C1 := exec A C_pre (List.replicate 6 (p1, ()))
  let C2 := stepCfg A C1 (p1, ())
  let C3 := exec A C2 (List.replicate 6 (p1, ()))
  let C4 := stepCfg A C3 (p1, ())
  let C5 := exec A C4 (List.replicate 6 (p1, ()))
  let C6 := exec A C5 (List.replicate 6 (p0, ()))
  have hfin := hchain C_pre C1 C2 C3 C4 C5 C6 rfl rfl rfl rfl rfl rfl rfl
  have hCend_eq : Cend = C6 := by
    dsimp only [Cend, dupNameSched]
    rw [exec_append, exec_append, exec_append, exec_append, exec_append, exec_append]
    rfl
  have hreach : Reachable A Cend := Exists.intro dupNameSched rfl
  have hown0 : OwnsName A Cend p0 1 := by
    rw [hCend_eq]; unfold OwnsName; dsimp only [A, pubWFMWMRAlg]; rw [hfin.1]; rfl
  have hown1 : OwnsName A Cend p1 1 := by
    rw [hCend_eq]; unfold OwnsName; dsimp only [A, pubWFMWMRAlg]; rw [hfin.2]; rfl
  refine And.intro hreach (And.intro hne (And.intro hown0 (And.intro hown1 ?_)))
  intro b' f hspec
  exact hspec.unique_names Cend p0 p1 1 1 hreach hown0 hown1 hne rfl

end PNP.HelmiHW16WaitFreeUpperCore
