/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.HelmiHW16ObsFreeAtomicCore

/-!
# Obstruction-Free Adaptive Renaming Upper Bound and Errata Witnesses (Helmi-Higham-Woelfel 2014/2016)

This module completes the formalization of Section 6 (Obstruction-Free `(b - 1)`-Bounded
`k`-Adaptive Renaming, Algorithms 4 and 5, Theorem 6.7, and Corollary 6.1) of:

- Maryam Helmi, Lisa Higham, and Philipp Woelfel,
  *"Space Bounds for Adaptive Renaming"*,
  *DISC 2014* (`doi:10.1007/978-3-662-45174-8_21`), full version `arXiv:1603.04067v6`.

## Main Results

1. **Linearizable Double-Collect MWMR Implementation (Section 1):**
   - `StampRegVal n`, `RegBuf n b`, `MWMRState n b`, and `obsFreeMWMRAlg`: concrete deterministic
     `SharedMemAlg n b (MWMRState n b) (StampRegVal n) Unit` implementing Algorithms 4 and 5 over
     `b` unbounded MWMR registers using monotonically stamped double-collect snapshots.
   - `mwmr_stamp_fresh` and `mwmr_double_collect_no_write`: any clean double-collect `c1 = c2`
     linearizes at the end of `c1`, returning the exact global register array at that step.
   - `mwmr_linearize_sim`: simulation translating any concrete schedule of `obsFreeMWMRAlg` to an
     atomic-scan execution of `HelmiHW16ObsFreeAtomicCore`, inheriting uniqueness (Lemma 6.4) and
     adaptive name-space bounds (Lemma 6.6).
   - `obsFreeMWMRAlg_obsFree`: obstruction-freedom via `atom_solo_termination_writes`.
   - `theorem_6_7_obsFree_unbounded_mwmr`: honest `b` unbounded-MWMR-register rescope of
     Theorem 6.7 (`(b - 1)`-bounded `k`-adaptive renaming, returning `<= n + b - 1` when `k >= b`).
   - `corollary_6_1_obsFree_f_adaptive`: one-shot obstruction-free `f`-adaptive renaming from
     at most `min({n} u {x | f(x) >= 2n}) + 1` unbounded MWMR registers (explicitly choosing
     `b = n + 1` when `f(n) < 2n`, including tight renaming `f(k) = k`).
2. **Machine-Checked Errata Witnesses (Section 2):**
   - `erratum_alg5_line19_livelock_ce`: reachable `b = 4` counterexample showing that published
     non-deterministic tie-breaking in Algorithm 5 Line 19 admits an infinite solo livelock
     (with `w` writing `R[2] = (empty, w, 1)` and `R[3] = ({(q, 1)}, w, 2)` in 1-based indexing,
     and `p` alternating `j = 2, 3` while rewriting `R[1]` forever).
   - `erratum_thm6_7_seven_writes_ce`: reachable `b = 4` counterexample showing that even under
     deterministic maximum-index tie-breaking, a solo execution takes `7 > 4 = b` writes before
     terminating, refuting the paper's `<= b` solo-write claim in the proof of Theorem 6.7.
-/

set_option autoImplicit false

namespace PNP.HelmiHW16ObsFreeUpperCore

open PNP.HelmiHW16RenamingModelCore
open PNP.HelmiHW16ObsFreeAtomicCore

/-! ## Section 1: Linearizable Double-Collect MWMR Algorithm, Theorem 6.7, and Corollary 6.1 -/

/-- Timestamped unbounded MWMR register value wrapping a `RegVal n` with a monotonic per-writer
sequence number (`0` for the initial value, `>= 1` for all writes). -/
structure StampRegVal (n : Nat) where
  -- Underlying Algorithms 4+5 register triple.
  val : RegVal n
  -- Per-writer write sequence counter (`0` initially, `>= 1` after any write).
  seq : Nat
  deriving DecidableEq

/-- Initial value of each unbounded MWMR register. -/
def initStampVal {n : Nat} : StampRegVal n := StampRegVal.mk initRegVal 0

/-- Local collect buffer holding `b` stamped register snapshots. -/
structure RegBuf (n b : Nat) where
  -- Buffered register value at each index `j : Fin b`.
  get : Fin b -> StampRegVal n

/-- Extensionality for `RegBuf`. -/
theorem RegBuf.ext {n b : Nat} {a c : RegBuf n b}
    (h : forall j : Fin b, a.get j = c.get j) : a = c := by
  cases a; cases c; congr; exact funext h

/-- Decidable equality on `RegBuf n b` via finite enumeration of `Fin b`. -/
instance {n b : Nat} : DecidableEq (RegBuf n b) := fun a c =>
  if h : (List.finRange b).all (fun j => decide (a.get j = c.get j)) = true then
    isTrue (RegBuf.ext (fun j =>
      of_decide_eq_true (List.all_eq_true.mp h j (List.mem_finRange j))))
  else
    isFalse (fun heq => h (List.all_eq_true.mpr (fun j _ => by
      subst heq; exact decide_eq_true rfl)))

/-- Initial all-default collect buffer. -/
def RegBuf.empty {n b : Nat} : RegBuf n b := RegBuf.mk (fun _ => initStampVal)

/-- Update slot `j` of a collect buffer with value `v`. -/
def RegBuf.set {n b : Nat} (buf : RegBuf n b) (j : Fin b) (v : StampRegVal n) : RegBuf n b :=
  RegBuf.mk (updateFn buf.get j v)

/-- Local state of a process in the `b`-register double-collect MWMR realization of Algorithms 4+5. -/
inductive MWMRState (n b : Nat) where
  -- Process is idle (has not invoked `getName()`).
  | idle
  -- Process is poised to write `(S, p, prop)` stamped with `seq` into `R[pos]`.
  | poisedWrite (S : NamingSet n) (prop : Nat) (pos : Fin b) (seq : Nat)
  -- Process is executing the first collect `c1`, poised to read register `idx`.
  | collect1 (S : NamingSet n) (prop : Nat) (pos : Fin b) (seq : Nat)
      (idx : Fin b) (buf1 : RegBuf n b)
  -- Process is executing the second collect `c2`, poised to read register `idx` against `c1`.
  | collect2 (S : NamingSet n) (prop : Nat) (pos : Fin b) (seq : Nat)
      (c1 : RegBuf n b) (idx : Fin b) (buf2 : RegBuf n b)
  -- Process has completed `getName()` and owns name `ret`.
  | done (ret : Nat) (seq : Nat)
  deriving DecidableEq

/-- Monotonic per-process write sequence counter carried in `MWMRState`. -/
def MWMRState.seqOf {n b : Nat} : MWMRState n b -> Nat
  | MWMRState.idle => 1
  | MWMRState.poisedWrite _ _ _ seq => seq
  | MWMRState.collect1 _ _ _ seq _ _ => seq
  | MWMRState.collect2 _ _ _ seq _ _ _ => seq
  | MWMRState.done _ seq => seq

/-- Operational phase of a process in `obsFreeMWMRAlg`. -/
def mwmrPhase {n b : Nat} : MWMRState n b -> ProcPhase
  | MWMRState.idle => ProcPhase.idle
  | MWMRState.done ret _ => ProcPhase.ownsName ret
  | _ => ProcPhase.inGetName

/-- Convert an `applyObsScan` outcome into the next `MWMRState` after a clean double-collect. -/
def mwmrFromAtomScan {n b : Nat} (hb : 0 < b) (p : Fin n) (S : NamingSet n)
    (prop : Nat) (pos : Fin b) (seq : Nat) (view : Fin b -> RegVal n) : MWMRState n b :=
  match applyObsScan hb p S view with
  | AtomProcState.done ret => MWMRState.done ret seq
  | AtomProcState.poisedWrite S' prop' pos' _ => MWMRState.poisedWrite S' prop' pos' seq
  | _ => MWMRState.poisedWrite S prop pos seq

/-- Next atomic step poised by process `p` in `obsFreeMWMRAlg`. -/
def mwmrAction {n b : Nat} (hb : 0 < b) (p : Fin n) :
    MWMRState n b -> StepAction b (MWMRState n b) (StampRegVal n) Unit
  | MWMRState.idle =>
    StepAction.invokeGetName (fun _ =>
      MWMRState.poisedWrite NamingSet.empty 1 (Fin.mk 0 hb) 1)
  | MWMRState.poisedWrite S prop pos seq =>
    StepAction.writeReg pos (StampRegVal.mk (RegVal.mk S (some p) prop) seq) (fun _ =>
      MWMRState.collect1 S prop pos (seq + 1) (Fin.mk 0 hb) RegBuf.empty)
  | MWMRState.collect1 S prop pos seq idx buf1 =>
    StepAction.readReg idx (fun v _ =>
      let buf1' := buf1.set idx v
      if h : idx.val + 1 < b then
        MWMRState.collect1 S prop pos seq (Fin.mk (idx.val + 1) h) buf1'
      else
        MWMRState.collect2 S prop pos seq buf1' (Fin.mk 0 hb) RegBuf.empty)
  | MWMRState.collect2 S prop pos seq c1 idx buf2 =>
    StepAction.readReg idx (fun v _ =>
      let buf2' := buf2.set idx v
      if h : idx.val + 1 < b then
        MWMRState.collect2 S prop pos seq c1 (Fin.mk (idx.val + 1) h) buf2'
      else if c1 = buf2' then
        mwmrFromAtomScan hb p S prop pos seq (fun j => (c1.get j).val)
      else
        MWMRState.collect1 S prop pos seq (Fin.mk 0 hb) RegBuf.empty)
  | MWMRState.done _ _ => StepAction.halt

/-- Concrete deterministic `SharedMemAlg` implementing Algorithms 4 and 5 over `b` unbounded MWMR
registers using linearizable double-collect snapshots. -/
def obsFreeMWMRAlg (n b : Nat) (hb : 0 < b) :
    SharedMemAlg n b (MWMRState n b) (StampRegVal n) Unit where
  initState := fun _ => MWMRState.idle
  initReg := fun _ => initStampVal
  phase := mwmrPhase
  action := mwmrAction hb
  init_idle := fun _ => rfl
  idle_action := fun _ s hs => by
    cases s with
    | idle => exact Exists.intro _ rfl
    | poisedWrite _ _ _ _ => cases hs
    | collect1 _ _ _ _ _ _ => cases hs
    | collect2 _ _ _ _ _ _ _ => cases hs
    | done _ _ => cases hs
  invokeGetName_phase := fun _ s next tau hact => by
    cases s with
    | idle => dsimp only [mwmrAction] at hact; injection hact with hn; rw [<- hn]; exact Or.inl rfl
    | poisedWrite _ _ _ _ => cases hact
    | collect1 _ _ _ _ _ _ => cases hact
    | collect2 _ _ _ _ _ _ _ => cases hact
    | done _ _ => cases hact
  inGetName_action := fun _ s hs => by
    cases s with
    | idle => cases hs
    | done _ _ => cases hs
    | poisedWrite S prop pos seq => exact Or.inr (Exists.intro pos (Exists.intro _ (Exists.intro _ rfl)))
    | collect1 S prop pos seq idx buf1 => exact Or.inl (Exists.intro idx (Exists.intro _ rfl))
    | collect2 S prop pos seq c1 idx buf2 => exact Or.inl (Exists.intro idx (Exists.intro _ rfl))
  inGetName_read_phase := fun p s r next v tau hs hact => by
    cases s with
    | idle => cases hs
    | done _ _ => cases hs
    | poisedWrite _ _ _ _ => cases hact
    | collect1 S prop pos seq idx buf1 =>
      dsimp only [mwmrAction] at hact; injection hact with _ hn; rw [<- hn]
      dsimp only; split <;> exact Or.inl rfl
    | collect2 S prop pos seq c1 idx buf2 =>
      dsimp only [mwmrAction] at hact; injection hact with _ hn; rw [<- hn]
      dsimp only
      split
      . exact Or.inl rfl
      . split
        . dsimp only [mwmrFromAtomScan]
          cases applyObsScan hb p S (fun j => (c1.get j).val) with
          | done ret => exact Or.inr (Exists.intro ret rfl)
          | poisedWrite _ _ _ _ => exact Or.inl rfl
          | idle => exact Or.inl rfl
          | poisedScan _ _ _ => exact Or.inl rfl
        . exact Or.inl rfl
  inGetName_write_phase := fun _ s r v next tau hs hact => by
    cases s with
    | idle => cases hs
    | done _ _ => cases hs
    | collect1 _ _ _ _ _ _ => cases hact
    | collect2 _ _ _ _ _ _ _ => cases hact
    | poisedWrite S prop pos seq =>
      dsimp only [mwmrAction] at hact; injection hact with _ _ hn; rw [<- hn]; exact Or.inl rfl
  ownsName_action := fun _ s x hs => by
    cases s with
    | done _ _ => exact Or.inl rfl
    | idle => cases hs
    | poisedWrite _ _ _ _ => cases hs
    | collect1 _ _ _ _ _ _ => cases hs
    | collect2 _ _ _ _ _ _ _ => cases hs
  invokeRelName_phase := fun _ s _ _ hact => by cases s <;> cases hact
  inRelName_action := fun _ s hs => by cases s <;> cases hs
  inRelName_read_phase := fun _ s _ _ _ _ hs _ => by cases s <;> cases hs
  inRelName_write_phase := fun _ s _ _ _ _ hs _ => by cases s <;> cases hs

/-- `obsFreeMWMRAlg` is a one-shot renaming algorithm. -/
theorem obsFreeMWMRAlg_oneShot (n b : Nat) (hb : 0 < b) : IsOneShot (obsFreeMWMRAlg n b hb) := by
  intro _ s _ hs; cases s <;> cases hs; rfl

/-- Configuration of `obsFreeMWMRAlg` after the first `t` steps of concrete schedule `sigma`. -/
def mwmrCfgAt {n b : Nat} (hb : 0 < b) (sigma : Schedule n Unit) (t : Nat) :
    Config n b (MWMRState n b) (StampRegVal n) :=
  exec (obsFreeMWMRAlg n b hb) (initCfg (obsFreeMWMRAlg n b hb)) (sigma.take t)

/-- Stepping `mwmrCfgAt` from `t` to `t + 1` when `t < sigma.length`. -/
theorem mwmrCfgAt_succ {n b : Nat} (hb : 0 < b) (sigma : Schedule n Unit) {t : Nat}
    (ht : t < sigma.length) :
    mwmrCfgAt hb sigma (t + 1) =
      stepCfg (obsFreeMWMRAlg n b hb) (mwmrCfgAt hb sigma t) (sigma[t]'ht) := by
  unfold mwmrCfgAt; rw [List.take_succ_eq_append_getElem ht, exec_append]; rfl

/-- Every step preserves `1 <= seqOf` and increases `seqOf` monotonically; moreover, every
register holds either the initial value `(none, 0)` or a value written by some `w` with
`1 <= seq < (proc w).seqOf`. -/
theorem mwmr_stamp_fresh {n b : Nat} (hb : 0 < b) (sigma : Schedule n Unit)
    {t : Nat} (ht : t <= sigma.length) :
    let C := mwmrCfgAt hb sigma t
    (forall p : Fin n, 1 <= (C.proc p).seqOf) /\
    (forall j : Fin b,
      ((C.reg j).val.writer = none /\ (C.reg j).seq = 0) \/
      Exists fun w : Fin n => (C.reg j).val.writer = some w /\
        1 <= (C.reg j).seq /\ (C.reg j).seq < (C.proc w).seqOf) := by
  induction t with
  | zero =>
    refine And.intro (fun _ => Nat.le_refl 1) (fun _ => Or.inl (And.intro rfl rfl))
  | succ m ih =>
    have ihm := ih (by omega)
    have hm_lt : m < sigma.length := by omega
    let C := mwmrCfgAt hb sigma m
    let p := (sigma[m]'hm_lt).1
    have hstep_seq : forall q : Fin n, (C.proc q).seqOf <= ((mwmrCfgAt hb sigma (m + 1)).proc q).seqOf := by
      intro q
      rw [mwmrCfgAt_succ hb sigma hm_lt]
      by_cases hqp : q = p
      . subst hqp; dsimp only [stepCfg, obsFreeMWMRAlg, p]
        cases hst : C.proc (sigma[m]'hm_lt).1 with
        | idle => simp [mwmrAction, MWMRState.seqOf]
        | poisedWrite _ _ _ seq => simp [mwmrAction, MWMRState.seqOf]
        | collect1 _ _ _ seq idx buf1 =>
          simp only [mwmrAction, updateFn_same]
          split <;> simp [MWMRState.seqOf]
        | collect2 S prop pos seq c1 idx buf2 =>
          simp only [mwmrAction, updateFn_same]
          split
          . simp [MWMRState.seqOf]
          . split
            . dsimp only [mwmrFromAtomScan]
              cases applyObsScan hb (sigma[m]'hm_lt).1 S (fun j => (c1.get j).val) <;>
                simp [MWMRState.seqOf]
            . simp [MWMRState.seqOf]
        | done _ _ =>
          dsimp only [mwmrAction, C] at hst |-; rw [hst]; exact Nat.le_refl _
      . rw [stepCfg_proc_other (obsFreeMWMRAlg n b hb) C (sigma[m]'hm_lt) hqp]; exact Nat.le_refl _
    refine And.intro (fun q => Nat.le_trans (ihm.1 q) (hstep_seq q)) (fun j => ?_)
    rw [mwmrCfgAt_succ hb sigma hm_lt]
    dsimp only [stepCfg, obsFreeMWMRAlg]
    cases hst : C.proc (sigma[m]'hm_lt).1 with
    | poisedWrite S prop pos seq =>
      dsimp only [mwmrAction]
      by_cases hjp : j = pos
      . subst hjp; right
        refine Exists.intro (sigma[m]'hm_lt).1 (And.intro (by simp) (And.intro ?_ ?_))
        . have h1 := ihm.1 (sigma[m]'hm_lt).1; rw [hst] at h1
          simp only [MWMRState.seqOf] at h1; rw [updateFn_same]; exact h1
        . rw [updateFn_same, updateFn_same]; exact Nat.lt_succ_self seq
      . dsimp only [C] at hst |-
        simp only [updateFn_other (mwmrCfgAt hb sigma m).reg _ hjp]
        cases ihm.2 j with
        | inl h0 => exact Or.inl h0
        | inr hw =>
          cases hw with | intro w hw1 =>
            right; refine Exists.intro w (And.intro hw1.1 (And.intro hw1.2.1 ?_))
            have hmono := hstep_seq w
            rw [mwmrCfgAt_succ hb sigma hm_lt] at hmono
            dsimp only [stepCfg, obsFreeMWMRAlg] at hmono
            rw [hst] at hmono; dsimp only [mwmrAction] at hmono
            exact Nat.lt_of_lt_of_le hw1.2.2 hmono
    | idle =>
      dsimp only [mwmrAction]
      cases ihm.2 j with
      | inl h0 => exact Or.inl h0
      | inr hw =>
        cases hw with | intro w hw1 =>
          right; refine Exists.intro w (And.intro hw1.1 (And.intro hw1.2.1 ?_))
          have hmono := hstep_seq w; rw [mwmrCfgAt_succ hb sigma hm_lt] at hmono
          dsimp only [stepCfg, obsFreeMWMRAlg] at hmono; rw [hst] at hmono
          exact Nat.lt_of_lt_of_le hw1.2.2 hmono
    | collect1 _ _ _ _ _ _ =>
      dsimp only [mwmrAction]
      cases ihm.2 j with
      | inl h0 => exact Or.inl h0
      | inr hw =>
        cases hw with | intro w hw1 =>
          right; refine Exists.intro w (And.intro hw1.1 (And.intro hw1.2.1 ?_))
          have hmono := hstep_seq w; rw [mwmrCfgAt_succ hb sigma hm_lt] at hmono
          dsimp only [stepCfg, obsFreeMWMRAlg] at hmono; rw [hst] at hmono
          exact Nat.lt_of_lt_of_le hw1.2.2 hmono
    | collect2 _ _ _ _ _ _ _ =>
      dsimp only [mwmrAction]
      cases ihm.2 j with
      | inl h0 => exact Or.inl h0
      | inr hw =>
        cases hw with | intro w hw1 =>
          right; refine Exists.intro w (And.intro hw1.1 (And.intro hw1.2.1 ?_))
          have hmono := hstep_seq w; rw [mwmrCfgAt_succ hb sigma hm_lt] at hmono
          dsimp only [stepCfg, obsFreeMWMRAlg] at hmono; rw [hst] at hmono
          exact Nat.lt_of_lt_of_le hw1.2.2 hmono
    | done _ _ =>
      dsimp only [mwmrAction]
      cases ihm.2 j with
      | inl h0 => exact Or.inl h0
      | inr hw => exact Or.inr hw

/-- `seqOf` is monotone along any concrete prefix `t1 <= t2 <= sigma.length`. -/
theorem mwmr_seq_mono {n b : Nat} (hb : 0 < b) (sigma : Schedule n Unit)
    {t1 t2 : Nat} (h12 : t1 <= t2) (ht2 : t2 <= sigma.length) (q : Fin n) :
    ((mwmrCfgAt hb sigma t1).proc q).seqOf <= ((mwmrCfgAt hb sigma t2).proc q).seqOf := by
  induction t2 with
  | zero =>
    have h0 : t1 = 0 := by omega
    subst h0; exact Nat.le_refl _
  | succ m ih =>
    by_cases htm : t1 = m + 1
    . subst htm; exact Nat.le_refl _
    . apply Nat.le_trans (ih (by omega) (by omega))
      have hm_lt : m < sigma.length := by omega
      rw [mwmrCfgAt_succ hb sigma hm_lt]
      by_cases hqp : q = (sigma[m]'hm_lt).1
      . subst hqp; dsimp only [stepCfg, obsFreeMWMRAlg]
        cases hst : (mwmrCfgAt hb sigma m).proc (sigma[m]'hm_lt).1 with
        | idle => simp [mwmrAction, MWMRState.seqOf]
        | poisedWrite _ _ _ _ => simp [mwmrAction, MWMRState.seqOf]
        | collect1 _ _ _ _ _ _ =>
          simp only [mwmrAction, updateFn_same]; split <;> simp [MWMRState.seqOf]
        | collect2 S _ _ _ c1 _ _ =>
          simp only [mwmrAction, updateFn_same]
          split
          . simp [MWMRState.seqOf]
          . split
            . dsimp only [mwmrFromAtomScan]
              cases applyObsScan hb (sigma[m]'hm_lt).1 S (fun j => (c1.get j).val) <;>
                simp [MWMRState.seqOf]
            . simp [MWMRState.seqOf]
        | done _ _ => dsimp only [mwmrAction]; rw [hst]; exact Nat.le_refl _
      . rw [stepCfg_proc_other (obsFreeMWMRAlg n b hb) _ _ hqp]; exact Nat.le_refl _

/-- Double-collect snapshot lemma: if register `j` holds the same stamped value at `t1` and `t2`
(`t1 <= tlin <= t2 <= sigma.length`), then no write modified `j` in `[t1, t2)` and `j` holds the
exact same value at `tlin`. -/
theorem mwmr_double_collect_no_write {n b : Nat} (hb : 0 < b) (sigma : Schedule n Unit)
    {t1 tlin t2 : Nat} (h1 : t1 <= tlin) (h2 : tlin <= t2) (ht2 : t2 <= sigma.length) (j : Fin b)
    (heq : (mwmrCfgAt hb sigma t1).reg j = (mwmrCfgAt hb sigma t2).reg j) :
    (mwmrCfgAt hb sigma tlin).reg j = (mwmrCfgAt hb sigma t1).reg j := by
  have hstep_write : forall k : Nat, (hk : k < sigma.length) ->
      ((mwmrCfgAt hb sigma (k + 1)).reg j = (mwmrCfgAt hb sigma k).reg j) \/
      Exists fun w => Exists fun S => Exists fun prop => Exists fun seq =>
        (sigma[k]'hk).1 = w /\
        (mwmrCfgAt hb sigma k).proc w = MWMRState.poisedWrite S prop j seq /\
        (mwmrCfgAt hb sigma (k + 1)).reg j = StampRegVal.mk (RegVal.mk S (some w) prop) seq := by
    intro k hk
    rw [mwmrCfgAt_succ hb sigma hk]
    dsimp only [stepCfg, obsFreeMWMRAlg]
    cases hst : (mwmrCfgAt hb sigma k).proc (sigma[k]'hk).1 with
    | poisedWrite S prop pos seq =>
      dsimp only [mwmrAction]
      by_cases hjp : j = pos
      . subst hjp; right
        exact Exists.intro (sigma[k]'hk).1 (Exists.intro S (Exists.intro prop (Exists.intro seq
          (And.intro rfl (And.intro hst (updateFn_same _ _ _))))))
      . left; exact updateFn_other _ _ hjp
    | idle => left; rfl
    | collect1 _ _ _ _ _ _ => left; rfl
    | collect2 _ _ _ _ _ _ _ => left; rfl
    | done _ _ => left; rfl
  have hno_write : forall k : Nat, (hk : k < sigma.length) -> t1 <= k -> k < t2 ->
      (mwmrCfgAt hb sigma (k + 1)).reg j = (mwmrCfgAt hb sigma k).reg j := by
    suffices hgen : forall m, t1 <= m -> m <= t2 ->
        (mwmrCfgAt hb sigma m).reg j = (mwmrCfgAt hb sigma t2).reg j ->
        forall k (hk : k < sigma.length), t1 <= k -> k < m ->
          (mwmrCfgAt hb sigma (k + 1)).reg j = (mwmrCfgAt hb sigma k).reg j by
      exact hgen t2 (by omega) (Nat.le_refl t2) rfl
    intro m hm1 hm2
    induction m with
    | zero => intro _ k _ hk1 hk2; omega
    | succ r ih =>
      intro hreg_eq k hk hk1 hk2
      by_cases hrt1 : t1 = r + 1
      . omega
      . have hr_lt : r < sigma.length := by omega
        cases hstep_write r hr_lt with
        | inl hsame =>
          by_cases hkr : k = r
          . subst hkr; exact hsame
          . exact ih (by omega) (by omega) (hsame.symm.trans hreg_eq) k hk hk1 (by omega)
        | inr hwr =>
          exfalso
          cases hwr with | intro w h1w => cases h1w with | intro S h2w =>
            cases h2w with | intro prop h3w => cases h3w with | intro seq h4w =>
              have hval_t1 : (mwmrCfgAt hb sigma t1).reg j =
                  StampRegVal.mk (RegVal.mk S (some w) prop) seq :=
                heq.trans (hreg_eq.symm.trans h4w.2.2)
              have hfr := (mwmr_stamp_fresh hb sigma (by omega : t1 <= sigma.length)).2 j
              rw [hval_t1] at hfr
              cases hfr with
              | inl h0 => cases h0.1
              | inr hw' =>
                cases hw' with | intro w' hw'' =>
                  injection hw''.1 with hww
                  subst hww
                  have hmono := mwmr_seq_mono hb sigma (by omega : t1 <= r) (by omega) w
                  rw [h4w.2.1] at hmono
                  have hlt_s : seq < ((mwmrCfgAt hb sigma t1).proc w).seqOf := hw''.2.2
                  change ((mwmrCfgAt hb sigma t1).proc w).seqOf <= seq at hmono
                  omega
  induction tlin with
  | zero =>
    have h0 : t1 = 0 := by omega
    subst h0; rfl
  | succ r ih =>
    by_cases hrt1 : t1 = r + 1
    . subst hrt1; rfl
    . rw [hno_write r (by omega) (by omega) (by omega)]
      exact ih (by omega) (by omega)

/-- Search forward from step `k` in `sigma` for the first step at which process `p` completes its
second collect `collect2` (reading register `b - 1`), returning `(k_end, c2_final)`. -/
def nextC2EndAux {n b : Nat} (hb : 0 < b) (sigma : Schedule n Unit) (p : Fin n) :
    Nat -> Nat -> Option (Prod Nat (RegBuf n b))
  | _, 0 => none
  | k, fuel + 1 =>
    if hk : k < sigma.length then
      match decide ((sigma[k]'hk).1 = p), (mwmrCfgAt hb sigma k).proc p with
      | true, MWMRState.collect2 _ _ _ _ _ idx buf2 =>
        if idx.val + 1 = b then
          some (k, buf2.set idx ((mwmrCfgAt hb sigma k).reg idx))
        else nextC2EndAux hb sigma p (k + 1) fuel
      | _, _ => nextC2EndAux hb sigma p (k + 1) fuel
    else none

/-- First completion of `collect2` by process `p` at or after step `k` in `sigma`. -/
def nextC2End {n b : Nat} (hb : 0 < b) (sigma : Schedule n Unit) (p : Fin n) (k : Nat) :
    Option (Prod Nat (RegBuf n b)) :=
  nextC2EndAux hb sigma p k (sigma.length - k)

/-- Unfolding `nextC2End` by one step when `k < sigma.length`. -/
theorem nextC2End_step {n b : Nat} (hb : 0 < b) (sigma : Schedule n Unit) (p : Fin n)
    {k : Nat} (hk : k < sigma.length) :
    nextC2End hb sigma p k =
      if (sigma[k]'hk).1 = p then
        match (mwmrCfgAt hb sigma k).proc p with
        | MWMRState.collect2 _ _ _ _ _ idx buf2 =>
          if idx.val + 1 = b then
            some (k, buf2.set idx ((mwmrCfgAt hb sigma k).reg idx))
          else nextC2End hb sigma p (k + 1)
        | _ => nextC2End hb sigma p (k + 1)
      else nextC2End hb sigma p (k + 1) := by
  unfold nextC2End
  have hsub : sigma.length - k = (sigma.length - (k + 1)) + 1 := by omega
  rw [hsub]
  dsimp only [nextC2EndAux]
  simp only [hk, dite_true]
  by_cases hp : (sigma[k]'hk).1 = p
  . simp only [hp, decide_true, ite_true]
    cases (mwmrCfgAt hb sigma k).proc p <;> rfl
  . simp only [hp, decide_false, ite_false]

/-- If `p` is in `collect2 ... idx buf2` at step `k` and `nextC2End hb sigma p k = some (kend, c2)`,
then `c2` agrees with `buf2` on indices `< idx`, and for every `j >= idx` there is a step `t2` in
`[k, kend]` where `reg j = c2.get j`. -/
theorem nextC2End_reads {n b : Nat} (hb : 0 < b) (sigma : Schedule n Unit) (p : Fin n) :
    forall fuel k S prop pos seq c1 idx buf2 kend c2,
      sigma.length - k <= fuel -> k <= sigma.length ->
      (mwmrCfgAt hb sigma k).proc p = MWMRState.collect2 S prop pos seq c1 idx buf2 ->
      nextC2End hb sigma p k = some (kend, c2) ->
      k <= kend /\ kend < sigma.length /\
      (forall j : Fin b, j.val < idx.val -> c2.get j = buf2.get j) /\
      (forall j : Fin b, idx.val <= j.val ->
        Exists fun t2 => k <= t2 /\ t2 <= kend /\ (mwmrCfgAt hb sigma t2).reg j = c2.get j) := by
  intro fuel
  induction fuel with
  | zero =>
    intro k _ _ _ _ _ _ _ _ _ hle hk _ hnext
    have hkeq : k = sigma.length := by omega
    subst hkeq; unfold nextC2End at hnext
    have h0 : sigma.length - sigma.length = 0 := by omega
    rw [h0] at hnext; cases hnext
  | succ f ih =>
    intro k S prop pos seq c1 idx buf2 kend c2 hle hk hst hnext
    by_cases hklt : k < sigma.length
    . rw [nextC2End_step hb sigma p hklt] at hnext
      by_cases hp : (sigma[k]'hklt).1 = p
      . simp only [hp, ite_true, hst] at hnext
        by_cases hlast : idx.val + 1 = b
        . simp only [hlast, ite_true] at hnext
          injection hnext with hpair
          have hke : k = kend := congrArg Prod.fst hpair
          have hc2e : buf2.set idx ((mwmrCfgAt hb sigma k).reg idx) = c2 := congrArg Prod.snd hpair
          subst hke; subst hc2e
          refine And.intro (Nat.le_refl k) (And.intro hklt (And.intro ?_ ?_))
          . intro j hj
            have hjne : Not (j = idx) := fun h => by subst h; omega
            exact updateFn_other buf2.get _ hjne
          . intro j hj
            have hjeq : j = idx := Fin.ext (by omega)
            subst hjeq
            exact Exists.intro k (And.intro (Nat.le_refl k) (And.intro (Nat.le_refl k)
              (updateFn_same buf2.get j _).symm))
        . simp only [hlast, ite_false] at hnext
          have hidx_lt : idx.val + 1 < b := by omega
          have hst1 : (mwmrCfgAt hb sigma (k + 1)).proc p =
              MWMRState.collect2 S prop pos seq c1 (Fin.mk (idx.val + 1) hidx_lt)
                (buf2.set idx ((mwmrCfgAt hb sigma k).reg idx)) := by
            rw [mwmrCfgAt_succ hb sigma hklt]; dsimp only [stepCfg, obsFreeMWMRAlg]
            rw [hp, hst]; simp only [mwmrAction, updateFn_same, hidx_lt, dite_true]
          have hrec := ih (k + 1) S prop pos seq c1 (Fin.mk (idx.val + 1) hidx_lt)
            (buf2.set idx ((mwmrCfgAt hb sigma k).reg idx)) kend c2 (by omega) (by omega) hst1 hnext
          refine And.intro (by omega) (And.intro hrec.2.1 (And.intro ?_ ?_))
          . intro j hj
            have hjne : Not (j = idx) := fun h => by subst h; omega
            exact (hrec.2.2.1 j (show j.val < idx.val + 1 by omega)).trans (updateFn_other buf2.get _ hjne)
          . intro j hj
            by_cases hjeq : j.val = idx.val
            . have hjidx : j = idx := Fin.ext hjeq
              subst hjidx
              have hval := hrec.2.2.1 j (show j.val < j.val + 1 by omega)
              simp only [RegBuf.set, updateFn_same] at hval
              exact Exists.intro k (And.intro (Nat.le_refl k) (And.intro (by omega) hval.symm))
            . cases hrec.2.2.2 j (show idx.val + 1 <= j.val by omega) with | intro t2 ht2 =>
                exact Exists.intro t2 (And.intro (by omega) ht2.2)
      . simp only [hp, ite_false] at hnext
        have hst1 : (mwmrCfgAt hb sigma (k + 1)).proc p =
            MWMRState.collect2 S prop pos seq c1 idx buf2 := by
          rw [mwmrCfgAt_succ hb sigma hklt]
          rw [stepCfg_proc_other (obsFreeMWMRAlg n b hb) _ _ (Ne.symm hp)]
          exact hst
        have hrec := ih (k + 1) S prop pos seq c1 idx buf2 kend c2 (by omega) (by omega) hst1 hnext
        refine And.intro (by omega) (And.intro hrec.2.1 (And.intro hrec.2.2.1 (fun j hj => ?_)))
        cases hrec.2.2.2 j hj with | intro t2 ht2 =>
          exact Exists.intro t2 (And.intro (by omega) ht2.2)
    . have hkeq : k = sigma.length := by omega
      subst hkeq; unfold nextC2End at hnext
      have h0 : sigma.length - sigma.length = 0 := by omega
      rw [h0] at hnext; cases hnext

/-- Atomic-scan step(s) emitted at concrete step `k < sigma.length` by the linearization map. -/
def linStepAt {n b : Nat} (hb : 0 < b) (sigma : Schedule n Unit) (k : Nat) : List (Fin n) :=
  if hk : k < sigma.length then
    let p := (sigma[k]'hk).1
    match (mwmrCfgAt hb sigma k).proc p with
    | MWMRState.idle => [p]
    | MWMRState.poisedWrite _ _ _ _ => [p]
    | MWMRState.collect1 _ _ _ _ idx buf1 =>
      if idx.val + 1 = b then
        let c1 := buf1.set idx ((mwmrCfgAt hb sigma k).reg idx)
        match nextC2End hb sigma p (k + 1) with
        | some (_, c2) => if c1 = c2 then [p] else []
        | none => []
      else []
    | _ => []
  else []

/-- Linearized atomic-scan trace extracted from the first `t` steps of concrete schedule `sigma`. -/
def linPrefix {n b : Nat} (hb : 0 < b) (sigma : Schedule n Unit) : Nat -> List (Fin n)
  | 0 => []
  | t + 1 => linPrefix hb sigma t ++ linStepAt hb sigma t

/-- Per-process simulation relation linking concrete `MWMRState` at step `t` with linearized
`AtomProcState` after `linPrefix hb sigma t`. -/
def SyncProc {n b : Nat} (hb : 0 < b) (sigma : Schedule n Unit) (t : Nat) (p : Fin n)
    (ms : MWMRState n b) (as : AtomProcState n b) : Prop :=
  match ms with
  | MWMRState.idle => as = AtomProcState.idle
  | MWMRState.poisedWrite S prop pos _ =>
    Exists fun hs => as = AtomProcState.poisedWrite S prop pos hs
  | MWMRState.collect1 S prop pos _ idx buf1 =>
    as = AtomProcState.poisedScan S prop pos /\
    forall j : Fin b, j.val < idx.val ->
      Exists fun t1 => t1 < t /\ (mwmrCfgAt hb sigma t1).reg j = buf1.get j
  | MWMRState.collect2 S prop pos _ c1 _ _ =>
    match nextC2End hb sigma p t with
    | some (_, c2) =>
      if c1 = c2 then as = applyObsScan hb p S (fun j => (c1.get j).val)
      else as = AtomProcState.poisedScan S prop pos
    | none => as = AtomProcState.poisedScan S prop pos
  | MWMRState.done ret _ => as = AtomProcState.done ret

/-- Linearization simulation theorem: for every prefix `t <= sigma.length`, the linearized
atomic-scan configuration matches `(mwmrCfgAt hb sigma t).reg` (stripped of timestamps) and
satisfies `SyncProc` for every process `p`. -/
theorem mwmr_linearize_sim {n b : Nat} (hb : 0 < b) (sigma : Schedule n Unit) :
    forall t : Nat, t <= sigma.length ->
      let Cm := mwmrCfgAt hb sigma t
      let Ca := atomExec hb (atomInitCfg n b) (linPrefix hb sigma t)
      (forall j : Fin b, Ca.reg j = (Cm.reg j).val) /\
      (forall p : Fin n, SyncProc hb sigma t p (Cm.proc p) (Ca.proc p)) := by
  intro t ht
  induction t with
  | zero =>
    refine And.intro (fun _ => rfl) (fun _ => rfl)
  | succ k ih =>
    have hk_lt : k < sigma.length := by omega
    have ihk := ih (by omega)
    let p := (sigma[k]'hk_lt).1
    let Cm := mwmrCfgAt hb sigma k
    let Ca := atomExec hb (atomInitCfg n b) (linPrefix hb sigma k)
    have hlin_succ : atomExec hb (atomInitCfg n b) (linPrefix hb sigma (k + 1)) =
        atomExec hb Ca (linStepAt hb sigma k) := by
      simp only [linPrefix, atomExec_append, Ca]
    have hnext_other : forall q : Fin n, Not (q = p) ->
        nextC2End hb sigma q k = nextC2End hb sigma q (k + 1) := by
      intro q hqp
      rw [nextC2End_step hb sigma q hk_lt]
      have hne : Not ((sigma[k]'hk_lt).1 = q) := fun h => hqp h.symm
      simp only [hne, ite_false]
    have hsync_other_unchanged : forall q : Fin n, Not (q = p) ->
        (mwmrCfgAt hb sigma (k + 1)).proc q = Cm.proc q := fun q hqp => by
      rw [mwmrCfgAt_succ hb sigma hk_lt]
      exact stepCfg_proc_other (obsFreeMWMRAlg n b hb) Cm (sigma[k]'hk_lt) hqp
    have hsync_other : forall q : Fin n, Not (q = p) ->
        (atomExec hb Ca (linStepAt hb sigma k)).proc q = Ca.proc q ->
        SyncProc hb sigma (k + 1) q ((mwmrCfgAt hb sigma (k + 1)).proc q)
          ((atomExec hb Ca (linStepAt hb sigma k)).proc q) := by
      intro q hqp haq
      rw [hsync_other_unchanged q hqp, haq]
      have hsq := ihk.2 q
      cases hmq : Cm.proc q with
      | idle => rw [hmq] at hsq; exact hsq
      | poisedWrite _ _ _ _ => rw [hmq] at hsq; exact hsq
      | done _ _ => rw [hmq] at hsq; exact hsq
      | collect1 S prop pos seq idx buf1 =>
        rw [hmq] at hsq
        refine And.intro hsq.1 (fun j hj => ?_)
        cases hsq.2 j hj with | intro t1 ht1 => exact Exists.intro t1 (And.intro (by omega) ht1.2)
      | collect2 S prop pos seq c1 idx buf2 =>
        rw [hmq] at hsq; dsimp only [SyncProc] at hsq |-
        rw [<- hnext_other q hqp]; exact hsq
    have hCa_oth : forall q : Fin n, Not (q = p) ->
        (atomExec hb Ca (linStepAt hb sigma k)).proc q = Ca.proc q := by
      intro q hqp
      unfold linStepAt; simp only [hk_lt, dite_true]
      cases (mwmrCfgAt hb sigma k).proc (sigma[k]'hk_lt).1 with
      | idle => exact atomStep_proc_other hb Ca hqp
      | poisedWrite _ _ _ _ => exact atomStep_proc_other hb Ca hqp
      | collect1 _ _ _ _ idx buf1 =>
        dsimp only
        split
        . cases nextC2End hb sigma (sigma[k]'hk_lt).1 (k + 1) with
          | none => rfl
          | some pair =>
            dsimp only
            split
            . exact atomStep_proc_other hb Ca hqp
            . rfl
        . rfl
      | collect2 _ _ _ _ _ _ _ => rfl
      | done _ _ => rfl
    rw [hlin_succ]
    have hsp := ihk.2 p
    cases hmp : Cm.proc p with
    | idle =>
      have hlin_k : linStepAt hb sigma k = [p] := by
        unfold linStepAt; simp only [hk_lt, dite_true]; dsimp only [p] at hmp |-; rw [hmp]
      rw [hmp] at hsp; dsimp only [SyncProc] at hsp
      have hreg1 : forall j, (mwmrCfgAt hb sigma (k + 1)).reg j = Cm.reg j := fun j => by
        rw [mwmrCfgAt_succ hb sigma hk_lt]; dsimp only [stepCfg, obsFreeMWMRAlg, p] at hmp |-
        rw [hmp]; rfl
      have hCa1 : atomExec hb Ca (linStepAt hb sigma k) = atomStep hb Ca p := by rw [hlin_k]; rfl
      refine And.intro (fun j => ?_) (fun q => ?_)
      . rw [hCa1, hreg1 j]; dsimp only [atomStep]; rw [hsp]; exact ihk.1 j
      . by_cases hqp : q = p
        . subst hqp; rw [hCa1, mwmrCfgAt_succ hb sigma hk_lt]
          dsimp only [stepCfg, obsFreeMWMRAlg, atomStep, p] at hmp |-
          rw [hmp, hsp]; simp [mwmrAction, SyncProc]
        . exact hsync_other q hqp (hCa_oth q hqp)
    | poisedWrite S prop pos seq =>
      have hlin_k : linStepAt hb sigma k = [p] := by
        unfold linStepAt; simp only [hk_lt, dite_true]; dsimp only [p] at hmp |-; rw [hmp]
      rw [hmp] at hsp; dsimp only [SyncProc] at hsp
      cases hsp with | intro hs hsp_eq =>
        have hCa1 : atomExec hb Ca (linStepAt hb sigma k) = atomStep hb Ca p := by rw [hlin_k]; rfl
        refine And.intro (fun j => ?_) (fun q => ?_)
        . rw [hCa1, mwmrCfgAt_succ hb sigma hk_lt]
          dsimp only [stepCfg, obsFreeMWMRAlg, atomStep, p] at hmp |-
          rw [hmp, hsp_eq]; dsimp only [mwmrAction]
          by_cases hjp : j = pos
          . subst hjp; simp
          . simp only [updateFn_other _ _ hjp]; exact ihk.1 j
        . by_cases hqp : q = p
          . subst hqp; rw [hCa1, mwmrCfgAt_succ hb sigma hk_lt]
            dsimp only [stepCfg, obsFreeMWMRAlg, atomStep, p] at hmp |-
            rw [hmp, hsp_eq]; simp only [mwmrAction, updateFn_same, SyncProc]
            exact And.intro trivial (fun j hj => by omega)
          . exact hsync_other q hqp (hCa_oth q hqp)
    | collect1 S prop pos seq idx buf1 =>
      rw [hmp] at hsp; dsimp only [SyncProc] at hsp
      have hreg1 : forall j, (mwmrCfgAt hb sigma (k + 1)).reg j = Cm.reg j := fun j => by
        rw [mwmrCfgAt_succ hb sigma hk_lt]; dsimp only [stepCfg, obsFreeMWMRAlg, p] at hmp |-
        rw [hmp]; rfl
      by_cases hlast : idx.val + 1 = b
      . let c1 := buf1.set idx (Cm.reg idx)
        have hm1 : (mwmrCfgAt hb sigma (k + 1)).proc p =
            MWMRState.collect2 S prop pos seq c1 (Fin.mk 0 hb) RegBuf.empty := by
          rw [mwmrCfgAt_succ hb sigma hk_lt]; dsimp only [stepCfg, obsFreeMWMRAlg, p] at hmp |-
          rw [hmp]; simp only [mwmrAction, updateFn_same]
          have hnot : Not (idx.val + 1 < b) := by omega
          simp only [hnot, dite_false]; rfl
        cases hnext : nextC2End hb sigma p (k + 1) with
        | none =>
          have hlin_k : linStepAt hb sigma k = [] := by
            unfold linStepAt; simp only [hk_lt, dite_true]; dsimp only [p] at hmp hnext |-
            rw [hmp]; simp only [hlast, ite_true, hnext]
          rw [hlin_k]
          refine And.intro (fun j => by rw [hreg1 j]; exact ihk.1 j) (fun q => ?_)
          by_cases hqp : q = p
          . subst hqp; rw [hm1]; dsimp only [SyncProc, atomExec]; rw [hnext]; exact hsp.1
          . rw [<- hlin_k]; exact hsync_other q hqp (hCa_oth q hqp)
        | some pair =>
          cases pair with | mk kend c2 =>
            by_cases hclean : c1 = c2
            . have hlin_k : linStepAt hb sigma k = [p] := by
                unfold linStepAt; simp only [hk_lt, dite_true]
                dsimp only [p, Cm, c1] at hmp hnext hclean |-
                rw [hmp]; simp only [hlast, ite_true, hnext, hclean, ite_true]
              have hCa1 : atomExec hb Ca (linStepAt hb sigma k) = atomStep hb Ca p := by rw [hlin_k]; rfl
              have hreads2 := nextC2End_reads hb sigma p (sigma.length - (k + 1)) (k + 1)
                S prop pos seq c1 (Fin.mk 0 hb) RegBuf.empty kend c2 (Nat.le_refl _) (by omega) hm1 hnext
              have hsnap : forall j : Fin b, Cm.reg j = c1.get j := fun j => by
                by_cases hj_idx : j = idx
                . subst hj_idx; simp [c1, RegBuf.set]
                . have hj_lt : j.val < idx.val := by omega
                  cases hsp.2 j hj_lt with | intro t1 ht1 =>
                    cases hreads2.2.2.2 j (Nat.zero_le j.val) with | intro t2 ht2 =>
                      have hc1j : c1.get j = buf1.get j := updateFn_other buf1.get _ hj_idx
                      have h12_eq : (mwmrCfgAt hb sigma t1).reg j = (mwmrCfgAt hb sigma t2).reg j := by
                        rw [ht1.2, ht2.2.2, <- hclean, hc1j]
                      have hsnap_j := mwmr_double_collect_no_write hb sigma (by omega : t1 <= k)
                        (by omega : k <= t2) (by omega) j h12_eq
                      rw [hsnap_j, ht1.2, hc1j]
              have hreg_view : Ca.reg = fun j => (c1.get j).val :=
                funext (fun j => (ihk.1 j).trans (congrArg StampRegVal.val (hsnap j)))
              refine And.intro (fun j => ?_) (fun q => ?_)
              . rw [hCa1, hreg1 j]; dsimp only [atomStep]; rw [hsp.1]; exact ihk.1 j
              . by_cases hqp : q = p
                . subst hqp; rw [hCa1, hm1]
                  dsimp only [atomStep, SyncProc]
                  rw [hsp.1]; dsimp only
                  rw [updateFn_same, hnext]
                  simp only [hclean, ite_true, hreg_view]
                . exact hsync_other q hqp (hCa_oth q hqp)
            . have hlin_k : linStepAt hb sigma k = [] := by
                unfold linStepAt; simp only [hk_lt, dite_true]
                dsimp only [p, Cm, c1] at hmp hnext hclean |-
                rw [hmp]; simp only [hlast, ite_true, hnext, hclean, ite_false]
              rw [hlin_k]
              refine And.intro (fun j => by rw [hreg1 j]; exact ihk.1 j) (fun q => ?_)
              by_cases hqp : q = p
              . subst hqp; rw [hm1]; dsimp only [SyncProc, atomExec]
                rw [hnext]; simp only [hclean, ite_false]; exact hsp.1
              . rw [<- hlin_k]; exact hsync_other q hqp (hCa_oth q hqp)
      . have hidx_lt : idx.val + 1 < b := by omega
        have hlin_k : linStepAt hb sigma k = [] := by
          unfold linStepAt; simp only [hk_lt, dite_true]; dsimp only [p] at hmp |-
          rw [hmp]; simp only [hlast, ite_false]
        rw [hlin_k]
        refine And.intro (fun j => by rw [hreg1 j]; exact ihk.1 j) (fun q => ?_)
        by_cases hqp : q = p
        . subst hqp
          have hm1 : (mwmrCfgAt hb sigma (k + 1)).proc p =
              MWMRState.collect1 S prop pos seq (Fin.mk (idx.val + 1) hidx_lt) (buf1.set idx (Cm.reg idx)) := by
            rw [mwmrCfgAt_succ hb sigma hk_lt]; dsimp only [stepCfg, obsFreeMWMRAlg, p] at hmp |-
            rw [hmp]; simp only [mwmrAction, updateFn_same, hidx_lt, dite_true]; rfl
          rw [hm1]; dsimp only [SyncProc, atomExec]
          refine And.intro hsp.1 (fun j hj => ?_)
          by_cases hjeq : j = idx
          . subst hjeq; exact Exists.intro k (And.intro (Nat.lt_succ_self k) (updateFn_same _ _ _).symm)
          . cases hsp.2 j (by omega) with | intro t1 ht1 =>
              exact Exists.intro t1 (And.intro (by omega) (ht1.2.trans (updateFn_other _ _ hjeq).symm))
        . rw [<- hlin_k]; exact hsync_other q hqp (hCa_oth q hqp)
    | collect2 S prop pos seq c1 idx buf2 =>
      rw [hmp] at hsp; dsimp only [SyncProc] at hsp
      have hlin_k : linStepAt hb sigma k = [] := by
        unfold linStepAt; simp only [hk_lt, dite_true]; dsimp only [p] at hmp |-; rw [hmp]
      have hreg1 : forall j, (mwmrCfgAt hb sigma (k + 1)).reg j = Cm.reg j := fun j => by
        rw [mwmrCfgAt_succ hb sigma hk_lt]; dsimp only [stepCfg, obsFreeMWMRAlg, p] at hmp |-
        rw [hmp]; rfl
      rw [hlin_k]
      refine And.intro (fun j => by rw [hreg1 j]; exact ihk.1 j) (fun q => ?_)
      by_cases hqp : q = p
      . subst hqp
        have hnk := nextC2End_step hb sigma p hk_lt
        have hpp : (sigma[k]'hk_lt).1 = p := rfl
        simp only [hpp, ite_true] at hnk
        dsimp only [Cm] at hmp
        rw [hmp] at hnk
        by_cases hlast : idx.val + 1 = b
        . simp only [hlast, ite_true] at hnk; rw [hnk] at hsp
          have hnot : Not (idx.val + 1 < b) := by omega
          let c2 := buf2.set idx (Cm.reg idx)
          have hm1 : (mwmrCfgAt hb sigma (k + 1)).proc p =
              if c1 = c2 then mwmrFromAtomScan hb p S prop pos seq (fun j => (c1.get j).val)
              else MWMRState.collect1 S prop pos seq (Fin.mk 0 hb) RegBuf.empty := by
            rw [mwmrCfgAt_succ hb sigma hk_lt]; dsimp only [stepCfg, obsFreeMWMRAlg, p] at hmp |-
            rw [hmp]; simp only [mwmrAction, updateFn_same, hnot, dite_false]; rfl
          rw [hm1]
          dsimp only at hsp
          by_cases hclean : c1 = c2
          . have hclean' : c1 = buf2.set idx ((mwmrCfgAt hb sigma k).reg idx) := hclean
            rw [ite_eq_left_of_eq_true _ _ (eq_true hclean)]
            rw [ite_eq_left_of_eq_true _ _ (eq_true hclean')] at hsp
            dsimp only [mwmrFromAtomScan]
            cases hsc : applyObsScan hb p S (fun j => (c1.get j).val) with
            | done ret => rw [hsc] at hsp; exact hsp
            | poisedWrite S' prop' pos' hs' => rw [hsc] at hsp; exact Exists.intro hs' hsp
            | idle =>
              exfalso; dsimp only [applyObsScan] at hsc
              split at hsc; cases hsc; split at hsc <;> cases hsc
            | poisedScan _ _ _ =>
              exfalso; dsimp only [applyObsScan] at hsc
              split at hsc; cases hsc; split at hsc <;> cases hsc
          . have hclean' : Not (c1 = buf2.set idx ((mwmrCfgAt hb sigma k).reg idx)) := hclean
            rw [ite_eq_right_of_eq_false _ _ (eq_false hclean)]
            rw [ite_eq_right_of_eq_false _ _ (eq_false hclean')] at hsp
            exact And.intro hsp (fun j hj => by dsimp only at hj; omega)
        . simp only [hlast, ite_false] at hnk; rw [hnk] at hsp
          have hidx_lt : idx.val + 1 < b := by omega
          have hm1 : (mwmrCfgAt hb sigma (k + 1)).proc p =
              MWMRState.collect2 S prop pos seq c1 (Fin.mk (idx.val + 1) hidx_lt) (buf2.set idx (Cm.reg idx)) := by
            rw [mwmrCfgAt_succ hb sigma hk_lt]; dsimp only [stepCfg, obsFreeMWMRAlg, p] at hmp |-
            rw [hmp]; simp only [mwmrAction, updateFn_same, hidx_lt, dite_true]; rfl
          rw [hm1]; exact hsp
      . rw [<- hlin_k]; exact hsync_other q hqp (hCa_oth q hqp)
    | done ret seq =>
      rw [hmp] at hsp; dsimp only [SyncProc] at hsp
      have hlin_k : linStepAt hb sigma k = [] := by
        unfold linStepAt; simp only [hk_lt, dite_true]; dsimp only [p] at hmp |-; rw [hmp]
      have hreg1 : forall j, (mwmrCfgAt hb sigma (k + 1)).reg j = Cm.reg j := fun j => by
        rw [mwmrCfgAt_succ hb sigma hk_lt]; dsimp only [stepCfg, obsFreeMWMRAlg, p] at hmp |-
        rw [hmp]; rfl
      rw [hlin_k]
      refine And.intro (fun j => by rw [hreg1 j]; exact ihk.1 j) (fun q => ?_)
      by_cases hqp : q = p
      . subst hqp
        have hm1 : (mwmrCfgAt hb sigma (k + 1)).proc p = MWMRState.done ret seq := by
          rw [mwmrCfgAt_succ hb sigma hk_lt]; dsimp only [stepCfg, obsFreeMWMRAlg, p] at hmp |-
          rw [hmp]; dsimp only [mwmrAction]; exact hmp
        rw [hm1]; exact hsp
      . rw [<- hlin_k]; exact hsync_other q hqp (hCa_oth q hqp)

/-- Every process appearing in `linPrefix hb sigma t` participates at step `t` in `obsFreeMWMRAlg`. -/
theorem linPrefix_mem_participates {n b : Nat} (hb : 0 < b) (sigma : Schedule n Unit)
    {t : Nat} (ht : t <= sigma.length) (q : Fin n)
    (hm : Membership.mem (linPrefix hb sigma t) q) :
    participates (obsFreeMWMRAlg n b hb) (mwmrCfgAt hb sigma t) q = true := by
  induction t with
  | zero => cases hm
  | succ k ih =>
    have hk_lt : k < sigma.length := by omega
    have hreach_k : Reachable (obsFreeMWMRAlg n b hb) (mwmrCfgAt hb sigma k) :=
      Exists.intro (sigma.take k) rfl
    rw [linPrefix] at hm
    cases List.mem_append.mp hm with
    | inl hm_prev =>
      rw [mwmrCfgAt_succ hb sigma hk_lt]
      exact oneShot_participates_reachable_step (obsFreeMWMRAlg n b hb)
        (obsFreeMWMRAlg_oneShot n b hb) hreach_k (sigma[k]'hk_lt) q (ih (by omega) hm_prev)
    | inr hm_step =>
      unfold linStepAt at hm_step; simp only [hk_lt, dite_true] at hm_step
      have hqp : q = (sigma[k]'hk_lt).1 := by
        cases hmp : (mwmrCfgAt hb sigma k).proc (sigma[k]'hk_lt).1 <;> rw [hmp] at hm_step
        . cases hm_step with | head => rfl | tail _ h => cases h
        . cases hm_step with | head => rfl | tail _ h => cases h
        . dsimp only at hm_step
          split at hm_step
          . cases hnx : nextC2End hb sigma (sigma[k]'hk_lt).1 (k + 1) with
            | none => rw [hnx] at hm_step; cases hm_step
            | some pair =>
              rw [hnx] at hm_step; dsimp only at hm_step
              split at hm_step
              . cases hm_step with | head => rfl | tail _ h => cases h
              . cases hm_step
          . cases hm_step
        . cases hm_step
        . cases hm_step
      subst hqp
      rw [mwmrCfgAt_succ hb sigma hk_lt]
      unfold participates; dsimp only [stepCfg, obsFreeMWMRAlg]
      cases hmp : (mwmrCfgAt hb sigma k).proc (sigma[k]'hk_lt).1 with
      | idle => simp [mwmrAction, mwmrPhase, ProcPhase.participates]
      | poisedWrite _ _ _ _ => simp [mwmrAction, mwmrPhase, ProcPhase.participates]
      | collect1 _ _ _ _ _ _ =>
        simp only [mwmrAction, updateFn_same]; split <;> rfl
      | collect2 S _ _ _ c1 _ _ =>
        simp only [mwmrAction, updateFn_same]
        split
        . rfl
        . split
          . dsimp only [mwmrFromAtomScan]
            cases applyObsScan hb (sigma[k]'hk_lt).1 S (fun j => (c1.get j).val) <;> rfl
          . rfl
      | done _ _ => dsimp only [mwmrAction]; rw [hmp]; rfl

/-- Helper: running `b - idx.val` solo reads of `p` from `collect1` completes `c1` leaving `reg`
unchanged and matching `C.reg` on all indices `>= idx`. -/
theorem mwmr_solo_collect1 {n b : Nat} (hb : 0 < b) (p : Fin n) :
    forall (rem : Nat) (C : Config n b (MWMRState n b) (StampRegVal n))
      (S : NamingSet n) (prop : Nat) (pos : Fin b) (seq : Nat) (idx : Fin b) (buf1 : RegBuf n b),
      idx.val + rem = b -> 1 <= rem ->
      C.proc p = MWMRState.collect1 S prop pos seq idx buf1 ->
      Exists fun c1 =>
        (exec (obsFreeMWMRAlg n b hb) C (List.replicate rem (p, ()))).reg = C.reg /\
        (exec (obsFreeMWMRAlg n b hb) C (List.replicate rem (p, ()))).proc p =
          MWMRState.collect2 S prop pos seq c1 (Fin.mk 0 hb) RegBuf.empty /\
        (forall j : Fin b, idx.val <= j.val -> c1.get j = C.reg j) /\
        (forall j : Fin b, j.val < idx.val -> c1.get j = buf1.get j) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ _ _ h1; omega
  | succ r ih =>
    intro C S prop pos seq idx buf1 hsum _ hst
    have hstep_reg : (stepCfg (obsFreeMWMRAlg n b hb) C (p, ())).reg = C.reg := by
      dsimp only [stepCfg, obsFreeMWMRAlg]; rw [hst]; rfl
    cases r with
    | zero =>
      have hnot : Not (idx.val + 1 < b) := by omega
      refine Exists.intro (buf1.set idx (C.reg idx)) (And.intro hstep_reg (And.intro ?_ (And.intro ?_ ?_)))
      . dsimp only [List.replicate, exec, stepCfg, obsFreeMWMRAlg]; rw [hst]
        simp only [mwmrAction, updateFn_same, hnot, dite_false]
      . intro j hj; have hje : j = idx := Fin.ext (by omega); subst hje; exact updateFn_same _ _ _
      . intro j hj; have hne : Not (j = idx) := fun h => by subst h; omega
        exact updateFn_other _ _ hne
    | succ r' =>
      have hlt : idx.val + 1 < b := by omega
      have hst1 : (stepCfg (obsFreeMWMRAlg n b hb) C (p, ())).proc p =
          MWMRState.collect1 S prop pos seq (Fin.mk (idx.val + 1) hlt) (buf1.set idx (C.reg idx)) := by
        dsimp only [stepCfg, obsFreeMWMRAlg]; rw [hst]
        simp only [mwmrAction, updateFn_same, hlt, dite_true]
      cases ih (stepCfg (obsFreeMWMRAlg n b hb) C (p, ())) S prop pos seq
          (Fin.mk (idx.val + 1) hlt) (buf1.set idx (C.reg idx))
          (by dsimp only; omega) (by omega) hst1 with
      | intro c1 hc1 =>
        refine Exists.intro c1 (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
        . rw [List.replicate_succ, exec_cons, hc1.1, hstep_reg]
        . rw [List.replicate_succ, exec_cons]; exact hc1.2.1
        . intro j hj
          by_cases hjeq : j.val = idx.val
          . have hje : j = idx := Fin.ext hjeq; subst hje
            exact (hc1.2.2.2 j (Nat.lt_succ_self j.val)).trans (updateFn_same _ _ _)
          . exact (hc1.2.2.1 j (by dsimp only; omega)).trans (congrFun hstep_reg j)
        . intro j hj
          have hne : Not (j = idx) := fun h => by subst h; omega
          exact (hc1.2.2.2 j (by dsimp only; omega)).trans (updateFn_other _ _ hne)

/-- Helper: running `b - idx.val` solo reads of `p` from `collect2` completes `c2` leaving `reg`
unchanged; if `c1` equals `C.reg` on all indices and `buf2` equals `C.reg` on `< idx`, it succeeds
cleanly and applies `mwmrFromAtomScan`. -/
theorem mwmr_solo_collect2 {n b : Nat} (hb : 0 < b) (p : Fin n) :
    forall (rem : Nat) (C : Config n b (MWMRState n b) (StampRegVal n))
      (S : NamingSet n) (prop : Nat) (pos : Fin b) (seq : Nat) (c1 : RegBuf n b)
      (idx : Fin b) (buf2 : RegBuf n b),
      idx.val + rem = b -> 1 <= rem ->
      C.proc p = MWMRState.collect2 S prop pos seq c1 idx buf2 ->
      Exists fun c2 =>
        (exec (obsFreeMWMRAlg n b hb) C (List.replicate rem (p, ()))).reg = C.reg /\
        (exec (obsFreeMWMRAlg n b hb) C (List.replicate rem (p, ()))).proc p =
          (if c1 = c2 then mwmrFromAtomScan hb p S prop pos seq (fun j => (c1.get j).val)
           else MWMRState.collect1 S prop pos seq (Fin.mk 0 hb) RegBuf.empty) /\
        (forall j : Fin b, idx.val <= j.val -> c2.get j = C.reg j) /\
        (forall j : Fin b, j.val < idx.val -> c2.get j = buf2.get j) := by
  intro rem
  induction rem with
  | zero => intro _ _ _ _ _ _ _ _ _ _ h1; omega
  | succ r ih =>
    intro C S prop pos seq c1 idx buf2 hsum _ hst
    have hstep_reg : (stepCfg (obsFreeMWMRAlg n b hb) C (p, ())).reg = C.reg := by
      dsimp only [stepCfg, obsFreeMWMRAlg]; rw [hst]; rfl
    cases r with
    | zero =>
      have hnot : Not (idx.val + 1 < b) := by omega
      refine Exists.intro (buf2.set idx (C.reg idx)) (And.intro hstep_reg (And.intro ?_ (And.intro ?_ ?_)))
      . dsimp only [List.replicate, exec, stepCfg, obsFreeMWMRAlg]; rw [hst]
        simp only [mwmrAction, updateFn_same, hnot, dite_false]
      . intro j hj; have hje : j = idx := Fin.ext (by omega); subst hje; exact updateFn_same _ _ _
      . intro j hj; have hne : Not (j = idx) := fun h => by subst h; omega
        exact updateFn_other _ _ hne
    | succ r' =>
      have hlt : idx.val + 1 < b := by omega
      have hst1 : (stepCfg (obsFreeMWMRAlg n b hb) C (p, ())).proc p =
          MWMRState.collect2 S prop pos seq c1 (Fin.mk (idx.val + 1) hlt) (buf2.set idx (C.reg idx)) := by
        dsimp only [stepCfg, obsFreeMWMRAlg]; rw [hst]
        simp only [mwmrAction, updateFn_same, hlt, dite_true]
      cases ih (stepCfg (obsFreeMWMRAlg n b hb) C (p, ())) S prop pos seq c1
          (Fin.mk (idx.val + 1) hlt) (buf2.set idx (C.reg idx))
          (by dsimp only; omega) (by omega) hst1 with
      | intro c2 hc2 =>
        refine Exists.intro c2 (And.intro ?_ (And.intro ?_ (And.intro ?_ ?_)))
        . rw [List.replicate_succ, exec_cons, hc2.1, hstep_reg]
        . rw [List.replicate_succ, exec_cons]; exact hc2.2.1
        . intro j hj
          by_cases hjeq : j.val = idx.val
          . have hje : j = idx := Fin.ext hjeq; subst hje
            exact (hc2.2.2.2 j (Nat.lt_succ_self j.val)).trans (updateFn_same _ _ _)
          . exact (hc2.2.2.1 j (by dsimp only; omega)).trans (congrFun hstep_reg j)
        . intro j hj
          have hne : Not (j = idx) := fun h => by subst h; omega
          exact (hc2.2.2.2 j (by dsimp only; omega)).trans (updateFn_other _ _ hne)

/-- Concatenating two `List.replicate` lists with the same element sums their lengths. -/
theorem replicate_append {alpha : Type} (m k : Nat) (x : alpha) :
    List.replicate (m + k) x = List.replicate m x ++ List.replicate k x := by
  induction m with
  | zero => simp
  | succ m' ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]

/-- Running `2 * b` solo steps from `collect1` at index `0` completes a clean double-collect
returning `fun j => (C.reg j).val`. -/
theorem mwmr_solo_clean_scan {n b : Nat} (hb : 0 < b) (p : Fin n)
    (C : Config n b (MWMRState n b) (StampRegVal n))
    (S : NamingSet n) (prop : Nat) (pos : Fin b) (seq : Nat) (buf1 : RegBuf n b)
    (hst : C.proc p = MWMRState.collect1 S prop pos seq (Fin.mk 0 hb) buf1) :
    (exec (obsFreeMWMRAlg n b hb) C (List.replicate (2 * b) (p, ()))).reg = C.reg /\
    (exec (obsFreeMWMRAlg n b hb) C (List.replicate (2 * b) (p, ()))).proc p =
      mwmrFromAtomScan hb p S prop pos seq (fun j => (C.reg j).val) := by
  have hrep : List.replicate (2 * b) (p, ()) =
      List.replicate b (p, ()) ++ List.replicate b (p, ()) := by
    rw [<- replicate_append]; congr 1; omega
  cases mwmr_solo_collect1 hb p b C S prop pos seq (Fin.mk 0 hb) buf1 (by dsimp only; omega) hb hst with
  | intro c1 hc1 =>
    let C1 := exec (obsFreeMWMRAlg n b hb) C (List.replicate b (p, ()))
    cases mwmr_solo_collect2 hb p b C1 S prop pos seq c1 (Fin.mk 0 hb) RegBuf.empty
        (by dsimp only; omega) hb hc1.2.1 with
    | intro c2 hc2 =>
      have hc12 : c1 = c2 := RegBuf.ext (fun j => by
        rw [hc1.2.2.1 j (Nat.zero_le _), hc2.2.2.1 j (Nat.zero_le _), hc1.1])
      have hc1_reg : (fun j => (c1.get j).val) = fun j => (C.reg j).val :=
        funext (fun j => congrArg StampRegVal.val (hc1.2.2.1 j (Nat.zero_le _)))
      rw [hrep, exec_append]
      refine And.intro (hc2.1.trans hc1.1) ?_
      rw [hc2.2.1, ite_eq_left_of_eq_true _ _ (eq_true hc12), hc1_reg]

/-- Obstruction-freedom of `obsFreeMWMRAlg` (for `2 <= b`): from any configuration where `p` is
`idle` or `inGetName`, `p` terminates in finitely many solo steps. -/
theorem obsFreeMWMRAlg_obsFree (n b : Nat) (hb : 2 <= b) :
    IsObstructionFreeGetName (obsFreeMWMRAlg n b (pos_of_ge2 hb)) := by
  have hb0 : 0 < b := pos_of_ge2 hb
  let A := obsFreeMWMRAlg n b hb0
  intro C0 p _ _
  have hfrom_write_aux : forall (bound steps : Nat), steps <= bound ->
      forall (C : Config n b (MWMRState n b) (StampRegVal n))
        (S : NamingSet n) (prop : Nat) (pos : Fin b) (seq : Nat) (Ca : AtomConfig n b) (hs : Bool),
      C.proc p = MWMRState.poisedWrite S prop pos seq ->
      Ca.proc p = AtomProcState.poisedWrite S prop pos hs ->
      (forall j, Ca.reg j = (C.reg j).val) ->
      (Exists fun ret => (atomExec hb0 Ca (List.replicate steps p)).proc p = AtomProcState.done ret) ->
      Exists fun k => Exists fun ret => OwnsName A (exec A C (List.replicate k (p, ()))) p ret := by
    intro bound
    induction bound with
    | zero =>
      intro steps hle C S prop pos seq Ca hs _ hpa _ hdone
      have hs0 : steps = 0 := by omega
      subst hs0
      cases hdone with | intro ret hret =>
        dsimp only [List.replicate, atomExec] at hret; rw [hpa] at hret; cases hret
    | succ bd ih =>
      intro steps hle C S prop pos seq Ca hs hpm hpa hreg hdone
      cases steps with
      | zero =>
        cases hdone with | intro ret hret =>
          dsimp only [List.replicate, atomExec] at hret; rw [hpa] at hret; cases hret
      | succ s =>
        cases s with
        | zero =>
          cases hdone with | intro ret hret =>
            simp only [List.replicate_succ, List.replicate_zero, atomExec] at hret
            dsimp only [atomStep] at hret; rw [hpa] at hret; dsimp only at hret
            rw [updateFn_same] at hret; cases hret
        | succ s' =>
          let Cw := stepCfg A C (p, ())
          have hCw_proc : Cw.proc p =
              MWMRState.collect1 S prop pos (seq + 1) (Fin.mk 0 hb0) RegBuf.empty := by
            dsimp only [Cw, stepCfg, A, obsFreeMWMRAlg]; rw [hpm]; simp [mwmrAction]
          have hCw_reg : Cw.reg =
              updateFn C.reg pos (StampRegVal.mk (RegVal.mk S (some p) prop) seq) := by
            dsimp only [Cw, stepCfg, A, obsFreeMWMRAlg]; rw [hpm]; rfl
          have hsc := mwmr_solo_clean_scan hb0 p Cw S prop pos (seq + 1) RegBuf.empty hCw_proc
          let C2 := exec A Cw (List.replicate (2 * b) (p, ()))
          have hC2_eq : exec A C (List.replicate (2 * b + 1) (p, ())) = C2 := by
            rw [List.replicate_succ, exec_cons]
          have hreg2 : (fun j => (Cw.reg j).val) = (atomStep hb0 Ca p).reg := by
            funext j; dsimp only [atomStep]; rw [hpa, hCw_reg]
            by_cases hjp : j = pos
            . subst hjp; simp
            . simp [hjp, hreg j]
          have hreg2' : (fun j => (Cw.reg j).val) =
              updateFn Ca.reg pos (RegVal.mk S (some p) prop) := by
            dsimp only [atomStep] at hreg2; rw [hpa] at hreg2; exact hreg2
          have hCa2_proc : (atomExec hb0 Ca [p, p]).proc p =
              applyObsScan hb0 p S (fun j => (Cw.reg j).val) := by
            simp only [atomExec]; dsimp only [atomStep]; rw [hpa]; dsimp only
            rw [updateFn_same]; dsimp only; rw [<- hreg2']
            exact updateFn_same _ _ _
          have hCa2_reg : (atomExec hb0 Ca [p, p]).reg = fun j => (Cw.reg j).val := by
            simp only [atomExec]; dsimp only [atomStep]; rw [hpa]; dsimp only
            rw [updateFn_same]; dsimp only; exact hreg2'.symm
          have hC2_proc := hsc.2
          dsimp only [mwmrFromAtomScan] at hC2_proc
          cases happ : applyObsScan hb0 p S (fun j => (Cw.reg j).val) with
          | done ret =>
            rw [happ] at hC2_proc
            refine Exists.intro (2 * b + 1) (Exists.intro ret ?_)
            unfold OwnsName; rw [hC2_eq, hC2_proc]; rfl
          | poisedWrite S' prop' pos' hs' =>
            rw [happ] at hC2_proc hCa2_proc
            have hdone' : Exists fun ret =>
                (atomExec hb0 (atomExec hb0 Ca [p, p]) (List.replicate s' p)).proc p =
                  AtomProcState.done ret := by
              cases hdone with | intro ret hret =>
                have hsplit : List.replicate (s' + 2) p = [p, p] ++ List.replicate s' p := by
                  rw [List.replicate_succ, List.replicate_succ]; rfl
                rw [hsplit, atomExec_append] at hret
                exact Exists.intro ret hret
            have hreg_C2 : forall j, (atomExec hb0 Ca [p, p]).reg j = (C2.reg j).val := fun j => by
              rw [hCa2_reg, hsc.1]
            cases ih s' (by omega) C2 S' prop' pos' (seq + 1) (atomExec hb0 Ca [p, p]) hs'
                hC2_proc hCa2_proc hreg_C2 hdone' with
            | intro k2 hk2 => cases hk2 with | intro ret hret =>
              refine Exists.intro ((2 * b + 1) + k2) (Exists.intro ret ?_)
              rw [replicate_append, exec_append, hC2_eq]; exact hret
          | idle =>
            exfalso; dsimp only [applyObsScan] at happ
            split at happ; cases happ; split at happ <;> cases happ
          | poisedScan _ _ _ =>
            exfalso; dsimp only [applyObsScan] at happ
            split at happ; cases happ; split at happ <;> cases happ
  have hfrom_write : forall (C : Config n b (MWMRState n b) (StampRegVal n))
      (S : NamingSet n) (prop : Nat) (pos : Fin b) (seq : Nat),
      C.proc p = MWMRState.poisedWrite S prop pos seq ->
      Exists fun k => Exists fun ret => OwnsName A (exec A C (List.replicate k (p, ()))) p ret := by
    intro C S prop pos seq hpw
    let Ca : AtomConfig n b :=
      AtomConfig.mk (fun _ => AtomProcState.poisedWrite S prop pos false) (fun j => (C.reg j).val)
    cases atom_solo_termination_writes hb Ca p with
    | intro steps hst => cases hst with | intro ret hret =>
      exact hfrom_write_aux steps steps (Nat.le_refl _) C S prop pos seq Ca false hpw rfl
        (fun _ => rfl) (Exists.intro ret hret.2)
  have hfrom_scan_res : forall (C : Config n b (MWMRState n b) (StampRegVal n))
      (S : NamingSet n) (prop : Nat) (pos : Fin b) (seq : Nat) (view : Fin b -> RegVal n),
      C.proc p = mwmrFromAtomScan hb0 p S prop pos seq view ->
      Exists fun k => Exists fun ret => OwnsName A (exec A C (List.replicate k (p, ()))) p ret := by
    intro C S prop pos seq view hst
    dsimp only [mwmrFromAtomScan] at hst
    cases hsc : applyObsScan hb0 p S view with
    | done ret =>
      rw [hsc] at hst
      refine Exists.intro 0 (Exists.intro ret ?_)
      unfold OwnsName; rw [List.replicate_zero, exec_nil, hst]; rfl
    | poisedWrite S' prop' pos' _ => rw [hsc] at hst; exact hfrom_write C S' prop' pos' seq hst
    | idle => rw [hsc] at hst; exact hfrom_write C S prop pos seq hst
    | poisedScan _ _ _ => rw [hsc] at hst; exact hfrom_write C S prop pos seq hst
  have hfrom_c1_zero : forall (C : Config n b (MWMRState n b) (StampRegVal n))
      (S : NamingSet n) (prop : Nat) (pos : Fin b) (seq : Nat) (buf1 : RegBuf n b),
      C.proc p = MWMRState.collect1 S prop pos seq (Fin.mk 0 hb0) buf1 ->
      Exists fun k => Exists fun ret => OwnsName A (exec A C (List.replicate k (p, ()))) p ret := by
    intro C S prop pos seq buf1 hst
    have hsc := mwmr_solo_clean_scan hb0 p C S prop pos seq buf1 hst
    cases hfrom_scan_res (exec A C (List.replicate (2 * b) (p, ()))) S prop pos seq
        (fun j => (C.reg j).val) hsc.2 with
    | intro k2 hk2 => cases hk2 with | intro ret hret =>
      refine Exists.intro (2 * b + k2) (Exists.intro ret ?_)
      rw [replicate_append, exec_append]; exact hret
  have hfrom_c2 : forall (C : Config n b (MWMRState n b) (StampRegVal n))
      (S : NamingSet n) (prop : Nat) (pos : Fin b) (seq : Nat) (c1 : RegBuf n b)
      (idx : Fin b) (buf2 : RegBuf n b),
      C.proc p = MWMRState.collect2 S prop pos seq c1 idx buf2 ->
      Exists fun k => Exists fun ret => OwnsName A (exec A C (List.replicate k (p, ()))) p ret := by
    intro C S prop pos seq c1 idx buf2 hst
    let rem := b - idx.val
    cases mwmr_solo_collect2 hb0 p rem C S prop pos seq c1 idx buf2 (by omega) (by omega) hst with
    | intro c2 hc2 =>
      let C1 := exec A C (List.replicate rem (p, ()))
      by_cases hclean : c1 = c2
      . have hp1 : C1.proc p = mwmrFromAtomScan hb0 p S prop pos seq (fun j => (c1.get j).val) := by
          have h := hc2.2.1; rw [ite_eq_left_of_eq_true _ _ (eq_true hclean)] at h; exact h
        cases hfrom_scan_res C1 S prop pos seq (fun j => (c1.get j).val) hp1 with
        | intro k2 hk2 => cases hk2 with | intro ret hret =>
          refine Exists.intro (rem + k2) (Exists.intro ret ?_)
          rw [replicate_append, exec_append]; exact hret
      . have hp1 : C1.proc p = MWMRState.collect1 S prop pos seq (Fin.mk 0 hb0) RegBuf.empty := by
          have h := hc2.2.1; rw [ite_eq_right_of_eq_false _ _ (eq_false hclean)] at h; exact h
        cases hfrom_c1_zero C1 S prop pos seq RegBuf.empty hp1 with
        | intro k2 hk2 => cases hk2 with | intro ret hret =>
          refine Exists.intro (rem + k2) (Exists.intro ret ?_)
          rw [replicate_append, exec_append]; exact hret
  cases hp : C0.proc p with
  | done ret _ =>
    refine Exists.intro 0 (Exists.intro ret ?_)
    unfold OwnsName; rw [List.replicate_zero, exec_nil, hp]; rfl
  | idle =>
    have h1 : (stepCfg A C0 (p, ())).proc p =
        MWMRState.poisedWrite NamingSet.empty 1 (Fin.mk 0 hb0) 1 := by
      dsimp only [stepCfg, A, obsFreeMWMRAlg]; rw [hp]; simp [mwmrAction]
    cases hfrom_write (stepCfg A C0 (p, ())) NamingSet.empty 1 (Fin.mk 0 hb0) 1 h1 with
    | intro k2 hk2 => cases hk2 with | intro ret hret =>
      refine Exists.intro (k2 + 1) (Exists.intro ret ?_)
      rw [List.replicate_succ, exec_cons]; exact hret
  | poisedWrite S prop pos seq => exact hfrom_write C0 S prop pos seq hp
  | collect1 S prop pos seq idx buf1 =>
    let rem := b - idx.val
    cases mwmr_solo_collect1 hb0 p rem C0 S prop pos seq idx buf1 (by omega) (by omega) hp with
    | intro c1 hc1 =>
      cases hfrom_c2 (exec A C0 (List.replicate rem (p, ()))) S prop pos seq c1
          (Fin.mk 0 hb0) RegBuf.empty hc1.2.1 with
      | intro k2 hk2 => cases hk2 with | intro ret hret =>
        refine Exists.intro (rem + k2) (Exists.intro ret ?_)
        rw [replicate_append, exec_append]; exact hret
  | collect2 S prop pos seq c1 idx buf2 => exact hfrom_c2 C0 S prop pos seq c1 idx buf2 hp

/-- Theorem 6.7 (honest `b` unbounded MWMR register rescope): for any `n : Nat` and `b >= 2`,
`obsFreeMWMRAlg n b` is a deterministic one-shot obstruction-free renaming algorithm over `b`
unbounded MWMR registers that is `(b - 1)`-bounded `k`-adaptive and returns names in
`{1, ..., n + b - 1}` when `k >= b`. -/
theorem theorem_6_7_obsFree_unbounded_mwmr (n b : Nat) (hb : 2 <= b) :
    let A := obsFreeMWMRAlg n b (pos_of_ge2 hb)
    IsOneShot A /\
    IsObstructionFreeGetName A /\
    IsRenamingSpec A (b - 1) (fun k => k) /\
    IsRenamingSpec A n (fun k => if k <= b - 1 then k else n + b - 1) := by
  have hb0 : 0 < b := pos_of_ge2 hb
  let A := obsFreeMWMRAlg n b hb0
  have hos : IsOneShot A := obsFreeMWMRAlg_oneShot n b hb0
  have hof : IsObstructionFreeGetName A := obsFreeMWMRAlg_obsFree n b hb
  have huniq : forall C p q x y, Reachable A C ->
      OwnsName A C p x -> OwnsName A C q y -> Not (p = q) -> Not (x = y) := by
    intro C p q x y hC hpx hqy hne
    cases hC with | intro sigma hsig =>
      subst hsig
      have hsim := mwmr_linearize_sim hb0 sigma sigma.length (Nat.le_refl _)
      have htake : mwmrCfgAt hb0 sigma sigma.length = exec A (initCfg A) sigma := by
        unfold mwmrCfgAt; rw [List.take_length]
      rw [htake] at hsim
      have hpa : (atomCfgAt hb0 (linPrefix hb0 sigma sigma.length)
          (linPrefix hb0 sigma sigma.length).length).proc p = AtomProcState.done x := by
        unfold atomCfgAt; rw [List.take_length]
        have hsp := hsim.2 p
        cases hmp : (exec A (initCfg A) sigma).proc p with
        | done r _ =>
          unfold OwnsName at hpx; rw [hmp] at hpx
          dsimp only [A, obsFreeMWMRAlg, mwmrPhase] at hpx
          injection hpx with hrx; subst hrx; rw [hmp] at hsp; exact hsp
        | idle =>
          unfold OwnsName at hpx; rw [hmp] at hpx; cases hpx
        | poisedWrite _ _ _ _ =>
          unfold OwnsName at hpx; rw [hmp] at hpx; cases hpx
        | collect1 _ _ _ _ _ _ =>
          unfold OwnsName at hpx; rw [hmp] at hpx; cases hpx
        | collect2 _ _ _ _ _ _ _ =>
          unfold OwnsName at hpx; rw [hmp] at hpx; cases hpx
      have hqa : (atomCfgAt hb0 (linPrefix hb0 sigma sigma.length)
          (linPrefix hb0 sigma sigma.length).length).proc q = AtomProcState.done y := by
        unfold atomCfgAt; rw [List.take_length]
        have hsq := hsim.2 q
        cases hmq : (exec A (initCfg A) sigma).proc q with
        | done r _ =>
          unfold OwnsName at hqy; rw [hmq] at hqy
          dsimp only [A, obsFreeMWMRAlg, mwmrPhase] at hqy
          injection hqy with hry; subst hry; rw [hmq] at hsq; exact hsq
        | idle =>
          unfold OwnsName at hqy; rw [hmq] at hqy; cases hqy
        | poisedWrite _ _ _ _ =>
          unfold OwnsName at hqy; rw [hmq] at hqy; cases hqy
        | collect1 _ _ _ _ _ _ =>
          unfold OwnsName at hqy; rw [hmq] at hqy; cases hqy
        | collect2 _ _ _ _ _ _ _ =>
          unfold OwnsName at hqy; rw [hmq] at hqy; cases hqy
      exact lemma_6_4_name_distinctness hb (linPrefix hb0 sigma sigma.length) hne hpa hqa
  have hbounds : forall C p x, Reachable A C -> OwnsName A C p x ->
      1 <= x /\ (numParticipants A C <= b - 1 -> x <= numParticipants A C) /\ x <= n + b - 1 := by
    intro C p x hC hpx
    cases hC with | intro sigma hsig =>
      subst hsig
      have hsim := mwmr_linearize_sim hb0 sigma sigma.length (Nat.le_refl _)
      have htake : mwmrCfgAt hb0 sigma sigma.length = exec A (initCfg A) sigma := by
        unfold mwmrCfgAt; rw [List.take_length]
      rw [htake] at hsim
      have hpa : (atomCfgAt hb0 (linPrefix hb0 sigma sigma.length)
          (linPrefix hb0 sigma sigma.length).length).proc p = AtomProcState.done x := by
        unfold atomCfgAt; rw [List.take_length]
        have hsp := hsim.2 p
        cases hmp : (exec A (initCfg A) sigma).proc p with
        | done r _ =>
          unfold OwnsName at hpx; rw [hmp] at hpx
          dsimp only [A, obsFreeMWMRAlg, mwmrPhase] at hpx
          injection hpx with hrx; subst hrx; rw [hmp] at hsp; exact hsp
        | idle =>
          unfold OwnsName at hpx; rw [hmp] at hpx; cases hpx
        | poisedWrite _ _ _ _ =>
          unfold OwnsName at hpx; rw [hmp] at hpx; cases hpx
        | collect1 _ _ _ _ _ _ =>
          unfold OwnsName at hpx; rw [hmp] at hpx; cases hpx
        | collect2 _ _ _ _ _ _ _ =>
          unfold OwnsName at hpx; rw [hmp] at hpx; cases hpx
      let P := (List.finRange n).filter (fun q => participates A (exec A (initCfg A) sigma) q)
      have hp_in : Membership.mem P p := List.mem_filter.mpr (And.intro (List.mem_finRange p) (by
        unfold participates; rw [hpx]; rfl))
      have hP_w : forall kw q r v, kw < (linPrefix hb0 sigma sigma.length).length ->
          IsAtomWrite hb0 (linPrefix hb0 sigma sigma.length) kw q r v -> Membership.mem P q := by
        intro kw q r v hkw hw
        cases hw with | mk hk' hq _ _ _ _ _ =>
          have hmem_lin : Membership.mem (linPrefix hb0 sigma sigma.length) q := by
            rw [<- hq]; exact List.getElem_mem hk'
          have hpart := linPrefix_mem_participates hb0 sigma (Nat.le_refl _) q hmem_lin
          rw [htake] at hpart
          exact List.mem_filter.mpr (And.intro (List.mem_finRange q) hpart)
      exact lemma_6_6_name_space hb (linPrefix hb0 sigma sigma.length) p x hpa P hp_in hP_w
  refine And.intro hos (And.intro hof (And.intro ?_ ?_))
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

/-- Threshold `d' = min({n} u {x in {1, ..., n} | f(x) >= 2n})` for Corollary 6.1. -/
def cor61Threshold (n : Nat) (f : Nat -> Nat) : Nat :=
  match (posRange n).find? (fun x => decide (2 * n <= f x)) with
  | some x => x
  | none => n

/-- Characterization of `cor61Threshold n f`: it lies in `{1, ..., n}` (for `n >= 1`), is bounded
by every `x in {1, ..., n}` with `2 * n <= f x`, and satisfies `2 * n <= f (cor61Threshold n f)`
whenever `2 * n <= f n`. -/
theorem cor61Threshold_spec (n : Nat) (f : Nat -> Nat) (hn : 1 <= n) :
    let d' := cor61Threshold n f
    1 <= d' /\ d' <= n /\
    (forall x, 1 <= x -> x <= n -> 2 * n <= f x -> d' <= x) /\
    (2 * n <= f n -> 2 * n <= f d') /\
    (f 1 < 2 * n -> 2 <= n -> 2 <= d') := by
  have hfind_le : forall (xs : List Nat) (p : Nat -> Bool) (d : Nat),
      isSortedLT xs -> xs.find? p = some d ->
      Membership.mem xs d /\ p d = true /\ forall x, Membership.mem xs x -> p x = true -> d <= x := by
    intro xs p d hs hf
    induction xs with
    | nil => cases hf
    | cons a rest ih =>
      simp only [List.find?_cons] at hf
      cases hpa : p a with
      | true =>
        rw [hpa] at hf; injection hf with had; subst had
        refine And.intro List.mem_cons_self (And.intro hpa (fun x hx _ => ?_))
        cases hx with
        | head => exact Nat.le_refl a
        | tail _ hmr => exact Nat.le_of_lt (isSortedLT_head_lt hs x hmr)
      | false =>
        rw [hpa] at hf
        have hrec := ih (isSortedLT_tail hs) hf
        refine And.intro (List.mem_cons_of_mem a hrec.1) (And.intro hrec.2.1 (fun x hx hpx => ?_))
        cases hx with
        | head => rw [hpa] at hpx; cases hpx
        | tail _ hmr => exact hrec.2.2 x hmr hpx
  have hpos_sorted : isSortedLT (posRange n) := by
    have hgen : forall k off : Nat, isSortedLT ((List.range k).map (fun i => i + off)) := by
      intro k
      induction k with
      | zero => intro _; trivial
      | succ m ih =>
        intro off
        cases m with
        | zero => simp [List.range_succ]; trivial
        | succ m' =>
          have h1 : (List.range (m' + 2)).map (fun i => i + off) =
              off :: (List.range (m' + 1)).map (fun i => i + (off + 1)) := by
            rw [List.range_succ_eq_map, List.map_cons, List.map_map]
            congr 1
            . omega
            . apply List.map_congr_left; intro x _; dsimp only [Function.comp]; omega
          rw [h1]
          have h2 : (List.range (m' + 1)).map (fun i => i + (off + 1)) =
              (off + 1) :: (List.range m').map (fun i => i + (off + 2)) := by
            rw [List.range_succ_eq_map, List.map_cons, List.map_map]
            congr 1
            . omega
            . apply List.map_congr_left; intro x _; dsimp only [Function.comp]; omega
          have htail := ih (off + 1)
          rw [h2] at htail |-
          exact And.intro (Nat.lt_succ_self off) htail
    exact hgen n 1
  dsimp only; unfold cor61Threshold
  cases hf : (posRange n).find? (fun x => decide (2 * n <= f x)) with
  | some d =>
    dsimp only
    have hs := hfind_le (posRange n) (fun x => decide (2 * n <= f x)) d hpos_sorted hf
    have hmem := mem_posRange.mp hs.1
    have hfd : 2 * n <= f d := of_decide_eq_true hs.2.1
    refine And.intro hmem.1 (And.intro hmem.2 (And.intro ?_ (And.intro (fun _ => hfd) ?_)))
    . intro x hx1 hxn hfx
      exact hs.2.2 x (mem_posRange.mpr (And.intro hx1 hxn)) (decide_eq_true hfx)
    . intro hf1 _
      by_cases hd1 : d = 1
      . subst hd1; omega
      . omega
  | none =>
    dsimp only
    have hnone : forall x, Membership.mem (posRange n) x -> f x < 2 * n := by
      intro x hx
      have hfalse := List.find?_eq_none.mp hf x hx
      simp only [decide_eq_true_eq] at hfalse
      omega
    refine And.intro hn (And.intro (Nat.le_refl n) (And.intro ?_ (And.intro ?_ (fun _ hn2 => hn2))))
    . intro x hx1 hxn hfx
      have hlt := hnone x (mem_posRange.mpr (And.intro hx1 hxn)); omega
    . intro hfn
      have hlt := hnone n (mem_posRange.mpr (And.intro hn (Nat.le_refl n))); omega

/-- Corollary 6.1 (unbounded MWMR rescope): for any non-decreasing `f` with `k <= f(k)` for
`1 <= k <= n` and `f(1) <= n - 1`, setting `b = d'` when `f(n) >= 2n` and `b = n + 1 = d' + 1`
when `f(n) < 2n` gives a deterministic one-shot obstruction-free `n`-bounded `f`-adaptive renaming
algorithm from `b <= min({n} u {x | f(x) >= 2n}) + 1` unbounded MWMR registers. -/
theorem corollary_6_1_obsFree_f_adaptive (n : Nat) (f : Nat -> Nat)
    (hn : 1 <= n)
    (hmono : forall a b, a <= b -> f a <= f b)
    (hge : forall k, 1 <= k -> k <= n -> k <= f k)
    (hf1 : f 1 <= n - 1) :
    let d' := cor61Threshold n f
    let b := if 2 * n <= f n then d' else n + 1
    2 <= b /\ b <= d' + 1 /\
    Exists fun hb : 0 < b =>
      let A := obsFreeMWMRAlg n b hb
      IsOneShot A /\ IsObstructionFreeGetName A /\ IsRenamingSpec A n f := by
  have hn2 : 2 <= n := by have h1 := hge 1 (Nat.le_refl 1) hn; omega
  have hth := cor61Threshold_spec n f hn
  let d' := cor61Threshold n f
  let b := if 2 * n <= f n then d' else n + 1
  have hb2 : 2 <= b := by
    dsimp only [b]
    by_cases hfn : 2 * n <= f n
    . simp only [hfn, ite_true]; exact hth.2.2.2.2 (by omega) hn2
    . simp only [hfn, ite_false]; omega
  have hble : b <= d' + 1 := by
    dsimp only [b]
    by_cases hfn : 2 * n <= f n
    . simp only [hfn, ite_true]; omega
    . simp only [hfn, ite_false]
      have hd'_eq : d' = n := by
        dsimp only [d', cor61Threshold]
        cases hf : (posRange n).find? (fun x => decide (2 * n <= f x)) with
        | none => rfl
        | some x =>
          exfalso
          have hxm := mem_posRange.mp (List.mem_of_find?_eq_some hf)
          have hfx_b : decide (2 * n <= f x) = true :=
            List.find?_some (p := fun y => decide (2 * n <= f y)) hf
          have hfx : 2 * n <= f x := of_decide_eq_true hfx_b
          have hxn := hmono x n hxm.2
          omega
      omega
  have hb0 : 0 < b := pos_of_ge2 hb2
  have h67 := theorem_6_7_obsFree_unbounded_mwmr n b hb2
  refine And.intro hb2 (And.intro hble (Exists.intro hb0
    (And.intro h67.1 (And.intro h67.2.1 ?_))))
  refine IsRenamingSpec.mk h67.2.2.2.unique_names h67.2.2.2.pos_names ?_
  intro C_start sigma p x hCs hsingle hmax
  have hx_le := h67.2.2.2.adaptive_names C_start sigma p x hCs hsingle hmax
  let k := maxParticipants (obsFreeMWMRAlg n b hb0) C_start sigma
  change k <= n at hmax
  have hk1 : 1 <= k := by
    dsimp only [k]
    have hend := oneShot_maxParticipants_eq_end (obsFreeMWMRAlg n b hb0) h67.1 hCs sigma
    rw [hend]
    cases hsingle.2 with | intro st h1 => cases h1 with | intro rest h2 =>
      exact length_filter_pos _ (List.mem_finRange p) (by
        unfold participates; rw [h2.2.2.1]; rfl)
  change x <= if k <= b - 1 then k else n + b - 1 at hx_le
  change x <= f k
  by_cases hklo : k <= b - 1
  . simp only [hklo, ite_true] at hx_le
    exact Nat.le_trans hx_le (hge k hk1 hmax)
  . simp only [hklo, ite_false] at hx_le
    have hfn : 2 * n <= f n := by
      by_cases hfn' : 2 * n <= f n
      . exact hfn'
      . exfalso; dsimp only [b] at hklo; simp only [hfn', ite_false] at hklo; omega
    have hbd' : b = d' := by dsimp only [b]; simp only [hfn, ite_true]
    have hfd' : 2 * n <= f d' := hth.2.2.2.1 hfn
    have hdk : d' <= k := by omega
    have hfk : 2 * n <= f k := Nat.le_trans hfd' (hmono d' k hdk)
    have hdn : d' <= n := hth.2.1
    omega

/-- Tight renaming special case (`f(k) = k`, `n >= 2`): since `f(n) = n < 2n`, Corollary 6.1 uses
`b = n + 1 = cor61Threshold n (fun k => k) + 1` unbounded MWMR registers. -/
theorem corollary_6_1_tight_needs_n_plus_1 (n : Nat) (hn : 2 <= n) :
    cor61Threshold n (fun k => k) = n /\
    let A := obsFreeMWMRAlg n (n + 1) (by omega)
    IsOneShot A /\ IsObstructionFreeGetName A /\ IsRenamingSpec A n (fun k => k) := by
  have hcor := corollary_6_1_obsFree_f_adaptive n (fun k => k) (by omega)
    (fun _ _ h => h) (fun _ _ _ => Nat.le_refl _) (by omega)
  have hlt : Not (2 * n <= n) := by omega
  have hd' : cor61Threshold n (fun k => k) = n := by
    unfold cor61Threshold
    cases hf : (posRange n).find? (fun x => decide (2 * n <= x)) with
    | none => rfl
    | some x =>
      exfalso
      have hxm := mem_posRange.mp (List.mem_of_find?_eq_some hf)
      have hfx_b : decide (2 * n <= x) = true :=
        List.find?_some (p := fun y => decide (2 * n <= y)) hf
      have hfx : 2 * n <= x := of_decide_eq_true hfx_b
      omega
  dsimp only at hcor
  generalize hb_def : (if 2 * n <= n then cor61Threshold n (fun k => k) else n + 1) = b_val at hcor
  have hb_eq : b_val = n + 1 := by rw [<- hb_def]; simp only [hlt, ite_false]
  subst hb_eq
  cases hcor.2.2 with | intro hb0 hspec =>
    exact And.intro hd' hspec

/-! ## Section 2: Machine-Checked Errata Witnesses -/

/-- Minimum index `j : Fin b` satisfying `P j = true` (used to model arbitrary published Line 19
choices alongside `maxFin?`). -/
def minFinAux {b : Nat} (P : Fin b -> Bool) : (k : Nat) -> k <= b -> Option (Fin b)
  | 0, _ => none
  | k + 1, hk =>
    let j : Fin b := Fin.mk (b - (k + 1)) (by omega)
    if P j then some j else minFinAux P k (by omega)

/-- Smallest index `j : Fin b` satisfying `P j = true`, or `none` if none exists. -/
def minFin? {b : Nat} (P : Fin b -> Bool) : Option (Fin b) :=
  minFinAux P b (Nat.le_refl b)

/-- Published non-deterministic Algorithm 5 (`Update`) allowing Line 19 to choose either the
maximum (`pickMin = false`) or minimum (`pickMin = true`) register index written by `w`. -/
def pubObsUpdate {n b : Nat} (pickMin : Bool) (id : Fin n) (S : NamingSet n)
    (view : Fin b -> RegVal n) : NamingSet n :=
  NamingSet.mk fun q =>
    if q = id then none
    else
      let wIdx := if pickMin then minFin? (fun j : Fin b => decide ((view j).writer = some q))
                  else maxFin? (fun j : Fin b => decide ((view j).writer = some q))
      match wIdx with
      | some j => some (view j).proposal
      | none =>
        match maxFin? (fun j : Fin b =>
            ((view j).nset.lookup q).isSome && hasSameWriterBefore view j) with
        | some j => (view j).nset.lookup q
        | none =>
          match maxFin? (fun j : Fin b => ((view j).nset.lookup q).isSome) with
          | some j => (view j).nset.lookup q
          | none => S.lookup q

/-- Published non-deterministic write-position choice (Alg 4 Lines 6-9): deterministic maximum at
Line 7, and arbitrary valid non-matching register `posOpt` at Line 9 when no `id`-owned register
is stale. -/
def pubChoosePos {n b : Nat} (hb : 0 < b) (posOpt : Option (Fin b)) (id : Fin n)
    (S : NamingSet n) (prop : Nat) (view : Fin b -> RegVal n) : Fin b :=
  let target := RegVal.mk S (some id) prop
  match maxFin? (fun i : Fin b => decide ((view i).writer = some id /\ Not (view i = target))) with
  | some i => i
  | none =>
    match posOpt with
    | some j => if Not (view j = target) then j else obsChoosePos hb id S prop view
    | none => obsChoosePos hb id S prop view

/-- Single scheduled step of published non-deterministic atomic-scan Algorithms 4 and 5. -/
structure PubStep (n b : Nat) where
  -- Scheduled process identifier.
  proc : Fin n
  -- Line 19 tie-break choice (`false` = max index, `true` = min index).
  pickMin : Bool
  -- Optional valid Line 9 target register when no own register is stale.
  posOpt : Option (Fin b)
  deriving DecidableEq

/-- Execute one step of published non-deterministic atomic-scan Algorithms 4 and 5. -/
def pubAtomStep {n b : Nat} (hb : 0 < b) (C : AtomConfig n b) (st : PubStep n b) :
    AtomConfig n b :=
  let p := st.proc
  match C.proc p with
  | AtomProcState.idle =>
    AtomConfig.mk
      (updateFn C.proc p (AtomProcState.poisedWrite NamingSet.empty 1 (Fin.mk 0 hb) false)) C.reg
  | AtomProcState.poisedWrite S prop pos _ =>
    AtomConfig.mk
      (updateFn C.proc p (AtomProcState.poisedScan S prop pos))
      (updateFn C.reg pos (RegVal.mk S (some p) prop))
  | AtomProcState.poisedScan S _ _ =>
    let S' := pubObsUpdate st.pickMin p S C.reg
    let prop' := S'.proposed
    let target := RegVal.mk S' (some p) prop'
    let allEq := (List.finRange b).all (fun j => decide (C.reg j = target))
    let nextSt :=
      if b <= S'.card + 1 then AtomProcState.done (b + p.val)
      else if allEq = true then AtomProcState.done prop'
      else AtomProcState.poisedWrite S' prop' (pubChoosePos hb st.posOpt p S' prop' C.reg) true
    AtomConfig.mk (updateFn C.proc p nextSt) C.reg
  | AtomProcState.done _ => C

/-- Execute a finite schedule of published non-deterministic Algorithms 4 and 5. -/
def pubAtomExec {n b : Nat} (hb : 0 < b) :
    AtomConfig n b -> List (PubStep n b) -> AtomConfig n b
  | C, [] => C
  | C, st :: rest => pubAtomExec hb (pubAtomStep hb C st) rest

/-- Concatenation law for `pubAtomExec`. -/
theorem pubAtomExec_append {n b : Nat} (hb : 0 < b) (C : AtomConfig n b)
    (s1 s2 : List (PubStep n b)) :
    pubAtomExec hb C (s1 ++ s2) = pubAtomExec hb (pubAtomExec hb C s1) s2 := by
  induction s1 generalizing C with
  | nil => rfl
  | cons st _ ih => exact ih (pubAtomStep hb C st)

/-- Repeat a list `k` times. -/
def repeatList {alpha : Type} (xs : List alpha) : Nat -> List alpha
  | 0 => []
  | k + 1 => xs ++ repeatList xs k

/-- 14-step reachable prefix for the `b = 4` published Algorithm 5 Line 19 livelock witness
(`q = 0`, `w = 1`, `p = 2`): `w` writes `R[1] = (empty, w, 1)` (1-based `R[2]`) and
`R[2] = ({(q, 1)}, w, 2)` (1-based `R[3]`), then `p` writes `R[0]` (1-based `R[1]`), scans picking
`j = 2` (1-based `j = 3`), and overwrites `R[0] = ({(q, 1), (w, 2)}, p, 3)`. -/
def livelockPrefix : List (PubStep 3 4) :=
  let q : Fin 3 := Fin.mk 0 (by decide)
  let w : Fin 3 := Fin.mk 1 (by decide)
  let p : Fin 3 := Fin.mk 2 (by decide)
  let r1 : Fin 4 := Fin.mk 1 (by decide)
  let r2 : Fin 4 := Fin.mk 2 (by decide)
  [ PubStep.mk w false none,
    PubStep.mk w false none,
    PubStep.mk w false (some r1),
    PubStep.mk w false none,
    PubStep.mk w false (some r2),
    PubStep.mk w false none,
    PubStep.mk q false none,
    PubStep.mk q false none,
    PubStep.mk w false none,
    PubStep.mk w false none,
    PubStep.mk p false none,
    PubStep.mk p false none,
    PubStep.mk p false none,
    PubStep.mk p false none ]

/-- 4-step `p`-only cycle in which `p` alternates Line 19 choices `j = 1` (1-based `2`) and
`j = 2` (1-based `3`), rewriting `R[0]` (1-based `R[1]`) forever without terminating. -/
def livelockCycle : List (PubStep 3 4) :=
  let p : Fin 3 := Fin.mk 2 (by decide)
  [ PubStep.mk p true none,
    PubStep.mk p false none,
    PubStep.mk p false none,
    PubStep.mk p false none ]

/-- Helper deciding `AtomConfig` equality for finite concrete instances. -/
theorem atomConfig_ext {n b : Nat} {C1 C2 : AtomConfig n b}
    (hp : forall p : Fin n, C1.proc p = C2.proc p)
    (hr : forall j : Fin b, C1.reg j = C2.reg j) : C1 = C2 := by
  cases C1; cases C2; congr
  . exact funext hp
  . exact funext hr

/-- Flat 3-process naming set literal avoiding nested closure accumulation during kernel checks. -/
def mkNS3 (v0 v1 v2 : Option Nat) : NamingSet 3 :=
  NamingSet.mk (fun q => match q.val with | 0 => v0 | 1 => v1 | _ => v2)

/-- Flat 3-process, 4-register `AtomConfig` literal for fast one-step kernel verification. -/
def mkCfg34 (p0 p1 p2 : AtomProcState 3 4) (r0 r1 r2 r3 : RegVal 3) : AtomConfig 3 4 :=
  AtomConfig.mk
    (fun q => match q.val with | 0 => p0 | 1 => p1 | _ => p2)
    (fun j => match j.val with | 0 => r0 | 1 => r1 | 2 => r2 | _ => r3)

/-- Single-step equality checker for `pubAtomStep` on flat 3-process, 4-register configs. -/
theorem pubAtomStep34_eq {C1 C2 : AtomConfig 3 4} (st : PubStep 3 4)
    (hp : (List.finRange 3).all (fun x =>
      decide ((pubAtomStep (by decide : 0 < 4) C1 st).proc x = C2.proc x)) = true)
    (hr : (List.finRange 4).all (fun j =>
      decide ((pubAtomStep (by decide : 0 < 4) C1 st).reg j = C2.reg j)) = true) :
    pubAtomStep (by decide : 0 < 4) C1 st = C2 :=
  atomConfig_ext
    (fun x => of_decide_eq_true (List.all_eq_true.mp hp x (List.mem_finRange x)))
    (fun j => of_decide_eq_true (List.all_eq_true.mp hr j (List.mem_finRange j)))

/-- Single-step equality checker for `atomStep` on flat 3-process, 4-register configs. -/
theorem atomStep34_eq {C1 C2 : AtomConfig 3 4} (p : Fin 3)
    (hp : (List.finRange 3).all (fun x =>
      decide ((atomStep (by decide : 0 < 4) C1 p).proc x = C2.proc x)) = true)
    (hr : (List.finRange 4).all (fun j =>
      decide ((atomStep (by decide : 0 < 4) C1 p).reg j = C2.reg j)) = true) :
    atomStep (by decide : 0 < 4) C1 p = C2 :=
  atomConfig_ext
    (fun x => of_decide_eq_true (List.all_eq_true.mp hp x (List.mem_finRange x)))
    (fun j => of_decide_eq_true (List.all_eq_true.mp hr j (List.mem_finRange j)))

/-- Shared flat naming-set and register-value literals for the `b = 4`, `n = 3` errata witnesses. -/
def ceNsE : NamingSet 3 := mkNS3 none none none
/-- Naming set `{(q, 1)}` for `q = 0`. -/
def ceNsQ : NamingSet 3 := mkNS3 (some 1) none none
/-- Naming set `{(q, 1), (w, 2)}` for `q = 0, w = 1`. -/
def ceNsQW2 : NamingSet 3 := mkNS3 (some 1) (some 2) none
/-- Naming set `{(q, 1), (w, 1)}` for `q = 0, w = 1`. -/
def ceNsQW1 : NamingSet 3 := mkNS3 (some 1) (some 1) none
/-- Initial register value `(empty, bot, 1)` on 3 processes. -/
def ceVI : RegVal 3 := RegVal.mk ceNsE none 1
/-- Register value `(empty, w, 1)` written by `w = 1`. -/
def ceVW0 : RegVal 3 := RegVal.mk ceNsE (some (Fin.mk 1 (by decide))) 1
/-- Register value `(empty, q, 1)` written by `q = 0`. -/
def ceVQ0 : RegVal 3 := RegVal.mk ceNsE (some (Fin.mk 0 (by decide))) 1
/-- Register value `({(q, 1)}, w, 2)` written by `w = 1`. -/
def ceVW2 : RegVal 3 := RegVal.mk ceNsQ (some (Fin.mk 1 (by decide))) 2
/-- Register value `(empty, p, 1)` written by `p = 2`. -/
def ceVP0 : RegVal 3 := RegVal.mk ceNsE (some (Fin.mk 2 (by decide))) 1
/-- Register value `({(q, 1), (w, 2)}, p, 3)` written by `p = 2`. -/
def ceVP3 : RegVal 3 := RegVal.mk ceNsQW2 (some (Fin.mk 2 (by decide))) 3
/-- Register value `({(q, 1), (w, 1)}, p, 2)` written by `p = 2`. -/
def ceVP2 : RegVal 3 := RegVal.mk ceNsQW1 (some (Fin.mk 2 (by decide))) 2

/-- Flat initial configuration equal to `atomInitCfg 3 4`. -/
def ceInitCfg : AtomConfig 3 4 :=
  mkCfg34 AtomProcState.idle AtomProcState.idle AtomProcState.idle ceVI ceVI ceVI ceVI

/-- `atomInitCfg 3 4` equals `ceInitCfg`. -/
theorem atomInitCfg34_eq : atomInitCfg 3 4 = ceInitCfg := by
  apply atomConfig_ext
  . intro x
    have h : (List.finRange 3).all (fun y =>
        decide ((atomInitCfg 3 4).proc y = ceInitCfg.proc y)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp h x (List.mem_finRange x))
  . intro j
    have h : (List.finRange 4).all (fun y =>
        decide ((atomInitCfg 3 4).reg y = ceInitCfg.reg y)) = true := by decide
    exact of_decide_eq_true (List.all_eq_true.mp h j (List.mem_finRange j))

/-- Reachable livelock entry configuration `Cloop` for Erratum (a). -/
def ceCloop : AtomConfig 3 4 :=
  mkCfg34
    (AtomProcState.poisedScan ceNsE 1 (Fin.mk 0 (by decide)))
    (AtomProcState.poisedScan ceNsQ 2 (Fin.mk 2 (by decide)))
    (AtomProcState.poisedScan ceNsQW2 3 (Fin.mk 0 (by decide)))
    ceVP3 ceVW0 ceVW2 ceVI

/-- Evaluating `livelockPrefix` from `atomInitCfg 3 4` reaches `ceCloop`. -/
theorem livelockPrefix_reaches_ceCloop :
    pubAtomExec (by decide : 0 < 4) (atomInitCfg 3 4) livelockPrefix = ceCloop := by
  let r0 : Fin 4 := Fin.mk 0 (by decide)
  let r1 : Fin 4 := Fin.mk 1 (by decide)
  let r2 : Fin 4 := Fin.mk 2 (by decide)
  let c1 := mkCfg34 AtomProcState.idle
    (AtomProcState.poisedWrite ceNsE 1 r0 false) AtomProcState.idle ceVI ceVI ceVI ceVI
  let c2 := mkCfg34 AtomProcState.idle
    (AtomProcState.poisedScan ceNsE 1 r0) AtomProcState.idle ceVW0 ceVI ceVI ceVI
  let c3 := mkCfg34 AtomProcState.idle
    (AtomProcState.poisedWrite ceNsE 1 r1 true) AtomProcState.idle ceVW0 ceVI ceVI ceVI
  let c4 := mkCfg34 AtomProcState.idle
    (AtomProcState.poisedScan ceNsE 1 r1) AtomProcState.idle ceVW0 ceVW0 ceVI ceVI
  let c5 := mkCfg34 AtomProcState.idle
    (AtomProcState.poisedWrite ceNsE 1 r2 true) AtomProcState.idle ceVW0 ceVW0 ceVI ceVI
  let c6 := mkCfg34 AtomProcState.idle
    (AtomProcState.poisedScan ceNsE 1 r2) AtomProcState.idle ceVW0 ceVW0 ceVW0 ceVI
  let c7 := mkCfg34 (AtomProcState.poisedWrite ceNsE 1 r0 false)
    (AtomProcState.poisedScan ceNsE 1 r2) AtomProcState.idle ceVW0 ceVW0 ceVW0 ceVI
  let c8 := mkCfg34 (AtomProcState.poisedScan ceNsE 1 r0)
    (AtomProcState.poisedScan ceNsE 1 r2) AtomProcState.idle ceVQ0 ceVW0 ceVW0 ceVI
  let c9 := mkCfg34 (AtomProcState.poisedScan ceNsE 1 r0)
    (AtomProcState.poisedWrite ceNsQ 2 r2 true) AtomProcState.idle ceVQ0 ceVW0 ceVW0 ceVI
  let c10 := mkCfg34 (AtomProcState.poisedScan ceNsE 1 r0)
    (AtomProcState.poisedScan ceNsQ 2 r2) AtomProcState.idle ceVQ0 ceVW0 ceVW2 ceVI
  let c11 := mkCfg34 (AtomProcState.poisedScan ceNsE 1 r0)
    (AtomProcState.poisedScan ceNsQ 2 r2)
    (AtomProcState.poisedWrite ceNsE 1 r0 false) ceVQ0 ceVW0 ceVW2 ceVI
  let c12 := mkCfg34 (AtomProcState.poisedScan ceNsE 1 r0)
    (AtomProcState.poisedScan ceNsQ 2 r2)
    (AtomProcState.poisedScan ceNsE 1 r0) ceVP0 ceVW0 ceVW2 ceVI
  let c13 := mkCfg34 (AtomProcState.poisedScan ceNsE 1 r0)
    (AtomProcState.poisedScan ceNsQ 2 r2)
    (AtomProcState.poisedWrite ceNsQW2 3 r0 true) ceVP0 ceVW0 ceVW2 ceVI
  have hstep : forall (C1 C2 : AtomConfig 3 4) (st : PubStep 3 4) (rest : List (PubStep 3 4)),
      pubAtomStep (by decide : 0 < 4) C1 st = C2 ->
      pubAtomExec (by decide : 0 < 4) C1 (st :: rest) =
        pubAtomExec (by decide : 0 < 4) C2 rest := by
    intro C1 C2 st rest h; dsimp only [pubAtomExec]; rw [h]
  rw [atomInitCfg34_eq]; unfold livelockPrefix
  rw [hstep ceInitCfg c1 _ _ (pubAtomStep34_eq _ (by decide) (by decide))]
  rw [hstep c1 c2 _ _ (pubAtomStep34_eq _ (by decide) (by decide))]
  rw [hstep c2 c3 _ _ (pubAtomStep34_eq _ (by decide) (by decide))]
  rw [hstep c3 c4 _ _ (pubAtomStep34_eq _ (by decide) (by decide))]
  rw [hstep c4 c5 _ _ (pubAtomStep34_eq _ (by decide) (by decide))]
  rw [hstep c5 c6 _ _ (pubAtomStep34_eq _ (by decide) (by decide))]
  rw [hstep c6 c7 _ _ (pubAtomStep34_eq _ (by decide) (by decide))]
  rw [hstep c7 c8 _ _ (pubAtomStep34_eq _ (by decide) (by decide))]
  rw [hstep c8 c9 _ _ (pubAtomStep34_eq _ (by decide) (by decide))]
  rw [hstep c9 c10 _ _ (pubAtomStep34_eq _ (by decide) (by decide))]
  rw [hstep c10 c11 _ _ (pubAtomStep34_eq _ (by decide) (by decide))]
  rw [hstep c11 c12 _ _ (pubAtomStep34_eq _ (by decide) (by decide))]
  rw [hstep c12 c13 _ _ (pubAtomStep34_eq _ (by decide) (by decide))]
  rw [hstep c13 ceCloop _ _ (pubAtomStep34_eq _ (by decide) (by decide))]
  rfl

/-- Executing `livelockCycle` from `ceCloop` returns to the exact configuration `ceCloop` after
stepping through non-`done` intermediate configurations. -/
theorem livelockCycle_periodic :
    let hb4 : 0 < 4 := by decide
    let p : Fin 3 := Fin.mk 2 (by decide)
    pubAtomExec hb4 ceCloop livelockCycle = ceCloop /\
    forall r : Nat, r < 4 ->
      forall ret : Nat, Not ((pubAtomExec hb4 ceCloop (livelockCycle.take r)).proc p = AtomProcState.done ret) := by
  let r0 : Fin 4 := Fin.mk 0 (by decide)
  let r2 : Fin 4 := Fin.mk 2 (by decide)
  let p : Fin 3 := Fin.mk 2 (by decide)
  let m1 := mkCfg34 (AtomProcState.poisedScan ceNsE 1 r0) (AtomProcState.poisedScan ceNsQ 2 r2)
    (AtomProcState.poisedWrite ceNsQW1 2 r0 true) ceVP3 ceVW0 ceVW2 ceVI
  let m2 := mkCfg34 (AtomProcState.poisedScan ceNsE 1 r0) (AtomProcState.poisedScan ceNsQ 2 r2)
    (AtomProcState.poisedScan ceNsQW1 2 r0) ceVP2 ceVW0 ceVW2 ceVI
  let m3 := mkCfg34 (AtomProcState.poisedScan ceNsE 1 r0) (AtomProcState.poisedScan ceNsQ 2 r2)
    (AtomProcState.poisedWrite ceNsQW2 3 r0 true) ceVP2 ceVW0 ceVW2 ceVI
  have hstep : forall (C1 C2 : AtomConfig 3 4) (st : PubStep 3 4) (rest : List (PubStep 3 4)),
      pubAtomStep (by decide : 0 < 4) C1 st = C2 ->
      pubAtomExec (by decide : 0 < 4) C1 (st :: rest) =
        pubAtomExec (by decide : 0 < 4) C2 rest := by
    intro C1 C2 st rest h; dsimp only [pubAtomExec]; rw [h]
  have hs1 : pubAtomStep (by decide : 0 < 4) ceCloop (PubStep.mk p true none) = m1 :=
    pubAtomStep34_eq _ (by decide) (by decide)
  have hs2 : pubAtomStep (by decide : 0 < 4) m1 (PubStep.mk p false none) = m2 :=
    pubAtomStep34_eq _ (by decide) (by decide)
  have hs3 : pubAtomStep (by decide : 0 < 4) m2 (PubStep.mk p false none) = m3 :=
    pubAtomStep34_eq _ (by decide) (by decide)
  have hs4 : pubAtomStep (by decide : 0 < 4) m3 (PubStep.mk p false none) = ceCloop :=
    pubAtomStep34_eq _ (by decide) (by decide)
  refine And.intro ?_ ?_
  . unfold livelockCycle
    rw [hstep ceCloop m1 _ _ hs1, hstep m1 m2 _ _ hs2, hstep m2 m3 _ _ hs3,
      hstep m3 ceCloop _ _ hs4]
    rfl
  . intro r hr ret hdone
    match r with
    | 0 => simp [livelockCycle, pubAtomExec, ceCloop, mkCfg34] at hdone
    | 1 =>
      unfold livelockCycle at hdone; dsimp only [List.take] at hdone
      rw [hstep ceCloop m1 _ _ hs1] at hdone; cases hdone
    | 2 =>
      unfold livelockCycle at hdone; dsimp only [List.take] at hdone
      rw [hstep ceCloop m1 _ _ hs1, hstep m1 m2 _ _ hs2] at hdone; cases hdone
    | 3 =>
      unfold livelockCycle at hdone; dsimp only [List.take] at hdone
      rw [hstep ceCloop m1 _ _ hs1, hstep m1 m2 _ _ hs2, hstep m2 m3 _ _ hs3] at hdone
      cases hdone
    | r' + 4 => omega

/-- Erratum witness (a): published non-deterministic Algorithm 5 Line 19 admits an infinite solo
livelock from a reachable configuration (`b = 4`, `n = 3`):
- In the reachable configuration `Cloop`, `R[1] = (empty, w, 1)` (1-based `R[2]`) and
  `R[2] = ({(q, 1)}, w, 2)` (1-based `R[3]`).
- Every 4-step `p`-only cycle `livelockCycle` returns to the exact configuration `Cloop`,
  rewriting `R[0]` (1-based `R[1]`) twice per cycle while `p` never terminates at any step `k`. -/
theorem erratum_alg5_line19_livelock_ce :
    let hb4 : 0 < 4 := by decide
    let q : Fin 3 := Fin.mk 0 (by decide)
    let w : Fin 3 := Fin.mk 1 (by decide)
    let p : Fin 3 := Fin.mk 2 (by decide)
    let Cloop := pubAtomExec hb4 (atomInitCfg 3 4) livelockPrefix
    Cloop.reg (Fin.mk 1 (by decide)) = RegVal.mk NamingSet.empty (some w) 1 /\
    Cloop.reg (Fin.mk 2 (by decide)) =
      RegVal.mk (NamingSet.mk (updateFn (fun _ => none) q (some 1))) (some w) 2 /\
    pubAtomExec hb4 Cloop livelockCycle = Cloop /\
    forall k : Nat,
      let sched := (repeatList livelockCycle (k + 1)).take k
      (forall st, Membership.mem sched st -> st.proc = p) /\
      sched.length = k /\
      forall ret : Nat, Not ((pubAtomExec hb4 Cloop sched).proc p = AtomProcState.done ret) := by
  intro hb4 q w p Cloop
  have hcl : Cloop = ceCloop := livelockPrefix_reaches_ceCloop
  have hcyc := livelockCycle_periodic
  have hR1 : ceCloop.reg (Fin.mk 1 (by decide)) = RegVal.mk NamingSet.empty (some w) 1 := by decide
  have hR2 : ceCloop.reg (Fin.mk 2 (by decide)) =
      RegVal.mk (NamingSet.mk (updateFn (fun _ => none) q (some 1))) (some w) 2 := by decide
  have hrep_per : forall m : Nat, pubAtomExec hb4 ceCloop (repeatList livelockCycle m) = ceCloop := by
    intro m
    induction m with
    | zero => rfl
    | succ m' ih => rw [repeatList, pubAtomExec_append, hcyc.1, ih]
  have hrep_len : forall m : Nat, (repeatList livelockCycle m).length = 4 * m := by
    intro m
    induction m with
    | zero => rfl
    | succ m' ih =>
      simp only [repeatList, List.length_append, ih]
      have hl : livelockCycle.length = 4 := rfl
      omega
  have hrep_only : forall m st, Membership.mem (repeatList livelockCycle m) st -> st.proc = p := by
    intro m
    induction m with
    | zero => intro _ h; cases h
    | succ m' ih =>
      intro st hst
      cases List.mem_append.mp hst with
      | inl h1 =>
        simp only [livelockCycle, List.mem_cons, List.not_mem_nil, or_false] at h1
        cases h1 with
        | inl e => rw [e]
        | inr h2 =>
          cases h2 with
          | inl e => rw [e]
          | inr h3 =>
            cases h3 with
            | inl e => rw [e]
            | inr e => rw [e]
      | inr h2 => exact ih st h2
  have htake_mod : forall k m : Nat, k <= 4 * m ->
      (repeatList livelockCycle m).take k =
        repeatList livelockCycle (k / 4) ++ livelockCycle.take (k % 4) := by
    intro k
    have hgen : forall q' r' m : Nat, r' < 4 -> 4 * q' + r' <= 4 * m ->
        (repeatList livelockCycle m).take (4 * q' + r') =
          repeatList livelockCycle q' ++ livelockCycle.take r' := by
      intro q'
      induction q' with
      | zero =>
        intro r' m hr hle
        cases m with
        | zero =>
          have hr0 : r' = 0 := by omega
          subst hr0; rfl
        | succ m' =>
          simp only [Nat.mul_zero, Nat.zero_add, repeatList, List.nil_append]
          rw [List.take_append_of_le_length (by have hl : livelockCycle.length = 4 := rfl; omega)]
      | succ q'' ih =>
        intro r' m hr hle
        cases m with
        | zero => omega
        | succ m' =>
          have h4 : 4 * (q'' + 1) + r' = livelockCycle.length + (4 * q'' + r') := by
            have hl : livelockCycle.length = 4 := rfl; omega
          simp only [repeatList]
          rw [h4, List.take_append, List.take_of_length_le (Nat.le_add_right _ _),
            Nat.add_sub_cancel_left, List.append_assoc]
          exact congrArg (fun xs => livelockCycle ++ xs) (ih r' m' hr (by omega))
    intro m hle
    have hdiv : 4 * (k / 4) + k % 4 = k := Nat.div_add_mod k 4
    have hres := hgen (k / 4) (k % 4) m (Nat.mod_lt k (by decide)) (by omega)
    rw [hdiv] at hres; exact hres
  suffices h : forall C : AtomConfig 3 4, C = ceCloop ->
      C.reg (Fin.mk 1 (by decide)) = RegVal.mk NamingSet.empty (some w) 1 /\
      C.reg (Fin.mk 2 (by decide)) =
        RegVal.mk (NamingSet.mk (updateFn (fun _ => none) q (some 1))) (some w) 2 /\
      pubAtomExec hb4 C livelockCycle = C /\
      forall k : Nat,
        let sched := (repeatList livelockCycle (k + 1)).take k
        (forall st, Membership.mem sched st -> st.proc = p) /\
        sched.length = k /\
        forall ret : Nat, Not ((pubAtomExec hb4 C sched).proc p = AtomProcState.done ret) by
    exact h Cloop hcl
  intro C hC; subst hC
  refine And.intro hR1 (And.intro hR2 (And.intro hcyc.1 (fun k => ?_)))
  refine And.intro (fun st hst => hrep_only (k + 1) st (List.mem_of_mem_take hst))
    (And.intro (by rw [List.length_take, hrep_len]; omega) ?_)
  rw [htake_mod k (k + 1) (by omega), pubAtomExec_append, hrep_per]
  exact hcyc.2 (k % 4) (Nat.mod_lt k (by decide))

/-- 10-step reachable prefix for the `b = 4` Theorem 6.7 `7 > 4` solo-write counterexample under
deterministic maximum-index tie-breaking (`q = 0`, `w = 1`, `p = 2`). -/
def sevenWritePrefix : List (Fin 3) :=
  let q : Fin 3 := Fin.mk 0 (by decide)
  let w : Fin 3 := Fin.mk 1 (by decide)
  [w, w, w, w, w, w, q, q, w, w]

/-- Reachable configuration after `sevenWritePrefix` before `p` begins its 7-write solo run. -/
def ceSevenPre : AtomConfig 3 4 :=
  mkCfg34
    (AtomProcState.poisedScan ceNsE 1 (Fin.mk 0 (by decide)))
    (AtomProcState.poisedScan ceNsQ 2 (Fin.mk 3 (by decide)))
    AtomProcState.idle
    ceVQ0 ceVI ceVW0 ceVW2

/-- Evaluating `sevenWritePrefix` from `atomInitCfg 3 4` reaches `ceSevenPre`. -/
theorem sevenWritePrefix_reaches :
    atomExec (by decide : 0 < 4) (atomInitCfg 3 4) sevenWritePrefix = ceSevenPre := by
  let r0 : Fin 4 := Fin.mk 0 (by decide)
  let r2 : Fin 4 := Fin.mk 2 (by decide)
  let r3 : Fin 4 := Fin.mk 3 (by decide)
  let c1 := mkCfg34 AtomProcState.idle
    (AtomProcState.poisedWrite ceNsE 1 r0 false) AtomProcState.idle ceVI ceVI ceVI ceVI
  let c2 := mkCfg34 AtomProcState.idle
    (AtomProcState.poisedScan ceNsE 1 r0) AtomProcState.idle ceVW0 ceVI ceVI ceVI
  let c3 := mkCfg34 AtomProcState.idle
    (AtomProcState.poisedWrite ceNsE 1 r3 true) AtomProcState.idle ceVW0 ceVI ceVI ceVI
  let c4 := mkCfg34 AtomProcState.idle
    (AtomProcState.poisedScan ceNsE 1 r3) AtomProcState.idle ceVW0 ceVI ceVI ceVW0
  let c5 := mkCfg34 AtomProcState.idle
    (AtomProcState.poisedWrite ceNsE 1 r2 true) AtomProcState.idle ceVW0 ceVI ceVI ceVW0
  let c6 := mkCfg34 AtomProcState.idle
    (AtomProcState.poisedScan ceNsE 1 r2) AtomProcState.idle ceVW0 ceVI ceVW0 ceVW0
  let c7 := mkCfg34 (AtomProcState.poisedWrite ceNsE 1 r0 false)
    (AtomProcState.poisedScan ceNsE 1 r2) AtomProcState.idle ceVW0 ceVI ceVW0 ceVW0
  let c8 := mkCfg34 (AtomProcState.poisedScan ceNsE 1 r0)
    (AtomProcState.poisedScan ceNsE 1 r2) AtomProcState.idle ceVQ0 ceVI ceVW0 ceVW0
  let c9 := mkCfg34 (AtomProcState.poisedScan ceNsE 1 r0)
    (AtomProcState.poisedWrite ceNsQ 2 r3 true) AtomProcState.idle ceVQ0 ceVI ceVW0 ceVW0
  have hstep : forall (C1 C2 : AtomConfig 3 4) (q : Fin 3) (rest : List (Fin 3)),
      atomStep (by decide : 0 < 4) C1 q = C2 ->
      atomExec (by decide : 0 < 4) C1 (q :: rest) =
        atomExec (by decide : 0 < 4) C2 rest := by
    intro C1 C2 q rest h; dsimp only [atomExec]; rw [h]
  rw [atomInitCfg34_eq]; unfold sevenWritePrefix
  rw [hstep ceInitCfg c1 _ _ (atomStep34_eq _ (by decide) (by decide))]
  rw [hstep c1 c2 _ _ (atomStep34_eq _ (by decide) (by decide))]
  rw [hstep c2 c3 _ _ (atomStep34_eq _ (by decide) (by decide))]
  rw [hstep c3 c4 _ _ (atomStep34_eq _ (by decide) (by decide))]
  rw [hstep c4 c5 _ _ (atomStep34_eq _ (by decide) (by decide))]
  rw [hstep c5 c6 _ _ (atomStep34_eq _ (by decide) (by decide))]
  rw [hstep c6 c7 _ _ (atomStep34_eq _ (by decide) (by decide))]
  rw [hstep c7 c8 _ _ (atomStep34_eq _ (by decide) (by decide))]
  rw [hstep c8 c9 _ _ (atomStep34_eq _ (by decide) (by decide))]
  rw [hstep c9 ceSevenPre _ _ (atomStep34_eq _ (by decide) (by decide))]
  rfl

/-- Step-by-step flat configurations `ceSevenStep k` (`k = 0..15`) along `p = 2`'s 7-write solo
run starting from `ceSevenPre`. -/
def ceSevenStep : Nat -> AtomConfig 3 4
  | 0 => ceSevenPre
  | 1 =>
    let pq := AtomProcState.poisedScan ceNsE 1 (Fin.mk 0 (by decide))
    let pw := AtomProcState.poisedScan ceNsQ 2 (Fin.mk 3 (by decide))
    mkCfg34 pq pw (AtomProcState.poisedWrite ceNsE 1 (Fin.mk 0 (by decide)) false)
      ceVQ0 ceVI ceVW0 ceVW2
  | 2 =>
    let pq := AtomProcState.poisedScan ceNsE 1 (Fin.mk 0 (by decide))
    let pw := AtomProcState.poisedScan ceNsQ 2 (Fin.mk 3 (by decide))
    mkCfg34 pq pw (AtomProcState.poisedScan ceNsE 1 (Fin.mk 0 (by decide)))
      ceVP0 ceVI ceVW0 ceVW2
  | 3 =>
    let pq := AtomProcState.poisedScan ceNsE 1 (Fin.mk 0 (by decide))
    let pw := AtomProcState.poisedScan ceNsQ 2 (Fin.mk 3 (by decide))
    mkCfg34 pq pw (AtomProcState.poisedWrite ceNsQW2 3 (Fin.mk 0 (by decide)) true)
      ceVP0 ceVI ceVW0 ceVW2
  | 4 =>
    let pq := AtomProcState.poisedScan ceNsE 1 (Fin.mk 0 (by decide))
    let pw := AtomProcState.poisedScan ceNsQ 2 (Fin.mk 3 (by decide))
    mkCfg34 pq pw (AtomProcState.poisedScan ceNsQW2 3 (Fin.mk 0 (by decide)))
      ceVP3 ceVI ceVW0 ceVW2
  | 5 =>
    let pq := AtomProcState.poisedScan ceNsE 1 (Fin.mk 0 (by decide))
    let pw := AtomProcState.poisedScan ceNsQ 2 (Fin.mk 3 (by decide))
    mkCfg34 pq pw (AtomProcState.poisedWrite ceNsQW2 3 (Fin.mk 3 (by decide)) true)
      ceVP3 ceVI ceVW0 ceVW2
  | 6 =>
    let pq := AtomProcState.poisedScan ceNsE 1 (Fin.mk 0 (by decide))
    let pw := AtomProcState.poisedScan ceNsQ 2 (Fin.mk 3 (by decide))
    mkCfg34 pq pw (AtomProcState.poisedScan ceNsQW2 3 (Fin.mk 3 (by decide)))
      ceVP3 ceVI ceVW0 ceVP3
  | 7 =>
    let pq := AtomProcState.poisedScan ceNsE 1 (Fin.mk 0 (by decide))
    let pw := AtomProcState.poisedScan ceNsQ 2 (Fin.mk 3 (by decide))
    mkCfg34 pq pw (AtomProcState.poisedWrite ceNsQW1 2 (Fin.mk 3 (by decide)) true)
      ceVP3 ceVI ceVW0 ceVP3
  | 8 =>
    let pq := AtomProcState.poisedScan ceNsE 1 (Fin.mk 0 (by decide))
    let pw := AtomProcState.poisedScan ceNsQ 2 (Fin.mk 3 (by decide))
    mkCfg34 pq pw (AtomProcState.poisedScan ceNsQW1 2 (Fin.mk 3 (by decide)))
      ceVP3 ceVI ceVW0 ceVP2
  | 9 =>
    let pq := AtomProcState.poisedScan ceNsE 1 (Fin.mk 0 (by decide))
    let pw := AtomProcState.poisedScan ceNsQ 2 (Fin.mk 3 (by decide))
    mkCfg34 pq pw (AtomProcState.poisedWrite ceNsQW1 2 (Fin.mk 0 (by decide)) true)
      ceVP3 ceVI ceVW0 ceVP2
  | 10 =>
    let pq := AtomProcState.poisedScan ceNsE 1 (Fin.mk 0 (by decide))
    let pw := AtomProcState.poisedScan ceNsQ 2 (Fin.mk 3 (by decide))
    mkCfg34 pq pw (AtomProcState.poisedScan ceNsQW1 2 (Fin.mk 0 (by decide)))
      ceVP2 ceVI ceVW0 ceVP2
  | 11 =>
    let pq := AtomProcState.poisedScan ceNsE 1 (Fin.mk 0 (by decide))
    let pw := AtomProcState.poisedScan ceNsQ 2 (Fin.mk 3 (by decide))
    mkCfg34 pq pw (AtomProcState.poisedWrite ceNsQW1 2 (Fin.mk 2 (by decide)) true)
      ceVP2 ceVI ceVW0 ceVP2
  | 12 =>
    let pq := AtomProcState.poisedScan ceNsE 1 (Fin.mk 0 (by decide))
    let pw := AtomProcState.poisedScan ceNsQ 2 (Fin.mk 3 (by decide))
    mkCfg34 pq pw (AtomProcState.poisedScan ceNsQW1 2 (Fin.mk 2 (by decide)))
      ceVP2 ceVI ceVP2 ceVP2
  | 13 =>
    let pq := AtomProcState.poisedScan ceNsE 1 (Fin.mk 0 (by decide))
    let pw := AtomProcState.poisedScan ceNsQ 2 (Fin.mk 3 (by decide))
    mkCfg34 pq pw (AtomProcState.poisedWrite ceNsQW1 2 (Fin.mk 1 (by decide)) true)
      ceVP2 ceVI ceVP2 ceVP2
  | 14 =>
    let pq := AtomProcState.poisedScan ceNsE 1 (Fin.mk 0 (by decide))
    let pw := AtomProcState.poisedScan ceNsQ 2 (Fin.mk 3 (by decide))
    mkCfg34 pq pw (AtomProcState.poisedScan ceNsQW1 2 (Fin.mk 1 (by decide)))
      ceVP2 ceVP2 ceVP2 ceVP2
  | _ =>
    let pq := AtomProcState.poisedScan ceNsE 1 (Fin.mk 0 (by decide))
    let pw := AtomProcState.poisedScan ceNsQ 2 (Fin.mk 3 (by decide))
    mkCfg34 pq pw (AtomProcState.done 2) ceVP2 ceVP2 ceVP2 ceVP2

/-- Single-step verification of `ceSevenStep` for steps `0 <= k < 8`. -/
theorem ceSevenStep_succ_lo (k : Nat) (hk : k < 8) :
    atomStep (by decide : 0 < 4) (ceSevenStep k) (Fin.mk 2 (by decide)) = ceSevenStep (k + 1) := by
  match k with
  | 0 => exact atomStep34_eq _ (by decide) (by decide)
  | 1 => exact atomStep34_eq _ (by decide) (by decide)
  | 2 => exact atomStep34_eq _ (by decide) (by decide)
  | 3 => exact atomStep34_eq _ (by decide) (by decide)
  | 4 => exact atomStep34_eq _ (by decide) (by decide)
  | 5 => exact atomStep34_eq _ (by decide) (by decide)
  | 6 => exact atomStep34_eq _ (by decide) (by decide)
  | 7 => exact atomStep34_eq _ (by decide) (by decide)
  | _ + 8 => omega

/-- Single-step verification of `ceSevenStep` for steps `8 <= k < 15`. -/
theorem ceSevenStep_succ_hi (k : Nat) (hlo : 8 <= k) (hhi : k < 15) :
    atomStep (by decide : 0 < 4) (ceSevenStep k) (Fin.mk 2 (by decide)) = ceSevenStep (k + 1) := by
  match k with
  | 8 => exact atomStep34_eq _ (by decide) (by decide)
  | 9 => exact atomStep34_eq _ (by decide) (by decide)
  | 10 => exact atomStep34_eq _ (by decide) (by decide)
  | 11 => exact atomStep34_eq _ (by decide) (by decide)
  | 12 => exact atomStep34_eq _ (by decide) (by decide)
  | 13 => exact atomStep34_eq _ (by decide) (by decide)
  | 14 => exact atomStep34_eq _ (by decide) (by decide)
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 15 => omega

/-- Evaluating `k <= 15` solo steps of `p = 2` from `ceSevenPre` reaches `ceSevenStep k`. -/
theorem ceSevenStep_exec (k : Nat) (hk : k <= 15) :
    atomExec (by decide : 0 < 4) ceSevenPre (List.replicate k (Fin.mk 2 (by decide))) =
      ceSevenStep k := by
  induction k with
  | zero => rfl
  | succ m ih =>
    have hrep : List.replicate (m + 1) (Fin.mk 2 (by decide) : Fin 3) =
        List.replicate m (Fin.mk 2 (by decide)) ++ [Fin.mk 2 (by decide)] := by
      rw [<- List.replicate_succ', List.replicate_succ]
    rw [hrep, atomExec_append, ih (by omega)]
    dsimp only [atomExec]
    by_cases h8 : m < 8
    . exact ceSevenStep_succ_lo m h8
    . exact ceSevenStep_succ_hi m (by omega) (by omega)

/-- Erratum witness (b): under deterministic maximum-index tie-breaking with `b = 4` registers,
from the reachable configuration reached after `sevenWritePrefix`, process `p = 2` running solo
performs `7 > 4 = b` writes before terminating (it is still not `done` after 6 writes / 13 solo
steps, and terminates on its 7th write / 15th solo step returning `2`), refuting the `<= b`
solo-write claim in the paper's proof of Theorem 6.7. -/
theorem erratum_thm6_7_seven_writes_ce :
    let hb4 : 0 < 4 := by decide
    let p : Fin 3 := Fin.mk 2 (by decide)
    let Cpre := atomExec hb4 (atomInitCfg 3 4) sevenWritePrefix
    let fullTrace := sevenWritePrefix ++ List.replicate 15 p
    (forall s : Nat, s <= 13 ->
      forall ret : Nat,
        Not ((atomExec hb4 Cpre (List.replicate s p)).proc p = AtomProcState.done ret)) /\
    (atomExec hb4 Cpre (List.replicate 15 p)).proc p = AtomProcState.done 2 /\
    atomWriteCount hb4 fullTrace fullTrace.length -
      atomWriteCount hb4 fullTrace sevenWritePrefix.length = 7 /\
    4 < 7 := by
  intro hb4 p Cpre fullTrace
  have hCpre : Cpre = ceSevenPre := sevenWritePrefix_reaches
  have hcfg_at : forall k : Nat, k <= 15 ->
      atomCfgAt hb4 fullTrace (10 + k) = ceSevenStep k := by
    intro k hk
    unfold atomCfgAt fullTrace
    have hl : sevenWritePrefix.length = 10 := rfl
    rw [List.take_append, hl]
    have h10 : 10 + k - 10 = k := by omega
    rw [List.take_of_length_le (by omega), h10, List.take_replicate, Nat.min_eq_left hk]
    rw [atomExec_append, sevenWritePrefix_reaches]
    exact ceSevenStep_exec k hk
  have hnot_early : forall s : Nat, s <= 13 ->
      forall ret : Nat,
        Not ((atomExec hb4 ceSevenPre (List.replicate s p)).proc p = AtomProcState.done ret) := by
    intro s hs ret hdone
    rw [ceSevenStep_exec s (by omega)] at hdone
    match s with
    | 0 => cases hdone
    | 1 => cases hdone
    | 2 => cases hdone
    | 3 => cases hdone
    | 4 => cases hdone
    | 5 => cases hdone
    | 6 => cases hdone
    | 7 => cases hdone
    | 8 => cases hdone
    | 9 => cases hdone
    | 10 => cases hdone
    | 11 => cases hdone
    | 12 => cases hdone
    | 13 => cases hdone
    | _ + 14 => omega
  have hdone15 : (atomExec hb4 ceSevenPre (List.replicate 15 p)).proc p = AtomProcState.done 2 := by
    rw [ceSevenStep_exec 15 (Nat.le_refl 15)]; rfl
  have hget_p : forall k : Nat, (hk : k < 15) ->
      fullTrace[10 + k]'(by simp [fullTrace, sevenWritePrefix]; omega) = p := by
    intro k hk
    have hl : sevenWritePrefix.length = 10 := rfl
    simp only [fullTrace]
    rw [List.getElem_append_right (by omega)]
    simp only [hl, Nat.add_sub_cancel_left, List.getElem_replicate]
  have hwb : forall k : Nat, k < 15 ->
      isAtomWriteBool hb4 fullTrace (10 + k) =
        match (ceSevenStep k).proc p with
        | AtomProcState.poisedWrite _ _ _ _ => true
        | _ => false := by
    intro k hk
    have hlt : 10 + k < fullTrace.length := by simp [fullTrace, sevenWritePrefix]; omega
    unfold isAtomWriteBool
    simp only [hlt, dite_true, hget_p k hk, hcfg_at k (Nat.le_of_lt hk)]
    cases (ceSevenStep k).proc p <;> rfl
  let isW (k : Nat) : Nat :=
    if (match (ceSevenStep k).proc p with
        | AtomProcState.poisedWrite _ _ _ _ => true
        | _ => false) then 1 else 0
  have hwc_step : forall k : Nat, k < 15 ->
      atomWriteCount hb4 fullTrace (10 + (k + 1)) =
        atomWriteCount hb4 fullTrace (10 + k) + isW k := by
    intro k hk
    have heq : 10 + (k + 1) = (10 + k) + 1 := by omega
    rw [heq, atomWriteCount, hwb k hk]
  have hwrites7 : atomWriteCount hb4 fullTrace fullTrace.length -
      atomWriteCount hb4 fullTrace sevenWritePrefix.length = 7 := by
    have hlen1 : fullTrace.length = 25 := rfl
    have hlen0 : sevenWritePrefix.length = 10 := rfl
    rw [hlen1, hlen0]
    have w0 : atomWriteCount hb4 fullTrace 11 = atomWriteCount hb4 fullTrace 10 + 0 :=
      hwc_step 0 (by decide)
    have w1 : atomWriteCount hb4 fullTrace 12 = atomWriteCount hb4 fullTrace 11 + 1 :=
      hwc_step 1 (by decide)
    have w2 : atomWriteCount hb4 fullTrace 13 = atomWriteCount hb4 fullTrace 12 + 0 :=
      hwc_step 2 (by decide)
    have w3 : atomWriteCount hb4 fullTrace 14 = atomWriteCount hb4 fullTrace 13 + 1 :=
      hwc_step 3 (by decide)
    have w4 : atomWriteCount hb4 fullTrace 15 = atomWriteCount hb4 fullTrace 14 + 0 :=
      hwc_step 4 (by decide)
    have w5 : atomWriteCount hb4 fullTrace 16 = atomWriteCount hb4 fullTrace 15 + 1 :=
      hwc_step 5 (by decide)
    have w6 : atomWriteCount hb4 fullTrace 17 = atomWriteCount hb4 fullTrace 16 + 0 :=
      hwc_step 6 (by decide)
    have w7 : atomWriteCount hb4 fullTrace 18 = atomWriteCount hb4 fullTrace 17 + 1 :=
      hwc_step 7 (by decide)
    have w8 : atomWriteCount hb4 fullTrace 19 = atomWriteCount hb4 fullTrace 18 + 0 :=
      hwc_step 8 (by decide)
    have w9 : atomWriteCount hb4 fullTrace 20 = atomWriteCount hb4 fullTrace 19 + 1 :=
      hwc_step 9 (by decide)
    have w10 : atomWriteCount hb4 fullTrace 21 = atomWriteCount hb4 fullTrace 20 + 0 :=
      hwc_step 10 (by decide)
    have w11 : atomWriteCount hb4 fullTrace 22 = atomWriteCount hb4 fullTrace 21 + 1 :=
      hwc_step 11 (by decide)
    have w12 : atomWriteCount hb4 fullTrace 23 = atomWriteCount hb4 fullTrace 22 + 0 :=
      hwc_step 12 (by decide)
    have w13 : atomWriteCount hb4 fullTrace 24 = atomWriteCount hb4 fullTrace 23 + 1 :=
      hwc_step 13 (by decide)
    have w14 : atomWriteCount hb4 fullTrace 25 = atomWriteCount hb4 fullTrace 24 + 0 :=
      hwc_step 14 (by decide)
    omega
  suffices h : forall C : AtomConfig 3 4, C = ceSevenPre ->
      (forall s : Nat, s <= 13 ->
        forall ret : Nat,
          Not ((atomExec hb4 C (List.replicate s p)).proc p = AtomProcState.done ret)) /\
      (atomExec hb4 C (List.replicate 15 p)).proc p = AtomProcState.done 2 /\
      atomWriteCount hb4 fullTrace fullTrace.length -
        atomWriteCount hb4 fullTrace sevenWritePrefix.length = 7 /\
      4 < 7 by
    exact h Cpre hCpre
  intro C hC; subst hC
  exact And.intro hnot_early (And.intro hdone15 (And.intro hwrites7 (by decide)))

end PNP.HelmiHW16ObsFreeUpperCore
