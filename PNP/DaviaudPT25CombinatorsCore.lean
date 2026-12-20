/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.DaviaudPT25MProgCore

/-!
# `PSPACE` Boolean Closures and Verified Reusable Multi-Tape Combinators

This module builds on `PNP.DaviaudPT25MProgCore` to provide:
1. **Deterministic TM Simulation and `PSPACE` Intersection / Union (Section 1):**
   - `simDetTMProg`, `inPSPACE_inter`, and `inPSPACE_union`.
2. **Tape Clearing, Bounded Copy, Equality, and Multidimensional Seeking (Section 2):**
   - `boolSym`, `clearTape`, `clearBounded`, `copyBounded`, `eqTape`, `eqBounded`, `seek1D`,
     `seek2D`, and `seek3D`.
3. **Base-`B` and Binary Counters (Section 3):**
   - `IsBaseNumFrom`, `IsBaseNum`, `baseValFrom`, `baseVal`, `writeBaseZero`, `incBase`,
     `incBinary`, `decBase`, `decBinary`, `isZeroBase`, and `isZeroBinary`.
4. **Bounded Nondeterministic Loops and Polynomial Space Computation (Section 4):**
   - `nondetRepeatBounded`, `repeatProg`, `appendUnaryConst`, `appendUnaryCopy`, `mulUnaryStep`,
     and `computePolyUnary`.
-/

set_option autoImplicit false

namespace PNP.DaviaudPT25

private theorem dite_left {alpha : Type} {p : Prop} [h : Decidable p]
    {a : p -> alpha} {b : Not p -> alpha} (hp : p) :
    (if h' : p then a h' else b h') = a hp := by
  cases h with | isTrue _ => rfl | isFalse hnp => exact absurd hp hnp

private theorem dite_right {alpha : Type} {p : Prop} [h : Decidable p]
    {a : p -> alpha} {b : Not p -> alpha} (hnp : Not p) :
    (if h' : p then a h' else b h') = b hnp := by
  cases h with | isTrue hp => exact absurd hp hnp | isFalse _ => rfl

/-! ## Section 1: Deterministic TM Simulation in `MProg` and `PSPACE` Intersection / Union -/

private theorem detTM_run_tape_ge {M : DetTM} {S t : Nat} {x : List Bool}
    (hx : x.length <= S) (hRun : M.RunsInSpace S x t) :
    forall j, j <= t -> forall i, S <= i -> ((M.run j (initCfg M.hAlpha M.start x)).tape i).val = 0 := by
  intro j; induction j with
  | zero => intro _ i hi; exact initTape_of_ge M.hAlpha x i (Nat.le_trans hx hi)
  | succ j ih =>
    intro hj i hi; rw [M.run_add j 1 _]; dsimp only [DetTM.run]
    let cfg := M.run j (initCfg M.hAlpha M.start x)
    by_cases hh : cfg.state = M.accept \/ cfg.state = M.reject
    . rw [M.step_of_halted cfg hh]; exact ih (Nat.le_of_succ_le hj) i hi
    . rw [M.step_of_not_halted cfg (fun h => hh (Or.inl h)) (fun h => hh (Or.inr h))]
      have hhd : cfg.head < S := hRun j (Nat.le_of_succ_le hj)
      dsimp only []; rw [writeTape_ne _ _ (by omega)]; exact ih (Nat.le_of_succ_le hj) i hi

/-- `MProg` subroutine simulating a single-tape `DetTM` `M` on tape `tTape` using state cell `tState`. -/
def simDetTMProg {k alpha : Nat} (tTape tState : Fin k) (M : DetTM)
    (hLeA : M.alphaSize <= alpha) (hLeQ : M.numStates <= alpha) : MProg k alpha :=
  .seq (.write tState (Fin.mk M.start.val (Nat.lt_of_lt_of_le M.start.isLt hLeQ)))
    (.whileSym tState (fun q => decide (Not (q.val = M.accept.val) /\ Not (q.val = M.reject.val)))
      (.branchSym tState (fun q =>
        if hq : q.val < M.numStates then
          .branchSym tTape (fun a =>
            let a' : Fin M.alphaSize :=
              if ha : a.val < M.alphaSize then Fin.mk a.val ha else Fin.mk 0 (by have := M.hAlpha; omega)
            let tr := M.delta (Fin.mk q.val hq) a'
            .seq (.modify tTape (fun _ => Fin.mk tr.writeSym.val (Nat.lt_of_lt_of_le tr.writeSym.isLt hLeA))
                   (fun _ => tr.move))
                 (.write tState (Fin.mk tr.nextState.val (Nat.lt_of_lt_of_le tr.nextState.isLt hLeQ))))
        else .skip)))

/-- `simDetTMProg` is deterministic. -/
theorem simDetTMProg_isDet {k alpha : Nat} (tTape tState : Fin k) (M : DetTM)
    (hLeA : M.alphaSize <= alpha) (hLeQ : M.numStates <= alpha) :
    (simDetTMProg tTape tState M hLeA hLeQ).isDet = true := by
  dsimp only [simDetTMProg, MProg.isDet, MProg.write]; rw [Bool.true_and, List.all_eq_true]
  intro q _; by_cases hq : q.val < M.numStates
  . rw [dite_left hq]; dsimp only [MProg.isDet]; rw [List.all_eq_true]; intro _ _; rfl
  . rw [dite_right hq]; rfl

/-- Big-step correctness of `simDetTMProg`: runs `M` to its halting configuration in exact space `S`. -/
theorem simDetTMProg_eval {k alpha S tEnd : Nat} {tTape tState : Fin k} (M : DetTM)
    (hLeA : M.alphaSize <= alpha) (hLeQ : M.numStates <= alpha)
    (hne : Not (tTape = tState)) (x : List Bool) (hx : x.length <= S) (hRun : M.RunsInSpace S x tEnd)
    (hHalt : (M.run tEnd (initCfg M.hAlpha M.start x)).state = M.accept \/
      (M.run tEnd (initCfg M.hAlpha M.start x)).state = M.reject)
    (st0 : MState k alpha) (hsp0 : st0.InSpace S) (hhT : st0.heads tTape = 0)
    (htpT : st0.tapes tTape = fun i => Fin.mk (initTape M.alphaSize M.hAlpha x i).val
      (Nat.lt_of_lt_of_le (initTape M.alphaSize M.hAlpha x i).isLt hLeA)) :
    let cfgEnd := M.run tEnd (initCfg M.hAlpha M.start x)
    EvalMProg S (simDetTMProg tTape tState M hLeA hLeQ) st0
      (((st0.setHead tTape cfgEnd.head).setTape tTape
        (fun i => Fin.mk (cfgEnd.tape i).val (Nat.lt_of_lt_of_le (cfgEnd.tape i).isLt hLeA))).write
        tState (Fin.mk cfgEnd.state.val (Nat.lt_of_lt_of_le cfgEnd.state.isLt hLeQ))) := by
  cases M.firstHalt tEnd (initCfg M.hAlpha M.start x) hHalt with | intro k0 hk0 =>
  let liftA (a : Fin M.alphaSize) : Fin alpha := Fin.mk a.val (Nat.lt_of_lt_of_le a.isLt hLeA)
  let liftQ (q : Fin M.numStates) : Fin alpha := Fin.mk q.val (Nat.lt_of_lt_of_le q.isLt hLeQ)
  let mkSt (j : Nat) : MState k alpha :=
    let cfg := M.run j (initCfg M.hAlpha M.start x)
    ((st0.setHead tTape cfg.head).setTape tTape (fun i => liftA (cfg.tape i))).write tState (liftQ cfg.state)
  have hmkSp : forall j, j <= k0 -> (mkSt j).InSpace S := by
    intro j hj
    have hsp1 : ((st0.setHead tTape (M.run j (initCfg M.hAlpha M.start x)).head).setTape tTape
        (fun i => liftA ((M.run j (initCfg M.hAlpha M.start x)).tape i))).InSpace S :=
      MState.inSpace_setTape tTape _ (st0.inSpace_setHead tTape _ hsp0 (hRun j (by omega)))
        (fun i hi => detTM_run_tape_ge hx hRun j (by omega) i hi)
    exact (evalMProg_inSpace (EvalMProg.write (t := tState) (v := liftQ _) hsp1)).2
  have hmkReadQ : forall j, (mkSt j).read tState = liftQ (M.run j (initCfg M.hAlpha M.start x)).state := by
    intro j; dsimp only [MState.read, mkSt, MState.write]; rw [ite_eq_left rfl, writeTape_self]
  have hmkReadT : forall j, (mkSt j).read tTape =
      liftA ((M.run j (initCfg M.hAlpha M.start x)).tape (M.run j (initCfg M.hAlpha M.start x)).head) := by
    intro j; dsimp only [MState.read, mkSt, MState.write, MState.setTape, MState.setHead]
    rw [ite_eq_right hne, ite_eq_left rfl, ite_eq_left rfl]
  let predQ : Fin alpha -> Bool := fun q => decide (Not (q.val = M.accept.val) /\ Not (q.val = M.reject.val))
  let body : MProg k alpha :=
    .branchSym tState (fun q =>
      if hq : q.val < M.numStates then
        .branchSym tTape (fun a =>
          let a' : Fin M.alphaSize :=
            if ha : a.val < M.alphaSize then Fin.mk a.val ha else Fin.mk 0 (by have := M.hAlpha; omega)
          let tr := M.delta (Fin.mk q.val hq) a'
          .seq (.modify tTape (fun _ => liftA tr.writeSym) (fun _ => tr.move))
               (.write tState (liftQ tr.nextState)))
      else .skip)
  have hloop : forall rem j : Nat, j + rem = k0 ->
      EvalMProg S (.whileSym tState predQ body) (mkSt j) (mkSt k0) := by
    intro rem; induction rem with
    | zero =>
      intro j hj; have hje : j = k0 := by omega
      subst hje
      have hp : predQ ((mkSt j).read tState) = false := by
        rw [hmkReadQ]; dsimp only [predQ, liftQ]; rw [hk0.2.1]
        exact decide_eq_false (fun h => by
          cases hHalt with
          | inl ha => exact h.1 (congrArg Fin.val ha)
          | inr hr => exact h.2 (congrArg Fin.val hr))
      exact EvalMProg.whileSymDone (hmkSp j (Nat.le_refl j)) hp
    | succ rem ih =>
      intro j hj; have hjlt : j < k0 := by omega
      have hnh := hk0.2.2 j hjlt
      have hp : predQ ((mkSt j).read tState) = true := by
        rw [hmkReadQ]; dsimp only [predQ, liftQ]
        exact decide_eq_true (And.intro (fun h => hnh.1 (Fin.ext h)) (fun h => hnh.2 (Fin.ext h)))
      let cfg := M.run j (initCfg M.hAlpha M.start x)
      let cfg' := M.step cfg
      have hnext : M.run (j + 1) (initCfg M.hAlpha M.start x) = cfg' := M.run_add j 1 _
      have hsc : cfg' =
          let tr := M.delta cfg.state (cfg.tape cfg.head)
          { state := tr.nextState, head := applyMove cfg.head tr.move,
            tape := writeTape cfg.tape cfg.head tr.writeSym } := M.step_of_not_halted cfg hnh.1 hnh.2
      have hspJ := hmkSp j (Nat.le_of_lt hjlt)
      have hmv : applyMove ((mkSt j).heads tTape) (M.delta cfg.state (cfg.tape cfg.head)).move < S := by
        have hhd' : cfg'.head < S := by rw [<- hnext]; exact hRun (j + 1) (by omega)
        rw [hsc] at hhd'; dsimp only [mkSt, MState.write, MState.setTape, MState.setHead]
        rw [ite_eq_left rfl]; exact hhd'
      have hstepBody : EvalMProg S body (mkSt j) (mkSt (j + 1)) := by
        refine EvalMProg.branchSym hspJ ?_
        rw [hmkReadQ]; dsimp only [liftQ]; rw [dite_left cfg.state.isLt]
        refine EvalMProg.branchSym hspJ ?_
        rw [hmkReadT]; dsimp only [liftA]; rw [dite_left (cfg.tape cfg.head).isLt]
        have htrEq : M.delta (Fin.mk cfg.state.val cfg.state.isLt)
            (Fin.mk (cfg.tape cfg.head).val (cfg.tape cfg.head).isLt) =
            M.delta cfg.state (cfg.tape cfg.head) := rfl
        rw [htrEq]
        have hm1 := EvalMProg.modify (t := tTape)
          (w := fun _ => liftA (M.delta cfg.state (cfg.tape cfg.head)).writeSym)
          (mv := fun _ => (M.delta cfg.state (cfg.tape cfg.head)).move) hspJ hmv
        have hm2 := EvalMProg.write (t := tState)
          (v := liftQ (M.delta cfg.state (cfg.tape cfg.head)).nextState) (evalMProg_inSpace hm1).2
        have heqEnd : ((mkSt j).stepTape tTape (liftA (M.delta cfg.state (cfg.tape cfg.head)).writeSym)
            (M.delta cfg.state (cfg.tape cfg.head)).move).write tState
            (liftQ (M.delta cfg.state (cfg.tape cfg.head)).nextState) = mkSt (j + 1) := by
          dsimp only [mkSt]; rw [hnext, hsc]
          dsimp only [MState.stepTape, MState.move, MState.write, MState.setHead, MState.setTape]
          congr 1
          . funext t'; by_cases ht : t' = tTape
            . subst ht; simp only [ite_true]; rfl
            . simp only [ite_eq_right ht]
          . funext t'; by_cases hq : t' = tState
            . subst hq
              have hne' : Not (t' = tTape) := fun h => hne h.symm
              simp only [ite_true, ite_eq_right hne']
              funext i; by_cases hi : i = st0.heads t'
              . rw [hi, writeTape_self, writeTape_self]
              . rw [writeTape_ne _ _ hi, writeTape_ne _ _ hi, writeTape_ne _ _ hi]
            . by_cases ht : t' = tTape
              . subst ht; simp only [ite_true, ite_eq_right hq]
                funext i; by_cases hi : i = cfg.head
                . rw [hi, writeTape_self, writeTape_self]
                . rw [writeTape_ne _ _ hi, writeTape_ne _ _ hi]
              . simp only [ite_eq_right hq, ite_eq_right ht]
        rw [heqEnd] at hm2; exact EvalMProg.seq hm1 hm2
      exact EvalMProg.whileSymStep hspJ hp hstepBody (ih (j + 1) (by omega))
  have hinit : EvalMProg S (.write tState (liftQ M.start)) st0 (mkSt 0) := by
    have h0 : mkSt 0 = st0.write tState (liftQ M.start) := by
      dsimp only [mkSt, DetTM.run, initCfg]
      rw [<- hhT, st0.setHead_same tTape, <- htpT, st0.setTape_same tTape]
    rw [h0]; exact EvalMProg.write hsp0
  have hfin := hloop k0 0 (Nat.zero_add k0)
  have hmkEnd : mkSt k0 =
      ((st0.setHead tTape (M.run tEnd (initCfg M.hAlpha M.start x)).head).setTape tTape
        (fun i => liftA ((M.run tEnd (initCfg M.hAlpha M.start x)).tape i))).write
        tState (liftQ (M.run tEnd (initCfg M.hAlpha M.start x)).state) := by
    dsimp only [mkSt]; rw [hk0.2.1]
  rw [hmkEnd] at hfin; exact EvalMProg.seq hinit hfin

/-- `PSPACE` is closed under intersection. -/
theorem inPSPACE_inter {L1 L2 : Lang} (h1 : InPSPACE L1) (h2 : InPSPACE L2) :
    InPSPACE (fun x => L1 x /\ L2 x) := by
  cases h1 with | intro M1 h1 => cases h1 with | intro c1 h1 => cases h1 with | intro d1 hDec1 =>
  cases h2 with | intro M2 h2 => cases h2 with | intro c2 h2 => cases h2 with | intro d2 hDec2 =>
  let alpha := Nat.max (Nat.max M1.alphaSize M2.alphaSize) (Nat.max M1.numStates M2.numStates)
  have hLeA1 : M1.alphaSize <= alpha := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hLeA2 : M2.alphaSize <= alpha := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hLeQ1 : M1.numStates <= alpha := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hLeQ2 : M2.numStates <= alpha := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have hAlpha : 3 <= alpha := Nat.le_trans M1.hAlpha hLeA1
  let t0 : Fin 3 := Fin.mk 0 (by omega)
  let t1 : Fin 3 := Fin.mk 1 (by omega)
  let t2 : Fin 3 := Fin.mk 2 (by omega)
  let p : MProg 3 alpha :=
    .seq (copyTape t0 t1)
      (.seq (simDetTMProg t0 t2 M1 hLeA1 hLeQ1)
        (.cond t2 (fun q => decide (q.val = M1.accept.val))
          (simDetTMProg t1 t2 M2 hLeA2 hLeQ2)
          (.write t2 (Fin.mk M2.reject.val (Nat.lt_of_lt_of_le M2.reject.isLt hLeQ2)))))
  have hpDet : p.isDet = true := by
    dsimp only [p, MProg.isDet]
    rw [copyTape_isDet, simDetTMProg_isDet, MProg.cond_isDet (simDetTMProg_isDet _ _ _ _ _) rfl]; rfl
  refine inPSPACE_of_MProg (c := c1 + c2 + 1) (d := Nat.max (Nat.max d1 d2) 1)
    (by omega) hAlpha p hpDet t2 (fun q => decide (q.val = M2.accept.val)) (fun x => L1 x /\ L2 x) ?_
  intro x
  let S := polyBound (c1 + c2 + 1) (Nat.max (Nat.max d1 d2) 1) x.length
  have hS1 : polyBound c1 d1 x.length <= S := by
    have := polyBound_add_le c1 d1 c2 d2 x.length
    have := polyBound_add_le (c1 + c2) (Nat.max d1 d2) 1 1 x.length; dsimp only [S]; omega
  have hS2 : polyBound c2 d2 x.length <= S := by
    have := polyBound_add_le c1 d1 c2 d2 x.length
    have := polyBound_add_le (c1 + c2) (Nat.max d1 d2) 1 1 x.length; dsimp only [S]; omega
  have hSx : x.length + 1 <= S := by
    have := polyBound_ge_succ (c := 1) (d := 1) (n := x.length) (Nat.le_refl 1) (Nat.le_refl 1)
    have := polyBound_add_le (c1 + c2) (Nat.max d1 d2) 1 1 x.length; dsimp only [S]; omega
  let st0 := initMState (by omega : 1 <= 3) hAlpha x
  have hsp0 : st0.InSpace S := initMState_inSpace _ hAlpha x (by omega) (by omega)
  have ht01 : Not (t0 = t1) := fun h => by have := congrArg Fin.val h; dsimp only [t0, t1] at this; omega
  have ht02 : Not (t0 = t2) := fun h => by have := congrArg Fin.val h; dsimp only [t0, t2] at this; omega
  have ht12 : Not (t1 = t2) := fun h => by have := congrArg Fin.val h; dsimp only [t1, t2] at this; omega
  have hcopy := copyTape_eval (S := S) (n := x.length) ht01 hsp0 rfl rfl (by omega)
    (by dsimp only [st0, initMState, t0]; rw [ite_eq_left rfl]; exact isUnaryLen_initTape hAlpha x)
  let st1 := st0.setTape t1 (fun i => if i < x.length then st0.tapes t0 i else st0.tapes t1 i)
  have hst1T0 : st1.tapes t0 = fun i => Fin.mk (initTape M1.alphaSize M1.hAlpha x i).val
      (Nat.lt_of_lt_of_le (initTape M1.alphaSize M1.hAlpha x i).isLt hLeA1) := by
    dsimp only [st1]; rw [MState.setTape_tapes_ne _ _ ht01]; dsimp only [st0, initMState, t0]
    rw [ite_eq_left rfl]; funext i; apply Fin.ext; exact initTape_val_eq hAlpha M1.hAlpha x i
  have hst1T1 : st1.tapes t1 = fun i => Fin.mk (initTape M2.alphaSize M2.hAlpha x i).val
      (Nat.lt_of_lt_of_le (initTape M2.alphaSize M2.hAlpha x i).isLt hLeA2) := by
    dsimp only [st1]; rw [MState.setTape_tapes_self]; funext i; apply Fin.ext
    by_cases hi : i < x.length
    . rw [ite_eq_left hi]; dsimp only [st0, initMState, t0]; rw [ite_eq_left rfl]
      exact initTape_val_eq hAlpha M2.hAlpha x i
    . rw [ite_eq_right hi]; dsimp only [st0, initMState, t1]; rw [ite_eq_right (by omega)]
      exact (initTape_of_ge M2.hAlpha x i (by omega)).symm
  cases hDec1 x with | intro tM1 htM1 =>
  have hHalt1 : (M1.run tM1 (initCfg M1.hAlpha M1.start x)).state = M1.accept \/
      (M1.run tM1 (initCfg M1.hAlpha M1.start x)).state = M1.reject := by
    cases htM1.2 with | inl ha => exact Or.inl ha.1 | inr hr => exact Or.inr hr.1
  have hsim1 := simDetTMProg_eval (S := S) M1 hLeA1 hLeQ1 ht02 x (by omega)
    (fun k hk => Nat.lt_of_lt_of_le (htM1.1 k hk) hS1) hHalt1 st1 (evalMProg_inSpace hcopy).2 rfl hst1T0
  let cfg1 := M1.run tM1 (initCfg M1.hAlpha M1.start x)
  let st2 := ((st1.setHead t0 cfg1.head).setTape t0
    (fun i => Fin.mk (cfg1.tape i).val (Nat.lt_of_lt_of_le (cfg1.tape i).isLt hLeA1))).write
    t2 (Fin.mk cfg1.state.val (Nat.lt_of_lt_of_le cfg1.state.isLt hLeQ1))
  have hsp2 : st2.InSpace S := (evalMProg_inSpace hsim1).2
  have hread2 : st2.read t2 = Fin.mk cfg1.state.val (Nat.lt_of_lt_of_le cfg1.state.isLt hLeQ1) := by
    dsimp only [MState.read, st2, MState.write]; rw [ite_eq_left rfl, writeTape_self]
  cases htM1.2 with
  | inr hrej1 =>
    have hneA1 : Not (cfg1.state.val = M1.accept.val) := fun h => M1.hAccRej ((Fin.ext h).symm.trans hrej1.1)
    have hcond : EvalMProg S (.cond t2 (fun q => decide (q.val = M1.accept.val))
        (simDetTMProg t1 t2 M2 hLeA2 hLeQ2)
        (.write t2 (Fin.mk M2.reject.val (Nat.lt_of_lt_of_le M2.reject.isLt hLeQ2))))
        st2 (st2.write t2 (Fin.mk M2.reject.val (Nat.lt_of_lt_of_le M2.reject.isLt hLeQ2))) :=
      EvalMProg.condFalse hsp2 (by rw [hread2]; exact decide_eq_false hneA1) (EvalMProg.write hsp2)
    refine Exists.intro _ (And.intro (EvalMProg.seq hcopy (EvalMProg.seq hsim1 hcond)) ?_)
    have hr : (st2.write t2 (Fin.mk M2.reject.val (Nat.lt_of_lt_of_le M2.reject.isLt hLeQ2))).read t2 =
        Fin.mk M2.reject.val (Nat.lt_of_lt_of_le M2.reject.isLt hLeQ2) := by
      dsimp only [MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self]
    rw [hr]; constructor
    . intro h; exact False.elim (M2.hAccRej (Fin.ext (of_decide_eq_true h)).symm)
    . intro h; exact False.elim (hrej1.2 h.1)
  | inl hacc1 =>
    cases hDec2 x with | intro tM2 htM2 =>
    have hHalt2 : (M2.run tM2 (initCfg M2.hAlpha M2.start x)).state = M2.accept \/
        (M2.run tM2 (initCfg M2.hAlpha M2.start x)).state = M2.reject := by
      cases htM2.2 with | inl ha => exact Or.inl ha.1 | inr hr => exact Or.inr hr.1
    have hst2H1 : st2.heads t1 = 0 := by
      dsimp only [st2, MState.write, MState.setTape, MState.setHead]
      rw [ite_eq_right (fun h => ht01 h.symm)]; rfl
    have hst2T1 : st2.tapes t1 = fun i => Fin.mk (initTape M2.alphaSize M2.hAlpha x i).val
        (Nat.lt_of_lt_of_le (initTape M2.alphaSize M2.hAlpha x i).isLt hLeA2) := by
      dsimp only [st2, MState.write]; rw [ite_eq_right ht12, MState.setTape_tapes_ne _ _ (fun h => ht01 h.symm)]
      exact hst1T1
    have hsim2 := simDetTMProg_eval (S := S) M2 hLeA2 hLeQ2 ht12 x (by omega)
      (fun k hk => Nat.lt_of_lt_of_le (htM2.1 k hk) hS2) hHalt2 st2 hsp2 hst2H1 hst2T1
    have hcond : EvalMProg S (.cond t2 (fun q => decide (q.val = M1.accept.val))
        (simDetTMProg t1 t2 M2 hLeA2 hLeQ2)
        (.write t2 (Fin.mk M2.reject.val (Nat.lt_of_lt_of_le M2.reject.isLt hLeQ2)))) st2 _ :=
      EvalMProg.condTrue hsp2 (by rw [hread2]; exact decide_eq_true (congrArg Fin.val hacc1.1)) hsim2
    refine Exists.intro _ (And.intro (EvalMProg.seq hcopy (EvalMProg.seq hsim1 hcond)) ?_)
    have hr : (((st2.setHead t1 (M2.run tM2 (initCfg M2.hAlpha M2.start x)).head).setTape t1
        (fun i => Fin.mk ((M2.run tM2 (initCfg M2.hAlpha M2.start x)).tape i).val
          (Nat.lt_of_lt_of_le ((M2.run tM2 (initCfg M2.hAlpha M2.start x)).tape i).isLt hLeA2))).write
        t2 (Fin.mk (M2.run tM2 (initCfg M2.hAlpha M2.start x)).state.val
          (Nat.lt_of_lt_of_le (M2.run tM2 (initCfg M2.hAlpha M2.start x)).state.isLt hLeQ2))).read t2 =
        Fin.mk (M2.run tM2 (initCfg M2.hAlpha M2.start x)).state.val
          (Nat.lt_of_lt_of_le (M2.run tM2 (initCfg M2.hAlpha M2.start x)).state.isLt hLeQ2) := by
      dsimp only [MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self]
    rw [hr]; cases htM2.2 with
    | inl ha2 =>
      constructor
      . intro _; exact And.intro hacc1.2 ha2.2
      . intro _; exact decide_eq_true (congrArg Fin.val ha2.1)
    | inr hr2 =>
      constructor
      . intro h; exact False.elim (M2.hAccRej ((Fin.ext (of_decide_eq_true h)).symm.trans hr2.1))
      . intro h; exact False.elim (hr2.2 h.2)

/-- `PSPACE` is closed under union. -/
theorem inPSPACE_union {L1 L2 : Lang} (h1 : InPSPACE L1) (h2 : InPSPACE L2) :
    InPSPACE (fun x => L1 x \/ L2 x) := by
  have hc := inPSPACE_compl (inPSPACE_inter (inPSPACE_compl h1) (inPSPACE_compl h2))
  have heq : (fun x => Not (Not (L1 x) /\ Not (L2 x))) = (fun x => L1 x \/ L2 x) := by
    funext x; apply propext; constructor
    . intro h; by_cases h1x : L1 x
      . exact Or.inl h1x
      . by_cases h2x : L2 x
        . exact Or.inr h2x
        . exact False.elim (h (And.intro h1x h2x))
    . intro h hn; cases h with | inl h1x => exact hn.1 h1x | inr h2x => exact hn.2 h2x
  rw [heq] at hc; exact hc

/-! ## Section 2: Tape Clearing, Bounded Copy, Equality, and Multidimensional Seeking -/

/-- Encodes a `Bool` as a nonzero tape symbol (`false -> 1`, `true -> 2`, matching `initTape`). -/
def boolSym {alpha : Nat} (hA : 3 <= alpha) (b : Bool) : Fin alpha :=
  if b then Fin.mk 2 (by omega) else Fin.mk 1 (by omega)

private theorem whileStepRight_eval {k alpha S bound : Nat} {t : Fin k}
    {pred : Fin alpha -> Bool} {wf : Fin alpha -> Fin alpha} {st : MState k alpha}
    (hsp : st.InSpace S) (hh : st.heads t = 0) (hb : bound < S)
    (hpre : forall i, i < bound -> pred (st.tapes t i) = true)
    (hstop : pred (st.tapes t bound) = false) :
    EvalMProg S (.whileSym t pred (.modify t wf (fun _ => .right))) st
      ((st.setHead t bound).setTape t (fun i => if i < bound then wf (st.tapes t i) else st.tapes t i)) := by
  let inv (i : Nat) : MState k alpha :=
    (st.setHead t i).setTape t (fun j => if j < i then wf (st.tapes t j) else st.tapes t j)
  have hinv0 : inv 0 = st := by
    dsimp only [inv]
    have hf : (fun j : Nat => if j < 0 then wf (st.tapes t j) else st.tapes t j) = st.tapes t := by
      funext j; exact ite_eq_right (Nat.not_lt_zero j)
    rw [hf, <- hh, st.setHead_same t, st.setTape_same t]
  have hloop : forall rem i : Nat, i + rem = bound -> (inv i).InSpace S ->
      EvalMProg S (.whileSym t pred (.modify t wf (fun _ => .right))) (inv i) (inv bound) := by
    intro rem; induction rem with
    | zero =>
      intro i hi hspi; have hie : i = bound := by omega
      subst hie
      have hp : pred ((inv i).read t) = false := by
        dsimp only [MState.read, inv, MState.setTape, MState.setHead]
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (Nat.lt_irrefl i)]; exact hstop
      exact EvalMProg.whileSymDone hspi hp
    | succ rem ih =>
      intro i hi hspi; have hilt : i < bound := by omega
      have hread : (inv i).read t = st.tapes t i := by
        dsimp only [MState.read, inv, MState.setTape, MState.setHead]
        rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (Nat.lt_irrefl i)]
      have hmv : applyMove ((inv i).heads t) .right < S := by
        dsimp only [inv, MState.setTape, MState.setHead, applyMove]; rw [ite_eq_left rfl]; omega
      have hm := EvalMProg.modify (t := t) (w := wf) (mv := fun _ => .right) hspi hmv
      have heq : (inv i).stepTape t (wf ((inv i).read t)) .right = inv (i + 1) := by
        rw [hread]
        dsimp only [inv, MState.stepTape, MState.move, MState.write, MState.setTape, MState.setHead, applyMove]
        congr 1
        . funext t'; by_cases he : t' = t
          . subst he; simp only [ite_true]
          . simp only [ite_eq_right he]
        . funext t'; by_cases he : t' = t
          . subst he; simp only [ite_true]; funext j; by_cases hj : j = i
            . rw [hj, writeTape_self, ite_eq_left (Nat.lt_succ_self i)]
            . rw [writeTape_ne _ _ hj]; by_cases hlt : j < i
              . rw [ite_eq_left hlt, ite_eq_left (Nat.lt_succ_of_lt hlt)]
              . rw [ite_eq_right hlt, ite_eq_right (by omega)]
          . simp only [ite_eq_right he]
      rw [heq] at hm
      exact EvalMProg.whileSymStep hspi (by rw [hread]; exact hpre i hilt) hm
        (ih (i + 1) (by omega) (evalMProg_inSpace hm).2)
  have hL := hloop bound 0 (Nat.zero_add bound) (by rw [hinv0]; exact hsp)
  rw [hinv0] at hL; exact hL

private theorem forUnaryFillFrom_eval {k alpha S n : Nat} {tLim tDst : Fin k}
    {val : Fin alpha} {st : MState k alpha}
    (hne : Not (tLim = tDst)) (hsp : st.InSpace S)
    (hhL : st.heads tLim = 0) (hn : n < S) (hBound : st.heads tDst + n < S)
    (hu : IsUnaryLen (st.tapes tLim) n) :
    EvalMProg S (forUnary tLim (.modify tDst (fun _ => val) (fun _ => .right))) st
      ((st.setHead tDst (st.heads tDst + n)).setTape tDst
        (fun i => if st.heads tDst <= i /\ i < st.heads tDst + n then val else st.tapes tDst i)) := by
  let p0 := st.heads tDst
  let inv (i : Nat) : MState k alpha :=
    ((st.setHead tLim i).setHead tDst (p0 + i)).setTape tDst
      (fun j => if p0 <= j /\ j < p0 + i then val else st.tapes tDst j)
  have hinv0 : inv 0 = st := by
    dsimp only [inv]; rw [Nat.add_zero]
    have hf : (fun j : Nat => if p0 <= j /\ j < p0 then val else st.tapes tDst j) = st.tapes tDst := by
      funext j; exact ite_eq_right (fun h => by omega)
    have h1 : st.setHead tLim 0 = st := by rw [<- hhL, st.setHead_same tLim]
    rw [hf, h1, st.setHead_same tDst, st.setTape_same tDst]
  have hfor : EvalMProg S (forUnary tLim (.modify tDst (fun _ => val) (fun _ => .right)))
      (inv 0) ((inv n).setHead tLim 0) := by
    refine forUnary_eval (inv := inv) (by rw [hinv0]; exact hsp) (by rw [hinv0]; exact hhL)
      hn (by rw [hinv0]; exact hu) ?_
    intro i hi hspi hhdi htpi
    have hmv : applyMove ((inv i).heads tDst) .right < S := by
      dsimp only [inv, MState.setTape, MState.setHead, applyMove]; rw [ite_eq_left rfl]; omega
    have hm := EvalMProg.modify (t := tDst) (w := fun _ => val) (mv := fun _ => .right) hspi hmv
    refine Exists.intro _ (And.intro hm (And.intro ?_ (And.intro ?_ ?_)))
    . dsimp only [MState.stepTape, MState.move, MState.write]; rw [ite_eq_right hne]; exact hhdi
    . dsimp only [MState.stepTape, MState.move, MState.write]; rw [ite_eq_right hne]; exact htpi
    . dsimp only [inv, MState.stepTape, MState.move, MState.write, MState.setHead, MState.setTape, applyMove]
      congr 1
      . funext t'; by_cases hl : t' = tLim
        . subst hl; simp only [ite_true, ite_eq_right hne]
        . by_cases hd : t' = tDst
          . subst hd; simp only [ite_true, ite_eq_right hl]; omega
          . simp only [ite_eq_right hl, ite_eq_right hd]
      . funext t'; by_cases hd : t' = tDst
        . subst hd; simp only [ite_true]; funext j; by_cases hj : j = p0 + i
          . rw [hj, writeTape_self, ite_eq_left (by omega)]
          . rw [writeTape_ne _ _ hj]; by_cases hlt : p0 <= j /\ j < p0 + i
            . rw [ite_eq_left hlt, ite_eq_left (by omega)]
            . rw [ite_eq_right hlt, ite_eq_right (by omega)]
        . simp only [ite_eq_right hd]
  rw [hinv0] at hfor
  have hend : (inv n).setHead tLim 0 = (st.setHead tDst (p0 + n)).setTape tDst
      (fun i => if p0 <= i /\ i < p0 + n then val else st.tapes tDst i) := by
    dsimp only [inv, MState.setHead, MState.setTape]; congr 1; funext t'
    by_cases hl : t' = tLim
    . subst hl; rw [ite_eq_left rfl, ite_eq_right hne, hhL]
    . rw [ite_eq_right hl]; by_cases hd : t' = tDst
      . subst hd; rw [ite_eq_left rfl, ite_eq_left rfl]
      . rw [ite_eq_right hd, ite_eq_right hd, ite_eq_right hl]
  rw [hend] at hfor; exact hfor

private theorem setHead_setTape_rewind {k alpha : Nat} (st : MState k alpha) {t : Fin k}
    (hh : st.heads t = 0) (p : Nat) (f : Nat -> Fin alpha) :
    ((st.setHead t p).setTape t f).setHead t 0 = st.setTape t f := by
  dsimp only [MState.setHead, MState.setTape]; congr 1; funext t'
  by_cases h : t' = t
  . subst h; rw [ite_eq_left rfl, hh]
  . rw [ite_eq_right h, ite_eq_right h]

/-- Clears the nonzero prefix of tape `t` to blank (`0`) and rewinds `t` to `0`. -/
def clearTape {k alpha : Nat} (hA : 0 < alpha) (t : Fin k) : MProg k alpha :=
  .seq (.whileSym t (fun a => decide (Not (a.val = 0)))
          (.modify t (fun _ => Fin.mk 0 hA) (fun _ => .right)))
       (rewind t)

/-- `clearTape` is deterministic. -/
theorem clearTape_isDet {k alpha : Nat} (hA : 0 < alpha) (t : Fin k) :
    (clearTape hA t).isDet = true := rfl

/-- Big-step specification of `clearTape`. -/
theorem clearTape_eval {k alpha S n : Nat} (hA : 0 < alpha) {t : Fin k} {st : MState k alpha}
    (hsp : st.InSpace S) (hh : st.heads t = 0) (hn : n < S) (hu : IsUnaryLen (st.tapes t) n) :
    EvalMProg S (clearTape hA t) st
      (st.setTape t (fun i => if i < n then Fin.mk 0 hA else st.tapes t i)) := by
  have hL := whileStepRight_eval (pred := fun a => decide (Not (a.val = 0)))
    (wf := fun _ => Fin.mk 0 hA) hsp hh hn
    (fun i hi => decide_eq_true (hu.1 i hi)) (decide_eq_false (fun h => h hu.2))
  have hrew := rewind_eval (t := t) (evalMProg_inSpace hL).2
  rw [setHead_setTape_rewind st hh n] at hrew; exact EvalMProg.seq hL hrew

/-- Clears cells `0 .. n - 1` of `tDst` (even with interior blanks) guided by unary `tLim`. -/
def clearBounded {k alpha : Nat} (hA : 0 < alpha) (tLim tDst : Fin k) : MProg k alpha :=
  .seq (forUnary tLim (.modify tDst (fun _ => Fin.mk 0 hA) (fun _ => .right))) (rewind tDst)

/-- `clearBounded` is deterministic. -/
theorem clearBounded_isDet {k alpha : Nat} (hA : 0 < alpha) (tLim tDst : Fin k) :
    (clearBounded hA tLim tDst).isDet = true := by
  dsimp only [clearBounded, MProg.isDet]; rw [forUnary_isDet rfl, rewind_isDet]; rfl

/-- Big-step specification of `clearBounded`. -/
theorem clearBounded_eval {k alpha S n : Nat} (hA : 0 < alpha) {tLim tDst : Fin k} {st : MState k alpha}
    (hne : Not (tLim = tDst)) (hsp : st.InSpace S)
    (hhL : st.heads tLim = 0) (hhD : st.heads tDst = 0)
    (hn : n < S) (hu : IsUnaryLen (st.tapes tLim) n) :
    EvalMProg S (clearBounded hA tLim tDst) st
      (st.setTape tDst (fun i => if i < n then Fin.mk 0 hA else st.tapes tDst i)) := by
  have hfor := forUnaryFillFrom_eval (val := Fin.mk 0 hA) hne hsp hhL hn (by rw [hhD]; omega) hu
  have hrew := rewind_eval (t := tDst) (evalMProg_inSpace hfor).2
  rw [setHead_setTape_rewind st hhD (st.heads tDst + n)] at hrew
  have hf : (fun i => if st.heads tDst <= i /\ i < st.heads tDst + n then Fin.mk 0 hA else st.tapes tDst i) =
      (fun i => if i < n then Fin.mk 0 hA else st.tapes tDst i) := by
    funext i; rw [hhD, Nat.zero_add]; by_cases hi : i < n
    . rw [ite_eq_left (And.intro (Nat.zero_le i) hi), ite_eq_left hi]
    . rw [ite_eq_right (fun h => hi h.2), ite_eq_right hi]
  rw [hf] at hfor hrew; exact EvalMProg.seq hfor hrew

/-- Copies cells `0 .. n - 1` from `src` to `dst` (even with interior blanks) guided by unary `tLim`. -/
def copyBounded {k alpha : Nat} (tLim src dst : Fin k) : MProg k alpha :=
  .seq (forUnary tLim (.seq (copyCell src dst) (.seq (.move src .right) (.move dst .right))))
       (.seq (rewind src) (rewind dst))

/-- `copyBounded` is deterministic. -/
theorem copyBounded_isDet {k alpha : Nat} (tLim src dst : Fin k) :
    (copyBounded (alpha := alpha) tLim src dst).isDet = true := by
  dsimp only [copyBounded, MProg.isDet, MProg.move]
  rw [forUnary_isDet (by dsimp only [MProg.isDet, MProg.move]; rw [copyCell_isDet]; rfl),
      rewind_isDet, rewind_isDet]; rfl

/-- Big-step specification of `copyBounded`. -/
theorem copyBounded_eval {k alpha S n : Nat} {tLim src dst : Fin k} {st : MState k alpha}
    (hLS : Not (tLim = src)) (hLD : Not (tLim = dst)) (hSD : Not (src = dst))
    (hsp : st.InSpace S) (hhL : st.heads tLim = 0) (hhS : st.heads src = 0) (hhD : st.heads dst = 0)
    (hn : n < S) (hu : IsUnaryLen (st.tapes tLim) n) :
    EvalMProg S (copyBounded tLim src dst) st
      (st.setTape dst (fun i => if i < n then st.tapes src i else st.tapes dst i)) := by
  let inv (i : Nat) : MState k alpha :=
    (((st.setHead tLim i).setHead src i).setHead dst i).setTape dst
      (fun j => if j < i then st.tapes src j else st.tapes dst j)
  have hinv0 : inv 0 = st := by
    dsimp only [inv]
    have hf : (fun j : Nat => if j < 0 then st.tapes src j else st.tapes dst j) = st.tapes dst := by
      funext j; exact ite_eq_right (Nat.not_lt_zero j)
    have h1 : st.setHead tLim 0 = st := by rw [<- hhL, st.setHead_same tLim]
    have h2 : st.setHead src 0 = st := by rw [<- hhS, st.setHead_same src]
    rw [hf, h1, h2, <- hhD, st.setHead_same dst, st.setTape_same dst]
  have hfor : EvalMProg S (forUnary tLim (.seq (copyCell src dst) (.seq (.move src .right) (.move dst .right))))
      (inv 0) ((inv n).setHead tLim 0) := by
    refine forUnary_eval (inv := inv) (by rw [hinv0]; exact hsp) (by rw [hinv0]; exact hhL)
      hn (by rw [hinv0]; exact hu) ?_
    intro i hi hspi hhdi htpi
    have hc := copyCell_eval (src := src) (dst := dst) hspi
    have hsp1 := (evalMProg_inSpace hc).2
    have hmvS : applyMove (((inv i).write dst ((inv i).read src)).heads src) .right < S := by
      dsimp only [MState.write, inv, MState.setTape, MState.setHead, applyMove]
      rw [ite_eq_right hSD, ite_eq_left rfl]; omega
    have hm1 := EvalMProg.move (t := src) (mv := .right) hsp1 hmvS
    have hsp2 := (evalMProg_inSpace hm1).2
    have hmvD : applyMove ((((inv i).write dst ((inv i).read src)).move src .right).heads dst) .right < S := by
      dsimp only [MState.move, MState.write, inv, MState.setTape, MState.setHead, applyMove]
      rw [ite_eq_right (fun h => hSD h.symm), ite_eq_left rfl]; omega
    have hm2 := EvalMProg.move (t := dst) (mv := .right) hsp2 hmvD
    refine Exists.intro _ (And.intro (EvalMProg.seq hc (EvalMProg.seq hm1 hm2)) (And.intro ?_ (And.intro ?_ ?_)))
    . dsimp only [MState.move, MState.write]; rw [ite_eq_right hLD, ite_eq_right hLS]; exact hhdi
    . dsimp only [MState.move, MState.write]; rw [ite_eq_right hLD]; exact htpi
    . have hread : (inv i).read src = st.tapes src i := by
        dsimp only [MState.read, inv, MState.setTape, MState.setHead]
        rw [ite_eq_right hSD, ite_eq_right hSD, ite_eq_left rfl]
      rw [hread]; dsimp only [inv, MState.move, MState.write, MState.setHead, MState.setTape, applyMove]; congr 1
      . funext t'; by_cases hl : t' = tLim
        . subst hl; simp only [ite_true, ite_eq_right hLS, ite_eq_right hLD]
        . by_cases hs : t' = src
          . subst hs; simp only [ite_true, ite_eq_right hl, ite_eq_right hSD]
          . by_cases hd : t' = dst
            . subst hd; simp only [ite_true, ite_eq_right hl, ite_eq_right hs]
            . simp only [ite_eq_right hl, ite_eq_right hs, ite_eq_right hd]
      . funext t'; by_cases hd : t' = dst
        . subst hd; simp only [ite_true]; funext j; by_cases hj : j = i
          . rw [hj, writeTape_self, ite_eq_left (Nat.lt_succ_self i)]
          . rw [writeTape_ne _ _ hj]; by_cases hlt : j < i
            . rw [ite_eq_left hlt, ite_eq_left (Nat.lt_succ_of_lt hlt)]
            . rw [ite_eq_right hlt, ite_eq_right (by omega)]
        . simp only [ite_eq_right hd]
  rw [hinv0] at hfor
  have hr1 := rewind_eval (t := src) (evalMProg_inSpace hfor).2
  have hr2 := rewind_eval (t := dst) (evalMProg_inSpace hr1).2
  have hend : (((inv n).setHead tLim 0).setHead src 0).setHead dst 0 =
      st.setTape dst (fun i => if i < n then st.tapes src i else st.tapes dst i) := by
    dsimp only [inv, MState.setHead, MState.setTape]; congr 1; funext t'
    by_cases hd : t' = dst
    . subst hd; rw [ite_eq_left rfl, hhD]
    . by_cases hs : t' = src
      . subst hs; rw [ite_eq_right hd, ite_eq_left rfl, hhS]
      . by_cases hl : t' = tLim
        . subst hl; rw [ite_eq_right hd, ite_eq_right hs, ite_eq_left rfl, hhL]
        . simp only [ite_eq_right hd, ite_eq_right hs, ite_eq_right hl]
  rw [hend] at hr2; exact EvalMProg.seq hfor (EvalMProg.seq hr1 hr2)

private theorem eqCellStep_eval {k alpha S : Nat} (hA : 3 <= alpha) {t1 t2 tRes : Fin k}
    {s : MState k alpha} {b : Bool} (hsp : s.InSpace S)
    (h1R : Not (t1 = tRes)) (h2R : Not (t2 = tRes))
    (hsR : s.tapes tRes (s.heads tRes) = boolSym hA b) :
    EvalMProg S (.branchSym t1 (fun a =>
      .cond t2 (fun c => decide (a = c)) .skip (.write tRes (boolSym hA false)))) s
      (s.write tRes (boolSym hA (b && decide (s.read t1 = s.read t2)))) := by
  refine EvalMProg.branchSym hsp ?_
  by_cases heq : s.read t1 = s.read t2
  . have hwb : s.write tRes (boolSym hA (b && decide (s.read t1 = s.read t2))) = s := by
      rw [decide_eq_true heq, Bool.and_true]
      cases s; dsimp only [MState.write]; congr 1; funext t'; by_cases hr : t' = tRes
      . subst hr; rw [ite_eq_left rfl, <- hsR, writeTape_same]
      . exact ite_eq_right hr
    rw [hwb]; exact EvalMProg.condTrue hsp (decide_eq_true heq) (EvalMProg.skip hsp)
  . rw [decide_eq_false heq, Bool.and_false]
    exact EvalMProg.condFalse hsp (decide_eq_false heq) (EvalMProg.write hsp)

private theorem write_write_self {k alpha : Nat} (st : MState k alpha) (t : Fin k) (v1 v2 : Fin alpha) :
    (st.write t v1).write t v2 = st.write t v2 := by
  dsimp only [MState.write]; congr 1; funext t'; by_cases h : t' = t
  . subst h; simp only [ite_true]; funext i; by_cases hi : i = st.heads t'
    . rw [hi, writeTape_self, writeTape_self]
    . rw [writeTape_ne _ _ hi, writeTape_ne _ _ hi, writeTape_ne _ _ hi]
  . simp only [ite_eq_right h]

private theorem setHead_write_ne {k alpha : Nat} (st : MState k alpha) {t1 t2 : Fin k}
    (hne : Not (t1 = t2)) (p : Nat) (v : Fin alpha) :
    (st.setHead t1 p).write t2 v = (st.write t2 v).setHead t1 p := by
  dsimp only [MState.setHead, MState.write]; congr 1; funext t'; by_cases h : t' = t2
  . subst h; rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (fun hh => hne hh.symm)]
  . rw [ite_eq_right h, ite_eq_right h]

/-- Compares nonzero prefixes on `t1` and `t2`, storing `boolSym hA equal` in `tRes` and rewinding `t1`, `t2`. -/
def eqTape {k alpha : Nat} (hA : 3 <= alpha) (t1 t2 tRes : Fin k) : MProg k alpha :=
  .seq (.write tRes (boolSym hA true))
    (.seq (.whileSym t1 (fun a => decide (Not (a.val = 0)))
            (.seq (.branchSym t1 (fun a =>
                    .cond t2 (fun b => decide (a = b)) .skip (.write tRes (boolSym hA false))))
                  (.seq (.move t1 .right) (.move t2 .right))))
      (.seq (.cond t2 (fun b => decide (b.val = 0)) .skip (.write tRes (boolSym hA false)))
            (.seq (rewind t1) (rewind t2))))

/-- `eqTape` is deterministic. -/
theorem eqTape_isDet {k alpha : Nat} (hA : 3 <= alpha) (t1 t2 tRes : Fin k) :
    (eqTape hA t1 t2 tRes).isDet = true := by
  dsimp only [eqTape, MProg.isDet]
  have hb : (List.finRange alpha).all (fun a =>
      (MProg.cond t2 (fun b => decide (a = b)) .skip (.write tRes (boolSym hA false))).isDet) = true := by
    rw [List.all_eq_true]; intro a _; exact MProg.cond_isDet rfl rfl
  rw [hb, MProg.cond_isDet rfl rfl, rewind_isDet, rewind_isDet]; rfl

/-- Big-step specification of `eqTape` for tapes with unary prefixes of lengths `n1` and `n2`. -/
theorem eqTape_eval {k alpha S n1 n2 : Nat} (hA : 3 <= alpha) {t1 t2 tRes : Fin k}
    {st : MState k alpha}
    (h12 : Not (t1 = t2)) (h1R : Not (t1 = tRes)) (h2R : Not (t2 = tRes))
    (hsp : st.InSpace S) (hh1 : st.heads t1 = 0) (hh2 : st.heads t2 = 0)
    (hn1 : n1 < S) (hu1 : IsUnaryLen (st.tapes t1) n1) (hu2 : IsUnaryLen (st.tapes t2) n2) :
    EvalMProg S (eqTape hA t1 t2 tRes) st
      (st.write tRes (boolSym hA (decide (n1 = n2 /\ forall i, i < n1 -> st.tapes t1 i = st.tapes t2 i)))) := by
  let flagAt (i : Nat) : Bool := decide (forall j, j < i -> st.tapes t1 j = st.tapes t2 j)
  let inv (i : Nat) : MState k alpha := ((st.write tRes (boolSym hA (flagAt i))).setHead t1 i).setHead t2 i
  have hflStep : forall i, (flagAt i && decide (st.tapes t1 i = st.tapes t2 i)) = flagAt (i + 1) := by
    intro i; dsimp only [flagAt]; by_cases hp : forall j, j < i -> st.tapes t1 j = st.tapes t2 j
    . by_cases hi : st.tapes t1 i = st.tapes t2 i
      . rw [decide_eq_true hp, decide_eq_true hi, decide_eq_true (fun j hj => by
          by_cases hji : j = i
          . rw [hji]; exact hi
          . exact hp j (by omega))]; rfl
      . rw [decide_eq_true hp, decide_eq_false hi, decide_eq_false (fun h => hi (h i (Nat.lt_succ_self i)))]; rfl
    . rw [decide_eq_false hp, Bool.false_and, decide_eq_false (fun h => hp (fun j hj => h j (Nat.lt_succ_of_lt hj)))]
  have hinvSp : forall i, i <= n1 -> (inv i).InSpace S := fun i hi =>
    MState.inSpace_setHead t2 i (MState.inSpace_setHead t1 i
      (evalMProg_inSpace (EvalMProg.write (t := tRes) (v := boolSym hA (flagAt i)) hsp)).2 (by omega)) (by omega)
  have hinit : EvalMProg S (.write tRes (boolSym hA true)) st (inv 0) := by
    have hf0 : flagAt 0 = true := decide_eq_true (fun j hj => by omega)
    dsimp only [inv]; rw [hf0, <- setHead_write_ne st h1R 0 _, <- setHead_write_ne _ h2R 0 _]
    have h1 : st.setHead t1 0 = st := by rw [<- hh1, st.setHead_same t1]
    rw [h1, <- hh2, st.setHead_same t2]; exact EvalMProg.write hsp
  let body := MProg.seq (.branchSym t1 (fun a =>
    .cond t2 (fun b => decide (a = b)) .skip (.write tRes (boolSym hA false))))
    (.seq (.move t1 .right) (.move t2 .right))
  have hloop : forall rem i : Nat, i + rem = n1 ->
      EvalMProg S (.whileSym t1 (fun a => decide (Not (a.val = 0))) body) (inv i) (inv n1) := by
    intro rem; induction rem with
    | zero =>
      intro i hi; have hie : i = n1 := by omega
      subst hie
      have hp : decide (Not (((inv i).read t1).val = 0)) = false := decide_eq_false (fun h => h (by
        dsimp only [MState.read, inv, MState.setHead, MState.write]
        rw [ite_eq_right h12, ite_eq_left rfl, ite_eq_right h1R]; exact hu1.2))
      exact EvalMProg.whileSymDone (hinvSp i (Nat.le_refl i)) hp
    | succ rem ih =>
      intro i hi; have hilt : i < n1 := by omega
      have hspi := hinvSp i (Nat.le_of_lt hilt)
      have hr1 : (inv i).read t1 = st.tapes t1 i := by
        dsimp only [MState.read, inv, MState.setHead, MState.write]
        rw [ite_eq_right h12, ite_eq_left rfl, ite_eq_right h1R]
      have hr2 : (inv i).read t2 = st.tapes t2 i := by
        dsimp only [MState.read, inv, MState.setHead, MState.write]; rw [ite_eq_left rfl, ite_eq_right h2R]
      have hcmp := eqCellStep_eval hA (t1 := t1) (t2 := t2) (tRes := tRes) (b := flagAt i) hspi h1R h2R (by
        dsimp only [inv, MState.setHead, MState.write]
        rw [ite_eq_left rfl, ite_eq_right (fun h => h2R h.symm), ite_eq_right (fun h => h1R h.symm), writeTape_self])
      rw [hr1, hr2, hflStep i, setHead_write_ne _ h2R i _, setHead_write_ne _ h1R i _, write_write_self] at hcmp
      have hspM := (evalMProg_inSpace hcmp).2
      have hm1 := EvalMProg.move (t := t1) (mv := .right) hspM (by
        dsimp only [MState.setHead, applyMove]; rw [ite_eq_right h12, ite_eq_left rfl]; omega)
      have hm2 := EvalMProg.move (t := t2) (mv := .right) (evalMProg_inSpace hm1).2 (by
        dsimp only [MState.move, MState.setHead, applyMove]
        rw [ite_eq_right (fun h => h12 h.symm), ite_eq_left rfl]; omega)
      have hnxt : (((((st.write tRes (boolSym hA (flagAt (i + 1)))).setHead t1 i).setHead t2 i).move t1 .right).move
          t2 .right) = inv (i + 1) := by
        dsimp only [inv, MState.move, MState.setHead, applyMove]; congr 1; funext t'
        by_cases h1 : t' = t1
        . subst h1; simp only [ite_true, ite_eq_right h12]
        . by_cases h2 : t' = t2
          . subst h2; simp only [ite_true, ite_eq_right h1]
          . simp only [ite_eq_right h1, ite_eq_right h2]
      rw [hnxt] at hm2
      exact EvalMProg.whileSymStep hspi (by rw [hr1]; exact decide_eq_true (hu1.1 i hilt))
        (EvalMProg.seq hcmp (EvalMProg.seq hm1 hm2)) (ih (i + 1) (by omega))
  have hL := hloop n1 0 (Nat.zero_add n1)
  have hspN := (evalMProg_inSpace hL).2
  let finalFlag := decide (n1 = n2 /\ forall i, i < n1 -> st.tapes t1 i = st.tapes t2 i)
  let stAfter := ((st.write tRes (boolSym hA finalFlag)).setHead t1 n1).setHead t2 n1
  have hr2N : (inv n1).read t2 = st.tapes t2 n1 := by
    dsimp only [MState.read, inv, MState.setHead, MState.write]; rw [ite_eq_left rfl, ite_eq_right h2R]
  have htail : EvalMProg S (.cond t2 (fun b => decide (b.val = 0)) .skip (.write tRes (boolSym hA false)))
      (inv n1) stAfter := by
    by_cases hzero : (st.tapes t2 n1).val = 0
    . have hfl : finalFlag = flagAt n1 := by
        dsimp only [finalFlag, flagAt]; by_cases hall : forall i, i < n1 -> st.tapes t1 i = st.tapes t2 i
        . have hnEq : n1 = n2 := by
            by_cases hlt12 : n1 < n2
            . exact False.elim (hu2.1 n1 hlt12 hzero)
            . by_cases hlt21 : n2 < n1
              . have hnz := hu1.1 n2 hlt21; rw [hall n2 hlt21] at hnz; exact False.elim (hnz hu2.2)
              . omega
          rw [decide_eq_true (And.intro hnEq hall), decide_eq_true hall]
        . rw [decide_eq_false (fun h => hall h.2), decide_eq_false hall]
      have heq : stAfter = inv n1 := by dsimp only [stAfter, inv]; rw [hfl]
      rw [heq]; exact EvalMProg.condTrue hspN (by rw [hr2N]; exact decide_eq_true hzero) (EvalMProg.skip hspN)
    . have hfl : finalFlag = false := decide_eq_false (fun h => hzero (by rw [h.1]; exact hu2.2))
      have heq : (inv n1).write tRes (boolSym hA false) = stAfter := by
        dsimp only [inv, stAfter]; rw [hfl, setHead_write_ne _ h2R n1 _, setHead_write_ne _ h1R n1 _, write_write_self]
      rw [<- heq]; exact EvalMProg.condFalse hspN (by rw [hr2N]; exact decide_eq_false hzero) (EvalMProg.write hspN)
  have hrw1 := rewind_eval (t := t1) (evalMProg_inSpace htail).2
  have hrw2 := rewind_eval (t := t2) (evalMProg_inSpace hrw1).2
  have hend : (stAfter.setHead t1 0).setHead t2 0 = st.write tRes (boolSym hA finalFlag) := by
    dsimp only [stAfter]
    rw [MState.setHead_comm _ h12, MState.setHead_setHead,
      MState.setHead_comm _ (fun h => h12 h.symm), MState.setHead_setHead]
    have h1 : (st.write tRes (boolSym hA finalFlag)).setHead t1 0 = st.write tRes (boolSym hA finalFlag) := by
      have : (st.write tRes (boolSym hA finalFlag)).heads t1 = 0 := hh1
      rw [<- this, MState.setHead_same]
    rw [h1]; have h2 : (st.write tRes (boolSym hA finalFlag)).heads t2 = 0 := hh2
    rw [<- h2, MState.setHead_same]
  rw [hend] at hrw2; exact EvalMProg.seq hinit (EvalMProg.seq hL (EvalMProg.seq htail (EvalMProg.seq hrw1 hrw2)))

/-- Compares cells `0 .. n - 1` of `t1` and `t2` guided by unary `tLim`, storing `boolSym hA equal` in `tRes`. -/
def eqBounded {k alpha : Nat} (hA : 3 <= alpha) (tLim t1 t2 tRes : Fin k) : MProg k alpha :=
  .seq (.write tRes (boolSym hA true))
    (.seq (forUnary tLim
            (.seq (.branchSym t1 (fun a =>
                    .cond t2 (fun b => decide (a = b)) .skip (.write tRes (boolSym hA false))))
                  (.seq (.move t1 .right) (.move t2 .right))))
          (.seq (rewind t1) (rewind t2)))

/-- `eqBounded` is deterministic. -/
theorem eqBounded_isDet {k alpha : Nat} (hA : 3 <= alpha) (tLim t1 t2 tRes : Fin k) :
    (eqBounded hA tLim t1 t2 tRes).isDet = true := by
  dsimp only [eqBounded, MProg.isDet]
  have hb : (List.finRange alpha).all (fun a =>
      (MProg.cond t2 (fun b => decide (a = b)) .skip (.write tRes (boolSym hA false))).isDet) = true := by
    rw [List.all_eq_true]; intro a _; exact MProg.cond_isDet rfl rfl
  rw [forUnary_isDet (by dsimp only [MProg.isDet]; rw [hb]; rfl), rewind_isDet, rewind_isDet]; rfl

/-- Big-step specification of `eqBounded`. -/
theorem eqBounded_eval {k alpha S n : Nat} (hA : 3 <= alpha) {tLim t1 t2 tRes : Fin k}
    {st : MState k alpha}
    (hL1 : Not (tLim = t1)) (hL2 : Not (tLim = t2)) (hLR : Not (tLim = tRes))
    (h12 : Not (t1 = t2)) (h1R : Not (t1 = tRes)) (h2R : Not (t2 = tRes))
    (hsp : st.InSpace S) (hhL : st.heads tLim = 0) (hh1 : st.heads t1 = 0) (hh2 : st.heads t2 = 0)
    (hn : n < S) (hu : IsUnaryLen (st.tapes tLim) n) :
    EvalMProg S (eqBounded hA tLim t1 t2 tRes) st
      (st.write tRes (boolSym hA (decide (forall i, i < n -> st.tapes t1 i = st.tapes t2 i)))) := by
  let flagAt (i : Nat) : Bool := decide (forall j, j < i -> st.tapes t1 j = st.tapes t2 j)
  let inv (i : Nat) : MState k alpha :=
    (((st.write tRes (boolSym hA (flagAt i))).setHead tLim i).setHead t1 i).setHead t2 i
  have hflStep : forall i, (flagAt i && decide (st.tapes t1 i = st.tapes t2 i)) = flagAt (i + 1) := by
    intro i; dsimp only [flagAt]; by_cases hp : forall j, j < i -> st.tapes t1 j = st.tapes t2 j
    . by_cases hi : st.tapes t1 i = st.tapes t2 i
      . rw [decide_eq_true hp, decide_eq_true hi, decide_eq_true (fun j hj => by
          by_cases hji : j = i
          . rw [hji]; exact hi
          . exact hp j (by omega))]; rfl
      . rw [decide_eq_true hp, decide_eq_false hi, decide_eq_false (fun h => hi (h i (Nat.lt_succ_self i)))]; rfl
    . rw [decide_eq_false hp, Bool.false_and, decide_eq_false (fun h => hp (fun j hj => h j (Nat.lt_succ_of_lt hj)))]
  have hinit : EvalMProg S (.write tRes (boolSym hA true)) st (inv 0) := by
    have hf0 : flagAt 0 = true := decide_eq_true (fun j hj => by omega)
    dsimp only [inv]
    rw [hf0, <- setHead_write_ne st hLR 0 _, <- setHead_write_ne _ h1R 0 _, <- setHead_write_ne _ h2R 0 _]
    have h1 : st.setHead tLim 0 = st := by rw [<- hhL, st.setHead_same tLim]
    have h2 : st.setHead t1 0 = st := by rw [<- hh1, st.setHead_same t1]
    rw [h1, h2, <- hh2, st.setHead_same t2]; exact EvalMProg.write hsp
  have hfor : EvalMProg S (forUnary tLim
      (.seq (.branchSym t1 (fun a => .cond t2 (fun b => decide (a = b)) .skip (.write tRes (boolSym hA false))))
        (.seq (.move t1 .right) (.move t2 .right)))) (inv 0) ((inv n).setHead tLim 0) := by
    refine forUnary_eval (inv := inv) (evalMProg_inSpace hinit).2
      (by dsimp only [inv, MState.setHead]; rw [ite_eq_right hL2, ite_eq_right hL1, ite_eq_left rfl])
      hn (by dsimp only [inv, MState.setHead, MState.write]; rw [ite_eq_right hLR]; exact hu) ?_
    intro i hi hspi hhdi htpi
    have hr1 : (inv i).read t1 = st.tapes t1 i := by
      dsimp only [MState.read, inv, MState.setHead, MState.write]
      rw [ite_eq_right h12, ite_eq_left rfl, ite_eq_right h1R]
    have hr2 : (inv i).read t2 = st.tapes t2 i := by
      dsimp only [MState.read, inv, MState.setHead, MState.write]; rw [ite_eq_left rfl, ite_eq_right h2R]
    have hcmp := eqCellStep_eval hA (t1 := t1) (t2 := t2) (tRes := tRes) (b := flagAt i) hspi h1R h2R (by
      dsimp only [inv, MState.setHead, MState.write]
      rw [ite_eq_left rfl, ite_eq_right (fun h => h2R h.symm), ite_eq_right (fun h => h1R h.symm),
        ite_eq_right (fun h => hLR h.symm), writeTape_self])
    rw [hr1, hr2, hflStep i, setHead_write_ne _ h2R i _, setHead_write_ne _ h1R i _,
      setHead_write_ne _ hLR i _, write_write_self] at hcmp
    have hspM := (evalMProg_inSpace hcmp).2
    have hm1 := EvalMProg.move (t := t1) (mv := .right) hspM (by
      dsimp only [MState.setHead, applyMove]; rw [ite_eq_right h12, ite_eq_left rfl]; omega)
    have hm2 := EvalMProg.move (t := t2) (mv := .right) (evalMProg_inSpace hm1).2 (by
      dsimp only [MState.move, MState.setHead, applyMove]
      rw [ite_eq_right (fun h => h12 h.symm), ite_eq_left rfl]; omega)
    refine Exists.intro _ (And.intro (EvalMProg.seq hcmp (EvalMProg.seq hm1 hm2)) (And.intro ?_ (And.intro ?_ ?_)))
    . dsimp only [MState.move, MState.setHead]
      rw [ite_eq_right hL2, ite_eq_right hL1, ite_eq_right hL2, ite_eq_right hL1, ite_eq_left rfl]
    . dsimp only [MState.move, inv, MState.setHead, MState.write]; rw [ite_eq_right hLR, ite_eq_right hLR]
    . dsimp only [inv, MState.move, MState.setHead, applyMove]; congr 1; funext t'
      by_cases hl : t' = tLim
      . subst hl; simp only [ite_true, ite_eq_right hL1, ite_eq_right hL2]
      . by_cases h1 : t' = t1
        . subst h1; simp only [ite_true, ite_eq_right hl, ite_eq_right h12]
        . by_cases h2 : t' = t2
          . subst h2; simp only [ite_true, ite_eq_right hl, ite_eq_right h1]
          . simp only [ite_eq_right hl, ite_eq_right h1, ite_eq_right h2]
  have hrw1 := rewind_eval (t := t1) (evalMProg_inSpace hfor).2
  have hrw2 := rewind_eval (t := t2) (evalMProg_inSpace hrw1).2
  have hend : (((inv n).setHead tLim 0).setHead t1 0).setHead t2 0 = st.write tRes (boolSym hA (flagAt n)) := by
    dsimp only [inv, MState.setHead]; congr 1; funext t'
    by_cases h2 : t' = t2
    . subst h2; rw [ite_eq_left rfl]; exact hh2.symm
    . by_cases h1 : t' = t1
      . subst h1; rw [ite_eq_right h2, ite_eq_left rfl]; exact hh1.symm
      . by_cases hl : t' = tLim
        . subst hl; rw [ite_eq_right h2, ite_eq_right h1, ite_eq_left rfl]; exact hhL.symm
        . simp only [ite_eq_right h2, ite_eq_right h1, ite_eq_right hl]; rfl
  rw [hend] at hrw2; exact EvalMProg.seq hinit (EvalMProg.seq hfor (EvalMProg.seq hrw1 hrw2))

/-- Advances head `tDst` right by the unary length stored on `tIdx`, rewinding `tIdx` to `0`. -/
def seek1D {k alpha : Nat} (tIdx tDst : Fin k) : MProg k alpha :=
  forUnary tIdx (.move tDst .right)

/-- `seek1D` is deterministic. -/
theorem seek1D_isDet {k alpha : Nat} (tIdx tDst : Fin k) :
    (seek1D (alpha := alpha) tIdx tDst).isDet = true :=
  forUnary_isDet rfl

/-- Big-step specification of `seek1D`. -/
theorem seek1D_eval {k alpha S n : Nat} {tIdx tDst : Fin k} {st : MState k alpha}
    (hne : Not (tIdx = tDst)) (hsp : st.InSpace S)
    (hhI : st.heads tIdx = 0) (hn : n < S) (hu : IsUnaryLen (st.tapes tIdx) n)
    (hBound : st.heads tDst + n < S) :
    EvalMProg S (seek1D tIdx tDst) st (st.setHead tDst (st.heads tDst + n)) := by
  let inv (i : Nat) : MState k alpha := (st.setHead tIdx i).setHead tDst (st.heads tDst + i)
  have hinv0 : inv 0 = st := by
    dsimp only [inv]; rw [Nat.add_zero]
    have h1 : st.setHead tIdx 0 = st := by rw [<- hhI, st.setHead_same tIdx]
    rw [h1, st.setHead_same tDst]
  have hfor : EvalMProg S (seek1D tIdx tDst) (inv 0) ((inv n).setHead tIdx 0) := by
    refine forUnary_eval (inv := inv) (by rw [hinv0]; exact hsp) (by rw [hinv0]; exact hhI)
      hn (by rw [hinv0]; exact hu) ?_
    intro i hi hspi hhdi htpi
    have hm := EvalMProg.move (t := tDst) (mv := .right) hspi (by
      dsimp only [inv, MState.setHead, applyMove]; rw [ite_eq_left rfl]; omega)
    refine Exists.intro _ (And.intro hm (And.intro (by dsimp only [MState.move]; rw [ite_eq_right hne]; exact hhdi)
      (And.intro htpi ?_)))
    dsimp only [inv, MState.move, MState.setHead, applyMove]; congr 1; funext t'
    by_cases hl : t' = tIdx
    . subst hl; simp only [ite_true, ite_eq_right hne]
    . by_cases hd : t' = tDst
      . subst hd; simp only [ite_true, ite_eq_right hl]; omega
      . simp only [ite_eq_right hl, ite_eq_right hd]
  rw [hinv0] at hfor
  have hend : (inv n).setHead tIdx 0 = st.setHead tDst (st.heads tDst + n) := by
    dsimp only [inv, MState.setHead]; congr 1; funext t'
    by_cases hl : t' = tIdx
    . subst hl; rw [ite_eq_left rfl, ite_eq_right hne, hhI]
    . rw [ite_eq_right hl]; by_cases hd : t' = tDst
      . subst hd; simp only [ite_true]
      . simp only [ite_eq_right hd, ite_eq_right hl]
  rw [hend] at hfor; exact hfor

private theorem seekMul_eval {k alpha S row stride : Nat} {tRow tStride tDst : Fin k}
    {st : MState k alpha}
    (hRS : Not (tRow = tStride)) (hRD : Not (tRow = tDst)) (hSD : Not (tStride = tDst))
    (hsp : st.InSpace S) (hhR : st.heads tRow = 0) (hhS : st.heads tStride = 0)
    (hRow : row < S) (hStr : stride < S)
    (huR : IsUnaryLen (st.tapes tRow) row) (huS : IsUnaryLen (st.tapes tStride) stride)
    (hBound : st.heads tDst + row * stride < S) :
    EvalMProg S (forUnary tRow (seek1D tStride tDst)) st
      (st.setHead tDst (st.heads tDst + row * stride)) := by
  let inv (i : Nat) : MState k alpha := (st.setHead tRow i).setHead tDst (st.heads tDst + i * stride)
  have hinv0 : inv 0 = st := by
    dsimp only [inv]; rw [Nat.zero_mul, Nat.add_zero]
    have h1 : st.setHead tRow 0 = st := by rw [<- hhR, st.setHead_same tRow]
    rw [h1, st.setHead_same tDst]
  have hfor : EvalMProg S (forUnary tRow (seek1D tStride tDst)) (inv 0) ((inv row).setHead tRow 0) := by
    refine forUnary_eval (inv := inv) (by rw [hinv0]; exact hsp) (by rw [hinv0]; exact hhR)
      hRow (by rw [hinv0]; exact huR) ?_
    intro i hi hspi hhdi htpi
    have hmul : (i + 1) * stride <= row * stride := Nat.mul_le_mul_right stride hi
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have hs1 := seek1D_eval (S := S) (n := stride) hSD hspi
      (by dsimp only [inv, MState.setHead]; rw [ite_eq_right hSD, ite_eq_right (fun h => hRS h.symm)]; exact hhS)
      hStr huS (by dsimp only [inv, MState.setHead]; rw [ite_eq_left rfl]; omega)
    refine Exists.intro _ (And.intro hs1 (And.intro (by dsimp only [MState.setHead]; rw [ite_eq_right hRD]; exact hhdi)
      (And.intro htpi ?_)))
    dsimp only [inv, MState.move, MState.setHead, applyMove]; congr 1; funext t'
    by_cases hr : t' = tRow
    . subst hr; simp only [ite_true, ite_eq_right hRD]
    . by_cases hd : t' = tDst
      . subst hd; simp only [ite_true, ite_eq_right hr]; rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      . simp only [ite_eq_right hr, ite_eq_right hd]
  rw [hinv0] at hfor
  have hend : (inv row).setHead tRow 0 = st.setHead tDst (st.heads tDst + row * stride) := by
    dsimp only [inv, MState.setHead]; congr 1; funext t'
    by_cases hr : t' = tRow
    . subst hr; rw [ite_eq_left rfl, ite_eq_right hRD, hhR]
    . rw [ite_eq_right hr]; by_cases hd : t' = tDst
      . subst hd; simp only [ite_true]
      . simp only [ite_eq_right hd, ite_eq_right hr]
  rw [hend] at hfor; exact hfor

/-- Advances head `tDst` right by `row * stride + col` using unary tapes `tRow`, `tStride`, `tCol`. -/
def seek2D {k alpha : Nat} (tRow tStride tCol tDst : Fin k) : MProg k alpha :=
  .seq (forUnary tRow (seek1D tStride tDst)) (seek1D tCol tDst)

/-- `seek2D` is deterministic. -/
theorem seek2D_isDet {k alpha : Nat} (tRow tStride tCol tDst : Fin k) :
    (seek2D (alpha := alpha) tRow tStride tCol tDst).isDet = true := by
  dsimp only [seek2D, MProg.isDet]; rw [forUnary_isDet (seek1D_isDet _ _), seek1D_isDet]; rfl

/-- Big-step specification of `seek2D`. -/
theorem seek2D_eval {k alpha S row stride col : Nat} {tRow tStride tCol tDst : Fin k}
    {st : MState k alpha}
    (hRS : Not (tRow = tStride)) (hRD : Not (tRow = tDst))
    (hSD : Not (tStride = tDst)) (hCD : Not (tCol = tDst))
    (hsp : st.InSpace S)
    (hhR : st.heads tRow = 0) (hhS : st.heads tStride = 0) (hhC : st.heads tCol = 0)
    (hRow : row < S) (hStr : stride < S) (hCol : col < S)
    (huR : IsUnaryLen (st.tapes tRow) row) (huS : IsUnaryLen (st.tapes tStride) stride)
    (huC : IsUnaryLen (st.tapes tCol) col)
    (hBound : st.heads tDst + (row * stride + col) < S) :
    EvalMProg S (seek2D tRow tStride tCol tDst) st
      (st.setHead tDst (st.heads tDst + (row * stride + col))) := by
  have hm := seekMul_eval hRS hRD hSD hsp hhR hhS hRow hStr huR huS (by omega)
  have hcol := seek1D_eval (S := S) (n := col) hCD (evalMProg_inSpace hm).2
    (by rw [MState.setHead_heads_ne _ _ hCD]; exact hhC) hCol huC
    (by rw [MState.setHead_heads_self]; omega)
  rw [MState.setHead_heads_self, MState.setHead_setHead, Nat.add_assoc] at hcol
  exact EvalMProg.seq hm hcol

/-- Advances head `tDst` right by `(a * bStride + b) * cStride + c` using unary index/stride tapes. -/
def seek3D {k alpha : Nat} (tA tBStride tB tCStride tC tDst : Fin k) : MProg k alpha :=
  .seq (forUnary tA (forUnary tBStride (seek1D tCStride tDst))) (seek2D tB tCStride tC tDst)

/-- `seek3D` is deterministic. -/
theorem seek3D_isDet {k alpha : Nat} (tA tBStride tB tCStride tC tDst : Fin k) :
    (seek3D (alpha := alpha) tA tBStride tB tCStride tC tDst).isDet = true := by
  dsimp only [seek3D, MProg.isDet]
  rw [forUnary_isDet (forUnary_isDet (seek1D_isDet _ _)), seek2D_isDet]; rfl

/-- Big-step specification of `seek3D`. -/
theorem seek3D_eval {k alpha S a bStride b cStride c : Nat}
    {tA tBStride tB tCStride tC tDst : Fin k} {st : MState k alpha}
    (hAB : Not (tA = tBStride)) (hAC : Not (tA = tCStride)) (hAD : Not (tA = tDst))
    (hBC : Not (tBStride = tCStride)) (hBD : Not (tBStride = tDst))
    (hBbC : Not (tB = tCStride)) (hBbD : Not (tB = tDst))
    (hCD : Not (tCStride = tDst)) (hCcD : Not (tC = tDst))
    (hsp : st.InSpace S)
    (hhA : st.heads tA = 0) (hhBS : st.heads tBStride = 0) (hhB : st.heads tB = 0)
    (hhCS : st.heads tCStride = 0) (hhC : st.heads tC = 0)
    (hA : a < S) (hBS : bStride < S) (hB : b < S) (hCS : cStride < S) (hC : c < S)
    (huA : IsUnaryLen (st.tapes tA) a) (huBS : IsUnaryLen (st.tapes tBStride) bStride)
    (huB : IsUnaryLen (st.tapes tB) b) (huCS : IsUnaryLen (st.tapes tCStride) cStride)
    (huC : IsUnaryLen (st.tapes tC) c)
    (hBound : st.heads tDst + ((a * bStride + b) * cStride + c) < S) :
    EvalMProg S (seek3D tA tBStride tB tCStride tC tDst) st
      (st.setHead tDst (st.heads tDst + ((a * bStride + b) * cStride + c))) := by
  let invA (i : Nat) : MState k alpha := (st.setHead tA i).setHead tDst (st.heads tDst + i * (bStride * cStride))
  have hinvA0 : invA 0 = st := by
    dsimp only [invA]; rw [Nat.zero_mul, Nat.add_zero]
    have h1 : st.setHead tA 0 = st := by rw [<- hhA, st.setHead_same tA]
    rw [h1, st.setHead_same tDst]
  have hforA : EvalMProg S (forUnary tA (forUnary tBStride (seek1D tCStride tDst)))
      (invA 0) ((invA a).setHead tA 0) := by
    refine forUnary_eval (inv := invA) (by rw [hinvA0]; exact hsp) (by rw [hinvA0]; exact hhA)
      hA (by rw [hinvA0]; exact huA) ?_
    intro i hi hspi hhdi htpi
    have hmul : (i + 1) * (bStride * cStride) <= a * (bStride * cStride) := Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have hdist : (a * bStride + b) * cStride = a * (bStride * cStride) + b * cStride := by
      rw [Nat.add_mul, Nat.mul_assoc]
    have hBRun := seekMul_eval hBC hBD hCD hspi
      (by dsimp only [invA, MState.setHead]; rw [ite_eq_right hBD, ite_eq_right (fun h => hAB h.symm)]; exact hhBS)
      (by dsimp only [invA, MState.setHead]; rw [ite_eq_right hCD, ite_eq_right (fun h => hAC h.symm)]; exact hhCS)
      hBS hCS huBS huCS (by dsimp only [invA, MState.setHead]; rw [ite_eq_left rfl]; omega)
    refine Exists.intro _ (And.intro hBRun (And.intro
      (by dsimp only [MState.setHead]; rw [ite_eq_right hAD]; exact hhdi)
      (And.intro htpi ?_)))
    dsimp only [invA, MState.move, MState.setHead, applyMove]; congr 1; funext t'
    by_cases ha : t' = tA
    . subst ha; simp only [ite_true, ite_eq_right hAD]
    . by_cases hd : t' = tDst
      . subst hd; simp only [ite_true, ite_eq_right ha]; rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      . simp only [ite_eq_right ha, ite_eq_right hd]
  rw [hinvA0] at hforA
  have hmidEq : (invA a).setHead tA 0 = st.setHead tDst (st.heads tDst + a * (bStride * cStride)) := by
    dsimp only [invA, MState.setHead]; congr 1; funext t'
    by_cases ha : t' = tA
    . subst ha; rw [ite_eq_left rfl, ite_eq_right hAD, hhA]
    . rw [ite_eq_right ha]; by_cases hd : t' = tDst
      . subst hd; simp only [ite_true]
      . simp only [ite_eq_right hd, ite_eq_right ha]
  rw [hmidEq] at hforA
  have h2d := seek2D_eval (S := S) (row := b) (stride := cStride) (col := c)
    hBbC hBbD hCD hCcD (evalMProg_inSpace hforA).2
    (by rw [MState.setHead_heads_ne _ _ hBbD]; exact hhB)
    (by rw [MState.setHead_heads_ne _ _ hCD]; exact hhCS)
    (by rw [MState.setHead_heads_ne _ _ hCcD]; exact hhC)
    hB hCS hC huB huCS huC
    (by rw [MState.setHead_heads_self]; rw [Nat.add_mul, Nat.mul_assoc] at hBound; omega)
  rw [MState.setHead_heads_self, MState.setHead_setHead] at h2d
  have harith : st.heads tDst + a * (bStride * cStride) + (b * cStride + c) =
      st.heads tDst + ((a * bStride + b) * cStride + c) := by rw [Nat.add_mul, Nat.mul_assoc]; omega
  rw [harith] at h2d; exact EvalMProg.seq hforA h2d

/-! ## Section 3: Base-`B` and Binary Counters -/

/-- Predicate stating that cells `start .. start + w - 1` hold base-`B` digits (`1 .. B`)
    and cell `start + w` is blank (`0`). -/
def IsBaseNumFrom {alpha : Nat} (B : Nat) (f : Nat -> Fin alpha) (start w : Nat) : Prop :=
  (forall i : Nat, i < w -> 1 <= (f (start + i)).val /\ (f (start + i)).val <= B) /\
    (f (start + w)).val = 0

/-- Predicate stating that cells `0 .. w - 1` hold base-`B` digits (`1 .. B`) and cell `w` is blank (`0`). -/
def IsBaseNum {alpha : Nat} (B : Nat) (f : Nat -> Fin alpha) (w : Nat) : Prop :=
  IsBaseNumFrom B f 0 w

/-- Every base-`B` counter tape of width `w` satisfies `IsUnaryLen f w`. -/
theorem IsBaseNum.toUnaryLen {alpha B w : Nat} {f : Nat -> Fin alpha} (h : IsBaseNum B f w) :
    IsUnaryLen f w :=
  And.intro (fun i hi => by have h1 := (h.1 i hi).1; rw [Nat.zero_add] at h1; omega)
    (by have h2 := h.2; rw [Nat.zero_add] at h2; exact h2)

/-- Decodes the little-endian base-`B` natural number stored in cells `start .. start + w - 1`. -/
def baseValFrom {alpha : Nat} (B : Nat) (f : Nat -> Fin alpha) : Nat -> Nat -> Nat
  | _, 0 => 0
  | start, w + 1 => ((f start).val - 1) + B * baseValFrom B f (start + 1) w

/-- Decodes the little-endian base-`B` natural number stored in cells `0 .. w - 1`. -/
def baseVal {alpha : Nat} (B : Nat) (f : Nat -> Fin alpha) (w : Nat) : Nat :=
  baseValFrom B f 0 w

private theorem baseValFrom_congr {alpha B : Nat} {f g : Nat -> Fin alpha} {s w : Nat}
    (h : forall i, i < w -> f (s + i) = g (s + i)) :
    baseValFrom B f s w = baseValFrom B g s w := by
  induction w generalizing s with
  | zero => rfl
  | succ w ih =>
    dsimp only [baseValFrom]
    have h0 : f s = g s := by simpa only [Nat.add_zero] using h 0 (Nat.zero_lt_succ w)
    rw [h0, ih (fun i hi => by
      rw [Nat.add_assoc, Nat.add_comm 1 i, <- Nat.add_assoc]; exact h (i + 1) (Nat.succ_lt_succ hi))]

private theorem baseValFrom_lt {alpha B : Nat} {f : Nat -> Fin alpha} {s w : Nat}
    (hdig : forall i, i < w -> 1 <= (f (s + i)).val /\ (f (s + i)).val <= B) :
    baseValFrom B f s w < B ^ w := by
  induction w generalizing s with
  | zero => dsimp only [baseValFrom]; rw [Nat.pow_zero]; omega
  | succ w ih =>
    dsimp only [baseValFrom]
    have h0 := hdig 0 (Nat.zero_lt_succ w); rw [Nat.add_zero] at h0
    have hrest := ih (s := s + 1) (fun i hi => by
      rw [Nat.add_assoc, Nat.add_comm 1 i, <- Nat.add_assoc]; exact hdig (i + 1) (Nat.succ_lt_succ hi))
    have hmul : B * (baseValFrom B f (s + 1) w + 1) <= B * B ^ w := Nat.mul_le_mul_left B hrest
    rw [Nat.mul_add, Nat.mul_one] at hmul
    rw [Nat.pow_succ, Nat.mul_comm (B ^ w) B]; omega

/-- The decoded value of any `w`-digit base-`B` number is strictly less than `B ^ w`. -/
theorem baseVal_lt {alpha B w : Nat} {f : Nat -> Fin alpha} (h : IsBaseNum B f w) :
    baseVal B f w < B ^ w :=
  baseValFrom_lt h.1

private theorem baseValFrom_eq_zero_iff {alpha B : Nat} {f : Nat -> Fin alpha} {s w : Nat}
    (hB : 1 <= B) (hdig : forall i, i < w -> 1 <= (f (s + i)).val /\ (f (s + i)).val <= B) :
    baseValFrom B f s w = 0 <-> forall i, i < w -> (f (s + i)).val = 1 := by
  induction w generalizing s with
  | zero => dsimp only [baseValFrom]; exact Iff.intro (fun _ _ hi => by omega) (fun _ => rfl)
  | succ w ih =>
    dsimp only [baseValFrom]
    have h0 := hdig 0 (Nat.zero_lt_succ w); rw [Nat.add_zero] at h0
    have hih := ih (s := s + 1) (fun i hi => by
      rw [Nat.add_assoc, Nat.add_comm 1 i, <- Nat.add_assoc]; exact hdig (i + 1) (Nat.succ_lt_succ hi))
    constructor
    . intro hz i hi
      have hbv0 : B * baseValFrom B f (s + 1) w = 0 := by omega
      have hv0 : baseValFrom B f (s + 1) w = 0 := by
        cases Nat.mul_eq_zero.mp hbv0 with | inl hb => omega | inr hv => exact hv
      cases i with
      | zero => rw [Nat.add_zero]; omega
      | succ j =>
        have hstep := hih.mp hv0 j (Nat.lt_of_succ_lt_succ hi)
        rw [Nat.add_assoc, Nat.add_comm 1 j, <- Nat.add_assoc] at hstep; exact hstep
    . intro hall
      have hf0 : (f s).val = 1 := by simpa only [Nat.add_zero] using hall 0 (Nat.zero_lt_succ w)
      have hv0 : baseValFrom B f (s + 1) w = 0 := hih.mpr (fun j hj => by
        rw [Nat.add_assoc, Nat.add_comm 1 j, <- Nat.add_assoc]; exact hall (j + 1) (Nat.succ_lt_succ hj))
      rw [hf0, hv0]; omega

/-- A base-`B` number equals `0` iff all `w` digits hold `1`. -/
theorem baseVal_eq_zero_iff {alpha B w : Nat} {f : Nat -> Fin alpha} (hB : 1 <= B)
    (h : IsBaseNum B f w) :
    baseVal B f w = 0 <-> forall i, i < w -> (f i).val = 1 := by
  simpa only [baseVal, Nat.zero_add] using baseValFrom_eq_zero_iff hB h.1

private theorem baseValFrom_eq_max_iff {alpha B : Nat} {f : Nat -> Fin alpha} {s w : Nat}
    (hB : 1 <= B) (hdig : forall i, i < w -> 1 <= (f (s + i)).val /\ (f (s + i)).val <= B) :
    baseValFrom B f s w + 1 = B ^ w <-> forall i, i < w -> (f (s + i)).val = B := by
  induction w generalizing s with
  | zero => dsimp only [baseValFrom]; rw [Nat.pow_zero]; exact Iff.intro (fun _ _ hi => by omega) (fun _ => rfl)
  | succ w ih =>
    dsimp only [baseValFrom]
    have h0 := hdig 0 (Nat.zero_lt_succ w); rw [Nat.add_zero] at h0
    have hdig' : forall i, i < w -> 1 <= (f (s + 1 + i)).val /\ (f (s + 1 + i)).val <= B := fun i hi => by
      rw [Nat.add_assoc, Nat.add_comm 1 i, <- Nat.add_assoc]; exact hdig (i + 1) (Nat.succ_lt_succ hi)
    have hlt := baseValFrom_lt hdig'
    have hih := ih hdig'
    rw [Nat.pow_succ, Nat.mul_comm (B ^ w) B]
    constructor
    . intro hmax
      have hvmax : baseValFrom B f (s + 1) w + 1 = B ^ w := by
        by_cases hlt' : baseValFrom B f (s + 1) w + 1 < B ^ w
        . have hm : B * (baseValFrom B f (s + 1) w + 1) <= B * (B ^ w - 1) := Nat.mul_le_mul_left B (by omega)
          have hm2 : B * (B ^ w - 1) + B = B * B ^ w := by
            rw [<- Nat.mul_succ]; congr 1; have := Nat.one_le_pow w B hB; omega
          rw [Nat.mul_add, Nat.mul_one] at hm; omega
        . omega
      have hf0 : (f s).val = B := by
        have hmul : B * (baseValFrom B f (s + 1) w + 1) = B * B ^ w := congrArg (fun x => B * x) hvmax
        rw [Nat.mul_add, Nat.mul_one] at hmul; omega
      intro i hi; cases i with
      | zero => rw [Nat.add_zero]; exact hf0
      | succ j =>
        have hstep := hih.mp hvmax j (Nat.lt_of_succ_lt_succ hi)
        rw [Nat.add_assoc, Nat.add_comm 1 j, <- Nat.add_assoc] at hstep; exact hstep
    . intro hall
      have hf0 : (f s).val = B := by simpa only [Nat.add_zero] using hall 0 (Nat.zero_lt_succ w)
      have hvmax : baseValFrom B f (s + 1) w + 1 = B ^ w := hih.mpr (fun j hj => by
        rw [Nat.add_assoc, Nat.add_comm 1 j, <- Nat.add_assoc]; exact hall (j + 1) (Nat.succ_lt_succ hj))
      have hmul : B * (baseValFrom B f (s + 1) w + 1) = B * B ^ w := congrArg (fun x => B * x) hvmax
      rw [Nat.mul_add, Nat.mul_one] at hmul; omega

private theorem baseValFrom_inc_prefix {alpha B : Nat} {f g : Nat -> Fin alpha} {s w k : Nat}
    (hB : 1 <= B) (hk : k < w) (hpre : forall i, i < k -> (f (s + i)).val = B /\ (g (s + i)).val = 1)
    (hat : 1 <= (f (s + k)).val /\ (g (s + k)).val = (f (s + k)).val + 1)
    (htail : forall i, k < i -> i < w -> g (s + i) = f (s + i)) :
    baseValFrom B g s w = baseValFrom B f s w + 1 := by
  induction k generalizing s w with
  | zero =>
    cases w with
    | zero => omega
    | succ w =>
      dsimp only [baseValFrom]; rw [Nat.add_zero] at hat
      have hEq : baseValFrom B g (s + 1) w = baseValFrom B f (s + 1) w :=
        baseValFrom_congr (fun i hi => by
          rw [Nat.add_assoc, Nat.add_comm 1 i, <- Nat.add_assoc]
          exact htail (i + 1) (Nat.zero_lt_succ i) (Nat.succ_lt_succ hi))
      rw [hEq]; omega
  | succ k ih =>
    cases w with
    | zero => omega
    | succ w =>
      dsimp only [baseValFrom]
      have h0 := hpre 0 (Nat.zero_lt_succ k); rw [Nat.add_zero] at h0
      have hsub := ih (s := s + 1) (w := w) (Nat.lt_of_succ_lt_succ hk)
        (fun i hi => by
          rw [Nat.add_assoc, Nat.add_comm 1 i, <- Nat.add_assoc]; exact hpre (i + 1) (Nat.succ_lt_succ hi))
        (by rw [Nat.add_assoc, Nat.add_comm 1 k, <- Nat.add_assoc]; exact hat)
        (fun i hi1 hi2 => by
          rw [Nat.add_assoc, Nat.add_comm 1 i, <- Nat.add_assoc]
          exact htail (i + 1) (Nat.succ_lt_succ hi1) (Nat.succ_lt_succ hi2))
      rw [h0.1, h0.2, hsub, Nat.mul_add, Nat.mul_one]; omega

/-- Two `w`-digit base-`B` numbers with equal decoded value agree on all cells `0 .. w - 1`. -/
theorem baseVal_inj {alpha B w : Nat} {f g : Nat -> Fin alpha}
    (hf : IsBaseNum B f w) (hg : IsBaseNum B g w) (heq : baseVal B f w = baseVal B g w) :
    forall i : Nat, i < w -> f i = g i := by
  have haux : forall (w s : Nat),
      (forall i, i < w -> 1 <= (f (s + i)).val /\ (f (s + i)).val <= B) ->
      (forall i, i < w -> 1 <= (g (s + i)).val /\ (g (s + i)).val <= B) ->
      baseValFrom B f s w = baseValFrom B g s w ->
      forall i, i < w -> f (s + i) = g (s + i) := by
    intro w; induction w with
    | zero => intro _ _ _ _ i hi; omega
    | succ w ih =>
      intro s hfs hgs heqs; dsimp only [baseValFrom] at heqs
      have hf0 := hfs 0 (Nat.zero_lt_succ w); rw [Nat.add_zero] at hf0
      have hg0 := hgs 0 (Nat.zero_lt_succ w); rw [Nat.add_zero] at hg0
      have hvEq : baseValFrom B f (s + 1) w = baseValFrom B g (s + 1) w := by
        by_cases hlt : baseValFrom B f (s + 1) w < baseValFrom B g (s + 1) w
        . have hm : B * (baseValFrom B f (s + 1) w + 1) <= B * baseValFrom B g (s + 1) w := Nat.mul_le_mul_left B hlt
          rw [Nat.mul_add, Nat.mul_one] at hm; omega
        . by_cases hgt : baseValFrom B g (s + 1) w < baseValFrom B f (s + 1) w
          . have hm : B * (baseValFrom B g (s + 1) w + 1) <= B * baseValFrom B f (s + 1) w := Nat.mul_le_mul_left B hgt
            rw [Nat.mul_add, Nat.mul_one] at hm; omega
          . omega
      have hd0 : f s = g s := Fin.ext (by rw [hvEq] at heqs; omega)
      have hrest := ih (s + 1)
        (fun i hi => by rw [Nat.add_assoc, Nat.add_comm 1 i, <- Nat.add_assoc]; exact hfs (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi => by rw [Nat.add_assoc, Nat.add_comm 1 i, <- Nat.add_assoc]; exact hgs (i + 1) (Nat.succ_lt_succ hi))
        hvEq
      intro i hi; cases i with
      | zero => rw [Nat.add_zero]; exact hd0
      | succ j =>
        have hr := hrest j (Nat.lt_of_succ_lt_succ hi)
        rw [Nat.add_assoc, Nat.add_comm 1 j, <- Nat.add_assoc] at hr; exact hr
  intro i hi; simpa only [Nat.zero_add] using haux w 0 hf.1 hg.1 heq i hi

private theorem firstNe_exists {alpha : Nat} (f : Nat -> Fin alpha) (target w : Nat) :
    (exists k, k < w /\ (forall i, i < k -> (f i).val = target) /\ Not ((f k).val = target)) \/
    (forall i, i < w -> (f i).val = target) := by
  induction w with
  | zero => exact Or.inr (fun i hi => by omega)
  | succ w ih =>
    cases ih with
    | inl h => cases h with | intro k hk => exact Or.inl (Exists.intro k (And.intro (Nat.lt_succ_of_lt hk.1) hk.2))
    | inr hall =>
      by_cases hlast : (f w).val = target
      . exact Or.inr (fun i hi => by
          by_cases he : i = w
          . rw [he]; exact hlast
          . exact hall i (by omega))
      . exact Or.inl (Exists.intro w (And.intro (Nat.lt_succ_self w) (And.intro hall hlast)))

private theorem finishScan_eq {k alpha : Nat} (st : MState k alpha) {t tFlag : Fin k}
    (hne : Not (t = tFlag)) (hh : st.heads t = 0) (pos : Nat) (f : Nat -> Fin alpha) (v : Fin alpha) :
    (((st.setHead t pos).setTape t f).write tFlag v).setHead t 0 = (st.setTape t f).write tFlag v := by
  dsimp only [MState.setHead, MState.setTape, MState.write]; congr 1
  . funext t'; by_cases he : t' = t
    . subst he; rw [ite_eq_left rfl, hh]
    . rw [ite_eq_right he, ite_eq_right he]
  . funext t'; by_cases hf : t' = tFlag
    . subst hf; have hne' : Not (t' = t) := fun h => hne h.symm
      simp only [ite_true, ite_eq_right hne']
    . simp only [ite_eq_right hf]

private theorem finishScan_write_eq {k alpha : Nat} (st : MState k alpha) {t tFlag : Fin k}
    (hne : Not (t = tFlag)) (hh : st.heads t = 0) (pos : Nat) (f : Nat -> Fin alpha)
    (vt vf : Fin alpha) :
    ((((st.setHead t pos).setTape t f).write t vt).write tFlag vf).setHead t 0 =
      (st.setTape t (writeTape f pos vt)).write tFlag vf := by
  have h1 : ((st.setHead t pos).setTape t f).write t vt =
      (st.setHead t pos).setTape t (writeTape f pos vt) := by
    dsimp only [MState.write, MState.setTape, MState.setHead]; congr 1
    funext t'; by_cases he : t' = t
    . subst he; simp only [ite_true]
    . simp only [ite_eq_right he]
  rw [h1]; exact finishScan_eq st hne hh pos (writeTape f pos vt) vf

/-- Initializes tape `tDst` to the `w`-digit base-`B` number `0` (all `1`s followed by `0`)
    guided by unary length tape `tLen`, rewinding both heads to `0`. -/
def writeBaseZero {k alpha : Nat} (hA : 3 <= alpha) (tLen tDst : Fin k) : MProg k alpha :=
  .seq (forUnary tLen (.modify tDst (fun _ => Fin.mk 1 (by omega)) (fun _ => .right)))
    (.seq (.write tDst (Fin.mk 0 (by omega))) (rewind tDst))

/-- `writeBaseZero` is deterministic. -/
theorem writeBaseZero_isDet {k alpha : Nat} (hA : 3 <= alpha) (tLen tDst : Fin k) :
    (writeBaseZero hA tLen tDst).isDet = true := by
  dsimp only [writeBaseZero, MProg.isDet, MProg.write]; rw [forUnary_isDet rfl, rewind_isDet]; rfl

/-- Big-step specification of `writeBaseZero`. -/
theorem writeBaseZero_eval {k alpha S w : Nat} (hA : 3 <= alpha) {tLen tDst : Fin k}
    {st : MState k alpha} (hne : Not (tLen = tDst)) (hsp : st.InSpace S)
    (hhL : st.heads tLen = 0) (hhD : st.heads tDst = 0) (hw : w < S)
    (hu : IsUnaryLen (st.tapes tLen) w) :
    EvalMProg S (writeBaseZero hA tLen tDst) st
      (st.setTape tDst (fun i =>
        if i < w then Fin.mk 1 (by omega) else if i = w then Fin.mk 0 (by omega) else st.tapes tDst i)) := by
  have hfor := forUnaryFillFrom_eval (val := Fin.mk 1 (by omega)) hne hsp hhL hw (by rw [hhD]; omega) hu
  have hwr := EvalMProg.write (t := tDst) (v := Fin.mk 0 (by omega)) (evalMProg_inSpace hfor).2
  have hrew := rewind_eval (t := tDst) (evalMProg_inSpace hwr).2
  have hend : (((st.setHead tDst (st.heads tDst + w)).setTape tDst
      (fun i => if st.heads tDst <= i /\ i < st.heads tDst + w then Fin.mk 1 (by omega) else st.tapes tDst i)).write
      tDst (Fin.mk 0 (by omega))).setHead tDst 0 =
      st.setTape tDst (fun i =>
        if i < w then Fin.mk 1 (by omega) else if i = w then Fin.mk 0 (by omega) else st.tapes tDst i) := by
    dsimp only [MState.write, MState.setHead, MState.setTape]; congr 1
    . funext t'; by_cases hd : t' = tDst
      . subst hd; rw [ite_eq_left rfl, hhD]
      . rw [ite_eq_right hd, ite_eq_right hd]
    . funext t'; by_cases hd : t' = tDst
      . subst hd; simp only [ite_true]; rw [hhD, Nat.zero_add]; funext i; by_cases hi : i = w
        . rw [hi, writeTape_self, ite_eq_right (Nat.lt_irrefl w), ite_eq_left rfl]
        . rw [writeTape_ne _ _ hi]; by_cases hlt : i < w
          . rw [ite_eq_left (And.intro (Nat.zero_le i) hlt), ite_eq_left hlt]
          . rw [ite_eq_right (fun h => hlt h.2), ite_eq_right hlt, ite_eq_right hi]
      . simp only [ite_eq_right hd]
  rw [hend] at hrew; exact EvalMProg.seq hfor (EvalMProg.seq hwr hrew)

/-- The tape produced by `writeBaseZero` is a valid `w`-digit base-`B` number with value `0`. -/
theorem isBaseNum_writeBaseZero {alpha B w : Nat} (hA : 3 <= alpha) (hB : 1 <= B)
    (f : Nat -> Fin alpha) :
    let f' := fun i => if i < w then Fin.mk 1 (by omega) else if i = w then Fin.mk 0 (by omega) else f i
    IsBaseNum B f' w /\ baseVal B f' w = 0 := by
  let f' := fun i => if i < w then Fin.mk 1 (by omega) else if i = w then Fin.mk 0 (by omega) else f i
  have hnum : IsBaseNum B f' w := And.intro
    (fun i hi => by dsimp only [f']; rw [Nat.zero_add, ite_eq_left hi]; exact And.intro (Nat.le_refl 1) hB)
    (by dsimp only [f']; rw [Nat.zero_add, ite_eq_right (Nat.lt_irrefl w), ite_eq_left rfl])
  exact And.intro hnum ((baseVal_eq_zero_iff hB hnum).mpr (fun i hi => by
    dsimp only [f']; rw [ite_eq_left hi]))

/-- Increments a little-endian base-`B` counter on `t`, storing the overflow flag in `tOv` and rewinding `t`. -/
def incBase {k alpha : Nat} (B : Nat) (hA : 3 <= alpha) (t tOv : Fin k) : MProg k alpha :=
  .seq (.whileSym t (fun a => decide (a.val = B))
          (.modify t (fun _ => Fin.mk 1 (by omega)) (fun _ => .right)))
    (.seq (.cond t (fun a => decide (a.val = 0))
            (.write tOv (boolSym hA true))
            (.seq (mapCell t (fun a => if h : a.val + 1 < alpha then Fin.mk (a.val + 1) h else a))
                  (.write tOv (boolSym hA false))))
          (rewind t))

/-- `incBase` is deterministic. -/
theorem incBase_isDet {k alpha : Nat} (B : Nat) (hA : 3 <= alpha) (t tOv : Fin k) :
    (incBase B hA t tOv).isDet = true := by
  dsimp only [incBase, MProg.isDet]
  rw [MProg.cond_isDet rfl (by dsimp only [MProg.isDet, MProg.write]; rw [mapCell_isDet]; rfl),
      rewind_isDet]; rfl

/-- Big-step specification of `incBase`: increments modulo `B ^ w` and reports overflow in `tOv`. -/
theorem incBase_eval {k alpha S B w : Nat} (hA : 3 <= alpha) (hB : 1 <= B) (hBA : B + 1 <= alpha)
    {t tOv : Fin k} {st : MState k alpha}
    (hne : Not (t = tOv)) (hsp : st.InSpace S) (hh : st.heads t = 0) (hw : w < S)
    (hnum : IsBaseNum B (st.tapes t) w) :
    exists f' : Nat -> Fin alpha,
      EvalMProg S (incBase B hA t tOv) st
        ((st.setTape t f').write tOv (boolSym hA (decide (baseVal B (st.tapes t) w + 1 = B ^ w)))) /\
      IsBaseNum B f' w /\ (forall i, w <= i -> f' i = st.tapes t i) /\
      (if baseVal B (st.tapes t) w + 1 = B ^ w then baseVal B f' w = 0
       else baseVal B f' w = baseVal B (st.tapes t) w + 1) := by
  cases firstNe_exists (st.tapes t) B w with
  | inr hall =>
    have hz : (st.tapes t w).val = 0 := by have := hnum.2; rw [Nat.zero_add] at this; exact this
    have hscan := whileStepRight_eval (pred := fun a => decide (a.val = B)) (wf := fun _ => Fin.mk 1 (by omega))
      hsp hh hw (fun i hi => decide_eq_true (hall i hi)) (decide_eq_false (by omega))
    have hsp1 := (evalMProg_inSpace hscan).2
    let f' := fun i => if i < w then Fin.mk 1 (by omega) else st.tapes t i
    have hread : ((st.setHead t w).setTape t f').read t = st.tapes t w := by
      dsimp only [MState.read, MState.setTape, MState.setHead, f']
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (Nat.lt_irrefl w)]
    have hcond := EvalMProg.condTrue (pred := fun a => decide (a.val = 0))
      (pF := .seq (mapCell t (fun a => if h : a.val + 1 < alpha then Fin.mk (a.val + 1) h else a))
        (.write tOv (boolSym hA false)))
      hsp1 (by rw [hread]; exact decide_eq_true hz) (EvalMProg.write (t := tOv) (v := boolSym hA true) hsp1)
    have hrew := rewind_eval (t := t) (evalMProg_inSpace hcond).2
    rw [finishScan_eq st hne hh w f' (boolSym hA true)] at hrew
    have hmax : baseVal B (st.tapes t) w + 1 = B ^ w :=
      (baseValFrom_eq_max_iff hB hnum.1).mpr (fun i hi => by rw [Nat.zero_add]; exact hall i hi)
    have hnum' : IsBaseNum B f' w := And.intro
      (fun i hi => by dsimp only [f']; rw [Nat.zero_add, ite_eq_left hi]; exact And.intro (Nat.le_refl 1) hB)
      (by dsimp only [f']; rw [Nat.zero_add, ite_eq_right (Nat.lt_irrefl w)]; exact hz)
    refine Exists.intro f' (And.intro ?_ (And.intro hnum' (And.intro (fun i hi => ite_eq_right (by omega)) ?_)))
    . rw [decide_eq_true hmax]; exact EvalMProg.seq hscan (EvalMProg.seq hcond hrew)
    . rw [ite_eq_left hmax]
      exact (baseVal_eq_zero_iff hB hnum').mpr (fun i hi => by dsimp only [f']; rw [ite_eq_left hi])
  | inl hex =>
    cases hex with | intro idx hidx =>
    have hscan := whileStepRight_eval (pred := fun a => decide (a.val = B)) (wf := fun _ => Fin.mk 1 (by omega))
      hsp hh (Nat.lt_trans hidx.1 hw) (fun i hi => decide_eq_true (hidx.2.1 i hi)) (decide_eq_false hidx.2.2)
    have hsp1 := (evalMProg_inSpace hscan).2
    let f1 := fun i => if i < idx then Fin.mk 1 (by omega) else st.tapes t i
    have hread : ((st.setHead t idx).setTape t f1).read t = st.tapes t idx := by
      dsimp only [MState.read, MState.setTape, MState.setHead, f1]
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (Nat.lt_irrefl idx)]
    have hdigK := hnum.1 idx hidx.1; rw [Nat.zero_add] at hdigK
    have hltA : (st.tapes t idx).val + 1 < alpha := by omega
    let stepFn : Fin alpha -> Fin alpha := fun a => if h : a.val + 1 < alpha then Fin.mk (a.val + 1) h else a
    have hm := mapCell_eval (t := t) (f := stepFn) hsp1
    have hwr := EvalMProg.write (t := tOv) (v := boolSym hA false) (evalMProg_inSpace hm).2
    have hcond := EvalMProg.condFalse (pred := fun a => decide (a.val = 0))
      (pT := .write tOv (boolSym hA true)) hsp1
      (by rw [hread]; exact decide_eq_false (by omega)) (EvalMProg.seq hm hwr)
    have hstepVal : stepFn (st.tapes t idx) = Fin.mk ((st.tapes t idx).val + 1) hltA := by
      dsimp only [stepFn]; exact dite_left hltA
    rw [hread, hstepVal] at hcond
    have hrew := rewind_eval (t := t) (evalMProg_inSpace hcond).2
    rw [finishScan_write_eq st hne hh idx f1 _ (boolSym hA false)] at hrew
    let f' := writeTape f1 idx (Fin.mk ((st.tapes t idx).val + 1) hltA)
    have hnmax : Not (baseVal B (st.tapes t) w + 1 = B ^ w) := fun hm =>
      hidx.2.2 (by have h := (baseValFrom_eq_max_iff hB hnum.1).mp hm idx hidx.1; rw [Nat.zero_add] at h; exact h)
    have hnum' : IsBaseNum B f' w := And.intro
      (fun i hi => by
        rw [Nat.zero_add]; dsimp only [f']; by_cases he : i = idx
        . rw [he, writeTape_self]; dsimp only []; have := hidx.2.2; omega
        . rw [writeTape_ne _ _ he]; dsimp only [f1]; by_cases hlt : i < idx
          . rw [ite_eq_left hlt]; exact And.intro (Nat.le_refl 1) hB
          . rw [ite_eq_right hlt]; have hd := hnum.1 i hi; rw [Nat.zero_add] at hd; exact hd)
      (by
        rw [Nat.zero_add]; dsimp only [f']; rw [writeTape_ne _ _ (by omega)]; dsimp only [f1]
        rw [ite_eq_right (by omega)]; have hz := hnum.2; rw [Nat.zero_add] at hz; exact hz)
    refine Exists.intro f' (And.intro ?_ (And.intro hnum' (And.intro ?_ ?_)))
    . rw [decide_eq_false hnmax]; exact EvalMProg.seq hscan (EvalMProg.seq hcond hrew)
    . intro i hi; dsimp only [f']; rw [writeTape_ne _ _ (by omega)]; dsimp only [f1]; exact ite_eq_right (by omega)
    . rw [ite_eq_right hnmax]
      exact baseValFrom_inc_prefix hB hidx.1
        (fun i hi => by
          rw [Nat.zero_add]; dsimp only [f']; rw [writeTape_ne _ _ (by omega)]; dsimp only [f1]; rw [ite_eq_left hi]
          exact And.intro (hidx.2.1 i hi) rfl)
        (by rw [Nat.zero_add]; dsimp only [f']; rw [writeTape_self]; exact And.intro hdigK.1 rfl)
        (fun i hi1 _ => by
          rw [Nat.zero_add]; dsimp only [f']; rw [writeTape_ne _ _ (by omega)]
          dsimp only [f1]; exact ite_eq_right (by omega))

/-- Increments a little-endian binary counter (`B = 2`) on `t`, storing overflow in `tOv`. -/
def incBinary {k alpha : Nat} (hA : 3 <= alpha) (t tOv : Fin k) : MProg k alpha :=
  incBase 2 hA t tOv

/-- `incBinary` is deterministic. -/
theorem incBinary_isDet {k alpha : Nat} (hA : 3 <= alpha) (t tOv : Fin k) :
    (incBinary hA t tOv).isDet = true := incBase_isDet 2 hA t tOv

/-- Big-step specification of `incBinary`. -/
theorem incBinary_eval {k alpha S w : Nat} (hA : 3 <= alpha) {t tOv : Fin k} {st : MState k alpha}
    (hne : Not (t = tOv)) (hsp : st.InSpace S) (hh : st.heads t = 0) (hw : w < S)
    (hnum : IsBaseNum 2 (st.tapes t) w) :
    exists f' : Nat -> Fin alpha,
      EvalMProg S (incBinary hA t tOv) st
        ((st.setTape t f').write tOv (boolSym hA (decide (baseVal 2 (st.tapes t) w + 1 = 2 ^ w)))) /\
      IsBaseNum 2 f' w /\ (forall i, w <= i -> f' i = st.tapes t i) /\
      (if baseVal 2 (st.tapes t) w + 1 = 2 ^ w then baseVal 2 f' w = 0
       else baseVal 2 f' w = baseVal 2 (st.tapes t) w + 1) :=
  incBase_eval hA (by omega) (by omega) hne hsp hh hw hnum

/-- Decrements a little-endian base-`B` counter on `t`, storing the underflow flag in `tUnder` and rewinding `t`. -/
def decBase {k alpha : Nat} (B : Nat) (hA : 3 <= alpha) (hBA : B + 1 <= alpha)
    (t tUnder : Fin k) : MProg k alpha :=
  .seq (.whileSym t (fun a => decide (a.val = 1))
          (.modify t (fun _ => Fin.mk B (by omega)) (fun _ => .right)))
    (.seq (.cond t (fun a => decide (a.val = 0))
            (.write tUnder (boolSym hA true))
            (.seq (mapCell t (fun a => Fin.mk (a.val - 1) (by omega)))
                  (.write tUnder (boolSym hA false))))
          (rewind t))

/-- `decBase` is deterministic. -/
theorem decBase_isDet {k alpha : Nat} (B : Nat) (hA : 3 <= alpha)
    (hBA : B + 1 <= alpha) (t tUnder : Fin k) : (decBase B hA hBA t tUnder).isDet = true := by
  dsimp only [decBase, MProg.isDet]
  rw [MProg.cond_isDet rfl (by dsimp only [MProg.isDet, MProg.write]; rw [mapCell_isDet]; rfl),
      rewind_isDet]; rfl

/-- Big-step specification of `decBase`: decrements modulo `B ^ w` and reports underflow in `tUnder`. -/
theorem decBase_eval {k alpha S B w : Nat} (hA : 3 <= alpha) (hB : 1 <= B) (hBA : B + 1 <= alpha)
    {t tUnder : Fin k} {st : MState k alpha}
    (hne : Not (t = tUnder)) (hsp : st.InSpace S) (hh : st.heads t = 0) (hw : w < S)
    (hnum : IsBaseNum B (st.tapes t) w) :
    exists f' : Nat -> Fin alpha,
      EvalMProg S (decBase B hA hBA t tUnder) st
        ((st.setTape t f').write tUnder (boolSym hA (decide (baseVal B (st.tapes t) w = 0)))) /\
      IsBaseNum B f' w /\ (forall i, w <= i -> f' i = st.tapes t i) /\
      (if baseVal B (st.tapes t) w = 0 then baseVal B f' w + 1 = B ^ w
       else baseVal B f' w + 1 = baseVal B (st.tapes t) w) := by
  cases firstNe_exists (st.tapes t) 1 w with
  | inr hall =>
    have hz : (st.tapes t w).val = 0 := by have := hnum.2; rw [Nat.zero_add] at this; exact this
    have hscan := whileStepRight_eval (pred := fun a => decide (a.val = 1)) (wf := fun _ => Fin.mk B (by omega))
      hsp hh hw (fun i hi => decide_eq_true (hall i hi)) (decide_eq_false (by omega))
    have hsp1 := (evalMProg_inSpace hscan).2
    let f' := fun i => if i < w then Fin.mk B (by omega) else st.tapes t i
    have hread : ((st.setHead t w).setTape t f').read t = st.tapes t w := by
      dsimp only [MState.read, MState.setTape, MState.setHead, f']
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (Nat.lt_irrefl w)]
    have hcond := EvalMProg.condTrue (pred := fun a => decide (a.val = 0))
      (pF := .seq (mapCell t (fun a => Fin.mk (a.val - 1) (by omega))) (.write tUnder (boolSym hA false)))
      hsp1 (by rw [hread]; exact decide_eq_true hz) (EvalMProg.write (t := tUnder) (v := boolSym hA true) hsp1)
    have hrew := rewind_eval (t := t) (evalMProg_inSpace hcond).2
    rw [finishScan_eq st hne hh w f' (boolSym hA true)] at hrew
    have hzero : baseVal B (st.tapes t) w = 0 := (baseVal_eq_zero_iff hB hnum).mpr hall
    have hnum' : IsBaseNum B f' w := And.intro
      (fun i hi => by dsimp only [f']; rw [Nat.zero_add, ite_eq_left hi]; exact And.intro hB (Nat.le_refl B))
      (by dsimp only [f']; rw [Nat.zero_add, ite_eq_right (Nat.lt_irrefl w)]; exact hz)
    refine Exists.intro f' (And.intro ?_ (And.intro hnum' (And.intro (fun i hi => ite_eq_right (by omega)) ?_)))
    . rw [decide_eq_true hzero]; exact EvalMProg.seq hscan (EvalMProg.seq hcond hrew)
    . rw [ite_eq_left hzero]
      exact (baseValFrom_eq_max_iff hB hnum'.1).mpr (fun i hi => by dsimp only [f']; rw [Nat.zero_add, ite_eq_left hi])
  | inl hex =>
    cases hex with | intro idx hidx =>
    have hscan := whileStepRight_eval (pred := fun a => decide (a.val = 1)) (wf := fun _ => Fin.mk B (by omega))
      hsp hh (Nat.lt_trans hidx.1 hw) (fun i hi => decide_eq_true (hidx.2.1 i hi)) (decide_eq_false hidx.2.2)
    have hsp1 := (evalMProg_inSpace hscan).2
    let f1 := fun i => if i < idx then Fin.mk B (by omega) else st.tapes t i
    have hread : ((st.setHead t idx).setTape t f1).read t = st.tapes t idx := by
      dsimp only [MState.read, MState.setTape, MState.setHead, f1]
      rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_right (Nat.lt_irrefl idx)]
    have hdigK := hnum.1 idx hidx.1; rw [Nat.zero_add] at hdigK
    have hge2 : 2 <= (st.tapes t idx).val := by have := hidx.2.2; omega
    have hm := mapCell_eval (t := t) (f := fun a => Fin.mk (a.val - 1) (by omega)) hsp1
    have hwr := EvalMProg.write (t := tUnder) (v := boolSym hA false) (evalMProg_inSpace hm).2
    have hcond := EvalMProg.condFalse (pred := fun a => decide (a.val = 0))
      (pT := .write tUnder (boolSym hA true)) hsp1
      (by rw [hread]; exact decide_eq_false (by omega)) (EvalMProg.seq hm hwr)
    rw [hread] at hcond
    have hrew := rewind_eval (t := t) (evalMProg_inSpace hcond).2
    rw [finishScan_write_eq st hne hh idx f1 _ (boolSym hA false)] at hrew
    let f' := writeTape f1 idx (Fin.mk ((st.tapes t idx).val - 1) (by omega))
    have hnzero : Not (baseVal B (st.tapes t) w = 0) := fun hz =>
      hidx.2.2 ((baseVal_eq_zero_iff hB hnum).mp hz idx hidx.1)
    have hnum' : IsBaseNum B f' w := And.intro
      (fun i hi => by
        rw [Nat.zero_add]; dsimp only [f']; by_cases he : i = idx
        . rw [he, writeTape_self]; dsimp only []; omega
        . rw [writeTape_ne _ _ he]; dsimp only [f1]; by_cases hlt : i < idx
          . rw [ite_eq_left hlt]; exact And.intro hB (Nat.le_refl B)
          . rw [ite_eq_right hlt]; have hd := hnum.1 i hi; rw [Nat.zero_add] at hd; exact hd)
      (by
        rw [Nat.zero_add]; dsimp only [f']; rw [writeTape_ne _ _ (by omega)]; dsimp only [f1]
        rw [ite_eq_right (by omega)]; have hz := hnum.2; rw [Nat.zero_add] at hz; exact hz)
    refine Exists.intro f' (And.intro ?_ (And.intro hnum' (And.intro ?_ ?_)))
    . rw [decide_eq_false hnzero]; exact EvalMProg.seq hscan (EvalMProg.seq hcond hrew)
    . intro i hi; dsimp only [f']; rw [writeTape_ne _ _ (by omega)]; dsimp only [f1]; exact ite_eq_right (by omega)
    . rw [ite_eq_right hnzero]
      exact (baseValFrom_inc_prefix hB hidx.1
        (fun i hi => by
          rw [Nat.zero_add]; dsimp only [f']; rw [writeTape_ne _ _ (by omega)]; dsimp only [f1]; rw [ite_eq_left hi]
          exact And.intro rfl (hidx.2.1 i hi))
        (by rw [Nat.zero_add]; dsimp only [f']; rw [writeTape_self]; dsimp only []; omega)
        (fun i hi1 _ => by
          rw [Nat.zero_add]; dsimp only [f']; rw [writeTape_ne _ _ (by omega)]; dsimp only [f1]
          exact (ite_eq_right (by omega)).symm)).symm

/-- Decrements a little-endian binary counter (`B = 2`) on `t`, storing underflow in `tUnder`. -/
def decBinary {k alpha : Nat} (hA : 3 <= alpha) (t tUnder : Fin k) : MProg k alpha :=
  decBase 2 hA (by omega) t tUnder

/-- `decBinary` is deterministic. -/
theorem decBinary_isDet {k alpha : Nat} (hA : 3 <= alpha) (t tUnder : Fin k) :
    (decBinary hA t tUnder).isDet = true := decBase_isDet 2 hA (by omega) t tUnder

/-- Big-step specification of `decBinary`. -/
theorem decBinary_eval {k alpha S w : Nat} (hA : 3 <= alpha) {t tUnder : Fin k} {st : MState k alpha}
    (hne : Not (t = tUnder)) (hsp : st.InSpace S) (hh : st.heads t = 0) (hw : w < S)
    (hnum : IsBaseNum 2 (st.tapes t) w) :
    exists f' : Nat -> Fin alpha,
      EvalMProg S (decBinary hA t tUnder) st
        ((st.setTape t f').write tUnder (boolSym hA (decide (baseVal 2 (st.tapes t) w = 0)))) /\
      IsBaseNum 2 f' w /\ (forall i, w <= i -> f' i = st.tapes t i) /\
      (if baseVal 2 (st.tapes t) w = 0 then baseVal 2 f' w + 1 = 2 ^ w
       else baseVal 2 f' w + 1 = baseVal 2 (st.tapes t) w) :=
  decBase_eval hA (by omega) (by omega) hne hsp hh hw hnum

/-- Tests whether a base-`B` counter on `t` equals `0`, storing `boolSym hA isZero` in `tRes` and rewinding `t`. -/
def isZeroBase {k alpha : Nat} (hA : 3 <= alpha) (t tRes : Fin k) : MProg k alpha :=
  .seq (.whileSym t (fun a => decide (a.val = 1)) (.move t .right))
    (.seq (.cond t (fun a => decide (a.val = 0))
            (.write tRes (boolSym hA true))
            (.write tRes (boolSym hA false)))
          (rewind t))

/-- `isZeroBase` is deterministic. -/
theorem isZeroBase_isDet {k alpha : Nat} (hA : 3 <= alpha) (t tRes : Fin k) :
    (isZeroBase hA t tRes).isDet = true := by
  dsimp only [isZeroBase, MProg.isDet, MProg.move]; rw [MProg.cond_isDet rfl rfl, rewind_isDet]; rfl

/-- Big-step specification of `isZeroBase`. -/
theorem isZeroBase_eval {k alpha S B w : Nat} (hA : 3 <= alpha) (hB : 1 <= B)
    {t tRes : Fin k} {st : MState k alpha}
    (hne : Not (t = tRes)) (hsp : st.InSpace S) (hh : st.heads t = 0) (hw : w < S)
    (hnum : IsBaseNum B (st.tapes t) w) :
    EvalMProg S (isZeroBase hA t tRes) st
      (st.write tRes (boolSym hA (decide (baseVal B (st.tapes t) w = 0)))) := by
  have htpId : forall b, (fun i => if i < b then st.tapes t i else st.tapes t i) = st.tapes t := by
    intro b; funext i; by_cases h : i < b
    . exact ite_eq_left h
    . exact ite_eq_right h
  cases firstNe_exists (st.tapes t) 1 w with
  | inr hall =>
    have hz : (st.tapes t w).val = 0 := by have := hnum.2; rw [Nat.zero_add] at this; exact this
    have hscan := whileStepRight_eval (pred := fun a => decide (a.val = 1)) (wf := fun a => a)
      hsp hh hw (fun i hi => decide_eq_true (hall i hi)) (decide_eq_false (by omega))
    rw [htpId] at hscan
    have hsp1 := (evalMProg_inSpace hscan).2
    have hread : ((st.setHead t w).setTape t (st.tapes t)).read t = st.tapes t w := by
      dsimp only [MState.read, MState.setTape, MState.setHead]; rw [ite_eq_left rfl, ite_eq_left rfl]
    have hcond := EvalMProg.condTrue (pred := fun a => decide (a.val = 0))
      (pF := .write tRes (boolSym hA false)) hsp1
      (by rw [hread]; exact decide_eq_true hz) (EvalMProg.write (t := tRes) (v := boolSym hA true) hsp1)
    have hrew := rewind_eval (t := t) (evalMProg_inSpace hcond).2
    rw [finishScan_eq st hne hh w (st.tapes t) (boolSym hA true), st.setTape_same t] at hrew
    rw [decide_eq_true ((baseVal_eq_zero_iff hB hnum).mpr hall)]
    exact EvalMProg.seq hscan (EvalMProg.seq hcond hrew)
  | inl hex =>
    cases hex with | intro idx hidx =>
    have hscan := whileStepRight_eval (pred := fun a => decide (a.val = 1)) (wf := fun a => a)
      hsp hh (Nat.lt_trans hidx.1 hw) (fun i hi => decide_eq_true (hidx.2.1 i hi)) (decide_eq_false hidx.2.2)
    rw [htpId] at hscan
    have hsp1 := (evalMProg_inSpace hscan).2
    have hread : ((st.setHead t idx).setTape t (st.tapes t)).read t = st.tapes t idx := by
      dsimp only [MState.read, MState.setTape, MState.setHead]; rw [ite_eq_left rfl, ite_eq_left rfl]
    have hdigK := hnum.1 idx hidx.1; rw [Nat.zero_add] at hdigK
    have hcond := EvalMProg.condFalse (pred := fun a => decide (a.val = 0))
      (pT := .write tRes (boolSym hA true)) hsp1
      (by rw [hread]; exact decide_eq_false (by omega)) (EvalMProg.write (t := tRes) (v := boolSym hA false) hsp1)
    have hrew := rewind_eval (t := t) (evalMProg_inSpace hcond).2
    rw [finishScan_eq st hne hh idx (st.tapes t) (boolSym hA false), st.setTape_same t] at hrew
    have hnzero : Not (baseVal B (st.tapes t) w = 0) := fun hz =>
      hidx.2.2 ((baseVal_eq_zero_iff hB hnum).mp hz idx hidx.1)
    rw [decide_eq_false hnzero]
    exact EvalMProg.seq hscan (EvalMProg.seq hcond hrew)

/-- Tests whether a binary counter (`B = 2`) on `t` equals `0`, storing `boolSym hA isZero` in `tRes`. -/
def isZeroBinary {k alpha : Nat} (hA : 3 <= alpha) (t tRes : Fin k) : MProg k alpha :=
  isZeroBase hA t tRes

/-- `isZeroBinary` is deterministic. -/
theorem isZeroBinary_isDet {k alpha : Nat} (hA : 3 <= alpha) (t tRes : Fin k) :
    (isZeroBinary hA t tRes).isDet = true := isZeroBase_isDet hA t tRes

/-- Big-step specification of `isZeroBinary`. -/
theorem isZeroBinary_eval {k alpha S w : Nat} (hA : 3 <= alpha) {t tRes : Fin k}
    {st : MState k alpha} (hne : Not (t = tRes)) (hsp : st.InSpace S)
    (hh : st.heads t = 0) (hw : w < S) (hnum : IsBaseNum 2 (st.tapes t) w) :
    EvalMProg S (isZeroBinary hA t tRes) st
      (st.write tRes (boolSym hA (decide (baseVal 2 (st.tapes t) w = 0)))) :=
  isZeroBase_eval hA (by omega) hne hsp hh hw hnum

/-! ## Section 4: Bounded Nondeterministic Loops and Polynomial Space Computation -/

private theorem boolSym_true_ne_false {alpha : Nat} (hA : 3 <= alpha) :
    Not (boolSym hA true = boolSym hA false) := by
  dsimp only [boolSym]; rw [ite_eq_left rfl, ite_eq_right (by decide)]
  intro h; have h21 : (2 : Nat) = 1 := congrArg Fin.val h; omega

/-- Nondeterministically executes `body` between `0` and `2 ^ w - v` times (where `v` is the
    initial value of the `w`-bit binary counter on `tCnt`), exiting early via `choose` or upon
    counter overflow into `tStop`. -/
def nondetRepeatBounded {k alpha : Nat} (hA : 3 <= alpha) (tCnt tStop : Fin k)
    (body : MProg k alpha) : MProg k alpha :=
  .seq (.write tStop (boolSym hA false))
    (.whileSym tStop (fun a => decide (a = boolSym hA false))
      (.choose (.write tStop (boolSym hA true))
        (.seq body (incBinary hA tCnt tStop))))

/-- Soundness of `nondetRepeatBounded`: any terminating run executes `body` at most
    `2 ^ w - baseVal 2 (st.tapes tCnt) w` times while advancing any counter-independent invariant `Inv`. -/
theorem nondetRepeatBounded_sound {k alpha S w m0 : Nat} (hA : 3 <= alpha)
    {tCnt tStop : Fin k} {body : MProg k alpha} {Inv : Nat -> MState k alpha -> Prop}
    {st stEnd : MState k alpha}
    (hne : Not (tCnt = tStop)) (hhC : st.heads tCnt = 0) (hw : w < S)
    (hnum : IsBaseNum 2 (st.tapes tCnt) w) (hInv0 : Inv m0 st)
    (hIndep : forall m s1 s2,
      (forall t, Not (t = tCnt) -> Not (t = tStop) -> s1.heads t = s2.heads t /\ s1.tapes t = s2.tapes t) ->
      Inv m s1 -> Inv m s2)
    (hBody : forall m s1 s2, Inv m s1 -> EvalMProg S body s1 s2 ->
      Inv (m + 1) s2 /\ s2.heads tCnt = s1.heads tCnt /\ s2.tapes tCnt = s1.tapes tCnt /\
      s2.heads tStop = s1.heads tStop /\ s2.tapes tStop = s1.tapes tStop)
    (heval : EvalMProg S (nondetRepeatBounded hA tCnt tStop body) st stEnd) :
    exists m : Nat, m <= 2 ^ w - baseVal 2 (st.tapes tCnt) w /\ Inv (m0 + m) stEnd /\
      stEnd.heads tCnt = 0 /\ IsBaseNum 2 (stEnd.tapes tCnt) w /\
      stEnd.read tStop = boolSym hA true /\ stEnd.heads tStop = st.heads tStop := by
  let loopP : MProg k alpha :=
    .whileSym tStop (fun a => decide (a = boolSym hA false))
      (.choose (.write tStop (boolSym hA true)) (.seq body (incBinary hA tCnt tStop)))
  have hloop : forall (p : MProg k alpha) (s1 s2 : MState k alpha),
      EvalMProg S p s1 s2 -> p = loopP ->
      forall m1, Inv m1 s1 -> s1.heads tCnt = 0 -> IsBaseNum 2 (s1.tapes tCnt) w ->
      (s1.read tStop = boolSym hA false \/ s1.read tStop = boolSym hA true) ->
      exists m : Nat, m <= 2 ^ w - baseVal 2 (s1.tapes tCnt) w /\ Inv (m1 + m) s2 /\
        s2.heads tCnt = 0 /\ IsBaseNum 2 (s2.tapes tCnt) w /\
        s2.read tStop = boolSym hA true /\ s2.heads tStop = s1.heads tStop := by
    intro p s1 s2 hEv; induction hEv with
    | @whileSymDone t' pred' body' s1' hsp hp =>
      intro heq m1 hI1 hh1 hnum1 hfl
      dsimp only [loopP] at heq; injection heq with ht hpred hbd
      subst t'; subst pred'; subst body'
      have htrue : s1'.read tStop = boolSym hA true := by
        cases hfl with
        | inl hf => dsimp only [] at hp; rw [hf, decide_eq_true rfl] at hp; cases hp
        | inr ht' => exact ht'
      exact Exists.intro 0 (And.intro (Nat.zero_le _) (And.intro (by simpa only [Nat.add_zero] using hI1)
        (And.intro hh1 (And.intro hnum1 (And.intro htrue rfl)))))
    | @whileSymStep t' pred' body' s1' sMid' s2' hsp hp hB hRest _ ihRest =>
      intro heq m1 hI1 hh1 hnum1 _
      dsimp only [loopP] at heq; injection heq with ht hpred hbd
      subst t'; subst pred'; subst body'
      cases hB with
      | chooseLeft _ hwr =>
        have hwrEq := evalMProg_det (p := .write tStop (boolSym hA true)) rfl hwr (EvalMProg.write hsp)
        subst hwrEq
        have hI' : Inv m1 (s1'.write tStop (boolSym hA true)) := hIndep m1 s1' _ (fun t _ htS => by
          dsimp only [MState.write]; exact And.intro rfl (ite_eq_right htS).symm) hI1
        have hfl' : (s1'.write tStop (boolSym hA true)).read tStop = boolSym hA true := by
          dsimp only [MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self]
        have htpC : (s1'.write tStop (boolSym hA true)).tapes tCnt = s1'.tapes tCnt := by
          dsimp only [MState.write]; exact ite_eq_right hne
        have hres := ihRest rfl m1 hI' hh1 (by rw [htpC]; exact hnum1) (Or.inr hfl')
        rw [htpC] at hres; exact hres
      | chooseRight _ hseq =>
        cases hseq with | @seq _ _ _ sB _ hBodyEv hIncEv =>
        have hBSpec := hBody m1 s1' sB hI1 hBodyEv
        have hspB := (evalMProg_inSpace hBodyEv).2
        have hhB : sB.heads tCnt = 0 := hBSpec.2.1.trans hh1
        have hnumB : IsBaseNum 2 (sB.tapes tCnt) w := by rw [hBSpec.2.2.1]; exact hnum1
        cases incBinary_eval hA hne hspB hhB hw hnumB with | intro f' hf' =>
        have hmidEq := evalMProg_det (incBinary_isDet hA tCnt tStop) hIncEv hf'.1
        subst hmidEq
        let sNew := (sB.setTape tCnt f').write tStop
          (boolSym hA (decide (baseVal 2 (sB.tapes tCnt) w + 1 = 2 ^ w)))
        have hI' : Inv (m1 + 1) sNew := hIndep (m1 + 1) sB sNew (fun t htC htS => by
          dsimp only [sNew, MState.write, MState.setTape]
          exact And.intro rfl (by rw [ite_eq_right htS, ite_eq_right htC])) hBSpec.1
        have hlt := baseVal_lt hnum1
        have hbvEq : baseVal 2 (sB.tapes tCnt) w = baseVal 2 (s1'.tapes tCnt) w := by rw [hBSpec.2.2.1]
        have htpC' : sNew.tapes tCnt = f' := by
          dsimp only [sNew, MState.write, MState.setTape]; rw [ite_eq_right hne, ite_eq_left rfl]
        by_cases hov : baseVal 2 (s1'.tapes tCnt) w + 1 = 2 ^ w
        . have hflT : sNew.read tStop = boolSym hA true := by
            dsimp only [sNew, MState.read, MState.write]
            rw [ite_eq_left rfl, writeTape_self, hbvEq, decide_eq_true hov]
          have hRestDone : forall s3, EvalMProg S loopP sNew s3 -> s3 = sNew := by
            intro s3 hr; dsimp only [loopP] at hr; cases hr with
            | whileSymDone _ _ => rfl
            | whileSymStep _ hpt _ _ =>
              rw [hflT] at hpt; exact False.elim (boolSym_true_ne_false hA (of_decide_eq_true hpt))
          have hfin := hRestDone s2' hRest; subst hfin
          refine Exists.intro 1 (And.intro (by omega) (And.intro hI' (And.intro hhB
            (And.intro (by rw [htpC']; exact hf'.2.1) (And.intro hflT hBSpec.2.2.2.1)))))
        . have hflF : sNew.read tStop = boolSym hA false := by
            dsimp only [sNew, MState.read, MState.write]
            rw [ite_eq_left rfl, writeTape_self, hbvEq, decide_eq_false hov]
          have hbv' : baseVal 2 f' w = baseVal 2 (s1'.tapes tCnt) w + 1 := by
            have h4 := hf'.2.2.2; rw [hbvEq, ite_eq_right hov] at h4; exact h4
          cases ihRest rfl (m1 + 1) hI' hhB (by rw [htpC']; exact hf'.2.1) (Or.inl hflF) with | intro m' hm' =>
          rw [htpC', hbv'] at hm'
          refine Exists.intro (1 + m') (And.intro (by omega) (And.intro (by rw [<- Nat.add_assoc]; exact hm'.2.1)
            (And.intro hm'.2.2.1 (And.intro hm'.2.2.2.1 (And.intro hm'.2.2.2.2.1
              (hm'.2.2.2.2.2.trans hBSpec.2.2.2.1))))))
    | skip _ | modify _ _ | seq _ _ | branchSym _ _ | condStartZero _ _ _ | condStartPos _ _ _
    | whilePosDone _ _ | whilePosStep _ _ _ _ | chooseLeft _ _ | chooseRight _ _ =>
      intro heq; dsimp only [loopP] at heq; cases heq
  cases heval with | seq hInit hL =>
  have hInitEq := evalMProg_det (p := .write tStop (boolSym hA false)) rfl hInit
    (EvalMProg.write (evalMProg_inSpace hInit).1)
  subst hInitEq
  have hI' : Inv m0 (st.write tStop (boolSym hA false)) := hIndep m0 st _ (fun t _ htS => by
    dsimp only [MState.write]; exact And.intro rfl (ite_eq_right htS).symm) hInv0
  have htpC : (st.write tStop (boolSym hA false)).tapes tCnt = st.tapes tCnt := by
    dsimp only [MState.write]; exact ite_eq_right hne
  have hflF : (st.write tStop (boolSym hA false)).read tStop = boolSym hA false := by
    dsimp only [MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self]
  have hres := hloop loopP _ stEnd hL rfl m0 hI' hhC (by rw [htpC]; exact hnum) (Or.inl hflF)
  rw [htpC] at hres; exact hres

/-- Completeness of `nondetRepeatBounded`: any `m`-step relational witness (`m <= 2 ^ w - v`)
    realizes a valid space-`S` evaluation reaching `R m`. -/
theorem nondetRepeatBounded_complete {k alpha S w m : Nat} (hA : 3 <= alpha)
    {tCnt tStop : Fin k} {body : MProg k alpha} {R : Nat -> MState k alpha -> Prop}
    {st : MState k alpha}
    (hne : Not (tCnt = tStop)) (hsp : st.InSpace S) (hhC : st.heads tCnt = 0) (hw : w < S)
    (hnum : IsBaseNum 2 (st.tapes tCnt) w) (hm : m <= 2 ^ w - baseVal 2 (st.tapes tCnt) w)
    (hR0 : R 0 st)
    (hIndep : forall i s1 s2,
      (forall t, Not (t = tCnt) -> Not (t = tStop) -> s1.heads t = s2.heads t /\ s1.tapes t = s2.tapes t) ->
      R i s1 -> R i s2)
    (hStep : forall i s, i < m -> s.InSpace S -> R i s ->
      exists s' : MState k alpha, EvalMProg S body s s' /\ R (i + 1) s' /\
        s'.heads tCnt = s.heads tCnt /\ s'.tapes tCnt = s.tapes tCnt /\
        s'.heads tStop = s.heads tStop /\ s'.tapes tStop = s.tapes tStop) :
    exists stEnd : MState k alpha,
      EvalMProg S (nondetRepeatBounded hA tCnt tStop body) st stEnd /\ R m stEnd /\
      stEnd.heads tCnt = 0 /\ IsBaseNum 2 (stEnd.tapes tCnt) w /\
      stEnd.read tStop = boolSym hA true /\ stEnd.heads tStop = st.heads tStop := by
  let loopP : MProg k alpha :=
    .whileSym tStop (fun a => decide (a = boolSym hA false))
      (.choose (.write tStop (boolSym hA true)) (.seq body (incBinary hA tCnt tStop)))
  have haux : forall (rem i : Nat) (s : MState k alpha), i + rem = m ->
      s.InSpace S -> s.heads tCnt = 0 -> IsBaseNum 2 (s.tapes tCnt) w ->
      s.read tStop = boolSym hA false -> rem <= 2 ^ w - baseVal 2 (s.tapes tCnt) w -> R i s ->
      exists stEnd : MState k alpha, EvalMProg S loopP s stEnd /\ R m stEnd /\
        stEnd.heads tCnt = 0 /\ IsBaseNum 2 (stEnd.tapes tCnt) w /\
        stEnd.read tStop = boolSym hA true /\ stEnd.heads tStop = s.heads tStop := by
    intro rem; induction rem with
    | zero =>
      intro i s hi hs hh hn hfl _ hRi; have hie : i = m := by omega
      subst hie
      have hwr := EvalMProg.write (t := tStop) (v := boolSym hA true) hs
      have hsp' := (evalMProg_inSpace hwr).2
      have hfl' : (s.write tStop (boolSym hA true)).read tStop = boolSym hA true := by
        dsimp only [MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self]
      have hdone := EvalMProg.whileSymDone (t := tStop) (pred := fun a => decide (a = boolSym hA false))
        (body := .choose (.write tStop (boolSym hA true)) (.seq body (incBinary hA tCnt tStop)))
        hsp' (by rw [hfl']; exact decide_eq_false (boolSym_true_ne_false hA))
      have htpC : (s.write tStop (boolSym hA true)).tapes tCnt = s.tapes tCnt := by
        dsimp only [MState.write]; exact ite_eq_right hne
      refine Exists.intro (s.write tStop (boolSym hA true)) (And.intro
        (EvalMProg.whileSymStep hs (by rw [hfl]; exact decide_eq_true rfl) (EvalMProg.chooseLeft hs hwr) hdone)
        (And.intro (hIndep i s _ (fun t _ htS => by
          dsimp only [MState.write]; exact And.intro rfl (ite_eq_right htS).symm) hRi)
          (And.intro hh (And.intro (by rw [htpC]; exact hn) (And.intro hfl' rfl)))))
    | succ rem ih =>
      intro i s hi hs hh hn hfl hrem hRi
      cases hStep i s (by omega) hs hRi with | intro sB hsB =>
      have hspB := (evalMProg_inSpace hsB.1).2
      have hhB : sB.heads tCnt = 0 := hsB.2.2.1.trans hh
      have hnB : IsBaseNum 2 (sB.tapes tCnt) w := by rw [hsB.2.2.2.1]; exact hn
      cases incBinary_eval hA hne hspB hhB hw hnB with | intro f' hf' =>
      let sMid := (sB.setTape tCnt f').write tStop
        (boolSym hA (decide (baseVal 2 (sB.tapes tCnt) w + 1 = 2 ^ w)))
      have hspM := (evalMProg_inSpace hf'.1).2
      have hRi1 : R (i + 1) sMid := hIndep (i + 1) sB sMid (fun t htC htS => by
        dsimp only [sMid, MState.write, MState.setTape]
        exact And.intro rfl (by rw [ite_eq_right htS, ite_eq_right htC])) hsB.2.1
      have htpM : sMid.tapes tCnt = f' := by
        dsimp only [sMid, MState.write, MState.setTape]; rw [ite_eq_right hne, ite_eq_left rfl]
      have hbvEq : baseVal 2 (sB.tapes tCnt) w = baseVal 2 (s.tapes tCnt) w := by rw [hsB.2.2.2.1]
      by_cases hov : baseVal 2 (s.tapes tCnt) w + 1 = 2 ^ w
      . have hrem0 : rem = 0 := by omega
        have hi1m : i + 1 = m := by omega
        have hflT : sMid.read tStop = boolSym hA true := by
          dsimp only [sMid, MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self, hbvEq, decide_eq_true hov]
        have hdone := EvalMProg.whileSymDone (t := tStop) (pred := fun a => decide (a = boolSym hA false))
          (body := .choose (.write tStop (boolSym hA true)) (.seq body (incBinary hA tCnt tStop)))
          hspM (by rw [hflT]; exact decide_eq_false (boolSym_true_ne_false hA))
        refine Exists.intro sMid (And.intro
          (EvalMProg.whileSymStep hs (by rw [hfl]; exact decide_eq_true rfl)
            (EvalMProg.chooseRight hs (EvalMProg.seq hsB.1 hf'.1)) hdone)
          (And.intro (by rw [<- hi1m]; exact hRi1) (And.intro hhB
            (And.intro (by rw [htpM]; exact hf'.2.1) (And.intro hflT hsB.2.2.2.2.1)))))
      . have hflF : sMid.read tStop = boolSym hA false := by
          dsimp only [sMid, MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self, hbvEq, decide_eq_false hov]
        have hbv' : baseVal 2 f' w = baseVal 2 (s.tapes tCnt) w + 1 := by
          have h4 := hf'.2.2.2; rw [hbvEq, ite_eq_right hov] at h4; exact h4
        cases ih (i + 1) sMid (by omega) hspM hhB (by rw [htpM]; exact hf'.2.1) hflF
            (by rw [htpM, hbv']; omega) hRi1 with | intro stEnd hEnd =>
        refine Exists.intro stEnd (And.intro
          (EvalMProg.whileSymStep hs (by rw [hfl]; exact decide_eq_true rfl)
            (EvalMProg.chooseRight hs (EvalMProg.seq hsB.1 hf'.1)) hEnd.1)
          (And.intro hEnd.2.1 (And.intro hEnd.2.2.1 (And.intro hEnd.2.2.2.1
            (And.intro hEnd.2.2.2.2.1 (hEnd.2.2.2.2.2.trans hsB.2.2.2.2.1))))))
  have hinit := EvalMProg.write (t := tStop) (v := boolSym hA false) hsp
  have hsp0 := (evalMProg_inSpace hinit).2
  have htp0 : (st.write tStop (boolSym hA false)).tapes tCnt = st.tapes tCnt := by
    dsimp only [MState.write]; exact ite_eq_right hne
  have hfl0 : (st.write tStop (boolSym hA false)).read tStop = boolSym hA false := by
    dsimp only [MState.read, MState.write]; rw [ite_eq_left rfl, writeTape_self]
  cases haux m 0 (st.write tStop (boolSym hA false)) (Nat.zero_add m) hsp0 hhC
      (by rw [htp0]; exact hnum) hfl0 (by rw [htp0]; exact hm)
      (hIndep 0 st _ (fun t _ htS => by
        dsimp only [MState.write]; exact And.intro rfl (ite_eq_right htS).symm) hR0) with
  | intro stEnd hEnd =>
    exact Exists.intro stEnd (And.intro (EvalMProg.seq hinit hEnd.1) hEnd.2)

/-- Sequentially repeats `MProg` `p` exactly `n` times. -/
def repeatProg {k alpha : Nat} : Nat -> MProg k alpha -> MProg k alpha
  | 0, _ => .skip
  | n + 1, p => .seq p (repeatProg n p)

/-- `repeatProg` preserves determinism. -/
theorem repeatProg_isDet {k alpha : Nat} {p : MProg k alpha} (n : Nat) (hdet : p.isDet = true) :
    (repeatProg n p).isDet = true := by
  induction n with
  | zero => rfl
  | succ n ih => dsimp only [repeatProg, MProg.isDet]; rw [hdet, ih]; rfl

/-- Big-step specification of `repeatProg` for an indexed relational invariant `R`. -/
theorem repeatProg_eval {k alpha S : Nat} {p : MProg k alpha} {R : Nat -> MState k alpha -> Prop}
    (n : Nat) {st0 : MState k alpha} (hsp0 : st0.InSpace S) (hR0 : R 0 st0)
    (hStep : forall i s, i < n -> s.InSpace S -> R i s ->
      exists s' : MState k alpha, EvalMProg S p s s' /\ R (i + 1) s') :
    exists stN : MState k alpha, EvalMProg S (repeatProg n p) st0 stN /\ R n stN := by
  have haux : forall (rem i : Nat) (s : MState k alpha), i + rem = n -> s.InSpace S -> R i s ->
      exists stN : MState k alpha, EvalMProg S (repeatProg rem p) s stN /\ R n stN := by
    intro rem; induction rem with
    | zero =>
      intro i s hi hs hRi; have hie : i = n := by omega
      subst hie; exact Exists.intro s (And.intro (EvalMProg.skip hs) hRi)
    | succ rem ih =>
      intro i s hi hs hRi
      cases hStep i s (by omega) hs hRi with | intro s1 hs1 =>
      cases ih (i + 1) s1 (by omega) (evalMProg_inSpace hs1.1).2 hs1.2 with | intro stN hN =>
      exact Exists.intro stN (And.intro (EvalMProg.seq hs1.1 hN.1) hN.2)
  exact haux n 0 st0 (Nat.zero_add n) hsp0 hR0

private def appendUnaryTape {alpha : Nat} (hA : 3 <= alpha) (f : Nat -> Fin alpha) (b a : Nat) :
    Nat -> Fin alpha :=
  fun i => if i < b then f i else if i < b + a then Fin.mk 1 (by omega)
           else if i = b + a then Fin.mk 0 (by omega) else f i

private theorem appendUnaryTape_isUnary {alpha : Nat} (hA : 3 <= alpha) {f : Nat -> Fin alpha} {b a : Nat}
    (hu : IsUnaryLen f b) : IsUnaryLen (appendUnaryTape hA f b a) (b + a) :=
  And.intro (fun i hi => by
    dsimp only [appendUnaryTape]; by_cases hlt : i < b
    . rw [ite_eq_left hlt]; exact hu.1 i hlt
    . rw [ite_eq_right hlt, ite_eq_left hi]; intro h; dsimp only [] at h; omega)
    (by dsimp only [appendUnaryTape]; rw [ite_eq_right (by omega), ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl])

/-- Appends `m` unary marks (`1`) to the end of unary tape `t`, terminates with `0`, and rewinds `t`. -/
def appendUnaryConst {k alpha : Nat} (hA : 3 <= alpha) (m : Nat) (t : Fin k) : MProg k alpha :=
  .seq (.whileSym t (fun a => decide (Not (a.val = 0))) (.move t .right))
    (.seq (repeatProg m (.modify t (fun _ => Fin.mk 1 (by omega)) (fun _ => .right)))
      (.seq (.write t (Fin.mk 0 (by omega))) (rewind t)))

/-- `appendUnaryConst` is deterministic. -/
theorem appendUnaryConst_isDet {k alpha : Nat} (hA : 3 <= alpha) (m : Nat) (t : Fin k) :
    (appendUnaryConst hA m t).isDet = true := by
  dsimp only [appendUnaryConst, MProg.isDet, MProg.move, MProg.write]
  rw [repeatProg_isDet m rfl, rewind_isDet]; rfl

/-- Big-step specification of `appendUnaryConst`. -/
theorem appendUnaryConst_eval {k alpha S n m : Nat} (hA : 3 <= alpha) {t : Fin k}
    {st : MState k alpha} (hsp : st.InSpace S) (hh : st.heads t = 0)
    (hBound : n + m < S) (hu : IsUnaryLen (st.tapes t) n) :
    EvalMProg S (appendUnaryConst hA m t) st
      (st.setTape t (appendUnaryTape hA (st.tapes t) n m)) /\
    IsUnaryLen (appendUnaryTape hA (st.tapes t) n m) (n + m) := by
  have hseek := whileStepRight_eval (pred := fun a => decide (Not (a.val = 0))) (wf := fun a => a)
    hsp hh (by omega) (fun i hi => decide_eq_true (hu.1 i hi)) (decide_eq_false (fun h => h hu.2))
  have htpId : (fun i => if i < n then st.tapes t i else st.tapes t i) = st.tapes t := by
    funext i; by_cases h : i < n
    . exact ite_eq_left h
    . exact ite_eq_right h
  rw [htpId, st.setHead_setTape, st.setTape_same] at hseek
  let inv (j : Nat) : MState k alpha :=
    (st.setHead t (n + j)).setTape t (fun i => if n <= i /\ i < n + j then Fin.mk 1 (by omega) else st.tapes t i)
  have hinv0 : inv 0 = st.setHead t n := by
    dsimp only [inv]; rw [Nat.add_zero]
    have hf : (fun i : Nat => if n <= i /\ i < n then Fin.mk 1 (by omega) else st.tapes t i) = st.tapes t := by
      funext i; exact ite_eq_right (fun h => by omega)
    rw [hf, st.setHead_setTape, st.setTape_same]
  have hrep : EvalMProg S (repeatProg m (.modify t (fun _ => Fin.mk 1 (by omega)) (fun _ => .right)))
      (inv 0) (inv m) := by
    have hR := repeatProg_eval (S := S) (p := .modify t (fun _ => Fin.mk 1 (by omega)) (fun _ => .right))
      (R := fun j s => s = inv j) m
      (by rw [hinv0]; exact (evalMProg_inSpace hseek).2) rfl (fun j s hj hs hEq => by
        subst hEq
        have hmv : applyMove ((inv j).heads t) .right < S := by
          dsimp only [inv, MState.setTape, MState.setHead, applyMove]; rw [ite_eq_left rfl]; omega
        have hm := EvalMProg.modify (t := t) (w := fun _ => Fin.mk 1 (by omega)) (mv := fun _ => .right) hs hmv
        refine Exists.intro _ (And.intro hm ?_)
        dsimp only [inv, MState.stepTape, MState.move, MState.write, MState.setTape, MState.setHead, applyMove]; congr 1
        . funext t'; by_cases he : t' = t
          . subst he; simp only [ite_true]; omega
          . simp only [ite_eq_right he]
        . funext t'; by_cases he : t' = t
          . subst he; simp only [ite_true]; funext i; by_cases hi : i = n + j
            . rw [hi, writeTape_self, ite_eq_left (by omega)]
            . rw [writeTape_ne _ _ hi]; by_cases hlt : n <= i /\ i < n + j
              . rw [ite_eq_left hlt, ite_eq_left (by omega)]
              . rw [ite_eq_right hlt, ite_eq_right (by omega)]
          . simp only [ite_eq_right he])
    cases hR with | intro stN hN => rw [hN.2] at hN; exact hN.1
  rw [hinv0] at hrep
  have hwr := EvalMProg.write (t := t) (v := Fin.mk 0 (by omega)) (evalMProg_inSpace hrep).2
  have hrew := rewind_eval (t := t) (evalMProg_inSpace hwr).2
  have hend : ((inv m).write t (Fin.mk 0 (by omega))).setHead t 0 =
      st.setTape t (appendUnaryTape hA (st.tapes t) n m) := by
    dsimp only [inv, MState.write, MState.setHead, MState.setTape, appendUnaryTape]; congr 1
    . funext t'; by_cases he : t' = t
      . subst he; rw [ite_eq_left rfl, hh]
      . rw [ite_eq_right he, ite_eq_right he]
    . funext t'; by_cases he : t' = t
      . subst he; simp only [ite_true]; funext i; dsimp only [appendUnaryTape]; by_cases hi : i = n + m
        . rw [hi, writeTape_self, ite_eq_right (by omega), ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
        . rw [writeTape_ne _ _ hi]; by_cases hlt : i < n
          . rw [ite_eq_right (fun h => by omega), ite_eq_left hlt]
          . rw [ite_eq_right hlt]; by_cases hlt2 : i < n + m
            . rw [ite_eq_left (by omega), ite_eq_left hlt2]
            . rw [ite_eq_right (fun h => hlt2 h.2), ite_eq_right hlt2, ite_eq_right hi]
      . simp only [ite_eq_right he]
  rw [hend] at hrew
  exact And.intro (EvalMProg.seq hseek (EvalMProg.seq hrep (EvalMProg.seq hwr hrew)))
    (appendUnaryTape_isUnary hA hu)

/-- Appends the unary length of `tSrc` onto the end of unary tape `tDst`, terminating with `0`,
    and rewinds both heads to `0`. -/
def appendUnaryCopy {k alpha : Nat} (hA : 3 <= alpha) (tSrc tDst : Fin k) : MProg k alpha :=
  .seq (.whileSym tDst (fun a => decide (Not (a.val = 0))) (.move tDst .right))
    (.seq (forUnary tSrc (.modify tDst (fun _ => Fin.mk 1 (by omega)) (fun _ => .right)))
      (.seq (.write tDst (Fin.mk 0 (by omega))) (rewind tDst)))

/-- `appendUnaryCopy` is deterministic. -/
theorem appendUnaryCopy_isDet {k alpha : Nat} (hA : 3 <= alpha) (tSrc tDst : Fin k) :
    (appendUnaryCopy hA tSrc tDst).isDet = true := by
  dsimp only [appendUnaryCopy, MProg.isDet, MProg.move, MProg.write]
  rw [forUnary_isDet rfl, rewind_isDet]; rfl

/-- Big-step specification of `appendUnaryCopy`. -/
theorem appendUnaryCopy_eval {k alpha S a b : Nat} (hA : 3 <= alpha) {tSrc tDst : Fin k}
    {st : MState k alpha} (hne : Not (tSrc = tDst)) (hsp : st.InSpace S)
    (hhS : st.heads tSrc = 0) (hhD : st.heads tDst = 0)
    (ha : a < S) (hBound : b + a < S)
    (huS : IsUnaryLen (st.tapes tSrc) a) (huD : IsUnaryLen (st.tapes tDst) b) :
    EvalMProg S (appendUnaryCopy hA tSrc tDst) st
      (st.setTape tDst (appendUnaryTape hA (st.tapes tDst) b a)) /\
    IsUnaryLen (appendUnaryTape hA (st.tapes tDst) b a) (b + a) := by
  have hseek := whileStepRight_eval (pred := fun x => decide (Not (x.val = 0))) (wf := fun x => x)
    hsp hhD (by omega) (fun i hi => decide_eq_true (huD.1 i hi)) (decide_eq_false (fun h => h huD.2))
  have htpId : (fun i => if i < b then st.tapes tDst i else st.tapes tDst i) = st.tapes tDst := by
    funext i; by_cases h : i < b
    . exact ite_eq_left h
    . exact ite_eq_right h
  rw [htpId, st.setHead_setTape, st.setTape_same] at hseek
  have hfor := forUnaryFillFrom_eval (tLim := tSrc) (tDst := tDst) (val := Fin.mk 1 (by omega))
    hne (evalMProg_inSpace hseek).2 (by rw [MState.setHead_heads_ne _ _ hne]; exact hhS) ha
    (by rw [MState.setHead_heads_self]; exact hBound) huS
  rw [MState.setHead_heads_self, MState.setHead_setHead] at hfor
  change EvalMProg S _ _ ((st.setHead tDst (b + a)).setTape tDst
    (fun i => if b <= i /\ i < b + a then Fin.mk 1 (by omega) else st.tapes tDst i)) at hfor
  have hwr := EvalMProg.write (t := tDst) (v := Fin.mk 0 (by omega)) (evalMProg_inSpace hfor).2
  have hrew := rewind_eval (t := tDst) (evalMProg_inSpace hwr).2
  have hend : (((st.setHead tDst (b + a)).setTape tDst
      (fun i => if b <= i /\ i < b + a then Fin.mk 1 (by omega) else st.tapes tDst i)).write
      tDst (Fin.mk 0 (by omega))).setHead tDst 0 =
      st.setTape tDst (appendUnaryTape hA (st.tapes tDst) b a) := by
    dsimp only [MState.write, MState.setHead, MState.setTape]; congr 1
    . funext t'; by_cases hd : t' = tDst
      . subst hd; rw [ite_eq_left rfl, hhD]
      . rw [ite_eq_right hd, ite_eq_right hd]
    . funext t'; by_cases hd : t' = tDst
      . subst hd; simp only [ite_true]; funext i; dsimp only [appendUnaryTape]; by_cases hi : i = b + a
        . rw [hi, writeTape_self, ite_eq_right (by omega), ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl]
        . rw [writeTape_ne _ _ hi]; by_cases hlt : i < b
          . rw [ite_eq_right (fun h => by omega), ite_eq_left hlt]
          . rw [ite_eq_right hlt]; by_cases hlt2 : i < b + a
            . rw [ite_eq_left (by omega), ite_eq_left hlt2]
            . rw [ite_eq_right (fun h => hlt2 h.2), ite_eq_right hlt2, ite_eq_right hi]
      . simp only [ite_eq_right hd]
  rw [hend] at hrew
  exact And.intro (EvalMProg.seq hseek (EvalMProg.seq hfor (EvalMProg.seq hwr hrew)))
    (appendUnaryTape_isUnary hA huD)

/-- Multiplies unary tape `tA` by unary tape `tB` in place on `tA`, using scratch tape `tTmp`
    (which starts and ends with unary length `0`). -/
def mulUnaryStep {k alpha : Nat} (hA : 3 <= alpha) (tA tB tTmp : Fin k) : MProg k alpha :=
  .seq (forUnary tA (appendUnaryCopy hA tB tTmp))
    (.seq (writeBaseZero hA tTmp tA) (clearTape (by omega) tTmp))

/-- `mulUnaryStep` is deterministic. -/
theorem mulUnaryStep_isDet {k alpha : Nat} (hA : 3 <= alpha) (tA tB tTmp : Fin k) :
    (mulUnaryStep hA tA tB tTmp).isDet = true := by
  dsimp only [mulUnaryStep, MProg.isDet]
  rw [forUnary_isDet (appendUnaryCopy_isDet hA tB tTmp), writeBaseZero_isDet, clearTape_isDet]; rfl

/-- Big-step specification of `mulUnaryStep`. -/
theorem mulUnaryStep_eval {k alpha S a b : Nat} (hA : 3 <= alpha) {tA tB tTmp : Fin k}
    {st : MState k alpha}
    (hAB : Not (tA = tB)) (hAT : Not (tA = tTmp)) (hBT : Not (tB = tTmp))
    (hsp : st.InSpace S) (hhA : st.heads tA = 0) (hhB : st.heads tB = 0) (hhT : st.heads tTmp = 0)
    (ha : a < S) (hb : b < S) (hab : a * b < S)
    (huA : IsUnaryLen (st.tapes tA) a) (huB : IsUnaryLen (st.tapes tB) b)
    (huT : IsUnaryLen (st.tapes tTmp) 0) :
    exists fA fT : Nat -> Fin alpha,
      EvalMProg S (mulUnaryStep hA tA tB tTmp) st ((st.setTape tA fA).setTape tTmp fT) /\
      IsUnaryLen fA (a * b) /\ IsUnaryLen fT 0 := by
  let tmpTape (i : Nat) : Nat -> Fin alpha :=
    fun j => if j < i * b then Fin.mk 1 (by omega)
             else if j = i * b then Fin.mk 0 (by omega) else st.tapes tTmp j
  let inv (i : Nat) : MState k alpha := (st.setHead tA i).setTape tTmp (tmpTape i)
  have hinv0 : inv 0 = st := by
    dsimp only [inv, tmpTape]; rw [Nat.zero_mul]
    have hf : (fun j => if j < 0 then Fin.mk 1 (by omega) else if j = 0 then Fin.mk 0 (by omega) else st.tapes tTmp j) =
        st.tapes tTmp := by
      funext j; rw [ite_eq_right (Nat.not_lt_zero j)]; by_cases hj : j = 0
      . subst hj; rw [ite_eq_left rfl]; exact Fin.ext huT.2.symm
      . exact ite_eq_right hj
    rw [hf, <- hhA, st.setHead_same tA, st.setTape_same tTmp]
  have htmpU : forall i, IsUnaryLen (tmpTape i) (i * b) := fun i => And.intro
    (fun j hj => by dsimp only [tmpTape]; rw [ite_eq_left hj]; intro h; dsimp only [] at h; omega)
    (by dsimp only [tmpTape]; rw [ite_eq_right (Nat.lt_irrefl _), ite_eq_left rfl])
  have hfor : EvalMProg S (forUnary tA (appendUnaryCopy hA tB tTmp)) (inv 0) ((inv a).setHead tA 0) := by
    refine forUnary_eval (inv := inv) (by rw [hinv0]; exact hsp) (by rw [hinv0]; exact hhA)
      ha (by rw [hinv0]; exact huA) ?_
    intro i hi hspi hhdi htpi
    have hmul : (i + 1) * b <= a * b := Nat.mul_le_mul_right b hi
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have happ := appendUnaryCopy_eval hA (a := b) (b := i * b) hBT hspi
      (by dsimp only [inv, MState.setTape, MState.setHead]; rw [ite_eq_right (fun h => hAB h.symm)]; exact hhB)
      (by dsimp only [inv, MState.setTape, MState.setHead]; rw [ite_eq_right (fun h => hAT h.symm)]; exact hhT)
      hb (by omega)
      (by dsimp only [inv, MState.setTape]; rw [ite_eq_right hBT]; exact huB)
      (by dsimp only [inv, MState.setTape]; rw [ite_eq_left rfl]; exact htmpU i)
    refine Exists.intro _ (And.intro happ.1 (And.intro hhdi (And.intro
      (by dsimp only [MState.setTape]; rw [ite_eq_right hAT]; exact htpi) ?_)))
    dsimp only [inv]; rw [MState.setTape_setTape, MState.setTape_tapes_self]
    have hstepF : appendUnaryTape hA (tmpTape i) (i * b) b = tmpTape (i + 1) := by
      funext j; dsimp only [appendUnaryTape, tmpTape]; rw [Nat.add_mul, Nat.one_mul]
      by_cases h1 : j < i * b
      . rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left (by omega)]
      . rw [ite_eq_right h1]; by_cases h2 : j < i * b + b
        . rw [ite_eq_left h2, ite_eq_left h2]
        . rw [ite_eq_right h2, ite_eq_right h2]; by_cases h3 : j = i * b + b
          . rw [ite_eq_left h3, ite_eq_left h3]
          . rw [ite_eq_right h3, ite_eq_right h3, ite_eq_right h1, ite_eq_right (by omega)]
    rw [hstepF]; dsimp only [MState.move, MState.setTape, MState.setHead, applyMove]; congr 1
    funext t'; by_cases ha' : t' = tA
    . subst ha'; simp only [ite_true]
    . simp only [ite_eq_right ha']
  have hinvEnd : (inv a).setHead tA 0 = st.setTape tTmp (tmpTape a) := by
    dsimp only [inv]; rw [MState.setHead_setTape, MState.setHead_setHead, <- MState.setHead_setTape]
    have h0 : st.setHead tA 0 = st := by rw [<- hhA, st.setHead_same tA]
    rw [h0]
  rw [hinv0, hinvEnd] at hfor
  have hsp1 := (evalMProg_inSpace hfor).2
  have hwb := writeBaseZero_eval hA (tLen := tTmp) (tDst := tA) (fun h => hAT h.symm) hsp1 hhT hhA hab
    (by rw [MState.setTape_tapes_self]; exact htmpU a)
  have hsp2 := (evalMProg_inSpace hwb).2
  have hcl := clearTape_eval (by omega) (t := tTmp) hsp2 hhT hab
    (by rw [MState.setTape_tapes_ne _ _ (fun h => hAT h.symm), MState.setTape_tapes_self]; exact htmpU a)
  let fA0 := fun i => if i < a * b then Fin.mk 1 (by omega) else if i = a * b then Fin.mk 0 (by omega)
    else (st.setTape tTmp (tmpTape a)).tapes tA i
  let fA := fun i => if i < a * b then Fin.mk 1 (by omega)
    else if i = a * b then Fin.mk 0 (by omega) else st.tapes tA i
  let fT := fun i => if i < a * b then Fin.mk 0 (by omega) else tmpTape a i
  have hfAEq : fA0 = fA := by dsimp only [fA0, fA]; rw [MState.setTape_tapes_ne _ _ hAT]
  have hstEq : ((st.setTape tTmp (tmpTape a)).setTape tA fA0).setTape tTmp
      (fun i => if i < a * b then Fin.mk 0 (by omega)
        else ((st.setTape tTmp (tmpTape a)).setTape tA fA0).tapes tTmp i) =
      (st.setTape tA fA).setTape tTmp fT := by
    rw [hfAEq, MState.setTape_tapes_ne _ _ (fun h => hAT h.symm),
      MState.setTape_tapes_self, MState.setTape_comm _ (fun h => hAT h.symm), MState.setTape_setTape]
  rw [hstEq] at hcl
  refine Exists.intro fA (Exists.intro fT (And.intro (EvalMProg.seq hfor (EvalMProg.seq hwb hcl))
    (And.intro ?_ ?_)))
  . exact (isBaseNum_writeBaseZero hA (B := 2) (by omega) (st.tapes tA)).1.toUnaryLen
  . refine And.intro (fun i hi => by omega) ?_
    dsimp only [fT, tmpTape]; by_cases hz : 0 < a * b
    . rw [ite_eq_left hz]
    . rw [ite_eq_right hz, ite_eq_right hz, ite_eq_left (by omega)]

/-- Computes `polyBound c d n` in unary on `tOut` from unary input `tIn` of length `n`,
    using scratch tapes `tBase` and `tTmp`, under the exact space precondition `polyBound c d n < S`. -/
def computePolyUnary {k alpha : Nat} (c d : Nat) (hA : 3 <= alpha)
    (tIn tOut tBase tTmp : Fin k) : MProg k alpha :=
  if c = 0 then .write tOut (Fin.mk 0 (by omega))
  else if d = 0 then
    .seq (.write tOut (Fin.mk 0 (by omega))) (appendUnaryConst hA (2 * c) tOut)
  else
    .seq (.write tBase (Fin.mk 0 (by omega)))
      (.seq (appendUnaryCopy hA tIn tBase)
        (.seq (appendUnaryConst hA 1 tBase)
          (.seq (.write tOut (Fin.mk 0 (by omega)))
            (.seq (appendUnaryConst hA 1 tOut)
              (.seq (.write tTmp (Fin.mk 0 (by omega)))
                (.seq (repeatProg d (mulUnaryStep hA tOut tBase tTmp))
                  (.seq (repeatProg c (appendUnaryCopy hA tOut tTmp))
                    (.seq (writeBaseZero hA tTmp tOut)
                      (.seq (clearTape (by omega) tTmp)
                        (.seq (clearTape (by omega) tBase)
                          (appendUnaryConst hA c tOut)))))))))))

/-- `computePolyUnary` is deterministic. -/
theorem computePolyUnary_isDet {k alpha : Nat} (c d : Nat) (hA : 3 <= alpha)
    (tIn tOut tBase tTmp : Fin k) : (computePolyUnary c d hA tIn tOut tBase tTmp).isDet = true := by
  dsimp only [computePolyUnary]; by_cases hc : c = 0
  . rw [ite_eq_left hc]; rfl
  . rw [ite_eq_right hc]; by_cases hd : d = 0
    . rw [ite_eq_left hd]; dsimp only [MProg.isDet, MProg.write]; rw [appendUnaryConst_isDet]; rfl
    . rw [ite_eq_right hd]; dsimp only [MProg.isDet, MProg.write]
      rw [appendUnaryCopy_isDet, appendUnaryConst_isDet, appendUnaryConst_isDet,
        repeatProg_isDet d (mulUnaryStep_isDet hA tOut tBase tTmp),
        repeatProg_isDet c (appendUnaryCopy_isDet hA tOut tTmp),
        writeBaseZero_isDet, clearTape_isDet, clearTape_isDet, appendUnaryConst_isDet]; rfl

/-- Big-step specification of `computePolyUnary`: produces a unary tape of exact length
    `polyBound c d n` on `tOut` while preserving all heads and all tapes other than `tOut`,
    `tBase`, and `tTmp`, requiring only `polyBound c d n < S`. -/
theorem computePolyUnary_eval {k alpha S c d n : Nat} (hA : 3 <= alpha)
    {tIn tOut tBase tTmp : Fin k} {st : MState k alpha}
    (hIB : Not (tIn = tBase))
    (hOB : Not (tOut = tBase)) (hOT : Not (tOut = tTmp)) (hBT : Not (tBase = tTmp))
    (hsp : st.InSpace S)
    (hhI : st.heads tIn = 0) (hhO : st.heads tOut = 0)
    (hhB : st.heads tBase = 0) (hhT : st.heads tTmp = 0)
    (huI : IsUnaryLen (st.tapes tIn) n) (hBound : polyBound c d n < S) :
    exists stEnd : MState k alpha,
      EvalMProg S (computePolyUnary c d hA tIn tOut tBase tTmp) st stEnd /\
      IsUnaryLen (stEnd.tapes tOut) (polyBound c d n) /\
      (forall t, stEnd.heads t = st.heads t) /\
      (forall t, Not (t = tOut) -> Not (t = tBase) -> Not (t = tTmp) -> stEnd.tapes t = st.tapes t) := by
  have hwr0U : forall (s : MState k alpha) (t : Fin k), s.heads t = 0 ->
      IsUnaryLen ((s.write t (Fin.mk 0 (by omega))).tapes t) 0 := fun s t hht =>
    And.intro (fun _ hi => by omega) (by dsimp only [MState.write]; rw [ite_eq_left rfl, hht, writeTape_self])
  have hwrNe : forall (s : MState k alpha) {t1 t2 : Fin k} (v : Fin alpha), Not (t2 = t1) ->
      (s.write t1 v).tapes t2 = s.tapes t2 := fun s _ _ v hne => by
    dsimp only [MState.write]; exact ite_eq_right hne
  dsimp only [computePolyUnary]; by_cases hc : c = 0
  . rw [ite_eq_left hc]; subst hc
    have hwr := EvalMProg.write (t := tOut) (v := Fin.mk 0 (by omega)) hsp
    refine Exists.intro _ (And.intro hwr (And.intro ?_ (And.intro (fun _ => rfl) (fun t htO _ _ => by
      dsimp only [MState.write]; exact ite_eq_right htO))))
    have hz : polyBound 0 d n = 0 := by dsimp only [polyBound]; omega
    rw [hz]; exact hwr0U st tOut hhO
  . rw [ite_eq_right hc]; by_cases hd : d = 0
    . rw [ite_eq_left hd]; subst hd
      have hpb : polyBound c 0 n = 2 * c := by dsimp only [polyBound]; rw [Nat.pow_zero, Nat.mul_one]; omega
      have hwr := EvalMProg.write (t := tOut) (v := Fin.mk 0 (by omega)) hsp
      have happ := appendUnaryConst_eval hA (n := 0) (m := 2 * c) (t := tOut)
        (evalMProg_inSpace hwr).2 hhO (by omega) (hwr0U st tOut hhO)
      refine Exists.intro _ (And.intro (EvalMProg.seq hwr happ.1) (And.intro ?_
        (And.intro (fun _ => rfl) (fun t htO _ _ => by
          dsimp only [MState.setTape, MState.write]; rw [ite_eq_right htO, ite_eq_right htO]))))
      rw [hpb, MState.setTape_tapes_self]; simpa only [Nat.zero_add] using happ.2
    . rw [ite_eq_right hd]
      have hPowGe : n + 1 <= (n + 1) ^ d := by
        have := Nat.pow_le_pow_right (Nat.succ_pos n) (by omega : 1 <= d); rw [Nat.pow_one] at this; exact this
      have hPowLe : (n + 1) ^ d <= c * (n + 1) ^ d := by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right ((n + 1) ^ d) (by omega : 1 <= c)
      have hProdLt : c * (n + 1) ^ d < S := by dsimp only [polyBound] at hBound; omega
      have hBaseLt : n + 1 < S := by omega
      have hPowLt : (n + 1) ^ d < S := by omega
      have h1 := EvalMProg.write (t := tBase) (v := Fin.mk 0 (by omega)) hsp
      have h2 := appendUnaryCopy_eval hA (a := n) (b := 0) hIB (evalMProg_inSpace h1).2 hhI hhB (by omega) (by omega)
        (by dsimp only [MState.write]; rw [ite_eq_right hIB]; exact huI) (hwr0U st tBase hhB)
      have h3 := appendUnaryConst_eval hA (n := n) (m := 1) (t := tBase) (evalMProg_inSpace h2.1).2 hhB hBaseLt
        (by rw [MState.setTape_tapes_self]; simpa only [Nat.zero_add] using h2.2)
      have h4 := EvalMProg.write (t := tOut) (v := Fin.mk 0 (by omega)) (evalMProg_inSpace h3.1).2
      have h5 := appendUnaryConst_eval hA (n := 0) (m := 1) (t := tOut) (evalMProg_inSpace h4).2 hhO (by omega)
        (hwr0U _ tOut hhO)
      have h6 := EvalMProg.write (t := tTmp) (v := Fin.mk 0 (by omega)) (evalMProg_inSpace h5.1).2
      let invPow (j : Nat) (s : MState k alpha) : Prop :=
        (forall t, s.heads t = st.heads t) /\
        (forall t, Not (t = tOut) -> Not (t = tBase) -> Not (t = tTmp) -> s.tapes t = st.tapes t) /\
        IsUnaryLen (s.tapes tBase) (n + 1) /\ IsUnaryLen (s.tapes tTmp) 0 /\
        IsUnaryLen (s.tapes tOut) ((n + 1) ^ j)
      cases repeatProg_eval (R := invPow) d (evalMProg_inSpace h6).2 (by
        refine And.intro (fun _ => rfl) (And.intro (fun t htO htB htT => ?_) (And.intro ?_ (And.intro ?_ ?_)))
        . dsimp only [MState.write, MState.setTape]
          rw [ite_eq_right htT, ite_eq_right htO, ite_eq_right htO,
            ite_eq_right htB, ite_eq_right htB, ite_eq_right htB]
        . rw [hwrNe _ _ hBT, MState.setTape_tapes_ne _ _ (fun h => hOB h.symm),
            hwrNe _ _ (fun h => hOB h.symm), MState.setTape_tapes_self]
          exact h3.2
        . exact hwr0U _ tTmp hhT
        . rw [hwrNe _ _ hOT, MState.setTape_tapes_self, Nat.pow_zero]
          simpa only [Nat.zero_add] using h5.2) (fun j s hj hs hIj => by
        have hjl : (n + 1) ^ j <= (n + 1) ^ d := Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_of_lt hj)
        have hj1l : (n + 1) ^ (j + 1) <= (n + 1) ^ d := Nat.pow_le_pow_right (Nat.succ_pos n) hj
        cases mulUnaryStep_eval hA (a := (n + 1) ^ j) (b := n + 1) hOB hOT hBT hs
          (hIj.1 tOut |>.trans hhO) (hIj.1 tBase |>.trans hhB) (hIj.1 tTmp |>.trans hhT)
          (Nat.lt_of_le_of_lt hjl hPowLt) hBaseLt (by rw [<- Nat.pow_succ]; exact Nat.lt_of_le_of_lt hj1l hPowLt)
          hIj.2.2.2.2 hIj.2.2.1 hIj.2.2.2.1 with | intro fA hf => cases hf with | intro fT hM =>
        refine Exists.intro _ (And.intro hM.1 (And.intro hIj.1 (And.intro (fun t htO htB htT => ?_)
          (And.intro ?_ (And.intro ?_ ?_)))))
        . dsimp only [MState.setTape]; rw [ite_eq_right htT, ite_eq_right htO]; exact hIj.2.1 t htO htB htT
        . dsimp only [MState.setTape]; rw [ite_eq_right hBT, ite_eq_right (fun h => hOB h.symm)]; exact hIj.2.2.1
        . rw [MState.setTape_tapes_self]; exact hM.2.2
        . rw [MState.setTape_tapes_ne _ _ hOT, MState.setTape_tapes_self, Nat.pow_succ]; exact hM.2.1) with
      | intro s7 hs7 =>
      let invMul (j : Nat) (s : MState k alpha) : Prop :=
        (forall t, s.heads t = st.heads t) /\
        (forall t, Not (t = tOut) -> Not (t = tBase) -> Not (t = tTmp) -> s.tapes t = st.tapes t) /\
        IsUnaryLen (s.tapes tBase) (n + 1) /\ IsUnaryLen (s.tapes tOut) ((n + 1) ^ d) /\
        IsUnaryLen (s.tapes tTmp) (j * (n + 1) ^ d)
      have hInvMul0 : invMul 0 s7 := And.intro hs7.2.1 (And.intro hs7.2.2.1
        (And.intro hs7.2.2.2.1 (And.intro hs7.2.2.2.2.2 (by rw [Nat.zero_mul]; exact hs7.2.2.2.2.1))))
      cases repeatProg_eval (R := invMul) c (evalMProg_inSpace hs7.1).2 hInvMul0 (fun j s hj hs hIj => by
        have hmul : (j + 1) * (n + 1) ^ d <= c * (n + 1) ^ d := Nat.mul_le_mul_right _ hj
        rw [Nat.add_mul, Nat.one_mul] at hmul
        have happ := appendUnaryCopy_eval hA (a := (n + 1) ^ d) (b := j * (n + 1) ^ d) hOT hs
          (hIj.1 tOut |>.trans hhO) (hIj.1 tTmp |>.trans hhT) hPowLt (by omega) hIj.2.2.2.1 hIj.2.2.2.2
        refine Exists.intro _ (And.intro happ.1 (And.intro hIj.1 (And.intro (fun t htO htB htT => ?_)
          (And.intro ?_ (And.intro ?_ ?_)))))
        . dsimp only [MState.setTape]; rw [ite_eq_right htT]; exact hIj.2.1 t htO htB htT
        . dsimp only [MState.setTape]; rw [ite_eq_right hBT]; exact hIj.2.2.1
        . dsimp only [MState.setTape]; rw [ite_eq_right hOT]; exact hIj.2.2.2.1
        . rw [MState.setTape_tapes_self, Nat.add_mul, Nat.one_mul]; exact happ.2) with
      | intro s8 hs8 =>
      have h9 := writeBaseZero_eval hA (tLen := tTmp) (tDst := tOut) (fun h => hOT h.symm)
        (evalMProg_inSpace hs8.1).2 (hs8.2.1 tTmp |>.trans hhT) (hs8.2.1 tOut |>.trans hhO) hProdLt hs8.2.2.2.2.2
      have h10 := clearTape_eval (by omega) (t := tTmp) (evalMProg_inSpace h9).2 (hs8.2.1 tTmp |>.trans hhT) hProdLt
        (by rw [MState.setTape_tapes_ne _ _ (fun h => hOT h.symm)]; exact hs8.2.2.2.2.2)
      have h11 := clearTape_eval (by omega) (t := tBase) (evalMProg_inSpace h10).2 (hs8.2.1 tBase |>.trans hhB) hBaseLt
        (by rw [MState.setTape_tapes_ne _ _ hBT, MState.setTape_tapes_ne _ _ (fun h => hOB h.symm)]; exact hs8.2.2.2.1)
      have h12 := appendUnaryConst_eval hA (n := c * (n + 1) ^ d) (m := c) (t := tOut)
        (evalMProg_inSpace h11).2 (hs8.2.1 tOut |>.trans hhO) hBound
        (by
          rw [MState.setTape_tapes_ne _ _ hOB, MState.setTape_tapes_ne _ _ hOT, MState.setTape_tapes_self]
          exact (isBaseNum_writeBaseZero hA (B := 2) (by omega) (s8.tapes tOut)).1.toUnaryLen)
      refine Exists.intro _ (And.intro
        (EvalMProg.seq h1 (EvalMProg.seq h2.1 (EvalMProg.seq h3.1 (EvalMProg.seq h4 (EvalMProg.seq h5.1
          (EvalMProg.seq h6 (EvalMProg.seq hs7.1 (EvalMProg.seq hs8.1
            (EvalMProg.seq h9 (EvalMProg.seq h10 (EvalMProg.seq h11 h12.1)))))))))))
        (And.intro (by rw [MState.setTape_tapes_self]; exact h12.2)
          (And.intro hs8.2.1 (fun t htO htB htT => ?_))))
      dsimp only [MState.setTape]
      rw [ite_eq_right htO, ite_eq_right htB, ite_eq_right htT, ite_eq_right htO]
      exact hs8.2.2.1 t htO htB htT

end PNP.DaviaudPT25
