import PNP.UniformOUHLooseEvalTrees

/-!
# Uniform Clocked `evalCertTree` Inductive Step Compiler (`§5`)

This module extends `PNP.UniformOUHLooseEvalTrees` with the inductive-step compiler
`compileEvalCertTreeStep` and the full recursive compiler `compileEvalCertTree` for
`evalCertTreeFn p₀ ct₀ kt₀ M tower`.
-/

namespace PNP.UniformOUHLooseCertStep

open PNP.OracleCircuit hiding Word
open PNP.FiniteSearch
open PNP.BinaryMachine hiding Word
open PNP.BinarySubroutineComposition
open PNP.BinaryBlock
open PNP.ClockedSearch
open PNP.FramedCallLayout
open PNP.SATCertificate hiding Word
open PNP.ConstructiveKarpLipton hiding Word
open PNP.SATUniversalSearch
open PNP.OptimalProofSystems
open PNP.KannanTheorem hiding Word
open PNP.SymmetricAlternationKannan hiding Word
open PNP.UniformOMCollapse hiding Word
open PNP.ClockedAlternationCore hiding Word
open PNP.ClockedAlternationHierarchy
open PNP.UniformOUP
open PNP.UniformOUHHierarchy
open PNP.UniformOUHCollapse
open PNP.UniformOUHMainTheorems
open PNP.UniformOUHTallyCollapse
open PNP.UniformOUHTallyClosure
open PNP.UniformOUHCanonicalCollapse
open PNP.UniformOUHCanonicalOptP
open PNP.UniformOUHCanonicalEquiv
open PNP.UniformOUHLooseOptP
open PNP.UniformOUHLooseCollapse
open PNP.UniformOUHLooseEvaluators
open PNP.UniformOUHLooseTreeExtract
open PNP.UniformOUHLooseEvalTrees

section CertTreeStepRegisters

/-- Register holding input query packet `pkt` in `evalCertTreeStepSB`. -/
abbrev ecPkt : Fin 46 := ⟨12, by omega⟩
/-- Register holding reversed answer prefix `ansRev` in `evalCertTreeStepSB`. -/
abbrev ecAnsRev : Fin 46 := ⟨13, by omega⟩
/-- Output register alias (`⟨13, _⟩`) in `evalCertTreeStepSB`. -/
abbrev ecOut : Fin 46 := ⟨13, by omega⟩
/-- Register holding current oracle query `q` in `evalCertTreeStepSB`. -/
abbrev ecQ : Fin 46 := ⟨14, by omega⟩
/-- Register holding subroutine argument packet in `evalCertTreeStepSB`. -/
abbrev ecSubArg : Fin 46 := ⟨15, by omega⟩
/-- Register holding subroutine result packet in `evalCertTreeStepSB`. -/
abbrev ecSubOut : Fin 46 := ⟨16, by omega⟩
/-- Register holding subroutine index scratch in `evalCertTreeStepSB`. -/
abbrev ecSubIdx : Fin 46 := ⟨17, by omega⟩
/-- Register holding subroutine temporary scratch in `evalCertTreeStepSB`. -/
abbrev ecSubTmp : Fin 46 := ⟨18, by omega⟩
/-- Register holding subroutine call scratch in `evalCertTreeStepSB`. -/
abbrev ecSubCall : Fin 46 := ⟨19, by omega⟩
/-- Primary scratch register in `evalCertTreeStepSB`. -/
abbrev ecScr : Fin 46 := ⟨20, by omega⟩
/-- Secondary scratch register in `evalCertTreeStepSB`. -/
abbrev ecScr2 : Fin 46 := ⟨21, by omega⟩
/-- Register holding unary remaining-query counter in `evalCertTreeStepSB`. -/
abbrev ecRem : Fin 46 := ⟨22, by omega⟩
/-- Register holding current-level witness `S_lvl` in `evalCertTreeStepSB`. -/
abbrev ecSLvl : Fin 46 := ⟨23, by omega⟩
/-- Register holding remaining-levels witness `sRest` in `evalCertTreeStepSB`. -/
abbrev ecSRest : Fin 46 := ⟨24, by omega⟩
/-- Register holding expected boolean `expB` in `evalCertTreeStepSB`. -/
abbrev ecExp : Fin 46 := ⟨25, by omega⟩
private abbrev ecSeen : Fin 46 := ⟨26, by omega⟩
/-- Register holding certificate list in `evalCertTreeStepSB`. -/
abbrev ecCert : Fin 46 := ⟨27, by omega⟩
/-- Register holding query tree list in `evalCertTreeStepSB`. -/
abbrev ecTree : Fin 46 := ⟨28, by omega⟩
/-- Register holding current-level output witness `dLvl` in `evalCertTreeStepSB`. -/
abbrev ecDLvl : Fin 46 := ⟨29, by omega⟩
/-- Register holding remaining-levels output witness `dRest` in `evalCertTreeStepSB`. -/
abbrev ecDRest : Fin 46 := ⟨30, by omega⟩
/-- Register holding failure flag `[true]` in `evalCertTreeStepSB`. -/
abbrev ecFail : Fin 46 := ⟨31, by omega⟩
private abbrev ecQC : Fin 46 := ⟨32, by omega⟩
private abbrev ecCertTl : Fin 46 := ⟨33, by omega⟩
private abbrev ecQT : Fin 46 := ⟨34, by omega⟩
private abbrev ecTreeTl : Fin 46 := ⟨35, by omega⟩
private abbrev ecB : Fin 46 := ⟨36, by omega⟩
private abbrev ecPay : Fin 46 := ⟨37, by omega⟩
/-- First unpack scratch register in `evalCertTreeStepSB`. -/
abbrev ecU1 : Fin 46 := ⟨38, by omega⟩
/-- Second unpack scratch register in `evalCertTreeStepSB`. -/
abbrev ecU2 : Fin 46 := ⟨39, by omega⟩
/-- Third unpack scratch register in `evalCertTreeStepSB`. -/
abbrev ecU3 : Fin 46 := ⟨40, by omega⟩
/-- Fourth unpack scratch register in `evalCertTreeStepSB`. -/
abbrev ecU4 : Fin 46 := ⟨41, by omega⟩
/-- Witness register in `evalCertTreeStepSB`. -/
abbrev ecW : Fin 46 := ⟨42, by omega⟩
private abbrev ecPosC : Fin 46 := ⟨43, by omega⟩
private abbrev ecPosT : Fin 46 := ⟨44, by omega⟩
private abbrev ecExtra : Fin 46 := ⟨45, by omega⟩

/-- Canonical `SBState 46` invariant maintained across iterations of `evalCertTreeStepSB`. -/
def ecState (pkt sLvl sRest : Word) (expB : Bool)
    (ansRev seenQB : Word) (rem : Nat) (curCert curTree dLvl dRest : Word) : SBState 46 := fun r =>
  if r = ecPkt then pkt else if r = ecAnsRev then ansRev
  else if r = ecRem then List.replicate rem true
  else if r = ecSLvl then sLvl else if r = ecSRest then sRest
  else if r = ecExp then [expB] else if r = ecSeen then seenQB
  else if r = ecCert then curCert else if r = ecTree then curTree
  else if r = ecDLvl then dLvl else if r = ecDRest then dRest else []

private def ecBranchPreState (pkt sLvl sRest : Word) (expB : Bool)
    (ansRev seenQB : Word) (rem : Nat) (tlCert qTree tlTree payC dLvl dRest : Word) : SBState 46 := fun r =>
  if r = ecPkt then pkt else if r = ecAnsRev then ansRev
  else if r = ecRem then List.replicate rem true
  else if r = ecSLvl then sLvl else if r = ecSRest then sRest
  else if r = ecExp then [expB] else if r = ecSeen then seenQB
  else if r = ecCertTl then tlCert else if r = ecQT then qTree else if r = ecTreeTl then tlTree
  else if r = ecPay then payC else if r = ecDLvl then dLvl else if r = ecDRest then dRest else []

private def ecAdvPreState (pkt sLvl sRest : Word) (expB : Bool)
    (ansRev seenQB : Word) (rem : Nat) (tlCert tlTree dLvl dRest q : Word) : SBState 46 := fun r =>
  if r = ecPkt then pkt else if r = ecAnsRev then ansRev else if r = ecQ then q
  else if r = ecRem then List.replicate rem true
  else if r = ecSLvl then sLvl else if r = ecSRest then sRest
  else if r = ecExp then [expB] else if r = ecSeen then seenQB
  else if r = ecCertTl then tlCert else if r = ecTreeTl then tlTree
  else if r = ecDLvl then dLvl else if r = ecDRest then dRest else []

private def ecPosPreState (pkt sLvl sRest : Word) (expB : Bool)
    (ansRev seenQB : Word) (rem : Nat) (tlCert tlTree posSlot dLvl midDRest q : Word) : SBState 46 := fun r =>
  if r = ecPkt then pkt else if r = ecAnsRev then ansRev else if r = ecQ then q
  else if r = ecRem then List.replicate rem true
  else if r = ecSLvl then sLvl else if r = ecSRest then sRest
  else if r = ecExp then [expB] else if r = ecSeen then seenQB
  else if r = ecCertTl then tlCert else if r = ecTreeTl then tlTree
  else if r = ecU2 then posSlot else if r = ecDLvl then dLvl else if r = ecDRest then midDRest else []

/-- Register-length capacity bound `ecMcap` for a call to `evalCertTreeStepSB`. -/
def ecMcap (M : ClockedOracleMachine) (pkt : Word) (argL : Nat) : Nat :=
  M.queryCount pkt * (4 * M.maxQueryLen pkt + 6) + M.queryCount pkt + M.maxQueryLen pkt + argL + 2

private lemma ecBase_cost (mcap decBd : Nat) (dM : Nat) (hdec : decBd ≤ dM)
    (h1 : 1 ≤ mcap) :
    1 + (1 + (3 * mcap + 2 + (14 * mcap + 7 * mcap + 20 + (2 * mcap + 2 +
      (decBd + (2 * (2 * mcap + mcap + 1) + 2 + (5 + 1))))))) ≤ dM + 200 * mcap := by
  linarith

private lemma ecAdvance_cost (mcap : Nat) (h1 : 1 ≤ mcap) :
    1 + (1 + (14 * mcap + 7 * 1 + 20 + (2 * mcap + 2 + (2 * 1 + 2 +
      (14 * (2 * mcap + 1 + 1) + 7 * mcap + 20 + (2 * (2 * mcap + 1 + 1) + 2 +
        (2 * mcap + 2 + (6 * (2 * (2 * mcap + 1 + 1) + mcap + 1) + 4 +
          (6 * mcap + 4 + (6 * mcap + 4 + 1)))))))))) ≤ 300 * mcap := by
  linarith

private lemma ecBuildQ_cost (mcap bdBq bdCs : Nat) (mBq mCs : Nat)
    (hbq : bdBq ≤ mBq) (hcs : bdCs ≤ mCs) (h1 : 1 ≤ mcap) :
    bdBq + (1 + (14 * mcap + 7 * 1 + 20 + (2 * 1 + 2 +
      (14 * (2 * mcap + 1 + 1) + 7 * mcap + 20 + (2 * (2 * mcap + 1 + 1) + 2 +
        (bdCs + (2 * (2 * (2 * mcap + 1 + 1) + mcap + 1) + 2 + 2))))))) ≤
    mBq + mCs + 300 * mcap := by
  linarith

private lemma ecTrueBranch_cost (mcap bdBqCs bdChk bdSub bdAdv : Nat)
    (mBqCs mChk mSub : Nat)
    (h1 : bdBqCs ≤ mBqCs) (h2 : bdChk ≤ mChk) (h3 : bdSub ≤ mSub)
    (h4 : bdAdv ≤ 300 * mcap) (hm : 1 ≤ mcap) :
    20 * mcap + 30 + (20 * mcap + 30 + (1 + (2 * mcap + 2 +
      (bdBqCs + (bdChk + (14 * mcap + 7 * mcap + 20 + (2 * mcap + 2 +
        (14 * mcap + 7 * mcap + 20 + (2 * mcap + 2 + (2 * mcap + 2 +
          (1 + (14 * mcap + 7 * mcap + 20 + (2 * mcap + 2 + (2 * mcap + 2 +
            (14 * 1 + 7 * (2 * mcap + mcap + 1) + 20 + (2 * 1 + 2 +
              (2 * (2 * mcap + mcap + 1) + 2 + (14 * (2 * mcap + mcap + 1) +
                7 * (2 * mcap + mcap + 1) + 20 + (2 * (2 * mcap + mcap + 1) + 2 +
                  (2 * (2 * mcap + mcap + 1) + 2 + (14 * (2 * mcap + mcap + 1) +
                    7 * (2 * (2 * mcap + mcap + 1) + (2 * 1 + (2 * mcap + mcap + 1) + 1) + 1) + 20 +
                      (2 * (2 * mcap + mcap + 1) + 2 +
                        (2 * (2 * (2 * mcap + mcap + 1) + (2 * 1 + (2 * mcap + mcap + 1) + 1) + 1) + 2 +
                          (bdSub + (2 * (2 * (2 * mcap + mcap + 1) +
                            (2 * (2 * mcap + mcap + 1) + (2 * 1 + (2 * mcap + mcap + 1) + 1) + 1) + 1) + 2 +
                            (2 * mcap + 2 + (6 * mcap + 4 + bdAdv))))))))))))))))))))))))))) ≤
    mBqCs + mChk + mSub + 1200 * mcap := by
  linarith

private lemma ecPosBranch_cost (mcap bdChk bdSub bdAdv : Nat) (mChk mSub : Nat)
    (h1 : bdChk ≤ mChk) (h2 : bdSub ≤ mSub) (h3 : bdAdv ≤ 300 * mcap) (hm : 1 ≤ mcap) :
    20 * mcap + 30 + (5 + (2 * mcap + 2 + (20 * mcap + 30 + (20 * mcap + 30 +
      (bdChk + (14 * mcap + 7 * mcap + 20 + (2 * mcap + 2 +
        (14 * mcap + 7 * mcap + 20 + (2 * mcap + 2 + (2 * mcap + 2 +
          (1 + (14 * mcap + 7 * mcap + 20 + (2 * mcap + 2 + (2 * mcap + 2 +
            (14 * 1 + 7 * (2 * mcap + mcap + 1) + 20 + (2 * 1 + 2 +
              (2 * (2 * mcap + mcap + 1) + 2 + (14 * (2 * mcap + mcap + 1) +
                7 * (2 * mcap + mcap + 1) + 20 + (2 * (2 * mcap + mcap + 1) + 2 +
                  (2 * (2 * mcap + mcap + 1) + 2 + (14 * (2 * mcap + mcap + 1) +
                    7 * (2 * (2 * mcap + mcap + 1) + (2 * 1 + (2 * mcap + mcap + 1) + 1) + 1) + 20 +
                      (2 * (2 * mcap + mcap + 1) + 2 +
                        (2 * (2 * (2 * mcap + mcap + 1) + (2 * 1 + (2 * mcap + mcap + 1) + 1) + 1) + 2 +
                          (bdSub + (2 * (2 * (2 * mcap + mcap + 1) +
                            (2 * (2 * mcap + mcap + 1) + (2 * 1 + (2 * mcap + mcap + 1) + 1) + 1) + 1) + 2 +
                            (2 * mcap + 2 + (6 * mcap + 4 + (14 * mcap + 7 * mcap + 20 +
                              (2 * mcap + 2 + (2 * mcap + 2 + (6 * (2 * mcap + mcap + 1) + 4 +
                                bdAdv))))))))))))))))))))))))))))))) ≤
    mChk + mSub + 1200 * mcap := by
  linarith

private lemma ecFalseBranch_cost (mcap bdBqCs bdEvn bdTail : Nat) (mBqCs mEvn mTail : Nat)
    (h1 : bdBqCs ≤ mBqCs) (h2 : bdEvn ≤ mEvn) (h3 : bdTail ≤ mTail) (hm : 1 ≤ mcap) :
    bdBqCs + (20 * mcap + 30 + (14 * mcap + 7 * mcap + 20 + (2 * mcap + 2 +
      (14 * mcap + 7 * mcap + 20 + (2 * mcap + 2 + (14 * mcap + 7 * mcap + 20 +
        (2 * mcap + 2 + (2 * mcap + 2 + (14 * (2 * mcap + mcap + 1) +
          7 * (2 * mcap + mcap + 1) + 20 + (2 * (2 * mcap + mcap + 1) + 2 +
            (2 * (2 * mcap + mcap + 1) + 2 + (14 * (2 * mcap + mcap + 1) +
              7 * (2 * (2 * mcap + mcap + 1) + (2 * mcap + mcap + 1) + 1) + 20 +
                (2 * (2 * mcap + mcap + 1) + 2 +
                  (2 * (2 * (2 * mcap + mcap + 1) + (2 * mcap + mcap + 1) + 1) + 2 +
                    (bdEvn + (2 * (2 * (2 * mcap + mcap + 1) +
                      (2 * (2 * mcap + mcap + 1) + (2 * mcap + mcap + 1) + 1) + 1) + 2 +
                        (2 * mcap + 2 + (6 * mcap + 4 + (5 + bdTail))))))))))))))))))) ≤
    mBqCs + mEvn + mTail + 1200 * mcap := by
  linarith

private def ecBaseZeroSB (M : ClockedOracleMachine) : StackBlock 46 2 :=
  let decArg := sbSeq1 (sbRevInto 46 ecAnsRev ecU1)
    (sbSeq1 (sbPackPair 46 ecPkt ecU1 ecSubArg ecScr) (sbClear 46 ecU1))
  let checkExp (b : Bool) : StackBlock 46 2 :=
    sbSeq2 (sbEqSingleton 46 ecExp b)
      (sbRet 0)
      (sbSeq1 (.push ecFail true) (sbRet 0))
  let failZero : StackBlock 46 2 := sbSeq1 (.push ecFail true) (sbRet 0)
  sbSeq2 (sbIsNil 46 ecCert)
    (sbSeq2 (sbIsNil 46 ecTree)
      (sbSeq1 decArg
        (sbSeq3 (sbRunClockedBM M.p_dec M.cd M.kd 34 ecSubArg)
          (sbSeq1 (sbClear 46 ecSubArg) (checkExp true))
          (sbSeq1 (sbClear 46 ecSubArg) (checkExp false))
          (sbSeq1 (sbClear 46 ecSubArg) (checkExp false))))
      failZero)
    failZero

private lemma ecBaseZero_spec (M : ClockedOracleMachine) (Cd Dd : Nat)
    (hDec : ∀ (st : SBState 46), (∀ r : Fin 46, r.val < 12 → st r = []) →
      SB (sbRunClockedBM M.p_dec M.cd M.kd 34 ecSubArg) st
        (match BinaryMachine.evaluate M.p_dec (st ecSubArg) (bmClock M.cd M.kd (st ecSubArg)) with
         | some true => 0 | some false => 1 | none => 2)
        st (Cd * ((st ecSubArg).length + 2) ^ Dd))
    (mcap : Nat) (pkt sLvl sRest : Word) (expB : Bool)
    (ansRev seenQB curCert curTree dLvl dRest : Word)
    (hpL : pkt.length ≤ mcap) (haL : ansRev.length ≤ mcap)
    (h1m : 1 ≤ mcap) :
    let st0 := ecState pkt sLvl sRest expB ansRev seenQB 0 curCert curTree dLvl dRest
    let ok := curCert == [] && curTree == [] &&
      (decide (BinaryMachine.evaluate M.p_dec (pairPacket pkt ansRev.reverse)
        (bmClock M.cd M.kd (pairPacket pkt ansRev.reverse)) = some true) == expB)
    ∃ sf, (if ok then sf ecOut = [] ∧ sf ecScr = [] ∧ sf ecDLvl = dLvl ∧ sf ecDRest = dRest ∧
        sf ecFail = [] else sf ecFail = [true]) ∧
      SB (ecBaseZeroSB M) st0 0 sf (Cd * (4 * mcap + 2) ^ Dd + 200 * mcap) := by
  intro st0 ok
  have hst0_low : ∀ r : Fin 46, r.val < 12 → st0 r = [] := fun r hr => by
    simp [st0, ecState, Fin.ext_iff, show r.val ≠ 12 by omega, show r.val ≠ 13 by omega,
      show r.val ≠ 22 by omega, show r.val ≠ 23 by omega, show r.val ≠ 24 by omega,
      show r.val ≠ 25 by omega, show r.val ≠ 26 by omega, show r.val ≠ 27 by omega,
      show r.val ≠ 28 by omega, show r.val ≠ 29 by omega, show r.val ≠ 30 by omega]
  have eiC := sb_isNil ecCert st0
  have hC0 : st0 ecCert = curCert := by
    simp [st0, ecState, show ecCert ≠ ecPkt by decide, show ecCert ≠ ecAnsRev by decide,
      show ecCert ≠ ecRem by decide, show ecCert ≠ ecSLvl by decide, show ecCert ≠ ecSRest by decide,
      show ecCert ≠ ecExp by decide, show ecCert ≠ ecSeen by decide]
  rw [hC0] at eiC
  by_cases hC : curCert = []
  · subst hC; simp only [beq_self_eq_true] at eiC
    have eiT := sb_isNil ecTree st0
    have hT0 : st0 ecTree = curTree := by
      simp [st0, ecState, show ecTree ≠ ecPkt by decide, show ecTree ≠ ecAnsRev by decide,
        show ecTree ≠ ecRem by decide, show ecTree ≠ ecSLvl by decide, show ecTree ≠ ecSRest by decide,
        show ecTree ≠ ecExp by decide, show ecTree ≠ ecSeen by decide, show ecTree ≠ ecCert by decide]
    rw [hT0] at eiT
    by_cases hT : curTree = []
    · subst hT; simp only [beq_self_eq_true] at eiT
      have erev := sb_revInto (k := 46) (src := ecAnsRev) (dst := ecU1) (by decide) st0
      have hA0 : st0 ecAnsRev = ansRev := by simp [st0, ecState, show ecAnsRev ≠ ecPkt by decide]
      have hU0 : st0 ecU1 = [] := by
        simp [st0, ecState, show ecU1 ≠ ecPkt by decide, show ecU1 ≠ ecAnsRev by decide,
          show ecU1 ≠ ecRem by decide, show ecU1 ≠ ecSLvl by decide, show ecU1 ≠ ecSRest by decide,
          show ecU1 ≠ ecExp by decide, show ecU1 ≠ ecSeen by decide, show ecU1 ≠ ecCert by decide,
          show ecU1 ≠ ecTree by decide, show ecU1 ≠ ecDLvl by decide, show ecU1 ≠ ecDRest by decide]
      rw [hA0, hU0, List.append_nil] at erev
      let s1 := sbUpd (sbUpd st0 ecAnsRev []) ecU1 ansRev.reverse
      have epk := sb_packPair (k := 46) (u := ecPkt) (r_v := ecU1) (out := ecSubArg) (scr := ecScr)
        (by decide) (by decide) (by decide) (by decide) (by decide) s1 (by
          simp [s1, st0, ecState, sbUpd, show ecScr ≠ ecU1 by decide, show ecScr ≠ ecAnsRev by decide,
            show ecScr ≠ ecPkt by decide, show ecScr ≠ ecRem by decide, show ecScr ≠ ecSLvl by decide,
            show ecScr ≠ ecSRest by decide, show ecScr ≠ ecExp by decide, show ecScr ≠ ecSeen by decide,
            show ecScr ≠ ecCert by decide, show ecScr ≠ ecTree by decide, show ecScr ≠ ecDLvl by decide,
            show ecScr ≠ ecDRest by decide])
      rw [show s1 ecPkt = pkt by simp [s1, st0, ecState, sbUpd, show ecPkt ≠ ecU1 by decide,
          show ecPkt ≠ ecAnsRev by decide],
        show s1 ecU1 = ansRev.reverse by simp [s1],
        show s1 ecSubArg = [] by
          simp [s1, st0, ecState, sbUpd, show ecSubArg ≠ ecU1 by decide, show ecSubArg ≠ ecAnsRev by decide,
            show ecSubArg ≠ ecPkt by decide, show ecSubArg ≠ ecRem by decide, show ecSubArg ≠ ecSLvl by decide,
            show ecSubArg ≠ ecSRest by decide, show ecSubArg ≠ ecExp by decide, show ecSubArg ≠ ecSeen by decide,
            show ecSubArg ≠ ecCert by decide, show ecSubArg ≠ ecTree by decide, show ecSubArg ≠ ecDLvl by decide,
            show ecSubArg ≠ ecDRest by decide],
        List.append_nil] at epk
      let decPkt := pairPacket pkt ansRev.reverse
      let s2 := sbUpd s1 ecSubArg decPkt
      have ecU := sb_clear ecU1 s2
      rw [show s2 ecU1 = ansRev.reverse by simp [s2, s1, sbUpd, show ecU1 ≠ ecSubArg by decide]] at ecU
      let s3 := sbUpd s2 ecU1 []
      have hs3_arg : s3 ecSubArg = decPkt := by simp [s3, s2, sbUpd, show ecSubArg ≠ ecU1 by decide]
      have hs3_low : ∀ r : Fin 46, r.val < 12 → s3 r = [] := fun r hr => by
        simp [s3, s2, s1, sbUpd, show r ≠ ecU1 by intro h; rw [h] at hr; exact absurd hr (by decide),
          show r ≠ ecSubArg by intro h; rw [h] at hr; exact absurd hr (by decide),
          show r ≠ ecAnsRev by intro h; rw [h] at hr; exact absurd hr (by decide),
          hst0_low r hr]
      have edec := hDec s3 hs3_low; rw [hs3_arg] at edec
      have hdec_bd : decPkt.length + 2 ≤ 4 * mcap + 2 := by
        dsimp only [decPkt]; rw [pairPacket_length, List.length_reverse]; omega
      have hdb : Cd * (decPkt.length + 2) ^ Dd ≤ Cd * (4 * mcap + 2) ^ Dd :=
        Nat.mul_le_mul_left Cd (Nat.pow_le_pow_left hdec_bd Dd)
      have ecA := sb_clear ecSubArg s3; rw [hs3_arg] at ecA
      let s4 := sbUpd s3 ecSubArg []
      have hs4_out : s4 ecOut = [] := by
        simp [s4, s3, s2, s1, sbUpd, show ecOut ≠ ecSubArg by decide, show ecOut ≠ ecU1 by decide]
      have hs4_scr : s4 ecScr = [] := by
        simp [s4, s3, s2, s1, sbUpd, st0, ecState, show ecScr ≠ ecSubArg by decide,
          show ecScr ≠ ecU1 by decide, show ecScr ≠ ecAnsRev by decide, show ecScr ≠ ecPkt by decide,
          show ecScr ≠ ecRem by decide, show ecScr ≠ ecSLvl by decide, show ecScr ≠ ecSRest by decide,
          show ecScr ≠ ecExp by decide, show ecScr ≠ ecSeen by decide, show ecScr ≠ ecCert by decide,
          show ecScr ≠ ecTree by decide, show ecScr ≠ ecDLvl by decide, show ecScr ≠ ecDRest by decide]
      have hs4_dL : s4 ecDLvl = dLvl := by
        simp [s4, s3, s2, s1, sbUpd, st0, ecState, show ecDLvl ≠ ecSubArg by decide,
          show ecDLvl ≠ ecU1 by decide, show ecDLvl ≠ ecAnsRev by decide, show ecDLvl ≠ ecPkt by decide,
          show ecDLvl ≠ ecRem by decide, show ecDLvl ≠ ecSLvl by decide, show ecDLvl ≠ ecSRest by decide,
          show ecDLvl ≠ ecExp by decide, show ecDLvl ≠ ecSeen by decide, show ecDLvl ≠ ecCert by decide,
          show ecDLvl ≠ ecTree by decide]
      have hs4_dR : s4 ecDRest = dRest := by
        simp [s4, s3, s2, s1, sbUpd, st0, ecState, show ecDRest ≠ ecSubArg by decide,
          show ecDRest ≠ ecU1 by decide, show ecDRest ≠ ecAnsRev by decide, show ecDRest ≠ ecPkt by decide,
          show ecDRest ≠ ecRem by decide, show ecDRest ≠ ecSLvl by decide, show ecDRest ≠ ecSRest by decide,
          show ecDRest ≠ ecExp by decide, show ecDRest ≠ ecSeen by decide, show ecDRest ≠ ecCert by decide,
          show ecDRest ≠ ecTree by decide, show ecDRest ≠ ecDLvl by decide]
      have hs4_fail : s4 ecFail = [] := by
        simp [s4, s3, s2, s1, sbUpd, st0, ecState, show ecFail ≠ ecSubArg by decide,
          show ecFail ≠ ecU1 by decide, show ecFail ≠ ecAnsRev by decide, show ecFail ≠ ecPkt by decide,
          show ecFail ≠ ecRem by decide, show ecFail ≠ ecSLvl by decide, show ecFail ≠ ecSRest by decide,
          show ecFail ≠ ecExp by decide, show ecFail ≠ ecSeen by decide, show ecFail ≠ ecCert by decide,
          show ecFail ≠ ecTree by decide, show ecFail ≠ ecDLvl by decide, show ecFail ≠ ecDRest by decide]
      have hs4_exp : s4 ecExp = [expB] := by
        simp [s4, s3, s2, s1, sbUpd, st0, ecState, show ecExp ≠ ecSubArg by decide,
          show ecExp ≠ ecU1 by decide, show ecExp ≠ ecAnsRev by decide, show ecExp ≠ ecPkt by decide,
          show ecExp ≠ ecRem by decide, show ecExp ≠ ecSLvl by decide, show ecExp ≠ ecSRest by decide]
      have harg_sb : SB (sbSeq1 (sbRevInto 46 ecAnsRev ecU1)
          (sbSeq1 (sbPackPair 46 ecPkt ecU1 ecSubArg ecScr) (sbClear 46 ecU1))) st0 0 s3
          (3 * ansRev.length + 2 + (14 * pkt.length + 7 * ansRev.reverse.length + 20 +
            (2 * ansRev.reverse.length + 2))) := sb_seq1 erev (sb_seq1 epk ecU)
      have h_ret : ∀ (bRes : Bool) (hd_eq : decide (BinaryMachine.evaluate M.p_dec decPkt
            (bmClock M.cd M.kd decPkt) = some true) = bRes)
          (e_chk : SB (sbSeq3 (sbRunClockedBM M.p_dec M.cd M.kd 34 ecSubArg)
            (sbSeq1 (sbClear 46 ecSubArg) (sbSeq2 (sbEqSingleton 46 ecExp true) (sbRet (0 : Fin 2))
              (sbSeq1 (.push ecFail true) (sbRet (0 : Fin 2)))))
            (sbSeq1 (sbClear 46 ecSubArg) (sbSeq2 (sbEqSingleton 46 ecExp false) (sbRet (0 : Fin 2))
              (sbSeq1 (.push ecFail true) (sbRet (0 : Fin 2)))))
            (sbSeq1 (sbClear 46 ecSubArg) (sbSeq2 (sbEqSingleton 46 ecExp false) (sbRet (0 : Fin 2))
              (sbSeq1 (.push ecFail true) (sbRet (0 : Fin 2)))))) s3 0
            (if bRes == expB then s4 else sbUpd s4 ecFail [true])
            (Cd * (decPkt.length + 2) ^ Dd + (2 * decPkt.length + 2 + (5 + (if bRes == expB then 1 else 2))))),
          ∃ sf, (if ok then sf ecOut = [] ∧ sf ecScr = [] ∧ sf ecDLvl = dLvl ∧ sf ecDRest = dRest ∧
              sf ecFail = [] else sf ecFail = [true]) ∧
            SB (ecBaseZeroSB M) st0 0 sf (Cd * (4 * mcap + 2) ^ Dd + 200 * mcap) := by
        intro bRes hd_eq e_chk
        have hok_eq : ok = (bRes == expB) := by dsimp only [ok]; simp [decPkt, hd_eq]
        rw [hok_eq]
        have hlrev : ansRev.reverse.length = ansRev.length := List.length_reverse
        have hcost : 1 + (1 + (3 * ansRev.length + 2 + (14 * pkt.length + 7 * ansRev.reverse.length + 20 +
            (2 * ansRev.reverse.length + 2)) + (Cd * (decPkt.length + 2) ^ Dd +
              (2 * decPkt.length + 2 + (5 + (if bRes == expB then 1 else 2)))))) ≤
            Cd * (4 * mcap + 2) ^ Dd + 200 * mcap := by
          have hdl : decPkt.length ≤ 2 * mcap + mcap + 1 := by
            dsimp only [decPkt]; rw [pairPacket_length, hlrev]; omega
          have hif : (if bRes == expB then 1 else 2) ≤ 2 := by split_ifs <;> omega
          have hbase := ecBase_cost mcap (Cd * (decPkt.length + 2) ^ Dd) (Cd * (4 * mcap + 2) ^ Dd) hdb h1m
          omega
        by_cases hbe : bRes = expB
        · subst hbe
          simp only [beq_self_eq_true, ↓reduceIte] at e_chk hcost ⊢
          refine ⟨s4, ⟨hs4_out, hs4_scr, hs4_dL, hs4_dR, hs4_fail⟩,
            sb_weaken (sb_seq2_0 eiC (sb_seq2_0 eiT (sb_seq1 harg_sb e_chk))) (by linarith [hcost])⟩
        · have hne : (bRes == expB) = false := beq_false_of_ne hbe
          simp only [hne, Bool.false_eq_true, ↓reduceIte] at e_chk hcost ⊢
          refine ⟨sbUpd s4 ecFail [true], by simp [sbUpd],
            sb_weaken (sb_seq2_0 eiC (sb_seq2_0 eiT (sb_seq1 harg_sb e_chk))) (by linarith [hcost])⟩
      let brT : StackBlock 46 2 := sbSeq1 (sbClear 46 ecSubArg)
        (sbSeq2 (sbEqSingleton 46 ecExp true) (sbRet (0 : Fin 2))
          (sbSeq1 (.push ecFail true) (sbRet (0 : Fin 2))))
      let brF : StackBlock 46 2 := sbSeq1 (sbClear 46 ecSubArg)
        (sbSeq2 (sbEqSingleton 46 ecExp false) (sbRet (0 : Fin 2))
          (sbSeq1 (.push ecFail true) (sbRet (0 : Fin 2))))
      let bf : StackBlock 46 2 := sbSeq1 (.push ecFail true) (sbRet (0 : Fin 2))
      let bt : StackBlock 46 2 := sbRet (0 : Fin 2)
      cases hbm : BinaryMachine.evaluate M.p_dec decPkt (bmClock M.cd M.kd decPkt) with
      | none =>
          rw [hbm] at edec
          have esE := sb_eqSingleton (k := 46) ecExp false s4; rw [hs4_exp] at esE
          cases expB
          · simp only [beq_self_eq_true, ↓reduceIte] at esE
            exact h_ret false (by simp [hbm]) (by
              simpa [brT, brF, bf] using sb_seq3_2 (B₀ := brT) (B₁ := brF)
                edec (sb_seq1 ecA (sb_seq2_0 (B₁ := bf) esE (sb_ret (0 : Fin 2) s4))))
          · have epf := sb_push ecFail true s4; rw [hs4_fail] at epf
            simp only [show ([true] == [false]) = false by rfl, Bool.false_eq_true, ↓reduceIte] at esE
            exact h_ret false (by simp [hbm]) (by
              simpa [brT, brF, bt, show (false == true) = false by rfl] using
                sb_seq3_2 (B₀ := brT) (B₁ := brF)
                  edec (sb_seq1 ecA (sb_seq2_1 (B₀ := bt) esE (sb_seq1 epf (sb_ret (0 : Fin 2) _)))))
      | some b =>
          cases b
          · rw [hbm] at edec
            have esE := sb_eqSingleton (k := 46) ecExp false s4; rw [hs4_exp] at esE
            cases expB
            · simp only [beq_self_eq_true, ↓reduceIte] at esE
              exact h_ret false (by simp [hbm]) (by
                simpa [brT, brF, bf] using sb_seq3_1 (B₀ := brT) (B₂ := brF)
                  edec (sb_seq1 ecA (sb_seq2_0 (B₁ := bf) esE (sb_ret (0 : Fin 2) s4))))
            · have epf := sb_push ecFail true s4; rw [hs4_fail] at epf
              simp only [show ([true] == [false]) = false by rfl, Bool.false_eq_true, ↓reduceIte] at esE
              exact h_ret false (by simp [hbm]) (by
                simpa [brT, brF, bt, show (false == true) = false by rfl] using
                  sb_seq3_1 (B₀ := brT) (B₂ := brF)
                    edec (sb_seq1 ecA (sb_seq2_1 (B₀ := bt) esE (sb_seq1 epf (sb_ret (0 : Fin 2) _)))))
          · rw [hbm] at edec
            have esE := sb_eqSingleton (k := 46) ecExp true s4; rw [hs4_exp] at esE
            cases expB
            · have epf := sb_push ecFail true s4; rw [hs4_fail] at epf
              simp only [show ([false] == [true]) = false by rfl, Bool.false_eq_true, ↓reduceIte] at esE
              exact h_ret true (by simp [hbm]) (by
                simpa [brF, bt, show (true == false) = false by rfl] using
                  sb_seq3_0 (B₁ := brF) (B₂ := brF)
                    edec (sb_seq1 ecA (sb_seq2_1 (B₀ := bt) esE (sb_seq1 epf (sb_ret (0 : Fin 2) _)))))
            · simp only [beq_self_eq_true, ↓reduceIte] at esE
              exact h_ret true (by simp [hbm]) (by
                simpa [brF, bf] using sb_seq3_0 (B₁ := brF) (B₂ := brF)
                  edec (sb_seq1 ecA (sb_seq2_0 (B₁ := bf) esE (sb_ret (0 : Fin 2) s4))))
    · have hTf := beq_false_of_ne hT; simp only [hTf, Bool.false_eq_true, ↓reduceIte] at eiT
      have hok : ok = false := by dsimp [ok]; simp [hTf]
      have epf := sb_push ecFail true st0
      rw [show st0 ecFail = [] by simp [st0, ecState, show ecFail ≠ ecPkt by decide,
        show ecFail ≠ ecAnsRev by decide, show ecFail ≠ ecRem by decide, show ecFail ≠ ecSLvl by decide,
        show ecFail ≠ ecSRest by decide, show ecFail ≠ ecExp by decide, show ecFail ≠ ecSeen by decide,
        show ecFail ≠ ecCert by decide, show ecFail ≠ ecTree by decide, show ecFail ≠ ecDLvl by decide,
        show ecFail ≠ ecDRest by decide]] at epf
      rw [hok]
      refine ⟨sbUpd st0 ecFail [true], by simp [sbUpd],
        sb_weaken (sb_seq2_0 eiC (sb_seq2_1 eiT (sb_seq1 epf (sb_ret (0 : Fin 2) _)))) (by omega)⟩
  · have hCf := beq_false_of_ne hC; simp only [hCf, Bool.false_eq_true, ↓reduceIte] at eiC
    have hok : ok = false := by dsimp [ok]; simp [hCf]
    have epf := sb_push ecFail true st0
    rw [show st0 ecFail = [] by simp [st0, ecState, show ecFail ≠ ecPkt by decide,
      show ecFail ≠ ecAnsRev by decide, show ecFail ≠ ecRem by decide, show ecFail ≠ ecSLvl by decide,
      show ecFail ≠ ecSRest by decide, show ecFail ≠ ecExp by decide, show ecFail ≠ ecSeen by decide,
      show ecFail ≠ ecCert by decide, show ecFail ≠ ecTree by decide, show ecFail ≠ ecDLvl by decide,
      show ecFail ≠ ecDRest by decide]] at epf
    rw [hok]
    refine ⟨sbUpd st0 ecFail [true], by simp [sbUpd],
      sb_weaken (sb_seq2_1 eiC (sb_seq1 epf (sb_ret (0 : Fin 2) _))) (by omega)⟩

private def ecAdvanceStateSB (b : Bool) : StackBlock 46 2 :=
  sbSeq1 (.push ecAnsRev b)
    (sbSeq1 (.push ecU1 b)
      (sbSeq1 (sbPackPair 46 ecQ ecU1 ecU2 ecScr)
        (sbSeq1 (sbClear 46 ecQ)
          (sbSeq1 (sbClear 46 ecU1)
            (sbSeq1 (sbPackPair 46 ecU2 ecSeen ecU3 ecScr)
              (sbSeq1 (sbClear 46 ecU2)
                (sbSeq1 (sbClear 46 ecSeen)
                  (sbSeq1 (sbMoveWord 46 ecU3 ecSeen ecScr)
                    (sbSeq1 (sbMoveWord 46 ecCertTl ecCert ecScr)
                      (sbSeq1 (sbMoveWord 46 ecTreeTl ecTree ecScr)
                        (sbRet 1)))))))))))

private lemma ecAdvanceState_spec (b : Bool) (mcap : Nat) (pkt sLvl sRest : Word) (expB : Bool)
    (ansRev seenQB : Word) (rem : Nat) (tlCert tlTree dLvl dRest q : Word)
    (hqL : q.length ≤ mcap) (hsL : seenQB.length ≤ mcap)
    (htcL : tlCert.length ≤ mcap) (httL : tlTree.length ≤ mcap) (h1m : 1 ≤ mcap) :
    let st0 := ecAdvPreState pkt sLvl sRest expB ansRev seenQB rem tlCert tlTree dLvl dRest q
    let st1 := ecState pkt sLvl sRest expB (b :: ansRev) (pairPacket (pairPacket q [b]) seenQB)
      rem tlCert tlTree dLvl dRest
    ∃ bd, bd ≤ 300 * mcap ∧ SB (ecAdvanceStateSB b) st0 1 st1 bd := by
  intro st0 st1
  have epA := sb_push ecAnsRev b st0
  rw [show st0 ecAnsRev = ansRev by simp [st0, ecAdvPreState, show ecAnsRev ≠ ecPkt by decide]] at epA
  let s1 := sbUpd st0 ecAnsRev (b :: ansRev)
  have epU := sb_push ecU1 b s1
  rw [show s1 ecU1 = [] by
    simp [s1, st0, ecAdvPreState, show ecU1 ≠ ecAnsRev by decide, show ecU1 ≠ ecPkt by decide,
      show ecU1 ≠ ecQ by decide, show ecU1 ≠ ecRem by decide, show ecU1 ≠ ecSLvl by decide,
      show ecU1 ≠ ecSRest by decide, show ecU1 ≠ ecExp by decide, show ecU1 ≠ ecSeen by decide,
      show ecU1 ≠ ecCertTl by decide, show ecU1 ≠ ecTreeTl by decide, show ecU1 ≠ ecDLvl by decide,
      show ecU1 ≠ ecDRest by decide]] at epU
  let s2 := sbUpd s1 ecU1 [b]
  have ep1 := sb_packPair (k := 46) (u := ecQ) (r_v := ecU1) (out := ecU2) (scr := ecScr)
    (by decide) (by decide) (by decide) (by decide) (by decide) s2 (by
      simp [s2, s1, st0, ecAdvPreState, sbUpd, show ecScr ≠ ecU1 by decide, show ecScr ≠ ecAnsRev by decide,
        show ecScr ≠ ecPkt by decide, show ecScr ≠ ecQ by decide, show ecScr ≠ ecRem by decide,
        show ecScr ≠ ecSLvl by decide, show ecScr ≠ ecSRest by decide, show ecScr ≠ ecExp by decide,
        show ecScr ≠ ecSeen by decide, show ecScr ≠ ecCertTl by decide, show ecScr ≠ ecTreeTl by decide,
        show ecScr ≠ ecDLvl by decide, show ecScr ≠ ecDRest by decide])
  rw [show s2 ecQ = q by simp [s2, s1, st0, ecAdvPreState, sbUpd, show ecQ ≠ ecU1 by decide,
        show ecQ ≠ ecAnsRev by decide, show ecQ ≠ ecPkt by decide],
      show s2 ecU1 = [b] by simp [s2],
      show s2 ecU2 = [] by
        simp [s2, s1, st0, ecAdvPreState, sbUpd, show ecU2 ≠ ecU1 by decide, show ecU2 ≠ ecAnsRev by decide,
          show ecU2 ≠ ecPkt by decide, show ecU2 ≠ ecQ by decide, show ecU2 ≠ ecRem by decide,
          show ecU2 ≠ ecSLvl by decide, show ecU2 ≠ ecSRest by decide, show ecU2 ≠ ecExp by decide,
          show ecU2 ≠ ecSeen by decide, show ecU2 ≠ ecCertTl by decide, show ecU2 ≠ ecTreeTl by decide,
          show ecU2 ≠ ecDLvl by decide, show ecU2 ≠ ecDRest by decide],
      List.append_nil] at ep1
  let s3 := sbUpd s2 ecU2 (pairProof q [b])
  have ec1 := sb_clear ecQ s3
  rw [show s3 ecQ = q by simp [s3, s2, s1, st0, ecAdvPreState, sbUpd, show ecQ ≠ ecU2 by decide,
    show ecQ ≠ ecU1 by decide, show ecQ ≠ ecAnsRev by decide, show ecQ ≠ ecPkt by decide]] at ec1
  let s4 := sbUpd s3 ecQ []
  have ec2 := sb_clear ecU1 s4
  rw [show s4 ecU1 = [b] by simp [s4, s3, s2, sbUpd, show ecU1 ≠ ecQ by decide,
    show ecU1 ≠ ecU2 by decide]] at ec2
  let s5 := sbUpd s4 ecU1 []
  have ep2 := sb_packPair (k := 46) (u := ecU2) (r_v := ecSeen) (out := ecU3) (scr := ecScr)
    (by decide) (by decide) (by decide) (by decide) (by decide) s5 (by
      simp [s5, s4, s3, s2, s1, st0, ecAdvPreState, sbUpd, show ecScr ≠ ecU1 by decide,
        show ecScr ≠ ecQ by decide, show ecScr ≠ ecU2 by decide, show ecScr ≠ ecAnsRev by decide,
        show ecScr ≠ ecPkt by decide, show ecScr ≠ ecRem by decide, show ecScr ≠ ecSLvl by decide,
        show ecScr ≠ ecSRest by decide, show ecScr ≠ ecExp by decide, show ecScr ≠ ecSeen by decide,
        show ecScr ≠ ecCertTl by decide, show ecScr ≠ ecTreeTl by decide, show ecScr ≠ ecDLvl by decide,
        show ecScr ≠ ecDRest by decide])
  rw [show s5 ecU2 = pairProof q [b] by simp [s5, s4, s3, sbUpd, show ecU2 ≠ ecU1 by decide,
        show ecU2 ≠ ecQ by decide],
      show s5 ecSeen = seenQB by
        simp [s5, s4, s3, s2, s1, st0, ecAdvPreState, sbUpd, show ecSeen ≠ ecU1 by decide,
          show ecSeen ≠ ecQ by decide, show ecSeen ≠ ecU2 by decide, show ecSeen ≠ ecAnsRev by decide,
          show ecSeen ≠ ecPkt by decide, show ecSeen ≠ ecRem by decide, show ecSeen ≠ ecSLvl by decide,
          show ecSeen ≠ ecSRest by decide, show ecSeen ≠ ecExp by decide],
      show s5 ecU3 = [] by
        simp [s5, s4, s3, s2, s1, st0, ecAdvPreState, sbUpd, show ecU3 ≠ ecU1 by decide,
          show ecU3 ≠ ecQ by decide, show ecU3 ≠ ecU2 by decide, show ecU3 ≠ ecAnsRev by decide,
          show ecU3 ≠ ecPkt by decide, show ecU3 ≠ ecRem by decide, show ecU3 ≠ ecSLvl by decide,
          show ecU3 ≠ ecSRest by decide, show ecU3 ≠ ecExp by decide, show ecU3 ≠ ecSeen by decide,
          show ecU3 ≠ ecCertTl by decide, show ecU3 ≠ ecTreeTl by decide, show ecU3 ≠ ecDLvl by decide,
          show ecU3 ≠ ecDRest by decide],
      List.append_nil] at ep2
  let newSeen := pairPacket (pairPacket q [b]) seenQB
  let s6 := sbUpd s5 ecU3 newSeen
  have ec3 := sb_clear ecU2 s6
  rw [show s6 ecU2 = pairProof q [b] by simp [s6, s5, s4, s3, sbUpd, show ecU2 ≠ ecU3 by decide,
    show ecU2 ≠ ecU1 by decide, show ecU2 ≠ ecQ by decide]] at ec3
  let s7 := sbUpd s6 ecU2 []
  have ec4 := sb_clear ecSeen s7
  rw [show s7 ecSeen = seenQB by
    simp [s7, s6, s5, s4, s3, s2, s1, st0, ecAdvPreState, sbUpd, show ecSeen ≠ ecU2 by decide,
      show ecSeen ≠ ecU3 by decide, show ecSeen ≠ ecU1 by decide, show ecSeen ≠ ecQ by decide,
      show ecSeen ≠ ecAnsRev by decide, show ecSeen ≠ ecPkt by decide, show ecSeen ≠ ecRem by decide,
      show ecSeen ≠ ecSLvl by decide, show ecSeen ≠ ecSRest by decide, show ecSeen ≠ ecExp by decide]] at ec4
  let s8 := sbUpd s7 ecSeen []
  have em1 := sb_moveWord (k := 46) (src := ecU3) (dst := ecSeen) (scr := ecScr)
    (by decide) (by decide) (by decide) s8 (by simp [s8]) (by
      simp [s8, s7, s6, s5, s4, s3, s2, s1, st0, ecAdvPreState, sbUpd, show ecScr ≠ ecSeen by decide,
        show ecScr ≠ ecU2 by decide, show ecScr ≠ ecU3 by decide, show ecScr ≠ ecU1 by decide,
        show ecScr ≠ ecQ by decide, show ecScr ≠ ecAnsRev by decide, show ecScr ≠ ecPkt by decide,
        show ecScr ≠ ecRem by decide, show ecScr ≠ ecSLvl by decide, show ecScr ≠ ecSRest by decide,
        show ecScr ≠ ecExp by decide, show ecScr ≠ ecCertTl by decide, show ecScr ≠ ecTreeTl by decide,
        show ecScr ≠ ecDLvl by decide, show ecScr ≠ ecDRest by decide])
  rw [show s8 ecU3 = newSeen by simp [s8, s7, s6, show ecU3 ≠ ecSeen by decide,
    show ecU3 ≠ ecU2 by decide]] at em1
  let s9 := sbUpd (sbUpd s8 ecU3 []) ecSeen newSeen
  have em2 := sb_moveWord (k := 46) (src := ecCertTl) (dst := ecCert) (scr := ecScr)
    (by decide) (by decide) (by decide) s9 (by
      simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, st0, ecAdvPreState, sbUpd, show ecCert ≠ ecSeen by decide,
        show ecCert ≠ ecU3 by decide, show ecCert ≠ ecU2 by decide, show ecCert ≠ ecU1 by decide,
        show ecCert ≠ ecQ by decide, show ecCert ≠ ecAnsRev by decide, show ecCert ≠ ecPkt by decide,
        show ecCert ≠ ecRem by decide, show ecCert ≠ ecSLvl by decide, show ecCert ≠ ecSRest by decide,
        show ecCert ≠ ecExp by decide, show ecCert ≠ ecCertTl by decide, show ecCert ≠ ecTreeTl by decide,
        show ecCert ≠ ecDLvl by decide, show ecCert ≠ ecDRest by decide]) (by
      simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, st0, ecAdvPreState, sbUpd, show ecScr ≠ ecSeen by decide,
        show ecScr ≠ ecU3 by decide, show ecScr ≠ ecU2 by decide, show ecScr ≠ ecU1 by decide,
        show ecScr ≠ ecQ by decide, show ecScr ≠ ecAnsRev by decide, show ecScr ≠ ecPkt by decide,
        show ecScr ≠ ecRem by decide, show ecScr ≠ ecSLvl by decide, show ecScr ≠ ecSRest by decide,
        show ecScr ≠ ecExp by decide, show ecScr ≠ ecCertTl by decide, show ecScr ≠ ecTreeTl by decide,
        show ecScr ≠ ecDLvl by decide, show ecScr ≠ ecDRest by decide])
  rw [show s9 ecCertTl = tlCert by
    simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, st0, ecAdvPreState, sbUpd, show ecCertTl ≠ ecSeen by decide,
      show ecCertTl ≠ ecU3 by decide, show ecCertTl ≠ ecU2 by decide, show ecCertTl ≠ ecU1 by decide,
      show ecCertTl ≠ ecQ by decide, show ecCertTl ≠ ecAnsRev by decide, show ecCertTl ≠ ecPkt by decide,
      show ecCertTl ≠ ecRem by decide, show ecCertTl ≠ ecSLvl by decide, show ecCertTl ≠ ecSRest by decide,
      show ecCertTl ≠ ecExp by decide]] at em2
  let s10 := sbUpd (sbUpd s9 ecCertTl []) ecCert tlCert
  have em3 := sb_moveWord (k := 46) (src := ecTreeTl) (dst := ecTree) (scr := ecScr)
    (by decide) (by decide) (by decide) s10 (by
      simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, st0, ecAdvPreState, sbUpd,
        show ecTree ≠ ecCert by decide, show ecTree ≠ ecCertTl by decide, show ecTree ≠ ecSeen by decide,
        show ecTree ≠ ecU3 by decide, show ecTree ≠ ecU2 by decide, show ecTree ≠ ecU1 by decide,
        show ecTree ≠ ecQ by decide, show ecTree ≠ ecAnsRev by decide, show ecTree ≠ ecPkt by decide,
        show ecTree ≠ ecRem by decide, show ecTree ≠ ecSLvl by decide, show ecTree ≠ ecSRest by decide,
        show ecTree ≠ ecExp by decide, show ecTree ≠ ecTreeTl by decide, show ecTree ≠ ecDLvl by decide,
        show ecTree ≠ ecDRest by decide]) (by
      simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, st0, ecAdvPreState, sbUpd,
        show ecScr ≠ ecCert by decide, show ecScr ≠ ecCertTl by decide, show ecScr ≠ ecSeen by decide,
        show ecScr ≠ ecU3 by decide, show ecScr ≠ ecU2 by decide, show ecScr ≠ ecU1 by decide,
        show ecScr ≠ ecQ by decide, show ecScr ≠ ecAnsRev by decide, show ecScr ≠ ecPkt by decide,
        show ecScr ≠ ecRem by decide, show ecScr ≠ ecSLvl by decide, show ecScr ≠ ecSRest by decide,
        show ecScr ≠ ecExp by decide, show ecScr ≠ ecTreeTl by decide, show ecScr ≠ ecDLvl by decide,
        show ecScr ≠ ecDRest by decide])
  rw [show s10 ecTreeTl = tlTree by
    simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, st0, ecAdvPreState, sbUpd,
      show ecTreeTl ≠ ecCert by decide, show ecTreeTl ≠ ecCertTl by decide, show ecTreeTl ≠ ecSeen by decide,
      show ecTreeTl ≠ ecU3 by decide, show ecTreeTl ≠ ecU2 by decide, show ecTreeTl ≠ ecU1 by decide,
      show ecTreeTl ≠ ecQ by decide, show ecTreeTl ≠ ecAnsRev by decide, show ecTreeTl ≠ ecPkt by decide,
      show ecTreeTl ≠ ecRem by decide, show ecTreeTl ≠ ecSLvl by decide, show ecTreeTl ≠ ecSRest by decide,
      show ecTreeTl ≠ ecExp by decide]] at em3
  let s11 := sbUpd (sbUpd s10 ecTreeTl []) ecTree tlTree
  have hs11 : s11 = st1 := by
    funext r
    by_cases a1 : r = ecTree
    · subst a1; simp [s11, st1, ecState, show ecTree ≠ ecPkt by decide, show ecTree ≠ ecAnsRev by decide,
        show ecTree ≠ ecRem by decide, show ecTree ≠ ecSLvl by decide, show ecTree ≠ ecSRest by decide,
        show ecTree ≠ ecExp by decide, show ecTree ≠ ecSeen by decide, show ecTree ≠ ecCert by decide]
    by_cases a2 : r = ecTreeTl
    · subst a2; simp [s11, sbUpd, st1, ecState, show ecTreeTl ≠ ecPkt by decide,
        show ecTreeTl ≠ ecAnsRev by decide, show ecTreeTl ≠ ecRem by decide, show ecTreeTl ≠ ecSLvl by decide,
        show ecTreeTl ≠ ecSRest by decide, show ecTreeTl ≠ ecExp by decide, show ecTreeTl ≠ ecSeen by decide,
        show ecTreeTl ≠ ecCert by decide, show ecTreeTl ≠ ecTree by decide, show ecTreeTl ≠ ecDLvl by decide,
        show ecTreeTl ≠ ecDRest by decide]
    by_cases a3 : r = ecCert
    · subst a3; simp [s11, s10, sbUpd, st1, ecState, show ecCert ≠ ecPkt by decide,
        show ecCert ≠ ecAnsRev by decide, show ecCert ≠ ecRem by decide, show ecCert ≠ ecSLvl by decide,
        show ecCert ≠ ecSRest by decide, show ecCert ≠ ecExp by decide, show ecCert ≠ ecSeen by decide]
    by_cases a4 : r = ecCertTl
    · subst a4; simp [s11, s10, sbUpd, st1, ecState, show ecCertTl ≠ ecPkt by decide,
        show ecCertTl ≠ ecAnsRev by decide, show ecCertTl ≠ ecRem by decide, show ecCertTl ≠ ecSLvl by decide,
        show ecCertTl ≠ ecSRest by decide, show ecCertTl ≠ ecExp by decide, show ecCertTl ≠ ecSeen by decide,
        show ecCertTl ≠ ecCert by decide, show ecCertTl ≠ ecTree by decide, show ecCertTl ≠ ecDLvl by decide,
        show ecCertTl ≠ ecDRest by decide]
    by_cases a5 : r = ecSeen
    · subst a5; simp [s11, s10, s9, sbUpd, st1, ecState, newSeen, show ecSeen ≠ ecPkt by decide,
        show ecSeen ≠ ecAnsRev by decide, show ecSeen ≠ ecRem by decide, show ecSeen ≠ ecSLvl by decide,
        show ecSeen ≠ ecSRest by decide, show ecSeen ≠ ecExp by decide]
    by_cases a6 : r = ecU3
    · subst a6; simp [s11, s10, s9, sbUpd, st1, ecState, show ecU3 ≠ ecPkt by decide,
        show ecU3 ≠ ecAnsRev by decide, show ecU3 ≠ ecRem by decide, show ecU3 ≠ ecSLvl by decide,
        show ecU3 ≠ ecSRest by decide, show ecU3 ≠ ecExp by decide, show ecU3 ≠ ecSeen by decide,
        show ecU3 ≠ ecCert by decide, show ecU3 ≠ ecTree by decide, show ecU3 ≠ ecDLvl by decide,
        show ecU3 ≠ ecDRest by decide]
    by_cases a7 : r = ecU2
    · subst a7; simp [s11, s10, s9, s8, s7, sbUpd, st1, ecState, show ecU2 ≠ ecPkt by decide,
        show ecU2 ≠ ecAnsRev by decide, show ecU2 ≠ ecRem by decide, show ecU2 ≠ ecSLvl by decide,
        show ecU2 ≠ ecSRest by decide, show ecU2 ≠ ecExp by decide, show ecU2 ≠ ecSeen by decide,
        show ecU2 ≠ ecCert by decide, show ecU2 ≠ ecTree by decide, show ecU2 ≠ ecDLvl by decide,
        show ecU2 ≠ ecDRest by decide]
    by_cases a8 : r = ecU1
    · subst a8; simp [s11, s10, s9, s8, s7, s6, s5, sbUpd, st1, ecState, show ecU1 ≠ ecPkt by decide,
        show ecU1 ≠ ecAnsRev by decide, show ecU1 ≠ ecRem by decide, show ecU1 ≠ ecSLvl by decide,
        show ecU1 ≠ ecSRest by decide, show ecU1 ≠ ecExp by decide, show ecU1 ≠ ecSeen by decide,
        show ecU1 ≠ ecCert by decide, show ecU1 ≠ ecTree by decide, show ecU1 ≠ ecDLvl by decide,
        show ecU1 ≠ ecDRest by decide]
    by_cases a9 : r = ecQ
    · subst a9; simp [s11, s10, s9, s8, s7, s6, s5, s4, sbUpd, st1, ecState, show ecQ ≠ ecPkt by decide,
        show ecQ ≠ ecAnsRev by decide, show ecQ ≠ ecRem by decide, show ecQ ≠ ecSLvl by decide,
        show ecQ ≠ ecSRest by decide, show ecQ ≠ ecExp by decide, show ecQ ≠ ecSeen by decide,
        show ecQ ≠ ecCert by decide, show ecQ ≠ ecTree by decide, show ecQ ≠ ecDLvl by decide,
        show ecQ ≠ ecDRest by decide]
    by_cases a10 : r = ecAnsRev
    · subst a10; simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, sbUpd, st1, ecState,
        show ecAnsRev ≠ ecPkt by decide]
    have hrest : s11 r = st0 r := by
      simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, sbUpd_ne _ a1, sbUpd_ne _ a2,
        sbUpd_ne _ a3, sbUpd_ne _ a4, sbUpd_ne _ a5, sbUpd_ne _ a6, sbUpd_ne _ a7,
        sbUpd_ne _ a8, sbUpd_ne _ a9, sbUpd_ne _ a10]
    rw [hrest]; simp [st0, st1, ecAdvPreState, ecState, a1, a2, a3, a4, a5, a9, a10]
  have hpp_q : (pairProof q [b]).length = 2 * q.length + 1 + 1 := by
    rw [pairProof_length, List.length_singleton]
  have hpp_n : newSeen.length = 2 * (2 * q.length + 1 + 1) + seenQB.length + 1 := by
    dsimp only [newSeen]; rw [pairPacket_length, hpp_q]
  rw [hpp_q] at ep2 ec3
  rw [hpp_n] at em1
  rw [List.length_singleton] at ep1 ec2
  have hsb := sb_seq1 epA (sb_seq1 epU (sb_seq1 ep1 (sb_seq1 ec1 (sb_seq1 ec2 (sb_seq1 ep2
    (sb_seq1 ec3 (sb_seq1 ec4 (sb_seq1 em1 (sb_seq1 em2 (sb_seq1 em3 (sb_ret (1 : Fin 2) s11)))))))))))
  rw [hs11] at hsb
  exact ⟨_, ecAdvance_cost mcap h1m, sb_weaken hsb (by have := ecAdvance_cost mcap h1m; omega)⟩

private def ecBuildQCheckSeenSB (M : ClockedOracleMachine) (pCs : BinaryMachine.Program)
    (cCs kCs : Nat) (b : Bool) : StackBlock 46 2 :=
  sbSeq1 (sbBuildQuery M 23)
    (sbSeq1 (.push ecU1 b)
      (sbSeq1 (sbPackPair 46 ecQ ecU1 ecU2 ecScr)
        (sbSeq1 (sbClear 46 ecU1)
          (sbSeq1 (sbPackPair 46 ecU2 ecSeen ecSubArg ecScr)
            (sbSeq1 (sbClear 46 ecU2)
              (sbSeq2 (sbCallWordFn 34 pCs cCs kCs ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
                (sbSeq1 (sbClear 46 ecSubArg) (sbRet 0))
                (sbSeq1 (sbClear 46 ecSubArg) (sbSeq1 (.push ecFail true) (sbRet 1)))))))))

private lemma ecBuildQCheckSeen_spec (M : ClockedOracleMachine) (pCs : BinaryMachine.Program)
    (cCs kCs Cq Dq Ccs Dcs : Nat) (b : Bool)
    (hBQ : ∀ (st : SBState 46) (ansFwd : Word),
      st ⟨13, by omega⟩ = ansFwd.reverse →
      (∀ r : Fin 46, r.val < 12 → st r = []) →
      st ⟨14, by omega⟩ = [] → st ⟨15, by omega⟩ = [] → st ⟨17, by omega⟩ = [] →
      st ⟨18, by omega⟩ = [] → st ⟨19, by omega⟩ = [] → st ⟨20, by omega⟩ = [] →
      st ⟨21, by omega⟩ = [] →
      SB (sbBuildQuery M 23) st 0
        (sbUpd st ⟨14, by omega⟩
          (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen (st ⟨12, by omega⟩))
            (st ⟨12, by omega⟩) ansFwd))
        (Cq * ((st ⟨12, by omega⟩).length + ansFwd.length + 2) ^ Dq))
    (hCs : ∀ (st : SBState 46), (∀ r : Fin 46, r.val < 12 → st r = []) →
      st ecSubOut = [] → st ecSubIdx = [] → st ecSubTmp = [] →
      st ecSubCall = [] → st ecScr = [] →
      match checkSeenQBFn (st ecSubArg) with
      | none => SB (sbCallWordFn 34 pCs cCs kCs ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 1 st (Ccs * ((st ecSubArg).length + 2) ^ Dcs)
      | some w => SB (sbCallWordFn 34 pCs cCs kCs ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 0 (sbUpd st ecSubOut w) (Ccs * ((st ecSubArg).length + 2) ^ Dcs))
    (mcap : Nat) (st : SBState 46) (pkt ansRev seenQB : Word)
    (hstL : ∀ r : Fin 46, r.val < 12 → st r = [])
    (h14 : ∀ r : Fin 46, 14 ≤ r.val → r.val ≤ 21 → st r = [])
    (hstP : st ecPkt = pkt) (hstA : st ecAnsRev = ansRev) (hstS : st ecSeen = seenQB)
    (hstF : st ecFail = []) (hstU1 : st ecU1 = []) (hstU2 : st ecU2 = [])
    (hpL : pkt.length ≤ mcap) (haL : ansRev.length ≤ mcap) (hsL : seenQB.length ≤ mcap)
    (hmqL : M.maxQueryLen pkt ≤ mcap) (h1m : 1 ≤ mcap) :
    let q := bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen pkt) pkt ansRev.reverse
    ∃ qb sf bd,
      (if checkSeenQB q b seenQB then qb = 0 ∧ sf = sbUpd st ecQ q else qb = 1 ∧ sf ecFail = [true]) ∧
      bd ≤ Cq * 2 ^ Dq * (mcap + 2) ^ Dq + Ccs * 8 ^ Dcs * (mcap + 2) ^ Dcs + 300 * mcap ∧
      SB (ecBuildQCheckSeenSB M pCs cCs kCs b) st qb sf bd := by
  intro q
  have ebq := hBQ st ansRev.reverse (by simpa [ecAnsRev, List.reverse_reverse] using hstA) hstL
    (h14 ⟨14, by omega⟩ (by dsimp; omega) (by dsimp; omega))
    (h14 ⟨15, by omega⟩ (by dsimp; omega) (by dsimp; omega))
    (h14 ⟨17, by omega⟩ (by dsimp; omega) (by dsimp; omega))
    (h14 ⟨18, by omega⟩ (by dsimp; omega) (by dsimp; omega))
    (h14 ⟨19, by omega⟩ (by dsimp; omega) (by dsimp; omega))
    (h14 ⟨20, by omega⟩ (by dsimp; omega) (by dsimp; omega))
    (h14 ⟨21, by omega⟩ (by dsimp; omega) (by dsimp; omega))
  change SB (sbBuildQuery M 23) st 0 (sbUpd st ecQ _) _ at ebq
  have hst12 : st ⟨12, by omega⟩ = pkt := hstP
  rw [hst12, List.length_reverse] at ebq
  let s1 := sbUpd st ecQ q
  have epU := sb_push ecU1 b s1; rw [show s1 ecU1 = [] by simp [s1, hstU1, show ecU1 ≠ ecQ by decide]] at epU
  let s2 := sbUpd s1 ecU1 [b]
  have ep1 := sb_packPair (k := 46) (u := ecQ) (r_v := ecU1) (out := ecU2) (scr := ecScr)
    (by decide) (by decide) (by decide) (by decide) (by decide) s2
    (by simp [s2, s1, sbUpd, h14 ecScr (by decide) (by decide), show ecScr ≠ ecU1 by decide,
      show ecScr ≠ ecQ by decide])
  rw [show s2 ecQ = q by simp [s2, s1, sbUpd, show ecQ ≠ ecU1 by decide],
      show s2 ecU1 = [b] by simp [s2],
      show s2 ecU2 = [] by simp [s2, s1, sbUpd, hstU2, show ecU2 ≠ ecU1 by decide, show ecU2 ≠ ecQ by decide],
      List.append_nil] at ep1
  let s3 := sbUpd s2 ecU2 (pairProof q [b])
  have ec1 := sb_clear ecU1 s3
  rw [show s3 ecU1 = [b] by simp [s3, s2, sbUpd, show ecU1 ≠ ecU2 by decide]] at ec1
  let s4 := sbUpd s3 ecU1 []
  have ep2 := sb_packPair (k := 46) (u := ecU2) (r_v := ecSeen) (out := ecSubArg) (scr := ecScr)
    (by decide) (by decide) (by decide) (by decide) (by decide) s4
    (by simp [s4, s3, s2, s1, sbUpd, h14 ecScr (by decide) (by decide), show ecScr ≠ ecU1 by decide,
      show ecScr ≠ ecU2 by decide, show ecScr ≠ ecQ by decide])
  rw [show s4 ecU2 = pairProof q [b] by simp [s4, s3, sbUpd, show ecU2 ≠ ecU1 by decide],
      show s4 ecSeen = seenQB by simp [s4, s3, s2, s1, sbUpd, hstS, show ecSeen ≠ ecU1 by decide,
        show ecSeen ≠ ecU2 by decide, show ecSeen ≠ ecQ by decide],
      show s4 ecSubArg = [] by simp [s4, s3, s2, s1, sbUpd, h14 ecSubArg (by decide) (by decide),
        show ecSubArg ≠ ecU1 by decide, show ecSubArg ≠ ecU2 by decide, show ecSubArg ≠ ecQ by decide],
      List.append_nil] at ep2
  let csArg := pairPacket (pairPacket q [b]) seenQB
  let s5 := sbUpd s4 ecSubArg csArg
  have ec2 := sb_clear ecU2 s5
  rw [show s5 ecU2 = pairProof q [b] by simp [s5, s4, s3, show ecU2 ≠ ecSubArg by decide,
    show ecU2 ≠ ecU1 by decide]] at ec2
  let s6 := sbUpd s5 ecU2 []
  have ecs := hCs s6
    (fun r hr => by
      simp [s6, s5, s4, s3, s2, s1, sbUpd,
        show r ≠ ecU2 by intro h; rw [h] at hr; exact absurd hr (by decide),
        show r ≠ ecSubArg by intro h; rw [h] at hr; exact absurd hr (by decide),
        show r ≠ ecU1 by intro h; rw [h] at hr; exact absurd hr (by decide),
        show r ≠ ecQ by intro h; rw [h] at hr; exact absurd hr (by decide), hstL r hr])
    (by simp [s6, s5, s4, s3, s2, s1, sbUpd, h14 ecSubOut (by decide) (by decide), show ecSubOut ≠ ecU2 by decide,
      show ecSubOut ≠ ecSubArg by decide, show ecSubOut ≠ ecU1 by decide, show ecSubOut ≠ ecQ by decide])
    (by simp [s6, s5, s4, s3, s2, s1, sbUpd, h14 ecSubIdx (by decide) (by decide), show ecSubIdx ≠ ecU2 by decide,
      show ecSubIdx ≠ ecSubArg by decide, show ecSubIdx ≠ ecU1 by decide, show ecSubIdx ≠ ecQ by decide])
    (by simp [s6, s5, s4, s3, s2, s1, sbUpd, h14 ecSubTmp (by decide) (by decide), show ecSubTmp ≠ ecU2 by decide,
      show ecSubTmp ≠ ecSubArg by decide, show ecSubTmp ≠ ecU1 by decide, show ecSubTmp ≠ ecQ by decide])
    (by simp [s6, s5, s4, s3, s2, s1, sbUpd, h14 ecSubCall (by decide) (by decide), show ecSubCall ≠ ecU2 by decide,
      show ecSubCall ≠ ecSubArg by decide, show ecSubCall ≠ ecU1 by decide, show ecSubCall ≠ ecQ by decide])
    (by simp [s6, s5, s4, s3, s2, s1, sbUpd, h14 ecScr (by decide) (by decide), show ecScr ≠ ecU2 by decide,
      show ecScr ≠ ecSubArg by decide, show ecScr ≠ ecU1 by decide, show ecScr ≠ ecQ by decide])
  have hs6_arg : s6 ecSubArg = csArg := by
    simp [s6, s5, sbUpd, show ecSubArg ≠ ecU2 by decide]
  rw [hs6_arg] at ecs
  have hq_le : q.length ≤ mcap :=
    le_trans (PNP.UniformOUP.bmBuildQuery_length_le _ _ _ _ _ _ _) hmqL
  have hbq_bd : Cq * (pkt.length + ansRev.length + 2) ^ Dq ≤ Cq * 2 ^ Dq * (mcap + 2) ^ Dq := by
    have hb : pkt.length + ansRev.length + 2 ≤ 2 * (mcap + 2) := by omega
    have h1 := Nat.mul_le_mul_left Cq (Nat.pow_le_pow_left hb Dq)
    rw [Nat.mul_pow] at h1; simpa [Nat.mul_assoc] using h1
  have hcs_len : csArg.length + 2 ≤ 8 * (mcap + 2) := by
    dsimp only [csArg]; simp only [pairPacket_length, List.length_singleton]; omega
  have hcs_bd : Ccs * (csArg.length + 2) ^ Dcs ≤ Ccs * 8 ^ Dcs * (mcap + 2) ^ Dcs := by
    have h1 := Nat.mul_le_mul_left Ccs (Nat.pow_le_pow_left hcs_len Dcs)
    rw [Nat.mul_pow] at h1; simpa [Nat.mul_assoc] using h1
  have hpp_n : csArg.length = 2 * (2 * q.length + 1 + 1) + seenQB.length + 1 := by
    dsimp only [csArg]; rw [pairPacket_length, pairPacket_length, List.length_singleton]
  rw [List.length_singleton] at ep1 ec1
  rw [show (pairProof q [b]).length = 2 * q.length + 1 + 1 by
    rw [pairProof_length, List.length_singleton]] at ep2 ec2
  have hcs_eval : checkSeenQBFn csArg = if checkSeenQB q b seenQB then some [] else none := by
    simp only [checkSeenQBFn, csArg, unpackPairProof_pairProof]
    cases b <;> cases checkSeenQB q _ seenQB <;> rfl
  rw [hcs_eval] at ecs
  have hs6_clr : sbUpd s6 ecSubArg [] = s1 := by
    funext r
    by_cases a1 : r = ecSubArg
    · subst a1; simp [s6, s1, sbUpd, h14 ecSubArg (by decide) (by decide), show ecSubArg ≠ ecQ by decide]
    by_cases a2 : r = ecU2
    · subst a2; simp [s6, s1, sbUpd, hstU2, show ecU2 ≠ ecQ by decide]
    by_cases a3 : r = ecU1
    · subst a3; simp [s6, s5, s4, s1, sbUpd, hstU1, show ecU1 ≠ ecQ by decide]
    simp [s6, s5, s4, s3, s2, sbUpd_ne _ a1, sbUpd_ne _ a2, sbUpd_ne _ a3]
  by_cases hseen : checkSeenQB q b seenQB = true
  · simp only [hseen, ↓reduceIte] at ecs ⊢
    have heq0 : sbUpd s6 ecSubOut [] = s6 := by
      funext r; by_cases h : r = ecSubOut
      · subst h; simp [s6, s5, s4, s3, s2, s1, sbUpd, h14 ecSubOut (by decide) (by decide),
          show ecSubOut ≠ ecU2 by decide, show ecSubOut ≠ ecSubArg by decide,
          show ecSubOut ≠ ecU1 by decide, show ecSubOut ≠ ecQ by decide]
      · simp [sbUpd_ne _ h]
    rw [heq0] at ecs
    have ec3 := sb_clear ecSubArg s6; rw [hs6_arg, hpp_n, hs6_clr] at ec3
    have hcost := ecBuildQ_cost mcap (Cq * (pkt.length + ansRev.length + 2) ^ Dq)
      (Ccs * (csArg.length + 2) ^ Dcs) (Cq * 2 ^ Dq * (mcap + 2) ^ Dq)
      (Ccs * 8 ^ Dcs * (mcap + 2) ^ Dcs) hbq_bd hcs_bd h1m
    have hsb : SB (ecBuildQCheckSeenSB M pCs cCs kCs b) st 0 s1 _ :=
      sb_seq1 ebq (sb_seq1 epU (sb_seq1 ep1 (sb_seq1 ec1 (sb_seq1 ep2 (sb_seq1 ec2
        (sb_seq2_0 ecs (sb_seq1 ec3 (sb_ret (0 : Fin 2) s1))))))))
    exact ⟨0, s1, _, ⟨rfl, rfl⟩, le_rfl, sb_weaken hsb (by omega)⟩
  · have hsf : checkSeenQB q b seenQB = false := Bool.eq_false_iff.mpr hseen
    simp only [hsf, Bool.false_eq_true, ↓reduceIte] at ecs ⊢
    have ec3 := sb_clear ecSubArg s6; rw [hs6_arg, hpp_n, hs6_clr] at ec3
    have epf := sb_push ecFail true s1
    rw [show s1 ecFail = [] by simp [s1, hstF, show ecFail ≠ ecQ by decide]] at epf
    have hcost := ecBuildQ_cost mcap (Cq * (pkt.length + ansRev.length + 2) ^ Dq)
      (Ccs * (csArg.length + 2) ^ Dcs) (Cq * 2 ^ Dq * (mcap + 2) ^ Dq)
      (Ccs * 8 ^ Dcs * (mcap + 2) ^ Dcs) hbq_bd hcs_bd h1m
    have hsb : SB (ecBuildQCheckSeenSB M pCs cCs kCs b) st 1 (sbUpd s1 ecFail [true]) _ :=
      sb_seq1 ebq (sb_seq1 epU (sb_seq1 ep1 (sb_seq1 ec1 (sb_seq1 ep2 (sb_seq1 ec2
        (sb_seq2_1 ecs (sb_seq1 ec3 (sb_seq1 epf (sb_ret (1 : Fin 2) (sbUpd s1 ecFail [true]))))))))))
    exact ⟨1, sbUpd s1 ecFail [true], _, by simp [sbUpd], le_rfl, sb_weaken hsb (by omega)⟩

private def ecPackSubTrueArgSB : StackBlock 46 1 :=
  sbSeq1 (sbPackPair 46 ecQ ecW ecU1 ecScr)
    (sbSeq1 (sbPackPair 46 ecPosC ecPosT ecU2 ecScr)
      (sbSeq1 (sbClear 46 ecPosC)
        (sbSeq1 (sbClear 46 ecPosT)
          (sbSeq1 (.push ecU3 true)
            (sbSeq1 (sbPackPair 46 ecU3 ecU2 ecU4 ecScr)
              (sbSeq1 (sbClear 46 ecU3)
                (sbSeq1 (sbClear 46 ecU2)
                  (sbSeq1 (sbPackPair 46 ecU1 ecU4 ecU2 ecScr)
                    (sbSeq1 (sbClear 46 ecU1)
                      (sbSeq1 (sbClear 46 ecU4)
                        (sbSeq1 (sbPackPair 46 ecSRest ecDRest ecU1 ecScr)
                          (sbSeq1 (sbClear 46 ecDRest)
                            (sbSeq1 (sbPackPair 46 ecU1 ecU2 ecSubArg ecScr)
                              (sbSeq1 (sbClear 46 ecU1) (sbClear 46 ecU2)))))))))))))))

private lemma ecPackSubTrueArg_spec (mcap : Nat) (st : SBState 46)
    (q w subC subT sRest dRest : Word)
    (hQ : st ecQ = q) (hW : st ecW = w) (hC : st ecPosC = subC) (hT : st ecPosT = subT)
    (hR : st ecSRest = sRest) (hD : st ecDRest = dRest)
    (hU1 : st ecU1 = []) (hU2 : st ecU2 = []) (hU3 : st ecU3 = []) (hU4 : st ecU4 = [])
    (hSA : st ecSubArg = []) (hSc : st ecScr = [])
    (hqL : q.length ≤ mcap) (hwL : w.length ≤ mcap) (hcL : subC.length ≤ mcap)
    (htL : subT.length ≤ mcap) (hrL : sRest.length ≤ mcap) (hdL : dRest.length ≤ mcap)
    (_h1m : 1 ≤ mcap) :
    let subArg := pairPacket (pairPacket sRest dRest)
      (pairPacket (pairPacket q w) (pairPacket [true] (pairPacket subC subT)))
    let st' := sbUpd (sbUpd (sbUpd (sbUpd st ecPosC []) ecPosT []) ecDRest []) ecSubArg subArg
    ∃ bd, bd ≤ 400 * mcap + 400 ∧ SB ecPackSubTrueArgSB st 0 st' bd := by
  intro subArg st'
  have ep1 := sb_packPair (k := 46) (u := ecQ) (r_v := ecW) (out := ecU1) (scr := ecScr)
    (by decide) (by decide) (by decide) (by decide) (by decide) st hSc
  rw [hQ, hW, hU1, List.append_nil] at ep1
  let s1 := sbUpd st ecU1 (pairProof q w)
  have ep2 := sb_packPair (k := 46) (u := ecPosC) (r_v := ecPosT) (out := ecU2) (scr := ecScr)
    (by decide) (by decide) (by decide) (by decide) (by decide) s1
    (by simp [s1, hSc, show ecScr ≠ ecU1 by decide])
  rw [show s1 ecPosC = subC by simp [s1, hC, show ecPosC ≠ ecU1 by decide],
      show s1 ecPosT = subT by simp [s1, hT, show ecPosT ≠ ecU1 by decide],
      show s1 ecU2 = [] by simp [s1, hU2, show ecU2 ≠ ecU1 by decide], List.append_nil] at ep2
  let s2 := sbUpd s1 ecU2 (pairProof subC subT)
  have ec1 := sb_clear ecPosC s2
  rw [show s2 ecPosC = subC by simp [s2, s1, hC, show ecPosC ≠ ecU2 by decide,
    show ecPosC ≠ ecU1 by decide]] at ec1
  let s3 := sbUpd s2 ecPosC []
  have ec2 := sb_clear ecPosT s3
  rw [show s3 ecPosT = subT by simp [s3, s2, s1, hT, show ecPosT ≠ ecPosC by decide,
    show ecPosT ≠ ecU2 by decide, show ecPosT ≠ ecU1 by decide]] at ec2
  let s4 := sbUpd s3 ecPosT []
  have epu := sb_push ecU3 true s4
  rw [show s4 ecU3 = [] by simp [s4, s3, s2, s1, hU3, show ecU3 ≠ ecPosT by decide,
    show ecU3 ≠ ecPosC by decide, show ecU3 ≠ ecU2 by decide, show ecU3 ≠ ecU1 by decide]] at epu
  let s5 := sbUpd s4 ecU3 [true]
  have ep3 := sb_packPair (k := 46) (u := ecU3) (r_v := ecU2) (out := ecU4) (scr := ecScr)
    (by decide) (by decide) (by decide) (by decide) (by decide) s5
    (by simp [s5, s4, s3, s2, s1, hSc, show ecScr ≠ ecU3 by decide, show ecScr ≠ ecPosT by decide,
      show ecScr ≠ ecPosC by decide, show ecScr ≠ ecU2 by decide, show ecScr ≠ ecU1 by decide])
  rw [show s5 ecU3 = [true] by simp [s5],
      show s5 ecU2 = pairProof subC subT by simp [s5, s4, s3, s2, show ecU2 ≠ ecU3 by decide,
        show ecU2 ≠ ecPosT by decide, show ecU2 ≠ ecPosC by decide],
      show s5 ecU4 = [] by simp [s5, s4, s3, s2, s1, hU4, show ecU4 ≠ ecU3 by decide,
        show ecU4 ≠ ecPosT by decide, show ecU4 ≠ ecPosC by decide, show ecU4 ≠ ecU2 by decide,
        show ecU4 ≠ ecU1 by decide],
      List.append_nil] at ep3
  let s6 := sbUpd s5 ecU4 (pairProof [true] (pairProof subC subT))
  have ec3 := sb_clear ecU3 s6
  rw [show s6 ecU3 = [true] by simp [s6, s5, show ecU3 ≠ ecU4 by decide]] at ec3
  let s7 := sbUpd s6 ecU3 []
  have ec4 := sb_clear ecU2 s7
  rw [show s7 ecU2 = pairProof subC subT by simp [s7, s6, s5, s4, s3, s2,
    show ecU2 ≠ ecU3 by decide, show ecU2 ≠ ecU4 by decide, show ecU2 ≠ ecPosT by decide,
    show ecU2 ≠ ecPosC by decide]] at ec4
  let s8 := sbUpd s7 ecU2 []
  have ep4 := sb_packPair (k := 46) (u := ecU1) (r_v := ecU4) (out := ecU2) (scr := ecScr)
    (by decide) (by decide) (by decide) (by decide) (by decide) s8
    (by simp [s8, s7, s6, s5, s4, s3, s2, s1, hSc, show ecScr ≠ ecU2 by decide,
      show ecScr ≠ ecU3 by decide, show ecScr ≠ ecU4 by decide, show ecScr ≠ ecPosT by decide,
      show ecScr ≠ ecPosC by decide, show ecScr ≠ ecU1 by decide])
  rw [show s8 ecU1 = pairProof q w by simp [s8, s7, s6, s5, s4, s3, s2, s1, show ecU1 ≠ ecU2 by decide,
        show ecU1 ≠ ecU3 by decide, show ecU1 ≠ ecU4 by decide, show ecU1 ≠ ecPosT by decide,
        show ecU1 ≠ ecPosC by decide],
      show s8 ecU4 = pairProof [true] (pairProof subC subT) by simp [s8, s7, s6,
        show ecU4 ≠ ecU2 by decide, show ecU4 ≠ ecU3 by decide],
      show s8 ecU2 = [] by simp [s8], List.append_nil] at ep4
  let pktR := pairPacket (pairPacket q w) (pairPacket [true] (pairPacket subC subT))
  let s9 := sbUpd s8 ecU2 pktR
  have ec5 := sb_clear ecU1 s9
  rw [show s9 ecU1 = pairProof q w by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1,
    show ecU1 ≠ ecU2 by decide, show ecU1 ≠ ecU3 by decide, show ecU1 ≠ ecU4 by decide,
    show ecU1 ≠ ecPosT by decide, show ecU1 ≠ ecPosC by decide]] at ec5
  let s10 := sbUpd s9 ecU1 []
  have ec6 := sb_clear ecU4 s10
  rw [show s10 ecU4 = pairProof [true] (pairProof subC subT) by simp [s10, s9, s8, s7, s6,
    show ecU4 ≠ ecU1 by decide, show ecU4 ≠ ecU2 by decide, show ecU4 ≠ ecU3 by decide]] at ec6
  let s11 := sbUpd s10 ecU4 []
  have ep5 := sb_packPair (k := 46) (u := ecSRest) (r_v := ecDRest) (out := ecU1) (scr := ecScr)
    (by decide) (by decide) (by decide) (by decide) (by decide) s11
    (by simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hSc, show ecScr ≠ ecU4 by decide,
      show ecScr ≠ ecU1 by decide, show ecScr ≠ ecU2 by decide, show ecScr ≠ ecU3 by decide,
      show ecScr ≠ ecPosT by decide, show ecScr ≠ ecPosC by decide])
  rw [show s11 ecSRest = sRest by simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hR,
        show ecSRest ≠ ecU4 by decide, show ecSRest ≠ ecU1 by decide, show ecSRest ≠ ecU2 by decide,
        show ecSRest ≠ ecU3 by decide, show ecSRest ≠ ecPosT by decide, show ecSRest ≠ ecPosC by decide],
      show s11 ecDRest = dRest by simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hD,
        show ecDRest ≠ ecU4 by decide, show ecDRest ≠ ecU1 by decide, show ecDRest ≠ ecU2 by decide,
        show ecDRest ≠ ecU3 by decide, show ecDRest ≠ ecPosT by decide, show ecDRest ≠ ecPosC by decide],
      show s11 ecU1 = [] by simp [s11, s10, show ecU1 ≠ ecU4 by decide], List.append_nil] at ep5
  let s12 := sbUpd s11 ecU1 (pairProof sRest dRest)
  have ec7 := sb_clear ecDRest s12
  rw [show s12 ecDRest = dRest by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hD,
    show ecDRest ≠ ecU1 by decide, show ecDRest ≠ ecU4 by decide, show ecDRest ≠ ecU2 by decide,
    show ecDRest ≠ ecU3 by decide, show ecDRest ≠ ecPosT by decide, show ecDRest ≠ ecPosC by decide]] at ec7
  let s13 := sbUpd s12 ecDRest []
  have ep6 := sb_packPair (k := 46) (u := ecU1) (r_v := ecU2) (out := ecSubArg) (scr := ecScr)
    (by decide) (by decide) (by decide) (by decide) (by decide) s13
    (by simp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hSc,
      show ecScr ≠ ecDRest by decide, show ecScr ≠ ecU1 by decide, show ecScr ≠ ecU4 by decide,
      show ecScr ≠ ecU2 by decide, show ecScr ≠ ecU3 by decide, show ecScr ≠ ecPosT by decide,
      show ecScr ≠ ecPosC by decide])
  rw [show s13 ecU1 = pairProof sRest dRest by simp [s13, s12, show ecU1 ≠ ecDRest by decide],
      show s13 ecU2 = pktR by simp [s13, s12, s11, s10, s9, show ecU2 ≠ ecDRest by decide,
        show ecU2 ≠ ecU1 by decide, show ecU2 ≠ ecU4 by decide],
      show s13 ecSubArg = [] by simp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, hSA,
        show ecSubArg ≠ ecDRest by decide, show ecSubArg ≠ ecU1 by decide, show ecSubArg ≠ ecU4 by decide,
        show ecSubArg ≠ ecU2 by decide, show ecSubArg ≠ ecU3 by decide, show ecSubArg ≠ ecPosT by decide,
        show ecSubArg ≠ ecPosC by decide],
      List.append_nil] at ep6
  let s14 := sbUpd s13 ecSubArg subArg
  have ec8 := sb_clear ecU1 s14
  rw [show s14 ecU1 = pairProof sRest dRest by simp [s14, s13, s12, show ecU1 ≠ ecSubArg by decide,
    show ecU1 ≠ ecDRest by decide]] at ec8
  let s15 := sbUpd s14 ecU1 []
  have ec9 := sb_clear ecU2 s15
  rw [show s15 ecU2 = pktR by simp [s15, s14, s13, s12, s11, s10, s9, show ecU2 ≠ ecU1 by decide,
    show ecU2 ≠ ecSubArg by decide, show ecU2 ≠ ecDRest by decide, show ecU2 ≠ ecU4 by decide]] at ec9
  let s16 := sbUpd s15 ecU2 []
  have hs16 : s16 = st' := by
    funext r
    by_cases a1 : r = ecSubArg
    · subst a1; simp [s16, st', s15, s14, sbUpd, show ecSubArg ≠ ecU2 by decide,
        show ecSubArg ≠ ecU1 by decide]
    by_cases a2 : r = ecDRest
    · subst a2; simp [s16, st', s15, s14, s13, sbUpd, show ecDRest ≠ ecU2 by decide,
        show ecDRest ≠ ecU1 by decide, show ecDRest ≠ ecSubArg by decide]
    by_cases a3 : r = ecPosT
    · subst a3; simp [s16, st', s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, sbUpd,
        show ecPosT ≠ ecU2 by decide, show ecPosT ≠ ecU1 by decide, show ecPosT ≠ ecSubArg by decide,
        show ecPosT ≠ ecDRest by decide]
    by_cases a4 : r = ecPosC
    · subst a4; simp [s16, st', s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, sbUpd,
        show ecPosC ≠ ecU2 by decide, show ecPosC ≠ ecU1 by decide, show ecPosC ≠ ecSubArg by decide,
        show ecPosC ≠ ecDRest by decide, show ecPosC ≠ ecPosT by decide]
    by_cases a5 : r = ecU1
    · subst a5; simp [s16, s15, st', hU1, sbUpd, a1, a2, a3, a4, show ecU1 ≠ ecU2 by decide]
    by_cases a6 : r = ecU2
    · subst a6; simp [s16, st', hU2, sbUpd, a1, a2, a3, a4]
    by_cases a7 : r = ecU3
    · subst a7
      dsimp only [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, st']
      simp [sbUpd, hU3, a1, a2, a3, a4, show ecU3 ≠ ecU2 by decide,
        show ecU3 ≠ ecU1 by decide, show ecU3 ≠ ecU4 by decide]
    by_cases a8 : r = ecU4
    · subst a8
      dsimp only [s16, s15, s14, s13, s12, s11, st']
      simp [sbUpd, hU4, a1, a2, a3, a4, show ecU4 ≠ ecU2 by decide,
        show ecU4 ≠ ecU1 by decide]
    simp [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, st',
      sbUpd_ne _ a1, sbUpd_ne _ a2, sbUpd_ne _ a3, sbUpd_ne _ a4,
      sbUpd_ne _ a5, sbUpd_ne _ a6, sbUpd_ne _ a7, sbUpd_ne _ a8]
  rw [show (pairProof [true] (pairProof subC subT)).length =
    2 * 1 + (2 * subC.length + subT.length + 1) + 1 by
    rw [pairProof_length, List.length_singleton, pairProof_length]] at ep4 ec6
  rw [show (pairProof subC subT).length = 2 * subC.length + subT.length + 1 from
    pairProof_length _ _] at ep3 ec4
  rw [List.length_singleton] at ep3
  rw [show (pairProof q w).length = 2 * q.length + w.length + 1 from pairProof_length _ _] at ep4 ec5
  rw [show (pairProof sRest dRest).length = 2 * sRest.length + dRest.length + 1 from
    pairProof_length _ _] at ep6 ec8
  have hpktR : pktR.length =
      2 * (2 * q.length + w.length + 1) + (2 * 1 + (2 * subC.length + subT.length + 1) + 1) + 1 := by
    dsimp only [pktR]; simp only [pairPacket_length, List.length_singleton]
  rw [hpktR] at ep6 ec9
  have hsb := sb_seq1 ep1 (sb_seq1 ep2 (sb_seq1 ec1 (sb_seq1 ec2 (sb_seq1 epu (sb_seq1 ep3
    (sb_seq1 ec3 (sb_seq1 ec4 (sb_seq1 ep4 (sb_seq1 ec5 (sb_seq1 ec6 (sb_seq1 ep5
      (sb_seq1 ec7 (sb_seq1 ep6 (sb_seq1 ec8 ec9))))))))))))))
  rw [show sbUpd s15 ecU2 [] = s16 from rfl, hs16] at hsb
  have hcost : 14 * q.length + 7 * w.length + 20 + (14 * subC.length + 7 * subT.length + 20 +
      (2 * subC.length + 2 + (2 * subT.length + 2 + (1 + (14 * 1 + 7 * (2 * subC.length + subT.length + 1) +
        20 + (2 * 1 + 2 + (2 * (2 * subC.length + subT.length + 1) + 2 +
          (14 * (2 * q.length + w.length + 1) + 7 * (2 * 1 + (2 * subC.length + subT.length + 1) + 1) + 20 +
            (2 * (2 * q.length + w.length + 1) + 2 +
              (2 * (2 * 1 + (2 * subC.length + subT.length + 1) + 1) + 2 +
                (14 * sRest.length + 7 * dRest.length + 20 + (2 * dRest.length + 2 +
                  (14 * (2 * sRest.length + dRest.length + 1) +
                    7 * (2 * (2 * q.length + w.length + 1) +
                      (2 * 1 + (2 * subC.length + subT.length + 1) + 1) + 1) + 20 +
                    (2 * (2 * sRest.length + dRest.length + 1) + 2 +
                      (2 * (2 * (2 * q.length + w.length + 1) +
                        (2 * 1 + (2 * subC.length + subT.length + 1) + 1) + 1) + 2))))))))))))))) ≤
      400 * mcap + 400 := by linarith
  exact ⟨_, hcost, hsb⟩

private def ecTrueBranchSB (M : ClockedOracleMachine) (lvl : OUPTowerLevel)
    (pCs pSub : BinaryMachine.Program) (cCs kCs cSub kSub : Nat) : StackBlock 46 2 :=
  let fail0 : StackBlock 46 2 := sbSeq1 (.push ecFail true) (sbRet 0)
  let callAndAdv : StackBlock 46 2 :=
    sbSeq1 ecPackSubTrueArgSB
      (sbSeq2 (sbCallWordFn 34 pSub cSub kSub ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
        (sbSeq1 (sbClear 46 ecSubArg)
          (sbSeq1 (sbClear 46 ecW)
            (sbSeq1 (sbMoveWord 46 ecSubOut ecDRest ecScr) (ecAdvanceStateSB true))))
        (sbSeq1 (sbClear 46 ecSubArg) fail0))
  sbSeq2 (sbUnpackPairTotal 46 ecPay ecW ecPosC ecScr)
    (sbSeq2 (sbUnpackPairTotal 46 ecQT ecPosT ecExtra ecScr)
      (sbSeq2 (sbIsNil 46 ecExtra)
        (sbSeq2 (ecBuildQCheckSeenSB M pCs cCs kCs true)
          (sbSeq2 (sbCheckPolyLen true 46 lvl.cw lvl.kw ecQ ecW ecU1 ecU2 ecU3 ecU4 ecScr ecScr2)
            callAndAdv
            fail0)
          (sbRet 0))
        fail0)
      fail0)
    fail0

private lemma ecTrueBranch_spec (M : ClockedOracleMachine) (lvl : OUPTowerLevel)
    (subFn : Word → Option Word)
    (pCs pSub : BinaryMachine.Program) (cCs kCs cSub kSub Cq Dq Ccs Dcs Cc Dc Csub Dsub : Nat)
    (hSubBd : EvalSubResBounded subFn)
    (hBQ : ∀ (st : SBState 46) (ansFwd : Word),
      st ⟨13, by omega⟩ = ansFwd.reverse →
      (∀ r : Fin 46, r.val < 12 → st r = []) →
      st ⟨14, by omega⟩ = [] → st ⟨15, by omega⟩ = [] → st ⟨17, by omega⟩ = [] →
      st ⟨18, by omega⟩ = [] → st ⟨19, by omega⟩ = [] → st ⟨20, by omega⟩ = [] →
      st ⟨21, by omega⟩ = [] →
      SB (sbBuildQuery M 23) st 0
        (sbUpd st ⟨14, by omega⟩
          (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen (st ⟨12, by omega⟩))
            (st ⟨12, by omega⟩) ansFwd))
        (Cq * ((st ⟨12, by omega⟩).length + ansFwd.length + 2) ^ Dq))
    (hCs : ∀ (st : SBState 46), (∀ r : Fin 46, r.val < 12 → st r = []) →
      st ecSubOut = [] → st ecSubIdx = [] → st ecSubTmp = [] →
      st ecSubCall = [] → st ecScr = [] →
      match checkSeenQBFn (st ecSubArg) with
      | none => SB (sbCallWordFn 34 pCs cCs kCs ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 1 st (Ccs * ((st ecSubArg).length + 2) ^ Dcs)
      | some w => SB (sbCallWordFn 34 pCs cCs kCs ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 0 (sbUpd st ecSubOut w) (Ccs * ((st ecSubArg).length + 2) ^ Dcs))
    (hChk : ∀ (st : SBState 46),
      st ecU1 = [] → st ecU2 = [] → st ecU3 = [] → st ecU4 = [] →
      st ecScr = [] → st ecScr2 = [] →
      SB (sbCheckPolyLen true 46 lvl.cw lvl.kw ecQ ecW ecU1 ecU2 ecU3 ecU4 ecScr ecScr2) st
        (if decide ((st ecW).length ≤ lvl.cw * ((st ecQ).length + 1) ^ lvl.kw) then 0 else 1)
        st (Cc * ((st ecQ).length + (st ecW).length + 2) ^ Dc))
    (hSub : ∀ (st : SBState 46), (∀ r : Fin 46, r.val < 12 → st r = []) →
      st ecSubOut = [] → st ecSubIdx = [] → st ecSubTmp = [] →
      st ecSubCall = [] → st ecScr = [] →
      match subFn (st ecSubArg) with
      | none => SB (sbCallWordFn 34 pSub cSub kSub ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 1 st (Csub * ((st ecSubArg).length + 2) ^ Dsub)
      | some w => SB (sbCallWordFn 34 pSub cSub kSub ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 0 (sbUpd st ecSubOut w) (Csub * ((st ecSubArg).length + 2) ^ Dsub))
    (mcap argL : Nat) (pkt sLvl sRest : Word) (expB : Bool) (ansRev seenQB : Word)
    (rem : Nat) (tlCert qTree tlTree payC dLvl dRest : Word)
    (hpL : pkt.length ≤ mcap) (haL : ansRev.length ≤ mcap) (hsL : seenQB.length ≤ mcap)
    (hmqL : M.maxQueryLen pkt ≤ mcap) (hsRL : sRest.length ≤ mcap)
    (hpayL : payC.length ≤ mcap) (hqtL : qTree.length ≤ mcap) (htcL : tlCert.length ≤ mcap)
    (httL : tlTree.length ≤ mcap) (hdL : (pairPacket dLvl dRest).length + qTree.length ≤ argL)
    (haM : argL ≤ mcap) (h1m : 1 ≤ mcap) :
    let q := bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen pkt) pkt ansRev.reverse
    let st0 := ecBranchPreState pkt sLvl sRest expB ansRev seenQB rem tlCert qTree tlTree payC dLvl dRest
    let mBqCs := Cq * 2 ^ Dq * (mcap + 2) ^ Dq + Ccs * 8 ^ Dcs * (mcap + 2) ^ Dcs + 300 * mcap
    let mChk := Cc * 4 ^ Dc * (mcap + 2) ^ Dc
    let mSub := Csub * 16 ^ Dsub * (mcap + 2) ^ Dsub
    ∃ (qb : Fin 2), ∃ sf bd,
      (match unpackPairProof payC, unpackPairProof qTree with
       | some (w, subC), some (subT, padT) =>
           if padT == [] && checkSeenQB q true seenQB &&
               decide (w.length ≤ lvl.cw * (q.length + 1) ^ lvl.kw) then
             match subFn (pairPacket (pairPacket sRest dRest)
                 (pairPacket (pairPacket q w) (pairPacket [true] (pairPacket subC subT)))) with
             | none => qb = 0 ∧ sf ecFail = [true]
             | some nextDRest =>
                 qb = 1 ∧
                 sf = ecState pkt sLvl sRest expB (true :: ansRev)
                   (pairPacket (pairPacket q [true]) seenQB) rem tlCert tlTree dLvl nextDRest ∧
                 (pairPacket dLvl nextDRest).length ≤ (pairPacket dLvl dRest).length + qTree.length
           else qb = 0 ∧ sf ecFail = [true]
       | _, _ => qb = 0 ∧ sf ecFail = [true]) ∧
      bd ≤ mBqCs + mChk + mSub + 1400 * mcap ∧
      SB (ecTrueBranchSB M lvl pCs pSub cCs kCs cSub kSub) st0 qb sf bd := by
  intro q st0 mBqCs mChk mSub
  have hst0_clean : ∀ r : Fin 46,
      r ≠ ecPkt → r ≠ ecAnsRev → r ≠ ecRem → r ≠ ecSLvl → r ≠ ecSRest →
      r ≠ ecExp → r ≠ ecSeen → r ≠ ecCertTl → r ≠ ecQT → r ≠ ecTreeTl →
      r ≠ ecPay → r ≠ ecDLvl → r ≠ ecDRest → st0 r = [] := fun r a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 => by
    simp [st0, ecBranchPreState, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13]
  have hDRL : dRest.length ≤ mcap := by
    have : dRest.length ≤ (pairPacket dLvl dRest).length := by rw [pairPacket_length]; omega
    omega
  have hpP : st0 ecPay = payC := by
    simp [st0, ecBranchPreState, show ecPay ≠ ecPkt by decide, show ecPay ≠ ecAnsRev by decide,
      show ecPay ≠ ecRem by decide, show ecPay ≠ ecSLvl by decide, show ecPay ≠ ecSRest by decide,
      show ecPay ≠ ecExp by decide, show ecPay ≠ ecSeen by decide, show ecPay ≠ ecCertTl by decide,
      show ecPay ≠ ecQT by decide, show ecPay ≠ ecTreeTl by decide]
  obtain ⟨s1, e1, h1s, h1n⟩ := sb_unpackPairTotal (k := 46) (pkt := ecPay) (rU := ecW)
    (rV := ecPosC) (rScr := ecScr) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) st0 (hst0_clean _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hst0_clean _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hst0_clean _ (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [hpP] at e1 h1s h1n
  cases huP : unpackPairProof payC with
  | none =>
      rw [huP] at e1; rw [h1n huP] at e1
      let s1' := sbUpd st0 ecPay []
      have epf := sb_push ecFail true s1'
      rw [show s1' ecFail = [] by simp [s1', show ecFail ≠ ecPay by decide,
        hst0_clean ecFail (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]] at epf
      refine ⟨0, sbUpd s1' ecFail [true], _, ⟨rfl, by simp [sbUpd]⟩, ?_,
        sb_seq2_1 e1 (sb_seq1 epf (sb_ret (0 : Fin 2) _))⟩
      omega
  | some prP =>
      rcases prP with ⟨w, subC⟩
      have heqP := unpackPairProof_eq_pair' huP
      have hwL : w.length ≤ mcap := by rw [heqP, pairPacket_length] at hpayL; omega
      have hscL : subC.length ≤ mcap := by rw [heqP, pairPacket_length] at hpayL; omega
      rw [huP] at e1; rw [h1s w subC huP] at e1
      let s1' := sbUpd (sbUpd (sbUpd st0 ecPay []) ecW w) ecPosC subC
      have hs1'_QT : s1' ecQT = qTree := by
        simp [s1', st0, ecBranchPreState, show ecQT ≠ ecPosC by decide, show ecQT ≠ ecW by decide,
          show ecQT ≠ ecPay by decide, show ecQT ≠ ecCertTl by decide, show ecQT ≠ ecSeen by decide,
          show ecQT ≠ ecExp by decide, show ecQT ≠ ecSRest by decide, show ecQT ≠ ecSLvl by decide,
          show ecQT ≠ ecRem by decide, show ecQT ≠ ecAnsRev by decide, show ecQT ≠ ecPkt by decide]
      obtain ⟨s2, e2, h2s, h2n⟩ := sb_unpackPairTotal (k := 46) (pkt := ecQT) (rU := ecPosT)
        (rV := ecExtra) (rScr := ecScr) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) s1'
        (by simp [s1', sbUpd, show ecPosT ≠ ecPosC by decide, show ecPosT ≠ ecW by decide,
          show ecPosT ≠ ecPay by decide, hst0_clean ecPosT (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
        (by simp [s1', sbUpd, show ecExtra ≠ ecPosC by decide, show ecExtra ≠ ecW by decide,
          show ecExtra ≠ ecPay by decide, hst0_clean ecExtra (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
        (by simp [s1', sbUpd, show ecScr ≠ ecPosC by decide, show ecScr ≠ ecW by decide,
          show ecScr ≠ ecPay by decide, hst0_clean ecScr (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
      rw [hs1'_QT] at e2 h2s h2n
      cases huQT : unpackPairProof qTree with
      | none =>
          rw [huQT] at e2; rw [h2n huQT] at e2
          let s2' := sbUpd s1' ecQT []
          have epf := sb_push ecFail true s2'
          rw [show s2' ecFail = [] by simp [s2', s1', sbUpd, show ecFail ≠ ecQT by decide,
            show ecFail ≠ ecPosC by decide, show ecFail ≠ ecW by decide, show ecFail ≠ ecPay by decide,
            hst0_clean ecFail (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]] at epf
          refine ⟨0, sbUpd s2' ecFail [true], _, ⟨rfl, by simp [sbUpd]⟩, ?_,
            sb_seq2_0 e1 (sb_seq2_1 e2 (sb_seq1 epf (sb_ret (0 : Fin 2) _)))⟩
          omega
      | some prQT =>
          rcases prQT with ⟨subT, padT⟩
          have heqQT := unpackPairProof_eq_pair' huQT
          have hstL : subT.length ≤ mcap := by rw [heqQT, pairPacket_length] at hqtL; omega
          have hqtsub : 2 * subT.length + padT.length + 1 = qTree.length := by rw [heqQT, pairPacket_length]
          rw [huQT] at e2; rw [h2s subT padT huQT] at e2
          let s2' := sbUpd (sbUpd (sbUpd s1' ecQT []) ecPosT subT) ecExtra padT
          have eiEx := sb_isNil ecExtra s2'
          rw [show s2' ecExtra = padT by simp [s2']] at eiEx
          by_cases hPad : padT = []
          · subst hPad; simp only [beq_self_eq_true, Bool.true_and] at eiEx ⊢
            have hs2_fn : s2' = fun r : Fin 46 =>
                if r = ecW then w else if r = ecPosC then subC else if r = ecPosT then subT
                else if r = ecPkt then pkt else if r = ecAnsRev then ansRev
                else if r = ecRem then List.replicate rem true else if r = ecSLvl then sLvl
                else if r = ecSRest then sRest else if r = ecExp then [expB]
                else if r = ecSeen then seenQB else if r = ecCertTl then tlCert
                else if r = ecTreeTl then tlTree else if r = ecDLvl then dLvl
                else if r = ecDRest then dRest else [] := by
              funext r
              by_cases c1 : r = ecExtra; · subst c1; simp [s2', show ecExtra ≠ ecW by decide,
                show ecExtra ≠ ecPosC by decide, show ecExtra ≠ ecPosT by decide, show ecExtra ≠ ecPkt by decide,
                show ecExtra ≠ ecAnsRev by decide, show ecExtra ≠ ecRem by decide, show ecExtra ≠ ecSLvl by decide,
                show ecExtra ≠ ecSRest by decide, show ecExtra ≠ ecExp by decide, show ecExtra ≠ ecSeen by decide,
                show ecExtra ≠ ecCertTl by decide, show ecExtra ≠ ecTreeTl by decide, show ecExtra ≠ ecDLvl by decide,
                show ecExtra ≠ ecDRest by decide]
              by_cases c2 : r = ecPosT; · subst c2; simp [s2', sbUpd, show ecPosT ≠ ecW by decide,
                show ecPosT ≠ ecPosC by decide]
              by_cases c3 : r = ecQT; · subst c3; simp [s2', sbUpd, show ecQT ≠ ecW by decide,
                show ecQT ≠ ecPosC by decide, show ecQT ≠ ecPosT by decide, show ecQT ≠ ecPkt by decide,
                show ecQT ≠ ecAnsRev by decide, show ecQT ≠ ecRem by decide, show ecQT ≠ ecSLvl by decide,
                show ecQT ≠ ecSRest by decide, show ecQT ≠ ecExp by decide, show ecQT ≠ ecSeen by decide,
                show ecQT ≠ ecCertTl by decide, show ecQT ≠ ecTreeTl by decide, show ecQT ≠ ecDLvl by decide,
                show ecQT ≠ ecDRest by decide]
              by_cases c4 : r = ecPosC; · subst c4; simp [s2', s1', sbUpd, show ecPosC ≠ ecW by decide]
              by_cases c5 : r = ecW; · subst c5; simp [s2', s1', sbUpd]
              by_cases c6 : r = ecPay; · subst c6; simp [s2', s1', sbUpd, show ecPay ≠ ecW by decide,
                show ecPay ≠ ecPosC by decide, show ecPay ≠ ecPosT by decide, show ecPay ≠ ecPkt by decide,
                show ecPay ≠ ecAnsRev by decide, show ecPay ≠ ecRem by decide, show ecPay ≠ ecSLvl by decide,
                show ecPay ≠ ecSRest by decide, show ecPay ≠ ecExp by decide, show ecPay ≠ ecSeen by decide,
                show ecPay ≠ ecCertTl by decide, show ecPay ≠ ecTreeTl by decide, show ecPay ≠ ecDLvl by decide,
                show ecPay ≠ ecDRest by decide]
              rw [show s2' r = st0 r by
                simp [s2', s1', sbUpd_ne _ c1, sbUpd_ne _ c2, sbUpd_ne _ c3,
                  sbUpd_ne _ c4, sbUpd_ne _ c5, sbUpd_ne _ c6]]
              simp [st0, ecBranchPreState, c2, c3, c4, c5, c6]
            have hs2_low : ∀ r : Fin 46, r.val < 12 → s2' r = [] := fun r hr => by
              rw [hs2_fn]; simp [Fin.ext_iff, show r.val ≠ 42 by omega, show r.val ≠ 43 by omega,
                show r.val ≠ 44 by omega, show r.val ≠ 12 by omega, show r.val ≠ 13 by omega,
                show r.val ≠ 22 by omega, show r.val ≠ 23 by omega, show r.val ≠ 24 by omega,
                show r.val ≠ 25 by omega, show r.val ≠ 26 by omega, show r.val ≠ 33 by omega,
                show r.val ≠ 35 by omega, show r.val ≠ 29 by omega, show r.val ≠ 30 by omega]
            have hs2_14 : ∀ r : Fin 46, 14 ≤ r.val → r.val ≤ 21 → s2' r = [] := fun r h1 h2 => by
              rw [hs2_fn]; simp [Fin.ext_iff, show r.val ≠ 42 by omega, show r.val ≠ 43 by omega,
                show r.val ≠ 44 by omega, show r.val ≠ 12 by omega, show r.val ≠ 13 by omega,
                show r.val ≠ 22 by omega, show r.val ≠ 23 by omega, show r.val ≠ 24 by omega,
                show r.val ≠ 25 by omega, show r.val ≠ 26 by omega, show r.val ≠ 33 by omega,
                show r.val ≠ 35 by omega, show r.val ≠ 29 by omega, show r.val ≠ 30 by omega]
            obtain ⟨qbcs, s3, bdcs, hspcs, hbdcs, ecs⟩ := ecBuildQCheckSeen_spec M pCs cCs kCs
              Cq Dq Ccs Dcs true hBQ hCs mcap s2' pkt ansRev seenQB hs2_low hs2_14
              (by rw [hs2_fn]; simp [ecPkt, ecW, ecPosC, ecPosT])
              (by rw [hs2_fn]; simp [ecAnsRev, ecW, ecPosC, ecPosT, ecPkt])
              (by rw [hs2_fn]; simp [ecSeen, ecW, ecPosC, ecPosT, ecPkt, ecAnsRev, ecRem, ecSLvl, ecSRest, ecExp])
              (by rw [hs2_fn]; simp [ecFail, ecW, ecPosC, ecPosT, ecPkt, ecAnsRev, ecRem, ecSLvl, ecSRest, ecExp,
                ecSeen, ecCertTl, ecTreeTl, ecDLvl, ecDRest])
              (by rw [hs2_fn]; simp [ecU1, ecW, ecPosC, ecPosT, ecPkt, ecAnsRev, ecRem, ecSLvl, ecSRest, ecExp,
                ecSeen, ecCertTl, ecTreeTl, ecDLvl, ecDRest])
              (by rw [hs2_fn]; simp [ecU2, ecW, ecPosC, ecPosT, ecPkt, ecAnsRev, ecRem, ecSLvl, ecSRest, ecExp,
                ecSeen, ecCertTl, ecTreeTl, ecDLvl, ecDRest])
              hpL haL hsL hmqL h1m
            change let q' := q; _ at hspcs
            dsimp only at hspcs
            by_cases hseen : checkSeenQB q true seenQB = true
            · have hspcs' : qbcs = 0 ∧ s3 = sbUpd s2' ecQ q := by
                simp only [q] at hseen; simpa [hseen] using hspcs
              simp only [hseen, Bool.true_and]
              rcases hspcs' with ⟨rfl, rfl⟩
              let s3' := sbUpd s2' ecQ q
              have echk := hChk s3'
                (by dsimp only [s3']; rw [sbUpd_ne _ (by decide), hs2_fn]; simp [ecU1, ecW, ecPosC, ecPosT, ecPkt,
                  ecAnsRev, ecRem,
                  ecSLvl, ecSRest, ecExp, ecSeen, ecCertTl, ecTreeTl, ecDLvl, ecDRest])
                (by dsimp only [s3']; rw [sbUpd_ne _ (by decide), hs2_fn]; simp [ecU2, ecW, ecPosC, ecPosT, ecPkt,
                  ecAnsRev, ecRem,
                  ecSLvl, ecSRest, ecExp, ecSeen, ecCertTl, ecTreeTl, ecDLvl, ecDRest])
                (by dsimp only [s3']; rw [sbUpd_ne _ (by decide), hs2_fn]; simp [ecU3, ecW, ecPosC, ecPosT, ecPkt,
                  ecAnsRev, ecRem,
                  ecSLvl, ecSRest, ecExp, ecSeen, ecCertTl, ecTreeTl, ecDLvl, ecDRest])
                (by dsimp only [s3']; rw [sbUpd_ne _ (by decide), hs2_fn]; simp [ecU4, ecW, ecPosC, ecPosT, ecPkt,
                  ecAnsRev, ecRem,
                  ecSLvl, ecSRest, ecExp, ecSeen, ecCertTl, ecTreeTl, ecDLvl, ecDRest])
                (by dsimp only [s3']; rw [sbUpd_ne _ (by decide), hs2_fn]; simp [ecScr, ecW, ecPosC, ecPosT, ecPkt,
                  ecAnsRev, ecRem,
                  ecSLvl, ecSRest, ecExp, ecSeen, ecCertTl, ecTreeTl, ecDLvl, ecDRest])
                (by dsimp only [s3']; rw [sbUpd_ne _ (by decide), hs2_fn]; simp [ecScr2, ecW, ecPosC, ecPosT, ecPkt,
                  ecAnsRev, ecRem,
                  ecSLvl, ecSRest, ecExp, ecSeen, ecCertTl, ecTreeTl, ecDLvl, ecDRest])
              have hs3_Q : s3' ecQ = q := by simp [s3']
              have hs3_W : s3' ecW = w := by dsimp only [s3']; rw [sbUpd_ne _ (by decide), hs2_fn]; simp
              rw [hs3_Q, hs3_W] at echk
              have hq_le : q.length ≤ mcap := le_trans (PNP.UniformOUP.bmBuildQuery_length_le _ _ _ _ _ _ _) hmqL
              have hchk_bd : Cc * (q.length + w.length + 2) ^ Dc ≤ mChk := by
                have hb : q.length + w.length + 2 ≤ 4 * (mcap + 2) := by omega
                have hm := Nat.mul_le_mul_left Cc (Nat.pow_le_pow_left hb Dc)
                rw [Nat.mul_pow] at hm; simpa [mChk, Nat.mul_assoc] using hm
              by_cases hwl : w.length ≤ lvl.cw * (q.length + 1) ^ lvl.kw
              · simp only [hwl, decide_true, ↓reduceIte] at echk ⊢
                obtain ⟨bdp, hbdp, epk⟩ := ecPackSubTrueArg_spec mcap s3' q w subC subT sRest dRest
                  hs3_Q hs3_W
                  (by dsimp only [s3']; rw [sbUpd_ne _ (by decide), hs2_fn]; simp [ecPosC, ecW])
                  (by dsimp only [s3']; rw [sbUpd_ne _ (by decide), hs2_fn]; simp [ecPosT, ecW, ecPosC])
                  (by dsimp only [s3']; rw [sbUpd_ne _ (by decide), hs2_fn]; simp [ecSRest, ecW, ecPosC, ecPosT, ecPkt,
                    ecAnsRev,
                    ecRem, ecSLvl])
                  (by dsimp only [s3']; rw [sbUpd_ne _ (by decide), hs2_fn]; simp [ecDRest, ecW, ecPosC, ecPosT, ecPkt,
                    ecAnsRev,
                    ecRem, ecSLvl, ecSRest, ecExp, ecSeen, ecCertTl, ecTreeTl, ecDLvl])
                  (by dsimp only [s3']; rw [sbUpd_ne _ (by decide), hs2_fn]; simp [ecU1, ecW, ecPosC, ecPosT, ecPkt,
                    ecAnsRev,
                    ecRem, ecSLvl, ecSRest, ecExp, ecSeen, ecCertTl, ecTreeTl, ecDLvl, ecDRest])
                  (by dsimp only [s3']; rw [sbUpd_ne _ (by decide), hs2_fn]; simp [ecU2, ecW, ecPosC, ecPosT, ecPkt,
                    ecAnsRev,
                    ecRem, ecSLvl, ecSRest, ecExp, ecSeen, ecCertTl, ecTreeTl, ecDLvl, ecDRest])
                  (by dsimp only [s3']; rw [sbUpd_ne _ (by decide), hs2_fn]; simp [ecU3, ecW, ecPosC, ecPosT, ecPkt,
                    ecAnsRev,
                    ecRem, ecSLvl, ecSRest, ecExp, ecSeen, ecCertTl, ecTreeTl, ecDLvl, ecDRest])
                  (by dsimp only [s3']; rw [sbUpd_ne _ (by decide), hs2_fn]; simp [ecU4, ecW, ecPosC, ecPosT, ecPkt,
                    ecAnsRev,
                    ecRem, ecSLvl, ecSRest, ecExp, ecSeen, ecCertTl, ecTreeTl, ecDLvl, ecDRest])
                  (by dsimp only [s3']; rw [sbUpd_ne _ (by decide), hs2_fn]; simp [ecSubArg, ecW, ecPosC, ecPosT, ecPkt,
                    ecAnsRev,
                    ecRem, ecSLvl, ecSRest, ecExp, ecSeen, ecCertTl, ecTreeTl, ecDLvl, ecDRest])
                  (by dsimp only [s3']; rw [sbUpd_ne _ (by decide), hs2_fn]; simp [ecScr, ecW, ecPosC, ecPosT, ecPkt,
                    ecAnsRev,
                    ecRem, ecSLvl, ecSRest, ecExp, ecSeen, ecCertTl, ecTreeTl, ecDLvl, ecDRest])
                  hq_le hwL hscL hstL hsRL hDRL h1m
                let subArg := pairPacket (pairPacket sRest dRest)
                  (pairPacket (pairPacket q w) (pairPacket [true] (pairPacket subC subT)))
                let s4 := sbUpd (sbUpd (sbUpd (sbUpd s3' ecPosC []) ecPosT []) ecDRest []) ecSubArg subArg
                change SB ecPackSubTrueArgSB s3' 0 s4 bdp at epk
                have hs4_low : ∀ r : Fin 46, r.val < 12 → s4 r = [] := fun r hr => by
                  simp [s4, s3', sbUpd, show r ≠ ecSubArg by intro h; rw [h] at hr; exact absurd hr (by decide),
                    show r ≠ ecDRest by intro h; rw [h] at hr; exact absurd hr (by decide),
                    show r ≠ ecPosT by intro h; rw [h] at hr; exact absurd hr (by decide),
                    show r ≠ ecPosC by intro h; rw [h] at hr; exact absurd hr (by decide),
                    show r ≠ ecQ by intro h; rw [h] at hr; exact absurd hr (by decide), hs2_low r hr]
                have hs4_eq : ∀ {r : Fin 46}, r ≠ ecSubArg → r ≠ ecDRest → r ≠ ecPosT → r ≠ ecPosC →
                    r ≠ ecQ → s4 r = s2' r := fun {r} b1 b2 b3 b4 b5 => by
                  simp [s4, s3', sbUpd_ne _ b1, sbUpd_ne _ b2, sbUpd_ne _ b3, sbUpd_ne _ b4, sbUpd_ne _ b5]
                have esub := hSub s4 hs4_low
                  (by rw [hs4_eq (by decide) (by decide) (by decide) (by decide) (by decide), hs2_fn]; simp [ecSubOut,
                    ecW, ecPosC, ecPosT, ecPkt, ecAnsRev, ecRem, ecSLvl, ecSRest, ecExp, ecSeen, ecCertTl, ecTreeTl,
                    ecDLvl, ecDRest])
                  (by rw [hs4_eq (by decide) (by decide) (by decide) (by decide) (by decide), hs2_fn]; simp [ecSubIdx,
                    ecW, ecPosC, ecPosT, ecPkt, ecAnsRev, ecRem, ecSLvl, ecSRest, ecExp, ecSeen, ecCertTl, ecTreeTl,
                    ecDLvl, ecDRest])
                  (by rw [hs4_eq (by decide) (by decide) (by decide) (by decide) (by decide), hs2_fn]; simp [ecSubTmp,
                    ecW, ecPosC, ecPosT, ecPkt, ecAnsRev, ecRem, ecSLvl, ecSRest, ecExp, ecSeen, ecCertTl, ecTreeTl,
                    ecDLvl, ecDRest])
                  (by rw [hs4_eq (by decide) (by decide) (by decide) (by decide) (by decide), hs2_fn]; simp [ecSubCall,
                    ecW, ecPosC, ecPosT, ecPkt, ecAnsRev, ecRem, ecSLvl, ecSRest, ecExp, ecSeen, ecCertTl, ecTreeTl,
                    ecDLvl, ecDRest])
                  (by rw [hs4_eq (by decide) (by decide) (by decide) (by decide) (by decide), hs2_fn]; simp [ecScr,
                    ecW, ecPosC, ecPosT, ecPkt, ecAnsRev, ecRem, ecSLvl, ecSRest, ecExp, ecSeen, ecCertTl, ecTreeTl,
                    ecDLvl, ecDRest])
                have hs4_arg : s4 ecSubArg = subArg := by simp [s4]
                rw [hs4_arg] at esub
                have hsub_len : subArg.length + 2 ≤ 16 * (mcap + 2) := by
                  dsimp only [subArg]; simp only [pairPacket_length, List.length_singleton]; omega
                have hsub_bd : Csub * (subArg.length + 2) ^ Dsub ≤ mSub := by
                  have hm := Nat.mul_le_mul_left Csub (Nat.pow_le_pow_left hsub_len Dsub)
                  rw [Nat.mul_pow] at hm; simpa [mSub, Nat.mul_assoc] using hm
                have ecSA := sb_clear ecSubArg s4; rw [hs4_arg] at ecSA
                cases hsf_eval : subFn subArg with
                | none =>
                    rw [hsf_eval] at esub
                    let s4' := sbUpd s4 ecSubArg []
                    have epf := sb_push ecFail true s4'
                    rw [show s4' ecFail = [] by
                      dsimp only [s4']
                      rw [sbUpd_ne _ (by decide), hs4_eq (by decide) (by decide) (by decide) (by decide) (by decide),
                        hs2_fn]; simp [ecFail, ecW, ecPosC, ecPosT, ecPkt, ecAnsRev, ecRem, ecSLvl, ecSRest, ecExp,
                        ecSeen, ecCertTl, ecTreeTl, ecDLvl, ecDRest]] at epf
                    refine ⟨0, sbUpd s4' ecFail [true], _, ?_, ?_,
                      sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 eiEx (sb_seq2_0 ecs
                        (sb_seq2_0 echk (sb_seq1 epk (sb_seq2_1 esub (sb_seq1 ecSA
                          (sb_seq1 epf (sb_ret (0 : Fin 2) _)))))))))⟩
                    · exact ⟨rfl, by simp [sbUpd]⟩
                    · have : subArg.length ≤ 16 * mcap + 20 := by
                        dsimp only [subArg]; simp only [pairPacket_length, List.length_singleton]; omega
                      omega
                | some nextDRest =>
                    rw [hsf_eval] at esub
                    let s5 := sbUpd s4 ecSubOut nextDRest
                    have ecSA5 := sb_clear ecSubArg s5
                    rw [show s5 ecSubArg = subArg by
                      dsimp only [s5]; rw [sbUpd_ne _ (by decide), hs4_arg]] at ecSA5
                    let s6 := sbUpd s5 ecSubArg []
                    have ecW6 := sb_clear ecW s6
                    rw [show s6 ecW = w by
                      dsimp only [s6, s5]
                      rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                        hs4_eq (by decide) (by decide) (by decide) (by decide) (by decide), hs2_fn]
                      simp] at ecW6
                    let s7 := sbUpd s6 ecW []
                    have emv := sb_moveWord (k := 46) (src := ecSubOut) (dst := ecDRest) (scr := ecScr)
                      (by decide) (by decide) (by decide) s7
                      (by simp [s7, s6, s5, s4, sbUpd, show ecDRest ≠ ecW by decide,
                        show ecDRest ≠ ecSubArg by decide, show ecDRest ≠ ecSubOut by decide])
                      (by dsimp only [s7, s6, s5]
                          rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                            hs4_eq (by decide) (by decide) (by decide) (by decide) (by decide), hs2_fn]
                          simp [Fin.ext_iff])
                    rw [show s7 ecSubOut = nextDRest by
                      simp [s7, s6, s5, sbUpd, show ecSubOut ≠ ecW by decide,
                        show ecSubOut ≠ ecSubArg by decide]] at emv
                    let s8 := sbUpd (sbUpd s7 ecSubOut []) ecDRest nextDRest
                    have hs8 : s8 = ecAdvPreState pkt sLvl sRest expB ansRev seenQB rem tlCert tlTree
                        dLvl nextDRest q := by
                      funext r
                      by_cases a1 : r = ecDRest
                      · subst a1; simp [s8, ecAdvPreState, show ecDRest ≠ ecPkt by decide,
                          show ecDRest ≠ ecAnsRev by decide, show ecDRest ≠ ecQ by decide,
                          show ecDRest ≠ ecRem by decide, show ecDRest ≠ ecSLvl by decide,
                          show ecDRest ≠ ecSRest by decide, show ecDRest ≠ ecExp by decide,
                          show ecDRest ≠ ecSeen by decide, show ecDRest ≠ ecCertTl by decide,
                          show ecDRest ≠ ecTreeTl by decide, show ecDRest ≠ ecDLvl by decide]
                      by_cases a2 : r = ecSubOut
                      · subst a2; simp [s8, sbUpd, ecAdvPreState, show ecSubOut ≠ ecPkt by decide,
                          show ecSubOut ≠ ecAnsRev by decide, show ecSubOut ≠ ecQ by decide,
                          show ecSubOut ≠ ecRem by decide, show ecSubOut ≠ ecSLvl by decide,
                          show ecSubOut ≠ ecSRest by decide, show ecSubOut ≠ ecExp by decide,
                          show ecSubOut ≠ ecSeen by decide, show ecSubOut ≠ ecCertTl by decide,
                          show ecSubOut ≠ ecTreeTl by decide, show ecSubOut ≠ ecDLvl by decide,
                          show ecSubOut ≠ ecDRest by decide]
                      by_cases a3 : r = ecW
                      · subst a3; simp [s8, s7, sbUpd, ecAdvPreState, show ecW ≠ ecPkt by decide,
                          show ecW ≠ ecAnsRev by decide, show ecW ≠ ecQ by decide,
                          show ecW ≠ ecRem by decide, show ecW ≠ ecSLvl by decide,
                          show ecW ≠ ecSRest by decide, show ecW ≠ ecExp by decide,
                          show ecW ≠ ecSeen by decide, show ecW ≠ ecCertTl by decide,
                          show ecW ≠ ecTreeTl by decide, show ecW ≠ ecDLvl by decide,
                          show ecW ≠ ecDRest by decide]
                      by_cases a4 : r = ecSubArg
                      · subst a4; simp [s8, s7, s6, sbUpd, ecAdvPreState, show ecSubArg ≠ ecPkt by decide,
                          show ecSubArg ≠ ecAnsRev by decide, show ecSubArg ≠ ecQ by decide,
                          show ecSubArg ≠ ecRem by decide, show ecSubArg ≠ ecSLvl by decide,
                          show ecSubArg ≠ ecSRest by decide, show ecSubArg ≠ ecExp by decide,
                          show ecSubArg ≠ ecSeen by decide, show ecSubArg ≠ ecCertTl by decide,
                          show ecSubArg ≠ ecTreeTl by decide, show ecSubArg ≠ ecDLvl by decide,
                          show ecSubArg ≠ ecDRest by decide]
                      by_cases a5 : r = ecPosT
                      · subst a5; simp [s8, s7, s6, s5, s4, sbUpd, ecAdvPreState, show ecPosT ≠ ecPkt by decide,
                          show ecPosT ≠ ecAnsRev by decide, show ecPosT ≠ ecQ by decide,
                          show ecPosT ≠ ecRem by decide, show ecPosT ≠ ecSLvl by decide,
                          show ecPosT ≠ ecSRest by decide, show ecPosT ≠ ecExp by decide,
                          show ecPosT ≠ ecSeen by decide, show ecPosT ≠ ecCertTl by decide,
                          show ecPosT ≠ ecTreeTl by decide, show ecPosT ≠ ecDLvl by decide,
                          show ecPosT ≠ ecDRest by decide]
                      by_cases a6 : r = ecPosC
                      · subst a6; simp [s8, s7, s6, s5, s4, sbUpd, ecAdvPreState, show ecPosC ≠ ecPkt by decide,
                          show ecPosC ≠ ecAnsRev by decide, show ecPosC ≠ ecQ by decide,
                          show ecPosC ≠ ecRem by decide, show ecPosC ≠ ecSLvl by decide,
                          show ecPosC ≠ ecSRest by decide, show ecPosC ≠ ecExp by decide,
                          show ecPosC ≠ ecSeen by decide, show ecPosC ≠ ecCertTl by decide,
                          show ecPosC ≠ ecTreeTl by decide, show ecPosC ≠ ecDLvl by decide,
                          show ecPosC ≠ ecDRest by decide]
                      by_cases a7 : r = ecQ
                      · subst a7; simp [s8, s7, s6, s5, s4, s3', sbUpd, ecAdvPreState, show ecQ ≠ ecPkt by decide,
                          show ecQ ≠ ecAnsRev by decide]
                      simp [s8, s7, s6, s5, sbUpd, a1, a2, a3, a4,
                        hs4_eq a4 a1 a5 a6 a7, hs2_fn, ecAdvPreState, a5, a6, a7]
                    obtain ⟨bda, hbda, eadv⟩ := ecAdvanceState_spec true mcap pkt sLvl sRest expB
                      ansRev seenQB rem tlCert tlTree dLvl nextDRest q hq_le hsL htcL httL h1m
                    rw [← hs8] at eadv
                    have hres_bd : nextDRest.length ≤ dRest.length + subT.length :=
                      hSubBd sRest dRest (pairPacket q w) [true] subC subT nextDRest hsf_eval
                    have hnext_pk : (pairPacket dLvl nextDRest).length ≤
                        (pairPacket dLvl dRest).length + qTree.length := by
                      simp only [pairPacket_length]; omega
                    refine ⟨1, _, _, ?_, ?_,
                      sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 eiEx (sb_seq2_0 ecs
                        (sb_seq2_0 echk (sb_seq1 epk (sb_seq2_0 esub (sb_seq1 ecSA5
                          (sb_seq1 ecW6 (sb_seq1 emv eadv)))))))))⟩
                    · exact ⟨rfl, rfl, hnext_pk⟩
                    · have hsubL : subArg.length ≤ 16 * mcap + 20 := by
                        dsimp only [subArg]; simp only [pairPacket_length, List.length_singleton]; omega
                      have hnrL : nextDRest.length ≤ 2 * mcap := by omega
                      omega
              · simp only [hwl, decide_false, Bool.false_eq_true, ↓reduceIte] at echk ⊢
                have epf := sb_push ecFail true s3'
                rw [show s3' ecFail = [] by
                  dsimp only [s3']
                  rw [sbUpd_ne _ (by decide), hs2_fn]; simp [ecFail, ecW, ecPosC, ecPosT, ecPkt, ecAnsRev,
                    ecRem, ecSLvl, ecSRest, ecExp, ecSeen, ecCertTl, ecTreeTl, ecDLvl, ecDRest]] at epf
                refine ⟨0, sbUpd s3' ecFail [true], _, ⟨rfl, by simp [sbUpd]⟩, ?_,
                  sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 eiEx (sb_seq2_0 ecs
                    (sb_seq2_1 echk (sb_seq1 epf (sb_ret (0 : Fin 2) _))))))⟩
                omega
            · have hsf : checkSeenQB q true seenQB = false := Bool.eq_false_iff.mpr hseen
              have hspcs' : qbcs = 1 ∧ s3 ecFail = [true] := by
                simp only [q] at hseen; simpa [hseen] using hspcs
              simp only [hsf, Bool.false_eq_true, Bool.false_and]
              rcases hspcs' with ⟨rfl, hf⟩
              refine ⟨0, s3, _, ⟨rfl, hf⟩, ?_,
                sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 eiEx (sb_seq2_1 ecs (sb_ret (0 : Fin 2) s3))))⟩
              omega
          · have hPf := beq_false_of_ne hPad
            simp only [hPf, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at eiEx ⊢
            have epf := sb_push ecFail true s2'
            rw [show s2' ecFail = [] by simp [s2', s1', sbUpd, show ecFail ≠ ecExtra by decide,
              show ecFail ≠ ecPosT by decide, show ecFail ≠ ecQT by decide, show ecFail ≠ ecPosC by decide,
              show ecFail ≠ ecW by decide, show ecFail ≠ ecPay by decide,
              hst0_clean ecFail (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]] at epf
            refine ⟨0, sbUpd s2' ecFail [true], _, ⟨rfl, by simp [sbUpd]⟩, ?_,
              sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_1 eiEx (sb_seq1 epf (sb_ret (0 : Fin 2) _))))⟩
            omega

private def ecPosBranchSB (lvl : OUPTowerLevel)
    (pSub : BinaryMachine.Program) (cSub kSub : Nat) : StackBlock 46 2 :=
  let fail0 : StackBlock 46 2 := sbSeq1 (.push ecFail true) (sbRet 0)
  let callAndAdv : StackBlock 46 2 :=
    sbSeq1 ecPackSubTrueArgSB
      (sbSeq2 (sbCallWordFn 34 pSub cSub kSub ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
        (sbSeq1 (sbClear 46 ecSubArg)
          (sbSeq1 (sbMoveWord 46 ecSubOut ecDRest ecScr)
            (sbSeq1 (sbPackPair 46 ecW ecDLvl ecU1 ecScr)
              (sbSeq1 (sbClear 46 ecW)
                (sbSeq1 (sbClear 46 ecDLvl)
                  (sbSeq1 (sbMoveWord 46 ecU1 ecDLvl ecScr) (ecAdvanceStateSB false)))))))
        (sbSeq1 (sbClear 46 ecSubArg) fail0))
  let parseAndCall : StackBlock 46 2 :=
    sbSeq2 (sbUnpackPairTotal 46 ecU2 ecU1 ecExtra ecScr)
      (sbSeq2 (sbEqSingleton 46 ecU1 true)
        (sbSeq1 (sbClear 46 ecU1)
          (sbSeq2 (sbUnpackPairTotal 46 ecExtra ecW ecU1 ecScr)
            (sbSeq2 (sbUnpackPairTotal 46 ecU1 ecPosC ecPosT ecScr)
              (sbSeq2 (sbCheckPolyLen true 46 lvl.cw lvl.kw ecQ ecW ecU1 ecU2 ecU3 ecU4 ecScr ecScr2)
                callAndAdv fail0)
              fail0)
            fail0))
        fail0)
      fail0
  sbSeq2 (sbEqSingleton 46 ecU2 false)
    (sbSeq1 (sbClear 46 ecU2) (ecAdvanceStateSB false))
    parseAndCall

private lemma ecPosBranch_spec (lvl : OUPTowerLevel) (subFn : Word → Option Word)
    (pSub : BinaryMachine.Program) (cSub kSub Cc Dc Csub Dsub : Nat)
    (hSubBd : EvalSubResBounded subFn)
    (hChk : ∀ (st : SBState 46),
      st ecU1 = [] → st ecU2 = [] → st ecU3 = [] → st ecU4 = [] →
      st ecScr = [] → st ecScr2 = [] →
      SB (sbCheckPolyLen true 46 lvl.cw lvl.kw ecQ ecW ecU1 ecU2 ecU3 ecU4 ecScr ecScr2) st
        (if decide ((st ecW).length ≤ lvl.cw * ((st ecQ).length + 1) ^ lvl.kw) then 0 else 1)
        st (Cc * ((st ecQ).length + (st ecW).length + 2) ^ Dc))
    (hSub : ∀ (st : SBState 46), (∀ r : Fin 46, r.val < 12 → st r = []) →
      st ecSubOut = [] → st ecSubIdx = [] → st ecSubTmp = [] →
      st ecSubCall = [] → st ecScr = [] →
      match subFn (st ecSubArg) with
      | none => SB (sbCallWordFn 34 pSub cSub kSub ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 1 st (Csub * ((st ecSubArg).length + 2) ^ Dsub)
      | some w => SB (sbCallWordFn 34 pSub cSub kSub ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 0 (sbUpd st ecSubOut w) (Csub * ((st ecSubArg).length + 2) ^ Dsub))
    (mcap argL : Nat) (pkt sLvl sRest : Word) (expB : Bool) (ansRev seenQB : Word)
    (rem : Nat) (tlCert tlTree posSlot dLvl midDRest dRest negT qTree q : Word)
    (hsL : seenQB.length ≤ mcap) (hqL : q.length ≤ mcap) (hsRL : sRest.length ≤ mcap)
    (htcL : tlCert.length ≤ mcap) (httL : tlTree.length ≤ mcap)
    (hmdL : midDRest.length ≤ dRest.length + negT.length)
    (hqtP : 2 * negT.length + posSlot.length + 1 = qTree.length)
    (hdL : (pairPacket dLvl dRest).length + 2 * qTree.length + tlTree.length + 1 ≤ argL)
    (haM : argL ≤ mcap) (h1m : 1 ≤ mcap) :
    let st0 := ecPosPreState pkt sLvl sRest expB ansRev seenQB rem tlCert tlTree posSlot dLvl midDRest q
    let mChk := Cc * 4 ^ Dc * (mcap + 2) ^ Dc
    let mSub := Csub * 16 ^ Dsub * (mcap + 2) ^ Dsub
    ∃ (qb : Fin 2), ∃ sf bd,
      (if posSlot == [false] then
         qb = 1 ∧
         sf = ecState pkt sLvl sRest expB (false :: ansRev)
           (pairPacket (pairPacket q [false]) seenQB) rem tlCert tlTree dLvl midDRest ∧
         (pairPacket dLvl midDRest).length + tlTree.length ≤ argL
       else
         match unpackPairProof posSlot with
         | some (tag, posPay) =>
             if tag == [true] then
               match unpackPairProof posPay with
               | some (posW, posCT) =>
                   match unpackPairProof posCT with
                   | some (posC, posT) =>
                       if posW.length ≤ lvl.cw * (q.length + 1) ^ lvl.kw then
                         match subFn (pairPacket (pairPacket sRest midDRest)
                             (pairPacket (pairPacket q posW) (pairPacket [true] (pairPacket posC posT)))) with
                         | none => qb = 0 ∧ sf ecFail = [true]
                         | some finDRest =>
                             qb = 1 ∧
                             sf = ecState pkt sLvl sRest expB (false :: ansRev)
                               (pairPacket (pairPacket q [false]) seenQB)
                               rem tlCert tlTree (pairPacket posW dLvl) finDRest ∧
                             (pairPacket (pairPacket posW dLvl) finDRest).length + tlTree.length ≤ argL
                       else qb = 0 ∧ sf ecFail = [true]
                   | none => qb = 0 ∧ sf ecFail = [true]
               | none => qb = 0 ∧ sf ecFail = [true]
             else qb = 0 ∧ sf ecFail = [true]
         | none => qb = 0 ∧ sf ecFail = [true]) ∧
      bd ≤ mChk + mSub + 2000 * mcap ∧
      SB (ecPosBranchSB lvl pSub cSub kSub) st0 qb sf bd := by
  intro st0 mChk mSub
  have hdl_len : (pairPacket dLvl dRest).length + 2 * qTree.length ≤ mcap := by omega
  have hdl_unfold : 2 * dLvl.length + dRest.length + 1 + 2 * qTree.length ≤ mcap := by
    rw [pairPacket_length] at hdl_len; exact hdl_len
  have hqT_le : qTree.length ≤ mcap := by omega
  have hdLvlL : dLvl.length ≤ mcap := by omega
  have hdRestL : dRest.length ≤ mcap := by omega
  have hntL : negT.length ≤ mcap := by omega
  have hpsL : posSlot.length ≤ mcap := by omega
  have hmd_cap : midDRest.length ≤ mcap := by omega
  have hU2 : st0 ecU2 = posSlot := by simp [st0, ecPosPreState, Fin.ext_iff]
  have esF := sb_eqSingleton (k := 46) ecU2 false st0; rw [hU2] at esF
  by_cases hF : posSlot = [false]
  · subst hF; simp only [beq_self_eq_true, ↓reduceIte] at esF ⊢
    have ec2 := sb_clear ecU2 st0; rw [hU2] at ec2
    let s1 := sbUpd st0 ecU2 []
    have hs1 : s1 = ecAdvPreState pkt sLvl sRest expB ansRev seenQB rem tlCert tlTree dLvl midDRest q := by
      funext r
      by_cases a1 : r = ecU2
      · subst a1; simp [s1, ecAdvPreState, Fin.ext_iff]
      · simp [s1, st0, ecPosPreState, ecAdvPreState, a1]
    obtain ⟨bda, hbda, eadv⟩ := ecAdvanceState_spec false mcap pkt sLvl sRest expB
      ansRev seenQB rem tlCert tlTree dLvl midDRest q hqL hsL htcL httL h1m
    rw [← hs1] at eadv
    have hpk_le : (pairPacket dLvl midDRest).length + tlTree.length ≤ argL := by
      simp only [pairPacket_length] at hdL ⊢; omega
    refine ⟨1, _, _, ?_, ?_, sb_seq2_0 esF (sb_seq1 ec2 eadv)⟩
    · exact ⟨rfl, rfl, hpk_le⟩
    · rw [List.length_singleton]; linarith
  · have hFf := beq_false_of_ne hF
    simp only [hFf, Bool.false_eq_true, ↓reduceIte] at esF ⊢
    obtain ⟨s1, e1, h1s, h1n⟩ := sb_unpackPairTotal (k := 46) (pkt := ecU2) (rU := ecU1)
      (rV := ecExtra) (rScr := ecScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      st0 (by simp [st0, ecPosPreState, Fin.ext_iff]) (by simp [st0, ecPosPreState, Fin.ext_iff])
      (by simp [st0, ecPosPreState, Fin.ext_iff])
    rw [hU2] at e1 h1s h1n
    cases hu1 : unpackPairProof posSlot with
    | none =>
        rw [hu1] at e1; rw [h1n hu1] at e1
        let s1' := sbUpd st0 ecU2 []
        have epf := sb_push ecFail true s1'
        rw [show s1' ecFail = [] by simp [s1', st0, ecPosPreState, Fin.ext_iff]] at epf
        refine ⟨0, sbUpd s1' ecFail [true], _, ?_, ?_,
          sb_seq2_1 esF (sb_seq2_1 e1 (sb_seq1 epf (sb_ret (0 : Fin 2) _)))⟩
        · exact ⟨rfl, by simp [sbUpd]⟩
        · linarith
    | some pr1 =>
        rcases pr1 with ⟨tag, posPay⟩
        have heq1 := unpackPairProof_eq_pair' hu1
        have hppL : posPay.length ≤ mcap := by rw [heq1, pairPacket_length] at hpsL; omega
        rw [hu1] at e1; rw [h1s tag posPay hu1] at e1
        let s1' := sbUpd (sbUpd (sbUpd st0 ecU2 []) ecU1 tag) ecExtra posPay
        have hs1'_U1 : s1' ecU1 = tag := by simp [s1', sbUpd, Fin.ext_iff]
        have esT := sb_eqSingleton (k := 46) ecU1 true s1'; rw [hs1'_U1] at esT
        by_cases hTag : tag = [true]
        · subst hTag; simp only [beq_self_eq_true, ↓reduceIte] at esT ⊢
          have ecU1c := sb_clear ecU1 s1'; rw [hs1'_U1] at ecU1c
          let s1c := sbUpd s1' ecU1 []
          obtain ⟨s2, e2, h2s, h2n⟩ := sb_unpackPairTotal (k := 46) (pkt := ecExtra) (rU := ecW)
            (rV := ecU1) (rScr := ecScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            s1c (by simp [s1c, s1', st0, ecPosPreState, Fin.ext_iff])
            (by simp [s1c])
            (by simp [s1c, s1', st0, ecPosPreState, Fin.ext_iff])
          rw [show s1c ecExtra = posPay by simp [s1c, s1']] at e2 h2s h2n
          cases hu2 : unpackPairProof posPay with
          | none =>
              rw [hu2] at e2; rw [h2n hu2] at e2
              let s2' := sbUpd s1c ecExtra []
              have epf := sb_push ecFail true s2'
              rw [show s2' ecFail = [] by simp [s2', s1c, s1', st0, ecPosPreState, Fin.ext_iff]] at epf
              refine ⟨0, sbUpd s2' ecFail [true], _, ?_, ?_,
                sb_seq2_1 esF (sb_seq2_0 e1 (sb_seq2_0 esT (sb_seq1 ecU1c
                  (sb_seq2_1 e2 (sb_seq1 epf (sb_ret (0 : Fin 2) _))))))⟩
              · exact ⟨rfl, by simp [sbUpd]⟩
              · rw [List.length_singleton]; linarith
          | some pr2 =>
              rcases pr2 with ⟨posW, posCT⟩
              have heq2 := unpackPairProof_eq_pair' hu2
              have hpwL : posW.length ≤ mcap := by rw [heq2, pairPacket_length] at hppL; omega
              have hpctL : posCT.length ≤ mcap := by rw [heq2, pairPacket_length] at hppL; omega
              rw [hu2] at e2; rw [h2s posW posCT hu2] at e2
              let s2' := sbUpd (sbUpd (sbUpd s1c ecExtra []) ecW posW) ecU1 posCT
              obtain ⟨s3, e3, h3s, h3n⟩ := sb_unpackPairTotal (k := 46) (pkt := ecU1) (rU := ecPosC)
                (rV := ecPosT) (rScr := ecScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                s2' (by simp [s2', s1c, s1', st0, ecPosPreState, Fin.ext_iff])
                (by simp [s2', s1c, s1', st0, ecPosPreState, Fin.ext_iff])
                (by simp [s2', s1c, s1', st0, ecPosPreState, Fin.ext_iff])
              rw [show s2' ecU1 = posCT by simp [s2']] at e3 h3s h3n
              cases hu3 : unpackPairProof posCT with
              | none =>
                  rw [hu3] at e3; rw [h3n hu3] at e3
                  simp only [hu3]
                  let s3' := sbUpd s2' ecU1 []
                  have epf := sb_push ecFail true s3'
                  rw [show s3' ecFail = [] by simp [s3', s2', s1c, s1', st0, ecPosPreState, Fin.ext_iff]] at epf
                  refine ⟨0, sbUpd s3' ecFail [true], _, ?_, ?_,
                    sb_seq2_1 esF (sb_seq2_0 e1 (sb_seq2_0 esT (sb_seq1 ecU1c
                      (sb_seq2_0 e2 (sb_seq2_1 e3 (sb_seq1 epf (sb_ret (0 : Fin 2) _)))))))⟩
                  · exact ⟨rfl, by simp [sbUpd]⟩
                  · rw [List.length_singleton]; linarith
              | some pr3 =>
                  rcases pr3 with ⟨posC, posT⟩
                  simp only [hu3]
                  have heq3 := unpackPairProof_eq_pair' hu3
                  have hpcL : posC.length ≤ mcap := by rw [heq3, pairPacket_length] at hpctL; omega
                  have hptL : posT.length ≤ mcap := by rw [heq3, pairPacket_length] at hpctL; omega
                  rw [hu3] at e3; rw [h3s posC posT hu3] at e3
                  let s3' := sbUpd (sbUpd (sbUpd s2' ecU1 []) ecPosC posC) ecPosT posT
                  have hs3_eq : s3' = fun r : Fin 46 =>
                      if r = ecW then posW else if r = ecPosC then posC else if r = ecPosT then posT
                      else if r = ecPkt then pkt else if r = ecAnsRev then ansRev else if r = ecQ then q
                      else if r = ecRem then List.replicate rem true else if r = ecSLvl then sLvl
                      else if r = ecSRest then sRest else if r = ecExp then [expB]
                      else if r = ecSeen then seenQB else if r = ecCertTl then tlCert
                      else if r = ecTreeTl then tlTree else if r = ecDLvl then dLvl
                      else if r = ecDRest then midDRest else [] := by
                    funext r
                    by_cases c1 : r = ecPosT; · subst c1; simp [s3', Fin.ext_iff]
                    by_cases c2 : r = ecPosC; · subst c2; simp [s3', Fin.ext_iff]
                    by_cases c3 : r = ecU1; · subst c3; simp [s3', Fin.ext_iff]
                    by_cases c4 : r = ecW; · subst c4; simp [s3', s2', sbUpd, Fin.ext_iff]
                    by_cases c5 : r = ecExtra; · subst c5; simp [s3', s2', s1c, sbUpd, Fin.ext_iff]
                    by_cases c6 : r = ecU2; · subst c6; simp [s3', s2', s1c, s1', sbUpd, Fin.ext_iff]
                    have hrest : s3' r = st0 r := by
                      simp [s3', s2', s1c, s1', sbUpd_ne _ c1, sbUpd_ne _ c2, sbUpd_ne _ c3,
                        sbUpd_ne _ c4, sbUpd_ne _ c5, sbUpd_ne _ c6]
                    rw [hrest]; simp [st0, ecPosPreState, c1, c2, c4, c6]
                  have echk := hChk s3'
                    (by rw [hs3_eq]; simp [Fin.ext_iff]) (by rw [hs3_eq]; simp [Fin.ext_iff])
                    (by rw [hs3_eq]; simp [Fin.ext_iff]) (by rw [hs3_eq]; simp [Fin.ext_iff])
                    (by rw [hs3_eq]; simp [Fin.ext_iff]) (by rw [hs3_eq]; simp [Fin.ext_iff])
                  have hs3_Q : s3' ecQ = q := by rw [hs3_eq]; simp [Fin.ext_iff]
                  have hs3_W : s3' ecW = posW := by rw [hs3_eq]; simp
                  rw [hs3_Q, hs3_W] at echk
                  have hchk_bd : Cc * (q.length + posW.length + 2) ^ Dc ≤ mChk := by
                    have hb : q.length + posW.length + 2 ≤ 4 * (mcap + 2) := by omega
                    have hm := Nat.mul_le_mul_left Cc (Nat.pow_le_pow_left hb Dc)
                    rw [Nat.mul_pow] at hm; simpa [mChk, Nat.mul_assoc] using hm
                  by_cases hwl : posW.length ≤ lvl.cw * (q.length + 1) ^ lvl.kw
                  · simp only [hwl, decide_true, ↓reduceIte] at echk ⊢
                    obtain ⟨bdp, hbdp, epk⟩ := ecPackSubTrueArg_spec mcap s3' q posW posC posT sRest midDRest
                      hs3_Q hs3_W (by rw [hs3_eq]; simp [Fin.ext_iff])
                      (by rw [hs3_eq]; simp [Fin.ext_iff]) (by rw [hs3_eq]; simp [Fin.ext_iff])
                      (by rw [hs3_eq]; simp [Fin.ext_iff]) (by rw [hs3_eq]; simp [Fin.ext_iff])
                      (by rw [hs3_eq]; simp [Fin.ext_iff]) (by rw [hs3_eq]; simp [Fin.ext_iff])
                      (by rw [hs3_eq]; simp [Fin.ext_iff]) (by rw [hs3_eq]; simp [Fin.ext_iff])
                      (by rw [hs3_eq]; simp [Fin.ext_iff]) hqL hpwL hpcL hptL hsRL hmd_cap h1m
                    let subArg := pairPacket (pairPacket sRest midDRest)
                      (pairPacket (pairPacket q posW) (pairPacket [true] (pairPacket posC posT)))
                    let s4 := sbUpd (sbUpd (sbUpd (sbUpd s3' ecPosC []) ecPosT []) ecDRest []) ecSubArg subArg
                    change SB ecPackSubTrueArgSB s3' 0 s4 bdp at epk
                    have hs4_low : ∀ r : Fin 46, r.val < 12 → s4 r = [] := fun r hr => by
                      dsimp only [s4]
                      rw [sbUpd_ne _ (fun h => by subst h; revert hr; decide),
                          sbUpd_ne _ (fun h => by subst h; revert hr; decide),
                          sbUpd_ne _ (fun h => by subst h; revert hr; decide),
                          sbUpd_ne _ (fun h => by subst h; revert hr; decide), hs3_eq]
                      simp [Fin.ext_iff, show r.val ≠ 43 by omega, show r.val ≠ 44 by omega,
                        show r.val ≠ 30 by omega, show r.val ≠ 42 by omega, show r.val ≠ 12 by omega,
                        show r.val ≠ 13 by omega, show r.val ≠ 14 by omega, show r.val ≠ 22 by omega,
                        show r.val ≠ 23 by omega, show r.val ≠ 24 by omega, show r.val ≠ 25 by omega,
                        show r.val ≠ 26 by omega, show r.val ≠ 33 by omega, show r.val ≠ 35 by omega,
                        show r.val ≠ 29 by omega]
                    have hs4_clean : ∀ r : Fin 46, r ≠ ecSubArg → r ≠ ecPosC → r ≠ ecPosT → r ≠ ecDRest →
                        s4 r = s3' r := fun r a1 a2 a3 a4 => by
                      simp [s4, sbUpd_ne _ a1, sbUpd_ne _ a2, sbUpd_ne _ a3, sbUpd_ne _ a4]
                    have esub := hSub s4 hs4_low
                      (by rw [hs4_clean _ (by decide) (by decide) (by decide) (by decide), hs3_eq]; simp [Fin.ext_iff])
                      (by rw [hs4_clean _ (by decide) (by decide) (by decide) (by decide), hs3_eq]; simp [Fin.ext_iff])
                      (by rw [hs4_clean _ (by decide) (by decide) (by decide) (by decide), hs3_eq]; simp [Fin.ext_iff])
                      (by rw [hs4_clean _ (by decide) (by decide) (by decide) (by decide), hs3_eq]; simp [Fin.ext_iff])
                      (by rw [hs4_clean _ (by decide) (by decide) (by decide) (by decide), hs3_eq]; simp [Fin.ext_iff])
                    have hs4_arg : s4 ecSubArg = subArg := by simp [s4]
                    rw [hs4_arg] at esub
                    have hsub_len : subArg.length + 2 ≤ 16 * (mcap + 2) := by
                      dsimp only [subArg]; simp only [pairPacket_length, List.length_singleton]; omega
                    have hsub_bd : Csub * (subArg.length + 2) ^ Dsub ≤ mSub := by
                      have hm := Nat.mul_le_mul_left Csub (Nat.pow_le_pow_left hsub_len Dsub)
                      rw [Nat.mul_pow] at hm; simpa [mSub, Nat.mul_assoc] using hm
                    have ecSA := sb_clear ecSubArg s4; rw [hs4_arg] at ecSA
                    cases hsf_eval : subFn subArg with
                    | none =>
                        rw [hsf_eval] at esub
                        let s4' := sbUpd s4 ecSubArg []
                        have epf := sb_push ecFail true s4'
                        rw [show s4' ecFail = [] by
                          dsimp only [s4']
                          rw [sbUpd_ne _ (by decide), hs4_clean _ (by decide) (by decide) (by decide) (by decide),
                            hs3_eq]; simp [Fin.ext_iff]] at epf
                        refine ⟨0, sbUpd s4' ecFail [true], _, ?_, ?_,
                          sb_seq2_1 esF (sb_seq2_0 e1 (sb_seq2_0 esT (sb_seq1 ecU1c (sb_seq2_0 e2
                            (sb_seq2_0 e3 (sb_seq2_0 echk (sb_seq1 epk (sb_seq2_1 esub
                              (sb_seq1 ecSA (sb_seq1 epf (sb_ret (0 : Fin 2) _)))))))))))⟩
                        · exact ⟨rfl, by simp [sbUpd]⟩
                        · rw [List.length_singleton]; have : subArg.length ≤ 16 * mcap + 20 := by
                            dsimp only [subArg]; simp only [pairPacket_length, List.length_singleton]; omega
                          linarith
                    | some finDRest =>
                        rw [hsf_eval] at esub
                        have hres_bd : finDRest.length ≤ midDRest.length + posT.length :=
                          hSubBd sRest midDRest (pairPacket q posW) [true] posC posT finDRest hsf_eval
                        have hfinL : finDRest.length ≤ mcap := by
                          have : 2 * negT.length + (2 * 1 + (2 * posW.length + (2 * posC.length + posT.length + 1) +
                            1) + 1) + 1 = qTree.length := by
                            rw [← hqtP, heq1, pairPacket_length, List.length_singleton, heq2, pairPacket_length, heq3,
                              pairPacket_length]
                          omega
                        let s5 := sbUpd s4 ecSubOut finDRest
                        have ecSA5 := sb_clear ecSubArg s5
                        rw [show s5 ecSubArg = subArg by dsimp only [s5]; rw [sbUpd_ne _ (by decide), hs4_arg]] at ecSA5
                        let s6 := sbUpd s5 ecSubArg []
                        have em1 := sb_moveWord (k := 46) (src := ecSubOut) (dst := ecDRest) (scr := ecScr)
                          (by decide) (by decide) (by decide) s6
                          (by simp [s6, s5, s4, sbUpd, Fin.ext_iff])
                          (by dsimp only [s6, s5]
                              rw [sbUpd_ne _ (by decide), sbUpd_ne _ (by decide),
                                hs4_clean _ (by decide) (by decide) (by decide) (by decide), hs3_eq]
                              simp [Fin.ext_iff])
                        rw [show s6 ecSubOut = finDRest by simp [s6, s5, sbUpd, Fin.ext_iff]] at em1
                        let s7 := sbUpd (sbUpd s6 ecSubOut []) ecDRest finDRest
                        have epDL := sb_packPair (k := 46) (u := ecW) (r_v := ecDLvl) (out := ecU1) (scr := ecScr)
                          (by decide) (by decide) (by decide) (by decide) (by decide) s7
                          (by simp [s7, s6, s5, s4, hs3_eq, Fin.ext_iff])
                        rw [show s7 ecW = posW by simp [s7, s6, s5, s4, hs3_eq, Fin.ext_iff],
                            show s7 ecDLvl = dLvl by simp [s7, s6, s5, s4, hs3_eq, Fin.ext_iff],
                            show s7 ecU1 = [] by simp [s7, s6, s5, s4, hs3_eq, Fin.ext_iff], List.append_nil] at epDL
                        let s8 := sbUpd s7 ecU1 (pairProof posW dLvl)
                        have ecW8 := sb_clear ecW s8
                        rw [show s8 ecW = posW by simp [s8, s7, s6, s5, s4, hs3_eq, Fin.ext_iff]] at ecW8
                        let s9 := sbUpd s8 ecW []
                        have ecDL9 := sb_clear ecDLvl s9
                        rw [show s9 ecDLvl = dLvl by simp [s9, s8, s7, s6, s5, s4, hs3_eq, Fin.ext_iff]] at ecDL9
                        let s10 := sbUpd s9 ecDLvl []
                        have em2 := sb_moveWord (k := 46) (src := ecU1) (dst := ecDLvl) (scr := ecScr)
                          (by decide) (by decide) (by decide) s10
                          (by simp [s10])
                          (by simp [s10, s9, s8, s7, s6, s5, s4, hs3_eq, Fin.ext_iff])
                        rw [show s10 ecU1 = pairPacket posW dLvl by simp [s10, s9, s8, Fin.ext_iff]] at em2
                        let s11 := sbUpd (sbUpd s10 ecU1 []) ecDLvl (pairPacket posW dLvl)
                        have hs11 : s11 = ecAdvPreState pkt sLvl sRest expB ansRev seenQB
                            rem tlCert tlTree (pairPacket posW dLvl) finDRest q := by
                          funext r
                          by_cases a1 : r = ecDLvl; · subst a1; simp [s11, ecAdvPreState, Fin.ext_iff]
                          by_cases a2 : r = ecU1; · subst a2; simp [s11, ecAdvPreState, Fin.ext_iff]
                          by_cases a3 : r = ecW; · subst a3; simp [s11, s10, s9, ecAdvPreState, Fin.ext_iff]
                          by_cases a4 : r = ecDRest; · subst a4; simp [s11, s10, s9, s8, s7, ecAdvPreState, Fin.ext_iff]
                          by_cases a5 : r = ecSubOut
                          · subst a5
                            simp [s11, s10, s9, s8, s7, ecAdvPreState, Fin.ext_iff]
                          by_cases a6 : r = ecSubArg
                          · subst a6; simp [s11, s10, s9, s8, s7, s6, ecAdvPreState, Fin.ext_iff]
                          by_cases a7 : r = ecPosT
                          · subst a7; simp [s11, s10, s9, s8, s7, s6, s5, s4, ecAdvPreState, Fin.ext_iff]
                          by_cases a8 : r = ecPosC
                          · subst a8; simp [s11, s10, s9, s8, s7, s6, s5, s4, ecAdvPreState, Fin.ext_iff]
                          have hrest : s11 r = s3' r := by
                            simp [s11, s10, s9, s8, s7, s6, s5, s4, sbUpd_ne _ a1, sbUpd_ne _ a2, sbUpd_ne _ a3,
                              sbUpd_ne _ a4, sbUpd_ne _ a5, sbUpd_ne _ a6, sbUpd_ne _ a7, sbUpd_ne _ a8]
                          rw [hrest, hs3_eq]; simp [ecAdvPreState, a1, a3, a4, a7, a8]
                        have hnext_pk : (pairPacket (pairPacket posW dLvl) finDRest).length + tlTree.length ≤ argL := by
                          have hq_exp : 2 * negT.length + (2 * 1 + (2 * posW.length +
                              (2 * posC.length + posT.length + 1) + 1) + 1) + 1 = qTree.length := by
                            rw [← hqtP, heq1, pairPacket_length, List.length_singleton,
                              heq2, pairPacket_length, heq3, pairPacket_length]
                          simp only [pairPacket_length] at hdL ⊢; omega
                        obtain ⟨bda, hbda, eadv⟩ := ecAdvanceState_spec false mcap pkt sLvl sRest expB
                          ansRev seenQB rem tlCert tlTree (pairPacket posW dLvl) finDRest q hqL hsL htcL httL h1m
                        rw [← hs11] at eadv
                        rw [show (pairPacket posW dLvl).length = 2 * posW.length + dLvl.length + 1 from
                          pairPacket_length _ _] at em2
                        refine ⟨1, _, _, ?_, ?_,
                          sb_seq2_1 esF (sb_seq2_0 e1 (sb_seq2_0 esT (sb_seq1 ecU1c (sb_seq2_0 e2
                            (sb_seq2_0 e3 (sb_seq2_0 echk (sb_seq1 epk (sb_seq2_0 esub (sb_seq1 ecSA5
                              (sb_seq1 em1 (sb_seq1 epDL (sb_seq1 ecW8 (sb_seq1 ecDL9
                                (sb_seq1 em2 eadv))))))))))))))⟩
                        · exact ⟨rfl, rfl, hnext_pk⟩
                        · have hsubL : subArg.length ≤ 16 * mcap + 20 := by
                            dsimp only [subArg]; simp only [pairPacket_length, List.length_singleton]; omega
                          rw [List.length_singleton]; linarith
                  · simp only [hwl, decide_false, Bool.false_eq_true, ↓reduceIte] at echk ⊢
                    have epf := sb_push ecFail true s3'
                    rw [show s3' ecFail = [] by rw [hs3_eq]; simp [Fin.ext_iff]] at epf
                    refine ⟨0, sbUpd s3' ecFail [true], _, ?_, ?_,
                      sb_seq2_1 esF (sb_seq2_0 e1 (sb_seq2_0 esT (sb_seq1 ecU1c (sb_seq2_0 e2
                        (sb_seq2_0 e3 (sb_seq2_1 echk (sb_seq1 epf (sb_ret (0 : Fin 2) _))))))))⟩
                    · exact ⟨rfl, by simp [sbUpd]⟩
                    · rw [List.length_singleton]; linarith
        · have hTf := beq_false_of_ne hTag
          simp only [hTf, Bool.false_eq_true, ↓reduceIte] at esT ⊢
          have epf := sb_push ecFail true s1'
          rw [show s1' ecFail = [] by simp [s1', st0, ecPosPreState, Fin.ext_iff]] at epf
          refine ⟨0, sbUpd s1' ecFail [true], _, ?_, ?_,
            sb_seq2_1 esF (sb_seq2_0 e1 (sb_seq2_1 esT (sb_seq1 epf (sb_ret (0 : Fin 2) _))))⟩
          · exact ⟨rfl, by simp [sbUpd]⟩
          · linarith

private def ecPackEvnArgSB : StackBlock 46 1 :=
  sbSeq1 (sbPackPair 46 ecSRest ecDRest ecU1 ecScr)
    (sbSeq1 (sbPackPair 46 ecQ ecSLvl ecU3 ecScr)
      (sbSeq1 (sbPackPair 46 ecPay ecPosT ecU4 ecScr)
        (sbSeq1 (sbClear 46 ecDRest)
          (sbSeq1 (sbClear 46 ecPay)
            (sbSeq1 (sbClear 46 ecPosT)
              (sbSeq1 (sbPackPair 46 ecU3 ecU4 ecW ecScr)
                (sbSeq1 (sbClear 46 ecU3)
                  (sbSeq1 (sbClear 46 ecU4)
                    (sbSeq1 (sbPackPair 46 ecU1 ecW ecSubArg ecScr)
                      (sbSeq1 (sbClear 46 ecU1) (sbClear 46 ecW)))))))))))

private lemma ecPackEvnArg_spec (mcap : Nat) (st : SBState 46)
    (q sLvl sRest dRest payC negT : Word)
    (hQ : st ecQ = q) (hL : st ecSLvl = sLvl) (hR : st ecSRest = sRest)
    (hD : st ecDRest = dRest) (hP : st ecPay = payC) (hN : st ecPosT = negT)
    (hU1 : st ecU1 = []) (hU3 : st ecU3 = []) (hU4 : st ecU4 = [])
    (hW : st ecW = []) (hSA : st ecSubArg = []) (hSc : st ecScr = [])
    (hqL : q.length ≤ mcap) (hlL : sLvl.length ≤ mcap) (hrL : sRest.length ≤ mcap)
    (hdL : dRest.length ≤ mcap) (hpL : payC.length ≤ mcap) (hnL : negT.length ≤ mcap)
    (_h1m : 1 ≤ mcap) :
    let evnArg := pairPacket (pairPacket sRest dRest)
      (pairPacket (pairPacket q sLvl) (pairPacket payC negT))
    let st' := sbUpd (sbUpd (sbUpd (sbUpd st ecDRest []) ecPay []) ecPosT []) ecSubArg evnArg
    ∃ bd, bd ≤ 400 * mcap + 400 ∧ SB ecPackEvnArgSB st 0 st' bd := by
  intro evnArg st'
  have ep1 := sb_packPair (k := 46) (u := ecSRest) (r_v := ecDRest) (out := ecU1) (scr := ecScr)
    (by decide) (by decide) (by decide) (by decide) (by decide) st hSc
  rw [hR, hD, hU1, List.append_nil] at ep1
  let s1 := sbUpd st ecU1 (pairProof sRest dRest)
  have ep2 := sb_packPair (k := 46) (u := ecQ) (r_v := ecSLvl) (out := ecU3) (scr := ecScr)
    (by decide) (by decide) (by decide) (by decide) (by decide) s1 (by simp [s1, hSc, Fin.ext_iff])
  rw [show s1 ecQ = q by simp [s1, hQ, Fin.ext_iff],
      show s1 ecSLvl = sLvl by simp [s1, hL, Fin.ext_iff],
      show s1 ecU3 = [] by simp [s1, hU3, Fin.ext_iff], List.append_nil] at ep2
  let s2 := sbUpd s1 ecU3 (pairProof q sLvl)
  have ep3 := sb_packPair (k := 46) (u := ecPay) (r_v := ecPosT) (out := ecU4) (scr := ecScr)
    (by decide) (by decide) (by decide) (by decide) (by decide) s2 (by simp [s2, s1, hSc, Fin.ext_iff])
  rw [show s2 ecPay = payC by simp [s2, s1, hP, Fin.ext_iff],
      show s2 ecPosT = negT by simp [s2, s1, hN, Fin.ext_iff],
      show s2 ecU4 = [] by simp [s2, s1, hU4, Fin.ext_iff], List.append_nil] at ep3
  let s3 := sbUpd s2 ecU4 (pairProof payC negT)
  have ec1 := sb_clear ecDRest s3
  rw [show s3 ecDRest = dRest by simp [s3, s2, s1, hD, Fin.ext_iff]] at ec1
  let s4 := sbUpd s3 ecDRest []
  have ec2 := sb_clear ecPay s4
  rw [show s4 ecPay = payC by simp [s4, s3, s2, s1, hP, Fin.ext_iff]] at ec2
  let s5 := sbUpd s4 ecPay []
  have ec3 := sb_clear ecPosT s5
  rw [show s5 ecPosT = negT by simp [s5, s4, s3, s2, s1, hN, Fin.ext_iff]] at ec3
  let s6 := sbUpd s5 ecPosT []
  have ep4 := sb_packPair (k := 46) (u := ecU3) (r_v := ecU4) (out := ecW) (scr := ecScr)
    (by decide) (by decide) (by decide) (by decide) (by decide) s6 (by simp [s6, s5, s4, s3, s2, s1, hSc, Fin.ext_iff])
  rw [show s6 ecU3 = pairProof q sLvl by simp [s6, s5, s4, s3, s2, Fin.ext_iff],
      show s6 ecU4 = pairProof payC negT by simp [s6, s5, s4, s3, Fin.ext_iff],
      show s6 ecW = [] by simp [s6, s5, s4, s3, s2, s1, hW, Fin.ext_iff], List.append_nil] at ep4
  let s7 := sbUpd s6 ecW (pairProof (pairProof q sLvl) (pairProof payC negT))
  have ec4 := sb_clear ecU3 s7
  rw [show s7 ecU3 = pairProof q sLvl by simp [s7, s6, s5, s4, s3, s2, Fin.ext_iff]] at ec4
  let s8 := sbUpd s7 ecU3 []
  have ec5 := sb_clear ecU4 s8
  rw [show s8 ecU4 = pairProof payC negT by simp [s8, s7, s6, s5, s4, s3, Fin.ext_iff]] at ec5
  let s9 := sbUpd s8 ecU4 []
  have ep5 := sb_packPair (k := 46) (u := ecU1) (r_v := ecW) (out := ecSubArg) (scr := ecScr)
    (by decide) (by decide) (by decide) (by decide) (by decide) s9
    (by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, hSc, Fin.ext_iff])
  rw [show s9 ecU1 = pairProof sRest dRest by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, Fin.ext_iff],
      show s9 ecW = pairProof (pairProof q sLvl) (pairProof payC negT) by simp [s9, s8, s7, Fin.ext_iff],
      show s9 ecSubArg = [] by simp [s9, s8, s7, s6, s5, s4, s3, s2, s1, hSA, Fin.ext_iff],
      List.append_nil] at ep5
  let s10 := sbUpd s9 ecSubArg evnArg
  have ec6 := sb_clear ecU1 s10
  rw [show s10 ecU1 = pairProof sRest dRest by simp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, Fin.ext_iff]] at ec6
  let s11 := sbUpd s10 ecU1 []
  have ec7 := sb_clear ecW s11
  rw [show s11 ecW = pairProof (pairProof q sLvl) (pairProof payC negT) by simp [s11, s10, s9, s8, s7,
    Fin.ext_iff]] at ec7
  let s12 := sbUpd s11 ecW []
  have hs12 : s12 = st' := by
    funext r
    by_cases a1 : r = ecW; · subst a1; simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, st', hW, Fin.ext_iff]
    by_cases a2 : r = ecU1; · subst a2; simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, st', hU1, Fin.ext_iff]
    by_cases a3 : r = ecSubArg; · subst a3; simp [s12, s11, s10, st', Fin.ext_iff]
    by_cases a4 : r = ecU4
    · subst a4; simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, st', hU4, Fin.ext_iff]
    by_cases a5 : r = ecU3
    · subst a5; simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, st', hU3, Fin.ext_iff]
    by_cases a6 : r = ecPosT; · subst a6; simp [s12, s11, s10, s9, s8, s7, s6, st', Fin.ext_iff]
    by_cases a7 : r = ecPay; · subst a7; simp [s12, s11, s10, s9, s8, s7, s6, s5, st', Fin.ext_iff]
    by_cases a8 : r = ecDRest; · subst a8; simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, st', Fin.ext_iff]
    simp [s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, st',
      sbUpd_ne _ a1, sbUpd_ne _ a2, sbUpd_ne _ a3, sbUpd_ne _ a4,
      sbUpd_ne _ a5, sbUpd_ne _ a6, sbUpd_ne _ a7, sbUpd_ne _ a8]
  rw [show (pairProof sRest dRest).length = 2 * sRest.length + dRest.length + 1 from
    pairProof_length _ _] at ep5 ec6
  rw [show (pairProof q sLvl).length = 2 * q.length + sLvl.length + 1 from pairProof_length _ _] at ep4 ec4
  rw [show (pairProof payC negT).length = 2 * payC.length + negT.length + 1 from pairProof_length _ _] at ep4 ec5
  rw [show (pairProof (pairProof q sLvl) (pairProof payC negT)).length =
    2 * (2 * q.length + sLvl.length + 1) + (2 * payC.length + negT.length + 1) + 1 by
    rw [pairProof_length, pairProof_length, pairProof_length]] at ep5 ec7
  have hsb := sb_seq1 ep1 (sb_seq1 ep2 (sb_seq1 ep3 (sb_seq1 ec1 (sb_seq1 ec2 (sb_seq1 ec3
    (sb_seq1 ep4 (sb_seq1 ec4 (sb_seq1 ec5 (sb_seq1 ep5 (sb_seq1 ec6 ec7))))))))))
  rw [show sbUpd s11 ecW [] = s12 from rfl, hs12] at hsb
  exact ⟨_, by omega, hsb⟩

private def ecFalseBranchSB (M : ClockedOracleMachine) (lvl : OUPTowerLevel)
    (pCs pEvn pSub : BinaryMachine.Program) (cCs kCs cEvn kEvn cSub kSub : Nat) : StackBlock 46 2 :=
  let fail0 : StackBlock 46 2 := sbSeq1 (.push ecFail true) (sbRet 0)
  let packAndEval : StackBlock 46 2 :=
    sbSeq1 ecPackEvnArgSB
      (sbSeq2 (sbCallWordFn 34 pEvn cEvn kEvn ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
        (sbSeq1 (sbClear 46 ecSubArg)
          (sbSeq1 (sbMoveWord 46 ecSubOut ecDRest ecScr) (ecPosBranchSB lvl pSub cSub kSub)))
        (sbSeq1 (sbClear 46 ecSubArg) fail0))
  sbSeq2 (ecBuildQCheckSeenSB M pCs cCs kCs false)
    (sbSeq2 (sbUnpackPairTotal 46 ecQT ecPosT ecU2 ecScr) packAndEval fail0)
    (sbRet 0)

private lemma ecFalseBranch_spec (M : ClockedOracleMachine) (lvl : OUPTowerLevel)
    (subFn : Word → Option Word)
    (pCs pEvn pSub : BinaryMachine.Program) (cCs kCs cEvn kEvn cSub kSub : Nat)
    (Cq Dq Ccs Dcs Cevn Devn Cc Dc Csub Dsub : Nat)
    (hSubBd : EvalSubResBounded subFn)
    (hBQ : ∀ (st : SBState 46) (ansFwd : Word),
      st ⟨13, by omega⟩ = ansFwd.reverse →
      (∀ r : Fin 46, r.val < 12 → st r = []) →
      st ⟨14, by omega⟩ = [] → st ⟨15, by omega⟩ = [] → st ⟨17, by omega⟩ = [] →
      st ⟨18, by omega⟩ = [] → st ⟨19, by omega⟩ = [] → st ⟨20, by omega⟩ = [] →
      st ⟨21, by omega⟩ = [] →
      SB (sbBuildQuery M 23) st 0
        (sbUpd st ⟨14, by omega⟩
          (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen (st ⟨12, by omega⟩))
            (st ⟨12, by omega⟩) ansFwd))
        (Cq * ((st ⟨12, by omega⟩).length + ansFwd.length + 2) ^ Dq))
    (hCs : ∀ (st : SBState 46), (∀ r : Fin 46, r.val < 12 → st r = []) →
      st ecSubOut = [] → st ecSubIdx = [] → st ecSubTmp = [] →
      st ecSubCall = [] → st ecScr = [] →
      match checkSeenQBFn (st ecSubArg) with
      | none => SB (sbCallWordFn 34 pCs cCs kCs ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 1 st (Ccs * ((st ecSubArg).length + 2) ^ Dcs)
      | some w => SB (sbCallWordFn 34 pCs cCs kCs ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 0 (sbUpd st ecSubOut w) (Ccs * ((st ecSubArg).length + 2) ^ Dcs))
    (hEvn : ∀ (st : SBState 46), (∀ r : Fin 46, r.val < 12 → st r = []) →
      st ecSubOut = [] → st ecSubIdx = [] → st ecSubTmp = [] →
      st ecSubCall = [] → st ecScr = [] →
      match evalNegFn lvl.cw lvl.kw subFn (st ecSubArg) with
      | none => SB (sbCallWordFn 34 pEvn cEvn kEvn ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 1 st (Cevn * ((st ecSubArg).length + 2) ^ Devn)
      | some w => SB (sbCallWordFn 34 pEvn cEvn kEvn ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 0 (sbUpd st ecSubOut w) (Cevn * ((st ecSubArg).length + 2) ^ Devn))
    (hChk : ∀ (st : SBState 46),
      st ecU1 = [] → st ecU2 = [] → st ecU3 = [] → st ecU4 = [] →
      st ecScr = [] → st ecScr2 = [] →
      SB (sbCheckPolyLen true 46 lvl.cw lvl.kw ecQ ecW ecU1 ecU2 ecU3 ecU4 ecScr ecScr2) st
        (if decide ((st ecW).length ≤ lvl.cw * ((st ecQ).length + 1) ^ lvl.kw) then 0 else 1)
        st (Cc * ((st ecQ).length + (st ecW).length + 2) ^ Dc))
    (hSub : ∀ (st : SBState 46), (∀ r : Fin 46, r.val < 12 → st r = []) →
      st ecSubOut = [] → st ecSubIdx = [] → st ecSubTmp = [] →
      st ecSubCall = [] → st ecScr = [] →
      match subFn (st ecSubArg) with
      | none => SB (sbCallWordFn 34 pSub cSub kSub ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 1 st (Csub * ((st ecSubArg).length + 2) ^ Dsub)
      | some w => SB (sbCallWordFn 34 pSub cSub kSub ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 0 (sbUpd st ecSubOut w) (Csub * ((st ecSubArg).length + 2) ^ Dsub))
    (mcap argL : Nat) (pkt sLvl sRest : Word) (expB : Bool) (ansRev seenQB : Word)
    (rem : Nat) (tlCert qTree tlTree payC dLvl dRest : Word)
    (hpL : pkt.length ≤ mcap) (haL : ansRev.length ≤ mcap) (hsL : seenQB.length ≤ mcap)
    (hmqL : M.maxQueryLen pkt ≤ mcap) (hsLL : sLvl.length ≤ mcap) (hsRL : sRest.length ≤ mcap)
    (hpayL : payC.length ≤ mcap) (htcL : tlCert.length ≤ mcap) (httL : tlTree.length ≤ mcap)
    (hdL : (pairPacket dLvl dRest).length + 2 * qTree.length + tlTree.length + 1 ≤ argL)
    (haM : argL ≤ mcap) (h1m : 1 ≤ mcap) :
    let q := bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen pkt) pkt ansRev.reverse
    let st0 := ecBranchPreState pkt sLvl sRest expB ansRev seenQB rem tlCert qTree tlTree payC dLvl dRest
    let mBqCs := Cq * 2 ^ Dq * (mcap + 2) ^ Dq + Ccs * 8 ^ Dcs * (mcap + 2) ^ Dcs + 300 * mcap
    let mEvn := Cevn * 16 ^ Devn * (mcap + 2) ^ Devn
    let mChk := Cc * 4 ^ Dc * (mcap + 2) ^ Dc
    let mSub := Csub * 16 ^ Dsub * (mcap + 2) ^ Dsub
    ∃ (qb : Fin 2), ∃ sf bd,
      (if checkSeenQB q false seenQB then
         match unpackPairProof qTree with
         | none => qb = 0 ∧ sf ecFail = [true]
         | some (negT, posSlot) =>
             match evalNegWordLoop lvl.cw lvl.kw subFn sRest q dRest sLvl payC negT with
             | none => qb = 0 ∧ sf ecFail = [true]
             | some midDRest =>
                 if posSlot == [false] then
                   qb = 1 ∧
                   sf = ecState pkt sLvl sRest expB (false :: ansRev)
                     (pairPacket (pairPacket q [false]) seenQB) rem tlCert tlTree dLvl midDRest ∧
                   (pairPacket dLvl midDRest).length + tlTree.length ≤ argL
                 else
                   match unpackPairProof posSlot with
                   | some (tag, posPay) =>
                       if tag == [true] then
                         match unpackPairProof posPay with
                         | some (posW, posCT) =>
                             match unpackPairProof posCT with
                             | some (posC, posT) =>
                                 if posW.length ≤ lvl.cw * (q.length + 1) ^ lvl.kw then
                                   match subFn (pairPacket (pairPacket sRest midDRest)
                                       (pairPacket (pairPacket q posW)
                                         (pairPacket [true] (pairPacket posC posT)))) with
                                   | none => qb = 0 ∧ sf ecFail = [true]
                                   | some finDRest =>
                                       qb = 1 ∧
                                       sf = ecState pkt sLvl sRest expB (false :: ansRev)
                                         (pairPacket (pairPacket q [false]) seenQB)
                                         rem tlCert tlTree (pairPacket posW dLvl) finDRest ∧
                                       (pairPacket (pairPacket posW dLvl) finDRest).length + tlTree.length ≤ argL
                                 else qb = 0 ∧ sf ecFail = [true]
                             | none => qb = 0 ∧ sf ecFail = [true]
                         | none => qb = 0 ∧ sf ecFail = [true]
                       else qb = 0 ∧ sf ecFail = [true]
                   | none => qb = 0 ∧ sf ecFail = [true]
       else qb = 0 ∧ sf ecFail = [true]) ∧
      bd ≤ mBqCs + mEvn + mChk + mSub + 3000 * mcap ∧
      SB (ecFalseBranchSB M lvl pCs pEvn pSub cCs kCs cEvn kEvn cSub kSub) st0 qb sf bd := by
  intro q st0 mBqCs mEvn mChk mSub
  have hdl_len : (pairPacket dLvl dRest).length + 2 * qTree.length ≤ mcap := by omega
  have hdl_unfold : 2 * dLvl.length + dRest.length + 1 + 2 * qTree.length ≤ mcap := by
    rw [pairPacket_length] at hdl_len; exact hdl_len
  have hqtL : qTree.length ≤ mcap := by omega
  have hdRL : dRest.length ≤ mcap := by omega
  have hst0_low : ∀ r : Fin 46, r.val < 12 → st0 r = [] := fun r hr => by
    simp [st0, ecBranchPreState, Fin.ext_iff, show r.val ≠ 12 by omega, show r.val ≠ 13 by omega,
      show r.val ≠ 22 by omega, show r.val ≠ 23 by omega, show r.val ≠ 24 by omega,
      show r.val ≠ 25 by omega, show r.val ≠ 26 by omega, show r.val ≠ 33 by omega,
      show r.val ≠ 34 by omega, show r.val ≠ 35 by omega, show r.val ≠ 37 by omega,
      show r.val ≠ 29 by omega, show r.val ≠ 30 by omega]
  have hst0_14 : ∀ r : Fin 46, 14 ≤ r.val → r.val ≤ 21 → st0 r = [] := fun r h1 h2 => by
    simp [st0, ecBranchPreState, Fin.ext_iff, show r.val ≠ 12 by omega, show r.val ≠ 13 by omega,
      show r.val ≠ 22 by omega, show r.val ≠ 23 by omega, show r.val ≠ 24 by omega,
      show r.val ≠ 25 by omega, show r.val ≠ 26 by omega, show r.val ≠ 33 by omega,
      show r.val ≠ 34 by omega, show r.val ≠ 35 by omega, show r.val ≠ 37 by omega,
      show r.val ≠ 29 by omega, show r.val ≠ 30 by omega]
  obtain ⟨qbcs, s1, bdcs, hspcs, hbdcs, ecs⟩ := ecBuildQCheckSeen_spec M pCs cCs kCs
    Cq Dq Ccs Dcs false hBQ hCs mcap st0 pkt ansRev seenQB hst0_low hst0_14
    (by simp [st0, ecBranchPreState])
    (by simp [st0, ecBranchPreState, Fin.ext_iff])
    (by simp [st0, ecBranchPreState, Fin.ext_iff])
    (by simp [st0, ecBranchPreState, Fin.ext_iff])
    (by simp [st0, ecBranchPreState, Fin.ext_iff])
    (by simp [st0, ecBranchPreState])
    hpL haL hsL hmqL h1m
  change let q' := q; _ at hspcs
  dsimp only at hspcs
  by_cases hseen : checkSeenQB q false seenQB = true
  · have hspcs' : qbcs = 0 ∧ s1 = sbUpd st0 ecQ q := by
      simp only [q] at hseen; simpa [hseen] using hspcs
    simp only [hseen, ↓reduceIte]
    rcases hspcs' with ⟨rfl, rfl⟩
    let s1' := sbUpd st0 ecQ q
    obtain ⟨s2, e2, h2s, h2n⟩ := sb_unpackPairTotal (k := 46) (pkt := ecQT) (rU := ecPosT)
      (rV := ecU2) (rScr := ecScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      s1' (by simp [s1', st0, ecBranchPreState, Fin.ext_iff])
      (by simp [s1', st0, ecBranchPreState, Fin.ext_iff])
      (by simp [s1', st0, ecBranchPreState, Fin.ext_iff])
    rw [show s1' ecQT = qTree by simp [s1', st0, ecBranchPreState, Fin.ext_iff]] at e2 h2s h2n
    cases huQT : unpackPairProof qTree with
    | none =>
        rw [huQT] at e2; rw [h2n huQT] at e2
        let s2' := sbUpd s1' ecQT []
        have epf := sb_push ecFail true s2'
        rw [show s2' ecFail = [] by simp [s2', s1', st0, ecBranchPreState, Fin.ext_iff]] at epf
        refine ⟨0, sbUpd s2' ecFail [true], _, ⟨rfl, by simp [sbUpd]⟩, ?_,
          sb_seq2_0 ecs (sb_seq2_1 e2 (sb_seq1 epf (sb_ret (0 : Fin 2) _)))⟩
        omega
    | some prQT =>
        rcases prQT with ⟨negT, posSlot⟩
        have heqQT := unpackPairProof_eq_pair' huQT
        have hqtP : 2 * negT.length + posSlot.length + 1 = qTree.length := by
          rw [heqQT, pairPacket_length]
        have hntL : negT.length ≤ mcap := by omega
        have hpsL : posSlot.length ≤ mcap := by omega
        rw [huQT] at e2; rw [h2s negT posSlot huQT] at e2
        let s2' := sbUpd (sbUpd (sbUpd s1' ecQT []) ecPosT negT) ecU2 posSlot
        have hq_le : q.length ≤ mcap := le_trans (PNP.UniformOUP.bmBuildQuery_length_le _ _ _ _ _ _ _) hmqL
        obtain ⟨bdev, hbdev, epk⟩ := ecPackEvnArg_spec mcap s2' q sLvl sRest dRest payC negT
          (by simp [s2', s1', Fin.ext_iff])
          (by simp [s2', s1', st0, ecBranchPreState, Fin.ext_iff])
          (by simp [s2', s1', st0, ecBranchPreState, Fin.ext_iff])
          (by simp [s2', s1', st0, ecBranchPreState, Fin.ext_iff])
          (by simp [s2', s1', st0, ecBranchPreState, Fin.ext_iff])
          (by simp [s2', Fin.ext_iff])
          (by simp [s2', s1', st0, ecBranchPreState, Fin.ext_iff])
          (by simp [s2', s1', st0, ecBranchPreState, Fin.ext_iff])
          (by simp [s2', s1', st0, ecBranchPreState, Fin.ext_iff])
          (by simp [s2', s1', st0, ecBranchPreState, Fin.ext_iff])
          (by simp [s2', s1', st0, ecBranchPreState, Fin.ext_iff])
          (by simp [s2', s1', st0, ecBranchPreState, Fin.ext_iff])
          hq_le hsLL hsRL hdRL hpayL hntL h1m
        let evnArg := pairPacket (pairPacket sRest dRest)
          (pairPacket (pairPacket q sLvl) (pairPacket payC negT))
        let s3 := sbUpd (sbUpd (sbUpd (sbUpd s2' ecDRest []) ecPay []) ecPosT []) ecSubArg evnArg
        change SB ecPackEvnArgSB s2' 0 s3 bdev at epk
        have hs3_fn : s3 = fun r : Fin 46 =>
            if r = ecSubArg then evnArg else if r = ecU2 then posSlot else if r = ecQ then q
            else if r = ecPkt then pkt else if r = ecAnsRev then ansRev
            else if r = ecRem then List.replicate rem true else if r = ecSLvl then sLvl
            else if r = ecSRest then sRest else if r = ecExp then [expB]
            else if r = ecSeen then seenQB else if r = ecCertTl then tlCert
            else if r = ecTreeTl then tlTree else if r = ecDLvl then dLvl else [] := by
          funext r
          by_cases a1 : r = ecSubArg; · subst a1; simp [s3]
          by_cases a2 : r = ecPosT; · subst a2; simp [s3, Fin.ext_iff]
          by_cases a3 : r = ecPay; · subst a3; simp [s3, Fin.ext_iff]
          by_cases a4 : r = ecDRest; · subst a4; simp [s3, Fin.ext_iff]
          by_cases a5 : r = ecU2; · subst a5; simp [s3, s2', Fin.ext_iff]
          by_cases a6 : r = ecQT; · subst a6; simp [s3, s2', Fin.ext_iff]
          by_cases a7 : r = ecQ; · subst a7; simp [s3, s2', s1', Fin.ext_iff]
          simp [s3, s2', s1', st0, ecBranchPreState, sbUpd, a1, a2, a3, a4, a5, a6, a7]
        have hs3_low : ∀ r : Fin 46, r.val < 12 → s3 r = [] := fun r hr => by
          rw [hs3_fn]
          simp [Fin.ext_iff, show r.val ≠ 15 by omega, show r.val ≠ 39 by omega, show r.val ≠ 14 by omega,
            show r.val ≠ 12 by omega, show r.val ≠ 13 by omega, show r.val ≠ 22 by omega,
            show r.val ≠ 23 by omega, show r.val ≠ 24 by omega, show r.val ≠ 25 by omega,
            show r.val ≠ 26 by omega, show r.val ≠ 33 by omega, show r.val ≠ 35 by omega,
            show r.val ≠ 29 by omega]
        have eevn := hEvn s3 hs3_low
          (by rw [hs3_fn]; simp [Fin.ext_iff]) (by rw [hs3_fn]; simp [Fin.ext_iff])
          (by rw [hs3_fn]; simp [Fin.ext_iff]) (by rw [hs3_fn]; simp [Fin.ext_iff])
          (by rw [hs3_fn]; simp [Fin.ext_iff])
        have hs3_arg : s3 ecSubArg = evnArg := by rw [hs3_fn]; simp
        rw [hs3_arg] at eevn
        have hevn_eval : evalNegFn lvl.cw lvl.kw subFn evnArg =
            evalNegWordLoop lvl.cw lvl.kw subFn sRest q dRest sLvl payC negT := by
          simp [evalNegFn, evnArg, unpackPairProof_pairProof]
        rw [hevn_eval] at eevn
        have hevn_len : evnArg.length + 2 ≤ 16 * (mcap + 2) := by
          dsimp only [evnArg]; simp only [pairPacket_length]; omega
        have hevn_bd : Cevn * (evnArg.length + 2) ^ Devn ≤ mEvn := by
          have hm := Nat.mul_le_mul_left Cevn (Nat.pow_le_pow_left hevn_len Devn)
          rw [Nat.mul_pow] at hm; simpa [mEvn, Nat.mul_assoc] using hm
        have ecSA := sb_clear ecSubArg s3; rw [hs3_arg] at ecSA
        cases hneg : evalNegWordLoop lvl.cw lvl.kw subFn sRest q dRest sLvl payC negT with
        | none =>
            rw [hneg] at eevn
            simp only [hneg]
            let s3' := sbUpd s3 ecSubArg []
            have epf := sb_push ecFail true s3'
            rw [show s3' ecFail = [] by simp [s3', hs3_fn, Fin.ext_iff]] at epf
            refine ⟨0, sbUpd s3' ecFail [true], _, ⟨rfl, by simp [sbUpd]⟩, ?_,
              sb_seq2_0 ecs (sb_seq2_0 e2 (sb_seq1 epk (sb_seq2_1 eevn
                (sb_seq1 ecSA (sb_seq1 epf (sb_ret (0 : Fin 2) _))))))⟩
            have : evnArg.length ≤ 16 * mcap + 20 := by
              dsimp only [evnArg]; simp only [pairPacket_length]; omega
            omega
        | some midDRest =>
            rw [hneg] at eevn
            simp only [hneg]
            have hmDR : midDRest.length ≤ dRest.length + negT.length :=
              evalNegWordLoop_len_le hSubBd sRest q sLvl payC negT dRest midDRest hneg
            have hmd_cap : midDRest.length ≤ mcap := by omega
            let s4 := sbUpd s3 ecSubOut midDRest
            have ecSA4 := sb_clear ecSubArg s4
            rw [show s4 ecSubArg = evnArg by simp [s4, hs3_arg, Fin.ext_iff]] at ecSA4
            let s5 := sbUpd s4 ecSubArg []
            have emv := sb_moveWord (k := 46) (src := ecSubOut) (dst := ecDRest) (scr := ecScr)
              (by decide) (by decide) (by decide) s5
              (by simp [s5, s4, hs3_fn, Fin.ext_iff])
              (by simp [s5, s4, hs3_fn, Fin.ext_iff])
            rw [show s5 ecSubOut = midDRest by simp [s5, s4, sbUpd, Fin.ext_iff]] at emv
            let s6 := sbUpd (sbUpd s5 ecSubOut []) ecDRest midDRest
            have hs6 : s6 = ecPosPreState pkt sLvl sRest expB ansRev seenQB
                rem tlCert tlTree posSlot dLvl midDRest q := by
              funext r
              by_cases a1 : r = ecDRest; · subst a1; simp [s6, ecPosPreState, Fin.ext_iff]
              by_cases a2 : r = ecSubOut; · subst a2; simp [s6, ecPosPreState, Fin.ext_iff]
              by_cases a3 : r = ecSubArg; · subst a3; simp [s6, s5, ecPosPreState, Fin.ext_iff]
              by_cases a4 : r = ecU2; · subst a4; simp [s6, s5, s4, hs3_fn, ecPosPreState, Fin.ext_iff]
              by_cases a5 : r = ecQ; · subst a5; simp [s6, s5, s4, hs3_fn, ecPosPreState, Fin.ext_iff]
              have hrest : s6 r = s3 r := by
                simp [s6, s5, s4, sbUpd_ne _ a1, sbUpd_ne _ a2, sbUpd_ne _ a3]
              rw [hrest, hs3_fn]; simp [ecPosPreState, a1, a3, a4, a5]
            obtain ⟨qb, sf, bd, hpos_res, hpos_bd, epos⟩ := ecPosBranch_spec lvl subFn pSub cSub kSub
              Cc Dc Csub Dsub hSubBd hChk hSub mcap argL pkt sLvl sRest expB ansRev seenQB rem tlCert tlTree
              posSlot dLvl midDRest dRest negT qTree q hsL hq_le hsRL htcL httL hmDR hqtP hdL haM h1m
            rw [← hs6] at epos
            refine ⟨qb, sf, _, hpos_res, ?_,
              sb_seq2_0 ecs (sb_seq2_0 e2 (sb_seq1 epk (sb_seq2_0 eevn
                (sb_seq1 ecSA4 (sb_seq1 emv epos)))))⟩
            have hevnL : evnArg.length ≤ 16 * mcap + 20 := by
              dsimp only [evnArg]; simp only [pairPacket_length]; omega
            omega
  · have hsf : checkSeenQB q false seenQB = false := Bool.eq_false_iff.mpr hseen
    have hspcs' : qbcs = 1 ∧ s1 ecFail = [true] := by
      simp only [q] at hseen; simpa [hseen] using hspcs
    simp only [hsf, Bool.false_eq_true, ↓reduceIte]
    rcases hspcs' with ⟨rfl, hf⟩
    refine ⟨0, s1, _, ⟨rfl, hf⟩, ?_, sb_seq2_1 ecs (sb_ret (0 : Fin 2) s1)⟩
    omega

/-- Per-iteration step budget `ecStepK` for `evalCertTreeStepSB`. -/
def ecStepK (mcap Cd Dd Cq Dq Ccs Dcs Cevn Devn Cc Dc Csub Dsub : Nat) : Nat :=
  Cd * (4 * mcap + 2) ^ Dd +
    (Cq * 2 ^ Dq * (mcap + 2) ^ Dq + Ccs * 8 ^ Dcs * (mcap + 2) ^ Dcs + 300 * mcap) +
    Cevn * 16 ^ Devn * (mcap + 2) ^ Devn + Cc * 4 ^ Dc * (mcap + 2) ^ Dc +
    Csub * 16 ^ Dsub * (mcap + 2) ^ Dsub + 5000 * mcap

private lemma ecStepK_bd_simple (mcap Cd Dd Cq Dq Ccs Dcs Cevn Devn Cc Dc Csub Dsub bd : Nat)
    (h : bd ≤ 5000 * mcap) :
    bd ≤ ecStepK mcap Cd Dd Cq Dq Ccs Dcs Cevn Devn Cc Dc Csub Dsub :=
  le_trans h (Nat.le_add_left _ _)

private lemma ecStepK_bd_T (mcap Cd Dd Cq Dq Ccs Dcs Cevn Devn Cc Dc Csub Dsub bd : Nat)
    (h : bd ≤ Cq * 2 ^ Dq * (mcap + 2) ^ Dq + Ccs * 8 ^ Dcs * (mcap + 2) ^ Dcs + 300 * mcap +
      Cc * 4 ^ Dc * (mcap + 2) ^ Dc + Csub * 16 ^ Dsub * (mcap + 2) ^ Dsub + 5000 * mcap) :
    bd ≤ ecStepK mcap Cd Dd Cq Dq Ccs Dcs Cevn Devn Cc Dc Csub Dsub := by
  dsimp only [ecStepK]; omega

private lemma ecStepK_bd_F (mcap Cd Dd Cq Dq Ccs Dcs Cevn Devn Cc Dc Csub Dsub bd : Nat)
    (h : bd ≤ Cq * 2 ^ Dq * (mcap + 2) ^ Dq + Ccs * 8 ^ Dcs * (mcap + 2) ^ Dcs + 300 * mcap +
      Cevn * 16 ^ Devn * (mcap + 2) ^ Devn + Cc * 4 ^ Dc * (mcap + 2) ^ Dc +
      Csub * 16 ^ Dsub * (mcap + 2) ^ Dsub + 5000 * mcap) :
    bd ≤ ecStepK mcap Cd Dd Cq Dq Ccs Dcs Cevn Devn Cc Dc Csub Dsub := by
  dsimp only [ecStepK]; omega

private lemma ecStep_exit_bd (rem stepK bd : Nat) (h : bd ≤ stepK) :
    bd ≤ (rem + 1 + 1) * stepK + 2 := by
  have h1 : stepK ≤ (rem + 1 + 1) * stepK := Nat.le_mul_of_pos_left _ (by omega)
  omega

private lemma ecStep_iter_bd (rem stepK bd1 bd2 : Nat)
    (h1 : bd1 ≤ stepK) (h2 : bd2 ≤ (rem + 1) * stepK + 2) :
    bd1 + bd2 ≤ (rem + 1 + 1) * stepK + 2 := by
  rw [show (rem + 1 + 1) * stepK + 2 = stepK + ((rem + 1) * stepK + 2) by ring]
  exact Nat.add_le_add h1 h2

/-- Loop-body `StackBlock 46 2` simulating one query step of `evalCertTreeQueriesWord`. -/
def evalCertTreeStepSB (M : ClockedOracleMachine) (lvl : OUPTowerLevel)
    (pCs pEvn pSub : BinaryMachine.Program) (cCs kCs cEvn kEvn cSub kSub : Nat) : StackBlock 46 2 :=
  let fail0 : StackBlock 46 2 := sbSeq1 (.push ecFail true) (sbRet 0)
  let dispatchB : StackBlock 46 2 :=
    sbSeq2 (sbEqSingleton 46 ecB true)
      (sbSeq1 (sbClear 46 ecB) (ecTrueBranchSB M lvl pCs pSub cCs kCs cSub kSub))
      (sbSeq2 (sbEqSingleton 46 ecB false)
        (sbSeq1 (sbClear 46 ecB) (ecFalseBranchSB M lvl pCs pEvn pSub cCs kCs cEvn kEvn cSub kSub))
        (sbSeq1 (sbClear 46 ecB) fail0))
  let afterPop : StackBlock 46 2 :=
    sbSeq2 (sbUnpackPairTotal 46 ecCert ecQC ecCertTl ecScr)
      (sbSeq2 (sbUnpackPairTotal 46 ecTree ecQT ecTreeTl ecScr)
        (sbSeq2 (sbUnpackPairTotal 46 ecQC ecB ecPay ecScr) dispatchB fail0)
        fail0)
      fail0
  sbSeq2 (sbIsNil 46 ecRem)
    (ecBaseZeroSB M)
    (sbIfPop ecRem fail0 fail0 afterPop)

private abbrev EcStepPred (M : ClockedOracleMachine) (lvl : OUPTowerLevel)
    (subFn : Word → Option Word) (pCs pEvn pSub : BinaryMachine.Program)
    (cCs kCs cEvn kEvn cSub kSub : Nat)
    (Cd Dd Cq Dq Ccs Dcs Cevn Devn Cc Dc Csub Dsub : Nat)
    (mcap argL : Nat) (pkt sLvl sRest : Word) (expB : Bool) : Prop :=
  ∀ (rem : Nat) (ansRev seenQB curCert curTree dLvl dRest : Word),
    pkt.length ≤ mcap → sLvl.length ≤ mcap → sRest.length ≤ mcap →
    ansRev.length + rem ≤ M.queryCount pkt →
    seenQB.length ≤ ansRev.length * (4 * M.maxQueryLen pkt + 5) →
    M.queryCount pkt * (4 * M.maxQueryLen pkt + 6) + M.queryCount pkt + M.maxQueryLen pkt + argL + 2 ≤ mcap →
    curCert.length ≤ mcap →
    (pairPacket dLvl dRest).length + curTree.length ≤ argL →
    1 ≤ mcap →
    let stepK := ecStepK mcap Cd Dd Cq Dq Ccs Dcs Cevn Devn Cc Dc Csub Dsub
    ∃ sf bd,
      (match evalCertTreeQueriesWord M lvl subFn sLvl pkt expB sRest
          rem ansRev seenQB curCert curTree dLvl dRest with
       | none => sf ecFail = [true] ∧ bd ≤ (rem + 1) * stepK + 2
       | some outW =>
           (∃ dL dR, outW = pairPacket dL dR ∧ sf ecFail = [] ∧ sf ecOut = [] ∧
             sf ecScr = [] ∧ sf ecDLvl = dL ∧ sf ecDRest = dR) ∧
           bd ≤ (rem + 1) * stepK + 2) ∧
      SB (.loop (evalCertTreeStepSB M lvl pCs pEvn pSub cCs kCs cEvn kEvn cSub kSub))
        (ecState pkt sLvl sRest expB ansRev seenQB rem curCert curTree dLvl dRest) 0 sf bd

private lemma evalCertTreeStep_true_aux (M : ClockedOracleMachine) (lvl : OUPTowerLevel)
    (subFn : Word → Option Word)
    (pCs pEvn pSub : BinaryMachine.Program) (cCs kCs cEvn kEvn cSub kSub : Nat)
    (Cd Dd Cq Dq Ccs Dcs Cevn Devn Cc Dc Csub Dsub : Nat)
    (hSubBd : EvalSubResBounded subFn)
    (hBQ : ∀ (st : SBState 46) (ansFwd : Word),
      st ⟨13, by omega⟩ = ansFwd.reverse →
      (∀ r : Fin 46, r.val < 12 → st r = []) →
      st ⟨14, by omega⟩ = [] → st ⟨15, by omega⟩ = [] → st ⟨17, by omega⟩ = [] →
      st ⟨18, by omega⟩ = [] → st ⟨19, by omega⟩ = [] → st ⟨20, by omega⟩ = [] →
      st ⟨21, by omega⟩ = [] →
      SB (sbBuildQuery M 23) st 0
        (sbUpd st ⟨14, by omega⟩
          (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen (st ⟨12, by omega⟩))
            (st ⟨12, by omega⟩) ansFwd))
        (Cq * ((st ⟨12, by omega⟩).length + ansFwd.length + 2) ^ Dq))
    (hCs : ∀ (st : SBState 46), (∀ r : Fin 46, r.val < 12 → st r = []) →
      st ecSubOut = [] → st ecSubIdx = [] → st ecSubTmp = [] →
      st ecSubCall = [] → st ecScr = [] →
      match checkSeenQBFn (st ecSubArg) with
      | none => SB (sbCallWordFn 34 pCs cCs kCs ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 1 st (Ccs * ((st ecSubArg).length + 2) ^ Dcs)
      | some w => SB (sbCallWordFn 34 pCs cCs kCs ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 0 (sbUpd st ecSubOut w) (Ccs * ((st ecSubArg).length + 2) ^ Dcs))
    (hChk : ∀ (st : SBState 46),
      st ecU1 = [] → st ecU2 = [] → st ecU3 = [] → st ecU4 = [] →
      st ecScr = [] → st ecScr2 = [] →
      SB (sbCheckPolyLen true 46 lvl.cw lvl.kw ecQ ecW ecU1 ecU2 ecU3 ecU4 ecScr ecScr2) st
        (if decide ((st ecW).length ≤ lvl.cw * ((st ecQ).length + 1) ^ lvl.kw) then 0 else 1)
        st (Cc * ((st ecQ).length + (st ecW).length + 2) ^ Dc))
    (hSub : ∀ (st : SBState 46), (∀ r : Fin 46, r.val < 12 → st r = []) →
      st ecSubOut = [] → st ecSubIdx = [] → st ecSubTmp = [] →
      st ecSubCall = [] → st ecScr = [] →
      match subFn (st ecSubArg) with
      | none => SB (sbCallWordFn 34 pSub cSub kSub ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 1 st (Csub * ((st ecSubArg).length + 2) ^ Dsub)
      | some w => SB (sbCallWordFn 34 pSub cSub kSub ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 0 (sbUpd st ecSubOut w) (Csub * ((st ecSubArg).length + 2) ^ Dsub))
    (mcap argL : Nat) (pkt sLvl sRest : Word) (expB : Bool)
    (rem : Nat)
    (ih : ∀ (ansRev seenQB curCert curTree dLvl dRest : Word),
      pkt.length ≤ mcap → sLvl.length ≤ mcap → sRest.length ≤ mcap →
      ansRev.length + rem ≤ M.queryCount pkt →
      seenQB.length ≤ ansRev.length * (4 * M.maxQueryLen pkt + 5) →
      M.queryCount pkt * (4 * M.maxQueryLen pkt + 6) + M.queryCount pkt + M.maxQueryLen pkt + argL + 2 ≤ mcap →
      curCert.length ≤ mcap →
      (pairPacket dLvl dRest).length + curTree.length ≤ argL →
      1 ≤ mcap →
      let stepK := ecStepK mcap Cd Dd Cq Dq Ccs Dcs Cevn Devn Cc Dc Csub Dsub
      ∃ sf bd,
        (match evalCertTreeQueriesWord M lvl subFn sLvl pkt expB sRest
            rem ansRev seenQB curCert curTree dLvl dRest with
         | none => sf ecFail = [true] ∧ bd ≤ (rem + 1) * stepK + 2
         | some outW =>
             (∃ dL dR, outW = pairPacket dL dR ∧ sf ecFail = [] ∧ sf ecOut = [] ∧
               sf ecScr = [] ∧ sf ecDLvl = dL ∧ sf ecDRest = dR) ∧
             bd ≤ (rem + 1) * stepK + 2) ∧
        SB (.loop (evalCertTreeStepSB M lvl pCs pEvn pSub cCs kCs cEvn kEvn cSub kSub))
          (ecState pkt sLvl sRest expB ansRev seenQB rem curCert curTree dLvl dRest) 0 sf bd)
    (ansRev seenQB curCert curTree dLvl dRest qCert tlCert qTree tlTree payC : Word)
    (hpL : pkt.length ≤ mcap) (haL : ansRev.length ≤ mcap) (hsL : seenQB.length ≤ mcap)
    (hsB : seenQB.length ≤ ansRev.length * (4 * M.maxQueryLen pkt + 5))
    (hmqL : M.maxQueryLen pkt ≤ mcap) (hsLL : sLvl.length ≤ mcap) (hsRL : sRest.length ≤ mcap)
    (hrem : ansRev.length + (rem + 1) ≤ M.queryCount pkt)
    (hmL : M.queryCount pkt * (4 * M.maxQueryLen pkt + 6) + M.queryCount pkt + M.maxQueryLen pkt + argL + 2 ≤ mcap)
    (hpayL : payC.length ≤ mcap) (hqtL : qTree.length ≤ mcap)
    (htcL : tlCert.length ≤ mcap) (httL : tlTree.length ≤ mcap)
    (hdL : (pairPacket dLvl dRest).length + curTree.length ≤ argL)
    (hqtSum : 2 * qTree.length + tlTree.length + 1 = curTree.length)
    (hcL : curCert.length ≤ mcap) (hqcL : qCert.length ≤ mcap)
    (haM : argL ≤ mcap) (h1m : 1 ≤ mcap)
    {st0 s3' : SBState 46}
    (ei0 : SB (sbIsNil 46 ecRem) st0 1 st0 3)
    (hR0 : st0 ecRem = true :: List.replicate rem true)
    (e1 : SB (sbUnpackPairTotal 46 ecCert ecQC ecCertTl ecScr) (sbUpd st0 ecRem (List.replicate rem true)) 0
      (sbUpd (sbUpd (sbUpd (sbUpd st0 ecRem (List.replicate rem true)) ecCert []) ecQC qCert) ecCertTl tlCert)
      (20 * curCert.length + 30))
    (e2 : SB (sbUnpackPairTotal 46 ecTree ecQT ecTreeTl ecScr)
      (sbUpd (sbUpd (sbUpd (sbUpd st0 ecRem (List.replicate rem true)) ecCert []) ecQC qCert) ecCertTl tlCert)
      0 (sbUpd (sbUpd (sbUpd (sbUpd (sbUpd (sbUpd (sbUpd st0 ecRem (List.replicate rem true))
        ecCert []) ecQC qCert) ecCertTl tlCert) ecTree []) ecQT qTree) ecTreeTl tlTree)
      (20 * curTree.length + 30))
    (e3 : SB (sbUnpackPairTotal 46 ecQC ecB ecPay ecScr)
      (sbUpd (sbUpd (sbUpd (sbUpd (sbUpd (sbUpd (sbUpd st0 ecRem (List.replicate rem true))
        ecCert []) ecQC qCert) ecCertTl tlCert) ecTree []) ecQT qTree) ecTreeTl tlTree)
      0 s3' (20 * qCert.length + 30))
    (esT : SB (sbEqSingleton 46 ecB true) s3' 0 s3' 5)
    (hs3'_B : s3' ecB = [true])
    (_hs3'_eq : s3' = sbUpd (sbUpd (sbUpd (sbUpd (sbUpd (sbUpd (sbUpd (sbUpd (sbUpd (sbUpd st0 ecRem
      (List.replicate rem true)) ecCert []) ecQC qCert) ecCertTl tlCert) ecTree []) ecQT qTree)
      ecTreeTl tlTree) ecQC []) ecB [true]) ecPay payC)
    (hs3'_afterClear : sbUpd s3' ecB [] =
      ecBranchPreState pkt sLvl sRest expB ansRev seenQB rem tlCert qTree tlTree payC dLvl dRest) :
    let stepK := ecStepK mcap Cd Dd Cq Dq Ccs Dcs Cevn Devn Cc Dc Csub Dsub
    let q := bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen pkt) pkt ansRev.reverse
    ∃ sf bd,
      (match
        match unpackPairProof payC, unpackPairProof qTree with
        | some (w, subC), some (subT, padT) =>
            if padT == [] && checkSeenQB q true seenQB &&
                decide (w.length ≤ lvl.cw * (q.length + 1) ^ lvl.kw) then
              match subFn (pairPacket (pairPacket sRest dRest)
                  (pairPacket (pairPacket q w) (pairPacket [true] (pairPacket subC subT)))) with
              | none => none
              | some nextDRest =>
                  evalCertTreeQueriesWord M lvl subFn sLvl pkt expB sRest
                    rem (true :: ansRev) (pairPacket (pairPacket q [true]) seenQB)
                    tlCert tlTree dLvl nextDRest
            else none
        | _, _ => none
       with
       | none => sf ecFail = [true] ∧ bd ≤ (rem + 1 + 1) * stepK + 2
       | some outW =>
           (∃ dL dR, outW = pairPacket dL dR ∧ sf ecFail = [] ∧ sf ecOut = [] ∧
             sf ecScr = [] ∧ sf ecDLvl = dL ∧ sf ecDRest = dR) ∧
           bd ≤ (rem + 1 + 1) * stepK + 2) ∧
      SB (.loop (evalCertTreeStepSB M lvl pCs pEvn pSub cCs kCs cEvn kEvn cSub kSub)) st0 0 sf bd := by
  intro stepK q
  have ecBc := sb_clear ecB s3'; rw [hs3'_B] at ecBc
  have hdT : (pairPacket dLvl dRest).length + qTree.length ≤ argL := by omega
  obtain ⟨qb, sf1, bd1, htb_res, htb_bd, etb⟩ := ecTrueBranch_spec M lvl subFn
    pCs pSub cCs kCs cSub kSub Cq Dq Ccs Dcs Cc Dc Csub Dsub hSubBd hBQ hCs hChk hSub
    mcap argL pkt sLvl sRest expB ansRev seenQB rem tlCert qTree tlTree payC dLvl dRest
    hpL haL hsL hmqL hsRL hpayL hqtL htcL httL hdT haM h1m
  rw [← hs3'_afterClear] at etb
  have hseen1 : (pairPacket (pairPacket q [true]) seenQB).length ≤
      (true :: ansRev).length * (4 * M.maxQueryLen pkt + 5) := by
    have hql : q.length ≤ M.maxQueryLen pkt := PNP.UniformOUP.bmBuildQuery_length_le _ _ _ _ _ _ _
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    simp only [pairPacket_length, List.length_singleton]
    omega
  have hstepT : 3 + (1 + (20 * curCert.length + 30 + (20 * curTree.length + 30 +
      (20 * qCert.length + 30 + (5 + (2 * [true].length + 2 + bd1)))))) ≤ stepK := by
    exact ecStepK_bd_T _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by rw [List.length_singleton]; omega)
  have he1' : SB (sbSeq2 (sbUnpackPairTotal 46 ecCert ecQC ecCertTl ecScr)
      (sbSeq2 (sbUnpackPairTotal 46 ecTree ecQT ecTreeTl ecScr)
        (sbSeq2 (sbUnpackPairTotal 46 ecQC ecB ecPay ecScr)
          (sbSeq2 (sbEqSingleton 46 ecB true)
            (sbSeq1 (sbClear 46 ecB) (ecTrueBranchSB M lvl pCs pSub cCs kCs cSub kSub))
            (sbSeq2 (sbEqSingleton 46 ecB false)
              (sbSeq1 (sbClear 46 ecB) (ecFalseBranchSB M lvl pCs pEvn pSub cCs kCs cEvn kEvn cSub kSub))
              (sbSeq1 (sbClear 46 ecB) (sbSeq1 (.push ecFail true) (sbRet 0)))))
          (sbSeq1 (.push ecFail true) (sbRet 0)))
        (sbSeq1 (.push ecFail true) (sbRet 0)))
      (sbSeq1 (.push ecFail true) (sbRet 0))) (sbUpd st0 ecRem (List.replicate rem true))
      qb sf1 _ :=
    sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3 (sb_seq2_0 esT (sb_seq1 ecBc etb))))
  cases huP : unpackPairProof payC with
  | none =>
      rw [huP] at htb_res; dsimp only at htb_res ⊢
      rcases htb_res with ⟨rfl, hf⟩
      exact ⟨sf1, _, ⟨hf, ecStep_exit_bd rem stepK _ hstepT⟩,
        sb_loop_exit (sb_seq2_1 ei0 (sb_ifPop_true hR0 he1'))⟩
  | some prP =>
      rcases prP with ⟨w, subC⟩; rw [huP] at htb_res
      cases huQT : unpackPairProof qTree with
      | none =>
          rw [huQT] at htb_res; dsimp only at htb_res ⊢
          rcases htb_res with ⟨rfl, hf⟩
          exact ⟨sf1, _, ⟨hf, ecStep_exit_bd rem stepK _ hstepT⟩,
            sb_loop_exit (sb_seq2_1 ei0 (sb_ifPop_true hR0 he1'))⟩
      | some prQT =>
          rcases prQT with ⟨subT, padT⟩; rw [huQT] at htb_res; dsimp only at htb_res ⊢
          simp only [q] at htb_res ⊢
          split_ifs at htb_res ⊢ with hcond
          · cases hsub_ev : subFn (pairPacket (pairPacket sRest dRest)
                (pairPacket (pairPacket (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq
                  (M.maxQueryLen pkt) pkt ansRev.reverse) w)
                  (pairPacket [true] (pairPacket subC subT)))) with
            | none =>
                rw [hsub_ev] at htb_res; dsimp only at htb_res ⊢
                rcases htb_res with ⟨rfl, hf⟩
                exact ⟨sf1, _, ⟨hf, ecStep_exit_bd rem stepK _ hstepT⟩,
                  sb_loop_exit (sb_seq2_1 ei0 (sb_ifPop_true hR0 he1'))⟩
            | some nextDRest =>
                rw [hsub_ev] at htb_res; dsimp only at htb_res ⊢
                rcases htb_res with ⟨rfl, rfl, hnpk⟩
                have hnd_argL : (pairPacket dLvl nextDRest).length + tlTree.length ≤ argL := by omega
                obtain ⟨sf, bd2, hrec_res, erec⟩ := ih (true :: ansRev)
                  (pairPacket (pairPacket (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq
                    (M.maxQueryLen pkt) pkt ansRev.reverse) [true]) seenQB)
                  tlCert tlTree dLvl nextDRest
                  hpL hsLL hsRL (by simp; omega) hseen1 hmL htcL hnd_argL h1m
                cases hev_rec : evalCertTreeQueriesWord M lvl subFn sLvl pkt expB sRest rem (true :: ansRev)
                    (pairPacket (pairPacket (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq
                      (M.maxQueryLen pkt) pkt ansRev.reverse) [true]) seenQB)
                    tlCert tlTree dLvl nextDRest <;>
                  · rw [hev_rec] at hrec_res
                    exact ⟨sf, _, ⟨hrec_res.1, ecStep_iter_bd rem stepK _ bd2 hstepT hrec_res.2⟩,
                      sb_loop_step (sb_seq2_1 ei0 (sb_ifPop_true hR0 he1')) erec⟩
          · rcases htb_res with ⟨rfl, hf⟩
            exact ⟨sf1, _, ⟨hf, ecStep_exit_bd rem stepK _ hstepT⟩,
              sb_loop_exit (sb_seq2_1 ei0 (sb_ifPop_true hR0 he1'))⟩

private lemma evalCertTreeStep_false_aux (M : ClockedOracleMachine) (lvl : OUPTowerLevel)
    (subFn : Word → Option Word)
    (pCs pEvn pSub : BinaryMachine.Program) (cCs kCs cEvn kEvn cSub kSub : Nat)
    (Cd Dd Cq Dq Ccs Dcs Cevn Devn Cc Dc Csub Dsub : Nat)
    (hSubBd : EvalSubResBounded subFn)
    (hBQ : ∀ (st : SBState 46) (ansFwd : Word),
      st ⟨13, by omega⟩ = ansFwd.reverse →
      (∀ r : Fin 46, r.val < 12 → st r = []) →
      st ⟨14, by omega⟩ = [] → st ⟨15, by omega⟩ = [] → st ⟨17, by omega⟩ = [] →
      st ⟨18, by omega⟩ = [] → st ⟨19, by omega⟩ = [] → st ⟨20, by omega⟩ = [] →
      st ⟨21, by omega⟩ = [] →
      SB (sbBuildQuery M 23) st 0
        (sbUpd st ⟨14, by omega⟩
          (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen (st ⟨12, by omega⟩))
            (st ⟨12, by omega⟩) ansFwd))
        (Cq * ((st ⟨12, by omega⟩).length + ansFwd.length + 2) ^ Dq))
    (hCs : ∀ (st : SBState 46), (∀ r : Fin 46, r.val < 12 → st r = []) →
      st ecSubOut = [] → st ecSubIdx = [] → st ecSubTmp = [] →
      st ecSubCall = [] → st ecScr = [] →
      match checkSeenQBFn (st ecSubArg) with
      | none => SB (sbCallWordFn 34 pCs cCs kCs ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 1 st (Ccs * ((st ecSubArg).length + 2) ^ Dcs)
      | some w => SB (sbCallWordFn 34 pCs cCs kCs ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 0 (sbUpd st ecSubOut w) (Ccs * ((st ecSubArg).length + 2) ^ Dcs))
    (hEvn : ∀ (st : SBState 46), (∀ r : Fin 46, r.val < 12 → st r = []) →
      st ecSubOut = [] → st ecSubIdx = [] → st ecSubTmp = [] →
      st ecSubCall = [] → st ecScr = [] →
      match evalNegFn lvl.cw lvl.kw subFn (st ecSubArg) with
      | none => SB (sbCallWordFn 34 pEvn cEvn kEvn ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 1 st (Cevn * ((st ecSubArg).length + 2) ^ Devn)
      | some w => SB (sbCallWordFn 34 pEvn cEvn kEvn ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 0 (sbUpd st ecSubOut w) (Cevn * ((st ecSubArg).length + 2) ^ Devn))
    (hChk : ∀ (st : SBState 46),
      st ecU1 = [] → st ecU2 = [] → st ecU3 = [] → st ecU4 = [] →
      st ecScr = [] → st ecScr2 = [] →
      SB (sbCheckPolyLen true 46 lvl.cw lvl.kw ecQ ecW ecU1 ecU2 ecU3 ecU4 ecScr ecScr2) st
        (if decide ((st ecW).length ≤ lvl.cw * ((st ecQ).length + 1) ^ lvl.kw) then 0 else 1)
        st (Cc * ((st ecQ).length + (st ecW).length + 2) ^ Dc))
    (hSub : ∀ (st : SBState 46), (∀ r : Fin 46, r.val < 12 → st r = []) →
      st ecSubOut = [] → st ecSubIdx = [] → st ecSubTmp = [] →
      st ecSubCall = [] → st ecScr = [] →
      match subFn (st ecSubArg) with
      | none => SB (sbCallWordFn 34 pSub cSub kSub ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 1 st (Csub * ((st ecSubArg).length + 2) ^ Dsub)
      | some w => SB (sbCallWordFn 34 pSub cSub kSub ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 0 (sbUpd st ecSubOut w) (Csub * ((st ecSubArg).length + 2) ^ Dsub))
    (mcap argL : Nat) (pkt sLvl sRest : Word) (expB : Bool)
    (rem : Nat)
    (ih : ∀ (ansRev seenQB curCert curTree dLvl dRest : Word),
      pkt.length ≤ mcap → sLvl.length ≤ mcap → sRest.length ≤ mcap →
      ansRev.length + rem ≤ M.queryCount pkt →
      seenQB.length ≤ ansRev.length * (4 * M.maxQueryLen pkt + 5) →
      M.queryCount pkt * (4 * M.maxQueryLen pkt + 6) + M.queryCount pkt + M.maxQueryLen pkt + argL + 2 ≤ mcap →
      curCert.length ≤ mcap →
      (pairPacket dLvl dRest).length + curTree.length ≤ argL →
      1 ≤ mcap →
      let stepK := ecStepK mcap Cd Dd Cq Dq Ccs Dcs Cevn Devn Cc Dc Csub Dsub
      ∃ sf bd,
        (match evalCertTreeQueriesWord M lvl subFn sLvl pkt expB sRest
            rem ansRev seenQB curCert curTree dLvl dRest with
         | none => sf ecFail = [true] ∧ bd ≤ (rem + 1) * stepK + 2
         | some outW =>
             (∃ dL dR, outW = pairPacket dL dR ∧ sf ecFail = [] ∧ sf ecOut = [] ∧
               sf ecScr = [] ∧ sf ecDLvl = dL ∧ sf ecDRest = dR) ∧
             bd ≤ (rem + 1) * stepK + 2) ∧
        SB (.loop (evalCertTreeStepSB M lvl pCs pEvn pSub cCs kCs cEvn kEvn cSub kSub))
          (ecState pkt sLvl sRest expB ansRev seenQB rem curCert curTree dLvl dRest) 0 sf bd)
    (ansRev seenQB curCert curTree dLvl dRest qCert tlCert qTree tlTree payC : Word)
    (hpL : pkt.length ≤ mcap) (haL : ansRev.length ≤ mcap) (hsL : seenQB.length ≤ mcap)
    (hsB : seenQB.length ≤ ansRev.length * (4 * M.maxQueryLen pkt + 5))
    (hmqL : M.maxQueryLen pkt ≤ mcap) (hsLL : sLvl.length ≤ mcap) (hsRL : sRest.length ≤ mcap)
    (hrem : ansRev.length + (rem + 1) ≤ M.queryCount pkt)
    (hmL : M.queryCount pkt * (4 * M.maxQueryLen pkt + 6) + M.queryCount pkt + M.maxQueryLen pkt + argL + 2 ≤ mcap)
    (hpayL : payC.length ≤ mcap) (htcL : tlCert.length ≤ mcap) (httL : tlTree.length ≤ mcap)
    (hdL : (pairPacket dLvl dRest).length + curTree.length ≤ argL)
    (hqtSum : 2 * qTree.length + tlTree.length + 1 = curTree.length)
    (hcL : curCert.length ≤ mcap) (hqcL : qCert.length ≤ mcap)
    (haM : argL ≤ mcap) (h1m : 1 ≤ mcap)
    {st0 s3' : SBState 46}
    (ei0 : SB (sbIsNil 46 ecRem) st0 1 st0 3)
    (hR0 : st0 ecRem = true :: List.replicate rem true)
    (e1 : SB (sbUnpackPairTotal 46 ecCert ecQC ecCertTl ecScr) (sbUpd st0 ecRem (List.replicate rem true)) 0
      (sbUpd (sbUpd (sbUpd (sbUpd st0 ecRem (List.replicate rem true)) ecCert []) ecQC qCert) ecCertTl tlCert)
      (20 * curCert.length + 30))
    (e2 : SB (sbUnpackPairTotal 46 ecTree ecQT ecTreeTl ecScr)
      (sbUpd (sbUpd (sbUpd (sbUpd st0 ecRem (List.replicate rem true)) ecCert []) ecQC qCert) ecCertTl tlCert)
      0 (sbUpd (sbUpd (sbUpd (sbUpd (sbUpd (sbUpd (sbUpd st0 ecRem (List.replicate rem true))
        ecCert []) ecQC qCert) ecCertTl tlCert) ecTree []) ecQT qTree) ecTreeTl tlTree)
      (20 * curTree.length + 30))
    (e3 : SB (sbUnpackPairTotal 46 ecQC ecB ecPay ecScr)
      (sbUpd (sbUpd (sbUpd (sbUpd (sbUpd (sbUpd (sbUpd st0 ecRem (List.replicate rem true))
        ecCert []) ecQC qCert) ecCertTl tlCert) ecTree []) ecQT qTree) ecTreeTl tlTree)
      0 s3' (20 * qCert.length + 30))
    (esT : SB (sbEqSingleton 46 ecB true) s3' 1 s3' 5)
    (esF : SB (sbEqSingleton 46 ecB false) s3' 0 s3' 5)
    (hs3'_B : s3' ecB = [false])
    (_hs3'_eq : s3' = sbUpd (sbUpd (sbUpd (sbUpd (sbUpd (sbUpd (sbUpd (sbUpd (sbUpd (sbUpd st0 ecRem
      (List.replicate rem true)) ecCert []) ecQC qCert) ecCertTl tlCert) ecTree []) ecQT qTree)
      ecTreeTl tlTree) ecQC []) ecB [false]) ecPay payC)
    (hs3'_afterClear : sbUpd s3' ecB [] =
      ecBranchPreState pkt sLvl sRest expB ansRev seenQB rem tlCert qTree tlTree payC dLvl dRest) :
    let stepK := ecStepK mcap Cd Dd Cq Dq Ccs Dcs Cevn Devn Cc Dc Csub Dsub
    let q := bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen pkt) pkt ansRev.reverse
    ∃ sf bd,
      (match
        if checkSeenQB q false seenQB then
          match unpackPairProof qTree with
          | some (negT, posSlot) =>
              match evalNegWordLoop lvl.cw lvl.kw subFn sRest q dRest sLvl payC negT with
              | none => none
              | some midDRest =>
                  if posSlot == [false] then
                    evalCertTreeQueriesWord M lvl subFn sLvl pkt expB sRest
                      rem (false :: ansRev) (pairPacket (pairPacket q [false]) seenQB)
                      tlCert tlTree dLvl midDRest
                  else
                    match unpackPairProof posSlot with
                    | some (tag, posPay) =>
                        if tag == [true] then
                          match unpackPairProof posPay with
                          | some (posW, posCT) =>
                              match unpackPairProof posCT with
                              | some (posC, posT) =>
                                  if posW.length ≤ lvl.cw * (q.length + 1) ^ lvl.kw then
                                    match subFn (pairPacket (pairPacket sRest midDRest)
                                        (pairPacket (pairPacket q posW)
                                          (pairPacket [true] (pairPacket posC posT)))) with
                                    | none => none
                                    | some finDRest =>
                                        evalCertTreeQueriesWord M lvl subFn sLvl pkt expB sRest
                                          rem (false :: ansRev) (pairPacket (pairPacket q [false]) seenQB)
                                          tlCert tlTree (pairPacket posW dLvl) finDRest
                                  else none
                              | none => none
                          | none => none
                        else none
                    | none => none
          | none => none
        else none
       with
       | none => sf ecFail = [true] ∧ bd ≤ (rem + 1 + 1) * stepK + 2
       | some outW =>
           (∃ dL dR, outW = pairPacket dL dR ∧ sf ecFail = [] ∧ sf ecOut = [] ∧
             sf ecScr = [] ∧ sf ecDLvl = dL ∧ sf ecDRest = dR) ∧
           bd ≤ (rem + 1 + 1) * stepK + 2) ∧
      SB (.loop (evalCertTreeStepSB M lvl pCs pEvn pSub cCs kCs cEvn kEvn cSub kSub)) st0 0 sf bd := by
  intro stepK q
  have ecBc := sb_clear ecB s3'; rw [hs3'_B] at ecBc
  have hdF : (pairPacket dLvl dRest).length + 2 * qTree.length + tlTree.length + 1 ≤ argL := by omega
  obtain ⟨qb, sf1, bd1, hfb_res, hfb_bd, efb⟩ := ecFalseBranch_spec M lvl subFn
    pCs pEvn pSub cCs kCs cEvn kEvn cSub kSub Cq Dq Ccs Dcs Cevn Devn Cc Dc Csub Dsub
    hSubBd hBQ hCs hEvn hChk hSub mcap argL pkt sLvl sRest expB ansRev seenQB
    rem tlCert qTree tlTree payC dLvl dRest
    hpL haL hsL hmqL hsLL hsRL hpayL htcL httL hdF haM h1m
  rw [← hs3'_afterClear] at efb
  have hseen1 : (pairPacket (pairPacket q [false]) seenQB).length ≤
      (false :: ansRev).length * (4 * M.maxQueryLen pkt + 5) := by
    have hql : q.length ≤ M.maxQueryLen pkt := PNP.UniformOUP.bmBuildQuery_length_le _ _ _ _ _ _ _
    rw [List.length_cons, Nat.add_mul, Nat.one_mul]
    simp only [pairPacket_length, List.length_singleton]
    omega
  have hstepF : 3 + (1 + (20 * curCert.length + 30 + (20 * curTree.length + 30 +
      (20 * qCert.length + 30 + (5 + (5 + (2 * [false].length + 2 + bd1))))))) ≤ stepK := by
    exact ecStepK_bd_F _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by rw [List.length_singleton]; omega)
  have he1' : SB (sbSeq2 (sbUnpackPairTotal 46 ecCert ecQC ecCertTl ecScr)
      (sbSeq2 (sbUnpackPairTotal 46 ecTree ecQT ecTreeTl ecScr)
        (sbSeq2 (sbUnpackPairTotal 46 ecQC ecB ecPay ecScr)
          (sbSeq2 (sbEqSingleton 46 ecB true)
            (sbSeq1 (sbClear 46 ecB) (ecTrueBranchSB M lvl pCs pSub cCs kCs cSub kSub))
            (sbSeq2 (sbEqSingleton 46 ecB false)
              (sbSeq1 (sbClear 46 ecB) (ecFalseBranchSB M lvl pCs pEvn pSub cCs kCs cEvn kEvn cSub kSub))
              (sbSeq1 (sbClear 46 ecB) (sbSeq1 (.push ecFail true) (sbRet 0)))))
          (sbSeq1 (.push ecFail true) (sbRet 0)))
        (sbSeq1 (.push ecFail true) (sbRet 0)))
      (sbSeq1 (.push ecFail true) (sbRet 0))) (sbUpd st0 ecRem (List.replicate rem true))
      qb sf1 _ :=
    sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3 (sb_seq2_1 esT (sb_seq2_0 esF (sb_seq1 ecBc efb)))))
  simp only [q] at hfb_res ⊢
  split_ifs at hfb_res ⊢ with hseen
  · cases huQT : unpackPairProof qTree with
    | none =>
        rw [huQT] at hfb_res; dsimp only at hfb_res ⊢
        rcases hfb_res with ⟨rfl, hf⟩
        exact ⟨sf1, _, ⟨hf, ecStep_exit_bd rem stepK _ hstepF⟩,
          sb_loop_exit (sb_seq2_1 ei0 (sb_ifPop_true hR0 he1'))⟩
    | some prQT =>
        rcases prQT with ⟨negT, posSlot⟩; rw [huQT] at hfb_res; dsimp only at hfb_res ⊢
        cases hneg : evalNegWordLoop lvl.cw lvl.kw subFn sRest (bmBuildQuery M.p_qcont M.p_qbit
            M.cq M.kq (M.maxQueryLen pkt) pkt ansRev.reverse) dRest sLvl payC negT with
        | none =>
            rw [hneg] at hfb_res; dsimp only at hfb_res ⊢
            rcases hfb_res with ⟨rfl, hf⟩
            exact ⟨sf1, _, ⟨hf, ecStep_exit_bd rem stepK _ hstepF⟩,
              sb_loop_exit (sb_seq2_1 ei0 (sb_ifPop_true hR0 he1'))⟩
        | some midDRest =>
            rw [hneg] at hfb_res; dsimp only at hfb_res ⊢
            split_ifs at hfb_res ⊢ with hPS
            · rcases hfb_res with ⟨rfl, rfl, hnpk⟩
              obtain ⟨sf, bd2, hrec_res, erec⟩ := ih (false :: ansRev)
                (pairPacket (pairPacket (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq
                  (M.maxQueryLen pkt) pkt ansRev.reverse) [false]) seenQB)
                tlCert tlTree dLvl midDRest
                hpL hsLL hsRL (by simp; omega) hseen1 hmL htcL hnpk h1m
              cases hev_rec : evalCertTreeQueriesWord M lvl subFn sLvl pkt expB sRest rem (false :: ansRev)
                  (pairPacket (pairPacket (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq
                    (M.maxQueryLen pkt) pkt ansRev.reverse) [false]) seenQB)
                  tlCert tlTree dLvl midDRest <;>
                · rw [hev_rec] at hrec_res
                  exact ⟨sf, _, ⟨hrec_res.1, ecStep_iter_bd rem stepK _ bd2 hstepF hrec_res.2⟩,
                    sb_loop_step (sb_seq2_1 ei0 (sb_ifPop_true hR0 he1')) erec⟩
            · cases huPS : unpackPairProof posSlot with
              | none =>
                  rw [huPS] at hfb_res; dsimp only at hfb_res ⊢
                  rcases hfb_res with ⟨rfl, hf⟩
                  exact ⟨sf1, _, ⟨hf, ecStep_exit_bd rem stepK _ hstepF⟩,
                    sb_loop_exit (sb_seq2_1 ei0 (sb_ifPop_true hR0 he1'))⟩
              | some prPS =>
                  rcases prPS with ⟨tag, posPay⟩; rw [huPS] at hfb_res; dsimp only at hfb_res ⊢
                  split_ifs at hfb_res ⊢ with hTag
                  · cases huPP : unpackPairProof posPay with
                    | none =>
                        rw [huPP] at hfb_res; dsimp only at hfb_res ⊢
                        rcases hfb_res with ⟨rfl, hf⟩
                        exact ⟨sf1, _, ⟨hf, ecStep_exit_bd rem stepK _ hstepF⟩,
                          sb_loop_exit (sb_seq2_1 ei0 (sb_ifPop_true hR0 he1'))⟩
                    | some prPP =>
                        rcases prPP with ⟨posW, posCT⟩; rw [huPP] at hfb_res; dsimp only at hfb_res ⊢
                        cases huPC : unpackPairProof posCT with
                        | none =>
                            rw [huPC] at hfb_res; dsimp only at hfb_res ⊢
                            rcases hfb_res with ⟨rfl, hf⟩
                            exact ⟨sf1, _, ⟨hf, ecStep_exit_bd rem stepK _ hstepF⟩,
                              sb_loop_exit (sb_seq2_1 ei0 (sb_ifPop_true hR0 he1'))⟩
                        | some prPC =>
                            rcases prPC with ⟨posC, posT⟩; rw [huPC] at hfb_res; dsimp only at hfb_res ⊢
                            split_ifs at hfb_res ⊢ with hpw
                            · cases hsub_ev : subFn (pairPacket (pairPacket sRest midDRest)
                                  (pairPacket (pairPacket (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq
                                    (M.maxQueryLen pkt) pkt ansRev.reverse) posW)
                                    (pairPacket [true] (pairPacket posC posT)))) with
                              | none =>
                                  rw [hsub_ev] at hfb_res; dsimp only at hfb_res ⊢
                                  rcases hfb_res with ⟨rfl, hf⟩
                                  exact ⟨sf1, _, ⟨hf, ecStep_exit_bd rem stepK _ hstepF⟩,
                                    sb_loop_exit (sb_seq2_1 ei0 (sb_ifPop_true hR0 he1'))⟩
                              | some finDRest =>
                                  rw [hsub_ev] at hfb_res; dsimp only at hfb_res ⊢
                                  rcases hfb_res with ⟨rfl, rfl, hnpk⟩
                                  obtain ⟨sf, bd2, hrec_res, erec⟩ := ih (false :: ansRev)
                                    (pairPacket (pairPacket (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq
                                      (M.maxQueryLen pkt) pkt ansRev.reverse) [false]) seenQB)
                                    tlCert tlTree (pairPacket posW dLvl) finDRest
                                    hpL hsLL hsRL (by simp; omega) hseen1 hmL htcL hnpk h1m
                                  cases hev_rec : evalCertTreeQueriesWord M lvl subFn sLvl pkt expB sRest rem
                                      (false :: ansRev) (pairPacket (pairPacket (bmBuildQuery M.p_qcont M.p_qbit
                                        M.cq M.kq (M.maxQueryLen pkt) pkt ansRev.reverse) [false]) seenQB)
                                      tlCert tlTree (pairPacket posW dLvl) finDRest <;>
                                    · rw [hev_rec] at hrec_res
                                      exact ⟨sf, _, ⟨hrec_res.1, ecStep_iter_bd rem stepK _ bd2 hstepF hrec_res.2⟩,
                                        sb_loop_step (sb_seq2_1 ei0 (sb_ifPop_true hR0 he1')) erec⟩
                            · rcases hfb_res with ⟨rfl, hf⟩
                              exact ⟨sf1, _, ⟨hf, ecStep_exit_bd rem stepK _ hstepF⟩,
                                sb_loop_exit (sb_seq2_1 ei0 (sb_ifPop_true hR0 he1'))⟩
                  · rcases hfb_res with ⟨rfl, hf⟩
                    exact ⟨sf1, _, ⟨hf, ecStep_exit_bd rem stepK _ hstepF⟩,
                      sb_loop_exit (sb_seq2_1 ei0 (sb_ifPop_true hR0 he1'))⟩
  · rcases hfb_res with ⟨rfl, hf⟩
    exact ⟨sf1, _, ⟨hf, ecStep_exit_bd rem stepK _ hstepF⟩,
      sb_loop_exit (sb_seq2_1 ei0 (sb_ifPop_true hR0 he1'))⟩

/-- Exact `SB` specification for the loop `.loop (evalCertTreeStepSB ...)` simulating
`evalCertTreeQueriesWord`. -/
theorem evalCertTreeStep_spec (M : ClockedOracleMachine) (lvl : OUPTowerLevel)
    (subFn : Word → Option Word)
    (pCs pEvn pSub : BinaryMachine.Program) (cCs kCs cEvn kEvn cSub kSub : Nat)
    (Cd Dd Cq Dq Ccs Dcs Cevn Devn Cc Dc Csub Dsub : Nat)
    (hSubBd : EvalSubResBounded subFn)
    (hDec : ∀ (st : SBState 46), (∀ r : Fin 46, r.val < 12 → st r = []) →
      SB (sbRunClockedBM M.p_dec M.cd M.kd 34 ecSubArg) st
        (match BinaryMachine.evaluate M.p_dec (st ecSubArg) (bmClock M.cd M.kd (st ecSubArg)) with
         | some true => 0 | some false => 1 | none => 2)
        st (Cd * ((st ecSubArg).length + 2) ^ Dd))
    (hBQ : ∀ (st : SBState 46) (ansFwd : Word),
      st ⟨13, by omega⟩ = ansFwd.reverse →
      (∀ r : Fin 46, r.val < 12 → st r = []) →
      st ⟨14, by omega⟩ = [] → st ⟨15, by omega⟩ = [] → st ⟨17, by omega⟩ = [] →
      st ⟨18, by omega⟩ = [] → st ⟨19, by omega⟩ = [] → st ⟨20, by omega⟩ = [] →
      st ⟨21, by omega⟩ = [] →
      SB (sbBuildQuery M 23) st 0
        (sbUpd st ⟨14, by omega⟩
          (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq (M.maxQueryLen (st ⟨12, by omega⟩))
            (st ⟨12, by omega⟩) ansFwd))
        (Cq * ((st ⟨12, by omega⟩).length + ansFwd.length + 2) ^ Dq))
    (hCs : ∀ (st : SBState 46), (∀ r : Fin 46, r.val < 12 → st r = []) →
      st ecSubOut = [] → st ecSubIdx = [] → st ecSubTmp = [] →
      st ecSubCall = [] → st ecScr = [] →
      match checkSeenQBFn (st ecSubArg) with
      | none => SB (sbCallWordFn 34 pCs cCs kCs ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 1 st (Ccs * ((st ecSubArg).length + 2) ^ Dcs)
      | some w => SB (sbCallWordFn 34 pCs cCs kCs ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 0 (sbUpd st ecSubOut w) (Ccs * ((st ecSubArg).length + 2) ^ Dcs))
    (hEvn : ∀ (st : SBState 46), (∀ r : Fin 46, r.val < 12 → st r = []) →
      st ecSubOut = [] → st ecSubIdx = [] → st ecSubTmp = [] →
      st ecSubCall = [] → st ecScr = [] →
      match evalNegFn lvl.cw lvl.kw subFn (st ecSubArg) with
      | none => SB (sbCallWordFn 34 pEvn cEvn kEvn ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 1 st (Cevn * ((st ecSubArg).length + 2) ^ Devn)
      | some w => SB (sbCallWordFn 34 pEvn cEvn kEvn ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 0 (sbUpd st ecSubOut w) (Cevn * ((st ecSubArg).length + 2) ^ Devn))
    (hChk : ∀ (st : SBState 46),
      st ecU1 = [] → st ecU2 = [] → st ecU3 = [] → st ecU4 = [] →
      st ecScr = [] → st ecScr2 = [] →
      SB (sbCheckPolyLen true 46 lvl.cw lvl.kw ecQ ecW ecU1 ecU2 ecU3 ecU4 ecScr ecScr2) st
        (if decide ((st ecW).length ≤ lvl.cw * ((st ecQ).length + 1) ^ lvl.kw) then 0 else 1)
        st (Cc * ((st ecQ).length + (st ecW).length + 2) ^ Dc))
    (hSub : ∀ (st : SBState 46), (∀ r : Fin 46, r.val < 12 → st r = []) →
      st ecSubOut = [] → st ecSubIdx = [] → st ecSubTmp = [] →
      st ecSubCall = [] → st ecScr = [] →
      match subFn (st ecSubArg) with
      | none => SB (sbCallWordFn 34 pSub cSub kSub ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 1 st (Csub * ((st ecSubArg).length + 2) ^ Dsub)
      | some w => SB (sbCallWordFn 34 pSub cSub kSub ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 0 (sbUpd st ecSubOut w) (Csub * ((st ecSubArg).length + 2) ^ Dsub))
    (mcap argL : Nat) (pkt sLvl sRest : Word) (expB : Bool) :
    ∀ (rem : Nat) (ansRev seenQB curCert curTree dLvl dRest : Word),
      pkt.length ≤ mcap → sLvl.length ≤ mcap → sRest.length ≤ mcap →
      ansRev.length + rem ≤ M.queryCount pkt →
      seenQB.length ≤ ansRev.length * (4 * M.maxQueryLen pkt + 5) →
      M.queryCount pkt * (4 * M.maxQueryLen pkt + 6) + M.queryCount pkt + M.maxQueryLen pkt + argL + 2 ≤ mcap →
      curCert.length ≤ mcap →
      (pairPacket dLvl dRest).length + curTree.length ≤ argL →
      1 ≤ mcap →
      let stepK := ecStepK mcap Cd Dd Cq Dq Ccs Dcs Cevn Devn Cc Dc Csub Dsub
      ∃ sf bd,
        (match evalCertTreeQueriesWord M lvl subFn sLvl pkt expB sRest
            rem ansRev seenQB curCert curTree dLvl dRest with
         | none => sf ecFail = [true] ∧ bd ≤ (rem + 1) * stepK + 2
         | some outW =>
             (∃ dL dR, outW = pairPacket dL dR ∧ sf ecFail = [] ∧ sf ecOut = [] ∧
               sf ecScr = [] ∧ sf ecDLvl = dL ∧ sf ecDRest = dR) ∧
             bd ≤ (rem + 1) * stepK + 2) ∧
        SB (.loop (evalCertTreeStepSB M lvl pCs pEvn pSub cCs kCs cEvn kEvn cSub kSub))
          (ecState pkt sLvl sRest expB ansRev seenQB rem curCert curTree dLvl dRest) 0 sf bd := by
  intro rem
  induction rem with
  | zero =>
      intro ansRev seenQB curCert curTree dLvl dRest hpL hsLL hsRL hrem hsB hmL hcL hdL h1m stepK
      have haL : ansRev.length ≤ mcap := by omega
      let st0 := ecState pkt sLvl sRest expB ansRev seenQB 0 curCert curTree dLvl dRest
      have ei0 := sb_isNil ecRem st0
      have hR0 : st0 ecRem = [] := by simp [st0, ecState, Fin.ext_iff]
      rw [hR0] at ei0; simp only [beq_self_eq_true, ↓reduceIte] at ei0
      obtain ⟨sf, hsf, eb⟩ := ecBaseZero_spec M Cd Dd hDec mcap pkt sLvl sRest expB
        ansRev seenQB curCert curTree dLvl dRest hpL haL h1m
      simp only [evalCertTreeQueriesWord]
      have hstep : SB (evalCertTreeStepSB M lvl pCs pEvn pSub cCs kCs cEvn kEvn cSub kSub)
          st0 0 sf (3 + (Cd * (4 * mcap + 2) ^ Dd + 200 * mcap)) :=
        sb_seq2_0 ei0 eb
      have hbd0 : 3 + (Cd * (4 * mcap + 2) ^ Dd + 200 * mcap) ≤ (0 + 1) * stepK + 2 := by
        dsimp only [stepK, ecStepK]; omega
      by_cases hok : (curCert == [] && curTree == [] &&
          (decide (BinaryMachine.evaluate M.p_dec (pairPacket pkt ansRev.reverse)
            (bmClock M.cd M.kd (pairPacket pkt ansRev.reverse)) = some true) == expB)) = true
      · simp only [hok, ↓reduceIte] at hsf ⊢
        rcases hsf with ⟨hO, hSc, hdLv, hdRs, hF⟩
        exact ⟨sf, _, ⟨⟨dLvl, dRest, rfl, hF, hO, hSc, hdLv, hdRs⟩, hbd0⟩, sb_loop_exit hstep⟩
      · have hokf : (curCert == [] && curTree == [] &&
            (decide (BinaryMachine.evaluate M.p_dec (pairPacket pkt ansRev.reverse)
              (bmClock M.cd M.kd (pairPacket pkt ansRev.reverse)) = some true) == expB)) = false :=
          Bool.eq_false_iff.mpr hok
        simp only [hokf, Bool.false_eq_true, ↓reduceIte] at hsf ⊢
        exact ⟨sf, _, ⟨hsf, hbd0⟩, sb_loop_exit hstep⟩
  | succ rem ih =>
      intro ansRev seenQB curCert curTree dLvl dRest hpL hsLL hsRL hrem hsB hmL hcL hdL h1m stepK
      have haL : ansRev.length ≤ mcap := by omega
      have hsL : seenQB.length ≤ mcap := by
        have hq1 : ansRev.length ≤ M.queryCount pkt := by omega
        have hq2 : M.queryCount pkt * (4 * M.maxQueryLen pkt + 5) ≤
            M.queryCount pkt * (4 * M.maxQueryLen pkt + 6) :=
          Nat.mul_le_mul_left _ (by omega)
        have hq3 := Nat.mul_le_mul_right (4 * M.maxQueryLen pkt + 5) hq1
        omega
      have hmqL : M.maxQueryLen pkt ≤ mcap := by omega
      have haM : argL ≤ mcap := by omega
      have hqctL : curTree.length ≤ mcap := by omega
      let st0 := ecState pkt sLvl sRest expB ansRev seenQB (rem + 1) curCert curTree dLvl dRest
      have ei0 := sb_isNil ecRem st0
      have hR0 : st0 ecRem = true :: List.replicate rem true := by
        simp [st0, ecState, List.replicate_succ, Fin.ext_iff]
      rw [hR0] at ei0
      simp only [List.cons_ne_nil, beq_iff_eq, ↓reduceIte] at ei0
      let s0p := sbUpd st0 ecRem (List.replicate rem true)
      have hs0p_fn : s0p = ecState pkt sLvl sRest expB ansRev seenQB rem curCert curTree dLvl dRest := by
        funext r
        by_cases a1 : r = ecRem; · subst a1; simp [s0p, ecState, Fin.ext_iff]
        · simp [s0p, st0, ecState, a1]
      obtain ⟨s1, e1, h1s, h1n⟩ := sb_unpackPairTotal (k := 46) (pkt := ecCert) (rU := ecQC)
        (rV := ecCertTl) (rScr := ecScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        s0p (by rw [hs0p_fn]; simp [ecState, Fin.ext_iff])
        (by rw [hs0p_fn]; simp [ecState, Fin.ext_iff]) (by rw [hs0p_fn]; simp [ecState, Fin.ext_iff])
      rw [show s0p ecCert = curCert by rw [hs0p_fn]; simp [ecState, Fin.ext_iff]] at e1 h1s h1n
      simp only [evalCertTreeQueriesWord]
      cases huC : unpackPairProof curCert with
      | none =>
          rw [huC] at e1; rw [h1n huC] at e1
          let s1' := sbUpd s0p ecCert []
          have epf := sb_push ecFail true s1'
          rw [show s1' ecFail = [] by dsimp only [s1']; rw [sbUpd_ne _ (by decide), hs0p_fn]; simp [ecState,
            Fin.ext_iff]] at epf
          refine ⟨sbUpd s1' ecFail [true], _, ⟨by simp [sbUpd], ecStep_exit_bd rem stepK _ ?_⟩,
            sb_loop_exit (sb_seq2_1 ei0 (sb_ifPop_true hR0 (sb_seq2_1 e1 (sb_seq1 epf (sb_ret (0 : Fin 2) _)))))⟩
          exact ecStepK_bd_simple _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega)
      | some prC =>
          rcases prC with ⟨qCert, tlCert⟩
          have heqC := unpackPairProof_eq_pair' huC
          have hqcL : qCert.length ≤ mcap := by rw [heqC, pairPacket_length] at hcL; omega
          have htcL : tlCert.length ≤ mcap := by rw [heqC, pairPacket_length] at hcL; omega
          rw [huC] at e1; rw [h1s qCert tlCert huC] at e1
          let s1' := sbUpd (sbUpd (sbUpd s0p ecCert []) ecQC qCert) ecCertTl tlCert
          obtain ⟨s2, e2, h2s, h2n⟩ := sb_unpackPairTotal (k := 46) (pkt := ecTree) (rU := ecQT)
            (rV := ecTreeTl) (rScr := ecScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            s1' (by simp [s1', sbUpd, Fin.ext_iff, hs0p_fn, ecState])
            (by simp [s1', sbUpd, Fin.ext_iff, hs0p_fn, ecState])
            (by simp [s1', sbUpd, Fin.ext_iff, hs0p_fn, ecState])
          rw [show s1' ecTree = curTree by simp [s1', sbUpd, Fin.ext_iff, hs0p_fn, ecState]] at e2 h2s h2n
          cases huT : unpackPairProof curTree with
          | none =>
              rw [huT] at e2; rw [h2n huT] at e2
              let s2' := sbUpd s1' ecTree []
              have epf := sb_push ecFail true s2'
              rw [show s2' ecFail = [] by simp [s2', s1', sbUpd, Fin.ext_iff, hs0p_fn, ecState]] at epf
              refine ⟨sbUpd s2' ecFail [true], _, ⟨by simp [sbUpd], ecStep_exit_bd rem stepK _ ?_⟩,
                sb_loop_exit (sb_seq2_1 ei0 (sb_ifPop_true hR0
                  (sb_seq2_0 e1 (sb_seq2_1 e2 (sb_seq1 epf (sb_ret (0 : Fin 2) _))))))⟩
              exact ecStepK_bd_simple _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega)
          | some prT =>
              rcases prT with ⟨qTree, tlTree⟩
              have heqT := unpackPairProof_eq_pair' huT
              have hqtSum : 2 * qTree.length + tlTree.length + 1 = curTree.length := by
                rw [heqT, pairPacket_length]
              have hqtL : qTree.length ≤ mcap := by omega
              have httL : tlTree.length ≤ mcap := by omega
              rw [huT] at e2; rw [h2s qTree tlTree huT] at e2
              let s2' := sbUpd (sbUpd (sbUpd s1' ecTree []) ecQT qTree) ecTreeTl tlTree
              obtain ⟨s3, e3, h3s, h3n⟩ := sb_unpackPairTotal (k := 46) (pkt := ecQC) (rU := ecB)
                (rV := ecPay) (rScr := ecScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                s2' (by simp [s2', s1', sbUpd, Fin.ext_iff, hs0p_fn, ecState])
                (by simp [s2', s1', sbUpd, Fin.ext_iff, hs0p_fn, ecState])
                (by simp [s2', s1', sbUpd, Fin.ext_iff, hs0p_fn, ecState])
              rw [show s2' ecQC = qCert by simp [s2', s1', sbUpd, Fin.ext_iff]] at e3 h3s h3n
              cases huQ : unpackPairProof qCert with
              | none =>
                  rw [huQ] at e3; rw [h3n huQ] at e3
                  simp only [huQ]
                  let s3' := sbUpd s2' ecQC []
                  have epf := sb_push ecFail true s3'
                  rw [show s3' ecFail = [] by simp [s3', s2', s1', sbUpd, Fin.ext_iff, hs0p_fn, ecState]] at epf
                  refine ⟨sbUpd s3' ecFail [true], _, ⟨by simp [sbUpd], ecStep_exit_bd rem stepK _ ?_⟩,
                    sb_loop_exit (sb_seq2_1 ei0 (sb_ifPop_true hR0
                      (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_1 e3 (sb_seq1 epf (sb_ret (0 : Fin 2) _)))))))⟩
                  exact ecStepK_bd_simple _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega)
              | some prQ =>
                  simp only [huQ]
                  rcases prQ with ⟨bW, payC⟩
                  have heqQ := unpackPairProof_eq_pair' huQ
                  have hpayL : payC.length ≤ mcap := by rw [heqQ, pairPacket_length] at hqcL; omega
                  rw [huQ] at e3; rw [h3s bW payC huQ] at e3
                  let s3' := sbUpd (sbUpd (sbUpd s2' ecQC []) ecB bW) ecPay payC
                  have hs3'_B : s3' ecB = bW := by simp [s3', sbUpd, Fin.ext_iff]
                  have hs3'_afterClear : sbUpd s3' ecB [] =
                      ecBranchPreState pkt sLvl sRest expB ansRev seenQB rem tlCert qTree tlTree payC dLvl dRest := by
                    funext r
                    by_cases a1 : r = ecB; · subst a1; simp [ecBranchPreState, Fin.ext_iff]
                    by_cases a2 : r = ecPay; · subst a2; simp [s3', ecBranchPreState, Fin.ext_iff]
                    by_cases a3 : r = ecQC; · subst a3; simp [s3', s2', ecBranchPreState, Fin.ext_iff]
                    by_cases a4 : r = ecTreeTl; · subst a4; simp [s3', s2', ecBranchPreState, Fin.ext_iff]
                    by_cases a5 : r = ecQT; · subst a5; simp [s3', s2', ecBranchPreState, Fin.ext_iff]
                    by_cases a6 : r = ecTree; · subst a6; simp [s3', s2', ecBranchPreState, Fin.ext_iff]
                    by_cases a7 : r = ecCertTl; · subst a7; simp [s3', s2', s1', ecBranchPreState, Fin.ext_iff]
                    by_cases a8 : r = ecCert; · subst a8; simp [s3', s2', s1', ecBranchPreState, Fin.ext_iff]
                    have hrest : sbUpd s3' ecB [] r = s0p r := by
                      simp [s3', s2', s1', sbUpd_ne _ a1, sbUpd_ne _ a2, sbUpd_ne _ a3, sbUpd_ne _ a4,
                        sbUpd_ne _ a5, sbUpd_ne _ a6, sbUpd_ne _ a7, sbUpd_ne _ a8]
                    rw [hrest, hs0p_fn]
                    simp [ecState, ecBranchPreState, a2, a4, a5, a6, a7, a8]
                  have esT := sb_eqSingleton (k := 46) ecB true s3'; rw [hs3'_B] at esT
                  by_cases hBT : bW = [true]
                  · subst hBT; simp only [beq_self_eq_true, ↓reduceIte] at esT ⊢
                    exact evalCertTreeStep_true_aux M lvl subFn pCs pEvn pSub cCs kCs cEvn kEvn cSub kSub
                      Cd Dd Cq Dq Ccs Dcs Cevn Devn Cc Dc Csub Dsub hSubBd hBQ hCs hChk hSub mcap argL
                      pkt sLvl sRest expB rem ih ansRev seenQB curCert curTree dLvl dRest qCert tlCert
                      qTree tlTree payC hpL haL hsL hsB hmqL hsLL hsRL hrem hmL hpayL hqtL htcL httL hdL hqtSum
                      hcL hqcL haM h1m ei0 hR0 e1 e2 e3 esT hs3'_B rfl hs3'_afterClear
                  · have hBTf := beq_false_of_ne hBT
                    simp only [hBTf, Bool.false_eq_true, ↓reduceIte] at esT ⊢
                    have esF := sb_eqSingleton (k := 46) ecB false s3'; rw [hs3'_B] at esF
                    by_cases hBF : bW = [false]
                    · subst hBF; simp only [beq_self_eq_true, ↓reduceIte] at esF ⊢
                      exact evalCertTreeStep_false_aux M lvl subFn pCs pEvn pSub cCs kCs cEvn kEvn cSub kSub
                        Cd Dd Cq Dq Ccs Dcs Cevn Devn Cc Dc Csub Dsub hSubBd hBQ hCs hEvn hChk hSub mcap argL
                        pkt sLvl sRest expB rem ih ansRev seenQB curCert curTree dLvl dRest qCert tlCert
                        qTree tlTree payC hpL haL hsL hsB hmqL hsLL hsRL hrem hmL hpayL htcL httL hdL hqtSum
                        hcL hqcL haM h1m ei0 hR0 e1 e2 e3 esT esF hs3'_B rfl hs3'_afterClear
                    · have hBFf := beq_false_of_ne hBF
                      simp only [hBFf, Bool.false_eq_true, ↓reduceIte] at esF ⊢
                      have hbwL : bW.length ≤ mcap := by
                        rw [heqQ, pairPacket_length] at hqcL; omega
                      have ecBc := sb_clear ecB s3'; rw [hs3'_B] at ecBc
                      let s4 := sbUpd s3' ecB []
                      have epf := sb_push ecFail true s4
                      rw [show s4 ecFail = [] by
                        dsimp only [s4]
                        rw [sbUpd_ne _ (by decide), show s3' ecFail = [] by
                          simp [s3', s2', s1', sbUpd, Fin.ext_iff, hs0p_fn, ecState]]] at epf
                      refine ⟨sbUpd s4 ecFail [true], _, ⟨by simp [sbUpd], ecStep_exit_bd rem stepK _ ?_⟩,
                        sb_loop_exit (sb_seq2_1 ei0 (sb_ifPop_true hR0 (sb_seq2_0 e1 (sb_seq2_0 e2
                          (sb_seq2_0 e3 (sb_seq2_1 esT (sb_seq2_1 esF (sb_seq1 ecBc
                            (sb_seq1 epf (sb_ret (0 : Fin 2) _))))))))))⟩
                      exact ecStepK_bd_simple _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by omega)

end CertTreeStepRegisters

end PNP.UniformOUHLooseCertStep
