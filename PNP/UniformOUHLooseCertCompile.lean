import PNP.UniformOUHLooseCertStep

/-!
# Uniform Clocked `evalCertTree` Outer Compiler (`§5`)

This module compiles the top-level tower-evaluation functions `evalCertTreeStepFn` and
`evalCertTreeFn p₀ ct₀ kt₀ M tower` to clocked word-oracle `BinaryMachine.Program`s by
wrapping the loop specification `evalCertTreeStep_spec` from
`PNP.UniformOUHLooseCertStep`.
-/

namespace PNP.UniformOUHLooseCertCompile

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
open PNP.UniformOUHLooseCertStep

section CertTreeCompile

private lemma evalCertTreeQueriesWord_len_le
    (M : ClockedOracleMachine) (lvl : OUPTowerLevel)
    {subFn : Word → Option Word} (hBd : EvalSubResBounded subFn)
    (S_lvl pkt : Word) (expected : Bool) (sRest : Word) :
    ∀ (rem : Nat) (ansRev seenQB curCert curTree dLvl dRest w : Word),
      evalCertTreeQueriesWord M lvl subFn S_lvl pkt expected sRest
        rem ansRev seenQB curCert curTree dLvl dRest = some w →
      w.length ≤ (pairPacket dLvl dRest).length + curTree.length := by
  intro rem
  induction rem with
  | zero =>
      intro ansRev seenQB curCert curTree dLvl dRest w hw
      simp only [evalCertTreeQueriesWord] at hw
      split_ifs at hw
      cases hw; omega
  | succ rem ih =>
      intro ansRev seenQB curCert curTree dLvl dRest w hw
      simp only [evalCertTreeQueriesWord] at hw
      cases huC : unpackPairProof curCert with
      | none => simp [huC] at hw
      | some prC =>
          rcases prC with ⟨qCert, tlCert⟩
          cases huT : unpackPairProof curTree with
          | none => simp [huC, huT] at hw
          | some prT =>
              rcases prT with ⟨qTree, tlTree⟩
              have heqT := unpackPairProof_eq_pair' huT
              have hTlen : 2 * qTree.length + tlTree.length + 1 = curTree.length := by
                rw [heqT, pairPacket_length]
              simp only [huC, huT] at hw
              cases huQ : unpackPairProof qCert with
              | none => simp [huQ] at hw
              | some prQ =>
                  rcases prQ with ⟨bWord, payC⟩
                  simp only [huQ] at hw
                  by_cases hbT : bWord == [true]
                  · simp only [hbT, ↓reduceIte] at hw
                    cases huP : unpackPairProof payC with
                    | none => simp [huP] at hw
                    | some prP =>
                        rcases prP with ⟨w', subC⟩
                        cases huQT : unpackPairProof qTree with
                        | none => simp [huP, huQT] at hw
                        | some prQT =>
                            rcases prQT with ⟨subT, padT⟩
                            have heqQT := unpackPairProof_eq_pair' huQT
                            have hQTlen : 2 * subT.length + padT.length + 1 = qTree.length := by
                              rw [heqQT, pairPacket_length]
                            simp only [huP, huQT] at hw
                            split_ifs at hw
                            cases hs : subFn _ with
                            | none => rw [hs] at hw; cases hw
                            | some nextDRest =>
                                rw [hs] at hw
                                have hsb := hBd sRest dRest (pairPacket _ w') [true] subC subT nextDRest hs
                                have hrec := ih _ _ tlCert tlTree dLvl nextDRest w hw
                                simp only [pairPacket_length] at hrec ⊢; omega
                  · simp only [hbT, Bool.false_eq_true, ↓reduceIte] at hw
                    by_cases hbF : bWord == [false]
                    · simp only [hbF, ↓reduceIte] at hw
                      split_ifs at hw
                      cases huQT : unpackPairProof qTree with
                      | none => simp [huQT] at hw
                      | some prQT =>
                          rcases prQT with ⟨negT, posSlot⟩
                          have heqQT := unpackPairProof_eq_pair' huQT
                          have hQTlen : 2 * negT.length + posSlot.length + 1 = qTree.length := by
                            rw [heqQT, pairPacket_length]
                          simp only [huQT] at hw
                          cases hn : evalNegWordLoop lvl.cw lvl.kw subFn sRest _ dRest S_lvl payC negT with
                          | none => rw [hn] at hw; cases hw
                          | some midDRest =>
                              rw [hn] at hw
                              have hneg := evalNegWordLoop_len_le hBd sRest _ S_lvl payC negT dRest midDRest hn
                              split_ifs at hw
                              · have hrec := ih _ _ tlCert tlTree dLvl midDRest w hw
                                simp only [pairPacket_length] at hrec ⊢; omega
                              · cases huPS : unpackPairProof posSlot with
                                | none => simp [huPS] at hw
                                | some prPS =>
                                    rcases prPS with ⟨tag, posPay⟩
                                    have heqPS := unpackPairProof_eq_pair' huPS
                                    have hPSlen : 2 * tag.length + posPay.length + 1 = posSlot.length := by
                                      rw [heqPS, pairPacket_length]
                                    simp only [huPS] at hw
                                    split_ifs at hw
                                    cases huPP : unpackPairProof posPay with
                                    | none => simp [huPP] at hw
                                    | some prPP =>
                                        rcases prPP with ⟨posW, posCT⟩
                                        have heqPP := unpackPairProof_eq_pair' huPP
                                        have hPPlen : 2 * posW.length + posCT.length + 1 = posPay.length := by
                                          rw [heqPP, pairPacket_length]
                                        simp only [huPP] at hw
                                        cases huPC : unpackPairProof posCT with
                                        | none => simp [huPC] at hw
                                        | some prPC =>
                                            rcases prPC with ⟨posC, posT⟩
                                            have heqPC := unpackPairProof_eq_pair' huPC
                                            have hPClen : 2 * posC.length + posT.length + 1 = posCT.length := by
                                              rw [heqPC, pairPacket_length]
                                            simp only [huPC] at hw
                                            split_ifs at hw
                                            cases hs : subFn _ with
                                            | none => rw [hs] at hw; cases hw
                                            | some finDRest =>
                                                rw [hs] at hw
                                                have hsb := hBd sRest midDRest (pairPacket _ posW)
                                                  [true] posC posT finDRest hs
                                                have hrec := ih _ _ tlCert tlTree
                                                  (pairPacket posW dLvl) finDRest w hw
                                                simp only [pairPacket_length] at hrec ⊢; omega
                    · simp [hbF] at hw

private def evalCertTreeStepFn (M : ClockedOracleMachine) (lvl : OUPTowerLevel)
    (subFn : Word → Option Word) (arg : Word) : Option Word :=
  match unpackPairProof arg with
  | some (sd, qepct) =>
      match unpackPairProof sd, unpackPairProof qepct with
      | some (sEnc, dEnc), some (pkt, epct) =>
          match unpackPairProof sEnc, unpackPairProof dEnc, unpackPairProof epct with
          | some (S_lvl, sRest), some (dLvl, dRest), some (expW, ct) =>
              match unpackPairProof ct with
              | some (cert, tree) =>
                  if expW == [true] then
                    evalCertTreeQueriesWord M lvl subFn S_lvl pkt true sRest
                      (M.queryCount pkt) [] [] cert tree dLvl dRest
                  else if expW == [false] then
                    evalCertTreeQueriesWord M lvl subFn S_lvl pkt false sRest
                      (M.queryCount pkt) [] [] cert tree dLvl dRest
                  else none
              | none => none
          | _, _, _ => none
      | _, _ => none
  | none => none

private def evalCertTreeStepOuterSB (M : ClockedOracleMachine) (lvl : OUPTowerLevel)
    (pCs pEvn pSub : BinaryMachine.Program) (cCs kCs cEvn kEvn cSub kSub : Nat) : StackBlock 46 2 :=
  let runCase : StackBlock 46 2 :=
    sbSeq1 (sbSeq1 (.push ecU1 true)
      (sbSeq1 (sbPushLenOnes 46 ecPkt ecU1 ecScr)
        (sbSeq1 (sbUnaryPowConst 46 M.kQ ecU1 ecU2 ecU3 ecScr)
          (sbSeq1 (sbUnaryScaleConst 46 M.cQ ecU2 ecRem ecScr)
            (sbSeq1 (sbClear 46 ecU1) (sbClear 46 ecU2))))))
      (sbSeq1 (.loop (evalCertTreeStepSB M lvl pCs pEvn pSub cCs kCs cEvn kEvn cSub kSub))
        (sbSeq2 (sbIsNil 46 ecFail)
          (sbSeq1 (sbPackPair 46 ecDLvl ecDRest ecOut ecScr) (sbRet 0))
          (sbRet 1)))
  sbSeq2 (sbUnpackPairTotal 46 ecPkt ecU1 ecU2 ecScr)
    (sbSeq2 (sbUnpackPairTotal 46 ecU1 ecU3 ecU4 ecScr)
      (sbSeq2 (sbUnpackPairTotal 46 ecU2 ecPkt ecU1 ecScr)
        (sbSeq2 (sbUnpackPairTotal 46 ecU3 ecSLvl ecSRest ecScr)
          (sbSeq2 (sbUnpackPairTotal 46 ecU4 ecDLvl ecDRest ecScr)
            (sbSeq2 (sbUnpackPairTotal 46 ecU1 ecExp ecU2 ecScr)
              (sbSeq2 (sbUnpackPairTotal 46 ecU2 ecCert ecTree ecScr)
                (sbSeq2 (sbEqSingleton 46 ecExp true) runCase
                  (sbSeq2 (sbEqSingleton 46 ecExp false) runCase (sbRet 1)))
                (sbRet 1))
              (sbRet 1))
            (sbRet 1))
          (sbRet 1))
        (sbRet 1))
      (sbRet 1))
    (sbRet 1)

private def ecOuterCm (M : ClockedOracleMachine) : Nat :=
  (M.cQ + 1) * (4 * M.cL + 6) + M.cQ + M.cL + 4

private def ecOuterDm (M : ClockedOracleMachine) : Nat :=
  M.kQ + M.kL + 1

private def ecOuterDdeg (Dd Dq Dcs Devn Dc Dsub : Nat) : Nat :=
  max (max (max Dd Dq) (max Dcs Devn)) (max (max Dc Dsub) 1)

private def ecOuterDtot (M : ClockedOracleMachine) (Dd Dq Dcs Devn Dc Dsub : Nat) : Nat :=
  ecOuterDm M * ecOuterDdeg Dd Dq Dcs Devn Dc Dsub + ecOuterDm M + M.kQ + 3

private def ecOuterCstep (M : ClockedOracleMachine)
    (Cd Dd Cq Dq Ccs Dcs Cevn Devn Cc Dc Csub Dsub : Nat) : Nat :=
  let Cm := ecOuterCm M
  let Kmc := Cm + 2
  Cd * (4 * Kmc) ^ Dd +
    (Cq * (2 * Kmc) ^ Dq + Ccs * (8 * Kmc) ^ Dcs + 300 * Cm) +
    Cevn * (16 * Kmc) ^ Devn + Cc * (4 * Kmc) ^ Dc + Csub * (16 * Kmc) ^ Dsub + 5000 * Cm

private def ecOuterCtot (M : ClockedOracleMachine)
    (Cd Dd Cq Dq Ccs Dcs Cevn Devn Cc Dc Csub Dsub : Nat) : Nat :=
  (M.cQ + 1) * ecOuterCstep M Cd Dd Cq Dq Ccs Dcs Cevn Devn Cc Dc Csub Dsub +
    (M.kQ + 1) * 30 + M.cQ * 20 + 2000

private lemma ecOuter_fin {A rCost lCost tailCost mK mC qB tgt : Nat}
    (hr : rCost ≤ mK) (hl : lCost ≤ qB) (ht : tailCost ≤ 21 * A + 25)
    (hq : qB + (21 * A + 25) ≤ mC) (hs : mK + mC ≤ tgt) :
    rCost + (lCost + tailCost) ≤ tgt := by
  omega

private lemma ecOuter_wrap8 {b1 b2 b3 b4 b5 b6 b7 b8 bound full : Nat}
    (h1 : b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 ≤ bound) (h2 : bound ≤ full) :
    b1 + (b2 + (b3 + (b4 + (b5 + (b6 + (b7 + (b8 + (full - bound)))))))) ≤ full := by
  omega

private lemma ecOuter_wrap9 {b1 b2 b3 b4 b5 b6 b7 b8 b9 bound full : Nat}
    (h1 : b1 + b2 + b3 + b4 + b5 + b6 + b7 + b8 + b9 ≤ bound) (h2 : bound ≤ full) :
    b1 + (b2 + (b3 + (b4 + (b5 + (b6 + (b7 + (b8 + b9))))))) ≤ full := by
  omega

private lemma ecOuter_runCase (M : ClockedOracleMachine) (lvl : OUPTowerLevel)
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
      st ecSubOut = [] → st ecSubIdx = [] → st ecSubTmp = [] → st ecSubCall = [] → st ecScr = [] →
      match checkSeenQBFn (st ecSubArg) with
      | none => SB (sbCallWordFn 34 pCs cCs kCs ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 1 st (Ccs * ((st ecSubArg).length + 2) ^ Dcs)
      | some w => SB (sbCallWordFn 34 pCs cCs kCs ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 0 (sbUpd st ecSubOut w) (Ccs * ((st ecSubArg).length + 2) ^ Dcs))
    (hEvn : ∀ (st : SBState 46), (∀ r : Fin 46, r.val < 12 → st r = []) →
      st ecSubOut = [] → st ecSubIdx = [] → st ecSubTmp = [] → st ecSubCall = [] → st ecScr = [] →
      match evalNegFn lvl.cw lvl.kw subFn (st ecSubArg) with
      | none => SB (sbCallWordFn 34 pEvn cEvn kEvn ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 1 st (Cevn * ((st ecSubArg).length + 2) ^ Devn)
      | some w => SB (sbCallWordFn 34 pEvn cEvn kEvn ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 0 (sbUpd st ecSubOut w) (Cevn * ((st ecSubArg).length + 2) ^ Devn))
    (hChk : ∀ (st : SBState 46),
      st ecU1 = [] → st ecU2 = [] → st ecU3 = [] → st ecU4 = [] → st ecScr = [] → st ecScr2 = [] →
      SB (sbCheckPolyLen true 46 lvl.cw lvl.kw ecQ ecW ecU1 ecU2 ecU3 ecU4 ecScr ecScr2) st
        (if decide ((st ecW).length ≤ lvl.cw * ((st ecQ).length + 1) ^ lvl.kw) then 0 else 1)
        st (Cc * ((st ecQ).length + (st ecW).length + 2) ^ Dc))
    (hSubCb : ∀ (st : SBState 46), (∀ r : Fin 46, r.val < 12 → st r = []) →
      st ecSubOut = [] → st ecSubIdx = [] → st ecSubTmp = [] → st ecSubCall = [] → st ecScr = [] →
      match subFn (st ecSubArg) with
      | none => SB (sbCallWordFn 34 pSub cSub kSub ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 1 st (Csub * ((st ecSubArg).length + 2) ^ Dsub)
      | some w => SB (sbCallWordFn 34 pSub cSub kSub ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 0 (sbUpd st ecSubOut w) (Csub * ((st ecSubArg).length + 2) ^ Dsub))
    (arg pkt S_lvl sRest dLvl dRest cert tree : Word) (expB : Bool)
    (hpkt_le : pkt.length ≤ arg.length) (hsL_le : S_lvl.length ≤ arg.length)
    (hsR_le : sRest.length ≤ arg.length) (hc_le : cert.length ≤ arg.length)
    (harg_d : (pairPacket dLvl dRest).length + tree.length ≤ arg.length)
    (s7' : SBState 46)
    (hs7'_eq : s7' = fun r : Fin 46 =>
      if r = ecPkt then pkt else if r = ecSLvl then S_lvl
      else if r = ecSRest then sRest else if r = ecExp then [expB]
      else if r = ecCert then cert else if r = ecTree then tree
      else if r = ecDLvl then dLvl else if r = ecDRest then dRest else []) :
    let A := arg.length + 2
    let Ctot := ecOuterCtot M Cd Dd Cq Dq Ccs Dcs Cevn Devn Cc Dc Csub Dsub
    let Dtot := ecOuterDtot M Dd Dq Dcs Devn Dc Dsub
    ∃ st',
      SB (sbSeq1 (sbSeq1 (.push ecU1 true)
            (sbSeq1 (sbPushLenOnes 46 ecPkt ecU1 ecScr)
              (sbSeq1 (sbUnaryPowConst 46 M.kQ ecU1 ecU2 ecU3 ecScr)
                (sbSeq1 (sbUnaryScaleConst 46 M.cQ ecU2 ecRem ecScr)
                  (sbSeq1 (sbClear 46 ecU1) (sbClear 46 ecU2))))))
            (sbSeq1 (.loop (evalCertTreeStepSB M lvl pCs pEvn pSub cCs kCs cEvn kEvn cSub kSub))
              (sbSeq2 (sbIsNil 46 ecFail)
                (sbSeq1 (sbPackPair 46 ecDLvl ecDRest ecOut ecScr) (sbRet (0 : Fin 2)))
                (sbRet (1 : Fin 2)))))
          s7'
          (if (evalCertTreeQueriesWord M lvl subFn S_lvl pkt expB sRest
              (M.queryCount pkt) [] [] cert tree dLvl dRest).isSome
           then (0 : Fin 2) else 1)
          st' (Ctot * A ^ Dtot - 500 * A) ∧
      (∀ w, evalCertTreeQueriesWord M lvl subFn S_lvl pkt expB sRest
          (M.queryCount pkt) [] [] cert tree dLvl dRest = some w →
        st' ⟨13, by omega⟩ = w) := by
  intro A Ctot Dtot
  have hA1 : 1 ≤ A := by dsimp [A]; omega
  have hAD : A ≤ A ^ Dtot := by
    simpa using Nat.pow_le_pow_right hA1 (show 1 ≤ Dtot by dsimp [Dtot, ecOuterDtot]; omega)
  have h1D : 1 ≤ A ^ Dtot := Nat.one_le_pow _ _ hA1
  let Cm := ecOuterCm M
  let Dm := ecOuterDm M
  let Ddeg := ecOuterDdeg Dd Dq Dcs Devn Dc Dsub
  let Kmc := Cm + 2
  let Cstep := ecOuterCstep M Cd Dd Cq Dq Ccs Dcs Cevn Devn Cc Dc Csub Dsub
  have epu1 := sb_push ecU1 true s7'
  rw [show s7' ecU1 = [] by rw [hs7'_eq]; simp [Fin.ext_iff]] at epu1
  let sa := sbUpd s7' ecU1 [true]
  have eplo := sb_pushLenOnes (k := 46) (src := ecPkt) (dst := ecU1) (scr := ecScr)
    (by decide) (by decide) (by decide) sa (by simp [sa, hs7'_eq, Fin.ext_iff])
  rw [show sa ecPkt = pkt by simp [sa, hs7'_eq, Fin.ext_iff],
      show sa ecU1 = [true] by simp [sa],
      show List.replicate pkt.length true ++ [true] = List.replicate (pkt.length + 1) true by
        rw [show [true] = List.replicate 1 true from rfl, ← List.replicate_add]] at eplo
  let sb := sbUpd sa ecU1 (List.replicate (pkt.length + 1) true)
  have eup := sb_unaryPowConst (k := 46) M.kQ (rN := ecU1) (rOut := ecU2)
    (scr1 := ecU3) (scr2 := ecScr) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) sb
    (by simp [sb, sa, hs7'_eq, Fin.ext_iff]) (by simp [sb, sa, hs7'_eq, Fin.ext_iff])
    (by simp [sb, sa, hs7'_eq, Fin.ext_iff]) (by simp [sb])
  rw [show (sb ecU1).length = pkt.length + 1 by simp [sb]] at eup
  let sc := sbUpd sb ecU2 (List.replicate ((pkt.length + 1) ^ M.kQ) true)
  have eus := sb_unaryScaleConst (k := 46) M.cQ (rN := ecU2) (rOut := ecRem)
    (scr := ecScr) (by decide) (by decide) (by decide) sc
    (by simp [sc, sb, sa, hs7'_eq, Fin.ext_iff])
  rw [show (sc ecU2).length = (pkt.length + 1) ^ M.kQ by simp [sc],
      show sc ecRem = [] by simp [sc, sb, sa, hs7'_eq, Fin.ext_iff], List.append_nil] at eus
  let sdSt := sbUpd sc ecRem (List.replicate (M.queryCount pkt) true)
  have ecU1d := sb_clear ecU1 sdSt
  rw [show sdSt ecU1 = List.replicate (pkt.length + 1) true by simp [sdSt, sc, sb, Fin.ext_iff]] at ecU1d
  let se := sbUpd sdSt ecU1 []
  have ecU2e := sb_clear ecU2 se
  rw [show se ecU2 = List.replicate ((pkt.length + 1) ^ M.kQ) true by simp [se, sdSt, sc, Fin.ext_iff]] at ecU2e
  let sf0 := sbUpd se ecU2 []
  have hsf0 : sf0 = ecState pkt S_lvl sRest expB [] [] (M.queryCount pkt) cert tree dLvl dRest := by
    funext r
    by_cases r1 : r = ecU2; · subst r1; simp [sf0, ecState, Fin.ext_iff]
    by_cases r2 : r = ecU1; · subst r2; simp [sf0, se, ecState, Fin.ext_iff]
    by_cases r3 : r = ecRem; · subst r3; simp [sf0, se, sdSt, ecState, Fin.ext_iff]
    simp [sf0, se, sdSt, sc, sb, sa, sbUpd_ne _ r1, sbUpd_ne _ r2, hs7'_eq, ecState, r3]
    by_cases r4 : r = ecPkt; · subst r4; simp
    by_cases r5 : r = ecSLvl; · subst r5; simp
    by_cases r6 : r = ecSRest; · subst r6; simp
    by_cases r7 : r = ecExp; · subst r7; simp
    by_cases r8 : r = ecCert; · subst r8; simp
    by_cases r9 : r = ecTree; · subst r9; simp
    by_cases r10 : r = ecDLvl; · subst r10; simp
    by_cases r11 : r = ecDRest; · subst r11; simp
    simp [r4, r5, r6, r7, r8, r9, r10, r11]
  let mcap := ecMcap M pkt arg.length
  have hpA : pkt.length + 1 ≤ A := by dsimp [A]; omega
  have hQbd : M.queryCount pkt ≤ M.cQ * A ^ M.kQ := by
    rw [ClockedOracleMachine.queryCount]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpA M.kQ)
  have hLbd : M.maxQueryLen pkt ≤ M.cL * A ^ M.kL := by
    rw [ClockedOracleMachine.maxQueryLen]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpA M.kL)
  have hmcap_bd : mcap ≤ Cm * A ^ Dm := by
    have h4L : 4 * M.maxQueryLen pkt + 6 ≤ (4 * M.cL + 6) * A ^ M.kL := by
      have h1Lk : 1 ≤ A ^ M.kL := Nat.one_le_pow _ _ hA1
      linarith
    have hprod : M.queryCount pkt * (4 * M.maxQueryLen pkt + 6) ≤
        M.cQ * (4 * M.cL + 6) * A ^ (M.kQ + M.kL) := by
      rw [Nat.pow_add]
      have h := Nat.mul_le_mul hQbd h4L
      linarith [show M.cQ * A ^ M.kQ * ((4 * M.cL + 6) * A ^ M.kL) =
        M.cQ * (4 * M.cL + 6) * (A ^ M.kQ * A ^ M.kL) by ring]
    have hpow1 : A ^ (M.kQ + M.kL) ≤ A ^ Dm :=
      Nat.pow_le_pow_right hA1 (by dsimp [Dm, ecOuterDm]; omega)
    have hpow2 : A ^ M.kQ ≤ A ^ Dm :=
      Nat.pow_le_pow_right hA1 (by dsimp [Dm, ecOuterDm]; omega)
    have hpow3 : A ^ M.kL ≤ A ^ Dm :=
      Nat.pow_le_pow_right hA1 (by dsimp [Dm, ecOuterDm]; omega)
    have hpow4 : A ≤ A ^ Dm := by
      simpa using Nat.pow_le_pow_right hA1 (by dsimp [Dm, ecOuterDm]; omega : 1 ≤ Dm)
    have h1 : M.queryCount pkt * (4 * M.maxQueryLen pkt + 6) ≤ M.cQ * (4 * M.cL + 6) * A ^ Dm :=
      le_trans hprod (Nat.mul_le_mul_left _ hpow1)
    have h2 : M.queryCount pkt ≤ M.cQ * A ^ Dm :=
      le_trans hQbd (Nat.mul_le_mul_left _ hpow2)
    have h3 : M.maxQueryLen pkt ≤ M.cL * A ^ Dm :=
      le_trans hLbd (Nat.mul_le_mul_left _ hpow3)
    have h4 : arg.length + 2 ≤ 2 * A ^ Dm := by dsimp [A] at hpow4 ⊢; omega
    have hCm : Cm * A ^ Dm = M.cQ * (4 * M.cL + 6) * A ^ Dm +
        (4 * M.cL + 6) * A ^ Dm + M.cQ * A ^ Dm + M.cL * A ^ Dm + 4 * A ^ Dm := by
      dsimp only [Cm, ecOuterCm]; ring
    have h1m : 1 ≤ A ^ Dm := Nat.one_le_pow _ _ hA1
    dsimp only [mcap, ecMcap]
    linarith
  have hstepK_bd : ecStepK mcap Cd Dd Cq Dq Ccs Dcs Cevn Devn Cc Dc Csub Dsub ≤
      Cstep * A ^ (Dm * Ddeg) := by
    have hm_plus : mcap + 2 ≤ Kmc * A ^ Dm := by
      have h1m : 1 ≤ A ^ Dm := Nat.one_le_pow _ _ hA1
      rw [show Kmc * A ^ Dm = Cm * A ^ Dm + 2 * A ^ Dm by dsimp only [Kmc]; ring]
      omega
    have hm4 : 4 * mcap + 2 ≤ 4 * Kmc * A ^ Dm := by
      have h1m : 1 ≤ A ^ Dm := Nat.one_le_pow _ _ hA1
      have hm4' : 4 * mcap + 2 ≤ 4 * (mcap + 2) := by omega
      simpa [Nat.mul_assoc] using le_trans hm4' (Nat.mul_le_mul_left 4 hm_plus)
    have hm2 : 2 * (mcap + 2) ≤ 2 * Kmc * A ^ Dm := by
      simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hm_plus
    have hm8 : 8 * (mcap + 2) ≤ 8 * Kmc * A ^ Dm := by
      simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 8 hm_plus
    have hm16 : 16 * (mcap + 2) ≤ 16 * Kmc * A ^ Dm := by
      simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 16 hm_plus
    have h4m : 4 * (mcap + 2) ≤ 4 * Kmc * A ^ Dm := by
      simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 4 hm_plus
    have liftPow : ∀ (B K E : Nat), B ≤ K * A ^ Dm → E ≤ Ddeg →
        B ^ E ≤ K ^ E * A ^ (Dm * Ddeg) := fun B K E hB hE => by
      have h1 : B ^ E ≤ (K * A ^ Dm) ^ E := Nat.pow_le_pow_left hB E
      rw [Nat.mul_pow, ← Nat.pow_mul] at h1
      exact le_trans h1 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hA1
        (Nat.mul_le_mul_left Dm hE)))
    have hb1 := Nat.mul_le_mul_left Cd
      (liftPow _ (4 * Kmc) Dd hm4
        (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))))
    have h2p := liftPow _ (2 * Kmc) Dq hm2
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
    rw [Nat.mul_pow] at h2p
    have hb2 : Cq * 2 ^ Dq * (mcap + 2) ^ Dq ≤ Cq * (2 * Kmc) ^ Dq * A ^ (Dm * Ddeg) := by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left Cq h2p
    have h3p := liftPow _ (8 * Kmc) Dcs hm8
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
    rw [Nat.mul_pow] at h3p
    have hb3 : Ccs * 8 ^ Dcs * (mcap + 2) ^ Dcs ≤ Ccs * (8 * Kmc) ^ Dcs * A ^ (Dm * Ddeg) := by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left Ccs h3p
    have h4p := liftPow _ (16 * Kmc) Devn hm16
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
    rw [Nat.mul_pow] at h4p
    have hb4 : Cevn * 16 ^ Devn * (mcap + 2) ^ Devn ≤
        Cevn * (16 * Kmc) ^ Devn * A ^ (Dm * Ddeg) := by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left Cevn h4p
    have h5p := liftPow _ (4 * Kmc) Dc h4m
      (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
    rw [Nat.mul_pow] at h5p
    have hb5 : Cc * 4 ^ Dc * (mcap + 2) ^ Dc ≤ Cc * (4 * Kmc) ^ Dc * A ^ (Dm * Ddeg) := by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left Cc h5p
    have h6p := liftPow _ (16 * Kmc) Dsub hm16
      (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _)))
    rw [Nat.mul_pow] at h6p
    have hb6 : Csub * 16 ^ Dsub * (mcap + 2) ^ Dsub ≤
        Csub * (16 * Kmc) ^ Dsub * A ^ (Dm * Ddeg) := by
      simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left Csub h6p
    have hm_ddeg : mcap ≤ Cm * A ^ (Dm * Ddeg) :=
      le_trans hmcap_bd (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hA1
        (Nat.le_mul_of_pos_right _ (by dsimp [Ddeg, ecOuterDdeg]; omega))))
    have hCstep_eq : Cstep * A ^ (Dm * Ddeg) =
        Cd * ((4 * Kmc) ^ Dd * A ^ (Dm * Ddeg)) +
          (Cq * (2 * Kmc) ^ Dq * A ^ (Dm * Ddeg) +
            Ccs * (8 * Kmc) ^ Dcs * A ^ (Dm * Ddeg) + 300 * (Cm * A ^ (Dm * Ddeg))) +
          Cevn * (16 * Kmc) ^ Devn * A ^ (Dm * Ddeg) + Cc * (4 * Kmc) ^ Dc * A ^ (Dm * Ddeg) +
          Csub * (16 * Kmc) ^ Dsub * A ^ (Dm * Ddeg) + 5000 * (Cm * A ^ (Dm * Ddeg)) := by
      dsimp only [Cstep, ecOuterCstep]; ring
    dsimp only [ecStepK]
    linarith
  obtain ⟨sf, bd_lp, hlp_res, elp⟩ := evalCertTreeStep_spec M lvl subFn
    pCs pEvn pSub cCs kCs cEvn kEvn cSub kSub Cd Dd Cq Dq Ccs Dcs Cevn Devn Cc Dc Csub Dsub
    hSubBd hDec hBQ hCs hEvn hChk hSubCb mcap arg.length pkt S_lvl sRest expB
    (M.queryCount pkt) [] [] cert tree dLvl dRest
    (by dsimp [mcap, ecMcap]; omega) (by dsimp [mcap, ecMcap]; omega)
    (by dsimp [mcap, ecMcap]; omega) (by simp) (by simp)
    (by dsimp [mcap, ecMcap]; omega) (by dsimp [mcap, ecMcap]; omega)
    harg_d (by dsimp [mcap, ecMcap]; omega)
  rw [← hsf0] at elp
  have hrem_bd : 1 + (7 * pkt.length + 7 +
      ((M.kQ + 1) * ((pkt.length + 1) ^ M.kQ * (7 * (pkt.length + 1) + 14) + 5) +
      (M.cQ * (7 * (pkt.length + 1) ^ M.kQ + 7) + 1 +
      (2 * (pkt.length + 1) + 2 + (2 * (pkt.length + 1) ^ M.kQ + 2))))) ≤
      ((M.kQ + 1) * 30 + M.cQ * 20 + 200) * A ^ Dtot := by
    have hpkQ : (pkt.length + 1) ^ M.kQ ≤ A ^ M.kQ := Nat.pow_le_pow_left hpA M.kQ
    have h21 : (pkt.length + 1) ^ M.kQ * (7 * (pkt.length + 1) + 14) + 5 ≤ 26 * A ^ (M.kQ + 1) := by
      have h1 : 7 * (pkt.length + 1) + 14 ≤ 21 * A := by dsimp [A]; omega
      have h2 : (pkt.length + 1) ^ M.kQ * (7 * (pkt.length + 1) + 14) ≤ A ^ M.kQ * (21 * A) :=
        Nat.mul_le_mul hpkQ h1
      have h3 : A ^ M.kQ * (21 * A) = 21 * A ^ (M.kQ + 1) := by rw [Nat.pow_succ]; ring
      have h4 : 5 ≤ 5 * A ^ (M.kQ + 1) := by have := Nat.one_le_pow (M.kQ + 1) A hA1; omega
      linarith
    have hpowM : A ^ (M.kQ + 1) ≤ A ^ Dtot :=
      Nat.pow_le_pow_right hA1 (by dsimp [Dtot, ecOuterDtot, ecOuterDm]; omega)
    have hpowQ : A ^ M.kQ ≤ A ^ Dtot :=
      Nat.pow_le_pow_right hA1 (by dsimp [Dtot, ecOuterDtot, ecOuterDm]; omega)
    have hmulK := Nat.mul_le_mul_left (M.kQ + 1) (le_trans h21 (Nat.mul_le_mul_left 26 hpowM))
    have hmK' : (M.kQ + 1) * ((pkt.length + 1) ^ M.kQ * (7 * (pkt.length + 1) + 14) + 5) ≤
        (M.kQ + 1) * 26 * A ^ Dtot := by
      linarith [hmulK, show (M.kQ + 1) * (26 * A ^ Dtot) = (M.kQ + 1) * 26 * A ^ Dtot by ring]
    have hmC : M.cQ * (7 * (pkt.length + 1) ^ M.kQ + 7) ≤ M.cQ * 14 * A ^ Dtot := by
      have h7 : 7 * (pkt.length + 1) ^ M.kQ ≤ 7 * A ^ Dtot :=
        Nat.mul_le_mul_left 7 (le_trans hpkQ hpowQ)
      have h1 : 7 * (pkt.length + 1) ^ M.kQ + 7 ≤ 14 * A ^ Dtot := by omega
      have h2 := Nat.mul_le_mul_left M.cQ h1
      linarith [show M.cQ * (14 * A ^ Dtot) = M.cQ * 14 * A ^ Dtot by ring]
    have h1p : 1 ≤ A ^ Dtot := h1D
    have hAp : A ≤ A ^ Dtot := hAD
    have h2Q : 2 * (pkt.length + 1) ^ M.kQ ≤ 2 * A ^ Dtot :=
      Nat.mul_le_mul_left 2 (le_trans hpkQ hpowQ)
    have hK30 : (M.kQ + 1) * 26 * A ^ Dtot ≤ (M.kQ + 1) * 30 * A ^ Dtot :=
      Nat.mul_le_mul_right _ (by omega)
    have hC20 : M.cQ * 14 * A ^ Dtot ≤ M.cQ * 20 * A ^ Dtot :=
      Nat.mul_le_mul_right _ (by omega)
    have hR_eq : ((M.kQ + 1) * 30 + M.cQ * 20 + 200) * A ^ Dtot =
        (M.kQ + 1) * 30 * A ^ Dtot + M.cQ * 20 * A ^ Dtot + 200 * A ^ Dtot := by ring
    dsimp only [A] at hpA h1p hAp h2Q hK30 hC20 hR_eq hmK' hmC ⊢
    linarith
  have hlp_tot : (M.queryCount pkt + 1) *
      ecStepK mcap Cd Dd Cq Dq Ccs Dcs Cevn Devn Cc Dc Csub Dsub + 2 + (21 * A + 25) ≤
      ((M.cQ + 1) * Cstep + 500) * A ^ Dtot := by
    have hq1 : M.queryCount pkt + 1 ≤ (M.cQ + 1) * A ^ M.kQ := by
      have h1k : 1 ≤ A ^ M.kQ := Nat.one_le_pow _ _ hA1
      have heq1 : (M.cQ + 1) * A ^ M.kQ = M.cQ * A ^ M.kQ + A ^ M.kQ := by ring
      linarith [hQbd]
    have hprod := Nat.mul_le_mul hq1 hstepK_bd
    have hpowE : A ^ M.kQ * A ^ (Dm * Ddeg) ≤ A ^ Dtot := by
      rw [← Nat.pow_add]
      exact Nat.pow_le_pow_right hA1 (by dsimp [Dtot, ecOuterDtot, Dm, Ddeg]; omega)
    have hmulE : (M.cQ + 1) * A ^ M.kQ * (Cstep * A ^ (Dm * Ddeg)) ≤ (M.cQ + 1) * Cstep * A ^ Dtot := by
      have heq : (M.cQ + 1) * A ^ M.kQ * (Cstep * A ^ (Dm * Ddeg)) =
          (M.cQ + 1) * Cstep * (A ^ M.kQ * A ^ (Dm * Ddeg)) := by ring
      rw [heq]; exact Nat.mul_le_mul_left _ hpowE
    have hlp1 := le_trans hprod hmulE
    have hR2 : ((M.cQ + 1) * Cstep + 500) * A ^ Dtot =
        (M.cQ + 1) * Cstep * A ^ Dtot + 500 * A ^ Dtot := by ring
    linarith [h1D, hAD, hlp1, hR2]
  have hsub_bd : ((M.kQ + 1) * 30 + M.cQ * 20 + 200) * A ^ Dtot +
      ((M.cQ + 1) * Cstep + 500) * A ^ Dtot ≤ Ctot * A ^ Dtot - 500 * A := by
    have hCtot_eq : Ctot * A ^ Dtot =
        ((M.kQ + 1) * 30 + M.cQ * 20 + 200) * A ^ Dtot +
          ((M.cQ + 1) * Cstep + 500) * A ^ Dtot + 1300 * A ^ Dtot := by
      dsimp only [Ctot, ecOuterCtot, Cstep]; ring
    have h1300 : 500 * A ≤ 1300 * A ^ Dtot := by linarith [hAD]
    omega
  have hrem_sb := sb_seq1 epu1 (sb_seq1 eplo (sb_seq1 eup (sb_seq1 eus (sb_seq1 ecU1d ecU2e))))
  rw [List.length_replicate, List.length_replicate] at hrem_sb
  cases hev : evalCertTreeQueriesWord M lvl subFn S_lvl pkt expB sRest
      (M.queryCount pkt) [] [] cert tree dLvl dRest with
  | none =>
      rw [hev] at hlp_res; dsimp only at hlp_res
      rcases hlp_res with ⟨hF, hbd_lp⟩
      have eiF := sb_isNil ecFail sf; rw [hF] at eiF
      simp only [List.cons_ne_nil, beq_iff_eq, ↓reduceIte] at eiF
      have hposA : 3 + 1 ≤ 21 * A + 25 := by dsimp [A]; omega
      exact ⟨sf, sb_weaken (sb_seq1 hrem_sb (sb_seq1 elp (sb_seq2_1 eiF (sb_ret (1 : Fin 2) sf))))
        (ecOuter_fin hrem_bd hbd_lp hposA hlp_tot hsub_bd), fun w hw => by cases hw⟩
  | some outW =>
      rw [hev] at hlp_res; dsimp only at hlp_res
      rcases hlp_res with ⟨⟨dL, dR, rfl, hF, hO, hSc, hdL, hdR⟩, hbd_lp⟩
      have houtL := evalCertTreeQueriesWord_len_le M lvl hSubBd S_lvl pkt expB sRest
        (M.queryCount pkt) [] [] cert tree dLvl dRest (pairPacket dL dR) hev
      have hdLR : dL.length + dR.length ≤ arg.length := by
        rw [pairPacket_length] at houtL; omega
      have eiF := sb_isNil ecFail sf; rw [hF] at eiF
      simp only [beq_self_eq_true, ↓reduceIte] at eiF
      have epO := sb_packPair (k := 46) (u := ecDLvl) (r_v := ecDRest)
        (out := ecOut) (scr := ecScr) (by decide) (by decide) (by decide) (by decide) (by decide) sf hSc
      rw [hdL, hdR, hO, List.append_nil] at epO
      have hepO_bd : 3 + (14 * dL.length + 7 * dR.length + 20 + 1) ≤ 21 * A + 25 := by
        dsimp [A]; omega
      exact ⟨_, sb_weaken (sb_seq1 hrem_sb (sb_seq1 elp (sb_seq2_0 eiF
        (sb_seq1 epO (sb_ret (0 : Fin 2) _)))))
        (ecOuter_fin hrem_bd hbd_lp hepO_bd hlp_tot hsub_bd),
        fun w hw => by cases hw; simp [ecOut, sbUpd]⟩

private lemma evalCertTreeStepOuter_spec (M : ClockedOracleMachine) (lvl : OUPTowerLevel)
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
      st ecSubOut = [] → st ecSubIdx = [] → st ecSubTmp = [] → st ecSubCall = [] → st ecScr = [] →
      match checkSeenQBFn (st ecSubArg) with
      | none => SB (sbCallWordFn 34 pCs cCs kCs ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 1 st (Ccs * ((st ecSubArg).length + 2) ^ Dcs)
      | some w => SB (sbCallWordFn 34 pCs cCs kCs ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 0 (sbUpd st ecSubOut w) (Ccs * ((st ecSubArg).length + 2) ^ Dcs))
    (hEvn : ∀ (st : SBState 46), (∀ r : Fin 46, r.val < 12 → st r = []) →
      st ecSubOut = [] → st ecSubIdx = [] → st ecSubTmp = [] → st ecSubCall = [] → st ecScr = [] →
      match evalNegFn lvl.cw lvl.kw subFn (st ecSubArg) with
      | none => SB (sbCallWordFn 34 pEvn cEvn kEvn ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 1 st (Cevn * ((st ecSubArg).length + 2) ^ Devn)
      | some w => SB (sbCallWordFn 34 pEvn cEvn kEvn ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 0 (sbUpd st ecSubOut w) (Cevn * ((st ecSubArg).length + 2) ^ Devn))
    (hChk : ∀ (st : SBState 46),
      st ecU1 = [] → st ecU2 = [] → st ecU3 = [] → st ecU4 = [] → st ecScr = [] → st ecScr2 = [] →
      SB (sbCheckPolyLen true 46 lvl.cw lvl.kw ecQ ecW ecU1 ecU2 ecU3 ecU4 ecScr ecScr2) st
        (if decide ((st ecW).length ≤ lvl.cw * ((st ecQ).length + 1) ^ lvl.kw) then 0 else 1)
        st (Cc * ((st ecQ).length + (st ecW).length + 2) ^ Dc))
    (hSubCb : ∀ (st : SBState 46), (∀ r : Fin 46, r.val < 12 → st r = []) →
      st ecSubOut = [] → st ecSubIdx = [] → st ecSubTmp = [] → st ecSubCall = [] → st ecScr = [] →
      match subFn (st ecSubArg) with
      | none => SB (sbCallWordFn 34 pSub cSub kSub ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 1 st (Csub * ((st ecSubArg).length + 2) ^ Dsub)
      | some w => SB (sbCallWordFn 34 pSub cSub kSub ecSubArg ecSubOut ecSubIdx ecSubTmp ecSubCall ecScr)
          st 0 (sbUpd st ecSubOut w) (Csub * ((st ecSubArg).length + 2) ^ Dsub)) :
    let Ctot := ecOuterCtot M Cd Dd Cq Dq Ccs Dcs Cevn Devn Cc Dc Csub Dsub
    let Dtot := ecOuterDtot M Dd Dq Dcs Devn Dc Dsub
    ∀ arg : Word, ∃ st',
      SB (evalCertTreeStepOuterSB M lvl pCs pEvn pSub cCs kCs cEvn kEvn cSub kSub)
        (fun i : Fin 46 => if i.val = 12 then arg else [])
        (if (evalCertTreeStepFn M lvl subFn arg).isSome then 0 else 1) st'
        (Ctot * (arg.length + 2) ^ Dtot) ∧
      (∀ w, evalCertTreeStepFn M lvl subFn arg = some w → st' ⟨13, by omega⟩ = w) := by
  intro Ctot Dtot arg
  let A := arg.length + 2
  have hA1 : 1 ≤ A := by dsimp [A]; omega
  have hAD : A ≤ A ^ Dtot := by
    simpa using Nat.pow_le_pow_right hA1 (show 1 ≤ Dtot by dsimp [Dtot, ecOuterDtot]; omega)
  have h500A : 500 * (arg.length + 2) ≤ Ctot * (arg.length + 2) ^ Dtot :=
    Nat.mul_le_mul (show 500 ≤ Ctot by dsimp [Ctot, ecOuterCtot]; omega) hAD
  let st0 : SBState 46 := fun i => if i.val = 12 then arg else []
  obtain ⟨s1, e1, h1s, _⟩ := sb_unpackPairTotal (k := 46) (pkt := ecPkt) (rU := ecU1) (rV := ecU2)
    (rScr := ecScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) st0 rfl rfl rfl
  rw [show st0 ecPkt = arg from rfl] at e1 h1s
  cases hu1 : unpackPairProof arg with
  | none =>
      rw [hu1] at e1; simp only [evalCertTreeStepFn, hu1, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
      refine ⟨s1, sb_weaken (sb_seq2_1 e1 (sb_ret (1 : Fin 2) s1))
        (le_trans (by omega) h500A), fun w hw => by cases hw⟩
  | some pr1 =>
      rcases pr1 with ⟨sd, qepct⟩
      have heq1 := unpackPairProof_eq_pair' hu1
      have hs1l : 2 * sd.length + qepct.length + 1 = arg.length := by rw [heq1, pairPacket_length]
      rw [hu1] at e1; rw [h1s sd qepct hu1] at e1
      let s1' := sbUpd (sbUpd (sbUpd st0 ecPkt []) ecU1 sd) ecU2 qepct
      obtain ⟨s2, e2, h2s, _⟩ := sb_unpackPairTotal (k := 46) (pkt := ecU1) (rU := ecU3) (rV := ecU4)
        (rScr := ecScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        s1' (by simp [s1', st0, Fin.ext_iff]) (by simp [s1', st0, Fin.ext_iff])
        (by simp [s1', st0, Fin.ext_iff])
      rw [show s1' ecU1 = sd by simp [s1', sbUpd, Fin.ext_iff]] at e2 h2s
      cases hu2 : unpackPairProof sd with
      | none =>
          rw [hu2] at e2; simp only [evalCertTreeStepFn, hu1, hu2, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          refine ⟨s2, sb_weaken (sb_seq2_0 e1 (sb_seq2_1 e2 (sb_ret (1 : Fin 2) s2)))
            (le_trans (by omega) h500A), fun w hw => by cases hw⟩
      | some pr2 =>
          rcases pr2 with ⟨sEnc, dEnc⟩
          have heq2 := unpackPairProof_eq_pair' hu2
          have hs2l : 2 * sEnc.length + dEnc.length + 1 = sd.length := by rw [heq2, pairPacket_length]
          rw [hu2] at e2; rw [h2s sEnc dEnc hu2] at e2
          let s2' := sbUpd (sbUpd (sbUpd s1' ecU1 []) ecU3 sEnc) ecU4 dEnc
          obtain ⟨s3, e3, h3s, _⟩ := sb_unpackPairTotal (k := 46) (pkt := ecU2) (rU := ecPkt) (rV := ecU1)
            (rScr := ecScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
            s2' (by simp [s2', s1', st0, Fin.ext_iff]) (by simp [s2', s1', st0, Fin.ext_iff])
            (by simp [s2', s1', st0, Fin.ext_iff])
          rw [show s2' ecU2 = qepct by simp [s2', s1', Fin.ext_iff]] at e3 h3s
          cases hu3 : unpackPairProof qepct with
          | none =>
              rw [hu3] at e3
              simp only [evalCertTreeStepFn, hu1, hu2, hu3, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
              refine ⟨s3, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_1 e3 (sb_ret (1 : Fin 2) s3))))
                (le_trans (by omega) h500A), fun w hw => by cases hw⟩
          | some pr3 =>
              rcases pr3 with ⟨pkt, epct⟩
              have heq3 := unpackPairProof_eq_pair' hu3
              have hs3l : 2 * pkt.length + epct.length + 1 = qepct.length := by rw [heq3, pairPacket_length]
              rw [hu3] at e3; rw [h3s pkt epct hu3] at e3
              let s3' := sbUpd (sbUpd (sbUpd s2' ecU2 []) ecPkt pkt) ecU1 epct
              obtain ⟨s4, e4, h4s, _⟩ := sb_unpackPairTotal (k := 46) (pkt := ecU3) (rU := ecSLvl) (rV := ecSRest)
                (rScr := ecScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                s3' (by simp [s3', s2', s1', st0, Fin.ext_iff]) (by simp [s3', s2', s1', st0, Fin.ext_iff])
                (by simp [s3', s2', s1', st0, Fin.ext_iff])
              rw [show s3' ecU3 = sEnc by simp [s3', s2', Fin.ext_iff]] at e4 h4s
              cases hu4 : unpackPairProof sEnc with
              | none =>
                  rw [hu4] at e4
                  simp only [evalCertTreeStepFn, hu1, hu2, hu3, hu4, Option.isSome_none,
                    Bool.false_eq_true, ↓reduceIte]
                  refine ⟨s4, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3
                    (sb_seq2_1 e4 (sb_ret (1 : Fin 2) s4))))) (le_trans (by omega) h500A),
                    fun w hw => by cases hw⟩
              | some pr4 =>
                  rcases pr4 with ⟨S_lvl, sRest⟩
                  have heq4 := unpackPairProof_eq_pair' hu4
                  have hs4l : 2 * S_lvl.length + sRest.length + 1 = sEnc.length := by
                    rw [heq4, pairPacket_length]
                  rw [hu4] at e4; rw [h4s S_lvl sRest hu4] at e4
                  let s4' := sbUpd (sbUpd (sbUpd s3' ecU3 []) ecSLvl S_lvl) ecSRest sRest
                  obtain ⟨s5, e5, h5s, _⟩ := sb_unpackPairTotal (k := 46) (pkt := ecU4) (rU := ecDLvl) (rV := ecDRest)
                    (rScr := ecScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
                    s4' (by simp [s4', s3', s2', s1', st0, Fin.ext_iff])
                    (by simp [s4', s3', s2', s1', st0, Fin.ext_iff])
                    (by simp [s4', s3', s2', s1', st0, Fin.ext_iff])
                  rw [show s4' ecU4 = dEnc by simp [s4', s3', s2', Fin.ext_iff]] at e5 h5s
                  cases hu5 : unpackPairProof dEnc with
                  | none =>
                      rw [hu5] at e5
                      simp only [evalCertTreeStepFn, hu1, hu2, hu3, hu4, hu5, Option.isSome_none,
                        Bool.false_eq_true, ↓reduceIte]
                      refine ⟨s5, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3
                        (sb_seq2_0 e4 (sb_seq2_1 e5 (sb_ret (1 : Fin 2) s5))))))
                        (le_trans (by omega) h500A), fun w hw => by cases hw⟩
                  | some pr5 =>
                      rcases pr5 with ⟨dLvl, dRest⟩
                      have heq5 := unpackPairProof_eq_pair' hu5
                      have hs5l : 2 * dLvl.length + dRest.length + 1 = dEnc.length := by
                        rw [heq5, pairPacket_length]
                      rw [hu5] at e5; rw [h5s dLvl dRest hu5] at e5
                      let s5' := sbUpd (sbUpd (sbUpd s4' ecU4 []) ecDLvl dLvl) ecDRest dRest
                      obtain ⟨s6, e6, h6s, _⟩ := sb_unpackPairTotal (k := 46) (pkt := ecU1) (rU := ecExp)
                        (rV := ecU2) (rScr := ecScr) (by decide) (by decide) (by decide) (by decide) (by decide)
                        (by decide) s5' (by simp [s5', s4', s3', s2', s1', st0, Fin.ext_iff])
                        (by simp [s5', s4', s3', s2', s1', st0, Fin.ext_iff])
                        (by simp [s5', s4', s3', s2', s1', st0, Fin.ext_iff])
                      rw [show s5' ecU1 = epct by simp [s5', s4', s3', Fin.ext_iff]] at e6 h6s
                      cases hu6 : unpackPairProof epct with
                      | none =>
                          rw [hu6] at e6
                          simp only [evalCertTreeStepFn, hu1, hu2, hu3, hu4, hu5, hu6, Option.isSome_none,
                            Bool.false_eq_true, ↓reduceIte]
                          refine ⟨s6, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3 (sb_seq2_0 e4
                            (sb_seq2_0 e5 (sb_seq2_1 e6 (sb_ret (1 : Fin 2) s6)))))))
                            (le_trans (by omega) h500A), fun w hw => by cases hw⟩
                      | some pr6 =>
                          rcases pr6 with ⟨expW, ct⟩
                          have heq6 := unpackPairProof_eq_pair' hu6
                          have hs6l : 2 * expW.length + ct.length + 1 = epct.length := by
                            rw [heq6, pairPacket_length]
                          rw [hu6] at e6; rw [h6s expW ct hu6] at e6
                          let s6' := sbUpd (sbUpd (sbUpd s5' ecU1 []) ecExp expW) ecU2 ct
                          obtain ⟨s7, e7, h7s, _⟩ := sb_unpackPairTotal (k := 46) (pkt := ecU2) (rU := ecCert)
                            (rV := ecTree) (rScr := ecScr) (by decide) (by decide) (by decide) (by decide)
                            (by decide) (by decide) s6' (by simp [s6', s5', s4', s3', s2', s1', st0, Fin.ext_iff])
                            (by simp [s6', s5', s4', s3', s2', s1', st0, Fin.ext_iff])
                            (by simp [s6', s5', s4', s3', s2', s1', st0, Fin.ext_iff])
                          rw [show s6' ecU2 = ct by simp [s6']] at e7 h7s
                          cases hu7 : unpackPairProof ct with
                          | none =>
                              rw [hu7] at e7
                              simp only [evalCertTreeStepFn, hu1, hu2, hu3, hu4, hu5, hu6, hu7,
                                Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                              refine ⟨s7, sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3 (sb_seq2_0 e4
                                (sb_seq2_0 e5 (sb_seq2_0 e6 (sb_seq2_1 e7 (sb_ret (1 : Fin 2) s7))))))))
                                (le_trans (by omega) h500A), fun w hw => by cases hw⟩
                          | some pr7 =>
                              rcases pr7 with ⟨cert, tree⟩
                              have heq7 := unpackPairProof_eq_pair' hu7
                              have hs7l : 2 * cert.length + tree.length + 1 = ct.length := by
                                rw [heq7, pairPacket_length]
                              rw [hu7] at e7; rw [h7s cert tree hu7] at e7
                              let s7' := sbUpd (sbUpd (sbUpd s6' ecU2 []) ecCert cert) ecTree tree
                              have hs7'_eq : s7' = fun r : Fin 46 =>
                                  if r = ecPkt then pkt else if r = ecSLvl then S_lvl
                                  else if r = ecSRest then sRest else if r = ecExp then expW
                                  else if r = ecCert then cert else if r = ecTree then tree
                                  else if r = ecDLvl then dLvl else if r = ecDRest then dRest else [] := by
                                funext r
                                by_cases a1 : r = ecTree; · subst a1; simp [s7', Fin.ext_iff]
                                by_cases a2 : r = ecCert; · subst a2; simp [s7', Fin.ext_iff]
                                by_cases a3 : r = ecU2; · subst a3; simp [s7', Fin.ext_iff]
                                by_cases a4 : r = ecExp; · subst a4; simp [s7', s6', Fin.ext_iff]
                                by_cases a5 : r = ecU1; · subst a5; simp [s7', s6', Fin.ext_iff]
                                by_cases a6 : r = ecDRest; · subst a6; simp [s7', s6', s5', Fin.ext_iff]
                                by_cases a7 : r = ecDLvl; · subst a7; simp [s7', s6', s5', Fin.ext_iff]
                                by_cases a8 : r = ecU4; · subst a8; simp [s7', s6', s5', Fin.ext_iff]
                                by_cases a9 : r = ecSRest; · subst a9; simp [s7', s6', s5', s4', Fin.ext_iff]
                                by_cases a10 : r = ecSLvl; · subst a10; simp [s7', s6', s5', s4', Fin.ext_iff]
                                by_cases a11 : r = ecU3; · subst a11; simp [s7', s6', s5', s4', Fin.ext_iff]
                                by_cases a12 : r = ecPkt; · subst a12; simp [s7', s6', s5', s4', s3', Fin.ext_iff]
                                have h0r : st0 r = [] := by simp [st0, show r.val ≠ 12 from fun h => a12 (Fin.ext h)]
                                have hrest : s7' r = st0 r := by
                                  simp [s7', s6', s5', s4', s3', s2', s1',
                                    sbUpd_ne _ a1, sbUpd_ne _ a2, sbUpd_ne _ a3, sbUpd_ne _ a4,
                                    sbUpd_ne _ a5, sbUpd_ne _ a6, sbUpd_ne _ a7, sbUpd_ne _ a8,
                                    sbUpd_ne _ a9, sbUpd_ne _ a10, sbUpd_ne _ a11, sbUpd_ne _ a12]
                                rw [hrest, h0r]
                                simp [a1, a2, a4, a6, a7, a9, a10, a12]
                              have hs7'_exp : s7' ecExp = expW := by rw [hs7'_eq]; simp [Fin.ext_iff]
                              have harg_d : (pairPacket dLvl dRest).length + tree.length ≤ arg.length := by
                                rw [← heq5]; omega
                              have hp1L : pkt.length ≤ arg.length := by omega
                              have hsL_L : S_lvl.length ≤ arg.length := by omega
                              have hsR_L : sRest.length ≤ arg.length := by omega
                              have hc_L : cert.length ≤ arg.length := by omega
                              have hpre8a : 20 * arg.length + 30 + (20 * sd.length + 30) +
                                  (20 * qepct.length + 30) + (20 * sEnc.length + 30) +
                                  (20 * dEnc.length + 30) + (20 * epct.length + 30) +
                                  (20 * ct.length + 30) + 5 ≤ 500 * (arg.length + 2) := by
                                omega
                              have hpre8b : 20 * arg.length + 30 + (20 * sd.length + 30) +
                                  (20 * qepct.length + 30) + (20 * sEnc.length + 30) +
                                  (20 * dEnc.length + 30) + (20 * epct.length + 30) +
                                  (20 * ct.length + 30) + (5 + 5) ≤ 500 * (arg.length + 2) := by
                                omega
                              have hpre9 : 20 * arg.length + 30 + (20 * sd.length + 30) +
                                  (20 * qepct.length + 30) + (20 * sEnc.length + 30) +
                                  (20 * dEnc.length + 30) + (20 * epct.length + 30) +
                                  (20 * ct.length + 30) + 5 + (5 + 1) ≤ 500 * (arg.length + 2) := by
                                omega
                              have esT := sb_eqSingleton (k := 46) ecExp true s7'; rw [hs7'_exp] at esT
                              by_cases hET : expW = [true]
                              · subst hET; simp only [beq_self_eq_true, ↓reduceIte] at esT
                                obtain ⟨st', hsb, hout⟩ := ecOuter_runCase M lvl subFn pCs pEvn pSub
                                  cCs kCs cEvn kEvn cSub kSub Cd Dd Cq Dq Ccs Dcs Cevn Devn Cc Dc Csub Dsub
                                  hSubBd hDec hBQ hCs hEvn hChk hSubCb arg pkt S_lvl sRest dLvl dRest cert tree
                                  true hp1L hsL_L hsR_L hc_L harg_d s7' hs7'_eq
                                simp only [evalCertTreeStepFn, hu1, hu2, hu3, hu4, hu5, hu6, hu7,
                                  beq_self_eq_true, ↓reduceIte]
                                exact ⟨st', sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3
                                  (sb_seq2_0 e4 (sb_seq2_0 e5 (sb_seq2_0 e6 (sb_seq2_0 e7
                                    (sb_seq2_0 esT hsb))))))))
                                  (ecOuter_wrap8 hpre8a h500A), hout⟩
                              · have hETf := beq_false_of_ne hET
                                simp only [hETf, Bool.false_eq_true, ↓reduceIte] at esT
                                have esF := sb_eqSingleton (k := 46) ecExp false s7'; rw [hs7'_exp] at esF
                                by_cases hEF : expW = [false]
                                · subst hEF; simp only [beq_self_eq_true, ↓reduceIte] at esF
                                  obtain ⟨st', hsb, hout⟩ := ecOuter_runCase M lvl subFn pCs pEvn pSub
                                    cCs kCs cEvn kEvn cSub kSub Cd Dd Cq Dq Ccs Dcs Cevn Devn Cc Dc Csub Dsub
                                    hSubBd hDec hBQ hCs hEvn hChk hSubCb arg pkt S_lvl sRest dLvl dRest cert tree
                                    false hp1L hsL_L hsR_L hc_L harg_d s7' hs7'_eq
                                  simp only [evalCertTreeStepFn, hu1, hu2, hu3, hu4, hu5, hu6, hu7,
                                    show ([false] == [true]) = false by rfl, beq_self_eq_true,
                                    Bool.false_eq_true, ↓reduceIte]
                                  refine ⟨st', sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3
                                    (sb_seq2_0 e4 (sb_seq2_0 e5 (sb_seq2_0 e6 (sb_seq2_0 e7
                                      (sb_seq2_1 esT (sb_seq2_0 esF hsb))))))))) ?_, hout⟩
                                  have h2 := Nat.add_le_add_right hpre8b
                                    (Ctot * (arg.length + 2) ^ Dtot - 500 * (arg.length + 2))
                                  have h3 : 500 * (arg.length + 2) +
                                      (Ctot * (arg.length + 2) ^ Dtot - 500 * (arg.length + 2)) =
                                      Ctot * (arg.length + 2) ^ Dtot := Nat.add_sub_of_le h500A
                                  dsimp only [Ctot, Dtot] at h2 h3 ⊢
                                  linarith [h2, h3]
                                · have hEFf := beq_false_of_ne hEF
                                  simp only [hEFf, Bool.false_eq_true, ↓reduceIte] at esF
                                  simp only [evalCertTreeStepFn, hu1, hu2, hu3, hu4, hu5, hu6, hu7,
                                    hETf, hEFf, Bool.false_eq_true, ↓reduceIte, Option.isSome_none]
                                  exact ⟨s7', sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3
                                    (sb_seq2_0 e4 (sb_seq2_0 e5 (sb_seq2_0 e6 (sb_seq2_0 e7
                                      (sb_seq2_1 esT (sb_seq2_1 esF (sb_ret (1 : Fin 2) s7'))))))))))
                                    (ecOuter_wrap9 hpre9 h500A), fun w hw => by cases hw⟩

/-- Compiles one inductive tower step `evalCertTreeStepFn M lvl subFn` given a compiled
word-oracle evaluator `subFn` satisfying `EvalSubResBounded subFn`. -/
theorem compileEvalCertTreeStep (M : ClockedOracleMachine) (lvl : OUPTowerLevel)
    (subFn : Word → Option Word) (pSub : BinaryMachine.Program) (cSub kSub : Nat)
    (hSub : IsWordOracleProg subFn pSub cSub kSub 1 1)
    (hSubBd : EvalSubResBounded subFn) :
    ∃ p c kB, IsWordOracleProg (evalCertTreeStepFn M lvl subFn) p c kB 1 1 := by
  obtain ⟨pCs, cCs, kCs, hCsProg⟩ := compileCheckSeenQB
  obtain ⟨pEvn, cEvn, kEvn, hEvnProg⟩ := compileEvalNegFn lvl.cw lvl.kw subFn pSub cSub kSub hSub hSubBd
  obtain ⟨Cd, Dd, hDec⟩ := sb_runClockedBM_poly M.p_dec M.cd M.kd 34 ecSubArg (by decide)
  obtain ⟨Cq, Dq, hBQ_raw⟩ := sb_buildQuery M 23
  obtain ⟨Ccs, Dcs, hCs_raw⟩ := sb_callWordFn 34 checkSeenQBFn pCs cCs kCs 1 0 hCsProg
    (rArg := ecSubArg) (rOut := ecSubOut) (rIdx := ecSubIdx) (rTmp := ecSubTmp)
    (rCall := ecSubCall) (rScr := ecScr) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨Cevn, Devn, hEvn_raw⟩ := sb_callWordFn 34 (evalNegFn lvl.cw lvl.kw subFn) pEvn cEvn kEvn 1 1 hEvnProg
    (rArg := ecSubArg) (rOut := ecSubOut) (rIdx := ecSubIdx) (rTmp := ecSubTmp)
    (rCall := ecSubCall) (rScr := ecScr) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨Cc, Dc, hChk⟩ := sb_checkPolyLen true 46 lvl.cw lvl.kw
    (rX := ecQ) (rW := ecW) (rOut1 := ecU1) (rOut2 := ecU2)
    (rBase := ecU3) (rPow := ecU4) (rScr1 := ecScr) (rScr2 := ecScr2) (by decide)
  obtain ⟨Csub, Dsub, hSub_raw⟩ := sb_callWordFn 34 subFn pSub cSub kSub 1 1 hSub
    (rArg := ecSubArg) (rOut := ecSubOut) (rIdx := ecSubIdx) (rTmp := ecSubTmp)
    (rCall := ecSubCall) (rScr := ecScr) (by decide) (by decide) (by decide) (by decide)
  have hB := evalCertTreeStepOuter_spec M lvl subFn pCs pEvn pSub cCs kCs cEvn kEvn cSub kSub
    Cd Dd Cq Dq Ccs Dcs Cevn Devn Cc Dc Csub Dsub hSubBd hDec
    (fun st af ha hr h14 h15 h17 h18 h19 h20 h21 => by
      simpa [ClockedOracleMachine.maxQueryLen] using hBQ_raw st af ha hr h14 h15 h17 h18 h19 h20 h21)
    (fun st hr h1 h2 h3 h4 h5 => by
      have h := hCs_raw st hr h1 h2 h3 h4 h5
      cases hm : checkSeenQBFn (st ecSubArg) <;> simpa [hm] using h)
    (fun st hr h1 h2 h3 h4 h5 => by
      have h := hEvn_raw st hr h1 h2 h3 h4 h5
      cases hm : evalNegFn lvl.cw lvl.kw subFn (st ecSubArg) <;> simpa [hm] using h)
    hChk
    (fun st hr h1 h2 h3 h4 h5 => by
      have h := hSub_raw st hr h1 h2 h3 h4 h5
      cases hm : subFn (st ecSubArg) <;> simpa [hm] using h)
  exact compileWordFn 31 (evalCertTreeStepFn M lvl subFn)
    (evalCertTreeStepOuterSB M lvl pCs pEvn pSub cCs kCs cEvn kEvn cSub kSub)
    (ecOuterCtot M Cd Dd Cq Dq Ccs Dcs Cevn Devn Cc Dc Csub Dsub)
    (ecOuterDtot M Dd Dq Dcs Devn Dc Dsub) 1 1 hB
    (fun arg w hw => by
      simp only [evalCertTreeStepFn] at hw
      cases hu1 : unpackPairProof arg with
      | none => simp [hu1] at hw
      | some pr1 =>
          rcases pr1 with ⟨sd, qepct⟩
          cases hu2 : unpackPairProof sd with
          | none => simp [hu1, hu2] at hw
          | some pr2 =>
              rcases pr2 with ⟨sEnc, dEnc⟩
              cases hu3 : unpackPairProof qepct with
              | none => simp [hu1, hu2, hu3] at hw
              | some pr3 =>
                  rcases pr3 with ⟨pkt, epct⟩
                  cases hu4 : unpackPairProof sEnc with
                  | none => simp [hu1, hu2, hu3, hu4] at hw
                  | some pr4 =>
                      rcases pr4 with ⟨S_lvl, sRest⟩
                      cases hu5 : unpackPairProof dEnc with
                      | none => simp [hu1, hu2, hu3, hu4, hu5] at hw
                      | some pr5 =>
                          rcases pr5 with ⟨dLvl, dRest⟩
                          cases hu6 : unpackPairProof epct with
                          | none => simp [hu1, hu2, hu3, hu4, hu5, hu6] at hw
                          | some pr6 =>
                              rcases pr6 with ⟨expW, ct⟩
                              cases hu7 : unpackPairProof ct with
                              | none => simp [hu1, hu2, hu3, hu4, hu5, hu6, hu7] at hw
                              | some pr7 =>
                                  rcases pr7 with ⟨cert, tree⟩
                                  have heq1 := unpackPairProof_eq_pair' hu1
                                  have heq2 := unpackPairProof_eq_pair' hu2
                                  have heq3 := unpackPairProof_eq_pair' hu3
                                  have heq5 := unpackPairProof_eq_pair' hu5
                                  have heq6 := unpackPairProof_eq_pair' hu6
                                  have heq7 := unpackPairProof_eq_pair' hu7
                                  simp only [hu1, hu2, hu3, hu4, hu5, hu6, hu7] at hw
                                  split_ifs at hw
                                  · have hb := evalCertTreeQueriesWord_len_le M lvl hSubBd S_lvl pkt true sRest
                                      (M.queryCount pkt) [] [] cert tree dLvl dRest w hw
                                    simp only [heq1, heq2, heq3, heq5, heq6, heq7,
                                      pairPacket_length, Nat.one_mul, Nat.pow_one] at hb ⊢
                                    omega
                                  · have hb := evalCertTreeQueriesWord_len_le M lvl hSubBd S_lvl pkt false sRest
                                      (M.queryCount pkt) [] [] cert tree dLvl dRest w hw
                                    simp only [heq1, heq2, heq3, heq5, heq6, heq7,
                                      pairPacket_length, Nat.one_mul, Nat.pow_one] at hb ⊢
                                    omega)

/-- Compiles `evalCertTreeFn p₀ ct₀ kt₀ M tower` to a clocked word oracle `BinaryMachine.Program`
for every tower `tower`. -/
theorem compileEvalCertTree (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat) :
    ∀ (tower : List OUPTowerLevel) (M : ClockedOracleMachine),
      ∃ p c kB, IsWordOracleProg (evalCertTreeFn p₀ ct₀ kt₀ M tower) p c kB 1 1 := by
  intro tower
  induction tower with
  | nil => intro M; exact compileEvalCertTree_nil p₀ ct₀ kt₀ M
  | cons lvl rest ih =>
      intro M
      obtain ⟨pSub, cSub, kSub, hSub⟩ := ih lvl.V
      have heq : evalCertTreeFn p₀ ct₀ kt₀ M (lvl :: rest) =
          evalCertTreeStepFn M lvl (evalCertTreeFn p₀ ct₀ kt₀ lvl.V rest) := rfl
      rw [heq]
      exact compileEvalCertTreeStep M lvl (evalCertTreeFn p₀ ct₀ kt₀ lvl.V rest)
        pSub cSub kSub hSub (evalCertTreeFn_subResBounded p₀ ct₀ kt₀ rest lvl.V)

end CertTreeCompile

end PNP.UniformOUHLooseCertCompile
