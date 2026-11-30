import PNP.UniformOUHLooseTreeExtract

/-!
# Uniform Clocked `evalCertTree` Certified-Run Verifier (`§5`)

This module extends `PNP.UniformOUHLooseTreeExtract` with the uniform clocked
`BinaryMachine.Program` compiler `compileEvalCertTree` for `evalCertTree p₀ ct₀ kt₀ tower`.
-/

namespace PNP.UniformOUHLooseEvalTrees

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

section EvalNegCompiler

/-- Output length bound invariant for word-encoded `evalCertTree` sub-evaluators:
calling `subFn (pairPacket (pairPacket sEnc dEnc) (pairPacket pkt (pairPacket expW (pairPacket c t)))) = some w`
guarantees `w.length ≤ dEnc.length + t.length`. -/
def EvalSubResBounded (subFn : Word → Option Word) : Prop :=
  ∀ sEnc dEnc pkt expW cert tree w,
    subFn (pairPacket (pairPacket sEnc dEnc) (pairPacket pkt (pairPacket expW (pairPacket cert tree)))) = some w →
    w.length ≤ dEnc.length + tree.length

/-- Word-level loop backing `evalNegList`. -/
def evalNegWordLoop (cw kw : Nat) (subFn : Word → Option Word)
    (sRest q : Word) : Word → Word → Word → Word → Option Word
  | dEnc, S_cur, payC, negT =>
      if hS : (unpackPairProof S_cur).isSome then
        let prS := (unpackPairProof S_cur).get hS
        have _hlt : prS.2.length < S_cur.length := by
          have heq := unpackPairProof_eq_pair' (Option.eq_some_iff_get_eq.mpr ⟨hS, rfl⟩)
          change S_cur = pairPacket prS.1 prS.2 at heq
          rw [heq, pairPacket_length]; omega
        if prS.1.length ≤ cw * (q.length + 1) ^ kw then
          match unpackPairProof payC, unpackPairProof negT with
          | some (nc, payC'), some (nt, negT') =>
              let subArg := pairPacket (pairPacket sRest dEnc)
                (pairPacket (pairPacket q prS.1) (pairPacket [false] (pairPacket nc nt)))
              match subFn subArg with
              | none => none
              | some nextDEnc =>
                  evalNegWordLoop cw kw subFn sRest q nextDEnc prS.2 payC' negT'
          | _, _ => none
        else
          evalNegWordLoop cw kw subFn sRest q dEnc prS.2 payC negT
      else
        if S_cur == [] && payC == [] && negT == [] then some dEnc else none
  termination_by _ S_cur _ _ => S_cur.length

/-- Equivalence between `evalNegWordLoop` and `evalNegList` when `subFn` refines `subEval`. -/
theorem evalNegWordLoop_eq
    (m cw kw : Nat)
    (subFn : Word → Option Word)
    (subEval : List Word → Word → Bool → Word → Word → Option (List Word))
    (sRest : List Word)
    (hspec : ∀ d pkt b c t, d.length = m →
      subFn (pairPacket (pairPacket (encTowerS sRest) (encTowerS d))
        (pairPacket pkt (pairPacket [b] (pairPacket c t)))) =
        (subEval d pkt b c t).map encTowerS)
    (hlen_pres : ∀ d pkt b c t res, subEval d pkt b c t = some res → res.length = d.length) :
    ∀ (q S_cur payC negT : Word) (dRest : List Word), dRest.length = m →
      evalNegWordLoop cw kw subFn (encTowerS sRest) q (encTowerS dRest) S_cur payC negT =
        (evalNegList cw kw subEval q S_cur payC negT dRest).map encTowerS := by
  intro q S_cur
  suffices h : ∀ n S_cur payC negT dRest, S_cur.length ≤ n → dRest.length = m →
      evalNegWordLoop cw kw subFn (encTowerS sRest) q (encTowerS dRest) S_cur payC negT =
        (evalNegList cw kw subEval q S_cur payC negT dRest).map encTowerS from
    fun payC negT dRest hd => h S_cur.length S_cur payC negT dRest le_rfl hd
  intro n
  induction n with
  | zero =>
      intro S_cur payC negT dRest hlen _
      have hnil : S_cur = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      rw [evalNegWordLoop, evalNegList]
      have hnone : (unpackPairProof []).isSome = false := by
        simp [unpackPairProof, SATCertificate.parseUnary]
      simp only [hnone, Bool.false_eq_true, ↓reduceDIte]
      split_ifs <;> rfl
  | succ n ih =>
      intro S_cur payC negT dRest hlen hd
      rw [evalNegWordLoop, evalNegList]
      by_cases hS : (unpackPairProof S_cur).isSome
      · simp only [hS, ↓reduceDIte]
        obtain ⟨⟨s, S_tl⟩, hS_some⟩ := Option.isSome_iff_exists.mp hS
        have hS_get : (unpackPairProof S_cur).get hS = (s, S_tl) :=
          (Option.eq_some_iff_get_eq.mp hS_some).2
        have hS_eq := unpackPairProof_eq_pair' hS_some
        rw [hS_get]; dsimp only
        have htl : S_tl.length ≤ n := by rw [hS_eq, pairPacket_length] at hlen; omega
        by_cases hs : s.length ≤ cw * (q.length + 1) ^ kw
        · simp only [hs, ↓reduceIte]
          cases hP : unpackPairProof payC with
          | none => simp
          | some prP =>
              rcases prP with ⟨nc, payC'⟩
              cases hN : unpackPairProof negT with
              | none => simp
              | some prN =>
                  rcases prN with ⟨nt, negT'⟩
                  simp only
                  rw [hspec dRest (pairPacket q s) false nc nt hd]
                  cases hsub : subEval dRest (pairPacket q s) false nc nt with
                  | none => simp
                  | some nextΔS =>
                      simp only [Option.map_some]
                      exact ih S_tl payC' negT' nextΔS htl ((hlen_pres _ _ _ _ _ _ hsub).trans hd)
        · simp only [hs, ↓reduceIte]
          exact ih S_tl payC negT dRest htl hd
      · simp only [hS, Bool.false_eq_true, ↓reduceDIte]
        split_ifs <;> rfl

/-- Output length bound for `evalNegWordLoop` under `EvalSubResBounded subFn`. -/
theorem evalNegWordLoop_len_le {cw kw : Nat}
    {subFn : Word → Option Word} (hBd : EvalSubResBounded subFn) (sRest q : Word) :
    ∀ (S_cur payC negT dEnc w : Word),
      evalNegWordLoop cw kw subFn sRest q dEnc S_cur payC negT = some w →
      w.length ≤ dEnc.length + negT.length := by
  intro S_cur
  suffices h : ∀ n S_cur payC negT dEnc w, S_cur.length ≤ n →
      evalNegWordLoop cw kw subFn sRest q dEnc S_cur payC negT = some w →
      w.length ≤ dEnc.length + negT.length from
    fun payC negT dEnc w hw => h S_cur.length S_cur payC negT dEnc w le_rfl hw
  intro n
  induction n with
  | zero =>
      intro S_cur payC negT dEnc w hlen hw
      have hnil : S_cur = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      rw [evalNegWordLoop] at hw
      have hnone : (unpackPairProof []).isSome = false := by
        simp [unpackPairProof, SATCertificate.parseUnary]
      simp only [hnone, Bool.false_eq_true, ↓reduceDIte] at hw
      split_ifs at hw; cases hw; omega
  | succ n ih =>
      intro S_cur payC negT dEnc w hlen hw
      rw [evalNegWordLoop] at hw
      by_cases hS : (unpackPairProof S_cur).isSome
      · simp only [hS, ↓reduceDIte] at hw
        obtain ⟨⟨s, S_tl⟩, hS_some⟩ := Option.isSome_iff_exists.mp hS
        have hS_get : (unpackPairProof S_cur).get hS = (s, S_tl) :=
          (Option.eq_some_iff_get_eq.mp hS_some).2
        have hS_eq := unpackPairProof_eq_pair' hS_some
        rw [hS_get] at hw; dsimp only at hw
        have htl : S_tl.length ≤ n := by rw [hS_eq, pairPacket_length] at hlen; omega
        by_cases hs : s.length ≤ cw * (q.length + 1) ^ kw
        · simp only [hs, ↓reduceIte] at hw
          cases hP : unpackPairProof payC with
          | none => simp [hP] at hw
          | some prP =>
              rcases prP with ⟨nc, payC'⟩
              cases hN : unpackPairProof negT with
              | none => simp [hP, hN] at hw
              | some prN =>
                  rcases prN with ⟨nt, negT'⟩
                  simp only [hP, hN] at hw
                  cases hsub : subFn (pairPacket (pairPacket sRest dEnc)
                    (pairPacket (pairPacket q s) (pairPacket [false] (pairPacket nc nt)))) with
                  | none => simp [hsub] at hw
                  | some nextDEnc =>
                      simp only [hsub] at hw
                      have h1 := hBd sRest dEnc (pairPacket q s) [false] nc nt nextDEnc hsub
                      have h2 := ih S_tl payC' negT' nextDEnc w htl hw
                      have hNeq := unpackPairProof_eq_pair' hN
                      rw [hNeq, pairPacket_length]
                      omega
        · simp only [hs, ↓reduceIte] at hw
          exact ih S_tl payC negT dEnc w htl hw
      · simp only [hS, Bool.false_eq_true, ↓reduceDIte] at hw
        split_ifs at hw; cases hw; omega

/-- Word-level wrapper for `evalNegWordLoop` taking
`pairPacket (pairPacket sRest dEnc) (pairPacket (pairPacket q S_cur) (pairPacket payC negT))`. -/
def evalNegFn (cw kw : Nat) (subFn : Word → Option Word) (arg : Word) : Option Word :=
  match unpackPairProof arg with
  | some (sd, qspn) =>
      match unpackPairProof sd, unpackPairProof qspn with
      | some (sRest, dEnc), some (qs, pn) =>
          match unpackPairProof qs, unpackPairProof pn with
          | some (q, S_cur), some (payC, negT) =>
              evalNegWordLoop cw kw subFn sRest q dEnc S_cur payC negT
          | _, _ => none
      | _, _ => none
  | none => none

private abbrev evnArg : Fin 38 := ⟨12, by omega⟩
private abbrev evnOut : Fin 38 := ⟨13, by omega⟩
private abbrev evnSRest : Fin 38 := ⟨14, by omega⟩
private abbrev evnD : Fin 38 := ⟨15, by omega⟩
private abbrev evnQ : Fin 38 := ⟨16, by omega⟩
private abbrev evnSCur : Fin 38 := ⟨17, by omega⟩
private abbrev evnPay : Fin 38 := ⟨18, by omega⟩
private abbrev evnNeg : Fin 38 := ⟨19, by omega⟩
private abbrev evnS : Fin 38 := ⟨20, by omega⟩
private abbrev evnSTl : Fin 38 := ⟨21, by omega⟩
private abbrev evnNc : Fin 38 := ⟨22, by omega⟩
private abbrev evnPayTl : Fin 38 := ⟨23, by omega⟩
private abbrev evnNt : Fin 38 := ⟨24, by omega⟩
private abbrev evnNegTl : Fin 38 := ⟨25, by omega⟩
private abbrev evnSubArg : Fin 38 := ⟨26, by omega⟩
private abbrev evnNext : Fin 38 := ⟨27, by omega⟩
private abbrev evnIdx : Fin 38 := ⟨28, by omega⟩
private abbrev evnTmp : Fin 38 := ⟨29, by omega⟩
private abbrev evnCall : Fin 38 := ⟨30, by omega⟩
private abbrev evnScr : Fin 38 := ⟨31, by omega⟩
private abbrev evnScr2 : Fin 38 := ⟨32, by omega⟩
private abbrev evnU1 : Fin 38 := ⟨33, by omega⟩
private abbrev evnU2 : Fin 38 := ⟨34, by omega⟩
private abbrev evnU3 : Fin 38 := ⟨35, by omega⟩
private abbrev evnU4 : Fin 38 := ⟨36, by omega⟩
private abbrev evnFail : Fin 38 := ⟨37, by omega⟩

private def evnSetFail : StackBlock 38 2 :=
  sbSeq1 (.push evnFail true) (sbRet (0 : Fin 2))

private def evnAcceptSB (pSub : BinaryMachine.Program) (cSub kSub : Nat) : StackBlock 38 2 :=
  let callSub := sbCallWordFn 26 pSub cSub kSub evnSubArg evnNext evnIdx evnTmp evnCall evnScr
  sbSeq1 (sbPackPair 38 evnQ evnS evnU1 evnScr)
    (sbSeq1 (sbClear 38 evnS)
      (sbSeq2 (sbUnpackPairTotal 38 evnPay evnNc evnPayTl evnScr)
        (sbSeq2 (sbUnpackPairTotal 38 evnNeg evnNt evnNegTl evnScr)
          (sbSeq1 (sbPackPair 38 evnNc evnNt evnTmp evnScr)
            (sbSeq1 (sbClear 38 evnNc)
              (sbSeq1 (sbClear 38 evnNt)
                (sbSeq1 (.push evnU2 false)
                  (sbSeq1 (sbPackPair 38 evnU2 evnTmp evnU3 evnScr)
                    (sbSeq1 (sbClear 38 evnU2)
                      (sbSeq1 (sbClear 38 evnTmp)
                        (sbSeq1 (sbPackPair 38 evnU1 evnU3 evnTmp evnScr)
                          (sbSeq1 (sbClear 38 evnU1)
                            (sbSeq1 (sbClear 38 evnU3)
                              (sbSeq1 (sbPackPair 38 evnSRest evnD evnU1 evnScr)
                                (sbSeq1 (sbClear 38 evnD)
                                  (sbSeq1 (sbPackPair 38 evnU1 evnTmp evnSubArg evnScr)
                                    (sbSeq1 (sbClear 38 evnU1)
                                      (sbSeq1 (sbClear 38 evnTmp)
                                        (sbSeq2 callSub
                                          (sbSeq1 (sbClear 38 evnSubArg)
                                            (sbSeq1 (sbMoveWord 38 evnNext evnD evnScr)
                                              (sbSeq1 (sbMoveWord 38 evnSTl evnSCur evnScr)
                                                (sbSeq1 (sbMoveWord 38 evnPayTl evnPay evnScr)
                                                  (sbSeq1 (sbMoveWord 38 evnNegTl evnNeg evnScr)
                                                    (sbRet (1 : Fin 2)))))))
                                          evnSetFail))))))))))))))))
          evnSetFail)
        evnSetFail))

private def evalNegStepSB (cw kw : Nat) (pSub : BinaryMachine.Program) (cSub kSub : Nat) :
    StackBlock 38 2 :=
  let chkLen := sbCheckPolyLen true 38 cw kw evnQ evnS evnU1 evnU2 evnU3 evnU4 evnScr evnScr2
  let skipStep : StackBlock 38 2 :=
    sbSeq1 (sbClear 38 evnS)
      (sbSeq1 (sbMoveWord 38 evnSTl evnSCur evnScr) (sbRet (1 : Fin 2)))
  sbSeq2 (sbIsNil 38 evnSCur)
    (sbSeq2 (sbIsNil 38 evnPay)
      (sbSeq2 (sbIsNil 38 evnNeg) (sbRet (0 : Fin 2)) evnSetFail)
      evnSetFail)
    (sbSeq2 (sbUnpackPairTotal 38 evnSCur evnS evnSTl evnScr)
      (sbSeq2 chkLen (evnAcceptSB pSub cSub kSub) skipStep)
      evnSetFail)

private def evalNegSB (cw kw : Nat) (pSub : BinaryMachine.Program) (cSub kSub : Nat) :
    StackBlock 38 2 :=
  sbSeq2 (sbUnpackPairTotal 38 evnArg evnTmp evnU1 evnScr)
    (sbSeq2 (sbUnpackPairTotal 38 evnTmp evnSRest evnD evnScr)
      (sbSeq2 (sbUnpackPairTotal 38 evnU1 evnU2 evnU3 evnScr)
        (sbSeq2 (sbUnpackPairTotal 38 evnU2 evnQ evnSCur evnScr)
          (sbSeq2 (sbUnpackPairTotal 38 evnU3 evnPay evnNeg evnScr)
            (sbSeq1 (.loop (evalNegStepSB cw kw pSub cSub kSub))
              (sbIfPop evnFail
                (sbSeq1 (sbMoveWord 38 evnD evnOut evnScr) (sbRet (0 : Fin 2)))
                (sbRet (1 : Fin 2))
                (sbRet (1 : Fin 2))))
            (sbRet (1 : Fin 2)))
          (sbRet (1 : Fin 2)))
        (sbRet (1 : Fin 2)))
      (sbRet (1 : Fin 2)))
    (sbRet (1 : Fin 2))

private def evnStepK (C D Cc Dc argL : Nat) : Nat :=
  C * 16 ^ D * (argL + 2) ^ D + Cc * 4 ^ Dc * (argL + 2) ^ Dc + 800 * (argL + 2)

private def evnAcceptPreState (sRest q dEnc s sTl curPay curNeg : Word) : SBState 38 := fun r =>
  if r = evnSRest then sRest else if r = evnQ then q else if r = evnD then dEnc
  else if r = evnS then s else if r = evnSTl then sTl
  else if r = evnPay then curPay else if r = evnNeg then curNeg else []

private lemma evnAccept_step_cost
    (bdMax1 argL sL stlL payL ncL paytlL negL ntL negtlL dL qL sRestL nextL callBd : Nat)
    (hcall : callBd ≤ bdMax1)
    (h2s : 2 * sL + stlL < argL) (hdn : dL + negL ≤ argL) (hpay : payL ≤ argL)
    (hsR : sRestL ≤ argL) (hq : qL ≤ argL)
    (hP : 2 * ncL + paytlL + 1 = payL)
    (hN : 2 * ntL + negtlL + 1 = negL)
    (hbd : nextL ≤ dL + ntL) :
    let pktL := 2 * (2 * qL + sL + 1) + (2 * 1 + (2 * ncL + ntL + 1) + 1) + 1
    14 * qL + 7 * sL + 20 + (2 * sL + 2 +
      (20 * payL + 30 + (20 * negL + 30 + (14 * ncL + 7 * ntL + 20 + (2 * ncL + 2 +
        (2 * ntL + 2 + (1 + (14 * 1 + 7 * (2 * ncL + ntL + 1) + 20 + (2 * 1 + 2 +
          (2 * (2 * ncL + ntL + 1) + 2 +
            (14 * (2 * qL + sL + 1) + 7 * (2 * 1 + (2 * ncL + ntL + 1) + 1) + 20 +
              (2 * (2 * qL + sL + 1) + 2 + (2 * (2 * 1 + (2 * ncL + ntL + 1) + 1) + 2 +
                (14 * sRestL + 7 * dL + 20 + (2 * dL + 2 +
                  (14 * (2 * sRestL + dL + 1) + 7 * pktL + 20 +
                    (2 * (2 * sRestL + dL + 1) + 2 + (2 * pktL + 2 +
                      (callBd + (2 * (2 * (2 * sRestL + dL + 1) + pktL + 1) + 2 +
                        (6 * nextL + 4 + (6 * stlL + 4 + (6 * paytlL + 4 +
                          (6 * negtlL + 4 + 1)))))))))))))))))))))))) ≤
    bdMax1 + 600 * (argL + 2) := by
  intro pktL
  have h2s' : 2 * sL ≤ argL := by omega
  have h2nc : 2 * ncL ≤ payL := by omega
  have h2nt : 2 * ntL ≤ negL := by omega
  dsimp only [pktL] at *
  linarith

private lemma evnAccept_exit_cost
    (bdMax1 argL sL payL negL ncL ntL dL qL sRestL callBd : Nat)
    (hcall : callBd ≤ bdMax1)
    (h2s : 2 * sL ≤ argL) (hdn : dL + negL ≤ argL) (hpay : payL ≤ argL)
    (hsR : sRestL ≤ argL) (hq : qL ≤ argL)
    (hP : ncL ≤ payL) (hN : ntL ≤ negL) :
    let pktL := 2 * (2 * qL + sL + 1) + (2 * 1 + (2 * ncL + ntL + 1) + 1) + 1
    14 * qL + 7 * sL + 20 + (2 * sL + 2 +
      (20 * payL + 30 + (20 * negL + 30 + (14 * ncL + 7 * ntL + 20 + (2 * ncL + 2 +
        (2 * ntL + 2 + (1 + (14 * 1 + 7 * (2 * ncL + ntL + 1) + 20 + (2 * 1 + 2 +
          (2 * (2 * ncL + ntL + 1) + 2 +
            (14 * (2 * qL + sL + 1) + 7 * (2 * 1 + (2 * ncL + ntL + 1) + 1) + 20 +
              (2 * (2 * qL + sL + 1) + 2 + (2 * (2 * 1 + (2 * ncL + ntL + 1) + 1) + 2 +
                (14 * sRestL + 7 * dL + 20 + (2 * dL + 2 +
                  (14 * (2 * sRestL + dL + 1) + 7 * pktL + 20 +
                    (2 * (2 * sRestL + dL + 1) + 2 + (2 * pktL + 2 +
                      (callBd + (1 + 1)))))))))))))))))))) ≤
    bdMax1 + 600 * (argL + 2) := by
  intro pktL
  dsimp only [pktL] at *
  linarith

private lemma evn_skip_step_cost
    (bdMax1 bdMax2 argL scL sL stlL chkBd : Nat)
    (hchk : chkBd ≤ bdMax2) (hsc : scL ≤ argL) (hS : 2 * sL + stlL + 1 = scL) :
    3 + (20 * scL + 30 + (chkBd + (2 * sL + 2 + (6 * stlL + 4 + 1)))) ≤
    (scL - stlL) * (bdMax1 + bdMax2 + 800 * (argL + 2)) := by
  have hsub : 1 ≤ scL - stlL := by omega
  have h1 : bdMax1 + bdMax2 + 800 * (argL + 2) ≤
      (scL - stlL) * (bdMax1 + bdMax2 + 800 * (argL + 2)) := by
    have := Nat.mul_le_mul_right (bdMax1 + bdMax2 + 800 * (argL + 2)) hsub
    rwa [Nat.one_mul] at this
  linarith

private lemma evn_accept_lift_step
    (bdMax1 bdMax2 argL scL stlL chkBd accBd : Nat)
    (hchk : chkBd ≤ bdMax2) (hacc : accBd ≤ bdMax1 + 600 * (argL + 2))
    (hsc : scL ≤ argL) (hsub1 : 1 ≤ scL - stlL) :
    3 + (20 * scL + 30 + (chkBd + accBd)) ≤
    (scL - stlL) * (bdMax1 + bdMax2 + 800 * (argL + 2)) := by
  have h1 : bdMax1 + bdMax2 + 800 * (argL + 2) ≤
      (scL - stlL) * (bdMax1 + bdMax2 + 800 * (argL + 2)) := by
    have := Nat.mul_le_mul_right (bdMax1 + bdMax2 + 800 * (argL + 2)) hsub1
    rwa [Nat.one_mul] at this
  linarith

private lemma evn_accept_lift_exit
    (bdMax1 bdMax2 argL scL chkBd accBd : Nat)
    (hchk : chkBd ≤ bdMax2) (hacc : accBd ≤ bdMax1 + 600 * (argL + 2))
    (hsc : scL ≤ argL) :
    3 + (20 * scL + 30 + (chkBd + accBd)) ≤
    (scL + 1) * (bdMax1 + bdMax2 + 800 * (argL + 2)) + 2 := by
  have h1 : bdMax1 + bdMax2 + 800 * (argL + 2) ≤
      (scL + 1) * (bdMax1 + bdMax2 + 800 * (argL + 2)) := by
    have := Nat.mul_le_mul_right (bdMax1 + bdMax2 + 800 * (argL + 2)) (show 1 ≤ scL + 1 by omega)
    rwa [Nat.one_mul] at this
  linarith

private def EvnInv (sa : SBState 38) (sRest q dEnc curS curPay curNeg : Word) : Prop :=
  (∀ r : Fin 38, r.val < 12 → sa r = []) ∧
  sa evnSRest = sRest ∧ sa evnQ = q ∧ sa evnD = dEnc ∧
  sa evnSCur = curS ∧ sa evnPay = curPay ∧ sa evnNeg = curNeg ∧
  ∀ r : Fin 38, 12 ≤ r.val →
    r ≠ evnSRest → r ≠ evnQ → r ≠ evnD → r ≠ evnSCur → r ≠ evnPay → r ≠ evnNeg → sa r = []

private lemma evn_clean {sa : SBState 38} {sRest q dEnc curS curPay curNeg : Word}
    (h : EvnInv sa sRest q dEnc curS curPay curNeg)
    {r : Fin 38} (hr1 : r ≠ evnSRest) (hr2 : r ≠ evnQ) (hr3 : r ≠ evnD)
    (hr4 : r ≠ evnSCur) (hr5 : r ≠ evnPay) (hr6 : r ≠ evnNeg) : sa r = [] := by
  rcases h with ⟨hlo, _, _, _, _, _, _, hhi⟩
  by_cases hlt : r.val < 12
  · exact hlo r hlt
  · exact hhi r (by omega) hr1 hr2 hr3 hr4 hr5 hr6

private lemma evnInv_of_fn {sa : SBState 38} {sRest q dEnc curS curPay curNeg : Word}
    (h : sa = fun r : Fin 38 =>
      if r = evnSRest then sRest else if r = evnQ then q else if r = evnD then dEnc
      else if r = evnSCur then curS else if r = evnPay then curPay
      else if r = evnNeg then curNeg else []) :
    EvnInv sa sRest q dEnc curS curPay curNeg := by
  refine ⟨fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r _ hr1 hr2 hr3 hr4 hr5 hr6 => ?_⟩
  · rw [h]; simp [evnSRest, evnQ, evnD, evnSCur, evnPay, evnNeg, Fin.ext_iff,
      show r.val ≠ 14 by omega, show r.val ≠ 16 by omega, show r.val ≠ 15 by omega,
      show r.val ≠ 17 by omega, show r.val ≠ 18 by omega, show r.val ≠ 19 by omega]
  · rw [h]; simp
  · rw [h]; simp [evnQ, evnSRest]
  · rw [h]; simp [evnD, evnSRest, evnQ]
  · rw [h]; simp [evnSCur, evnSRest, evnQ, evnD]
  · rw [h]; simp [evnPay, evnSRest, evnQ, evnD, evnSCur]
  · rw [h]; simp [evnNeg, evnSRest, evnQ, evnD, evnSCur, evnPay]
  · rw [h]; simp [hr1, hr2, hr3, hr4, hr5, hr6]

private lemma evnAcceptStep_spec
    (subFn : Word → Option Word)
    (pSub : BinaryMachine.Program) (cSub kSub C D : Nat)
    (hBd : EvalSubResBounded subFn)
    (hCall : ∀ (st : SBState 38), (∀ r : Fin 38, r.val < 12 → st r = []) →
      st evnNext = [] → st evnIdx = [] → st evnTmp = [] → st evnCall = [] → st evnScr = [] →
      match subFn (st evnSubArg) with
      | none => SB (sbCallWordFn 26 pSub cSub kSub evnSubArg evnNext evnIdx evnTmp evnCall evnScr) st 1 st
          (C * ((st evnSubArg).length + 2) ^ D)
      | some w => SB (sbCallWordFn 26 pSub cSub kSub evnSubArg evnNext evnIdx evnTmp evnCall evnScr) st 0
          (sbUpd st evnNext w) (C * ((st evnSubArg).length + 2) ^ D))
    (argL : Nat) (sRest q dEnc s sTl curPay curNeg : Word)
    (hsR : sRest.length ≤ argL) (hqL : q.length ≤ argL)
    (h2s : 2 * s.length + sTl.length < argL) (hdnL : dEnc.length + curNeg.length ≤ argL)
    (hpayL : curPay.length ≤ argL) :
    ∃ (qb : Fin 2) (sf1 : SBState 38) (bd : Nat),
      sf1 evnOut = [] ∧ sf1 evnScr = [] ∧
      (match unpackPairProof curPay, unpackPairProof curNeg with
       | some (nc, payTl), some (nt, negTl) =>
           match subFn (pairPacket (pairPacket sRest dEnc)
               (pairPacket (pairPacket q s) (pairPacket [false] (pairPacket nc nt)))) with
           | none => qb = 0 ∧ sf1 evnFail = [true] ∧ bd ≤ C * 16 ^ D * (argL + 2) ^ D + 600 * (argL + 2)
           | some nextDEnc => qb = 1 ∧ EvnInv sf1 sRest q nextDEnc sTl payTl negTl ∧
               nextDEnc.length + negTl.length ≤ argL ∧ bd ≤ C * 16 ^ D * (argL + 2) ^ D + 600 * (argL + 2)
       | _, _ => qb = 0 ∧ sf1 evnFail = [true] ∧ bd ≤ 600 * (argL + 2)) ∧
      SB (evnAcceptSB pSub cSub kSub) (evnAcceptPreState sRest q dEnc s sTl curPay curNeg) qb sf1 bd := by
  let s1' := evnAcceptPreState sRest q dEnc s sTl curPay curNeg
  have hs1' : ∀ r : Fin 38, r ≠ evnSRest → r ≠ evnQ → r ≠ evnD → r ≠ evnS → r ≠ evnSTl →
      r ≠ evnPay → r ≠ evnNeg → s1' r = [] := fun r h1 h2 h3 h4 h5 h6 h7 => by
    simp [s1', evnAcceptPreState, h1, h2, h3, h4, h5, h6, h7]
  have ep0 := sb_packPair (k := 38) (u := evnQ) (r_v := evnS) (out := evnU1) (scr := evnScr)
    (by decide) (by decide) (by decide) (by decide) (by decide) s1'
    (hs1' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [show s1' evnQ = q by simp [s1', evnAcceptPreState, evnQ, evnSRest],
    show s1' evnS = s by simp [s1', evnAcceptPreState, evnS, evnSRest, evnQ, evnD],
    hs1' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
    List.append_nil] at ep0
  let s1a := sbUpd s1' evnU1 (pairProof q s)
  have ecS := sb_clear evnS s1a
  rw [show s1a evnS = s by simp [s1a, s1', evnAcceptPreState, evnS, evnSRest, evnQ, evnD, evnU1]] at ecS
  let s2 := sbUpd s1a evnS []
  obtain ⟨s3, e3, h3s, h3n⟩ := sb_unpackPairTotal (k := 38) (pkt := evnPay) (rU := evnNc)
    (rV := evnPayTl) (rScr := evnScr) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) s2
    (by simp [s2, s1a, sbUpd,
      hs1' evnNc (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
    (by simp [s2, s1a, sbUpd,
      hs1' evnPayTl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
    (by simp [s2, s1a, sbUpd,
      hs1' evnScr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
  rw [show s2 evnPay = curPay by simp [s2, s1a, s1', sbUpd, evnAcceptPreState, evnPay, evnSRest, evnQ, evnD, evnS,
    evnSTl, evnU1]] at e3 h3s h3n
  cases huP : unpackPairProof curPay with
  | none =>
      rw [huP] at e3; rw [h3n huP] at e3
      let s3' := sbUpd s2 evnPay []
      have ep := sb_push evnFail true s3'
      rw [show s3' evnFail = [] by
        simp [s3', s2, s1a, sbUpd,
          hs1' evnFail (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]] at ep
      refine ⟨0, sbUpd s3' evnFail [true], _,
        by simp [s3', s2, s1a, sbUpd,
          hs1' evnOut (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
        by simp [s3', s2, s1a, sbUpd,
          hs1' evnScr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
        ?_, sb_seq1 ep0 (sb_seq1 ecS (sb_seq2_1 e3 (sb_seq1 ep (sb_ret (0 : Fin 2) _))))⟩
      dsimp only; rw [sbUpd_self]
      cases unpackPairProof curNeg <;> exact ⟨rfl, rfl, by omega⟩
  | some prP =>
      rcases prP with ⟨nc, payTl⟩
      have heqP := unpackPairProof_eq_pair' huP
      have hPsum : 2 * nc.length + payTl.length + 1 = curPay.length := by rw [heqP, pairPacket_length]
      rw [huP] at e3; rw [h3s nc payTl huP] at e3
      let s3' := sbUpd (sbUpd (sbUpd s2 evnPay []) evnNc nc) evnPayTl payTl
      obtain ⟨s4, e4, h4s, h4n⟩ := sb_unpackPairTotal (k := 38) (pkt := evnNeg) (rU := evnNt)
        (rV := evnNegTl) (rScr := evnScr) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) s3'
        (by simp [s3', s2, s1a, sbUpd,
          hs1' evnNt (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
        (by simp [s3', s2, s1a, sbUpd,
          hs1' evnNegTl (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
        (by simp [s3', s2, s1a, sbUpd,
          hs1' evnScr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
      rw [show s3' evnNeg = curNeg by
        simp only [s3', s2, s1a, s1', sbUpd, evnAcceptPreState,
          show evnNeg ≠ evnPayTl by decide, show evnNeg ≠ evnNc by decide,
          show evnNeg ≠ evnPay by decide, show evnNeg ≠ evnS by decide,
          show evnNeg ≠ evnU1 by decide, show evnNeg ≠ evnSTl by decide,
          show evnNeg ≠ evnD by decide, show evnNeg ≠ evnQ by decide,
          show evnNeg ≠ evnSRest by decide, ↓reduceIte]] at e4 h4s h4n
      cases huN : unpackPairProof curNeg with
      | none =>
          rw [huN] at e4; rw [h4n huN] at e4
          let s4' := sbUpd s3' evnNeg []
          have ep := sb_push evnFail true s4'
          rw [show s4' evnFail = [] by
            simp [s4', s3', s2, s1a, sbUpd,
              hs1' evnFail (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]] at ep
          refine ⟨0, sbUpd s4' evnFail [true], _,
            by simp [s4', s3', s2, s1a, sbUpd,
              hs1' evnOut (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
            by simp [s4', s3', s2, s1a, sbUpd,
              hs1' evnScr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
            ?_, sb_seq1 ep0 (sb_seq1 ecS (sb_seq2_0 e3 (sb_seq2_1 e4 (sb_seq1 ep (sb_ret (0 : Fin 2) _)))))⟩
          dsimp only; rw [sbUpd_self]; exact ⟨rfl, rfl, by omega⟩
      | some prN =>
          rcases prN with ⟨nt, negTl⟩
          have heqN := unpackPairProof_eq_pair' huN
          have hNsum : 2 * nt.length + negTl.length + 1 = curNeg.length := by rw [heqN, pairPacket_length]
          rw [huN] at e4; rw [h4s nt negTl huN] at e4
          let s4' := sbUpd (sbUpd (sbUpd s3' evnNeg []) evnNt nt) evnNegTl negTl
          have ep1 := sb_packPair (k := 38) (u := evnNc) (r_v := evnNt) (out := evnTmp) (scr := evnScr)
            (by decide) (by decide) (by decide) (by decide) (by decide) s4'
            (by simp [s4', s3', s2, s1a, sbUpd,
              hs1' evnScr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
          rw [show s4' evnNc = nc by simp [s4', s3', sbUpd],
            show s4' evnNt = nt by simp [s4', sbUpd],
            show s4' evnTmp = [] by simp [s4', s3', s2, s1a, sbUpd,
              hs1' evnTmp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
            List.append_nil] at ep1
          let s5 := sbUpd s4' evnTmp (pairProof nc nt)
          have ec1 := sb_clear evnNc s5; rw [show s5 evnNc = nc by simp [s5, s4', s3', sbUpd]] at ec1
          let s6 := sbUpd s5 evnNc []
          have ec2 := sb_clear evnNt s6; rw [show s6 evnNt = nt by simp [s6, s5, s4', sbUpd]] at ec2
          let s7 := sbUpd s6 evnNt []
          have epu := sb_push evnU2 false s7
          rw [show s7 evnU2 = [] by simp [s7, s6, s5, s4', s3', s2, s1a, sbUpd,
            hs1' evnU2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]] at epu
          let s8 := sbUpd s7 evnU2 [false]
          have ep2 := sb_packPair (k := 38) (u := evnU2) (r_v := evnTmp) (out := evnU3) (scr := evnScr)
            (by decide) (by decide) (by decide) (by decide) (by decide) s8
            (by simp [s8, s7, s6, s5, s4', s3', s2, s1a, sbUpd,
              hs1' evnScr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
          rw [show s8 evnU2 = [false] by simp [s8],
            show s8 evnTmp = pairProof nc nt by simp [s8, s7, s6, s5, sbUpd],
            show s8 evnU3 = [] by simp [s8, s7, s6, s5, s4', s3', s2, s1a, sbUpd,
              hs1' evnU3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
            List.append_nil] at ep2
          let s9 := sbUpd s8 evnU3 (pairProof [false] (pairProof nc nt))
          have ec3 := sb_clear evnU2 s9; rw [show s9 evnU2 = [false] by simp [s9, s8]] at ec3
          let s10 := sbUpd s9 evnU2 []
          have ec4 := sb_clear evnTmp s10
          rw [show s10 evnTmp = pairProof nc nt by simp [s10, s9, s8, s7, s6, s5, sbUpd]] at ec4
          let s11 := sbUpd s10 evnTmp []
          have ep3 := sb_packPair (k := 38) (u := evnU1) (r_v := evnU3) (out := evnTmp) (scr := evnScr)
            (by decide) (by decide) (by decide) (by decide) (by decide) s11
            (by simp [s11, s10, s9, s8, s7, s6, s5, s4', s3', s2, s1a, sbUpd,
              hs1' evnScr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
          rw [show s11 evnU1 = pairProof q s by simp [s11, s10, s9, s8, s7, s6, s5, s4', s3', s2, s1a, sbUpd],
            show s11 evnU3 = pairProof [false] (pairProof nc nt) by simp [s11, s10, s9, sbUpd],
            show s11 evnTmp = [] by simp [s11, s10], List.append_nil] at ep3
          let pktW := pairPacket (pairPacket q s) (pairPacket [false] (pairPacket nc nt))
          let s12 := sbUpd s11 evnTmp pktW
          have ec5 := sb_clear evnU1 s12
          rw [show s12 evnU1 = pairProof q s by simp [s12, s11, s10, s9, s8, s7, s6, s5, s4', s3', s2, s1a,
            sbUpd]] at ec5
          let s13 := sbUpd s12 evnU1 []
          have ec6 := sb_clear evnU3 s13
          rw [show s13 evnU3 = pairProof [false] (pairProof nc nt) by simp [s13, s12, s11, s10, s9, sbUpd]] at ec6
          let s14 := sbUpd s13 evnU3 []
          have ep4 := sb_packPair (k := 38) (u := evnSRest) (r_v := evnD) (out := evnU1) (scr := evnScr)
            (by decide) (by decide) (by decide) (by decide) (by decide) s14
            (by simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4', s3', s2, s1a, sbUpd,
              hs1' evnScr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
          rw [show s14 evnSRest = sRest by
              simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4', s3', s2, s1a, s1', sbUpd, evnAcceptPreState,
                show evnSRest ≠ evnU3 by decide, show evnSRest ≠ evnU1 by decide, show evnSRest ≠ evnTmp by decide,
                show evnSRest ≠ evnU2 by decide, show evnSRest ≠ evnNt by decide, show evnSRest ≠ evnNc by decide,
                show evnSRest ≠ evnNegTl by decide, show evnSRest ≠ evnNeg by decide,
                show evnSRest ≠ evnPayTl by decide, show evnSRest ≠ evnPay by decide,
                show evnSRest ≠ evnS by decide, ↓reduceIte],
            show s14 evnD = dEnc by
              simp only [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4', s3', s2, s1a, s1', sbUpd, evnAcceptPreState,
                show evnD ≠ evnU3 by decide, show evnD ≠ evnU1 by decide, show evnD ≠ evnTmp by decide,
                show evnD ≠ evnU2 by decide, show evnD ≠ evnNt by decide, show evnD ≠ evnNc by decide,
                show evnD ≠ evnNegTl by decide, show evnD ≠ evnNeg by decide,
                show evnD ≠ evnPayTl by decide, show evnD ≠ evnPay by decide,
                show evnD ≠ evnS by decide, show evnD ≠ evnQ by decide, show evnD ≠ evnSRest by decide, ↓reduceIte],
            show s14 evnU1 = [] by simp [s14, s13, sbUpd], List.append_nil] at ep4
          let s15 := sbUpd s14 evnU1 (pairProof sRest dEnc)
          have ec7 := sb_clear evnD s15
          rw [show s15 evnD = dEnc by
            simp only [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4', s3', s2, s1a, s1', sbUpd,
              evnAcceptPreState,
              show evnD ≠ evnU1 by decide, show evnD ≠ evnU3 by decide, show evnD ≠ evnTmp by decide,
              show evnD ≠ evnU2 by decide, show evnD ≠ evnNt by decide, show evnD ≠ evnNc by decide,
              show evnD ≠ evnNegTl by decide, show evnD ≠ evnNeg by decide,
              show evnD ≠ evnPayTl by decide, show evnD ≠ evnPay by decide,
              show evnD ≠ evnS by decide, show evnD ≠ evnQ by decide, show evnD ≠ evnSRest by decide,
                ↓reduceIte]] at ec7
          let s16 := sbUpd s15 evnD []
          have ep5 := sb_packPair (k := 38) (u := evnU1) (r_v := evnTmp) (out := evnSubArg) (scr := evnScr)
            (by decide) (by decide) (by decide) (by decide) (by decide) s16
            (by simp [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4', s3', s2, s1a, sbUpd,
              hs1' evnScr (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
          rw [show s16 evnU1 = pairProof sRest dEnc by simp [s16, s15, sbUpd],
            show s16 evnTmp = pktW by simp [s16, s15, s14, s13, s12, sbUpd],
            show s16 evnSubArg = [] by simp [s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4', s3', s2, s1a,
              sbUpd,
              hs1' evnSubArg (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
            List.append_nil] at ep5
          let subArg := pairPacket (pairPacket sRest dEnc) pktW
          let s17 := sbUpd s16 evnSubArg subArg
          have ec8 := sb_clear evnU1 s17
          rw [show s17 evnU1 = pairProof sRest dEnc by simp [s17, s16, s15, sbUpd]] at ec8
          let s18 := sbUpd s17 evnU1 []
          have ec9 := sb_clear evnTmp s18
          rw [show s18 evnTmp = pktW by simp [s18, s17, s16, s15, s14, s13, s12, sbUpd]] at ec9
          let s19 := sbUpd s18 evnTmp []
          have hs19_eq : s19 = fun r : Fin 38 =>
              if r = evnSubArg then subArg else if r = evnSRest then sRest
              else if r = evnQ then q else if r = evnSTl then sTl
              else if r = evnPayTl then payTl else if r = evnNegTl then negTl else [] := by
            funext r
            by_cases r1 : r = evnTmp
            · subst r1
              simp [s19, show evnTmp ≠ evnSubArg by decide, show evnTmp ≠ evnSRest by decide,
                show evnTmp ≠ evnQ by decide, show evnTmp ≠ evnSTl by decide, show evnTmp ≠ evnPayTl by decide,
                show evnTmp ≠ evnNegTl by decide]
            by_cases r2 : r = evnU1
            · subst r2
              simp [s19, s18, sbUpd, show evnU1 ≠ evnSubArg by decide, show evnU1 ≠ evnSRest by decide,
                show evnU1 ≠ evnQ by decide, show evnU1 ≠ evnSTl by decide, show evnU1 ≠ evnPayTl by decide,
                show evnU1 ≠ evnNegTl by decide]
            by_cases r3 : r = evnSubArg; · subst r3; simp [s19, s18, s17, sbUpd, subArg, pktW, pairPacket]
            by_cases r4 : r = evnD
            · subst r4
              simp [s19, s18, s17, s16, sbUpd, show evnD ≠ evnSubArg by decide, show evnD ≠ evnSRest by decide,
                show evnD ≠ evnQ by decide, show evnD ≠ evnSTl by decide, show evnD ≠ evnPayTl by decide,
                show evnD ≠ evnNegTl by decide]
            by_cases r5 : r = evnU3
            · subst r5
              simp [s19, s18, s17, s16, s15, s14, sbUpd, show evnU3 ≠ evnSubArg by decide,
                show evnU3 ≠ evnSRest by decide, show evnU3 ≠ evnQ by decide, show evnU3 ≠ evnSTl by decide,
                show evnU3 ≠ evnPayTl by decide, show evnU3 ≠ evnNegTl by decide]
            by_cases r6 : r = evnU2
            · subst r6
              simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, sbUpd, show evnU2 ≠ evnSubArg by decide,
                show evnU2 ≠ evnSRest by decide, show evnU2 ≠ evnQ by decide, show evnU2 ≠ evnSTl by decide,
                show evnU2 ≠ evnPayTl by decide, show evnU2 ≠ evnNegTl by decide]
            by_cases r7 : r = evnNt
            · subst r7
              simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, sbUpd,
                show evnNt ≠ evnSubArg by decide, show evnNt ≠ evnSRest by decide, show evnNt ≠ evnQ by decide,
                show evnNt ≠ evnSTl by decide, show evnNt ≠ evnPayTl by decide, show evnNt ≠ evnNegTl by decide]
            by_cases r8 : r = evnNc
            · subst r8
              simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, sbUpd,
                show evnNc ≠ evnSubArg by decide, show evnNc ≠ evnSRest by decide, show evnNc ≠ evnQ by decide,
                show evnNc ≠ evnSTl by decide, show evnNc ≠ evnPayTl by decide, show evnNc ≠ evnNegTl by decide]
            by_cases r9 : r = evnNegTl
            · subst r9
              simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4', sbUpd,
                show evnNegTl ≠ evnSubArg by decide, show evnNegTl ≠ evnSRest by decide, show evnNegTl ≠ evnQ by decide,
                show evnNegTl ≠ evnSTl by decide, show evnNegTl ≠ evnPayTl by decide]
            by_cases r10 : r = evnNeg
            · subst r10
              simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4', sbUpd,
                show evnNeg ≠ evnSubArg by decide, show evnNeg ≠ evnSRest by decide, show evnNeg ≠ evnQ by decide,
                show evnNeg ≠ evnSTl by decide, show evnNeg ≠ evnPayTl by decide, show evnNeg ≠ evnNegTl by decide]
            by_cases r11 : r = evnPayTl
            · subst r11
              simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4', s3', sbUpd,
                show evnPayTl ≠ evnSubArg by decide, show evnPayTl ≠ evnSRest by decide, show evnPayTl ≠ evnQ by decide,
                show evnPayTl ≠ evnSTl by decide]
            by_cases r12 : r = evnPay
            · subst r12
              simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4', s3', sbUpd,
                show evnPay ≠ evnSubArg by decide, show evnPay ≠ evnSRest by decide, show evnPay ≠ evnQ by decide,
                show evnPay ≠ evnSTl by decide, show evnPay ≠ evnPayTl by decide, show evnPay ≠ evnNegTl by decide]
            by_cases r13 : r = evnS
            · subst r13
              simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4', s3', s2, sbUpd,
                show evnS ≠ evnSubArg by decide, show evnS ≠ evnSRest by decide, show evnS ≠ evnQ by decide,
                show evnS ≠ evnSTl by decide, show evnS ≠ evnPayTl by decide, show evnS ≠ evnNegTl by decide]
            by_cases r14 : r = evnSTl
            · subst r14
              simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4', s3', s2, s1a, s1', sbUpd,
                evnAcceptPreState, show evnSTl ≠ evnSubArg by decide, show evnSTl ≠ evnSRest by decide,
                show evnSTl ≠ evnQ by decide, show evnSTl ≠ evnD by decide, show evnSTl ≠ evnS by decide]
            by_cases r15 : r = evnSCur
            · subst r15
              simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4', s3', s2, s1a, s1', sbUpd,
                evnAcceptPreState, show evnSCur ≠ evnSubArg by decide, show evnSCur ≠ evnSRest by decide,
                show evnSCur ≠ evnQ by decide, show evnSCur ≠ evnD by decide, show evnSCur ≠ evnS by decide,
                show evnSCur ≠ evnSTl by decide, show evnSCur ≠ evnPay by decide, show evnSCur ≠ evnNeg by decide,
                show evnSCur ≠ evnPayTl by decide, show evnSCur ≠ evnNegTl by decide]
            have hrest : s19 r = s1' r := by
              simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4', s3', s2, s1a,
                sbUpd_ne _ r1, sbUpd_ne _ r2, sbUpd_ne _ r3, sbUpd_ne _ r4, sbUpd_ne _ r5,
                sbUpd_ne _ r6, sbUpd_ne _ r7, sbUpd_ne _ r8, sbUpd_ne _ r9, sbUpd_ne _ r10,
                sbUpd_ne _ r11, sbUpd_ne _ r12, sbUpd_ne _ r13]
            rw [hrest]; simp only [r3, r9, r11, r14, ↓reduceIte]
            by_cases hR : r = evnSRest; · subst hR; simp [s1', evnAcceptPreState, evnSRest]
            by_cases hQ : r = evnQ; · subst hQ; simp [s1', evnAcceptPreState, show evnQ ≠ evnSRest by decide]
            simp [s1', evnAcceptPreState, hR, hQ, r4, r14, r13, r12, r10]
          have ecall := hCall s19
            (fun r hr => by rw [hs19_eq]; simp [evnSubArg, evnSRest, evnQ, evnSTl, evnPayTl, evnNegTl,
              Fin.ext_iff, show r.val ≠ 26 by omega, show r.val ≠ 14 by omega, show r.val ≠ 16 by omega,
              show r.val ≠ 21 by omega, show r.val ≠ 23 by omega, show r.val ≠ 25 by omega])
            (by rw [hs19_eq]; simp [evnNext, evnSubArg, evnSRest, evnQ, evnSTl, evnPayTl, evnNegTl])
            (by rw [hs19_eq]; simp [evnIdx, evnSubArg, evnSRest, evnQ, evnSTl, evnPayTl, evnNegTl])
            (by rw [hs19_eq]; simp [evnTmp, evnSubArg, evnSRest, evnQ, evnSTl, evnPayTl, evnNegTl])
            (by rw [hs19_eq]; simp [evnCall, evnSubArg, evnSRest, evnQ, evnSTl, evnPayTl, evnNegTl])
            (by rw [hs19_eq]; simp [evnScr, evnSubArg, evnSRest, evnQ, evnSTl, evnPayTl, evnNegTl])
          have hs19_arg : s19 evnSubArg = subArg := by rw [hs19_eq]; simp
          rw [hs19_arg] at ecall
          have hsub_bd : subArg.length + 2 ≤ 16 * (argL + 2) := by
            dsimp only [subArg, pktW]; simp only [pairPacket_length, List.length_cons, List.length_nil]
            omega
          have hcall_bd : C * (subArg.length + 2) ^ D ≤ C * 16 ^ D * (argL + 2) ^ D := by
            have h1 := Nat.mul_le_mul_left C (Nat.pow_le_pow_left hsub_bd D)
            rw [Nat.mul_pow] at h1; simpa [Nat.mul_assoc] using h1
          have hpp_nc : (pairProof nc nt).length = 2 * nc.length + nt.length + 1 := pairProof_length _ _
          have hpp_f : (pairProof [false] (pairProof nc nt)).length =
              2 * 1 + (2 * nc.length + nt.length + 1) + 1 := by
            rw [pairProof_length, hpp_nc]; simp
          have hpp_qs : (pairProof q s).length = 2 * q.length + s.length + 1 := pairProof_length _ _
          have hpp_pkt : pktW.length =
              2 * (2 * q.length + s.length + 1) + (2 * 1 + (2 * nc.length + nt.length + 1) + 1) + 1 := by
            dsimp only [pktW]; rw [pairPacket_length, pairPacket_length, pairPacket_length]
            simp [List.length_cons, List.length_nil]
          have hpp_sd : (pairProof sRest dEnc).length = 2 * sRest.length + dEnc.length + 1 := pairProof_length _ _
          have hpp_sub : subArg.length =
              2 * (2 * sRest.length + dEnc.length + 1) +
                (2 * (2 * q.length + s.length + 1) + (2 * 1 + (2 * nc.length + nt.length + 1) + 1) + 1) + 1 := by
            dsimp only [subArg]; rw [pairPacket_length, hpp_pkt, pairPacket_length]
          rw [hpp_nc] at ep2 ec4; rw [hpp_f] at ep3 ec6; rw [hpp_qs] at ep3 ec5
          rw [hpp_pkt] at ep5 ec9; rw [hpp_sd] at ep5 ec8
          rw [List.length_singleton] at ep2 ec3
          cases hsub : subFn subArg with
          | none =>
              rw [hsub] at ecall
              have ep := sb_push evnFail true s19
              rw [show s19 evnFail = [] by
                rw [hs19_eq]; simp [evnFail, evnSubArg, evnSRest, evnQ, evnSTl, evnPayTl, evnNegTl]] at ep
              refine ⟨0, sbUpd s19 evnFail [true], _,
                by rw [hs19_eq]; simp [sbUpd, evnOut, evnFail, evnSubArg, evnSRest, evnQ, evnSTl, evnPayTl, evnNegTl],
                by rw [hs19_eq]; simp [sbUpd, evnScr, evnFail, evnSubArg, evnSRest, evnQ, evnSTl, evnPayTl, evnNegTl],
                ?_, sb_seq1 ep0 (sb_seq1 ecS (sb_seq2_0 e3 (sb_seq2_0 e4 (sb_seq1 ep1 (sb_seq1 ec1
                  (sb_seq1 ec2 (sb_seq1 epu (sb_seq1 ep2 (sb_seq1 ec3 (sb_seq1 ec4 (sb_seq1 ep3
                    (sb_seq1 ec5 (sb_seq1 ec6 (sb_seq1 ep4 (sb_seq1 ec7 (sb_seq1 ep5 (sb_seq1 ec8
                      (sb_seq1 ec9 (sb_seq2_1 ecall (sb_seq1 ep (sb_ret (0 : Fin 2) _)))))))))))))))))))))⟩
              dsimp only; rw [hsub, sbUpd_self]
              have hcost := evnAccept_exit_cost (C * 16 ^ D * (argL + 2) ^ D) argL
                s.length curPay.length curNeg.length nc.length nt.length dEnc.length q.length sRest.length
                (C * (subArg.length + 2) ^ D) hcall_bd (by omega) hdnL hpayL hsR hqL (by omega) (by omega)
              exact ⟨rfl, rfl, hcost⟩
          | some nextDEnc =>
              rw [hsub] at ecall
              let s20 := sbUpd s19 evnNext nextDEnc
              have ec10 := sb_clear evnSubArg s20
              rw [show s20 evnSubArg = subArg by simp [s20, hs19_arg]] at ec10
              let s21 := sbUpd s20 evnSubArg []
              have em1 := sb_moveWord (k := 38) (src := evnNext) (dst := evnD) (scr := evnScr)
                (by decide) (by decide) (by decide) s21
                (by simp [s21, s20, sbUpd, hs19_eq]) (by simp [s21, s20, sbUpd, hs19_eq])
              rw [show s21 evnNext = nextDEnc by simp [s21, s20, sbUpd]] at em1
              let s22 := sbUpd (sbUpd s21 evnNext []) evnD nextDEnc
              have em2 := sb_moveWord (k := 38) (src := evnSTl) (dst := evnSCur) (scr := evnScr)
                (by decide) (by decide) (by decide) s22
                (by simp [s22, s21, s20, sbUpd, hs19_eq]) (by simp [s22, s21, s20, sbUpd, hs19_eq])
              rw [show s22 evnSTl = sTl by simp [s22, s21, s20, sbUpd, hs19_eq]] at em2
              let s23 := sbUpd (sbUpd s22 evnSTl []) evnSCur sTl
              have em3 := sb_moveWord (k := 38) (src := evnPayTl) (dst := evnPay) (scr := evnScr)
                (by decide) (by decide) (by decide) s23
                (by simp [s23, s22, s21, s20, sbUpd, hs19_eq]) (by simp [s23, s22, s21, s20, sbUpd, hs19_eq])
              rw [show s23 evnPayTl = payTl by simp [s23, s22, s21, s20, sbUpd, hs19_eq]] at em3
              let s24 := sbUpd (sbUpd s23 evnPayTl []) evnPay payTl
              have em4 := sb_moveWord (k := 38) (src := evnNegTl) (dst := evnNeg) (scr := evnScr)
                (by decide) (by decide) (by decide) s24
                (by simp [s24, s23, s22, s21, s20, sbUpd, hs19_eq]) (by simp [s24, s23, s22, s21, s20, sbUpd, hs19_eq])
              rw [show s24 evnNegTl = negTl by simp [s24, s23, s22, s21, s20, sbUpd, hs19_eq]] at em4
              let s25 := sbUpd (sbUpd s24 evnNegTl []) evnNeg negTl
              have hs25_eq : s25 = fun r : Fin 38 =>
                  if r = evnSRest then sRest else if r = evnQ then q else if r = evnD then nextDEnc
                  else if r = evnSCur then sTl else if r = evnPay then payTl
                  else if r = evnNeg then negTl else [] := by
                funext r
                by_cases a1 : r = evnNeg
                · subst a1
                  simp [s25, show evnNeg ≠ evnSRest by decide, show evnNeg ≠ evnQ by decide,
                    show evnNeg ≠ evnD by decide, show evnNeg ≠ evnSCur by decide, show evnNeg ≠ evnPay by decide]
                by_cases a2 : r = evnNegTl
                · subst a2
                  simp [s25, s24, sbUpd, show evnNegTl ≠ evnSRest by decide, show evnNegTl ≠ evnQ by decide,
                    show evnNegTl ≠ evnD by decide, show evnNegTl ≠ evnSCur by decide, show evnNegTl ≠ evnPay by decide,
                    show evnNegTl ≠ evnNeg by decide]
                by_cases a3 : r = evnPay
                · subst a3
                  simp [s25, s24, sbUpd, a1, a2, show evnPay ≠ evnSRest by decide, show evnPay ≠ evnQ by decide,
                    show evnPay ≠ evnD by decide, show evnPay ≠ evnSCur by decide]
                by_cases a4 : r = evnPayTl
                · subst a4
                  simp [s25, s24, s23, sbUpd, a1, a2, a3, show evnPayTl ≠ evnSRest by decide,
                    show evnPayTl ≠ evnQ by decide, show evnPayTl ≠ evnD by decide, show evnPayTl ≠ evnSCur by decide]
                by_cases a5 : r = evnSCur
                · subst a5
                  simp [s25, s24, s23, sbUpd, a1, a2, a3, a4, show evnSCur ≠ evnSRest by decide,
                    show evnSCur ≠ evnQ by decide, show evnSCur ≠ evnD by decide]
                by_cases a6 : r = evnSTl
                · subst a6
                  simp [s25, s24, s23, s22, sbUpd, a1, a2, a3, a4, a5, show evnSTl ≠ evnSRest by decide,
                    show evnSTl ≠ evnQ by decide, show evnSTl ≠ evnD by decide]
                by_cases a7 : r = evnD
                · subst a7
                  simp [s25, s24, s23, s22, sbUpd, a1, a2, a3, a4, a5, a6, show evnD ≠ evnSRest by decide,
                    show evnD ≠ evnQ by decide]
                by_cases a8 : r = evnNext
                · subst a8
                  simp [s25, s24, s23, s22, s21, sbUpd, a1, a2, a3, a4, a5, a6, a7, show evnNext ≠ evnSRest by decide,
                    show evnNext ≠ evnQ by decide]
                by_cases a9 : r = evnSubArg
                · subst a9
                  simp [s25, s24, s23, s22, s21, sbUpd, a1, a2, a3, a4, a5, a6, a7, a8,
                    show evnSubArg ≠ evnSRest by decide, show evnSubArg ≠ evnQ by decide]
                have hrest : s25 r = s19 r := by
                  simp [s25, s24, s23, s22, s21, s20, sbUpd_ne _ a1, sbUpd_ne _ a2, sbUpd_ne _ a3,
                    sbUpd_ne _ a4, sbUpd_ne _ a5, sbUpd_ne _ a6, sbUpd_ne _ a7, sbUpd_ne _ a8, sbUpd_ne _ a9]
                rw [hrest, hs19_eq]
                simp [a1, a3, a5, a7, a9, show r ≠ evnSTl from a6, show r ≠ evnPayTl from a4, show r ≠ evnNegTl from a2]
              have hinv25 := evnInv_of_fn hs25_eq
              have hnext_bd : nextDEnc.length ≤ dEnc.length + nt.length :=
                hBd sRest dEnc (pairPacket q s) [false] nc nt nextDEnc hsub
              have hnd_bd : nextDEnc.length + negTl.length ≤ argL := by linarith [hnext_bd, hdnL, hNsum]
              rw [hpp_sub] at ec10
              have hcost := evnAccept_step_cost (C * 16 ^ D * (argL + 2) ^ D) argL
                s.length sTl.length curPay.length nc.length payTl.length curNeg.length nt.length negTl.length
                dEnc.length q.length sRest.length nextDEnc.length (C * (subArg.length + 2) ^ D)
                hcall_bd h2s hdnL hpayL hsR hqL hPsum hNsum hnext_bd
              have hsb25 : SB (evnAcceptSB pSub cSub kSub)
                  (evnAcceptPreState sRest q dEnc s sTl curPay curNeg) 1 s25 _ :=
                sb_seq1 ep0 (sb_seq1 ecS (sb_seq2_0 e3 (sb_seq2_0 e4 (sb_seq1 ep1 (sb_seq1 ec1
                  (sb_seq1 ec2 (sb_seq1 epu (sb_seq1 ep2 (sb_seq1 ec3 (sb_seq1 ec4 (sb_seq1 ep3
                    (sb_seq1 ec5 (sb_seq1 ec6 (sb_seq1 ep4 (sb_seq1 ec7 (sb_seq1 ep5 (sb_seq1 ec8
                      (sb_seq1 ec9 (sb_seq2_0 ecall (sb_seq1 ec10 (sb_seq1 em1 (sb_seq1 em2
                        (sb_seq1 em3 (sb_seq1 em4 (sb_ret (1 : Fin 2) s25)))))))))))))))))))))))))
              refine ⟨1, s25, _,
                by rw [hs25_eq]; simp [evnOut, evnSRest, evnQ, evnD, evnSCur, evnPay, evnNeg],
                by rw [hs25_eq]; simp [evnScr, evnSRest, evnQ, evnD, evnSCur, evnPay, evnNeg],
                ?_, hsb25⟩
              dsimp only; rw [hsub]
              exact ⟨rfl, hinv25, hnd_bd, hcost⟩

private lemma evalNeg_loop_spec
    (cw kw : Nat) (subFn : Word → Option Word)
    (pSub : BinaryMachine.Program) (cSub kSub C D Cc Dc : Nat)
    (hBd : EvalSubResBounded subFn)
    (hCall : ∀ (st : SBState 38), (∀ r : Fin 38, r.val < 12 → st r = []) →
      st evnNext = [] → st evnIdx = [] → st evnTmp = [] → st evnCall = [] → st evnScr = [] →
      match subFn (st evnSubArg) with
      | none => SB (sbCallWordFn 26 pSub cSub kSub evnSubArg evnNext evnIdx evnTmp evnCall evnScr) st 1 st
          (C * ((st evnSubArg).length + 2) ^ D)
      | some w => SB (sbCallWordFn 26 pSub cSub kSub evnSubArg evnNext evnIdx evnTmp evnCall evnScr) st 0
          (sbUpd st evnNext w) (C * ((st evnSubArg).length + 2) ^ D))
    (hChk : ∀ (st : SBState 38),
      st evnU1 = [] → st evnU2 = [] → st evnU3 = [] → st evnU4 = [] →
      st evnScr = [] → st evnScr2 = [] →
      SB (sbCheckPolyLen true 38 cw kw evnQ evnS evnU1 evnU2 evnU3 evnU4 evnScr evnScr2) st
        (if decide ((st evnS).length ≤ cw * ((st evnQ).length + 1) ^ kw) then 0 else 1)
        st (Cc * ((st evnQ).length + (st evnS).length + 2) ^ Dc))
    (argL : Nat) (sRest q : Word) (hsR : sRest.length ≤ argL) (hqL : q.length ≤ argL) :
    ∀ (nLen : Nat) (dEnc curS curPay curNeg : Word) (sa : SBState 38),
      curS.length ≤ nLen → curS.length ≤ argL → dEnc.length + curNeg.length ≤ argL →
      curPay.length ≤ argL → EvnInv sa sRest q dEnc curS curPay curNeg →
      ∃ sf, sf evnOut = [] ∧ sf evnScr = [] ∧
        (match evalNegWordLoop cw kw subFn sRest q dEnc curS curPay curNeg with
         | some res => sf evnD = res ∧ sf evnFail = []
         | none => sf evnFail = [true]) ∧
        SB (.loop (evalNegStepSB cw kw pSub cSub kSub)) sa 0 sf
          ((curS.length + 1) * evnStepK C D Cc Dc argL + 2) := by
  intro nLen
  induction nLen with
  | zero =>
      intro dEnc curS curPay curNeg sa hlen _ _ _ hInv
      have hnil : curS = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      have ei1 := sb_isNil evnSCur sa; rw [hInv.2.2.2.2.1] at ei1
      have ei2 := sb_isNil evnPay sa; rw [hInv.2.2.2.2.2.1] at ei2
      have ei3 := sb_isNil evnNeg sa; rw [hInv.2.2.2.2.2.2.1] at ei3
      rw [evalNegWordLoop]
      have hnis : (unpackPairProof ([] : Word)).isSome = false := by
        simp [unpackPairProof, SATCertificate.parseUnary]
      simp only [hnis, Bool.false_eq_true, ↓reduceDIte]
      have h400 : 12 ≤ evnStepK C D Cc Dc argL := by
        have : 800 * (argL + 2) ≤ evnStepK C D Cc Dc argL := by dsimp [evnStepK]; omega
        omega
      by_cases hP : curPay = []
      · subst hP; simp only [beq_self_eq_true] at ei2 ⊢
        by_cases hN : curNeg = []
        · subst hN; simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte] at ei3 ⊢
          refine ⟨sa, evn_clean hInv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            evn_clean hInv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
            ⟨hInv.2.2.2.1, evn_clean hInv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩, ?_⟩
          exact sb_weaken (sb_loop_exit (sb_seq2_0 ei1 (sb_seq2_0 ei2 (sb_seq2_0 ei3 (sb_ret (0 : Fin 2) sa)))))
            (by simp only [List.length_nil, Nat.zero_add, Nat.one_mul]; omega)
        · have hNne : (curNeg == []) = false := by simp [hN]
          simp only [hNne, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at ei3 ⊢
          have ep := sb_push evnFail true sa
          rw [evn_clean hInv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at ep
          refine ⟨sbUpd sa evnFail [true],
            by simp [sbUpd,
              evn_clean hInv (r := evnOut) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
            by simp [sbUpd,
              evn_clean hInv (r := evnScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
            by simp [sbUpd], ?_⟩
          exact sb_weaken (sb_loop_exit (sb_seq2_0 ei1 (sb_seq2_0 ei2 (sb_seq2_1 ei3 (sb_seq1 ep
            (sb_ret (0 : Fin 2) _))))))
            (by simp only [List.length_nil, Nat.zero_add, Nat.one_mul]; omega)
      · have hPne : (curPay == []) = false := by simp [hP]
        simp only [hPne, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at ei2 ⊢
        have ep := sb_push evnFail true sa
        rw [evn_clean hInv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at ep
        refine ⟨sbUpd sa evnFail [true],
          by simp [sbUpd,
            evn_clean hInv (r := evnOut) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
          by simp [sbUpd,
            evn_clean hInv (r := evnScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
          by simp [sbUpd], ?_⟩
        exact sb_weaken (sb_loop_exit (sb_seq2_0 ei1 (sb_seq2_1 ei2 (sb_seq1 ep (sb_ret (0 : Fin 2) _)))))
          (by simp only [List.length_nil, Nat.zero_add, Nat.one_mul]; omega)
  | succ nLen ih =>
      intro dEnc curS curPay curNeg sa hlen hscL hdnL hpayL hInv
      have hge800 : 800 * (argL + 2) ≤ evnStepK C D Cc Dc argL := by dsimp [evnStepK]; omega
      have hlin_bd : ∀ k, k ≤ 800 * (argL + 2) → k ≤ evnStepK C D Cc Dc argL :=
        fun k hk => le_trans hk hge800
      have h1_step : evnStepK C D Cc Dc argL ≤ (curS.length + 1) * evnStepK C D Cc Dc argL := by
        have := Nat.mul_le_mul_right (evnStepK C D Cc Dc argL) (show 1 ≤ curS.length + 1 by omega)
        rwa [Nat.one_mul] at this
      rw [evalNegWordLoop]
      by_cases hSis : (unpackPairProof curS).isSome
      · simp only [hSis, ↓reduceDIte]
        obtain ⟨⟨s, sTl⟩, huS⟩ := Option.isSome_iff_exists.mp hSis
        have hSget : (unpackPairProof curS).get hSis = (s, sTl) := (Option.eq_some_iff_get_eq.mp huS).2
        have heqS := unpackPairProof_eq_pair' huS
        rw [hSget]; dsimp only
        have hltS : sTl.length ≤ nLen := by rw [heqS, pairPacket_length] at hlen; omega
        have hSsum : 2 * s.length + sTl.length + 1 = curS.length := by rw [heqS, pairPacket_length]
        have hSne : (curS == []) = false := by
          have : curS ≠ [] := fun h => by
            rw [h] at heqS; have hl := congrArg List.length heqS; rw [pairPacket_length] at hl; simp at hl
          simp [this]
        have ei0 := sb_isNil evnSCur sa; rw [hInv.2.2.2.2.1, hSne] at ei0
        obtain ⟨s1, e1, h1s, _⟩ := sb_unpackPairTotal (k := 38) (pkt := evnSCur) (rU := evnS) (rV := evnSTl)
          (rScr := evnScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) sa
          (evn_clean hInv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (evn_clean hInv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          (evn_clean hInv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
        rw [hInv.2.2.2.2.1, huS] at e1; rw [hInv.2.2.2.2.1] at h1s; rw [h1s s sTl huS] at e1
        let s1' := sbUpd (sbUpd (sbUpd sa evnSCur []) evnS s) evnSTl sTl
        have echk := hChk s1'
          (by simp [s1', sbUpd,
            evn_clean hInv (r := evnU1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
          (by simp [s1', sbUpd,
            evn_clean hInv (r := evnU2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
          (by simp [s1', sbUpd,
            evn_clean hInv (r := evnU3) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
          (by simp [s1', sbUpd,
            evn_clean hInv (r := evnU4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
          (by simp [s1', sbUpd,
            evn_clean hInv (r := evnScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
          (by simp [s1', sbUpd,
            evn_clean hInv (r := evnScr2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
        rw [show s1' evnS = s by simp [s1', sbUpd],
          show s1' evnQ = q by simp [s1', sbUpd, hInv.2.2.1]] at echk
        have hchk_bd : Cc * (q.length + s.length + 2) ^ Dc ≤ Cc * 4 ^ Dc * (argL + 2) ^ Dc := by
          have hb : q.length + s.length + 2 ≤ 4 * (argL + 2) := by omega
          have h1 := Nat.mul_le_mul_left Cc (Nat.pow_le_pow_left hb Dc)
          rw [Nat.mul_pow] at h1; simpa [Nat.mul_assoc] using h1
        have ecS := sb_clear evnS s1'; rw [show s1' evnS = s by simp [s1', sbUpd]] at ecS
        let s2 := sbUpd s1' evnS []
        by_cases hlenCond : s.length ≤ cw * (q.length + 1) ^ kw
        · simp only [hlenCond, decide_true, ↓reduceIte] at echk ⊢
          have hs1'_eq : s1' = evnAcceptPreState sRest q dEnc s sTl curPay curNeg := by
            funext r
            by_cases r1 : r = evnSTl
            · subst r1
              simp [s1', evnAcceptPreState, show evnSTl ≠ evnSRest by decide, show evnSTl ≠ evnQ by decide,
                show evnSTl ≠ evnD by decide]
            by_cases r2 : r = evnS
            · subst r2
              simp [s1', sbUpd, evnAcceptPreState, show evnS ≠ evnSRest by decide, show evnS ≠ evnQ by decide,
                show evnS ≠ evnD by decide]
            by_cases r3 : r = evnSCur
            · subst r3
              simp [s1', sbUpd, evnAcceptPreState, show evnSCur ≠ evnSRest by decide, show evnSCur ≠ evnQ by decide,
                show evnSCur ≠ evnD by decide, show evnSCur ≠ evnS by decide, show evnSCur ≠ evnSTl by decide,
                show evnSCur ≠ evnPay by decide, show evnSCur ≠ evnNeg by decide]
            have hrest : s1' r = sa r := by simp [s1', sbUpd_ne _ r1, sbUpd_ne _ r2, sbUpd_ne _ r3]
            rw [hrest]
            by_cases h1 : r = evnSRest; · subst h1; simp [evnAcceptPreState, hInv.2.1]
            by_cases h2 : r = evnQ; · subst h2; simp [evnAcceptPreState, show evnQ ≠ evnSRest by decide, hInv.2.2.1]
            by_cases h3 : r = evnD
            · subst h3
              simp [evnAcceptPreState, show evnD ≠ evnSRest by decide, show evnD ≠ evnQ by decide, hInv.2.2.2.1]
            by_cases h6 : r = evnPay
            · subst h6
              simp [evnAcceptPreState, show evnPay ≠ evnSRest by decide, show evnPay ≠ evnQ by decide,
                show evnPay ≠ evnD by decide, show evnPay ≠ evnS by decide, show evnPay ≠ evnSTl by decide,
                hInv.2.2.2.2.2.1]
            by_cases h7 : r = evnNeg
            · subst h7
              simp [evnAcceptPreState, show evnNeg ≠ evnSRest by decide, show evnNeg ≠ evnQ by decide,
                show evnNeg ≠ evnD by decide, show evnNeg ≠ evnS by decide, show evnNeg ≠ evnSTl by decide,
                show evnNeg ≠ evnPay by decide, hInv.2.2.2.2.2.2.1]
            simp [evnAcceptPreState, h1, h2, h3, r2, r1, h6, h7, evn_clean hInv h1 h2 h3 r3 h6 h7]
          obtain ⟨qb, sf1, bda, hfOa, hfSca, hspa, ea⟩ := evnAcceptStep_spec subFn pSub cSub kSub C D hBd hCall
            argL sRest q dEnc s sTl curPay curNeg hsR hqL (by omega) hdnL hpayL
          rw [← hs1'_eq] at ea
          cases huP : unpackPairProof curPay with
          | none =>
              rw [huP] at hspa; dsimp only at hspa; rcases hspa with ⟨rfl, hfl, hbd⟩
              refine ⟨sf1, hfOa, hfSca, hfl, sb_weaken (sb_loop_exit (sb_seq2_1 ei0
                (sb_seq2_0 e1 (sb_seq2_0 echk ea)))) ?_⟩
              have hc := evn_accept_lift_exit (C * 16 ^ D * (argL + 2) ^ D) (Cc * 4 ^ Dc * (argL + 2) ^ Dc)
                argL curS.length (Cc * (q.length + s.length + 2) ^ Dc) bda hchk_bd
                (Nat.le_trans hbd (Nat.le_add_left _ _)) hscL
              exact by simpa [evnStepK] using hc
          | some prP =>
              rcases prP with ⟨nc, payTl⟩; simp only [huP] at hspa
              cases huN : unpackPairProof curNeg with
              | none =>
                  rw [huN] at hspa; dsimp only at hspa; rcases hspa with ⟨rfl, hfl, hbd⟩
                  refine ⟨sf1, hfOa, hfSca, hfl, sb_weaken (sb_loop_exit (sb_seq2_1 ei0
                    (sb_seq2_0 e1 (sb_seq2_0 echk ea)))) ?_⟩
                  have hc := evn_accept_lift_exit (C * 16 ^ D * (argL + 2) ^ D) (Cc * 4 ^ Dc * (argL + 2) ^ Dc)
                    argL curS.length (Cc * (q.length + s.length + 2) ^ Dc) bda hchk_bd
                    (Nat.le_trans hbd (Nat.le_add_left _ _)) hscL
                  exact by simpa [evnStepK] using hc
              | some prN =>
                  rcases prN with ⟨nt, negTl⟩; simp only [huN] at hspa
                  cases hsub : subFn (pairPacket (pairPacket sRest dEnc)
                      (pairPacket (pairPacket q s) (pairPacket [false] (pairPacket nc nt)))) with
                  | none =>
                      rw [hsub] at hspa; dsimp only; rw [hsub]; rcases hspa with ⟨rfl, hfl, hbd⟩
                      refine ⟨sf1, hfOa, hfSca, hfl, sb_weaken (sb_loop_exit (sb_seq2_1 ei0
                        (sb_seq2_0 e1 (sb_seq2_0 echk ea)))) ?_⟩
                      have hc := evn_accept_lift_exit (C * 16 ^ D * (argL + 2) ^ D) (Cc * 4 ^ Dc * (argL + 2) ^ Dc)
                        argL curS.length (Cc * (q.length + s.length + 2) ^ Dc) bda hchk_bd hbd hscL
                      exact by simpa [evnStepK] using hc
                  | some nextDEnc =>
                      rw [hsub] at hspa; dsimp only; rw [hsub]
                      rcases hspa with ⟨rfl, hInv1, hdn1, hbd1⟩
                      have heqP := unpackPairProof_eq_pair' huP
                      have hpay1 : payTl.length ≤ argL := by rw [heqP, pairPacket_length] at hpayL; omega
                      obtain ⟨sf, hfO, hfSc, hfRes, erec⟩ := ih nextDEnc sTl payTl negTl sf1 hltS
                        (by omega) hdn1 hpay1 hInv1
                      refine ⟨sf, hfO, hfSc, hfRes, sb_weaken (sb_loop_step (sb_seq2_1 ei0
                        (sb_seq2_0 e1 (sb_seq2_0 echk ea))) erec) ?_⟩
                      have hstep_m := evn_accept_lift_step (C * 16 ^ D * (argL + 2) ^ D) (Cc * 4 ^ Dc * (argL + 2) ^ Dc)
                        argL curS.length sTl.length (Cc * (q.length + s.length +
                          2) ^ Dc) bda hchk_bd hbd1 hscL (by omega)
                      have heq_m : (curS.length - sTl.length) * evnStepK C D Cc Dc argL +
                          ((sTl.length + 1) * evnStepK C D Cc Dc argL + 2) =
                          (curS.length + 1) * evnStepK C D Cc Dc argL + 2 := by
                        have hle_m : sTl.length ≤ curS.length := by omega
                        rw [← Nat.add_assoc, ← Nat.add_mul,
                          show curS.length - sTl.length + (sTl.length + 1) = curS.length + 1 by omega]
                      exact Nat.le_trans (Nat.add_le_add_right (by simpa [evnStepK] using hstep_m) _) (le_of_eq heq_m)
        · simp only [hlenCond, decide_false, ↓reduceIte] at echk ⊢
          have ecS := sb_clear evnS s1'; rw [show s1' evnS = s by simp [s1', sbUpd]] at ecS
          let s2 := sbUpd s1' evnS []
          have em1 := sb_moveWord (k := 38) (src := evnSTl) (dst := evnSCur) (scr := evnScr)
            (by decide) (by decide) (by decide) s2
            (by simp [s2, s1', sbUpd, show evnSCur ≠ evnS by decide, show evnSCur ≠ evnSTl by decide])
            (by simp [s2, s1', sbUpd,
              evn_clean hInv (r := evnScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)])
          rw [show s2 evnSTl = sTl by simp [s2, s1', sbUpd]] at em1
          let s3 := sbUpd (sbUpd s2 evnSTl []) evnSCur sTl
          have hs3_eq : s3 = fun r : Fin 38 =>
              if r = evnSRest then sRest else if r = evnQ then q else if r = evnD then dEnc
              else if r = evnSCur then sTl else if r = evnPay then curPay
              else if r = evnNeg then curNeg else [] := by
            funext r
            by_cases a1 : r = evnSCur; · subst a1; simp [s3, evnSCur, evnSRest, evnQ, evnD]
            by_cases a2 : r = evnSTl
            · subst a2
              simp [s3, s2, sbUpd, evnSCur, evnSTl, evnSRest, evnQ, evnD, evnPay, evnNeg]
            by_cases a3 : r = evnS
            · subst a3
              simp [s3, s2, sbUpd, evnSCur, evnSTl, evnS, evnSRest, evnQ, evnD, evnPay, evnNeg]
            have hrest : s3 r = sa r := by
              simp [s3, s2, s1', sbUpd_ne _ a1, sbUpd_ne _ a2, sbUpd_ne _ a3]
            rw [hrest]
            by_cases h1 : r = evnSRest; · subst h1; exact hInv.2.1
            by_cases h2 : r = evnQ; · subst h2; simp [show evnQ ≠ evnSRest by decide, hInv.2.2.1]
            by_cases h3 : r = evnD
            · subst h3
              simp [show evnD ≠ evnSRest by decide, show evnD ≠ evnQ by decide, hInv.2.2.2.1]
            by_cases h5 : r = evnPay
            · subst h5
              simp [show evnPay ≠ evnSRest by decide, show evnPay ≠ evnQ by decide, show evnPay ≠ evnD by decide,
                show evnPay ≠ evnSCur by decide, hInv.2.2.2.2.2.1]
            by_cases h6 : r = evnNeg
            · subst h6
              simp [show evnNeg ≠ evnSRest by decide, show evnNeg ≠ evnQ by decide, show evnNeg ≠ evnD by decide,
                show evnNeg ≠ evnSCur by decide, show evnNeg ≠ evnPay by decide, hInv.2.2.2.2.2.2.1]
            simp [h1, h2, h3, a1, h5, h6, evn_clean hInv h1 h2 h3 a1 h5 h6]
          obtain ⟨sf, hfO, hfSc, hfRes, erec⟩ := ih dEnc sTl curPay curNeg s3 hltS
            (by omega) hdnL hpayL (evnInv_of_fn hs3_eq)
          refine ⟨sf, hfO, hfSc, hfRes, sb_weaken (sb_loop_step (sb_seq2_1 ei0 (sb_seq2_0 e1
            (sb_seq2_1 echk (sb_seq1 ecS (sb_seq1 em1 (sb_ret (1 : Fin 2) s3)))))) erec) ?_⟩
          have hstep1 := evn_skip_step_cost (C * 16 ^ D * (argL + 2) ^ D) (Cc * 4 ^ Dc * (argL + 2) ^ Dc) argL
            curS.length s.length sTl.length (Cc * (q.length + s.length + 2) ^ Dc) hchk_bd hscL hSsum
          have heq_m : (curS.length - sTl.length) * evnStepK C D Cc Dc argL +
              ((sTl.length + 1) * evnStepK C D Cc Dc argL + 2) =
              (curS.length + 1) * evnStepK C D Cc Dc argL + 2 := by
            have hle_m : sTl.length ≤ curS.length := by omega
            rw [← Nat.add_assoc, ← Nat.add_mul,
              show curS.length - sTl.length + (sTl.length + 1) = curS.length + 1 by omega]
          exact Nat.le_trans (Nat.add_le_add_right (by simpa [evnStepK] using hstep1) _) (le_of_eq heq_m)
      · simp only [hSis, Bool.false_eq_true, ↓reduceDIte]
        have ei1 := sb_isNil evnSCur sa; rw [hInv.2.2.2.2.1] at ei1
        by_cases hSnil : curS = []
        · subst hSnil
          have ei2 := sb_isNil evnPay sa; rw [hInv.2.2.2.2.2.1] at ei2
          have ei3 := sb_isNil evnNeg sa; rw [hInv.2.2.2.2.2.2.1] at ei3
          by_cases hP : curPay = []
          · subst hP; simp only [beq_self_eq_true] at ei2 ⊢
            by_cases hN : curNeg = []
            · subst hN; simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte] at ei3 ⊢
              refine ⟨sa, evn_clean hInv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                evn_clean hInv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
                ⟨hInv.2.2.2.1, evn_clean hInv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩,
                  ?_⟩
              exact sb_weaken (sb_loop_exit (sb_seq2_0 ei1 (sb_seq2_0 ei2 (sb_seq2_0 ei3 (sb_ret (0 : Fin 2) sa)))))
                (by have := hge800; omega)
            · have hNne : (curNeg == []) = false := by simp [hN]
              simp only [hNne, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at ei3 ⊢
              have ep := sb_push evnFail true sa
              rw [evn_clean hInv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at ep
              refine ⟨sbUpd sa evnFail [true],
                by simp [sbUpd,
                  evn_clean hInv (r := evnOut) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
                by simp [sbUpd,
                  evn_clean hInv (r := evnScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
                by simp [sbUpd], ?_⟩
              exact sb_weaken (sb_loop_exit (sb_seq2_0 ei1 (sb_seq2_0 ei2 (sb_seq2_1 ei3 (sb_seq1 ep
                (sb_ret (0 : Fin 2) _))))))
                (by have := hge800; omega)
          · have hPne : (curPay == []) = false := by simp [hP]
            simp only [hPne, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at ei2 ⊢
            have ep := sb_push evnFail true sa
            rw [evn_clean hInv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)] at ep
            refine ⟨sbUpd sa evnFail [true],
              by simp [sbUpd,
                evn_clean hInv (r := evnOut) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
              by simp [sbUpd,
                evn_clean hInv (r := evnScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
              by simp [sbUpd], ?_⟩
            exact sb_weaken (sb_loop_exit (sb_seq2_0 ei1 (sb_seq2_1 ei2 (sb_seq1 ep (sb_ret (0 : Fin 2) _)))))
              (by have := hge800; omega)
        · have hSne : (curS == []) = false := by simp [hSnil]
          simp only [hSne, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at ei1 ⊢
          obtain ⟨s1, e1, _, h1n⟩ := sb_unpackPairTotal (k := 38) (pkt := evnSCur) (rU := evnS) (rV := evnSTl)
            (rScr := evnScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) sa
            (evn_clean hInv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (evn_clean hInv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
            (evn_clean hInv (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
          have hSnone : unpackPairProof curS = none := by
            cases hu : unpackPairProof curS with
            | none => rfl
            | some pr => exfalso; simp [hu] at hSis
          rw [hInv.2.2.2.2.1] at e1 h1n
          rw [hSnone] at e1
          rw [h1n hSnone] at e1
          let s1' := sbUpd sa evnSCur []
          have ep := sb_push evnFail true s1'
          rw [show s1' evnFail = [] by
            simp [s1',
              evn_clean hInv (r := evnFail) (by decide) (by decide) (by decide) (by decide) (by decide)
              (by decide)]] at ep
          refine ⟨sbUpd s1' evnFail [true],
            by simp [sbUpd, s1',
              evn_clean hInv (r := evnOut) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
            by simp [sbUpd, s1',
              evn_clean hInv (r := evnScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)],
            by simp [sbUpd], ?_⟩
          exact sb_weaken (sb_loop_exit (sb_seq2_1 ei1 (sb_seq2_1 e1 (sb_seq1 ep (sb_ret (0 : Fin 2) _)))))
            (by have := h1_step; have := hge800; omega)

/-- Compiles `evalNegFn cw kw subFn` to a clocked word oracle `BinaryMachine.Program`. -/
theorem compileEvalNegFn (cw kw : Nat) (subFn : Word → Option Word)
    (pSub : BinaryMachine.Program) (cSub kSub : Nat)
    (hSub : IsWordOracleProg subFn pSub cSub kSub 1 1)
    (hBd : EvalSubResBounded subFn) :
    ∃ p c kB, IsWordOracleProg (evalNegFn cw kw subFn) p c kB 1 1 := by
  obtain ⟨C, D, hCall⟩ := sb_callWordFn 26 subFn pSub cSub kSub 1 1 hSub
    (rArg := evnSubArg) (rOut := evnNext) (rIdx := evnIdx) (rTmp := evnTmp) (rCall := evnCall)
    (rScr := evnScr) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨Cc, Dc, hChk_raw⟩ := sb_checkPolyLen true 38 cw kw
    (rX := evnQ) (rW := evnS) (rOut1 := evnU1) (rOut2 := evnU2)
    (rBase := evnU3) (rPow := evnU4) (rScr1 := evnScr) (rScr2 := evnScr2) (by decide)
  let hChk : ∀ st : SBState 38,
      st evnU1 = [] → st evnU2 = [] → st evnU3 = [] → st evnU4 = [] → st evnScr = [] → st evnScr2 = [] →
      SB (sbCheckPolyLen true 38 cw kw evnQ evnS evnU1 evnU2 evnU3 evnU4 evnScr evnScr2) st
        (if decide ((st evnS).length ≤ cw * ((st evnQ).length + 1) ^ kw) then 0 else 1)
        st (Cc * ((st evnQ).length + (st evnS).length + 2) ^ Dc) := by
    intro st h1 h2 h3 h4 h5 h6
    simpa using hChk_raw st h1 h2 h3 h4 h5 h6
  let Dtot := max (max D Dc) 1 + 1
  let Ctot := C * 16 ^ D + Cc * 4 ^ Dc + 1000
  have hB : ∀ arg : Word, ∃ st',
      SB (evalNegSB cw kw pSub cSub kSub) (fun i : Fin 38 => if i.val = 12 then arg else [])
        (if (evalNegFn cw kw subFn arg).isSome then 0 else 1) st' (Ctot * (arg.length + 2) ^ Dtot) ∧
      (∀ w, evalNegFn cw kw subFn arg = some w → st' ⟨13, by omega⟩ = w) := by
    intro arg
    let M := arg.length + 2
    have hM1 : 1 ≤ M := by dsimp [M]; omega
    have hMD : M ≤ M ^ Dtot := by
      simpa using Nat.pow_le_pow_right hM1 (show 1 ≤ Dtot by dsimp [Dtot]; omega)
    have h1D : 1 ≤ M ^ Dtot := Nat.one_le_pow _ _ hM1
    let st0 : SBState 38 := fun i => if i.val = 12 then arg else []
    obtain ⟨s1, e1, h1s, _⟩ := sb_unpackPairTotal (k := 38) (pkt := evnArg) (rU := evnTmp) (rV := evnU1)
      (rScr := evnScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) st0 rfl rfl rfl
    change SB _ st0 _ s1 _ at e1
    cases hu1 : unpackPairProof arg with
    | none =>
        rw [show st0 evnArg = arg from rfl, hu1] at e1
        refine ⟨s1, ?_, fun w hw => by simp [evalNegFn, hu1] at hw⟩
        have hc : 20 * arg.length + 30 + 1 ≤ Ctot * M ^ Dtot := by
          have : 20 * M ≤ Ctot * M ^ Dtot := Nat.mul_le_mul (by dsimp [Ctot]; omega) hMD
          dsimp only [M] at this ⊢; omega
        simpa [evalNegSB, evalNegFn, hu1] using
          sb_weaken (sb_seq2_1 e1 (sb_ret (1 : Fin 2) s1)) (by dsimp [M] at hc; exact hc)
    | some pr1 =>
        rcases pr1 with ⟨sd, qspn⟩
        have heq1 := unpackPairProof_eq_pair' hu1
        have hlen1 : 2 * sd.length + qspn.length + 1 = arg.length := by rw [heq1, pairPacket_length]
        rw [show st0 evnArg = arg from rfl, hu1] at e1; rw [h1s sd qspn hu1] at e1
        let s1' := sbUpd (sbUpd (sbUpd st0 evnArg []) evnTmp sd) evnU1 qspn
        obtain ⟨s2, e2, h2s, _⟩ := sb_unpackPairTotal (k := 38) (pkt := evnTmp) (rU := evnSRest) (rV := evnD)
          (rScr := evnScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s1'
          (by simp [s1', sbUpd, st0]) (by simp [s1', sbUpd, st0]) (by simp [s1', sbUpd, st0])
        rw [show s1' evnTmp = sd by simp [s1', sbUpd]] at e2 h2s
        cases hu2 : unpackPairProof sd with
        | none =>
            rw [hu2] at e2
            refine ⟨s2, ?_, fun w hw => by simp [evalNegFn, hu1, hu2] at hw⟩
            have hc : 20 * arg.length + 30 + (20 * sd.length + 30 + 1) ≤ Ctot * M ^ Dtot := by
              have : 50 * M ≤ Ctot * M ^ Dtot := Nat.mul_le_mul (by dsimp [Ctot]; omega) hMD
              dsimp only [M] at this ⊢; omega
            simpa [evalNegSB, evalNegFn, hu1, hu2] using
              sb_weaken (sb_seq2_0 e1 (sb_seq2_1 e2 (sb_ret (1 : Fin 2) s2))) (by dsimp [M] at hc; exact hc)
        | some pr2 =>
            rcases pr2 with ⟨sRest, dEnc⟩
            have heq2 := unpackPairProof_eq_pair' hu2
            have hlen2 : 2 * sRest.length + dEnc.length + 1 = sd.length := by rw [heq2, pairPacket_length]
            rw [hu2] at e2; rw [h2s sRest dEnc hu2] at e2
            let s2' := sbUpd (sbUpd (sbUpd s1' evnTmp []) evnSRest sRest) evnD dEnc
            obtain ⟨s3, e3, h3s, _⟩ := sb_unpackPairTotal (k := 38) (pkt := evnU1) (rU := evnU2) (rV := evnU3)
              (rScr := evnScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s2'
              (by simp [s2', s1', sbUpd, st0]) (by simp [s2', s1', sbUpd, st0]) (by simp [s2', s1', sbUpd, st0])
            rw [show s2' evnU1 = qspn by simp [s2', s1', sbUpd]] at e3 h3s
            cases hu3 : unpackPairProof qspn with
            | none =>
                rw [hu3] at e3
                refine ⟨s3, ?_, fun w hw => by simp [evalNegFn, hu1, hu2, hu3] at hw⟩
                have hc : 20 * arg.length + 30 + (20 * sd.length + 30 + (20 * qspn.length + 30 + 1)) ≤
                    Ctot * M ^ Dtot := by
                  have : 80 * M ≤ Ctot * M ^ Dtot := Nat.mul_le_mul (by dsimp [Ctot]; omega) hMD
                  dsimp only [M] at this ⊢; omega
                simpa [evalNegSB, evalNegFn, hu1, hu2, hu3] using
                  sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_1 e3 (sb_ret (1 : Fin 2) s3))))
                    (by dsimp [M] at hc; exact hc)
            | some pr3 =>
                rcases pr3 with ⟨qs, pn⟩
                have heq3 := unpackPairProof_eq_pair' hu3
                have hlen3 : 2 * qs.length + pn.length + 1 = qspn.length := by rw [heq3, pairPacket_length]
                rw [hu3] at e3; rw [h3s qs pn hu3] at e3
                let s3' := sbUpd (sbUpd (sbUpd s2' evnU1 []) evnU2 qs) evnU3 pn
                obtain ⟨s4, e4, h4s, _⟩ := sb_unpackPairTotal (k := 38) (pkt := evnU2) (rU := evnQ) (rV := evnSCur)
                  (rScr := evnScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s3'
                  (by simp [s3', s2', s1', sbUpd, st0]) (by simp [s3', s2', s1', sbUpd, st0])
                  (by simp [s3', s2', s1', sbUpd, st0])
                rw [show s3' evnU2 = qs by simp [s3', sbUpd]] at e4 h4s
                cases hu4 : unpackPairProof qs with
                | none =>
                    rw [hu4] at e4
                    refine ⟨s4, ?_, fun w hw => by simp [evalNegFn, hu1, hu2, hu3, hu4] at hw⟩
                    have hc : 20 * arg.length + 30 + (20 * sd.length + 30 +
                        (20 * qspn.length + 30 + (20 * qs.length + 30 + 1))) ≤ Ctot * M ^ Dtot := by
                      have : 120 * M ≤ Ctot * M ^ Dtot := Nat.mul_le_mul (by dsimp [Ctot]; omega) hMD
                      dsimp only [M] at this ⊢; omega
                    simpa [evalNegSB, evalNegFn, hu1, hu2, hu3, hu4] using
                      sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3 (sb_seq2_1 e4 (sb_ret (1 : Fin 2) s4)))))
                        (by dsimp [M] at hc; exact hc)
                | some pr4 =>
                    rcases pr4 with ⟨q, S_cur⟩
                    have heq4 := unpackPairProof_eq_pair' hu4
                    have hlen4 : 2 * q.length + S_cur.length + 1 = qs.length := by rw [heq4, pairPacket_length]
                    rw [hu4] at e4; rw [h4s q S_cur hu4] at e4
                    let s4' := sbUpd (sbUpd (sbUpd s3' evnU2 []) evnQ q) evnSCur S_cur
                    obtain ⟨s5, e5, h5s, _⟩ := sb_unpackPairTotal (k := 38) (pkt := evnU3) (rU := evnPay) (rV := evnNeg)
                      (rScr := evnScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s4'
                      (by simp [s4', s3', s2', s1', sbUpd, st0]) (by simp [s4', s3', s2', s1', sbUpd, st0])
                      (by simp [s4', s3', s2', s1', sbUpd, st0])
                    rw [show s4' evnU3 = pn by simp [s4', s3', sbUpd]] at e5 h5s
                    cases hu5 : unpackPairProof pn with
                    | none =>
                        rw [hu5] at e5
                        refine ⟨s5, ?_, fun w hw => by simp [evalNegFn, hu1, hu2, hu3, hu4, hu5] at hw⟩
                        have hc : 20 * arg.length + 30 + (20 * sd.length + 30 + (20 * qspn.length + 30 +
                            (20 * qs.length + 30 + (20 * pn.length + 30 + 1)))) ≤ Ctot * M ^ Dtot := by
                          have : 150 * M ≤ Ctot * M ^ Dtot := Nat.mul_le_mul (by dsimp [Ctot]; omega) hMD
                          dsimp only [M] at this ⊢; omega
                        simpa [evalNegSB, evalNegFn, hu1, hu2, hu3, hu4, hu5] using
                          sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3 (sb_seq2_0 e4
                            (sb_seq2_1 e5 (sb_ret (1 : Fin 2) s5)))))) (by dsimp [M] at hc; exact hc)
                    | some pr5 =>
                        rcases pr5 with ⟨payC, negT⟩
                        have heq5 := unpackPairProof_eq_pair' hu5
                        have hlen5 : 2 * payC.length + negT.length + 1 = pn.length := by rw [heq5, pairPacket_length]
                        rw [hu5] at e5; rw [h5s payC negT hu5] at e5
                        let s5' := sbUpd (sbUpd (sbUpd s4' evnU3 []) evnPay payC) evnNeg negT
                        have hs5'_eq : s5' = fun r : Fin 38 =>
                            if r = evnSRest then sRest else if r = evnQ then q else if r = evnD then dEnc
                            else if r = evnSCur then S_cur else if r = evnPay then payC
                            else if r = evnNeg then negT else [] := by
                          funext r
                          by_cases a1 : r = evnNeg
                          · subst a1
                            simp [s5', evnNeg, evnSRest, evnQ, evnD, evnSCur, evnPay]
                          by_cases a2 : r = evnPay
                          · subst a2
                            simp [s5', evnNeg, evnPay, evnSRest, evnQ, evnD, evnSCur]
                          by_cases a3 : r = evnU3
                          · subst a3
                            simp [s5', evnNeg, evnPay, evnU3, evnSRest, evnQ, evnD, evnSCur]
                          by_cases a4 : r = evnSCur
                          · subst a4
                            simp [s5', s4', sbUpd, evnNeg, evnPay, evnU3, evnSCur, evnSRest, evnQ, evnD]
                          by_cases a5 : r = evnQ
                          · subst a5
                            simp [s5', s4', sbUpd, evnNeg, evnPay, evnU3, evnSCur, evnQ, evnSRest]
                          by_cases a6 : r = evnU2
                          · subst a6
                            simp [s5', s4', sbUpd, evnNeg, evnPay, evnU3, evnSCur, evnQ, evnU2, evnSRest, evnD]
                          by_cases a7 : r = evnD; · subst a7; simp [s5', s4', s3', s2', sbUpd, a1, a2, a3, a4, a5, a6]
                          by_cases a8 : r = evnSRest
                          · subst a8
                            simp [s5', s4', s3', s2', sbUpd, a1, a2, a3, a4, a5, a6, a7]
                          by_cases a9 : r = evnU1
                          · subst a9
                            simp [s5', s4', s3', s2', sbUpd, evnNeg, evnPay, evnU3, evnSCur, evnQ, evnU2, evnD,
                              evnSRest, evnU1]
                          by_cases a10 : r = evnTmp
                          · subst a10
                            simp [s5', s4', s3', s2', sbUpd, evnNeg, evnPay, evnU3, evnSCur, evnQ, evnU2, evnD,
                              evnSRest, evnU1, evnTmp]
                          by_cases a11 : r = evnArg
                          · subst a11
                            simp [s5', s4', s3', s2', s1', sbUpd, evnNeg, evnPay, evnU3, evnSCur, evnQ, evnU2, evnD,
                              evnSRest, evnU1, evnTmp, evnArg]
                          have hrest : s5' r = st0 r := by
                            simp [s5', s4', s3', s2', s1', sbUpd_ne _ a1, sbUpd_ne _ a2, sbUpd_ne _ a3,
                              sbUpd_ne _ a4, sbUpd_ne _ a5, sbUpd_ne _ a6, sbUpd_ne _ a7, sbUpd_ne _ a8,
                              sbUpd_ne _ a9, sbUpd_ne _ a10, sbUpd_ne _ a11]
                          rw [hrest]
                          simp [st0, show r.val ≠ 12 from fun h12 => a11 (Fin.ext h12), a1, a2, a4, a5, a7, a8]
                        have hinv5 := evnInv_of_fn hs5'_eq
                        obtain ⟨sf, hfO, hfSc, hfRes,
                          eloop⟩ := evalNeg_loop_spec cw kw subFn pSub cSub kSub C D Cc Dc hBd
                          hCall hChk arg.length sRest q (by omega) (by omega) S_cur.length dEnc S_cur payC negT s5'
                          le_rfl (by omega) (by omega) (by omega) hinv5
                        have hloop_bd : (S_cur.length + 1) * evnStepK C D Cc Dc arg.length ≤
                            (C * 16 ^ D + Cc * 4 ^ Dc + 800) * M ^ Dtot := by
                          have hs1 : S_cur.length + 1 ≤ M := by dsimp [M]; omega
                          have hMD1 : M ^ D ≤ M ^ (max (max D Dc) 1) :=
                            Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_max_left _ _))
                          have hMD2 : M ^ Dc ≤ M ^ (max (max D Dc) 1) :=
                            Nat.pow_le_pow_right hM1 (le_trans (le_max_right _ _) (le_max_left _ _))
                          have hM_D : M ≤ M ^ (max (max D Dc) 1) := by
                            simpa using Nat.pow_le_pow_right hM1 (le_max_right (max D Dc) 1)
                          have hstep_bd : evnStepK C D Cc Dc arg.length ≤
                              (C * 16 ^ D + Cc * 4 ^ Dc + 800) * M ^ (max (max D Dc) 1) := by
                            change C * 16 ^ D * M ^ D + Cc * 4 ^ Dc * M ^ Dc + 800 * M ≤ _
                            calc C * 16 ^ D * M ^ D + Cc * 4 ^ Dc * M ^ Dc + 800 * M
                                ≤ C * 16 ^ D * M ^ (max (max D Dc) 1) +
                                    Cc * 4 ^ Dc * M ^ (max (max D Dc) 1) +
                                    800 * M ^ (max (max D Dc) 1) :=
                                  Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hMD1)
                                    (Nat.mul_le_mul_left _ hMD2)) (Nat.mul_le_mul_left _ hM_D)
                              _ = (C * 16 ^ D + Cc * 4 ^ Dc + 800) * M ^ (max (max D Dc) 1) := by ring
                          have hmul := Nat.mul_le_mul hs1 hstep_bd
                          have heq_pow : M * M ^ (max (max D Dc) 1) = M ^ Dtot := by
                            dsimp [Dtot]; rw [Nat.pow_succ, Nat.mul_comm]
                          calc (S_cur.length + 1) * evnStepK C D Cc Dc arg.length
                              ≤ M * ((C * 16 ^ D + Cc * 4 ^ Dc + 800) * M ^ (max (max D Dc) 1)) := hmul
                            _ = (C * 16 ^ D + Cc * 4 ^ Dc + 800) * (M * M ^ (max (max D Dc) 1)) := by ring
                            _ = (C * 16 ^ D + Cc * 4 ^ Dc + 800) * M ^ Dtot := by rw [heq_pow]
                        cases hres : evalNegWordLoop cw kw subFn sRest q dEnc S_cur payC negT with
                        | none =>
                            rw [hres] at hfRes
                            have epop := sb_ifPop_true
                              (B0 := sbSeq1 (sbMoveWord 38 evnD evnOut evnScr) (sbRet (0 : Fin 2)))
                              (Bf := sbRet (1 : Fin 2)) hfRes (sb_ret (1 : Fin 2) (sbUpd sf evnFail []))
                            refine ⟨sbUpd sf evnFail [], ?_, fun w hw => by simp [evalNegFn, hu1, hu2, hu3, hu4, hu5,
                              hres] at hw⟩
                            have hc : 20 * arg.length + 30 + (20 * sd.length + 30 + (20 * qspn.length + 30 +
                                (20 * qs.length + 30 + (20 * pn.length + 30 +
                                  ((S_cur.length + 1) * evnStepK C D Cc Dc arg.length + 2 + (1 + 1)))))) ≤
                                Ctot * (arg.length + 2) ^ Dtot := by
                              have hC : Ctot * M ^ Dtot = (C * 16 ^ D + Cc * 4 ^ Dc + 800) * M ^ Dtot +
                                200 * M ^ Dtot := by
                                dsimp [Ctot]; ring
                              dsimp only [M] at hC hMD h1D hloop_bd; omega
                            rw [show (if (evalNegFn cw kw subFn arg).isSome = true then (0 : Fin 2) else 1) = 1 by
                              simp [evalNegFn, hu1, hu2, hu3, hu4, hu5, hres]]
                            exact sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3 (sb_seq2_0 e4
                              (sb_seq2_0 e5 (sb_seq1 eloop epop)))))) hc
                        | some w =>
                            rw [hres] at hfRes
                            obtain ⟨hfD, hfFl⟩ := hfRes
                            have emv := sb_moveWord (k := 38) (src := evnD) (dst := evnOut) (scr := evnScr)
                              (by decide) (by decide) (by decide) sf hfO hfSc
                            rw [hfD] at emv
                            have hw_bd : w.length ≤ dEnc.length + negT.length :=
                              evalNegWordLoop_len_le hBd sRest q S_cur payC negT dEnc w hres
                            refine ⟨sbUpd (sbUpd sf evnD []) evnOut w, ?_, fun w' hw' => by
                              simp only [evalNegFn, hu1, hu2, hu3, hu4, hu5, hres, Option.some.injEq] at hw'
                              subst hw'; simp [sbUpd, evnOut]⟩
                            have hc : 20 * arg.length + 30 + (20 * sd.length + 30 + (20 * qspn.length + 30 +
                                (20 * qs.length + 30 + (20 * pn.length + 30 +
                                  ((S_cur.length + 1) * evnStepK C D Cc Dc arg.length + 2 +
                                    (1 + (6 * w.length + 4 + 1))))))) ≤
                                Ctot * (arg.length + 2) ^ Dtot := by
                              have hC : Ctot * M ^ Dtot = (C * 16 ^ D + Cc * 4 ^ Dc + 800) * M ^ Dtot +
                                200 * M ^ Dtot := by
                                dsimp [Ctot]; ring
                              dsimp only [M] at hC hMD h1D hloop_bd; omega
                            rw [show (if (evalNegFn cw kw subFn arg).isSome = true then (0 : Fin 2) else 1) = 0 by
                              simp [evalNegFn, hu1, hu2, hu3, hu4, hu5, hres]]
                            exact sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3 (sb_seq2_0 e4
                              (sb_seq2_0 e5 (sb_seq1 eloop (sb_ifPop_empty hfFl (sb_seq1 emv
                                (sb_ret (0 : Fin 2) _))))))))) hc
  exact compileWordFn 23 (evalNegFn cw kw subFn) (evalNegSB cw kw pSub cSub kSub) Ctot Dtot 1 1 hB
    (fun arg w hw => by
      cases hu1 : unpackPairProof arg with
      | none => simp [evalNegFn, hu1] at hw
      | some pr1 =>
          rcases pr1 with ⟨sd, qspn⟩
          cases hu2 : unpackPairProof sd with
          | none => simp [evalNegFn, hu1, hu2] at hw
          | some pr2 =>
              rcases pr2 with ⟨sRest, dEnc⟩
              cases hu3 : unpackPairProof qspn with
              | none => simp [evalNegFn, hu1, hu2, hu3] at hw
              | some pr3 =>
                  rcases pr3 with ⟨qs, pn⟩
                  cases hu4 : unpackPairProof qs with
                  | none => simp [evalNegFn, hu1, hu2, hu3, hu4] at hw
                  | some pr4 =>
                      rcases pr4 with ⟨q, S_cur⟩
                      cases hu5 : unpackPairProof pn with
                      | none => simp [evalNegFn, hu1, hu2, hu3, hu4, hu5] at hw
                      | some pr5 =>
                          rcases pr5 with ⟨payC, negT⟩
                          simp only [evalNegFn, hu1, hu2, hu3, hu4, hu5] at hw
                          have h1 := unpackPairProof_eq_pair' hu1
                          have h2 := unpackPairProof_eq_pair' hu2
                          have h3 := unpackPairProof_eq_pair' hu3
                          have h5 := unpackPairProof_eq_pair' hu5
                          have hbd := evalNegWordLoop_len_le hBd sRest q S_cur payC negT dEnc w hw
                          rw [h1, pairPacket_length, h2, pairPacket_length, h3, pairPacket_length,
                            h5, pairPacket_length, Nat.pow_one]
                          omega)

end EvalNegCompiler

section EvalCertTreeCompiler

/-- Word-level loop backing `evalCertTreeQueries` using `ansRev = ansFwd.reverse`. -/
def evalCertTreeQueriesWord (M : ClockedOracleMachine) (lvl : OUPTowerLevel)
    (subFn : Word → Option Word) (S_lvl pkt : Word) (expected : Bool) (sRest : Word) :
    Nat → Word → Word → Word → Word → Word → Word → Option Word
  | 0, ansRev, _, curCert, curTree, dLvl, dRest =>
      if curCert == [] && curTree == [] &&
          (decide (BinaryMachine.evaluate M.p_dec (pairPacket pkt ansRev.reverse)
            (bmClock M.cd M.kd (pairPacket pkt ansRev.reverse)) = some true) == expected) then
        some (pairPacket dLvl dRest)
      else none
  | rem + 1, ansRev, seenQB, curCert, curTree, dLvl, dRest =>
      match unpackPairProof curCert, unpackPairProof curTree with
      | some (qCert, tlCert), some (qTree, tlTree) =>
          match unpackPairProof qCert with
          | some (bWord, payC) =>
              if bWord == [true] then
                match unpackPairProof payC, unpackPairProof qTree with
                | some (w, subC), some (subT, padT) =>
                    let q := bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq
                      (M.maxQueryLen pkt) pkt ansRev.reverse
                    if padT == [] && checkSeenQB q true seenQB &&
                        decide (w.length ≤ lvl.cw * (q.length + 1) ^ lvl.kw) then
                      let subArg := pairPacket (pairPacket sRest dRest)
                        (pairPacket (pairPacket q w) (pairPacket [true] (pairPacket subC subT)))
                      match subFn subArg with
                      | none => none
                      | some nextDRest =>
                          evalCertTreeQueriesWord M lvl subFn S_lvl pkt expected sRest
                            rem (true :: ansRev) (pairPacket (pairPacket q [true]) seenQB)
                            tlCert tlTree dLvl nextDRest
                    else none
                | _, _ => none
              else if bWord == [false] then
                let q := bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq
                  (M.maxQueryLen pkt) pkt ansRev.reverse
                if checkSeenQB q false seenQB then
                  match unpackPairProof qTree with
                  | some (negT, posSlot) =>
                      match evalNegWordLoop lvl.cw lvl.kw subFn sRest q dRest S_lvl payC negT with
                      | none => none
                      | some midDRest =>
                          if posSlot == [false] then
                            evalCertTreeQueriesWord M lvl subFn S_lvl pkt expected sRest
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
                                            let subArg := pairPacket (pairPacket sRest midDRest)
                                              (pairPacket (pairPacket q posW)
                                                (pairPacket [true] (pairPacket posC posT)))
                                            match subFn subArg with
                                            | none => none
                                            | some finDRest =>
                                                evalCertTreeQueriesWord M lvl subFn S_lvl pkt
                                                  expected sRest rem (false :: ansRev)
                                                  (pairPacket (pairPacket q [false]) seenQB)
                                                  tlCert tlTree (pairPacket posW dLvl) finDRest
                                          else none
                                      | none => none
                                  | none => none
                                else none
                            | none => none
                  | none => none
                else none
              else none
          | none => none
      | _, _ => none

/-- Word-encoded partial function backing `evalCertTree p₀ ct₀ kt₀ M tower`. -/
def evalCertTreeFn (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat) (M : ClockedOracleMachine) :
    List OUPTowerLevel → Word → Option Word
  | [], arg =>
      match unpackPairProof arg with
      | some (sd, qepct) =>
          match unpackPairProof sd, unpackPairProof qepct with
          | some (_, dEnc), some (pkt, epct) =>
              match unpackPairProof epct with
              | some (expW, ct) =>
                  match unpackPairProof ct with
                  | some (cert, tree) =>
                      if cert == [] && tree == [] then
                        let O₀ : Word → Bool := fun q =>
                          decide (BinaryMachine.evaluate p₀ q (bmClock ct₀ kt₀ q) = some true)
                        if expW == [true] then
                          if M.eval O₀ pkt = some true then some dEnc else none
                        else if expW == [false] then
                          if M.eval O₀ pkt ≠ some true then some dEnc else none
                        else none
                      else none
                  | none => none
              | none => none
          | _, _ => none
      | none => none
  | lvl :: rest, arg =>
      match unpackPairProof arg with
      | some (sd, qepct) =>
          match unpackPairProof sd, unpackPairProof qepct with
          | some (sEnc, dEnc), some (pkt, epct) =>
              match unpackPairProof sEnc, unpackPairProof dEnc, unpackPairProof epct with
              | some (S_lvl, sRest), some (dLvl, dRest), some (expW, ct) =>
                  match unpackPairProof ct with
                  | some (cert, tree) =>
                      if expW == [true] then
                        evalCertTreeQueriesWord M lvl
                          (evalCertTreeFn p₀ ct₀ kt₀ lvl.V rest) S_lvl pkt true sRest
                          (M.queryCount pkt) [] [] cert tree dLvl dRest
                      else if expW == [false] then
                        evalCertTreeQueriesWord M lvl
                          (evalCertTreeFn p₀ ct₀ kt₀ lvl.V rest) S_lvl pkt false sRest
                          (M.queryCount pkt) [] [] cert tree dLvl dRest
                      else none
                  | none => none
              | _, _, _ => none
          | _, _ => none
      | none => none

private lemma evalNegList_length_eq {cw kw : Nat}
    {subFn : List Word → Word → Bool → Word → Word → Option (List Word)} {m : Nat}
    (hpres : ∀ d pkt b c t res, subFn d pkt b c t = some res → res.length = d.length)
    (q : Word) :
    ∀ (nLen : Nat) (S_cur payC negT : Word) (curΔS res : List Word),
      S_cur.length ≤ nLen → curΔS.length = m →
      evalNegList cw kw subFn q S_cur payC negT curΔS = some res → res.length = m := by
  intro nLen
  induction nLen with
  | zero =>
      intro S_cur payC negT curΔS res hlen hm hev
      have hnil : S_cur = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil; rw [evalNegList_of_none (by simp [unpackPairProof, SATCertificate.parseUnary])] at hev
      split_ifs at hev; cases hev; exact hm
  | succ nLen ih =>
      intro S_cur payC negT curΔS res hlen hm hev
      cases huS : unpackPairProof S_cur with
      | none =>
          rw [evalNegList_of_none huS] at hev
          split_ifs at hev; cases hev; exact hm
      | some prS =>
          rcases prS with ⟨s, S_tl⟩
          have heq := unpackPairProof_eq_pair' huS
          have htl : S_tl.length ≤ nLen := by rw [heq, pairPacket_length] at hlen; omega
          rw [evalNegList_of_some huS] at hev
          split_ifs at hev with hsl
          · cases huP : unpackPairProof payC with
            | none => rw [huP] at hev; cases hev
            | some prP =>
                rcases prP with ⟨nc, payC'⟩
                cases huN : unpackPairProof negT with
                | none => rw [huP, huN] at hev; cases hev
                | some prN =>
                    rcases prN with ⟨nt, negT'⟩
                    rw [huP, huN] at hev; dsimp only at hev
                    cases hs : subFn curΔS (pairPacket q s) false nc nt with
                    | none => rw [hs] at hev; cases hev
                    | some nextΔS =>
                        rw [hs] at hev
                        exact ih S_tl payC' negT' nextΔS res htl ((hpres _ _ _ _ _ _ hs).trans hm) hev
          · exact ih S_tl payC negT curΔS res htl hm hev

private lemma evalCertTreeQueries_length_eq (M : ClockedOracleMachine) (lvl : OUPTowerLevel)
    {subEval : List Word → Word → Bool → Word → Word → Option (List Word)} {m : Nat}
    (hpres : ∀ d pkt b c t res, subEval d pkt b c t = some res → res.length = d.length)
    (S_lvl pkt : Word) (expected : Bool) :
    ∀ (rem : Nat) (ansFwd seenQB curCert curTree dLvl : Word) (dRest res : List Word),
      dRest.length = m →
      evalCertTreeQueries M lvl subEval S_lvl pkt expected rem ansFwd seenQB curCert curTree dLvl dRest = some res →
      res.length = m + 1 := by
  intro rem
  induction rem with
  | zero =>
      intro ansFwd seenQB curCert curTree dLvl dRest res hm hev
      simp only [evalCertTreeQueries] at hev
      split_ifs at hev; cases hev; rw [List.length_cons, hm]
  | succ rem ih =>
      intro ansFwd seenQB curCert curTree dLvl dRest res hm hev
      simp only [evalCertTreeQueries] at hev
      cases huC : unpackPairProof curCert with
      | none => simp [huC] at hev
      | some prC =>
          rcases prC with ⟨qCert, tlCert⟩
          cases huT : unpackPairProof curTree with
          | none => simp [huC, huT] at hev
          | some prT =>
              rcases prT with ⟨qTree, tlTree⟩
              simp only [huC, huT] at hev
              cases huQ : unpackPairProof qCert with
              | none => simp [huQ] at hev
              | some prQ =>
                  rcases prQ with ⟨bW, payC⟩
                  simp only [huQ] at hev
                  by_cases hbT : bW == [true]
                  · simp only [hbT, ↓reduceIte] at hev
                    cases huP : unpackPairProof payC with
                    | none => simp [huP] at hev
                    | some prP =>
                        rcases prP with ⟨w, subC⟩
                        cases huQT : unpackPairProof qTree with
                        | none => simp [huP, huQT] at hev
                        | some prQT =>
                            rcases prQT with ⟨subT, padT⟩
                            simp only [huP, huQT] at hev
                            split_ifs at hev
                            cases hs : subEval dRest (pairPacket _ w) true subC subT with
                            | none => rw [hs] at hev; cases hev
                            | some nextΔS =>
                                rw [hs] at hev
                                exact ih _ _ tlCert tlTree dLvl nextΔS res ((hpres _ _ _ _ _ _ hs).trans hm) hev
                  · simp only [hbT, Bool.false_eq_true, ↓reduceIte] at hev
                    by_cases hbF : bW == [false]
                    · simp only [hbF, ↓reduceIte] at hev
                      split_ifs at hev
                      cases huQT : unpackPairProof qTree with
                      | none => simp [huQT] at hev
                      | some prQT =>
                          rcases prQT with ⟨negT, posSlot⟩
                          simp only [huQT] at hev
                          cases hn : evalNegList lvl.cw lvl.kw subEval _ S_lvl payC negT dRest with
                          | none => rw [hn] at hev; cases hev
                          | some midΔS =>
                              rw [hn] at hev
                              have hmid : midΔS.length = m :=
                                evalNegList_length_eq hpres _ S_lvl.length S_lvl payC negT dRest midΔS le_rfl hm hn
                              split_ifs at hev
                              · exact ih _ _ tlCert tlTree dLvl midΔS res hmid hev
                              · cases huPS : unpackPairProof posSlot with
                                | none => simp [huPS] at hev
                                | some prPS =>
                                    rcases prPS with ⟨tag, posPay⟩
                                    simp only [huPS] at hev
                                    split_ifs at hev
                                    cases huPP : unpackPairProof posPay with
                                    | none => simp [huPP] at hev
                                    | some prPP =>
                                        rcases prPP with ⟨posW, posCT⟩
                                        simp only [huPP] at hev
                                        cases huPC : unpackPairProof posCT with
                                        | none => simp [huPC] at hev
                                        | some prPC =>
                                            rcases prPC with ⟨posC, posT⟩
                                            simp only [huPC] at hev
                                            split_ifs at hev
                                            cases hs : subEval midΔS (pairPacket _ posW) true posC posT with
                                            | none => rw [hs] at hev; cases hev
                                            | some finΔS =>
                                                rw [hs] at hev
                                                exact ih _ _ tlCert tlTree _ finΔS res
                                                  ((hpres _ _ _ _ _ _ hs).trans hmid) hev
                    · simp [hbF] at hev

/-- `evalCertTree` preserves the length of the tower witness-delta list `dSlist`. -/
theorem evalCertTree_length_eq (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat) :
    ∀ (tower : List OUPTowerLevel) (M : ClockedOracleMachine)
      (Slist dSlist : List Word) (pkt : Word) (expected : Bool) (cert tree : Word) (res : List Word),
      evalCertTree p₀ ct₀ kt₀ M tower Slist dSlist pkt expected cert tree = some res →
      res.length = dSlist.length := by
  intro tower
  induction tower with
  | nil =>
      intro M Slist dSlist pkt expected cert tree res hev
      simp only [evalCertTree] at hev
      split_ifs at hev; cases hev; rfl
  | cons lvl rest ih =>
      intro M Slist dSlist pkt expected cert tree res hev
      cases Slist with
      | nil => simp [evalCertTree] at hev
      | cons S_lvl S_rest =>
          cases dSlist with
          | nil => simp [evalCertTree] at hev
          | cons dLvl dRest =>
              simp only [evalCertTree] at hev
              exact evalCertTreeQueries_length_eq M lvl
                (fun d p b c t r hr => ih lvl.V S_rest d p b c t r hr)
                S_lvl pkt expected (M.queryCount pkt) [] [] cert tree dLvl dRest res rfl hev

private lemma evalCertTreeQueriesWord_eq (M : ClockedOracleMachine) (lvl : OUPTowerLevel)
    (subFn : Word → Option Word) (subEval : List Word → Word → Bool → Word → Word → Option (List Word))
    (S_lvl pkt : Word) (expected : Bool) (S_rest : List Word) {m : Nat}
    (hspec : ∀ d pktV b c t, d.length = m →
      subFn (pairPacket (pairPacket (encTowerS S_rest) (encTowerS d))
        (pairPacket pktV (pairPacket [b] (pairPacket c t)))) = (subEval d pktV b c t).map encTowerS)
    (hpres : ∀ d pktV b c t res, subEval d pktV b c t = some res → res.length = d.length) :
    ∀ (rem : Nat) (ansFwd seenQB curCert curTree dLvl : Word) (dRest : List Word),
      dRest.length = m →
      evalCertTreeQueriesWord M lvl subFn S_lvl pkt expected (encTowerS S_rest)
        rem ansFwd.reverse seenQB curCert curTree dLvl (encTowerS dRest) =
      (evalCertTreeQueries M lvl subEval S_lvl pkt expected rem ansFwd seenQB curCert curTree dLvl dRest).map
        encTowerS := by
  intro rem
  induction rem with
  | zero =>
      intro ansFwd seenQB curCert curTree dLvl dRest _
      simp only [evalCertTreeQueriesWord, evalCertTreeQueries, List.reverse_reverse]
      split_ifs <;> rfl
  | succ rem ih =>
      intro ansFwd seenQB curCert curTree dLvl dRest hd
      simp only [evalCertTreeQueriesWord, evalCertTreeQueries]
      cases huC : unpackPairProof curCert with
      | none => simp
      | some prC =>
          rcases prC with ⟨qCert, tlCert⟩
          cases huT : unpackPairProof curTree with
          | none => simp
          | some prT =>
              rcases prT with ⟨qTree, tlTree⟩
              simp only
              cases huQ : unpackPairProof qCert with
              | none => simp
              | some prQ =>
                  rcases prQ with ⟨bW, payC⟩
                  simp only
                  by_cases hbT : bW == [true]
                  · simp only [hbT, ↓reduceIte]
                    cases huP : unpackPairProof payC with
                    | none => simp
                    | some prP =>
                        rcases prP with ⟨w, subC⟩
                        cases huQT : unpackPairProof qTree with
                        | none => simp
                        | some prQT =>
                            rcases prQT with ⟨subT, padT⟩
                            simp only [List.reverse_reverse]
                            split_ifs
                            · rw [hspec dRest (pairPacket _ w) true subC subT hd]
                              cases hs : subEval dRest (pairPacket _ w) true subC subT with
                              | none => simp
                              | some nextΔS =>
                                  simp only [Option.map_some]
                                  simpa [List.reverse_append] using ih (ansFwd ++ [true])
                                    (pairPacket (pairPacket _ [true]) seenQB) tlCert tlTree dLvl nextΔS
                                    ((hpres _ _ _ _ _ _ hs).trans hd)
                            · rfl
                  · simp only [hbT, Bool.false_eq_true, ↓reduceIte]
                    by_cases hbF : bW == [false]
                    · simp only [hbF, ↓reduceIte, List.reverse_reverse]
                      split_ifs
                      · cases huQT : unpackPairProof qTree with
                        | none => simp
                        | some prQT =>
                            rcases prQT with ⟨negT, posSlot⟩
                            simp only
                            rw [evalNegWordLoop_eq m lvl.cw lvl.kw subFn subEval S_rest hspec hpres _
                              S_lvl payC negT dRest hd]
                            cases hn : evalNegList lvl.cw lvl.kw subEval _ S_lvl payC negT dRest with
                            | none => simp
                            | some midΔS =>
                                simp only [Option.map_some]
                                have hmid : midΔS.length = m :=
                                  evalNegList_length_eq hpres _ S_lvl.length S_lvl payC negT dRest midΔS
                                    le_rfl hd hn
                                split_ifs
                                · simpa [List.reverse_append] using ih (ansFwd ++ [false])
                                    (pairPacket (pairPacket _ [false]) seenQB) tlCert tlTree dLvl midΔS hmid
                                · cases huPS : unpackPairProof posSlot with
                                  | none => simp
                                  | some prPS =>
                                      rcases prPS with ⟨tag, posPay⟩
                                      simp only
                                      split_ifs
                                      · cases huPP : unpackPairProof posPay with
                                        | none => simp
                                        | some prPP =>
                                            rcases prPP with ⟨posW, posCT⟩
                                            simp only
                                            cases huPC : unpackPairProof posCT with
                                            | none => simp
                                            | some prPC =>
                                                rcases prPC with ⟨posC, posT⟩
                                                simp only
                                                split_ifs
                                                · rw [hspec midΔS (pairPacket _ posW) true posC posT hmid]
                                                  cases hs : subEval midΔS (pairPacket _ posW) true posC posT with
                                                  | none => simp
                                                  | some finΔS =>
                                                      simp only [Option.map_some]
                                                      simpa [List.reverse_append] using ih (ansFwd ++ [false])
                                                        (pairPacket (pairPacket _ [false]) seenQB)
                                                        tlCert tlTree (pairPacket posW dLvl) finΔS
                                                        ((hpres _ _ _ _ _ _ hs).trans hmid)
                                                · rfl
                                      · rfl
                      · rfl
                    · simp [hbF]

/-- Semantic equivalence between `evalCertTreeFn` and `evalCertTree` under `encTowerS`. -/
theorem evalCertTreeFn_eq (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat) :
    ∀ (tower : List OUPTowerLevel) (M : ClockedOracleMachine)
      (Slist dSlist : List Word) (pkt : Word) (expected : Bool) (cert tree : Word),
      Slist.length = tower.length → dSlist.length = tower.length →
      evalCertTreeFn p₀ ct₀ kt₀ M tower
          (pairPacket (pairPacket (encTowerS Slist) (encTowerS dSlist))
            (pairPacket pkt (pairPacket [expected] (pairPacket cert tree)))) =
        (evalCertTree p₀ ct₀ kt₀ M tower Slist dSlist pkt expected cert tree).map encTowerS := by
  intro tower
  induction tower with
  | nil =>
      intro M Slist dSlist pkt expected cert tree _ hd
      have hdnil : dSlist = [] := List.eq_nil_of_length_eq_zero hd
      subst hdnil
      simp only [evalCertTreeFn, evalCertTree, unpackPairProof_pairProof]
      cases expected <;>
        simp only [beq_self_eq_true, show ([false] == [true]) = false by rfl,
          Bool.false_eq_true, ↓reduceIte] <;>
        by_cases hM : M.eval (fun q => decide
            (BinaryMachine.evaluate p₀ q (bmClock ct₀ kt₀ q) = some true)) pkt = some true <;>
        simp [hM, encTowerS]
  | cons lvl rest ih =>
      intro M Slist dSlist pkt expected cert tree hS hd
      cases Slist with
      | nil => simp at hS
      | cons S_lvl S_rest =>
          cases dSlist with
          | nil => simp at hd
          | cons dLvl dRest =>
              simp only [List.length_cons, Nat.succ.injEq] at hS hd
              simp only [evalCertTreeFn, evalCertTree, encTowerS, unpackPairProof_pairProof]
              have hsub : ∀ d pktV b c t, d.length = rest.length →
                  evalCertTreeFn p₀ ct₀ kt₀ lvl.V rest
                    (pairPacket (pairPacket (encTowerS S_rest) (encTowerS d))
                      (pairPacket pktV (pairPacket [b] (pairPacket c t)))) =
                    (evalCertTree p₀ ct₀ kt₀ lvl.V rest S_rest d pktV b c t).map encTowerS :=
                fun d pktV b c t hdl => ih lvl.V S_rest d pktV b c t hS hdl
              have hpres : ∀ d pktV b c t res,
                  evalCertTree p₀ ct₀ kt₀ lvl.V rest S_rest d pktV b c t = some res →
                  res.length = d.length :=
                fun d pktV b c t r hr => evalCertTree_length_eq p₀ ct₀ kt₀ rest lvl.V S_rest d pktV b c t r hr
              cases expected
              · simp only [show ([false] == [true]) = false by rfl, Bool.false_eq_true, ↓reduceIte,
                  beq_self_eq_true]
                simpa using evalCertTreeQueriesWord_eq M lvl (evalCertTreeFn p₀ ct₀ kt₀ lvl.V rest)
                  (fun curΔS pktV expV cV tV =>
                    evalCertTree p₀ ct₀ kt₀ lvl.V rest S_rest curΔS pktV expV cV tV)
                  S_lvl pkt false S_rest hsub hpres (M.queryCount pkt) [] [] cert tree dLvl dRest hd
              · simp only [beq_self_eq_true, ↓reduceIte]
                simpa using evalCertTreeQueriesWord_eq M lvl (evalCertTreeFn p₀ ct₀ kt₀ lvl.V rest)
                  (fun curΔS pktV expV cV tV =>
                    evalCertTree p₀ ct₀ kt₀ lvl.V rest S_rest curΔS pktV expV cV tV)
                  S_lvl pkt true S_rest hsub hpres (M.queryCount pkt) [] [] cert tree dLvl dRest hd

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
                  rcases prQ with ⟨bW, payC⟩
                  simp only [huQ] at hw
                  by_cases hbT : bW == [true]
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
                    by_cases hbF : bW == [false]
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

/-- `evalCertTreeFn` satisfies `EvalSubResBounded` for every tower. -/
theorem evalCertTreeFn_subResBounded (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat) :
    ∀ (tower : List OUPTowerLevel) (M : ClockedOracleMachine),
      EvalSubResBounded (evalCertTreeFn p₀ ct₀ kt₀ M tower) := by
  intro tower
  induction tower with
  | nil =>
      intro M sEnc dEnc pkt expW cert tree w hw
      simp only [evalCertTreeFn, unpackPairProof_pairProof] at hw
      split_ifs at hw <;> cases hw <;> omega
  | cons lvl rest ih =>
      intro M sEnc dEnc pkt expW cert tree w hw
      simp only [evalCertTreeFn, unpackPairProof_pairProof] at hw
      cases huS : unpackPairProof sEnc with
      | none => simp [huS] at hw
      | some prS =>
          rcases prS with ⟨S_lvl, sRest⟩
          cases huD : unpackPairProof dEnc with
          | none => simp [huS, huD] at hw
          | some prD =>
              rcases prD with ⟨dLvl, dRest⟩
              have heqD := unpackPairProof_eq_pair' huD
              have hDlen : dEnc.length = (pairPacket dLvl dRest).length := by rw [heqD]
              simp only [huS, huD, unpackPairProof_pairProof] at hw
              rw [hDlen]
              split_ifs at hw
              · exact evalCertTreeQueriesWord_len_le M lvl (ih lvl.V) S_lvl pkt true sRest
                  (M.queryCount pkt) [] [] cert tree dLvl dRest w hw
              · exact evalCertTreeQueriesWord_len_le M lvl (ih lvl.V) S_lvl pkt false sRest
                  (M.queryCount pkt) [] [] cert tree dLvl dRest w hw

private abbrev nilArg : Fin 26 := ⟨12, by omega⟩
private abbrev nilOut : Fin 26 := ⟨13, by omega⟩
private abbrev nilU1 : Fin 26 := ⟨14, by omega⟩
private abbrev nilU2 : Fin 26 := ⟨15, by omega⟩
private abbrev nilCert : Fin 26 := ⟨16, by omega⟩
private abbrev nilTree : Fin 26 := ⟨17, by omega⟩
private abbrev nilTmp : Fin 26 := ⟨18, by omega⟩
private abbrev nilScr : Fin 26 := ⟨20, by omega⟩
private abbrev nilD : Fin 26 := ⟨24, by omega⟩
private abbrev nilExp : Fin 26 := ⟨25, by omega⟩

private def evalNilOracleSB (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat) : StackBlock 26 2 :=
  sbSeq3 (sbRunClockedBM p₀ ct₀ kt₀ 14 ⟨14, by omega⟩) (sbRet 0) (sbRet 1) (sbRet 1)

private def evalNilAfterUnpackSB (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat)
    (M : ClockedOracleMachine) : StackBlock 26 2 :=
  let onEval (b : Bool) : StackBlock 26 2 :=
    sbSeq2 (sbEqSingleton 26 nilExp b)
      (sbSeq1 (sbMoveWord 26 nilD nilOut nilScr) (sbRet 0))
      (sbRet 1)
  sbSeq2 (sbIsNil 26 nilCert)
    (sbSeq2 (sbIsNil 26 nilTree)
      (sbSeq2 (sbEvalOracle M 1 (evalNilOracleSB p₀ ct₀ kt₀)) (onEval true) (onEval false))
      (sbRet 1))
    (sbRet 1)

private def evalNilSB (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat)
    (M : ClockedOracleMachine) : StackBlock 26 2 :=
  sbSeq2 (sbUnpackPairTotal 26 nilArg nilU1 nilU2 nilScr)
    (sbSeq2 (sbUnpackPairTotal 26 nilU1 nilTmp nilD nilScr)
      (sbSeq1 (sbClear 26 nilTmp)
        (sbSeq2 (sbUnpackPairTotal 26 nilU2 nilArg nilTmp nilScr)
          (sbSeq2 (sbUnpackPairTotal 26 nilTmp nilExp nilU1 nilScr)
            (sbSeq2 (sbUnpackPairTotal 26 nilU1 nilCert nilTree nilScr)
              (evalNilAfterUnpackSB p₀ ct₀ kt₀ M)
              (sbRet 1))
            (sbRet 1))
          (sbRet 1)))
      (sbRet 1))
    (sbRet 1)

private lemma evalNil_afterUnpack_spec (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat)
    (M : ClockedOracleMachine) (C₀ D₀ Cev Dev : Nat)
    (hBM₀ : ∀ (st : SBState 26), (∀ r : Fin 26, r.val < 12 → st r = []) →
      SB (sbRunClockedBM p₀ ct₀ kt₀ 14 ⟨14, by omega⟩) st
        (match BinaryMachine.evaluate p₀ (st ⟨14, by omega⟩)
            (bmClock ct₀ kt₀ (st ⟨14, by omega⟩)) with
         | some true => 0 | some false => 1 | none => 2)
        st (C₀ * ((st ⟨14, by omega⟩).length + 2) ^ D₀))
    (hEv_raw : ∀ (O : Word → Bool) (st : SBState 26) (auxLen : Nat),
      (∀ r : Fin 26, r.val < 12 → st r = []) →
      (∀ r : Fin 26, 13 ≤ r.val → r.val < 24 → st r = []) →
      (∀ (sa : SBState 26),
        (∀ r : Fin 26, r.val < 12 → sa r = []) →
        (∀ r : Fin 26, 15 ≤ r.val → r.val < 23 → sa r = []) →
        (∀ r : Fin 26, 24 ≤ r.val → sa r = st r) →
        (sa ⟨14, by omega⟩).length ≤ M.maxQueryLen (st ⟨12, by omega⟩) →
        (sa ⟨13, by omega⟩).length ≤ M.queryCount (st ⟨12, by omega⟩) →
        (sa ⟨23, by omega⟩).length ≤ M.queryCount (st ⟨12, by omega⟩) →
        sa ⟨12, by omega⟩ = st ⟨12, by omega⟩ →
        SB (evalNilOracleSB p₀ ct₀ kt₀) sa (if O (sa ⟨14, by omega⟩) then 0 else 1) sa
          ((C₀ + 1) * ((sa ⟨14, by omega⟩).length + (sa ⟨12, by omega⟩).length + auxLen + 2) ^ D₀)) →
      SB (sbEvalOracle M 1 (evalNilOracleSB p₀ ct₀ kt₀)) st
        (if decide (M.eval O (st ⟨12, by omega⟩) = some true) then 0 else 1)
        st (Cev * ((st ⟨12, by omega⟩).length + auxLen + 2) ^ Dev))
    (pkt dEnc expW cert tree : Word) (st : SBState 26)
    (hst : st = fun r : Fin 26 =>
      if r = nilArg then pkt else if r = nilD then dEnc else if r = nilExp then expW
      else if r = nilCert then cert else if r = nilTree then tree else []) :
    let O₀ : Word → Bool := fun q =>
      decide (BinaryMachine.evaluate p₀ q (bmClock ct₀ kt₀ q) = some true)
    let ok : Bool := (cert == [] && tree == []) &&
      ((expW == [true] && decide (M.eval O₀ pkt = some true)) ||
       (expW == [false] && !decide (M.eval O₀ pkt = some true)))
    ∃ st', SB (evalNilAfterUnpackSB p₀ ct₀ kt₀ M) st (if ok then 0 else 1) st'
        (Cev * (pkt.length + 2) ^ Dev + 6 * dEnc.length + 20) ∧
      (ok = true → st' nilOut = dEnc) := by
  intro O₀ ok
  have hstC : st nilCert = cert := by
    rw [hst]; simp [show nilCert ≠ nilArg by decide, show nilCert ≠ nilD by decide,
      show nilCert ≠ nilExp by decide]
  have hstT : st nilTree = tree := by
    rw [hst]; simp [show nilTree ≠ nilArg by decide, show nilTree ≠ nilD by decide,
      show nilTree ≠ nilExp by decide, show nilTree ≠ nilCert by decide]
  have hstP : st nilArg = pkt := by rw [hst]; simp
  have hstD : st nilD = dEnc := by rw [hst]; simp [show nilD ≠ nilArg by decide]
  have hstE : st nilExp = expW := by
    rw [hst]; simp [show nilExp ≠ nilArg by decide, show nilExp ≠ nilD by decide]
  have hstOut : st nilOut = [] := by
    rw [hst]; simp [show nilOut ≠ nilArg by decide, show nilOut ≠ nilD by decide,
      show nilOut ≠ nilExp by decide, show nilOut ≠ nilCert by decide, show nilOut ≠ nilTree by decide]
  have hstScr : st nilScr = [] := by
    rw [hst]; simp [show nilScr ≠ nilArg by decide, show nilScr ≠ nilD by decide,
      show nilScr ≠ nilExp by decide, show nilScr ≠ nilCert by decide, show nilScr ≠ nilTree by decide]
  have eiC := sb_isNil nilCert st; rw [hstC] at eiC
  by_cases hC : cert = []
  · subst hC; simp only [beq_self_eq_true] at eiC
    have eiT := sb_isNil nilTree st; rw [hstT] at eiT
    by_cases hT : tree = []
    · subst hT; simp only [beq_self_eq_true] at eiT
      have horac : ∀ (sa : SBState 26),
          (∀ r : Fin 26, r.val < 12 → sa r = []) →
          (∀ r : Fin 26, 15 ≤ r.val → r.val < 23 → sa r = []) →
          (∀ r : Fin 26, 24 ≤ r.val → sa r = st r) →
          (sa ⟨14, by omega⟩).length ≤ M.maxQueryLen (st ⟨12, by omega⟩) →
          (sa ⟨13, by omega⟩).length ≤ M.queryCount (st ⟨12, by omega⟩) →
          (sa ⟨23, by omega⟩).length ≤ M.queryCount (st ⟨12, by omega⟩) →
          sa ⟨12, by omega⟩ = st ⟨12, by omega⟩ →
          SB (evalNilOracleSB p₀ ct₀ kt₀) sa (if O₀ (sa ⟨14, by omega⟩) then 0 else 1) sa
            ((C₀ + 1) * ((sa ⟨14, by omega⟩).length + (sa ⟨12, by omega⟩).length + 0 + 2) ^ D₀) := by
        intro sa hla _ _ _ _ _ _
        have ebm := hBM₀ sa hla
        have hev_eq : SB (evalNilOracleSB p₀ ct₀ kt₀) sa (if O₀ (sa ⟨14, by omega⟩) then 0 else 1) sa
            (C₀ * ((sa ⟨14, by omega⟩).length + 2) ^ D₀ + 1) := by
          cases hbm : BinaryMachine.evaluate p₀ (sa ⟨14, by omega⟩) (bmClock ct₀ kt₀ (sa ⟨14, by omega⟩)) with
          | none =>
              rw [hbm] at ebm
              have hbm' : BinaryMachine.evaluate p₀ (sa 14) (bmClock ct₀ kt₀ (sa 14)) = none := hbm
              have h0 : (if O₀ (sa ⟨14, by omega⟩) then (0 : Fin 2) else 1) = 1 := by
                simp [O₀, show (⟨14, by omega⟩ : Fin 26) = 14 from rfl, hbm']
              rw [h0]
              exact sb_seq3_2 (B₀ := sbRet (0 : Fin 2)) (B₁ := sbRet (1 : Fin 2)) ebm (sb_ret (1 : Fin 2) sa)
          | some b =>
              cases b
              · rw [hbm] at ebm
                have hbm' : BinaryMachine.evaluate p₀ (sa 14) (bmClock ct₀ kt₀ (sa 14)) = some false := hbm
                have h0 : (if O₀ (sa ⟨14, by omega⟩) then (0 : Fin 2) else 1) = 1 := by
                  simp [O₀, show (⟨14, by omega⟩ : Fin 26) = 14 from rfl, hbm']
                rw [h0]
                exact sb_seq3_1 (B₀ := sbRet (0 : Fin 2)) (B₂ := sbRet (1 : Fin 2)) ebm (sb_ret (1 : Fin 2) sa)
              · rw [hbm] at ebm
                have hbm' : BinaryMachine.evaluate p₀ (sa 14) (bmClock ct₀ kt₀ (sa 14)) = some true := hbm
                have h0 : (if O₀ (sa ⟨14, by omega⟩) then (0 : Fin 2) else 1) = 0 := by
                  simp [O₀, show (⟨14, by omega⟩ : Fin 26) = 14 from rfl, hbm']
                rw [h0]
                exact sb_seq3_0 (B₁ := sbRet (1 : Fin 2)) (B₂ := sbRet (1 : Fin 2)) ebm (sb_ret (0 : Fin 2) sa)
        have hpow : ((sa ⟨14, by omega⟩).length + 2) ^ D₀ ≤
            ((sa ⟨14, by omega⟩).length + (sa ⟨12, by omega⟩).length + 0 + 2) ^ D₀ :=
          Nat.pow_le_pow_left (by omega) D₀
        have h1p : 1 ≤ ((sa ⟨14, by omega⟩).length + (sa ⟨12, by omega⟩).length + 0 + 2) ^ D₀ :=
          Nat.one_le_pow _ _ (by omega)
        exact sb_weaken hev_eq (by nlinarith)
      have eev := hEv_raw O₀ st 0
        (fun r hr => by
          rw [hst]; simp [nilArg, nilD, nilExp, nilCert, nilTree, Fin.ext_iff,
            show r.val ≠ 12 by omega, show r.val ≠ 24 by omega, show r.val ≠ 25 by omega,
            show r.val ≠ 16 by omega, show r.val ≠ 17 by omega])
        (fun r hr1 hr2 => by
          rw [hst]; simp [nilArg, nilD, nilExp, nilCert, nilTree, Fin.ext_iff,
            show r.val ≠ 12 by omega, show r.val ≠ 24 by omega, show r.val ≠ 25 by omega])
        horac
      rw [show st ⟨12, by omega⟩ = pkt from hstP] at eev
      have eev' : SB (sbEvalOracle M 1 (evalNilOracleSB p₀ ct₀ kt₀)) st
          (if decide (M.eval O₀ pkt = some true) then 0 else 1) st (Cev * (pkt.length + 2) ^ Dev) := by
        simpa using eev
      clear eev; rename' eev' => eev
      by_cases hM : M.eval O₀ pkt = some true
      · simp only [hM, decide_true, ↓reduceIte] at eev
        have esE := sb_eqSingleton (k := 26) nilExp true st; rw [hstE] at esE
        by_cases hET : expW = [true]
        · subst hET; simp only [beq_self_eq_true, ↓reduceIte] at esE
          have emv := sb_moveWord (k := 26) (src := nilD) (dst := nilOut) (scr := nilScr)
            (by decide) (by decide) (by decide) st hstOut hstScr
          rw [hstD] at emv
          have hok : ok = true := by dsimp [ok]; simp [hM]
          rw [hok]
          refine ⟨sbUpd (sbUpd st nilD []) nilOut dEnc, ?_, fun _ => by simp [sbUpd, nilOut]⟩
          exact sb_weaken (sb_seq2_0 eiC (sb_seq2_0 eiT (sb_seq2_0 eev
            (sb_seq2_0 esE (sb_seq1 emv (sb_ret (0 : Fin 2) _)))))) (by omega)
        · have hETf : (expW == [true]) = false := beq_false_of_ne hET
          simp only [hETf, Bool.false_eq_true, ↓reduceIte] at esE
          have hok : ok = false := by dsimp [ok]; simp [hM, hETf]
          rw [hok]
          refine ⟨st, ?_, fun h => by cases h⟩
          exact sb_weaken (sb_seq2_0 eiC (sb_seq2_0 eiT (sb_seq2_0 eev
            (sb_seq2_1 esE (sb_ret (1 : Fin 2) st))))) (by omega)
      · have hMf : decide (M.eval O₀ pkt = some true) = false := decide_eq_false hM
        rw [hMf] at eev
        have esE := sb_eqSingleton (k := 26) nilExp false st; rw [hstE] at esE
        by_cases hEF : expW = [false]
        · subst hEF; simp only [beq_self_eq_true, ↓reduceIte] at esE
          have emv := sb_moveWord (k := 26) (src := nilD) (dst := nilOut) (scr := nilScr)
            (by decide) (by decide) (by decide) st hstOut hstScr
          rw [hstD] at emv
          have hok : ok = true := by dsimp [ok]; simp [hM]
          rw [hok]
          refine ⟨sbUpd (sbUpd st nilD []) nilOut dEnc, ?_, fun _ => by simp [sbUpd, nilOut]⟩
          exact sb_weaken (sb_seq2_0 eiC (sb_seq2_0 eiT (sb_seq2_1 eev
            (sb_seq2_0 esE (sb_seq1 emv (sb_ret (0 : Fin 2) _)))))) (by omega)
        · have hEFf : (expW == [false]) = false := beq_false_of_ne hEF
          simp only [hEFf, Bool.false_eq_true, ↓reduceIte] at esE
          have hok : ok = false := by dsimp [ok]; simp [hMf, hEFf]
          rw [hok]
          refine ⟨st, ?_, fun h => by cases h⟩
          exact sb_weaken (sb_seq2_0 eiC (sb_seq2_0 eiT (sb_seq2_1 eev
            (sb_seq2_1 esE (sb_ret (1 : Fin 2) st))))) (by omega)
    · have hTf : (tree == []) = false := beq_false_of_ne hT
      simp only [hTf, Bool.false_eq_true, ↓reduceIte] at eiT
      have hok : ok = false := by dsimp [ok]; simp [hTf]
      rw [hok]
      refine ⟨st, ?_, fun h => by cases h⟩
      exact sb_weaken (sb_seq2_0 eiC (sb_seq2_1 eiT (sb_ret (1 : Fin 2) st))) (by omega)
  · have hCf : (cert == []) = false := beq_false_of_ne hC
    simp only [hCf, Bool.false_eq_true, ↓reduceIte] at eiC
    have hok : ok = false := by dsimp [ok]; simp [hCf]
    rw [hok]
    refine ⟨st, ?_, fun h => by cases h⟩
    exact sb_weaken (sb_seq2_1 eiC (sb_ret (1 : Fin 2) st)) (by omega)

/-- Compiles the base case `evalCertTreeFn p₀ ct₀ kt₀ M []`. -/
theorem compileEvalCertTree_nil (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat)
    (M : ClockedOracleMachine) :
    ∃ p c kB, IsWordOracleProg (evalCertTreeFn p₀ ct₀ kt₀ M []) p c kB 1 1 := by
  obtain ⟨C₀, D₀, hBM₀⟩ := sb_runClockedBM_poly p₀ ct₀ kt₀ 14 ⟨14, by omega⟩ (by decide)
  obtain ⟨Cev, Dev, hEv_raw⟩ := sb_evalOracle_bounded M 1 (evalNilOracleSB p₀ ct₀ kt₀) (C₀ + 1) D₀
  let Ctot := Cev + 200
  let Dtot := max Dev 1 + 1
  have hB : ∀ arg : Word, ∃ st',
      SB (evalNilSB p₀ ct₀ kt₀ M) (fun i : Fin 26 => if i.val = 12 then arg else [])
        (if (evalCertTreeFn p₀ ct₀ kt₀ M [] arg).isSome then 0 else 1) st'
        (Ctot * (arg.length + 2) ^ Dtot) ∧
      (∀ w, evalCertTreeFn p₀ ct₀ kt₀ M [] arg = some w → st' ⟨13, by omega⟩ = w) := by
    intro arg
    let m := arg.length + 2
    have hm1 : 1 ≤ m := by dsimp [m]; omega
    have hmD : m ≤ m ^ Dtot := by
      simpa using Nat.pow_le_pow_right hm1 (show 1 ≤ Dtot by dsimp [Dtot]; omega)
    let st0 : SBState 26 := fun i => if i.val = 12 then arg else []
    obtain ⟨s1, e1, h1s, _⟩ := sb_unpackPairTotal (k := 26) (pkt := nilArg) (rU := nilU1) (rV := nilU2)
      (rScr := nilScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) st0
      rfl rfl rfl
    change SB _ st0 _ s1 _ at e1
    cases hu1 : unpackPairProof arg with
    | none =>
        rw [show st0 nilArg = arg from rfl, hu1] at e1
        refine ⟨s1, ?_, fun w hw => by simp [evalCertTreeFn, hu1] at hw⟩
        have hc : 20 * arg.length + 30 + 1 ≤ Ctot * m ^ Dtot := by
          have : 20 * m ≤ Ctot * m ^ Dtot := Nat.mul_le_mul (by dsimp [Ctot]; omega) hmD
          dsimp only [m] at this ⊢; omega
        simpa [evalNilSB, evalCertTreeFn, hu1] using
          sb_weaken (sb_seq2_1 e1 (sb_ret (1 : Fin 2) s1)) (by dsimp [m] at hc; exact hc)
    | some pr1 =>
        rcases pr1 with ⟨sd, qepct⟩
        have heq1 := unpackPairProof_eq_pair' hu1
        have hl1 : 2 * sd.length + qepct.length + 1 = arg.length := by rw [heq1, pairPacket_length]
        rw [show st0 nilArg = arg from rfl, hu1] at e1; rw [h1s sd qepct hu1] at e1
        let s1' := sbUpd (sbUpd (sbUpd st0 nilArg []) nilU1 sd) nilU2 qepct
        obtain ⟨s2, e2, h2s, _⟩ := sb_unpackPairTotal (k := 26) (pkt := nilU1) (rU := nilTmp) (rV := nilD)
          (rScr := nilScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s1'
          (by simp [s1', sbUpd, st0]) (by simp [s1', sbUpd, st0]) (by simp [s1', sbUpd, st0])
        rw [show s1' nilU1 = sd by simp [s1', sbUpd]] at e2 h2s
        cases hu2 : unpackPairProof sd with
        | none =>
            rw [hu2] at e2
            refine ⟨s2, ?_, fun w hw => by simp [evalCertTreeFn, hu1, hu2] at hw⟩
            have hc : 20 * arg.length + 30 + (20 * sd.length + 30 + 1) ≤ Ctot * m ^ Dtot := by
              have : 50 * m ≤ Ctot * m ^ Dtot := Nat.mul_le_mul (by dsimp [Ctot]; omega) hmD
              dsimp only [m] at this ⊢; omega
            simpa [evalNilSB, evalCertTreeFn, hu1, hu2] using
              sb_weaken (sb_seq2_0 e1 (sb_seq2_1 e2 (sb_ret (1 : Fin 2) s2)))
                (by dsimp [m] at hc; exact hc)
        | some pr2 =>
            rcases pr2 with ⟨sEnc, dEnc⟩
            have heq2 := unpackPairProof_eq_pair' hu2
            have hl2 : 2 * sEnc.length + dEnc.length + 1 = sd.length := by rw [heq2, pairPacket_length]
            rw [hu2] at e2; rw [h2s sEnc dEnc hu2] at e2
            let s2' := sbUpd (sbUpd (sbUpd s1' nilU1 []) nilTmp sEnc) nilD dEnc
            have ecT := sb_clear nilTmp s2'
            rw [show s2' nilTmp = sEnc by simp [s2', sbUpd]] at ecT
            let s3 := sbUpd s2' nilTmp []
            obtain ⟨s4, e4, h4s, _⟩ := sb_unpackPairTotal (k := 26) (pkt := nilU2) (rU := nilArg)
              (rV := nilTmp) (rScr := nilScr) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) s3 (by simp [s3, s2', s1', sbUpd, st0])
              (by simp [s3, s2']) (by simp [s3, s2', s1', sbUpd, st0])
            rw [show s3 nilU2 = qepct by simp [s3, s2', s1', sbUpd]] at e4 h4s
            cases hu3 : unpackPairProof qepct with
            | none =>
                rw [hu3] at e4
                refine ⟨s4, ?_, fun w hw => by simp [evalCertTreeFn, hu1, hu2, hu3] at hw⟩
                have hc : 20 * arg.length + 30 + (20 * sd.length + 30 + (2 * sEnc.length + 2 +
                    (20 * qepct.length + 30 + 1))) ≤ Ctot * m ^ Dtot := by
                  have : 80 * m ≤ Ctot * m ^ Dtot := Nat.mul_le_mul (by dsimp [Ctot]; omega) hmD
                  dsimp only [m] at this ⊢; omega
                simpa [evalNilSB, evalCertTreeFn, hu1, hu2, hu3] using
                  sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq1 ecT (sb_seq2_1 e4 (sb_ret (1 : Fin 2) s4)))))
                    (by dsimp [m] at hc; exact hc)
            | some pr3 =>
                rcases pr3 with ⟨pkt, epct⟩
                have heq3 := unpackPairProof_eq_pair' hu3
                have hl3 : 2 * pkt.length + epct.length + 1 = qepct.length := by rw [heq3, pairPacket_length]
                rw [hu3] at e4; rw [h4s pkt epct hu3] at e4
                let s4' := sbUpd (sbUpd (sbUpd s3 nilU2 []) nilArg pkt) nilTmp epct
                obtain ⟨s5, e5, h5s, _⟩ := sb_unpackPairTotal (k := 26) (pkt := nilTmp) (rU := nilExp)
                  (rV := nilU1) (rScr := nilScr) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) s4' (by simp [s4', s3, s2', s1', sbUpd, st0])
                  (by simp [s4', s3, s2', s1', sbUpd]) (by simp [s4', s3, s2', s1', sbUpd, st0])
                rw [show s4' nilTmp = epct by simp [s4']] at e5 h5s
                cases hu4 : unpackPairProof epct with
                | none =>
                    rw [hu4] at e5
                    refine ⟨s5, ?_, fun w hw => by simp [evalCertTreeFn, hu1, hu2, hu3, hu4] at hw⟩
                    have hc : 20 * arg.length + 30 + (20 * sd.length + 30 + (2 * sEnc.length + 2 +
                        (20 * qepct.length + 30 + (20 * epct.length + 30 + 1)))) ≤ Ctot * m ^ Dtot := by
                      have : 110 * m ≤ Ctot * m ^ Dtot := Nat.mul_le_mul (by dsimp [Ctot]; omega) hmD
                      dsimp only [m] at this ⊢; omega
                    simpa [evalNilSB, evalCertTreeFn, hu1, hu2, hu3, hu4] using
                      sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq1 ecT
                        (sb_seq2_0 e4 (sb_seq2_1 e5 (sb_ret (1 : Fin 2) s5))))))
                        (by dsimp [m] at hc; exact hc)
                | some pr4 =>
                    rcases pr4 with ⟨expW, ct⟩
                    have heq4 := unpackPairProof_eq_pair' hu4
                    have hl4 : 2 * expW.length + ct.length + 1 = epct.length := by rw [heq4, pairPacket_length]
                    rw [hu4] at e5; rw [h5s expW ct hu4] at e5
                    let s5' := sbUpd (sbUpd (sbUpd s4' nilTmp []) nilExp expW) nilU1 ct
                    obtain ⟨s6, e6, h6s, _⟩ := sb_unpackPairTotal (k := 26) (pkt := nilU1) (rU := nilCert)
                      (rV := nilTree) (rScr := nilScr) (by decide) (by decide) (by decide) (by decide)
                      (by decide) (by decide) s5' (by simp [s5', s4', s3, s2', s1', sbUpd, st0])
                      (by simp [s5', s4', s3, s2', s1', sbUpd, st0])
                      (by simp [s5', s4', s3, s2', s1', sbUpd, st0])
                    rw [show s5' nilU1 = ct by simp [s5']] at e6 h6s
                    cases hu5 : unpackPairProof ct with
                    | none =>
                        rw [hu5] at e6
                        refine ⟨s6, ?_, fun w hw => by simp [evalCertTreeFn, hu1, hu2, hu3, hu4, hu5] at hw⟩
                        have hc : 20 * arg.length + 30 + (20 * sd.length + 30 + (2 * sEnc.length + 2 +
                            (20 * qepct.length + 30 + (20 * epct.length + 30 +
                              (20 * ct.length + 30 + 1))))) ≤ Ctot * m ^ Dtot := by
                          have : 140 * m ≤ Ctot * m ^ Dtot := Nat.mul_le_mul (by dsimp [Ctot]; omega) hmD
                          dsimp only [m] at this ⊢; omega
                        simpa [evalNilSB, evalCertTreeFn, hu1, hu2, hu3, hu4, hu5] using
                          sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq1 ecT
                            (sb_seq2_0 e4 (sb_seq2_0 e5 (sb_seq2_1 e6 (sb_ret (1 : Fin 2) s6)))))))
                            (by dsimp [m] at hc; exact hc)
                    | some pr5 =>
                        rcases pr5 with ⟨cert, tree⟩
                        have heq5 := unpackPairProof_eq_pair' hu5
                        have hl5 : 2 * cert.length + tree.length + 1 = ct.length := by
                          rw [heq5, pairPacket_length]
                        rw [hu5] at e6; rw [h6s cert tree hu5] at e6
                        let s6' := sbUpd (sbUpd (sbUpd s5' nilU1 []) nilCert cert) nilTree tree
                        have hs6'_eq : s6' = fun r : Fin 26 =>
                            if r = nilArg then pkt else if r = nilD then dEnc else if r = nilExp then expW
                            else if r = nilCert then cert else if r = nilTree then tree else [] := by
                          funext r
                          by_cases a1 : r = nilTree
                          · subst a1; simp [s6', show nilTree ≠ nilArg by decide, show nilTree ≠ nilD by decide,
                              show nilTree ≠ nilExp by decide, show nilTree ≠ nilCert by decide]
                          by_cases a2 : r = nilCert
                          · subst a2; simp [s6', sbUpd, show nilCert ≠ nilArg by decide,
                              show nilCert ≠ nilD by decide, show nilCert ≠ nilExp by decide]
                          by_cases a3 : r = nilU1
                          · subst a3; simp [s6', sbUpd, show nilU1 ≠ nilArg by decide, show nilU1 ≠ nilD by decide,
                              show nilU1 ≠ nilExp by decide, show nilU1 ≠ nilCert by decide,
                              show nilU1 ≠ nilTree by decide]
                          by_cases a4 : r = nilExp
                          · subst a4; simp [s6', s5', sbUpd, show nilExp ≠ nilArg by decide,
                              show nilExp ≠ nilD by decide]
                          by_cases a5 : r = nilTmp
                          · subst a5; simp [s6', s5', s4', s3, sbUpd, show nilTmp ≠ nilArg by decide,
                              show nilTmp ≠ nilD by decide, show nilTmp ≠ nilExp by decide,
                              show nilTmp ≠ nilCert by decide, show nilTmp ≠ nilTree by decide]
                          by_cases a6 : r = nilArg
                          · subst a6; simp [s6', s5', s4', sbUpd]
                          by_cases a7 : r = nilU2
                          · subst a7; simp [s6', s5', s4', s3, s2', s1', sbUpd, show nilU2 ≠ nilArg by decide,
                              show nilU2 ≠ nilD by decide, show nilU2 ≠ nilExp by decide,
                              show nilU2 ≠ nilCert by decide, show nilU2 ≠ nilTree by decide]
                          by_cases a8 : r = nilD
                          · subst a8; simp [s6', s5', s4', s3, s2', sbUpd, a6]
                          have hrest : s6' r = st0 r := by
                            simp [s6', s5', s4', s3, s2', s1', sbUpd_ne _ a1, sbUpd_ne _ a2, sbUpd_ne _ a3,
                              sbUpd_ne _ a4, sbUpd_ne _ a5, sbUpd_ne _ a6, sbUpd_ne _ a7, sbUpd_ne _ a8]
                          rw [hrest]
                          simp [st0, show r.val ≠ 12 from fun h12 => a6 (Fin.ext h12), a1, a2, a4, a6, a8]
                        obtain ⟨st', hsb, hOut⟩ := evalNil_afterUnpack_spec p₀ ct₀ kt₀ M C₀ D₀ Cev Dev
                          hBM₀ hEv_raw pkt dEnc expW cert tree s6' hs6'_eq
                        have hok_iff : ((cert == [] && tree == []) &&
                            ((expW == [true] && decide (M.eval (fun q => decide
                              (BinaryMachine.evaluate p₀ q (bmClock ct₀ kt₀ q) = some true)) pkt = some true)) ||
                             (expW == [false] && !decide (M.eval (fun q => decide
                              (BinaryMachine.evaluate p₀ q (bmClock ct₀ kt₀ q) = some true)) pkt = some true)))) =
                            (evalCertTreeFn p₀ ct₀ kt₀ M [] arg).isSome := by
                          simp only [evalCertTreeFn, hu1, hu2, hu3, hu4, hu5]
                          by_cases hCT : (cert == [] && tree == []) = true
                          · rw [hCT]; simp only [Bool.true_and, ↓reduceIte]
                            by_cases hET : expW = [true]
                            · subst hET
                              by_cases hM : M.eval (fun q => decide
                                  (BinaryMachine.evaluate p₀ q (bmClock ct₀ kt₀ q) = some true)) pkt = some true <;>
                                simp [hM]
                            · have hETf := beq_false_of_ne hET
                              by_cases hEF : expW = [false]
                              · subst hEF
                                by_cases hM : M.eval (fun q => decide
                                    (BinaryMachine.evaluate p₀ q (bmClock ct₀ kt₀ q) = some true)) pkt = some true <;>
                                  simp [hM]
                              · have hEFf := beq_false_of_ne hEF; simp [hETf, hEFf]
                          · have hCTf : (cert == [] && tree == []) = false := Bool.eq_false_iff.mpr hCT
                            rw [hCTf]; simp
                        have hres_eq : ∀ w, evalCertTreeFn p₀ ct₀ kt₀ M [] arg = some w → w = dEnc := by
                          intro w hw
                          simp only [evalCertTreeFn, hu1, hu2, hu3, hu4, hu5] at hw
                          split_ifs at hw <;> cases hw <;> rfl
                        refine ⟨st', ?_, fun w hw => by
                          have hwd := hres_eq w hw
                          subst hwd
                          have hok : ((cert == [] && tree == []) &&
                              ((expW == [true] && decide (M.eval (fun q => decide
                                (BinaryMachine.evaluate p₀ q (bmClock ct₀ kt₀ q) = some true)) pkt = some true)) ||
                               (expW == [false] && !decide (M.eval (fun q => decide
                                (BinaryMachine.evaluate p₀ q (bmClock ct₀ kt₀ q) = some true)) pkt = some true)))) =
                                  true := by
                            rw [hok_iff, hw]; rfl
                          exact hOut hok⟩
                        have hev_bd : Cev * (pkt.length + 2) ^ Dev ≤ Cev * m ^ Dtot := by
                          have hp1 : (pkt.length + 2) ^ Dev ≤ m ^ Dev :=
                            Nat.pow_le_pow_left (by dsimp [m]; omega) Dev
                          have hp2 : m ^ Dev ≤ m ^ Dtot :=
                            Nat.pow_le_pow_right hm1 (by dsimp [Dtot]; omega)
                          exact Nat.mul_le_mul_left Cev (le_trans hp1 hp2)
                        have hc : 20 * arg.length + 30 + (20 * sd.length + 30 + (2 * sEnc.length + 2 +
                            (20 * qepct.length + 30 + (20 * epct.length + 30 + (20 * ct.length + 30 +
                              (Cev * (pkt.length + 2) ^ Dev + 6 * dEnc.length + 20)))))) ≤ Ctot * m ^ Dtot := by
                          have h200 : 200 * m ≤ 200 * m ^ Dtot := Nat.mul_le_mul_left 200 hmD
                          have hC : Ctot * m ^ Dtot = Cev * m ^ Dtot + 200 * m ^ Dtot := by
                            dsimp [Ctot]; ring
                          dsimp only [m] at hev_bd h200 hC ⊢; linarith
                        rw [← hok_iff]
                        exact sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq1 ecT (sb_seq2_0 e4
                          (sb_seq2_0 e5 (sb_seq2_0 e6 hsb)))))) hc
  exact compileWordFn 11 (evalCertTreeFn p₀ ct₀ kt₀ M []) (evalNilSB p₀ ct₀ kt₀ M) Ctot Dtot 1 1 hB
    (fun arg w hw => by
      simp only [evalCertTreeFn] at hw
      cases hu1 : unpackPairProof arg with
      | none => simp [hu1] at hw
      | some pr1 =>
          rcases pr1 with ⟨sd, qepct⟩
          cases hu2 : unpackPairProof sd with
          | none => simp [hu1, hu2] at hw
          | some pr2 =>
              rcases pr2 with ⟨_, dEnc⟩
              have heq1 := unpackPairProof_eq_pair' hu1
              have heq2 := unpackPairProof_eq_pair' hu2
              simp only [hu1, hu2] at hw
              cases hu3 : unpackPairProof qepct with
              | none => simp [hu3] at hw
              | some pr3 =>
                  rcases pr3 with ⟨pkt, epct⟩
                  cases hu4 : unpackPairProof epct with
                  | none => simp [hu3, hu4] at hw
                  | some pr4 =>
                      rcases pr4 with ⟨expW, ct⟩
                      cases hu5 : unpackPairProof ct with
                      | none => simp [hu3, hu4, hu5] at hw
                      | some pr5 =>
                          rcases pr5 with ⟨cert, tree⟩
                          simp only [hu3, hu4, hu5] at hw
                          split_ifs at hw <;> cases hw <;>
                            (rw [heq1, pairPacket_length, heq2, pairPacket_length]
                             simp only [Nat.one_mul, Nat.pow_one]; omega))

end EvalCertTreeCompiler

end PNP.UniformOUHLooseEvalTrees
