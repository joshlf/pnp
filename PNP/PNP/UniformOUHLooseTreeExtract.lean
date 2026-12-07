import PNP.UniformOUHLooseEvaluators

/-!
# Uniform Clocked `extractTreeS` Witness-Tower Extractor (`§5`)

This module extends `PNP.UniformOUHLooseEvaluators` with the uniform clocked
`BinaryMachine.Program` compiler `compileExtractTreeS` for `extractTreeS tower`.
-/

namespace PNP.UniformOUHLooseTreeExtract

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

section TreeExtractCompiler

/-- Word-level query-list extractor backing `extractTreeList`. -/
def extractTreeListWord (subFn : Word → Option Word) :
    Word → Word → Word → Word → Option Word
  | dLvl, dRestEnc, curCert, curTree =>
      if hC : (unpackPairProof curCert).isSome then
        let prC := (unpackPairProof curCert).get hC
        have _hlt : prC.2.length < curCert.length := by
          have heq := unpackPairProof_eq_pair' (Option.eq_some_iff_get_eq.mpr ⟨hC, rfl⟩)
          change curCert = pairPacket prC.1 prC.2 at heq
          rw [heq, pairPacket_length]; omega
        match unpackPairProof curTree, unpackPairProof prC.1 with
        | some (qTree, tlTree), some (bWord, payC) =>
            if bWord == [true] then
              match unpackPairProof payC, unpackPairProof qTree with
              | some (_, subC), some (subT, _) =>
                  match subFn (pairPacket dRestEnc (pairPacket subC subT)) with
                  | none => none
                  | some nextRestEnc => extractTreeListWord subFn dLvl nextRestEnc prC.2 tlTree
              | _, _ => none
            else if bWord == [false] then
              match unpackPairProof qTree with
              | some (negT, posSlot) =>
                  match extractNegFn subFn (pairPacket dRestEnc (pairPacket payC negT)) with
                  | none => none
                  | some midRestEnc =>
                      if posSlot == [false] then
                        extractTreeListWord subFn dLvl midRestEnc prC.2 tlTree
                      else
                        match unpackPairProof posSlot with
                        | some (tag, posPay) =>
                            if tag == [true] then
                              match unpackPairProof posPay with
                              | some (posW, posCT) =>
                                  match unpackPairProof posCT with
                                  | some (posC, posT) =>
                                      match subFn (pairPacket midRestEnc (pairPacket posC posT)) with
                                      | none => none
                                      | some finRestEnc =>
                                          extractTreeListWord subFn (pairPacket posW dLvl)
                                            finRestEnc prC.2 tlTree
                                  | none => none
                              | none => none
                            else none
                        | none => none
              | none => none
            else none
        | _, _ => none
      else
        if curCert == [] && curTree == [] then some (pairPacket dLvl dRestEnc) else none
termination_by _ _ curCert _ => curCert.length

private lemma extractNegTrees_out_len_eq
    (m : Nat) (subExtract : List Word → Word → Word → Option (List Word))
    (hlen_pres : ∀ d c t res, subExtract d c t = some res → res.length = d.length) :
    ∀ (payC negT : Word) (dRest res : List Word),
      dRest.length = m → extractNegTrees subExtract payC negT dRest = some res → res.length = m := by
  intro payC
  suffices h : ∀ n payC negT dRest res, payC.length ≤ n → dRest.length = m →
      extractNegTrees subExtract payC negT dRest = some res → res.length = m from
    fun negT dRest res hd hrun => h payC.length payC negT dRest res le_rfl hd hrun
  intro n
  induction n with
  | zero =>
      intro payC negT dRest res hlen hd hrun
      have hnil : payC = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      rw [extractNegTrees] at hrun
      have hnone : (unpackPairProof []).isSome = false := by simp [unpackPairProof, SATCertificate.parseUnary]
      simp only [hnone, Bool.false_eq_true, ↓reduceDIte] at hrun
      split_ifs at hrun; cases hrun; exact hd
  | succ n ih =>
      intro payC negT dRest res hlen hd hrun
      rw [extractNegTrees] at hrun
      by_cases hP : (unpackPairProof payC).isSome
      · simp only [hP, ↓reduceDIte] at hrun
        obtain ⟨⟨hdP, tlP⟩, hP_some⟩ := Option.isSome_iff_exists.mp hP
        have hP_get : (unpackPairProof payC).get hP = (hdP, tlP) :=
          (Option.eq_some_iff_get_eq.mp hP_some).2
        have hP_eq := unpackPairProof_eq_pair' hP_some
        rw [hP_get] at hrun; dsimp only at hrun
        have htl : tlP.length ≤ n := by rw [hP_eq, pairPacket_length] at hlen; omega
        cases hN : unpackPairProof negT with
        | none => simp [hN] at hrun
        | some prN =>
            rcases prN with ⟨nt, negT'⟩
            simp only [hN] at hrun
            cases hs : subExtract dRest hdP nt with
            | none => simp [hs] at hrun
            | some nextRest =>
                simp only [hs] at hrun
                exact ih tlP negT' nextRest res htl ((hlen_pres _ _ _ _ hs).trans hd) hrun
      · simp only [hP, Bool.false_eq_true, ↓reduceDIte] at hrun
        split_ifs at hrun; cases hrun; exact hd

/-- Correspondence between `extractTreeListWord` and `extractTreeList`. -/
theorem extractTreeListWord_eq
    (m : Nat)
    (subFn : Word → Option Word)
    (subExtract : List Word → Word → Word → Option (List Word))
    (hspec : ∀ d c t, d.length = m → subFn (pairPacket (encTowerS d) (pairPacket c t)) =
      (subExtract d c t).map encTowerS)
    (hlen_pres : ∀ d c t res, subExtract d c t = some res → res.length = d.length) :
    ∀ (curCert curTree dLvl : Word) (dRest : List Word), dRest.length = m →
      extractTreeListWord subFn dLvl (encTowerS dRest) curCert curTree =
        (extractTreeList subExtract dLvl dRest curCert curTree).map encTowerS := by
  intro curCert
  suffices h : ∀ n curCert curTree dLvl dRest, curCert.length ≤ n → dRest.length = m →
      extractTreeListWord subFn dLvl (encTowerS dRest) curCert curTree =
        (extractTreeList subExtract dLvl dRest curCert curTree).map encTowerS from
    fun curTree dLvl dRest hd => h curCert.length curCert curTree dLvl dRest le_rfl hd
  intro n
  induction n with
  | zero =>
      intro curCert curTree dLvl dRest hlen _
      have hnil : curCert = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      rw [extractTreeListWord, extractTreeList]
      have hnone : (unpackPairProof []).isSome = false := by simp [unpackPairProof, SATCertificate.parseUnary]
      simp only [hnone, Bool.false_eq_true, ↓reduceDIte]
      split_ifs <;> rfl
  | succ n ih =>
      intro curCert curTree dLvl dRest hlen hd
      rw [extractTreeListWord, extractTreeList]
      by_cases hC : (unpackPairProof curCert).isSome
      · simp only [hC, ↓reduceDIte]
        obtain ⟨⟨hdC, tlC⟩, hC_some⟩ := Option.isSome_iff_exists.mp hC
        have hC_get : (unpackPairProof curCert).get hC = (hdC, tlC) :=
          (Option.eq_some_iff_get_eq.mp hC_some).2
        have hC_eq := unpackPairProof_eq_pair' hC_some
        rw [hC_get]; dsimp only
        have htl : tlC.length ≤ n := by rw [hC_eq, pairPacket_length] at hlen; omega
        cases hT : unpackPairProof curTree with
        | none => simp
        | some prT =>
            rcases prT with ⟨qTree, tlTree⟩
            cases hQC : unpackPairProof hdC with
            | none => simp
            | some prQC =>
                rcases prQC with ⟨bWord, payC⟩
                simp only
                split_ifs with hbT hbF
                · cases hP : unpackPairProof payC with
                  | none => simp
                  | some prP =>
                      cases hQT : unpackPairProof qTree with
                      | none => simp
                      | some prQT =>
                          simp only
                          rw [hspec _ _ _ hd]
                          cases hsub : subExtract dRest prP.2 prQT.1 with
                          | none => simp
                          | some nextRest =>
                              simp only [Option.map_some]
                              exact ih tlC tlTree dLvl nextRest htl ((hlen_pres _ _ _ _ hsub).trans hd)
                · cases hQT : unpackPairProof qTree with
                  | none => simp
                  | some prQT =>
                      rcases prQT with ⟨negT, posSlot⟩
                      simp only
                      have hneg : extractNegFn subFn (pairPacket (encTowerS dRest) (pairPacket payC negT)) =
                          (extractNegTrees subExtract payC negT dRest).map encTowerS := by
                        simp [extractNegFn, pairPacket, unpackPairProof_pairProof,
                          extractNegWordLoop_eq m subFn subExtract hspec hlen_pres payC negT dRest hd]
                      rw [hneg]
                      cases hne : extractNegTrees subExtract payC negT dRest with
                      | none => simp
                      | some midRest =>
                          simp only [Option.map_some]
                          have hmid_len : midRest.length = m :=
                            extractNegTrees_out_len_eq m subExtract hlen_pres payC negT dRest midRest hd hne
                          split_ifs with hps
                          · exact ih tlC tlTree dLvl midRest htl hmid_len
                          · cases hPS : unpackPairProof posSlot with
                            | none => simp
                            | some prPS =>
                                simp only
                                split_ifs with htag
                                · cases hPP : unpackPairProof prPS.2 with
                                  | none => simp
                                  | some prPP =>
                                      simp only
                                      cases hPCT : unpackPairProof prPP.2 with
                                      | none => simp
                                      | some prPCT =>
                                          simp only
                                          rw [hspec _ _ _ hmid_len]
                                          cases hfin : subExtract midRest prPCT.1 prPCT.2 with
                                          | none => simp
                                          | some finRest =>
                                              simp only [Option.map_some]
                                              exact ih tlC tlTree (pairPacket prPP.1 dLvl) finRest htl
                                                ((hlen_pres _ _ _ _ hfin).trans hmid_len)
                                · rfl
                · rfl
      · simp only [hC, Bool.false_eq_true, ↓reduceDIte]
        split_ifs <;> rfl

/-- Output-length bound for `extractTreeListWord` under `SubResBounded subFn`. -/
theorem extractTreeListWord_len_le
    {subFn : Word → Option Word} (hBd : SubResBounded subFn) :
    ∀ (curCert curTree dLvl dRestEnc w : Word),
      extractTreeListWord subFn dLvl dRestEnc curCert curTree = some w →
      w.length ≤ (pairPacket dLvl dRestEnc).length + curTree.length := by
  intro curCert
  suffices h : ∀ n curCert curTree dLvl dRestEnc w, curCert.length ≤ n →
      extractTreeListWord subFn dLvl dRestEnc curCert curTree = some w →
      w.length ≤ (pairPacket dLvl dRestEnc).length + curTree.length from
    fun curTree dLvl dRestEnc w hw => h curCert.length curCert curTree dLvl dRestEnc w le_rfl hw
  intro n
  induction n with
  | zero =>
      intro curCert curTree dLvl dRestEnc w hlen hw
      have hnil : curCert = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      rw [extractTreeListWord] at hw
      have hnone : (unpackPairProof []).isSome = false := by simp [unpackPairProof, SATCertificate.parseUnary]
      simp only [hnone, Bool.false_eq_true, ↓reduceDIte] at hw
      split_ifs at hw; cases hw; omega
  | succ n ih =>
      intro curCert curTree dLvl dRestEnc w hlen hw
      rw [extractTreeListWord] at hw
      by_cases hC : (unpackPairProof curCert).isSome
      · simp only [hC, ↓reduceDIte] at hw
        obtain ⟨⟨hdC, tlC⟩, hC_some⟩ := Option.isSome_iff_exists.mp hC
        have hC_get : (unpackPairProof curCert).get hC = (hdC, tlC) :=
          (Option.eq_some_iff_get_eq.mp hC_some).2
        have hC_eq := unpackPairProof_eq_pair' hC_some
        rw [hC_get] at hw; dsimp only at hw
        have htl : tlC.length ≤ n := by rw [hC_eq, pairPacket_length] at hlen; omega
        cases hT : unpackPairProof curTree with
        | none => simp [hT] at hw
        | some prT =>
            rcases prT with ⟨qTree, tlTree⟩
            have hT_eq := unpackPairProof_eq_pair' hT
            cases hQC : unpackPairProof hdC with
            | none => simp [hT, hQC] at hw
            | some prQC =>
                rcases prQC with ⟨bWord, payC⟩
                simp only [hT, hQC] at hw
                by_cases hbT : bWord = [true]
                · simp only [hbT, beq_self_eq_true, ↓reduceIte] at hw
                  cases hP : unpackPairProof payC with
                  | none => simp [hP] at hw
                  | some prP =>
                      cases hQT : unpackPairProof qTree with
                      | none => simp [hP, hQT] at hw
                      | some prQT =>
                          rcases prQT with ⟨subT, _⟩
                          have hQT_eq := unpackPairProof_eq_pair' hQT
                          simp only [hP, hQT] at hw
                          cases hsr : subFn (pairPacket dRestEnc (pairPacket prP.2 subT)) with
                          | none => simp [hsr] at hw
                          | some nextRest =>
                              simp only [hsr] at hw
                              have hb1 := hBd dRestEnc prP.2 subT nextRest hsr
                              have hb2 := ih tlC tlTree dLvl nextRest w htl hw
                              rw [pairPacket_length] at hb2 ⊢
                              rw [hT_eq, pairPacket_length, hQT_eq, pairPacket_length]
                              omega
                · have hbT' : (bWord == [true]) = false := beq_false_of_ne hbT
                  simp only [hbT', Bool.false_eq_true, ↓reduceIte] at hw
                  by_cases hbF : bWord = [false]
                  · simp only [hbF, beq_self_eq_true, ↓reduceIte] at hw
                    cases hQT : unpackPairProof qTree with
                    | none => simp [hQT] at hw
                    | some prQT =>
                        rcases prQT with ⟨negT, posSlot⟩
                        have hQT_eq := unpackPairProof_eq_pair' hQT
                        simp only [hQT] at hw
                        cases hneg : extractNegFn subFn (pairPacket dRestEnc (pairPacket payC negT)) with
                        | none => simp [hneg] at hw
                        | some midRest =>
                            simp only [hneg] at hw
                            have hbn : midRest.length ≤ dRestEnc.length + negT.length := by
                              simp only [extractNegFn, pairPacket, unpackPairProof_pairProof] at hneg
                              exact extractNegWordLoop_len_le hBd payC negT dRestEnc midRest hneg
                            by_cases hps : posSlot = [false]
                            · simp only [hps, beq_self_eq_true, ↓reduceIte] at hw
                              have hb2 := ih tlC tlTree dLvl midRest w htl hw
                              rw [pairPacket_length] at hb2 ⊢
                              rw [hT_eq, pairPacket_length, hQT_eq, pairPacket_length]
                              omega
                            · have hps' : (posSlot == [false]) = false := beq_false_of_ne hps
                              simp only [hps', Bool.false_eq_true, ↓reduceIte] at hw
                              cases hPS : unpackPairProof posSlot with
                              | none => simp [hPS] at hw
                              | some prPS =>
                                  have hPS_eq := unpackPairProof_eq_pair' hPS
                                  simp only [hPS] at hw
                                  split_ifs at hw with htag
                                  cases hPP : unpackPairProof prPS.2 with
                                  | none => simp [hPP] at hw
                                  | some prPP =>
                                      rcases prPP with ⟨posW, posCT⟩
                                      have hPP_eq := unpackPairProof_eq_pair' hPP
                                      simp only [hPP] at hw
                                      cases hPCT : unpackPairProof posCT with
                                      | none => simp [hPCT] at hw
                                      | some prPCT =>
                                          rcases prPCT with ⟨posC, posT⟩
                                          have hPCT_eq := unpackPairProof_eq_pair' hPCT
                                          simp only [hPCT] at hw
                                          cases hfin : subFn (pairPacket midRest (pairPacket posC posT)) with
                                          | none => simp [hfin] at hw
                                          | some finRest =>
                                              simp only [hfin] at hw
                                              have hbf := hBd midRest posC posT finRest hfin
                                              have hb2 := ih tlC tlTree (pairPacket posW dLvl) finRest
                                                w htl hw
                                              rw [pairPacket_length, pairPacket_length] at hb2
                                              rw [pairPacket_length]
                                              rw [hT_eq, pairPacket_length, hQT_eq, pairPacket_length,
                                                hPS_eq, pairPacket_length, hPP_eq, pairPacket_length,
                                                hPCT_eq, pairPacket_length]
                                              omega
                  · have hbF' : (bWord == [false]) = false := beq_false_of_ne hbF
                    simp [hbF'] at hw
      · simp only [hC, Bool.false_eq_true, ↓reduceDIte] at hw
        split_ifs at hw; cases hw; omega

/-- Word-level recursive extractor computing `(extractTreeS tower dS curCert curTree).map encTowerS`. -/
def extractTreeSFn : List OUPTowerLevel → Word → Option Word
  | [], arg =>
      match unpackPairProof arg with
      | some (dSEnc, _) => if dSEnc == [] then some [] else none
      | none => none
  | _ :: rest, arg =>
      match unpackPairProof arg with
      | some (dSEnc, ct) =>
          match unpackPairProof ct with
          | some (curCert, curTree) =>
              match unpackPairProof dSEnc with
              | some (dLvl, dRestEnc) =>
                  extractTreeListWord (extractTreeSFn rest) dLvl dRestEnc curCert curTree
              | none => none
          | none => none
      | none => none

/-- Exact equivalence between `extractTreeSFn` and `extractTreeS` encoded via `encTowerS`. -/
theorem extractTreeSFn_eq :
    ∀ (tower : List OUPTowerLevel) (dS : List Word) (curCert curTree : Word),
      dS.length = tower.length →
      extractTreeSFn tower (pairPacket (encTowerS dS) (pairPacket curCert curTree)) =
        (extractTreeS tower dS curCert curTree).map encTowerS
  | [], dS, curCert, curTree, hlen => by
      have hnil : dS = [] := List.eq_nil_of_length_eq_zero hlen
      subst hnil
      simp [extractTreeSFn, extractTreeS, encTowerS, pairPacket, unpackPairProof_pairProof]
  | _ :: rest, dS, curCert, curTree, hlen => by
      cases dS with
      | nil => simp at hlen
      | cons dLvl dRest =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simp only [extractTreeSFn, extractTreeS, encTowerS, pairPacket, unpackPairProof_pairProof]
          exact extractTreeListWord_eq rest.length (extractTreeSFn rest) (extractTreeS rest)
            (fun d c t hd => extractTreeSFn_eq rest d c t hd)
            (fun d c t res hs => (extractTreeS_out_length_le rest d c t res hs).1)
            curCert curTree dLvl dRest hlen

/-- `extractTreeSFn tower` satisfies `SubResBounded` for every `tower`. -/
theorem extractTreeSFn_subResBounded :
    ∀ tower : List OUPTowerLevel, SubResBounded (extractTreeSFn tower)
  | [], d, c, t, w, hw => by
      simp only [extractTreeSFn, pairPacket, unpackPairProof_pairProof] at hw
      split_ifs at hw; cases hw; simp
  | _ :: rest, d, c, t, w, hw => by
      simp only [extractTreeSFn, pairPacket, unpackPairProof_pairProof] at hw
      cases hd : unpackPairProof d with
      | none => simp [hd] at hw
      | some prD =>
          rcases prD with ⟨dLvl, dRest⟩
          have hd_eq := unpackPairProof_eq_pair' hd
          simp only [hd] at hw
          have hb := extractTreeListWord_len_le (extractTreeSFn_subResBounded rest)
            c t dLvl dRest w hw
          rwa [← hd_eq] at hb

private lemma compileExtractTreeS_nil :
    ∃ p c kB, IsWordOracleProg (extractTreeSFn []) p c kB 1 1 := by
  let B : StackBlock 16 2 :=
    sbSeq2 (sbUnpackPairTotal 16 ⟨12, by omega⟩ ⟨14, by omega⟩ ⟨15, by omega⟩ ⟨13, by omega⟩)
      (sbSeq2 (sbIsNil 16 ⟨14, by omega⟩)
        (sbSeq1 (sbClear 16 ⟨15, by omega⟩) (sbSeq1 (sbClear 16 ⟨14, by omega⟩) (sbRet 0)))
        (sbRet 1))
      (sbRet 1)
  have hB : ∀ arg : Word, ∃ st',
      SB B (fun i : Fin 16 => if i.val = 12 then arg else [])
        (if (extractTreeSFn [] arg).isSome then 0 else 1) st'
        (25 * (arg.length + 2) ^ 1) ∧
      (∀ w, extractTreeSFn [] arg = some w → st' ⟨13, by omega⟩ = w) := by
    intro arg
    let st0 : SBState 16 := fun i => if i.val = 12 then arg else []
    obtain ⟨s1, e1, h1s, _⟩ := sb_unpackPairTotal (k := 16)
      (pkt := ⟨12, by omega⟩) (rU := ⟨14, by omega⟩) (rV := ⟨15, by omega⟩) (rScr := ⟨13, by omega⟩)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) st0 rfl rfl rfl
    rw [show st0 ⟨12, by omega⟩ = arg from rfl] at e1 h1s
    cases hu : unpackPairProof arg with
    | none =>
        rw [hu] at e1
        refine ⟨s1, ?_, fun w hw => by simp [extractTreeSFn, hu] at hw⟩
        simpa [B, extractTreeSFn, hu] using
          sb_weaken (sb_seq2_1 e1 (sb_ret (1 : Fin 2) s1)) (by omega)
    | some pr =>
        rcases pr with ⟨dS, ct⟩
        have heq := unpackPairProof_eq_pair' hu
        have hlen : dS.length + ct.length ≤ arg.length := by rw [heq, pairPacket_length]; omega
        rw [hu] at e1
        rw [h1s dS ct hu] at e1
        let s1' := sbUpd (sbUpd (sbUpd st0 ⟨12, by omega⟩ []) ⟨14, by omega⟩ dS) ⟨15, by omega⟩ ct
        have ei := sb_isNil (⟨14, by omega⟩ : Fin 16) s1'
        rw [show s1' ⟨14, by omega⟩ = dS by simp [s1', sbUpd]] at ei
        by_cases hnil : dS = []
        · subst hnil
          have ec1 := sb_clear (⟨15, by omega⟩ : Fin 16) s1'
          rw [show s1' ⟨15, by omega⟩ = ct by simp [s1']] at ec1
          let s2 := sbUpd s1' ⟨15, by omega⟩ []
          have ec2 := sb_clear (⟨14, by omega⟩ : Fin 16) s2
          rw [show s2 ⟨14, by omega⟩ = [] by simp [s2, s1', sbUpd]] at ec2
          let s3 := sbUpd s2 ⟨14, by omega⟩ []
          refine ⟨s3, ?_, fun w hw => by
            simp only [extractTreeSFn, hu, beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hw
            subst hw; simp [s3, s2, s1', sbUpd, st0]⟩
          simpa [B, extractTreeSFn, hu] using
            sb_weaken (sb_seq2_0 e1 (sb_seq2_0 ei (sb_seq1 ec1 (sb_seq1 ec2 (sb_ret (0 : Fin 2) s3)))))
              (by omega)
        · have hne : (dS == []) = false := by simp [hnil]
          rw [hne] at ei
          refine ⟨s1', ?_, fun w hw => by simp [extractTreeSFn, hu, hne] at hw⟩
          simpa [B, extractTreeSFn, hu, hne] using
            sb_weaken (sb_seq2_0 e1 (sb_seq2_1 ei (sb_ret (1 : Fin 2) s1'))) (by omega)
  exact compileWordFn 1 (extractTreeSFn []) B 25 1 1 1 hB
    (fun arg w hw => by
      cases hu : unpackPairProof arg with
      | none => simp [extractTreeSFn, hu] at hw
      | some pr =>
          simp only [extractTreeSFn, hu] at hw
          split_ifs at hw; cases hw; simp)

private abbrev etArg    : Fin 37 := ⟨12, by omega⟩
private abbrev etOut    : Fin 37 := ⟨13, by omega⟩
private abbrev etD      : Fin 37 := ⟨14, by omega⟩
private abbrev etCT     : Fin 37 := ⟨15, by omega⟩
private abbrev etDLvl   : Fin 37 := ⟨16, by omega⟩
private abbrev etDRest  : Fin 37 := ⟨17, by omega⟩
private abbrev etCert   : Fin 37 := ⟨18, by omega⟩
private abbrev etTree   : Fin 37 := ⟨19, by omega⟩
private abbrev etHdC    : Fin 37 := ⟨20, by omega⟩
private abbrev etTlC    : Fin 37 := ⟨21, by omega⟩
private abbrev etQTree  : Fin 37 := ⟨22, by omega⟩
private abbrev etTlTree : Fin 37 := ⟨23, by omega⟩
private abbrev etBWord  : Fin 37 := ⟨24, by omega⟩
private abbrev etPayC   : Fin 37 := ⟨25, by omega⟩
private abbrev etSub0   : Fin 37 := ⟨26, by omega⟩
private abbrev etSub1   : Fin 37 := ⟨27, by omega⟩
private abbrev etSubT   : Fin 37 := ⟨28, by omega⟩
private abbrev etExtra  : Fin 37 := ⟨29, by omega⟩
private abbrev etSubArg : Fin 37 := ⟨30, by omega⟩
private abbrev etNext   : Fin 37 := ⟨31, by omega⟩
private abbrev etIdx    : Fin 37 := ⟨32, by omega⟩
private abbrev etTmp    : Fin 37 := ⟨33, by omega⟩
private abbrev etCall   : Fin 37 := ⟨34, by omega⟩
private abbrev etScr    : Fin 37 := ⟨35, by omega⟩
private abbrev etFail   : Fin 37 := ⟨36, by omega⟩

private def EtInv (sa : SBState 37) (dLvl dRest curC curT : Word) : Prop :=
  (∀ r : Fin 37, r.val < 12 → sa r = []) ∧
  sa etDLvl = dLvl ∧ sa etDRest = dRest ∧ sa etCert = curC ∧ sa etTree = curT ∧
  (∀ r : Fin 37, 12 ≤ r.val → r ≠ etDLvl → r ≠ etDRest → r ≠ etCert → r ≠ etTree → sa r = [])

private lemma et_clean {sa : SBState 37} {dLvl dRest curC curT : Word}
    (h : EtInv sa dLvl dRest curC curT) {r : Fin 37}
    (h0 : r ≠ etDLvl) (h1 : r ≠ etDRest) (h2 : r ≠ etCert) (h3 : r ≠ etTree) : sa r = [] := by
  by_cases hlt : r.val < 12
  · exact h.1 r hlt
  · exact h.2.2.2.2.2 r (by omega) h0 h1 h2 h3

private lemma etInv_of_fn {dLvl dRest curC curT : Word} {sa : SBState 37}
    (h : sa = fun r => if r = etDLvl then dLvl else if r = etDRest then dRest
      else if r = etCert then curC else if r = etTree then curT else []) :
    EtInv sa dLvl dRest curC curT := by
  subst h
  refine ⟨fun r hr => by simp [etDLvl, etDRest, etCert, etTree, Fin.ext_iff,
    show r.val ≠ 16 by omega, show r.val ≠ 17 by omega, show r.val ≠ 18 by omega,
    show r.val ≠ 19 by omega], by simp, by simp [etDRest, etDLvl],
    by simp [etCert, etDLvl, etDRest], by simp [etTree, etDLvl, etDRest, etCert],
    fun r _ h0 h1 h2 h3 => by simp [h0, h1, h2, h3]⟩

private def etSetFail : StackBlock 37 2 := sbSeq1 (.push etFail true) (sbRet (0 : Fin 2))

private def etBranchTrueSB (pSub : BinaryMachine.Program) (cSub kSub : Nat) : StackBlock 37 2 :=
  let callSub := sbCallWordFn 25 pSub cSub kSub etSubArg etNext etIdx etTmp etCall etScr
  sbSeq2 (sbUnpackPairTotal 37 etPayC etSub0 etSub1 etScr)
    (sbSeq2 (sbUnpackPairTotal 37 etQTree etSubT etExtra etScr)
      (sbSeq1 (sbClear 37 etSub0)
        (sbSeq1 (sbClear 37 etExtra)
          (sbSeq1 (sbPackPair 37 etSub1 etSubT etTmp etScr)
            (sbSeq1 (sbClear 37 etSub1)
              (sbSeq1 (sbClear 37 etSubT)
                (sbSeq1 (sbPackPair 37 etDRest etTmp etSubArg etScr)
                  (sbSeq1 (sbClear 37 etTmp)
                    (sbSeq1 (sbClear 37 etDRest)
                      (sbSeq2 callSub
                        (sbSeq1 (sbClear 37 etSubArg)
                          (sbSeq1 (sbMoveWord 37 etNext etDRest etScr)
                            (sbSeq1 (sbMoveWord 37 etTlC etCert etScr)
                              (sbSeq1 (sbMoveWord 37 etTlTree etTree etScr) (sbRet (1 : Fin 2))))))
                        etSetFail)))))))))
      etSetFail)
    etSetFail

private def etBranchFalseSB (pSub : BinaryMachine.Program) (cSub kSub : Nat)
    (pNeg : BinaryMachine.Program) (cNeg kNeg : Nat) : StackBlock 37 2 :=
  let callSub := sbCallWordFn 25 pSub cSub kSub etSubArg etNext etIdx etTmp etCall etScr
  let callNeg := sbCallWordFn 25 pNeg cNeg kNeg etSubArg etNext etIdx etTmp etCall etScr
  let posBranch : StackBlock 37 2 :=
    sbSeq2 (sbUnpackPairTotal 37 etSub1 etSub0 etTmp etScr)
      (sbSeq2 (sbEqSingleton 37 etSub0 true)
        (sbSeq1 (sbClear 37 etSub0)
          (sbSeq2 (sbUnpackPairTotal 37 etTmp etSub0 etSub1 etScr)
            (sbSeq2 (sbUnpackPairTotal 37 etSub1 etSubT etExtra etScr)
              (sbSeq1 (sbPackPair 37 etSubT etExtra etSub1 etScr)
                (sbSeq1 (sbClear 37 etSubT)
                  (sbSeq1 (sbClear 37 etExtra)
                    (sbSeq1 (sbPackPair 37 etDRest etSub1 etSubArg etScr)
                      (sbSeq1 (sbClear 37 etDRest)
                        (sbSeq1 (sbClear 37 etSub1)
                          (sbSeq2 callSub
                            (sbSeq1 (sbClear 37 etSubArg)
                              (sbSeq1 (sbMoveWord 37 etNext etDRest etScr)
                                (sbSeq1 (sbPackPair 37 etSub0 etDLvl etTmp etScr)
                                  (sbSeq1 (sbClear 37 etSub0)
                                    (sbSeq1 (sbClear 37 etDLvl)
                                      (sbSeq1 (sbMoveWord 37 etTmp etDLvl etScr)
                                        (sbSeq1 (sbMoveWord 37 etTlC etCert etScr)
                                          (sbSeq1 (sbMoveWord 37 etTlTree etTree etScr)
                                            (sbRet (1 : Fin 2))))))))))
                            etSetFail)))))))
              etSetFail)
            etSetFail))
        etSetFail)
      etSetFail
  sbSeq2 (sbUnpackPairTotal 37 etQTree etSub0 etSub1 etScr)
    (sbSeq1 (sbPackPair 37 etPayC etSub0 etTmp etScr)
      (sbSeq1 (sbClear 37 etPayC)
        (sbSeq1 (sbClear 37 etSub0)
          (sbSeq1 (sbPackPair 37 etDRest etTmp etSubArg etScr)
            (sbSeq1 (sbClear 37 etTmp)
              (sbSeq1 (sbClear 37 etDRest)
                (sbSeq2 callNeg
                  (sbSeq1 (sbClear 37 etSubArg)
                    (sbSeq1 (sbMoveWord 37 etNext etDRest etScr)
                      (sbSeq2 (sbEqSingleton 37 etSub1 false)
                        (sbSeq1 (sbClear 37 etSub1)
                          (sbSeq1 (sbMoveWord 37 etTlC etCert etScr)
                            (sbSeq1 (sbMoveWord 37 etTlTree etTree etScr) (sbRet (1 : Fin 2)))))
                        posBranch)))
                  etSetFail)))))))
    etSetFail

private def extractTreeListStepSB (pSub : BinaryMachine.Program) (cSub kSub : Nat)
    (pNeg : BinaryMachine.Program) (cNeg kNeg : Nat) : StackBlock 37 2 :=
  sbSeq2 (sbIsNil 37 etCert)
    (sbSeq2 (sbIsNil 37 etTree) (sbRet (0 : Fin 2)) etSetFail)
    (sbSeq2 (sbUnpackPairTotal 37 etCert etHdC etTlC etScr)
      (sbSeq2 (sbUnpackPairTotal 37 etTree etQTree etTlTree etScr)
        (sbSeq2 (sbUnpackPairTotal 37 etHdC etBWord etPayC etScr)
          (sbSeq2 (sbEqSingleton 37 etBWord true)
            (sbSeq1 (sbClear 37 etBWord) (etBranchTrueSB pSub cSub kSub))
            (sbSeq2 (sbEqSingleton 37 etBWord false)
              (sbSeq1 (sbClear 37 etBWord) (etBranchFalseSB pSub cSub kSub pNeg cNeg kNeg))
              etSetFail))
          etSetFail)
        etSetFail)
      etSetFail)

private def extractTreeRootSB (pSub : BinaryMachine.Program) (cSub kSub : Nat)
    (pNeg : BinaryMachine.Program) (cNeg kNeg : Nat) : StackBlock 37 2 :=
  sbSeq2 (sbUnpackPairTotal 37 etArg etD etCT etScr)
    (sbSeq2 (sbUnpackPairTotal 37 etCT etCert etTree etScr)
      (sbSeq2 (sbUnpackPairTotal 37 etD etDLvl etDRest etScr)
        (sbSeq1 (.loop (extractTreeListStepSB pSub cSub kSub pNeg cNeg kNeg))
          (sbIfPop etFail
            (sbSeq1 (sbPackPair 37 etDLvl etDRest etOut etScr) (sbRet (0 : Fin 2)))
            (sbRet (1 : Fin 2))
            (sbRet (1 : Fin 2))))
        (sbRet (1 : Fin 2)))
      (sbRet (1 : Fin 2)))
    (sbRet (1 : Fin 2))

private def etStepK (C₁ D₁ C₂ D₂ argL : Nat) : Nat :=
  C₁ * 4 ^ D₁ * (argL + 2) ^ D₁ + C₂ * 4 ^ D₂ * (argL + 2) ^ D₂ + 750 * (argL + 2)

private lemma etStep_ge_750 (C₁ D₁ C₂ D₂ argL : Nat) :
    750 * (argL + 2) ≤ etStepK C₁ D₁ C₂ D₂ argL := by
  dsimp [etStepK]; omega

private def etPreState (dLvl dRest tlC tlTree qTree payC : Word) : SBState 37 := fun r =>
  if r = etDLvl then dLvl
  else if r = etDRest then dRest
  else if r = etTlC then tlC
  else if r = etTlTree then tlTree
  else if r = etQTree then qTree
  else if r = etPayC then payC
  else []

private lemma etPreState_eval (dLvl dRest tlC tlTree qTree payC : Word) :
    etPreState dLvl dRest tlC tlTree qTree payC etDLvl = dLvl ∧
    etPreState dLvl dRest tlC tlTree qTree payC etDRest = dRest ∧
    etPreState dLvl dRest tlC tlTree qTree payC etTlC = tlC ∧
    etPreState dLvl dRest tlC tlTree qTree payC etTlTree = tlTree ∧
    etPreState dLvl dRest tlC tlTree qTree payC etQTree = qTree ∧
    etPreState dLvl dRest tlC tlTree qTree payC etPayC = payC := by
  simp [etPreState, etDLvl, etDRest, etTlC, etTlTree, etQTree, etPayC]

private lemma etBranchTrue_spec
    (subFn : Word → Option Word) (pSub : BinaryMachine.Program) (cSub kSub C₁ D₁ : Nat)
    (hBd : SubResBounded subFn)
    (hCallSub : ∀ st : SBState 37, (∀ r : Fin 37, r.val < 12 → st r = []) →
      st etNext = [] → st etIdx = [] → st etTmp = [] → st etCall = [] → st etScr = [] →
      match subFn (st etSubArg) with
      | none => SB (sbCallWordFn 25 pSub cSub kSub etSubArg etNext etIdx etTmp etCall etScr) st 1 st
          (C₁ * ((st etSubArg).length + 2) ^ D₁)
      | some w => SB (sbCallWordFn 25 pSub cSub kSub etSubArg etNext etIdx etTmp etCall etScr) st 0
          (sbUpd st etNext w) (C₁ * ((st etSubArg).length + 2) ^ D₁))
    (argL : Nat) (dLvl dRest tlC tlTree qTree payC : Word)
    (hle_pay : payC.length ≤ argL) (_hle_qt : qTree.length ≤ argL)
    (hle_dt : (pairPacket dLvl dRest).length + (2 * qTree.length + tlTree.length + 1) ≤ argL)
    (hle_tlC : tlC.length ≤ argL) :
    ∃ (q : Fin 2) (sf : SBState 37) (bd : Nat),
      (match unpackPairProof payC, unpackPairProof qTree with
       | some (_, subC), some (subT, _) =>
           match subFn (pairPacket dRest (pairPacket subC subT)) with
           | none => q = 0 ∧ sf etFail = [true] ∧ bd ≤ C₁ * 4 ^ D₁ * (argL + 2) ^ D₁ + 200 * (argL + 2)
           | some nextRest =>
               q = 1 ∧ EtInv sf dLvl nextRest tlC tlTree ∧
                 (pairPacket dLvl nextRest).length + tlTree.length ≤
                   (pairPacket dLvl dRest).length + (2 * qTree.length + tlTree.length + 1) ∧
                 bd ≤ C₁ * 4 ^ D₁ * (argL + 2) ^ D₁ + 200 * (argL + 2)
       | _, _ => q = 0 ∧ sf etFail = [true] ∧ bd ≤ 200 * (argL + 2)) ∧
      SB (etBranchTrueSB pSub cSub kSub) (etPreState dLvl dRest tlC tlTree qTree payC) q sf bd := by
  let s0 := etPreState dLvl dRest tlC tlTree qTree payC
  have hs0 : ∀ r : Fin 37, r ≠ etDLvl → r ≠ etDRest → r ≠ etTlC → r ≠ etTlTree →
      r ≠ etQTree → r ≠ etPayC → s0 r = [] := fun r h0 h1 h2 h3 h4 h5 => by
    simp [s0, etPreState, h0, h1, h2, h3, h4, h5]
  obtain ⟨s1, e1, h1s, h1n⟩ := sb_unpackPairTotal (k := 37) (pkt := etPayC) (rU := etSub0)
    (rV := etSub1) (rScr := etScr) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) s0
    (hs0 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hs0 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hs0 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [show s0 etPayC = payC by simp [s0, etPreState]] at e1 h1s h1n
  cases huP : unpackPairProof payC with
  | none =>
      rw [huP] at e1
      rw [h1n huP] at e1
      let s1' := sbUpd s0 etPayC []
      have ep := sb_push etFail true s1'
      rw [show s1' etFail = [] by simp [s1', s0, etPreState, etFail, etPayC,
        etDLvl, etDRest, etTlC, etTlTree, etQTree]] at ep
      refine ⟨0, sbUpd s1' etFail [true], _, ?_,
        sb_seq2_1 e1 (sb_seq1 ep (sb_ret (0 : Fin 2) _))⟩
      cases unpackPairProof qTree with
      | none => rw [sbUpd_self]; exact ⟨rfl, rfl, by omega⟩
      | some _ => rw [sbUpd_self]; exact ⟨rfl, rfl, by omega⟩
  | some prP =>
      rcases prP with ⟨dummyC, subC⟩
      have heqP := unpackPairProof_eq_pair' huP
      have hlenP : dummyC.length + subC.length ≤ payC.length := by rw [heqP, pairPacket_length]; omega
      rw [huP] at e1
      rw [h1s dummyC subC huP] at e1
      let s1' := sbUpd (sbUpd (sbUpd s0 etPayC []) etSub0 dummyC) etSub1 subC
      obtain ⟨s2, e2, h2s, h2n⟩ := sb_unpackPairTotal (k := 37) (pkt := etQTree) (rU := etSubT)
        (rV := etExtra) (rScr := etScr) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) s1'
        (by simp [s1', s0, etPreState, sbUpd, etSubT, etPayC, etSub0, etSub1,
          etDLvl, etDRest, etTlC, etTlTree, etQTree])
        (by simp [s1', s0, etPreState, sbUpd, etExtra, etPayC, etSub0, etSub1,
          etDLvl, etDRest, etTlC, etTlTree, etQTree])
        (by simp [s1', s0, etPreState, sbUpd, etScr, etPayC, etSub0, etSub1,
          etDLvl, etDRest, etTlC, etTlTree, etQTree])
      rw [show s1' etQTree = qTree by simp [s1', s0, etPreState, sbUpd,
        etQTree, etPayC, etSub0, etSub1, etDLvl, etDRest, etTlC, etTlTree]] at e2 h2s h2n
      cases huQ : unpackPairProof qTree with
      | none =>
          rw [huQ] at e2
          rw [h2n huQ] at e2
          let s2' := sbUpd s1' etQTree []
          have ep := sb_push etFail true s2'
          rw [show s2' etFail = [] by simp [s2', s1', s0, etPreState, sbUpd,
            etFail, etQTree, etPayC, etSub0, etSub1, etDLvl, etDRest, etTlC, etTlTree]] at ep
          refine ⟨0, sbUpd s2' etFail [true], _, ?_,
            sb_seq2_0 e1 (sb_seq2_1 e2 (sb_seq1 ep (sb_ret (0 : Fin 2) _)))⟩
          dsimp only; rw [sbUpd_self]; exact ⟨rfl, rfl, by omega⟩
      | some prQ =>
          rcases prQ with ⟨subT, padT⟩
          have heqQ := unpackPairProof_eq_pair' huQ
          have hlenQ : subT.length + padT.length ≤ qTree.length := by rw [heqQ, pairPacket_length]; omega
          rw [huQ] at e2
          rw [h2s subT padT huQ] at e2
          let s2' := sbUpd (sbUpd (sbUpd s1' etQTree []) etSubT subT) etExtra padT
          have ec1 := sb_clear etSub0 s2'
          rw [show s2' etSub0 = dummyC by simp [s2', s1', sbUpd]] at ec1
          let s3 := sbUpd s2' etSub0 []
          have ec2 := sb_clear etExtra s3
          rw [show s3 etExtra = padT by simp [s3, s2', sbUpd]] at ec2
          let s4 := sbUpd s3 etExtra []
          have ep1 := sb_packPair (k := 37) (u := etSub1) (r_v := etSubT) (out := etTmp) (scr := etScr)
            (by decide) (by decide) (by decide) (by decide) (by decide) s4
            (by simp [s4, s3, s2', s1', s0, etPreState, sbUpd, etScr, etExtra, etSub0, etSubT,
              etQTree, etSub1, etPayC, etDLvl, etDRest, etTlC, etTlTree])
          rw [show s4 etSub1 = subC by simp [s4, s3, s2', s1', sbUpd],
            show s4 etSubT = subT by simp [s4, s3, s2', sbUpd],
            show s4 etTmp = [] by simp [s4, s3, s2', s1', s0, etPreState, sbUpd, etTmp, etExtra,
              etSub0, etSubT, etQTree, etSub1, etPayC, etDLvl, etDRest, etTlC, etTlTree],
            List.append_nil] at ep1
          let s5 := sbUpd s4 etTmp (pairProof subC subT)
          have ec3 := sb_clear etSub1 s5
          rw [show s5 etSub1 = subC by simp [s5, s4, s3, s2', s1', sbUpd]] at ec3
          let s6 := sbUpd s5 etSub1 []
          have ec4 := sb_clear etSubT s6
          rw [show s6 etSubT = subT by simp [s6, s5, s4, s3, s2', sbUpd]] at ec4
          let s7 := sbUpd s6 etSubT []
          have ep2 := sb_packPair (k := 37) (u := etDRest) (r_v := etTmp) (out := etSubArg) (scr := etScr)
            (by decide) (by decide) (by decide) (by decide) (by decide) s7
            (by simp [s7, s6, s5, s4, s3, s2', s1', s0, etPreState, sbUpd, etScr, etSubT, etSub1,
              etTmp, etExtra, etSub0, etQTree, etPayC, etDLvl, etDRest, etTlC, etTlTree])
          rw [show s7 etDRest = dRest by simp [s7, s6, s5, s4, s3, s2', s1', s0, etPreState, sbUpd,
              etDRest, etSubT, etSub1, etTmp, etExtra, etSub0, etQTree, etPayC, etDLvl],
            show s7 etTmp = pairProof subC subT by simp [s7, s6, s5, sbUpd],
            show s7 etSubArg = [] by simp [s7, s6, s5, s4, s3, s2', s1', s0, etPreState, sbUpd,
              etSubArg, etSubT, etSub1, etTmp, etExtra, etSub0, etQTree, etPayC, etDLvl, etDRest,
              etTlC, etTlTree],
            List.append_nil] at ep2
          let s8 := sbUpd s7 etSubArg (pairProof dRest (pairProof subC subT))
          have ec5 := sb_clear etTmp s8
          rw [show s8 etTmp = pairProof subC subT by simp [s8, s7, s6, s5, sbUpd]] at ec5
          let s9 := sbUpd s8 etTmp []
          have ec6 := sb_clear etDRest s9
          rw [show s9 etDRest = dRest by simp [s9, s8, s7, s6, s5, s4, s3, s2', s1', s0, etPreState,
            sbUpd, etDRest, etTmp, etSubArg, etSubT, etSub1, etExtra, etSub0, etQTree, etPayC,
            etDLvl]] at ec6
          let s10 := sbUpd s9 etDRest []
          have hs10_eq : s10 = fun r : Fin 37 =>
              if r = etSubArg then pairPacket dRest (pairPacket subC subT)
              else if r = etDLvl then dLvl
              else if r = etTlC then tlC
              else if r = etTlTree then tlTree
              else [] := by
            funext r
            by_cases r1 : r = etDRest; · subst r1; simp [s10, etDRest, etSubArg, etDLvl, etTlC, etTlTree]
            by_cases r2 : r = etTmp
            · subst r2
              simp [s10, s9, sbUpd, etDRest, etTmp, etSubArg, etDLvl, etTlC, etTlTree]
            by_cases r3 : r = etSubArg
            · subst r3; simp [s10, s9, s8, sbUpd, etDRest, etTmp, etSubArg, pairPacket]
            by_cases r4 : r = etSubT
            · subst r4
              simp [s10, s9, s8, s7, sbUpd, etDRest, etTmp, etSubArg, etSubT, etDLvl, etTlC, etTlTree]
            by_cases r5 : r = etSub1
            · subst r5
              simp [s10, s9, s8, s7, s6, sbUpd, etDRest, etTmp, etSubArg, etSubT, etSub1, etDLvl, etTlC, etTlTree]
            by_cases r6 : r = etExtra
            · subst r6
              simp [s10, s9, s8, s7, s6, s5, s4, sbUpd, etDRest, etTmp, etSubArg, etSubT, etSub1, etExtra, etDLvl,
                etTlC, etTlTree]
            by_cases r7 : r = etSub0
            · subst r7
              simp [s10, s9, s8, s7, s6, s5, s4, s3, sbUpd, etDRest, etTmp, etSubArg, etSubT, etSub1, etExtra, etSub0,
                etDLvl, etTlC, etTlTree]
            by_cases r8 : r = etQTree
            · subst r8
              simp [s10, s9, s8, s7, s6, s5, s4, s3, s2', sbUpd, etDRest, etTmp, etSubArg, etSubT, etSub1, etExtra,
                etSub0, etQTree, etDLvl, etTlC, etTlTree]
            by_cases r9 : r = etPayC
            · subst r9
              simp [s10, s9, s8, s7, s6, s5, s4, s3, s2', s1', sbUpd, etDRest, etTmp, etSubArg, etSubT, etSub1, etExtra,
                etSub0, etQTree, etPayC, etDLvl, etTlC, etTlTree]
            have hrest : s10 r = s0 r := by
              simp [s10, s9, s8, s7, s6, s5, s4, s3, s2', s1', sbUpd_ne _ r1, sbUpd_ne _ r2,
                sbUpd_ne _ r3, sbUpd_ne _ r4, sbUpd_ne _ r5, sbUpd_ne _ r6, sbUpd_ne _ r7,
                sbUpd_ne _ r8, sbUpd_ne _ r9]
            rw [hrest]; simp only [r1, r3, r8, r9, ↓reduceIte, s0, etPreState]
          have ecall := hCallSub s10
            (fun r hr => by rw [hs10_eq]; simp [etSubArg, etDLvl, etTlC, etTlTree, Fin.ext_iff,
              show r.val ≠ 30 by omega, show r.val ≠ 16 by omega, show r.val ≠ 21 by omega, show r.val ≠ 23 by omega])
            (by rw [hs10_eq]; simp [etNext, etSubArg, etDLvl, etTlC, etTlTree])
            (by rw [hs10_eq]; simp [etIdx, etSubArg, etDLvl, etTlC, etTlTree])
            (by rw [hs10_eq]; simp [etTmp, etSubArg, etDLvl, etTlC, etTlTree])
            (by rw [hs10_eq]; simp [etCall, etSubArg, etDLvl, etTlC, etTlTree])
            (by rw [hs10_eq]; simp [etScr, etSubArg, etDLvl, etTlC, etTlTree])
          have hs10_arg : s10 etSubArg = pairPacket dRest (pairPacket subC subT) := by rw [hs10_eq]; simp
          rw [hs10_arg] at ecall
          have harg_bd : (pairPacket dRest (pairPacket subC subT)).length + 2 ≤ 4 * (argL + 2) := by
            rw [pairPacket_length, pairPacket_length]
            have : dRest.length ≤ (pairPacket dLvl dRest).length := by rw [pairPacket_length]; omega
            omega
          have hcall_bd : C₁ * ((pairPacket dRest (pairPacket subC subT)).length + 2) ^ D₁ ≤
              C₁ * 4 ^ D₁ * (argL + 2) ^ D₁ := by
            have h1 := Nat.mul_le_mul_left C₁ (Nat.pow_le_pow_left harg_bd D₁)
            rw [Nat.mul_pow] at h1; simpa [Nat.mul_assoc] using h1
          have hpp1 : (pairProof subC subT).length = 2 * subC.length + subT.length + 1 :=
            pairProof_length _ _
          have hpp2 : (pairPacket dRest (pairPacket subC subT)).length =
              2 * dRest.length + (2 * subC.length + subT.length + 1) + 1 := by
            rw [pairPacket_length, pairPacket_length]
          cases hsr : subFn (pairPacket dRest (pairPacket subC subT)) with
          | none =>
              rw [hsr] at ecall
              have ep := sb_push etFail true s10
              rw [show s10 etFail = [] by rw [hs10_eq]; simp [etFail, etSubArg, etDLvl, etTlC, etTlTree]] at ep
              have hd_le : dRest.length ≤ argL := by rw [pairPacket_length] at hle_dt; omega
              refine ⟨0, sbUpd s10 etFail [true], _, ?_,
                sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq1 ec1 (sb_seq1 ec2 (sb_seq1 ep1
                  (sb_seq1 ec3 (sb_seq1 ec4 (sb_seq1 ep2 (sb_seq1 ec5 (sb_seq1 ec6
                    (sb_seq2_1 ecall (sb_seq1 ep (sb_ret (0 : Fin 2) _))))))))))))⟩
              dsimp only; rw [hsr, sbUpd_self]; exact ⟨rfl, rfl, by omega⟩
          | some nextRest =>
              rw [hsr] at ecall
              let s11 := sbUpd s10 etNext nextRest
              have ec7 := sb_clear etSubArg s11
              rw [show s11 etSubArg = pairPacket dRest (pairPacket subC subT) by
                simp [s11, hs10_arg]] at ec7
              let s12 := sbUpd s11 etSubArg []
              have em1 := sb_moveWord (k := 37) (src := etNext) (dst := etDRest) (scr := etScr)
                (by decide) (by decide) (by decide) s12
                (by simp [s12, s11, sbUpd, hs10_eq]) (by simp [s12, s11, sbUpd, hs10_eq])
              rw [show s12 etNext = nextRest by simp [s12, s11, sbUpd]] at em1
              let s13 := sbUpd (sbUpd s12 etNext []) etDRest nextRest
              have em2 := sb_moveWord (k := 37) (src := etTlC) (dst := etCert) (scr := etScr)
                (by decide) (by decide) (by decide) s13
                (by simp [s13, s12, s11, sbUpd, hs10_eq]) (by simp [s13, s12, s11, sbUpd, hs10_eq])
              rw [show s13 etTlC = tlC by simp [s13, s12, s11, sbUpd, hs10_eq]] at em2
              let s14 := sbUpd (sbUpd s13 etTlC []) etCert tlC
              have em3 := sb_moveWord (k := 37) (src := etTlTree) (dst := etTree) (scr := etScr)
                (by decide) (by decide) (by decide) s14
                (by simp [s14, s13, s12, s11, sbUpd, hs10_eq])
                (by simp [s14, s13, s12, s11, sbUpd, hs10_eq])
              rw [show s14 etTlTree = tlTree by simp [s14, s13, s12, s11, sbUpd, hs10_eq]] at em3
              let s15 := sbUpd (sbUpd s14 etTlTree []) etTree tlTree
              have hs15_eq : s15 = fun r : Fin 37 =>
                  if r = etDLvl then dLvl else if r = etDRest then nextRest
                  else if r = etCert then tlC else if r = etTree then tlTree else [] := by
                funext r
                by_cases r1 : r = etTree; · subst r1; simp [s15, etTree, etDLvl, etDRest, etCert]
                by_cases r2 : r = etTlTree
                · subst r2
                  simp [s15, s14, sbUpd, etTree, etTlTree, etDLvl, etDRest, etCert]
                by_cases r3 : r = etCert; · subst r3; simp [s15, s14, sbUpd, etTree, etTlTree, etCert, etDLvl, etDRest]
                by_cases r4 : r = etTlC
                · subst r4
                  simp [s15, s14, s13, sbUpd, etTree, etTlTree, etCert, etTlC, etDLvl, etDRest]
                by_cases r5 : r = etDRest
                · subst r5
                  simp [s15, s14, s13, sbUpd, etTree, etTlTree, etCert, etTlC, etDRest, etDLvl]
                by_cases r6 : r = etNext
                · subst r6
                  simp [s15, s14, s13, s12, sbUpd, etTree, etTlTree, etCert, etTlC, etDRest, etNext, etDLvl]
                by_cases r7 : r = etSubArg
                · subst r7
                  simp [s15, s14, s13, s12, sbUpd, etTree, etTlTree, etCert, etTlC, etDRest, etNext, etSubArg, etDLvl]
                have hrest : s15 r = s10 r := by
                  simp [s15, s14, s13, s12, s11, sbUpd_ne _ r1, sbUpd_ne _ r2, sbUpd_ne _ r3,
                    sbUpd_ne _ r4, sbUpd_ne _ r5, sbUpd_ne _ r6, sbUpd_ne _ r7]
                rw [hrest, hs10_eq]; simp [r1, r2, r3, r4, r5, r7]
              have hnr_bd := hBd dRest subC subT nextRest hsr
              have hdt_new : (pairPacket dLvl nextRest).length + tlTree.length ≤
                  (pairPacket dLvl dRest).length + (2 * qTree.length + tlTree.length + 1) := by
                rw [pairPacket_length, pairPacket_length]; omega
              have hd_le : dRest.length ≤ argL := by rw [pairPacket_length] at hle_dt; omega
              refine ⟨1, s15, _, ?_,
                sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq1 ec1 (sb_seq1 ec2 (sb_seq1 ep1
                  (sb_seq1 ec3 (sb_seq1 ec4 (sb_seq1 ep2 (sb_seq1 ec5 (sb_seq1 ec6
                    (sb_seq2_0 ecall (sb_seq1 ec7 (sb_seq1 em1 (sb_seq1 em2 (sb_seq1 em3
                      (sb_ret (1 : Fin 2) s15)))))))))))))))⟩
              dsimp only; rw [hsr]; exact ⟨rfl, etInv_of_fn hs15_eq, hdt_new, by omega⟩

private def etPosPreState (dLvl midRest tlC tlTree posSlot : Word) : SBState 37 := fun r =>
  if r = etDLvl then dLvl
  else if r = etDRest then midRest
  else if r = etTlC then tlC
  else if r = etTlTree then tlTree
  else if r = etSub1 then posSlot
  else []

private lemma etPosBranch_cost
    (bdMax argL psL ppL pctL pcL ptL mrL frL pwL dlL tlcL tltL ntL callBd : Nat)
    (hcall : callBd ≤ bdMax)
    (hPS : 2 * 1 + ppL + 1 = psL)
    (hPP : 2 * pwL + pctL + 1 = ppL)
    (hCT : 2 * pcL + ptL + 1 = pctL)
    (hdt : (2 * dlL + mrL + 1) + (2 * (2 * ntL + psL + 1) + tltL + 1) ≤ argL + 2 * ntL)
    (hfr : frL ≤ mrL + ptL)
    (htlc : tlcL ≤ argL) :
    20 * psL + 30 + (5 + (2 * 1 + 2 + (20 * ppL + 30 + (20 * pctL + 30 +
      (14 * pcL + 7 * ptL + 20 + (2 * pcL + 2 + (2 * ptL + 2 +
        (14 * mrL + 7 * (2 * pcL + ptL + 1) + 20 + (2 * mrL + 2 +
          (2 * (2 * pcL + ptL + 1) + 2 + (callBd + (2 * (2 * mrL + (2 * pcL + ptL + 1) + 1) + 2 +
            (6 * frL + 4 + (14 * pwL + 7 * dlL + 20 + (2 * pwL + 2 + (2 * dlL + 2 +
              (6 * (2 * pwL + dlL + 1) + 4 + (6 * tlcL + 4 + (6 * tltL + 4 + 1))))))))))))))))))) ≤
    bdMax + 350 * (argL + 2) := by
  have hps : 2 * dlL + mrL + 2 * psL + tltL + 4 ≤ argL := by
    clear hPS hPP hCT hfr htlc hcall; omega
  have h1 : ppL ≤ psL := by omega
  have h2 : pctL ≤ ppL := by omega
  have h3 : 2 * pcL + ptL ≤ pctL := by omega
  have h4 : 2 * pwL ≤ ppL := by omega
  have hflat :
      20 * psL + 30 + (5 + (2 * 1 + 2 + (20 * ppL + 30 + (20 * pctL + 30 +
        (14 * pcL + 7 * ptL + 20 + (2 * pcL + 2 + (2 * ptL + 2 +
          (14 * mrL + 7 * (2 * pcL + ptL + 1) + 20 + (2 * mrL + 2 +
            (2 * (2 * pcL + ptL + 1) + 2 + (callBd + (2 * (2 * mrL + (2 * pcL + ptL + 1) + 1) + 2 +
              (6 * frL + 4 + (14 * pwL + 7 * dlL + 20 + (2 * pwL + 2 + (2 * dlL + 2 +
                (6 * (2 * pwL + dlL + 1) + 4 + (6 * tlcL + 4 + (6 * tltL + 4 + 1))))))))))))))))))) =
      callBd + (20 * psL + 20 * ppL + 20 * pctL + 38 * pcL + 20 * ptL + 28 * pwL +
        20 * mrL + 15 * dlL + 6 * frL + 6 * tlcL + 6 * tltL + 209) := by ring
  rw [hflat]
  have hpc : 38 * pcL + 20 * ptL ≤ 20 * pctL := by omega
  have hpw : 28 * pwL ≤ 14 * ppL := by omega
  have hfr2 : 6 * frL ≤ 6 * mrL + 6 * ptL := by omega
  have ha : 20 * psL + 20 * ppL + 20 * pctL + 38 * pcL + 20 * ptL + 28 * pwL + 6 * frL ≤
      120 * psL + 6 * mrL := by omega
  clear hPS hPP hCT hdt hfr h1 h2 h3 h4 hflat hpc hpw hfr2
  omega

private lemma etPosBranch_spec
    (subFn : Word → Option Word) (pSub : BinaryMachine.Program) (cSub kSub C₁ D₁ : Nat)
    (hBd : SubResBounded subFn)
    (hCallSub : ∀ st : SBState 37, (∀ r : Fin 37, r.val < 12 → st r = []) →
      st etNext = [] → st etIdx = [] → st etTmp = [] → st etCall = [] → st etScr = [] →
      match subFn (st etSubArg) with
      | none => SB (sbCallWordFn 25 pSub cSub kSub etSubArg etNext etIdx etTmp etCall etScr) st 1 st
          (C₁ * ((st etSubArg).length + 2) ^ D₁)
      | some w => SB (sbCallWordFn 25 pSub cSub kSub etSubArg etNext etIdx etTmp etCall etScr) st 0
          (sbUpd st etNext w) (C₁ * ((st etSubArg).length + 2) ^ D₁))
    (argL : Nat) (dLvl midRest tlC tlTree posSlot negT : Word)
    (hle_ps : posSlot.length ≤ argL) (hle_mr : midRest.length ≤ argL)
    (hle_dt : (pairPacket dLvl midRest).length + (2 * (2 * negT.length + posSlot.length + 1) + tlTree.length + 1) ≤
      argL + 2 * negT.length)
    (hle_tlC : tlC.length ≤ argL) :
    let callSub := sbCallWordFn 25 pSub cSub kSub etSubArg etNext etIdx etTmp etCall etScr
    let posBranch : StackBlock 37 2 :=
      sbSeq2 (sbUnpackPairTotal 37 etSub1 etSub0 etTmp etScr)
        (sbSeq2 (sbEqSingleton 37 etSub0 true)
          (sbSeq1 (sbClear 37 etSub0)
            (sbSeq2 (sbUnpackPairTotal 37 etTmp etSub0 etSub1 etScr)
              (sbSeq2 (sbUnpackPairTotal 37 etSub1 etSubT etExtra etScr)
                (sbSeq1 (sbPackPair 37 etSubT etExtra etSub1 etScr)
                  (sbSeq1 (sbClear 37 etSubT)
                    (sbSeq1 (sbClear 37 etExtra)
                      (sbSeq1 (sbPackPair 37 etDRest etSub1 etSubArg etScr)
                        (sbSeq1 (sbClear 37 etDRest)
                          (sbSeq1 (sbClear 37 etSub1)
                            (sbSeq2 callSub
                              (sbSeq1 (sbClear 37 etSubArg)
                                (sbSeq1 (sbMoveWord 37 etNext etDRest etScr)
                                  (sbSeq1 (sbPackPair 37 etSub0 etDLvl etTmp etScr)
                                    (sbSeq1 (sbClear 37 etSub0)
                                      (sbSeq1 (sbClear 37 etDLvl)
                                        (sbSeq1 (sbMoveWord 37 etTmp etDLvl etScr)
                                          (sbSeq1 (sbMoveWord 37 etTlC etCert etScr)
                                            (sbSeq1 (sbMoveWord 37 etTlTree etTree etScr)
                                              (sbRet (1 : Fin 2))))))))))
                              etSetFail)))))))
                etSetFail)
              etSetFail))
          etSetFail)
        etSetFail
    ∃ (q : Fin 2) (sf : SBState 37) (bd : Nat),
      (match unpackPairProof posSlot with
       | some (tag, posPay) =>
           if tag == [true] then
             match unpackPairProof posPay with
             | some (posW, posCT) =>
                 match unpackPairProof posCT with
                 | some (posC, posT) =>
                     match subFn (pairPacket midRest (pairPacket posC posT)) with
                     | none => q = 0 ∧ sf etFail = [true] ∧ bd ≤ C₁ * 4 ^ D₁ * (argL + 2) ^ D₁ + 350 * (argL + 2)
                     | some finRest =>
                         q = 1 ∧ EtInv sf (pairPacket posW dLvl) finRest tlC tlTree ∧
                           (pairPacket (pairPacket posW dLvl) finRest).length + tlTree.length ≤
                             (pairPacket dLvl midRest).length + (2 * posSlot.length + tlTree.length + 1) ∧
                           bd ≤ C₁ * 4 ^ D₁ * (argL + 2) ^ D₁ + 350 * (argL + 2)
                 | none => q = 0 ∧ sf etFail = [true] ∧ bd ≤ 350 * (argL + 2)
             | none => q = 0 ∧ sf etFail = [true] ∧ bd ≤ 350 * (argL + 2)
           else q = 0 ∧ sf etFail = [true] ∧ bd ≤ 350 * (argL + 2)
       | none => q = 0 ∧ sf etFail = [true] ∧ bd ≤ 350 * (argL + 2)) ∧
      SB posBranch (etPosPreState dLvl midRest tlC tlTree posSlot) q sf bd := by
  intro callSub posBranch
  let s0 := etPosPreState dLvl midRest tlC tlTree posSlot
  obtain ⟨s1, e1, h1s, h1n⟩ := sb_unpackPairTotal (k := 37) (pkt := etSub1) (rU := etSub0)
    (rV := etTmp) (rScr := etScr) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) s0
    (by simp [s0, etPosPreState, etSub0, etDLvl, etDRest, etTlC, etTlTree, etSub1])
    (by simp [s0, etPosPreState, etTmp, etDLvl, etDRest, etTlC, etTlTree, etSub1])
    (by simp [s0, etPosPreState, etScr, etDLvl, etDRest, etTlC, etTlTree, etSub1])
  rw [show s0 etSub1 = posSlot by simp [s0, etPosPreState, etSub1, etDLvl, etDRest, etTlC, etTlTree]] at e1 h1s h1n
  cases huPS : unpackPairProof posSlot with
  | none =>
      rw [huPS] at e1; rw [h1n huPS] at e1
      let s1' := sbUpd s0 etSub1 []
      have ep := sb_push etFail true s1'
      rw [show s1' etFail = [] by simp [s1', s0, etPosPreState, etFail, etSub1, etDLvl, etDRest, etTlC, etTlTree]] at ep
      refine ⟨0, sbUpd s1' etFail [true], _, ?_,
        sb_seq2_1 e1 (sb_seq1 ep (sb_ret (0 : Fin 2) _))⟩
      dsimp only; rw [sbUpd_self]; refine ⟨rfl, rfl, ?_⟩
      clear h1s h1n e1 ep s1' s0; omega
  | some prPS =>
      rcases prPS with ⟨tag, posPay⟩
      have heqPS := unpackPairProof_eq_pair' huPS
      have hlenPS : 2 * tag.length + posPay.length + 1 = posSlot.length := by rw [heqPS, pairPacket_length]
      rw [huPS] at e1; rw [h1s tag posPay huPS] at e1
      let s1' := sbUpd (sbUpd (sbUpd s0 etSub1 []) etSub0 tag) etTmp posPay
      have eq1 := sb_eqSingleton etSub0 true s1'
      rw [show s1' etSub0 = tag by simp [s1', sbUpd]] at eq1
      by_cases htag : tag = [true]
      · subst htag
        simp only [beq_self_eq_true, ↓reduceIte] at eq1 ⊢
        have ec0 := sb_clear etSub0 s1'
        rw [show s1' etSub0 = [true] by simp [s1', sbUpd]] at ec0
        let s2 := sbUpd s1' etSub0 []
        obtain ⟨s3, e3, h3s, h3n⟩ := sb_unpackPairTotal (k := 37) (pkt := etTmp) (rU := etSub0)
          (rV := etSub1) (rScr := etScr) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) s2
          (by simp [s2])
          (by simp [s2, s1', sbUpd])
          (by simp [s2, s1', s0, etPosPreState, sbUpd, etScr, etSub0, etTmp, etSub1, etDLvl, etDRest, etTlC, etTlTree])
        rw [show s2 etTmp = posPay by simp [s2, s1', sbUpd]] at e3 h3s h3n
        cases huPP : unpackPairProof posPay with
        | none =>
            rw [huPP] at e3; rw [h3n huPP] at e3
            let s3' := sbUpd s2 etTmp []
            have ep := sb_push etFail true s3'
            rw [show s3' etFail = [] by simp [s3', s2, s1', s0, etPosPreState, sbUpd, etFail,
              etTmp, etSub0, etSub1, etDLvl, etDRest, etTlC, etTlTree]] at ep
            refine ⟨0, sbUpd s3' etFail [true], _, ?_,
              sb_seq2_0 e1 (sb_seq2_0 eq1 (sb_seq1 ec0 (sb_seq2_1 e3 (sb_seq1 ep (sb_ret (0 : Fin 2) _)))))⟩
            dsimp only; rw [sbUpd_self]; refine ⟨rfl, rfl, ?_⟩
            clear h1s h1n h3s h3n e1 eq1 ec0 e3 ep s3' s2 s1' s0 posBranch callSub; omega
        | some prPP =>
            rcases prPP with ⟨posW, posCT⟩
            have heqPP := unpackPairProof_eq_pair' huPP
            have hlenPP : 2 * posW.length + posCT.length + 1 = posPay.length := by rw [heqPP, pairPacket_length]
            rw [huPP] at e3; rw [h3s posW posCT huPP] at e3
            let s3' := sbUpd (sbUpd (sbUpd s2 etTmp []) etSub0 posW) etSub1 posCT
            obtain ⟨s4, e4, h4s, h4n⟩ := sb_unpackPairTotal (k := 37) (pkt := etSub1) (rU := etSubT)
              (rV := etExtra) (rScr := etScr) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) s3'
              (by simp [s3', s2, s1', s0, etPosPreState, sbUpd, etSubT, etSub1, etSub0, etTmp,
                etDLvl, etDRest, etTlC, etTlTree])
              (by simp [s3', s2, s1', s0, etPosPreState, sbUpd, etExtra, etSub1, etSub0, etTmp,
                etDLvl, etDRest, etTlC, etTlTree])
              (by simp [s3', s2, s1', s0, etPosPreState, sbUpd, etScr, etSub1, etSub0, etTmp,
                etDLvl, etDRest, etTlC, etTlTree])
            rw [show s3' etSub1 = posCT by simp [s3']] at e4 h4s h4n
            cases huCT : unpackPairProof posCT with
            | none =>
                rw [huCT] at e4; rw [h4n huCT] at e4
                let s4' := sbUpd s3' etSub1 []
                have ep := sb_push etFail true s4'
                rw [show s4' etFail = [] by simp [s4', s3', s2, s1', s0, etPosPreState, sbUpd, etFail,
                  etSub1, etSub0, etTmp, etDLvl, etDRest, etTlC, etTlTree]] at ep
                refine ⟨0, sbUpd s4' etFail [true], _, ?_,
                  sb_seq2_0 e1 (sb_seq2_0 eq1 (sb_seq1 ec0 (sb_seq2_0 e3 (sb_seq2_1 e4
                    (sb_seq1 ep (sb_ret (0 : Fin 2) _))))))⟩
                dsimp only; rw [huCT]; dsimp only; rw [sbUpd_self]
                refine ⟨rfl, rfl, ?_⟩
                clear h1s h1n h3s h3n h4s h4n e1 eq1 ec0 e3 e4 ep s4' s3' s2 s1' s0 posBranch callSub; omega
            | some prCT =>
                rcases prCT with ⟨posC, posT⟩
                have heqCT := unpackPairProof_eq_pair' huCT
                have hlenCT : 2 * posC.length + posT.length + 1 = posCT.length := by
                  rw [heqCT, pairPacket_length]
                rw [huCT] at e4; rw [h4s posC posT huCT] at e4
                let s4' := sbUpd (sbUpd (sbUpd s3' etSub1 []) etSubT posC) etExtra posT
                have ep1 := sb_packPair (k := 37) (u := etSubT) (r_v := etExtra) (out := etSub1)
                  (scr := etScr) (by decide) (by decide) (by decide) (by decide) (by decide) s4'
                  (by simp [s4', s3', s2, s1', s0, etPosPreState, sbUpd, etScr, etExtra, etSubT,
                    etSub1, etSub0, etTmp, etDLvl, etDRest, etTlC, etTlTree])
                rw [show s4' etSubT = posC by simp [s4', s3', sbUpd],
                  show s4' etExtra = posT by simp [s4'],
                  show s4' etSub1 = [] by simp [s4', s3', sbUpd], List.append_nil] at ep1
                let s5 := sbUpd s4' etSub1 (pairProof posC posT)
                have ec1 := sb_clear etSubT s5
                rw [show s5 etSubT = posC by simp [s5, s4', s3', sbUpd]] at ec1
                let s6 := sbUpd s5 etSubT []
                have ec2 := sb_clear etExtra s6
                rw [show s6 etExtra = posT by simp [s6, s5, s4', sbUpd]] at ec2
                let s7 := sbUpd s6 etExtra []
                have ep2 := sb_packPair (k := 37) (u := etDRest) (r_v := etSub1) (out := etSubArg)
                  (scr := etScr) (by decide) (by decide) (by decide) (by decide) (by decide) s7
                  (by simp [s7, s6, s5, s4', s3', s2, s1', s0, etPosPreState, sbUpd, etScr, etExtra,
                    etSubT, etSub1, etSub0, etTmp, etDLvl, etDRest, etTlC, etTlTree])
                rw [show s7 etDRest = midRest by simp [s7, s6, s5, s4', s3', s2, s1', s0, etPosPreState,
                    sbUpd, etDRest, etExtra, etSubT, etSub1, etSub0, etTmp, etDLvl],
                  show s7 etSub1 = pairProof posC posT by simp [s7, s6, s5, sbUpd],
                  show s7 etSubArg = [] by simp [s7, s6, s5, s4', s3', s2, s1', s0, etPosPreState, sbUpd,
                    etSubArg, etExtra, etSubT, etSub1, etSub0, etTmp, etDLvl, etDRest, etTlC, etTlTree],
                  List.append_nil] at ep2
                let s8 := sbUpd s7 etSubArg (pairProof midRest (pairProof posC posT))
                have ec3 := sb_clear etDRest s8
                rw [show s8 etDRest = midRest by simp [s8, s7, s6, s5, s4', s3', s2, s1', s0, etPosPreState,
                    sbUpd, etDRest, etSubArg, etExtra, etSubT, etSub1, etSub0, etTmp, etDLvl]] at ec3
                let s9 := sbUpd s8 etDRest []
                have ec4 := sb_clear etSub1 s9
                rw [show s9 etSub1 = pairProof posC posT by simp [s9, s8, s7, s6, s5, sbUpd]] at ec4
                let s10 := sbUpd s9 etSub1 []
                have hs10_eq : s10 = fun r : Fin 37 =>
                    if r = etSubArg then pairPacket midRest (pairPacket posC posT)
                    else if r = etSub0 then posW
                    else if r = etDLvl then dLvl
                    else if r = etTlC then tlC
                    else if r = etTlTree then tlTree
                    else [] := by
                  funext r
                  by_cases r1 : r = etSub1; · subst r1; simp [s10, etSub1, etSubArg, etSub0, etDLvl, etTlC, etTlTree]
                  by_cases r2 : r = etDRest
                  · subst r2
                    simp [s10, s9, sbUpd, etSub1, etDRest, etSubArg, etSub0, etDLvl, etTlC, etTlTree]
                  by_cases r3 : r = etSubArg
                  · subst r3
                    simp [s10, s9, s8, sbUpd, etSub1, etDRest, etSubArg, pairPacket]
                  by_cases r4 : r = etExtra
                  · subst r4
                    simp [s10, s9, s8, s7, sbUpd, etSub1, etDRest, etSubArg, etExtra, etSub0, etDLvl, etTlC, etTlTree]
                  by_cases r5 : r = etSubT
                  · subst r5
                    simp [s10, s9, s8, s7, s6, sbUpd, etSub1, etDRest, etSubArg, etExtra, etSubT, etSub0, etDLvl, etTlC,
                      etTlTree]
                  by_cases r6 : r = etSub0
                  · subst r6
                    simp [s10, s9, s8, s7, s6, s5, s4', s3', sbUpd, etSub1, etDRest, etSubArg, etExtra, etSubT, etSub0]
                  by_cases r7 : r = etTmp
                  · subst r7
                    simp [s10, s9, s8, s7, s6, s5, s4', s3', sbUpd, etSub1, etDRest, etSubArg, etExtra, etSubT, etSub0,
                      etTmp, etDLvl, etTlC, etTlTree]
                  have hrest : s10 r = s0 r := by
                    simp [s10, s9, s8, s7, s6, s5, s4', s3', s2, s1', sbUpd_ne _ r1, sbUpd_ne _ r2,
                      sbUpd_ne _ r3, sbUpd_ne _ r4, sbUpd_ne _ r5, sbUpd_ne _ r6, sbUpd_ne _ r7]
                  rw [hrest]; simp only [r1, r2, r3, r6, ↓reduceIte, s0, etPosPreState]
                have ecall := hCallSub s10
                  (fun r hr => by rw [hs10_eq]; simp [etSubArg, etSub0, etDLvl, etTlC, etTlTree,
                    Fin.ext_iff, show r.val ≠ 30 by omega, show r.val ≠ 26 by omega,
                    show r.val ≠ 16 by omega, show r.val ≠ 21 by omega, show r.val ≠ 23 by omega])
                  (by rw [hs10_eq]; simp [etNext, etSubArg, etSub0, etDLvl, etTlC, etTlTree])
                  (by rw [hs10_eq]; simp [etIdx, etSubArg, etSub0, etDLvl, etTlC, etTlTree])
                  (by rw [hs10_eq]; simp [etTmp, etSubArg, etSub0, etDLvl, etTlC, etTlTree])
                  (by rw [hs10_eq]; simp [etCall, etSubArg, etSub0, etDLvl, etTlC, etTlTree])
                  (by rw [hs10_eq]; simp [etScr, etSubArg, etSub0, etDLvl, etTlC, etTlTree])
                have hs10_arg : s10 etSubArg = pairPacket midRest (pairPacket posC posT) := by
                  rw [hs10_eq]; simp
                rw [hs10_arg] at ecall
                have harg_bd : (pairPacket midRest (pairPacket posC posT)).length + 2 ≤ 4 * (argL + 2) := by
                  rw [pairPacket_length, pairPacket_length]; omega
                have hcall_bd : C₁ * ((pairPacket midRest (pairPacket posC posT)).length + 2) ^ D₁ ≤
                    C₁ * 4 ^ D₁ * (argL + 2) ^ D₁ := by
                  have h1 := Nat.mul_le_mul_left C₁ (Nat.pow_le_pow_left harg_bd D₁)
                  rw [Nat.mul_pow] at h1; simpa [Nat.mul_assoc] using h1
                have hpp1 : (pairProof posC posT).length = 2 * posC.length + posT.length + 1 :=
                  pairProof_length _ _
                have hpp2 : (pairPacket midRest (pairPacket posC posT)).length =
                    2 * midRest.length + (2 * posC.length + posT.length + 1) + 1 := by
                  rw [pairPacket_length, pairPacket_length]
                have hdL_le : dLvl.length ≤ argL := by rw [pairPacket_length] at hle_dt; omega
                have htlT_le : tlTree.length ≤ argL + 2 * negT.length := by omega
                have hnt_le : 2 * negT.length ≤ argL + 2 * negT.length := by omega
                cases hsr : subFn (pairPacket midRest (pairPacket posC posT)) with
                | none =>
                    rw [hsr] at ecall
                    have ep := sb_push etFail true s10
                    rw [show s10 etFail = [] by
                      rw [hs10_eq]; simp [etFail, etSubArg, etSub0, etDLvl, etTlC, etTlTree]] at ep
                    refine ⟨0, sbUpd s10 etFail [true], _, ?_,
                      sb_seq2_0 e1 (sb_seq2_0 eq1 (sb_seq1 ec0 (sb_seq2_0 e3 (sb_seq2_0 e4
                        (sb_seq1 ep1 (sb_seq1 ec1 (sb_seq1 ec2 (sb_seq1 ep2 (sb_seq1 ec3
                          (sb_seq1 ec4 (sb_seq2_1 ecall (sb_seq1 ep (sb_ret (0 : Fin 2) _)))))))))))))⟩
                    dsimp only; rw [huCT]; dsimp only; rw [hsr, sbUpd_self]
                    refine ⟨rfl, rfl, ?_⟩
                    clear h1s h1n h3s h3n h4s h4n e1 eq1 ec0 e3 e4 ep1 ec1 ec2 ep2 ec3 ec4 ecall ep posBranch callSub
                    rw [hpp1]; simp only [List.length_cons, List.length_nil] at hlenPS ⊢
                    refine Nat.le_trans ?_ (Nat.add_le_add_right hcall_bd (350 * (argL + 2)))
                    have hps : 2 * posC.length + posT.length + 5 ≤ posSlot.length := by omega
                    have hdt0 : 2 * posSlot.length + midRest.length ≤ argL := by
                      rw [pairPacket_length] at hle_dt; omega
                    have hm1 : posPay.length ≤ posSlot.length := by omega
                    have hm2 : posCT.length ≤ posSlot.length := by omega
                    have hm3 : 2 * posC.length + posT.length ≤ posSlot.length := by omega
                    clear hlenPS hlenPP hlenCT hle_dt hle_mr hps hcall_bd hpp2 hdL_le htlT_le hnt_le harg_bd
                    omega
                | some finRest =>
                    rw [hsr] at ecall
                    let s11 := sbUpd s10 etNext finRest
                    have ec5 := sb_clear etSubArg s11
                    rw [show s11 etSubArg = pairPacket midRest (pairPacket posC posT) by
                      simp [s11, hs10_arg]] at ec5
                    let s12 := sbUpd s11 etSubArg []
                    have em1 := sb_moveWord (k := 37) (src := etNext) (dst := etDRest) (scr := etScr)
                      (by decide) (by decide) (by decide) s12
                      (by simp [s12, s11, sbUpd, hs10_eq]) (by simp [s12, s11, sbUpd, hs10_eq])
                    rw [show s12 etNext = finRest by simp [s12, s11, sbUpd]] at em1
                    let s13 := sbUpd (sbUpd s12 etNext []) etDRest finRest
                    have ep3 := sb_packPair (k := 37) (u := etSub0) (r_v := etDLvl) (out := etTmp)
                      (scr := etScr) (by decide) (by decide) (by decide) (by decide) (by decide) s13
                      (by simp [s13, s12, s11, sbUpd, hs10_eq])
                    rw [show s13 etSub0 = posW by simp [s13, s12, s11, sbUpd, hs10_eq],
                      show s13 etDLvl = dLvl by simp [s13, s12, s11, sbUpd, hs10_eq],
                      show s13 etTmp = [] by simp [s13, s12, s11, sbUpd, hs10_eq], List.append_nil] at ep3
                    let s14 := sbUpd s13 etTmp (pairProof posW dLvl)
                    have ec6 := sb_clear etSub0 s14
                    rw [show s14 etSub0 = posW by simp [s14, s13, s12, s11, sbUpd, hs10_eq]] at ec6
                    let s15 := sbUpd s14 etSub0 []
                    have ec7 := sb_clear etDLvl s15
                    rw [show s15 etDLvl = dLvl by simp [s15, s14, s13, s12, s11, sbUpd, hs10_eq]] at ec7
                    let s16 := sbUpd s15 etDLvl []
                    have em2 := sb_moveWord (k := 37) (src := etTmp) (dst := etDLvl) (scr := etScr)
                      (by decide) (by decide) (by decide) s16
                      (by simp [s16, s15, s14]) (by simp [s16, s15, s14, s13, s12, s11, sbUpd, hs10_eq])
                    rw [show s16 etTmp = pairProof posW dLvl by simp [s16, s15, s14, sbUpd]] at em2
                    let s17 := sbUpd (sbUpd s16 etTmp []) etDLvl (pairProof posW dLvl)
                    have em3 := sb_moveWord (k := 37) (src := etTlC) (dst := etCert) (scr := etScr)
                      (by decide) (by decide) (by decide) s17
                      (by simp [s17, s16, s15, s14, s13, s12, s11, sbUpd, hs10_eq])
                      (by simp [s17, s16, s15, s14, s13, s12, s11, sbUpd, hs10_eq])
                    rw [show s17 etTlC = tlC by simp [s17, s16, s15, s14, s13, s12, s11, sbUpd, hs10_eq]] at em3
                    let s18 := sbUpd (sbUpd s17 etTlC []) etCert tlC
                    have em4 := sb_moveWord (k := 37) (src := etTlTree) (dst := etTree) (scr := etScr)
                      (by decide) (by decide) (by decide) s18
                      (by simp [s18, s17, s16, s15, s14, s13, s12, s11, sbUpd, hs10_eq])
                      (by simp [s18, s17, s16, s15, s14, s13, s12, s11, sbUpd, hs10_eq])
                    rw [show s18 etTlTree = tlTree by
                      simp [s18, s17, s16, s15, s14, s13, s12, s11, sbUpd, hs10_eq]] at em4
                    let s19 := sbUpd (sbUpd s18 etTlTree []) etTree tlTree
                    have hs19_eq : s19 = fun r : Fin 37 =>
                        if r = etDLvl then pairPacket posW dLvl
                        else if r = etDRest then finRest
                        else if r = etCert then tlC
                        else if r = etTree then tlTree else [] := by
                      funext r
                      by_cases r1 : r = etTree; · subst r1; simp [s19, etTree, etDLvl, etDRest, etCert]
                      by_cases r2 : r = etTlTree
                      · subst r2
                        simp [s19, s18, sbUpd, etTree, etTlTree, etDLvl, etDRest, etCert]
                      by_cases r3 : r = etCert
                      · subst r3
                        simp [s19, s18, sbUpd, etTree, etTlTree, etCert, etDLvl, etDRest]
                      by_cases r4 : r = etTlC
                      · subst r4
                        simp [s19, s18, s17, sbUpd, etTree, etTlTree, etCert, etTlC, etDLvl, etDRest]
                      by_cases r5 : r = etDLvl
                      · subst r5
                        simp [s19, s18, s17, sbUpd, etTree, etTlTree, etCert, etTlC, etDLvl, pairPacket]
                      by_cases r6 : r = etTmp
                      · subst r6
                        simp [s19, s18, s17, sbUpd, etTree, etTlTree, etCert, etTlC, etDLvl, etTmp, etDRest]
                      by_cases r7 : r = etSub0
                      · subst r7
                        simp [s19, s18, s17, s16, s15, sbUpd, etTree, etTlTree, etCert, etTlC, etDLvl, etTmp, etSub0,
                          etDRest]
                      by_cases r8 : r = etDRest
                      · subst r8
                        simp [s19, s18, s17, s16, s15, s14, s13, sbUpd, etTree, etTlTree, etCert, etTlC, etDLvl, etTmp,
                          etSub0, etDRest]
                      by_cases r9 : r = etNext
                      · subst r9
                        simp [s19, s18, s17, s16, s15, s14, s13, s12, sbUpd, etTree, etTlTree, etCert, etTlC, etDLvl,
                          etTmp, etSub0, etDRest, etNext]
                      by_cases r10 : r = etSubArg
                      · subst r10
                        simp [s19, s18, s17, s16, s15, s14, s13, s12, sbUpd, etTree, etTlTree, etCert, etTlC, etDLvl,
                          etTmp, etSub0, etDRest, etNext, etSubArg]
                      have hrest : s19 r = s10 r := by
                        simp [s19, s18, s17, s16, s15, s14, s13, s12, s11, sbUpd_ne _ r1, sbUpd_ne _ r2,
                          sbUpd_ne _ r3, sbUpd_ne _ r4, sbUpd_ne _ r5, sbUpd_ne _ r6, sbUpd_ne _ r7,
                          sbUpd_ne _ r8, sbUpd_ne _ r9, sbUpd_ne _ r10]
                      rw [hrest, hs10_eq]; simp [r1, r2, r3, r4, r5, r7, r8, r10]
                    have hfr_bd := hBd midRest posC posT finRest hsr
                    have hdt_new : (pairPacket (pairPacket posW dLvl) finRest).length + tlTree.length ≤
                        (pairPacket dLvl midRest).length + (2 * posSlot.length + tlTree.length + 1) := by
                      rw [pairPacket_length, pairPacket_length, pairPacket_length]; omega
                    have hpp3 : (pairProof posW dLvl).length = 2 * posW.length + dLvl.length + 1 :=
                      pairProof_length _ _
                    rw [hpp1] at ep2 ec4; rw [hpp2] at ec5; rw [hpp3] at em2
                    have hdt_alg : (2 * dLvl.length + midRest.length + 1) +
                        (2 * (2 * negT.length + posSlot.length + 1) + tlTree.length + 1) ≤
                        argL + 2 * negT.length := by
                      rw [pairPacket_length] at hle_dt; exact hle_dt
                    have hcost := etPosBranch_cost (C₁ * 4 ^ D₁ * (argL + 2) ^ D₁) argL posSlot.length
                      posPay.length posCT.length posC.length posT.length midRest.length finRest.length
                      posW.length dLvl.length tlC.length tlTree.length negT.length
                      (C₁ * ((pairPacket midRest (pairPacket posC posT)).length + 2) ^ D₁)
                      hcall_bd hlenPS hlenPP hlenCT hdt_alg hfr_bd hle_tlC
                    refine ⟨1, s19, _, ?_,
                      sb_seq2_0 e1 (sb_seq2_0 eq1 (sb_seq1 ec0 (sb_seq2_0 e3 (sb_seq2_0 e4
                        (sb_seq1 ep1 (sb_seq1 ec1 (sb_seq1 ec2 (sb_seq1 ep2 (sb_seq1 ec3
                          (sb_seq1 ec4 (sb_seq2_0 ecall (sb_seq1 ec5 (sb_seq1 em1 (sb_seq1 ep3
                            (sb_seq1 ec6 (sb_seq1 ec7 (sb_seq1 em2 (sb_seq1 em3 (sb_seq1 em4
                              (sb_ret (1 : Fin 2) s19))))))))))))))))))))⟩
                    dsimp only; rw [huCT]; dsimp only; rw [hsr]
                    exact ⟨rfl, etInv_of_fn hs19_eq, hdt_new, hcost⟩
      · have hne : (tag == [true]) = false := beq_false_of_ne htag
        simp only [hne, Bool.false_eq_true, ↓reduceIte] at eq1 ⊢
        have ep := sb_push etFail true s1'
        rw [show s1' etFail = [] by simp [s1', s0, etPosPreState, sbUpd, etFail, etSub1, etSub0,
          etTmp, etDLvl, etDRest, etTlC, etTlTree]] at ep
        refine ⟨0, sbUpd s1' etFail [true], _, ?_,
          sb_seq2_0 e1 (sb_seq2_1 eq1 (sb_seq1 ep (sb_ret (0 : Fin 2) _)))⟩
        rw [sbUpd_self]; refine ⟨rfl, rfl, ?_⟩
        clear h1s h1n e1 eq1 ep s1' s0 posBranch callSub; omega

private lemma etBranchFalse_spec
    (subFn : Word → Option Word) (pSub : BinaryMachine.Program) (cSub kSub C₁ D₁ : Nat)
    (pNeg : BinaryMachine.Program) (cNeg kNeg C₂ D₂ : Nat)
    (hBd : SubResBounded subFn)
    (hCallSub : ∀ st : SBState 37, (∀ r : Fin 37, r.val < 12 → st r = []) →
      st etNext = [] → st etIdx = [] → st etTmp = [] → st etCall = [] → st etScr = [] →
      match subFn (st etSubArg) with
      | none => SB (sbCallWordFn 25 pSub cSub kSub etSubArg etNext etIdx etTmp etCall etScr) st 1 st
          (C₁ * ((st etSubArg).length + 2) ^ D₁)
      | some w => SB (sbCallWordFn 25 pSub cSub kSub etSubArg etNext etIdx etTmp etCall etScr) st 0
          (sbUpd st etNext w) (C₁ * ((st etSubArg).length + 2) ^ D₁))
    (hCallNeg : ∀ st : SBState 37, (∀ r : Fin 37, r.val < 12 → st r = []) →
      st etNext = [] → st etIdx = [] → st etTmp = [] → st etCall = [] → st etScr = [] →
      match extractNegFn subFn (st etSubArg) with
      | none => SB (sbCallWordFn 25 pNeg cNeg kNeg etSubArg etNext etIdx etTmp etCall etScr) st 1 st
          (C₂ * ((st etSubArg).length + 2) ^ D₂)
      | some w => SB (sbCallWordFn 25 pNeg cNeg kNeg etSubArg etNext etIdx etTmp etCall etScr) st 0
          (sbUpd st etNext w) (C₂ * ((st etSubArg).length + 2) ^ D₂))
    (argL : Nat) (dLvl dRest tlC tlTree qTree payC : Word)
    (hle_pay : payC.length ≤ argL) (_hle_qt : qTree.length ≤ argL)
    (hle_dt : (pairPacket dLvl dRest).length + (2 * qTree.length + tlTree.length + 1) ≤ argL)
    (hle_tlC : tlC.length ≤ argL) :
    ∃ (q : Fin 2) (sf : SBState 37) (bd : Nat),
      (match unpackPairProof qTree with
       | some (negT, posSlot) =>
           match extractNegFn subFn (pairPacket dRest (pairPacket payC negT)) with
           | none => q = 0 ∧ sf etFail = [true] ∧ bd ≤ C₂ * 4 ^ D₂ * (argL + 2) ^ D₂ + 200 * (argL + 2)
           | some midRest =>
               if posSlot == [false] then
                 q = 1 ∧ EtInv sf dLvl midRest tlC tlTree ∧
                   (pairPacket dLvl midRest).length + tlTree.length ≤
                     (pairPacket dLvl dRest).length + (2 * qTree.length + tlTree.length + 1) ∧
                   bd ≤ C₂ * 4 ^ D₂ * (argL + 2) ^ D₂ + 200 * (argL + 2)
               else
                 match unpackPairProof posSlot with
                 | some (tag, posPay) =>
                     if tag == [true] then
                       match unpackPairProof posPay with
                       | some (posW, posCT) =>
                           match unpackPairProof posCT with
                           | some (posC, posT) =>
                               match subFn (pairPacket midRest (pairPacket posC posT)) with
                               | none => q = 0 ∧ sf etFail = [true] ∧
                                   bd ≤ C₁ * 4 ^ D₁ * (argL + 2) ^ D₁ + C₂ * 4 ^ D₂ * (argL + 2) ^ D₂ + 550 * (argL + 2)
                               | some finRest =>
                                   q = 1 ∧ EtInv sf (pairPacket posW dLvl) finRest tlC tlTree ∧
                                     (pairPacket (pairPacket posW dLvl) finRest).length + tlTree.length ≤
                                       (pairPacket dLvl dRest).length + (2 * qTree.length + tlTree.length + 1) ∧
                                     bd ≤ C₁ * 4 ^ D₁ * (argL + 2) ^ D₁ + C₂ * 4 ^ D₂ * (argL + 2) ^ D₂ +
                                       550 * (argL + 2)
                           | none => q = 0 ∧ sf etFail = [true] ∧
                               bd ≤ C₂ * 4 ^ D₂ * (argL + 2) ^ D₂ + 550 * (argL + 2)
                       | none => q = 0 ∧ sf etFail = [true] ∧
                           bd ≤ C₂ * 4 ^ D₂ * (argL + 2) ^ D₂ + 550 * (argL + 2)
                     else q = 0 ∧ sf etFail = [true] ∧
                         bd ≤ C₂ * 4 ^ D₂ * (argL + 2) ^ D₂ + 550 * (argL + 2)
                 | none => q = 0 ∧ sf etFail = [true] ∧
                     bd ≤ C₂ * 4 ^ D₂ * (argL + 2) ^ D₂ + 550 * (argL + 2)
       | none => q = 0 ∧ sf etFail = [true] ∧ bd ≤ 200 * (argL + 2)) ∧
      SB (etBranchFalseSB pSub cSub kSub pNeg cNeg kNeg)
        (etPreState dLvl dRest tlC tlTree qTree payC) q sf bd := by
  let s0 := etPreState dLvl dRest tlC tlTree qTree payC
  obtain ⟨s1, e1, h1s, h1n⟩ := sb_unpackPairTotal (k := 37) (pkt := etQTree) (rU := etSub0)
    (rV := etSub1) (rScr := etScr) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) s0
    (by simp [s0, etPreState, etSub0, etDLvl, etDRest, etTlC, etTlTree, etQTree, etPayC])
    (by simp [s0, etPreState, etSub1, etDLvl, etDRest, etTlC, etTlTree, etQTree, etPayC])
    (by simp [s0, etPreState, etScr, etDLvl, etDRest, etTlC, etTlTree, etQTree, etPayC])
  rw [show s0 etQTree = qTree by simp [s0, etPreState, etQTree, etDLvl, etDRest, etTlC, etTlTree]] at e1 h1s h1n
  cases huQ : unpackPairProof qTree with
  | none =>
      rw [huQ] at e1; rw [h1n huQ] at e1
      let s1' := sbUpd s0 etQTree []
      have ep := sb_push etFail true s1'
      rw [show s1' etFail = [] by simp [s1', s0, etPreState, etFail, etQTree, etDLvl, etDRest, etTlC, etTlTree,
        etPayC]] at ep
      refine ⟨0, sbUpd s1' etFail [true], _, ?_,
        sb_seq2_1 e1 (sb_seq1 ep (sb_ret (0 : Fin 2) _))⟩
      dsimp only; rw [sbUpd_self]; refine ⟨rfl, rfl, ?_⟩
      clear h1s h1n e1 ep s1' s0; omega
  | some prQ =>
      rcases prQ with ⟨negT, posSlot⟩
      have heqQ := unpackPairProof_eq_pair' huQ
      have hlenQ : 2 * negT.length + posSlot.length + 1 = qTree.length := by rw [heqQ, pairPacket_length]
      rw [huQ] at e1; rw [h1s negT posSlot huQ] at e1
      let s1' := sbUpd (sbUpd (sbUpd s0 etQTree []) etSub0 negT) etSub1 posSlot
      have ep1 := sb_packPair (k := 37) (u := etPayC) (r_v := etSub0) (out := etTmp) (scr := etScr)
        (by decide) (by decide) (by decide) (by decide) (by decide) s1'
        (by simp [s1', s0, etPreState, sbUpd, etScr, etSub1, etSub0, etQTree, etDLvl, etDRest, etTlC, etTlTree, etPayC])
      rw [show s1' etPayC = payC by simp [s1', s0, etPreState, sbUpd, etPayC, etSub1, etSub0, etQTree, etDLvl, etDRest,
        etTlC, etTlTree],
        show s1' etSub0 = negT by simp [s1', sbUpd],
        show s1' etTmp = [] by simp [s1', s0, etPreState, sbUpd, etTmp, etSub1, etSub0, etQTree, etDLvl, etDRest, etTlC,
          etTlTree, etPayC],
        List.append_nil] at ep1
      let s2 := sbUpd s1' etTmp (pairProof payC negT)
      have ec1 := sb_clear etPayC s2
      rw [show s2 etPayC = payC by simp [s2, s1', s0, etPreState, sbUpd, etPayC, etTmp, etSub1, etSub0, etQTree, etDLvl,
        etDRest, etTlC, etTlTree]] at ec1
      let s3 := sbUpd s2 etPayC []
      have ec2 := sb_clear etSub0 s3
      rw [show s3 etSub0 = negT by simp [s3, s2, s1', sbUpd]] at ec2
      let s4 := sbUpd s3 etSub0 []
      have ep2 := sb_packPair (k := 37) (u := etDRest) (r_v := etTmp) (out := etSubArg) (scr := etScr)
        (by decide) (by decide) (by decide) (by decide) (by decide) s4
        (by simp [s4, s3, s2, s1', s0, etPreState, sbUpd, etScr, etSub0, etPayC, etTmp, etSub1, etQTree, etDLvl,
          etDRest, etTlC, etTlTree])
      rw [show s4 etDRest = dRest by simp [s4, s3, s2, s1', s0, etPreState, sbUpd, etDRest, etSub0, etPayC, etTmp,
        etSub1, etQTree, etDLvl],
        show s4 etTmp = pairProof payC negT by simp [s4, s3, s2, sbUpd],
        show s4 etSubArg = [] by simp [s4, s3, s2, s1', s0, etPreState, sbUpd, etSubArg, etSub0, etPayC, etTmp, etSub1,
          etQTree, etDLvl, etDRest, etTlC, etTlTree],
        List.append_nil] at ep2
      let s5 := sbUpd s4 etSubArg (pairProof dRest (pairProof payC negT))
      have ec3 := sb_clear etTmp s5
      rw [show s5 etTmp = pairProof payC negT by simp [s5, s4, s3, s2, sbUpd]] at ec3
      let s6 := sbUpd s5 etTmp []
      have ec4 := sb_clear etDRest s6
      rw [show s6 etDRest = dRest by simp [s6, s5, s4, s3, s2, s1', s0, etPreState, sbUpd, etDRest, etTmp, etSubArg,
        etSub0, etPayC, etSub1, etQTree, etDLvl]] at ec4
      let s7 := sbUpd s6 etDRest []
      have hs7_eq : s7 = fun r : Fin 37 =>
          if r = etSubArg then pairPacket dRest (pairPacket payC negT)
          else if r = etSub1 then posSlot
          else if r = etDLvl then dLvl
          else if r = etTlC then tlC
          else if r = etTlTree then tlTree else [] := by
        funext r
        by_cases r1 : r = etDRest; · subst r1; simp [s7, etDRest, etSubArg, etSub1, etDLvl, etTlC, etTlTree]
        by_cases r2 : r = etTmp
        · subst r2
          simp [s7, s6, sbUpd, etDRest, etTmp, etSubArg, etSub1, etDLvl, etTlC, etTlTree]
        by_cases r3 : r = etSubArg; · subst r3; simp [s7, s6, s5, sbUpd, etDRest, etTmp, etSubArg, pairPacket]
        by_cases r4 : r = etSub0
        · subst r4
          simp [s7, s6, s5, s4, sbUpd, etDRest, etTmp, etSubArg, etSub0, etSub1, etDLvl, etTlC, etTlTree]
        by_cases r5 : r = etPayC
        · subst r5
          simp [s7, s6, s5, s4, s3, sbUpd, etDRest, etTmp, etSubArg, etSub0, etPayC, etSub1, etDLvl, etTlC, etTlTree]
        by_cases r6 : r = etSub1
        · subst r6
          simp [s7, s6, s5, s4, s3, s2, s1', sbUpd, etDRest, etTmp, etSubArg, etSub0, etPayC, etSub1]
        by_cases r7 : r = etQTree
        · subst r7
          simp [s7, s6, s5, s4, s3, s2, s1', sbUpd, etDRest, etTmp, etSubArg, etSub0, etPayC, etSub1, etQTree, etDLvl,
            etTlC, etTlTree]
        have hrest : s7 r = s0 r := by
          simp [s7, s6, s5, s4, s3, s2, s1', sbUpd_ne _ r1, sbUpd_ne _ r2, sbUpd_ne _ r3,
            sbUpd_ne _ r4, sbUpd_ne _ r5, sbUpd_ne _ r6, sbUpd_ne _ r7]
        rw [hrest]; simp only [r1, r3, r5, r6, r7, ↓reduceIte, s0, etPreState]
      have ecall := hCallNeg s7
        (fun r hr => by rw [hs7_eq]; simp [etSubArg, etSub1, etDLvl, etTlC, etTlTree, Fin.ext_iff,
          show r.val ≠ 30 by omega, show r.val ≠ 27 by omega, show r.val ≠ 16 by omega,
          show r.val ≠ 21 by omega, show r.val ≠ 23 by omega])
        (by rw [hs7_eq]; simp [etNext, etSubArg, etSub1, etDLvl, etTlC, etTlTree])
        (by rw [hs7_eq]; simp [etIdx, etSubArg, etSub1, etDLvl, etTlC, etTlTree])
        (by rw [hs7_eq]; simp [etTmp, etSubArg, etSub1, etDLvl, etTlC, etTlTree])
        (by rw [hs7_eq]; simp [etCall, etSubArg, etSub1, etDLvl, etTlC, etTlTree])
        (by rw [hs7_eq]; simp [etScr, etSubArg, etSub1, etDLvl, etTlC, etTlTree])
      have hs7_arg : s7 etSubArg = pairPacket dRest (pairPacket payC negT) := by rw [hs7_eq]; simp
      rw [hs7_arg] at ecall
      have hdn_le : dRest.length + 2 * negT.length ≤ argL := by rw [pairPacket_length] at hle_dt; omega
      have hd_le : dRest.length ≤ argL := by omega
      have harg_bd : (pairPacket dRest (pairPacket payC negT)).length + 2 ≤ 4 * (argL + 2) := by
        rw [pairPacket_length, pairPacket_length]; omega
      have hcall_bd : C₂ * ((pairPacket dRest (pairPacket payC negT)).length + 2) ^ D₂ ≤
          C₂ * 4 ^ D₂ * (argL + 2) ^ D₂ := by
        have h1 := Nat.mul_le_mul_left C₂ (Nat.pow_le_pow_left harg_bd D₂)
        rw [Nat.mul_pow] at h1; simpa [Nat.mul_assoc] using h1
      have hpp1 : (pairProof payC negT).length = 2 * payC.length + negT.length + 1 := pairProof_length _ _
      have hpp2 : (pairPacket dRest (pairPacket payC negT)).length =
          2 * dRest.length + (2 * payC.length + negT.length + 1) + 1 := by
        rw [pairPacket_length, pairPacket_length]
      cases hneg : extractNegFn subFn (pairPacket dRest (pairPacket payC negT)) with
      | none =>
          rw [hneg] at ecall
          have ep := sb_push etFail true s7
          rw [show s7 etFail = [] by rw [hs7_eq]; simp [etFail, etSubArg, etSub1, etDLvl, etTlC, etTlTree]] at ep
          refine ⟨0, sbUpd s7 etFail [true], _, ?_,
            sb_seq2_0 e1 (sb_seq1 ep1 (sb_seq1 ec1 (sb_seq1 ec2 (sb_seq1 ep2 (sb_seq1 ec3
              (sb_seq1 ec4 (sb_seq2_1 ecall (sb_seq1 ep (sb_ret (0 : Fin 2) _)))))))))⟩
          dsimp only; rw [hneg, sbUpd_self]; exact ⟨rfl, rfl, by omega⟩
      | some midRest =>
          rw [hneg] at ecall
          have hmr_bd : midRest.length ≤ dRest.length + negT.length := by
            simp only [extractNegFn, pairPacket, unpackPairProof_pairProof] at hneg
            exact extractNegWordLoop_len_le hBd payC negT dRest midRest hneg
          let s8 := sbUpd s7 etNext midRest
          have ec5 := sb_clear etSubArg s8
          rw [show s8 etSubArg = pairPacket dRest (pairPacket payC negT) by simp [s8, hs7_arg]] at ec5
          let s9 := sbUpd s8 etSubArg []
          have em1 := sb_moveWord (k := 37) (src := etNext) (dst := etDRest) (scr := etScr)
            (by decide) (by decide) (by decide) s9
            (by simp [s9, s8, sbUpd, hs7_eq]) (by simp [s9, s8, sbUpd, hs7_eq])
          rw [show s9 etNext = midRest by simp [s9, s8, sbUpd]] at em1
          let s10 := sbUpd (sbUpd s9 etNext []) etDRest midRest
          have hs10_eq : s10 = etPosPreState dLvl midRest tlC tlTree posSlot := by
            funext r
            by_cases r1 : r = etDRest; · subst r1; simp [s10, etPosPreState, etDRest, etDLvl]
            by_cases r2 : r = etNext
            · subst r2
              simp [s10, s9, sbUpd, etPosPreState, etNext, etDRest, etDLvl, etTlC, etTlTree, etSub1]
            by_cases r3 : r = etSubArg
            · subst r3
              simp [s10, s9, sbUpd, etPosPreState, etSubArg, etNext, etDRest, etDLvl, etTlC, etTlTree, etSub1]
            have hrest : s10 r = s7 r := by
              simp [s10, s9, s8, sbUpd_ne _ r1, sbUpd_ne _ r2, sbUpd_ne _ r3]
            rw [hrest, hs7_eq]
            by_cases hsub1 : r = etSub1
            · subst hsub1; simp [etPosPreState, etSub1, etSubArg, etDLvl, etDRest, etTlC, etTlTree]
            · simp [etPosPreState, r1, r3, hsub1]
          have eqp := sb_eqSingleton etSub1 false s10
          rw [show s10 etSub1 = posSlot by rw [hs10_eq]; simp [etPosPreState, etSub1, etDLvl, etDRest, etTlC,
            etTlTree]] at eqp
          by_cases hps : posSlot = [false]
          · subst hps
            simp only [beq_self_eq_true, ↓reduceIte] at eqp ⊢
            have ec6 := sb_clear etSub1 s10
            rw [show s10 etSub1 = [false] by rw [hs10_eq]; simp [etPosPreState, etSub1, etDLvl, etDRest, etTlC,
              etTlTree]] at ec6
            let s11 := sbUpd s10 etSub1 []
            have em2 := sb_moveWord (k := 37) (src := etTlC) (dst := etCert) (scr := etScr)
              (by decide) (by decide) (by decide) s11
              (by simp [s11, hs10_eq, etPosPreState, etCert, etSub1, etDLvl, etDRest, etTlC, etTlTree])
              (by simp [s11, hs10_eq, etPosPreState, etScr, etSub1, etDLvl, etDRest, etTlC, etTlTree])
            rw [show s11 etTlC = tlC by simp [s11, hs10_eq, etPosPreState, etTlC, etSub1, etDLvl, etDRest]] at em2
            let s12 := sbUpd (sbUpd s11 etTlC []) etCert tlC
            have em3 := sb_moveWord (k := 37) (src := etTlTree) (dst := etTree) (scr := etScr)
              (by decide) (by decide) (by decide) s12
              (by simp [s12, s11, sbUpd, hs10_eq, etPosPreState, etTree, etCert, etTlC, etSub1, etDLvl, etDRest,
                etTlTree])
              (by simp [s12, s11, sbUpd, hs10_eq, etPosPreState, etScr, etCert, etTlC, etSub1, etDLvl, etDRest,
                etTlTree])
            rw [show s12 etTlTree = tlTree by
              simp [s12, s11, sbUpd, hs10_eq, etPosPreState, etTlTree, etCert, etTlC, etSub1, etDLvl, etDRest]] at em3
            let s13 := sbUpd (sbUpd s12 etTlTree []) etTree tlTree
            have hs13_eq : s13 = fun r : Fin 37 =>
                if r = etDLvl then dLvl else if r = etDRest then midRest
                else if r = etCert then tlC else if r = etTree then tlTree else [] := by
              funext r
              by_cases r1 : r = etTree; · subst r1; simp [s13, etTree, etDLvl, etDRest, etCert]
              by_cases r2 : r = etTlTree; · subst r2; simp [s13, s12, sbUpd, etTree, etTlTree, etDLvl, etDRest, etCert]
              by_cases r3 : r = etCert; · subst r3; simp [s13, s12, sbUpd, etTree, etTlTree, etCert, etDLvl, etDRest]
              by_cases r4 : r = etTlC
              · subst r4
                simp [s13, s12, s11, sbUpd, etTree, etTlTree, etCert, etTlC, etDLvl, etDRest]
              by_cases r5 : r = etSub1
              · subst r5
                simp [s13, s12, s11, sbUpd, etTree, etTlTree, etCert, etTlC, etSub1, etDLvl, etDRest]
              have hrest : s13 r = s10 r := by
                simp [s13, s12, s11, sbUpd_ne _ r1, sbUpd_ne _ r2, sbUpd_ne _ r3, sbUpd_ne _ r4, sbUpd_ne _ r5]
              rw [hrest, hs10_eq]; simp [etPosPreState, r1, r2, r3, r4, r5]
            have hdt_new : (pairPacket dLvl midRest).length + tlTree.length ≤
                (pairPacket dLvl dRest).length + (2 * qTree.length + tlTree.length + 1) := by
              rw [pairPacket_length, pairPacket_length]; omega
            refine ⟨1, s13, _, ?_,
              sb_seq2_0 e1 (sb_seq1 ep1 (sb_seq1 ec1 (sb_seq1 ec2 (sb_seq1 ep2 (sb_seq1 ec3
                (sb_seq1 ec4 (sb_seq2_0 ecall (sb_seq1 ec5 (sb_seq1 em1 (sb_seq2_0 eqp
                  (sb_seq1 ec6 (sb_seq1 em2 (sb_seq1 em3 (sb_ret (1 : Fin 2) s13))))))))))))))⟩
            rw [hneg]; exact ⟨rfl, etInv_of_fn hs13_eq, hdt_new, by omega⟩
          · have hps' : (posSlot == [false]) = false := beq_false_of_ne hps
            simp only [hps', Bool.false_eq_true, ↓reduceIte] at eqp ⊢
            have hdt_pos : (pairPacket dLvl midRest).length +
                (2 * (2 * negT.length + posSlot.length + 1) + tlTree.length + 1) ≤ argL + 2 * negT.length := by
              rw [pairPacket_length] at hle_dt; rw [pairPacket_length]; omega
            obtain ⟨qp, sf, bd_p, hpSpec, epB⟩ := etPosBranch_spec subFn pSub cSub kSub C₁ D₁ hBd hCallSub
              argL dLvl midRest tlC tlTree posSlot negT (by omega) (by omega) hdt_pos hle_tlC
            rw [← hs10_eq] at epB
            refine ⟨qp, sf, _, ?_,
              sb_seq2_0 e1 (sb_seq1 ep1 (sb_seq1 ec1 (sb_seq1 ec2 (sb_seq1 ep2 (sb_seq1 ec3
                (sb_seq1 ec4 (sb_seq2_0 ecall (sb_seq1 ec5 (sb_seq1 em1 (sb_seq2_1 eqp epB))))))))))⟩
            rw [hneg]; dsimp only
            cases huPS : unpackPairProof posSlot with
            | none => rw [huPS] at hpSpec; dsimp only at hpSpec ⊢; exact ⟨hpSpec.1, hpSpec.2.1, by omega⟩
            | some prPS =>
                rcases prPS with ⟨tag, posPay⟩
                rw [huPS] at hpSpec; dsimp only at hpSpec ⊢
                by_cases htag : tag = [true]
                · subst htag; simp only [beq_self_eq_true, ↓reduceIte] at hpSpec ⊢
                  cases huPP : unpackPairProof posPay with
                  | none => rw [huPP] at hpSpec; dsimp only at hpSpec ⊢; exact ⟨hpSpec.1, hpSpec.2.1, by omega⟩
                  | some prPP =>
                      rcases prPP with ⟨posW, posCT⟩; rw [huPP] at hpSpec; dsimp only at hpSpec ⊢
                      cases huCT : unpackPairProof posCT with
                      | none => rw [huCT] at hpSpec; dsimp only at hpSpec ⊢; exact ⟨hpSpec.1, hpSpec.2.1, by omega⟩
                      | some prCT =>
                          rcases prCT with ⟨posC, posT⟩; rw [huCT] at hpSpec; dsimp only at hpSpec ⊢
                          cases hsr : subFn (pairPacket midRest (pairPacket posC posT)) with
                          | none => rw [hsr] at hpSpec; dsimp only at hpSpec ⊢; exact ⟨hpSpec.1, hpSpec.2.1, by omega⟩
                          | some finRest =>
                              rw [hsr] at hpSpec; dsimp only at hpSpec ⊢
                              have hdt_out : (pairPacket (pairPacket posW dLvl) finRest).length + tlTree.length ≤
                                  (pairPacket dLvl dRest).length + (2 * qTree.length + tlTree.length + 1) := by
                                have hp1 := hpSpec.2.2.1
                                simp only [pairPacket_length] at hp1 ⊢
                                omega
                              exact ⟨hpSpec.1, hpSpec.2.1, hdt_out, by omega⟩
                · have htag' : (tag == [true]) = false := beq_false_of_ne htag
                  simp only [htag', Bool.false_eq_true, ↓reduceIte] at hpSpec ⊢
                  exact ⟨hpSpec.1, hpSpec.2.1, by omega⟩

private lemma extractTreeList_loop_spec
    (subFn : Word → Option Word) (pSub : BinaryMachine.Program) (cSub kSub C₁ D₁ : Nat)
    (pNeg : BinaryMachine.Program) (cNeg kNeg C₂ D₂ : Nat)
    (hBd : SubResBounded subFn)
    (hCallSub : ∀ st : SBState 37, (∀ r : Fin 37, r.val < 12 → st r = []) →
      st etNext = [] → st etIdx = [] → st etTmp = [] → st etCall = [] → st etScr = [] →
      match subFn (st etSubArg) with
      | none => SB (sbCallWordFn 25 pSub cSub kSub etSubArg etNext etIdx etTmp etCall etScr) st 1 st
          (C₁ * ((st etSubArg).length + 2) ^ D₁)
      | some w => SB (sbCallWordFn 25 pSub cSub kSub etSubArg etNext etIdx etTmp etCall etScr) st 0
          (sbUpd st etNext w) (C₁ * ((st etSubArg).length + 2) ^ D₁))
    (hCallNeg : ∀ st : SBState 37, (∀ r : Fin 37, r.val < 12 → st r = []) →
      st etNext = [] → st etIdx = [] → st etTmp = [] → st etCall = [] → st etScr = [] →
      match extractNegFn subFn (st etSubArg) with
      | none => SB (sbCallWordFn 25 pNeg cNeg kNeg etSubArg etNext etIdx etTmp etCall etScr) st 1 st
          (C₂ * ((st etSubArg).length + 2) ^ D₂)
      | some w => SB (sbCallWordFn 25 pNeg cNeg kNeg etSubArg etNext etIdx etTmp etCall etScr) st 0
          (sbUpd st etNext w) (C₂ * ((st etSubArg).length + 2) ^ D₂))
    (argL : Nat) :
    ∀ (nLen : Nat) (dLvl dRest curC curT : Word) (sa : SBState 37),
      curC.length ≤ nLen → curC.length ≤ argL → (pairPacket dLvl dRest).length + curT.length ≤ argL →
      EtInv sa dLvl dRest curC curT →
      ∃ sf, (match extractTreeListWord subFn dLvl dRest curC curT with
         | some res => sf etOut = [] ∧ sf etScr = [] ∧
             ∃ dL' dR', res = pairPacket dL' dR' ∧ sf etDLvl = dL' ∧ sf etDRest = dR' ∧ sf etFail = []
         | none => sf etFail = [true]) ∧
        SB (.loop (extractTreeListStepSB pSub cSub kSub pNeg cNeg kNeg)) sa 0 sf
          ((curC.length + 1) * etStepK C₁ D₁ C₂ D₂ argL + 2) := by
  intro nLen
  induction nLen with
  | zero =>
      intro dLvl dRest curC curT sa hlen _ _ hInv
      have hnil : curC = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      have ei1 := sb_isNil etCert sa; rw [hInv.2.2.2.1] at ei1
      have ei2 := sb_isNil etTree sa; rw [hInv.2.2.2.2.1] at ei2
      rw [extractTreeListWord]
      have hnis : (unpackPairProof ([] : Word)).isSome = false := by
        simp [unpackPairProof, SATCertificate.parseUnary]
      simp only [hnis, Bool.false_eq_true, ↓reduceDIte]
      have h600 : 12 ≤ etStepK C₁ D₁ C₂ D₂ argL := by
        have := etStep_ge_750 C₁ D₁ C₂ D₂ argL; omega
      by_cases hTnil : curT = []
      · subst hTnil
        simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
        refine ⟨sa, ⟨et_clean hInv (by decide) (by decide) (by decide) (by decide),
          et_clean hInv (by decide) (by decide) (by decide) (by decide),
          dLvl, dRest, rfl, hInv.2.1, hInv.2.2.1,
            et_clean hInv (by decide) (by decide) (by decide) (by decide)⟩, ?_⟩
        exact sb_weaken (sb_loop_exit (sb_seq2_0 ei1 (sb_seq2_0 ei2 (sb_ret (0 : Fin 2) sa))))
          (by simp only [List.length_nil, Nat.zero_add, Nat.one_mul]; omega)
      · have hTne : (curT == []) = false := by simp [hTnil]
        simp only [beq_self_eq_true, hTne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
        rw [hTne] at ei2
        have ep := sb_push etFail true sa
        rw [et_clean hInv (by decide) (by decide) (by decide) (by decide)] at ep
        refine ⟨sbUpd sa etFail [true], by simp [sbUpd], ?_⟩
        exact sb_weaken (sb_loop_exit (sb_seq2_0 ei1 (sb_seq2_1 ei2 (sb_seq1 ep (sb_ret (0 : Fin 2) _)))))
          (by simp only [List.length_nil, Nat.zero_add, Nat.one_mul]; omega)
  | succ nLen ih =>
      intro dLvl dRest curC curT sa hlen hargC hdt hInv
      have hge := etStep_ge_750 C₁ D₁ C₂ D₂ argL
      have h1_step : etStepK C₁ D₁ C₂ D₂ argL ≤ (curC.length + 1) * etStepK C₁ D₁ C₂ D₂ argL := by
        have := Nat.mul_le_mul_right (etStepK C₁ D₁ C₂ D₂ argL) (show 1 ≤ curC.length + 1 by omega)
        rwa [Nat.one_mul] at this
      rw [extractTreeListWord]
      by_cases hC_is : (unpackPairProof curC).isSome
      · simp only [hC_is, ↓reduceDIte]
        obtain ⟨⟨hdC, tlC⟩, huC⟩ := Option.isSome_iff_exists.mp hC_is
        have hC_get : (unpackPairProof curC).get hC_is = (hdC, tlC) :=
          (Option.eq_some_iff_get_eq.mp huC).2
        have heqC := unpackPairProof_eq_pair' huC
        rw [hC_get]; dsimp only
        have hltC : tlC.length ≤ nLen := by rw [heqC, pairPacket_length] at hlen; omega
        have hC_sum : 2 * hdC.length + tlC.length + 1 = curC.length := by rw [heqC, pairPacket_length]
        have hC_ne : (curC == []) = false := by
          have : curC ≠ [] := fun h => by
            rw [h] at heqC; have hl := congrArg List.length heqC; rw [pairPacket_length] at hl; simp at hl
          simp [this]
        have ei0 := sb_isNil etCert sa; rw [hInv.2.2.2.1, hC_ne] at ei0
        obtain ⟨s1, e1, h1s, h1n⟩ := sb_unpackPairTotal (k := 37) (pkt := etCert) (rU := etHdC)
          (rV := etTlC) (rScr := etScr) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) sa
          (et_clean hInv (by decide) (by decide) (by decide) (by decide))
          (et_clean hInv (by decide) (by decide) (by decide) (by decide))
          (et_clean hInv (by decide) (by decide) (by decide) (by decide))
        rw [hInv.2.2.2.1, huC] at e1; rw [hInv.2.2.2.1] at h1s; rw [h1s hdC tlC huC] at e1
        let s1' := sbUpd (sbUpd (sbUpd sa etCert []) etHdC hdC) etTlC tlC
        obtain ⟨s2, e2, h2s, h2n⟩ := sb_unpackPairTotal (k := 37) (pkt := etTree) (rU := etQTree)
          (rV := etTlTree) (rScr := etScr) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) s1'
          (by simp [s1', sbUpd, et_clean hInv (r := etQTree) (by decide) (by decide) (by decide) (by decide)])
          (by simp [s1', sbUpd, et_clean hInv (r := etTlTree) (by decide) (by decide) (by decide) (by decide)])
          (by simp [s1', sbUpd, et_clean hInv (r := etScr) (by decide) (by decide) (by decide) (by decide)])
        rw [show s1' etTree = curT by simp [s1', sbUpd, hInv.2.2.2.2.1]] at e2 h2s h2n
        cases huT : unpackPairProof curT with
        | none =>
            rw [huT] at e2; rw [h2n huT] at e2
            let s2' := sbUpd s1' etTree []
            have ep := sb_push etFail true s2'
            rw [show s2' etFail = [] by
              simp [s2', s1', sbUpd, et_clean hInv (r := etFail) (by decide) (by decide) (by decide) (by decide)]] at ep
            refine ⟨sbUpd s2' etFail [true], by simp [sbUpd], ?_⟩
            have hc : 3 + (20 * curC.length + 30 + (20 * curT.length + 30 + (1 + 1))) ≤
                (curC.length + 1) * etStepK C₁ D₁ C₂ D₂ argL + 2 := by
              have : curT.length ≤ argL := by omega
              omega
            exact sb_weaken (sb_loop_exit (sb_seq2_1 ei0 (sb_seq2_0 e1 (sb_seq2_1 e2
              (sb_seq1 ep (sb_ret (0 : Fin 2) _)))))) hc
        | some prT =>
            rcases prT with ⟨qTree, tlTree⟩
            have heqT := unpackPairProof_eq_pair' huT
            have hT_sum : 2 * qTree.length + tlTree.length + 1 = curT.length := by rw [heqT, pairPacket_length]
            rw [huT] at e2; rw [h2s qTree tlTree huT] at e2
            let s2' := sbUpd (sbUpd (sbUpd s1' etTree []) etQTree qTree) etTlTree tlTree
            obtain ⟨s3, e3, h3s, h3n⟩ := sb_unpackPairTotal (k := 37) (pkt := etHdC) (rU := etBWord)
              (rV := etPayC) (rScr := etScr) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) s2'
              (by simp [s2', s1', sbUpd, et_clean hInv (r := etBWord) (by decide) (by decide) (by decide) (by decide)])
              (by simp [s2', s1', sbUpd, et_clean hInv (r := etPayC) (by decide) (by decide) (by decide) (by decide)])
              (by simp [s2', s1', sbUpd, et_clean hInv (r := etScr) (by decide) (by decide) (by decide) (by decide)])
            rw [show s2' etHdC = hdC by simp [s2', s1', sbUpd]] at e3 h3s h3n
            cases huQC : unpackPairProof hdC with
            | none =>
                rw [huQC] at e3; rw [h3n huQC] at e3; dsimp only
                let s3' := sbUpd s2' etHdC []
                have ep := sb_push etFail true s3'
                rw [show s3' etFail = [] by
                  simp [s3', s2', s1', sbUpd,
                    et_clean hInv (r := etFail) (by decide) (by decide) (by decide) (by decide)]] at ep
                refine ⟨sbUpd s3' etFail [true], by simp [sbUpd], ?_⟩
                have hc : 3 + (20 * curC.length + 30 + (20 * curT.length + 30 +
                    (20 * hdC.length + 30 + (1 + 1)))) ≤ (curC.length + 1) * etStepK C₁ D₁ C₂ D₂ argL + 2 := by
                  have : curT.length ≤ argL := by omega
                  omega
                exact sb_weaken (sb_loop_exit (sb_seq2_1 ei0 (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_1 e3
                  (sb_seq1 ep (sb_ret (0 : Fin 2) _))))))) hc
            | some prQC =>
                rcases prQC with ⟨bWord, payC⟩
                have heqQC := unpackPairProof_eq_pair' huQC
                have hQC_sum : 2 * bWord.length + payC.length + 1 = hdC.length := by rw [heqQC, pairPacket_length]
                rw [huQC] at e3; rw [h3s bWord payC huQC] at e3; dsimp only
                let s3' := sbUpd (sbUpd (sbUpd s2' etHdC []) etBWord bWord) etPayC payC
                have eqT := sb_eqSingleton etBWord true s3'
                rw [show s3' etBWord = bWord by simp [s3', sbUpd]] at eqT
                have hcurT_le : curT.length ≤ argL := by omega
                have hs3'_pre : sbUpd s3' etBWord [] = etPreState dLvl dRest tlC tlTree qTree payC := by
                  funext r
                  dsimp only [etBWord, etPayC, etHdC, etTlTree, etQTree, etTree, etTlC, etCert, etDLvl, etDRest]
                  by_cases r1 : r = etBWord
                  · subst r1
                    simp [etPreState, etBWord, etDLvl, etDRest, etTlC, etTlTree, etQTree, etPayC]
                  by_cases r2 : r = etPayC
                  · subst r2
                    simp [s3', sbUpd, etPreState, etBWord, etPayC, etDLvl, etDRest, etTlC, etTlTree, etQTree]
                  by_cases r3 : r = etHdC
                  · subst r3
                    simp [s3', sbUpd, etPreState, etHdC, etPayC, etBWord, etDLvl, etDRest, etTlC, etTlTree, etQTree]
                  by_cases r4 : r = etTlTree
                  · subst r4
                    simp [s3', s2', sbUpd, etPreState, etBWord, etPayC, etHdC, etTlTree, etDLvl, etDRest, etTlC,
                      etQTree]
                  by_cases r5 : r = etQTree
                  · subst r5
                    simp [s3', s2', sbUpd, etPreState, etBWord, etPayC, etHdC, etTlTree, etQTree, etDLvl, etDRest,
                      etTlC]
                  by_cases r6 : r = etTree
                  · subst r6
                    simp [s3', s2', sbUpd, etPreState, etBWord, etPayC, etHdC, etTlTree, etQTree, etTree, etDLvl,
                      etDRest, etTlC]
                  by_cases r7 : r = etTlC
                  · subst r7
                    simp [s3', s2', s1', sbUpd, etPreState, etBWord, etPayC, etHdC, etTlTree, etQTree, etTree, etTlC,
                      etDLvl, etDRest]
                  by_cases r8 : r = etCert
                  · subst r8
                    simp [s3', s2', s1', sbUpd, etPreState, etBWord, etPayC, etHdC, etTlTree, etQTree, etTree, etTlC,
                      etCert, etDLvl, etDRest]
                  have hrest : sbUpd s3' etBWord [] r = sa r := by
                    simp [s3', s2', s1', sbUpd_ne _ r1, sbUpd_ne _ r2, sbUpd_ne _ r3, sbUpd_ne _ r4,
                      sbUpd_ne _ r5, sbUpd_ne _ r6, sbUpd_ne _ r7, sbUpd_ne _ r8]
                  rw [hrest]
                  by_cases rD : r = etDLvl; · subst rD; rw [hInv.2.1]; simp [etPreState]
                  by_cases rR : r = etDRest; · subst rR; rw [hInv.2.2.1]; simp [etPreState, etDRest, etDLvl]
                  simp [etPreState, rD, rR, r7, r4, r5, r2, et_clean hInv rD rR r8 r6]
                have hstep_T_pfx : ∀ bdb : Nat, bdb ≤ C₁ * 4 ^ D₁ * (argL + 2) ^ D₁ + 200 * (argL + 2) →
                    3 + (20 * curC.length + 30 + (20 * curT.length + 30 + (20 * hdC.length + 30 +
                      (5 + (2 * 1 + 2 + bdb))))) ≤
                    (curC.length - tlC.length) * etStepK C₁ D₁ C₂ D₂ argL := by
                  intro bdb hbdb
                  have hsub : curC.length - tlC.length = 2 * hdC.length + 1 := by omega
                  have hm := Nat.mul_le_mul_right (etStepK C₁ D₁ C₂ D₂ argL) (show 1 ≤ curC.length - tlC.length by
                    omega)
                  rw [Nat.one_mul] at hm
                  have hdef : etStepK C₁ D₁ C₂ D₂ argL =
                    C₁ * 4 ^ D₁ * (argL + 2) ^ D₁ + C₂ * 4 ^ D₂ * (argL + 2) ^ D₂ + 750 * (argL + 2) := rfl
                  omega
                have hexit_T_pfx : ∀ bdb : Nat, bdb ≤ C₁ * 4 ^ D₁ * (argL + 2) ^ D₁ + 200 * (argL + 2) →
                    3 + (20 * curC.length + 30 + (20 * curT.length + 30 + (20 * hdC.length + 30 +
                      (5 + (2 * 1 + 2 + bdb))))) ≤
                    (curC.length + 1) * etStepK C₁ D₁ C₂ D₂ argL + 2 := by
                  intro bdb hbdb; have hdef : etStepK C₁ D₁ C₂ D₂ argL =
                    C₁ * 4 ^ D₁ * (argL + 2) ^ D₁ + C₂ * 4 ^ D₂ * (argL + 2) ^ D₂ + 750 * (argL + 2) := rfl
                  omega
                have hstep_F_pfx : ∀ bdb : Nat,
                  bdb ≤ C₁ * 4 ^ D₁ * (argL + 2) ^ D₁ + C₂ * 4 ^ D₂ * (argL + 2) ^ D₂ + 550 * (argL + 2) →
                    3 + (20 * curC.length + 30 + (20 * curT.length + 30 + (20 * hdC.length + 30 +
                      (5 + (5 + (2 * 1 + 2 + bdb)))))) ≤
                    (curC.length - tlC.length) * etStepK C₁ D₁ C₂ D₂ argL := by
                  intro bdb hbdb
                  have hsub : curC.length - tlC.length = 2 * hdC.length + 1 := by omega
                  have hm := Nat.mul_le_mul_right (etStepK C₁ D₁ C₂ D₂ argL) (show 1 ≤ curC.length - tlC.length by
                    omega)
                  rw [Nat.one_mul] at hm
                  have hdef : etStepK C₁ D₁ C₂ D₂ argL =
                    C₁ * 4 ^ D₁ * (argL + 2) ^ D₁ + C₂ * 4 ^ D₂ * (argL + 2) ^ D₂ + 750 * (argL + 2) := rfl
                  omega
                have hexit_F_pfx : ∀ bdb : Nat,
                  bdb ≤ C₁ * 4 ^ D₁ * (argL + 2) ^ D₁ + C₂ * 4 ^ D₂ * (argL + 2) ^ D₂ + 550 * (argL + 2) →
                    3 + (20 * curC.length + 30 + (20 * curT.length + 30 + (20 * hdC.length + 30 +
                      (5 + (5 + (2 * 1 + 2 + bdb)))))) ≤
                    (curC.length + 1) * etStepK C₁ D₁ C₂ D₂ argL + 2 := by
                  intro bdb hbdb; have hdef : etStepK C₁ D₁ C₂ D₂ argL =
                    C₁ * 4 ^ D₁ * (argL + 2) ^ D₁ + C₂ * 4 ^ D₂ * (argL + 2) ^ D₂ + 750 * (argL + 2) := rfl
                  omega
                by_cases hbT : bWord = [true]
                · subst hbT
                  simp only [beq_self_eq_true, ↓reduceIte] at eqT ⊢
                  have ecB := sb_clear etBWord s3'
                  rw [show s3' etBWord = [true] by simp [s3', sbUpd], List.length_singleton] at ecB
                  obtain ⟨qb, sf1, bdb, hsp, eb⟩ := etBranchTrue_spec subFn pSub cSub kSub C₁ D₁ hBd hCallSub
                    argL dLvl dRest tlC tlTree qTree payC (by omega) (by omega) (by rw [hT_sum]; exact hdt) (by omega)
                  rw [← hs3'_pre] at eb
                  cases huP : unpackPairProof payC <;> cases huQ : unpackPairProof qTree
                  · rw [huP, huQ] at hsp; dsimp only at hsp ⊢; rcases hsp with ⟨rfl, hfl, hbd⟩
                    exact ⟨sf1, hfl, sb_weaken (sb_loop_exit (sb_seq2_1 ei0
                      (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3 (sb_seq2_0 eqT (sb_seq1 ecB eb)))))))
                      (hexit_T_pfx bdb (Nat.le_trans hbd (Nat.le_add_left _ _)))⟩
                  · rw [huP, huQ] at hsp; dsimp only at hsp ⊢; rcases hsp with ⟨rfl, hfl, hbd⟩
                    exact ⟨sf1, hfl, sb_weaken (sb_loop_exit (sb_seq2_1 ei0
                      (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3 (sb_seq2_0 eqT (sb_seq1 ecB eb)))))))
                      (hexit_T_pfx bdb (Nat.le_trans hbd (Nat.le_add_left _ _)))⟩
                  · rw [huP, huQ] at hsp; dsimp only at hsp ⊢; rcases hsp with ⟨rfl, hfl, hbd⟩
                    exact ⟨sf1, hfl, sb_weaken (sb_loop_exit (sb_seq2_1 ei0
                      (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3 (sb_seq2_0 eqT (sb_seq1 ecB eb)))))))
                      (hexit_T_pfx bdb (Nat.le_trans hbd (Nat.le_add_left _ _)))⟩
                  · rename_i prP prQ; rcases prP with ⟨_, subC⟩; rcases prQ with ⟨subT, _⟩
                    rw [huP, huQ] at hsp; dsimp only at hsp ⊢
                    cases hsr : subFn (pairPacket dRest (pairPacket subC subT)) with
                    | none =>
                        rw [hsr] at hsp; dsimp only at hsp ⊢; rcases hsp with ⟨rfl, hfl, hbd⟩
                        exact ⟨sf1, hfl, sb_weaken (sb_loop_exit (sb_seq2_1 ei0
                          (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3 (sb_seq2_0 eqT (sb_seq1 ecB eb)))))))
                          (hexit_T_pfx bdb hbd)⟩
                    | some nextRest =>
                        rw [hsr] at hsp; dsimp only at hsp ⊢; rcases hsp with ⟨rfl, hInv1, hdt1, hbd1⟩
                        obtain ⟨sf, hfRes, erec⟩ := ih dLvl nextRest tlC tlTree sf1 hltC (by omega)
                          (by rw [← hT_sum] at hdt; omega) hInv1
                        refine ⟨sf, hfRes, sb_weaken (sb_loop_step (sb_seq2_1 ei0 (sb_seq2_0 e1 (sb_seq2_0 e2
                          (sb_seq2_0 e3 (sb_seq2_0 eqT (sb_seq1 ecB eb)))))) erec) ?_⟩
                        have hstep_m := hstep_T_pfx bdb hbd1
                        have heq_m : (curC.length - tlC.length) * etStepK C₁ D₁ C₂ D₂ argL +
                            ((tlC.length + 1) * etStepK C₁ D₁ C₂ D₂ argL + 2) =
                            (curC.length + 1) * etStepK C₁ D₁ C₂ D₂ argL + 2 := by
                          have hle_m : tlC.length ≤ curC.length := by omega
                          rw [← Nat.add_assoc, ← Nat.add_mul,
                            show curC.length - tlC.length + (tlC.length + 1) = curC.length + 1 by omega]
                        exact Nat.le_trans (Nat.add_le_add_right hstep_m _) (le_of_eq heq_m)
                · have hbT' : (bWord == [true]) = false := beq_false_of_ne hbT
                  simp only [hbT', Bool.false_eq_true, ↓reduceIte] at eqT ⊢
                  have eqF := sb_eqSingleton etBWord false s3'
                  rw [show s3' etBWord = bWord by simp [s3', sbUpd]] at eqF
                  by_cases hbF : bWord = [false]
                  · subst hbF
                    simp only [beq_self_eq_true, ↓reduceIte] at eqF ⊢
                    have ecB := sb_clear etBWord s3'
                    rw [show s3' etBWord = [false] by simp [s3', sbUpd], List.length_singleton] at ecB
                    obtain ⟨qb, sf1, bdb, hsp, eb⟩ := etBranchFalse_spec subFn pSub cSub kSub C₁ D₁ pNeg cNeg kNeg C₂ D₂
                      hBd hCallSub hCallNeg argL dLvl dRest tlC tlTree qTree payC (by omega) (by omega)
                      (by rw [hT_sum]; exact hdt) (by omega)
                    rw [← hs3'_pre] at eb
                    have h_200 : ∀ {x}, x ≤ 200 * (argL + 2) →
                        x ≤ C₁ * 4 ^ D₁ * (argL + 2) ^ D₁ + C₂ * 4 ^ D₂ * (argL + 2) ^ D₂ + 550 * (argL + 2) :=
                      fun hx => Nat.le_trans hx (Nat.le_trans (Nat.mul_le_mul_right _ (by decide))
                        (Nat.le_add_left _ _))
                    have h_c2_200 : ∀ {x}, x ≤ C₂ * 4 ^ D₂ * (argL + 2) ^ D₂ + 200 * (argL + 2) →
                        x ≤ C₁ * 4 ^ D₁ * (argL + 2) ^ D₁ + C₂ * 4 ^ D₂ * (argL + 2) ^ D₂ + 550 * (argL + 2) :=
                      fun hx => Nat.le_trans hx
                        (Nat.add_le_add (Nat.le_add_left _ _) (Nat.mul_le_mul_right _ (by decide)))
                    have h_c2_550 : ∀ {x}, x ≤ C₂ * 4 ^ D₂ * (argL + 2) ^ D₂ + 550 * (argL + 2) →
                        x ≤ C₁ * 4 ^ D₁ * (argL + 2) ^ D₁ + C₂ * 4 ^ D₂ * (argL + 2) ^ D₂ + 550 * (argL + 2) :=
                      fun hx => Nat.le_trans hx (Nat.add_le_add_right (Nat.le_add_left _ _) _)
                    cases huQ : unpackPairProof qTree with
                    | none =>
                        rw [huQ] at hsp; dsimp only at hsp ⊢; rcases hsp with ⟨rfl, hfl, hbd⟩
                        exact ⟨sf1, hfl, sb_weaken (sb_loop_exit (sb_seq2_1 ei0
                          (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3 (sb_seq2_1 eqT (sb_seq2_0 eqF
                            (sb_seq1 ecB eb))))))))
                          (hexit_F_pfx bdb (h_200 hbd))⟩
                    | some prQT =>
                        rcases prQT with ⟨negT, posSlot⟩; rw [huQ] at hsp; dsimp only at hsp ⊢
                        cases hneg : extractNegFn subFn (pairPacket dRest (pairPacket payC negT)) with
                        | none =>
                            rw [hneg] at hsp; dsimp only at hsp ⊢; rcases hsp with ⟨rfl, hfl, hbd⟩
                            exact ⟨sf1, hfl, sb_weaken (sb_loop_exit (sb_seq2_1 ei0
                              (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3 (sb_seq2_1 eqT (sb_seq2_0 eqF
                                (sb_seq1 ecB eb))))))))
                              (hexit_F_pfx bdb (h_c2_200 hbd))⟩
                        | some midRest =>
                            rw [hneg] at hsp; dsimp only at hsp ⊢
                            by_cases hps : posSlot = [false]
                            · subst hps; simp only [beq_self_eq_true, ↓reduceIte] at hsp ⊢
                              rcases hsp with ⟨rfl, hInv1, hdt1, hbd1⟩
                              obtain ⟨sf, hfRes, erec⟩ := ih dLvl midRest tlC tlTree sf1 hltC (by omega)
                                (by rw [← hT_sum] at hdt; omega) hInv1
                              refine ⟨sf, hfRes, sb_weaken (sb_loop_step (sb_seq2_1 ei0 (sb_seq2_0 e1 (sb_seq2_0 e2
                                (sb_seq2_0 e3 (sb_seq2_1 eqT (sb_seq2_0 eqF (sb_seq1 ecB eb))))))) erec) ?_⟩
                              have hstep_m := hstep_F_pfx bdb (h_c2_200 hbd1)
                              have heq_m : (curC.length - tlC.length) * etStepK C₁ D₁ C₂ D₂ argL +
                                  ((tlC.length + 1) * etStepK C₁ D₁ C₂ D₂ argL + 2) =
                                  (curC.length + 1) * etStepK C₁ D₁ C₂ D₂ argL + 2 := by
                                have : tlC.length ≤ curC.length := by omega
                                rw [← Nat.add_assoc, ← Nat.add_mul,
                                  show curC.length - tlC.length + (tlC.length + 1) = curC.length + 1 by omega]
                              exact Nat.le_trans (Nat.add_le_add_right hstep_m _) (le_of_eq heq_m)
                            · have hps' : (posSlot == [false]) = false := beq_false_of_ne hps
                              simp only [hps', Bool.false_eq_true, ↓reduceIte] at hsp ⊢
                              cases huPS : unpackPairProof posSlot with
                              | none =>
                                  rw [huPS] at hsp; dsimp only at hsp ⊢; rcases hsp with ⟨rfl, hfl, hbd⟩
                                  exact ⟨sf1, hfl, sb_weaken (sb_loop_exit (sb_seq2_1 ei0
                                    (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3 (sb_seq2_1 eqT (sb_seq2_0 eqF
                                      (sb_seq1 ecB eb))))))))
                                    (hexit_F_pfx bdb (h_c2_550 hbd))⟩
                              | some prPS =>
                                  rcases prPS with ⟨tag, posPay⟩; rw [huPS] at hsp; dsimp only at hsp ⊢
                                  by_cases htag : tag = [true]
                                  · subst htag; simp only [beq_self_eq_true, ↓reduceIte] at hsp ⊢
                                    cases huPP : unpackPairProof posPay with
                                    | none =>
                                        rw [huPP] at hsp; dsimp only at hsp ⊢; rcases hsp with ⟨rfl, hfl, hbd⟩
                                        exact ⟨sf1, hfl, sb_weaken (sb_loop_exit (sb_seq2_1 ei0
                                          (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3 (sb_seq2_1 eqT (sb_seq2_0 eqF
                                            (sb_seq1 ecB eb))))))))
                                          (hexit_F_pfx bdb (h_c2_550 hbd))⟩
                                    | some prPP =>
                                        rcases prPP with ⟨posW, posCT⟩; rw [huPP] at hsp; dsimp only at hsp ⊢
                                        cases huCT : unpackPairProof posCT with
                                        | none =>
                                            rw [huCT] at hsp; dsimp only at hsp ⊢; rcases hsp with ⟨rfl, hfl, hbd⟩
                                            exact ⟨sf1, hfl, sb_weaken (sb_loop_exit (sb_seq2_1 ei0
                                              (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3 (sb_seq2_1 eqT (sb_seq2_0 eqF
                                                (sb_seq1 ecB eb))))))))
                                              (hexit_F_pfx bdb (h_c2_550 hbd))⟩
                                        | some prCT =>
                                            rcases prCT with ⟨posC, posT⟩; rw [huCT] at hsp; dsimp only at hsp ⊢
                                            cases hsr : subFn (pairPacket midRest (pairPacket posC posT)) with
                                            | none =>
                                                rw [hsr] at hsp; dsimp only at hsp ⊢; rcases hsp with ⟨rfl, hfl, hbd⟩
                                                exact ⟨sf1, hfl, sb_weaken (sb_loop_exit (sb_seq2_1 ei0
                                                  (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3 (sb_seq2_1 eqT
                                                    (sb_seq2_0 eqF (sb_seq1 ecB eb))))))))
                                                  (hexit_F_pfx bdb hbd)⟩
                                            | some finRest =>
                                                rw [hsr] at hsp
                                                dsimp only at hsp ⊢; rcases hsp with ⟨rfl, hInv1, hdt1, hbd1⟩
                                                obtain ⟨sf, hfRes,
                                                  erec⟩ := ih (pairPacket posW dLvl) finRest tlC tlTree sf1 hltC
                                                  (by omega) (by rw [← hT_sum] at hdt; omega) hInv1
                                                refine ⟨sf, hfRes,
                                                  sb_weaken (sb_loop_step (sb_seq2_1 ei0 (sb_seq2_0 e1 (sb_seq2_0 e2
                                                  (sb_seq2_0 e3 (sb_seq2_1 eqT (sb_seq2_0 eqF
                                                    (sb_seq1 ecB eb))))))) erec) ?_⟩
                                                have hstep_m := hstep_F_pfx bdb hbd1
                                                have heq_m : (curC.length - tlC.length) * etStepK C₁ D₁ C₂ D₂ argL +
                                                    ((tlC.length + 1) * etStepK C₁ D₁ C₂ D₂ argL + 2) =
                                                    (curC.length + 1) * etStepK C₁ D₁ C₂ D₂ argL + 2 := by
                                                  have : tlC.length ≤ curC.length := by omega
                                                  rw [← Nat.add_assoc, ← Nat.add_mul,
                                                    show curC.length - tlC.length + (tlC.length + 1) = curC.length +
                                                    1 by omega]
                                                exact Nat.le_trans (Nat.add_le_add_right hstep_m _) (le_of_eq heq_m)
                                  · have htag' : (tag == [true]) = false := beq_false_of_ne htag
                                    simp only [htag', Bool.false_eq_true, ↓reduceIte] at hsp ⊢
                                    rcases hsp with ⟨rfl, hfl, hbd⟩
                                    exact ⟨sf1, hfl, sb_weaken (sb_loop_exit (sb_seq2_1 ei0
                                      (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3 (sb_seq2_1 eqT (sb_seq2_0 eqF
                                        (sb_seq1 ecB eb))))))))
                                      (hexit_F_pfx bdb (h_c2_550 hbd))⟩
                  · have hbF' : (bWord == [false]) = false := beq_false_of_ne hbF
                    simp only [hbF', Bool.false_eq_true, ↓reduceIte] at eqF ⊢
                    have ep := sb_push etFail true s3'
                    rw [show s3' etFail = [] by
                      simp [s3', s2', s1', sbUpd,
                        et_clean hInv (r := etFail) (by decide) (by decide) (by decide) (by decide)]] at ep
                    refine ⟨sbUpd s3' etFail [true], by simp [sbUpd], sb_weaken (sb_loop_exit (sb_seq2_1 ei0
                      (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3 (sb_seq2_1 eqT (sb_seq2_1 eqF
                        (sb_seq1 ep (sb_ret (0 : Fin 2) _))))))))) (by omega)⟩
      · simp only [hC_is, Bool.false_eq_true, ↓reduceDIte]
        have ei1 := sb_isNil etCert sa; rw [hInv.2.2.2.1] at ei1
        by_cases hCnil : curC = []
        · subst hCnil
          have ei2 := sb_isNil etTree sa; rw [hInv.2.2.2.2.1] at ei2
          by_cases hTnil : curT = []
          · subst hTnil
            simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
            refine ⟨sa, ⟨et_clean hInv (by decide) (by decide) (by decide) (by decide),
              et_clean hInv (by decide) (by decide) (by decide) (by decide),
              dLvl, dRest, rfl, hInv.2.1, hInv.2.2.1,
                et_clean hInv (by decide) (by decide) (by decide) (by decide)⟩, ?_⟩
            exact sb_weaken (sb_loop_exit (sb_seq2_0 ei1 (sb_seq2_0 ei2 (sb_ret (0 : Fin 2) sa))))
              (by simp only [List.length_nil, Nat.zero_add, Nat.one_mul]; omega)
          · have hTne : (curT == []) = false := by simp [hTnil]
            simp only [beq_self_eq_true, hTne, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
            rw [hTne] at ei2
            have ep := sb_push etFail true sa
            rw [et_clean hInv (by decide) (by decide) (by decide) (by decide)] at ep
            refine ⟨sbUpd sa etFail [true], by simp [sbUpd], ?_⟩
            exact sb_weaken (sb_loop_exit (sb_seq2_0 ei1 (sb_seq2_1 ei2 (sb_seq1 ep (sb_ret (0 : Fin 2) _)))))
              (by simp only [List.length_nil, Nat.zero_add, Nat.one_mul]; omega)
        · have hCne : (curC == []) = false := by simp [hCnil]
          rw [hCne] at ei1; simp only [hCne, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨s1, e1, _, h1n⟩ := sb_unpackPairTotal (k := 37) (pkt := etCert) (rU := etHdC)
            (rV := etTlC) (rScr := etScr) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) sa
            (et_clean hInv (by decide) (by decide) (by decide) (by decide))
            (et_clean hInv (by decide) (by decide) (by decide) (by decide))
            (et_clean hInv (by decide) (by decide) (by decide) (by decide))
          have hnone : unpackPairProof curC = none := Option.not_isSome_iff_eq_none.mp hC_is
          rw [hInv.2.2.2.1, hnone] at e1 h1n; rw [h1n rfl] at e1
          let s1' := sbUpd sa etCert []
          have ep := sb_push etFail true s1'
          rw [show s1' etFail = [] by
            simp [s1', et_clean hInv (r := etFail) (by decide) (by decide) (by decide) (by decide)]] at ep
          refine ⟨sbUpd s1' etFail [true], by simp [sbUpd], ?_⟩
          exact sb_weaken (sb_loop_exit (sb_seq2_1 ei1 (sb_seq2_1 e1 (sb_seq1 ep (sb_ret (0 : Fin 2) _))))) (by omega)

private theorem compileExtractTreeStep
    (subFn : Word → Option Word) (pSub : BinaryMachine.Program) (cSub kSub : Nat)
    (hSub : IsWordOracleProg subFn pSub cSub kSub 1 1)
    (hBd : SubResBounded subFn)
    (pNeg : BinaryMachine.Program) (cNeg kNeg : Nat)
    (hNeg : IsWordOracleProg (extractNegFn subFn) pNeg cNeg kNeg 1 1) :
    ∃ p c kB, IsWordOracleProg (fun arg =>
      match unpackPairProof arg with
      | some (dSEnc, ct) =>
          match unpackPairProof ct with
          | some (curCert, curTree) =>
              match unpackPairProof dSEnc with
              | some (dLvl, dRestEnc) =>
                  extractTreeListWord subFn dLvl dRestEnc curCert curTree
              | none => none
          | none => none
      | none => none) p c kB 1 1 := by
  let stepFn : Word → Option Word := fun arg =>
    match unpackPairProof arg with
    | some (dSEnc, ct) =>
        match unpackPairProof ct with
        | some (curCert, curTree) =>
            match unpackPairProof dSEnc with
            | some (dLvl, dRestEnc) =>
                extractTreeListWord subFn dLvl dRestEnc curCert curTree
            | none => none
        | none => none
    | none => none
  obtain ⟨C₁, D₁, hCallSub⟩ := sb_callWordFn 25 subFn pSub cSub kSub 1 1 hSub
    (rArg := etSubArg) (rOut := etNext) (rIdx := etIdx) (rTmp := etTmp) (rCall := etCall)
    (rScr := etScr) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨C₂, D₂, hCallNeg⟩ := sb_callWordFn 25 (extractNegFn subFn) pNeg cNeg kNeg 1 1 hNeg
    (rArg := etSubArg) (rOut := etNext) (rIdx := etIdx) (rTmp := etTmp) (rCall := etCall)
    (rScr := etScr) (by decide) (by decide) (by decide) (by decide)
  let Dtot := max (max D₁ D₂) 1 + 1
  let Ctot := C₁ * 4 ^ D₁ + C₂ * 4 ^ D₂ + 900
  have hB : ∀ arg : Word, ∃ st',
      SB (extractTreeRootSB pSub cSub kSub pNeg cNeg kNeg)
        (fun i : Fin 37 => if i.val = 12 then arg else [])
        (if (stepFn arg).isSome then 0 else 1) st'
        (Ctot * (arg.length + 2) ^ Dtot) ∧
      (∀ w, stepFn arg = some w → st' ⟨13, by omega⟩ = w) := by
    intro arg
    let M := arg.length + 2
    have hM1 : 1 ≤ M := by dsimp [M]; omega
    have hMD : M ≤ M ^ Dtot := by
      simpa using Nat.pow_le_pow_right hM1 (show 1 ≤ Dtot by dsimp [Dtot]; omega)
    have h1D : 1 ≤ M ^ Dtot := Nat.one_le_pow _ _ hM1
    let st0 : SBState 37 := fun i => if i.val = 12 then arg else []
    obtain ⟨s1, e1, h1s, _⟩ := sb_unpackPairTotal (k := 37) (pkt := etArg) (rU := etD)
      (rV := etCT) (rScr := etScr) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) st0 rfl rfl rfl
    change SB _ st0 _ s1 _ at e1
    cases hu1 : unpackPairProof arg with
    | none =>
        rw [show st0 etArg = arg from rfl, hu1] at e1
        refine ⟨s1, ?_, fun w hw => by simp [stepFn, hu1] at hw⟩
        have hc : 20 * arg.length + 30 + 1 ≤ Ctot * M ^ Dtot := by
          have : 20 * M ≤ Ctot * M ^ Dtot := Nat.mul_le_mul (by dsimp [Ctot]; omega) hMD
          dsimp only [M] at this ⊢; omega
        rw [show (if (stepFn arg).isSome = true then (0 : Fin 2) else 1) = 1 by simp [stepFn, hu1]]
        exact sb_weaken (sb_seq2_1 e1 (sb_ret (1 : Fin 2) s1)) (by dsimp [M] at hc; exact hc)
    | some pr1 =>
        rcases pr1 with ⟨dSEnc, ct⟩
        have heq1 := unpackPairProof_eq_pair' hu1
        have hlen1 : dSEnc.length + ct.length ≤ arg.length := by rw [heq1, pairPacket_length]; omega
        rw [show st0 etArg = arg from rfl, hu1] at e1
        rw [h1s dSEnc ct hu1] at e1
        let s1' := sbUpd (sbUpd (sbUpd st0 etArg []) etD dSEnc) etCT ct
        obtain ⟨s2, e2, h2s, _⟩ := sb_unpackPairTotal (k := 37) (pkt := etCT) (rU := etCert)
          (rV := etTree) (rScr := etScr) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) s1'
          (by simp [s1', sbUpd, st0]) (by simp [s1', sbUpd, st0]) (by simp [s1', sbUpd, st0])
        rw [show s1' etCT = ct by simp [s1']] at e2 h2s
        cases hu2 : unpackPairProof ct with
        | none =>
            rw [hu2] at e2
            refine ⟨s2, ?_, fun w hw => by simp [stepFn, hu1, hu2] at hw⟩
            have hc : 20 * arg.length + 30 + (20 * ct.length + 30 + 1) ≤ Ctot * M ^ Dtot := by
              have : 60 * M ≤ Ctot * M ^ Dtot := Nat.mul_le_mul (by dsimp [Ctot]; omega) hMD
              dsimp only [M] at this ⊢; omega
            rw [show (if (stepFn arg).isSome = true then (0 : Fin 2) else 1) = 1 by simp [stepFn, hu1, hu2]]
            exact sb_weaken (sb_seq2_0 e1 (sb_seq2_1 e2 (sb_ret (1 : Fin 2) s2))) (by dsimp [M] at hc; exact hc)
        | some pr2 =>
            rcases pr2 with ⟨curCert, curTree⟩
            have heq2 := unpackPairProof_eq_pair' hu2
            have hlen2 : curCert.length + curTree.length ≤ ct.length := by rw [heq2, pairPacket_length]; omega
            rw [hu2] at e2; rw [h2s curCert curTree hu2] at e2
            let s2' := sbUpd (sbUpd (sbUpd s1' etCT []) etCert curCert) etTree curTree
            obtain ⟨s3, e3, h3s, _⟩ := sb_unpackPairTotal (k := 37) (pkt := etD) (rU := etDLvl)
              (rV := etDRest) (rScr := etScr) (by decide) (by decide) (by decide) (by decide)
              (by decide) (by decide) s2'
              (by simp [s2', s1', sbUpd, st0]) (by simp [s2', s1', sbUpd, st0]) (by simp [s2', s1', sbUpd, st0])
            rw [show s2' etD = dSEnc by simp [s2', s1', sbUpd]] at e3 h3s
            cases hu3 : unpackPairProof dSEnc with
            | none =>
                rw [hu3] at e3
                refine ⟨s3, ?_, fun w hw => by simp [stepFn, hu1, hu2, hu3] at hw⟩
                have hc : 20 * arg.length + 30 + (20 * ct.length + 30 + (20 * dSEnc.length + 30 + 1)) ≤
                    Ctot * M ^ Dtot := by
                  have : 100 * M ≤ Ctot * M ^ Dtot := Nat.mul_le_mul (by dsimp [Ctot]; omega) hMD
                  dsimp only [M] at this ⊢; omega
                rw [show (if (stepFn arg).isSome = true then (0 : Fin 2) else 1) = 1 by
                  simp [stepFn, hu1, hu2, hu3]]
                exact sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_1 e3 (sb_ret (1 : Fin 2) s3))))
                  (by dsimp [M] at hc; exact hc)
            | some pr3 =>
                rcases pr3 with ⟨dLvl, dRest⟩
                have heq3 := unpackPairProof_eq_pair' hu3
                rw [hu3] at e3; rw [h3s dLvl dRest hu3] at e3
                let s3' := sbUpd (sbUpd (sbUpd s2' etD []) etDLvl dLvl) etDRest dRest
                have hs3'_eq : s3' = fun r : Fin 37 =>
                    if r = etDLvl then dLvl else if r = etDRest then dRest
                    else if r = etCert then curCert else if r = etTree then curTree else [] := by
                  funext r
                  by_cases r1 : r = etDRest; · subst r1; simp [s3', etDRest, etDLvl]
                  by_cases r2 : r = etDLvl; · subst r2; simp [s3', sbUpd, etDLvl, etDRest]
                  by_cases r3 : r = etD; · subst r3; simp [s3', sbUpd, etD, etDLvl, etDRest, etCert, etTree]
                  by_cases r4 : r = etTree; · subst r4; simp [s3', s2', sbUpd, etD, etTree, etDLvl, etDRest, etCert]
                  by_cases r5 : r = etCert; · subst r5; simp [s3', s2', sbUpd, etD, etCert, etDLvl, etDRest, etTree]
                  by_cases r6 : r = etCT; · subst r6; simp [s3', s2', sbUpd, etD, etCT, etDLvl, etDRest, etCert, etTree]
                  by_cases r7 : r = etArg
                  · subst r7
                    simp [s3', s2', s1', sbUpd, st0, etD, etCT, etArg, etDLvl, etDRest, etCert, etTree]
                  simp [s3', s2', s1', sbUpd, st0, r1, r2, r3, r4, r5, r6, r7,
                    show r.val ≠ 12 from fun h => r7 (Fin.ext h)]
                obtain ⟨sf, hfRes, eloop⟩ := extractTreeList_loop_spec subFn pSub cSub kSub C₁ D₁
                  pNeg cNeg kNeg C₂ D₂ hBd hCallSub hCallNeg arg.length curCert.length dLvl dRest curCert curTree
                  s3' le_rfl (by omega) (by rw [← heq3]; omega) (etInv_of_fn hs3'_eq)
                have hloop_bd : (curCert.length + 1) * etStepK C₁ D₁ C₂ D₂ arg.length ≤
                    (C₁ * 4 ^ D₁ + C₂ * 4 ^ D₂ + 750) * M ^ Dtot := by
                  have hc1 : curCert.length + 1 ≤ M := by dsimp [M]; omega
                  have hD1 : M ^ D₁ ≤ M ^ (max (max D₁ D₂) 1) :=
                    Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_max_left _ _))
                  have hD2 : M ^ D₂ ≤ M ^ (max (max D₁ D₂) 1) :=
                    Nat.pow_le_pow_right hM1 (le_trans (le_max_right _ _) (le_max_left _ _))
                  have hD0 : M ≤ M ^ (max (max D₁ D₂) 1) := by
                    simpa using Nat.pow_le_pow_right hM1 (le_max_right (max D₁ D₂) 1)
                  have hsk : etStepK C₁ D₁ C₂ D₂ arg.length ≤
                      (C₁ * 4 ^ D₁ + C₂ * 4 ^ D₂ + 750) * M ^ (max (max D₁ D₂) 1) := by
                    change C₁ * 4 ^ D₁ * M ^ D₁ + C₂ * 4 ^ D₂ * M ^ D₂ + 750 * M ≤ _
                    calc C₁ * 4 ^ D₁ * M ^ D₁ + C₂ * 4 ^ D₂ * M ^ D₂ + 750 * M
                        ≤ C₁ * 4 ^ D₁ * M ^ (max (max D₁ D₂) 1) + C₂ * 4 ^ D₂ * M ^ (max (max D₁ D₂) 1) +
                            750 * M ^ (max (max D₁ D₂) 1) :=
                          Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hD1) (Nat.mul_le_mul_left _ hD2))
                            (Nat.mul_le_mul_left _ hD0)
                      _ = (C₁ * 4 ^ D₁ + C₂ * 4 ^ D₂ + 750) * M ^ (max (max D₁ D₂) 1) := by ring
                  have hmul := Nat.mul_le_mul hc1 hsk
                  have heq_pow : M * M ^ (max (max D₁ D₂) 1) = M ^ Dtot := by
                    dsimp [Dtot]; rw [Nat.pow_succ, Nat.mul_comm]
                  calc (curCert.length + 1) * etStepK C₁ D₁ C₂ D₂ arg.length
                      ≤ M * ((C₁ * 4 ^ D₁ + C₂ * 4 ^ D₂ + 750) * M ^ (max (max D₁ D₂) 1)) := hmul
                    _ = (C₁ * 4 ^ D₁ + C₂ * 4 ^ D₂ + 750) * (M * M ^ (max (max D₁ D₂) 1)) := by ring
                    _ = (C₁ * 4 ^ D₁ + C₂ * 4 ^ D₂ + 750) * M ^ Dtot := by rw [heq_pow]
                cases hres : extractTreeListWord subFn dLvl dRest curCert curTree with
                | none =>
                    rw [hres] at hfRes
                    have epop := sb_ifPop_true
                      (B0 := sbSeq1 (sbPackPair 37 etDLvl etDRest etOut etScr) (sbRet (0 : Fin 2)))
                      (Bf := sbRet (1 : Fin 2)) hfRes (sb_ret (1 : Fin 2) (sbUpd sf etFail []))
                    refine ⟨sbUpd sf etFail [], ?_, fun w hw => by simp [stepFn, hu1, hu2, hu3, hres] at hw⟩
                    have hc : 20 * arg.length + 30 + (20 * ct.length + 30 + (20 * dSEnc.length + 30 +
                        ((curCert.length + 1) * etStepK C₁ D₁ C₂ D₂ arg.length + 2 + (1 + 1)))) ≤
                        Ctot * (arg.length + 2) ^ Dtot := by
                      have hC : Ctot * M ^ Dtot = (C₁ * 4 ^ D₁ + C₂ * 4 ^ D₂ + 750) * M ^ Dtot + 150 * M ^ Dtot := by
                        dsimp [Ctot]; ring
                      dsimp only [M] at hC hMD h1D hloop_bd; omega
                    rw [show (if (stepFn arg).isSome = true then (0 : Fin 2) else 1) = 1 by
                      simp [stepFn, hu1, hu2, hu3, hres]]
                    exact sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3 (sb_seq1 eloop epop)))) hc
                | some res =>
                    rw [hres] at hfRes
                    obtain ⟨hfO, hfSc, dL', dR', rfl, hfDL, hfDR, hfFl⟩ := hfRes
                    have epk := sb_packPair (k := 37) (u := etDLvl) (r_v := etDRest) (out := etOut)
                      (scr := etScr) (by decide) (by decide) (by decide) (by decide) (by decide) sf hfSc
                    rw [hfDL, hfDR, hfO, List.append_nil] at epk
                    have hres_bd := extractTreeListWord_len_le hBd curCert curTree dLvl dRest
                      (pairPacket dL' dR') hres
                    rw [← heq3] at hres_bd
                    have hdl_dr : dL'.length + dR'.length ≤ arg.length := by
                      rw [pairPacket_length] at hres_bd; omega
                    refine ⟨sbUpd sf etOut (pairProof dL' dR'), ?_, fun w hw => by
                      simp only [stepFn, hu1, hu2, hu3, hres, Option.some.injEq] at hw
                      subst hw; simp [sbUpd, etOut, pairPacket]⟩
                    have hc : 20 * arg.length + 30 + (20 * ct.length + 30 + (20 * dSEnc.length + 30 +
                        ((curCert.length + 1) * etStepK C₁ D₁ C₂ D₂ arg.length + 2 +
                          (1 + (14 * dL'.length + 7 * dR'.length + 20 + 1))))) ≤
                        Ctot * (arg.length + 2) ^ Dtot := by
                      have hC : Ctot * M ^ Dtot = (C₁ * 4 ^ D₁ + C₂ * 4 ^ D₂ + 750) * M ^ Dtot + 150 * M ^ Dtot := by
                        dsimp [Ctot]; ring
                      dsimp only [M] at hC hMD h1D hloop_bd; omega
                    rw [show (if (stepFn arg).isSome = true then (0 : Fin 2) else 1) = 0 by
                      simp [stepFn, hu1, hu2, hu3, hres]]
                    exact sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3 (sb_seq1 eloop
                      (sb_ifPop_empty hfFl (sb_seq1 epk (sb_ret (0 : Fin 2) _))))))) hc
  exact compileWordFn 22 stepFn (extractTreeRootSB pSub cSub kSub pNeg cNeg kNeg) Ctot Dtot 1 1 hB
    (fun arg w hw => by
      cases hu1 : unpackPairProof arg with
      | none => simp [stepFn, hu1] at hw
      | some pr1 =>
          rcases pr1 with ⟨dSEnc, ct⟩
          cases hu2 : unpackPairProof ct with
          | none => simp [stepFn, hu1, hu2] at hw
          | some pr2 =>
              rcases pr2 with ⟨curCert, curTree⟩
              cases hu3 : unpackPairProof dSEnc with
              | none => simp [stepFn, hu1, hu2, hu3] at hw
              | some pr3 =>
                  rcases pr3 with ⟨dLvl, dRest⟩
                  simp only [stepFn, hu1, hu2, hu3] at hw
                  have h1 := unpackPairProof_eq_pair' hu1
                  have h2 := unpackPairProof_eq_pair' hu2
                  have h3 := unpackPairProof_eq_pair' hu3
                  have hbd := extractTreeListWord_len_le hBd curCert curTree dLvl dRest w hw
                  rw [← h3] at hbd
                  rw [h1, pairPacket_length, h2, pairPacket_length, Nat.pow_one]
                  omega)

/-- Compiles `extractTreeSFn tower` (and hence `extractTreeS tower`) to a polynomial-time
word oracle `BinaryMachine.Program` for every tower `tower`. -/
theorem compileExtractTreeS :
    ∀ tower : List OUPTowerLevel, ∃ p c kB, IsWordOracleProg (extractTreeSFn tower) p c kB 1 1
  | [] => compileExtractTreeS_nil
  | _ :: rest => by
      obtain ⟨pSub, cSub, kSub, hSub⟩ := compileExtractTreeS rest
      obtain ⟨pNeg, cNeg, kNeg, hNeg⟩ := compileExtractNegFn (extractTreeSFn rest) pSub cSub kSub hSub
        (extractTreeSFn_subResBounded rest)
      exact compileExtractTreeStep (extractTreeSFn rest) pSub cSub kSub hSub
        (extractTreeSFn_subResBounded rest) pNeg cNeg kNeg hNeg

end TreeExtractCompiler

end PNP.UniformOUHLooseTreeExtract

