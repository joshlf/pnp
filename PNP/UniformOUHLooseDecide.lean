import PNP.UniformOUHLooseMain

/-!
# Loose `prOUH` Tower Decision Compiler and `TR26-352` Theorem 5.1

This module extends `PNP.UniformOUHLooseMain` with the remaining loose `OptP`
simulation compiler and the first main collapse theorem of Edward A. Hirsch
(*A note on input-oblivious unambiguous hierarchies*, `ECCC TR26-352`, Nov 22, 2026):

1. `compileOptDecideTower`: compiles `optDecideTowerFn` (wrapped over `unpackPairProof`)
   into a clocked `BinaryMachine.Program`.
2. `inBM_P_prOUH_implies_inBM_P_OptP` and **`thm_5_1_prouh_subset_ogtd_np`**:
   combines `compileOptVerifyTower`, `compileOptDecideTower`, `verifyTowerRounds_allFalse`,
   `optVerifyTower_lexMax_sound`, and `cor_3_2_ogtd_np_eq_p_optp` to establish
   `P^{prOUH} ⊆ OGTD[NP]`.
-/

namespace PNP.UniformOUHLooseDecide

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
open PNP.UniformOUHLooseOptPSound
open PNP.UniformOUHLooseCollapse
open PNP.UniformOUHLooseEvaluators
open PNP.UniformOUHLooseTreeExtract
open PNP.UniformOUHLooseEvalTrees
open PNP.UniformOUHLooseCertStep
open PNP.UniformOUHLooseCertCompile
open PNP.UniformOUHLooseMain

section CompileOptDecideTowerAndThm51

private def vtBuildExtractArg (rC rT : Fin 46) : StackBlock 46 1 :=
  sbSeq1 (sbPackPair 46 rC rT vtCT vtScr)
    (sbSeq1 (sbPackPair 46 vtD vtCT vtArg vtScr)
      (sbSeq1 (sbClear 46 vtCT)
        (sbSeq1 (sbClear 46 vtD)
          (sbSeq1 (sbClear 46 rC) (sbClear 46 rT)))))

private lemma vtBuildExtractArg_spec {rC rT : Fin 46}
    (h1 : rC = vtC1 ∨ rC = vtC2) (h2 : rT = vtT1 ∨ rT = vtT2)
    (st : SBState 46) (dEnc cert tree : Word)
    (hD : st vtD = dEnc) (hC : st rC = cert) (hT : st rT = tree)
    (hCT : st vtCT = []) (hArg : st vtArg = []) (hScr : st vtScr = []) :
    ∃ st', SB (vtBuildExtractArg rC rT) st 0 st'
      (40 * (dEnc.length + cert.length + tree.length + 2)) ∧
      st' vtArg = pairPacket dEnc (pairPacket cert tree) ∧
      st' vtD = [] ∧ st' rC = [] ∧ st' rT = [] ∧ st' vtCT = [] ∧ st' vtScr = [] ∧
      ∀ r : Fin 46, r ≠ vtD → r ≠ rC → r ≠ rT → r ≠ vtCT → r ≠ vtArg → st' r = st r := by
  have hrc : rC ≠ vtCT ∧ rC ≠ vtScr ∧ rC ≠ vtD ∧ rC ≠ vtArg := by
    rcases h1 with rfl | rfl <;> exact ⟨by decide, by decide, by decide, by decide⟩
  have hrt : rT ≠ vtCT ∧ rT ≠ vtScr ∧ rT ≠ vtD ∧ rT ≠ vtArg := by
    rcases h2 with rfl | rfl <;> exact ⟨by decide, by decide, by decide, by decide⟩
  have hrct : rC ≠ rT := by rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> decide
  have e1 := sb_packPair hrc.1 hrc.2.1 hrt.1 hrt.2.1 (by decide) st hScr
  rw [hC, hT, hCT, List.append_nil] at e1
  let s1 := sbUpd st vtCT (pairPacket cert tree)
  have e2 := sb_packPair (k := 46) (u := vtD) (r_v := vtCT) (out := vtArg) (scr := vtScr)
    (by decide) (by decide) (by decide) (by decide) (by decide) s1
    (by dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide), hScr])
  have hs1_d : s1 vtD = dEnc := by dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide), hD]
  have hs1_ct : s1 vtCT = pairPacket cert tree := by dsimp [s1]; rw [sbUpd_self]
  have hs1_arg : s1 vtArg = [] := by dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide), hArg]
  rw [hs1_d, hs1_ct, hs1_arg, List.append_nil] at e2
  let s2 := sbUpd s1 vtArg (pairPacket dEnc (pairPacket cert tree))
  have c1 := sb_clear vtCT s2
  let sc1 := sbUpd s2 vtCT []
  have c2 := sb_clear vtD sc1
  let sc2 := sbUpd sc1 vtD []
  have c3 := sb_clear rC sc2
  let sc3 := sbUpd sc2 rC []
  have c4 := sb_clear rT sc3
  let sc4 := sbUpd sc3 rT []
  have hlen1 : (s2 vtCT).length = (pairPacket cert tree).length := by
    dsimp [s2]; rw [sbUpd_val_ne _ _ (by decide), hs1_ct]
  have hlen2 : (sc1 vtD).length = dEnc.length := by
    dsimp [sc1, s2]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hs1_d]
  have hlen3 : (sc2 rC).length = cert.length := by
    dsimp [sc2, sc1, s2, s1]
    rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrc.2.2.1), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrc.1),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrc.2.2.2), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrc.1), hC]
  have hlen4 : (sc3 rT).length = tree.length := by
    dsimp [sc3, sc2, sc1, s2, s1]
    rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrct.symm),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrt.2.2.1), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrt.1),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrt.2.2.2), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrt.1), hT]
  have hkeep : ∀ r : Fin 46, r ≠ vtD → r ≠ rC → r ≠ rT → r ≠ vtCT → r ≠ vtArg → sc4 r = st r := by
    intro r ha hb hc hd he
    dsimp [sc4, sc3, sc2, sc1, s2, s1]
    rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hc), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hb),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne ha), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hd),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne he), sbUpd_val_ne _ _ (Fin.val_ne_of_ne hd)]
  refine ⟨sc4, sb_weaken (sb_seq1 e1 (sb_seq1 e2 (sb_seq1 c1 (sb_seq1 c2 (sb_seq1 c3 c4))))) ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, hkeep⟩
  · rw [hlen1, hlen2, hlen3, hlen4]; simp only [pairPacket_length]; omega
  · dsimp [sc4, sc3, sc2, sc1, s2]
    rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrt.2.2.2.symm),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrc.2.2.2.symm), sbUpd_val_ne _ _ (by decide),
      sbUpd_val_ne _ _ (by decide), sbUpd_self]
  · dsimp [sc4, sc3, sc2]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrt.2.2.1.symm),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrc.2.2.1.symm), sbUpd_self]
  · dsimp [sc4, sc3]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrct), sbUpd_self]
  · dsimp [sc4]; rw [sbUpd_self]
  · dsimp [sc4, sc3, sc2, sc1]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrt.1.symm),
      sbUpd_val_ne _ _ (Fin.val_ne_of_ne hrc.1.symm), sbUpd_val_ne _ _ (by decide), sbUpd_self]
  · rw [hkeep vtScr (by decide) hrc.2.1.symm hrt.2.1.symm (by decide) (by decide), hScr]

private def vtRunExtractRoundStep (pX : BinaryMachine.Program) (cX kX : Nat)
    (pZ : BinaryMachine.Program) (cZ kZ towerLen : Nat) : StackBlock 46 2 :=
  let callX := sbCallWordFn 34 pX cX kX vtArg vtOut vtIdx vtWTmp vtWCall vtScr
  let callZ := sbCallWordFn 34 pZ cZ kZ vtArg vtOut vtIdx vtWTmp vtWCall vtScr
  let onTrue : StackBlock 46 2 :=
    sbSeq1 vtMoveClearArg
      (sbSeq1 (vtBuildExtractArg vtC2 vtT2)
        (sbSeq2 callX
          (sbSeq1 vtPrepZipArg
            (sbSeq2 callZ (sbSeq1 vtFinishZip (sbRet 1)) (sbRet 0)))
          (sbSeq1 (sbClear 46 vtArg) (sbRet 0))))
  let checkRem : StackBlock 46 2 :=
    sbIfPop vtRem (sbRet 0) (sbRet 0)
      (sbSeq2 (vtUnpackSlot false false)
        (sbSeq1 (sbPushWord 46 vtD (encTowerS (List.replicate towerLen [])))
          (sbSeq1 (vtBuildExtractArg vtC1 vtT1)
            (sbSeq2 callX onTrue (sbSeq1 (sbClear 46 vtArg) (sbRet 0)))))
        (sbRet 0))
  sbIfPop vtRCtr (sbRet 0) (sbRet 0) checkRem

private def vtDecideMain (pX : BinaryMachine.Program) (cX kX : Nat)
    (pZ : BinaryMachine.Program) (cZ kZ : Nat)
    (pD : BinaryMachine.Program) (cD kD : Nat)
    (cR kR cSlot kSlot towerLen : Nat) : StackBlock 46 2 :=
  sbSeq2 (sbUnpackPairTotal 46 vtZ vtOut vtRem vtScr)
    (sbSeq1 (sbMoveWord 46 vtOut vtZ vtScr)
      (sbSeq1 (sbPolyP 46 cR kR 1 vtZ vtRCtr vtBase vtPow vtScr vtScr2)
        (sbSeq1 (sbPolyP 46 cSlot kSlot 1 vtZ vtSlotW vtBase vtPow vtScr vtScr2)
          (sbSeq1 (sbPushWord 46 vtS (encTowerS (List.replicate towerLen [])))
            (sbSeq1 (.loop (vtRunExtractRoundStep pX cX kX pZ cZ kZ towerLen))
              (sbSeq1 (sbPackPair 46 vtZ vtS vtArg vtScr)
                (sbSeq3 (sbRunClockedBM pD cD kD 34 vtArg) (sbRet 1) (sbRet 0) (sbRet 0))))))))
    (sbRet 0)

/-- Inductive loop invariant for `vtRunExtractRoundStep` over `R` rounds inside `compileOptDecideTower`. -/
private lemma vtExtractLoop_spec (tower : List OUPTowerLevel)
    (pX : BinaryMachine.Program) (cX kX CX DX : Nat)
    (hCallX : ∀ st : SBState (34 + 12), (∀ r : Fin (34 + 12), r.val < 12 → st r = []) →
      st vtOut = [] → st vtIdx = [] → st vtWTmp = [] → st vtWCall = [] → st vtScr = [] →
      match extractTreeSFn tower (st vtArg) with
      | none => SB (sbCallWordFn 34 pX cX kX vtArg vtOut vtIdx vtWTmp vtWCall vtScr) st 1 st
          (CX * ((st vtArg).length + 2) ^ DX)
      | some w => SB (sbCallWordFn 34 pX cX kX vtArg vtOut vtIdx vtWTmp vtWCall vtScr) st 0
          (sbUpd st vtOut w) (CX * ((st vtArg).length + 2) ^ DX))
    (pZ : BinaryMachine.Program) (cZ kZ CZ DZ : Nat)
    (hCallZ : ∀ st : SBState (34 + 12), (∀ r : Fin (34 + 12), r.val < 12 → st r = []) →
      st vtOut = [] → st vtIdx = [] → st vtWTmp = [] → st vtWCall = [] → st vtScr = [] →
      match zipAppendTowerFn tower.length (st vtArg) with
      | none => SB (sbCallWordFn 34 pZ cZ kZ vtArg vtOut vtIdx vtWTmp vtWCall vtScr) st 1 st
          (CZ * ((st vtArg).length + 2) ^ DZ)
      | some w => SB (sbCallWordFn 34 pZ cZ kZ vtArg vtOut vtIdx vtWTmp vtWCall vtScr) st 0
          (sbUpd st vtOut w) (CZ * ((st vtArg).length + 2) ^ DZ))
    (cR kR cSlot kSlot : Nat) (x a : Word) :
    let n := x.length
    let R := cR * (n + 1) ^ kR
    let slotW := cSlot * (n + 1) ^ kSlot
    let M := (pairPacket x a).length + 2
    let cCap : Nat := 10 * (cR + 1) * (2 * tower.length + cSlot + 10) + 50
    let kCap : Nat := kR + kSlot + 1
    let cArgMax : Nat := 50 * cCap + 60
    let D_step : Nat := max (max DX DZ) 1 * max kCap 1
    let C_step : Nat := (2 * CX + CZ) * cArgMax ^ max DX DZ + 2000 * cArgMax + 500
    ∀ (r : Nat) (Slist : List Word) (rem : Word) (sa : SBState 46),
      r ≤ R → Slist.length = tower.length → rem.length ≤ a.length →
      (encTowerS Slist).length ≤ (R - r + 1) * (2 * tower.length + slotW) →
      VTClean x (encTowerS Slist) rem (List.replicate r true) (List.replicate slotW true) sa →
      ∃ sf, SB (.loop (vtRunExtractRoundStep pX cX kX pZ cZ kZ tower.length)) sa 0 sf
          ((r + 1) * (C_step * M ^ D_step) + 2) ∧
        sf vtZ = x ∧
        sf vtS = encTowerS (extractRoundsS tower slotW r Slist rem) ∧
        (extractRoundsS tower slotW r Slist rem).length = tower.length ∧
        (encTowerS (extractRoundsS tower slotW r Slist rem)).length ≤
          (R + 1) * (2 * tower.length + slotW) ∧
        (∀ r' : Fin 46, r'.val < 12 → sf r' = []) ∧
        sf vtArg = [] ∧ sf vtScr = [] := by
  intro n R slotW M cCap kCap cArgMax D_step C_step r
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  have hnM : n + 1 ≤ M := by dsimp [M, n]; simp only [pairPacket_length]; omega
  have hM_tw : 2 * tower.length ≤ cCap * M ^ kCap := by
    have h1K : 1 ≤ M ^ kCap := Nat.one_le_pow _ _ hM1
    have hcR1 : 1 ≤ cR + 1 := Nat.succ_pos cR
    have hc : 2 * tower.length ≤ cCap := by dsimp [cCap]; nlinarith only [hcR1]
    nlinarith only [hc, h1K]
  have hM_sw : slotW ≤ cCap * (n + 1) ^ kCap := by
    have h1 : (n + 1) ^ kSlot ≤ (n + 1) ^ kCap :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (by dsimp [kCap]; omega)
    have hcR1 : 1 ≤ cR + 1 := Nat.succ_pos cR
    have h2 : cSlot ≤ cCap := by dsimp [cCap]; nlinarith only [hcR1]
    exact Nat.mul_le_mul h2 h1
  have hxM : x.length ≤ cCap * M ^ kCap := by
    have h1K : 1 ≤ M ^ kCap := Nat.one_le_pow _ _ hM1
    have hlin : M ≤ M ^ kCap :=
      calc M = M ^ 1 := (Nat.pow_one M).symm
        _ ≤ M ^ kCap := Nat.pow_le_pow_right hM1 (by dsimp [kCap]; omega)
    have hc : 1 ≤ cCap := by dsimp [cCap]; omega
    nlinarith only [hnM, hlin, hc, h1K]
  have hW_M : slotW ≤ cCap * M ^ kCap :=
    le_trans hM_sw (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnM _))
  have hR_cap : (R + 1) * (2 * tower.length + slotW) ≤ cCap * M ^ kCap := by
    have hR1 : R + 1 ≤ (cR + 1) * (n + 1) ^ kR := by
      have : 1 ≤ (n + 1) ^ kR := Nat.one_le_pow _ _ (Nat.succ_pos n)
      have hadd : (cR + 1) * (n + 1) ^ kR = cR * (n + 1) ^ kR + (n + 1) ^ kR := by ring
      dsimp [R]; omega
    have hm1 := Nat.mul_le_mul hR1
      (show 2 * tower.length + slotW ≤ (2 * tower.length + cSlot + 2) * (n + 1) ^ kSlot by
        have h1s : 1 ≤ (n + 1) ^ kSlot := Nat.one_le_pow _ _ (Nat.succ_pos n)
        have hadd : (2 * tower.length + cSlot + 2) * (n + 1) ^ kSlot =
            (2 * tower.length + 2) * (n + 1) ^ kSlot + cSlot * (n + 1) ^ kSlot := by ring
        have htw : 2 * tower.length ≤ (2 * tower.length + 2) * (n + 1) ^ kSlot := by
          nlinarith only [h1s]
        dsimp [slotW]; omega)
    have hpow : (n + 1) ^ kR * (n + 1) ^ kSlot ≤ M ^ kCap := by
      rw [← Nat.pow_add]
      exact le_trans (Nat.pow_le_pow_left hnM _) (Nat.pow_le_pow_right hM1 (by dsimp [kCap]; omega))
    calc (R + 1) * (2 * tower.length + slotW)
        ≤ ((cR + 1) * (n + 1) ^ kR) * ((2 * tower.length + cSlot + 2) * (n + 1) ^ kSlot) := hm1
      _ = (cR + 1) * (2 * tower.length + cSlot + 2) * ((n + 1) ^ kR * (n + 1) ^ kSlot) := by ring
      _ ≤ cCap * M ^ kCap := by
          refine Nat.mul_le_mul ?_ hpow
          dsimp [cCap]; nlinarith only
  induction r with
  | zero =>
      intro Slist rem sa _ hSlen _ hSbd hCl
      have h1M : 1 ≤ M ^ D_step := Nat.one_le_pow D_step M hM1
      have hmul : C_step * M ^ D_step ≤ (0 + 1) * (C_step * M ^ D_step) + 2 := by omega
      refine ⟨sa, sb_weaken (sb_loop_exit (sb_ifPop_empty hCl.2.2.2.1 (sb_ret (0 : Fin 2) sa))) (by
        have h4 : 4 ≤ C_step := by dsimp [C_step]; omega
        nlinarith only [h4, h1M, hmul]),
        hCl.1, hCl.2.1, hSlen, le_trans hSbd (Nat.mul_le_mul_right _ (by omega)),
        vtClean_lt12 hCl,
        vtClean_other hCl (by decide) (by decide) (by decide) (by decide) (by decide),
        vtClean_other hCl (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  | succ r ih =>
      intro Slist rem sa hr hSlen hrem hSbd hCl
      have h1M : 1 ≤ M ^ D_step := Nat.one_le_pow D_step M hM1
      have hrctr : sa vtRCtr = true :: List.replicate r true := by
        simpa [List.replicate_succ] using hCl.2.2.2.1
      let sa1 := sbUpd sa vtRCtr (List.replicate r true)
      have hsa1_clean : VTClean x (encTowerS Slist) rem (List.replicate r true)
          (List.replicate slotW true) sa1 := by
        refine ⟨?_, ?_, ?_, by simp [sa1], ?_, ?_⟩
        · dsimp [sa1]; rw [sbUpd_val_ne _ _ (by decide), hCl.1]
        · dsimp [sa1]; rw [sbUpd_val_ne _ _ (by decide), hCl.2.1]
        · dsimp [sa1]; rw [sbUpd_val_ne _ _ (by decide), hCl.2.2.1]
        · dsimp [sa1]; rw [sbUpd_val_ne _ _ (by decide), hCl.2.2.2.2.1]
        · intro r' a' b' c' d' e'
          dsimp [sa1]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne d')]
          exact hCl.2.2.2.2.2 r' a' b' c' d' e'
      cases rem with
      | nil =>
          have hmul : C_step * M ^ D_step ≤ (r + 1 + 1) * (C_step * M ^ D_step) + 2 :=
            le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos (r + 1))) (Nat.le_add_right _ 2)
          refine ⟨sa1, sb_weaken (sb_loop_exit (sb_ifPop_true hrctr
            (sb_ifPop_empty hsa1_clean.2.2.1 (sb_ret (0 : Fin 2) sa1)))) (by
              have h4 : 4 ≤ C_step := by dsimp [C_step]; omega
              nlinarith only [h4, h1M, hmul]),
            hsa1_clean.1, hsa1_clean.2.1, hSlen,
            le_trans hSbd (Nat.mul_le_mul_right _ (by omega)), vtClean_lt12 hsa1_clean,
            vtClean_other hsa1_clean (by decide) (by decide) (by decide) (by decide) (by decide),
            vtClean_other hsa1_clean (by decide) (by decide) (by decide) (by decide) (by decide)⟩
      | cons b remRest =>
          cases b with
          | false =>
              let sa2 := sbUpd sa1 vtRem remRest
              have hsa2_clean : VTClean x (encTowerS Slist) remRest (List.replicate r true)
                  (List.replicate slotW true) sa2 := by
                refine ⟨?_, ?_, by simp [sa2], ?_, ?_, ?_⟩
                · dsimp [sa2]; rw [sbUpd_val_ne _ _ (by decide), hsa1_clean.1]
                · dsimp [sa2]; rw [sbUpd_val_ne _ _ (by decide), hsa1_clean.2.1]
                · dsimp [sa2]; rw [sbUpd_val_ne _ _ (by decide), hsa1_clean.2.2.2.1]
                · dsimp [sa2]; rw [sbUpd_val_ne _ _ (by decide), hsa1_clean.2.2.2.2.1]
                · intro r' a' b' c' d' e'
                  dsimp [sa2]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne c')]
                  exact hsa1_clean.2.2.2.2.2 r' a' b' c' d' e'
              have hmul : C_step * M ^ D_step ≤ (r + 1 + 1) * (C_step * M ^ D_step) + 2 :=
                le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos (r + 1))) (Nat.le_add_right _ 2)
              refine ⟨sa2, sb_weaken (sb_loop_exit (sb_ifPop_true hrctr
                (sb_ifPop_false hsa1_clean.2.2.1 (sb_ret (0 : Fin 2) sa2)))) (by
                  have h4 : 4 ≤ C_step := by dsimp [C_step]; omega
                  nlinarith only [h4, h1M, hmul]),
                hsa2_clean.1, hsa2_clean.2.1, hSlen,
                le_trans hSbd (Nat.mul_le_mul_right _ (by omega)), vtClean_lt12 hsa2_clean,
                vtClean_other hsa2_clean (by decide) (by decide) (by decide) (by decide) (by decide),
                vtClean_other hsa2_clean (by decide) (by decide) (by decide) (by decide) (by decide)⟩
          | true =>
              let sa2 := sbUpd sa1 vtRem remRest
              have hsa2_clean : VTClean x (encTowerS Slist) remRest (List.replicate r true)
                  (List.replicate slotW true) sa2 := by
                refine ⟨?_, ?_, by simp [sa2], ?_, ?_, ?_⟩
                · dsimp [sa2]; rw [sbUpd_val_ne _ _ (by decide), hsa1_clean.1]
                · dsimp [sa2]; rw [sbUpd_val_ne _ _ (by decide), hsa1_clean.2.1]
                · dsimp [sa2]; rw [sbUpd_val_ne _ _ (by decide), hsa1_clean.2.2.2.1]
                · dsimp [sa2]; rw [sbUpd_val_ne _ _ (by decide), hsa1_clean.2.2.2.2.1]
                · intro r' a' b' c' d' e'
                  dsimp [sa2]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne c')]
                  exact hsa1_clean.2.2.2.2.2 r' a' b' c' d' e'
              have hM_S : (encTowerS Slist).length ≤ cCap * M ^ kCap :=
                le_trans hSbd (le_trans (Nat.mul_le_mul_right _ (by omega)) hR_cap)
              have hcR1 : 1 ≤ cR + 1 := Nat.succ_pos cR
              have hM_tw' : 2 * tower.length ≤ cCap := by dsimp [cCap]; nlinarith only [hcR1]
              have hM_arg_le : ∀ w0 : Word,
                  w0.length ≤ 10 * (encTowerS Slist).length + 10 * tower.length +
                      10 * slotW + 10 * x.length + 50 →
                  w0.length + 2 ≤ cArgMax * M ^ kCap := by
                intro w0 hw0
                have h1K : 1 ≤ M ^ kCap := Nat.one_le_pow _ _ hM1
                have hc : 40 * cCap + 52 ≤ cArgMax := by dsimp [cArgMax, cCap]; omega
                have hsum : (40 * cCap + 52) * M ^ kCap ≤ cArgMax * M ^ kCap :=
                  Nat.mul_le_mul_right _ hc
                nlinarith only [hw0, hxM, hM_S, hW_M, hM_tw, h1K, hsum]
              have hLin_le : ∀ L : Nat,
                  L ≤ 500 * ((encTowerS Slist).length + 2 * tower.length + slotW + x.length + 2) →
                  L ≤ 500 * cArgMax * M ^ D_step := by
                intro L hL
                have hb := hM_arg_le (List.replicate
                  ((encTowerS Slist).length + 2 * tower.length + slotW + x.length) false)
                  (by simp only [List.length_replicate]; omega)
                simp only [List.length_replicate] at hb
                have hMD : M ^ kCap ≤ M ^ D_step :=
                  Nat.pow_le_pow_right hM1
                    (le_trans (le_max_left kCap 1) (Nat.le_mul_of_pos_left _ (by omega)))
                have : (encTowerS Slist).length + 2 * tower.length + slotW + x.length + 2 ≤
                    cArgMax * M ^ D_step :=
                  le_trans hb (Nat.mul_le_mul_left _ hMD)
                nlinarith only [hL, this]
              have hu := vtUnpackSlot_spec false false sa2 x (encTowerS Slist) remRest
                (List.replicate r true) slotW hsa2_clean
              let okCond := if remRest.length < slotW then none
                else match unpackPairProof (remRest.take slotW) with
                  | none => none
                  | some (payload, pad) =>
                      if false && (pad != List.replicate pad.length false) then none
                      else match unpackPairProof payload with
                        | none => none
                        | some (x_1, p1) =>
                            if false && x_1.length != x.length then none
                            else match unpackPairProof p1 with
                              | none => none
                              | some (cert1, p2) =>
                                  match unpackPairProof p2 with
                                  | none => none
                                  | some (cert2, p3) =>
                                      match unpackPairProof p3 with
                                      | none => none
                                      | some (tree1, tree2) => some (x_1, cert1, cert2, tree1, tree2)
              have hu' : match okCond with
                  | none => ∃ st', SB (vtUnpackSlot false false) sa2 1 st' (150 * (slotW + x.length + 2)) ∧
                      st' vtZ = x ∧ st' vtS = encTowerS Slist ∧ st' vtAcc = [] ∧
                      st' vtArg = [] ∧ st' vtScr = [] ∧ ∀ r' : Fin 46, r'.val < 12 → st' r' = []
                  | some (x_1, cert1, cert2, tree1, tree2) =>
                      ∃ st', SB (vtUnpackSlot false false) sa2 0 st' (150 * (slotW + x.length + 2)) ∧
                        st' vtZ = x ∧ st' vtS = encTowerS Slist ∧ st' vtRem = remRest.drop slotW ∧
                        st' vtRCtr = List.replicate r true ∧ st' vtSlotW = List.replicate slotW true ∧
                        st' vtX = (if false then x_1 else []) ∧
                        st' vtC1 = cert1 ∧ st' vtC2 = cert2 ∧ st' vtT1 = tree1 ∧ st' vtT2 = tree2 ∧
                        ∀ r' : Fin 46, r' ≠ vtZ → r' ≠ vtS → r' ≠ vtRem → r' ≠ vtRCtr →
                          r' ≠ vtSlotW → r' ≠ vtX → r' ≠ vtC1 → r' ≠ vtC2 → r' ≠ vtT1 →
                          r' ≠ vtT2 → st' r' = [] := hu
              cases hOK : okCond with
              | none =>
                  rw [hOK] at hu'
                  rcases hu' with ⟨su, hsu, hsuZ, hsuS, _, hsuArg, hsuScr, hsuLt⟩
                  dsimp only [okCond] at hOK
                  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hOK
                  have hex_eq : extractRoundsS tower slotW (r + 1) Slist (true :: remRest) = Slist := by
                    by_cases hlen : remRest.length < slotW
                    · simp [extractRoundsS, hlen]
                    · simp only [hlen, ↓reduceIte] at hOK
                      simp only [extractRoundsS, hlen, ↓reduceIte]
                      cases huB : unpackPairProof (remRest.take slotW) with
                      | none => simp
                      | some pB =>
                          rcases pB with ⟨payload, pad⟩
                          rw [huB] at hOK; dsimp only at hOK ⊢
                          cases huP : unpackPairProof payload with
                          | none => simp
                          | some pX =>
                              rcases pX with ⟨x', p1⟩
                              rw [huP] at hOK; dsimp only at hOK ⊢
                              cases hu1 : unpackPairProof p1 with
                              | none => simp
                              | some pC1 =>
                                  rcases pC1 with ⟨c1, p2⟩
                                  rw [hu1] at hOK; dsimp only at hOK ⊢
                                  cases hu2 : unpackPairProof p2 with
                                  | none => simp
                                  | some pC2 =>
                                      rcases pC2 with ⟨c2, p3⟩
                                      rw [hu2] at hOK; dsimp only at hOK ⊢
                                      cases hu3 : unpackPairProof p3 with
                                      | none => simp
                                      | some pT =>
                                          rcases pT with ⟨t1, t2⟩
                                          rw [hu3] at hOK; dsimp only at hOK ⊢; simp at hOK
                  rw [hex_eq]
                  have hbd := hLin_le (150 * (slotW + x.length + 2) + 10) (by omega)
                  have h500 : 500 * cArgMax ≤ C_step := by dsimp [C_step]; omega
                  have hmul : C_step * M ^ D_step ≤ (r + 1 + 1) * (C_step * M ^ D_step) + 2 :=
                    le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos (r + 1))) (Nat.le_add_right _ 2)
                  refine ⟨su, sb_weaken (sb_loop_exit (sb_ifPop_true hrctr
                    (sb_ifPop_true hsa1_clean.2.2.1 (sb_seq2_1 hsu (sb_ret (0 : Fin 2) su)))))
                    (by nlinarith only [hbd, h500, h1M, hmul]),
                    hsuZ, hsuS, hSlen, le_trans hSbd (Nat.mul_le_mul_right _ (by omega)),
                    hsuLt, hsuArg, hsuScr⟩
              | some res =>
                  rcases res with ⟨x', cert1, cert2, tree1, tree2⟩
                  rw [hOK] at hu'
                  dsimp only [okCond] at hOK
                  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hOK
                  rcases hu' with ⟨su, hsu, hsuZ, hsuS, hsuR, hsuRC, hsuSW, hsuX,
                    hsuC1, hsuC2, hsuT1, hsuT2, hsuZero⟩
                  have hnotlt : ¬ remRest.length < slotW := by
                    intro hc; simp [hc] at hOK
                  simp only [hnotlt, ↓reduceIte] at hOK
                  cases huB : unpackPairProof (remRest.take slotW) with
                  | none => rw [huB] at hOK; cases hOK
                  | some pB =>
                      rcases pB with ⟨payload, pad⟩
                      rw [huB] at hOK; dsimp only at hOK
                      cases huP : unpackPairProof payload with
                      | none => rw [huP] at hOK; cases hOK
                      | some pX =>
                          rcases pX with ⟨x'', p1⟩
                          rw [huP] at hOK; dsimp only at hOK
                          cases hu1 : unpackPairProof p1 with
                          | none => rw [hu1] at hOK; cases hOK
                          | some pC1 =>
                              rcases pC1 with ⟨c1', p2⟩
                              rw [hu1] at hOK; dsimp only at hOK
                              cases hu2 : unpackPairProof p2 with
                              | none => rw [hu2] at hOK; cases hOK
                              | some pC2 =>
                                  rcases pC2 with ⟨c2', p3⟩
                                  rw [hu2] at hOK; dsimp only at hOK
                                  cases hu3 : unpackPairProof p3 with
                                  | none => rw [hu3] at hOK; cases hOK
                                  | some pT =>
                                      rcases pT with ⟨t1', t2'⟩
                                      rw [hu3] at hOK
                                      cases hOK
                                      have hex_unfold :
                                          extractRoundsS tower slotW (r + 1) Slist (true :: remRest) =
                                          match extractTreeS tower (List.replicate tower.length [])
                                              cert1 tree1 with
                                          | none => Slist
                                          | some d1 =>
                                              match extractTreeS tower d1 cert2 tree2 with
                                              | none => Slist
                                              | some d2 =>
                                                  extractRoundsS tower slotW r
                                                    (List.zipWith appendEncWordList d2 Slist)
                                                    (remRest.drop slotW) := by
                                        simp only [extractRoundsS, hnotlt, ↓reduceIte, huB, huP,
                                          hu1, hu2, hu3]; rfl
                                      rw [hex_unfold]
                                      have hsw_parts := slotBody_all_parts_len_le huB huP hu1 hu2 hu3
                                      have ht12 := tree1_tree2_len_le huB huP hu1 hu2 hu3
                                      have htake_bd : (remRest.take slotW).length ≤ slotW :=
                                        List.length_take_le slotW remRest
                                      have hparts : x'.length + cert1.length + cert2.length +
                                          tree1.length + tree2.length ≤ slotW := le_trans hsw_parts htake_bd
                                      have ht12_sw : tree1.length + tree2.length ≤ slotW :=
                                        le_trans ht12 htake_bd
                                      have h_emp_len : (encTowerS (List.replicate tower.length [])).length =
                                          tower.length := encTowerEmpty_len tower.length
                                      have ePushD := sb_pushWord (k := 46) vtD
                                        (encTowerS (List.replicate tower.length [])) su
                                      have hsuD : su vtD = [] := hsuZero _ (by decide) (by decide)
                                        (by decide) (by decide) (by decide) (by decide) (by decide)
                                        (by decide) (by decide) (by decide)
                                      rw [hsuD, List.append_nil] at ePushD
                                      let sD := sbUpd su vtD (encTowerS (List.replicate tower.length []))
                                      have eBA1 := vtBuildExtractArg_spec (Or.inl rfl) (Or.inl rfl)
                                        sD (encTowerS (List.replicate tower.length [])) cert1 tree1
                                        (by simp [sD])
                                        (by dsimp [sD]; rw [sbUpd_val_ne _ _ (by decide), hsuC1])
                                        (by dsimp [sD]; rw [sbUpd_val_ne _ _ (by decide), hsuT1])
                                        (by
                                          dsimp [sD]
                                          rw [sbUpd_val_ne _ _ (by decide)]
                                          exact hsuZero _ (by decide) (by decide) (by decide) (by decide) (by decide)
                                            (by decide) (by decide) (by decide) (by decide) (by decide))
                                        (by
                                          dsimp [sD]
                                          rw [sbUpd_val_ne _ _ (by decide)]
                                          exact hsuZero _ (by decide) (by decide) (by decide) (by decide) (by decide)
                                            (by decide) (by decide) (by decide) (by decide) (by decide))
                                        (by
                                          dsimp [sD]
                                          rw [sbUpd_val_ne _ _ (by decide)]
                                          exact hsuZero _ (by decide) (by decide) (by decide) (by decide) (by decide)
                                            (by decide) (by decide) (by decide) (by decide) (by decide))
                                      rcases eBA1 with ⟨sBA1, hBA1, hsBA1_arg, hsBA1_D, hsBA1_C1,
                                        hsBA1_T1, hsBA1_CT, hsBA1_Scr, hsBA1_other⟩
                                      have hsBA1_orig : ∀ r' : Fin 46, r' ≠ vtZ → r' ≠ vtS → r' ≠ vtRem →
                                          r' ≠ vtRCtr → r' ≠ vtSlotW → r' ≠ vtC2 → r' ≠ vtT2 →
                                          r' ≠ vtArg → sBA1 r' = [] := fun r' a' b' c' d' e' f' g' h' => by
                                        by_cases hD : r' = vtD; · rw [hD, hsBA1_D]
                                        by_cases hC1 : r' = vtC1; · rw [hC1, hsBA1_C1]
                                        by_cases hT1 : r' = vtT1; · rw [hT1, hsBA1_T1]
                                        by_cases hCT : r' = vtCT; · rw [hCT, hsBA1_CT]
                                        rw [hsBA1_other r' hD hC1 hT1 hCT h']
                                        dsimp [sD]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hD)]
                                        have hsuX' : su vtX = [] := by simp only [hsuX, Bool.false_eq_true, ↓reduceIte]
                                        by_cases hX : r' = vtX; · rw [hX, hsuX']
                                        exact hsuZero r' a' b' c' d' e' hX hC1 f' hT1 g'
                                      have hX1 := hCallX sBA1
                                        (fun r' hr' => hsBA1_orig r' (vt_lt12_ne hr' (by decide))
                                          (vt_lt12_ne hr' (by decide)) (vt_lt12_ne hr' (by decide))
                                          (vt_lt12_ne hr' (by decide)) (vt_lt12_ne hr' (by decide))
                                          (vt_lt12_ne hr' (by decide)) (vt_lt12_ne hr' (by decide))
                                          (vt_lt12_ne hr' (by decide)))
                                        (hsBA1_orig _ (by decide) (by decide) (by decide) (by decide) (by decide)
                                          (by decide) (by decide) (by decide))
                                        (hsBA1_orig _ (by decide) (by decide) (by decide) (by decide) (by decide)
                                          (by decide) (by decide) (by decide))
                                        (hsBA1_orig _ (by decide) (by decide) (by decide) (by decide) (by decide)
                                          (by decide) (by decide) (by decide))
                                        (hsBA1_orig _ (by decide) (by decide) (by decide) (by decide) (by decide)
                                          (by decide) (by decide) (by decide))
                                        hsBA1_Scr
                                      rw [hsBA1_arg] at hX1
                                      rw [extractTreeSFn_eq tower (List.replicate tower.length [])
                                        cert1 tree1 List.length_replicate] at hX1
                                      have hX1_cost : CX *
                                        ((pairPacket (encTowerS (List.replicate tower.length []))
                                          (pairPacket cert1 tree1)).length + 2) ^ DX ≤
                                          CX * cArgMax ^ max DX DZ * M ^ D_step := by
                                        have hlen1 : (pairPacket (encTowerS (List.replicate tower.length []))
                                            (pairPacket cert1 tree1)).length + 2 ≤ cArgMax * M ^ kCap := by
                                          apply hM_arg_le
                                          simp only [pairPacket_length, h_emp_len]
                                          omega
                                        have h1a := vtArg_poly_cost CX DX _
                                          (cArgMax * M ^ kCap) cArgMax kCap M hlen1 le_rfl hM1
                                        have hD1 : M ^ (DX * kCap) ≤ M ^ D_step := by
                                          apply Nat.pow_le_pow_right hM1
                                          dsimp [D_step]
                                          exact Nat.mul_le_mul (le_trans (le_max_left _ _) (le_max_left _ _))
                                            (le_max_left _ _)
                                        have hC1 : cArgMax ^ DX ≤ cArgMax ^ max DX DZ :=
                                          Nat.pow_le_pow_right (by dsimp [cArgMax]; omega) (le_max_left _ _)
                                        calc CX * ((pairPacket (encTowerS (List.replicate tower.length []))
                                                (pairPacket cert1 tree1)).length + 2) ^ DX
                                            ≤ CX * cArgMax ^ DX * M ^ (DX * kCap) := h1a
                                          _ = CX * (cArgMax ^ DX * M ^ (DX * kCap)) := by ring
                                          _ ≤ CX * (cArgMax ^ max DX DZ * M ^ D_step) :=
                                              Nat.mul_le_mul_left _ (Nat.mul_le_mul hC1 hD1)
                                          _ = CX * cArgMax ^ max DX DZ * M ^ D_step := by ring
                                      have hPre1_cost : 150 * (slotW + x.length + 2) +
                                          (2 * (encTowerS (List.replicate tower.length [])).length + 2 +
                                            40 * ((encTowerS (List.replicate tower.length [])).length +
                                              cert1.length + tree1.length + 2)) + 10 ≤
                                          500 * cArgMax * M ^ D_step := by
                                        apply hLin_le; rw [h_emp_len]; omega
                                      have hsBA1_Z : sBA1 vtZ = x := by
                                        rw [hsBA1_other vtZ (by decide) (by decide) (by decide) (by decide)
                                          (by decide)]
                                        dsimp [sD]; rw [sbUpd_val_ne _ _ (by decide), hsuZ]
                                      have hsBA1_S : sBA1 vtS = encTowerS Slist := by
                                        rw [hsBA1_other vtS (by decide) (by decide) (by decide) (by decide)
                                          (by decide)]
                                        dsimp [sD]; rw [sbUpd_val_ne _ _ (by decide), hsuS]
                                      cases hx1 : extractTreeS tower
                                        (List.replicate tower.length []) cert1 tree1 with
                                      | none =>
                                          rw [hx1] at hX1; simp only [Option.map_none] at hX1
                                          dsimp only
                                          have eClr := sb_clear vtArg sBA1
                                          rw [hsBA1_arg] at eClr
                                          have hClr_cost : 2 * (pairPacket (encTowerS
                                            (List.replicate tower.length []))
                                              (pairPacket cert1 tree1)).length +
                                                4 ≤ 500 * cArgMax * M ^ D_step := by
                                            apply hLin_le; simp only [pairPacket_length, h_emp_len]; omega
                                          have hmul : C_step * M ^ D_step ≤ (r + 1 + 1) * (C_step * M ^ D_step) +
                                            2 :=
                                            le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos (r +
                                              1))) (Nat.le_add_right _ 2)
                                          refine ⟨sbUpd sBA1 vtArg [], sb_weaken (sb_loop_exit
                                            (sb_ifPop_true hrctr (sb_ifPop_true hsa1_clean.2.2.1
                                              (sb_seq2_0 hsu (sb_seq1 ePushD (sb_seq1 hBA1
                                                (sb_seq2_1 hX1 (sb_seq1 eClr (sb_ret (0 : Fin 2) _))))))))) ?_,
                                            ?_, ?_, hSlen, le_trans hSbd (Nat.mul_le_mul_right _ (by omega)),
                                            ?_, by simp, ?_⟩
                                          · have hcst : CX * cArgMax ^ max DX DZ + 1000 * cArgMax ≤ C_step := by
                                              have hmul1 : CX * cArgMax ^ max DX DZ ≤
                                                  (2 * CX + CZ) * cArgMax ^ max DX DZ :=
                                                Nat.mul_le_mul_right _ (by linarith only)
                                              dsimp [C_step]; linarith only [hmul1]
                                            have h1D : 1 ≤ cArgMax ^ max DX DZ :=
                                              Nat.one_le_pow _ _ (by dsimp [cArgMax]; omega)
                                            nlinarith only [hX1_cost, hPre1_cost, hClr_cost, hcst, h1D, h1M, hmul]
                                          · rw [sbUpd_val_ne _ _ (by decide), hsBA1_Z]
                                          · rw [sbUpd_val_ne _ _ (by decide), hsBA1_S]
                                          · intro r' hr'
                                            rw [sbUpd_val_ne _ _ (vt_lt12_val_ne hr' (by decide))]
                                            exact hsBA1_orig r' (vt_lt12_ne hr' (by decide))
                                              (vt_lt12_ne hr' (by decide)) (vt_lt12_ne hr' (by decide))
                                              (vt_lt12_ne hr' (by decide)) (vt_lt12_ne hr' (by decide))
                                              (vt_lt12_ne hr' (by decide)) (vt_lt12_ne hr' (by decide))
                                              (vt_lt12_ne hr' (by decide))
                                          · rw [sbUpd_val_ne _ _ (by decide), hsBA1_Scr]
                                      | some d1 =>
                                          rw [hx1] at hX1; simp only [Option.map_some] at hX1
                                          dsimp only
                                          have hd1_info := extractTreeS_out_length_le tower
                                            (List.replicate tower.length []) cert1 tree1 d1 hx1
                                          have hd1_len : d1.length = tower.length := by simpa using hd1_info.1
                                          have hd1_bd : (encTowerS d1).length ≤ 2 * tower.length +
                                            tree1.length := by
                                            have := hd1_info.2; rw [h_emp_len] at this; omega
                                          let sE1 := sbUpd sBA1 vtOut (encTowerS d1)
                                          have hsBA1_arg_eq : sBA1 vtArg = pairPacket
                                              (encTowerS (List.replicate tower.length []))
                                              (pairPacket cert1 tree1) := hsBA1_arg
                                          have eMc1 := vtMoveClearArg_spec sE1 (encTowerS d1) (sBA1 vtArg)
                                            (by simp [sE1]) (by dsimp [sE1]; rw [sbUpd_val_ne _ _ (by decide)])
                                            (by dsimp [sE1]; rw [sbUpd_val_ne _ _ (by decide), hsBA1_D])
                                            (by dsimp [sE1]; rw [sbUpd_val_ne _ _ (by decide), hsBA1_Scr])
                                          rcases eMc1 with ⟨sM1, hM1_sb, hsM1_D, hsM1_Out, hsM1_Arg, hsM1_other⟩
                                          have hsM1_keep : ∀ r' : Fin 46, r' ≠ vtOut → r' ≠ vtD → r' ≠ vtArg →
                                              sM1 r' = sBA1 r' := fun r' h1 h2 h3 => by
                                            rw [hsM1_other r' h1 h2 h3]
                                            dsimp [sE1]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h1)]
                                          have eBA2 := vtBuildExtractArg_spec (Or.inr rfl) (Or.inr rfl)
                                            sM1 (encTowerS d1) cert2 tree2 hsM1_D
                                            (by rw [hsM1_keep vtC2 (by decide) (by decide) (by decide),
                                                    hsBA1_other vtC2 (by decide) (by decide) (by decide)
                                                      (by decide) (by decide)]
                                                dsimp [sD]; rw [sbUpd_val_ne _ _ (by decide), hsuC2])
                                            (by rw [hsM1_keep vtT2 (by decide) (by decide) (by decide),
                                                    hsBA1_other vtT2 (by decide) (by decide) (by decide)
                                                      (by decide) (by decide)]
                                                dsimp [sD]; rw [sbUpd_val_ne _ _ (by decide), hsuT2])
                                            (by rw [hsM1_keep vtCT (by decide) (by decide) (by decide), hsBA1_CT])
                                            hsM1_Arg
                                            (by rw [hsM1_keep vtScr (by decide) (by decide) (by decide),
                                              hsBA1_Scr])
                                          rcases eBA2 with ⟨sBA2, hBA2, hsBA2_arg, hsBA2_D, hsBA2_C2,
                                            hsBA2_T2, hsBA2_CT, hsBA2_Scr, hsBA2_other⟩
                                          have hsBA2_orig : ∀ r' : Fin 46, r' ≠ vtZ → r' ≠ vtS → r' ≠ vtRem →
                                              r' ≠ vtRCtr → r' ≠ vtSlotW → r' ≠ vtArg → sBA2 r' = [] :=
                                            fun r' a' b' c' d' e' f' => by
                                              by_cases hD : r' = vtD; · rw [hD, hsBA2_D]
                                              by_cases hC2 : r' = vtC2; · rw [hC2, hsBA2_C2]
                                              by_cases hT2 : r' = vtT2; · rw [hT2, hsBA2_T2]
                                              by_cases hCT : r' = vtCT; · rw [hCT, hsBA2_CT]
                                              rw [hsBA2_other r' hD hC2 hT2 hCT f']
                                              by_cases hOut : r' = vtOut; · rw [hOut, hsM1_Out]
                                              rw [hsM1_keep r' hOut hD f']
                                              exact hsBA1_orig r' a' b' c' d' e' hC2 hT2 f'
                                          have hsBA2_Z : sBA2 vtZ = x := by
                                            rw [hsBA2_other vtZ (by decide) (by decide) (by decide) (by decide)
                                              (by decide),
                                                hsM1_keep vtZ (by decide) (by decide) (by decide), hsBA1_Z]
                                          have hsBA2_S : sBA2 vtS = encTowerS Slist := by
                                            rw [hsBA2_other vtS (by decide) (by decide) (by decide) (by decide)
                                              (by decide),
                                                hsM1_keep vtS (by decide) (by decide) (by decide), hsBA1_S]
                                          have hX2 := hCallX sBA2
                                            (fun r' hr' => hsBA2_orig r' (vt_lt12_ne hr' (by decide))
                                              (vt_lt12_ne hr' (by decide)) (vt_lt12_ne hr' (by decide))
                                              (vt_lt12_ne hr' (by decide)) (vt_lt12_ne hr' (by decide))
                                              (vt_lt12_ne hr' (by decide)))
                                            (hsBA2_orig _ (by decide) (by decide) (by decide) (by decide)
                                              (by decide) (by decide))
                                            (hsBA2_orig _ (by decide) (by decide) (by decide) (by decide)
                                              (by decide) (by decide))
                                            (hsBA2_orig _ (by decide) (by decide) (by decide) (by decide)
                                              (by decide) (by decide))
                                            (hsBA2_orig _ (by decide) (by decide) (by decide) (by decide)
                                              (by decide) (by decide))
                                            hsBA2_Scr
                                          rw [hsBA2_arg] at hX2
                                          rw [extractTreeSFn_eq tower d1 cert2 tree2 hd1_len] at hX2
                                          have hX2_cost : CX * ((pairPacket (encTowerS d1)
                                              (pairPacket cert2 tree2)).length + 2) ^ DX ≤
                                              CX * cArgMax ^ max DX DZ * M ^ D_step := by
                                            have hlen2 : (pairPacket (encTowerS d1)
                                                (pairPacket cert2 tree2)).length + 2 ≤ cArgMax * M ^ kCap := by
                                              apply hM_arg_le
                                              simp only [pairPacket_length]
                                              omega
                                            have h2a := vtArg_poly_cost CX DX _
                                              (cArgMax * M ^ kCap) cArgMax kCap M hlen2 le_rfl hM1
                                            have hD2 : M ^ (DX * kCap) ≤ M ^ D_step := by
                                              apply Nat.pow_le_pow_right hM1
                                              dsimp [D_step]
                                              exact Nat.mul_le_mul (le_trans (le_max_left _ _) (le_max_left _ _))
                                                (le_max_left _ _)
                                            have hC2 : cArgMax ^ DX ≤ cArgMax ^ max DX DZ :=
                                              Nat.pow_le_pow_right (by dsimp [cArgMax]; omega) (le_max_left _ _)
                                            calc CX * ((pairPacket (encTowerS d1)
                                                    (pairPacket cert2 tree2)).length + 2) ^ DX
                                                ≤ CX * cArgMax ^ DX * M ^ (DX * kCap) := h2a
                                              _ = CX * (cArgMax ^ DX * M ^ (DX * kCap)) := by ring
                                              _ ≤ CX * (cArgMax ^ max DX DZ * M ^ D_step) :=
                                                  Nat.mul_le_mul_left _ (Nat.mul_le_mul hC2 hD2)
                                              _ = CX * cArgMax ^ max DX DZ * M ^ D_step := by ring
                                          have hMid_cost : 6 * (encTowerS d1).length + 2 * (sBA1 vtArg).length +
                                            8 +
                                              40 * ((encTowerS d1).length + cert2.length + tree2.length + 2) ≤
                                              500 * cArgMax * M ^ D_step := by
                                            apply hLin_le
                                            rw [hsBA1_arg_eq]
                                            simp only [pairPacket_length, h_emp_len]
                                            omega
                                          rcases (⟨_, rfl⟩ : ∃ o2,
                                            extractTreeS tower d1 cert2 tree2 = o2) with ⟨o2, hx2⟩
                                          cases o2 with
                                          | none =>
                                              simp only [hx2, Option.map_none] at hX2 ⊢
                                              have eClr := sb_clear vtArg sBA2
                                              rw [hsBA2_arg] at eClr
                                              have hClr2_cost : 2 * (pairPacket (encTowerS d1)
                                                  (pairPacket cert2 tree2)).length +
                                                    4 ≤ 500 * cArgMax * M ^ D_step := by
                                                apply hLin_le; simp only [pairPacket_length]; omega
                                              have hmul : C_step * M ^ D_step ≤ (r + 1 +
                                                1) * (C_step * M ^ D_step) + 2 :=
                                                le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos (r +
                                                  1))) (Nat.le_add_right _ 2)
                                              refine ⟨sbUpd sBA2 vtArg [], sb_weaken (sb_loop_exit
                                                (sb_ifPop_true hrctr (sb_ifPop_true hsa1_clean.2.2.1
                                                  (sb_seq2_0 hsu (sb_seq1 ePushD (sb_seq1 hBA1
                                                    (sb_seq2_0 hX1 (sb_seq1 hM1_sb (sb_seq1 hBA2
                                                      (sb_seq2_1 hX2 (sb_seq1 eClr
                                                        (sb_ret (0 : Fin 2) _)))))))))))) ?_,
                                                ?_, ?_, hSlen, le_trans hSbd (Nat.mul_le_mul_right _ (by omega)),
                                                ?_, by simp, ?_⟩
                                              · have hcst : 2 * CX * cArgMax ^ max DX DZ + 1500 * cArgMax +
                                                  20 ≤ C_step := by
                                                  have hmul1 : 2 * CX * cArgMax ^ max DX DZ ≤
                                                      (2 * CX + CZ) * cArgMax ^ max DX DZ :=
                                                    Nat.mul_le_mul_right _ (by linarith only)
                                                  dsimp only [C_step]; linarith only [hmul1]
                                                have h20 : 20 ≤ 20 * M ^ D_step :=
                                                  Nat.le_mul_of_pos_right 20 h1M
                                                have hfactor :
                                                    (2 * CX * cArgMax ^ max DX DZ + 1500 * cArgMax + 20) *
                                                      M ^ D_step ≤ C_step * M ^ D_step :=
                                                  Nat.mul_le_mul_right _ hcst
                                                have heq :
                                                    CX * cArgMax ^ max DX DZ * M ^ D_step +
                                                    500 * cArgMax * M ^ D_step +
                                                    CX * cArgMax ^ max DX DZ * M ^ D_step +
                                                    500 * cArgMax * M ^ D_step +
                                                    500 * cArgMax * M ^ D_step + 20 * M ^ D_step =
                                                    (2 * CX * cArgMax ^ max DX DZ + 1500 * cArgMax + 20) *
                                                      M ^ D_step := by ring
                                                linarith only [hX1_cost, hPre1_cost, hX2_cost, hMid_cost,
                                                  hClr2_cost, h20, hfactor, heq, hmul]
                                              · rw [sbUpd_val_ne _ _ (by decide), hsBA2_Z]
                                              · rw [sbUpd_val_ne _ _ (by decide), hsBA2_S]
                                              · intro r' hr'
                                                rw [sbUpd_val_ne _ _ (vt_lt12_val_ne hr' (by decide))]
                                                exact hsBA2_orig r' (vt_lt12_ne hr' (by decide))
                                                  (vt_lt12_ne hr' (by decide)) (vt_lt12_ne hr' (by decide))
                                                  (vt_lt12_ne hr' (by decide)) (vt_lt12_ne hr' (by decide))
                                                  (vt_lt12_ne hr' (by decide))
                                              · rw [sbUpd_val_ne _ _ (by decide), hsBA2_Scr]
                                          | some d2 =>
                                              simp only [hx2, Option.map_some] at hX2 ⊢
                                              have hd2_info := extractTreeS_out_length_le tower d1 cert2 tree2 d2
                                                hx2
                                              have hd2_len : d2.length = tower.length := hd2_info.1.trans hd1_len
                                              have hd2_bd : (encTowerS d2).length ≤ 2 * tower.length + slotW := by
                                                have := hd2_info.2; omega
                                              let sE2 := sbUpd sBA2 vtOut (encTowerS d2)
                                              have hsE2_arg : sE2 vtArg = sBA2 vtArg := by
                                                dsimp [sE2]; rw [sbUpd_val_ne _ _ (by decide)]
                                              have ePz := vtPrepZipArg_spec sE2 (encTowerS d2) (encTowerS Slist)
                                                (sBA2 vtArg)
                                                (by simp [sE2]) (by dsimp [sE2]; rw [sbUpd_val_ne _ _ (by decide),
                                                  hsBA2_S])
                                                hsE2_arg (by dsimp [sE2]; rw [sbUpd_val_ne _ _ (by decide),
                                                  hsBA2_Scr])
                                              rcases ePz with ⟨sZIn, hZIn, hsZIn_arg, hsZIn_out, hsZIn_S,
                                                hsZIn_other⟩
                                              have hsZIn_orig : ∀ r' : Fin 46,
                                                r' ≠ vtZ → r' ≠ vtRem → r' ≠ vtRCtr →
                                                  r' ≠ vtSlotW → r' ≠ vtArg → sZIn r' =
                                                    [] := fun r' a' b' c' d' e' => by
                                                by_cases hOut : r' = vtOut; · rw [hOut, hsZIn_out]
                                                by_cases hS : r' = vtS; · rw [hS, hsZIn_S]
                                                rw [hsZIn_other r' hOut hS e']
                                                dsimp [sE2]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hOut)]
                                                exact hsBA2_orig r' a' hS b' c' d' e'
                                              have hZ_call := hCallZ sZIn
                                                (fun r' hr' => hsZIn_orig r' (vt_lt12_ne hr' (by decide))
                                                  (vt_lt12_ne hr' (by decide)) (vt_lt12_ne hr' (by decide))
                                                  (vt_lt12_ne hr' (by decide)) (vt_lt12_ne hr' (by decide)))
                                                (hsZIn_orig _ (by decide) (by decide) (by decide) (by decide)
                                                  (by decide))
                                                (hsZIn_orig _ (by decide) (by decide) (by decide) (by decide)
                                                  (by decide))
                                                (hsZIn_orig _ (by decide) (by decide) (by decide) (by decide)
                                                  (by decide))
                                                (hsZIn_orig _ (by decide) (by decide) (by decide) (by decide)
                                                  (by decide))
                                                (hsZIn_orig _ (by decide) (by decide) (by decide) (by decide)
                                                  (by decide))
                                              rw [hsZIn_arg] at hZ_call
                                              simp only [zipAppendTowerFn, unpackPairProof_pairProof] at hZ_call
                                              have hzip :=
                                                encZipAppend_encTowerS tower.length d2 Slist hd2_len hSlen
                                              rw [hzip] at hZ_call
                                              let Snext := List.zipWith appendEncWordList d2 Slist
                                              have hSn_len : Snext.length = tower.length := by
                                                simp [Snext, hd2_len, hSlen]
                                              have hSn_bd : (encTowerS Snext).length ≤ (R - r +
                                                1) * (2 * tower.length + slotW) := by
                                                rw [← encZipAppend_encTowerS tower.length d2 Slist hd2_len hSlen]
                                                have hl := encZipAppend_len_le tower.length (encTowerS d2)
                                                  (encTowerS Slist)
                                                have hRstep : (R - (r + 1) + 1) * (2 * tower.length + slotW) +
                                                  (2 * tower.length + slotW) =
                                                    (R - r + 1) * (2 * tower.length + slotW) := by
                                                  have h1r : R - (r + 1) + 2 = R - r + 1 := by omega
                                                  calc (R - (r + 1) + 1) * (2 * tower.length + slotW) +
                                                    (2 * tower.length + slotW)
                                                      = (R - (r + 1) + 2) * (2 * tower.length + slotW) := by ring
                                                    _ = (R - r + 1) * (2 * tower.length + slotW) := by rw [h1r]
                                                omega
                                              let sZOut := sbUpd sZIn vtOut (encTowerS Snext)
                                              have eFz := vtFinishZip_spec sZOut (encTowerS Snext)
                                                (pairPacket (encTowerS d2) (encTowerS Slist)) (by simp [sZOut])
                                                (by dsimp [sZOut]; rw [sbUpd_val_ne _ _ (by decide), hsZIn_arg])
                                                (by dsimp [sZOut]; rw [sbUpd_val_ne _ _ (by decide), hsZIn_S])
                                                (by
                                                      dsimp [sZOut]
                                                      rw [sbUpd_val_ne _ _ (by decide)]
                                                      exact hsZIn_orig _ (by decide) (by decide)
                                                        (by decide) (by decide) (by decide))
                                              rcases eFz with ⟨sNext, hFz, hsN_S, hsN_out, hsN_arg, hsN_other⟩
                                              have hsN_clean : VTClean x (encTowerS Snext) (remRest.drop slotW)
                                                  (List.replicate r true) (List.replicate slotW true) sNext := by
                                                have hsN_keep : ∀ r' : Fin 46,
                                                  r' ≠ vtOut → r' ≠ vtS → r' ≠ vtArg →
                                                    sNext r' = sZIn r' := fun r' h1 h2 h3 => by
                                                  rw [hsN_other r' h1 h2 h3]
                                                  dsimp [sZOut]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h1)]
                                                have hsZIn_keep : ∀ r' : Fin 46,
                                                  r' ≠ vtOut → r' ≠ vtS → r' ≠ vtArg →
                                                    sZIn r' = sBA2 r' := fun r' h1 h2 h3 => by
                                                  rw [hsZIn_other r' h1 h2 h3]
                                                  dsimp [sE2]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h1)]
                                                refine ⟨?_, hsN_S, ?_, ?_, ?_, fun r' a' b' c' d' e' => ?_⟩
                                                · rw [hsN_keep vtZ (by decide) (by decide) (by decide),
                                                      hsZIn_keep vtZ (by decide) (by decide) (by decide), hsBA2_Z]
                                                · rw [hsN_keep vtRem (by decide) (by decide) (by decide),
                                                      hsZIn_keep vtRem (by decide) (by decide) (by decide),
                                                      hsBA2_other vtRem (by decide) (by decide) (by decide)
                                                        (by decide) (by decide),
                                                      hsM1_keep vtRem (by decide) (by decide) (by decide),
                                                      hsBA1_other vtRem (by decide) (by decide) (by decide)
                                                        (by decide) (by decide)]
                                                  dsimp [sD]; rw [sbUpd_val_ne _ _ (by decide), hsuR]
                                                · rw [hsN_keep vtRCtr (by decide) (by decide) (by decide),
                                                      hsZIn_keep vtRCtr (by decide) (by decide) (by decide),
                                                      hsBA2_other vtRCtr (by decide) (by decide) (by decide)
                                                        (by decide) (by decide),
                                                      hsM1_keep vtRCtr (by decide) (by decide) (by decide),
                                                      hsBA1_other vtRCtr (by decide) (by decide) (by decide)
                                                        (by decide) (by decide)]
                                                  dsimp [sD]; rw [sbUpd_val_ne _ _ (by decide), hsuRC]
                                                · rw [hsN_keep vtSlotW (by decide) (by decide) (by decide),
                                                      hsZIn_keep vtSlotW (by decide) (by decide) (by decide),
                                                      hsBA2_other vtSlotW (by decide) (by decide) (by decide)
                                                        (by decide) (by decide),
                                                      hsM1_keep vtSlotW (by decide) (by decide) (by decide),
                                                      hsBA1_other vtSlotW (by decide) (by decide) (by decide)
                                                        (by decide) (by decide)]
                                                  dsimp [sD]; rw [sbUpd_val_ne _ _ (by decide), hsuSW]
                                                · by_cases hOut : r' = vtOut; · rw [hOut, hsN_out]
                                                  by_cases hArg : r' = vtArg; · rw [hArg, hsN_arg]
                                                  rw [hsN_keep r' hOut b' hArg]
                                                  exact hsZIn_orig r' a' c' d' e' hArg
                                              have hZ_cost : CZ * ((pairPacket (encTowerS d2)
                                                (encTowerS Slist)).length + 2) ^ DZ ≤
                                                  CZ * cArgMax ^ max DX DZ * M ^ D_step := by
                                                have hlenZ : (pairPacket (encTowerS d2)
                                                  (encTowerS Slist)).length + 2 ≤
                                                    cArgMax * M ^ kCap := by
                                                  apply hM_arg_le; simp only [pairPacket_length]; omega
                                                have hZa := vtArg_poly_cost CZ DZ _
                                                  (cArgMax * M ^ kCap) cArgMax kCap M hlenZ le_rfl hM1
                                                have hDZ : M ^ (DZ * kCap) ≤ M ^ D_step := by
                                                  apply Nat.pow_le_pow_right hM1
                                                  dsimp [D_step]
                                                  exact Nat.mul_le_mul (le_trans (le_max_right _ _)
                                                    (le_max_left _ _)) (le_max_left _ _)
                                                have hCZ : cArgMax ^ DZ ≤ cArgMax ^ max DX DZ :=
                                                  Nat.pow_le_pow_right (by dsimp [cArgMax]; omega)
                                                    (le_max_right _ _)
                                                calc CZ * ((pairPacket (encTowerS d2) (encTowerS Slist)).length +
                                                  2) ^ DZ
                                                    ≤ CZ * cArgMax ^ DZ * M ^ (DZ * kCap) := hZa
                                                  _ = CZ * (cArgMax ^ DZ * M ^ (DZ * kCap)) := by ring
                                                  _ ≤ CZ * (cArgMax ^ max DX DZ * M ^ D_step) :=
                                                      Nat.mul_le_mul_left _ (Nat.mul_le_mul hCZ hDZ)
                                                  _ = CZ * cArgMax ^ max DX DZ * M ^ D_step := by ring
                                              have hTail_cost : (20 * (encTowerS d2).length +
                                                12 * (encTowerS Slist).length +
                                                  2 * (sBA2 vtArg).length + 30) +
                                                  (6 * (encTowerS Snext).length +
                                                    2 * (pairPacket (encTowerS d2) (encTowerS Slist)).length +
                                                    8) ≤
                                                  500 * cArgMax * M ^ D_step := by
                                                apply hLin_le
                                                rw [hsBA2_arg]
                                                simp only [pairPacket_length]
                                                have hSn_bd2 : (encTowerS Snext).length ≤ (encTowerS d2).length +
                                                  (encTowerS Slist).length := by
                                                  rw [← encZipAppend_encTowerS tower.length d2 Slist hd2_len
                                                    hSlen]
                                                  exact encZipAppend_len_le tower.length (encTowerS d2)
                                                    (encTowerS Slist)
                                                omega
                                              have hStep1 :
                                                  SB (vtRunExtractRoundStep pX cX kX pZ cZ kZ tower.length) sa 1
                                                    sNext (C_step * M ^ D_step) := by
                                                  refine sb_weaken (sb_ifPop_true hrctr
                                                    (sb_ifPop_true hsa1_clean.2.2.1
                                                    (sb_seq2_0 hsu (sb_seq1 ePushD (sb_seq1 hBA1 (sb_seq2_0 hX1
                                                      (sb_seq1 hM1_sb (sb_seq1 hBA2 (sb_seq2_0 hX2
                                                        (sb_seq1 hZIn (sb_seq2_0 hZ_call (sb_seq1 hFz
                                                          (sb_ret (1 : Fin 2) sNext))))))))))))) ?_
                                                  have hcst : (2 * CX + CZ) * cArgMax ^ max DX DZ + 1500 * cArgMax +
                                                      50 ≤ C_step := by
                                                    dsimp [C_step]; linarith only
                                                  have hPowSum :
                                                      CX * cArgMax ^ max DX DZ * M ^ D_step +
                                                        CX * cArgMax ^ max DX DZ * M ^ D_step +
                                                        CZ * cArgMax ^ max DX DZ * M ^ D_step =
                                                      (2 * CX + CZ) * cArgMax ^ max DX DZ * M ^ D_step := by ring
                                                  have hLinSum :
                                                      500 * cArgMax * M ^ D_step + 500 * cArgMax * M ^ D_step +
                                                        500 * cArgMax * M ^ D_step =
                                                      1500 * cArgMax * M ^ D_step := by ring
                                                  have h50 : 50 ≤ 50 * M ^ D_step := Nat.le_mul_of_pos_right 50 h1M
                                                  have hCmul :
                                                      ((2 * CX + CZ) * cArgMax ^ max DX DZ + 1500 * cArgMax + 50) *
                                                        M ^ D_step ≤ C_step * M ^ D_step :=
                                                    Nat.mul_le_mul_right _ hcst
                                                  have hCMulExp :
                                                      ((2 * CX + CZ) * cArgMax ^ max DX DZ + 1500 * cArgMax + 50) *
                                                        M ^ D_step =
                                                      (2 * CX + CZ) * cArgMax ^ max DX DZ * M ^ D_step +
                                                        1500 * cArgMax * M ^ D_step + 50 * M ^ D_step := by ring
                                                  linarith only [hX1_cost, hPre1_cost, hX2_cost, hMid_cost,
                                                    hZ_cost, hTail_cost, hPowSum, hLinSum, h50, hCmul, hCMulExp]
                                              have hrem_drop : (remRest.drop slotW).length ≤ a.length := by
                                                simp only [List.length_cons] at hrem
                                                rw [List.length_drop]; omega
                                              clear ePushD hBA1 hX1 hM1_sb hBA2 hX2 hZIn hZ_call hFz
                                              have hrec0 := ih Snext (remRest.drop slotW) sNext
                                                (by omega) hSn_len hrem_drop hSn_bd hsN_clean
                                              rcases hrec0 with ⟨sf, hrec, hsf_z, hsf_s, hsf_slen, hsf_sbd,
                                                hsf_lt, hsf_arg, hsf_scr⟩
                                              have hsum : C_step * M ^ D_step + ((r + 1) * (C_step * M ^ D_step) +
                                                2) =
                                                  (r + 1 + 1) * (C_step * M ^ D_step) + 2 := by ring
                                              exact ⟨sf, sb_weaken (sb_loop_step hStep1 hrec) hsum.le,
                                                hsf_z, hsf_s, hsf_slen, hsf_sbd, hsf_lt, hsf_arg, hsf_scr⟩

/-- Compiles `optDecideTowerFn` wrapped over `unpackPairProof` into a clocked `BinaryMachine.Program`. -/
theorem compileOptDecideTower (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat)
    (M_top : ClockedOracleMachine) (tower : List OUPTowerLevel) :
    ∃ (p : BinaryMachine.Program) (ct kt : Nat), ∀ pkt : Word,
      BinaryMachine.evaluate p pkt (bmClock ct kt pkt) =
        some (match unpackPairProof pkt with
          | some (x, a) => optDecideTowerFn p₀ ct₀ kt₀ M_top tower x a
          | none => false) := by
  obtain ⟨pX, cX, kX, hX⟩ := compileExtractTreeS tower
  obtain ⟨pZ, cZ, kZ, cZout, kZout, hZ⟩ := compileZipAppendTower tower.length
  obtain ⟨pD, cD, kD, hD⟩ := compileDTower M_top p₀ ct₀ kt₀ tower
  obtain ⟨CX, DX, hCallX⟩ := sb_callWordFn 34 (extractTreeSFn tower)
    pX cX kX 1 1 hX (rArg := vtArg) (rOut := vtOut) (rIdx := vtIdx) (rTmp := vtWTmp)
    (rCall := vtWCall) (rScr := vtScr) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨CZ, DZ, hCallZ⟩ := sb_callWordFn 34 (zipAppendTowerFn tower.length)
    pZ cZ kZ cZout kZout hZ (rArg := vtArg) (rOut := vtOut) (rIdx := vtIdx) (rTmp := vtWTmp)
    (rCall := vtWCall) (rScr := vtScr) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨CD, DD, hRunD⟩ := sb_runClockedBM_poly pD cD kD 34 vtArg (by decide)
  let tp := towerOptParams M_top tower
  let cR := tp.1; let kR := tp.2.1
  let cSlot := tp.2.2.1; let kSlot := tp.2.2.2.1
  obtain ⟨CRp, DRp, hRp⟩ := sb_polyP_poly (k := 46) cR kR 1 (by omega)
    (rX := vtZ) (rOut := vtRCtr) (rBase := vtBase) (rPow := vtPow) (rScr1 := vtScr) (rScr2 := vtScr2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨CSp, DSp, hSp⟩ := sb_polyP_poly (k := 46) cSlot kSlot 1 (by omega)
    (rX := vtZ) (rOut := vtSlotW) (rBase := vtBase) (rPow := vtPow) (rScr1 := vtScr) (rScr2 := vtScr2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  let cCap : Nat := 10 * (cR + 1) * (2 * tower.length + cSlot + 10) + 50
  let kCap : Nat := kR + kSlot + 1
  let cArgMax : Nat := 50 * cCap + 60
  let D_step : Nat := max (max DX DZ) 1 * max kCap 1
  let C_step : Nat := (2 * CX + CZ) * cArgMax ^ max DX DZ + 2000 * cArgMax + 500
  let D_tot : Nat := max (max (max DRp DSp) (max kR 1 + D_step)) (DD * max kCap 1) + 1
  let C_tot : Nat := CRp + CSp + (cR + 2) * C_step + CD * cArgMax ^ DD + 200 * cArgMax + 4 * tower.length + 100
  let decFn : Word → Bool := fun pkt =>
    match unpackPairProof pkt with
    | some (x, a) => optDecideTowerFn p₀ ct₀ kt₀ M_top tower x a
    | none => false
  refine sbCompileDecider 31 (vtDecideMain pX cX kX pZ cZ kZ pD cD kD cR kR cSlot kSlot tower.length)
    decFn C_tot D_tot (fun pkt => ?_)
  let M := pkt.length + 2
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  let init : SBState 46 := fun i => if i.val = 12 then pkt else []
  have h12 : init vtZ = pkt := rfl
  have hInitZero : ∀ r : Fin 46, r ≠ vtZ → init r = [] := fun r h => by
    dsimp [init]; simp [Fin.val_ne_of_ne h]
  have eu := sb_unpackPairTotal (k := 46) (pkt := vtZ) (rU := vtOut) (rV := vtRem) (rScr := vtScr)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) init
    (hInitZero _ (by decide)) (hInitZero _ (by decide)) (hInitZero _ (by decide))
  rw [h12] at eu
  rcases eu with ⟨su0, hsu0, h0s, _⟩
  cases hup : unpackPairProof pkt with
  | none =>
      rw [hup] at hsu0
      have hdf : decFn pkt = false := by simp [decFn, hup]
      rw [hdf]
      refine ⟨su0, sb_weaken (sb_seq2_1 hsu0 (sb_ret 0 su0)) ?_⟩
      have hMD : M ≤ M ^ D_tot :=
        calc M = M ^ 1 := (Nat.pow_one M).symm
          _ ≤ M ^ D_tot := Nat.pow_le_pow_right hM1 (by dsimp [D_tot]; omega)
      have h1D : 1 ≤ M ^ D_tot := Nat.one_le_pow _ _ hM1
      have hC : 100 ≤ C_tot := by dsimp [C_tot]; omega
      have h20 : 20 * pkt.length + 31 ≤ 100 * M := by dsimp [M]; omega
      calc 20 * pkt.length + 30 + 1 ≤ 100 * M := by omega
        _ ≤ 100 * M ^ D_tot := Nat.mul_le_mul_left 100 hMD
        _ ≤ C_tot * M ^ D_tot := Nat.mul_le_mul_right _ hC
  | some xa =>
      rcases xa with ⟨x, a⟩
      have hxa_len := unpackPairProof_len_le' hup
      rw [hup] at hsu0
      have hsu0_eq := h0s x a hup; subst hsu0_eq
      let s0 := sbUpd (sbUpd (sbUpd init vtZ []) vtOut x) vtRem a
      have hs0_out : s0 vtOut = x := by dsimp [s0]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_self]
      have hs0_z : s0 vtZ = [] := by
        dsimp [s0]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_self]
      have hs0_scr : s0 vtScr = [] := by
        dsimp [s0]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide)]; exact hInitZero _ (by decide)
      have eMv := sb_moveWord (k := 46) (src := vtOut) (dst := vtZ) (scr := vtScr)
        (by decide) (by decide) (by decide) s0 hs0_z hs0_scr
      rw [hs0_out] at eMv
      let s1 := sbUpd (sbUpd s0 vtOut []) vtZ x
      have hs1_z : s1 vtZ = x := by dsimp [s1]; rw [sbUpd_self]
      have hs1_rem : s1 vtRem = a := by
        dsimp [s1, s0]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_self]
      have hs1_other : ∀ r : Fin 46, r ≠ vtZ → r ≠ vtRem → s1 r = [] := fun r h1 h2 => by
        dsimp [s1, s0]
        rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h1)]
        by_cases hO : r = vtOut; · rw [hO, sbUpd_self]
        rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hO), sbUpd_val_ne _ _ (Fin.val_ne_of_ne h2),
          sbUpd_val_ne _ _ (Fin.val_ne_of_ne hO)]
        by_cases hZ : r = vtZ; · rw [hZ, sbUpd_self]
        rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hZ)]; exact hInitZero r hZ
      let n := x.length
      let R := cR * (n + 1) ^ kR
      let slotW := cSlot * (n + 1) ^ kSlot
      have eRp := hRp s1 (hs1_other _ (by decide) (by decide)) (hs1_other _ (by decide) (by decide))
        (hs1_other _ (by decide) (by decide)) (hs1_other _ (by decide) (by decide))
        (hs1_other _ (by decide) (by decide))
      rw [hs1_z] at eRp
      let s2 := sbUpd s1 vtRCtr (List.replicate R true)
      have hs2_z : s2 vtZ = x := by dsimp [s2]; rw [sbUpd_val_ne _ _ (by decide), hs1_z]
      have hs2_other : ∀ r : Fin 46, r ≠ vtZ → r ≠ vtRem → r ≠ vtRCtr → s2 r = [] := fun r a b c => by
        dsimp [s2]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne c)]; exact hs1_other r a b
      have eSp := hSp s2 (hs2_other _ (by decide) (by decide) (by decide))
        (hs2_other _ (by decide) (by decide) (by decide)) (hs2_other _ (by decide) (by decide) (by decide))
        (hs2_other _ (by decide) (by decide) (by decide)) (hs2_other _ (by decide) (by decide) (by decide))
      rw [hs2_z] at eSp
      let s3 := sbUpd s2 vtSlotW (List.replicate slotW true)
      have eSw := sb_pushWord (k := 46) vtS (encTowerS (List.replicate tower.length [])) s3
      have hs3_s : s3 vtS = [] := by
        dsimp [s3]; rw [sbUpd_val_ne _ _ (by decide)]; exact hs2_other _ (by decide) (by decide) (by decide)
      rw [hs3_s, List.append_nil] at eSw
      let s4 := sbUpd s3 vtS (encTowerS (List.replicate tower.length []))
      have hs4_clean : VTClean x (encTowerS (List.replicate tower.length [])) a
          (List.replicate R true) (List.replicate slotW true) s4 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · dsimp [s4, s3, s2]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
            sbUpd_val_ne _ _ (by decide), hs1_z]
        · dsimp [s4]; rw [sbUpd_self]
        · dsimp [s4, s3, s2]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
            sbUpd_val_ne _ _ (by decide), hs1_rem]
        · dsimp [s4, s3, s2]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), sbUpd_self]
        · dsimp [s4, s3]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_self]
        · intro r ha hb hc hd he
          dsimp [s4, s3]
          rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hb), sbUpd_val_ne _ _ (Fin.val_ne_of_ne he)]
          exact hs2_other r ha hc hd
      have hM_tw : 2 * tower.length ≤ cCap * M ^ kCap := by
        have h1K : 1 ≤ M ^ kCap := Nat.one_le_pow _ _ hM1
        have hcR1 : 1 ≤ cR + 1 := Nat.succ_pos cR
        have hc : 2 * tower.length ≤ cCap := by dsimp [cCap]; nlinarith only [hcR1]
        nlinarith only [hc, h1K]
      have hM_sw : slotW ≤ cCap * (n + 1) ^ kCap := by
        have h1 : (n + 1) ^ kSlot ≤ (n + 1) ^ kCap :=
          Nat.pow_le_pow_right (Nat.succ_pos n) (by dsimp [kCap]; omega)
        have hcR1 : 1 ≤ cR + 1 := Nat.succ_pos cR
        have h2 : cSlot ≤ cCap := by dsimp [cCap]; nlinarith only [hcR1]
        exact Nat.mul_le_mul h2 h1
      have hnM : n + 1 ≤ M := by dsimp [M, n]; omega
      have hxM : x.length ≤ cCap * M ^ kCap := by
        have h1K : 1 ≤ M ^ kCap := Nat.one_le_pow _ _ hM1
        have hlin : M ≤ M ^ kCap :=
          calc M = M ^ 1 := (Nat.pow_one M).symm
            _ ≤ M ^ kCap := Nat.pow_le_pow_right hM1 (by dsimp [kCap]; omega)
        have hc : 1 ≤ cCap := by dsimp [cCap]; omega
        nlinarith only [hnM, hlin, hc, h1K]
      have hW_M : slotW ≤ cCap * M ^ kCap :=
        le_trans hM_sw (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hnM _))
      have hR_cap : (R + 1) * (2 * tower.length + slotW) ≤ cCap * M ^ kCap := by
        have hR1 : R + 1 ≤ (cR + 1) * (n + 1) ^ kR := by
          have : 1 ≤ (n + 1) ^ kR := Nat.one_le_pow _ _ (Nat.succ_pos n)
          have hadd : (cR + 1) * (n + 1) ^ kR = cR * (n + 1) ^ kR + (n + 1) ^ kR := by ring
          dsimp [R]; omega
        have hm1 := Nat.mul_le_mul hR1
          (show 2 * tower.length + slotW ≤ (2 * tower.length + cSlot + 2) * (n + 1) ^ kSlot by
            have h1s : 1 ≤ (n + 1) ^ kSlot := Nat.one_le_pow _ _ (Nat.succ_pos n)
            have hadd : (2 * tower.length + cSlot + 2) * (n + 1) ^ kSlot =
                (2 * tower.length + 2) * (n + 1) ^ kSlot + cSlot * (n + 1) ^ kSlot := by ring
            have htw : 2 * tower.length ≤ (2 * tower.length + 2) * (n + 1) ^ kSlot := by
              nlinarith only [h1s]
            dsimp [slotW]; omega)
        have hpow : (n + 1) ^ kR * (n + 1) ^ kSlot ≤ M ^ kCap := by
          rw [← Nat.pow_add]
          exact le_trans (Nat.pow_le_pow_left hnM _) (Nat.pow_le_pow_right hM1 (by dsimp [kCap]; omega))
        calc (R + 1) * (2 * tower.length + slotW)
            ≤ ((cR + 1) * (n + 1) ^ kR) * ((2 * tower.length + cSlot + 2) * (n + 1) ^ kSlot) := hm1
          _ = (cR + 1) * (2 * tower.length + cSlot + 2) * ((n + 1) ^ kR * (n + 1) ^ kSlot) := by ring
          _ ≤ cCap * M ^ kCap := by
              refine Nat.mul_le_mul ?_ hpow
              dsimp [cCap]; nlinarith only
      have hS0_bd : (encTowerS (List.replicate tower.length [])).length ≤
          (R - R + 1) * (2 * tower.length + slotW) := by
        rw [encTowerEmpty_len, Nat.sub_self, Nat.zero_add, Nat.one_mul]; omega
      have hM_eq : (pairPacket x a).length + 2 = M := by
        dsimp [M]; rw [unpackPairProof_eq_pair' hup]
      obtain ⟨sf, hloop_sb, hsf_z, hsf_s, _, hsf_sbd, hsf_lt, hsf_arg, hsf_scr⟩ :=
        vtExtractLoop_spec tower pX cX kX CX DX hCallX pZ cZ kZ CZ DZ hCallZ cR kR cSlot kSlot x a
          R (List.replicate tower.length []) a s4 (le_refl R) List.length_replicate
          (le_refl a.length) hS0_bd hs4_clean
      rw [hM_eq] at hloop_sb
      change SB (.loop (vtRunExtractRoundStep pX cX kX pZ cZ kZ tower.length)) s4 0 sf
        ((R + 1) * (C_step * M ^ D_step) + 2) at hloop_sb
      rw [encTowerEmpty_len] at eSw
      have epk := sb_packPair (k := 46) (u := vtZ) (r_v := vtS) (out := vtArg) (scr := vtScr)
        (by decide) (by decide) (by decide) (by decide) (by decide) sf hsf_scr
      rw [hsf_z, hsf_s, hsf_arg, List.append_nil] at epk
      let Sfin := extractRoundsS tower slotW R (List.replicate tower.length []) a
      let sFin := sbUpd sf vtArg (pairPacket x (encTowerS Sfin))
      have hRun := hRunD sFin (fun r' hr' => by
        dsimp [sFin]; rw [sbUpd_val_ne _ _ (vt_lt12_val_ne hr' (by decide))]; exact hsf_lt r' hr')
      have hsFin_arg : sFin vtArg = pairPacket x (encTowerS Sfin) := by dsimp [sFin]; rw [sbUpd_self]
      rw [hsFin_arg, hD x (encTowerS Sfin)] at hRun
      have hdec_eq : decFn pkt =
          decide (M_top.eval (evalBTower p₀ ct₀ kt₀ tower (encTowerS Sfin)) x = some true) := by
        simp [decFn, hup, optDecideTowerFn, tp, cR, kR, cSlot, kSlot, n, R, slotW, Sfin]
      rw [hdec_eq]
      have hret_sb : ∃ st',
          SB (sbSeq3 (sbRunClockedBM pD cD kD 34 vtArg) (sbRet (1 : Fin 2)) (sbRet (0 : Fin 2))
            (sbRet (0 : Fin 2))) sFin
            (if decide (M_top.eval (evalBTower p₀ ct₀ kt₀ tower (encTowerS Sfin)) x = some true) then 1 else 0)
            st' (CD * ((pairPacket x (encTowerS Sfin)).length + 2) ^ DD + 1) := by
        cases hEv : decide (M_top.eval (evalBTower p₀ ct₀ kt₀ tower (encTowerS Sfin)) x = some true) with
        | true =>
            rw [hEv] at hRun; simp only [↓reduceIte]
            exact ⟨sFin, sb_seq3_0 hRun (sb_ret (1 : Fin 2) sFin)⟩
        | false =>
            rw [hEv] at hRun; simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨sFin, sb_seq3_1 hRun (sb_ret (0 : Fin 2) sFin)⟩
      rcases hret_sb with ⟨st', hret_sb⟩
      refine ⟨st', sb_weaken (sb_seq2_0 hsu0 (sb_seq1 eMv (sb_seq1 eRp (sb_seq1 eSp (sb_seq1 eSw
        (sb_seq1 hloop_sb (sb_seq1 epk hret_sb))))))) ?_⟩
      have hRp_bd : CRp * (x.length + 1) ^ DRp ≤ CRp * M ^ D_tot :=
        Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left hnM _)
          (Nat.pow_le_pow_right hM1 (by dsimp [D_tot]; omega)))
      have hSp_bd : CSp * (x.length + 1) ^ DSp ≤ CSp * M ^ D_tot :=
        Nat.mul_le_mul_left _ (le_trans (Nat.pow_le_pow_left hnM _)
          (Nat.pow_le_pow_right hM1 (by dsimp [D_tot]; omega)))
      have hR1_bd : R + 1 ≤ (cR + 1) * M ^ max kR 1 := by
        have h1K : 1 ≤ M ^ max kR 1 := Nat.one_le_pow _ _ hM1
        have hkR_bd : (n + 1) ^ kR ≤ M ^ max kR 1 :=
          le_trans (Nat.pow_le_pow_left hnM _) (Nat.pow_le_pow_right hM1 (le_max_left _ _))
        have hRc : cR * (n + 1) ^ kR ≤ cR * M ^ max kR 1 := Nat.mul_le_mul_left _ hkR_bd
        have hadd : (cR + 1) * M ^ max kR 1 = cR * M ^ max kR 1 + M ^ max kR 1 := by ring
        dsimp [R]; omega
      have hLoop_bd : (R + 1) * (C_step * M ^ D_step) ≤ (cR + 1) * C_step * M ^ D_tot := by
        have h1 := Nat.mul_le_mul_right (C_step * M ^ D_step) hR1_bd
        have hpow : M ^ max kR 1 * M ^ D_step ≤ M ^ D_tot := by
          rw [← Nat.pow_add]
          exact Nat.pow_le_pow_right hM1 (by dsimp [D_tot]; omega)
        calc (R + 1) * (C_step * M ^ D_step)
            ≤ ((cR + 1) * M ^ max kR 1) * (C_step * M ^ D_step) := h1
          _ = (cR + 1) * C_step * (M ^ max kR 1 * M ^ D_step) := by ring
          _ ≤ (cR + 1) * C_step * M ^ D_tot := Nat.mul_le_mul_left _ hpow
      have hD_cost : CD * ((pairPacket x (encTowerS Sfin)).length + 2) ^ DD ≤ CD * cArgMax ^ DD * M ^ D_tot := by
        have hSfin_bd : (encTowerS Sfin).length ≤ cCap * M ^ kCap := le_trans hsf_sbd hR_cap
        have h1K : 1 ≤ M ^ kCap := Nat.one_le_pow _ _ hM1
        have hpk_bd : (pairPacket x (encTowerS Sfin)).length + 2 ≤ cArgMax * M ^ kCap := by
          rw [pairPacket_length]
          have hc : 3 * cCap + 3 ≤ cArgMax := by dsimp [cArgMax]; omega
          have : (3 * cCap + 3) * M ^ kCap ≤ cArgMax * M ^ kCap := Nat.mul_le_mul_right _ hc
          nlinarith only [hxM, hSfin_bd, h1K, this]
        have hDa := vtArg_poly_cost CD DD _ (cArgMax * M ^ kCap) cArgMax kCap M hpk_bd le_rfl hM1
        have hDD : M ^ (DD * kCap) ≤ M ^ D_tot := by
          apply Nat.pow_le_pow_right hM1
          dsimp [D_tot]
          exact le_trans (Nat.mul_le_mul_left _ (le_max_left _ _)) (le_trans (le_max_right _ _) (Nat.le_succ _))
        calc CD * ((pairPacket x (encTowerS Sfin)).length + 2) ^ DD
            ≤ CD * cArgMax ^ DD * M ^ (DD * kCap) := hDa
          _ ≤ CD * cArgMax ^ DD * M ^ D_tot := Nat.mul_le_mul_left _ hDD
      have hPk_cost : 14 * x.length + 7 * (encTowerS Sfin).length + 20 ≤ 100 * cArgMax * M ^ D_tot := by
        have hSfin_bd : (encTowerS Sfin).length ≤ cCap * M ^ kCap := le_trans hsf_sbd hR_cap
        have h1K : 1 ≤ M ^ kCap := Nat.one_le_pow _ _ hM1
        have hMD : M ^ kCap ≤ M ^ D_tot := by
          apply Nat.pow_le_pow_right hM1
          dsimp [D_tot]
          have hKD : kCap ≤ D_step :=
            le_trans (le_max_left kCap 1) (Nat.le_mul_of_pos_left _ (by omega))
          omega
        have hc : 21 * cCap + 20 ≤ 100 * cArgMax := by dsimp [cArgMax, cCap]; omega
        have : (21 * cCap + 20) * M ^ kCap ≤ 100 * cArgMax * M ^ D_tot :=
          Nat.mul_le_mul hc hMD
        nlinarith only [hxM, hSfin_bd, h1K, this]
      have h1D : 1 ≤ M ^ D_tot := Nat.one_le_pow _ _ hM1
      have hMD : M ≤ M ^ D_tot :=
        calc M = M ^ 1 := (Nat.pow_one M).symm
          _ ≤ M ^ D_tot := Nat.pow_le_pow_right hM1 (by dsimp [D_tot]; omega)
      have hPre_cost : 20 * pkt.length + 30 + (6 * x.length + 4) + (2 * tower.length + 1) + 5 ≤
          60 * M ^ D_tot + 2 * tower.length * M ^ D_tot := by
        have hlin : 20 * pkt.length + 6 * x.length + 40 ≤ 60 * M := by dsimp [M]; omega
        have h2t : 2 * tower.length ≤ 2 * tower.length * M ^ D_tot := Nat.le_mul_of_pos_right _ h1D
        nlinarith only [hlin, hMD, h2t]
      have hC_sum : CRp + CSp + (cR + 1) * C_step + CD * cArgMax ^ DD + 100 * cArgMax +
          2 * tower.length + 60 ≤ C_tot := by
        have hcs : (cR + 1) * C_step ≤ (cR + 2) * C_step := Nat.mul_le_mul_right _ (by linarith only)
        dsimp [C_tot]; linarith only [hcs]
      have hC_mul : (CRp + CSp + (cR + 1) * C_step + CD * cArgMax ^ DD + 100 * cArgMax +
          2 * tower.length + 60) * M ^ D_tot ≤ C_tot * M ^ D_tot :=
        Nat.mul_le_mul_right _ hC_sum
      have hC_exp : (CRp + CSp + (cR + 1) * C_step + CD * cArgMax ^ DD + 100 * cArgMax +
          2 * tower.length + 60) * M ^ D_tot =
          CRp * M ^ D_tot + CSp * M ^ D_tot + (cR + 1) * C_step * M ^ D_tot +
            CD * cArgMax ^ DD * M ^ D_tot + 100 * cArgMax * M ^ D_tot +
            2 * tower.length * M ^ D_tot + 60 * M ^ D_tot := by ring
      have hMa : pkt.length + 2 = M := rfl
      have hSfin_eq :
          extractRoundsS tower (cSlot * (x.length + 1) ^ kSlot) R (List.replicate tower.length []) a = Sfin := rfl
      rw [hMa]
      rw [hSfin_eq] at epk
      linarith only [hRp_bd, hSp_bd, hLoop_bd, hD_cost, hPk_cost, hPre_cost, h1D, hC_mul, hC_exp]


open Classical in
/-- **`P^{prOUH} ⊆ P/OptP` (`TR26-352` Theorem 5.1, `OptP` Collapse Core):**
any language in `InBM_P_prOUH` is decided by a polynomial-time verifier using lexicographically
maximal polynomial-length `OptP` advice (`InBM_P_OptP`). -/
theorem inBM_P_prOUH_implies_inBM_P_OptP {L : Word → Bool} (hL : InBM_P_prOUH L) :
    InBM_P_OptP L := by
  rcases hL with ⟨O_yes, O_no, ⟨k, hk⟩, M_top, hM⟩
  obtain ⟨tower, p₀, ct₀, kt₀, _, hspec⟩ := inBM_prOUHK_to_tower hk
  obtain ⟨pV, ctV, ktV, hV⟩ := compileOptVerifyTower p₀ ct₀ kt₀ M_top tower
  obtain ⟨pD, ctD, ktD, hD⟩ := compileOptDecideTower p₀ ct₀ kt₀ M_top tower
  let tp := towerOptParams M_top tower
  let cwOpt := tp.2.2.2.2.1
  let kwOpt := tp.2.2.2.2.2
  have hcw_pos : 1 ≤ cwOpt := by
    dsimp [cwOpt, tp, towerOptParams]
    omega
  have hAdv : ∀ n : Nat, ∃ a : Word,
      a.length = cwOpt * (n + 1) ^ kwOpt ∧
      optVerifyTowerFn p₀ ct₀ kt₀ M_top tower (List.replicate n true) a = true ∧
      ∀ b : Word, b.length = cwOpt * (n + 1) ^ kwOpt → wordLexLt a b = true →
        optVerifyTowerFn p₀ ct₀ kt₀ M_top tower (List.replicate n true) b = false := by
    intro n
    let len := cwOpt * (n + 1) ^ kwOpt
    have hlen_pos : 1 ≤ len := by
      have h1 : 1 ≤ (n + 1) ^ kwOpt := Nat.one_le_pow _ _ (Nat.succ_pos n)
      exact le_trans hcw_pos (Nat.le_mul_of_pos_right _ h1)
    let a₀ := List.replicate len false
    have ha₀_len : a₀.length = len := List.length_replicate
    have ha₀_acc : optVerifyTowerFn p₀ ct₀ kt₀ M_top tower (List.replicate n true) a₀ = true := by
      have hlen_eq : a₀.length =
          (towerOptParams M_top tower).2.2.2.2.1 * ((List.replicate n true).length + 1) ^
            (towerOptParams M_top tower).2.2.2.2.2 := by
        simp only [a₀, List.length_replicate, len, cwOpt, kwOpt, tp]
      dsimp only [optVerifyTowerFn]
      rw [hlen_eq, bne_self_eq_false]
      simp only [Bool.false_eq_true, ↓reduceIte, List.length_replicate]
      exact verifyTowerRounds_allFalse p₀ ct₀ kt₀ M_top tower n (tp.2.2.1 * (n + 1) ^ tp.2.2.2.1)
        (tp.1 * (n + 1) ^ tp.2.1) (List.replicate tower.length []) len (Or.inr hlen_pos)
    exact exists_lexMax_accepted' len
      (fun a => optVerifyTowerFn p₀ ct₀ kt₀ M_top tower (List.replicate n true) a) ⟨a₀, ha₀_len, ha₀_acc⟩
  let adv : Nat → Word := fun n => Classical.choose (hAdv n)
  let dec : Word → Bool := fun pkt =>
    match unpackPairProof pkt with
    | some (x, a) => optDecideTowerFn p₀ ct₀ kt₀ M_top tower x a
    | none => false
  refine ⟨dec, adv, ⟨pD, ctD, ktD, hD⟩, ⟨pV, cwOpt, kwOpt, ctV, ktV, fun n => ?_⟩, fun x => ?_⟩
  · obtain ⟨hlen, hacc, hmax⟩ := Classical.choose_spec (hAdv n)
    refine ⟨hlen, ?_, fun b hb hlt => ?_⟩
    · rw [hV (List.replicate n true) (adv n), hacc]
    · rw [hV (List.replicate n true) b, hmax b hb hlt]
  · obtain ⟨hlen, hacc, hmax⟩ := Classical.choose_spec (hAdv x.length)
    dsimp only [dec]
    rw [unpackPairProof_pairProof]
    have hmax' : ∀ b : Word, b.length = (adv x.length).length → wordLexLt (adv x.length) b = true →
        optVerifyTowerFn p₀ ct₀ kt₀ M_top tower (List.replicate x.length true) b = false := by
      intro b hb hlt
      rw [hlen] at hb
      exact hmax b hb hlt
    exact optVerifyTower_lexMax_sound p₀ ct₀ kt₀ M_top tower O_yes O_no L hspec hM
      x.length (adv x.length) hlen hacc hmax' x rfl

/-- **`P^{prOUH} ⊆ OGTD[NP]` (`TR26-352` Theorem 5.1):**
combining `inBM_P_prOUH_implies_inBM_P_OptP` with Lemma 3.1 / Corollary 3.2 (`P/OptP = OGTD[NP]`). -/
theorem inBM_P_prOUH_implies_inBM_OGTD_NP {L : Word → Bool} (hL : InBM_P_prOUH L) :
    InBM_OGTD_NP L :=
  (cor_3_2_ogtd_np_eq_p_optp L).1.mpr (inBM_P_prOUH_implies_inBM_P_OptP hL)

/-- **Hirsch `TR26-352` Theorem 5.1 (`OUH_• ⊆ P^{prOUH} ⊆ OGTD[NP]`):**
every language in the loose-access input-oblivious unambiguous hierarchy `OUH_•` admits
oblivious generator-tester decidability with an `NP` oracle (`OGTD[NP]`). -/
theorem thm_5_1_prouh_subset_ogtd_np {L : Word → Bool} (hL : InBM_OUH_Bullet L) :
    InBM_OGTD_NP L :=
  inBM_P_prOUH_implies_inBM_OGTD_NP (inBM_OUH_Bullet_implies_inBM_P_prOUH hL)

end CompileOptDecideTowerAndThm51

end PNP.UniformOUHLooseDecide
