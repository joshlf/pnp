import PNP.UniformOUHTallyClosure

/-!
# Uniform Clocked `BinaryMachine` `OUH` Collapse and Canonical `OGTD[NP]` Equivalence

This module continues `PNP.UniformOUHTallyClosure`, formalizing two core structural results of
Edward A. Hirsch (`ECCC TR26-352`, 2026) directly on uniform clocked `BinaryMachine.Program`s and
`ClockedOracleMachine`s:

1. **Theorem 4.1 & Corollary 4.2 (`thm_4_1_ouh_subset_p_tally_np`,
   `cor_4_2_ouh_subset_p_parallel_onp`):** Every language in `OUH = ⋃_k OUΣ_k^P` is decidable in
   `P^T` for a single tally language `T ∈ TALLY ∩ NP`, and hence in `P_∥^{ONP}` (combining
   with Proposition 2.6 and Lemma 2.7 from `UniformOUHTallyCollapse` / `UniformOUHTallyClosure`).
2. **Section 3 First Half (`inBM_OUGTD_ONP_coONP_implies_inBM_OGTD_ONP`,
   `inBM_OGTD_ONP_implies_inBM_OGTD_NP`):** Establishes `OUGTD[FP^{ONP}, coONP, P] ⊆ OGTD[ONP] ⊆ OGTD[NP]`
   along with reusable `BinaryMachine` stack-block helpers (`sbAllFalseDestr`, `sbPopBits`, `sbDropBits`)
   and lexicographic word lemmas; `PNP.UniformOUHCanonicalOptP` completes `lem_3_1_ogtd_np_canonical`
   and `cor_3_2_ogtd_np_eq_p_optp` (`OGTD[NP] = P/OptP`).
-/

namespace PNP.UniformOUHCanonicalCollapse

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

/-! ## Section 1 (`§4`): Collapsing `OUH` into `P^{TALLY ∩ NP}` and `P_∥^{ONP}` -/

section OUHToTallyNPAndParallelONP

private abbrev urX12 : Fin 36 := ⟨12, by omega⟩
private abbrev urTbl13 : Fin 36 := ⟨13, by omega⟩
private abbrev urTbl24 : Fin 36 := ⟨24, by omega⟩
private abbrev urZ : Fin 36 := ⟨25, by omega⟩
private abbrev urV : Fin 36 := ⟨26, by omega⟩
private abbrev urPkt : Fin 36 := ⟨27, by omega⟩
private abbrev urCode : Fin 36 := ⟨28, by omega⟩
private abbrev urX : Fin 36 := ⟨29, by omega⟩
private abbrev urW : Fin 36 := ⟨30, by omega⟩
private abbrev urOut1 : Fin 36 := ⟨31, by omega⟩
private abbrev urOut2 : Fin 36 := ⟨32, by omega⟩
private abbrev urBase : Fin 36 := ⟨33, by omega⟩
private abbrev urPow : Fin 36 := ⟨34, by omega⟩
private abbrev urScr : Fin 36 := ⟨35, by omega⟩

private lemma evalTallyRet_spec {M : ClockedOracleMachine} {CE DE : Nat}
    (hEv : ∀ (st : SBState (11 + 25)),
      (∀ r : Fin (11 + 25), r.val < 12 → st r = []) →
      (∀ r : Fin (11 + 25), 13 ≤ r.val → r.val < 24 → st r = []) →
      let tbl := st ⟨24, by omega⟩
      let tallyO : Word → Bool := fun q =>
        decide (q = List.replicate q.length true) && tbl.getD q.length false
      SB (sbEvalOracle M 11 (sbTallyLookup 11)) st
        (if decide (M.eval tallyO (st ⟨12, by omega⟩) = some true) then 0 else 1)
        st (CE * ((st ⟨12, by omega⟩).length + tbl.length + 2) ^ DE))
    (st : SBState 36) (pkt tbl : Word)
    (h0 : ∀ r : Fin 36, r.val < 12 → st r = [])
    (hm : ∀ r : Fin 36, 13 ≤ r.val → r.val < 24 → st r = [])
    (h12 : st urX12 = pkt) (h24 : st urTbl24 = tbl) :
    let tallyO : Word → Bool := fun q =>
      decide (q = List.replicate q.length true) && tbl.getD q.length false
    SB (sbSeq2 (sbEvalOracle M 11 (sbTallyLookup 11)) (sbRet (1 : Fin 2)) (sbRet (0 : Fin 2))) st
      (if decide (M.eval tallyO pkt = some true) then 1 else 0)
      st (CE * (pkt.length + tbl.length + 2) ^ DE + 1) := by
  have e_ev := hEv st h0 hm
  have hs12 : st ⟨12, by omega⟩ = pkt := h12
  have hs24 : st ⟨24, by omega⟩ = tbl := h24
  dsimp only at e_ev
  rw [hs12, hs24] at e_ev
  change SB (sbEvalOracle M 11 (sbTallyLookup 11)) st
    (if decide (M.eval (fun q => decide (q = List.replicate q.length true) && tbl.getD q.length false)
      pkt = some true) = true then 0 else 1)
    st (CE * (pkt.length + tbl.length + 2) ^ DE) at e_ev
  intro tallyO
  cases hMb : decide (M.eval tallyO pkt = some true) with
  | false =>
      have hif : (if decide (M.eval tallyO pkt = some true) = true then (0 : Fin 2) else 1) = 1 := by
        rw [hMb]; rfl
      rw [hif] at e_ev
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact sb_seq2_1 e_ev (sb_ret 0 st)
  | true =>
      have hif : (if decide (M.eval tallyO pkt = some true) = true then (0 : Fin 2) else 1) = 0 := by
        rw [hMb]; rfl
      rw [hif] at e_ev
      simp only [↓reduceIte]
      exact sb_seq2_0 e_ev (sb_ret 1 st)

open Classical in
/-- Tally oracle language encoding bits and length predicates of the unique oblivious witness for
slice `n` of an `OUP^T` problem (`TR26-352` Theorem 4.1). -/
noncomputable def oupWitnessBitTally (M : ClockedOracleMachine) (T : Word → Bool)
    (cw kw : Nat) : Word → Bool :=
  fun z => decide (z = List.replicate z.length true) &&
    decide (∃ n j : Nat, ∃ b : Bool, ∃ x w : Word,
      z.length = pack2 n (2 * j + (if b then 1 else 0)) ∧
      x.length = n ∧ w.length ≤ cw * (n + 1) ^ kw ∧
      M.eval T (pairPacket x w) = some true ∧
      (if b then w.getD j false else decide (j < w.length)) = true)

private def uOupEvalBody (M : ClockedOracleMachine) : StackBlock 36 2 :=
  sbSeq2 (sbEvalOracle M 11 (sbTallyLookup 11)) (sbRet 1) (sbRet 0)

private def uOupBitCheckBlock (M : ClockedOracleMachine) : StackBlock 36 2 :=
  sbSeq2 (sbHalveParity 36 urCode urOut1 urScr)
    (sbSeq1 (.push urOut1 true)
      (sbSeq2 (sbUnaryLeClean 36 urOut1 urW urScr) (uOupEvalBody M) (sbRet 0)))
    (sbSeq2 (sbIndexBoolList 36 urOut1 urW urScr) (uOupEvalBody M) (sbRet 0))

private def uOupPolyBlock (M : ClockedOracleMachine) (cw kw : Nat) : StackBlock 36 2 :=
  sbSeq2 (sbCheckPack2Eq 36 urX urCode urZ urOut1 urOut2 urBase urScr)
    (sbSeq2 (sbCheckPolyLen true 36 cw kw urX urW urOut1 urOut2 urBase urPow urScr urZ)
      (uOupBitCheckBlock M) (sbRet 0))
    (sbRet 0)

private def uOupUnpackInnerBlock (M : ClockedOracleMachine) (cw kw : Nat) : StackBlock 36 2 :=
  sbSeq2 (sbUnpackPairTotal 36 urV urPkt urCode urScr)
    (sbSeq1 (sbCopyWord 36 urPkt urX12 urScr)
      (sbSeq2 (sbUnpackPairTotal 36 urPkt urX urW urScr)
        (uOupPolyBlock M cw kw) (sbRet 0)))
    (sbRet 0)

private def uOupDecBlock (M : ClockedOracleMachine) (cw kw : Nat) : StackBlock 36 2 :=
  sbSeq1 (sbMoveWord 36 urTbl13 urTbl24 urScr)
    (sbSeq2 (sbUnpackPairTotal 36 urX12 urZ urV urScr)
      (sbSeq1 (sbCopyWord 36 urZ urOut1 urScr)
        (sbSeq2 (sbAllTrueDestr 36 urOut1 urScr)
          (uOupUnpackInnerBlock M cw kw) (sbRet 0)))
      (sbRet 0))

private lemma uOupBitCheck_spec {M : ClockedOracleMachine} {CE DE : Nat}
    (hEv : ∀ (st : SBState (11 + 25)),
      (∀ r : Fin (11 + 25), r.val < 12 → st r = []) →
      (∀ r : Fin (11 + 25), 13 ≤ r.val → r.val < 24 → st r = []) →
      let tbl := st ⟨24, by omega⟩
      let tallyO : Word → Bool := fun q =>
        decide (q = List.replicate q.length true) && tbl.getD q.length false
      SB (sbEvalOracle M 11 (sbTallyLookup 11)) st
        (if decide (M.eval tallyO (st ⟨12, by omega⟩) = some true) then 0 else 1)
        st (CE * ((st ⟨12, by omega⟩).length + tbl.length + 2) ^ DE))
    (st : SBState 36) (codeW w pkt tbl : Word)
    (h0 : ∀ r : Fin 36, r.val < 12 → st r = [])
    (hm : ∀ r : Fin 36, 13 ≤ r.val → r.val < 24 → st r = [])
    (hCode : st urCode = codeW) (hW : st urW = w)
    (hOut1 : st urOut1 = []) (hScr : st urScr = [])
    (h12 : st urX12 = pkt) (h24 : st urTbl24 = tbl) :
    let tallyO : Word → Bool := fun q =>
      decide (q = List.replicate q.length true) && tbl.getD q.length false
    let cond : Bool :=
      (if codeW.length % 2 = 0 then decide (codeW.length / 2 < w.length)
       else w.getD (codeW.length / 2) false) &&
      decide (M.eval tallyO pkt = some true)
    ∃ st', SB (uOupBitCheckBlock M) st (if cond then 1 else 0) st'
      (8 * codeW.length + 4 * w.length + 30 + CE * (pkt.length + tbl.length + 2) ^ DE) := by
  intro tallyO cond
  have e_hlv := sb_halveParity (k := 36) (rIn := urCode) (rHalf := urOut1) (rFlag := urScr)
    (by decide) (by decide) (by decide) st hScr
  rw [hCode, hOut1, List.append_nil] at e_hlv
  let s1 := sbUpd (sbUpd st urCode []) urOut1 (List.replicate (codeW.length / 2) true)
  have hs1_ne : ∀ r : Fin 36, r ≠ urCode → r ≠ urOut1 → s1 r = st r := by
    intro r hc ho; dsimp [s1]
    rw [sbUpd_val_ne _ _ (fun h => ho (Fin.ext h)), sbUpd_val_ne _ _ (fun h => hc (Fin.ext h))]
  have hs1_W : s1 urW = w := by rw [hs1_ne _ (by decide) (by decide), hW]
  have hs1_Scr : s1 urScr = [] := by rw [hs1_ne _ (by decide) (by decide), hScr]
  have hs1_Out1 : s1 urOut1 = List.replicate (codeW.length / 2) true := by
    dsimp [s1]; rw [sbUpd_self]
  by_cases hpar : codeW.length % 2 = 0
  · simp only [hpar, ↓reduceIte] at e_hlv
    have e_push := sb_push urOut1 true s1
    let s2 := sbUpd s1 urOut1 (true :: s1 urOut1)
    have hs2_ne : ∀ r : Fin 36, r ≠ urOut1 → s2 r = s1 r := by
      intro r ho; dsimp [s2]; exact sbUpd_val_ne _ _ (fun h => ho (Fin.ext h))
    have e_cmp := sb_unaryLeClean (k := 36) (rA := urOut1) (rB := urW) (rScr := urScr)
      (by decide) (by decide) (by decide) s2 (by rw [hs2_ne _ (by decide), hs1_Scr])
    have hs2_Out1_len : (s2 urOut1).length = codeW.length / 2 + 1 := by
      dsimp [s2]; rw [sbUpd_self, hs1_Out1]; simp
    have hs2_W : s2 urW = w := by rw [hs2_ne _ (by decide), hs1_W]
    rw [hs2_Out1_len, hs2_W] at e_cmp
    have hle_iff : (codeW.length / 2 + 1 ≤ w.length) ↔ (codeW.length / 2 < w.length) := by omega
    simp only [hle_iff] at e_cmp
    by_cases hlt : codeW.length / 2 < w.length
    · simp only [hlt, ↓reduceIte] at e_cmp
      let s3 := sbUpd (sbUpd s2 urOut1 []) urW []
      have hs3_ne : ∀ r : Fin 36, r ≠ urOut1 → r ≠ urW → s3 r = s2 r := by
        intro r ho hw; dsimp [s3]
        rw [sbUpd_val_ne _ _ (fun h => hw (Fin.ext h)), sbUpd_val_ne _ _ (fun h => ho (Fin.ext h))]
      have e_ev := evalTallyRet_spec hEv s3 pkt tbl
        (fun r hr => by
          rw [hs3_ne _ (by dsimp [urOut1]; omega) (by dsimp [urW]; omega),
            hs2_ne _ (by dsimp [urOut1]; omega),
            hs1_ne _ (by dsimp [urCode]; omega) (by dsimp [urOut1]; omega)]
          exact h0 r hr)
        (fun r h1 h2 => by
          rw [hs3_ne _ (by dsimp [urOut1]; omega) (by dsimp [urW]; omega),
            hs2_ne _ (by dsimp [urOut1]; omega),
            hs1_ne _ (by dsimp [urCode]; omega) (by dsimp [urOut1]; omega)]
          exact hm r h1 h2)
        (by rw [hs3_ne _ (by decide) (by decide), hs2_ne _ (by decide),
              hs1_ne _ (by decide) (by decide), h12])
        (by rw [hs3_ne _ (by decide) (by decide), hs2_ne _ (by decide),
              hs1_ne _ (by decide) (by decide), h24])
      have hcond : cond = decide (M.eval tallyO pkt = some true) := by
        simp only [cond, hpar, ↓reduceIte, decide_eq_true hlt, Bool.true_and]
      rw [hcond]
      refine ⟨s3, sb_weaken (sb_seq2_0 e_hlv (sb_seq1 e_push (sb_seq2_0 e_cmp e_ev))) ?_⟩
      omega
    · simp only [hlt, ↓reduceIte] at e_cmp
      have hcond : cond = false := by
        simp only [cond, hpar, ↓reduceIte, decide_eq_false hlt, Bool.false_and]
      rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, sb_weaken (sb_seq2_0 e_hlv (sb_seq1 e_push (sb_seq2_1 e_cmp (sb_ret 0 _)))) ?_⟩
      omega
  · simp only [hpar, ↓reduceIte] at e_hlv
    have e_idx := sb_indexBoolList (k := 36) (rIdx := urOut1) (rLst := urW) (rFlag := urScr)
      (by decide) (by decide) (by decide) s1 hs1_Scr
    rw [hs1_W, hs1_Out1, List.length_replicate] at e_idx
    by_cases hget : w.getD (codeW.length / 2) false = true
    · simp only [hget, ↓reduceIte] at e_idx
      let s3 := sbUpd (sbUpd s1 urOut1 []) urW []
      have hs3_ne : ∀ r : Fin 36, r ≠ urOut1 → r ≠ urW → s3 r = s1 r := by
        intro r ho hw; dsimp [s3]
        rw [sbUpd_val_ne _ _ (fun h => hw (Fin.ext h)), sbUpd_val_ne _ _ (fun h => ho (Fin.ext h))]
      have e_ev := evalTallyRet_spec hEv s3 pkt tbl
        (fun r hr => by
          rw [hs3_ne _ (by dsimp [urOut1]; omega) (by dsimp [urW]; omega),
            hs1_ne _ (by dsimp [urCode]; omega) (by dsimp [urOut1]; omega)]
          exact h0 r hr)
        (fun r h1 h2 => by
          rw [hs3_ne _ (by dsimp [urOut1]; omega) (by dsimp [urW]; omega),
            hs1_ne _ (by dsimp [urCode]; omega) (by dsimp [urOut1]; omega)]
          exact hm r h1 h2)
        (by rw [hs3_ne _ (by decide) (by decide), hs1_ne _ (by decide) (by decide), h12])
        (by rw [hs3_ne _ (by decide) (by decide), hs1_ne _ (by decide) (by decide), h24])
      have hcond : cond = decide (M.eval tallyO pkt = some true) := by
        simp only [cond, hpar, ↓reduceIte, hget, Bool.true_and]
      rw [hcond]
      refine ⟨s3, sb_weaken (sb_seq2_1 e_hlv (sb_seq2_0 e_idx e_ev)) ?_⟩
      omega
    · simp only [hget, Bool.false_eq_true, ↓reduceIte] at e_idx
      have hgf : w.getD (codeW.length / 2) false = false := by
        cases hb : w.getD (codeW.length / 2) false <;> [rfl; exact absurd hb hget]
      have hcond : cond = false := by
        simp only [cond, hpar, ↓reduceIte, hgf, Bool.false_and]
      rw [hcond]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, sb_weaken (sb_seq2_1 e_hlv (sb_seq2_1 e_idx (sb_ret 0 _))) ?_⟩
      omega

private lemma uOupPoly_spec {M : ClockedOracleMachine} {cw kw Cp Dp CE DE : Nat}
    (hPoly : ∀ st : SBState 36,
      st urOut1 = [] → st urOut2 = [] → st urBase = [] →
      st urPow = [] → st urScr = [] → st urZ = [] →
      SB (sbCheckPolyLen true 36 cw kw urX urW urOut1 urOut2 urBase urPow urScr urZ) st
        (if decide ((st urW).length ≤ cw * ((st urX).length + 1) ^ kw) then 0 else 1) st
        (Cp * ((st urX).length + (st urW).length + 2) ^ Dp))
    (hEv : ∀ (st : SBState (11 + 25)),
      (∀ r : Fin (11 + 25), r.val < 12 → st r = []) →
      (∀ r : Fin (11 + 25), 13 ≤ r.val → r.val < 24 → st r = []) →
      let tbl := st ⟨24, by omega⟩
      let tallyO : Word → Bool := fun q =>
        decide (q = List.replicate q.length true) && tbl.getD q.length false
      SB (sbEvalOracle M 11 (sbTallyLookup 11)) st
        (if decide (M.eval tallyO (st ⟨12, by omega⟩) = some true) then 0 else 1)
        st (CE * ((st ⟨12, by omega⟩).length + tbl.length + 2) ^ DE))
    (st : SBState 36) (x w codeW z pkt tbl : Word) (Q : Nat)
    (hzero : ∀ r : Fin 36, r ≠ urZ → r ≠ urV → r ≠ urPkt → r ≠ urCode →
      r ≠ urX → r ≠ urW → r ≠ urX12 → r ≠ urTbl24 → st r = [])
    (hX : st urX = x) (hW : st urW = w) (hCode : st urCode = codeW)
    (hZ : st urZ = z) (h12 : st urX12 = pkt) (h24 : st urTbl24 = tbl)
    (hxw : x.length + w.length + 2 ≤ Q)
    (hxz : x.length + codeW.length + z.length + 2 ≤ Q)
    (hpt : pkt.length + tbl.length + 2 ≤ Q) (hcwQ : codeW.length ≤ Q) :
    let tallyO : Word → Bool := fun q =>
      decide (q = List.replicate q.length true) && tbl.getD q.length false
    let res : Bool :=
      decide (pack2 x.length codeW.length = z.length) &&
      decide (w.length ≤ cw * (x.length + 1) ^ kw) &&
      (if codeW.length % 2 = 0 then decide (codeW.length / 2 < w.length)
       else w.getD (codeW.length / 2) false) &&
      decide (M.eval tallyO pkt = some true)
    ∃ st', SB (uOupPolyBlock M cw kw) st (if res then 1 else 0) st'
      (45 * Q ^ 2 + Cp * Q ^ Dp + 12 * Q + 31 + CE * Q ^ DE) := by
  intro tallyO res
  have e_pk := sb_checkPack2Eq (k := 36) (rM := urX) (rC := urCode) (rN := urZ)
    (rOut := urOut1) (rTmp1 := urOut2) (rTmp2 := urBase) (rScr := urScr)
    (by decide) st
    (hzero _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hzero _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hzero _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    (hzero _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  rw [hX, hCode, hZ] at e_pk
  have hpk_le : 45 * (x.length + codeW.length + z.length + 2) ^ 2 ≤ 45 * Q ^ 2 :=
    Nat.mul_le_mul_left 45 (Nat.pow_le_pow_left hxz 2)
  have hcp_le : Cp * (x.length + w.length + 2) ^ Dp ≤ Cp * Q ^ Dp :=
    Nat.mul_le_mul_left Cp (Nat.pow_le_pow_left hxw Dp)
  have hev_le : CE * (pkt.length + tbl.length + 2) ^ DE ≤ CE * Q ^ DE :=
    Nat.mul_le_mul_left CE (Nat.pow_le_pow_left hpt DE)
  by_cases hpk : pack2 x.length codeW.length = z.length
  · rw [decide_eq_true hpk] at e_pk
    let s1 := sbUpd st urZ []
    have hs1_zero : ∀ r : Fin 36, r ≠ urV → r ≠ urPkt → r ≠ urCode →
        r ≠ urX → r ≠ urW → r ≠ urX12 → r ≠ urTbl24 → s1 r = [] := by
      intro r hv hp hc hx hw h12' h24'
      by_cases hrz : r = urZ
      · rw [hrz]; dsimp [s1]; rw [sbUpd_self]
      · dsimp [s1]; rw [sbUpd_val_ne _ _ (fun h => hrz (Fin.ext h))]
        exact hzero r hrz hv hp hc hx hw h12' h24'
    have e_cp := hPoly s1
      (hs1_zero _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hs1_zero _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hs1_zero _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hs1_zero _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hs1_zero _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (hs1_zero _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hs1_X : s1 urX = x := by dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide), hX]
    have hs1_W : s1 urW = w := by dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide), hW]
    rw [hs1_X, hs1_W] at e_cp
    by_cases hwl : w.length ≤ cw * (x.length + 1) ^ kw
    · rw [decide_eq_true hwl] at e_cp
      have hs1_Code : s1 urCode = codeW := by dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide), hCode]
      have hs1_Out1 : s1 urOut1 = [] :=
        hs1_zero _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hs1_Scr : s1 urScr = [] :=
        hs1_zero _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      have hs1_12 : s1 urX12 = pkt := by dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide), h12]
      have hs1_24 : s1 urTbl24 = tbl := by dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide), h24]
      obtain ⟨st', e_bc⟩ := uOupBitCheck_spec hEv s1 codeW w pkt tbl
        (fun r hr => hs1_zero r (by dsimp [urV]; omega) (by dsimp [urPkt]; omega)
          (by dsimp [urCode]; omega) (by dsimp [urX]; omega) (by dsimp [urW]; omega)
          (by dsimp [urX12]; omega) (by dsimp [urTbl24]; omega))
        (fun r h1 h2 => hs1_zero r (by dsimp [urV]; omega) (by dsimp [urPkt]; omega)
          (by dsimp [urCode]; omega) (by dsimp [urX]; omega) (by dsimp [urW]; omega)
          (by dsimp [urX12]; omega) (by dsimp [urTbl24]; omega))
        hs1_Code hs1_W hs1_Out1 hs1_Scr hs1_12 hs1_24
      have hres_eq : res =
          ((if codeW.length % 2 = 0 then decide (codeW.length / 2 < w.length)
            else w.getD (codeW.length / 2) false) && decide (M.eval tallyO pkt = some true)) := by
        simp only [res, decide_eq_true hpk, decide_eq_true hwl, Bool.true_and, Bool.and_assoc]
      rw [hres_eq]
      refine ⟨st', sb_weaken (sb_seq2_0 e_pk (sb_seq2_0 e_cp e_bc)) ?_⟩
      omega
    · rw [decide_eq_false hwl] at e_cp
      have hres_eq : res = false := by
        simp only [res, decide_eq_true hpk, decide_eq_false hwl, Bool.true_and, Bool.false_and]
      rw [hres_eq]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, sb_weaken (sb_seq2_0 e_pk (sb_seq2_1 e_cp (sb_ret 0 _))) ?_⟩
      omega
  · rw [decide_eq_false hpk] at e_pk
    have hres_eq : res = false := by
      simp only [res, decide_eq_false hpk, Bool.false_and]
    rw [hres_eq]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨_, sb_weaken (sb_seq2_1 e_pk (sb_ret 0 _)) ?_⟩
    omega

private lemma uOupUnpackInner_spec {M : ClockedOracleMachine} {cw kw Cp Dp CE DE : Nat}
    (hPoly : ∀ st : SBState 36,
      st urOut1 = [] → st urOut2 = [] → st urBase = [] →
      st urPow = [] → st urScr = [] → st urZ = [] →
      SB (sbCheckPolyLen true 36 cw kw urX urW urOut1 urOut2 urBase urPow urScr urZ) st
        (if decide ((st urW).length ≤ cw * ((st urX).length + 1) ^ kw) then 0 else 1) st
        (Cp * ((st urX).length + (st urW).length + 2) ^ Dp))
    (hEv : ∀ (st : SBState (11 + 25)),
      (∀ r : Fin (11 + 25), r.val < 12 → st r = []) →
      (∀ r : Fin (11 + 25), 13 ≤ r.val → r.val < 24 → st r = []) →
      let tbl := st ⟨24, by omega⟩
      let tallyO : Word → Bool := fun q =>
        decide (q = List.replicate q.length true) && tbl.getD q.length false
      SB (sbEvalOracle M 11 (sbTallyLookup 11)) st
        (if decide (M.eval tallyO (st ⟨12, by omega⟩) = some true) then 0 else 1)
        st (CE * ((st ⟨12, by omega⟩).length + tbl.length + 2) ^ DE))
    (st : SBState 36) (z v tbl arg : Word) (Q : Nat)
    (hzero : ∀ r : Fin 36, r ≠ urZ → r ≠ urV → r ≠ urTbl24 → st r = [])
    (hZ : st urZ = z) (hV : st urV = v) (h24 : st urTbl24 = tbl)
    (hzv_le : z.length + v.length ≤ arg.length)
    (haQ : arg.length + 2 ≤ Q) (hpt_arg : arg.length + tbl.length + 2 ≤ Q) :
    let tallyO : Word → Bool := fun q =>
      decide (q = List.replicate q.length true) && tbl.getD q.length false
    let res : Bool :=
      match unpackPairProof v with
      | none => false
      | some (pkt, codeW) =>
          match unpackPairProof pkt with
          | none => false
          | some (x, w) =>
              decide (pack2 x.length codeW.length = z.length) &&
              decide (w.length ≤ cw * (x.length + 1) ^ kw) &&
              (if codeW.length % 2 = 0 then decide (codeW.length / 2 < w.length)
               else w.getD (codeW.length / 2) false) &&
              decide (M.eval tallyO pkt = some true)
    ∃ st', SB (uOupUnpackInnerBlock M cw kw) st (if res then 1 else 0) st'
      (45 * Q ^ 2 + Cp * Q ^ Dp + 59 * Q + 97 + CE * Q ^ DE) := by
  intro tallyO res
  obtain ⟨s4, e_u2, h2s, _⟩ := sb_unpackPairTotal (k := 36) (pkt := urV)
    (rU := urPkt) (rV := urCode) (rScr := urScr)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) st
    (hzero _ (by decide) (by decide) (by decide))
    (hzero _ (by decide) (by decide) (by decide))
    (hzero _ (by decide) (by decide) (by decide))
  rw [hV] at e_u2 h2s
  cases hu2 : unpackPairProof v with
  | none =>
      rw [hu2] at e_u2
      have hres : res = false := by simp only [res, hu2]
      rw [hres]
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨_, sb_weaken (sb_seq2_1 e_u2 (sb_ret 0 _)) ?_⟩
      omega
  | some pc =>
      rcases pc with ⟨pkt, codeW⟩
      have hpc_le : pkt.length + codeW.length ≤ v.length := unpackPairProof_len_le' hu2
      rw [hu2] at e_u2
      have hs4_Pkt : s4 urPkt = pkt := by
        rw [h2s pkt codeW hu2, sbUpd_val_ne _ _ (by decide), sbUpd_self]
      have hs4_Scr : s4 urScr = [] := by
        rw [h2s pkt codeW hu2, sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), hzero _ (by decide) (by decide) (by decide)]
      have hs4_X12 : s4 urX12 = [] := by
        rw [h2s pkt codeW hu2, sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), hzero _ (by decide) (by decide) (by decide)]
      have e_cpPkt := sb_copyWord (k := 36) (src := urPkt) (dst := urX12) (scr := urScr)
        (by decide) (by decide) (by decide) s4 hs4_Scr
      let s5 := sbUpd s4 urX12 (s4 urPkt ++ s4 urX12)
      have hs5_Pkt : s5 urPkt = pkt := by dsimp [s5]; rw [sbUpd_val_ne _ _ (by decide), hs4_Pkt]
      have hs5_Scr : s5 urScr = [] := by dsimp [s5]; rw [sbUpd_val_ne _ _ (by decide), hs4_Scr]
      have hs5_X : s5 urX = [] := by
        dsimp [s5]; rw [sbUpd_val_ne _ _ (by decide), h2s pkt codeW hu2,
          sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), hzero _ (by decide) (by decide) (by decide)]
      have hs5_W : s5 urW = [] := by
        dsimp [s5]; rw [sbUpd_val_ne _ _ (by decide), h2s pkt codeW hu2,
          sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
          sbUpd_val_ne _ _ (by decide), hzero _ (by decide) (by decide) (by decide)]
      obtain ⟨s6, e_u3, h3s, _⟩ := sb_unpackPairTotal (k := 36) (pkt := urPkt)
        (rU := urX) (rV := urW) (rScr := urScr)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s5
        hs5_X hs5_W hs5_Scr
      rw [hs5_Pkt] at e_u3 h3s
      cases hu3 : unpackPairProof pkt with
      | none =>
          rw [hu3] at e_u3
          have hres : res = false := by simp only [res, hu2, hu3]
          rw [hres]
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine ⟨_, sb_weaken (sb_seq2_0 e_u2 (sb_seq1 e_cpPkt (sb_seq2_1 e_u3 (sb_ret 0 _)))) ?_⟩
          rw [hs4_Pkt]; omega
      | some xw =>
          rcases xw with ⟨x, w⟩
          have hxw_le : x.length + w.length ≤ pkt.length := unpackPairProof_len_le' hu3
          rw [hu3] at e_u3
          have hs6_zero : ∀ r : Fin 36, r ≠ urZ → r ≠ urV → r ≠ urPkt → r ≠ urCode →
              r ≠ urX → r ≠ urW → r ≠ urX12 → r ≠ urTbl24 → s6 r = [] := by
            intro r hz' hv' hp' hc' hx' hw' h12' h24'
            rw [h3s x w hu3, sbUpd_val_ne _ _ (fun h => hw' (Fin.ext h)),
              sbUpd_val_ne _ _ (fun h => hx' (Fin.ext h)),
              sbUpd_val_ne _ _ (fun h => hp' (Fin.ext h))]
            dsimp [s5]; rw [sbUpd_val_ne _ _ (fun h => h12' (Fin.ext h)), h2s pkt codeW hu2,
              sbUpd_val_ne _ _ (fun h => hc' (Fin.ext h)),
              sbUpd_val_ne _ _ (fun h => hp' (Fin.ext h)),
              sbUpd_val_ne _ _ (fun h => hv' (Fin.ext h))]
            exact hzero r hz' hv' h24'
          have hs6_X : s6 urX = x := by rw [h3s x w hu3, sbUpd_val_ne _ _ (by decide), sbUpd_self]
          have hs6_W : s6 urW = w := by rw [h3s x w hu3, sbUpd_self]
          have hs6_Code : s6 urCode = codeW := by
            rw [h3s x w hu3, sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
              sbUpd_val_ne _ _ (by decide)]
            dsimp [s5]; rw [sbUpd_val_ne _ _ (by decide), h2s pkt codeW hu2, sbUpd_self]
          have hs6_Z : s6 urZ = z := by
            rw [h3s x w hu3, sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
              sbUpd_val_ne _ _ (by decide)]
            dsimp [s5]; rw [sbUpd_val_ne _ _ (by decide), h2s pkt codeW hu2,
              sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
              sbUpd_val_ne _ _ (by decide), hZ]
          have hs6_X12 : s6 urX12 = pkt := by
            rw [h3s x w hu3, sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
              sbUpd_val_ne _ _ (by decide)]
            dsimp [s5]; rw [sbUpd_self, hs4_Pkt, hs4_X12]; simp
          have hs6_Tbl24 : s6 urTbl24 = tbl := by
            rw [h3s x w hu3, sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
              sbUpd_val_ne _ _ (by decide)]
            dsimp [s5]; rw [sbUpd_val_ne _ _ (by decide), h2s pkt codeW hu2,
              sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
              sbUpd_val_ne _ _ (by decide), h24]
          obtain ⟨st', e_poly⟩ := uOupPoly_spec (cw := cw) (kw := kw) hPoly hEv s6
            x w codeW z pkt tbl Q hs6_zero hs6_X hs6_W hs6_Code hs6_Z hs6_X12 hs6_Tbl24
            (by omega) (by omega) (by omega) (by omega)
          have hres_eq : res =
              (decide (pack2 x.length codeW.length = z.length) &&
               decide (w.length ≤ cw * (x.length + 1) ^ kw) &&
               (if codeW.length % 2 = 0 then decide (codeW.length / 2 < w.length)
                else w.getD (codeW.length / 2) false) &&
               decide (M.eval tallyO pkt = some true)) := by
            simp only [res, hu2, hu3]
          rw [hres_eq]
          refine ⟨st', sb_weaken (sb_seq2_0 e_u2 (sb_seq1 e_cpPkt (sb_seq2_0 e_u3 e_poly))) ?_⟩
          rw [hs4_Pkt]; omega

/-- For any tally oracle `T` and clocked `OUP^T` machine `M`, `oupWitnessBitTally M T cw kw`
lies in `TALLY ∩ NP^T` (`TR26-352` Theorem 4.1). -/
theorem oupWitnessBitTally_inBM_Tally_NP_Oracle {T : Word → Bool} (hT : InBM_Tally T)
    (M : ClockedOracleMachine) (cw kw : Nat) :
    InBM_Tally_NP_Oracle T (oupWitnessBitTally M T cw kw) := by
  have hU_tally : InBM_Tally (oupWitnessBitTally M T cw kw) := fun z hz => by
    simp only [oupWitnessBitTally, Bool.and_eq_true, decide_eq_true_eq] at hz
    exact ⟨z.length, hz.1⟩
  obtain ⟨Cp, Dp, hPoly⟩ := sb_checkPolyLen true 36 cw kw
    (rX := urX) (rW := urW) (rOut1 := urOut1) (rOut2 := urOut2) (rBase := urBase) (rPow := urPow)
    (rScr1 := urScr) (rScr2 := urZ) (by decide)
  obtain ⟨CE, DE, hEv⟩ := sb_evalTallyTable M 11 (by omega)
  let fnU : Word → Word → Bool := fun arg tbl =>
    let tallyO : Word → Bool := fun q =>
      decide (q = List.replicate q.length true) && tbl.getD q.length false
    match unpackPairProof arg with
    | none => false
    | some (z, v) =>
        decide (z = List.replicate z.length true) &&
        match unpackPairProof v with
        | none => false
        | some (pkt, codeW) =>
            match unpackPairProof pkt with
            | none => false
            | some (x, w) =>
                decide (pack2 x.length codeW.length = z.length) &&
                decide (w.length ≤ cw * (x.length + 1) ^ kw) &&
                (if codeW.length % 2 = 0 then decide (codeW.length / 2 < w.length)
                 else w.getD (codeW.length / 2) false) &&
                decide (M.eval tallyO pkt = some true)
  let DU := max (max Dp DE) 2
  let CU := Cp + CE + 300
  have hcomp : ∃ (p_dec : BinaryMachine.Program) (cd kd : Nat), ∀ arg tbl : Word,
      BinaryMachine.evaluate p_dec (pairPacket arg tbl) (bmClock cd kd (pairPacket arg tbl)) =
        some (fnU arg tbl) := by
    refine sbCompilePairDecider 21 (uOupDecBlock M cw kw) fnU CU DU (fun arg tbl => ?_)
    let Q := arg.length + tbl.length + 2
    have hQ2 : 2 ≤ Q := by omega
    have hQ1 : Q ≤ Q ^ DU := Nat.le_self_pow (by dsimp [DU]; omega) Q
    have hQ2_d : Q ^ 2 ≤ Q ^ DU := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have hQ_dp : Q ^ Dp ≤ Q ^ DU :=
      Nat.pow_le_pow_right (by omega) (le_trans (le_max_left _ _) (le_max_left _ _))
    have hQ_de : Q ^ DE ≤ Q ^ DU :=
      Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (le_max_left _ _))
    have hQ_one : 1 ≤ Q ^ DU := Nat.one_le_pow _ _ (by omega)
    let st0 : SBState 36 := fun i => if i.val = 12 then arg else if i.val = 13 then tbl else []
    have e_mv := sb_moveWord (k := 36) (src := urTbl13) (dst := urTbl24) (scr := urScr)
      (by decide) (by decide) (by decide) st0 (by simp [st0, urTbl24]) (by simp [st0, urScr])
    let s1 := sbUpd (sbUpd st0 urTbl13 []) urTbl24 (st0 urTbl13)
    have hs1_ne : ∀ r : Fin 36, r.val ≠ 13 → r.val ≠ 24 → s1 r = st0 r := by
      intro r h13 h24; dsimp [s1]; rw [sbUpd_val_ne _ _ h24, sbUpd_val_ne _ _ h13]
    have hs1_tbl : s1 urTbl24 = tbl := by
      dsimp [s1]; rw [sbUpd_self]; simp [st0, urTbl13]
    have hs1_12 : s1 urX12 = arg := by rw [hs1_ne _ (by decide) (by decide)]; simp [st0, urX12]
    obtain ⟨s2, e_u1, h1s, _⟩ := sb_unpackPairTotal (k := 36) (pkt := urX12) (rU := urZ) (rV := urV)
      (rScr := urScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s1
      (by rw [hs1_ne _ (by decide) (by decide)]; simp [st0])
      (by rw [hs1_ne _ (by decide) (by decide)]; simp [st0])
      (by rw [hs1_ne _ (by decide) (by decide)]; simp [st0])
    rw [hs1_12] at e_u1 h1s
    dsimp only [uOupDecBlock]
    cases hu1 : unpackPairProof arg with
    | none =>
        rw [hu1] at e_u1
        simp only [fnU, hu1, Bool.false_eq_true, ↓reduceIte] at e_u1 ⊢
        have hcost : 6 * (st0 urTbl13).length + 4 + (20 * arg.length + 30 + 1) ≤ CU * Q ^ DU := by
          have ht : (st0 urTbl13).length ≤ Q := by simp [st0, urTbl13, Q]; omega
          have ha : arg.length ≤ Q := by simp [Q]; omega
          have hm1 := Nat.mul_le_mul_left 26 hQ1
          have hm2 := Nat.mul_le_mul_left 35 hQ_one
          have hcu : 61 * Q ^ DU ≤ CU * Q ^ DU := Nat.mul_le_mul_right _ (by dsimp [CU]; omega)
          omega
        exact ⟨_, sb_weaken (sb_seq1 e_mv (sb_seq2_1 e_u1 (sb_ret 0 _))) hcost⟩
    | some zv =>
        rcases zv with ⟨z, v⟩
        have hz_le : z.length + v.length ≤ arg.length := unpackPairProof_len_le' hu1
        rw [hu1] at e_u1
        have hs2_Z : s2 urZ = z := by rw [h1s z v hu1, sbUpd_val_ne _ _ (by decide), sbUpd_self]
        have hs2_V : s2 urV = v := by rw [h1s z v hu1, sbUpd_self]
        have hs2_Scr : s2 urScr = [] := by
          rw [h1s z v hu1, sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
            sbUpd_val_ne _ _ (by decide), hs1_ne _ (by decide) (by decide)]; simp [st0]
        have hs2_Out1 : s2 urOut1 = [] := by
          rw [h1s z v hu1, sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
            sbUpd_val_ne _ _ (by decide), hs1_ne _ (by decide) (by decide)]; simp [st0]
        have e_cpZ := sb_copyWord (k := 36) (src := urZ) (dst := urOut1) (scr := urScr)
          (by decide) (by decide) (by decide) s2 hs2_Scr
        let s3 := sbUpd s2 urOut1 (s2 urZ ++ s2 urOut1)
        have e_at := sb_allTrueDestr (k := 36) (rIn := urOut1) (rFlag := urScr) (by decide) s3
          (by dsimp [s3]; rw [sbUpd_val_ne _ _ (by decide), hs2_Scr])
        have hs3_Out1 : s3 urOut1 = z := by dsimp [s3]; rw [sbUpd_self, hs2_Z, hs2_Out1]; simp
        have hs3_clr : sbUpd s3 urOut1 [] = s2 := by
          funext r; by_cases h31 : r.val = 31
          · rw [show r = urOut1 from Fin.ext h31, sbUpd_self, hs2_Out1]
          · dsimp [s3]; rw [sbUpd_val_ne _ _ h31, sbUpd_val_ne _ _ h31]
        rw [hs3_Out1, hs3_clr] at e_at
        by_cases hz : z = List.replicate z.length true
        · rw [decide_eq_true hz] at e_at
          have hs2_zero : ∀ r : Fin 36, r ≠ urZ → r ≠ urV → r ≠ urTbl24 → s2 r = [] := by
            intro r hz' hv' h24'
            rw [h1s z v hu1, sbUpd_val_ne _ _ (fun h => hv' (Fin.ext h)),
              sbUpd_val_ne _ _ (fun h => hz' (Fin.ext h))]
            by_cases h12' : r.val = 12
            · rw [show r = urX12 from Fin.ext h12', sbUpd_self]
            · rw [sbUpd_val_ne _ _ h12']; dsimp [s1]
              rw [sbUpd_val_ne _ _ (fun h => h24' (Fin.ext h))]
              by_cases h13' : r.val = 13
              · rw [show r = urTbl13 from Fin.ext h13', sbUpd_self]
              · rw [sbUpd_val_ne _ _ h13']; simp [st0, h12', h13']
          have hs2_24 : s2 urTbl24 = tbl := by
            rw [h1s z v hu1, sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
              sbUpd_val_ne _ _ (by decide), hs1_tbl]
          obtain ⟨st', e_in⟩ := uOupUnpackInner_spec (cw := cw) (kw := kw) hPoly hEv s2
            z v tbl arg Q hs2_zero hs2_Z hs2_V hs2_24 hz_le (by simp [Q]) (by simp [Q])
          have hfn : fnU arg tbl =
              (match unpackPairProof v with
               | none => false
               | some (pkt, codeW) =>
                   match unpackPairProof pkt with
                   | none => false
                   | some (x, w) =>
                       decide (pack2 x.length codeW.length = z.length) &&
                       decide (w.length ≤ cw * (x.length + 1) ^ kw) &&
                       (if codeW.length % 2 = 0 then decide (codeW.length / 2 < w.length)
                        else w.getD (codeW.length / 2) false) &&
                       decide (M.eval (fun q => decide (q = List.replicate q.length true) &&
                         tbl.getD q.length false) pkt = some true)) := by
            simp only [fnU, hu1, decide_eq_true hz, Bool.true_and]
          rw [hfn]
          have hcost : 6 * (st0 urTbl13).length + 4 + (20 * arg.length + 30 +
              ((7 * (s2 urZ).length + 5) + ((3 * z.length + 5) +
              (45 * Q ^ 2 + Cp * Q ^ Dp + 59 * Q + 97 + CE * Q ^ DE)))) ≤ CU * Q ^ DU := by
            rw [hs2_Z]
            have ht : (st0 urTbl13).length ≤ Q := by simp [st0, urTbl13, Q]; omega
            have ha : arg.length ≤ Q := by simp [Q]; omega
            have hpre : 6 * (st0 urTbl13).length + 4 + (20 * arg.length + 30 +
                (7 * z.length + 5 + (3 * z.length + 5))) ≤ 36 * Q + 44 := by omega
            have h1 := Nat.mul_le_mul_left 95 hQ1
            have h2 := Nat.mul_le_mul_left 45 hQ2_d
            have h3 := Nat.mul_le_mul_left 141 hQ_one
            have hcp := Nat.mul_le_mul_left Cp hQ_dp
            have hce := Nat.mul_le_mul_left CE hQ_de
            have hcu : (Cp + CE + 281) * Q ^ DU ≤ CU * Q ^ DU :=
              Nat.mul_le_mul_right _ (by dsimp [CU]; omega)
            linarith only [hpre, h1, h2, h3, hcp, hce, hcu]
          exact ⟨st', sb_weaken (sb_seq1 e_mv (sb_seq2_0 e_u1 (sb_seq1 e_cpZ
            (sb_seq2_0 e_at e_in)))) hcost⟩
        · rw [decide_eq_false hz] at e_at
          simp only [fnU, hu1, decide_eq_false hz, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
          have hcost : 6 * (st0 urTbl13).length + 4 + (20 * arg.length + 30 +
              ((7 * (s2 urZ).length + 5) + ((3 * z.length + 5) + 1))) ≤ CU * Q ^ DU := by
            rw [hs2_Z]
            have ht : (st0 urTbl13).length ≤ Q := by simp [st0, urTbl13, Q]; omega
            have ha : arg.length ≤ Q := by simp [Q]; omega
            have hm1 := Nat.mul_le_mul_left 36 hQ1
            have hm2 := Nat.mul_le_mul_left 45 hQ_one
            have hcu : 81 * Q ^ DU ≤ CU * Q ^ DU := Nat.mul_le_mul_right _ (by dsimp [CU]; omega)
            omega
          exact ⟨_, sb_weaken (sb_seq1 e_mv (sb_seq2_0 e_u1 (sb_seq1 e_cpZ (sb_seq2_1 e_at
            (sb_ret 0 _))))) hcost⟩
  obtain ⟨p_dec, cd, kd, hp_dec⟩ := hcomp
  obtain ⟨M_U, hQcnt, hQlen, hMu⟩ := buildTallyQueryMachine false p_dec cd kd M.cL M.kL
  refine ⟨hU_tally, M_U, 2 * cw + 8, max kw 1, fun z => ?_⟩
  constructor
  · intro hzU
    simp only [oupWitnessBitTally, Bool.and_eq_true, decide_eq_true_eq] at hzU
    rcases hzU with ⟨hz_all, n, j, b, x, w, hzk, hxn, hwl, hMe, hbit⟩
    let codeW := List.replicate (2 * j + (if b then 1 else 0)) true
    let pkt := pairPacket x w
    let v := pairPacket pkt codeW
    have hn_le : n ≤ z.length := by rw [hzk]; exact pack2_le_left _ _
    have hc_le : codeW.length ≤ z.length := by
      rw [hzk]; simp only [codeW, List.length_replicate]; exact pack2_le_right _ _
    have hwl_z : w.length ≤ cw * (z.length + 1) ^ max kw 1 := by
      have h1 : (n + 1) ^ kw ≤ (z.length + 1) ^ kw := Nat.pow_le_pow_left (by omega) kw
      have h2 : (z.length + 1) ^ kw ≤ (z.length + 1) ^ max kw 1 :=
        Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      exact le_trans hwl (Nat.mul_le_mul_left cw (le_trans h1 h2))
    have hv_bd : v.length ≤ (2 * cw + 8) * (z.length + 1) ^ max kw 1 := by
      have hzpow : z.length ≤ (z.length + 1) ^ max kw 1 :=
        le_trans (by omega) (Nat.le_self_pow (by omega) (z.length + 1))
      have h1pow : 1 ≤ (z.length + 1) ^ max kw 1 := Nat.one_le_pow _ _ (by omega)
      calc v.length = 2 * pkt.length + codeW.length + 1 := by dsimp [v]; rw [pairPacket_length]
        _ = 2 * (2 * n + w.length + 1) + codeW.length + 1 := by dsimp [pkt]; rw [pairPacket_length, hxn]
        _ ≤ 5 * z.length + 2 * (cw * (z.length + 1) ^ max kw 1) + 3 := by omega
        _ ≤ 8 * (z.length + 1) ^ max kw 1 + 2 * cw * (z.length + 1) ^ max kw 1 := by
            linarith only [hzpow, h1pow]
        _ = (2 * cw + 8) * (z.length + 1) ^ max kw 1 := by ring
    refine ⟨v, hv_bd, ?_⟩
    have hm := hMu T (pairPacket z v)
    simp only [Bool.false_eq_true, ↓reduceIte] at hm
    rw [hm, hp_dec]
    let Q_tbl := (M.cL + 1) * ((pairPacket z v).length + 1) ^ M.kL
    let tbl := (List.range Q_tbl).map (fun r => T (List.replicate r true))
    let tallyO : Word → Bool := fun q =>
      decide (q = List.replicate q.length true) && tbl.getD q.length false
    have hpkt_le : pkt.length ≤ (pairPacket z v).length := by
      dsimp [v]; simp only [pairPacket_length]; omega
    have hq_lt : M.maxQueryLen pkt < Q_tbl := by
      have h1 : M.maxQueryLen pkt ≤ M.cL * ((pairPacket z v).length + 1) ^ M.kL :=
        Nat.mul_le_mul_left M.cL (Nat.pow_le_pow_left (by omega) M.kL)
      have h2 : 1 ≤ ((pairPacket z v).length + 1) ^ M.kL := Nat.one_le_pow _ _ (by omega)
      dsimp [Q_tbl]; nlinarith only [h1, h2]
    have hevT : M.eval tallyO pkt = M.eval T pkt :=
      (M.eval_eq_of_agree (O₁ := tallyO) (O₂ := T) pkt
        (fun q hq => tallyTable_agree hT Q_tbl q (lt_of_le_of_lt hq hq_lt))).1
    have hcode_par : codeW.length % 2 = 0 ↔ b = false := by
      simp only [codeW, List.length_replicate]; cases b <;> simp
    have hcode_div : codeW.length / 2 = j := by
      simp only [codeW, List.length_replicate]
      cases b
      · simp
      · simp; omega
    have hpar_eq : ((if codeW.length % 2 = 0 then decide (codeW.length / 2 < w.length)
        else w.getD (codeW.length / 2) false)) =
        (if b then w.getD j false else decide (j < w.length)) := by
      cases b with
      | false =>
          have hm0 : codeW.length % 2 = 0 := hcode_par.mpr rfl
          simp only [hm0, ↓reduceIte, hcode_div, Bool.false_eq_true]
      | true =>
          have hm1 : codeW.length % 2 ≠ 0 := by intro h; exact absurd (hcode_par.mp h) (by decide)
          simp only [hm1, ↓reduceIte, hcode_div]
    dsimp only [fnU]
    rw [unpackPairProof_pairProof]; dsimp only
    rw [decide_eq_true hz_all, Bool.true_and]
    dsimp only [v]; rw [unpackPairProof_pairProof]; dsimp only
    dsimp only [pkt]; rw [unpackPairProof_pairProof]; dsimp only
    change some ((decide (pack2 x.length codeW.length = z.length) &&
      decide (w.length ≤ cw * (x.length + 1) ^ kw) &&
      (if codeW.length % 2 = 0 then decide (codeW.length / 2 < w.length)
       else w.getD (codeW.length / 2) false)) &&
      decide (M.eval tallyO pkt = some true)) = some true
    rw [hpar_eq, hbit, hevT, hMe]
    simp only [hxn, codeW, List.length_replicate, decide_true, Bool.and_true] at hzk ⊢
    rw [decide_eq_true hzk.symm, decide_eq_true hwl]
    rfl
  · rintro ⟨v, _, hv⟩
    have hm := hMu T (pairPacket z v)
    simp only [Bool.false_eq_true, ↓reduceIte] at hm
    rw [hm, hp_dec] at hv
    simp only [Option.some.injEq] at hv
    dsimp only [fnU] at hv
    cases hu1 : unpackPairProof (pairPacket z v) with
    | none => simp [hu1] at hv
    | some zv =>
        rcases zv with ⟨z', v'⟩
        have hzv : z = z' ∧ v = v' :=
          Prod.mk.inj (Option.some.inj (by rw [← unpackPairProof_pairProof, hu1]))
        rcases hzv with ⟨rfl, rfl⟩
        cases hu2 : unpackPairProof v with
        | none => simp [hu1, hu2] at hv
        | some pc =>
            rcases pc with ⟨pkt, codeW⟩
            cases hu3 : unpackPairProof pkt with
            | none => simp [hu1, hu2, hu3] at hv
            | some xw =>
                rcases xw with ⟨x, w⟩
                have hpkt_eq : pkt = pairPacket x w := unpackPairProof_eq_pair' hu3
                have hv_eq : v = pairPacket pkt codeW := unpackPairProof_eq_pair' hu2
                simp only [hu1, hu2, hu3, Bool.and_eq_true, decide_eq_true_eq] at hv
                rcases hv with ⟨hz_all, ⟨⟨⟨hpk_eq, hwl⟩, hbit_raw⟩, hMe_tbl⟩⟩
                let Q_tbl := (M.cL + 1) * ((pairPacket z v).length + 1) ^ M.kL
                let tbl := (List.range Q_tbl).map (fun r => T (List.replicate r true))
                let tallyO : Word → Bool := fun q =>
                  decide (q = List.replicate q.length true) && tbl.getD q.length false
                have hpkt_le : pkt.length ≤ (pairPacket z v).length := by
                  rw [hv_eq, pairPacket_length, pairPacket_length]; omega
                have hq_lt : M.maxQueryLen pkt < Q_tbl := by
                  have h1 : M.maxQueryLen pkt ≤ M.cL * ((pairPacket z v).length + 1) ^ M.kL :=
                    Nat.mul_le_mul_left M.cL (Nat.pow_le_pow_left (by omega) M.kL)
                  have h2 : 1 ≤ ((pairPacket z v).length + 1) ^ M.kL := Nat.one_le_pow _ _ (by omega)
                  dsimp [Q_tbl]; nlinarith only [h1, h2]
                have hevT : M.eval tallyO pkt = M.eval T pkt :=
                  (M.eval_eq_of_agree (O₁ := tallyO) (O₂ := T) pkt
                    (fun q hq => tallyTable_agree hT Q_tbl q (lt_of_le_of_lt hq hq_lt))).1
                rw [hevT, hpkt_eq] at hMe_tbl
                simp only [oupWitnessBitTally, Bool.and_eq_true, decide_eq_true_eq]
                refine ⟨hz_all, x.length, codeW.length / 2, decide (codeW.length % 2 ≠ 0), x, w,
                  ?_, rfl, hwl, hMe_tbl, ?_⟩
                · have hmod : 2 * (codeW.length / 2) + (if decide (codeW.length % 2 ≠ 0) then 1 else 0) =
                      codeW.length := by
                    have := Nat.div_add_mod codeW.length 2
                    by_cases hpar : codeW.length % 2 = 0 <;> simp [hpar] <;> omega
                  rw [hmod, hpk_eq]
                · by_cases hpar : codeW.length % 2 = 0
                  · simp [hpar] at hbit_raw ⊢; exact hbit_raw
                  · simp [hpar] at hbit_raw ⊢; exact hbit_raw

private abbrev lrX12 : Fin 36 := ⟨12, by omega⟩
private abbrev lrTbl13 : Fin 36 := ⟨13, by omega⟩
private abbrev lrTbl24 : Fin 36 := ⟨24, by omega⟩
private abbrev lrC : Fin 36 := ⟨25, by omega⟩
private abbrev lrRem : Fin 36 := ⟨26, by omega⟩
private abbrev lrArg : Fin 36 := ⟨27, by omega⟩
private abbrev lrX : Fin 36 := ⟨29, by omega⟩
private abbrev lrWrev : Fin 36 := ⟨30, by omega⟩
private abbrev lrT1 : Fin 36 := ⟨31, by omega⟩
private abbrev lrT2 : Fin 36 := ⟨32, by omega⟩
private abbrev lrT3 : Fin 36 := ⟨33, by omega⟩
private abbrev lrScr : Fin 36 := ⟨34, by omega⟩

private def sbPack2Ones (k : Nat) (rM rC rOut rTmp1 rTmp2 rTmp3 rScr : Fin k) : StackBlock k 1 :=
  sbSeq1 (sbPack2Len k rM rC rTmp1 rTmp2 rTmp3 rScr)
    (sbSeq1 (sbPushLenOnes k rTmp1 rOut rScr) (sbClear k rTmp1))

private theorem sb_pack2Ones {k : Nat} {rM rC rOut rTmp1 rTmp2 rTmp3 rScr : Fin k}
    (hnodup : ([rM, rC, rOut, rTmp1, rTmp2, rTmp3, rScr].map Fin.val).Nodup)
    (st : SBState k) (ho : st rOut = []) (ht1 : st rTmp1 = []) (ht2 : st rTmp2 = [])
    (ht3 : st rTmp3 = []) (hs : st rScr = []) :
    SB (sbPack2Ones k rM rC rOut rTmp1 rTmp2 rTmp3 rScr) st 0
      (sbUpd st rOut (List.replicate (pack2 (st rM).length (st rC).length) true))
      (20 * ((st rM).length + (st rC).length + 2) ^ 2 +
        9 * pack2 (st rM).length (st rC).length + 10) := by
  have hnodup_p : ([rM, rC, rTmp1, rTmp2, rTmp3, rScr].map Fin.val).Nodup := by
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.mem_nil_iff,
      or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hnodup ⊢
    rcases hnodup with ⟨⟨hMC, _, hMT1, hMT2, hMT3, hMS⟩,
      ⟨_, hCT1, hCT2, hCT3, hCS⟩, _, ⟨hT12, hT13, hT1S⟩, ⟨hT23, hT2S⟩, hT3S⟩
    exact ⟨⟨hMC, hMT1, hMT2, hMT3, hMS⟩, ⟨hCT1, hCT2, hCT3, hCS⟩,
      ⟨hT12, hT13, hT1S⟩, ⟨hT23, hT2S⟩, hT3S⟩
  have hne : rTmp1 ≠ rOut ∧ rTmp1 ≠ rScr ∧ rOut ≠ rScr := by
    simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.mem_nil_iff,
      or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hnodup
    rcases hnodup with ⟨_, _, ⟨hOT1, _, _, hOS⟩, ⟨_, _, hT1S⟩, _, _⟩
    exact ⟨fun h => hOT1 (congrArg Fin.val h).symm,
      fun h => hT1S (congrArg Fin.val h), fun h => hOS (congrArg Fin.val h)⟩
  obtain ⟨s1, e1, hs1_len, hs1_eq⟩ := sb_pack2Len hnodup_p st ht1 ht2 ht3 hs
  have hs1_O : s1 rOut = [] := by rw [hs1_eq rOut hne.1.symm, ho]
  have hs1_S : s1 rScr = [] := by rw [hs1_eq rScr hne.2.1.symm, hs]
  have e2 := sb_pushLenOnes hne.1 hne.2.1 hne.2.2 s1 hs1_S
  let s2 := sbUpd s1 rOut (List.replicate (s1 rTmp1).length true ++ s1 rOut)
  have e3 := sb_clear rTmp1 s2
  have hs_fin : sbUpd s2 rTmp1 [] =
      sbUpd st rOut (List.replicate (pack2 (st rM).length (st rC).length) true) := by
    funext r
    by_cases h1 : r = rTmp1
    · rw [h1, sbUpd_self, sbUpd_val_ne _ _ (fun h => hne.1 (Fin.ext h)), ht1]
    · rw [sbUpd_val_ne _ _ (fun h => h1 (Fin.ext h))]
      by_cases h2 : r = rOut
      · rw [h2]; dsimp [s2]; rw [sbUpd_self, hs1_O, List.append_nil, hs1_len, sbUpd_self]
      · dsimp [s2]
        rw [sbUpd_val_ne _ _ (fun h => h2 (Fin.ext h)), hs1_eq r h1,
          sbUpd_val_ne _ _ (fun h => h2 (Fin.ext h))]
  have h2_cost : 7 * (s1 rTmp1).length + 7 + (2 * (s2 rTmp1).length + 2) ≤
      9 * pack2 (st rM).length (st rC).length + 9 := by
    have hs2_T1 : s2 rTmp1 = s1 rTmp1 := by
      dsimp [s2]; exact sbUpd_val_ne _ _ (fun h => hne.1 (Fin.ext h))
    rw [hs2_T1, hs1_len]; omega
  rw [← hs_fin]
  refine sb_weaken (sb_seq1 e1 (sb_seq1 e2 e3)) ?_
  omega

private def wLoopState (tbl x c rem wrev : Word) : SBState 36 :=
  fun r : Fin 36 =>
    if r.val = 24 then tbl else if r.val = 29 then x else if r.val = 25 then c else
      if r.val = 26 then rem else if r.val = 30 then wrev else []

private def wStepEvalBlock (M_U : ClockedOracleMachine) (odd : Bool) : StackBlock 36 2 :=
  sbSeq1 (sbCopyWord 36 lrC lrArg lrScr)
    (sbSeq1 (sbCopyWord 36 lrC lrArg lrScr)
      (sbSeq1 (if odd then .push lrArg true else .nop)
        (sbSeq1 (sbPack2Ones 36 lrX lrArg lrX12 lrT1 lrT2 lrT3 lrScr)
          (sbSeq1 (sbClear 36 lrArg)
            (sbSeq2 (sbEvalOracle M_U 11 (sbTallyLookup 11))
              (sbSeq1 (sbClear 36 lrX12) (sbRet 0))
              (sbSeq1 (sbClear 36 lrX12) (sbRet 1)))))))

private def wStepBlock (M_U : ClockedOracleMachine) : StackBlock 36 2 :=
  let body : StackBlock 36 2 :=
    sbSeq2 (wStepEvalBlock M_U false)
      (sbSeq2 (wStepEvalBlock M_U true)
        (sbSeq1 (.push lrWrev true) (sbSeq1 (.push lrC true) (sbRet 1)))
        (sbSeq1 (.push lrWrev false) (sbSeq1 (.push lrC true) (sbRet 1))))
      (sbSeq1 (.push lrC true) (sbRet 1))
  sbIfPop lrRem (sbRet 0) body body

private def lOupDecBlock (M_U M_T M : ClockedOracleMachine) (cw kw : Nat) : StackBlock 36 2 :=
  sbSeq1 (sbMoveWord 36 lrTbl13 lrTbl24 lrScr)
    (sbSeq1 (sbCopyWord 36 lrX12 lrX lrScr)
      (sbSeq1 (sbClear 36 lrX12)
        (sbSeq1 (sbPolyP 36 cw kw 1 lrX lrRem lrT1 lrT2 lrT3 lrScr)
          (sbSeq1 (.loop (wStepBlock M_U))
            (sbSeq1 (sbClear 36 lrC)
              (sbSeq1 (sbRevInto 36 lrWrev lrT1)
                (sbSeq1 (sbPackPair 36 lrX lrT1 lrX12 lrScr)
                  (sbSeq2 (sbComposeOracleTally M M_T 11 (by omega)) (sbRet 1) (sbRet 0)))))))))

private def wRecSlice (f g : Nat → Bool) (start len : Nat) : Word :=
  (List.range len).filterMap fun t => if f (start + t) then some (g (start + t)) else none

private lemma wRecSlice_succ (f g : Nat → Bool) (start m : Nat) :
    wRecSlice f g start (m + 1) =
      (if f start then [g start] else []) ++ wRecSlice f g (start + 1) m := by
  have hspec : ∀ (k : Nat) (h : Nat → Option Bool),
      (List.range (k + 1)).filterMap h =
        (match h 0 with | some b => [b] | none => []) ++ (List.range k).filterMap (fun t => h (t + 1)) := by
    intro k
    induction k with
    | zero => intro h; cases hh0 : h 0 <;> simp [hh0]
    | succ r ihr =>
        intro h
        conv_lhs => rw [List.range_succ, List.filterMap_append, ihr h]
        conv_rhs => rw [List.range_succ, List.filterMap_append]
        simp only [List.filterMap_cons, List.filterMap_nil]
        cases h (r + 1) <;> simp [List.append_assoc]
  dsimp [wRecSlice]
  rw [hspec m]
  have h0 : (if f (start + 0) then some (g (start + 0)) else none) =
      if f start then some (g start) else none := by simp
  rw [h0]
  have h1 : (List.range m).filterMap (fun t =>
      if f (start + (t + 1)) then some (g (start + (t + 1))) else none) =
      (List.range m).filterMap (fun t =>
        if f (start + 1 + t) then some (g (start + 1 + t)) else none) := by
    congr 1; ext t; simp only [show start + (t + 1) = start + 1 + t by omega]
  rw [h1]
  cases f start <;> simp

private lemma wRecSlice_length_le (f g : Nat → Bool) (start len : Nat) :
    (wRecSlice f g start len).length ≤ len := by
  dsimp [wRecSlice]
  exact le_trans (List.length_filterMap_le _ _) (by simp)

private theorem wStepEval_spec (M_U : ClockedOracleMachine) :
    ∃ CS DS : Nat, ∀ (odd : Bool) (tbl x c rem wrev : Word),
      let tallyO : Word → Bool := fun q =>
        decide (q = List.replicate q.length true) && tbl.getD q.length false
      let argLen := 2 * c.length + (if odd then 1 else 0)
      let pkt := List.replicate (pack2 x.length argLen) true
      SB (wStepEvalBlock M_U odd) (wLoopState tbl x c rem wrev)
        (if decide (M_U.eval tallyO pkt = some true) then 0 else 1)
        (wLoopState tbl x c rem wrev)
        (CS * (x.length + c.length + tbl.length + 2) ^ DS) := by
  obtain ⟨CU, DU, hEv⟩ := sb_evalTallyTable M_U 11 (by omega)
  let DS := max (2 * DU) 2
  let CS := CU * 12 ^ DU + 400
  refine ⟨CS, DS, fun odd tbl x c rem wrev => ?_⟩
  let Q := x.length + c.length + tbl.length + 2
  have hQ2 : 2 ≤ Q := by omega
  have hQ1 : Q ≤ Q ^ DS := Nat.le_self_pow (by dsimp [DS]; omega) Q
  have hQ2_d : Q ^ 2 ≤ Q ^ DS := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  have hQ_2du : Q ^ (2 * DU) ≤ Q ^ DS := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have hQ_one : 1 ≤ Q ^ DS := Nat.one_le_pow _ _ (by omega)
  let s0 := wLoopState tbl x c rem wrev
  have e_c1 := sb_copyWord (k := 36) (src := lrC) (dst := lrArg) (scr := lrScr)
    (by decide) (by decide) (by decide) s0 (by simp [s0, wLoopState])
  let s1 := sbUpd s0 lrArg (s0 lrC ++ s0 lrArg)
  have e_c2 := sb_copyWord (k := 36) (src := lrC) (dst := lrArg) (scr := lrScr)
    (by decide) (by decide) (by decide) s1 (by dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide)]; simp [s0, wLoopState])
  let s2 := sbUpd s1 lrArg (s1 lrC ++ s1 lrArg)
  have hs2_Arg : s2 lrArg = c ++ c := by
    dsimp [s2, s1]; rw [sbUpd_self, sbUpd_val_ne _ _ (by decide), sbUpd_self]; simp [s0, wLoopState]
  let s3 := if odd then sbUpd s2 lrArg (true :: s2 lrArg) else s2
  have e_odd : SB (if odd then .push lrArg true else .nop) s2 0 s3 1 := by
    cases odd with
    | false => simpa [s3] using sb_nop s2
    | true => simpa [s3] using sb_push lrArg true s2
  have hs3_other : ∀ r : Fin 36, r ≠ lrArg → s3 r = s0 r := fun r hr => by
    cases odd with
    | false =>
        dsimp [s3, s2, s1]
        rw [sbUpd_val_ne _ _ (fun h => hr (Fin.ext h)), sbUpd_val_ne _ _ (fun h => hr (Fin.ext h))]
    | true =>
        dsimp [s3, s2, s1]
        rw [sbUpd_val_ne _ _ (fun h => hr (Fin.ext h)), sbUpd_val_ne _ _ (fun h => hr (Fin.ext h)),
          sbUpd_val_ne _ _ (fun h => hr (Fin.ext h))]
  have hs3_Arg : (s3 lrArg).length = 2 * c.length + (if odd then 1 else 0) := by
    cases odd with
    | false => simp [s3, hs2_Arg]; omega
    | true => simp [s3, hs2_Arg]; omega
  have e_pk := sb_pack2Ones (k := 36) (rM := lrX) (rC := lrArg) (rOut := lrX12)
    (rTmp1 := lrT1) (rTmp2 := lrT2) (rTmp3 := lrT3) (rScr := lrScr) (by decide) s3
    (by rw [hs3_other _ (by decide)]; simp [s0, wLoopState])
    (by rw [hs3_other _ (by decide)]; simp [s0, wLoopState])
    (by rw [hs3_other _ (by decide)]; simp [s0, wLoopState])
    (by rw [hs3_other _ (by decide)]; simp [s0, wLoopState])
    (by rw [hs3_other _ (by decide)]; simp [s0, wLoopState])
  have hs3_X : s3 lrX = x := by rw [hs3_other _ (by decide)]; simp [s0, wLoopState]
  rw [hs3_X, hs3_Arg] at e_pk
  let pkt := List.replicate (pack2 x.length (2 * c.length + (if odd then 1 else 0))) true
  let s4 := sbUpd s3 lrX12 pkt
  have hs4_ne : ∀ r : Fin 36, r ≠ lrX12 → s4 r = s3 r := fun r hr => by
    dsimp [s4]; exact sbUpd_val_ne _ _ (fun h => hr (Fin.ext h))
  have e_clA := sb_clear lrArg s4
  let s5 := sbUpd s4 lrArg []
  have hs5_ne : ∀ r : Fin 36, r ≠ lrArg → r ≠ lrX12 → s5 r = s0 r := fun r hA hX => by
    dsimp [s5]; rw [sbUpd_val_ne _ _ (fun h => hA (Fin.ext h)), hs4_ne _ hX, hs3_other _ hA]
  have hs5_12 : s5 lrX12 = pkt := by
    dsimp [s5]; rw [sbUpd_val_ne _ _ (by decide)]; dsimp [s4]; rw [sbUpd_self]
  have hs5_24 : s5 lrTbl24 = tbl := by rw [hs5_ne _ (by decide) (by decide)]; simp [s0, wLoopState]
  have e_ev := hEv s5
    (fun r hr => by
      rw [hs5_ne _ (by dsimp [lrArg]; omega) (by dsimp [lrX12]; omega)]
      simp [s0, wLoopState, show r.val ≠ 24 ∧ r.val ≠ 29 ∧ r.val ≠ 25 ∧ r.val ≠ 26 ∧ r.val ≠ 30 by omega])
    (fun r h1 h2 => by
      rw [hs5_ne _ (by dsimp [lrArg]; omega) (by dsimp [lrX12]; omega)]
      simp [s0, wLoopState, show r.val ≠ 24 ∧ r.val ≠ 29 ∧ r.val ≠ 25 ∧ r.val ≠ 26 ∧ r.val ≠ 30 by omega])
  have hs5_12' : s5 ⟨12, by omega⟩ = pkt := hs5_12
  have hs5_24' : s5 ⟨24, by omega⟩ = tbl := hs5_24
  let tallyO : Word → Bool := fun q => decide (q = List.replicate q.length true) && tbl.getD q.length false
  dsimp only at e_ev
  rw [hs5_12', hs5_24'] at e_ev
  change SB (sbEvalOracle M_U 11 (sbTallyLookup 11)) s5
    (if decide (M_U.eval tallyO pkt = some true) = true then 0 else 1) s5
    (CU * (pkt.length + tbl.length + 2) ^ DU) at e_ev
  have e_clX := sb_clear lrX12 s5
  have hs6_eq : sbUpd s5 lrX12 [] = s0 := by
    funext r
    by_cases h12 : r = lrX12
    · rw [h12, sbUpd_self]; simp [s0, wLoopState]
    · by_cases hA : r = lrArg
      · rw [hA]; dsimp [s5]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_self]; simp [s0, wLoopState]
      · rw [sbUpd_val_ne _ _ (fun h => h12 (Fin.ext h)), hs5_ne _ hA h12]
  rw [hs6_eq] at e_clX
  have hpk_le : pkt.length ≤ 11 * Q ^ 2 := by
    have h1 : x.length + (2 * c.length + (if odd then 1 else 0)) ≤ 3 * Q := by
      cases odd <;> simp [Q] <;> omega
    have h2 := Nat.mul_le_mul h1 h1
    have hsq : 3 * Q * (3 * Q) = 9 * Q ^ 2 := by ring
    have hcb : 2 * c.length + (if odd then 1 else 0) ≤ 2 * Q ^ 2 := by
      have : c.length + 2 ≤ Q := by simp [Q]; omega
      have hqs : Q ≤ Q ^ 2 := le_trans (by omega) (Nat.le_self_pow (by omega) Q)
      cases odd <;> simp <;> omega
    have hp : pkt.length = pack2 x.length (2 * c.length + (if odd then 1 else 0)) := List.length_replicate
    dsimp [pack2] at hp; omega
  have hcost : (7 * (s0 lrC).length + 5) + ((7 * (s1 lrC).length + 5) + (1 +
      ((20 * (x.length + (2 * c.length + (if odd then 1 else 0)) + 2) ^ 2 +
        9 * pack2 x.length (2 * c.length + (if odd then 1 else 0)) + 10) +
      ((2 * (s4 lrArg).length + 2) + (CU * (pkt.length + tbl.length + 2) ^ DU +
        (2 * (s5 lrX12).length + 2 + 1)))))) ≤ CS * Q ^ DS := by
    have hs0C : s0 lrC = c := by simp [s0, wLoopState]
    have hs1C : s1 lrC = c := by dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide)]; simp [s0, wLoopState]
    have hs4A : (s4 lrArg).length = 2 * c.length + (if odd then 1 else 0) := by
      dsimp [s4]; rw [sbUpd_val_ne _ _ (by decide), hs3_Arg]
    rw [hs0C, hs1C, hs4A, hs5_12]
    have hx2 : (x.length + (2 * c.length + (if odd then 1 else 0)) + 2) ^ 2 ≤ 9 * Q ^ 2 := by
      have h1 : x.length + (2 * c.length + (if odd then 1 else 0)) + 2 ≤ 3 * Q := by
        cases odd <;> simp [Q] <;> omega
      calc _ ≤ (3 * Q) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = 9 * Q ^ 2 := by ring
    have hpt : pkt.length + tbl.length + 2 ≤ 12 * Q ^ 2 := by
      have htb : tbl.length + 2 ≤ Q := by simp [Q]
      have hqs : Q ≤ Q ^ 2 := le_trans (by omega) (Nat.le_self_pow (by omega) Q)
      omega
    have hev_bd : CU * (pkt.length + tbl.length + 2) ^ DU ≤ CU * 12 ^ DU * Q ^ DS := by
      have h1 := Nat.mul_le_mul_left CU (Nat.pow_le_pow_left hpt DU)
      rw [Nat.mul_pow, ← Nat.pow_mul] at h1
      calc _ ≤ CU * (12 ^ DU * Q ^ (2 * DU)) := h1
        _ ≤ CU * (12 ^ DU * Q ^ DS) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hQ_2du)
        _ = CU * 12 ^ DU * Q ^ DS := (Nat.mul_assoc _ _ _).symm
    have hpk_q : 9 * pack2 x.length (2 * c.length + (if odd then 1 else 0)) ≤ 99 * Q ^ 2 := by
      have : pkt.length = pack2 x.length (2 * c.length + (if odd then 1 else 0)) := List.length_replicate
      omega
    have hcq : c.length ≤ Q := by simp [Q]; omega
    have h2x : 2 * pkt.length ≤ 22 * Q ^ 2 := by omega
    have hodd_le : (if odd then 1 else 0) ≤ 1 := by cases odd <;> decide
    calc _ ≤ 25 * Q + 180 * Q ^ 2 + 99 * Q ^ 2 + CU * 12 ^ DU * Q ^ DS + 22 * Q ^ 2 + 30 := by
          omega
      _ ≤ 25 * Q ^ DS + 301 * Q ^ DS + 30 * Q ^ DS + CU * 12 ^ DU * Q ^ DS := by
          have h25 := Nat.mul_le_mul_left 25 hQ1
          have h301 := Nat.mul_le_mul_left 301 hQ2_d
          have h30 := Nat.mul_le_mul_left 30 hQ_one
          linarith only [h25, h301, h30]
      _ = (CU * 12 ^ DU + 356) * Q ^ DS := by ring
      _ ≤ CS * Q ^ DS := Nat.mul_le_mul_right _ (by dsimp [CS]; omega)
  dsimp only [wStepEvalBlock]
  cases hmU : decide (M_U.eval tallyO pkt = some true) with
  | false =>
      have hif : (if decide (M_U.eval tallyO pkt = some true) = true then (0 : Fin 2) else 1) = 1 := by
        rw [hmU]; rfl
      rw [hif] at e_ev
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact sb_weaken (sb_seq1 e_c1 (sb_seq1 e_c2 (sb_seq1 e_odd (sb_seq1 e_pk
        (sb_seq1 e_clA (sb_seq2_1 e_ev (sb_seq1 e_clX (sb_ret 1 s0)))))))) (by omega)
  | true =>
      have hif : (if decide (M_U.eval tallyO pkt = some true) = true then (0 : Fin 2) else 1) = 0 := by
        rw [hmU]; rfl
      rw [hif] at e_ev
      simp only [↓reduceIte]
      exact sb_weaken (sb_seq1 e_c1 (sb_seq1 e_c2 (sb_seq1 e_odd (sb_seq1 e_pk
        (sb_seq1 e_clA (sb_seq2_0 e_ev (sb_seq1 e_clX (sb_ret 0 s0)))))))) (by omega)

private lemma list_replicate_succ_append_helper (n : Nat) (b : Bool) (c : Word) :
    List.replicate n b ++ b :: c = List.replicate (n + 1) b ++ c := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, ih]

private theorem wLoop_spec (M_U : ClockedOracleMachine) :
    ∃ CL DL : Nat, ∀ (tbl x c tl wrev : Word),
      let tallyO : Word → Bool := fun q =>
        decide (q = List.replicate q.length true) && tbl.getD q.length false
      let f : Nat → Bool := fun j =>
        decide (M_U.eval tallyO (List.replicate (pack2 x.length (2 * j)) true) = some true)
      let g : Nat → Bool := fun j =>
        decide (M_U.eval tallyO (List.replicate (pack2 x.length (2 * j + 1)) true) = some true)
      let cFin := List.replicate tl.length true ++ c
      let wFin := (wRecSlice f g c.length tl.length).reverse ++ wrev
      SB (.loop (wStepBlock M_U)) (wLoopState tbl x c tl wrev) 0
        (wLoopState tbl x cFin [] wFin)
        (tl.length * (CL * (x.length + c.length + tl.length + tbl.length + 2) ^ DL) + 2) := by
  obtain ⟨CS, DS, hStepEval⟩ := wStepEval_spec M_U
  refine ⟨2 * CS + 6, DS, fun tbl x c tl wrev => ?_⟩
  induction tl generalizing c wrev with
  | nil =>
      simp only [List.length_nil, List.replicate_zero, List.nil_append, wRecSlice,
        List.range_zero, List.filterMap_nil, List.reverse_nil, Nat.zero_mul, Nat.zero_add]
      dsimp only [wStepBlock]
      exact sb_loop_exit (sb_ifPop_empty (r := lrRem) (by simp [wLoopState])
        (sb_ret 0 (wLoopState tbl x c [] wrev)))
  | cons b tl ih =>
      intro tallyO f g cFin wFin
      let Q_inv := x.length + c.length + (b :: tl).length + tbl.length + 2
      have hQ_one : 1 ≤ Q_inv ^ DS := Nat.one_le_pow _ _ (by dsimp [Q_inv]; omega)
      have hQ_step_le : x.length + c.length + tbl.length + 2 ≤ Q_inv := by
        dsimp [Q_inv]; simp
      have hQ_pow_le : (x.length + c.length + tbl.length + 2) ^ DS ≤ Q_inv ^ DS :=
        Nat.pow_le_pow_left hQ_step_le DS
      let s1 := sbUpd (wLoopState tbl x c (b :: tl) wrev) lrRem tl
      have hs1_eq : s1 = wLoopState tbl x c tl wrev := by
        funext r
        dsimp [s1]
        by_cases h26 : r = lrRem
        · rw [h26, sbUpd_self]; simp [wLoopState]
        · rw [sbUpd_val_ne _ _ (fun h => h26 (Fin.ext h))]
          have : r.val ≠ 26 := fun h => h26 (Fin.ext h)
          simp [wLoopState, this]
      have ev0 := hStepEval false tbl x c tl wrev
      have ev1 := hStepEval true tbl x c tl wrev
      dsimp only at ev0 ev1
      have hstep_body :
          let cNext := true :: c
          let wNext := (if f c.length then [g c.length] else []) ++ wrev
          SB (wStepBlock M_U) (wLoopState tbl x c (b :: tl) wrev) 1
            (wLoopState tbl x cNext tl wNext)
            ((2 * CS + 6) * Q_inv ^ DS) := by
        intro cNext wNext
        have hpop : ∀ (B1 B2 : StackBlock 36 2) (sOut : SBState 36) (k : Nat),
            SB B1 (wLoopState tbl x c tl wrev) 1 sOut k →
            SB B2 (wLoopState tbl x c tl wrev) 1 sOut k →
            SB (sbIfPop lrRem (sbRet 0) B1 B2) (wLoopState tbl x c (b :: tl) wrev) 1 sOut (1 + k) := by
          intro B1 B2 sOut k h1 h2
          cases b with
          | false =>
              have hrem : wLoopState tbl x c (false :: tl) wrev lrRem = false :: tl := by
                simp [wLoopState]
              have hr := sb_ifPop_false (B0 := sbRet 0) (Bf := B1) (Bt := B2)
                (r := lrRem) hrem h1
              simpa [hs1_eq] using hr
          | true =>
              have hrem : wLoopState tbl x c (true :: tl) wrev lrRem = true :: tl := by
                simp [wLoopState]
              have hr := sb_ifPop_true (B0 := sbRet 0) (Bf := B1) (Bt := B2)
                (r := lrRem) hrem h2
              simpa [hs1_eq] using hr
        have hf_pkt : pack2 x.length (2 * c.length + (if false then 1 else 0)) =
            pack2 x.length (2 * c.length) := by simp
        have hg_pkt : pack2 x.length (2 * c.length + (if true then 1 else 0)) =
            pack2 x.length (2 * c.length + 1) := by simp
        have hbody :
            SB (sbSeq2 (wStepEvalBlock M_U false)
                (sbSeq2 (wStepEvalBlock M_U true)
                  (sbSeq1 (.push lrWrev true) (sbSeq1 (.push lrC true) (sbRet (1 : Fin 2))))
                  (sbSeq1 (.push lrWrev false) (sbSeq1 (.push lrC true) (sbRet (1 : Fin 2)))))
                (sbSeq1 (.push lrC true) (sbRet (1 : Fin 2))))
              (wLoopState tbl x c tl wrev) 1 (wLoopState tbl x cNext tl wNext)
              (2 * CS * (x.length + c.length + tbl.length + 2) ^ DS + 3) := by
          have h2cs : 2 * CS * (x.length + c.length + tbl.length + 2) ^ DS =
              CS * (x.length + c.length + tbl.length + 2) ^ DS +
              CS * (x.length + c.length + tbl.length + 2) ^ DS := by ring
          cases hf : f c.length with
          | false =>
              have hf' : decide (M_U.eval tallyO (List.replicate (pack2 x.length
                  (2 * c.length + (if false then 1 else 0))) true) = some true) = false := by
                rw [hf_pkt]; exact hf
              rw [hf'] at ev0
              simp only [Bool.false_eq_true, ↓reduceIte] at ev0
              have hc_push := sb_push lrC true (wLoopState tbl x c tl wrev)
              have hc_eq : sbUpd (wLoopState tbl x c tl wrev) lrC (true :: wLoopState tbl x c tl wrev lrC) =
                  wLoopState tbl x cNext tl wNext := by
                funext r
                by_cases h25 : r = lrC
                · rw [h25, sbUpd_self]; simp [wLoopState, cNext]
                · rw [sbUpd_val_ne _ _ (fun h => h25 (Fin.ext h))]
                  have hr25 : r.val ≠ 25 := fun h => h25 (Fin.ext h)
                  simp [wLoopState, hr25, wNext, hf]
              rw [hc_eq] at hc_push
              exact sb_weaken (sb_seq2_1 ev0 (sb_seq1 hc_push (sb_ret 1 _))) (by rw [h2cs]; omega)
          | true =>
              have hf' : decide (M_U.eval tallyO (List.replicate (pack2 x.length
                  (2 * c.length + (if false then 1 else 0))) true) = some true) = true := by
                rw [hf_pkt]; exact hf
              rw [hf'] at ev0
              simp only [↓reduceIte] at ev0
              cases hg : g c.length with
              | false =>
                  have hg' : decide (M_U.eval tallyO (List.replicate (pack2 x.length
                      (2 * c.length + (if true then 1 else 0))) true) = some true) = false := by
                    rw [hg_pkt]; exact hg
                  rw [hg'] at ev1
                  simp only [Bool.false_eq_true, ↓reduceIte] at ev1
                  have hw_push := sb_push lrWrev false (wLoopState tbl x c tl wrev)
                  let sa := sbUpd (wLoopState tbl x c tl wrev) lrWrev
                    (false :: wLoopState tbl x c tl wrev lrWrev)
                  have hc_push := sb_push lrC true sa
                  have hfin_eq : sbUpd sa lrC (true :: sa lrC) = wLoopState tbl x cNext tl wNext := by
                    funext r
                    by_cases h25 : r = lrC
                    · rw [h25, sbUpd_self]; dsimp [sa]; rw [sbUpd_val_ne _ _ (by decide)]
                      simp [wLoopState, cNext]
                    · rw [sbUpd_val_ne _ _ (fun h => h25 (Fin.ext h))]
                      have hr25 : r.val ≠ 25 := fun h => h25 (Fin.ext h)
                      by_cases h30 : r = lrWrev
                      · rw [h30]; dsimp [sa]; rw [sbUpd_self]; simp [wLoopState, wNext, hf, hg]
                      · dsimp [sa]; rw [sbUpd_val_ne _ _ (fun h => h30 (Fin.ext h))]
                        have hr30 : r.val ≠ 30 := fun h => h30 (Fin.ext h)
                        simp [wLoopState, hr25, hr30]
                  rw [hfin_eq] at hc_push
                  exact sb_weaken (sb_seq2_0 ev0 (sb_seq2_1 ev1 (sb_seq1 hw_push
                    (sb_seq1 hc_push (sb_ret 1 _))))) (by rw [h2cs]; omega)
              | true =>
                  have hg' : decide (M_U.eval tallyO (List.replicate (pack2 x.length
                      (2 * c.length + (if true then 1 else 0))) true) = some true) = true := by
                    rw [hg_pkt]; exact hg
                  rw [hg'] at ev1
                  simp only [↓reduceIte] at ev1
                  have hw_push := sb_push lrWrev true (wLoopState tbl x c tl wrev)
                  let sa := sbUpd (wLoopState tbl x c tl wrev) lrWrev
                    (true :: wLoopState tbl x c tl wrev lrWrev)
                  have hc_push := sb_push lrC true sa
                  have hfin_eq : sbUpd sa lrC (true :: sa lrC) = wLoopState tbl x cNext tl wNext := by
                    funext r
                    by_cases h25 : r = lrC
                    · rw [h25, sbUpd_self]; dsimp [sa]; rw [sbUpd_val_ne _ _ (by decide)]
                      simp [wLoopState, cNext]
                    · rw [sbUpd_val_ne _ _ (fun h => h25 (Fin.ext h))]
                      have hr25 : r.val ≠ 25 := fun h => h25 (Fin.ext h)
                      by_cases h30 : r = lrWrev
                      · rw [h30]; dsimp [sa]; rw [sbUpd_self]; simp [wLoopState, wNext, hf, hg]
                      · dsimp [sa]; rw [sbUpd_val_ne _ _ (fun h => h30 (Fin.ext h))]
                        have hr30 : r.val ≠ 30 := fun h => h30 (Fin.ext h)
                        simp [wLoopState, hr25, hr30]
                  rw [hfin_eq] at hc_push
                  exact sb_weaken (sb_seq2_0 ev0 (sb_seq2_0 ev1 (sb_seq1 hw_push
                    (sb_seq1 hc_push (sb_ret 1 _))))) (by rw [h2cs]; omega)
        have hcomb := hpop _ _ _ _ hbody hbody
        have hbd : 1 + (2 * CS * (x.length + c.length + tbl.length + 2) ^ DS + 3) ≤
            (2 * CS + 6) * Q_inv ^ DS := by
          have hm1 := Nat.mul_le_mul_left (2 * CS) hQ_pow_le
          have hm2 := Nat.mul_le_mul_left 4 hQ_one
          nlinarith only [hm1, hm2]
        exact sb_weaken hcomb hbd
      let cNext := true :: c
      let wNext := (if f c.length then [g c.length] else []) ++ wrev
      have hih := ih cNext wNext
      dsimp only at hih
      have hQ_ih : x.length + cNext.length + tl.length + tbl.length + 2 = Q_inv := by
        dsimp [Q_inv, cNext]; simp; omega
      have hc_eq : List.replicate tl.length true ++ cNext = cFin := by
        dsimp [cFin, cNext]
        exact list_replicate_succ_append_helper tl.length true c
      have hw_eq : (wRecSlice f g cNext.length tl.length).reverse ++ wNext = wFin := by
        dsimp [wFin, wNext]
        rw [show cNext.length = c.length + 1 by simp [cNext],
          wRecSlice_succ, List.reverse_append, List.append_assoc]
        cases f c.length <;> simp
      rw [hQ_ih, hc_eq, hw_eq] at hih
      have htot := sb_loop_step hstep_body hih
      refine sb_weaken htot ?_
      simp only [List.length_cons]
      have hQ_len : x.length + c.length + (tl.length + 1) + tbl.length + 2 = Q_inv := rfl
      rw [hQ_len]
      have hmul : (tl.length + 1) * ((2 * CS + 6) * Q_inv ^ DS) =
          (2 * CS + 6) * Q_inv ^ DS + tl.length * ((2 * CS + 6) * Q_inv ^ DS) := by ring
      omega

private lemma wRecSlice_eq_unique_witness {M : ClockedOracleMachine} {T : Word → Bool}
    {cw kw : Nat} (L : Word → Bool)
    (hOUP : ∀ n : Nat, ∃ w : Word, w.length ≤ cw * (n + 1) ^ kw ∧
      ∀ x : Word, x.length = n →
        (L x = true → M.eval T (pairPacket x w) = some true ∧
          ∀ w' : Word, w'.length ≤ cw * (n + 1) ^ kw → w' ≠ w →
            M.eval T (pairPacket x w') = some false) ∧
        (L x = false → ∀ w' : Word, w'.length ≤ cw * (n + 1) ^ kw →
          M.eval T (pairPacket x w') = some false))
    (x : Word) :
    let U := oupWitnessBitTally M T cw kw
    let f : Nat → Bool := fun j => U (List.replicate (pack2 x.length (2 * j)) true)
    let g : Nat → Bool := fun j => U (List.replicate (pack2 x.length (2 * j + 1)) true)
    let wStar := wRecSlice f g 0 (cw * (x.length + 1) ^ kw)
    wStar.length ≤ cw * (x.length + 1) ^ kw ∧
      decide (M.eval T (pairPacket x wStar) = some true) = L x := by
  intro U f g wStar
  have hw_len : wStar.length ≤ cw * (x.length + 1) ^ kw := wRecSlice_length_le _ _ _ _
  refine ⟨hw_len, ?_⟩
  let n := x.length
  let B := cw * (n + 1) ^ kw
  by_cases hEx : ∃ (x' w' : Word), x'.length = n ∧ w'.length ≤ B ∧
      M.eval T (pairPacket x' w') = some true
  · rcases hEx with ⟨x0, w0, hx0, hw0, hMx0⟩
    obtain ⟨wn, hwn_le, hwn⟩ := hOUP n
    have hLx0 : L x0 = true := by
      cases hxL : L x0 with
      | true => rfl
      | false =>
          have hf := (hwn x0 hx0).2 hxL w0 hw0
          rw [hMx0] at hf
          cases hf
    have hw0_eq : w0 = wn := by
      by_contra hne
      have hf := (hwn x0 hx0).1 hLx0 |>.2 w0 hw0 hne
      rw [hMx0] at hf
      cases hf
    have hMx_wn : M.eval T (pairPacket x0 wn) = some true := by
      rw [← hw0_eq]; exact hMx0
    have hf_spec : ∀ j : Nat, f j = decide (j < wn.length) := fun j => by
      dsimp [f, U, oupWitnessBitTally]
      rw [Bool.eq_iff_iff]
      simp only [List.length_replicate, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨_, n', j', b', x', w', hpk, hx', hw', hMx', hbit⟩
        obtain ⟨hn', hcode⟩ := pack2_inj hpk
        subst hn'
        have hb' : b' = false ∧ j' = j := by
          cases b' with
          | false => simp at hcode; exact ⟨rfl, by omega⟩
          | true => simp at hcode; omega
        rcases hb' with ⟨rfl, rfl⟩
        have hLx' : L x' = true := by
          cases hxL : L x' with
          | true => rfl
          | false =>
              have hfl := (hwn x' hx').2 hxL w' hw'
              rw [hMx'] at hfl; cases hfl
        have hw'_eq : w' = wn := by
          by_contra hne
          have hfl := (hwn x' hx').1 hLx' |>.2 w' hw' hne
          rw [hMx'] at hfl; cases hfl
        subst hw'_eq
        simpa using hbit
      · intro hj
        refine ⟨trivial, n, j, false, x0, wn, rfl, hx0, hwn_le, hMx_wn, ?_⟩
        simp [hj]
    have hg_spec : ∀ j : Nat, ∀ _hj : j < wn.length, g j = wn[j] := fun j hj => by
      dsimp [g, U, oupWitnessBitTally]
      rw [Bool.eq_iff_iff]
      simp only [List.length_replicate, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨_, n', j', b', x', w', hpk, hx', hw', hMx', hbit⟩
        obtain ⟨hn', hcode⟩ := pack2_inj hpk
        subst hn'
        have hb' : b' = true ∧ j' = j := by
          cases b' with
          | true => simp at hcode; exact ⟨rfl, by omega⟩
          | false => simp at hcode; omega
        rcases hb' with ⟨rfl, rfl⟩
        have hLx' : L x' = true := by
          cases hxL : L x' with
          | true => rfl
          | false =>
              have hfl := (hwn x' hx').2 hxL w' hw'
              rw [hMx'] at hfl; cases hfl
        have hw'_eq : w' = wn := by
          by_contra hne
          have hfl := (hwn x' hx').1 hLx' |>.2 w' hw' hne
          rw [hMx'] at hfl; cases hfl
        subst hw'_eq
        simpa [List.getD_eq_getElem?, List.getElem?_eq_getElem hj] using hbit
      · intro hgj
        refine ⟨trivial, n, j, true, x0, wn, rfl, hx0, hwn_le, hMx_wn, ?_⟩
        simpa [List.getD_eq_getElem?, List.getElem?_eq_getElem hj] using hgj
    have hw_eq : wStar = wn := by
      have hgen : ∀ (m start : Nat), start + m = B →
          (∀ j : Nat, f j = decide (j < wn.length)) →
          (∀ j : Nat, ∀ _hj : j < wn.length, g j = wn[j]) →
          wRecSlice f g start m = wn.drop start := by
        intro m
        induction m with
        | zero =>
            intro start hm _ _
            have hle : wn.length ≤ start := by omega
            simp [wRecSlice, List.drop_eq_nil_of_le hle]
        | succ m' ih =>
            intro start hm hf_s hg_s
            rw [wRecSlice_succ]
            have hih := ih (start + 1) (by omega) hf_s hg_s
            rw [hih, hf_s start]
            by_cases hlt : start < wn.length
            · simp only [hlt, decide_true, ↓reduceIte, hg_s start hlt]
              simp [List.getElem_cons_drop hlt]
            · have hle : wn.length ≤ start := by omega
              rw [List.drop_eq_nil_of_le hle, List.drop_eq_nil_of_le (show wn.length ≤ start + 1 by omega)]
              simp [hlt]
      have h0 := hgen B 0 (by omega) hf_spec hg_spec
      simpa [wStar, B] using h0
    rw [hw_eq]
    cases hxL : L x with
    | true => simp [(hwn x rfl).1 hxL |>.1]
    | false =>
        have hf := (hwn x rfl).2 hxL wn hwn_le
        simp [hf]
  · have hf_false : ∀ j : Nat, f j = false := fun j => by
      cases hfj : f j with
      | false => rfl
      | true =>
          dsimp [f, U, oupWitnessBitTally] at hfj
          simp only [List.length_replicate, Bool.and_eq_true, decide_eq_true_eq] at hfj
          rcases hfj with ⟨_, n', j', b', x', w', hpk, hx', hw', hMx', _⟩
          obtain ⟨hn', _⟩ := pack2_inj hpk
          subst hn'
          exact absurd ⟨x', w', hx', hw', hMx'⟩ hEx
    have hw_nil : wStar = [] := by
      have hgen : ∀ (m start : Nat), wRecSlice f g start m = [] := fun m => by
        induction m with
        | zero => intro _; simp [wRecSlice]
        | succ m' ih => intro s; rw [wRecSlice_succ, hf_false s, ih (s + 1)]; simp
      exact hgen _ 0
    have hLx : L x = false := by
      cases hxL : L x with
      | false => rfl
      | true =>
          obtain ⟨wn, hwn_le, hwn⟩ := hOUP n
          exact absurd ⟨x, wn, rfl, hwn_le, (hwn x rfl).1 hxL |>.1⟩ hEx
    rw [hw_nil, hLx]
    obtain ⟨wn, _, hwn⟩ := hOUP n
    have hfalse := (hwn x rfl).2 hLx [] (Nat.zero_le _)
    simp [hfalse]

/-- Any `OUP^T` language with a tally oracle `T ∈ TALLY` is decidable in `P^{T₀}` for the
joint `TALLY ∩ NP` closure oracle `T₀` compressing both `T` and `oupWitnessBitTally`
(`TR26-352` Theorem 4.1). -/
theorem inBM_P_Lang_of_OUP_Tally {T L : Word → Bool} (hT : InBM_Tally_NP T)
    (hL : InBM_OUP_Lang T L) :
    ∃ T₀ : Word → Bool, InBM_Tally_NP T₀ ∧ InBM_P_Lang T₀ L := by
  rcases hL with ⟨_, M, cw, kw, hOUP⟩
  have hOUP_clean : ∀ n : Nat, ∃ w : Word, w.length ≤ cw * (n + 1) ^ kw ∧
      ∀ x : Word, x.length = n →
        (L x = true → M.eval T (pairPacket x w) = some true ∧
          ∀ w' : Word, w'.length ≤ cw * (n + 1) ^ kw → w' ≠ w →
            M.eval T (pairPacket x w') = some false) ∧
        (L x = false → ∀ w' : Word, w'.length ≤ cw * (n + 1) ^ kw →
          M.eval T (pairPacket x w') = some false) := fun n => by
    obtain ⟨w, hwl, hw⟩ := hOUP n
    refine ⟨w, hwl, fun x hx => ?_⟩
    have hPV : PromiseValid T (fun q => !T q) T := fun q => ⟨id, fun h => by simpa using h⟩
    have h1 := hw x hx T hPV
    refine ⟨fun hT' => h1.1 hT', fun hF' => h1.2 (by simp [hF'])⟩
  have hU := oupWitnessBitTally_inBM_Tally_NP_Oracle hT.1 M cw kw
  obtain ⟨T₀, hT₀_np, hT₀_T, hT₀_U⟩ := lem_2_7_tally_NP_closure hT hU
  rcases hT₀_T with ⟨M_T, hMT⟩
  rcases hT₀_U with ⟨M_U, hMU⟩
  have hPV₀ : PromiseValid T₀ (fun q => !T₀ q) T₀ := fun q => ⟨id, fun h => by simpa using h⟩
  obtain ⟨Cp, Dp, hPolyP⟩ := sb_polyP_poly (k := 36) cw kw 1 (by omega)
    (rX := lrX) (rOut := lrRem) (rBase := lrT1) (rPow := lrT2) (rScr1 := lrT3) (rScr2 := lrScr)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨CL, DL, hLoop⟩ := wLoop_spec M_U
  obtain ⟨CC, DC, hComp⟩ := sb_composeOracleTally M M_T 11 (by omega)
  let kw1 := max kw 1
  let D_dec := max (max Dp 1) (max (kw1 + DL * kw1) (DC * kw1))
  let C_dec := Cp + cw * CL * (cw + 2) ^ DL + 12 * cw + CC * (cw + 3) ^ DC + 200
  let fnL : Word → Word → Bool := fun x tbl =>
    let tallyO : Word → Bool := fun q =>
      decide (q = List.replicate q.length true) && tbl.getD q.length false
    let f : Nat → Bool := fun j =>
      decide (M_U.eval tallyO (List.replicate (pack2 x.length (2 * j)) true) = some true)
    let g : Nat → Bool := fun j =>
      decide (M_U.eval tallyO (List.replicate (pack2 x.length (2 * j + 1)) true) = some true)
    let wStar := wRecSlice f g 0 (cw * (x.length + 1) ^ kw)
    decide (M.eval (fun q => decide (M_T.eval tallyO q = some true)) (pairPacket x wStar) = some true)
  have hdec : ∃ (p_dec : BinaryMachine.Program) (cd kd : Nat), ∀ x tbl : Word,
      BinaryMachine.evaluate p_dec (pairPacket x tbl) (bmClock cd kd (pairPacket x tbl)) =
        some (fnL x tbl) := by
    refine sbCompilePairDecider 21 (lOupDecBlock M_U M_T M cw kw) fnL C_dec D_dec (fun x tbl => ?_)
    let Q := x.length + tbl.length + 2
    let m := cw * (x.length + 1) ^ kw
    have hQ2 : 2 ≤ Q := by omega
    have hQ1 : Q ≤ Q ^ D_dec := Nat.le_self_pow (by dsimp [D_dec]; omega) Q
    have hQ_one : 1 ≤ Q ^ D_dec := Nat.one_le_pow _ _ (by omega)
    have hm_le : m ≤ cw * Q ^ kw1 := by
      have h1 : x.length + 1 ≤ Q := by dsimp [Q]; omega
      have h2 := Nat.pow_le_pow_left h1 kw
      have h3 : Q ^ kw ≤ Q ^ kw1 := Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      exact Nat.mul_le_mul_left cw (le_trans h2 h3)
    have hQkw1_ge : 1 ≤ Q ^ kw1 := Nat.one_le_pow _ _ (by omega)
    have hQkw_d : Q ^ kw1 ≤ Q ^ D_dec := by
      apply Nat.pow_le_pow_right (by omega)
      have hle : kw1 ≤ kw1 + DL * kw1 := Nat.le_add_right _ _
      exact le_trans hle (le_trans (le_max_left _ _) (le_max_right _ _))
    let st0 : SBState 36 := fun i => if i.val = 12 then x else if i.val = 13 then tbl else []
    have e_mv := sb_moveWord (k := 36) (src := lrTbl13) (dst := lrTbl24) (scr := lrScr)
      (by decide) (by decide) (by decide) st0 (by simp [st0, lrTbl24]) (by simp [st0, lrScr])
    let s1 := sbUpd (sbUpd st0 lrTbl13 []) lrTbl24 (st0 lrTbl13)
    have hs1_ne : ∀ r : Fin 36, r.val ≠ 13 → r.val ≠ 24 → s1 r = st0 r := by
      intro r h13 h24; dsimp [s1]; rw [sbUpd_val_ne _ _ h24, sbUpd_val_ne _ _ h13]
    have e_cpX := sb_copyWord (k := 36) (src := lrX12) (dst := lrX) (scr := lrScr)
      (by decide) (by decide) (by decide) s1
      (by rw [hs1_ne _ (by decide) (by decide)]; simp [st0])
    let s2 := sbUpd s1 lrX (s1 lrX12 ++ s1 lrX)
    have e_clX := sb_clear lrX12 s2
    let s3 := sbUpd s2 lrX12 []
    have hs3_eq : s3 = wLoopState tbl x [] [] [] := by
      funext r
      by_cases h12 : r.val = 12
      · rw [show r = lrX12 from Fin.ext h12]; dsimp [s3]; rw [sbUpd_self]; simp [wLoopState]
      · dsimp [s3]; rw [sbUpd_val_ne _ _ h12]
        by_cases h29 : r.val = 29
        · rw [show r = lrX from Fin.ext h29]; dsimp [s2]; rw [sbUpd_self]
          rw [hs1_ne _ (by decide) (by decide), hs1_ne _ (by decide) (by decide)]; simp [st0, wLoopState]
        · dsimp [s2]; rw [sbUpd_val_ne _ _ h29]
          by_cases h24 : r.val = 24
          · rw [show r = lrTbl24 from Fin.ext h24]; dsimp [s1]; rw [sbUpd_self]
            simp [st0, wLoopState]
          · by_cases h13 : r.val = 13
            · rw [show r = lrTbl13 from Fin.ext h13]; dsimp [s1]
              rw [sbUpd_val_ne _ _ (by decide), sbUpd_self]; simp [wLoopState]
            · rw [hs1_ne r h13 h24]; simp [st0, wLoopState, h12, h13, h24, h29]
    have e_poly := hPolyP s3
      (by rw [hs3_eq]; simp [wLoopState]) (by rw [hs3_eq]; simp [wLoopState])
      (by rw [hs3_eq]; simp [wLoopState]) (by rw [hs3_eq]; simp [wLoopState])
      (by rw [hs3_eq]; simp [wLoopState])
    have hs3_X : s3 lrX = x := by rw [hs3_eq]; simp [wLoopState]
    rw [hs3_X] at e_poly
    let s4 := sbUpd s3 lrRem (List.replicate m true)
    have hs4_eq : s4 = wLoopState tbl x [] (List.replicate m true) [] := by
      funext r
      by_cases h26 : r.val = 26
      · rw [show r = lrRem from Fin.ext h26]; dsimp [s4]; rw [sbUpd_self]; simp [wLoopState]
      · dsimp [s4]; rw [sbUpd_val_ne _ _ h26, hs3_eq]; simp [wLoopState, h26]
    have e_poly' : SB (sbPolyP 36 cw kw 1 lrX lrRem lrT1 lrT2 lrT3 lrScr) s3 0
        (wLoopState tbl x [] (List.replicate m true) []) (Cp * (x.length + 1) ^ Dp) := by
      simpa [s4, m, hs4_eq] using e_poly
    have e_lp := hLoop tbl x [] (List.replicate m true) []
    simp only [List.length_replicate, List.append_nil, List.length_nil] at e_lp
    let tallyO : Word → Bool := fun q =>
      decide (q = List.replicate q.length true) && tbl.getD q.length false
    let f : Nat → Bool := fun j =>
      decide (M_U.eval tallyO (List.replicate (pack2 x.length (2 * j)) true) = some true)
    let g : Nat → Bool := fun j =>
      decide (M_U.eval tallyO (List.replicate (pack2 x.length (2 * j + 1)) true) = some true)
    let wStar := wRecSlice f g 0 m
    let s5 := wLoopState tbl x (List.replicate m true) [] wStar.reverse
    have hs5_C : s5 lrC = List.replicate m true := by simp [s5, wLoopState]
    have e_clC := sb_clear lrC s5
    let s6 := sbUpd s5 lrC []
    have hs6_eq : s6 = wLoopState tbl x [] [] wStar.reverse := by
      funext r
      by_cases h25 : r.val = 25
      · rw [show r = lrC from Fin.ext h25]; dsimp [s6]; rw [sbUpd_self]; simp [wLoopState]
      · dsimp [s6]; rw [sbUpd_val_ne _ _ h25]; simp [s5, wLoopState, h25]
    have e_rev := sb_revInto (k := 36) (src := lrWrev) (dst := lrT1) (by decide) s6
    let s7 := sbUpd (sbUpd s6 lrWrev []) lrT1 ((s6 lrWrev).reverse ++ s6 lrT1)
    have hs7_Wrev : (s6 lrWrev).length = wStar.length := by
      rw [hs6_eq]; simp [wLoopState]
    have hs7_eq : s7 = fun r : Fin 36 =>
        if r.val = 24 then tbl else if r.val = 29 then x else if r.val = 31 then wStar else [] := by
      funext r
      by_cases h31 : r.val = 31
      · rw [show r = lrT1 from Fin.ext h31]; dsimp [s7]; rw [sbUpd_self, hs6_eq]
        simp [wLoopState]
      · dsimp [s7]; rw [sbUpd_val_ne _ _ h31]
        by_cases h30 : r.val = 30
        · rw [show r = lrWrev from Fin.ext h30]; rw [sbUpd_self]; simp
        · rw [sbUpd_val_ne _ _ h30, hs6_eq]; simp [wLoopState, h30, h31]
    have e_pk := sb_packPair (k := 36) (u := lrX) (r_v := lrT1) (out := lrX12) (scr := lrScr)
      (by decide) (by decide) (by decide) (by decide) (by decide) s7
      (by rw [hs7_eq]; simp)
    let s8 := sbUpd s7 lrX12 (pairProof (s7 lrX) (s7 lrT1) ++ s7 lrX12)
    have hs8_12 : s8 ⟨12, by omega⟩ = pairPacket x wStar := by
      change s8 lrX12 = pairPacket x wStar
      dsimp [s8]; rw [sbUpd_self, hs7_eq]; simp [pairPacket]
    have hs8_24 : s8 ⟨24, by omega⟩ = tbl := by
      change s8 lrTbl24 = tbl
      dsimp [s8]; rw [sbUpd_val_ne _ _ (by decide), hs7_eq]; simp
    have e_cmp := hComp s8
      (fun r hr => by
        dsimp [s8]; rw [sbUpd_val_ne _ _ (by dsimp [lrX12]; omega), hs7_eq]
        simp [show r.val ≠ 24 ∧ r.val ≠ 29 ∧ r.val ≠ 31 by omega])
      (fun r h1 h2 => by
        dsimp [s8]; rw [sbUpd_val_ne _ _ (by dsimp [lrX12]; omega), hs7_eq]
        simp [show r.val ≠ 24 ∧ r.val ≠ 29 ∧ r.val ≠ 31 by omega])
      (fun r h1 h2 => by
        dsimp [s8]; rw [sbUpd_val_ne _ _ (by dsimp [lrX12]; omega), hs7_eq]
        simp [show r.val ≠ 24 ∧ r.val ≠ 29 ∧ r.val ≠ 31 by omega])
    dsimp only at e_cmp
    rw [hs8_12, hs8_24] at e_cmp
    have hs0_13 : (st0 lrTbl13).length = tbl.length := by simp [st0, lrTbl13]
    have hs1_12 : (s1 lrX12).length = x.length := by
      rw [hs1_ne _ (by decide) (by decide)]; simp [st0, lrX12]
    have hs2_12 : (s2 lrX12).length = x.length := by
      dsimp [s2]; rw [sbUpd_val_ne _ _ (by decide), hs1_ne _ (by decide) (by decide)]; simp [st0]
    have hs7_X : (s7 lrX).length = x.length := by rw [hs7_eq]; simp
    have hs7_T1 : (s7 lrT1).length = wStar.length := by rw [hs7_eq]; simp
    have hw_le : wStar.length ≤ m := wRecSlice_length_le _ _ _ _
    have hcost : 6 * (st0 lrTbl13).length + 4 + (7 * (s1 lrX12).length + 5 +
        (2 * (s2 lrX12).length + 2 + (Cp * (x.length + 1) ^ Dp +
        (m * (CL * (x.length + 0 + m + tbl.length + 2) ^ DL) + 2 +
        (2 * (s5 lrC).length + 2 + (3 * (s6 lrWrev).length + 2 +
        (14 * (s7 lrX).length + 7 * (s7 lrT1).length + 20 +
        (CC * ((pairPacket x wStar).length + tbl.length + 2) ^ DC + 1)))))))) ≤ C_dec * Q ^ D_dec := by
      rw [hs0_13, hs1_12, hs2_12, hs5_C, List.length_replicate, hs7_Wrev, hs7_X, hs7_T1]
      have hpkt_len : (pairPacket x wStar).length = 2 * x.length + wStar.length + 1 := pairPacket_length x wStar
      have hcp : Cp * (x.length + 1) ^ Dp ≤ Cp * Q ^ D_dec := by
        have h1 := Nat.pow_le_pow_left (show x.length + 1 ≤ Q by dsimp [Q]; omega) Dp
        have h2 : Q ^ Dp ≤ Q ^ D_dec :=
          Nat.pow_le_pow_right (by omega : 1 ≤ Q) (le_trans (le_max_left _ _) (le_max_left _ _))
        exact Nat.mul_le_mul_left Cp (le_trans h1 h2)
      have hloop_bd : m * (CL * (x.length + 0 + m + tbl.length + 2) ^ DL) ≤
          cw * CL * (cw + 2) ^ DL * Q ^ D_dec := by
        have hsum : x.length + 0 + m + tbl.length + 2 ≤ (cw + 2) * Q ^ kw1 := by
          have hq_def : x.length + 0 + m + tbl.length + 2 = Q + m := by dsimp [Q]; omega
          have hq1 : Q ≤ Q ^ kw1 := Nat.le_self_pow (by dsimp [kw1]; omega) Q
          rw [hq_def]; nlinarith only [hm_le, hq1, hQkw1_ge]
        have hpow := Nat.mul_le_mul_left CL (Nat.pow_le_pow_left hsum DL)
        rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
        have hmul := Nat.mul_le_mul hm_le hpow
        have heq1 : cw * Q ^ kw1 * (CL * ((cw + 2) ^ DL * Q ^ (kw1 * DL))) =
            cw * CL * (cw + 2) ^ DL * Q ^ (kw1 + DL * kw1) := by
          rw [Nat.pow_add]; ring_nf
        have hexp : Q ^ (kw1 + DL * kw1) ≤ Q ^ D_dec :=
          Nat.pow_le_pow_right (by omega) (le_trans (le_max_left _ _) (le_max_right _ _))
        calc m * (CL * (x.length + 0 + m + tbl.length + 2) ^ DL)
            ≤ cw * Q ^ kw1 * (CL * ((cw + 2) ^ DL * Q ^ (kw1 * DL))) := hmul
          _ = cw * CL * (cw + 2) ^ DL * Q ^ (kw1 + DL * kw1) := heq1
          _ ≤ cw * CL * (cw + 2) ^ DL * Q ^ D_dec := Nat.mul_le_mul_left _ hexp
      have hcmp_bd : CC * ((pairPacket x wStar).length + tbl.length + 2) ^ DC ≤
          CC * (cw + 3) ^ DC * Q ^ D_dec := by
        have hsum : (pairPacket x wStar).length + tbl.length + 2 ≤ (cw + 3) * Q ^ kw1 := by
          have hq_def : 2 * x.length + wStar.length + 1 + tbl.length + 2 ≤ 2 * Q + m := by
            dsimp [Q]; omega
          have hq1 : Q ≤ Q ^ kw1 := Nat.le_self_pow (by dsimp [kw1]; omega) Q
          rw [hpkt_len]
          nlinarith only [hq_def, hm_le, hq1, hQkw1_ge]
        have hpow := Nat.mul_le_mul_left CC (Nat.pow_le_pow_left hsum DC)
        rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
        have heq1 : CC * ((cw + 3) ^ DC * Q ^ (kw1 * DC)) =
            CC * (cw + 3) ^ DC * Q ^ (DC * kw1) := by ring_nf
        have hexp : Q ^ (DC * kw1) ≤ Q ^ D_dec :=
          Nat.pow_le_pow_right (by omega) (le_trans (le_max_right _ _) (le_max_right _ _))
        calc CC * ((pairPacket x wStar).length + tbl.length + 2) ^ DC
            ≤ CC * ((cw + 3) ^ DC * Q ^ (kw1 * DC)) := hpow
          _ = CC * (cw + 3) ^ DC * Q ^ (DC * kw1) := heq1
          _ ≤ CC * (cw + 3) ^ DC * Q ^ D_dec := Nat.mul_le_mul_left _ hexp
      have hlin_bd : 6 * tbl.length + 4 + (7 * x.length + 5 + (2 * x.length + 2 +
          (2 + (2 * m + 2 + (3 * wStar.length + 2 + (14 * x.length + 7 * wStar.length + 20 + 1)))))) ≤
          (12 * cw + 61) * Q ^ D_dec := by
        have hxt : 6 * tbl.length + 23 * x.length ≤ 23 * Q := by dsimp [Q]; omega
        have hmD : m ≤ cw * Q ^ D_dec := le_trans hm_le (Nat.mul_le_mul_left cw hQkw_d)
        have h12 : 12 * cw * Q ^ D_dec = 12 * (cw * Q ^ D_dec) := by ring
        calc 6 * tbl.length + 4 + (7 * x.length + 5 + (2 * x.length + 2 +
              (2 + (2 * m + 2 + (3 * wStar.length + 2 + (14 * x.length + 7 * wStar.length + 20 + 1))))))
            ≤ 23 * Q + 12 * m + 38 := by omega
          _ ≤ 23 * Q ^ D_dec + 12 * (cw * Q ^ D_dec) + 38 * Q ^ D_dec := by nlinarith only [hQ1, hQ_one, hmD]
          _ = (12 * cw + 61) * Q ^ D_dec := by rw [← h12]; ring
      have hfin_nat :
          (Cp + cw * CL * (cw + 2) ^ DL + 12 * cw + CC * (cw + 3) ^ DC + 61) * Q ^ D_dec ≤
            C_dec * Q ^ D_dec :=
        Nat.mul_le_mul_right _ (by dsimp [C_dec]; omega)
      calc 6 * tbl.length + 4 + (7 * x.length + 5 + (2 * x.length + 2 + (Cp * (x.length + 1) ^ Dp +
            (m * (CL * (x.length + 0 + m + tbl.length + 2) ^ DL) + 2 + (2 * m + 2 +
            (3 * wStar.length + 2 + (14 * x.length + 7 * wStar.length + 20 +
            (CC * ((pairPacket x wStar).length + tbl.length + 2) ^ DC + 1))))))))
          ≤ Cp * Q ^ D_dec + cw * CL * (cw + 2) ^ DL * Q ^ D_dec +
              CC * (cw + 3) ^ DC * Q ^ D_dec + (12 * cw + 61) * Q ^ D_dec := by omega
        _ = (Cp + cw * CL * (cw + 2) ^ DL + 12 * cw + CC * (cw + 3) ^ DC + 61) * Q ^ D_dec := by ring
        _ ≤ C_dec * Q ^ D_dec := hfin_nat
    simp only [fnL]
    change ∃ st', SB (lOupDecBlock M_U M_T M cw kw) st0
      (if decide (M.eval (fun q => decide (M_T.eval tallyO q = some true))
          (pairPacket x wStar) = some true) then 1 else 0) st' (C_dec * Q ^ D_dec)
    dsimp only [lOupDecBlock]
    cases hret : decide (M.eval (fun q => decide (M_T.eval tallyO q = some true))
        (pairPacket x wStar) = some true) with
    | false =>
        have hif : (if decide (M.eval (fun q => decide (M_T.eval tallyO q = some true))
            (pairPacket x wStar) = some true) = true then (0 : Fin 2) else 1) = 1 := by
          rw [hret]; rfl
        rw [hif] at e_cmp
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact ⟨_, sb_weaken (sb_seq1 e_mv (sb_seq1 e_cpX (sb_seq1 e_clX (sb_seq1 e_poly'
          (sb_seq1 e_lp (sb_seq1 e_clC (sb_seq1 e_rev (sb_seq1 e_pk
            (sb_seq2_1 e_cmp (sb_ret 0 _)))))))))) hcost⟩
    | true =>
        have hif : (if decide (M.eval (fun q => decide (M_T.eval tallyO q = some true))
            (pairPacket x wStar) = some true) = true then (0 : Fin 2) else 1) = 0 := by
          rw [hret]; rfl
        rw [hif] at e_cmp
        simp only [↓reduceIte]
        exact ⟨_, sb_weaken (sb_seq1 e_mv (sb_seq1 e_cpX (sb_seq1 e_clX (sb_seq1 e_poly'
          (sb_seq1 e_lp (sb_seq1 e_clC (sb_seq1 e_rev (sb_seq1 e_pk
            (sb_seq2_0 e_cmp (sb_ret 1 _)))))))))) hcost⟩
  obtain ⟨p_dec, cd, kd, hp_dec⟩ := hdec
  -- Polynomial `Q_all(n)` dominating all `T₀`-queries made by `M_U` and `M_T`.
  let cOuter := 2 + cw + 2
  let kOuter := kw1
  let cMid := M.cL * cOuter ^ M.kL + 2
  let kMid := M.kL * kOuter
  let cPktU := (cw * 2 + 4) ^ 2 + 2
  let kPktU := 2 * kw1
  let cH := M_U.cL * cPktU ^ M_U.kL + M_T.cL * cMid ^ M_T.kL + M.cL * cOuter ^ M.kL + 5
  let kH := max (M_U.kL * kPktU) (max (M_T.kL * kMid) (M.kL * kOuter))
  obtain ⟨M_L, _, _, hML⟩ := buildTallyQueryMachine false p_dec cd kd cH kH
  refine ⟨T₀, hT₀_np, M_L, fun O hO x => ?_⟩
  have hO_eq : ∀ q : Word, O q = T₀ q := fun q => by
    cases hTq : T₀ q with
    | true => exact (hO q).1 hTq
    | false => exact (hO q).2 (by simp [hTq])
  have hm := hML O x
  simp only [Bool.false_eq_true, ↓reduceIte] at hm
  rw [hm, hp_dec]
  let Q_tbl := (cH + 1) * (x.length + 1) ^ kH
  let tbl := (List.range Q_tbl).map (fun r => O (List.replicate r true))
  let tallyO : Word → Bool := fun q =>
    decide (q = List.replicate q.length true) && tbl.getD q.length false
  have htbl_eq : tbl = (List.range Q_tbl).map (fun r => T₀ (List.replicate r true)) := by
    dsimp [tbl]; congr 1; ext r; exact hO_eq _
  have hT₀_tally : InBM_Tally T₀ := hT₀_np.1
  have hU_agree : ∀ j : Nat, j < cw * (x.length + 1) ^ kw → ∀ odd : Bool,
      M_U.eval tallyO (List.replicate (pack2 x.length (2 * j + (if odd then 1 else 0))) true) =
        M_U.eval T₀ (List.replicate (pack2 x.length (2 * j + (if odd then 1 else 0))) true) := by
    intro j hj odd
    let pkt := List.replicate (pack2 x.length (2 * j + (if odd then 1 else 0))) true
    have h1 : x.length + (2 * j + (if odd then 1 else 0)) ≤ (2 * cw + 3) * (x.length + 1) ^ kw1 := by
      have hx1 : x.length + 1 ≤ (x.length + 1) ^ kw1 := Nat.le_self_pow (by dsimp [kw1]; omega) _
      have hj1 : j ≤ cw * (x.length + 1) ^ kw1 :=
        le_trans (Nat.le_of_lt hj) (Nat.mul_le_mul_left cw (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
      have hb1 : (if odd then 1 else 0) ≤ (x.length + 1) ^ kw1 := by
        have hp := Nat.one_le_pow kw1 (x.length + 1) (by omega)
        cases odd
        · simp
        · simp; exact hp
      nlinarith only [hx1, hj1, hb1]
    have hpk_bd : pkt.length + 1 ≤ cPktU * (x.length + 1) ^ kPktU := by
      have hp1 := Nat.mul_le_mul h1 h1
      have hone : 1 ≤ (x.length + 1) ^ kPktU := Nat.one_le_pow _ _ (by omega)
      have hcb_le : (2 * j + (if odd then 1 else 0)) ≤ 2 * cw * (x.length + 1) ^ kPktU := by
        have hq := Nat.pow_le_pow_right (by omega : 1 ≤ x.length + 1)
          (show kw ≤ kPktU by dsimp [kPktU, kw1]; omega)
        have h2 := Nat.mul_le_mul_left cw hq
        have hj_succ : j + 1 ≤ cw * (x.length + 1) ^ kPktU := le_trans hj h2
        have h2_eq : 2 * cw * (x.length + 1) ^ kPktU = 2 * (cw * (x.length + 1) ^ kPktU) := by ring
        cases odd with
        | false => simp; linarith only [hj_succ, h2_eq]
        | true => simp; linarith only [hj_succ, h2_eq]
      have hlen : pkt.length = (x.length + (2 * j + (if odd then 1 else 0))) *
          (x.length + (2 * j + (if odd then 1 else 0))) + (2 * j + (if odd then 1 else 0)) := by
        simp [pkt, pack2]
      have hsq : ((2 * cw + 3) * (x.length + 1) ^ kw1) * ((2 * cw + 3) * (x.length + 1) ^ kw1) =
          (2 * cw + 3) ^ 2 * (x.length + 1) ^ kPktU := by
        dsimp [kPktU]; rw [show 2 * kw1 = kw1 + kw1 by omega, Nat.pow_add]; ring
      dsimp [cPktU]
      nlinarith only [hlen, hp1, hsq, hcb_le, hone]
    have hq_lt : M_U.maxQueryLen pkt < Q_tbl := by
      have hq1 : M_U.maxQueryLen pkt ≤ M_U.cL * (cPktU * (x.length + 1) ^ kPktU) ^ M_U.kL :=
        Nat.mul_le_mul_left M_U.cL (Nat.pow_le_pow_left hpk_bd M_U.kL)
      rw [Nat.mul_pow, ← Nat.pow_mul] at hq1
      have hq2 : (x.length + 1) ^ (kPktU * M_U.kL) ≤ (x.length + 1) ^ kH :=
        Nat.pow_le_pow_right (by omega) (by rw [Nat.mul_comm]; exact le_max_left _ _)
      have hone : 1 ≤ (x.length + 1) ^ kH := Nat.one_le_pow _ _ (by omega)
      have hc : M_U.cL * cPktU ^ M_U.kL < cH + 1 := by dsimp [cH]; omega
      calc M_U.maxQueryLen pkt ≤ M_U.cL * cPktU ^ M_U.kL * (x.length + 1) ^ (kPktU * M_U.kL) := by
            simpa [Nat.mul_assoc] using hq1
        _ ≤ M_U.cL * cPktU ^ M_U.kL * (x.length + 1) ^ kH := Nat.mul_le_mul_left _ hq2
        _ < (cH + 1) * (x.length + 1) ^ kH := by nlinarith only [hc, hone]
    refine (M_U.eval_eq_of_agree pkt (fun q hq => ?_)).1
    dsimp only [tallyO]
    rw [htbl_eq]
    exact tallyTable_agree hT₀_tally Q_tbl q (lt_of_le_of_lt hq hq_lt)
  have hf_eq : ∀ j : Nat, j < cw * (x.length + 1) ^ kw →
      decide (M_U.eval tallyO (List.replicate (pack2 x.length (2 * j)) true) = some true) =
        oupWitnessBitTally M T cw kw (List.replicate (pack2 x.length (2 * j)) true) := by
    intro j hj
    have h1 := hU_agree j hj false
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h1
    rw [h1, hMU T₀ hPV₀]
    simp
  have hg_eq : ∀ j : Nat, j < cw * (x.length + 1) ^ kw →
      decide (M_U.eval tallyO (List.replicate (pack2 x.length (2 * j + 1)) true) = some true) =
        oupWitnessBitTally M T cw kw (List.replicate (pack2 x.length (2 * j + 1)) true) := by
    intro j hj
    have h1 := hU_agree j hj true
    simp only [↓reduceIte] at h1
    rw [h1, hMU T₀ hPV₀]
    simp
  let U := oupWitnessBitTally M T cw kw
  let wStar := wRecSlice
    (fun j => U (List.replicate (pack2 x.length (2 * j)) true))
    (fun j => U (List.replicate (pack2 x.length (2 * j + 1)) true))
    0 (cw * (x.length + 1) ^ kw)
  have hw_eq : wRecSlice
      (fun j => decide (M_U.eval tallyO (List.replicate (pack2 x.length (2 * j)) true) = some true))
      (fun j => decide (M_U.eval tallyO (List.replicate (pack2 x.length (2 * j + 1)) true) = some true))
      0 (cw * (x.length + 1) ^ kw) = wStar := by
    have hgen : ∀ (m s : Nat), s + m = cw * (x.length + 1) ^ kw →
        wRecSlice
          (fun j => decide (M_U.eval tallyO (List.replicate (pack2 x.length (2 * j)) true) = some true))
          (fun j => decide (M_U.eval tallyO (List.replicate (pack2 x.length (2 * j + 1)) true) = some true))
          s m = wRecSlice
          (fun j => U (List.replicate (pack2 x.length (2 * j)) true))
          (fun j => U (List.replicate (pack2 x.length (2 * j + 1)) true))
          s m := by
      intro m
      induction m with
      | zero => intro s _; simp [wRecSlice]
      | succ m' ih =>
          intro s hm'
          rw [wRecSlice_succ, wRecSlice_succ, ih (s + 1) (by omega), hf_eq s (by omega), hg_eq s (by omega)]
    exact hgen _ 0 (by omega)
  obtain ⟨hw_bd, hw_corr⟩ := wRecSlice_eq_unique_witness L hOUP_clean x
  have hM_agree : M.eval (fun q => decide (M_T.eval tallyO q = some true)) (pairPacket x wStar) =
      M.eval T (pairPacket x wStar) := by
    refine (M.eval_eq_of_agree (pairPacket x wStar) (fun q hq => ?_)).1
    have hpkt_bd : (pairPacket x wStar).length + 1 ≤ cOuter * (x.length + 1) ^ kOuter := by
      have hx1 : x.length + 1 ≤ (x.length + 1) ^ kOuter := Nat.le_self_pow (by dsimp [kOuter, kw1]; omega) _
      have hw1 : wStar.length ≤ cw * (x.length + 1) ^ kOuter :=
        le_trans hw_bd (Nat.mul_le_mul_left cw (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
      have hone : 1 ≤ (x.length + 1) ^ kOuter := Nat.one_le_pow _ _ (by omega)
      rw [pairPacket_length]
      dsimp [cOuter]
      nlinarith only [hx1, hw1, hone]
    have hq_outer : q.length + 1 ≤ cMid * (x.length + 1) ^ kMid := by
      have h1 : M.maxQueryLen (pairPacket x wStar) ≤ M.cL * (cOuter * (x.length + 1) ^ kOuter) ^ M.kL :=
        Nat.mul_le_mul_left M.cL (Nat.pow_le_pow_left hpkt_bd M.kL)
      rw [Nat.mul_pow, ← Nat.pow_mul, show kOuter * M.kL = kMid by dsimp [kMid]; ring] at h1
      have hone : 1 ≤ (x.length + 1) ^ kMid := Nat.one_le_pow _ _ (by omega)
      have hq' : M.maxQueryLen (pairPacket x wStar) ≤ M.cL * cOuter ^ M.kL * (x.length + 1) ^ kMid := by
        calc M.maxQueryLen (pairPacket x wStar)
            ≤ M.cL * (cOuter ^ M.kL * (x.length + 1) ^ kMid) := h1
          _ = M.cL * cOuter ^ M.kL * (x.length + 1) ^ kMid := (Nat.mul_assoc _ _ _).symm
      dsimp [cMid]
      nlinarith only [hq, hq', hone]
    have hqT_lt : M_T.maxQueryLen q < Q_tbl := by
      have h1 : M_T.maxQueryLen q ≤ M_T.cL * (cMid * (x.length + 1) ^ kMid) ^ M_T.kL :=
        Nat.mul_le_mul_left M_T.cL (Nat.pow_le_pow_left hq_outer M_T.kL)
      rw [Nat.mul_pow, ← Nat.pow_mul] at h1
      have h2 : (x.length + 1) ^ (kMid * M_T.kL) ≤ (x.length + 1) ^ kH :=
        Nat.pow_le_pow_right (by omega) (by rw [Nat.mul_comm]; exact le_trans (le_max_left _ _) (le_max_right _ _))
      have hone : 1 ≤ (x.length + 1) ^ kH := Nat.one_le_pow _ _ (by omega)
      have hc : M_T.cL * cMid ^ M_T.kL < cH + 1 := by dsimp [cH]; omega
      calc M_T.maxQueryLen q ≤ M_T.cL * cMid ^ M_T.kL * (x.length + 1) ^ (kMid * M_T.kL) := by
            simpa [Nat.mul_assoc] using h1
        _ ≤ M_T.cL * cMid ^ M_T.kL * (x.length + 1) ^ kH := Nat.mul_le_mul_left _ h2
        _ < (cH + 1) * (x.length + 1) ^ kH := by nlinarith only [hc, hone]
    have hMT_ag : M_T.eval tallyO q = M_T.eval T₀ q := by
      refine (M_T.eval_eq_of_agree q (fun q' hq' => ?_)).1
      dsimp only [tallyO]
      rw [htbl_eq]
      exact tallyTable_agree hT₀_tally Q_tbl q' (lt_of_le_of_lt hq' hqT_lt)
    rw [hMT_ag, hMT T₀ hPV₀ q]
    simp
  dsimp only [fnL]
  rw [hw_eq]
  change some (decide (M.eval (fun q => decide (M_T.eval tallyO q = some true))
    (pairPacket x wStar) = some true)) = some (L x)
  rw [hM_agree, hw_corr]

/-- **Hirsch `TR26-352` Theorem 4.1:** Every language in the oblivious unambiguous hierarchy
`OUH = ⋃_k OUΣ_k^P` is decidable in deterministic polynomial time relative to a tally `NP` oracle
(`OUH ⊆ P^{TALLY ∩ NP}`). -/
theorem thm_4_1_ouh_subset_p_tally_np {L : Word → Bool} (hL : InBM_OUH L) :
    ∃ T : Word → Bool, InBM_Tally_NP T ∧ InBM_P_Lang T L := by
  have hlevel : ∀ k : Nat, ∀ A : Word → Bool, InBM_OUSigmaK k A →
      ∃ T : Word → Bool, InBM_Tally_NP T ∧ InBM_P_Lang T A := by
    intro k
    induction k with
    | zero =>
        intro A hA
        exact ⟨fun _ => false, false_inBM_Tally_NP, inBM_P_Clocked_implies_P_Lang_false hA⟩
    | succ k ih =>
        intro A hA
        rcases hA with ⟨B, hB_sig, hB_A⟩
        obtain ⟨T₁, hT₁_np, hT₁_B⟩ := ih B hB_sig
        exact inBM_P_Lang_of_OUP_Tally hT₁_np (inBM_OUP_Lang_comp_tally hT₁_np.1 hT₁_B hB_A)
  rcases hL with ⟨k, hk⟩
  exact hlevel k L hk

/-- **Hirsch `TR26-352` Corollary 4.2:** Every language in `OUH` lies in non-adaptive polynomial
time with an `ONP` oracle (`OUH ⊆ P_∥^{ONP}`), via `OUH ⊆ P^{TALLY ∩ NP}` (`thm_4_1_ouh_subset_p_tally_np`)
combined with Proposition 2.6 (`prop_2_6_tally_NP_parallel`). -/
theorem cor_4_2_ouh_subset_p_parallel_onp {L : Word → Bool} (hL : InBM_OUH L) :
    ∃ T : Word → Bool, InBM_ONP T ∧ InBM_P_Parallel_Lang T L := by
  obtain ⟨T, hT_np, hT_L⟩ := thm_4_1_ouh_subset_p_tally_np hL
  obtain ⟨hpar, hONP⟩ := prop_2_6_tally_NP_parallel hT_np
  exact ⟨T, hONP, (hpar L).mp hT_L⟩

end OUHToTallyNPAndParallelONP

/-! ## Section 2 (`§3`): Canonical `OGTD[NP]` and `P/OptP` -/

section CanonicalOGTDAndOptP

/-- Destructively tests whether `st rIn` consists entirely of `false` bits (`exit 0` iff all
`false`), clearing `rIn` (`rFlag = []`). -/
def sbAllFalseDestr (k : Nat) (rIn rFlag : Fin k) : StackBlock k 2 :=
  sbSeq1
    (.loop (sbIfPop rIn (sbRet 0) (sbRet 1) (sbSeq1 (sbClear k rIn) (sbSeq1 (.push rFlag true) (sbRet 0)))))
    (sbIfPop rFlag (sbRet 0) (sbRet 1) (sbRet 1))

/-- `SB` specification for `sbAllFalseDestr`. -/
theorem sb_allFalseDestr {k : Nat} {rIn rFlag : Fin k} (hne : rIn ≠ rFlag)
    (st : SBState k) (hrf : st rFlag = []) :
    SB (sbAllFalseDestr k rIn rFlag) st
      (if decide (st rIn = List.replicate (st rIn).length false) then 0 else 1)
      (sbUpd st rIn []) (3 * (st rIn).length + 5) := by
  let loopBody : StackBlock k 2 :=
    sbIfPop rIn (sbRet 0) (sbRet 1) (sbSeq1 (sbClear k rIn) (sbSeq1 (.push rFlag true) (sbRet 0)))
  have hloop : ∀ (w : Word) (sa : SBState k), sa rIn = w → sa rFlag = [] →
      SB (.loop loopBody) sa 0
        (sbUpd (sbUpd sa rIn []) rFlag (if decide (w = List.replicate w.length false) then [] else [true]))
        (3 * w.length + 3) := by
    intro w
    induction w with
    | nil =>
        intro sa hr1 hrf1
        have hst : sbUpd (sbUpd sa rIn []) rFlag [] = sa := by
          funext r
          by_cases h1 : r = rFlag; · subst h1; simp [sbUpd, hrf1]
          by_cases h2 : r = rIn; · subst h2; simp [sbUpd, h1, hr1]
          simp [sbUpd, h1, h2]
        simp only [List.length_nil, List.replicate_zero, decide_true, ↓reduceIte]
        rw [hst]
        exact sb_weaken (sb_loop_exit (sb_ifPop_empty
          (Bf := sbRet 1) (Bt := sbSeq1 (sbClear k rIn) (sbSeq1 (.push rFlag true) (sbRet 0)))
          hr1 (sb_ret (0 : Fin 2) sa))) (by omega)
    | cons b tl ih =>
        intro sa hr1 hrf1
        cases b with
        | true =>
            have hc := sb_clear rIn (sbUpd sa rIn tl)
            have hp := sb_push rFlag true (sbUpd (sbUpd sa rIn tl) rIn [])
            have hr := sb_ret (0 : Fin 2)
              (sbUpd (sbUpd (sbUpd sa rIn tl) rIn []) rFlag
                (true :: sbUpd (sbUpd sa rIn tl) rIn [] rFlag))
            have hbody := sb_ifPop_true (B0 := sbRet 0) (Bf := sbRet 1) hr1
              (sb_seq1 hc (sb_seq1 hp hr))
            have hst : sbUpd (sbUpd (sbUpd sa rIn tl) rIn []) rFlag
                (true :: sbUpd (sbUpd sa rIn tl) rIn [] rFlag) =
                sbUpd (sbUpd sa rIn []) rFlag [true] := by
              funext r
              by_cases h1 : r = rFlag; · subst h1; simp [sbUpd, hne.symm, hrf1]
              by_cases h2 : r = rIn; · subst h2; simp [sbUpd, h1]
              simp [sbUpd, h1, h2]
            have hne_rep : true :: tl ≠ List.replicate (true :: tl).length false := by
              intro h; simp [List.replicate_succ] at h
            simp only [hne_rep, decide_false, Bool.false_eq_true, ↓reduceIte]
            rw [hst] at hbody
            have hstep := sb_loop_exit hbody
            have hlen : (sbUpd sa rIn tl rIn).length = tl.length := by simp [sbUpd]
            rw [hlen] at hstep
            exact sb_weaken hstep (by simp; omega)
        | false =>
            have hs := ih (sbUpd sa rIn tl) (by simp [sbUpd]) (by simp [sbUpd, hne.symm, hrf1])
            have hbody := sb_ifPop_false (B0 := sbRet 0)
              (Bt := sbSeq1 (sbClear k rIn) (sbSeq1 (.push rFlag true) (sbRet 0))) hr1
              (sb_ret (1 : Fin 2) (sbUpd sa rIn tl))
            have hstep := sb_loop_step hbody hs
            have hst : sbUpd (sbUpd (sbUpd sa rIn tl) rIn []) rFlag
                (if decide (tl = List.replicate tl.length false) then [] else [true]) =
                sbUpd (sbUpd sa rIn []) rFlag
                  (if decide (false :: tl = List.replicate (false :: tl).length false) then [] else [true]) := by
              have heq : decide (tl = List.replicate tl.length false) =
                  decide (false :: tl = List.replicate (false :: tl).length false) := by
                simp [List.replicate_succ]
              rw [heq]
              funext r
              by_cases h1 : r = rFlag; · subst h1; simp [sbUpd]
              by_cases h2 : r = rIn; · subst h2; simp [sbUpd, h1]
              simp [sbUpd, h1, h2]
            rw [hst] at hstep
            exact sb_weaken hstep (by simp; omega)
  have e1 := hloop (st rIn) st rfl hrf
  by_cases heq : st rIn = List.replicate (st rIn).length false
  · have hdec : decide (st rIn = List.replicate (st rIn).length false) = true := decide_eq_true heq
    rw [hdec] at e1 ⊢
    simp only [↓reduceIte] at e1 ⊢
    have hfl : sbUpd (sbUpd st rIn []) rFlag [] = sbUpd st rIn [] := by
      funext r; by_cases h1 : r = rFlag <;> simp [sbUpd, h1, hrf]
    rw [hfl] at e1
    have e2 := sb_ifPop_empty (Bf := sbRet (1 : Fin 2)) (Bt := sbRet (1 : Fin 2))
      (show sbUpd st rIn [] rFlag = [] by simp [sbUpd, hne.symm, hrf])
      (sb_ret (0 : Fin 2) (sbUpd st rIn []))
    exact sb_weaken (sb_seq1 e1 e2) (by omega)
  · have hdec : decide (st rIn = List.replicate (st rIn).length false) = false := decide_eq_false heq
    rw [hdec] at e1 ⊢
    simp only [Bool.false_eq_true, ↓reduceIte] at e1 ⊢
    have hfl : sbUpd (sbUpd (sbUpd st rIn []) rFlag [true]) rFlag [] = sbUpd st rIn [] := by
      funext r; by_cases h1 : r = rFlag <;> simp [sbUpd, h1, hrf]
    have e2 := sb_ifPop_true (B0 := sbRet (0 : Fin 2)) (Bf := sbRet (1 : Fin 2))
      (show sbUpd (sbUpd st rIn []) rFlag [true] rFlag = [true] by simp [sbUpd])
      (sb_ret (1 : Fin 2) _)
    rw [hfl] at e2
    exact sb_weaken (sb_seq1 e1 e2) (by omega)

/-- Pops `(st rCnt).length` bits from `st rSrc`, prepending their reversal onto `st rDstRev`
and clearing `rCnt` (`exit 0` iff `(st rCnt).length ≤ (st rSrc).length`, `rScr = []`). -/
def sbPopBits (k : Nat) (rCnt rSrc rDstRev rScr : Fin k) : StackBlock k 2 :=
  sbSeq1
    (.loop (sbIfPop rCnt (sbRet 0)
      (sbIfPop rSrc (sbSeq1 (.push rScr true) (sbRet 0))
        (sbSeq1 (.push rDstRev false) (sbRet 1))
        (sbSeq1 (.push rDstRev true) (sbRet 1)))
      (sbIfPop rSrc (sbSeq1 (.push rScr true) (sbRet 0))
        (sbSeq1 (.push rDstRev false) (sbRet 1))
        (sbSeq1 (.push rDstRev true) (sbRet 1)))))
    (sbIfPop rScr (sbRet 0) (sbSeq1 (sbClear k rCnt) (sbRet 1)) (sbSeq1 (sbClear k rCnt) (sbRet 1)))

/-- `SB` specification for `sbPopBits`. -/
theorem sb_popBits {k : Nat} {rCnt rSrc rDstRev rScr : Fin k}
    (hnodup : ([rCnt, rSrc, rDstRev, rScr].map Fin.val).Nodup)
    (st : SBState k) (hscr : st rScr = []) :
    let m := (st rCnt).length
    SB (sbPopBits k rCnt rSrc rDstRev rScr) st
      (if m ≤ (st rSrc).length then 0 else 1)
      (if m ≤ (st rSrc).length then
         sbUpd (sbUpd (sbUpd st rCnt []) rSrc ((st rSrc).drop m)) rDstRev
           (((st rSrc).take m).reverse ++ st rDstRev)
       else
         sbUpd (sbUpd (sbUpd st rCnt []) rSrc []) rDstRev ((st rSrc).reverse ++ st rDstRev))
      (5 * m + 5) := by
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.mem_nil_iff,
    or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hnodup
  rcases hnodup with ⟨⟨hCS, hCD, hCF⟩, ⟨hSD, hSF⟩, hDF⟩
  have hCS' : rCnt ≠ rSrc := fun h => hCS (congrArg Fin.val h)
  have hCD' : rCnt ≠ rDstRev := fun h => hCD (congrArg Fin.val h)
  have hCF' : rCnt ≠ rScr := fun h => hCF (congrArg Fin.val h)
  have hSD' : rSrc ≠ rDstRev := fun h => hSD (congrArg Fin.val h)
  have hSF' : rSrc ≠ rScr := fun h => hSF (congrArg Fin.val h)
  have hDF' : rDstRev ≠ rScr := fun h => hDF (congrArg Fin.val h)
  let stepOne : StackBlock k 2 := sbIfPop rSrc (sbSeq1 (.push rScr true) (sbRet 0))
    (sbSeq1 (.push rDstRev false) (sbRet 1)) (sbSeq1 (.push rDstRev true) (sbRet 1))
  let loopBody := sbIfPop rCnt (sbRet 0) stepOne stepOne
  have hloop : ∀ (c s d : Word) (sa : SBState k),
      sa rCnt = c → sa rSrc = s → sa rDstRev = d → sa rScr = [] →
      SB (.loop loopBody) sa 0
        (if c.length ≤ s.length then
           sbUpd (sbUpd (sbUpd sa rCnt []) rSrc (s.drop c.length)) rDstRev
             ((s.take c.length).reverse ++ d)
         else
           sbUpd (sbUpd (sbUpd (sbUpd sa rCnt (c.drop (s.length + 1))) rSrc [])
             rDstRev (s.reverse ++ d)) rScr [true])
        (if c.length ≤ s.length then 4 * c.length + 3 else 4 * s.length + 5) := by
    intro c
    induction c with
    | nil =>
        intro s d sa hc hs hd _
        have heq : sbUpd (sbUpd (sbUpd sa rCnt []) rSrc (s.drop 0)) rDstRev ((s.take 0).reverse ++ d) = sa := by
          funext r
          by_cases h1 : r = rDstRev; · subst h1; simp [sbUpd, hd]
          by_cases h2 : r = rSrc; · subst h2; simp [sbUpd, h1, hs]
          by_cases h3 : r = rCnt; · subst h3; simp [sbUpd, h1, h2, hc]
          simp [sbUpd, h1, h2, h3]
        simp only [List.length_nil, heq]
        split_ifs with h_if
        · exact sb_weaken (sb_loop_exit (sb_ifPop_empty (Bf := stepOne) (Bt := stepOne) hc
            (sb_ret (0 : Fin 2) sa))) (by omega)
        · exact absurd (Nat.zero_le s.length) h_if
    | cons bc cs ih =>
        intro s d sa hc hs hd hsc
        have hpop : ∀ (sOut : SBState k) (q : Fin 2) (cost : Nat),
            SB stepOne (sbUpd sa rCnt cs) q sOut cost →
            SB loopBody sa q sOut (1 + cost) := by
          intro sOut q cost h1
          cases bc with
          | false => exact sb_ifPop_false hc h1
          | true => exact sb_ifPop_true hc h1
        cases s with
        | nil =>
            simp only [List.length_nil, List.reverse_nil, List.nil_append,
              List.drop_succ_cons, List.drop_zero]
            split_ifs with h_if
            · exfalso; simp at h_if
            · have hstep : SB stepOne (sbUpd sa rCnt cs) 0
                  (sbUpd (sbUpd (sbUpd (sbUpd sa rCnt cs) rSrc []) rDstRev d) rScr [true]) 3 := by
                have hp := sb_push rScr true (sbUpd sa rCnt cs)
                have hr := sb_ret (0 : Fin 2)
                  (sbUpd (sbUpd sa rCnt cs) rScr (true :: sbUpd sa rCnt cs rScr))
                have hfin : sbUpd (sbUpd sa rCnt cs) rScr (true :: sbUpd sa rCnt cs rScr) =
                    sbUpd (sbUpd (sbUpd (sbUpd sa rCnt cs) rSrc []) rDstRev d) rScr [true] := by
                  funext r
                  by_cases h1 : r = rScr
                  · rw [h1, sbUpd_self, sbUpd_self, sbUpd_val_ne _ _ (Ne.symm hCF), hsc]
                  by_cases h2 : r = rDstRev
                  · rw [h2, sbUpd_val_ne _ _ hDF, sbUpd_val_ne _ _ hDF, sbUpd_self,
                      sbUpd_val_ne _ _ (Ne.symm hCD), hd]
                  by_cases h3 : r = rSrc
                  · rw [h3, sbUpd_val_ne _ _ hSF, sbUpd_val_ne _ _ hSF, sbUpd_val_ne _ _ hSD,
                      sbUpd_self, sbUpd_val_ne _ _ (Ne.symm hCS), hs]
                  rw [sbUpd_val_ne _ _ (fun h => h1 (Fin.ext h)),
                    sbUpd_val_ne _ _ (fun h => h1 (Fin.ext h)),
                    sbUpd_val_ne _ _ (fun h => h2 (Fin.ext h)),
                    sbUpd_val_ne _ _ (fun h => h3 (Fin.ext h))]
                rw [hfin] at hp hr
                have hs_src : sbUpd sa rCnt cs rSrc = [] := by
                  rw [sbUpd_val_ne _ _ (Ne.symm hCS), hs]
                dsimp only [stepOne]
                exact sb_ifPop_empty hs_src (sb_seq1 hp hr)
              exact sb_weaken (sb_loop_exit (hpop _ 0 3 hstep)) (by omega)
        | cons bs ss =>
            let s1 := sbUpd (sbUpd sa rCnt cs) rSrc ss
            let s2 := sbUpd s1 rDstRev (bs :: d)
            have hstep : SB loopBody sa 1 s2 4 := by
              have hp : SB (.push rDstRev bs) s1 0 s2 1 := by
                have hd1 : s1 rDstRev = d := by
                  dsimp [s1]; rw [sbUpd_val_ne _ _ (Ne.symm hSD), sbUpd_val_ne _ _ (Ne.symm hCD), hd]
                simpa [s2, hd1] using sb_push rDstRev bs s1
              have h1 : SB stepOne (sbUpd sa rCnt cs) 1 s2 3 := by
                have hs_src : sbUpd sa rCnt cs rSrc = bs :: ss := by
                  rw [sbUpd_val_ne _ _ (Ne.symm hCS), hs]
                dsimp only [stepOne]
                cases bs with
                | false => exact sb_ifPop_false hs_src (sb_seq1 hp (sb_ret 1 s2))
                | true => exact sb_ifPop_true hs_src (sb_seq1 hp (sb_ret 1 s2))
              exact hpop s2 1 3 h1
            have hs2_cnt : s2 rCnt = cs := by
              dsimp [s2, s1]; rw [sbUpd_val_ne _ _ hCD, sbUpd_val_ne _ _ hCS, sbUpd_self]
            have hs2_src : s2 rSrc = ss := by
              dsimp [s2, s1]; rw [sbUpd_val_ne _ _ hSD, sbUpd_self]
            have hs2_dst : s2 rDstRev = bs :: d := by dsimp [s2]; rw [sbUpd_self]
            have hs2_scr : s2 rScr = [] := by
              dsimp [s2, s1]
              rw [sbUpd_val_ne _ _ (Ne.symm hDF), sbUpd_val_ne _ _ (Ne.symm hSF),
                sbUpd_val_ne _ _ (Ne.symm hCF), hsc]
            have hih := ih ss (bs :: d) s2 hs2_cnt hs2_src hs2_dst hs2_scr
            have hlt := sb_loop_step hstep hih
            by_cases hle : (bc :: cs).length ≤ (bs :: ss).length
            · have hle' : cs.length ≤ ss.length := by simp at hle; omega
              simp only [hle, hle', ↓reduceIte] at hlt ⊢
              have heq : sbUpd (sbUpd (sbUpd s2 rCnt []) rSrc (ss.drop cs.length)) rDstRev
                  ((ss.take cs.length).reverse ++ (bs :: d)) =
                  sbUpd (sbUpd (sbUpd sa rCnt []) rSrc ((bs :: ss).drop (bc :: cs).length)) rDstRev
                    (((bs :: ss).take (bc :: cs).length).reverse ++ d) := by
                funext r
                by_cases h1 : r = rDstRev
                · subst h1; simp [sbUpd, List.take_succ_cons, List.reverse_cons, List.append_assoc]
                by_cases h2 : r = rSrc
                · subst h2; simp [sbUpd, h1, List.drop_succ_cons]
                by_cases h3 : r = rCnt
                · subst h3; simp [sbUpd, h1, h2]
                simp [sbUpd, h1, h2, h3, s2, s1]
              rw [heq] at hlt
              exact sb_weaken hlt (by simp; omega)
            · have hle' : ¬ (cs.length ≤ ss.length) := by simp at hle; omega
              simp only [hle, hle', ↓reduceIte] at hlt ⊢
              have heq : sbUpd (sbUpd (sbUpd (sbUpd s2 rCnt (cs.drop (ss.length + 1))) rSrc [])
                    rDstRev (ss.reverse ++ (bs :: d))) rScr [true] =
                  sbUpd (sbUpd (sbUpd (sbUpd sa rCnt ((bc :: cs).drop ((bs :: ss).length + 1)))
                    rSrc []) rDstRev ((bs :: ss).reverse ++ d)) rScr [true] := by
                funext r
                by_cases h0 : r = rScr; · subst h0; simp [sbUpd]
                by_cases h1 : r = rDstRev
                · subst h1; simp [sbUpd, h0, List.reverse_cons, List.append_assoc]
                by_cases h2 : r = rSrc; · subst h2; simp [sbUpd, h0, h1]
                by_cases h3 : r = rCnt
                · subst h3; simp [sbUpd, h0, h1, h2, List.drop_succ_cons]
                simp [sbUpd, h0, h1, h2, h3, s2, s1]
              rw [heq] at hlt
              exact sb_weaken hlt (by simp; omega)
  have e1 := hloop (st rCnt) (st rSrc) (st rDstRev) st rfl rfl rfl hscr
  by_cases hle : (st rCnt).length ≤ (st rSrc).length
  · simp only [hle, ↓reduceIte] at e1 ⊢
    have hsc : sbUpd (sbUpd (sbUpd st rCnt []) rSrc ((st rSrc).drop (st rCnt).length)) rDstRev
        (((st rSrc).take (st rCnt).length).reverse ++ st rDstRev) rScr = [] := by
      rw [sbUpd_val_ne _ _ (Ne.symm hDF), sbUpd_val_ne _ _ (Ne.symm hSF),
        sbUpd_val_ne _ _ (Ne.symm hCF), hscr]
    have e2 := sb_ifPop_empty (Bf := sbSeq1 (sbClear k rCnt) (sbRet 1))
      (Bt := sbSeq1 (sbClear k rCnt) (sbRet 1)) hsc (sb_ret (0 : Fin 2) _)
    exact sb_weaken (sb_seq1 e1 e2) (by omega)
  · simp only [hle, ↓reduceIte] at e1 ⊢
    let sMid := sbUpd (sbUpd (sbUpd (sbUpd st rCnt ((st rCnt).drop ((st rSrc).length + 1)))
      rSrc []) rDstRev ((st rSrc).reverse ++ st rDstRev)) rScr [true]
    have e2_cl := sb_clear rCnt (sbUpd sMid rScr [])
    have hfin : sbUpd (sbUpd sMid rScr []) rCnt [] =
        sbUpd (sbUpd (sbUpd st rCnt []) rSrc []) rDstRev ((st rSrc).reverse ++ st rDstRev) := by
      funext r
      by_cases h3 : r = rCnt
      · rw [h3, sbUpd_self, sbUpd_val_ne _ _ hCD, sbUpd_val_ne _ _ hCS, sbUpd_self]
      by_cases h1 : r = rDstRev
      · rw [h1, sbUpd_val_ne _ _ (Ne.symm hCD), sbUpd_val_ne _ _ hDF]
        dsimp [sMid]; rw [sbUpd_val_ne _ _ hDF, sbUpd_self, sbUpd_self]
      by_cases h2 : r = rSrc
      · rw [h2, sbUpd_val_ne _ _ (Ne.symm hCS), sbUpd_val_ne _ _ hSF, sbUpd_val_ne _ _ hSD]
        dsimp [sMid]
        rw [sbUpd_val_ne _ _ hSF, sbUpd_val_ne _ _ hSD, sbUpd_self, sbUpd_self]
      by_cases h4 : r = rScr
      · rw [h4, sbUpd_val_ne _ _ (Ne.symm hCF), sbUpd_self, sbUpd_val_ne _ _ (Ne.symm hDF),
          sbUpd_val_ne _ _ (Ne.symm hSF), sbUpd_val_ne _ _ (Ne.symm hCF), hscr]
      rw [sbUpd_val_ne _ _ (fun h => h3 (Fin.ext h)), sbUpd_val_ne _ _ (fun h => h4 (Fin.ext h))]
      dsimp [sMid]
      rw [sbUpd_val_ne _ _ (fun h => h4 (Fin.ext h)), sbUpd_val_ne _ _ (fun h => h1 (Fin.ext h)),
        sbUpd_val_ne _ _ (fun h => h2 (Fin.ext h)), sbUpd_val_ne _ _ (fun h => h3 (Fin.ext h)),
        sbUpd_val_ne _ _ (fun h => h1 (Fin.ext h)), sbUpd_val_ne _ _ (fun h => h2 (Fin.ext h)),
        sbUpd_val_ne _ _ (fun h => h3 (Fin.ext h))]
    have e2 := sb_ifPop_true (B0 := sbRet (0 : Fin 2)) (Bf := sbSeq1 (sbClear k rCnt) (sbRet 1))
      (show sMid rScr = [true] by simp [sMid]) (sb_seq1 e2_cl (sb_ret (1 : Fin 2) _))
    rw [hfin] at e2
    have hsMid_len : (sbUpd sMid rScr [] rCnt).length =
        ((st rCnt).drop ((st rSrc).length + 1)).length := by
      dsimp [sMid]
      rw [sbUpd_val_ne _ _ hCF, sbUpd_val_ne _ _ hCF, sbUpd_val_ne _ _ hCD,
        sbUpd_val_ne _ _ hCS, sbUpd_self]
    rw [hsMid_len] at e2
    have hdrop : ((st rCnt).drop ((st rSrc).length + 1)).length =
        (st rCnt).length - ((st rSrc).length + 1) := List.length_drop
    have hge : (st rSrc).length + 1 ≤ (st rCnt).length := by omega
    exact sb_weaken (sb_seq1 e1 e2) (by omega)

/-- Drops `(st rCnt).length` bits from `st rSrc` and clears `rCnt` (`exit 0` iff
`(st rCnt).length ≤ (st rSrc).length`, `rScr = []`). -/
def sbDropBits (k : Nat) (rCnt rSrc rScr : Fin k) : StackBlock k 2 :=
  sbSeq1
    (.loop (sbIfPop rCnt (sbRet 0)
      (sbIfPop rSrc (sbSeq1 (.push rScr true) (sbRet 0)) (sbRet 1) (sbRet 1))
      (sbIfPop rSrc (sbSeq1 (.push rScr true) (sbRet 0)) (sbRet 1) (sbRet 1))))
    (sbIfPop rScr (sbRet 0) (sbSeq1 (sbClear k rCnt) (sbRet 1)) (sbSeq1 (sbClear k rCnt) (sbRet 1)))

/-- `SB` specification for `sbDropBits`. -/
theorem sb_dropBits {k : Nat} {rCnt rSrc rScr : Fin k}
    (hnodup : ([rCnt, rSrc, rScr].map Fin.val).Nodup)
    (st : SBState k) (hscr : st rScr = []) :
    let m := (st rCnt).length
    SB (sbDropBits k rCnt rSrc rScr) st
      (if m ≤ (st rSrc).length then 0 else 1)
      (if m ≤ (st rSrc).length then sbUpd (sbUpd st rCnt []) rSrc ((st rSrc).drop m)
       else sbUpd (sbUpd st rCnt []) rSrc [])
      (5 * m + 5) := by
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.mem_nil_iff,
    or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hnodup
  rcases hnodup with ⟨⟨hCS, hCF⟩, hSF⟩
  let stepOne : StackBlock k 2 := sbIfPop rSrc (sbSeq1 (.push rScr true) (sbRet 0)) (sbRet 1) (sbRet 1)
  let loopBody := sbIfPop rCnt (sbRet 0) stepOne stepOne
  have hloop : ∀ (c s : Word) (sa : SBState k),
      sa rCnt = c → sa rSrc = s → sa rScr = [] →
      SB (.loop loopBody) sa 0
        (if c.length ≤ s.length then sbUpd (sbUpd sa rCnt []) rSrc (s.drop c.length)
         else sbUpd (sbUpd (sbUpd sa rCnt (c.drop (s.length + 1))) rSrc []) rScr [true])
        (if c.length ≤ s.length then 4 * c.length + 3 else 4 * s.length + 5) := by
    intro c
    induction c with
    | nil =>
        intro s sa hc hs _
        have heq : sbUpd (sbUpd sa rCnt []) rSrc (s.drop 0) = sa := by
          funext r
          by_cases h1 : r = rSrc
          · rw [h1, sbUpd_self, List.drop_zero, hs]
          by_cases h2 : r = rCnt
          · rw [h2, sbUpd_val_ne _ _ hCS, sbUpd_self, hc]
          rw [sbUpd_val_ne _ _ (fun h => h1 (Fin.ext h)), sbUpd_val_ne _ _ (fun h => h2 (Fin.ext h))]
        simp only [List.length_nil, heq]
        split_ifs with h_if
        · exact sb_weaken (sb_loop_exit (sb_ifPop_empty (Bf := stepOne) (Bt := stepOne) hc
            (sb_ret (0 : Fin 2) sa))) (by omega)
        · exact absurd (Nat.zero_le s.length) h_if
    | cons bc cs ih =>
        intro s sa hc hs hsc
        have hpop : ∀ (sOut : SBState k) (q : Fin 2) (cost : Nat),
            SB stepOne (sbUpd sa rCnt cs) q sOut cost →
            SB loopBody sa q sOut (1 + cost) := fun _ _ _ h1 => by
          cases bc with
          | false => exact sb_ifPop_false hc h1
          | true => exact sb_ifPop_true hc h1
        cases s with
        | nil =>
            simp only [List.length_nil, List.drop_succ_cons, List.drop_zero]
            split_ifs with h_if
            · exfalso; simp at h_if
            · have hstep : SB stepOne (sbUpd sa rCnt cs) 0
                  (sbUpd (sbUpd (sbUpd sa rCnt cs) rSrc []) rScr [true]) 3 := by
                have hp := sb_push rScr true (sbUpd sa rCnt cs)
                have hr := sb_ret (0 : Fin 2)
                  (sbUpd (sbUpd sa rCnt cs) rScr (true :: sbUpd sa rCnt cs rScr))
                have hfin : sbUpd (sbUpd sa rCnt cs) rScr (true :: sbUpd sa rCnt cs rScr) =
                    sbUpd (sbUpd (sbUpd sa rCnt cs) rSrc []) rScr [true] := by
                  funext r
                  by_cases h1 : r = rScr
                  · rw [h1, sbUpd_self, sbUpd_self, sbUpd_val_ne _ _ (Ne.symm hCF), hsc]
                  by_cases h2 : r = rSrc
                  · rw [h2, sbUpd_val_ne _ _ hSF, sbUpd_val_ne _ _ hSF, sbUpd_self,
                      sbUpd_val_ne _ _ (Ne.symm hCS), hs]
                  rw [sbUpd_val_ne _ _ (fun h => h1 (Fin.ext h)),
                    sbUpd_val_ne _ _ (fun h => h1 (Fin.ext h)),
                    sbUpd_val_ne _ _ (fun h => h2 (Fin.ext h))]
                rw [hfin] at hp hr
                have hs_src : sbUpd sa rCnt cs rSrc = [] := by
                  rw [sbUpd_val_ne _ _ (Ne.symm hCS), hs]
                dsimp only [stepOne]
                exact sb_ifPop_empty hs_src (sb_seq1 hp hr)
              exact sb_weaken (sb_loop_exit (hpop _ 0 3 hstep)) (by omega)
        | cons bs ss =>
            let s1 := sbUpd (sbUpd sa rCnt cs) rSrc ss
            have hstep : SB loopBody sa 1 s1 3 := by
              have h1 : SB stepOne (sbUpd sa rCnt cs) 1 s1 2 := by
                have hs_src : sbUpd sa rCnt cs rSrc = bs :: ss := by
                  rw [sbUpd_val_ne _ _ (Ne.symm hCS), hs]
                dsimp only [stepOne]
                cases bs with
                | false => exact sb_ifPop_false hs_src (sb_ret 1 s1)
                | true => exact sb_ifPop_true hs_src (sb_ret 1 s1)
              exact hpop s1 1 2 h1
            have hs1_cnt : s1 rCnt = cs := by
              dsimp [s1]; rw [sbUpd_val_ne _ _ hCS, sbUpd_self]
            have hs1_src : s1 rSrc = ss := by dsimp [s1]; rw [sbUpd_self]
            have hs1_scr : s1 rScr = [] := by
              dsimp [s1]; rw [sbUpd_val_ne _ _ (Ne.symm hSF), sbUpd_val_ne _ _ (Ne.symm hCF), hsc]
            have hih := ih ss s1 hs1_cnt hs1_src hs1_scr
            have hlt := sb_loop_step hstep hih
            by_cases hle : (bc :: cs).length ≤ (bs :: ss).length
            · have hle' : cs.length ≤ ss.length := by simp at hle; omega
              simp only [hle, hle', ↓reduceIte] at hlt ⊢
              have heq : sbUpd (sbUpd s1 rCnt []) rSrc (ss.drop cs.length) =
                  sbUpd (sbUpd sa rCnt []) rSrc ((bs :: ss).drop (bc :: cs).length) := by
                funext r; by_cases h1 : r = rSrc <;> by_cases h2 : r = rCnt <;>
                  simp [s1, sbUpd, h1, h2, List.drop_succ_cons]
              rw [heq] at hlt
              exact sb_weaken hlt (by simp; omega)
            · have hle' : ¬ (cs.length ≤ ss.length) := by simp at hle; omega
              simp only [hle, hle', ↓reduceIte] at hlt ⊢
              have heq : sbUpd (sbUpd (sbUpd s1 rCnt (cs.drop (ss.length + 1))) rSrc []) rScr [true] =
                  sbUpd (sbUpd (sbUpd sa rCnt ((bc :: cs).drop ((bs :: ss).length + 1))) rSrc [])
                    rScr [true] := by
                funext r; by_cases h0 : r = rScr <;> by_cases h1 : r = rSrc <;>
                  by_cases h2 : r = rCnt <;> simp [s1, sbUpd, h0, h1, h2, List.drop_succ_cons]
              rw [heq] at hlt
              exact sb_weaken hlt (by simp; omega)
  have e1 := hloop (st rCnt) (st rSrc) st rfl rfl hscr
  by_cases hle : (st rCnt).length ≤ (st rSrc).length
  · simp only [hle, ↓reduceIte] at e1 ⊢
    have hsc : sbUpd (sbUpd st rCnt []) rSrc ((st rSrc).drop (st rCnt).length) rScr = [] := by
      rw [sbUpd_val_ne _ _ (Ne.symm hSF), sbUpd_val_ne _ _ (Ne.symm hCF), hscr]
    exact sb_weaken (sb_seq1 e1 (sb_ifPop_empty (Bf := sbSeq1 (sbClear k rCnt) (sbRet 1))
      (Bt := sbSeq1 (sbClear k rCnt) (sbRet 1)) hsc (sb_ret 0 _))) (by omega)
  · simp only [hle, ↓reduceIte] at e1 ⊢
    let sMid := sbUpd (sbUpd (sbUpd st rCnt ((st rCnt).drop ((st rSrc).length + 1))) rSrc []) rScr [true]
    have e2_cl := sb_clear rCnt (sbUpd sMid rScr [])
    have hfin : sbUpd (sbUpd sMid rScr []) rCnt [] = sbUpd (sbUpd st rCnt []) rSrc [] := by
      funext r
      by_cases h2 : r = rCnt
      · rw [h2, sbUpd_self, sbUpd_val_ne _ _ hCS, sbUpd_self]
      by_cases h1 : r = rSrc
      · rw [h1, sbUpd_val_ne _ _ (Ne.symm hCS), sbUpd_val_ne _ _ hSF]
        dsimp [sMid]; rw [sbUpd_val_ne _ _ hSF, sbUpd_self, sbUpd_self]
      by_cases h3 : r = rScr
      · rw [h3, sbUpd_val_ne _ _ (Ne.symm hCF), sbUpd_self, sbUpd_val_ne _ _ (Ne.symm hSF),
          sbUpd_val_ne _ _ (Ne.symm hCF), hscr]
      rw [sbUpd_val_ne _ _ (fun h => h2 (Fin.ext h)), sbUpd_val_ne _ _ (fun h => h3 (Fin.ext h))]
      dsimp [sMid]
      rw [sbUpd_val_ne _ _ (fun h => h3 (Fin.ext h)), sbUpd_val_ne _ _ (fun h => h1 (Fin.ext h)),
        sbUpd_val_ne _ _ (fun h => h2 (Fin.ext h)),
        sbUpd_val_ne _ _ (fun h => h1 (Fin.ext h)),
        sbUpd_val_ne _ _ (fun h => h2 (Fin.ext h))]
    have e2 := sb_ifPop_true (B0 := sbRet (0 : Fin 2)) (Bf := sbSeq1 (sbClear k rCnt) (sbRet 1))
      (show sMid rScr = [true] by simp [sMid]) (sb_seq1 e2_cl (sb_ret (1 : Fin 2) _))
    rw [hfin] at e2
    have hsMid_len : (sbUpd sMid rScr [] rCnt).length = ((st rCnt).drop ((st rSrc).length + 1)).length := by
      dsimp [sMid]; rw [sbUpd_val_ne _ _ hCF, sbUpd_val_ne _ _ hCF, sbUpd_val_ne _ _ hCS, sbUpd_self]
    rw [hsMid_len] at e2
    have hdrop : ((st rCnt).drop ((st rSrc).length + 1)).length =
        (st rCnt).length - ((st rSrc).length + 1) := List.length_drop
    have hge : (st rSrc).length + 1 ≤ (st rCnt).length := by omega
    exact sb_weaken (sb_seq1 e1 e2) (by omega)

/-- Transitivity of `wordLexLt`. -/
theorem wordLexLt_trans {u v w : Word} (h1 : wordLexLt u v = true)
    (h2 : wordLexLt v w = true) : wordLexLt u w = true := by
  induction u generalizing v w with
  | nil => cases h1
  | cons bu us ih =>
      cases v with
      | nil => cases bu <;> cases h1
      | cons bv vs =>
          cases w with
          | nil => cases bv <;> cases h2
          | cons bw ws =>
              cases bu <;> cases bv <;> cases bw <;> dsimp [wordLexLt] at h1 h2 ⊢
              all_goals first | rfl | exact ih h1 h2 | contradiction

/-- Prefix monotonicity of `≤_lex` (`¬ wordLexLt v u`) on equal-length words. -/
theorem wordLexLt_take_le {u v : Word} (hle : u.length = v.length)
    (hnot : wordLexLt v u = false) (r : Nat) :
    wordLexLt (v.take r) (u.take r) = false := by
  induction r generalizing u v with
  | zero => simp [wordLexLt]
  | succ r' ih =>
      cases u with
      | nil => cases v <;> simp_all [wordLexLt]
      | cons bu us =>
          cases v with
          | nil => simp at hle
          | cons bv vs =>
              simp only [List.length_cons, Nat.add_right_cancel_iff] at hle
              cases bu <;> cases bv <;> simp [wordLexLt] at hnot ⊢
              · exact ih hle hnot
              · exact ih hle hnot

/-- Singleton-extension comparison for `wordLexLt`. -/
theorem wordLexLt_append_singleton (p : Word) (b : Bool) :
    wordLexLt (p ++ [b]) (p ++ [true]) = decide (b = false) := by
  induction p with
  | nil => cases b <;> simp [wordLexLt]
  | cons hd tl ih => cases hd <;> simp [wordLexLt, ih]

/-- Strict monotonicity of `n ↦ n + c * (n + 1)^k`. -/
theorem strictMono_polyAdd {c k n₁ n₂ : Nat} (h : n₁ < n₂) :
    n₁ + c * (n₁ + 1) ^ k < n₂ + c * (n₂ + 1) ^ k := by
  have h1 : (n₁ + 1) ^ k ≤ (n₂ + 1) ^ k := Nat.pow_le_pow_left (by omega) k
  have h2 := Nat.mul_le_mul_left c h1
  omega

private def findPolySplit (cwPad kwPad target : Nat) (xRev rem : Word) : Option (Word × Word) :=
  if xRev.length + cwPad * (xRev.length + 1) ^ kwPad = target then some (xRev.reverse, rem)
  else match rem with
    | [] => none
    | b :: tl => findPolySplit cwPad kwPad target (b :: xRev) tl

private lemma findPolySplit_sound {cwPad kwPad target : Nat} :
    ∀ (xRev rem x rest : Word),
      findPolySplit cwPad kwPad target xRev rem = some (x, rest) →
      x ++ rest = xRev.reverse ++ rem ∧ x.length + cwPad * (x.length + 1) ^ kwPad = target
  | xRev, [], x, rest, h => by
      dsimp [findPolySplit] at h
      by_cases heq : xRev.length + cwPad * (xRev.length + 1) ^ kwPad = target
      · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp [heq]
      · simp [heq] at h
  | xRev, b :: tl, x, rest, h => by
      dsimp [findPolySplit] at h
      by_cases heq : xRev.length + cwPad * (xRev.length + 1) ^ kwPad = target
      · simp only [heq, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩
        simp [heq]
      · simp only [heq, ↓reduceIte] at h
        have ih := findPolySplit_sound (b :: xRev) tl x rest h
        simpa [List.reverse_cons, List.append_assoc] using ih

private lemma findPolySplit_complete {cwPad kwPad : Nat}
    {x rest : Word} :
    ∀ (xRev rem : Word),
      xRev.reverse ++ rem = x ++ rest →
      xRev.length ≤ x.length →
      findPolySplit cwPad kwPad (x.length + cwPad * (x.length + 1) ^ kwPad) xRev rem =
        some (x, rest) := by
  intro xRev rem hcat hle
  induction rem generalizing xRev with
  | nil =>
      have hx : xRev.length = x.length := by
        have h1 : xRev.length = (x ++ rest).length := by simpa using congrArg List.length hcat
        simp at h1; omega
      have hrv : xRev.reverse = x := by
        have hlen : xRev.reverse.length = x.length := by simp [hx]
        have h1 := congrArg (List.take x.length) hcat
        rw [List.append_nil, List.take_of_length_le hlen.le, List.take_left' (rfl : x.length = x.length)] at h1
        exact h1
      have hrst : rest = [] := by
        have h1 : (xRev.reverse).length = x.length := by simp [hx]
        simpa [hrv] using hcat
      dsimp [findPolySplit]
      simp [hx, hrv, hrst.symm]
  | cons b tl ih =>
      by_cases heq : xRev.length = x.length
      · have hrv : xRev.reverse = x := by
          have hlen : xRev.reverse.length = x.length := by simp [heq]
          have h1 := congrArg (List.take x.length) hcat
          simpa [List.take_left' hlen, List.take_left' (rfl : x.length = x.length)] using h1
        have hrst : b :: tl = rest := by
          simpa [hrv] using hcat
        dsimp [findPolySplit]
        simp [heq, hrv, hrst]
      · have hlt : xRev.length < x.length := by omega
        have hne : xRev.length + cwPad * (xRev.length + 1) ^ kwPad ≠
            x.length + cwPad * (x.length + 1) ^ kwPad :=
          Nat.ne_of_lt (strictMono_polyAdd hlt)
        dsimp [findPolySplit]
        simp only [hne, ↓reduceIte]
        exact ih (b :: xRev) (by simpa [List.reverse_cons, List.append_assoc] using hcat) (by simp; omega)

/-- Every uniform `ONP` language belongs to `SATCertificate.InNP` (`ONP ⊆ NP`). -/
theorem inBM_ONP_implies_inNP {A : Word → Bool} (hA : InBM_ONP A) : SATCertificate.InNP A := by
  rcases hA with ⟨p, cw, kw, ct, kt, hONP⟩
  let cwPad := 2 * cw + 6
  let kwPad := max kw 1
  let rU : Fin 30 := ⟨12, by omega⟩
  let rXRev : Fin 30 := ⟨13, by omega⟩
  let rX : Fin 30 := ⟨14, by omega⟩
  let rULen : Fin 30 := ⟨15, by omega⟩
  let rO1 : Fin 30 := ⟨16, by omega⟩
  let rO2 : Fin 30 := ⟨17, by omega⟩
  let rBa : Fin 30 := ⟨18, by omega⟩
  let rPw : Fin 30 := ⟨19, by omega⟩
  let rS1 : Fin 30 := ⟨20, by omega⟩
  let rS2 : Fin 30 := ⟨21, by omega⟩
  let rW : Fin 30 := ⟨22, by omega⟩
  let rPad : Fin 30 := ⟨23, by omega⟩
  let rArg : Fin 30 := ⟨24, by omega⟩
  let rScr : Fin 30 := ⟨25, by omega⟩
  let rFound : Fin 30 := ⟨26, by omega⟩
  let splitStep : StackBlock 30 2 :=
    sbSeq1 (sbPolyP 30 cwPad kwPad 1 rXRev rO1 rBa rPw rS1 rS2)
      (sbSeq1 (sbPushLenOnes 30 rXRev rO1 rScr)
        (sbSeq1 (sbCopyWord 30 rULen rO2 rScr)
          (sbSeq2 (sbUnaryEqClean 30 rO1 rO2 rScr)
            (sbSeq1 (.push rFound true) (sbRet 0))
            (sbIfPop rU (sbRet 0) (sbSeq1 (.push rXRev false) (sbRet 1))
              (sbSeq1 (.push rXRev true) (sbRet 1))))))
  let tailDec : StackBlock 30 2 :=
    sbSeq1 (sbClear 30 rULen)
      (sbSeq1 (sbRevInto 30 rXRev rX)
        (sbSeq2 (sbUnpackPairTotal 30 rU rW rPad rScr)
          (sbSeq2 (sbCheckPolyLen true 30 cw kw rX rW rO1 rO2 rBa rPw rS1 rS2)
            (sbSeq2 (sbCallPairBM p ct kt 18 rX rW rArg rScr)
              (sbRet 1) (sbRet 0))
            (sbRet 0))
          (sbRet 0)))
  let decB : StackBlock 30 2 :=
    sbSeq1 (sbPushLenOnes 30 rU rULen rScr)
      (sbSeq1 (.loop splitStep)
        (sbIfPop rFound (sbRet 0) tailDec tailDec))
  obtain ⟨Cp, Dp, hPolyP⟩ := sb_polyP_poly (k := 30) cwPad kwPad 1 (by omega)
    (rX := rXRev) (rOut := rO1) (rBase := rBa) (rPow := rPw) (rScr1 := rS1) (rScr2 := rS2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  obtain ⟨CL, DL, hLenW⟩ := sb_checkPolyLen true 30 cw kw
    (rX := rX) (rW := rW) (rOut1 := rO1) (rOut2 := rO2)
    (rBase := rBa) (rPow := rPw) (rScr1 := rS1) (rScr2 := rS2) (by decide)
  obtain ⟨CB, DB, hBM⟩ := sb_callPairBM p ct kt 18
    (rA := rX) (rB := rW) (rArg := rArg) (rScr := rScr) (by simp [rArg]) (by decide)
  let fn : Word → Bool := fun u =>
    match findPolySplit cwPad kwPad u.length [] u with
    | none => false
    | some (x, wpad) =>
        match unpackPairProof wpad with
        | none => false
        | some (w, _) =>
            decide (w.length ≤ cw * (x.length + 1) ^ kw) &&
            decide (BinaryMachine.evaluate p (pairPacket x w) (bmClock ct kt (pairPacket x w)) = some true)
  let D_step := max (max Dp kwPad) 2
  let C_step := Cp + 6 * cwPad + 40
  let D_tot := max (D_step + 1) (max DL DB)
  let C_tot := C_step + CL + CB + 200
  have hstep_once : ∀ (u xRev rem : Word) (st : SBState 30),
      st rXRev = xRev → st rU = rem → st rULen = List.replicate u.length true →
      (∀ r : Fin 30, r ≠ rXRev → r ≠ rU → r ≠ rULen → st r = []) →
      xRev.length + rem.length ≤ u.length →
      let cost := C_step * (u.length + 2) ^ D_step
      if xRev.length + cwPad * (xRev.length + 1) ^ kwPad = u.length then
        SB splitStep st 0 (sbUpd st rFound [true]) cost
      else match rem with
        | [] => SB splitStep st 0 st cost
        | b :: tl => SB splitStep st 1 (sbUpd (sbUpd st rU tl) rXRev (b :: xRev)) cost := by
    intro u xRev rem st hXR hU hUL hzero hbd cost
    let M := u.length + 2
    have hM1 : 1 ≤ M := by dsimp [M]; omega
    have hM_dp : (xRev.length + 1) ^ Dp ≤ M ^ D_step :=
      le_trans (Nat.pow_le_pow_left (by dsimp [M]; omega) Dp)
        (Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_max_left _ _)))
    have hM_kw : (xRev.length + 1) ^ kwPad ≤ M ^ D_step :=
      le_trans (Nat.pow_le_pow_left (by dsimp [M]; omega) kwPad)
        (Nat.pow_le_pow_right hM1 (le_trans (le_max_right _ _) (le_max_left _ _)))
    have hM_lin : u.length + 2 ≤ M ^ D_step := by
      have h1 : M ≤ M ^ D_step := Nat.le_self_pow (by dsimp [D_step]; omega) M
      simpa [M] using h1
    have hM_one : 1 ≤ M ^ D_step := Nat.one_le_pow _ _ hM1
    have e1 := hPolyP st
      (hzero _ (by decide) (by decide) (by decide)) (hzero _ (by decide) (by decide) (by decide))
      (hzero _ (by decide) (by decide) (by decide)) (hzero _ (by decide) (by decide) (by decide))
      (hzero _ (by decide) (by decide) (by decide))
    rw [hXR] at e1
    let s1 := sbUpd st rO1 (List.replicate (cwPad * (xRev.length + 1) ^ kwPad) true)
    have hs1_Scr : s1 rScr = [] := by
      dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide)]; exact hzero _ (by decide) (by decide) (by decide)
    have e2 := sb_pushLenOnes (k := 30) (src := rXRev) (dst := rO1) (scr := rScr)
      (by decide) (by decide) (by decide) s1 hs1_Scr
    let s2 := sbUpd s1 rO1 (List.replicate (s1 rXRev).length true ++ s1 rO1)
    have hs2_Scr : s2 rScr = [] := by dsimp [s2]; rw [sbUpd_val_ne _ _ (by decide), hs1_Scr]
    have hs2_UL : s2 rULen = List.replicate u.length true := by
      dsimp [s2, s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hUL]
    have e3 := sb_copyWord (k := 30) (src := rULen) (dst := rO2) (scr := rScr)
      (by decide) (by decide) (by decide) s2 hs2_Scr
    let s3 := sbUpd s2 rO2 (s2 rULen ++ s2 rO2)
    have hs3_Scr : s3 rScr = [] := by dsimp [s3]; rw [sbUpd_val_ne _ _ (by decide), hs2_Scr]
    have e4 := sb_unaryEqClean (k := 30) (rA := rO1) (rB := rO2) (rScr := rScr)
      (by decide) (by decide) (by decide) s3 hs3_Scr
    have hs3_O1 : (s3 rO1).length = xRev.length + cwPad * (xRev.length + 1) ^ kwPad := by
      dsimp [s3]; rw [sbUpd_val_ne _ _ (by decide)]
      dsimp [s2]; rw [sbUpd_self]; dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide), hXR, sbUpd_self]
      simp
    have hs3_O2 : (s3 rO2).length = u.length := by
      dsimp [s3]; rw [sbUpd_self, hs2_UL]
      have hO2_z : s2 rO2 = [] := by
        dsimp [s2, s1]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]
        exact hzero _ (by decide) (by decide) (by decide)
      rw [hO2_z]; simp
    rw [hs3_O1, hs3_O2] at e4
    let s4 := sbUpd (sbUpd s3 rO1 []) rO2 []
    have hs4_eq : s4 = st := by
      funext r
      by_cases h17 : r = rO2
      · subst h17; dsimp [s4]; rw [sbUpd_self]; exact (hzero _ (by decide) (by decide) (by decide)).symm
      by_cases h16 : r = rO1
      · subst h16; dsimp [s4]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_self]
        exact (hzero _ (by decide) (by decide) (by decide)).symm
      dsimp [s4, s3, s2, s1]
      rw [sbUpd_val_ne _ _ (fun h => h17 (Fin.ext h)), sbUpd_val_ne _ _ (fun h => h16 (Fin.ext h)),
        sbUpd_val_ne _ _ (fun h => h17 (Fin.ext h)), sbUpd_val_ne _ _ (fun h => h16 (Fin.ext h)),
        sbUpd_val_ne _ _ (fun h => h16 (Fin.ext h))]
    change SB _ s3 _ s4 _ at e4
    rw [hs4_eq] at e4
    have hs1_XR : (s1 rXRev).length = xRev.length := by
      dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide), hXR]
    have hs2_UL_len : (s2 rULen).length = u.length := by rw [hs2_UL]; simp
    have hpre_bd : Cp * (xRev.length + 1) ^ Dp + (7 * (s1 rXRev).length + 7 +
        (7 * (s2 rULen).length + 5 + (6 * (xRev.length + cwPad * (xRev.length + 1) ^ kwPad) +
        4 * u.length + 14 + 3))) ≤ cost := by
      rw [hs1_XR, hs2_UL_len]
      have hcp : Cp * (xRev.length + 1) ^ Dp ≤ Cp * M ^ D_step := Nat.mul_le_mul_left Cp hM_dp
      have hcw : 6 * cwPad * (xRev.length + 1) ^ kwPad ≤ 6 * cwPad * M ^ D_step :=
        Nat.mul_le_mul_left (6 * cwPad) hM_kw
      have hxM : xRev.length ≤ u.length := by omega
      have hlin : 7 * xRev.length + 7 + (7 * u.length + 5 + (6 * xRev.length + 4 * u.length + 14 + 3)) ≤
          40 * M ^ D_step := by nlinarith only [hxM, hM_lin, hM_one]
      have hmul : 6 * (xRev.length + cwPad * (xRev.length + 1) ^ kwPad) =
          6 * xRev.length + 6 * cwPad * (xRev.length + 1) ^ kwPad := by ring
      have hsum : Cp * M ^ D_step + 6 * cwPad * M ^ D_step + 40 * M ^ D_step = cost := by
        dsimp [cost, C_step, M]; ring
      omega
    by_cases heq : xRev.length + cwPad * (xRev.length + 1) ^ kwPad = u.length
    · simp only [heq, beq_self_eq_true, ↓reduceIte] at e4 ⊢
      have e_push := sb_push rFound true st
      have hf0 : st rFound = [] := hzero _ (by decide) (by decide) (by decide)
      have hfin : sbUpd st rFound (true :: st rFound) = sbUpd st rFound [true] := by rw [hf0]
      rw [hfin] at e_push
      exact sb_weaken (sb_seq1 e1 (sb_seq1 e2 (sb_seq1 e3 (sb_seq2_0 e4 (sb_seq1 e_push (sb_ret 0 _))))))
        (by omega)
    · have hbeq : (xRev.length + cwPad * (xRev.length + 1) ^ kwPad == u.length) = false :=
        beq_false_of_ne heq
      simp only [heq, hbeq, Bool.false_eq_true, ↓reduceIte] at e4 ⊢
      cases rem with
      | nil =>
          have e_pop := sb_ifPop_empty (Bf := sbSeq1 (.push rXRev false) (sbRet 1))
            (Bt := sbSeq1 (.push rXRev true) (sbRet 1)) hU (sb_ret (0 : Fin 2) st)
          exact sb_weaken (sb_seq1 e1 (sb_seq1 e2 (sb_seq1 e3 (sb_seq2_1 e4 e_pop)))) (by omega)
      | cons b tl =>
          let sU := sbUpd st rU tl
          have e_push := sb_push rXRev b sU
          have hsU_XR : sU rXRev = xRev := by dsimp [sU]; rw [sbUpd_val_ne _ _ (by decide), hXR]
          rw [hsU_XR] at e_push
          have e_pop : SB (sbIfPop rU (sbRet (0 : Fin 2)) (sbSeq1 (.push rXRev false) (sbRet (1 : Fin 2)))
              (sbSeq1 (.push rXRev true) (sbRet (1 : Fin 2)))) st 1 (sbUpd sU rXRev (b :: xRev)) 3 := by
            cases b with
            | false => exact sb_ifPop_false hU (sb_seq1 e_push (sb_ret (1 : Fin 2) _))
            | true => exact sb_ifPop_true hU (sb_seq1 e_push (sb_ret (1 : Fin 2) _))
          exact sb_weaken (sb_seq1 e1 (sb_seq1 e2 (sb_seq1 e3 (sb_seq2_1 e4 e_pop)))) (by omega)
  have hloop_spec : ∀ (u xRev rem : Word) (st : SBState 30),
      st rXRev = xRev → st rU = rem → st rULen = List.replicate u.length true →
      (∀ r : Fin 30, r ≠ rXRev → r ≠ rU → r ≠ rULen → st r = []) →
      xRev.length + rem.length ≤ u.length →
      ∃ st', SB (.loop splitStep) st 0 st' ((rem.length + 1) * (C_step * (u.length + 2) ^ D_step)) ∧
        match findPolySplit cwPad kwPad u.length xRev rem with
        | none => st' rFound = []
        | some (x, rest) =>
            st' rFound = [true] ∧ st' rXRev = x.reverse ∧ st' rU = rest ∧
            st' rULen = List.replicate u.length true ∧
            ∀ r : Fin 30, r ≠ rFound → r ≠ rXRev → r ≠ rU → r ≠ rULen → st' r = [] := by
    intro u xRev rem
    induction rem generalizing xRev with
    | nil =>
        intro st hXR hU hUL hzero hbd
        have hstep := hstep_once u xRev [] st hXR hU hUL hzero hbd
        dsimp only [findPolySplit]
        by_cases heq : xRev.length + cwPad * (xRev.length + 1) ^ kwPad = u.length
        · simp only [heq, ↓reduceIte] at hstep ⊢
          refine ⟨_, sb_weaken (sb_loop_exit hstep) (by simp), ?_⟩
          refine ⟨by simp [sbUpd], by rw [sbUpd_val_ne _ _ (by decide), hXR, List.reverse_reverse],
            by rw [sbUpd_val_ne _ _ (by decide), hU],
            by rw [sbUpd_val_ne _ _ (by decide), hUL], fun r hrF hrX hrU hrL => by
              rw [sbUpd_val_ne _ _ (fun h => hrF (Fin.ext h))]; exact hzero r hrX hrU hrL⟩
        · simp only [heq, ↓reduceIte] at hstep ⊢
          refine ⟨st, sb_weaken (sb_loop_exit hstep) (by simp), hzero _ (by decide) (by decide) (by decide)⟩
    | cons b tl ih =>
        intro st hXR hU hUL hzero hbd
        have hstep := hstep_once u xRev (b :: tl) st hXR hU hUL hzero hbd
        dsimp only [findPolySplit]
        by_cases heq : xRev.length + cwPad * (xRev.length + 1) ^ kwPad = u.length
        · simp only [heq, ↓reduceIte] at hstep ⊢
          refine ⟨_, sb_weaken (sb_loop_exit hstep) ?_, ?_⟩
          · exact Nat.le_mul_of_pos_left _ (by omega)
          · refine ⟨by simp [sbUpd], by rw [sbUpd_val_ne _ _ (by decide), hXR, List.reverse_reverse],
              by rw [sbUpd_val_ne _ _ (by decide), hU],
              by rw [sbUpd_val_ne _ _ (by decide), hUL], fun r hrF hrX hrU hrL => by
                rw [sbUpd_val_ne _ _ (fun h => hrF (Fin.ext h))]; exact hzero r hrX hrU hrL⟩
        · simp only [heq, ↓reduceIte] at hstep ⊢
          let sNext := sbUpd (sbUpd st rU tl) rXRev (b :: xRev)
          obtain ⟨st', e_ih, hres⟩ := ih (b :: xRev) sNext
            (by dsimp [sNext]; rw [sbUpd_self])
            (by dsimp [sNext]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_self])
            (by dsimp [sNext]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hUL])
            (fun r hrX hrU hrL => by
              dsimp [sNext]; rw [sbUpd_val_ne _ _ (fun h => hrX (Fin.ext h)),
                sbUpd_val_ne _ _ (fun h => hrU (Fin.ext h))]
              exact hzero r hrX hrU hrL)
            (by simp only [List.length_cons] at hbd ⊢; omega)
          refine ⟨st', sb_weaken (sb_loop_step hstep e_ih) ?_, hres⟩
          simp only [List.length_cons]
          have hmul : (tl.length + 1 + 1) * (C_step * (u.length + 2) ^ D_step) =
              C_step * (u.length + 2) ^ D_step + (tl.length + 1) * (C_step * (u.length + 2) ^ D_step) := by
            ring
          omega
  obtain ⟨p_out, ct_o, kt_o, hp_out⟩ := sbCompileDecider 15 decB fn C_tot D_tot (fun u => by
    let st0 : SBState 30 := fun i => if i.val = 12 then u else []
    let M := u.length + 2
    have hM1 : 1 ≤ M := by dsimp [M]; omega
    have hM_one : 1 ≤ M ^ D_tot := Nat.one_le_pow _ _ hM1
    have hM_lin : M ≤ M ^ D_tot := Nat.le_self_pow (by dsimp [D_tot]; omega) M
    have hM_loop : (u.length + 1) * (C_step * M ^ D_step) ≤ C_step * M ^ D_tot := by
      have h1 : u.length + 1 ≤ M := by dsimp [M]; omega
      have h2 := Nat.mul_le_mul_right (C_step * M ^ D_step) h1
      have hpow : M * (C_step * M ^ D_step) = C_step * M ^ (D_step + 1) := by
        rw [Nat.pow_succ]; ring
      have h3 : M ^ (D_step + 1) ≤ M ^ D_tot := Nat.pow_le_pow_right hM1 (le_max_left _ _)
      calc (u.length + 1) * (C_step * M ^ D_step) ≤ C_step * M ^ (D_step + 1) := by linarith only [h2, hpow]
        _ ≤ C_step * M ^ D_tot := Nat.mul_le_mul_left C_step h3
    have e_pushU := sb_pushLenOnes (k := 30) (src := rU) (dst := rULen) (scr := rScr)
      (by decide) (by decide) (by decide) st0 rfl
    let s1 := sbUpd st0 rULen (List.replicate u.length true)
    have hs1_eq : sbUpd st0 rULen (List.replicate (st0 rU).length true ++ st0 rULen) = s1 := by
      simp [s1, st0, rU, rULen]
    rw [hs1_eq] at e_pushU
    obtain ⟨s2, e_loop, hres⟩ := hloop_spec u [] u s1
      (by dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide)]; simp [st0, rXRev])
      (by dsimp [s1]; rw [sbUpd_val_ne _ _ (by decide)]; simp [st0, rU])
      (by dsimp [s1]; rw [sbUpd_self])
      (fun r hrX hrU hrL => by
        dsimp [s1]; rw [sbUpd_val_ne _ _ (fun h => hrL (Fin.ext h))]
        dsimp [rU] at hrU
        simp [st0, show r.val ≠ 12 by intro h; exact hrU (Fin.ext h)])
      (by simp)
    dsimp only [decB]
    cases hsp : findPolySplit cwPad kwPad u.length [] u with
    | none =>
        rw [hsp] at hres
        simp only [fn, hsp, Bool.false_eq_true, ↓reduceIte]
        have e_pop := sb_ifPop_empty (Bf := tailDec) (Bt := tailDec) hres (sb_ret (0 : Fin 2) s2)
        have hcost : 7 * (st0 rU).length + 7 + ((u.length + 1) * (C_step * M ^ D_step) + (1 + 1)) ≤
            C_tot * M ^ D_tot := by
          have h7 : 7 * (st0 rU).length + 7 + 2 ≤ 200 * M ^ D_tot := by
            have hu : (st0 rU).length ≤ M := by simp [st0, rU, M]
            nlinarith only [hu, hM_lin, hM_one]
          have hsum : C_step * M ^ D_tot + 200 * M ^ D_tot ≤ C_tot * M ^ D_tot := by
            have hcle : C_step + 200 ≤ C_tot := by dsimp [C_tot]; omega
            calc C_step * M ^ D_tot + 200 * M ^ D_tot = (C_step + 200) * M ^ D_tot := by ring
              _ ≤ C_tot * M ^ D_tot := Nat.mul_le_mul_right _ hcle
          omega
        exact ⟨s2, sb_weaken (sb_seq1 e_pushU (sb_seq1 e_loop e_pop)) hcost⟩
    | some xrest =>
        rcases xrest with ⟨x, wpad⟩
        rw [hsp] at hres
        rcases hres with ⟨hs2_F, hs2_XR, hs2_U, hs2_UL, hs2_z⟩
        have hlen_sum : x.length + wpad.length = u.length := by
          have hsound := findPolySplit_sound [] u x wpad hsp
          simpa using congrArg List.length hsound.1
        let s3 := sbUpd s2 rFound []
        have e_clUL := sb_clear rULen s3
        let s4 := sbUpd s3 rULen []
        have e_rev := sb_revInto (k := 30) (src := rXRev) (dst := rX) (by decide) s4
        let s5 := sbUpd (sbUpd s4 rXRev []) rX ((s4 rXRev).reverse ++ s4 rX)
        have hs5_U : s5 rU = wpad := by
          dsimp [s5, s4, s3]
          rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
            sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hs2_U]
        have hs5_X : s5 rX = x := by
          dsimp [s5]; rw [sbUpd_self]
          dsimp [s4, s3]
          rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hs2_XR,
            sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
            hs2_z _ (by decide) (by decide) (by decide) (by decide)]
          simp
        have hs5_z : ∀ r : Fin 30, r ≠ rU → r ≠ rX → s5 r = [] := fun r hrU hrX => by
          dsimp [s5]
          rw [sbUpd_val_ne _ _ (fun h => hrX (Fin.ext h))]
          by_cases h13 : r = rXRev
          · rw [h13, sbUpd_self]
          · rw [sbUpd_val_ne _ _ (fun h => h13 (Fin.ext h))]
            dsimp [s4]
            by_cases h15 : r = rULen
            · rw [h15, sbUpd_self]
            · rw [sbUpd_val_ne _ _ (fun h => h15 (Fin.ext h))]
              dsimp [s3]
              by_cases h26 : r = rFound
              · rw [h26, sbUpd_self]
              · rw [sbUpd_val_ne _ _ (fun h => h26 (Fin.ext h))]
                exact hs2_z r h26 h13 hrU h15
        obtain ⟨s6, e_unp, h6s, _⟩ := sb_unpackPairTotal (k := 30) (pkt := rU) (rU := rW) (rV := rPad)
          (rScr := rScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s5
          (hs5_z _ (by decide) (by decide)) (hs5_z _ (by decide) (by decide)) (hs5_z _ (by decide) (by decide))
        rw [hs5_U] at e_unp h6s
        cases hu_w : unpackPairProof wpad with
        | none =>
            rw [hu_w] at e_unp
            simp only [fn, hsp, hu_w, Bool.false_eq_true, ↓reduceIte]
            have hcost : 7 * (st0 rU).length + 7 + ((u.length + 1) * (C_step * M ^ D_step) +
                (1 + (2 * (s3 rULen).length + 2 + (3 * (s4 rXRev).length + 2 +
                (20 * wpad.length + 30 + 1))))) ≤ C_tot * M ^ D_tot := by
              have h3_UL : (s3 rULen).length = u.length := by
                dsimp [s3]; rw [sbUpd_val_ne _ _ (by decide), hs2_UL]; simp
              have h4_XR : (s4 rXRev).length = x.length := by
                dsimp [s4, s3]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hs2_XR]; simp
              rw [h3_UL, h4_XR]
              have h0 : (st0 rU).length = u.length := rfl
              rw [h0]
              have hlin : 7 * u.length + 7 + (1 + (2 * u.length + 2 + (3 * x.length + 2 +
                  (20 * wpad.length + 30 + 1)))) ≤ 200 * M ^ D_tot := by
                have hx : x.length ≤ u.length := by omega
                have hw' : wpad.length ≤ u.length := by omega
                have huM : u.length ≤ M := by dsimp [M]; omega
                nlinarith only [hx, hw', huM, hM_lin, hM_one]
              have hsum : C_step * M ^ D_tot + 200 * M ^ D_tot ≤ C_tot * M ^ D_tot := by
                have hcle : C_step + 200 ≤ C_tot := by dsimp [C_tot]; omega
                calc C_step * M ^ D_tot + 200 * M ^ D_tot = (C_step + 200) * M ^ D_tot := by ring
                  _ ≤ C_tot * M ^ D_tot := Nat.mul_le_mul_right _ hcle
              omega
            exact ⟨s6, sb_weaken (sb_seq1 e_pushU (sb_seq1 e_loop (sb_ifPop_true hs2_F
              (sb_seq1 e_clUL (sb_seq1 e_rev (sb_seq2_1 e_unp (sb_ret 0 _))))))) hcost⟩
        | some wp =>
            rcases wp with ⟨w, pad⟩
            have hwp_le : w.length + pad.length ≤ wpad.length := unpackPairProof_len_le' hu_w
            rw [hu_w] at e_unp
            have hs6_X : s6 rX = x := by
              rw [h6s w pad hu_w, sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                sbUpd_val_ne _ _ (by decide), hs5_X]
            have hs6_W : s6 rW = w := by rw [h6s w pad hu_w, sbUpd_val_ne _ _ (by decide), sbUpd_self]
            have hs6_0 : ∀ r : Fin 30, r ≠ rX → r ≠ rW → r ≠ rPad → s6 r = [] := fun r hrX hrW hrP => by
              rw [h6s w pad hu_w, sbUpd_val_ne _ _ (fun h => hrP (Fin.ext h)),
                sbUpd_val_ne _ _ (fun h => hrW (Fin.ext h))]
              by_cases h12 : r = rU
              · rw [h12, sbUpd_self]
              · rw [sbUpd_val_ne _ _ (fun h => h12 (Fin.ext h))]
                exact hs5_z r h12 hrX
            have e_len := hLenW s6
              (hs6_0 _ (by decide) (by decide) (by decide)) (hs6_0 _ (by decide) (by decide) (by decide))
              (hs6_0 _ (by decide) (by decide) (by decide)) (hs6_0 _ (by decide) (by decide) (by decide))
              (hs6_0 _ (by decide) (by decide) (by decide)) (hs6_0 _ (by decide) (by decide) (by decide))
            rw [hs6_X, hs6_W] at e_len
            have h3_UL : (s3 rULen).length = u.length := by
              dsimp [s3]; rw [sbUpd_val_ne _ _ (by decide), hs2_UL]; simp
            have h4_XR : (s4 rXRev).length = x.length := by
              dsimp [s4, s3]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide), hs2_XR]; simp
            have h0 : (st0 rU).length = u.length := rfl
            have hxw_M : x.length + w.length + 2 ≤ M := by dsimp [M]; omega
            have hcl_bd : CL * (x.length + w.length + 2) ^ DL ≤ CL * M ^ D_tot :=
              Nat.mul_le_mul_left CL (le_trans (Nat.pow_le_pow_left hxw_M DL)
                (Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_max_right _ _))))
            have hcb_bd : CB * (x.length + w.length + 2) ^ DB ≤ CB * M ^ D_tot :=
              Nat.mul_le_mul_left CB (le_trans (Nat.pow_le_pow_left hxw_M DB)
                (Nat.pow_le_pow_right hM1 (le_trans (le_max_right _ _) (le_max_right _ _))))
            by_cases hwl : w.length ≤ cw * (x.length + 1) ^ kw
            · rw [decide_eq_true hwl] at e_len
              have e_bm := hBM s6
                (fun r hr => hs6_0 r (by dsimp [rX]; omega) (by dsimp [rW]; omega) (by dsimp [rPad]; omega))
                (hs6_0 _ (by decide) (by decide) (by decide))
                (hs6_0 _ (by decide) (by decide) (by decide))
              rw [hs6_X, hs6_W] at e_bm
              have hcost : 7 * (st0 rU).length + 7 + ((u.length + 1) * (C_step * M ^ D_step) +
                  (1 + (2 * (s3 rULen).length + 2 + (3 * (s4 rXRev).length + 2 +
                  (20 * wpad.length + 30 + (CL * (x.length + w.length + 2) ^ DL +
                  (CB * (x.length + w.length + 2) ^ DB + 1))))))) ≤ C_tot * M ^ D_tot := by
                rw [h3_UL, h4_XR, h0]
                have hlin : 7 * u.length + 7 + (1 + (2 * u.length + 2 + (3 * x.length + 2 +
                    (20 * wpad.length + 30 + 1)))) ≤ 200 * M ^ D_tot := by
                  have hx : x.length ≤ u.length := by omega
                  have hw' : wpad.length ≤ u.length := by omega
                  have huM : u.length ≤ M := by dsimp [M]; omega
                  nlinarith only [hx, hw', huM, hM_lin, hM_one]
                have hsum : (C_step + CL + CB + 200) * M ^ D_tot ≤ C_tot * M ^ D_tot := by
                  exact Nat.mul_le_mul_right _ (by dsimp [C_tot]; omega)
                nlinarith only [hM_loop, hcl_bd, hcb_bd, hlin, hsum]
              dsimp only [tailDec]
              by_cases hbm : BinaryMachine.evaluate p (pairPacket x w)
                  (bmClock ct kt (pairPacket x w)) = some true
              · rw [decide_eq_true hbm] at e_bm
                simp only [fn, hsp, hu_w, decide_eq_true hwl, Bool.true_and, decide_eq_true hbm, ↓reduceIte]
                exact ⟨s6, sb_weaken (sb_seq1 e_pushU (sb_seq1 e_loop (sb_ifPop_true hs2_F
                  (sb_seq1 e_clUL (sb_seq1 e_rev (sb_seq2_0 e_unp (sb_seq2_0 e_len
                    (sb_seq2_0 e_bm (sb_ret 1 _))))))))) hcost⟩
              · rw [decide_eq_false hbm] at e_bm
                simp only [fn, hsp, hu_w, decide_eq_true hwl, Bool.true_and, decide_eq_false hbm,
                  Bool.false_eq_true, ↓reduceIte]
                exact ⟨s6, sb_weaken (sb_seq1 e_pushU (sb_seq1 e_loop (sb_ifPop_true hs2_F
                  (sb_seq1 e_clUL (sb_seq1 e_rev (sb_seq2_0 e_unp (sb_seq2_0 e_len
                    (sb_seq2_1 e_bm (sb_ret 0 _))))))))) hcost⟩
            · rw [decide_eq_false hwl] at e_len
              simp only [fn, hsp, hu_w, decide_eq_false hwl, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
              have hcost : 7 * (st0 rU).length + 7 + ((u.length + 1) * (C_step * M ^ D_step) +
                  (1 + (2 * (s3 rULen).length + 2 + (3 * (s4 rXRev).length + 2 +
                  (20 * wpad.length + 30 + (CL * (x.length + w.length + 2) ^ DL + 1)))))) ≤
                  C_tot * M ^ D_tot := by
                rw [h3_UL, h4_XR, h0]
                have hlin : 7 * u.length + 7 + (1 + (2 * u.length + 2 + (3 * x.length + 2 +
                    (20 * wpad.length + 30 + 1)))) ≤ 200 * M ^ D_tot := by
                  have hx : x.length ≤ u.length := by omega
                  have hw' : wpad.length ≤ u.length := by omega
                  have huM : u.length ≤ M := by dsimp [M]; omega
                  nlinarith only [hx, hw', huM, hM_lin, hM_one]
                have hsum : (C_step + CL + 200) * M ^ D_tot ≤ C_tot * M ^ D_tot := by
                  exact Nat.mul_le_mul_right _ (by dsimp [C_tot]; omega)
                nlinarith only [hM_loop, hcl_bd, hlin, hsum]
              exact ⟨s6, sb_weaken (sb_seq1 e_pushU (sb_seq1 e_loop (sb_ifPop_true hs2_F
                (sb_seq1 e_clUL (sb_seq1 e_rev (sb_seq2_0 e_unp (sb_seq2_1 e_len (sb_ret 0 _))))))))
                hcost⟩)
  let ct' := ct_o * (cwPad + 2) ^ kt_o
  let kt' := kwPad * kt_o
  refine ⟨p_out, cwPad, kwPad, ct', kt', fun x => ?_⟩
  have hclock_le : ∀ w_np : Word, w_np.length = cwPad * (x.length + 1) ^ kwPad →
      bmClock ct_o kt_o (x ++ w_np) ≤ ct' * (x.length + 1) ^ kt' := by
    intro w_np hwl
    have hx_le : x.length + w_np.length + 2 ≤ (cwPad + 2) * (x.length + 1) ^ kwPad := by
      have hx1 : x.length + 1 ≤ (x.length + 1) ^ kwPad :=
        Nat.le_self_pow (by dsimp [kwPad]; omega) (x.length + 1)
      have hone : 1 ≤ (x.length + 1) ^ kwPad := Nat.one_le_pow _ _ (by omega)
      nlinarith only [hwl, hx1, hone]
    have hp := Nat.mul_le_mul_left ct_o (Nat.pow_le_pow_left hx_le kt_o)
    rw [Nat.mul_pow, ← Nat.pow_mul] at hp
    simpa [bmClock, List.length_append, ct', kt', Nat.mul_assoc] using hp
  constructor
  · intro hAx
    obtain ⟨w, hw_le, hw_acc⟩ := hONP x.length
    have hMx := (hw_acc x rfl).1 hAx
    have h2w : 2 * w.length + 1 ≤ cwPad * (x.length + 1) ^ kwPad := by
      have h1 : (x.length + 1) ^ kw ≤ (x.length + 1) ^ kwPad :=
        Nat.pow_le_pow_right (by omega) (le_max_left _ _)
      have h2 := Nat.mul_le_mul_left cw h1
      have hone : 1 ≤ (x.length + 1) ^ kwPad := Nat.one_le_pow _ _ (by omega)
      dsimp [cwPad]; nlinarith only [hw_le, h2, hone]
    let pad := List.replicate (cwPad * (x.length + 1) ^ kwPad - (2 * w.length + 1)) false
    let w_np := pairPacket w pad
    have hwnp_len : w_np.length = cwPad * (x.length + 1) ^ kwPad := by
      dsimp [w_np]; rw [pairPacket_length, List.length_replicate]; omega
    have hfn : fn (x ++ w_np) = true := by
      have hsp := findPolySplit_complete (cwPad := cwPad) (kwPad := kwPad)
        (x := x) (rest := w_np) [] (x ++ w_np) (by simp) (by simp)
      have hlen_u : (x ++ w_np).length = x.length + cwPad * (x.length + 1) ^ kwPad := by
        simp [hwnp_len]
      rw [← hlen_u] at hsp
      simp only [fn, hsp, w_np, unpackPairProof_pairProof, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hw_le, hMx⟩
    refine ⟨w_np, hwnp_len, ?_⟩
    have hp := hp_out (x ++ w_np)
    rw [hfn] at hp
    exact evaluate_mono' (hclock_le w_np hwnp_len) hp
  · rintro ⟨w_np, hwnp_len, hev⟩
    have hp := hp_out (x ++ w_np)
    have hfn : fn (x ++ w_np) = true := by
      cases hfv : fn (x ++ w_np) with
      | true => rfl
      | false =>
          rw [hfv] at hp
          have hmf := evaluate_mono' (hclock_le w_np hwnp_len) hp
          rw [hmf] at hev
          cases hev
    have hsp := findPolySplit_complete (cwPad := cwPad) (kwPad := kwPad)
      (x := x) (rest := w_np) [] (x ++ w_np) (by simp) (by simp)
    have hlen_u : (x ++ w_np).length = x.length + cwPad * (x.length + 1) ^ kwPad := by
      simp [hwnp_len]
    rw [← hlen_u] at hsp
    simp only [fn, hsp] at hfn
    cases huw : unpackPairProof w_np with
    | none => simp [huw] at hfn
    | some wp =>
        rcases wp with ⟨w, pad⟩
        simp only [huw, Bool.and_eq_true, decide_eq_true_eq] at hfn
        rcases hfn with ⟨hw_le, hMx⟩
        cases hAx : A x with
        | true => rfl
        | false =>
            obtain ⟨_, _, hw_rej⟩ := hONP x.length
            have hf := (hw_rej x rfl).2 hAx w hw_le
            rw [hf] at hMx
            cases hMx

/-- `OUGTD[FP^{ONP}, coONP, P] ⊆ OGTD[ONP]` (`TR26-352` Lemma 3.1). -/
theorem inBM_OUGTD_ONP_coONP_implies_inBM_OGTD_ONP {L : Word → Bool}
    (h : InBM_OUGTD_ONP_coONP L) : InBM_OGTD_ONP L := by
  rcases h with ⟨A, A_no, G, T, D, hdisj, hA, _, hD, hspec⟩
  refine ⟨A, A_no, G, D, hdisj, hA, hD, fun n O hO x hx => ?_⟩
  have hT_true := (hspec n).2.1 O hO
  exact (hspec n).2.2 (G.evalWord O (List.replicate n true))
    (ClockedOracleTransducer.evalWord_length G O _) hT_true x hx

/-- `OGTD[ONP] ⊆ OGTD[NP]` (`TR26-352` Lemma 3.1). -/
theorem inBM_OGTD_ONP_implies_inBM_OGTD_NP {L : Word → Bool}
    (h : InBM_OGTD_ONP L) : InBM_OGTD_NP L := by
  rcases h with ⟨A, A_no, G, D, hdisj, ⟨hAno, hA_onp⟩, hD, hspec⟩
  exact ⟨A, A_no, G, D, hdisj, ⟨hAno, inBM_ONP_implies_inNP hA_onp⟩, hD, hspec⟩

end CanonicalOGTDAndOptP

end PNP.UniformOUHCanonicalCollapse
