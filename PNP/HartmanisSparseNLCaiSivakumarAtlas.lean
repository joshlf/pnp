/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CaiSivakumarNLCollapseTheorem
import PNP.BFVPNC1Completeness

/-!
# Cai–Sivakumar Resolution of Hartmanis's Conjecture for `NL` (`TCS` 2000) & Sparse/Tally Atlas

Formalizes Cai and Sivakumar's resolution of Hartmanis's 1978 sparse-hard-set conjecture for `NL`
(*TCS* 240(2):257–269, 2000; cf. *JCSS* 58(2):280–296, 1999 for `P`):

1. **Theorem B (`Section 2`, `NL ≤^L_m Sparse ⇒ NL = L`):** Virtual `nlStep` oracle, padded-packet
   wrapper, `nlTupleEvalLang ∈ InNL` (`nlTupleEvalLang_in_InNL`), deterministic logspace transcript
   verifier `stmtNLCheck`, `cai_sivakumar_nl_sparse_collapse_to_l`, and `cai_sivakumar_nl_iff_l`.
2. **Hartmanis `NL`/Tally Sharpness & Live Atlas (`Section 3`):** Contrapositive `NL` resolution
   (`hartmanis_nl_conjecture_resolution`), tally–`NL=L` biconditional (`nl_tally_hard_iff_nl_eq_l`),
   `IsTally → InPPoly` (`isTally_in_InPPoly`), diagonal sharpness (`diagonalHardLang_not_inPPoly`),
   and live complexity bridges (`cai_sivakumar_hartmanis_synthesis_atlas`).

*Follow-up scope:* Theorem A (`P ≤^L_m Sparse ⇒ CVP ∈ L`) is separated into a distinct follow-up
building on `CaiSivakumarNLDeterminismCore`'s `cvpTranscriptVec`/`isValidCVPTranscript` and
`sparse_tupleEval_collapse_to_inL` here.
-/

set_option autoImplicit false

namespace PNP.CaiSivakumarSparse

open Polynomial
open PNP.BinaryMachine (Word)
open PNP.VLVNLSecondOrder
open PNP.ConstructiveKarpLipton (InPPoly HasCircuitOfBitSize ComputesSlice wordsOfLen evalPure
  emptyOracle inP_implies_inPPoly diagonalHardLang diagonalHardLang_not_inPPoly)
open PNP.SecondOrderBoundedArith (InBM_P InNC1 bmPolyTimeFn_singleton_iff_inBM_P)
open PNP.AlogtimeAndBFVP (cvpWord cvp_in_BM_P bfvpWord bfvp_is_nc1_complete ProjReduces
  inBM_P_reduces_to_cvp inPPoly_reduces_to_cvp)
open scoped BigOperators

/-! ## Section 2: Virtual `nlStep` Oracle, Padded Packet Wrapper, & Theorem B (`NL ≤^L_m Sparse ⇒ NL = L`) -/

/-- `countLeadingWant false x off x.length = countLeadingZeros (x.drop off)`. -/
theorem countLeadingWant_false_eq (x : Word) :
    ∀ off ≤ x.length, countLeadingWant false x off x.length = countLeadingZeros (x.drop off) :=
  countLeadingWant_eq_aux false x countLeadingZeros (by simp [countLeadingZeros]) fun b tl => by
    cases b <;> simp [countLeadingZeros]

/-- Leading zeros of a word never exceed its length. -/
theorem countLeadingZeros_le_len : ∀ w : Word, countLeadingZeros w ≤ w.length
  | [] => Nat.le_refl 0
  | true :: _ => Nat.zero_le _
  | false :: tl => Nat.succ_le_succ (countLeadingZeros_le_len tl)
private def lsStraight1 : LSStmt → Bool
  | .skip | .setConst _ _ | .setLen _ | .copy _ _ | .inc _ | .dec _ | .add _ _ _ | .mul _ _ _ => true
  | _ => false
@[simp] private theorem lsStraight1_skip : lsStraight1 .skip = true := rfl
@[simp] private theorem lsStraight1_setConst (d v : Nat) : lsStraight1 (.setConst d v) = true := rfl
@[simp] private theorem lsStraight1_setLen (d : Nat) : lsStraight1 (.setLen d) = true := rfl
@[simp] private theorem lsStraight1_copy (d s : Nat) : lsStraight1 (.copy d s) = true := rfl
@[simp] private theorem lsStraight1_inc (d : Nat) : lsStraight1 (.inc d) = true := rfl
@[simp] private theorem lsStraight1_dec (d : Nat) : lsStraight1 (.dec d) = true := rfl
@[simp] private theorem lsStraight1_add (d a b : Nat) : lsStraight1 (.add d a b) = true := rfl
@[simp] private theorem lsStraight1_mul (d a b : Nat) : lsStraight1 (.mul d a b) = true := rfl
private def lsRun1 (r B : Nat) (x : Word) (rg : Nat → Nat) : LSStmt → Nat → Nat
  | .setConst dst v => updateReg r B rg dst v
  | .setLen dst => updateReg r B rg dst x.length
  | .copy dst src => updateReg r B rg dst (rg src)
  | .inc dst => updateReg r B rg dst (rg dst + 1)
  | .dec dst => updateReg r B rg dst (rg dst - 1)
  | .add dst a b => updateReg r B rg dst (rg a + rg b)
  | .mul dst a b => updateReg r B rg dst (rg a * rg b)
  | _ => rg
private def lsRunList (r B : Nat) (x : Word) : (Nat → Nat) → List LSStmt → Nat → Nat
  | rg, [] => rg
  | rg, s :: rest => lsRunList r B x (lsRun1 r B x rg s) rest
private theorem lsRun1_step {r B : Nat} {x : Word} {rg : Nat → Nat} {s : LSStmt} (hs : lsStraight1 s = true) :
    LSBigStep r B x s rg (lsRun1 r B x rg s) := by
  cases s with
  | skip => exact .skip rg | setConst d v => exact .setConst d v rg | setLen d => exact .setLen d rg
  | copy d s => exact .copy d s rg | inc d => exact .inc d rg | dec d => exact .dec d rg
  | add d a b => exact .add d a b rg | mul d a b => exact .mul d a b rg | _ => cases hs
private theorem lsRunList_step {r B : Nat} {x : Word} :
    ∀ ss : List LSStmt, (∀ s ∈ ss, lsStraight1 s = true) → ∀ rg,
      LSBigStep r B x (stmtSeqList ss) rg (lsRunList r B x rg ss)
  | [], _, rg => .skip rg
  | [s], hs, rg => lsRun1_step (hs s (List.mem_singleton_self _))
  | s :: t :: rest, hs, rg =>
      .seq (lsRun1_step (hs s (by simp))) (lsRunList_step (t :: rest) (fun u hu => hs u (by simp [hu])) _)

local macro "lsrun_tac" : tactic =>
  `(tactic| (dsimp [lsRunList, lsRun1]; simp (disch := omega) only [updateReg_ne, updateReg_same]))
private def stmtNLConfigCount (M : NLMachine) (rLen rBM rV base : Nat) : LSStmt :=
  stmtSeqList
    [ .setConst (base + 2) 2, .add base rLen (base + 2), .setConst (base + 1) M.spaceExp,
      stmtPowReg (base + 3) base (base + 1) rBM, .setConst (base + 1) M.numRegs,
      stmtPowReg (base + 3) rBM (base + 1) rV, .setConst (base + 1) M.prog.length, .mul rV (base + 1) rV ]
private theorem stmtNLConfigCount_valid_above (M : NLMachine) {rLen rBM rV base r minB : Nat}
    (hL : rLen < base) (hB : rBM < base) (hV : rV < base) (_hBV : rBM ≠ rV)
    (hmB : minB ≤ rBM) (hmV : minB ≤ rV) (hmBase : minB ≤ base) (hr : base + 4 ≤ r) :
    (stmtNLConfigCount M rLen rBM rV base).valid r minB = true := by
  have hp1 := stmtPowReg_valid_above (base := base + 3) (rBase := base) (rExp := base + 1) (rOut := rBM)
    (r := r) (minB := minB) (by omega) (by omega) (by omega) hmB (by omega) (by omega)
  have hp2 := stmtPowReg_valid_above (base := base + 3) (rBase := rBM) (rExp := base + 1) (rOut := rV)
    (r := r) (minB := minB) (by omega) (by omega) (by omega) hmV (by omega) (by omega)
  dsimp only [stmtNLConfigCount]; refine stmtSeqList_valid _ fun s hs => by
    rcases (by simpa using hs : s = _ ∨ s = _ ∨ s = _ ∨ s = _ ∨ s = _ ∨ s = _ ∨ s = _ ∨ s = _) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact hp1 | exact hp2 | (simp [LSStmt.valid]; omega)
private theorem stmtNLConfigCount_spec (M : NLMachine) (hM : M.WellFormed) {rLen rBM rV base r B : Nat}
    {x : Word} {rg : Nat → Nat} (hL : rLen < base) (hB : rBM < base) (hV : rV < base) (hBV : rBM ≠ rV)
    (hr : base + 4 ≤ r) (hvr : ValidRegs B r rg) (hB2 : 2 ≤ B) (hSp : M.spaceExp < B) (hNr : M.numRegs < B)
    (hPL : M.prog.length < B) (hBM_B : lsRegBound M.spaceExp (rg rLen) < B) (hCC_B : M.configCount (rg rLen) < B) :
    ∃ rg', LSBigStep r B x (stmtNLConfigCount M rLen rBM rV base) rg rg' ∧ ValidRegs B r rg' ∧
      rg' rBM = lsRegBound M.spaceExp (rg rLen) ∧ rg' rV = M.configCount (rg rLen) ∧
      ∀ j < base, j ≠ rBM → j ≠ rV → rg' j = rg j := by
  have hB0 : 0 < B := (by omega); have hBM_pos := lsRegBound_pos M.spaceExp (rg rLen)
  have h2n : rg rLen + 2 < B := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ rg rLen + 2) hM.2.1
    simp only [Nat.pow_one] at this; exact lt_of_le_of_lt this hBM_B
  let ssA : List LSStmt := [.setConst (base + 2) 2, .add base rLen (base + 2), .setConst (base + 1) M.spaceExp]
  let s1 := lsRunList r B x rg ssA; have hs1A := lsRunList_step ssA (r := r) (B := B) (x := x) (by simp [ssA]) rg
  have hs1_v : s1 base = rg rLen + 2 ∧ s1 (base + 1) = M.spaceExp := by
    have := (hvr rLen).1 (by omega); dsimp [s1, ssA]; lsrun_tac
    exact ⟨by rw [Nat.mod_eq_of_lt (by omega : 2 < B), Nat.mod_eq_of_lt h2n], Nat.mod_eq_of_lt hSp⟩
  obtain ⟨s2, hP1, hs2_bm, hs2_p⟩ := stmtPowReg_spec (base := base + 3) (rBase := base) (rExp := base + 1)
    (rOut := rBM) (r := r) (B := B) (x := x) (rg := s1) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (hs1A.validRegs hB0 hvr) hB2 fun e he => by
      rw [hs1_v.2] at he; rw [hs1_v.1]
      exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) he) (by simpa [lsRegBound] using hBM_B)
  let s3 := updateReg r B s2 (base + 1) M.numRegs
  have hs3_v : s3 (base + 1) = M.numRegs ∧ s3 rBM = lsRegBound M.spaceExp (rg rLen) :=
    ⟨by dsimp [s3]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hNr],
     by dsimp [s3]; rw [updateReg_ne (by omega), hs2_bm, hs1_v.1, hs1_v.2]; rfl⟩
  obtain ⟨s4, hP2, hs4_v, hs4_p⟩ := stmtPowReg_spec (base := base + 3) (rBase := rBM) (rExp := base + 1)
    (rOut := rV) (r := r) (B := B) (x := x) (rg := s3) (by omega) (by omega) (by omega) hBV (by omega) (by omega)
    (validRegs_updateReg hB0 (hP1.validRegs hB0 (hs1A.validRegs hB0 hvr)) _ _) hB2 fun e he => by
      rw [hs3_v.1] at he; rw [hs3_v.2]
      exact lt_of_le_of_lt ((Nat.pow_le_pow_right hBM_pos he).trans (Nat.le_mul_of_pos_left _ hM.1)) hCC_B
  let ssB : List LSStmt := [.setConst (base + 1) M.prog.length, .mul rV (base + 1) rV]; let s5 := lsRunList r B x s4 ssB
  have hAll : LSBigStep r B x (stmtNLConfigCount M rLen rBM rV base) rg s5 :=
    lsBigStep_seqList_append' ssA _ (by simp [ssA]) (by simp) hs1A
      (.seq hP1 (.seq (.setConst _ _ s2) (.seq hP2 (lsRunList_step ssB (by simp [ssB]) s4))))
  refine ⟨s5, hAll, hAll.validRegs hB0 hvr,
    by dsimp [s5, ssB]; lsrun_tac; rw [hs4_p rBM (by omega) hBV, hs3_v.2],
    by dsimp [s5, ssB]; lsrun_tac; rw [Nat.mod_eq_of_lt hPL, hs4_v, hs3_v.2, hs3_v.1]
       exact Nat.mod_eq_of_lt (by simpa [NLMachine.configCount, lsConfigCount] using hCC_B),
    fun j hj hb hv => by dsimp [s5, ssB]; lsrun_tac; rw [hs4_p j (by omega) hv]; dsimp [s3]
                         rw [updateReg_ne (by omega), hs2_p j (by omega) hb]; dsimp [s1, ssA]; lsrun_tac⟩
private theorem padTuplePacket_lookup (padExp : Nat) (pkt : Word) (idx : Nat) :
    let M := lsRegBound padExp pkt.length; let k := countLeadingOnes pkt
    let P := if 2 ^ (k + 2) ≤ M then 2 ^ (k + 2) else 0; let Z := 1 + (M - P)
    OracleCircuit.lookup (padTuplePacket padExp pkt) idx =
      if idx < P then true else if idx < P + Z then false else OracleCircuit.lookup pkt (idx - (P + Z)) := by
  intro M k P Z; have hrew : padTuplePacket padExp pkt = List.replicate P true ++ (List.replicate Z false ++ pkt) := by
    dsimp [padTuplePacket, M, k, P, Z]; rw [List.replicate_add, List.replicate_one]; simp [List.append_assoc]
  rw [hrew]; by_cases hP : idx < P
  · simp [OracleCircuit.lookup, List.getElem?_append_left, hP]
  · have hl1 : OracleCircuit.lookup (List.replicate P true ++ (List.replicate Z false ++ pkt)) idx =
        OracleCircuit.lookup (List.replicate Z false ++ pkt) (idx - P) := by
      dsimp [OracleCircuit.lookup]; rw [List.getElem?_append_right (by simp; omega), List.length_replicate]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hP), hl1]; by_cases hPZ : idx < P + Z
    · simp [OracleCircuit.lookup, List.getElem?_append_left, show idx - P < Z by omega, hPZ]
    · simp [OracleCircuit.lookup, List.getElem?_append_right, show Z ≤ idx - P by omega, hPZ,
        show idx - P - Z = idx - (P + Z) by omega]
private def stmtPadVBit (rP rPZ sBase idxReg outReg : Nat) : LSStmt :=
  .ifLt idxReg rP (.setConst outReg 1) (.ifLt idxReg rPZ (.setConst outReg 0)
    (.seq (.copy (sBase + 1) idxReg)
      (.seq (stmtForLt sBase rPZ (.dec (sBase + 1))) (.ifInput (sBase + 1) (.setConst outReg 1) (.setConst outReg 0)))))

/-- `LSStmt` wrapping `Mf` operating on `padTuplePacket padExp pkt` directly on `pkt`. -/
def stmtPadPacketEval (Mf : LSMachine) (padExp : Nat) : LSStmt :=
  stmtSeqList
    [ .setLen 1, .setConst 11 0, .setConst 12 1, .setConst 13 padExp, .copy 14 1, .inc 14, .inc 14,
      stmtPowReg 15 14 13 2, stmtCountLeading true 15 11 1 3, .copy 4 3, .inc 4, .inc 4,
      stmtPow2LeCap 15 4 2 5, .copy 6 2, stmtForLt 11 5 (.dec 6), .setConst 11 0, .inc 6,
      .add 7 5 6, .add 8 7 1, stmtInlineLS Mf 15 8 (stmtPadVBit 5 7) (some 0) 9 ]
private def padPacketExp (Mf : LSMachine) (padExp : Nat) : Nat :=
  let E_pad := max padExp 1 + 3; let E_m := max (2 * E_pad * Mf.spaceExp) (E_pad * Mf.spaceExp * Mf.numRegs)
  max 2 (E_m + Nat.log2 (Mf.prog.length + 1) + Nat.log2 (lsProgMaxConst Mf.prog + 1) + Nat.log2 (padExp + 1) + 6)
private theorem stmtPadPacketEval_valid (Mf : LSMachine) (hMf : Mf.WellFormed) (padExp : Nat) :
    (stmtPadPacketEval Mf padExp).valid (15 + max 5 (7 + Mf.numRegs + 2)) 0 = true := by
  let rTot := 15 + max 5 (7 + Mf.numRegs + 2); have hpr : 15 + 5 ≤ rTot := by dsimp [rTot]; omega
  have hp := stmtPowReg_valid_above (r := rTot) (base := 15) (rBase := 14) (rExp := 13) (rOut := 2) (minB := 0)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hc := stmtCountLeading_valid_above (wantBit := true) (r := rTot) (base := 15) (rOff := 11) (rLim := 1)
    (rOut := 3) (minB := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hp2 := stmtPow2LeCap_valid_above (r := rTot) (base := 15) (rExp := 4) (rCap := 2) (rOut := 5) (minB := 0)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hf := stmtForLt_valid (r := rTot) (base := 0) (rI := 11) (rBound := 5) (body := .dec 6)
    (by omega) (by omega) (by omega) (by simp only [LSStmt.valid, Bool.and_eq_true, decide_eq_true_eq]; omega)
  have hIn := stmtInlineLS_valid hMf (r := rTot) (base := 15) (rVLen := 8) (rOut := 9) (vBitStmt := stmtPadVBit 5 7)
    (initReg0? := some 0) (by omega) (by omega) (fun _ h => by cases h; omega)
    (fun _ _ => by simp only [stmtPadVBit, stmtForLt, LSStmt.valid, Bool.and_eq_true, decide_eq_true_eq]; omega)
    (by dsimp [rTot]; omega)
  dsimp only [stmtPadPacketEval]; refine stmtSeqList_valid _ fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl
    rotate_left 7; exact hp; exact hc; rotate_left 3; exact hp2; rotate_left 1; exact hf; rotate_left 4; exact hIn
    all_goals (simp only [LSStmt.valid, Bool.and_eq_true, decide_eq_true_eq]; omega)
private theorem padPacket_exp_bounds (Mf : LSMachine) (padExp : Nat) :
    let K := padPacketExp Mf padExp; let E_pad := max padExp 1 + 3
    (∀ n, lsRegBound padExp n + 1 + n + 2 ≤ (n + 2) ^ E_pad) ∧
    (∀ n, inlineLSBound Mf (lsRegBound padExp n + 1 + n) ≤ lsRegBound K n) ∧
    (∀ n, lsRegBound Mf.spaceExp (lsRegBound padExp n + 1 + n) ≤ lsRegBound K n) := by
  intro K E_pad; have hLenBnd : ∀ n, lsRegBound padExp n + 1 + n + 2 ≤ (n + 2) ^ E_pad := fun n => by
    have h1 := Nat.pow_le_pow_right (by omega : 1 ≤ n + 2) (le_max_left padExp 1)
    have h2 : n + 2 ≤ (n + 2) ^ max padExp 1 := by
      simpa [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ n + 2) (le_max_right padExp 1)
    have h3 : (n + 2) ^ max padExp 1 * 4 ≤ (n + 2) ^ E_pad := (Nat.mul_le_mul_left _
      ((by decide : 4 ≤ 2 ^ 3).trans (Nat.pow_le_pow_left (by omega) 3))).trans_eq (Nat.pow_add _ _ _).symm
    change (n + 2) ^ padExp + 1 + n + 2 ≤ (n + 2) ^ E_pad; omega
  have hBM_le : ∀ n, lsRegBound Mf.spaceExp (lsRegBound padExp n + 1 + n) ≤ (n + 2) ^ (E_pad * Mf.spaceExp) :=
    fun n => le_trans (Nat.pow_le_pow_left (hLenBnd n) _) (Nat.pow_mul _ _ _).symm.le
  have hK : max (2 * E_pad * Mf.spaceExp) (E_pad * Mf.spaceExp * Mf.numRegs) + Nat.log2 (Mf.prog.length + 1) +
      Nat.log2 (lsProgMaxConst Mf.prog + 1) + Nat.log2 (padExp + 1) + 6 ≤ K := le_max_right _ _
  refine ⟨hLenBnd, fun n => ?_, fun n => le_trans (hBM_le n) (lsRegBound_mono (by
    have := le_max_left (2 * E_pad * Mf.spaceExp) (E_pad * Mf.spaceExp * Mf.numRegs); nlinarith only [this, hK]) n)⟩
  let vLen := lsRegBound padExp n + 1 + n; have hBM := hBM_le n
  have hBM2 : lsRegBound Mf.spaceExp vLen * lsRegBound Mf.spaceExp vLen + 1 ≤ lsRegBound K n := by
    have hsq : lsRegBound Mf.spaceExp vLen ^ 2 ≤ (n + 2) ^ (2 * E_pad * Mf.spaceExp) :=
      (Nat.pow_le_pow_left hBM 2).trans_eq (by rw [← Nat.pow_mul]; ring_nf)
    have hpos : 1 ≤ (n + 2) ^ (2 * E_pad * Mf.spaceExp) := Nat.pow_pos (by omega)
    have hL2 : Nat.log2 2 = 1 := by decide
    have hMx := le_max_left (2 * E_pad * Mf.spaceExp) (E_pad * Mf.spaceExp * Mf.numRegs)
    exact le_trans (by rw [← sq]; omega : lsRegBound Mf.spaceExp vLen * lsRegBound Mf.spaceExp vLen + 1 ≤
        2 * (n + 2) ^ (2 * E_pad * Mf.spaceExp))
      (le_trans (poly_lt_regBound 2 (2 * E_pad * Mf.spaceExp) n).le (lsRegBound_mono (by omega) n))
  have hCC : Mf.configCount vLen + 1 ≤ lsRegBound K n := by
    have hpow : (lsRegBound Mf.spaceExp vLen) ^ Mf.numRegs ≤ (n + 2) ^ (E_pad * Mf.spaceExp * Mf.numRegs) :=
      (Nat.pow_le_pow_left hBM _).trans_eq (Nat.pow_mul _ _ _).symm
    have hpow_pos : 1 ≤ (n + 2) ^ (E_pad * Mf.spaceExp * Mf.numRegs) := Nat.pow_pos (by omega)
    have hm : Mf.configCount vLen + 1 ≤ (Mf.prog.length + 1) * (n + 2) ^ (E_pad * Mf.spaceExp * Mf.numRegs) := by
      dsimp only [LSMachine.configCount, lsConfigCount]
      have := Nat.mul_le_mul_left Mf.prog.length hpow; rw [Nat.add_mul, Nat.one_mul]; omega
    have hMx := le_max_right (2 * E_pad * Mf.spaceExp) (E_pad * Mf.spaceExp * Mf.numRegs)
    exact le_trans hm (le_trans (poly_lt_regBound (Mf.prog.length + 1) _ n).le (lsRegBound_mono (by omega) n))
  exact max_le (le_trans (lt_base_pow_succ_log2 _ n).le (lsRegBound_mono (by omega) n))
    (max_le (le_trans (lt_base_pow_succ_log2 _ n).le (lsRegBound_mono (by omega) n)) (max_le hBM2 hCC))
private theorem lsBigStep_decLoop_spec {r B rI rB rD lim : Nat} {x : Word} {rg : Nat → Nat}
    (h1 : rI < r) (h3 : rD < r) (hIB : rI ≠ rB) (hID : rI ≠ rD) (hBD : rB ≠ rD)
    (hvr : ValidRegs B r rg) (hLim : rg rB < B) (hEq : rg rB = lim) :
    ∃ rg', LSBigStep r B x (stmtForLt rI rB (.dec rD)) rg rg' ∧ rg' rD = rg rD - lim ∧
      ∀ j, j ≠ rI → j ≠ rD → rg' j = rg j := by
  obtain ⟨rg', hSt, _, _, hInv⟩ := lsBigStep_forLt (r := r) (B := B) (x := x) (rI := rI) (rBound := rB)
    (body := .dec rD) h1 hIB (fun t st => st rD = rg rD - t ∧ ∀ j, j ≠ rI → j ≠ rD → st j = rg j) rg hLim
    ⟨by rw [updateReg_ne hID.symm, Nat.sub_zero], fun j hji _ => updateReg_ne hji rg⟩
    (fun t st ht hi hb ⟨hdS, hlt⟩ => by
      have : t < lim := by rwa [hEq] at ht
      let u := updateReg r B st rD (st rD - 1); have huD : u rD = rg rD - (t + 1) := by
        dsimp [u]; rw [updateReg_same h3, hdS, Nat.mod_eq_of_lt (by have := (hvr rD).1 h3; omega)]; omega
      exact ⟨u, .dec rD st, by dsimp [u]; rw [updateReg_ne hID, hi], by dsimp [u]; rw [updateReg_ne hBD, hb],
        ⟨by rw [updateReg_ne hID.symm, huD],
         fun j hji hjd => by dsimp [u]; rw [updateReg_ne hji, updateReg_ne hjd]; exact hlt j hji hjd⟩⟩)
  exact ⟨rg', hSt, hEq ▸ hInv.1, hInv.2⟩
private theorem stmtPadPacketEval_spec {red : Word → Word} {redLen : Nat → Nat} {Mf : LSMachine}
    (padExp : Nat) (hMf : Mf.WellFormed) (hr1f : 1 ≤ Mf.numRegs) (hbf : ∀ n, redLen n ≤ lsRegBound Mf.spaceExp n)
    (hspecf : ∀ w i, i < redLen w.length → lsHaltsWithFrom Mf w i (OracleCircuit.lookup (red w) i))
    (pkt : Word) (i : Nat) (hi : i < redLen (lsRegBound padExp pkt.length + 1 + pkt.length)) :
    let K := padPacketExp Mf padExp; let rTot := 15 + max 5 (7 + Mf.numRegs + 2)
    ∃ rg', LSBigStep rTot (lsRegBound K pkt.length) pkt (stmtPadPacketEval Mf padExp) (reg0Init i) rg' ∧
      rg' 9 = (if OracleCircuit.lookup (red (padTuplePacket padExp pkt)) i then 1 else 0) := by
  let rTot := 15 + max 5 (7 + Mf.numRegs + 2); let K := padPacketExp Mf padExp; let E_pad := max padExp 1 + 3
  obtain ⟨hLenBnd, hInBnd, hSpaceBnd⟩ := padPacket_exp_bounds Mf padExp
  have hK : 2 ≤ K ∧ max (2 * E_pad * Mf.spaceExp) (E_pad * Mf.spaceExp * Mf.numRegs) + Nat.log2 (Mf.prog.length + 1) +
      Nat.log2 (lsProgMaxConst Mf.prog + 1) + Nat.log2 (padExp + 1) + 6 ≤ K := ⟨le_max_left _ _, le_max_right _ _⟩
  let Bnd := lsRegBound K pkt.length; have hBnd_pos := lsRegBound_pos K pkt.length
  have hBnd_ge4 : 4 ≤ Bnd := (by decide : 4 ≤ 2 ^ 2).trans
    ((Nat.pow_le_pow_left (by omega) 2).trans (lsRegBound_mono hK.1 pkt.length))
  have hvr0 : ValidRegs Bnd rTot (reg0Init i) :=
    validRegs_reg0Init (by omega) (lt_of_lt_of_le hi (le_trans (hbf _) (hSpaceBnd pkt.length)))
  let padM := lsRegBound padExp pkt.length; have hPadM_pos := lsRegBound_pos padExp pkt.length
  have hEm : E_pad ≤ max (2 * E_pad * Mf.spaceExp) (E_pad * Mf.spaceExp * Mf.numRegs) :=
    le_trans (by nlinarith [hMf.2.1]) (le_max_left _ _)
  have hPadM_lt : 2 * padM + 1 < Bnd := by
    have hp : padM ≤ (pkt.length + 2) ^ E_pad := le_trans (Nat.pow_le_pow_right (by omega) (le_max_left padExp 1))
      (Nat.pow_le_pow_right (by omega) (by omega : max padExp 1 ≤ E_pad))
    have : 1 ≤ (pkt.length + 2) ^ E_pad := Nat.pow_pos (by omega); have : Nat.log2 3 = 1 := by decide
    exact lt_of_lt_of_le (lt_of_le_of_lt (by omega) (poly_lt_regBound 3 E_pad pkt.length))
      (lsRegBound_mono (by omega) pkt.length)
  have hvLen_lt : padM + 1 + pkt.length < Bnd := by
    have : padM + 1 + pkt.length + 2 ≤ lsRegBound E_pad pkt.length := hLenBnd pkt.length
    have := lsRegBound_mono (by omega : E_pad ≤ K) pkt.length; omega
  have hpe : padExp < Bnd := lt_of_lt_of_le (Nat.lt_succ_self _)
    ((lt_base_pow_succ_log2 (padExp + 1) pkt.length).le.trans (lsRegBound_mono (by omega) pkt.length))
  let ss1 : List LSStmt :=
    [.setLen 1, .setConst 11 0, .setConst 12 1, .setConst 13 padExp, .copy 14 1, .inc 14, .inc 14]
  let s7 := lsRunList rTot Bnd pkt (reg0Init i) ss1
  have hPre1 := lsRunList_step ss1 (r := rTot) (B := Bnd) (x := pkt) (by simp [ss1]) (reg0Init i)
  have hs7_v : s7 1 = pkt.length ∧ s7 13 = padExp ∧ s7 14 = pkt.length + 2 ∧ s7 0 = i ∧ s7 11 = 0 := by
    dsimp [s7, ss1]; lsrun_tac; refine ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hpe, ?_, rfl, Nat.zero_mod _⟩
    simp only [Nat.mod_eq_of_lt (by omega : pkt.length < Bnd),
      Nat.mod_eq_of_lt (by omega : pkt.length + 1 < Bnd), Nat.mod_eq_of_lt (by omega : pkt.length + 2 < Bnd)]
  have hvr7 := hPre1.validRegs hBnd_pos hvr0
  obtain ⟨s8, hPowSt, hs8_m, hs8_p⟩ := stmtPowReg_spec (base := 15) (rBase := 14) (rExp := 13) (rOut := 2)
    (r := rTot) (B := Bnd) (x := pkt) (rg := s7) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hvr7 (by omega) fun e he => by
      rw [hs7_v.2.1] at he; rw [hs7_v.2.2.1]
      exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) he) (by change padM < Bnd; omega)
  obtain ⟨s9, hCntSt, hs9_k, hs9_p⟩ := stmtCountLeading_spec (wantBit := true) (base := 15) (rOff := 11) (rLim := 1)
    (rOut := 3) (r := rTot) (B := Bnd) (x := pkt) (rg := s8) (by omega) (by omega) (by omega) (by omega) (by omega)
    (hPowSt.validRegs hBnd_pos hvr7) (by omega)
    (by rw [hs8_p 11 (by omega) (by omega), hs8_p 1 (by omega) (by omega), hs7_v.2.2.2.2, hs7_v.1]; omega)
  have hs9_k' : s9 3 = countLeadingOnes pkt := by
    rw [hs9_k, hs8_p 11 (by omega) (by omega), hs8_p 1 (by omega) (by omega), hs7_v.2.2.2.2, hs7_v.1,
      countLeadingWant_true_eq pkt 0 (Nat.zero_le _), List.drop_zero]
  have hk_le := countLeadingOnes_le_len pkt
  let ss2 : List LSStmt := [.copy 4 3, .inc 4, .inc 4]; let s12 := lsRunList rTot Bnd pkt s9 ss2
  have hPre2 := lsRunList_step ss2 (r := rTot) (B := Bnd) (x := pkt) (by simp [ss2]) s9
  have hs12_e : s12 4 = countLeadingOnes pkt + 2 := by
    dsimp [s12, ss2]; lsrun_tac; rw [hs9_k']; simp only [Nat.mod_eq_of_lt (by omega : countLeadingOnes pkt < Bnd),
      Nat.mod_eq_of_lt (by omega : countLeadingOnes pkt + 1 < Bnd),
      Nat.mod_eq_of_lt (by omega : countLeadingOnes pkt + 2 < Bnd)]
  have hs12_lt : ∀ j < 15, j ≠ 4 → s12 j = s9 j := fun j _ _ => by dsimp [s12, ss2]; lsrun_tac
  have hvr12 := hPre2.validRegs hBnd_pos (hCntSt.validRegs hBnd_pos (hPowSt.validRegs hBnd_pos hvr7))
  have hs12_m : s12 2 = padM := by
    rw [hs12_lt 2 (by omega) (by omega), hs9_p 2 (by omega) (by omega), hs8_m, hs7_v.2.2.1, hs7_v.2.1]; rfl
  obtain ⟨s13, hP2St, hs13_p, hs13_pres⟩ := stmtPow2LeCap_spec (base := 15) (rExp := 4) (rCap := 2) (rOut := 5)
    (r := rTot) (B := Bnd) (x := pkt) (rg := s12) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hvr12 (by rw [hs12_m]; exact hPadM_lt) (by omega)
  let P_val := if 2 ^ (countLeadingOnes pkt + 2) ≤ padM then 2 ^ (countLeadingOnes pkt + 2) else 0
  have hs13_p' : s13 5 = P_val := by rw [hs13_p, hs12_e, hs12_m]
  have hP_le_M : P_val ≤ padM := by dsimp [P_val]; split_ifs with h; exact h; exact Nat.zero_le _
  have hvr13 := hP2St.validRegs hBnd_pos hvr12; let s14 := updateReg rTot Bnd s13 6 (s13 2)
  have hs14_p : s14 5 = P_val := by dsimp [s14]; rw [updateReg_ne (by omega), hs13_p']
  obtain ⟨s15, hSubLoop, hs15_6, hs15_pr⟩ := lsBigStep_decLoop_spec (rI := 11) (rB := 5) (rD := 6) (lim := P_val)
    (by omega) (by omega) (by omega) (by omega) (by omega) (validRegs_updateReg hBnd_pos hvr13 _ _)
    (by change s14 5 < Bnd; rw [hs14_p]; omega) hs14_p
  have hs15_6' : s15 6 = padM - P_val := by
    rw [hs15_6]; change updateReg rTot Bnd s13 6 (s13 2) 6 - P_val = _
    rw [updateReg_same (by omega), hs13_pres 2 (by omega) (by omega), hs12_m, Nat.mod_eq_of_lt (by omega)]
  have hs15_s13 : ∀ j < 15, j ≠ 11 → j ≠ 6 → s15 j = s13 j :=
    fun j _ hj1 hj6 => (hs15_pr j hj1 hj6).trans (updateReg_ne hj6 s13)
  let ss3b : List LSStmt := [.setConst 11 0, .inc 6, .add 7 5 6, .add 8 7 1]; let s19 := lsRunList rTot Bnd pkt s15 ss3b
  have hPre3b := lsRunList_step ss3b (r := rTot) (B := Bnd) (x := pkt) (by simp [ss3b]) s15
  have h15_s7 : ∀ j < 15, j ≠ 11 → j ≠ 6 → j ≠ 5 → j ≠ 4 → j ≠ 3 → j ≠ 2 → s15 j = s7 j := fun j _ _ _ _ _ _ _ => by
    rw [hs15_s13 j (by omega) (by omega) (by omega), hs13_pres j (by omega) (by omega),
      hs12_lt j (by omega) (by omega), hs9_p j (by omega) (by omega), hs8_p j (by omega) (by omega)]
  have hs15_5 : s15 5 = P_val := (hs15_s13 5 (by omega) (by omega) (by omega)).trans hs13_p'
  have hs15_1 : s15 1 = pkt.length := (h15_s7 1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega)).trans hs7_v.1
  have hs19 : (∀ j, (j = 0 ∨ j = 1) → s19 j = s7 j) ∧ s19 5 = P_val ∧ s19 7 = padM + 1 ∧
      s19 8 = (padTuplePacket padExp pkt).length := by
    refine ⟨fun j hj => ?_, ?_, ?_, ?_⟩
    · dsimp [s19, ss3b]; lsrun_tac
      exact h15_s7 j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · dsimp [s19, ss3b]; lsrun_tac; exact hs15_5
    · dsimp [s19, ss3b]; lsrun_tac; rw [hs15_5, hs15_6', Nat.mod_eq_of_lt (by omega : padM - P_val + 1 < Bnd),
        Nat.mod_eq_of_lt (by omega : P_val + (padM - P_val + 1) < Bnd)]; omega
    · dsimp [s19, ss3b]; lsrun_tac; rw [hs15_5, hs15_6', hs15_1, padTuplePacket_length,
        Nat.mod_eq_of_lt (by omega : padM - P_val + 1 < Bnd),
        Nat.mod_eq_of_lt (by omega : P_val + (padM - P_val + 1) < Bnd),
        show P_val + (padM - P_val + 1) + pkt.length = padM + 1 + pkt.length by omega, Nat.mod_eq_of_lt hvLen_lt]
  have hPre3 : LSBigStep rTot Bnd pkt
      (stmtSeqList [.copy 6 2, stmtForLt 11 5 (.dec 6), .setConst 11 0, .inc 6, .add 7 5 6, .add 8 7 1]) s13 s19 :=
    .seq (.copy 6 2 s13) (.seq hSubLoop hPre3b)
  obtain ⟨rgEnd, hInSt, hOutEnd, _⟩ := stmtInlineLS_spec hMf (base := 15) (rVLen := 8) (rOut := 9) (r := rTot)
    (B := Bnd) (x := pkt) (v := padTuplePacket padExp pkt) (rg := s19) (vBitStmt := stmtPadVBit 5 7)
    (initReg0? := some 0) (by omega) (by omega) (by omega) (hPre3.validRegs hBnd_pos hvr13)
    (by rw [padTuplePacket_length]; exact hInBnd pkt.length) hs19.2.2.2 (fun rI hrI => by
      cases hrI; exact ⟨by omega, hr1f, by
        rw [(hs19.1 0 (Or.inl rfl)).trans hs7_v.2.2.2.1]
        exact lt_of_lt_of_le (by simpa [padTuplePacket_length] using hi) (hbf _)⟩)
    (fun idxReg st _ hvrS hst_lt => by
      let idx := st (15 + 7 + idxReg); have hidxB := (hvrS (15 + 7 + idxReg)).1 (by omega)
      have hstP := (hst_lt 5 (by omega)).trans hs19.2.1; have hstPZ := (hst_lt 7 (by omega)).trans hs19.2.2.1
      have hlook : OracleCircuit.lookup (padTuplePacket padExp pkt) idx = if idx < P_val then true
          else if idx < padM + 1 then false else OracleCircuit.lookup pkt (idx - (padM + 1)) := by
        rw [padTuplePacket_lookup]; simp only [padM, P_val, show P_val + (1 + (padM - P_val)) = padM + 1 by omega]
      by_cases hlt1 : st (15 + 7 + idxReg) < st 5
      · rw [hlook]; simp only [show idx < P_val by simpa [idx, hstP] using hlt1, ↓reduceIte]
        exact ⟨updateReg rTot Bnd st 21 1, .ifLtTrue hlt1 (.setConst _ 1 st),
          by rw [updateReg_same (by omega), Nat.mod_eq_of_lt (by omega)], fun _ _ hj => updateReg_ne hj st⟩
      · have hgeP : ¬ (idx < P_val) := by rwa [hstP] at hlt1
        by_cases hlt2 : st (15 + 7 + idxReg) < st 7
        · rw [hlook]; simp only [hgeP, show idx < padM + 1 by simpa [idx, hstPZ] using hlt2, ↓reduceIte]
          exact ⟨updateReg rTot Bnd st 21 0, .ifLtFalse hlt1 (.ifLtTrue hlt2 (.setConst _ 0 st)),
            by rw [updateReg_same (by omega), Nat.zero_mod]; rfl, fun _ _ hj => updateReg_ne hj st⟩
        · rw [hlook]; simp only [hgeP, show ¬(idx < padM + 1) by rwa [hstPZ] at hlt2, ↓reduceIte]
          let sB := 15 + 7 + Mf.numRegs; let u0 := updateReg rTot Bnd st (sB + 1) idx
          have hu0_7 : u0 7 = padM + 1 := by dsimp [u0]; rw [updateReg_ne (by omega), hstPZ]
          obtain ⟨u1, hLoopZ, hu1_idx, hu1_pr⟩ := lsBigStep_decLoop_spec (rI := sB) (rB := 7) (rD := sB + 1)
            (lim := padM + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
            (validRegs_updateReg hBnd_pos hvrS (sB + 1) idx)
            (by change u0 7 < Bnd; rw [hu0_7, ← hstPZ]; exact (hvrS 7).1 (by omega)) hu0_7
          have hu1_idx' : u1 (sB + 1) = idx - (padM + 1) := by
            rw [hu1_idx, updateReg_same (by omega), Nat.mod_eq_of_lt hidxB]
          cases hlk : OracleCircuit.lookup pkt (u1 (sB + 1)) <;>
            exact ⟨updateReg rTot Bnd u1 21 _, .ifLtFalse hlt1 (.ifLtFalse hlt2 (.seq (.copy _ _ st) (.seq hLoopZ (by
              first | exact .ifInputFalse hlk (.setConst _ 0 u1) | exact .ifInputTrue hlk (.setConst _ 1 u1))))),
              by rw [updateReg_same (by omega), ← hu1_idx', hlk]; simp [Nat.mod_eq_of_lt (by omega : 1 < Bnd)],
              fun j hj hne => by
                rw [updateReg_ne hne, hu1_pr j (by omega) (by omega)]; exact updateReg_ne (by omega) st⟩)
  refine ⟨rgEnd, lsBigStep_seqList_append' _ _ (by simp) (by simp) hPre1 (.seq hPowSt (.seq hCntSt
    (lsBigStep_seqList_append' _ _ (by simp) (by simp) hPre2 (.seq hP2St (lsBigStep_seqList_append' _
      [stmtInlineLS Mf 15 8 (stmtPadVBit 5 7) (some 0) 9] (by simp) (by simp) hPre3 hInSt))))), ?_⟩
  rw [hOutEnd, show encodeCfg (lsRegBound Mf.spaceExp (padTuplePacket padExp pkt).length)
      Mf.numRegs 0 (reg0Init (s19 0)) = i from by
      rw [(hs19.1 0 (Or.inl rfl)).trans hs7_v.2.2.2.1]
      exact encodeCfg_reg0Init hr1f (lt_of_lt_of_le (by simpa [padTuplePacket_length] using hi) (hbf _)),
    lsIsHaltWith_true_eq_of_halts (hspecf (padTuplePacket padExp pkt) i (by simpa [padTuplePacket_length] using hi))]

/-- Deterministic shadow `LSMachine` replacing `.nondetBranch` entries of `M` by `.halt false`. -/
def lsShadow (M : NLMachine) : LSMachine where
  numRegs := M.numRegs; spaceExp := M.spaceExp
  prog := M.prog.map fun ni => match ni with | .det ins => ins | .nondetBranch _ _ => .halt false

/-- `lsShadow M` is well-formed whenever `M` is well-formed. -/
theorem lsShadow_wf {M : NLMachine} (hM : M.WellFormed) : (lsShadow M).WellFormed := by
  refine ⟨by simp [lsShadow]; exact hM.1, hM.2.1, fun ins hins => ?_⟩; simp only [lsShadow, List.mem_map] at hins
  rcases hins with ⟨ni, hni, rfl⟩; cases ni with
  | det i => have h := hM.2.2 (.det i) hni; dsimp [NLInstr.valid] at h; dsimp [lsShadow]; rwa [List.length_map]
  | nondetBranch _ _ => rfl

/-- Total `LSStmt` registers needed above `base` by `stmtNLStepVirtual` excluding `vBitStmt` scratch. -/
def nlStepVirtualHeaderRegs (numRegs : Nat) : Nat := 13 + 3 * numRegs
private def nlStepVirtualArm (M : NLMachine) (base rVLen rBM rOut : Nat)
    (vBitStmt : Nat → Nat → Nat → LSStmt) : NLInstr → LSStmt
  | .det ins => let sub := base + 6 + 2 * M.numRegs
      stmtSeqList [stmtCopyBlock (sub + 7) (base + 1) M.numRegs, .copy sub base, .copy (sub + 1) rBM,
        stmtExecLSInstr (lsShadow M) sub rVLen vBitStmt ins,
        .ifEq sub (base + 1 + M.numRegs) (stmtRegsEq M.numRegs (base + 2 + M.numRegs) (sub + 7) rOut)
          (.setConst rOut 0)]
  | .nondetBranch n1 n2 => let sub := base + 6 + 2 * M.numRegs
      stmtSeqList [.setConst (base + 2 + 2 * M.numRegs) n1, .setConst (base + 3 + 2 * M.numRegs) n2, .setConst sub 1,
        stmtRegsEq M.numRegs (base + 1) (base + 2 + M.numRegs) (base + 5 + 2 * M.numRegs),
        .ifEq (base + 5 + 2 * M.numRegs) sub (.ifEq (base + 1 + M.numRegs) (base + 2 + 2 * M.numRegs)
          (.setConst rOut 1) (.ifEq (base + 1 + M.numRegs) (base + 3 + 2 * M.numRegs) (.setConst rOut 1)
            (.setConst rOut 0))) (.setConst rOut 0)]

/-- `LSStmt` deciding `nlStep M.prog M.numRegs (rg rBM) x_virt (rg rC1) (rg rC2)` into `rOut`, reading virtual bits of
`x_virt` via `vBitStmt`. -/
def stmtNLStepVirtual (M : NLMachine) (base rVLen rV rBM rC1 rC2 rOut : Nat)
    (vBitStmt : Nat → Nat → Nat → LSStmt) : LSStmt :=
  .ifLt rC1 rV (.ifLt rC2 rV (stmtSeqList [ stmtDecodeCfg M.numRegs rC1 rBM base (base + 1),
      stmtDecodeCfg M.numRegs rC2 rBM (base + 1 + M.numRegs) (base + 2 + M.numRegs),
      stmtDispatchNLPC base (base + 4 + 2 * M.numRegs) (nlStepVirtualArm M base rVLen rBM rOut vBitStmt) 0 M.prog ])
    (.setConst rOut 0)) (.setConst rOut 0)

/-- Generalized structural validity of `stmtNLStepVirtual`. -/
theorem stmtNLStepVirtual_valid_above {M : NLMachine} (hM : M.WellFormed)
    {base rVLen rV rBM rC1 rC2 rOut r minB : Nat} {vBitStmt : Nat → Nat → Nat → LSStmt}
    (hVL : rVLen < base) (_hV : rV < base) (hBM : rBM < base) (hC1 : rC1 < base) (hC2 : rC2 < base) (hO : rOut < base)
    (hmO : minB ≤ rOut) (hmB : minB ≤ base) (hr : base + nlStepVirtualHeaderRegs M.numRegs ≤ r)
    (hvBit : ∀ idxReg < M.numRegs, (vBitStmt (base + nlStepVirtualHeaderRegs M.numRegs)
        (base + 6 + 2 * M.numRegs + 7 + idxReg) (base + 6 + 2 * M.numRegs + 6)).valid r
        (base + 6 + 2 * M.numRegs) = true) :
    (stmtNLStepVirtual M base rVLen rV rBM rC1 rC2 rOut vBitStmt).valid r minB = true := by
  have hr1 : 1 ≤ r := by dsimp [nlStepVirtualHeaderRegs] at hr; omega
  let rPC1 := base; let baseRegs1 := base + 1; let rPC2 := base + 1 + M.numRegs
  let baseRegs2 := base + 2 + M.numRegs; let rTmp := base + 4 + 2 * M.numRegs
  let rEq := base + 5 + 2 * M.numRegs; let sub := base + 6 + 2 * M.numRegs
  have hSubR : sub + 7 + M.numRegs ≤ r := by dsimp [sub, nlStepVirtualHeaderRegs] at *; omega
  have hDis := stmtDispatchNLPC_valid (r := r) (base := minB) (rPC := rPC1) (rTmp := rTmp)
    (mkArm := nlStepVirtualArm M base rVLen rBM rOut vBitStmt) hr1 (by omega) (by omega) (by omega) 0 M.prog
    (fun ni hni => by
      have hniV := hM.2.2 ni hni; cases ni with
      | det ins =>
          have hins : ins.valid (lsShadow M).numRegs (lsShadow M).prog.length = true := by
            simpa [lsShadow, NLInstr.valid] using hniV
          have hCB := stmtCopyBlock_valid_above (r := r) (minB := minB) M.numRegs (sub + 7) baseRegs1
            hSubR (by dsimp [baseRegs1, sub, nlStepVirtualHeaderRegs] at *; omega) (by dsimp [sub]; omega)
          have hEx := LSStmt.valid_mono le_rfl (by dsimp [sub]; omega : minB ≤ sub) _ (stmtExecLSInstr_valid_above
            (M := lsShadow M) (base := sub) (rVLen := rVLen) (r := r) (minB := sub) (by omega) le_rfl
            (fun idxReg hidx => by rw [show sub + 7 + (lsShadow M).numRegs = base + nlStepVirtualHeaderRegs M.numRegs
              by dsimp [sub, lsShadow, nlStepVirtualHeaderRegs]; omega]; exact hvBit idxReg hidx) hSubR hins)
          have hRE := stmtRegsEq_valid_above (rOut := rOut) (r := r) (minB := minB) hr1 (by omega) hmO
            M.numRegs baseRegs2 (sub + 7) (by omega) (by omega)
          dsimp [nlStepVirtualArm]; refine stmtSeqList_valid _ fun s hs => by
            rcases (by simpa using hs : s = _ ∨ s = _ ∨ s = _ ∨ s = _ ∨ s = _) with rfl | rfl | rfl | rfl | rfl <;>
              first | exact hCB | exact hEx | (dsimp only [LSStmt.valid]; rw [hRE]; simp; omega) |
                (simp [LSStmt.valid]; omega)
      | nondetBranch n1 n2 =>
          have hRE := stmtRegsEq_valid_above (rOut := rEq) (r := r) (minB := minB) hr1 (by omega) (by omega)
            M.numRegs baseRegs1 baseRegs2 (by omega) (by omega)
          dsimp [nlStepVirtualArm]; refine stmtSeqList_valid _ fun s hs => by
            rcases (by simpa using hs : s = _ ∨ s = _ ∨ s = _ ∨ s = _ ∨ s = _) with rfl | rfl | rfl | rfl | rfl <;>
              first | exact hRE | (simp [LSStmt.valid]; omega))
  dsimp only [stmtNLStepVirtual, LSStmt.valid]; rw [stmtSeqList_valid _ fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact stmtDecodeCfg_valid_above (by omega) (by omega) (by omega) hmB (by omega) (by omega)
    · exact stmtDecodeCfg_valid_above (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact hDis]
  simp [hr1]; omega

/-- Big-step specification of `stmtNLStepVirtual`. -/
theorem stmtNLStepVirtual_spec {M : NLMachine} (hM : M.WellFormed)
    {base rVLen rV rBM rC1 rC2 rOut r B : Nat} {x_host x_virt : Word} {rg : Nat → Nat}
    {vBitStmt : Nat → Nat → Nat → LSStmt} (hVL : rVLen < base) (_hV : rV < base) (hBM : rBM < base)
    (hC1 : rC1 < base) (hC2 : rC2 < base) (hO : rOut < base) (hr : base + nlStepVirtualHeaderRegs M.numRegs ≤ r)
    (hvr : ValidRegs B r rg) (hVLen : rg rVLen = x_virt.length)
    (hV_eq : rg rV = M.configCount x_virt.length) (hBM_eq : rg rBM = lsRegBound M.spaceExp x_virt.length)
    (hB_bound : inlineLSBound (lsShadow M) x_virt.length ≤ B)
    (hvBit : ∀ (idxReg : Nat) (st : Nat → Nat), idxReg < M.numRegs → ValidRegs B r st →
      (∀ j < base, j ≠ rOut → st j = rg j) →
      ∃ st', LSBigStep r B x_host (vBitStmt (base + nlStepVirtualHeaderRegs M.numRegs)
            (base + 6 + 2 * M.numRegs + 7 + idxReg) (base + 6 + 2 * M.numRegs + 6)) st st' ∧
        st' (base + 6 + 2 * M.numRegs + 6) =
          (if OracleCircuit.lookup x_virt (st (base + 6 + 2 * M.numRegs + 7 + idxReg)) then 1 else 0) ∧
        ∀ j < base + 6 + 2 * M.numRegs + 7 + M.numRegs, j ≠ base + 6 + 2 * M.numRegs + 6 → st' j = st j) :
    ∃ rg', LSBigStep r B x_host (stmtNLStepVirtual M base rVLen rV rBM rC1 rC2 rOut vBitStmt) rg rg' ∧ rg' rOut =
        (if nlStep M.prog M.numRegs (lsRegBound M.spaceExp x_virt.length) x_virt (rg rC1) (rg rC2) then 1 else 0) ∧
      ∀ j < base, j ≠ rOut → rg' j = rg j := by
  let BM := lsRegBound M.spaceExp x_virt.length; have hBM_pos := lsRegBound_pos M.spaceExp x_virt.length
  have hBM_sq : BM * BM < B := Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    (le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hB_bound)
  have hBM_le : BM ≤ B := le_trans (Nat.le_mul_of_pos_right BM hBM_pos) hBM_sq.le; have hPL_lt : M.prog.length < B := by
    have : M.prog.length + 1 ≤ inlineLSBound (lsShadow M) x_virt.length := by
      dsimp [inlineLSBound, lsShadow]; rw [List.length_map]; exact le_trans (le_max_left _ _) (le_max_right _ _)
    omega
  have hB2 : 2 ≤ B := (Nat.pow_one 2).symm.trans_le
    (le_trans (Nat.pow_le_pow_left (by omega) 1) (Nat.pow_le_pow_right (by omega) hM.2.1)) |>.trans hBM_le
  have hB0 : 0 < B := by omega
  let rPC1 := base; let baseRegs1 := base + 1; let rPC2 := base + 1 + M.numRegs; let baseRegs2 := base + 2 + M.numRegs
  let rP1 := base + 2 + 2 * M.numRegs; let rP2 := base + 3 + 2 * M.numRegs; let rTmp := base + 4 + 2 * M.numRegs
  let rEq := base + 5 + 2 * M.numRegs; let sub := base + 6 + 2 * M.numRegs
  have hSubR : sub + 7 + M.numRegs ≤ r := by dsimp [sub, nlStepVirtualHeaderRegs] at *; omega
  have hFalse (hS : LSBigStep r B x_host (stmtNLStepVirtual M base rVLen rV rBM rC1 rC2 rOut vBitStmt)
        rg (updateReg r B rg rOut 0))
      (hf : nlStep M.prog M.numRegs BM x_virt (rg rC1) (rg rC2) = false) :
      ∃ rg', LSBigStep r B x_host (stmtNLStepVirtual M base rVLen rV rBM rC1 rC2 rOut vBitStmt) rg rg' ∧ rg' rOut =
          (if nlStep M.prog M.numRegs BM x_virt (rg rC1) (rg rC2) then 1 else 0) ∧
        ∀ j < base, j ≠ rOut → rg' j = rg j :=
    ⟨updateReg r B rg rOut 0, hS, by rw [updateReg_same (by omega), Nat.zero_mod, hf]; rfl,
      fun _ _ hj => updateReg_ne hj rg⟩
  by_cases hc1 : rg rC1 < rg rV
  · by_cases hc2 : rg rC2 < rg rV
    · have hc1V : rg rC1 < M.prog.length * BM ^ M.numRegs := by rwa [hV_eq] at hc1
      have hc2V : rg rC2 < M.prog.length * BM ^ M.numRegs := by rwa [hV_eq] at hc2
      obtain ⟨s1, hDec1, _, hs1_pc1, hs1_rg1, hs1_lt1, _⟩ := stmtDecodeCfg_spec (numRegs := M.numRegs) (rC := rC1)
        (rB := rBM) (rPC := rPC1) (baseRegs := baseRegs1) (r := r) (BM := BM) (B := B) (x := x_host) (rg := rg)
        hBM_pos hBM_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hvr hBM_eq
      have hs1_c2 : s1 rC2 = rg rC2 := hs1_lt1 rC2 (by omega) (by omega)
      have hs1_bm : s1 rBM = BM := (hs1_lt1 rBM (by omega) (by omega)).trans hBM_eq
      obtain ⟨s2, hDec2, hvr2, hs2_pc2, hs2_rg2, hs2_lt2, _⟩ := stmtDecodeCfg_spec (numRegs := M.numRegs) (rC := rC2)
        (rB := rBM) (rPC := rPC2) (baseRegs := baseRegs2) (r := r) (BM := BM) (B := B) (x := x_host) (rg := s1)
        hBM_pos hBM_le (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (hDec1.validRegs hB0 hvr) hs1_bm
      have hs2_pc1 : s2 rPC1 = pcOf BM M.numRegs (rg rC1) := (hs2_lt2 rPC1 (by omega) (by omega)).trans hs1_pc1
      have hpc1_lt : pcOf BM M.numRegs (rg rC1) < M.prog.length :=
        Nat.div_lt_of_lt_mul (by dsimp [pcOf] at *; rwa [Nat.mul_comm])
      obtain ⟨rg', hDisStep, hDisOut, hDisPres⟩ := stmtDispatchNLPC_spec (r := r) (B := B) (rPC := rPC1) (rTmp := rTmp)
        (mkArm := nlStepVirtualArm M base rVLen rBM rOut vBitStmt) (x := x_host) (by omega) (by omega) 0 M.prog s2
        (pcOf BM M.numRegs (rg rC1)) (M.prog[pcOf BM M.numRegs (rg rC1)]) (by omega) hpc1_lt
        (List.getElem?_eq_getElem hpc1_lt) (by rw [Nat.zero_add, hs2_pc1])
        (fun rg' => rg' rOut = (if nlStep M.prog M.numRegs BM x_virt (rg rC1) (rg rC2) then 1 else 0) ∧
          ∀ j < base, j ≠ rOut → rg' j = rg j)
        (fun st hst_ne hst_tmp => by
          have hst_base : ∀ j < base, st j = rg j := fun j hj =>
            (hst_ne j (by omega)).trans ((hs2_lt2 j (by omega) (by omega)).trans (hs1_lt1 j (by omega) (by omega)))
          have hst_pc1 : st rPC1 = pcOf BM M.numRegs (rg rC1) := (hst_ne rPC1 (by omega)).trans hs2_pc1
          have hst_pc2 : st rPC2 = pcOf BM M.numRegs (rg rC2) :=
            (hst_ne rPC2 (by omega)).trans (hs2_pc2.trans (congrArg _ hs1_c2))
          have hst_rg1 : ∀ i < M.numRegs, st (baseRegs1 + i) = decodeRegs BM M.numRegs (rg rC1) i :=
            fun i hi => (hst_ne _ (by omega)).trans (by rw [hs2_lt2 _ (by omega) (by omega), hs1_rg1 i hi])
          have hst_rg2 : ∀ i < M.numRegs, st (baseRegs2 + i) = decodeRegs BM M.numRegs (rg rC2) i :=
            fun i hi => (hst_ne _ (by omega)).trans (by rw [hs2_rg2 i hi, hs1_c2])
          have hvr_st : ValidRegs B r st := fun j =>
            ⟨fun hj => by
                by_cases hjt : j = rTmp
                · subst hjt; rw [hst_tmp, Nat.zero_add]; exact lt_trans hpc1_lt hPL_lt
                · rw [hst_ne j hjt]; exact (hvr2 j).1 hj,
             fun hj => by by_cases hjt : j = rTmp; omega; rw [hst_ne j hjt]; exact (hvr2 j).2 hj⟩
          have hsim1 := validRegs_decodeRegs hBM_pos M.numRegs (rg rC1)
          have hnlStep_eq : nlStep M.prog M.numRegs BM x_virt (rg rC1) (rg rC2) =
              match M.prog[pcOf BM M.numRegs (rg rC1)] with
              | .det ins => decide (rg rC2 = encodeCfg BM M.numRegs (lsExecInstr M.prog.length M.numRegs BM x_virt
                  (pcOf BM M.numRegs (rg rC1)) (decodeRegs BM M.numRegs (rg rC1)) ins).1
                  (lsExecInstr M.prog.length M.numRegs BM x_virt (pcOf BM M.numRegs (rg rC1))
                    (decodeRegs BM M.numRegs (rg rC1)) ins).2)
              | .nondetBranch n1 n2 => decide (rg rC2 = encodeCfg BM M.numRegs
                    (if n1 < M.prog.length then n1 else pcOf BM M.numRegs (rg rC1)) (decodeRegs BM M.numRegs (rg rC1)) ∨
                  rg rC2 = encodeCfg BM M.numRegs (if n2 < M.prog.length then n2 else pcOf BM M.numRegs (rg rC1))
                    (decodeRegs BM M.numRegs (rg rC1))) := by
            dsimp [nlStep]; rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hc1V, hc2V⟩), List.getElem?_eq_getElem hpc1_lt]
            cases M.prog[pcOf BM M.numRegs (rg rC1)] <;> rfl
          have hni_mem := List.getElem_mem hpc1_lt
          cases hni_eq : M.prog[pcOf BM M.numRegs (rg rC1)] with
          | det ins =>
              have hins_mem : ins ∈ (lsShadow M).prog := List.mem_map.mpr ⟨.det ins, hni_eq ▸ hni_mem, rfl⟩
              obtain ⟨u1, hCp, hu1_cp, hu1_pres⟩ := stmtCopyBlock_spec (r := r) (B := B) (x := x_host) hB0
                M.numRegs (sub + 7) baseRegs1 st (by omega) (by omega) (Or.inl (by omega)) hvr_st
              let u2 := updateReg r B u1 sub (u1 rPC1); let u3 := updateReg r B u2 (sub + 1) (u2 rBM)
              have hu3_sub : u3 sub = pcOf BM M.numRegs (rg rC1) := by
                dsimp [u3, u2]; simp (disch := omega) only [updateReg_ne, updateReg_same]
                rw [hu1_pres rPC1 (Or.inl (by omega)), hst_pc1, Nat.mod_eq_of_lt (lt_trans hpc1_lt hPL_lt)]
              have hu3_bm : u3 (sub + 1) = BM := by
                have := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right BM hBM_pos) hBM_sq; dsimp [u3, u2]
                simp (disch := omega) only [updateReg_same, updateReg_ne]
                rw [hu1_pres rBM (Or.inl (by omega)), hst_base rBM hBM, hBM_eq, Nat.mod_eq_of_lt (by omega)]
              have hu3_regs : ∀ j < M.numRegs, u3 (sub + 7 + j) = decodeRegs BM M.numRegs (rg rC1) j :=
                fun j hj => by dsimp [u3, u2]; simp (disch := omega) only [updateReg_ne]; rw [hu1_cp j hj, hst_rg1 j hj]
              have hu3_lt : ∀ j < sub, u3 j = st j := fun j _ => by
                dsimp [u3, u2]; simp (disch := omega) only [updateReg_ne]; exact hu1_pres j (Or.inl (by omega))
              have hvr_u3 : ValidRegs B r u3 :=
                (LSBigStep.seq hCp (.seq (.copy _ _ u1) (.copy _ _ u2))).validRegs hB0 hvr_st
              obtain ⟨u4, hExec, hu4_pc, _, _, _, hu4_rg, hu4_lt⟩ := stmtExecLSInstr_spec (M := lsShadow M)
                (base := sub) (rVLen := rVLen) (r := r) (B := B) (x := x_host) (v := x_virt) (vBitStmt := vBitStmt)
                (lsShadow_wf hM) (by omega) hSubR hB_bound hins_mem (fun idxReg hidx => by
                  obtain ⟨st', hSt, hStO, hStP⟩ :=
                    hvBit idxReg u3 hidx hvr_u3 fun j hj _ => (hu3_lt j (by omega)).trans (hst_base j hj)
                  exact ⟨st', by rw [show base + nlStepVirtualHeaderRegs M.numRegs = sub + 7 + M.numRegs by
                      dsimp [sub, nlStepVirtualHeaderRegs]; omega] at hSt; exact hSt,
                    hStO, fun j hj hne => hStP j (by dsimp [lsShadow] at hj; omega) hne⟩)
                (by dsimp [lsShadow]; rw [List.length_map]; exact hpc1_lt) hsim1 hvr_u3 hu3_sub hu3_bm
                (by rw [hu3_lt rVLen (by omega), hst_base rVLen hVL, hVLen]) hu3_regs
              have hu4_ltB : ∀ j < base, u4 j = rg j :=
                fun j hj => (hu4_lt j (by omega)).trans ((hu3_lt j (by omega)).trans (hst_base j hj))
              have hu4_pc2 : u4 rPC2 = pcOf BM M.numRegs (rg rC2) :=
                (hu4_lt rPC2 (by omega)).trans ((hu3_lt rPC2 (by omega)).trans hst_pc2)
              let res := lsExecInstr M.prog.length M.numRegs BM x_virt
                (pcOf BM M.numRegs (rg rC1)) (decodeRegs BM M.numRegs (rg rC1)) ins
              dsimp [lsShadow] at hu4_pc hu4_rg; rw [List.length_map] at hu4_pc hu4_rg
              have hPreAll (stEnd : Nat → Nat) (hIf : LSBigStep r B x_host (.ifEq sub rPC2
                  (stmtRegsEq M.numRegs baseRegs2 (sub + 7) rOut) (.setConst rOut 0)) u4 stEnd) :=
                LSBigStep.seq hCp (.seq (.copy _ _ u1) (.seq (.copy _ _ u2) (.seq hExec hIf)))
              by_cases hpcEq : u4 sub = u4 rPC2
              · obtain ⟨u5, hReq, hu5_o, hu5_p⟩ := stmtRegsEq_spec (rOut := rOut) (r := r) (B := B) (x := x_host)
                  hB2 (by omega) M.numRegs baseRegs2 (sub + 7) u4 (by omega) (by omega)
                refine ⟨u5, hPreAll _ (.ifEqTrue hpcEq hReq), ?_,
                  fun j hj _ => by rw [hu5_p j (by omega), hu4_ltB j hj]⟩
                have hpc_res : res.1 = pcOf BM M.numRegs (rg rC2) := by rw [← hu4_pc, hpcEq, hu4_pc2]
                rw [hnlStep_eq, hni_eq]; dsimp only []; rw [hu5_o]
                have hEqIff : (∀ i < M.numRegs, u4 (baseRegs2 + i) = u4 (sub + 7 + i)) ↔
                    rg rC2 = encodeCfg BM M.numRegs res.1 res.2 :=
                  ⟨fun hall => encodeCfg_eq_of_decode_eq hBM_pos hpc_res.symm fun i hi => by
                      rw [← (hu4_lt _ (by omega)).trans ((hu3_lt _ (by omega)).trans (hst_rg2 i hi)),
                        ← hu4_rg i hi, hall i hi],
                   fun hcc i hi => by
                      have hdv := (lsExecInstr_valid hBM_pos x_virt hpc1_lt hsim1 ins).2
                      rw [(hu4_lt _ (by omega)).trans ((hu3_lt _ (by omega)).trans (hst_rg2 i hi)), hu4_rg i hi,
                        hcc, decodeRegs_encodeCfg hBM_pos M.numRegs res.1 hdv]⟩
                by_cases hA : ∀ i < M.numRegs, u4 (baseRegs2 + i) = u4 (sub + 7 + i)
                · rw [ite_eq_left_of_eq_true _ _ (eq_true hA),
                    ite_eq_left_of_eq_true _ _ (eq_true (decide_eq_true (hEqIff.mp hA)))]
                · rw [ite_eq_right_of_eq_false _ _ (eq_false hA),
                    ite_eq_right_of_eq_false _ _ (eq_false fun hd => hA (hEqIff.mpr (of_decide_eq_true hd)))]
              · have hneC : rg rC2 ≠ encodeCfg BM M.numRegs res.1 res.2 := fun heq => hpcEq (by
                  have hpc := congrArg (pcOf BM M.numRegs) heq
                  rw [pcOf_encodeCfg hBM_pos] at hpc; rw [hu4_pc, hu4_pc2, hpc])
                exact ⟨updateReg r B u4 rOut 0, hPreAll _ (.ifEqFalse hpcEq (.setConst rOut 0 u4)),
                  by rw [updateReg_same (by omega), Nat.zero_mod, hnlStep_eq, hni_eq]; dsimp only []; simp [res, hneC],
                  fun j hj hne => by rw [updateReg_ne hne, hu4_ltB j hj]⟩
          | nondetBranch n1 n2 =>
              have hniV := hM.2.2 (.nondetBranch n1 n2) (hni_eq ▸ hni_mem)
              simp only [NLInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hniV
              let ssN : List LSStmt := [.setConst rP1 n1, .setConst rP2 n2, .setConst sub 1]
              let u3 := lsRunList r B x_host st ssN
              have hPreN := lsRunList_step ssN (r := r) (B := B) (x := x_host) (by simp [ssN]) st
              have hu3_lt : ∀ j < base + 2 + 2 * M.numRegs, u3 j = st j :=
                fun j _ => by dsimp [u3, ssN]; lsrun_tac
              obtain ⟨u4, hReq, hu4_eq, hu4_p⟩ := stmtRegsEq_spec (rOut := rEq) (r := r) (B := B) (x := x_host)
                hB2 (by omega) M.numRegs baseRegs1 baseRegs2 u3 (by omega) (by omega)
              have hu4_ltB : ∀ j < base, u4 j = rg j :=
                fun j hj => (hu4_p j (by omega)).trans ((hu3_lt j (by omega)).trans (hst_base j hj))
              have hu4_pc2 : u4 rPC2 = pcOf BM M.numRegs (rg rC2) :=
                (hu4_p rPC2 (by omega)).trans ((hu3_lt rPC2 (by omega)).trans hst_pc2)
              have hu4_vs : u4 rP1 = n1 ∧ u4 rP2 = n2 ∧ u4 sub = 1 := by
                rw [hu4_p rP1 (by omega), hu4_p rP2 (by omega), hu4_p sub (by omega)]; dsimp [u3, ssN]; lsrun_tac
                exact ⟨Nat.mod_eq_of_lt (lt_trans hniV.1 hPL_lt),
                  Nat.mod_eq_of_lt (lt_trans hniV.2 hPL_lt), Nat.mod_eq_of_lt hB2⟩
              have hRegIff : (∀ i < M.numRegs, u3 (baseRegs1 + i) = u3 (baseRegs2 + i)) ↔
                  ∀ i < M.numRegs, decodeRegs BM M.numRegs (rg rC1) i = decodeRegs BM M.numRegs (rg rC2) i :=
                ⟨fun h i hi => by
                    rw [← hst_rg1 i hi, ← hst_rg2 i hi, ← hu3_lt _ (by omega), ← hu3_lt _ (by omega)]; exact h i hi,
                 fun h i hi => by
                    rw [hu3_lt _ (by omega), hu3_lt _ (by omega), hst_rg1 i hi, hst_rg2 i hi]; exact h i hi⟩
              have hc2_eq_iff (p : Nat) : (rg rC2 = encodeCfg BM M.numRegs p (decodeRegs BM M.numRegs (rg rC1))) ↔
                  (pcOf BM M.numRegs (rg rC2) = p ∧
                    ∀ i < M.numRegs, decodeRegs BM M.numRegs (rg rC1) i = decodeRegs BM M.numRegs (rg rC2) i) :=
                ⟨fun hcc => ⟨by rw [hcc, pcOf_encodeCfg hBM_pos], fun i hi => by
                    rw [hcc, decodeRegs_encodeCfg hBM_pos M.numRegs p hsim1]⟩,
                 fun ⟨hpc2, hrg2⟩ => encodeCfg_eq_of_decode_eq hBM_pos hpc2 fun i hi => (hrg2 i hi).symm⟩
              rw [hnlStep_eq, hni_eq]; simp only [hniV.1, hniV.2, ↓reduceIte]
              let goal := decide (rg rC2 = encodeCfg BM M.numRegs n1 (decodeRegs BM M.numRegs (rg rC1)) ∨
                rg rC2 = encodeCfg BM M.numRegs n2 (decodeRegs BM M.numRegs (rg rC1)))
              have hMK (vO : Nat) (hSt : LSBigStep r B x_host (.ifEq rEq sub (.ifEq rPC2 rP1 (.setConst rOut 1)
                    (.ifEq rPC2 rP2 (.setConst rOut 1) (.setConst rOut 0))) (.setConst rOut 0))
                    u4 (updateReg r B u4 rOut vO)) (hv : vO = if goal = true then 1 else 0) :
                  ∃ rg', LSBigStep r B x_host (nlStepVirtualArm M base rVLen rBM rOut vBitStmt
                      (.nondetBranch n1 n2)) st rg' ∧
                    rg' rOut = (if goal = true then 1 else 0) ∧ ∀ j < base, j ≠ rOut → rg' j = rg j :=
                ⟨updateReg r B u4 rOut vO,
                  lsBigStep_seqList_append' ssN [stmtRegsEq M.numRegs baseRegs1 baseRegs2 rEq, _]
                    (by simp [ssN]) (by simp) hPreN (.seq hReq hSt),
                  by rw [updateReg_same (by omega), hv, Nat.mod_eq_of_lt (by split_ifs <;> omega)],
                  fun j hj hne => by rw [updateReg_ne hne, hu4_ltB j hj]⟩
              by_cases hAll : ∀ i < M.numRegs, u3 (baseRegs1 + i) = u3 (baseRegs2 + i)
              · have heqEq : u4 rEq = u4 sub := by
                  rw [hu4_eq, hu4_vs.2.2, ite_eq_left_of_eq_true _ _ (eq_true hAll)]
                have hrgEq := hRegIff.mp hAll
                by_cases hp1 : u4 rPC2 = u4 rP1
                · exact hMK 1 (.ifEqTrue heqEq (.ifEqTrue hp1 (.setConst rOut 1 u4)))
                    (by simp [goal, (hc2_eq_iff n1).mpr ⟨by rw [← hu4_pc2, hp1, hu4_vs.1], hrgEq⟩])
                · by_cases hp2 : u4 rPC2 = u4 rP2
                  · exact hMK 1 (.ifEqTrue heqEq (.ifEqFalse hp1 (.ifEqTrue hp2 (.setConst rOut 1 u4))))
                      (by simp [goal, (hc2_eq_iff n2).mpr ⟨by rw [← hu4_pc2, hp2, hu4_vs.2.1], hrgEq⟩])
                  · exact hMK 0 (.ifEqTrue heqEq (.ifEqFalse hp1 (.ifEqFalse hp2 (.setConst rOut 0 u4))))
                      (by dsimp [goal]; rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => by
                        rw [decide_eq_true_eq] at h; exact Or.elim h
                          (fun h1 => hp1 (by rw [hu4_pc2, hu4_vs.1]; exact ((hc2_eq_iff n1).mp h1).1))
                          (fun h2 => hp2 (by rw [hu4_pc2, hu4_vs.2.1]; exact ((hc2_eq_iff n2).mp h2).1)))])
              · have heq : u4 rEq ≠ u4 sub := by
                  rw [hu4_eq, hu4_vs.2.2, ite_eq_right_of_eq_false _ _ (eq_false hAll)]; decide
                exact hMK 0 (.ifEqFalse heq (.setConst rOut 0 u4))
                  (by dsimp [goal]; rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => by
                    rw [decide_eq_true_eq] at h; exact Or.elim h
                      (fun h1 => hAll (hRegIff.mpr ((hc2_eq_iff n1).mp h1).2))
                      (fun h2 => hAll (hRegIff.mpr ((hc2_eq_iff n2).mp h2).2)))]))
      exact ⟨rg', .ifLtTrue hc1 (.ifLtTrue hc2 (.seq hDec1 (.seq hDec2 hDisStep))), hDisOut, hDisPres⟩
    · exact hFalse (.ifLtTrue hc1 (.ifLtFalse hc2 (.setConst rOut 0 rg)))
        (by dsimp [nlStep]; exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hc2 (by rw [hV_eq]; exact h.2)))
  · exact hFalse (.ifLtFalse hc1 (.setConst rOut 0 rg))
      (by dsimp [nlStep]; exact ite_eq_right_of_eq_false _ _ (eq_false fun h => hc1 (by rw [hV_eq]; exact h.1)))

/-! ### 2.5: Shared Padded-Packet Suffix Decoder & `nlTupleEvalLang ∈ NL` -/

private theorem decodePaddedPacket_cases (slice : Word) :
    let P := countLeadingOnes slice; let Z := countLeadingZeros (slice.drop P); let rest := slice.drop (P + Z)
    let k := countLeadingOnes rest; let f := bitsToNat ((rest.drop (k + 1)).take (k + 1))
    let rr := countLeadingOnes (rest.drop (2 * k + 2)); let bodyOff := 2 * k + rr + 3
    let xOff := (2 * rr + 2) * k + rr + 3
    decodePaddedPacket slice =
      if 1 ≤ Z ∧ P + Z ≤ slice.length ∧ 2 ≤ k ∧ P = 2 ^ (k + 2) ∧
          2 * k + 2 ≤ rest.length ∧ 2 ^ k ≤ f ∧ f < 2 ^ (k + 1) ∧ 1 ≤ rr ∧ xOff ≤ rest.length then
        some (rest.drop xOff, k, f, rr, (List.range rr).map (fun j =>
            (bitsToNat (((rest.drop bodyOff).drop (2 * j * k)).take k),
             bitsToNat (((rest.drop bodyOff).drop ((2 * j + 1) * k)).take k))), 2 ^ k)
      else none := by
  intro P Z rest k f rr bodyOff xOff
  dsimp only [decodePaddedPacket, decodeTuplePacket, P, Z, rest, k, f, rr, bodyOff, xOff]
  by_cases h1 : 1 ≤ Z ∧ P + Z ≤ slice.length
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (h1 : 1 ≤ Z ∧ P + Z ≤ slice.length))]
    by_cases h2 : 2 * k + 2 ≤ rest.length
    · rw [ite_eq_left_of_eq_true _ _ (eq_true (h2 : 2 * k + 2 ≤ rest.length))]
      by_cases h3 : (2 * rr + 2) * k + rr + 3 ≤ rest.length
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (h3 : (2 * rr + 2) * k + rr + 3 ≤ rest.length))]; dsimp only []
        by_cases h4 : 2 ≤ k ∧ 1 ≤ rr ∧ P = 2 ^ (k + 2) ∧ 2 ^ k ≤ f ∧ f < 2 ^ (k + 1)
        · rw [ite_eq_left_of_eq_true _ _ (eq_true h4),
            ite_eq_left_of_eq_true _ _ (eq_true ⟨h1.1, h1.2, h4.1, h4.2.2.1, h2, h4.2.2.2.1, h4.2.2.2.2, h4.2.1, h3⟩)]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false h4), ite_eq_right_of_eq_false _ _ (eq_false fun ha =>
              h4 ⟨ha.2.2.1, ha.2.2.2.2.2.2.2.1, ha.2.2.2.1, ha.2.2.2.2.2.1, ha.2.2.2.2.2.2.1⟩)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false h3)]; dsimp only []
        rw [ite_eq_right_of_eq_false _ _ (eq_false fun ha => h3 ha.2.2.2.2.2.2.2.2)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]; dsimp only []
      rw [ite_eq_right_of_eq_false _ _ (eq_false fun ha => h2 ha.2.2.2.2.1)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1), ite_eq_right_of_eq_false _ _ (eq_false fun ha => h1 ⟨ha.1, ha.2.1⟩)]
private def stmtDecodeStageA (rOff base : Nat) : LSStmt :=
  stmtSeqList
    [ .setConst base 0, .setConst (base + 20) 1, .setConst (base + 18) 2, .setLen (base + 14),
      stmtCountLeading true (base + 23) rOff (base + 14) (base + 1), .add (base + 21) rOff (base + 1),
      stmtCountLeading false (base + 23) (base + 21) (base + 14) (base + 2),
      .add (base + 11) (base + 21) (base + 2), stmtCountLeading true (base + 23) (base + 11) (base + 14) (base + 3),
      .copy (base + 19) (base + 3), .inc (base + 19), .inc (base + 19),
      stmtPow2LeCap (base + 23) (base + 19) (base + 1) (base + 13),
      stmtSubLenFrom (base + 21) (base + 11) (base + 15),
      .mul (base + 21) (base + 3) (base + 18), .inc (base + 21), .inc (base + 21),
      .ifLt (base + 2) (base + 20) .skip (.ifLt (base + 3) (base + 18) .skip (.ifLt (base + 13) (base + 20) .skip
        (.ifEq (base + 13) (base + 1) (.ifLt (base + 15) (base + 21) .skip (.setConst base 1)) .skip))) ]
private theorem stmtDecodeStageA_valid (rOff base r : Nat) (hOf : rOff < base) (hr : base + 28 ≤ r) :
    (stmtDecodeStageA rOff base).valid r base = true := by
  have hc1 := stmtCountLeading_valid_above (wantBit := true) (base := base + 23) (rOff := rOff) (rLim := base + 14)
    (rOut := base + 1) (r := r) (minB := base) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hc2 := stmtCountLeading_valid_above (wantBit := false) (base := base + 23) (rOff := base + 21)
    (rLim := base + 14) (rOut := base + 2) (r := r) (minB := base) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have hc3 := stmtCountLeading_valid_above (wantBit := true) (base := base + 23) (rOff := base + 11)
    (rLim := base + 14) (rOut := base + 3) (r := r) (minB := base) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  have hp2 := stmtPow2LeCap_valid_above (base := base + 23) (rExp := base + 19) (rCap := base + 1) (rOut := base + 13)
    (r := r) (minB := base) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hsl := stmtSubLenFrom_valid_above (r := r) (minB := base) (rI := base + 21) (rOff := base + 11)
    (rOut := base + 15) (by omega) (by omega) (by omega) (by omega) (by omega)
  dsimp only [stmtDecodeStageA]; refine stmtSeqList_valid _ fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> first | exact hc1 | exact hc2 | exact hc3 | exact hp2 | exact hsl | (simp [LSStmt.valid]; omega)
private theorem stmtDecodeStageA_spec {rOff base r B : Nat} {x : Word} {rg : Nat → Nat}
    (hOf : rOff < base) (hr : base + 28 ≤ r) (hvr : ValidRegs B r rg) (hLe : rg rOff ≤ x.length)
    (hB : lsRegBound 3 x.length ≤ B) :
    let slice := x.drop (rg rOff); let P := countLeadingOnes slice; let Z := countLeadingZeros (slice.drop P)
    let rest := slice.drop (P + Z); let k := countLeadingOnes rest
    ∃ sA, LSBigStep r B x (stmtDecodeStageA rOff base) rg sA ∧ ValidRegs B r sA ∧ (∀ j < base, sA j = rg j) ∧
      sA (base + 1) = P ∧ sA (base + 2) = Z ∧ sA (base + 3) = k ∧ sA (base + 11) = rg rOff + P + Z ∧
      sA (base + 14) = x.length ∧ sA (base + 18) = 2 ∧ sA (base + 20) = 1 ∧ sA (base + 21) = 2 * k + 2 ∧
      sA base = (if 1 ≤ Z ∧ 2 ≤ k ∧ P = 2 ^ (k + 2) ∧ 2 * k + 2 ≤ rest.length then 1 else 0) := by
  intro slice P Z rest k
  have hx_ltB : 2 * x.length + 2 < B := by
    have : (x.length + 2) ^ 3 ≤ B := hB; nlinarith [Nat.zero_le (x.length * x.length)]
  have hB8 : 8 ≤ B := (by decide : 8 ≤ (0 + 2) ^ 3).trans (le_trans (Nat.pow_le_pow_left (by omega) 3) hB)
  have ⟨hB0, hB2, hB3⟩ : 0 < B ∧ 2 ≤ B ∧ 3 ≤ B := (by omega); have hP_le : rg rOff + P ≤ x.length := by
    have := countLeadingOnes_le_len slice; dsimp [P, slice] at this ⊢; rw [List.length_drop] at this; omega
  have hPZ_le : rg rOff + P + Z ≤ x.length := by
    have := countLeadingZeros_le_len (slice.drop P)
    dsimp [Z, slice] at this ⊢; rw [List.length_drop, List.length_drop] at this; omega
  have hk_le : rg rOff + P + Z + k ≤ x.length := by
    have := countLeadingOnes_le_len rest
    dsimp [k, rest, slice] at this ⊢; rw [List.length_drop, List.length_drop] at this; omega
  have hrest_len : rest.length = x.length - (rg rOff + P + Z) := by
    dsimp [rest, slice]; rw [List.length_drop, List.length_drop]; omega
  let ss0 : List LSStmt := [.setConst base 0, .setConst (base + 20) 1, .setConst (base + 18) 2, .setLen (base + 14)]
  let s4 := lsRunList r B x rg ss0; have hA0 := lsRunList_step ss0 (r := r) (B := B) (x := x) (by simp [ss0]) rg
  have hs4_lt : ∀ j < base, s4 j = rg j := fun j _ => by dsimp [s4, ss0]; lsrun_tac
  have hs4_v : s4 base = 0 ∧ s4 (base + 20) = 1 ∧ s4 (base + 18) = 2 ∧ s4 (base + 14) = x.length := by
    dsimp [s4, ss0]; lsrun_tac
    exact ⟨Nat.zero_mod _, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)⟩
  obtain ⟨s5, hC1, hs5_p, hs5_pr⟩ := stmtCountLeading_spec (wantBit := true) (base := base + 23) (rOff := rOff)
    (rLim := base + 14) (rOut := base + 1) (r := r) (B := B) (x := x) (rg := s4) (by omega) (by omega) (by omega)
    (by omega) (by omega) (hA0.validRegs hB0 hvr) hB2 (by rw [hs4_lt rOff hOf, hs4_v.2.2.2]; exact hLe)
  have hs5_p' : s5 (base + 1) = P := by rw [hs5_p, hs4_lt rOff hOf, hs4_v.2.2.2, countLeadingWant_true_eq x _ hLe]
  let s6 := updateReg r B s5 (base + 21) (s5 rOff + s5 (base + 1)); have hs6_t : s6 (base + 21) = rg rOff + P := by
    dsimp [s6]; rw [updateReg_same (by omega), hs5_pr rOff (by omega) (by omega),
      hs4_lt rOff hOf, hs5_p', Nat.mod_eq_of_lt (by omega)]
  have hs6_n : s6 (base + 14) = x.length := by
    dsimp [s6]; rw [updateReg_ne (by omega), hs5_pr _ (by omega) (by omega), hs4_v.2.2.2]
  have hvr6 := validRegs_updateReg hB0 (hC1.validRegs hB0 (hA0.validRegs hB0 hvr)) (base + 21) (s5 rOff + s5 (base + 1))
  obtain ⟨s7, hC2, hs7_z, hs7_pr⟩ := stmtCountLeading_spec (wantBit := false) (base := base + 23) (rOff := base + 21)
    (rLim := base + 14) (rOut := base + 2) (r := r) (B := B) (x := x) (rg := s6) (by omega) (by omega) (by omega)
    (by omega) (by omega) hvr6 hB2 (by rw [hs6_t, hs6_n]; exact hP_le)
  have hs7_z' : s7 (base + 2) = Z := by
    rw [hs7_z, hs6_t, hs6_n, countLeadingWant_false_eq x (rg rOff + P) hP_le]; dsimp [Z, slice]; rw [List.drop_drop]
  let s8 := updateReg r B s7 (base + 11) (s7 (base + 21) + s7 (base + 2))
  have hs8_pz : s8 (base + 11) = rg rOff + P + Z := by
    dsimp [s8]; rw [updateReg_same (by omega), hs7_pr _ (by omega) (by omega),
      hs6_t, hs7_z', Nat.mod_eq_of_lt (by omega)]
  have hs8_n : s8 (base + 14) = x.length := by
    dsimp [s8]; rw [updateReg_ne (by omega), hs7_pr _ (by omega) (by omega), hs6_n]
  have hvr8 := validRegs_updateReg hB0 (hC2.validRegs hB0 hvr6) (base + 11) (s7 (base + 21) + s7 (base + 2))
  obtain ⟨s9, hC3, hs9_k, hs9_pr⟩ := stmtCountLeading_spec (wantBit := true) (base := base + 23) (rOff := base + 11)
    (rLim := base + 14) (rOut := base + 3) (r := r) (B := B) (x := x) (rg := s8) (by omega) (by omega) (by omega)
    (by omega) (by omega) hvr8 hB2 (by rw [hs8_pz, hs8_n]; exact hPZ_le)
  have hs9_s4 : ∀ j, (j < base ∨ j = base ∨ j = base + 14 ∨ j = base + 18 ∨ j = base + 20) → s9 j = s4 j :=
    fun j _ => by
      rw [hs9_pr j (by omega) (by omega)]; dsimp [s8]; rw [updateReg_ne (by omega), hs7_pr j (by omega) (by omega)]
      dsimp [s6]; rw [updateReg_ne (by omega), hs5_pr j (by omega) (by omega)]
  have hs9_v : s9 (base + 1) = P ∧ s9 (base + 2) = Z ∧ s9 (base + 11) = rg rOff + P + Z ∧ s9 (base + 3) = k :=
    ⟨by rw [hs9_pr _ (by omega) (by omega)]; dsimp [s8]; rw [updateReg_ne (by omega), hs7_pr _ (by omega) (by omega)]
        dsimp [s6]; rw [updateReg_ne (by omega), hs5_p'],
     by rw [hs9_pr _ (by omega) (by omega)]; dsimp [s8]; rw [updateReg_ne (by omega), hs7_z'],
     by rw [hs9_pr _ (by omega) (by omega), hs8_pz],
     by rw [hs9_k, hs8_pz, hs8_n, countLeadingWant_true_eq x _ hPZ_le]; dsimp [k, rest, slice]
        rw [List.drop_drop, show rg rOff + (P + Z) = rg rOff + P + Z by omega]⟩
  let ss1 : List LSStmt := [.copy (base + 19) (base + 3), .inc (base + 19), .inc (base + 19)]
  let s12 := lsRunList r B x s9 ss1; have hA1 := lsRunList_step ss1 (r := r) (B := B) (x := x) (by simp [ss1]) s9
  have hs12_k2 : s12 (base + 19) = k + 2 := by
    dsimp [s12, ss1]; lsrun_tac; rw [hs9_v.2.2.2]
    simp only [Nat.mod_eq_of_lt (by omega : k < B), Nat.mod_eq_of_lt (by omega : k + 1 < B),
      Nat.mod_eq_of_lt (by omega : k + 2 < B)]
  have hs12_pr : ∀ j, j ≠ base + 19 → s12 j = s9 j := fun j _ => by dsimp [s12, ss1]; lsrun_tac
  have hvr12 := hA1.validRegs hB0 (hC3.validRegs hB0 hvr8)
  obtain ⟨s13, hP2, hs13_p2, hs13_pr⟩ := stmtPow2LeCap_spec (base := base + 23) (rExp := base + 19) (rCap := base + 1)
    (rOut := base + 13) (r := r) (B := B) (x := x) (rg := s12) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) hvr12 (by rw [hs12_pr _ (by omega), hs9_v.1]; omega) hB3
  obtain ⟨s14, hSubLen, hs14_len, hs14_pr⟩ := stmtSubLenFrom_spec (r := r) (B := B) (rI := base + 21)
    (rOff := base + 11) (rOut := base + 15) (x := x) (rg := s13) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (hP2.validRegs hB0 hvr12) (by omega)
    (by rw [hs13_pr _ (by omega) (by omega), hs12_pr _ (by omega), hs9_v.2.2.1]; exact hPZ_le)
  let ss2 : List LSStmt := [.mul (base + 21) (base + 3) (base + 18), .inc (base + 21), .inc (base + 21)]
  let s17 := lsRunList r B x s14 ss2; have hA2 := lsRunList_step ss2 (r := r) (B := B) (x := x) (by simp [ss2]) s14
  have hs14_kt : s14 (base + 3) = k ∧ s14 (base + 18) = 2 :=
    ⟨by rw [hs14_pr _ (by omega) (by omega), hs13_pr _ (by omega) (by omega), hs12_pr _ (by omega), hs9_v.2.2.2],
     by rw [hs14_pr _ (by omega) (by omega), hs13_pr _ (by omega) (by omega),
       hs12_pr _ (by omega), hs9_s4 _ (by omega), hs4_v.2.2.1]⟩
  have hs17_t : s17 (base + 21) = 2 * k + 2 := by
    dsimp [s17, ss2]; lsrun_tac; rw [hs14_kt.1, hs14_kt.2, Nat.mul_comm, Nat.mod_eq_of_lt (by omega : 2 * k < B),
      Nat.mod_eq_of_lt (by omega : 2 * k + 1 < B), Nat.mod_eq_of_lt (by omega : 2 * k + 2 < B)]
  have hs17_pr : ∀ j, j ≠ base + 21 → s17 j = s14 j := fun j _ => by dsimp [s17, ss2]; lsrun_tac
  have hs17_eq9 : ∀ j, (j < base ∨ j = base ∨ j = base + 1 ∨ j = base + 2 ∨ j = base + 11 ∨
      j = base + 14 ∨ j = base + 20) → s17 j = s9 j := fun j _ => by
    rw [hs17_pr j (by omega), hs14_pr j (by omega) (by omega), hs13_pr j (by omega) (by omega), hs12_pr j (by omega)]
  have hPre := lsBigStep_seqList_append' ss0 (stmtCountLeading true (base + 23) rOff (base + 14) (base + 1) ::
    .add (base + 21) rOff (base + 1) :: stmtCountLeading false (base + 23) (base + 21) (base + 14) (base + 2) ::
    .add (base + 11) (base + 21) (base + 2) :: stmtCountLeading true (base + 23) (base + 11) (base + 14) (base + 3) ::
    (ss1 ++ stmtPow2LeCap (base + 23) (base + 19) (base + 1) (base + 13) ::
      stmtSubLenFrom (base + 21) (base + 11) (base + 15) :: ss2))
    (by simp [ss0]) (by simp) hA0 (.seq hC1 (.seq (.add _ _ _ s5) (.seq hC2 (.seq (.add _ _ _ s7) (.seq hC3
      (lsBigStep_seqList_append' ss1 (stmtPow2LeCap (base + 23) (base + 19) (base + 1) (base + 13) ::
        stmtSubLenFrom (base + 21) (base + 11) (base + 15) :: ss2)
        (by simp [ss1]) (by simp) hA1 (.seq hP2 (.seq hSubLen hA2))))))))
  have hvr17 := hA2.validRegs hB0 (hSubLen.validRegs hB0 (hP2.validRegs hB0 hvr12))
  have hs17_v : s17 (base + 2) = Z ∧ s17 (base + 20) = 1 ∧ s17 (base + 3) = k ∧ s17 (base + 18) = 2 ∧
      s17 (base + 1) = P ∧ s17 (base + 15) = rest.length ∧
      s17 (base + 13) = (if 2 ^ (k + 2) ≤ P then 2 ^ (k + 2) else 0) ∧ s17 base = 0 :=
    ⟨(hs17_eq9 _ (by omega)).trans hs9_v.2.1, (hs17_eq9 _ (by omega)).trans ((hs9_s4 _ (by omega)).trans hs4_v.2.1),
     (hs17_pr _ (by omega)).trans hs14_kt.1, (hs17_pr _ (by omega)).trans hs14_kt.2,
     (hs17_eq9 _ (by omega)).trans hs9_v.1,
     by rw [hs17_pr _ (by omega), hs14_len, hs13_pr _ (by omega) (by omega),
       hs12_pr _ (by omega), hs9_v.2.2.1, hrest_len],
     by rw [hs17_pr _ (by omega), hs14_pr _ (by omega) (by omega), hs13_p2, hs12_k2, hs12_pr _ (by omega), hs9_v.1],
     (hs17_eq9 _ (by omega)).trans ((hs9_s4 _ (by omega)).trans hs4_v.1)⟩
  obtain ⟨sA, hIf, hvrA, hprA, hokA⟩ : ∃ sA, LSBigStep r B x (.ifLt (base + 2) (base + 20) .skip
      (.ifLt (base + 3) (base + 18) .skip (.ifLt (base + 13) (base + 20) .skip
        (.ifEq (base + 13) (base + 1) (.ifLt (base + 15) (base + 21) .skip (.setConst base 1)) .skip)))) s17 sA ∧
      ValidRegs B r sA ∧ (∀ j, j ≠ base → sA j = s17 j) ∧
      sA base = (if 1 ≤ Z ∧ 2 ≤ k ∧ P = 2 ^ (k + 2) ∧ 2 * k + 2 ≤ rest.length then 1 else 0) := by
    let P_A := 1 ≤ Z ∧ 2 ≤ k ∧ P = 2 ^ (k + 2) ∧ 2 * k + 2 ≤ rest.length
    have h0 {s : LSStmt} (hI : LSBigStep r B x s s17 s17) (hF : ¬P_A) :
        ∃ sA, LSBigStep r B x s s17 sA ∧ ValidRegs B r sA ∧ (∀ j, j ≠ base → sA j = s17 j) ∧
          sA base = (if P_A then 1 else 0) :=
      ⟨s17, hI, hvr17, fun _ _ => rfl, by rw [hs17_v.2.2.2.2.2.2.2, ite_eq_right_of_eq_false _ _ (eq_false hF)]⟩
    by_cases h1 : s17 (base + 2) < s17 (base + 20)
    · exact h0 (.ifLtTrue h1 (.skip s17)) (by rw [hs17_v.1, hs17_v.2.1] at h1; omega)
    by_cases h2 : s17 (base + 3) < s17 (base + 18)
    · exact h0 (.ifLtFalse h1 (.ifLtTrue h2 (.skip s17))) (by rw [hs17_v.2.2.1, hs17_v.2.2.2.1] at h2; omega)
    by_cases h2b : s17 (base + 13) < s17 (base + 20)
    · exact h0 (.ifLtFalse h1 (.ifLtFalse h2 (.ifLtTrue h2b (.skip s17)))) fun h => by
        rw [hs17_v.2.2.2.2.2.2.1, hs17_v.2.1, h.2.2.1, ite_eq_left_of_eq_true _ _ (eq_true le_rfl)] at h2b
        have := Nat.one_le_two_pow (n := k + 2); omega
    have hPowPos : 1 ≤ s17 (base + 13) := by rw [hs17_v.2.1] at h2b; omega
    by_cases h3 : s17 (base + 13) = s17 (base + 1)
    · have hPeq : P = 2 ^ (k + 2) := by
        rw [hs17_v.2.2.2.2.2.2.1] at hPowPos
        rw [hs17_v.2.2.2.2.2.2.1, hs17_v.2.2.2.2.1] at h3; split_ifs at h3 hPowPos; exact h3.symm; omega
      by_cases h4 : s17 (base + 15) < s17 (base + 21)
      · exact h0 (.ifLtFalse h1 (.ifLtFalse h2 (.ifLtFalse h2b (.ifEqTrue h3 (.ifLtTrue h4 (.skip s17))))))
          (by rw [hs17_v.2.2.2.2.2.1, hs17_t] at h4; omega)
      · exact ⟨updateReg r B s17 base 1,
          .ifLtFalse h1 (.ifLtFalse h2 (.ifLtFalse h2b (.ifEqTrue h3 (.ifLtFalse h4 (.setConst _ 1 s17))))),
          validRegs_updateReg hB0 hvr17 _ _, fun _ hj => updateReg_ne hj s17, by
            rw [updateReg_same (by omega), Nat.mod_eq_of_lt hB2, ite_eq_left_of_eq_true _ _ (eq_true
              ⟨by rw [hs17_v.1, hs17_v.2.1] at h1; omega, by rw [hs17_v.2.2.1, hs17_v.2.2.2.1] at h2; omega, hPeq,
               by rw [hs17_v.2.2.2.2.2.1, hs17_t] at h4; omega⟩)]⟩
    · exact h0 (.ifLtFalse h1 (.ifLtFalse h2 (.ifLtFalse h2b (.ifEqFalse h3 (.skip s17))))) fun h => h3 (by
        rw [hs17_v.2.2.2.2.2.2.1, hs17_v.2.2.2.2.1, h.2.2.1, ite_eq_left_of_eq_true _ _ (eq_true le_rfl)])
  let g {j} (hj : j ≠ base) := hprA j hj
  exact ⟨sA, lsBigStep_seqList_append' _ [_] (by simp) (by simp) hPre hIf, hvrA,
    fun j hj => (g (by omega)).trans ((hs17_eq9 j (Or.inl hj)).trans ((hs9_s4 j (Or.inl hj)).trans (hs4_lt j hj))),
    (g (by omega)).trans hs17_v.2.2.2.2.1, (g (by omega)).trans hs17_v.1, (g (by omega)).trans hs17_v.2.2.1,
    (g (by omega)).trans ((hs17_eq9 _ (by omega)).trans hs9_v.2.2.1),
    (g (by omega)).trans ((hs17_eq9 _ (by omega)).trans ((hs9_s4 _ (by omega)).trans hs4_v.2.2.2)),
    (g (by omega)).trans hs17_v.2.2.2.1, (g (by omega)).trans hs17_v.2.1, (g (by omega)).trans hs17_t, hokA⟩
private def stmtDecodeStageB (base : Nat) : LSStmt :=
  .ifEq base (base + 20) (stmtSeqList
    [ .setConst base 0, .copy (base + 17) (base + 3), .inc (base + 17), .add (base + 16) (base + 11) (base + 17),
      stmtBitsToNat (base + 23) (base + 16) (base + 17) (base + 6),
      stmtPowReg (base + 23) (base + 18) (base + 3) (base + 4),
      .add (base + 5) (base + 4) (base + 4), .add (base + 12) (base + 11) (base + 21),
      stmtCountLeading true (base + 23) (base + 12) (base + 14) (base + 7),
      .add (base + 8) (base + 12) (base + 7), .inc (base + 8),
      .mul (base + 21) (base + 18) (base + 7), .mul (base + 22) (base + 21) (base + 3),
      .add (base + 9) (base + 8) (base + 22),
      .ifLt (base + 6) (base + 4) .skip (.ifLt (base + 6) (base + 5) (.ifLt (base + 7) (base + 20) .skip
        (.ifLt (base + 14) (base + 9) .skip
          (.seq (stmtSubLenFrom (base + 21) (base + 9) (base + 10)) (.setConst base 1)))) .skip) ]) .skip
private theorem stmtDecodeStageB_valid (base r : Nat) (hr : base + 28 ≤ r) :
    (stmtDecodeStageB base).valid r base = true := by
  have hbn := stmtBitsToNat_valid_above (base := base + 23) (rOff := base + 16) (rLen := base + 17) (rOut := base + 6)
    (r := r) (minB := base) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hpr := stmtPowReg_valid_above (base := base + 23) (rBase := base + 18) (rExp := base + 3) (rOut := base + 4)
    (r := r) (minB := base) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hc4 := stmtCountLeading_valid_above (wantBit := true) (base := base + 23) (rOff := base + 12)
    (rLim := base + 14) (rOut := base + 7) (r := r) (minB := base)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hsl := stmtSubLenFrom_valid_above (r := r) (minB := base) (rI := base + 21) (rOff := base + 9)
    (rOut := base + 10) (by omega) (by omega) (by omega) (by omega) (by omega)
  dsimp only [stmtDecodeStageB]; simp only [LSStmt.valid, Bool.and_eq_true, decide_eq_true_eq, Bool.and_true]
  refine ⟨⟨by omega, by omega⟩, stmtSeqList_valid _ fun s hs => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | exact hbn | exact hpr | exact hc4 | (simp [LSStmt.valid, hsl]; omega)
private theorem stmtDecodeStageB_spec {rOff base r B : Nat} {x : Word} {rg : Nat → Nat}
    (hr : base + 28 ≤ r) (hvr : ValidRegs B r rg) (hB : lsRegBound 3 x.length ≤ B)
    (hPZ_le : rg (base + 11) ≤ x.length) (h1 : rg (base + 20) = 1) (h2 : rg (base + 18) = 2)
    (hN : rg (base + 14) = x.length) (hK : rg (base + 3) = countLeadingOnes (x.drop (rg (base + 11))))
    (hTmp : rg (base + 21) = 2 * rg (base + 3) + 2)
    (hPow : rg base = 1 → 2 ≤ rg (base + 3) ∧ rg (base + 1) = 2 ^ (rg (base + 3) + 2) ∧
      rg rOff + rg (base + 1) + countLeadingZeros ((x.drop (rg rOff)).drop (rg (base + 1))) = rg (base + 11) ∧
      2 * rg (base + 3) + 2 ≤ (x.drop (rg (base + 11))).length) :
    let pz := rg (base + 11); let rest := x.drop pz; let k := countLeadingOnes rest
    let f := bitsToNat ((rest.drop (k + 1)).take (k + 1)); let rr := countLeadingOnes (rest.drop (2 * k + 2))
    let xOff := (2 * rr + 2) * k + rr + 3
    ∃ sB, LSBigStep r B x (stmtDecodeStageB base) rg sB ∧ ValidRegs B r sB ∧ (∀ j < base, sB j = rg j) ∧
      (rg base ≠ 1 → sB base = rg base) ∧ (rg base = 1 → sB (base + 3) = k ∧ sB (base + 4) = 2 ^ k ∧
        sB (base + 5) = 2 ^ (k + 1) ∧ sB (base + 6) = f ∧ sB (base + 7) = rr ∧ sB (base + 8) = pz + 2 * k + rr + 3 ∧
        sB (base + 9) = pz + xOff ∧
        sB base = (if 2 ^ k ≤ f ∧ f < 2 ^ (k + 1) ∧ 1 ≤ rr ∧ xOff ≤ rest.length then 1 else 0) ∧
        (sB base = 1 → sB (base + 10) = x.length - (pz + xOff))) := by
  intro pz rest k f rr xOff
  have hB8 : 8 ≤ B := (by decide : 8 ≤ (0 + 2) ^ 3).trans (le_trans (Nat.pow_le_pow_left (by omega) 3) hB)
  have ⟨hB0, hB2, hB3⟩ : 0 < B ∧ 2 ≤ B ∧ 3 ≤ B := by omega
  have hX_poly (a b c : Nat) (ha : a ≤ x.length) (hb : b ≤ x.length) (hc : c ≤ x.length) :
      a + b * (2 * c + 2) + c + 3 < B := by
    have : (x.length + 2) ^ 3 ≤ B := hB; nlinarith [Nat.zero_le (x.length * x.length)]
  have hx_ltB : x.length < B := by have := hX_poly x.length 0 0 le_rfl (by omega) (by omega); omega
  by_cases hOk1 : rg base = 1
  · obtain ⟨hk2, hPeq, _, hlen2⟩ := hPow hOk1; have hk2' : 2 ≤ k := by rwa [hK] at hk2
    have hrest_len : rest.length = x.length - pz := by dsimp [rest, pz]; rw [List.length_drop]
    have hk_le : pz + k ≤ x.length := by
      have := countLeadingOnes_le_len rest; dsimp [k, rest, pz] at this ⊢; rw [List.length_drop] at this; omega
    have hPow2_ltX : 2 ^ (k + 1) < x.length := by
      have := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : k + 1 < k + 2)
      have hPeq' : rg (base + 1) = 2 ^ (k + 2) := (by rwa [hK] at hPeq); have := (hvr (base + 1)).1 (by omega); omega
    have hx1 : 1 ≤ x.length := Nat.le_of_lt (lt_of_le_of_lt Nat.one_le_two_pow hPow2_ltX)
    have hpz_k_ltB : pz + (k + 1) + (k + 1) < B := by have := hX_poly pz 1 k hPZ_le hx1 (by omega); omega
    let ssB0 : List LSStmt :=
      [.setConst base 0, .copy (base + 17) (base + 3), .inc (base + 17), .add (base + 16) (base + 11) (base + 17)]
    let b3 := lsRunList r B x rg ssB0
    have hB0Step := lsRunList_step ssB0 (r := r) (B := B) (x := x) (by simp [ssB0]) rg
    have hb3_pr : ∀ j, j ≠ base → j ≠ base + 17 → j ≠ base + 16 → b3 j = rg j :=
      fun j _ _ _ => by dsimp [b3, ssB0]; lsrun_tac
    have hTmp' : rg (base + 21) = 2 * k + 2 := by rw [hTmp, hK]
    have hb3_vals : b3 (base + 17) = k + 1 ∧ b3 (base + 16) = pz + (k + 1) := by
      dsimp [b3, ssB0]; lsrun_tac; rw [hK, Nat.mod_eq_of_lt (by omega : k < B), Nat.mod_eq_of_lt (by omega : k + 1 < B)]
      exact ⟨rfl, Nat.mod_eq_of_lt (by omega : pz + (k + 1) < B)⟩
    have hvr_b3 := hB0Step.validRegs hB0 hvr
    obtain ⟨b4, hBN, hb4_f, hb4_pr⟩ := stmtBitsToNat_spec (base := base + 23) (rOff := base + 16) (rLen := base + 17)
      (rOut := base + 6) (r := r) (B := B) (x := x) (rg := b3) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) hvr_b3 hB3 (by rw [hb3_vals.2, hb3_vals.1]; exact hpz_k_ltB)
      (by rw [hb3_vals.1]; exact Nat.le_of_lt (lt_trans hPow2_ltX hx_ltB))
    obtain ⟨b5, hPR, hb5_p, hb5_pr⟩ := stmtPowReg_spec (base := base + 23) (rBase := base + 18) (rExp := base + 3)
      (rOut := base + 4) (r := r) (B := B) (x := x) (rg := b4) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (hBN.validRegs hB0 hvr_b3) hB2 fun e he => by
        rw [hb4_pr _ (by omega) (by omega), hb3_pr _ (by omega) (by omega) (by omega), hK] at he
        rw [hb4_pr _ (by omega) (by omega), hb3_pr _ (by omega) (by omega) (by omega), h2]
        exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 1 ≤ 2) he)
          (lt_trans (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : k < k + 1)) (by omega))
    let ssB1 : List LSStmt := [.add (base + 5) (base + 4) (base + 4), .add (base + 12) (base + 11) (base + 21)]
    let b7 := lsRunList r B x b5 ssB1
    have hB1Step := lsRunList_step ssB1 (r := r) (B := B) (x := x) (by simp [ssB1]) b5
    have hb5_eq : ∀ j, (j < base ∨ j = base + 11 ∨ j = base + 21 ∨ j = base + 3 ∨ j = base + 14 ∨
        j = base + 18 ∨ j = base + 20) → b5 j = rg j := fun j _ => by
      rw [hb5_pr j (by omega) (by omega), hb4_pr j (by omega) (by omega), hb3_pr j (by omega) (by omega) (by omega)]
    have hb5_p' : b5 (base + 4) = 2 ^ k := by
      rw [hb5_p, hb4_pr _ (by omega) (by omega), hb3_pr _ (by omega) (by omega) (by omega), h2,
        hb4_pr _ (by omega) (by omega), hb3_pr _ (by omega) (by omega) (by omega), hK]
    have h2k2_le : pz + (2 * k + 2) ≤ x.length := by
      dsimp only [rest, pz] at hrest_len; have : rg (base + 3) = k := hK; rw [this] at hlen2; omega
    have hb7_p1 : b7 (base + 5) = 2 ^ (k + 1) := by
      dsimp [b7, ssB1]; lsrun_tac
      rw [hb5_p', ← Nat.mul_two, ← Nat.pow_succ, Nat.mod_eq_of_lt (lt_trans hPow2_ltX hx_ltB)]
    have hb7_vals : b7 (base + 12) = pz + (2 * k + 2) ∧ b7 (base + 14) = x.length := by
      dsimp [b7, ssB1]; lsrun_tac; exact ⟨by rw [hb5_eq _ (by omega), hb5_eq _ (by omega), hTmp',
        Nat.mod_eq_of_lt (lt_of_le_of_lt h2k2_le hx_ltB)], by rw [hb5_eq _ (by omega), hN]⟩
    obtain ⟨b8, hC4, hb8_r, hb8_pr⟩ := stmtCountLeading_spec (wantBit := true) (base := base + 23) (rOff := base + 12)
      (rLim := base + 14) (rOut := base + 7) (r := r) (B := B) (x := x) (rg := b7) (by omega) (by omega) (by omega)
      (by omega) (by omega) (hB1Step.validRegs hB0 (hPR.validRegs hB0 (hBN.validRegs hB0 hvr_b3))) hB2
      (by rw [hb7_vals.1, hb7_vals.2]; exact h2k2_le)
    have hb8_base : ∀ j, (j < base ∨ j = base + 3 ∨ j = base + 14 ∨ j = base + 18 ∨ j = base + 20) → b8 j = rg j :=
      fun j _ => by rw [hb8_pr j (by omega) (by omega)]; dsimp [b7, ssB1]; lsrun_tac; exact hb5_eq j (by omega)
    have hrr_le : pz + (2 * k + 2) + rr ≤ x.length := by
      have := countLeadingOnes_le_len (rest.drop (2 * k + 2))
      dsimp [rr] at this ⊢; rw [List.length_drop, hrest_len] at this; omega
    have hB_xoff : pz + xOff < B := by
      have := hX_poly pz (rr + 1) k hPZ_le (by omega) (by omega)
      have : (2 * rr + 2) * k = 2 * rr * k + 2 * k := by ring
      have : (rr + 1) * (2 * k + 2) = 2 * rr * k + 2 * rr + 2 * k + 2 := (by ring); dsimp [xOff]; omega
    let ssB2 : List LSStmt := [.add (base + 8) (base + 12) (base + 7), .inc (base + 8),
      .mul (base + 21) (base + 18) (base + 7), .mul (base + 22) (base + 21) (base + 3),
      .add (base + 9) (base + 8) (base + 22)]
    let b13 := lsRunList r B x b8 ssB2
    have hB2Step := lsRunList_step ssB2 (r := r) (B := B) (x := x) (by simp [ssB2]) b8
    have hb8_r' : b8 (base + 7) = rr := by
      rw [hb8_r, hb7_vals.1, hb7_vals.2, countLeadingWant_true_eq x _ h2k2_le]
      dsimp [rr, rest, pz]; rw [List.drop_drop]
    have hB_xoff' : pz + (2 * rr + 2) * k + rr + 3 < B := by dsimp [xOff] at hB_xoff; omega
    have hMul : (2 * rr + 2) * k = 2 * rr * k + 2 * k := by ring
    have h2rrk_le : 2 * rr * k ≤ (2 * rr + 2) * k := by rw [hMul]; omega
    have h2rr_le : 2 * rr ≤ 2 * rr * k := (Nat.mul_one _).symm.trans_le (Nat.mul_le_mul_left _ (by omega : 1 ≤ k))
    have hb13_body : b13 (base + 8) = pz + 2 * k + rr + 3 := by
      dsimp [b13, ssB2]; lsrun_tac; rw [hb8_pr _ (by omega) (by omega), hb7_vals.1, hb8_r',
        Nat.mod_eq_of_lt (by omega : pz + (2 * k + 2) + rr < B),
        Nat.mod_eq_of_lt (by omega : pz + (2 * k + 2) + rr + 1 < B)]; omega
    have hb13_xoff : b13 (base + 9) = pz + xOff := by
      dsimp [b13, ssB2]; lsrun_tac; rw [hb8_pr _ (by omega) (by omega), hb7_vals.1, hb8_r',
        (hb8_base _ (by omega)).trans h2, (hb8_base _ (by omega)).trans hK,
        Nat.mod_eq_of_lt (by omega : pz + (2 * k + 2) + rr < B),
        Nat.mod_eq_of_lt (by omega : pz + (2 * k + 2) + rr + 1 < B),
        Nat.mod_eq_of_lt (by omega : 2 * rr < B), Nat.mod_eq_of_lt (by omega : 2 * rr * k < B),
        Nat.mod_eq_of_lt (by omega : pz + (2 * k + 2) + rr + 1 + 2 * rr * k < B)]
      dsimp [xOff]; omega
    have hb13_pr : ∀ j, j ≠ base + 8 → j ≠ base + 21 → j ≠ base + 22 → j ≠ base + 9 → b13 j = b8 j :=
      fun j _ _ _ _ => by dsimp [b13, ssB2]; lsrun_tac
    have hPreB := lsBigStep_seqList_append' ssB0 (stmtBitsToNat (base + 23) (base + 16) (base + 17) (base + 6) ::
        stmtPowReg (base + 23) (base + 18) (base + 3) (base + 4) ::
          (ssB1 ++ stmtCountLeading true (base + 23) (base + 12) (base + 14) (base + 7) :: ssB2))
        (by simp [ssB0]) (by simp) hB0Step (.seq hBN (.seq hPR (lsBigStep_seqList_append' ssB1
        (stmtCountLeading true (base + 23) (base + 12) (base + 14) (base + 7) :: ssB2)
        (by simp [ssB1]) (by simp) hB1Step (.seq hC4 hB2Step))))
    have hvr13 := hPreB.validRegs hB0 hvr
    have hb13_keep : ∀ j, (j < base ∨ j = base + 3 ∨ j = base + 14 ∨ j = base + 18 ∨ j = base + 20) → b13 j = rg j :=
      fun j hj => (hb13_pr j (by omega) (by omega) (by omega) (by omega)).trans (hb8_base j hj)
    have hb13_vals : b13 (base + 6) = f ∧ b13 (base + 4) = 2 ^ k ∧ b13 (base + 5) = 2 ^ (k + 1) ∧ b13 base = 0 ∧
        b13 (base + 7) = rr ∧ b13 (base + 20) = 1 ∧ b13 (base + 14) = x.length :=
      ⟨by rw [hb13_pr _ (by omega) (by omega) (by omega) (by omega), hb8_pr _ (by omega) (by omega)]; dsimp [b7, ssB1]
          lsrun_tac; rw [hb5_pr _ (by omega) (by omega), hb4_f, hb3_vals.2, hb3_vals.1]
          dsimp [f, rest, pz]; rw [List.drop_drop],
       by rw [hb13_pr _ (by omega) (by omega) (by omega) (by omega), hb8_pr _ (by omega) (by omega)]
          dsimp [b7, ssB1]; lsrun_tac; exact hb5_p',
       by rw [hb13_pr _ (by omega) (by omega) (by omega) (by omega), hb8_pr _ (by omega) (by omega)]; exact hb7_p1,
       by rw [hb13_pr _ (by omega) (by omega) (by omega) (by omega), hb8_pr _ (by omega) (by omega)]; dsimp [b7, ssB1]
          lsrun_tac; rw [hb5_pr _ (by omega) (by omega), hb4_pr _ (by omega) (by omega)]
          dsimp [b3, ssB0]; lsrun_tac; exact Nat.zero_mod B,
       (hb13_pr _ (by omega) (by omega) (by omega) (by omega)).trans hb8_r',
       (hb13_keep _ (by simp)).trans h1, (hb13_keep _ (by simp)).trans hN⟩
    have hb13_lt : ∀ j < base, b13 j = rg j := fun j hj => hb13_keep j (Or.inl hj)
    obtain ⟨sB, hIf, hvrB, hltB, hpB, hokB, hxlenB⟩ : ∃ sB, LSBigStep r B x (.ifLt (base + 6) (base + 4) .skip
          (.ifLt (base + 6) (base + 5) (.ifLt (base + 7) (base + 20) .skip (.ifLt (base + 14) (base + 9) .skip
            (.seq (stmtSubLenFrom (base + 21) (base + 9) (base + 10)) (.setConst base 1)))) .skip)) b13 sB ∧
        ValidRegs B r sB ∧ (∀ j < base, sB j = rg j) ∧
        (∀ j ∈ [base + 3, base + 4, base + 5, base + 6, base + 7, base + 8, base + 9], sB j = b13 j) ∧
        sB base = (if 2 ^ k ≤ f ∧ f < 2 ^ (k + 1) ∧ 1 ≤ rr ∧ xOff ≤ rest.length then 1 else 0) ∧
        (sB base = 1 → sB (base + 10) = x.length - (pz + xOff)) := by
      have h0 {s : LSStmt} (hI : LSBigStep r B x s b13 b13)
          (hF : ¬(2 ^ k ≤ f ∧ f < 2 ^ (k + 1) ∧ 1 ≤ rr ∧ xOff ≤ rest.length)) :
          ∃ sB, LSBigStep r B x s b13 sB ∧ ValidRegs B r sB ∧ (∀ j < base, sB j = rg j) ∧
            (∀ j ∈ [base + 3, base + 4, base + 5, base + 6, base + 7, base + 8, base + 9], sB j = b13 j) ∧
            sB base = (if 2 ^ k ≤ f ∧ f < 2 ^ (k + 1) ∧ 1 ≤ rr ∧ xOff ≤ rest.length then 1 else 0) ∧
            (sB base = 1 → sB (base + 10) = x.length - (pz + xOff)) :=
        ⟨b13, hI, hvr13, hb13_lt, fun _ _ => rfl,
          by rw [hb13_vals.2.2.2.1, ite_eq_right_of_eq_false _ _ (eq_false hF)],
          fun h => by rw [hb13_vals.2.2.2.1] at h; cases h⟩
      by_cases hF1 : b13 (base + 6) < b13 (base + 4)
      · exact h0 (.ifLtTrue hF1 (.skip b13)) (by rw [hb13_vals.1, hb13_vals.2.1] at hF1; omega)
      have hf1 : 2 ^ k ≤ f := by rw [hb13_vals.1, hb13_vals.2.1] at hF1; omega
      by_cases hF2 : b13 (base + 6) < b13 (base + 5)
      · have hf2 : f < 2 ^ (k + 1) := by rwa [hb13_vals.1, hb13_vals.2.2.1] at hF2
        by_cases hR1 : b13 (base + 7) < b13 (base + 20)
        · exact h0 (.ifLtFalse hF1 (.ifLtTrue hF2 (.ifLtTrue hR1 (.skip b13))))
            (by rw [hb13_vals.2.2.2.2.1, hb13_vals.2.2.2.2.2.1] at hR1; omega)
        have hrr1 : 1 ≤ rr := by rw [hb13_vals.2.2.2.2.1, hb13_vals.2.2.2.2.2.1] at hR1; omega
        by_cases hXO : b13 (base + 14) < b13 (base + 9)
        · exact h0 (.ifLtFalse hF1 (.ifLtTrue hF2 (.ifLtFalse hR1 (.ifLtTrue hXO (.skip b13))))) fun h => by
            rw [hb13_vals.2.2.2.2.2.2, hb13_xoff] at hXO; have h4 := h.2.2.2; rw [hrest_len] at h4
            exact Nat.not_le_of_lt hXO ((Nat.add_le_add_left h4 pz).trans_eq (Nat.add_sub_of_le hPZ_le))
        have hX_le : pz + xOff ≤ x.length := by rw [hb13_vals.2.2.2.2.2.2, hb13_xoff] at hXO; omega
        have hxoff_le : xOff ≤ rest.length := by
          rw [hrest_len]; exact Nat.add_sub_cancel_left pz xOff ▸ Nat.sub_le_sub_right hX_le pz
        obtain ⟨b14, hSubX, hb14_xlen, hb14_pr⟩ := stmtSubLenFrom_spec (r := r) (B := B) (rI := base + 21)
          (rOff := base + 9) (rOut := base + 10) (x := x) (rg := b13) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) hvr13 hx_ltB (by rw [hb13_xoff]; exact hX_le)
        let b15 := updateReg r B b14 base 1
        have hb15_pr : ∀ j, j ≠ base → j ≠ base + 10 → j ≠ base + 21 → b15 j = b13 j :=
          fun j ha hb hc => by dsimp [b15]; rw [updateReg_ne ha, hb14_pr j hc hb]
        refine ⟨b15, .ifLtFalse hF1 (.ifLtTrue hF2 (.ifLtFalse hR1 (.ifLtFalse hXO (.seq hSubX (.setConst _ 1 b14))))),
          validRegs_updateReg hB0 (hSubX.validRegs hB0 hvr13) base 1,
          fun j hj => (hb15_pr j (by omega) (by omega) (by omega)).trans (hb13_lt j hj), fun j hj => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
            rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact hb15_pr _ (by omega) (by omega) (by omega),
          by dsimp [b15]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt (by omega : 1 < B),
            ite_eq_left_of_eq_true _ _ (eq_true ⟨hf1, hf2, hrr1, hxoff_le⟩)],
          fun _ => by dsimp [b15]; rw [updateReg_ne (by omega), hb14_xlen, hb13_xoff]⟩
      · exact h0 (.ifLtFalse hF1 (.ifLtFalse hF2 (.skip b13))) (by rw [hb13_vals.1, hb13_vals.2.2.1] at hF2; omega)
    exact ⟨sB, .ifEqTrue (by rw [hOk1, h1]) (lsBigStep_seqList_append' _ [_] (by simp) (by simp) hPreB hIf), hvrB,
      hltB, fun hne => absurd hOk1 hne, fun _ => ⟨(hpB _ (by simp)).trans ((hb13_keep _ (by simp)).trans hK),
        (hpB _ (by simp)).trans hb13_vals.2.1, (hpB _ (by simp)).trans hb13_vals.2.2.1,
        (hpB _ (by simp)).trans hb13_vals.1, (hpB _ (by simp)).trans hb13_vals.2.2.2.2.1,
        (hpB _ (by simp)).trans hb13_body, (hpB _ (by simp)).trans hb13_xoff, hokB, hxlenB⟩⟩
  · exact ⟨rg, .ifEqFalse (by rw [h1]; exact hOk1) (.skip rg),
      hvr, fun _ _ => rfl, fun _ => rfl, fun h => absurd h hOk1⟩

/-- `LSStmt` decoding the padded tuple-eval packet at suffix `x.drop (rg rOff)` (uses `28` scratch registers). -/
def stmtDecodePaddedSuffix (rOff base : Nat) : LSStmt := .seq (stmtDecodeStageA rOff base) (stmtDecodeStageB base)

/-- Generalized structural validity of `stmtDecodePaddedSuffix`. -/
theorem stmtDecodePaddedSuffix_valid_above {rOff base r minB : Nat}
    (hOf : rOff < base) (hmB : minB ≤ base) (hr : base + 28 ≤ r) :
    (stmtDecodePaddedSuffix rOff base).valid r minB = true := by
  dsimp only [stmtDecodePaddedSuffix, LSStmt.valid]
  rw [LSStmt.valid_mono le_rfl hmB _ (stmtDecodeStageA_valid rOff base r hOf hr),
    LSStmt.valid_mono le_rfl hmB _ (stmtDecodeStageB_valid base r hr)]; rfl

/-- Big-step specification of `stmtDecodePaddedSuffix`. -/
theorem stmtDecodePaddedSuffix_spec {rOff base r B : Nat} {x : Word} {rg : Nat → Nat}
    (hOf : rOff < base) (hr : base + 28 ≤ r) (hvr : ValidRegs B r rg) (hLe : rg rOff ≤ x.length)
    (hB : lsRegBound 3 x.length ≤ B) :
    let slice := x.drop (rg rOff)
    ∃ rg', LSBigStep r B x (stmtDecodePaddedSuffix rOff base) rg rg' ∧ ValidRegs B r rg' ∧ (∀ j < base, rg' j = rg j) ∧
      match decodePaddedPacket slice with
      | none => rg' base = 0
      | some (xv, k, f, rr, pairs, pow2k) => rg' base = 1 ∧ rg' (base + 3) = k ∧ rg' (base + 4) = pow2k ∧
          rg' (base + 5) = 2 ^ (k + 1) ∧ rg' (base + 6) = f ∧ rg' (base + 7) = rr ∧
          rg' (base + 8) + 2 * rr * k = rg' (base + 9) ∧ rg' (base + 9) ≤ x.length ∧
          rg' (base + 9) + rg' (base + 10) = x.length ∧ x.drop (rg' (base + 9)) = xv ∧ pairs.length = rr ∧
          ∀ j, j < rr → pairs.getD j (0, 0) = (bitsToNat ((x.drop (rg' (base + 8) + 2 * j * k)).take k),
            bitsToNat ((x.drop (rg' (base + 8) + (2 * j + 1) * k)).take k)) := by
  intro slice; let P := countLeadingOnes slice; let Z := countLeadingZeros (slice.drop P)
  let rest := slice.drop (P + Z); let k := countLeadingOnes rest
  let f := bitsToNat ((rest.drop (k + 1)).take (k + 1)); let rr := countLeadingOnes (rest.drop (2 * k + 2))
  let xOff := (2 * rr + 2) * k + rr + 3; have hP_le : rg rOff + P ≤ x.length := by
    have := countLeadingOnes_le_len slice; dsimp [P, slice] at this ⊢; rw [List.length_drop] at this; omega
  have hZ_le : rg rOff + P + Z ≤ x.length := by
    have := countLeadingZeros_le_len (slice.drop P); dsimp [Z, slice] at this ⊢
    rw [List.length_drop, List.length_drop] at this; omega
  have hPZ_sl : P + Z ≤ slice.length := by dsimp [slice]; rw [List.length_drop]; omega
  obtain ⟨sA, hStA, hvrA, hsA_lt, hsA_p, hsA_z, hsA_k, hsA_pz, hsA_n, hsA_2, hsA_1, hsA_tmp, hsA_ok⟩ :=
    stmtDecodeStageA_spec hOf hr hvr hLe hB
  have hrest_eq : x.drop (sA (base + 11)) = slice.drop (P + Z) := by
    rw [hsA_pz]; dsimp [slice, Z, P]; rw [List.drop_drop, List.drop_drop]; congr 1; omega
  obtain ⟨sB, hStB, hvrB, hsB_lt, hsB_ne1, hsB_eq1⟩ := stmtDecodeStageB_spec (rOff := rOff) hr hvrA hB
    (by rw [hsA_pz]; exact hZ_le) hsA_1 hsA_2 hsA_n (by rw [hrest_eq, hsA_k]) (by rw [hsA_tmp, hsA_k])
    (fun hok => by
      rw [hsA_ok] at hok; by_cases hc : 1 ≤ Z ∧ 2 ≤ k ∧ P = 2 ^ (k + 2) ∧ 2 * k + 2 ≤ rest.length
      · exact ⟨by rw [hsA_k]; exact hc.2.1, by rw [hsA_p, hsA_k]; exact hc.2.2.1,
          by rw [hsA_p, hsA_pz, hsA_lt rOff hOf], by rw [hsA_k, hrest_eq]; exact hc.2.2.2⟩
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hc)] at hok; cases hok)
  rw [hrest_eq] at hsB_eq1; rw [decodePaddedPacket_cases slice]
  refine ⟨sB, LSBigStep.seq hStA hStB, hvrB, fun j hj => (hsB_lt j hj).trans (hsA_lt j hj), ?_⟩
  by_cases hcondA : 1 ≤ Z ∧ 2 ≤ k ∧ P = 2 ^ (k + 2) ∧ 2 * k + 2 ≤ rest.length
  · obtain ⟨hbK, hbP2k, hbP2k1, hbF, hbR, hbBody, hbXOff, hbOk, hbXLen⟩ :=
      hsB_eq1 (by rw [hsA_ok, ite_eq_left_of_eq_true _ _ (eq_true hcondA)])
    by_cases hcondB : 2 ^ k ≤ f ∧ f < 2 ^ (k + 1) ∧ 1 ≤ rr ∧ xOff ≤ rest.length
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hcondA.1, hPZ_sl, hcondA.2.1, hcondA.2.2.1, hcondA.2.2.2,
        hcondB.1, hcondB.2.1, hcondB.2.2.1, hcondB.2.2.2⟩)]
      have hbOk1 : sB base = 1 := by rw [hbOk, ite_eq_left_of_eq_true _ _ (eq_true hcondB)]
      have hRl : rest.length = x.length - sA (base + 11) := by dsimp [rest]; rw [← hrest_eq, List.length_drop]
      have hX_le : sA (base + 11) + xOff ≤ x.length := by omega
      have hDrop_n0 : ∀ m, rest.drop m = x.drop (sA (base + 11) + m) :=
        fun m => by dsimp [rest]; rw [← hrest_eq, List.drop_drop, Nat.add_comm]
      refine ⟨hbOk1, hbK, hbP2k, hbP2k1, hbF, hbR, by rw [hbBody, hbXOff]; ring, by rw [hbXOff]; exact hX_le,
        by rw [hbXLen hbOk1, hbXOff]; exact Nat.add_sub_of_le (by dsimp [xOff] at hX_le; exact hX_le),
        by rw [hbXOff]; exact (hDrop_n0 xOff).symm, by simp, fun j hj => ?_⟩
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.getD_some,
        hbBody]
      refine Prod.ext (congrArg bitsToNat (congrArg (List.take k) ?_))
        (congrArg bitsToNat (congrArg (List.take k) ?_)) <;>
        (rw [hDrop_n0, List.drop_drop]; exact congrArg (fun n => x.drop n) (by ring))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h =>
          hcondB ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩),
        hbOk, ite_eq_right_of_eq_false _ _ (eq_false hcondB)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false fun h => hcondA ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩)]
    have hsA_ok0 : sA base = 0 := by rw [hsA_ok, ite_eq_right_of_eq_false _ _ (eq_false hcondA)]
    rw [hsB_ne1 (by rw [hsA_ok0]; decide), hsA_ok0]

/-! ### 2.6: `nlTupleEvalLang ∈ NL`, Local Transcript Verification, & `NL` Collapse Theorem (Theorem B) -/

private theorem nlBlock_of_lsStmt_valid {r : Nat} {s : LSStmt} (hs : s.valid r 0 = true) :
    NLBlockValid r 0 (s.compile.map NLInstr.det) := nlBlockValid_of_ls (s.compile_valid hs)
private theorem nlBlock_of_lsStmt_complete {r B off : Nat} {x : Word} {s : LSStmt}
    {P : List NLInstr} {regs rg' : Nat → Nat} (hB : 0 < B) (hvr : ValidRegs B r regs) (hs : s.valid r 0 = true)
    (hstep : LSBigStep r B x s regs rg') (hAt : NLBlockAt P off (s.compile.map NLInstr.det))
    (hEx : off + (s.compile.map NLInstr.det).length < P.length) :
    ∃ k, NLBlockSteps P r B x off (off + (s.compile.map NLInstr.det).length) k
      (encodeCfg B r off regs) (encodeCfg B r (off + (s.compile.map NLInstr.det).length) rg') := by
  have hreach : LSReaches (s.compile ++ [.halt false]) r B x 0 regs s.compile.length rg' := by
    simpa only [Nat.zero_add] using s.compile_sound hstep (lsBlockAt_haltTail s.compile) (by simp)
  simpa only [List.length_map] using nlBlockSteps_det_block_complete hB hvr (s.compile_valid hs) hAt hEx hreach
private theorem nlBlock_of_lsStmt_sound {r B off k cOut : Nat} {x : Word} {s : LSStmt}
    {P : List NLInstr} {regs rg' : Nat → Nat} (hB : 0 < B) (hvr : ValidRegs B r regs) (hs : s.valid r 0 = true)
    (hstep : LSBigStep r B x s regs rg') (hAt : NLBlockAt P off (s.compile.map NLInstr.det))
    (hSteps : NLBlockSteps P r B x off (off + (s.compile.map NLInstr.det).length) k (encodeCfg B r off regs) cOut)
    (hpcOut : pcOf B r cOut = off + (s.compile.map NLInstr.det).length) : decodeRegs B r cOut = rg' := by
  have hEx : off + (s.compile.map NLInstr.det).length < P.length := by
    have hpc : pcOf B r cOut < P.length := by
      dsimp [pcOf]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact nlBlockSteps_dst_lt hSteps)
    rwa [hpcOut] at hpc
  have hreach : LSReaches (s.compile ++ [.halt false]) r B x 0 regs s.compile.length rg' := by
    simpa only [Nat.zero_add] using s.compile_sound hstep (lsBlockAt_haltTail s.compile) (by simp)
  exact nlBlockSteps_det_block_sound hB hvr (s.compile_valid hs) hAt hEx hSteps hpcOut hreach
private theorem nlBlockSteps_seq2_sound {P : List NLInstr} {r B off k c₀ cOut : Nat}
    (hB : 0 < B) (x : Word) {b₁ b₂ : List NLInstr} (hV1 : NLBlockValid r 0 b₁) (hV2 : NLBlockValid r 0 b₂)
    (hAt : NLBlockAt P off (nlSeq b₁ b₂)) (hSteps : NLBlockSteps P r B x off (off + (nlSeq b₁ b₂).length) k c₀ cOut)
    (hpc0 : pcOf B r c₀ = off) (hpcOut : pcOf B r cOut = off + (nlSeq b₁ b₂).length) :
    ∃ k₁ k₂ cMid, NLBlockSteps P r B x off (off + b₁.length) k₁ c₀ cMid ∧ pcOf B r cMid = off + b₁.length ∧
      NLBlockSteps P r B x (off + b₁.length) (off + b₁.length + b₂.length) k₂ cMid cOut := by
  obtain ⟨k₁, k₂, cMid, _, hs1, hpcM, hs2⟩ := nlBlockSteps_seq_split hB x hV1 hV2 hAt hSteps hpc0 hpcOut
  exact ⟨k₁, k₂, cMid, hs1, hpcM, hs2⟩
private noncomputable def nlStepVirtualMinExp (M : NLMachine) : Nat :=
  max 2 (max (exists_exp_inlineLSBound (lsShadow M) .var).choose
    (max (2 * M.spaceExp * M.numRegs + 2 * Nat.log2 (M.prog.length + 1) + 4)
      (max (M.spaceExp + 1) (Nat.log2 (M.spaceExp + 1) + Nat.log2 (M.numRegs + 1) + 4))))
private theorem nlStepVirtualMinExp_bounds (M : NLMachine) (_hM : M.WellFormed) : let K := nlStepVirtualMinExp M
    2 ≤ K ∧ (∀ n, inlineLSBound (lsShadow M) n ≤ lsRegBound K n) ∧
    (∀ n, M.configCount n * M.configCount n + 1 ≤ lsRegBound K n) ∧
    (∀ n, M.spaceExp + 1 < lsRegBound K n) ∧ (∀ n, M.numRegs + 1 < lsRegBound K n) ∧
    (∀ n, lsRegBound M.spaceExp n < lsRegBound K n) ∧ (∀ n, 2 * n + 2 < lsRegBound K n) := by
  intro K; have hK : 2 ≤ K ∧ (exists_exp_inlineLSBound (lsShadow M) .var).choose ≤ K ∧
      2 * M.spaceExp * M.numRegs + 2 * Nat.log2 (M.prog.length + 1) + 4 ≤ K ∧ M.spaceExp + 1 ≤ K ∧
      Nat.log2 (M.spaceExp + 1) + Nat.log2 (M.numRegs + 1) + 4 ≤ K := by dsimp [K, nlStepVirtualMinExp]; omega
  refine ⟨hK.1,
    fun n => le_trans ((exists_exp_inlineLSBound (lsShadow M) .var).choose_spec.2 n) (lsRegBound_mono hK.2.1 n),
    fun n => ?_, fun n => lt_of_lt_of_le (lt_base_pow_succ_log2 (M.spaceExp + 1) n) (lsRegBound_mono (by omega) n),
    fun n => lt_of_lt_of_le (lt_base_pow_succ_log2 (M.numRegs + 1) n) (lsRegBound_mono (by omega) n),
    fun n => ?_, fun n => ?_⟩
  · have hc : M.configCount n * M.configCount n =
        (M.prog.length * M.prog.length) * (n + 2) ^ (2 * M.spaceExp * M.numRegs) := by
      dsimp [NLMachine.configCount, lsConfigCount, lsRegBound]; simp only [← Nat.pow_mul]
      rw [show 2 * M.spaceExp * M.numRegs = M.spaceExp * M.numRegs + M.spaceExp * M.numRegs by ring,
        Nat.pow_add]; ring
    have h1 : 1 ≤ (n + 2) ^ (2 * M.spaceExp * M.numRegs) := Nat.pow_pos (by omega)
    have hp : M.configCount n * M.configCount n + 1 ≤
        (M.prog.length + 1) ^ 2 * (n + 2) ^ (2 * M.spaceExp * M.numRegs) := by
      rw [hc, show (M.prog.length + 1) ^ 2 = M.prog.length * M.prog.length + 2 * M.prog.length + 1 by ring]; nlinarith
    have hp2 : (M.prog.length + 1) ^ 2 < (n + 2) ^ (2 * (Nat.log2 (M.prog.length + 1) + 1)) := by
      have hlt := lt_base_pow_succ_log2 (M.prog.length + 1) n; rw [Nat.mul_comm 2, Nat.pow_mul]
      exact Nat.pow_lt_pow_left hlt (by decide : 2 ≠ 0)
    exact le_trans hp (le_trans (Nat.mul_le_mul_right _ (Nat.le_of_lt hp2))
      (le_trans (Nat.pow_add (n + 2) _ _).symm.le (lsRegBound_mono (by omega) n)))
  · have hpos : 0 < (n + 2) ^ M.spaceExp := Nat.pow_pos (by omega)
    exact lt_of_lt_of_le (by dsimp [lsRegBound]; omega) (le_trans (Nat.mul_le_mul_left _ (by omega : 2 ≤ n + 2))
      (le_trans (Nat.pow_succ (n + 2) M.spaceExp).symm.le (lsRegBound_mono hK.2.2.2.1 n)))
  · have hL2 : Nat.log2 2 = 1 := by decide
    exact lt_of_le_of_lt (by rw [Nat.pow_one]; omega)
      (lt_of_lt_of_le (poly_lt_regBound 2 1 n) (lsRegBound_mono (by omega) n))
private def stmtVirtualVBit (cXOff cXLen b idx out : Nat) : LSStmt :=
  .ifLt idx cXLen (.seq (.add b idx cXOff) (.ifInput b (.setConst out 1) (.setConst out 0))) (.setConst out 0)
private def stmtVirtualEdge (M : NLMachine) (rXOff rXLen rBM rV base idxReg outReg : Nat) : LSStmt :=
  let sBase := base + (max rXOff (max rXLen (max rBM rV)) + 1); let sub := sBase + 14
  stmtSeqList [ .copy sBase rXOff, .copy (sBase + 1) rXLen, .copy (sBase + 2) rBM, .copy (sBase + 3) rV,
    .setLen (sBase + 6),
    .ifLt (sBase + 6) sBase (.setConst outReg 0) (.ifLt (sBase + 6) (sBase + 1) (.setConst outReg 0)
      (stmtSeqList [ .add (sBase + 7) sBase (sBase + 1), .ifEq (sBase + 7) (sBase + 6)
        (stmtSeqList [ stmtNLConfigCount M (sBase + 1) (sBase + 8) (sBase + 9) (sBase + 10),
          .ifEq (sBase + 2) (sBase + 8) (.ifEq (sBase + 3) (sBase + 9)
            (stmtSeqList [ .divMod (sBase + 4) (sBase + 5) idxReg (sBase + 3),
              stmtNLStepVirtual M sub (sBase + 1) (sBase + 3) (sBase + 2) (sBase + 4) (sBase + 5) outReg
                (stmtVirtualVBit sBase (sBase + 1)) ]) (.setConst outReg 0)) (.setConst outReg 0) ])
        (.setConst outReg 0) ])) ]
private theorem inlineLSBound_mono (M : LSMachine) {m n : Nat} (h : m ≤ n) :
    inlineLSBound M m ≤ inlineLSBound M n :=
  have hb : lsRegBound M.spaceExp m ≤ lsRegBound M.spaceExp n := Nat.pow_le_pow_left (by omega) _
  max_le (le_max_left _ _) (max_le (le_trans (le_max_left _ _) (le_max_right _ _)) (max_le
    (le_trans (Nat.add_le_add_right (Nat.mul_le_mul hb hb) 1)
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
    (le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hb _)) 1)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))))
private noncomputable def nlStepVirtualOracle (M : NLMachine) (hM : M.WellFormed) (rXOff rXLen rBM rV : Nat) :
    NLBitOracle (fun x rg m => if rg rXOff + rg rXLen = x.length ∧ rg rBM = lsRegBound M.spaceExp (rg rXLen) ∧
        rg rV = M.configCount (rg rXLen) then
        nlStep M.prog M.numRegs (rg rBM) (x.drop (rg rXOff)) (m / rg rV) (m % rg rV) else false) :=
  let guardOff := max rXOff (max rXLen (max rBM rV)) + 1
  let scratch := guardOff + 14 + nlStepVirtualHeaderRegs M.numRegs + 2
  lsStmtToNLBitOracle _ scratch (nlStepVirtualMinExp M) (stmtVirtualEdge M rXOff rXLen rBM rV)
    (fun base idxReg outReg hi ho => by
      let sBase := base + guardOff; let sub := sBase + 14; let rTot := base + scratch
      have hG : rXOff < sBase ∧ rXLen < sBase ∧ rBM < sBase ∧ rV < sBase := by dsimp [sBase, guardOff]; omega
      have hSR : sub + (13 + 3 * M.numRegs) ≤ rTot := by
        dsimp [rTot, scratch, sub, sBase, nlStepVirtualHeaderRegs]; omega
      have hcc := stmtNLConfigCount_valid_above M (rLen := sBase + 1) (rBM := sBase + 8) (rV := sBase + 9)
        (base := sBase + 10) (r := rTot) (minB := 0) (by omega) (by omega) (by omega) (by omega)
        (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) (by omega)
      have hnl := stmtNLStepVirtual_valid_above hM (M := M) (base := sub) (rVLen := sBase + 1) (rV := sBase + 3)
        (rBM := sBase + 2) (rC1 := sBase + 4) (rC2 := sBase + 5) (rOut := outReg) (r := rTot) (minB := 0)
        (vBitStmt := stmtVirtualVBit sBase (sBase + 1)) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (Nat.zero_le _) (Nat.zero_le _) (by dsimp [nlStepVirtualHeaderRegs]; omega) fun _ _ => by
          dsimp [stmtVirtualVBit, LSStmt.valid, sub, rTot, scratch, sBase, nlStepVirtualHeaderRegs]
          simp; repeat refine ⟨?_, ?_⟩ <;> omega
      dsimp [rTot, scratch, sub, sBase, guardOff] at hcc hnl; dsimp [stmtVirtualEdge, scratch, guardOff]
      simp only [stmtSeqList, LSStmt.valid, hcc, hnl, Bool.and_eq_true, decide_eq_true_eq, Bool.and_true, Bool.true_and]
      repeat refine ⟨?_, ?_⟩ <;> omega)
    (fun base idxReg outReg r B x regs hi ho hr hB hvr => by
      obtain ⟨_, hInl, hCC, hSp, hNr, hBM_b, h2n⟩ := nlStepVirtualMinExp_bounds M hM
      have h2x_lt : 2 * x.length + 2 ≤ B := (h2n x.length).le.trans hB; have ⟨hB2, hB0⟩ : 2 ≤ B ∧ 0 < B := by omega
      let sBase := base + guardOff; let cXOff := sBase; let cXLen := sBase + 1; let cBM := sBase + 2
      let cV := sBase + 3; let rC1 := sBase + 4; let rC2 := sBase + 5; let rN := sBase + 6
      let rSum := sBase + 7; let rBM_c := sBase + 8; let rV_c := sBase + 9; let cfgB := sBase + 10
      let sub := sBase + 14
      have hGR : rXOff < r ∧ rXLen < r ∧ rBM < r ∧ rV < r := by dsimp [scratch, guardOff] at hr; omega
      let ss0 : List LSStmt := [.copy cXOff rXOff, .copy cXLen rXLen, .copy cBM rBM, .copy cV rV, .setLen rN]
      let s5 := lsRunList r B x regs ss0
      have hPre0 := lsRunList_step ss0 (r := r) (B := B) (x := x) (by simp [ss0]) regs
      have hs5_lt : ∀ j < base, s5 j = regs j := fun j _ => by dsimp [s5, ss0]; lsrun_tac
      have hs5_eq : s5 cXOff = regs rXOff ∧ s5 cXLen = regs rXLen ∧ s5 cBM = regs rBM ∧
          s5 cV = regs rV ∧ s5 rN = x.length := by
        dsimp [s5, ss0]; lsrun_tac; exact ⟨Nat.mod_eq_of_lt ((hvr rXOff).1 hGR.1),
          Nat.mod_eq_of_lt ((hvr rXLen).1 hGR.2.1), Nat.mod_eq_of_lt ((hvr rBM).1 hGR.2.2.1),
          Nat.mod_eq_of_lt ((hvr rV).1 hGR.2.2.2), Nat.mod_eq_of_lt (by omega)⟩
      have hvr5 := hPre0.validRegs hB0 hvr
      let bodyMid : LSStmt := .ifEq cBM rBM_c (.ifEq cV rV_c (stmtSeqList [.divMod rC1 rC2 idxReg cV,
        stmtNLStepVirtual M sub cXLen cV cBM rC1 rC2 outReg (stmtVirtualVBit sBase (sBase + 1))])
        (.setConst outReg 0)) (.setConst outReg 0)
      have hFail0 (st : Nat → Nat) (hEq : ∀ j < base, j ≠ outReg → st j = regs j) (hstO : st outReg = 0)
          (hBad : ¬(regs rXOff + regs rXLen = x.length ∧ regs rBM = lsRegBound M.spaceExp (regs rXLen) ∧
            regs rV = M.configCount (regs rXLen)))
          (hStep : LSBigStep r B x (.ifLt rN cXOff (.setConst outReg 0) (.ifLt rN cXLen (.setConst outReg 0)
            (stmtSeqList [.add rSum cXOff cXLen, .ifEq rSum rN
              (stmtSeqList [stmtNLConfigCount M cXLen rBM_c rV_c cfgB, bodyMid]) (.setConst outReg 0)]))) s5 st) :
          ∃ rg', LSBigStep r B x (stmtVirtualEdge M rXOff rXLen rBM rV base idxReg outReg) regs rg' ∧
            rg' outReg = (if (if regs rXOff + regs rXLen = x.length ∧ regs rBM = lsRegBound M.spaceExp (regs rXLen) ∧
                regs rV = M.configCount (regs rXLen) then
              let m := regs idxReg
              nlStep M.prog M.numRegs (regs rBM) (List.drop (regs rXOff) x) (m / regs rV) (m % regs rV)
            else false) = true then 1 else 0) ∧ ∀ j < base, j ≠ outReg → rg' j = regs j :=
        ⟨st, lsBigStep_seqList_append' ss0 [_] (by simp [ss0]) (by simp) hPre0 hStep,
          by rw [hstO, ite_eq_right_of_eq_false _ _ (eq_false hBad)]; rfl, hEq⟩
      by_cases h1 : s5 rN < s5 cXOff
      · exact hFail0 (updateReg r B s5 outReg 0) (fun j hj hne => by rw [updateReg_ne hne, hs5_lt j hj])
          (by rw [updateReg_same (by omega), Nat.zero_mod]) (by rw [hs5_eq.2.2.2.2, hs5_eq.1] at h1; omega)
          (.ifLtTrue h1 (.setConst outReg 0 s5))
      have hxO_le : regs rXOff ≤ x.length := by rw [hs5_eq.2.2.2.2, hs5_eq.1] at h1; omega
      by_cases h2 : s5 rN < s5 cXLen
      · exact hFail0 (updateReg r B s5 outReg 0) (fun j hj hne => by rw [updateReg_ne hne, hs5_lt j hj])
          (by rw [updateReg_same (by omega), Nat.zero_mod]) (by rw [hs5_eq.2.2.2.2, hs5_eq.2.1] at h2; omega)
          (.ifLtFalse h1 (.ifLtTrue h2 (.setConst outReg 0 s5)))
      have hxL_le : regs rXLen ≤ x.length := by rw [hs5_eq.2.2.2.2, hs5_eq.2.1] at h2; omega
      let s6 := updateReg r B s5 rSum (s5 cXOff + s5 cXLen)
      have hs6_ne : ∀ j, j ≠ rSum → s6 j = s5 j := fun j hj => updateReg_ne hj s5
      have hs6_sum : s6 rSum = regs rXOff + regs rXLen := by
        dsimp [s6]; rw [updateReg_same (by omega), hs5_eq.1, hs5_eq.2.1, Nat.mod_eq_of_lt (by omega)]
      have hs6_n : s6 rN = x.length := by rw [hs6_ne rN (by omega), hs5_eq.2.2.2.2]
      by_cases h3 : s6 rSum = s6 rN
      · have hSumEq : regs rXOff + regs rXLen = x.length := by rwa [hs6_sum, hs6_n] at h3
        have hBM_lt : lsRegBound M.spaceExp (s6 cXLen) < B := by
          rw [hs6_ne cXLen (by omega), hs5_eq.2.1]
          exact lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) _) (lt_of_lt_of_le (hBM_b x.length) hB)
        have hCC_lt : M.configCount (s6 cXLen) < B := by
          rw [hs6_ne cXLen (by omega), hs5_eq.2.1]
          have hle1 : M.configCount (regs rXLen) ≤ M.configCount x.length :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left (by omega) _) _)
          have hle2 : M.configCount x.length ≤ M.configCount x.length * M.configCount x.length :=
            Nat.le_mul_of_pos_left _ (Nat.mul_pos hM.1 (Nat.pow_pos (lsRegBound_pos _ _)))
          exact lt_of_le_of_lt hle1 (lt_of_lt_of_le (by omega) (le_trans (hCC x.length) hB))
        have hPL_lt : M.prog.length < B := by
          have h1' : M.prog.length + 1 ≤ inlineLSBound (lsShadow M) x.length := by
            dsimp [inlineLSBound, lsShadow]; rw [List.length_map]; exact le_trans (le_max_left _ _) (le_max_right _ _)
          exact lt_of_lt_of_le (by omega) (le_trans h1' (le_trans (hInl x.length) hB))
        obtain ⟨s7, hCCSt, hvr7, hs7_bm, hs7_v, hs7_pr⟩ := stmtNLConfigCount_spec M hM (rLen := cXLen)
          (rBM := rBM_c) (rV := rV_c) (base := cfgB) (r := r) (B := B) (x := x) (rg := s6) (by omega) (by omega)
          (by omega) (by omega) (by dsimp [scratch, cfgB, sBase, nlStepVirtualHeaderRegs] at hr ⊢; omega)
          (validRegs_updateReg hB0 hvr5 rSum _) hB2
          (lt_of_lt_of_le (Nat.lt_trans (Nat.lt_succ_self _) (hSp x.length)) hB)
          (lt_of_lt_of_le (Nat.lt_trans (Nat.lt_succ_self _) (hNr x.length)) hB) hPL_lt hBM_lt hCC_lt
        have hs7_c : ∀ j, (j < base ∨ j = cXOff ∨ j = cXLen ∨ j = cBM ∨ j = cV) → s7 j = s5 j :=
          fun j _ => (hs7_pr j (by omega) (by omega) (by omega)).trans (hs6_ne j (by omega))
        have hBM_c' : s7 rBM_c = lsRegBound M.spaceExp (regs rXLen) := by
          rw [hs7_bm, hs6_ne cXLen (by omega), hs5_eq.2.1]
        have hV_c' : s7 rV_c = M.configCount (regs rXLen) := by rw [hs7_v, hs6_ne cXLen (by omega), hs5_eq.2.1]
        have hMidStep (stEnd : Nat → Nat) (hT : LSBigStep r B x bodyMid s7 stEnd) :
            LSBigStep r B x (.ifLt rN cXOff (.setConst outReg 0) (.ifLt rN cXLen (.setConst outReg 0)
              (stmtSeqList [.add rSum cXOff cXLen, .ifEq rSum rN
                (stmtSeqList [stmtNLConfigCount M cXLen rBM_c rV_c cfgB, bodyMid]) (.setConst outReg 0)]))) s5 stEnd :=
          LSBigStep.ifLtFalse h1 (.ifLtFalse h2 (.seq (.add _ _ _ s5) (.ifEqTrue h3 (.seq hCCSt hT))))
        by_cases h4 : s7 cBM = s7 rBM_c
        · have hBMEq : regs rBM = lsRegBound M.spaceExp (regs rXLen) := by
            rw [hs7_c cBM (by omega), hs5_eq.2.2.1, hBM_c'] at h4; exact h4
          by_cases h5 : s7 cV = s7 rV_c
          · have hVEq : regs rV = M.configCount (regs rXLen) := by
              rw [hs7_c cV (by omega), hs5_eq.2.2.2.1, hV_c'] at h5; exact h5
            have hV_pos : 0 < regs rV := by rw [hVEq]; exact Nat.mul_pos hM.1 (Nat.pow_pos (lsRegBound_pos _ _))
            let s8 := updateReg r B (updateReg r B s7 rC1 (if s7 cV = 0 then 0 else s7 idxReg / s7 cV))
              rC2 (if s7 cV = 0 then 0 else s7 idxReg % s7 cV)
            have hs8_c : ∀ j, (j < base ∨ j = cXOff ∨ j = cXLen ∨ j = cBM ∨ j = cV) → s8 j = s5 j := fun j hj => by
              dsimp [s8]; simp (disch := omega) only [updateReg_ne]; exact hs7_c j hj
            have hs8_c12 : s8 rC1 = regs idxReg / regs rV ∧ s8 rC2 = regs idxReg % regs rV := by
              have hrV_lt : rV < r := by dsimp [scratch, sBase, guardOff] at hr; omega
              dsimp [s8]; simp (disch := omega) only [updateReg_ne, updateReg_same]
              rw [hs7_c cV (by omega), hs5_eq.2.2.2.1, hs7_c idxReg (Or.inl (by omega)), hs5_lt idxReg hi]
              simp only [Nat.ne_of_gt hV_pos, ↓reduceIte]
              exact ⟨Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) ((hvr idxReg).1 (by omega))),
                Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ hV_pos) ((hvr rV).1 hrV_lt))⟩
            have hxV_len : (x.drop (regs rXOff)).length = regs rXLen := by rw [List.length_drop]; omega
            have hInl_xv : inlineLSBound (lsShadow M) (x.drop (regs rXOff)).length ≤ B :=
              le_trans (inlineLSBound_mono (lsShadow M) (by rw [hxV_len]; exact hxL_le)) (le_trans (hInl x.length) hB)
            have hvr8 : ValidRegs B r s8 := validRegs_updateReg hB0 (validRegs_updateReg hB0 hvr7 rC1 _) rC2 _
            obtain ⟨rg', hNLV, hNLV_o, hNLV_p⟩ := stmtNLStepVirtual_spec hM (base := sub) (rVLen := cXLen)
              (rV := cV) (rBM := cBM) (rC1 := rC1) (rC2 := rC2) (rOut := outReg) (r := r) (B := B)
              (x_host := x) (x_virt := x.drop (regs rXOff)) (rg := s8) (vBitStmt := stmtVirtualVBit sBase (sBase + 1))
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by dsimp [scratch] at hr; omega) hvr8
              (by rw [hxV_len, hs8_c cXLen (by omega), hs5_eq.2.1])
              (by rw [hxV_len, hs8_c cV (by omega), hs5_eq.2.2.2.1, hVEq])
              (by rw [hxV_len, hs8_c cBM (by omega), hs5_eq.2.2.1, hBMEq]) hInl_xv
              (fun idxReg' st' _ _ hst' => by
                let sB' := sub + nlStepVirtualHeaderRegs M.numRegs
                let vIdx := sub + 6 + 2 * M.numRegs + 7 + idxReg'; let vOut := sub + 6 + 2 * M.numRegs + 6
                have hvo_r : vOut < r := by dsimp [vOut, sub, scratch, nlStepVirtualHeaderRegs] at hr ⊢; omega
                have hst_xl : st' cXLen = regs rXLen := by
                  rw [hst' cXLen (by omega) (by omega), hs8_c cXLen (by omega), hs5_eq.2.1]
                have hst_xo : st' cXOff = regs rXOff := by
                  rw [hst' cXOff (by omega) (by omega), hs8_c cXOff (by omega), hs5_eq.1]
                have hvSubR : sB' < r := by dsimp [sB', scratch, sub] at hr ⊢; omega
                by_cases hltV : st' vIdx < st' cXLen
                · have : st' vIdx + regs rXOff < x.length := by rw [hst_xl] at hltV; omega
                  let w1 := updateReg r B st' sB' (st' vIdx + st' cXOff)
                  have hlookV : OracleCircuit.lookup (x.drop (regs rXOff)) (st' vIdx) =
                      OracleCircuit.lookup x (w1 sB') := by
                    rw [show w1 sB' = regs rXOff + st' vIdx by
                      dsimp [w1]; rw [updateReg_same hvSubR, hst_xo, Nat.add_comm, Nat.mod_eq_of_lt (by omega)]]
                    dsimp [OracleCircuit.lookup]; rw [List.getElem?_drop, Nat.add_comm]
                  cases hlk : OracleCircuit.lookup x (w1 sB') <;>
                    exact ⟨updateReg r B w1 vOut _, .ifLtTrue hltV (.seq (.add _ _ _ st') (by
                        first | exact .ifInputFalse hlk (.setConst _ 0 w1)
                              | exact .ifInputTrue hlk (.setConst _ 1 w1))),
                      by rw [updateReg_same hvo_r, hlookV, hlk]; simp [Nat.mod_eq_of_lt hB2],
                      fun j hj hne => by
                        dsimp [w1]
                        rw [updateReg_ne hne, updateReg_ne (by dsimp [sB', nlStepVirtualHeaderRegs] at hj ⊢; omega)]⟩
                · have hOutF : OracleCircuit.lookup (x.drop (regs rXOff)) (st' vIdx) = false := by
                    dsimp [OracleCircuit.lookup]
                    rw [List.getElem?_eq_none (by rw [hxV_len]; rw [hst_xl] at hltV; omega)]; rfl
                  exact ⟨updateReg r B st' vOut 0, .ifLtFalse hltV (.setConst _ 0 st'),
                    by rw [updateReg_same hvo_r, Nat.zero_mod, hOutF]; rfl, fun _ _ hne => updateReg_ne hne st'⟩)
            refine ⟨rg', lsBigStep_seqList_append' ss0 [_] (by simp [ss0]) (by simp) hPre0
                (hMidStep _ (.ifEqTrue h4 (.ifEqTrue h5 (.seq (.divMod rC1 rC2 idxReg cV s7) hNLV)))), ?_,
              fun j hj hne => (hNLV_p j (by omega) hne).trans ((hs8_c j (Or.inl hj)).trans (hs5_lt j hj))⟩
            simp only [hSumEq, hBMEq, hVEq, and_self, ↓reduceIte]; rw [hNLV_o, hs8_c12.1, hs8_c12.2, hxV_len, hVEq]
          · exact hFail0 (updateReg r B s7 outReg 0)
              (fun j hj hne => by rw [updateReg_ne hne, hs7_c j (Or.inl hj), hs5_lt j hj])
              (by rw [updateReg_same (by omega), Nat.zero_mod])
              (fun h => h5 (by rw [hs7_c cV (by omega), hs5_eq.2.2.2.1, hV_c', h.2.2]))
              (hMidStep _ (.ifEqTrue h4 (.ifEqFalse h5 (.setConst outReg 0 s7))))
        · exact hFail0 (updateReg r B s7 outReg 0)
            (fun j hj hne => by rw [updateReg_ne hne, hs7_c j (Or.inl hj), hs5_lt j hj])
            (by rw [updateReg_same (by omega), Nat.zero_mod])
            (fun h => h4 (by rw [hs7_c cBM (by omega), hs5_eq.2.2.1, hBM_c', h.2.1]))
            (hMidStep _ (.ifEqFalse h4 (.setConst outReg 0 s7)))
      · exact hFail0 (updateReg r B s6 outReg 0)
          (fun j hj hne => by rw [updateReg_ne hne, hs6_ne j (by omega), hs5_lt j hj])
          (by rw [updateReg_same (by omega), Nat.zero_mod]) (fun h => h3 (by rw [hs6_sum, hs6_n, h.1]))
          (.ifLtFalse h1 (.ifLtFalse h2 (.seq (.add _ _ _ s5) (.ifEqFalse h3 (.setConst outReg 0 s6))))))
private theorem nlBlockSteps_det_seq2_sound {P : List NLInstr} {r B off k cOut : Nat}
    (hB : 0 < B) (x : Word) {s : LSStmt} (hs : s.valid r 0 = true) {b₂ : List NLInstr}
    (hV2 : NLBlockValid r 0 b₂) (hAt : NLBlockAt P off (nlSeq (s.compile.map NLInstr.det) b₂))
    {regs rg' : Nat → Nat} (hvr : ValidRegs B r regs) (hstep : LSBigStep r B x s regs rg')
    (hSteps : NLBlockSteps P r B x off (off + (nlSeq (s.compile.map NLInstr.det) b₂).length) k
      (encodeCfg B r off regs) cOut)
    (hpcOut : pcOf B r cOut = off + (nlSeq (s.compile.map NLInstr.det) b₂).length) :
    ∃ k₂, NLBlockSteps P r B x (off + (s.compile.map NLInstr.det).length)
      (off + (s.compile.map NLInstr.det).length + b₂.length) k₂
      (encodeCfg B r (off + (s.compile.map NLInstr.det).length) rg') cOut := by
  obtain ⟨_, k₂, cMid, hs1, hpcM, hs2⟩ := nlBlockSteps_seq2_sound hB x
    (nlBlock_of_lsStmt_valid hs) hV2 hAt hSteps (pcOf_encodeCfg hB r _ _) hpcOut
  have hdec := nlBlock_of_lsStmt_sound hB hvr hs hstep (nlBlockAt_seq_left hAt) hs1 hpcM
  have hcMid : cMid = encodeCfg B r (off + (s.compile.map NLInstr.det).length) rg' := by
    rw [← hdec, ← hpcM]; exact (encodeCfg_decode hB r cMid).symm
  exact ⟨k₂, hcMid ▸ hs2⟩
private theorem nlBlockSteps_det_seq2_complete {P : List NLInstr} {r B off k₂ : Nat} {x : Word}
    {s : LSStmt} (hs : s.valid r 0 = true) {b₂ : List NLInstr}
    (hAt : NLBlockAt P off (nlSeq (s.compile.map NLInstr.det) b₂))
    {regs rg' : Nat → Nat} {cOut : Nat} (hB : 0 < B) (hvr : ValidRegs B r regs) (hstep : LSBigStep r B x s regs rg')
    (hB2 : NLBlockSteps P r B x (off + (s.compile.map NLInstr.det).length)
      (off + (s.compile.map NLInstr.det).length + b₂.length) k₂
      (encodeCfg B r (off + (s.compile.map NLInstr.det).length) rg') cOut)
    (hEx : off + (nlSeq (s.compile.map NLInstr.det) b₂).length < P.length) :
    ∃ k, NLBlockSteps P r B x off (off + (nlSeq (s.compile.map NLInstr.det) b₂).length) k
      (encodeCfg B r off regs) cOut := by
  obtain ⟨k₁, hs1⟩ := nlBlock_of_lsStmt_complete hB hvr hs hstep (nlBlockAt_seq_left hAt)
    (by rw [nlSeq_length] at hEx; omega)
  exact ⟨k₁ + k₂, nlBlockSteps_seq hs1 hB2⟩
private def nlTE_sDec : LSStmt := .seq (stmtDecodePaddedSuffix 0 1) (.setConst 42 1)
private def nlTE_sSetup (M : NLMachine) : LSStmt :=
  stmtSeqList [stmtNLConfigCount M 11 29 30 43, .copy 31 30, .inc 31, .mul 31 31 30,
    .setConst 40 1, .setConst 32 0, .copy 33 9]
private def nlTE_sPre : LSStmt :=
  stmtSeqList [stmtBitsToNat 44 33 4 34, .add 33 33 4, stmtBitsToNat 44 33 4 35, .add 33 33 4,
    .setConst 36 0, .setConst 37 1, .setConst 38 0]
private def nlTE_sStep : LSStmt :=
  stmtSeqList [.ifEq 39 42 (stmtGf2Xor 44 4 36 37 36) .skip, stmtGf2MulMod 44 4 7 5 37 34 37, .inc 38]
private def nlTE_sPost : LSStmt := stmtSeqList [.ifEq 36 35 .skip (.setConst 40 0), .inc 32]
private theorem nlTE_sDec_valid {R : Nat} (hR : 64 ≤ R) : nlTE_sDec.valid R 0 = true := by
  dsimp only [nlTE_sDec, LSStmt.valid]
  rw [stmtDecodePaddedSuffix_valid_above (by omega) (by omega) (by omega)]; simp; omega
private theorem nlTE_sSetup_valid (M : NLMachine) {R : Nat} (hR : 64 ≤ R) : (nlTE_sSetup M).valid R 0 = true := by
  dsimp only [nlTE_sSetup]; refine stmtSeqList_valid _ fun s hs => by
    rcases (by simpa using hs : s = _ ∨ s = _ ∨ s = _ ∨ s = _ ∨ s = _ ∨ s = _ ∨ s = _) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact stmtNLConfigCount_valid_above M (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
    all_goals (simp [LSStmt.valid]; omega)
private theorem nlTE_sPre_valid {R : Nat} (hR : 64 ≤ R) : nlTE_sPre.valid R 0 = true := by
  dsimp only [nlTE_sPre]; refine stmtSeqList_valid _ fun s hs => by
    rcases (by simpa using hs : s = _ ∨ s = _ ∨ s = _ ∨ s = _ ∨ s = _ ∨ s = _ ∨ s = _) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact stmtBitsToNat_valid_above (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            | (simp [LSStmt.valid]; omega)
private theorem nlTE_sStep_valid {R : Nat} (hR : 64 ≤ R) : nlTE_sStep.valid R 0 = true := by
  have hx := stmtGf2Xor_valid_above (base := 44) (rW := 4) (rA := 36) (rB := 37) (rOut := 36) (r := R) (minB := 0)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hm := stmtGf2MulMod_valid_above (base := 44) (rK := 4) (rF := 7) (rPow2K := 5) (rA := 37) (rB := 34)
    (rOut := 37) (r := R) (minB := 0) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  dsimp only [nlTE_sStep]; refine stmtSeqList_valid _ fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl | rfl
    · simp only [LSStmt.valid, hx, Bool.and_eq_true, decide_eq_true_eq, Bool.and_true]; omega
    · exact hm
    · simp [LSStmt.valid]; omega
private theorem nlTE_sPost_valid {R : Nat} (hR : 64 ≤ R) : nlTE_sPost.valid R 0 = true := by
  dsimp only [nlTE_sPost]; refine stmtSeqList_valid _ fun s hs => by
    rcases (by simpa using hs : s = _ ∨ s = _) with rfl | rfl <;> (simp [LSStmt.valid]; omega)
private noncomputable def nlTE_eOracle (M : NLMachine) (hM : M.WellFormed) := nlStepVirtualOracle M hM 10 11 29 30
private noncomputable def nlTE_bInner (M : NLMachine) (hM : M.WellFormed) : List NLInstr :=
  nlWhileLt 38 31 (nlSeq (nlEvalConnBlock (nlTE_eOracle M hM) 44 30 30 38 39) (nlTE_sStep.compile.map NLInstr.det))
private noncomputable def nlTE_bOuter (M : NLMachine) (hM : M.WellFormed) : List NLInstr :=
  nlWhileLt 32 8 (nlSeq (nlTE_sPre.compile.map NLInstr.det)
    (nlSeq (nlTE_bInner M hM) (nlTE_sPost.compile.map NLInstr.det)))
private noncomputable def nlTupleEvalScratch (M : NLMachine) (hM : M.WellFormed) : Nat :=
  44 + max (nlEvalConnScratch (nlTE_eOracle M hM)) 20
private noncomputable def nlTupleEvalBlock (M : NLMachine) (hM : M.WellFormed) : List NLInstr :=
  nlSeq (nlTE_sDec.compile.map NLInstr.det)
    (nlIfEq 1 42 (nlSeq ((nlTE_sSetup M).compile.map NLInstr.det) (nlTE_bOuter M hM)) [.det (.setConst 40 0 1)])
private theorem nlTE_bInner_valid (M : NLMachine) (hM : M.WellFormed) :
    NLBlockValid (nlTupleEvalScratch M hM) 0 (nlTE_bInner M hM) :=
  have hR64 : 64 ≤ nlTupleEvalScratch M hM := (by dsimp only [nlTupleEvalScratch]; omega)
  nlBlockValid_whileLt (by omega) (by omega) (by omega) (nlBlockValid_seq
    (nlBlockValid_mono (by dsimp only [nlTupleEvalScratch]; omega) le_rfl
      (nlEvalConnBlock_valid (nlTE_eOracle M hM) (by omega) (by omega) (by omega) (by omega)))
    (nlBlock_of_lsStmt_valid (nlTE_sStep_valid hR64)))
private theorem nlTE_bOuter_valid (M : NLMachine) (hM : M.WellFormed) :
    NLBlockValid (nlTupleEvalScratch M hM) 0 (nlTE_bOuter M hM) :=
  have hR64 : 64 ≤ nlTupleEvalScratch M hM := (by dsimp only [nlTupleEvalScratch]; omega)
  nlBlockValid_whileLt (by omega) (by omega) (by omega) (nlBlockValid_seq
    (nlBlock_of_lsStmt_valid (nlTE_sPre_valid hR64))
    (nlBlockValid_seq (nlTE_bInner_valid M hM) (nlBlock_of_lsStmt_valid (nlTE_sPost_valid hR64))))
private structure NLTEParams where (k_w f_w rr_w p9 p10 xvLen bm v vv : Nat)
private def NLTEFixed (p : NLTEParams) (rg : Nat → Nat) : Prop :=
  rg 4 = p.k_w ∧ rg 5 = 2 ^ p.k_w ∧ rg 6 = 2 ^ (p.k_w + 1) ∧ rg 7 = p.f_w ∧
  rg 8 = p.rr_w ∧ rg 9 = p.p9 ∧ rg 10 = p.p10 ∧ rg 11 = p.xvLen ∧
  rg 29 = p.bm ∧ rg 30 = p.v ∧ rg 31 = p.vv ∧ rg 42 = 1
private theorem nlteFixed_r8 {p rg} (h : NLTEFixed p rg) : rg 8 = p.rr_w := h.2.2.2.2.1
private theorem nlteFixed_r10 {p rg} (h : NLTEFixed p rg) : rg 10 = p.p10 := h.2.2.2.2.2.2.1
private theorem nlteFixed_r11 {p rg} (h : NLTEFixed p rg) : rg 11 = p.xvLen := h.2.2.2.2.2.2.2.1
private theorem nlteFixed_r29 {p rg} (h : NLTEFixed p rg) : rg 29 = p.bm := h.2.2.2.2.2.2.2.2.1
private theorem nlteFixed_r30 {p rg} (h : NLTEFixed p rg) : rg 30 = p.v := h.2.2.2.2.2.2.2.2.2.1
private theorem nlteFixed_r31 {p rg} (h : NLTEFixed p rg) : rg 31 = p.vv := h.2.2.2.2.2.2.2.2.2.2.1
private theorem nlteFixed_r42 {p rg} (h : NLTEFixed p rg) : rg 42 = 1 := h.2.2.2.2.2.2.2.2.2.2.2
private theorem nlBlockSteps_seq_cfg {P : List NLInstr} {r B off : Nat} {x : Word} {b₁ b₂ : List NLInstr}
    {k₁ k₂ c₀ c₁ : Nat} {rg₂ : Nat → Nat} (h₁ : NLBlockSteps P r B x off (off + b₁.length) k₁ c₀ c₁)
    (h₂ : NLBlockSteps P r B x (off + b₁.length) (off + b₁.length + b₂.length) k₂ c₁
      (encodeCfg B r (off + b₁.length + b₂.length) rg₂)) :
    NLBlockSteps P r B x off (off + (nlSeq b₁ b₂).length) (k₁ + k₂) c₀
      (encodeCfg B r (off + (nlSeq b₁ b₂).length) rg₂) :=
  (show off + b₁.length + b₂.length = off + (nlSeq b₁ b₂).length by rw [nlSeq_length, Nat.add_assoc]) ▸
    nlBlockSteps_seq h₁ h₂
private theorem nlBlockSteps_det_seq2_complete_cfg {P : List NLInstr} {r B off : Nat} {x : Word} {s : LSStmt}
    {b₂ : List NLInstr} (hs : s.valid r 0 = true) (hAt : NLBlockAt P off (nlSeq (s.compile.map NLInstr.det) b₂))
    (hB : 0 < B) {regs : Nat → Nat} (hvr : ValidRegs B r regs) {regs₁ : Nat → Nat}
    (hstep : LSBigStep r B x s regs regs₁) {k₂ : Nat} {rg₂ : Nat → Nat}
    (hB2 : NLBlockSteps P r B x (off + (s.compile.map NLInstr.det).length)
      ((off + (s.compile.map NLInstr.det).length) + b₂.length) k₂
      (encodeCfg B r (off + (s.compile.map NLInstr.det).length) regs₁)
      (encodeCfg B r ((off + (s.compile.map NLInstr.det).length) + b₂.length) rg₂))
    (hEx : off + (nlSeq (s.compile.map NLInstr.det) b₂).length < P.length) :
    ∃ k, NLBlockSteps P r B x off (off + (nlSeq (s.compile.map NLInstr.det) b₂).length) k
      (encodeCfg B r off regs) (encodeCfg B r (off + (nlSeq (s.compile.map NLInstr.det) b₂).length) rg₂) := by
  obtain ⟨k, hk⟩ := nlBlockSteps_det_seq2_complete hs hAt hB hvr hstep hB2 hEx
  exact ⟨k, (show off + (s.compile.map NLInstr.det).length + b₂.length =
    off + (nlSeq (s.compile.map NLInstr.det) b₂).length by rw [nlSeq_length, Nat.add_assoc]) ▸ hk⟩
private theorem nlteFixed_of_agree {p : NLTEParams} {rg rg' : Nat → Nat} (h : NLTEFixed p rg)
    (hag : ∀ j < 43, (j ≤ 11 ∨ (29 ≤ j ∧ j ≤ 31) ∨ j = 42) → rg' j = rg j) : NLTEFixed p rg' :=
  let g {j} (hj : j ≤ 11 ∨ (29 ≤ j ∧ j ≤ 31) ∨ j = 42) := hag j (by omega) hj
  ⟨(g (by omega)).trans h.1, (g (by omega)).trans h.2.1, (g (by omega)).trans h.2.2.1,
   (g (by omega)).trans h.2.2.2.1, (g (by omega)).trans h.2.2.2.2.1, (g (by omega)).trans h.2.2.2.2.2.1,
   (g (by omega)).trans h.2.2.2.2.2.2.1, (g (by omega)).trans h.2.2.2.2.2.2.2.1,
   (g (by omega)).trans h.2.2.2.2.2.2.2.2.1, (g (by omega)).trans h.2.2.2.2.2.2.2.2.2.1,
   (g (by omega)).trans h.2.2.2.2.2.2.2.2.2.2.1, (g (by omega)).trans h.2.2.2.2.2.2.2.2.2.2.2⟩
private theorem streamGF2PolyEval_fin_congr (k f α : Nat) {n m : Nat} (h : n = m)
    {g₁ : Fin n → Bool} {g₂ : Fin m → Bool} (hg : ∀ i (hi : i < n), g₁ ⟨i, hi⟩ = g₂ ⟨i, h ▸ hi⟩) :
    streamGF2PolyEval k f g₁ α = streamGF2PolyEval k f g₂ α := by
  subst h; suffices hp : ∀ r (hr : r ≤ n), streamGF2PolyEvalPrefix k f g₁ α r hr =
      streamGF2PolyEvalPrefix k f g₂ α r hr from congrArg Prod.fst (hp n le_rfl)
  intro r; induction r with
  | zero => intro _; rfl
  | succ r ih => intro hr; dsimp only [streamGF2PolyEvalPrefix]; rw [ih (Nat.le_of_succ_le hr), hg r hr]
private theorem nlTE_setup_spec (M : NLMachine) (hM : M.WellFormed)
    {R B : Nat} (p : NLTEParams) {w : Word} {s1 : Nat → Nat} (hR64 : 64 ≤ R) (hvr1 : ValidRegs B R s1) (hB4 : 4 ≤ B)
    (hBM : p.bm = lsRegBound M.spaceExp p.xvLen) (hV : p.v = M.configCount p.xvLen) (hVV : p.vv = (p.v + 1) * p.v)
    (h4 : s1 4 = p.k_w) (h5 : s1 5 = 2 ^ p.k_w) (h6 : s1 6 = 2 ^ (p.k_w + 1)) (h7 : s1 7 = p.f_w)
    (h8 : s1 8 = p.rr_w) (h9 : s1 9 = p.p9) (h10 : s1 10 = p.p10) (h11 : s1 11 = p.xvLen) (h42 : s1 42 = 1)
    (_ : p.xvLen + 2 < B) (hSpB : M.spaceExp + 1 < B) (hNrB : M.numRegs + 1 < B)
    (hPL : M.prog.length < B) (hBMB : p.bm < B) (_ : p.bm ^ M.numRegs < B) (hVVB : p.vv + 1 < B) :
    ∃ rgS, LSBigStep R B w (nlTE_sSetup M) s1 rgS ∧ ValidRegs B R rgS ∧
      NLTEFixed p rgS ∧ rgS 40 = 1 ∧ rgS 32 = 0 ∧ rgS 33 = p.p9 := by
  have hB0 : 0 < B := (by omega); have hV_le_VV : p.v + 1 ≤ p.vv :=
    hVV ▸ Nat.le_mul_of_pos_right _ (hV ▸ Nat.mul_pos hM.1 (Nat.pow_pos (lsRegBound_pos _ _)))
  obtain ⟨s2, hCC, _, hs2_bm, hs2_v, hs2_pr⟩ := stmtNLConfigCount_spec M hM (rLen := 11) (rBM := 29) (rV := 30)
    (base := 43) (r := R) (B := B) (x := w) (rg := s1) (by omega) (by omega) (by omega) (by omega) (by omega) hvr1
    (by omega) (by omega) (by omega) hPL (by rw [h11, ← hBM]; exact hBMB) (by rw [h11, ← hV]; omega)
  have hs2_bm' : s2 29 = p.bm := (by rw [hs2_bm, h11, ← hBM]); have hs2_v' : s2 30 = p.v := by rw [hs2_v, h11, ← hV]
  let ssT : List LSStmt := [.copy 31 30, .inc 31, .mul 31 31 30, .setConst 40 1, .setConst 32 0, .copy 33 9]
  let rgS := lsRunList R B w s2 ssT
  have hSetupStep : LSBigStep R B w (nlTE_sSetup M) s1 rgS := .seq hCC (lsRunList_step ssT (by simp [ssT]) _)
  have hsKeep : ∀ j, (j < 29 ∨ j = 42) → rgS j = s1 j :=
    fun j _ => by dsimp [rgS, ssT]; lsrun_tac; exact hs2_pr j (by omega) (by omega) (by omega)
  have hp9B : p.p9 < B := by have := (hvr1 9).1 (by omega); rwa [h9] at this
  refine ⟨rgS, hSetupStep, hSetupStep.validRegs hB0 hvr1, ⟨(hsKeep 4 (by omega)).trans h4,
      (hsKeep 5 (by omega)).trans h5, (hsKeep 6 (by omega)).trans h6, (hsKeep 7 (by omega)).trans h7,
      (hsKeep 8 (by omega)).trans h8, (hsKeep 9 (by omega)).trans h9, (hsKeep 10 (by omega)).trans h10,
      (hsKeep 11 (by omega)).trans h11, by dsimp [rgS, ssT]; lsrun_tac; exact hs2_bm',
      by dsimp [rgS, ssT]; lsrun_tac; exact hs2_v', by
        dsimp [rgS, ssT]; lsrun_tac; rw [hs2_v', Nat.mod_eq_of_lt (by omega : p.v < B),
          Nat.mod_eq_of_lt (by omega : p.v + 1 < B), ← hVV, Nat.mod_eq_of_lt (by omega : p.vv < B)],
      (hsKeep 42 (by omega)).trans h42⟩,
    by dsimp [rgS, ssT]; lsrun_tac; exact Nat.mod_eq_of_lt (by omega : 1 < B),
    by dsimp [rgS, ssT]; lsrun_tac; exact Nat.zero_mod B,
    by dsimp [rgS, ssT]; lsrun_tac; rw [hs2_pr 9 (by omega) (by omega) (by omega), h9, Nat.mod_eq_of_lt hp9B]⟩
private def NLTEInvI (R B : Nat) (p : NLTEParams) (bFin : Fin p.vv → Bool) (rg0 st : Nat → Nat) : Prop :=
  ValidRegs B R st ∧ NLTEFixed p st ∧ st 34 = rg0 34 ∧ st 38 ≤ p.vv ∧ (∀ (i : Nat) (hi : i ≤ p.vv), i = st 38 →
    st 36 = (streamGF2PolyEvalPrefix p.k_w p.f_w bFin (rg0 34) i hi).1 ∧
    st 37 = (streamGF2PolyEvalPrefix p.k_w p.f_w bFin (rg0 34) i hi).2) ∧ ∀ l < 44, (l ≤ 35 ∨ 40 ≤ l) → st l = rg0 l
private theorem nlTE_innerStep {R B : Nat} (p : NLTEParams) (w eWord : Word) (bFin : Fin p.vv → Bool)
    (hR64 : 64 ≤ R) (hk2 : 2 ≤ p.k_w) (hf1 : 2 ^ p.k_w ≤ p.f_w) (hf2 : p.f_w < 2 ^ (p.k_w + 1))
    (hPow2K1_lt : 2 ^ (p.k_w + 1) < B)
    (hEvalConn : ∀ idx (hidx : idx < p.vv), OracleCircuit.lookup (evalConn eWord p.v p.v) idx = bFin ⟨idx, hidx⟩)
    (rg0 st rg1 : Nat → Nat) (hInv : NLTEInvI R B p bFin rg0 st) (hltVV : st 38 < p.vv) (hvr1' : ValidRegs B R rg1)
    (hBitOut : rg1 39 = (if OracleCircuit.lookup (evalConn eWord p.v p.v) (st 38) then 1 else 0))
    (hConnPr : ∀ l < 44, l ≠ 39 → rg1 l = st l) :
    ∃ uEnd, LSBigStep R B w nlTE_sStep rg1 uEnd ∧ NLTEInvI R B p bFin rg0 uEnd ∧ uEnd 38 = st 38 + 1 := by
  have hB0 : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hPow2K1_lt; rcases hInv with ⟨_, hFxS, hSal, _, hSpref, hSpr⟩
  obtain ⟨hAccLt, hPowLt⟩ := streamGF2PolyEvalPrefix_lt_pow (by omega) hf1 hf2 bFin (rg0 34) (st 38) hltVV.le
  obtain ⟨hs1_acc, hs1_pow⟩ := hSpref (st 38) hltVV.le rfl
  have hk_r : rg1 4 = p.k_w := (hConnPr 4 (by omega) (by omega)).trans hFxS.1
  have hp_r : rg1 5 = 2 ^ p.k_w := (hConnPr 5 (by omega) (by omega)).trans hFxS.2.1
  have hf_r : rg1 7 = p.f_w := (hConnPr 7 (by omega) (by omega)).trans hFxS.2.2.2.1
  have h1_r : rg1 42 = 1 := (hConnPr 42 (by omega) (by omega)).trans (nlteFixed_r42 hFxS)
  obtain ⟨u1, hS1, hu1_acc, hu1_pr⟩ : ∃ u1, LSBigStep R B w (.ifEq 39 42 (stmtGf2Xor 44 4 36 37 36) .skip) rg1 u1 ∧
      u1 36 = (if rg1 39 = 1 then gf2Xor (rg1 36) (rg1 37) else rg1 36) ∧ ∀ l < 44, l ≠ 36 → u1 l = rg1 l := by
    by_cases hb1 : rg1 39 = 1
    · obtain ⟨u1, hxS, hxO, hxP⟩ := stmtGf2Xor_spec (base := 44) (rW := 4) (rA := 36) (rB := 37) (rOut := 36)
        (r := R) (B := B) (x := w) (rg := rg1) (by omega) (by omega) (by omega) (by omega) (by omega) hvr1' (by omega)
        (by rw [hk_r, hConnPr 36 (by omega) (by omega), hs1_acc]; exact hAccLt)
        (by rw [hk_r, hConnPr 37 (by omega) (by omega), hs1_pow]; exact hPowLt) (by rw [hk_r]; omega)
      exact ⟨u1, .ifEqTrue (by rw [hb1, h1_r]) hxS, by rw [hxO, ite_eq_left_of_eq_true _ _ (eq_true hb1)], hxP⟩
    · exact ⟨rg1, .ifEqFalse (by rw [h1_r]; exact hb1) (.skip rg1),
        by rw [ite_eq_right_of_eq_false _ _ (eq_false hb1)], fun _ _ _ => rfl⟩
  obtain ⟨u2, hS2, hu2_pw, hu2_pr⟩ := stmtGf2MulMod_spec (base := 44) (rK := 4) (rF := 7) (rPow2K := 5)
    (rA := 37) (rB := 34) (rOut := 37) (r := R) (B := B) (x := w) (rg := u1) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (hS1.validRegs hB0 hvr1')
    (by rw [hu1_pr 4 (by omega) (by omega), hk_r]; omega)
    (by rw [hu1_pr 5 (by omega) (by omega), hu1_pr 4 (by omega) (by omega), hp_r, hk_r])
    (by rw [hu1_pr 4 (by omega) (by omega), hu1_pr 7 (by omega) (by omega), hk_r, hf_r]; exact hf1)
    (by rw [hu1_pr 4 (by omega) (by omega), hu1_pr 7 (by omega) (by omega), hk_r, hf_r]; exact hf2)
    (by rw [hu1_pr 4 (by omega) (by omega), hk_r]; exact hPow2K1_lt)
    (by rw [hu1_pr 37 (by omega) (by omega), hu1_pr 4 (by omega) (by omega),
      hk_r, hConnPr 37 (by omega) (by omega), hs1_pow]; exact hPowLt)
  let u3 := updateReg R B u2 38 (u2 38 + 1)
  have hBig : LSBigStep R B w nlTE_sStep rg1 u3 := .seq hS1 (.seq hS2 (.inc 38 u2))
  have hEqSt : ∀ l < 44, (l ≤ 35 ∨ 40 ≤ l) → u3 l = st l := fun l hl _ => by
    dsimp only [u3]
    rw [updateReg_ne (by omega), hu2_pr l hl (by omega), hu1_pr l hl (by omega), hConnPr l hl (by omega)]
  have hEqPr : ∀ l < 44, (l ≤ 35 ∨ 40 ≤ l) → u3 l = rg0 l := fun l hl hrg => (hEqSt l hl hrg).trans (hSpr l hl hrg)
  have hIdx' : u3 38 = st 38 + 1 := by
    have := (hvr1' 31).1 (by omega); rw [hConnPr 31 (by omega) (by omega), nlteFixed_r31 hFxS] at this; dsimp only [u3]
    rw [updateReg_same (by omega), hu2_pr 38 (by omega) (by omega), hu1_pr 38 (by omega) (by omega),
      hConnPr 38 (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨u3, hBig, ⟨hBig.validRegs hB0 hvr1', nlteFixed_of_agree hFxS fun j hj _ => hEqSt j (by omega) (by omega),
    hEqPr 34 (by omega) (by omega), by rw [hIdx']; exact hltVV, fun i hi heq => ?_, hEqPr⟩, hIdx'⟩
  have hi_eq : i = st 38 + 1 := heq.trans hIdx'; subst hi_eq
  have hbEq : rg1 39 = (if bFin ⟨st 38, hltVV⟩ then 1 else 0) := by rw [hBitOut, hEvalConn (st 38) hltVV]
  dsimp only [streamGF2PolyEvalPrefix, u3]; exact ⟨by
      rw [updateReg_ne (by omega), hu2_pr 36 (by omega) (by omega), hu1_acc, hbEq,
        hConnPr 36 (by omega) (by omega), hConnPr 37 (by omega) (by omega), hs1_acc, hs1_pow]
      cases bFin ⟨st 38, hltVV⟩ <;> simp,
    by rw [updateReg_ne (by omega), hu2_pw, hu1_pr 4 (by omega) (by omega), hu1_pr 7 (by omega) (by omega),
        hu1_pr 37 (by omega) (by omega), hu1_pr 34 (by omega) (by omega), hk_r, hf_r,
        hConnPr 37 (by omega) (by omega), hConnPr 34 (by omega) (by omega), hs1_pow, hSal]⟩
private theorem nlTE_innerRun {M : NLMachine} (hM : M.WellFormed) {R B : Nat}
    (p : NLTEParams) (w eWord : Word) (bFin : Fin p.vv → Bool)
    (hR_conn : 44 + nlEvalConnScratch (nlTE_eOracle M hM) ≤ R) (hR64 : 64 ≤ R)
    (hB_e : lsRegBound (max 1 (nlTE_eOracle M hM).minExp) w.length ≤ B)
    (hk2 : 2 ≤ p.k_w) (hf1 : 2 ^ p.k_w ≤ p.f_w) (hf2 : p.f_w < 2 ^ (p.k_w + 1))
    (hPow2K1_lt : 2 ^ (p.k_w + 1) < B) (hV_sq_lt : p.v * p.v < B)
    (heAgree : ∀ rc, NLTEFixed p rc → ∀ (rg' : Nat → Nat) (m : Nat),
      (∀ j < 44, j ≠ 39 → rg' j = rc j) → m < rc 30 * rc 30 →
      (if rg' 10 + rg' 11 = w.length ∧ rg' 29 = lsRegBound M.spaceExp (rg' 11) ∧ rg' 30 = M.configCount (rg' 11) then
        nlStep M.prog M.numRegs (rg' 29) (w.drop (rg' 10)) (m / rg' 30) (m % rg' 30) else false) =
      OracleCircuit.lookup eWord m)
    (hEvalConn : ∀ idx (hidx : idx < p.vv), OracleCircuit.lookup (evalConn eWord p.v p.v) idx = bFin ⟨idx, hidx⟩)
    (P : List NLInstr) (off : Nat) (rg : Nat → Nat)
    (hAtI : NLBlockAt P off (nlTE_bInner M hM)) (hExI : off + (nlTE_bInner M hM).length < P.length)
    (hvrI : ValidRegs B R rg) (hFxI : NLTEFixed p rg) (hidx0 : rg 38 = 0) (hacc0 : rg 36 = 0) (hpow0 : rg 37 = 1) :
    (∀ k cOut, NLBlockSteps P R B w off (off + (nlTE_bInner M hM).length) k (encodeCfg B R off rg) cOut →
      pcOf B R cOut = off + (nlTE_bInner M hM).length →
      (decodeRegs B R cOut) 36 = streamGF2PolyEval p.k_w p.f_w bFin (rg 34) ∧
      ∀ l < 44, (l ≤ 35 ∨ 40 ≤ l) → (decodeRegs B R cOut) l = rg l) ∧
    ∃ k rg', NLBlockSteps P R B w off (off + (nlTE_bInner M hM).length) k
      (encodeCfg B R off rg) (encodeCfg B R (off + (nlTE_bInner M hM).length) rg') ∧
      ValidRegs B R rg' ∧ rg' 36 = streamGF2PolyEval p.k_w p.f_w bFin (rg 34) ∧
      ∀ l < 44, (l ≤ 35 ∨ 40 ≤ l) → rg' l = rg l := by
  have hB0 : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hPow2K1_lt
  have hbConnV : NLBlockValid R 0 (nlEvalConnBlock (nlTE_eOracle M hM) 44 30 30 38 39) := nlBlockValid_mono
    hR_conn le_rfl (nlEvalConnBlock_valid (nlTE_eOracle M hM) (by omega) (by omega) (by omega) (by omega))
  have hsStepV := nlTE_sStep_valid hR64; have hk0_ne : p.k_w ≠ 0 := by omega
  have hInitI : NLTEInvI R B p bFin rg rg := ⟨hvrI, hFxI, rfl, by omega, fun i hi hEq => by
    have hi0 : i = 0 := hEq.trans hidx0; subst hi0; dsimp only [streamGF2PolyEvalPrefix]
    rw [ite_eq_right_of_eq_false _ _ (eq_false hk0_ne), hacc0, hpow0]; exact ⟨rfl, rfl⟩, fun _ _ _ => rfl⟩
  let bC := nlEvalConnBlock (nlTE_eOracle M hM) 44 30 30 38 39; let bS := nlTE_sStep.compile.map NLInstr.det
  have hAtWhile : NLBlockAt P off (nlWhileLt 38 31 (nlSeq bC bS)) := hAtI
  have hExWhile : off + (nlWhileLt 38 31 (nlSeq bC bS)).length < P.length := hExI
  have hBodyLen : off + 1 + (bC.length + bS.length) + 1 < P.length := by
    have h1 := hExWhile; rw [nlWhileLt_length, nlSeq_length] at h1; simpa only [Nat.add_assoc] using h1
  refine ⟨fun k cOut hSt hpc => ?_, ?_⟩
  · obtain ⟨hInvEnd, _⟩ := nlBlockSteps_whileLt_sound hB0 w
      (nlBlockValid_seq hbConnV (nlBlock_of_lsStmt_valid hsStepV)) hAtWhile hExWhile (NLTEInvI R B p bFin rg)
      (fun st k1 cMid hvrSt hInvS hltSt hBSt hpcM => by
        have hltVV : st 38 < p.vv := by rwa [nlteFixed_r31 hInvS.2.1] at hltSt
        have hvS : st 30 = p.v := nlteFixed_r30 hInvS.2.1; rw [nlSeq_length] at hpcM
        obtain ⟨_, _, cMid1, hsA, hpcA, hsB⟩ := nlBlockSteps_seq2_sound hB0 w hbConnV
          (nlBlock_of_lsStmt_valid hsStepV) (nlBlockAt_whileLt_body hAtWhile) hBSt (pcOf_encodeCfg hB0 R _ _)
          (by rw [nlSeq_length]; exact hpcM)
        obtain ⟨hBitOut, hConnPr⟩ := nlEvalConnBlock_sound (nlTE_eOracle M hM) (by omega) (by omega) (by omega)
          (by omega) (by omega) hR_conn hB_e hvrSt (by rwa [hvS]) (heAgree st hInvS.2.1)
          (nlBlockAt_seq_left (nlBlockAt_whileLt_body hAtWhile)) hsA hpcA
        let rg1 := decodeRegs B R cMid1; have hcM1 : cMid1 = encodeCfg B R (off + 1 + bC.length) rg1 := by
          dsimp [rg1]; rw [← hpcA]; exact (encodeCfg_decode hB0 R cMid1).symm
        obtain ⟨uEnd, hStepE, hInvNext, _⟩ := nlTE_innerStep p w eWord bFin hR64 hk2 hf1 hf2 hPow2K1_lt
          hEvalConn rg st rg1 hInvS hltVV (validRegs_decodeRegs hB0 R cMid1) (by dsimp [rg1]; rw [hBitOut, hvS]) hConnPr
        rw [nlBlock_of_lsStmt_sound hB0 (validRegs_decodeRegs hB0 R cMid1) hsStepV hStepE
          (nlBlockAt_seq_right (nlBlockAt_whileLt_body hAtWhile)) (hcM1 ▸ hsB)
          (by simpa only [Nat.add_assoc] using hpcM)]
        exact hInvNext) k rg cOut hvrI hInitI hSt hpc
    have hIdxEq : decodeRegs B R cOut 38 = p.vv := by have := nlteFixed_r31 hInvEnd.2.1; have := hInvEnd.2.2.2.1; omega
    exact ⟨(hInvEnd.2.2.2.2.1 p.vv le_rfl hIdxEq.symm).1, hInvEnd.2.2.2.2.2⟩
  · obtain ⟨k, rg', hSt, hInvEnd, _⟩ := nlBlockSteps_whileLt_complete hB0 w hAtWhile hExWhile (NLTEInvI R B p bFin rg)
      (fun st hvrSt hInvS hltSt => by
        have hltVV : st 38 < p.vv := by rwa [nlteFixed_r31 hInvS.2.1] at hltSt
        have hvS : st 30 = p.v := nlteFixed_r30 hInvS.2.1
        obtain ⟨k1, rg1, hConn, hvr1', hBitOut, hConnPr⟩ := nlEvalConnBlock_complete (nlTE_eOracle M hM)
          (by omega) (by omega) (by omega) (by omega) (by omega) hR_conn hB_e hvrSt (by rwa [hvS])
          (heAgree st hInvS.2.1) (nlBlockAt_seq_left (nlBlockAt_whileLt_body hAtWhile)) (by dsimp [bC, bS] at *; omega)
        obtain ⟨uEnd, hStepE, hInvNext, hIdxNext⟩ := nlTE_innerStep p w eWord bFin hR64 hk2 hf1 hf2 hPow2K1_lt
          hEvalConn rg st rg1 hInvS hltVV hvr1' (by rw [hBitOut, hvS]) hConnPr
        obtain ⟨k2, hBlkE⟩ := nlBlock_of_lsStmt_complete hB0 hvr1' hsStepV hStepE
          (nlBlockAt_seq_right (nlBlockAt_whileLt_body hAtWhile)) (by dsimp [bC, bS] at *; omega)
        exact ⟨k1 + k2, uEnd, nlBlockSteps_seq_cfg hConn hBlkE, hInvNext.1, hInvNext, by
          have hvvS : st 31 = p.vv := nlteFixed_r31 hInvS.2.1; rw [nlteFixed_r31 hInvNext.2.1, hvvS, hIdxNext]; omega⟩)
      rg hvrI hInitI
    have hIdxEq : rg' 38 = p.vv := by have := nlteFixed_r31 hInvEnd.2.1; have := hInvEnd.2.2.2.1; omega
    exact ⟨k, rg', hSt, hInvEnd.1, (hInvEnd.2.2.2.2.1 p.vv le_rfl hIdxEq.symm).1, hInvEnd.2.2.2.2.2⟩
private theorem nlTE_pre_spec {R B : Nat} (p : NLTEParams) (w : Word) (pairs_w : List (Nat × Nat))
    (hR64 : 64 ≤ R) (hB3 : 3 ≤ B) (hPowB : 2 ^ p.k_w ≤ B) (_ : p.vv < B)
    (hXSum_le : p.p9 + 2 * p.rr_w * p.k_w ≤ p.p10) (hp10_B : p.p10 < B)
    (hsPairs : ∀ j < p.rr_w, pairs_w.getD j (0, 0) = (bitsToNat ((w.drop (p.p9 + 2 * j * p.k_w)).take p.k_w),
       bitsToNat ((w.drop (p.p9 + (2 * j + 1) * p.k_w)).take p.k_w)))
    (rg : Nat → Nat) (hvrG : ValidRegs B R rg) (hFxG : NLTEFixed p rg)
    (hposG : rg 33 = p.p9 + 2 * rg 32 * p.k_w) (hlt : rg 32 < p.rr_w) :
    ∃ stPre, LSBigStep R B w nlTE_sPre rg stPre ∧ ValidRegs B R stPre ∧ NLTEFixed p stPre ∧
      stPre 34 = (pairs_w.getD (rg 32) (0, 0)).1 ∧ stPre 35 = (pairs_w.getD (rg 32) (0, 0)).2 ∧
      stPre 36 = 0 ∧ stPre 37 = 1 ∧ stPre 38 = 0 ∧ stPre 33 = p.p9 + 2 * (rg 32 + 1) * p.k_w ∧
      ∀ l < 44, (l ≤ 32 ∨ 39 ≤ l) → stPre l = rg l := by
  have ⟨hB0, hB2⟩ : 0 < B ∧ 2 ≤ B := (by omega); have hPair := hsPairs (rg 32) hlt
  have hPos_bound : rg 33 + p.k_w ≤ p.p10 := by rw [hposG]; nlinarith [Nat.le_of_lt hlt]
  obtain ⟨u1, hBN1, hu1_a, hu1_p⟩ := stmtBitsToNat_spec (base := 44) (rOff := 33) (rLen := 4) (rOut := 34)
    (r := R) (B := B) (x := w) (rg := rg) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hvrG (by omega) (by rw [hFxG.1]; omega) (by rw [hFxG.1]; exact hPowB)
  let u2 := updateReg R B u1 33 (u1 33 + u1 4); have hu2_pos : u2 33 = p.p9 + (2 * rg 32 + 1) * p.k_w := by
    dsimp [u2]; rw [updateReg_same (by omega), hu1_p 33 (by omega) (by omega), hu1_p 4 (by omega) (by omega),
      hposG, hFxG.1, Nat.mod_eq_of_lt (by omega)]; ring
  have hu2_bnd : u2 33 + p.k_w ≤ p.p10 := by
    rw [hu2_pos, show p.p9 + (2 * rg 32 + 1) * p.k_w + p.k_w = p.p9 + 2 * (rg 32 + 1) * p.k_w by ring]; nlinarith [hlt]
  have hu2_4 : u2 4 = p.k_w := by dsimp [u2]; rw [updateReg_ne (by omega), hu1_p 4 (by omega) (by omega), hFxG.1]
  obtain ⟨u3, hBN2, hu3_y, hu3_p⟩ := stmtBitsToNat_spec (base := 44) (rOff := 33) (rLen := 4) (rOut := 35)
    (r := R) (B := B) (x := w) (rg := u2) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (validRegs_updateReg hB0 (hBN1.validRegs hB0 hvrG) 33 _) (by omega)
    (by rw [hu2_4]; omega) (by rw [hu2_4]; exact hPowB)
  let ssT : List LSStmt := [.add 33 33 4, .setConst 36 0, .setConst 37 1, .setConst 38 0]
  let u7 := lsRunList R B w u3 ssT; have hBig : LSBigStep R B w nlTE_sPre rg u7 :=
    .seq hBN1 (.seq (.add _ _ _ u1) (.seq hBN2 (lsRunList_step ssT (by simp [ssT]) _)))
  have hEqPr : ∀ l < 44, (l ≤ 32 ∨ 39 ≤ l) → u7 l = rg l := fun l hl _ => by
    dsimp [u7, ssT]; lsrun_tac
    rw [hu3_p l hl (by omega)]; dsimp [u2]; rw [updateReg_ne (by omega), hu1_p l hl (by omega)]
  refine ⟨u7, hBig, hBig.validRegs hB0 hvrG, nlteFixed_of_agree hFxG fun j hj _ => hEqPr j (by omega) (by omega),
    by dsimp [u7, ssT]; lsrun_tac; rw [hu3_p 34 (by omega) (by omega)]; dsimp [u2]
       rw [updateReg_ne (by omega), hu1_a, hposG, hFxG.1, hPair],
    by dsimp [u7, ssT]; lsrun_tac; rw [hu3_y, hu2_pos, hu2_4]; exact (congrArg Prod.snd hPair).symm,
    by dsimp [u7, ssT]; lsrun_tac; exact Nat.zero_mod B,
    by dsimp [u7, ssT]; lsrun_tac; exact Nat.mod_eq_of_lt (by omega),
    by dsimp [u7, ssT]; lsrun_tac; exact Nat.zero_mod B, by
      dsimp [u7, ssT]; lsrun_tac; rw [hu3_p 33 (by omega) (by omega), hu3_p 4 (by omega) (by omega), hu2_pos, hu2_4,
        Nat.mod_eq_of_lt (by omega)]; ring, hEqPr⟩
private def NLTEInvO (R B : Nat) (p : NLTEParams) (bFin : Fin p.vv → Bool)
    (pairs_w : List (Nat × Nat)) (rg : Nat → Nat) : Prop :=
  ValidRegs B R rg ∧ NLTEFixed p rg ∧ rg 32 ≤ p.rr_w ∧ rg 33 = p.p9 + 2 * rg 32 * p.k_w ∧ (rg 40 = 1 ↔ ∀ j < rg 32,
    streamGF2PolyEval p.k_w p.f_w bFin (pairs_w.getD j (0, 0)).1 = (pairs_w.getD j (0, 0)).2)
private theorem nlTE_post_spec {R B : Nat} (p : NLTEParams) (w : Word) (bFin : Fin p.vv → Bool)
    (pairs_w : List (Nat × Nat)) (hR64 : 64 ≤ R) (hrr_B : p.rr_w < B) (hB0 : 0 < B)
    {st st1 rg2 : Nat → Nat} (hInvS : NLTEInvO R B p bFin pairs_w st)
    (hltJ : st 32 < p.rr_w) (hvr2S : ValidRegs B R rg2)
    (ha1 : st1 34 = (pairs_w.getD (st 32) (0, 0)).1) (hy1 : st1 35 = (pairs_w.getD (st 32) (0, 0)).2)
    (hpos1 : st1 33 = p.p9 + 2 * (st 32 + 1) * p.k_w) (hpr1 : ∀ l < 44, (l ≤ 32 ∨ 39 ≤ l) → st1 l = st l)
    (hInnAcc : rg2 36 = streamGF2PolyEval p.k_w p.f_w bFin (st1 34))
    (hInnPr : ∀ l < 44, (l ≤ 35 ∨ 40 ≤ l) → rg2 l = st1 l) :
    ∃ uEnd, LSBigStep R B w nlTE_sPost rg2 uEnd ∧ NLTEInvO R B p bFin pairs_w uEnd ∧ uEnd 32 = st 32 + 1 := by
  obtain ⟨uEnd, hPostS, hPostO, hPostJ, hPostPr⟩ : ∃ uEnd, LSBigStep R B w nlTE_sPost rg2 uEnd ∧
      uEnd 40 = (if rg2 36 = rg2 35 then rg2 40 else 0) ∧ uEnd 32 = (rg2 32 + 1) % B ∧
      ∀ l < 44, l ≠ 40 → l ≠ 32 → uEnd l = rg2 l := by
    by_cases hEq : rg2 36 = rg2 35
    · let u := updateReg R B rg2 32 (rg2 32 + 1)
      exact ⟨u, .seq (.ifEqTrue hEq (.skip rg2)) (.inc 32 rg2),
        by dsimp [u]; rw [ite_eq_left_of_eq_true _ _ (eq_true hEq), updateReg_ne (by omega)],
        by dsimp [u]; rw [updateReg_same (by omega)], fun _ _ _ h2 => updateReg_ne h2 rg2⟩
    · let u1 := updateReg R B rg2 40 0; let u := updateReg R B u1 32 (u1 32 + 1)
      exact ⟨u, .seq (.ifEqFalse hEq (.setConst 40 0 rg2)) (.inc 32 u1),
        by dsimp [u, u1]
           rw [ite_eq_right_of_eq_false _ _ (eq_false hEq), updateReg_ne (by omega),
             updateReg_same (by omega), Nat.zero_mod],
        by dsimp [u, u1]; simp (disch := omega) only [updateReg_same, updateReg_ne],
        fun _ _ _ _ => by dsimp [u, u1]; simp (disch := omega) only [updateReg_ne]⟩
  have hFxEnd : NLTEFixed p uEnd := nlteFixed_of_agree hInvS.2.1 fun j hj _ => by
    rw [hPostPr j (by omega) (by omega) (by omega), hInnPr j (by omega) (by omega), hpr1 j (by omega) (by omega)]
  have hJ_eq : uEnd 32 = st 32 + 1 := by
    rw [hPostJ, hInnPr 32 (by omega) (by omega), hpr1 32 (by omega) (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨uEnd, hPostS, ⟨hPostS.validRegs hB0 hvr2S, hFxEnd, by rw [hJ_eq]; exact hltJ,
    by rw [hPostPr 33 (by omega) (by omega) (by omega), hInnPr 33 (by omega) (by omega), hpos1, hJ_eq], ?_⟩, hJ_eq⟩
  rw [hJ_eq, hPostO, hInnAcc, ha1, hInnPr 35 (by omega) (by omega), hy1,
    hInnPr 40 (by omega) (by omega), hpr1 40 (by omega) (by omega)]
  exact ⟨fun hu j hj => by
      split_ifs at hu with heq
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl; exact hInvS.2.2.2.2.mp hu j h; exact heq,
    fun hall => by
      rw [ite_eq_left_of_eq_true _ _ (eq_true (hall (st 32) (Nat.lt_succ_self _)))]
      exact hInvS.2.2.2.2.mpr fun j hj => hall j (by omega)⟩
private theorem nlTE_evalConn_agree (M : NLMachine) (hM : M.WellFormed) (xv : Word) :
    let BM := lsRegBound M.spaceExp xv.length; let V := M.configCount xv.length
    let eWord : Word := (List.range (V * V)).map fun m => nlStep M.prog M.numRegs BM xv (m / V) (m % V)
    ∀ idx, idx < (V + 1) * V →
      OracleCircuit.lookup (evalConn eWord V V) idx = OracleCircuit.lookup (reachTranscriptVec M xv) idx :=
  fun idx hidx => by
  have hV_pos : 0 < M.configCount xv.length := Nat.mul_pos hM.1 (Nat.pow_pos (lsRegBound_pos _ _))
  have hidx' : idx < M.configCount xv.length * (M.configCount xv.length + 1) := by rw [Nat.mul_comm]; exact hidx
  rw [evalConn_lookup_graphReachBool _ (M.configCount xv.length) (M.configCount xv.length) idx,
    ite_eq_left_of_eq_true _ _ (eq_true ⟨hV_pos, Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul hidx')⟩)]
  dsimp [OracleCircuit.lookup, reachTranscriptVec]
  rw [List.getElem?_eq_getElem (by simp [hidx]), Option.getD_some, List.getElem_map, List.getElem_range]
  refine congrArg (fun edge => graphReachBool edge (M.configCount xv.length) (idx / M.configCount xv.length) 0
    (idx % M.configCount xv.length)) (funext fun u => funext fun v => ?_)
  by_cases huv : u < M.configCount xv.length ∧ v < M.configCount xv.length
  · have hm : u * M.configCount xv.length + v < M.configCount xv.length * M.configCount xv.length := by
      nlinarith [huv.1, huv.2]
    try simp only [OracleCircuit.lookup]
    rw [List.getElem?_eq_getElem (by simp [hm]), Option.getD_some, List.getElem_map, List.getElem_range,
      Nat.add_comm (u * M.configCount xv.length) v, Nat.mul_comm u (M.configCount xv.length),
      Nat.add_mul_div_left _ _ hV_pos, Nat.div_eq_of_lt huv.2, Nat.zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt huv.2]
    simp only [huv.1, huv.2, and_self, decide_true, Bool.true_and]
  · cases hs : nlStep M.prog M.numRegs (lsRegBound M.spaceExp xv.length) xv u v
    · simp [decide_eq_false huv]
    · have hlt := nlStep_lt M.prog M.numRegs (lsRegBound M.spaceExp xv.length) xv hs; exact absurd ⟨hlt.1, hlt.2⟩ huv
private theorem nlTE_outerRun {M : NLMachine} (hM : M.WellFormed) {R B : Nat}
    (p : NLTEParams) (w eWord : Word) (bFin : Fin p.vv → Bool) (pairs_w : List (Nat × Nat))
    (hR_conn : 44 + nlEvalConnScratch (nlTE_eOracle M hM) ≤ R) (hR64 : 64 ≤ R)
    (hB_e : lsRegBound (max 1 (nlTE_eOracle M hM).minExp) w.length ≤ B)
    (hk2 : 2 ≤ p.k_w) (hf1 : 2 ^ p.k_w ≤ p.f_w) (hf2 : p.f_w < 2 ^ (p.k_w + 1))
    (hPow2K1_lt : 2 ^ (p.k_w + 1) < B) (hV_sq_lt : p.v * p.v < B) (hVV_lt : p.vv < B)
    (hrr_B : p.rr_w < B) (hXSum_le : p.p9 + 2 * p.rr_w * p.k_w ≤ p.p10) (hp10_B : p.p10 < B)
    (hsPairs : ∀ j < p.rr_w, pairs_w.getD j (0, 0) = (bitsToNat ((w.drop (p.p9 + 2 * j * p.k_w)).take p.k_w),
       bitsToNat ((w.drop (p.p9 + (2 * j + 1) * p.k_w)).take p.k_w)))
    (heAgree : ∀ rc, NLTEFixed p rc → ∀ (rg' : Nat → Nat) (m : Nat),
      (∀ j < 44, j ≠ 39 → rg' j = rc j) → m < rc 30 * rc 30 →
      (if rg' 10 + rg' 11 = w.length ∧ rg' 29 = lsRegBound M.spaceExp (rg' 11) ∧ rg' 30 = M.configCount (rg' 11) then
        nlStep M.prog M.numRegs (rg' 29) (w.drop (rg' 10)) (m / rg' 30) (m % rg' 30) else false) =
      OracleCircuit.lookup eWord m)
    (hEvalConn : ∀ idx (hidx : idx < p.vv), OracleCircuit.lookup (evalConn eWord p.v p.v) idx = bFin ⟨idx, hidx⟩)
    (P : List NLInstr) (off : Nat) (rgS : Nat → Nat) (hbInnerV : NLBlockValid R 0 (nlTE_bInner M hM))
    (hAtOuter : NLBlockAt P off (nlTE_bOuter M hM)) (hExOuter : off + (nlTE_bOuter M hM).length < P.length)
    (hvrS : ValidRegs B R rgS) (hInvO : NLTEInvO R B p bFin pairs_w rgS) :
    (∀ k cOut, NLBlockSteps P R B w off (off + (nlTE_bOuter M hM).length) k (encodeCfg B R off rgS) cOut →
      pcOf B R cOut = off + (nlTE_bOuter M hM).length → decodeRegs B R cOut 40 = 1 →
      ∀ j < p.rr_w, streamGF2PolyEval p.k_w p.f_w bFin (pairs_w.getD j (0, 0)).1 = (pairs_w.getD j (0, 0)).2) ∧
    ((∀ j < p.rr_w, streamGF2PolyEval p.k_w p.f_w bFin (pairs_w.getD j (0, 0)).1 = (pairs_w.getD j (0, 0)).2) →
      ∃ k rgO, NLBlockSteps P R B w off (off + (nlTE_bOuter M hM).length) k
        (encodeCfg B R off rgS) (encodeCfg B R (off + (nlTE_bOuter M hM).length) rgO) ∧
        ValidRegs B R rgO ∧ rgO 40 = 1) := by
  have hB0 : 0 < B := lt_of_le_of_lt (Nat.zero_le _) hPow2K1_lt; have hPowK_lt : 2 ^ p.k_w ≤ B :=
    le_of_lt (lt_trans (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)) hPow2K1_lt)
  have hsPreV := nlTE_sPre_valid hR64; have hsPostV := nlTE_sPost_valid hR64
  let bPre := nlTE_sPre.compile.map NLInstr.det; let bPost := nlTE_sPost.compile.map NLInstr.det
  have hAtWhile : NLBlockAt P off (nlWhileLt 32 8 (nlSeq bPre (nlSeq (nlTE_bInner M hM) bPost))) := hAtOuter
  have hExWhile : off + (nlWhileLt 32 8 (nlSeq bPre (nlSeq (nlTE_bInner M hM) bPost))).length < P.length := hExOuter
  have hExBody : off + 1 + (bPre.length + ((nlTE_bInner M hM).length + bPost.length)) + 1 < P.length := by
    have h1 := hExWhile; rw [nlWhileLt_length, nlSeq_length, nlSeq_length] at h1; simpa only [Nat.add_assoc] using h1
  refine ⟨fun k cOut hStepsO hpcM hOutM => ?_, fun hAll' => ?_⟩
  · obtain ⟨hInvOEnd, _⟩ := nlBlockSteps_whileLt_sound hB0 w
      (nlBlockValid_seq (nlBlock_of_lsStmt_valid hsPreV) (nlBlockValid_seq hbInnerV (nlBlock_of_lsStmt_valid hsPostV)))
      hAtWhile hExWhile (NLTEInvO R B p bFin pairs_w) (fun st k1 cMidB hvrSt hInvS hltJ hBSt hpcB => by
        have hltJ' : st 32 < p.rr_w := by rwa [nlteFixed_r8 hInvS.2.1] at hltJ
        obtain ⟨st1, hPreS, hvr1S, hFx1, ha1, hy1, _, _, hidx1, hpos1, hpr1⟩ := nlTE_pre_spec p w pairs_w hR64
          (by omega) hPowK_lt hVV_lt hXSum_le hp10_B hsPairs st hvrSt hInvS.2.1 hInvS.2.2.2.1 hltJ'
        have hpcB_orig := hpcB; rw [nlSeq_length, nlSeq_length] at hpcB
        have hpcB_post : pcOf B R cMidB = (off + 1 + bPre.length + (nlTE_bInner M hM).length) + bPost.length := by
          simpa only [Nat.add_assoc] using hpcB
        obtain ⟨_, hStepsTail⟩ := nlBlockSteps_det_seq2_sound hB0 w hsPreV (nlBlockValid_seq hbInnerV
          (nlBlock_of_lsStmt_valid hsPostV)) (nlBlockAt_whileLt_body hAtWhile) hvrSt hPreS hBSt hpcB_orig
        obtain ⟨_, _, cMidI, hsI, hpcI, hsPost⟩ := nlBlockSteps_seq2_sound hB0 w hbInnerV
          (nlBlock_of_lsStmt_valid hsPostV) (nlBlockAt_seq_right (nlBlockAt_whileLt_body hAtWhile))
          hStepsTail (pcOf_encodeCfg hB0 R _ _) (by rw [nlSeq_length, ← Nat.add_assoc]; exact hpcB_post)
        obtain ⟨hInnAcc, _⟩ := nlTE_innerRun hM p w eWord bFin hR_conn hR64 hB_e hk2 hf1 hf2 hPow2K1_lt hV_sq_lt
          heAgree hEvalConn P _ st1 (nlBlockAt_seq_left (nlBlockAt_seq_right (nlBlockAt_whileLt_body hAtWhile)))
          (by omega) hvr1S hFx1 hidx1 ‹_› ‹_›
        obtain ⟨hInnAcc', hInnPr'⟩ := hInnAcc _ _ hsI hpcI; let rg2 := decodeRegs B R cMidI
        have hvr2S := validRegs_decodeRegs hB0 R cMidI
        have hcMI : cMidI = encodeCfg B R (off + 1 + bPre.length + (nlTE_bInner M hM).length) rg2 := by
          dsimp [rg2]; rw [← hpcI]; exact (encodeCfg_decode hB0 R cMidI).symm
        obtain ⟨uEnd, hPostS, hInvNext, _⟩ := nlTE_post_spec p w bFin pairs_w hR64 hrr_B hB0 hInvS hltJ' hvr2S
          ha1 hy1 hpos1 hpr1 hInnAcc' hInnPr'
        rw [nlBlock_of_lsStmt_sound hB0 hvr2S hsPostV hPostS
          (nlBlockAt_seq_right (nlBlockAt_seq_right (nlBlockAt_whileLt_body hAtWhile))) (hcMI ▸ hsPost) hpcB_post]
        exact hInvNext) k rgS cOut hvrS hInvO hStepsO hpcM
    have hJ_end : decodeRegs B R cOut 32 = p.rr_w := by have := nlteFixed_r8 hInvOEnd.2.1; have := hInvOEnd.2.2.1; omega
    have hAll := hInvOEnd.2.2.2.2.mp hOutM; rwa [hJ_end] at hAll
  · obtain ⟨kO, rgO, hOuterStepC, hInvOEnd, _⟩ := nlBlockSteps_whileLt_complete hB0 w hAtWhile hExWhile
      (NLTEInvO R B p bFin pairs_w) (fun st hvrSt hInvS hltJ => by
        have hltJ' : st 32 < p.rr_w := by rwa [nlteFixed_r8 hInvS.2.1] at hltJ
        obtain ⟨st1, hPreS, hvr1S, hFx1, ha1, hy1, _, _, hidx1, hpos1, hpr1⟩ := nlTE_pre_spec p w pairs_w hR64
          (by omega) hPowK_lt hVV_lt hXSum_le hp10_B hsPairs st hvrSt hInvS.2.1 hInvS.2.2.2.1 hltJ'
        obtain ⟨k1, hB1⟩ := nlBlock_of_lsStmt_complete hB0 hvrSt hsPreV hPreS
          (nlBlockAt_seq_left (nlBlockAt_whileLt_body hAtWhile)) (by dsimp [bPre, bPost] at *; omega)
        obtain ⟨_, ⟨k2, rg2, hInn, hvr2S, hInnAcc, hInnPr⟩⟩ := nlTE_innerRun hM p w eWord bFin hR_conn hR64 hB_e hk2
          hf1 hf2 hPow2K1_lt hV_sq_lt heAgree hEvalConn P _ st1 (nlBlockAt_seq_left (nlBlockAt_seq_right
            (nlBlockAt_whileLt_body hAtWhile))) (by dsimp [bPre, bPost] at *; omega) hvr1S hFx1 hidx1 ‹_› ‹_›
        obtain ⟨uEnd, hPostS, hInvNext, hJNext⟩ := nlTE_post_spec p w bFin pairs_w hR64 hrr_B hB0 hInvS hltJ' hvr2S
          ha1 hy1 hpos1 hpr1 hInnAcc hInnPr
        obtain ⟨k3, hB3'⟩ := nlBlock_of_lsStmt_complete hB0 hvr2S hsPostV hPostS
          (nlBlockAt_seq_right (nlBlockAt_seq_right (nlBlockAt_whileLt_body hAtWhile)))
          (by dsimp [bPre, bPost] at *; omega)
        exact ⟨k1 + (k2 + k3), uEnd, nlBlockSteps_seq_cfg hB1 (nlBlockSteps_seq_cfg hInn hB3'), hInvNext.1, hInvNext, by
          rw [nlteFixed_r8 hInvNext.2.1, nlteFixed_r8 hInvS.2.1, hJNext]; exact Nat.sub_lt_sub_left hltJ' (by omega)⟩)
      rgS hvrS hInvO
    have hJ_end : rgO 32 = p.rr_w := by have := nlteFixed_r8 hInvOEnd.2.1; have := hInvOEnd.2.2.1; omega
    exact ⟨kO, rgO, hOuterStepC, hInvOEnd.1, hInvOEnd.2.2.2.2.mpr (by rw [hJ_end]; exact hAll')⟩

/-- **Padded-Packet `NL` Membership (`nlTupleEvalLang ∈ NL`):** For every well-formed `NLMachine` `M`,
`nlTupleEvalLang M` belongs to `InNL`, proved constructively via `nlEvalConnBlock` (`STCON` in `NL`) over the virtual
transition oracle `nlStepVirtualOracle`. -/
theorem nlTupleEvalLang_in_InNL (M : NLMachine) (hM : M.WellFormed) : InNL (nlTupleEvalLang M) := by
  let R := nlTupleEvalScratch M hM; have hR64 : 64 ≤ R := by dsimp [R, nlTupleEvalScratch]; omega
  have hR_conn : 44 + nlEvalConnScratch (nlTE_eOracle M hM) ≤ R := by dsimp [R, nlTupleEvalScratch]; omega
  have hsDecV := nlTE_sDec_valid hR64; have hsSetupV := nlTE_sSetup_valid M hR64
  have hbInnerV := nlTE_bInner_valid M hM; have hbOuterV := nlTE_bOuter_valid M hM
  have hbElseV : NLBlockValid R 0 [.det (.setConst 40 0 1)] :=
    nlBlockValid_singleton_det (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow])
  have hblkV : NLBlockValid R 0 (nlTupleEvalBlock M hM) :=
    nlBlockValid_seq (nlBlock_of_lsStmt_valid hsDecV) (nlBlockValid_ifEq (by omega) (by omega) (by omega)
      (nlBlockValid_seq (nlBlock_of_lsStmt_valid hsSetupV) hbOuterV) hbElseV)
  let E := max 3 (nlStepVirtualMinExp M + 1); have hE1 : 1 ≤ E := by omega
  let M' := nlBlockToMachine R E 40 41 (nlTupleEvalBlock M hM)
  refine ⟨M', nlBlockToMachine_wf hE1 (by omega) (by omega) hblkV, fun w => ?_⟩
  let B := lsRegBound E w.length; have hB0 : 0 < B := lsRegBound_pos E w.length
  have hB3 : lsRegBound 3 w.length ≤ B := lsRegBound_mono (by omega : 3 ≤ E) w.length
  have hB_nv : lsRegBound (nlStepVirtualMinExp M) w.length ≤ B := lsRegBound_mono (by omega) w.length
  have hB_e : lsRegBound (max 1 (nlTE_eOracle M hM).minExp) w.length ≤ B :=
    lsRegBound_mono (by dsimp [nlTE_eOracle, nlStepVirtualOracle, lsStmtToNLBitOracle]; omega) w.length
  obtain ⟨_, _, hCC_sq, hSpB, hNrB, hBMB, h2nB⟩ := nlStepVirtualMinExp_bounds M hM
  have hB2 : 2 ≤ B := le_trans (by omega) (lsRegBound_ge_add_two hE1 w.length)
  have hB4 : 4 ≤ B := (by decide : 4 ≤ 2 ^ 3).trans ((Nat.pow_le_pow_left (by omega) 3).trans hB3)
  have hPL_lt : M.prog.length < B := by
    have : M.prog.length ≤ M.prog.length * (lsRegBound M.spaceExp w.length) ^ M.numRegs :=
      Nat.le_mul_of_pos_right _ (Nat.pow_pos (lsRegBound_pos M.spaceExp w.length))
    have : M.configCount w.length ≤ M.configCount w.length * M.configCount w.length :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos hM.1 (Nat.pow_pos (lsRegBound_pos _ _)))
    have := le_trans (hCC_sq w.length) hB_nv; dsimp [NLMachine.configCount, lsConfigCount] at *; omega
  have hvr0 : ValidRegs B R zeroRegs := validRegs_zeroRegs hB0
  have hM'_acc : nlAcceptsFrom M' w (encodeCfg B R 0 zeroRegs) ↔
      ∃ k cOut, NLBlockSteps M'.prog R B w 0 (nlTupleEvalBlock M hM).length k (encodeCfg B R 0 zeroRegs) cOut ∧
        pcOf B R cOut = (nlTupleEvalBlock M hM).length ∧ decodeRegs B R cOut 40 = 1 := by
    simpa [B, Nat.zero_add] using nlBlockToMachine_acceptsFrom_iff (r := R) (spaceExp := E) (outReg := 40)
      (tmpReg := 41) hE1 (by omega) (by omega) (by omega) hblkV w hvr0
  rw [← encodeCfg_zero (B := lsRegBound E w.length) (r := R)]
  change _ ↔ nlAcceptsFrom M' w (encodeCfg B R 0 zeroRegs); rw [hM'_acc, ← Nat.zero_add (nlTupleEvalBlock M hM).length]
  let bMain := nlSeq ((nlTE_sSetup M).compile.map NLInstr.det) (nlTE_bOuter M hM)
  let bIf := nlIfEq 1 42 bMain [.det (.setConst 40 0 1)]; let o1 := (nlTE_sDec.compile.map NLInstr.det).length
  let o2 := ((nlTE_sSetup M).compile.map NLInstr.det).length
  have hAt : NLBlockAt M'.prog 0 (nlSeq (nlTE_sDec.compile.map NLInstr.det) bIf) := nlBlockAt_toMachine R E 40 41 _
  have hExMain : 0 + (nlTupleEvalBlock M hM).length < M'.prog.length := by simp [M', nlBlockToMachine]
  obtain ⟨sDecSt, hDecStep, hvrDec, _, hDecSpec⟩ := stmtDecodePaddedSuffix_spec (rOff := 0) (base := 1)
    (r := R) (B := B) (x := w) (rg := zeroRegs) (by omega) (by omega) hvr0 (Nat.zero_le _) hB3
  simp only [zeroRegs, List.drop_zero] at hDecSpec; let s1 := updateReg R B sDecSt 42 1
  have hvr1 := validRegs_updateReg hB0 hvrDec 42 1
  have hsDecStep : LSBigStep R B w nlTE_sDec zeroRegs s1 := .seq hDecStep (.setConst 42 1 sDecSt)
  have hs1_dec : ∀ j ≤ 28, s1 j = sDecSt j := fun j _ => updateReg_ne (by omega) sDecSt
  have hs1_1 : s1 42 = 1 := by dsimp [s1]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hB2]
  have hAtIf : NLBlockAt M'.prog (0 + o1) bIf := nlBlockAt_seq_right hAt
  have hlen_seq : (nlTupleEvalBlock M hM).length = (nlSeq (nlTE_sDec.compile.map NLInstr.det) bIf).length := rfl
  have hblk_len : (nlTupleEvalBlock M hM).length = o1 + bIf.length := nlSeq_length _ _
  cases hdp : decodePaddedPacket w with
  | none =>
      simp only [nlTupleEvalLang, hdp, Bool.false_eq_true, false_iff]; rintro ⟨k, cOut, hSteps, hpcOut, hOut1⟩
      rw [hlen_seq] at hSteps hpcOut
      obtain ⟨_, hSteps2⟩ := nlBlockSteps_det_seq2_sound hB0 w hsDecV (nlBlockValid_ifEq (by omega) (by omega)
        (by omega) (nlBlockValid_seq (nlBlock_of_lsStmt_valid hsSetupV) hbOuterV) hbElseV) hAt hvr0 hsDecStep
        hSteps hpcOut
      rw [hdp] at hDecSpec; dsimp only at hDecSpec; rw [nlSeq_length, ← Nat.add_assoc] at hpcOut
      obtain ⟨_, hElse⟩ := (nlBlockSteps_ifEq_sound hB0 w (nlBlockValid_seq (nlBlock_of_lsStmt_valid hsSetupV)
        hbOuterV) hbElseV hAtIf hvr1 hSteps2 hpcOut).2
        (by change s1 1 ≠ s1 42; rw [hs1_dec 1 (by omega), hDecSpec, hs1_1]; decide)
      have hpcOut_else : pcOf B R cOut = (0 + o1 + 1 + bMain.length + 1) + 1 := by
        rw [nlIfEq_length, List.length_singleton] at hpcOut; simp only [Nat.add_assoc] at hpcOut ⊢; exact hpcOut
      have hExElse : (0 + o1 + 1 + bMain.length + 1) + 1 < M'.prog.length := by
        rw [hblk_len, nlIfEq_length] at hExMain; simp only [List.length_singleton, Nat.add_assoc] at hExMain ⊢; omega
      have hEndElse : 0 + o1 + bIf.length = (0 + o1 + 1 + bMain.length + 1) + 1 := by
        dsimp [bIf]; rw [nlIfEq_length, List.length_singleton]; simp only [Nat.add_assoc]
      rw [hEndElse] at hElse; rw [nlBlockSteps_setConst_sound hB0 (by omega) hvr1 (nlBlockAt_branch2_right hAtIf)
        hExElse hElse hpcOut_else, updateReg_same (by omega), Nat.zero_mod] at hOut1; cases hOut1
  | some val =>
      have hdp' := hdp; dsimp [decodePaddedPacket] at hdp'; split_ifs at hdp' with hz
      · cases hd2 : decodeTuplePacket (w.drop (countLeadingOnes w + countLeadingZeros (w.drop (countLeadingOnes w))))
        with | none => rw [hd2] at hdp'; cases hdp' | some tp =>
            rcases tp with ⟨xv, k_w, f_w, rr_w, pairs_w⟩; rw [hd2] at hdp'; dsimp only at hdp'
            split_ifs at hdp' with hp
            · have hval_eq : val = (xv, k_w, f_w, rr_w, pairs_w, 2 ^ k_w) := (Option.some.inj hdp').symm
              subst hval_eq; simp only [nlTupleEvalLang, hdp]; rcases hp with ⟨hk2, _, hP_eq, hf1, hf2⟩
              rw [hdp] at hDecSpec; dsimp only at hDecSpec
              rcases hDecSpec with ⟨hsOk, hsK, hsP2K, hsP2K1, hsF, hsR, hsPdX, _, hsXSum, hDropXv, hsPLen, hsPairs⟩
              change sDecSt 4 = k_w at hsK; change sDecSt 5 = 2 ^ k_w at hsP2K
              change sDecSt 6 = 2 ^ (k_w + 1) at hsP2K1; change sDecSt 7 = f_w at hsF
              change sDecSt 8 = rr_w at hsR; change sDecSt 9 + 2 * rr_w * k_w = sDecSt 10 at hsPdX
              change sDecSt 10 + sDecSt 11 = w.length at hsXSum; change w.drop (sDecSt 10) = xv at hDropXv
              have hP_w : 2 ^ (k_w + 2) ≤ w.length := by have := countLeadingOnes_le_len w; omega
              have hPow2K1_lt : 2 ^ (k_w + 1) < B := by
                have : 2 ^ (k_w + 2) = 2 * 2 ^ (k_w + 1) := by rw [Nat.pow_succ]; ring
                have := lt_of_lt_of_le (by omega : w.length + 1 < 2 * w.length + 2)
                  (le_trans (le_of_lt (h2nB w.length)) hB_nv); omega
              let BM := lsRegBound M.spaceExp xv.length; let V := M.configCount xv.length; let VV := (V + 1) * V
              have hXLen_eq : s1 11 = xv.length := by
                rw [hs1_dec 11 (by omega), ← hDropXv, List.length_drop, ← hsXSum]; omega
              have hLe_nv : lsRegBound (nlStepVirtualMinExp M) xv.length ≤
                  lsRegBound (nlStepVirtualMinExp M) w.length :=
                Nat.pow_le_pow_left (by rw [← hXLen_eq, hs1_dec 11 (by omega)]; omega) _
              have hV_sq_B : V * V + 1 ≤ B := le_trans (hCC_sq xv.length) (le_trans hLe_nv hB_nv)
              have hV_pos : 0 < V := Nat.mul_pos hM.1 (Nat.pow_pos (lsRegBound_pos _ _))
              have hVV_lt_B : VV + 1 < B := by
                have h1 := lsRegBound_mono (by omega : nlStepVirtualMinExp M + 1 ≤ E) w.length
                have hExp : lsRegBound (nlStepVirtualMinExp M) w.length * 2 ≤ B := by
                  dsimp [lsRegBound] at h1 ⊢; rw [Nat.pow_succ] at h1
                  exact le_trans (Nat.mul_le_mul_left _ (by omega : 2 ≤ w.length + 2)) h1
                have hVV_eq : VV = V * V + V := by dsimp [VV]; rw [Nat.add_mul, Nat.one_mul]
                have hV_sq : V ≤ V * V := Nat.le_mul_of_pos_left V hV_pos; have h2V_sq : (V * V + 1) * 2 ≤ B :=
                  le_trans (Nat.mul_le_mul_right 2 (le_trans (hCC_sq xv.length) hLe_nv)) hExp; omega
              have hV_lt : V < B := lt_of_le_of_lt (Nat.le_mul_of_pos_left V hV_pos) hV_sq_B
              have hBM_lt_B : BM < B := lt_of_lt_of_le (lt_of_lt_of_le (hBMB xv.length) hLe_nv) hB_nv
              have hPowBM_lt : BM ^ M.numRegs < B := lt_of_le_of_lt
                (by dsimp [V, NLMachine.configCount, lsConfigCount]; exact Nat.le_mul_of_pos_left _ hM.1) hV_lt
              let p : NLTEParams := ⟨k_w, f_w, rr_w, sDecSt 9, sDecSt 10, xv.length, BM, V, VV⟩
              obtain ⟨rgS, hSetupStep, hvrS, hS_fixed, hS_40, hS_32, hS_33⟩ := nlTE_setup_spec M hM p (w := w) hR64
                hvr1 hB4 rfl rfl rfl (by rw [updateReg_ne (by omega), hsK]) (by rw [updateReg_ne (by omega), hsP2K])
                (by rw [updateReg_ne (by omega), hsP2K1]) (by rw [updateReg_ne (by omega), hsF])
                (by rw [updateReg_ne (by omega), hsR]) (hs1_dec 9 (by omega)) (hs1_dec 10 (by omega)) hXLen_eq hs1_1
                (by dsimp [p]; have hxl : xv.length ≤ w.length := by rw [← hDropXv, List.length_drop]; omega
                    have := h2nB w.length; omega) (lt_of_lt_of_le (hSpB w.length) hB_nv)
                (lt_of_lt_of_le (hNrB w.length) hB_nv) hPL_lt hBM_lt_B hPowBM_lt hVV_lt_B
              let bVec := reachTranscriptVec M xv
              let bFin : Fin p.vv → Bool := fun i => OracleCircuit.lookup bVec i.val
              have hbVec_len : bVec.length = p.vv := by simp [bVec, reachTranscriptVec, p, VV, V]
              have hbVec_fin : ∀ j, streamGF2PolyEval p.k_w p.f_w bFin j =
                  streamGF2PolyEval k_w f_w (fun i : Fin bVec.length => OracleCircuit.lookup bVec i.val) j :=
                fun j => streamGF2PolyEval_fin_congr k_w f_w j hbVec_len.symm (fun _ _ => rfl)
              have hInvO_init : NLTEInvO R B p bFin pairs_w rgS := ⟨hvrS, hS_fixed, by rw [hS_32]; exact Nat.zero_le _,
                by rw [hS_33, hS_32]; simp only [Nat.mul_zero, Nat.zero_mul, Nat.add_zero],
                ⟨fun _ j hj => by rw [hS_32] at hj; exact absurd hj (Nat.not_lt_zero _), fun _ => hS_40⟩⟩
              let eWord : Word := (List.range (V * V)).map fun m => nlStep M.prog M.numRegs BM xv (m / V) (m % V)
              have heAgree : ∀ rc, NLTEFixed p rc → ∀ (rg' : Nat → Nat) (m : Nat),
                  (∀ j < 44, j ≠ 39 → rg' j = rc j) → m < rc 30 * rc 30 →
                  (if rg' 10 + rg' 11 = w.length ∧ rg' 29 = lsRegBound M.spaceExp (rg' 11) ∧
                      rg' 30 = M.configCount (rg' 11) then
                    nlStep M.prog M.numRegs (rg' 29) (w.drop (rg' 10)) (m / rg' 30) (m % rg' 30) else false) =
                  OracleCircuit.lookup eWord m := fun rc hFx rg' m hpr hm => by
                have h10 := (hpr 10 (by omega) (by omega)).trans (nlteFixed_r10 hFx)
                have h11 := (hpr 11 (by omega) (by omega)).trans (nlteFixed_r11 hFx)
                have h29 := (hpr 29 (by omega) (by omega)).trans (nlteFixed_r29 hFx)
                have h30 := (hpr 30 (by omega) (by omega)).trans (nlteFixed_r30 hFx)
                have hm' : m < V * V := by rwa [nlteFixed_r30 hFx] at hm
                dsimp only [p] at h10 h11 h29 h30; rw [h10, h11, h29, h30, ite_eq_left_of_eq_true _ _
                  (eq_true ⟨by rw [← hXLen_eq, hs1_dec 11 (by omega)]; exact hsXSum, rfl, rfl⟩), hDropXv]
                dsimp [OracleCircuit.lookup, eWord]
                rw [List.getElem?_eq_getElem (by simp [hm']), Option.getD_some, List.getElem_map, List.getElem_range]
              have hSeqOff := nlBlockAt_seq_right hAt; have hAtSeqMain := nlBlockAt_branch2_left hSeqOff
              have hExOuter : (0 + o1 + 1 + o2) + (nlTE_bOuter M hM).length < M'.prog.length := by
                rw [hblk_len, nlIfEq_length, nlSeq_length] at hExMain; simp only [Nat.add_assoc] at hExMain ⊢; omega
              obtain ⟨hOutSound, hOutComp⟩ := nlTE_outerRun hM p w eWord bFin pairs_w hR_conn hR64 hB_e hk2 hf1 hf2
                hPow2K1_lt (lt_of_lt_of_le (Nat.lt_succ_self _) hV_sq_B) (by dsimp [p]; omega)
                (by dsimp [p]; rw [← hsR]; exact (hvrDec 8).1 (by omega)) (le_of_eq hsPdX)
                (by dsimp [p]; exact (hvrDec 10).1 (by omega)) hsPairs heAgree
                (fun idx hidx => nlTE_evalConn_agree M hM xv idx hidx) M'.prog (0 + o1 + 1 + o2) rgS hbInnerV
                (nlBlockAt_seq_right hAtSeqMain) hExOuter hvrS hInvO_init
              refine ⟨fun hAll => ?_, fun ⟨k, cOut, hSteps, hpcOut, hOut1⟩ => ?_⟩
              · obtain ⟨kO, rgO, hOuterC, hvrO, hOutO⟩ := hOutComp fun j hj => by
                  have hj_pw : j < pairs_w.length := (by rw [hsPLen]; exact hj); rw [hbVec_fin]
                  have hm := of_decide_eq_true ((List.all_eq_true.mp hAll) (pairs_w[j]'hj_pw) (List.getElem_mem _))
                  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_pw, Option.getD_some]
                obtain ⟨kO', hSeqO'⟩ := nlBlockSteps_det_seq2_complete_cfg hsSetupV hAtSeqMain hB0 hvr1
                  hSetupStep hOuterC (by
                    rw [hblk_len, nlIfEq_length] at hExMain; dsimp [bMain] at hExMain ⊢
                    rw [nlSeq_length] at hExMain ⊢; simp only [Nat.add_assoc] at hExMain ⊢; omega)
                have hExIf : (0 + o1) + bIf.length < M'.prog.length := by rw [hblk_len] at hExMain; omega
                obtain ⟨kIf, hIfC⟩ := nlBlockSteps_ifEq_complete_pos hB0 hvr1 hSeqOff hExIf
                  (by change s1 1 = s1 42; rw [hs1_dec 1 (by omega), hsOk, hs1_1]) hSeqO' (pcOf_encodeCfg hB0 R _ _)
                obtain ⟨kAll, hAllC⟩ := nlBlockSteps_det_seq2_complete hsDecV hAt hB0 hvr0 hsDecStep hIfC
                  (by rw [← hlen_seq]; exact hExMain)
                exact ⟨kAll, _, by rw [hlen_seq]; exact hAllC,
                  by rw [pcOf_encodeCfg hB0, hlen_seq, nlSeq_length, Nat.add_assoc],
                  by rw [decodeRegs_encodeCfg hB0 R _ (validRegs_decodeRegs hB0 R _),
                      decodeRegs_encodeCfg hB0 R _ hvrO, hOutO]⟩
              · rw [hlen_seq] at hSteps hpcOut
                obtain ⟨_, hSteps2⟩ := nlBlockSteps_det_seq2_sound hB0 w hsDecV (nlBlockValid_ifEq (by omega) (by omega)
                  (by omega) (nlBlockValid_seq (nlBlock_of_lsStmt_valid hsSetupV) hbOuterV) hbElseV)
                  hAt hvr0 hsDecStep hSteps hpcOut
                rw [nlSeq_length] at hpcOut; have hpcOut' : pcOf B R cOut = (0 + o1) + bIf.length := by
                  simp only [Nat.add_assoc] at hpcOut ⊢; exact hpcOut
                obtain ⟨_, cMid, hSeqM, hpcM, hEqOut⟩ := (nlBlockSteps_ifEq_sound hB0 w (nlBlockValid_seq
                  (nlBlock_of_lsStmt_valid hsSetupV) hbOuterV) hbElseV hSeqOff hvr1 hSteps2 hpcOut').1
                  (by change s1 1 = s1 42; rw [hs1_dec 1 (by omega), hsOk, hs1_1])
                rw [nlSeq_length] at hpcM; have hpcM' : pcOf B R cMid =
                    (0 + o1 + 1 + o2) + (nlTE_bOuter M hM).length := by
                  simp only [Nat.add_assoc] at hpcM ⊢; exact hpcM
                obtain ⟨kO, hStepsO⟩ := nlBlockSteps_det_seq2_sound hB0 w hsSetupV hbOuterV hAtSeqMain hvr1
                  hSetupStep hSeqM (by rw [nlSeq_length]; exact hpcM)
                have hAll := hOutSound kO cMid hStepsO hpcM' (by rw [← hEqOut, hOut1])
                simp only [List.all_eq_true, decide_eq_true_eq]
                intro pr hpr; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hpr
                have h1 := hAll j (by rwa [hsPLen] at hj); rw [hbVec_fin] at h1
                rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some] at h1
private def tupleEvalLang (bVec : Word → Word) (w : Word) : Bool :=
  match decodePaddedPacket w with
  | none => false
  | some (x, k, f, _, pairs, _) => let b := bVec x
      pairs.all fun p => decide (streamGF2PolyEval k f (fun i : Fin b.length => OracleCircuit.lookup b i.val) p.1 = p.2)
private theorem nlTupleEvalLang_eq (M : NLMachine) : nlTupleEvalLang M = tupleEvalLang (reachTranscriptVec M) := rfl
private def polyAddTwoPow : Nat → PolyLen | 0 => .const 1 | e + 1 => .mul (.add .var (.const 2)) (polyAddTwoPow e)
private theorem polyAddTwoPow_eval (e n : Nat) : (polyAddTwoPow e).eval n = (n + 2) ^ e := by
  induction e with | zero => rfl | succ e ih => simp only [polyAddTwoPow, PolyLen.eval, ih, Nat.pow_succ]; ring
private theorem lsBigStep_findPow2_spec {r B : Nat} {x : Word} (rg : Nat → Nat)
    (hr : 18 ≤ r) (hvr : ValidRegs B r rg) (hn2 : rg 16 = x.length + 2) (h15 : rg 15 = 2)
    (h0 : rg 0 = 0) (h1 : rg 1 = 1) (hB_2n : 2 * (x.length + 2) < B) :
    ∃ rg', LSBigStep r B x (stmtForLt 17 16 (.ifLt 1 16 (.seq (.mul 1 1 15) (.inc 0)) .skip)) rg rg' ∧
      ValidRegs B r rg' ∧ 1 ≤ rg' 0 ∧ rg' 0 ≤ x.length + 2 ∧ rg' 1 = 2 ^ rg' 0 ∧ x.length + 2 ≤ rg' 1 ∧
      rg' 1 < 2 * (x.length + 2) ∧ ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 17 → rg' j = rg j := by
  let Inv (t : Nat) (st : Nat → Nat) : Prop := ∃ e, st 0 = e ∧ st 1 = 2 ^ e ∧ e ≤ t ∧
    (2 ^ e < x.length + 2 → e = t) ∧ (x.length + 2 ≤ 2 ^ e → 2 ^ e < 2 * (x.length + 2)) ∧
    ∀ j, j ≠ 0 → j ≠ 1 → j ≠ 17 → st j = rg j
  obtain ⟨rg', hSt, _, _, ⟨e, he0, he1, het, heS, heB, hpr⟩⟩ := lsBigStep_forLt (r := r) (B := B) (x := x)
    (rI := 17) (rBound := 16) (body := .ifLt 1 16 (.seq (.mul 1 1 15) (.inc 0)) .skip) (by omega) (by omega) Inv rg
    (by rw [hn2]; omega) ⟨0, by rw [updateReg_ne (by omega), h0], by rw [updateReg_ne (by omega), h1, Nat.pow_zero],
      Nat.zero_le _, fun _ => rfl, fun h => by rw [Nat.pow_zero] at h; omega, fun _ _ _ hc => updateReg_ne hc rg⟩
    (fun t st _ hi hb ⟨e, he0, he1, het, heS, heB, hpr⟩ => by
      have h16 : st 16 = x.length + 2 := (hpr 16 (by omega) (by omega) (by omega)).trans hn2
      have h15' : st 15 = 2 := (hpr 15 (by omega) (by omega) (by omega)).trans h15
      by_cases hlt : st 1 < st 16
      · let u1 := updateReg r B st 1 (st 1 * st 15); let u2 := updateReg r B u1 0 (u1 0 + 1)
        have hu1_1 : u1 1 = 2 ^ (e + 1) := by
          dsimp [u1]; rw [updateReg_same (by omega), he1, h15', Nat.pow_succ, Nat.mod_eq_of_lt (by omega)]
        have : e < 2 ^ e := Nat.lt_pow_self (by decide)
        refine ⟨u2, .ifLtTrue hlt (.seq (.mul _ _ _ st) (.inc _ u1)),
          by dsimp [u2, u1]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hi],
          by dsimp [u2, u1]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hb],
          ⟨e + 1, by dsimp [u2, u1]; rw [updateReg_ne (by omega), updateReg_same (by omega),
              updateReg_ne (by omega), he0, Nat.mod_eq_of_lt (by omega)],
            by dsimp [u2]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hu1_1],
            by have := heS (by rwa [he1, h16] at hlt); omega,
            fun _ => by have := heS (by rwa [he1, h16] at hlt); omega, fun _ => by rw [Nat.pow_succ]; omega,
            fun j ha hb' hc => by
              dsimp [u2, u1]; rw [updateReg_ne hc, updateReg_ne ha, updateReg_ne hb']; exact hpr j ha hb' hc⟩⟩
      · exact ⟨st, .ifLtFalse hlt (.skip st), hi, hb, ⟨e, by rw [updateReg_ne (by omega), he0],
          by rw [updateReg_ne (by omega), he1], by omega, fun h => by rw [he1, h16] at hlt; exact absurd h hlt, heB,
          fun j ha hb' hc => by rw [updateReg_ne hc]; exact hpr j ha hb' hc⟩⟩)
  rw [hn2] at heS het; have hge : x.length + 2 ≤ 2 ^ e := by
    by_contra hlt; have heq := heS (by omega); have : e < 2 ^ e := Nat.lt_pow_self (by decide); omega
  have he1_pos : 1 ≤ e := by cases e with | zero => simp at hge | succ _ => omega
  exact ⟨rg', hSt, hSt.validRegs (by omega) hvr, he0 ▸ he1_pos, he0 ▸ het, by rw [he0, he1],
    he1 ▸ hge, he1 ▸ heB hge, hpr⟩
private theorem sparse_pow_cb_lt_regBound (n M0 r_val e K_p : Nat)
    (hr1 : 1 ≤ r_val) (he : 2 ^ e < 2 * (n + 2))
    (hK : 2 * M0 * r_val + (Nat.log2 (4 * 2 ^ M0) + 1) * (2 * r_val) + 3 ≤ K_p) :
    (4 * (2 ^ e) ^ M0) ^ (2 * r_val) < lsRegBound K_p n := by
  have h1 : 4 * (2 ^ e) ^ M0 ≤ 4 * 2 ^ M0 * (n + 2) ^ M0 :=
    Nat.mul_assoc .. ▸ Nat.mul_le_mul_left 4 ((Nat.pow_le_pow_left he.le M0).trans_eq (Nat.mul_pow 2 _ M0))
  have h2 : (4 * (2 ^ e) ^ M0) ^ (2 * r_val) ≤ (4 * 2 ^ M0) ^ (2 * r_val) * (n + 2) ^ (2 * M0 * r_val) :=
    (Nat.pow_le_pow_left h1 _).trans_eq
      (by rw [Nat.mul_pow, ← Nat.pow_mul, show M0 * (2 * r_val) = 2 * M0 * r_val by ring])
  have hlt : (4 * 2 ^ M0) ^ (2 * r_val) < 2 ^ ((Nat.log2 (4 * 2 ^ M0) + 1) * (2 * r_val)) :=
    (Nat.pow_lt_pow_left (lt_base_pow_succ_log2 _ 0) (by omega)).trans_eq (Nat.pow_mul _ _ _).symm
  have hlg : Nat.log2 ((4 * 2 ^ M0) ^ (2 * r_val)) < (Nat.log2 (4 * 2 ^ M0) + 1) * (2 * r_val) :=
    (Nat.log2_lt (by positivity)).mpr hlt
  exact lt_of_le_of_lt h2 (lt_of_lt_of_le (poly_lt_regBound _ _ _) (lsRegBound_mono (by omega) n))
private theorem sparse_vlen_le_ev (n e M0 r_val : Nat) (he_le : e ≤ n + 2) :
    (2 * r_val + 2) * (M0 * e + 2) + r_val + 3 + n + 2 ≤ (2 * r_val + 4) * (M0 + 3) * (n + 2) := by
  have hk_le : M0 * e + 2 ≤ (M0 + 2) * (n + 2) := by
    have := Nat.mul_le_mul_left M0 he_le; have : (M0 + 2) * (n + 2) = M0 * (n + 2) + 2 * (n + 2) := (by ring); omega
  have h1 := Nat.mul_le_mul_left (2 * r_val + 2) hk_le; have ha : (2 * r_val + 4) * (M0 + 3) * (n + 2) =
      (2 * r_val + 2) * ((M0 + 2) * (n + 2)) + (2 * r_val + 2) * (n + 2) + 2 * (M0 + 3) * (n + 2) := by ring
  have hx1 : 1 * (n + 2) ≤ (2 * r_val + 2) * (n + 2) := Nat.mul_le_mul_right _ (by omega)
  have hm1 : 2 * (r_val + 1) ≤ (2 * r_val + 2) * (n + 2) :=
    (show 2 * (r_val + 1) = (2 * r_val + 2) * 1 by ring).trans_le (Nat.mul_le_mul_left _ (by omega))
  nlinarith only [h1, ha, hx1, hm1]
private theorem sparse_regBound_vlen_lt (n vlen E_v F_ex K_p : Nat)
    (hEv : 1 ≤ E_v) (hF1 : 1 ≤ F_ex) (hv : vlen + 2 ≤ E_v * (n + 2))
    (hK : (Nat.log2 (E_v + 1) + 2) * F_ex + 2 ≤ K_p) : lsRegBound F_ex vlen < lsRegBound K_p n := by
  have h1 : lsRegBound F_ex vlen ≤ E_v ^ F_ex * (n + 2) ^ F_ex := by
    dsimp [lsRegBound]; rw [← Nat.mul_pow]; exact Nat.pow_le_pow_left hv F_ex
  have h2 : E_v ^ F_ex * (n + 2) ^ F_ex < lsRegBound (Nat.log2 (E_v ^ F_ex) + 1 + F_ex) n := poly_lt_regBound _ _ _
  have hpow : E_v ^ F_ex < 2 ^ ((Nat.log2 (E_v + 1) + 1) * F_ex) :=
    (Nat.pow_lt_pow_left (lt_of_lt_of_le (by omega)
      (lt_base_pow_succ_log2 _ 0)) (by omega)).trans_eq (Nat.pow_mul _ _ _).symm
  have hlg : Nat.log2 (E_v ^ F_ex) < (Nat.log2 (E_v + 1) + 1) * F_ex :=
    (Nat.log2_lt (Nat.pos_iff_ne_zero.mp (Nat.pow_pos hEv))).mpr hpow
  exact lt_of_le_of_lt h1 (lt_of_lt_of_le h2 (lsRegBound_mono (by nlinarith only [hlg, hK]) n))
private def sparseSetupStmt (bLen pl_w : PolyLen) (M0 r_val : Nat) : LSStmt :=
  stmtSeqList [.setLen 14, .setConst 15 2, .add 16 14 15, .setConst 0 0, .setConst 1 1,
    stmtForLt 17 16 (.ifLt 1 16 (.seq (.mul 1 1 15) (.inc 0)) .skip),
    .setConst 15 M0, stmtPowReg 18 1 15 17, .setConst 15 4, .mul 1 15 17, .add 2 1 1,
    .setConst 15 M0, .mul 0 0 15, .inc 0, .inc 0, .setConst 3 r_val, bLen.compileStmt 18 14 4,
    .setConst 15 (2 * r_val + 2), .mul 5 15 0, .setConst 15 (r_val + 3), .add 5 5 15, .add 5 5 14,
    pl_w.compileStmt 18 5 6, .setConst 15 (2 * r_val), stmtPowReg 18 1 15 7]
private theorem sparseSetupStmt_valid (bLen pl_w : PolyLen) (M0 r_val rTot : Nat)
    (hr18 : 18 + max 3 (max bLen.scratch pl_w.scratch) ≤ rTot) :
    (sparseSetupStmt bLen pl_w M0 r_val).valid rTot 0 = true := by
  have hr18_le : 18 ≤ rTot := le_trans (by omega) hr18
  dsimp only [sparseSetupStmt]; refine stmtSeqList_valid _ fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact stmtForLt_valid (by omega) (by omega) (by omega) (LSStmt.valid_mono hr18_le le_rfl _ (by decide))
            | exact stmtPowReg_valid_above (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            | exact bLen.compileStmt_valid (by omega) (by omega) (le_trans (by omega) hr18)
            | exact pl_w.compileStmt_valid (by omega) (by omega) (le_trans (by omega) hr18)
            | exact LSStmt.valid_mono hr18_le le_rfl _ (by decide)
            | (simp only [LSStmt.valid, Bool.and_eq_true, decide_eq_true_eq]; omega)
private theorem sparse_setup_spec (bLen pl_w : PolyLen) (M0 r_val rTot B : Nat) (x : Word)
    (hr18 : 18 + max 3 (max bLen.scratch pl_w.scratch) ≤ rTot) (hr1 : 1 ≤ r_val)
    (hB0 : 0 < B) (h2n : 2 * (x.length + 2) < B) (hbLenB : lsRegBound bLen.boundExp x.length ≤ B)
    (hConstB : ∀ c ≤ max (2 * r_val + 4) M0 + 4, c < B)
    (hCB_bound : ∀ e, 2 ^ e < 2 * (x.length + 2) → (4 * (2 ^ e) ^ M0) ^ (2 * r_val) < B)
    (hP2K1_bound : ∀ e, 2 ^ e < 2 * (x.length + 2) → 2 ^ (M0 * e + 3) < B) (hvl_ltB : ∀ e ≤ x.length + 2,
      lsRegBound (max pl_w.boundExp 1) ((2 * r_val + 2) * (M0 * e + 2) + r_val + 3 + x.length) < B) :
    ∃ rg e, LSBigStep rTot B x (sparseSetupStmt bLen pl_w M0 r_val) zeroRegs rg ∧ ValidRegs B rTot rg ∧
      1 ≤ e ∧ e ≤ x.length + 2 ∧ x.length + 2 ≤ 2 ^ e ∧ 2 ^ e < 2 * (x.length + 2) ∧
      rg 0 = M0 * e + 2 ∧ rg 1 = 2 ^ (M0 * e + 2) ∧ rg 2 = 2 ^ (M0 * e + 3) ∧ rg 3 = r_val ∧
      rg 4 = bLen.eval x.length ∧ rg 5 = (2 * r_val + 2) * (M0 * e + 2) + r_val + 3 + x.length ∧
      rg 6 = pl_w.eval ((2 * r_val + 2) * (M0 * e + 2) + r_val + 3 + x.length) ∧
      rg 7 = (2 ^ (M0 * e + 2)) ^ (2 * r_val) := by
  have h19 : 19 ≤ rTot := le_trans (by omega) hr18; have hB2 : 2 ≤ B := (by omega)
  have hvr0 := validRegs_zeroRegs (r := rTot) hB0
  let ss0 : List LSStmt := [.setLen 14, .setConst 15 2, .add 16 14 15, .setConst 0 0, .setConst 1 1]
  let r5 := lsRunList rTot B x zeroRegs ss0
  have hPreA : LSBigStep rTot B x (stmtSeqList ss0) zeroRegs r5 := lsRunList_step ss0 (by simp [ss0]) _
  have hr5_v : r5 14 = x.length ∧ r5 15 = 2 ∧ r5 16 = x.length + 2 ∧ r5 0 = 0 ∧ r5 1 = 1 := by
    have h2ltB := hConstB 2 (by omega)
    dsimp [r5, ss0, lsRunList, lsRun1]; simp (disch := omega) only [updateReg_ne, updateReg_same]
    refine ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2ltB, ?_, Nat.zero_mod B, Nat.mod_eq_of_lt (by omega)⟩
    rw [Nat.mod_eq_of_lt (by omega : x.length < B), Nat.mod_eq_of_lt h2ltB,
      Nat.mod_eq_of_lt (by omega : x.length + 2 < B)]
  obtain ⟨r6, hFP2, hvr6, he1, he_le, hr6_1, hr6_ge, hr6_lt, hr6_pr⟩ := lsBigStep_findPow2_spec r5
    (by omega) (hPreA.validRegs hB0 hvr0) hr5_v.2.2.1 hr5_v.2.1 hr5_v.2.2.2.1 hr5_v.2.2.2.2 h2n
  let e := r6 0; let k_val := M0 * e + 2; let pow2k_val := 2 ^ k_val
  have he_lt_pow : 2 ^ e < 2 * (x.length + 2) := hr6_1 ▸ hr6_lt; have hP2K_eq : 4 * (2 ^ e) ^ M0 = pow2k_val := by
    dsimp [pow2k_val, k_val]
    rw [show 4 = 2 ^ 2 by decide, ← Nat.pow_mul, Nat.mul_comm e M0, ← Nat.pow_add, Nat.add_comm]
  have hP2K1_ltB : 2 ^ (k_val + 1) < B := hP2K1_bound e he_lt_pow
  have hP2K_ltB : pow2k_val < B := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hP2K1_ltB
  have hk_ltB : k_val < B := lt_trans (Nat.lt_pow_self (by decide)) hP2K_ltB
  have hM0_ltB : M0 < B := hConstB M0 (by omega)
  have hCB_e : pow2k_val ^ (2 * r_val) < B := hP2K_eq ▸ hCB_bound e he_lt_pow; let r7 := updateReg rTot B r6 15 M0
  have hr7_15 : r7 15 = M0 := (by dsimp [r7]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hM0_ltB])
  have hr7_1 : r7 1 = 2 ^ e := by dsimp [r7]; rw [updateReg_ne (by omega), hr6_1]
  obtain ⟨r8, hP1, hr8_17, hr8_pr⟩ := stmtPowReg_spec (base := 18) (rBase := 1) (rExp := 15) (rOut := 17)
    (r := rTot) (B := B) (x := x) (rg := r7) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (validRegs_updateReg hB0 hvr6 _ _) hB2 (fun t ht => by
      rw [hr7_15] at ht; rw [hr7_1]
      have := le_trans (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) ht) (by omega : (2 ^ e) ^ M0 ≤ 4 * (2 ^ e) ^ M0)
      rw [hP2K_eq] at this; omega)
  let ss1 : List LSStmt :=
    [.setConst 15 4, .mul 1 15 17, .add 2 1 1, .setConst 15 M0, .mul 0 0 15, .inc 0, .inc 0, .setConst 3 r_val]
  let r16 := lsRunList rTot B x r8 ss1
  have hPreB1 : LSBigStep rTot B x (stmtSeqList ss1) r8 r16 := lsRunList_step ss1 (by simp [ss1]) _
  have hMidB : LSBigStep rTot B x (stmtSeqList ([.setConst 15 M0, stmtPowReg 18 1 15 17] ++ ss1)) r6 r16 :=
    .seq (.setConst _ _ r6) (.seq hP1 hPreB1)
  have hr8_0 : r8 0 = e := by rw [hr8_pr 0 (by omega) (by omega)]; dsimp [r7]; rw [updateReg_ne (by omega)]
  have hr8_17' : r8 17 = (2 ^ e) ^ M0 := by rw [hr8_17, hr7_1, hr7_15]
  have hr16_eq : r16 0 = k_val ∧ r16 1 = pow2k_val ∧ r16 2 = 2 ^ (k_val + 1) ∧ r16 3 = r_val ∧ r16 14 = x.length := by
    have h4B := hConstB 4 (by omega); have hrB := hConstB r_val (by omega)
    have hPow2k_sum : pow2k_val + pow2k_val = 2 ^ (k_val + 1) := by
      dsimp [pow2k_val]; rw [← Nat.two_mul, Nat.mul_comm, ← Nat.pow_succ]
    have hr8_14 : r8 14 = x.length := by
      rw [hr8_pr 14 (by omega) (by omega)]; dsimp [r7]
      rw [updateReg_ne (by omega), hr6_pr 14 (by omega) (by omega) (by omega), hr5_v.1]
    dsimp [r16, ss1, lsRunList, lsRun1]; simp (disch := omega) only [updateReg_ne, updateReg_same]
    rw [Nat.mod_eq_of_lt h4B, hr8_17', hP2K_eq, Nat.mod_eq_of_lt hP2K_ltB, hPow2k_sum, Nat.mod_eq_of_lt hP2K1_ltB,
      hr8_0, Nat.mod_eq_of_lt hM0_ltB, Nat.mul_comm, Nat.mod_eq_of_lt (by omega : M0 * e < B),
      Nat.mod_eq_of_lt (by omega : M0 * e + 1 < B), Nat.mod_eq_of_lt (by omega : k_val < B),
      Nat.mod_eq_of_lt hrB, hr8_14]
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hr16_8 : ∀ j, 4 ≤ j → j < 14 → r16 j = r8 j :=
    fun j _ _ => by dsimp [r16, ss1, lsRunList, lsRun1]; simp (disch := omega) only [updateReg_ne]
  obtain ⟨r17, hBL, hr17_4, hr17_pr⟩ := bLen.compileStmt_spec (base := 18) (rN := 14) (rOut := 4) (r := rTot)
    (B := B) (x := x) (rg := r16) (by omega) (by omega) (by omega)
    (le_trans (by omega) hr18) (by rw [hr16_eq.2.2.2.2]; exact hbLenB)
  have hvr17 := hBL.validRegs hB0 (hMidB.validRegs hB0 hvr6); let vlen := (2 * r_val + 2) * k_val + r_val + 3 + x.length
  have hvl_maxB : lsRegBound (max pl_w.boundExp 1) vlen < B := hvl_ltB e he_le; have hvl_ltB' : vlen < B := by
    have : vlen + 2 ≤ lsRegBound (max pl_w.boundExp 1) vlen := by
      dsimp [lsRegBound]; simpa using Nat.pow_le_pow_right (by omega : 1 ≤ vlen + 2) (le_max_right pl_w.boundExp 1)
    omega
  let ss2 : List LSStmt :=
    [.setConst 15 (2 * r_val + 2), .mul 5 15 0, .setConst 15 (r_val + 3), .add 5 5 15, .add 5 5 14]
  let r22 := lsRunList rTot B x r17 ss2
  have hVLenS : LSBigStep rTot B x (stmtSeqList ss2) r17 r22 := lsRunList_step ss2 (by simp [ss2]) _
  have hr22_5 : r22 5 = vlen := by
    have hc1 := hConstB (2 * r_val + 2) (by omega); have hc2 := hConstB (r_val + 3) (by omega)
    have hr17_0 : r17 0 = k_val := (hr17_pr 0 (by omega) (by omega)).trans hr16_eq.1
    have hr17_14 : r17 14 = x.length := (hr17_pr 14 (by omega) (by omega)).trans hr16_eq.2.2.2.2
    have hvl' : (2 * r_val + 2) * k_val + (r_val + 3) + x.length < B := by dsimp [vlen] at hvl_ltB'; omega
    dsimp [r22, ss2, lsRunList, lsRun1]; simp (disch := omega) only [updateReg_ne, updateReg_same]
    rw [hr17_0, Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt (by omega : (2 * r_val + 2) * k_val < B), Nat.mod_eq_of_lt hc2,
      Nat.mod_eq_of_lt (by omega : (2 * r_val + 2) * k_val + (r_val + 3) < B),
      hr17_14, Nat.mod_eq_of_lt hvl']; dsimp [vlen]; omega
  have hr22_pr : ∀ j < 14, j ≠ 5 → r22 j = r17 j :=
    fun j _ _ => by dsimp [r22, ss2, lsRunList, lsRun1]; simp (disch := omega) only [updateReg_ne]
  obtain ⟨r23, hPL, hr23_6, hr23_pr⟩ := pl_w.compileStmt_spec (base := 18) (rN := 5) (rOut := 6) (r := rTot) (B := B)
    (x := x) (rg := r22) (by omega) (by omega) (by omega) (le_trans (by omega) hr18)
    (by rw [hr22_5]; exact le_of_lt (lt_of_le_of_lt (lsRegBound_mono (le_max_left _ _) vlen) hvl_maxB))
  let r24 := updateReg rTot B r23 15 (2 * r_val)
  have hr24_pr : ∀ j < 14, j ≠ 6 → j ≠ 5 → j ≠ 4 → r24 j = r16 j := fun j hj h6 h5 h4 => by
    dsimp [r24]; rw [updateReg_ne (by omega), hr23_pr j (by omega) h6, hr22_pr j hj h5, hr17_pr j (by omega) h4]
  have hr24_1 : r24 1 = pow2k_val := (hr24_pr 1 (by omega) (by omega) (by omega) (by omega)).trans hr16_eq.2.1
  have hr24_15 : r24 15 = 2 * r_val := by
    dsimp [r24]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt (hConstB _ (by omega))]
  obtain ⟨r25, hPCB, hr25_7, hr25_pr⟩ := stmtPowReg_spec (base := 18) (rBase := 1) (rExp := 15) (rOut := 7)
    (r := rTot) (B := B) (x := x) (rg := r24) (by omega) (by omega) (by omega) (by omega) (by omega)
    (le_trans (by omega) hr18) (validRegs_updateReg hB0 (hPL.validRegs hB0 (hVLenS.validRegs hB0 hvr17)) _ _) hB2
    (fun t ht => by
      rw [hr24_15] at ht; rw [hr24_1]; exact lt_of_le_of_lt (Nat.pow_le_pow_right (Nat.pow_pos (by decide)) ht) hCB_e)
  have hSetupStep : LSBigStep rTot B x (sparseSetupStmt bLen pl_w M0 r_val) zeroRegs r25 :=
    lsBigStep_seqList_append' ss0 _ (by simp [ss0]) (by simp) hPreA (.seq hFP2 (lsBigStep_seqList_append'
      ([.setConst 15 M0, stmtPowReg 18 1 15 17] ++ ss1) _ (by simp [ss1]) (by simp) hMidB (.seq hBL
        (lsBigStep_seqList_append' ss2 _ (by simp [ss2]) (by simp) hVLenS (.seq hPL (.seq (.setConst _ _ r23) hPCB))))))
  have hr25_lt4 : ∀ j < 4, r25 j = r16 j := fun j hj => by
    rw [hr25_pr j (by omega) (by omega), hr24_pr j (by omega) (by omega) (by omega) (by omega)]
  refine ⟨r25, e, hSetupStep, hSetupStep.validRegs hB0 hvr0, he1, he_le, (by rw [← hr6_1]; exact hr6_ge), he_lt_pow,
    (hr25_lt4 0 (by omega)).trans hr16_eq.1, (hr25_lt4 1 (by omega)).trans hr16_eq.2.1,
    (hr25_lt4 2 (by omega)).trans hr16_eq.2.2.1, (hr25_lt4 3 (by omega)).trans hr16_eq.2.2.2.1,
    by rw [hr25_pr 4 (by omega) (by omega)]; dsimp [r24]
       rw [updateReg_ne (by omega), hr23_pr 4 (by omega) (by omega), hr22_pr 4 (by omega) (by omega),
         hr17_4, hr16_eq.2.2.2.2],
    by rw [hr25_pr 5 (by omega) (by omega)]; dsimp [r24]
       rw [updateReg_ne (by omega), hr23_pr 5 (by omega) (by omega), hr22_5],
    by rw [hr25_pr 6 (by omega) (by omega)]; dsimp [r24]; rw [updateReg_ne (by omega), hr23_6, hr22_5],
    by rw [hr25_7, hr24_1, hr24_15]⟩
private theorem sparse_pad_machine_spec (padExp : Nat) (red : Word → Word) (pl_red : PolyLen)
    (hred_len : ∀ w, (red w).length = pl_red.eval w.length) (Mf : LSMachine) (hMf : Mf.WellFormed)
    (hr1f : 1 ≤ Mf.numRegs) (hbf : ∀ n, pl_red.eval n ≤ lsRegBound Mf.spaceExp n)
    (hspecf : ∀ w i, i < pl_red.eval w.length → lsHaltsWithFrom Mf w i (OracleCircuit.lookup (red w) i)) :
    ∃ (Mf_w : LSMachine) (pl_w : PolyLen), Mf_w.WellFormed ∧ 1 ≤ Mf_w.numRegs ∧
      (∀ pkt, (red (padTuplePacket padExp pkt)).length = pl_w.eval pkt.length) ∧
      (∀ n, pl_w.eval n ≤ lsRegBound Mf_w.spaceExp n) ∧ (∀ pkt i, i < pl_w.eval pkt.length →
        lsHaltsWithFrom Mf_w pkt i (OracleCircuit.lookup (red (padTuplePacket padExp pkt)) i)) := by
  let rPadTot := 15 + max 5 (7 + Mf.numRegs + 2); let K_pad := padPacketExp Mf padExp
  let Mf_w := lsBlockToMachine rPadTot K_pad 9 10 (stmtPadPacketEval Mf padExp).compile
  have hMf_w : Mf_w.WellFormed := lsBlockToMachine_wf (by dsimp [K_pad, padPacketExp]; omega)
    (by omega) (by omega) ((stmtPadPacketEval Mf padExp).compile_valid (stmtPadPacketEval_valid Mf hMf padExp))
  have hr1f_w : 1 ≤ Mf_w.numRegs := by dsimp [Mf_w, nlBlockToMachine, lsBlockToMachine, rPadTot]; omega
  let pl_w : PolyLen := pl_red.comp (.add (.add (polyAddTwoPow padExp) (.const 1)) .var)
  have hplw_eval : ∀ n, pl_w.eval n = pl_red.eval (lsRegBound padExp n + 1 + n) :=
    fun n => by dsimp [pl_w]; rw [PolyLen.eval_comp]; simp [PolyLen.eval, polyAddTwoPow_eval, lsRegBound]
  refine ⟨Mf_w, pl_w, hMf_w, hr1f_w, fun pkt => by rw [hred_len, padTuplePacket_length, hplw_eval],
    fun n => by rw [hplw_eval]; exact le_trans (hbf _) ((padPacket_exp_bounds Mf padExp).2.2 n), fun pkt i hi => ?_⟩
  have hi' : i < pl_red.eval (lsRegBound padExp pkt.length + 1 + pkt.length) := by rwa [← hplw_eval]
  obtain ⟨rg', hStep, hOut⟩ := stmtPadPacketEval_spec padExp hMf hr1f hbf hspecf pkt i hi'
  have hreach := (stmtPadPacketEval Mf padExp).compile_sound hStep
    (lsBlockAt_toMachine rPadTot K_pad 9 10 _) (by simp [lsBlockToMachine]); rw [Nat.zero_add] at hreach
  have hhalts := lsBlockToMachine_halts (by dsimp [K_pad, padPacketExp]; omega) (by omega) (by omega) (by omega)
    ((stmtPadPacketEval Mf padExp).compile_valid (stmtPadPacketEval_valid Mf hMf padExp)) pkt (validRegs_reg0Init
      (by omega) (lt_of_lt_of_le hi' (le_trans (hbf _) ((padPacket_exp_bounds Mf padExp).2.2 pkt.length))))
    (OracleCircuit.lookup (red (padTuplePacket padExp pkt)) i) hreach (by rw [hOut])
  have hSp_w : Mf_w.spaceExp = K_pad := rfl
  change lsHaltsWithFrom Mf_w pkt (encodeCfg (lsRegBound Mf_w.spaceExp pkt.length) Mf_w.numRegs 0 (reg0Init i))
    _ at hhalts; rw [hSp_w] at hhalts; rwa [encodeCfg_reg0Init hr1f_w
    (lt_of_lt_of_le hi' (le_trans (hbf _) ((padPacket_exp_bounds Mf padExp).2.2 pkt.length)))] at hhalts
private theorem sparse_candidate_pad2 (n e M0 padExp r_val : Nat)
    (hpad : padExp = 2 * M0 + 4) (he_lt_pow : 2 ^ e < 2 * (n + 2)) :
    2 ^ (M0 * e + 2 + 2) ≤ lsRegBound padExp ((2 * r_val + 2) * (M0 * e + 2) + r_val + 3 + n) := by
  let k_val := M0 * e + 2; let vlen := (2 * r_val + 2) * k_val + r_val + 3 + n
  have h1 : 2 ^ (k_val + 2) = 16 * (2 ^ e) ^ M0 := by
    dsimp [k_val]; rw [show 16 = 2 ^ 4 by decide, ← Nat.pow_mul, Nat.mul_comm e M0, ← Nat.pow_add]; ring
  have h2 : 16 * (2 ^ e) ^ M0 ≤ 2 ^ (M0 + 4) * (n + 2) ^ M0 := by
    rw [show 2 ^ (M0 + 4) = 16 * 2 ^ M0 by rw [Nat.pow_add]; ring, Nat.mul_assoc]
    exact Nat.mul_le_mul_left 16 ((Nat.pow_le_pow_left he_lt_pow.le M0).trans_eq (Nat.mul_pow 2 (n + 2) M0))
  have h3 : 2 ^ (M0 + 4) * (n + 2) ^ M0 ≤ (n + 2) ^ padExp := by
    rw [show (n + 2) ^ padExp = (n + 2) ^ (M0 + 4) * (n + 2) ^ M0 from by rw [← Nat.pow_add]; congr 1; omega]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
  dsimp only [lsRegBound]; exact h1.le.trans ((h2.trans h3).trans (Nat.pow_le_pow_left (by omega) _))
private theorem sparse_candidate_count_gt
    (n M0 padExp Mf_sp c_s d_s r_ex E_s A_s r_val e bEval bBound L_out : Nat)
    (hM0_ge : 1 ≤ M0) (hpad : padExp = 2 * M0 + 4) (hEs : E_s = (padExp + 1) * Mf_sp * d_s)
    (hAs : A_s = c_s * (2 ^ (Mf_sp + 1) * (M0 + 3) ^ ((padExp + 1) * Mf_sp)) ^ d_s)
    (hr_val : r_val = E_s + r_ex) (hr_ex1 : 1 ≤ r_ex) (hr_ex_gt : A_s * (2 * r_ex + (2 * E_s + 4)) ^ E_s < 2 ^ r_ex)
    (he_le : e ≤ n + 2) (hr6_ge : n + 2 ≤ 2 ^ e) (hb_pos : 1 ≤ bEval) (hbl : bEval < lsRegBound bBound n)
    (hb1 : bBound + 1 = M0) (hL : L_out ≤ lsRegBound Mf_sp (lsRegBound padExp
      ((2 * r_val + 2) * (M0 * e + 2) + r_val + 3 + n) + 1 + ((2 * r_val + 2) * (M0 * e + 2) + r_val + 3 + n))) :
    c_s * (L_out + 1) ^ d_s * (bEval - 1) ^ r_val < (2 ^ (M0 * e + 2)) ^ r_val := by
  let k_val := M0 * e + 2; let pow2k_val := 2 ^ k_val; let E_v := (2 * r_val + 4) * (M0 + 3)
  let vlen := (2 * r_val + 2) * k_val + r_val + 3 + n; let padLen := lsRegBound padExp vlen + 1 + vlen
  let sBound := c_s * (L_out + 1) ^ d_s
  have hvlen_le : vlen + 2 ≤ E_v * (n + 2) := sparse_vlen_le_ev n e M0 r_val he_le
  have hP2K_eq : 4 * (2 ^ e) ^ M0 = pow2k_val := by
    dsimp [pow2k_val, k_val]
    rw [show 4 = 2 ^ 2 by decide, ← Nat.pow_mul, Nat.mul_comm e M0, ← Nat.pow_add, Nat.add_comm]
  have hpadLen_le : padLen + 2 ≤ 2 * (vlen + 2) ^ (padExp + 1) := by
    have h1 : lsRegBound padExp vlen ≤ (vlen + 2) ^ (padExp + 1) := by
      dsimp [lsRegBound]; rw [Nat.pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
    have h2 : 1 + vlen + 2 ≤ (vlen + 2) ^ (padExp + 1) := by
      have := Nat.pow_le_pow_right (by omega : 1 ≤ vlen + 2) (by omega : 1 ≤ padExp)
      rw [Nat.pow_succ]; nlinarith only [this]
    dsimp [padLen]; omega
  have hL_out_le : L_out + 1 ≤ 2 ^ (Mf_sp + 1) * (M0 + 3) ^ ((padExp + 1) * Mf_sp) *
      (2 * r_val + 4) ^ ((padExp + 1) * Mf_sp) * (n + 2) ^ ((padExp + 1) * Mf_sp) := by
    have hp_pos : 1 ≤ (padLen + 2) ^ Mf_sp := Nat.pow_pos (by omega); dsimp [lsRegBound] at hL
    have h2 : L_out + 1 ≤ 2 * (2 * (vlen + 2) ^ (padExp + 1)) ^ Mf_sp := le_trans (Nat.add_le_add_right hL 1)
      (le_trans ((Nat.add_le_add_left hp_pos _).trans_eq (Nat.two_mul _).symm)
        (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hpadLen_le _)))
    have h3 : (2 * (vlen + 2) ^ (padExp + 1)) ^ Mf_sp ≤ 2 ^ Mf_sp * ((E_v * (n + 2)) ^ (padExp + 1)) ^ Mf_sp := by
      rw [Nat.mul_pow]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.pow_le_pow_left hvlen_le _) _)
    have h4 : ((E_v * (n + 2)) ^ (padExp + 1)) ^ Mf_sp = (2 * r_val + 4) ^ ((padExp + 1) * Mf_sp) *
        (M0 + 3) ^ ((padExp + 1) * Mf_sp) * (n + 2) ^ ((padExp + 1) * Mf_sp) := by
      rw [← Nat.pow_mul]; dsimp [E_v]; rw [Nat.mul_pow, Nat.mul_pow]
    rw [h4] at h3; exact (le_trans h2 (Nat.mul_le_mul_left 2 h3)).trans_eq (by rw [Nat.pow_succ]; ring)
  have hs_le : sBound ≤ A_s * (2 * r_val + 4) ^ E_s * (n + 2) ^ E_s := by
    dsimp [sBound]; rw [hAs, hEs]; have hpow := Nat.pow_le_pow_left hL_out_le d_s
    rw [Nat.mul_pow, Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul] at hpow
    exact (Nat.mul_le_mul_left c_s hpow).trans_eq (by ring)
  have hb1' : A_s * (2 * r_val + 4) ^ E_s < 2 ^ r_ex := by
    rw [hr_val, show 2 * (E_s + r_ex) + 4 = 2 * r_ex + (2 * E_s + 4) by ring]; exact hr_ex_gt
  have h2r : 2 ^ r_ex * (n + 2) ^ E_s ≤ (n + 2) ^ r_val := by
    rw [show r_val = r_ex + E_s by omega, Nat.pow_add]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
  have hm_pow : (n + 2) * (bEval - 1) < pow2k_val := by
    have h4 : 4 * (n + 2) ^ M0 ≤ pow2k_val := hP2K_eq ▸ Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hr6_ge M0)
    have hM0_eq : (n + 2) ^ M0 = (n + 2) * (n + 2) ^ bBound := by rw [← hb1, Nat.pow_succ, Nat.mul_comm]
    have hm_lt : (n + 2) * (bEval - 1) < (n + 2) * (n + 2) ^ bBound :=
      Nat.mul_lt_mul_of_pos_left (by dsimp [lsRegBound] at hbl; omega) (by omega); omega
  have hs_lt : sBound < (n + 2) ^ r_val :=
    lt_of_le_of_lt hs_le (lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hb1' (Nat.pow_pos (by omega))) h2r)
  by_cases hm0 : bEval - 1 = 0
  · dsimp [sBound] at *; rw [hm0, Nat.zero_pow (by omega), Nat.mul_zero]; exact Nat.pow_pos Nat.one_le_two_pow
  · exact (Nat.mul_lt_mul_of_pos_right hs_lt (Nat.pow_pos (Nat.pos_of_ne_zero hm0))).trans_le
      ((Nat.mul_pow (n + 2) (bEval - 1) r_val).symm ▸ Nat.pow_le_pow_left hm_pow.le r_val)
private theorem sparse_exists_primitive_gf2 (k : Nat) (hk : 1 ≤ k) :
    ∃ fS ωS, 2 ^ k ≤ fS ∧ fS < 2 ^ (k + 1) ∧ Irreducible (natToGF2Poly fS) ∧
      1 ≤ ωS ∧ ωS < 2 ^ k ∧ orderOf (AdjoinRoot.mk (natToGF2Poly fS) (natToGF2Poly ωS)) = 2 ^ k - 1 := by
  obtain ⟨fS, ωS, hirr_b, hprim_b⟩ := exists_gf2_irred_and_primitive hk
  obtain ⟨_, hf_deg, hf_irred⟩ := (gf2IsIrred_eq_true_iff k fS).mp hirr_b
  let hf0 : fS ≠ 0 := fun h => by simp [h, natToGF2Poly_zero] at hf_deg; omega
  obtain ⟨hfS1, hfS2⟩ := (natToGF2Poly_natDegree_eq_iff k fS).mp ⟨hf_deg, hf0⟩
  simp only [gf2IsPrimitive, Bool.and_eq_true, decide_eq_true_eq] at hprim_b
  obtain ⟨⟨_, hω1, hω2⟩, hprim_all⟩ := hprim_b; have : Fact (Irreducible (natToGF2Poly fS)) := ⟨hf_irred⟩
  let ωK : (AdjoinRoot (natToGF2Poly fS))ˣ := Units.mk0 (AdjoinRoot.mk (natToGF2Poly fS) (natToGF2Poly ωS)) (by
    intro h0; have heq : finPowEquivAdjoinRoot k fS hf_deg hf0 ⟨ωS, hω2⟩ =
        finPowEquivAdjoinRoot k fS hf_deg hf0 ⟨0, Nat.pow_pos (by decide)⟩ := by
      change AdjoinRoot.mk (natToGF2Poly fS) (natToGF2Poly ωS) = AdjoinRoot.mk (natToGF2Poly fS) (natToGF2Poly 0)
      rw [natToGF2Poly_zero, map_zero, h0]
    have hω0 : ωS = 0 := congrArg Fin.val ((finPowEquivAdjoinRoot k fS hf_deg hf0).injective heq); omega)
  have hω_ord : orderOf ωK = 2 ^ k - 1 := (gf2IsPrimitive_eq_true_iff hk hf_deg hf_irred hω1 hω2 ωK rfl).mp
    (by dsimp [gf2IsPrimitive]; simp only [Bool.and_eq_true, decide_eq_true_eq]; exact ⟨⟨hk, hω1, hω2⟩, hprim_all⟩)
  exact ⟨fS, ωS, hfS1, hfS2, hf_irred, hω1, hω2, (orderOf_units (y := ωK)).trans hω_ord⟩
private theorem sparse_candidate_exists
    (bVec : Word → Word) (bLen : PolyLen) (hb_len : ∀ x, (bVec x).length = bLen.eval x.length)
    (hb_pos : ∀ n, 1 ≤ bLen.eval n)
    (S : Word → Bool) (c_s d_s : Nat) (hc_s : ∀ n, (wordsOfLen n |>.filter S).length ≤ c_s * (n + 1) ^ d_s)
    (red : Word → Word) (pl_red : PolyLen) (hred_len : ∀ w, (red w).length = pl_red.eval w.length)
    (Mf_sp : Nat) (hbf : ∀ n, pl_red.eval n ≤ lsRegBound Mf_sp n)
    (hRedEq : ∀ x, tupleEvalLang bVec x = S (red x)) (x : Word) (M0 padExp E_s A_s r_ex r_val e : Nat)
    (hM0 : M0 = bLen.boundExp + 1) (hpad : padExp = 2 * M0 + 4) (hEs : E_s = (padExp + 1) * Mf_sp * d_s)
    (hAs : A_s = c_s * (2 ^ (Mf_sp + 1) * (M0 + 3) ^ ((padExp + 1) * Mf_sp)) ^ d_s)
    (hr_ex1 : 1 ≤ r_ex) (hr_ex_gt : A_s * (2 * r_ex + (2 * E_s + 4)) ^ E_s < 2 ^ r_ex) (hr_val : r_val = E_s + r_ex)
    (he_le : e ≤ x.length + 2) (hr6_ge : x.length + 2 ≤ 2 ^ e) (he_lt_pow : 2 ^ e < 2 * (x.length + 2)) :
    ∃ fS ωS cS, 2 ^ (M0 * e + 2) ≤ fS ∧ fS < 2 ^ (M0 * e + 2 + 1) ∧ 1 ≤ ωS ∧ ωS < 2 ^ (M0 * e + 2) ∧
      cS < (2 ^ (M0 * e + 2)) ^ (2 * r_val) ∧ ∀ i : Fin (bLen.eval x.length),
        natLagrangeDftBit (M0 * e + 2) fS ωS (bLen.eval x.length)
          (tupleFiberHas (2 ^ (M0 * e + 2)) r_val
            (fun c => red (padTuplePacket padExp (encodeTuplePacket x (M0 * e + 2) fS r_val c)))
            (red (padTuplePacket padExp (encodeTuplePacket x (M0 * e + 2) fS r_val cS))))
          (tupleFiberVal (2 ^ (M0 * e + 2)) r_val
            (fun c => red (padTuplePacket padExp (encodeTuplePacket x (M0 * e + 2) fS r_val c)))
            (red (padTuplePacket padExp (encodeTuplePacket x (M0 * e + 2) fS r_val cS)))) i.val =
        OracleCircuit.lookup (bVec x) i.val := by
  let k_val := M0 * e + 2; have hr_val1 : 1 ≤ r_val := (by omega); have hP2K_eq : 4 * (2 ^ e) ^ M0 = 2 ^ k_val := by
    dsimp [k_val]; rw [show 4 = 2 ^ 2 by decide, ← Nat.pow_mul, Nat.mul_comm e M0, ← Nat.pow_add, Nat.add_comm]
  have hM_lt_P2K : bLen.eval x.length ≤ 2 ^ k_val - 1 := by
    have hbl := bLen.eval_lt_regBound x.length; dsimp [lsRegBound] at hbl
    have := lt_of_lt_of_le hbl (Nat.pow_le_pow_right (by omega) (by omega : bLen.boundExp ≤ M0))
    have := (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hr6_ge M0)).trans_eq hP2K_eq; omega
  obtain ⟨fS, ωS, hfS1, hfS2, hf_irred, hω1, hω2, hω_ord⟩ := sparse_exists_primitive_gf2 k_val (by dsimp [k_val]; omega)
  let pktRed := fun c => red (padTuplePacket padExp (encodeTuplePacket x k_val fS r_val c))
  let bFin : Fin (bLen.eval x.length) → Bool := fun i => OracleCircuit.lookup (bVec x) i.val
  let vlen := (2 * r_val + 2) * k_val + r_val + 3 + x.length
  have hPad2 := sparse_candidate_pad2 x.length e M0 padExp r_val hpad he_lt_pow
  let padLen := lsRegBound padExp vlen + 1 + vlen; let L_out := pl_red.eval padLen
  have hpkt_len : ∀ code, (pktRed code).length = L_out :=
    fun code => by dsimp [pktRed]; rw [hred_len, padTuplePacket_length, encodeTuplePacket_length]
  have hsparse : (((Finset.range ((2 ^ k_val) ^ (2 * r_val))).image pktRed).filter fun w => S w = true).card ≤
      c_s * (L_out + 1) ^ d_s := by
    have himg_sub : (Finset.range ((2 ^ k_val) ^ (2 * r_val))).image pktRed ⊆
        Finset.univ.image (fun code : Fin ((2 ^ k_val) ^ (2 * r_val)) => pktRed code.val) := by
      intro w hw; rcases Finset.mem_image.mp hw with ⟨c, hc, rfl⟩
      exact Finset.mem_image.mpr ⟨⟨c, Finset.mem_range.mp hc⟩, Finset.mem_univ _, rfl⟩
    exact le_trans (Finset.card_le_card (Finset.filter_subset_filter _ himg_sub))
      (census_filter_le_of_isSparse hc_s _ (fun a => hpkt_len a.val))
  have hgt : c_s * (L_out + 1) ^ d_s * (bLen.eval x.length - 1) ^ r_val < (2 ^ k_val) ^ r_val :=
    sparse_candidate_count_gt x.length M0 padExp Mf_sp c_s d_s r_ex E_s A_s r_val e
      (bLen.eval x.length) bLen.boundExp L_out (by omega) hpad hEs hAs hr_val hr_ex1 hr_ex_gt
      he_le hr6_ge (hb_pos x.length) (bLen.eval_lt_regBound x.length) hM0.symm (hbf padLen)
  have hred_c : ∀ code < (2 ^ k_val) ^ (2 * r_val), S (pktRed code) = true ↔
      ∀ j < r_val, streamGF2PolyEval k_val fS bFin ((code / (2 ^ k_val) ^ (2 * j)) % 2 ^ k_val) =
        (code / (2 ^ k_val) ^ (2 * j + 1)) % 2 ^ k_val := fun code _ => by
    dsimp [pktRed]; rw [← hRedEq (padTuplePacket padExp (encodeTuplePacket x k_val fS r_val code)), tupleEvalLang,
      decodePaddedPacket_padTuplePacket padExp x (by omega) hr_val1 hfS1 hfS2
        (by rw [encodeTuplePacket_length]; exact hPad2)]
    simp only [List.all_eq_true, decide_eq_true_eq, unpackPairs, List.mem_map, List.mem_range]; exact ⟨fun h j hj =>
        (streamGF2PolyEval_fin_congr k_val fS _ (hb_len x) (fun _ _ => rfl)).symm.trans (h _ ⟨j, hj, rfl⟩),
      fun h _ ⟨j, hj, hpr⟩ =>
        hpr ▸ (streamGF2PolyEval_fin_congr k_val fS _ (hb_len x) (fun _ _ => rfl)).trans (h j hj)⟩
  obtain ⟨cS, hcS_lt, hcS_sound, hcS_heavy⟩ :=
    exists_heavy_sound_tuple_fiber_rep (by omega) hfS1 hfS2 (hb_pos x.length) hred_c hsparse hgt
  exact ⟨fS, ωS, cS, hfS1, hfS2, hω1, hω2, hcS_lt, fun i => natLagrangeDftBit_eq_transcript
    (by dsimp [k_val]; omega) hfS1 hfS2 hf_irred hω1 hω2 hω_ord hM_lt_P2K hcS_heavy hcS_sound i⟩
private theorem sparse_tupleEval_collapse_to_inL
    (L : Word → Bool) (bVec : Word → Word) (bLen : PolyLen)
    (hb_len : ∀ x, (bVec x).length = bLen.eval x.length) (hb_pos : ∀ n, 1 ≤ bLen.eval n)
    (S : Word → Bool) (hS : IsSparse S) (hRed : LogSpaceManyOneRed (tupleEvalLang bVec) S) (E_chk scrap : Nat)
    (checkStmt : LSMachine → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → LSStmt)
    (hChkV : ∀ (Mf_w : LSMachine) (_hMf_w : Mf_w.WellFormed)
        (rK rF rPow2K rR rM rVLen rRedLen rCodeBound rCode rOm rOk rAcc base r : Nat),
      rK < 14 → rF < 14 → rPow2K < 14 → rR < 14 → rM < 14 → rVLen < 14 → rRedLen < 14 →
      rCodeBound < 14 → rCode < 14 → rOm < 14 → 14 ≤ rOk → rOk < base → 14 ≤ rAcc → rAcc < base →
      16 ≤ base → base + scrap + Mf_w.numRegs ≤ r →
      (checkStmt Mf_w rK rF rPow2K rR rM rVLen rRedLen rCodeBound rCode rOm rOk rAcc base).valid r 14 = true)
    (hChkSpec : ∀ (Mf_w : LSMachine) (_hMf_w : Mf_w.WellFormed) (_hr1f_w : 1 ≤ Mf_w.numRegs)
        {red_w : Word → Word} {redLen_w : Nat → Nat} (_hflen_w : ∀ w, (red_w w).length = redLen_w w.length)
        (_hbf_w : ∀ n, redLen_w n ≤ lsRegBound Mf_w.spaceExp n)
        (_hspecf_w : ∀ w i, i < redLen_w w.length → lsHaltsWithFrom Mf_w w i (OracleCircuit.lookup (red_w w) i))
        {r B : Nat} {x : Word} {rg : Nat → Nat},
      16 + scrap + Mf_w.numRegs ≤ r → ValidRegs B r rg → lsRegBound E_chk x.length ≤ B →
      2 ≤ rg 0 → rg 1 = 2 ^ rg 0 → 2 ^ rg 0 ≤ rg 8 → rg 8 < 2 ^ (rg 0 + 1) → 2 ^ (rg 0 + 1) < B →
      1 ≤ rg 9 → rg 9 < 2 ^ rg 0 → 1 ≤ rg 3 → rg 7 = (2 ^ rg 0) ^ (2 * rg 3) →
      rg 4 = bLen.eval x.length → rg 4 ≤ 2 ^ rg 0 - 1 →
      rg 5 = (2 * rg 3 + 2) * rg 0 + rg 3 + 3 + x.length → rg 6 = redLen_w (rg 5) →
      inlineLSBound Mf_w (rg 5) ≤ B → (2 * rg 3 + 2) * rg 0 + rg 3 + 4 ≤ B →
      let Q := 2 ^ rg 0; let pktRed := fun c => red_w (encodeTuplePacket x (rg 0) (rg 8) (rg 3) c)
      let has := tupleFiberHas Q (rg 3) pktRed (pktRed (rg 10))
      let val := tupleFiberVal Q (rg 3) pktRed (pktRed (rg 10))
      let bCand : Fin (bLen.eval x.length) → Bool :=
        fun i => natLagrangeDftBit (rg 0) (rg 8) (rg 9) (rg 4) has val i.val
      ∃ st', LSBigStep r B x (checkStmt Mf_w 0 8 1 3 4 5 6 7 10 9 14 15 16) rg st' ∧ ValidRegs B r st' ∧
        (∀ j < 14, st' j = rg j) ∧ (st' 14 = 1 → st' 15 = if L x then 1 else 0) ∧
        ((∀ i : Fin (bLen.eval x.length), bCand i = OracleCircuit.lookup (bVec x) i.val) →
          st' 14 = 1 ∧ st' 15 = if L x then 1 else 0)) :
    InL L := by
  rcases hS with ⟨c_s, d_s, hc_s⟩; rcases hRed with ⟨red, pl_red, ⟨hred_len, Mf, hMf, hr1f, hbf, hspecf⟩, hRedEq⟩
  let M0 := bLen.boundExp + 1; let padExp := 2 * M0 + 4
  let red_w : Word → Word := fun pkt => red (padTuplePacket padExp pkt)
  obtain ⟨Mf_w, pl_w, hMf_w, hr1f_w, hflen_w, hbf_w, hspecf_w⟩ :=
    sparse_pad_machine_spec padExp red pl_red hred_len Mf hMf hr1f hbf hspecf
  let E_s := (padExp + 1) * Mf.spaceExp * d_s
  let A_s := c_s * (2 ^ (Mf.spaceExp + 1) * (M0 + 3) ^ ((padExp + 1) * Mf.spaceExp)) ^ d_s
  obtain ⟨r_ex, hr_ex1, hr_ex_gt⟩ := exists_r_exp_beat_poly A_s (2 * E_s + 4) E_s
  let r_val := E_s + r_ex; have hr_val1 : 1 ≤ r_val := by omega
  let rTot := max (18 + max 3 (max bLen.scratch pl_w.scratch)) (16 + scrap + Mf_w.numRegs)
  have hR18 : 18 + max 3 (max bLen.scratch pl_w.scratch) ≤ rTot := le_max_left _ _
  have hRchk : 16 + scrap + Mf_w.numRegs ≤ rTot := le_max_right _ _
  let chk := checkStmt Mf_w 0 8 1 3 4 5 6 7 10 9 14 15 16
  let sFull : LSStmt := .seq (sparseSetupStmt bLen pl_w M0 r_val) (stmtTupleSearchLoop 1 2 7 8 9 10 14 15 11 12 13 chk)
  have hsFullV : sFull.valid rTot 0 = true := by
    have hchkV := hChkV Mf_w hMf_w 0 8 1 3 4 5 6 7 10 9 14 15 16 rTot (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) le_rfl hRchk
    dsimp only [sFull, LSStmt.valid]; rw [sparseSetupStmt_valid bLen pl_w M0 r_val rTot hR18, Bool.true_and]
    exact stmtTupleSearchLoop_valid (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (chk.valid_mono le_rfl (by omega) hchkV)
  let K_ex := (exists_exp_inlineLSBound Mf_w .var).choose; have hExI := (exists_exp_inlineLSBound Mf_w .var).choose_spec
  let E_v := (2 * r_val + 4) * (M0 + 3); let F_ex := max pl_w.boundExp (max (K_ex + 1) 1)
  let K_p := max E_chk (max (2 * M0 * r_val + (Nat.log2 (4 * 2 ^ M0) + 1) * (2 * r_val) + 3)
    (max ((Nat.log2 (E_v + 1) + 2) * F_ex + 2) (max bLen.boundExp (Nat.log2 (max (2 * r_val + 4) M0 + 4) + 3))))
  refine sFull.toInL (r := rTot) (spaceExp := K_p) (outReg := 11) (tmpReg := 12) (by dsimp [K_p]; omega)
    (by omega) (by omega) (by omega) hsFullV L fun x => ?_
  let B := lsRegBound K_p x.length; have hB0 : 0 < B := lsRegBound_pos _ _
  have h2n_ltB : 2 * (x.length + 2) < B := lt_of_lt_of_le (by
      have : Nat.log2 2 = 1 := by decide
      simpa [Nat.pow_one] using poly_lt_regBound 2 1 x.length) (lsRegBound_mono (by omega) x.length)
  have hConstB : ∀ c ≤ max (2 * r_val + 4) M0 + 4, c < B := fun c hc =>
    lt_of_le_of_lt hc (lt_of_lt_of_le (lt_base_pow_succ_log2 _ x.length) (lsRegBound_mono (by omega) x.length))
  have hCB_all : ∀ e', 2 ^ e' < 2 * (x.length + 2) → (4 * (2 ^ e') ^ M0) ^ (2 * r_val) < B := fun e' he' =>
    sparse_pow_cb_lt_regBound x.length M0 r_val e' K_p hr_val1 he' (by dsimp [K_p]; omega)
  have hP2K1_all : ∀ e', 2 ^ e' < 2 * (x.length + 2) → 2 ^ (M0 * e' + 3) < B := fun e' he' => by
    have hPowEq : 4 * (2 ^ e') ^ M0 = 2 ^ (M0 * e' + 2) := by
      rw [show 4 = 2 ^ 2 by decide, ← Nat.pow_mul, Nat.mul_comm e' M0, ← Nat.pow_add, Nat.add_comm]
    have hp4 : 4 ≤ 2 ^ (M0 * e' + 2) := (by decide : 4 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hsq : 2 ^ (M0 * e' + 3) ≤ (2 ^ (M0 * e' + 2)) ^ 2 := by
      rw [Nat.pow_succ, sq]; exact Nat.mul_le_mul_left _ (by omega)
    exact lt_of_le_of_lt (hsq.trans ((Nat.pow_le_pow_right (Nat.pow_pos (a := 2) (by decide))
      (by omega : 2 ≤ 2 * r_val)).trans (by rw [hPowEq]))) (hCB_all e' he')
  have hEv1 : 1 ≤ E_v := Nat.mul_pos (by omega) (by omega); have hF1 : 1 ≤ F_ex := by dsimp [F_ex]; omega
  have hKF : (Nat.log2 (E_v + 1) + 2) * F_ex + 2 ≤ K_p := by dsimp [K_p]; omega
  obtain ⟨r25, e, hSetupStep, hvr25, he1, he_le, hr6_ge, he_lt_pow,
      hr25_0, hr25_1, hr25_2, hr25_3, hr25_4, hr25_5, hr25_6, hr25_7⟩ :=
    sparse_setup_spec bLen pl_w M0 r_val rTot B x hR18 hr_val1 hB0 h2n_ltB (lsRegBound_mono (by omega) x.length)
      hConstB hCB_all hP2K1_all (fun e' he' => lt_of_le_of_lt (lsRegBound_mono (by dsimp [F_ex]; omega) _)
        (sparse_regBound_vlen_lt x.length _ E_v F_ex K_p hEv1 hF1 (sparse_vlen_le_ev x.length e' M0 r_val he') hKF))
  let k_val := M0 * e + 2; let pow2k_val := 2 ^ k_val; let vlen := (2 * r_val + 2) * k_val + r_val + 3 + x.length
  have hP2K_eq : 4 * (2 ^ e) ^ M0 = pow2k_val := by
    dsimp [pow2k_val, k_val]
    rw [show 4 = 2 ^ 2 by decide, ← Nat.pow_mul, Nat.mul_comm e M0, ← Nat.pow_add, Nat.add_comm]
  have hv_ltB : lsRegBound F_ex vlen < B :=
    sparse_regBound_vlen_lt x.length vlen E_v F_ex K_p hEv1 hF1 (sparse_vlen_le_ev x.length e M0 r_val he_le) hKF
  have hM_lt_P2K : bLen.eval x.length ≤ pow2k_val - 1 := by
    have hbl := bLen.eval_lt_regBound x.length; dsimp [lsRegBound] at hbl
    have := lt_of_lt_of_le hbl (Nat.pow_le_pow_right (by omega) (by omega : bLen.boundExp ≤ M0))
    have := (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hr6_ge M0)).trans_eq hP2K_eq
    have : 1 ≤ (x.length + 2) ^ M0 := Nat.pow_pos (by omega); omega
  have hBMf_w : inlineLSBound Mf_w vlen ≤ B :=
    le_trans (hExI.2 vlen) (le_of_lt (lt_of_le_of_lt (lsRegBound_mono (by omega) vlen) hv_ltB))
  have hBPkt_w : (2 * r_val + 2) * k_val + r_val + 4 ≤ B :=
    (by have := lsRegBound_ge_add_two hF1 vlen; dsimp [vlen] at *; omega)
  have hRunChk (st : Nat → Nat) (hvrS : ValidRegs B rTot st)
      (hp : ∀ j < 14, j ≠ 8 → j ≠ 9 → j ≠ 10 → j ≠ 11 → j ≠ 12 → j ≠ 13 → st j = r25 j)
      (hf1 : pow2k_val ≤ st 8) (hf2 : st 8 < 2 ^ (k_val + 1)) (hw1 : 1 ≤ st 9) (hw2 : st 9 < pow2k_val) :=
    let f {j} (hj : j < 8) := hp j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    hChkSpec Mf_w hMf_w hr1f_w hflen_w hbf_w hspecf_w hRchk hvrS (lsRegBound_mono (by omega) x.length)
      (by rw [(f (by omega)).trans hr25_0]; omega) (by rw [(f (by omega)).trans hr25_0, (f (by omega)).trans hr25_1])
      (by rw [(f (by omega)).trans hr25_0]; exact hf1) (by rw [(f (by omega)).trans hr25_0]; exact hf2)
      (by rw [(f (by omega)).trans hr25_0]; exact hP2K1_all e he_lt_pow) hw1
      (by rw [(f (by omega)).trans hr25_0]; exact hw2) (by rw [(f (by omega)).trans hr25_3]; exact hr_val1)
      (by rw [(f (by omega)).trans hr25_0, (f (by omega)).trans hr25_3, (f (by omega)).trans hr25_7])
      ((f (by omega)).trans hr25_4) (by rw [(f (by omega)).trans hr25_0, (f (by omega)).trans hr25_4]; exact hM_lt_P2K)
      (by rw [(f (by omega)).trans hr25_0, (f (by omega)).trans hr25_3, (f (by omega)).trans hr25_5])
      (by rw [(f (by omega)).trans hr25_5, (f (by omega)).trans hr25_6])
      (by rw [(f (by omega)).trans hr25_5]; exact hBMf_w)
      (by rw [(f (by omega)).trans hr25_0, (f (by omega)).trans hr25_3]; exact hBPkt_w)
  obtain ⟨rEnd, hLoopStep, hOut⟩ := stmtTupleSearchLoop_spec (rPow2K := 1) (rPow2K1 := 2) (rCodeBound := 7)
    (rF := 8) (rW := 9) (rCode := 10) (rOk := 14) (rAcc := 15) (rOut := 11) (rZero := 12) (rOne := 13)
    (sub := 14) (r := rTot) (B := B) (x := x) (rg := r25) (checkStmt := chk) (expected := if L x then 1 else 0)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    le_rfl (by omega) (by omega) (by omega) (by omega) (by decide) hvr25 (by omega) (by split_ifs <;> simp)
    (fun st hvrS hst_pr hf1 hf2 hw1 hw2 _ => by
      rw [hr25_1] at hf1 hw2; rw [hr25_2] at hf2
      obtain ⟨st', hStep, hvr', hpr', hSound', _⟩ := hRunChk st hvrS hst_pr hf1 hf2 hw1 hw2
      exact ⟨st', hStep, hvr', hpr', hSound'⟩)
    (fun hExp1 => by
      obtain ⟨fS, ωS, cS, hfS1, hfS2, hω1, hω2, hcS_lt, hDftEq⟩ :=
        sparse_candidate_exists bVec bLen hb_len hb_pos S c_s d_s hc_s red pl_red hred_len Mf.spaceExp hbf
          hRedEq x M0 padExp E_s A_s r_ex r_val e rfl rfl rfl rfl hr_ex1 hr_ex_gt rfl he_le hr6_ge he_lt_pow
      refine ⟨fS, ωS, cS, hr25_1 ▸ hfS1, hr25_2 ▸ hfS2, hω1, hr25_1 ▸ hω2, hr25_7 ▸ hcS_lt,
        fun st hvrS hst_pr hf_eq hw_eq hc_eq => ?_⟩
      obtain ⟨st', hStep, hvr', hpr', _, hComp'⟩ :=
        hRunChk st hvrS hst_pr (hf_eq ▸ hfS1) (hf_eq ▸ hfS2) (hw_eq ▸ hω1) (hw_eq ▸ hω2)
      have hComp_res := hComp' (fun i => by
        have hp (j : Nat) (hj : j < 8) :=
          hst_pr j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        rw [(hp 0 (by omega)).trans hr25_0, hf_eq, hw_eq, (hp 3 (by omega)).trans hr25_3,
          (hp 4 (by omega)).trans hr25_4, hc_eq]; exact hDftEq i)
      exact ⟨st', hStep, hvr', hpr', hComp_res.1, by rw [hComp_res.2, hExp1]⟩)
  exact ⟨rEnd, .seq hSetupStep hLoopStep, hOut⟩
private def stmtIsAcceptCfg (M : NLMachine) (rBM rC rOut base : Nat) : LSStmt :=
  stmtSeqList [.setConst (base + 3) M.numRegs, stmtPowReg (base + 5) rBM (base + 3) base,
    .divMod (base + 1) (base + 2) rC base, stmtDispatchNLPC (base + 1) (base + 4)
      (fun ins => match ins with | .det (.halt true) => .setConst rOut 1 | _ => .setConst rOut 0) 0 M.prog]
private theorem stmtIsAcceptCfg_valid_above {M : NLMachine} {rBM rC rOut base r minB : Nat}
    (hBM : rBM < base) (hC : rC < base) (hO : rOut < base)
    (hmO : minB ≤ rOut) (hmB : minB ≤ base) (hr : base + 10 ≤ r) :
    (stmtIsAcceptCfg M rBM rC rOut base).valid r minB = true := by
  have hp := stmtPowReg_valid_above (base := base + 5) (rBase := rBM) (rExp := base + 3) (rOut := base)
    (r := r) (minB := minB) (by omega) (by omega) (by omega) hmB (by omega) (by omega)
  have hd := stmtDispatchNLPC_valid (r := r) (base := minB) (rPC := base + 1) (rTmp := base + 4)
    (mkArm := fun ins => match ins with | .det (.halt true) => .setConst rOut 1 | _ => .setConst rOut 0)
    (by omega) (by omega) (by omega) (by omega) 0 M.prog fun ins _ => by
      cases ins with
      | det i => cases i with | halt a => cases a <;> simp [LSStmt.valid] <;> omega | _ => simp [LSStmt.valid]; omega
      | nondetBranch _ _ => simp [LSStmt.valid]; omega
  dsimp only [stmtIsAcceptCfg]; refine stmtSeqList_valid _ fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> first | exact hp | exact hd | (simp [LSStmt.valid]; omega)
private theorem stmtIsAcceptCfg_spec {M : NLMachine} (hM : M.WellFormed)
    {rBM rC rOut base r B n_val : Nat} {x : Word} {rg : Nat → Nat}
    (hBM : rBM < base) (hC : rC < base) (hO : rOut < base) (hr : base + 10 ≤ r) (hvr : ValidRegs B r rg)
    (hBM_eq : rg rBM = lsRegBound M.spaceExp n_val) (hC_lt : rg rC < M.configCount n_val)
    (hNr : M.numRegs < B) (hCC_lt : M.configCount n_val < B) (_hPL_le : M.prog.length ≤ B) (hB2 : 2 ≤ B) :
    ∃ rg', LSBigStep r B x (stmtIsAcceptCfg M rBM rC rOut base) rg rg' ∧
      rg' rOut = (if M.isAcceptCfg n_val (rg rC) then 1 else 0) ∧ ∀ j < base, j ≠ rOut → rg' j = rg j := by
  have hB0 : 0 < B := (by omega); let BM := lsRegBound M.spaceExp n_val; have hBM_pos : 0 < BM := lsRegBound_pos _ _
  have hPow_le : BM ^ M.numRegs ≤ M.configCount n_val := Nat.le_mul_of_pos_left _ hM.1
  let s1 := updateReg r B rg (base + 3) M.numRegs
  have hs1 : s1 (base + 3) = M.numRegs ∧ s1 rBM = BM := ⟨by dsimp [s1]; rw [updateReg_same (by omega),
    Nat.mod_eq_of_lt hNr], by dsimp [s1]; rw [updateReg_ne (by omega), hBM_eq]⟩
  obtain ⟨s2, hPow, hs2_pw, hs2_p⟩ := stmtPowReg_spec (base := base + 5) (rBase := rBM) (rExp := base + 3)
    (rOut := base) (r := r) (B := B) (x := x) (rg := s1) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (validRegs_updateReg hB0 hvr _ _) hB2 fun t ht => by
      rw [hs1.1] at ht; rw [hs1.2]; exact lt_of_le_of_lt ((Nat.pow_le_pow_right hBM_pos ht).trans hPow_le) hCC_lt
  have hs2_pw' : s2 base = BM ^ M.numRegs := by rw [hs2_pw, hs1.2, hs1.1]
  have hs2_c : s2 rC = rg rC := (hs2_p rC (by omega) (by omega)).trans (updateReg_ne (by omega) rg)
  let s3 := updateReg r B (updateReg r B s2 (base + 1) (s2 rC / s2 base)) (base + 2) (s2 rC % s2 base)
  have hs3_pc : s3 (base + 1) = pcOf BM M.numRegs (rg rC) := by
    dsimp [s3, pcOf]; rw [updateReg_ne (by omega), updateReg_same (by omega), hs2_c, hs2_pw',
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (lt_trans hC_lt hCC_lt))]
  have hpc_lt : pcOf BM M.numRegs (rg rC) < M.prog.length :=
    Nat.div_lt_of_lt_mul (by dsimp [pcOf, NLMachine.configCount, lsConfigCount] at *; rwa [Nat.mul_comm])
  have hs3_lt : ∀ j < base, s3 j = rg j := fun j hj => by
    dsimp [s3, s1]; simp (disch := omega) only [updateReg_ne]
    exact (hs2_p j (by omega) (by omega)).trans (updateReg_ne (by omega) rg)
  let mkArm : NLInstr → LSStmt := fun | .det (.halt true) => .setConst rOut 1 | _ => .setConst rOut 0
  obtain ⟨rg', hDis, hOut, hPr⟩ := stmtDispatchNLPC_spec (r := r) (B := B) (rPC := base + 1) (rTmp := base + 4)
    (mkArm := mkArm) (x := x) (by omega) (by omega) 0 M.prog s3 (pcOf BM M.numRegs (rg rC))
    (M.prog[pcOf BM M.numRegs (rg rC)]) (by omega) hpc_lt (List.getElem?_eq_getElem hpc_lt)
    (by rw [Nat.zero_add, hs3_pc])
    (fun rg' => rg' rOut = (if M.isAcceptCfg n_val (rg rC) then 1 else 0) ∧ ∀ j < base, j ≠ rOut → rg' j = rg j)
    (fun st hst_ne _ => by
      have hAc : M.isAcceptCfg n_val (rg rC) =
          decide (M.prog[pcOf BM M.numRegs (rg rC)] = .det (.halt true)) := by
        dsimp [NLMachine.isAcceptCfg, BM]; rw [List.getElem?_eq_getElem hpc_lt]
        cases M.prog[pcOf BM M.numRegs (rg rC)] with
        | det i => cases i <;> first | rfl | (rename_i a; cases a <;> rfl)
        | nondetBranch _ _ => rfl
      have hm (v : Nat) (hmv : mkArm M.prog[pcOf BM M.numRegs (rg rC)] = .setConst rOut v)
          (hv : v = if M.isAcceptCfg n_val (rg rC) then 1 else 0) :
          ∃ rg', LSBigStep r B x (mkArm M.prog[pcOf BM M.numRegs (rg rC)]) st rg' ∧
            rg' rOut = (if M.isAcceptCfg n_val (rg rC) then 1 else 0) ∧ ∀ j < base, j ≠ rOut → rg' j = rg j :=
        ⟨updateReg r B st rOut v, hmv.symm ▸ .setConst rOut v st,
          by rw [updateReg_same (by omega), hv, Nat.mod_eq_of_lt (by split_ifs <;> omega)],
          fun j hj hne => by rw [updateReg_ne hne, hst_ne j (by omega), hs3_lt j hj]⟩
      by_cases hT : M.prog[pcOf BM M.numRegs (rg rC)] = .det (.halt true)
      · exact hm 1 (by simp [mkArm, hT]) (by simp [hAc, hT])
      · refine hm 0 ?_ (by simp [hAc, hT])
        cases hni : M.prog[pcOf BM M.numRegs (rg rC)] with
        | det i => cases i <;> first | exact absurd hni hT | rfl |
            (rename_i a; cases a <;> first | exact absurd hni hT | rfl)
        | nondetBranch _ _ => rfl)
  have h0 : s2 base ≠ 0 := by rw [hs2_pw']; exact Nat.ne_of_gt (Nat.pow_pos hBM_pos)
  exact ⟨rg', .seq (.setConst _ _ rg) (.seq hPow (.seq
    (by simpa only [h0, ↓reduceIte] using LSBigStep.divMod (base + 1) (base + 2) rC base s2) hDis)), hOut, hPr⟩
private def nlCheckScrap (M : NLMachine) : Nat := max 84 (41 + 3 * M.numRegs)
private def reachTranscriptLen (M : NLMachine) : PolyLen :=
  .mul (.add (.mul (.const M.prog.length) (polyAddTwoPow (M.spaceExp * M.numRegs))) (.const 1))
    (.mul (.const M.prog.length) (polyAddTwoPow (M.spaceExp * M.numRegs)))
private theorem reachTranscriptLen_eval (M : NLMachine) (n : Nat) :
    (reachTranscriptLen M).eval n = (M.configCount n + 1) * M.configCount n := by
  dsimp [reachTranscriptLen, PolyLen.eval, NLMachine.configCount, lsConfigCount, lsRegBound]
  rw [polyAddTwoPow_eval, ← Nat.pow_mul]
private theorem reachTranscriptVec_len_eq (M : NLMachine) (x : Word) :
    (reachTranscriptVec M x).length = (reachTranscriptLen M).eval x.length := by
  simp [reachTranscriptVec, reachTranscriptLen_eval]
private theorem reachTranscriptLen_pos (M : NLMachine) (hM : M.WellFormed) (n : Nat) :
    1 ≤ (reachTranscriptLen M).eval n := by
  rw [reachTranscriptLen_eval]; exact Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos hM.1 (Nat.pow_pos (lsRegBound_pos _ _)))
private def nlCheckVBit : Nat → Nat → Nat → LSStmt := fun _ i o => .ifInput i (.setConst o 1) (.setConst o 0)
private def nlCheckStep1 (Mf_w : LSMachine)
    (rK rF rPow2K rR rM rVLen rRedLen rCodeBound rCode rOm base : Nat) : LSStmt :=
  stmtSeqList [stmtLagrangeDftBit Mf_w rK rF rPow2K rR rM rVLen rRedLen rCodeBound rCode rOm (base + 6) (base + 14)
      (base + 15),
    .ifEq (base + 6) (base + 9) (.ifEq (base + 14) (base + 10) (.setConst (base + 13) 1) (.setConst (base + 13) 0))
      (.ifEq (base + 14) (base + 9) (.setConst (base + 13) 1) (.setConst (base + 13) 0))]
private def nlCheckStepU (M : NLMachine) (Mf_w : LSMachine)
    (rK rF rPow2K rR rM rVLen rRedLen rCodeBound rCode rOm base : Nat) : LSStmt :=
  stmtSeqList [.mul (base + 25) (base + 6) (base + 5), .add (base + 25) (base + 25) (base + 22),
    stmtLagrangeDftBit Mf_w rK rF rPow2K rR rM rVLen rRedLen rCodeBound rCode rOm (base + 25) (base + 26) (base + 28),
    stmtNLStepVirtual M (base + 28) base (base + 5) (base + 4) (base + 22) (base + 14) (base + 27) nlCheckVBit,
    .ifEq (base + 26) (base + 10) (.ifEq (base + 27) (base + 10) (.setConst (base + 24) 1) (.setConst (base + 24) 0))
      (.setConst (base + 24) 0)]
private def nlCheckStepW (M : NLMachine) (Mf_w : LSMachine)
    (rK rF rPow2K rR rM rVLen rRedLen rCodeBound rCode rOm base : Nat) : LSStmt :=
  stmtSeqList [.mul (base + 17) (base + 6) (base + 5), .add (base + 17) (base + 17) (base + 14),
    stmtLagrangeDftBit Mf_w rK rF rPow2K rR rM rVLen rRedLen rCodeBound rCode rOm (base + 17) (base + 18) (base + 24),
    .add (base + 19) (base + 17) (base + 5),
    stmtLagrangeDftBit Mf_w rK rF rPow2K rR rM rVLen rRedLen rCodeBound rCode rOm (base + 19) (base + 20) (base + 24),
    stmtQuantLt false (base + 23) (base + 22) (base + 5) (base + 21)
      (nlCheckStepU M Mf_w rK rF rPow2K rR rM rVLen rRedLen rCodeBound rCode rOm base),
    .ifEq (base + 18) (base + 10) (.ifEq (base + 20) (base + 10) (.setConst (base + 16) 1) (.setConst (base + 16) 0))
      (.ifEq (base + 21) (base + 10) (.ifEq (base + 20) (base + 10) (.setConst (base + 16) 1) (.setConst (base + 16) 0))
        (.ifEq (base + 20) (base + 9) (.setConst (base + 16) 1) (.setConst (base + 16) 0)))]
private def nlCheckStepAcc (M : NLMachine) (Mf_w : LSMachine)
    (rK rF rPow2K rR rM rVLen rRedLen rCodeBound rCode rOm base : Nat) : LSStmt :=
  stmtSeqList [.add (base + 14) (base + 11) (base + 6),
    stmtLagrangeDftBit Mf_w rK rF rPow2K rR rM rVLen rRedLen rCodeBound rCode rOm (base + 14) (base + 15) (base + 17),
    stmtIsAcceptCfg M (base + 4) (base + 6) (base + 16) (base + 17),
    .ifEq (base + 15) (base + 10) (.ifEq (base + 16) (base + 10) (.setConst (base + 13) 1) (.setConst (base + 13) 0))
      (.setConst (base + 13) 0)]
private def stmtNLCheck (M : NLMachine) (Mf_w : LSMachine)
    (rK rF rPow2K rR rM rVLen rRedLen rCodeBound rCode rOm rOk rAcc base : Nat) : LSStmt :=
  stmtSeqList [ .setLen base, stmtNLConfigCount M base (base + 4) (base + 5) (base + 12),
    .mul (base + 11) (base + 5) (base + 5), .setConst (base + 9) 0, .setConst (base + 10) 1,
    .setConst rOk 0, .setConst rAcc 0,
    stmtQuantLt true (base + 12) (base + 6) (base + 5) (base + 7)
      (nlCheckStep1 Mf_w rK rF rPow2K rR rM rVLen rRedLen rCodeBound rCode rOm base),
    stmtQuantLt true (base + 12) (base + 6) (base + 5) (base + 8) (stmtQuantLt true (base + 15) (base + 14)
      (base + 5) (base + 13) (nlCheckStepW M Mf_w rK rF rPow2K rR rM rVLen rRedLen rCodeBound rCode rOm base)),
    .ifEq (base + 7) (base + 10) (.ifEq (base + 8) (base + 10) (.seq (.setConst rOk 1)
      (stmtQuantLt false (base + 12) (base + 6) (base + 5) rAcc
        (nlCheckStepAcc M Mf_w rK rF rPow2K rR rM rVLen rRedLen rCodeBound rCode rOm base))) .skip) .skip ]
private theorem stmtNLCheck_valid {M : NLMachine} (hM : M.WellFormed) (Mf_w : LSMachine) (hMf : Mf_w.WellFormed)
    (rK rF rPow2K rR rM rVLen rRedLen rCodeBound rCode rOm rOk rAcc base r : Nat)
    (hK : rK < 14) (hF : rF < 14) (hP : rPow2K < 14) (hR : rR < 14) (hM' : rM < 14) (hVL : rVLen < 14)
    (hRL : rRedLen < 14) (hCB : rCodeBound < 14) (hC0 : rCode < 14) (hOm : rOm < 14)
    (hOk1 : 14 ≤ rOk) (hOk2 : rOk < base) (hAc1 : 14 ≤ rAcc) (hAc2 : rAcc < base) (hB16 : 16 ≤ base)
    (hr : base + nlCheckScrap M + Mf_w.numRegs ≤ r) :
    (stmtNLCheck M Mf_w rK rF rPow2K rR rM rVLen rRedLen rCodeBound rCode rOm rOk rAcc base).valid r 14 = true := by
  have hrS : 84 ≤ nlCheckScrap M ∧ 41 + 3 * M.numRegs ≤ nlCheckScrap M := ⟨le_max_left _ _, le_max_right _ _⟩
  have mkDFT (rI rO sB minB : Nat) (hI : rI < sB) (hO : rO < sB) (hmO : minB ≤ rO) (hmB : minB ≤ sB)
      (hsB : 14 ≤ sB ∧ sB ≤ base + 28) :=
    stmtLagrangeDftBit_valid_above hMf (rK := rK) (rF := rF) (rPow2K := rPow2K) (rR := rR) (rM := rM)
      (rVLen := rVLen) (rRedLen := rRedLen) (rCodeBound := rCodeBound) (rCode0 := rCode) (rOmega := rOm)
      (rIdx := rI) (rOut := rO) (base := sB) (r := r) (minB := minB) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hI hO (by omega) hmO hmB
  have hSU : (nlCheckStepU M Mf_w rK rF rPow2K rR rM rVLen rRedLen rCodeBound rCode rOm base).valid r (base + 23) =
      true := by
    dsimp only [nlCheckStepU]; refine stmtSeqList_valid _ fun s hs => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl | rfl | rfl | rfl
    rotate_left 2; · exact mkDFT _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact stmtNLStepVirtual_valid_above hM (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by dsimp [nlStepVirtualHeaderRegs]; omega)
        fun _ _ => by dsimp [nlCheckVBit, LSStmt.valid]; simp; omega
    all_goals (simp [LSStmt.valid]; omega)
  have hSW : (nlCheckStepW M Mf_w rK rF rPow2K rR rM rVLen rRedLen rCodeBound rCode rOm base).valid r (base + 15) =
      true := by
    dsimp only [nlCheckStepW]; refine stmtSeqList_valid _ fun s hs => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl; rotate_left 2
    · exact mkDFT _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
    rotate_left 1; · exact mkDFT _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact stmtQuantLt_valid_above (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hSU
    all_goals (simp [LSStmt.valid]; omega)
  have hS1 : (nlCheckStep1 Mf_w rK rF rPow2K rR rM rVLen rRedLen rCodeBound rCode rOm base).valid r (base + 12) =
      true := by
    dsimp only [nlCheckStep1]; refine stmtSeqList_valid _ fun s hs => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl
    · exact mkDFT _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
    · simp [LSStmt.valid]; omega
  have hSA : (nlCheckStepAcc M Mf_w rK rF rPow2K rR rM rVLen rRedLen rCodeBound rCode rOm base).valid r (base + 12) =
      true := by
    dsimp only [nlCheckStepAcc]; refine stmtSeqList_valid _ fun s hs => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; rcases hs with rfl | rfl | rfl | rfl; rotate_left 1
    · exact mkDFT _ _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact stmtIsAcceptCfg_valid_above (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    all_goals (simp [LSStmt.valid]; omega)
  have hQA := stmtQuantLt_valid_above (isAll := false) (base := base + 12) (rI := base + 6) (rBound := base + 5)
    (rOut := rAcc) (r := r) (minB := 14) (by omega) (by omega) (by omega) (by omega) hAc1 (by omega) (by omega) hSA
  dsimp only [stmtNLCheck]; refine stmtSeqList_valid _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  rotate_left 1
  · exact stmtNLConfigCount_valid_above M (rLen := base) (rBM := base + 4) (rV := base + 5) (base := base + 12)
      (r := r) (minB := 14) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rotate_left 5
  · exact stmtQuantLt_valid_above (isAll := true) (base := base + 12) (rI := base + 6) (rBound := base + 5)
      (rOut := base + 7) (r := r) (minB := 14) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) hS1
  · exact stmtQuantLt_valid_above (isAll := true) (base := base + 12) (rI := base + 6) (rBound := base + 5)
      (rOut := base + 8) (r := r) (minB := 14) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (stmtQuantLt_valid_above (isAll := true) (base := base + 15) (rI := base + 14) (rBound := base + 5)
        (rOut := base + 13) (r := r) (minB := base + 12) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) hSW)
  · dsimp only [LSStmt.valid]; rw [hQA]; simp; omega
  all_goals (simp [LSStmt.valid]; omega)
private theorem nlCheck_gateW_spec {r B : Nat} {x : Word} {rg : Nat → Nat} (p0 p1 b1 b2 : Bool)
    (h1 : rg 34 = if b1 then 1 else 0) (h2 : rg 37 = if b2 then 1 else 0)
    (h0 : rg 36 = if p0 then 1 else 0) (hp1 : p1 = decide (p0 = (b1 || b2)))
    (h25 : rg 25 = 0) (h26 : rg 26 = 1) :
    ∃ vO, LSBigStep r B x (.ifEq 34 26 (.ifEq 36 26 (.setConst 32 1) (.setConst 32 0))
        (.ifEq 37 26 (.ifEq 36 26 (.setConst 32 1) (.setConst 32 0))
          (.ifEq 36 25 (.setConst 32 1) (.setConst 32 0)))) rg (updateReg r B rg 32 vO) ∧
      vO = if p1 then 1 else 0 := by
  subst hp1; cases b1 <;> cases b2 <;> cases p0 <;> first
    | exact ⟨1, .ifEqTrue (by rw [h1, h26]; rfl) (.ifEqTrue (by rw [h0, h26]; rfl) (.setConst _ _ _)), rfl⟩
    | exact ⟨0, .ifEqTrue (by rw [h1, h26]; rfl) (.ifEqFalse (by rw [h0, h26]; decide) (.setConst _ _ _)), rfl⟩
    | exact ⟨1, .ifEqFalse (by rw [h1, h26]; decide) (.ifEqTrue (by rw [h2, h26]; rfl)
        (.ifEqTrue (by rw [h0, h26]; rfl) (.setConst _ _ _))), rfl⟩
    | exact ⟨0, .ifEqFalse (by rw [h1, h26]; decide) (.ifEqTrue (by rw [h2, h26]; rfl)
        (.ifEqFalse (by rw [h0, h26]; decide) (.setConst _ _ _))), rfl⟩
    | exact ⟨1, .ifEqFalse (by rw [h1, h26]; decide) (.ifEqFalse (by rw [h2, h26]; decide)
        (.ifEqTrue (by rw [h0, h25]; rfl) (.setConst _ _ _))), rfl⟩
    | exact ⟨0, .ifEqFalse (by rw [h1, h26]; decide) (.ifEqFalse (by rw [h2, h26]; decide)
        (.ifEqFalse (by rw [h0, h25]; decide) (.setConst _ _ _))), rfl⟩

/-! ### 2.7: Common Finite-Field & `LSStmt` Helpers (Used by Theorems A and B) -/

private theorem nlCheck_valid_iff {V : Nat} (hV : 0 < V) (G : DiGraph V) (bAt : Nat → Bool)
    (bCast : Fin ((V + 1) * V) → Bool) (hCast : ∀ idx (hi : idx < (V + 1) * V), bAt idx = bCast ⟨idx, hi⟩)
    (pred1 : Nat → Bool) (predU : Nat → Nat → Nat → Bool) (predW : Nat → Nat → Bool) (predD : Nat → Bool)
    (hp1 : ∀ w, pred1 w = decide (bAt w = decide (w = 0)))
    (hpU : ∀ d w u (hw : w < V) (hu : u < V), predU d w u = (bAt (d * V + u) && G.adj ⟨u, hu⟩ ⟨w, hw⟩))
    (hpW : ∀ d w, predW d w = decide (bAt ((d + 1) * V + w) = (bAt (d * V + w) || (List.range V).any (predU d w))))
    (hpD : ∀ d, predD d = (List.range V).all (predW d)) :
    ((List.range V).all pred1 = true ∧ (List.range V).all predD = true) ↔
      isValidReachTranscript G ⟨0, hV⟩ bCast = true := by
  have h1 : (List.range V).all pred1 = true ↔
      ∀ v : Fin V, bCast (layerIdxEquiv V (⟨0, Nat.zero_lt_succ V⟩, v)) = decide (v = ⟨0, hV⟩) := by
    simp only [List.all_eq_true, List.mem_range, hp1, decide_eq_true_eq]
    refine ⟨fun h v => ?_, fun h w hw => ?_⟩
    · rw [show layerIdxEquiv V (⟨0, Nat.zero_lt_succ V⟩, v) = ⟨v.val, by nlinarith only [v.isLt, hV]⟩ from
          Fin.ext (by dsimp [layerIdxEquiv]; omega), ← hCast v.val (by nlinarith only [v.isLt, hV])]
      simpa [Fin.ext_iff] using h v.val v.isLt
    · rw [hCast w (by nlinarith only [hw, hV]), ← show layerIdxEquiv V (⟨0, Nat.zero_lt_succ V⟩, ⟨w, hw⟩) =
        ⟨w, by nlinarith only [hw, hV]⟩ from Fin.ext (by dsimp [layerIdxEquiv]; omega)]
      simpa [Fin.ext_iff] using h ⟨w, hw⟩
  have hAny (d : Nat) (hd : d < V) (v : Fin V) : (List.range V).any (predU d v.val) = decide (∃ u : Fin V,
      bCast (layerIdxEquiv V (⟨d, Nat.lt_succ_of_lt hd⟩, u)) = true ∧ G.adj u v = true) := by
    rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]; constructor
    · rintro ⟨u, hu, hbu⟩; have huV : u < V := List.mem_range.mp hu
      rw [hpU d v.val u v.isLt huV, Bool.and_eq_true] at hbu
      exact ⟨⟨u, huV⟩, by rw [show layerIdxEquiv V (⟨d, Nat.lt_succ_of_lt hd⟩, ⟨u, huV⟩) =
        ⟨d * V + u, by nlinarith only [hd, huV]⟩ from rfl,
        ← hCast (d * V + u) (by nlinarith only [hd, huV])]; exact hbu.1, hbu.2⟩
    · rintro ⟨u, hbu, hed⟩; refine ⟨u.val, List.mem_range.mpr u.isLt, ?_⟩
      rw [hpU d v.val u.val v.isLt u.isLt, Bool.and_eq_true,
        hCast (d * V + u.val) (by nlinarith only [hd, u.isLt])]; exact ⟨hbu, hed⟩
  have h2 : (List.range V).all predD = true ↔ ∀ (d : Nat) (hd : d < V) (v : Fin V),
      bCast (layerIdxEquiv V (⟨d + 1, Nat.succ_lt_succ hd⟩, v)) =
        (bCast (layerIdxEquiv V (⟨d, Nat.lt_succ_of_lt hd⟩, v)) || decide (∃ u : Fin V,
          bCast (layerIdxEquiv V (⟨d, Nat.lt_succ_of_lt hd⟩, u)) = true ∧ G.adj u v = true)) := by
    simp only [List.all_eq_true, List.mem_range, hpD, hpW, decide_eq_true_eq]
    refine ⟨fun h d hd v => ?_, fun h d hd w hw => ?_⟩
    · have := h d hd v.val v.isLt; rw [hCast ((d + 1) * V + v.val) (by nlinarith only [hd, v.isLt]),
        hCast (d * V + v.val) (by nlinarith only [hd, v.isLt]), hAny d hd v] at this
      simpa [layerIdxEquiv] using this
    · have := h d hd ⟨w, hw⟩; rw [← hAny d hd ⟨w, hw⟩] at this; dsimp only [layerIdxEquiv, Equiv.coe_fn_mk] at this
      rwa [hCast ((d + 1) * V + w) (by nlinarith only [hd, hw]), hCast (d * V + w) (by nlinarith only [hd, hw])]
  rw [isValidReachTranscript, decide_eq_true_eq]
  exact ⟨fun ⟨a, b⟩ => ⟨h1.mp a, h2.mp b⟩, fun ⟨a, b⟩ => ⟨h1.mpr a, h2.mpr b⟩⟩
private theorem stmtNLCheck_spec {M : NLMachine} (hM : M.WellFormed) {L : Word → Bool}
    (hL : ∀ x, L x = true ↔ nlAcceptsFrom M x 0) (Mf_w : LSMachine) (hMf_w : Mf_w.WellFormed)
    (hr1f_w : 1 ≤ Mf_w.numRegs) {red_w : Word → Word} {redLen_w : Nat → Nat}
    (hflen_w : ∀ w, (red_w w).length = redLen_w w.length) (hbf_w : ∀ n, redLen_w n ≤ lsRegBound Mf_w.spaceExp n)
    (hspecf_w : ∀ w i, i < redLen_w w.length → lsHaltsWithFrom Mf_w w i (OracleCircuit.lookup (red_w w) i))
    {r B : Nat} {x : Word} {rg : Nat → Nat} (hr : 16 + nlCheckScrap M + Mf_w.numRegs ≤ r)
    (hvr : ValidRegs B r rg) (hB : lsRegBound (nlStepVirtualMinExp M) x.length ≤ B)
    (hk2 : 2 ≤ rg 0) (hP2K : rg 1 = 2 ^ rg 0) (hf1 : 2 ^ rg 0 ≤ rg 8) (hf2 : rg 8 < 2 ^ (rg 0 + 1))
    (hP2K1 : 2 ^ (rg 0 + 1) < B) (hw1 : 1 ≤ rg 9) (hw2 : rg 9 < 2 ^ rg 0) (hr1 : 1 ≤ rg 3)
    (hCB : rg 7 = (2 ^ rg 0) ^ (2 * rg 3)) (hM_eq : rg 4 = (reachTranscriptLen M).eval x.length)
    (hM_lt : rg 4 ≤ 2 ^ rg 0 - 1) (hVL : rg 5 = (2 * rg 3 + 2) * rg 0 + rg 3 + 3 + x.length)
    (hRL : rg 6 = redLen_w (rg 5)) (hBMf : inlineLSBound Mf_w (rg 5) ≤ B)
    (hBPkt : (2 * rg 3 + 2) * rg 0 + rg 3 + 4 ≤ B) :
    let Q := 2 ^ rg 0; let pktRed := fun c => red_w (encodeTuplePacket x (rg 0) (rg 8) (rg 3) c)
    let has := tupleFiberHas Q (rg 3) pktRed (pktRed (rg 10)); let val := tupleFiberVal Q (rg 3) pktRed (pktRed (rg 10))
    let bCand : Fin ((reachTranscriptLen M).eval x.length) → Bool :=
      fun i => natLagrangeDftBit (rg 0) (rg 8) (rg 9) (rg 4) has val i.val
    ∃ st', LSBigStep r B x (stmtNLCheck M Mf_w 0 8 1 3 4 5 6 7 10 9 14 15 16) rg st' ∧ ValidRegs B r st' ∧
      (∀ j < 14, st' j = rg j) ∧ (st' 14 = 1 → st' 15 = if L x then 1 else 0) ∧
      ((∀ i : Fin ((reachTranscriptLen M).eval x.length),
          bCand i = OracleCircuit.lookup (reachTranscriptVec M x) i.val) →
        st' 14 = 1 ∧ st' 15 = if L x then 1 else 0) := by
  intro Q pktRed has val bCand
  have hrS : 84 ≤ nlCheckScrap M ∧ 41 + 3 * M.numRegs ≤ nlCheckScrap M := ⟨le_max_left _ _, le_max_right _ _⟩
  obtain ⟨_, hInl, _, hSp, hNr, hBM_b, h2n⟩ := nlStepVirtualMinExp_bounds M hM
  have ⟨hB2, hB0⟩ : 2 ≤ B ∧ 0 < B := (by have := h2n x.length; omega)
  let BM := lsRegBound M.spaceExp x.length; let V := M.configCount x.length
  have hV_pos : 0 < V := Nat.mul_pos hM.1 (Nat.pow_pos (lsRegBound_pos _ _))
  have hVV_eq : (reachTranscriptLen M).eval x.length = (V + 1) * V := reachTranscriptLen_eval M x.length
  have hVV_lt : (V + 1) * V < B := by
    have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : rg 0 ≤ rg 0 + 1); omega
  have hV_lt : V < B := lt_of_le_of_lt (by rw [Nat.add_mul, Nat.one_mul]; omega) hVV_lt
  have hVSq_lt : V * V < B := lt_of_le_of_lt (by rw [Nat.add_mul, Nat.one_mul]; omega) hVV_lt
  have hPL_ltB : M.prog.length < B :=
    lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (Nat.pow_pos (lsRegBound_pos _ _))) hV_lt
  have hBM_lt : BM < B := lt_of_lt_of_le (hBM_b x.length) hB
  have hSp_lt : M.spaceExp < B := lt_of_lt_of_le (Nat.lt_trans (Nat.lt_succ_self _) (hSp x.length)) hB
  have hNr_lt : M.numRegs < B := lt_of_lt_of_le (Nat.lt_trans (Nat.lt_succ_self _) (hNr x.length)) hB
  have hInl_lt : inlineLSBound (lsShadow M) x.length ≤ B := le_trans (hInl x.length) hB
  let s1 := updateReg r B rg 16 x.length; have hs1_16 : s1 16 = x.length := by
    dsimp [s1]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt (by have := h2n x.length; omega)]
  obtain ⟨s2, hCC, _, hs2_bm, hs2_v, hs2_pr⟩ := stmtNLConfigCount_spec M hM (rLen := 16) (rBM := 20) (rV := 21)
    (base := 28) (r := r) (B := B) (x := x) (rg := s1) (by omega) (by omega) (by omega) (by omega) (by omega)
    (validRegs_updateReg hB0 hvr _ _) hB2 hSp_lt hNr_lt hPL_ltB (hs1_16 ▸ hBM_lt) (hs1_16 ▸ hV_lt)
  let ssT : List LSStmt := [.mul 27 21 21, .setConst 25 0, .setConst 26 1, .setConst 14 0, .setConst 15 0]
  let s14 := lsRunList r B x s2 ssT
  have hPre : LSBigStep r B x (stmtSeqList ([.setLen 16, stmtNLConfigCount M 16 20 21 28] ++ ssT)) rg s14 :=
    .seq (.setLen _ _) (.seq hCC (lsRunList_step ssT (r := r) (B := B) (x := x) (by simp [ssT]) _))
  let Keep (st : Nat → Nat) : Prop :=
    (∀ j < 14, st j = rg j) ∧ st 16 = x.length ∧ st 20 = BM ∧ st 21 = V ∧ st 25 = 0 ∧ st 26 = 1 ∧ st 27 = V * V
  have hKeep {st1 : Nat → Nat} (st2 : Nat → Nat) (hk : Keep st1)
      (hp : ∀ j < 28, j ≠ 22 → j ≠ 23 → j ≠ 24 → j ≠ 14 → j ≠ 15 → st2 j = st1 j) : Keep st2 := by
    refine ⟨fun j hj => (hp j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans (hk.1 j hj),
      ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      exact (hp _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans (by first
        | exact hk.2.1 | exact hk.2.2.1 | exact hk.2.2.2.1
        | exact hk.2.2.2.2.1 | exact hk.2.2.2.2.2.1 | exact hk.2.2.2.2.2.2)
  have hs14_keep : Keep s14 := by
    have hlt28 : ∀ j < 28, j ≠ 20 → j ≠ 21 → j ≠ 16 → s2 j = rg j :=
      fun j hj _ _ _ => (hs2_pr j hj (by omega) (by omega)).trans (updateReg_ne (by omega) rg)
    dsimp only [Keep]; dsimp [s14, ssT]; lsrun_tac
    exact ⟨fun j hj => by rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega),
        updateReg_ne (by omega), updateReg_ne (by omega)]; exact hlt28 j (by omega) (by omega) (by omega) (by omega),
      by rw [hs2_pr 16 (by omega) (by omega) (by omega), hs1_16], by rw [hs2_bm, hs1_16],
      by rw [hs2_v, hs1_16], Nat.zero_mod B, Nat.mod_eq_of_lt hB2, by rw [hs2_v, hs1_16, Nat.mod_eq_of_lt hVSq_lt]⟩
  have hs14_14 : s14 14 = 0 := by dsimp [s14, ssT]; lsrun_tac; exact Nat.zero_mod B
  have hvr14 := hPre.validRegs hB0 hvr
  let bAt (idx : Nat) : Bool := if h : idx < (reachTranscriptLen M).eval x.length then bCand ⟨idx, h⟩ else false
  have hDFT (rI rO sB : Nat) (st : Nat → Nat) (hI : rI < sB) (hO : rO < sB) (_hsB : 30 ≤ sB)
      (hSr : sB + 56 + Mf_w.numRegs ≤ r) (hvrS : ValidRegs B r st) (hR : ∀ j < 14, st j = rg j)
      (hIdxLt : st rI < (reachTranscriptLen M).eval x.length) :
      ∃ st', LSBigStep r B x (stmtLagrangeDftBit Mf_w 0 8 1 3 4 5 6 7 10 9 rI rO sB) st st' ∧
        st' rO = (if bAt (st rI) then 1 else 0) ∧ ∀ j < sB, j ≠ rO → st' j = st j := by
    obtain ⟨st', hSt, hOut, hPr⟩ := stmtLagrangeDftBit_spec hMf_w hr1f_w hflen_w hbf_w hspecf_w (rK := 0) (rF := 8)
      (rPow2K := 1) (rR := 3) (rM := 4) (rVLen := 5) (rRedLen := 6) (rCodeBound := 7) (rCode0 := 10)
      (rOmega := 9) (rIdx := rI) (rOut := rO) (base := sB) (r := r) (B := B) (x := x) (rg := st)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hI hO hSr hvrS (hR 0 (by omega) ▸ hk2) (by rw [hR 0 (by omega), hR 1 (by omega)]; exact hP2K)
      (by rw [hR 0 (by omega), hR 8 (by omega)]; exact hf1) (by rw [hR 0 (by omega), hR 8 (by omega)]; exact hf2)
      (hR 0 (by omega) ▸ hP2K1) (by rw [hR 0 (by omega), hR 3 (by omega), hR 7 (by omega)]; exact hCB)
      (by rw [hR 0 (by omega), hR 3 (by omega), hR 5 (by omega)]; exact hVL)
      (by rw [hR 5 (by omega), hR 6 (by omega)]; exact hRL) (hR 5 (by omega) ▸ hBMf)
      (by rw [hR 0 (by omega), hR 3 (by omega)]; exact hBPkt)
    refine ⟨st', hSt, ?_, hPr⟩
    simp only [bAt, hIdxLt, ↓reduceDIte, bCand, has, val, pktRed, hR 0 (by omega), hR 8 (by omega), hR 9 (by omega),
      hR 4 (by omega), hR 3 (by omega), hR 10 (by omega)] at hOut ⊢; exact hOut
  have hDVDFT (rT rO sB rI vI : Nat) (st : Nat → Nat) (hrT : 30 ≤ rT) (hI : rI < rT) (hTO : rT + 1 = rO)
      (hOsB : rO < sB) (hSr : sB + 56 + Mf_w.numRegs ≤ r) (hvrS : ValidRegs B r st) (hst14 : ∀ j < 14, st j = rg j)
      (h22 : st 22 < V) (h21 : st 21 = V) (hIeq : st rI = vI) (hvV : vI < V) :
      ∃ t0 t1 t2, LSBigStep r B x (.mul rT 22 21) st t0 ∧ LSBigStep r B x (.add rT rT rI) t0 t1 ∧
        LSBigStep r B x (stmtLagrangeDftBit Mf_w 0 8 1 3 4 5 6 7 10 9 rT rO sB) t1 t2 ∧ ValidRegs B r t2 ∧
        t2 rT = st 22 * V + vI ∧ t2 rO = (if bAt (st 22 * V + vI) then 1 else 0) ∧ ∀ j < rT, t2 j = st j := by
    let t0 := updateReg r B st rT (st 22 * st 21); let t1 := updateReg r B t0 rT (t0 rT + t0 rI)
    have ht0_T : t0 rT = st 22 * V := by dsimp [t0]; rw [updateReg_same (by omega), h21,
      Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mul_le_mul_right V h22.le) hVSq_lt)]
    have ht1_T : t1 rT = st 22 * V + vI := by dsimp [t1]; rw [updateReg_same (by omega), ht0_T,
      show t0 rI = vI from (updateReg_ne (by omega) st).trans hIeq,
      Nat.mod_eq_of_lt (lt_trans (by nlinarith only [h22, hvV]) hVV_lt)]
    have ht1_lt : ∀ j < rT, t1 j = st j := fun j hj => by dsimp [t1, t0]; simp (disch := omega) only [updateReg_ne]
    have hvr1 : ValidRegs B r t1 := validRegs_updateReg hB0 (validRegs_updateReg hB0 hvrS rT _) rT _
    obtain ⟨t2, hD, ht2_O, ht2_p⟩ := hDFT rT rO sB t1 (by omega) (by omega) (by omega) hSr hvr1
      (fun j hj => (ht1_lt j (by omega)).trans (hst14 j hj)) (by rw [ht1_T, hVV_eq]; nlinarith only [h22, hvV])
    exact ⟨t0, t1, t2, .mul _ _ _ st, .add _ _ _ t0, hD, hD.validRegs hB0 hvr1,
      (ht2_p rT (by omega) (by omega)).trans ht1_T, ht1_T ▸ ht2_O,
      fun j hj => (ht2_p j (by omega) (by omega)).trans (ht1_lt j hj)⟩
  have hAnd26 (rA rB rOut : Nat) (st : Nat → Nat) (b1 b2 : Bool)
      (hA : st rA = if b1 then 1 else 0) (hB' : st rB = if b2 then 1 else 0) (h26 : st 26 = 1) :
      ∃ vO, LSBigStep r B x (.ifEq rA 26 (.ifEq rB 26 (.setConst rOut 1) (.setConst rOut 0)) (.setConst rOut 0))
          st (updateReg r B st rOut vO) ∧ vO = (if b1 && b2 then 1 else 0) := by
    cases b1; exact ⟨0, .ifEqFalse (by rw [hA, h26]; decide) (.setConst _ _ _), rfl⟩
    cases b2; exact ⟨0, .ifEqTrue (by rw [hA, h26]; rfl) (.ifEqFalse (by rw [hB', h26]; decide) (.setConst _ _ _)), rfl⟩
    exact ⟨1, .ifEqTrue (by rw [hA, h26]; rfl) (.ifEqTrue (by rw [hB', h26]; rfl) (.setConst _ _ _)), rfl⟩
  let pred1 (w : Nat) : Bool := decide (bAt w = decide (w = 0))
  obtain ⟨s15, hQ1, hvr15, hs15_23, hs15_pr⟩ := stmtQuantLt_spec (isAll := true) (base := 28) (rI := 22)
    (rBound := 21) (rOut := 23) (r := r) (B := B) (x := x) (rg := s14) (nlCheckStep1 Mf_w 0 8 1 3 4 5 6 7 10 9 16)
    (pred := pred1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hvr14 hB2
    (hs14_keep.2.2.2.1 ▸ hV_lt) fun w st hw hvrS hstW hstPr => by
      have hwV : w < V := by rwa [hs14_keep.2.2.2.1] at hw
      have hwM : st 22 < (reachTranscriptLen M).eval x.length := by rw [hstW, hVV_eq]; nlinarith only [hwV, hV_pos]
      have hstK := hKeep st hs14_keep (fun j hj _ h23 _ _ _ => hstPr j hj (by omega) h23)
      obtain ⟨u1, hD1, hu1_o, hu1_p⟩ := hDFT 22 30 31 st (by omega) (by omega) (by omega) (by omega) hvrS hstK.1 hwM
      have hu1_22 : u1 22 = w := (hu1_p 22 (by omega) (by omega)).trans hstW
      have hu1_25 : u1 25 = 0 := (hu1_p 25 (by omega) (by omega)).trans hstK.2.2.2.2.1
      have hu1_26 : u1 26 = 1 := (hu1_p 26 (by omega) (by omega)).trans hstK.2.2.2.2.2.1
      obtain ⟨vO, hIf, hvO⟩ : ∃ vO, LSBigStep r B x (.ifEq 22 25
          (.ifEq 30 26 (.setConst 29 1) (.setConst 29 0)) (.ifEq 30 25 (.setConst 29 1) (.setConst 29 0)))
          u1 (updateReg r B u1 29 vO) ∧ vO = if pred1 w then 1 else 0 := by
        dsimp only [pred1]; by_cases hw0 : w = 0 <;> rcases Bool.dichotomy (bAt w) with hb | hb
        · exact ⟨0, .ifEqTrue (by rw [hu1_22, hu1_25, hw0]) (.ifEqFalse (by rw [hu1_o, hstW, hb, hu1_26]; decide)
            (.setConst _ _ _)), by rw [hw0] at hb; simp [hw0, hb]⟩
        · exact ⟨1, .ifEqTrue (by rw [hu1_22, hu1_25, hw0])
            (.ifEqTrue (by rw [hu1_o, hstW, hb, hu1_26]; rfl) (.setConst _ _ _)), by rw [hw0] at hb; simp [hw0, hb]⟩
        · exact ⟨1, .ifEqFalse (by rw [hu1_22, hu1_25]; exact hw0)
            (.ifEqTrue (by rw [hu1_o, hstW, hb, hu1_25]; rfl) (.setConst _ _ _)), by simp [hw0, hb]⟩
        · exact ⟨0, .ifEqFalse (by rw [hu1_22, hu1_25]; exact hw0)
            (.ifEqFalse (by rw [hu1_o, hstW, hb, hu1_25]; decide) (.setConst _ _ _)), by simp [hw0, hb]⟩
      exact ⟨updateReg r B u1 29 vO, .seq hD1 hIf, validRegs_updateReg hB0 (hD1.validRegs hB0 hvrS) _ _,
        by rw [updateReg_same (by omega), hvO, Nat.mod_eq_of_lt (by split_ifs <;> omega)],
        fun j hj hne => by rw [updateReg_ne hne, hu1_p j (by omega) (by omega)]⟩
  have hs15_keep := hKeep s15 hs14_keep (fun j hj h22 h23 _ _ _ => hs15_pr j hj h23 h22)
  have hs15_14 : s15 14 = 0 := (hs15_pr 14 (by omega) (by omega) (by omega)).trans hs14_14
  let predU (d w u : Nat) : Bool := bAt (d * V + u) && nlStep M.prog M.numRegs BM x u w
  let predW (d w : Nat) : Bool := decide (bAt ((d + 1) * V + w) = (bAt (d * V + w) || (List.range V).any (predU d w)))
  let predD (d : Nat) : Bool := (List.range V).all (predW d)
  obtain ⟨s16, hQ2, hvr16, hs16_24, hs16_pr⟩ := stmtQuantLt_spec (isAll := true) (base := 28) (rI := 22)
    (rBound := 21) (rOut := 24) (r := r) (B := B) (x := x) (rg := s15)
    (stmtQuantLt true 31 30 21 29 (nlCheckStepW M Mf_w 0 8 1 3 4 5 6 7 10 9 16)) (pred := predD) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hvr15 hB2 (hs15_keep.2.2.2.1 ▸ hV_lt)
    fun d st hd hvrS hstD hstPr => by
      have hdV : d < V := by rwa [hs15_keep.2.2.2.1] at hd
      have hstK := hKeep st hs15_keep (fun j hj h22 _ h24 _ _ => hstPr j hj h22 h24)
      obtain ⟨stW, hQW, hvrW, hstW29, hstWpr⟩ := stmtQuantLt_spec (isAll := true) (base := 31) (rI := 30)
        (rBound := 21) (rOut := 29) (r := r) (B := B) (x := x) (rg := st)
        (nlCheckStepW M Mf_w 0 8 1 3 4 5 6 7 10 9 16) (pred := predW d) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) hvrS hB2 (hstK.2.2.2.1 ▸ hV_lt) fun w stw hw hvrW hstwW hstwPr => by
          have hwV : w < V := by rwa [hstK.2.2.2.1] at hw
          have hstwK := hKeep stw hstK (fun j hj _ _ _ _ _ => hstwPr j (by omega) (by omega) (by omega))
          have hstw_22 : stw 22 = d := (hstwPr 22 (by omega) (by omega) (by omega)).trans hstD
          obtain ⟨w0, w1, w2, hWm, hWa, hWd, hvr_w2, hw2_33, hw2_34, hw2_lt⟩ := hDVDFT 33 34 40 30 w stw (by omega)
            (by omega) rfl (by omega) (by omega) hvrW hstwK.1 (hstw_22 ▸ hdV) hstwK.2.2.2.1 hstwW hwV
          rw [hstw_22] at hw2_33 hw2_34; let w3 := updateReg r B w2 35 (w2 33 + w2 21)
          have hw3_35 : w3 35 = (d + 1) * V + w := by
            dsimp [w3]; rw [updateReg_same (by omega), hw2_33, hw2_lt 21 (by omega), hstwK.2.2.2.1,
              show d * V + w + V = (d + 1) * V + w by ring,
              Nat.mod_eq_of_lt (lt_trans (by nlinarith only [hdV, hwV]) hVV_lt)]
          have hw3_lt : ∀ j < 35, w3 j = w2 j := fun j _ => updateReg_ne (by omega) w2
          have hvr_w3 := validRegs_updateReg hB0 hvr_w2 35 (w2 33 + w2 21)
          obtain ⟨w4, hDw4, hw4_36, hw4_p⟩ := hDFT 35 36 40 w3 (by omega) (by omega) (by omega) (by omega) hvr_w3
            (fun j hj => (hw3_lt j (by omega)).trans ((hw2_lt j (by omega)).trans (hstwK.1 j hj)))
            (by rw [hw3_35, hVV_eq]; nlinarith only [hdV, hwV])
          have hw4_lt : ∀ j < 33, w4 j = stw j :=
            fun j hj => (hw4_p j (by omega) (by omega)).trans ((hw3_lt j (by omega)).trans (hw2_lt j hj))
          obtain ⟨w5, hQU, hvr_w5, hw5_37, hw5_pr⟩ := stmtQuantLt_spec (isAll := false) (base := 39) (rI := 38)
            (rBound := 21) (rOut := 37) (r := r) (B := B) (x := x) (rg := w4)
            (nlCheckStepU M Mf_w 0 8 1 3 4 5 6 7 10 9 16) (pred := predU d w) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) (by omega) (hDw4.validRegs hB0 hvr_w3) hB2
            (by rw [hw4_lt 21 (by omega), hstwK.2.2.2.1]; exact hV_lt) fun u stu hu hvrU hstuU hstuPr => by
              have huV : u < V := by rwa [hw4_lt 21 (by omega), hstwK.2.2.2.1] at hu
              have hstu_lt : ∀ j < 33, stu j = stw j :=
                fun j hj => (hstuPr j (by omega) (by omega) (by omega)).trans (hw4_lt j hj)
              obtain ⟨u0, u1, u2, hUm, hUa, hUd, hvr_u2, _, hu2_42, hu2_lt⟩ := hDVDFT 41 42 44 38 u stu (by omega)
                (by omega) rfl (by omega) (by omega) hvrU (fun j hj => (hstu_lt j (by omega)).trans (hstwK.1 j hj))
                (by rw [hstu_lt 22 (by omega), hstw_22]; exact hdV) (by rw [hstu_lt 21 (by omega), hstwK.2.2.2.1])
                hstuU huV
              rw [hstu_lt 22 (by omega), hstw_22] at hu2_42
              have hu2_22 : ∀ j < 33, u2 j = stw j := fun j hj => (hu2_lt j (by omega)).trans (hstu_lt j hj)
              obtain ⟨u3, hSV, hu3_43, hu3_p⟩ := stmtNLStepVirtual_spec hM (base := 44) (rVLen := 16) (rV := 21)
                (rBM := 20) (rC1 := 38) (rC2 := 30) (rOut := 43) (r := r) (B := B) (x_host := x) (x_virt := x)
                (rg := u2) (vBitStmt := nlCheckVBit) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (by dsimp [nlStepVirtualHeaderRegs]; omega) hvr_u2 (by rw [hu2_22 16 (by omega), hstwK.2.1])
                (by rw [hu2_22 21 (by omega), hstwK.2.2.2.1]) (by rw [hu2_22 20 (by omega), hstwK.2.2.1]) hInl_lt
                fun idxReg stv _ _ _ => by
                  let vO := 44 + 6 + 2 * M.numRegs + 6
                  have hvO_lt : vO < r := by dsimp [vO, nlStepVirtualHeaderRegs] at *; omega
                  cases hlk : OracleCircuit.lookup x (stv (44 + 6 + 2 * M.numRegs + 7 + idxReg)) <;>
                    exact ⟨updateReg r B stv vO _, by first | exact .ifInputFalse hlk (.setConst _ 0 stv)
                                                            | exact .ifInputTrue hlk (.setConst _ 1 stv),
                      by dsimp [vO]; rw [updateReg_same hvO_lt]; simp [Nat.mod_eq_of_lt hB2],
                      fun _ _ hj => updateReg_ne hj stv⟩
              obtain ⟨vO, hAnd, hvO⟩ := hAnd26 42 43 40 u3 (bAt (d * V + u)) (nlStep M.prog M.numRegs BM x u w)
                ((hu3_p 42 (by omega) (by omega)).trans hu2_42)
                (by rw [hu3_43, (hu2_lt 38 (by omega)).trans hstuU, hu2_22 30 (by omega), hstwW])
                ((hu3_p 26 (by omega) (by omega)).trans ((hu2_22 26 (by omega)).trans hstwK.2.2.2.2.2.1))
              exact ⟨updateReg r B u3 40 vO, .seq hUm (.seq hUa (.seq hUd (.seq hSV hAnd))),
                validRegs_updateReg hB0 (hSV.validRegs hB0 hvr_u2) _ _,
                by rw [updateReg_same (by omega), hvO, Nat.mod_eq_of_lt (by split_ifs <;> omega)],
                fun j hj hne => by rw [updateReg_ne hne, hu3_p j (by omega) (by omega), hu2_lt j hj]⟩
          obtain ⟨vO, hStW, hvO⟩ := nlCheck_gateW_spec (rg := w5) (r := r) (B := B) (x := x)
            (bAt ((d + 1) * V + w)) (predW d w) (bAt (d * V + w)) ((List.range V).any (predU d w))
            ((hw5_pr 34 (by omega) (by omega) (by omega)).trans ((hw4_p 34 (by omega) (by omega)).trans
              ((hw3_lt 34 (by omega)).trans hw2_34)))
            (by simpa [hw4_lt 21 (by omega), hstwK.2.2.2.1] using hw5_37)
            ((hw5_pr 36 (by omega) (by omega) (by omega)).trans (hw3_35 ▸ hw4_36)) rfl
            ((hw5_pr 25 (by omega) (by omega) (by omega)).trans ((hw4_lt 25 (by omega)).trans hstwK.2.2.2.2.1))
            ((hw5_pr 26 (by omega) (by omega) (by omega)).trans ((hw4_lt 26 (by omega)).trans hstwK.2.2.2.2.2.1))
          exact ⟨updateReg r B w5 32 vO,
            .seq hWm (.seq hWa (.seq hWd (.seq (.add _ _ _ w2) (.seq hDw4 (.seq hQU hStW))))),
            validRegs_updateReg hB0 hvr_w5 _ _,
            by rw [updateReg_same (by omega), hvO, Nat.mod_eq_of_lt (by split_ifs <;> omega)],
            fun j hj hne => by rw [updateReg_ne hne, hw5_pr j (by omega) (by omega) (by omega), hw4_lt j hj]⟩
      exact ⟨stW, hQW, hvrW, by simpa [predD, hstK.2.2.2.1] using hstW29,
        fun j hj hne => hstWpr j (by omega) hne (by omega)⟩
  have hs16_keep := hKeep s16 hs15_keep (fun j hj h22 _ h24 _ _ => hs16_pr j hj h24 h22)
  have hs16_14 : s16 14 = 0 := (hs16_pr 14 (by omega) (by omega) (by omega)).trans hs15_14
  let bCast : Fin ((V + 1) * V) → Bool := fun i => bCand ⟨i.val, by rw [hVV_eq]; exact i.isLt⟩
  have hbAt_cast : ∀ idx (h : idx < (V + 1) * V), bAt idx = bCast ⟨idx, h⟩ :=
    fun idx h => by dsimp [bAt, bCast]; simp only [hVV_eq, h, ↓reduceDIte]
  have hValidIff : (s16 23 = 1 ∧ s16 24 = 1) ↔ isValidReachTranscript (nlConfigGraph M x) ⟨0, hV_pos⟩ bCast = true := by
    rw [hs16_pr 23 (by omega) (by omega) (by omega),
      show s15 23 = if (List.range V).all pred1 then 1 else 0 by simpa [hs14_keep.2.2.2.1] using hs15_23,
      show s16 24 = if (List.range V).all predD then 1 else 0 by simpa [hs15_keep.2.2.2.1] using hs16_24,
      ← nlCheck_valid_iff hV_pos (nlConfigGraph M x) bAt bCast hbAt_cast pred1 predU predW predD
        (fun _ => rfl) (fun _ _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl)]
    exact ⟨fun ⟨h1, h2⟩ => ⟨by by_contra hc; simp [hc] at h1, by by_contra hc; simp [hc] at h2⟩,
      fun ⟨h1, h2⟩ => by rw [h1, h2]; exact ⟨rfl, rfl⟩⟩
  by_cases hBoth : s16 23 = 1 ∧ s16 24 = 1
  · have hbEq := (isValidReachTranscript_iff (nlConfigGraph M x) ⟨0, hV_pos⟩ bCast).mp (hValidIff.mp hBoth)
    let s17 := updateReg r B s16 14 1
    have hs17_keep := hKeep s17 hs16_keep (fun _ _ _ _ _ h14 _ => updateReg_ne h14 s16)
    have hs17_14 : s17 14 = 1 := by dsimp [s17]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hB2]
    let predAcc (c : Nat) : Bool := bAt (V * V + c) && M.isAcceptCfg x.length c
    obtain ⟨s18, hQ3, hvr18, hs18_15, hs18_pr⟩ := stmtQuantLt_spec (isAll := false) (base := 28) (rI := 22)
      (rBound := 21) (rOut := 15) (r := r) (B := B) (x := x) (rg := s17)
      (nlCheckStepAcc M Mf_w 0 8 1 3 4 5 6 7 10 9 16) (pred := predAcc) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (validRegs_updateReg hB0 hvr16 14 1) hB2 (hs17_keep.2.2.2.1 ▸ hV_lt)
      fun c st hc hvrS hstC hstPr => by
        have hcV : c < V := by rwa [hs17_keep.2.2.2.1] at hc
        have hvc_lt : V * V + c < (reachTranscriptLen M).eval x.length := by rw [hVV_eq]; nlinarith only [hcV, hV_pos]
        have hstK := hKeep st hs17_keep (fun j hj h22 _ _ _ h15 => hstPr j hj h22 h15)
        let a0 := updateReg r B st 30 (st 27 + st 22); have ha0_30 : a0 30 = V * V + c := by
          dsimp [a0]; rw [updateReg_same (by omega), hstK.2.2.2.2.2.2, hstC,
            Nat.mod_eq_of_lt (lt_trans (hVV_eq ▸ hvc_lt) hVV_lt)]
        have ha0_lt : ∀ j < 30, a0 j = st j := fun j _ => updateReg_ne (by omega) st
        obtain ⟨a1, hDa1, ha1_31, ha1_p⟩ := hDFT 30 31 33 a0 (by omega) (by omega) (by omega) (by omega)
          (validRegs_updateReg hB0 hvrS _ _) (fun j hj => (ha0_lt j (by omega)).trans (hstK.1 j hj)) (ha0_30 ▸ hvc_lt)
        have ha1_lt : ∀ j < 30, a1 j = st j := fun j hj => (ha1_p j (by omega) (by omega)).trans (ha0_lt j hj)
        obtain ⟨a2, hIa2, ha2_32, ha2_p⟩ := stmtIsAcceptCfg_spec hM (rBM := 20) (rC := 22) (rOut := 32) (base := 33)
          (r := r) (B := B) (n_val := x.length) (x := x) (rg := a1) (by omega) (by omega) (by omega) (by omega)
          (hDa1.validRegs hB0 (validRegs_updateReg hB0 hvrS _ _)) (by rw [ha1_lt 20 (by omega), hstK.2.2.1])
          (by rw [ha1_lt 22 (by omega), hstC]; exact hcV) hNr_lt hV_lt hPL_ltB.le hB2
        obtain ⟨vO, hAnd, hvO⟩ := hAnd26 31 32 29 a2 (bAt (V * V + c)) (M.isAcceptCfg x.length c)
          ((ha2_p 31 (by omega) (by omega)).trans (ha0_30 ▸ ha1_31)) (by rw [ha2_32, ha1_lt 22 (by omega), hstC])
          ((ha2_p 26 (by omega) (by omega)).trans ((ha1_lt 26 (by omega)).trans hstK.2.2.2.2.2.1))
        exact ⟨updateReg r B a2 29 vO, .seq (.add _ _ _ st) (.seq hDa1 (.seq hIa2 hAnd)),
          validRegs_updateReg hB0 (hIa2.validRegs hB0 (hDa1.validRegs hB0 (validRegs_updateReg hB0 hvrS _ _))) _ _,
          by rw [updateReg_same (by omega), hvO, Nat.mod_eq_of_lt (by split_ifs <;> omega)],
          fun j hj hne => by rw [updateReg_ne hne, (ha2_p j (by omega) (by omega)).trans (ha1_lt j hj)]⟩
    have hAccIff : (List.range V).any predAcc = L x := by
      have hAccReach := nlAcceptsFrom_zero_iff_reachIn M hM x; dsimp only at hAccReach
      rw [Bool.eq_iff_iff, hL x, hAccReach]; simp only [List.any_eq_true, List.mem_range, predAcc, Bool.and_eq_true]
      have hIdx (c : Nat) (hc : c < V) : (V * V + c) / M.configCount x.length = V ∧
          (V * V + c) % M.configCount x.length = c :=
        ⟨by change (V * V + c) / V = V; rw [show V * V + c = c + V * V by omega,
            Nat.add_mul_div_right _ _ hV_pos, Nat.div_eq_of_lt hc, Nat.zero_add],
         by change (V * V + c) % V = c; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hc]⟩
      refine ⟨fun ⟨c, hcV, hbr, hacc⟩ => ⟨⟨c, hcV⟩, ?_, hacc⟩,
        fun ⟨cAcc, hreach, hacc⟩ => ⟨cAcc.val, cAcc.isLt, ?_, hacc⟩⟩
      · rw [hbAt_cast (V * V + c) (by nlinarith only [hcV, hV_pos]), hbEq] at hbr
        simpa only [reachTranscript, layerIdxEquiv, Equiv.coe_fn_symm_mk, (hIdx c hcV).1, (hIdx c hcV).2] using hbr
      · rw [hbAt_cast (V * V + cAcc.val) (by nlinarith only [cAcc.isLt, hV_pos]), hbEq]
        simpa only [reachTranscript, layerIdxEquiv, Equiv.coe_fn_symm_mk, (hIdx cAcc.val cAcc.isLt).1,
          (hIdx cAcc.val cAcc.isLt).2] using hreach
    have hs18_15' : s18 15 = if L x then 1 else 0 := by simpa [hs17_keep.2.2.2.1, hAccIff] using hs18_15
    exact ⟨s18, lsBigStep_seqList_append' ([.setLen 16, stmtNLConfigCount M 16 20 21 28] ++ ssT) _ (by simp [ssT])
      (by simp) hPre (.seq hQ1 (.seq hQ2 (.ifEqTrue (by rw [hBoth.1, hs16_keep.2.2.2.2.2.1])
        (.ifEqTrue (by rw [hBoth.2, hs16_keep.2.2.2.2.2.1]) (.seq (.setConst _ _ s16) hQ3))))), hvr18,
      fun j hj => (hs18_pr j (by omega) (by omega) (by omega)).trans (hs17_keep.1 j hj), fun _ => hs18_15',
      fun _ => ⟨(hs18_pr 14 (by omega) (by omega) (by omega)).trans hs17_14, hs18_15'⟩⟩
  · refine ⟨s16, lsBigStep_seqList_append' ([.setLen 16, stmtNLConfigCount M 16 20 21 28] ++ ssT) _ (by simp [ssT])
      (by simp) hPre (.seq hQ1 (.seq hQ2 ?_)), hvr16, hs16_keep.1,
      (fun h => by rw [hs16_14] at h; cases h), fun hall => by
        exfalso; apply hBoth; rw [hValidIff]
        have hbEq' : bCast = reachTranscript (nlConfigGraph M x) ⟨0, hV_pos⟩ := by
          funext idx; dsimp only [bCast]; rw [hall ⟨idx.val, by rw [hVV_eq]; exact idx.isLt⟩]
          dsimp only [OracleCircuit.lookup, reachTranscriptVec]
          rw [List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact idx.isLt), Option.getD_some,
            List.getElem_map, List.getElem_range]; dsimp only [reachTranscript, layerIdxEquiv, Equiv.coe_fn_symm_mk]
          rw [Bool.eq_iff_iff, graphReachBool_eq_true_iff _ V (fun _ _ _ he => (nlStep_lt M.prog M.numRegs BM x he).2),
            reachIn_nlConfigGraph_iff M x hV_pos ⟨0, hV_pos⟩ (idx.val / V) ⟨idx.val % V, Nat.mod_lt _ hV_pos⟩]; rfl
        rw [hbEq']; exact reachTranscript_isValid _ _⟩
    by_cases h23 : s16 23 = 1
    · exact .ifEqTrue (by rw [h23, hs16_keep.2.2.2.2.2.1])
        (.ifEqFalse (by rw [hs16_keep.2.2.2.2.2.1]; exact fun h => hBoth ⟨h23, h⟩) (.skip s16))
    · exact .ifEqFalse (by rw [hs16_keep.2.2.2.2.2.1]; exact h23) (.skip s16)

/-- **Theorem B (Cai–Sivakumar 1999): Sparse `NL`-Hard Collapse (`NL ≤^L_m S ⇒ NL = L`).** If
there exists a sparse language `S` that is `NL`-hard under deterministic logspace many-one
reductions, then every language in `NL` collapses unconditionally to deterministic logspace `L`
(hence also lies in uniform `NC²` and polynomial time `P`). -/
theorem cai_sivakumar_nl_sparse_collapse_to_l {S : Word → Bool} (hS : IsSparse S)
    (hHard : ∀ L' : Word → Bool, InNL L' → LogSpaceManyOneRed L' S) {L : Word → Bool} (hL : InNL L) : InL L := by
  rcases hL with ⟨M, hM, hML⟩; have hTupleNL : InNL (tupleEvalLang (reachTranscriptVec M)) := by
    rw [← nlTupleEvalLang_eq M]; exact nlTupleEvalLang_in_InNL M hM
  exact sparse_tupleEval_collapse_to_inL L (reachTranscriptVec M) (reachTranscriptLen M)
    (reachTranscriptVec_len_eq M) (reachTranscriptLen_pos M hM) S hS (hHard _ hTupleNL)
    (nlStepVirtualMinExp M) (nlCheckScrap M) (stmtNLCheck M) (stmtNLCheck_valid hM) (stmtNLCheck_spec hM hML)

/-- **Cai–Sivakumar `NL = L` Equivalence Corollary:** Under the existence of a sparse `NL`-hard
language under `≤^L_m`, deterministic and nondeterministic logspace coincide (`InL ↔ InNL`). -/
theorem cai_sivakumar_nl_iff_l {S : Word → Bool} (hS : IsSparse S)
    (hHard : ∀ L' : Word → Bool, InNL L' → LogSpaceManyOneRed L' S) :
    ∀ L : Word → Bool, InL L ↔ InNL L :=
  fun L => ⟨inL_subset_inNL_via_vl L, cai_sivakumar_nl_sparse_collapse_to_l hS hHard⟩

/-! ## Section 3: Hartmanis's `NL`/Tally Conjecture Resolution, `IsTally ⊆ P/poly`, & Live Atlas -/

private def tallyConjGates (n : Nat) : Nat → List OracleCircuit.Gate
  | 0 => [.verum]
  | m + 1 => tallyConjGates n m ++ [.conj (n + m) m]
private theorem tallyConjGates_len (n : Nat) : ∀ m, (tallyConjGates n m).length = m + 1
  | 0 => rfl
  | m + 1 => by simp [tallyConjGates, tallyConjGates_len n m]
private theorem tallyConjGates_valid (n : Nat) : ∀ m j (hj : j < (tallyConjGates n m).length),
    let g := tallyConjGates n m; g[j].valid n (n + j) = true
  | 0, 0, _ => rfl
  | m + 1, j, hj => by
      have hl := tallyConjGates_len n m; dsimp only [tallyConjGates] at hj ⊢
      by_cases hlt : j < (tallyConjGates n m).length
      · rw [List.getElem_append_left hlt]; exact tallyConjGates_valid n m j hlt
      · rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]
        have hlen : j = (tallyConjGates n m).length := by simp at hj; omega
        subst hlen; simp [OracleCircuit.Gate.valid, hl]; omega
private def tallyAllTrueCircuit (n : Nat) : OracleCircuit.Circuit :=
  ⟨n, (List.range n).map OracleCircuit.Gate.input ++ tallyConjGates n n, 2 * n⟩
private theorem tallyAllTrueCircuit_wf (n : Nat) : (tallyAllTrueCircuit n).WellFormed := by
  refine ⟨by simp [tallyAllTrueCircuit, tallyConjGates_len]; omega, fun ⟨i, hi⟩ => ?_⟩
  let xs1 := (List.range n).map OracleCircuit.Gate.input; let xs2 := tallyConjGates n n
  let xs := xs1 ++ xs2; have hi' : i < xs.length := by simpa [tallyAllTrueCircuit, xs, xs1, xs2] using hi
  change xs[i].valid n i = true; by_cases hlt : i < xs1.length
  · dsimp only [xs]; rw [List.getElem_append_left hlt]; simp only [xs1, List.length_map, List.length_range] at hlt
    simp [xs1, OracleCircuit.Gate.valid, hlt]
  · dsimp only [xs]; rw [List.getElem_append_right (Nat.le_of_not_lt hlt)]; have hxs1 : xs1.length = n := by simp [xs1]
    have hsub : n + (i - xs1.length) = i := by omega
    have hj : i - xs1.length < xs2.length := by simp [xs] at hi'; omega
    simpa [hsub] using tallyConjGates_valid n n (i - xs1.length) hj
private theorem tallyAllTrueCircuit_eval (n : Nat) (z : Word) (hz : z.length = n) :
    evalPure (tallyAllTrueCircuit n) z = decide (z = List.replicate n true) := by
  have hi : (List.range n).map (OracleCircuit.lookup z) = z := by simpa [hz] using OracleCircuit.lookup_range z
  have hfold : ∀ m ≤ n,
      let vs := OracleCircuit.evalGates emptyOracle z (tallyConjGates n m) z
      vs.length = n + m + 1 ∧ (∀ j < n, OracleCircuit.lookup vs j = OracleCircuit.lookup z j) ∧
      OracleCircuit.lookup vs (n + m) = (List.range m).all fun k => OracleCircuit.lookup z k := by
    intro m; induction m with
    | zero => exact fun _ => ⟨by simp [tallyConjGates, OracleCircuit.evalGates, hz],
        fun j hj => by simp [tallyConjGates, OracleCircuit.evalGates, OracleCircuit.lookup,
          List.getElem?_append_left, hz ▸ hj],
        by simp [tallyConjGates, OracleCircuit.evalGates, OracleCircuit.lookup, OracleCircuit.Gate.eval, ← hz]⟩
    | succ m ih =>
        intro hm; obtain ⟨hl, hj, hall⟩ := ih (Nat.le_of_succ_le hm)
        dsimp only [tallyConjGates]; rw [OracleCircuit.evalGates_append]
        dsimp only [OracleCircuit.evalGates, OracleCircuit.Gate.eval]
        set vs := OracleCircuit.evalGates emptyOracle z (tallyConjGates n m) z
        refine ⟨by simp [hl]; omega, fun j hj' => by
            simp only [OracleCircuit.lookup, List.getElem?_append_left (by omega : j < vs.length)]; exact hj j hj', by
            simp only [OracleCircuit.lookup] at hall hj ⊢
            rw [show n + (m + 1) = vs.length by omega, List.getElem?_append_right le_rfl, Nat.sub_self,
              List.getElem?_cons_zero, Option.getD_some, List.range_succ, List.all_append, List.all_cons,
              List.all_nil, Bool.and_true, hall, hj m (by omega)]⟩
  obtain ⟨_, _, hout⟩ := hfold n le_rfl
  simp only [evalPure, OracleCircuit.evaluate, tallyAllTrueCircuit, OracleCircuit.evalGates_append,
    OracleCircuit.evalGates_inputs, hi]
  rw [show 2 * n = n + n by omega, hout, Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_eq]
  refine ⟨fun h => List.ext_getElem (by simp [hz]) fun i h1 _ => ?_, fun h k hk => ?_⟩
  · have := h i (List.mem_range.mpr (by simpa [hz] using h1))
    simp only [OracleCircuit.lookup, List.getElem?_eq_getElem h1, Option.getD_some] at this
    simpa [List.getElem_replicate] using this
  · have hkn := List.mem_range.mp hk; rw [h]; simp [OracleCircuit.lookup, hkn]
private theorem tallyConjGates_encode_len (n : Nat) :
    ∀ m ≤ n, (OracleCircuit.encodeGates (tallyConjGates n m)).length ≤ (m + 1) * (3 * n + 5)
  | 0, _ => by simp [tallyConjGates, OracleCircuit.encodeGates, OracleCircuit.encodeGate]
  | m + 1, hm => by
      have ih := tallyConjGates_encode_len n m (Nat.le_of_succ_le hm)
      simp only [tallyConjGates, OracleCircuit.encodeGates, List.flatMap_append, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, List.length_append, OracleCircuit.encodeGate, List.length_cons,
        List.length_nil, OracleCircuit.unary_length] at ih ⊢; nlinarith
private theorem tallyAllTrueCircuit_encode_len (n : Nat) :
    (OracleCircuit.encode (tallyAllTrueCircuit n)).length ≤ 14 * (n + 1) ^ 2 := by
  have hin : ∀ m ≤ n, (OracleCircuit.encodeGates ((List.range m).map OracleCircuit.Gate.input)).length ≤
      m * (n + 4) := by
    intro m; induction m with
    | zero => intro _; simp [OracleCircuit.encodeGates]
    | succ m ih =>
        intro hm; rw [List.range_succ, List.map_append, List.map_cons, List.map_nil]
        simp only [OracleCircuit.encodeGates, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, OracleCircuit.encodeGate, List.length_append, List.length_cons, List.length_nil,
          OracleCircuit.unary_length] at ih ⊢; have := ih (Nat.le_of_succ_le hm); nlinarith
  have hcn := tallyConjGates_encode_len n n le_rfl
  simp only [OracleCircuit.encode, tallyAllTrueCircuit, OracleCircuit.encodeGates, List.flatMap_append,
    List.length_append, List.length_map, List.length_range, tallyConjGates_len, OracleCircuit.unary_length]
  change (n + 1) + (n + (n + 1) + 1) + (2 * n + 1) + ((OracleCircuit.encodeGates _).length +
    (OracleCircuit.encodeGates (tallyConjGates n n)).length) ≤ 14 * (n + 1) ^ 2
  have := hin n le_rfl; nlinarith

/-- **Every Tally Language Has Polynomial-Size Circuits (`IsTally ⊆ P/poly`):** Constructively
exhibits a size-`14 * (n + 1) ^ 2` pure Boolean circuit for every input length `n`. -/
theorem isTally_in_InPPoly {T : Word → Bool} (hT : IsTally T) : InPPoly T := by
  refine ⟨14, 2, fun n => ?_⟩; by_cases ht : T (List.replicate n true) = true
  · refine ⟨tallyAllTrueCircuit n, tallyAllTrueCircuit_encode_len n, tallyAllTrueCircuit_wf n, rfl, fun z hz => ?_⟩
    rw [tallyAllTrueCircuit_eval n z hz]; by_cases hrep : z = List.replicate n true
    · subst hrep; simp [ht]
    · rw [decide_eq_false hrep]; symm; by_contra htz; simp only [Bool.not_eq_false] at htz
      exact hrep (List.eq_replicate_iff.mpr ⟨hz, hT z htz⟩)
  · refine ⟨⟨n, [.falsum], 0⟩, ?_, ⟨Nat.zero_lt_one, fun i => by rcases i with ⟨_ | _, hi⟩; rfl; simp at hi⟩,
      rfl, fun z hz => ?_⟩
    · simp only [OracleCircuit.encode, OracleCircuit.encodeGates, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, OracleCircuit.encodeGate, List.length_append, OracleCircuit.unary_length,
        List.length_cons, List.length_nil]; nlinarith
    · have hfalse : T z = false := by
        by_contra htz; simp only [Bool.not_eq_false] at htz
        exact ht ((List.eq_replicate_iff.mpr ⟨hz, hT z htz⟩) ▸ htz)
      rw [hfalse]; rfl

/-- **Tally `NL`-Hardness Biconditional:** There exists a tally language `NL`-hard under
deterministic logspace many-one reductions (`≤^L_m`) if and only if `NL = L`. -/
theorem nl_tally_hard_iff_nl_eq_l :
    (∃ T : Word → Bool, IsTally T ∧ ∀ L : Word → Bool, InNL L → LogSpaceManyOneRed L T) ↔
      (∀ L : Word → Bool, InNL L → InL L) := by
  refine ⟨fun ⟨T, hT, hHard⟩ L hL => cai_sivakumar_nl_sparse_collapse_to_l (isTally_implies_isSparse hT) hHard hL,
    fun hEq => ?_⟩
  let T : Word → Bool := fun w => decide (w = [true])
  refine ⟨T, fun w hw => by simp only [T, decide_eq_true_eq] at hw; subst hw; simp, fun L hL => ?_⟩
  rcases hEq L hL with ⟨M, hM, hML⟩
  obtain ⟨K, _, hK⟩ := exists_exp_inlineLSBound M .var
  let rTot := 3 + 7 + M.numRegs; let KE := max K 1; let prog : LSStmt := stmtSeqList [.setLen 0,
    stmtInlineLS M 3 0 (fun _ i o => .ifInput i (.setConst o 1) (.setConst o 0)) none 1]
  have hInV : (stmtInlineLS M 3 0 (fun _ i o => .ifInput i (.setConst o 1) (.setConst o 0)) none 1).valid rTot 0 =
      true := stmtInlineLS_valid hM (by omega) (by omega) (fun _ h => by cases h)
    (fun _ _ => by simp [LSStmt.valid]; omega) le_rfl
  have hprogV : prog.valid rTot 0 = true := stmtSeqList_valid _ fun s hs => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl; simp [LSStmt.valid]; omega; exact hInV
  refine ⟨fun x => [L x], .const 1, prog.toLogSpaceWitnessable (r := rTot) (spaceExp := KE) (outReg := 1)
    (tmpReg := 2) (by omega) (by omega) (by omega) (by omega) (by decide) hprogV (fun x => [L x])
    (PolyLen.const 1).eval (fun _ => rfl) (fun n => lsRegBound_pos KE n) fun x i hi => ?_,
    fun x => by dsimp only [T]; cases L x <;> rfl⟩
  obtain rfl : i = 0 := Nat.lt_one_iff.mp hi
  let B := lsRegBound KE x.length; have hB0 : 0 < B := lsRegBound_pos KE x.length
  have hB2 : 2 ≤ B := le_trans (Nat.le_add_left 2 x.length) (lsRegBound_ge_add_two (by omega : 1 ≤ KE) x.length)
  have hx_lt : x.length < B := lt_of_lt_of_le (by dsimp [lsRegBound]; rw [Nat.pow_one]; omega)
    (lsRegBound_mono (by omega : 1 ≤ KE) x.length)
  let rg1 := updateReg rTot B (reg0Init 0) 0 x.length
  have hrg1 : rg1 0 = x.length := by dsimp only [rg1]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hx_lt]
  obtain ⟨rg2, hIn, hOut, _⟩ := stmtInlineLS_spec hM (base := 3) (rVLen := 0) (rOut := 1) (r := rTot) (B := B)
    (x := x) (v := x) (rg := rg1) (vBitStmt := fun _ i o => .ifInput i (.setConst o 1) (.setConst o 0))
    (initReg0? := none) (by omega) (by omega) le_rfl
    (validRegs_updateReg hB0 (validRegs_reg0Init (by omega) (by omega)) _ _)
    (le_trans (hK x.length) (lsRegBound_mono (by omega : K ≤ KE) x.length)) hrg1 (fun _ h => by cases h)
    (fun j st _ _ _ => by
      cases hlk : OracleCircuit.lookup x (st (3 + 7 + j))
      · exact ⟨updateReg rTot B st (3 + 6) 0, .ifInputFalse hlk (.setConst _ 0 st),
          by rw [updateReg_same (by omega), Nat.zero_mod]; rfl, fun _ _ hm => updateReg_ne hm st⟩
      · exact ⟨updateReg rTot B st (3 + 6) 1, .ifInputTrue hlk (.setConst _ 1 st),
          by rw [updateReg_same (by omega), Nat.mod_eq_of_lt (by omega : 1 < B)]; rfl,
          fun _ _ hm => updateReg_ne hm st⟩)
  refine ⟨rg2, .seq (.setLen 0 (reg0Init 0)) hIn, ?_⟩
  rw [hOut, encodeCfg_zero (B := lsRegBound M.spaceExp x.length) (r := M.numRegs),
    lsIsHaltWith_true_eq_of_halts (hML x)]; rfl

/-- **Hartmanis's Conjecture Resolution for `NL`:** Under `L ≠ NL`, no sparse language (and in
particular no tally language) can be `NL`-hard under deterministic logspace many-one reductions. -/
theorem hartmanis_nl_conjecture_resolution (hSep : ¬ ∀ L : Word → Bool, InNL L → InL L) :
    (∀ S : Word → Bool, IsSparse S → ¬ ∀ L : Word → Bool, InNL L → LogSpaceManyOneRed L S) ∧
    (∀ T : Word → Bool, IsTally T → ¬ ∀ L : Word → Bool, InNL L → LogSpaceManyOneRed L T) :=
  ⟨fun _ hS hHard => hSep fun _ hL => cai_sivakumar_nl_sparse_collapse_to_l hS hHard hL,
   fun _ hT hHard => hSep fun _ hL => cai_sivakumar_nl_sparse_collapse_to_l (isTally_implies_isSparse hT) hHard hL⟩

/-- **Cai–Sivakumar / Hartmanis `NL` Synthesis Atlas:** Unifies Theorem B (`NL ≤^L_m Sparse ⇒
NL = L`), the tally–`NL=L` biconditional, the contrapositive Hartmanis `NL` resolution,
`IsTally ⊆ P/poly`, non-uniform sharpness via `diagonalHardLang ∉ P/poly`, and live repository
bridges along `NC¹ ⊆ L ⊆ NL ⊆ NC² ⊆ P` and `CVP ∈ P`. -/
theorem cai_sivakumar_hartmanis_synthesis_atlas :
    -- (1) Cai–Sivakumar Theorem B (`NL ≤^L_m Sparse ⇒ NL = L`)
    (∀ S : Word → Bool, IsSparse S → (∀ L, InNL L → LogSpaceManyOneRed L S) → ∀ L, InL L ↔ InNL L) ∧
    -- (2) Tally `NL`-hardness biconditional & Hartmanis `NL` resolution
    ((∃ T : Word → Bool, IsTally T ∧ ∀ L, InNL L → LogSpaceManyOneRed L T) ↔ (∀ L, InNL L → InL L)) ∧
    ((¬ ∀ L, InNL L → InL L) → ∀ S, IsSparse S → ¬ ∀ L, InNL L → LogSpaceManyOneRed L S) ∧
    -- (3) Tally non-uniform inclusion and diagonal sharpness (`IsTally ⊆ P/poly`, `diagonalHardLang ∉ P/poly`)
    ((∀ T, IsTally T → InPPoly T) ∧ (∀ L, SATCertificate.InP L → InPPoly L) ∧ ¬InPPoly diagonalHardLang) ∧
    -- (4) Live complexity bridges (`L ⊆ NL ⊆ NC² ⊆ P`, `CVP ∈ P`, `BFVP` `NC¹`-complete, `P/poly` → `CVP`)
    ((∀ L, InL L → InNL L) ∧ (∀ L, InNL L → InNC2 L) ∧ (∀ L, InNC2 L → InBM_P L) ∧
      InBM_P cvpWord ∧ (InNC1 bfvpWord ∧ ∀ L, InNC1 L ↔ ProjReduces L bfvpWord) ∧
      (∀ L, InBM_P L → ProjReduces L cvpWord) ∧ (∀ L, InPPoly L → ProjReduces L cvpWord)) :=
  ⟨fun _ hS hHard => cai_sivakumar_nl_iff_l hS hHard,
   nl_tally_hard_iff_nl_eq_l,
   fun hSep => (hartmanis_nl_conjecture_resolution hSep).1,
   ⟨fun _ hT => isTally_in_InPPoly hT, fun _ hP => inP_implies_inPPoly hP, diagonalHardLang_not_inPPoly⟩,
   ⟨inL_subset_inNL_via_vl, inNL_subset_inNC2, inNC2_subset_inBM_P, cvp_in_BM_P,
     ⟨bfvp_is_nc1_complete.2.1, bfvp_is_nc1_complete.2.2.2.2.1⟩,
     fun _ h => inBM_P_reduces_to_cvp h, fun _ h => inPPoly_reduces_to_cvp h⟩⟩

end PNP.CaiSivakumarSparse
