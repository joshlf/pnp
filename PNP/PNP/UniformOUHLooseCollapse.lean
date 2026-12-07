import PNP.UniformOUHLooseOptPSound

/-!
# Loose-Access `prOUH` Collapse, `OUM ⊆ OM`, and Master `TR26-352` Theorems (`§5`)

This module extends `PNP.UniformOUHLooseOptP` with uniform clocked `StackBlock` compilers and all
Section 5 and master theorems of Edward A. Hirsch (*A note on input-oblivious unambiguous
hierarchies*, `ECCC TR26-352`, Nov 22, 2026):

1. **Uniform Tower Compilers (`compileOracleProg`, `compileBTower`, `compileDTower`):**
   Deterministically simulates bounded `prOUP` towers `B_tower` and certified `OptP` verifiers /
   deciders on clocked `BinaryMachine.Program`s.
2. **`thm_5_1_prouh_subset_ogtd_np` (`TR26-352` Theorem 5.1):** `P^{prOUH} ⊆ OGTD[NP]` proved via
   certified-run / resolution-tree `OptP` advice (`InBM_P_OptP`) combined with `cor_3_2_ogtd_np_eq_p_optp`.
3. **`cor_5_3_ouh_bullet_subset_oum_and_p_onp` & `inBM_OUM_subset_inBM_OM` (`TR26-352` Corollary 5.3):**
   `OUH_• ⊆ OUM`, `OUH_• ⊆ P^{ONP}`, and `OUM ⊆ OM`.
4. **`hirsch_tr26_352_main_theorems`:** Combined theorem packaging all main structural results of
   `ECCC TR26-352` (§3, §4, §5, §6) on clocked `BinaryMachine`s.
-/

namespace PNP.UniformOUHLooseCollapse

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

/-! ## Section 1: Uniform `StackBlock` Oracle Tower Compilers -/

section LooseTowerCompilers

/-- Evaluates a `ClockedOracleMachine` `M` whose oracle `O tbl q` is decided by deterministic
clocked program `pO` on `pairPacket q tbl`, reading `pkt` from reg `12` and `tbl` from reg `24`. -/
def sbComposeOracleProg (M : ClockedOracleMachine) (pO : BinaryMachine.Program)
    (cO kO : Nat) : StackBlock 36 2 :=
  sbEvalOracle M 11 (sbCallPairBM pO cO kO 24 ⟨14, by omega⟩ ⟨24, by omega⟩
    ⟨25, by omega⟩ ⟨26, by omega⟩)

/-- `SB` specification for `sbComposeOracleProg`: decides `M.eval (O tbl) pkt = some true`
while preserving all registers of `st` and halting in polynomial steps in `|pkt| + |tbl| + 2`. -/
theorem sb_composeOracleProg (M : ClockedOracleMachine) (pO : BinaryMachine.Program)
    (cO kO : Nat) :
    ∃ C D : Nat, ∀ (st : SBState 36),
      (∀ r : Fin 36, r.val < 12 → st r = []) →
      (∀ r : Fin 36, 13 ≤ r.val → r.val < 24 → st r = []) →
      st ⟨25, by omega⟩ = [] → st ⟨26, by omega⟩ = [] →
      let tbl := st ⟨24, by omega⟩
      let O : Word → Bool := fun q =>
        decide (BinaryMachine.evaluate pO (pairPacket q tbl)
          (bmClock cO kO (pairPacket q tbl)) = some true)
      SB (sbComposeOracleProg M pO cO kO) st
        (if decide (M.eval O (st ⟨12, by omega⟩) = some true) then 0 else 1)
        st (C * ((st ⟨12, by omega⟩).length + tbl.length + 2) ^ D) := by
  obtain ⟨CO, DO, hO⟩ := sb_callPairBM pO cO kO 24
    (rA := ⟨14, by omega⟩) (rB := ⟨24, by omega⟩) (rArg := ⟨25, by omega⟩) (rScr := ⟨26, by omega⟩)
    (by decide) (by decide)
  obtain ⟨CE, DE, hEv⟩ := sb_evalOracle_bounded M 11
    (sbCallPairBM pO cO kO 24 ⟨14, by omega⟩ ⟨24, by omega⟩ ⟨25, by omega⟩ ⟨26, by omega⟩) CO DO
  refine ⟨CE, DE, fun st h0 hm h25 h26 => ?_⟩
  intro tbl O
  apply hEv O st tbl.length h0 hm
  intro sa ha0 ham hat _ _ _ _
  have e := hO sa ha0 (by rw [hat ⟨25, by omega⟩ (by simp), h25])
    (by rw [hat ⟨26, by omega⟩ (by simp), h26])
  have hsa24 : sa ⟨24, by omega⟩ = tbl := hat ⟨24, by omega⟩ (by simp)
  rw [hsa24] at e
  have e' : SB (sbCallPairBM pO cO kO 24 ⟨14, by omega⟩ ⟨24, by omega⟩ ⟨25, by omega⟩ ⟨26, by omega⟩) sa
      (if O (sa ⟨14, by omega⟩) = true then 0 else 1) sa
      (CO * ((sa ⟨14, by omega⟩).length + tbl.length + 2) ^ DO) := by
    have heqO : (decide (BinaryMachine.evaluate pO (pairPacket (sa ⟨14, by omega⟩) tbl)
        (bmClock cO kO (pairPacket (sa ⟨14, by omega⟩) tbl)) = some true)) =
        O (sa ⟨14, by omega⟩) := rfl
    change SB (sbCallPairBM pO cO kO 24 ⟨14, by omega⟩ ⟨24, by omega⟩ ⟨25, by omega⟩ ⟨26, by omega⟩) sa
      (if decide (BinaryMachine.evaluate pO (pairPacket (sa ⟨14, by omega⟩) tbl)
        (bmClock cO kO (pairPacket (sa ⟨14, by omega⟩) tbl)) = some true) = true then 0 else 1) sa
      (CO * ((sa ⟨14, by omega⟩).length + tbl.length + 2) ^ DO) at e
    rwa [heqO] at e
  refine sb_weaken e' ?_
  have hsum : (sa ⟨14, by omega⟩).length + tbl.length + 2 ≤
      (sa ⟨14, by omega⟩).length + (sa ⟨12, by omega⟩).length + tbl.length + 2 := by omega
  exact Nat.mul_le_mul_left CO (Nat.pow_le_pow_left hsum DO)

/-- Compiles `sbComposeOracleProg` into a standalone clocked `BinaryMachine.Program` taking
`pairPacket pkt tbl`. -/
theorem compileOracleProg (M : ClockedOracleMachine) (pO : BinaryMachine.Program)
    (cO kO : Nat) :
    ∃ (pM : BinaryMachine.Program) (cM kM : Nat), ∀ (pkt tbl : Word),
      let O : Word → Bool := fun q =>
        decide (BinaryMachine.evaluate pO (pairPacket q tbl)
          (bmClock cO kO (pairPacket q tbl)) = some true)
      BinaryMachine.evaluate pM (pairPacket pkt tbl) (bmClock cM kM (pairPacket pkt tbl)) =
        some (decide (M.eval O pkt = some true)) := by
  obtain ⟨CE, DE, hComp⟩ := sb_composeOracleProg M pO cO kO
  let rIn12 : Fin 36 := ⟨12, by omega⟩
  let rIn13 : Fin 36 := ⟨13, by omega⟩
  let rTbl24 : Fin 36 := ⟨24, by omega⟩
  let rScr27 : Fin 36 := ⟨27, by omega⟩
  let fn : Word → Word → Bool := fun pkt tbl =>
    decide (M.eval (fun q => decide (BinaryMachine.evaluate pO (pairPacket q tbl)
      (bmClock cO kO (pairPacket q tbl)) = some true)) pkt = some true)
  let B : StackBlock 36 2 :=
    sbSeq1 (sbMoveWord 36 rIn13 rTbl24 rScr27)
      (sbSeq2 (sbComposeOracleProg M pO cO kO) (sbRet 1) (sbRet 0))
  refine sbCompilePairDecider 21 B fn (CE + 12) (max DE 1) (fun pkt tbl => ?_)
  let st0 : SBState 36 := fun r => if r.val = 12 then pkt else if r.val = 13 then tbl else []
  have h13 : st0 rIn13 = tbl := rfl
  have e_mv := sb_moveWord (k := 36) (src := rIn13) (dst := rTbl24) (scr := rScr27)
    (by decide) (by decide) (by decide) st0 rfl rfl
  rw [h13] at e_mv
  let s1 := sbUpd (sbUpd st0 rIn13 []) rTbl24 tbl
  have h0 : ∀ r : Fin 36, r.val < 12 → s1 r = [] := fun r hr => by
    dsimp [s1]; rw [sbUpd_val_ne _ _ (by simp [rTbl24]; omega),
      sbUpd_val_ne _ _ (by simp [rIn13]; omega)]
    dsimp [st0]; simp [show r.val ≠ 12 by omega, show r.val ≠ 13 by omega]
  have hm : ∀ r : Fin 36, 13 ≤ r.val → r.val < 24 → s1 r = [] := fun r h1 h2 => by
    dsimp [s1]; rw [sbUpd_val_ne _ _ (by simp [rTbl24]; omega)]
    by_cases h13' : r = rIn13
    · rw [h13', sbUpd_self]
    · rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h13')]
      dsimp [st0]; simp [show r.val ≠ 12 by omega, show r.val ≠ 13 from fun h => h13' (Fin.ext h)]
  have h25 : s1 ⟨25, by omega⟩ = [] := by
    dsimp [s1, st0]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]; rfl
  have h26 : s1 ⟨26, by omega⟩ = [] := by
    dsimp [s1, st0]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]; rfl
  have e_ev := hComp s1 h0 hm h25 h26
  have hs12 : s1 ⟨12, by omega⟩ = pkt := by
    dsimp [s1, st0]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]; rfl
  have hs24 : s1 ⟨24, by omega⟩ = tbl := by
    dsimp [s1]; change sbUpd (sbUpd st0 rIn13 []) rTbl24 tbl rTbl24 = tbl; rw [sbUpd_self]
  rw [hs12, hs24] at e_ev
  dsimp only at e_ev
  change SB (sbComposeOracleProg M pO cO kO) s1 (if fn pkt tbl = true then 0 else 1) s1
    (CE * (pkt.length + tbl.length + 2) ^ DE) at e_ev
  let m := pkt.length + tbl.length + 2
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  have hDE : m ^ DE ≤ m ^ max DE 1 := Nat.pow_le_pow_right hm1 (le_max_left _ _)
  have hm_lin : m ≤ m ^ max DE 1 := by
    simpa using Nat.pow_le_pow_right hm1 (le_max_right DE 1)
  have hone : 1 ≤ m ^ max DE 1 := Nat.one_le_pow _ _ hm1
  have hcost : 6 * tbl.length + 4 + (CE * m ^ DE + 1) ≤ (CE + 12) * m ^ max DE 1 := by
    have ht : 6 * tbl.length + 5 ≤ 12 * m := by dsimp [m]; omega
    have h12 : 12 * m ≤ 12 * m ^ max DE 1 := Nat.mul_le_mul_left 12 hm_lin
    have hce : CE * m ^ DE ≤ CE * m ^ max DE 1 := Nat.mul_le_mul_left CE hDE
    have hadd : (CE + 12) * m ^ max DE 1 = CE * m ^ max DE 1 + 12 * m ^ max DE 1 := by ring
    omega
  cases hfn : fn pkt tbl with
  | false =>
      rw [hfn] at e_ev
      simp only [Bool.false_eq_true, ↓reduceIte] at e_ev
      exact ⟨s1, sb_weaken (sb_seq1 e_mv (sb_seq2_1 e_ev (sb_ret 0 s1))) hcost⟩
  | true =>
      rw [hfn] at e_ev
      simp only [↓reduceIte] at e_ev
      exact ⟨s1, sb_weaken (sb_seq1 e_mv (sb_seq2_0 e_ev (sb_ret 1 s1))) hcost⟩


/-- Compiles `evalBTower` into a single uniform polynomial-time `BinaryMachine.Program` taking
`pairPacket q S_enc`. -/
theorem compileBTower (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat)
    (tower : List OUPTowerLevel) :
    ∃ (pB : BinaryMachine.Program) (cB kB : Nat), ∀ (q S_enc : Word),
      BinaryMachine.evaluate pB (pairPacket q S_enc) (bmClock cB kB (pairPacket q S_enc)) =
        some (evalBTower p₀ ct₀ kt₀ tower S_enc q) := by
  induction tower with
  | nil =>
      obtain ⟨C0, D0, hBM0⟩ := sb_runClockedBM_poly p₀ ct₀ kt₀ 8 ⟨12, by omega⟩ (by decide)
      let B0 : StackBlock 20 2 :=
        sbSeq3 (sbRunClockedBM p₀ ct₀ kt₀ 8 ⟨12, by omega⟩) (sbRet 1) (sbRet 0) (sbRet 0)
      refine sbCompilePairDecider 5 B0 (fun q S_enc => evalBTower p₀ ct₀ kt₀ [] S_enc q)
        (C0 + 2) (max D0 1) (fun q S_enc => ?_)
      let st0 : SBState 20 := fun i => if i.val = 12 then q else if i.val = 13 then S_enc else []
      have hclean : ∀ r : Fin 20, r.val < 12 → st0 r = [] := fun r hr => by
        dsimp [st0]; simp [show r.val ≠ 12 by omega, show r.val ≠ 13 by omega]
      have e0 := hBM0 st0 hclean
      have h12 : st0 ⟨12, by omega⟩ = q := rfl
      rw [h12] at e0
      let m := q.length + S_enc.length + 2
      have hm1 : 1 ≤ m := by dsimp [m]; omega
      have hq_le : q.length + 2 ≤ m := by dsimp [m]; omega
      have hD0 : (q.length + 2) ^ D0 ≤ m ^ max D0 1 :=
        le_trans (Nat.pow_le_pow_left hq_le D0) (Nat.pow_le_pow_right hm1 (le_max_left _ _))
      have h1m : 1 ≤ m ^ max D0 1 := Nat.one_le_pow _ _ hm1
      have hcost : C0 * (q.length + 2) ^ D0 + 1 ≤ (C0 + 2) * m ^ max D0 1 := by
        have hC0 : C0 * (q.length + 2) ^ D0 ≤ C0 * m ^ max D0 1 := Nat.mul_le_mul_left C0 hD0
        have hadd : (C0 + 2) * m ^ max D0 1 = C0 * m ^ max D0 1 + 2 * m ^ max D0 1 := by ring
        omega
      cases hev : BinaryMachine.evaluate p₀ q (bmClock ct₀ kt₀ q) with
      | none =>
          rw [hev] at e0
          simp only [evalBTower, hev]
          exact ⟨st0, sb_weaken (sb_seq3_2 e0 (sb_ret 0 st0)) hcost⟩
      | some b =>
          rw [hev] at e0
          cases b with
          | false =>
              simp only [evalBTower, hev]
              exact ⟨st0, sb_weaken (sb_seq3_1 e0 (sb_ret 0 st0)) hcost⟩
          | true =>
              simp only [evalBTower, hev]
              exact ⟨st0, sb_weaken (sb_seq3_0 e0 (sb_ret 1 st0)) hcost⟩
  | cons lvl rest ih =>
      obtain ⟨p_rest, c_rest, k_rest, h_rest⟩ := ih
      obtain ⟨p_V, c_V, k_V, h_V⟩ := compileOracleProg lvl.V p_rest c_rest k_rest
      let rQ : Fin 30 := ⟨12, by omega⟩
      let rSenc : Fin 30 := ⟨13, by omega⟩
      let rCur : Fin 30 := ⟨14, by omega⟩
      let rSrest : Fin 30 := ⟨15, by omega⟩
      let rW : Fin 30 := ⟨16, by omega⟩
      let rTl : Fin 30 := ⟨17, by omega⟩
      let rQW : Fin 30 := ⟨18, by omega⟩
      let rFound : Fin 30 := ⟨19, by omega⟩
      let rO1 : Fin 30 := ⟨20, by omega⟩
      let rO2 : Fin 30 := ⟨21, by omega⟩
      let rBa : Fin 30 := ⟨22, by omega⟩
      let rPw : Fin 30 := ⟨23, by omega⟩
      let rS1 : Fin 30 := ⟨24, by omega⟩
      let rS2 : Fin 30 := ⟨25, by omega⟩
      let rArg : Fin 30 := ⟨26, by omega⟩
      let rScr : Fin 30 := ⟨27, by omega⟩
      let contNext : StackBlock 30 2 :=
        sbSeq1 (sbClear 30 rW) (sbSeq1 (sbMoveWord 30 rTl rCur rScr) (sbRet 1))
      let stepBody : StackBlock 30 2 :=
        sbSeq2 (sbUnpackPairTotal 30 rCur rW rTl rScr)
          (sbSeq2 (sbCheckPolyLen true 30 lvl.cw lvl.kw rQ rW rO1 rO2 rBa rPw rS1 rS2)
            (sbSeq1 (sbPackPair 30 rQ rW rQW rScr)
              (sbSeq2 (sbCallPairBM p_V c_V k_V 18 rQW rSrest rArg rScr)
                (sbSeq1 (sbClear 30 rQW)
                  (sbSeq1 (sbClear 30 rW)
                    (sbSeq1 (sbClear 30 rTl) (sbSeq1 (.push rFound true) (sbRet 0)))))
                (sbSeq1 (sbClear 30 rQW) contNext)))
            contNext)
          (sbRet 0)
      let B : StackBlock 30 2 :=
        sbSeq2 (sbUnpackPairTotal 30 rSenc rCur rSrest rScr)
          (sbSeq1 (.loop stepBody)
            (sbIfPop rFound (sbRet 0) (sbRet 0) (sbRet 1)))
          (sbRet 0)
      obtain ⟨CL, DL, hLen⟩ := sb_checkPolyLen true 30 lvl.cw lvl.kw
        (rX := rQ) (rW := rW) (rOut1 := rO1) (rOut2 := rO2)
        (rBase := rBa) (rPow := rPw) (rScr1 := rS1) (rScr2 := rS2) (by decide)
      obtain ⟨CV, DV, hCV⟩ := sb_callPairBM p_V c_V k_V 18
        (rA := rQW) (rB := rSrest) (rArg := rArg) (rScr := rScr) (by decide) (by decide)
      let D_step := max DL (max DV 1)
      let C_step := CL + CV * 3 ^ DV + 100
      let D_tot := D_step + 1
      let C_tot := C_step + 40
      refine sbCompilePairDecider 15 B (fun q S_enc => evalBTower p₀ ct₀ kt₀ (lvl :: rest) S_enc q)
        C_tot D_tot (fun q S_enc => ?_)
      let st0 : SBState 30 := fun r => if r.val = 12 then q else if r.val = 13 then S_enc else []
      let M := q.length + S_enc.length + 2
      have hM1 : 1 ≤ M := by dsimp [M]; omega
      have hM_lin : M ≤ M ^ D_tot := by
        simpa using Nat.pow_le_pow_right hM1 (show 1 ≤ D_tot by dsimp [D_tot]; omega)
      have hM_one : 1 ≤ M ^ D_tot := Nat.one_le_pow _ _ hM1
      obtain ⟨s1, e1, h1s, _⟩ := sb_unpackPairTotal (k := 30) (pkt := rSenc) (rU := rCur)
        (rV := rSrest) (rScr := rScr) (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) st0 rfl rfl rfl
      have hs013 : st0 rSenc = S_enc := rfl
      rw [hs013] at e1 h1s
      cases huS : unpackPairProof S_enc with
      | none =>
          rw [huS] at e1
          simp only [evalBTower, huS]
          have hcost : 20 * S_enc.length + 30 + 1 ≤ C_tot * M ^ D_tot := by
            have h1 : 20 * S_enc.length + 31 ≤ 40 * M := by dsimp [M]; omega
            have h2 : 40 * M ≤ 40 * M ^ D_tot := Nat.mul_le_mul_left 40 hM_lin
            have h3 : 40 * M ^ D_tot ≤ C_tot * M ^ D_tot :=
              Nat.mul_le_mul_right _ (by dsimp [C_tot]; omega)
            omega
          exact ⟨s1, sb_weaken (sb_seq2_1 e1 (sb_ret 0 s1)) hcost⟩
      | some sr =>
          rcases sr with ⟨S_top, S_rest⟩
          have hsr_len := unpackPairProof_len_le' huS
          rw [huS] at e1
          have hs1_eq := h1s S_top S_rest huS
          subst hs1_eq
          let pred : Word → Bool := fun w =>
            decide (w.length ≤ lvl.cw * (q.length + 1) ^ lvl.kw) &&
            decide (lvl.V.eval (evalBTower p₀ ct₀ kt₀ rest S_rest) (pairPacket q w) = some true)
          have hpred_eq : ∀ w,
              (decide (w.length ≤ lvl.cw * (q.length + 1) ^ lvl.kw) &&
                decide (BinaryMachine.evaluate p_V (pairPacket (pairPacket q w) S_rest)
                  (bmClock c_V k_V (pairPacket (pairPacket q w) S_rest)) = some true)) = pred w := by
            intro w
            rw [h_V (pairPacket q w) S_rest]
            dsimp only [pred]
            have ho : (fun q' => decide (BinaryMachine.evaluate p_rest (pairPacket q' S_rest)
                (bmClock c_rest k_rest (pairPacket q' S_rest)) = some true)) =
                evalBTower p₀ ct₀ kt₀ rest S_rest := by
              funext q'
              rw [h_rest q' S_rest]
              cases evalBTower p₀ ct₀ kt₀ rest S_rest q' <;> rfl
            rw [ho]
            cases lvl.V.eval (evalBTower p₀ ct₀ kt₀ rest S_rest) (pairPacket q w) with
            | none => rfl
            | some b => cases b <;> rfl
          have hloop : ∀ (nLen : Nat) (cur : Word) (sa : SBState 30),
              cur.length ≤ nLen → cur.length + S_rest.length ≤ S_enc.length →
              sa rQ = q → sa rCur = cur → sa rSrest = S_rest →
              (∀ r : Fin 30, r ≠ rQ → r ≠ rCur → r ≠ rSrest → sa r = []) →
              ∃ sf, SB (.loop stepBody) sa 0 sf ((nLen + 1) * (C_step * M ^ D_step) + 2) ∧
                sf rFound = (if evalBTower.checkEncList cur pred then [true] else []) := by
            intro nLen
            induction nLen with
            | zero =>
                intro cur sa hlen _ _ hC _ hzero
                have hnil : cur = [] := List.eq_nil_of_length_eq_zero (by omega)
                subst hnil
                obtain ⟨s2, e2, _, h2n⟩ := sb_unpackPairTotal (k := 30) (pkt := rCur)
                  (rU := rW) (rV := rTl) (rScr := rScr) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) sa (hzero _ (by decide) (by decide) (by decide))
                  (hzero _ (by decide) (by decide) (by decide))
                  (hzero _ (by decide) (by decide) (by decide))
                rw [hC] at e2 h2n
                change SB (sbUnpackPairTotal 30 rCur rW rTl rScr) sa 1 s2 (20 * 0 + 30) at e2
                have hs2F : s2 rFound = [] := by
                  have hF := h2n (by simp [unpackPairProof, SATCertificate.parseUnary])
                  rw [hF]; exact hzero _ (by decide) (by decide) (by decide)
                rw [evalBTower_check_nil]
                refine ⟨s2, sb_weaken (sb_loop_exit (sb_seq2_1 e2 (sb_ret 0 s2))) ?_, ?_⟩
                · have h1 : 1 ≤ M ^ D_step := Nat.one_le_pow _ _ hM1
                  have h30 : 30 ≤ C_step * M ^ D_step := by
                    have hc : 30 ≤ C_step := by dsimp [C_step]; omega
                    exact le_trans (by omega) (Nat.mul_le_mul_right _ hc |>.trans
                      (Nat.mul_le_mul_left _ h1))
                  omega
                · simp [hs2F]
            | succ nLen ih =>
                intro cur sa hlen htot hQ hC hSR hzero
                obtain ⟨s2, e2, h2s, h2n⟩ := sb_unpackPairTotal (k := 30) (pkt := rCur)
                  (rU := rW) (rV := rTl) (rScr := rScr) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide) sa (hzero _ (by decide) (by decide) (by decide))
                  (hzero _ (by decide) (by decide) (by decide))
                  (hzero _ (by decide) (by decide) (by decide))
                rw [hC] at e2 h2s h2n
                have hs1D : 1 ≤ M ^ D_step := Nat.one_le_pow _ _ hM1
                have hmD : M ≤ M ^ D_step := by
                  simpa using Nat.pow_le_pow_right hM1 (show 1 ≤ D_step by dsimp [D_step]; omega)
                cases huC : unpackPairProof cur with
                | none =>
                    rw [huC] at e2
                    have hs2F : s2 rFound = [] := by
                      rw [h2n huC]; exact hzero _ (by decide) (by decide) (by decide)
                    rw [evalBTower_check_of_none pred huC]
                    refine ⟨s2, sb_weaken (sb_loop_exit (sb_seq2_1 e2 (sb_ret 0 s2))) ?_, ?_⟩
                    · have h1 : 20 * cur.length + 31 ≤ 40 * M := by dsimp [M]; omega
                      have h2 : 40 * M ≤ C_step * M ^ D_step := by
                        have h3 : 40 * M ≤ 40 * M ^ D_step := Nat.mul_le_mul_left 40 hmD
                        have h4 : 40 * M ^ D_step ≤ C_step * M ^ D_step :=
                          Nat.mul_le_mul_right _ (by dsimp [C_step]; omega)
                        omega
                      have h5 : C_step * M ^ D_step ≤ (nLen + 1 + 1) * (C_step * M ^ D_step) :=
                        Nat.le_mul_of_pos_left _ (by omega)
                      omega
                    · simp [hs2F]
                | some pr =>
                    rcases pr with ⟨w, tl⟩
                    have hwtl_eq := unpackPairProof_eq_pair' huC
                    have hwtl_len : w.length + tl.length ≤ cur.length := unpackPairProof_len_le' huC
                    have htl_lt : tl.length < cur.length := by
                      rw [hwtl_eq, pairPacket_length]; omega
                    rw [huC] at e2
                    have hs2_eq := h2s w tl huC
                    subst hs2_eq
                    let s2' := sbUpd (sbUpd (sbUpd sa rCur []) rW w) rTl tl
                    have hs2Q : s2' rQ = q := by
                      dsimp [s2']; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                        sbUpd_val_ne _ _ (by decide), hQ]
                    have hs2W : s2' rW = w := by
                      dsimp [s2']; rw [sbUpd_val_ne _ _ (by decide), sbUpd_self]
                    have hs2Tl : s2' rTl = tl := by dsimp [s2']; rw [sbUpd_self]
                    have hs2SR : s2' rSrest = S_rest := by
                      dsimp [s2']; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                        sbUpd_val_ne _ _ (by decide), hSR]
                    have hs2Z : ∀ r : Fin 30, r ≠ rQ → r ≠ rW → r ≠ rTl → r ≠ rSrest → s2' r = [] :=
                      fun r h1 h2 h3 h4 => by
                        dsimp [s2']; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h3),
                          sbUpd_val_ne _ _ (Fin.val_ne_of_ne h2)]
                        by_cases hc : r = rCur
                        · rw [hc, sbUpd_self]
                        · rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hc)]; exact hzero r h1 hc h4
                    have e_len := hLen s2' (hs2Z _ (by decide) (by decide) (by decide) (by decide))
                      (hs2Z _ (by decide) (by decide) (by decide) (by decide))
                      (hs2Z _ (by decide) (by decide) (by decide) (by decide))
                      (hs2Z _ (by decide) (by decide) (by decide) (by decide))
                      (hs2Z _ (by decide) (by decide) (by decide) (by decide))
                      (hs2Z _ (by decide) (by decide) (by decide) (by decide))
                    rw [hs2Q, hs2W] at e_len
                    have h_mkCont : ∀ (sa' : SBState 30),
                        sa' rQ = q → sa' rSrest = S_rest → sa' rW = w → sa' rTl = tl →
                        (∀ r : Fin 30, r ≠ rQ → r ≠ rW → r ≠ rTl → r ≠ rSrest → sa' r = []) →
                        let sb_next := sbUpd (sbUpd (sbUpd sa' rW []) rTl []) rCur tl
                        SB contNext sa' 1 sb_next (2 * w.length + 6 * tl.length + 7) ∧
                        sb_next rQ = q ∧ sb_next rCur = tl ∧ sb_next rSrest = S_rest ∧
                        (∀ r : Fin 30, r ≠ rQ → r ≠ rCur → r ≠ rSrest → sb_next r = []) := by
                      intro sa' hq' hsr' hw' htl' hz'
                      have e_cw := sb_clear rW sa'
                      let sc1 := sbUpd sa' rW []
                      have hsc1_tl : sc1 rTl = tl := by dsimp [sc1]; rw [sbUpd_val_ne _ _ (by decide), htl']
                      have hsc1_cur : sc1 rCur = [] := by
                        dsimp [sc1]; rw [sbUpd_val_ne _ _ (by decide)]
                        exact hz' _ (by decide) (by decide) (by decide) (by decide)
                      have hsc1_scr : sc1 rScr = [] := by
                        dsimp [sc1]; rw [sbUpd_val_ne _ _ (by decide)]
                        exact hz' _ (by decide) (by decide) (by decide) (by decide)
                      have e_mv := sb_moveWord (k := 30) (src := rTl) (dst := rCur) (scr := rScr)
                        (by decide) (by decide) (by decide) sc1 hsc1_cur hsc1_scr
                      rw [hsc1_tl] at e_mv
                      have hfin_eq : sbUpd (sbUpd sc1 rTl []) rCur tl =
                          sbUpd (sbUpd (sbUpd sa' rW []) rTl []) rCur tl := rfl
                      rw [hfin_eq] at e_mv
                      refine ⟨sb_weaken (sb_seq1 e_cw (sb_seq1 e_mv (sb_ret 1 _))) (by rw [hw']; omega),
                        ?_, ?_, ?_, ?_⟩
                      · rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                          sbUpd_val_ne _ _ (by decide), hq']
                      · rw [sbUpd_self]
                      · rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
                          sbUpd_val_ne _ _ (by decide), hsr']
                      · intro r r1 r2 r3
                        rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne r2)]
                        by_cases rt : r = rTl
                        · rw [rt, sbUpd_self]
                        · rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne rt)]
                          by_cases rw_ : r = rW
                          · rw [rw_, sbUpd_self]
                          · rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne rw_)]; exact hz' r r1 rw_ rt r3
                    have h_tail_bd : 20 * cur.length + 30 + CL * (q.length + w.length + 2) ^ DL +
                        (14 * q.length + 7 * w.length + 20 +
                        (CV * ((pairPacket q w).length + S_rest.length + 2) ^ DV +
                        (2 * (pairPacket q w).length + 2) + (2 * w.length + 6 * tl.length + 10))) ≤
                        C_step * M ^ D_step := by
                      have hqwM : q.length + w.length + 2 ≤ M := by dsimp [M]; omega
                      have hCL : CL * (q.length + w.length + 2) ^ DL ≤ CL * M ^ D_step :=
                        Nat.mul_le_mul_left CL (le_trans (Nat.pow_le_pow_left hqwM DL)
                          (Nat.pow_le_pow_right hM1 (le_max_left _ _)))
                      have hpktM : (pairPacket q w).length + S_rest.length + 2 ≤ 3 * M := by
                        rw [pairPacket_length]; dsimp [M]; omega
                      have hCV2 : CV * ((pairPacket q w).length + S_rest.length + 2) ^ DV ≤
                          CV * 3 ^ DV * M ^ D_step := by
                        have h1 := Nat.mul_le_mul_left CV (Nat.pow_le_pow_left hpktM DV)
                        rw [Nat.mul_pow] at h1
                        have h2 : M ^ DV ≤ M ^ D_step :=
                          Nat.pow_le_pow_right hM1 (le_trans (le_max_left _ _) (le_max_right _ _))
                        calc CV * ((pairPacket q w).length + S_rest.length + 2) ^ DV
                            ≤ CV * (3 ^ DV * M ^ DV) := h1
                          _ ≤ CV * (3 ^ DV * M ^ D_step) :=
                              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h2)
                          _ = CV * 3 ^ DV * M ^ D_step := (Nat.mul_assoc _ _ _).symm
                      have hlin : 20 * cur.length + 30 + (14 * q.length + 7 * w.length + 20 +
                          (2 * (pairPacket q w).length + 2 + (2 * w.length + 6 * tl.length + 10))) ≤
                          100 * M := by
                        rw [pairPacket_length]; dsimp [M]; omega
                      have h100 : 100 * M ≤ 100 * M ^ D_step := Nat.mul_le_mul_left 100 hmD
                      have hsum : CL * M ^ D_step + CV * 3 ^ DV * M ^ D_step + 100 * M ^ D_step =
                          C_step * M ^ D_step := by dsimp [C_step]; ring
                      omega
                    rw [evalBTower_check_of_some pred huC]
                    by_cases hWok : w.length ≤ lvl.cw * (q.length + 1) ^ lvl.kw
                    · rw [decide_eq_true hWok] at e_len
                      have e_pk := sb_packPair (k := 30) (u := rQ) (r_v := rW) (out := rQW) (scr := rScr)
                        (by decide) (by decide) (by decide) (by decide) (by decide)
                        s2' (hs2Z _ (by decide) (by decide) (by decide) (by decide))
                      rw [hs2Q, hs2W, hs2Z _ (by decide) (by decide) (by decide) (by decide),
                        List.append_nil] at e_pk
                      let s3 := sbUpd s2' rQW (pairPacket q w)
                      have hs3Q : s3 rQ = q := by dsimp [s3]; rw [sbUpd_val_ne _ _ (by decide), hs2Q]
                      have hs3W : s3 rW = w := by dsimp [s3]; rw [sbUpd_val_ne _ _ (by decide), hs2W]
                      have hs3Tl : s3 rTl = tl := by dsimp [s3]; rw [sbUpd_val_ne _ _ (by decide), hs2Tl]
                      have hs3SR : s3 rSrest = S_rest := by
                        dsimp [s3]; rw [sbUpd_val_ne _ _ (by decide), hs2SR]
                      have hs3QW : s3 rQW = pairPacket q w := by dsimp [s3]; rw [sbUpd_self]
                      have hs3Z : ∀ r : Fin 30, r ≠ rQ → r ≠ rW → r ≠ rTl → r ≠ rSrest → r ≠ rQW → s3 r = [] :=
                        fun r h1 h2 h3 h4 h5 => by
                          dsimp [s3]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h5)]; exact hs2Z r h1 h2 h3 h4
                      have e_call := hCV s3 (fun r hr => hs3Z r
                          (fun h => by have := congrArg Fin.val h; simp [rQ] at this; omega)
                          (fun h => by have := congrArg Fin.val h; simp [rW] at this; omega)
                          (fun h => by have := congrArg Fin.val h; simp [rTl] at this; omega)
                          (fun h => by have := congrArg Fin.val h; simp [rSrest] at this; omega)
                          (fun h => by have := congrArg Fin.val h; simp [rQW] at this; omega))
                        (hs3Z _ (by decide) (by decide) (by decide) (by decide) (by decide))
                        (hs3Z _ (by decide) (by decide) (by decide) (by decide) (by decide))
                      rw [hs3QW, hs3SR] at e_call
                      have e_clQW := sb_clear rQW s3
                      let s4 := sbUpd s3 rQW []
                      have hs4Q : s4 rQ = q := by dsimp [s4]; rw [sbUpd_val_ne _ _ (by decide), hs3Q]
                      have hs4W : s4 rW = w := by dsimp [s4]; rw [sbUpd_val_ne _ _ (by decide), hs3W]
                      have hs4Tl : s4 rTl = tl := by dsimp [s4]; rw [sbUpd_val_ne _ _ (by decide), hs3Tl]
                      have hs4SR : s4 rSrest = S_rest := by
                        dsimp [s4]; rw [sbUpd_val_ne _ _ (by decide), hs3SR]
                      have hs4Z : ∀ r : Fin 30, r ≠ rQ → r ≠ rW → r ≠ rTl → r ≠ rSrest → s4 r = [] :=
                        fun r h1 h2 h3 h4 => by
                          dsimp [s4]
                          by_cases h18 : r = rQW
                          · rw [h18, sbUpd_self]
                          · rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h18)]; exact hs3Z r h1 h2 h3 h4 h18
                      cases hVev : decide (BinaryMachine.evaluate p_V (pairPacket (pairPacket q w) S_rest)
                          (bmClock c_V k_V (pairPacket (pairPacket q w) S_rest)) = some true) with
                      | true =>
                          rw [hVev] at e_call
                          simp only [↓reduceIte] at e_call
                          have hpred_w : pred w = true := by
                            rw [← hpred_eq w, decide_eq_true hWok, hVev]; rfl
                          rw [hpred_w, Bool.true_or]
                          have e_clW := sb_clear rW s4
                          let s5 := sbUpd s4 rW []
                          have e_clTl := sb_clear rTl s5
                          let s6 := sbUpd s5 rTl []
                          have hs6F : s6 rFound = [] := by
                            dsimp [s6, s5]; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide)]
                            exact hs4Z _ (by decide) (by decide) (by decide) (by decide)
                          have e_push := sb_push rFound true s6
                          rw [hs6F] at e_push
                          let sf := sbUpd s6 rFound [true]
                          have hstep0 : SB stepBody sa 0 sf (C_step * M ^ D_step) := by
                            refine sb_weaken (sb_seq2_0 e2 (sb_seq2_0 e_len (sb_seq1 e_pk
                              (sb_seq2_0 e_call (sb_seq1 e_clQW (sb_seq1 e_clW
                                (sb_seq1 e_clTl (sb_seq1 e_push (sb_ret 0 sf))))))))) ?_
                            rw [hs3QW, hs4W]; dsimp [s5]; rw [sbUpd_val_ne _ _ (by decide), hs4Tl]
                            omega
                          have hbd : C_step * M ^ D_step ≤
                              (nLen + 1 + 1) * (C_step * M ^ D_step) + 2 := by
                            have h1 : C_step * M ^ D_step ≤ (nLen + 1 + 1) * (C_step * M ^ D_step) :=
                              Nat.le_mul_of_pos_left _ (by omega)
                            omega
                          refine ⟨sf, sb_weaken (sb_loop_exit hstep0) hbd, ?_⟩
                          simp [sf, sbUpd_self]
                      | false =>
                          rw [hVev] at e_call
                          simp only [Bool.false_eq_true, ↓reduceIte] at e_call
                          have hpred_w : pred w = false := by
                            rw [← hpred_eq w, decide_eq_true hWok, hVev]; rfl
                          rw [hpred_w, Bool.false_or]
                          obtain ⟨e_ct, hcQ, hcC, hcSR, hcZ⟩ := h_mkCont s4 hs4Q hs4SR hs4W hs4Tl hs4Z
                          have hstep1 : SB stepBody sa 1
                              (sbUpd (sbUpd (sbUpd s4 rW []) rTl []) rCur tl) (C_step * M ^ D_step) := by
                            refine sb_weaken (sb_seq2_0 e2 (sb_seq2_0 e_len (sb_seq1 e_pk
                              (sb_seq2_1 e_call (sb_seq1 e_clQW e_ct))))) ?_
                            rw [hs3QW]; omega
                          obtain ⟨sf, hrec, hrecF⟩ := ih tl
                            (sbUpd (sbUpd (sbUpd s4 rW []) rTl []) rCur tl) (by omega) (by omega)
                            hcQ hcC hcSR hcZ
                          have hmul : C_step * M ^ D_step + ((nLen + 1) * (C_step * M ^ D_step) + 2) =
                              (nLen + 1 + 1) * (C_step * M ^ D_step) + 2 := by ring
                          exact ⟨sf, sb_weaken (sb_loop_step hstep1 hrec) (by omega), hrecF⟩
                    · rw [decide_eq_false hWok] at e_len
                      have hpred_w : pred w = false := by
                        rw [← hpred_eq w]; simp [hWok]
                      rw [hpred_w, Bool.false_or]
                      obtain ⟨e_ct, hcQ, hcC, hcSR, hcZ⟩ := h_mkCont s2' hs2Q hs2SR hs2W hs2Tl hs2Z
                      have hstep1 : SB stepBody sa 1
                          (sbUpd (sbUpd (sbUpd s2' rW []) rTl []) rCur tl) (C_step * M ^ D_step) := by
                        refine sb_weaken (sb_seq2_0 e2 (sb_seq2_1 e_len e_ct)) ?_
                        have h0 := Nat.zero_le (14 * q.length + 7 * w.length + 20 +
                          (CV * ((pairPacket q w).length + S_rest.length + 2) ^ DV +
                          (2 * (pairPacket q w).length + 2)))
                        omega
                      obtain ⟨sf, hrec, hrecF⟩ := ih tl
                        (sbUpd (sbUpd (sbUpd s2' rW []) rTl []) rCur tl) (by omega) (by omega)
                        hcQ hcC hcSR hcZ
                      have hmul : C_step * M ^ D_step + ((nLen + 1) * (C_step * M ^ D_step) + 2) =
                          (nLen + 1 + 1) * (C_step * M ^ D_step) + 2 := by ring
                      exact ⟨sf, sb_weaken (sb_loop_step hstep1 hrec) (by omega), hrecF⟩
          let s1' := sbUpd (sbUpd (sbUpd st0 rSenc []) rCur S_top) rSrest S_rest
          have hs1'_Q : s1' rQ = q := by
            dsimp [s1']; rw [sbUpd_val_ne _ _ (by decide), sbUpd_val_ne _ _ (by decide),
              sbUpd_val_ne _ _ (by decide)]; rfl
          have hs1'_C : s1' rCur = S_top := by
            dsimp [s1']; rw [sbUpd_val_ne _ _ (by decide), sbUpd_self]
          have hs1'_SR : s1' rSrest = S_rest := by dsimp [s1']; rw [sbUpd_self]
          have hs1'_Z : ∀ r : Fin 30, r ≠ rQ → r ≠ rCur → r ≠ rSrest → s1' r = [] := fun r h1 h2 h3 => by
            dsimp [s1']; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h3),
              sbUpd_val_ne _ _ (Fin.val_ne_of_ne h2)]
            by_cases h13 : r = rSenc
            · rw [h13, sbUpd_self]
            · rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne h13)]
              dsimp [st0]; simp [show r.val ≠ 12 from fun h => h1 (Fin.ext h),
                show r.val ≠ 13 from fun h => h13 (Fin.ext h)]
          obtain ⟨sf, hloop_sb, hsfF⟩ := hloop S_top.length S_top s1' (le_refl _) hsr_len
            hs1'_Q hs1'_C hs1'_SR hs1'_Z
          simp only [evalBTower, huS]
          have hfin_cost : 20 * S_enc.length + 30 + ((S_top.length + 1) * (C_step * M ^ D_step) + 2 +
              (1 + 1)) ≤ C_tot * M ^ D_tot := by
            have hS : S_top.length + 1 ≤ M := by dsimp [M]; omega
            have h1 : (S_top.length + 1) * (C_step * M ^ D_step) ≤ M * (C_step * M ^ D_step) :=
              Nat.mul_le_mul_right _ hS
            have h2 : M * (C_step * M ^ D_step) = C_step * M ^ D_tot := by
              dsimp [D_tot]; rw [Nat.pow_succ]; ring
            have h3 : 20 * S_enc.length + 34 ≤ 40 * M := by dsimp [M]; omega
            have h4 : 40 * M ≤ 40 * M ^ D_tot := Nat.mul_le_mul_left 40 hM_lin
            have h5 : C_step * M ^ D_tot + 40 * M ^ D_tot = C_tot * M ^ D_tot := by
              dsimp [C_tot]; ring
            omega
          cases hchk : evalBTower.checkEncList S_top pred with
          | false =>
              rw [hchk] at hsfF
              simp only [Bool.false_eq_true, ↓reduceIte] at hsfF ⊢
              exact ⟨sf, sb_weaken (sb_seq2_0 e1 (sb_seq1 hloop_sb (sb_ifPop_empty hsfF (sb_ret 0 sf))))
                hfin_cost⟩
          | true =>
              rw [hchk] at hsfF
              simp only [↓reduceIte] at hsfF ⊢
              exact ⟨_, sb_weaken (sb_seq2_0 e1 (sb_seq1 hloop_sb (sb_ifPop_true hsfF (sb_ret 1 _))))
                hfin_cost⟩

/-- Compiles `M_top` running against oracle `evalBTower p₀ ct₀ kt₀ tower S_enc` into a single
deterministic polynomial-time `BinaryMachine.Program` taking `pairPacket x S_enc`. -/
theorem compileDTower (M_top : ClockedOracleMachine) (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat)
    (tower : List OUPTowerLevel) :
    ∃ (pD : BinaryMachine.Program) (cD kD : Nat), ∀ (x S_enc : Word),
      BinaryMachine.evaluate pD (pairPacket x S_enc) (bmClock cD kD (pairPacket x S_enc)) =
        some (decide (M_top.eval (evalBTower p₀ ct₀ kt₀ tower S_enc) x = some true)) := by
  obtain ⟨pB, cB, kB, hB⟩ := compileBTower p₀ ct₀ kt₀ tower
  obtain ⟨pD, cD, kD, hD⟩ := compileOracleProg M_top pB cB kB
  refine ⟨pD, cD, kD, fun x S_enc => ?_⟩
  rw [hD x S_enc]
  have ho : (fun q => decide (BinaryMachine.evaluate pB (pairPacket q S_enc)
      (bmClock cB kB (pairPacket q S_enc)) = some true)) =
      evalBTower p₀ ct₀ kt₀ tower S_enc := by
    funext q
    rw [hB q S_enc]
    cases evalBTower p₀ ct₀ kt₀ tower S_enc q <;> rfl
  rw [ho]

end LooseTowerCompilers

/-! ## Section 2: `optVerifyTower_lexMax_sound` & Uniform `OptP` Collapse (`TR26-352` §5) -/

section LooseOptPCollapse

private lemma wordLexLt_irrefl' : ∀ w : Word, wordLexLt w w = false
  | [] => rfl
  | b :: ws => by cases b <;> simp [wordLexLt, wordLexLt_irrefl' ws]

open Classical in
private lemma exists_lexMax_accepted (len : Nat) (P : Word → Bool)
    (hnonempty : ∃ a₀ : Word, a₀.length = len ∧ P a₀ = true) :
    ∃ a : Word, a.length = len ∧ P a = true ∧
      ∀ b : Word, b.length = len → wordLexLt a b = true → P b = false := by
  let L := (wordsOfLen len).filter P
  have hmem0 : ∃ y, y ∈ L := by
    rcases hnonempty with ⟨a₀, hl0, hP0⟩
    exact ⟨a₀, List.mem_filter.mpr ⟨(mem_wordsOfLen_iff len a₀).mpr hl0, hP0⟩⟩
  have hL : ∀ {xs : List Word}, xs ≠ [] → (∀ y ∈ xs, y.length = len ∧ P y = true) →
      ∃ a ∈ xs, ∀ b ∈ xs, wordLexLt a b = false := by
    intro xs hne hvalid
    induction xs with
    | nil => exact False.elim (hne rfl)
    | cons hd tl ih =>
        cases tl with
        | nil =>
            refine ⟨hd, List.mem_cons_self, fun b hb => ?_⟩
            simp only [List.mem_singleton] at hb
            rw [hb]; exact wordLexLt_irrefl' hd
        | cons y tl' =>
            obtain ⟨m, hm_mem, hm_max⟩ := ih (by simp)
              (fun z hz => hvalid z (List.mem_cons_of_mem _ hz))
            by_cases hlt : wordLexLt m hd = true
            · refine ⟨hd, List.mem_cons_self, fun b hb => ?_⟩
              rcases List.mem_cons.mp hb with hbh | hbtl
              · rw [hbh]; exact wordLexLt_irrefl' hd
              · by_contra hxb
                have hxb' : wordLexLt hd b = true := by
                  cases h : wordLexLt hd b <;> simp_all
                have hmb := wordLexLt_trans hlt hxb'
                have hmbF := hm_max b hbtl
                rw [hmb] at hmbF; cases hmbF
            · refine ⟨m, List.mem_cons_of_mem _ hm_mem, fun b hb => ?_⟩
              rcases List.mem_cons.mp hb with hbh | hbtl
              · rw [hbh]; cases h : wordLexLt m hd <;> simp_all
              · exact hm_max b hbtl
  have hLne : L ≠ [] := by
    intro heq
    rcases hmem0 with ⟨y, hy⟩
    rw [heq] at hy; cases hy
  obtain ⟨a, ha_mem, ha_max⟩ := hL hLne (fun y hy => by
    have hf := List.mem_filter.mp hy
    exact ⟨(mem_wordsOfLen_iff len y).mp hf.1, hf.2⟩)
  have ha_f := List.mem_filter.mp ha_mem
  refine ⟨a, (mem_wordsOfLen_iff len a).mp ha_f.1, ha_f.2, fun b hbl hlt => ?_⟩
  cases hPb : P b with
  | false => rfl
  | true =>
      have hb_mem : b ∈ L := List.mem_filter.mpr ⟨(mem_wordsOfLen_iff len b).mpr hbl, hPb⟩
      have hF := ha_max b hb_mem
      rw [hlt] at hF; cases hF

private lemma towerQueryCapsSum_le_sumQBounds (n : Nat) :
    ∀ (tower : List OUPTowerLevel) (cB kB : Nat),
      towerQueryCapsSum n (towerQueryCaps cB kB tower) ≤
        (towerOptParams.sumQBounds cB kB tower).1 *
          (n + 1) ^ (towerOptParams.sumQBounds cB kB tower).2 := by
  intro tower
  induction tower with
  | nil =>
      intro cB kB
      simp [towerQueryCaps, towerQueryCapsSum, towerOptParams.sumQBounds]
  | cons lvl rest ih =>
      intro cB kB
      simp only [towerQueryCaps, towerQueryCapsSum, towerOptParams.sumQBounds]
      let cW := lvl.cw * (cB + 1) ^ lvl.kw + 1
      let kW := kB * lvl.kw
      let cPkt := 2 * cB + cW + 2
      let kPkt := max kB kW
      let cBsub := lvl.V.cL * (cPkt + 1) ^ lvl.V.kL + 1
      let kBsub := kPkt * lvl.V.kL
      have hrec := ih cBsub kBsub
      let pSub := towerOptParams.sumQBounds cBsub kBsub rest
      change cB * (n + 1) ^ kB + 1 + towerQueryCapsSum n (towerQueryCaps cBsub kBsub rest) ≤
        (cB + 1 + pSub.1) * (n + 1) ^ max kB pSub.2
      have hpow1 : (n + 1) ^ kB ≤ (n + 1) ^ max kB pSub.2 :=
        Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
      have hpow2 : (n + 1) ^ pSub.2 ≤ (n + 1) ^ max kB pSub.2 :=
        Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)
      have h1 : cB * (n + 1) ^ kB + 1 ≤ (cB + 1) * (n + 1) ^ max kB pSub.2 := by
        have h1m : cB * (n + 1) ^ kB ≤ cB * (n + 1) ^ max kB pSub.2 :=
          Nat.mul_le_mul_left cB hpow1
        have h1p : 1 ≤ (n + 1) ^ max kB pSub.2 := Nat.one_le_pow _ _ (Nat.succ_pos n)
        have hadd : (cB + 1) * (n + 1) ^ max kB pSub.2 =
            cB * (n + 1) ^ max kB pSub.2 + (n + 1) ^ max kB pSub.2 := by ring
        omega
      have h2 : towerQueryCapsSum n (towerQueryCaps cBsub kBsub rest) ≤
          pSub.1 * (n + 1) ^ max kB pSub.2 :=
        le_trans hrec (Nat.mul_le_mul_left pSub.1 hpow2)
      have hmul : (cB + 1 + pSub.1) * (n + 1) ^ max kB pSub.2 =
          (cB + 1) * (n + 1) ^ max kB pSub.2 + pSub.1 * (n + 1) ^ max kB pSub.2 := by ring
      omega

private lemma forall₂_replicate_zero (n cR kR : Nat) :
    ∀ (tower : List OUPTowerLevel) (cQA kQA cB kB : Nat),
      List.Forall₂ (fun cap S => (decWordList S).length ≤ 0 * (cap.1 * (n + 1) ^ cap.2))
        (towerRoundAddCaps cQA kQA cB kB cR kR tower) (List.replicate tower.length []) := by
  intro tower
  induction tower with
  | nil => intro cQA kQA cB kB; simp [towerRoundAddCaps]
  | cons lvl rest ih =>
      intro cQA kQA cB kB
      simp only [towerRoundAddCaps, List.length_cons, List.replicate_succ]
      exact List.Forall₂.cons (by simp [decWordList_nil]) (ih _ _ _ _)

open Classical in
/-- Soundness of lexicographically maximum `optVerifyTowerFn` advice (`TR26-352` §5): any accepted
word `a` that rejects all strictly `wordLexLt`-larger words of the same length makes
`optDecideTowerFn` compute `L x` for every `x` of length `z.length`. -/
theorem optVerifyTower_lexMax_sound (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat)
    (M_top : ClockedOracleMachine) (tower : List OUPTowerLevel)
    (G_yes G_no L : Word → Bool)
    (hspec : OUPTowerSpec tower p₀ ct₀ kt₀ G_yes G_no)
    (hM : ∀ O : Word → Bool, PromiseValid G_yes G_no O → ∀ x : Word, M_top.eval O x = some (L x)) :
    ∀ (n : Nat) (a : Word),
      let tp := towerOptParams M_top tower
      a.length = tp.2.2.2.2.1 * (n + 1) ^ tp.2.2.2.2.2 →
      optVerifyTowerFn p₀ ct₀ kt₀ M_top tower (List.replicate n true) a = true →
      (∀ b : Word, b.length = a.length → wordLexLt a b = true →
        optVerifyTowerFn p₀ ct₀ kt₀ M_top tower (List.replicate n true) b = false) →
      ∀ x : Word, x.length = n →
        optDecideTowerFn p₀ ct₀ kt₀ M_top tower x a = L x := by
  intro n a tp halen ha hmax x hxlen
  let cR := tp.1
  let kR := tp.2.1
  let cSlot := tp.2.2.1
  let kSlot := tp.2.2.2.1
  let cwOpt := tp.2.2.2.2.1
  let kwOpt := tp.2.2.2.2.2
  let Rmax := cR * (n + 1) ^ kR
  let slotW := cSlot * (n + 1) ^ kSlot
  let cBtop := M_top.cL + 1
  let kBtop := M_top.kL
  let cQtop := M_top.cQ + 1
  let kQtop := M_top.kQ
  let sCaps := towerSCapsList cR kR (2 * cQtop) kQtop cBtop kBtop tower
  let roundCaps := towerRoundAddCaps (2 * (M_top.cQ + 1)) M_top.kQ
    (M_top.cL + 1) M_top.kL cR kR tower
  let qCaps := towerQueryCaps cBtop kBtop tower
  have ha_rounds : verifyTowerRounds p₀ ct₀ kt₀ M_top tower n slotW Rmax
      (List.replicate tower.length []) a = true := by
    simpa [optVerifyTowerFn, tp, cR, kR, cSlot, kSlot, cwOpt, kwOpt, Rmax, slotW,
      halen, List.length_replicate] using ha
  have hUsage0 : List.Forall₂ (fun cap S =>
      (decWordList S).length ≤ 0 * (cap.1 * (n + 1) ^ cap.2))
      roundCaps (List.replicate tower.length []) :=
    forall₂_replicate_zero n cR kR tower _ _ _ _
  have hNR : RoundsNegResolved p₀ ct₀ kt₀ M_top tower slotW Rmax
      (List.replicate tower.length []) a := by
    by_contra hnot
    obtain ⟨a', ha'l, ha'v, ha'lex⟩ := verifyTowerRounds_splice p₀ ct₀ kt₀ M_top tower n
      Rmax 0 (List.replicate tower.length []) a
      (by dsimp only [Rmax, cR, kR, tp]; omega) List.length_replicate
      (fun s hs => ⟨[], by simp [encWordList, List.eq_of_mem_replicate hs]⟩)
      hUsage0 ha_rounds hnot
    have ha'_eq : a'.length = cwOpt * (n + 1) ^ kwOpt := ha'l.trans halen
    have hV' : optVerifyTowerFn p₀ ct₀ kt₀ M_top tower (List.replicate n true) a' = true := by
      simpa [optVerifyTowerFn, tp, cR, kR, cSlot, kSlot, cwOpt, kwOpt, Rmax, slotW,
        ha'_eq, List.length_replicate] using ha'v
    have hF' := hmax a' ha'l ha'lex
    rw [hV'] at hF'; cases hF'
  obtain ⟨wns, hwns_len, hfam⟩ := oupTowerSpec_to_family p₀ ct₀ kt₀ tower G_yes G_no hspec
  have hSum_lt : towerQueryCapsSum n qCaps < Rmax := by
    have hle := towerQueryCapsSum_le_sumQBounds n tower cBtop kBtop
    let pS := towerOptParams.sumQBounds cBtop kBtop tower
    have h1 : 1 ≤ (n + 1) ^ pS.2 := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have hR : Rmax = pS.1 * (n + 1) ^ pS.2 + 2 * (n + 1) ^ pS.2 := by
      dsimp only [Rmax, cR, kR, tp, towerOptParams, pS, cBtop, kBtop]
      ring
    dsimp only [qCaps]
    change towerQueryCapsSum n (towerQueryCaps cBtop kBtop tower) ≤
      pS.1 * (n + 1) ^ pS.2 at hle
    omega
  have hLenTot : Rmax * (slotW + 1) + 1 ≤ a.length := by
    have hpowK : (n + 1) ^ kR ≤ (n + 1) ^ (kR + kSlot) :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_add_right kR kSlot)
    have h1 : 1 ≤ (n + 1) ^ (kR + kSlot) := Nat.one_le_pow _ _ (Nat.succ_pos n)
    have hmul : Rmax * (slotW + 1) =
        cR * cSlot * (n + 1) ^ (kR + kSlot) + cR * (n + 1) ^ kR := by
      dsimp only [Rmax, slotW]; rw [Nat.pow_add]; ring
    have hle1 : cR * (n + 1) ^ kR ≤ cR * (n + 1) ^ (kR + kSlot) := Nat.mul_le_mul_left cR hpowK
    have hadd : cwOpt * (n + 1) ^ kwOpt =
        cR * cSlot * (n + 1) ^ (kR + kSlot) + cR * (n + 1) ^ (kR + kSlot) +
          2 * (n + 1) ^ (kR + kSlot) := by
      dsimp only [cwOpt, kwOpt, cR, kR, cSlot, kSlot, tp, towerOptParams]
      ring
    have hlen' : a.length = cwOpt * (n + 1) ^ kwOpt := halen
    omega
  have hloop : ∀ (R used : Nat) (Slist : List Word) (rem : Word),
      used + R = Rmax →
      R * (slotW + 1) + 1 ≤ rem.length →
      used ≤ witnessCoverCount n qCaps wns Slist →
      Slist.length = tower.length →
      (∀ s ∈ Slist, ∃ ws, s = encWordList ws) →
      List.Forall₂ (fun cap S => (decWordList S).length ≤ used * (cap.1 * (n + 1) ^ cap.2))
        roundCaps Slist →
      verifyTowerRounds p₀ ct₀ kt₀ M_top tower n slotW R Slist rem = true →
      RoundsNegResolved p₀ ct₀ kt₀ M_top tower slotW R Slist rem →
      decide (M_top.eval (evalBTower p₀ ct₀ kt₀ tower
        (encTowerS (extractRoundsS tower slotW R Slist rem))) x = some true) ≠ L x →
      ∃ rem', rem'.length = rem.length ∧
        verifyTowerRounds p₀ ct₀ kt₀ M_top tower n slotW R Slist rem' = true ∧
        wordLexLt rem rem' = true := by
    intro R
    induction R with
    | zero =>
        intro used Slist rem hadd _ hcov _ _ _ _ _ _
        exfalso
        have hcovBd := witnessCoverCount_le_sum n qCaps wns Slist
        omega
    | succ r ih =>
        intro used Slist rem hadd hlenRem hcov hSlen hws hUsage hv hnr hdiff
        cases rem with
        | nil => simp [verifyTowerRounds] at hv
        | cons b rest =>
            cases b with
            | false =>
                have hS_eq : extractRoundsS tower slotW (r + 1) Slist (false :: rest) = Slist := rfl
                rw [hS_eq] at hdiff
                have hSCap : SCapsBounded n sCaps Slist := by
                  have hmap := towerSCapsList_eq_map cR kR (2 * cQtop) kQtop cBtop kBtop tower
                  have hused_le : used ≤ cR * (n + 1) ^ kR := by dsimp only [Rmax] at hadd; omega
                  change SCapsBounded n (towerSCapsList cR kR (2 * cQtop) kQtop cBtop kBtop tower)
                    Slist
                  rw [hmap]
                  exact roundUsage_to_sCaps n cR kR used hused_le _ Slist hUsage
                let d0 : List Word := List.replicate tower.length []
                have hx_poly : x.length ≤ 1 * (n + 1) ^ 1 := by
                  have : (n + 1) ^ 1 = n + 1 := Nat.pow_one (n + 1)
                  omega
                let O_B := evalBTower p₀ ct₀ kt₀ tower (encTowerS Slist)
                let O_can := canonOracle p₀ ct₀ kt₀ tower
                have hSndB : SoundOracleFamily p₀ ct₀ kt₀ tower Slist O_B :=
                  evalBTower_sound p₀ ct₀ kt₀ tower Slist hSlen hws
                have hSndC : SoundOracleFamily p₀ ct₀ kt₀ tower Slist O_can :=
                  canonOracle_sound p₀ ct₀ kt₀ tower Slist hSlen
                have hPVC : PromiseValid G_yes G_no O_can :=
                  canonOracle_promiseValid p₀ ct₀ kt₀ tower G_yes G_no hspec
                have hCanL : decide (M_top.eval O_can x = some true) = L x := by
                  rw [hM O_can hPVC x]; cases L x <;> rfl
                have hBL : decide (M_top.eval O_B x = some true) = !(L x) := by
                  cases hLx : L x <;> cases hBx : decide (M_top.eval O_B x = some true) <;>
                    simp_all [O_B]
                have hexBoth : ∃ cert1 cert2 tree1 tree2,
                    evalCertTree p₀ ct₀ kt₀ M_top tower Slist d0 x true cert1 tree1 = some d0 ∧
                    evalCertTree p₀ ct₀ kt₀ M_top tower Slist d0 x false cert2 tree2 = some d0 ∧
                    cert1.length ≤ (towerCertTreeBounds M_top 1 1 tower sCaps).1 *
                      (n + 1) ^ (towerCertTreeBounds M_top 1 1 tower sCaps).2.1 ∧
                    tree1.length ≤ (towerCertTreeBounds M_top 1 1 tower sCaps).2.2.1 *
                      (n + 1) ^ (towerCertTreeBounds M_top 1 1 tower sCaps).2.2.2 ∧
                    cert2.length ≤ (towerCertTreeBounds M_top 1 1 tower sCaps).1 *
                      (n + 1) ^ (towerCertTreeBounds M_top 1 1 tower sCaps).2.1 ∧
                    tree2.length ≤ (towerCertTreeBounds M_top 1 1 tower sCaps).2.2.1 *
                      (n + 1) ^ (towerCertTreeBounds M_top 1 1 tower sCaps).2.2.2 := by
                  obtain ⟨cB, hcB⟩ := evalCertTree_of_soundOracle p₀ ct₀ kt₀ tower M_top Slist
                    d0 O_B x hSlen List.length_replicate hws hSndB
                  obtain ⟨cC, hcC⟩ := evalCertTree_of_soundOracle p₀ ct₀ kt₀ tower M_top Slist
                    d0 O_can x hSlen List.length_replicate hws hSndC
                  cases hLx : L x with
                  | false =>
                      rw [hLx, Bool.not_false] at hBL
                      rw [hLx] at hCanL
                      rw [hBL] at hcB; rw [hCanL] at hcC
                      obtain ⟨hc1, ht1⟩ := evalCertTree_length_bounds p₀ ct₀ kt₀ n tower M_top
                        1 1 sCaps Slist d0 x true cB (trivialTreeOfCert tower cB) d0
                        hSCap hx_poly hcB
                      obtain ⟨hc2, ht2⟩ := evalCertTree_length_bounds p₀ ct₀ kt₀ n tower M_top
                        1 1 sCaps Slist d0 x false cC (trivialTreeOfCert tower cC) d0
                        hSCap hx_poly hcC
                      exact ⟨cB, cC, trivialTreeOfCert tower cB, trivialTreeOfCert tower cC,
                        hcB, hcC, hc1, ht1, hc2, ht2⟩
                  | true =>
                      rw [hLx, Bool.not_true] at hBL
                      rw [hLx] at hCanL
                      rw [hCanL] at hcC; rw [hBL] at hcB
                      obtain ⟨hc1, ht1⟩ := evalCertTree_length_bounds p₀ ct₀ kt₀ n tower M_top
                        1 1 sCaps Slist d0 x true cC (trivialTreeOfCert tower cC) d0
                        hSCap hx_poly hcC
                      obtain ⟨hc2, ht2⟩ := evalCertTree_length_bounds p₀ ct₀ kt₀ n tower M_top
                        1 1 sCaps Slist d0 x false cB (trivialTreeOfCert tower cB) d0
                        hSCap hx_poly hcB
                      exact ⟨cC, cB, trivialTreeOfCert tower cC, trivialTreeOfCert tower cB,
                        hcC, hcB, hc1, ht1, hc2, ht2⟩
                rcases hexBoth with ⟨cert1, cert2, tree1, tree2, hev1, hev2,
                  hc1, ht1, hc2, ht2⟩
                let payload := pairPacket x (pairPacket cert1
                  (pairPacket cert2 (pairPacket tree1 tree2)))
                have hslot_bd : 2 * payload.length + 1 ≤ slotW := by
                  have hpl : payload.length = 2 * x.length + 2 * cert1.length +
                      2 * cert2.length + 2 * tree1.length + tree2.length + 4 := by
                    dsimp [payload]; simp only [pairPacket_length]; omega
                  rw [hpl]
                  dsimp only [sCaps, cR, kR, cQtop, kQtop, cBtop, kBtop, tp, towerOptParams]
                    at hc1 ht1 hc2 ht2
                  have hrb := round_payload_slot_bound (n := n) (x := x.length)
                    (cert1 := cert1.length) (cert2 := cert2.length)
                    (tree1 := tree1.length) (tree2 := tree2.length)
                    (by omega) hc1 hc2 ht1 ht2
                  dsimp only [slotW, cSlot, kSlot, tp, towerOptParams]
                  omega
                have hrest_ge : slotW + 1 ≤ rest.length := by
                  simp only [List.length_cons] at hlenRem
                  have h1 : r * (slotW + 1) + (slotW + 1) = (r + 1) * (slotW + 1) := by ring
                  omega
                let pad := List.replicate (slotW - (2 * payload.length + 1)) false
                let slotBody := pairPacket payload pad
                have hslot_len : slotBody.length = slotW := by
                  dsimp [slotBody, pad]; rw [pairPacket_length, List.length_replicate]; omega
                let remTail := List.replicate (rest.length - slotW) false
                refine ⟨true :: (slotBody ++ remTail), ?_, ?_, ?_⟩
                · simp only [List.length_cons, List.length_append, hslot_len, remTail,
                    List.length_replicate]
                  omega
                · simp only [verifyTowerRounds]
                  have hge : ¬ (slotBody ++ remTail).length < slotW := by
                    rw [List.length_append, hslot_len]; omega
                  simp only [hge, ↓reduceIte, List.take_left' hslot_len, List.drop_left' hslot_len]
                  dsimp only [slotBody]
                  rw [unpackPairProof_pairProof]
                  dsimp only
                  have hpad : (pad != List.replicate pad.length false) = false := by
                    dsimp [pad]; simp
                  simp only [hpad, Bool.false_eq_true, ↓reduceIte]
                  dsimp only [payload]
                  have hxne : (x.length != n) = false := by simp [hxlen]
                  simp only [unpackPairProof_pairProof, hxne, Bool.false_eq_true, ↓reduceIte]
                  dsimp only [d0] at hev1 hev2
                  rw [hev1]
                  dsimp only
                  rw [hev2]
                  exact verifyTowerRounds_allFalse p₀ ct₀ kt₀ M_top tower n slotW r _
                    (rest.length - slotW) (by right; omega)
                · exact wordLexLt_cons_false_true rest (slotBody ++ remTail)
            | true =>
                simp only [verifyTowerRounds] at hv
                simp only [RoundsNegResolved] at hnr
                split_ifs at hv with hlen
                simp only [hlen, ↓reduceIte] at hnr
                let slotBody := rest.take slotW
                let remNext := rest.drop slotW
                have hslot_len : slotBody.length = slotW := by
                  simp [slotBody, List.length_take]; omega
                have hrest_split : rest = slotBody ++ remNext := (List.take_append_drop slotW rest).symm
                have hremNext_len : r * (slotW + 1) + 1 ≤ remNext.length := by
                  simp only [List.length_cons] at hlenRem
                  dsimp only [remNext]
                  rw [List.length_drop]
                  have h1 : (r + 1) * (slotW + 1) = r * (slotW + 1) + (slotW + 1) := by ring
                  have h2 : slotW ≤ rest.length := by omega
                  omega
                cases huSlot : unpackPairProof slotBody with
                | none => rw [huSlot] at hv; cases hv
                | some pSlot =>
                    rcases pSlot with ⟨payload, pad⟩
                    rw [huSlot] at hv hnr
                    dsimp only at hv hnr
                    split_ifs at hv with hpad
                    cases huPay : unpackPairProof payload with
                    | none => rw [huPay] at hv; cases hv
                    | some pPay =>
                        rcases pPay with ⟨xr, p1⟩
                        rw [huPay] at hv hnr
                        dsimp only at hv hnr
                        split_ifs at hv with hxrlen
                        have hxr_eq : xr.length = n := by simpa using hxrlen
                        cases hu1 : unpackPairProof p1 with
                        | none => rw [hu1] at hv; cases hv
                        | some pC1 =>
                            rcases pC1 with ⟨cert1, p2⟩
                            rw [hu1] at hv hnr
                            dsimp only at hv hnr
                            cases hu2 : unpackPairProof p2 with
                            | none => rw [hu2] at hv; cases hv
                            | some pC2 =>
                                rcases pC2 with ⟨cert2, p3⟩
                                rw [hu2] at hv hnr
                                dsimp only at hv hnr
                                cases hu3 : unpackPairProof p3 with
                                | none => rw [hu3] at hv; cases hv
                                | some pT =>
                                    rcases pT with ⟨tree1, tree2⟩
                                    rw [hu3] at hv hnr
                                    dsimp only at hv hnr
                                    let d0 : List Word := List.replicate tower.length []
                                    cases hev1 : evalCertTree p₀ ct₀ kt₀ M_top tower Slist d0
                                        xr true cert1 tree1 with
                                    | none => rw [hev1] at hv; cases hv
                                    | some d1 =>
                                        rw [hev1] at hv
                                        dsimp only at hv
                                        cases hev2 : evalCertTree p₀ ct₀ kt₀ M_top tower Slist d1
                                            xr false cert2 tree2 with
                                        | none => rw [hev2] at hv; cases hv
                                        | some d2 =>
                                            rw [hev2] at hv
                                            dsimp only at hv
                                            rcases hnr with ⟨hn1, hn2, hnr_tl⟩
                                            have hxr_max : M_top.maxQueryLen xr ≤
                                                cBtop * (n + 1) ^ kBtop := by
                                              simp only [ClockedOracleMachine.maxQueryLen, hxr_eq]
                                              have h1 := Nat.one_le_pow M_top.kL (n + 1)
                                                (Nat.succ_pos n)
                                              dsimp only [cBtop, kBtop]
                                              rw [Nat.add_mul, Nat.one_mul]; omega
                                            obtain ⟨hd1_len, _⟩ := evalCertTree_mono_dS p₀ ct₀ kt₀
                                              tower M_top Slist d0 xr true cert1 tree1 d1 hev1
                                            obtain ⟨hd2_len, hd2_m⟩ := evalCertTree_mono_dS p₀ ct₀ kt₀
                                              tower M_top Slist d1 xr false cert2 tree2 d2 hev2
                                            have hd1l : d1.length = tower.length := by
                                              simpa [d0] using hd1_len
                                            have hd2l : d2.length = tower.length := hd2_len.trans hd1l
                                            let Snext := List.zipWith appendEncWordList d2 Slist
                                            have hSn_len : Snext.length = tower.length := by
                                              simp [Snext, hd2l, hSlen]
                                            have hSCap : SCapsBounded n sCaps Slist := by
                                              have hmap := towerSCapsList_eq_map cR kR
                                                (2 * cQtop) kQtop cBtop kBtop tower
                                              have hused_le : used ≤ cR * (n + 1) ^ kR := by
                                                dsimp only [Rmax] at hadd; omega
                                              change SCapsBounded n
                                                (towerSCapsList cR kR (2 * cQtop) kQtop cBtop kBtop
                                                  tower) Slist
                                              rw [hmap]
                                              exact roundUsage_to_sCaps n cR kR used hused_le
                                                _ Slist hUsage
                                            obtain ⟨h1l, h1ab⟩ := evalCertTree_added_bounds p₀ ct₀ kt₀
                                              n tower M_top (M_top.cL + 1) M_top.kL _ Slist d0 xr
                                              true cert1 tree1 d1 hSCap List.length_replicate
                                              (by simpa [cBtop, kBtop] using hxr_max) hev1
                                            obtain ⟨h2l, h2ab⟩ := evalCertTree_added_bounds p₀ ct₀ kt₀
                                              n tower M_top (M_top.cL + 1) M_top.kL _ Slist d1 xr
                                              false cert2 tree2 d2 hSCap hd1l
                                              (by simpa [cBtop, kBtop] using hxr_max) hev2
                                            have h12 := forall₂_zip_trans_add
                                              (fun u => (decWordList u).length) h1l.symm h2l.symm
                                              h1ab h2ab
                                            rw [← evalDeltaCap_add] at h12
                                            have hQ2 : M_top.queryCount xr + M_top.queryCount xr ≤
                                                2 * (M_top.cQ + 1) * (n + 1) ^ M_top.kQ := by
                                              simp only [ClockedOracleMachine.queryCount, hxr_eq]
                                              have h1 : 1 ≤ (n + 1) ^ M_top.kQ :=
                                                Nat.one_le_pow _ _ (Nat.succ_pos n)
                                              have hm : 2 * (M_top.cQ * (n + 1) ^ M_top.kQ) ≤
                                                  2 * (M_top.cQ + 1) * (n + 1) ^ M_top.kQ := by
                                                have : 2 * (M_top.cQ + 1) * (n + 1) ^ M_top.kQ =
                                                    2 * (M_top.cQ * (n + 1) ^ M_top.kQ) +
                                                      2 * (n + 1) ^ M_top.kQ := by ring
                                                omega
                                              omega
                                            have h12' := forall₂_zip_mono
                                              (fun u => (decWordList u).length) h12
                                              (evalDeltaCap_mono n (M_top.cL + 1) M_top.kL _
                                                tower hQ2)
                                            obtain ⟨hSn_ws, hSn_usage⟩ :=
                                              round_appendEncWordList_bound n used roundCaps _
                                                Slist d2 hws hUsage
                                                (by simpa [d0, hSlen] using h12')
                                                (evalDeltaCap_le_roundCaps n cR kR
                                                  (2 * (M_top.cQ + 1)) M_top.kQ
                                                  (M_top.cL + 1) M_top.kL tower)
                                            have hmono_S : ∀ (i : Nat) (hi : i < Slist.length)
                                                (hi2 : i < Snext.length),
                                                ∀ w ∈ decWordList Slist[i], w ∈ decWordList Snext[i] := by
                                              intro i hi hi2 w hw
                                              obtain ⟨ws_i, hws_i⟩ := hws Slist[i] (List.getElem_mem hi)
                                              have hget : Snext[i] =
                                                  appendEncWordList (d2.getD i []) Slist[i] := by
                                                simp [Snext, List.getElem_zipWith, List.getD_eq_getElem?_getD,
                                                  List.getElem?_eq_getElem (by omega : i < d2.length)]
                                              obtain ⟨ws', heq', hiff', _⟩ :=
                                                encWordList_decWordList_append (d2.getD i []) Slist[i]
                                                  ws_i hws_i
                                              rw [hget, heq', decWordList_encWordList]
                                              rw [hws_i, decWordList_encWordList] at hw
                                              exact (hiff' w).mpr (Or.inr hw)
                                            have hprog : ∃ (j m : Nat), j < tower.length ∧
                                                m ≤ (qCaps.getD j (0, 0)).1 *
                                                  (n + 1) ^ (qCaps.getD j (0, 0)).2 ∧
                                                (wns.getD j (fun _ => [])) m ∈
                                                  decWordList (Snext.getD j []) ∧
                                                (wns.getD j (fun _ => [])) m ∉
                                                  decWordList (Slist.getD j []) := by
                                              cases hLx : L xr with
                                              | false =>
                                                  rcases evalCertTree_wrong_answer_progress p₀ ct₀ kt₀
                                                      n tower M_top cBtop kBtop G_yes G_no wns Slist
                                                      d0 xr true cert1 tree1 d1 hfam hSlen
                                                      List.length_replicate hws hxr_max hev1 hn1 with
                                                      ⟨O, hPV, hEv⟩ | ⟨j, m, hj, hm, hin1, hnotin⟩
                                                  · exfalso
                                                    have hEv' := hM O hPV xr
                                                    rw [hEv', hLx] at hEv; simp at hEv
                                                  · have hin2 : (wns.getD j (fun _ => [])) m ∈
                                                        decWordList (d2.getD j []) :=
                                                      hd2_m j (by omega) _ hin1
                                                    obtain ⟨ws_j, hws_j⟩ := hws (Slist.getD j [])
                                                      (by
                                                        rw [List.getD_eq_getElem?_getD,
                                                          List.getElem?_eq_getElem (by omega)]
                                                        exact List.getElem_mem _)
                                                    have hgetS : Snext.getD j [] =
                                                        appendEncWordList (d2.getD j [])
                                                          (Slist.getD j []) := by
                                                      simp [Snext, List.getD_eq_getElem?_getD,
                                                        List.getElem?_zipWith,
                                                        List.getElem?_eq_getElem (by omega : j < d2.length),
                                                        List.getElem?_eq_getElem (by omega : j < Slist.length)]
                                                    obtain ⟨ws', heq', hiff', _⟩ :=
                                                      encWordList_decWordList_append (d2.getD j [])
                                                        (Slist.getD j []) ws_j hws_j
                                                    refine ⟨j, m, hj, hm, ?_, hnotin⟩
                                                    rw [hgetS, heq', decWordList_encWordList]
                                                    exact (hiff' _).mpr (Or.inl hin2)
                                              | true =>
                                                  rcases evalCertTree_wrong_answer_progress p₀ ct₀ kt₀
                                                      n tower M_top cBtop kBtop G_yes G_no wns Slist
                                                      d1 xr false cert2 tree2 d2 hfam hSlen hd1l
                                                      hws hxr_max hev2 hn2 with
                                                      ⟨O, hPV, hEv⟩ | ⟨j, m, hj, hm, hin2, hnotin⟩
                                                  · exfalso
                                                    have hEv' := hM O hPV xr
                                                    rw [hEv', hLx] at hEv; simp at hEv
                                                  · obtain ⟨ws_j, hws_j⟩ := hws (Slist.getD j [])
                                                      (by
                                                        rw [List.getD_eq_getElem?_getD,
                                                          List.getElem?_eq_getElem (by omega)]
                                                        exact List.getElem_mem _)
                                                    have hgetS : Snext.getD j [] =
                                                        appendEncWordList (d2.getD j [])
                                                          (Slist.getD j []) := by
                                                      simp [Snext, List.getD_eq_getElem?_getD,
                                                        List.getElem?_zipWith,
                                                        List.getElem?_eq_getElem (by omega : j < d2.length),
                                                        List.getElem?_eq_getElem (by omega : j < Slist.length)]
                                                    obtain ⟨ws', heq', hiff', _⟩ :=
                                                      encWordList_decWordList_append (d2.getD j [])
                                                        (Slist.getD j []) ws_j hws_j
                                                    refine ⟨j, m, hj, hm, ?_, hnotin⟩
                                                    rw [hgetS, heq', decWordList_encWordList]
                                                    exact (hiff' _).mpr (Or.inl hin2)
                                            rcases hprog with ⟨j, m, hj, hm, hinS, hnotinS⟩
                                            have hqLen : qCaps.length = tower.length :=
                                              towerQueryCaps_length cBtop kBtop tower
                                            have hcovNext : used + 1 ≤
                                                witnessCoverCount n qCaps wns Snext := by
                                              have hs := witnessCoverCount_strict_of_new n qCaps wns
                                                Slist Snext j m (by omega) hmono_S (by omega)
                                                (by omega) (by omega) (by omega)
                                                (by simpa [List.getD_eq_getElem?_getD,
                                                  List.getElem?_eq_getElem (by omega : j < qCaps.length)] using hm)
                                                (by simpa [List.getD_eq_getElem?_getD,
                                                  List.getElem?_eq_getElem (by omega : j < wns.length),
                                                  List.getElem?_eq_getElem (by omega : j < Slist.length)] using hnotinS)
                                                (by simpa [List.getD_eq_getElem?_getD,
                                                  List.getElem?_eq_getElem (by omega : j < wns.length),
                                                  List.getElem?_eq_getElem (by omega : j < Snext.length)] using hinS)
                                              omega
                                            have hdiff_next : decide (M_top.eval
                                                (evalBTower p₀ ct₀ kt₀ tower
                                                  (encTowerS (extractRoundsS tower slotW r Snext
                                                    remNext))) x = some true) ≠ L x := by
                                              have hexEq : extractRoundsS tower slotW (r + 1) Slist
                                                  (true :: rest) =
                                                  extractRoundsS tower slotW r Snext remNext := by
                                                simp only [extractRoundsS, show ¬ rest.length < slotW by omega,
                                                  ↓reduceIte,
                                                  show unpackPairProof (rest.take slotW) = some (payload, pad)
                                                    from huSlot,
                                                  huPay, hu1, hu2, hu3]
                                                rw [evalCertTree_extractTreeS _ _ _ _ _ _ _ _ _ _ _ _ hev1]
                                                dsimp only
                                                rw [evalCertTree_extractTreeS _ _ _ _ _ _ _ _ _ _ _ _ hev2]
                                              rwa [← hexEq]
                                            rw [hev1] at hnr_tl
                                            dsimp only at hnr_tl
                                            rw [hev2] at hnr_tl
                                            dsimp only at hnr_tl
                                            obtain ⟨remNext', hrm_len, hrm_v, hrm_lex⟩ :=
                                              ih (used + 1) Snext remNext (by omega) hremNext_len
                                                hcovNext hSn_len hSn_ws hSn_usage hv hnr_tl hdiff_next
                                            refine ⟨true :: (slotBody ++ remNext'), ?_, ?_, ?_⟩
                                            · rw [List.length_cons, List.length_append, hrm_len,
                                                ← List.length_append, ← hrest_split, List.length_cons]
                                            · simp only [verifyTowerRounds]
                                              have hge : ¬ (slotBody ++ remNext').length < slotW := by
                                                rw [List.length_append, hslot_len]; omega
                                              simp only [hge, ↓reduceIte, List.take_left' hslot_len,
                                                List.drop_left' hslot_len, huSlot, hpad,
                                                Bool.false_eq_true, ↓reduceIte, huPay, hxrlen, hu1,
                                                hu2, hu3]
                                              rw [hev1]
                                              dsimp only
                                              rw [hev2]
                                              exact hrm_v
                                            · rw [hrest_split]
                                              exact wordLexLt_append_same_prefix (true :: slotBody)
                                                remNext remNext' hrm_lex
  by_contra hdiff
  have hdec : decide (M_top.eval (evalBTower p₀ ct₀ kt₀ tower
      (encTowerS (extractRoundsS tower slotW Rmax (List.replicate tower.length []) a)))
      x = some true) ≠ L x := by
    simpa [optDecideTowerFn, tp, cR, kR, cSlot, kSlot, cwOpt, kwOpt, Rmax, slotW, hxlen] using hdiff
  obtain ⟨a', ha'l, ha'v, ha'lex⟩ := hloop Rmax 0 (List.replicate tower.length []) a
    (Nat.zero_add Rmax) hLenTot (Nat.zero_le _) List.length_replicate
    (fun s hs => ⟨[], by simp [encWordList, List.eq_of_mem_replicate hs]⟩)
    hUsage0 ha_rounds hNR hdec
  have ha'_eq : a'.length = cwOpt * (n + 1) ^ kwOpt := ha'l.trans halen
  have hV' : optVerifyTowerFn p₀ ct₀ kt₀ M_top tower (List.replicate n true) a' = true := by
    simpa [optVerifyTowerFn, tp, cR, kR, cSlot, kSlot, cwOpt, kwOpt, Rmax, slotW,
      ha'_eq, List.length_replicate] using ha'v
  have hF' := hmax a' ha'l ha'lex
  rw [hV'] at hF'; cases hF'

/-- Specification that `p` bit-computes `f : Word → Option Word` in `(c, k)` time with
output length bound `(cOut, kOut)`. -/
def IsWordOracleProg (f : Word → Option Word) (p : BinaryMachine.Program)
    (c k cOut kOut : Nat) : Prop :=
  (∀ arg,
    BinaryMachine.evaluate p (pairPacket arg []) (bmClock c k (pairPacket arg [])) =
      some (f arg).isSome) ∧
  (∀ arg i,
    BinaryMachine.evaluate p (pairPacket arg (true :: List.replicate i true))
      (bmClock c k (pairPacket arg (true :: List.replicate i true))) =
      some (decide (i < ((f arg).getD []).length))) ∧
  (∀ arg i,
    BinaryMachine.evaluate p (pairPacket arg (false :: List.replicate i true))
      (bmClock c k (pairPacket arg (false :: List.replicate i true))) =
      some (((f arg).getD []).getD i false)) ∧
  (∀ arg w, f arg = some w → w.length ≤ cOut * (arg.length + 1) ^ kOut)

/-- Compiles a polynomial-step `StackBlock` into a clocked `IsWordOracleProg` program. -/
theorem compileWordFn (K : Nat) (f : Word → Option Word)
    (B : StackBlock (K + 15) 2) (C D cOut kOut : Nat)
    (hB : ∀ arg : Word, ∃ st',
      SB B (fun i : Fin (K + 15) => if i.val = 12 then arg else [])
        (if (f arg).isSome then 0 else 1) st' (C * (arg.length + 2) ^ D) ∧
      (∀ w, f arg = some w → st' ⟨13, by omega⟩ = w))
    (hOut : ∀ arg w, f arg = some w → w.length ≤ cOut * (arg.length + 1) ^ kOut) :
    ∃ p c k, IsWordOracleProg f p c k cOut kOut := by
  let M : Nat := K + 20
  let rArg : Fin M := ⟨12, by omega⟩
  let rOut : Fin M := ⟨13, by omega⟩
  let rQry : Fin M := ⟨K + 15, by omega⟩
  let rTmp : Fin M := ⟨K + 16, by omega⟩
  let B_lift : StackBlock M 2 := sbLift (by omega : K + 15 ≤ M) B
  let dropCheck : StackBlock M 2 :=
    sbSeq2 (sbDropBits M rQry rOut rTmp)
      (sbIfPop rOut (sbRet 0) (sbRet 1) (sbRet 1))
      (sbRet 0)
  let dropBit : StackBlock M 2 :=
    sbSeq2 (sbDropBits M rQry rOut rTmp)
      (sbIfPop rOut (sbRet 0) (sbRet 0) (sbRet 1))
      (sbRet 0)
  let B_bit : StackBlock M 2 :=
    sbSeq1 (sbMoveWord M rOut rQry rTmp)
      (sbSeq2 B_lift
        (sbIfPop rQry (sbRet 1) dropBit dropCheck)
        (sbRet 0))
  let ansFn : Word → Word → Bool := fun arg qry =>
    if !(f arg).isSome then false
    else match qry with
      | [] => true
      | true :: idx => decide (idx.length < ((f arg).getD []).length)
      | false :: idx => ((f arg).getD []).getD idx.length false
  have hrun : ∀ arg qry : Word, ∃ st',
      SB B_bit (fun i : Fin M => if i.val = 12 then arg else if i.val = 13 then qry else [])
        (if ansFn arg qry then 1 else 0) st'
        ((C + 20) * (arg.length + qry.length + 2) ^ (max D 1)) := by
    intro arg qry
    let st0 : SBState M := fun i => if i.val = 12 then arg else if i.val = 13 then qry else []
    have hmv := sb_moveWord (k := M) (src := rOut) (dst := rQry) (scr := rTmp)
      (mkFin_ne' (by dsimp [rOut, rQry]; omega)) (mkFin_ne' (by dsimp [rOut, rTmp]; omega))
      (mkFin_ne' (by dsimp [rQry, rTmp]; omega)) st0
      (by dsimp [st0, rQry])
      (by dsimp [st0, rTmp])
    have hst0_out : st0 rOut = qry := rfl
    rw [hst0_out] at hmv
    let s1 := sbUpd (sbUpd st0 rOut []) rQry qry
    let sa0 : SBState (K + 15) := fun i => if i.val = 12 then arg else []
    have hag : ∀ i : Fin (K + 15), s1 ⟨i.val, by omega⟩ = sa0 i := fun i => by
      dsimp [s1, st0, sa0]
      rw [sbUpd_val_ne _ _ (by dsimp [rQry]; omega)]
      by_cases hi13 : i.val = 13
      · rw [show (⟨i.val, by omega⟩ : Fin M) = rOut from Fin.ext hi13, sbUpd_self]
        simp [hi13]
      · rw [sbUpd_val_ne _ _ (by dsimp [rOut]; omega)]
        simp [hi13]
    obtain ⟨sa', hsa_sb, hsa_out⟩ := hB arg
    have es2 := sb_lift_apply (by omega : K + 15 ≤ M) hsa_sb s1 hag
    let s2 : SBState M := fun i => if h : i.val < K + 15 then sa' ⟨i.val, h⟩ else s1 i
    let m := arg.length + qry.length + 2
    have hm1 : 1 ≤ m := by dsimp [m]; omega
    have hm_lin : m ≤ m ^ max D 1 := by
      simpa using Nat.pow_le_pow_right hm1 (le_max_right D 1)
    have hD_le : (arg.length + 2) ^ D ≤ m ^ max D 1 :=
      le_trans (Nat.pow_le_pow_left (by dsimp [m]; omega) D)
        (Nat.pow_le_pow_right hm1 (le_max_left _ _))
    have hs1_q : s1 rQry = qry := by dsimp [s1]; rw [sbUpd_self]
    have hs2_q : s2 rQry = qry := by
      dsimp [s2]
      simp only [show ¬ rQry.val < K + 15 by dsimp [rQry]; omega, ↓reduceDIte, hs1_q]
    have hs2_tmp : s2 rTmp = [] := by
      dsimp [s2]
      simp only [show ¬ rTmp.val < K + 15 by dsimp [rTmp]; omega, ↓reduceDIte]
      dsimp [s1, st0]; rw [sbUpd_val_ne _ _ (by dsimp [rQry, rTmp]; omega),
        sbUpd_val_ne _ _ (by dsimp [rOut, rTmp]; omega)]
      dsimp [rTmp]
    have hmv_cost : 6 * qry.length + 4 ≤ 12 * m ^ max D 1 := by
      have : 6 * qry.length + 4 ≤ 12 * m := by dsimp [m]; omega
      exact le_trans this (Nat.mul_le_mul_left 12 hm_lin)
    have hB_cost : C * (arg.length + 2) ^ D ≤ C * m ^ max D 1 := Nat.mul_le_mul_left C hD_le
    have hone_m : 1 ≤ m ^ max D 1 := Nat.one_le_pow _ _ hm1
    have hfin_cost : ∀ n1 : Nat, n1 ≤ qry.length →
        6 * qry.length + 4 + (C * (arg.length + 2) ^ D + (5 * n1 + 12)) ≤
          (C + 20) * (arg.length + qry.length + 2) ^ max D 1 := fun n1 hn1 => by
      have h5 : 6 * qry.length + 5 * n1 + 16 ≤ 20 * m := by dsimp [m]; omega
      have h20 : 20 * m ≤ 20 * m ^ max D 1 := Nat.mul_le_mul_left 20 hm_lin
      have hadd : (C + 20) * m ^ max D 1 = C * m ^ max D 1 + 20 * m ^ max D 1 := by ring
      dsimp only [m] at hB_cost h20 hadd
      omega
    have hs2_out_fn : ∀ w, f arg = some w → s2 rOut = w := fun w hw => by
      dsimp [s2]
      simp only [show rOut.val < K + 15 by dsimp [rOut]; omega, ↓reduceDIte]
      exact hsa_out w hw
    cases hf : f arg with
    | none =>
        have hansF : ansFn arg qry = false := by simp [ansFn, hf]
        rw [hf] at es2
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at es2
        rw [hansF]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hcost0 := hfin_cost 0 (Nat.zero_le _)
        exact ⟨s2, sb_weaken (sb_seq1 hmv (sb_seq2_1 es2 (sb_ret 0 s2))) (by omega)⟩
    | some w =>
        have hw_eq : s2 rOut = w := hs2_out_fn w hf
        rw [hf] at es2
        simp only [Option.isSome_some, ↓reduceIte] at es2
        cases qry with
        | nil =>
            have hansT : ansFn arg [] = true := by simp [ansFn, hf]
            rw [hansT]
            simp only [↓reduceIte]
            have hcost0 := hfin_cost 0 (Nat.zero_le _)
            exact ⟨s2, sb_weaken (sb_seq1 hmv (sb_seq2_0 es2 (sb_ifPop_empty hs2_q (sb_ret 1 s2))))
              (by omega)⟩
        | cons b idx =>
            let s3 := sbUpd s2 rQry idx
            have hs3_q : s3 rQry = idx := by dsimp [s3]; rw [sbUpd_self]
            have hs3_out : s3 rOut = w := by
              dsimp [s3]; rw [sbUpd_val_ne _ _ (by dsimp [rOut, rQry]; omega), hw_eq]
            have hs3_tmp : s3 rTmp = [] := by
              dsimp [s3]; rw [sbUpd_val_ne _ _ (by dsimp [rTmp, rQry]; omega), hs2_tmp]
            have hdr := sb_dropBits (k := M) (rCnt := rQry) (rSrc := rOut) (rScr := rTmp)
              (by
                simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
                  List.mem_nil_iff, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
                refine ⟨⟨by dsimp [rQry, rOut]; omega, by dsimp [rQry, rTmp]; omega⟩,
                  by dsimp [rOut, rTmp]; omega⟩) s3 hs3_tmp
            rw [hs3_q, hs3_out] at hdr
            have hidx_le : idx.length ≤ (b :: idx).length := by simp
            have hcost_idx := hfin_cost idx.length hidx_le
            cases b with
            | false =>
                have hansB : ansFn arg (false :: idx) = w.getD idx.length false := by
                  simp [ansFn, hf]
                rw [hansB]
                by_cases hle : idx.length ≤ w.length
                · simp only [hle, ↓reduceIte] at hdr
                  let s4 := sbUpd (sbUpd s3 rQry []) rOut (w.drop idx.length)
                  have hs4_out : s4 rOut = w.drop idx.length := by dsimp [s4]; rw [sbUpd_self]
                  cases hdrop : w.drop idx.length with
                  | nil =>
                      have heq_len : idx.length = w.length := by
                        have hdl := congrArg List.length hdrop
                        rw [List.length_drop, List.length_nil] at hdl; omega
                      have hgetD : w.getD idx.length false = false := by
                        simp [List.getD_eq_getElem?_getD,
                          List.getElem?_eq_none (by omega : w.length ≤ idx.length)]
                      rw [hgetD]
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      rw [hdrop] at hs4_out
                      exact ⟨_, sb_weaken (sb_seq1 hmv (sb_seq2_0 es2 (sb_ifPop_false hs2_q
                        (sb_seq2_0 hdr (sb_ifPop_empty hs4_out (sb_ret 0 _)))))) (by omega)⟩
                  | cons bit rem =>
                      have hgetD : w.getD idx.length false = bit := by
                        have hget : w[idx.length]? = some bit := by
                          rw [← Nat.add_zero idx.length, ← List.getElem?_drop, hdrop]; rfl
                        simp [List.getD_eq_getElem?_getD, hget]
                      rw [hgetD]
                      rw [hdrop] at hs4_out
                      cases bit with
                      | false =>
                          simp only [Bool.false_eq_true, ↓reduceIte]
                          exact ⟨_, sb_weaken (sb_seq1 hmv (sb_seq2_0 es2 (sb_ifPop_false hs2_q
                            (sb_seq2_0 hdr (sb_ifPop_false hs4_out (sb_ret 0 _)))))) (by omega)⟩
                      | true =>
                          simp only [↓reduceIte]
                          exact ⟨_, sb_weaken (sb_seq1 hmv (sb_seq2_0 es2 (sb_ifPop_false hs2_q
                            (sb_seq2_0 hdr (sb_ifPop_true hs4_out (sb_ret 1 _)))))) (by omega)⟩
                · simp only [hle, ↓reduceIte] at hdr
                  have hgetD : w.getD idx.length false = false := by
                    simp [List.getD_eq_getElem?_getD,
                      List.getElem?_eq_none (by omega : w.length ≤ idx.length)]
                  rw [hgetD]
                  simp only [Bool.false_eq_true, ↓reduceIte]
                  exact ⟨_, sb_weaken (sb_seq1 hmv (sb_seq2_0 es2 (sb_ifPop_false hs2_q
                    (sb_seq2_1 hdr (sb_ret 0 _))))) (by omega)⟩
            | true =>
                have hansB : ansFn arg (true :: idx) = decide (idx.length < w.length) := by
                  simp [ansFn, hf]
                rw [hansB]
                by_cases hle : idx.length ≤ w.length
                · simp only [hle, ↓reduceIte] at hdr
                  let s4 := sbUpd (sbUpd s3 rQry []) rOut (w.drop idx.length)
                  have hs4_out : s4 rOut = w.drop idx.length := by dsimp [s4]; rw [sbUpd_self]
                  cases hdrop : w.drop idx.length with
                  | nil =>
                      have heq_len : idx.length = w.length := by
                        have hdl := congrArg List.length hdrop
                        rw [List.length_drop, List.length_nil] at hdl; omega
                      simp only [heq_len, lt_self_iff_false, decide_false, Bool.false_eq_true,
                        ↓reduceIte]
                      rw [hdrop] at hs4_out
                      exact ⟨_, sb_weaken (sb_seq1 hmv (sb_seq2_0 es2 (sb_ifPop_true hs2_q
                        (sb_seq2_0 hdr (sb_ifPop_empty hs4_out (sb_ret 0 _)))))) (by omega)⟩
                  | cons bit rem =>
                      have hlt_len : idx.length < w.length := by
                        have hdl := congrArg List.length hdrop
                        rw [List.length_drop, List.length_cons] at hdl; omega
                      simp only [hlt_len, decide_true, ↓reduceIte]
                      rw [hdrop] at hs4_out
                      cases bit with
                      | false =>
                          exact ⟨_, sb_weaken (sb_seq1 hmv (sb_seq2_0 es2 (sb_ifPop_true hs2_q
                            (sb_seq2_0 hdr (sb_ifPop_false hs4_out (sb_ret 1 _)))))) (by omega)⟩
                      | true =>
                          exact ⟨_, sb_weaken (sb_seq1 hmv (sb_seq2_0 es2 (sb_ifPop_true hs2_q
                            (sb_seq2_0 hdr (sb_ifPop_true hs4_out (sb_ret 1 _)))))) (by omega)⟩
                · simp only [hle, ↓reduceIte] at hdr
                  have hnotlt : ¬ idx.length < w.length := by omega
                  simp only [hnotlt, decide_false, Bool.false_eq_true, ↓reduceIte]
                  exact ⟨_, sb_weaken (sb_seq1 hmv (sb_seq2_0 es2 (sb_ifPop_true hs2_q
                    (sb_seq2_1 hdr (sb_ret 0 _))))) (by omega)⟩
  obtain ⟨p, c, k, hp⟩ := sbCompilePairDecider (K + 5) B_bit ansFn (C + 20) (max D 1) hrun
  refine ⟨p, c, k, ?_, ?_, ?_, hOut⟩
  · intro arg; rw [hp]; cases hf : f arg <;> simp [ansFn, hf]
  · intro arg i; rw [hp]; cases hf : f arg <;> simp [ansFn, hf]
  · intro arg i; rw [hp]; cases hf : f arg <;> simp [ansFn, hf]

/-- `StackBlock` subroutine invoking an `IsWordOracleProg` program `p` via `sbCallPairBM`. -/
def sbCallWordFn (k : Nat) (p : BinaryMachine.Program) (c kB : Nat)
    (rArg rOut rIdx rTmp rCall rScr : Fin (k + 12)) : StackBlock (k + 12) 2 :=
  let callBM := sbCallPairBM p c kB k rArg rIdx rCall rScr
  let popIdx : StackBlock (k + 12) 1 := sbIfPop rIdx (sbRet 0) (sbRet 0) (sbRet 0)
  let readBit : StackBlock (k + 12) 1 :=
    sbSeq1 (.push rIdx false)
      (sbSeq1 (sbSeq2 callBM (.push rTmp true) (.push rTmp false))
        (sbSeq1 popIdx (sbSeq1 (.push rIdx true) (sbRet 0))))
  let stepLoop : StackBlock (k + 12) 2 :=
    sbSeq1 (.push rIdx true)
      (sbSeq2 callBM
        (sbSeq1 popIdx (sbSeq1 readBit (sbRet 1)))
        (sbSeq1 (sbClear (k + 12) rIdx) (sbRet 0)))
  sbSeq2 callBM
    (sbSeq1 (.loop stepLoop) (sbSeq1 (sbRevInto (k + 12) rTmp rOut) (sbRet 0)))
    (sbRet 1)

/-- `SB` specification for `sbCallWordFn` invoking an `IsWordOracleProg` program `p`. -/
theorem sb_callWordFn (k : Nat) (f : Word → Option Word)
    (p : BinaryMachine.Program) (c kB cOut kOut : Nat)
    (hspec : IsWordOracleProg f p c kB cOut kOut)
    {rArg rOut rIdx rTmp rCall rScr : Fin (k + 12)}
    (hrIdx : 12 ≤ rIdx.val) (hrTmp : 12 ≤ rTmp.val) (hrCall : 12 ≤ rCall.val)
    (hnodup : ([rArg, rOut, rIdx, rTmp, rCall, rScr].map Fin.val).Nodup) :
    ∃ C D : Nat, ∀ (st : SBState (k + 12)),
      (∀ r : Fin (k + 12), r.val < 12 → st r = []) →
      st rOut = [] → st rIdx = [] → st rTmp = [] → st rCall = [] → st rScr = [] →
      match f (st rArg) with
      | none => SB (sbCallWordFn k p c kB rArg rOut rIdx rTmp rCall rScr) st 1 st
          (C * ((st rArg).length + 2) ^ D)
      | some w => SB (sbCallWordFn k p c kB rArg rOut rIdx rTmp rCall rScr) st 0
          (sbUpd st rOut w) (C * ((st rArg).length + 2) ^ D) := by
  simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.mem_nil_iff,
    or_false, not_or, not_false_eq_true, List.nodup_nil, and_true] at hnodup
  rcases hnodup with ⟨⟨hAO, hAI, hAT, hAC, hAS⟩, ⟨hOI, hOT, hOC, hOS⟩,
    ⟨hIT, hIC, hIS⟩, ⟨hTC, hTS⟩, hCS⟩
  obtain ⟨C0, D0, hCall⟩ := sb_callPairBM p c kB k (rA := rArg) (rB := rIdx)
    (rArg := rCall) (rScr := rScr) hrCall
    (by
      simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.mem_nil_iff,
        or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨hAI, hAC, hAS⟩, ⟨hIC, hIS⟩, hCS⟩)
  let C_tot := (cOut + 2) * (2 * C0 * (cOut + 3) ^ D0 + 2 * cOut + 30) + 6 * (cOut + 1) + 10
  let D_tot := max (kOut + max kOut 1 * max D0 1 + 1) (kOut + max D0 1 + 1)
  refine ⟨C_tot, D_tot, fun st h0 hOut hIdx hTmp hCall0 hScr0 => ?_⟩
  have e0 := hCall st h0 hCall0 hScr0
  rw [hIdx] at e0
  rw [hspec.1 (st rArg)] at e0
  let m := (st rArg).length + 2
  have hm1 : 1 ≤ m := by dsimp [m]; omega
  cases hf : f (st rArg) with
  | none =>
      rw [hf] at e0
      simp only [Option.isSome_none, Option.some.injEq, decide_false, Bool.false_eq_true,
        ↓reduceIte] at e0
      have hcost : C0 * ((st rArg).length + 0 + 2) ^ D0 + 1 ≤ C_tot * m ^ D_tot := by
        have hD : m ^ D0 ≤ m ^ D_tot := Nat.pow_le_pow_right hm1
          (by
            dsimp [D_tot]
            exact le_trans (le_trans (le_max_left D0 1) (by omega : max D0 1 ≤ kOut + max D0 1 + 1))
              (le_max_right _ _))
        have hC1 : C0 + 1 ≤ C_tot := by
          have : 1 ≤ (cOut + 3) ^ D0 := Nat.one_le_pow _ _ (by omega)
          have hmul : C0 ≤ (cOut + 2) * (2 * C0 * (cOut + 3) ^ D0 + 2 * cOut + 30) := by
            have : C0 ≤ 2 * C0 * (cOut + 3) ^ D0 := by
              have h1 := Nat.mul_le_mul_left (2 * C0) this
              omega
            have h2 := Nat.le_mul_of_pos_left (2 * C0 * (cOut + 3) ^ D0 + 2 * cOut + 30)
              (by omega : 0 < cOut + 2)
            omega
          dsimp [C_tot]; omega
        have hD0_tot : C0 * m ^ D0 + 1 ≤ (C0 + 1) * m ^ D_tot := by
          have h1 : 1 ≤ m ^ D_tot := Nat.one_le_pow _ _ hm1
          have hCD : C0 * m ^ D0 ≤ C0 * m ^ D_tot := Nat.mul_le_mul_left C0 hD
          have hadd : (C0 + 1) * m ^ D_tot = C0 * m ^ D_tot + m ^ D_tot := by ring
          omega
        have htot : (C0 + 1) * m ^ D_tot ≤ C_tot * m ^ D_tot := Nat.mul_le_mul_right _ hC1
        have heq0 : (st rArg).length + 0 + 2 = m := by dsimp [m]
        rw [heq0]
        omega
      exact sb_weaken (sb_seq2_1 e0 (sb_ret 1 st)) (by simpa [m] using hcost)
  | some w =>
      rw [hf] at e0
      simp only [Option.isSome_some, decide_true, ↓reduceIte] at e0
      have hwbd : w.length ≤ cOut * (m - 1) ^ kOut := by
        have := hspec.2.2.2 (st rArg) w hf
        dsimp [m]; simpa [Nat.add_sub_cancel] using this
      have hwbd2 : w.length ≤ cOut * m ^ kOut :=
        le_trans hwbd (Nat.mul_le_mul_left cOut (Nat.pow_le_pow_left (by dsimp [m]; omega) kOut))
      have harg_w : ∀ i, i ≤ w.length →
          (st rArg).length + (i + 1) + 2 ≤ (cOut + 2) * m ^ max kOut 1 := fun i hi => by
        have h1 : m ≤ m ^ max kOut 1 := by simpa using Nat.pow_le_pow_right hm1 (le_max_right kOut 1)
        have h2 : m ^ kOut ≤ m ^ max kOut 1 := Nat.pow_le_pow_right hm1 (le_max_left kOut 1)
        have h3 : i ≤ cOut * m ^ max kOut 1 := le_trans hi (le_trans hwbd2 (Nat.mul_le_mul_left _ h2))
        have h1m : 1 ≤ m ^ max kOut 1 := Nat.one_le_pow _ _ hm1
        calc (st rArg).length + (i + 1) + 2
            = m + i + 1 := by dsimp only [m]; ring
          _ ≤ m ^ max kOut 1 + cOut * m ^ max kOut 1 + m ^ max kOut 1 :=
              Nat.add_le_add (Nat.add_le_add h1 h3) h1m
          _ = (cOut + 2) * m ^ max kOut 1 := by ring
      have hStepC : ∀ i, i ≤ w.length →
          2 * (C0 * ((st rArg).length + (i + 1) + 2) ^ D0) + 2 * w.length + 14 ≤
            (2 * C0 * (cOut + 3) ^ D0 + 2 * cOut + 30) * m ^ (max kOut 1 * max D0 1) := fun i hi => by
        have ha := harg_w i hi
        have hp : ((st rArg).length + (i + 1) + 2) ^ D0 ≤
            ((cOut + 2) * m ^ max kOut 1) ^ D0 := Nat.pow_le_pow_left ha D0
        rw [Nat.mul_pow, ← Nat.pow_mul] at hp
        have hc : (cOut + 2) ^ D0 ≤ (cOut + 3) ^ D0 := Nat.pow_le_pow_left (by omega) D0
        have hD_le : max kOut 1 * D0 ≤ max kOut 1 * max D0 1 :=
          Nat.mul_le_mul_left _ (le_max_left D0 1)
        have hpow_le : m ^ (max kOut 1 * D0) ≤ m ^ (max kOut 1 * max D0 1) :=
          Nat.pow_le_pow_right hm1 hD_le
        have hm' : 1 ≤ m ^ (max kOut 1 * max D0 1) := Nat.one_le_pow _ _ hm1
        have hmul := Nat.mul_le_mul hc hpow_le
        have h2 := Nat.mul_le_mul_left (2 * C0) (le_trans hp hmul)
        have h2' : 2 * (C0 * ((st rArg).length + (i + 1) + 2) ^ D0) ≤
            2 * C0 * (cOut + 3) ^ D0 * m ^ (max kOut 1 * max D0 1) := by
          calc 2 * (C0 * ((st rArg).length + (i + 1) + 2) ^ D0) ≤
                2 * (C0 * ((cOut + 3) ^ D0 * m ^ (max kOut 1 * max D0 1))) := by
                  simpa [Nat.mul_assoc] using h2
            _ = _ := by ring
        have hw_le' : 2 * w.length ≤ 2 * cOut * m ^ (max kOut 1 * max D0 1) := by
          have hk_le : kOut ≤ max kOut 1 * max D0 1 := by
            have h1 : kOut ≤ max kOut 1 := le_max_left kOut 1
            have h2 : max kOut 1 ≤ max kOut 1 * max D0 1 :=
              Nat.le_mul_of_pos_right _ (by omega)
            omega
          have hpm := Nat.pow_le_pow_right hm1 hk_le
          have hw'' : w.length ≤ cOut * m ^ (max kOut 1 * max D0 1) :=
            le_trans hwbd2 (Nat.mul_le_mul_left cOut hpm)
          simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hw''
        calc 2 * (C0 * ((st rArg).length + (i + 1) + 2) ^ D0) + 2 * w.length + 14 ≤
              2 * C0 * (cOut + 3) ^ D0 * m ^ (max kOut 1 * max D0 1) +
                2 * cOut * m ^ (max kOut 1 * max D0 1) + 30 * m ^ (max kOut 1 * max D0 1) := by
              omega
          _ = (2 * C0 * (cOut + 3) ^ D0 + 2 * cOut + 30) * m ^ (max kOut 1 * max D0 1) := by
              ring
      let stepK := (2 * C0 * (cOut + 3) ^ D0 + 2 * cOut + 30) * m ^ (max kOut 1 * max D0 1)
      let callBM := sbCallPairBM p c kB k rArg rIdx rCall rScr
      let popIdx : StackBlock (k + 12) 1 := sbIfPop rIdx (sbRet 0) (sbRet 0) (sbRet 0)
      let readBit : StackBlock (k + 12) 1 :=
        sbSeq1 (.push rIdx false)
          (sbSeq1 (sbSeq2 callBM (.push rTmp true) (.push rTmp false))
            (sbSeq1 popIdx (sbSeq1 (.push rIdx true) (sbRet 0))))
      let stepLoop : StackBlock (k + 12) 2 :=
        sbSeq1 (.push rIdx true)
          (sbSeq2 callBM
            (sbSeq1 popIdx (sbSeq1 readBit (sbRet 1)))
            (sbSeq1 (sbClear (k + 12) rIdx) (sbRet 0)))
      have hloop : ∀ (rem i : Nat) (sa : SBState (k + 12)),
          i + rem = w.length →
          (∀ r : Fin (k + 12), r.val < 12 → sa r = []) →
          sa rArg = st rArg → sa rOut = [] → sa rIdx = List.replicate i true →
          sa rTmp = (w.take i).reverse → sa rCall = [] → sa rScr = [] →
          SB (.loop stepLoop) sa 0
            (sbUpd (sbUpd sa rIdx []) rTmp w.reverse)
            ((rem + 1) * stepK + 2) := by
        intro rem
        induction rem with
        | zero =>
            intro i sa hsum h0a hAa hOa hIa hTa hCa hSa
            have hiw : i = w.length := by omega
            subst hiw
            have ep := sb_push rIdx true sa
            let s1 := sbUpd sa rIdx (true :: sa rIdx)
            have hs1_0 : ∀ r : Fin (k + 12), r.val < 12 → s1 r = [] := fun r hr => by
              have hne : r ≠ rIdx := Fin.ne_of_val_ne (by omega)
              dsimp [s1]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hne), h0a r hr]
            have hs1_C : s1 rCall = [] := by
              dsimp [s1]; rw [sbUpd_val_ne _ _ (Ne.symm hIC), hCa]
            have hs1_S : s1 rScr = [] := by
              dsimp [s1]; rw [sbUpd_val_ne _ _ (Ne.symm hIS), hSa]
            have ec := hCall s1 hs1_0 hs1_C hs1_S
            have hs1_A : s1 rArg = st rArg := by
              dsimp [s1]; rw [sbUpd_val_ne _ _ hAI, hAa]
            have hs1_I : s1 rIdx = true :: List.replicate w.length true := by
              dsimp [s1]; rw [sbUpd_self, hIa]
            rw [hs1_A, hs1_I, hspec.2.1 (st rArg) w.length] at ec
            simp only [hf, Option.getD_some, lt_self_iff_false, decide_false, Option.some.injEq,
              Bool.false_eq_true, ↓reduceIte] at ec
            have ecl := sb_clear rIdx s1
            have heq_f : sbUpd s1 rIdx [] = sbUpd (sbUpd sa rIdx []) rTmp w.reverse := by
              funext r
              by_cases hr1 : r = rIdx <;> by_cases hr2 : r = rTmp
              · exfalso; exact hIT (by rw [← hr1, hr2])
              · subst hr1; simp [s1, sbUpd, Fin.ne_of_val_ne hIT]
              · subst hr2; simp [s1, sbUpd, hTa, Fin.ne_of_val_ne (Ne.symm hIT)]
              · simp [s1, sbUpd, hr1, hr2]
            rw [heq_f, hs1_I] at ecl
            have hcost := hStepC w.length (le_refl _)
            have hec : SB stepLoop sa 0 (sbUpd (sbUpd sa rIdx []) rTmp w.reverse) stepK := by
              have hstep_le : 1 + (C0 * ((st rArg).length + (w.length + 1) + 2) ^ D0 +
                  (2 * (w.length + 1) + 2 + 1)) ≤ stepK := by
                dsimp only [stepK, m] at hcost ⊢; omega
              exact sb_weaken (sb_seq1 ep (sb_seq2_1 ec (sb_seq1 ecl (sb_ret 0 _)))) (by
                simpa [List.length_cons, List.length_replicate] using hstep_le)
            have h1step : stepK ≤ (0 + 1) * stepK + 2 := by
              have : (0 + 1) * stepK = stepK := by ring
              omega
            exact sb_weaken (sb_loop_exit hec) h1step
        | succ rem ih =>
            intro i sa hsum h0a hAa hOa hIa hTa hCa hSa
            have hi_lt : i < w.length := by omega
            have ep := sb_push rIdx true sa
            let s1 := sbUpd sa rIdx (true :: sa rIdx)
            have hs1_0 : ∀ r : Fin (k + 12), r.val < 12 → s1 r = [] := fun r hr => by
              have hne : r ≠ rIdx := Fin.ne_of_val_ne (by omega)
              dsimp [s1]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hne), h0a r hr]
            have hs1_A : s1 rArg = st rArg := by
              dsimp [s1]; rw [sbUpd_val_ne _ _ hAI, hAa]
            have hs1_I : s1 rIdx = true :: List.replicate i true := by
              dsimp [s1]; rw [sbUpd_self, hIa]
            have hs1_C : s1 rCall = [] := by
              dsimp [s1]; rw [sbUpd_val_ne _ _ (Ne.symm hIC), hCa]
            have hs1_S : s1 rScr = [] := by
              dsimp [s1]; rw [sbUpd_val_ne _ _ (Ne.symm hIS), hSa]
            have ec := hCall s1 hs1_0 hs1_C hs1_S
            rw [hs1_A, hs1_I, hspec.2.1 (st rArg) i] at ec
            simp only [hf, Option.getD_some, hi_lt, decide_true, ↓reduceIte,
              List.length_cons, List.length_replicate] at ec
            have epop : SB popIdx s1 0 sa 2 := by
              have hpop := sb_ifPop_true (r := rIdx) (B0 := sbRet 0) (Bf := sbRet 0) (Bt := sbRet 0)
                hs1_I (sb_ret (0 : Fin 1) (sbUpd s1 rIdx (List.replicate i true)))
              have heq_sa : sbUpd s1 rIdx (List.replicate i true) = sa := by
                funext r; by_cases hr : r = rIdx <;> simp [s1, sbUpd, hr, hIa]
              rwa [heq_sa] at hpop
            have ep2 := sb_push rIdx false sa
            let s2 := sbUpd sa rIdx (false :: sa rIdx)
            have hs2_0 : ∀ r : Fin (k + 12), r.val < 12 → s2 r = [] := fun r hr => by
              have hne : r ≠ rIdx := Fin.ne_of_val_ne (by omega)
              dsimp [s2]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hne), h0a r hr]
            have hs2_A : s2 rArg = st rArg := by
              dsimp [s2]; rw [sbUpd_val_ne _ _ hAI, hAa]
            have hs2_I : s2 rIdx = false :: List.replicate i true := by
              dsimp [s2]; rw [sbUpd_self, hIa]
            have hs2_C : s2 rCall = [] := by
              dsimp [s2]; rw [sbUpd_val_ne _ _ (Ne.symm hIC), hCa]
            have hs2_S : s2 rScr = [] := by
              dsimp [s2]; rw [sbUpd_val_ne _ _ (Ne.symm hIS), hSa]
            have ec2 := hCall s2 hs2_0 hs2_C hs2_S
            rw [hs2_A, hs2_I, hspec.2.2.1 (st rArg) i] at ec2
            simp only [List.length_cons, List.length_replicate] at ec2
            have hgetD : ((f (st rArg)).getD []).getD i false = w[i] := by
              simp [hf, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_lt]
            rw [hgetD] at ec2
            let b := w[i]
            let s3 := sbUpd s2 rTmp (b :: sa rTmp)
            have ebit2 : SB (sbSeq2 callBM (.push rTmp true) (.push rTmp false)) s2 0 s3
                (C0 * ((st rArg).length + (i + 1) + 2) ^ D0 + 1) := by
              cases hb : w[i]
              · simp only [hb] at ec2
                have ep_f := sb_push rTmp false s2
                refine sb_seq2_1 (by simpa using ec2) ?_
                have heq : sbUpd s2 rTmp (false :: s2 rTmp) = s3 := by
                  have h2t : s2 rTmp = sa rTmp := sbUpd_val_ne sa _ (Ne.symm hIT)
                  simp [s3, s2, b, hb, h2t]
                rwa [heq] at ep_f
              · simp only [hb] at ec2
                have ep_t := sb_push rTmp true s2
                refine sb_seq2_0 (by simpa using ec2) ?_
                have heq : sbUpd s2 rTmp (true :: s2 rTmp) = s3 := by
                  have h2t : s2 rTmp = sa rTmp := sbUpd_val_ne sa _ (Ne.symm hIT)
                  simp [s3, s2, b, hb, h2t]
                rwa [heq] at ep_t
            let s4 := sbUpd s3 rIdx (List.replicate i true)
            have epop2 : SB popIdx s3 0 s4 2 := by
              have hs3_I : s3 rIdx = false :: List.replicate i true := by
                dsimp [s3]; rw [sbUpd_val_ne _ _ hIT, hs2_I]
              exact sb_ifPop_false hs3_I (sb_ret (0 : Fin 1) s4)
            have ep3 := sb_push rIdx true s4
            let s5 := sbUpd s4 rIdx (true :: s4 rIdx)
            have hs5_0 : ∀ r : Fin (k + 12), r.val < 12 → s5 r = [] := fun r hr => by
              have hne : r ≠ rIdx := Fin.ne_of_val_ne (by omega)
              have hneT : r ≠ rTmp := Fin.ne_of_val_ne (by omega)
              dsimp [s5, s4, s3, s2]; rw [sbUpd_val_ne _ _ (Fin.val_ne_of_ne hne),
                sbUpd_val_ne _ _ (Fin.val_ne_of_ne hne),
                sbUpd_val_ne _ _ (Fin.val_ne_of_ne hneT),
                sbUpd_val_ne _ _ (Fin.val_ne_of_ne hne), h0a r hr]
            have hs5_A : s5 rArg = st rArg := by
              dsimp [s5, s4, s3, s2]
              rw [sbUpd_val_ne _ _ hAI, sbUpd_val_ne _ _ hAI,
                sbUpd_val_ne _ _ hAT, sbUpd_val_ne _ _ hAI, hAa]
            have hs5_O : s5 rOut = [] := by
              dsimp [s5, s4, s3, s2]
              rw [sbUpd_val_ne _ _ hOI, sbUpd_val_ne _ _ hOI,
                sbUpd_val_ne _ _ hOT, sbUpd_val_ne _ _ hOI, hOa]
            have hs5_I : s5 rIdx = List.replicate (i + 1) true := by
              dsimp [s5, s4]; rw [sbUpd_self, sbUpd_self, List.replicate_succ]
            have hs5_T : s5 rTmp = (w.take (i + 1)).reverse := by
              dsimp [s5, s4, s3]
              rw [sbUpd_val_ne _ _ (Ne.symm hIT), sbUpd_val_ne _ _ (Ne.symm hIT), sbUpd_self, hTa]
              rw [List.take_succ_eq_append_getElem hi_lt, List.reverse_append]
              simp [b]
            have hs5_C : s5 rCall = [] := by
              dsimp [s5, s4, s3, s2]
              rw [sbUpd_val_ne _ _ (Ne.symm hIC), sbUpd_val_ne _ _ (Ne.symm hIC),
                sbUpd_val_ne _ _ (Ne.symm hTC), sbUpd_val_ne _ _ (Ne.symm hIC), hCa]
            have hs5_S : s5 rScr = [] := by
              dsimp [s5, s4, s3, s2]
              rw [sbUpd_val_ne _ _ (Ne.symm hIS), sbUpd_val_ne _ _ (Ne.symm hIS),
                sbUpd_val_ne _ _ (Ne.symm hTS), sbUpd_val_ne _ _ (Ne.symm hIS), hSa]
            have hstep : SB stepLoop sa 1 s5 stepK := by
              have hrb : SB readBit sa 0 s5
                  (C0 * ((st rArg).length + (i + 1) + 2) ^ D0 + 6) :=
                sb_weaken (sb_seq1 ep2 (sb_seq1 ebit2 (sb_seq1 epop2 (sb_seq1 ep3 (sb_ret 0 s5)))))
                  (by omega)
              have hcost := hStepC i (by omega)
              exact sb_weaken (sb_seq1 ep (sb_seq2_0 ec (sb_seq1 epop (sb_seq1 hrb (sb_ret 1 s5)))))
                (by dsimp only [stepK, m] at hcost ⊢; omega)
            have e_rec := ih (i + 1) s5 (by omega) hs5_0 hs5_A hs5_O hs5_I hs5_T hs5_C hs5_S
            have heq_f : sbUpd (sbUpd s5 rIdx []) rTmp w.reverse =
                sbUpd (sbUpd sa rIdx []) rTmp w.reverse := by
              funext r
              by_cases hr1 : r = rIdx <;> by_cases hr2 : r = rTmp
              · exfalso; exact hIT (by rw [← hr1, hr2])
              · subst hr1; simp [sbUpd, Fin.ne_of_val_ne hIT]
              · subst hr2; simp [sbUpd]
              · simp [s5, s4, s3, s2, sbUpd, hr1, hr2]
            rw [heq_f] at e_rec
            have hmul : stepK + ((rem + 1) * stepK + 2) = (rem + 1 + 1) * stepK + 2 := by ring
            exact sb_weaken (sb_loop_step hstep e_rec) (by omega)
      have e_lp := hloop w.length 0 st (Nat.zero_add w.length) h0 rfl hOut hIdx
        (by simp [hTmp]) hCall0 hScr0
      let sEnd := sbUpd (sbUpd st rIdx []) rTmp w.reverse
      have e_rev := sb_revInto (Fin.ne_of_val_ne (Ne.symm hOT)) sEnd
      have hsEnd_eq : sbUpd (sbUpd sEnd rTmp []) rOut ((sEnd rTmp).reverse ++ sEnd rOut) =
          sbUpd st rOut w := by
        funext r
        by_cases hr1 : r = rOut
        · subst hr1; simp [sEnd, sbUpd, hOut, Fin.ne_of_val_ne (Ne.symm hOT)]
        · by_cases hr2 : r = rTmp
          · subst hr2; simp [sEnd, sbUpd, hTmp, Fin.ne_of_val_ne (Ne.symm hOT)]
          · by_cases hr3 : r = rIdx
            · subst hr3; simp [sEnd, sbUpd, hIdx, Fin.ne_of_val_ne hIT,
                Fin.ne_of_val_ne (Ne.symm hOI)]
            · simp [sEnd, sbUpd, hr1, hr2, hr3]
      rw [hsEnd_eq] at e_rev
      have hsEnd_len : (sEnd rTmp).length = w.length := by simp [sEnd]
      have htot_cost : C0 * ((st rArg).length + 0 + 2) ^ D0 +
          ((w.length + 1) * stepK + 2 + (3 * w.length + 2 + 1)) ≤ C_tot * m ^ D_tot := by
        have hmD : 1 ≤ m ^ D_tot := Nat.one_le_pow _ _ hm1
        have hw1 : w.length + 1 ≤ (cOut + 1) * m ^ kOut := by
          have : 1 ≤ m ^ kOut := Nat.one_le_pow _ _ hm1
          have hadd : (cOut + 1) * m ^ kOut = cOut * m ^ kOut + m ^ kOut := by ring
          omega
        have hkD : kOut + max kOut 1 * max D0 1 ≤ D_tot := by
          dsimp [D_tot]; exact le_trans (by omega) (le_max_left _ _)
        have hpow_tot : m ^ kOut * m ^ (max kOut 1 * max D0 1) ≤ m ^ D_tot := by
          rw [← Nat.pow_add]
          exact Nat.pow_le_pow_right hm1 hkD
        have hpow_D0 : m ^ D0 ≤ m ^ D_tot := by
          apply Nat.pow_le_pow_right hm1
          dsimp [D_tot]
          exact le_trans (le_trans (le_max_left D0 1) (by omega : max D0 1 ≤ kOut + max D0 1 + 1))
            (le_max_right _ _)
        have hprod : (w.length + 1) * stepK ≤
            (cOut + 1) * (2 * C0 * (cOut + 3) ^ D0 + 2 * cOut + 30) * m ^ D_tot := by
          calc (w.length + 1) * stepK ≤
                ((cOut + 1) * m ^ kOut) *
                  ((2 * C0 * (cOut + 3) ^ D0 + 2 * cOut + 30) * m ^ (max kOut 1 * max D0 1)) :=
                  Nat.mul_le_mul hw1 (le_refl _)
            _ = (cOut + 1) * (2 * C0 * (cOut + 3) ^ D0 + 2 * cOut + 30) *
                  (m ^ kOut * m ^ (max kOut 1 * max D0 1)) := by ring
            _ ≤ (cOut + 1) * (2 * C0 * (cOut + 3) ^ D0 + 2 * cOut + 30) * m ^ D_tot :=
                  Nat.mul_le_mul_left _ hpow_tot
        have h0c : C0 * ((st rArg).length + 0 + 2) ^ D0 ≤ C0 * m ^ D_tot :=
          Nat.mul_le_mul_left C0 (by simpa [m] using hpow_D0)
        have h3w : 3 * w.length + 6 ≤ 6 * (cOut + 1) * m ^ D_tot := by
          have hk0 : m ^ kOut ≤ m ^ D_tot := Nat.pow_le_pow_right hm1 (by dsimp [D_tot]; omega)
          have hw' : w.length ≤ cOut * m ^ D_tot := le_trans hwbd2 (Nat.mul_le_mul_left cOut hk0)
          calc 3 * w.length + 6
              ≤ 3 * (cOut * m ^ D_tot) + 6 * 1 := by omega
            _ ≤ 6 * (cOut * m ^ D_tot) + 6 * m ^ D_tot :=
                Nat.add_le_add (by omega) (Nat.mul_le_mul_left 6 hmD)
            _ = 6 * (cOut + 1) * m ^ D_tot := by ring
        have hsum_c : (cOut + 1) * (2 * C0 * (cOut + 3) ^ D0 + 2 * cOut + 30) + C0 + 6 * (cOut + 1) ≤
            C_tot := by
          have h1 : 1 ≤ (cOut + 3) ^ D0 := Nat.one_le_pow _ _ (by omega)
          have hC0' : C0 ≤ 2 * C0 * (cOut + 3) ^ D0 := by
            have := Nat.mul_le_mul_left (2 * C0) h1; omega
          have hmul : (cOut + 2) * (2 * C0 * (cOut + 3) ^ D0 + 2 * cOut + 30) =
              (cOut + 1) * (2 * C0 * (cOut + 3) ^ D0 + 2 * cOut + 30) +
                2 * C0 * (cOut + 3) ^ D0 + 2 * cOut + 30 := by ring
          dsimp [C_tot]; omega
        have htot_m : C0 * ((st rArg).length + 0 + 2) ^ D0 +
            ((w.length + 1) * stepK + 2 + (3 * w.length + 2 + 1)) ≤
            ((cOut + 1) * (2 * C0 * (cOut + 3) ^ D0 + 2 * cOut + 30) + C0 + 6 * (cOut + 1)) *
              m ^ D_tot := by
          have hadd : ((cOut + 1) * (2 * C0 * (cOut + 3) ^ D0 + 2 * cOut + 30) + C0 +
              6 * (cOut + 1)) * m ^ D_tot =
              (cOut + 1) * (2 * C0 * (cOut + 3) ^ D0 + 2 * cOut + 30) * m ^ D_tot +
                C0 * m ^ D_tot + 6 * (cOut + 1) * m ^ D_tot := by ring
          omega
        exact le_trans htot_m (Nat.mul_le_mul_right _ hsum_c)
      exact sb_weaken (sb_seq2_0 e0 (sb_seq1 e_lp (sb_seq1 e_rev (sb_ret 0 _))))
        (by simpa [List.length_nil, hsEnd_len, m] using htot_cost)

/-! ### Reusable `StackBlock` Combinators, `appendEncWordList`, and Length Bounds -/

private lemma sbUpd2_lt12 {k : Nat} {st : SBState k}
    (h0 : ∀ r : Fin k, r.val < 12 → st r = []) {a b : Fin k}
    (ha : 12 ≤ a.val) (hb : 12 ≤ b.val) (wa wb : Word) :
    ∀ r : Fin k, r.val < 12 → sbUpd (sbUpd st a wa) b wb r = [] := fun r hr => by
  simp [sbUpd, Fin.ne_of_val_ne (by omega : r.val ≠ a.val),
    Fin.ne_of_val_ne (by omega : r.val ≠ b.val), h0 r hr]

private lemma sbUpd3_lt12 {k : Nat} {st : SBState k}
    (h0 : ∀ r : Fin k, r.val < 12 → st r = []) {a b c : Fin k}
    (ha : 12 ≤ a.val) (hb : 12 ≤ b.val) (hc : 12 ≤ c.val) (wa wb wc : Word) :
    ∀ r : Fin k, r.val < 12 → sbUpd (sbUpd (sbUpd st a wa) b wb) c wc r = [] := fun r hr => by
  simp [sbUpd, Fin.ne_of_val_ne (by omega : r.val ≠ a.val),
    Fin.ne_of_val_ne (by omega : r.val ≠ b.val),
    Fin.ne_of_val_ne (by omega : r.val ≠ c.val), h0 r hr]

private def sbIsNil (k : Nat) (r : Fin k) : StackBlock k 2 :=
  sbIfPop r (sbRet 0) (sbSeq1 (.push r false) (sbRet 1)) (sbSeq1 (.push r true) (sbRet 1))

private lemma sb_isNil {k : Nat} (r : Fin k) (st : SBState k) :
    SB (sbIsNil k r) st (if st r == [] then 0 else 1) st 3 := by
  cases h : st r with
  | nil => simpa [sbIsNil, h] using sb_weaken (sb_ifPop_empty h (sb_ret (0 : Fin 2) st)) (by omega)
  | cons b tl =>
      have heq : sbUpd (sbUpd st r tl) r (b :: tl) = st := by
        funext i; by_cases hi : i = r <;> simp [sbUpd, hi, h]
      cases b
      · have hp := sb_push r false (sbUpd st r tl)
        rw [sbUpd_self, heq] at hp
        simpa [sbIsNil, h] using sb_ifPop_false h (sb_seq1 hp (sb_ret (1 : Fin 2) st))
      · have hp := sb_push r true (sbUpd st r tl)
        rw [sbUpd_self, heq] at hp
        simpa [sbIsNil, h] using sb_ifPop_true h (sb_seq1 hp (sb_ret (1 : Fin 2) st))

private def sbEqSingleton (k : Nat) (r : Fin k) (b : Bool) : StackBlock k 2 :=
  let pushBack : StackBlock k 2 := sbSeq1 (.push r b) (sbRet (0 : Fin 2))
  sbIfPop r (sbRet (1 : Fin 2))
    (if b then sbSeq1 (.push r false) (sbRet (1 : Fin 2))
     else sbIfPop r pushBack
       (sbSeq1 (.push r false) (sbSeq1 (.push r false) (sbRet (1 : Fin 2))))
       (sbSeq1 (.push r true) (sbSeq1 (.push r false) (sbRet (1 : Fin 2)))))
    (if !b then sbSeq1 (.push r true) (sbRet (1 : Fin 2))
     else sbIfPop r pushBack
       (sbSeq1 (.push r false) (sbSeq1 (.push r true) (sbRet (1 : Fin 2))))
       (sbSeq1 (.push r true) (sbSeq1 (.push r true) (sbRet (1 : Fin 2)))))

private lemma sb_eqSingleton {k : Nat} (r : Fin k) (b : Bool) (st : SBState k) :
    SB (sbEqSingleton k r b) st (if st r == [b] then 0 else 1) st 5 := by
  cases h : st r with
  | nil =>
      simpa [sbEqSingleton, h] using sb_weaken (b₂ := 5) (sb_ifPop_empty h (sb_ret (1 : Fin 2) st)) (by omega)
  | cons c tl =>
      have hback : sbUpd (sbUpd st r tl) r (c :: tl) = st := by
        funext i; by_cases hi : i = r <;> simp [sbUpd, hi, h]
      cases b <;> cases c
      · cases tl with
        | nil =>
            have hp := sb_push r false (sbUpd st r [])
            rw [sbUpd_self] at hp
            have hfin : sbUpd (sbUpd st r []) r [false] = st := hback
            rw [hfin] at hp
            have res : SB (sbEqSingleton k r false) st 0 st 5 :=
              sb_weaken (b₂ := 5)
                (sb_ifPop_false h (sb_ifPop_empty (sbUpd_self st r []) (sb_seq1 hp (sb_ret (0 : Fin 2) st))))
                (by omega)
            simpa [h] using res
        | cons d ts =>
            let s1 := sbUpd st r (d :: ts)
            have hs1_r : s1 r = d :: ts := sbUpd_self st r (d :: ts)
            let s2 := sbUpd s1 r ts
            have hs2_r : s2 r = ts := sbUpd_self s1 r ts
            have hp1 := sb_push r d s2
            rw [hs2_r] at hp1
            have hs1_back : sbUpd s2 r (d :: ts) = s1 := by
              funext i; by_cases hi : i = r <;> simp [s2, s1, sbUpd, hi]
            rw [hs1_back] at hp1
            have hp2 := sb_push r false s1
            rw [hs1_r] at hp2
            have hs_back : sbUpd s1 r (false :: d :: ts) = st := by
              funext i; by_cases hi : i = r <;> simp [s1, sbUpd, hi, h]
            rw [hs_back] at hp2
            cases d
            · have res : SB (sbEqSingleton k r false) st 1 st 5 :=
                sb_weaken (b₂ := 5)
                  (sb_ifPop_false h (sb_ifPop_false hs1_r
                    (sb_seq1 hp1 (sb_seq1 hp2 (sb_ret (1 : Fin 2) st))))) (by omega)
              simpa [h] using res
            · have res : SB (sbEqSingleton k r false) st 1 st 5 :=
                sb_weaken (b₂ := 5)
                  (sb_ifPop_false h (sb_ifPop_true hs1_r
                    (sb_seq1 hp1 (sb_seq1 hp2 (sb_ret (1 : Fin 2) st))))) (by omega)
              simpa [h] using res
      · have hp := sb_push r true (sbUpd st r tl)
        rw [sbUpd_self, hback] at hp
        have res : SB (sbEqSingleton k r false) st 1 st 5 :=
          sb_weaken (b₂ := 5) (sb_ifPop_true h (sb_seq1 hp (sb_ret (1 : Fin 2) st))) (by omega)
        simpa [h] using res
      · have hp := sb_push r false (sbUpd st r tl)
        rw [sbUpd_self, hback] at hp
        have res : SB (sbEqSingleton k r true) st 1 st 5 :=
          sb_weaken (b₂ := 5) (sb_ifPop_false h (sb_seq1 hp (sb_ret (1 : Fin 2) st))) (by omega)
        simpa [h] using res
      · cases tl with
        | nil =>
            have hp := sb_push r true (sbUpd st r [])
            rw [sbUpd_self] at hp
            have hfin : sbUpd (sbUpd st r []) r [true] = st := hback
            rw [hfin] at hp
            have res : SB (sbEqSingleton k r true) st 0 st 5 :=
              sb_weaken (b₂ := 5)
                (sb_ifPop_true h (sb_ifPop_empty (sbUpd_self st r []) (sb_seq1 hp (sb_ret (0 : Fin 2) st))))
                (by omega)
            simpa [h] using res
        | cons d ts =>
            let s1 := sbUpd st r (d :: ts)
            have hs1_r : s1 r = d :: ts := sbUpd_self st r (d :: ts)
            let s2 := sbUpd s1 r ts
            have hs2_r : s2 r = ts := sbUpd_self s1 r ts
            have hp1 := sb_push r d s2
            rw [hs2_r] at hp1
            have hs1_back : sbUpd s2 r (d :: ts) = s1 := by
              funext i; by_cases hi : i = r <;> simp [s2, s1, sbUpd, hi]
            rw [hs1_back] at hp1
            have hp2 := sb_push r true s1
            rw [hs1_r] at hp2
            have hs_back : sbUpd s1 r (true :: d :: ts) = st := by
              funext i; by_cases hi : i = r <;> simp [s1, sbUpd, hi, h]
            rw [hs_back] at hp2
            cases d
            · have res : SB (sbEqSingleton k r true) st 1 st 5 :=
                sb_weaken (b₂ := 5)
                  (sb_ifPop_true h (sb_ifPop_false hs1_r
                    (sb_seq1 hp1 (sb_seq1 hp2 (sb_ret (1 : Fin 2) st))))) (by omega)
              simpa [h] using res
            · have res : SB (sbEqSingleton k r true) st 1 st 5 :=
                sb_weaken (b₂ := 5)
                  (sb_ifPop_true h (sb_ifPop_true hs1_r
                    (sb_seq1 hp1 (sb_seq1 hp2 (sb_ret (1 : Fin 2) st))))) (by omega)
              simpa [h] using res

private lemma appendEncWordList_length_le :
    ∀ (nLen : Nat) (d s : Word), d.length ≤ nLen →
      (appendEncWordList d s).length ≤ d.length + s.length := by
  intro nLen
  induction nLen with
  | zero =>
      intro d s hd
      have hnil : d = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      rw [appendEncWordList_of_none (by simp [unpackPairProof, SATCertificate.parseUnary])]
      simp
  | succ nLen ih =>
      intro d s hd
      cases hu : unpackPairProof d with
      | none =>
          rw [appendEncWordList_of_none (by simp [hu])]
          omega
      | some pr =>
          rcases pr with ⟨h, t⟩
          have heq := unpackPairProof_eq_pair' hu
          have htl : t.length ≤ nLen := by rw [heq, pairPacket_length] at hd; omega
          have hrec := ih t s htl
          rw [appendEncWordList_of_some hu, pairPacket_length, heq, pairPacket_length]
          omega

private def appendEncWordListFn (arg : Word) : Option Word :=
  match unpackPairProof arg with
  | some (d, s) => some (appendEncWordList d s)
  | none => none

private def revAppendEncWordList : Word → Word → Word
  | rev, s =>
      if h : (unpackPairProof rev).isSome then
        let pr := (unpackPairProof rev).get h
        have _hlt : pr.2.length < rev.length := by
          have heq := unpackPairProof_eq_pair' (Option.eq_some_iff_get_eq.mpr ⟨h, rfl⟩)
          change rev = pairPacket pr.1 pr.2 at heq
          rw [heq, pairPacket_length]; omega
        revAppendEncWordList pr.2 (pairPacket pr.1 s)
      else s
termination_by rev => rev.length

private lemma revAppendEncWordList_of_none {rev s : Word} (hnone : unpackPairProof rev = none) :
    revAppendEncWordList rev s = s := by
  rw [revAppendEncWordList]; simp [hnone]

private lemma revAppendEncWordList_of_some {rev hd tl s : Word}
    (hsome : unpackPairProof rev = some (hd, tl)) :
    revAppendEncWordList rev s = revAppendEncWordList tl (pairPacket hd s) := by
  rw [revAppendEncWordList]
  have his : (unpackPairProof rev).isSome = true := by simp [hsome]
  simp only [his, ↓reduceDIte]
  have hget : (unpackPairProof rev).get his = (hd, tl) := (Option.eq_some_iff_get_eq.mp hsome).2
  rw [hget]

private abbrev arArg : Fin 21 := ⟨12, by omega⟩
private abbrev arOut : Fin 21 := ⟨13, by omega⟩
private abbrev arD   : Fin 21 := ⟨14, by omega⟩
private abbrev arS   : Fin 21 := ⟨15, by omega⟩
private abbrev arRev : Fin 21 := ⟨16, by omega⟩
private abbrev arHd  : Fin 21 := ⟨17, by omega⟩
private abbrev arTl  : Fin 21 := ⟨18, by omega⟩
private abbrev arScr : Fin 21 := ⟨19, by omega⟩
private abbrev arTmp : Fin 21 := ⟨20, by omega⟩

private def appendRevStep : StackBlock 21 2 :=
  sbSeq2 (sbUnpackPairTotal 21 arD arHd arTl arScr)
    (sbSeq1 (sbPackPair 21 arHd arRev arTmp arScr)
      (sbSeq1 (sbClear 21 arHd)
        (sbSeq1 (sbClear 21 arRev)
          (sbSeq1 (sbMoveWord 21 arTmp arRev arScr)
            (sbSeq1 (sbMoveWord 21 arTl arD arScr) (sbRet 1))))))
    (sbRet 0)

private def appendBuildStep : StackBlock 21 2 :=
  sbSeq2 (sbUnpackPairTotal 21 arRev arHd arTl arScr)
    (sbSeq1 (sbPackPair 21 arHd arS arTmp arScr)
      (sbSeq1 (sbClear 21 arHd)
        (sbSeq1 (sbClear 21 arS)
          (sbSeq1 (sbMoveWord 21 arTmp arS arScr)
            (sbSeq1 (sbMoveWord 21 arTl arRev arScr) (sbRet 1))))))
    (sbRet 0)

private def appendEncWordListSB : StackBlock 21 2 :=
  sbSeq2 (sbUnpackPairTotal 21 arArg arD arS arScr)
    (sbSeq1 (.loop appendRevStep)
      (sbSeq1 (.loop appendBuildStep)
        (sbSeq1 (sbMoveWord 21 arS arOut arScr) (sbRet 0))))
    (sbRet 1)

private lemma appendEncWordList_revLoop (arg s : Word) :
    ∀ (nLen : Nat) (dC revC : Word) (sa : SBState 21),
      dC.length ≤ nLen → dC.length + revC.length ≤ arg.length →
      sa arD = dC → sa arRev = revC → sa arS = s → sa arOut = [] →
      sa arHd = [] → sa arTl = [] → sa arScr = [] → sa arTmp = [] →
      ∃ revEnd, ∃ sf,
        (∀ s0, revAppendEncWordList revC (appendEncWordList dC s0) =
          revAppendEncWordList revEnd s0) ∧
        revEnd.length ≤ dC.length + revC.length ∧
        sf arD = [] ∧ sf arRev = revEnd ∧ sf arS = s ∧ sf arOut = [] ∧
        sf arHd = [] ∧ sf arTl = [] ∧ sf arScr = [] ∧ sf arTmp = [] ∧
        SB (.loop appendRevStep) sa 0 sf ((dC.length + 1) * (70 * (arg.length + 2)) + 2) := by
  intro nLen
  induction nLen with
  | zero =>
      intro dC revC sa hd hsum hD hR hS hO hH hT hSc hTm
      have hnil : dC = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      have hnone : unpackPairProof [] = none := by simp [unpackPairProof, SATCertificate.parseUnary]
      obtain ⟨sb1, eb1, _, hb1n⟩ := sb_unpackPairTotal (k := 21) (pkt := arD) (rU := arHd) (rV := arTl)
        (rScr := arScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        sa hH hT hSc
      rw [hD] at eb1 hb1n
      rw [hnone] at eb1
      rw [hb1n hnone] at eb1
      have heq_sa : sbUpd sa arD [] = sa := by
        funext r; by_cases hr : r = arD <;> simp [sbUpd, hr, hD]
      rw [heq_sa] at eb1
      refine ⟨revC, sa, fun s0 => by rw [appendEncWordList_of_none (by simp [hnone])],
        by simp, hD, hR, hS, hO, hH, hT, hSc, hTm, ?_⟩
      exact sb_weaken (sb_loop_exit (sb_seq2_1 eb1 (sb_ret (0 : Fin 2) sa))) (by
        simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, Nat.one_mul]; omega)
  | succ nLen ih =>
      intro dC revC sa hd hsum hD hR hS hO hH hT hSc hTm
      cases hud : unpackPairProof dC with
      | none =>
          obtain ⟨sb1, eb1, _, hb1n⟩ := sb_unpackPairTotal (k := 21) (pkt := arD) (rU := arHd)
            (rV := arTl) (rScr := arScr) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) sa hH hT hSc
          rw [hD] at eb1 hb1n
          rw [hud] at eb1
          rw [hb1n hud] at eb1
          refine ⟨revC, sbUpd sa arD [], fun s0 => by rw [appendEncWordList_of_none (by simp [hud])],
            by omega, by simp [sbUpd], by simp [sbUpd, hR], by simp [sbUpd, hS],
            by simp [sbUpd, hO], by simp [sbUpd, hH], by simp [sbUpd, hT],
            by simp [sbUpd, hSc], by simp [sbUpd, hTm], ?_⟩
          exact sb_weaken (sb_loop_exit (sb_seq2_1 eb1 (sb_ret (0 : Fin 2) _))) (by
            have h1 : 1 ≤ dC.length + 1 := by omega
            have hm := Nat.mul_le_mul_right (70 * (arg.length + 2)) h1
            rw [Nat.one_mul] at hm; omega)
      | some prd =>
          rcases prd with ⟨hdW, tl⟩
          have heqd := unpackPairProof_eq_pair' hud
          have hlt : tl.length ≤ nLen := by rw [heqd, pairPacket_length] at hd; omega
          obtain ⟨sb1, eb1, hb1s, _⟩ := sb_unpackPairTotal (k := 21) (pkt := arD) (rU := arHd)
            (rV := arTl) (rScr := arScr) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) sa hH hT hSc
          rw [hD] at eb1 hb1s
          rw [hud] at eb1
          rw [hb1s hdW tl hud] at eb1
          let s1a := sbUpd (sbUpd (sbUpd sa arD []) arHd hdW) arTl tl
          have ep := sb_packPair (k := 21) (u := arHd) (r_v := arRev) (out := arTmp) (scr := arScr)
            (by decide) (by decide) (by decide) (by decide) (by decide) s1a
            (by simp [s1a, sbUpd, hSc])
          rw [show s1a arHd = hdW by simp [s1a, sbUpd],
            show s1a arRev = revC by simp [s1a, sbUpd, hR],
            show s1a arTmp = [] by simp [s1a, sbUpd, hTm], List.append_nil] at ep
          let s2 := sbUpd s1a arTmp (pairProof hdW revC)
          have ec1 := sb_clear arHd s2
          let s3 := sbUpd s2 arHd []
          have ec2 := sb_clear arRev s3
          let s4 := sbUpd s3 arRev []
          have em1 := sb_moveWord (k := 21) (src := arTmp) (dst := arRev) (scr := arScr)
            (by decide) (by decide) (by decide) s4 (by simp [s4])
            (by simp [s4, s3, s2, s1a, sbUpd, hSc])
          let s5 := sbUpd (sbUpd s4 arTmp []) arRev (s4 arTmp)
          have em2 := sb_moveWord (k := 21) (src := arTl) (dst := arD) (scr := arScr)
            (by decide) (by decide) (by decide) s5 (by simp [s5, s4, s3, s2, s1a, sbUpd])
            (by simp [s5, s4, s3, s2, s1a, sbUpd, hSc])
          have hs6_eq : sbUpd (sbUpd s5 arTl []) arD (s5 arTl) =
              sbUpd (sbUpd sa arD tl) arRev (pairPacket hdW revC) := by
            funext r
            by_cases h1 : r = arD; · subst h1; simp [s5, s4, s3, s2, s1a, sbUpd]
            by_cases h2 : r = arRev; · subst h2; simp [s5, s4, s3, s2, s1a, sbUpd, pairPacket]
            by_cases h3 : r = arHd; · subst h3; simp [s5, s4, s3, s2, s1a, sbUpd, hH]
            by_cases h4 : r = arTl; · subst h4; simp [s5, sbUpd, hT]
            by_cases h5 : r = arTmp; · subst h5; simp [s5, s4, s3, s2, s1a, sbUpd, hTm]
            simp [s5, s4, s3, s2, s1a, sbUpd, h1, h2, h3, h4, h5]
          rw [hs6_eq] at em2
          have hsum' : tl.length + (pairPacket hdW revC).length ≤ arg.length := by
            rw [pairPacket_length]; rw [heqd, pairPacket_length] at hsum; omega
          obtain ⟨revEnd, sf, hrevEq, hrevLen, hfD, hfR, hfS, hfO, hfH, hfT, hfSc, hfTm, hrec⟩ :=
            ih tl (pairPacket hdW revC) (sbUpd (sbUpd sa arD tl) arRev (pairPacket hdW revC))
              hlt hsum' (by simp [sbUpd]) (by simp [sbUpd]) (by simp [sbUpd, hS])
              (by simp [sbUpd, hO]) (by simp [sbUpd, hH]) (by simp [sbUpd, hT])
              (by simp [sbUpd, hSc]) (by simp [sbUpd, hTm])
          have hstep_le : 20 * dC.length + 30 + (14 * hdW.length + 7 * revC.length + 20 +
              (2 * hdW.length + 2 + (2 * revC.length + 2 +
                (6 * (2 * hdW.length + revC.length + 1) + 4 + (6 * tl.length + 4 + 1))))) ≤
              (dC.length - tl.length) * (70 * (arg.length + 2)) := by
            have hdl : dC.length = 2 * hdW.length + tl.length + 1 := by rw [heqd, pairPacket_length]
            have hsub : dC.length - tl.length = 2 * hdW.length + 1 := by omega
            have hmul : (dC.length - tl.length) * (70 * (arg.length + 2)) =
                (2 * hdW.length + 1) * (70 * (arg.length + 2)) := by rw [hsub]
            have h70 : (2 * hdW.length + 1) * (70 * (arg.length + 2)) ≥ 70 * (arg.length + 2) := by
              have := Nat.mul_le_mul_right (70 * (arg.length + 2)) (show 1 ≤ 2 * hdW.length + 1 by omega)
              omega
            have hd_le : dC.length ≤ arg.length := by omega
            have hrev_le : revC.length ≤ arg.length := by omega
            have hhd_le : hdW.length ≤ arg.length := by omega
            have htl_le : tl.length ≤ arg.length := by omega
            omega
          have hs4_tmp : (s4 arTmp).length = 2 * hdW.length + revC.length + 1 := by
            simp [s4, s3, s2, sbUpd, pairProof_length]
          have hs5_tl : (s5 arTl).length = tl.length := by simp [s5, s4, s3, s2, s1a, sbUpd]
          have hstep : SB appendRevStep sa 1 (sbUpd (sbUpd sa arD tl) arRev (pairPacket hdW revC))
              ((dC.length - tl.length) * (70 * (arg.length + 2))) := by
            refine sb_weaken (sb_seq2_0 eb1 (sb_seq1 ep (sb_seq1 ec1
              (sb_seq1 ec2 (sb_seq1 em1 (sb_seq1 em2 (sb_ret 1 _))))))) ?_
            simp only [hs4_tmp, hs5_tl,
              show (s2 arHd).length = hdW.length by simp [s2, s1a, sbUpd],
              show (s3 arRev).length = revC.length by simp [s3, s2, s1a, sbUpd, hR]]
            omega
          have heq_step : (dC.length - tl.length) * (70 * (arg.length + 2)) +
              ((tl.length + 1) * (70 * (arg.length + 2)) + 2) =
              (dC.length + 1) * (70 * (arg.length + 2)) + 2 := by
            have htl_le_d : tl.length ≤ dC.length := by rw [heqd, pairPacket_length]; omega
            rw [← Nat.add_assoc, ← Nat.add_mul]
            have hsub : dC.length - tl.length + (tl.length + 1) = dC.length + 1 := by omega
            rw [hsub]
          refine ⟨revEnd, sf, fun s0 => ?_,
            le_trans hrevLen (by rw [heqd, pairPacket_length, pairPacket_length]; omega),
            hfD, hfR, hfS, hfO, hfH, hfT, hfSc, hfTm,
            sb_weaken (sb_loop_step hstep hrec) (by rw [heq_step])⟩
          rw [appendEncWordList_of_some hud]
          rw [← revAppendEncWordList_of_some (unpackPairProof_pairProof hdW revC)]
          exact hrevEq s0

private lemma appendEncWordList_buildLoop (arg : Word) :
    ∀ (nLen : Nat) (revC sCur : Word) (sa : SBState 21),
      revC.length ≤ nLen → revC.length + sCur.length ≤ arg.length →
      sa arRev = revC → sa arS = sCur → sa arOut = [] →
      sa arHd = [] → sa arTl = [] → sa arScr = [] → sa arTmp = [] →
      ∃ sf, sf arS = revAppendEncWordList revC sCur ∧ sf arOut = [] ∧ sf arScr = [] ∧
        SB (.loop appendBuildStep) sa 0 sf ((revC.length + 1) * (70 * (arg.length + 2)) + 2) := by
  intro nLen
  induction nLen with
  | zero =>
      intro revC sCur sa hr hsum hR hS hO hH hT hSc hTm
      have hnil : revC = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      have hnone : unpackPairProof [] = none := by simp [unpackPairProof, SATCertificate.parseUnary]
      obtain ⟨sb1, eb1, _, hb1n⟩ := sb_unpackPairTotal (k := 21) (pkt := arRev) (rU := arHd) (rV := arTl)
        (rScr := arScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        sa hH hT hSc
      rw [hR] at eb1 hb1n
      rw [hnone] at eb1
      rw [hb1n hnone] at eb1
      have heq_sa : sbUpd sa arRev [] = sa := by
        funext r; by_cases hr : r = arRev <;> simp [sbUpd, hr, hR]
      rw [heq_sa] at eb1
      refine ⟨sa, by rw [hS, revAppendEncWordList_of_none hnone], hO, hSc, ?_⟩
      exact sb_weaken (sb_loop_exit (sb_seq2_1 eb1 (sb_ret (0 : Fin 2) sa))) (by
        simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, Nat.one_mul]; omega)
  | succ nLen ih =>
      intro revC sCur sa hr hsum hR hS hO hH hT hSc hTm
      cases hur : unpackPairProof revC with
      | none =>
          obtain ⟨sb1, eb1, _, hb1n⟩ := sb_unpackPairTotal (k := 21) (pkt := arRev) (rU := arHd)
            (rV := arTl) (rScr := arScr) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) sa hH hT hSc
          rw [hR] at eb1 hb1n
          rw [hur] at eb1
          rw [hb1n hur] at eb1
          refine ⟨sbUpd sa arRev [],
            by simp [sbUpd, hS, revAppendEncWordList_of_none hur],
            by simp [sbUpd, hO], by simp [sbUpd, hSc], ?_⟩
          exact sb_weaken (sb_loop_exit (sb_seq2_1 eb1 (sb_ret (0 : Fin 2) _))) (by
            have h1 : 1 ≤ revC.length + 1 := by omega
            have hm := Nat.mul_le_mul_right (70 * (arg.length + 2)) h1
            rw [Nat.one_mul] at hm; omega)
      | some prr =>
          rcases prr with ⟨hd, tl⟩
          have heqr := unpackPairProof_eq_pair' hur
          have hlt : tl.length ≤ nLen := by rw [heqr, pairPacket_length] at hr; omega
          obtain ⟨sb1, eb1, hb1s, _⟩ := sb_unpackPairTotal (k := 21) (pkt := arRev) (rU := arHd)
            (rV := arTl) (rScr := arScr) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) sa hH hT hSc
          rw [hR] at eb1 hb1s
          rw [hur] at eb1
          rw [hb1s hd tl hur] at eb1
          let s1a := sbUpd (sbUpd (sbUpd sa arRev []) arHd hd) arTl tl
          have ep := sb_packPair (k := 21) (u := arHd) (r_v := arS) (out := arTmp) (scr := arScr)
            (by decide) (by decide) (by decide) (by decide) (by decide) s1a
            (by simp [s1a, sbUpd, hSc])
          rw [show s1a arHd = hd by simp [s1a, sbUpd],
            show s1a arS = sCur by simp [s1a, sbUpd, hS],
            show s1a arTmp = [] by simp [s1a, sbUpd, hTm], List.append_nil] at ep
          let s2 := sbUpd s1a arTmp (pairProof hd sCur)
          have ec1 := sb_clear arHd s2
          let s3 := sbUpd s2 arHd []
          have ec2 := sb_clear arS s3
          let s4 := sbUpd s3 arS []
          have em1 := sb_moveWord (k := 21) (src := arTmp) (dst := arS) (scr := arScr)
            (by decide) (by decide) (by decide) s4 (by simp [s4])
            (by simp [s4, s3, s2, s1a, sbUpd, hSc])
          let s5 := sbUpd (sbUpd s4 arTmp []) arS (s4 arTmp)
          have em2 := sb_moveWord (k := 21) (src := arTl) (dst := arRev) (scr := arScr)
            (by decide) (by decide) (by decide) s5 (by simp [s5, s4, s3, s2, s1a, sbUpd])
            (by simp [s5, s4, s3, s2, s1a, sbUpd, hSc])
          have hs6_eq : sbUpd (sbUpd s5 arTl []) arRev (s5 arTl) =
              sbUpd (sbUpd sa arRev tl) arS (pairPacket hd sCur) := by
            funext r
            by_cases h1 : r = arRev; · subst h1; simp [s5, s4, s3, s2, s1a, sbUpd]
            by_cases h2 : r = arS; · subst h2; simp [s5, s4, s3, s2, s1a, sbUpd, pairPacket]
            by_cases h3 : r = arHd; · subst h3; simp [s5, s4, s3, s2, s1a, sbUpd, hH]
            by_cases h4 : r = arTl; · subst h4; simp [s5, sbUpd, hT]
            by_cases h5 : r = arTmp; · subst h5; simp [s5, s4, s3, s2, s1a, sbUpd, hTm]
            simp [s5, s4, s3, s2, s1a, sbUpd, h1, h2, h3, h4, h5]
          rw [hs6_eq] at em2
          have hsum' : tl.length + (pairPacket hd sCur).length ≤ arg.length := by
            rw [pairPacket_length]; rw [heqr, pairPacket_length] at hsum; omega
          obtain ⟨sf, hfS, hfO, hfSc, hrec⟩ :=
            ih tl (pairPacket hd sCur) (sbUpd (sbUpd sa arRev tl) arS (pairPacket hd sCur))
              hlt hsum' (by simp [sbUpd]) (by simp [sbUpd]) (by simp [sbUpd, hO])
              (by simp [sbUpd, hH]) (by simp [sbUpd, hT]) (by simp [sbUpd, hSc])
              (by simp [sbUpd, hTm])
          have hs4_tmp : (s4 arTmp).length = 2 * hd.length + sCur.length + 1 := by
            simp [s4, s3, s2, sbUpd, pairProof_length]
          have hs5_tl : (s5 arTl).length = tl.length := by simp [s5, s4, s3, s2, s1a, sbUpd]
          have hdl : revC.length = 2 * hd.length + tl.length + 1 := by rw [heqr, pairPacket_length]
          have hstep_le : 20 * revC.length + 30 + (14 * hd.length + 7 * sCur.length + 20 +
              (2 * hd.length + 2 + (2 * sCur.length + 2 +
                (6 * (2 * hd.length + sCur.length + 1) + 4 + (6 * tl.length + 4 + 1))))) ≤
              (revC.length - tl.length) * (70 * (arg.length + 2)) := by
            have hsub : revC.length - tl.length = 2 * hd.length + 1 := by omega
            have hmul : (revC.length - tl.length) * (70 * (arg.length + 2)) =
                (2 * hd.length + 1) * (70 * (arg.length + 2)) := by rw [hsub]
            have h70 : (2 * hd.length + 1) * (70 * (arg.length + 2)) ≥ 70 * (arg.length + 2) := by
              have := Nat.mul_le_mul_right (70 * (arg.length + 2)) (show 1 ≤ 2 * hd.length + 1 by omega)
              omega
            have hr_le : revC.length ≤ arg.length := by omega
            have hs_le : sCur.length ≤ arg.length := by omega
            have hhd_le : hd.length ≤ arg.length := by omega
            have htl_le : tl.length ≤ arg.length := by omega
            omega
          have hstep : SB appendBuildStep sa 1 (sbUpd (sbUpd sa arRev tl) arS (pairPacket hd sCur))
              ((revC.length - tl.length) * (70 * (arg.length + 2))) := by
            refine sb_weaken (sb_seq2_0 eb1 (sb_seq1 ep (sb_seq1 ec1
              (sb_seq1 ec2 (sb_seq1 em1 (sb_seq1 em2 (sb_ret 1 _))))))) ?_
            simp only [hs4_tmp, hs5_tl, show (s2 arHd).length = hd.length by simp [s2, s1a, sbUpd],
              show (s3 arS).length = sCur.length by simp [s3, s2, s1a, sbUpd, hS]]
            omega
          have heq_step : (revC.length - tl.length) * (70 * (arg.length + 2)) +
              ((tl.length + 1) * (70 * (arg.length + 2)) + 2) =
              (revC.length + 1) * (70 * (arg.length + 2)) + 2 := by
            have htl_le_r : tl.length ≤ revC.length := by rw [heqr, pairPacket_length]; omega
            rw [← Nat.add_assoc, ← Nat.add_mul]
            have hsub : revC.length - tl.length + (tl.length + 1) = revC.length + 1 := by omega
            rw [hsub]
          refine ⟨sf, ?_, hfO, hfSc, sb_weaken (sb_loop_step hstep hrec) (by omega)⟩
          rw [revAppendEncWordList_of_some hur]
          exact hfS

private lemma compileAppendEncWordList :
    ∃ p c kB, IsWordOracleProg appendEncWordListFn p c kB 1 1 := by
  have hB : ∀ arg : Word, ∃ st',
      SB appendEncWordListSB (fun i : Fin 21 => if i.val = 12 then arg else [])
        (if (appendEncWordListFn arg).isSome then 0 else 1) st'
        (200 * (arg.length + 2) ^ 2) ∧
      (∀ w, appendEncWordListFn arg = some w → st' ⟨13, by omega⟩ = w) := by
    intro arg
    let st0 : SBState 21 := fun i => if i.val = 12 then arg else []
    obtain ⟨s1, e1, h1s, _⟩ := sb_unpackPairTotal (k := 21) (pkt := arArg) (rU := arD) (rV := arS)
      (rScr := arScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      st0 rfl rfl rfl
    change SB _ st0 _ s1 _ at e1
    cases hu : unpackPairProof arg with
    | none =>
        rw [show st0 arArg = arg from rfl, hu] at e1
        refine ⟨s1, ?_, fun w hw => by simp [appendEncWordListFn, hu] at hw⟩
        simpa [appendEncWordListSB, appendEncWordListFn, hu] using
          sb_weaken (sb_seq2_1 e1 (sb_ret (1 : Fin 2) s1)) (by
            have hlin : arg.length + 2 ≤ (arg.length + 2) ^ 2 := by
              simpa using Nat.pow_le_pow_right (show 1 ≤ arg.length + 2 by omega) (show 1 ≤ 2 by omega)
            omega)
    | some pr =>
        rcases pr with ⟨d, s⟩
        have heq_arg := unpackPairProof_eq_pair' hu
        have hlen_arg : d.length + s.length ≤ arg.length := by
          rw [heq_arg, pairPacket_length]; omega
        rw [show st0 arArg = arg from rfl, hu] at e1
        rw [h1s d s hu] at e1
        let sa0 := sbUpd (sbUpd (sbUpd st0 arArg []) arD d) arS s
        obtain ⟨revEnd, smid, hrevEq, hrevLen, _, hmR, hmS, hmO, hmH, hmT, hmSc, hmTm, el1⟩ :=
          appendEncWordList_revLoop arg s d.length d [] sa0 le_rfl (by simp; omega)
            (by simp [sa0, sbUpd]) (by simp [sa0, sbUpd, st0]) (by simp [sa0])
            (by simp [sa0, sbUpd, st0]) (by simp [sa0, sbUpd, st0])
            (by simp [sa0, sbUpd, st0]) (by simp [sa0, sbUpd, st0]) (by simp [sa0, sbUpd, st0])
        have hrev_arg : revEnd.length ≤ d.length := by
          simp only [List.length_nil, Nat.add_zero] at hrevLen; exact hrevLen
        obtain ⟨sf, hfS, hfO, hfSc, el2⟩ :=
          appendEncWordList_buildLoop arg revEnd.length revEnd s smid le_rfl (by omega)
            hmR hmS hmO hmH hmT hmSc hmTm
        have emv := sb_moveWord (k := 21) (src := arS) (dst := arOut) (scr := arScr)
          (by decide) (by decide) (by decide) sf hfO hfSc
        have hres : sf arS = appendEncWordList d s := by
          have h0 := (hrevEq s).symm
          rw [revAppendEncWordList_of_none (rev := []) (by simp [unpackPairProof, SATCertificate.parseUnary])] at h0
          rw [hfS, h0]
        have hfS_len : (sf arS).length ≤ arg.length := by
          rw [hres]; exact le_trans (appendEncWordList_length_le d.length d s le_rfl) hlen_arg
        have hcost : 20 * arg.length + 30 +
            ((d.length + 1) * (70 * (arg.length + 2)) + 2 +
              ((revEnd.length + 1) * (70 * (arg.length + 2)) + 2 + (6 * (sf arS).length + 4 + 1))) ≤
            200 * (arg.length + 2) ^ 2 := by
          have h70 : (arg.length + 2) * (70 * (arg.length + 2)) = 70 * (arg.length + 2) ^ 2 := by ring
          have hd1 : d.length + 1 ≤ arg.length + 2 := by omega
          have hr1 : revEnd.length + 1 ≤ arg.length + 2 := by omega
          have h1 : (d.length + 1) * (70 * (arg.length + 2)) ≤ 70 * (arg.length + 2) ^ 2 := by
            have := Nat.mul_le_mul_right (70 * (arg.length + 2)) hd1; omega
          have h2 : (revEnd.length + 1) * (70 * (arg.length + 2)) ≤ 70 * (arg.length + 2) ^ 2 := by
            have := Nat.mul_le_mul_right (70 * (arg.length + 2)) hr1; omega
          have hlin : arg.length + 2 ≤ (arg.length + 2) ^ 2 := by
            simpa using Nat.pow_le_pow_right (show 1 ≤ arg.length + 2 by omega) (show 1 ≤ 2 by omega)
          have hm_arg : arg.length ≤ (arg.length + 2) ^ 2 := le_trans (by omega) hlin
          have hm_s : (sf arS).length ≤ (arg.length + 2) ^ 2 := le_trans hfS_len hm_arg
          omega
        refine ⟨sbUpd (sbUpd sf arS []) arOut (sf arS), ?_, ?_⟩
        · simpa [appendEncWordListSB, appendEncWordListFn, hu] using
            sb_weaken (sb_seq2_0 e1 (sb_seq1 el1 (sb_seq1 el2 (sb_seq1 emv (sb_ret (0 : Fin 2) _))))) hcost
        · intro w hw
          simp only [appendEncWordListFn, hu, Option.some.injEq] at hw
          subst hw
          change sbUpd (sbUpd sf arS []) arOut (sf arS) arOut = appendEncWordList d s
          rw [sbUpd_self]; exact hres
  exact compileWordFn 6 appendEncWordListFn appendEncWordListSB 200 2 1 1 hB (fun arg w hw => by
    simp only [appendEncWordListFn] at hw
    cases hu : unpackPairProof arg with
    | none => simp [hu] at hw
    | some pr =>
        rcases pr with ⟨d, s⟩
        simp only [hu, Option.some.injEq] at hw
        subst hw
        have heq := unpackPairProof_eq_pair' hu
        have hbd := appendEncWordList_length_le d.length d s le_rfl
        have : d.length + s.length ≤ arg.length := by rw [heq, pairPacket_length]; omega
        have : (arg.length + 1) ^ 1 = arg.length + 1 := Nat.pow_one _
        omega)

/-- Recursive zip-append over encoded tower witness lists `encTowerS d` and `encTowerS s`. -/
def encZipAppend : Nat → Word → Word → Word
  | 0, _, _ => []
  | m + 1, dEnc, sEnc =>
      match unpackPairProof dEnc, unpackPairProof sEnc with
      | some (dHd, dTl), some (sHd, sTl) =>
          pairPacket (appendEncWordList dHd sHd) (encZipAppend m dTl sTl)
      | _, _ => []

/-- `encZipAppend` on two `encTowerS` encodings matches `List.zipWith appendEncWordList`. -/
theorem encZipAppend_encTowerS :
    ∀ (m : Nat) (d s : List Word), d.length = m → s.length = m →
      encZipAppend m (encTowerS d) (encTowerS s) =
        encTowerS (List.zipWith appendEncWordList d s)
  | 0, [], [], _, _ => rfl
  | _ + 1, dh :: dt, sh :: st, hd, hs => by
      simp only [encZipAppend, encTowerS, unpackPairProof_pairProof, List.zipWith_cons_cons]
      congr 1
      exact encZipAppend_encTowerS _ dt st (by simpa using hd) (by simpa using hs)

private lemma encZipAppend_length_le :
    ∀ (m : Nat) (dEnc sEnc : Word),
      (encZipAppend m dEnc sEnc).length ≤ 2 * (dEnc.length + sEnc.length)
  | 0, _, _ => by simp [encZipAppend]
  | m + 1, dEnc, sEnc => by
      dsimp only [encZipAppend]
      cases hud : unpackPairProof dEnc with
      | none => simp
      | some prd =>
          rcases prd with ⟨dHd, dTl⟩
          cases hus : unpackPairProof sEnc with
          | none => simp
          | some prs =>
              rcases prs with ⟨sHd, sTl⟩
              have heqd := unpackPairProof_eq_pair' hud
              have heqs := unpackPairProof_eq_pair' hus
              have happ := appendEncWordList_length_le dHd.length dHd sHd le_rfl
              have hrec := encZipAppend_length_le m dTl sTl
              rw [pairPacket_length, heqd, heqs, pairPacket_length, pairPacket_length]
              omega

/-- Partial word function backing `encZipAppend` on paired tower witness encodings. -/
def zipAppendTowerFn (m : Nat) (arg : Word) : Option Word :=
  match unpackPairProof arg with
  | some (dEnc, sEnc) => some (encZipAppend m dEnc sEnc)
  | none => none

private abbrev zaArg   : Fin 26 := ⟨12, by omega⟩
private abbrev zaOut   : Fin 26 := ⟨13, by omega⟩
private abbrev zaDEnc  : Fin 26 := ⟨14, by omega⟩
private abbrev zaSEnc  : Fin 26 := ⟨15, by omega⟩
private abbrev zaDHd   : Fin 26 := ⟨16, by omega⟩
private abbrev zaDTl   : Fin 26 := ⟨17, by omega⟩
private abbrev zaSHd   : Fin 26 := ⟨18, by omega⟩
private abbrev zaSTl   : Fin 26 := ⟨19, by omega⟩
private abbrev zaHdOut : Fin 26 := ⟨20, by omega⟩
private abbrev zaTlOut : Fin 26 := ⟨21, by omega⟩
private abbrev zaCall  : Fin 26 := ⟨22, by omega⟩
private abbrev zaScr   : Fin 26 := ⟨23, by omega⟩
private abbrev zaIdx   : Fin 26 := ⟨24, by omega⟩
private abbrev zaTmp   : Fin 26 := ⟨25, by omega⟩

private lemma zipAppend_const_arith
    (argL dEncL sEncL dHdL dTlL sHdL sTlL appL zipL MD : Nat)
    (harg : argL ≤ MD)
    (hds : dEncL + sEncL ≤ argL)
    (hd : 2 * dHdL + dTlL + 1 = dEncL) (hs : 2 * sHdL + sTlL + 1 = sEncL)
    (ha : appL ≤ dHdL + sHdL) (hz : zipL ≤ 2 * (dTlL + sTlL)) :
    20 * argL + 30 + (20 * dEncL + 30 + (20 * sEncL + 30 +
      (14 * dHdL + 7 * sHdL + 20 + (2 * dHdL + 2 + (2 * sHdL + 2 +
        (2 * (2 * dHdL + sHdL + 1) + 2 + (14 * dTlL + 7 * sTlL + 20 +
          (2 * dTlL + 2 + (2 * sTlL + 2 +
            (2 * (2 * dTlL + sTlL + 1) + 2 +
              (14 * appL + 7 * zipL + 20 +
                (2 * appL + 2 + (2 * zipL + 2 + 1))))))))))))) ≤ 200 * MD := by
  omega

private lemma zipAppend_tot_arith
    (a b c d e f g h i k costA bdA costS bdS constSum bdConst : Nat)
    (hA : costA ≤ bdA) (hS : costS ≤ bdS)
    (hC : a + (b + (c + (d + (e + (f + (g + (h + (i + (k + constSum))))))))) ≤ bdConst) :
    a + (b + (c + (d + (e + (f + (costA + (g + (h + (i + (k + (costS + constSum))))))))))) ≤
      bdA + bdS + bdConst := by
  omega

private def zipAppendStepB
    (pApp : BinaryMachine.Program) (cApp kApp : Nat)
    (pSub : BinaryMachine.Program) (cSub kSub : Nat) : StackBlock 26 2 :=
  let callApp := sbCallWordFn 14 pApp cApp kApp zaArg zaHdOut zaIdx zaTmp zaCall zaScr
  let callSub := sbCallWordFn 14 pSub cSub kSub zaArg zaTlOut zaIdx zaTmp zaCall zaScr
  let failClean : StackBlock 26 2 :=
    sbSeq1 (sbClear 26 zaDEnc) (sbSeq1 (sbClear 26 zaSEnc) (sbSeq1 (sbClear 26 zaDHd)
      (sbSeq1 (sbClear 26 zaDTl) (sbRet 0))))
  sbSeq2 (sbUnpackPairTotal 26 zaArg zaDEnc zaSEnc zaScr)
    (sbSeq2 (sbUnpackPairTotal 26 zaDEnc zaDHd zaDTl zaScr)
      (sbSeq2 (sbUnpackPairTotal 26 zaSEnc zaSHd zaSTl zaScr)
        (sbSeq1 (sbPackPair 26 zaDHd zaSHd zaArg zaScr)
          (sbSeq1 (sbClear 26 zaDHd)
            (sbSeq1 (sbClear 26 zaSHd)
              (sbSeq2 callApp
                (sbSeq1 (sbClear 26 zaArg)
                  (sbSeq1 (sbPackPair 26 zaDTl zaSTl zaArg zaScr)
                    (sbSeq1 (sbClear 26 zaDTl)
                      (sbSeq1 (sbClear 26 zaSTl)
                        (sbSeq2 callSub
                          (sbSeq1 (sbClear 26 zaArg)
                            (sbSeq1 (sbPackPair 26 zaHdOut zaTlOut zaOut zaScr)
                              (sbSeq1 (sbClear 26 zaHdOut)
                                (sbSeq1 (sbClear 26 zaTlOut) (sbRet 0)))))
                          (sbSeq1 (sbClear 26 zaArg)
                            (sbSeq1 (sbClear 26 zaHdOut) (sbRet 1))))))))
                (sbSeq1 (sbClear 26 zaArg) (sbSeq1 (sbClear 26 zaDTl)
                  (sbSeq1 (sbClear 26 zaSTl) (sbRet 1))))))))
        failClean)
      (sbSeq1 (sbClear 26 zaSEnc) (sbRet 0)))
    (sbRet 1)

private lemma compileZipAppendTower_succ
    (pApp : BinaryMachine.Program) (cApp kApp : Nat)
    (hApp : IsWordOracleProg appendEncWordListFn pApp cApp kApp 1 1)
    (m : Nat) (pSub : BinaryMachine.Program) (cSub kSub cOutSub kOutSub : Nat)
    (hSub : IsWordOracleProg (zipAppendTowerFn m) pSub cSub kSub cOutSub kOutSub) :
    ∃ p c kB cOut kOut, IsWordOracleProg (zipAppendTowerFn (m + 1)) p c kB cOut kOut := by
  let B := zipAppendStepB pApp cApp kApp pSub cSub kSub
  have hCallA := sb_callWordFn 14 appendEncWordListFn pApp cApp kApp 1 1 hApp
    (rArg := zaArg) (rOut := zaHdOut) (rIdx := zaIdx) (rTmp := zaTmp) (rCall := zaCall) (rScr := zaScr)
    (by decide) (by decide) (by decide) (by decide)
  rcases hCallA with ⟨CA, DA, hCA⟩
  have hCallS := sb_callWordFn 14 (zipAppendTowerFn m) pSub cSub kSub cOutSub kOutSub hSub
    (rArg := zaArg) (rOut := zaTlOut) (rIdx := zaIdx) (rTmp := zaTmp) (rCall := zaCall) (rScr := zaScr)
    (by decide) (by decide) (by decide) (by decide)
  rcases hCallS with ⟨CS, DS, hCS⟩
  let Dtot := max DA DS + 2
  let Ctot := CA * 3 ^ DA + CS * 3 ^ DS + 200
  have hB : ∀ arg : Word, ∃ st',
      SB B (fun i : Fin 26 => if i.val = 12 then arg else [])
        (if (zipAppendTowerFn (m + 1) arg).isSome then 0 else 1) st'
        (Ctot * (arg.length + 2) ^ Dtot) ∧
      (∀ w, zipAppendTowerFn (m + 1) arg = some w → st' ⟨13, by omega⟩ = w) := by
    intro arg
    let M := arg.length + 2
    have hM1 : 1 ≤ M := by dsimp [M]; omega
    have hM_D : M ≤ M ^ Dtot := by
      simpa using Nat.pow_le_pow_right hM1 (show 1 ≤ Dtot by dsimp [Dtot]; omega)
    have h1_D : 1 ≤ M ^ Dtot := Nat.one_le_pow _ _ hM1
    have harg_D : arg.length ≤ M ^ Dtot := le_trans (by dsimp [M]; omega) hM_D
    let st0 : SBState 26 := fun i => if i.val = 12 then arg else []
    obtain ⟨s1, e1, h1s, _⟩ := sb_unpackPairTotal (k := 26) (pkt := zaArg) (rU := zaDEnc) (rV := zaSEnc)
      (rScr := zaScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      st0 rfl rfl rfl
    change SB _ st0 _ s1 _ at e1
    cases hu : unpackPairProof arg with
    | none =>
        rw [show st0 zaArg = arg from rfl, hu] at e1
        refine ⟨s1, ?_, fun w hw => by simp [zipAppendTowerFn, hu] at hw⟩
        have h20 : 20 * (st0 zaArg).length + 31 ≤ 200 * M ^ Dtot := by
          change 20 * arg.length + 31 ≤ 200 * M ^ Dtot
          omega
        have hc : 200 * M ^ Dtot ≤ Ctot * M ^ Dtot := Nat.mul_le_mul_right _ (by dsimp [Ctot]; omega)
        simpa [B, zipAppendStepB, zipAppendTowerFn, hu] using
          sb_weaken (sb_seq2_1 e1 (sb_ret (1 : Fin 2) s1)) (le_trans h20 hc)
    | some pr =>
        rcases pr with ⟨dEnc, sEnc⟩
        have heq_arg := unpackPairProof_eq_pair' hu
        have hlen_ds : dEnc.length + sEnc.length ≤ arg.length := by
          rw [heq_arg, pairPacket_length]; omega
        rw [show st0 zaArg = arg from rfl, hu] at e1
        rw [h1s dEnc sEnc hu] at e1
        let s1' := sbUpd (sbUpd (sbUpd st0 zaArg []) zaDEnc dEnc) zaSEnc sEnc
        obtain ⟨s2, e2, h2s, h2n⟩ := sb_unpackPairTotal (k := 26) (pkt := zaDEnc) (rU := zaDHd) (rV := zaDTl)
          (rScr := zaScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          s1' (by simp [s1', sbUpd, st0]) (by simp [s1', sbUpd, st0]) (by simp [s1', sbUpd, st0])
        rw [show s1' zaDEnc = dEnc by simp [s1', sbUpd]] at e2 h2s h2n
        cases hud : unpackPairProof dEnc with
        | none =>
            rw [hud] at e2
            rw [h2n hud] at e2
            let s2' := sbUpd s1' zaDEnc []
            have ecS := sb_clear zaSEnc s2'
            let s3 := sbUpd s2' zaSEnc []
            refine ⟨s3, ?_, ?_⟩
            · simpa [B, zipAppendStepB, zipAppendTowerFn, hu, encZipAppend, hud] using
                sb_weaken (sb_seq2_0 e1 (sb_seq2_1 e2 (sb_seq1 ecS (sb_ret (0 : Fin 2) s3)))) (by
                  have hs2'S : (s2' zaSEnc).length = sEnc.length := by simp [s2', s1', sbUpd]
                  have : 20 * arg.length + 30 + (20 * dEnc.length + 30 + (2 * (s2' zaSEnc).length + 2 + 1)) ≤
                      200 * M ^ Dtot := by
                    rw [hs2'S]; dsimp only [M] at harg_D h1_D ⊢; omega
                  have hc : 200 * M ^ Dtot ≤ Ctot * M ^ Dtot := Nat.mul_le_mul_right _ (by dsimp [Ctot]; omega)
                  dsimp only [M] at hc this; simpa [st0] using le_trans this hc)
            · intro w hw
              simp only [zipAppendTowerFn, hu, encZipAppend, hud, Option.some.injEq] at hw
              subst hw
              rw [show (⟨13, by omega⟩ : Fin 26) = zaOut from rfl]
              simp [s3, s2', s1', sbUpd, st0, zaOut, zaSEnc, zaDEnc, zaArg]
        | some prd =>
            rcases prd with ⟨dHd, dTl⟩
            have heqd := unpackPairProof_eq_pair' hud
            have hlen_d : 2 * dHd.length + dTl.length + 1 = dEnc.length := by
              rw [heqd, pairPacket_length]
            rw [hud] at e2
            rw [h2s dHd dTl hud] at e2
            let s2' := sbUpd (sbUpd (sbUpd s1' zaDEnc []) zaDHd dHd) zaDTl dTl
            obtain ⟨s3, e3, h3s, h3n⟩ := sb_unpackPairTotal (k := 26) (pkt := zaSEnc)
              (rU := zaSHd) (rV := zaSTl) (rScr := zaScr)
              (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s2'
              (by simp [s2', s1', sbUpd, st0]) (by simp [s2', s1', sbUpd, st0])
              (by simp [s2', s1', sbUpd, st0])
            rw [show s2' zaSEnc = sEnc by simp [s2', s1', sbUpd]] at e3 h3s h3n
            cases hus : unpackPairProof sEnc with
            | none =>
                rw [hus] at e3
                rw [h3n hus] at e3
                let s3' := sbUpd s2' zaSEnc []
                have ef1 := sb_clear zaDEnc s3'
                let f1 := sbUpd s3' zaDEnc []
                have ef2 := sb_clear zaSEnc f1
                let f2 := sbUpd f1 zaSEnc []
                have ef3 := sb_clear zaDHd f2
                let f3 := sbUpd f2 zaDHd []
                have ef4 := sb_clear zaDTl f3
                let f4 := sbUpd f3 zaDTl []
                refine ⟨f4, ?_, ?_⟩
                · simpa [B, zipAppendStepB, zipAppendTowerFn, hu, encZipAppend, hud, hus] using
                    sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_1 e3
                      (sb_seq1 ef1 (sb_seq1 ef2 (sb_seq1 ef3 (sb_seq1 ef4 (sb_ret (0 : Fin 2) f4)))))))) (by
                      have lf1 : (s3' zaDEnc).length = 0 := by simp [s3', s2', sbUpd]
                      have lf2 : (f1 zaSEnc).length = 0 := by simp [f1, s3', s2', sbUpd]
                      have lf3 : (f2 zaDHd).length = dHd.length := by simp [f2, f1, s3', s2', sbUpd]
                      have lf4 : (f3 zaDTl).length = dTl.length := by simp [f3, f2, f1, s3', s2', sbUpd]
                      have : 20 * arg.length + 30 + (20 * dEnc.length + 30 + (20 * sEnc.length + 30 +
                          (2 * (s3' zaDEnc).length + 2 + (2 * (f1 zaSEnc).length + 2 +
                            (2 * (f2 zaDHd).length + 2 + (2 * (f3 zaDTl).length + 2 + 1)))))) ≤
                          200 * M ^ Dtot := by
                        rw [lf1, lf2, lf3, lf4]; dsimp only [M] at harg_D h1_D ⊢; omega
                      have hc : 200 * M ^ Dtot ≤ Ctot * M ^ Dtot := Nat.mul_le_mul_right _ (by dsimp [Ctot]; omega)
                      dsimp only [M] at hc this; simpa [st0] using le_trans this hc)
                · intro w hw
                  simp only [zipAppendTowerFn, hu, encZipAppend, hud, hus, Option.some.injEq] at hw
                  subst hw
                  rw [show (⟨13, by omega⟩ : Fin 26) = zaOut from rfl]
                  simp [f4, f3, f2, f1, s3', s2', s1', sbUpd, st0, zaOut, zaDTl, zaDHd, zaSEnc, zaDEnc, zaArg]
            | some prs =>
                rcases prs with ⟨sHd, sTl⟩
                have heqs := unpackPairProof_eq_pair' hus
                have hlen_s : 2 * sHd.length + sTl.length + 1 = sEnc.length := by
                  rw [heqs, pairPacket_length]
                rw [hus] at e3
                rw [h3s sHd sTl hus] at e3
                let s3' := sbUpd (sbUpd (sbUpd s2' zaSEnc []) zaSHd sHd) zaSTl sTl
                have hs3'_eq : s3' =
                    fun r : Fin 26 =>
                      if r = zaSTl then sTl else if r = zaSHd then sHd else
                      if r = zaDTl then dTl else if r = zaDHd then dHd else [] := by
                  funext r
                  by_cases h1 : r = zaSTl; · subst h1; simp [s3']
                  by_cases h2 : r = zaSHd; · subst h2; simp [s3', sbUpd, h1]
                  by_cases h3 : r = zaSEnc; · subst h3; simp [s3', sbUpd, h1, h2]
                  by_cases h4 : r = zaDTl; · subst h4; simp [s3', s2', sbUpd, h1, h2, h3]
                  by_cases h5 : r = zaDHd; · subst h5; simp [s3', s2', sbUpd, h1, h2, h3, h4]
                  by_cases h6 : r = zaDEnc; · subst h6; simp [s3', s2', sbUpd, h1, h2, h3, h4, h5]
                  by_cases h7 : r = zaArg; · subst h7; simp [s3', s2', s1', sbUpd, h1, h2, h3, h4, h5, h6]
                  simp only [s3', s2', s1', st0, sbUpd_ne _ h1, sbUpd_ne _ h2, sbUpd_ne _ h3,
                    sbUpd_ne _ h4, sbUpd_ne _ h5, sbUpd_ne _ h6, sbUpd_ne _ h7]
                  simp [h1, h2, h4, h5, show r.val ≠ 12 from fun h12 => h7 (Fin.ext h12)]
                have ep1 := sb_packPair (k := 26) (u := zaDHd) (r_v := zaSHd) (out := zaArg) (scr := zaScr)
                  (by decide) (by decide) (by decide) (by decide) (by decide) s3'
                  (by rw [hs3'_eq]; simp [zaScr, zaSTl, zaSHd, zaDTl, zaDHd])
                have hs3'_dH : s3' zaDHd = dHd := by rw [hs3'_eq]; simp [zaDHd, zaSTl, zaSHd, zaDTl]
                have hs3'_sH : s3' zaSHd = sHd := by rw [hs3'_eq]; simp [zaSHd, zaSTl]
                have hs3'_arg : s3' zaArg = [] := by
                  rw [hs3'_eq]; simp [zaArg, zaSTl, zaSHd, zaDTl, zaDHd]
                rw [hs3'_dH, hs3'_sH, hs3'_arg, List.append_nil] at ep1
                let s4 := sbUpd s3' zaArg (pairProof dHd sHd)
                have ecD := sb_clear zaDHd s4
                let s5 := sbUpd s4 zaDHd []
                have ecS := sb_clear zaSHd s5
                let s6 := sbUpd s5 zaSHd []
                have hs6_eq : s6 =
                    fun r : Fin 26 =>
                      if r = zaArg then pairPacket dHd sHd else if r = zaSTl then sTl else
                      if r = zaDTl then dTl else [] := by
                  funext r
                  by_cases h1 : r = zaSHd; · subst h1; simp [s6, zaSHd, zaArg, zaSTl, zaDTl]
                  by_cases h2 : r = zaDHd; · subst h2; simp [s6, s5, sbUpd, zaDHd, zaArg, zaSTl, zaDTl]
                  by_cases h3 : r = zaArg; · subst h3; simp [s6, s5, s4, sbUpd, h1, h2, pairPacket]
                  simp [s6, s5, s4, hs3'_eq, sbUpd, h1, h2, h3]
                have eca := hCA s6 (fun r hr => by
                    rw [hs6_eq]
                    simp [Fin.ne_of_val_ne (by dsimp [zaArg]; omega : r.val ≠ zaArg.val),
                      Fin.ne_of_val_ne (by dsimp [zaSTl]; omega : r.val ≠ zaSTl.val),
                      Fin.ne_of_val_ne (by dsimp [zaDTl]; omega : r.val ≠ zaDTl.val)])
                  (by rw [hs6_eq]; simp [zaHdOut, zaArg, zaSTl, zaDTl])
                  (by rw [hs6_eq]; simp [zaIdx, zaArg, zaSTl, zaDTl])
                  (by rw [hs6_eq]; simp [zaTmp, zaArg, zaSTl, zaDTl])
                  (by rw [hs6_eq]; simp [zaCall, zaArg, zaSTl, zaDTl])
                  (by rw [hs6_eq]; simp [zaScr, zaArg, zaSTl, zaDTl])
                have hs6_arg : s6 zaArg = pairPacket dHd sHd := by rw [hs6_eq]; simp
                rw [hs6_arg] at eca
                simp only [appendEncWordListFn, unpackPairProof_pairProof] at eca
                let s7 := sbUpd s6 zaHdOut (appendEncWordList dHd sHd)
                have ecA1 := sb_clear zaArg s7
                let s8 := sbUpd s7 zaArg []
                have hs8_eq : s8 =
                    fun r : Fin 26 =>
                      if r = zaHdOut then appendEncWordList dHd sHd else
                      if r = zaSTl then sTl else if r = zaDTl then dTl else [] := by
                  funext r
                  by_cases h1 : r = zaArg; · subst h1; simp [s8, zaArg, zaHdOut, zaSTl, zaDTl]
                  by_cases h2 : r = zaHdOut; · subst h2; simp [s8, s7, sbUpd, h1]
                  simp [s8, s7, hs6_eq, sbUpd, h1, h2]
                have ep2 := sb_packPair (k := 26) (u := zaDTl) (r_v := zaSTl) (out := zaArg) (scr := zaScr)
                  (by decide) (by decide) (by decide) (by decide) (by decide) s8
                  (by rw [hs8_eq]; simp [zaScr, zaHdOut, zaSTl, zaDTl])
                have hs8_dT : s8 zaDTl = dTl := by rw [hs8_eq]; simp [zaDTl, zaHdOut, zaSTl]
                have hs8_sT : s8 zaSTl = sTl := by rw [hs8_eq]; simp [zaSTl, zaHdOut]
                have hs8_arg : s8 zaArg = [] := by rw [hs8_eq]; simp [zaArg, zaHdOut, zaSTl, zaDTl]
                rw [hs8_dT, hs8_sT, hs8_arg, List.append_nil] at ep2
                let s9 := sbUpd s8 zaArg (pairProof dTl sTl)
                have ecDT := sb_clear zaDTl s9
                let s10 := sbUpd s9 zaDTl []
                have ecST := sb_clear zaSTl s10
                let s11 := sbUpd s10 zaSTl []
                have hs11_eq : s11 =
                    fun r : Fin 26 =>
                      if r = zaArg then pairPacket dTl sTl else
                      if r = zaHdOut then appendEncWordList dHd sHd else [] := by
                  funext r
                  by_cases h1 : r = zaSTl; · subst h1; simp [s11, zaSTl, zaArg, zaHdOut]
                  by_cases h2 : r = zaDTl; · subst h2; simp [s11, s10, sbUpd, zaDTl, zaArg, zaHdOut]
                  by_cases h3 : r = zaArg; · subst h3; simp [s11, s10, s9, sbUpd, h1, h2, pairPacket]
                  simp [s11, s10, s9, hs8_eq, sbUpd, h1, h2, h3]
                have ecs := hCS s11 (fun r hr => by
                    rw [hs11_eq]
                    simp [Fin.ne_of_val_ne (by dsimp [zaArg]; omega : r.val ≠ zaArg.val),
                      Fin.ne_of_val_ne (by dsimp [zaHdOut]; omega : r.val ≠ zaHdOut.val)])
                  (by rw [hs11_eq]; simp [zaTlOut, zaArg, zaHdOut])
                  (by rw [hs11_eq]; simp [zaIdx, zaArg, zaHdOut])
                  (by rw [hs11_eq]; simp [zaTmp, zaArg, zaHdOut])
                  (by rw [hs11_eq]; simp [zaCall, zaArg, zaHdOut])
                  (by rw [hs11_eq]; simp [zaScr, zaArg, zaHdOut])
                have hs11_arg : s11 zaArg = pairPacket dTl sTl := by rw [hs11_eq]; simp
                rw [hs11_arg] at ecs
                simp only [zipAppendTowerFn, unpackPairProof_pairProof] at ecs
                let s12 := sbUpd s11 zaTlOut (encZipAppend m dTl sTl)
                have ecA2 := sb_clear zaArg s12
                let s13 := sbUpd s12 zaArg []
                have hs13_eq : s13 =
                    fun r : Fin 26 =>
                      if r = zaTlOut then encZipAppend m dTl sTl else
                      if r = zaHdOut then appendEncWordList dHd sHd else [] := by
                  funext r
                  by_cases h1 : r = zaArg; · subst h1; simp [s13, zaArg, zaTlOut, zaHdOut]
                  by_cases h2 : r = zaTlOut; · subst h2; simp [s13, s12, sbUpd, h1]
                  simp [s13, s12, hs11_eq, sbUpd, h1, h2]
                have ep3 := sb_packPair (k := 26) (u := zaHdOut) (r_v := zaTlOut) (out := zaOut) (scr := zaScr)
                  (by decide) (by decide) (by decide) (by decide) (by decide) s13
                  (by rw [hs13_eq]; simp [zaScr, zaTlOut, zaHdOut])
                have hs13_h : s13 zaHdOut = appendEncWordList dHd sHd := by
                  rw [hs13_eq]; simp [zaHdOut, zaTlOut]
                have hs13_t : s13 zaTlOut = encZipAppend m dTl sTl := by rw [hs13_eq]; simp
                have hs13_o : s13 zaOut = [] := by rw [hs13_eq]; simp [zaOut, zaTlOut, zaHdOut]
                rw [hs13_h, hs13_t, hs13_o, List.append_nil] at ep3
                let s14 := sbUpd s13 zaOut (pairProof (appendEncWordList dHd sHd) (encZipAppend m dTl sTl))
                have ecH := sb_clear zaHdOut s14
                let s15 := sbUpd s14 zaHdOut []
                have ecT := sb_clear zaTlOut s15
                let s16 := sbUpd s15 zaTlOut []
                have happ_len := appendEncWordList_length_le dHd.length dHd sHd le_rfl
                have hzip_len := encZipAppend_length_le m dTl sTl
                have hca_bd : CA * ((pairPacket dHd sHd).length + 2) ^ DA ≤ CA * 3 ^ DA * M ^ Dtot := by
                  have hp : (pairPacket dHd sHd).length + 2 ≤ 3 * M := by
                    rw [pairPacket_length]; dsimp [M]; omega
                  have h1 := Nat.mul_le_mul_left CA (Nat.pow_le_pow_left hp DA)
                  rw [Nat.mul_pow] at h1
                  have h2 : M ^ DA ≤ M ^ Dtot := Nat.pow_le_pow_right hM1 (by dsimp [Dtot]; omega)
                  exact le_trans h1 (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (CA * 3 ^ DA) h2)
                have hcs_bd : CS * ((pairPacket dTl sTl).length + 2) ^ DS ≤ CS * 3 ^ DS * M ^ Dtot := by
                  have hp : (pairPacket dTl sTl).length + 2 ≤ 3 * M := by
                    rw [pairPacket_length]; dsimp [M]; omega
                  have h1 := Nat.mul_le_mul_left CS (Nat.pow_le_pow_left hp DS)
                  rw [Nat.mul_pow] at h1
                  have h2 : M ^ DS ≤ M ^ Dtot := Nat.pow_le_pow_right hM1 (by dsimp [Dtot]; omega)
                  exact le_trans h1 (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (CS * 3 ^ DS) h2)
                have l0 : (st0 zaArg).length = arg.length := rfl
                have l1 : (s1' zaDEnc).length = dEnc.length := by simp [s1', sbUpd]
                have l2 : (s2' zaSEnc).length = sEnc.length := by simp [s2', s1', sbUpd]
                have l4 : (s4 zaDHd).length = dHd.length := by simp [s4, hs3'_dH]
                have l5 : (s5 zaSHd).length = sHd.length := by simp [s5, s4, sbUpd, hs3'_sH]
                have l7 : (s7 zaArg).length = (pairPacket dHd sHd).length := by simp [s7, hs6_arg]
                have l9 : (s9 zaDTl).length = dTl.length := by simp [s9, hs8_dT]
                have l10 : (s10 zaSTl).length = sTl.length := by simp [s10, s9, sbUpd, hs8_sT]
                have l12 : (s12 zaArg).length = (pairPacket dTl sTl).length := by simp [s12, hs11_arg]
                have l14 : (s14 zaHdOut).length = (appendEncWordList dHd sHd).length := by
                  simp [s14, hs13_h]
                have l15 : (s15 zaTlOut).length = (encZipAppend m dTl sTl).length := by
                  simp [s15, s14, sbUpd, hs13_t]
                rw [l4] at ecD; rw [l5] at ecS; rw [l7] at ecA1; rw [l9] at ecDT; rw [l10] at ecST
                rw [l12] at ecA2; rw [l14] at ecH; rw [l15] at ecT
                have hconst := zipAppend_const_arith arg.length dEnc.length sEnc.length
                  dHd.length dTl.length sHd.length sTl.length
                  (appendEncWordList dHd sHd).length (encZipAppend m dTl sTl).length
                  (M ^ Dtot) harg_D hlen_ds hlen_d hlen_s happ_len hzip_len
                rw [← pairPacket_length dHd sHd, ← pairPacket_length dTl sTl] at hconst
                have hC : Ctot * M ^ Dtot =
                    CA * 3 ^ DA * M ^ Dtot + CS * 3 ^ DS * M ^ Dtot + 200 * M ^ Dtot := by
                  dsimp [Ctot]; ring
                have htot_bd : 20 * (st0 zaArg).length + 30 + (20 * (s1' zaDEnc).length + 30 +
                    (20 * (s2' zaSEnc).length + 30 +
                      (14 * dHd.length + 7 * sHd.length + 20 +
                        (2 * dHd.length + 2 + (2 * sHd.length + 2 +
                          (CA * ((pairPacket dHd sHd).length + 2) ^ DA +
                            (2 * (pairPacket dHd sHd).length + 2 +
                              (14 * dTl.length + 7 * sTl.length + 20 +
                                (2 * dTl.length + 2 + (2 * sTl.length + 2 +
                                  (CS * ((pairPacket dTl sTl).length + 2) ^ DS +
                                    (2 * (pairPacket dTl sTl).length + 2 +
                                      (14 * (appendEncWordList dHd sHd).length +
                                        7 * (encZipAppend m dTl sTl).length + 20 +
                                        (2 * (appendEncWordList dHd sHd).length + 2 +
                                          (2 * (encZipAppend m dTl sTl).length + 2 + 1))))))))))))))) ≤
                    Ctot * M ^ Dtot := by
                  rw [l0, l1, l2, hC]
                  exact zipAppend_tot_arith _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hca_bd hcs_bd hconst
                refine ⟨s16, ?_, ?_⟩
                · simpa [B, zipAppendStepB, zipAppendTowerFn, hu, encZipAppend, hud, hus] using
                    sb_weaken (sb_seq2_0 e1 (sb_seq2_0 e2 (sb_seq2_0 e3 (sb_seq1 ep1
                      (sb_seq1 ecD (sb_seq1 ecS (sb_seq2_0 eca (sb_seq1 ecA1
                        (sb_seq1 ep2 (sb_seq1 ecDT (sb_seq1 ecST (sb_seq2_0 ecs
                          (sb_seq1 ecA2 (sb_seq1 ep3 (sb_seq1 ecH (sb_seq1 ecT
                            (sb_ret (0 : Fin 2) s16))))))))))))))))) htot_bd
                · intro w hw
                  simp only [zipAppendTowerFn, hu, encZipAppend, hud, hus, Option.some.injEq] at hw
                  subst hw
                  rw [show (⟨13, by omega⟩ : Fin 26) = zaOut from rfl]
                  simp [s16, s15, s14, sbUpd, pairPacket, zaTlOut, zaHdOut, zaOut]
  obtain ⟨p, c, kB, hspec⟩ := compileWordFn 11 (zipAppendTowerFn (m + 1)) B Ctot Dtot 2 1 hB
    (fun arg w hw => by
      cases hu : unpackPairProof arg with
      | none => simp [zipAppendTowerFn, hu] at hw
      | some pr =>
          rcases pr with ⟨dEnc, sEnc⟩
          simp only [zipAppendTowerFn, hu, Option.some.injEq] at hw
          subst hw
          have heq := unpackPairProof_eq_pair' hu
          have hlen : dEnc.length + sEnc.length ≤ arg.length := by rw [heq, pairPacket_length]; omega
          have hbd := encZipAppend_length_le (m + 1) dEnc sEnc
          rw [Nat.pow_one]; omega)
  exact ⟨p, c, kB, 2, 1, hspec⟩

/-- Compiles `zipAppendTowerFn m` to a polynomial-time word oracle `BinaryMachine.Program`. -/
theorem compileZipAppendTower (m : Nat) :
    ∃ p c kB cOut kOut, IsWordOracleProg (zipAppendTowerFn m) p c kB cOut kOut := by
  obtain ⟨pApp, cApp, kApp, hApp⟩ := compileAppendEncWordList
  induction m with
  | zero =>
      let B0 : StackBlock 26 2 :=
        sbSeq2 (sbUnpackPairTotal 26 zaArg zaDEnc zaSEnc zaScr)
          (sbSeq1 (sbClear 26 zaDEnc) (sbSeq1 (sbClear 26 zaSEnc) (sbRet 0)))
          (sbRet 1)
      have hB0 : ∀ arg : Word, ∃ st',
          SB B0 (fun i : Fin 26 => if i.val = 12 then arg else [])
            (if (zipAppendTowerFn 0 arg).isSome then 0 else 1) st'
            (30 * (arg.length + 2) ^ 1) ∧
          (∀ w, zipAppendTowerFn 0 arg = some w → st' ⟨13, by omega⟩ = w) := by
        intro arg
        let st0 : SBState 26 := fun i => if i.val = 12 then arg else []
        obtain ⟨s1, e1, h1s, _⟩ := sb_unpackPairTotal (k := 26) (pkt := zaArg) (rU := zaDEnc) (rV := zaSEnc)
          (rScr := zaScr) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          st0 rfl rfl rfl
        change SB _ st0 _ s1 _ at e1
        cases hu : unpackPairProof arg with
        | none =>
            rw [show st0 zaArg = arg from rfl, hu] at e1
            refine ⟨s1, ?_, fun w hw => by simp [zipAppendTowerFn, hu] at hw⟩
            simpa [zipAppendTowerFn, hu] using sb_weaken (sb_seq2_1 e1 (sb_ret (1 : Fin 2) s1))
              (by omega)
        | some pr =>
            rcases pr with ⟨dEnc, sEnc⟩
            have heq := unpackPairProof_eq_pair' hu
            have hlen : dEnc.length + sEnc.length ≤ arg.length := by rw [heq, pairPacket_length]; omega
            rw [show st0 zaArg = arg from rfl, hu] at e1
            rw [h1s dEnc sEnc hu] at e1
            let s1' := sbUpd (sbUpd (sbUpd st0 zaArg []) zaDEnc dEnc) zaSEnc sEnc
            have ec1 := sb_clear zaDEnc s1'
            let s2 := sbUpd s1' zaDEnc []
            have ec2 := sb_clear zaSEnc s2
            let s3 := sbUpd s2 zaSEnc []
            have l1 : (s1' zaDEnc).length = dEnc.length := by simp [s1', sbUpd]
            have l2 : (s2 zaSEnc).length = sEnc.length := by simp [s2, s1', sbUpd]
            rw [l1] at ec1; rw [l2] at ec2
            refine ⟨s3, ?_, ?_⟩
            · simpa [zipAppendTowerFn, hu] using
                sb_weaken (sb_seq2_0 e1 (sb_seq1 ec1 (sb_seq1 ec2 (sb_ret (0 : Fin 2) s3)))) (by
                  have h0 : (st0 zaArg).length = arg.length := rfl
                  omega)
            · intro w hw
              simp only [zipAppendTowerFn, hu, encZipAppend, Option.some.injEq] at hw
              subst hw
              rw [show (⟨13, by omega⟩ : Fin 26) = zaOut from rfl]
              simp [s3, s2, s1', sbUpd, st0, zaOut, zaSEnc, zaDEnc, zaArg]
      obtain ⟨p, c, kB, hspec⟩ := compileWordFn 11 (zipAppendTowerFn 0) B0 30 1 2 1 hB0 (fun arg w hw => by
        cases hu : unpackPairProof arg <;> simp [zipAppendTowerFn, hu, encZipAppend] at hw
        subst hw; simp)
      exact ⟨p, c, kB, 2, 1, hspec⟩
  | succ m ih =>
      obtain ⟨pSub, cSub, kSub, cOutSub, kOutSub, hSub⟩ := ih
      exact compileZipAppendTower_succ pApp cApp kApp hApp m pSub cSub kSub cOutSub kOutSub hSub

/-- Output witness-tower encoding length and list length bound for `evalNegList`. -/
theorem evalNegList_out_length_le
    (cw kw : Nat)
    (subCertTree : List Word → Word → Bool → Word → Word → Option (List Word))
    (hsub : ∀ dS pkt expB c t res, subCertTree dS pkt expB c t = some res →
      res.length = dS.length ∧ (encTowerS res).length ≤ (encTowerS dS).length + t.length)
    (q S_cur payC negT : Word) (curΔS res : List Word)
    (heq : evalNegList cw kw subCertTree q S_cur payC negT curΔS = some res) :
    res.length = curΔS.length ∧ (encTowerS res).length ≤ (encTowerS curΔS).length + negT.length := by
  suffices h : ∀ n S_cur payC negT curΔS res, S_cur.length ≤ n →
      evalNegList cw kw subCertTree q S_cur payC negT curΔS = some res →
      res.length = curΔS.length ∧ (encTowerS res).length ≤ (encTowerS curΔS).length + negT.length from
    h S_cur.length S_cur payC negT curΔS res le_rfl heq
  intro n
  induction n with
  | zero =>
      intro S_cur payC negT curΔS res hlen hrun
      have hnil : S_cur = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      rw [evalNegList] at hrun
      have hnone : (unpackPairProof []).isSome = false := by simp [unpackPairProof, SATCertificate.parseUnary]
      simp only [hnone, Bool.false_eq_true, ↓reduceDIte] at hrun
      split_ifs at hrun
      cases hrun; exact ⟨rfl, by omega⟩
  | succ n ih =>
      intro S_cur payC negT curΔS res hlen hrun
      rw [evalNegList] at hrun
      by_cases hS : (unpackPairProof S_cur).isSome
      · simp only [hS, ↓reduceDIte] at hrun
        obtain ⟨⟨s, S_tl⟩, hS_some⟩ := Option.isSome_iff_exists.mp hS
        have hS_get : (unpackPairProof S_cur).get hS = (s, S_tl) :=
          (Option.eq_some_iff_get_eq.mp hS_some).2
        have hS_eq := unpackPairProof_eq_pair' hS_some
        rw [hS_get] at hrun
        dsimp only at hrun
        have htl_len : S_tl.length ≤ n := by rw [hS_eq, pairPacket_length] at hlen; omega
        by_cases hlenS : s.length ≤ cw * (q.length + 1) ^ kw
        · simp only [hlenS, ↓reduceIte] at hrun
          cases hP : unpackPairProof payC with
          | none => simp [hP] at hrun
          | some prP =>
              cases hN : unpackPairProof negT with
              | none => simp [hP, hN] at hrun
              | some prN =>
                  rcases prN with ⟨nt, negT'⟩
                  have hN_eq := unpackPairProof_eq_pair' hN
                  simp only [hP, hN] at hrun
                  cases hsub_res : subCertTree curΔS (pairPacket q s) false prP.1 nt with
                  | none => simp [hsub_res] at hrun
                  | some nextΔS =>
                      simp only [hsub_res] at hrun
                      have ⟨hl1, hb1⟩ := hsub curΔS (pairPacket q s) false prP.1 nt nextΔS hsub_res
                      have ⟨hl2, hb2⟩ := ih S_tl prP.2 negT' nextΔS res htl_len hrun
                      rw [hN_eq, pairPacket_length]
                      exact ⟨hl2.trans hl1, by omega⟩
        · simp only [hlenS, ↓reduceIte] at hrun
          exact ih S_tl payC negT curΔS res htl_len hrun
      · simp only [hS, Bool.false_eq_true, ↓reduceDIte] at hrun
        split_ifs at hrun
        cases hrun; exact ⟨rfl, by omega⟩

/-- Output witness-tower encoding length and list length bound for `evalCertTreeQueries`. -/
theorem evalCertTreeQueries_out_length_le
    (M : ClockedOracleMachine) (lvl : OUPTowerLevel)
    (subEval : List Word → Word → Bool → Word → Word → Option (List Word))
    (hsub : ∀ dS pkt expB c t res, subEval dS pkt expB c t = some res →
      res.length = dS.length ∧ (encTowerS res).length ≤ (encTowerS dS).length + t.length)
    (S_lvl pkt : Word) (expected : Bool) :
    ∀ (rem : Nat) (ansFwd seenQB curCert curTree curΔS_lvl : Word) (curΔS_rest res : List Word),
      evalCertTreeQueries M lvl subEval S_lvl pkt expected rem ansFwd seenQB
        curCert curTree curΔS_lvl curΔS_rest = some res →
      res.length = curΔS_rest.length + 1 ∧
        (encTowerS res).length ≤ (encTowerS (curΔS_lvl :: curΔS_rest)).length + curTree.length
  | 0, ansFwd, _, curCert, curTree, curΔS_lvl, curΔS_rest, res, hrun => by
      simp only [evalCertTreeQueries] at hrun
      split_ifs at hrun
      cases hrun; exact ⟨rfl, by omega⟩
  | rem + 1, ansFwd, seenQB, curCert, curTree, curΔS_lvl, curΔS_rest, res, hrun => by
      simp only [evalCertTreeQueries] at hrun
      cases hC : unpackPairProof curCert with
      | none => simp [hC] at hrun
      | some prC =>
          cases hT : unpackPairProof curTree with
          | none => simp [hC, hT] at hrun
          | some prT =>
              rcases prT with ⟨qTree, tlTree⟩
              have hT_eq := unpackPairProof_eq_pair' hT
              simp only [hC, hT] at hrun
              cases hQC : unpackPairProof prC.1 with
              | none => simp [hQC] at hrun
              | some prQC =>
                  rcases prQC with ⟨bWord, payC⟩
                  simp only [hQC] at hrun
                  by_cases hbT : bWord = [true]
                  · simp only [hbT, beq_self_eq_true, ↓reduceIte] at hrun
                    cases hP : unpackPairProof payC with
                    | none => simp [hP] at hrun
                    | some prP =>
                        cases hQT : unpackPairProof qTree with
                        | none => simp [hP, hQT] at hrun
                        | some prQT =>
                            rcases prQT with ⟨subT, padT⟩
                            have hQT_eq := unpackPairProof_eq_pair' hQT
                            simp only [hP, hQT] at hrun
                            split_ifs at hrun with hcond
                            cases hsr : subEval curΔS_rest
                                (pairPacket (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq
                                  (M.maxQueryLen pkt) pkt ansFwd) prP.1)
                                true prP.2 subT with
                            | none => simp [hsr] at hrun
                            | some nextΔS_rest =>
                                simp only [hsr] at hrun
                                have ⟨hl1, hb1⟩ := hsub _ _ _ _ _ _ hsr
                                have ⟨hl2, hb2⟩ := evalCertTreeQueries_out_length_le M lvl subEval hsub
                                  S_lvl pkt expected rem (ansFwd ++ [true])
                                  (pairPacket (pairPacket (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq
                                    (M.maxQueryLen pkt) pkt ansFwd) [true]) seenQB)
                                  prC.2 tlTree curΔS_lvl nextΔS_rest res hrun
                                simp only [encTowerS, pairPacket_length] at hb2 ⊢
                                rw [hT_eq, pairPacket_length, hQT_eq, pairPacket_length]
                                exact ⟨by omega, by omega⟩
                  · have hbT' : (bWord == [true]) = false := beq_false_of_ne hbT
                    simp only [hbT', Bool.false_eq_true, ↓reduceIte] at hrun
                    by_cases hbF : bWord = [false]
                    · simp only [hbF, beq_self_eq_true, ↓reduceIte] at hrun
                      split_ifs at hrun with hseen
                      cases hQT : unpackPairProof qTree with
                      | none => simp [hQT] at hrun
                      | some prQT =>
                          rcases prQT with ⟨negT, posSlot⟩
                          have hQT_eq := unpackPairProof_eq_pair' hQT
                          simp only [hQT] at hrun
                          cases hneg : evalNegList lvl.cw lvl.kw subEval
                              (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq
                                (M.maxQueryLen pkt) pkt ansFwd)
                              S_lvl payC negT curΔS_rest with
                          | none => simp [hneg] at hrun
                          | some midΔS_rest =>
                              simp only [hneg] at hrun
                              have ⟨hln, hbn⟩ := evalNegList_out_length_le lvl.cw lvl.kw subEval hsub
                                _ S_lvl payC negT curΔS_rest midΔS_rest hneg
                              by_cases hps : posSlot = [false]
                              · simp only [hps, beq_self_eq_true, ↓reduceIte] at hrun
                                have ⟨hl2, hb2⟩ := evalCertTreeQueries_out_length_le M lvl subEval hsub
                                  S_lvl pkt expected rem (ansFwd ++ [false])
                                  (pairPacket (pairPacket (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq
                                    (M.maxQueryLen pkt) pkt ansFwd) [false]) seenQB)
                                  prC.2 tlTree curΔS_lvl midΔS_rest res hrun
                                simp only [encTowerS, pairPacket_length] at hb2 ⊢
                                rw [hT_eq, pairPacket_length, hQT_eq, pairPacket_length]
                                exact ⟨by omega, by omega⟩
                              · have hps' : (posSlot == [false]) = false := beq_false_of_ne hps
                                simp only [hps', Bool.false_eq_true, ↓reduceIte] at hrun
                                cases hPS : unpackPairProof posSlot with
                                | none => simp [hPS] at hrun
                                | some prPS =>
                                    have hPS_eq := unpackPairProof_eq_pair' hPS
                                    simp only [hPS] at hrun
                                    split_ifs at hrun with htag
                                    cases hPP : unpackPairProof prPS.2 with
                                    | none => simp [hPP] at hrun
                                    | some prPP =>
                                        rcases prPP with ⟨posW, posCT⟩
                                        have hPP_eq := unpackPairProof_eq_pair' hPP
                                        simp only [hPP] at hrun
                                        cases hPCT : unpackPairProof posCT with
                                        | none => simp [hPCT] at hrun
                                        | some prPCT =>
                                            rcases prPCT with ⟨posC, posT⟩
                                            have hPCT_eq := unpackPairProof_eq_pair' hPCT
                                            simp only [hPCT] at hrun
                                            split_ifs at hrun with hpw
                                            cases hfin : subEval midΔS_rest
                                                (pairPacket (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq
                                                  (M.maxQueryLen pkt) pkt ansFwd) posW)
                                                true posC posT with
                                            | none => simp [hfin] at hrun
                                            | some finΔS_rest =>
                                                simp only [hfin] at hrun
                                                have ⟨hlf, hbf⟩ := hsub _ _ _ _ _ _ hfin
                                                have ⟨hl2, hb2⟩ := evalCertTreeQueries_out_length_le M lvl
                                                  subEval hsub S_lvl pkt expected rem (ansFwd ++ [false])
                                                  (pairPacket (pairPacket
                                                    (bmBuildQuery M.p_qcont M.p_qbit M.cq M.kq
                                                      (M.maxQueryLen pkt) pkt ansFwd) [false]) seenQB)
                                                  prC.2 tlTree (pairPacket posW curΔS_lvl) finΔS_rest res hrun
                                                simp only [encTowerS, pairPacket_length] at hb2 ⊢
                                                rw [hT_eq, pairPacket_length, hQT_eq, pairPacket_length,
                                                  hPS_eq, pairPacket_length, hPP_eq, pairPacket_length,
                                                  hPCT_eq, pairPacket_length]
                                                exact ⟨by omega, by omega⟩
                    · have hbF' : (bWord == [false]) = false := beq_false_of_ne hbF
                      simp [hbF'] at hrun

/-- Output witness-tower encoding length and list length bound for `evalCertTree`. -/
theorem evalCertTree_out_length_le (p₀ : BinaryMachine.Program) (ct₀ kt₀ : Nat) :
    ∀ (tower : List OUPTowerLevel) (M : ClockedOracleMachine) (Slist ΔSlist : List Word)
      (pkt : Word) (expected : Bool) (cert tree : Word) (res : List Word),
      evalCertTree p₀ ct₀ kt₀ M tower Slist ΔSlist pkt expected cert tree = some res →
      res.length = ΔSlist.length ∧ (encTowerS res).length ≤ (encTowerS ΔSlist).length + tree.length
  | [], M, Slist, ΔSlist, pkt, expected, cert, tree, res, hrun => by
      simp only [evalCertTree] at hrun
      split_ifs at hrun
      cases hrun; exact ⟨rfl, by omega⟩
  | lvl :: rest, M, Slist, ΔSlist, pkt, expected, cert, tree, res, hrun => by
      cases Slist with
      | nil => simp [evalCertTree] at hrun
      | cons S_lvl S_rest =>
          cases ΔSlist with
          | nil => simp [evalCertTree] at hrun
          | cons ΔS_lvl ΔS_rest =>
              simp only [evalCertTree] at hrun
              exact evalCertTreeQueries_out_length_le M lvl
                (fun curΔS pktV expV cV tV =>
                  evalCertTree p₀ ct₀ kt₀ lvl.V rest S_rest curΔS pktV expV cV tV)
                (fun dS pktV expV cV tV resV hsub =>
                  evalCertTree_out_length_le p₀ ct₀ kt₀ rest lvl.V S_rest dS pktV expV cV tV resV
                    hsub)
                S_lvl pkt expected (M.queryCount pkt) [] [] cert tree ΔS_lvl ΔS_rest res hrun

/-- Output witness-tower encoding length and list length bound for `extractNegTrees`. -/
theorem extractNegTrees_out_length_le
    (subExtract : List Word → Word → Word → Option (List Word))
    (hsub : ∀ dS c t res, subExtract dS c t = some res →
      res.length = dS.length ∧ (encTowerS res).length ≤ (encTowerS dS).length + t.length)
    (payC negT : Word) (dRest res : List Word)
    (heq : extractNegTrees subExtract payC negT dRest = some res) :
    res.length = dRest.length ∧ (encTowerS res).length ≤ (encTowerS dRest).length + negT.length := by
  suffices h : ∀ n payC negT dRest res, payC.length ≤ n →
      extractNegTrees subExtract payC negT dRest = some res →
      res.length = dRest.length ∧ (encTowerS res).length ≤ (encTowerS dRest).length + negT.length from
    h payC.length payC negT dRest res le_rfl heq
  intro n
  induction n with
  | zero =>
      intro payC negT dRest res hlen hrun
      have hnil : payC = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      rw [extractNegTrees] at hrun
      have hnone : (unpackPairProof []).isSome = false := by simp [unpackPairProof, SATCertificate.parseUnary]
      simp only [hnone, Bool.false_eq_true, ↓reduceDIte] at hrun
      split_ifs at hrun
      cases hrun; exact ⟨rfl, by omega⟩
  | succ n ih =>
      intro payC negT dRest res hlen hrun
      rw [extractNegTrees] at hrun
      by_cases hP : (unpackPairProof payC).isSome
      · simp only [hP, ↓reduceDIte] at hrun
        obtain ⟨⟨hdP, tlP⟩, hP_some⟩ := Option.isSome_iff_exists.mp hP
        have hP_get : (unpackPairProof payC).get hP = (hdP, tlP) :=
          (Option.eq_some_iff_get_eq.mp hP_some).2
        have hP_eq := unpackPairProof_eq_pair' hP_some
        rw [hP_get] at hrun
        dsimp only at hrun
        have htl_len : tlP.length ≤ n := by rw [hP_eq, pairPacket_length] at hlen; omega
        cases hN : unpackPairProof negT with
        | none => simp [hN] at hrun
        | some prN =>
            rcases prN with ⟨nt, negT'⟩
            have hN_eq := unpackPairProof_eq_pair' hN
            simp only [hN] at hrun
            cases hsub_res : subExtract dRest hdP nt with
            | none => simp [hsub_res] at hrun
            | some nextRest =>
                simp only [hsub_res] at hrun
                have ⟨hl1, hb1⟩ := hsub dRest hdP nt nextRest hsub_res
                have ⟨hl2, hb2⟩ := ih tlP negT' nextRest res htl_len hrun
                rw [hN_eq, pairPacket_length]
                exact ⟨hl2.trans hl1, by omega⟩
      · simp only [hP, Bool.false_eq_true, ↓reduceDIte] at hrun
        split_ifs at hrun
        cases hrun; exact ⟨rfl, by omega⟩

/-- Output witness-tower encoding length and list length bound for `extractTreeList`. -/
theorem extractTreeList_out_length_le
    (subExtract : List Word → Word → Word → Option (List Word))
    (hsub : ∀ dS c t res, subExtract dS c t = some res →
      res.length = dS.length ∧ (encTowerS res).length ≤ (encTowerS dS).length + t.length)
    (dLvl : Word) (dRest : List Word) (curCert curTree : Word) (res : List Word)
    (heq : extractTreeList subExtract dLvl dRest curCert curTree = some res) :
    res.length = dRest.length + 1 ∧
      (encTowerS res).length ≤ (encTowerS (dLvl :: dRest)).length + curTree.length := by
  suffices h : ∀ n dLvl dRest curCert curTree res, curCert.length ≤ n →
      extractTreeList subExtract dLvl dRest curCert curTree = some res →
      res.length = dRest.length + 1 ∧
        (encTowerS res).length ≤ (encTowerS (dLvl :: dRest)).length + curTree.length from
    h curCert.length dLvl dRest curCert curTree res le_rfl heq
  intro n
  induction n with
  | zero =>
      intro dLvl dRest curCert curTree res hlen hrun
      have hnil : curCert = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hnil
      rw [extractTreeList] at hrun
      have hnone : (unpackPairProof []).isSome = false := by simp [unpackPairProof, SATCertificate.parseUnary]
      simp only [hnone, Bool.false_eq_true, ↓reduceDIte] at hrun
      split_ifs at hrun
      cases hrun; exact ⟨rfl, by omega⟩
  | succ n ih =>
      intro dLvl dRest curCert curTree res hlen hrun
      rw [extractTreeList] at hrun
      by_cases hC : (unpackPairProof curCert).isSome
      · simp only [hC, ↓reduceDIte] at hrun
        obtain ⟨⟨hdC, tlC⟩, hC_some⟩ := Option.isSome_iff_exists.mp hC
        have hC_get : (unpackPairProof curCert).get hC = (hdC, tlC) :=
          (Option.eq_some_iff_get_eq.mp hC_some).2
        have hC_eq := unpackPairProof_eq_pair' hC_some
        rw [hC_get] at hrun
        dsimp only at hrun
        have htl_len : tlC.length ≤ n := by rw [hC_eq, pairPacket_length] at hlen; omega
        cases hT : unpackPairProof curTree with
        | none => simp [hT] at hrun
        | some prT =>
            rcases prT with ⟨qTree, tlTree⟩
            have hT_eq := unpackPairProof_eq_pair' hT
            cases hQC : unpackPairProof hdC with
            | none => simp [hT, hQC] at hrun
            | some prQC =>
                rcases prQC with ⟨bWord, payC⟩
                simp only [hT, hQC] at hrun
                by_cases hbT : bWord = [true]
                · simp only [hbT, beq_self_eq_true, ↓reduceIte] at hrun
                  cases hP : unpackPairProof payC with
                  | none => simp [hP] at hrun
                  | some prP =>
                      cases hQT : unpackPairProof qTree with
                      | none => simp [hP, hQT] at hrun
                      | some prQT =>
                          rcases prQT with ⟨subT, _⟩
                          have hQT_eq := unpackPairProof_eq_pair' hQT
                          simp only [hP, hQT] at hrun
                          cases hsr : subExtract dRest prP.2 subT with
                          | none => simp [hsr] at hrun
                          | some nextRest =>
                              simp only [hsr] at hrun
                              have ⟨hl1, hb1⟩ := hsub dRest prP.2 subT nextRest hsr
                              have ⟨hl2, hb2⟩ := ih dLvl nextRest tlC tlTree res htl_len hrun
                              simp only [encTowerS, pairPacket_length] at hb2 ⊢
                              rw [hT_eq, pairPacket_length, hQT_eq, pairPacket_length]
                              exact ⟨by omega, by omega⟩
                · have hbT' : (bWord == [true]) = false := beq_false_of_ne hbT
                  simp only [hbT', Bool.false_eq_true, ↓reduceIte] at hrun
                  by_cases hbF : bWord = [false]
                  · simp only [hbF, beq_self_eq_true, ↓reduceIte] at hrun
                    cases hQT : unpackPairProof qTree with
                    | none => simp [hQT] at hrun
                    | some prQT =>
                        rcases prQT with ⟨negT, posSlot⟩
                        have hQT_eq := unpackPairProof_eq_pair' hQT
                        simp only [hQT] at hrun
                        cases hneg : extractNegTrees subExtract payC negT dRest with
                        | none => simp [hneg] at hrun
                        | some midRest =>
                            simp only [hneg] at hrun
                            have ⟨hln, hbn⟩ := extractNegTrees_out_length_le subExtract hsub
                              payC negT dRest midRest hneg
                            by_cases hps : posSlot = [false]
                            · simp only [hps, beq_self_eq_true, ↓reduceIte] at hrun
                              have ⟨hl2, hb2⟩ := ih dLvl midRest tlC tlTree res htl_len hrun
                              simp only [encTowerS, pairPacket_length] at hb2 ⊢
                              rw [hT_eq, pairPacket_length, hQT_eq, pairPacket_length]
                              exact ⟨by omega, by omega⟩
                            · have hps' : (posSlot == [false]) = false := beq_false_of_ne hps
                              simp only [hps', Bool.false_eq_true, ↓reduceIte] at hrun
                              cases hPS : unpackPairProof posSlot with
                              | none => simp [hPS] at hrun
                              | some prPS =>
                                  have hPS_eq := unpackPairProof_eq_pair' hPS
                                  simp only [hPS] at hrun
                                  split_ifs at hrun with htag
                                  cases hPP : unpackPairProof prPS.2 with
                                  | none => simp [hPP] at hrun
                                  | some prPP =>
                                      rcases prPP with ⟨posW, posCT⟩
                                      have hPP_eq := unpackPairProof_eq_pair' hPP
                                      simp only [hPP] at hrun
                                      cases hPCT : unpackPairProof posCT with
                                      | none => simp [hPCT] at hrun
                                      | some prPCT =>
                                          rcases prPCT with ⟨posC, posT⟩
                                          have hPCT_eq := unpackPairProof_eq_pair' hPCT
                                          simp only [hPCT] at hrun
                                          cases hfin : subExtract midRest posC posT with
                                          | none => simp [hfin] at hrun
                                          | some finRest =>
                                              simp only [hfin] at hrun
                                              have ⟨hlf, hbf⟩ := hsub midRest posC posT finRest hfin
                                              have ⟨hl2, hb2⟩ := ih (pairPacket posW dLvl) finRest tlC
                                                tlTree res htl_len hrun
                                              simp only [encTowerS, pairPacket_length] at hb2 ⊢
                                              rw [hT_eq, pairPacket_length, hQT_eq, pairPacket_length,
                                                hPS_eq, pairPacket_length, hPP_eq, pairPacket_length,
                                                hPCT_eq, pairPacket_length]
                                              exact ⟨by omega, by omega⟩
                  · have hbF' : (bWord == [false]) = false := beq_false_of_ne hbF
                    simp [hbF'] at hrun
      · simp only [hC, Bool.false_eq_true, ↓reduceDIte] at hrun
        split_ifs at hrun
        cases hrun; exact ⟨rfl, by omega⟩

/-- Output witness-tower encoding length and list length bound for `extractTreeS`. -/
theorem extractTreeS_out_length_le :
    ∀ (tower : List OUPTowerLevel) (dS : List Word) (curCert curTree : Word) (res : List Word),
      extractTreeS tower dS curCert curTree = some res →
      res.length = dS.length ∧ (encTowerS res).length ≤ (encTowerS dS).length + curTree.length
  | [], dS, _, _, res, hrun => by simp [extractTreeS] at hrun; subst hrun; exact ⟨rfl, by omega⟩
  | _ :: rest, dS, curCert, curTree, res, hrun => by
      cases dS with
      | nil => simp [extractTreeS] at hrun
      | cons dLvl dRest =>
          simp only [extractTreeS] at hrun
          exact extractTreeList_out_length_le (extractTreeS rest)
            (fun dS' c' t' r' hsub => extractTreeS_out_length_le rest dS' c' t' r' hsub)
            dLvl dRest curCert curTree res hrun

end LooseOptPCollapse
