/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Book81NPQueryAndPHInclusionCore

/-!
# Book (1981) Bounded-Query Classes: Relativized Savitch, `PH(A) ⊆ PSPACE(A)`, Oracle Separations

This module contains the main theorems of our development around Ronald V. Book, *"Bounded query machines:
On `NP` and `PSPACE`"*, *Theoretical Computer Science* **15**(1):27–39 (July 1981),
`doi:10.1016/0304-3975(81)90061-x`, over the concrete `BQMachine` model:

1. **Relativized Savitch (`inNPSPACE_subset_inPSPACE`):** an explicit-stack midpoint-reachability
   `BQMachine` (`savitchMachine`) proves `NPSPACE(A) ⊆ PSPACE(A)` for every oracle `A`, yielding
   `NPQUERY(A) ⊆ PSPACE(A)`, `co-NPQUERY(A) ⊆ PSPACE(A)`, `co-NP(A) ⊆ PSPACE(A)`, and the
   empty-oracle collapse `PQUERY(∅) = NPQUERY(∅) = co-NPQUERY(∅) = PSPACE(∅)` (`emptyOracle_collapse`).
2. **Polynomial hierarchy (`inSigmaK_subset_inPSPACE`):** `Σ_k^P(A) ⊆ PSPACE(A)` for every `k`.
3. **Oracle separations (`book81_separating_oracle_chain`):** a stage diagonalization against all
   machines builds one oracle `A` with `PQUERY(A) ⊊ NPQUERY(A) ⊊ PSPACE(A)`,
   `co-NP(A) ⊄ NPQUERY(A)`, `P(A) ≠ NP(A)`, and `P(A) ≠ PSPACE(A)`. The witness language is
   `existsLang A`: `x ∈ K_A` iff some `w` with `|w| ≤ |x| + 1` has `pairWord x w ∈ A`.
4. **Positive relativization, converse halves:** `(∀ A, P(A) = PQUERY(A)) → P = PSPACE`
   (`book81_P_eq_PSPACE_of_all_oracle_P_eq_PQUERY`) and `(∀ A, NP(A) = NPQUERY(A)) → NP = PSPACE`
   (`book81_NP_eq_PSPACE_of_all_oracle_NP_eq_NPQUERY`), the sharpness statement
   `book81_unbounded_query_equalities_fail`, and kernel-checked `book81_finite_witnesses`.

## Companion Modules

The forward halves of Book's two positive relativizations (`P = PSPACE → ∀ A, P(A) = PQUERY(A)` and
`NP = PSPACE → ∀ A, NP(A) = NPQUERY(A)`), combining with the converse halves below to yield both full
bidirectional positive-relativization equivalences, are proved in `PNP.Book81PositiveRelCore` and
`PNP.BoundedQueryPSpaceBook81Atlas`.
-/

namespace PNP.Book81PositiveRelAndSharpnessTheorem

open PNP.Book81BoundedQueryPSpaceCore
open PNP.Book81NPQueryAndPHInclusionCore

/-- Decode and validate padded configuration in `srcReg` (`srcReg < 14`) against space bound in
register `1` (`sBoundReg`), storing `[true]`/`[false]` in `14` (`okReg`), `encodeCfg c` in `15`,
unary `pc` in `17`, and `c.regs` in `22 .. 22 + M.numRegs - 1`. Preserves all registers `< 14`. -/
def decodeAndCheckCfgProg (M : BQMachine) (srcReg : Nat) : SProg :=
  seqList [ unpadProg srcReg 15 18 14, .ifHead 14 (seqList [ .instr (.unpair 15 17 19 14), .ifHead 14 (seqList [
            unpackRegsProg 22 M.numRegs 19 14,
            .ifHead 14
              (seqList [ .instr (.copy 1 18), .instr (.clear 19), checkSpaceLeLoop 22 M.numRegs 18 19 14, .ifHead 14
                  (seqList [ .instr (.copy 17 19),
                    dispatchPCGo 19 (fun _ => .skip) (setBoolProg 14 false) 0 (M.code.length + 1)
                  ])
                  .skip
              ])
              .skip
          ])
          .skip
      ])
      .skip
  ]

/-- `ValidDet` for `decodeAndCheckCfgProg`. -/
theorem validDet_decodeAndCheckCfgProg {M : BQMachine} {srcReg : Nat} (hs : srcReg < 14) :
    ValidDet (22 + M.numRegs) (decodeAndCheckCfgProg M srcReg) := by
  refine ⟨validDet_unpadProg (by omega) (by omega) (by omega) (by omega), by omega, ?_, trivial⟩
  refine ⟨⟨⟨by omega, by omega, by omega, by omega⟩, Or.inl rfl⟩, by omega, ?_, trivial⟩
  refine ⟨validDet_unpackRegsProg le_rfl (by omega) (by omega), by omega, ?_, trivial⟩
  refine ⟨⟨⟨by omega, by omega⟩, Or.inl rfl⟩, ⟨by dsimp [Instr.regsBelow]; omega, Or.inl rfl⟩,
    validDet_checkSpaceLeLoop le_rfl (by omega) (by omega) (by omega), by omega, ?_, trivial⟩
  exact ⟨⟨⟨by omega, by omega⟩, Or.inl rfl⟩,
    validDet_dispatchPCGo (by omega) (validDet_setBoolProg (by omega) false) 0 (M.code.length + 1)
      (fun _ _ _ => trivial)⟩

/-- Exact `EvalSProg` specification of `decodeAndCheckCfgProg`. -/
theorem evalSProg_decodeAndCheckCfgProg (M : BQMachine) (A : Oracle) (srcReg S : Nat)
    (regs : List Word) (_hs : srcReg < 14) (hlen : regs.length = 22 + M.numRegs)
    (hS : getReg regs 1 = List.replicate S true) :
    ∃ regs' t s, regs'.length = 22 + M.numRegs ∧ (∀ r, (r < 14 ∨ r = 16) → getReg regs' r = getReg regs r) ∧
      getReg regs' 14 = [(decodePaddedCfg M S (getReg regs srcReg)).isSome] ∧
      (∀ c, decodePaddedCfg M S (getReg regs srcReg) = some c → getReg regs' 15 = encodeCfg c ∧
        getReg regs' 17 = List.replicate c.pc true ∧
        ∀ j, j < M.numRegs → getReg regs' (22 + j) = c.regs.getD j []) ∧
      regsSpace regs' ≤ 4 * regsSpace regs + 8 * (getReg regs srcReg).length + 4 * S + 16 ∧
      s ≤ 8 * regsSpace regs + 16 * (getReg regs srcReg).length + 8 * S + 32 ∧
      EvalSProg A (decodeAndCheckCfgProg M srcReg) regs (.cont regs' t s []) := by
  let pPc := seqList [.instr (.copy 17 19),
    dispatchPCGo 19 (fun _ => .skip) (setBoolProg 14 false) 0 (M.code.length + 1)]
  let pSp := seqList [.instr (.copy 1 18), .instr (.clear 19),
    checkSpaceLeLoop 22 M.numRegs 18 19 14, .ifHead 14 pPc .skip]
  let pUnp := seqList [unpackRegsProg 22 M.numRegs 19 14, .ifHead 14 pSp .skip]
  let pTop := seqList [.instr (.unpair 15 17 19 14), .ifHead 14 pUnp .skip]; set B := (getReg regs srcReg).length
  obtain ⟨r1, t1, s1, hlen1, h15_1, h14_1, h18_1, hoth1, hsp1, hs1, hev1⟩ :=
    evalSProg_unpadProg A srcReg 15 18 14 regs (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
  have hlt1 : ∀ r, (r < 14 ∨ r = 16) → getReg r1 r = getReg regs r := fun r hr =>
    hoth1 r (by omega) (by omega) (by omega)
  cases hunpad : unpadWordFront (getReg regs srcReg) with
  | none =>
      have h14n : getReg r1 14 = [false] := by rw [h14_1, hunpad]; rfl
      have hif := EvalSProg.ifHead_false_cont (pT := pTop)
        (fun _ h => by rw [h14n] at h; cases h) (EvalSProg.skip A r1)
      refine ⟨r1, _, _, by omega, hlt1, by simp [decodePaddedCfg, hunpad, h14n],
        fun _ hc => by simp [decodePaddedCfg, hunpad] at hc, by omega, ?_,
        by simpa [decodeAndCheckCfgProg, pTop, pUnp, pSp, pPc, seqList] using hev1.seq_cont hif⟩
      repeat (first | apply max_le | omega)
  | some e =>
      have h14t : getReg r1 14 = [true] := by rw [h14_1, hunpad]; rfl
      have h15e : getReg r1 15 = e := by rw [h15_1, hunpad]; rfl
      have he_le : e.length ≤ B := by
        have aux : ∀ (w e' : Word), unpadWordFront w = some e' → e'.length ≤ w.length := by
          intro w
          induction w with
          | nil => intro _ h; cases h
          | cons b rest ih =>
              intro e' h
              cases b with
              | true => simp [unpadWordFront] at h; subst h; simp
              | false => simp [unpadWordFront] at h; have := ih e' h; simp; omega
        exact aux _ _ hunpad
      have hunp_ev := EvalSProg.straight (A := A) (i := .unpair 15 17 19 14) rfl r1
      cases hu : unpairWord e with
      | none =>
          let r2 := setReg r1 14 [false]
          have hr2_eq : (execStraight (.unpair 15 17 19 14) r1).1 = r2 := by simp [execStraight, h15e, hu, r2]
          rw [hr2_eq] at hunp_ev
          have hsp2 : regsSpace r2 ≤ regsSpace r1 + 1 := by simpa [r2] using regsSpace_setReg_le r1 14 [false]
          have hif2 := EvalSProg.ifHead_false_cont (pT := pUnp)
            (fun _ h => by rw [getReg_setReg_self (by omega)] at h; cases h) (EvalSProg.skip A r2)
          have hall := hev1.seq_cont (EvalSProg.ifHead_true_cont (pF := .skip) h14t (hunp_ev.seq_cont hif2))
          refine ⟨r2, _, _, by simp [r2, hlen1, hlen],
            fun r hr => by rw [getReg_setReg_ne (by omega), hlt1 r hr],
            by rw [getReg_setReg_self (regs := r1) (by omega)]; simp [decodePaddedCfg, hunpad, decodeValidCfg, hu],
            fun _ hc => by simp [decodePaddedCfg, hunpad, decodeValidCfg, hu] at hc,
            by omega, ?_, by simpa [decodeAndCheckCfgProg, pTop, pUnp, pSp, pPc, seqList] using hall⟩
          repeat (first | apply max_le | omega)
      | some pr =>
          rcases pr with ⟨pcW, regsW⟩
          have hlen_pr : 2 * pcW.length + regsW.length + 1 = e.length := unpairWord_length_sum hu
          let r2 := setReg (setReg (setReg r1 17 pcW) 19 regsW) 14 [true]
          have hr2_eq : (execStraight (.unpair 15 17 19 14) r1).1 = r2 := by simp [execStraight, h15e, hu, r2]
          rw [hr2_eq] at hunp_ev
          have hsp2 : regsSpace r2 ≤ regsSpace r1 + pcW.length + regsW.length + 1 := by
            have ha := regsSpace_setReg_le r1 17 pcW; have hb := regsSpace_setReg_le (setReg r1 17 pcW) 19 regsW
            have hc := regsSpace_setReg_le (setReg (setReg r1 17 pcW) 19 regsW) 14 [true]
            dsimp [r2]; simp at hc; omega
          have hlen2 : r2.length = 22 + M.numRegs := by simp [r2, hlen1, hlen]
          have h14_2 : getReg r2 14 = [true] := getReg_setReg_self (by simp [hlen1, hlen]; omega) _
          have h19_2 : getReg r2 19 = regsW := by
            rw [getReg_setReg_ne (by omega), getReg_setReg_self (by simp [hlen1, hlen]; omega)]
          have h17_2 : getReg r2 17 = pcW := by
            rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
              getReg_setReg_self (by simp [hlen1, hlen]; omega)]
          have h15_2 : getReg r2 15 = e := by
            rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), h15e]
          have hlt2 : ∀ r, (r < 14 ∨ r = 16) → getReg r2 r = getReg regs r := fun r hr => by
            rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hlt1 r hr]
          obtain ⟨r3, t3, s3, hlen3, h14_3, hws3, hoth3, hsp3, hs3, hev3⟩ :=
            evalSProg_unpackRegsProg A 22 M.numRegs 19 14 r2 (by omega) (by omega) (by omega)
              (by omega) ⟨by omega, by omega⟩
          rw [h19_2] at h14_3 hws3 hsp3 hs3
          cases hdR : decodeRegs M.numRegs regsW with
          | none =>
              have h14_3f : getReg r3 14 = [false] := by rw [h14_3, hdR]; rfl
              have hif3 := EvalSProg.ifHead_false_cont (pT := pSp)
                (fun _ h => by rw [h14_3f] at h; cases h) (EvalSProg.skip A r3)
              have hall := hev1.seq_cont (EvalSProg.ifHead_true_cont (pF := .skip) h14t
                (hunp_ev.seq_cont (EvalSProg.ifHead_true_cont (pF := .skip) h14_2 (hev3.seq_cont hif3))))
              refine ⟨r3, _, _, by omega,
                fun r hr => (hoth3 r (by omega) (by omega) (Or.inl (by omega))).trans (hlt2 r hr),
                ?_, ?_, by omega, ?_,
                by simpa [decodeAndCheckCfgProg, pTop, pUnp, pSp, pPc, seqList] using hall⟩
              · rw [h14_3f]; simp only [decodePaddedCfg, hunpad, decodeValidCfg, hu, hdR]
                cases decodeUnaryLe M.code.length pcW <;> rfl
              · intro _ hc; simp only [decodePaddedCfg, hunpad, decodeValidCfg, hu, hdR] at hc
                cases hpcU : decodeUnaryLe M.code.length pcW <;> simp [hpcU] at hc
              · repeat apply max_le
                all_goals omega
          | some ws =>
              have h14_3t : getReg r3 14 = [true] := by rw [h14_3, hdR]; rfl
              obtain ⟨_, hregs3⟩ := hws3 ws hdR; obtain ⟨hwsLen, hwsEnc⟩ := decodeRegs_some_iff.mp hdR
              have hlt3 : ∀ r, (r < 14 ∨ r = 16) → getReg r3 r = getReg regs r := fun r hr =>
                (hoth3 r (by omega) (by omega) (Or.inl (by omega))).trans (hlt2 r hr)
              have h15_3 : getReg r3 15 = e := (hoth3 15 (by omega) (by omega) (Or.inl (by omega))).trans h15_2
              have h17_3 : getReg r3 17 = pcW := (hoth3 17 (by omega) (by omega) (Or.inl (by omega))).trans h17_2
              let r4 := setReg r3 18 (List.replicate S true); let r5 := setReg r4 19 []
              have h4 : EvalSProg A (.instr (.copy 1 18)) r3
                  (.cont r4 (S + 1) (max (regsSpace r3) (regsSpace r4)) []) := by
                have hg : getReg r3 1 = List.replicate S true := (hlt3 1 (Or.inl (by omega))).trans hS
                simpa [execStraight, hg, r4] using EvalSProg.straight (A := A) (i := .copy 1 18) rfl r3
              have h5 : EvalSProg A (.instr (.clear 19)) r4
                  (.cont r5 1 (max (regsSpace r4) (regsSpace r5)) []) := by
                simpa [execStraight, r5] using EvalSProg.straight (A := A) (i := .clear 19) rfl r4
              have hsp4 : regsSpace r4 ≤ regsSpace r3 + S := by
                simpa [r4] using regsSpace_setReg_le r3 18 (List.replicate S true)
              have hsp5 : regsSpace r5 ≤ regsSpace r4 := regsSpace_setReg_le_of_le r4 19 [] (by simp)
              have hlen5 : r5.length = 22 + M.numRegs := by simp [r5, r4, hlen3, hlen2]
              obtain ⟨r6, t6, s6, hlen6, h19_6, _, h14_6, hoth6, hsp6, hs6, hev6⟩ :=
                evalSProg_checkSpaceLeLoop A 22 M.numRegs 18 19 14 r5
                  (by omega) (by omega) (by omega) (by omega)
                  (by omega) (by omega) (by omega) ⟨by omega, by omega, by omega⟩
                  (getReg_setReg_self (by simp [r4, hlen3, hlen2]; omega) []) true
                  (by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), h14_3t])
              have hsum_ws : ((List.range M.numRegs).map (fun j => (getReg r5 (22 + j)).length)).sum =
                  regsSpace ws := by
                have hmap : (List.range M.numRegs).map (fun j => (getReg r5 (22 + j)).length) =
                    ws.map List.length := by
                  apply List.ext_getElem
                  · simp [hwsLen]
                  · intro j hj1 hj2; simp only [List.getElem_map, List.getElem_range]
                    rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
                      hregs3 j (by simp at hj1; exact hj1)]
                    simp [List.getD_eq_getElem?_getD, show j < ws.length by simpa using hj2]
                rw [hmap]; rfl
              have h18_5 : (getReg r5 18).length = S := by
                rw [getReg_setReg_ne (by omega), getReg_setReg_self (by rw [hlen3, hlen2]; omega),
                  List.length_replicate]
              rw [hsum_ws, h18_5, Bool.true_and] at h14_6
              have hlt6 : ∀ r, (r < 14 ∨ r = 16) → getReg r6 r = getReg regs r := fun r hr => by
                rw [hoth6 r (by omega) (by omega) (by omega), getReg_setReg_ne (by omega),
                  getReg_setReg_ne (by omega), hlt3 r hr]
              have h15_6 : getReg r6 15 = e := by
                rw [hoth6 15 (by omega) (by omega) (by omega), getReg_setReg_ne (by omega),
                  getReg_setReg_ne (by omega), h15_3]
              have h17_6 : getReg r6 17 = pcW := by
                rw [hoth6 17 (by omega) (by omega) (by omega), getReg_setReg_ne (by omega),
                  getReg_setReg_ne (by omega), h17_3]
              have hregs6 : ∀ j, j < M.numRegs → getReg r6 (22 + j) = ws.getD j [] := fun j hj => by
                rw [hoth6 (22 + j) (by omega) (by omega) (by omega), getReg_setReg_ne (by omega),
                  getReg_setReg_ne (by omega), hregs3 j hj]
              by_cases hspOK : regsSpace ws ≤ S
              · have h14_6t : getReg r6 14 = [true] := by simp [h14_6, hspOK]
                let r7 := setReg r6 19 pcW
                have h7 : EvalSProg A (.instr (.copy 17 19)) r6
                    (.cont r7 (pcW.length + 1) (max (regsSpace r6) (regsSpace r7)) []) := by
                  simpa [execStraight, h17_6, r7] using EvalSProg.straight (A := A) (i := .copy 17 19) rfl r6
                have hsp7 : regsSpace r7 ≤ regsSpace r6 + pcW.length := regsSpace_setReg_le r6 19 pcW
                have hlen7 : r7.length = 22 + M.numRegs := by simp [r7, hlen6, hlen5]
                cases hpcU : decodeUnaryLe M.code.length pcW with
                | some pc =>
                    obtain ⟨hpcLe, hpcRep⟩ := decodeUnaryLe_some_iff.mp hpcU
                    obtain ⟨t8, s8, hs8, hev8⟩ := evalSProg_dispatchPCGo_valid (A := A) (pcReg := 19)
                        (onPC := fun _ => .skip) (onBad := setBoolProg 14 false)
                        (cur := 0) (rem := M.code.length + 1) (pc := pc) (regs := r7)
                        (by omega) (by omega)
                        (by rw [getReg_setReg_self (by omega), hpcRep])
                        (EvalSProg.skip A (setReg r7 19 []))
                    let r8 := setReg r7 19 []
                    have hsp8 : regsSpace r8 ≤ regsSpace r7 := regsSpace_setReg_le_of_le r7 19 [] (by simp)
                    have hif_pc := EvalSProg.ifHead_true_cont (pF := .skip) h14_6t (h7.seq_cont hev8)
                    have hall := hev1.seq_cont (EvalSProg.ifHead_true_cont (pF := .skip) h14t
                      (hunp_ev.seq_cont (EvalSProg.ifHead_true_cont (pF := .skip) h14_2
                        (hev3.seq_cont (EvalSProg.ifHead_true_cont (pF := .skip) h14_3t
                          (h4.seq_cont (h5.seq_cont (hev6.seq_cont hif_pc))))))))
                    have hdec_eq : decodePaddedCfg M S (getReg regs srcReg) = some ⟨pc, ws⟩ := by
                      simp [decodePaddedCfg, hunpad, decodeValidCfg, hu, hpcU, hdR, hspOK]
                    refine ⟨r8, _, _, by simp [r8, hlen7],
                      fun r hr => by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hlt6 r hr],
                      by rw [hdec_eq, getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), h14_6t]; rfl,
                      fun c hc => ?_, by omega, ?_, by simpa [decodeAndCheckCfgProg, seqList] using hall⟩
                    · rw [hdec_eq, Option.some.injEq] at hc; subst hc; refine ⟨?_, ?_, ?_⟩
                      · rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), h15_6]
                        dsimp only [encodeCfg]; rw [← hpcRep, hwsEnc]; exact unpairWord_sound hu
                      · rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), h17_6, hpcRep]
                      · intro j hj; rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hregs6 j hj]
                    · dsimp only [r8] at hsp8 ⊢
                      repeat (first | apply max_le | omega)
                | none =>
                    have hNone : ∀ pc, pc < M.code.length + 1 → getReg r7 19 ≠ List.replicate pc true := by
                      intro pc hlt heq; rw [getReg_setReg_self (by rw [hlen6, hlen5]; omega)] at heq
                      have := (decodeUnaryLe_some_iff (maxPC := M.code.length)).mpr ⟨by omega, heq⟩
                      rw [hpcU] at this; cases this
                    obtain ⟨r8, t8, s8, hlen8, ⟨h14_8, hlt8⟩, hsp8, hs8, hev8⟩ :=
                      evalSProg_dispatchPCGo_invalid (A := A) (pcReg := 19)
                        (onPC := fun _ => .skip) (onBad := setBoolProg 14 false)
                        (cur := 0) (rem := M.code.length + 1) (regs := r7)
                        (P := fun rr => getReg rr 14 = [false] ∧ ∀ r, (r < 14 ∨ r = 16) → getReg rr r = getReg regs r)
                        (S' := regsSpace r7 + 2) (by omega) hNone
                        (fun rr hlenr hagr hspr => by
                          have hevB := evalSProg_setBoolProg A 14 false rr (by omega)
                          have hspB0 : regsSpace (setReg rr 14 []) ≤ regsSpace rr :=
                            regsSpace_setReg_le_of_le rr 14 [] (by simp)
                          have hspB1 : regsSpace (setReg rr 14 [false]) ≤ regsSpace rr + 1 := by
                            simpa using regsSpace_setReg_le rr 14 [false]
                          refine ⟨setReg rr 14 [false], 2, _, by simp [hlenr],
                            ⟨getReg_setReg_self (by omega) _, fun r hr => by
                              rw [getReg_setReg_ne (by omega), hagr r (by omega),
                                getReg_setReg_ne (by omega), hlt6 r hr]⟩,
                            by omega, by repeat apply max_le <;> omega, hevB⟩)
                    have hif_pc := EvalSProg.ifHead_true_cont (pF := .skip) h14_6t (h7.seq_cont hev8)
                    have hall := hev1.seq_cont (EvalSProg.ifHead_true_cont (pF := .skip) h14t
                      (hunp_ev.seq_cont (EvalSProg.ifHead_true_cont (pF := .skip) h14_2
                        (hev3.seq_cont (EvalSProg.ifHead_true_cont (pF := .skip) h14_3t
                          (h4.seq_cont (h5.seq_cont (hev6.seq_cont hif_pc))))))))
                    have hdec_eq : decodePaddedCfg M S (getReg regs srcReg) = none := by
                      simp [decodePaddedCfg, hunpad, decodeValidCfg, hu, hpcU]
                    refine ⟨r8, _, _, by omega, hlt8, by rw [hdec_eq, h14_8]; rfl,
                      fun _ hc => (by rw [hdec_eq] at hc; cases hc), by omega, ?_,
                      by simpa [decodeAndCheckCfgProg, pTop, pUnp, pSp, pPc, seqList] using hall⟩
                    repeat (first | apply max_le | omega)
              · have h14_6f : getReg r6 14 = [false] := by simp [h14_6, hspOK]
                have hif_sp := EvalSProg.ifHead_false_cont (pT := pPc)
                  (fun _ h => by rw [h14_6f] at h; cases h) (EvalSProg.skip A r6)
                have hall := hev1.seq_cont (EvalSProg.ifHead_true_cont (pF := .skip) h14t
                  (hunp_ev.seq_cont (EvalSProg.ifHead_true_cont (pF := .skip) h14_2
                    (hev3.seq_cont (EvalSProg.ifHead_true_cont (pF := .skip) h14_3t
                      (h4.seq_cont (h5.seq_cont (hev6.seq_cont hif_sp))))))))
                have hdec_eq : decodePaddedCfg M S (getReg regs srcReg) = none := by
                  simp only [decodePaddedCfg, hunpad, decodeValidCfg, hu, hdR]
                  cases decodeUnaryLe M.code.length pcW <;> simp [hspOK]
                refine ⟨r6, _, _, by omega, hlt6, by rw [hdec_eq, h14_6f]; rfl,
                  fun _ hc => (by rw [hdec_eq] at hc; cases hc), by omega, ?_,
                  by simpa [decodeAndCheckCfgProg, pTop, pUnp, pSp, pPc, seqList] using hall⟩
                repeat (first | apply max_le | omega)

/-- Check whether register `4` (`vLoopReg`) encodes an accepting configuration of `M`, writing
`[isAcceptingPadded M S (get 4)]` to register `14` and clearing all scratch registers `≥ 15`. -/
def isAcceptingProg (M : BQMachine) : SProg :=
  seqList [ decodeAndCheckCfgProg M 4, .ifHead 14 (dispatchPCGo 17
        (fun pc => if M.code[pc]? = some (.halt true) then .skip else setBoolProg 14 false)
        (setBoolProg 14 false) 0 (M.code.length + 1))
      .skip,
    clearFromProg 15 (7 + M.numRegs)
  ]

/-- `ValidDet` for `isAcceptingProg`. -/
theorem validDet_isAcceptingProg (M : BQMachine) :
    ValidDet (22 + M.numRegs) (isAcceptingProg M) := by
  refine ⟨validDet_decodeAndCheckCfgProg (by omega), ⟨by omega, ?_, trivial⟩, validDet_clearFromProg (by omega)⟩
  refine validDet_dispatchPCGo (by omega) (validDet_setBoolProg (by omega) false) 0 (M.code.length + 1) ?_
  intro pc _ _; split_ifs
  · trivial
  · exact validDet_setBoolProg (by omega) false

/-- Exact `EvalSProg` specification of `isAcceptingProg` when registers `≥ 15` start empty. -/
theorem evalSProg_isAcceptingProg (M : BQMachine) (A : Oracle) (S : Nat) (regs : List Word)
    (hlen : regs.length = 22 + M.numRegs)
    (hS : getReg regs 1 = List.replicate S true)
    (hclr0 : ∀ r, 15 ≤ r → getReg regs r = []) :
    ∃ t s, s ≤ 12 * regsSpace regs + 24 * (getReg regs 4).length + 12 * S + 48 ∧ EvalSProg A (isAcceptingProg M) regs
        (.cont (setReg regs 14 [isAcceptingPadded M S (getReg regs 4)]) t s []) := by
  obtain ⟨r1, t1, s1, hlen1, hlt1, h14_1, hdec1, hsp1, hs1, hev1⟩ :=
    evalSProg_decodeAndCheckCfgProg M A 4 S regs (by omega) hlen hS
  have hfinish : ∀ (r2 : List Word) (t2 s2 : Nat), r2.length = 22 + M.numRegs →
      (∀ r < 14, getReg r2 r = getReg regs r) →
      getReg r2 14 = [isAcceptingPadded M S (getReg regs 4)] →
      regsSpace r2 ≤ 4 * regsSpace regs + 8 * (getReg regs 4).length + 4 * S + 20 →
      s2 ≤ 10 * regsSpace regs + 20 * (getReg regs 4).length + 10 * S + 44 →
      EvalSProg A (.ifHead 14 (dispatchPCGo 17
          (fun pc => if M.code[pc]? = some (.halt true) then .skip else setBoolProg 14 false)
          (setBoolProg 14 false) 0 (M.code.length + 1)) .skip) r1 (.cont r2 t2 s2 []) →
      ∃ t s, s ≤ 12 * regsSpace regs + 24 * (getReg regs 4).length + 12 * S + 48 ∧
        EvalSProg A (isAcceptingProg M) regs
          (.cont (setReg regs 14 [isAcceptingPadded M S (getReg regs 4)]) t s []) := by
    intro r2 t2 s2 hlen2 hlt2 h14_2 hsp2 hs2 hev2
    obtain ⟨r3, t3, hlen3, hclr3, hpres3, hsp3, _, hev3⟩ := evalSProg_clearFromProg A 15 (7 + M.numRegs) r2 (by omega)
    have hr3_eq : r3 = setReg regs 14 [isAcceptingPadded M S (getReg regs 4)] := by
      apply List.ext_getElem
      · simp [hlen3, hlen2, hlen]
      · intro i hi1 hi2
        have hget : ∀ (l : List Word) (j : Nat) (hj : j < l.length), l[j] = getReg l j :=
          fun l j hj => by simp [getReg, List.getD_eq_getElem?_getD, hj]
        rw [hget _ i hi1, hget _ i hi2]
        by_cases h14 : i = 14
        · subst h14; rw [hpres3 14 (Or.inl (by omega)), h14_2, getReg_setReg_self (by omega)]
        · rw [getReg_setReg_ne (Ne.symm h14)]
          by_cases hlt : i < 14
          · rw [hpres3 i (Or.inl (by omega)), hlt2 i hlt]
          · rw [hclr3 i (by omega) (by omega), hclr0 i (by omega)]
    have hall := hev1.seq_cont (hev2.seq_cont hev3); rw [hr3_eq] at hall
    refine ⟨_, _, ?_, by simpa [isAcceptingProg, seqList] using hall⟩
    repeat (first | apply max_le | omega)
  cases hdec : decodePaddedCfg M S (getReg regs 4) with
  | none =>
      have h14f : getReg r1 14 = [false] := by rw [h14_1, hdec]; rfl
      exact hfinish r1 _ _ hlen1 (fun r hr => hlt1 r (Or.inl hr)) (by simp [isAcceptingPadded, hdec, h14f]) (by omega)
        (by repeat apply max_le <;> omega)
        (EvalSProg.ifHead_false_cont (pT := _) (fun _ h => by rw [h14f] at h; cases h) (EvalSProg.skip A r1))
  | some c =>
      have h14t : getReg r1 14 = [true] := by rw [h14_1, hdec]; rfl
      obtain ⟨_, h17_1, _⟩ := hdec1 c hdec
      have hcValid : ValidCfg M S c := by
        unfold decodePaddedCfg at hdec
        cases hu : unpadWordFront (getReg regs 4) with
        | none => simp [hu] at hdec
        | some e => simp [hu] at hdec; exact (decodeValidCfg_some_iff.mp hdec).1
      by_cases hacc : M.code[c.pc]? = some (.halt true)
      · obtain ⟨tD, sD, hsD, hevD⟩ := evalSProg_dispatchPCGo_valid (A := A) (pcReg := 17)
            (onPC := fun pc => if M.code[pc]? = some (.halt true) then .skip else setBoolProg 14 false)
            (onBad := setBoolProg 14 false) (cur := 0) (rem := M.code.length + 1) (pc := c.pc)
            (regs := r1) (by omega) (by have := hcValid.1; omega) h17_1
            (by simpa [hacc] using EvalSProg.skip A (setReg r1 17 []))
        have hsp_r2 : regsSpace (setReg r1 17 []) ≤ regsSpace r1 := regsSpace_setReg_le_of_le r1 17 [] (by simp)
        exact hfinish (setReg r1 17 []) _ _ (by simp [hlen1])
          (fun r hr => by rw [getReg_setReg_ne (by omega), hlt1 r (Or.inl hr)])
          (by rw [getReg_setReg_ne (by omega), h14t]; simp [isAcceptingPadded, hdec, hacc])
          (by omega) (by repeat apply max_le <;> omega)
          (EvalSProg.ifHead_true_cont (pF := .skip) h14t hevD)
      · have hevB := evalSProg_setBoolProg A 14 false (setReg r1 17 []) (by simp [hlen1]; omega)
        obtain ⟨tD, sD, hsD, hevD⟩ := evalSProg_dispatchPCGo_valid (A := A) (pcReg := 17)
            (onPC := fun pc => if M.code[pc]? = some (.halt true) then .skip else setBoolProg 14 false)
            (onBad := setBoolProg 14 false) (cur := 0) (rem := M.code.length + 1) (pc := c.pc)
            (regs := r1) (by omega) (by have := hcValid.1; omega) h17_1
            (by simpa [hacc] using hevB)
        have hsp_r17 : regsSpace (setReg r1 17 []) ≤ regsSpace r1 := regsSpace_setReg_le_of_le r1 17 [] (by simp)
        have hsp_clr : regsSpace (setReg (setReg r1 17 []) 14 []) ≤ regsSpace (setReg r1 17 []) :=
          regsSpace_setReg_le_of_le _ 14 [] (by simp)
        have hsp_r2 : regsSpace (setReg (setReg r1 17 []) 14 [false]) ≤ regsSpace r1 + 1 := by
          have := regsSpace_setReg_le (setReg r1 17 []) 14 [false]; simp at this; omega
        exact hfinish (setReg (setReg r1 17 []) 14 [false]) _ _ (by simp [hlen1])
          (fun r hr => by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hlt1 r (Or.inl hr)])
          (by rw [getReg_setReg_self (by simp [hlen1]; omega)]; simp [isAcceptingPadded, hdec, hacc])
          (by omega) (by repeat apply max_le <;> omega)
          (EvalSProg.ifHead_true_cont (pF := .skip) h14t hevD)

/-- Check whether `encodeCfg ⟨pc', regs[22 .. 22 + M.numRegs - 1]⟩` equals register `16` (`vDecReg`),
writing `[Bool]` into register `14` (`okReg`). -/
def checkNextEqProg (M : BQMachine) (pc' : Nat) : SProg :=
  seqList [ packRegsLoop 22 M.numRegs 18, constUnaryProg pc' 20, .instr (.pair 20 18 19), .instr (.eq 19 16 14) ]

/-- `ValidDet` for `checkNextEqProg`. -/
theorem validDet_checkNextEqProg (M : BQMachine) (pc' : Nat) :
    ValidDet (22 + M.numRegs) (checkNextEqProg M pc') :=
  ⟨validDet_packRegsLoop le_rfl (by omega), validDet_constUnaryProg (by omega),
    ⟨⟨by omega, by omega, by omega⟩, Or.inl rfl⟩, ⟨⟨by omega, by omega, by omega⟩, Or.inl rfl⟩⟩

/-- Exact `EvalSProg` specification of `checkNextEqProg`. -/
theorem evalSProg_checkNextEqProg (M : BQMachine) (A : Oracle) (pc' : Nat) (regs : List Word)
    (hlen : regs.length = 22 + M.numRegs) :
    ∃ regs' t s, regs'.length = 22 + M.numRegs ∧ (∀ r < 14, getReg regs' r = getReg regs r) ∧
      getReg regs' 16 = getReg regs 16 ∧
      (∀ j, j < M.numRegs → getReg regs' (22 + j) = getReg regs (22 + j)) ∧
      getReg regs' 14 =
        [encodeCfg ⟨pc', (List.range M.numRegs).map (fun j => getReg regs (22 + j))⟩ == getReg regs 16] ∧
      regsSpace regs' ≤ 10 * regsSpace regs + 4 * pc' + 4 * M.numRegs + 8 ∧
      s ≤ 10 * regsSpace regs + 4 * pc' + 4 * M.numRegs + 8 ∧
      EvalSProg A (checkNextEqProg M pc') regs (.cont regs' t s []) := by
  set ws := (List.range M.numRegs).map (fun j => getReg regs (22 + j))
  obtain ⟨t1, s1, hs1, hev1⟩ := evalSProg_packRegsLoop A 22 M.numRegs 18 regs (by omega) (by omega) (by omega)
  let r1 := setReg regs 18 (encodeRegs ws)
  have hsp1 : regsSpace r1 ≤ 3 * regsSpace regs + M.numRegs := by
    have hws_sp : regsSpace ws ≤ regsSpace regs := by
      rw [regsSpace_eq_foldl regs]
      have hsub : ∀ (m : Nat), m ≤ M.numRegs → regsSpace ((List.range m).map (fun j => getReg regs (22 + j))) ≤
          (List.range (22 + m)).foldl (fun acc i => acc + (getReg regs i).length) 0 := by
        intro m hm
        induction m with
        | zero => simp [regsSpace]
        | succ m ihm =>
            rw [List.range_succ, List.map_append, List.map_singleton, regsSpace,
              List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
              show 22 + (m + 1) = (22 + m) + 1 by omega, List.range_succ, List.foldl_append]
            simp only [List.foldl_cons, List.foldl_nil]; have := ihm (by omega); dsimp [regsSpace] at this; omega
      have h1 := hsub M.numRegs le_rfl; rw [hlen]; exact h1
    have := regsSpace_setReg_le regs 18 (encodeRegs ws); rw [encodeRegs_length] at this
    have hlen_ws : ws.length = M.numRegs := by simp [ws]
    dsimp only [r1]; omega
  obtain ⟨t2, s2, _, hs2, hev2⟩ := evalSProg_constUnaryProg A pc' 20 r1 (by simp [r1, hlen]; omega)
  let r2 := setReg r1 20 (List.replicate pc' true)
  have hsp2 : regsSpace r2 ≤ regsSpace r1 + pc' := by
    simpa [r2] using regsSpace_setReg_le r1 20 (List.replicate pc' true)
  have h20_2 : getReg r2 20 = List.replicate pc' true := getReg_setReg_self (by simp [r1, hlen]; omega) _
  have h18_2 : getReg r2 18 = encodeRegs ws := by rw [getReg_setReg_ne (by omega), getReg_setReg_self (by omega)]
  let r3 := setReg r2 19 (encodeCfg ⟨pc', ws⟩)
  have h3 : EvalSProg A (.instr (.pair 20 18 19)) r2
      (.cont r3 (2 * (List.replicate pc' true).length + (encodeRegs ws).length + 2)
        (max (regsSpace r2) (regsSpace r3)) []) := by
    simpa [execStraight, h20_2, h18_2, r3, encodeCfg] using EvalSProg.straight (A := A) (i := .pair 20 18 19) rfl r2
  have hsp3 : regsSpace r3 ≤ regsSpace r2 + 2 * pc' + 2 * regsSpace regs + M.numRegs + 1 := by
    have h1 := regsSpace_setReg_le r2 19 (encodeCfg ⟨pc', ws⟩); rw [encodeCfg_length] at h1
    have hws_len : ws.length = M.numRegs := by simp [ws]
    have hws_sp : (⟨pc', ws⟩ : Cfg).space ≤ regsSpace regs := by
      have : regsSpace ws ≤ regsSpace regs := by
        rw [regsSpace_eq_foldl regs]
        have hsub : ∀ (m : Nat), m ≤ M.numRegs → regsSpace ((List.range m).map (fun j => getReg regs (22 + j))) ≤
            (List.range (22 + m)).foldl (fun acc i => acc + (getReg regs i).length) 0 := by
          intro m hm
          induction m with
          | zero => simp [regsSpace]
          | succ m ihm =>
              rw [List.range_succ, List.map_append, List.map_singleton, regsSpace,
                List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
                show 22 + (m + 1) = (22 + m) + 1 by omega, List.range_succ, List.foldl_append]
              simp only [List.foldl_cons, List.foldl_nil]; have := ihm (by omega); dsimp [regsSpace] at this; omega
        have := hsub M.numRegs le_rfl; rw [hlen]; exact this
      exact this
    dsimp only [r3] at h1 ⊢; omega
  have h19_3 : getReg r3 19 = encodeCfg ⟨pc', ws⟩ := getReg_setReg_self (by simp [r2, r1, hlen]; omega) _
  have h16_3 : getReg r3 16 = getReg regs 16 := by
    rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega)]
  let r4 := setReg r3 14 [encodeCfg ⟨pc', ws⟩ == getReg regs 16]
  have h4 : EvalSProg A (.instr (.eq 19 16 14)) r3
      (.cont r4 ((encodeCfg ⟨pc', ws⟩).length + (getReg regs 16).length + 1)
        (max (regsSpace r3) (regsSpace r4)) []) := by
    simpa [execStraight, h19_3, h16_3, r4] using EvalSProg.straight (A := A) (i := .eq 19 16 14) rfl r3
  have hsp4 : regsSpace r4 ≤ regsSpace r3 + 1 := by
    simpa [r4] using regsSpace_setReg_le r3 14 [encodeCfg ⟨pc', ws⟩ == getReg regs 16]
  refine ⟨r4, _, _, by simp [r4, r3, r2, r1, hlen],
    fun r hr => by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
      getReg_setReg_ne (by omega), getReg_setReg_ne (by omega)],
    by rw [getReg_setReg_ne (by omega), h16_3],
    fun j hj => by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
      getReg_setReg_ne (by omega), getReg_setReg_ne (by omega)],
    getReg_setReg_self (by simp [r3, r2, r1, hlen]; omega) _, by omega, ?_,
    by simpa [checkNextEqProg, seqList] using hev1.seq_cont (hev2.seq_cont (h3.seq_cont h4))⟩
  repeat (first | apply max_le | omega)

/-- Static single-step check of `M` at program counter `pc` against target encoding in register `16`. -/
def stepCheckAtPC (M : BQMachine) (pc : Nat) : SProg :=
  match M.code[pc]? with
  | none => setBoolProg 14 false
  | some (.halt _) => setBoolProg 14 false
  | some (.jz r t) => .ifEmpty (22 + r) (checkNextEqProg M t) (checkNextEqProg M (pc + 1))
  | some (.jtrue r t) => .ifHead (22 + r) (checkNextEqProg M t) (checkNextEqProg M (pc + 1))
  | some (.jmp t) => checkNextEqProg M t
  | some (.query q t) => .queryBranch (22 + q) (checkNextEqProg M t) (checkNextEqProg M (pc + 1))
  | some (.nondet t) => .seq (checkNextEqProg M (pc + 1)) (.ifHead 14 .skip (checkNextEqProg M t))
  | some i => .seq (.instr (relocInstr 22 0 i)) (checkNextEqProg M (pc + 1))

/-- `ValidDet` for `stepCheckAtPC`. -/
theorem validDet_stepCheckAtPC {M : BQMachine} (hwf : M.WellFormed) (pc : Nat) :
    ValidDet (22 + M.numRegs) (stepCheckAtPC M pc) := by
  unfold stepCheckAtPC
  cases hi : M.code[pc]? with
  | none => exact validDet_setBoolProg (by omega) false
  | some i =>
      have hrb := hwf.2.1 i (List.mem_of_getElem? hi)
      cases i <;> dsimp only [Instr.regsBelow] at hrb
      · exact ⟨⟨by simp [relocInstr, Instr.regsBelow]; omega, Or.inl rfl⟩, validDet_checkNextEqProg M _⟩
      · exact ⟨⟨by simp [relocInstr, Instr.regsBelow]; omega, Or.inl rfl⟩, validDet_checkNextEqProg M _⟩
      · exact ⟨⟨by simp [relocInstr, Instr.regsBelow]; omega, Or.inl rfl⟩, validDet_checkNextEqProg M _⟩
      · exact ⟨⟨by simp [relocInstr, Instr.regsBelow]; omega, Or.inl rfl⟩, validDet_checkNextEqProg M _⟩
      · exact ⟨⟨by simp [relocInstr, Instr.regsBelow]; omega, Or.inl rfl⟩, validDet_checkNextEqProg M _⟩
      · exact ⟨⟨by simp [relocInstr, Instr.regsBelow]; omega, Or.inl rfl⟩, validDet_checkNextEqProg M _⟩
      · exact ⟨⟨by simp [relocInstr, Instr.regsBelow]; omega, Or.inl rfl⟩, validDet_checkNextEqProg M _⟩
      · exact ⟨⟨by simp [relocInstr, Instr.regsBelow]; omega, Or.inl rfl⟩, validDet_checkNextEqProg M _⟩
      · exact ⟨⟨by simp [relocInstr, Instr.regsBelow]; omega, Or.inl rfl⟩, validDet_checkNextEqProg M _⟩
      · exact ⟨by omega, validDet_checkNextEqProg M _, validDet_checkNextEqProg M _⟩
      · exact ⟨by omega, validDet_checkNextEqProg M _, validDet_checkNextEqProg M _⟩
      · exact validDet_checkNextEqProg M _
      · exact ⟨by omega, validDet_checkNextEqProg M _, validDet_checkNextEqProg M _⟩
      · exact ⟨validDet_checkNextEqProg M _, by omega, trivial, validDet_checkNextEqProg M _⟩
      · exact validDet_setBoolProg (by omega) false

/-- Straight-line instruction relocation simulation inside registers `22 .. 22 + M.numRegs - 1`. -/
theorem evalSProg_relocStraight {M : BQMachine} {A : Oracle} {i : Instr} {c : Cfg}
    {regs : List Word}
    (hs : isStraightLine i = true) (hrb : i.regsBelow M.numRegs)
    (hlen : regs.length = 22 + M.numRegs) (hclen : c.regs.length = M.numRegs)
    (hmatch : ∀ j, j < M.numRegs → getReg regs (22 + j) = c.regs.getD j []) :
    ∃ regs1 t1 s1, regs1.length = 22 + M.numRegs ∧ (∀ r < 22, getReg regs1 r = getReg regs r) ∧
      (∀ j, j < M.numRegs → getReg regs1 (22 + j) = (execStraight i c.regs).1.getD j []) ∧
      regsSpace regs1 ≤ 4 * regsSpace regs + 4 ∧
      s1 ≤ 4 * regsSpace regs + 4 ∧
      EvalSProg A (.instr (relocInstr 22 0 i)) regs (.cont regs1 t1 s1 []) := by
  have hrelS : isStraightLine (relocInstr 22 0 i) = true := by
    cases i <;> simp [isStraightLine, relocInstr] at hs ⊢
  have hev := EvalSProg.straight (A := A) (i := relocInstr 22 0 i) hrelS regs
  have hget : ∀ (l : List Word) (j : Nat), l.getD j [] = getReg l j := fun _ _ => rfl
  have hup1 : ∀ (ws : List Word) (d : Nat) (hd : d < M.numRegs) (w : Word), ws.length = M.numRegs →
      (∀ j, j < M.numRegs → getReg regs (22 + j) = ws.getD j []) →
      (∀ j, j < M.numRegs → getReg (setReg regs (22 + d) w) (22 + j) = (setReg ws d w).getD j []) := by
    intro ws d hd w hwl hm j hj; rw [hget]
    by_cases hjd : j = d
    · subst hjd; rw [getReg_setReg_self (by omega), getReg_setReg_self (by omega)]
    · rw [getReg_setReg_ne (by omega), getReg_setReg_ne (Ne.symm hjd), hm j hj, hget]
  cases i with
  | jz _ _ | jtrue _ _ | jmp _ | query _ _ | nondet _ | halt _ => simp [isStraightLine] at hs
  | push r b =>
      dsimp [Instr.regsBelow] at hrb; have hr : getReg regs (22 + r) = getReg c.regs r := hmatch r hrb
      have hsp := regsSpace_push_le regs (22 + r) b
      refine ⟨_, _, _, by simp [execStraight, relocInstr, hlen],
        fun idx hi => by simp [execStraight, relocInstr]; exact getReg_setReg_ne (by omega) _,
        fun j hj => by
          simpa [execStraight, relocInstr, Nat.add_comm r 22, hr] using
            hup1 c.regs r hrb (b :: getReg c.regs r) hclen hmatch j hj,
        by simp [execStraight, relocInstr, Nat.add_comm r 22]; omega, ?_, hev⟩
      simp only [execStraight, relocInstr, Nat.add_comm r 22]; exact max_le (by omega) (by omega)
  | pop s d =>
      dsimp [Instr.regsBelow] at hrb; have hsEq : getReg regs (22 + s) = getReg c.regs s := hmatch s hrb.1
      cases hgetS : getReg c.regs s with
      | nil =>
          refine ⟨regs, _, _, hlen, fun _ _ => rfl,
            fun j hj => by simpa [execStraight, relocInstr, hgetS] using hmatch j hj,
            by omega, ?_,
            by simpa [execStraight, relocInstr, Nat.add_comm s 22, hsEq, hgetS] using hev⟩
          omega
      | cons b rest =>
          let r1 := setReg regs (22 + s) rest; let r2 := setReg r1 (22 + d) (b :: getReg r1 (22 + d))
          have hsp1 : regsSpace r1 ≤ regsSpace regs :=
            regsSpace_setReg_le_of_le regs (22 + s) rest (by rw [hsEq, hgetS]; simp)
          have hsp2 : regsSpace r2 ≤ regsSpace r1 + 1 := regsSpace_push_le r1 (22 + d) b
          have hm1 := hup1 c.regs s hrb.1 rest hclen hmatch
          have hdEq : getReg r1 (22 + d) = getReg (setReg c.regs s rest) d := hm1 d hrb.2
          have hm2 : ∀ j, j < M.numRegs →
              getReg r2 (22 + j) =
                (setReg (setReg c.regs s rest) d (b :: getReg (setReg c.regs s rest) d)).getD j [] := by
            intro j hj; rw [hget]
            by_cases hjd : j = d
            · subst hjd; rw [getReg_setReg_self (by simp [r1, hlen]; omega),
                getReg_setReg_self (by simp [hclen]; omega), hdEq]
            · rw [getReg_setReg_ne (by omega), getReg_setReg_ne (Ne.symm hjd), hm1 j hj, hget]
          refine ⟨r2, _, _, by simp [r2, r1, hlen],
            fun idx hi => by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega)],
            fun j hj => by simpa [execStraight, hgetS] using hm2 j hj,
            by omega, ?_,
            by simpa [execStraight, relocInstr, Nat.add_comm s 22, Nat.add_comm d 22, hsEq, hgetS, r1, r2] using hev⟩
          dsimp only [r1, r2] at hsp1 hsp2 ⊢; exact max_le (by omega) (by omega)
  | drop r =>
      dsimp [Instr.regsBelow] at hrb; have hr : getReg regs (22 + r) = getReg c.regs r := hmatch r hrb
      have hsp := regsSpace_setReg_le_of_le regs (22 + r) (getReg regs (22 + r)).tail (by simp)
      refine ⟨_, _, _, by simp [execStraight, relocInstr, hlen],
        fun idx hi => by simp [execStraight, relocInstr]; exact getReg_setReg_ne (by omega) _,
        fun j hj => by
          simpa [execStraight, relocInstr, Nat.add_comm r 22, hr] using
            hup1 c.regs r hrb (getReg c.regs r).tail hclen hmatch j hj,
        by simp [execStraight, relocInstr, Nat.add_comm r 22]; omega, ?_, hev⟩
      simp only [execStraight, relocInstr, Nat.add_comm r 22]; exact max_le (by omega) (by omega)
  | clear r =>
      dsimp [Instr.regsBelow] at hrb; have hsp := regsSpace_setReg_le_of_le regs (22 + r) [] (by simp)
      refine ⟨_, _, _, by simp [execStraight, relocInstr, hlen],
        fun idx hi => by simp [execStraight, relocInstr]; exact getReg_setReg_ne (by omega) _,
        fun j hj => by
          simpa [execStraight, relocInstr, Nat.add_comm r 22] using hup1 c.regs r hrb [] hclen hmatch j hj,
        by simp [execStraight, relocInstr, Nat.add_comm r 22]; omega, ?_, hev⟩
      simp only [execStraight, relocInstr, Nat.add_comm r 22]; exact max_le (by omega) (by omega)
  | copy s d =>
      dsimp [Instr.regsBelow] at hrb; have hsEq : getReg regs (22 + s) = getReg c.regs s := hmatch s hrb.1
      have hsp := regsSpace_setReg_le regs (22 + d) (getReg regs (22 + s))
      have hle := getReg_length_le_regsSpace regs (22 + s)
      refine ⟨_, _, _, by simp [execStraight, relocInstr, hlen],
        fun idx hi => by simp [execStraight, relocInstr]; exact getReg_setReg_ne (by omega) _,
        fun j hj => by
          simpa [execStraight, relocInstr, Nat.add_comm s 22, Nat.add_comm d 22, hsEq] using
            hup1 c.regs d hrb.2 (getReg c.regs s) hclen hmatch j hj,
        by simp [execStraight, relocInstr, Nat.add_comm s 22, Nat.add_comm d 22]; omega, ?_, hev⟩
      simp only [execStraight, relocInstr, Nat.add_comm s 22, Nat.add_comm d 22]; exact max_le (by omega) (by omega)
  | eq r1 r2 d =>
      dsimp [Instr.regsBelow] at hrb; have h1 : getReg regs (22 + r1) = getReg c.regs r1 := hmatch r1 hrb.1
      have h2 : getReg regs (22 + r2) = getReg c.regs r2 := hmatch r2 hrb.2.1
      have hsp := regsSpace_setReg_le regs (22 + d) [getReg regs (22 + r1) == getReg regs (22 + r2)]; simp at hsp
      refine ⟨_, _, _, by simp [execStraight, relocInstr, hlen],
        fun idx hi => by simp [execStraight, relocInstr]; exact getReg_setReg_ne (by omega) _,
        fun j hj => by
          simpa [execStraight, relocInstr, Nat.add_comm r1 22, Nat.add_comm r2 22, Nat.add_comm d 22, h1, h2] using
            hup1 c.regs d hrb.2.2 [getReg c.regs r1 == getReg c.regs r2] hclen hmatch j hj,
        by simp [execStraight, relocInstr, Nat.add_comm r1 22, Nat.add_comm r2 22, Nat.add_comm d 22]; omega,
        ?_, hev⟩
      simp only [execStraight, relocInstr, Nat.add_comm r1 22, Nat.add_comm r2 22, Nat.add_comm d 22]
      exact max_le (by omega) (by omega)
  | pair r1 r2 d =>
      dsimp [Instr.regsBelow] at hrb; have h1 : getReg regs (22 + r1) = getReg c.regs r1 := hmatch r1 hrb.1
      have h2 : getReg regs (22 + r2) = getReg c.regs r2 := hmatch r2 hrb.2.1
      have hsp := regsSpace_setReg_le regs (22 + d) (pairWord (getReg regs (22 + r1)) (getReg regs (22 + r2)))
      rw [pairWord_length] at hsp; have hl1 := getReg_length_le_regsSpace regs (22 + r1)
      have hl2 := getReg_length_le_regsSpace regs (22 + r2)
      refine ⟨_, _, _, by simp [execStraight, relocInstr, hlen],
        fun idx hi => by simp [execStraight, relocInstr]; exact getReg_setReg_ne (by omega) _,
        fun j hj => by
          simpa [execStraight, relocInstr, Nat.add_comm r1 22, Nat.add_comm r2 22, Nat.add_comm d 22, h1, h2] using
            hup1 c.regs d hrb.2.2 (pairWord (getReg c.regs r1) (getReg c.regs r2)) hclen hmatch j hj,
        by simp [execStraight, relocInstr, Nat.add_comm r1 22, Nat.add_comm r2 22, Nat.add_comm d 22]; omega,
        ?_, hev⟩
      simp only [execStraight, relocInstr, Nat.add_comm r1 22, Nat.add_comm r2 22, Nat.add_comm d 22]
      exact max_le (by omega) (by omega)
  | unpair s d1 d2 ok =>
      dsimp [Instr.regsBelow] at hrb; have hsEq : getReg regs (22 + s) = getReg c.regs s := hmatch s hrb.1
      cases hu : unpairWord (getReg c.regs s) with
      | none =>
          have hsp := regsSpace_setReg_le regs (22 + ok) [false]; simp at hsp
          refine ⟨setReg regs (22 + ok) [false], _, _, by simp [hlen],
            fun idx hi => getReg_setReg_ne (by omega) _,
            fun j hj => by
              simpa [execStraight, hu] using hup1 c.regs ok hrb.2.2.2 [false] hclen hmatch j hj,
            by omega, ?_,
            by simpa [execStraight, relocInstr, Nat.add_comm s 22, Nat.add_comm d1 22,
              Nat.add_comm d2 22, Nat.add_comm ok 22, hsEq, hu] using hev⟩
          exact max_le (by omega) (by omega)
      | some ab =>
          rcases ab with ⟨a, b⟩
          have hsum := unpairWord_length_sum hu; have hle := getReg_length_le_regsSpace regs (22 + s)
          let r1 := setReg regs (22 + d1) a; let r2 := setReg r1 (22 + d2) b; let r3 := setReg r2 (22 + ok) [true]
          have hsp1 : regsSpace r1 ≤ regsSpace regs + a.length := regsSpace_setReg_le regs (22 + d1) a
          have hsp2 : regsSpace r2 ≤ regsSpace r1 + b.length := regsSpace_setReg_le r1 (22 + d2) b
          have hsp3 : regsSpace r3 ≤ regsSpace r2 + 1 := by simpa [r3] using regsSpace_setReg_le r2 (22 + ok) [true]
          have hm1 := hup1 c.regs d1 hrb.2.1 a hclen hmatch
          have hm2 : ∀ j, j < M.numRegs → getReg r2 (22 + j) = (setReg (setReg c.regs d1 a) d2 b).getD j [] := by
            intro j hj; rw [hget]
            by_cases hjd : j = d2
            · subst hjd; rw [getReg_setReg_self (by simp [r1, hlen]; omega),
                getReg_setReg_self (by simp [hclen]; omega)]
            · rw [getReg_setReg_ne (by omega), getReg_setReg_ne (Ne.symm hjd), hm1 j hj, hget]
          have hm3 : ∀ j, j < M.numRegs →
              getReg r3 (22 + j) = (setReg (setReg (setReg c.regs d1 a) d2 b) ok [true]).getD j [] := by
            intro j hj; rw [hget]
            by_cases hjo : j = ok
            · subst hjo; rw [getReg_setReg_self (by simp [r2, r1, hlen]; omega),
                getReg_setReg_self (by simp [hclen]; omega)]
            · rw [getReg_setReg_ne (by omega), getReg_setReg_ne (Ne.symm hjo), hm2 j hj, hget]
          refine ⟨r3, _, _, by simp [r3, r2, r1, hlen],
            fun idx hi => by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
              getReg_setReg_ne (by omega)],
            fun j hj => by simpa [execStraight, hu] using hm3 j hj,
            by rw [hsEq] at hle; omega, ?_,
            by simpa [execStraight, relocInstr, Nat.add_comm s 22, Nat.add_comm d1 22,
              Nat.add_comm d2 22, Nat.add_comm ok 22, hsEq, hu, r1, r2, r3] using hev⟩
          rw [hsEq] at hle; dsimp only [r1, r2, r3] at hsp1 hsp2 hsp3 ⊢; exact max_le (by omega) (by omega)
  | incFixed r ovf =>
      dsimp [Instr.regsBelow] at hrb; have hr : getReg regs (22 + r) = getReg c.regs r := hmatch r hrb.1
      let r1 := setReg regs (22 + r) (incFixedBits (getReg c.regs r)).1
      let r2 := setReg r1 (22 + ovf) [(incFixedBits (getReg c.regs r)).2]
      have hsp1 : regsSpace r1 ≤ regsSpace regs :=
        regsSpace_setReg_le_of_le regs (22 + r) _ (by rw [incFixedBits_length, hr])
      have hsp2 : regsSpace r2 ≤ regsSpace r1 + 1 := by
        simpa [r2] using regsSpace_setReg_le r1 (22 + ovf) [(incFixedBits (getReg c.regs r)).2]
      have hm1 := hup1 c.regs r hrb.1 (incFixedBits (getReg c.regs r)).1 hclen hmatch
      have hm2 : ∀ j, j < M.numRegs →
          getReg r2 (22 + j) = (setReg (setReg c.regs r (incFixedBits (getReg c.regs r)).1) ovf
            [(incFixedBits (getReg c.regs r)).2]).getD j [] := by
        intro j hj; rw [hget]
        by_cases hjo : j = ovf
        · subst hjo; rw [getReg_setReg_self (by simp [r1, hlen]; omega), getReg_setReg_self (by simp [hclen]; omega)]
        · rw [getReg_setReg_ne (by omega), getReg_setReg_ne (Ne.symm hjo), hm1 j hj, hget]
      refine ⟨r2, _, _, by simp [r2, r1, hlen],
        fun idx hi => by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega)],
        fun j hj => by simpa [execStraight] using hm2 j hj,
        by omega, ?_,
        by simpa [execStraight, relocInstr, Nat.add_comm r 22, Nat.add_comm ovf 22, hr, r1, r2] using hev⟩
      dsimp only [r1, r2] at hsp1 hsp2 ⊢; exact max_le (by omega) (by omega)

/-- Standalone `EvalSProg` specification of `stepCheckAtPC`. -/
theorem evalSProg_stepCheckAtPC {M : BQMachine} (hwf : M.WellFormed) (A : Oracle)
    (c1 c2 : Cfg) (regs : List Word)
    (hlen : regs.length = 22 + M.numRegs)
    (hc1len : c1.regs.length = M.numRegs)
    (h16 : getReg regs 16 = encodeCfg c2)
    (hregs : ∀ j, j < M.numRegs → getReg regs (22 + j) = c1.regs.getD j []) :
    ∃ rS tS sS trS, rS.length = 22 + M.numRegs ∧ (∀ r < 14, getReg rS r = getReg regs r) ∧ getReg rS 14 =
        [match M.step A c1 with
          | .step1 c' _ _ => c' == c2
          | .branch cA cB _ => (cA == c2) || (cB == c2)
          | .halt _ => false] ∧
      regsSpace rS ≤ 1200 * (regsSpace regs + M.code.length + M.numRegs + 10) ∧
      sS ≤ 1200 * (regsSpace regs + M.code.length + M.numRegs + 10) ∧
      EvalSProg A (stepCheckAtPC M c1.pc) regs (.cont rS tS sS trS) := by
  set B := regsSpace regs + M.code.length + M.numRegs + 10
  have hB0 : regsSpace regs ≤ B := by omega
  have hBC : M.code.length ≤ B := by omega
  have hBR : M.numRegs ≤ B := by omega
  have hmap_eq : ∀ (rr : List Word) (ws : List Word), ws.length = M.numRegs →
      (∀ j, j < M.numRegs → getReg rr (22 + j) = ws.getD j []) →
      (List.range M.numRegs).map (fun j => getReg rr (22 + j)) = ws := by
    intro rr ws hwl hm; apply List.ext_getElem
    · simp [hwl]
    · intro j hj1 hj2; simp only [List.getElem_map, List.getElem_range]; rw [hm j (by simp at hj1; exact hj1)]
      simp [List.getD_eq_getElem?_getD, hj2]
  have hchk : ∀ (pc' : Nat) (rr : List Word) (ws : List Word),
      pc' ≤ M.code.length → rr.length = 22 + M.numRegs → ws.length = M.numRegs →
      (∀ r < 14, getReg rr r = getReg regs r) → getReg rr 16 = encodeCfg c2 →
      (∀ j, j < M.numRegs → getReg rr (22 + j) = ws.getD j []) →
      regsSpace rr ≤ 10 * B →
      ∃ rS tS sS, rS.length = 22 + M.numRegs ∧ (∀ r < 14, getReg rS r = getReg regs r) ∧ getReg rS 16 = encodeCfg c2 ∧
        (∀ j, j < M.numRegs → getReg rS (22 + j) = ws.getD j []) ∧
        getReg rS 14 = [(⟨pc', ws⟩ : Cfg) == c2] ∧
        regsSpace rS ≤ 110 * B ∧ sS ≤ 110 * B ∧
        EvalSProg A (checkNextEqProg M pc') rr (.cont rS tS sS []) := by
    intro pc' rr ws hpc' hlr hwl hltr h16r hmr hspr
    obtain ⟨rS, tS, sS, hlS, hltS, h16S, hmS, h14S, hspS, hsS, hevS⟩ := evalSProg_checkNextEqProg M A pc' rr hlr
    rw [hmap_eq rr ws hwl hmr, h16r] at h14S
    have hbeq' : (encodeCfg ⟨pc', ws⟩ == encodeCfg c2) = ((⟨pc', ws⟩ : Cfg) == c2) := by
      by_cases he : (⟨pc', ws⟩ : Cfg) = c2
      · subst he; simp
      · have hne : encodeCfg ⟨pc', ws⟩ ≠ encodeCfg c2 := fun h => he (encodeCfg_injective h); simp [he, hne]
    rw [hbeq'] at h14S
    refine ⟨rS, tS, sS, hlS, fun r hr => (hltS r hr).trans (hltr r hr),
      h16S.trans h16r, fun j hj => (hmS j hj).trans (hmr j hj), h14S, by omega, by omega, hevS⟩
  unfold stepCheckAtPC
  cases hi : M.code[c1.pc]? with
  | none =>
      have hevB := evalSProg_setBoolProg A 14 false regs (by omega)
      have hspB0 : regsSpace (setReg regs 14 []) ≤ regsSpace regs := regsSpace_setReg_le_of_le regs 14 [] (by simp)
      have hspB1 : regsSpace (setReg regs 14 [false]) ≤ regsSpace regs + 1 := by
        simpa using regsSpace_setReg_le regs 14 [false]
      have hle1 : regsSpace (setReg regs 14 [false]) ≤ 1200 * B := by dsimp [B]; omega
      have hle0 : regsSpace regs ≤ 1200 * B := by dsimp [B]; omega
      have hle0' : regsSpace (setReg regs 14 []) ≤ 1200 * B := le_trans hspB0 hle0
      refine ⟨setReg regs 14 [false], 2, _, [], by simp [hlen],
        fun r hr => getReg_setReg_ne (by omega) _,
        by rw [getReg_setReg_self (by omega)]; simp [BQMachine.step, hi],
        hle1, max_le (max_le hle0 hle0') (max_le hle0' hle1), hevB⟩
  | some i =>
      have hmem : i ∈ M.code := List.mem_of_getElem? hi; have hrb := hwf.2.1 i hmem; have hjl := hwf.2.2 i hmem
      have hlt_pc : c1.pc < M.code.length := by
        by_contra hge; rw [List.getElem?_eq_none (Nat.not_lt.mp hge)] at hi; cases hi
      have hstraight_case : isStraightLine i = true → ∃ rS tS sS trS, rS.length = 22 + M.numRegs ∧
            (∀ r < 14, getReg rS r = getReg regs r) ∧
            getReg rS 14 = [match M.step A c1 with
                | .step1 c' _ _ => c' == c2
                | .branch cA cB _ => (cA == c2) || (cB == c2)
                | .halt _ => false] ∧
            regsSpace rS ≤ 1200 * B ∧ sS ≤ 1200 * B ∧
            EvalSProg A (.seq (.instr (relocInstr 22 0 i)) (checkNextEqProg M (c1.pc + 1)))
              regs (.cont rS tS sS trS) := by
        intro hstr
        obtain ⟨r6, t6, s6, hlen6, hlt6, hm6, hsp6, hs6, hev6⟩ :=
          evalSProg_relocStraight (M := M) (A := A) (c := c1) hstr hrb hlen hc1len hregs
        have hstep_i := execInstr_eq_execStraight hstr A c1.pc c1.regs
        have hlen_ex : (execStraight i c1.regs).1.length = M.numRegs := by
          have := execInstr_step1_regs_length hstep_i; dsimp at this; omega
        obtain ⟨rS, tS, sS, hlS, hltS, _, _, h14S, hspS, hsS, hevS⟩ :=
          hchk (c1.pc + 1) r6 (execStraight i c1.regs).1 (by omega) hlen6 hlen_ex
            (fun r hr => hlt6 r (by omega)) ((hlt6 16 (by omega)).trans h16) hm6 (by omega)
        refine ⟨rS, _, _, [], hlS, hltS, ?_, by omega, by apply max_le <;> omega, hev6.seq_cont hevS⟩
        rw [h14S]
        have hstepM : M.step A c1 = .step1 ⟨c1.pc + 1, (execStraight i c1.regs).1⟩
            (execStraight i c1.regs).2 none := by simpa [BQMachine.step, hi] using hstep_i
        rw [hstepM]
      cases i with
      | push _ _ | pop _ _ | drop _ | clear _ | copy _ _ | eq _ _ _ | pair _ _ _
      | unpair _ _ _ _ | incFixed _ _ => exact hstraight_case rfl
      | halt b =>
          have hevB := evalSProg_setBoolProg A 14 false regs (by omega)
          have hspB0 : regsSpace (setReg regs 14 []) ≤ regsSpace regs :=
            regsSpace_setReg_le_of_le regs 14 [] (by simp)
          have hspB1 : regsSpace (setReg regs 14 [false]) ≤ regsSpace regs + 1 := by
            simpa using regsSpace_setReg_le regs 14 [false]
          have hle1 : regsSpace (setReg regs 14 [false]) ≤ 1200 * B := by dsimp [B]; omega
          have hle0 : regsSpace regs ≤ 1200 * B := by dsimp [B]; omega
          have hle0' : regsSpace (setReg regs 14 []) ≤ 1200 * B := le_trans hspB0 hle0
          refine ⟨setReg regs 14 [false], 2, _, [], by simp [hlen],
            fun r hr => getReg_setReg_ne (by omega) _,
            by rw [getReg_setReg_self (by omega)]; simp [BQMachine.step, hi, execInstr],
            hle1, max_le (max_le hle0 hle0') (max_le hle0' hle1), hevB⟩
      | jz r t =>
          dsimp [Instr.regsBelow, Instr.jumpsLe] at hrb hjl
          have hr5 : getReg regs (22 + r) = getReg c1.regs r := hregs r hrb
          by_cases hemp : getReg c1.regs r = []
          · obtain ⟨rS, tS, sS, hlS, hltS, _, _, h14S, hspS, hsS, hevS⟩ :=
              hchk t regs c1.regs hjl hlen hc1len (fun _ _ => rfl) h16 hregs (by omega)
            refine ⟨rS, _, _, [], hlS, hltS, ?_, by omega, by apply max_le <;> omega,
              EvalSProg.ifEmpty_nil_cont (by rw [hr5, hemp]) hevS⟩
            rw [h14S]; simp [BQMachine.step, hi, execInstr, hemp]
          · obtain ⟨rS, tS, sS, hlS, hltS, _, _, h14S, hspS, hsS, hevS⟩ :=
              hchk (c1.pc + 1) regs c1.regs (by omega) hlen hc1len (fun _ _ => rfl) h16 hregs (by omega)
            have hne' : (getReg c1.regs r).isEmpty = false := by
              cases h : getReg c1.regs r with | nil => exact absurd h hemp | cons _ _ => rfl
            refine ⟨rS, _, _, [], hlS, hltS, ?_, by omega, by repeat apply max_le <;> omega,
              EvalSProg.ifEmpty_cons_cont (by rw [hr5]; exact hemp) hevS⟩
            rw [h14S]; simp [BQMachine.step, hi, execInstr, hne']
      | jtrue r t =>
          dsimp [Instr.regsBelow, Instr.jumpsLe] at hrb hjl
          have hr5 : getReg regs (22 + r) = getReg c1.regs r := hregs r hrb
          cases hg : getReg c1.regs r with
          | cons b rest =>
              cases b with
              | true =>
                  obtain ⟨rS, tS, sS, hlS, hltS, _, _, h14S, hspS, hsS, hevS⟩ :=
                    hchk t regs c1.regs hjl hlen hc1len (fun _ _ => rfl) h16 hregs (by omega)
                  refine ⟨rS, _, _, [], hlS, hltS, ?_, by omega, by apply max_le <;> omega,
                    EvalSProg.ifHead_true_cont (by rw [hr5, hg]) hevS⟩
                  rw [h14S]; simp [BQMachine.step, hi, execInstr, hg]
              | false =>
                  obtain ⟨rS, tS, sS, hlS, hltS, _, _, h14S, hspS, hsS, hevS⟩ :=
                    hchk (c1.pc + 1) regs c1.regs (by omega) hlen hc1len (fun _ _ => rfl) h16 hregs (by omega)
                  refine ⟨rS, _, _, [], hlS, hltS, ?_, by omega, by repeat apply max_le <;> omega,
                    EvalSProg.ifHead_false_cont (fun _ h => by rw [hr5, hg] at h; cases h) hevS⟩
                  rw [h14S]; simp [BQMachine.step, hi, execInstr, hg]
          | nil =>
              obtain ⟨rS, tS, sS, hlS, hltS, _, _, h14S, hspS, hsS, hevS⟩ :=
                hchk (c1.pc + 1) regs c1.regs (by omega) hlen hc1len (fun _ _ => rfl) h16 hregs (by omega)
              refine ⟨rS, _, _, [], hlS, hltS, ?_, by omega, by repeat apply max_le <;> omega,
                EvalSProg.ifHead_false_cont (fun _ h => by rw [hr5, hg] at h; cases h) hevS⟩
              rw [h14S]; simp [BQMachine.step, hi, execInstr, hg]
      | jmp t =>
          dsimp [Instr.jumpsLe] at hjl
          obtain ⟨rS, tS, sS, hlS, hltS, _, _, h14S, hspS, hsS, hevS⟩ :=
            hchk t regs c1.regs hjl hlen hc1len (fun _ _ => rfl) h16 hregs (by omega)
          refine ⟨rS, _, _, [], hlS, hltS, ?_, by omega, by omega, hevS⟩
          rw [h14S]; simp [BQMachine.step, hi, execInstr]
      | query q t =>
          dsimp [Instr.regsBelow, Instr.jumpsLe] at hrb hjl
          have hq5 : getReg regs (22 + q) = getReg c1.regs q := hregs q hrb
          cases hA : A (getReg c1.regs q) with
          | true =>
              obtain ⟨rS, tS, sS, hlS, hltS, _, _, h14S, hspS, hsS, hevS⟩ :=
                hchk t regs c1.regs hjl hlen hc1len (fun _ _ => rfl) h16 hregs (by omega)
              refine ⟨rS, _, _, _, hlS, hltS, ?_, by omega, by apply max_le <;> omega,
                EvalSProg.queryBranch_true_cont (by rw [hq5, hA]) hevS⟩
              rw [h14S]; simp [BQMachine.step, hi, execInstr, hA]
          | false =>
              obtain ⟨rS, tS, sS, hlS, hltS, _, _, h14S, hspS, hsS, hevS⟩ :=
                hchk (c1.pc + 1) regs c1.regs (by omega) hlen hc1len (fun _ _ => rfl) h16 hregs (by omega)
              refine ⟨rS, _, _, _, hlS, hltS, ?_, by omega, by repeat apply max_le <;> omega,
                EvalSProg.queryBranch_false_cont (by rw [hq5, hA]) hevS⟩
              rw [h14S]; simp [BQMachine.step, hi, execInstr, hA]
      | nondet t =>
          dsimp [Instr.jumpsLe] at hjl
          obtain ⟨r6, t6, s6, hl6, hlt6, h16_6, hm6, h14_6, hsp6, hs6, hev6⟩ :=
            hchk (c1.pc + 1) regs c1.regs (by omega) hlen hc1len (fun _ _ => rfl) h16 hregs (by omega)
          by_cases hb1 : (⟨c1.pc + 1, c1.regs⟩ : Cfg) = c2
          · have h14_6t : getReg r6 14 = [true] := by rw [h14_6, hb1]; simp
            refine ⟨r6, _, _, [], hl6, hlt6, ?_, by omega, by repeat apply max_le <;> omega,
              hev6.seq_cont (EvalSProg.ifHead_true_cont (pF := _) h14_6t (EvalSProg.skip A r6))⟩
            rw [h14_6t]; simp [BQMachine.step, hi, execInstr, hb1]
          · have h14_6f : getReg r6 14 = [false] := by rw [h14_6]; simp [hb1]
            obtain ⟨rS, tS, sS, hlS, hltS, _, _, h14S, hspS, hsS, hevS⟩ := evalSProg_checkNextEqProg M A t r6 hl6
            rw [hmap_eq r6 c1.regs hc1len hm6, h16_6] at h14S
            have hbeq' : (encodeCfg ⟨t, c1.regs⟩ == encodeCfg c2) = ((⟨t, c1.regs⟩ : Cfg) == c2) := by
              by_cases he : (⟨t, c1.regs⟩ : Cfg) = c2
              · subst he; simp
              · have hne : encodeCfg ⟨t, c1.regs⟩ ≠ encodeCfg c2 := fun h => he (encodeCfg_injective h)
                simp [he, hne]
            rw [hbeq'] at h14S
            refine ⟨rS, _, _, [], hlS, fun r hr => (hltS r hr).trans (hlt6 r hr), ?_,
              by omega, by repeat apply max_le <;> omega,
              hev6.seq_cont (EvalSProg.ifHead_false_cont (pT := .skip)
                (fun _ h => by rw [h14_6f] at h; cases h) hevS)⟩
            rw [h14S]; simp [BQMachine.step, hi, execInstr, hb1]

/-- Complete 0-or-1-step Savitch base check on padded words in registers `10` (`u`) and `11` (`v`),
storing `[savitchBaseBool M A S (get 10) (get 11)]` in register `14` and clearing registers `≥ 15`. -/
def baseCheckProg (M : BQMachine) : SProg :=
  seqList [ decodeAndCheckCfgProg M 11, .ifHead 14 (seqList [ .instr (.copy 15 16), decodeAndCheckCfgProg M 10,
        .ifHead 14
          (seqList [ .instr (.eq 15 16 14), .ifHead 14 .skip
              (dispatchPCGo 17 (stepCheckAtPC M) (setBoolProg 14 false) 0 (M.code.length + 1))
          ])
          .skip
      ])
      .skip,
    clearFromProg 15 (7 + M.numRegs)
  ]

/-- `ValidDet` for `baseCheckProg`. -/
theorem validDet_baseCheckProg {M : BQMachine} (hwf : M.WellFormed) :
    ValidDet (22 + M.numRegs) (baseCheckProg M) := by
  refine ⟨validDet_decodeAndCheckCfgProg (by omega), ⟨by omega, ?_, trivial⟩, validDet_clearFromProg (by omega)⟩
  refine ⟨⟨⟨by omega, by omega⟩, Or.inl rfl⟩, validDet_decodeAndCheckCfgProg (by omega), by omega, ?_, trivial⟩
  exact ⟨⟨⟨by omega, by omega, by omega⟩, Or.inl rfl⟩, by omega, trivial,
    validDet_dispatchPCGo (by omega) (validDet_setBoolProg (by omega) false) 0 (M.code.length + 1)
      (fun pc _ _ => validDet_stepCheckAtPC hwf pc)⟩

/-- Exact `EvalSProg` specification of `baseCheckProg` when registers `≥ 15` start empty. -/
theorem evalSProg_baseCheckProg {M : BQMachine} (hwf : M.WellFormed) (A : Oracle) (S : Nat)
    (regs : List Word) (hlen : regs.length = 22 + M.numRegs)
    (hS : getReg regs 1 = List.replicate S true)
    (hclr0 : ∀ r, 15 ≤ r → getReg regs r = []) :
    ∃ t s tr, s ≤ 250000 * (regsSpace regs + (getReg regs 10).length + (getReg regs 11).length +
        S + M.code.length + M.numRegs + 20) ∧
      EvalSProg A (baseCheckProg M) regs
        (.cont (setReg regs 14 [savitchBaseBool M A S (getReg regs 10) (getReg regs 11)]) t s tr) := by
  let pStep := dispatchPCGo 17 (stepCheckAtPC M) (setBoolProg 14 false) 0 (M.code.length + 1)
  let pEq := seqList [.instr (.eq 15 16 14), .ifHead 14 .skip pStep]
  let pMid := seqList [.instr (.copy 15 16), decodeAndCheckCfgProg M 10, .ifHead 14 pEq .skip]
  set U := (getReg regs 10).length; set V := (getReg regs 11).length
  set K := regsSpace regs + U + V + S + M.code.length + M.numRegs + 20
  have hK0 : regsSpace regs ≤ K := by omega
  have hKU : U ≤ K := by omega
  have hKV : V ≤ K := by omega
  have hKS : S ≤ K := by omega
  have hKC : M.code.length ≤ K := by omega
  have hKR : M.numRegs ≤ K := by omega
  obtain ⟨r1, t1, s1, hlen1, hlt1, h14_1, hdec1, hsp1, hs1, hev1⟩ :=
    evalSProg_decodeAndCheckCfgProg M A 11 S regs (by omega) hlen hS
  have hfinish : ∀ (rE : List Word) (tE sE : Nat) (trE : List (Word × Bool)), rE.length = 22 + M.numRegs →
      (∀ r < 14, getReg rE r = getReg regs r) →
      getReg rE 14 = [savitchBaseBool M A S (getReg regs 10) (getReg regs 11)] →
      regsSpace rE ≤ 200000 * K → sE ≤ 200000 * K →
      EvalSProg A (.ifHead 14 pMid .skip) r1 (.cont rE tE sE trE) →
      ∃ t s tr, s ≤ 250000 * K ∧ EvalSProg A (baseCheckProg M) regs
          (.cont (setReg regs 14 [savitchBaseBool M A S (getReg regs 10) (getReg regs 11)]) t s tr) := by
    intro rE tE sE trE hlenE hltE h14E hspE hsE hevE
    obtain ⟨rF, tF, hlenF, hclrF, hpresF, hspF, _, hevF⟩ := evalSProg_clearFromProg A 15 (7 + M.numRegs) rE (by omega)
    have hrF_eq : rF = setReg regs 14 [savitchBaseBool M A S (getReg regs 10) (getReg regs 11)] := by
      apply List.ext_getElem
      · simp [hlenF, hlenE, hlen]
      · intro i hi1 hi2
        have hget : ∀ (l : List Word) (j : Nat) (hj : j < l.length), l[j] = getReg l j :=
          fun l j hj => by simp [getReg, List.getD_eq_getElem?_getD, hj]
        rw [hget _ i hi1, hget _ i hi2]
        by_cases h14 : i = 14
        · subst h14; rw [hpresF 14 (Or.inl (by omega)), h14E, getReg_setReg_self (by omega)]
        · rw [getReg_setReg_ne (Ne.symm h14)]
          by_cases hlt : i < 14
          · rw [hpresF i (Or.inl (by omega)), hltE i hlt]
          · rw [hclrF i (by omega) (by omega), hclr0 i (by omega)]
    have hall := hev1.seq_cont (hevE.seq_cont hevF); rw [hrF_eq] at hall
    refine ⟨_, _, _, ?_, by simpa [baseCheckProg, pMid, pEq, pStep, seqList] using hall⟩
    repeat (first | apply max_le | omega)
  cases hv : decodePaddedCfg M S (getReg regs 11) with
  | none =>
      have h14f : getReg r1 14 = [false] := by rw [h14_1, hv]; rfl
      have hsb : savitchBaseBool M A S (getReg regs 10) (getReg regs 11) = false := by
        unfold savitchBaseBool; cases decodePaddedCfg M S (getReg regs 10) <;> simp [hv]
      exact hfinish r1 _ _ [] hlen1 (fun r hr => hlt1 r (Or.inl hr)) (by rw [h14f, hsb]) (by omega)
        (by repeat apply max_le <;> omega)
        (EvalSProg.ifHead_false_cont (pT := pMid) (fun _ h => by rw [h14f] at h; cases h) (EvalSProg.skip A r1))
  | some c2 =>
      have h14t : getReg r1 14 = [true] := by rw [h14_1, hv]; rfl
      obtain ⟨h15_1, _, _⟩ := hdec1 c2 hv
      have hc2Valid : ValidCfg M S c2 := by
        unfold decodePaddedCfg at hv
        cases h0 : unpadWordFront (getReg regs 11) with
        | none => simp [h0] at hv
        | some e => simp [h0] at hv; exact (decodeValidCfg_some_iff.mp hv).1
      have henc2_le : (encodeCfg c2).length ≤ cfgWidth M S := encodeCfg_length_le_cfgWidth hc2Valid
      let r2 := setReg r1 16 (encodeCfg c2)
      have h2 : EvalSProg A (.instr (.copy 15 16)) r1
          (.cont r2 ((encodeCfg c2).length + 1) (max (regsSpace r1) (regsSpace r2)) []) := by
        simpa [execStraight, h15_1, r2] using EvalSProg.straight (A := A) (i := .copy 15 16) rfl r1
      have hsp2 : regsSpace r2 ≤ regsSpace r1 + (encodeCfg c2).length := regsSpace_setReg_le r1 16 (encodeCfg c2)
      have hlen2 : r2.length = 22 + M.numRegs := by simp [r2, hlen1]
      have hlt2 : ∀ r < 14, getReg r2 r = getReg regs r := fun r hr => by
        rw [getReg_setReg_ne (by omega), hlt1 r (Or.inl hr)]
      obtain ⟨r3, t3, s3, hlen3, hlt3, h14_3, hdec3, hsp3, hs3, hev3⟩ :=
        evalSProg_decodeAndCheckCfgProg M A 10 S r2 (by omega) hlen2
          ((hlt2 1 (by omega)).trans hS)
      rw [hlt2 10 (by omega)] at h14_3 hdec3 hsp3 hs3
      have h16_3 : getReg r3 16 = encodeCfg c2 := (hlt3 16 (Or.inr rfl)).trans (getReg_setReg_self (by omega) _)
      have hlt3' : ∀ r < 14, getReg r3 r = getReg regs r := fun r hr =>
        (hlt3 r (Or.inl hr)).trans (hlt2 r hr)
      have hcw : cfgWidth M S ≤ 5 * K := by dsimp [cfgWidth]; omega
      have hsp1K : regsSpace r1 ≤ 20 * K := by omega
      have hsp2K : regsSpace r2 ≤ 25 * K := by omega
      have hsp3K : regsSpace r3 ≤ 120 * K := by omega
      have hs3K : s3 ≤ 240 * K := by omega
      cases hu : decodePaddedCfg M S (getReg regs 10) with
      | none =>
          have h14_3f : getReg r3 14 = [false] := by rw [h14_3, hu]; rfl
          have hsb : savitchBaseBool M A S (getReg regs 10) (getReg regs 11) = false := by
            simp [savitchBaseBool, hu, hv]
          have hif3 := EvalSProg.ifHead_false_cont (pT := pEq)
            (fun _ h => by rw [h14_3f] at h; cases h) (EvalSProg.skip A r3)
          exact hfinish r3 _ _ [] hlen3 hlt3' (by rw [h14_3f, hsb]) (by omega)
            (by repeat apply max_le <;> omega)
            (EvalSProg.ifHead_true_cont (pF := .skip) h14t (h2.seq_cont (hev3.seq_cont hif3)))
      | some c1 =>
          have h14_3t : getReg r3 14 = [true] := by rw [h14_3, hu]; rfl
          obtain ⟨h15_3, h17_3, hregs3⟩ := hdec3 c1 hu
          have hc1Valid : ValidCfg M S c1 := by
            unfold decodePaddedCfg at hu
            cases h0 : unpadWordFront (getReg regs 10) with
            | none => simp [h0] at hu
            | some e => simp [h0] at hu; exact (decodeValidCfg_some_iff.mp hu).1
          let r4 := setReg r3 14 [encodeCfg c1 == encodeCfg c2]
          have h4 : EvalSProg A (.instr (.eq 15 16 14)) r3
              (.cont r4 ((encodeCfg c1).length + (encodeCfg c2).length + 1)
                (max (regsSpace r3) (regsSpace r4)) []) := by
            simpa [execStraight, h15_3, h16_3, r4] using EvalSProg.straight (A := A) (i := .eq 15 16 14) rfl r3
          have hsp4 : regsSpace r4 ≤ regsSpace r3 + 1 := by
            simpa [r4] using regsSpace_setReg_le r3 14 [encodeCfg c1 == encodeCfg c2]
          have hlen4 : r4.length = 22 + M.numRegs := by simp [r4, hlen3]
          have hbeq : (encodeCfg c1 == encodeCfg c2) = (c1 == c2) := by
            by_cases heq : c1 = c2
            · subst heq; simp
            · have hne : encodeCfg c1 ≠ encodeCfg c2 := fun h => heq (encodeCfg_injective h); simp [heq, hne]
          by_cases hceq : c1 = c2
          · subst hceq
            have h14_4t : getReg r4 14 = [true] := by rw [getReg_setReg_self (by omega)]; simp
            have hsb : savitchBaseBool M A S (getReg regs 10) (getReg regs 11) = true := by
              simp [savitchBaseBool, hu, hv]
            have hif4 := EvalSProg.ifHead_true_cont (pF := pStep) h14_4t (EvalSProg.skip A r4)
            exact hfinish r4 _ _ [] hlen4
              (fun r hr => by rw [getReg_setReg_ne (by omega), hlt3' r hr])
              (by rw [h14_4t, hsb]) (by omega) (by repeat apply max_le <;> omega)
              (EvalSProg.ifHead_true_cont (pF := .skip) h14t
                (h2.seq_cont (hev3.seq_cont (EvalSProg.ifHead_true_cont (pF := .skip) h14_3t (h4.seq_cont hif4)))))
          · have h14_4f : getReg r4 14 = [false] := by rw [getReg_setReg_self (by omega), hbeq]; simp [hceq]
            let r5 := setReg r4 17 []
            have hsp5 : regsSpace r5 ≤ regsSpace r4 := regsSpace_setReg_le_of_le r4 17 [] (by simp)
            have hlen5 : r5.length = 22 + M.numRegs := by simp [r5, hlen4]
            have h16_5 : getReg r5 16 = encodeCfg c2 := by
              rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), h16_3]
            have hlt5 : ∀ r < 14, getReg r5 r = getReg regs r := fun r hr => by
              rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hlt3' r hr]
            have hregs5 : ∀ j, j < M.numRegs → getReg r5 (22 + j) = c1.regs.getD j [] := fun j hj => by
              rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hregs3 j hj]
            obtain ⟨rS, tS, sS, trS, hlS, hltS, h14S, hspS, hsS, hevS⟩ :=
              evalSProg_stepCheckAtPC hwf A c1 c2 r5 hlen5 hc1Valid.2.1 h16_5 hregs5
            have hsp4K : regsSpace r4 ≤ 121 * K := Nat.le_trans hsp4 (by omega)
            have hsp5K : regsSpace r5 ≤ 121 * K := Nat.le_trans hsp5 hsp4K
            have hsum5K : regsSpace r5 + M.code.length + M.numRegs + 10 ≤ 125 * K := by omega
            have hspSK : regsSpace rS ≤ 160000 * K :=
              Nat.le_trans hspS (Nat.le_trans (Nat.mul_le_mul_left 1200 hsum5K) (by omega))
            have hsSK : sS ≤ 160000 * K :=
              Nat.le_trans hsS (Nat.le_trans (Nat.mul_le_mul_left 1200 hsum5K) (by omega))
            obtain ⟨tD, sD, hsD, hevD⟩ := evalSProg_dispatchPCGo_valid (A := A) (pcReg := 17)
                (onPC := stepCheckAtPC M) (onBad := setBoolProg 14 false)
                (cur := 0) (rem := M.code.length + 1) (pc := c1.pc) (regs := r4)
                (by omega) (by have := hc1Valid.1; omega)
                (by rw [getReg_setReg_ne (by omega), h17_3]) (by simpa [r5] using hevS)
            have h1_4 : regsSpace r4 ≤ 160000 * K := Nat.le_trans hsp4K (Nat.mul_le_mul_right K (by decide))
            have hsDK : sD ≤ 160000 * K := Nat.le_trans hsD (max_le (max_le h1_4 hsSK) hspSK)
            have hif4 := EvalSProg.ifHead_false_cont (pT := .skip)
              (fun _ h => by rw [h14_4f] at h; cases h) hevD
            have hbf : (c1 == c2) = false := beq_false_of_ne hceq
            have hsb_eq : getReg rS 14 = [savitchBaseBool M A S (getReg regs 10) (getReg regs 11)] := by
              rw [h14S]; unfold savitchBaseBool; simp only [hu, hv, hbf, Bool.false_eq_true, ↓reduceIte]; rfl
            have h1 : regsSpace r1 ≤ 200000 * K := Nat.le_trans hsp1K (Nat.mul_le_mul_right K (by decide))
            have h2' : regsSpace r2 ≤ 200000 * K := Nat.le_trans hsp2K (Nat.mul_le_mul_right K (by decide))
            have h3' : s3 ≤ 200000 * K := Nat.le_trans hs3K (Nat.mul_le_mul_right K (by decide))
            have h4' : regsSpace r3 ≤ 200000 * K := Nat.le_trans hsp3K (Nat.mul_le_mul_right K (by decide))
            have h5' : regsSpace r4 ≤ 200000 * K := Nat.le_trans hsp4K (Nat.mul_le_mul_right K (by decide))
            have h6' : sD ≤ 200000 * K := Nat.le_trans hsDK (Nat.mul_le_mul_right K (by decide))
            have h7' : regsSpace rS ≤ 200000 * K := Nat.le_trans hspSK (Nat.mul_le_mul_right K (by decide))
            have htotSp : max (regsSpace r1) (max (max (regsSpace r1) (regsSpace r2))
                (max s3 (max (regsSpace r3) (max (max (regsSpace r3) (regsSpace r4))
                  (max (max (regsSpace r4) sD) (regsSpace rS)))))) ≤ 200000 * K :=
              max_le h1 (max_le (max_le h1 h2') (max_le h3' (max_le h4'
                (max_le (max_le h4' h5') (max_le (max_le h5' h6') h7')))))
            exact hfinish rS _ _ trS hlS (fun r hr => (hltS r hr).trans (hlt5 r hr)) hsb_eq
              h7' htotSp
              (EvalSProg.ifHead_true_cont (pF := .skip) h14t
                (h2.seq_cont (hev3.seq_cont (EvalSProg.ifHead_true_cont (pF := .skip) h14_3t (h4.seq_cont hif4)))))

/-- Encode one Savitch stack frame `(ph, d, u, v, m)` via nested `pairWord`. -/
def savFrame (ph d u v m : Word) : Word :=
  pairWord ph (pairWord d (pairWord u (pairWord v m)))

/-- Exact bit length of `savFrame`. -/
theorem savFrame_length (ph d u v m : Word) :
    (savFrame ph d u v m).length = 2 * ph.length + 2 * d.length + 2 * u.length + 2 * v.length + m.length + 4 := by
  simp [savFrame, pairWord_length]; omega

/-- Push `(get 8, get 9, get 10, get 11, get 12)` as a `savFrame` onto stack register `6`. -/
def pushFrameProg : SProg :=
  seqList [ .instr (.pair 11 12 13), .instr (.pair 10 13 13), .instr (.pair 9 13 13),
    .instr (.pair 8 13 13), .instr (.pair 13 6 6)
  ]

/-- Pop top `savFrame` from stack register `6` into `(8, 9, 10, 11, 12)`. -/
def popFrameProg : SProg :=
  seqList [ .instr (.unpair 6 13 6 14), .instr (.unpair 13 8 13 14), .instr (.unpair 13 9 13 14),
    .instr (.unpair 13 10 13 14), .instr (.unpair 13 11 12 14)
  ]

/-- Advance midpoint `m` in register `12`, pushing `(u,v,d,m',[false])` and `(u,m',d',[],[])`
unless `m` overflows (in which case `resReg (7) := [false]`). -/
def advanceMProg : SProg :=
  seqList [ .instr (.incFixed 12 13), .ifHead 13 (setBoolProg 7 false) (seqList [ setBoolProg 8 false, pushFrameProg,
        .instr (.drop 9), .instr (.clear 8), .instr (.copy 12 11), .instr (.clear 12),
        pushFrameProg
      ])
  ]

/-- Single iteration of the explicit-stack Savitch reachability loop. -/
def savitchBodyProg (M : BQMachine) : SProg :=
  seqList [ popFrameProg, .ifEmpty 8 (.ifEmpty 9 (seqList [baseCheckProg M, .instr (.copy 14 7)]) (seqList [
          makeZeroWordProg 2 12 18, setBoolProg 8 false, pushFrameProg,
          .instr (.drop 9), .instr (.clear 8), .instr (.copy 12 11), .instr (.clear 12),
          pushFrameProg
        ]))
      (.ifHead 8 (.ifHead 7 .skip advanceMProg) (.ifHead 7 (seqList [ setBoolProg 8 true, pushFrameProg,
            .instr (.drop 9), .instr (.clear 8), .instr (.copy 12 10), .instr (.clear 12),
            pushFrameProg
          ])
          advanceMProg)),
    clearFromProg 8 (14 + M.numRegs)
  ]

/-- `ValidDet` for `pushFrameProg`, `popFrameProg`, `advanceMProg`, and `savitchBodyProg`. -/
theorem validDet_savitchBodyProg {M : BQMachine} (hwf : M.WellFormed) :
    ValidDet (22 + M.numRegs) (savitchBodyProg M) := by
  have h1 : ∀ r < 22, ValidDet (22 + M.numRegs) (.instr (.drop r)) := fun r hr =>
    ⟨by dsimp [Instr.regsBelow]; omega, Or.inl rfl⟩
  have h2 : ∀ r < 22, ValidDet (22 + M.numRegs) (.instr (.clear r)) := fun r hr =>
    ⟨by dsimp [Instr.regsBelow]; omega, Or.inl rfl⟩
  have hpush : ValidDet (22 + M.numRegs) pushFrameProg :=
    ⟨⟨⟨by omega, by omega, by omega⟩, Or.inl rfl⟩, ⟨⟨by omega, by omega, by omega⟩, Or.inl rfl⟩,
      ⟨⟨by omega, by omega, by omega⟩, Or.inl rfl⟩, ⟨⟨by omega, by omega, by omega⟩, Or.inl rfl⟩,
      ⟨⟨by omega, by omega, by omega⟩, Or.inl rfl⟩⟩
  have hpop : ValidDet (22 + M.numRegs) popFrameProg := ⟨⟨⟨by omega, by omega, by omega, by omega⟩, Or.inl rfl⟩,
      ⟨⟨by omega, by omega, by omega, by omega⟩, Or.inl rfl⟩,
      ⟨⟨by omega, by omega, by omega, by omega⟩, Or.inl rfl⟩,
      ⟨⟨by omega, by omega, by omega, by omega⟩, Or.inl rfl⟩,
      ⟨⟨by omega, by omega, by omega, by omega⟩, Or.inl rfl⟩⟩
  have hadv : ValidDet (22 + M.numRegs) advanceMProg :=
    ⟨⟨⟨by omega, by omega⟩, Or.inl rfl⟩, by omega, validDet_setBoolProg (by omega) false,
      validDet_setBoolProg (by omega) false, hpush, h1 9 (by omega), h2 8 (by omega),
      ⟨⟨by omega, by omega⟩, Or.inl rfl⟩, h2 12 (by omega), hpush⟩
  refine ⟨hpop, ⟨by omega, ?_, ?_⟩, validDet_clearFromProg (by omega)⟩
  · exact ⟨by omega, ⟨validDet_baseCheckProg hwf, ⟨by omega, by omega⟩, Or.inl rfl⟩,
      validDet_makeZeroWordProg (by omega) (by omega) (by omega),
      validDet_setBoolProg (by omega) false, hpush, h1 9 (by omega), h2 8 (by omega),
      ⟨⟨by omega, by omega⟩, Or.inl rfl⟩, h2 12 (by omega), hpush⟩
  · exact ⟨by omega, ⟨by omega, trivial, hadv⟩, by omega,
      ⟨validDet_setBoolProg (by omega) true, hpush, h1 9 (by omega), h2 8 (by omega),
        ⟨⟨by omega, by omega⟩, Or.inl rfl⟩, h2 12 (by omega), hpush⟩, hadv⟩

/-- Exact `EvalSProg` specification of `pushFrameProg`. -/
theorem evalSProg_pushFrameProg (A : Oracle) (regs : List Word) (hlen : 14 ≤ regs.length) :
    ∃ t s, s ≤ regsSpace regs + 5 * (savFrame (getReg regs 8) (getReg regs 9) (getReg regs 10)
        (getReg regs 11) (getReg regs 12)).length + 4 ∧
      EvalSProg A pushFrameProg regs
        (.cont (setReg (setReg regs 13 (savFrame (getReg regs 8) (getReg regs 9) (getReg regs 10)
          (getReg regs 11) (getReg regs 12))) 6
          (pairWord (savFrame (getReg regs 8) (getReg regs 9) (getReg regs 10)
            (getReg regs 11) (getReg regs 12)) (getReg regs 6))) t s []) := by
  set fr := savFrame (getReg regs 8) (getReg regs 9) (getReg regs 10)
    (getReg regs 11) (getReg regs 12)
  set f1 := pairWord (getReg regs 11) (getReg regs 12); set f2 := pairWord (getReg regs 10) f1
  set f3 := pairWord (getReg regs 9) f2; have hfr : fr = pairWord (getReg regs 8) f3 := rfl
  let r1 := setReg regs 13 f1; let r2 := setReg regs 13 f2; let r3 := setReg regs 13 f3; let r4 := setReg regs 13 fr
  let r5 := setReg r4 6 (pairWord fr (getReg regs 6))
  have h1 := EvalSProg.straight (A := A) (i := .pair 11 12 13) rfl regs
  have h2 := EvalSProg.straight (A := A) (i := .pair 10 13 13) rfl r1
  have h3 := EvalSProg.straight (A := A) (i := .pair 9 13 13) rfl r2
  have h4 := EvalSProg.straight (A := A) (i := .pair 8 13 13) rfl r3
  have h5 := EvalSProg.straight (A := A) (i := .pair 13 6 6) rfl r4
  have h1' : EvalSProg A (.instr (.pair 11 12 13)) regs
      (.cont r1 (execStraight (.pair 11 12 13) regs).2 (max (regsSpace regs) (regsSpace r1)) []) := by
    simpa [execStraight, r1, f1] using h1
  have h2' : EvalSProg A (.instr (.pair 10 13 13)) r1
      (.cont r2 (execStraight (.pair 10 13 13) r1).2 (max (regsSpace r1) (regsSpace r2)) []) := by
    have ha : getReg r1 10 = getReg regs 10 := getReg_setReg_ne (by omega) _
    have hb : getReg r1 13 = f1 := getReg_setReg_self (by omega) _
    simpa [execStraight, ha, hb, r1, r2, f2, setReg_setReg_self] using h2
  have h3' : EvalSProg A (.instr (.pair 9 13 13)) r2
      (.cont r3 (execStraight (.pair 9 13 13) r2).2 (max (regsSpace r2) (regsSpace r3)) []) := by
    have ha : getReg r2 9 = getReg regs 9 := getReg_setReg_ne (by omega) _
    have hb : getReg r2 13 = f2 := getReg_setReg_self (by omega) _
    simpa [execStraight, ha, hb, r2, r3, f3, setReg_setReg_self] using h3
  have h4' : EvalSProg A (.instr (.pair 8 13 13)) r3
      (.cont r4 (execStraight (.pair 8 13 13) r3).2 (max (regsSpace r3) (regsSpace r4)) []) := by
    have ha : getReg r3 8 = getReg regs 8 := getReg_setReg_ne (by omega) _
    have hb : getReg r3 13 = f3 := getReg_setReg_self (by omega) _
    simpa [execStraight, ha, hb, r3, r4, hfr, setReg_setReg_self] using h4
  have h5' : EvalSProg A (.instr (.pair 13 6 6)) r4
      (.cont r5 (execStraight (.pair 13 6 6) r4).2 (max (regsSpace r4) (regsSpace r5)) []) := by
    have ha : getReg r4 13 = fr := getReg_setReg_self (by omega) _
    have hb : getReg r4 6 = getReg regs 6 := getReg_setReg_ne (by omega) _; simpa [execStraight, ha, hb, r5] using h5
  have hl1 : f1.length ≤ fr.length := by simp [fr, f1, savFrame_length, pairWord_length]; omega
  have hl2 : f2.length ≤ fr.length := by simp [fr, f2, f1, savFrame_length, pairWord_length]; omega
  have hl3 : f3.length ≤ fr.length := by simp [fr, f3, f2, f1, savFrame_length, pairWord_length]; omega
  have hsp1 : regsSpace r1 ≤ regsSpace regs + fr.length := le_trans (regsSpace_setReg_le regs 13 f1) (by omega)
  have hsp2 : regsSpace r2 ≤ regsSpace regs + fr.length := le_trans (regsSpace_setReg_le regs 13 f2) (by omega)
  have hsp3 : regsSpace r3 ≤ regsSpace regs + fr.length := le_trans (regsSpace_setReg_le regs 13 f3) (by omega)
  have hsp4 : regsSpace r4 ≤ regsSpace regs + fr.length := regsSpace_setReg_le regs 13 fr
  have hsp5 : regsSpace r5 ≤ regsSpace r4 + 2 * fr.length + 1 := by
    have h6 : getReg r4 6 = getReg regs 6 := getReg_setReg_ne (by omega) _
    have heq := regsSpace_setReg_eq_sub_add r4 6 (pairWord fr (getReg regs 6)) (by simp [r4]; omega)
    rw [h6, pairWord_length] at heq; dsimp [r5]; omega
  have hall := h1'.seq_cont (h2'.seq_cont (h3'.seq_cont (h4'.seq_cont h5')))
  refine ⟨_, _, ?_, by simpa [pushFrameProg, seqList] using hall⟩
  repeat (first | apply max_le | omega)

/-- Exact `EvalSProg` specification of `popFrameProg`. -/
theorem evalSProg_popFrameProg (A : Oracle) (ph d u v m rest : Word) (regs : List Word)
    (hlen : 15 ≤ regs.length)
    (h6 : getReg regs 6 = pairWord (savFrame ph d u v m) rest) :
    ∃ r' t s, r'.length = regs.length ∧ (∀ i, i < 6 ∨ i = 7 ∨ 15 ≤ i → getReg r' i = getReg regs i) ∧
      getReg r' 6 = rest ∧ getReg r' 8 = ph ∧ getReg r' 9 = d ∧
      getReg r' 10 = u ∧ getReg r' 11 = v ∧ getReg r' 12 = m ∧
      regsSpace r' ≤ regsSpace regs + 2 * (savFrame ph d u v m).length + 4 ∧
      s ≤ regsSpace regs + 4 * (savFrame ph d u v m).length + 8 ∧
      EvalSProg A popFrameProg regs (.cont r' t s []) := by
  set fr := savFrame ph d u v m; set f3 := pairWord d (pairWord u (pairWord v m)); set f2 := pairWord u (pairWord v m)
  set f1 := pairWord v m; let r1 := setReg (setReg (setReg regs 13 fr) 6 rest) 14 [true]
  let r2 := setReg (setReg (setReg r1 8 ph) 13 f3) 14 [true]
  let r3 := setReg (setReg (setReg r2 9 d) 13 f2) 14 [true]
  let r4 := setReg (setReg (setReg r3 10 u) 13 f1) 14 [true]
  let r5 := setReg (setReg (setReg r4 11 v) 12 m) 14 [true]
  have h1 : EvalSProg A (.instr (.unpair 6 13 6 14)) regs
      (.cont r1 (execStraight (.unpair 6 13 6 14) regs).2 (max (regsSpace regs) (regsSpace r1)) []) := by
    simpa [execStraight, h6, r1, fr] using EvalSProg.straight (A := A) (i := .unpair 6 13 6 14) rfl regs
  have h13_1 : getReg r1 13 = fr := by
    rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_self (by omega)]
  have h2 : EvalSProg A (.instr (.unpair 13 8 13 14)) r1
      (.cont r2 (execStraight (.unpair 13 8 13 14) r1).2 (max (regsSpace r1) (regsSpace r2)) []) := by
    simpa [execStraight, h13_1, fr, savFrame, f3, r2] using
      EvalSProg.straight (A := A) (i := .unpair 13 8 13 14) rfl r1
  have h13_2 : getReg r2 13 = f3 := by rw [getReg_setReg_ne (by omega), getReg_setReg_self (by simp [r1]; omega)]
  have h3 : EvalSProg A (.instr (.unpair 13 9 13 14)) r2
      (.cont r3 (execStraight (.unpair 13 9 13 14) r2).2 (max (regsSpace r2) (regsSpace r3)) []) := by
    simpa [execStraight, h13_2, f3, f2, r3] using EvalSProg.straight (A := A) (i := .unpair 13 9 13 14) rfl r2
  have h13_3 : getReg r3 13 = f2 := by rw [getReg_setReg_ne (by omega), getReg_setReg_self (by simp [r2, r1]; omega)]
  have h4 : EvalSProg A (.instr (.unpair 13 10 13 14)) r3
      (.cont r4 (execStraight (.unpair 13 10 13 14) r3).2 (max (regsSpace r3) (regsSpace r4)) []) := by
    simpa [execStraight, h13_3, f2, f1, r4] using EvalSProg.straight (A := A) (i := .unpair 13 10 13 14) rfl r3
  have h13_4 : getReg r4 13 = f1 := by
    rw [getReg_setReg_ne (by omega), getReg_setReg_self (by simp [r3, r2, r1]; omega)]
  have h5 : EvalSProg A (.instr (.unpair 13 11 12 14)) r4
      (.cont r5 (execStraight (.unpair 13 11 12 14) r4).2 (max (regsSpace r4) (regsSpace r5)) []) := by
    simpa [execStraight, h13_4, f1, r5] using EvalSProg.straight (A := A) (i := .unpair 13 11 12 14) rfl r4
  have hfr_len : fr.length = 2 * ph.length + 2 * d.length + 2 * u.length + 2 * v.length + m.length + 4 :=
    savFrame_length ph d u v m
  have hsp1 : regsSpace r1 ≤ regsSpace regs + fr.length + 1 := by
    have ha := regsSpace_setReg_le regs 13 fr
    have hb : regsSpace (setReg (setReg regs 13 fr) 6 rest) ≤ regsSpace (setReg regs 13 fr) :=
      regsSpace_setReg_le_of_le _ 6 rest (by rw [getReg_setReg_ne (by omega), h6, pairWord_length]; omega)
    have hc := regsSpace_setReg_le (setReg (setReg regs 13 fr) 6 rest) 14 [true]; dsimp [r1]; simp at hc; omega
  have hsp2 : regsSpace r2 ≤ regsSpace r1 + ph.length + 1 := by
    have ha := regsSpace_setReg_le r1 8 ph
    have hb : regsSpace (setReg (setReg r1 8 ph) 13 f3) ≤ regsSpace (setReg r1 8 ph) :=
      regsSpace_setReg_le_of_le _ 13 f3
        (by rw [getReg_setReg_ne (by omega), h13_1]; simp [fr, f3, savFrame, pairWord_length]; omega)
    have hc := regsSpace_setReg_le (setReg (setReg r1 8 ph) 13 f3) 14 [true]; dsimp [r2]; simp at hc; omega
  have hsp3 : regsSpace r3 ≤ regsSpace r2 + d.length + 1 := by
    have ha := regsSpace_setReg_le r2 9 d
    have hb : regsSpace (setReg (setReg r2 9 d) 13 f2) ≤ regsSpace (setReg r2 9 d) :=
      regsSpace_setReg_le_of_le _ 13 f2
        (by rw [getReg_setReg_ne (by omega), h13_2]; simp [f3, f2, pairWord_length]; omega)
    have hc := regsSpace_setReg_le (setReg (setReg r2 9 d) 13 f2) 14 [true]; dsimp [r3]; simp at hc; omega
  have hsp4 : regsSpace r4 ≤ regsSpace r3 + u.length + 1 := by
    have ha := regsSpace_setReg_le r3 10 u
    have hb : regsSpace (setReg (setReg r3 10 u) 13 f1) ≤ regsSpace (setReg r3 10 u) :=
      regsSpace_setReg_le_of_le _ 13 f1
        (by rw [getReg_setReg_ne (by omega), h13_3]; simp [f2, f1, pairWord_length]; omega)
    have hc := regsSpace_setReg_le (setReg (setReg r3 10 u) 13 f1) 14 [true]; dsimp [r4]; simp at hc; omega
  have hsp5 : regsSpace r5 ≤ regsSpace r4 + v.length + m.length + 1 := by
    have ha := regsSpace_setReg_le r4 11 v; have hb := regsSpace_setReg_le (setReg r4 11 v) 12 m
    have hc := regsSpace_setReg_le (setReg (setReg r4 11 v) 12 m) 14 [true]; dsimp [r5]; simp at hc; omega
  refine ⟨r5, _, _, by simp [r5, r4, r3, r2, r1], ?_, ?_, ?_, ?_, ?_, ?_, ?_, by omega, ?_,
    by simpa [popFrameProg, seqList] using h1.seq_cont (h2.seq_cont (h3.seq_cont (h4.seq_cont h5)))⟩
  · intro i hi; simp only [r5, r4, r3, r2, r1]
    repeat rw [getReg_setReg_ne (by omega)]
  · simp only [r5, r4, r3, r2, r1]
    repeat (first | rw [getReg_setReg_self (by simp; omega)] | rw [getReg_setReg_ne (by omega)])
  · simp only [r5, r4, r3, r2, r1]
    repeat (first | rw [getReg_setReg_self (by simp; omega)] | rw [getReg_setReg_ne (by omega)])
  · simp only [r5, r4, r3, r2, r1]
    repeat (first | rw [getReg_setReg_self (by simp; omega)] | rw [getReg_setReg_ne (by omega)])
  · simp only [r5, r4, r3, r2, r1]
    repeat (first | rw [getReg_setReg_self (by simp; omega)] | rw [getReg_setReg_ne (by omega)])
  · simp only [r5, r4, r3, r2, r1]
    repeat (first | rw [getReg_setReg_self (by simp; omega)] | rw [getReg_setReg_ne (by omega)])
  · simp only [r5, r4, r3, r2, r1]
    repeat (first | rw [getReg_setReg_self (by simp; omega)] | rw [getReg_setReg_ne (by omega)])
  · repeat apply max_le
    all_goals omega

/-- Compact `EvalSProg` helper for the shared tail of pushing parent + child Savitch frames:
sets `8 := [phParent]`, pushes parent, drops `9`, clears `8`, copies `12` to `dstSlot` (`10` or `11`),
clears `12`, pushes child. -/
private theorem evalSProg_pushPairFrames (A : Oracle) (phParent : Bool) (dstSlot : Nat)
    (d' u v m rest : Word) (regs : List Word)
    (hlen : 14 ≤ regs.length) (hdst : dstSlot = 10 ∨ dstSlot = 11)
    (h6 : getReg regs 6 = rest) (h9 : getReg regs 9 = true :: d')
    (h10 : getReg regs 10 = u) (h11 : getReg regs 11 = v) (h12 : getReg regs 12 = m) :
    let fp := savFrame [phParent] (true :: d') u v m
    let fc := savFrame [] d' (if dstSlot = 10 then m else u) (if dstSlot = 11 then m else v) []
    ∃ r' t s, r'.length = regs.length ∧ (∀ i, i < 6 ∨ i = 7 ∨ 14 ≤ i → getReg r' i = getReg regs i) ∧
      getReg r' 6 = pairWord fc (pairWord fp rest) ∧
      regsSpace r' ≤ regsSpace regs + 6 * fp.length + 6 * fc.length + 20 ∧
      s ≤ regsSpace regs + 12 * fp.length + 12 * fc.length + 40 ∧
      EvalSProg A (seqList [setBoolProg 8 phParent, pushFrameProg, .instr (.drop 9),
        .instr (.clear 8), .instr (.copy 12 dstSlot), .instr (.clear 12), pushFrameProg])
        regs (.cont r' t s []) := by
  set fp := savFrame [phParent] (true :: d') u v m
  set fc := savFrame [] d' (if dstSlot = 10 then m else u) (if dstSlot = 11 then m else v) []
  have h1 := evalSProg_setBoolProg A 8 phParent regs (by omega); let r1 := setReg regs 8 [phParent]
  have hlen1 : 14 ≤ r1.length := by simp [r1]; omega
  obtain ⟨t2, s2, hs2, h2⟩ := evalSProg_pushFrameProg A r1 hlen1
  have hfr1 : savFrame (getReg r1 8) (getReg r1 9) (getReg r1 10) (getReg r1 11) (getReg r1 12) = fp := by
    dsimp only [r1, fp]
    rw [getReg_setReg_self (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
      getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), h9, h10, h11, h12]
  have h6_1 : getReg r1 6 = rest := by rw [getReg_setReg_ne (by omega), h6]
  rw [hfr1] at hs2 h2; rw [h6_1] at h2; let r2 := setReg (setReg r1 13 fp) 6 (pairWord fp rest)
  let r3 := setReg r2 9 d'; let r4 := setReg r3 8 []; let r5 := setReg r4 dstSlot m; let r6 := setReg r5 12 []
  have h3 : EvalSProg A (.instr (.drop 9)) r2
      (.cont r3 1 (max (regsSpace r2) (regsSpace r3)) []) := by
    have hg : getReg r2 9 = true :: d' := by
      rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), h9]
    simpa [execStraight, hg, r3] using EvalSProg.straight (A := A) (i := .drop 9) rfl r2
  have h4 : EvalSProg A (.instr (.clear 8)) r3
      (.cont r4 1 (max (regsSpace r3) (regsSpace r4)) []) := by
    simpa [execStraight, r4] using EvalSProg.straight (A := A) (i := .clear 8) rfl r3
  have h5 : EvalSProg A (.instr (.copy 12 dstSlot)) r4
      (.cont r5 (m.length + 1) (max (regsSpace r4) (regsSpace r5)) []) := by
    have hg : getReg r4 12 = m := by
      dsimp only [r4, r3, r2, r1]
      rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
        getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), h12]
    simpa [execStraight, hg, r5] using EvalSProg.straight (A := A) (i := .copy 12 dstSlot) rfl r4
  have h6e : EvalSProg A (.instr (.clear 12)) r5
      (.cont r6 1 (max (regsSpace r5) (regsSpace r6)) []) := by
    simpa [execStraight, r6] using EvalSProg.straight (A := A) (i := .clear 12) rfl r5
  have hlen6 : 14 ≤ r6.length := by simp [r6, r5, r4, r3, r2, r1]; omega
  obtain ⟨t7, s7, hs7, h7⟩ := evalSProg_pushFrameProg A r6 hlen6
  have hfr2 : savFrame (getReg r6 8) (getReg r6 9) (getReg r6 10) (getReg r6 11) (getReg r6 12) = fc := by
    have hg8 : getReg r6 8 = [] := by
      rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_self (by simp [r3, r2, r1]; omega)]
    have hg9 : getReg r6 9 = d' := by
      rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
        getReg_setReg_self (by simp [r2, r1]; omega)]
    have hg12 : getReg r6 12 = [] := getReg_setReg_self (by simp [r5, r4, r3, r2, r1]; omega) []
    rcases hdst with rfl | rfl
    · have hg10 : getReg r6 10 = m := by
        rw [getReg_setReg_ne (by omega), getReg_setReg_self (by simp [r4, r3, r2, r1]; omega)]
      have hg11 : getReg r6 11 = v := by
        dsimp only [r6, r5, r4, r3, r2, r1]
        rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
          getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
          getReg_setReg_ne (by omega), h11]
      simp [hg8, hg9, hg10, hg11, hg12, fc]
    · have hg10 : getReg r6 10 = u := by
        dsimp only [r6, r5, r4, r3, r2, r1]
        rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
          getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
          getReg_setReg_ne (by omega), h10]
      have hg11 : getReg r6 11 = m := by
        rw [getReg_setReg_ne (by omega), getReg_setReg_self (by simp [r4, r3, r2, r1]; omega)]
      simp [hg8, hg9, hg10, hg11, hg12, fc]
  have h6_6 : getReg r6 6 = pairWord fp rest := by
    rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
      getReg_setReg_ne (by omega), getReg_setReg_self (by simp [r1]; omega)]
  rw [hfr2] at hs7 h7; rw [h6_6] at h7
  have hsp1c : regsSpace (setReg regs 8 []) ≤ regsSpace regs := regsSpace_setReg_le_of_le regs 8 [] (by simp)
  have hsp1 : regsSpace r1 ≤ regsSpace regs + 1 := by simpa [r1] using regsSpace_setReg_le regs 8 [phParent]
  have hsp2 : regsSpace r2 ≤ regsSpace r1 + 3 * fp.length + 1 := by
    have ha := regsSpace_setReg_le r1 13 fp
    have heq := regsSpace_setReg_eq_sub_add (setReg r1 13 fp) 6 (pairWord fp rest) (by simp [r1]; omega)
    have h6a : getReg (setReg r1 13 fp) 6 = rest := by rw [getReg_setReg_ne (by omega), h6_1]
    rw [h6a, pairWord_length] at heq; dsimp [r2]; omega
  have hsp3 : regsSpace r3 ≤ regsSpace r2 := regsSpace_setReg_le_of_le r2 9 d' (by
      have hg : getReg r2 9 = true :: d' := by
        rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), h9]
      rw [hg]; simp)
  have hsp4 : regsSpace r4 ≤ regsSpace r3 := regsSpace_setReg_le_of_le r3 8 [] (by simp)
  have hm_le : m.length ≤ fp.length := by simp [fp, savFrame_length]; omega
  have hsp5 : regsSpace r5 ≤ regsSpace r4 + m.length := regsSpace_setReg_le r4 dstSlot m
  have hsp6 : regsSpace r6 ≤ regsSpace r5 := regsSpace_setReg_le_of_le r5 12 [] (by simp)
  let r7 := setReg (setReg r6 13 fc) 6 (pairWord fc (pairWord fp rest))
  have hsp7 : regsSpace r7 ≤ regsSpace r6 + 3 * fc.length + 1 := by
    have ha := regsSpace_setReg_le r6 13 fc
    have heq := regsSpace_setReg_eq_sub_add (setReg r6 13 fc) 6 (pairWord fc (pairWord fp rest))
      (by simp [r6, r5, r4, r3, r2, r1]; omega)
    have h6a : getReg (setReg r6 13 fc) 6 = pairWord fp rest := by rw [getReg_setReg_ne (by omega), h6_6]
    have h6le : (pairWord fp rest).length ≤ regsSpace (setReg r6 13 fc) := by
      rw [← h6a]; exact getReg_length_le_regsSpace _ _
    have hpl : (pairWord fc (pairWord fp rest)).length = 2 * fc.length + (pairWord fp rest).length + 1 :=
      pairWord_length fc (pairWord fp rest)
    rw [h6a, hpl] at heq; dsimp [r7]; omega
  have hall := h1.seq_cont (h2.seq_cont (h3.seq_cont (h4.seq_cont (h5.seq_cont (h6e.seq_cont h7)))))
  refine ⟨r7, _, _, by simp [r7, r6, r5, r4, r3, r2, r1], ?_,
    getReg_setReg_self (by simp [r6, r5, r4, r3, r2, r1]; omega) _, by omega, ?_,
    by simpa [seqList] using hall⟩
  · intro i hi; simp only [r7, r6, r5, r4, r3, r2, r1]
    rcases hdst with rfl | rfl <;> (repeat rw [getReg_setReg_ne (by omega)])
  · repeat apply max_le
    all_goals dsimp [r1] at *; omega

private theorem savitch_regs_ext_67 {r1 r2 : List Word} {w6 w7 : Word}
    (hl : r1.length = r2.length) (h8 : 8 ≤ r1.length)
    (hlt : ∀ i < 6, getReg r1 i = getReg r2 i)
    (hge : ∀ i, 8 ≤ i → getReg r1 i = getReg r2 i) :
    setReg (setReg r1 6 w6) 7 w7 = setReg (setReg r2 6 w6) 7 w7 := by
  apply List.ext_getElem (by simp [hl]); intro i hi1 hi2
  have hget : ∀ (l : List Word) (j : Nat) (hj : j < l.length), l[j] = getReg l j :=
    fun l j hj => by simp [getReg, List.getD_eq_getElem?_getD, hj]
  rw [hget _ i hi1, hget _ i hi2]
  by_cases h7 : i = 7
  · subst h7; rw [getReg_setReg_self (by simp; omega), getReg_setReg_self (by simp; omega)]
  · rw [getReg_setReg_ne (Ne.symm h7), getReg_setReg_ne (Ne.symm h7)]
    by_cases h6 : i = 6
    · subst h6; rw [getReg_setReg_self (by omega), getReg_setReg_self (by omega)]
    · rw [getReg_setReg_ne (Ne.symm h6), getReg_setReg_ne (Ne.symm h6)]
      by_cases hi : i < 6; · exact hlt i hi
      · exact hge i (by omega)

private theorem savitch_space_base_le {r1 r2 : List Word}
    (hl : r1.length = r2.length) (h8 : 8 ≤ r1.length)
    (h7 : (getReg r1 7).length ≤ 1)
    (hlt : ∀ i < 6, getReg r1 i = getReg r2 i)
    (hclr : ∀ i, 8 ≤ i → getReg r1 i = []) :
    regsSpace (setReg r1 6 []) ≤ regsSpace (setReg r2 6 []) + 1 :=
  regsSpace_le_of_pointwise_one (d := 7) (B := 1) (by simp [hl])
    (by rw [getReg_setReg_ne (by omega)]; omega)
    (fun i _ hne7 => by
      by_cases h6 : i = 6
      · subst h6; rw [getReg_setReg_self (by omega), getReg_setReg_self (by omega)]
      · rw [getReg_setReg_ne (Ne.symm h6), getReg_setReg_ne (Ne.symm h6)]
        by_cases hi : i < 6; · rw [hlt i hi]
        · rw [hclr i (by omega)]; simp)

private theorem savitch_sp_split {regs : List Word} {w6 : Word} (h7 : 7 ≤ regs.length)
    (h6 : getReg regs 6 = w6) : regsSpace regs = regsSpace (setReg regs 6 []) + w6.length := by
  have heq := regsSpace_setReg_eq_sub_add regs 6 [] (by omega); rw [h6] at heq; simp at heq; omega

private theorem savitch_stepWrap (M : BQMachine) (A : Oracle) (regs rMid : List Word)
    (sNew resNew : Word) (t1 s1 t2 s2 : Nat) (tr2 : List (Word × Bool)) (rPop : List Word) (Bnd : Nat)
    (hlen : regs.length = 22 + M.numRegs) (hlp : rPop.length = 22 + M.numRegs)
    (hlm : rMid.length = 22 + M.numRegs) (hclr0 : ∀ r, 8 ≤ r → getReg regs r = [])
    (hltM : ∀ i < 6, getReg rMid i = getReg regs i) (h6M : getReg rMid 6 = sNew)
    (h7M : getReg rMid 7 = resNew)
    (hpop : EvalSProg A popFrameProg regs (.cont rPop t1 s1 []))
    (hmid : EvalSProg A (.ifEmpty 8 (.ifEmpty 9 (seqList [baseCheckProg M, .instr (.copy 14 7)])
        (seqList [makeZeroWordProg 2 12 18, setBoolProg 8 false, pushFrameProg,
          .instr (.drop 9), .instr (.clear 8), .instr (.copy 12 11), .instr (.clear 12), pushFrameProg]))
      (.ifHead 8 (.ifHead 7 .skip advanceMProg)
        (.ifHead 7 (seqList [setBoolProg 8 true, pushFrameProg, .instr (.drop 9), .instr (.clear 8),
          .instr (.copy 12 10), .instr (.clear 12), pushFrameProg]) advanceMProg)))
      rPop (.cont rMid t2 s2 tr2))
    (hb1 : s1 ≤ Bnd) (hb2 : s2 ≤ Bnd) (hbm : regsSpace rMid ≤ Bnd) :
    ∃ t s, s ≤ Bnd ∧ EvalSProg A (savitchBodyProg M) regs (.cont (setReg (setReg regs 6 sNew) 7 resNew) t s tr2) := by
  obtain ⟨rEnd, t3, hlen3, hclr3, hpres3, _, _, h3⟩ := evalSProg_clearFromProg A 8 (14 + M.numRegs) rMid (by omega)
  have hrEq : rEnd = setReg (setReg regs 6 sNew) 7 resNew := by
    apply List.ext_getElem (by simp [hlen3, hlm, hlen]); intro i hi1 hi2
    have hget : ∀ (l : List Word) (j : Nat) (hj : j < l.length), l[j] = getReg l j :=
      fun l j hj => by simp [getReg, List.getD_eq_getElem?_getD, hj]
    rw [hget _ i hi1, hget _ i hi2]
    by_cases h7 : i = 7
    · subst h7; rw [hpres3 7 (Or.inl (by omega)), h7M, getReg_setReg_self (by simp [hlen]; omega)]
    · rw [getReg_setReg_ne (Ne.symm h7)]
      by_cases h6 : i = 6
      · subst h6; rw [hpres3 6 (Or.inl (by omega)), h6M, getReg_setReg_self (by omega)]
      · rw [getReg_setReg_ne (Ne.symm h6)]
        by_cases hlt : i < 6
        · rw [hpres3 i (Or.inl (by omega)), hltM i hlt]
        · rw [hclr3 i (by omega) (by omega), hclr0 i (by omega)]
  have hall := hpop.seq_cont (hmid.seq_cont h3); rw [hrEq] at hall
  exact ⟨_, _, max_le hb1 (max_le hb2 hbm), by simpa [savitchBodyProg, seqList] using hall⟩

private theorem savitch_step_init (M : BQMachine) (A : Oracle) (S d : Nat) (u v rest : Word)
    (regs : List Word) (hd : d + 1 ≤ cfgWidth M S + 1)
    (hu : u.length ≤ cfgWidth M S + 1) (hv : v.length ≤ cfgWidth M S + 1)
    (hlen : regs.length = 22 + M.numRegs)
    (hW : getReg regs 2 = List.replicate (cfgWidth M S + 1) true)
    (h6 : getReg regs 6 = pairWord (savFrame [] (List.replicate (d + 1) true) u v []) rest)
    (hclr0 : ∀ r, 8 ≤ r → getReg regs r = []) :
    let W := cfgWidth M S; let F := 10 * W + 20
    let Bnd := 600000 * (regsSpace (setReg regs 6 []) + rest.length + (d + 2) * (2 * F + 2) + W + 30)
    ∃ tI sI, sI ≤ Bnd ∧ EvalSProg A (savitchBodyProg M) regs
        (.cont (setReg (setReg regs 6 (pairWord (savFrame [] (List.replicate d true) u (natToBits (W + 1) 0) [])
            (pairWord (savFrame [false] (List.replicate (d + 1) true) u v (natToBits (W + 1) 0)) rest)))
          7 (getReg regs 7)) tI sI []) := by
  intro W F Bnd; set dW := List.replicate (d + 1) true; set d' := List.replicate d true
  have hdW : dW = true :: d' := List.replicate_succ
  have hmul2 : 2 * (2 * F + 2) ≤ (d + 2) * (2 * F + 2) := Nat.mul_le_mul_right _ (by omega)
  have hfr0 : (savFrame [] dW u v []).length ≤ F := by simp [dW, savFrame_length, F]; omega
  have hsp0 := savitch_sp_split (by omega) h6
  have hpair0 : (pairWord (savFrame [] dW u v []) rest).length =
      2 * (savFrame [] dW u v []).length + rest.length + 1 := pairWord_length _ _
  obtain ⟨rPop, tPop, sPop, hlp, hothP, h6P, h8P, h9P, h10P, h11P, _, hspP, hsP, hpop⟩ :=
    evalSProg_popFrameProg A [] dW u v [] rest regs (by omega) h6
  obtain ⟨rZ, _, sZ, hlenZ, h12Z, _, hothZ, hspZ, hsZ, hZ⟩ :=
    evalSProg_makeZeroWordProg A 2 12 18 rPop (by omega) (by omega) (by omega)
  have h2P : getReg rPop 2 = List.replicate (W + 1) true := (hothP 2 (Or.inl (by omega))).trans hW
  rw [h2P, List.length_replicate] at h12Z hspZ hsZ; rw [← natToBits_zero] at h12Z
  obtain ⟨rP, _, sP, hlenP, hothPr, h6Pr, hspPr, hsPr, hPr⟩ :=
    evalSProg_pushPairFrames A false 11 d' u v (natToBits (W + 1) 0) rest rZ
      (by omega) (Or.inr rfl) ((hothZ 6 (by omega) (by omega)).trans h6P)
      ((hothZ 9 (by omega) (by omega)).trans (by rw [h9P, hdW]))
      ((hothZ 10 (by omega) (by omega)).trans h10P) ((hothZ 11 (by omega) (by omega)).trans h11P) h12Z
  have hfp_le : (savFrame [false] (true :: d') u v (natToBits (W + 1) 0)).length ≤ F := by
    simp [savFrame_length, d', natToBits_length, F]; omega
  have hfc_le : (savFrame [] d' u (natToBits (W + 1) 0) []).length ≤ F := by
    simp [savFrame_length, d', natToBits_length, F]; omega
  exact savitch_stepWrap M A regs rP
    (pairWord (savFrame [] d' u (natToBits (W + 1) 0) [])
      (pairWord (savFrame [false] dW u v (natToBits (W + 1) 0)) rest))
    (getReg regs 7) tPop sPop _ _ [] rPop Bnd hlen (by omega) (by omega) hclr0
    (fun i hi => (hothPr i (Or.inl hi)).trans ((hothZ i (by omega) (by omega)).trans (hothP i (Or.inl hi))))
    (by simpa [hdW] using h6Pr)
    ((hothPr 7 (Or.inr (Or.inl rfl))).trans ((hothZ 7 (by omega) (by omega)).trans (hothP 7 (Or.inr (Or.inl rfl)))))
    hpop (by
      simpa [seqList] using EvalSProg.ifEmpty_nil_cont h8P
        (EvalSProg.ifEmpty_cons_cont (by rw [h9P, hdW]; simp) (hZ.seq_cont hPr)))
    (by dsimp [Bnd, F] at *; omega)
    (by dsimp [Bnd, F] at *; repeat (first | apply max_le | omega))
    (by dsimp [Bnd, F] at *; omega)

private theorem savitch_step_advZero (M : BQMachine) (A : Oracle) (S d : Nat) (phB : Bool)
    (u v rest : Word) (rA : List Word) (B0 : Nat)
    (hd : d + 1 ≤ cfgWidth M S + 1) (hu : u.length ≤ cfgWidth M S + 1) (hv : v.length ≤ cfgWidth M S + 1)
    (hlrA : rA.length = 22 + M.numRegs) (hB0 : regsSpace (setReg rA 6 []) ≤ B0 + 1)
    (h6A : getReg rA 6 = pairWord (savFrame [phB] (List.replicate (d + 1) true) u v
      (natToBits (cfgWidth M S + 1) (2 ^ (cfgWidth M S + 1) - 1))) rest)
    (h7A : getReg rA 7 = [false]) (hclrA : ∀ r, 8 ≤ r → getReg rA r = []) :
    let W := cfgWidth M S; let F := 10 * W + 20
    let Bnd := 600000 * (B0 + rest.length + (d + 2) * (2 * F + 2) + W + 30)
    ∃ t s, s ≤ Bnd ∧ EvalSProg A (savitchBodyProg M) rA (.cont (setReg (setReg rA 6 rest) 7 [false]) t s []) := by
  intro W F Bnd; set dW := List.replicate (d + 1) true; set m := natToBits (W + 1) (2 ^ (W + 1) - 1)
  have hm_len : m.length = W + 1 := natToBits_length _ _
  have hmul2 : 2 * (2 * F + 2) ≤ (d + 2) * (2 * F + 2) := Nat.mul_le_mul_right _ (by omega)
  have hfrA : (savFrame [phB] dW u v m).length ≤ F := by simp [dW, savFrame_length, hm_len, F]; omega
  have hspA := savitch_sp_split (by omega) h6A
  have hpairA : (pairWord (savFrame [phB] dW u v m) rest).length =
      2 * (savFrame [phB] dW u v m).length + rest.length + 1 := pairWord_length _ _
  obtain ⟨rPop, tPop, sPop, hlp, hothP, h6P, h8P, _, _, _, h12P, hspP, hsP, hpop⟩ :=
    evalSProg_popFrameProg A [phB] dW u v m rest rA (by omega) h6A
  have h7P : getReg rPop 7 = [false] := (hothP 7 (Or.inr (Or.inl rfl))).trans h7A
  have hincEq : incFixedBits m = (List.replicate (W + 1) false, true) := incFixedBits_natToBits_max (W + 1)
  let r1 := setReg (setReg rPop 12 (List.replicate (W + 1) false)) 13 [true]
  have hinc' : EvalSProg A (.instr (.incFixed 12 13)) rPop
      (.cont r1 (execStraight (.incFixed 12 13) rPop).2 (max (regsSpace rPop) (regsSpace r1)) []) := by
    simpa [execStraight, h12P, hincEq, r1] using EvalSProg.straight (A := A) (i := .incFixed 12 13) rfl rPop
  have hsb := evalSProg_setBoolProg A 7 false r1 (by simp [r1, hlp, hlrA]; omega)
  have h13_1 : getReg r1 13 = [true] := getReg_setReg_self (by simp [hlp, hlrA]; omega) _
  have hsp1 : regsSpace r1 ≤ regsSpace rPop + 1 := by
    have ha := regsSpace_setReg_le_of_le rPop 12 (List.replicate (W + 1) false)
        (by rw [h12P, hm_len, List.length_replicate])
    have hb := regsSpace_setReg_le (setReg rPop 12 (List.replicate (W + 1) false)) 13 [true]
    dsimp [r1]; simp at hb; omega
  have hsp2c : regsSpace (setReg r1 7 []) ≤ regsSpace r1 := regsSpace_setReg_le_of_le r1 7 [] (by simp)
  have hsp2 : regsSpace (setReg r1 7 [false]) ≤ regsSpace r1 + 1 :=
      le_trans (regsSpace_setReg_le r1 7 [false]) (by simp)
  have hMid : ∃ tM sM, sM ≤ Bnd ∧ EvalSProg A (.ifEmpty 8 (.ifEmpty 9 (seqList [baseCheckProg M, .instr (.copy 14 7)])
        (seqList [makeZeroWordProg 2 12 18, setBoolProg 8 false, pushFrameProg,
          .instr (.drop 9), .instr (.clear 8), .instr (.copy 12 11), .instr (.clear 12), pushFrameProg]))
      (.ifHead 8 (.ifHead 7 .skip advanceMProg)
        (.ifHead 7 (seqList [setBoolProg 8 true, pushFrameProg, .instr (.drop 9), .instr (.clear 8),
          .instr (.copy 12 10), .instr (.clear 12), pushFrameProg]) advanceMProg)))
      rPop (.cont (setReg r1 7 [false]) tM sM []) := by
    cases phB with
    | true =>
        refine ⟨_, _, ?_, by
          simpa [advanceMProg, seqList] using
          EvalSProg.ifEmpty_cons_cont (by rw [h8P]; simp) (EvalSProg.ifHead_true_cont h8P
            (EvalSProg.ifHead_false_cont (fun _ h => by rw [h7P] at h; cases h)
              (hinc'.seq_cont (EvalSProg.ifHead_true_cont h13_1 hsb))))⟩
        dsimp [Bnd, F] at *; repeat (first | apply max_le | omega)
    | false =>
        refine ⟨_, _, ?_, by
          simpa [advanceMProg, seqList] using
          EvalSProg.ifEmpty_cons_cont (by rw [h8P]; simp)
            (EvalSProg.ifHead_false_cont (fun _ h => by rw [h8P] at h; cases h)
              (EvalSProg.ifHead_false_cont (fun _ h => by rw [h7P] at h; cases h)
                (hinc'.seq_cont (EvalSProg.ifHead_true_cont h13_1 hsb))))⟩
        dsimp [Bnd, F] at *; repeat (first | apply max_le | omega)
  obtain ⟨tM, sM, hsM, hmid⟩ := hMid
  exact savitch_stepWrap M A rA (setReg r1 7 [false]) rest [false] tPop sPop tM sM [] rPop Bnd hlrA
    (by omega) (by simp [r1, hlp, hlrA]) hclrA
    (fun i hi => by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
      getReg_setReg_ne (by omega), hothP i (Or.inl hi)])
    (by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), h6P])
    (getReg_setReg_self (by simp [r1, hlp, hlrA]; omega) _)
    hpop hmid (by dsimp [Bnd, F] at *; omega) hsM (by dsimp [Bnd, F] at *; omega)

private theorem savitch_step_advSucc (M : BQMachine) (A : Oracle) (S d k : Nat) (phB : Bool)
    (u v rest : Word) (rA : List Word) (B0 : Nat)
    (hd : d + 1 ≤ cfgWidth M S + 1) (hklt : k + 1 < 2 ^ (cfgWidth M S + 1))
    (hu : u.length ≤ cfgWidth M S + 1) (hv : v.length ≤ cfgWidth M S + 1)
    (hlrA : rA.length = 22 + M.numRegs) (hB0 : regsSpace (setReg rA 6 []) ≤ B0 + 1)
    (h6A : getReg rA 6 = pairWord (savFrame [phB] (List.replicate (d + 1) true) u v
      (natToBits (cfgWidth M S + 1) k)) rest)
    (h7A : getReg rA 7 = [false]) (hclrA : ∀ r, 8 ≤ r → getReg rA r = []) :
    let W := cfgWidth M S; let F := 10 * W + 20
    let Bnd := 600000 * (B0 + rest.length + (d + 2) * (2 * F + 2) + W + 30); let m' := natToBits (W + 1) (k + 1)
    ∃ t s, s ≤ Bnd ∧ EvalSProg A (savitchBodyProg M) rA
      (.cont (setReg (setReg rA 6 (pairWord (savFrame [] (List.replicate d true) u m' [])
          (pairWord (savFrame [false] (List.replicate (d + 1) true) u v m') rest))) 7 [false]) t s []) := by
  intro W F Bnd m'; set dW := List.replicate (d + 1) true; set d' := List.replicate d true
  have hdW : dW = true :: d' := List.replicate_succ; set m := natToBits (W + 1) k
  have hm_len : m.length = W + 1 := natToBits_length _ _; have hm'_len : m'.length = W + 1 := natToBits_length _ _
  have hmul2 : 2 * (2 * F + 2) ≤ (d + 2) * (2 * F + 2) := Nat.mul_le_mul_right _ (by omega)
  have hfrA : (savFrame [phB] dW u v m).length ≤ F := by simp [dW, savFrame_length, hm_len, F]; omega
  have hspA := savitch_sp_split (by omega) h6A
  have hpairA : (pairWord (savFrame [phB] dW u v m) rest).length =
      2 * (savFrame [phB] dW u v m).length + rest.length + 1 := pairWord_length _ _
  obtain ⟨rPop, tPop, sPop, hlp, hothP, h6P, h8P, h9P, h10P, h11P, h12P, hspP, hsP, hpop⟩ :=
    evalSProg_popFrameProg A [phB] dW u v m rest rA (by omega) h6A
  have h7P : getReg rPop 7 = [false] := (hothP 7 (Or.inr (Or.inl rfl))).trans h7A
  have hincEq : incFixedBits m = (m', false) := incFixedBits_natToBits_lt (W + 1) k hklt
  let r1 := setReg (setReg rPop 12 m') 13 [false]
  have hinc' : EvalSProg A (.instr (.incFixed 12 13)) rPop
      (.cont r1 (execStraight (.incFixed 12 13) rPop).2 (max (regsSpace rPop) (regsSpace r1)) []) := by
    simpa [execStraight, h12P, hincEq, r1] using EvalSProg.straight (A := A) (i := .incFixed 12 13) rfl rPop
  have h13_1 : getReg r1 13 = [false] := getReg_setReg_self (by simp [hlp, hlrA]; omega) _
  obtain ⟨rP, _, sP, hlenP, hothPr, h6Pr, hspPr, hsPr, hPr⟩ :=
    evalSProg_pushPairFrames A false 11 d' u v m' rest r1 (by simp [r1, hlp, hlrA]; omega) (Or.inr rfl)
      (by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), h6P])
      (by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), h9P, hdW])
      (by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), h10P])
      (by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), h11P])
      (by rw [getReg_setReg_ne (by omega), getReg_setReg_self (by simp [hlp, hlrA]; omega)])
  have hsp1 : regsSpace r1 ≤ regsSpace rPop + 1 := by
    have ha := regsSpace_setReg_le_of_le rPop 12 m' (by rw [h12P, hm_len, hm'_len])
    have hb := regsSpace_setReg_le (setReg rPop 12 m') 13 [false]; dsimp [r1]; simp at hb; omega
  have hfp' : (savFrame [false] (true :: d') u v m').length ≤ F := by simp [savFrame_length, d', hm'_len, F]; omega
  have hfc' : (savFrame [] d' u m' []).length ≤ F := by simp [savFrame_length, d', hm'_len, F]; omega
  have hMid : ∃ tM sM, sM ≤ Bnd ∧ EvalSProg A (.ifEmpty 8 (.ifEmpty 9 (seqList [baseCheckProg M, .instr (.copy 14 7)])
        (seqList [makeZeroWordProg 2 12 18, setBoolProg 8 false, pushFrameProg,
          .instr (.drop 9), .instr (.clear 8), .instr (.copy 12 11), .instr (.clear 12), pushFrameProg]))
      (.ifHead 8 (.ifHead 7 .skip advanceMProg)
        (.ifHead 7 (seqList [setBoolProg 8 true, pushFrameProg, .instr (.drop 9), .instr (.clear 8),
          .instr (.copy 12 10), .instr (.clear 12), pushFrameProg]) advanceMProg)))
      rPop (.cont rP tM sM []) := by
    cases phB with
    | true =>
        refine ⟨_, _, ?_, by
          simpa [advanceMProg, seqList] using
          EvalSProg.ifEmpty_cons_cont (by rw [h8P]; simp) (EvalSProg.ifHead_true_cont h8P
            (EvalSProg.ifHead_false_cont (fun _ h => by rw [h7P] at h; cases h)
              (hinc'.seq_cont (EvalSProg.ifHead_false_cont (fun _ h => by rw [h13_1] at h; cases h) hPr))))⟩
        dsimp [Bnd, F] at *; repeat (first | apply max_le | omega)
    | false =>
        refine ⟨_, _, ?_, by
          simpa [advanceMProg, seqList] using
          EvalSProg.ifEmpty_cons_cont (by rw [h8P]; simp)
            (EvalSProg.ifHead_false_cont (fun _ h => by rw [h8P] at h; cases h)
              (EvalSProg.ifHead_false_cont (fun _ h => by rw [h7P] at h; cases h)
                (hinc'.seq_cont (EvalSProg.ifHead_false_cont (fun _ h => by rw [h13_1] at h; cases h) hPr))))⟩
        dsimp [Bnd, F] at *; repeat (first | apply max_le | omega)
  obtain ⟨tM, sM, hsM, hmid⟩ := hMid
  exact savitch_stepWrap M A rA rP
    (pairWord (savFrame [] d' u m' []) (pairWord (savFrame [false] dW u v m') rest)) [false]
    tPop sPop tM sM [] rPop Bnd hlrA (by omega) (by rw [hlenP]; simp [r1, hlp, hlrA]) hclrA
    (fun i hi => by
      rw [hothPr i (Or.inl hi), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hothP i (Or.inl hi)])
    (by simpa [hdW] using h6Pr)
    (by rw [hothPr 7 (Or.inr (Or.inl rfl)), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), h7P])
    hpop hmid (by dsimp [Bnd, F] at *; omega) hsM (by dsimp [Bnd, F] at *; omega)

private theorem savitch_step_rightPush (M : BQMachine) (A : Oracle) (S d : Nat) (u v m rest : Word)
    (rk1 : List Word) (B0 : Nat)
    (hd : d + 1 ≤ cfgWidth M S + 1) (hu : u.length ≤ cfgWidth M S + 1)
    (hv : v.length ≤ cfgWidth M S + 1) (hm : m.length = cfgWidth M S + 1)
    (hlrk1 : rk1.length = 22 + M.numRegs) (hB0 : regsSpace (setReg rk1 6 []) ≤ B0 + 1)
    (h6 : getReg rk1 6 = pairWord (savFrame [false] (List.replicate (d + 1) true) u v m) rest)
    (h7 : getReg rk1 7 = [true]) (hclr : ∀ r, 8 ≤ r → getReg rk1 r = []) :
    let W := cfgWidth M S; let F := 10 * W + 20
    let Bnd := 600000 * (B0 + rest.length + (d + 2) * (2 * F + 2) + W + 30)
    ∃ t s, s ≤ Bnd ∧ EvalSProg A (savitchBodyProg M) rk1
      (.cont (setReg (setReg rk1 6 (pairWord (savFrame [] (List.replicate d true) m v [])
          (pairWord (savFrame [true] (List.replicate (d + 1) true) u v m) rest))) 7 [true]) t s []) := by
  intro W F Bnd; set dW := List.replicate (d + 1) true; set d' := List.replicate d true
  have hdW : dW = true :: d' := List.replicate_succ
  have hmul2 : 2 * (2 * F + 2) ≤ (d + 2) * (2 * F + 2) := Nat.mul_le_mul_right _ (by omega)
  have hfF : (savFrame [false] dW u v m).length ≤ F := by simp [dW, savFrame_length, hm, F]; omega
  have hfT : (savFrame [true] (true :: d') u v m).length ≤ F := by simp [d', savFrame_length, hm, F]; omega
  have hfc : (savFrame [] d' m v []).length ≤ F := by simp [d', savFrame_length, hm, F]; omega
  have hsp1 := savitch_sp_split (by omega) h6
  have hpairF : (pairWord (savFrame [false] dW u v m) rest).length =
      2 * (savFrame [false] dW u v m).length + rest.length + 1 := pairWord_length _ _
  obtain ⟨rPop, tPop, sPop, hlp, hothP, h6P, h8P, h9P, h10P, h11P, h12P, hspP, hsP, hpop⟩ :=
    evalSProg_popFrameProg A [false] dW u v m rest rk1 (by omega) h6
  have h7P : getReg rPop 7 = [true] := (hothP 7 (Or.inr (Or.inl rfl))).trans h7
  obtain ⟨rP, _, sP, hlenP, hothPr, h6Pr, hspPr, hsPr, hPr⟩ :=
    evalSProg_pushPairFrames A true 10 d' u v m rest rPop (by omega) (Or.inl rfl)
      h6P (by rw [h9P, hdW]) h10P h11P h12P
  exact savitch_stepWrap M A rk1 rP
    (pairWord (savFrame [] d' m v []) (pairWord (savFrame [true] dW u v m) rest)) [true]
    tPop sPop _ _ [] rPop Bnd hlrk1 (by omega) (by omega) hclr
    (fun i hi => (hothPr i (Or.inl hi)).trans (hothP i (Or.inl hi)))
    (by simpa [hdW] using h6Pr) ((hothPr 7 (Or.inr (Or.inl rfl))).trans h7P)
    hpop (by
      simpa [seqList] using EvalSProg.ifEmpty_cons_cont (by rw [h8P]; simp)
        (EvalSProg.ifHead_false_cont (fun _ h => by rw [h8P] at h; cases h)
          (EvalSProg.ifHead_true_cont (pF := advanceMProg) h7P hPr)))
    (by dsimp [Bnd, F] at *; omega)
    (by dsimp [Bnd, F] at *; repeat (first | apply max_le | omega))
    (by dsimp [Bnd, F] at *; omega)

private theorem savitch_step_rightAccept (M : BQMachine) (A : Oracle) (S d : Nat) (u v m rest : Word)
    (rk3 : List Word) (B0 : Nat)
    (hd : d + 1 ≤ cfgWidth M S + 1) (hu : u.length ≤ cfgWidth M S + 1)
    (hv : v.length ≤ cfgWidth M S + 1) (hm : m.length = cfgWidth M S + 1)
    (hlrk3 : rk3.length = 22 + M.numRegs) (hB0 : regsSpace (setReg rk3 6 []) ≤ B0 + 1)
    (h6 : getReg rk3 6 = pairWord (savFrame [true] (List.replicate (d + 1) true) u v m) rest)
    (h7 : getReg rk3 7 = [true]) (hclr : ∀ r, 8 ≤ r → getReg rk3 r = []) :
    let W := cfgWidth M S; let F := 10 * W + 20
    let Bnd := 600000 * (B0 + rest.length + (d + 2) * (2 * F + 2) + W + 30)
    ∃ t s, s ≤ Bnd ∧ EvalSProg A (savitchBodyProg M) rk3 (.cont (setReg (setReg rk3 6 rest) 7 [true]) t s []) := by
  intro W F Bnd; set dW := List.replicate (d + 1) true
  have hmul2 : 2 * (2 * F + 2) ≤ (d + 2) * (2 * F + 2) := Nat.mul_le_mul_right _ (by omega)
  have hfT : (savFrame [true] dW u v m).length ≤ F := by simp [dW, savFrame_length, hm, F]; omega
  have hsp3 := savitch_sp_split (by omega) h6
  have hpairT : (pairWord (savFrame [true] dW u v m) rest).length =
      2 * (savFrame [true] dW u v m).length + rest.length + 1 := pairWord_length _ _
  obtain ⟨rPop, tPop, sPop, hlp, hothP, h6P, h8P, _, _, _, _, hspP, hsP, hpop⟩ :=
    evalSProg_popFrameProg A [true] dW u v m rest rk3 (by omega) h6
  have h7P : getReg rPop 7 = [true] := (hothP 7 (Or.inr (Or.inl rfl))).trans h7
  exact savitch_stepWrap M A rk3 rPop rest [true] tPop sPop _ _ [] rPop Bnd hlrk3
    (by omega) (by omega) hclr (fun i hi => hothP i (Or.inl hi)) h6P h7P
    hpop (by
      simpa [seqList] using EvalSProg.ifEmpty_cons_cont (by rw [h8P]; simp)
        (EvalSProg.ifHead_true_cont h8P (EvalSProg.ifHead_true_cont (pF := advanceMProg) h7P (EvalSProg.skip A rPop))))
    (by dsimp [Bnd, F] at *; omega)
    (by dsimp [Bnd, F] at *; repeat (first | apply max_le | omega))
    (by dsimp [Bnd, F] at *; omega)

/-- **Savitch recursion invariant (`evalWhileN_savitchReach`):** starting with a clean scratch bank
(`∀ r ≥ 8, get r = []`) and top frame `(ph=[], d=1^d, u, v, m=[])` above any tail `rest`,
`savitchBodyProg M` terminates at `stack = rest`, `res = [savitchReachBool M A S d u v]`, clean
scratch bank, and peak space `O(|rest| + (d + 1) * W)` (quadratic overall when `d = W + 1`). -/
theorem evalWhileN_savitchReach {M : BQMachine} (hwf : M.WellFormed) (A : Oracle) (S : Nat) :
    let W := cfgWidth M S; let F := 10 * W + 20
    ∀ (d : Nat), d ≤ W + 1 → ∀ (u v rest : Word) (regs : List Word), u.length ≤ W + 1 → v.length ≤ W + 1 →
        regs.length = 22 + M.numRegs →
        getReg regs 1 = List.replicate S true →
        getReg regs 2 = List.replicate (W + 1) true →
        getReg regs 6 = pairWord (savFrame [] (List.replicate d true) u v []) rest →
        (∀ r, 8 ≤ r → getReg regs r = []) →
        ∃ steps t s tr, s ≤ 600000 * (regsSpace (setReg regs 6 []) + rest.length + (d + 1) * (2 * F + 2) + W + 30) ∧
          EvalWhileN A 6 (savitchBodyProg M) steps regs
            (setReg (setReg regs 6 rest) 7 [savitchReachBool M A S d u v]) t s tr := by
  intro W F d
  have hS_le_W : S ≤ W := by dsimp [W, cfgWidth]; omega
  have hC_le_W : M.code.length ≤ W := by dsimp [W, cfgWidth]; omega
  have hR_le_W : M.numRegs ≤ W := by dsimp [W, cfgWidth]; omega
  induction d with
  | zero =>
      intro _ u v rest regs hu hv hlen hS hW h6 hclr0
      have hfr0 : (savFrame [] [] u v []).length ≤ F := by simp [savFrame_length, F]; omega
      have hsp0 := savitch_sp_split (by omega) h6
      have hpair0 : (pairWord (savFrame [] [] u v []) rest).length =
          2 * (savFrame [] [] u v []).length + rest.length + 1 := pairWord_length _ _
      obtain ⟨rPop, tPop, sPop, hlp, hothP, h6P, h8P, h9P, h10P, h11P, _, hspP, hsP, hpop⟩ :=
        evalSProg_popFrameProg A [] [] u v [] rest regs (by omega) h6
      obtain ⟨_, sB, _, hsB, hB⟩ := evalSProg_baseCheckProg hwf A S rPop (by omega)
        ((hothP 1 (Or.inl (by omega))).trans hS) (fun r hr => (hothP r (Or.inr (Or.inr hr))).trans (hclr0 r (by omega)))
      rw [h10P, h11P] at hsB hB; let rB := setReg rPop 14 [savitchBaseBool M A S u v]
      let rC := setReg rB 7 [savitchBaseBool M A S u v]
      have hC : EvalSProg A (.instr (.copy 14 7)) rB (.cont rC 2 (max (regsSpace rB) (regsSpace rC)) []) := by
        have hg : getReg rB 14 = [savitchBaseBool M A S u v] := getReg_setReg_self (by omega) _
        simpa [execStraight, hg, rC] using EvalSProg.straight (A := A) (i := .copy 14 7) rfl rB
      have hspB : regsSpace rB ≤ regsSpace rPop + 1 := le_trans (regsSpace_setReg_le rPop 14 _) (by simp)
      have hspC : regsSpace rC ≤ regsSpace rB + 1 := le_trans (regsSpace_setReg_le rB 7 _) (by simp)
      set Bnd := 600000 * (regsSpace (setReg regs 6 []) + rest.length + 1 * (2 * F + 2) + W + 30)
      obtain ⟨_, _, hsAll, hevAll⟩ := savitch_stepWrap M A regs rC rest [savitchBaseBool M A S u v]
        tPop sPop _ _ _ rPop Bnd hlen (by omega) (by simp [rC, rB, hlp, hlen]) hclr0
        (fun i hi => by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hothP i (Or.inl hi)])
        (by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), h6P])
        (getReg_setReg_self (by simp [rB, hlp, hlen]; omega) _)
        hpop (by
      simpa [seqList] using EvalSProg.ifEmpty_nil_cont h8P (EvalSProg.ifEmpty_nil_cont h9P (hB.seq_cont hC)))
        (by dsimp [Bnd, F] at *; omega)
        (by dsimp [Bnd, F] at *; repeat (first | apply max_le | omega))
        (by dsimp [Bnd, F] at *; omega)
      have hspEnd : regsSpace (setReg (setReg regs 6 rest) 7 [savitchBaseBool M A S u v]) ≤ Bnd := by
        have ha : regsSpace (setReg regs 6 rest) ≤ regsSpace (setReg regs 6 []) + rest.length := by
          simpa [setReg_setReg_self] using regsSpace_setReg_le (setReg regs 6 []) 6 rest
        have hb : regsSpace (setReg (setReg regs 6 rest) 7 [savitchBaseBool M A S u v]) ≤
            regsSpace (setReg regs 6 rest) + 1 := le_trans (regsSpace_setReg_le _ 7 _) (by simp)
        dsimp [Bnd, F]; omega
      refine ⟨1, _, _, _, ?_, EvalWhileN.step (by rw [h6]; simp [pairWord, unary]) hevAll (EvalWhileN.zero _)⟩
      dsimp [Bnd, F] at *; repeat (first | apply max_le | omega)
  | succ d ih =>
      intro hd u v rest regs hu hv hlen hS hW h6 hclr0
      set dW := List.replicate (d + 1) true; set d' := List.replicate d true; set B0 := regsSpace (setReg regs 6 [])
      set Bnd := 600000 * (B0 + rest.length + (d + 2) * (2 * F + 2) + W + 30)
      have hmul2 : 2 * (2 * F + 2) ≤ (d + 2) * (2 * F + 2) := Nat.mul_le_mul_right _ (by omega)
      have hmulStep : (d + 1) * (2 * F + 2) + (2 * F + 2) = (d + 2) * (2 * F + 2) :=
        (Nat.succ_mul (d + 1) (2 * F + 2)).symm
      have hspEndBool : ∀ b : Bool, regsSpace (setReg (setReg regs 6 rest) 7 [b]) ≤ Bnd := fun b => by
        have ha : regsSpace (setReg regs 6 rest) ≤ B0 + rest.length := by
          simpa [setReg_setReg_self] using regsSpace_setReg_le (setReg regs 6 []) 6 rest
        have hb : regsSpace (setReg (setReg regs 6 rest) 7 [b]) ≤
            regsSpace (setReg regs 6 rest) + 1 := le_trans (regsSpace_setReg_le _ 7 _) (by simp)
        dsimp [Bnd, F]; omega
      have hMidLoop : ∀ (rem k : Nat) (rk : List Word), k + rem = 2 ^ (W + 1) → 1 ≤ rem → rk.length = 22 + M.numRegs →
          (∀ i < 6, getReg rk i = getReg regs i) →
          getReg rk 6 = pairWord (savFrame [] d' u (natToBits (W + 1) k) [])
            (pairWord (savFrame [false] dW u v (natToBits (W + 1) k)) rest) →
          regsSpace (setReg rk 6 []) ≤ B0 + 1 → (∀ r, 8 ≤ r → getReg rk r = []) →
          ∃ steps t s tr, s ≤ Bnd ∧ EvalWhileN A 6 (savitchBodyProg M) steps rk
            (setReg (setReg regs 6 rest) 7 [(List.range rem).any fun j => let m := natToBits (W + 1) (k + j)
              savitchReachBool M A S d u m && savitchReachBool M A S d m v]) t s tr := by
        intro rem
        induction rem with
        | zero => intro _ _ _ h1; omega
        | succ rem' ihR =>
            intro k rk hkrem _ hlrk hlt_rk h6_rk hB0_rk hclr_rk
            set m := natToBits (W + 1) k; have hm_len : m.length = W + 1 := natToBits_length (W + 1) k
            set fParF := savFrame [false] dW u v m; set fParT := savFrame [true] dW u v m
            have hfParF : fParF.length ≤ F := by simp [fParF, dW, savFrame_length, hm_len, F]; omega
            have hfParT : fParT.length ≤ F := by simp [fParT, dW, savFrame_length, hm_len, F]; omega
            have hAdvFrom : ∀ (phB : Bool) (rA : List Word), rA.length = 22 + M.numRegs →
                (∀ i < 6, getReg rA i = getReg regs i) →
                getReg rA 6 = pairWord (savFrame [phB] dW u v m) rest →
                getReg rA 7 = [false] → (∀ r, 8 ≤ r → getReg rA r = []) →
                ∃ steps t s tr, s ≤ Bnd ∧ EvalWhileN A 6 (savitchBodyProg M) steps rA
                  (setReg (setReg regs 6 rest) 7 [(List.range rem').any fun j =>
                    let m' := natToBits (W + 1) (k + 1 + j)
                    savitchReachBool M A S d u m' && savitchReachBool M A S d m' v]) t s tr := by
              intro phB rA hlrA hltA h6A h7A hclrA
              have hB0A : regsSpace (setReg rA 6 []) ≤ B0 + 1 :=
                savitch_space_base_le (by omega) (by omega) (by rw [h7A]; simp) hltA hclrA
              have hspA : regsSpace rA ≤ Bnd := by
                have h := savitch_sp_split (by omega) h6A
                have hp : (pairWord (savFrame [phB] dW u v m) rest).length =
                    2 * (savFrame [phB] dW u v m).length + rest.length + 1 := pairWord_length _ _
                have hf : (savFrame [phB] dW u v m).length ≤ F := by simp [dW, savFrame_length, hm_len, F]; omega
                dsimp [Bnd, F] at *; omega
              cases rem' with
              | zero =>
                  have hkmax : k = 2 ^ (W + 1) - 1 := by omega
                  obtain ⟨_, _, hsB, hbody⟩ := savitch_step_advZero M A S d phB u v rest rA B0 hd hu hv hlrA hB0A
                    (by simpa [m, hkmax] using h6A) h7A hclrA
                  rw [savitch_regs_ext_67 (by omega) (by omega) hltA
                    (fun i hi => by rw [hclrA i hi, hclr0 i hi])] at hbody
                  refine ⟨1, _, _, _, ?_,
                    EvalWhileN.step (by rw [h6A]; simp [pairWord, unary]) hbody (EvalWhileN.zero _)⟩
                  have := hspEndBool false; repeat (first | apply max_le | omega)
              | succ rem'' =>
                  have hklt : k + 1 < 2 ^ (W + 1) := by omega
                  obtain ⟨_, _, hsB, hbody⟩ := savitch_step_advSucc M A S d k phB u v rest rA B0 hd hklt hu hv hlrA hB0A
                    h6A h7A hclrA
                  let m' := natToBits (W + 1) (k + 1)
                  let rNext := setReg (setReg rA 6
                    (pairWord (savFrame [] d' u m' []) (pairWord (savFrame [false] dW u v m') rest))) 7 [false]
                  have hB0N : regsSpace (setReg rNext 6 []) ≤ B0 + 1 :=
                    savitch_space_base_le (by simp [rNext, hlrA, hlen]) (by simp [rNext, hlrA]; omega)
                      (by rw [getReg_setReg_self (by simp [hlrA]; omega)]; simp)
                      (fun i hi => by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hltA i hi])
                      (fun i hi => by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hclrA i hi])
                  have hspN : regsSpace rNext ≤ Bnd := by
                    have h6N : getReg rNext 6 = pairWord (savFrame [] d' u m' [])
                        (pairWord (savFrame [false] dW u v m') rest) := by
                      rw [getReg_setReg_ne (by omega), getReg_setReg_self (by omega)]
                    have h := savitch_sp_split (by simp [rNext, hlrA]; omega) h6N
                    have hf1 : (savFrame [] d' u m' []).length ≤ F := by
                      simp [d', savFrame_length, m', natToBits_length, F]; omega
                    have hf2 : (savFrame [false] dW u v m').length ≤ F := by
                      simp [dW, savFrame_length, m', natToBits_length, F]; omega
                    simp only [pairWord_length] at h; dsimp [Bnd, F] at *; omega
                  obtain ⟨stR, _, _, _, hsR, hrec⟩ := ihR (k + 1) rNext (by omega) (by omega) (by simp [rNext, hlrA])
                    (fun i hi => by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hltA i hi])
                    (by rw [getReg_setReg_ne (by omega), getReg_setReg_self (by omega)]) hB0N
                    (fun r hr => by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hclrA r hr])
                  refine ⟨stR + 1, _, _, _, ?_, EvalWhileN.step (by rw [h6A]; simp [pairWord, unary]) hbody hrec⟩
                  repeat (first | apply max_le | omega)
            obtain ⟨st1, _, s1, _, hs1, hev1⟩ := ih (by omega) u m (pairWord fParF rest) rk hu (by omega) hlrk
              ((hlt_rk 1 (by omega)).trans hS) ((hlt_rk 2 (by omega)).trans hW) h6_rk hclr_rk
            have hs1B : s1 ≤ Bnd := by
              have hp : (pairWord fParF rest).length = 2 * fParF.length + rest.length + 1 := pairWord_length _ _
              dsimp [Bnd] at *; omega
            let rk1 := setReg (setReg rk 6 (pairWord fParF rest)) 7 [savitchReachBool M A S d u m]
            have hlrk1 : rk1.length = 22 + M.numRegs := by simp [rk1, hlrk]
            have hclr1 : ∀ r, 8 ≤ r → getReg rk1 r = [] := fun r hr => by
              rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hclr_rk r hr]
            have hlt1 : ∀ i < 6, getReg rk1 i = getReg regs i := fun i hi => by
              rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hlt_rk i hi]
            have h6_1 : getReg rk1 6 = pairWord fParF rest := by
              rw [getReg_setReg_ne (by omega), getReg_setReg_self (by omega)]
            have h7_1 : getReg rk1 7 = [savitchReachBool M A S d u m] := getReg_setReg_self (by simp [hlrk]; omega) _
            cases hL : savitchReachBool M A S d u m with
            | false =>
                rw [hL] at h7_1; obtain ⟨_, _, _, _, hs2, hev2⟩ := hAdvFrom false rk1 hlrk1 hlt1 h6_1 h7_1 hclr1
                obtain ⟨_, _, _, hsT, hevT⟩ := hev1.trans hev2
                have hreq : ((List.range (rem' + 1)).any fun j => let m_1 := natToBits (W + 1) (k + j)
                    savitchReachBool M A S d u m_1 && savitchReachBool M A S d m_1 v) =
                    ((List.range rem').any fun j => let m' := natToBits (W + 1) (k + 1 + j)
                      savitchReachBool M A S d u m' && savitchReachBool M A S d m' v) := by
                  rw [List.range_succ_eq_map, List.any_cons, List.any_map]
                  simp only [Nat.add_zero, show natToBits (W + 1) k = m from rfl, hL, Bool.false_and, Bool.false_or]
                  congr 1; funext j; dsimp [Function.comp_apply]; rw [show k + (j + 1) = k + 1 + j by omega]
                rw [hreq]; exact ⟨_, _, _, _, le_trans hsT (max_le hs1B hs2), hevT⟩
            | true =>
                rw [hL] at h7_1
                have hB0_1 : regsSpace (setReg rk1 6 []) ≤ B0 + 1 :=
                  savitch_space_base_le (by omega) (by omega) (by rw [h7_1]; simp) hlt1 hclr1
                obtain ⟨_, sM, hsM, hbodyM⟩ :=
                  savitch_step_rightPush M A S d u v m rest rk1 B0 hd hu hv hm_len hlrk1 hB0_1 h6_1 h7_1 hclr1
                let rk2 := setReg (setReg rk1 6 (pairWord (savFrame [] d' m v []) (pairWord fParT rest))) 7 [true]
                have hlrk2 : rk2.length = 22 + M.numRegs := by simp [rk2, hlrk1]
                have h6_2 : getReg rk2 6 = pairWord (savFrame [] d' m v []) (pairWord fParT rest) := by
                  rw [getReg_setReg_ne (by omega), getReg_setReg_self (by omega)]
                have hclr2 : ∀ r, 8 ≤ r → getReg rk2 r = [] := fun r hr => by
                  rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hclr1 r hr]
                have hlt2 : ∀ i < 6, getReg rk2 i = getReg regs i := fun i hi => by
                  rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hlt1 i hi]
                have hB0_2 : regsSpace (setReg rk2 6 []) ≤ B0 + 1 := savitch_space_base_le (by omega) (by omega)
                    (by rw [getReg_setReg_self (by simp [hlrk1]; omega)]; simp) hlt2 hclr2
                obtain ⟨st2, _, s2, _, hs2, hev2⟩ := ih (by omega) m v (pairWord fParT rest) rk2 (by omega) hv hlrk2
                  ((hlt2 1 (by omega)).trans hS) ((hlt2 2 (by omega)).trans hW) h6_2 hclr2
                have hs2B : s2 ≤ Bnd := by
                  have hp : (pairWord fParT rest).length = 2 * fParT.length + rest.length + 1 := pairWord_length _ _
                  dsimp [Bnd] at *; omega
                have hsp1 : regsSpace rk1 ≤ Bnd := by
                  have h := savitch_sp_split (by omega) h6_1
                  have hp : (pairWord fParF rest).length = 2 * fParF.length + rest.length + 1 := pairWord_length _ _
                  dsimp [Bnd, F] at *; omega
                have hsp2 : regsSpace rk2 ≤ Bnd := by
                  have h := savitch_sp_split (by omega) h6_2
                  have hfc : (savFrame [] d' m v []).length ≤ F := by simp [d', savFrame_length, hm_len, F]; omega
                  simp only [pairWord_length] at h; dsimp [Bnd, F] at *; omega
                let rk3 := setReg (setReg rk2 6 (pairWord fParT rest)) 7 [savitchReachBool M A S d m v]
                have hlrk3 : rk3.length = 22 + M.numRegs := by simp [rk3, hlrk2]
                have h6_3 : getReg rk3 6 = pairWord fParT rest := by
                  rw [getReg_setReg_ne (by omega), getReg_setReg_self (by omega)]
                have h7_3 : getReg rk3 7 = [savitchReachBool M A S d m v] :=
                  getReg_setReg_self (by simp [hlrk2]; omega) _
                have hclr3 : ∀ r, 8 ≤ r → getReg rk3 r = [] := fun r hr => by
                  rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hclr2 r hr]
                have hlt3 : ∀ i < 6, getReg rk3 i = getReg regs i := fun i hi => by
                  rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hlt2 i hi]
                have hstepM : EvalWhileN A 6 (savitchBodyProg M) (st2 + 1) rk1 rk3 _ _ _ :=
                  EvalWhileN.step (by rw [h6_1]; simp [pairWord, unary]) hbodyM hev2
                cases hR : savitchReachBool M A S d m v with
                | true =>
                    rw [hR] at h7_3
                    have hB0_3 : regsSpace (setReg rk3 6 []) ≤ B0 + 1 :=
                      savitch_space_base_le (by omega) (by omega) (by rw [h7_3]; simp) hlt3 hclr3
                    have hsp3 : regsSpace rk3 ≤ Bnd := by
                      have h := savitch_sp_split (by omega) h6_3
                      have hp : (pairWord fParT rest).length = 2 * fParT.length + rest.length + 1 := pairWord_length _ _
                      dsimp [Bnd, F] at *; omega
                    obtain ⟨_, _, hsE, hbodyE⟩ :=
                      savitch_step_rightAccept M A S d u v m rest rk3 B0 hd hu hv hm_len hlrk3 hB0_3 h6_3 h7_3 hclr3
                    rw [savitch_regs_ext_67 (by omega) (by omega) hlt3
                      (fun i hi => by rw [hclr3 i hi, hclr0 i hi])] at hbodyE
                    have hfin := EvalWhileN.step (by rw [h6_3]; simp [pairWord, unary]) hbodyE (EvalWhileN.zero _)
                    obtain ⟨_, _, _, hsA, hevA⟩ := hev1.trans hstepM
                    obtain ⟨_, _, _, hsB, hevB⟩ := hevA.trans hfin
                    have hrt : ((List.range (rem' + 1)).any fun j => let m_1 := natToBits (W + 1) (k + j)
                        savitchReachBool M A S d u m_1 && savitchReachBool M A S d m_1 v) = true := by
                      rw [List.range_succ_eq_map, List.any_cons]; simp [show natToBits (W + 1) k = m from rfl, hL, hR]
                    rw [hrt]; have := hspEndBool true
                    refine ⟨_, _, _, _, le_trans hsB (max_le (le_trans hsA (max_le hs1B ?_)) ?_), hevB⟩
                    · repeat (first | apply max_le | omega)
                    · repeat (first | apply max_le | omega)
                | false =>
                    rw [hR] at h7_3; obtain ⟨_, _, _, _, hs3, hev3⟩ := hAdvFrom true rk3 hlrk3 hlt3 h6_3 h7_3 hclr3
                    obtain ⟨_, _, _, hsA, hevA⟩ := hev1.trans hstepM; obtain ⟨_, _, _, hsB, hevB⟩ := hevA.trans hev3
                    have hrf : ((List.range (rem' + 1)).any fun j => let m_1 := natToBits (W + 1) (k + j)
                        savitchReachBool M A S d u m_1 && savitchReachBool M A S d m_1 v) =
                        ((List.range rem').any fun j => let m' := natToBits (W + 1) (k + 1 + j)
                          savitchReachBool M A S d u m' && savitchReachBool M A S d m' v) := by
                      rw [List.range_succ_eq_map, List.any_cons, List.any_map]
                      simp only [Nat.add_zero, show natToBits (W + 1) k = m from rfl,
                        hL, hR, Bool.and_false, Bool.false_or]
                      congr 1; funext j; dsimp [Function.comp_apply]; rw [show k + (j + 1) = k + 1 + j by omega]
                    rw [hrf]; refine ⟨_, _, _, _, le_trans hsB (max_le (le_trans hsA (max_le hs1B ?_)) hs3), hevB⟩
                    repeat (first | apply max_le | omega)
      obtain ⟨_, sI, hsI, hbodyI⟩ := savitch_step_init M A S d u v rest regs hd hu hv hlen hW h6 hclr0
      let rI := setReg (setReg regs 6 (pairWord (savFrame [] d' u (natToBits (W + 1) 0) [])
          (pairWord (savFrame [false] dW u v (natToBits (W + 1) 0)) rest))) 7 (getReg regs 7)
      have hB0_rI : regsSpace (setReg rI 6 []) ≤ B0 + 1 := by
        have hEq : setReg rI 6 [] = setReg regs 6 [] := by
          apply List.ext_getElem (by simp [rI]); intro i hi1 hi2
          have hget : ∀ (l : List Word) (j : Nat) (hj : j < l.length), l[j] = getReg l j :=
            fun l j hj => by simp [getReg, List.getD_eq_getElem?_getD, hj]
          rw [hget _ i hi1, hget _ i hi2]
          by_cases h6i : i = 6
          · subst h6i; rw [getReg_setReg_self (by simp [rI]; omega), getReg_setReg_self (by omega)]
          · rw [getReg_setReg_ne (Ne.symm h6i), getReg_setReg_ne (Ne.symm h6i)]
            by_cases h7i : i = 7
            · subst h7i; exact getReg_setReg_self (by simp [hlen]; omega) _
            · rw [getReg_setReg_ne (Ne.symm h7i), getReg_setReg_ne (Ne.symm h6i)]
        rw [hEq]; omega
      obtain ⟨stM, _, sM, _, hsM, hevM⟩ := hMidLoop (2 ^ (W + 1)) 0 rI (Nat.zero_add _) Nat.one_le_two_pow
        (by simp [rI, hlen]) (fun i hi => by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega)])
        (by rw [getReg_setReg_ne (by omega), getReg_setReg_self (by omega)]) hB0_rI
        (fun r hr => by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hclr0 r hr])
      have hsp0 : regsSpace regs ≤ Bnd := by
        have hfr0 : (savFrame [] dW u v []).length ≤ F := by simp [dW, savFrame_length, F]; omega
        have hs0 := savitch_sp_split (by omega) h6
        have hp0 : (pairWord (savFrame [] dW u v []) rest).length =
            2 * (savFrame [] dW u v []).length + rest.length + 1 := pairWord_length _ _
        dsimp [Bnd, F] at *; omega
      have hspI : regsSpace rI ≤ Bnd := by
        have h6I : getReg rI 6 = pairWord (savFrame [] d' u (natToBits (W + 1) 0) [])
            (pairWord (savFrame [false] dW u v (natToBits (W + 1) 0)) rest) := by
          rw [getReg_setReg_ne (by omega), getReg_setReg_self (by omega)]
        have hsI' := savitch_sp_split (by simp [rI, hlen]; omega) h6I
        have hf1 : (savFrame [] d' u (natToBits (W + 1) 0) []).length ≤ F := by
          simp [d', savFrame_length, natToBits_length, F]; omega
        have hf2 : (savFrame [false] dW u v (natToBits (W + 1) 0)).length ≤ F := by
          simp [dW, savFrame_length, natToBits_length, F]; omega
        simp only [pairWord_length] at hsI'; dsimp [Bnd, F] at *; omega
      have hReachEq : ((List.range (2 ^ (W + 1))).any fun j => let m := natToBits (W + 1) (0 + j)
          savitchReachBool M A S d u m && savitchReachBool M A S d m v) = savitchReachBool M A S (d + 1) u v := by
        simp [savitchReachBool, W]
      rw [hReachEq] at hevM
      refine ⟨stM + 1, _, _, _, ?_, EvalWhileN.step (by rw [h6]; simp [pairWord, unary]) hbodyI hevM⟩
      repeat (first | apply max_le | omega)

/-- Setup prefix of `savitchProg`: computes `W + 1`, encodes `true :: encodeCfg (M.initCfg x)`
into register 3, clears scratch, initializes counter register 4 to `0^{W+1}`, and sets guard 5. -/
def savitchSetupProg (M : BQMachine) : SProg :=
  seqList [ constUnaryProg (2 * M.code.length + M.numRegs + 2) 2,
    .instr (.copy 1 16), addLenLoopProg 16 2, .instr (.copy 1 16), addLenLoopProg 16 2,
    if 0 < M.numRegs then .instr (.copy 0 22) else .skip,
    packRegsLoop 22 M.numRegs 15, .instr (.clear 16), .instr (.pair 16 15 15),
    .instr (.push 15 true), .instr (.copy 15 3),
    clearFromProg 8 (14 + M.numRegs), makeZeroWordProg 2 4 16, .instr (.clear 16),
    .instr (.push 5 true)]

/-- Concrete deterministic Savitch `SProg` deciding `NondetAcceptsSpace M A x (cS * (|x| + 1)^kS)`
in quadratic polynomial space `O(S(|x|)^2)`. -/
def savitchProg (M : BQMachine) (cS kS : Nat) : SProg :=
  seqList [ polyUnaryProg cS kS 0 1 16 17 18 19,
    .instr (.copy 0 16), .instr (.copy 1 17), .instr (.push 14 true), subLenLoopProg 16 17 14,
    .instr (.clear 17),
    .ifHead 14 (seqList [ savitchSetupProg M, .whileNonEmpty 5 (seqList [ isAcceptingProg M, .ifHead 14 (seqList [
          .instr (.clear 8), .instr (.copy 2 9), .instr (.copy 3 10), .instr (.copy 4 11),
          .instr (.clear 12), pushFrameProg, clearFromProg 8 (14 + M.numRegs),
          .whileNonEmpty 6 (savitchBodyProg M), .ifHead 7 (.instr (.clear 5)) .skip]) .skip,
        .ifEmpty 5 .skip (seqList [ clearFromProg 8 (14 + M.numRegs), .instr (.incFixed 4 14),
          .ifHead 14 (seqList [.instr (.clear 5), .instr (.clear 7)]) (.instr (.clear 14))])]),
      .ifHead 7 (.instr (.halt true)) (.instr (.halt false))]) (.instr (.halt false))]

/-- Compiled deterministic Savitch oracle machine for `M` with polynomial space bound `cS, kS`. -/
def savitchMachine (M : BQMachine) (cS kS : Nat) : BQMachine :=
  compileMachine (22 + M.numRegs) (savitchProg M cS kS)

/-- `savitchProg` is deterministic and well-scoped over `22 + M.numRegs` registers. -/
theorem validDet_savitchProg {M : BQMachine} (hwf : M.WellFormed) (cS kS : Nat) :
    ValidDet (22 + M.numRegs) (savitchProg M cS kS) := by
  have hclr : ∀ r < 22, ValidDet (22 + M.numRegs) (.instr (.clear r)) := fun r hr =>
    ⟨by dsimp [Instr.regsBelow]; omega, Or.inl rfl⟩
  have hpush1 : ∀ r < 22, ValidDet (22 + M.numRegs) (.instr (.push r true)) := fun r hr =>
    ⟨by dsimp [Instr.regsBelow]; omega, Or.inl rfl⟩
  have hcpy : ∀ a b, a < 22 + M.numRegs → b < 22 + M.numRegs → ValidDet (22 + M.numRegs) (.instr (.copy a b)) :=
    fun a b ha hb => ⟨⟨ha, hb⟩, Or.inl rfl⟩
  have hadd : ValidDet (22 + M.numRegs) (addLenLoopProg 16 2) :=
    ⟨by omega, ⟨by dsimp [Instr.regsBelow]; omega, Or.inl rfl⟩, ⟨by dsimp [Instr.regsBelow]; omega, Or.inl rfl⟩⟩
  have hpushF : ValidDet (22 + M.numRegs) pushFrameProg :=
    ⟨⟨⟨by omega, by omega, by omega⟩, Or.inl rfl⟩, ⟨⟨by omega, by omega, by omega⟩, Or.inl rfl⟩,
      ⟨⟨by omega, by omega, by omega⟩, Or.inl rfl⟩, ⟨⟨by omega, by omega, by omega⟩, Or.inl rfl⟩,
      ⟨⟨by omega, by omega, by omega⟩, Or.inl rfl⟩⟩
  refine ⟨validDet_polyUnaryProg (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    hcpy 0 16 (by omega) (by omega), hcpy 1 17 (by omega) (by omega), hpush1 14 (by omega),
    validDet_subLenLoopProg (by omega) (by omega) (by omega), hclr 17 (by omega),
    ⟨by omega, ?_, ⟨trivial, Or.inr ⟨false, rfl⟩⟩⟩⟩
  refine ⟨?_, ?_, ⟨by omega, ⟨trivial, Or.inr ⟨true, rfl⟩⟩, ⟨trivial, Or.inr ⟨false, rfl⟩⟩⟩⟩
  · refine ⟨validDet_constUnaryProg (by omega), hcpy 1 16 (by omega) (by omega), hadd,
      hcpy 1 16 (by omega) (by omega), hadd, ?_, validDet_packRegsLoop (by omega) (by omega),
      hclr 16 (by omega), ⟨⟨by omega, by omega, by omega⟩, Or.inl rfl⟩, hpush1 15 (by omega),
      hcpy 15 3 (by omega) (by omega), validDet_clearFromProg (by omega),
      validDet_makeZeroWordProg (by omega) (by omega) (by omega), hclr 16 (by omega), hpush1 5 (by omega)⟩
    split; · exact hcpy 0 22 (by omega) (by omega)
    · exact trivial
  · refine ⟨by omega, validDet_isAcceptingProg M, ?_, ?_⟩
    · exact ⟨by omega, ⟨hclr 8 (by omega), hcpy 2 9 (by omega) (by omega), hcpy 3 10 (by omega) (by omega),
        hcpy 4 11 (by omega) (by omega), hclr 12 (by omega), hpushF, validDet_clearFromProg (by omega),
        ⟨by omega, validDet_savitchBodyProg hwf⟩, ⟨by omega, hclr 5 (by omega), trivial⟩⟩, trivial⟩
    · exact ⟨by omega, trivial, validDet_clearFromProg (by omega), ⟨⟨by omega, by omega⟩, Or.inl rfl⟩,
        ⟨by omega, ⟨hclr 5 (by omega), hclr 7 (by omega)⟩, hclr 14 (by omega)⟩⟩

private theorem evalSProg_savitch_outerLoop {M : BQMachine} (hwf : M.WellFormed) (A : Oracle) (S : Nat)
    (u : Word) (hu : u.length ≤ cfgWidth M S + 1) (B0 : Nat) :
    let W := cfgWidth M S; let F := 10 * W + 20; let Bnd := 600000 * (B0 + 0 + (W + 2) * (2 * F + 2) + W + 30)
    ∀ (rem k : Nat) (rk : List Word),
      k + rem = 2 ^ (W + 1) → 1 ≤ rem → rk.length = 22 + M.numRegs →
      (getReg rk 0).length + S + 3 * (W + 1) + 4 ≤ B0 →
      getReg rk 1 = List.replicate S true → getReg rk 2 = List.replicate (W + 1) true →
      getReg rk 3 = u → getReg rk 4 = natToBits (W + 1) k → getReg rk 5 = [true] →
      getReg rk 6 = [] → (getReg rk 7).length ≤ 1 → (∀ r, 8 ≤ r → getReg rk r = []) →
      ∃ rEnd t s tr, rEnd.length = 22 + M.numRegs ∧ getReg rEnd 5 = [] ∧
        ((∃ rest, getReg rEnd 7 = true :: rest) ↔ ((List.range rem).any fun j => let v := natToBits (W + 1) (k + j)
            isAcceptingPadded M S v && savitchReachBool M A S (W + 1) u v) = true) ∧
        regsSpace rEnd ≤ B0 + 4 ∧ s ≤ Bnd ∧
        EvalSProg A (.whileNonEmpty 5 (seqList [ isAcceptingProg M, .ifHead 14 (seqList [
            .instr (.clear 8), .instr (.copy 2 9), .instr (.copy 3 10), .instr (.copy 4 11),
            .instr (.clear 12), pushFrameProg, clearFromProg 8 (14 + M.numRegs),
            .whileNonEmpty 6 (savitchBodyProg M), .ifHead 7 (.instr (.clear 5)) .skip]) .skip,
          .ifEmpty 5 .skip (seqList [ clearFromProg 8 (14 + M.numRegs), .instr (.incFixed 4 14),
            .ifHead 14 (seqList [.instr (.clear 5), .instr (.clear 7)]) (.instr (.clear 14))])]))
          rk (.cont rEnd t s tr) := by
  intro W F Bnd rem
  have hS_le_W : S ≤ W := by dsimp [W, cfgWidth]; omega
  induction rem with
  | zero => intro _ _ _ h1; omega
  | succ rem' ih =>
      intro k rk hkrem _ hlrk hB0len h1 h2 h3 h4 h5 h6 h7 hclr; set v := natToBits (W + 1) k
      have hv_len : v.length = W + 1 := natToBits_length _ _
      have hB0 : regsSpace (setReg rk 6 []) ≤ B0 := by
        have hsp_all : regsSpace rk ≤ (getReg rk 0).length + S + 3 * (W + 1) + 4 := by
          rw [regsSpace_eq_foldl rk, hlrk]
          have h8 : ∀ m, (List.range (8 + m)).foldl (fun acc i => acc + (getReg rk i).length) 0 =
              (List.range 8).foldl (fun acc i => acc + (getReg rk i).length) 0 := by
            intro m; induction m with
            | zero => rfl
            | succ m ihM =>
                rw [show 8 + (m + 1) = (8 + m) + 1 by omega, List.range_succ, List.foldl_append]
                simp [ihM, hclr (8 + m) (by omega)]
          rw [show 22 + M.numRegs = 8 + (14 + M.numRegs) by omega, h8]
          simp [List.range_succ, h1, h2, h3, h4, h5, h6, hv_len]; omega
        have := regsSpace_setReg_le_of_le rk 6 [] (by simp); omega
      have hsp_rk : regsSpace rk = regsSpace (setReg rk 6 []) := by
        have := savitch_sp_split (by omega) h6; simp at this; exact this
      -- Step 1: isAcceptingProg M
      obtain ⟨tAcc, sAcc, hsAcc, hAcc⟩ := evalSProg_isAcceptingProg M A S rk hlrk h1
        (fun r hr => hclr r (by omega))
      rw [h4] at hAcc hsAcc; let r1 := setReg rk 14 [isAcceptingPadded M S v]
      have hsp1 : regsSpace r1 ≤ B0 + 1 := by
        have h1' : regsSpace r1 ≤ regsSpace rk + 1 :=
          le_trans (regsSpace_setReg_le rk 14 [isAcceptingPadded M S v]) (by simp)
        omega
      -- Step 2: branch on isAcceptingPadded M S v
      have hStep2 : ∃ r2 t2 s2 tr2, r2.length = 22 + M.numRegs ∧
          (∀ i, i < 5 → getReg r2 i = getReg rk i) ∧
          getReg r2 5 = (if isAcceptingPadded M S v && savitchReachBool M A S (W + 1) u v then [] else [true]) ∧
          getReg r2 6 = [] ∧
          (isAcceptingPadded M S v && savitchReachBool M A S (W + 1) u v = true → getReg r2 7 = [true]) ∧
          (getReg r2 7).length ≤ 1 ∧ regsSpace r2 ≤ B0 + 3 ∧ s2 ≤ Bnd ∧
          EvalSProg A (.ifHead 14 (seqList [
            .instr (.clear 8), .instr (.copy 2 9), .instr (.copy 3 10), .instr (.copy 4 11),
            .instr (.clear 12), pushFrameProg, clearFromProg 8 (14 + M.numRegs),
            .whileNonEmpty 6 (savitchBodyProg M), .ifHead 7 (.instr (.clear 5)) .skip]) .skip)
            r1 (.cont r2 t2 s2 tr2) := by
        cases haccB : isAcceptingPadded M S v with
        | false =>
            have h14f : getReg r1 14 = [false] := by rw [getReg_setReg_self (by omega), haccB]
            refine ⟨r1, _, _, [], by simp [r1, hlrk], fun i hi => getReg_setReg_ne (by omega) _,
              by rw [getReg_setReg_ne (by omega), h5]; simp, by rw [getReg_setReg_ne (by omega), h6],
              (fun hc => by cases hc), (by rw [getReg_setReg_ne (by omega)]; exact h7), by omega,
              (by dsimp [Bnd, F]; omega),
              EvalSProg.ifHead_false_cont (fun _ h => by rw [h14f] at h; cases h) (EvalSProg.skip A r1)⟩
        | true =>
            have h14t : getReg r1 14 = [true] := by rw [getReg_setReg_self (by omega), haccB]
            let ra := setReg r1 8 []; let rb := setReg ra 9 (List.replicate (W + 1) true)
            let rc := setReg rb 10 u; let rd := setReg rc 11 v; let re := setReg rd 12 []
            have ha : EvalSProg A (.instr (.clear 8)) r1 (.cont ra 1 (max (regsSpace r1) (regsSpace ra)) []) := by
              simpa [execStraight, ra] using EvalSProg.straight (A := A) (i := .clear 8) rfl r1
            have hb : EvalSProg A (.instr (.copy 2 9)) ra
                (.cont rb (W + 2) (max (regsSpace ra) (regsSpace rb)) []) := by
              have hg : getReg ra 2 = List.replicate (W + 1) true := by
                rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), h2]
              simpa [execStraight, hg, rb] using EvalSProg.straight (A := A) (i := .copy 2 9) rfl ra
            have hc : EvalSProg A (.instr (.copy 3 10)) rb
                (.cont rc (u.length + 1) (max (regsSpace rb) (regsSpace rc)) []) := by
              have hg : getReg rb 3 = u := by
                rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), h3]
              simpa [execStraight, hg, rc] using EvalSProg.straight (A := A) (i := .copy 3 10) rfl rb
            have hd' : EvalSProg A (.instr (.copy 4 11)) rc
                (.cont rd (v.length + 1) (max (regsSpace rc) (regsSpace rd)) []) := by
              have hg : getReg rc 4 = v := by
                rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
                  getReg_setReg_ne (by omega), h4]
              simpa [execStraight, hg, rd] using EvalSProg.straight (A := A) (i := .copy 4 11) rfl rc
            have he : EvalSProg A (.instr (.clear 12)) rd (.cont re 1 (max (regsSpace rd) (regsSpace re)) []) := by
              simpa [execStraight, re] using EvalSProg.straight (A := A) (i := .clear 12) rfl rd
            obtain ⟨tP, sP, hsP, hP⟩ := evalSProg_pushFrameProg A re (by simp [re, rd, rc, rb, ra, r1, hlrk]; omega)
            have hfrE : savFrame (getReg re 8) (getReg re 9) (getReg re 10) (getReg re 11) (getReg re 12) =
                savFrame [] (List.replicate (W + 1) true) u v [] := by
              dsimp only [re, rd, rc, rb, ra]
              have g8 : getReg (setReg (setReg (setReg (setReg (setReg r1 8 []) 9 (List.replicate (W + 1) true))
                  10 u) 11 v) 12 []) 8 = [] := by
                rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
                  getReg_setReg_ne (by omega), getReg_setReg_self (by simp [r1, hlrk]; omega)]
              have g9 : getReg (setReg (setReg (setReg (setReg (setReg r1 8 []) 9 (List.replicate (W + 1) true))
                  10 u) 11 v) 12 []) 9 = List.replicate (W + 1) true := by
                rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
                  getReg_setReg_self (by simp [r1, hlrk]; omega)]
              have g10 : getReg (setReg (setReg (setReg (setReg (setReg r1 8 []) 9 (List.replicate (W + 1) true))
                  10 u) 11 v) 12 []) 10 = u := by
                rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
                  getReg_setReg_self (by simp [r1, hlrk]; omega)]
              have g11 : getReg (setReg (setReg (setReg (setReg (setReg r1 8 []) 9 (List.replicate (W + 1) true))
                  10 u) 11 v) 12 []) 11 = v := by
                rw [getReg_setReg_ne (by omega), getReg_setReg_self (by simp [r1, hlrk]; omega)]
              have g12 : getReg (setReg (setReg (setReg (setReg (setReg r1 8 []) 9 (List.replicate (W + 1) true))
                  10 u) 11 v) 12 []) 12 = [] := getReg_setReg_self (by simp [r1, hlrk]; omega) _
              rw [g8, g9, g10, g11, g12]
            have h6E : getReg re 6 = [] := by
              dsimp only [re, rd, rc, rb, ra, r1]
              rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
                getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), h6]
            rw [hfrE] at hsP hP; rw [h6E] at hP; set fr := savFrame [] (List.replicate (W + 1) true) u v []
            have hfr_le : fr.length ≤ F := by simp [fr, savFrame_length, F]; omega
            let rf := setReg (setReg re 13 fr) 6 (pairWord fr [])
            obtain ⟨rg, _, hlg, hclrg, hpresg, _, hspg, hcg⟩ :=
              evalSProg_clearFromProg A 8 (14 + M.numRegs) rf (by simp [rf, re, rd, rc, rb, ra, r1, hlrk]; omega)
            have hltg : ∀ i < 6, getReg rg i = getReg rk i := fun i hi => by
              rw [hpresg i (Or.inl (by omega))]; dsimp only [rf, re, rd, rc, rb, ra, r1]
              rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
                getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
                getReg_setReg_ne (by omega), getReg_setReg_ne (by omega)]
            have h6g : getReg rg 6 = pairWord fr [] := by
              rw [hpresg 6 (Or.inl (by omega)), getReg_setReg_self (by simp [re, rd, rc, rb, ra, r1, hlrk]; omega)]
            have h7g : getReg rg 7 = getReg rk 7 := by
              rw [hpresg 7 (Or.inl (by omega))]; dsimp only [rf, re, rd, rc, rb, ra, r1]
              rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
                getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
                getReg_setReg_ne (by omega), getReg_setReg_ne (by omega)]
            have hlrg : rg.length = 22 + M.numRegs := by simp [hlg, rf, re, rd, rc, rb, ra, r1, hlrk]
            have hB0g : regsSpace (setReg rg 6 []) ≤ B0 := by
              have hEq : setReg rg 6 [] = setReg rk 6 [] := by
                apply List.ext_getElem (by simp [hlrg, hlrk]); intro i hi1 hi2
                have hi2' : i < 22 + M.numRegs := by simpa [hlrk] using hi2
                have hget : ∀ (l : List Word) (j : Nat) (hj : j < l.length), l[j] = getReg l j :=
                  fun l j hj => by simp [getReg, List.getD_eq_getElem?_getD, hj]
                rw [hget _ i hi1, hget _ i hi2]
                by_cases h6i : i = 6
                · subst h6i; rw [getReg_setReg_self (by omega), getReg_setReg_self (by omega)]
                · rw [getReg_setReg_ne (Ne.symm h6i), getReg_setReg_ne (Ne.symm h6i)]
                  by_cases hlt6 : i < 6; · exact hltg i hlt6
                  · by_cases h7i : i = 7; · subst h7i; exact h7g
                    · rw [hclrg i (by omega) (by omega), hclr i (by omega)]
              rw [hEq]; exact hB0
            obtain ⟨_, _, sSav, trSav, hsSav, hevW⟩ := evalWhileN_savitchReach hwf A S (W + 1) le_rfl u v [] rg
              hu (by omega) hlrg ((hltg 1 (by omega)).trans h1) ((hltg 2 (by omega)).trans h2) h6g
              (fun r hr => by
                by_cases hlt : r < 22 + M.numRegs
                · exact hclrg r hr (by omega)
                · simp [getReg, List.getD_eq_getElem?_getD, hlrg, show ¬ r < 22 + M.numRegs from hlt])
            rw [show W + 1 + 1 = W + 2 from rfl] at hsSav; simp only [List.length_nil] at hsSav
            have hsSavB : sSav ≤ Bnd := by dsimp [Bnd, F, W] at *; omega
            obtain ⟨tSav', sSav', _, hsSav', hevSav⟩ := hevW.toEvalSProg
              (by rw [getReg_setReg_ne (by omega), getReg_setReg_self (by omega)])
            let rh := setReg (setReg rg 6 []) 7 [savitchReachBool M A S (W + 1) u v]
            have hsp_ra : regsSpace ra ≤ B0 + 1 := le_trans (regsSpace_setReg_le_of_le r1 8 [] (by simp)) hsp1
            have hsp_rb : regsSpace rb ≤ B0 + W + 2 := le_trans (regsSpace_setReg_le ra 9 _) (by simp; omega)
            have hsp_rc : regsSpace rc ≤ B0 + 2 * W + 3 := le_trans (regsSpace_setReg_le rb 10 _) (by omega)
            have hsp_rd : regsSpace rd ≤ B0 + 3 * W + 4 := le_trans (regsSpace_setReg_le rc 11 _) (by omega)
            have hsp_re : regsSpace re ≤ B0 + 3 * W + 4 :=
                le_trans (regsSpace_setReg_le_of_le rd 12 [] (by simp)) hsp_rd
            have hsp_rf : regsSpace rf ≤ B0 + 3 * W + 4 + 3 * fr.length + 1 := by
              have h1' := regsSpace_setReg_le re 13 fr
              have h2' := regsSpace_setReg_le (setReg re 13 fr) 6 (pairWord fr [])
              simp only [pairWord_length, List.length_nil] at h2'; dsimp [rf]; omega
            have hsph : regsSpace rh ≤ B0 + 1 := by
              have h1' : regsSpace rh ≤ regsSpace (setReg rg 6 []) + 1 :=
                le_trans (regsSpace_setReg_le (setReg rg 6 []) 7 [savitchReachBool M A S (W + 1) u v]) (by simp)
              omega
            have hmulW : 1 * (2 * F + 2) ≤ (W + 2) * (2 * F + 2) := Nat.mul_le_mul_right _ (by omega)
            cases hR : savitchReachBool M A S (W + 1) u v with
            | true =>
                let rfin := setReg rh 5 []
                have h7h : getReg rh 7 = [true] := by rw [getReg_setReg_self (by simp [hlrg]; omega), hR]
                have hclr5 : EvalSProg A (.instr (.clear 5)) rh
                    (.cont rfin 1 (max (regsSpace rh) (regsSpace rfin)) []) := by
                  simpa [execStraight, rfin] using EvalSProg.straight (A := A) (i := .clear 5) rfl rh
                have hspfin : regsSpace rfin ≤ B0 + 1 := le_trans (regsSpace_setReg_le_of_le rh 5 [] (by simp)) hsph
                have hbody := ha.seq_cont (hb.seq_cont (hc.seq_cont (hd'.seq_cont (he.seq_cont (hP.seq_cont
                  (hcg.seq_cont (hevSav.seq_cont (EvalSProg.ifHead_true_cont (pF := .skip) h7h hclr5))))))))
                refine ⟨rfin, _, _, trSav, by simp [rfin, rh, hlrg],
                  (fun i hi => by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
                    getReg_setReg_ne (by omega), hltg i (by omega)]),
                  (by dsimp only [rfin]; exact getReg_setReg_self (by simp [rh, hlrg]; omega) []),
                  (by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_self (by omega)]),
                  (fun _ => by rw [getReg_setReg_ne (by omega), h7h]),
                  (by rw [getReg_setReg_ne (by omega), h7h]; simp), by omega, ?_,
                  (by simpa [seqList] using EvalSProg.ifHead_true_cont (pF := .skip) h14t hbody)⟩
                have hsph' : regsSpace (setReg (setReg rg 6 []) 7 [savitchReachBool M A S (W + 1) u v]) ≤ B0 + 1 := hsph
                dsimp [fr, Bnd, F] at *; repeat (any_goals apply max_le)
                all_goals omega
            | false =>
                have h7h : getReg rh 7 = [false] := by rw [getReg_setReg_self (by simp [hlrg]; omega), hR]
                have hbody := ha.seq_cont (hb.seq_cont (hc.seq_cont (hd'.seq_cont (he.seq_cont (hP.seq_cont
                  (hcg.seq_cont (hevSav.seq_cont (EvalSProg.ifHead_false_cont (pT := .instr (.clear 5))
                    (fun _ h => by rw [h7h] at h; cases h) (EvalSProg.skip A rh)))))))))
                refine ⟨rh, _, _, trSav, by simp [rh, hlrg],
                  (fun i hi => by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hltg i (by omega)]),
                  (by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hltg 5 (by omega), h5]; simp),
                  (by rw [getReg_setReg_ne (by omega), getReg_setReg_self (by omega)]),
                  (fun hc => by cases hc), (by rw [h7h]; simp), by omega, ?_,
                  (by simpa [seqList] using EvalSProg.ifHead_true_cont (pF := .skip) h14t hbody)⟩
                have hsph' : regsSpace (setReg (setReg rg 6 []) 7 [savitchReachBool M A S (W + 1) u v]) ≤ B0 + 1 := hsph
                dsimp [fr, Bnd, F] at *; repeat (any_goals apply max_le)
                all_goals omega
      obtain ⟨r2, t2, s2, tr2, hlr2, hlt2, h5_2, h6_2, h7T2, h7le2, hsp2, hs2, hev2⟩ := hStep2
      have hmulW : 1 * (2 * F + 2) ≤ (W + 2) * (2 * F + 2) := Nat.mul_le_mul_right _ (by omega)
      cases hHit : isAcceptingPadded M S v && savitchReachBool M A S (W + 1) u v with
      | true =>
          rw [hHit] at h5_2
          have h5nil : getReg r2 5 = [] := by simpa using h5_2
          have hstep3 := EvalSProg.ifEmpty_nil_cont (pNE := seqList [clearFromProg 8 (14 + M.numRegs),
            .instr (.incFixed 4 14),
            .ifHead 14 (seqList [.instr (.clear 5), .instr (.clear 7)]) (.instr (.clear 14))])
              h5nil (EvalSProg.skip A r2)
          have hiter := hAcc.seq_cont (hev2.seq_cont hstep3)
          have hloop := EvalSProg.whileNonEmpty_step (by rw [h5]; simp) (by simpa [seqList] using hiter)
            (EvalSProg.whileNonEmpty_nil h5nil)
          have hany : ((List.range (rem' + 1)).any fun j => let v_1 := natToBits (W + 1) (k + j)
              isAcceptingPadded M S v_1 && savitchReachBool M A S (W + 1) u v_1) = true := by
            rw [List.range_succ_eq_map, List.any_cons]; simp [show natToBits (W + 1) k = v from rfl, hHit]
          refine ⟨r2, _, _, _, hlr2, h5nil, by rw [hany, h7T2 (by simpa using hHit)]; simp, by omega, ?_, hloop⟩
          dsimp [Bnd, F] at *; repeat (any_goals apply max_le)
          all_goals omega
      | false =>
          rw [hHit] at h5_2
          have h5t : getReg r2 5 = [true] := by simpa using h5_2
          obtain ⟨r3, _, hlr3, hclr3, hpres3, _, hsp3, hev3⟩ :=
            evalSProg_clearFromProg A 8 (14 + M.numRegs) r2 (by omega)
          have h4_3 : getReg r3 4 = v := (hpres3 4 (Or.inl (by omega))).trans ((hlt2 4 (by omega)).trans h4)
          cases rem' with
          | zero =>
              have hkmax : k = 2 ^ (W + 1) - 1 := by omega
              have hincEq : incFixedBits v = (List.replicate (W + 1) false, true) := by
                dsimp [v]; rw [hkmax]; exact incFixedBits_natToBits_max (W + 1)
              let r4 := setReg (setReg r3 4 (List.replicate (W + 1) false)) 14 [true]
              let r5 := setReg r4 5 []; let r6 := setReg r5 7 []
              have hinc : EvalSProg A (.instr (.incFixed 4 14)) r3
                  (.cont r4 (execStraight (.incFixed 4 14) r3).2 (max (regsSpace r3) (regsSpace r4)) []) := by
                simpa [execStraight, h4_3, hincEq, r4] using EvalSProg.straight (A := A) (i := .incFixed 4 14) rfl r3
              have hc5 : EvalSProg A (.instr (.clear 5)) r4 (.cont r5 1 (max (regsSpace r4) (regsSpace r5)) []) := by
                simpa [execStraight, r5] using EvalSProg.straight (A := A) (i := .clear 5) rfl r4
              have hc7 : EvalSProg A (.instr (.clear 7)) r5 (.cont r6 1 (max (regsSpace r5) (regsSpace r6)) []) := by
                simpa [execStraight, r6] using EvalSProg.straight (A := A) (i := .clear 7) rfl r5
              have hsp4 : regsSpace r4 ≤ regsSpace r3 + 1 := by
                have ha := regsSpace_setReg_le_of_le r3 4 (List.replicate (W + 1) false)
                    (by rw [h4_3, hv_len, List.length_replicate])
                have hb : regsSpace r4 ≤ regsSpace (setReg r3 4 (List.replicate (W + 1) false)) + 1 :=
                  le_trans (regsSpace_setReg_le _ 14 [true]) (by simp)
                omega
              have hsp5 : regsSpace r5 ≤ regsSpace r4 := regsSpace_setReg_le_of_le r4 5 [] (by simp)
              have hsp6 : regsSpace r6 ≤ regsSpace r5 := regsSpace_setReg_le_of_le r5 7 [] (by simp)
              have h14_4 : getReg r4 14 = [true] := getReg_setReg_self (by simp [hlr3, hlr2]; omega) _
              have hstep3 := EvalSProg.ifEmpty_cons_cont (pE := .skip) (by rw [h5t]; simp)
                (hev3.seq_cont (hinc.seq_cont
                  (EvalSProg.ifHead_true_cont (pF := .instr (.clear 14)) h14_4 (hc5.seq_cont hc7))))
              have h5_6 : getReg r6 5 = [] := by
                rw [getReg_setReg_ne (by omega), getReg_setReg_self (by simp [r4, hlr3, hlr2]; omega)]
              have h7_6 : getReg r6 7 = [] := getReg_setReg_self (by simp [r5, r4, hlr3, hlr2]; omega) _
              have hloop := EvalSProg.whileNonEmpty_step (by rw [h5]; simp)
                (by simpa [seqList] using hAcc.seq_cont (hev2.seq_cont hstep3))
                (EvalSProg.whileNonEmpty_nil h5_6)
              have hany : ((List.range 1).any fun j => let v_1 := natToBits (W + 1) (k + j)
                  isAcceptingPadded M S v_1 && savitchReachBool M A S (W + 1) u v_1) = false := by
                simp [show natToBits (W + 1) k = v from rfl, hHit]
              refine ⟨r6, _, _, _, by simp [r6, r5, r4, hlr3, hlr2], h5_6,
                by rw [hany, h7_6]; simp, by omega, ?_, hloop⟩
              dsimp [Bnd, F] at *; repeat (any_goals apply max_le)
              all_goals omega
          | succ rem'' =>
              have hklt : k + 1 < 2 ^ (W + 1) := by omega
              set v' := natToBits (W + 1) (k + 1); have hv'_len : v'.length = W + 1 := natToBits_length _ _
              have hincEq : incFixedBits v = (v', false) := incFixedBits_natToBits_lt (W + 1) k hklt
              let r4 := setReg (setReg r3 4 v') 14 [false]; let r5 := setReg r4 14 []
              have hinc : EvalSProg A (.instr (.incFixed 4 14)) r3
                  (.cont r4 (execStraight (.incFixed 4 14) r3).2 (max (regsSpace r3) (regsSpace r4)) []) := by
                simpa [execStraight, h4_3, hincEq, r4] using EvalSProg.straight (A := A) (i := .incFixed 4 14) rfl r3
              have hc14 : EvalSProg A (.instr (.clear 14)) r4 (.cont r5 1 (max (regsSpace r4) (regsSpace r5)) []) := by
                simpa [execStraight, r5] using EvalSProg.straight (A := A) (i := .clear 14) rfl r4
              have h14_4 : getReg r4 14 = [false] := getReg_setReg_self (by simp [hlr3, hlr2]; omega) _
              have hsp4 : regsSpace r4 ≤ regsSpace r3 + 1 := by
                have ha := regsSpace_setReg_le_of_le r3 4 v' (by rw [h4_3, hv_len, hv'_len])
                have hb : regsSpace r4 ≤ regsSpace (setReg r3 4 v') + 1 :=
                  le_trans (regsSpace_setReg_le _ 14 [false]) (by simp)
                omega
              have hsp5 : regsSpace r5 ≤ regsSpace r4 := regsSpace_setReg_le_of_le r4 14 [] (by simp)
              have hstep3 := EvalSProg.ifEmpty_cons_cont (pE := .skip) (by rw [h5t]; simp)
                (hev3.seq_cont (hinc.seq_cont (EvalSProg.ifHead_false_cont
                  (pT := seqList [.instr (.clear 5), .instr (.clear 7)])
                  (fun _ h => by rw [h14_4] at h; cases h) hc14)))
              have h0_5 : getReg r5 0 = getReg rk 0 := by
                rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
                  hpres3 0 (Or.inl (by omega)), hlt2 0 (by omega)]
              obtain ⟨rEnd, _, sRec, _, hlrE, h5E, h7E, hspE, hsRec, hevRec⟩ := ih (k + 1) r5 (by omega) (by omega)
                (by simp [r5, r4, hlr3, hlr2]) (by rw [h0_5]; exact hB0len)
                (by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
                  hpres3 1 (Or.inl (by omega)), hlt2 1 (by omega), h1])
                (by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
                  hpres3 2 (Or.inl (by omega)), hlt2 2 (by omega), h2])
                (by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
                  hpres3 3 (Or.inl (by omega)), hlt2 3 (by omega), h3])
                (by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
                  getReg_setReg_self (by simp [hlr3, hlr2]; omega)])
                (by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
                  hpres3 5 (Or.inl (by omega)), h5t])
                (by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
                  hpres3 6 (Or.inl (by omega)), h6_2])
                (by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
                  hpres3 7 (Or.inl (by omega))]; exact h7le2)
                (fun r hr => by
                  by_cases h14r : r = 14
                  · subst h14r; exact getReg_setReg_self (by simp [r4, hlr3, hlr2]; omega) []
                  · rw [getReg_setReg_ne (Ne.symm h14r), getReg_setReg_ne (Ne.symm h14r), getReg_setReg_ne (by omega)]
                    by_cases hlt : r < 22 + M.numRegs
                    · exact hclr3 r hr (by omega)
                    · simp [getReg, List.getD_eq_getElem?_getD, hlr3, hlr2, show ¬ r < 22 + M.numRegs from hlt])
              have hany : ((List.range (rem'' + 1 + 1)).any fun j => let v_1 := natToBits (W + 1) (k + j)
                  isAcceptingPadded M S v_1 && savitchReachBool M A S (W + 1) u v_1) =
                  ((List.range (rem'' + 1)).any fun j => let v_1 := natToBits (W + 1) (k + 1 + j)
                    isAcceptingPadded M S v_1 && savitchReachBool M A S (W + 1) u v_1) := by
                rw [List.range_succ_eq_map, List.any_cons, List.any_map]
                simp only [Nat.add_zero, show natToBits (W + 1) k = v from rfl, hHit, Bool.false_or]
                congr 1; funext j; dsimp [Function.comp_apply]; rw [show k + (j + 1) = k + 1 + j by omega]
              have hloop := EvalSProg.whileNonEmpty_step (by rw [h5]; simp)
                (by simpa [seqList] using hAcc.seq_cont (hev2.seq_cont hstep3)) hevRec
              refine ⟨rEnd, _, _, _, hlrE, h5E, by rw [hany]; exact h7E, hspE, ?_, hloop⟩
              dsimp [Bnd, F] at *; repeat (any_goals apply max_le)
              all_goals omega

private theorem evalSProg_savitch_setup {M : BQMachine} (A : Oracle) (cS kS : Nat) (x : Word)
    (hxle : x.length ≤ cS * (x.length + 1) ^ kS) :
    let S := cS * (x.length + 1) ^ kS; let W := cfgWidth M S
    ∃ rLoop t s, rLoop.length = 22 + M.numRegs ∧
      getReg rLoop 0 = x ∧ getReg rLoop 1 = List.replicate S true ∧
      getReg rLoop 2 = List.replicate (W + 1) true ∧
      getReg rLoop 3 = true :: encodeCfg (M.initCfg x) ∧
      getReg rLoop 4 = natToBits (W + 1) 0 ∧ getReg rLoop 5 = [true] ∧
      getReg rLoop 6 = [] ∧ getReg rLoop 7 = [] ∧ (∀ r, 8 ≤ r → getReg rLoop r = []) ∧
      regsSpace rLoop ≤ 200 * (x.length + 1 + S + W + 20) ∧
      s ≤ 200 * (x.length + 1 + S + W + 20) ∧
      EvalSProg A (savitchSetupProg M)
        (setReg (setReg (initRegs (22 + M.numRegs) x) 1 (List.replicate S true)) 14 [true])
        (.cont rLoop t s []) := by
  intro S W
  have hS_le_W : S ≤ W := by dsimp [W, cfgWidth]; omega
  let r0 := setReg (setReg (initRegs (22 + M.numRegs) x) 1 (List.replicate S true)) 14 [true]
  have hlr0 : r0.length = 22 + M.numRegs := by simp [r0]
  have hsp0 : regsSpace r0 ≤ x.length + S + 1 := by
    have h0 := regsSpace_initRegs_eq (by omega : 1 ≤ 22 + M.numRegs) x
    have h1 := regsSpace_setReg_le (initRegs (22 + M.numRegs) x) 1 (List.replicate S true)
    have h2 : regsSpace r0 ≤ regsSpace (setReg (initRegs (22 + M.numRegs) x) 1 (List.replicate S true)) + 1 :=
      le_trans (regsSpace_setReg_le _ 14 [true]) (by simp)
    simp at h1; omega
  have hget0 : ∀ i, i ≠ 0 → i ≠ 1 → i ≠ 14 → getReg r0 i = [] := fun i h0 h1 h14 => by
    cases i with
    | zero => exact absurd rfl h0
    | succ i' => dsimp only [r0]; rw [getReg_setReg_ne h14.symm, getReg_setReg_ne h1.symm, getReg_initRegs_succ]
  have h0_0 : getReg r0 0 = x := by
    dsimp only [r0]; rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_initRegs_zero (by omega)]
  have h1_0 : getReg r0 1 = List.replicate S true := by
    dsimp only [r0]; rw [getReg_setReg_ne (by omega), getReg_setReg_self (by simp; omega)]
  set c0 := 2 * M.code.length + M.numRegs + 2
  have hc0_W : c0 + 2 * S = W + 1 := by dsimp [c0, W, cfgWidth]; omega
  obtain ⟨_, s1, _, hs1, hev1⟩ := evalSProg_constUnaryProg A c0 2 r0 (by omega)
  let r1 := setReg r0 2 (List.replicate c0 true)
  have hsp1 : regsSpace r1 ≤ regsSpace r0 + c0 := by simpa [r1] using regsSpace_setReg_le r0 2 (List.replicate c0 true)
  let r2 := setReg r1 16 (List.replicate S true)
  have hev2 : EvalSProg A (.instr (.copy 1 16)) r1 (.cont r2 (S + 1) (max (regsSpace r1) (regsSpace r2)) []) := by
    have hg : getReg r1 1 = List.replicate S true := by rw [getReg_setReg_ne (by omega), h1_0]
    simpa [execStraight, hg, r2] using EvalSProg.straight (A := A) (i := .copy 1 16) rfl r1
  have hsp2 : regsSpace r2 ≤ regsSpace r1 + S := by simpa [r2] using regsSpace_setReg_le r1 16 (List.replicate S true)
  obtain ⟨r3, _, s3, hlr3, _, h2_3, hoth3, hsp3, _, hs3, hev3⟩ :=
    evalSProg_addLenLoopProg A 16 2 (by omega) r2 (by simp [r2, r1, hlr0]; omega) (by simp [r2, r1, hlr0]; omega)
  have h2_3' : getReg r3 2 = List.replicate (S + c0) true := by
    rw [h2_3, getReg_setReg_self (by simp [r1, hlr0]; omega), getReg_setReg_ne (by omega),
      getReg_setReg_self (by omega), List.length_replicate, ← List.replicate_add]
  have h1_3 : getReg r3 1 = List.replicate S true := by
    rw [hoth3 1 (by omega) (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), h1_0]
  let r4 := setReg r3 16 (List.replicate S true)
  have hev4 : EvalSProg A (.instr (.copy 1 16)) r3 (.cont r4 (S + 1) (max (regsSpace r3) (regsSpace r4)) []) := by
    simpa [execStraight, h1_3, r4] using EvalSProg.straight (A := A) (i := .copy 1 16) rfl r3
  have hsp4 : regsSpace r4 ≤ regsSpace r3 + S := by simpa [r4] using regsSpace_setReg_le r3 16 (List.replicate S true)
  obtain ⟨r5, _, s5, hlr5, _, h2_5, hoth5, hsp5, _, hs5, hev5⟩ :=
    evalSProg_addLenLoopProg A 16 2 (by omega) r4 (by simp [r4, hlr3, r2, r1, hlr0]; omega)
      (by simp [r4, hlr3, r2, r1, hlr0]; omega)
  have hlr5' : r5.length = 22 + M.numRegs := by simp [hlr5, r4, hlr3, r2, r1, hlr0]
  have h2_5' : getReg r5 2 = List.replicate (W + 1) true := by
    rw [h2_5, getReg_setReg_self (by simp [hlr3, r2, r1, hlr0]; omega), getReg_setReg_ne (by omega), h2_3',
      List.length_replicate, ← List.replicate_add, show S + (S + c0) = W + 1 by omega]
  have h0_5 : getReg r5 0 = x := by
    rw [hoth5 0 (by omega) (by omega), getReg_setReg_ne (by omega), hoth3 0 (by omega) (by omega),
      getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), h0_0]
  have h1_5 : getReg r5 1 = List.replicate S true := by
    rw [hoth5 1 (by omega) (by omega), getReg_setReg_ne (by omega), h1_3]
  have h22_5 : ∀ j, j < M.numRegs → getReg r5 (22 + j) = [] := fun j _ => by
    rw [hoth5 (22 + j) (by omega) (by omega), getReg_setReg_ne (by omega), hoth3 (22 + j) (by omega) (by omega),
      getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hget0 (22 + j) (by omega) (by omega) (by omega)]
  have hInitCopy : ∃ r6 t6 s6, r6.length = 22 + M.numRegs ∧
      (∀ i < 22, getReg r6 i = getReg r5 i) ∧
      (List.range M.numRegs).map (fun j => getReg r6 (22 + j)) = (M.initCfg x).regs ∧
      regsSpace r6 ≤ regsSpace r5 + x.length ∧ s6 ≤ regsSpace r5 + x.length ∧
      EvalSProg A (if 0 < M.numRegs then .instr (.copy 0 22) else .skip) r5 (.cont r6 t6 s6 []) := by
    split_ifs with hpos
    · let r6 := setReg r5 22 x
      have hev6 : EvalSProg A (.instr (.copy 0 22)) r5
          (.cont r6 (x.length + 1) (max (regsSpace r5) (regsSpace r6)) []) := by
        simpa [execStraight, h0_5, r6] using EvalSProg.straight (A := A) (i := .copy 0 22) rfl r5
      have hsp6 : regsSpace r6 ≤ regsSpace r5 + x.length := regsSpace_setReg_le r5 22 x
      refine ⟨r6, _, _, by simp [r6, hlr5'], fun i hi => getReg_setReg_ne (by omega) _,
        ?_, hsp6, max_le (by omega) hsp6, hev6⟩
      apply List.ext_getElem; · simp [BQMachine.initCfg]
      intro j hj1 hj2; simp only [List.getElem_map, List.getElem_range]
      cases j with
      | zero =>
          have h0I : (M.initCfg x).regs[0] = x := by
            have := getReg_initRegs_zero (by omega : 1 ≤ M.numRegs) x
            simpa [BQMachine.initCfg, getReg, List.getD_eq_getElem?_getD, hpos] using this
          rw [h0I]; dsimp only [r6]; exact getReg_setReg_self (by omega) x
      | succ j' =>
          have hgt : 22 + (j' + 1) ≠ 22 := by omega
          have hgetI : (M.initCfg x).regs[j' + 1] = [] := by
            have := getReg_initRegs_succ M.numRegs x j'
            simp [getReg, List.getD_eq_getElem?_getD,
              show j' + 1 < M.numRegs by simpa [BQMachine.initCfg] using hj2] at this
            exact this
          rw [hgetI]; dsimp only [r6]; rw [getReg_setReg_ne hgt.symm, h22_5 (j' + 1) (by simpa using hj1)]
    · have hm0 : M.numRegs = 0 := by omega
      refine ⟨r5, 0, regsSpace r5, hlr5', fun _ _ => rfl, by simp [hm0, BQMachine.initCfg, initRegs, setReg],
        by omega, by omega, EvalSProg.skip A r5⟩
  obtain ⟨r6, _, s6, hlr6, hlt6, hregs6, hsp6, hs6, hev6⟩ := hInitCopy
  obtain ⟨_, s7, hs7, hev7⟩ := evalSProg_packRegsLoop A 22 M.numRegs 15 r6 (by omega) (by omega) (by omega)
  rw [hregs6] at hev7; let r7 := setReg r6 15 (encodeRegs (M.initCfg x).regs); let r8 := setReg r7 16 []
  let r9 := setReg r8 15 (encodeCfg (M.initCfg x)); let r10 := setReg r9 15 (true :: encodeCfg (M.initCfg x))
  have hvalidInit : ValidCfg M S (M.initCfg x) :=
    ⟨Nat.zero_le _, initRegs_length M.numRegs x,
      by rw [Cfg.space, BQMachine.initCfg]; exact le_trans (regsSpace_initRegs_le M.numRegs x) hxle⟩
  have henc_le : (encodeCfg (M.initCfg x)).length ≤ W := encodeCfg_length_le_cfgWidth hvalidInit
  have hsp7 : regsSpace r7 ≤ regsSpace r6 + W := le_trans (regsSpace_setReg_le r6 15 _) (by
    have := encodeCfg_length_le_cfgWidth hvalidInit; simp [encodeCfg, pairWord_length] at this; omega)
  have hev8 : EvalSProg A (.instr (.clear 16)) r7 (.cont r8 1 (max (regsSpace r7) (regsSpace r8)) []) := by
    simpa [execStraight, r8] using EvalSProg.straight (A := A) (i := .clear 16) rfl r7
  have hsp8 : regsSpace r8 ≤ regsSpace r7 := regsSpace_setReg_le_of_le r7 16 [] (by simp)
  have hev9 : EvalSProg A (.instr (.pair 16 15 15)) r8
      (.cont r9 (execStraight (.pair 16 15 15) r8).2 (max (regsSpace r8) (regsSpace r9)) []) := by
    have g16 : getReg r8 16 = [] := getReg_setReg_self (by simp [r7, hlr6]; omega) _
    have g15 : getReg r8 15 = encodeRegs (M.initCfg x).regs := by
      rw [getReg_setReg_ne (by omega), getReg_setReg_self (by omega)]
    simpa [execStraight, g16, g15, r9, encodeCfg, BQMachine.initCfg] using
      EvalSProg.straight (A := A) (i := .pair 16 15 15) rfl r8
  have hsp9 : regsSpace r9 ≤ regsSpace r8 + W := le_trans (regsSpace_setReg_le r8 15 _) (by omega)
  have hev10 : EvalSProg A (.instr (.push 15 true)) r9 (.cont r10 1 (max (regsSpace r9) (regsSpace r10)) []) := by
    have g15 : getReg r9 15 = encodeCfg (M.initCfg x) := getReg_setReg_self (by simp [r8, r7, hlr6]; omega) _
    simpa [execStraight, g15, r10] using EvalSProg.straight (A := A) (i := .push 15 true) rfl r9
  have hsp10 : regsSpace r10 ≤ regsSpace r9 + 1 := by
    have heq := regsSpace_setReg_eq_sub_add r9 15 (true :: encodeCfg (M.initCfg x)) (by simp [r9, r8, r7, hlr6]; omega)
    have g15 : getReg r9 15 = encodeCfg (M.initCfg x) := getReg_setReg_self (by simp [r8, r7, hlr6]; omega) _
    have hle15 : (encodeCfg (M.initCfg x)).length ≤ regsSpace r9 := by
      rw [← g15]; exact getReg_length_le_regsSpace r9 15
    rw [g15] at heq; simp at heq; dsimp [r10]; omega
  have h15_10 : getReg r10 15 = true :: encodeCfg (M.initCfg x) :=
      getReg_setReg_self (by simp [r9, r8, r7, hlr6]; omega) _
  let r12 := setReg r10 3 (true :: encodeCfg (M.initCfg x))
  have hev12 : EvalSProg A (.instr (.copy 15 3)) r10 (.cont r12 ((true :: encodeCfg (M.initCfg x)).length + 1)
      (max (regsSpace r10) (regsSpace r12)) []) := by
    simpa [execStraight, h15_10, r12] using EvalSProg.straight (A := A) (i := .copy 15 3) rfl r10
  have hsp12 : regsSpace r12 ≤ regsSpace r10 + W + 1 := by
    have := regsSpace_setReg_le r10 3 (true :: encodeCfg (M.initCfg x)); simp at this; dsimp [r12]; omega
  obtain ⟨r13, _, hlr13, hclr13, hpres13, _, hsp13, hev13⟩ :=
    evalSProg_clearFromProg A 8 (14 + M.numRegs) r12 (by simp [r12, r10, r9, r8, r7, hlr6]; omega)
  have hlr13' : r13.length = 22 + M.numRegs := by simp [hlr13, r12, r10, r9, r8, r7, hlr6]
  have hlt13 : ∀ i < 8, i ≠ 3 → getReg r13 i = getReg r5 i := fun i hi h3 => by
    rw [hpres13 i (Or.inl hi)]; dsimp only [r12, r10, r9, r8, r7]
    rw [getReg_setReg_ne h3.symm, getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
      getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hlt6 i (by omega)]
  have h2_13 : getReg r13 2 = List.replicate (W + 1) true := (hlt13 2 (by omega) (by omega)).trans h2_5'
  obtain ⟨r14, _, s14, hlr14, h4_14, _, hoth14, hsp14, hs14, hev14⟩ :=
    evalSProg_makeZeroWordProg A 2 4 16 r13 (by omega) (by omega) (by omega)
  rw [h2_13, List.length_replicate] at h4_14 hsp14 hs14; rw [← natToBits_zero] at h4_14
  let r15 := setReg r14 16 []; let r16 := setReg r15 5 [true]
  have hev15 : EvalSProg A (.instr (.clear 16)) r14 (.cont r15 1 (max (regsSpace r14) (regsSpace r15)) []) := by
    simpa [execStraight, r15] using EvalSProg.straight (A := A) (i := .clear 16) rfl r14
  have hsp15 : regsSpace r15 ≤ regsSpace r14 := regsSpace_setReg_le_of_le r14 16 [] (by simp)
  have h5_15 : getReg r15 5 = [] := by
    rw [getReg_setReg_ne (by omega), hoth14 5 (by omega) (by omega), hlt13 5 (by omega) (by omega),
      hoth5 5 (by omega) (by omega), getReg_setReg_ne (by omega), hoth3 5 (by omega) (by omega),
      getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hget0 5 (by omega) (by omega) (by omega)]
  have hev16 : EvalSProg A (.instr (.push 5 true)) r15 (.cont r16 1 (max (regsSpace r15) (regsSpace r16)) []) := by
    simpa [execStraight, h5_15, r16] using EvalSProg.straight (A := A) (i := .push 5 true) rfl r15
  have hsp16 : regsSpace r16 ≤ regsSpace r15 + 1 := le_trans (regsSpace_setReg_le r15 5 [true]) (by simp)
  have hall := hev1.seq_cont (hev2.seq_cont (hev3.seq_cont (hev4.seq_cont (hev5.seq_cont (hev6.seq_cont
    (hev7.seq_cont (hev8.seq_cont (hev9.seq_cont (hev10.seq_cont (hev12.seq_cont
      (hev13.seq_cont (hev14.seq_cont (hev15.seq_cont hev16)))))))))))))
  refine ⟨r16, _, _, by simp [r16, r15, hlr14, hlr13'], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by simpa [savitchSetupProg, seqList] using hall⟩
  · rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hoth14 0 (by omega) (by omega),
      hlt13 0 (by omega) (by omega), h0_5]
  · rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hoth14 1 (by omega) (by omega),
      hlt13 1 (by omega) (by omega), h1_5]
  · rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hoth14 2 (by omega) (by omega), h2_13]
  · rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hoth14 3 (by omega) (by omega),
      hpres13 3 (Or.inl (by omega)), getReg_setReg_self (by simp [r10, r9, r8, r7, hlr6]; omega)]
  · rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), h4_14]
  · exact getReg_setReg_self (by simp [r15, hlr14, hlr13']; omega) _
  · rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hoth14 6 (by omega) (by omega),
      hlt13 6 (by omega) (by omega), hoth5 6 (by omega) (by omega), getReg_setReg_ne (by omega),
      hoth3 6 (by omega) (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
      hget0 6 (by omega) (by omega) (by omega)]
  · rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hoth14 7 (by omega) (by omega),
      hlt13 7 (by omega) (by omega), hoth5 7 (by omega) (by omega), getReg_setReg_ne (by omega),
      hoth3 7 (by omega) (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
      hget0 7 (by omega) (by omega) (by omega)]
  · intro r hr
    by_cases h16r : r = 16
    · subst h16r; rw [getReg_setReg_ne (by omega), getReg_setReg_self (by simp [hlr14, hlr13']; omega)]
    · rw [getReg_setReg_ne (by omega), getReg_setReg_ne (Ne.symm h16r), hoth14 r (by omega) h16r]
      by_cases hlt : r < 22 + M.numRegs
      · exact hclr13 r hr (by omega)
      · simp [getReg, List.getD_eq_getElem?_getD, hlr13', show ¬ r < 22 + M.numRegs from hlt]
  · omega
  · have hB0 : regsSpace r0 ≤ x.length + S + 1 := hsp0
    have hB1 : regsSpace r1 ≤ x.length + S + W + 2 := by omega
    have hB2 : regsSpace r2 ≤ x.length + 2 * S + W + 2 := by omega
    have hB3 : regsSpace r3 ≤ x.length + 2 * S + W + 2 := by omega
    have hB4 : regsSpace r4 ≤ x.length + 3 * S + W + 2 := by omega
    have hB5 : regsSpace r5 ≤ x.length + 3 * S + W + 2 := by omega
    have hB6 : regsSpace r6 ≤ 2 * x.length + 3 * S + W + 2 := by omega
    have hB7 : regsSpace r7 ≤ 2 * x.length + 3 * S + 2 * W + 2 := by omega
    have hB8 : regsSpace r8 ≤ 2 * x.length + 3 * S + 2 * W + 2 := by omega
    have hB9 : regsSpace r9 ≤ 2 * x.length + 3 * S + 3 * W + 2 := by omega
    have hB10 : regsSpace r10 ≤ 2 * x.length + 3 * S + 3 * W + 3 := by omega
    have hB12 : regsSpace r12 ≤ 2 * x.length + 3 * S + 4 * W + 4 := by omega
    have hB13 : regsSpace r13 ≤ 2 * x.length + 3 * S + 4 * W + 4 := by omega
    have hB14 : regsSpace r14 ≤ 2 * x.length + 3 * S + 5 * W + 6 := by omega
    have hB15 : regsSpace r15 ≤ 2 * x.length + 3 * S + 5 * W + 6 := by omega
    have hB16 : regsSpace r16 ≤ 2 * x.length + 3 * S + 5 * W + 7 := by omega
    simp only [max_le_iff]
    repeat (any_goals apply And.intro)
    all_goals omega

private theorem savitch_poly_bound (C R cS kS n S W cB : Nat)
    (hS : S = cS * (n + 1) ^ kS) (hW : W = 2 * C + 2 * S + R + 1)
    (hcB : 600000 * (25 * (2 * C + 2 * R + 2 * cS + 30) + 100) ^ 2 ≤ cB) (hxle : n ≤ S) :
    600000 * (n + S + 3 * (W + 1) + 4 + 0 + (W + 2) * (2 * (10 * W + 20) + 2) + W + 30) ≤
      cB * (n + 1) ^ (2 * kS + 2) := by
  set K := 2 * C + 2 * R + 2 * cS + 30; have h1leP : 1 ≤ (n + 1) ^ kS := Nat.one_le_pow kS _ (by omega)
  have hpowSq : ((n + 1) ^ kS) ^ 2 ≤ (n + 1) ^ (2 * kS + 2) := by
    rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hW_poly : W + 20 ≤ K * (n + 1) ^ kS := by
    have h2 : 2 * C + R + 21 ≤ (2 * C + 2 * R + 30) * (n + 1) ^ kS :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ (by omega))
    have hK : K * (n + 1) ^ kS = (2 * C + 2 * R + 30) * (n + 1) ^ kS + 2 * S := by
      rw [hS, show K = (2 * C + 2 * R + 30) + 2 * cS by omega, Nat.add_mul, Nat.mul_assoc]
    omega
  have hlin : n + S + 3 * (W + 1) + 4 + 0 + (W + 2) * (2 * (10 * W + 20) + 2) + W + 30 ≤
      (25 * (W + 20) + 100) ^ 2 := by
    have hxW : n ≤ W := by omega
    have hSW : S ≤ W := by omega
    nlinarith
  have hsq : (25 * (W + 20) + 100) ^ 2 ≤ (25 * K + 100) ^ 2 * (n + 1) ^ (2 * kS + 2) := by
    have h1 : 25 * (W + 20) + 100 ≤ (25 * K + 100) * (n + 1) ^ kS := by
      have h100 : 100 ≤ 100 * (n + 1) ^ kS := Nat.le_mul_of_pos_right _ (by omega)
      calc 25 * (W + 20) + 100 ≤ 25 * (K * (n + 1) ^ kS) + 100 * (n + 1) ^ kS :=
            Nat.add_le_add (Nat.mul_le_mul_left 25 hW_poly) h100
        _ = (25 * K + 100) * (n + 1) ^ kS := by rw [← Nat.mul_assoc, ← Nat.add_mul]
    calc (25 * (W + 20) + 100) ^ 2 ≤ ((25 * K + 100) * (n + 1) ^ kS) ^ 2 := Nat.pow_le_pow_left h1 2
      _ = (25 * K + 100) ^ 2 * ((n + 1) ^ kS) ^ 2 := Nat.mul_pow _ _ 2
      _ ≤ (25 * K + 100) ^ 2 * (n + 1) ^ (2 * kS + 2) := Nat.mul_le_mul_left _ hpowSq
  calc 600000 * (n + S + 3 * (W + 1) + 4 + 0 + (W + 2) * (2 * (10 * W + 20) + 2) + W + 30)
      ≤ 600000 * ((25 * K + 100) ^ 2 * (n + 1) ^ (2 * kS + 2)) := Nat.mul_le_mul_left _ (le_trans hlin hsq)
    _ = 600000 * (25 * K + 100) ^ 2 * (n + 1) ^ (2 * kS + 2) := (Nat.mul_assoc _ _ _).symm
    _ ≤ cB * (n + 1) ^ (2 * kS + 2) := Nat.mul_le_mul_right _ hcB

/-- **Relativized Savitch Theorem (`NPSPACE(A) ⊆ PSPACE(A)`):** every nondeterministic
polynomial-space oracle machine is decided by a deterministic polynomial-space oracle machine
with quadratic space overhead. -/
theorem inNPSPACE_subset_inPSPACE {A : Oracle} {L : Word → Bool} (h : InNPSPACE A L) :
    InPSPACE A L := by
  obtain ⟨M, cS, kS, hwf, hacc⟩ := h; let MS := savitchMachine M cS kS
  have hV : ValidDet (22 + M.numRegs) (savitchProg M cS kS) := validDet_savitchProg hwf cS kS
  let cB := 600000 * (25 * (2 * M.code.length + 2 * M.numRegs + 2 * cS + 30) + 100) ^ 2 +
    400 * (4 * kS + 6 + cS) * 2 ^ kS + 1000000
  refine ⟨MS, fun n => cB * (n + 1) ^ (2 * kS + 2),
    compileMachine_isDet (22 + M.numRegs) (savitchProg M cS kS) (validDet_isDet hV),
    compileMachine_wellFormed (by omega) (validDet_wellScoped hV), ⟨cB, 2 * kS + 2, fun _ => le_rfl⟩, ?_⟩
  intro x; set S := cS * (x.length + 1) ^ kS; set W := cfgWidth M S; let rInit := initRegs (22 + M.numRegs) x
  have hspInit : regsSpace rInit = x.length := regsSpace_initRegs_eq (by omega : 1 ≤ 22 + M.numRegs) x
  obtain ⟨rP, _, sP, hlrP, h1P, h16P, h17P, h18P, h19P, hothP, hspP, _, hsP, hevP⟩ :=
    evalSProg_polyUnaryProg A cS kS 0 1 16 17 18 19 rInit (by simp [rInit]; omega) (by simp [rInit]; omega)
      (by simp [rInit]; omega) (by simp [rInit]; omega) (by simp [rInit]; omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have h0P : getReg rP 0 = x := (hothP 0 (by omega) (by omega) (by omega) (by omega) (by omega)).trans
    (getReg_initRegs_zero (by omega) x)
  rw [getReg_initRegs_zero (by omega) x] at h1P hspP hsP
  let rC1 := setReg rP 16 x; let rC2 := setReg rC1 17 (List.replicate S true); let rC3 := setReg rC2 14 [true]
  have hC1 : EvalSProg A (.instr (.copy 0 16)) rP
      (.cont rC1 (x.length + 1) (max (regsSpace rP) (regsSpace rC1)) []) := by
    simpa [execStraight, h0P, rC1] using EvalSProg.straight (A := A) (i := .copy 0 16) rfl rP
  have hC2 : EvalSProg A (.instr (.copy 1 17)) rC1 (.cont rC2 (S + 1) (max (regsSpace rC1) (regsSpace rC2)) []) := by
    have hg : getReg rC1 1 = List.replicate S true := by rw [getReg_setReg_ne (by omega), h1P]
    simpa [execStraight, hg, rC2] using EvalSProg.straight (A := A) (i := .copy 1 17) rfl rC1
  have h14C2 : getReg rC2 14 = [] := by
    dsimp only [rC2, rC1]; rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
      hothP 14 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact getReg_initRegs_succ _ _ 13
  have hC3 : EvalSProg A (.instr (.push 14 true)) rC2 (.cont rC3 1 (max (regsSpace rC2) (regsSpace rC3)) []) := by
    simpa [execStraight, h14C2, rC3] using EvalSProg.straight (A := A) (i := .push 14 true) rfl rC2
  obtain ⟨rSub0, _, sSub, hlrSub0, h16Sub0, _, h14Sub0, hothSub0, hspSub0, hsSub0, hevSub0⟩ :=
    evalSProg_subLenLoopProg A 16 17 14 rC3 (by simp [rC3, rC2, rC1, hlrP, rInit]; omega)
      (by simp [rC3, rC2, rC1, hlrP, rInit]; omega) (by simp [rC3, rC2, rC1, hlrP, rInit]; omega)
      (by omega) (by omega) (by omega) true (getReg_setReg_self (by simp [rC2, rC1, hlrP, rInit]; omega) _)
  let rSub := setReg rSub0 17 []
  have hClr17 : EvalSProg A (.instr (.clear 17)) rSub0 (.cont rSub 1 (max (regsSpace rSub0) (regsSpace rSub)) []) := by
    simpa [execStraight, rSub] using EvalSProg.straight (A := A) (i := .clear 17) rfl rSub0
  have h16C3 : getReg rC3 16 = x := by
    rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_self (by simp [hlrP, rInit]; omega)]
  have h17C3 : getReg rC3 17 = List.replicate S true := by
    rw [getReg_setReg_ne (by omega), getReg_setReg_self (by simp [rC1, hlrP, rInit]; omega)]
  rw [h16C3, h17C3, List.length_replicate, Bool.true_and] at h14Sub0
  have h14Sub : getReg rSub 14 = [decide (x.length ≤ S)] := by rw [getReg_setReg_ne (by omega), h14Sub0]
  have hspC1 : regsSpace rC1 ≤ regsSpace rP + x.length := regsSpace_setReg_le rP 16 x
  have hspC2 : regsSpace rC2 ≤ regsSpace rC1 + S :=
    le_trans (regsSpace_setReg_le rC1 17 (List.replicate S true)) (by simp)
  have hspC3 : regsSpace rC3 ≤ regsSpace rC2 + 1 := le_trans (regsSpace_setReg_le rC2 14 [true]) (by simp)
  have hspSub : regsSpace rSub ≤ regsSpace rSub0 := regsSpace_setReg_le_of_le rSub0 17 [] (by simp)
  have h2pow : (x.length + 2) ^ kS ≤ 2 ^ kS * (x.length + 1) ^ kS := by
    calc (x.length + 2) ^ kS ≤ (2 * (x.length + 1)) ^ kS := Nat.pow_le_pow_left (by omega) kS
      _ = 2 ^ kS * (x.length + 1) ^ kS := Nat.mul_pow 2 (x.length + 1) kS
  have hpow1 : (x.length + 1) ^ kS ≤ (x.length + 1) ^ (2 * kS + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow2 : x.length + 1 ≤ (x.length + 1) ^ (2 * kS + 2) := by
    calc x.length + 1 = (x.length + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (x.length + 1) ^ (2 * kS + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpowSq : ((x.length + 1) ^ kS) ^ 2 ≤ (x.length + 1) ^ (2 * kS + 2) := by
    rw [← Nat.pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have h1leP : 1 ≤ (x.length + 1) ^ kS := Nat.one_le_pow kS _ (by omega)
  have hW_poly : W + 20 ≤ (2 * M.code.length + 2 * M.numRegs + 2 * cS + 30) * (x.length + 1) ^ kS := by
    have h2 : 2 * M.code.length + M.numRegs + 21 ≤
        (2 * M.code.length + 2 * M.numRegs + 30) * (x.length + 1) ^ kS := by
      calc 2 * M.code.length + M.numRegs + 21 ≤ 2 * M.code.length + 2 * M.numRegs + 30 := by omega
        _ ≤ (2 * M.code.length + 2 * M.numRegs + 30) * (x.length + 1) ^ kS := Nat.le_mul_of_pos_right _ (by omega)
    dsimp [W, cfgWidth, S]; nlinarith
  have hS_le_W : S ≤ W := by dsimp [W, cfgWidth]; omega
  have hpre_s : max sP (max (max (regsSpace rP) (regsSpace rC1)) (max (max (regsSpace rC1) (regsSpace rC2))
        (max (max (regsSpace rC2) (regsSpace rC3)) (max sSub (max (regsSpace rSub0) (regsSpace rSub)))))) ≤
      cB * (x.length + 1) ^ (2 * kS + 2) := by
    have hM1 : (4 * kS + 6 + cS) * (x.length + 2) ^ kS ≤ (4 * kS + 6 + cS) * 2 ^ kS * (x.length + 1) ^ kS := by
      rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h2pow
    have hM2 : (cS + 3) * (x.length + 2) ^ kS ≤ (4 * kS + 6 + cS) * 2 ^ kS * (x.length + 1) ^ kS := by
      calc (cS + 3) * (x.length + 2) ^ kS ≤ (4 * kS + 6 + cS) * (x.length + 2) ^ kS := Nat.mul_le_mul_right _ (by omega)
        _ ≤ (4 * kS + 6 + cS) * 2 ^ kS * (x.length + 1) ^ kS := hM1
    have hA : (4 * kS + 6 + cS) * 2 ^ kS * (x.length + 1) ^ kS ≤
        (4 * kS + 6 + cS) * 2 ^ kS * (x.length + 1) ^ (2 * kS + 2) := Nat.mul_le_mul_left _ hpow1
    have hB : 400 * ((4 * kS + 6 + cS) * 2 ^ kS * (x.length + 1) ^ (2 * kS + 2)) +
        1000000 * (x.length + 1) ^ (2 * kS + 2) ≤ cB * (x.length + 1) ^ (2 * kS + 2) := by
      have h1 : 400 * ((4 * kS + 6 + cS) * 2 ^ kS * (x.length + 1) ^ (2 * kS + 2)) =
          (400 * (4 * kS + 6 + cS) * 2 ^ kS) * (x.length + 1) ^ (2 * kS + 2) := by
        rw [← Nat.mul_assoc, ← Nat.mul_assoc]
      rw [h1, ← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by dsimp [cB]; omega)
    have hS_leP : S ≤ (4 * kS + 6 + cS) * 2 ^ kS * (x.length + 1) ^ kS := by
      have : 1 ≤ 2 ^ kS := Nat.one_le_two_pow
      calc S = cS * (x.length + 1) ^ kS := rfl
        _ ≤ (4 * kS + 6 + cS) * 2 ^ kS * (x.length + 1) ^ kS := Nat.mul_le_mul_right _ (by
            calc cS ≤ 4 * kS + 6 + cS := by omega
              _ ≤ (4 * kS + 6 + cS) * 2 ^ kS := Nat.le_mul_of_pos_right _ (by omega))
    have hcS_leP : cS ≤ (4 * kS + 6 + cS) * 2 ^ kS * (x.length + 1) ^ kS := by
      calc cS ≤ cS * (x.length + 1) ^ kS := Nat.le_mul_of_pos_right _ (by omega)
        _ = S := rfl
        _ ≤ _ := hS_leP
    simp only [max_le_iff]
    repeat (any_goals apply And.intro)
    all_goals omega
  have hSubEq : rSub = setReg (setReg rInit 1 (List.replicate S true)) 14 [decide (x.length ≤ S)] := by
    apply List.ext_getElem (by simp [rSub, hlrSub0, rC3, rC2, rC1, hlrP, rInit]); intro i hi1 hi2
    have hget : ∀ (l : List Word) (j : Nat) (hj : j < l.length), l[j] = getReg l j :=
      fun l j hj => by simp [getReg, List.getD_eq_getElem?_getD, hj]
    rw [hget _ i hi1, hget _ i hi2]
    by_cases h14 : i = 14
    · subst h14; rw [h14Sub, getReg_setReg_self (by simp [rInit]; omega)]
    · rw [getReg_setReg_ne (Ne.symm h14)]
      by_cases h17 : i = 17
      · subst h17; rw [getReg_setReg_self (by simp [hlrSub0, rC3, rC2, rC1, hlrP, rInit]; omega),
          getReg_setReg_ne (by omega)]; exact (getReg_initRegs_succ _ _ 16).symm
      · rw [getReg_setReg_ne (Ne.symm h17)]
        by_cases h16 : i = 16
        · subst h16; rw [h16Sub0, getReg_setReg_ne (by omega)]; exact (getReg_initRegs_succ _ _ 15).symm
        · rw [hothSub0 i h16 h17 h14, getReg_setReg_ne (Ne.symm h14), getReg_setReg_ne (Ne.symm h17),
            getReg_setReg_ne (Ne.symm h16)]
          by_cases h1 : i = 1
          · subst h1; rw [h1P, getReg_setReg_self (by simp [rInit]; omega)]
          · rw [getReg_setReg_ne (Ne.symm h1)]
            by_cases h18 : i = 18; · subst h18; rw [h18P]; exact (getReg_initRegs_succ _ _ 17).symm
            · by_cases h19 : i = 19; · subst h19; rw [h19P]; exact (getReg_initRegs_succ _ _ 18).symm
              · exact hothP i h1 h16 h17 h18 h19
  have hRunProg : ∃ t s tr, s ≤ cB * (x.length + 1) ^ (2 * kS + 2) ∧
      EvalSProg A (savitchProg M cS kS) rInit (.halted (L x) t s tr) := by
    by_cases hxle : x.length ≤ S
    · have h14t : getReg rSub 14 = [true] := by rw [h14Sub, decide_eq_true hxle]
      rw [hSubEq, decide_eq_true hxle] at hClr17 hspSub
      obtain ⟨rLoop, _, sSet, hlrL, h0L, h1L, h2L, h3L, h4L, h5L, h6L, h7L, hclrL, hspL, hsSet, hevSet⟩ :=
        evalSProg_savitch_setup A cS kS x hxle
      have hvalidInit : ValidCfg M S (M.initCfg x) :=
        ⟨Nat.zero_le _, initRegs_length M.numRegs x,
          by rw [Cfg.space, BQMachine.initCfg]; exact le_trans (regsSpace_initRegs_le M.numRegs x) hxle⟩
      have hu_len : (true :: encodeCfg (M.initCfg x)).length ≤ W + 1 := by
        have := encodeCfg_length_le_cfgWidth hvalidInit; simp; omega
      obtain ⟨rEnd, _, sLoop, trLoop, hlrE, h5E, h7E, hspEnd, hsLoop, hevLoop⟩ :=
        evalSProg_savitch_outerLoop hwf A S (true :: encodeCfg (M.initCfg x)) hu_len (x.length + S + 3 * (W + 1) + 4)
          (2 ^ (W + 1)) 0 rLoop (Nat.zero_add _) Nat.one_le_two_pow hlrL (by rw [h0L]) h1L h2L h3L h4L h5L h6L
          (by rw [h7L]; simp) hclrL
      have hLx_any : L x = true ↔ ((List.range (2 ^ (W + 1))).any fun j => let v := natToBits (W + 1) (0 + j)
          isAcceptingPadded M S v && savitchReachBool M A S (W + 1) (true :: encodeCfg (M.initCfg x)) v) = true := by
        rw [hacc x, nondetAcceptsSpace_iff_savitch hwf, List.any_eq_true]
        simp only [List.mem_range, Nat.zero_add, Bool.and_eq_true, W]
        exact ⟨fun ⟨_, k, hk, ha, hr⟩ => ⟨k, hk, ha, hr⟩, fun ⟨k, hk, ha, hr⟩ => ⟨hxle, k, hk, ha, hr⟩⟩
      have hHalt : ∃ tH sH, sH ≤ regsSpace rEnd ∧
          EvalSProg A (.ifHead 7 (.instr (.halt true)) (.instr (.halt false))) rEnd (.halted (L x) tH sH []) := by
        cases hLx : L x with
        | true =>
            obtain ⟨rest, h7t⟩ := h7E.mpr (hLx_any.mp hLx)
            exact ⟨_, _, max_le le_rfl le_rfl,
              EvalSProg.ifHead_true_halt (pF := .instr (.halt false)) h7t (EvalSProg.halt A true rEnd)⟩
        | false =>
            have h7f : ∀ rest, getReg rEnd 7 ≠ true :: rest := fun rest h => by
              have := hLx_any.mpr (h7E.mp ⟨rest, h⟩); rw [hLx] at this; cases this
            exact ⟨_, _, max_le le_rfl le_rfl,
              EvalSProg.ifHead_false_halt (pT := .instr (.halt true)) h7f (EvalSProg.halt A false rEnd)⟩
      obtain ⟨tH, sH, hsH, hevH⟩ := hHalt
      have hBnd_le : 600000 * (x.length + S + 3 * (W + 1) + 4 + 0 + (W + 2) * (2 * (10 * W + 20) + 2) + W + 30) ≤
          cB * (x.length + 1) ^ (2 * kS + 2) :=
        savitch_poly_bound M.code.length M.numRegs cS kS x.length S W cB rfl rfl (by dsimp [cB]; omega) hxle
      have hall := hevP.seq_halt (hC1.seq_halt (hC2.seq_halt (hC3.seq_halt (hevSub0.seq_halt (hClr17.seq_halt
        (EvalSProg.ifHead_true_halt (pF := .instr (.halt false)) (getReg_setReg_self (by simp [rInit]; omega) _)
          (hevSet.seq_halt (hevLoop.seq_halt hevH))))))))
      refine ⟨_, _, _, ?_, by simpa [savitchProg, seqList] using hall⟩; simp only [max_le_iff] at hpre_s ⊢
      rcases hpre_s with ⟨hp1, ⟨hp2, hp3⟩, ⟨hp4, hp5⟩, ⟨hp6, hp7⟩, hp8, hp9, hp10⟩
      rw [hSubEq, decide_eq_true hxle] at hp10; dsimp only [rInit] at hp10 ⊢
      dsimp only [W, S] at hsLoop hBnd_le hspL hsSet hspEnd
      repeat (any_goals apply And.intro)
      all_goals omega
    · have hLxF : L x = false := by
        cases hLx : L x with
        | false => rfl
        | true =>
            obtain ⟨n, cEnd, tr, hst, _⟩ := (hacc x).mp hLx; have h0 := nondetSteps_start_space_le hst
            rw [Cfg.space, BQMachine.initCfg, regsSpace_initRegs_eq hwf.1] at h0; omega
      have h14f : getReg rSub 14 = [false] := by rw [h14Sub, decide_eq_false hxle]
      have hall := hevP.seq_halt (hC1.seq_halt (hC2.seq_halt (hC3.seq_halt (hevSub0.seq_halt (hClr17.seq_halt
        (EvalSProg.ifHead_false_halt (pT := seqList [savitchSetupProg M, .whileNonEmpty 5 (seqList [
              isAcceptingProg M,
              .ifHead 14 (seqList [ .instr (.clear 8), .instr (.copy 2 9), .instr (.copy 3 10), .instr (.copy 4 11),
                .instr (.clear 12), pushFrameProg, clearFromProg 8 (14 + M.numRegs),
                .whileNonEmpty 6 (savitchBodyProg M), .ifHead 7 (.instr (.clear 5)) .skip]) .skip,
              .ifEmpty 5 .skip (seqList [ clearFromProg 8 (14 + M.numRegs), .instr (.incFixed 4 14),
                .ifHead 14 (seqList [.instr (.clear 5), .instr (.clear 7)]) (.instr (.clear 14))])]),
            .ifHead 7 (.instr (.halt true)) (.instr (.halt false))])
          (fun _ h => by rw [h14f] at h; cases h)
          (EvalSProg.halt A false rSub)))))))
      rw [hLxF]; refine ⟨_, _, _, ?_, by simpa [savitchProg, seqList] using hall⟩; simp only [max_le_iff] at hpre_s ⊢
      rcases hpre_s with ⟨hp1, ⟨hp2, hp3⟩, ⟨hp4, hp5⟩, ⟨hp6, hp7⟩, hp8, hp9, hp10⟩
      repeat (any_goals apply And.intro)
      all_goals omega
  obtain ⟨t, s, tr, hs, f, hf⟩ := hRunProg
  obtain ⟨fuel', r, hrun, hans, _, hsp, _⟩ := runDetFuel_compileMachine_of_evalSProg hV hf
  exact ⟨fuel', r, hrun, hans, le_trans hsp hs⟩

/-- Relativized `NPQUERY(A) ⊆ PSPACE(A)` via relativized Savitch (`inNPSPACE_subset_inPSPACE`). -/
theorem inNPBQ_subset_inPSPACE {A : Oracle} {L : Word → Bool} (h : InNPBQ A L) :
    InPSPACE A L :=
  inNPSPACE_subset_inPSPACE (inNPBQ_subset_inNPSPACE h)

/-- Relativized `co-NPQUERY(A) ⊆ PSPACE(A)` via `PSPACE` complement closure and Savitch. -/
theorem inCoNPBQ_subset_inPSPACE {A : Oracle} {L : Word → Bool} (h : InCoNPBQ A L) :
    InPSPACE A L := by
  have h1 : InPSPACE A (fun x => !(!L x)) := inPSPACE_compl (inNPBQ_subset_inPSPACE h); simpa using h1

/-- Relativized `co-NP(A) ⊆ PSPACE(A)`. -/
theorem inCoNP_subset_inPSPACE {A : Oracle} {L : Word → Bool} (h : InCoNP A L) :
    InPSPACE A L :=
  inCoNPBQ_subset_inPSPACE (inCoNP_subset_inCoNPBQ h)

/-- **Empty-oracle collapse:** `PQUERY(∅) = NPQUERY(∅) = co-NPQUERY(∅) = PSPACE(∅)`. -/
theorem emptyOracle_collapse (L : Word → Bool) :
    (InDPBQ emptyOracle L ↔ InPSPACE0 L) ∧
    (InNPBQ emptyOracle L ↔ InPSPACE0 L) ∧
    (InCoNPBQ emptyOracle L ↔ InPSPACE0 L) := by
  have hD : InDPBQ emptyOracle L ↔ InPSPACE0 L := (inPSPACE0_iff_inDPBQ0 L).symm
  have hN : InNPBQ emptyOracle L ↔ InPSPACE0 L :=
    ⟨inNPBQ_subset_inPSPACE, fun h => inDPBQ_subset_inNPBQ (hD.mpr h)⟩
  have hC : InCoNPBQ emptyOracle L ↔ InPSPACE0 L :=
    ⟨inCoNPBQ_subset_inPSPACE, fun h => inDPBQ_subset_inCoNPBQ (hD.mpr h)⟩
  exact ⟨hD, hN, hC⟩

/-- At the empty oracle, `co-NP(∅) ⊆ NPQUERY(∅)` (in sharp contrast to general oracles `A`). -/
theorem inCoNP0_subset_inNPBQ0 {L : Word → Bool} (h : InCoNP0 L) :
    InNPBQ emptyOracle L :=
  (emptyOracle_collapse L).2.1.mpr (inCoNP_subset_inPSPACE h)

/-- **Relativized Polynomial Hierarchy in `PSPACE` (`PH(A) ⊆ PSPACE(A)`):** for every oracle `A`
and every level `k : Nat`, `Σ_k^P(A) ⊆ PSPACE(A)`. -/
theorem inSigmaK_subset_inPSPACE (A : Oracle) : ∀ (k : Nat) (L : Word → Bool),
    InSigmaK A k L → InPSPACE A L
  | 0, _, h => inDPBQ_subset_inPSPACE (inP_subset_inDPBQ h)
  | k + 1, L, ⟨V, cW, kW, hVcompl, hL⟩ => by
      have hV : InPSPACE A V := by simpa using inPSPACE_compl (inSigmaK_subset_inPSPACE A k _ hVcompl)
      obtain ⟨M, SV, hDet, hwf, ⟨cSV, kSV, hSVp⟩, hrun⟩ := hV
      let SV' : Nat → Nat := fun n => cSV * (n + 1) ^ kSV
      have hSV'mono : ∀ {a b}, a ≤ b → SV' a ≤ SV' b := fun hab =>
        Nat.mul_le_mul_left cSV (Nat.pow_le_pow_left (Nat.add_le_add_right hab 1) kSV)
      have hqAt : ∀ u : Word, ∃ q, DetHaltsSpaceQ M A u (SV' u.length) q (V u) := fun u => by
        obtain ⟨fuel, r, hrf, hans, hsp⟩ := hrun u
        exact ⟨r.transcript.length, fuel, r, hrf, hans, le_trans hsp (hSVp u.length), le_rfl⟩
      let qFn : Word → Nat := fun u => Classical.choose (hqAt u)
      let maxLen : Nat → Nat := fun m => (List.range (2 ^ m)).foldl (fun acc j => max acc (qFn (natToBits m j))) 0
      let QV : Nat → Nat := fun n => (List.range (n + 1)).foldl (fun acc m => max acc (maxLen m)) 0
      have hfold_max : ∀ (l : List Nat) (f : Nat → Nat) (a : Nat), a ≤ l.foldl (fun acc j => max acc (f j)) a ∧
          ∀ j ∈ l, f j ≤ l.foldl (fun acc j => max acc (f j)) a := by
        intro l f
        induction l with
        | nil => intro a; exact ⟨le_rfl, fun _ h => by cases h⟩
        | cons x xs ih =>
            intro a; simp only [List.foldl_cons]; obtain ⟨h1, h2⟩ := ih (max a (f x))
            refine ⟨le_trans (le_max_left _ _) h1, fun j hj => ?_⟩
            rcases List.mem_cons.mp hj with rfl | hmem
            · exact le_trans (le_max_right _ _) h1
            · exact h2 j hmem
      have hQVmono : ∀ {a b}, a ≤ b → QV a ≤ QV b := fun {a b} hab => by
        have hstep : ∀ d, QV a ≤ QV (a + d) := fun d => by
          induction d with
          | zero => exact le_rfl
          | succ d ihd =>
              refine le_trans ihd ?_
              show (List.range (a + d + 1)).foldl (fun acc m => max acc (maxLen m)) 0 ≤
                (List.range (a + (d + 1) + 1)).foldl (fun acc m => max acc (maxLen m)) 0
              conv_rhs => rw [show a + (d + 1) + 1 = (a + d + 1) + 1 by omega, List.range_succ, List.foldl_append]
              simp only [List.foldl_cons, List.foldl_nil]; exact Nat.le_max_left _ _
        rw [show b = a + (b - a) by omega]; exact hstep (b - a)
      have hqLe : ∀ u : Word, qFn u ≤ QV u.length := fun u => by
        have hnat : natToBits u.length (bitsToNat u) = u := natToBits_bitsToNat u
        have hlt : bitsToNat u < 2 ^ u.length := bitsToNat_lt u
        have h1 : qFn u ≤ maxLen u.length := by
          have := (hfold_max (List.range (2 ^ u.length)) (fun j => qFn (natToBits u.length j)) 0).2
            (bitsToNat u) (List.mem_range.mpr hlt)
          rwa [hnat] at this
        have h2 : maxLen u.length ≤ QV u.length :=
          (hfold_max (List.range (u.length + 1)) maxLen 0).2 u.length (List.mem_range.mpr (by omega))
        exact le_trans h1 h2
      have hVdetQ : ∀ u : Word, DetHaltsSpaceQ M A u (SV' u.length) (QV u.length) (V u) := fun u => by
        obtain ⟨fuel, r, hrf, hans, hsp, hq⟩ := Classical.choose_spec (hqAt u)
        exact ⟨fuel, r, hrf, hans, hsp, le_trans hq (hqLe u)⟩
      let deg := max 1 (max kW (kW * kSV + kSV))
      let cB := (4 * kW + 6 + cW) * 2 ^ kW + 6 + 3 * cW + 2 * cW + cSV * (cW + 5) ^ kSV + 30
      have hSbound : ∀ n, (4 * kW + 6 + cW) * (n + 2) ^ kW + 6 * n + 3 * (cW * (n + 1) ^ kW) + 2 * cW +
          SV' (2 * n + cW * (n + 1) ^ kW + 2) + 30 ≤ cB * (n + 1) ^ deg := fun n => by
        have h1 : (n + 2) ^ kW ≤ 2 ^ kW * (n + 1) ^ kW := by
          calc (n + 2) ^ kW ≤ (2 * (n + 1)) ^ kW := Nat.pow_le_pow_left (by omega) kW
            _ = 2 ^ kW * (n + 1) ^ kW := Nat.mul_pow 2 (n + 1) kW
        have h2 : 2 * n + cW * (n + 1) ^ kW + 2 + 1 ≤ (cW + 5) * (n + 1) ^ (kW + 1) := by
          have hp1 : 1 ≤ (n + 1) ^ kW := Nat.one_le_pow kW _ (by omega)
          have hA : (n + 1) ^ kW ≤ (n + 1) ^ (kW + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have hB : n + 1 ≤ (n + 1) ^ (kW + 1) := by
            calc n + 1 = (n + 1) ^ 1 := (Nat.pow_one _).symm
              _ ≤ (n + 1) ^ (kW + 1) := Nat.pow_le_pow_right (by omega) (by omega)
          have hC : cW * (n + 1) ^ (kW + 1) + 5 * (n + 1) ^ (kW + 1) = (cW + 5) * (n + 1) ^ (kW + 1) :=
            (Nat.add_mul cW 5 _).symm
          have hD : cW * (n + 1) ^ kW ≤ cW * (n + 1) ^ (kW + 1) := Nat.mul_le_mul_left cW hA; omega
        have h3 : SV' (2 * n + cW * (n + 1) ^ kW + 2) ≤ cSV * (cW + 5) ^ kSV * (n + 1) ^ deg := by
          dsimp only [SV']
          calc cSV * (2 * n + cW * (n + 1) ^ kW + 2 + 1) ^ kSV
              ≤ cSV * ((cW + 5) * (n + 1) ^ (kW + 1)) ^ kSV := Nat.mul_le_mul_left cSV (Nat.pow_le_pow_left h2 kSV)
            _ = cSV * ((cW + 5) ^ kSV * ((n + 1) ^ (kW + 1)) ^ kSV) := by rw [Nat.mul_pow]
            _ = cSV * (cW + 5) ^ kSV * (n + 1) ^ ((kW + 1) * kSV) := by rw [Nat.mul_assoc, ← Nat.pow_mul]
            _ ≤ cSV * (cW + 5) ^ kSV * (n + 1) ^ deg := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by
                have : (kW + 1) * kSV = kW * kSV + kSV := by rw [Nat.add_mul, Nat.one_mul]
                dsimp [deg]; omega))
        have hpK : (n + 1) ^ kW ≤ (n + 1) ^ deg := Nat.pow_le_pow_right (by omega) (by dsimp [deg]; omega)
        have h1P : 1 ≤ (n + 1) ^ deg := Nat.one_le_pow deg _ (by omega)
        have hnP : n ≤ (n + 1) ^ deg := by
          calc n ≤ n + 1 := by omega
            _ = (n + 1) ^ 1 := (Nat.pow_one _).symm
            _ ≤ (n + 1) ^ deg := Nat.pow_le_pow_right (by omega) (by dsimp [deg]; omega)
        have ht1 : (4 * kW + 6 + cW) * (n + 2) ^ kW ≤ (4 * kW + 6 + cW) * 2 ^ kW * (n + 1) ^ deg := by
          calc (4 * kW + 6 + cW) * (n + 2) ^ kW ≤ (4 * kW + 6 + cW) * (2 ^ kW * (n + 1) ^ kW) :=
                Nat.mul_le_mul_left _ h1
            _ = (4 * kW + 6 + cW) * 2 ^ kW * (n + 1) ^ kW := (Nat.mul_assoc _ _ _).symm
            _ ≤ (4 * kW + 6 + cW) * 2 ^ kW * (n + 1) ^ deg := Nat.mul_le_mul_left _ hpK
        have ht2 : 6 * n ≤ 6 * (n + 1) ^ deg := Nat.mul_le_mul_left 6 hnP
        have ht3 : 3 * (cW * (n + 1) ^ kW) ≤ 3 * cW * (n + 1) ^ deg := by
          rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hpK
        have ht4 : 2 * cW ≤ 2 * cW * (n + 1) ^ deg := Nat.le_mul_of_pos_right _ (by omega)
        have ht5 : 30 ≤ 30 * (n + 1) ^ deg := Nat.le_mul_of_pos_right _ (by omega)
        have hExp : cB * (n + 1) ^ deg =
            (4 * kW + 6 + cW) * 2 ^ kW * (n + 1) ^ deg + 6 * (n + 1) ^ deg + 3 * cW * (n + 1) ^ deg +
            2 * cW * (n + 1) ^ deg + cSV * (cW + 5) ^ kSV * (n + 1) ^ deg + 30 * (n + 1) ^ deg := by
          dsimp only [cB]; simp only [Nat.add_mul]
        omega
      exact inNPSPACE_subset_inPSPACE ⟨guessAndRunMachine cW kW M, cB, deg,
        guessAndRunMachine_wellFormed cW kW hwf, fun x => by
          rw [hL x]
          exact (guessAndRunMachine_spec A cW kW hDet hwf SV' QV (fun n => cB * (n + 1) ^ deg)
            hSV'mono hQVmono hSbound V hVdetQ).2 x⟩

/-! ## Unconditional Oracle Separations by Stage Diagonalization -/

/-- Every polynomial `c * (n + 1) ^ k` is eventually strictly below `2 ^ n`. -/
theorem exists_poly_lt_two_pow (c k : Nat) : ∃ N : Nat, ∀ n : Nat, N ≤ n → c * (n + 1) ^ k < 2 ^ n := by
  induction k generalizing c with
  | zero => exact ⟨c, fun n hn => by simpa using lt_of_le_of_lt hn Nat.lt_two_pow_self⟩
  | succ k ih =>
      obtain ⟨N, hN⟩ := ih (c * 2 ^ (k + 1))
      refine ⟨2 * N, fun n hn => ?_⟩
      have h1 := hN (n / 2) (by omega)
      have h2 : n / 2 + 1 ≤ 2 ^ (n / 2) := Nat.lt_two_pow_self
      have h3 : n + 1 ≤ 2 * (n / 2 + 1) := by omega
      calc c * (n + 1) ^ (k + 1) ≤ c * (2 * (n / 2 + 1)) ^ (k + 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 _)
        _ = c * 2 ^ (k + 1) * (n / 2 + 1) ^ k * (n / 2 + 1) := by
            rw [Nat.mul_pow, Nat.pow_succ (n / 2 + 1)]; ring
        _ < 2 ^ (n / 2) * 2 ^ (n / 2) := Nat.mul_lt_mul_of_lt_of_le h1 h2 (Nat.two_pow_pos _)
        _ = 2 ^ (n / 2 + n / 2) := (Nat.pow_add 2 _ _).symm
        _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)

/-- Pigeonhole: a list shorter than `N` misses some value of a map that is injective on `[0, N)`. -/
theorem exists_not_mem_of_length_lt {α : Type} (f : Nat → α) (N : Nat)
    (hf : ∀ a < N, ∀ b < N, f a = f b → a = b) (l : List α) (hl : l.length < N) :
    ∃ j : Nat, j < N ∧ f j ∉ l := by
  by_contra hcon
  push Not at hcon
  have hnd : ((List.range N).map f).Nodup :=
    List.Nodup.map_on (fun a ha b hb h => hf a (List.mem_range.mp ha) b (List.mem_range.mp hb) h)
      List.nodup_range
  have hsub : (List.range N).map f ⊆ l := fun y hy => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hy; exact hcon j (List.mem_range.mp hj)
  have hle := (hnd.subperm hsub).length_le
  simp at hle; omega

open Classical in
/-- Witness language `K_A`: `x ∈ K_A` iff some `w` with `|w| ≤ |x| + 1` satisfies `pairWord x w ∈ A`. -/
noncomputable def existsLang (A : Oracle) : Word → Bool := fun x =>
  decide (∃ w : Word, w.length ≤ x.length + 1 ∧ A (pairWord x w) = true)

/-- Membership characterization of `existsLang`. -/
theorem existsLang_iff (A : Oracle) (x : Word) :
    existsLang A x = true ↔ ∃ w : Word, w.length ≤ x.length + 1 ∧ A (pairWord x w) = true := by
  simp [existsLang]

/-- Three-instruction verifier: query the whole input word and halt with the oracle's answer. -/
def queryInputMachine : BQMachine := ⟨1, [.query 0 2, .halt false, .halt true]⟩

/-- `queryInputMachine` halts on every input `u` after two time units with answer `A u`. -/
theorem queryInputMachine_run (A : Oracle) (u : Word) :
    ∃ r : DetResult, runDetFuel queryInputMachine A 2 (queryInputMachine.initCfg u) = some r ∧
      r.ans = A u ∧ r.time = 2 := by
  have h0 : getReg (initRegs 1 u) 0 = u := getReg_initRegs_zero (le_refl 1) u
  cases hA : A u <;>
    simp [runDetFuel, BQMachine.step, execInstr, queryInputMachine, BQMachine.initCfg, h0, hA]

/-- `K_A ∈ NP(A)` for every oracle `A`, witnessed by `queryInputMachine`. -/
theorem existsLang_inNP (A : Oracle) : InNP A (existsLang A) := by
  have hrun : ∀ u : Word, DetHaltsTime queryInputMachine A u 2 (A u) := fun u => by
    obtain ⟨r, hr, ha, ht⟩ := queryInputMachine_run A u; exact ⟨2, r, hr, ha, ht.le⟩
  refine ⟨queryInputMachine, fun _ => 2, 1, 1, by decide,
    ⟨le_refl 1, by simp [queryInputMachine, Instr.regsBelow], by simp [queryInputMachine, Instr.jumpsLe]⟩,
    polyBound_const 2, fun u => ⟨A u, hrun u⟩, fun x => ?_⟩
  rw [existsLang_iff]; constructor
  · rintro ⟨w, hw, hA⟩; exact ⟨w, by simpa using hw, by simpa [hA] using hrun (pairWord x w)⟩
  · rintro ⟨w, hw, f, r, hr, ha, -⟩
    obtain ⟨r', hr', ha', -⟩ := queryInputMachine_run A (pairWord x w)
    have hrr := runDetFuel_unique hr hr'; subst hrr
    exact ⟨w, by simpa using hw, ha'.symm.trans ha⟩

/-- Tower of exponentials spacing the stages: `tower 0 = 1` and `tower (i + 1) = 2 ^ tower i`. -/
def tower : Nat → Nat
  | 0 => 1
  | i + 1 => 2 ^ tower i

/-- `tower` is strictly increasing. -/
theorem tower_strictMono : StrictMono tower :=
  strictMono_nat_of_lt_succ fun _ => Nat.lt_two_pow_self

/-- Every stage index lies strictly below its tower length. -/
theorem lt_tower (i : Nat) : i < tower i := by
  induction i with
  | zero => exact Nat.one_pos
  | succ i ih => exact lt_of_le_of_lt ih (tower_strictMono (Nat.lt_succ_self i))

/-- Diagonal word number `j` of length parameter `t`: `pairWord 1^t (natToBits t j)`. -/
def diagWord (t j : Nat) : Word := pairWord (List.replicate t true) (natToBits t j)

/-- Every diagonal word of length parameter `t` has exactly `3 * t + 1` bits. -/
@[simp] theorem diagWord_length (t j : Nat) : (diagWord t j).length = 3 * t + 1 := by
  simp [diagWord]; omega

/-- `diagWord t` is injective on indices below `2 ^ t`. -/
theorem diagWord_inj {t j₁ j₂ : Nat} (h₁ : j₁ < 2 ^ t) (h₂ : j₂ < 2 ^ t) (h : diagWord t j₁ = diagWord t j₂) :
    j₁ = j₂ := by
  have hw := (pairWord_injective h).2
  rw [← bitsToNat_natToBits t j₁ h₁, ← bitsToNat_natToBits t j₂ h₂, hw]

open Classical in
/-- Stage rule: if machine `M` has an accepting path on `1^t` in space `S` under the current oracle `B`
whose transcript misses some diagonal word `diagWord t j` with `j < 2 ^ t`, return such a word. -/
noncomputable def diagPick (M : BQMachine) (S t : Nat) (B : Oracle) : Option Word :=
  if h : ∃ j : Nat, j < 2 ^ t ∧ ∃ (n : Nat) (cEnd : Cfg) (tr : List (Word × Bool)),
      NondetSteps M B S n (M.initCfg (List.replicate t true)) cEnd tr ∧ M.step B cEnd = .halt true ∧
      diagWord t j ∉ tr.map Prod.fst
  then some (diagWord t (Classical.choose h)) else none

/-- A picked word is a diagonal word missed by the transcript of some accepting path under `B`. -/
theorem diagPick_some_spec {M : BQMachine} {S t : Nat} {B : Oracle} {u : Word} (h : diagPick M S t B = some u) :
    ∃ j : Nat, j < 2 ^ t ∧ u = diagWord t j ∧ ∃ (n : Nat) (cEnd : Cfg) (tr : List (Word × Bool)),
      NondetSteps M B S n (M.initCfg (List.replicate t true)) cEnd tr ∧ M.step B cEnd = .halt true ∧
      u ∉ tr.map Prod.fst := by
  unfold diagPick at h
  split at h
  · rename_i hex
    obtain ⟨hj, n, cEnd, tr, h1, h2, h3⟩ := Classical.choose_spec hex
    cases h
    exact ⟨_, hj, rfl, n, cEnd, tr, h1, h2, h3⟩
  · cases h

/-- If nothing is picked, every accepting path under `B` queries all `2 ^ t` diagonal words. -/
theorem diagPick_none_spec {M : BQMachine} {S t : Nat} {B : Oracle} (h : diagPick M S t B = none) :
    ¬ ∃ j : Nat, j < 2 ^ t ∧ ∃ (n : Nat) (cEnd : Cfg) (tr : List (Word × Bool)),
      NondetSteps M B S n (M.initCfg (List.replicate t true)) cEnd tr ∧ M.step B cEnd = .halt true ∧
      diagWord t j ∉ tr.map Prod.fst := by
  intro hex; unfold diagPick at h; split at h
  · cases h
  · rename_i hne; exact hne hex

/-- Oracle after the first `i` stages; stage `i` attacks machine `(e i).1` with space bound
`(e i).2.1 * (tower i + 1) ^ (e i).2.2` on input `1^(tower i)`. -/
noncomputable def diagStage (e : Nat → BQMachine × Nat × Nat) : Nat → Oracle
  | 0 => emptyOracle
  | i + 1 => fun u => diagStage e i u ||
      decide (diagPick (e i).1 ((e i).2.1 * (tower i + 1) ^ (e i).2.2) (tower i) (diagStage e i) = some u)

open Classical in
/-- Limit oracle of the stage construction: the union of all stage oracles. -/
noncomputable def diagOracle (e : Nat → BQMachine × Nat × Nat) : Oracle := fun u =>
  decide (∃ i : Nat, diagStage e i u = true)

/-- A word of stage oracle `k` entered at some stage `j < k` as a diagonal word of parameter `tower j`. -/
theorem diagStage_entered (e : Nat → BQMachine × Nat × Nat) {k : Nat} {u : Word} (h : diagStage e k u = true) :
    ∃ j : Nat, j < k ∧ (∃ m : Nat, u = diagWord (tower j) m) ∧ diagStage e (j + 1) u = true := by
  induction k with
  | zero => simp [diagStage, emptyOracle] at h
  | succ k ih =>
      by_cases hk : diagStage e k u = true
      · obtain ⟨j, hj, hm, hs⟩ := ih hk; exact ⟨j, Nat.lt_succ_of_lt hj, hm, hs⟩
      · have hp : diagPick (e k).1 ((e k).2.1 * (tower k + 1) ^ (e k).2.2) (tower k) (diagStage e k) = some u := by
          simpa [diagStage, hk] using h
        obtain ⟨m, -, rfl, -⟩ := diagPick_some_spec hp
        exact ⟨k, Nat.lt_succ_self k, ⟨m, rfl⟩, h⟩

/-- Stage oracles grow monotonically with the stage index. -/
theorem diagStage_mono (e : Nat → BQMachine × Nat × Nat) {i k : Nat} (hik : i ≤ k) {u : Word}
    (h : diagStage e i u = true) : diagStage e k u = true := by
  induction hik with
  | refl => exact h
  | step _ ih => simp [diagStage, ih]

/-- Words shorter than the diagonal words of stage `i + 1` are already decided by stage oracle `i + 1`. -/
theorem diagOracle_eq_stage (e : Nat → BQMachine × Nat × Nat) (i : Nat) {u : Word}
    (hu : u.length < 3 * tower (i + 1) + 1) : diagOracle e u = diagStage e (i + 1) u := by
  apply Bool.eq_iff_iff.mpr
  simp only [diagOracle, decide_eq_true_eq]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨j, -, ⟨m, rfl⟩, hs⟩ := diagStage_entered e hk
    have hj : tower j < tower (i + 1) := by simp at hu; omega
    exact diagStage_mono e (Nat.succ_le_of_lt (tower_strictMono.lt_iff_lt.mp hj)) hs
  · exact fun h => ⟨i + 1, h⟩

/-- No word `pairWord 1^(tower i) w` belongs to the oracle built by the stages before `i`. -/
theorem diagStage_pair_false (e : Nat → BQMachine × Nat × Nat) (i : Nat) (w : Word) :
    diagStage e i (pairWord (List.replicate (tower i) true) w) = false := by
  rw [Bool.eq_false_iff]; intro h
  obtain ⟨j, hj, ⟨m, hm⟩, -⟩ := diagStage_entered e h
  have hlen := congrArg List.length (pairWord_injective hm).1
  simp at hlen
  exact absurd (tower_strictMono.injective hlen) (by omega)

/-- **Diagonalization core.** If `e` hits every triple `(M, cS, kS)` at arbitrarily late stages, then the
complement of `existsLang (diagOracle e)` is not in `NPQUERY(diagOracle e)`: at a late stage for a
purported bounded-query acceptor, either an accepting path on `1^t` missed a diagonal word that the
stage then added to the oracle, or no diagonal word was added although every accepting path queries
all `2 ^ t` of them, exceeding the polynomial query bound. -/
theorem diagOracle_not_inNPBQ (e : Nat → BQMachine × Nat × Nat)
    (he : ∀ (p : BQMachine × Nat × Nat) (N : Nat), ∃ i : Nat, N ≤ i ∧ e i = p) :
    ¬ InNPBQ (diagOracle e) (fun x => !existsLang (diagOracle e) x) := by
  rintro ⟨M, cS, kS, Q, -, ⟨cQ, kQ, hQ⟩, hqb, hL⟩
  obtain ⟨N₁, hN₁⟩ := exists_poly_lt_two_pow cS kS
  obtain ⟨N₂, hN₂⟩ := exists_poly_lt_two_pow cQ kQ
  obtain ⟨i, hi, hei⟩ := he (M, cS, kS) (max N₁ N₂)
  have hti : max N₁ N₂ ≤ tower i := le_trans hi (lt_tower i).le
  have hSlt : cS * (tower i + 1) ^ kS < 2 ^ tower i := hN₁ _ (le_trans (le_max_left _ _) hti)
  have hQlt : Q (tower i) < 2 ^ tower i := lt_of_le_of_lt (hQ _) (hN₂ _ (le_trans (le_max_right _ _) hti))
  have ht2 : tower i < 2 ^ tower i := Nat.lt_two_pow_self
  have hxl : (List.replicate (tower i) true).length = tower i := List.length_replicate
  have hshort : ∀ u : Word, u.length ≤ 3 * tower i + 2 ∨ u.length ≤ cS * (tower i + 1) ^ kS →
      diagOracle e u = (diagStage e i u ||
        decide (diagPick M (cS * (tower i + 1) ^ kS) (tower i) (diagStage e i) = some u)) := fun u hu => by
    have h1 := diagOracle_eq_stage e i (u := u) (by show u.length < 3 * 2 ^ tower i + 1; omega)
    rw [h1]; show (diagStage e i u || decide (diagPick (e i).1 ((e i).2.1 * (tower i + 1) ^ (e i).2.2)
      (tower i) (diagStage e i) = some u)) = _
    rw [hei]
  have hLx := hL (List.replicate (tower i) true)
  rw [hxl] at hLx
  cases hp : diagPick M (cS * (tower i + 1) ^ kS) (tower i) (diagStage e i) with
  | some u₀ =>
      obtain ⟨j₀, -, rfl, n, cEnd, tr, hpath, hhalt, hnot⟩ := diagPick_some_spec hp
      have hAtr : ∀ p ∈ tr, diagOracle e p.1 = p.2 := fun p hp' => by
        obtain ⟨hlen, hBp⟩ := hpath.transcript_sound p hp'
        have hne : diagWord (tower i) j₀ ≠ p.1 := fun h => hnot (h ▸ List.mem_map_of_mem hp')
        rw [hshort p.1 (Or.inr hlen), hp, hBp]; simp [hne]
      have hpathA := hpath.oracle_congr hAtr
      have hhaltA : M.step (diagOracle e) cEnd = .halt true :=
        (step_eq_halt_true_iff M _ cEnd).mpr ((step_eq_halt_true_iff M _ cEnd).mp hhalt)
      have hlen : tr.length ≤ Q (tower i) := by
        have := hqb (List.replicate (tower i) true) n cEnd tr (by rw [hxl]; exact hpathA); rwa [hxl] at this
      have hK : existsLang (diagOracle e) (List.replicate (tower i) true) = false := by
        simpa using hLx.mpr ⟨n, cEnd, tr, hpathA, hhaltA, hlen⟩
      have hK' : existsLang (diagOracle e) (List.replicate (tower i) true) = true :=
        (existsLang_iff _ _).mpr ⟨natToBits (tower i) j₀, by simp, by
          show diagOracle e (diagWord (tower i) j₀) = true
          rw [hshort _ (Or.inl (by simp)), hp]; simp⟩
      rw [hK] at hK'; exact Bool.false_ne_true hK'
  | none =>
      have hAB : ∀ u : Word, u.length ≤ 3 * tower i + 2 ∨ u.length ≤ cS * (tower i + 1) ^ kS →
          diagOracle e u = diagStage e i u := fun u hu => by rw [hshort u hu, hp]; simp
      have hK : existsLang (diagOracle e) (List.replicate (tower i) true) = false := by
        rw [Bool.eq_false_iff]; intro hK'
        obtain ⟨w, hw, hAw⟩ := (existsLang_iff _ _).mp hK'
        rw [hAB _ (Or.inl (by simp at hw ⊢; omega)), diagStage_pair_false e i w] at hAw
        exact Bool.false_ne_true hAw
      obtain ⟨n, cEnd, tr, hpathA, hhaltA, hlen⟩ := hLx.mp (by simp [hK])
      have hBtr : ∀ p ∈ tr, diagStage e i p.1 = p.2 := fun p hp' => by
        obtain ⟨hl, hAp⟩ := hpathA.transcript_sound p hp'; rw [← hAB p.1 (Or.inr hl)]; exact hAp
      have hhaltB : M.step (diagStage e i) cEnd = .halt true :=
        (step_eq_halt_true_iff M _ cEnd).mpr ((step_eq_halt_true_iff M _ cEnd).mp hhaltA)
      obtain ⟨j, hj, hjn⟩ := exists_not_mem_of_length_lt (diagWord (tower i)) (2 ^ tower i)
        (fun a ha b hb h => diagWord_inj ha hb h) (tr.map Prod.fst) (by simpa using lt_of_le_of_lt hlen hQlt)
      exact diagPick_none_spec hp ⟨j, hj, n, cEnd, tr, hpathA.oracle_congr hBtr, hhaltB, hjn⟩

/-- There is an enumeration of all triples `(M, cS, kS)` hitting each triple at arbitrarily late stages. -/
theorem exists_stage_enumeration : ∃ e : Nat → BQMachine × Nat × Nat,
    ∀ (p : BQMachine × Nat × Nat) (N : Nat), ∃ i : Nat, N ≤ i ∧ e i = p := by
  have : Nonempty (BQMachine × Nat × Nat) := ⟨(⟨1, []⟩, 0, 0)⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat (BQMachine × Nat × Nat)
  refine ⟨fun i => f (Nat.unpair i).1, fun p N => ?_⟩
  obtain ⟨a, rfl⟩ := hf p
  exact ⟨Nat.pair a N, Nat.right_le_pair a N, by simp⟩

/-- **Separating oracle.** There is an oracle `A` with `K_A ∈ NP(A)` whose complement is outside
`NPQUERY(A)`. -/
theorem book81_exists_separating_oracle :
    ∃ A : Oracle, InNP A (existsLang A) ∧ ¬ InNPBQ A (fun x => !existsLang A x) := by
  obtain ⟨e, he⟩ := exists_stage_enumeration
  exact ⟨diagOracle e, existsLang_inNP _, diagOracle_not_inNPBQ e he⟩

/-- **Separation chain at one oracle.** A single oracle `A` satisfies, simultaneously:
`P(A) ⊆ PQUERY(A) ⊊ NPQUERY(A) ⊊ PSPACE(A)`, `co-NP(A) ⊄ NPQUERY(A)` (hence `NP(A) ≠ co-NP(A)`),
`P(A) ≠ NP(A)`, and `P(A) ≠ PSPACE(A)`. The witness for every strictness is `K_A = existsLang A` or its
complement. -/
theorem book81_separating_oracle_chain : ∃ A : Oracle,
    ((∀ L : Word → Bool, InP A L → InDPBQ A L) ∧ (∀ L : Word → Bool, InDPBQ A L → InNPBQ A L) ∧
      (∀ L : Word → Bool, InNPBQ A L → InPSPACE A L)) ∧
    (InNPBQ A (existsLang A) ∧ ¬ InDPBQ A (existsLang A)) ∧
    (InPSPACE A (fun x => !existsLang A x) ∧ ¬ InNPBQ A (fun x => !existsLang A x)) ∧
    (InCoNP A (fun x => !existsLang A x) ∧ ¬ InNP A (fun x => !existsLang A x)) ∧
    (InNP A (existsLang A) ∧ ¬ InP A (existsLang A)) ∧
    ¬ InP A (fun x => !existsLang A x) := by
  obtain ⟨A, hNP, hnot⟩ := book81_exists_separating_oracle
  have hco : InCoNP A (fun x => !existsLang A x) := by simpa [InCoNP] using hNP
  have hD : ¬ InDPBQ A (existsLang A) := fun h => hnot (inDPBQ_subset_inNPBQ (inDPBQ_compl h))
  exact ⟨A, ⟨fun _ => inP_subset_inDPBQ, fun _ => inDPBQ_subset_inNPBQ, fun _ => inNPBQ_subset_inPSPACE⟩,
    ⟨inNP_subset_inNPBQ hNP, hD⟩, ⟨inCoNP_subset_inPSPACE hco, hnot⟩,
    ⟨hco, fun h => hnot (inNP_subset_inNPBQ h)⟩, ⟨hNP, fun h => hD (inP_subset_inDPBQ h)⟩,
    fun h => hnot (inDPBQ_subset_inNPBQ (inP_subset_inDPBQ h))⟩

/-- **`∃ A, NPQUERY(A) ⊊ PSPACE(A)`:** bounded-query nondeterministic polynomial space is strictly
weaker than unrestricted polynomial space relative to some oracle. -/
theorem book81_exists_oracle_npquery_strict_subset_pspace : ∃ A : Oracle,
    (∀ L : Word → Bool, InNPBQ A L → InPSPACE A L) ∧ ∃ L : Word → Bool, InPSPACE A L ∧ ¬ InNPBQ A L := by
  obtain ⟨A, hinc, -, hsep, -⟩ := book81_separating_oracle_chain
  exact ⟨A, hinc.2.2, _, hsep⟩

/-- **`∃ A, PQUERY(A) ⊊ NPQUERY(A)`:** Savitch's determinization fails for bounded-query polynomial
space relative to some oracle, in contrast to `NPSPACE(A) = PSPACE(A)` for every oracle. -/
theorem book81_exists_oracle_pquery_strict_subset_npquery : ∃ A : Oracle,
    (∀ L : Word → Bool, InDPBQ A L → InNPBQ A L) ∧ ∃ L : Word → Bool, InNPBQ A L ∧ ¬ InDPBQ A L := by
  obtain ⟨A, hinc, hsep, -⟩ := book81_separating_oracle_chain
  exact ⟨A, hinc.2.1, _, hsep⟩

/-- **`∃ A, co-NP(A) ⊄ NPQUERY(A)`**, in contrast to `co-NP(∅) ⊆ NPQUERY(∅)` (`inCoNP0_subset_inNPBQ0`). -/
theorem book81_exists_oracle_coNP_not_subset_npquery :
    ∃ (A : Oracle) (L : Word → Bool), InCoNP A L ∧ ¬ InNPBQ A L := by
  obtain ⟨A, -, -, hsep, hco, -⟩ := book81_separating_oracle_chain
  exact ⟨A, _, hco.1, hsep.2⟩

/-- **`∃ A, P(A) ≠ PSPACE(A)`** (and the witness also lies outside `NPQUERY(A)`). -/
theorem exists_oracle_P_ne_PSPACE : ∃ (A : Oracle) (L : Word → Bool), InPSPACE A L ∧ ¬ InP A L := by
  obtain ⟨A, -, -, hsep, -, -, hP⟩ := book81_separating_oracle_chain
  exact ⟨A, _, hsep.1, hP⟩

/-! ## Converse Halves of the Positive Relativizations, Sharpness, and Finite Witnesses -/

/-- **Converse half of Book's deterministic positive relativization.** If `P(A) = PQUERY(A)` for every
oracle `A`, then `P = PSPACE`: instantiate `A = ∅` and use `PQUERY(∅) = PSPACE`. The forward half is
proved in `PNP.Book81PositiveRelCore`. -/
theorem book81_P_eq_PSPACE_of_all_oracle_P_eq_PQUERY
    (h : ∀ (A : Oracle) (L : Word → Bool), InP A L ↔ InDPBQ A L) : ∀ L : Word → Bool, InP0 L ↔ InPSPACE0 L :=
  fun L => (h emptyOracle L).trans (inPSPACE0_iff_inDPBQ0 L).symm

/-- **Converse half of Book's nondeterministic positive relativization.** If `NP(A) = NPQUERY(A)` for
every oracle `A`, then `NP = PSPACE`: instantiate `A = ∅` and use `NPQUERY(∅) = PSPACE`. The forward
half is proved in `PNP.BoundedQueryPSpaceBook81Atlas`. -/
theorem book81_NP_eq_PSPACE_of_all_oracle_NP_eq_NPQUERY
    (h : ∀ (A : Oracle) (L : Word → Bool), InNP A L ↔ InNPBQ A L) : ∀ L : Word → Bool, InNP0 L ↔ InPSPACE0 L :=
  fun L => (h emptyOracle L).trans (emptyOracle_collapse L).2.1

/-- **Sharpness of the query bound.** With unrestricted `PSPACE(A)` in place of the bounded-query
classes, the oracle-quantified equalities fail outright, with no hypothesis on `P`, `NP`, or `PSPACE`:
`P(A) = PSPACE(A)`, `NP(A) = PSPACE(A)`, and `NPQUERY(A) = PSPACE(A)` each fail for some oracle, as does
the bounded-query Savitch equality `PQUERY(A) = NPQUERY(A)`. -/
theorem book81_unbounded_query_equalities_fail :
    ¬ (∀ (A : Oracle) (L : Word → Bool), InP A L ↔ InPSPACE A L) ∧
    ¬ (∀ (A : Oracle) (L : Word → Bool), InNP A L ↔ InPSPACE A L) ∧
    ¬ (∀ (A : Oracle) (L : Word → Bool), InNPBQ A L ↔ InPSPACE A L) ∧
    ¬ (∀ (A : Oracle) (L : Word → Bool), InDPBQ A L ↔ InNPBQ A L) := by
  obtain ⟨A, -, hDN, hsep, hco, -, hP⟩ := book81_separating_oracle_chain
  exact ⟨fun h => hP ((h A _).mpr hsep.1), fun h => hco.2 ((h A _).mpr hsep.1),
    fun h => hsep.2 ((h A _).mpr hsep.1), fun h => hDN.2 ((h A _).mpr hDN.1)⟩

/-- **Kernel-checked finite witnesses.** `queryInputMachine` returns the oracle's answer on a concrete
input under two concrete oracles with the exact one-entry transcript; the stage tower starts
`1, 2, 4, 16`; and the eight diagonal words of length parameter `3` are pairwise distinct ten-bit words,
so every transcript with at most seven queries misses one of them. -/
theorem book81_finite_witnesses :
    runDetFuel queryInputMachine (fun w => w == [true, false]) 2 (queryInputMachine.initCfg [true, false]) =
      some ⟨true, 2, 2, [([true, false], true)]⟩ ∧
    runDetFuel queryInputMachine emptyOracle 2 (queryInputMachine.initCfg [true, false]) =
      some ⟨false, 2, 2, [([true, false], false)]⟩ ∧
    (tower 0 = 1 ∧ tower 1 = 2 ∧ tower 2 = 4 ∧ tower 3 = 16) ∧
    ((List.range (2 ^ 3)).map (diagWord 3)).Nodup ∧
    (∀ j : Nat, j < 2 ^ 3 → (diagWord 3 j).length = 10) ∧
    (∀ tr : List Word, tr.length ≤ 7 → ∃ j : Nat, j < 2 ^ 3 ∧ diagWord 3 j ∉ tr) :=
  ⟨by decide, by decide, by decide, by decide, fun j _ => by simp,
    fun tr htr => exists_not_mem_of_length_lt (diagWord 3) (2 ^ 3) (fun _ ha _ hb h => diagWord_inj ha hb h) tr
      (by omega)⟩


/-! ## Section 5: Register-Slice Space and Word-Reversal Helpers -/

/-- Sum of register lengths over `22 .. 22 + k - 1` equals `regsSpace ws` when matching `ws`. -/
theorem sum_range_match_regsSpace {regs ws : List Word} {k : Nat}
    (hk : ws.length = k) (hm : ∀ j, j < k → getReg regs (22 + j) = ws.getD j []) :
    ((List.range k).map (fun j => (getReg regs (22 + j)).length)).sum = regsSpace ws := by
  have hgen : ∀ (l : List Word),
      ((List.range l.length).map (fun j => (l.getD j []).length)).sum = regsSpace l := by
    intro l
    induction l with
    | nil => simp [regsSpace]
    | cons hd tl ih =>
        rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
        simp only [List.getD_cons_zero, regsSpace, List.map_cons, List.sum_cons]
        have heq : (List.range tl.length).map ((fun j => ((hd :: tl).getD j []).length) ∘ Nat.succ) =
            (List.range tl.length).map (fun j => (tl.getD j []).length) := by
          apply List.map_congr_left; intro j _; simp
        rw [heq, ih]; rfl
  have h1 : (List.range k).map (fun j => (getReg regs (22 + j)).length) =
      (List.range ws.length).map (fun j => (ws.getD j []).length) := by
    subst hk; apply List.map_congr_left; intro j hj; rw [hm j (List.mem_range.mp hj)]
  rw [h1]; exact hgen ws

/-- Reverse word from `src` into `dst` (preserving `src`, clearing scratch `tmp`). -/
def reverseProg (src dst tmp : Nat) : SProg :=
  seqList [.instr (.clear dst), .instr (.copy src tmp), .whileNonEmpty tmp (.instr (.pop tmp dst))]

/-- `ValidDet` for `reverseProg`. -/
theorem validDet_reverseProg {R src dst tmp : Nat} (hs : src < R) (hd : dst < R) (ht : tmp < R) :
    ValidDet R (reverseProg src dst tmp) :=
  ⟨⟨hd, Or.inl rfl⟩, ⟨⟨hs, ht⟩, Or.inl rfl⟩, ht, ⟨⟨ht, hd⟩, Or.inl rfl⟩⟩

/-- Exact `EvalSProg` specification of `reverseProg src dst tmp`. -/
theorem evalSProg_reverseProg (A : Oracle) (src dst tmp : Nat) (regs : List Word)
    (hd : dst < regs.length) (ht : tmp < regs.length) (hsd : src ≠ dst) (hdt : dst ≠ tmp) :
    ∃ regs' t s, regs'.length = regs.length ∧
      getReg regs' dst = (getReg regs src).reverse ∧ getReg regs' tmp = [] ∧
      (∀ r, r ≠ dst → r ≠ tmp → getReg regs' r = getReg regs r) ∧
      t ≤ 4 * (getReg regs src).length + 4 ∧ s ≤ regsSpace regs + 2 * (getReg regs src).length + 2 ∧
      EvalSProg A (reverseProg src dst tmp) regs (.cont regs' t s []) := by
  have hloop : ∀ (w acc : Word) (r : List Word), r.length = regs.length →
      getReg r tmp = w → getReg r dst = acc →
      ∃ r' t s, r'.length = regs.length ∧ getReg r' tmp = [] ∧ getReg r' dst = w.reverse ++ acc ∧
        (∀ idx, idx ≠ dst → idx ≠ tmp → getReg r' idx = getReg r idx) ∧
        t ≤ 3 * w.length + 1 ∧ s ≤ regsSpace r + w.length + 1 ∧
        EvalSProg A (.whileNonEmpty tmp (.instr (.pop tmp dst))) r (.cont r' t s []) := by
    intro w
    induction w with
    | nil =>
        intro acc r hlen hw ha
        exact ⟨r, 1, regsSpace r, hlen, hw, by simp [ha], fun _ _ _ => rfl, le_rfl, by omega,
          EvalSProg.whileNonEmpty_nil hw⟩
    | cons b bs ih =>
        intro acc r hlen hw ha
        let r1 := setReg r tmp bs; let r2 := setReg r1 dst (b :: acc)
        have hg : getReg r1 dst = acc := by rw [getReg_setReg_ne (Ne.symm hdt), ha]
        have hpop : EvalSProg A (.instr (.pop tmp dst)) r (.cont r2 1 (max (regsSpace r) (regsSpace r2)) []) := by
          simpa [execStraight, hw, r1, r2, hg] using EvalSProg.straight (A := A) (i := .pop tmp dst) rfl r
        have hsp2 : regsSpace r2 ≤ regsSpace r := by
          have h1 := regsSpace_setReg_eq_sub_add r tmp bs (by omega)
          have h2 := regsSpace_setReg_eq_sub_add r1 dst (b :: acc) (by simp [r1]; omega)
          rw [hw] at h1; rw [hg] at h2; simp only [List.length_cons] at h1 h2
          change regsSpace r1 + (bs.length + 1) = regsSpace r + bs.length at h1
          change regsSpace r2 + acc.length = regsSpace r1 + (acc.length + 1) at h2; omega
        obtain ⟨r', t', s', hlen', htmp', hdst', hoth', ht', hs', hev'⟩ :=
          ih (b :: acc) r2 (by simp [r2, r1, hlen])
            (by rw [getReg_setReg_ne hdt]; exact getReg_setReg_self (by omega) _)
            (getReg_setReg_self (by simp [r1]; omega) _)
        have hstep := EvalSProg.whileNonEmpty_step (by rw [hw]; simp) hpop hev'
        refine ⟨r', 1 + 1 + 1 + t', _, hlen', htmp', by simpa [List.reverse_cons, List.append_assoc] using hdst',
          fun idx h1 h2 => by rw [hoth' idx h1 h2, getReg_setReg_ne (Ne.symm h1), getReg_setReg_ne (Ne.symm h2)],
          by simp only [List.length_cons]; omega, ?_, hstep⟩
        simp only [List.length_cons]; repeat (first | apply max_le | omega)
  let r1 := setReg regs dst []
  have h1 : EvalSProg A (.instr (.clear dst)) regs (.cont r1 1 (max (regsSpace regs) (regsSpace r1)) []) := by
    simpa [execStraight, r1] using EvalSProg.straight (A := A) (i := .clear dst) rfl regs
  have hsp1 : regsSpace r1 ≤ regsSpace regs := regsSpace_setReg_le_of_le regs dst [] (by simp)
  have hsrc1 : getReg r1 src = getReg regs src := getReg_setReg_ne (Ne.symm hsd) _
  let r2 := setReg r1 tmp (getReg regs src)
  have h2 : EvalSProg A (.instr (.copy src tmp)) r1
      (.cont r2 ((getReg regs src).length + 1) (max (regsSpace r1) (regsSpace r2)) []) := by
    simpa [execStraight, hsrc1, r2] using EvalSProg.straight (A := A) (i := .copy src tmp) rfl r1
  have hsp2 : regsSpace r2 ≤ regsSpace regs + (getReg regs src).length :=
    le_trans (regsSpace_setReg_le r1 tmp _) (by omega)
  obtain ⟨r', t', s', hlen', htmp', hdst', hoth', ht', hs', hev'⟩ :=
    hloop (getReg regs src) [] r2 (by simp [r2, r1]) (getReg_setReg_self (by simp [r1]; omega) _)
      (by rw [getReg_setReg_ne (Ne.symm hdt)]; exact getReg_setReg_self hd _)
  refine ⟨r', 1 + ((getReg regs src).length + 1 + t'), _, hlen', by simpa using hdst', htmp', fun idx h1 h2 => by
      rw [hoth' idx h1 h2, getReg_setReg_ne (Ne.symm h2), getReg_setReg_ne (Ne.symm h1)],
    by omega, ?_, by simpa [reverseProg, seqList] using h1.seq_cont (h2.seq_cont hev')⟩
  repeat (first | apply max_le | omega)

end PNP.Book81PositiveRelAndSharpnessTheorem
