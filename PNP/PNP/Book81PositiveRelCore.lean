/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Book81BoundedQueryPSpaceCore
import PNP.Book81NPQueryAndPHInclusionCore
import PNP.Book81PositiveRelAndSharpnessTheorem

/-!
# Book (1981) Deterministic Positive Relativization (`P = PSPACE ↔ ∀ A, P(A) = PQUERY(A)`)

This module supplies the shared space-bounded simulation infrastructure and proves the full
bidirectional deterministic positive-relativization theorem of Ronald V. Book, *"Bounded query
machines: On `NP` and `PSPACE`"*, *Theoretical Computer Science* **15**(1):27–39 (July 1981),
`doi:10.1016/0304-3975(81)90061-x`:

```
  (∀ L, InP0 L ↔ InPSPACE0 L) ↔ (∀ A L, InP A L ↔ InDPBQ A L)
```

## Architecture

1. **Shared simulation primitives:** `checkMSpaceProg`, `SimCoreInv`, `simCommonInstrProg`,
   `simSpace` / `simSpace_dominates`, `simInitTailProg`, and `polyBound_polyUnaryTime`, reused by
   both the deterministic query-replay machine here and the nondeterministic transcript verifier in
   `PNP.BoundedQueryPSpaceBook81Atlas`.
2. **Oracle-free query-replay languages (`replayMachine`, `replayLang`):** for any deterministic
   polynomial-space `BQMachine` `M`, four oracle-free `InPSPACE0` languages (obtained via
   `InNPSPACE ⊆ InPSPACE` from relativized Savitch) answer prefix-indexed queries about `M`'s next
   oracle call (`hasQ`, `finalAns`, `qLen`, `qBit`) given a supplied prefix of prior oracle answers.
3. **Polynomial-time simulator (`pSimProg`, `book81_pquery_subset_p_of_p_eq_pspace`):** assuming
   `P = PSPACE`, four oracle-free polynomial-time deciders for `replayLang` (made query-free via
   `stripQueries`) are composed inside an `InP A` machine that reconstructs each oracle query
   bit-by-bit, queries `A`, and returns `M^A`'s final output in polynomial time.
4. **Flagship equivalence (`book81_P_eq_PSPACE_iff_all_oracle_P_eq_PQUERY`):** pairs the forward
   direction with the converse `book81_P_eq_PSPACE_of_all_oracle_P_eq_PQUERY` from
   `PNP.Book81PositiveRelAndSharpnessTheorem`.

## Scope

All complexity classes are defined over the concrete register machine `BQMachine` of
`PNP.Book81BoundedQueryPSpaceCore`; equivalence with multi-tape oracle Turing machines is not
proved here.
-/

set_option autoImplicit false

namespace PNP.Book81PositiveRelCore

open PNP.Book81BoundedQueryPSpaceCore
open PNP.Book81NPQueryAndPHInclusionCore
open PNP.Book81PositiveRelAndSharpnessTheorem


/-! ## Section 1: Shared Machine and Step-Simulation Primitives -/

/-- Check `regsSpace` of `M`'s registers `22 .. 22 + M.numRegs - 1` against unary bound in reg `1`,
storing `[true]` / `[false]` in reg `7` and clearing scratch regs `8, 9`. -/
def checkMSpaceProg (M : BQMachine) : SProg :=
  seqList [.instr (.copy 1 8), .instr (.clear 9), setBoolProg 7 true,
    checkSpaceLeLoop 22 M.numRegs 8 9 7, .instr (.clear 8)]

/-- `ValidDet` for `checkMSpaceProg`. -/
theorem validDet_checkMSpaceProg (M : BQMachine) : ValidDet (22 + M.numRegs) (checkMSpaceProg M) := by
  dsimp [checkMSpaceProg, seqList, ValidDet, Instr.regsBelow]
  exact ⟨⟨⟨by omega, by omega⟩, Or.inl rfl⟩, ⟨by omega, Or.inl rfl⟩, validDet_setBoolProg (by omega) true,
    validDet_checkSpaceLeLoop (by omega) (by omega) (by omega) (by omega), ⟨by omega, Or.inl rfl⟩⟩

/-- Exact `EvalSProg` specification of `checkMSpaceProg M`. -/
theorem evalSProg_checkMSpaceProg (A : Oracle) (M : BQMachine) (S : Nat) (ws : List Word) (regs : List Word)
    (hlen : regs.length = 22 + M.numRegs) (hwl : ws.length = M.numRegs)
    (h1 : getReg regs 1 = List.replicate S true)
    (hmatch : ∀ j, j < M.numRegs → getReg regs (22 + j) = ws.getD j []) :
    ∃ regs' t s, regs'.length = 22 + M.numRegs ∧
      getReg regs' 7 = [decide (regsSpace ws ≤ S)] ∧ getReg regs' 8 = [] ∧ getReg regs' 9 = [] ∧
      (∀ r, r ≠ 7 → r ≠ 8 → r ≠ 9 → getReg regs' r = getReg regs r) ∧
      regsSpace regs' ≤ regsSpace regs + 1 ∧ s ≤ 3 * regsSpace regs + 2 * S + 4 ∧
      EvalSProg A (checkMSpaceProg M) regs (.cont regs' t s []) := by
  let r1 := setReg regs 8 (List.replicate S true); let r2 := setReg r1 9 []; let r3 := setReg r2 7 [true]
  have hev1 : EvalSProg A (.instr (.copy 1 8)) regs (.cont r1 (S + 1) (max (regsSpace regs) (regsSpace r1)) []) := by
    simpa [execStraight, h1, r1] using EvalSProg.straight (A := A) (i := .copy 1 8) rfl regs
  have hev2 : EvalSProg A (.instr (.clear 9)) r1 (.cont r2 1 (max (regsSpace r1) (regsSpace r2)) []) := by
    simpa [execStraight, r2] using EvalSProg.straight (A := A) (i := .clear 9) rfl r1
  have hev3 := evalSProg_setBoolProg A 7 true r2 (by simp [r2, r1, hlen]; omega)
  have hsp1 : regsSpace r1 ≤ regsSpace regs + S := by
    simpa [r1] using regsSpace_setReg_le regs 8 (List.replicate S true)
  have hsp2 : regsSpace r2 ≤ regsSpace r1 := regsSpace_setReg_le_of_le r1 9 [] (by simp)
  have hsp3 : regsSpace r3 ≤ regsSpace r2 + 1 := by simpa [r3] using regsSpace_setReg_le r2 7 [true]
  have hsp3_0 : regsSpace (setReg r2 7 []) ≤ regsSpace r2 := regsSpace_setReg_le_of_le r2 7 [] (by simp)
  have hlen3 : r3.length = 22 + M.numRegs := by simp [r3, r2, r1, hlen]
  have hm3 : ∀ j, j < M.numRegs → getReg r3 (22 + j) = ws.getD j [] := fun j hj => by
    rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hmatch j hj]
  have h8_3 : getReg r3 8 = List.replicate S true := by
    rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega)]; exact getReg_setReg_self (by omega) _
  have h9_3 : getReg r3 9 = [] := by
    rw [getReg_setReg_ne (by omega)]; exact getReg_setReg_self (by simp [r1, hlen]; omega) _
  have h7_3 : getReg r3 7 = [true] := getReg_setReg_self (by simp [r2, r1, hlen]; omega) _
  obtain ⟨r4, t4, s4, hlen4, h9_4, -, h7_4, hoth4, hsp4, hs4, hev4⟩ :=
    evalSProg_checkSpaceLeLoop A 22 M.numRegs 8 9 7 r3 (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) ⟨by omega, by omega, by omega⟩ h9_3 true h7_3
  rw [sum_range_match_regsSpace hwl hm3, h8_3, List.length_replicate, Bool.true_and] at h7_4
  let r5 := setReg r4 8 []
  have hev5 : EvalSProg A (.instr (.clear 8)) r4 (.cont r5 1 (max (regsSpace r4) (regsSpace r5)) []) := by
    simpa [execStraight, r5] using EvalSProg.straight (A := A) (i := .clear 8) rfl r4
  have hsp5 : regsSpace r5 ≤ regsSpace regs + 1 := by
    apply regsSpace_le_of_pointwise_one (d := 7) (B := 1) (by simp [r5, hlen4, hlen3, hlen])
    · rw [getReg_setReg_ne (by omega), h7_4]; simp
    · intro r _ hr
      by_cases h8r : r = 8; · subst h8r; rw [getReg_setReg_self (by omega) []]; simp
      by_cases h9r : r = 9; · subst h9r; rw [getReg_setReg_ne (by omega), h9_4]; simp
      rw [getReg_setReg_ne (Ne.symm h8r), hoth4 r h8r h9r hr,
        getReg_setReg_ne (Ne.symm hr), getReg_setReg_ne (Ne.symm h9r), getReg_setReg_ne (Ne.symm h8r)]
  have hsp5_4 : regsSpace r5 ≤ regsSpace r4 := regsSpace_setReg_le_of_le r4 8 [] (by simp)
  refine ⟨r5, _, _, by simp [r5, hlen4, hlen3], by rw [getReg_setReg_ne (by omega), h7_4],
    getReg_setReg_self (by omega) [], by rw [getReg_setReg_ne (by omega), h9_4],
    fun r hr7 hr8 hr9 => by
      rw [getReg_setReg_ne (Ne.symm hr8), hoth4 r hr8 hr9 hr7, getReg_setReg_ne (Ne.symm hr7),
        getReg_setReg_ne (Ne.symm hr9), getReg_setReg_ne (Ne.symm hr8)],
    hsp5, ?_, by
      simpa [checkMSpaceProg, seqList] using hev1.seq_cont (hev2.seq_cont (hev3.seq_cont (hev4.seq_cont hev5)))⟩
  dsimp only [r3] at hsp3 hsp4 hs4 ⊢; repeat (first | apply max_le | omega)

/-- Shared register-layout core invariant for both the deterministic query-replay simulator and the
nondeterministic transcript-verification simulator: `reg 1 = 1^S`, `reg 2 = 1^(c.pc)`, scratch
registers `7 .. 21` are empty, and registers `22 .. 22 + M.numRegs - 1` hold `c.regs`. -/
structure SimCoreInv (M : BQMachine) (S : Nat) (c : Cfg) (regs : List Word) : Prop where
  hlen : regs.length = 22 + M.numRegs
  h1 : getReg regs 1 = List.replicate S true
  h2 : getReg regs 2 = List.replicate c.pc true
  hclr : ∀ k, 7 ≤ k → k < 22 → getReg regs k = []
  hmatch : ∀ j, j < M.numRegs → getReg regs (22 + j) = c.regs.getD j []
  hpc : c.pc ≤ M.code.length
  hclen : c.regs.length = M.numRegs
  hspace : c.space ≤ S

/-- Space bound for any register bank satisfying `SimCoreInv`: `regsSpace regs` is at most
`2 * S + M.code.length` plus the lengths of control registers `0, 3, 4, 5, 6`. -/
theorem SimCoreInv.space_le {M : BQMachine} {S : Nat} {c : Cfg} {regs : List Word}
    (h : SimCoreInv M S c regs) :
    regsSpace regs ≤ 2 * S + M.code.length +
      (getReg regs 0).length + (getReg regs 3).length + (getReg regs 4).length +
      (getReg regs 5).length + (getReg regs 6).length := by
  have hsum : regsSpace regs =
      ((List.range 22).map (fun j => (getReg regs j).length)).sum +
      ((List.range M.numRegs).map (fun j => (getReg regs (22 + j)).length)).sum := by
    have hsplit := List.take_append_drop 22 regs
    have h1 : regsSpace regs = regsSpace (regs.take 22) + regsSpace (regs.drop 22) := by
      conv_lhs => rw [← hsplit]
      simp [regsSpace]
    have h2 : regsSpace (regs.take 22) = ((List.range 22).map (fun j => (getReg regs j).length)).sum := by
      have hlen22 : (regs.take 22).length = 22 := by simp [h.hlen]
      have hg : ∀ (l : List Word), regsSpace l = ((List.range l.length).map (fun j => (l.getD j []).length)).sum := by
        intro l; induction l with
        | nil => simp [regsSpace]
        | cons hd tl ih =>
            rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.sum_cons, List.map_map]
            simp only [List.getD_cons_zero, regsSpace, List.map_cons, List.sum_cons]
            have heq : (List.range tl.length).map ((fun j => ((hd :: tl).getD j []).length) ∘ Nat.succ) =
                (List.range tl.length).map (fun j => (tl.getD j []).length) :=
              List.map_congr_left (fun _ _ => by simp)
            rw [heq, ← ih]; rfl
      rw [hg, hlen22]; congr 1; apply List.map_congr_left; intro j hj
      have hj' := List.mem_range.mp hj
      simp [getReg, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hj']
    have h3 : regsSpace (regs.drop 22) = ((List.range M.numRegs).map (fun j => (getReg regs (22 + j)).length)).sum := by
      have hlenD : (regs.drop 22).length = M.numRegs := by simp [h.hlen]
      have hmatchD : ∀ j, j < M.numRegs → getReg regs (22 + j) = (regs.drop 22).getD j [] := fun j hj => by
        simp [getReg, List.getD_eq_getElem?_getD, List.getElem?_drop]
      exact (sum_range_match_regsSpace hlenD hmatchD).symm
    omega
  rw [hsum, sum_range_match_regsSpace h.hclen h.hmatch]
  have h22 : ((List.range 22).map (fun j => (getReg regs j).length)).sum =
      (getReg regs 0).length + S + c.pc + (getReg regs 3).length +
      (getReg regs 4).length + (getReg regs 5).length + (getReg regs 6).length := by
    simp only [show List.range 22 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21] from rfl,
      List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      h.h1, h.h2, List.length_replicate,
      h.hclr 7 (by omega) (by omega), h.hclr 8 (by omega) (by omega), h.hclr 9 (by omega) (by omega),
      h.hclr 10 (by omega) (by omega), h.hclr 11 (by omega) (by omega), h.hclr 12 (by omega) (by omega),
      h.hclr 13 (by omega) (by omega), h.hclr 14 (by omega) (by omega), h.hclr 15 (by omega) (by omega),
      h.hclr 16 (by omega) (by omega), h.hclr 17 (by omega) (by omega), h.hclr 18 (by omega) (by omega),
      h.hclr 19 (by omega) (by omega), h.hclr 20 (by omega) (by omega), h.hclr 21 (by omega) (by omega),
      List.length_nil]; omega
  have hsp : regsSpace c.regs ≤ S := h.hspace; have hpc := h.hpc; omega

/-- Shared single-instruction step program for straight-line, `.jmp`, `.jz`, and `.jtrue`
instructions (leaving control registers `0, 3, 4, 5, 6` completely untouched). -/
def simCommonInstrProg (M : BQMachine) (pc : Nat) : Instr → SProg
  | .jmp tgt => constUnaryProg tgt 2
  | .jz r tgt => .ifEmpty (22 + r) (constUnaryProg tgt 2) (constUnaryProg (pc + 1) 2)
  | .jtrue r tgt => .ifHead (22 + r) (constUnaryProg tgt 2) (constUnaryProg (pc + 1) 2)
  | i => seqList [.instr (relocInstr 22 0 i), checkMSpaceProg M,
      .ifHead 7 (.seq (.instr (.clear 7)) (constUnaryProg (pc + 1) 2)) (.instr (.halt false))]

/-- `ValidDet` for `simCommonInstrProg` on any non-halt, non-query, non-nondet instruction. -/
theorem validDet_simCommonInstrProg {M : BQMachine} {pc : Nat} {i : Instr}
    (hrb : i.regsBelow M.numRegs) (hNotHalt : ∀ b, i ≠ .halt b)
    (hNotQ : ∀ q t, i ≠ .query q t) (hNotN : ∀ t, i ≠ .nondet t) :
    ValidDet (22 + M.numRegs) (simCommonInstrProg M pc i) := by
  cases i with
  | halt b => exact absurd rfl (hNotHalt b)
  | query q t => exact absurd rfl (hNotQ q t)
  | nondet t => exact absurd rfl (hNotN t)
  | jmp tgt => exact validDet_constUnaryProg (by omega)
  | jz r tgt =>
      exact ⟨by dsimp [Instr.regsBelow] at hrb; omega,
        validDet_constUnaryProg (by omega), validDet_constUnaryProg (by omega)⟩
  | jtrue r tgt =>
      exact ⟨by dsimp [Instr.regsBelow] at hrb; omega,
        validDet_constUnaryProg (by omega), validDet_constUnaryProg (by omega)⟩
  | _ =>
      refine ⟨⟨by dsimp [Instr.regsBelow, relocInstr] at hrb ⊢; omega, Or.inl rfl⟩,
        validDet_checkMSpaceProg M, by omega,
        ⟨⟨by show 7 < 22 + M.numRegs; omega, Or.inl rfl⟩, validDet_constUnaryProg (by omega)⟩,
        ⟨trivial, Or.inr ⟨false, rfl⟩⟩⟩

/-- Shared single-step semantics for straight-line, `.jmp`, `.jz`, and `.jtrue` instructions on
`r0 = setReg regs 2 []`, preserving every register `< 7` other than `2` (`0, 3, 4, 5, 6`). -/
theorem evalSProg_simCommonInstr {M : BQMachine} {S : Nat} {c : Cfg} {regs : List Word}
    (hCore : SimCoreInv M S c regs) {i : Instr} (hlt : c.pc < M.code.length)
    (hrb : i.regsBelow M.numRegs) (hjl : i.jumpsLe M.code.length)
    (hNotHalt : ∀ b, i ≠ .halt b) (hNotQ : ∀ q t, i ≠ .query q t) (hNotN : ∀ t, i ≠ .nondet t) :
    let r0 := setReg regs 2 []
    if isStraightLine i then
      let regsM' := (execStraight i c.regs).1
      if regsSpace regsM' ≤ S then
        ∃ r' t s, SimCoreInv M S ⟨c.pc + 1, regsM'⟩ r' ∧
          (∀ k < 7, k ≠ 2 → getReg r' k = getReg regs k) ∧
          s ≤ 12 * regsSpace regs + 6 * S + 2 * M.code.length + 20 ∧
          EvalSProg emptyOracle (simCommonInstrProg M c.pc i) r0 (.cont r' t s [])
      else
        ∃ t s, s ≤ 12 * regsSpace regs + 6 * S + 20 ∧
          EvalSProg emptyOracle (simCommonInstrProg M c.pc i) r0 (.halted false t s [])
    else
      let pc' := match i with
        | .jmp tgt => tgt
        | .jz r tgt => if (getReg c.regs r).isEmpty then tgt else c.pc + 1
        | .jtrue r tgt => match getReg c.regs r with | true :: _ => tgt | _ => c.pc + 1
        | _ => c.pc + 1
      ∃ r' t s, SimCoreInv M S ⟨pc', c.regs⟩ r' ∧
        (∀ k < 7, k ≠ 2 → getReg r' k = getReg regs k) ∧
        s ≤ regsSpace regs + M.code.length + 2 ∧
        EvalSProg emptyOracle (simCommonInstrProg M c.pc i) r0 (.cont r' t s []) := by
  intro r0
  have hlen0 : r0.length = 22 + M.numRegs := by simp [r0, hCore.hlen]
  have hsp0 : regsSpace r0 ≤ regsSpace regs := regsSpace_setReg_le_of_le regs 2 [] (by simp)
  have mkPC : ∀ (pc' : Nat), pc' ≤ M.code.length →
      SimCoreInv M S ⟨pc', c.regs⟩ (setReg r0 2 (List.replicate pc' true)) ∧
      (∀ k < 7, k ≠ 2 → getReg (setReg r0 2 (List.replicate pc' true)) k = getReg regs k) := fun pc' hpc' =>
    ⟨{ hlen := by simp [hlen0],
       h1 := by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hCore.h1],
       h2 := getReg_setReg_self (by omega) _,
       hclr := fun k hk1 hk2 => by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hCore.hclr k hk1 hk2],
       hmatch := fun j hj => by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hCore.hmatch j hj],
       hpc := hpc', hclen := hCore.hclen, hspace := hCore.hspace },
     fun k _ hk2 => by rw [getReg_setReg_ne (Ne.symm hk2), getReg_setReg_ne (Ne.symm hk2)]⟩
  by_cases hSL : isStraightLine i = true
  · simp only [hSL]
    have hprog : simCommonInstrProg M c.pc i = seqList [.instr (relocInstr 22 0 i), checkMSpaceProg M,
        .ifHead 7 (.seq (.instr (.clear 7)) (constUnaryProg (c.pc + 1) 2)) (.instr (.halt false))] := by
      cases i <;> simp [isStraightLine, simCommonInstrProg] at hSL ⊢
    rw [hprog]
    obtain ⟨r1, t1, s1, hlen1, hpres1, hm1, hsp1, hs1, hev1⟩ :=
      evalSProg_relocStraight (M := M) (A := emptyOracle) (c := c) (regs := r0) hSL hrb hlen0 hCore.hclen
        (fun j hj => by rw [getReg_setReg_ne (by omega), hCore.hmatch j hj])
    have hclen1 : (execStraight i c.regs).1.length = M.numRegs := by
      simpa [hCore.hclen] using execInstr_step1_regs_length (execInstr_eq_execStraight hSL emptyOracle c.pc c.regs)
    obtain ⟨r2, t2, s2, hlen2, h7_2, h8_2, h9_2, hoth2, hsp2, hs2, hev2⟩ :=
      evalSProg_checkMSpaceProg emptyOracle M S (execStraight i c.regs).1 r1 hlen1 hclen1
        (by rw [hpres1 1 (by omega), getReg_setReg_ne (by omega), hCore.h1]) hm1
    by_cases hfit : regsSpace (execStraight i c.regs).1 ≤ S
    · simp only [hfit, ↓reduceIte]; rw [decide_eq_true hfit] at h7_2
      let r3 := setReg r2 7 []
      have hev3 : EvalSProg emptyOracle (.instr (.clear 7)) r2 (.cont r3 1 (max (regsSpace r2) (regsSpace r3)) []) := by
        simpa [execStraight, r3] using EvalSProg.straight (A := emptyOracle) (i := .clear 7) rfl r2
      have hsp3 : regsSpace r3 ≤ regsSpace r2 := regsSpace_setReg_le_of_le r2 7 [] (by simp)
      obtain ⟨t4, s4, -, hs4, hev4⟩ := evalSProg_constUnaryProg emptyOracle (c.pc + 1) 2 r3 (by simp [r3, hlen2]; omega)
      let r4 := setReg r3 2 (List.replicate (c.pc + 1) true)
      have hsp4 : regsSpace r4 ≤ regsSpace r3 + (c.pc + 1) := by
        simpa [r4] using regsSpace_setReg_le r3 2 (List.replicate (c.pc + 1) true)
      have hoth4 : ∀ k < 22, k ≠ 2 → k ≠ 7 → k ≠ 8 → k ≠ 9 → getReg r4 k = getReg regs k :=
        fun k hk22 hk2 hk7 hk8 hk9 => by
          rw [getReg_setReg_ne (Ne.symm hk2), getReg_setReg_ne (Ne.symm hk7), hoth2 k hk7 hk8 hk9,
            hpres1 k hk22, getReg_setReg_ne (Ne.symm hk2)]
      refine ⟨r4, _, _,
        { hlen := by simp [r4, r3, hlen2],
          h1 := by rw [hoth4 1 (by omega) (by omega) (by omega) (by omega) (by omega), hCore.h1],
          h2 := getReg_setReg_self (by simp [r3, hlen2]; omega) _,
          hclr := fun k hk1 hk2 => by
            by_cases h7k : k =
                7; · subst h7k; rw [getReg_setReg_ne (by omega)]; exact getReg_setReg_self (by rw [hlen2]; omega) []
            by_cases h8k : k = 8; · subst h8k; rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), h8_2]
            by_cases h9k : k = 9; · subst h9k; rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), h9_2]
            rw [hoth4 k hk2 (by omega) h7k h8k h9k, hCore.hclr k hk1 hk2],
          hmatch := fun j hj => by
            rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
              hoth2 (22 + j) (by omega) (by omega) (by omega), hm1 j hj],
          hpc := hlt, hclen := hclen1, hspace := hfit },
        fun k hk7 hk2 => hoth4 k (by omega) hk2 (by omega) (by omega) (by omega), ?_,
        hev1.seq_cont (hev2.seq_cont (EvalSProg.ifHead_true_cont (pF :=
            .instr (.halt false)) h7_2 (hev3.seq_cont hev4)))⟩
      dsimp only [r4] at hsp4 ⊢; repeat apply max_le; all_goals omega
    · simp only [hfit, ↓reduceIte]; rw [decide_eq_false hfit] at h7_2
      refine ⟨_, _, ?_, hev1.seq_halt (hev2.seq_halt
        (EvalSProg.ifHead_false_halt (pT := .seq (.instr (.clear 7)) (constUnaryProg (c.pc + 1) 2))
          (by intro rr; rw [h7_2]; simp) (EvalSProg.halt emptyOracle false r2)))⟩
      repeat apply max_le; all_goals omega
  · simp only [hSL]
    cases i with
    | halt b => exact absurd rfl (hNotHalt b)
    | query q t => exact absurd rfl (hNotQ q t)
    | nondet t => exact absurd rfl (hNotN t)
    | jmp tgt =>
        dsimp only
        obtain ⟨t1, s1, -, hs1, hev1⟩ := evalSProg_constUnaryProg emptyOracle tgt 2 r0 (by omega)
        obtain ⟨hI', hO'⟩ := mkPC tgt hjl
        exact ⟨_, t1, s1, hI', hO', by dsimp [Instr.jumpsLe] at hjl; omega, hev1⟩
    | jz r tgt =>
        dsimp only
        have hr0 : getReg r0 (22 + r) = getReg c.regs r := by rw [getReg_setReg_ne (by omega), hCore.hmatch r hrb]; rfl
        cases hrz : getReg c.regs r with
        | nil =>
            simp only [List.isEmpty_nil, ↓reduceIte]
            obtain ⟨t1, s1, -, hs1, hev1⟩ := evalSProg_constUnaryProg emptyOracle tgt 2 r0 (by omega)
            obtain ⟨hI', hO'⟩ := mkPC tgt hjl
            have hsp' : regsSpace (setReg r0 2 (List.replicate tgt true)) ≤ regsSpace r0 + tgt := by
              simpa using regsSpace_setReg_le r0 2 (List.replicate tgt true)
            refine ⟨_, _, _, hI', hO', ?_,
              EvalSProg.ifEmpty_nil_cont (pNE := constUnaryProg (c.pc + 1) 2) (by rw [hr0, hrz]) hev1⟩
            dsimp [Instr.jumpsLe] at hjl; repeat apply max_le; all_goals omega
        | cons b bs =>
            simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨t1, s1, -, hs1, hev1⟩ := evalSProg_constUnaryProg emptyOracle (c.pc + 1) 2 r0 (by omega)
            obtain ⟨hI', hO'⟩ := mkPC (c.pc + 1) hlt
            have hsp' : regsSpace (setReg r0 2 (List.replicate (c.pc + 1) true)) ≤ regsSpace r0 + (c.pc + 1) := by
              simpa using regsSpace_setReg_le r0 2 (List.replicate (c.pc + 1) true)
            refine ⟨_, _, _, hI', hO', ?_,
              EvalSProg.ifEmpty_cons_cont (pE := constUnaryProg tgt 2) (by rw [hr0, hrz]; simp) hev1⟩
            repeat apply max_le; all_goals omega
    | jtrue r tgt =>
        dsimp only
        have hr0 : getReg r0 (22 + r) = getReg c.regs r := by rw [getReg_setReg_ne (by omega), hCore.hmatch r hrb]; rfl
        have doStep : ∀ (pc' : Nat), pc' ≤ M.code.length →
            (getReg c.regs r = true :: (getReg c.regs r).tail ∧ pc' = tgt) ∨
            ((∀ rr, getReg c.regs r ≠ true :: rr) ∧ pc' = c.pc + 1) →
            ∃ r' t s, SimCoreInv M S ⟨pc', c.regs⟩ r' ∧ (∀ k < 7, k ≠ 2 → getReg r' k = getReg regs k) ∧
              s ≤ regsSpace regs + M.code.length + 2 ∧
              EvalSProg emptyOracle (simCommonInstrProg M c.pc (.jtrue r tgt)) r0 (.cont r' t s []) :=
          fun pc' hpc' hbr => by
            obtain ⟨t1, s1, -, hs1, hev1⟩ := evalSProg_constUnaryProg emptyOracle pc' 2 r0 (by omega)
            obtain ⟨hI', hO'⟩ := mkPC pc' hpc'
            have hsp' : regsSpace (setReg r0 2 (List.replicate pc' true)) ≤ regsSpace r0 + pc' := by
              simpa using regsSpace_setReg_le r0 2 (List.replicate pc' true)
            rcases hbr with ⟨hT, rfl⟩ | ⟨hF, rfl⟩
            · refine ⟨_, _, _, hI', hO', ?_,
                EvalSProg.ifHead_true_cont (pF := constUnaryProg (c.pc + 1) 2) (by rw [hr0]; exact hT) hev1⟩
              repeat apply max_le; all_goals omega
            · refine ⟨_, _, _, hI', hO', ?_,
                EvalSProg.ifHead_false_cont (pT := constUnaryProg tgt 2) (by intro rr; rw [hr0]; exact hF rr) hev1⟩
              repeat apply max_le; all_goals omega
        cases hrz : getReg c.regs r with
        | nil => exact doStep (c.pc + 1) hlt (Or.inr ⟨fun rr => by rw [hrz]; simp, rfl⟩)
        | cons b bs =>
            cases b with
            | true => exact doStep tgt hjl (Or.inl ⟨by simp [hrz], rfl⟩)
            | false => exact doStep (c.pc + 1) hlt (Or.inr ⟨fun rr => by rw [hrz]; simp, rfl⟩)
    | _ => exact absurd rfl hSL

/-- Shared constant factor for the polynomial space bounds of `replayMachine` and `transcriptMachine`. -/
def simSpaceConst (M : BQMachine) (cS kS : Nat) : Nat :=
  40 * cS + (4 * kS + 6 + cS) * 2 ^ kS + 38 * M.code.length + 2 * cS + 120

/-- Shared polynomial space bound `simSpaceConst * (n + 1) ^ max kS 1`. -/
def simSpace (M : BQMachine) (cS kS n : Nat) : Nat := simSpaceConst M cS kS * (n + 1) ^ max kS 1

/-- `simSpace` dominates both prologue and step-body peak space bounds for replay and transcript machines. -/
theorem simSpace_dominates (M : BQMachine) (cS kS n : Nat) :
    let Smax := cS * (n + 1) ^ kS
    12 * Smax + (4 * kS + 6 + cS) * (n + 2) ^ kS + 10 * n + 2 * cS + 50 ≤ simSpace M cS kS n ∧
    16 * (2 * Smax + 2 * M.code.length + n + 1) + 2 * M.code.length + 20 ≤ simSpace M cS kS n := by
  dsimp only [simSpace, simSpaceConst]
  have hp1 : 1 ≤ (n + 1) ^ max kS 1 := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hpk : (n + 1) ^ kS ≤ (n + 1) ^ max kS 1 := Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
  have hpn : n ≤ (n + 1) ^ max kS 1 :=
    le_trans (by omega : n ≤ n + 1) (by simpa using Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right kS 1))
  have hp2 : (n + 2) ^ kS ≤ 2 ^ kS * (n + 1) ^ max kS 1 :=
    le_trans (Nat.pow_le_pow_left (by omega : n + 2 ≤ 2 * (n + 1)) kS)
      (by rw [Nat.mul_pow]; exact Nat.mul_le_mul_left _ hpk)
  have hm1 := Nat.mul_le_mul_left cS hpk
  have hm2 : (4 * kS + 6 + cS) * (n + 2) ^ kS ≤ (4 * kS + 6 + cS) * 2 ^ kS * (n + 1) ^ max kS 1 := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hp2
  have hm3 := Nat.le_mul_of_pos_right M.code.length hp1
  have hm4 := Nat.le_mul_of_pos_right cS hp1
  have hexp : (40 * cS + (4 * kS + 6 + cS) * 2 ^ kS + 38 * M.code.length + 2 * cS + 120) * (n + 1) ^ max kS 1 =
      40 * (cS * (n + 1) ^ max kS 1) + (4 * kS + 6 + cS) * 2 ^ kS * (n + 1) ^ max kS 1 +
      38 * (M.code.length * (n + 1) ^ max kS 1) + 2 * (cS * (n + 1) ^ max kS 1) +
      120 * (n + 1) ^ max kS 1 := by ring
  rw [hexp]; constructor <;> omega

/-- Shared prologue tail: compute `S = cS * (|reg 14| + 1)^kS` into reg `1`, copy reg `14` into `M`'s
register `0` (reg `22`), clear reg `14`, and verify `|x| ≤ S` via `checkMSpaceProg M`. -/
def simInitTailProg (M : BQMachine) (cS kS : Nat) : SProg :=
  seqList [polyUnaryProg cS kS 14 1 8 9 10 11, .instr (.copy 14 22), .instr (.clear 14),
    checkMSpaceProg M, .ifHead 7 (.instr (.clear 7)) (.instr (.halt false))]

/-- `ValidDet` for `simInitTailProg`. -/
theorem validDet_simInitTailProg {M : BQMachine} (hwf : M.WellFormed) (cS kS : Nat) :
    ValidDet (22 + M.numRegs) (simInitTailProg M cS kS) := by
  have h1 : 1 ≤ M.numRegs := hwf.1
  exact ⟨validDet_polyUnaryProg (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    ⟨by dsimp [Instr.regsBelow]; omega, Or.inl rfl⟩, ⟨by show 14 < 22 + M.numRegs; omega, Or.inl rfl⟩,
    validDet_checkMSpaceProg M, ⟨by omega, ⟨by show 7 < 22 + M.numRegs; omega, Or.inl rfl⟩,
      ⟨trivial, Or.inr ⟨false, rfl⟩⟩⟩⟩

/-- Shared specification of `simInitTailProg`: builds `SimCoreInv M S (M.initCfg x)` when `|x| ≤ S`
(preserving registers `0, 3, 4, 5, 6`), and halts `false` otherwise. -/
theorem evalSProg_simInitTailProg {M : BQMachine} (hwf : M.WellFormed) (cS kS uLen : Nat)
    {x : Word} {r0 : List Word} (hxU : x.length ≤ uLen) (hlen0 : r0.length = 22 + M.numRegs)
    (h14 : getReg r0 14 = x) (hsp0 : regsSpace r0 ≤ uLen) (h2_0 : getReg r0 2 = [])
    (hclr0 : ∀ k, 7 ≤ k → k ≠ 14 → getReg r0 k = []) :
    let S := cS * (x.length + 1) ^ kS
    let S_tail := 12 * (cS * (uLen + 1) ^ kS) + (4 * kS + 6 + cS) * (uLen + 2) ^ kS + 8 * uLen + 2 * cS + 40
    if x.length ≤ S then
      ∃ regs t s, SimCoreInv M S (M.initCfg x) regs ∧
        (∀ k < 7, k ≠ 1 → k ≠ 2 → getReg regs k = getReg r0 k) ∧ s ≤ S_tail ∧
        EvalSProg emptyOracle (simInitTailProg M cS kS) r0 (.cont regs t s [])
    else
      ∃ t s, s ≤ S_tail ∧ EvalSProg emptyOracle (simInitTailProg M cS kS) r0 (.halted false t s []) := by
  intro S S_tail; have h1M : 1 ≤ M.numRegs := hwf.1
  have hSle : S ≤ cS * (uLen + 1) ^ kS := Nat.mul_le_mul_left cS (Nat.pow_le_pow_left (by omega) kS)
  obtain ⟨r1, t1, s1, hlen1, h1_1, h8_1, h9_1, h10_1, h11_1, hoth1, -, -, hs1, hev1⟩ :=
    evalSProg_polyUnaryProg emptyOracle cS kS 14 1 8 9 10 11 r0 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [h14] at h1_1 hs1
  have hsp1 : regsSpace r1 ≤ uLen + S := by
    have hle := regsSpace_le_of_pointwise_one (r1 := r1) (r2 := r0) (d := 1) (B := S) hlen1
      (by rw [h1_1, List.length_replicate]; omega) (fun i _ hi => by
        by_cases h8 : i = 8; · subst h8; rw [h8_1]; simp
        by_cases h9 : i = 9; · subst h9; rw [h9_1]; simp
        by_cases h10 : i = 10; · subst h10; rw [h10_1]; simp
        by_cases h11 : i = 11; · subst h11; rw [h11_1]; simp
        rw [hoth1 i hi h8 h9 h10 h11])
    omega
  have hs1' : s1 ≤ uLen + (4 * kS + 6 + cS) * (uLen + 2) ^ kS + 2 * uLen + 2 * cS + 10 := by
    have := Nat.mul_le_mul_left (4 * kS + 6 + cS) (Nat.pow_le_pow_left (show x.length + 2 ≤ uLen + 2 by omega) kS)
    omega
  have h14_1 : getReg r1 14 = x := by rw [hoth1 14 (by omega) (by omega) (by omega) (by omega) (by omega), h14]
  let r2 := setReg r1 22 x; let r3 := setReg r2 14 []
  have hev2 : EvalSProg emptyOracle (.instr (.copy 14 22)) r1 (.cont r2 (x.length +
      1) (max (regsSpace r1) (regsSpace r2)) []) := by
    simpa [execStraight, h14_1, r2] using EvalSProg.straight (A := emptyOracle) (i := .copy 14 22) rfl r1
  have hev3 : EvalSProg emptyOracle (.instr (.clear 14)) r2 (.cont r3 1 (max (regsSpace r2) (regsSpace r3)) []) := by
    simpa [execStraight, r3] using EvalSProg.straight (A := emptyOracle) (i := .clear 14) rfl r2
  have hsp2 : regsSpace r2 ≤ uLen + S + x.length := le_trans (regsSpace_setReg_le r1 22 x) (by omega)
  have hsp3 : regsSpace r3 ≤ regsSpace r2 := regsSpace_setReg_le_of_le r2 14 [] (by simp)
  have hlen3 : r3.length = 22 + M.numRegs := by simp [r3, r2, hlen1, hlen0]
  have h1_3 : getReg r3 1 = List.replicate S true := by
    rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), h1_1]
  have hm3 : ∀ j < M.numRegs, getReg r3 (22 + j) = (initRegs M.numRegs x).getD j [] := fun j hj => by
    cases j with
    | zero =>
        rw [Nat.add_zero, getReg_setReg_ne (by omega), getReg_setReg_self (by rw [hlen1, hlen0]; omega)]
        exact (getReg_initRegs_zero h1M x).symm
    | succ j' =>
        rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
          hoth1 _ (by omega) (by omega) (by omega) (by omega) (by omega), hclr0 _ (by omega) (by omega)]
        exact (getReg_initRegs_succ M.numRegs x j').symm
  obtain ⟨r4, t4, s4, hlen4, h7_4, h8_4, h9_4, hoth4, hsp4, hs4, hev4⟩ :=
    evalSProg_checkMSpaceProg emptyOracle M S (initRegs M.numRegs x) r3 hlen3 (initRegs_length _ _) h1_3 hm3
  rw [regsSpace_initRegs_eq h1M x] at h7_4
  by_cases hfit : x.length ≤ S
  · simp only [hfit, ↓reduceIte]; rw [decide_eq_true hfit] at h7_4
    let r5 := setReg r4 7 []
    have hev5 : EvalSProg emptyOracle (.instr (.clear 7)) r4 (.cont r5 1 (max (regsSpace r4) (regsSpace r5)) []) := by
      simpa [execStraight, r5] using EvalSProg.straight (A := emptyOracle) (i := .clear 7) rfl r4
    have hsp5 : regsSpace r5 ≤ regsSpace r4 := regsSpace_setReg_le_of_le r4 7 [] (by simp)
    have hget5 : ∀ k, k ≠ 1 → k ≠ 7 → k ≠ 8 → k ≠ 9 → k ≠ 10 → k ≠ 11 → k ≠ 14 → k ≠ 22 →
        getReg r5 k = getReg r0 k := fun k h1 h7 h8 h9 h10 h11 h14' h22 => by
      rw [getReg_setReg_ne (Ne.symm h7), hoth4 k h7 h8 h9, getReg_setReg_ne (Ne.symm h14'),
        getReg_setReg_ne (Ne.symm h22), hoth1 k h1 h8 h9 h10 h11]
    have hCore : SimCoreInv M S (M.initCfg x) r5 :=
      ⟨by simp [r5, hlen4], by rw [getReg_setReg_ne (by omega), hoth4 1 (by omega) (by omega) (by omega), h1_3],
       by
         rw [hget5 2 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), h2_0]
         rfl,
       fun k hk1 hk2 => by
         by_cases h7k : k = 7; · subst h7k; exact getReg_setReg_self (by rw [hlen4]; omega) []
         by_cases h8k : k = 8; · subst h8k; rw [getReg_setReg_ne (by omega), h8_4]
         by_cases h9k : k = 9; · subst h9k; rw [getReg_setReg_ne (by omega), h9_4]
         by_cases h14k : k = 14
         · subst h14k; rw [getReg_setReg_ne (by omega), hoth4 14 (by omega) (by omega) (by omega)]
           exact getReg_setReg_self (by simp [r2, hlen1, hlen0]; omega) []
         by_cases h10k : k = 10
         · subst h10k; rw [getReg_setReg_ne (by omega), hoth4 10 (by omega) (by omega) (by omega),
             getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), h10_1]
         by_cases h11k : k = 11
         · subst h11k; rw [getReg_setReg_ne (by omega), hoth4 11 (by omega) (by omega) (by omega),
             getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), h11_1]
         rw [hget5 k (by omega) h7k h8k h9k h10k h11k h14k (by omega), hclr0 k hk1 h14k],
       fun j hj => by rw [getReg_setReg_ne (by omega), hoth4 (22 + j) (by omega) (by omega) (by omega), hm3 j hj]; rfl,
       Nat.zero_le _, initRegs_length _ _,
       by simpa [BQMachine.initCfg, Cfg.space, regsSpace_initRegs_eq h1M x] using hfit⟩
    refine ⟨r5, _, _, hCore,
        fun k hk7 hk1 hk2 => hget5 k hk1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
      ?_, hev1.seq_cont (hev2.seq_cont (hev3.seq_cont (hev4.seq_cont (EvalSProg.ifHead_true_cont (pF :=
          .instr (.halt false)) h7_4 hev5))))⟩
    dsimp only [S_tail]; repeat apply max_le; all_goals omega
  · simp only [hfit, ↓reduceIte]; rw [decide_eq_false hfit] at h7_4
    refine ⟨_, _, ?_, hev1.seq_halt (hev2.seq_halt (hev3.seq_halt (hev4.seq_halt
      (EvalSProg.ifHead_false_halt (pT :=
          .instr (.clear 7)) (by intro rr; rw [h7_4]; simp) (EvalSProg.halt emptyOracle false r4)))))⟩
    dsimp only [S_tail]; repeat apply max_le; all_goals omega

/-- Shared polynomial-time bound for `polyUnaryProg c k` evaluation. -/
theorem polyBound_polyUnaryTime (c k : Nat) :
    PolyBound (fun n => (k + 1) * (16 * (n + 2) ^ (k + 1) + 16) + 8 * (c + 1) * ((n + 1) ^ k + 1) + n + c + 14) := by
  have hPow2 : PolyBound (fun n => (n + 2) ^ (k + 1)) :=
    ⟨2 ^ (k + 1), k + 1, fun n => le_trans (Nat.pow_le_pow_left (by omega : n + 2 ≤ 2 * (n + 1)) _)
      (by rw [Nat.mul_pow])⟩
  exact polyBound_add (polyBound_add (polyBound_add (polyBound_add
    (polyBound_mul (polyBound_const (k +
        1)) (polyBound_add (polyBound_mul (polyBound_const 16) hPow2) (polyBound_const 16)))
    (polyBound_mul (polyBound_const (8 * (c + 1))) (polyBound_add ⟨1, k, fun _ => by simp⟩ (polyBound_const 1))))
    polyBound_id) (polyBound_const c)) (polyBound_const 14)

/-- Pointwise zero-space lemma for `List.replicate n []`. -/
theorem regsSpace_replicate_nil (n : Nat) : regsSpace (List.replicate n ([] : Word)) = 0 := by
  induction n with | zero => rfl | succ n _ => simp [List.replicate_succ, regsSpace]


/-! ## Section 2: Deterministic Positive Relativization (`P = PSPACE ↔ ∀ A, P(A) = PQUERY(A)`) -/

/-- Query-inspection tail when `ans` runs out at `.query qReg tgt`: mode `0` checks existence (`true`),
mode `1` returns `false`, mode `2` checks `|idx| < |q|`, mode `3` checks `q[|idx|]? = some true`. -/
def replayQueryCheckProg (mode : Fin 4) (qReg : Nat) : SProg :=
  match mode.val with
  | 0 => .instr (.halt true)
  | 1 => .instr (.halt false)
  | 2 => seqList [.whileNonEmpty 5 (.seq (.instr (.drop 5)) (.instr (.drop (22 + qReg)))),
      .ifEmpty (22 + qReg) (.instr (.halt false)) (.instr (.halt true))]
  | _ => seqList [.whileNonEmpty 5 (.seq (.instr (.drop 5)) (.instr (.drop (22 + qReg)))),
      .ifHead (22 + qReg) (.instr (.halt true)) (.instr (.halt false))]

/-- `ValidDet` for `replayQueryCheckProg`. -/
theorem validDet_replayQueryCheckProg {M : BQMachine} (mode : Fin 4) {qReg : Nat} (hq : qReg < M.numRegs) :
    ValidDet (22 + M.numRegs) (replayQueryCheckProg mode qReg) := by
  rcases mode with ⟨v, hv⟩
  match v with
  | 0 => exact ⟨trivial, Or.inr ⟨true, rfl⟩⟩
  | 1 => exact ⟨trivial, Or.inr ⟨false, rfl⟩⟩
  | 2 => exact ⟨⟨by omega, ⟨by show 5 < 22 + M.numRegs; omega, Or.inl rfl⟩,
      ⟨by show 22 + qReg < 22 + M.numRegs; omega, Or.inl rfl⟩⟩, by omega,
      ⟨trivial, Or.inr ⟨false, rfl⟩⟩, ⟨trivial, Or.inr ⟨true, rfl⟩⟩⟩
  | 3 => exact ⟨⟨by omega, ⟨by show 5 < 22 + M.numRegs; omega, Or.inl rfl⟩,
      ⟨by show 22 + qReg < 22 + M.numRegs; omega, Or.inl rfl⟩⟩, by omega,
      ⟨trivial, Or.inr ⟨true, rfl⟩⟩, ⟨trivial, Or.inr ⟨false, rfl⟩⟩⟩

/-- Drop `|idx|` bits simultaneously from register `5` and register `dst`. -/
theorem evalSProg_dropBothLoop (A : Oracle) (dst : Nat) (regs : List Word)
    (h5 : 5 < regs.length) (hd : dst < regs.length) (hne : 5 ≠ dst) :
    ∃ regs' t s, regs'.length = regs.length ∧ getReg regs' 5 = [] ∧
      getReg regs' dst = (getReg regs dst).drop (getReg regs 5).length ∧
      regsSpace regs' ≤ regsSpace regs ∧ s ≤ regsSpace regs ∧
      EvalSProg A (.whileNonEmpty 5 (.seq (.instr (.drop 5)) (.instr (.drop dst)))) regs (.cont regs' t s []) := by
  generalize hw : getReg regs 5 = w
  induction w generalizing regs with
  | nil => exact ⟨regs, 1, regsSpace regs, rfl, hw, by simp, le_rfl, le_rfl, EvalSProg.whileNonEmpty_nil hw⟩
  | cons b bs ih =>
      let r1 := setReg regs 5 bs; let r2 := setReg r1 dst (getReg regs dst).tail
      have h1 : EvalSProg A (.instr (.drop 5)) regs (.cont r1 1 (max (regsSpace regs) (regsSpace r1)) []) := by
        simpa [execStraight, hw, r1] using EvalSProg.straight (A := A) (i := .drop 5) rfl regs
      have hg : getReg r1 dst = getReg regs dst := getReg_setReg_ne hne _
      have h2 : EvalSProg A (.instr (.drop dst)) r1 (.cont r2 1 (max (regsSpace r1) (regsSpace r2)) []) := by
        simpa [execStraight, hg, r2] using EvalSProg.straight (A := A) (i := .drop dst) rfl r1
      have hsp1 : regsSpace r1 ≤ regsSpace regs := regsSpace_setReg_le_of_le regs 5 bs (by rw [hw]; simp)
      have hsp2 : regsSpace r2 ≤ regsSpace r1 := regsSpace_setReg_le_of_le r1 dst _ (by rw [hg]; simp)
      obtain ⟨r', t', s', hlen', h5', hd', hsp', hs', hev'⟩ := ih r2 (by simp [r2, r1, h5]) (by simp [r2, r1, hd])
        (by rw [getReg_setReg_ne (Ne.symm hne)]; exact getReg_setReg_self h5 _)
      have hdg : getReg r2 dst = (getReg regs dst).tail := getReg_setReg_self (by simp [r1, hd]) _
      refine ⟨r', _, _, by simp [hlen', r2, r1], h5', ?_, by omega, ?_,
        EvalSProg.whileNonEmpty_step (by rw [hw]; simp) (h1.seq_cont h2) hev'⟩
      · rw [hd', hdg, List.length_cons]; cases getReg regs dst <;> simp
      · repeat (first | apply max_le | omega)

/-- Expected Boolean answer of `replayQueryCheckProg mode` on query word `q` and index `idx`. -/
def replayQueryAnswer (mode : Fin 4) (q idx : Word) : Bool :=
  match mode.val with
  | 0 => true
  | 1 => false
  | 2 => decide (idx.length < q.length)
  | _ => decide (q[idx.length]? = some true)

/-- Exact `EvalSProg` specification of `replayQueryCheckProg mode qReg`. -/
theorem evalSProg_replayQueryCheckProg (A : Oracle) (M : BQMachine) (mode : Fin 4) (qReg : Nat)
    (regs : List Word) (hlen : regs.length = 22 + M.numRegs) (hq : qReg < M.numRegs) :
    ∃ t s, s ≤ regsSpace regs ∧
      EvalSProg A (replayQueryCheckProg mode qReg) regs
        (.halted (replayQueryAnswer mode (getReg regs (22 + qReg)) (getReg regs 5)) t s []) := by
  rcases mode with ⟨v, hv⟩
  match v with
  | 0 => exact ⟨1, regsSpace regs, le_rfl, EvalSProg.halt A true regs⟩
  | 1 => exact ⟨1, regsSpace regs, le_rfl, EvalSProg.halt A false regs⟩
  | 2 =>
      obtain ⟨r', t', s', -, -, hdrop, hsp', hs', hev⟩ :=
        evalSProg_dropBothLoop A (22 + qReg) regs (by omega) (by omega) (by omega)
      cases hq' : (getReg regs (22 + qReg)).drop (getReg regs 5).length with
      | nil =>
          have hge := List.drop_eq_nil_iff.mp hq'
          refine ⟨t' + 2, max s' (max (regsSpace r') (regsSpace r')), max_le hs' (max_le hsp' hsp'), ?_⟩
          dsimp only [replayQueryCheckProg, replayQueryAnswer, seqList]; rw [decide_eq_false (by omega)]
          exact hev.seq_halt (EvalSProg.ifEmpty_nil_halt (pNE := .instr (.halt true))
            (by rw [hdrop, hq']) (EvalSProg.halt A false r'))
      | cons b bs =>
          have hlt : (getReg regs 5).length < (getReg regs (22 + qReg)).length := by
            by_contra h; push Not at h; rw [List.drop_eq_nil_of_le h] at hq'; cases hq'
          refine ⟨t' + 2, max s' (max (regsSpace r') (regsSpace r')), max_le hs' (max_le hsp' hsp'), ?_⟩
          dsimp only [replayQueryCheckProg, replayQueryAnswer, seqList]; rw [decide_eq_true hlt]
          exact hev.seq_halt (EvalSProg.ifEmpty_cons_halt (pE := .instr (.halt false))
            (by rw [hdrop, hq']; simp) (EvalSProg.halt A true r'))
  | 3 =>
      obtain ⟨r', t', s', -, -, hdrop, hsp', hs', hev⟩ :=
        evalSProg_dropBothLoop A (22 + qReg) regs (by omega) (by omega) (by omega)
      cases hq' : (getReg regs (22 + qReg)).drop (getReg regs 5).length with
      | nil =>
          have hget : (getReg regs (22 + qReg))[(getReg regs 5).length]? = none :=
            List.getElem?_eq_none (List.drop_eq_nil_iff.mp hq')
          refine ⟨t' + 2, max s' (max (regsSpace r') (regsSpace r')), max_le hs' (max_le hsp' hsp'), ?_⟩
          dsimp only [replayQueryCheckProg, replayQueryAnswer, seqList]; rw [hget]
          exact hev.seq_halt (EvalSProg.ifHead_false_halt (pT := .instr (.halt true))
            (by intro r; rw [hdrop, hq']; simp) (EvalSProg.halt A false r'))
      | cons b bs =>
          have hhead : (getReg regs (22 + qReg))[(getReg regs 5).length]? = some b := by
            have := List.getElem?_drop (xs := getReg regs (22 + qReg)) (i := (getReg regs 5).length) (j := 0)
            rw [Nat.add_zero, hq'] at this; exact this.symm
          cases b with
          | true =>
              refine ⟨t' + 2, max s' (max (regsSpace r') (regsSpace r')), max_le hs' (max_le hsp' hsp'), ?_⟩
              dsimp only [replayQueryCheckProg, replayQueryAnswer, seqList]; rw [hhead]
              exact hev.seq_halt (EvalSProg.ifHead_true_halt (pF := .instr (.halt false))
                (by rw [hdrop, hq']) (EvalSProg.halt A true r'))
          | false =>
              refine ⟨t' + 2, max s' (max (regsSpace r') (regsSpace r')), max_le hs' (max_le hsp' hsp'), ?_⟩
              dsimp only [replayQueryCheckProg, replayQueryAnswer, seqList]; rw [hhead]
              exact hev.seq_halt (EvalSProg.ifHead_false_halt (pT := .instr (.halt true))
                (by intro r; rw [hdrop, hq']; simp) (EvalSProg.halt A false r'))

/-- Single-instruction step of the deterministic replay simulator at `pc`. -/
def replayStepAtPC (M : BQMachine) (mode : Fin 4) (pc : Nat) : SProg :=
  match M.code[pc]? with
  | none | some (.nondet _) => .instr (.halt false)
  | some (.halt b) => .instr (.halt (if mode.val == 1 then b else false))
  | some (.query qReg tgt) =>
      .ifEmpty 3 (replayQueryCheckProg mode qReg)
        (.ifHead 3 (.seq (.instr (.drop 3)) (constUnaryProg tgt 2))
          (.seq (.instr (.drop 3)) (constUnaryProg (pc + 1) 2)))
  | some i => simCommonInstrProg M pc i

/-- `ValidDet` for `replayStepAtPC`. -/
theorem validDet_replayStepAtPC {M : BQMachine} (hwf : M.WellFormed) (mode : Fin 4) (pc : Nat) :
    ValidDet (22 + M.numRegs) (replayStepAtPC M mode pc) := by
  unfold replayStepAtPC
  cases hi : M.code[pc]? with
  | none => exact ⟨trivial, Or.inr ⟨false, rfl⟩⟩
  | some i =>
      have hrb := hwf.2.1 i (List.mem_of_getElem? hi)
      cases i with
      | halt b => exact ⟨trivial, Or.inr ⟨_, rfl⟩⟩
      | nondet _ => exact ⟨trivial, Or.inr ⟨false, rfl⟩⟩
      | query qReg tgt =>
          exact ⟨by omega, validDet_replayQueryCheckProg mode hrb, by omega,
            ⟨⟨by show 3 < 22 + M.numRegs; omega, Or.inl rfl⟩, validDet_constUnaryProg (by omega)⟩,
            ⟨⟨by show 3 < 22 + M.numRegs; omega, Or.inl rfl⟩, validDet_constUnaryProg (by omega)⟩⟩
      | _ => exact validDet_simCommonInstrProg hrb (by simp) (by simp) (by simp)

/-- Step-dispatch body of `replayMachine`. -/
def replayStepBody (M : BQMachine) (mode : Fin 4) : SProg :=
  dispatchPCGo 2 (replayStepAtPC M mode) (.instr (.halt false)) 0 M.code.length

/-- `ValidDet` for `replayStepBody`. -/
theorem validDet_replayStepBody {M : BQMachine} (hwf : M.WellFormed) (mode : Fin 4) :
    ValidDet (22 + M.numRegs) (replayStepBody M mode) :=
  validDet_dispatchPCGo (onBad := .instr (.halt false)) (by omega) ⟨trivial, Or.inr ⟨false, rfl⟩⟩
    0 M.code.length (fun k _ _ => validDet_replayStepAtPC hwf mode k)

/-- Prologue of `replayMachine`: unpack `u = pairWord (pairWord x ans) idx`, compute `1^S`,
load `x` into `M`'s reg `0`, and verify `|x| ≤ S`. -/
def replayPrologue (M : BQMachine) (cS kS : Nat) : SProg :=
  seqList [
    .instr (.unpair 0 10 5 7), .ifHead 7 .skip (.instr (.halt false)),
    .instr (.unpair 10 14 3 7), .ifHead 7 .skip (.instr (.halt false)),
    .instr (.clear 0), .instr (.clear 10), .instr (.clear 7),
    simInitTailProg M cS kS]

/-- `ValidDet` for `replayPrologue`. -/
theorem validDet_replayPrologue {M : BQMachine} (hwf : M.WellFormed) (cS kS : Nat) :
    ValidDet (22 + M.numRegs) (replayPrologue M cS kS) :=
  ⟨⟨by dsimp [Instr.regsBelow]; omega, Or.inl rfl⟩, ⟨by omega, trivial, ⟨trivial, Or.inr ⟨false, rfl⟩⟩⟩,
   ⟨by dsimp [Instr.regsBelow]; omega, Or.inl rfl⟩, ⟨by omega, trivial, ⟨trivial, Or.inr ⟨false, rfl⟩⟩⟩,
   ⟨by show 0 < 22 + M.numRegs; omega, Or.inl rfl⟩, ⟨by show 10 < 22 + M.numRegs; omega, Or.inl rfl⟩,
   ⟨by show 7 < 22 + M.numRegs; omega, Or.inl rfl⟩, validDet_simInitTailProg hwf cS kS⟩

/-- Start offset of the step loop inside `replayMachine`. -/
def replayLoopOff (M : BQMachine) (cS kS : Nat) : Nat := (compile 0 (replayPrologue M cS kS)).length

/-- End offset (where `.jmp replayLoopOff` sits) inside `replayMachine`. -/
def replayTailOff (M : BQMachine) (cS kS : Nat) (mode : Fin 4) : Nat :=
  replayLoopOff M cS kS + (compile (replayLoopOff M cS kS) (replayStepBody M mode)).length

/-- Concrete deterministic oracle-free `BQMachine` for Book's query-replay languages. -/
def replayMachine (M : BQMachine) (cS kS : Nat) (mode : Fin 4) : BQMachine :=
  let off := replayLoopOff M cS kS
  ⟨22 + M.numRegs, compile 0 (replayPrologue M cS kS) ++ compile off (replayStepBody M mode) ++ [.jmp off]⟩

/-- `replayMachine` is well-formed whenever `M` is well-formed. -/
theorem replayMachine_wellFormed {M : BQMachine} (hwf : M.WellFormed) (cS kS : Nat) (mode : Fin 4) :
    (replayMachine M cS kS mode).WellFormed := by
  have hVp := compile_wellScoped (22 + M.numRegs) 0 _ (validDet_wellScoped (validDet_replayPrologue hwf cS kS))
  have hVb := compile_wellScoped (22 + M.numRegs) (replayLoopOff M cS kS) _
    (validDet_wellScoped (validDet_replayStepBody hwf mode))
  have hlen : (replayMachine M cS kS mode).code.length = replayTailOff M cS kS mode + 1 := by
    simp [replayMachine, replayTailOff, replayLoopOff]; omega
  refine ⟨by dsimp [replayMachine]; omega, ?_, ?_⟩
  · intro i hi; simp only [replayMachine, List.mem_append, List.mem_singleton] at hi
    rcases hi with (hp | hb) | rfl
    · exact hVp.1 i hp
    · exact hVb.1 i hb
    · trivial
  · intro i hi; rw [hlen]; simp only [replayMachine, List.mem_append, List.mem_singleton] at hi
    rcases hi with (hp | hb) | rfl
    · exact Instr.jumpsLe_mono (by dsimp [replayTailOff, replayLoopOff]; omega) (hVp.2 i hp)
    · exact Instr.jumpsLe_mono (by dsimp [replayTailOff]; omega) (hVb.2 i hb)
    · dsimp [Instr.jumpsLe, replayTailOff, replayLoopOff]; omega

/-- Loop invariant for `replayMachine` at configuration `c`, remaining answers `ans`, and index `idx`. -/
structure ReplayInv (M : BQMachine) (S : Nat) (c : Cfg) (ans idx : Word) (regs : List Word) : Prop where
  core : SimCoreInv M S c regs
  h0 : getReg regs 0 = []
  h3 : getReg regs 3 = ans
  h4 : getReg regs 4 = []
  h5 : getReg regs 5 = idx
  h6 : getReg regs 6 = []

/-- Space upper bound implied by `ReplayInv`. -/
theorem ReplayInv.space_le {M : BQMachine} {S : Nat} {c : Cfg} {ans idx : Word} {regs : List Word}
    (h : ReplayInv M S c ans idx regs) : regsSpace regs ≤ 2 * S + M.code.length + ans.length + idx.length := by
  have hc := h.core.space_le; rw [h.h0, h.h3, h.h4, h.h5, h.h6] at hc; simp only [List.length_nil] at hc; omega

/-- Single-step specification of `replayMachine` on `(c, ans, idx)`. -/
def replayNext (M : BQMachine) (mode : Fin 4) (S : Nat) (c : Cfg) (ans idx : Word) : Sum Bool (Cfg × Word) :=
  match M.code[c.pc]? with
  | none | some (.nondet _) => .inl false
  | some (.halt b) => .inl (if mode.val == 1 then b else false)
  | some (.jmp tgt) => .inr (⟨tgt, c.regs⟩, ans)
  | some (.jz r tgt) => .inr (⟨if (getReg c.regs r).isEmpty then tgt else c.pc + 1, c.regs⟩, ans)
  | some (.jtrue r tgt) => .inr (⟨match getReg c.regs r with | true :: _ => tgt | _ => c.pc + 1, c.regs⟩, ans)
  | some (.query qReg tgt) =>
      match ans with
      | [] => .inl (replayQueryAnswer mode (getReg c.regs qReg) idx)
      | b :: rest => .inr (⟨if b then tgt else c.pc + 1, c.regs⟩, rest)
  | some i =>
      let regs' := (execStraight i c.regs).1
      if regsSpace regs' ≤ S then .inr (⟨c.pc + 1, regs'⟩, ans) else .inl false

/-- Exact one-step specification of `replayStepBody M mode` on any `ReplayInv` state. -/
theorem evalSProg_replayStepBody_spec {M : BQMachine} (hwf : M.WellFormed) (mode : Fin 4)
    {S : Nat} {c : Cfg} {ans idx : Word} {regs : List Word} (hInv : ReplayInv M S c ans idx regs) :
    let B := 2 * S + M.code.length + ans.length + idx.length
    match replayNext M mode S c ans idx with
    | .inl b => ∃ t s, s ≤ 16 * B + 2 * M.code.length + 20 ∧
        EvalSProg emptyOracle (replayStepBody M mode) regs (.halted b t s [])
    | .inr (c', ans') => ∃ regs' t s, ReplayInv M S c' ans' idx regs' ∧ ans'.length ≤ ans.length ∧
        s ≤ 16 * B + 2 * M.code.length + 20 ∧
        EvalSProg emptyOracle (replayStepBody M mode) regs (.cont regs' t s []) := by
  intro B
  have hB : regsSpace regs ≤ B := hInv.space_le
  by_cases hlt : c.pc < M.code.length
  · let r0 := setReg regs 2 []
    have hsp0 : regsSpace r0 ≤ regsSpace regs := regsSpace_setReg_le_of_le regs 2 [] (by simp)
    have hlen0 : r0.length = 22 + M.numRegs := by simp [r0, hInv.core.hlen]
    cases hi : M.code[c.pc]? with
    | none => exact absurd (List.getElem?_eq_none_iff.mp hi) (by omega)
    | some i =>
        have hrb := hwf.2.1 i (List.mem_of_getElem? hi)
        have hjl := hwf.2.2 i (List.mem_of_getElem? hi)
        have handleCommon : ∀ (j : Instr), M.code[c.pc]? = some j → j.regsBelow M.numRegs → j.jumpsLe M.code.length →
            (∀ b, j ≠ .halt b) → (∀ q t, j ≠ .query q t) → (∀ t, j ≠ .nondet t) →
            match replayNext M mode S c ans idx with
            | .inl b => ∃ t s, s ≤ 16 * B + 2 * M.code.length + 20 ∧
                EvalSProg emptyOracle (replayStepBody M mode) regs (.halted b t s [])
            | .inr (c', ans') => ∃ regs' t s, ReplayInv M S c' ans' idx regs' ∧ ans'.length ≤ ans.length ∧
                s ≤ 16 * B + 2 * M.code.length + 20 ∧
                EvalSProg emptyOracle (replayStepBody M mode) regs (.cont regs' t s []) :=
          fun j hj hrbj hjlj hNH hNQ hNN => by
            have hcom := evalSProg_simCommonInstr hInv.core hlt hrbj hjlj hNH hNQ hNN
            have hstepEq : replayStepAtPC M mode c.pc = simCommonInstrProg M c.pc j := by
              cases j <;> simp [replayStepAtPC, simCommonInstrProg, hj] at hNH hNQ hNN ⊢
            by_cases hSL : isStraightLine j = true
            · simp only [hSL, ↓reduceIte] at hcom
              have hnextEq : replayNext M mode S c ans idx =
                  if regsSpace (execStraight j c.regs).1 ≤ S then .inr (⟨c.pc + 1, (execStraight j c.regs).1⟩, ans)
                  else .inl false := by cases j <;> simp [isStraightLine, replayNext, hj] at hSL ⊢
              rw [hnextEq]
              by_cases hfit : regsSpace (execStraight j c.regs).1 ≤ S
              · simp only [hfit, ↓reduceIte] at hcom ⊢
                obtain ⟨r', tS, sS, hC', hO', hsS, hevS⟩ := hcom
                have hInv' : ReplayInv M S ⟨c.pc + 1, (execStraight j c.regs).1⟩ ans idx r' :=
                  ⟨hC', by rw [hO' 0 (by omega) (by omega), hInv.h0], by rw [hO' 3 (by omega) (by omega), hInv.h3],
                    by rw [hO' 4 (by omega) (by omega), hInv.h4], by rw [hO' 5 (by omega) (by omega), hInv.h5],
                    by rw [hO' 6 (by omega) (by omega), hInv.h6]⟩
                have hsp' : regsSpace r' ≤ B := hInv'.space_le
                obtain ⟨tD, sD, hsD, hevD⟩ := evalSProg_dispatchPCGo_valid (onPC := replayStepAtPC M mode)
                  (onBad := .instr (.halt false)) (cur := 0) (rem := M.code.length) (by rw [hInv.core.hlen]; omega) hlt
                  hInv.core.h2 (by rw [Nat.zero_add, hstepEq]; exact hevS)
                exact ⟨r', tD, sD, hInv', le_rfl, by dsimp only [B] at *; omega, hevD⟩
              · simp only [hfit, ↓reduceIte] at hcom ⊢
                obtain ⟨tS, sS, hsS, hevS⟩ := hcom
                obtain ⟨tD, sD, hsD, hevD⟩ := evalSProg_dispatchPCGo_valid_halt (onPC := replayStepAtPC M mode)
                  (onBad := .instr (.halt false)) (cur := 0) (rem := M.code.length) (by rw [hInv.core.hlen]; omega) hlt
                  hInv.core.h2 (by rw [Nat.zero_add, hstepEq]; exact hevS)
                exact ⟨tD, sD, by dsimp only [B] at *; omega, hevD⟩
            · simp only [hSL] at hcom
              obtain ⟨r', tS, sS, hC', hO', hsS, hevS⟩ := hcom
              let pc' := match j with
                | .jmp tgt => tgt
                | .jz r tgt => if (getReg c.regs r).isEmpty then tgt else c.pc + 1
                | .jtrue r tgt => match getReg c.regs r with | true :: _ => tgt | _ => c.pc + 1
                | _ => c.pc + 1
              have hnextEq : replayNext M mode S c ans idx = .inr (⟨pc', c.regs⟩, ans) := by
                cases j <;> simp [isStraightLine, replayNext, pc', hj] at hSL hNH hNQ hNN ⊢
              rw [hnextEq]
              have hC'' : SimCoreInv M S ⟨pc', c.regs⟩ r' := by cases j <;> exact hC'
              have hInv' : ReplayInv M S ⟨pc', c.regs⟩ ans idx r' :=
                ⟨hC'', by rw [hO' 0 (by omega) (by omega), hInv.h0], by rw [hO' 3 (by omega) (by omega), hInv.h3],
                  by rw [hO' 4 (by omega) (by omega), hInv.h4], by rw [hO' 5 (by omega) (by omega), hInv.h5],
                  by rw [hO' 6 (by omega) (by omega), hInv.h6]⟩
              have hsp' : regsSpace r' ≤ B := hInv'.space_le
              obtain ⟨tD, sD, hsD, hevD⟩ := evalSProg_dispatchPCGo_valid (onPC := replayStepAtPC M mode)
                (onBad := .instr (.halt false)) (cur := 0) (rem := M.code.length) (by rw [hInv.core.hlen]; omega) hlt
                hInv.core.h2 (by rw [Nat.zero_add, hstepEq]; exact hevS)
              exact ⟨r', tD, sD, hInv', le_rfl, by dsimp only [B] at *; omega, hevD⟩
        cases i with
        | halt b =>
            dsimp only [replayNext]; rw [hi]; dsimp only
            obtain ⟨tD, sD, hsD, hevD⟩ := evalSProg_dispatchPCGo_valid_halt (onPC := replayStepAtPC M mode)
              (onBad := .instr (.halt false)) (cur := 0) (rem := M.code.length) (by rw [hInv.core.hlen]; omega) hlt
              hInv.core.h2 (by rw [Nat.zero_add, replayStepAtPC, hi]; exact EvalSProg.halt emptyOracle _ r0)
            exact ⟨tD, sD, by dsimp only [B] at *; omega, hevD⟩
        | nondet _ =>
            dsimp only [replayNext]; rw [hi]; dsimp only
            obtain ⟨tD, sD, hsD, hevD⟩ := evalSProg_dispatchPCGo_valid_halt (onPC := replayStepAtPC M mode)
              (onBad := .instr (.halt false)) (cur := 0) (rem := M.code.length) (by rw [hInv.core.hlen]; omega) hlt
              hInv.core.h2 (by rw [Nat.zero_add, replayStepAtPC, hi]; exact EvalSProg.halt emptyOracle false r0)
            exact ⟨tD, sD, by dsimp only [B] at *; omega, hevD⟩
        | query qReg tgt =>
            dsimp only [replayNext]; rw [hi]; dsimp only
            have h3_0 : getReg r0 3 = ans := by rw [getReg_setReg_ne (by omega), hInv.h3]
            cases hans : ans with
            | nil =>
                dsimp only
                obtain ⟨tQ, sQ, hsQ, hevQ⟩ := evalSProg_replayQueryCheckProg emptyOracle M mode qReg r0 hlen0 hrb
                have hq0 : getReg r0 (22 + qReg) = getReg c.regs qReg := by
                  rw [getReg_setReg_ne (by omega), hInv.core.hmatch qReg hrb]; rfl
                have h5_0 : getReg r0 5 = idx := by rw [getReg_setReg_ne (by omega), hInv.h5]
                rw [hq0, h5_0] at hevQ
                have hevStep : EvalSProg emptyOracle (replayStepAtPC M mode c.pc) r0
                    (.halted (replayQueryAnswer mode (getReg c.regs qReg) idx) (1 + tQ) (max (regsSpace r0) sQ) []) :=
                        by
                  rw [replayStepAtPC, hi]; exact EvalSProg.ifEmpty_nil_halt (by rw [h3_0, hans]) hevQ
                obtain ⟨tD, sD, hsD, hevD⟩ := evalSProg_dispatchPCGo_valid_halt (onPC := replayStepAtPC M mode)
                  (onBad := .instr (.halt false)) (cur := 0) (rem := M.code.length) (by rw [hInv.core.hlen]; omega) hlt
                  hInv.core.h2 (by rw [Nat.zero_add]; exact hevStep)
                exact ⟨tD, sD, by dsimp only [B] at *; omega, hevD⟩
            | cons b rest =>
                dsimp only
                let r1 := setReg r0 3 rest
                have hdrop : EvalSProg emptyOracle (.instr (.drop 3)) r0
                    (.cont r1 1 (max (regsSpace r0) (regsSpace r1)) []) := by
                  simpa [execStraight, h3_0, hans, r1] using EvalSProg.straight (A := emptyOracle) (i := .drop 3) rfl r0
                have hsp1 : regsSpace r1 ≤ regsSpace r0 :=
                  regsSpace_setReg_le_of_le r0 3 rest (by rw [h3_0, hans]; simp)
                let pc' := if b then tgt else c.pc + 1
                have hpc' : pc' ≤ M.code.length := by cases b <;> dsimp [pc', Instr.jumpsLe] at hjl ⊢ <;> omega
                obtain ⟨t2, s2, -, hs2, hev2⟩ :=
                  evalSProg_constUnaryProg emptyOracle pc' 2 r1 (by simp [r1, hlen0]; omega)
                let r2 := setReg r1 2 (List.replicate pc' true)
                have hget2 : ∀ k, k ≠ 2 → k ≠ 3 → getReg r2 k = getReg regs k := fun k hk2 hk3 => by
                  dsimp only [r2, r1, r0]
                  rw [getReg_setReg_ne (Ne.symm hk2), getReg_setReg_ne (Ne.symm hk3), getReg_setReg_ne (Ne.symm hk2)]
                have hInv' : ReplayInv M S ⟨pc', c.regs⟩ rest idx r2 :=
                  ⟨⟨by simp [r2, r1, hlen0], by rw [hget2 1 (by omega) (by omega), hInv.core.h1],
                    getReg_setReg_self (by simp [r1, hlen0]; omega) _,
                    fun k hk1 hk2 => by rw [hget2 k (by omega) (by omega), hInv.core.hclr k hk1 hk2],
                    fun j hj => by rw [hget2 (22 + j) (by omega) (by omega), hInv.core.hmatch j hj],
                    hpc', hInv.core.hclen, hInv.core.hspace⟩,
                   by rw [hget2 0 (by omega) (by omega), hInv.h0],
                   by rw [getReg_setReg_ne (by omega)]; exact getReg_setReg_self (by omega) _,
                   by rw [hget2 4 (by omega) (by omega), hInv.h4],
                   by rw [hget2 5 (by omega) (by omega), hInv.h5],
                   by rw [hget2 6 (by omega) (by omega), hInv.h6]⟩
                have hrl : rest.length ≤ ans.length := by rw [hans]; simp
                have hsp2 : regsSpace r2 ≤ B := le_trans hInv'.space_le (by dsimp [B]; omega)
                have hevStep : ∃ tS sS, sS ≤ B + M.code.length + 4 ∧
                    EvalSProg emptyOracle (replayStepAtPC M mode c.pc) r0 (.cont r2 tS sS []) := by
                  rw [replayStepAtPC, hi]
                  cases b with
                  | true =>
                      refine ⟨_, _, ?_, EvalSProg.ifEmpty_cons_cont (by rw [h3_0, hans]; simp)
                        (EvalSProg.ifHead_true_cont (by rw [h3_0, hans]) (hdrop.seq_cont hev2))⟩
                      dsimp only [r2] at hsp2 ⊢; repeat apply max_le; all_goals omega
                  | false =>
                      refine ⟨_, _, ?_, EvalSProg.ifEmpty_cons_cont (by rw [h3_0, hans]; simp)
                        (EvalSProg.ifHead_false_cont (by intro rr; rw [h3_0, hans]; simp) (hdrop.seq_cont hev2))⟩
                      dsimp only [r2] at hsp2 ⊢; repeat apply max_le; all_goals omega
                obtain ⟨tS, sS, hsS, hevS⟩ := hevStep
                obtain ⟨tD, sD, hsD, hevD⟩ := evalSProg_dispatchPCGo_valid (onPC := replayStepAtPC M mode)
                  (onBad := .instr (.halt false)) (cur := 0) (rem := M.code.length) (by rw [hInv.core.hlen]; omega) hlt
                  hInv.core.h2 (by rw [Nat.zero_add]; exact hevS)
                exact ⟨r2, tD, sD, hInv', by simp, by dsimp only [B, r2] at hsp2 hsD ⊢; omega, hevD⟩
        | _ => exact handleCommon _ hi hrb hjl (by simp) (by simp) (by simp)
  · have hnone : M.code[c.pc]? = none := List.getElem?_eq_none (by omega)
    dsimp only [replayNext]; rw [hnone]; dsimp only
    obtain ⟨tD, sD, hsD, hevD⟩ := evalSProg_dispatchPCGo_ge_halt (onPC := replayStepAtPC M mode) (cur := 0)
      (rem := M.code.length) (by rw [hInv.core.hlen]; omega) (by omega) hInv.core.h2
    exact ⟨tD, sD, by dsimp only [B] at *; omega, hevD⟩

/-- Expected Boolean answer of `replayLang` for a halting run of `M^A` with answer `bM`,
transcript `tr`, supplied prefix `ans`, and index `idx`. -/
def replayExpected (mode : Fin 4) (bM : Bool) (tr : List (Word × Bool)) (ans idx : Word) : Bool :=
  match tr.drop ans.length with
  | [] => if mode.val == 1 then bM else false
  | (q, _) :: _ => replayQueryAnswer mode q idx

/-- Exact `EvalSProg` specification of `replayPrologue M cS kS` on `pairWord (pairWord x ans) idx`
when `x.length ≤ cS * (x.length + 1)^kS`. -/
theorem evalSProg_replayPrologue_valid {M : BQMachine} (hwf : M.WellFormed) (cS kS : Nat) (x ans idx : Word)
    (hxle : x.length ≤ cS * (x.length + 1) ^ kS) :
    let u := pairWord (pairWord x ans) idx
    let S := cS * (x.length + 1) ^ kS
    let S_pro := 12 * (cS * (u.length + 1) ^ kS) + (4 * kS + 6 + cS) * (u.length + 2) ^ kS + 10 * u.length + 2 * cS + 50
    ∃ regs t s, ReplayInv M S (M.initCfg x) ans idx regs ∧ s ≤ S_pro ∧
      EvalSProg emptyOracle (replayPrologue M cS kS) (initRegs (22 + M.numRegs) u) (.cont regs t s []) := by
  intro u S S_pro
  have huLen : u.length = 2 * (2 * x.length + ans.length + 1) + idx.length + 1 := by simp [u]
  let r0 := initRegs (22 + M.numRegs) u; have hlen0 : r0.length = 22 + M.numRegs := initRegs_length _ _
  have hsp0 : regsSpace r0 ≤ u.length := by rw [regsSpace_initRegs_eq (by omega)]
  have h0_0 : getReg r0 0 = u := getReg_initRegs_zero (by omega) u
  have h0_pos : ∀ k, 1 ≤ k → getReg r0 k = [] := fun k hk => by
    cases k with | zero => omega | succ k' => exact getReg_initRegs_succ _ u k'
  let xa := pairWord x ans; let r1 := setReg (setReg (setReg r0 10 xa) 5 idx) 7 [true]
  have hev1 : EvalSProg emptyOracle (.instr (.unpair 0 10 5 7)) r0 (.cont r1 (u.length +
      2) (max (regsSpace r0) (regsSpace r1)) []) := by
    simpa [execStraight, h0_0, u, xa, r1] using EvalSProg.straight (A := emptyOracle) (i := .unpair 0 10 5 7) rfl r0
  have hsp1 : regsSpace r1 ≤ 2 * u.length + 1 := by
    have h1 := regsSpace_setReg_le r0 10 xa; have h2 := regsSpace_setReg_le (setReg r0 10 xa) 5 idx
    have h3 : regsSpace r1 ≤ regsSpace (setReg (setReg r0 10 xa) 5 idx) + 1 := by
      simpa [r1] using regsSpace_setReg_le _ 7 [true]
    have : xa.length = 2 * x.length + ans.length + 1 := pairWord_length _ _; omega
  have h7_1 : getReg r1 7 = [true] := getReg_setReg_self (by simp [hlen0]; omega) _
  have h10_1 : getReg r1 10 = xa := by
    dsimp [r1]; rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega)]; exact getReg_setReg_self (by omega) _
  have hevSk1 := EvalSProg.ifHead_true_cont (pF := .instr (.halt false)) h7_1 (EvalSProg.skip emptyOracle r1)
  let r2 := setReg (setReg (setReg r1 14 x) 3 ans) 7 [true]
  have hev2 : EvalSProg emptyOracle (.instr (.unpair 10 14 3 7)) r1 (.cont r2 (xa.length +
      2) (max (regsSpace r1) (regsSpace r2)) []) := by
    simpa [execStraight, h10_1, xa, r2] using EvalSProg.straight (A := emptyOracle) (i := .unpair 10 14 3 7) rfl r1
  have hsp2 : regsSpace r2 ≤ 3 * u.length + 2 := by
    have h1 := regsSpace_setReg_le r1 14 x; have h2 := regsSpace_setReg_le (setReg r1 14 x) 3 ans
    have h3 : regsSpace r2 ≤ regsSpace (setReg (setReg r1 14 x) 3 ans) + 1 := by
      simpa [r2] using regsSpace_setReg_le _ 7 [true]
    omega
  have h7_2 : getReg r2 7 = [true] := getReg_setReg_self (by simp [r1, hlen0]; omega) _
  have hevSk2 := EvalSProg.ifHead_true_cont (pF := .instr (.halt false)) h7_2 (EvalSProg.skip emptyOracle r2)
  let r3 := setReg r2 0 []; let r4 := setReg r3 10 []; let r5 := setReg r4 7 []
  have hev3 : EvalSProg emptyOracle (.instr (.clear 0)) r2 (.cont r3 1 (max (regsSpace r2) (regsSpace r3)) []) := by
    simpa [execStraight, r3] using EvalSProg.straight (A := emptyOracle) (i := .clear 0) rfl r2
  have hev4 : EvalSProg emptyOracle (.instr (.clear 10)) r3 (.cont r4 1 (max (regsSpace r3) (regsSpace r4)) []) := by
    simpa [execStraight, r4] using EvalSProg.straight (A := emptyOracle) (i := .clear 10) rfl r3
  have hev5 : EvalSProg emptyOracle (.instr (.clear 7)) r4 (.cont r5 1 (max (regsSpace r4) (regsSpace r5)) []) := by
    simpa [execStraight, r5] using EvalSProg.straight (A := emptyOracle) (i := .clear 7) rfl r4
  have hsp3 : regsSpace r3 ≤ regsSpace r2 := regsSpace_setReg_le_of_le r2 0 [] (by simp)
  have hsp4 : regsSpace r4 ≤ regsSpace r3 := regsSpace_setReg_le_of_le r3 10 [] (by simp)
  have hlen5 : r5.length = 22 + M.numRegs := by simp [r5, r4, r3, r2, r1, hlen0]
  have hget5 : ∀ r, r ≠ 3 → r ≠ 5 → r ≠ 14 → getReg r5 r = [] := fun r hr3 hr5 hr14 => by
    dsimp only [r5, r4, r3, r2, r1]
    by_cases h7 : r = 7; · subst h7; exact getReg_setReg_self (by simp only [setReg_length, hlen0]; omega) []
    by_cases h10 : r = 10
    · subst h10; rw [getReg_setReg_ne (by omega)]
      exact getReg_setReg_self (by simp only [setReg_length, hlen0]; omega) []
    by_cases h0 : r = 0
    · subst h0; rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega)]
      exact getReg_setReg_self (by simp only [setReg_length, hlen0]; omega) []
    rw [getReg_setReg_ne (Ne.symm h7), getReg_setReg_ne (Ne.symm h10), getReg_setReg_ne (Ne.symm h0),
      getReg_setReg_ne (Ne.symm h7), getReg_setReg_ne (Ne.symm hr3), getReg_setReg_ne (Ne.symm hr14),
      getReg_setReg_ne (Ne.symm h7), getReg_setReg_ne (Ne.symm hr5), getReg_setReg_ne (Ne.symm h10), h0_pos r
          (by omega)]
  have h3_5 : getReg r5 3 = ans := by
    dsimp only [r5, r4, r3, r2]; rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
      getReg_setReg_ne (by omega), getReg_setReg_ne (by omega)]; exact getReg_setReg_self (by simp [r1, hlen0]; omega) _
  have h5_5 : getReg r5 5 = idx := by
    dsimp only [r5, r4, r3, r2, r1]; rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
      getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
      getReg_setReg_ne (by omega), getReg_setReg_ne (by omega)]; exact getReg_setReg_self (by simp [hlen0]; omega) _
  have h14_5 : getReg r5 14 = x := by
    dsimp only [r5, r4, r3, r2]; rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
      getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega)]
    exact getReg_setReg_self (by simp [r1, hlen0]; omega) _
  have hsp5 : regsSpace r5 ≤ u.length := by
    let b0 : List Word := List.replicate (22 + M.numRegs) []
    let tgt := setReg (setReg (setReg b0 14 x) 3 ans) 5 idx
    have hbz : regsSpace b0 = 0 := regsSpace_replicate_nil _
    have htgt : regsSpace tgt ≤ x.length + ans.length + idx.length := by
      have ha := regsSpace_setReg_le b0 14 x; have hb := regsSpace_setReg_le (setReg b0 14 x) 3 ans
      have hc := regsSpace_setReg_le (setReg (setReg b0 14 x) 3 ans) 5 idx; dsimp only [tgt]; omega
    have hle : regsSpace r5 ≤ regsSpace tgt := regsSpace_le_of_pointwise (by simp [tgt, b0, hlen5]) fun i _ => by
      by_cases h5i : i = 5; · subst h5i; rw [h5_5, getReg_setReg_self (by simp [b0]; omega)]
      by_cases h3i : i = 3; · subst h3i; rw [h3_5, getReg_setReg_ne (by omega),
          getReg_setReg_self (by simp [b0]; omega)]
      by_cases h14i : i = 14
      · subst h14i
        rw [h14_5, getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), getReg_setReg_self (by simp [b0]; omega)]
      rw [hget5 i h3i h5i h14i]; simp
    omega
  have htail := evalSProg_simInitTailProg hwf cS kS u.length (by omega) hlen5 h14_5 hsp5
    (hget5 2 (by omega) (by omega) (by omega)) (fun k hk h14 => hget5 k (by omega) (by omega) h14)
  simp only [hxle, ↓reduceIte] at htail
  obtain ⟨rEnd, tT, sT, hCore, hPres, hsT, hevT⟩ := htail
  have hInv : ReplayInv M S (M.initCfg x) ans idx rEnd :=
    ⟨hCore, by rw [hPres 0 (by omega) (by omega) (by omega), hget5 0 (by omega) (by omega) (by omega)],
     by rw [hPres 3 (by omega) (by omega) (by omega), h3_5],
     by rw [hPres 4 (by omega) (by omega) (by omega), hget5 4 (by omega) (by omega) (by omega)],
     by rw [hPres 5 (by omega) (by omega) (by omega), h5_5],
     by rw [hPres 6 (by omega) (by omega) (by omega), hget5 6 (by omega) (by omega) (by omega)]⟩
  refine ⟨rEnd, _, _, hInv, ?_, hev1.seq_cont (hevSk1.seq_cont (hev2.seq_cont (hevSk2.seq_cont
    (hev3.seq_cont (hev4.seq_cont (hev5.seq_cont hevT))))))⟩
  dsimp only [S_pro]; repeat apply max_le; all_goals omega

/-- Compose a `DetReach` prefix with a completed `runDetFuel` suffix. -/
private theorem detReach_runDetFuel {M : BQMachine} {A : Oracle} {c c' : Cfg} {t s f : Nat}
    {tr : List (Word × Bool)} {r : DetResult} (h : DetReach M A c c' t s tr)
    (hr : runDetFuel M A f c' = some r) :
    ∃ f' r', runDetFuel M A f' c = some r' ∧ r'.ans = r.ans ∧ r'.peakSpace ≤ max s r.peakSpace := by
  obtain ⟨cEnd, h2, hh, -⟩ := detReach_of_runDetFuel hr
  obtain ⟨f', hf'⟩ := runDetFuel_of_detReach_halt (h.trans h2) hh
  exact ⟨f', _, hf', rfl, le_rfl⟩

/-- Deterministic loop simulation of `M^A` by `replayMachine`: follows a `NondetSteps` path of
deterministic `M` and halts with `replayExpected mode bM tr ans idx` within space `simSpace`. -/
theorem replayMachine_loop_correct {M : BQMachine} {A : Oracle} (hDet : M.IsDet) (hwf : M.WellFormed)
    (cS kS S uLen : Nat) (mode : Fin 4) (hS : S ≤ cS * (uLen + 1) ^ kS)
    {n : Nat} {c cEnd : Cfg} {tr : List (Word × Bool)} {bM : Bool}
    (hpath : NondetSteps M A S n c cEnd tr) (hhalt : M.step A cEnd = .halt bM) :
    ∀ {ans idx : Word} {regs : List Word}, ReplayInv M S c ans idx regs →
      (∃ rem, tr.map Prod.snd = ans ++ rem) → ans.length + idx.length ≤ uLen →
      ∃ f r', runDetFuel (replayMachine M cS kS mode) emptyOracle f ⟨replayLoopOff M cS kS, regs⟩ = some r' ∧
        r'.ans = replayExpected mode bM tr ans idx ∧ r'.peakSpace ≤ simSpace M cS kS uLen := by
  let RM := replayMachine M cS kS mode
  let S_RM := simSpace M cS kS uLen
  let offLoop := replayLoopOff M cS kS
  let offTail := replayTailOff M cS kS mode
  have hDom := (simSpace_dominates M cS kS uLen).2
  have hVb := validDet_replayStepBody hwf mode
  have hSlice : SliceAt RM.code (compile offLoop (replayStepBody M mode)) offLoop := by
    intro j hj; simp only [RM, replayMachine, List.append_assoc]
    rw [List.getElem?_append_right (by dsimp [offLoop, replayLoopOff]; omega)]
    have : offLoop + j - (compile 0 (replayPrologue M cS kS)).length = j := by dsimp [offLoop, replayLoopOff]; omega
    rw [this, List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
  have hJmp : ∀ r, RM.step emptyOracle ⟨offTail, r⟩ = .step1 ⟨offLoop, r⟩ 1 none := fun r => by
    have hlen : (compile 0 (replayPrologue M cS kS) ++ compile offLoop (replayStepBody M mode)).length = offTail := by
      simp [offTail, replayTailOff, offLoop, replayLoopOff]
    have hget : RM.code[offTail]? = some (.jmp offLoop) := by
      simp only [RM, replayMachine]; rw [List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self]; rfl
    simp [BQMachine.step, hget, execInstr]
  induction hpath with
  | @refl c hc =>
      intro ans idx regs hInv hpre hlenAI
      have hans : ans = [] := by obtain ⟨rem, hr⟩ := hpre; simp at hr; exact hr.1
      subst hans
      have hnext : replayNext M mode S c [] idx = .inl (replayExpected mode bM [] [] idx) := by
        unfold BQMachine.step at hhalt
        cases hi : M.code[c.pc]? with
        | none => rw [hi] at hhalt; cases hhalt; simp [replayNext, replayExpected, hi]
        | some i =>
            rw [hi] at hhalt; cases i with
            | halt b' => simp [execInstr] at hhalt; subst hhalt; simp [replayNext, replayExpected, hi]
            | pop _ _ | unpair _ _ _ _ => simp [execInstr] at hhalt; split at hhalt <;> cases hhalt
            | _ => simp [execInstr] at hhalt
      have hsp := evalSProg_replayStepBody_spec hwf mode hInv; rw [hnext] at hsp
      obtain ⟨t, s, hs, f, hf⟩ := hsp
      obtain ⟨f', r', hrun', hans', -, hsp', -⟩ := evalSProg_sound (M := RM) hInv.core.hlen hVb hSlice hf
      exact ⟨f', r', hrun', hans', le_trans hsp' (le_trans hs (by omega))⟩
  | @step1 m c c' cEnd dt qOpt tr hc hstep hrest ih =>
      intro ans idx regs hInv hpre hlenAI
      have hc'sp : c'.space ≤ S := nondetSteps_start_space_le hrest
      have hsp := evalSProg_replayStepBody_spec hwf mode hInv
      have hStepCont : ∀ (ans' : Word), replayNext M mode S c ans idx = .inr (c', ans') →
          (∃ rem, tr.map Prod.snd = ans' ++ rem) →
          replayExpected mode bM (optCons qOpt tr) ans idx = replayExpected mode bM tr ans' idx →
          ∃ f r', runDetFuel RM emptyOracle f ⟨offLoop, regs⟩ = some r' ∧
            r'.ans = replayExpected mode bM (optCons qOpt tr) ans idx ∧ r'.peakSpace ≤ S_RM :=
                fun ans' hnext hpre' hexp => by
        rw [hnext] at hsp; obtain ⟨regs', t, s, hInv', haLe, hs, f, hf⟩ := hsp
        obtain ⟨_, t', s', _, hs', hreach⟩ := evalSProg_sound (M := RM) hInv.core.hlen hVb hSlice hf
        obtain ⟨f2, r2, hrun2, hans2, hsp2⟩ := ih hhalt hInv' hpre' (by omega)
        have hstepJmp : runDetFuel RM emptyOracle (f2 + 1) ⟨offTail, regs'⟩ =
            some ⟨r2.ans, 1 + r2.time, max (regsSpace regs') r2.peakSpace, r2.transcript⟩ := by
          unfold runDetFuel; rw [hJmp regs']; dsimp only; rw [hrun2]; rfl
        obtain ⟨fAll, rAll, hrunAll, hansAll, hspAll⟩ :=
          detReach_runDetFuel (by simpa [offTail, replayTailOff, offLoop] using hreach) hstepJmp
        have hsp' : regsSpace regs' ≤ S_RM := le_trans hInv'.space_le (by dsimp only [S_RM]; omega)
        have hsRM : s ≤ S_RM := le_trans hs (by dsimp only [S_RM]; omega)
        exact ⟨fAll, rAll, hrunAll, by rw [hansAll, hans2, hexp],
            le_trans hspAll (max_le (le_trans hs' hsRM) (max_le hsp' hsp2))⟩
      unfold BQMachine.step at hstep
      cases hi : M.code[c.pc]? with
      | none => rw [hi] at hstep; cases hstep
      | some i =>
          rw [hi] at hstep; dsimp only at hstep
          by_cases hSL : isStraightLine i = true
          · have hq := execInstr_eq_execStraight hSL A c.pc c.regs
            rw [hstep] at hq; obtain ⟨rfl, -, rfl⟩ := StepOutcome.step1.inj hq
            have hsp' : regsSpace (execStraight i c.regs).1 ≤ S := hc'sp
            exact hStepCont ans (by cases i <;> simp [isStraightLine, replayNext, hi, hsp'] at hSL ⊢) hpre rfl
          · cases i with
            | halt _ | nondet _ => simp [execInstr] at hstep
            | jmp tgt =>
                dsimp only [execInstr] at hstep; obtain ⟨rfl, -, rfl⟩ := StepOutcome.step1.inj hstep
                exact hStepCont ans (by simp [replayNext, hi]) hpre rfl
            | jz r tgt =>
                dsimp only [execInstr] at hstep; obtain ⟨rfl, -, rfl⟩ := StepOutcome.step1.inj hstep
                exact hStepCont ans (by simp [replayNext, hi]) hpre rfl
            | jtrue r tgt =>
                dsimp only [execInstr] at hstep; obtain ⟨rfl, -, rfl⟩ := StepOutcome.step1.inj hstep
                exact hStepCont ans (by
                  simp only [replayNext, hi]
                  cases getReg c.regs r with | nil => rfl | cons b bs => cases b <;> rfl) hpre rfl
            | query qReg tgt =>
                dsimp only [execInstr] at hstep; obtain ⟨rfl, -, rfl⟩ := StepOutcome.step1.inj hstep
                cases hans : ans with
                | nil =>
                    have hnext : replayNext M mode S c [] idx =
                        .inl (replayQueryAnswer mode (getReg c.regs qReg) idx) :=
                        by
                      simp [replayNext, hi]
                    rw [hans, hnext] at hsp; obtain ⟨t, s, hs, f, hf⟩ := hsp
                    obtain ⟨f', r', hrun', hans', -, hsp', -⟩ := evalSProg_sound (M := RM) hInv.core.hlen hVb hSlice hf
                    exact ⟨f', r', hrun', by rw [hans']; simp [replayExpected],
                      le_trans hsp' (le_trans hs (by simp; omega))⟩
                | cons b rest =>
                    obtain ⟨rem, hr⟩ := hpre; simp only [optCons_some, List.map_cons, hans, List.cons_append,
                      List.cons.injEq] at hr
                    rcases hr with ⟨hbEq, hrestEq⟩; subst hbEq
                    rw [← hans]
                    exact hStepCont rest (by simp [replayNext, hi, hans]) ⟨rem, hrestEq⟩
                      (by simp [replayExpected, optCons_some, hans, List.length_cons])
            | _ => exact absurd rfl hSL
  | @branchLeft m c _ _ _ _ _ _ hstep _ _ =>
      exfalso; unfold BQMachine.step at hstep
      cases hi : M.code[c.pc]? with
      | none => rw [hi] at hstep; cases hstep
      | some i =>
          rw [hi] at hstep; have hnd := hDet i (List.mem_of_getElem? hi)
          cases i <;> simp [execInstr, Instr.isNondet] at hstep hnd; all_goals split at hstep <;> cases hstep
  | @branchRight m c _ _ _ _ _ _ hstep _ _ =>
      exfalso; unfold BQMachine.step at hstep
      cases hi : M.code[c.pc]? with
      | none => rw [hi] at hstep; cases hstep
      | some i =>
          rw [hi] at hstep; have hnd := hDet i (List.mem_of_getElem? hi)
          cases i <;> simp [execInstr, Instr.isNondet] at hstep hnd; all_goals split at hstep <;> cases hstep

open Classical in
/-- Oracle-free query-replay language decided by `replayMachine M cS kS mode` in `InNPSPACE emptyOracle`. -/
noncomputable def replayLang {M : BQMachine} (_hwf : M.WellFormed) (cS kS : Nat) (mode : Fin 4) : Word → Bool :=
  fun u => decide (NondetAcceptsSpace (replayMachine M cS kS mode) emptyOracle u (simSpace M cS kS u.length))

open Classical in
/-- `replayLang` lies in `InPSPACE0` (via `InNPSPACE emptyOracle` and relativized Savitch). -/
theorem replayLang_inPSPACE0 {M : BQMachine} (hwf : M.WellFormed) (cS kS : Nat) (mode : Fin 4) :
    InPSPACE0 (replayLang hwf cS kS mode) :=
  inNPSPACE_subset_inPSPACE ⟨replayMachine M cS kS mode, simSpaceConst M cS kS, max kS 1,
    replayMachine_wellFormed hwf cS kS mode, fun u => by
      dsimp only [replayLang, simSpace]; exact iff_of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))⟩

/-- Exact characterization of `replayLang` on `pairWord (pairWord x ans) idx` whenever `M^A` halts
on `x` within space `cS * (|x| + 1)^kS` with transcript extending `ans`. -/
theorem replayLang_correct {M : BQMachine} {A : Oracle} (hDet : M.IsDet) (hwf : M.WellFormed)
    (cS kS : Nat) (mode : Fin 4) {x ans idx : Word} {fuel : Nat} {r : DetResult}
    (hr : runDetFuel M A fuel (M.initCfg x) = some r)
    (hsp : r.peakSpace ≤ cS * (x.length + 1) ^ kS)
    (hpre : ∃ rem, r.transcript.map Prod.snd = ans ++ rem) :
    replayLang hwf cS kS mode (pairWord (pairWord x ans) idx) =
      replayExpected mode r.ans r.transcript ans idx := by
  let u := pairWord (pairWord x ans) idx
  let RM := replayMachine M cS kS mode
  let S_RM := simSpace M cS kS u.length
  obtain ⟨n, cEnd, hpath0, hhalt⟩ := nondetSteps_of_runDetFuel hr
  have hpath := hpath0.mono_space hsp
  have hxle : x.length ≤ cS * (x.length + 1) ^ kS := by
    have := nondetSteps_start_space_le hpath
    simpa [BQMachine.initCfg, Cfg.space, regsSpace_initRegs_eq hwf.1 x] using this
  obtain ⟨regs, tP, sP, hInv, hsP, fP, hfP⟩ := evalSProg_replayPrologue_valid hwf cS kS x ans idx hxle
  have hSliceP : SliceAt RM.code (compile 0 (replayPrologue M cS kS)) 0 := by
    intro j hj; simp only [RM, replayMachine, Nat.zero_add, List.append_assoc]
    rw [List.getElem?_append_left hj, List.getElem?_eq_getElem hj]
  obtain ⟨_, tP', sP', -, hsP', hreachP⟩ := evalSProg_sound (M := RM) (initRegs_length _ _)
    (validDet_replayPrologue hwf cS kS) hSliceP hfP
  have huLen : u.length = 2 * (2 * x.length + ans.length + 1) + idx.length + 1 := by simp [u]
  have hSle : cS * (x.length + 1) ^ kS ≤ cS * (u.length + 1) ^ kS :=
    Nat.mul_le_mul_left cS (Nat.pow_le_pow_left (by omega) kS)
  obtain ⟨fL, rL, hrunL, hansL, hspL⟩ := replayMachine_loop_correct hDet hwf cS kS _ u.length mode hSle
    hpath hhalt hInv hpre (by omega)
  obtain ⟨fAll, rAll, hrunAll, hansAll, hspAll⟩ :=
    detReach_runDetFuel (by simpa [replayLoopOff] using hreachP) hrunL
  have hspAll' : rAll.peakSpace ≤ S_RM :=
    le_trans hspAll (max_le (le_trans hsP' (le_trans hsP (simSpace_dominates M cS kS u.length).1)) hspL)
  have hansEq : rAll.ans = replayExpected mode r.ans r.transcript ans idx := hansAll.trans hansL
  dsimp only [replayLang]
  cases hexp : replayExpected mode r.ans r.transcript ans idx with
  | true =>
      rw [hexp] at hansEq
      obtain ⟨nR, cEndR, hpR, hhR⟩ := nondetSteps_of_runDetFuel hrunAll
      rw [hansEq] at hhR
      have hacc : NondetAcceptsSpace RM emptyOracle u S_RM := ⟨nR, cEndR, _, hpR.mono_space hspAll', hhR⟩
      exact (@decide_eq_true_eq _ (Classical.propDecidable _)).mpr hacc
  | false =>
      rw [hexp] at hansEq
      refine Bool.eq_false_iff.mpr (fun h => ?_)
      have hacc := (@decide_eq_true_eq _ (Classical.propDecidable _)).mp h
      obtain ⟨nR, cEndR, trR, hpR, hhR⟩ := hacc
      have hEq := runDetFuel_nondetSteps_unique hpR hhR hrunAll
      rw [hansEq] at hEq; cases hEq


/-! ## Polynomial-Time Query-Replay Simulator (`P = PSPACE → ∀ A, P(A) = PQUERY(A)`) -/

/-- Inner bit-reconstruction loop of `pSimProg`: runs `S` iterations (`j = 0 .. S - 1`),
querying `D2` (`qLen`) and `D3` (`qBit`) on `pairWord (pairWord x ans) (1^j)` and pushing
each bit of the next query word onto `qRev` (reg `10`). -/
def qReconLoop (D2 D3 : BQMachine) : SProg :=
  .whileNonEmpty 9 (seqList [
    .instr (.pair 5 8 6),
    .subCall D2 16 6 7,
    .ifHead 7 (seqList [
      .subCall D3 16 6 7,
      .ifHead 7 (.instr (.push 10 true)) (.instr (.push 10 false))
    ]) .skip,
    .instr (.push 8 true),
    .instr (.drop 9)
  ])

/-- Outer loop of `pSimProg`: repeats at most `Q` times (`reg 2`), asking `D0` (`hasQ`) whether
another query is made; if so, reconstructs the query word in reg `11`, queries oracle `A`, and
pushes the answer bit onto `ansRev` (reg `3`); otherwise clears `reg 2` to exit. -/
def pSimOuterLoop (D0 D2 D3 : BQMachine) : SProg :=
  .whileNonEmpty 2 (seqList [
    reverseProg 3 4 12,
    .instr (.pair 0 4 5),
    .instr (.clear 8),
    .instr (.pair 5 8 6),
    .subCall D0 16 6 7,
    .ifHead 7 (seqList [
      .instr (.copy 1 9),
      .instr (.clear 10),
      qReconLoop D2 D3,
      reverseProg 10 11 12,
      .queryBranch 11 (.instr (.push 3 true)) (.instr (.push 3 false)),
      .instr (.drop 2)
    ]) (.instr (.clear 2))
  ])

/-- Full `InP A` simulator program combining four oracle-free polynomial-time deciders
`D0, D1, D2, D3` for the four modes of `replayLang`. -/
def pSimProg (cS kS cQ kQ : Nat) (D0 D1 D2 D3 : BQMachine) : SProg :=
  seqList [
    polyUnaryProg cS kS 0 1 12 13 14 15,
    polyUnaryProg cQ kQ 0 2 12 13 14 15,
    pSimOuterLoop D0 D2 D3,
    reverseProg 3 4 12,
    .instr (.pair 0 4 5),
    .instr (.clear 8),
    .instr (.pair 5 8 6),
    .subCall D1 16 6 7,
    .ifHead 7 (.instr (.halt true)) (.instr (.halt false))
  ]

/-- Register count needed by `pSimProg`. -/
def pSimNumRegs (D0 D1 D2 D3 : BQMachine) : Nat :=
  16 + max D0.numRegs (max D1.numRegs (max D2.numRegs D3.numRegs))

/-- `ValidDet` for `pSimProg` whenever `D0, D1, D2, D3` are deterministic and well-formed. -/
theorem validDet_pSimProg (cS kS cQ kQ : Nat) {D0 D1 D2 D3 : BQMachine}
    (hD0 : D0.IsDet) (hw0 : D0.WellFormed) (hD1 : D1.IsDet) (hw1 : D1.WellFormed)
    (hD2 : D2.IsDet) (hw2 : D2.WellFormed) (hD3 : D3.IsDet) (hw3 : D3.WellFormed) :
    ValidDet (pSimNumRegs D0 D1 D2 D3) (pSimProg cS kS cQ kQ D0 D1 D2 D3) := by
  let R := pSimNumRegs D0 D1 D2 D3
  have hR0 : 16 + D0.numRegs ≤ R := by dsimp [R, pSimNumRegs]; omega
  have hR1 : 16 + D1.numRegs ≤ R := by dsimp [R, pSimNumRegs]; omega
  have hR2 : 16 + D2.numRegs ≤ R := by dsimp [R, pSimNumRegs]; omega
  have hR3 : 16 + D3.numRegs ≤ R := by dsimp [R, pSimNumRegs]; omega
  have hq : ValidDet R (qReconLoop D2 D3) :=
    ⟨by omega, ⟨by dsimp [Instr.regsBelow]; omega, Or.inl rfl⟩, ⟨hD2, hw2, hR2, by omega, by omega⟩,
      ⟨by omega, ⟨⟨hD3, hw3, hR3, by omega, by omega⟩, by omega, ⟨by show 10 < R; omega, Or.inl rfl⟩,
        ⟨by show 10 < R; omega, Or.inl rfl⟩⟩, trivial⟩,
      ⟨by show 8 < R; omega, Or.inl rfl⟩, ⟨by show 9 < R; omega, Or.inl rfl⟩⟩
  have ho : ValidDet R (pSimOuterLoop D0 D2 D3) :=
    ⟨by omega, validDet_reverseProg (by omega) (by omega) (by omega),
      ⟨by dsimp [Instr.regsBelow]; omega, Or.inl rfl⟩,
      ⟨by show 8 < R; omega, Or.inl rfl⟩,
      ⟨by dsimp [Instr.regsBelow]; omega, Or.inl rfl⟩,
      ⟨hD0, hw0, hR0, by omega, by omega⟩,
      ⟨by omega, ⟨⟨by dsimp [Instr.regsBelow]; omega, Or.inl rfl⟩, ⟨by show 10 < R; omega, Or.inl rfl⟩, hq,
        validDet_reverseProg (by omega) (by omega) (by omega),
        ⟨by omega, ⟨by show 3 < R; omega, Or.inl rfl⟩, ⟨by show 3 < R; omega, Or.inl rfl⟩⟩,
        ⟨by show 2 < R; omega, Or.inl rfl⟩⟩, ⟨by show 2 < R; omega, Or.inl rfl⟩⟩⟩
  exact ⟨validDet_polyUnaryProg (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
    validDet_polyUnaryProg (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ho,
    validDet_reverseProg (by omega) (by omega) (by omega),
    ⟨by dsimp [Instr.regsBelow]; omega, Or.inl rfl⟩,
    ⟨by show 8 < R; omega, Or.inl rfl⟩,
    ⟨by dsimp [Instr.regsBelow]; omega, Or.inl rfl⟩,
    ⟨hD1, hw1, hR1, by omega, by omega⟩,
    ⟨by omega, ⟨trivial, Or.inr ⟨true, rfl⟩⟩, ⟨trivial, Or.inr ⟨false, rfl⟩⟩⟩⟩

/-- Exact specification of `qReconLoop D2 D3`: reconstructs `q.reverse` in reg `10` in polynomial time,
preserving registers `0, 1, 2, 3, 5`. -/
theorem evalSProg_qReconLoop {A : Oracle} {D2 D3 : BQMachine} {Tmax S : Nat} {x ans q : Word}
    (hcall2 : ∀ j < S, ∃ f r,
        runDetFuel D2 A f (D2.initCfg (pairWord (pairWord x ans) (List.replicate j true))) = some r ∧
      r.ans = decide (j < q.length) ∧ r.time ≤ Tmax ∧ r.transcript = [])
    (hcall3 : ∀ j < S, ∃ f r,
        runDetFuel D3 A f (D3.initCfg (pairWord (pairWord x ans) (List.replicate j true))) = some r ∧
      r.ans = decide (q[j]? = some true) ∧ r.time ≤ Tmax ∧ r.transcript = [])
    (hqS : q.length ≤ S) :
    ∀ (rem j : Nat) (regs : List Word),
      j + rem = S → 16 ≤ regs.length →
      getReg regs 5 = pairWord x ans →
      getReg regs 8 = List.replicate j true →
      getReg regs 9 = List.replicate rem true →
      getReg regs 10 = (q.take j).reverse →
      ∃ regs' t s, regs'.length = regs.length ∧
        getReg regs' 10 = q.reverse ∧
        (∀ r, r < 6 → getReg regs' r = getReg regs r) ∧
        t ≤ rem * (2 * Tmax + 6 * (pairWord x ans).length + 3 * S + 2 * D2.numRegs + 2 * D3.numRegs + 40) + 1 ∧
        EvalSProg A (qReconLoop D2 D3) regs (.cont regs' t s []) := by
  intro rem
  induction rem with
  | zero =>
      intro j regs hjS hlen _ _ h9 h10
      have hqtake : q.take j = q := List.take_of_length_le (by omega)
      refine ⟨regs, 1, regsSpace regs, rfl, by rw [h10, hqtake], fun _ _ => rfl, by omega,
        EvalSProg.whileNonEmpty_nil h9⟩
  | succ rem ih =>
      intro j regs hjS hlen h5 h8 h9 h10
      let arg := pairWord (pairWord x ans) (List.replicate j true)
      have hargLen : arg.length = 2 * (pairWord x ans).length + j + 1 := by simp [arg]
      let r1 := setReg regs 6 arg
      have hev1 : EvalSProg A (.instr (.pair 5 8 6)) regs
          (.cont r1 (2 * (pairWord x ans).length + j + 2) (max (regsSpace regs) (regsSpace r1)) []) := by
        simpa [execStraight, h5, h8, r1, arg] using EvalSProg.straight (A := A) (i := .pair 5 8 6) rfl regs
      have hlen1 : r1.length = regs.length := by simp [r1]
      have h6_1 : getReg r1 6 = arg := getReg_setReg_self (by omega) _
      obtain ⟨f2, res2, hrun2, hans2, ht2, htr2⟩ := hcall2 j (by omega)
      have hev2 := EvalSProg.subCall (A := A) (sub := D2) (baseReg := 16) (argReg := 6) (retReg := 7)
        (regs := r1) (by rw [h6_1]; exact hrun2)
      rw [htr2] at hev2
      let r2 := setReg (clearRangeRegs r1 16 D2.numRegs) 7 [res2.ans]
      have hlen2 : r2.length = regs.length := by simp [r2, hlen1]
      have hget2_lt : ∀ k < 16, k ≠ 7 → getReg r2 k = getReg r1 k := fun k hk1 hk2 => by
        rw [getReg_setReg_ne (Ne.symm hk2), getReg_clearRangeRegs_out _ _ _ _ (Or.inl hk1)]
      have h7_2 : getReg r2 7 = [decide (j < q.length)] := by
        rw [← hans2]; exact getReg_setReg_self (by simp [hlen1]; omega) _
      -- Branch on j < q.length
      have hBr : ∃ r3 t3 s3, r3.length = regs.length ∧
          getReg r3 10 = (q.take (j + 1)).reverse ∧
          (∀ k < 16, k ≠ 7 → k ≠ 10 → getReg r3 k = getReg r2 k) ∧
          t3 ≤ Tmax + 2 * D3.numRegs + arg.length + 12 ∧
          EvalSProg A (.ifHead 7 (seqList [.subCall D3 16 6 7,
            .ifHead 7 (.instr (.push 10 true)) (.instr (.push 10 false))]) .skip) r2 (.cont r3 t3 s3 []) := by
        by_cases hjq : j < q.length
        · rw [decide_eq_true hjq] at h7_2
          obtain ⟨f3, res3, hrun3, hans3, ht3, htr3⟩ := hcall3 j (by omega)
          have h6_2 : getReg r2 6 = arg := by rw [hget2_lt 6 (by omega) (by omega), h6_1]
          have hev3 := EvalSProg.subCall (A := A) (sub := D3) (baseReg := 16) (argReg := 6) (retReg := 7)
            (regs := r2) (by rw [h6_2]; exact hrun3)
          rw [htr3] at hev3
          let r3a := setReg (clearRangeRegs r2 16 D3.numRegs) 7 [res3.ans]
          have hlen3a : r3a.length = regs.length := by simp [r3a, hlen2]
          have h7_3a : getReg r3a 7 = [q[j]] := by
            have hqeq : q[j]? = some q[j] := List.getElem?_eq_getElem hjq
            have : decide (q[j]? = some true) = q[j] := by rw [hqeq]; cases q[j] <;> decide
            rw [← this, ← hans3]; exact getReg_setReg_self (by simp [hlen2]; omega) _
          have h10_3a : getReg r3a 10 = (q.take j).reverse := by
            rw [getReg_setReg_ne (by omega), getReg_clearRangeRegs_out _ _ _ _ (Or.inl (by omega)),
              hget2_lt 10 (by omega) (by omega), getReg_setReg_ne (by omega), h10]
          have htake : (q.take (j + 1)).reverse = q[j] :: (q.take j).reverse := by
            rw [List.take_add_one, List.getElem?_eq_getElem hjq, Option.toList_some, List.reverse_append,
              List.reverse_singleton, List.singleton_append]
          let r3b := setReg r3a 10 (q[j] :: (q.take j).reverse)
          have hevPush : ∃ tP sP, tP ≤ 3 ∧
              EvalSProg A (.ifHead 7 (.instr (.push 10 true)) (.instr (.push 10 false))) r3a (.cont r3b tP sP []) := by
            cases hqb : q[j] with
            | true =>
                have hp := EvalSProg.straight (A := A) (i := .push 10 true) rfl r3a
                simp only [execStraight, h10_3a] at hp
                exact ⟨1 + 1, _, by omega, EvalSProg.ifHead_true_cont (pF := .instr (.push 10 false))
                  (by rw [h7_3a, hqb]) (by simpa [r3b, hqb] using hp)⟩
            | false =>
                have hp := EvalSProg.straight (A := A) (i := .push 10 false) rfl r3a
                simp only [execStraight, h10_3a] at hp
                exact ⟨1 + 1 + 1, _, by omega, EvalSProg.ifHead_false_cont (pT := .instr (.push 10 true))
                  (by intro rr; rw [h7_3a, hqb]; simp) (by simpa [r3b, hqb] using hp)⟩
          obtain ⟨tP, sP, htP, hevP⟩ := hevPush
          have hev3P := hev3.seq_cont hevP
          simp only [List.nil_append] at hev3P
          refine ⟨r3b, _, _, by simp [r3b, hlen3a], by rw [htake]; exact getReg_setReg_self (by omega) _,
            fun k hk1 hk2 hk3 => by
              rw [getReg_setReg_ne (Ne.symm hk3), getReg_setReg_ne (Ne.symm hk2),
                getReg_clearRangeRegs_out _ _ _ _ (Or.inl hk1)],
            by rw [h6_2]; omega, EvalSProg.ifHead_true_cont (pF := .skip) h7_2 hev3P⟩
        · rw [decide_eq_false hjq] at h7_2
          have htake : q.take (j + 1) = q.take j := by
            rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
          refine ⟨r2, _, _, hlen2, by rw [htake, hget2_lt 10 (by omega) (by omega), getReg_setReg_ne (by omega), h10],
            fun _ _ _ _ => rfl, by omega,
            EvalSProg.ifHead_false_cont (by intro rr; rw [h7_2]; simp) (EvalSProg.skip A r2)⟩
      obtain ⟨r3, t3, s3, hlen3, h10_3, hoth3, ht3, hev3⟩ := hBr
      -- push 8 true; drop 9
      have h8_3 : getReg r3 8 = List.replicate j true := by
        rw [hoth3 8 (by omega) (by omega) (by omega), hget2_lt 8 (by omega) (by omega), getReg_setReg_ne (by omega), h8]
      have h9_3 : getReg r3 9 = List.replicate (rem + 1) true := by
        rw [hoth3 9 (by omega) (by omega) (by omega), hget2_lt 9 (by omega) (by omega), getReg_setReg_ne (by omega), h9]
      let r4 := setReg r3 8 (List.replicate (j + 1) true)
      have hev4 : EvalSProg A (.instr (.push 8 true)) r3 (.cont r4 1 (max (regsSpace r3) (regsSpace r4)) []) := by
        simpa [execStraight, h8_3, List.replicate_succ, r4] using EvalSProg.straight (A := A) (i := .push 8 true) rfl r3
      have h9_4 : getReg r4 9 = List.replicate (rem + 1) true := by rw [getReg_setReg_ne (by omega), h9_3]
      let r5 := setReg r4 9 (List.replicate rem true)
      have hev5 : EvalSProg A (.instr (.drop 9)) r4 (.cont r5 1 (max (regsSpace r4) (regsSpace r5)) []) := by
        simpa [execStraight, h9_4, List.replicate_succ, r5] using EvalSProg.straight (A := A) (i := .drop 9) rfl r4
      have hevBody := hev1.seq_cont (hev2.seq_cont (hev3.seq_cont (hev4.seq_cont hev5)))
      obtain ⟨r', t', s', hlen', h10', hoth', ht', hevRest⟩ := ih (j + 1) r5 (by omega) (by simp [r5, r4, hlen3]; omega)
        (by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hoth3 5 (by omega) (by omega) (by omega),
          hget2_lt 5 (by omega) (by omega), getReg_setReg_ne (by omega), h5])
        (by rw [getReg_setReg_ne (by omega)]; exact getReg_setReg_self (by omega) _)
        (getReg_setReg_self (by simp [r4, hlen3]; omega) _)
        (by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), h10_3])
      refine ⟨r', _, _, by simp [hlen', r5, r4, hlen3], h10', fun k hk => by
          rw [hoth' k hk, getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
            hoth3 k (by omega) (by omega) (by omega), hget2_lt k (by omega) (by omega), getReg_setReg_ne (by omega)],
        ?_, EvalSProg.whileNonEmpty_step (by rw [h9, List.replicate_succ]; simp) hevBody hevRest⟩
      rw [h6_1, hargLen] at *
      have hstep : 1 + (2 * (pairWord x ans).length + j + 2 + ((res2.time + 2 * D2.numRegs +
          (2 * (pairWord x ans).length + j + 1) + 7) + (t3 + (1 + 1)))) + 1 ≤
          2 * Tmax + 6 * (pairWord x ans).length + 3 * S + 2 * D2.numRegs + 2 * D3.numRegs + 40 := by omega
      have hmul : (rem + 1) * (2 * Tmax + 6 * (pairWord x ans).length + 3 * S + 2 * D2.numRegs + 2 * D3.numRegs + 40) =
          rem * (2 * Tmax + 6 * (pairWord x ans).length + 3 * S + 2 * D2.numRegs + 2 * D3.numRegs + 40) +
          (2 * Tmax + 6 * (pairWord x ans).length + 3 * S + 2 * D2.numRegs + 2 * D3.numRegs + 40) := Nat.succ_mul _ _
      omega

/-- Exact specification of `pSimOuterLoop D0 D2 D3`: executes up to `Q` query rounds, accumulating
all oracle answers of `tr` in reverse into reg `3`, in polynomial time. -/
theorem evalSProg_pSimOuterLoop {A : Oracle} {D0 D2 D3 : BQMachine} {Tmax S Q : Nat} {x : Word}
    {tr : List (Word × Bool)}
    (htrLen : tr.length ≤ Q)
    (htrSound : ∀ p ∈ tr, p.1.length ≤ S ∧ A p.1 = p.2)
    (hcall0 : ∀ k ≤ tr.length,
      let ans := (tr.take k).map Prod.snd
      ∃ f r, runDetFuel D0 A f (D0.initCfg (pairWord (pairWord x ans) [])) = some r ∧
        r.ans = decide (k < tr.length) ∧ r.time ≤ Tmax ∧ r.transcript = [])
    (hcall2 : ∀ k (hk : k < tr.length), ∀ j < S,
      let ans := (tr.take k).map Prod.snd
      ∃ f r, runDetFuel D2 A f (D2.initCfg (pairWord (pairWord x ans) (List.replicate j true))) = some r ∧
        r.ans = decide (j < (tr[k]'hk).1.length) ∧ r.time ≤ Tmax ∧ r.transcript = [])
    (hcall3 : ∀ k (hk : k < tr.length), ∀ j < S,
      let ans := (tr.take k).map Prod.snd
      ∃ f r, runDetFuel D3 A f (D3.initCfg (pairWord (pairWord x ans) (List.replicate j true))) = some r ∧
        r.ans = decide ((tr[k]'hk).1[j]? = some true) ∧ r.time ≤ Tmax ∧ r.transcript = []) :
    let stepCost := (S + 1) * (2 * Tmax + 12 * x.length + 6 * Q + 3 * S + 2 * D2.numRegs + 2 * D3.numRegs + 46) +
      Tmax + 2 * D0.numRegs + 12 * x.length + 14 * Q + 12 * S + 80
    ∀ (qRem k : Nat) (regs : List Word),
      k + qRem = Q → 16 ≤ regs.length →
      getReg regs 0 = x → getReg regs 1 = List.replicate S true →
      getReg regs 2 = List.replicate qRem true →
      getReg regs 3 = ((tr.take k).map Prod.snd).reverse →
      ∃ regs' t s trOut, regs'.length = regs.length ∧
        getReg regs' 0 = x ∧ getReg regs' 3 = (tr.map Prod.snd).reverse ∧
        t ≤ qRem * stepCost + 1 ∧
        EvalSProg A (pSimOuterLoop D0 D2 D3) regs (.cont regs' t s trOut) := by
  intro stepCost qRem
  induction qRem with
  | zero =>
      intro k regs hkQ _ h0 _ h2 h3
      have hkt : tr.take k = tr := List.take_of_length_le (by omega)
      exact ⟨regs, 1, regsSpace regs, [], rfl, h0, by rw [h3, hkt], by omega, EvalSProg.whileNonEmpty_nil h2⟩
  | succ qRem ih =>
      intro k regs hkQ hlen h0 h1 h2 h3
      let ans := (tr.take k).map Prod.snd
      have hansLen : ans.length ≤ Q := by simp [ans]; omega
      -- reverseProg 3 4 12
      obtain ⟨r1, t1, s1, hlen1, h4_1, -, hoth1, ht1, -, hev1⟩ :=
        evalSProg_reverseProg A 3 4 12 regs (by omega) (by omega) (by omega) (by omega)
      rw [h3, List.reverse_reverse] at h4_1
      have h0_1 : getReg r1 0 = x := by rw [hoth1 0 (by omega) (by omega), h0]
      have h1_1 : getReg r1 1 = List.replicate S true := by rw [hoth1 1 (by omega) (by omega), h1]
      have h2_1 : getReg r1 2 = List.replicate (qRem + 1) true := by rw [hoth1 2 (by omega) (by omega), h2]
      have h3_1 : getReg r1 3 = ans.reverse := by rw [hoth1 3 (by omega) (by omega), h3]
      -- pair 0 4 5; clear 8; pair 5 8 6
      let pXA := pairWord x ans
      let r2 := setReg r1 5 pXA
      have hev2 : EvalSProg A (.instr (.pair 0 4 5)) r1
          (.cont r2 (2 * x.length + ans.length + 2) (max (regsSpace r1) (regsSpace r2)) []) := by
        have hst := EvalSProg.straight (A := A) (i := .pair 0 4 5) rfl r1
        dsimp only [execStraight] at hst; rw [h0_1, h4_1] at hst; exact hst
      let r3 := setReg r2 8 []
      have hev3 : EvalSProg A (.instr (.clear 8)) r2 (.cont r3 1 (max (regsSpace r2) (regsSpace r3)) []) := by
        simpa [execStraight, r3] using EvalSProg.straight (A := A) (i := .clear 8) rfl r2
      have h5_3 : getReg r3 5 = pXA := by rw [getReg_setReg_ne (by omega)]; exact getReg_setReg_self (by omega) _
      have h8_3 : getReg r3 8 = [] := getReg_setReg_self (by simp [r2, hlen1]; omega) _
      let arg0 := pairWord pXA []
      let r4 := setReg r3 6 arg0
      have hev4 : EvalSProg A (.instr (.pair 5 8 6)) r3
          (.cont r4 (2 * pXA.length + 0 + 2) (max (regsSpace r3) (regsSpace r4)) []) := by
        simpa [execStraight, h5_3, h8_3, r4, arg0] using EvalSProg.straight (A := A) (i := .pair 5 8 6) rfl r3
      have hlen4 : r4.length = regs.length := by simp [r4, r3, r2, hlen1]
      have h6_4 : getReg r4 6 = arg0 := getReg_setReg_self (by simp [r3, r2, hlen1]; omega) _
      have hget4 : ∀ r, r ≠ 5 → r ≠ 6 → r ≠ 8 → getReg r4 r = getReg r1 r := fun r h5 h6 h8 => by
        rw [getReg_setReg_ne (Ne.symm h6), getReg_setReg_ne (Ne.symm h8), getReg_setReg_ne (Ne.symm h5)]
      -- subCall D0 16 6 7
      by_cases hkt : k < tr.length
      · obtain ⟨f0, res0, hrun0, hans0, ht0, -⟩ := hcall0 k (by omega)
        have hev5 := EvalSProg.subCall (A := A) (sub := D0) (baseReg := 16) (argReg := 6) (retReg := 7)
          (regs := r4) (by rw [h6_4]; exact hrun0)
        let r5 := setReg (clearRangeRegs r4 16 D0.numRegs) 7 [res0.ans]
        have hlen5 : r5.length = regs.length := by simp [r5, hlen4]
        have h7_5 : getReg r5 7 = [true] := by
          rw [← decide_eq_true hkt, ← hans0]; exact getReg_setReg_self (by simp [hlen4]; omega) _
        have hget5 : ∀ r < 16, r ≠ 7 → getReg r5 r = getReg r4 r := fun r hr1 hr2 => by
          rw [getReg_setReg_ne (Ne.symm hr2), getReg_clearRangeRegs_out _ _ _ _ (Or.inl hr1)]
        -- copy 1 9; clear 10
        have h1_5 : getReg r5 1 = List.replicate S true := by
          rw [hget5 1 (by omega) (by omega), hget4 1 (by omega) (by omega) (by omega), h1_1]
        let r6 := setReg r5 9 (List.replicate S true)
        have hev6 : EvalSProg A (.instr (.copy 1 9)) r5 (.cont r6 (S + 1) (max (regsSpace r5) (regsSpace r6)) []) := by
          simpa [execStraight, h1_5, r6] using EvalSProg.straight (A := A) (i := .copy 1 9) rfl r5
        let r7 := setReg r6 10 []
        have hev7 : EvalSProg A (.instr (.clear 10)) r6 (.cont r7 1 (max (regsSpace r6) (regsSpace r7)) []) := by
          simpa [execStraight, r7] using EvalSProg.straight (A := A) (i := .clear 10) rfl r6
        have hlen7 : r7.length = regs.length := by simp [r7, r6, hlen5]
        -- qReconLoop D2 D3
        let qk := (tr[k]'hkt).1
        have hqkMem : tr[k]'hkt ∈ tr := List.getElem_mem hkt
        have hqkS : qk.length ≤ S := (htrSound _ hqkMem).1
        have hAqk : A qk = (tr[k]'hkt).2 := (htrSound _ hqkMem).2
        obtain ⟨r8, t8, s8, hlen8, h10_8, hoth8, ht8, hev8⟩ :=
          evalSProg_qReconLoop (A := A) (D2 := D2) (D3 := D3) (Tmax := Tmax) (S := S) (x := x) (ans := ans) (q := qk)
            (hcall2 k hkt) (hcall3 k hkt) hqkS S 0 r7 (Nat.zero_add S) (by omega)
            (by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hget5 5 (by omega) (by omega),
              getReg_setReg_ne (by omega), h5_3])
            (by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hget5 8 (by omega) (by omega),
              getReg_setReg_ne (by omega), h8_3]; rfl)
            (by rw [getReg_setReg_ne (by omega)]; exact getReg_setReg_self (by omega) _)
            (by simpa using getReg_setReg_self (by simp [r6, hlen5]; omega) [])
        -- reverseProg 10 11 12
        obtain ⟨r9, t9, s9, hlen9, h11_9, -, hoth9, ht9, -, hev9⟩ :=
          evalSProg_reverseProg A 10 11 12 r8 (by omega) (by omega) (by omega) (by omega)
        rw [h10_8, List.reverse_reverse] at h11_9
        -- queryBranch 11 (push 3 true) (push 3 false)
        have h3_9 : getReg r9 3 = ans.reverse := by
          rw [hoth9 3 (by omega) (by omega), hoth8 3 (by omega), getReg_setReg_ne (by omega),
            getReg_setReg_ne (by omega), hget5 3 (by omega) (by omega),
            hget4 3 (by omega) (by omega) (by omega), h3_1]
        let r10 := setReg r9 3 (A qk :: ans.reverse)
        have hevQ : ∃ tQ sQ trQ, tQ ≤ 3 ∧
            EvalSProg A (.queryBranch 11 (.instr (.push 3 true)) (.instr (.push 3 false))) r9 (.cont r10 tQ sQ trQ) :=
                by
          cases hAb : A qk with
          | true =>
              have hp := EvalSProg.straight (A := A) (i := .push 3 true) rfl r9
              simp only [execStraight, h3_9] at hp
              exact ⟨1 + 1, _, _, by omega, EvalSProg.queryBranch_true_cont (pF := .instr (.push 3 false))
                (by rw [h11_9, hAb]) (by simpa [r10, hAb] using hp)⟩
          | false =>
              have hp := EvalSProg.straight (A := A) (i := .push 3 false) rfl r9
              simp only [execStraight, h3_9] at hp
              exact ⟨1 + 1 + 1, _, _, by omega, EvalSProg.queryBranch_false_cont (pT := .instr (.push 3 true))
                (by rw [h11_9, hAb]) (by simpa [r10, hAb] using hp)⟩
        obtain ⟨tQ, sQ, trQ, htQ, hev10⟩ := hevQ
        -- drop 2
        have h2_10 : getReg r10 2 = List.replicate (qRem + 1) true := by
          rw [getReg_setReg_ne (by omega), hoth9 2 (by omega) (by omega), hoth8 2 (by omega),
            getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hget5 2 (by omega) (by omega),
            hget4 2 (by omega) (by omega) (by omega), h2_1]
        let r11 := setReg r10 2 (List.replicate qRem true)
        have hev11 : EvalSProg A (.instr (.drop 2)) r10 (.cont r11 1 (max (regsSpace r10) (regsSpace r11)) []) := by
          simpa [execStraight, h2_10, List.replicate_succ, r11] using EvalSProg.straight (A := A) (i := .drop 2) rfl r10
        have hevIf := EvalSProg.ifHead_true_cont (pF := .instr (.clear 2)) h7_5
          (hev6.seq_cont (hev7.seq_cont (hev8.seq_cont (hev9.seq_cont (hev10.seq_cont hev11)))))
        have hevBody := hev1.seq_cont (hev2.seq_cont (hev3.seq_cont (hev4.seq_cont (hev5.seq_cont hevIf))))
        have h3_11 : getReg r11 3 = ((tr.take (k + 1)).map Prod.snd).reverse := by
          rw [getReg_setReg_ne (by omega), getReg_setReg_self (by simp [hlen9, hlen8, hlen7]; omega), hAqk]
          rw [List.take_add_one, List.getElem?_eq_getElem hkt, Option.toList_some, List.map_append, List.map_singleton,
            List.reverse_append, List.reverse_singleton, List.singleton_append]
        obtain ⟨r', t', s', trR, hlen', h0', h3', ht', hevRest⟩ := ih (k + 1) r11 (by omega)
          (by simp [r11, r10, hlen9, hlen8, hlen7]; omega)
          (by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hoth9 0 (by omega) (by omega),
            hoth8 0 (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
            hget5 0 (by omega) (by omega), hget4 0 (by omega) (by omega) (by omega), h0_1])
          (by rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), hoth9 1 (by omega) (by omega),
            hoth8 1 (by omega), getReg_setReg_ne (by omega), getReg_setReg_ne (by omega), h1_5])
          (getReg_setReg_self (by simp [r10, hlen9, hlen8, hlen7]; omega) _)
          h3_11
        have hstepB : 1 + (t1 + (2 * x.length + ans.length + 2 + (1 + (2 * pXA.length + 0 + 2 +
            ((res0.time + 2 * D0.numRegs + (getReg r4 6).length + 7) +
            (1 + (S + 1 + (1 + (t8 + (t9 + (tQ + 1))))))))))) + 1 ≤ stepCost := by
          rw [h6_4]
          have hp1 : pXA.length = 2 * x.length + ans.length + 1 := pairWord_length x ans
          have hp2 : arg0.length = 2 * pXA.length + 1 := by simp [arg0]
          have ht1' : t1 ≤ 4 * Q + 4 := by
            simp only [h3, List.length_reverse] at ht1; dsimp only [ans] at hansLen; omega
          have ht9' : t9 ≤ 4 * S + 4 := by
            simp only [h10_8, List.length_reverse] at ht9; omega
          have hmul1 : S * (2 * Tmax + 6 * (pairWord x ans).length + 3 * S + 2 * D2.numRegs + 2 * D3.numRegs + 40) ≤
              (S + 1) * (2 * Tmax + 12 * x.length + 6 * Q + 3 * S + 2 * D2.numRegs + 2 * D3.numRegs + 46) := by
            exact Nat.mul_le_mul (by omega) (by dsimp only [pXA] at hp1; omega)
          dsimp only [stepCost]; omega
        have hmulQ : (qRem + 1) * stepCost = qRem * stepCost + stepCost := Nat.succ_mul _ _
        have hstep := EvalSProg.whileNonEmpty_step (by rw [h2, List.replicate_succ]; simp) hevBody hevRest
        exact ⟨r', _, _, _, by simp [hlen', r11, r10, hlen9, hlen8, hlen7], h0', h3', by omega, hstep⟩
      · -- k ≥ tr.length: tr.take k = tr; D0 returns false -> clear 2 -> exit!
        have hkt' : tr.take k = tr := List.take_of_length_le (by omega)
        have hansEq : ans = (tr.take tr.length).map Prod.snd := by
          dsimp only [ans]; rw [hkt', List.take_length]
        obtain ⟨f0, res0, hrun0, hans0, ht0, -⟩ := hcall0 tr.length le_rfl
        have hrun0' : runDetFuel D0 A f0 (D0.initCfg (getReg r4 6)) = some res0 := by
          rw [h6_4]; simpa [arg0, pXA, hansEq] using hrun0
        have hev5 := EvalSProg.subCall (A := A) (sub := D0) (baseReg := 16) (argReg := 6) (retReg := 7)
          (regs := r4) hrun0'
        let r5 := setReg (clearRangeRegs r4 16 D0.numRegs) 7 [res0.ans]
        have hlen5 : r5.length = regs.length := by simp [r5, hlen4]
        have h7_5 : getReg r5 7 = [false] := by
          have : decide (tr.length < tr.length) = false := decide_eq_false (Nat.lt_irrefl _)
          rw [← this, ← hans0]; exact getReg_setReg_self (by simp [hlen4]; omega) _
        let r6 := setReg r5 2 []
        have hev6 : EvalSProg A (.instr (.clear 2)) r5 (.cont r6 1 (max (regsSpace r5) (regsSpace r6)) []) := by
          simpa [execStraight, r6] using EvalSProg.straight (A := A) (i := .clear 2) rfl r5
        have hevIf := EvalSProg.ifHead_false_cont
          (pT := seqList [.instr (.copy 1 9), .instr (.clear 10), qReconLoop D2 D3, reverseProg 10 11 12,
            .queryBranch 11 (.instr (.push 3 true)) (.instr (.push 3 false)), .instr (.drop 2)])
          (by intro rr; rw [h7_5]; simp) hev6
        have hevBody := hev1.seq_cont (hev2.seq_cont (hev3.seq_cont (hev4.seq_cont (hev5.seq_cont hevIf))))
        have hevExit := EvalSProg.whileNonEmpty_nil (A := A) (r := 2) (body := seqList [
            reverseProg 3 4 12, .instr (.pair 0 4 5), .instr (.clear 8), .instr (.pair 5 8 6),
            .subCall D0 16 6 7, .ifHead 7 (seqList [.instr (.copy 1 9), .instr (.clear 10),
              qReconLoop D2 D3, reverseProg 10 11 12,
              .queryBranch 11 (.instr (.push 3 true)) (.instr (.push 3 false)), .instr (.drop 2)])
              (.instr (.clear 2))]) (getReg_setReg_self (regs := r5) (by omega) [])
        have hstepB : 1 + (t1 + (2 * x.length + ans.length + 2 + (1 + (2 * pXA.length + 0 + 2 +
            ((res0.time + 2 * D0.numRegs + (getReg r4 6).length + 7) + (1 + 1 + 1)))))) + 1 + 1 ≤
            (qRem + 1) * stepCost + 1 := by
          rw [h6_4]
          have hp1 : pXA.length = 2 * x.length + ans.length + 1 := pairWord_length x ans
          have hp2 : arg0.length = 2 * pXA.length + 1 := by simp [arg0]
          have ht1' : t1 ≤ 4 * Q + 4 := by
            simp only [h3, List.length_reverse] at ht1; dsimp only [ans] at hansLen; omega
          have h1sc : stepCost ≤ (qRem + 1) * stepCost := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
          dsimp only [stepCost] at h1sc ⊢; omega
        refine ⟨r6, _, _, _, by simp [r6, hlen5], ?_, ?_, hstepB,
          EvalSProg.whileNonEmpty_step (by rw [h2, List.replicate_succ]; simp) hevBody hevExit⟩
        · rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
            getReg_clearRangeRegs_out _ _ _ _ (Or.inl (by omega)), hget4 0 (by omega) (by omega) (by omega), h0_1]
        · rw [getReg_setReg_ne (by omega), getReg_setReg_ne (by omega),
            getReg_clearRangeRegs_out _ _ _ _ (Or.inl (by omega)), hget4 3 (by omega) (by omega) (by omega), h3_1,
            ← hkt']

/-- **Forward half of Book (1981) Theorem 4.1 (`P = PSPACE → ∀ A, PQUERY(A) ⊆ P(A)`):**
if every `InPSPACE0` language lies in `InP0`, then every `InDPBQ A` language lies in `InP A`. -/
theorem book81_pquery_subset_p_of_p_eq_pspace
    (hEq : ∀ L : Word → Bool, InP0 L ↔ InPSPACE0 L) {A : Oracle} {L : Word → Bool}
    (hL : InDPBQ A L) : InP A L := by
  obtain ⟨M, Sfn, Qfn, hDet, hwf, ⟨cS, kS, hS⟩, ⟨cQ, kQ, hQ⟩, hrun⟩ := hL
  -- Obtain oracle-free P0 deciders for all four modes of replayLang, then stripQueries!
  have hP0 : ∀ mode : Fin 4, InP0 (replayLang hwf cS kS mode) := fun m =>
    (hEq _).mpr (replayLang_inPSPACE0 hwf cS kS m)
  obtain ⟨M0, T0, hDet0, hwf0, ⟨c0, e0, hT0⟩, hR0⟩ := hP0 ⟨0, by omega⟩
  obtain ⟨M1, T1, hDet1, hwf1, ⟨c1, e1, hT1⟩, hR1⟩ := hP0 ⟨1, by omega⟩
  obtain ⟨M2, T2, hDet2, hwf2, ⟨c2, e2, hT2⟩, hR2⟩ := hP0 ⟨2, by omega⟩
  obtain ⟨M3, T3, hDet3, hwf3, ⟨c3, e3, hT3⟩, hR3⟩ := hP0 ⟨3, by omega⟩
  let D0 := M0.stripQueries; let D1 := M1.stripQueries
  let D2 := M2.stripQueries; let D3 := M3.stripQueries
  have hV := validDet_pSimProg cS kS cQ kQ (M0.stripQueries_isDet hDet0) (M0.stripQueries_wellFormed hwf0)
    (M1.stripQueries_isDet hDet1) (M1.stripQueries_wellFormed hwf1)
    (M2.stripQueries_isDet hDet2) (M2.stripQueries_wellFormed hwf2)
    (M3.stripQueries_isDet hDet3) (M3.stripQueries_wellFormed hwf3)
  let R := pSimNumRegs D0 D1 D2 D3
  let S : Nat → Nat := fun n => cS * (n + 1) ^ kS
  let Q : Nat → Nat := fun n => cQ * (n + 1) ^ kQ
  let argMax : Nat → Nat := fun n => 4 * n + 2 * Q n + S n + 4
  let cM := max c0 (max c1 (max c2 c3))
  let eM := max e0 (max e1 (max e2 e3))
  let Tmax : Nat → Nat := fun n => cM * (argMax n + 1) ^ eM
  let stepCost : Nat → Nat := fun n =>
    (S n + 1) * (2 * Tmax n + 12 * n + 6 * Q n + 3 * S n + 2 * D2.numRegs + 2 * D3.numRegs + 46) +
      Tmax n + 2 * D0.numRegs + 12 * n + 14 * Q n + 12 * S n + 80
  let pTime : Nat → Nat := fun n =>
    ((kS + 1) * (16 * (n + 2) ^ (kS + 1) + 16) + 8 * (cS + 1) * ((n + 1) ^ kS + 1) + n + cS + 14) +
    ((kQ + 1) * (16 * (n + 2) ^ (kQ + 1) + 16) + 8 * (cQ + 1) * ((n + 1) ^ kQ + 1) + n + cQ + 14) +
    (Q n * stepCost n + 1) + (4 * Q n + 4) + (2 * n + Q n + 2) + 1 + (4 * n + 2 * Q n + 4) +
    (Tmax n + 2 * D1.numRegs + argMax n + 7) + 4
  have hPoly : PolyBound pTime := by
    have hS_pb : PolyBound S := ⟨cS, kS, fun _ => le_rfl⟩
    have hQ_pb : PolyBound Q := ⟨cQ, kQ, fun _ => le_rfl⟩
    have hArg_pb : PolyBound argMax :=
      polyBound_add (polyBound_add (polyBound_add (polyBound_mul (polyBound_const 4) polyBound_id)
        (polyBound_mul (polyBound_const 2) hQ_pb)) hS_pb) (polyBound_const 4)
    have hTmax_pb : PolyBound Tmax := polyBound_comp (f := fun m => cM * (m + 1) ^ eM) ⟨cM, eM, fun _ => le_rfl⟩ hArg_pb
    have hSC_pb : PolyBound stepCost := by
      have ha := polyBound_add hS_pb (polyBound_const 1)
      have hb := polyBound_add (polyBound_add (polyBound_add (polyBound_add (polyBound_mul (polyBound_const 2) hTmax_pb)
        (polyBound_mul (polyBound_const 12) polyBound_id)) (polyBound_mul (polyBound_const 6) hQ_pb))
        (polyBound_mul (polyBound_const 3) hS_pb)) (polyBound_const (2 * D2.numRegs + 2 * D3.numRegs + 46))
      have hc := polyBound_add (polyBound_add (polyBound_add (polyBound_add hTmax_pb
        (polyBound_mul (polyBound_const 12) polyBound_id)) (polyBound_mul (polyBound_const 14) hQ_pb))
        (polyBound_mul (polyBound_const 12) hS_pb)) (polyBound_const (2 * D0.numRegs + 80))
      exact polyBound_mono (polyBound_add (polyBound_mul ha hb) hc) (fun n => by
        dsimp only [stepCost]
        have hmul : (S n + 1) * (2 * Tmax n + 12 * n + 6 * Q n + 3 * S n + 2 * D2.numRegs + 2 * D3.numRegs + 46) ≤
            (S n + 1) * (2 * Tmax n + 12 * n + 6 * Q n + 3 * S n + (2 * D2.numRegs + 2 * D3.numRegs + 46)) :=
          Nat.mul_le_mul_left _ (by omega)
        omega)
    have hpS := polyBound_polyUnaryTime cS kS; have hpQ := polyBound_polyUnaryTime cQ kQ
    have hrest : PolyBound (fun n => (Q n * stepCost n + 1) + (4 * Q n + 4) + (2 * n + Q n + 2) + 1 +
        (4 * n + 2 * Q n + 4) + (Tmax n + 2 * D1.numRegs + argMax n + 7) + 4) :=
      polyBound_add (polyBound_add (polyBound_add (polyBound_add (polyBound_add (polyBound_add
        (polyBound_add (polyBound_mul hQ_pb hSC_pb) (polyBound_const 1))
        (polyBound_add (polyBound_mul (polyBound_const 4) hQ_pb) (polyBound_const 4)))
        (polyBound_add (polyBound_add (polyBound_mul (polyBound_const 2) polyBound_id) hQ_pb) (polyBound_const 2)))
        (polyBound_const 1))
        (polyBound_add (polyBound_add (polyBound_mul (polyBound_const 4) polyBound_id) (polyBound_mul
            (polyBound_const 2) hQ_pb)) (polyBound_const 4)))
        (polyBound_add (polyBound_add (polyBound_add hTmax_pb (polyBound_const (2 * D1.numRegs))) hArg_pb)
            (polyBound_const 7)))
        (polyBound_const 4)
    exact polyBound_mono (polyBound_add (polyBound_add hpS hpQ) hrest) (fun n => by dsimp [pTime]; omega)
  refine ⟨compileMachine R (pSimProg cS kS cQ kQ D0 D1 D2 D3), pTime,
    compileMachine_isDet _ _ (validDet_isDet hV),
    compileMachine_wellFormed (by dsimp [R, pSimNumRegs]; omega) (validDet_wellScoped hV), hPoly, fun x => ?_⟩
  obtain ⟨fuelM, rM, hrunM, hansM, hspM, hqM⟩ := hrun x
  have hspM' : rM.peakSpace ≤ S x.length := le_trans hspM (hS x.length)
  have hqM' : rM.transcript.length ≤ Q x.length := le_trans hqM (hQ x.length)
  have htrSound : ∀ p ∈ rM.transcript, p.1.length ≤ S x.length ∧ A p.1 = p.2 := fun p hp => by
    have := (runDetFuel_bounds hrunM).2.2.2 p hp; exact ⟨le_trans this.1 hspM', this.2⟩
  -- Helper: bound T_i u.length ≤ Tmax x.length whenever u.length ≤ argMax x.length
  have hTb : ∀ (ci ei : Nat) (u : Word), ci ≤ cM → ei ≤ eM → u.length ≤ argMax x.length →
      ci * (u.length + 1) ^ ei ≤ Tmax x.length := fun ci ei u hci hei hu => by
    calc ci * (u.length + 1) ^ ei ≤ cM * (u.length + 1) ^ ei := Nat.mul_le_mul_right _ hci
      _ ≤ cM * (argMax x.length + 1) ^ ei := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ ≤ cM * (argMax x.length + 1) ^ eM := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hei)
  have hcallMode : ∀ (M_i : BQMachine) (T_i : Nat → Nat) (ci ei : Nat) (m : Fin 4) (k : Nat) (idx : Word),
      (∀ u, ∃ f r,
          runDetFuel M_i emptyOracle f (M_i.initCfg u) = some r ∧ r.ans = replayLang hwf cS kS m u ∧ r.time ≤
              T_i u.length) →
      (∀ n, T_i n ≤ ci * (n + 1) ^ ei) → ci ≤ cM → ei ≤ eM → k ≤ rM.transcript.length → idx.length ≤ S x.length →
      let ans := (rM.transcript.take k).map Prod.snd
      ∃ f r, runDetFuel M_i.stripQueries A f (M_i.stripQueries.initCfg (pairWord (pairWord x ans) idx)) = some r ∧
        r.ans = replayExpected m rM.ans rM.transcript ans idx ∧ r.time ≤ Tmax x.length ∧ r.transcript = [] :=
    fun M_i T_i ci ei m k idx hRi hTi hci hei hk hidx => by
      dsimp only; let u := pairWord (pairWord x ((rM.transcript.take k).map Prod.snd)) idx
      obtain ⟨f, r, hr, ha, ht⟩ := hRi u
      have hpre : ∃ rem, rM.transcript.map Prod.snd = (rM.transcript.take k).map Prod.snd ++ rem :=
        ⟨(rM.transcript.drop k).map Prod.snd, by rw [← List.map_append, List.take_append_drop]⟩
      have hcor := replayLang_correct hDet hwf cS kS m (idx := idx) hrunM hspM' hpre
      have huLe : u.length ≤ argMax x.length := by
        simp only [u, pairWord_length, List.length_map, List.length_take, argMax]; omega
      exact ⟨f, ⟨r.ans, r.time, r.peakSpace, []⟩, runDetFuel_stripQueries hr, by rw [ha, hcor],
        le_trans ht (le_trans (hTi u.length) (hTb ci ei u hci hei huLe)), rfl⟩
  have hcall0 : ∀ k ≤ rM.transcript.length,
      let ans := (rM.transcript.take k).map Prod.snd
      ∃ f r, runDetFuel D0 A f (D0.initCfg (pairWord (pairWord x ans) [])) = some r ∧
        r.ans = decide (k < rM.transcript.length) ∧ r.time ≤ Tmax x.length ∧ r.transcript = [] := fun k hk => by
    obtain ⟨f, r, hr, ha, ht, htr⟩ := hcallMode M0 T0 c0 e0 ⟨0, by omega⟩ k [] hR0 hT0
      (le_max_left _ _) (le_max_left _ _) hk (Nat.zero_le _)
    refine ⟨f, r, hr, ha.trans ?_, ht, htr⟩
    unfold replayExpected; simp only [List.length_map, List.length_take, Nat.min_eq_left hk]
    cases hd : rM.transcript.drop k with
    | nil => have := List.drop_eq_nil_iff.mp hd; simp [decide_eq_false (by omega : ¬ k < rM.transcript.length)]
    | cons _ _ =>
        have : k < rM.transcript.length := by
          by_contra hc; push Not at hc; rw [List.drop_eq_nil_of_le hc] at hd; cases hd
        simp [replayQueryAnswer, decide_eq_true this]
  have hcall2 : ∀ k (hk : k < rM.transcript.length), ∀ j < S x.length,
      let ans := (rM.transcript.take k).map Prod.snd
      ∃ f r, runDetFuel D2 A f (D2.initCfg (pairWord (pairWord x ans) (List.replicate j true))) = some r ∧
        r.ans = decide (j < (rM.transcript[k]'hk).1.length) ∧ r.time ≤ Tmax x.length ∧ r.transcript = [] :=
            fun k hk j hj => by
    obtain ⟨f, r, hr, ha, ht, htr⟩ := hcallMode M2 T2 c2 e2 ⟨2, by omega⟩ k (List.replicate j true) hR2 hT2
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) (Nat.le_of_lt hk) (by simp; omega)
    refine ⟨f, r, hr, ha.trans ?_, ht, htr⟩
    unfold replayExpected; simp only [List.length_map, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk),
      List.drop_eq_getElem_cons hk, replayQueryAnswer, List.length_replicate]
  have hcall3 : ∀ k (hk : k < rM.transcript.length), ∀ j < S x.length,
      let ans := (rM.transcript.take k).map Prod.snd
      ∃ f r, runDetFuel D3 A f (D3.initCfg (pairWord (pairWord x ans) (List.replicate j true))) = some r ∧
        r.ans = decide ((rM.transcript[k]'hk).1[j]? = some true) ∧ r.time ≤ Tmax x.length ∧ r.transcript = [] :=
            fun k hk j hj => by
    obtain ⟨f, r, hr, ha, ht, htr⟩ := hcallMode M3 T3 c3 e3 ⟨3, by omega⟩ k (List.replicate j true) hR3 hT3
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) (Nat.le_of_lt hk) (by simp; omega)
    refine ⟨f, r, hr, ha.trans ?_, ht, htr⟩
    unfold replayExpected; simp only [List.length_map, List.length_take, Nat.min_eq_left (Nat.le_of_lt hk),
      List.drop_eq_getElem_cons hk, replayQueryAnswer, List.length_replicate]
  -- Execute pSimProg from initRegs R x
  let regs0 := initRegs R x
  have hR16 : 16 ≤ R := by dsimp [R, pSimNumRegs]; omega
  have hlen0 : regs0.length = R := initRegs_length R x
  have h0_0 : getReg regs0 0 = x := getReg_initRegs_zero (by omega) x
  have h3_0 : getReg regs0 3 = [] := getReg_initRegs_succ R x 2
  obtain ⟨r1, t1, s1, hlen1, h1_1, -, -, -, -, hoth1, -, ht1, -, hev1⟩ :=
    evalSProg_polyUnaryProg A cS kS 0 1 12 13 14 15 regs0 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [h0_0] at h1_1 ht1
  have h0_1 : getReg r1 0 = x := by rw [hoth1 0 (by omega) (by omega) (by omega) (by omega) (by omega), h0_0]
  obtain ⟨r2, t2, s2, hlen2, h2_2, -, -, -, -, hoth2, -, ht2, -, hev2⟩ :=
    evalSProg_polyUnaryProg A cQ kQ 0 2 12 13 14 15 r1 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [h0_1] at h2_2 ht2
  obtain ⟨r3, t3, s3, tr3, hlen3, h0_3, h3_3, ht3, hev3⟩ :=
    evalSProg_pSimOuterLoop (A := A) (D0 := D0) (D2 := D2) (D3 := D3) (Tmax := Tmax x.length)
      (S := S x.length) (Q := Q x.length) (x := x) (tr := rM.transcript)
      hqM' htrSound hcall0 hcall2 hcall3 (Q x.length) 0 r2 (Nat.zero_add _) (by omega)
      (by rw [hoth2 0 (by omega) (by omega) (by omega) (by omega) (by omega), h0_1])
      (by rw [hoth2 1 (by omega) (by omega) (by omega) (by omega) (by omega), h1_1])
      h2_2 (by rw [hoth2 3 (by omega) (by omega) (by omega) (by omega) (by omega),
        hoth1 3 (by omega) (by omega) (by omega) (by omega) (by omega), h3_0]; rfl)
  -- Epilogue: reverseProg 3 4 12; pair 0 4 5; clear 8; pair 5 8 6; subCall D1 16 6 7; ifHead 7 halt
  obtain ⟨r4, t4, s4, hlen4, h4_4, -, hoth4, ht4, -, hev4⟩ :=
    evalSProg_reverseProg A 3 4 12 r3 (by omega) (by omega) (by omega) (by omega)
  rw [h3_3, List.reverse_reverse] at h4_4
  let ansAll := rM.transcript.map Prod.snd
  have h0_4 : getReg r4 0 = x := by rw [hoth4 0 (by omega) (by omega), h0_3]
  let pXA := pairWord x ansAll
  let r5 := setReg r4 5 pXA
  have hev5 : EvalSProg A (.instr (.pair 0 4 5)) r4
      (.cont r5 (2 * x.length + ansAll.length + 2) (max (regsSpace r4) (regsSpace r5)) []) := by
    simpa [execStraight, h0_4, h4_4, r5, pXA, ansAll] using EvalSProg.straight (A := A) (i := .pair 0 4 5) rfl r4
  let r6 := setReg r5 8 []
  have hev6 : EvalSProg A (.instr (.clear 8)) r5 (.cont r6 1 (max (regsSpace r5) (regsSpace r6)) []) := by
    simpa [execStraight, r6] using EvalSProg.straight (A := A) (i := .clear 8) rfl r5
  have h5_6 : getReg r6 5 = pXA := by rw [getReg_setReg_ne (by omega)]; exact getReg_setReg_self (by omega) _
  have h8_6 : getReg r6 8 = [] := getReg_setReg_self (by simp [r5, hlen4, hlen3, hlen2, hlen1, hlen0]; omega) _
  let arg1 := pairWord pXA []
  let r7 := setReg r6 6 arg1
  have hev7 : EvalSProg A (.instr (.pair 5 8 6)) r6
      (.cont r7 (2 * pXA.length + 0 + 2) (max (regsSpace r6) (regsSpace r7)) []) := by
    simpa [execStraight, h5_6, h8_6, r7, arg1] using EvalSProg.straight (A := A) (i := .pair 5 8 6) rfl r6
  have h6_7 : getReg r7 6 = arg1 := getReg_setReg_self (by simp [r6, r5, hlen4, hlen3, hlen2, hlen1, hlen0]; omega) _
  obtain ⟨f1, res1, hrun1, hans1, ht1'⟩ := hR1 arg1
  have hcor1 := replayLang_correct hDet hwf cS kS ⟨1, by omega⟩ (ans := ansAll) (idx := []) hrunM hspM' ⟨[],
      by simp [ansAll]⟩
  have hexp1 : replayExpected ⟨1, by omega⟩ rM.ans rM.transcript ansAll [] = L x := by
    unfold replayExpected; simp [ansAll, hansM]
  have hrun1' := runDetFuel_stripQueries (A := A) hrun1
  have hev8 := EvalSProg.subCall (A := A) (sub := D1) (baseReg := 16) (argReg := 6) (retReg := 7)
    (regs := r7) (by rw [h6_7]; exact hrun1')
  let r8 := setReg (clearRangeRegs r7 16 D1.numRegs) 7 [res1.ans]
  have h7_8 : getReg r8 7 = [L x] := by
    rw [← hexp1, ← hcor1, ← hans1]
    exact getReg_setReg_self (by simp [r7, r6, r5, hlen4, hlen3, hlen2, hlen1, hlen0]; omega) _
  have hevHalt : ∃ tH sH, tH ≤ 3 ∧
      EvalSProg A (.ifHead 7 (.instr (.halt true)) (.instr (.halt false))) r8 (.halted (L x) tH sH []) := by
    cases hLx : L x with
    | true => exact ⟨2, _, by omega, EvalSProg.ifHead_true_halt (by rw [h7_8, hLx]) (EvalSProg.halt A true r8)⟩
    | false =>
        exact ⟨2, _, by omega,
          EvalSProg.ifHead_false_halt (by intro rr; rw [h7_8, hLx]; simp) (EvalSProg.halt A false r8)⟩
  obtain ⟨tH, sH, htH, hev9⟩ := hevHalt
  obtain ⟨fuelAll, hevAll⟩ := hev1.seq_halt (hev2.seq_halt (hev3.seq_halt (hev4.seq_halt
    (hev5.seq_halt (hev6.seq_halt (hev7.seq_halt (hev8.seq_halt hev9)))))))
  obtain ⟨fuel', res', hrun', hans', htime', -, -⟩ := runDetFuel_compileMachine_of_evalSProg hV hevAll
  refine ⟨fuel', res', hrun', hans', le_trans htime' ?_⟩
  dsimp only; rw [h6_7]
  have haLen : ansAll.length ≤ Q x.length := by simp [ansAll]; omega
  have hp1 : pXA.length = 2 * x.length + ansAll.length + 1 := pairWord_length x ansAll
  have hp2 : arg1.length = 2 * pXA.length + 1 := by simp [arg1]
  have harg1Le : arg1.length ≤ argMax x.length := by dsimp [argMax]; omega
  have ht1'' : res1.time ≤ Tmax x.length :=
    le_trans ht1' (le_trans (hT1 arg1.length) (hTb c1 e1 arg1
      (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans (le_max_left _ _) (le_max_right _ _)) harg1Le))
  have ht4' : t4 ≤ 4 * Q x.length + 4 := by
    simp only [h3_3, List.length_reverse] at ht4; dsimp only [ansAll] at haLen; omega
  dsimp only [pTime, stepCost, S, Q] at *
  omega

/-- **Book (1981) Flagship Theorem 1 (`P = PSPACE ↔ ∀ A, P(A) = PQUERY(A)`):**
unrelativized `P = PSPACE` holds if and only if deterministic polynomial time coincides with
deterministic bounded-query polynomial space relative to every oracle `A`. -/
theorem book81_P_eq_PSPACE_iff_all_oracle_P_eq_PQUERY :
    (∀ L : Word → Bool, InP0 L ↔ InPSPACE0 L) ↔
      (∀ (A : Oracle) (L : Word → Bool), InP A L ↔ InDPBQ A L) := by
  constructor
  · intro hEq A L
    exact ⟨inP_subset_inDPBQ, book81_pquery_subset_p_of_p_eq_pspace hEq⟩
  · exact book81_P_eq_PSPACE_of_all_oracle_P_eq_PQUERY

end PNP.Book81PositiveRelCore
