/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.VLAndVNLMachineCore

/-!
# `NLMachine` Oracles & Bounded Reachability Verification (`nlVerifyReachBlock`, `NLVertexOracle`)

This module builds directly atop `PNP.VLVNLSecondOrder` machine primitives in
`PNP.VLAndVNLMachineCore` to establish:

1. **Deterministic Step & Acceptance `LSBitOracle`s (`lsAcceptCfgOracle`, `lsNLStepOracle`):**
   - Uniform single-step, equality, and accepting-configuration verification for any
     `M : NLMachine` in deterministic `O(log n)` space via `lsPowNBlock`, `lsDecodeAt`, and
     `lsEncodeAt`.
2. **Reachability Verification & Bounded-Domain Vertex Oracles:**
   - Self-certifying nondeterministic path verification (`nlVerifyReachBlock`), graph counting
     helpers (`countNatLt`), and bounded-domain vertex query oracles (`NLVertexOracle`,
     `nlEqRegOracle`, `nlStepFilterOracle`) supporting Immerman–Szelepcsényi inductive counting
     and `nlEvalConnBlock` in `PNP.VLAndVNLWitnessingBase`.

All definitions and proofs are constructive and sorry-free.
-/

namespace PNP.VLVNLSecondOrder

open PNP.ParisWilkieAC0FregeIndependence

/-! ## Section 1: Deterministic `NLMachine` Step & Acceptance `LSBitOracle`s -/

/-- Minimum space exponent for `lsAcceptCfgOracle M`. -/
def lsAcceptExp (M : NLMachine) : Nat :=
  max (M.spaceExp + 1) (M.spaceExp * M.numRegs + Nat.log2 M.prog.length + 2)

private def lsAcceptScan (rPc rIdx outReg : Nat) : List NLInstr → List LSInstr
  | [] => []
  | ins :: rest =>
      let hit := match ins with | .det (.halt true) => lsIfEq rPc rIdx [.setConst outReg 1 1] [] | _ => []
      lsSeq hit (lsSeq [.inc rIdx 1] (lsAcceptScan rPc rIdx outReg rest))

private theorem lsAcceptScan_valid {r base rPc rIdx outReg : Nat} (hr : 1 ≤ r) (hpc : rPc < r) (hidx : rIdx < r)
    (hout : outReg < r) (hpI : base ≤ rIdx) (hpO : base ≤ outReg) :
    ∀ prog, LSBlockValid r base (lsAcceptScan rPc rIdx outReg prog)
  | [] => fun _ h => by cases h
  | ins :: rest => by
      have hHit : LSBlockValid r base
          (match ins with | .det (.halt true) => lsIfEq rPc rIdx [.setConst outReg 1 1] [] | _ => []) := by
        cases ins with
        | nondetBranch _ _ => exact fun _ h => by cases h
        | det i => cases i with
          | halt b => cases b with
            | false => exact fun _ h => by cases h
            | true =>
                exact lsBlockValid_ifEq hr hpc hidx
                  (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact ⟨by simp [LSInstr.valid, hout], rfl,
                    by simp [LSInstr.preservesBelow, hpO]⟩)
                  (fun _ h => by cases h)
          | _ => exact fun _ h => by cases h
      exact lsBlockValid_seq hHit (lsBlockValid_seq (fun _ h => by
        rcases List.mem_singleton.mp h with rfl
        exact ⟨by simp [LSInstr.valid, hidx], rfl, by simp [LSInstr.preservesBelow, hpI]⟩)
        (lsAcceptScan_valid hr hpc hidx hout hpI hpO rest))

private def isAcceptProgAt (prog : List NLInstr) (pc pc0 : Nat) : Bool :=
  (List.range prog.length).any fun i =>
    decide (pc = pc0 + i) && (match prog[i]? with | some (.det (.halt true)) => true | _ => false)

private theorem lsReaches_acceptScan {P : List LSInstr} {r B off rPc rIdx outReg : Nat} {x : Word}
    (hB : 0 < B) (hB2 : 2 ≤ B) (hpc : rPc < r) (hidx : rIdx < r) (hout : outReg < r)
    (hnePI : rPc ≠ rIdx) (hnePO : rPc ≠ outReg) (hneIO : rIdx ≠ outReg) :
    ∀ (prog : List NLInstr) (pc0 : Nat) (acc : Bool) {regs : Nat → Nat},
      ValidRegs B r regs → regs outReg = (if acc then 1 else 0) → regs rIdx = pc0 → pc0 + prog.length < B →
      LSBlockAt P off (lsAcceptScan rPc rIdx outReg prog) →
      off + (lsAcceptScan rPc rIdx outReg prog).length < P.length →
      ∃ regs', LSReaches P r B x off regs (off + (lsAcceptScan rPc rIdx outReg prog).length) regs' ∧
        ValidRegs B r regs' ∧ regs' outReg = (if (acc || isAcceptProgAt prog (regs rPc) pc0) then 1 else 0) ∧
        ∀ j, j ≠ rIdx → j ≠ outReg → regs' j = regs j
  | [], pc0, acc, regs, hvr, hout0, _, _, _, _ => by
      refine ⟨regs, lsReaches_refl _ _ _ _ _ _, hvr, ?_, fun _ _ _ => rfl⟩
      simp [isAcceptProgAt, hout0]
  | ins :: rest, pc0, acc, regs, hvr, hout0, hidx0, hlenB, hAt, hEx => by
      let hit := match ins with | .det (.halt true) => lsIfEq rPc rIdx [.setConst outReg 1 1] [] | _ => []
      let hbit := decide (regs rPc = pc0) && (match ins with | .det (.halt true) => true | _ => false)
      have hHit : ∃ rg1, LSReaches P r B x off regs (off + hit.length) rg1 ∧ ValidRegs B r rg1 ∧
          rg1 outReg = (if (acc || hbit) then 1 else 0) ∧ ∀ j, j ≠ outReg → rg1 j = regs j := by
        cases ins with
        | nondetBranch _ _ => exact ⟨regs, lsReaches_refl _ _ _ _ _ _, hvr, by simp [hbit, hout0], fun _ _ => rfl⟩
        | det i => cases i with
          | halt b => cases b with
            | false => exact ⟨regs, lsReaches_refl _ _ _ _ _ _, hvr, by simp [hbit, hout0], fun _ _ => rfl⟩
            | true =>
                have hAtHit : LSBlockAt P off (lsIfEq rPc rIdx [.setConst outReg 1 1] []) :=
                  lsBlockAt_seq_left hAt
                have hExH : off + (lsIfEq rPc rIdx [.setConst outReg 1 1] []).length < P.length := by
                  dsimp [lsAcceptScan] at hEx; rw [lsSeq_length, lsSeq_length] at hEx; omega
                rcases Decidable.em (regs rPc = pc0) with hpc_eq | hpc_ne
                · let rg1 := updateReg r B regs outReg 1
                  have hs := lsReaches_ifEq (r := r) (B := B) (x := x) (regs := regs) (regs' := rg1) hAtHit hExH
                    (fun _ => lsReaches_setConst (lsBlockAt_if_then hAtHit)
                      (by rw [lsIfEq_length, List.length_singleton] at hExH; omega))
                    (fun hne => absurd (by rw [hpc_eq, hidx0]) hne)
                  exact ⟨rg1, by simpa [hit] using hs, validRegs_updateReg hB hvr _ _,
                    by simp [rg1, hbit, hpc_eq, updateReg_same hout, Nat.mod_eq_of_lt hB2],
                    fun j hj => updateReg_ne hj regs⟩
                · have hs := lsReaches_ifEq (r := r) (B := B) (x := x) (regs := regs) (regs' := regs) hAtHit hExH
                    (fun heq => absurd (by rwa [hidx0] at heq) hpc_ne) (fun _ => lsReaches_refl _ _ _ _ _ _)
                  exact ⟨regs, by simpa [hit] using hs, hvr, by simp [hbit, hpc_ne, hout0], fun _ _ => rfl⟩
          | _ => exact ⟨regs, lsReaches_refl _ _ _ _ _ _, hvr, by simp [hbit, hout0], fun _ _ => rfl⟩
      obtain ⟨rg1, hsHit, hvr1, hout1, hpres1⟩ := hHit
      have hA_inc := lsBlockAt_seq_right hAt
      have hEx' : off + hit.length + 1 + (lsAcceptScan rPc rIdx outReg rest).length < P.length := by
        dsimp only [lsAcceptScan] at hEx; rw [lsSeq_length, lsSeq_length, List.length_singleton] at hEx
        change off + (hit.length + (1 + (lsAcceptScan rPc rIdx outReg rest).length)) < P.length at hEx
        omega
      have hIncEx : off + hit.length + 1 < P.length := by omega
      let rg2 := updateReg r B rg1 rIdx (pc0 + 1)
      have hsInc : LSReaches P r B x (off + hit.length) rg1 (off + hit.length + 1) rg2 := by
        have h := lsReaches_inc (r := r) (B := B) (x := x) (regs := rg1) (lsBlockAt_seq_left hA_inc) hIncEx
        simpa [rg2, hpres1 rIdx hneIO, hidx0] using h
      have hvr2 := validRegs_updateReg hB hvr1 rIdx (pc0 + 1)
      have hr2_idx : rg2 rIdx = pc0 + 1 := by
        dsimp [rg2]; rw [updateReg_same hidx, Nat.mod_eq_of_lt (by simp at hlenB; omega)]
      have hr2_pc : rg2 rPc = regs rPc := by dsimp [rg2]; rw [updateReg_ne hnePI, hpres1 rPc hnePO]
      have hr2_out : rg2 outReg = rg1 outReg := updateReg_ne hneIO.symm rg1
      have hA_rest := lsBlockAt_seq_right hA_inc; rw [List.length_singleton, Nat.add_assoc] at hA_rest
      have hExRest : off + hit.length + 1 + (lsAcceptScan rPc rIdx outReg rest).length < P.length := hEx'
      obtain ⟨rg3, hsRest, hvr3, hout3, hpres3⟩ := lsReaches_acceptScan hB hB2 hpc hidx hout hnePI hnePO hneIO rest
        (pc0 + 1) (acc || hbit) hvr2 (by change rg2 outReg = _; rw [hr2_out, hout1]) hr2_idx
        (by simp at hlenB; omega) hA_rest hExRest
      have hlenAll : off + (lsAcceptScan rPc rIdx outReg (ins :: rest)).length =
          off + hit.length + 1 + (lsAcceptScan rPc rIdx outReg rest).length := by
        dsimp only [lsAcceptScan]; rw [lsSeq_length, lsSeq_length, List.length_singleton]
        change off + (hit.length + (1 + (lsAcceptScan rPc rIdx outReg rest).length)) = _; omega
      have hEquiv : (acc || hbit || isAcceptProgAt rest (rg2 rPc) (pc0 + 1)) =
          (acc || isAcceptProgAt (ins :: rest) (regs rPc) pc0) := by
        rw [hr2_pc, Bool.or_assoc]; congr 1
        dsimp [isAcceptProgAt]; rw [List.range_succ_eq_map, List.any_cons, List.any_map]
        simp only [Function.comp_def, Nat.add_zero, List.getElem?_cons_zero, List.getElem?_cons_succ]
        congr 1
        · dsimp only [hbit]; cases ins with
          | nondetBranch _ _ => rfl
          | det i => cases i <;> first | rfl | (rename_i b; cases b <;> rfl)
        · rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, List.mem_range]
          constructor
          · rintro ⟨i, hi, he⟩; exact ⟨i, hi, by rwa [show pc0 + (i + 1) = pc0 + 1 + i by omega]⟩
          · rintro ⟨i, hi, he⟩; exact ⟨i, hi, by rwa [show pc0 + 1 + i = pc0 + (i + 1) by omega]⟩
      refine ⟨rg3, hlenAll ▸ lsReaches_trans hsHit (lsReaches_trans hsInc hsRest), hvr3, by rw [← hEquiv]; exact hout3,
        fun j hjI hjO => (hpres3 j hjI hjO).trans (by
          change rg2 j = regs j; rw [show rg2 j = rg1 j from updateReg_ne hjI rg1]; exact hpres1 j hjO)⟩

private theorem isAcceptProgAt_iff (M : NLMachine) (n c : Nat) :
    isAcceptProgAt M.prog (pcOf (lsRegBound M.spaceExp n) M.numRegs c) 0 = M.isAcceptCfg n c := by
  dsimp only [isAcceptProgAt, NLMachine.isAcceptCfg]
  set pc := pcOf (lsRegBound M.spaceExp n) M.numRegs c
  rcases Decidable.em (pc < M.prog.length) with hlt | hge
  · have hm : M.prog[pc]? = some M.prog[pc] := List.getElem?_eq_getElem hlt
    rw [hm]; cases hins : M.prog[pc] with
    | nondetBranch _ _ =>
        rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨i, _, hpcEq, hc⟩; have hi : i = pc := by omega
          subst hi; simp only [List.getElem?_eq_getElem hlt, hins] at hc; cases hc
        · intro h; cases h
    | det ins => cases ins with
      | halt b => cases b with
        | false =>
            rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
            constructor
            · rintro ⟨i, _, hpcEq, hc⟩; have hi : i = pc := by omega
              subst hi; simp only [List.getElem?_eq_getElem hlt, hins] at hc; cases hc
            · intro h; cases h
        | true =>
            simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
            exact ⟨pc, hlt, by omega, by simp [List.getElem?_eq_getElem hlt, hins]⟩
      | _ =>
          rw [Bool.eq_iff_iff]; simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨i, _, hpcEq, hc⟩; have hi : i = pc := by omega
            subst hi; simp only [List.getElem?_eq_getElem hlt, hins] at hc; cases hc
          · intro h; cases h
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hge), Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨i, hi, hpcEq, _⟩; omega
    · intro h; cases h

/-- Deterministic `LSBitOracle` verifying `M.isAcceptCfg x.length c`. -/
def lsAcceptCfgOracle (M : NLMachine) (_hM : M.WellFormed) :
    LSBitOracle (fun x _ c => M.isAcceptCfg x.length c) where
  scratch := 5
  minExp := lsAcceptExp M
  build := fun base idxReg outReg =>
    let rB := base; let rBr := base + 1; let rPc := base + 2; let rIdx := base + 3; let rTmp := base + 4
    lsSeq (lsPowNBlock rB rTmp M.spaceExp)
      (lsSeq [.setConst rBr 1 1] (lsSeq (lsMulPowAux rBr rB M.numRegs)
        (lsSeq [.divMod rPc rTmp idxReg rBr 1]
          (lsSeq [.setConst rIdx 0 1] (lsSeq [.setConst outReg 0 1] (lsAcceptScan rPc rIdx outReg M.prog))))))
  valid := fun base idxReg outReg hi ho => by
    have hR : 1 ≤ base + 5 := by omega
    have h1 : ∀ ins : LSInstr, ins.valid (base + 5) 2 = true → ins.isNonHalt = true →
        ins.preservesBelow 0 = true → LSBlockValid (base + 5) 0 [ins] := fun ins a b c i h => by
      rcases List.mem_singleton.mp h with rfl; exact ⟨a, b, c⟩
    exact lsBlockValid_seq (lsBlockValid_powN (by omega) (by omega) (by omega) (by omega))
      (lsBlockValid_seq (h1 _ (by simp [LSInstr.valid]) rfl rfl)
        (lsBlockValid_seq (lsBlockValid_mulPowAux (by omega) (by omega) (by omega) M.numRegs)
          (lsBlockValid_seq (h1 _ (by simp [LSInstr.valid]; omega) rfl rfl)
            (lsBlockValid_seq (h1 _ (by simp [LSInstr.valid]) rfl rfl)
              (lsBlockValid_seq (h1 _ (by simp [LSInstr.valid]; omega) rfl rfl)
                (lsAcceptScan_valid hR (by omega) (by omega) (by omega) (by omega) (by omega) M.prog))))))
  spec := fun base idxReg outReg r B x P off regs hi ho hr hB hvr hAt hEx => by
    have hExp1 : M.spaceExp + 1 ≤ lsAcceptExp M := le_max_left _ _
    have hExp2 : M.spaceExp * M.numRegs + Nat.log2 M.prog.length + 2 ≤ lsAcceptExp M := le_max_right _ _
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hB2 : 2 ≤ B := Nat.le_trans (by omega)
      (Nat.le_trans (lsRegBound_ge_add_two (k := lsAcceptExp M) (by omega) x.length) hB)
    have hN2_lt : x.length + 2 < B := by
      have h1 : x.length + 2 < (x.length + 2) ^ 2 := by
        rw [Nat.pow_two]; exact Nat.lt_of_lt_of_le (by omega) (Nat.mul_le_mul_left _ (by omega : 2 ≤ x.length + 2))
      exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ lsAcceptExp M)) hB)
    have hBsim_lt : lsRegBound M.spaceExp x.length < B := by
      have h1 : lsRegBound M.spaceExp x.length < (x.length + 2) ^ (M.spaceExp + 1) := by
        dsimp [lsRegBound]; rw [Nat.pow_succ]
        exact Nat.lt_of_lt_of_le
          (by have : 0 < (x.length + 2) ^ M.spaceExp := Nat.pow_pos (by omega); omega)
          (Nat.mul_le_mul_left _ (by omega : 2 ≤ x.length + 2))
      exact Nat.lt_of_lt_of_le h1
        (Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : M.spaceExp + 1 ≤ lsAcceptExp M)) hB)
    have hBr_lt : (lsRegBound M.spaceExp x.length) ^ M.numRegs < B := by
      dsimp [lsRegBound]; rw [← Nat.pow_mul]
      have h1 : (x.length + 2) ^ (M.spaceExp * M.numRegs) < (x.length + 2) ^ (M.spaceExp * M.numRegs + 1) := by
        rw [Nat.pow_succ]
        exact Nat.lt_of_lt_of_le
          (by have : 0 < (x.length + 2) ^ (M.spaceExp * M.numRegs) := Nat.pow_pos (by omega); omega)
          (Nat.mul_le_mul_left _ (by omega : 2 ≤ x.length + 2))
      exact Nat.lt_of_lt_of_le h1
        (Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : M.spaceExp * M.numRegs + 1 ≤ lsAcceptExp M)) hB)
    have hLen_lt : M.prog.length < B := by
      have h1 : M.prog.length < (x.length + 2) ^ (Nat.log2 M.prog.length + 1) := lt_base_pow_succ_log2 _ _
      exact Nat.lt_of_lt_of_le h1
        (Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : Nat.log2 M.prog.length + 1 ≤ lsAcceptExp M)) hB)
    have hS1 := lsReaches_powN (base := base) (x := x) hB0 (by omega) (by omega) (by omega) (by omega) (by omega)
      hBsim_lt hN2_lt hvr (lsBlockAt_seq_left hAt)
      (by simp only [lsSeq_length, lsPowNBlock_length] at hEx ⊢; omega)
    obtain ⟨rg1, hs1, hvr1, hrg1_B, hrg1_bel⟩ := hS1
    have hEx' : off + (4 + M.spaceExp) + 1 + M.numRegs + 1 + 1 + 1 +
        (lsAcceptScan (base + 2) (base + 3) outReg M.prog).length < P.length := by
      simpa only [lsSeq_length, lsPowNBlock_length, List.length_singleton, lsMulPowAux_length, Nat.add_assoc] using hEx
    have hA1 := lsBlockAt_seq_right hAt; rw [lsPowNBlock_length] at hA1
    have hs2 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := rg1) (lsBlockAt_seq_left hA1) (by omega)
    let rg2 := updateReg r B rg1 (base + 1) 1; have hvr2 := validRegs_updateReg hB0 hvr1 (base + 1) 1
    have hA2 := lsBlockAt_seq_right hA1; rw [List.length_singleton, Nat.add_assoc] at hA2
    have hMul := lsReaches_mulPowAux (x := x) hB0 (by omega) (by omega) M.numRegs hvr2
      (by simp [updateReg_same (show base + 1 < r by omega), updateReg_ne (show base ≠ base + 1 by omega),
            Nat.mod_eq_of_lt hB2, hrg1_B, hBr_lt]) (lsBlockAt_seq_left hA2) (by omega)
    let rg3 := updateReg r B rg2 (base + 1) (rg2 (base + 1) * rg2 base ^ M.numRegs)
    have hvr3 : ValidRegs B r rg3 :=
      validRegs_updateReg hB0 hvr2 (base + 1) (rg2 (base + 1) * rg2 base ^ M.numRegs)
    have hrg3_Br : rg3 (base + 1) = (lsRegBound M.spaceExp x.length) ^ M.numRegs := by
      dsimp [rg3, rg2]; rw [updateReg_same (by omega), updateReg_same (by omega),
        updateReg_ne (by omega), hrg1_B, Nat.mod_eq_of_lt hB2, Nat.one_mul, Nat.mod_eq_of_lt hBr_lt]
    have hrg3_bel : ∀ j < base, rg3 j = regs j := fun j hj => by
      dsimp [rg3, rg2]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hrg1_bel j hj]
    have hA3 := lsBlockAt_seq_right hA2; rw [lsMulPowAux_length, Nat.add_assoc] at hA3
    have hs4 := lsReaches_divMod (r := r) (B := B) (x := x) (regs := rg3) (lsBlockAt_seq_left hA3) (by omega)
      (by rw [hrg3_Br]; exact Nat.ne_of_gt (Nat.pow_pos (lsRegBound_pos _ _)))
    let rg4 := updateReg r B (updateReg r B rg3 (base + 2) (rg3 idxReg / rg3 (base + 1))) (base + 4)
      (rg3 idxReg % rg3 (base + 1))
    have hvr4 : ValidRegs B r rg4 := validRegs_updateReg hB0
      (validRegs_updateReg hB0 hvr3 (base + 2) (rg3 idxReg / rg3 (base + 1)))
      (base + 4) (rg3 idxReg % rg3 (base + 1))
    have hA4 := lsBlockAt_seq_right hA3; rw [List.length_singleton, Nat.add_assoc] at hA4
    have hs5 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := rg4) (lsBlockAt_seq_left hA4) (by omega)
    let rg5 := updateReg r B rg4 (base + 3) 0; have hvr5 := validRegs_updateReg hB0 hvr4 (base + 3) 0
    have hA5 := lsBlockAt_seq_right hA4; rw [List.length_singleton, Nat.add_assoc] at hA5
    have hs6 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := rg5) (lsBlockAt_seq_left hA5) (by omega)
    let rg6 := updateReg r B rg5 outReg 0; have hvr6 := validRegs_updateReg hB0 hvr5 outReg 0
    have hA6 := lsBlockAt_seq_right hA5; rw [List.length_singleton, Nat.add_assoc] at hA6
    have hrg6_bel : ∀ j < base, j ≠ outReg → rg6 j = regs j := fun j hj hne => by
      dsimp [rg6, rg5, rg4]; rw [updateReg_ne hne, updateReg_ne (by omega), updateReg_ne (by omega),
        updateReg_ne (by omega), hrg3_bel j hj]
    have hrg6_pc : rg6 (base + 2) = pcOf (lsRegBound M.spaceExp x.length) M.numRegs (regs idxReg) := by
      have hdiv_lt : regs idxReg / (lsRegBound M.spaceExp x.length) ^ M.numRegs < B :=
        Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ((hvr idxReg).1 (by omega))
      dsimp [rg6, rg5, rg4, pcOf]
      rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega),
        updateReg_same (by omega), hrg3_Br, hrg3_bel idxReg hi, Nat.mod_eq_of_lt hdiv_lt]
    have hrg6_out : rg6 outReg = 0 := by dsimp [rg6]; rw [updateReg_same (by omega), Nat.zero_mod]
    have hrg6_idx : rg6 (base + 3) = 0 := by
      dsimp [rg6, rg5]; rw [updateReg_ne (by omega), updateReg_same (by omega), Nat.zero_mod]
    obtain ⟨rg7, hs7, hvr7, hout7, hpres7⟩ := lsReaches_acceptScan hB0 hB2 (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) M.prog 0 false hvr6 hrg6_out hrg6_idx (by omega) hA6 (by omega)
    have htot : LSReaches P r B x off regs
        (off + (lsSeq (lsPowNBlock base (base + 4) M.spaceExp) (lsSeq [.setConst (base + 1) 1 1]
          (lsSeq (lsMulPowAux (base + 1) base M.numRegs) (lsSeq [.divMod (base + 2) (base + 4) idxReg (base + 1) 1]
            (lsSeq [.setConst (base + 3) 0 1] (lsSeq [.setConst outReg 0 1]
              (lsAcceptScan (base + 2) (base + 3) outReg M.prog))))))).length) rg7 := by
      have htr := lsReaches_trans (lsReaches_congr hs1 rfl (by omega))
        (lsReaches_trans hs2 (lsReaches_trans (lsReaches_congr hMul rfl (by omega))
          (lsReaches_trans (lsReaches_congr hs4 rfl (by omega))
            (lsReaches_trans (lsReaches_congr hs5 rfl (by omega))
              (lsReaches_trans (lsReaches_congr hs6 rfl (by omega)) hs7)))))
      have hlen : off + (4 + M.spaceExp + 1 + M.numRegs + 1 + 1 + 1) +
          (lsAcceptScan (base + 2) (base + 3) outReg M.prog).length =
          off + (lsSeq (lsPowNBlock base (base + 4) M.spaceExp) (lsSeq [.setConst (base + 1) 1 1]
            (lsSeq (lsMulPowAux (base + 1) base M.numRegs) (lsSeq [.divMod (base + 2) (base + 4) idxReg (base + 1) 1]
              (lsSeq [.setConst (base + 3) 0 1] (lsSeq [.setConst outReg 0 1]
                (lsAcceptScan (base + 2) (base + 3) outReg M.prog))))))).length := by
        simp only [lsSeq_length, lsPowNBlock_length, List.length_singleton, lsMulPowAux_length]; omega
      exact lsReaches_congr htr rfl hlen
    refine ⟨rg7, htot, hvr7, ?_, fun j hj hne => (hpres7 j (by omega) hne).trans (hrg6_bel j hj hne)⟩
    rw [hout7, Bool.false_or]
    change (if isAcceptProgAt M.prog (rg6 (base + 2)) 0 = true then 1 else 0) = _
    rw [hrg6_pc, isAcceptProgAt_iff]

/-- Deterministic `LSBitOracle` deciding equality `regs[idx] = target` for a fixed constant `target`. -/
def lsEqConstOracle (target : Nat) :
    LSBitOracle (fun _ _ c => decide (c = target)) where
  scratch := 1
  minExp := Nat.log2 target + 2
  build := fun base idxReg outReg =>
    lsSeq [.setConst base target 1]
      (lsIfEq idxReg base [.setConst outReg 1 1] [.setConst outReg 0 1])
  valid := fun base idxReg outReg hi ho => by
    have hR : 1 ≤ base + 1 := by omega
    have h1 : ∀ ins : LSInstr, ins.valid (base + 1) 2 = true → ins.isNonHalt = true →
        ins.preservesBelow 0 = true → LSBlockValid (base + 1) 0 [ins] := fun ins a b c i h => by
      rcases List.mem_singleton.mp h with rfl; exact ⟨a, b, c⟩
    exact lsBlockValid_seq (h1 _ (by simp [LSInstr.valid]) rfl rfl)
      (lsBlockValid_ifEq hR (by omega) (by omega)
        (h1 _ (by simp [LSInstr.valid]; omega) rfl rfl)
        (h1 _ (by simp [LSInstr.valid]; omega) rfl rfl))
  spec := fun base idxReg outReg r B x P off regs hi ho hr hB hvr hAt hEx => by
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hB2 : 2 ≤ B := Nat.le_trans (by omega)
      (Nat.le_trans (lsRegBound_ge_add_two (k := Nat.log2 target + 2) (by omega) x.length) hB)
    have hTgt : target < B := by
      have h1 : target < (x.length + 2) ^ (Nat.log2 target + 1) := lt_base_pow_succ_log2 target x.length
      exact Nat.lt_of_lt_of_le h1
        (Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega : Nat.log2 target + 1 ≤ Nat.log2 target + 2)) hB)
    have hEx1 : off + 1 < P.length := by
      rw [lsSeq_length, List.length_singleton, lsIfEq_length, List.length_singleton] at hEx; omega
    have hs1 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := regs) (lsBlockAt_seq_left hAt) hEx1
    let rg1 := updateReg r B regs base target
    have hA1 := lsBlockAt_seq_right hAt; rw [List.length_singleton] at hA1
    have hExIf : off + 1 + (lsIfEq idxReg base [.setConst outReg 1 1] [.setConst outReg 0 1]).length < P.length := by
      rw [lsSeq_length, List.length_singleton] at hEx; exact hEx
    have hrb : rg1 base = target := by dsimp [rg1]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hTgt]
    have hri : rg1 idxReg = regs idxReg := updateReg_ne (by omega) regs
    let ans := decide (regs idxReg = target)
    let rg2 := updateReg r B rg1 outReg (if ans then 1 else 0)
    have hs2 : LSReaches P r B x (off + 1) rg1
        (off + 1 + (lsIfEq idxReg base [.setConst outReg 1 1] [.setConst outReg 0 1]).length) rg2 :=
      lsReaches_ifEq hA1 hExIf
        (fun heq => by
          have hans : ans = true := decide_eq_true (by rw [← hri, heq, hrb])
          have hs := lsReaches_setConst (r := r) (B := B) (x := x) (regs := rg1)
            (lsBlockAt_if_then hA1) (by rw [lsIfEq_length, List.length_singleton] at hExIf; omega)
          rw [show updateReg r B rg1 outReg 1 = rg2 by dsimp [rg2]; rw [hans]; rfl] at hs
          exact lsReaches_congr hs rfl (by simp only [List.length_singleton]))
        (fun hne => by
          have hans : ans = false := decide_eq_false (fun h => hne (by rw [hri, hrb, h]))
          have hs := lsReaches_setConst (r := r) (B := B) (x := x) (regs := rg1)
            (lsBlockAt_if_else hA1) (by rw [lsIfEq_length, List.length_singleton] at hExIf; omega)
          rw [show updateReg r B rg1 outReg 0 = rg2 by dsimp [rg2]; rw [hans]; rfl] at hs
          exact lsReaches_congr hs rfl (by rw [lsIfEq_length]; simp only [List.length_singleton]))
    have hlen : off + 1 + (lsIfEq idxReg base [.setConst outReg 1 1] [.setConst outReg 0 1]).length =
        off + (lsSeq [.setConst base target 1]
          (lsIfEq idxReg base [.setConst outReg 1 1] [.setConst outReg 0 1])).length := by
      rw [lsSeq_length, List.length_singleton, Nat.add_assoc]
    refine ⟨rg2, lsReaches_congr (lsReaches_trans hs1 hs2) rfl hlen,
      validRegs_updateReg hB0 (validRegs_updateReg hB0 hvr _ _) _ _,
      by dsimp [rg2, ans]; rw [updateReg_same (by omega)]
         by_cases heq : regs idxReg = target <;>
           simp [heq, Nat.mod_eq_of_lt hB0, Nat.mod_eq_of_lt (by omega : 1 < B)],
      fun j hj hne => by dsimp [rg2, rg1]; rw [updateReg_ne hne, updateReg_ne (by omega)]⟩

/-- Maximum immediate constant appearing in a single `NLInstr`. -/
def nlInstrMaxConst : NLInstr → Nat
  | .det i => i.maxConst
  | .nondetBranch _ _ => 0

/-- Maximum immediate constant appearing in an `NLInstr` list. -/
def nlProgMaxConst : List NLInstr → Nat
  | [] => 0
  | .nondetBranch _ _ :: rest => nlProgMaxConst rest
  | .det ins :: rest => max ins.maxConst (nlProgMaxConst rest)

private theorem nlProgMaxConst_mem {ins : LSInstr} {prog : List NLInstr}
    (h : NLInstr.det ins ∈ prog) : ins.maxConst ≤ nlProgMaxConst prog := by
  induction prog with
  | nil => cases h
  | cons a rest ih =>
      rcases List.mem_cons.mp h with rfl | hrest
      · exact le_max_left _ _
      · cases a with
        | nondetBranch _ _ => exact ih hrest
        | det _ => exact le_trans (ih hrest) (le_max_right _ _)

/-- Minimum space exponent for `lsNLStepOracle M`, ensuring zero overflow during simulation. -/
def nlStepExp (M : NLMachine) : Nat :=
  max (max (2 * M.spaceExp + 1) (M.spaceExp * M.numRegs + Nat.log2 M.prog.length + 2))
    (Nat.log2 (nlProgMaxConst M.prog) + 2)

private def lsNLInstrExec (progLen dBase rBsim rTmp rTmp2 rOutPc rPc2 pc0 : Nat) :
    NLInstr → List LSInstr
  | .det (.setConst dst val nxt) =>
      let tgt := if nxt < progLen then nxt else pc0
      lsSeq [.setConst rTmp val 1] (lsSeq [.divMod rTmp2 (dBase + dst) rTmp rBsim 1] [.setConst rOutPc tgt 1])
  | .det (.setLen dst nxt) =>
      let tgt := if nxt < progLen then nxt else pc0
      lsSeq [.setLen rTmp 1] (lsSeq [.divMod rTmp2 (dBase + dst) rTmp rBsim 1] [.setConst rOutPc tgt 1])
  | .det (.copy dst src nxt) =>
      let tgt := if nxt < progLen then nxt else pc0
      lsSeq [.copy (dBase + dst) (dBase + src) 1] [.setConst rOutPc tgt 1]
  | .det (.inc dst nxt) =>
      let tgt := if nxt < progLen then nxt else pc0
      lsSeq [.inc (dBase + dst) 1]
        (lsSeq [.divMod rTmp2 (dBase + dst) (dBase + dst) rBsim 1] [.setConst rOutPc tgt 1])
  | .det (.dec dst nxt) =>
      let tgt := if nxt < progLen then nxt else pc0
      lsSeq [.dec (dBase + dst) 1] [.setConst rOutPc tgt 1]
  | .det (.add dst a b nxt) =>
      let tgt := if nxt < progLen then nxt else pc0
      lsSeq [.add rTmp (dBase + a) (dBase + b) 1]
        (lsSeq [.divMod rTmp2 (dBase + dst) rTmp rBsim 1] [.setConst rOutPc tgt 1])
  | .det (.mul dst a b nxt) =>
      let tgt := if nxt < progLen then nxt else pc0
      lsSeq [.mul rTmp (dBase + a) (dBase + b) 1]
        (lsSeq [.divMod rTmp2 (dBase + dst) rTmp rBsim 1] [.setConst rOutPc tgt 1])
  | .det (.divMod q rm a b nxt) =>
      let tgt := if nxt < progLen then nxt else pc0
      lsSeq [.divMod (dBase + q) (dBase + rm) (dBase + a) (dBase + b) 1] [.setConst rOutPc tgt 1]
  | .det (.branchEq a b nEq nNe) =>
      let tEq := if nEq < progLen then nEq else pc0
      let tNe := if nNe < progLen then nNe else pc0
      lsIfEq (dBase + a) (dBase + b) [.setConst rOutPc tEq 1] [.setConst rOutPc tNe 1]
  | .det (.branchLt a b nLt nGe) =>
      let tLt := if nLt < progLen then nLt else pc0
      let tGe := if nGe < progLen then nGe else pc0
      lsIfLt (dBase + a) (dBase + b) [.setConst rOutPc tLt 1] [.setConst rOutPc tGe 1]
  | .det (.branchInput idx n1 n0) =>
      let t1 := if n1 < progLen then n1 else pc0
      let t0 := if n0 < progLen then n0 else pc0
      lsIfInput (dBase + idx) [.setConst rOutPc t1 1] [.setConst rOutPc t0 1]
  | .det (.halt _) => [.setConst rOutPc pc0 1]
  | .nondetBranch n1 n2 =>
      let t1 := if n1 < progLen then n1 else pc0
      let t2 := if n2 < progLen then n2 else pc0
      lsSeq [.setConst rTmp t1 1] (lsIfEq rPc2 rTmp [.setConst rOutPc t1 1] [.setConst rOutPc t2 1])

private theorem lsNLInstrExec_valid {r base progLen r0 dBase rBsim rTmp rTmp2 rOutPc rPc2 pc0 : Nat}
    (_hr : base + 1 ≤ r) (hd : dBase + r0 ≤ r) (hBsim : rBsim < r)
    (hTmp : rTmp < r) (hTmp2 : rTmp2 < r) (hOut : rOutPc < r) (hPc2 : rPc2 < r)
    (hpTmp : base ≤ rTmp) (hpTmp2 : base ≤ rTmp2) (hpOut : base ≤ rOutPc) (hpD : base ≤ dBase)
    {ins : NLInstr} (hIns : ins.valid r0 progLen = true) :
    LSBlockValid r base (lsNLInstrExec progLen dBase rBsim rTmp rTmp2 rOutPc rPc2 pc0 ins) := by
  have hR1 : 1 ≤ r := by omega
  have h1 : ∀ i : LSInstr, i.valid r 2 = true → i.isNonHalt = true → i.preservesBelow base = true →
      LSBlockValid r base [i] := fun i a b c _ hm => by rcases List.mem_singleton.mp hm with rfl; exact ⟨a, b, c⟩
  cases ins with
  | nondetBranch n1 n2 =>
      exact lsBlockValid_seq (h1 _ (by simp [LSInstr.valid, hTmp]) rfl (by simp [LSInstr.preservesBelow, hpTmp]))
        (lsBlockValid_ifEq hR1 hPc2 hTmp
          (h1 _ (by simp [LSInstr.valid, hOut]) rfl (by simp [LSInstr.preservesBelow, hpOut]))
          (h1 _ (by simp [LSInstr.valid, hOut]) rfl (by simp [LSInstr.preservesBelow, hpOut])))
  | det ins =>
      cases ins with
      | setConst d v nxt =>
          simp only [NLInstr.valid, LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hIns
          rcases hIns with ⟨hd0, _⟩
          exact lsBlockValid_seq (h1 _ (by simp [LSInstr.valid, hTmp]) rfl (by simp [LSInstr.preservesBelow, hpTmp]))
            (lsBlockValid_seq (h1 _ (by simp [LSInstr.valid, hTmp2, hTmp, hBsim]; omega) rfl
                (by simp [LSInstr.preservesBelow, hpTmp2]; omega))
              (h1 _ (by simp [LSInstr.valid, hOut]) rfl (by simp [LSInstr.preservesBelow, hpOut])))
      | setLen d nxt =>
          simp only [NLInstr.valid, LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hIns
          rcases hIns with ⟨hd0, _⟩
          exact lsBlockValid_seq (h1 _ (by simp [LSInstr.valid, hTmp]) rfl (by simp [LSInstr.preservesBelow, hpTmp]))
            (lsBlockValid_seq (h1 _ (by simp [LSInstr.valid, hTmp2, hTmp, hBsim]; omega) rfl
                (by simp [LSInstr.preservesBelow, hpTmp2]; omega))
              (h1 _ (by simp [LSInstr.valid, hOut]) rfl (by simp [LSInstr.preservesBelow, hpOut])))
      | copy d s nxt =>
          simp only [NLInstr.valid, LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hIns
          rcases hIns with ⟨⟨hd0, hs0⟩, _⟩
          exact lsBlockValid_seq
            (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]; omega))
            (h1 _ (by simp [LSInstr.valid, hOut]) rfl (by simp [LSInstr.preservesBelow, hpOut]))
      | inc d nxt =>
          simp only [NLInstr.valid, LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hIns
          rcases hIns with ⟨hd0, _⟩
          exact lsBlockValid_seq (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]; omega))
            (lsBlockValid_seq (h1 _ (by simp [LSInstr.valid, hTmp2, hBsim]; omega) rfl
                (by simp [LSInstr.preservesBelow, hpTmp2]; omega))
              (h1 _ (by simp [LSInstr.valid, hOut]) rfl (by simp [LSInstr.preservesBelow, hpOut])))
      | dec d nxt =>
          simp only [NLInstr.valid, LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hIns
          rcases hIns with ⟨hd0, _⟩
          exact lsBlockValid_seq
            (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]; omega))
            (h1 _ (by simp [LSInstr.valid, hOut]) rfl (by simp [LSInstr.preservesBelow, hpOut]))
      | add d a b nxt =>
          simp only [NLInstr.valid, LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hIns
          rcases hIns with ⟨⟨⟨hd0, ha0⟩, hb0⟩, _⟩
          exact lsBlockValid_seq
            (h1 _ (by simp [LSInstr.valid, hTmp]; omega) rfl (by simp [LSInstr.preservesBelow, hpTmp]))
            (lsBlockValid_seq (h1 _ (by simp [LSInstr.valid, hTmp2, hTmp, hBsim]; omega) rfl
                (by simp [LSInstr.preservesBelow, hpTmp2]; omega))
              (h1 _ (by simp [LSInstr.valid, hOut]) rfl (by simp [LSInstr.preservesBelow, hpOut])))
      | mul d a b nxt =>
          simp only [NLInstr.valid, LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hIns
          rcases hIns with ⟨⟨⟨hd0, ha0⟩, hb0⟩, _⟩
          exact lsBlockValid_seq
            (h1 _ (by simp [LSInstr.valid, hTmp]; omega) rfl (by simp [LSInstr.preservesBelow, hpTmp]))
            (lsBlockValid_seq (h1 _ (by simp [LSInstr.valid, hTmp2, hTmp, hBsim]; omega) rfl
                (by simp [LSInstr.preservesBelow, hpTmp2]; omega))
              (h1 _ (by simp [LSInstr.valid, hOut]) rfl (by simp [LSInstr.preservesBelow, hpOut])))
      | divMod q rm a b nxt =>
          simp only [NLInstr.valid, LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hIns
          rcases hIns with ⟨⟨⟨⟨hq0, hrm0⟩, ha0⟩, hb0⟩, _⟩
          exact lsBlockValid_seq
            (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]; omega))
            (h1 _ (by simp [LSInstr.valid, hOut]) rfl (by simp [LSInstr.preservesBelow, hpOut]))
      | branchEq a b nEq nNe =>
          simp only [NLInstr.valid, LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hIns
          rcases hIns with ⟨⟨⟨ha0, hb0⟩, _⟩, _⟩
          exact lsBlockValid_ifEq hR1 (by omega) (by omega)
            (h1 _ (by simp [LSInstr.valid, hOut]) rfl (by simp [LSInstr.preservesBelow, hpOut]))
            (h1 _ (by simp [LSInstr.valid, hOut]) rfl (by simp [LSInstr.preservesBelow, hpOut]))
      | branchLt a b nLt nGe =>
          simp only [NLInstr.valid, LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hIns
          rcases hIns with ⟨⟨⟨ha0, hb0⟩, _⟩, _⟩
          exact lsBlockValid_ifLt hR1 (by omega) (by omega)
            (h1 _ (by simp [LSInstr.valid, hOut]) rfl (by simp [LSInstr.preservesBelow, hpOut]))
            (h1 _ (by simp [LSInstr.valid, hOut]) rfl (by simp [LSInstr.preservesBelow, hpOut]))
      | branchInput idx n1 n0 =>
          simp only [NLInstr.valid, LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hIns
          rcases hIns with ⟨⟨hi0, _⟩, _⟩
          exact lsBlockValid_ifInput hR1 (by omega)
            (h1 _ (by simp [LSInstr.valid, hOut]) rfl (by simp [LSInstr.preservesBelow, hpOut]))
            (h1 _ (by simp [LSInstr.valid, hOut]) rfl (by simp [LSInstr.preservesBelow, hpOut]))
      | halt _ =>
          exact h1 _ (by simp [LSInstr.valid, hOut]) rfl (by simp [LSInstr.preservesBelow, hpOut])

private theorem lsReaches_modAssign_pc {P : List LSInstr}
    {r B Bsim r0 off dBase dst rSrc rBsim rTmp2 rOutPc tgt : Nat} {x : Word}
    (hB0 : 0 < B) (hBsim0 : 0 < Bsim) (hBsimLt : Bsim < B) (hTgt : tgt < B)
    (hdst : dst < r0) (hd : dBase + r0 ≤ r)
    (hTmp2 : rTmp2 < dBase) (_hBsim : rBsim < dBase) (hOut : rOutPc < dBase)
    (hSrcLt : rSrc < r) (_hNeOT : rOutPc ≠ rTmp2)
    {regs : Nat → Nat} (hvr : ValidRegs B r regs) (hBsimVal : regs rBsim = Bsim)
    (hAt : LSBlockAt P off (lsSeq [.divMod rTmp2 (dBase + dst) rSrc rBsim 1] [.setConst rOutPc tgt 1]))
    (hEx : off + 2 < P.length) :
    ∃ rg', LSReaches P r B x off regs (off + 2) rg' ∧ ValidRegs B r rg' ∧
      rg' rOutPc = tgt ∧ rg' (dBase + dst) = regs rSrc % Bsim ∧
      (∀ j < r0, j ≠ dst → rg' (dBase + j) = regs (dBase + j)) ∧
      (∀ j < dBase, j ≠ rOutPc → j ≠ rTmp2 → rg' j = regs j) := by
  have hs1 := lsReaches_divMod (r := r) (B := B) (x := x) (regs := regs)
    (lsBlockAt_seq_left hAt) (by omega) (by rw [hBsimVal]; exact Nat.ne_of_gt hBsim0)
  let rg1 := updateReg r B (updateReg r B regs rTmp2 (regs rSrc / regs rBsim))
    (dBase + dst) (regs rSrc % regs rBsim)
  have hvr1 : ValidRegs B r rg1 := validRegs_updateReg hB0
    (validRegs_updateReg hB0 hvr rTmp2 (regs rSrc / regs rBsim))
    (dBase + dst) (regs rSrc % regs rBsim)
  have hA1 := lsBlockAt_seq_right hAt; rw [List.length_singleton] at hA1
  have hs2 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := rg1) hA1 (by omega)
  let rg2 := updateReg r B rg1 rOutPc tgt
  have _ := hSrcLt
  refine ⟨rg2, lsReaches_trans hs1 hs2, validRegs_updateReg hB0 hvr1 rOutPc tgt,
    by dsimp [rg2]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hTgt],
    by dsimp [rg2, rg1]; rw [updateReg_ne (by omega), updateReg_same (by omega), hBsimVal,
         Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hBsim0) hBsimLt)],
    fun j hj hne => by
      dsimp [rg2, rg1]; rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega)],
    fun j hj hO hT => by
      dsimp [rg2, rg1]; rw [updateReg_ne hO, updateReg_ne (by omega), updateReg_ne hT]⟩

private def nlInstrMatches (progLen r0 Bsim : Nat) (x : Word) (pc0 pc2 : Nat)
    (simRegs : Nat → Nat) (ins : NLInstr) (pcOut : Nat) (outRegs : Nat → Nat) : Prop :=
  match ins with
  | .det i =>
      let st := lsExecInstr progLen r0 Bsim x pc0 simRegs i
      pcOut = st.1 ∧ ∀ j < r0, outRegs j = st.2 j
  | .nondetBranch n1 n2 =>
      let p1 := if n1 < progLen then n1 else pc0
      let p2 := if n2 < progLen then n2 else pc0
      pcOut = (if pc2 = p1 then p1 else p2) ∧ ∀ j < r0, outRegs j = simRegs j

private theorem lsNLInstrExec_spec {P : List LSInstr}
    {r B Bsim progLen r0 dBase rBsim rTmp rTmp2 rOutPc rPc2 pc0 off : Nat} {x : Word}
    (hB0 : 0 < B) (hBsim0 : 0 < Bsim) (_hBsim2 : 2 ≤ Bsim) (hBsimSq : Bsim * Bsim < B)
    (hN2 : x.length + 2 < B) (hPc0 : pc0 < progLen) (hProgLt : progLen < B)
    (hd : dBase + r0 ≤ r) (hBsim : rBsim < dBase) (hTmp : rTmp < dBase) (hTmp2 : rTmp2 < dBase)
    (hOut : rOutPc < dBase) (_hPc2 : rPc2 < dBase)
    (_hNeOT : rOutPc ≠ rTmp) (hNeOT2 : rOutPc ≠ rTmp2) (hNeTB : rTmp ≠ rBsim)
    (_hNeTB2 : rTmp2 ≠ rBsim) (_hNeOB : rOutPc ≠ rBsim) (_hNeOP2 : rOutPc ≠ rPc2)
    (_hNeTT2 : rTmp ≠ rTmp2) (hNeTP2 : rTmp ≠ rPc2) (_hNeBP2 : rBsim ≠ rPc2) (_hNeT2P2 : rTmp2 ≠ rPc2)
    {ins : NLInstr} (hValid : ins.valid r0 progLen = true)
    (hConst : nlInstrMaxConst ins < B)
    {regs : Nat → Nat} (hvr : ValidRegs B r regs) (hBsimVal : regs rBsim = Bsim)
    (hDigits : ∀ j < r0, regs (dBase + j) < Bsim)
    (hAt : LSBlockAt P off (lsNLInstrExec progLen dBase rBsim rTmp rTmp2 rOutPc rPc2 pc0 ins))
    (hEx : off + (lsNLInstrExec progLen dBase rBsim rTmp rTmp2 rOutPc rPc2 pc0 ins).length < P.length) :
    ∃ rg', LSReaches P r B x off regs
        (off + (lsNLInstrExec progLen dBase rBsim rTmp rTmp2 rOutPc rPc2 pc0 ins).length) rg' ∧
      ValidRegs B r rg' ∧
      nlInstrMatches progLen r0 Bsim x pc0 (regs rPc2)
        (fun j => if j < r0 then regs (dBase + j) else 0) ins (rg' rOutPc) (fun j => rg' (dBase + j)) ∧
      (∀ j < r0, rg' (dBase + j) < Bsim) ∧
      (∀ j < dBase, j ≠ rOutPc → j ≠ rTmp → j ≠ rTmp2 → rg' j = regs j) := by
  have hBsimLt : Bsim < B := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right Bsim hBsim0) hBsimSq
  let simRegs : Nat → Nat := fun j => if j < r0 then regs (dBase + j) else 0
  have hSimEq : ∀ j < r0, simRegs j = regs (dBase + j) := fun j hj => by simp only [simRegs, hj, ↓reduceIte]
  have hMod : ∀ (dst v : Nat) (rg' : Nat → Nat), dst < r0 → v % Bsim = rg' (dBase + dst) →
      (∀ j < r0, j ≠ dst → rg' (dBase + j) = regs (dBase + j)) →
      ∀ j < r0, rg' (dBase + j) = updateReg r0 Bsim (fun k => if k < r0 then regs (dBase + k) else 0) dst v j := by
    intro dst v rg' hdst heq hoth j hj
    dsimp [updateReg]; split_ifs with h
    · rw [h.1, heq]
    · rw [hoth j hj (fun hEq => h ⟨hEq, hdst⟩)]
  have hTgtLtB : ∀ nxt, (if nxt < progLen then nxt else pc0) < B := fun nxt => by
    by_cases h : nxt < progLen
    · simp only [h, ↓reduceIte]; exact Nat.lt_trans h hProgLt
    · simp only [h, ↓reduceIte]; exact Nat.lt_trans hPc0 hProgLt
  cases ins with
  | nondetBranch n1 n2 =>
      let t1 := if n1 < progLen then n1 else pc0
      let t2 := if n2 < progLen then n2 else pc0
      have ht1 : t1 < B := hTgtLtB n1
      have ht2 : t2 < B := hTgtLtB n2
      have hEx' : off + 1 + (lsIfEq rPc2 rTmp [.setConst rOutPc t1 1] [.setConst rOutPc t2 1]).length < P.length := by
        simpa [lsNLInstrExec, lsSeq_length] using hEx
      have hs1 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := regs)
        (lsBlockAt_seq_left hAt) (by rw [lsIfEq_length, List.length_singleton] at hEx'; omega)
      let rg1 := updateReg r B regs rTmp t1
      have hvr1 : ValidRegs B r rg1 := validRegs_updateReg hB0 hvr rTmp t1
      have hA1 := lsBlockAt_seq_right hAt; rw [List.length_singleton] at hA1
      have hr1T : rg1 rTmp = t1 := by dsimp [rg1]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt ht1]
      have hr1P : rg1 rPc2 = regs rPc2 := updateReg_ne hNeTP2.symm regs
      let tgtPc := if regs rPc2 = t1 then t1 else t2
      have hTgtLt : tgtPc < B := by dsimp [tgtPc]; split_ifs <;> assumption
      let rg2 := updateReg r B rg1 rOutPc tgtPc
      have hs2 := lsReaches_ifEq (r := r) (B := B) (x := x) (regs := rg1) (regs' := rg2) hA1 hEx'
        (fun heq => by
          have hEqPc : regs rPc2 = t1 := by rw [← hr1P, heq, hr1T]
          have h1 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := rg1) (lsBlockAt_if_then hA1)
            (by rw [lsIfEq_length, List.length_singleton] at hEx'; omega)
          rw [show updateReg r B rg1 rOutPc t1 = rg2 by dsimp [rg2, tgtPc]; simp only [hEqPc, ↓reduceIte]] at h1
          exact lsReaches_congr h1 rfl (by simp only [List.length_singleton]))
        (fun hne => by
          have hNePc : regs rPc2 ≠ t1 := fun h => hne (by rw [hr1P, hr1T, h])
          have h1 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := rg1) (lsBlockAt_if_else hA1)
            (by rw [lsIfEq_length, List.length_singleton] at hEx'; omega)
          rw [show updateReg r B rg1 rOutPc t2 = rg2 by dsimp [rg2, tgtPc]; simp only [hNePc, ↓reduceIte]] at h1
          exact lsReaches_congr h1 rfl (by rw [lsIfEq_length]; simp only [List.length_singleton]))
      have hlen : off + 1 + (lsIfEq rPc2 rTmp [.setConst rOutPc t1 1] [.setConst rOutPc t2 1]).length =
          off + (lsNLInstrExec progLen dBase rBsim rTmp rTmp2 rOutPc rPc2 pc0 (.nondetBranch n1 n2)).length := by
        simp [lsNLInstrExec, lsSeq_length]
      refine ⟨rg2, lsReaches_congr (lsReaches_trans hs1 hs2) rfl hlen, validRegs_updateReg hB0 hvr1 rOutPc tgtPc,
        ⟨by dsimp [nlInstrMatches, rg2, t1, t2, tgtPc]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hTgtLt],
         fun j hj => by
           dsimp [nlInstrMatches, rg2, rg1]; rw [updateReg_ne (by omega), updateReg_ne (by omega)]
           simp only [hj, ↓reduceIte]⟩,
        fun j hj => by dsimp [rg2, rg1]; rw [updateReg_ne (by omega), updateReg_ne (by omega)]; exact hDigits j hj,
        fun j hj hO hT _ => by dsimp [rg2, rg1]; rw [updateReg_ne hO, updateReg_ne hT]⟩
  | det i => cases i with
    | setConst dst val nxt =>
        simp only [NLInstr.valid, LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hValid
        rcases hValid with ⟨hdst, _⟩
        let tgt := if nxt < progLen then nxt else pc0
        have htgt : tgt < B := hTgtLtB nxt
        have hConst' : val < B := by simpa [nlInstrMaxConst, LSInstr.maxConst] using hConst
        have hEx' : off + 3 < P.length := by simpa [lsNLInstrExec, lsSeq_length] using hEx
        have hs1 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := regs) (lsBlockAt_seq_left hAt) (by omega)
        let rg1 := updateReg r B regs rTmp val
        have hvr1 : ValidRegs B r rg1 := validRegs_updateReg hB0 hvr rTmp val
        have hA1 := lsBlockAt_seq_right hAt; rw [List.length_singleton] at hA1
        obtain ⟨rg2, hs2, hvr2, hO2, hD2, hOth2, hB2⟩ := lsReaches_modAssign_pc hB0 hBsim0 hBsimLt htgt hdst hd
          hTmp2 hBsim hOut (by omega) hNeOT2 hvr1
          (by dsimp [rg1]; rw [updateReg_ne hNeTB.symm, hBsimVal]) hA1 (by omega)
        have hrg1T : rg1 rTmp = val := by dsimp [rg1]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hConst']
        have hlen : off + 1 + 2 =
            off + (lsNLInstrExec progLen dBase rBsim rTmp rTmp2 rOutPc rPc2 pc0
              (.det (.setConst dst val nxt))).length := by
          simp [lsNLInstrExec, lsSeq_length]
        refine ⟨rg2, lsReaches_congr (lsReaches_trans hs1 hs2) rfl hlen, hvr2,
          ⟨by simpa [nlInstrMatches, lsExecInstr] using hO2,
           hMod dst val rg2 hdst (by rw [hD2, hrg1T]) (fun j hj hne => by
             rw [hOth2 j hj hne]; dsimp [rg1]; rw [updateReg_ne (by omega)])⟩,
          fun j hj => by
            by_cases hjd : j = dst
            · subst hjd; rw [hD2]; exact Nat.mod_lt _ hBsim0
            · rw [hOth2 j hj hjd]; dsimp [rg1]; rw [updateReg_ne (by omega)]; exact hDigits j hj,
          fun j hj hO hT hT2 => by rw [hB2 j hj hO hT2]; dsimp [rg1]; rw [updateReg_ne hT]⟩
    | setLen dst nxt =>
        simp only [NLInstr.valid, LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hValid
        rcases hValid with ⟨hdst, _⟩
        let tgt := if nxt < progLen then nxt else pc0
        have htgt : tgt < B := hTgtLtB nxt
        have hEx' : off + 3 < P.length := by simpa [lsNLInstrExec, lsSeq_length] using hEx
        have hs1 := lsReaches_setLen (r := r) (B := B) (x := x) (regs := regs) (lsBlockAt_seq_left hAt) (by omega)
        let rg1 := updateReg r B regs rTmp x.length
        have hvr1 : ValidRegs B r rg1 := validRegs_updateReg hB0 hvr rTmp x.length
        have hA1 := lsBlockAt_seq_right hAt; rw [List.length_singleton] at hA1
        obtain ⟨rg2, hs2, hvr2, hO2, hD2, hOth2, hB2⟩ := lsReaches_modAssign_pc hB0 hBsim0 hBsimLt htgt hdst hd
          hTmp2 hBsim hOut (by omega) hNeOT2 hvr1
          (by dsimp [rg1]; rw [updateReg_ne hNeTB.symm, hBsimVal]) hA1 (by omega)
        have hrg1T : rg1 rTmp = x.length := by dsimp [rg1]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt (by omega)]
        have hlen : off + 1 + 2 =
            off + (lsNLInstrExec progLen dBase rBsim rTmp rTmp2 rOutPc rPc2 pc0 (.det (.setLen dst nxt))).length := by
          simp [lsNLInstrExec, lsSeq_length]
        refine ⟨rg2, lsReaches_congr (lsReaches_trans hs1 hs2) rfl hlen, hvr2,
          ⟨by simpa [nlInstrMatches, lsExecInstr] using hO2,
           hMod dst x.length rg2 hdst (by rw [hD2, hrg1T]) (fun j hj hne => by
             rw [hOth2 j hj hne]; dsimp [rg1]; rw [updateReg_ne (by omega)])⟩,
          fun j hj => by
            by_cases hjd : j = dst
            · subst hjd; rw [hD2]; exact Nat.mod_lt _ hBsim0
            · rw [hOth2 j hj hjd]; dsimp [rg1]; rw [updateReg_ne (by omega)]; exact hDigits j hj,
          fun j hj hO hT hT2 => by rw [hB2 j hj hO hT2]; dsimp [rg1]; rw [updateReg_ne hT]⟩
    | copy dst src nxt =>
        simp only [NLInstr.valid, LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hValid
        rcases hValid with ⟨⟨hdst, hsrc⟩, _⟩
        let tgt := if nxt < progLen then nxt else pc0
        have htgt : tgt < B := hTgtLtB nxt
        have hEx' : off + 2 < P.length := by simpa [lsNLInstrExec, lsSeq_length] using hEx
        have hs1 := lsReaches_copy (r := r) (B := B) (x := x) (regs := regs) (lsBlockAt_seq_left hAt) (by omega)
        let rg1 := updateReg r B regs (dBase + dst) (regs (dBase + src))
        have hvr1 : ValidRegs B r rg1 := validRegs_updateReg hB0 hvr (dBase + dst) (regs (dBase + src))
        have hA1 := lsBlockAt_seq_right hAt; rw [List.length_singleton] at hA1
        have hs2 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := rg1) hA1 (by omega)
        let rg2 := updateReg r B rg1 rOutPc tgt
        have hD : rg2 (dBase + dst) = regs (dBase + src) := by
          dsimp [rg2, rg1]; rw [updateReg_ne (by omega), updateReg_same (by omega),
            Nat.mod_eq_of_lt (Nat.lt_trans (hDigits src hsrc) hBsimLt)]
        refine ⟨rg2, by simpa [lsNLInstrExec, lsSeq_length] using lsReaches_trans hs1 hs2,
          validRegs_updateReg hB0 hvr1 rOutPc tgt,
          ⟨by dsimp [nlInstrMatches, lsExecInstr, rg2]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt htgt],
           hMod dst (if src < r0 then regs (dBase + src) else 0) rg2 hdst
             (by rw [hD]; simp only [hsrc, ↓reduceIte, Nat.mod_eq_of_lt (hDigits src hsrc)])
             (fun j hj hne => by dsimp [rg2, rg1]; rw [updateReg_ne (by omega), updateReg_ne (by omega)])⟩,
          fun j hj => by
            by_cases hjd : j = dst
            · subst hjd; rw [hD]; exact hDigits src hsrc
            · dsimp [rg2, rg1]; rw [updateReg_ne (by omega), updateReg_ne (by omega)]; exact hDigits j hj,
          fun j hj hO _ _ => by dsimp [rg2, rg1]; rw [updateReg_ne hO, updateReg_ne (by omega)]⟩
    | inc dst nxt =>
        simp only [NLInstr.valid, LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hValid
        rcases hValid with ⟨hdst, _⟩
        let tgt := if nxt < progLen then nxt else pc0
        have htgt : tgt < B := hTgtLtB nxt
        have hEx' : off + 3 < P.length := by simpa [lsNLInstrExec, lsSeq_length] using hEx
        have hs1 := lsReaches_inc (r := r) (B := B) (x := x) (regs := regs) (lsBlockAt_seq_left hAt) (by omega)
        let rg1 := updateReg r B regs (dBase + dst) (regs (dBase + dst) + 1)
        have hvr1 : ValidRegs B r rg1 := validRegs_updateReg hB0 hvr (dBase + dst) (regs (dBase + dst) + 1)
        have hA1 := lsBlockAt_seq_right hAt; rw [List.length_singleton] at hA1
        obtain ⟨rg2, hs2, hvr2, hO2, hD2, hOth2, hB2⟩ := lsReaches_modAssign_pc hB0 hBsim0 hBsimLt htgt hdst hd
          hTmp2 hBsim hOut (by omega) hNeOT2 hvr1
          (by dsimp [rg1]; rw [updateReg_ne (by omega), hBsimVal]) hA1 (by omega)
        have hIncLt : regs (dBase + dst) + 1 < B := Nat.lt_of_le_of_lt (hDigits dst hdst) hBsimLt
        have hrg1D : rg1 (dBase + dst) = regs (dBase + dst) + 1 := by
          dsimp [rg1]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hIncLt]
        have hlen : off + 1 + 2 =
            off + (lsNLInstrExec progLen dBase rBsim rTmp rTmp2 rOutPc rPc2 pc0 (.det (.inc dst nxt))).length := by
          simp [lsNLInstrExec, lsSeq_length]
        refine ⟨rg2, lsReaches_congr (lsReaches_trans hs1 hs2) rfl hlen, hvr2,
          ⟨by simpa [nlInstrMatches, lsExecInstr] using hO2,
           hMod dst ((if dst < r0 then regs (dBase + dst) else 0) + 1) rg2 hdst
             (by rw [hD2, hrg1D]; simp only [hdst, ↓reduceIte])
             (fun j hj hne => by rw [hOth2 j hj hne]; dsimp [rg1]; rw [updateReg_ne (by omega)])⟩,
          fun j hj => by
            by_cases hjd : j = dst
            · subst hjd; rw [hD2]; exact Nat.mod_lt _ hBsim0
            · rw [hOth2 j hj hjd]; dsimp [rg1]; rw [updateReg_ne (by omega)]; exact hDigits j hj,
          fun j hj hO _ hT2 => by rw [hB2 j hj hO hT2]; dsimp [rg1]; rw [updateReg_ne (by omega)]⟩
    | dec dst nxt =>
        simp only [NLInstr.valid, LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hValid
        rcases hValid with ⟨hdst, _⟩
        let tgt := if nxt < progLen then nxt else pc0
        have htgt : tgt < B := hTgtLtB nxt
        have hEx' : off + 2 < P.length := by simpa [lsNLInstrExec, lsSeq_length] using hEx
        let rg1 := updateReg r B regs (dBase + dst) (regs (dBase + dst) - 1)
        have hs1 : LSReaches P r B x off regs (off + 1) rg1 := by
          have hp := (lsBlockAt_seq_left hAt).2 0 (by simp)
          simp only [List.getElem_cons_zero, LSInstr.shift, LSInstr.mapTarget, Nat.add_zero] at hp
          refine lsReaches_step ?_
          dsimp only [lsStepState]; rw [hp]; dsimp only [lsExecInstr]
          simp only [show 1 + off < P.length by omega, ↓reduceIte]
          exact Prod.ext (by omega) rfl
        have hvr1 : ValidRegs B r rg1 := validRegs_updateReg hB0 hvr (dBase + dst) (regs (dBase + dst) - 1)
        have hA1 := lsBlockAt_seq_right hAt; rw [List.length_singleton] at hA1
        have hs2 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := rg1) hA1 (by omega)
        let rg2 := updateReg r B rg1 rOutPc tgt
        have hSubLt : regs (dBase + dst) - 1 < Bsim := Nat.lt_of_le_of_lt (Nat.sub_le _ 1) (hDigits dst hdst)
        have hD : rg2 (dBase + dst) = regs (dBase + dst) - 1 := by
          dsimp [rg2, rg1]; rw [updateReg_ne (by omega), updateReg_same (by omega),
            Nat.mod_eq_of_lt (Nat.lt_trans hSubLt hBsimLt)]
        refine ⟨rg2, by simpa [lsNLInstrExec, lsSeq_length] using lsReaches_trans hs1 hs2,
          validRegs_updateReg hB0 hvr1 rOutPc tgt,
          ⟨by dsimp [nlInstrMatches, lsExecInstr, rg2]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt htgt],
           hMod dst ((if dst < r0 then regs (dBase + dst) else 0) - 1) rg2 hdst
             (by rw [hD]; simp only [hdst, ↓reduceIte, Nat.mod_eq_of_lt hSubLt])
             (fun j hj hne => by dsimp [rg2, rg1]; rw [updateReg_ne (by omega), updateReg_ne (by omega)])⟩,
          fun j hj => by
            by_cases hjd : j = dst
            · subst hjd; rw [hD]; exact hSubLt
            · dsimp [rg2, rg1]; rw [updateReg_ne (by omega), updateReg_ne (by omega)]; exact hDigits j hj,
          fun j hj hO _ _ => by dsimp [rg2, rg1]; rw [updateReg_ne hO, updateReg_ne (by omega)]⟩
    | add dst a b nxt =>
        simp only [NLInstr.valid, LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hValid
        rcases hValid with ⟨⟨⟨hdst, ha0⟩, hb0⟩, _⟩
        let tgt := if nxt < progLen then nxt else pc0
        have htgt : tgt < B := hTgtLtB nxt
        have hEx' : off + 3 < P.length := by simpa [lsNLInstrExec, lsSeq_length] using hEx
        have hs1 := lsReaches_add (r := r) (B := B) (x := x) (regs := regs) (lsBlockAt_seq_left hAt) (by omega)
        let rg1 := updateReg r B regs rTmp (regs (dBase + a) + regs (dBase + b))
        have hvr1 : ValidRegs B r rg1 := validRegs_updateReg hB0 hvr rTmp (regs (dBase + a) + regs (dBase + b))
        have hA1 := lsBlockAt_seq_right hAt; rw [List.length_singleton] at hA1
        obtain ⟨rg2, hs2, hvr2, hO2, hD2, hOth2, hB2⟩ := lsReaches_modAssign_pc hB0 hBsim0 hBsimLt htgt hdst hd
          hTmp2 hBsim hOut (by omega) hNeOT2 hvr1
          (by dsimp [rg1]; rw [updateReg_ne hNeTB.symm, hBsimVal]) hA1 (by omega)
        have hSumLt : regs (dBase + a) + regs (dBase + b) < B := by
          have h2B : 2 * Bsim ≤ Bsim * Bsim := Nat.mul_le_mul_right Bsim _hBsim2
          have := hDigits a ha0; have := hDigits b hb0; omega
        have hrg1T : rg1 rTmp = regs (dBase + a) + regs (dBase + b) := by
          dsimp [rg1]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hSumLt]
        have hlen : off + 1 + 2 =
            off + (lsNLInstrExec progLen dBase rBsim rTmp rTmp2 rOutPc rPc2 pc0 (.det (.add dst a b nxt))).length := by
          simp [lsNLInstrExec, lsSeq_length]
        refine ⟨rg2, lsReaches_congr (lsReaches_trans hs1 hs2) rfl hlen, hvr2,
          ⟨by simpa [nlInstrMatches, lsExecInstr] using hO2,
           hMod dst ((if a < r0 then regs (dBase + a) else 0) + (if b < r0 then regs (dBase + b) else 0)) rg2 hdst
             (by rw [hD2, hrg1T]; simp only [ha0, hb0, ↓reduceIte])
             (fun j hj hne => by rw [hOth2 j hj hne]; dsimp [rg1]; rw [updateReg_ne (by omega)])⟩,
          fun j hj => by
            by_cases hjd : j = dst
            · subst hjd; rw [hD2]; exact Nat.mod_lt _ hBsim0
            · rw [hOth2 j hj hjd]; dsimp [rg1]; rw [updateReg_ne (by omega)]; exact hDigits j hj,
          fun j hj hO hT hT2 => by rw [hB2 j hj hO hT2]; dsimp [rg1]; rw [updateReg_ne hT]⟩
    | mul dst a b nxt =>
        simp only [NLInstr.valid, LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hValid
        rcases hValid with ⟨⟨⟨hdst, ha0⟩, hb0⟩, _⟩
        let tgt := if nxt < progLen then nxt else pc0
        have htgt : tgt < B := hTgtLtB nxt
        have hEx' : off + 3 < P.length := by simpa [lsNLInstrExec, lsSeq_length] using hEx
        have hs1 := lsReaches_mul (r := r) (B := B) (x := x) (regs := regs) (lsBlockAt_seq_left hAt) (by omega)
        let rg1 := updateReg r B regs rTmp (regs (dBase + a) * regs (dBase + b))
        have hvr1 : ValidRegs B r rg1 := validRegs_updateReg hB0 hvr rTmp (regs (dBase + a) * regs (dBase + b))
        have hA1 := lsBlockAt_seq_right hAt; rw [List.length_singleton] at hA1
        obtain ⟨rg2, hs2, hvr2, hO2, hD2, hOth2, hB2⟩ := lsReaches_modAssign_pc hB0 hBsim0 hBsimLt htgt hdst hd
          hTmp2 hBsim hOut (by omega) hNeOT2 hvr1
          (by dsimp [rg1]; rw [updateReg_ne hNeTB.symm, hBsimVal]) hA1 (by omega)
        have hMulLt : regs (dBase + a) * regs (dBase + b) < B :=
          Nat.lt_trans (Nat.mul_lt_mul_of_lt_of_lt (hDigits a ha0) (hDigits b hb0)) hBsimSq
        have hrg1T : rg1 rTmp = regs (dBase + a) * regs (dBase + b) := by
          dsimp [rg1]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hMulLt]
        have hlen : off + 1 + 2 =
            off + (lsNLInstrExec progLen dBase rBsim rTmp rTmp2 rOutPc rPc2 pc0 (.det (.mul dst a b nxt))).length := by
          simp [lsNLInstrExec, lsSeq_length]
        refine ⟨rg2, lsReaches_congr (lsReaches_trans hs1 hs2) rfl hlen, hvr2,
          ⟨by simpa [nlInstrMatches, lsExecInstr] using hO2,
           hMod dst ((if a < r0 then regs (dBase + a) else 0) * (if b < r0 then regs (dBase + b) else 0)) rg2 hdst
             (by rw [hD2, hrg1T]; simp only [ha0, hb0, ↓reduceIte])
             (fun j hj hne => by rw [hOth2 j hj hne]; dsimp [rg1]; rw [updateReg_ne (by omega)])⟩,
          fun j hj => by
            by_cases hjd : j = dst
            · subst hjd; rw [hD2]; exact Nat.mod_lt _ hBsim0
            · rw [hOth2 j hj hjd]; dsimp [rg1]; rw [updateReg_ne (by omega)]; exact hDigits j hj,
          fun j hj hO hT hT2 => by rw [hB2 j hj hO hT2]; dsimp [rg1]; rw [updateReg_ne hT]⟩
    | divMod q rm a b nxt =>
        simp only [NLInstr.valid, LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hValid
        rcases hValid with ⟨⟨⟨⟨hq0, hrm0⟩, ha0⟩, hb0⟩, _⟩
        let tgt := if nxt < progLen then nxt else pc0
        have htgt : tgt < B := hTgtLtB nxt
        have hEx' : off + 2 < P.length := by simpa [lsNLInstrExec, lsSeq_length] using hEx
        let ra := regs (dBase + a); let rb := regs (dBase + b)
        let qv := if rb = 0 then 0 else ra / rb
        let rmv := if rb = 0 then 0 else ra % rb
        have hqvLt : qv < Bsim := by
          dsimp [qv]; split_ifs; exact hBsim0; exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (hDigits a ha0)
        have hrmLt : rmv < Bsim := by
          dsimp [rmv]; split_ifs; exact hBsim0; exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (hDigits a ha0)
        let rg1 := updateReg r B (updateReg r B regs (dBase + q) qv) (dBase + rm) rmv
        have hs1 : LSReaches P r B x off regs (off + 1) rg1 := by
          have hp := (lsBlockAt_seq_left hAt).2 0 (by simp)
          simp only [List.getElem_cons_zero, LSInstr.shift, LSInstr.mapTarget, Nat.add_zero] at hp
          refine lsReaches_step ?_
          dsimp only [lsStepState]; rw [hp]; dsimp only [lsExecInstr]
          simp only [show 1 + off < P.length by omega, ↓reduceIte]
          refine Prod.ext (by omega) ?_
          rcases Nat.eq_zero_or_pos (regs (dBase + b)) with hbz | hbpos
          · simp only [rg1, qv, rmv, rb, hbz, ↓reduceIte]
          · simp only [rg1, qv, rmv, ra, rb, Nat.ne_of_gt hbpos, ↓reduceIte]
        have hA1 := lsBlockAt_seq_right hAt; rw [List.length_singleton] at hA1
        have hs2 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := rg1) hA1 (by omega)
        let rg2 := updateReg r B rg1 rOutPc tgt
        have hMatch : ∀ j < r0,
            rg2 (dBase + j) = (lsExecInstr progLen r0 Bsim x pc0 simRegs (.divMod q rm a b nxt)).2 j := by
          intro j hj
          dsimp only [lsExecInstr, rg2, rg1]
          rw [updateReg_ne (by omega)]
          have hSa : simRegs a = ra := hSimEq a ha0; have hSb : simRegs b = rb := hSimEq b hb0
          by_cases hjrm : j = rm
          · subst hjrm
            rw [updateReg_same (by omega), updateReg_same hrm0, Nat.mod_eq_of_lt (Nat.lt_trans hrmLt hBsimLt),
              Nat.mod_eq_of_lt (by simpa [qv, rmv, hSa, hSb] using hrmLt), hSa, hSb]
          · rw [updateReg_ne (by omega), updateReg_ne hjrm]
            by_cases hjq : j = q
            · subst hjq
              rw [updateReg_same (by omega), updateReg_same hq0, Nat.mod_eq_of_lt (Nat.lt_trans hqvLt hBsimLt),
                Nat.mod_eq_of_lt (by simpa [qv, rmv, hSa, hSb] using hqvLt), hSa, hSb]
            · rw [updateReg_ne (by omega), updateReg_ne hjq]; dsimp only [simRegs]; simp only [hj, ↓reduceIte]
        have hvr1 : ValidRegs B r rg1 := validRegs_updateReg hB0
          (validRegs_updateReg hB0 hvr (dBase + q) qv) (dBase + rm) rmv
        refine ⟨rg2, by simpa [lsNLInstrExec, lsSeq_length] using lsReaches_trans hs1 hs2,
          validRegs_updateReg hB0 hvr1 rOutPc tgt,
          ⟨by dsimp [nlInstrMatches, lsExecInstr, rg2]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt htgt], hMatch⟩,
          fun j hj => by
            by_cases hjrm : j = rm
            · subst hjrm; dsimp [rg2, rg1]; rw [updateReg_ne (by omega), updateReg_same (by omega),
                Nat.mod_eq_of_lt (Nat.lt_trans hrmLt hBsimLt)]; exact hrmLt
            · dsimp [rg2, rg1]; rw [updateReg_ne (by omega), updateReg_ne (by omega)]
              by_cases hjq : j = q
              · subst hjq; rw [updateReg_same (by omega),
                  Nat.mod_eq_of_lt (Nat.lt_trans hqvLt hBsimLt)]; exact hqvLt
              · rw [updateReg_ne (by omega)]; exact hDigits j hj,
          fun j hj hO _ _ => by
            dsimp [rg2, rg1]; rw [updateReg_ne hO, updateReg_ne (by omega), updateReg_ne (by omega)]⟩
    | branchEq a b nEq nNe =>
        simp only [NLInstr.valid, LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hValid
        rcases hValid with ⟨⟨⟨ha0, hb0⟩, _⟩, _⟩
        let tEq := if nEq < progLen then nEq else pc0
        let tNe := if nNe < progLen then nNe else pc0
        have htEq : tEq < B := hTgtLtB nEq
        have htNe : tNe < B := hTgtLtB nNe
        let tgt := if regs (dBase + a) = regs (dBase + b) then tEq else tNe
        have htgt : tgt < B := by dsimp [tgt]; split_ifs <;> assumption
        let rg1 := updateReg r B regs rOutPc tgt
        have hs := lsReaches_ifEq (r := r) (B := B) (x := x) (regs := regs) (regs' := rg1) hAt hEx
          (fun heq => by
            have h1 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := regs) (lsBlockAt_if_then hAt)
              (by rw [lsNLInstrExec, lsIfEq_length, List.length_singleton] at hEx; omega)
            rw [show updateReg r B regs rOutPc tEq = rg1 by dsimp [rg1, tgt]; simp only [heq, ↓reduceIte]] at h1
            exact lsReaches_congr h1 rfl (by simp only [List.length_singleton]))
          (fun hne => by
            have h1 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := regs) (lsBlockAt_if_else hAt)
              (by rw [lsNLInstrExec, lsIfEq_length, List.length_singleton] at hEx; omega)
            rw [show updateReg r B regs rOutPc tNe = rg1 by dsimp [rg1, tgt]; simp only [hne, ↓reduceIte]] at h1
            exact lsReaches_congr h1 rfl (by simp only [lsIfEq_length, List.length_singleton]))
        refine ⟨rg1, hs, validRegs_updateReg hB0 hvr rOutPc tgt,
          ⟨by dsimp only [rg1]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt htgt]
              dsimp only [nlInstrMatches, lsExecInstr, tgt, tEq, tNe]
              simp only [ha0, hb0, ↓reduceIte]
              by_cases hcmp : regs (dBase + a) = regs (dBase + b) <;> simp [hcmp],
           fun j hj => by
             dsimp [nlInstrMatches, lsExecInstr, rg1]; rw [updateReg_ne (by omega)]; simp only [hj, ↓reduceIte]⟩,
          fun j hj => by dsimp [rg1]; rw [updateReg_ne (by omega)]; exact hDigits j hj,
          fun j _ hO _ _ => updateReg_ne hO regs⟩
    | branchLt a b nLt nGe =>
        simp only [NLInstr.valid, LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hValid
        rcases hValid with ⟨⟨⟨ha0, hb0⟩, _⟩, _⟩
        let tLt := if nLt < progLen then nLt else pc0
        let tGe := if nGe < progLen then nGe else pc0
        have htLt : tLt < B := hTgtLtB nLt
        have htGe : tGe < B := hTgtLtB nGe
        let tgt := if regs (dBase + a) < regs (dBase + b) then tLt else tGe
        have htgt : tgt < B := by dsimp [tgt]; split_ifs <;> assumption
        let rg1 := updateReg r B regs rOutPc tgt
        have hs := lsReaches_ifLt (r := r) (B := B) (x := x) (regs := regs) (regs' := rg1) hAt hEx
          (fun hlt => by
            have h1 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := regs) (lsBlockAt_if_then hAt)
              (by rw [lsNLInstrExec, lsIfLt_length, List.length_singleton] at hEx; omega)
            rw [show updateReg r B regs rOutPc tLt = rg1 by dsimp [rg1, tgt]; simp only [hlt, ↓reduceIte]] at h1
            exact lsReaches_congr h1 rfl (by simp only [List.length_singleton]))
          (fun hge => by
            have h1 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := regs) (lsBlockAt_if_else hAt)
              (by rw [lsNLInstrExec, lsIfLt_length, List.length_singleton] at hEx; omega)
            rw [show updateReg r B regs rOutPc tGe = rg1 by
              dsimp [rg1, tgt]; simp only [show ¬(regs (dBase + a) < regs (dBase + b)) by omega, ↓reduceIte]] at h1
            exact lsReaches_congr h1 rfl (by simp only [lsIfLt_length, List.length_singleton]))
        refine ⟨rg1, hs, validRegs_updateReg hB0 hvr rOutPc tgt,
          ⟨by dsimp only [rg1]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt htgt]
              dsimp only [nlInstrMatches, lsExecInstr, tgt, tLt, tGe]
              simp only [ha0, hb0, ↓reduceIte]
              by_cases hcmp : regs (dBase + a) < regs (dBase + b) <;> simp [hcmp],
           fun j hj => by
             dsimp [nlInstrMatches, lsExecInstr, rg1]; rw [updateReg_ne (by omega)]; simp only [hj, ↓reduceIte]⟩,
          fun j hj => by dsimp [rg1]; rw [updateReg_ne (by omega)]; exact hDigits j hj,
          fun j _ hO _ _ => updateReg_ne hO regs⟩
    | branchInput idx n1 n0 =>
        simp only [NLInstr.valid, LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hValid
        rcases hValid with ⟨⟨hi0, _⟩, _⟩
        let t1 := if n1 < progLen then n1 else pc0
        let t0 := if n0 < progLen then n0 else pc0
        have ht1 : t1 < B := hTgtLtB n1
        have ht0 : t0 < B := hTgtLtB n0
        let tgt := if OracleCircuit.lookup x (regs (dBase + idx)) then t1 else t0
        have htgt : tgt < B := by dsimp [tgt]; split_ifs <;> assumption
        let rg1 := updateReg r B regs rOutPc tgt
        have hs := lsReaches_ifInput (r := r) (B := B) (x := x) (regs := regs) (regs' := rg1) hAt hEx
          (fun h1 => by
            have ha := lsReaches_setConst (r := r) (B := B) (x := x) (regs := regs) (lsBlockAt_if_then hAt)
              (by rw [lsNLInstrExec, lsIfInput_length, List.length_singleton] at hEx; omega)
            rw [show updateReg r B regs rOutPc t1 = rg1 by dsimp [rg1, tgt]; simp only [h1, ↓reduceIte]] at ha
            exact lsReaches_congr ha rfl (by simp only [List.length_singleton]))
          (fun h0 => by
            have ha := lsReaches_setConst (r := r) (B := B) (x := x) (regs := regs) (lsBlockAt_if_else hAt)
              (by rw [lsNLInstrExec, lsIfInput_length, List.length_singleton] at hEx; omega)
            rw [show updateReg r B regs rOutPc t0 = rg1 by dsimp [rg1, tgt]; simp only [h0]; rfl] at ha
            exact lsReaches_congr ha rfl (by simp only [lsIfInput_length, List.length_singleton]))
        refine ⟨rg1, hs, validRegs_updateReg hB0 hvr rOutPc tgt,
          ⟨by dsimp only [rg1]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt htgt]
              dsimp only [nlInstrMatches, lsExecInstr, tgt, t1, t0]
              simp only [hi0, ↓reduceIte]
              by_cases hcmp : OracleCircuit.lookup x (regs (dBase + idx)) = true <;> simp [hcmp],
           fun j hj => by
             dsimp [nlInstrMatches, lsExecInstr, rg1]; rw [updateReg_ne (by omega)]; simp only [hj, ↓reduceIte]⟩,
          fun j hj => by dsimp [rg1]; rw [updateReg_ne (by omega)]; exact hDigits j hj,
          fun j _ hO _ _ => updateReg_ne hO regs⟩
    | halt _ =>
        have hs := lsReaches_setConst (r := r) (B := B) (x := x) (regs := regs) hAt (by simpa [lsNLInstrExec] using hEx)
        let rg1 := updateReg r B regs rOutPc pc0
        refine ⟨rg1, by simpa [lsNLInstrExec] using hs, validRegs_updateReg hB0 hvr rOutPc pc0,
          ⟨by dsimp [nlInstrMatches, lsExecInstr, rg1]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt (by omega)],
           fun j hj => by
             dsimp [nlInstrMatches, lsExecInstr, rg1]; rw [updateReg_ne (by omega)]; simp only [hj, ↓reduceIte]⟩,
          fun j hj => by dsimp [rg1]; rw [updateReg_ne (by omega)]; exact hDigits j hj,
          fun j _ hO _ _ => updateReg_ne hO regs⟩

private def lsNLProgDispatch (progLen dBase rBsim rTmp rTmp2 rOutPc rPc1 rPc2 pc0 : Nat) :
    List NLInstr → List LSInstr
  | [] => []
  | ins :: rest =>
      lsSeq [.setConst rTmp pc0 1]
        (lsIfEq rPc1 rTmp (lsNLInstrExec progLen dBase rBsim rTmp rTmp2 rOutPc rPc2 pc0 ins)
          (lsNLProgDispatch progLen dBase rBsim rTmp rTmp2 rOutPc rPc1 rPc2 (pc0 + 1) rest))

private theorem lsNLProgDispatch_valid {r base progLen r0 dBase rBsim rTmp rTmp2 rOutPc rPc1 rPc2 : Nat}
    (hr : base + 1 ≤ r) (hd : dBase + r0 ≤ r) (hBsim : rBsim < r)
    (hTmp : rTmp < r) (hTmp2 : rTmp2 < r) (hOut : rOutPc < r) (hPc1 : rPc1 < r) (hPc2 : rPc2 < r)
    (hpTmp : base ≤ rTmp) (hpTmp2 : base ≤ rTmp2) (hpOut : base ≤ rOutPc) (hpD : base ≤ dBase) :
    ∀ prog pc0, (∀ ins ∈ prog, ins.valid r0 progLen = true) →
      LSBlockValid r base (lsNLProgDispatch progLen dBase rBsim rTmp rTmp2 rOutPc rPc1 rPc2 pc0 prog)
  | [], _, _ => fun _ h => by cases h
  | ins :: rest, pc0, hprog => by
      have h1 : LSBlockValid r base [.setConst rTmp pc0 1] := fun _ h => by
        rcases List.mem_singleton.mp h with rfl; exact ⟨by simp [LSInstr.valid, hTmp], rfl,
          by simp [LSInstr.preservesBelow, hpTmp]⟩
      have hins := lsNLInstrExec_valid (pc0 := pc0) hr hd hBsim hTmp hTmp2 hOut hPc2 hpTmp hpTmp2 hpOut hpD
        (hprog ins (List.mem_cons_self))
      have hrest := lsNLProgDispatch_valid hr hd hBsim hTmp hTmp2 hOut hPc1 hPc2 hpTmp hpTmp2 hpOut hpD
        rest (pc0 + 1) (fun x hx => hprog x (List.mem_cons_of_mem ins hx))
      exact lsBlockValid_seq h1 (lsBlockValid_ifEq (by omega) hPc1 hTmp hins hrest)

private theorem lsNLProgDispatch_spec {P : List LSInstr}
    {r B Bsim progLen r0 dBase rBsim rTmp rTmp2 rOutPc rPc1 rPc2 : Nat} {x : Word}
    (hB0 : 0 < B) (hBsim0 : 0 < Bsim) (hBsim2 : 2 ≤ Bsim) (hBsimSq : Bsim * Bsim < B)
    (hN2 : x.length + 2 < B) (hProgLt : progLen < B)
    (hd : dBase + r0 ≤ r) (hBsim : rBsim < dBase) (hTmp : rTmp < dBase) (hTmp2 : rTmp2 < dBase)
    (hOut : rOutPc < dBase) (hPc1 : rPc1 < dBase) (hPc2 : rPc2 < dBase)
    (hNeOT : rOutPc ≠ rTmp) (hNeOT2 : rOutPc ≠ rTmp2) (hNeTB : rTmp ≠ rBsim)
    (hNeTB2 : rTmp2 ≠ rBsim) (hNeOB : rOutPc ≠ rBsim) (hNeOP2 : rOutPc ≠ rPc2)
    (hNeTT2 : rTmp ≠ rTmp2) (hNeTP1 : rTmp ≠ rPc1) (hNeTP2 : rTmp ≠ rPc2)
    (hNeBP2 : rBsim ≠ rPc2) (hNeT2P2 : rTmp2 ≠ rPc2)
    (hNeOP1 : rOutPc ≠ rPc1) (hNeT2P1 : rTmp2 ≠ rPc1) :
    ∀ (prog : List NLInstr) (pc0 off : Nat) {regs : Nat → Nat},
      pc0 + prog.length ≤ progLen →
      (∀ ins ∈ prog, ins.valid r0 progLen = true) →
      (∀ ins ∈ prog, nlInstrMaxConst ins < B) →
      ValidRegs B r regs → regs rBsim = Bsim →
      (∀ j < r0, regs (dBase + j) < Bsim) →
      pc0 ≤ regs rPc1 → regs rPc1 < pc0 + prog.length →
      LSBlockAt P off (lsNLProgDispatch progLen dBase rBsim rTmp rTmp2 rOutPc rPc1 rPc2 pc0 prog) →
      off + (lsNLProgDispatch progLen dBase rBsim rTmp rTmp2 rOutPc rPc1 rPc2 pc0 prog).length < P.length →
      ∃ rg', LSReaches P r B x off regs
          (off + (lsNLProgDispatch progLen dBase rBsim rTmp rTmp2 rOutPc rPc1 rPc2 pc0 prog).length) rg' ∧
        ValidRegs B r rg' ∧
        (∀ ins, prog[regs rPc1 - pc0]? = some ins →
          nlInstrMatches progLen r0 Bsim x (regs rPc1) (regs rPc2)
            (fun j => if j < r0 then regs (dBase + j) else 0) ins (rg' rOutPc) (fun j => rg' (dBase + j))) ∧
        (∀ j < r0, rg' (dBase + j) < Bsim) ∧
        (∀ j < dBase, j ≠ rOutPc → j ≠ rTmp → j ≠ rTmp2 → rg' j = regs j)
  | [], pc0, _, _, _, _, _, _, _, _, hlo, hhi, _, _ => by
      simp only [List.length_nil, Nat.add_zero] at hhi; omega
  | ins :: rest, pc0, off, regs, hlen, hval, hcon, hvr, hbv, hdig, hlo, hhi, hAt, hEx => by
      let bT := lsNLInstrExec progLen dBase rBsim rTmp rTmp2 rOutPc rPc2 pc0 ins
      let bE := lsNLProgDispatch progLen dBase rBsim rTmp rTmp2 rOutPc rPc1 rPc2 (pc0 + 1) rest
      have hpc0B : pc0 < B := Nat.lt_of_lt_of_le (by simp at hlen; omega) (le_of_lt hProgLt)
      have hEx' : off + 1 + (lsIfEq rPc1 rTmp bT bE).length < P.length := by
        dsimp only [lsNLProgDispatch] at hEx; rw [lsSeq_length, List.length_singleton] at hEx
        change off + (1 + (lsIfEq rPc1 rTmp bT bE).length) < P.length at hEx; omega
      have hs1 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := regs)
        (lsBlockAt_seq_left hAt) (by rw [lsIfEq_length] at hEx'; omega)
      let rg1 := updateReg r B regs rTmp pc0
      have hvr1 : ValidRegs B r rg1 := validRegs_updateReg hB0 hvr rTmp pc0
      have hA1 := lsBlockAt_seq_right hAt; rw [List.length_singleton] at hA1
      have hr1T : rg1 rTmp = pc0 := by dsimp [rg1]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hpc0B]
      have hr1P1 : rg1 rPc1 = regs rPc1 := updateReg_ne hNeTP1.symm regs
      have hr1P2 : rg1 rPc2 = regs rPc2 := updateReg_ne hNeTP2.symm regs
      have hr1B : rg1 rBsim = Bsim := by dsimp [rg1]; rw [updateReg_ne hNeTB.symm, hbv]
      have hr1D : ∀ j < r0, rg1 (dBase + j) < Bsim := fun j hj => by
        dsimp [rg1]; rw [updateReg_ne (by omega)]; exact hdig j hj
      rcases Decidable.em (regs rPc1 = pc0) with heq | hne
      · have hAtT : LSBlockAt P (off + 1 + 1) bT := lsBlockAt_if_then hA1
        obtain ⟨rg2, hsT, hvr2, hMat, hDig2, hPres2⟩ := lsNLInstrExec_spec (pc0 := pc0) (off := off + 1 + 1)
          hB0 hBsim0 hBsim2 hBsimSq hN2 (by simp at hlen; omega) hProgLt hd hBsim hTmp hTmp2 hOut hPc2 hNeOT hNeOT2
          hNeTB hNeTB2 hNeOB hNeOP2 hNeTT2 hNeTP2 hNeBP2 hNeT2P2 (hval ins List.mem_cons_self)
          (hcon ins List.mem_cons_self) hvr1 hr1B hr1D hAtT
          (by rw [lsIfEq_length] at hEx'; dsimp only [bT, bE] at hEx' ⊢; omega)
        have hs2 := lsReaches_ifEq (r := r) (B := B) (x := x) (regs := rg1) (regs' := rg2) hA1 hEx'
          (fun _ => hsT) (fun hne' => absurd (by rw [hr1P1, hr1T, heq]) hne')
        have hlenEq : off + 1 + (lsIfEq rPc1 rTmp bT bE).length =
            off + (lsNLProgDispatch progLen dBase rBsim rTmp rTmp2 rOutPc rPc1 rPc2 pc0 (ins :: rest)).length := by
          dsimp only [lsNLProgDispatch, bT, bE]; rw [lsSeq_length, List.length_singleton]; omega
        refine ⟨rg2, lsReaches_congr (lsReaches_trans hs1 hs2) rfl hlenEq, hvr2, ?_, hDig2, fun j hj hO hT hT2 => ?_⟩
        · intro ins' hins'
          have hsub : regs rPc1 - pc0 = 0 := by omega
          rw [hsub] at hins'; simp only [List.getElem?_cons_zero, Option.some.injEq] at hins'; subst hins'
          rw [heq, ← hr1P2]
          have hfun : (fun j => if j < r0 then rg1 (dBase + j) else 0) =
              fun j => if j < r0 then regs (dBase + j) else 0 := by
            funext j; split_ifs with hj; dsimp [rg1]; rw [updateReg_ne (by omega)]; rfl
          rwa [hfun] at hMat
        · rw [hPres2 j hj hO hT hT2]; dsimp [rg1]; rw [updateReg_ne hT]
      · have hAtE := lsBlockAt_if_else hA1
        obtain ⟨rg2, hsE, hvr2, hMat, hDig2, hPres2⟩ := lsNLProgDispatch_spec hB0 hBsim0 hBsim2 hBsimSq hN2
          hProgLt hd hBsim hTmp hTmp2 hOut hPc1 hPc2 hNeOT hNeOT2 hNeTB hNeTB2 hNeOB hNeOP2 hNeTT2 hNeTP1 hNeTP2
          hNeBP2 hNeT2P2 hNeOP1 hNeT2P1 rest (pc0 + 1) _
          (by simp at hlen; omega)
          (fun z hz => hval z (List.mem_cons_of_mem ins hz)) (fun z hz => hcon z (List.mem_cons_of_mem ins hz))
          hvr1 hr1B hr1D (by rw [hr1P1]; omega) (by rw [hr1P1]; simp at hhi; omega) hAtE
          (by rw [lsIfEq_length] at hEx'; dsimp only [bT, bE] at hEx' ⊢; omega)
        have hs2 := lsReaches_ifEq (r := r) (B := B) (x := x) (regs := rg1) (regs' := rg2) hA1 hEx'
          (fun heq' => absurd (by rwa [hr1P1, hr1T] at heq') hne)
          (fun _ => lsReaches_congr hsE rfl (by rw [lsIfEq_length]; omega))
        have hlenEq : off + 1 + (lsIfEq rPc1 rTmp bT bE).length =
            off + (lsNLProgDispatch progLen dBase rBsim rTmp rTmp2 rOutPc rPc1 rPc2 pc0 (ins :: rest)).length := by
          dsimp only [lsNLProgDispatch, bT, bE]; rw [lsSeq_length, List.length_singleton]; omega
        refine ⟨rg2, lsReaches_congr (lsReaches_trans hs1 hs2) rfl hlenEq, hvr2, ?_, hDig2, fun j hj hO hT hT2 => ?_⟩
        · intro ins' hins'
          have hsub : regs rPc1 - pc0 = (regs rPc1 - (pc0 + 1)) + 1 := by omega
          rw [hsub, List.getElem?_cons_succ] at hins'
          have hMat' := hMat ins' (by rwa [hr1P1])
          rw [hr1P1, hr1P2] at hMat'
          have hfun : (fun j => if j < r0 then rg1 (dBase + j) else 0) =
              fun j => if j < r0 then regs (dBase + j) else 0 := by
            funext j; split_ifs with hj; dsimp [rg1]; rw [updateReg_ne (by omega)]; rfl
          rwa [hfun] at hMat'
        · rw [hPres2 j hj hO hT hT2]; dsimp [rg1]; rw [updateReg_ne hT]

/-- Configuration-transition predicate `nlStep M.prog M.numRegs (lsRegBound M.spaceExp x.length) x (idx / V) (idx % V)`
decided by `lsNLStepOracle M`. -/
def nlStepEdge (M : NLMachine) (x : Word) (idx : Nat) : Bool :=
  let V := M.configCount x.length
  nlStep M.prog M.numRegs (lsRegBound M.spaceExp x.length) x (idx / V) (idx % V)

private theorem nlInstr_maxConst_le {ins : NLInstr} {prog : List NLInstr} (hins : ins ∈ prog) :
    nlInstrMaxConst ins ≤ nlProgMaxConst prog := by
  cases ins with
  | det i => exact nlProgMaxConst_mem hins
  | nondetBranch _ _ => exact Nat.zero_le _

/-- Deterministic `LSBitOracle` verifying single-step transitions `nlStepEdge M x idx` of `M`. -/
def lsNLStepOracle (M : NLMachine) (hM : M.WellFormed) :
    LSBitOracle (fun x _ idx => nlStepEdge M x idx) where
  scratch := 12 + M.numRegs
  minExp := nlStepExp M
  build := fun base idxReg outReg =>
    let rBsim := base; let rPr := base + 1; let rV := base + 2; let rU := base + 3
    let rW := base + 4; let rPc1 := base + 5; let rPc2 := base + 6; let rRem2 := base + 7
    let rOutPc := base + 8; let rEnc := base + 9; let rTmp := base + 10; let rTmp2 := base + 11
    let dBase := base + 12
    lsSeq (lsPowNBlock rBsim rTmp M.spaceExp)
      (lsSeq [.setConst rPr 1 1] (lsSeq (lsMulPowAux rPr rBsim M.numRegs)
        (lsSeq [.setConst rTmp M.prog.length 1] (lsSeq [.mul rV rTmp rPr 1]
          (lsSeq [.divMod rU rW idxReg rV 1]
            (lsIfLt rU rV
              (lsSeq [.divMod rPc1 rEnc rU rPr 1]
                (lsSeq [.divMod rPc2 rRem2 rW rPr 1]
                  (lsSeq (lsDecodeAt rEnc rBsim dBase 0 M.numRegs)
                    (lsSeq (lsNLProgDispatch M.prog.length dBase rBsim rTmp rTmp2 rOutPc rPc1 rPc2 0 M.prog)
                      (lsSeq (lsEncodeAt rEnc rBsim dBase M.numRegs)
                        (lsIfEq rPc2 rOutPc
                          (lsIfEq rEnc rRem2 [.setConst outReg 1 1] [.setConst outReg 0 1])
                          [.setConst outReg 0 1]))))))
              [.setConst outReg 0 1]))))))
  valid := fun base idxReg outReg hi ho => by
    let R := base + (12 + M.numRegs); have hR1 : 1 ≤ R := by omega
    have h1 : ∀ i : LSInstr, i.valid R 2 = true → i.isNonHalt = true → i.preservesBelow 0 = true →
        LSBlockValid R 0 [i] := fun i a b c _ hm => by rcases List.mem_singleton.mp hm with rfl; exact ⟨a, b, c⟩
    refine lsBlockValid_seq (lsBlockValid_powN (by omega) (by omega) (by omega) (by omega))
      (lsBlockValid_seq (h1 _ (by simp [LSInstr.valid, R]; omega) rfl rfl)
        (lsBlockValid_seq (lsBlockValid_mulPowAux (by omega) (by omega) (by omega) M.numRegs)
          (lsBlockValid_seq (h1 _ (by simp [LSInstr.valid, R]; omega) rfl rfl)
            (lsBlockValid_seq (h1 _ (by simp [LSInstr.valid, R]; omega) rfl rfl)
              (lsBlockValid_seq (h1 _ (by simp [LSInstr.valid, R]; omega) rfl rfl)
                (lsBlockValid_ifLt hR1 (by omega) (by omega) ?_
                  (h1 _ (by simp [LSInstr.valid, R]; omega) rfl rfl)))))))
    refine lsBlockValid_seq (h1 _ (by simp [LSInstr.valid, R]; omega) rfl rfl)
      (lsBlockValid_seq (h1 _ (by simp [LSInstr.valid, R]; omega) rfl rfl)
        (lsBlockValid_seq (lsBlockValid_decodeAt (by omega) (by omega) (by omega) 0 M.numRegs (by omega) (by omega))
          (lsBlockValid_seq (lsNLProgDispatch_valid (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) M.prog 0 hM.2.2)
            (lsBlockValid_seq (lsBlockValid_encodeAt (by omega) (by omega) (by omega) M.numRegs (by omega))
              (lsBlockValid_ifEq hR1 (by omega) (by omega)
                (lsBlockValid_ifEq hR1 (by omega) (by omega)
                  (h1 _ (by simp [LSInstr.valid, R]; omega) rfl rfl)
                  (h1 _ (by simp [LSInstr.valid, R]; omega) rfl rfl))
                (h1 _ (by simp [LSInstr.valid, R]; omega) rfl rfl))))))
  spec := fun base idxReg outReg r B x P off regs hi ho hr hB hvr hAt hEx => by
    have hE1 : 2 * M.spaceExp + 1 ≤ nlStepExp M := le_trans (le_max_left _ _) (le_max_left _ _)
    have hE2 : M.spaceExp * M.numRegs + Nat.log2 M.prog.length + 2 ≤ nlStepExp M :=
      le_trans (le_max_right _ _) (le_max_left _ _)
    have hE3 : Nat.log2 (nlProgMaxConst M.prog) + 2 ≤ nlStepExp M := le_max_right _ _
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hB2 : 2 ≤ B := Nat.le_trans (by omega)
      (Nat.le_trans (lsRegBound_ge_add_two (k := nlStepExp M) (by omega) x.length) hB)
    let Bsim := lsRegBound M.spaceExp x.length
    have hBsim0 : 0 < Bsim := lsRegBound_pos _ _
    have hBsimN2 : x.length + 2 ≤ Bsim := lsRegBound_ge_add_two (k := M.spaceExp) hM.2.1 x.length
    have hBsim2 : 2 ≤ Bsim := Nat.le_trans (by omega) hBsimN2
    have hBsimSq : Bsim * Bsim < B := by
      dsimp only [Bsim, lsRegBound]; rw [← Nat.pow_add, show M.spaceExp + M.spaceExp = 2 * M.spaceExp by omega]
      have h1 : (x.length + 2) ^ (2 * M.spaceExp) < (x.length + 2) ^ (2 * M.spaceExp + 1) := by
        rw [Nat.pow_succ]
        exact Nat.lt_of_lt_of_le (by have : 0 < (x.length + 2) ^ (2 * M.spaceExp) := Nat.pow_pos (by omega); omega)
          (Nat.mul_le_mul_left _ (by omega : 2 ≤ x.length + 2))
      exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.pow_le_pow_right (by omega) hE1) hB)
    have hBsimLt : Bsim < B := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right Bsim hBsim0) hBsimSq
    have hN2 : x.length + 2 < B := Nat.lt_of_le_of_lt hBsimN2 hBsimLt
    have hBrLt : Bsim ^ M.numRegs < B := by
      dsimp only [Bsim, lsRegBound]; rw [← Nat.pow_mul]
      have h1 : (x.length + 2) ^ (M.spaceExp * M.numRegs) < (x.length + 2) ^ (M.spaceExp * M.numRegs + 1) := by
        rw [Nat.pow_succ]
        exact Nat.lt_of_lt_of_le
          (by have := Nat.pow_pos (a := x.length + 2) (n := M.spaceExp * M.numRegs) (by omega); omega)
          (Nat.mul_le_mul_left _ (by omega : 2 ≤ x.length + 2))
      exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hB)
    have hProgLt : M.prog.length < B := by
      have h1 : M.prog.length < (x.length + 2) ^ (Nat.log2 M.prog.length + 1) := lt_base_pow_succ_log2 _ _
      exact Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hB)
    let V := M.configCount x.length
    have hVLt : V < B := by
      have h1 : M.prog.length < (x.length + 2) ^ (Nat.log2 M.prog.length + 1) := lt_base_pow_succ_log2 _ _
      have h2 : V < (x.length + 2) ^ (Nat.log2 M.prog.length + 1) * (x.length + 2) ^ (M.spaceExp * M.numRegs) := by
        dsimp only [V, NLMachine.configCount, lsConfigCount, lsRegBound]; rw [← Nat.pow_mul]
        exact Nat.mul_lt_mul_of_pos_right h1 (Nat.pow_pos (by omega))
      rw [← Nat.pow_add] at h2
      exact Nat.lt_of_lt_of_le h2 (Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hB)
    have hV0 : 0 < V := Nat.mul_pos hM.1 (Nat.pow_pos hBsim0)
    have hConB : ∀ ins ∈ M.prog, nlInstrMaxConst ins < B := fun ins hins =>
      Nat.lt_of_le_of_lt (nlInstr_maxConst_le hins) (Nat.lt_of_lt_of_le
        (lt_base_pow_succ_log2 (nlProgMaxConst M.prog) x.length)
        (Nat.le_trans (Nat.pow_le_pow_right (by omega) (by omega)) hB))
    let rBsim := base; let rPr := base + 1; let rV := base + 2; let rU := base + 3
    let rW := base + 4; let rPc1 := base + 5; let rPc2 := base + 6; let rRem2 := base + 7
    let rOutPc := base + 8; let rEnc := base + 9; let rTmp := base + 10; let rTmp2 := base + 11
    let dBase := base + 12
    let bBranch := lsSeq [.divMod rPc1 rEnc rU rPr 1]
      (lsSeq [.divMod rPc2 rRem2 rW rPr 1]
        (lsSeq (lsDecodeAt rEnc rBsim dBase 0 M.numRegs)
          (lsSeq (lsNLProgDispatch M.prog.length dBase rBsim rTmp rTmp2 rOutPc rPc1 rPc2 0 M.prog)
            (lsSeq (lsEncodeAt rEnc rBsim dBase M.numRegs)
              (lsIfEq rPc2 rOutPc
                (lsIfEq rEnc rRem2 [.setConst outReg 1 1] [.setConst outReg 0 1])
                [.setConst outReg 0 1])))))
    have hEx' : off + (4 + M.spaceExp) + 1 + M.numRegs + 1 + 1 + 1 +
        (lsIfLt rU rV bBranch [.setConst outReg 0 1]).length < P.length := by
      dsimp only [bBranch]
      simpa only [lsSeq_length, lsPowNBlock_length, List.length_singleton, lsMulPowAux_length, Nat.add_assoc] using hEx
    have hs1 := lsReaches_powN (base := base) (x := x) hB0 (by omega) (by omega) (by omega) (by omega) (by omega)
      hBsimLt hN2 hvr (lsBlockAt_seq_left hAt) (by omega)
    obtain ⟨rg1, hs1, hvr1, hrg1_B, hrg1_bel⟩ := hs1
    have hA1 := lsBlockAt_seq_right hAt; rw [lsPowNBlock_length] at hA1
    have hs2 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := rg1) (lsBlockAt_seq_left hA1) (by omega)
    let rg2 := updateReg r B rg1 rPr 1; have hvr2 := validRegs_updateReg hB0 hvr1 rPr 1
    have hA2 := lsBlockAt_seq_right hA1; rw [List.length_singleton, Nat.add_assoc] at hA2
    have hs3 := lsReaches_mulPowAux (rOut := rPr) (rBase := rBsim) (x := x) hB0 (by omega) (by omega) M.numRegs
      (regs := rg2) hvr2
      (by dsimp [rg2]; rw [updateReg_same (by omega), updateReg_ne (by omega), Nat.mod_eq_of_lt hB2, hrg1_B,
            Nat.one_mul]; exact hBrLt)
      (lsBlockAt_seq_left hA2) (by omega)
    let rg3 := updateReg r B rg2 rPr (rg2 rPr * rg2 rBsim ^ M.numRegs)
    have hvr3 : ValidRegs B r rg3 := validRegs_updateReg hB0 hvr2 rPr (rg2 rPr * rg2 rBsim ^ M.numRegs)
    have hrg3_Pr : rg3 rPr = Bsim ^ M.numRegs := by
      dsimp [rg3, rg2]; rw [updateReg_same (by omega), updateReg_same (by omega), updateReg_ne (by omega),
        hrg1_B, Nat.mod_eq_of_lt hB2, Nat.one_mul, Nat.mod_eq_of_lt hBrLt]
    have hrg3_B : rg3 rBsim = Bsim := by
      dsimp [rg3, rg2]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hrg1_B]
    have hrg3_idx : rg3 idxReg = regs idxReg := by
      dsimp [rg3, rg2]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hrg1_bel idxReg hi]
    have hA3 := lsBlockAt_seq_right hA2; rw [lsMulPowAux_length, Nat.add_assoc] at hA3
    have hs4 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := rg3) (lsBlockAt_seq_left hA3) (by omega)
    let rg4 := updateReg r B rg3 rTmp M.prog.length; have hvr4 := validRegs_updateReg hB0 hvr3 rTmp M.prog.length
    have hA4 := lsBlockAt_seq_right hA3; rw [List.length_singleton, Nat.add_assoc] at hA4
    have hs5 := lsReaches_mul (r := r) (B := B) (x := x) (regs := rg4) (lsBlockAt_seq_left hA4) (by omega)
    let rg5 := updateReg r B rg4 rV (rg4 rTmp * rg4 rPr)
    have hvr5 : ValidRegs B r rg5 := validRegs_updateReg hB0 hvr4 rV (rg4 rTmp * rg4 rPr)
    have hrg5_V : rg5 rV = V := by
      dsimp [rg5, rg4]; rw [updateReg_same (by omega), updateReg_same (by omega), updateReg_ne (by omega),
        hrg3_Pr, Nat.mod_eq_of_lt hProgLt]
      exact Nat.mod_eq_of_lt hVLt
    have hA5 := lsBlockAt_seq_right hA4; rw [List.length_singleton, Nat.add_assoc] at hA5
    have hs6 := lsReaches_divMod (r := r) (B := B) (x := x) (regs := rg5) (lsBlockAt_seq_left hA5) (by omega)
      (by rw [hrg5_V]; exact Nat.ne_of_gt hV0)
    let rg6 := updateReg r B (updateReg r B rg5 rU (rg5 idxReg / rg5 rV)) rW (rg5 idxReg % rg5 rV)
    have hvr6 : ValidRegs B r rg6 := validRegs_updateReg hB0
      (validRegs_updateReg hB0 hvr5 rU (rg5 idxReg / rg5 rV)) rW (rg5 idxReg % rg5 rV)
    have hrg6_bel : ∀ j < base, rg6 j = regs j := fun j hj => by
      dsimp [rg6, rg5, rg4, rg3, rg2]; rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega),
        updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega), hrg1_bel j hj]
    have hrg6_U : rg6 rU = regs idxReg / V := by
      have hdiv_lt : regs idxReg / V < B := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ((hvr idxReg).1 (by omega))
      dsimp [rg6]; rw [updateReg_ne (by omega), updateReg_same (by omega), hrg5_V]
      have hidx5 : rg5 idxReg = regs idxReg := by
        dsimp [rg5, rg4, rg3, rg2]; rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega),
          updateReg_ne (by omega), hrg1_bel idxReg hi]
      rw [hidx5, Nat.mod_eq_of_lt hdiv_lt]
    have hrg6_W : rg6 rW = regs idxReg % V := by
      have hmod_lt : regs idxReg % V < B := Nat.lt_trans (Nat.mod_lt _ hV0) hVLt
      dsimp [rg6]; rw [updateReg_same (by omega), hrg5_V]
      have hidx5 : rg5 idxReg = regs idxReg := by
        dsimp [rg5, rg4, rg3, rg2]; rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega),
          updateReg_ne (by omega), hrg1_bel idxReg hi]
      rw [hidx5, Nat.mod_eq_of_lt hmod_lt]
    have hrg6_V : rg6 rV = V := by
      dsimp [rg6]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hrg5_V]
    have hrg6_Pr : rg6 rPr = Bsim ^ M.numRegs := by
      dsimp [rg6, rg5, rg4]; rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega),
        updateReg_ne (by omega), hrg3_Pr]
    have hrg6_B : rg6 rBsim = Bsim := by
      dsimp [rg6, rg5, rg4]; rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega),
        updateReg_ne (by omega), hrg3_B]
    have hA6 := lsBlockAt_seq_right hA5; rw [List.length_singleton, Nat.add_assoc] at hA6
    have hExIf : off + (4 + M.spaceExp + 1 + M.numRegs + 1 + 1 + 1) +
        (lsIfLt rU rV bBranch [.setConst outReg 0 1]).length < P.length := by omega
    have hsPre : LSReaches P r B x off regs (off + (4 + M.spaceExp + 1 + M.numRegs + 1 + 1 + 1)) rg6 :=
      lsReaches_trans (lsReaches_congr hs1 rfl (by omega))
        (lsReaches_trans hs2 (lsReaches_trans (lsReaches_congr hs3 rfl (by omega))
          (lsReaches_trans (lsReaches_congr hs4 rfl (by omega))
            (lsReaches_trans (lsReaches_congr hs5 rfl (by omega))
              (lsReaches_congr hs6 rfl (by omega))))))
    rcases Decidable.em (regs idxReg / V < V) with huLt | huGe
    · have hsB : ∃ rg', LSReaches P r B x (off + (4 + M.spaceExp + 1 + M.numRegs + 1 + 1 + 1) + 1) rg6
          (off + (4 + M.spaceExp + 1 + M.numRegs + 1 + 1 + 1) + 1 + bBranch.length) rg' ∧
          ValidRegs B r rg' ∧ rg' outReg = (if nlStepEdge M x (regs idxReg) then 1 else 0) ∧
          ∀ j < base, j ≠ outReg → rg' j = regs j := by
        let offB := off + (4 + M.spaceExp + 1 + M.numRegs + 1 + 1 + 1) + 1
        have hAB : LSBlockAt P offB bBranch := lsBlockAt_if_then hA6
        have hExB : offB + bBranch.length < P.length := by rw [lsIfLt_length, List.length_singleton] at hExIf; omega
        have hExB' : offB + 1 + 1 + M.numRegs +
            (lsNLProgDispatch M.prog.length dBase rBsim rTmp rTmp2 rOutPc rPc1 rPc2 0 M.prog).length +
            2 * M.numRegs +
            (lsIfEq rPc2 rOutPc
              (lsIfEq rEnc rRem2 [.setConst outReg 1 1] [.setConst outReg 0 1])
              [.setConst outReg 0 1]).length < P.length := by
          simpa only [bBranch, lsSeq_length, List.length_singleton, lsDecodeAt_length, lsEncodeAt_length,
            Nat.add_assoc] using hExB
        have hsD1 := lsReaches_divMod (r := r) (B := B) (x := x) (regs := rg6) (lsBlockAt_seq_left hAB)
          (by omega) (by rw [hrg6_Pr]; exact Nat.ne_of_gt (Nat.pow_pos hBsim0))
        let rg7 := updateReg r B (updateReg r B rg6 rPc1 (rg6 rU / rg6 rPr)) rEnc (rg6 rU % rg6 rPr)
        have hvr7 : ValidRegs B r rg7 := validRegs_updateReg hB0
          (validRegs_updateReg hB0 hvr6 rPc1 (rg6 rU / rg6 rPr)) rEnc (rg6 rU % rg6 rPr)
        have hA7 := lsBlockAt_seq_right hAB; rw [List.length_singleton] at hA7
        have hsD2 := lsReaches_divMod (r := r) (B := B) (x := x) (regs := rg7) (lsBlockAt_seq_left hA7)
          (by omega) (by
            have h : rg7 rPr = Bsim ^ M.numRegs := by
              dsimp [rg7]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hrg6_Pr]
            rw [h]; exact Nat.ne_of_gt (Nat.pow_pos hBsim0))
        let rg8 := updateReg r B (updateReg r B rg7 rPc2 (rg7 rW / rg7 rPr)) rRem2 (rg7 rW % rg7 rPr)
        have hvr8 : ValidRegs B r rg8 := validRegs_updateReg hB0
          (validRegs_updateReg hB0 hvr7 rPc2 (rg7 rW / rg7 rPr)) rRem2 (rg7 rW % rg7 rPr)
        have hA8 := lsBlockAt_seq_right hA7; rw [List.length_singleton, Nat.add_assoc] at hA8
        let u := regs idxReg / V; let v := regs idxReg % V
        have huPrLt : u < B := Nat.lt_trans huLt hVLt
        have hvLt : v < V := Nat.mod_lt _ hV0
        have hvPrLt : v < B := Nat.lt_trans hvLt hVLt
        have hrem1_lt : u % Bsim ^ M.numRegs < Bsim ^ M.numRegs := Nat.mod_lt _ (Nat.pow_pos hBsim0)
        have hrem1_B : u % Bsim ^ M.numRegs < B := Nat.lt_trans hrem1_lt hBrLt
        have hrg8_Enc : rg8 rEnc = (u % Bsim ^ M.numRegs) / Bsim ^ 0 := by
          rw [Nat.pow_zero, Nat.div_one]
          dsimp [rg8, rg7]; rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_same (by omega),
            hrg6_U, hrg6_Pr, Nat.mod_eq_of_lt hrem1_B]
        have hrg8_B : rg8 rBsim = Bsim := by
          dsimp [rg8, rg7]; rw [updateReg_ne (by omega), updateReg_ne (by omega),
            updateReg_ne (by omega), updateReg_ne (by omega), hrg6_B]
        have hrg8_Pc1 : rg8 rPc1 = pcOf Bsim M.numRegs u := by
          dsimp [rg8, rg7, pcOf]; rw [updateReg_ne (by omega), updateReg_ne (by omega),
            updateReg_ne (by omega), updateReg_same (by omega), hrg6_U, hrg6_Pr,
            Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) huPrLt)]
        have hrg8_Pc2 : rg8 rPc2 = pcOf Bsim M.numRegs v := by
          dsimp [rg8, rg7, pcOf]; rw [updateReg_ne (by omega), updateReg_same (by omega),
            updateReg_ne (by omega), updateReg_ne (by omega),
            updateReg_ne (by omega), updateReg_ne (by omega), hrg6_W, hrg6_Pr,
            Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hvPrLt)]
        have hrg8_Rem2 : rg8 rRem2 = v % Bsim ^ M.numRegs := by
          have h : v % Bsim ^ M.numRegs < B := Nat.lt_trans (Nat.mod_lt _ (Nat.pow_pos hBsim0)) hBrLt
          dsimp [rg8, rg7]; rw [updateReg_same (by omega), updateReg_ne (by omega), updateReg_ne (by omega),
            updateReg_ne (by omega), updateReg_ne (by omega), hrg6_W, hrg6_Pr, Nat.mod_eq_of_lt h]
        have hrg8_bel : ∀ j < base, rg8 j = regs j := fun j hj => by
          dsimp [rg8, rg7]; rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega),
            updateReg_ne (by omega), hrg6_bel j hj]
        obtain ⟨rg9, hsDec, hvr9, hrg9_Q, hrg9_D, hrg9_pres⟩ := lsReaches_decodeAt (off := offB + 1 + 1)
          (rM := M.numRegs) (rQ := rEnc) (rB := rBsim) (rRegBase := dBase) hB0 hBsim0 hBsimLt
          (by omega) (by omega) (by omega) 0 M.numRegs (u % Bsim ^ M.numRegs) (Nat.zero_add _) (by omega) hrem1_B
          (fun _ _ => ⟨by omega, by omega⟩) hvr8 hrg8_Enc hrg8_B (lsBlockAt_seq_left hA8) (by omega)
        have hrg9_D' : ∀ j < M.numRegs, rg9 (dBase + j) = decodeRegs Bsim M.numRegs u j := fun j hj => by
          have hdec := hrg9_D j hj
          simp only [Nat.add_zero, Nat.zero_add] at hdec ⊢
          rw [hdec]
          dsimp only [decodeRegs]; simp only [hj, ↓reduceIte]
          have hpow : Bsim ^ M.numRegs = Bsim ^ j * (Bsim * Bsim ^ (M.numRegs - j - 1)) := by
            conv_lhs =>
              rw [show M.numRegs = j + (1 + (M.numRegs - j - 1)) by omega, Nat.pow_add, Nat.pow_add, Nat.pow_one]
          have hsplit : u = (u / Bsim ^ M.numRegs) * (Bsim ^ j * (Bsim * Bsim ^ (M.numRegs - j - 1))) +
              u % Bsim ^ M.numRegs := by
            rw [← hpow, Nat.mul_comm, Nat.div_add_mod]
          conv_rhs => rw [hsplit]
          rw [show (u / Bsim ^ M.numRegs) * (Bsim ^ j * (Bsim * Bsim ^ (M.numRegs - j - 1))) =
              Bsim ^ j * ((u / Bsim ^ M.numRegs) * (Bsim * Bsim ^ (M.numRegs - j - 1))) by
                rw [← Nat.mul_assoc, Nat.mul_comm _ (Bsim ^ j), Nat.mul_assoc],
            Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.pow_pos hBsim0),
            show (u / Bsim ^ M.numRegs) * (Bsim * Bsim ^ (M.numRegs - j - 1)) =
              Bsim * ((u / Bsim ^ M.numRegs) * Bsim ^ (M.numRegs - j - 1)) by
                rw [← Nat.mul_assoc, Nat.mul_comm _ Bsim, Nat.mul_assoc],
            Nat.add_mul_mod_self_left]
        have hrg9_Dlt : ∀ j < M.numRegs, rg9 (dBase + j) < Bsim := fun j hj => by
          rw [hrg9_D' j hj]; exact (validRegs_decodeRegs hBsim0 M.numRegs u j).1 hj
        have hrg9_Pc1 : rg9 rPc1 = pcOf Bsim M.numRegs u := by
          rw [hrg9_pres rPc1 (by omega) (fun _ _ => by omega), hrg8_Pc1]
        have hrg9_Pc2 : rg9 rPc2 = pcOf Bsim M.numRegs v := by
          rw [hrg9_pres rPc2 (by omega) (fun _ _ => by omega), hrg8_Pc2]
        have hrg9_B : rg9 rBsim = Bsim := by
          rw [hrg9_pres rBsim (by omega) (fun _ _ => by omega), hrg8_B]
        have hrg9_Enc0 : rg9 rEnc = 0 := by
          rw [hrg9_Q]; dsimp only [pcOf]; exact Nat.div_eq_of_lt hrem1_lt
        have hpc1Lt : pcOf Bsim M.numRegs u < M.prog.length := by
          dsimp only [pcOf]; rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos hBsim0)]
          exact huLt
        have hA9 := lsBlockAt_seq_right hA8; rw [lsDecodeAt_length, Nat.add_assoc] at hA9
        have hExDisp : offB + (1 + 1 + M.numRegs) +
            (lsNLProgDispatch M.prog.length dBase rBsim rTmp rTmp2 rOutPc rPc1 rPc2 0 M.prog).length < P.length := by
          omega
        obtain ⟨rg10, hsDisp, hvr10, hMat10, hDig10, hPres10⟩ := lsNLProgDispatch_spec
          (P := P) (r := r) (B := B) (Bsim := Bsim) (progLen := M.prog.length)
          (r0 := M.numRegs) (dBase := dBase) (rBsim := rBsim) (rTmp := rTmp) (rTmp2 := rTmp2)
          (rOutPc := rOutPc) (rPc1 := rPc1) (rPc2 := rPc2)
          hB0 hBsim0 hBsim2 hBsimSq
          hN2 hProgLt (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) (by omega)
          M.prog 0 (offB + (1 + 1 + M.numRegs)) (by omega) hM.2.2 hConB hvr9 hrg9_B hrg9_Dlt
          (Nat.zero_le _) (by rw [Nat.zero_add, hrg9_Pc1]; exact hpc1Lt) (lsBlockAt_seq_left hA9) hExDisp
        have hrg10_Enc : rg10 rEnc = 0 := by rw [hPres10 rEnc (by omega) (by omega) (by omega) (by omega), hrg9_Enc0]
        have hrg10_B : rg10 rBsim = Bsim := by rw [hPres10 rBsim (by omega) (by omega) (by omega) (by omega), hrg9_B]
        have hrg10_Pc2 : rg10 rPc2 = pcOf Bsim M.numRegs v := by
          rw [hPres10 rPc2 (by omega) (by omega) (by omega) (by omega), hrg9_Pc2]
        have hrg10_Rem2 : rg10 rRem2 = v % Bsim ^ M.numRegs := by
          rw [hPres10 rRem2 (by omega) (by omega) (by omega) (by omega),
            hrg9_pres rRem2 (by omega) (fun _ _ => by omega), hrg8_Rem2]
        let dispLen := (lsNLProgDispatch M.prog.length dBase rBsim rTmp rTmp2 rOutPc rPc1 rPc2 0 M.prog).length
        have hA10 := lsBlockAt_seq_right hA9; rw [Nat.add_assoc] at hA10
        have hEncLt : rg10 rEnc * Bsim ^ M.numRegs +
            encodeRegs Bsim M.numRegs (fun j => rg10 (dBase + j)) < B := by
          rw [hrg10_Enc, Nat.zero_mul, Nat.zero_add]
          exact Nat.lt_trans (encodeRegs_lt Bsim hBsim0 _ M.numRegs) hBrLt
        obtain ⟨rg11, hsEnc, hvr11, hrg11_Enc, hrg11_pres⟩ := lsReaches_encodeAt hB0 hBsim0
          (by omega) (by omega) (by omega) M.numRegs (by omega) (fun j hj => ⟨by omega, hDig10 j hj⟩)
          hvr10 hrg10_B hEncLt (lsBlockAt_seq_left hA10) (by omega)
        have hrg11_Enc' : rg11 rEnc = encodeRegs Bsim M.numRegs (fun j => rg10 (dBase + j)) := by
          rw [hrg11_Enc, hrg10_Enc, Nat.zero_mul, Nat.zero_add]
        have hrg11_Pc2 : rg11 rPc2 = pcOf Bsim M.numRegs v := by rw [hrg11_pres rPc2 (by omega), hrg10_Pc2]
        have hrg11_OutPc : rg11 rOutPc = rg10 rOutPc := hrg11_pres rOutPc (by omega)
        have hrg11_Rem2 : rg11 rRem2 = v % Bsim ^ M.numRegs := by rw [hrg11_pres rRem2 (by omega), hrg10_Rem2]
        have hA11 := lsBlockAt_seq_right hA10; rw [lsEncodeAt_length, Nat.add_assoc] at hA11
        let offCmp := offB + (1 + 1 + M.numRegs + dispLen + 2 * M.numRegs)
        have hExCmp : offCmp + (lsIfEq rPc2 rOutPc
            (lsIfEq rEnc rRem2 [.setConst outReg 1 1] [.setConst outReg 0 1]) [.setConst outReg 0 1]).length <
            P.length := by
          simpa [offCmp, dispLen, Nat.add_assoc] using hExB'
        let ans := decide (rg11 rPc2 = rg11 rOutPc ∧ rg11 rEnc = rg11 rRem2)
        let rg12 := updateReg r B rg11 outReg (if ans then 1 else 0)
        have hsCmp : LSReaches P r B x offCmp rg11
            (offCmp + (lsIfEq rPc2 rOutPc
              (lsIfEq rEnc rRem2 [.setConst outReg 1 1] [.setConst outReg 0 1])
              [.setConst outReg 0 1]).length) rg12 := by
          refine lsReaches_ifEq (r := r) (B := B) (x := x) (regs := rg11) (regs' := rg12) hA11 hExCmp
            (fun hpc => by
              have hExIn : offCmp + 1 +
                  (lsIfEq rEnc rRem2 [.setConst outReg 1 1] [.setConst outReg 0 1]).length < P.length := by
                rw [lsIfEq_length] at hExCmp; omega
              have h2 := lsReaches_ifEq (r := r) (B := B) (x := x) (regs := rg11) (regs' := rg12)
                (lsBlockAt_if_then hA11) hExIn
                (fun henc => by
                  have hans : ans = true := decide_eq_true ⟨hpc, henc⟩
                  have h1 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := rg11)
                    (lsBlockAt_if_then (lsBlockAt_if_then hA11))
                    (by rw [lsIfEq_length, List.length_singleton] at hExIn; omega)
                  rw [show updateReg r B rg11 outReg 1 = rg12 by dsimp [rg12]; simp only [hans, ↓reduceIte]] at h1
                  exact lsReaches_congr h1 rfl (by simp only [List.length_singleton]))
                (fun henc => by
                  have hans : ans = false := decide_eq_false (fun ⟨_, h⟩ => henc h)
                  have h1 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := rg11)
                    (lsBlockAt_if_else (lsBlockAt_if_then hA11))
                    (by rw [lsIfEq_length, List.length_singleton] at hExIn; omega)
                  rw [show updateReg r B rg11 outReg 0 = rg12 by dsimp [rg12]; simp only [hans]; rfl] at h1
                  exact lsReaches_congr h1 rfl (by simp only [lsIfEq_length, List.length_singleton]))
              exact lsReaches_congr h2 rfl (by omega))
            (fun hpc => by
              have hans : ans = false := decide_eq_false (fun ⟨h, _⟩ => hpc h)
              have h1 := lsReaches_setConst (r := r) (B := B) (x := x) (regs := rg11)
                (lsBlockAt_if_else hA11) (by simp only [lsIfEq_length, List.length_singleton] at hExCmp ⊢; omega)
              rw [show updateReg r B rg11 outReg 0 = rg12 by dsimp [rg12]; simp only [hans]; rfl] at h1
              exact lsReaches_congr h1 rfl (by simp only [lsIfEq_length, List.length_singleton]; omega))
        have hansIff : ans = nlStepEdge M x (regs idxReg) := by
          rw [Bool.eq_iff_iff]; dsimp only [ans, nlStepEdge]; rw [decide_eq_true_eq]
          change (rg11 rPc2 = rg11 rOutPc ∧ rg11 rEnc = rg11 rRem2) ↔
            nlStep M.prog M.numRegs Bsim x u v = true
          have hite : nlStep M.prog M.numRegs Bsim x u v =
              (match M.prog[pcOf Bsim M.numRegs u]? with
              | none => false
              | some (.det ins) =>
                  let st' := lsExecInstr M.prog.length M.numRegs Bsim x (pcOf Bsim M.numRegs u)
                    (decodeRegs Bsim M.numRegs u) ins
                  decide (v = encodeCfg Bsim M.numRegs st'.1 st'.2)
              | some (.nondetBranch n1 n2) =>
                  let p1 := if n1 < M.prog.length then n1 else pcOf Bsim M.numRegs u
                  let p2 := if n2 < M.prog.length then n2 else pcOf Bsim M.numRegs u
                  decide (v = encodeCfg Bsim M.numRegs p1 (decodeRegs Bsim M.numRegs u) ∨
                    v = encodeCfg Bsim M.numRegs p2 (decodeRegs Bsim M.numRegs u))) := by
            dsimp only [nlStep]; split_ifs with hcond
            · rfl
            · exact absurd ⟨huLt, hvLt⟩ hcond
          rw [hite]
          have hm : M.prog[pcOf Bsim M.numRegs u]? = some M.prog[pcOf Bsim M.numRegs u] :=
            List.getElem?_eq_getElem hpc1Lt
          have hMat := hMat10 M.prog[pcOf Bsim M.numRegs u] (by rw [Nat.sub_zero, hrg9_Pc1]; exact hm)
          rw [hrg9_Pc1, hrg9_Pc2] at hMat
          have huRegEq : (fun j => if j < M.numRegs then rg9 (dBase + j) else 0) = decodeRegs Bsim M.numRegs u := by
            funext j; dsimp only [decodeRegs]; split_ifs with hj
            · rw [hrg9_D' j hj]; dsimp only [decodeRegs]; simp only [hj, ↓reduceIte]
            · rfl
          rw [huRegEq] at hMat
          have hvEnc : encodeCfg Bsim M.numRegs (pcOf Bsim M.numRegs v) (decodeRegs Bsim M.numRegs v) = v :=
            encodeCfg_decode hBsim0 M.numRegs v
          have hEncRem2 : encodeRegs Bsim M.numRegs (decodeRegs Bsim M.numRegs v) = v % Bsim ^ M.numRegs := by
            have := hvEnc; dsimp only [encodeCfg, pcOf] at this
            rw [Nat.mul_comm (v / Bsim ^ M.numRegs) (Bsim ^ M.numRegs)] at this
            have hdiv := Nat.div_add_mod v (Bsim ^ M.numRegs)
            omega
          rw [hrg11_Pc2, hrg11_OutPc, hrg11_Enc', hrg11_Rem2, hm]
          cases hins : M.prog[pcOf Bsim M.numRegs u] with
          | det ins =>
              simp only [hins, nlInstrMatches] at hMat ⊢
              rcases hMat with ⟨hPcEq, hRegEq⟩
              simp only [decide_eq_true_eq]
              let st := lsExecInstr M.prog.length M.numRegs Bsim x (pcOf Bsim M.numRegs u)
                (decodeRegs Bsim M.numRegs u) ins
              have hstValid : ValidRegs Bsim M.numRegs st.2 :=
                (lsExecInstr_valid hBsim0 x hpc1Lt (validRegs_decodeRegs hBsim0 M.numRegs u) ins).2
              have hEncSt : encodeRegs Bsim M.numRegs (fun j => rg10 (dBase + j)) = encodeRegs Bsim M.numRegs st.2 :=
                encodeRegs_congr Bsim M.numRegs (fun j hj => hRegEq j hj)
              rw [hPcEq, hEncSt]
              constructor
              · rintro ⟨hpc, hrem⟩
                conv_lhs => rw [← hvEnc]
                dsimp only [encodeCfg]; rw [hpc, hEncRem2, hrem]
              · intro hv
                conv_lhs at hv => rw [← hvEnc]
                obtain ⟨hpc, hrg⟩ := encodeCfg_inj hBsim0 (validRegs_decodeRegs hBsim0 M.numRegs v) hstValid hv
                exact ⟨hpc, by rw [← hEncRem2, hrg]⟩
          | nondetBranch n1 n2 =>
              simp only [hins, nlInstrMatches] at hMat ⊢
              rcases hMat with ⟨hPcEq, hRegEq⟩
              simp only [decide_eq_true_eq]
              let p1 := if n1 < M.prog.length then n1 else pcOf Bsim M.numRegs u
              let p2 := if n2 < M.prog.length then n2 else pcOf Bsim M.numRegs u
              have hEncU : encodeRegs Bsim M.numRegs (fun j => rg10 (dBase + j)) =
                  encodeRegs Bsim M.numRegs (decodeRegs Bsim M.numRegs u) :=
                encodeRegs_congr Bsim M.numRegs (fun j hj => hRegEq j hj)
              rw [hPcEq, hEncU]
              constructor
              · rintro ⟨hpc, hrem⟩
                rcases Decidable.em (pcOf Bsim M.numRegs v = p1) with h1 | h1
                · left
                  conv_lhs => rw [← hvEnc]
                  dsimp only [p1, encodeCfg]
                  rw [show pcOf Bsim M.numRegs v = if n1 < M.prog.length then n1 else pcOf Bsim M.numRegs u from h1,
                    hEncRem2, ← hrem]
                · right
                  have hpc2 : pcOf Bsim M.numRegs v = p2 := by
                    rw [hpc]; exact ite_eq_right_iff.mpr fun hp => absurd hp h1
                  conv_lhs => rw [← hvEnc]
                  dsimp only [p2, encodeCfg]
                  rw [show pcOf Bsim M.numRegs v = if n2 < M.prog.length then n2 else pcOf Bsim M.numRegs u from hpc2,
                    hEncRem2, ← hrem]
              · intro hv
                rcases hv with h1 | h2
                · conv_lhs at h1 => rw [← hvEnc]
                  obtain ⟨hpc, hrg⟩ := encodeCfg_inj hBsim0 (validRegs_decodeRegs hBsim0 M.numRegs v)
                    (validRegs_decodeRegs hBsim0 M.numRegs u) h1
                  exact ⟨by rw [hpc]; exact (ite_eq_left_iff.mpr fun h => absurd rfl h).symm,
                    by rw [← hEncRem2, hrg]⟩
                · conv_lhs at h2 => rw [← hvEnc]
                  obtain ⟨hpc, hrg⟩ := encodeCfg_inj hBsim0 (validRegs_decodeRegs hBsim0 M.numRegs v)
                    (validRegs_decodeRegs hBsim0 M.numRegs u) h2
                  refine ⟨?_, by rw [← hEncRem2, hrg]⟩
                  rw [hpc]
                  rcases Decidable.em (p2 = p1) with heq | hne
                  · change p2 = if p2 = p1 then p1 else p2
                    rw [heq]; exact (ite_eq_left_iff.mpr fun _ => rfl).symm
                  · change p2 = if p2 = p1 then p1 else p2
                    exact (ite_eq_right_iff.mpr fun h => absurd h hne).symm
        have hReachB := lsReaches_trans hsD1 (lsReaches_trans (lsReaches_congr hsD2 rfl (by omega))
          (lsReaches_trans (lsReaches_congr hsDec rfl (by omega))
            (lsReaches_trans (lsReaches_congr hsDisp rfl (by omega))
              (lsReaches_trans (lsReaches_congr hsEnc rfl (by omega)) hsCmp))))
        have hLenB : offB + bBranch.length =
            offCmp + (lsIfEq rPc2 rOutPc
              (lsIfEq rEnc rRem2 [.setConst outReg 1 1] [.setConst outReg 0 1])
              [.setConst outReg 0 1]).length := by
          dsimp only [offCmp, bBranch, dispLen]
          simp only [lsSeq_length, List.length_singleton, lsDecodeAt_length, lsEncodeAt_length]; omega
        refine ⟨rg12, lsReaches_congr hReachB rfl hLenB.symm,
          validRegs_updateReg hB0 hvr11 outReg (if ans then 1 else 0),
          by dsimp [rg12]; rw [updateReg_same (by omega), hansIff]
             cases nlStepEdge M x (regs idxReg) <;> simp [Nat.mod_eq_of_lt hB0, Nat.mod_eq_of_lt (by omega : 1 < B)],
          fun j hj hne => by
            dsimp [rg12]; rw [updateReg_ne hne, hrg11_pres j (by omega),
              hPres10 j (by omega) (by omega) (by omega) (by omega),
              hrg9_pres j (by omega) (fun _ _ => by omega), hrg8_bel j hj]⟩
      obtain ⟨rgF, hsF, hvrF, hOutF, hBelF⟩ := hsB
      have hsIf := lsReaches_ifLt (r := r) (B := B) (x := x) (regs := rg6) (regs' := rgF) hA6 hExIf
        (fun _ => hsF) (fun hge => absurd (by rw [hrg6_U, hrg6_V]; exact huLt) hge)
      have hLenAll : off + (4 + M.spaceExp + 1 + M.numRegs + 1 + 1 + 1) +
          (lsIfLt rU rV bBranch [.setConst outReg 0 1]).length =
          off + (lsSeq (lsPowNBlock rBsim rTmp M.spaceExp) (lsSeq [.setConst rPr 1 1]
            (lsSeq (lsMulPowAux rPr rBsim M.numRegs) (lsSeq [.setConst rTmp M.prog.length 1]
              (lsSeq [.mul rV rTmp rPr 1] (lsSeq [.divMod rU rW idxReg rV 1]
                (lsIfLt rU rV bBranch [.setConst outReg 0 1]))))))).length := by
        simp only [lsSeq_length, lsPowNBlock_length, List.length_singleton, lsMulPowAux_length]; omega
      exact ⟨rgF, lsReaches_congr (lsReaches_trans hsPre hsIf) rfl hLenAll, hvrF, hOutF, hBelF⟩
    · have hElse : LSReaches P r B x
          (off + (4 + M.spaceExp + 1 + M.numRegs + 1 + 1 + 1) + 1 + bBranch.length + 1) rg6
          (off + (4 + M.spaceExp + 1 + M.numRegs + 1 + 1 + 1) + (lsIfLt rU rV bBranch [.setConst outReg 0 1]).length)
          (updateReg r B rg6 outReg 0) :=
        lsReaches_congr (lsReaches_setConst (r := r) (B := B) (x := x) (regs := rg6)
          (by convert lsBlockAt_if_else hA6 using 2)
          (by rw [lsIfLt_length, List.length_singleton] at hExIf; omega))
          rfl (by rw [lsIfLt_length, List.length_singleton]; omega)
      have hsIf := lsReaches_ifLt (r := r) (B := B) (x := x) (regs := rg6) (regs' := updateReg r B rg6 outReg 0)
        hA6 hExIf (fun hlt => absurd (by rwa [hrg6_U, hrg6_V] at hlt) huGe)
        (fun _ => by convert hElse using 2)
      have hLenAll : off + (4 + M.spaceExp + 1 + M.numRegs + 1 + 1 + 1) +
          (lsIfLt rU rV bBranch [.setConst outReg 0 1]).length =
          off + (lsSeq (lsPowNBlock rBsim rTmp M.spaceExp) (lsSeq [.setConst rPr 1 1]
            (lsSeq (lsMulPowAux rPr rBsim M.numRegs) (lsSeq [.setConst rTmp M.prog.length 1]
              (lsSeq [.mul rV rTmp rPr 1] (lsSeq [.divMod rU rW idxReg rV 1]
                (lsIfLt rU rV bBranch [.setConst outReg 0 1]))))))).length := by
        simp only [lsSeq_length, lsPowNBlock_length, List.length_singleton, lsMulPowAux_length]; omega
      have hEdgeFalse : nlStepEdge M x (regs idxReg) = false := by
        dsimp only [nlStepEdge, nlStep]
        split_ifs with h
        · exact absurd h.1 huGe
        · rfl
      refine ⟨updateReg r B rg6 outReg 0, lsReaches_congr (lsReaches_trans hsPre hsIf) rfl hLenAll,
        validRegs_updateReg hB0 hvr6 outReg 0,
        by rw [hEdgeFalse, updateReg_same (by omega), Nat.zero_mod]; rfl,
        fun j hj hne => by rw [updateReg_ne hne, hrg6_bel j hj]⟩

/-! ## Section 2: Immerman–Szelepcsényi Theorem (`NL = co-NL`) & `nlEvalConnBlock` -/

/-- Counts indices `i < m` satisfying Boolean predicate `p i = true`. -/
def countNatLt (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | m + 1 => countNatLt p m + if p m then 1 else 0

/-- Upper bound `countNatLt p m ≤ m`. -/
theorem countNatLt_le (p : Nat → Bool) : ∀ m, countNatLt p m ≤ m
  | 0 => Nat.zero_le 0
  | m + 1 => by dsimp only [countNatLt]; have := countNatLt_le p m; split_ifs <;> omega

/-- Congruence for `countNatLt` on `[0, m)`. -/
theorem countNatLt_congr {p q : Nat → Bool} :
    ∀ {m : Nat}, (∀ i < m, p i = q i) → countNatLt p m = countNatLt q m
  | 0, _ => rfl
  | m + 1, h => by
      dsimp only [countNatLt]
      rw [countNatLt_congr (fun i hi => h i (Nat.lt_succ_of_lt hi)), h m (Nat.lt_succ_self m)]

/-- Unfolding `graphReachBool edge V (d + 1) src w` as an existential witness over `z < V`. -/
theorem graphReachBool_succ_iff {edge : Nat → Nat → Bool} {V : Nat}
    (hedge : ∀ u v, u < V → edge u v = true → v < V) {d src w : Nat} (hw : w < V) :
    graphReachBool edge V (d + 1) src w = true ↔
      ∃ z < V, graphReachBool edge V d src z = true ∧ (z = w ∨ edge z w = true) := by
  rw [graphReachBool_eq_true_iff edge V hedge src (d + 1) w]
  constructor
  · rintro (h0 | ⟨z, hz, hzd, hzw⟩)
    · exact ⟨w, hw, (graphReachBool_eq_true_iff edge V hedge src d w).mpr h0, Or.inl rfl⟩
    · exact ⟨z, hz, (graphReachBool_eq_true_iff edge V hedge src d z).mpr hzd, Or.inr hzw⟩
  · rintro ⟨z, hz, hzd, rfl | hzw⟩
    · exact Or.inl ((graphReachBool_eq_true_iff edge V hedge src d z).mp hzd)
    · exact Or.inr ⟨z, hz, (graphReachBool_eq_true_iff edge V hedge src d z).mp hzd, hzw⟩

/-- Single-instruction deterministic block validity in `NLBlockValid`. -/
theorem nlBlockValid_singleton_det {r base : Nat} {ins : LSInstr}
    (hv : ins.valid r 2 = true) (hnh : ins.isNonHalt = true) (hp : ins.preservesBelow base = true) :
    NLBlockValid r base [.det ins] := fun x hx => by
  rcases List.mem_singleton.mp hx with rfl
  have hna : (NLInstr.det ins).isNonAccept = true := by
    cases ins <;> simp_all [NLInstr.isNonAccept, LSInstr.isNonHalt]
  exact ⟨hv, hna, hnh, hp⟩

/-- Nondeterministic choice block validity in `NLBlockValid`. -/
theorem nlBlockValid_choice {r base : Nat} (hr : 1 ≤ r) {b₁ b₂ : List NLInstr}
    (h1 : NLBlockValid r base b₁) (h2 : NLBlockValid r base b₂) :
    NLBlockValid r base (nlChoice b₁ b₂) :=
  nlBlockValid_branch2 (hdr := .nondetBranch) hr (fun _ _ => ⟨by simp [NLInstr.valid], rfl, trivial⟩) h1 h2

/-- Equality branch block validity in `NLBlockValid`. -/
theorem nlBlockValid_ifEq {r base a b : Nat} (hr : 1 ≤ r) (ha : a < r) (hb : b < r)
    {bT bE : List NLInstr} (hT : NLBlockValid r base bT) (hE : NLBlockValid r base bE) :
    NLBlockValid r base (nlIfEq a b bT bE) :=
  nlBlockValid_branch2 (hdr := fun n1 n2 => .det (.branchEq a b n1 n2)) hr
    (fun _ _ => ⟨by simp [NLInstr.valid, LSInstr.valid, ha, hb], rfl, ⟨rfl, rfl⟩⟩) hT hE

/-- Strict-inequality branch block validity in `NLBlockValid`. -/
theorem nlBlockValid_ifLt {r base a b : Nat} (hr : 1 ≤ r) (ha : a < r) (hb : b < r)
    {bT bE : List NLInstr} (hT : NLBlockValid r base bT) (hE : NLBlockValid r base bE) :
    NLBlockValid r base (nlIfLt a b bT bE) :=
  nlBlockValid_branch2 (hdr := fun n1 n2 => .det (.branchLt a b n1 n2)) hr
    (fun _ _ => ⟨by simp [NLInstr.valid, LSInstr.valid, ha, hb], rfl, ⟨rfl, rfl⟩⟩) hT hE

/-- Length of `nlChoice b₁ b₂`. -/
@[simp] theorem nlChoice_length (b₁ b₂ : List NLInstr) :
    (nlChoice b₁ b₂).length = 1 + b₁.length + 1 + b₂.length := nlBranch2_length _ _ _

/-- Length of `nlIfEq a b bT bE`. -/
@[simp] theorem nlIfEq_length (a b : Nat) (bT bE : List NLInstr) :
    (nlIfEq a b bT bE).length = 1 + bT.length + 1 + bE.length := nlBranch2_length _ _ _

/-- Length of `nlIfLt a b bT bE`. -/
@[simp] theorem nlIfLt_length (a b : Nat) (bT bE : List NLInstr) :
    (nlIfLt a b bT bE).length = 1 + bT.length + 1 + bE.length := nlBranch2_length _ _ _

/-- Empty block placement predicate `NLBlockAt P off []`. -/
theorem nlBlockAt_nil (P : List NLInstr) (off : Nat) (h : off ≤ P.length) :
    NLBlockAt P off [] := ⟨h, fun _ hi => by cases hi⟩

private theorem lsRunState_add_local (P : List LSInstr) (r B : Nat) (x : Word) :
    ∀ t₁ t₂ st, lsRunState P r B x st (t₁ + t₂) = lsRunState P r B x (lsRunState P r B x st t₁) t₂
  | 0, _, st => by simp [lsRunState]
  | t₁ + 1, t₂, st => by
      rw [Nat.succ_add]; dsimp only [lsRunState]; exact lsRunState_add_local P r B x t₁ t₂ _

private theorem nlBlockSteps_det_block_complete {P : List NLInstr} {r B off : Nat} {x : Word} {blk : List LSInstr}
    {regs regs' : Nat → Nat} (hB : 0 < B) (hvr : ValidRegs B r regs)
    (hVal : LSBlockValid r 0 blk) (hAt : NLBlockAt P off (blk.map NLInstr.det))
    (hEx : off + (blk.map NLInstr.det).length < P.length)
    (hReach : LSReaches (blk ++ [.halt false]) r B x 0 regs blk.length regs') :
    ∃ k, NLBlockSteps P r B x off (off + (blk.map NLInstr.det).length) k
      (encodeCfg B r off regs) (encodeCfg B r (off + (blk.map NLInstr.det).length) regs') := by
  rw [List.length_map] at hEx ⊢
  exact lsReaches_haltTail_to_nlBlockSteps hB x hVal hAt hEx hvr hReach

private theorem nlBlockSteps_det_block_sound {P : List NLInstr} {r B off k : Nat} {x : Word} {blk : List LSInstr}
    {regs : Nat → Nat} {cOut : Nat} (hB : 0 < B) (hvr : ValidRegs B r regs)
    (hVal : LSBlockValid r 0 blk) (hAt : NLBlockAt P off (blk.map NLInstr.det))
    (hEx : off + (blk.map NLInstr.det).length < P.length)
    (hSteps : NLBlockSteps P r B x off (off + (blk.map NLInstr.det).length) k (encodeCfg B r off regs) cOut)
    (hpcOut : pcOf B r cOut = off + (blk.map NLInstr.det).length)
    {regs' : Nat → Nat} (hReach : LSReaches (blk ++ [.halt false]) r B x 0 regs blk.length regs') :
    decodeRegs B r cOut = regs' := by
  rw [List.length_map] at hEx hSteps hpcOut
  obtain ⟨t0, ht0⟩ := hReach
  obtain ⟨t1, ht1⟩ := nlBlockSteps_det_to_lsRunState hB x hVal hAt hEx (Nat.zero_le _) hvr hSteps hpcOut
  have h1 : lsRunState (blk ++ [.halt false]) r B x (0, regs) (t0 + t1) = (blk.length, regs') := by
    rw [lsRunState_add_local, ht0, lsRunState_haltTail_stable]
  have h2 : lsRunState (blk ++ [.halt false]) r B x (0, regs) (t1 + t0) = (blk.length, decodeRegs B r cOut) := by
    rw [lsRunState_add_local, ht1, lsRunState_haltTail_stable]
  rw [Nat.add_comm] at h1; rw [h1] at h2
  exact (Prod.mk.injEq ..).mp h2 |>.2.symm

/-- Soundness for `.setConst` lifted into an `NLBlock`. -/
theorem nlBlockSteps_setConst_sound {P : List NLInstr} {r B off dst val k : Nat} {x : Word}
    {regs : Nat → Nat} {cOut : Nat} (hB : 0 < B) (hdst : dst < r) (hvr : ValidRegs B r regs)
    (hAt : NLBlockAt P off [.det (.setConst dst val 1)]) (hEx : off + 1 < P.length)
    (hSteps : NLBlockSteps P r B x off (off + 1) k (encodeCfg B r off regs) cOut)
    (hpcOut : pcOf B r cOut = off + 1) :
    decodeRegs B r cOut = updateReg r B regs dst val :=
  nlBlockSteps_det_block_sound (blk := [.setConst dst val 1]) hB hvr
    (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact ⟨by simp [LSInstr.valid, hdst], rfl, rfl⟩)
    hAt (by simp [hEx]) hSteps (by simpa using hpcOut)
    (lsReaches_setConst (lsBlockAt_haltTail [.setConst dst val 1]) (by simp))

/-- Completeness for `.setConst` lifted into an `NLBlock`. -/
theorem nlBlockSteps_setConst_complete {P : List NLInstr} {r B off dst val : Nat} (x : Word)
    {regs : Nat → Nat} (hB : 0 < B) (hdst : dst < r) (hvr : ValidRegs B r regs)
    (hAt : NLBlockAt P off [.det (.setConst dst val 1)]) (hEx : off + 1 < P.length) :
    ∃ k, NLBlockSteps P r B x off (off + 1) k (encodeCfg B r off regs)
      (encodeCfg B r (off + 1) (updateReg r B regs dst val)) :=
  nlBlockSteps_det_block_complete (blk := [.setConst dst val 1]) hB hvr
    (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact ⟨by simp [LSInstr.valid, hdst], rfl, rfl⟩)
    hAt (by simp [hEx]) (lsReaches_setConst (lsBlockAt_haltTail [.setConst dst val 1]) (by simp))

/-- Soundness for `.copy` lifted into an `NLBlock`. -/
theorem nlBlockSteps_copy_sound {P : List NLInstr} {r B off dst src k : Nat} {x : Word}
    {regs : Nat → Nat} {cOut : Nat} (hB : 0 < B) (hdst : dst < r) (hsrc : src < r) (hvr : ValidRegs B r regs)
    (hAt : NLBlockAt P off [.det (.copy dst src 1)]) (hEx : off + 1 < P.length)
    (hSteps : NLBlockSteps P r B x off (off + 1) k (encodeCfg B r off regs) cOut)
    (hpcOut : pcOf B r cOut = off + 1) :
    decodeRegs B r cOut = updateReg r B regs dst (regs src) :=
  nlBlockSteps_det_block_sound (blk := [.copy dst src 1]) hB hvr
    (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact ⟨by simp [LSInstr.valid, hdst, hsrc], rfl, rfl⟩)
    hAt (by simp [hEx]) hSteps (by simpa using hpcOut)
    (lsReaches_copy (lsBlockAt_haltTail [.copy dst src 1]) (by simp))

/-- Completeness for `.copy` lifted into an `NLBlock`. -/
theorem nlBlockSteps_copy_complete {P : List NLInstr} {r B off dst src : Nat} (x : Word)
    {regs : Nat → Nat} (hB : 0 < B) (hdst : dst < r) (hsrc : src < r) (hvr : ValidRegs B r regs)
    (hAt : NLBlockAt P off [.det (.copy dst src 1)]) (hEx : off + 1 < P.length) :
    ∃ k, NLBlockSteps P r B x off (off + 1) k (encodeCfg B r off regs)
      (encodeCfg B r (off + 1) (updateReg r B regs dst (regs src))) :=
  nlBlockSteps_det_block_complete (blk := [.copy dst src 1]) hB hvr
    (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact ⟨by simp [LSInstr.valid, hdst, hsrc], rfl, rfl⟩)
    hAt (by simp [hEx]) (lsReaches_copy (lsBlockAt_haltTail [.copy dst src 1]) (by simp))

/-- Soundness for `.inc` lifted into an `NLBlock`. -/
theorem nlBlockSteps_inc_sound {P : List NLInstr} {r B off dst k : Nat} {x : Word}
    {regs : Nat → Nat} {cOut : Nat} (hB : 0 < B) (hdst : dst < r) (hvr : ValidRegs B r regs)
    (hAt : NLBlockAt P off [.det (.inc dst 1)]) (hEx : off + 1 < P.length)
    (hSteps : NLBlockSteps P r B x off (off + 1) k (encodeCfg B r off regs) cOut)
    (hpcOut : pcOf B r cOut = off + 1) :
    decodeRegs B r cOut = updateReg r B regs dst (regs dst + 1) :=
  nlBlockSteps_det_block_sound (blk := [.inc dst 1]) hB hvr
    (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact ⟨by simp [LSInstr.valid, hdst], rfl, rfl⟩)
    hAt (by simp [hEx]) hSteps (by simpa using hpcOut)
    (lsReaches_inc (lsBlockAt_haltTail [.inc dst 1]) (by simp))

/-- Completeness for `.inc` lifted into an `NLBlock`. -/
theorem nlBlockSteps_inc_complete {P : List NLInstr} {r B off dst : Nat} (x : Word)
    {regs : Nat → Nat} (hB : 0 < B) (hdst : dst < r) (hvr : ValidRegs B r regs)
    (hAt : NLBlockAt P off [.det (.inc dst 1)]) (hEx : off + 1 < P.length) :
    ∃ k, NLBlockSteps P r B x off (off + 1) k (encodeCfg B r off regs)
      (encodeCfg B r (off + 1) (updateReg r B regs dst (regs dst + 1))) :=
  nlBlockSteps_det_block_complete (blk := [.inc dst 1]) hB hvr
    (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact ⟨by simp [LSInstr.valid, hdst], rfl, rfl⟩)
    hAt (by simp [hEx]) (lsReaches_inc (lsBlockAt_haltTail [.inc dst 1]) (by simp))

private theorem nlBlockSteps_mul_sound {P : List NLInstr} {r B off dst a b k : Nat} {x : Word}
    {regs : Nat → Nat} {cOut : Nat} (hB : 0 < B) (hdst : dst < r) (ha : a < r) (hb : b < r)
    (hvr : ValidRegs B r regs)
    (hAt : NLBlockAt P off [.det (.mul dst a b 1)]) (hEx : off + 1 < P.length)
    (hSteps : NLBlockSteps P r B x off (off + 1) k (encodeCfg B r off regs) cOut)
    (hpcOut : pcOf B r cOut = off + 1) :
    decodeRegs B r cOut = updateReg r B regs dst (regs a * regs b) :=
  nlBlockSteps_det_block_sound (blk := [.mul dst a b 1]) hB hvr
    (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact ⟨by simp [LSInstr.valid, hdst, ha, hb], rfl, rfl⟩)
    hAt (by simp [hEx]) hSteps (by simpa using hpcOut)
    (lsReaches_mul (lsBlockAt_haltTail [.mul dst a b 1]) (by simp))

private theorem nlBlockSteps_mul_complete {P : List NLInstr} {r B off dst a b : Nat} (x : Word)
    {regs : Nat → Nat} (hB : 0 < B) (hdst : dst < r) (ha : a < r) (hb : b < r)
    (hvr : ValidRegs B r regs)
    (hAt : NLBlockAt P off [.det (.mul dst a b 1)]) (hEx : off + 1 < P.length) :
    ∃ k, NLBlockSteps P r B x off (off + 1) k (encodeCfg B r off regs)
      (encodeCfg B r (off + 1) (updateReg r B regs dst (regs a * regs b))) :=
  nlBlockSteps_det_block_complete (blk := [.mul dst a b 1]) hB hvr
    (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact ⟨by simp [LSInstr.valid, hdst, ha, hb], rfl, rfl⟩)
    hAt (by simp [hEx]) (lsReaches_mul (lsBlockAt_haltTail [.mul dst a b 1]) (by simp))

private theorem nlBlockSteps_add_sound {P : List NLInstr} {r B off dst a b k : Nat} {x : Word}
    {regs : Nat → Nat} {cOut : Nat} (hB : 0 < B) (hdst : dst < r) (ha : a < r) (hb : b < r)
    (hvr : ValidRegs B r regs)
    (hAt : NLBlockAt P off [.det (.add dst a b 1)]) (hEx : off + 1 < P.length)
    (hSteps : NLBlockSteps P r B x off (off + 1) k (encodeCfg B r off regs) cOut)
    (hpcOut : pcOf B r cOut = off + 1) :
    decodeRegs B r cOut = updateReg r B regs dst (regs a + regs b) :=
  nlBlockSteps_det_block_sound (blk := [.add dst a b 1]) hB hvr
    (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact ⟨by simp [LSInstr.valid, hdst, ha, hb], rfl, rfl⟩)
    hAt (by simp [hEx]) hSteps (by simpa using hpcOut)
    (lsReaches_add (lsBlockAt_haltTail [.add dst a b 1]) (by simp))

private theorem nlBlockSteps_add_complete {P : List NLInstr} {r B off dst a b : Nat} (x : Word)
    {regs : Nat → Nat} (hB : 0 < B) (hdst : dst < r) (ha : a < r) (hb : b < r)
    (hvr : ValidRegs B r regs)
    (hAt : NLBlockAt P off [.det (.add dst a b 1)]) (hEx : off + 1 < P.length) :
    ∃ k, NLBlockSteps P r B x off (off + 1) k (encodeCfg B r off regs)
      (encodeCfg B r (off + 1) (updateReg r B regs dst (regs a + regs b))) :=
  nlBlockSteps_det_block_complete (blk := [.add dst a b 1]) hB hvr
    (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact ⟨by simp [LSInstr.valid, hdst, ha, hb], rfl, rfl⟩)
    hAt (by simp [hEx]) (lsReaches_add (lsBlockAt_haltTail [.add dst a b 1]) (by simp))

private theorem nlBlockSteps_divMod_sound {P : List NLInstr} {r B off qDst remDst a b k : Nat} {x : Word}
    {regs : Nat → Nat} {cOut : Nat} (hB : 0 < B) (hq : qDst < r) (hrem : remDst < r)
    (ha : a < r) (hb : b < r) (hbnz : regs b ≠ 0) (hvr : ValidRegs B r regs)
    (hAt : NLBlockAt P off [.det (.divMod qDst remDst a b 1)]) (hEx : off + 1 < P.length)
    (hSteps : NLBlockSteps P r B x off (off + 1) k (encodeCfg B r off regs) cOut)
    (hpcOut : pcOf B r cOut = off + 1) :
    decodeRegs B r cOut = updateReg r B (updateReg r B regs qDst (regs a / regs b)) remDst (regs a % regs b) :=
  nlBlockSteps_det_block_sound (blk := [.divMod qDst remDst a b 1]) hB hvr
    (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact ⟨by simp [LSInstr.valid, hq, hrem, ha, hb], rfl, rfl⟩)
    hAt (by simp [hEx]) hSteps (by simpa using hpcOut)
    (lsReaches_divMod (lsBlockAt_haltTail [.divMod qDst remDst a b 1]) (by simp) hbnz)

private theorem nlBlockSteps_divMod_complete {P : List NLInstr} {r B off qDst remDst a b : Nat} (x : Word)
    {regs : Nat → Nat} (hB : 0 < B) (hq : qDst < r) (hrem : remDst < r)
    (ha : a < r) (hb : b < r) (hbnz : regs b ≠ 0) (hvr : ValidRegs B r regs)
    (hAt : NLBlockAt P off [.det (.divMod qDst remDst a b 1)]) (hEx : off + 1 < P.length) :
    ∃ k, NLBlockSteps P r B x off (off + 1) k (encodeCfg B r off regs)
      (encodeCfg B r (off + 1)
        (updateReg r B (updateReg r B regs qDst (regs a / regs b)) remDst (regs a % regs b))) :=
  nlBlockSteps_det_block_complete (blk := [.divMod qDst remDst a b 1]) hB hvr
    (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact ⟨by simp [LSInstr.valid, hq, hrem, ha, hb], rfl, rfl⟩)
    hAt (by simp [hEx]) (lsReaches_divMod (lsBlockAt_haltTail [.divMod qDst remDst a b 1]) (by simp) hbnz)

private theorem nlBranch2_hdr_at {P : List NLInstr} {off : Nat} {hdr : Nat → Nat → NLInstr}
    {b₁ b₂ : List NLInstr} (hAt : NLBlockAt P off (nlBranch2 hdr b₁ b₂)) :
    P[off]? = some ((hdr 1 (1 + b₁.length + 1)).shift off) := by
  simpa [nlBranch2] using hAt.2 0 (by simp [nlBranch2])

private theorem nlChoice_hdr_at {P : List NLInstr} {off : Nat} {b₁ b₂ : List NLInstr}
    (hAt : NLBlockAt P off (nlChoice b₁ b₂)) :
    P[off]? = some (.nondetBranch (off + 1) (off + 1 + b₁.length + 1)) := by
  have h := nlBranch2_hdr_at hAt
  dsimp only [NLInstr.shift, NLInstr.mapTarget] at h
  rwa [show 1 + off = off + 1 by omega, show 1 + b₁.length + 1 + off = off + 1 + b₁.length + 1 by omega] at h

private theorem nlIfEq_hdr_at {P : List NLInstr} {off a b : Nat} {bT bE : List NLInstr}
    (hAt : NLBlockAt P off (nlIfEq a b bT bE)) :
    P[off]? = some (.det (.branchEq a b (off + 1) (off + 1 + bT.length + 1))) := by
  have h := nlBranch2_hdr_at hAt
  dsimp only [NLInstr.shift, NLInstr.mapTarget, LSInstr.mapTarget] at h
  rwa [show 1 + off = off + 1 by omega, show 1 + bT.length + 1 + off = off + 1 + bT.length + 1 by omega] at h

private theorem nlIfLt_hdr_at {P : List NLInstr} {off a b : Nat} {bT bE : List NLInstr}
    (hAt : NLBlockAt P off (nlIfLt a b bT bE)) :
    P[off]? = some (.det (.branchLt a b (off + 1) (off + 1 + bT.length + 1))) := by
  have h := nlBranch2_hdr_at hAt
  dsimp only [NLInstr.shift, NLInstr.mapTarget, LSInstr.mapTarget] at h
  rwa [show 1 + off = off + 1 by omega, show 1 + bT.length + 1 + off = off + 1 + bT.length + 1 by omega] at h

private theorem nlStep_nondet_at {P : List NLInstr} {r B : Nat} {x : Word} {c1 c2 n1 n2 : Nat}
    (hc1 : c1 < P.length * B ^ r) (hc2 : c2 < P.length * B ^ r)
    (hp : P[pcOf B r c1]? = some (.nondetBranch n1 n2))
    (hmem : c2 = encodeCfg B r (if n1 < P.length then n1 else pcOf B r c1) (decodeRegs B r c1) ∨
      c2 = encodeCfg B r (if n2 < P.length then n2 else pcOf B r c1) (decodeRegs B r c1)) :
    nlStep P r B x c1 c2 = true := by
  dsimp only [nlStep]; rw [ite_eq_left_iff.mpr fun h => absurd ⟨hc1, hc2⟩ h, hp]
  exact decide_eq_true hmem

/-- Soundness decomposition for `nlChoice b₁ b₂`. -/
theorem nlBlockSteps_choice_sound {P : List NLInstr} {r base B off k : Nat} (hB : 0 < B) (x : Word)
    {b₁ b₂ : List NLInstr} (hV1 : NLBlockValid r base b₁) (hV2 : NLBlockValid r base b₂)
    (hAt : NLBlockAt P off (nlChoice b₁ b₂)) {regs : Nat → Nat} (hvr : ValidRegs B r regs)
    {cOut : Nat} (hSteps : NLBlockSteps P r B x off (off + (nlChoice b₁ b₂).length) k (encodeCfg B r off regs) cOut)
    (hpcOut : pcOf B r cOut = off + (nlChoice b₁ b₂).length) :
    (∃ k₁ cMid, NLBlockSteps P r B x (off + 1) (off + 1 + b₁.length) k₁ (encodeCfg B r (off + 1) regs) cMid ∧
      pcOf B r cMid = off + 1 + b₁.length ∧ decodeRegs B r cOut = decodeRegs B r cMid) ∨
    (∃ k₂, NLBlockSteps P r B x (off + 1 + b₁.length + 1) (off + (nlChoice b₁ b₂).length) k₂
      (encodeCfg B r (off + 1 + b₁.length + 1) regs) cOut) := by
  have hExit : off + (nlChoice b₁ b₂).length < P.length := by
    have hlt := nlBlockSteps_dst_lt hSteps
    have hpcLt : pcOf B r cOut < P.length := by dsimp only [pcOf]; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    rwa [hpcOut] at hpcLt
  cases hSteps with
  | refl => rw [pcOf_encodeCfg hB, nlChoice_length] at hpcOut; omega
  | @step k' _ w _ hIn hedge hrest =>
      have hp0 := nlChoice_hdr_at hAt
      dsimp only [nlStep] at hedge; split_ifs at hedge with hc
      rw [pcOf_encodeCfg hB, decodeRegs_encodeCfg hB r _ hvr, hp0] at hedge
      simp only [show off + 1 < P.length by rw [nlChoice_length] at hExit; omega,
        show off + 1 + b₁.length + 1 < P.length by rw [nlChoice_length] at hExit; omega,
        ↓reduceIte, decide_eq_true_eq] at hedge
      have helim := nlBlockSteps_branch2_elim hB x hV1 hV2 hAt hrest hpcOut
      rcases hedge with rfl | rfl
      · exact Or.inl (helim.1 (pcOf_encodeCfg hB r _ _))
      · exact Or.inr ⟨k', helim.2 (pcOf_encodeCfg hB r _ _)⟩

/-- Left-branch completeness for `nlChoice b₁ b₂`. -/
theorem nlBlockSteps_choice_complete_left {P : List NLInstr} {r B off k : Nat} {x : Word}
    {b₁ b₂ : List NLInstr} {regs : Nat → Nat} {cOut : Nat} (hB : 0 < B) (hvr : ValidRegs B r regs)
    (hAt : NLBlockAt P off (nlChoice b₁ b₂)) (hExit : off + (nlChoice b₁ b₂).length < P.length)
    (hB1 : NLBlockSteps P r B x (off + 1) (off + 1 + b₁.length) k (encodeCfg B r (off + 1) regs) cOut)
    (hpc : pcOf B r cOut = off + 1 + b₁.length) :
    ∃ k', NLBlockSteps P r B x off (off + (nlChoice b₁ b₂).length) k' (encodeCfg B r off regs)
      (encodeCfg B r (off + (nlChoice b₁ b₂).length) (decodeRegs B r cOut)) := by
  have hp0 := nlChoice_hdr_at hAt
  have hs0 : nlStep P r B x (encodeCfg B r off regs) (encodeCfg B r (off + 1) regs) = true :=
    nlStep_nondet_at (encodeCfg_lt hB (by rw [nlChoice_length] at hExit; omega) _)
      (encodeCfg_lt hB (by rw [nlChoice_length] at hExit; omega) _)
      (by rw [pcOf_encodeCfg hB]; exact hp0)
      (Or.inl (by rw [decodeRegs_encodeCfg hB r _ hvr,
        ite_eq_left_iff.mpr fun h => absurd (show off + 1 < P.length by rw [nlChoice_length] at hExit; omega) h]))
  exact nlBlockSteps_branch2_left hB hAt hExit hs0 hB1 hpc

/-- Right-branch completeness for `nlChoice b₁ b₂`. -/
theorem nlBlockSteps_choice_complete_right {P : List NLInstr} {r B off k : Nat} {x : Word}
    {b₁ b₂ : List NLInstr} {regs : Nat → Nat} {cOut : Nat} (hB : 0 < B) (hvr : ValidRegs B r regs)
    (hAt : NLBlockAt P off (nlChoice b₁ b₂)) (hExit : off + (nlChoice b₁ b₂).length < P.length)
    (hB2 : NLBlockSteps P r B x (off + 1 + b₁.length + 1) (off + (nlChoice b₁ b₂).length) k
      (encodeCfg B r (off + 1 + b₁.length + 1) regs) cOut) :
    ∃ k', NLBlockSteps P r B x off (off + (nlChoice b₁ b₂).length) k' (encodeCfg B r off regs) cOut := by
  have hp0 := nlChoice_hdr_at hAt
  have hs0 : nlStep P r B x (encodeCfg B r off regs) (encodeCfg B r (off + 1 + b₁.length + 1) regs) = true :=
    nlStep_nondet_at (encodeCfg_lt hB (by rw [nlChoice_length] at hExit; omega) _)
      (encodeCfg_lt hB (by rw [nlChoice_length] at hExit; omega) _)
      (by rw [pcOf_encodeCfg hB]; exact hp0)
      (Or.inr (by rw [decodeRegs_encodeCfg hB r _ hvr,
        ite_eq_left_iff.mpr fun h =>
          absurd (show off + 1 + b₁.length + 1 < P.length by rw [nlChoice_length] at hExit; omega) h]))
  exact ⟨k + 1, .step (by rw [pcOf_encodeCfg hB, nlChoice_length]; omega) hs0
    (nlBlockSteps_mono_bounds (by omega) (Nat.le_refl _) hB2)⟩

private theorem nlBlockSteps_branch2_det_sound {P : List NLInstr} {r base B off k : Nat} (hB : 0 < B) (x : Word)
    {hdr : Nat → Nat → NLInstr} {b₁ b₂ : List NLInstr} (hV1 : NLBlockValid r base b₁) (hV2 : NLBlockValid r base b₂)
    (hAt : NLBlockAt P off (nlBranch2 hdr b₁ b₂)) {regs : Nat → Nat} (hvr : ValidRegs B r regs)
    {cOut : Nat}
    (hSteps : NLBlockSteps P r B x off (off + (nlBranch2 hdr b₁ b₂).length) k (encodeCfg B r off regs) cOut)
    (hpcOut : pcOf B r cOut = off + (nlBranch2 hdr b₁ b₂).length) (cond : Bool)
    (hHdr : ∀ c, nlStep P r B x (encodeCfg B r off regs) c = true →
      c = encodeCfg B r (if cond then off + 1 else off + 1 + b₁.length + 1) regs) :
    (cond = true → ∃ k₁ cMid, NLBlockSteps P r B x (off + 1) (off + 1 + b₁.length) k₁
      (encodeCfg B r (off + 1) regs) cMid ∧ pcOf B r cMid = off + 1 + b₁.length ∧
      decodeRegs B r cOut = decodeRegs B r cMid) ∧
    (cond = false → ∃ k₂, NLBlockSteps P r B x (off + 1 + b₁.length + 1) (off + (nlBranch2 hdr b₁ b₂).length) k₂
      (encodeCfg B r (off + 1 + b₁.length + 1) regs) cOut) := by
  let _ := hvr
  cases hSteps with
  | refl => rw [pcOf_encodeCfg hB, nlBranch2_length] at hpcOut; omega
  | @step k' _ w _ _ hedge hrest =>
      have hw := hHdr w hedge
      have helim := nlBlockSteps_branch2_elim hB x hV1 hV2 hAt hrest hpcOut
      constructor
      · intro ht; rw [ht] at hw; simp only [↓reduceIte] at hw; rw [hw] at helim; exact helim.1 (pcOf_encodeCfg hB r _ _)
      · intro hf; rw [hf] at hw; simp only [Bool.false_eq_true, ↓reduceIte] at hw
        rw [hw] at helim; exact ⟨k', helim.2 (pcOf_encodeCfg hB r _ _)⟩

/-- Soundness decomposition for `nlIfEq`. -/
theorem nlBlockSteps_ifEq_sound {P : List NLInstr} {r base B off a b k : Nat} (hB : 0 < B) (x : Word)
    {bT bE : List NLInstr} (hVT : NLBlockValid r base bT) (hVE : NLBlockValid r base bE)
    (hAt : NLBlockAt P off (nlIfEq a b bT bE)) {regs : Nat → Nat} (hvr : ValidRegs B r regs)
    {cOut : Nat} (hSteps : NLBlockSteps P r B x off (off + (nlIfEq a b bT bE).length) k (encodeCfg B r off regs) cOut)
    (hpcOut : pcOf B r cOut = off + (nlIfEq a b bT bE).length) :
    (regs a = regs b → ∃ k₁ cMid, NLBlockSteps P r B x (off + 1) (off + 1 + bT.length) k₁
      (encodeCfg B r (off + 1) regs) cMid ∧ pcOf B r cMid = off + 1 + bT.length ∧
      decodeRegs B r cOut = decodeRegs B r cMid) ∧
    (regs a ≠ regs b → ∃ k₂, NLBlockSteps P r B x (off + 1 + bT.length + 1) (off + (nlIfEq a b bT bE).length) k₂
      (encodeCfg B r (off + 1 + bT.length + 1) regs) cOut) := by
  have hExit : off + (nlIfEq a b bT bE).length < P.length := by
    have hlt := nlBlockSteps_dst_lt hSteps
    have hpcLt : pcOf B r cOut < P.length := by dsimp only [pcOf]; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    rwa [hpcOut] at hpcLt
  have hp0 := nlIfEq_hdr_at hAt
  have h := nlBlockSteps_branch2_det_sound hB x hVT hVE hAt hvr hSteps hpcOut (decide (regs a = regs b)) (fun c hc => by
    dsimp only [nlStep] at hc; split_ifs at hc with hlt
    rw [pcOf_encodeCfg hB, decodeRegs_encodeCfg hB r _ hvr, hp0] at hc
    rcases Decidable.em (regs a = regs b) with heq | hne
    · simp only [lsExecInstr, heq, ↓reduceIte,
        show off + 1 < P.length by rw [nlIfEq_length] at hExit; omega, decide_eq_true_eq] at hc
      simpa [heq] using hc
    · simp only [lsExecInstr, hne, ↓reduceIte,
        show off + 1 + bT.length + 1 < P.length by rw [nlIfEq_length] at hExit; omega, decide_eq_true_eq] at hc
      simpa [hne] using hc)
  exact ⟨fun heq => h.1 (decide_eq_true heq), fun hne => h.2 (decide_eq_false hne)⟩

/-- Positive-branch completeness for `nlIfEq`. -/
theorem nlBlockSteps_ifEq_complete_pos {P : List NLInstr} {r B off a b k : Nat} {x : Word}
    {bT bE : List NLInstr} {regs : Nat → Nat} {cOut : Nat} (hB : 0 < B) (hvr : ValidRegs B r regs)
    (hAt : NLBlockAt P off (nlIfEq a b bT bE)) (hExit : off + (nlIfEq a b bT bE).length < P.length)
    (heq : regs a = regs b)
    (hBT : NLBlockSteps P r B x (off + 1) (off + 1 + bT.length) k (encodeCfg B r (off + 1) regs) cOut)
    (hpc : pcOf B r cOut = off + 1 + bT.length) :
    ∃ k', NLBlockSteps P r B x off (off + (nlIfEq a b bT bE).length) k' (encodeCfg B r off regs)
      (encodeCfg B r (off + (nlIfEq a b bT bE).length) (decodeRegs B r cOut)) := by
  have hp0 := nlIfEq_hdr_at hAt
  have hs0 : nlStep P r B x (encodeCfg B r off regs) (encodeCfg B r (off + 1) regs) = true := by
    dsimp only [nlStep]
    rw [ite_eq_left_iff.mpr fun h => absurd ⟨encodeCfg_lt hB (by rw [nlIfEq_length] at hExit; omega) _,
      encodeCfg_lt hB (by rw [nlIfEq_length] at hExit; omega) _⟩ h,
      pcOf_encodeCfg hB, decodeRegs_encodeCfg hB r _ hvr, hp0]
    simp only [lsExecInstr, heq, show off + 1 < P.length by rw [nlIfEq_length] at hExit; omega, ↓reduceIte,
      decide_eq_true_eq]
  exact nlBlockSteps_branch2_left hB hAt hExit hs0 hBT hpc

/-- Negative-branch completeness for `nlIfEq`. -/
theorem nlBlockSteps_ifEq_complete_neg {P : List NLInstr} {r B off a b k : Nat} {x : Word}
    {bT bE : List NLInstr} {regs : Nat → Nat} {cOut : Nat} (hB : 0 < B) (hvr : ValidRegs B r regs)
    (hAt : NLBlockAt P off (nlIfEq a b bT bE)) (hExit : off + (nlIfEq a b bT bE).length < P.length)
    (hne : regs a ≠ regs b)
    (hBE : NLBlockSteps P r B x (off + 1 + bT.length + 1) (off + (nlIfEq a b bT bE).length) k
      (encodeCfg B r (off + 1 + bT.length + 1) regs) cOut) :
    ∃ k', NLBlockSteps P r B x off (off + (nlIfEq a b bT bE).length) k' (encodeCfg B r off regs) cOut := by
  have hp0 := nlIfEq_hdr_at hAt
  have hs0 : nlStep P r B x (encodeCfg B r off regs) (encodeCfg B r (off + 1 + bT.length + 1) regs) = true := by
    dsimp only [nlStep]
    rw [ite_eq_left_iff.mpr fun h => absurd ⟨encodeCfg_lt hB (by rw [nlIfEq_length] at hExit; omega) _,
      encodeCfg_lt hB (by rw [nlIfEq_length] at hExit; omega) _⟩ h,
      pcOf_encodeCfg hB, decodeRegs_encodeCfg hB r _ hvr, hp0]
    simp only [lsExecInstr, hne, show off + 1 + bT.length + 1 < P.length by rw [nlIfEq_length] at hExit; omega,
      ↓reduceIte, decide_eq_true_eq]
  exact ⟨k + 1, .step (by rw [pcOf_encodeCfg hB, nlIfEq_length]; omega) hs0
    (nlBlockSteps_mono_bounds (by omega) (Nat.le_refl _) hBE)⟩

/-- Soundness decomposition for `nlIfLt`. -/
theorem nlBlockSteps_ifLt_sound {P : List NLInstr} {r base B off a b k : Nat} (hB : 0 < B) (x : Word)
    {bT bE : List NLInstr} (hVT : NLBlockValid r base bT) (hVE : NLBlockValid r base bE)
    (hAt : NLBlockAt P off (nlIfLt a b bT bE)) {regs : Nat → Nat} (hvr : ValidRegs B r regs)
    {cOut : Nat} (hSteps : NLBlockSteps P r B x off (off + (nlIfLt a b bT bE).length) k (encodeCfg B r off regs) cOut)
    (hpcOut : pcOf B r cOut = off + (nlIfLt a b bT bE).length) :
    (regs a < regs b → ∃ k₁ cMid, NLBlockSteps P r B x (off + 1) (off + 1 + bT.length) k₁
      (encodeCfg B r (off + 1) regs) cMid ∧ pcOf B r cMid = off + 1 + bT.length ∧
      decodeRegs B r cOut = decodeRegs B r cMid) ∧
    (¬ regs a < regs b → ∃ k₂, NLBlockSteps P r B x (off + 1 + bT.length + 1) (off + (nlIfLt a b bT bE).length) k₂
      (encodeCfg B r (off + 1 + bT.length + 1) regs) cOut) := by
  have hExit : off + (nlIfLt a b bT bE).length < P.length := by
    have hlt := nlBlockSteps_dst_lt hSteps
    have hpcLt : pcOf B r cOut < P.length := by dsimp only [pcOf]; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    rwa [hpcOut] at hpcLt
  have hp0 := nlIfLt_hdr_at hAt
  have h := nlBlockSteps_branch2_det_sound hB x hVT hVE hAt hvr hSteps hpcOut (decide (regs a < regs b)) (fun c hc => by
    dsimp only [nlStep] at hc; split_ifs at hc with hlt
    rw [pcOf_encodeCfg hB, decodeRegs_encodeCfg hB r _ hvr, hp0] at hc
    rcases Decidable.em (regs a < regs b) with heq | hne
    · simp only [lsExecInstr, heq, ↓reduceIte,
        show off + 1 < P.length by rw [nlIfLt_length] at hExit; omega, decide_eq_true_eq] at hc
      simpa [heq] using hc
    · simp only [lsExecInstr, hne, ↓reduceIte,
        show off + 1 + bT.length + 1 < P.length by rw [nlIfLt_length] at hExit; omega, decide_eq_true_eq] at hc
      simpa [hne] using hc)
  exact ⟨fun heq => h.1 (decide_eq_true heq), fun hne => h.2 (decide_eq_false hne)⟩

/-- Positive-branch completeness for `nlIfLt`. -/
theorem nlBlockSteps_ifLt_complete_pos {P : List NLInstr} {r B off a b k : Nat} {x : Word}
    {bT bE : List NLInstr} {regs : Nat → Nat} {cOut : Nat} (hB : 0 < B) (hvr : ValidRegs B r regs)
    (hAt : NLBlockAt P off (nlIfLt a b bT bE)) (hExit : off + (nlIfLt a b bT bE).length < P.length)
    (hlt : regs a < regs b)
    (hBT : NLBlockSteps P r B x (off + 1) (off + 1 + bT.length) k (encodeCfg B r (off + 1) regs) cOut)
    (hpc : pcOf B r cOut = off + 1 + bT.length) :
    ∃ k', NLBlockSteps P r B x off (off + (nlIfLt a b bT bE).length) k' (encodeCfg B r off regs)
      (encodeCfg B r (off + (nlIfLt a b bT bE).length) (decodeRegs B r cOut)) := by
  have hp0 := nlIfLt_hdr_at hAt
  have hs0 : nlStep P r B x (encodeCfg B r off regs) (encodeCfg B r (off + 1) regs) = true := by
    dsimp only [nlStep]
    rw [ite_eq_left_iff.mpr fun h => absurd ⟨encodeCfg_lt hB (by rw [nlIfLt_length] at hExit; omega) _,
      encodeCfg_lt hB (by rw [nlIfLt_length] at hExit; omega) _⟩ h,
      pcOf_encodeCfg hB, decodeRegs_encodeCfg hB r _ hvr, hp0]
    simp only [lsExecInstr, hlt, show off + 1 < P.length by rw [nlIfLt_length] at hExit; omega, ↓reduceIte,
      decide_eq_true_eq]
  exact nlBlockSteps_branch2_left hB hAt hExit hs0 hBT hpc

/-- Negative-branch completeness for `nlIfLt`. -/
theorem nlBlockSteps_ifLt_complete_neg {P : List NLInstr} {r B off a b k : Nat} {x : Word}
    {bT bE : List NLInstr} {regs : Nat → Nat} {cOut : Nat} (hB : 0 < B) (hvr : ValidRegs B r regs)
    (hAt : NLBlockAt P off (nlIfLt a b bT bE)) (hExit : off + (nlIfLt a b bT bE).length < P.length)
    (hge : ¬ regs a < regs b)
    (hBE : NLBlockSteps P r B x (off + 1 + bT.length + 1) (off + (nlIfLt a b bT bE).length) k
      (encodeCfg B r (off + 1 + bT.length + 1) regs) cOut) :
    ∃ k', NLBlockSteps P r B x off (off + (nlIfLt a b bT bE).length) k' (encodeCfg B r off regs) cOut := by
  have hp0 := nlIfLt_hdr_at hAt
  have hs0 : nlStep P r B x (encodeCfg B r off regs) (encodeCfg B r (off + 1 + bT.length + 1) regs) = true := by
    dsimp only [nlStep]
    rw [ite_eq_left_iff.mpr fun h => absurd ⟨encodeCfg_lt hB (by rw [nlIfLt_length] at hExit; omega) _,
      encodeCfg_lt hB (by rw [nlIfLt_length] at hExit; omega) _⟩ h,
      pcOf_encodeCfg hB, decodeRegs_encodeCfg hB r _ hvr, hp0]
    simp only [lsExecInstr, hge, show off + 1 + bT.length + 1 < P.length by rw [nlIfLt_length] at hExit; omega,
      ↓reduceIte, decide_eq_true_eq]
  exact ⟨k + 1, .step (by rw [pcOf_encodeCfg hB, nlIfLt_length]; omega) hs0
    (nlBlockSteps_mono_bounds (by omega) (Nat.le_refl _) hBE)⟩

private theorem nlBitOracle_sound_cfg {ePred : Word → (Nat → Nat) → Nat → Bool}
    (O : NLBitOracle ePred) {base idxReg outReg r B : Nat} {x : Word} {P : List NLInstr}
    {off k : Nat} {regs : Nat → Nat} {cOut : Nat}
    (hi : idxReg < base) (ho : outReg < base) (hr : base + O.scratch ≤ r)
    (hB : lsRegBound O.minExp x.length ≤ B) (hvr : ValidRegs B r regs)
    (hAt : NLBlockAt P off (O.build base idxReg outReg))
    (hSteps : NLBlockSteps P r B x off (off + (O.build base idxReg outReg).length) k
      (encodeCfg B r off regs) cOut)
    (hpcOut : pcOf B r cOut = off + (O.build base idxReg outReg).length) :
    let rg' := decodeRegs B r cOut
    ValidRegs B r rg' ∧
    rg' outReg = (if ePred x regs (regs idxReg) then 1 else 0) ∧
    ∀ j < base, j ≠ outReg → rg' j = regs j := by
  have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
  obtain ⟨h1, h2⟩ := O.sound base idxReg outReg r B x P off k regs cOut hi ho hr hB hvr hAt hSteps hpcOut
  exact ⟨validRegs_decodeRegs hB0 r cOut, h1, h2⟩

private theorem nlBitOracle_complete_cfg {ePred : Word → (Nat → Nat) → Nat → Bool}
    (O : NLBitOracle ePred) {base idxReg outReg r B : Nat} {x : Word} {P : List NLInstr}
    {off : Nat} {regs : Nat → Nat}
    (hi : idxReg < base) (ho : outReg < base) (hr : base + O.scratch ≤ r)
    (hB : lsRegBound O.minExp x.length ≤ B) (hvr : ValidRegs B r regs)
    (hAt : NLBlockAt P off (O.build base idxReg outReg))
    (hEx : off + (O.build base idxReg outReg).length < P.length) :
    ∃ k rg',
      NLBlockSteps P r B x off (off + (O.build base idxReg outReg).length) k
        (encodeCfg B r off regs) (encodeCfg B r (off + (O.build base idxReg outReg).length) rg') ∧
      ValidRegs B r rg' ∧
      rg' outReg = (if ePred x regs (regs idxReg) then 1 else 0) ∧
      ∀ j < base, j ≠ outReg → rg' j = regs j := by
  have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
  obtain ⟨k, cOut, hSteps, hpcOut⟩ := O.complete base idxReg outReg r B x P off regs hi ho hr hB hvr hAt hEx
  obtain ⟨hvr', ho', hpres⟩ := nlBitOracle_sound_cfg O hi ho hr hB hvr hAt hSteps hpcOut
  have hcEq : cOut = encodeCfg B r (off + (O.build base idxReg outReg).length) (decodeRegs B r cOut) := by
    rw [← hpcOut]; exact (encodeCfg_decode hB0 r cOut).symm
  exact ⟨k, decodeRegs B r cOut, hcEq ▸ hSteps, hvr', ho', hpres⟩

/-- Loop body of `nlVerifyReachBlock`: nondeterministically either skips (`inc rStep`) or
guesses `rNext < rV`, checks `(rCur, rNext)` via `eOracle`, sets `rCur := rNext`, and steps. -/
private def nlVerifyBody {ePred : Word → (Nat → Nat) → Nat → Bool} (eOracle : NLBitOracle ePred)
    (base rV : Nat) : List NLInstr :=
  let rStep := base; let rCur := base + 1; let rNext := base + 2
  let rEdgeIdx := base + 3; let rBit := base + 4; let rOne := base + 5; let eBase := base + 6
  nlChoice [.det (.inc rStep 1)]
    (nlSeq (nlGuessLt rNext rV)
      (nlSeq [.det (.mul rEdgeIdx rCur rV 1)]
        (nlSeq [.det (.add rEdgeIdx rEdgeIdx rNext 1)]
          (nlSeq (eOracle.build eBase rEdgeIdx rBit)
            (nlIfEq rBit rOne
              (nlSeq [.det (.copy rCur rNext 1)] [.det (.inc rStep 1)]) nlAbort)))))

/-- Length of `nlVerifyBody`. -/
private theorem nlVerifyBody_length {ePred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) (base rV : Nat) :
    (nlVerifyBody eOracle base rV).length =
      15 + (eOracle.build (base + 6) (base + 3) (base + 4)).length := by
  dsimp only [nlVerifyBody]
  simp only [nlChoice_length, nlGuessLt_length, nlIfEq_length, nlSeq_length,
    nlAbort, List.length_singleton]
  omega

/-- Structural validity of `nlVerifyBody` over `base + 6 + eOracle.scratch` registers. -/
private theorem nlVerifyBody_valid {ePred : Word → (Nat → Nat) → Nat → Bool} (eOracle : NLBitOracle ePred)
    {base rV : Nat} (hv : rV < base) :
    NLBlockValid (base + 6 + eOracle.scratch) 0 (nlVerifyBody eOracle base rV) := by
  let R := base + 6 + eOracle.scratch; have hR1 : 1 ≤ R := by omega
  have h1 : ∀ ins : LSInstr, ins.valid R 2 = true → ins.isNonHalt = true →
      ins.preservesBelow 0 = true → NLBlockValid R 0 [.det ins] :=
    fun ins a b c => nlBlockValid_singleton_det a b c
  have hE := nlBlockValid_mono (Nat.le_refl R) (Nat.le_refl 0)
    (eOracle.valid (base + 6) (base + 3) (base + 4) (by omega) (by omega))
  refine nlBlockValid_choice hR1
    (h1 _ (by simp [LSInstr.valid, R]; omega) rfl (by simp [LSInstr.preservesBelow])) ?_
  refine nlBlockValid_seq (nlBlockValid_guessLt (by omega) (by omega) (by omega))
    (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid, R]; omega) rfl (by simp [LSInstr.preservesBelow]))
      (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid, R]; omega) rfl (by simp [LSInstr.preservesBelow]))
        (nlBlockValid_seq hE (nlBlockValid_ifEq hR1 (by omega) (by omega)
          (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid, R]; omega) rfl (by simp [LSInstr.preservesBelow]))
            (h1 _ (by simp [LSInstr.valid, R]; omega) rfl (by simp [LSInstr.preservesBelow])))
          (nlBlockValid_abort hR1)))))

/-- Soundness of one `nlVerifyBody` iteration. -/
private theorem nlVerifyBody_sound {ePred : Word → (Nat → Nat) → Nat → Bool} (eOracle : NLBitOracle ePred)
    {base rSrc rV r B : Nat} {x : Word} {edge : Nat → Nat → Bool}
    {P : List NLInstr} {off k : Nat} {regs rg : Nat → Nat} {cMid : Nat}
    (hs : rSrc < base) (hv : rV < base) (hr : base + 6 + eOracle.scratch ≤ r)
    (hB_orc : lsRegBound eOracle.minExp x.length ≤ B) (hB0 : 0 < B)
    (hVeq : rg rV = regs rV) (hVSq : regs rV * regs rV < B)
    (heAgree : ∀ (rg' : Nat → Nat) (idx : Nat),
      (∀ j < base, rg' j = regs j) → idx < regs rV * regs rV →
      ePred x rg' idx = edge (idx / regs rV) (idx % regs rV))
    (hBel : ∀ j < base, rg j = regs j) (hOne : rg (base + 5) = 1)
    (hCurLt : rg (base + 1) < regs rV) (hStepSuccB : rg base + 1 < B)
    (hReach : GraphReachIn edge (regs rV) (rg base) (regs rSrc) (rg (base + 1)))
    (hvrg : ValidRegs B r rg) (hAt : NLBlockAt P off (nlVerifyBody eOracle base rV))
    (hEx : off + (nlVerifyBody eOracle base rV).length < P.length)
    (hsB : NLBlockSteps P r B x off (off + (nlVerifyBody eOracle base rV).length) k (encodeCfg B r off rg) cMid)
    (hpcB : pcOf B r cMid = off + (nlVerifyBody eOracle base rV).length) :
    (∀ j < base, decodeRegs B r cMid j = regs j) ∧
    decodeRegs B r cMid (base + 5) = 1 ∧
    decodeRegs B r cMid base = rg base + 1 ∧
    decodeRegs B r cMid (base + 1) < regs rV ∧
    GraphReachIn edge (regs rV) (rg base + 1) (regs rSrc) (decodeRegs B r cMid (base + 1)) := by
  let rStep := base; let rCur := base + 1; let rNext := base + 2
  let rEdgeIdx := base + 3; let rBit := base + 4; let rOne := base + 5; let eBase := base + 6
  have h1 : ∀ ins : LSInstr, ins.valid r 2 = true → ins.isNonHalt = true →
      ins.preservesBelow 0 = true → NLBlockValid r 0 [.det ins] :=
    fun ins a b c => nlBlockValid_singleton_det a b c
  have hEbase : NLBlockValid r 0 (eOracle.build eBase rEdgeIdx rBit) :=
    nlBlockValid_mono hr (Nat.le_refl 0) (eOracle.valid eBase rEdgeIdx rBit (by omega) (by omega))
  let bR := nlSeq (nlGuessLt rNext rV)
    (nlSeq [.det (.mul rEdgeIdx rCur rV 1)]
      (nlSeq [.det (.add rEdgeIdx rEdgeIdx rNext 1)]
        (nlSeq (eOracle.build eBase rEdgeIdx rBit)
          (nlIfEq rBit rOne (nlSeq [.det (.copy rCur rNext 1)] [.det (.inc rStep 1)]) nlAbort))))
  have hVR : NLBlockValid r 0 bR :=
    nlBlockValid_seq (nlBlockValid_guessLt (by omega) (by omega) (by omega))
      (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
        (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
          (nlBlockValid_seq hEbase (nlBlockValid_ifEq (by omega) (by omega) (by omega)
            (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
              (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow])))
            (nlBlockValid_abort (by omega))))))
  rcases nlBlockSteps_choice_sound hB0 x
      (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
      hVR hAt hvrg hsB hpcB with ⟨_, cL, hsL, hpcL, hEqL⟩ | ⟨kR, hsR⟩
  · have hrgL := nlBlockSteps_inc_sound hB0 (by omega) hvrg (nlBlockAt_branch2_left hAt)
      (by rw [nlVerifyBody_length] at hEx; omega) hsL hpcL
    rw [hEqL, hrgL]
    refine ⟨fun j hj => by rw [updateReg_ne (by omega), hBel j hj],
      by rw [updateReg_ne (by omega), hOne],
      by rw [updateReg_same (by omega), Nat.mod_eq_of_lt hStepSuccB],
      by rw [updateReg_ne (by omega)]; exact hCurLt,
      by rw [updateReg_ne (by omega)]; exact graphReachIn_mono (Nat.le_succ _) hReach⟩
  · let offR := off + 3
    have hOffR : off + 1 + [NLInstr.det (LSInstr.inc rStep 1)].length + 1 = offR := by
      dsimp only [offR]; simp only [List.length_singleton]
    have hEndR : off + (nlVerifyBody eOracle base rV).length = offR + bR.length := by
      dsimp only [offR, nlVerifyBody, bR, rStep, rCur, rNext, rEdgeIdx, rBit, rOne, eBase]
      simp only [nlChoice_length, List.length_singleton]; omega
    have hExR : offR + bR.length < P.length := by rw [← hEndR]; exact hEx
    have hAR : NLBlockAt P offR bR := by
      have h := nlBlockAt_branch2_right hAt
      change NLBlockAt P (off + 1 + [NLInstr.det (LSInstr.inc rStep 1)].length + 1) bR at h
      rwa [hOffR] at h
    have hsR' : NLBlockSteps P r B x offR (offR + bR.length) kR (encodeCfg B r offR rg) cMid := by
      change NLBlockSteps P r B x (off + 1 + [NLInstr.det (LSInstr.inc rStep 1)].length + 1)
        (off + (nlVerifyBody eOracle base rV).length) kR
        (encodeCfg B r (off + 1 + [NLInstr.det (LSInstr.inc rStep 1)].length + 1) rg) cMid at hsR
      rwa [hOffR, hEndR] at hsR
    have hpcR' : pcOf B r cMid = offR + bR.length := by
      change pcOf B r cMid = off + (nlVerifyBody eOracle base rV).length at hpcB
      rwa [hEndR] at hpcB
    obtain ⟨_, _, cG, _, hsG, hpcG, hrestG⟩ := nlBlockSteps_seq_split hB0 x
      (nlBlockValid_guessLt (by omega) (by omega) (by omega))
      (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
        (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
          (nlBlockValid_seq hEbase (nlBlockValid_ifEq (by omega) (by omega) (by omega)
            (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
              (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow])))
            (nlBlockValid_abort (by omega))))))
      hAR hsR' (pcOf_encodeCfg hB0 r _ _) hpcR'
    obtain ⟨hNextLt, hGpres⟩ := nlBlockSteps_guessLt_sound hB0 x (by omega) (by omega) (by omega)
      (nlBlockAt_seq_left hAR) (by rw [nlSeq_length, nlGuessLt_length] at hExR; omega) hvrg hsG hpcG
    have hvrG := validRegs_decodeRegs hB0 r cG
    have hpcG' : pcOf B r cG = offR + 5 := by rwa [nlGuessLt_length] at hpcG
    have hcGEq : cG = encodeCfg B r (offR + 5) (decodeRegs B r cG) := by
      rw [← hpcG']; exact (encodeCfg_decode hB0 r cG).symm
    rw [hGpres rV (by omega), hVeq] at hNextLt
    have hCurG : decodeRegs B r cG rCur = rg rCur := hGpres rCur (by omega)
    have hVG : decodeRegs B r cG rV = regs rV := by rw [hGpres rV (by omega), hVeq]
    have hNextLtB : decodeRegs B r cG rNext < B := (hvrG rNext).1 (by omega)
    have hMulLt : rg rCur * regs rV < regs rV * regs rV := Nat.mul_lt_mul_of_pos_right hCurLt (by omega)
    have hAddLt : rg rCur * regs rV + decodeRegs B r cG rNext < regs rV * regs rV := by
      calc rg rCur * regs rV + decodeRegs B r cG rNext < rg rCur * regs rV + regs rV := Nat.add_lt_add_left hNextLt _
      _ = (rg rCur + 1) * regs rV := by rw [Nat.succ_mul]
      _ ≤ regs rV * regs rV := Nat.mul_le_mul_right _ hCurLt
    have hAG := nlBlockAt_seq_right hAR; rw [nlGuessLt_length] at hAG
    rw [hcGEq] at hrestG
    have hpcR5 : pcOf B r cMid = offR + 5 + (1 + (1 + ((eOracle.build eBase rEdgeIdx rBit).length +
        (nlIfEq rBit rOne (nlSeq [.det (.copy rCur rNext 1)] [.det (.inc rStep 1)]) nlAbort).length))) := by
      rw [hpcR']; dsimp only [bR]; simp only [nlSeq_length, nlGuessLt_length, List.length_singleton]; omega
    obtain ⟨_, _, cM, _, hsM, hpcM, hrestM⟩ := nlBlockSteps_seq_split hB0 x
      (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
      (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
        (nlBlockValid_seq hEbase (nlBlockValid_ifEq (by omega) (by omega) (by omega)
          (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
            (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow])))
          (nlBlockValid_abort (by omega)))))
      hAG (by rw [nlGuessLt_length] at hrestG; simpa only [Nat.add_assoc] using hrestG)
      (pcOf_encodeCfg hB0 r _ _) (by rw [hpcR5]; simp only [nlSeq_length, List.length_singleton])
    simp only [List.length_singleton] at hpcM
    have hEx5 : offR + 5 + (1 + (1 + ((eOracle.build eBase rEdgeIdx rBit).length +
        (nlIfEq rBit rOne (nlSeq [.det (.copy rCur rNext 1)] [.det (.inc rStep 1)]) nlAbort).length))) < P.length := by
      dsimp only [bR] at hExR; simp only [nlSeq_length, nlGuessLt_length, List.length_singleton] at hExR; omega
    have hrgM := nlBlockSteps_mul_sound hB0 (by omega) (by omega) (by omega) hvrG
      (nlBlockAt_seq_left hAG) (by omega) hsM hpcM
    let rgM := updateReg r B (decodeRegs B r cG) rEdgeIdx (decodeRegs B r cG rCur * decodeRegs B r cG rV)
    have hvrM := validRegs_updateReg hB0 hvrG rEdgeIdx (decodeRegs B r cG rCur * decodeRegs B r cG rV)
    have hcMEq : cM = encodeCfg B r (offR + 5 + 1) rgM := by
      dsimp only [rgM]; rw [← hpcM, ← hrgM]; exact (encodeCfg_decode hB0 r cM).symm
    have hAM := nlBlockAt_seq_right hAG; rw [List.length_singleton] at hAM
    rw [hcMEq] at hrestM
    obtain ⟨_, _, cA, _, hsA, hpcA, hrestA⟩ := nlBlockSteps_seq_split hB0 x
      (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
      (nlBlockValid_seq hEbase (nlBlockValid_ifEq (by omega) (by omega) (by omega)
        (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
          (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow])))
        (nlBlockValid_abort (by omega))))
      hAM (by rw [List.length_singleton] at hrestM; exact hrestM)
      (pcOf_encodeCfg hB0 r _ _) (by rw [hpcR5]; simp only [nlSeq_length, List.length_singleton]; omega)
    simp only [List.length_singleton] at hpcA
    have hrgA := nlBlockSteps_add_sound hB0 (by omega) (by omega) (by omega) hvrM
      (nlBlockAt_seq_left hAM) (by omega) hsA hpcA
    let rgA := updateReg r B rgM rEdgeIdx (rgM rEdgeIdx + rgM rNext)
    have hvrA := validRegs_updateReg hB0 hvrM rEdgeIdx (rgM rEdgeIdx + rgM rNext)
    have hcAEq : cA = encodeCfg B r (offR + 5 + 1 + 1) rgA := by
      dsimp only [rgA]; rw [← hpcA, ← hrgA]; exact (encodeCfg_decode hB0 r cA).symm
    have hIdxA : rgA rEdgeIdx = rg rCur * regs rV + decodeRegs B r cG rNext := by
      dsimp [rgA, rgM]; rw [updateReg_same (by omega), updateReg_same (by omega),
        updateReg_ne (by omega), hCurG, hVG, Nat.mod_eq_of_lt (Nat.lt_trans hMulLt hVSq),
        Nat.mod_eq_of_lt (Nat.lt_trans hAddLt hVSq)]
    have hBelA : ∀ j < base, rgA j = regs j := fun j hj => by
      dsimp [rgA, rgM]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hGpres j (by omega), hBel j hj]
    have hAA := nlBlockAt_seq_right hAM; rw [List.length_singleton] at hAA
    rw [hcAEq] at hrestA
    obtain ⟨_, _, cE, _, hsE, hpcE, hrestE⟩ := nlBlockSteps_seq_split hB0 x hEbase
      (nlBlockValid_ifEq (by omega) (by omega) (by omega)
        (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
          (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow])))
        (nlBlockValid_abort (by omega)))
      hAA (by rw [List.length_singleton] at hrestA; exact hrestA)
      (pcOf_encodeCfg hB0 r _ _) (by rw [hpcR5]; simp only [nlSeq_length]; omega)
    obtain ⟨hvrE, hBitE, hPresE⟩ := nlBitOracle_sound_cfg eOracle (base := eBase) (idxReg := rEdgeIdx)
      (outReg := rBit) (by omega) (by omega) (by omega) hB_orc hvrA (nlBlockAt_seq_left hAA) hsE hpcE
    have hcEEq : cE = encodeCfg B r (offR + 5 + 1 + 1 + (eOracle.build eBase rEdgeIdx rBit).length)
        (decodeRegs B r cE) := by
      rw [← hpcE]; exact (encodeCfg_decode hB0 r cE).symm
    have hAE := nlBlockAt_seq_right hAA
    rw [hcEEq] at hrestE
    have hIf := nlBlockSteps_ifEq_sound hB0 x
      (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
        (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow])))
      (nlBlockValid_abort (by omega)) hAE hvrE hrestE (by rw [hpcR5]; omega)
    have hOneE : decodeRegs B r cE rOne = 1 := by
      rw [hPresE rOne (by omega) (by omega)]; dsimp [rgA, rgM]
      rw [updateReg_ne (by omega), updateReg_ne (by omega), hGpres rOne (by omega), hOne]
    rcases Decidable.em (decodeRegs B r cE rBit = decodeRegs B r cE rOne) with heq | hne
    · obtain ⟨_, cT, hsT, hpcT, hEqT⟩ := hIf.1 heq
      have hEdgeTrue : edge (rg rCur) (decodeRegs B r cG rNext) = true := by
        rw [hOneE] at heq; rw [hBitE, heAgree rgA (rgA rEdgeIdx) hBelA (by rw [hIdxA]; exact hAddLt)] at heq
        rw [hIdxA, Nat.mul_comm (rg rCur) (regs rV), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hNextLt,
          Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hNextLt] at heq
        by_contra hno
        have hbf : edge (rg rCur) (decodeRegs B r cG rNext) = false := Bool.eq_false_iff.mpr hno
        simp [hbf] at heq
      obtain ⟨_, _, cC1, _, hsC1, hpcC1, hsC2⟩ := nlBlockSteps_seq_split hB0 x
        (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
        (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
        (nlBlockAt_branch2_left hAE) hsT (pcOf_encodeCfg hB0 r _ _) hpcT
      simp only [List.length_singleton] at hpcC1
      have hrgC1 := nlBlockSteps_copy_sound hB0 (by omega) (by omega) hvrE
        (nlBlockAt_seq_left (nlBlockAt_branch2_left hAE))
        (by rw [nlIfEq_length, nlSeq_length, List.length_singleton] at hEx5; omega) hsC1 hpcC1
      let rgC1 := updateReg r B (decodeRegs B r cE) rCur (decodeRegs B r cE rNext)
      have hvrC1 := validRegs_updateReg hB0 hvrE rCur (decodeRegs B r cE rNext)
      have hcC1Eq : cC1 = encodeCfg B r
          (offR + 5 + 1 + 1 + (eOracle.build eBase rEdgeIdx rBit).length + 1 + 1) rgC1 := by
        dsimp only [rgC1]; rw [← hpcC1, ← hrgC1]; exact (encodeCfg_decode hB0 r cC1).symm
      rw [hcC1Eq] at hsC2
      have hrgC2 := nlBlockSteps_inc_sound hB0 (by omega) hvrC1
        (nlBlockAt_seq_right (nlBlockAt_branch2_left hAE))
        (by rw [nlIfEq_length, nlSeq_length, List.length_singleton] at hEx5; simp only [List.length_singleton]; omega)
        (by simp only [List.length_singleton] at hsC2 ⊢; exact hsC2)
        (by simp only [nlSeq_length, List.length_singleton] at hpcT ⊢; exact hpcT)
      rw [hEqT, hrgC2]
      have hNextE : decodeRegs B r cE rNext = decodeRegs B r cG rNext := by
        rw [hPresE rNext (by omega) (by omega)]; dsimp [rgA, rgM]; rw [updateReg_ne (by omega), updateReg_ne (by omega)]
      have hStepE : decodeRegs B r cE rStep = rg rStep := by
        rw [hPresE rStep (by omega) (by omega)]; dsimp [rgA, rgM]
        rw [updateReg_ne (by omega), updateReg_ne (by omega), hGpres rStep (by omega)]
      have hCurUpd : updateReg r B rgC1 rStep (rgC1 rStep + 1) rCur = decodeRegs B r cG rNext := by
        rw [updateReg_ne (by omega)]; dsimp [rgC1]; rw [updateReg_same (by omega), hNextE, Nat.mod_eq_of_lt hNextLtB]
      have hStepUpd : updateReg r B rgC1 rStep (rgC1 rStep + 1) rStep = rg rStep + 1 := by
        rw [updateReg_same (by omega)]; dsimp [rgC1]; rw [updateReg_ne (by omega), hStepE, Nat.mod_eq_of_lt hStepSuccB]
      have hBelE : ∀ j < base, decodeRegs B r cE j = regs j := fun j hj =>
        (hPresE j (by omega) (by omega)).trans (hBelA j hj)
      refine ⟨fun j hj => by
          rw [updateReg_ne (by omega), updateReg_ne (by omega), hBelE j hj],
        by rw [updateReg_ne (by omega), updateReg_ne (by omega), hOneE],
        hStepUpd, by rw [hCurUpd]; exact hNextLt,
        by rw [hCurUpd]; exact Or.inr ⟨rg rCur, hCurLt, hReach, hEdgeTrue⟩⟩
    · obtain ⟨_, hsF⟩ := hIf.2 hne
      exact False.elim (nlBlockSteps_abort_false hB0 x (nlBlockAt_branch2_right hAE) hsF
        (pcOf_encodeCfg hB0 r _ _)
        (by rw [hpcR5, nlIfEq_length]; simp only [nlSeq_length, List.length_singleton, Nat.add_assoc]))

/-- Completeness of one `nlVerifyBody` iteration. -/
private theorem nlVerifyBody_complete {ePred : Word → (Nat → Nat) → Nat → Bool} (eOracle : NLBitOracle ePred)
    {base rV r B : Nat} {x : Word} {edge : Nat → Nat → Bool}
    {P : List NLInstr} {off tgt lenRem : Nat} {regs rg : Nat → Nat}
    (hv : rV < base) (hr : base + 6 + eOracle.scratch ≤ r)
    (hB_orc : lsRegBound eOracle.minExp x.length ≤ B) (hB0 : 0 < B)
    (hVeq : rg rV = regs rV) (hVSq : regs rV * regs rV < B)
    (heAgree : ∀ (rg' : Nat → Nat) (idx : Nat),
      (∀ j < base, rg' j = regs j) → idx < regs rV * regs rV →
      ePred x rg' idx = edge (idx / regs rV) (idx % regs rV))
    (hedge : ∀ u v, u < regs rV → edge u v = true → v < regs rV)
    (hBel : ∀ j < base, rg j = regs j) (hOne : rg (base + 5) = 1)
    (hCurLt : rg (base + 1) < regs rV) (hStepSuccB : rg base + 1 < B)
    (hRem : GraphReachIn edge (regs rV) (lenRem + 1) (rg (base + 1)) tgt)
    (hvrg : ValidRegs B r rg) (hAt : NLBlockAt P off (nlVerifyBody eOracle base rV))
    (hEx : off + (nlVerifyBody eOracle base rV).length < P.length) :
    ∃ k rg',
      NLBlockSteps P r B x off (off + (nlVerifyBody eOracle base rV).length) k
        (encodeCfg B r off rg) (encodeCfg B r (off + (nlVerifyBody eOracle base rV).length) rg') ∧
      ValidRegs B r rg' ∧ (∀ j < base, rg' j = regs j) ∧ rg' (base + 5) = 1 ∧
      rg' base = rg base + 1 ∧ rg' (base + 1) < regs rV ∧
      GraphReachIn edge (regs rV) lenRem (rg' (base + 1)) tgt := by
  let rStep := base; let rCur := base + 1; let rNext := base + 2
  let rEdgeIdx := base + 3; let rBit := base + 4; let rOne := base + 5; let eBase := base + 6
  rcases (graphReachIn_succ_left hedge).mp hRem with ⟨_, hEqTgt⟩ | ⟨w, hw, _, hedgeW, hwRem⟩
  · obtain ⟨kL, hsL⟩ := nlBlockSteps_inc_complete x hB0 (by omega) hvrg (nlBlockAt_branch2_left hAt)
      (by rw [nlVerifyBody_length] at hEx; omega)
    obtain ⟨kC, hsC⟩ := nlBlockSteps_choice_complete_left hB0 hvrg hAt hEx hsL (pcOf_encodeCfg hB0 r _ _)
    let rg' := updateReg r B rg rStep (rg rStep + 1)
    have hvr' := validRegs_updateReg hB0 hvrg rStep (rg rStep + 1)
    rw [decodeRegs_encodeCfg hB0 r _ hvr'] at hsC
    exact ⟨kC, rg', hsC, hvr',
      fun j hj => by dsimp [rg']; rw [updateReg_ne (by omega), hBel j hj],
      by dsimp [rg']; rw [updateReg_ne (by omega), hOne],
      by dsimp [rg']; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hStepSuccB],
      by dsimp [rg']; rw [updateReg_ne (by omega)]; exact hCurLt,
      by dsimp [rg']; rw [updateReg_ne (by omega)]; exact graphReachIn_mono (Nat.zero_le _) ⟨hCurLt, hEqTgt⟩⟩
  · let offR := off + 3
    let bR := nlSeq (nlGuessLt rNext rV)
      (nlSeq [.det (.mul rEdgeIdx rCur rV 1)]
        (nlSeq [.det (.add rEdgeIdx rEdgeIdx rNext 1)]
          (nlSeq (eOracle.build eBase rEdgeIdx rBit)
            (nlIfEq rBit rOne (nlSeq [.det (.copy rCur rNext 1)] [.det (.inc rStep 1)]) nlAbort))))
    have hOffR : off + 1 + [NLInstr.det (LSInstr.inc rStep 1)].length + 1 = offR := by
      dsimp only [offR]; simp only [List.length_singleton]
    have hEndR : off + (nlVerifyBody eOracle base rV).length = offR + bR.length := by
      dsimp only [offR, nlVerifyBody, bR, rStep, rCur, rNext, rEdgeIdx, rBit, rOne, eBase]
      simp only [nlChoice_length, List.length_singleton]; omega
    have hExR : offR + bR.length < P.length := by rw [← hEndR]; exact hEx
    have hAR : NLBlockAt P offR bR := by
      have h := nlBlockAt_branch2_right hAt
      change NLBlockAt P (off + 1 + [NLInstr.det (LSInstr.inc rStep 1)].length + 1) bR at h
      rwa [hOffR] at h
    obtain ⟨kG, hsG⟩ := nlBlockSteps_guessLt_complete hB0 x (by omega) (by omega) (by omega)
      (nlBlockAt_seq_left hAR) (by rw [nlSeq_length, nlGuessLt_length] at hExR; omega) hvrg (g := w) (by rwa [hVeq])
    let rgG := updateReg r B rg rNext w; have hvrG := validRegs_updateReg hB0 hvrg rNext w
    have hwB : w < B := Nat.lt_trans hw (by rw [← hVeq]; exact (hvrg rV).1 (by omega))
    have hNextG : rgG rNext = w := by dsimp [rgG]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hwB]
    have hCurG : rgG rCur = rg rCur := by dsimp [rgG]; rw [updateReg_ne (by omega)]
    have hVG : rgG rV = regs rV := by dsimp [rgG]; rw [updateReg_ne (by omega), hVeq]
    have hMulLt : rg rCur * regs rV < regs rV * regs rV := Nat.mul_lt_mul_of_pos_right hCurLt (by omega)
    have hAddLt : rg rCur * regs rV + w < regs rV * regs rV := by
      calc rg rCur * regs rV + w < rg rCur * regs rV + regs rV := Nat.add_lt_add_left hw _
      _ = (rg rCur + 1) * regs rV := by rw [Nat.succ_mul]
      _ ≤ regs rV * regs rV := Nat.mul_le_mul_right _ hCurLt
    have hEx5 : offR + 5 + (1 + (1 + ((eOracle.build eBase rEdgeIdx rBit).length +
        (nlIfEq rBit rOne (nlSeq [.det (.copy rCur rNext 1)] [.det (.inc rStep 1)]) nlAbort).length))) < P.length := by
      dsimp only [bR] at hExR; simp only [nlSeq_length, nlGuessLt_length, List.length_singleton] at hExR; omega
    have hAG := nlBlockAt_seq_right hAR; rw [nlGuessLt_length] at hAG
    obtain ⟨kM, hsM⟩ := nlBlockSteps_mul_complete x hB0 (by omega) (by omega) (by omega) hvrG
      (nlBlockAt_seq_left hAG) (by omega)
    let rgM := updateReg r B rgG rEdgeIdx (rgG rCur * rgG rV)
    have hvrM := validRegs_updateReg hB0 hvrG rEdgeIdx (rgG rCur * rgG rV)
    have hAM := nlBlockAt_seq_right hAG; rw [List.length_singleton] at hAM
    obtain ⟨kA, hsA⟩ := nlBlockSteps_add_complete x hB0 (by omega) (by omega) (by omega) hvrM
      (nlBlockAt_seq_left hAM) (by omega)
    let rgA := updateReg r B rgM rEdgeIdx (rgM rEdgeIdx + rgM rNext)
    have hvrA := validRegs_updateReg hB0 hvrM rEdgeIdx (rgM rEdgeIdx + rgM rNext)
    have hIdxA : rgA rEdgeIdx = rg rCur * regs rV + w := by
      dsimp [rgA, rgM]; rw [updateReg_same (by omega), updateReg_same (by omega),
        updateReg_ne (by omega), hCurG, hVG, hNextG, Nat.mod_eq_of_lt (Nat.lt_trans hMulLt hVSq),
        Nat.mod_eq_of_lt (Nat.lt_trans hAddLt hVSq)]
    have hBelA : ∀ j < base, rgA j = regs j := fun j hj => by
      dsimp [rgA, rgM, rgG]; rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega), hBel j hj]
    have hAA := nlBlockAt_seq_right hAM; rw [List.length_singleton] at hAA
    obtain ⟨kE, rgE, hsE, hvrE, hBitE, hPresE⟩ := nlBitOracle_complete_cfg eOracle (base := eBase)
      (idxReg := rEdgeIdx) (outReg := rBit) (by omega) (by omega) (by omega) hB_orc hvrA
      (nlBlockAt_seq_left hAA) (by omega)
    have hBit1 : rgE rBit = 1 := by
      rw [hBitE, heAgree rgA (rgA rEdgeIdx) hBelA (by rw [hIdxA]; exact hAddLt)]
      rw [hIdxA, Nat.mul_comm (rg rCur) (regs rV), Nat.mul_add_div (by omega), Nat.div_eq_of_lt hw, Nat.add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hw, hedgeW]; rfl
    have hOneE : rgE rOne = 1 := by
      rw [hPresE rOne (by omega) (by omega)]; dsimp [rgA, rgM, rgG]
      rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega), hOne]
    have hNextE : rgE rNext = w := by
      rw [hPresE rNext (by omega) (by omega)]; dsimp [rgA, rgM]
      rw [updateReg_ne (by omega), updateReg_ne (by omega)]; exact hNextG
    have hStepE : rgE rStep = rg rStep := by
      rw [hPresE rStep (by omega) (by omega)]; dsimp [rgA, rgM, rgG]
      rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega)]
    let offIf := offR + 5 + 1 + 1 + (eOracle.build eBase rEdgeIdx rBit).length
    have hAE : NLBlockAt P offIf
        (nlIfEq rBit rOne (nlSeq [.det (.copy rCur rNext 1)] [.det (.inc rStep 1)]) nlAbort) := by
      dsimp only [offIf]; exact nlBlockAt_seq_right hAA
    have hExIf : offIf +
        (nlIfEq rBit rOne (nlSeq [.det (.copy rCur rNext 1)] [.det (.inc rStep 1)]) nlAbort).length < P.length := by
      dsimp only [offIf]; omega
    have hAC1 := nlBlockAt_seq_left (nlBlockAt_branch2_left hAE)
    have hAC2 := nlBlockAt_seq_right (nlBlockAt_branch2_left hAE); rw [List.length_singleton] at hAC2
    obtain ⟨kC1, hsC1⟩ := nlBlockSteps_copy_complete x hB0 (by omega) (by omega) hvrE hAC1
      (by rw [nlIfEq_length, nlSeq_length, List.length_singleton] at hExIf; omega)
    let rgC1 := updateReg r B rgE rCur (rgE rNext); have hvrC1 := validRegs_updateReg hB0 hvrE rCur (rgE rNext)
    obtain ⟨kC2, hsC2⟩ := nlBlockSteps_inc_complete x hB0 (by omega) hvrC1 hAC2
      (by rw [nlIfEq_length, nlSeq_length, List.length_singleton] at hExIf; omega)
    let rgC2 := updateReg r B rgC1 rStep (rgC1 rStep + 1)
    have hvrC2 := validRegs_updateReg hB0 hvrC1 rStep (rgC1 rStep + 1)
    have hsThen := nlBlockSteps_seq (b₁ := [.det (.copy rCur rNext 1)]) (b₂ := [.det (.inc rStep 1)])
      hsC1 (by simpa only [List.length_singleton] using hsC2)
    obtain ⟨kIf, hsIf⟩ := nlBlockSteps_ifEq_complete_pos hB0 hvrE hAE hExIf
      (by rw [hBit1, hOneE]) (by simpa only [nlSeq_length] using hsThen)
      (by rw [pcOf_encodeCfg hB0, nlSeq_length]; simp only [List.length_singleton, Nat.add_assoc])
    rw [decodeRegs_encodeCfg hB0 r _ hvrC2] at hsIf
    have hsEIf := nlBlockSteps_seq (b₁ := eOracle.build eBase rEdgeIdx rBit)
      (b₂ := nlIfEq rBit rOne (nlSeq [.det (.copy rCur rNext 1)] [.det (.inc rStep 1)]) nlAbort)
      hsE (by dsimp only [offIf] at hsIf; exact hsIf)
    have hsAEIf := nlBlockSteps_seq (b₁ := [.det (.add rEdgeIdx rEdgeIdx rNext 1)])
      (b₂ := nlSeq (eOracle.build eBase rEdgeIdx rBit)
        (nlIfEq rBit rOne (nlSeq [.det (.copy rCur rNext 1)] [.det (.inc rStep 1)]) nlAbort))
      hsA hsEIf
    have hsMAEIf := nlBlockSteps_seq (b₁ := [.det (.mul rEdgeIdx rCur rV 1)])
      (b₂ := nlSeq [.det (.add rEdgeIdx rEdgeIdx rNext 1)]
        (nlSeq (eOracle.build eBase rEdgeIdx rBit)
          (nlIfEq rBit rOne (nlSeq [.det (.copy rCur rNext 1)] [.det (.inc rStep 1)]) nlAbort)))
      hsM hsAEIf
    have hsAllR := nlBlockSteps_seq (b₁ := nlGuessLt rNext rV)
      (b₂ := nlSeq [.det (.mul rEdgeIdx rCur rV 1)]
        (nlSeq [.det (.add rEdgeIdx rEdgeIdx rNext 1)]
          (nlSeq (eOracle.build eBase rEdgeIdx rBit)
            (nlIfEq rBit rOne (nlSeq [.det (.copy rCur rNext 1)] [.det (.inc rStep 1)]) nlAbort))))
      hsG (by dsimp only [nlGuessLt]; exact hsMAEIf)
    have hEndR5 : offR + 5 + 1 + 1 + (eOracle.build eBase rEdgeIdx rBit).length +
        (nlIfEq rBit rOne (nlSeq [.det (.copy rCur rNext 1)] [.det (.inc rStep 1)]) nlAbort).length =
        offR + bR.length := by
      dsimp only [bR]; simp only [nlSeq_length, nlGuessLt_length, List.length_singleton]; omega
    obtain ⟨kCh, hsCh⟩ := nlBlockSteps_choice_complete_right hB0 hvrg hAt hEx (by
      have h := hsAllR
      change NLBlockSteps P r B x offR (offR + bR.length) _ (encodeCfg B r offR rg)
        (encodeCfg B r (offR + 5 + 1 + 1 + (eOracle.build eBase rEdgeIdx rBit).length +
          (nlIfEq rBit rOne (nlSeq [.det (.copy rCur rNext 1)] [.det (.inc rStep 1)]) nlAbort).length) rgC2) at h
      rw [hEndR5, ← hEndR, ← hOffR] at h
      exact h)
    have hCurUpd : rgC2 rCur = w := by
      dsimp [rgC2, rgC1]; rw [updateReg_ne (by omega), updateReg_same (by omega), hNextE, Nat.mod_eq_of_lt hwB]
    have hStepUpd : rgC2 rStep = rg rStep + 1 := by
      dsimp [rgC2, rgC1]; rw [updateReg_same (by omega), updateReg_ne (by omega), hStepE, Nat.mod_eq_of_lt hStepSuccB]
    have hBelE : ∀ j < base, rgE j = regs j := fun j hj =>
      (hPresE j (by omega) (by omega)).trans (hBelA j hj)
    exact ⟨kCh, rgC2, hsCh, hvrC2,
      fun j hj => by dsimp [rgC2, rgC1]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hBelE j hj],
      by dsimp [rgC2, rgC1]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hOneE],
      hStepUpd, by rw [hCurUpd]; exact hw, by rw [hCurUpd]; exact hwRem⟩

/-- Nondeterministic `NLBlock` verifying reachability `GraphReachIn` of length `≤ regs[rLen]` from
`regs[rSrc]` to `regs[rTgt]` in a directed graph over `[0, regs[rV])` given by `eOracle`. -/
def nlVerifyReachBlock {ePred : Word → (Nat → Nat) → Nat → Bool} (eOracle : NLBitOracle ePred)
    (base rSrc rTgt rLen rV : Nat) : List NLInstr :=
  let rStep := base; let rCur := base + 1; let rOne := base + 5
  nlSeq [.det (.setConst rStep 0 1)]
    (nlSeq [.det (.copy rCur rSrc 1)]
      (nlSeq [.det (.setConst rOne 1 1)]
        (nlSeq (nlWhileLt rStep rLen (nlVerifyBody eOracle base rV))
          (nlIfEq rCur rTgt [] nlAbort))))

/-- Length of `nlVerifyReachBlock`. -/
theorem nlVerifyReachBlock_length {ePred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) (base rSrc rTgt rLen rV : Nat) :
    (nlVerifyReachBlock eOracle base rSrc rTgt rLen rV).length =
      23 + (eOracle.build (base + 6) (base + 3) (base + 4)).length := by
  simp only [nlVerifyReachBlock, nlSeq_length, nlWhileLt_length, nlIfEq_length,
    nlAbort, List.length_singleton, List.length_nil, nlVerifyBody_length]
  omega

/-- Structural validity of `nlVerifyReachBlock` over `base + 6 + eOracle.scratch` registers. -/
theorem nlVerifyReachBlock_valid {ePred : Word → (Nat → Nat) → Nat → Bool} (eOracle : NLBitOracle ePred)
    {base rSrc rTgt rLen rV : Nat} (hs : rSrc < base) (ht : rTgt < base)
    (hl : rLen < base) (hv : rV < base) :
    NLBlockValid (base + 6 + eOracle.scratch) 0 (nlVerifyReachBlock eOracle base rSrc rTgt rLen rV) := by
  let R := base + 6 + eOracle.scratch; have hR1 : 1 ≤ R := by omega
  have h1 : ∀ ins : LSInstr, ins.valid R 2 = true → ins.isNonHalt = true →
      ins.preservesBelow 0 = true → NLBlockValid R 0 [.det ins] :=
    fun ins a b c => nlBlockValid_singleton_det a b c
  refine nlBlockValid_seq (h1 _ (by simp [LSInstr.valid, R]; omega) rfl (by simp [LSInstr.preservesBelow]))
    (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid, R]; omega) rfl (by simp [LSInstr.preservesBelow]))
      (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid, R]; omega) rfl (by simp [LSInstr.preservesBelow]))
        (nlBlockValid_seq (nlBlockValid_whileLt hR1 (by omega) (by omega) (nlVerifyBody_valid eOracle hv))
          (nlBlockValid_ifEq hR1 (by omega) (by omega) (fun _ h => by cases h) (nlBlockValid_abort hR1)))))

/-- Soundness of `nlVerifyReachBlock`: any exiting trace witnesses `GraphReachIn` and preserves
all registers `< base`. -/
theorem nlVerifyReachBlock_sound {ePred : Word → (Nat → Nat) → Nat → Bool} (eOracle : NLBitOracle ePred)
    {base rSrc rTgt rLen rV r B : Nat} {x : Word} {edge : Nat → Nat → Bool}
    {P : List NLInstr} {off k : Nat} {regs : Nat → Nat} {cOut : Nat}
    (hs : rSrc < base) (ht : rTgt < base) (hl : rLen < base) (hv : rV < base)
    (hr : base + 6 + eOracle.scratch ≤ r) (hB_orc : lsRegBound eOracle.minExp x.length ≤ B) (hB2 : 2 ≤ B)
    (hvr : ValidRegs B r regs) (hSrcLt : regs rSrc < regs rV) (hVSq : regs rV * regs rV < B)
    (heAgree : ∀ (rg : Nat → Nat) (idx : Nat),
      (∀ j < base, rg j = regs j) → idx < regs rV * regs rV →
      ePred x rg idx = edge (idx / regs rV) (idx % regs rV))
    (hAt : NLBlockAt P off (nlVerifyReachBlock eOracle base rSrc rTgt rLen rV))
    (hSteps : NLBlockSteps P r B x off (off + (nlVerifyReachBlock eOracle base rSrc rTgt rLen rV).length) k
      (encodeCfg B r off regs) cOut)
    (hpcOut : pcOf B r cOut = off + (nlVerifyReachBlock eOracle base rSrc rTgt rLen rV).length) :
    GraphReachIn edge (regs rV) (regs rLen) (regs rSrc) (regs rTgt) ∧
    ∀ j < base, decodeRegs B r cOut j = regs j := by
  have hB0 : 0 < B := by omega
  have hExit : off + (nlVerifyReachBlock eOracle base rSrc rTgt rLen rV).length < P.length := by
    have hlt := nlBlockSteps_dst_lt hSteps
    have hpcLt : pcOf B r cOut < P.length := by dsimp only [pcOf]; exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    rwa [hpcOut] at hpcLt
  let rStep := base; let rCur := base + 1; let rOne := base + 5
  let bBody := nlVerifyBody eOracle base rV
  have h1 : ∀ ins : LSInstr, ins.valid r 2 = true → ins.isNonHalt = true →
      ins.preservesBelow 0 = true → NLBlockValid r 0 [.det ins] :=
    fun ins a b c => nlBlockValid_singleton_det a b c
  have hVBody : NLBlockValid r 0 bBody := nlBlockValid_mono hr (Nat.le_refl 0) (nlVerifyBody_valid eOracle hv)
  have hVWhile : NLBlockValid r 0 (nlWhileLt rStep rLen bBody) :=
    nlBlockValid_whileLt (by omega) (by omega) (by omega) hVBody
  have hVEnd : NLBlockValid r 0 (nlIfEq rCur rTgt [] nlAbort) :=
    nlBlockValid_ifEq (by omega) (by omega) (by omega) (fun _ h => by cases h) (nlBlockValid_abort (by omega))
  have hpcOut' : pcOf B r cOut =
      off + (1 + (1 + (1 + ((nlWhileLt rStep rLen bBody).length + (nlIfEq rCur rTgt [] nlAbort).length)))) := by
    rw [hpcOut, nlVerifyReachBlock_length]; dsimp only [bBody]
    simp only [nlWhileLt_length, nlIfEq_length, nlVerifyBody_length, nlAbort, List.length_singleton, List.length_nil]
    omega
  obtain ⟨_, _, c1, _, hs1, hpc1, hrest1⟩ := nlBlockSteps_seq_split hB0 x
    (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
    (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
      (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
        (nlBlockValid_seq hVWhile hVEnd)))
    hAt hSteps (pcOf_encodeCfg hB0 r _ _) (by rw [hpcOut']; simp only [nlSeq_length, List.length_singleton])
  have hrg1 := nlBlockSteps_setConst_sound hB0 (by omega) hvr (nlBlockAt_seq_left hAt)
    (by rw [nlVerifyReachBlock_length] at hExit; omega) hs1 hpc1
  let rg1 := updateReg r B regs rStep 0; have hvr1 := validRegs_updateReg hB0 hvr rStep 0
  have hc1Eq : c1 = encodeCfg B r (off + 1) rg1 := by
    dsimp only [rg1]; rw [← hrg1]; simp only [List.length_singleton] at hpc1; rw [← hpc1]
    exact (encodeCfg_decode hB0 r c1).symm
  have hA1 := nlBlockAt_seq_right hAt; rw [List.length_singleton] at hA1
  rw [hc1Eq] at hrest1
  obtain ⟨_, _, c2, _, hs2, hpc2, hrest2⟩ := nlBlockSteps_seq_split hB0 x
    (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
    (nlBlockValid_seq (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
      (nlBlockValid_seq hVWhile hVEnd))
    hA1 hrest1 (pcOf_encodeCfg hB0 r _ _)
    (by rw [hpcOut']; simp only [nlSeq_length, List.length_singleton, Nat.add_assoc])
  have hrg2 := nlBlockSteps_copy_sound hB0 (by omega) (by omega) hvr1 (nlBlockAt_seq_left hA1)
    (by rw [nlVerifyReachBlock_length] at hExit; omega) hs2 hpc2
  let rg2 := updateReg r B rg1 rCur (rg1 rSrc); have hvr2 := validRegs_updateReg hB0 hvr1 rCur (rg1 rSrc)
  have hc2Eq : c2 = encodeCfg B r (off + 1 + 1) rg2 := by
    dsimp only [rg2]; rw [← hrg2]; simp only [List.length_singleton] at hpc2; rw [← hpc2]
    exact (encodeCfg_decode hB0 r c2).symm
  have hA2 := nlBlockAt_seq_right hA1; rw [List.length_singleton] at hA2
  rw [hc2Eq] at hrest2
  obtain ⟨_, _, c3, _, hs3, hpc3, hrest3⟩ := nlBlockSteps_seq_split hB0 x
    (h1 _ (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
    (nlBlockValid_seq hVWhile hVEnd)
    hA2 (by rw [List.length_singleton] at hrest2; exact hrest2)
    (pcOf_encodeCfg hB0 r _ _) (by rw [hpcOut']; simp only [nlSeq_length, List.length_singleton]; omega)
  simp only [List.length_singleton] at hpc3
  have hrg3 := nlBlockSteps_setConst_sound hB0 (by omega) hvr2 (nlBlockAt_seq_left hA2)
    (by rw [nlVerifyReachBlock_length] at hExit; omega) hs3 hpc3
  let rg3 := updateReg r B rg2 rOne 1; have hvr3 := validRegs_updateReg hB0 hvr2 rOne 1
  have hc3Eq : c3 = encodeCfg B r (off + 1 + 1 + 1) rg3 := by
    dsimp only [rg3]; rw [← hrg3]; rw [← hpc3]; exact (encodeCfg_decode hB0 r c3).symm
  have hA3 := nlBlockAt_seq_right hA2; rw [List.length_singleton] at hA3
  rw [hc3Eq] at hrest3
  obtain ⟨k4, _, c4, _, hs4, hpc4, hrest4⟩ := nlBlockSteps_seq_split hB0 x hVWhile hVEnd
    hA3 (by rw [List.length_singleton] at hrest3; exact hrest3)
    (pcOf_encodeCfg hB0 r _ _) (by rw [hpcOut']; simp only [nlSeq_length]; omega)
  let offW := off + 1 + 1 + 1
  have hA3' : NLBlockAt P offW (nlWhileLt rStep rLen bBody) := nlBlockAt_seq_left hA3
  have hs4' : NLBlockSteps P r B x offW (offW + (nlWhileLt rStep rLen bBody).length) k4
      (encodeCfg B r offW rg3) c4 := hs4
  have hpc4' : pcOf B r c4 = offW + (nlWhileLt rStep rLen bBody).length := hpc4
  let Inv (rg : Nat → Nat) : Prop :=
    (∀ j < base, rg j = regs j) ∧ rg rOne = 1 ∧ rg rStep ≤ regs rLen ∧
    rg rCur < regs rV ∧ GraphReachIn edge (regs rV) (rg rStep) (regs rSrc) (rg rCur)
  have hInv3 : Inv rg3 := by
    have hSltB : regs rSrc < B := (hvr rSrc).1 (by omega)
    have hStep3 : rg3 rStep = 0 := by
      dsimp [rg3, rg2, rg1]
      rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_same (by omega), Nat.zero_mod]
    have hCur3 : rg3 rCur = regs rSrc := by
      dsimp [rg3, rg2, rg1]
      rw [updateReg_ne (by omega), updateReg_same (by omega), updateReg_ne (by omega), Nat.mod_eq_of_lt hSltB]
    exact ⟨fun j hj => by
        dsimp [rg3, rg2, rg1]; rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega)],
      by dsimp [rg3]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hB2],
      by rw [hStep3]; exact Nat.zero_le _, by rw [hCur3]; exact hSrcLt, by rw [hStep3, hCur3]; exact ⟨hSrcLt, rfl⟩⟩
  have hExW : offW + (nlWhileLt rStep rLen bBody).length < P.length := by
    rw [nlVerifyReachBlock_length] at hExit
    dsimp only [offW, bBody]; simp only [nlWhileLt_length, nlVerifyBody_length] at hExit ⊢; omega
  obtain ⟨hInv4, hge4⟩ := nlBlockSteps_whileLt_sound hB0 x hVBody hA3' hExW Inv
    (fun rg _ cMid hvrg hI hlt hsB hpcB => by
    obtain ⟨hBel, hOne, hStLe, hCurLt, hReach⟩ := hI
    have hStepLt : rg rStep < regs rLen := by rwa [← hBel rLen hl]
    have hStepSuccB : rg rStep + 1 < B := Nat.lt_of_le_of_lt hStepLt ((hvr rLen).1 (by omega))
    obtain ⟨hBel', hOne', hStep', hCur', hReach'⟩ := nlVerifyBody_sound eOracle hs hv hr hB_orc hB0
      (hBel rV hv) hVSq heAgree hBel hOne hCurLt hStepSuccB hReach hvrg (nlBlockAt_whileLt_body hA3')
      (by dsimp only [bBody] at hExW ⊢; rw [nlWhileLt_length] at hExW; omega) hsB hpcB
    exact ⟨hBel', hOne', by dsimp only [rStep] at hStepLt ⊢; rw [hStep']; omega, hCur', by rw [hStep']; exact hReach'⟩)
    _ rg3 c4 hvr3 hInv3 hs4' hpc4'
  obtain ⟨hBel4, _, _, _, hReach4⟩ := hInv4
  have hStep4 : decodeRegs B r c4 rStep = regs rLen := by have := hBel4 rLen hl; rw [this] at hge4; omega
  rw [hStep4] at hReach4
  have hc4Eq : c4 = encodeCfg B r (offW + (nlWhileLt rStep rLen bBody).length) (decodeRegs B r c4) := by
    rw [← hpc4']; exact (encodeCfg_decode hB0 r c4).symm
  have hAEnd : NLBlockAt P (offW + (nlWhileLt rStep rLen bBody).length) (nlIfEq rCur rTgt [] nlAbort) :=
    nlBlockAt_seq_right hA3
  have hpcEnd' : pcOf B r cOut = offW + (nlWhileLt rStep rLen bBody).length + (nlIfEq rCur rTgt [] nlAbort).length := by
    rw [hpcOut']; dsimp only [offW]; omega
  rw [hc4Eq] at hrest4
  have hIfEnd := nlBlockSteps_ifEq_sound (base := 0) hB0 x (fun _ h => by cases h) (nlBlockValid_abort (by omega))
    hAEnd (validRegs_decodeRegs hB0 r c4) hrest4 hpcEnd'
  rcases Decidable.em (decodeRegs B r c4 rCur = decodeRegs B r c4 rTgt) with heq | hne
  · obtain ⟨_, cEnd, hsEnd, _, hEqEnd⟩ := hIfEnd.1 heq
    cases hsEnd with
    | refl =>
        rw [hEqEnd, decodeRegs_encodeCfg hB0 r _ (validRegs_decodeRegs hB0 r c4)]
        rw [hBel4 rTgt ht] at heq; refine ⟨by rwa [heq] at hReach4, hBel4⟩
    | step hIn _ _ =>
        rw [pcOf_encodeCfg hB0] at hIn
        simp only [List.length_nil, Nat.add_zero] at hIn
        omega
  · obtain ⟨_, hsAb⟩ := hIfEnd.2 hne
    exact False.elim (nlBlockSteps_abort_false hB0 x (nlBlockAt_branch2_right hAEnd) hsAb
      (pcOf_encodeCfg hB0 r _ _) (by rw [hpcEnd', nlIfEq_length]; omega))

/-- Completeness of `nlVerifyReachBlock`: whenever `GraphReachIn` holds, there exists an exiting
trace preserving all registers `< base`. -/
theorem nlVerifyReachBlock_complete {ePred : Word → (Nat → Nat) → Nat → Bool} (eOracle : NLBitOracle ePred)
    {base rSrc rTgt rLen rV r B : Nat} {x : Word} {edge : Nat → Nat → Bool}
    {P : List NLInstr} {off : Nat} {regs : Nat → Nat}
    (hs : rSrc < base) (ht : rTgt < base) (hl : rLen < base) (hv : rV < base)
    (hr : base + 6 + eOracle.scratch ≤ r) (hB_orc : lsRegBound eOracle.minExp x.length ≤ B) (hB2 : 2 ≤ B)
    (hvr : ValidRegs B r regs) (hVSq : regs rV * regs rV < B)
    (heAgree : ∀ (rg : Nat → Nat) (idx : Nat),
      (∀ j < base, rg j = regs j) → idx < regs rV * regs rV →
      ePred x rg idx = edge (idx / regs rV) (idx % regs rV))
    (hedge : ∀ u v, u < regs rV → edge u v = true → v < regs rV)
    (hAt : NLBlockAt P off (nlVerifyReachBlock eOracle base rSrc rTgt rLen rV))
    (hEx : off + (nlVerifyReachBlock eOracle base rSrc rTgt rLen rV).length < P.length)
    (hReach : GraphReachIn edge (regs rV) (regs rLen) (regs rSrc) (regs rTgt)) :
    ∃ k rg',
      NLBlockSteps P r B x off (off + (nlVerifyReachBlock eOracle base rSrc rTgt rLen rV).length) k
        (encodeCfg B r off regs)
        (encodeCfg B r (off + (nlVerifyReachBlock eOracle base rSrc rTgt rLen rV).length) rg') ∧
      ValidRegs B r rg' ∧ ∀ j < base, rg' j = regs j := by
  have hB0 : 0 < B := by omega
  have hSrcTgtLt := graphReachIn_lt hedge hReach
  let rStep := base; let rCur := base + 1; let rNext := base + 2
  let rEdgeIdx := base + 3; let rBit := base + 4; let rOne := base + 5; let eBase := base + 6
  let bBody := nlVerifyBody eOracle base rV
  obtain ⟨k1, hs1⟩ := nlBlockSteps_setConst_complete x hB0 (by omega) hvr (nlBlockAt_seq_left hAt)
    (by rw [nlVerifyReachBlock_length] at hEx; omega)
  let rg1 := updateReg r B regs rStep 0; have hvr1 := validRegs_updateReg hB0 hvr rStep 0
  have hA1 := nlBlockAt_seq_right hAt; rw [List.length_singleton] at hA1
  obtain ⟨k2, hs2⟩ := nlBlockSteps_copy_complete x hB0 (by omega) (by omega) hvr1 (nlBlockAt_seq_left hA1)
    (by rw [nlVerifyReachBlock_length] at hEx; omega)
  let rg2 := updateReg r B rg1 rCur (rg1 rSrc); have hvr2 := validRegs_updateReg hB0 hvr1 rCur (rg1 rSrc)
  have hA2 := nlBlockAt_seq_right hA1; rw [List.length_singleton] at hA2
  obtain ⟨k3, hs3⟩ := nlBlockSteps_setConst_complete x hB0 (by omega) hvr2 (nlBlockAt_seq_left hA2)
    (by rw [nlVerifyReachBlock_length] at hEx; omega)
  let rg3 := updateReg r B rg2 rOne 1; have hvr3 := validRegs_updateReg hB0 hvr2 rOne 1
  have hA3 := nlBlockAt_seq_right hA2; rw [List.length_singleton] at hA3
  let offW := off + 1 + 1 + 1
  have hA3' : NLBlockAt P offW (nlWhileLt rStep rLen bBody) := nlBlockAt_seq_left hA3
  have hExW : offW + (nlWhileLt rStep rLen bBody).length < P.length := by
    rw [nlVerifyReachBlock_length] at hEx
    dsimp only [offW, bBody]; simp only [nlWhileLt_length, nlVerifyBody_length] at hEx ⊢; omega
  let Inv (rg : Nat → Nat) : Prop :=
    ValidRegs B r rg ∧ (∀ j < base, rg j = regs j) ∧ rg rOne = 1 ∧ rg rStep ≤ regs rLen ∧
    rg rCur < regs rV ∧ GraphReachIn edge (regs rV) (regs rLen - rg rStep) (rg rCur) (regs rTgt)
  have hInv3 : Inv rg3 := by
    have hSltB : regs rSrc < B := (hvr rSrc).1 (by omega)
    have hStep3 : rg3 rStep = 0 := by
      dsimp [rg3, rg2, rg1]
      rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_same (by omega), Nat.zero_mod]
    have hCur3 : rg3 rCur = regs rSrc := by
      dsimp [rg3, rg2, rg1]
      rw [updateReg_ne (by omega), updateReg_same (by omega), updateReg_ne (by omega), Nat.mod_eq_of_lt hSltB]
    exact ⟨hvr3,
      fun j hj => by
        dsimp [rg3, rg2, rg1]; rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega)],
      by dsimp [rg3]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hB2],
      by rw [hStep3]; exact Nat.zero_le _, by rw [hCur3]; exact hSrcTgtLt.1,
      by rw [hStep3, hCur3, Nat.sub_zero]; exact hReach⟩
  obtain ⟨kW, rg4, hsW, hInv4, hge4⟩ := nlBlockSteps_whileLt_complete hB0 x hA3' hExW Inv (fun rg hvrg hI hlt => by
    obtain ⟨_, hBel, hOne, hStLe, hCurLt, hRem⟩ := hI
    have hStepLt : rg rStep < regs rLen := by rwa [← hBel rLen hl]
    have hStepSuccB : rg rStep + 1 < B := Nat.lt_of_le_of_lt hStepLt ((hvr rLen).1 (by omega))
    have hDiff : regs rLen - rg rStep = (regs rLen - (rg rStep + 1)) + 1 := by omega
    rw [hDiff] at hRem
    obtain ⟨kB, rg', hsB, hvr', hBel', hOne', hStep', hCur', hRem'⟩ := nlVerifyBody_complete eOracle hv hr hB_orc hB0
      (hBel rV hv) hVSq heAgree hedge hBel hOne hCurLt hStepSuccB hRem hvrg (nlBlockAt_whileLt_body hA3')
      (by dsimp only [bBody] at hExW ⊢; rw [nlWhileLt_length] at hExW; omega)
    exact ⟨kB, rg', hsB, hvr',
      ⟨hvr', hBel', hOne', by dsimp only [rStep] at hStepLt ⊢; rw [hStep']; omega, hCur', by rw [hStep']; exact hRem'⟩,
      by dsimp only [rStep] at hStepLt ⊢; rw [hBel' rLen hl, hStep', hBel rLen hl]; omega⟩) rg3 hvr3 hInv3
  obtain ⟨hvr4, hBel4, _, hStLe4, _, hRem4⟩ := hInv4
  have hStep4 : rg4 rStep = regs rLen := by rw [hBel4 rLen hl] at hge4; omega
  rw [hStep4, Nat.sub_self] at hRem4
  rcases hRem4 with ⟨_, hCurTgt⟩
  have hAEnd : NLBlockAt P (offW + (nlWhileLt rStep rLen bBody).length) (nlIfEq rCur rTgt [] nlAbort) :=
    nlBlockAt_seq_right hA3
  have hExEnd : (offW + (nlWhileLt rStep rLen bBody).length) + (nlIfEq rCur rTgt [] nlAbort).length < P.length := by
    dsimp only [offW, bBody]; rw [nlVerifyReachBlock_length] at hEx
    simp only [nlWhileLt_length, nlIfEq_length, nlVerifyBody_length, nlAbort, List.length_singleton,
      List.length_nil] at hEx ⊢
    omega
  obtain ⟨kEnd, hsEnd⟩ := nlBlockSteps_ifEq_complete_pos hB0 hvr4 hAEnd hExEnd
    (by rw [hCurTgt, hBel4 rTgt ht]) (.refl (encodeCfg_lt hB0 (by rw [nlIfEq_length] at hExEnd; omega) rg4))
    (pcOf_encodeCfg hB0 r _ _)
  rw [decodeRegs_encodeCfg hB0 r _ hvr4] at hsEnd
  have hsWEnd := nlBlockSteps_seq hsW hsEnd
  have hs3W := nlBlockSteps_seq (b₁ := [.det (.setConst rOne 1 1)])
    (b₂ := nlSeq (nlWhileLt rStep rLen bBody) (nlIfEq rCur rTgt [] nlAbort)) hs3 hsWEnd
  have hs23W := nlBlockSteps_seq (b₁ := [.det (.copy rCur rSrc 1)])
    (b₂ := nlSeq [.det (.setConst rOne 1 1)] (nlSeq (nlWhileLt rStep rLen bBody) (nlIfEq rCur rTgt [] nlAbort)))
    hs2 hs3W
  have hsAll := nlBlockSteps_seq (b₁ := [.det (.setConst rStep 0 1)])
    (b₂ := nlSeq [.det (.copy rCur rSrc 1)] (nlSeq [.det (.setConst rOne 1 1)]
      (nlSeq (nlWhileLt rStep rLen bBody) (nlIfEq rCur rTgt [] nlAbort))))
    hs1 hs23W
  have hEndEq : offW + (nlWhileLt rStep rLen bBody).length + (nlIfEq rCur rTgt [] nlAbort).length =
      off + (nlVerifyReachBlock eOracle base rSrc rTgt rLen rV).length := by
    dsimp only [offW, bBody]; rw [nlVerifyReachBlock_length]
    simp only [nlWhileLt_length, nlIfEq_length, nlVerifyBody_length, nlAbort, List.length_singleton, List.length_nil]
    omega
  rw [hEndEq] at hsAll
  change NLBlockSteps P r B x off (off + (nlVerifyReachBlock eOracle base rSrc rTgt rLen rV).length) _
    (encodeCfg B r off regs)
    (encodeCfg B r (off + (nlVerifyReachBlock eOracle base rSrc rTgt rLen rV).length) rg4) at hsAll
  exact ⟨_, rg4, hsAll, hvr4, hBel4⟩

/-! ### 2.3: Sequential `NLBlock` Helpers & Bounded Vertex Oracles (`NLVertexOracle`) -/

/-- Splits an `NLBlockSteps` trace over a deterministic `.det`-lifted prefix block `blk` followed
by `b₂`. -/
theorem nlBlockSteps_det1_seq_split {P : List NLInstr} {r B off k cOut : Nat} {x : Word}
    {blk : List LSInstr} {b₂ : List NLInstr} {regs regs' : Nat → Nat}
    (hB : 0 < B) (hvr : ValidRegs B r regs) (hVal1 : LSBlockValid r 0 blk) (hV2 : NLBlockValid r 0 b₂)
    (hAt : NLBlockAt P off (nlSeq (blk.map NLInstr.det) b₂)) (hEx1 : off + blk.length < P.length)
    (hSteps : NLBlockSteps P r B x off (off + (nlSeq (blk.map NLInstr.det) b₂).length) k (encodeCfg B r off regs) cOut)
    (hpcOut : pcOf B r cOut = off + (nlSeq (blk.map NLInstr.det) b₂).length)
    (hReach : LSReaches (blk ++ [.halt false]) r B x 0 regs blk.length regs') :
    ∃ k₂, NLBlockSteps P r B x (off + blk.length) (off + blk.length + b₂.length) k₂
      (encodeCfg B r (off + blk.length) regs') cOut := by
  have hV1 : NLBlockValid r 0 (blk.map NLInstr.det) := nlBlockValid_of_ls hVal1
  obtain ⟨_, k₂, cMid, _, hs1, hpc1, hrest⟩ :=
    nlBlockSteps_seq_split hB x hV1 hV2 hAt hSteps (pcOf_encodeCfg hB r _ _) hpcOut
  have hrg := nlBlockSteps_det_block_sound hB hvr hVal1 (nlBlockAt_seq_left hAt)
    (by simpa only [List.length_map] using hEx1) hs1 hpc1 hReach
  rw [List.length_map] at hpc1 hrest
  have hcEq : cMid = encodeCfg B r (off + blk.length) regs' := by
    rw [← hrg, ← hpc1]; exact (encodeCfg_decode hB r cMid).symm
  rw [hcEq] at hrest
  exact ⟨k₂, hrest⟩

/-- Splits an `NLBlockSteps` trace over `[.det (.setConst dst val 1)]` followed by `b₂`. -/
theorem nlBlockSteps_setConst_seq_split {P : List NLInstr} {r B off dst val k cOut : Nat} {x : Word}
    {b₂ : List NLInstr} {regs : Nat → Nat} (hB : 0 < B) (hdst : dst < r) (hvr : ValidRegs B r regs)
    (hV2 : NLBlockValid r 0 b₂) (hAt : NLBlockAt P off (nlSeq [.det (.setConst dst val 1)] b₂))
    (hEx1 : off + 1 < P.length)
    (hSteps :
      NLBlockSteps P r B x off (off + (nlSeq [.det (.setConst dst val 1)] b₂).length) k (encodeCfg B r off regs) cOut)
    (hpcOut : pcOf B r cOut = off + (nlSeq [.det (.setConst dst val 1)] b₂).length) :
    ∃ k₂, NLBlockSteps P r B x (off + 1) (off + 1 + b₂.length) k₂
      (encodeCfg B r (off + 1) (updateReg r B regs dst val)) cOut :=
  nlBlockSteps_det1_seq_split (blk := [.setConst dst val 1]) hB hvr
    (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact ⟨by simp [LSInstr.valid, hdst], rfl, rfl⟩)
    hV2 hAt hEx1 hSteps hpcOut (lsReaches_setConst (lsBlockAt_haltTail [.setConst dst val 1]) (by simp))

/-- Splits an `NLBlockSteps` trace over `[.det (.copy dst src 1)]` followed by `b₂`. -/
theorem nlBlockSteps_copy_seq_split {P : List NLInstr} {r B off dst src k cOut : Nat} {x : Word}
    {b₂ : List NLInstr} {regs : Nat → Nat} (hB : 0 < B) (hdst : dst < r) (hsrc : src < r)
    (hvr : ValidRegs B r regs) (hV2 : NLBlockValid r 0 b₂) (hAt : NLBlockAt P off (nlSeq [.det (.copy dst src 1)] b₂))
    (hEx1 : off + 1 < P.length)
    (hSteps : NLBlockSteps P r B x off (off + (nlSeq [.det (.copy dst src 1)] b₂).length) k
      (encodeCfg B r off regs) cOut)
    (hpcOut : pcOf B r cOut = off + (nlSeq [.det (.copy dst src 1)] b₂).length) :
    ∃ k₂, NLBlockSteps P r B x (off + 1) (off + 1 + b₂.length) k₂
      (encodeCfg B r (off + 1) (updateReg r B regs dst (regs src))) cOut :=
  nlBlockSteps_det1_seq_split (blk := [.copy dst src 1]) hB hvr
    (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact ⟨by simp [LSInstr.valid, hdst, hsrc], rfl, rfl⟩)
    hV2 hAt hEx1 hSteps hpcOut (lsReaches_copy (lsBlockAt_haltTail [.copy dst src 1]) (by simp))

/-- Splits an `NLBlockSteps` trace over `[.det (.inc dst 1)]` followed by `b₂`. -/
theorem nlBlockSteps_inc_seq_split {P : List NLInstr} {r B off dst k cOut : Nat} {x : Word}
    {b₂ : List NLInstr} {regs : Nat → Nat} (hB : 0 < B) (hdst : dst < r) (hvr : ValidRegs B r regs)
    (hV2 : NLBlockValid r 0 b₂) (hAt : NLBlockAt P off (nlSeq [.det (.inc dst 1)] b₂)) (hEx1 : off + 1 < P.length)
    (hSteps : NLBlockSteps P r B x off (off + (nlSeq [.det (.inc dst 1)] b₂).length) k (encodeCfg B r off regs) cOut)
    (hpcOut : pcOf B r cOut = off + (nlSeq [.det (.inc dst 1)] b₂).length) :
    ∃ k₂, NLBlockSteps P r B x (off + 1) (off + 1 + b₂.length) k₂
      (encodeCfg B r (off + 1) (updateReg r B regs dst (regs dst + 1))) cOut :=
  nlBlockSteps_det1_seq_split (blk := [.inc dst 1]) hB hvr
    (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact ⟨by simp [LSInstr.valid, hdst], rfl, rfl⟩)
    hV2 hAt hEx1 hSteps hpcOut (lsReaches_inc (lsBlockAt_haltTail [.inc dst 1]) (by simp))

/-- Prepends a `.setConst` step onto a continuation `NLBlockSteps` trace. -/
theorem nlBlockSteps_setConst_seq {P : List NLInstr} {r B off dst val k₂ : Nat} {x : Word}
    {b₂ : List NLInstr} {regs : Nat → Nat} {cOut : Nat} (hB : 0 < B) (hdst : dst < r) (hvr : ValidRegs B r regs)
    (hAt : NLBlockAt P off (nlSeq [.det (.setConst dst val 1)] b₂)) (hEx1 : off + 1 < P.length)
    (hRest : NLBlockSteps P r B x (off + 1) (off + 1 + b₂.length) k₂
      (encodeCfg B r (off + 1) (updateReg r B regs dst val)) cOut) :
    ∃ k, NLBlockSteps P r B x off (off + (nlSeq [.det (.setConst dst val 1)] b₂).length) k
      (encodeCfg B r off regs) cOut := by
  obtain ⟨k1, hs1⟩ := nlBlockSteps_setConst_complete x hB hdst hvr (nlBlockAt_seq_left hAt) hEx1
  exact ⟨k1 + k₂, nlBlockSteps_seq hs1 (by rw [List.length_singleton]; exact hRest)⟩

/-- Prepends a `.copy` step onto a continuation `NLBlockSteps` trace. -/
theorem nlBlockSteps_copy_seq {P : List NLInstr} {r B off dst src k₂ : Nat} {x : Word}
    {b₂ : List NLInstr} {regs : Nat → Nat} {cOut : Nat} (hB : 0 < B) (hdst : dst < r) (hsrc : src < r)
    (hvr : ValidRegs B r regs) (hAt : NLBlockAt P off (nlSeq [.det (.copy dst src 1)] b₂)) (hEx1 : off + 1 < P.length)
    (hRest : NLBlockSteps P r B x (off + 1) (off + 1 + b₂.length) k₂
      (encodeCfg B r (off + 1) (updateReg r B regs dst (regs src))) cOut) :
    ∃ k, NLBlockSteps P r B x off (off + (nlSeq [.det (.copy dst src 1)] b₂).length) k
      (encodeCfg B r off regs) cOut := by
  obtain ⟨k1, hs1⟩ := nlBlockSteps_copy_complete x hB hdst hsrc hvr (nlBlockAt_seq_left hAt) hEx1
  exact ⟨k1 + k₂, nlBlockSteps_seq hs1 (by rw [List.length_singleton]; exact hRest)⟩

/-- Prepends an `.inc` step onto a continuation `NLBlockSteps` trace. -/
theorem nlBlockSteps_inc_seq {P : List NLInstr} {r B off dst k₂ : Nat} {x : Word}
    {b₂ : List NLInstr} {regs : Nat → Nat} {cOut : Nat} (hB : 0 < B) (hdst : dst < r)
    (hvr : ValidRegs B r regs) (hAt : NLBlockAt P off (nlSeq [.det (.inc dst 1)] b₂)) (hEx1 : off + 1 < P.length)
    (hRest : NLBlockSteps P r B x (off + 1) (off + 1 + b₂.length) k₂
      (encodeCfg B r (off + 1) (updateReg r B regs dst (regs dst + 1))) cOut) :
    ∃ k, NLBlockSteps P r B x off (off + (nlSeq [.det (.inc dst 1)] b₂).length) k
      (encodeCfg B r off regs) cOut := by
  obtain ⟨k1, hs1⟩ := nlBlockSteps_inc_complete x hB hdst hvr (nlBlockAt_seq_left hAt) hEx1
  exact ⟨k1 + k₂, nlBlockSteps_seq hs1 (by rw [List.length_singleton]; exact hRest)⟩

/-- Helper `NLBlock` computing edge predicate `eOracle` at `(regs[rU] * regs[rV] + regs[rW])`
into `outReg` using index register `idxReg = base`. -/
private def nlEdgeQueryBlock {ePred : Word → (Nat → Nat) → Nat → Bool} (eOracle : NLBitOracle ePred)
    (base rU rV rW outReg : Nat) : List NLInstr :=
  nlSeq [.det (.mul base rU rV 1)] (nlSeq [.det (.add base base rW 1)] (eOracle.build (base + 1) base outReg))

private theorem nlEdgeQueryBlock_length {ePred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) (base rU rV rW outReg : Nat) :
    (nlEdgeQueryBlock eOracle base rU rV rW outReg).length =
      2 + (eOracle.build (base + 1) base outReg).length := by
  simp only [nlEdgeQueryBlock, nlSeq_length, List.length_singleton]; omega

private theorem nlEdgeQueryBlock_valid {ePred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) {R base rU rV rW outReg : Nat}
    (hU : rU < R) (hV : rV < R) (hW : rW < R) (ho : outReg < base + 1) (hr : base + 1 + eOracle.scratch ≤ R) :
    NLBlockValid R 0 (nlEdgeQueryBlock eOracle base rU rV rW outReg) :=
  nlBlockValid_seq
    (nlBlockValid_singleton_det (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
    (nlBlockValid_seq
      (nlBlockValid_singleton_det (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
      (nlBlockValid_mono hr (Nat.le_refl 0) (eOracle.valid (base + 1) base outReg (by omega) ho)))

private theorem nlEdgeQueryBlock_sound {ePred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) {r base rU rV rW outReg B off k cOut : Nat} {x : Word}
    {P : List NLInstr} {regs : Nat → Nat}
    (hU : rU < base) (hV : rV < base) (hW : rW < base) (ho : outReg < base)
    (hr : base + 1 + eOracle.scratch ≤ r) (hB : lsRegBound eOracle.minExp x.length ≤ B) (hB0 : 0 < B)
    (hvr : ValidRegs B r regs) (hULt : regs rU < regs rV) (hWLt : regs rW < regs rV) (hVSq : regs rV * regs rV < B)
    (hAt : NLBlockAt P off (nlEdgeQueryBlock eOracle base rU rV rW outReg))
    (hEx : off + (nlEdgeQueryBlock eOracle base rU rV rW outReg).length < P.length)
    (hSteps : NLBlockSteps P r B x off (off + (nlEdgeQueryBlock eOracle base rU rV rW outReg).length) k
      (encodeCfg B r off regs) cOut)
    (hpcOut : pcOf B r cOut = off + (nlEdgeQueryBlock eOracle base rU rV rW outReg).length) :
    let rgA := updateReg r B regs base (regs rU * regs rV + regs rW)
    ValidRegs B r (decodeRegs B r cOut) ∧
    (∀ j < base, rgA j = regs j) ∧
    decodeRegs B r cOut outReg = (if ePred x rgA (regs rU * regs rV + regs rW) then 1 else 0) ∧
    ∀ j < base, j ≠ outReg → decodeRegs B r cOut j = regs j := by
  have hEbase := nlBlockValid_mono hr (Nat.le_refl 0) (eOracle.valid (base + 1) base outReg (by omega) (by omega))
  have hEx' : off + (2 + (eOracle.build (base + 1) base outReg).length) < P.length := by
    rwa [nlEdgeQueryBlock_length] at hEx
  obtain ⟨_, hs1⟩ := nlBlockSteps_det1_seq_split (blk := [.mul base rU rV 1]) hB0 hvr
    (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact ⟨by simp [LSInstr.valid]; omega, rfl, rfl⟩)
    (nlBlockValid_seq
      (nlBlockValid_singleton_det (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow])) hEbase)
    hAt (by simp only [List.length_singleton]; omega) hSteps hpcOut
    (lsReaches_mul (lsBlockAt_haltTail [.mul base rU rV 1]) (by simp))
  let rgM := updateReg r B regs base (regs rU * regs rV)
  have hvrM := validRegs_updateReg hB0 hvr base (regs rU * regs rV)
  have hAA := nlBlockAt_seq_right hAt; rw [List.length_singleton] at hAA
  obtain ⟨_, hs2⟩ := nlBlockSteps_det1_seq_split (blk := [.add base base rW 1]) hB0 hvrM
    (fun _ h => by rcases List.mem_singleton.mp h with rfl; exact ⟨by simp [LSInstr.valid]; omega, rfl, rfl⟩)
    hEbase hAA (by simp only [List.length_singleton]; omega)
    (by exact hs1)
    (by rw [hpcOut, nlEdgeQueryBlock_length]; simp only [nlSeq_length, List.length_map, List.length_singleton]; omega)
    (lsReaches_add (lsBlockAt_haltTail [.add base base rW 1]) (by simp))
  have hvrA' := validRegs_updateReg hB0 hvrM base (rgM base + rgM rW)
  have hMulLt : regs rU * regs rV < regs rV * regs rV := Nat.mul_lt_mul_of_pos_right hULt (by omega)
  have hAddLt : regs rU * regs rV + regs rW < regs rV * regs rV := by
    calc regs rU * regs rV + regs rW < regs rU * regs rV + regs rV := Nat.add_lt_add_left hWLt _
    _ = (regs rU + 1) * regs rV := by rw [Nat.succ_mul]
    _ ≤ regs rV * regs rV := Nat.mul_le_mul_right _ hULt
  let rgA := updateReg r B regs base (regs rU * regs rV + regs rW)
  have hrgA_eq : updateReg r B rgM base (rgM base + rgM rW) = rgA := by
    funext j; dsimp [rgA, rgM]
    rcases Decidable.em (j = base) with rfl | hne
    · rw [updateReg_same (by omega), updateReg_same (by omega), updateReg_same (by omega),
        updateReg_ne (by omega), Nat.mod_eq_of_lt (Nat.lt_trans hMulLt hVSq)]
    · rw [updateReg_ne hne, updateReg_ne hne, updateReg_ne hne]
  rw [hrgA_eq] at hvrA' hs2
  have hAE := nlBlockAt_seq_right hAA; rw [List.length_singleton] at hAE
  obtain ⟨hvrE, hBitE, hPresE⟩ := nlBitOracle_sound_cfg eOracle (base := base + 1) (idxReg := base) (outReg := outReg)
    (by omega) (by omega) hr hB hvrA' hAE
    (by simpa only [List.length_singleton, nlSeq_length, Nat.add_assoc] using hs2)
    (by rw [hpcOut, nlEdgeQueryBlock_length]; omega)
  have hIdxA : rgA base = regs rU * regs rV + regs rW := by
    dsimp [rgA]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt (Nat.lt_trans hAddLt hVSq)]
  have hEqA : ∀ j < base, rgA j = regs j := fun j hj => by dsimp [rgA]; rw [updateReg_ne (by omega)]
  refine ⟨hvrE, hEqA, ?_, fun j hj hne => by rw [hPresE j (by omega) hne, hEqA j hj]⟩
  rw [hBitE, hIdxA]

private theorem nlEdgeQueryBlock_complete {ePred : Word → (Nat → Nat) → Nat → Bool}
    (eOracle : NLBitOracle ePred) {r base rU rV rW outReg B off : Nat} {x : Word}
    {P : List NLInstr} {regs : Nat → Nat}
    (hU : rU < base) (hV : rV < base) (hW : rW < base) (ho : outReg < base)
    (hr : base + 1 + eOracle.scratch ≤ r) (hB : lsRegBound eOracle.minExp x.length ≤ B) (hB0 : 0 < B)
    (hvr : ValidRegs B r regs) (hULt : regs rU < regs rV) (hWLt : regs rW < regs rV) (hVSq : regs rV * regs rV < B)
    (hAt : NLBlockAt P off (nlEdgeQueryBlock eOracle base rU rV rW outReg))
    (hEx : off + (nlEdgeQueryBlock eOracle base rU rV rW outReg).length < P.length) :
    let rgA := updateReg r B regs base (regs rU * regs rV + regs rW)
    ∃ k rg',
      NLBlockSteps P r B x off (off + (nlEdgeQueryBlock eOracle base rU rV rW outReg).length) k
        (encodeCfg B r off regs)
        (encodeCfg B r (off + (nlEdgeQueryBlock eOracle base rU rV rW outReg).length) rg') ∧
      ValidRegs B r rg' ∧ (∀ j < base, rgA j = regs j) ∧
      rg' outReg = (if ePred x rgA (regs rU * regs rV + regs rW) then 1 else 0) ∧
      ∀ j < base, j ≠ outReg → rg' j = regs j := by
  obtain ⟨_, hsM⟩ := nlBlockSteps_mul_complete x hB0 (by omega) (by omega) (by omega) hvr
    (nlBlockAt_seq_left hAt) (by rw [nlEdgeQueryBlock_length] at hEx; omega)
  let rgM := updateReg r B regs base (regs rU * regs rV)
  have hvrM := validRegs_updateReg hB0 hvr base (regs rU * regs rV)
  have hAA := nlBlockAt_seq_right hAt; rw [List.length_singleton] at hAA
  obtain ⟨_, hsA⟩ := nlBlockSteps_add_complete x hB0 (by omega) (by omega) (by omega) hvrM
    (nlBlockAt_seq_left hAA) (by rw [nlEdgeQueryBlock_length] at hEx; omega)
  have hvrA' := validRegs_updateReg hB0 hvrM base (rgM base + rgM rW)
  have hMulLt : regs rU * regs rV < regs rV * regs rV := Nat.mul_lt_mul_of_pos_right hULt (by omega)
  have hAddLt : regs rU * regs rV + regs rW < regs rV * regs rV := by
    calc regs rU * regs rV + regs rW < regs rU * regs rV + regs rV := Nat.add_lt_add_left hWLt _
    _ = (regs rU + 1) * regs rV := by rw [Nat.succ_mul]
    _ ≤ regs rV * regs rV := Nat.mul_le_mul_right _ hULt
  let rgA := updateReg r B regs base (regs rU * regs rV + regs rW)
  have hrgA_eq : updateReg r B rgM base (rgM base + rgM rW) = rgA := by
    funext j; dsimp [rgA, rgM]
    rcases Decidable.em (j = base) with rfl | hne
    · rw [updateReg_same (by omega), updateReg_same (by omega), updateReg_same (by omega),
        updateReg_ne (by omega), Nat.mod_eq_of_lt (Nat.lt_trans hMulLt hVSq)]
    · rw [updateReg_ne hne, updateReg_ne hne, updateReg_ne hne]
  rw [hrgA_eq] at hvrA' hsA
  have hAE := nlBlockAt_seq_right hAA; rw [List.length_singleton] at hAE
  obtain ⟨_, rgE, hsE, hvrE, hBitE, hPresE⟩ := nlBitOracle_complete_cfg eOracle (base := base + 1)
    (idxReg := base) (outReg := outReg) (by omega) (by omega) hr hB hvrA' hAE
    (by rw [nlEdgeQueryBlock_length] at hEx; omega)
  have hsAE := nlBlockSteps_seq (b₁ := [.det (.add base base rW 1)])
    (b₂ := eOracle.build (base + 1) base outReg) hsA (by rw [List.length_singleton]; exact hsE)
  rw [nlSeq_length] at hsAE
  have hsAll := nlBlockSteps_seq (b₁ := [.det (.mul base rU rV 1)])
    (b₂ := nlSeq [.det (.add base base rW 1)] (eOracle.build (base + 1) base outReg))
    hsM (by rw [List.length_singleton, nlSeq_length]; exact hsAE)
  have hEnd : off + 1 + 1 + (eOracle.build (base + 1) base outReg).length =
      off + (nlEdgeQueryBlock eOracle base rU rV rW outReg).length := by
    rw [nlEdgeQueryBlock_length]; omega
  rw [hEnd] at hsAll
  change NLBlockSteps P r B x off (off + (nlEdgeQueryBlock eOracle base rU rV rW outReg).length) _
    (encodeCfg B r off regs) (encodeCfg B r (off + (nlEdgeQueryBlock eOracle base rU rV rW outReg).length) rgE) at hsAll
  have hIdxA : rgA base = regs rU * regs rV + regs rW := by
    dsimp [rgA]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt (Nat.lt_trans hAddLt hVSq)]
  have hEqA : ∀ j < base, rgA j = regs j := fun j hj => by dsimp [rgA]; rw [updateReg_ne (by omega)]
  refine ⟨_, rgE, hsAll, hvrE, hEqA, ?_, fun j hj hne => by rw [hPresE j (by omega) hne, hEqA j hj]⟩
  rw [hBitE, hIdxA]

/-- Bounded-domain nondeterministic vertex bit query oracle on vertices `< regs[rV]`
when `regs[rV]^2 < B`. -/
structure NLVertexOracle (minBase rV : Nat) (qPred : Word → (Nat → Nat) → Nat → Bool) where
  -- Number of scratch registers required above `baseReg`.
  scratch : Nat
  -- Minimum space exponent `k` ensuring `B ≥ (n + 2)^k`.
  minExp : Nat
  -- Builds the single-exit `NLBlock` for `(baseReg, idxReg, outReg)`.
  build : (baseReg idxReg outReg : Nat) → List NLInstr
  -- Structural validity of the built block.
  valid : ∀ (baseReg idxReg outReg : Nat), minBase ≤ baseReg → idxReg < baseReg → outReg < baseReg →
    NLBlockValid (baseReg + scratch) 0 (build baseReg idxReg outReg)
  -- Soundness on exit.
  sound : ∀ (baseReg idxReg outReg r B : Nat) (x : Word) (P : List NLInstr) (off k : Nat)
    (regs : Nat → Nat) (cOut : Nat),
    minBase ≤ baseReg → idxReg < baseReg → outReg < baseReg → baseReg + scratch ≤ r →
    lsRegBound minExp x.length ≤ B → ValidRegs B r regs →
    regs idxReg < regs rV → regs rV * regs rV < B →
    NLBlockAt P off (build baseReg idxReg outReg) →
    NLBlockSteps P r B x off (off + (build baseReg idxReg outReg).length) k
      (encodeCfg B r off regs) cOut →
    pcOf B r cOut = off + (build baseReg idxReg outReg).length →
    let rg' := decodeRegs B r cOut
    (∃ rgQ, (∀ j < baseReg, rgQ j = regs j) ∧
      rg' outReg = (if qPred x rgQ (regs idxReg) then 1 else 0)) ∧
    ∀ j < baseReg, j ≠ outReg → rg' j = regs j
  -- Completeness.
  complete : ∀ (baseReg idxReg outReg r B : Nat) (x : Word) (P : List NLInstr) (off : Nat)
    (regs : Nat → Nat),
    minBase ≤ baseReg → idxReg < baseReg → outReg < baseReg → baseReg + scratch ≤ r →
    lsRegBound minExp x.length ≤ B → ValidRegs B r regs →
    regs idxReg < regs rV → regs rV * regs rV < B →
    NLBlockAt P off (build baseReg idxReg outReg) →
    off + (build baseReg idxReg outReg).length < P.length →
    ∃ k rg',
      NLBlockSteps P r B x off (off + (build baseReg idxReg outReg).length) k
        (encodeCfg B r off regs)
        (encodeCfg B r (off + (build baseReg idxReg outReg).length) rg') ∧
      ValidRegs B r rg' ∧
      (∃ rgQ, (∀ j < baseReg, rgQ j = regs j) ∧
        rg' outReg = (if qPred x rgQ (regs idxReg) then 1 else 0)) ∧
      ∀ j < baseReg, j ≠ outReg → rg' j = regs j

/-- Lifts any general `NLBitOracle qPred` into an `NLVertexOracle minBase rV qPred`. -/
def nlVertexOracle_of_nl {minBase rV : Nat} {qPred : Word → (Nat → Nat) → Nat → Bool}
    (O : NLBitOracle qPred) : NLVertexOracle minBase rV qPred where
  scratch := O.scratch; minExp := O.minExp; build := O.build
  valid := fun b i o _ hi ho => O.valid b i o hi ho
  sound := fun b i o r B x P off k regs cOut _ hi ho hr hB hvr _ _ hAt hSteps hpc => by
    obtain ⟨ho', hpres⟩ := O.sound b i o r B x P off k regs cOut hi ho hr hB hvr hAt hSteps hpc
    exact ⟨⟨regs, fun _ _ => rfl, ho'⟩, hpres⟩
  complete := fun b i o r B x P off regs _ hi ho hr hB hvr _ _ hAt hEx => by
    obtain ⟨k, rg', hs, hvr', ho', hpres⟩ := nlBitOracle_complete_cfg O hi ho hr hB hvr hAt hEx
    exact ⟨k, rg', hs, hvr', ⟨regs, fun _ _ => rfl, ho'⟩, hpres⟩

/-- Register-equality vertex oracle `decide (regs[idx] = regs[rTgt])`. -/
def nlEqRegOracle (rV rTgt : Nat) :
    NLVertexOracle (max rV rTgt + 1) rV (fun _ rg idx => decide (idx = rg rTgt)) where
  scratch := 0; minExp := 1
  build := fun _ idxReg outReg => nlIfEq idxReg rTgt [.det (.setConst outReg 1 1)] [.det (.setConst outReg 0 1)]
  valid := fun b i o hm hi ho => nlBlockValid_ifEq (by omega) hi (by omega)
    (nlBlockValid_singleton_det (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
    (nlBlockValid_singleton_det (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
  sound := fun b i o r B x P off k regs cOut hm hi ho hr hB hvr _ _ hAt hSteps hpc => by
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hB2 : 2 ≤ B := Nat.le_trans (by omega) (Nat.le_trans (lsRegBound_ge_add_two (Nat.le_refl 1) x.length) hB)
    have hEx : off + (nlIfEq i rTgt [.det (.setConst o 1 1)] [.det (.setConst o 0 1)]).length < P.length := by
      have hpcLt : pcOf B r cOut < P.length := by
        dsimp only [pcOf]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact nlBlockSteps_dst_lt hSteps)
      rwa [hpc] at hpcLt
    have hIf := nlBlockSteps_ifEq_sound (base := 0) hB0 x
      (nlBlockValid_singleton_det (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
      (nlBlockValid_singleton_det (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
      hAt hvr hSteps hpc
    rcases Decidable.em (regs i = regs rTgt) with heq | hne
    · obtain ⟨_, cM, hsM, hpcM, hEqM⟩ := hIf.1 heq
      have hrg := nlBlockSteps_setConst_sound hB0 (by omega) hvr (nlBlockAt_branch2_left hAt)
        (by rw [nlIfEq_length, List.length_singleton] at hEx; omega)
        hsM (by simpa only [List.length_singleton] using hpcM)
      rw [hEqM, hrg]
      exact ⟨⟨regs, fun _ _ => rfl, by rw [updateReg_same (by omega), Nat.mod_eq_of_lt hB2, decide_eq_true heq]; rfl⟩,
        fun j _ hj => updateReg_ne hj regs⟩
    · obtain ⟨_, hsE⟩ := hIf.2 hne
      have hrg := nlBlockSteps_setConst_sound hB0 (by omega) hvr (nlBlockAt_branch2_right hAt)
        (by rw [nlIfEq_length, List.length_singleton] at hEx; simp only [List.length_singleton]; omega)
        (by simpa only [nlIfEq_length, List.length_singleton, Nat.add_assoc] using hsE)
        (by rw [hpc, nlIfEq_length]; simp only [List.length_singleton])
      rw [hrg]
      exact ⟨⟨regs, fun _ _ => rfl, by rw [updateReg_same (by omega), Nat.zero_mod, decide_eq_false hne]; rfl⟩,
        fun j _ hj => updateReg_ne hj regs⟩
  complete := fun b i o r B x P off regs hm hi ho hr hB hvr _ _ hAt hEx => by
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hB2 : 2 ≤ B := Nat.le_trans (by omega) (Nat.le_trans (lsRegBound_ge_add_two (Nat.le_refl 1) x.length) hB)
    rcases Decidable.em (regs i = regs rTgt) with heq | hne
    · obtain ⟨kT, hsT⟩ := nlBlockSteps_setConst_complete x hB0 (by omega) hvr (nlBlockAt_branch2_left hAt)
        (by rw [nlIfEq_length, List.length_singleton] at hEx; omega)
      let rg' := updateReg r B regs o 1; have hvr' := validRegs_updateReg hB0 hvr o 1
      obtain ⟨kIf, hsIf⟩ := nlBlockSteps_ifEq_complete_pos hB0 hvr hAt hEx heq
        (by simpa only [List.length_singleton] using hsT) (pcOf_encodeCfg hB0 r _ _)
      rw [decodeRegs_encodeCfg hB0 r _ hvr'] at hsIf
      exact ⟨kIf, rg', hsIf, hvr',
        ⟨regs, fun _ _ => rfl,
          by dsimp [rg']; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hB2, decide_eq_true heq]; rfl⟩,
        fun j _ hj => updateReg_ne hj regs⟩
    · obtain ⟨kE, hsE⟩ := nlBlockSteps_setConst_complete x hB0 (by omega) hvr (nlBlockAt_branch2_right hAt)
        (by rw [nlIfEq_length, List.length_singleton] at hEx; omega)
      let rg' := updateReg r B regs o 0; have hvr' := validRegs_updateReg hB0 hvr o 0
      obtain ⟨kIf, hsIf⟩ := nlBlockSteps_ifEq_complete_neg hB0 hvr hAt hEx hne
        (by simpa only [nlIfEq_length, List.length_singleton, Nat.add_assoc] using hsE)
      exact ⟨kIf, rg', hsIf, hvr',
        ⟨regs, fun _ _ => rfl, by dsimp [rg']; rw [updateReg_same (by omega), Nat.zero_mod, decide_eq_false hne]; rfl⟩,
        fun j _ hj => updateReg_ne hj regs⟩

/-- Vertex query oracle computing `u = regs[rW] ∨ (regs[rW] < regs[rV] ∧ ePred x rg (u * regs[rV] + regs[rW]))`
using edge oracle `eOracle`. -/
def nlStepFilterOracle {ePred : Word → (Nat → Nat) → Nat → Bool} (eOracle : NLBitOracle ePred) (rV rW : Nat) :
    NLVertexOracle (max rV rW + 1) rV
      (fun x rg u => decide (u = rg rW) || (decide (rg rW < rg rV) && ePred x rg (u * rg rV + rg rW))) where
  scratch := 1 + eOracle.scratch
  minExp := max 1 eOracle.minExp
  build := fun b i o => nlIfEq i rW [.det (.setConst o 1 1)]
    (nlIfLt rW rV (nlEdgeQueryBlock eOracle b i rV rW o) [.det (.setConst o 0 1)])
  valid := fun b i o hm hi ho => nlBlockValid_ifEq (r := b + (1 + eOracle.scratch)) (by omega) (by omega) (by omega)
    (nlBlockValid_singleton_det (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
    (nlBlockValid_ifLt (r := b + (1 + eOracle.scratch)) (by omega) (by omega) (by omega)
      (nlEdgeQueryBlock_valid eOracle (by omega) (by omega) (by omega) (by omega) (by omega))
      (nlBlockValid_singleton_det (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow])))
  sound := fun b i o r B x P off k regs cOut hm hi ho hr hB hvr hILt hVSq hAt hSteps hpc => by
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hB2 : 2 ≤ B := Nat.le_trans (by omega) (Nat.le_trans (lsRegBound_ge_add_two (Nat.le_refl 1) x.length)
      (Nat.le_trans (lsRegBound_mono (Nat.le_max_left _ _) x.length) hB))
    have hB_orc : lsRegBound eOracle.minExp x.length ≤ B :=
      Nat.le_trans (lsRegBound_mono (Nat.le_max_right _ _) x.length) hB
    let bElse := nlIfLt rW rV (nlEdgeQueryBlock eOracle b i rV rW o) [.det (.setConst o 0 1)]
    have hEx : off + (nlIfEq i rW [.det (.setConst o 1 1)] bElse).length < P.length := by
      have hpcLt : pcOf B r cOut < P.length := by
        dsimp only [pcOf]; exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact nlBlockSteps_dst_lt hSteps)
      rwa [hpc] at hpcLt
    have hVQ : NLBlockValid r 0 (nlEdgeQueryBlock eOracle b i rV rW o) :=
      nlEdgeQueryBlock_valid eOracle (by omega) (by omega) (by omega) (by omega) (by omega)
    have hVElse : NLBlockValid r 0 bElse := nlBlockValid_ifLt (by omega) (by omega) (by omega) hVQ
      (nlBlockValid_singleton_det (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
    have hIf := nlBlockSteps_ifEq_sound hB0 x
      (nlBlockValid_singleton_det (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow]))
      hVElse hAt hvr hSteps hpc
    rcases Decidable.em (regs i = regs rW) with heq | hne
    · obtain ⟨_, cM, hsM, hpcM, hEqM⟩ := hIf.1 heq
      have hrg := nlBlockSteps_setConst_sound hB0 (by omega) hvr (nlBlockAt_branch2_left hAt)
        (by rw [nlIfEq_length, List.length_singleton] at hEx; omega)
        hsM (by simpa only [List.length_singleton] using hpcM)
      rw [hEqM, hrg]
      exact ⟨⟨regs, fun _ _ => rfl, by rw [updateReg_same (by omega), Nat.mod_eq_of_lt hB2, decide_eq_true heq]; rfl⟩,
        fun j _ hj => updateReg_ne hj regs⟩
    · obtain ⟨_, hsE⟩ := hIf.2 hne
      have hAElse : NLBlockAt P (off + 1 + 1 + 1) bElse := by
        simpa only [List.length_singleton] using nlBlockAt_branch2_right hAt
      have hExElse : (off + 1 + 1 + 1) + bElse.length < P.length := by
        rw [nlIfEq_length, List.length_singleton] at hEx; omega
      have hIf2 := nlBlockSteps_ifLt_sound hB0 x hVQ
        (nlBlockValid_singleton_det (by simp [LSInstr.valid]; omega) rfl (by simp [LSInstr.preservesBelow])) hAElse hvr
        (by simpa only [nlIfEq_length, List.length_singleton, Nat.add_assoc] using hsE)
        (by rw [hpc, nlIfEq_length, List.length_singleton]; omega)
      rcases Decidable.em (regs rW < regs rV) with hwLt | hwGe
      · obtain ⟨_, cT2, hsT2, hpcT2, hEqT2⟩ := hIf2.1 hwLt
        have hrVb : rV < b := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_max_left _ _)) hm
        have hrWb : rW < b := Nat.lt_of_lt_of_le (Nat.lt_succ_of_le (Nat.le_max_right _ _)) hm
        obtain ⟨_, hEqA, hBit, hPres⟩ := nlEdgeQueryBlock_sound eOracle (r := r) (base := b)
          (rU := i) (rV := rV) (rW := rW) (outReg := o) hi hrVb hrWb ho
          (by omega) hB_orc hB0 hvr hILt hwLt hVSq (nlBlockAt_branch2_left hAElse)
          (by dsimp only [bElse] at hExElse; rw [nlIfLt_length] at hExElse; omega) hsT2 hpcT2
        rw [hEqT2]
        refine ⟨⟨_, hEqA, by
          rw [hBit, hEqA rW hrWb, hEqA rV hrVb, decide_eq_false hne, decide_eq_true hwLt]; rfl⟩,
          fun j hj hneO => hPres j hj hneO⟩
      · obtain ⟨_, hsF2⟩ := hIf2.2 hwGe
        have hrg := nlBlockSteps_setConst_sound hB0 (by omega) hvr (nlBlockAt_branch2_right hAElse)
          (by dsimp only [bElse] at hExElse; rw [nlIfLt_length, List.length_singleton] at hExElse; omega)
          (by simpa only [nlIfLt_length, List.length_singleton, Nat.add_assoc] using hsF2)
          (by rw [hpc, nlIfEq_length, nlIfLt_length]; simp only [List.length_singleton]; omega)
        rw [hrg]
        exact ⟨⟨regs, fun _ _ => rfl, by
          rw [updateReg_same (by omega), Nat.zero_mod, decide_eq_false hne, decide_eq_false hwGe]; rfl⟩,
          fun j _ hj => updateReg_ne hj regs⟩
  complete := fun b i o r B x P off regs hm hi ho hr hB hvr hILt hVSq hAt hEx => by
    have hB0 : 0 < B := Nat.lt_of_lt_of_le (lsRegBound_pos _ _) hB
    have hB2 : 2 ≤ B := Nat.le_trans (by omega) (Nat.le_trans (lsRegBound_ge_add_two (Nat.le_refl 1) x.length)
      (Nat.le_trans (lsRegBound_mono (Nat.le_max_left _ _) x.length) hB))
    have hB_orc : lsRegBound eOracle.minExp x.length ≤ B :=
      Nat.le_trans (lsRegBound_mono (Nat.le_max_right _ _) x.length) hB
    let bElse := nlIfLt rW rV (nlEdgeQueryBlock eOracle b i rV rW o) [.det (.setConst o 0 1)]
    rcases Decidable.em (regs i = regs rW) with heq | hne
    · obtain ⟨kT, hsT⟩ := nlBlockSteps_setConst_complete x hB0 (by omega) hvr (nlBlockAt_branch2_left hAt)
        (by rw [nlIfEq_length, List.length_singleton] at hEx; omega)
      let rg' := updateReg r B regs o 1; have hvr' := validRegs_updateReg hB0 hvr o 1
      obtain ⟨kIf, hsIf⟩ := nlBlockSteps_ifEq_complete_pos hB0 hvr hAt hEx heq
        (by simpa only [List.length_singleton] using hsT) (pcOf_encodeCfg hB0 r _ _)
      rw [decodeRegs_encodeCfg hB0 r _ hvr'] at hsIf
      exact ⟨kIf, rg', hsIf, hvr',
        ⟨regs, fun _ _ => rfl,
          by dsimp [rg']; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hB2, decide_eq_true heq]; rfl⟩,
        fun j _ hj => updateReg_ne hj regs⟩
    · have hAElse : NLBlockAt P (off + 1 + 1 + 1) bElse := by
        simpa only [List.length_singleton] using nlBlockAt_branch2_right hAt
      have hExElse : (off + 1 + 1 + 1) + bElse.length < P.length := by
        dsimp only [bElse] at hEx ⊢; rw [nlIfEq_length, List.length_singleton] at hEx; omega
      have hEnd : (off + 1 + 1 + 1) + bElse.length =
          off + (nlIfEq i rW [.det (.setConst o 1 1)] bElse).length := by
        rw [nlIfEq_length, List.length_singleton]; omega
      rcases Decidable.em (regs rW < regs rV) with hwLt | hwGe
      · obtain ⟨kQ, rgE, hsQ, hvrE, hEqA, hBit, hPres⟩ := nlEdgeQueryBlock_complete eOracle (by omega) (by omega)
          (by omega) (by omega) (by omega) hB_orc hB0 hvr hILt hwLt hVSq (nlBlockAt_branch2_left hAElse)
          (by dsimp only [bElse] at hExElse; rw [nlIfLt_length] at hExElse; omega)
        obtain ⟨kIf2, hsIf2⟩ :=
          nlBlockSteps_ifLt_complete_pos hB0 hvr hAElse hExElse hwLt hsQ (pcOf_encodeCfg hB0 r _ _)
        rw [decodeRegs_encodeCfg hB0 r _ hvrE, hEnd] at hsIf2
        obtain ⟨kIf, hsIf⟩ := nlBlockSteps_ifEq_complete_neg hB0 hvr hAt hEx hne
          (by simpa only [List.length_singleton] using hsIf2)
        exact ⟨kIf, rgE, hsIf, hvrE,
          ⟨_, hEqA,
            by rw [hBit, hEqA rW (by omega), hEqA rV (by omega), decide_eq_false hne, decide_eq_true hwLt]; rfl⟩,
          hPres⟩
      · obtain ⟨kF2, hsF2⟩ := nlBlockSteps_setConst_complete x hB0 (by omega) hvr (nlBlockAt_branch2_right hAElse)
          (by dsimp only [bElse] at hExElse; rw [nlIfLt_length, List.length_singleton] at hExElse; omega)
        let rg' := updateReg r B regs o 0; have hvr' := validRegs_updateReg hB0 hvr o 0
        have hEndF2 : (off + 1 + 1 + 1 + 1 + (nlEdgeQueryBlock eOracle b i rV rW o).length + 1) + 1 =
            (off + 1 + 1 + 1) + bElse.length := by
          dsimp only [bElse]; rw [nlIfLt_length, List.length_singleton]; omega
        rw [hEndF2] at hsF2
        obtain ⟨kIf2, hsIf2⟩ := nlBlockSteps_ifLt_complete_neg hB0 hvr hAElse hExElse hwGe hsF2
        rw [hEnd] at hsIf2
        obtain ⟨kIf, hsIf⟩ := nlBlockSteps_ifEq_complete_neg hB0 hvr hAt hEx hne
          (by simpa only [List.length_singleton] using hsIf2)
        exact ⟨kIf, rg', hsIf, hvr',
          ⟨regs, fun _ _ => rfl, by
            dsimp [rg']; rw [updateReg_same (by omega), Nat.zero_mod, decide_eq_false hne, decide_eq_false hwGe]; rfl⟩,
          fun j _ hj => updateReg_ne hj regs⟩

end PNP.VLVNLSecondOrder
