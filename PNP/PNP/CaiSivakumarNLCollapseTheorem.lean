/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CaiSivakumarSparseHartmanisCore
import PNP.VLAndVNLWitnessingCore
import PNP.VLAndVNLSavitchNC2
import PNP.ConsFreeLogSpaceMachine
import PNP.ConstructiveKarpLipton

/-!
# Cai–Sivakumar Concrete Logspace Collapse Theorems (`NL = L`, `P = L = NC²`) & Hartmanis Corollaries

This module proves Cai and Sivakumar's concrete complexity-class collapse theorems resolving
Hartmanis's 1978 conjecture for `P` (*JCSS* 58(2):280–296, 1999) and `NL`
(*TCS* 240(2):257–269, 2000), compiling all logspace algorithms directly into the repository's
concrete `O(log n)`-space register machines (`PNP.VLVNLSecondOrder.LSMachine` / `InL`,
`NLMachine` / `InNL`, `InNC2`):

1. **Virtual-Input `LSMachine` Inlining (`Section 1`):**
   Provides fixed-program virtual-input simulation `stmtInlineLS` (`stmtInlineLS_valid_above`,
   `stmtInlineLS_spec`, `exists_exp_inlineLSBound`) and packet-input evaluation `stmtInlinePacket`.
2. **Fiber Probe, Lagrange, & DFT `LSStmt` Engine (`Section 2`):**
   Compiles `stmtTupleFiberEq`, `stmtTupleFiberProbe`, `stmtLagrangeEval`, `stmtLagrangeDftBit`,
   and the generic zero-oracle `(f, ω, code₀)` solver loop `stmtTupleSearchLoop` directly into
   `LSStmt` (`InL`).
3. **Configuration Decoding & Padded `NL` Tuple Language (`Section 3`):**
   Exposes `stmtExecLSInstr_valid_above` / `stmtExecLSInstr_spec`, configuration-space decoders
   (`stmtDecodeCfg`, `stmtRegsEq`, `stmtDispatchNLPC`, `LSStmt.writesBelow`), padded query packets
   (`padTuplePacket`, `decodePaddedPacket`), and the layered reachability tuple language
   `nlTupleEvalLang`, consumed in `PNP.HartmanisSparseNLCaiSivakumarAtlas`.
4. **Logspace Many-One Reducibility Closure (`Section 4`):**
   Proves `logSpaceManyOneRed_pullback_inL` and `logSpaceManyOneRed_trans` via `LSStmt` inlining.
-/

set_option autoImplicit false

namespace PNP.CaiSivakumarSparse

open Polynomial
open PNP.BinaryMachine (Word)
open PNP.VLVNLSecondOrder
open PNP.ConstructiveKarpLipton (wordsOfLen InPPoly)
open scoped BigOperators

/-! ## Section 1: Virtual-Input `LSMachine` Inlining & `≤^L_m` Closure -/

/-- Maximum `.setConst` literal appearing in an `LSInstr` program. -/
def lsProgMaxConst : List LSInstr → Nat
  | [] => 0
  | .setConst _ v _ :: rest => max v (lsProgMaxConst rest)
  | _ :: rest => lsProgMaxConst rest

private theorem lsProgMaxConst_le_of_mem {prog : List LSInstr} {d v n : Nat}
    (h : LSInstr.setConst d v n ∈ prog) : v ≤ lsProgMaxConst prog := by
  induction prog with
  | nil => cases h
  | cons ins rest ih =>
      rcases List.mem_cons.mp h with rfl | hr
      · exact le_max_left _ _
      · cases ins <;> dsimp only [lsProgMaxConst]
        all_goals first | exact le_trans (ih hr) (le_max_right _ _) | exact ih hr

/-- Fixed-exponent powering statement `rOut := (rg rBase) ^ k` (`rBase ≠ rOut`). -/
def stmtPowConst (rBase rOut : Nat) : Nat → LSStmt
  | 0 => .setConst rOut 1
  | k + 1 => .seq (stmtPowConst rBase rOut k) (.mul rOut rOut rBase)

private theorem stmtPowConst_valid {r base rBase rOut : Nat}
    (hb : rBase < r) (ho : rOut < r) (hob : base ≤ rOut) :
    ∀ k : Nat, (stmtPowConst rBase rOut k).valid r base = true
  | 0 => by simp [stmtPowConst, LSStmt.valid]; omega
  | k + 1 => by
      dsimp only [stmtPowConst, LSStmt.valid]
      rw [stmtPowConst_valid hb ho hob k]
      simp; omega

private theorem stmtPowConst_spec {r B rBase rOut : Nat} {x : Word} {rg : Nat → Nat}
    (ho : rOut < r) (hne : rBase ≠ rOut) (hB2 : 2 ≤ B) :
    ∀ k : Nat, (rg rBase) ^ k < B →
      ∃ rg', LSBigStep r B x (stmtPowConst rBase rOut k) rg rg' ∧
        rg' rOut = (rg rBase) ^ k ∧ ∀ j, j ≠ rOut → rg' j = rg j
  | 0, _ =>
      ⟨updateReg r B rg rOut 1, LSBigStep.setConst rOut 1 rg,
        by rw [updateReg_same ho, Nat.pow_zero, Nat.mod_eq_of_lt (by omega)],
        fun _ hje => updateReg_ne hje rg⟩
  | k + 1, hlt => by
      have hk_lt : (rg rBase) ^ k < B := by
        cases hbase : rg rBase with
        | zero =>
            cases k with
            | zero => simp; omega
            | succ k' => simp; omega
        | succ m =>
            have h1 : 1 ≤ m + 1 := Nat.succ_pos m
            calc (m + 1) ^ k = (m + 1) ^ k * 1 := (Nat.mul_one _).symm
              _ ≤ (m + 1) ^ k * (m + 1) := Nat.mul_le_mul_left _ h1
              _ = (m + 1) ^ (k + 1) := (Nat.pow_succ _ _).symm
              _ < B := by rwa [hbase] at hlt
      obtain ⟨rg₁, h1, ho1, hp1⟩ := stmtPowConst_spec ho hne hB2 k hk_lt
      let rg₂ := updateReg r B rg₁ rOut (rg₁ rOut * rg₁ rBase)
      refine ⟨rg₂, LSBigStep.seq h1 (LSBigStep.mul rOut rOut rBase rg₁), ?_, ?_⟩
      · dsimp only [rg₂]
        rw [updateReg_same ho, ho1, hp1 rBase hne, ← Nat.pow_succ, Nat.mod_eq_of_lt hlt]
      · intro j hje; dsimp only [rg₂]; rw [updateReg_ne hje, hp1 j hje]

/-- Zeroes registers `start .. start + k - 1`. -/
def stmtZeroRange (start : Nat) : Nat → LSStmt
  | 0 => .skip
  | k + 1 => .seq (stmtZeroRange start k) (.setConst (start + k) 0)

private theorem stmtZeroRange_valid {r base start : Nat} (hb : base ≤ start) :
    ∀ k : Nat, start + k ≤ r → (stmtZeroRange start k).valid r base = true
  | 0, _ => rfl
  | k + 1, hk => by
      dsimp only [stmtZeroRange, LSStmt.valid]
      rw [stmtZeroRange_valid hb k (by omega)]
      simp; omega

private theorem stmtZeroRange_spec {r B start : Nat} {x : Word} {rg : Nat → Nat} :
    ∀ k : Nat, start + k ≤ r →
      ∃ rg', LSBigStep r B x (stmtZeroRange start k) rg rg' ∧
        (∀ j < k, rg' (start + j) = 0) ∧
        (∀ j, (j < start ∨ start + k ≤ j) → rg' j = rg j)
  | 0, _ => ⟨rg, LSBigStep.skip rg, fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ _ => rfl⟩
  | k + 1, hk => by
      obtain ⟨rg₁, h1, hz1, hp1⟩ := stmtZeroRange_spec (r := r) (B := B) (start := start) k (by omega)
      refine ⟨updateReg r B rg₁ (start + k) 0,
        LSBigStep.seq h1 (LSBigStep.setConst (start + k) 0 rg₁), ?_, ?_⟩
      · intro j hj
        by_cases hjk : j = k
        · subst hjk; rw [updateReg_same (show start + j < r by omega), Nat.zero_mod]
        · rw [updateReg_ne (show start + j ≠ start + k by omega), hz1 j (by omega)]
      · intro j hj
        rw [updateReg_ne (show j ≠ start + k by omega), hp1 j (by omega)]

/-- Finite program-counter dispatch over `prog : List LSInstr` starting at index `idx`. -/
def stmtDispatchPC (rPC rTmp : Nat) (mkArm : LSInstr → LSStmt) : Nat → List LSInstr → LSStmt
  | _, [] => .skip
  | idx, ins :: rest =>
      .seq (.setConst rTmp idx)
        (.ifEq rPC rTmp (mkArm ins) (stmtDispatchPC rPC rTmp mkArm (idx + 1) rest))

private theorem stmtDispatchPC_valid {r base rPC rTmp : Nat} {mkArm : LSInstr → LSStmt}
    (hr1 : 1 ≤ r) (hpc : rPC < r) (htmp : rTmp < r) (htmpB : base ≤ rTmp) :
    ∀ (idx : Nat) (prog : List LSInstr),
      (∀ ins ∈ prog, (mkArm ins).valid r base = true) →
      (stmtDispatchPC rPC rTmp mkArm idx prog).valid r base = true
  | _, [], _ => rfl
  | idx, ins :: rest, h => by
      dsimp only [stmtDispatchPC, LSStmt.valid]
      have h1 := h ins (List.mem_cons_self ..)
      have h2 := stmtDispatchPC_valid hr1 hpc htmp htmpB (idx + 1) rest
        (fun u hu => h u (List.mem_cons_of_mem ins hu))
      simp only [h1, h2, Bool.and_eq_true, decide_eq_true_eq]
      repeat' first | omega | constructor

private theorem stmtDispatchPC_spec {r B rPC rTmp : Nat} {x : Word} {mkArm : LSInstr → LSStmt}
    (htmp : rTmp < r) (hne : rPC ≠ rTmp) :
    ∀ (idx : Nat) (prog : List LSInstr) (rg : Nat → Nat) (k : Nat) (ins : LSInstr),
      idx + prog.length ≤ B → k < prog.length → prog[k]? = some ins → rg rPC = idx + k →
      (∀ st, (∀ j, j ≠ rTmp → st j = rg j) → st rTmp = idx + k →
        ∃ rg', LSBigStep r B x (mkArm ins) st rg' ∧ True) →
      ∀ (P : (Nat → Nat) → Prop),
        (∀ st, (∀ j, j ≠ rTmp → st j = rg j) → st rTmp = idx + k →
          ∃ rg', LSBigStep r B x (mkArm ins) st rg' ∧ P rg') →
        ∃ rg', LSBigStep r B x (stmtDispatchPC rPC rTmp mkArm idx prog) rg rg' ∧ P rg'
  | _, [], _, _, _, _, hk, _, _, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | idx, ins₀ :: rest, rg, 0, ins, hB, _, hget, hpc, _, P, hArm => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      let st := updateReg r B rg rTmp idx
      have hst_tmp : st rTmp = idx + 0 := by
        dsimp only [st]; rw [updateReg_same htmp, Nat.add_zero, Nat.mod_eq_of_lt (by simp at hB; omega)]
      have hst_pc : st rPC = idx + 0 := by dsimp only [st]; rw [updateReg_ne hne, hpc]
      obtain ⟨rg', hstep, hP⟩ := hArm st (fun _ hj => updateReg_ne hj rg) hst_tmp
      exact ⟨rg', LSBigStep.seq (LSBigStep.setConst rTmp idx rg)
        (LSBigStep.ifEqTrue (show st rPC = st rTmp by rw [hst_pc, hst_tmp]) hstep), hP⟩
  | idx, ins₀ :: rest, rg, k + 1, ins, hB, hk, hget, hpc, hT, P, hArm => by
      simp only [List.getElem?_cons_succ] at hget
      let st := updateReg r B rg rTmp idx
      have hst_tmp : st rTmp = idx := by
        dsimp only [st]; rw [updateReg_same htmp, Nat.mod_eq_of_lt (by simp at hB; omega)]
      have hst_pc : st rPC = idx + (k + 1) := by dsimp only [st]; rw [updateReg_ne hne, hpc]
      have hne_pc : st rPC ≠ st rTmp := by rw [hst_pc, hst_tmp]; omega
      obtain ⟨rg', hstep, hP⟩ := stmtDispatchPC_spec htmp hne (idx + 1) rest st k ins
        (by simp at hB; omega) (by simp at hk; omega) hget (by rw [hst_pc]; omega)
        (fun u hu hut => hT u (fun j hj => by rw [hu j hj]; exact updateReg_ne hj rg) (by omega))
        P (fun u hu hut => hArm u (fun j hj => by rw [hu j hj]; exact updateReg_ne hj rg) (by omega))
      exact ⟨rg', LSBigStep.seq (LSBigStep.setConst rTmp idx rg) (LSBigStep.ifEqFalse hne_pc hstep), hP⟩

/-- Single simulated step of one `LSInstr` of `M` inside frame `base`, reading virtual input bits via
`vBitStmt (base + 7 + M.numRegs) (base + 7 + idxReg) (base + 6)`.
Frame layout:
- `base + 0`: `rPC`
- `base + 1`: `rB` (`lsRegBound M.spaceExp vLen`)
- `base + 2`: `rSteps` (`M.configCount vLen`)
- `base + 3`: `rStepI`
- `base + 4`: `rTmp`
- `base + 5`: `rQ`
- `base + 6`: `rVBit`
- `base + 7 + j`: simulated register `j` (`0 ≤ j < M.numRegs`)
- `base + 7 + M.numRegs`: scratch base for `vBitStmt`. -/
def stmtExecLSInstr (M : LSMachine) (base rVLen : Nat)
    (vBitStmt : Nat → Nat → Nat → LSStmt) : LSInstr → LSStmt
  | .setConst dst val nxt =>
      stmtSeqList [.setConst (base + 4) val, .divMod (base + 5) (base + 7 + dst) (base + 4) (base + 1),
        .setConst base nxt]
  | .setLen dst nxt =>
      stmtSeqList [.divMod (base + 5) (base + 7 + dst) rVLen (base + 1), .setConst base nxt]
  | .copy dst src nxt =>
      stmtSeqList [.copy (base + 7 + dst) (base + 7 + src), .setConst base nxt]
  | .inc dst nxt =>
      stmtSeqList [.copy (base + 4) (base + 7 + dst), .inc (base + 4),
        .divMod (base + 5) (base + 7 + dst) (base + 4) (base + 1), .setConst base nxt]
  | .dec dst nxt =>
      stmtSeqList [.dec (base + 7 + dst), .setConst base nxt]
  | .add dst a b nxt =>
      stmtSeqList [.add (base + 4) (base + 7 + a) (base + 7 + b),
        .divMod (base + 5) (base + 7 + dst) (base + 4) (base + 1), .setConst base nxt]
  | .mul dst a b nxt =>
      stmtSeqList [.mul (base + 4) (base + 7 + a) (base + 7 + b),
        .divMod (base + 5) (base + 7 + dst) (base + 4) (base + 1), .setConst base nxt]
  | .divMod q rm a b nxt =>
      stmtSeqList [.divMod (base + 7 + q) (base + 7 + rm) (base + 7 + a) (base + 7 + b),
        .setConst base nxt]
  | .branchEq a b nEq nNe =>
      .ifEq (base + 7 + a) (base + 7 + b) (.setConst base nEq) (.setConst base nNe)
  | .branchLt a b nLt nGe =>
      .ifLt (base + 7 + a) (base + 7 + b) (.setConst base nLt) (.setConst base nGe)
  | .branchInput idxReg n1 n0 =>
      stmtSeqList
        [ vBitStmt (base + 7 + M.numRegs) (base + 7 + idxReg) (base + 6),
          .setConst (base + 4) 1,
          .ifEq (base + 6) (base + 4) (.setConst base n1) (.setConst base n0) ]
  | .halt _ => .skip

/-- Generalized structural validity of `stmtExecLSInstr` above `minB`. -/
theorem stmtExecLSInstr_valid_above {M : LSMachine} {base rVLen r minB : Nat}
    {vBitStmt : Nat → Nat → Nat → LSStmt}
    (hVL : rVLen < base)
    (hmB : minB ≤ base)
    (hvBit : ∀ idxReg < M.numRegs,
      (vBitStmt (base + 7 + M.numRegs) (base + 7 + idxReg) (base + 6)).valid r minB = true)
    (hr : base + 7 + M.numRegs ≤ r)
    {ins : LSInstr} (hins : ins.valid M.numRegs M.prog.length = true) :
    (stmtExecLSInstr M base rVLen vBitStmt ins).valid r minB = true := by
  have hr1 : 1 ≤ r := by omega
  cases ins with
  | branchInput idxReg n1 n0 =>
      simp only [LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hins
      have hv := hvBit idxReg hins.1.1
      dsimp only [stmtExecLSInstr, stmtSeqList]
      simp [LSStmt.valid, hv, hr1]
      omega
  | halt _ => rfl
  | _ =>
      simp only [LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hins
      dsimp only [stmtExecLSInstr, stmtSeqList]
      simp [LSStmt.valid, hr1]
      omega

private def stmtInitReg0 (base numRegs : Nat) (initReg0? : Option Nat) : LSStmt :=
  match initReg0? with
  | none => .skip
  | some rI => if 0 < numRegs then .copy (base + 7) rI else .skip

/-- Virtual-input simulator compiling any `M : LSMachine` into an `LSStmt` reading virtual input
length from `rVLen` and bits via `vBitStmt`, writing `M`'s acceptance bit into `rOut`. When
`initReg0? = some rI`, `M`'s register `0` is initialized to `rg rI` (`reg0Init`); otherwise all
registers start at `0` (`zeroRegs`). -/
def stmtInlineLS (M : LSMachine) (base rVLen : Nat)
    (vBitStmt : Nat → Nat → Nat → LSStmt) (initReg0? : Option Nat) (rOut : Nat) : LSStmt :=
  let initR0 : LSStmt := stmtInitReg0 base M.numRegs initReg0?
  let stepStmt : LSStmt :=
    stmtDispatchPC base (base + 4) (stmtExecLSInstr M base rVLen vBitStmt) 0 M.prog
  let readOut : LSStmt :=
    stmtDispatchPC base (base + 4)
      (fun ins => if ins = .halt true then .setConst rOut 1 else .setConst rOut 0)
      0 M.prog
  stmtSeqList
    [ .copy (base + 4) rVLen,
      .inc (base + 4),
      .inc (base + 4),
      stmtPowConst (base + 4) (base + 1) M.spaceExp,
      stmtPowConst (base + 1) (base + 2) M.numRegs,
      .setConst (base + 4) M.prog.length,
      .mul (base + 2) (base + 2) (base + 4),
      .setConst base 0,
      stmtZeroRange (base + 7) M.numRegs,
      initR0,
      stmtForLt (base + 3) (base + 2) stepStmt,
      readOut ]

/-- Generalized structural validity of `stmtInlineLS` above `minB`. -/
theorem stmtInlineLS_valid_above {M : LSMachine} (hM : M.WellFormed) {base rVLen rOut r minB : Nat}
    {vBitStmt : Nat → Nat → Nat → LSStmt} {initReg0? : Option Nat}
    (hVL : rVLen < base) (hO : rOut < base)
    (hmB : minB ≤ base) (hmO : minB ≤ rOut)
    (hInit : ∀ rI, initReg0? = some rI → rI < base)
    (hvBit : ∀ idxReg < M.numRegs,
      (vBitStmt (base + 7 + M.numRegs) (base + 7 + idxReg) (base + 6)).valid r base = true)
    (hr : base + 7 + M.numRegs ≤ r) :
    (stmtInlineLS M base rVLen vBitStmt initReg0? rOut).valid r minB = true := by
  have hr1 : 1 ≤ r := by omega
  have hpow1 := stmtPowConst_valid (r := r) (base := base) (rBase := base + 4) (rOut := base + 1)
    (by omega) (by omega) (by omega) M.spaceExp
  have hpow2 := stmtPowConst_valid (r := r) (base := base) (rBase := base + 1) (rOut := base + 2)
    (by omega) (by omega) (by omega) M.numRegs
  have hzero := stmtZeroRange_valid (r := r) (base := base) (start := base + 7) (by omega) M.numRegs hr
  have hstep : (stmtDispatchPC base (base + 4) (stmtExecLSInstr M base rVLen vBitStmt) 0 M.prog).valid r base = true :=
    stmtDispatchPC_valid hr1 (by omega) (by omega) (by omega) 0 M.prog
      (fun ins hins => stmtExecLSInstr_valid_above hVL (le_refl base)
        (fun idx hidx => LSStmt.valid_mono le_rfl (le_refl base) _ (hvBit idx hidx)) hr (hM.2.2 ins hins))
  have hout : (stmtDispatchPC base (base + 4)
      (fun ins => if ins = .halt true then .setConst rOut 1 else .setConst rOut 0) 0 M.prog).valid r minB = true :=
    stmtDispatchPC_valid hr1 (by omega) (by omega) (by omega) 0 M.prog (fun ins _ => by
      by_cases h : ins = .halt true <;> simp [h, LSStmt.valid] <;> omega)
  have hinitV : (stmtInitReg0 base M.numRegs initReg0?).valid r minB = true := by
    dsimp only [stmtInitReg0]
    cases h : initReg0? with
    | none => rfl
    | some rI =>
        have hrI := hInit rI h
        split_ifs
        · simp [LSStmt.valid]; omega
        · rfl
  dsimp only [stmtInlineLS]
  refine stmtSeqList_valid _ ?_
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [LSStmt.valid]; omega
  · simp [LSStmt.valid]; omega
  · simp [LSStmt.valid]; omega
  · exact LSStmt.valid_mono le_rfl hmB _ hpow1
  · exact LSStmt.valid_mono le_rfl hmB _ hpow2
  · simp [LSStmt.valid]; omega
  · simp [LSStmt.valid]; omega
  · simp [LSStmt.valid]; omega
  · exact LSStmt.valid_mono le_rfl hmB _ hzero
  · exact hinitV
  · exact LSStmt.valid_mono le_rfl hmB _ (stmtForLt_valid (by omega) (by omega) (by omega) hstep)
  · exact hout

/-- Structural validity of `stmtInlineLS`. -/
theorem stmtInlineLS_valid {M : LSMachine} (hM : M.WellFormed) {base rVLen rOut r : Nat}
    {vBitStmt : Nat → Nat → Nat → LSStmt} {initReg0? : Option Nat}
    (hVL : rVLen < base) (hO : rOut < base)
    (hInit : ∀ rI, initReg0? = some rI → rI < base)
    (hvBit : ∀ idxReg < M.numRegs,
      (vBitStmt (base + 7 + M.numRegs) (base + 7 + idxReg) (base + 6)).valid r base = true)
    (hr : base + 7 + M.numRegs ≤ r) :
    (stmtInlineLS M base rVLen vBitStmt initReg0? rOut).valid r 0 = true :=
  stmtInlineLS_valid_above hM hVL hO (Nat.zero_le _) (Nat.zero_le _) hInit hvBit hr

/-- Required register modulus bound for `stmtInlineLS M` on virtual input length `vLen`. -/
def inlineLSBound (M : LSMachine) (vLen : Nat) : Nat :=
  let B_M := lsRegBound M.spaceExp vLen
  max (lsProgMaxConst M.prog + 1)
    (max (M.prog.length + 1) (max (B_M * B_M + 1) (M.configCount vLen + 1)))

/-- Exact single-instruction big-step simulation specification of `stmtExecLSInstr`. -/
theorem stmtExecLSInstr_spec {M : LSMachine} {base rVLen r B : Nat} {x v : Word}
    {vBitStmt : Nat → Nat → Nat → LSStmt}
    (hM : M.WellFormed) (_hVL : rVLen < base) (hr : base + 7 + M.numRegs ≤ r)
    (hB : inlineLSBound M v.length ≤ B)
    {ins : LSInstr} (hinsMem : ins ∈ M.prog)
    {pc : Nat} {simRegs : Nat → Nat} {rg : Nat → Nat}
    (hvBit : ∀ idxReg < M.numRegs,
      ∃ st', LSBigStep r B x (vBitStmt (base + 7 + M.numRegs) (base + 7 + idxReg) (base + 6)) rg st' ∧
        st' (base + 6) = (if OracleCircuit.lookup v (rg (base + 7 + idxReg)) then 1 else 0) ∧
        ∀ j < base + 7 + M.numRegs, j ≠ base + 6 → st' j = rg j)
    (_hpc : pc < M.prog.length) (hsim : ValidRegs (lsRegBound M.spaceExp v.length) M.numRegs simRegs)
    (_hvr : ValidRegs B r rg)
    (hPC : rg base = pc)
    (hBM : rg (base + 1) = lsRegBound M.spaceExp v.length)
    (hVLen : rg rVLen = v.length)
    (hRegs : ∀ j < M.numRegs, rg (base + 7 + j) = simRegs j) :
    let st' := lsExecInstr M.prog.length M.numRegs (lsRegBound M.spaceExp v.length) v pc simRegs ins
    ∃ rg', LSBigStep r B x (stmtExecLSInstr M base rVLen vBitStmt ins) rg rg' ∧
      rg' base = st'.1 ∧
      rg' (base + 1) = lsRegBound M.spaceExp v.length ∧
      rg' (base + 2) = rg (base + 2) ∧
      rg' (base + 3) = rg (base + 3) ∧
      (∀ j < M.numRegs, rg' (base + 7 + j) = st'.2 j) ∧
      (∀ j < base, rg' j = rg j) := by
  let B_M := lsRegBound M.spaceExp v.length
  have hBM_pos : 0 < B_M := lsRegBound_pos M.spaceExp v.length
  have hBM_ge2 : 2 ≤ B_M := by
    dsimp only [B_M, lsRegBound]
    calc 2 = 2 ^ 1 := (Nat.pow_one 2).symm
      _ ≤ (v.length + 2) ^ 1 := Nat.pow_le_pow_left (by omega) 1
      _ ≤ (v.length + 2) ^ M.spaceExp := Nat.pow_le_pow_right (by omega) hM.2.1
  have hBM_sq : B_M * B_M < B := by
    dsimp only [inlineLSBound] at hB
    have : B_M * B_M + 1 ≤ B := le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_max_right _ _))) hB
    omega
  have hBM_lt : B_M < B := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right B_M hBM_pos) hBM_sq
  have hPL_lt : M.prog.length < B := by
    dsimp only [inlineLSBound] at hB
    have : M.prog.length + 1 ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hB
    omega
  have hMC_lt : lsProgMaxConst M.prog < B := by
    dsimp only [inlineLSBound] at hB
    have : lsProgMaxConst M.prog + 1 ≤ B := le_trans (le_max_left _ _) hB
    omega
  have hvalid := hM.2.2 ins hinsMem
  have hModNxt : ∀ (st : Nat → Nat) (dst rVal nxt : Nat), dst < M.numRegs → nxt < M.prog.length →
      st (base + 1) = B_M → (∀ j < M.numRegs, st (base + 7 + j) = simRegs j) →
      (∀ j < base, st j = rg j) → st (base + 2) = rg (base + 2) → st (base + 3) = rg (base + 3) →
      ∃ rg', LSBigStep r B x
          (.seq (.divMod (base + 5) (base + 7 + dst) rVal (base + 1)) (.setConst base nxt)) st rg' ∧
        rg' base = nxt ∧ rg' (base + 1) = B_M ∧ rg' (base + 2) = rg (base + 2) ∧
        rg' (base + 3) = rg (base + 3) ∧
        (∀ j < M.numRegs, rg' (base + 7 + j) = updateReg M.numRegs B_M simRegs dst (st rVal) j) ∧
        (∀ j < base, rg' j = rg j) := by
    intro st dst rVal nxt hdst hnxt hstB hstR hstLT hst2 hst3
    let u1 := updateReg r B (updateReg r B st (base + 5)
      (if st (base + 1) = 0 then 0 else st rVal / st (base + 1))) (base + 7 + dst)
      (if st (base + 1) = 0 then 0 else st rVal % st (base + 1))
    let u2 := updateReg r B u1 base nxt
    have hBM_ne : st (base + 1) ≠ 0 := by rw [hstB]; omega
    refine ⟨u2, LSBigStep.seq (LSBigStep.divMod _ _ _ _ st) (LSBigStep.setConst base nxt u1),
      by dsimp only [u2]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt (by omega)],
      by dsimp only [u2, u1]; rw [updateReg_ne (by omega), updateReg_ne (by omega),
          updateReg_ne (by omega), hstB],
      by dsimp only [u2, u1]; rw [updateReg_ne (by omega), updateReg_ne (by omega),
          updateReg_ne (by omega), hst2],
      by dsimp only [u2, u1]; rw [updateReg_ne (by omega), updateReg_ne (by omega),
          updateReg_ne (by omega), hst3], ?_, fun j hj => by
        dsimp only [u2, u1]
        rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega), hstLT j hj]⟩
    intro j hj; dsimp only [u2, u1]; rw [updateReg_ne (by omega)]
    by_cases hjd : j = dst
    · subst hjd; rw [updateReg_same (by omega), updateReg_same hdst, hstB]
      simp only [Nat.ne_of_gt hBM_pos, ↓reduceIte]
      exact Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ hBM_pos) hBM_lt)
    · rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne hjd, hstR j hj]
  have hModUpd : ∀ (st : Nat → Nat) (dst rVal nxt : Nat)
      (hp : ∀ j, j ≠ base + 4 → st j = rg j), dst < M.numRegs → nxt < M.prog.length →
      ∃ rg', LSBigStep r B x
          (.seq (.divMod (base + 5) (base + 7 + dst) rVal (base + 1)) (.setConst base nxt)) st rg' ∧
        rg' base = nxt ∧ rg' (base + 1) = B_M ∧ rg' (base + 2) = rg (base + 2) ∧
        rg' (base + 3) = rg (base + 3) ∧
        (∀ j < M.numRegs, rg' (base + 7 + j) = updateReg M.numRegs B_M simRegs dst (st rVal) j) ∧
        (∀ j < base, rg' j = rg j) := fun st dst rVal nxt hp hdst hnxt =>
    hModNxt st dst rVal nxt hdst hnxt (by rw [hp (base + 1) (by omega), hBM])
      (fun j hj => by rw [hp (base + 7 + j) (by omega), hRegs j hj])
      (fun j hj => hp j (by omega)) (hp _ (by omega)) (hp _ (by omega))
  have hJump : ∀ (st : Nat → Nat) (regs' : Nat → Nat) (nxt : Nat), nxt < M.prog.length →
      st (base + 1) = B_M → st (base + 2) = rg (base + 2) → st (base + 3) = rg (base + 3) →
      (∀ j < M.numRegs, st (base + 7 + j) = regs' j) → (∀ j < base, st j = rg j) →
      let rg' := updateReg r B st base nxt
      rg' base = nxt ∧ rg' (base + 1) = B_M ∧ rg' (base + 2) = rg (base + 2) ∧
      rg' (base + 3) = rg (base + 3) ∧ (∀ j < M.numRegs, rg' (base + 7 + j) = regs' j) ∧
      (∀ j < base, rg' j = rg j) := fun st regs' nxt hnxt h1 h2 h3 hR hLT =>
    ⟨by rw [updateReg_same (by omega), Nat.mod_eq_of_lt (by omega)],
     by rw [updateReg_ne (by omega), h1], by rw [updateReg_ne (by omega), h2],
     by rw [updateReg_ne (by omega), h3],
     fun j hj => by rw [updateReg_ne (by omega), hR j hj],
     fun j hj => by rw [updateReg_ne (by omega), hLT j hj]⟩
  cases ins with
  | setConst dst val nxt =>
      simp only [LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
      have hv_lt : val < B := Nat.lt_of_le_of_lt (lsProgMaxConst_le_of_mem hinsMem) hMC_lt
      let s1 := updateReg r B rg (base + 4) val
      obtain ⟨rg', hrest, h1, h2, h3, h4, h5, h6⟩ :=
        hModUpd s1 dst (base + 4) nxt (fun _ h => updateReg_ne h rg) hvalid.1 hvalid.2
      have hs1_t : s1 (base + 4) = val := by
        dsimp only [s1]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hv_lt]
      refine ⟨rg', LSBigStep.seq (LSBigStep.setConst (base + 4) val rg) hrest, ?_, h2, h3, h4, ?_, h6⟩
      · dsimp only [lsExecInstr]; simp only [hvalid.2, ↓reduceIte]; exact h1
      · intro j hj; dsimp only [lsExecInstr]; rw [h5 j hj, hs1_t]
  | setLen dst nxt =>
      simp only [LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
      obtain ⟨rg', hrest, h1, h2, h3, h4, h5, h6⟩ :=
        hModUpd rg dst rVLen nxt (fun _ _ => rfl) hvalid.1 hvalid.2
      refine ⟨rg', hrest, ?_, h2, h3, h4, ?_, h6⟩
      · dsimp only [lsExecInstr]; simp only [hvalid.2, ↓reduceIte]; exact h1
      · intro j hj; dsimp only [lsExecInstr]; rw [h5 j hj, hVLen]
  | copy dst src nxt =>
      simp only [LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
      let s1 := updateReg r B rg (base + 7 + dst) (rg (base + 7 + src))
      let regs' := updateReg M.numRegs B_M simRegs dst (simRegs src)
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hJump s1 regs' nxt hvalid.2
        (by dsimp only [s1]; rw [updateReg_ne (by omega), hBM])
        (by dsimp only [s1]; rw [updateReg_ne (by omega)])
        (by dsimp only [s1]; rw [updateReg_ne (by omega)])
        (fun j hj => by
          dsimp only [s1, regs']
          by_cases hjd : j = dst
          · subst hjd; rw [updateReg_same (by omega), hRegs src hvalid.1.2,
              Nat.mod_eq_of_lt (Nat.lt_trans ((hsim src).1 hvalid.1.2) hBM_lt),
              updateReg_same hvalid.1.1, Nat.mod_eq_of_lt ((hsim src).1 hvalid.1.2)]
          · rw [updateReg_ne (by omega), updateReg_ne hjd, hRegs j hj])
        (fun j hj => by dsimp only [s1]; rw [updateReg_ne (by omega)])
      exact ⟨_, LSBigStep.seq (LSBigStep.copy _ _ rg) (LSBigStep.setConst base nxt s1),
        by dsimp only [lsExecInstr]; simp only [hvalid.2, ↓reduceIte]; exact h1, h2, h3, h4,
        fun j hj => by dsimp only [lsExecInstr]; exact h5 j hj, h6⟩
  | inc dst nxt =>
      simp only [LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
      let s1 := updateReg r B rg (base + 4) (rg (base + 7 + dst))
      let s2 := updateReg r B s1 (base + 4) (s1 (base + 4) + 1)
      have hs1_t : s1 (base + 4) = simRegs dst := by
        dsimp only [s1]; rw [updateReg_same (by omega), hRegs dst hvalid.1,
          Nat.mod_eq_of_lt (Nat.lt_trans ((hsim dst).1 hvalid.1) hBM_lt)]
      have hs2_t : s2 (base + 4) = simRegs dst + 1 := by
        dsimp only [s2]; have hlt := (hsim dst).1 hvalid.1
        rw [updateReg_same (by omega), hs1_t, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨rg', hrest, h1, h2, h3, h4, h5, h6⟩ := hModUpd s2 dst (base + 4) nxt
        (fun j hj => by dsimp only [s2, s1]; rw [updateReg_ne hj, updateReg_ne hj]) hvalid.1 hvalid.2
      refine ⟨rg', LSBigStep.seq (LSBigStep.copy _ _ rg) (LSBigStep.seq (LSBigStep.inc _ s1) hrest),
        ?_, h2, h3, h4, ?_, h6⟩
      · dsimp only [lsExecInstr]; simp only [hvalid.2, ↓reduceIte]; exact h1
      · intro j hj; dsimp only [lsExecInstr]; rw [h5 j hj, hs2_t]
  | dec dst nxt =>
      simp only [LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
      let s1 := updateReg r B rg (base + 7 + dst) (rg (base + 7 + dst) - 1)
      let regs' := updateReg M.numRegs B_M simRegs dst (simRegs dst - 1)
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hJump s1 regs' nxt hvalid.2
        (by dsimp only [s1]; rw [updateReg_ne (by omega), hBM])
        (by dsimp only [s1]; rw [updateReg_ne (by omega)])
        (by dsimp only [s1]; rw [updateReg_ne (by omega)])
        (fun j hj => by
          dsimp only [s1, regs']
          by_cases hjd : j = dst
          · subst hjd; have hlt := (hsim j).1 hvalid.1
            rw [updateReg_same (by omega), hRegs j hvalid.1, updateReg_same hvalid.1,
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          · rw [updateReg_ne (by omega), updateReg_ne hjd, hRegs j hj])
        (fun j hj => by dsimp only [s1]; rw [updateReg_ne (by omega)])
      exact ⟨_, LSBigStep.seq (LSBigStep.dec _ rg) (LSBigStep.setConst base nxt s1),
        by dsimp only [lsExecInstr]; simp only [hvalid.2, ↓reduceIte]; exact h1, h2, h3, h4,
        fun j hj => by dsimp only [lsExecInstr]; exact h5 j hj, h6⟩
  | add dst a b nxt =>
      simp only [LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
      let s1 := updateReg r B rg (base + 4) (rg (base + 7 + a) + rg (base + 7 + b))
      have hs1_t : s1 (base + 4) = simRegs a + simRegs b := by
        dsimp only [s1]; have ha := (hsim a).1 hvalid.1.1.2; have hb := (hsim b).1 hvalid.1.2
        have hadd_lt : simRegs a + simRegs b < B := by nlinarith
        rw [updateReg_same (by omega), hRegs a hvalid.1.1.2, hRegs b hvalid.1.2,
          Nat.mod_eq_of_lt hadd_lt]
      obtain ⟨rg', hrest, h1, h2, h3, h4, h5, h6⟩ :=
        hModUpd s1 dst (base + 4) nxt (fun _ h => updateReg_ne h rg) hvalid.1.1.1 hvalid.2
      refine ⟨rg', LSBigStep.seq (LSBigStep.add _ _ _ rg) hrest, ?_, h2, h3, h4, ?_, h6⟩
      · dsimp only [lsExecInstr]; simp only [hvalid.2, ↓reduceIte]; exact h1
      · intro j hj; dsimp only [lsExecInstr]; rw [h5 j hj, hs1_t]
  | mul dst a b nxt =>
      simp only [LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
      let s1 := updateReg r B rg (base + 4) (rg (base + 7 + a) * rg (base + 7 + b))
      have hs1_t : s1 (base + 4) = simRegs a * simRegs b := by
        dsimp only [s1]; have ha := (hsim a).1 hvalid.1.1.2; have hb := (hsim b).1 hvalid.1.2
        rw [updateReg_same (by omega), hRegs a hvalid.1.1.2, hRegs b hvalid.1.2,
          Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_lt_of_lt ha hb) hBM_sq)]
      obtain ⟨rg', hrest, h1, h2, h3, h4, h5, h6⟩ :=
        hModUpd s1 dst (base + 4) nxt (fun _ h => updateReg_ne h rg) hvalid.1.1.1 hvalid.2
      refine ⟨rg', LSBigStep.seq (LSBigStep.mul _ _ _ rg) hrest, ?_, h2, h3, h4, ?_, h6⟩
      · dsimp only [lsExecInstr]; simp only [hvalid.2, ↓reduceIte]; exact h1
      · intro j hj; dsimp only [lsExecInstr]; rw [h5 j hj, hs1_t]
  | divMod q rm a b nxt =>
      simp only [LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
      let qv := if rg (base + 7 + b) = 0 then 0 else rg (base + 7 + a) / rg (base + 7 + b)
      let rv := if rg (base + 7 + b) = 0 then 0 else rg (base + 7 + a) % rg (base + 7 + b)
      let s1 := updateReg r B (updateReg r B rg (base + 7 + q) qv) (base + 7 + rm) rv
      have hqv_lt : qv < B_M := by
        dsimp only [qv]; rw [hRegs a hvalid.1.1.2, hRegs b hvalid.1.2]
        split_ifs with hb0
        · exact hBM_pos
        · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) ((hsim a).1 hvalid.1.1.2)
      have hrv_lt : rv < B_M := by
        dsimp only [rv]; rw [hRegs a hvalid.1.1.2, hRegs b hvalid.1.2]
        split_ifs with hb0
        · exact hBM_pos
        · exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) ((hsim a).1 hvalid.1.1.2)
      have hqv_eq : qv = if simRegs b = 0 then 0 else simRegs a / simRegs b := by
        dsimp only [qv]; rw [hRegs a hvalid.1.1.2, hRegs b hvalid.1.2]
      have hrv_eq : rv = if simRegs b = 0 then 0 else simRegs a % simRegs b := by
        dsimp only [rv]; rw [hRegs a hvalid.1.1.2, hRegs b hvalid.1.2]
      let regs' := updateReg M.numRegs B_M (updateReg M.numRegs B_M simRegs q qv) rm rv
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hJump s1 regs' nxt hvalid.2
        (by dsimp only [s1]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hBM])
        (by dsimp only [s1]; rw [updateReg_ne (by omega), updateReg_ne (by omega)])
        (by dsimp only [s1]; rw [updateReg_ne (by omega), updateReg_ne (by omega)])
        (fun j hj => by
          dsimp only [s1, regs']
          by_cases hjrm : j = rm
          · subst hjrm; rw [updateReg_same (by omega), updateReg_same hvalid.1.1.1.2,
              Nat.mod_eq_of_lt (Nat.lt_trans hrv_lt hBM_lt), Nat.mod_eq_of_lt hrv_lt]
          · rw [updateReg_ne (by omega), updateReg_ne hjrm]
            by_cases hjq : j = q
            · subst hjq; rw [updateReg_same (by omega), updateReg_same hvalid.1.1.1.1,
                Nat.mod_eq_of_lt (Nat.lt_trans hqv_lt hBM_lt), Nat.mod_eq_of_lt hqv_lt]
            · rw [updateReg_ne (by omega), updateReg_ne hjq, hRegs j hj])
        (fun j hj => by dsimp only [s1]; rw [updateReg_ne (by omega), updateReg_ne (by omega)])
      exact ⟨_, LSBigStep.seq (LSBigStep.divMod _ _ _ _ rg) (LSBigStep.setConst base nxt s1),
        by dsimp only [lsExecInstr]; simp only [hvalid.2, ↓reduceIte]; exact h1, h2, h3, h4,
        fun j hj => by dsimp only [lsExecInstr, regs']; rw [← hqv_eq, ← hrv_eq]; exact h5 j hj, h6⟩
  | branchEq a b nEq nNe =>
      simp only [LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
      by_cases heq : simRegs a = simRegs b
      · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hJump rg simRegs nEq hvalid.1.2 hBM rfl rfl hRegs (fun _ _ => rfl)
        exact ⟨_, LSBigStep.ifEqTrue (by rw [hRegs a hvalid.1.1.1, hRegs b hvalid.1.1.2, heq])
            (LSBigStep.setConst base nEq rg),
          by dsimp only [lsExecInstr]; simp only [heq, ↓reduceIte, hvalid.1.2]; exact h1,
          h2, h3, h4, fun j hj => by dsimp only [lsExecInstr]; exact h5 j hj, h6⟩
      · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hJump rg simRegs nNe hvalid.2 hBM rfl rfl hRegs (fun _ _ => rfl)
        exact ⟨_, LSBigStep.ifEqFalse (by rw [hRegs a hvalid.1.1.1, hRegs b hvalid.1.1.2]; exact heq)
            (LSBigStep.setConst base nNe rg),
          by dsimp only [lsExecInstr]; simp only [heq, ↓reduceIte, hvalid.2]; exact h1,
          h2, h3, h4, fun j hj => by dsimp only [lsExecInstr]; exact h5 j hj, h6⟩
  | branchLt a b nLt nGe =>
      simp only [LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
      by_cases hlt : simRegs a < simRegs b
      · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hJump rg simRegs nLt hvalid.1.2 hBM rfl rfl hRegs (fun _ _ => rfl)
        exact ⟨_, LSBigStep.ifLtTrue (by rw [hRegs a hvalid.1.1.1, hRegs b hvalid.1.1.2]; exact hlt)
            (LSBigStep.setConst base nLt rg),
          by dsimp only [lsExecInstr]; simp only [hlt, ↓reduceIte, hvalid.1.2]; exact h1,
          h2, h3, h4, fun j hj => by dsimp only [lsExecInstr]; exact h5 j hj, h6⟩
      · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hJump rg simRegs nGe hvalid.2 hBM rfl rfl hRegs (fun _ _ => rfl)
        exact ⟨_, LSBigStep.ifLtFalse (by rw [hRegs a hvalid.1.1.1, hRegs b hvalid.1.1.2]; exact hlt)
            (LSBigStep.setConst base nGe rg),
          by dsimp only [lsExecInstr]; simp only [hlt, ↓reduceIte, hvalid.2]; exact h1,
          h2, h3, h4, fun j hj => by dsimp only [lsExecInstr]; exact h5 j hj, h6⟩
  | branchInput idxReg n1 n0 =>
      simp only [LSInstr.valid, Bool.and_eq_true, decide_eq_true_eq] at hvalid
      obtain ⟨s1, hs1, hs1_bit, hs1_pres⟩ := hvBit idxReg hvalid.1.1
      let s2 := updateReg r B s1 (base + 4) 1
      have hs2_one : s2 (base + 4) = 1 := by
        dsimp only [s2]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt (by omega)]
      have hs2_bit : s2 (base + 6) = if OracleCircuit.lookup v (simRegs idxReg) then 1 else 0 := by
        dsimp only [s2]; rw [updateReg_ne (by omega), hs1_bit, hRegs idxReg hvalid.1.1]
      have hs2_pres : ∀ j, j ≠ base + 4 → j ≠ base + 6 → j < base + 7 + M.numRegs → s2 j = rg j :=
        fun j h4 h6 hlt => by dsimp only [s2]; rw [updateReg_ne h4, hs1_pres j hlt h6]
      cases hlook : OracleCircuit.lookup v (simRegs idxReg)
      · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hJump s2 simRegs n0 hvalid.2
          (by rw [hs2_pres _ (by omega) (by omega) (by omega), hBM])
          (hs2_pres _ (by omega) (by omega) (by omega)) (hs2_pres _ (by omega) (by omega) (by omega))
          (fun j hj => by rw [hs2_pres _ (by omega) (by omega) (by omega), hRegs j hj])
          (fun j hj => hs2_pres j (by omega) (by omega) (by omega))
        exact ⟨_, LSBigStep.seq hs1 (LSBigStep.seq (LSBigStep.setConst (base + 4) 1 s1)
            (LSBigStep.ifEqFalse (show s2 (base + 6) ≠ s2 (base + 4) by rw [hs2_bit, hlook, hs2_one]; decide)
              (LSBigStep.setConst base n0 s2))),
          by dsimp only [lsExecInstr]; simp only [hlook, Bool.false_eq_true, ↓reduceIte, hvalid.2]; exact h1,
          h2, h3, h4, fun j hj => by dsimp only [lsExecInstr]; exact h5 j hj, h6⟩
      · obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hJump s2 simRegs n1 hvalid.1.2
          (by rw [hs2_pres _ (by omega) (by omega) (by omega), hBM])
          (hs2_pres _ (by omega) (by omega) (by omega)) (hs2_pres _ (by omega) (by omega) (by omega))
          (fun j hj => by rw [hs2_pres _ (by omega) (by omega) (by omega), hRegs j hj])
          (fun j hj => hs2_pres j (by omega) (by omega) (by omega))
        exact ⟨_, LSBigStep.seq hs1 (LSBigStep.seq (LSBigStep.setConst (base + 4) 1 s1)
            (LSBigStep.ifEqTrue (show s2 (base + 6) = s2 (base + 4) by rw [hs2_bit, hlook, hs2_one]; rfl)
              (LSBigStep.setConst base n1 s2))),
          by dsimp only [lsExecInstr]; simp only [hlook, ↓reduceIte, hvalid.1.2]; exact h1,
          h2, h3, h4, fun j hj => by dsimp only [lsExecInstr]; exact h5 j hj, h6⟩
  | halt _ =>
      exact ⟨rg, LSBigStep.skip rg, hPC, hBM, rfl, rfl, hRegs, fun _ _ => rfl⟩

/-- Exact big-step specification of `stmtInlineLS`: simulates `M` on virtual word `v` for
`M.configCount v.length` steps, storing `1` in `rOut` iff `M` halts accepting (`true`) and `0`
otherwise, while preserving every register `< base` other than `rOut`. -/
theorem stmtInlineLS_spec {M : LSMachine} (hM : M.WellFormed) {base rVLen rOut r B : Nat}
    {x v : Word} {rg : Nat → Nat} {vBitStmt : Nat → Nat → Nat → LSStmt} {initReg0? : Option Nat}
    (hVL : rVLen < base) (hO : rOut < base)
    (hr : base + 7 + M.numRegs ≤ r) (hvr : ValidRegs B r rg)
    (hB : inlineLSBound M v.length ≤ B) (hVLen : rg rVLen = v.length)
    (hInit0 : ∀ rI, initReg0? = some rI →
      rI < base ∧ 1 ≤ M.numRegs ∧ rg rI < lsRegBound M.spaceExp v.length)
    (hvBit : ∀ (idxReg : Nat) (st : Nat → Nat), idxReg < M.numRegs → ValidRegs B r st →
      (∀ j < base, st j = rg j) →
      ∃ st', LSBigStep r B x (vBitStmt (base + 7 + M.numRegs) (base + 7 + idxReg) (base + 6)) st st' ∧
        st' (base + 6) = (if OracleCircuit.lookup v (st (base + 7 + idxReg)) then 1 else 0) ∧
        ∀ j < base + 7 + M.numRegs, j ≠ base + 6 → st' j = st j) :
    let initRegs : Nat → Nat := match initReg0? with | none => zeroRegs | some rI => reg0Init (rg rI)
    let c0 := encodeCfg (lsRegBound M.spaceExp v.length) M.numRegs 0 initRegs
    ∃ rg', LSBigStep r B x (stmtInlineLS M base rVLen vBitStmt initReg0? rOut) rg rg' ∧
      rg' rOut =
        (if lsIsHaltWith M.prog M.numRegs (lsRegBound M.spaceExp v.length)
              (lsRunCfg M.prog M.numRegs (lsRegBound M.spaceExp v.length) v c0 (M.configCount v.length)) true
         then 1 else 0) ∧
      ∀ j < base, j ≠ rOut → rg' j = rg j := by
  intro initRegs c0
  let B_M := lsRegBound M.spaceExp v.length
  have hBM_pos : 0 < B_M := lsRegBound_pos M.spaceExp v.length
  have hBM_sq : B_M * B_M < B := by
    dsimp only [inlineLSBound] at hB
    have : B_M * B_M + 1 ≤ B :=
      le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hB
    omega
  have hBM_lt : B_M < B := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right B_M hBM_pos) hBM_sq
  have hCC_lt : M.configCount v.length < B := by
    dsimp only [inlineLSBound] at hB
    have : M.configCount v.length + 1 ≤ B :=
      le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hB
    omega
  have hPL_lt : M.prog.length < B := by
    dsimp only [inlineLSBound] at hB
    have : M.prog.length + 1 ≤ B := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hB
    omega
  have hB0 : 0 < B := by omega
  have hB2 : 2 ≤ B := by
    have : 2 ≤ B_M := by
      dsimp only [B_M, lsRegBound]
      calc 2 = 2 ^ 1 := (Nat.pow_one 2).symm
        _ ≤ (v.length + 2) ^ 1 := Nat.pow_le_pow_left (by omega) 1
        _ ≤ (v.length + 2) ^ M.spaceExp := Nat.pow_le_pow_right (by omega) hM.2.1
    omega
  have hvl2_lt : v.length + 2 < B := by
    have h1 : v.length + 2 ≤ B_M := by
      dsimp only [B_M, lsRegBound]
      calc v.length + 2 = (v.length + 2) ^ 1 := (Nat.pow_one _).symm
        _ ≤ (v.length + 2) ^ M.spaceExp := Nat.pow_le_pow_right (by omega) hM.2.1
    omega
  -- Setup phase: rB := (vLen + 2) ^ spaceExp, rSteps := prog.length * rB ^ numRegs, rPC := 0, rReg := initRegs
  let s1 := updateReg r B rg (base + 4) (rg rVLen)
  let s2 := updateReg r B s1 (base + 4) (s1 (base + 4) + 1)
  let s3 := updateReg r B s2 (base + 4) (s2 (base + 4) + 1)
  have hs3_4 : s3 (base + 4) = v.length + 2 := by
    have hs1 : s1 (base + 4) = v.length := by
      dsimp only [s1]; rw [updateReg_same (by omega), hVLen, Nat.mod_eq_of_lt (by omega)]
    have hs2 : s2 (base + 4) = v.length + 1 := by
      dsimp only [s2]; rw [updateReg_same (by omega), hs1, Nat.mod_eq_of_lt (by omega)]
    dsimp only [s3]; rw [updateReg_same (by omega), hs2, Nat.mod_eq_of_lt hvl2_lt]
  have hs3_lt : ∀ j < base, s3 j = rg j := fun j hj => by
    dsimp only [s3, s2, s1]; rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega)]
  obtain ⟨s4, hp4, hs4_1, hs4_p⟩ := stmtPowConst_spec (r := r) (B := B) (x := x) (rg := s3)
    (rBase := base + 4) (rOut := base + 1) (by omega) (by omega) hB2 M.spaceExp
    (by rw [hs3_4]; exact hBM_lt)
  have hs4_B : s4 (base + 1) = B_M := by rw [hs4_1, hs3_4]; rfl
  have hpowN_lt : B_M ^ M.numRegs < B := by
    have h1 : B_M ^ M.numRegs ≤ M.prog.length * B_M ^ M.numRegs :=
      Nat.le_mul_of_pos_left _ hM.1
    exact Nat.lt_of_le_of_lt h1 hCC_lt
  obtain ⟨s5, hp5, hs5_2, hs5_p⟩ := stmtPowConst_spec (r := r) (B := B) (x := x) (rg := s4)
    (rBase := base + 1) (rOut := base + 2) (by omega) (by omega) hB2 M.numRegs
    (by rw [hs4_B]; exact hpowN_lt)
  let s6 := updateReg r B s5 (base + 4) M.prog.length
  let s7 := updateReg r B s6 (base + 2) (s6 (base + 2) * s6 (base + 4))
  let s8 := updateReg r B s7 base 0
  have hs8_B : s8 (base + 1) = B_M := by
    dsimp only [s8, s7, s6]
    rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega),
      hs5_p (base + 1) (by omega), hs4_B]
  have hs8_S : s8 (base + 2) = M.configCount v.length := by
    dsimp only [s8, s7, s6]
    rw [updateReg_ne (by omega), updateReg_same (by omega),
      updateReg_ne (by omega), hs5_2, hs4_B, updateReg_same (by omega), Nat.mod_eq_of_lt hPL_lt,
      Nat.mul_comm]
    change M.configCount v.length % B = M.configCount v.length
    exact Nat.mod_eq_of_lt hCC_lt
  have hs8_PC : s8 base = 0 := by dsimp only [s8]; rw [updateReg_same (by omega), Nat.zero_mod]
  have hs8_lt : ∀ j < base, s8 j = rg j := fun j hj => by
    dsimp only [s8, s7, s6]
    rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega),
      hs5_p j (by omega), hs4_p j (by omega), hs3_lt j hj]
  obtain ⟨s9, hz9, hs9_z, hs9_p⟩ := stmtZeroRange_spec (r := r) (B := B) (x := x) (rg := s8)
    (start := base + 7) M.numRegs hr
  have hinitValid : ValidRegs B_M M.numRegs initRegs := by
    rcases initReg0? with _ | rI
    · exact validRegs_zeroRegs hBM_pos
    · obtain ⟨_, hr1, hlt⟩ := hInit0 rI rfl
      exact validRegs_reg0Init hr1 hlt
  have hsetupInit : ∃ s10,
      LSBigStep r B x (stmtInitReg0 base M.numRegs initReg0?) s9 s10 ∧
      s10 base = 0 ∧ s10 (base + 1) = B_M ∧ s10 (base + 2) = M.configCount v.length ∧
      (∀ j < M.numRegs, s10 (base + 7 + j) = initRegs j) ∧
      (∀ j < base, s10 j = rg j) := by
    dsimp only [stmtInitReg0, initRegs]
    rcases initReg0? with _ | rI
    · refine ⟨s9, LSBigStep.skip s9,
        by rw [hs9_p base (by omega), hs8_PC],
        by rw [hs9_p (base + 1) (by omega), hs8_B],
        by rw [hs9_p (base + 2) (by omega), hs8_S],
        fun j hj => by rw [hs9_z j hj]; rfl,
        fun j hj => by rw [hs9_p j (by omega), hs8_lt j hj]⟩
    · obtain ⟨hrI_lt, hr1, hrI_BM⟩ := hInit0 rI rfl
      have hpos : 0 < M.numRegs := by omega
      simp only [hpos, ↓reduceIte]
      let s10 := updateReg r B s9 (base + 7) (s9 rI)
      refine ⟨s10, LSBigStep.copy (base + 7) rI s9,
        by dsimp only [s10]; rw [updateReg_ne (by omega), hs9_p base (by omega), hs8_PC],
        by dsimp only [s10]; rw [updateReg_ne (by omega), hs9_p (base + 1) (by omega), hs8_B],
        by dsimp only [s10]; rw [updateReg_ne (by omega), hs9_p (base + 2) (by omega), hs8_S],
        ?_,
        fun j hj => by dsimp only [s10]; rw [updateReg_ne (by omega), hs9_p j (by omega), hs8_lt j hj]⟩
      intro j hj
      dsimp only [s10]
      cases j with
      | zero =>
          rw [Nat.add_zero, updateReg_same (by omega), hs9_p rI (by omega), hs8_lt rI hrI_lt,
            Nat.mod_eq_of_lt (Nat.lt_trans hrI_BM hBM_lt)]
          rfl
      | succ j' =>
          rw [updateReg_ne (by omega), hs9_z (j' + 1) hj]; rfl
  obtain ⟨s10, hInitStep, hs10_PC, hs10_B, hs10_S, hs10_R, hs10_lt⟩ := hsetupInit
  have hPreStep : LSBigStep r B x
      (stmtSeqList [.copy (base + 4) rVLen, .inc (base + 4), .inc (base + 4),
        stmtPowConst (base + 4) (base + 1) M.spaceExp,
        stmtPowConst (base + 1) (base + 2) M.numRegs,
        .setConst (base + 4) M.prog.length,
        .mul (base + 2) (base + 2) (base + 4),
        .setConst base 0, stmtZeroRange (base + 7) M.numRegs, stmtInitReg0 base M.numRegs initReg0?]) rg s10 :=
    LSBigStep.seq (LSBigStep.copy _ _ rg) (LSBigStep.seq (LSBigStep.inc _ s1)
      (LSBigStep.seq (LSBigStep.inc _ s2) (LSBigStep.seq hp4 (LSBigStep.seq hp5
        (LSBigStep.seq (LSBigStep.setConst _ _ s5) (LSBigStep.seq (LSBigStep.mul _ _ _ s6)
          (LSBigStep.seq (LSBigStep.setConst _ _ s7) (LSBigStep.seq hz9 hInitStep))))))))
  have hvr10 : ValidRegs B r s10 := hPreStep.validRegs hB0 hvr
  -- Loop invariant tracking `lsRunState M.prog M.numRegs B_M v (0, initRegs) i`
  let stepStmt := stmtDispatchPC base (base + 4) (stmtExecLSInstr M base rVLen vBitStmt) 0 M.prog
  let Inv : Nat → (Nat → Nat) → Prop := fun i st =>
    let cur := lsRunState M.prog M.numRegs B_M v (0, initRegs) i
    ValidRegs B r st ∧ cur.1 < M.prog.length ∧ ValidRegs B_M M.numRegs cur.2 ∧
      st base = cur.1 ∧ st (base + 1) = B_M ∧
      (∀ j < M.numRegs, st (base + 7 + j) = cur.2 j) ∧
      (∀ j < base, st j = rg j)
  obtain ⟨sEnd, hLoop, _, _, hInvEnd⟩ := lsBigStep_forLt (r := r) (B := B) (x := x)
    (rI := base + 3) (rBound := base + 2) (body := stepStmt)
    (by omega) (by omega) Inv s10 (by rw [hs10_S]; exact hCC_lt)
    ⟨validRegs_updateReg hB0 hvr10 _ _, hM.1, hinitValid,
      by rw [updateReg_ne (by omega), hs10_PC]; rfl,
      by rw [updateReg_ne (by omega), hs10_B],
      fun j hj => by rw [updateReg_ne (by omega), hs10_R j hj]; rfl,
      fun j hj => by rw [updateReg_ne (by omega), hs10_lt j hj]⟩
    (fun i st _ hi_st hb_st ⟨hvr_st, hpc_cur, hsim_cur, hst_PC, hst_B, hst_R, hst_lt⟩ => by
      let cur := lsRunState M.prog M.numRegs B_M v (0, initRegs) i
      have hcur_succ : lsRunState M.prog M.numRegs B_M v (0, initRegs) (i + 1) =
          lsStepState M.prog M.numRegs B_M v cur := by
        rw [lsRunState_add]; rfl
      have hget : ∃ ins, M.prog[cur.1]? = some ins := by
        rw [List.getElem?_eq_getElem hpc_cur]; exact ⟨_, rfl⟩
      obtain ⟨ins, hins⟩ := hget
      have hinsMem : ins ∈ M.prog := List.mem_of_getElem? hins
      have hstep_eq : lsStepState M.prog M.numRegs B_M v cur =
          lsExecInstr M.prog.length M.numRegs B_M v cur.1 cur.2 ins := by
        dsimp only [lsStepState]; rw [hins]
      have hArm : ∀ u, (∀ j, j ≠ base + 4 → u j = st j) → u (base + 4) = 0 + cur.1 →
          ∃ u', LSBigStep r B x (stmtExecLSInstr M base rVLen vBitStmt ins) u u' ∧
            ValidRegs B r u' ∧ u' base = (lsStepState M.prog M.numRegs B_M v cur).1 ∧
            u' (base + 1) = B_M ∧ u' (base + 2) = st (base + 2) ∧ u' (base + 3) = st (base + 3) ∧
            (∀ j < M.numRegs, u' (base + 7 + j) = (lsStepState M.prog M.numRegs B_M v cur).2 j) ∧
            (∀ j < base, u' j = rg j) := by
        intro u hu hu4
        have hvru : ValidRegs B r u := fun j => by
          by_cases hj : j = base + 4
          · subst hj
            exact ⟨fun _ => by rw [hu4, Nat.zero_add]; exact Nat.lt_trans hpc_cur hPL_lt,
              fun h => absurd (show base + 4 < r by omega) (Nat.not_lt.mpr h)⟩
          · rw [hu j hj]; exact hvr_st j
        obtain ⟨u', huStep, h1, h2, h3, h4, h5, h6⟩ :=
          stmtExecLSInstr_spec hM hVL hr hB hinsMem
            (fun idxReg hidx => hvBit idxReg u hidx hvru (fun j hj => by rw [hu j (by omega), hst_lt j hj]))
            hpc_cur hsim_cur hvru
            (by rw [hu base (by omega), hst_PC])
            (by rw [hu (base + 1) (by omega), hst_B])
            (by rw [hu rVLen (by omega), hst_lt rVLen hVL, hVLen])
            (fun j hj => by rw [hu (base + 7 + j) (by omega), hst_R j hj])
        refine ⟨u', huStep, huStep.validRegs hB0 hvru, by rw [hstep_eq]; exact h1, h2,
          by rw [h3, hu (base + 2) (by omega)], by rw [h4, hu (base + 3) (by omega)],
          fun j hj => by rw [hstep_eq]; exact h5 j hj,
          fun j hj => by rw [h6 j hj, hu j (by omega), hst_lt j hj]⟩
      obtain ⟨st₁, hStep, hvr₁, hPC₁, hB₁, hS₁, hI₁, hR₁, hLT₁⟩ :=
        stmtDispatchPC_spec (r := r) (B := B) (x := x) (rPC := base) (rTmp := base + 4)
          (mkArm := stmtExecLSInstr M base rVLen vBitStmt) (by omega) (by omega)
          0 M.prog st cur.1 ins (by omega) hpc_cur hins (by rw [hst_PC, Nat.zero_add])
          (fun u hu hu4 => let ⟨u', h, _⟩ := hArm u hu hu4; ⟨u', h, trivial⟩)
          _ hArm
      have hcur1_ok := lsExecInstr_valid hBM_pos v hpc_cur hsim_cur ins
      refine ⟨st₁, hStep, by rw [hI₁, hi_st], by rw [hS₁, hb_st],
        validRegs_updateReg hB0 hvr₁ _ _,
        by rw [hcur_succ, hstep_eq]; exact hcur1_ok.1,
        by rw [hcur_succ, hstep_eq]; exact hcur1_ok.2,
        by rw [updateReg_ne (by omega), hPC₁, hcur_succ],
        by rw [updateReg_ne (by omega), hB₁],
        fun j hj => by rw [updateReg_ne (by omega), hR₁ j hj, hcur_succ],
        fun j hj => by rw [updateReg_ne (by omega), hLT₁ j hj]⟩)
  -- Final readout of `lsIsHaltWith ... true`
  let stFinal := lsRunState M.prog M.numRegs B_M v (0, initRegs) (M.configCount v.length)
  have hInvF : Inv (M.configCount v.length) sEnd := hs10_S ▸ hInvEnd
  have hEndPC : sEnd base = stFinal.1 := hInvF.2.2.2.1
  have hEndPCLt : stFinal.1 < M.prog.length := hInvF.2.1
  have hEndLT : ∀ j < base, sEnd j = rg j := hInvF.2.2.2.2.2.2
  have hRunCfg : lsRunCfg M.prog M.numRegs B_M v (encodeCfg B_M M.numRegs 0 initRegs) (M.configCount v.length) =
      encodeCfg B_M M.numRegs stFinal.1 stFinal.2 :=
    lsRunCfg_encodeCfg M.prog M.numRegs B_M hBM_pos v (M.configCount v.length) hM.1 hinitValid
  have hgetF : ∃ ins, M.prog[stFinal.1]? = some ins := by
    rw [List.getElem?_eq_getElem hEndPCLt]; exact ⟨_, rfl⟩
  obtain ⟨insF, hinsF⟩ := hgetF
  let isHaltTrue : LSInstr → Bool := fun ins => match ins with | .halt true => true | _ => false
  have hHaltEq : lsIsHaltWith M.prog M.numRegs B_M
      (lsRunCfg M.prog M.numRegs B_M v (encodeCfg B_M M.numRegs 0 initRegs) (M.configCount v.length)) true =
      isHaltTrue insF := by
    rw [hRunCfg]
    dsimp only [lsIsHaltWith, isHaltTrue]
    rw [pcOf_encodeCfg hBM_pos, hinsF]
    cases insF with
    | halt b => cases b <;> rfl
    | _ => rfl
  let readMkArm : LSInstr → LSStmt :=
    fun ins => if ins = .halt true then .setConst rOut 1 else .setConst rOut 0
  have hReadArm : ∀ u, (∀ j, j ≠ base + 4 → u j = sEnd j) → u (base + 4) = 0 + stFinal.1 →
      ∃ rg', LSBigStep r B x (readMkArm insF) u rg' ∧
        rg' rOut = (if isHaltTrue insF then 1 else 0) ∧
        ∀ j < base, j ≠ rOut → rg' j = rg j := by
    intro u hu _
    dsimp only [readMkArm, isHaltTrue]
    by_cases h : insF = .halt true
    · subst h
      exact ⟨updateReg r B u rOut 1, LSBigStep.setConst rOut 1 u,
        by rw [updateReg_same (by omega), Nat.mod_eq_of_lt (by omega)]; rfl,
        fun j hj hje => by rw [updateReg_ne hje, hu j (by omega), hEndLT j hj]⟩
    · have hf : (match insF with | .halt true => true | _ => false) = false := by
        cases insF with
        | halt b =>
            cases b with
            | false => rfl
            | true => exact absurd rfl h
        | _ => rfl
      simp only [h, ↓reduceIte]
      exact ⟨updateReg r B u rOut 0, LSBigStep.setConst rOut 0 u,
        by rw [updateReg_same (by omega), Nat.zero_mod]; rfl,
        fun j hj hje => by rw [updateReg_ne hje, hu j (by omega), hEndLT j hj]⟩
  obtain ⟨rgFinal, hReadStep, hOutFinal, hPresFinal⟩ :=
    stmtDispatchPC_spec (r := r) (B := B) (x := x) (rPC := base) (rTmp := base + 4)
      (mkArm := readMkArm) (by omega) (by omega) 0 M.prog sEnd stFinal.1 insF (by omega) hEndPCLt hinsF
      (by rw [hEndPC, Nat.zero_add])
      (fun u hu hu4 => let ⟨rg', h, _⟩ := hReadArm u hu hu4; ⟨rg', h, trivial⟩)
      _ hReadArm
  refine ⟨rgFinal, ?_, ?_, hPresFinal⟩
  · -- Assemble full `stmtInlineLS` derivation
    dsimp only [stmtInlineLS, stmtSeqList]
    exact LSBigStep.seq (LSBigStep.copy _ _ rg) (LSBigStep.seq (LSBigStep.inc _ s1)
      (LSBigStep.seq (LSBigStep.inc _ s2) (LSBigStep.seq hp4 (LSBigStep.seq hp5
        (LSBigStep.seq (LSBigStep.setConst _ _ s5) (LSBigStep.seq (LSBigStep.mul _ _ _ s6)
          (LSBigStep.seq (LSBigStep.setConst _ _ s7) (LSBigStep.seq hz9
            (LSBigStep.seq hInitStep (LSBigStep.seq hLoop hReadStep))))))))))
  · dsimp only [c0]; rw [hHaltEq]; exact hOutFinal

/-- Polynomial exponent bound showing `inlineLSBound M (pl.eval n) ≤ lsRegBound K n` for all `n`. -/
theorem exists_exp_inlineLSBound (M : LSMachine) (pl : PolyLen) :
    ∃ K : Nat, 1 ≤ K ∧ ∀ n : Nat, inlineLSBound M (pl.eval n) ≤ lsRegBound K n := by
  let e := pl.boundExp; let K1 := Nat.log2 (lsProgMaxConst M.prog + 1) + 1
  let K2 := Nat.log2 (M.prog.length + 1) + 1; let K3 := 2 + 2 * (e + 1) * M.spaceExp
  let K4 := Nat.log2 (M.prog.length + 1) + 1 + (e + 1) * M.spaceExp * M.numRegs
  refine ⟨max 1 (max K1 (max K2 (max K3 K4))), le_max_left _ _, fun n => ?_⟩
  have hpl2 : pl.eval n + 2 ≤ (n + 2) ^ (e + 1) := by
    have hpl : pl.eval n < (n + 2) ^ e := pl.eval_lt_regBound n
    have hge2 : 2 ≤ n + 2 := by omega
    have hpos : 1 ≤ (n + 2) ^ e := Nat.pow_pos (by omega)
    have hmul : 2 * (n + 2) ^ e ≤ (n + 2) ^ e * (n + 2) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hge2
    rw [Nat.pow_succ]; omega
  have hBM : lsRegBound M.spaceExp (pl.eval n) ≤ (n + 2) ^ ((e + 1) * M.spaceExp) := by
    calc (pl.eval n + 2) ^ M.spaceExp ≤ ((n + 2) ^ (e + 1)) ^ M.spaceExp := Nat.pow_le_pow_left hpl2 _
      _ = (n + 2) ^ ((e + 1) * M.spaceExp) := (Nat.pow_mul _ _ _).symm
  have hK1 : lsProgMaxConst M.prog + 1 ≤ lsRegBound K1 n := Nat.le_of_lt (lt_base_pow_succ_log2 _ n)
  have hK2 : M.prog.length + 1 ≤ lsRegBound K2 n := Nat.le_of_lt (lt_base_pow_succ_log2 _ n)
  have hK3 : lsRegBound M.spaceExp (pl.eval n) * lsRegBound M.spaceExp (pl.eval n) + 1 ≤ lsRegBound K3 n := by
    have hsq : lsRegBound M.spaceExp (pl.eval n) * lsRegBound M.spaceExp (pl.eval n) ≤
        (n + 2) ^ (2 * (e + 1) * M.spaceExp) := by
      calc _ ≤ (n + 2) ^ ((e + 1) * M.spaceExp) * (n + 2) ^ ((e + 1) * M.spaceExp) := Nat.mul_le_mul hBM hBM
        _ = (n + 2) ^ (2 * (e + 1) * M.spaceExp) := by rw [← Nat.pow_add]; congr 1; ring
    have h2 : 2 * (n + 2) ^ (2 * (e + 1) * M.spaceExp) ≤ lsRegBound K3 n := by
      dsimp only [K3, lsRegBound]; rw [Nat.pow_add]
      exact Nat.mul_le_mul_right _ (le_trans (by decide : 2 ≤ 2 ^ 2) (Nat.pow_le_pow_left (by omega) 2))
    have hpos : 1 ≤ (n + 2) ^ (2 * (e + 1) * M.spaceExp) := Nat.pow_pos (by omega); omega
  have hK4 : M.configCount (pl.eval n) + 1 ≤ lsRegBound K4 n := by
    have hpow : (lsRegBound M.spaceExp (pl.eval n)) ^ M.numRegs ≤ (n + 2) ^ ((e + 1) * M.spaceExp * M.numRegs) := by
      calc _ ≤ ((n + 2) ^ ((e + 1) * M.spaceExp)) ^ M.numRegs := Nat.pow_le_pow_left hBM _
        _ = (n + 2) ^ ((e + 1) * M.spaceExp * M.numRegs) := (Nat.pow_mul _ _ _).symm
    have hcc : M.configCount (pl.eval n) + 1 ≤
        (M.prog.length + 1) * (n + 2) ^ ((e + 1) * M.spaceExp * M.numRegs) := by
      dsimp only [LSMachine.configCount, lsConfigCount]
      have hpos : 1 ≤ (n + 2) ^ ((e + 1) * M.spaceExp * M.numRegs) := Nat.pow_pos (by omega)
      have := Nat.mul_le_mul_left M.prog.length hpow; rw [Nat.add_mul, Nat.one_mul]; omega
    exact le_trans hcc (Nat.le_of_lt (poly_lt_regBound (M.prog.length + 1) _ n))
  exact max_le (le_trans hK1 (lsRegBound_mono (by omega) n)) (max_le (le_trans hK2 (lsRegBound_mono (by omega) n))
    (max_le (le_trans hK3 (lsRegBound_mono (by omega) n)) (le_trans hK4 (lsRegBound_mono (by omega) n))))

/-- If `M` halts with Boolean answer `b`, then `lsIsHaltWith ... true = b`. -/
theorem lsIsHaltWith_true_eq_of_halts {prog : List LSInstr} {r B c : Nat} {b : Bool}
    (h : lsIsHaltWith prog r B c b = true) :
    lsIsHaltWith prog r B c true = b := by
  dsimp only [lsIsHaltWith] at h ⊢
  cases hp : prog[pcOf B r c]? with
  | none => rw [hp] at h; cases h
  | some ins =>
      rw [hp] at h
      cases ins with
      | halt b' => cases b' <;> cases b <;> simp_all
      | _ => cases h

/-! ## Section 2: Fiber Probe, Lagrange, & DFT `LSStmt` Engine -/

private theorem lsBigStep_seqList_append {r B : Nat} {x : Word}
    (xs ys : List LSStmt) {rg₀ rg₁ rg₂ : Nat → Nat}
    (hxs : xs ≠ []) (hys : ys ≠ [])
    (h1 : LSBigStep r B x (stmtSeqList xs) rg₀ rg₁)
    (h2 : LSBigStep r B x (stmtSeqList ys) rg₁ rg₂) :
    LSBigStep r B x (stmtSeqList (xs ++ ys)) rg₀ rg₂ := by
  induction xs generalizing rg₀ with
  | nil => exact absurd rfl hxs
  | cons a rest ih =>
      cases rest with
      | nil =>
          cases ys with
          | nil => exact absurd rfl hys
          | cons y ys' => dsimp only [stmtSeqList] at h1 ⊢; exact LSBigStep.seq h1 h2
      | cons b rest' =>
          cases ys with
          | nil => exact absurd rfl hys
          | cons y ys' =>
              dsimp only [stmtSeqList] at h1 ⊢
              cases h1 with
              | seq ha hb => exact LSBigStep.seq ha (ih (by simp) hb)

private theorem list_bool_eq_iff_lookup {u v : Word} {L : Nat}
    (hu : u.length = L) (hv : v.length = L) :
    u = v ↔ ∀ j < L, OracleCircuit.lookup u j = OracleCircuit.lookup v j := by
  constructor
  · intro h j _; rw [h]
  · intro h
    refine List.ext_getElem (hu.trans hv.symm) fun j hj1 _ => ?_
    have hlk := h j (by omega)
    dsimp only [OracleCircuit.lookup] at hlk
    simpa [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem (by omega : j < v.length)] using hlk

/-- Helper running `stmtInlineLS Mf` on the virtual tuple packet `encodeTuplePacket x k f r₀ code`
for an input index `rg rIdx < redLen vLen`, returning the `j`-th output bit of `red v`. -/
private theorem stmtInlinePacket_spec
    {red : Word → Word} {redLen : Nat → Nat} {Mf : LSMachine}
    (hMf : Mf.WellFormed) (hr1f : 1 ≤ Mf.numRegs)
    (hbf : ∀ n, redLen n ≤ lsRegBound Mf.spaceExp n)
    (hspecf : ∀ w i, i < redLen w.length →
      lsHaltsWithFrom Mf w i (OracleCircuit.lookup (red w) i))
    {sub rK rF rR rVLen rC rIdx rOut r B : Nat} {x : Word} {rg : Nat → Nat}
    (hK : rK < sub) (hF : rF < sub) (hR : rR < sub) (hVL : rVLen < sub)
    (hC : rC < sub) (hI : rIdx < sub) (hO : rOut < sub)
    (hr : sub + 7 + Mf.numRegs + 8 ≤ r) (hvr : ValidRegs B r rg)
    (hVL_eq : rg rVLen = (2 * rg rR + 2) * rg rK + rg rR + 3 + x.length)
    (hIdx_lt : rg rIdx < redLen (rg rVLen))
    (hBMf : inlineLSBound Mf (rg rVLen) ≤ B)
    (hBPkt : (2 * rg rR + 2) * rg rK + rg rR + 4 ≤ B) :
    ∃ rg', LSBigStep r B x
        (stmtInlineLS Mf sub rVLen (fun sb sIdx sOut => stmtTuplePacketBit sb rK rF rR rC sIdx sOut)
          (some rIdx) rOut) rg rg' ∧
      rg' rOut =
        (if OracleCircuit.lookup (red (encodeTuplePacket x (rg rK) (rg rF) (rg rR) (rg rC))) (rg rIdx)
         then 1 else 0) ∧
      ∀ j < sub, j ≠ rOut → rg' j = rg j := by
  let v := encodeTuplePacket x (rg rK) (rg rF) (rg rR) (rg rC)
  have hvlen : v.length = rg rVLen := by rw [encodeTuplePacket_length, hVL_eq]
  have hIdx_v : rg rIdx < redLen v.length := by rwa [hvlen]
  have hIdx_BM : rg rIdx < lsRegBound Mf.spaceExp v.length := lt_of_lt_of_le hIdx_v (hbf v.length)
  obtain ⟨rg', hStep, hOut, hPres⟩ := stmtInlineLS_spec hMf (base := sub) (rVLen := rVLen)
    (rOut := rOut) (r := r) (B := B) (x := x) (v := v) (rg := rg)
    (vBitStmt := fun sb sIdx sOut => stmtTuplePacketBit sb rK rF rR rC sIdx sOut) (initReg0? := some rIdx)
    hVL hO (by omega) hvr (by rwa [hvlen]) hvlen.symm
    (fun rI hrI => by cases hrI; exact ⟨hI, hr1f, hIdx_BM⟩)
    (fun idxReg st hidx hvrs hst_lt => by
      obtain ⟨st', hPB, hPO, hPP⟩ := stmtTuplePacketBit_spec (base := sub + 7 + Mf.numRegs)
        (rK := rK) (rF := rF) (rR := rR) (rCode := rC)
        (rIdx := sub + 7 + idxReg) (rOut := sub + 6) (r := r) (B := B) (x := x) (rg := st)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        hvrs (by rw [hst_lt rR hR, hst_lt rK hK]; exact hBPkt)
      rw [hst_lt rK hK, hst_lt rF hF, hst_lt rR hR, hst_lt rC hC] at hPO
      exact ⟨st', hPB, hPO, fun j hj hne => hPP j hj hne⟩)
  refine ⟨rg', hStep, ?_, hPres⟩
  have henc_v := encodeCfg_reg0Init (B := lsRegBound Mf.spaceExp v.length) (r := Mf.numRegs) hr1f hIdx_BM
  have htrue : lsIsHaltWith Mf.prog Mf.numRegs (lsRegBound Mf.spaceExp v.length)
      (lsRunCfg Mf.prog Mf.numRegs (lsRegBound Mf.spaceExp v.length) v
        (encodeCfg (lsRegBound Mf.spaceExp v.length) Mf.numRegs 0 (reg0Init (rg rIdx)))
        (Mf.configCount v.length)) true = OracleCircuit.lookup (red v) (rg rIdx) := by
    rw [henc_v]; exact lsIsHaltWith_true_eq_of_halts (hspecf v (rg rIdx) hIdx_v)
  dsimp only at hOut
  rw [hOut, htrue]

/-- `LSStmt` testing whether `red (pkt c₁) = red (pkt c₂)` bit-by-bit using `19 + Mf.numRegs`
scratch registers at `base .. base + 18 + Mf.numRegs`. -/
def stmtTupleFiberEq (Mf : LSMachine) (rK rF rR rVLen rRedLen rC1 rC2 rOut base : Nat) : LSStmt :=
  let rIdx := base; let rBit1 := base + 1; let rBit2 := base + 2; let rOk := base + 3
  let sub := base + 4
  let vBit (rv : Nat) : Nat → Nat → Nat → LSStmt :=
    fun sb sIdx sOut => stmtTuplePacketBit sb rK rF rR rv sIdx sOut
  stmtSeqList
    [ .setConst rOk 1,
      stmtForLt rIdx rRedLen
        (stmtSeqList
          [ stmtInlineLS Mf sub rVLen (vBit rC1) (some rIdx) rBit1,
            stmtInlineLS Mf sub rVLen (vBit rC2) (some rIdx) rBit2,
            .ifEq rBit1 rBit2 .skip (.setConst rOk 0) ]),
      .copy rOut rOk ]

/-- Generalized structural validity of `stmtTupleFiberEq` above `minB`. -/
theorem stmtTupleFiberEq_valid_above {Mf : LSMachine} (hMf : Mf.WellFormed)
    {rK rF rR rVLen rRedLen rC1 rC2 rOut base r minB : Nat}
    (hK : rK < base) (hF : rF < base) (hR : rR < base) (hVL : rVLen < base)
    (hRL : rRedLen < base) (hC1 : rC1 < base) (hC2 : rC2 < base) (hO : rOut < base)
    (hr : base + 19 + Mf.numRegs ≤ r) (hmO : minB ≤ rOut) (hmB : minB ≤ base) :
    (stmtTupleFiberEq Mf rK rF rR rVLen rRedLen rC1 rC2 rOut base).valid r minB = true := by
  have hIn (rv : Nat) (hrv : rv < base) (rBOut : Nat) (hBO1 : rBOut < base + 4) (hBO2 : base ≤ rBOut) :
      (stmtInlineLS Mf (base + 4) rVLen
        (fun sb sIdx sOut => stmtTuplePacketBit sb rK rF rR rv sIdx sOut)
        (some base) rBOut).valid r base = true :=
    stmtInlineLS_valid_above hMf (by omega) hBO1 (by omega) hBO2 (fun rI hrI => by cases hrI; omega)
      (fun _ _ => stmtTuplePacketBit_valid_above (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
      (by omega)
  have hr1 : 1 ≤ r := by omega
  dsimp only [stmtTupleFiberEq]
  refine stmtSeqList_valid _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · simp [LSStmt.valid]; omega
  · refine LSStmt.valid_mono le_rfl hmB _
      (stmtForLt_valid (base := base) (by omega) (le_refl base) (by omega) (stmtSeqList_valid _ fun s' hs' => ?_))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl
    · exact hIn rC1 hC1 (base + 1) (by omega) (by omega)
    · exact hIn rC2 hC2 (base + 2) (by omega) (by omega)
    · simp [LSStmt.valid, hr1]; omega
  · simp [LSStmt.valid]; omega

/-- Big-step specification of `stmtTupleFiberEq`: writes `1` into `rOut` iff `red (pkt c₁) = red (pkt c₂)`. -/
theorem stmtTupleFiberEq_spec {red : Word → Word} {redLen : Nat → Nat} {Mf : LSMachine}
    (hMf : Mf.WellFormed) (hr1f : 1 ≤ Mf.numRegs)
    (hflen : ∀ w, (red w).length = redLen w.length)
    (hbf : ∀ n, redLen n ≤ lsRegBound Mf.spaceExp n)
    (hspecf : ∀ w i, i < redLen w.length →
      lsHaltsWithFrom Mf w i (OracleCircuit.lookup (red w) i))
    {rK rF rR rVLen rRedLen rC1 rC2 rOut base r B : Nat} {x : Word} {rg : Nat → Nat}
    (hK : rK < base) (hF : rF < base) (hR : rR < base) (hVL : rVLen < base)
    (hRL : rRedLen < base) (hC1 : rC1 < base) (hC2 : rC2 < base) (hO : rOut < base)
    (hr : base + 19 + Mf.numRegs ≤ r) (hvr : ValidRegs B r rg) (hB2 : 2 ≤ B)
    (hVL_eq : rg rVLen = (2 * rg rR + 2) * rg rK + rg rR + 3 + x.length)
    (hRL_eq : rg rRedLen = redLen (rg rVLen))
    (hBMf : inlineLSBound Mf (rg rVLen) ≤ B)
    (hBPkt : (2 * rg rR + 2) * rg rK + rg rR + 4 ≤ B) :
    let w1 := red (encodeTuplePacket x (rg rK) (rg rF) (rg rR) (rg rC1))
    let w2 := red (encodeTuplePacket x (rg rK) (rg rF) (rg rR) (rg rC2))
    ∃ rg', LSBigStep r B x (stmtTupleFiberEq Mf rK rF rR rVLen rRedLen rC1 rC2 rOut base) rg rg' ∧
      rg' rOut = (if w1 = w2 then 1 else 0) ∧ ∀ j < base, j ≠ rOut → rg' j = rg j := by
  intro w1 w2
  have hB0 : 0 < B := by omega
  let rIdx := base; let rBit1 := base + 1; let rBit2 := base + 2; let rOk := base + 3; let sub := base + 4
  let s1 := updateReg r B rg rOk 1
  have hs1_ok : s1 rOk = 1 := by dsimp only [s1]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hB2]
  have hs1_lt : ∀ j < base, s1 j = rg j := fun j hj => by dsimp only [s1]; rw [updateReg_ne (by omega)]
  have hvr1 : ValidRegs B r s1 := validRegs_updateReg hB0 hvr _ _
  let Inv : Nat → (Nat → Nat) → Prop := fun i st =>
    ValidRegs B r st ∧
    st rOk = (if ∀ j < i, OracleCircuit.lookup w1 j = OracleCircuit.lookup w2 j then 1 else 0) ∧
    ∀ j < base, st j = rg j
  obtain ⟨s2, hLoop, _, _, hInv⟩ := lsBigStep_forLt (r := r) (B := B) (x := x) (rI := rIdx) (rBound := rRedLen)
    (body := stmtSeqList
      [ stmtInlineLS Mf sub rVLen (fun sb sIdx sOut => stmtTuplePacketBit sb rK rF rR rC1 sIdx sOut) (some rIdx) rBit1,
        stmtInlineLS Mf sub rVLen (fun sb sIdx sOut => stmtTuplePacketBit sb rK rF rR rC2 sIdx sOut) (some rIdx) rBit2,
        .ifEq rBit1 rBit2 .skip (.setConst rOk 0) ])
    (by omega) (by omega) Inv s1 (by rw [hs1_lt rRedLen hRL]; exact (hvr rRedLen).1 (by omega))
    ⟨validRegs_updateReg hB0 hvr1 _ _, by rw [updateReg_ne (by omega), hs1_ok]; simp,
     fun j hj => by rw [updateReg_ne (by omega), hs1_lt j hj]⟩
    (fun i st hilt hi_st hb_st ⟨hvr_st, hok_st, hlt_st⟩ => by
      have hilt' : i < redLen (rg rVLen) := by rw [hs1_lt rRedLen hRL, hRL_eq] at hilt; exact hilt
      obtain ⟨st1, h1, hb1, hp1⟩ := stmtInlinePacket_spec hMf hr1f hbf hspecf
        (sub := sub) (rK := rK) (rF := rF) (rR := rR) (rVLen := rVLen) (rC := rC1)
        (rIdx := rIdx) (rOut := rBit1) (r := r) (B := B) (x := x) (rg := st)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        hvr_st (by rw [hlt_st rVLen hVL, hlt_st rR hR, hlt_st rK hK]; exact hVL_eq)
        (by rw [hi_st, hlt_st rVLen hVL]; exact hilt')
        (by rw [hlt_st rVLen hVL]; exact hBMf) (by rw [hlt_st rR hR, hlt_st rK hK]; exact hBPkt)
      have hvr_st1 : ValidRegs B r st1 := h1.validRegs hB0 hvr_st
      have hst1_lt : ∀ j < base, st1 j = rg j := fun j hj => by rw [hp1 j (by omega) (by omega), hlt_st j hj]
      have hst1_i : st1 rIdx = i := by rw [hp1 rIdx (by omega) (by omega), hi_st]
      have hst1_b1 : st1 rBit1 = (if OracleCircuit.lookup w1 i then 1 else 0) := by
        simpa only [hlt_st rK hK, hlt_st rF hF, hlt_st rR hR, hlt_st rC1 hC1, hi_st] using hb1
      obtain ⟨st2, h2, hb2, hp2⟩ := stmtInlinePacket_spec hMf hr1f hbf hspecf
        (sub := sub) (rK := rK) (rF := rF) (rR := rR) (rVLen := rVLen) (rC := rC2)
        (rIdx := rIdx) (rOut := rBit2) (r := r) (B := B) (x := x) (rg := st1)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        hvr_st1 (by rw [hst1_lt rVLen hVL, hst1_lt rR hR, hst1_lt rK hK]; exact hVL_eq)
        (by rw [hst1_i, hst1_lt rVLen hVL]; exact hilt')
        (by rw [hst1_lt rVLen hVL]; exact hBMf) (by rw [hst1_lt rR hR, hst1_lt rK hK]; exact hBPkt)
      have hvr_st2 : ValidRegs B r st2 := h2.validRegs hB0 hvr_st1
      have hst2_lt : ∀ j < base, st2 j = rg j := fun j hj => by rw [hp2 j (by omega) (by omega), hst1_lt j hj]
      have hst2_i : st2 rIdx = i := by rw [hp2 rIdx (by omega) (by omega), hst1_i]
      have hst2_ok : st2 rOk = st rOk := by rw [hp2 rOk (by omega) (by omega), hp1 rOk (by omega) (by omega)]
      have hst2_b1 : st2 rBit1 = (if OracleCircuit.lookup w1 i then 1 else 0) := by
        rw [hp2 rBit1 (by omega) (by omega), hst1_b1]
      have hst2_b2 : st2 rBit2 = (if OracleCircuit.lookup w2 i then 1 else 0) := by
        simpa only [hst1_lt rK hK, hst1_lt rF hF, hst1_lt rR hR, hst1_lt rC2 hC2, hst1_i] using hb2
      by_cases heqi : OracleCircuit.lookup w1 i = OracleCircuit.lookup w2 i
      · have hb12 : st2 rBit1 = st2 rBit2 := by rw [hst2_b1, hst2_b2, heqi]
        have hiff : (∀ j < i + 1, OracleCircuit.lookup w1 j = OracleCircuit.lookup w2 j) ↔
            (∀ j < i, OracleCircuit.lookup w1 j = OracleCircuit.lookup w2 j) :=
          ⟨fun h j hj => h j (by omega), fun h j hj => if hji : j < i then h j hji else by
            have hji_eq : j = i := by omega
            subst hji_eq; exact heqi⟩
        refine ⟨st2, LSBigStep.seq h1 (LSBigStep.seq h2 (LSBigStep.ifEqTrue hb12 (LSBigStep.skip st2))),
          hst2_i, by rw [hst2_lt rRedLen hRL, hs1_lt rRedLen hRL], validRegs_updateReg hB0 hvr_st2 _ _,
          by rw [updateReg_ne (by omega), hst2_ok, hok_st]; simp only [hiff],
          fun j hj => by rw [updateReg_ne (by omega), hst2_lt j hj]⟩
      · have hb12 : st2 rBit1 ≠ st2 rBit2 := by
          rw [hst2_b1, hst2_b2]
          cases h1b : OracleCircuit.lookup w1 i <;> cases h2b : OracleCircuit.lookup w2 i <;> simp_all
        let st3 := updateReg r B st2 rOk 0
        have hnot : ¬ (∀ j < i + 1, OracleCircuit.lookup w1 j = OracleCircuit.lookup w2 j) :=
          fun h => heqi (h i (by omega))
        refine ⟨st3, LSBigStep.seq h1 (LSBigStep.seq h2 (LSBigStep.ifEqFalse hb12 (LSBigStep.setConst rOk 0 st2))),
          by dsimp only [st3]; rw [updateReg_ne (by omega), hst2_i],
          by dsimp only [st3]; rw [updateReg_ne (by omega), hst2_lt rRedLen hRL, hs1_lt rRedLen hRL],
          validRegs_updateReg hB0 (validRegs_updateReg hB0 hvr_st2 _ _) _ _,
          by dsimp only [st3]; rw [updateReg_ne (by omega), updateReg_same (by omega), Nat.zero_mod]
             simp only [hnot, ↓reduceIte],
          fun j hj => by dsimp only [st3]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hst2_lt j hj]⟩)
  let s3 := updateReg r B s2 rOut (s2 rOk)
  have hw1_len : w1.length = redLen (rg rVLen) := by dsimp only [w1]; rw [hflen, encodeTuplePacket_length, hVL_eq]
  have hw2_len : w2.length = redLen (rg rVLen) := by dsimp only [w2]; rw [hflen, encodeTuplePacket_length, hVL_eq]
  refine ⟨s3, LSBigStep.seq (LSBigStep.setConst rOk 1 rg) (LSBigStep.seq hLoop (LSBigStep.copy rOut rOk s2)), ?_, ?_⟩
  · dsimp only [s3]
    rw [updateReg_same (by omega), hInv.2.1, hs1_lt rRedLen hRL, hRL_eq]
    have hiff := list_bool_eq_iff_lookup hw1_len hw2_len
    have hlt :
        (if ∀ j < redLen (rg rVLen), OracleCircuit.lookup w1 j = OracleCircuit.lookup w2 j then 1 else 0) < B := by
      split_ifs <;> omega
    rw [Nat.mod_eq_of_lt hlt]
    by_cases hweq : w1 = w2 <;> simp [hiff, hweq]
  · intro j hj hje; dsimp only [s3]; rw [updateReg_ne hje, hInv.2.2 j hj]

private theorem tupleFiberVal_lt {Q r : Nat} (hQ : 0 < Q) (red : Nat → Word) (target : Word) (α : Nat) :
    tupleFiberVal Q r red target α < Q := by
  dsimp only [tupleFiberVal, codeFindVal]
  cases h1 : (List.range (Q ^ (2 * r))).find? (fun code => decide (red code = target) && codeHasAlpha Q r code α) with
  | none => simpa using hQ
  | some c =>
      simp only [Option.bind_some]
      cases h2 : (List.range r).find? (fun j => decide ((c / Q ^ (2 * j)) % Q = α)) with
      | none => simpa using hQ
      | some j => simp only [Option.map_some, Option.getD_some]; exact Nat.mod_lt _ hQ

/-- `LSStmt` probing the tuple-fiber oracle `(tupleFiberHas, tupleFiberVal)` on virtual tuple
packets at `α = rg rAlpha`, using `29 + Mf.numRegs` scratch registers at `base ..`. -/
def stmtTupleFiberProbe (Mf : LSMachine)
    (rK rF rPow2K rR rVLen rRedLen rCodeBound rCode0 rAlpha rOutHas rOutVal base : Nat) : LSStmt :=
  let rHas := base; let rVal := base + 1; let rZero := base + 2; let rOne := base + 3
  let rCode := base + 4; let rEq := base + 5; let rJ := base + 6; let rCur := base + 7
  let rCoordA := base + 8; let rCoordY := base + 9; let sub := base + 10
  stmtSeqList
    [ .setConst rHas 0, .setConst rVal 0, .setConst rZero 0, .setConst rOne 1,
      stmtForLt rCode rCodeBound
        (.ifEq rHas rZero
          (stmtSeqList
            [ stmtTupleFiberEq Mf rK rF rR rVLen rRedLen rCode rCode0 rEq sub,
              .ifEq rEq rOne
                (.seq (.copy rCur rCode)
                  (stmtForLt rJ rR
                    (stmtSeqList
                      [ .divMod rCur rCoordA rCur rPow2K,
                        .divMod rCur rCoordY rCur rPow2K,
                        .ifEq rHas rZero
                          (.ifEq rCoordA rAlpha (.seq (.setConst rHas 1) (.copy rVal rCoordY)) .skip)
                          .skip ])))
                .skip ])
          .skip),
      .copy rOutHas rHas, .copy rOutVal rVal ]

/-- Generalized structural validity of `stmtTupleFiberProbe` above `minB`. -/
theorem stmtTupleFiberProbe_valid_above {Mf : LSMachine} (hMf : Mf.WellFormed)
    {rK rF rPow2K rR rVLen rRedLen rCodeBound rCode0 rAlpha rOutHas rOutVal base r minB : Nat}
    (hK : rK < base) (hF : rF < base) (hP : rPow2K < base) (hR : rR < base)
    (hVL : rVLen < base) (hRL : rRedLen < base) (hCB : rCodeBound < base) (hC0 : rCode0 < base)
    (hAl : rAlpha < base) (hOH : rOutHas < base) (hOV : rOutVal < base)
    (hr : base + 29 + Mf.numRegs ≤ r)
    (hmOH : minB ≤ rOutHas) (hmOV : minB ≤ rOutVal) (hmB : minB ≤ base) :
    (stmtTupleFiberProbe Mf rK rF rPow2K rR rVLen rRedLen rCodeBound rCode0 rAlpha rOutHas rOutVal base).valid r minB =
      true := by
  have heqV := stmtTupleFiberEq_valid_above hMf (rK := rK) (rF := rF) (rR := rR) (rVLen := rVLen)
    (rRedLen := rRedLen) (rC1 := base + 4) (rC2 := rCode0) (rOut := base + 5) (base := base + 10)
    (r := r) (minB := base) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega)
  have hr1 : 1 ≤ r := by omega
  dsimp only [stmtTupleFiberProbe]
  refine stmtSeqList_valid _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [LSStmt.valid]; omega
  · simp [LSStmt.valid]; omega
  · simp [LSStmt.valid]; omega
  · simp [LSStmt.valid]; omega
  · refine LSStmt.valid_mono le_rfl hmB _ (stmtForLt_valid (base := base) (by omega) (by omega) (by omega) ?_)
    dsimp only [LSStmt.valid]; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.and_true]
    refine ⟨⟨⟨hr1, by omega⟩, by omega⟩, ?_⟩
    refine stmtSeqList_valid _ fun s' hs' => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl
    · exact heqV
    · dsimp only [LSStmt.valid]; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.and_true]
      refine ⟨⟨⟨hr1, by omega⟩, by omega⟩, ?_⟩
      refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, stmtForLt_valid (base := base) (by omega) (by omega) (by omega) ?_⟩
      refine stmtSeqList_valid _ fun s'' hs'' => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs''
      rcases hs'' with rfl | rfl | rfl
      · simp [LSStmt.valid]; omega
      · simp [LSStmt.valid]; omega
      · simp [LSStmt.valid, hr1]; omega
  · simp [LSStmt.valid]; omega
  · simp [LSStmt.valid]; omega

/-- Big-step specification of `stmtTupleFiberProbe`: computes `tupleFiberHas` into `rOutHas` and
`tupleFiberVal` into `rOutVal`. -/
theorem stmtTupleFiberProbe_spec {red : Word → Word} {redLen : Nat → Nat} {Mf : LSMachine}
    (hMf : Mf.WellFormed) (hr1f : 1 ≤ Mf.numRegs)
    (hflen : ∀ w, (red w).length = redLen w.length)
    (hbf : ∀ n, redLen n ≤ lsRegBound Mf.spaceExp n)
    (hspecf : ∀ w i, i < redLen w.length →
      lsHaltsWithFrom Mf w i (OracleCircuit.lookup (red w) i))
    {rK rF rPow2K rR rVLen rRedLen rCodeBound rCode0 rAlpha rOutHas rOutVal base r B : Nat}
    {x : Word} {rg : Nat → Nat}
    (hK : rK < base) (hF : rF < base) (hP : rPow2K < base) (hR : rR < base)
    (hVL : rVLen < base) (hRL : rRedLen < base) (hCB : rCodeBound < base) (hC0 : rCode0 < base)
    (hAl : rAlpha < base) (hOH : rOutHas < base) (hOV : rOutVal < base) (hOHV : rOutHas ≠ rOutVal)
    (hr : base + 29 + Mf.numRegs ≤ r) (hvr : ValidRegs B r rg) (hB2 : 2 ≤ B)
    (hPow : rg rPow2K = 2 ^ rg rK)
    (hCB_eq : rg rCodeBound = (2 ^ rg rK) ^ (2 * rg rR))
    (hVL_eq : rg rVLen = (2 * rg rR + 2) * rg rK + rg rR + 3 + x.length)
    (hRL_eq : rg rRedLen = redLen (rg rVLen))
    (hBMf : inlineLSBound Mf (rg rVLen) ≤ B)
    (hBPkt : (2 * rg rR + 2) * rg rK + rg rR + 4 ≤ B) :
    let Q := 2 ^ rg rK
    let pktRed := fun c => red (encodeTuplePacket x (rg rK) (rg rF) (rg rR) c)
    let has := tupleFiberHas Q (rg rR) pktRed (pktRed (rg rCode0)) (rg rAlpha)
    let val := tupleFiberVal Q (rg rR) pktRed (pktRed (rg rCode0)) (rg rAlpha)
    ∃ rg', LSBigStep r B x
        (stmtTupleFiberProbe Mf rK rF rPow2K rR rVLen rRedLen rCodeBound rCode0 rAlpha rOutHas rOutVal base)
        rg rg' ∧
      rg' rOutHas = (if has then 1 else 0) ∧ rg' rOutVal = val ∧
      ∀ j < base, j ≠ rOutHas → j ≠ rOutVal → rg' j = rg j := by
  intro Q pktRed has val
  have hB0 : 0 < B := by omega
  have hQpos : 0 < Q := Nat.pow_pos (by decide)
  have hQ_ltB : Q < B := by dsimp only [Q]; rw [← hPow]; exact (hvr rPow2K).1 (by omega)
  let rHas := base; let rVal := base + 1; let rZero := base + 2; let rOne := base + 3
  let rCode := base + 4; let rEq := base + 5; let rJ := base + 6; let rCur := base + 7
  let rCoordA := base + 8; let rCoordY := base + 9; let sub := base + 10
  let s1 := updateReg r B rg rHas 0; let s2 := updateReg r B s1 rVal 0
  let s3 := updateReg r B s2 rZero 0; let s4 := updateReg r B s3 rOne 1
  have hs4_pres : ∀ j, j ≠ rHas → j ≠ rVal → j ≠ rZero → j ≠ rOne → s4 j = rg j :=
    fun j h1 h2 h3 h4 => by
      dsimp only [s4, s3, s2, s1]
      rw [updateReg_ne h4, updateReg_ne h3, updateReg_ne h2, updateReg_ne h1]
  have hs4_has : s4 rHas = 0 := by
    dsimp only [s4, s3, s2, s1]
    rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega),
      updateReg_same (by omega), Nat.zero_mod]
  have hs4_val : s4 rVal = 0 := by
    dsimp only [s4, s3, s2]
    rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_same (by omega), Nat.zero_mod]
  have hs4_zero : s4 rZero = 0 := by
    dsimp only [s4, s3]; rw [updateReg_ne (by omega), updateReg_same (by omega), Nat.zero_mod]
  have hs4_one : s4 rOne = 1 := by
    dsimp only [s4]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hB2]
  have hs4_lt : ∀ j < base, s4 j = rg j :=
    fun j hj => hs4_pres j (by omega) (by omega) (by omega) (by omega)
  let preInit : List LSStmt :=
    [.setConst rHas 0, .setConst rVal 0, .setConst rZero 0, .setConst rOne 1]
  have hPre : LSBigStep r B x (stmtSeqList preInit) rg s4 :=
    LSBigStep.seq (LSBigStep.setConst _ _ rg) (LSBigStep.seq (LSBigStep.setConst _ _ s1)
      (LSBigStep.seq (LSBigStep.setConst _ _ s2) (LSBigStep.setConst _ _ s3)))
  let jBody := stmtSeqList
    [ .divMod rCur rCoordA rCur rPow2K, .divMod rCur rCoordY rCur rPow2K,
      .ifEq rHas rZero
        (.ifEq rCoordA rAlpha (.seq (.setConst rHas 1) (.copy rVal rCoordY)) .skip) .skip ]
  let cBody := LSStmt.ifEq rHas rZero
    (stmtSeqList
      [ stmtTupleFiberEq Mf rK rF rR rVLen rRedLen rCode rCode0 rEq sub,
        .ifEq rEq rOne (.seq (.copy rCur rCode) (stmtForLt rJ rR jBody)) .skip ])
    .skip
  let pred : Nat → Bool :=
    fun c => decide (pktRed c = pktRed (rg rCode0)) && codeHasAlpha Q (rg rR) c (rg rAlpha)
  let Inv : Nat → (Nat → Nat) → Prop := fun c st =>
    let found := (List.range c).find? pred
    ValidRegs B r st ∧ st rZero = 0 ∧ st rOne = 1 ∧
    st rHas = (if found.isSome then 1 else 0) ∧
    st rVal = (found.bind fun code => codeFindVal Q (rg rR) code (rg rAlpha)).getD 0 ∧
    ∀ j < base, st j = rg j
  obtain ⟨s5, hLoop, _, _, hInv⟩ := lsBigStep_forLt (r := r) (B := B) (x := x)
    (rI := rCode) (rBound := rCodeBound) (body := cBody) (by omega) (by omega) Inv s4
    (by rw [hs4_lt rCodeBound hCB]; exact (hvr rCodeBound).1 (by omega))
    ⟨validRegs_updateReg hB0 (hPre.validRegs hB0 hvr) _ _,
     by rw [updateReg_ne (by omega), hs4_zero], by rw [updateReg_ne (by omega), hs4_one],
     by rw [updateReg_ne (by omega), hs4_has]; rfl, by rw [updateReg_ne (by omega), hs4_val]; rfl,
     fun j hj => by rw [updateReg_ne (by omega), hs4_lt j hj]⟩
    (fun c st hclt hc_st hb_st ⟨hvr_st, hzero_st, hone_st, hhas_st, hval_st, hlt_st⟩ => by
      have hc_B : c < B := by
        rw [hs4_lt rCodeBound hCB] at hclt; exact lt_trans hclt ((hvr rCodeBound).1 (by omega))
      have hfind_step : (List.range (c + 1)).find? pred =
          match (List.range c).find? pred with
          | some c0 => some c0
          | none => if pred c then some c else none := by
        rw [List.range_succ, List.find?_append]; cases (List.range c).find? pred <;> simp
      cases hfPrev : (List.range c).find? pred with
      | some c0 =>
          have hne0 : st rHas ≠ st rZero := by
            rw [hhas_st, hzero_st]; simp only [hfPrev, Option.isSome_some, ↓reduceIte]; decide
          refine ⟨st, LSBigStep.ifEqFalse hne0 (LSBigStep.skip st), hc_st, hb_st,
            validRegs_updateReg hB0 hvr_st _ _,
            by rw [updateReg_ne (by omega), hzero_st], by rw [updateReg_ne (by omega), hone_st],
            by rw [updateReg_ne (by omega), hhas_st]; simp [hfind_step, hfPrev],
            by rw [updateReg_ne (by omega), hval_st]; simp [hfind_step, hfPrev],
            fun j hj => by rw [updateReg_ne (by omega), hlt_st j hj]⟩
      | none =>
          have hhas0 : st rHas = 0 := by rw [hhas_st, hfPrev]; rfl
          have heq0 : st rHas = st rZero := by rw [hhas0, hzero_st]
          obtain ⟨st1, hEqStep, hEqOut, hEqPres⟩ := stmtTupleFiberEq_spec hMf hr1f hflen hbf hspecf
            (rK := rK) (rF := rF) (rR := rR) (rVLen := rVLen) (rRedLen := rRedLen)
            (rC1 := rCode) (rC2 := rCode0) (rOut := rEq) (base := sub) (r := r) (B := B)
            (x := x) (rg := st) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) hvr_st hB2
            (by rw [hlt_st rVLen hVL, hlt_st rR hR, hlt_st rK hK]; exact hVL_eq)
            (by rw [hlt_st rRedLen hRL, hlt_st rVLen hVL]; exact hRL_eq)
            (by rw [hlt_st rVLen hVL]; exact hBMf) (by rw [hlt_st rR hR, hlt_st rK hK]; exact hBPkt)
          have hvr_st1 : ValidRegs B r st1 := hEqStep.validRegs hB0 hvr_st
          have hst1_lt : ∀ j < base, st1 j = rg j :=
            fun j hj => by rw [hEqPres j (by omega) (by omega), hlt_st j hj]
          have hst1_c : st1 rCode = c := by rw [hEqPres rCode (by omega) (by omega), hc_st]
          have hst1_has : st1 rHas = 0 := by rw [hEqPres rHas (by omega) (by omega), hhas0]
          have hst1_val : st1 rVal = 0 := by
            rw [hEqPres rVal (by omega) (by omega), hval_st, hfPrev]; rfl
          have hst1_z : st1 rZero = 0 := by rw [hEqPres rZero (by omega) (by omega), hzero_st]
          have hst1_one : st1 rOne = 1 := by rw [hEqPres rOne (by omega) (by omega), hone_st]
          have hEqOut' : st1 rEq = (if pktRed c = pktRed (rg rCode0) then 1 else 0) := by
            simpa only [hlt_st rK hK, hlt_st rF hF, hlt_st rR hR, hc_st, hlt_st rCode0 hC0] using hEqOut
          by_cases hredc : pktRed c = pktRed (rg rCode0)
          · have heq1 : st1 rEq = st1 rOne := by
              rw [hEqOut']; simp only [hredc, ↓reduceIte, hst1_one]
            let st2 := updateReg r B st1 rCur (st1 rCode)
            have hst2_pres : ∀ j, j ≠ rCur → st2 j = st1 j := fun j hj => updateReg_ne hj st1
            have hst2_cur : st2 rCur = c := by
              dsimp only [st2]; rw [updateReg_same (by omega), hst1_c, Nat.mod_eq_of_lt hc_B]
            have hst2_lt : ∀ j < base, st2 j = rg j :=
              fun j hj => by rw [hst2_pres j (by omega), hst1_lt j hj]
            let jpred : Nat → Bool := fun j => decide ((c / Q ^ (2 * j)) % Q = rg rAlpha)
            let InvJ : Nat → (Nat → Nat) → Prop := fun u stJ =>
              let fJ := (List.range u).find? jpred
              ValidRegs B r stJ ∧ stJ rCur = c / Q ^ (2 * u) ∧
              stJ rHas = (if fJ.isSome then 1 else 0) ∧
              stJ rVal = (fJ.map fun j => (c / Q ^ (2 * j + 1)) % Q).getD 0 ∧
              ∀ j < sub, j ≠ rJ → j ≠ rCur → j ≠ rCoordA → j ≠ rCoordY →
                j ≠ rHas → j ≠ rVal → stJ j = st1 j
            let divStep (rRem : Nat) (st : Nat → Nat) :=
              updateReg r B (updateReg r B st rCur (if st rPow2K = 0 then 0 else st rCur / st rPow2K))
                rRem (if st rPow2K = 0 then 0 else st rCur % st rPow2K)
            have hDivQ : ∀ rRem st pw, rRem < sub → rRem ≠ rCur → ValidRegs B r st →
                st rPow2K = Q → st rCur = c / Q ^ pw →
                ValidRegs B r (divStep rRem st) ∧ (divStep rRem st) rCur = c / Q ^ (pw + 1) ∧
                (divStep rRem st) rRem = (c / Q ^ pw) % Q ∧
                ∀ j, j ≠ rCur → j ≠ rRem → (divStep rRem st) j = st j := by
              intro rRem st pw _ hNeC hvrS hQ_eq hcurS
              have hQ0 : Q ≠ 0 := Nat.ne_of_gt hQpos
              refine ⟨validRegs_updateReg hB0 (validRegs_updateReg hB0 hvrS _ _) _ _, ?_, ?_, ?_⟩
              · dsimp only [divStep]; rw [updateReg_ne hNeC.symm, updateReg_same (by omega), hQ_eq, hcurS]
                simp only [hQ0, ↓reduceIte, Nat.div_div_eq_div_mul, ← Nat.pow_succ]
                exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hc_B)
              · dsimp only [divStep]; rw [updateReg_same (by omega), hQ_eq, hcurS]
                simp only [hQ0, ↓reduceIte]
                exact Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ hQpos) hQ_ltB)
              · intro j hj1 hj2; dsimp only [divStep]; rw [updateReg_ne hj2, updateReg_ne hj1]
            obtain ⟨st3, hJLoop, _, _, hInvJ⟩ := lsBigStep_forLt (r := r) (B := B) (x := x)
              (rI := rJ) (rBound := rR) (body := jBody) (by omega) (by omega) InvJ st2
              (by rw [hst2_lt rR hR]; exact (hvr rR).1 (by omega))
              ⟨validRegs_updateReg hB0 (validRegs_updateReg hB0 hvr_st1 _ _) _ _,
               by rw [updateReg_ne (by omega), hst2_cur, Nat.mul_zero, Nat.pow_zero, Nat.div_one],
               by rw [updateReg_ne (by omega), hst2_pres rHas (by omega), hst1_has]; rfl,
               by rw [updateReg_ne (by omega), hst2_pres rVal (by omega), hst1_val]; rfl,
               fun j _ h1 h2 _ _ _ _ => by rw [updateReg_ne h1, hst2_pres j h2]⟩
              (fun u stJ _ hu_st hb_J ⟨hvrJ, hcurJ, hhasJ, hvalJ, hpresJ⟩ => by
                have hltJ : ∀ j < base, stJ j = rg j :=
                  fun j hj => by rw [hpresJ j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                    (by omega), hst1_lt j hj]
                have hzeroJ : stJ rZero = 0 := by
                  rw [hpresJ rZero (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hst1_z]
                have honeJ : stJ rOne = 1 := by
                  rw [hpresJ rOne (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
                    hst1_one]
                let u1 := divStep rCoordA stJ
                have hD1 : ValidRegs B r u1 ∧ u1 rCur = c / Q ^ (2 * u + 1) ∧
                    u1 rCoordA = (c / Q ^ (2 * u)) % Q ∧ ∀ j, j ≠ rCur → j ≠ rCoordA → u1 j = stJ j :=
                  hDivQ rCoordA stJ (2 * u) (by omega) (by omega) hvrJ (by rw [hltJ rPow2K hP, hPow]) hcurJ
                rcases hD1 with ⟨hvr1, hu1_cur, hu1_ca, hu1_pres⟩
                let u2 := divStep rCoordY u1
                have hD2 : ValidRegs B r u2 ∧ u2 rCur = c / Q ^ (2 * u + 1 + 1) ∧
                    u2 rCoordY = (c / Q ^ (2 * u + 1)) % Q ∧ ∀ j, j ≠ rCur → j ≠ rCoordY → u2 j = u1 j :=
                  hDivQ rCoordY u1 (2 * u + 1) (by omega) (by omega) hvr1
                    (by rw [hu1_pres rPow2K (by omega) (by omega), hltJ rPow2K hP, hPow]) hu1_cur
                rcases hD2 with ⟨hvr_u2, hu2_cur, hu2_cy, hu2_p1⟩
                have hu2_pres : ∀ j, j ≠ rCur → j ≠ rCoordA → j ≠ rCoordY → u2 j = stJ j :=
                  fun j h1 h2 h3 => by rw [hu2_p1 j h1 h3, hu1_pres j h1 h2]
                have hu2_cur' : u2 rCur = c / Q ^ (2 * (u + 1)) := by
                  simpa only [show 2 * u + 1 + 1 = 2 * (u + 1) by omega] using hu2_cur
                have hu2_ca : u2 rCoordA = (c / Q ^ (2 * u)) % Q := by rw [hu2_p1 rCoordA (by omega) (by omega), hu1_ca]
                have hjStep : (List.range (u + 1)).find? jpred =
                    match (List.range u).find? jpred with
                    | some j0 => some j0
                    | none => if jpred u then some u else none := by
                  rw [List.range_succ, List.find?_append]; cases (List.range u).find? jpred <;> simp
                let tailStmt := LSStmt.ifEq rHas rZero
                  (.ifEq rCoordA rAlpha (.seq (.setConst rHas 1) (.copy rVal rCoordY)) .skip) .skip
                have hmkInv : ∀ u3 : Nat → Nat, ValidRegs B r u3 →
                    u3 rCur = c / Q ^ (2 * (u + 1)) →
                    u3 rHas = (if ((List.range (u + 1)).find? jpred).isSome then 1 else 0) →
                    u3 rVal = (((List.range (u + 1)).find? jpred).map
                      fun j => (c / Q ^ (2 * j + 1)) % Q).getD 0 →
                    (∀ j < sub, j ≠ rHas → j ≠ rVal → u3 j = u2 j) →
                    InvJ (u + 1) (updateReg r B u3 rJ (u + 1)) ∧ u3 rJ = u ∧ u3 rR = st2 rR :=
                  fun u3 hvr3 hcur3 hH hV hp3 =>
                    ⟨⟨validRegs_updateReg hB0 hvr3 _ _, by rw [updateReg_ne (by omega), hcur3],
                      by rw [updateReg_ne (by omega), hH], by rw [updateReg_ne (by omega), hV],
                  fun j hj h1 h2 h3 h4 h5 h6 => by
                    rw [updateReg_ne h1, hp3 j hj h5 h6, hu2_pres j h2 h3 h4,
                      hpresJ j hj h1 h2 h3 h4 h5 h6]⟩,
                 by rw [hp3 rJ (by omega) (by omega) (by omega),
                      hu2_pres rJ (by omega) (by omega) (by omega), hu_st],
                 by rw [hp3 rR (by omega) (by omega) (by omega),
                      hu2_pres rR (by omega) (by omega) (by omega), hb_J]⟩
                have hstep3 : ∃ u3, LSBigStep r B x tailStmt u2 u3 ∧
                    InvJ (u + 1) (updateReg r B u3 rJ (u + 1)) ∧ u3 rJ = u ∧ u3 rR = st2 rR := by
                  cases hfJ : (List.range u).find? jpred with
                  | some j0 =>
                      have hne : u2 rHas ≠ u2 rZero := by
                        rw [hu2_pres rHas (by omega) (by omega) (by omega),
                          hu2_pres rZero (by omega) (by omega) (by omega), hhasJ, hzeroJ]
                        simp only [hfJ, Option.isSome_some, ↓reduceIte]; decide
                      refine ⟨u2, LSBigStep.ifEqFalse hne (LSBigStep.skip u2),
                        hmkInv u2 hvr_u2 hu2_cur'
                          (by rw [hu2_pres rHas (by omega) (by omega) (by omega), hhasJ, hjStep, hfJ])
                          (by rw [hu2_pres rVal (by omega) (by omega) (by omega), hvalJ, hjStep, hfJ])
                          (fun _ _ _ _ => rfl)⟩
                  | none =>
                      have heqz : u2 rHas = u2 rZero := by
                        rw [hu2_pres rHas (by omega) (by omega) (by omega),
                          hu2_pres rZero (by omega) (by omega) (by omega), hhasJ, hzeroJ]
                        simp only [hfJ, Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
                      by_cases hhit : (c / Q ^ (2 * u)) % Q = rg rAlpha
                      · have heqa : u2 rCoordA = u2 rAlpha := by
                          rw [hu2_ca, hu2_pres rAlpha (by omega) (by omega) (by omega), hltJ rAlpha hAl, hhit]
                        let u2a := updateReg r B u2 rHas 1
                        let u3 := updateReg r B u2a rVal (u2a rCoordY)
                        have hu3_val : u3 rVal = (c / Q ^ (2 * u + 1)) % Q := by
                          dsimp only [u3, u2a]; rw [updateReg_same (by omega), updateReg_ne (by omega),
                            hu2_cy, Nat.mod_eq_of_lt (lt_trans (Nat.mod_lt _ hQpos) hQ_ltB)]
                        have hjp : jpred u = true := decide_eq_true hhit
                        refine ⟨u3, LSBigStep.ifEqTrue heqz (LSBigStep.ifEqTrue heqa
                            (LSBigStep.seq (LSBigStep.setConst _ _ u2) (LSBigStep.copy _ _ u2a))),
                          hmkInv u3 (validRegs_updateReg hB0 (validRegs_updateReg hB0 hvr_u2 _ _) _ _)
                            (by dsimp only [u3, u2a]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hu2_cur'])
                            (by dsimp only [u3, u2a]; rw [updateReg_ne (by omega), updateReg_same (by omega),
                                  Nat.mod_eq_of_lt hB2]; simp [hjStep, hfJ, hjp])
                            (by rw [hu3_val]; simp [hjStep, hfJ, hjp])
                            (fun j _ h1 h2 => by dsimp only [u3, u2a]; rw [updateReg_ne h2, updateReg_ne h1])⟩
                      · have hnea : u2 rCoordA ≠ u2 rAlpha := by
                          rw [hu2_ca, hu2_pres rAlpha (by omega) (by omega) (by omega), hltJ rAlpha hAl]; exact hhit
                        have hjp : jpred u = false := decide_eq_false hhit
                        refine ⟨u2, LSBigStep.ifEqTrue heqz (LSBigStep.ifEqFalse hnea (LSBigStep.skip u2)),
                          hmkInv u2 hvr_u2 hu2_cur'
                            (by rw [hu2_pres rHas (by omega) (by omega) (by omega), hhasJ]; simp [hjStep, hfJ, hjp])
                            (by rw [hu2_pres rVal (by omega) (by omega) (by omega), hvalJ]; simp [hjStep, hfJ, hjp])
                            (fun _ _ _ _ => rfl)⟩
                obtain ⟨u3, h3, hInvNext, hu3j, hu3r⟩ := hstep3
                exact ⟨u3, LSBigStep.seq (LSBigStep.divMod _ _ _ _ stJ)
                    (LSBigStep.seq (LSBigStep.divMod _ _ _ _ u1) h3), hu3j, hu3r, hInvNext⟩)
            have hpred_eq : pred c = ((List.range (rg rR)).find? jpred).isSome := by
              dsimp only [pred, codeHasAlpha]
              rw [decide_eq_true hredc, Bool.true_and, Bool.eq_iff_iff, List.find?_isSome, List.any_eq_true]
            have hfind_c : (List.range (c + 1)).find? pred =
                if ((List.range (rg rR)).find? jpred).isSome then some c else none := by
              rw [hfind_step, hfPrev, hpred_eq]
            have hInvJ_pres := hInvJ.2.2.2.2
            have hs3_c : st3 rCode = c := by
              rw [hInvJ_pres rCode (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
                hst1_c]
            have hs3_z : st3 rZero = 0 := by
              rw [hInvJ_pres rZero (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
                hst1_z]
            have hs3_one : st3 rOne = 1 := by
              rw [hInvJ_pres rOne (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
                hst1_one]
            have hs3_lt : ∀ j < base, st3 j = rg j := fun j hj => by
              rw [hInvJ_pres j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
                hst1_lt j hj]
            refine ⟨st3, LSBigStep.ifEqTrue heq0 (LSBigStep.seq hEqStep (LSBigStep.ifEqTrue heq1
                (LSBigStep.seq (LSBigStep.copy _ _ st1) hJLoop))),
              hs3_c, by rw [hs3_lt rCodeBound hCB, hs4_lt rCodeBound hCB],
              validRegs_updateReg hB0 hInvJ.1 _ _,
              by rw [updateReg_ne (by omega), hs3_z], by rw [updateReg_ne (by omega), hs3_one],
              by rw [updateReg_ne (by omega), hInvJ.2.2.1, hst2_lt rR hR, hfind_c]
                 cases ((List.range (rg rR)).find? jpred).isSome <;> rfl,
              by rw [updateReg_ne (by omega), hInvJ.2.2.2.1, hst2_lt rR hR, hfind_c]
                 cases hfj : (List.range (rg rR)).find? jpred <;> simp [codeFindVal, jpred, hfj],
              fun j hj => by rw [updateReg_ne (by omega), hs3_lt j hj]⟩
          · have hne1 : st1 rEq ≠ st1 rOne := by
              rw [hEqOut', hst1_one]; simp only [hredc, ↓reduceIte]; decide
            have hpredF : pred c = false := by simp [pred, hredc]
            refine ⟨st1, LSBigStep.ifEqTrue heq0
                (LSBigStep.seq hEqStep (LSBigStep.ifEqFalse hne1 (LSBigStep.skip st1))),
              hst1_c, by rw [hst1_lt rCodeBound hCB, hs4_lt rCodeBound hCB],
              validRegs_updateReg hB0 hvr_st1 _ _,
              by rw [updateReg_ne (by omega), hst1_z], by rw [updateReg_ne (by omega), hst1_one],
              by rw [updateReg_ne (by omega), hst1_has, hfind_step, hfPrev, hpredF]; rfl,
              by rw [updateReg_ne (by omega), hst1_val, hfind_step, hfPrev, hpredF]; rfl,
              fun j hj => by rw [updateReg_ne (by omega), hst1_lt j hj]⟩)
  let s6 := updateReg r B s5 rOutHas (s5 rHas); let s7 := updateReg r B s6 rOutVal (s6 rVal)
  have hhasEq : ((List.range (rg rCodeBound)).find? pred).isSome = has := by
    dsimp only [has, tupleFiberHas, pred]
    rw [hCB_eq, Bool.eq_iff_iff, List.find?_isSome, List.any_eq_true]
  have hvalEq : (((List.range (rg rCodeBound)).find? pred).bind
      fun code => codeFindVal Q (rg rR) code (rg rAlpha)).getD 0 = val := by
    dsimp only [val, tupleFiberVal, pred]; rw [hCB_eq]
  have hs5_has : s5 rHas = if has then 1 else 0 := by
    rw [hInv.2.2.2.1, hs4_lt rCodeBound hCB, hhasEq]
  have hs5_val : s5 rVal = val := by rw [hInv.2.2.2.2.1, hs4_lt rCodeBound hCB, hvalEq]
  have hs5_lt : ∀ j < base, s5 j = rg j := hInv.2.2.2.2.2
  have hval_lt : val < B := lt_trans (tupleFiberVal_lt hQpos _ _ _) hQ_ltB
  have hTail : LSBigStep r B x
      (stmtSeqList [stmtForLt rCode rCodeBound cBody, .copy rOutHas rHas, .copy rOutVal rVal]) s4 s7 :=
    LSBigStep.seq hLoop (LSBigStep.seq (LSBigStep.copy _ _ s5) (LSBigStep.copy _ _ s6))
  refine ⟨s7, lsBigStep_seqList_append preInit _ (by simp) (by simp) hPre hTail, ?_, ?_, ?_⟩
  · dsimp only [s7, s6]
    rw [updateReg_ne hOHV, updateReg_same (by omega), hs5_has,
      Nat.mod_eq_of_lt (by split_ifs <;> omega)]
  · dsimp only [s7, s6]
    rw [updateReg_same (by omega), updateReg_ne (by omega), hs5_val, Nat.mod_eq_of_lt hval_lt]
  · intro j hj hje1 hje2; dsimp only [s7, s6]; rw [updateReg_ne hje2, updateReg_ne hje1, hs5_lt j hj]

private theorem foldl_range_firstM {αT : Type*} (has : Nat → Bool) (step : αT → Nat → αT)
    (m : Nat) (init : αT) : ∀ n : Nat,
    let st := (List.range n).foldl (fun (p : Nat × αT) a =>
      if p.1 < m ∧ has a = true then (p.1 + 1, step p.2 a) else p) (0, init)
    st.1 = min ((List.range n).filter has).length m ∧
    st.2 = (((List.range n).filter has).take m).foldl step init
  | 0 => by simp
  | n + 1 => by
      have ih := foldl_range_firstM has step m init n
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, List.filter_append]
      set st := (List.range n).foldl (fun (p : Nat × αT) a =>
        if p.1 < m ∧ has a = true then (p.1 + 1, step p.2 a) else p) (0, init)
      dsimp only at ih ⊢
      cases hn : has n
      · simpa [hn] using ih
      · rw [List.filter_cons_of_pos (by simp [hn]), List.filter_nil, List.length_append, List.length_singleton]
        by_cases hm : ((List.range n).filter has).length < m
        · have h1 : st.1 < m := by rw [ih.1]; omega
          simp only [h1, and_self, ↓reduceIte]
          rw [List.take_append]
          have htk : ([n] : List Nat).take (m - ((List.range n).filter has).length) = [n] := by
            cases h : m - ((List.range n).filter has).length with
            | zero => omega
            | succ _ => simp
          rw [htk, List.foldl_append, List.foldl_cons, List.foldl_nil, ih.2]
          exact ⟨by rw [ih.1]; omega, rfl⟩
        · have h1 : ¬ st.1 < m := by rw [ih.1]; omega
          simp only [h1, false_and, ↓reduceIte,
            List.take_append_of_le_length (by omega : m ≤ ((List.range n).filter has).length)]
          exact ⟨by rw [ih.1]; omega, ih.2⟩

private theorem natLagrangeEval_lt {k f m : Nat} {has : Nat → Bool} {val : Nat → Nat}
    (hf1 : 2 ^ k ≤ f) (hf2 : f < 2 ^ (k + 1))
    (hval : ∀ α < 2 ^ k, has α = true → val α < 2 ^ k) (z : Nat) :
    natLagrangeEval k f m has val z < 2 ^ k := by
  dsimp only [natLagrangeEval]
  let pts := firstMAlphas (2 ^ k) m has
  have hmem : ∀ α ∈ pts, val α < 2 ^ k := fun α hα => by
    have hm := List.mem_of_mem_take hα
    rw [List.mem_filter, List.mem_range] at hm
    exact hval α hm.1 hm.2
  have hfold : ∀ (l : List Nat) (acc : Nat), (∀ α ∈ l, val α < 2 ^ k) → acc < 2 ^ k →
      l.foldl (fun a α => gf2Xor a (natLagrangeTerm k f pts val α z)) acc < 2 ^ k := fun l => by
    induction l with
    | nil => intro acc _ hacc; exact hacc
    | cons α rest ih =>
        intro acc hl hacc; simp only [List.foldl_cons]
        exact ih _ (fun u hu => hl u (List.mem_cons_of_mem α hu))
          (gf2Xor_lt_pow hacc (gf2MulMod_lt_pow hf1 hf2 (hl α (List.mem_cons_self ..))))
  exact hfold pts 0 hmem (Nat.pow_pos (by decide))

/-- `LSStmt` computing `natLagrangeEval (rg rK) (rg rF) (rg rM) (tupleFiberHas ...) (tupleFiberVal ...) (rg rZ)`
into `rOut`, using `45 + Mf.numRegs` scratch registers at `base ..`. -/
def stmtLagrangeEval (Mf : LSMachine)
    (rK rF rPow2K rR rM rVLen rRedLen rCodeBound rCode0 rZ rOut base : Nat) : LSStmt :=
  let rSum := base; let rCntA := base + 1; let rA := base + 2; let rHasA := base + 3
  let rValA := base + 4; let rCntB := base + 5; let rB := base + 6; let rHasB := base + 7
  let rValB := base + 8; let rNum := base + 9; let rDen := base + 10; let rDiff := base + 11
  let rExp := base + 12; let rDenInv := base + 13; let rTerm := base + 14; let rOne := base + 15
  let sub := base + 16
  stmtSeqList
    [ .setConst rSum 0, .setConst rCntA 0, .setConst rOne 1,
      stmtForLt rA rPow2K
        (.ifLt rCntA rM
          (.seq (stmtTupleFiberProbe Mf rK rF rPow2K rR rVLen rRedLen rCodeBound rCode0 rA rHasA rValA sub)
            (.ifEq rHasA rOne
              (stmtSeqList
                [ .inc rCntA, .setConst rNum 1, .setConst rDen 1, .setConst rCntB 0,
                  stmtForLt rB rPow2K
                    (.ifLt rCntB rM
                      (.seq (stmtTupleFiberProbe Mf rK rF rPow2K rR rVLen rRedLen rCodeBound rCode0 rB rHasB rValB sub)
                        (.ifEq rHasB rOne
                          (.seq (.inc rCntB)
                            (.ifEq rB rA .skip
                              (stmtSeqList
                                [ stmtGf2Xor sub rK rZ rB rDiff,
                                  stmtGf2MulMod sub rK rF rPow2K rNum rDiff rNum,
                                  stmtGf2Xor sub rK rA rB rDiff,
                                  stmtGf2MulMod sub rK rF rPow2K rDen rDiff rDen ])))
                          .skip))
                      .skip),
                  .copy rExp rPow2K, .dec rExp, .dec rExp,
                  stmtGf2PowMod sub rK rF rPow2K rDen rExp rDenInv,
                  stmtGf2MulMod sub rK rF rPow2K rNum rDenInv rTerm,
                  stmtGf2MulMod sub rK rF rPow2K rValA rTerm rTerm,
                  stmtGf2Xor sub rK rSum rTerm rSum ])
              .skip))
          .skip),
      .copy rOut rSum ]

/-- Generalized structural validity of `stmtLagrangeEval` above `minB`. -/
theorem stmtLagrangeEval_valid_above {Mf : LSMachine} (hMf : Mf.WellFormed)
    {rK rF rPow2K rR rM rVLen rRedLen rCodeBound rCode0 rZ rOut base r minB : Nat}
    (hK : rK < base) (hF : rF < base) (hP : rPow2K < base) (hR : rR < base)
    (hM : rM < base) (hVL : rVLen < base) (hRL : rRedLen < base) (hCB : rCodeBound < base)
    (hC0 : rCode0 < base) (hZ : rZ < base) (hO : rOut < base)
    (hr : base + 45 + Mf.numRegs ≤ r) (hmO : minB ≤ rOut) (hmB : minB ≤ base) :
    (stmtLagrangeEval Mf rK rF rPow2K rR rM rVLen rRedLen rCodeBound rCode0 rZ rOut base).valid r minB = true := by
  have hpA := stmtTupleFiberProbe_valid_above hMf (rK := rK) (rF := rF) (rPow2K := rPow2K) (rR := rR)
    (rVLen := rVLen) (rRedLen := rRedLen) (rCodeBound := rCodeBound) (rCode0 := rCode0) (rAlpha := base + 2)
    (rOutHas := base + 3) (rOutVal := base + 4) (base := base + 16) (r := r) (minB := base)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hpB := stmtTupleFiberProbe_valid_above hMf (rK := rK) (rF := rF) (rPow2K := rPow2K) (rR := rR)
    (rVLen := rVLen) (rRedLen := rRedLen) (rCodeBound := rCodeBound) (rCode0 := rCode0) (rAlpha := base + 6)
    (rOutHas := base + 7) (rOutVal := base + 8) (base := base + 16) (r := r) (minB := base)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hx1 := stmtGf2Xor_valid_above (base := base + 16) (rW := rK) (rA := rZ) (rB := base + 6)
    (rOut := base + 11) (r := r) (minB := base)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hm1 := stmtGf2MulMod_valid_above (base := base + 16) (rK := rK) (rF := rF) (rPow2K := rPow2K)
    (rA := base + 9) (rB := base + 11) (rOut := base + 9) (r := r) (minB := base)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hx2 := stmtGf2Xor_valid_above (base := base + 16) (rW := rK) (rA := base + 2) (rB := base + 6)
    (rOut := base + 11) (r := r) (minB := base)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hm2 := stmtGf2MulMod_valid_above (base := base + 16) (rK := rK) (rF := rF) (rPow2K := rPow2K)
    (rA := base + 10) (rB := base + 11) (rOut := base + 10) (r := r) (minB := base)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hpow := stmtGf2PowMod_valid_above (base := base + 16) (rK := rK) (rF := rF) (rPow2K := rPow2K)
    (rA := base + 10) (rExp := base + 12) (rOut := base + 13) (r := r) (minB := base)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hm3 := stmtGf2MulMod_valid_above (base := base + 16) (rK := rK) (rF := rF) (rPow2K := rPow2K)
    (rA := base + 9) (rB := base + 13) (rOut := base + 14) (r := r) (minB := base)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hm4 := stmtGf2MulMod_valid_above (base := base + 16) (rK := rK) (rF := rF) (rPow2K := rPow2K)
    (rA := base + 4) (rB := base + 14) (rOut := base + 14) (r := r) (minB := base)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hx3 := stmtGf2Xor_valid_above (base := base + 16) (rW := rK) (rA := base) (rB := base + 14)
    (rOut := base) (r := r) (minB := base) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hr1 : 1 ≤ r := by omega
  dsimp only [stmtLagrangeEval]
  refine stmtSeqList_valid _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl
  · simp [LSStmt.valid]; omega
  · simp [LSStmt.valid]; omega
  · simp [LSStmt.valid]; omega
  · refine LSStmt.valid_mono le_rfl hmB _ (stmtForLt_valid (base := base) (by omega) (by omega) (by omega) ?_)
    dsimp only [LSStmt.valid]; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.and_true]
    refine ⟨⟨⟨hr1, by omega⟩, by omega⟩, hpA, ⟨⟨hr1, by omega⟩, by omega⟩, stmtSeqList_valid _ fun s' hs' => ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp [LSStmt.valid]; omega
    · simp [LSStmt.valid]; omega
    · simp [LSStmt.valid]; omega
    · simp [LSStmt.valid]; omega
    · refine stmtForLt_valid (base := base) (by omega) (by omega) (by omega) ?_
      dsimp only [LSStmt.valid]; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.and_true]
      refine ⟨⟨⟨hr1, by omega⟩, by omega⟩, hpB, ⟨⟨hr1, by omega⟩, by omega⟩,
        ⟨⟨by omega, by omega⟩, ⟨⟨hr1, by omega⟩, by omega⟩, stmtSeqList_valid _ fun s'' hs'' => ?_⟩⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hs''
      rcases hs'' with rfl | rfl | rfl | rfl
      · exact hx1
      · exact hm1
      · exact hx2
      · exact hm2
    · simp [LSStmt.valid]; omega
    · simp [LSStmt.valid]; omega
    · simp [LSStmt.valid]; omega
    · exact hpow
    · exact hm3
    · exact hm4
    · exact hx3
  · simp [LSStmt.valid]; omega

/-- Big-step specification of `stmtLagrangeEval`. -/
theorem stmtLagrangeEval_spec {red : Word → Word} {redLen : Nat → Nat} {Mf : LSMachine}
    (hMf : Mf.WellFormed) (hr1f : 1 ≤ Mf.numRegs)
    (hflen : ∀ w, (red w).length = redLen w.length)
    (hbf : ∀ n, redLen n ≤ lsRegBound Mf.spaceExp n)
    (hspecf : ∀ w i, i < redLen w.length →
      lsHaltsWithFrom Mf w i (OracleCircuit.lookup (red w) i))
    {rK rF rPow2K rR rM rVLen rRedLen rCodeBound rCode0 rZ rOut base r B : Nat}
    {x : Word} {rg : Nat → Nat}
    (hK : rK < base) (hF : rF < base) (hP : rPow2K < base) (hR : rR < base)
    (hM : rM < base) (hVL : rVLen < base) (hRL : rRedLen < base) (hCB : rCodeBound < base)
    (hC0 : rCode0 < base) (hZ : rZ < base) (hO : rOut < base)
    (hr : base + 45 + Mf.numRegs ≤ r) (hvr : ValidRegs B r rg)
    (hk2 : 2 ≤ rg rK) (hPow : rg rPow2K = 2 ^ rg rK)
    (hf1 : 2 ^ rg rK ≤ rg rF) (hf2 : rg rF < 2 ^ (rg rK + 1)) (hPow2 : 2 ^ (rg rK + 1) < B)
    (hCB_eq : rg rCodeBound = (2 ^ rg rK) ^ (2 * rg rR))
    (hVL_eq : rg rVLen = (2 * rg rR + 2) * rg rK + rg rR + 3 + x.length)
    (hRL_eq : rg rRedLen = redLen (rg rVLen))
    (hZ_lt : rg rZ < 2 ^ rg rK)
    (hBMf : inlineLSBound Mf (rg rVLen) ≤ B)
    (hBPkt : (2 * rg rR + 2) * rg rK + rg rR + 4 ≤ B) :
    let Q := 2 ^ rg rK
    let pktRed := fun c => red (encodeTuplePacket x (rg rK) (rg rF) (rg rR) c)
    let has := tupleFiberHas Q (rg rR) pktRed (pktRed (rg rCode0))
    let val := tupleFiberVal Q (rg rR) pktRed (pktRed (rg rCode0))
    ∃ rg', LSBigStep r B x
        (stmtLagrangeEval Mf rK rF rPow2K rR rM rVLen rRedLen rCodeBound rCode0 rZ rOut base) rg rg' ∧
      rg' rOut = natLagrangeEval (rg rK) (rg rF) (rg rM) has val (rg rZ) ∧
      ∀ j < base, j ≠ rOut → rg' j = rg j := by
  intro Q pktRed has val
  let k := rg rK; let f := rg rF; let m := rg rM; let z := rg rZ
  have hk1 : 1 ≤ k := by omega
  have hB0 : 0 < B := by omega
  have hQpos : 0 < Q := Nat.pow_pos (by decide)
  have hQge4 : 4 ≤ Q := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk2)
  have hQB : Q < B := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hPow2
  have hB2 : 2 ≤ B := by omega
  have hB3 : 3 ≤ B := by omega
  let rSum := base; let rCntA := base + 1; let rA := base + 2; let rHasA := base + 3
  let rValA := base + 4; let rCntB := base + 5; let rB := base + 6; let rHasB := base + 7
  let rValB := base + 8; let rNum := base + 9; let rDen := base + 10; let rDiff := base + 11
  let rExp := base + 12; let rDenInv := base + 13; let rTerm := base + 14; let rOne := base + 15
  let sub := base + 16
  let s1 := updateReg r B rg rSum 0; let s2 := updateReg r B s1 rCntA 0; let s3 := updateReg r B s2 rOne 1
  have hs3_sum : s3 rSum = 0 := by
    dsimp only [s3, s2, s1]
    rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_same (by omega), Nat.zero_mod]
  have hs3_cnt : s3 rCntA = 0 := by
    dsimp only [s3, s2]; rw [updateReg_ne (by omega), updateReg_same (by omega), Nat.zero_mod]
  have hs3_one : s3 rOne = 1 := by
    dsimp only [s3]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hB2]
  have hs3_lt : ∀ j < base, s3 j = rg j := fun j hj => by
    dsimp only [s3, s2, s1]; rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega)]
  let preInit : List LSStmt := [.setConst rSum 0, .setConst rCntA 0, .setConst rOne 1]
  have hPre : LSBigStep r B x (stmtSeqList preInit) rg s3 :=
    LSBigStep.seq (LSBigStep.setConst _ _ rg)
      (LSBigStep.seq (LSBigStep.setConst _ _ s1) (LSBigStep.setConst _ _ s2))
  let pts := firstMAlphas Q m has
  let outerStep : Nat → Nat → Nat := fun acc α => gf2Xor acc (natLagrangeTerm k f pts val α z)
  let simA := fun t => (List.range t).foldl (fun (p : Nat × Nat) α =>
    if p.1 < m ∧ has α = true then (p.1 + 1, outerStep p.2 α) else p) (0, 0)
  have hval_lt : ∀ α, val α < Q := fun α => tupleFiberVal_lt hQpos _ _ α
  have hterm_lt : ∀ α, natLagrangeTerm k f pts val α z < Q :=
    fun α => gf2MulMod_lt_pow hf1 hf2 (hval_lt α)
  have hsimA_lt : ∀ t, (simA t).2 < Q := fun t => by
    have h0 := (foldl_range_firstM has outerStep m 0 t).2
    dsimp only [simA] at h0 ⊢; rw [h0]
    have hfold : ∀ (l : List Nat) (acc : Nat), acc < Q → l.foldl outerStep acc < Q := fun l => by
      induction l with
      | nil => intro acc h; exact h
      | cons a rest ih => intro acc h; simp only [List.foldl_cons]; exact ih _ (gf2Xor_lt_pow h (hterm_lt a))
    exact hfold _ 0 hQpos
  have hProbe : ∀ (rAl rHas rVal : Nat) (st : Nat → Nat),
      rAl < sub → rHas < sub → rVal < sub → rHas ≠ rVal →
      ValidRegs B r st → (∀ j < base, st j = rg j) →
      ∃ st', LSBigStep r B x
          (stmtTupleFiberProbe Mf rK rF rPow2K rR rVLen rRedLen rCodeBound rCode0 rAl rHas rVal sub)
          st st' ∧
        ValidRegs B r st' ∧ st' rHas = (if has (st rAl) then 1 else 0) ∧
        st' rVal = val (st rAl) ∧ ∀ j < sub, j ≠ rHas → j ≠ rVal → st' j = st j := by
    intro rAl rHas rVal st hal hha hva hne hvrS hltS
    obtain ⟨st', hS, hO1, hO2, hPr⟩ := stmtTupleFiberProbe_spec hMf hr1f hflen hbf hspecf
      (rK := rK) (rF := rF) (rPow2K := rPow2K) (rR := rR) (rVLen := rVLen)
      (rRedLen := rRedLen) (rCodeBound := rCodeBound) (rCode0 := rCode0)
      (rAlpha := rAl) (rOutHas := rHas) (rOutVal := rVal)
      (base := sub) (r := r) (B := B) (x := x) (rg := st)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      hal hha hva hne (by omega) hvrS hB2
      (by rw [hltS rPow2K hP, hltS rK hK, hPow])
      (by rw [hltS rCodeBound hCB, hltS rR hR, hltS rK hK, hCB_eq])
      (by rw [hltS rVLen hVL, hltS rR hR, hltS rK hK, hVL_eq])
      (by rw [hltS rRedLen hRL, hltS rVLen hVL, hRL_eq])
      (by rw [hltS rVLen hVL]; exact hBMf) (by rw [hltS rR hR, hltS rK hK]; exact hBPkt)
    refine ⟨st', hS, hS.validRegs hB0 hvrS, ?_, ?_, hPr⟩
    · simpa only [hltS rK hK, hltS rF hF, hltS rR hR, hltS rCode0 hC0] using hO1
    · simpa only [hltS rK hK, hltS rF hF, hltS rR hR, hltS rCode0 hC0] using hO2
  have hXor : ∀ (r1 r2 rOut0 : Nat) (st : Nat → Nat),
      r1 < sub → r2 < sub → rOut0 < sub → ValidRegs B r st → (∀ j < base, st j = rg j) →
      st r1 < Q → st r2 < Q →
      ∃ st', LSBigStep r B x (stmtGf2Xor sub rK r1 r2 rOut0) st st' ∧
        ValidRegs B r st' ∧ st' rOut0 = gf2Xor (st r1) (st r2) ∧
        ∀ j < sub, j ≠ rOut0 → st' j = st j := by
    intro r1 r2 rOut0 st h1 h2 h3 hvrS hltS ha hb
    obtain ⟨st', hS, hOut0, hPr⟩ := stmtGf2Xor_spec (base := sub) (rW := rK) (rA := r1) (rB := r2)
      (rOut := rOut0) (r := r) (B := B) (x := x) (rg := st)
      (by omega) h1 h2 h3 (by omega) hvrS hB3
      (by rw [hltS rK hK]; exact ha) (by rw [hltS rK hK]; exact hb) (by rw [hltS rK hK]; exact hQB)
    exact ⟨st', hS, hS.validRegs hB0 hvrS, hOut0, hPr⟩
  have hMul : ∀ (r1 r2 rOut0 : Nat) (st : Nat → Nat),
      r1 < sub → r2 < sub → rOut0 < sub → ValidRegs B r st → (∀ j < base, st j = rg j) →
      st r1 < Q →
      ∃ st', LSBigStep r B x (stmtGf2MulMod sub rK rF rPow2K r1 r2 rOut0) st st' ∧
        ValidRegs B r st' ∧ st' rOut0 = gf2MulMod k f (st r1) (st r2) ∧
        ∀ j < sub, j ≠ rOut0 → st' j = st j := by
    intro r1 r2 rOut0 st h1 h2 h3 hvrS hltS ha
    obtain ⟨st', hS, hOut0, hPr⟩ := stmtGf2MulMod_spec (base := sub) (rK := rK) (rF := rF)
      (rPow2K := rPow2K) (rA := r1) (rB := r2) (rOut := rOut0) (r := r) (B := B) (x := x) (rg := st)
      (by omega) (by omega) (by omega) h1 h2 h3 (by omega) hvrS
      (by rw [hltS rK hK]; exact hk1) (by rw [hltS rPow2K hP, hltS rK hK, hPow])
      (by rw [hltS rK hK, hltS rF hF]; exact hf1) (by rw [hltS rK hK, hltS rF hF]; exact hf2)
      (by rw [hltS rK hK]; exact hPow2) (by rw [hltS rK hK]; exact ha)
    exact ⟨st', hS, hS.validRegs hB0 hvrS, by simpa only [hltS rK hK, hltS rF hF] using hOut0, hPr⟩
  let bBody := LSStmt.ifLt rCntB rM
    (.seq (stmtTupleFiberProbe Mf rK rF rPow2K rR rVLen rRedLen rCodeBound rCode0 rB rHasB rValB sub)
      (.ifEq rHasB rOne
        (.seq (.inc rCntB)
          (.ifEq rB rA .skip
            (stmtSeqList
              [ stmtGf2Xor sub rK rZ rB rDiff, stmtGf2MulMod sub rK rF rPow2K rNum rDiff rNum,
                stmtGf2Xor sub rK rA rB rDiff, stmtGf2MulMod sub rK rF rPow2K rDen rDiff rDen ])))
        .skip))
    .skip
  let aBody := LSStmt.ifLt rCntA rM
    (.seq (stmtTupleFiberProbe Mf rK rF rPow2K rR rVLen rRedLen rCodeBound rCode0 rA rHasA rValA sub)
      (.ifEq rHasA rOne
        (stmtSeqList
          [ .inc rCntA, .setConst rNum 1, .setConst rDen 1, .setConst rCntB 0, stmtForLt rB rPow2K bBody,
            .copy rExp rPow2K, .dec rExp, .dec rExp,
            stmtGf2PowMod sub rK rF rPow2K rDen rExp rDenInv,
            stmtGf2MulMod sub rK rF rPow2K rNum rDenInv rTerm,
            stmtGf2MulMod sub rK rF rPow2K rValA rTerm rTerm,
            stmtGf2Xor sub rK rSum rTerm rSum ])
        .skip))
    .skip
  let InvA : Nat → (Nat → Nat) → Prop := fun t st =>
    ValidRegs B r st ∧ st rCntA = (simA t).1 ∧ st rSum = (simA t).2 ∧ st rOne = 1 ∧ ∀ j < base, st j = rg j
  obtain ⟨s4, hLoopA, _, _, hInvA⟩ := lsBigStep_forLt (r := r) (B := B) (x := x) (rI := rA)
    (rBound := rPow2K) (body := aBody) (by omega) (by omega) InvA s3 (by rw [hs3_lt rPow2K hP, hPow]; exact hQB)
    ⟨validRegs_updateReg hB0 (hPre.validRegs hB0 hvr) _ _,
     by rw [updateReg_ne (by omega), hs3_cnt]; rfl, by rw [updateReg_ne (by omega), hs3_sum]; rfl,
     by rw [updateReg_ne (by omega), hs3_one], fun j hj => by rw [updateReg_ne (by omega), hs3_lt j hj]⟩
    (fun α st hαlt hα_st _ ⟨hvr_st, hcnt_st, hsum_st, hone_st, hlt_st⟩ => by
      have hα_Q : α < Q := by rw [hs3_lt rPow2K hP, hPow] at hαlt; exact hαlt
      have hα_step : simA (α + 1) =
          if (simA α).1 < m ∧ has α = true then ((simA α).1 + 1, outerStep (simA α).2 α) else simA α := by
        dsimp only [simA]; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hcntM : st rCntA < st rM
      · obtain ⟨st1, hP1, hvr_st1, hP1_has, hP1_val, hP1_pres⟩ :=
          hProbe rA rHasA rValA st (by omega) (by omega) (by omega) (by omega) hvr_st hlt_st
        have hst1_lt : ∀ j < base, st1 j = rg j :=
          fun j hj => by rw [hP1_pres j (by omega) (by omega) (by omega), hlt_st j hj]
        have hst1_α : st1 rA = α := by rw [hP1_pres rA (by omega) (by omega) (by omega), hα_st]
        have hst1_sum : st1 rSum = (simA α).2 := by
          rw [hP1_pres rSum (by omega) (by omega) (by omega), hsum_st]
        have hst1_cnt : st1 rCntA = (simA α).1 := by
          rw [hP1_pres rCntA (by omega) (by omega) (by omega), hcnt_st]
        have hst1_one : st1 rOne = 1 := by rw [hP1_pres rOne (by omega) (by omega) (by omega), hone_st]
        have hhas_eq : st1 rHasA = (if has α then 1 else 0) := by rwa [hα_st] at hP1_has
        have hval_eq : st1 rValA = val α := by rwa [hα_st] at hP1_val
        cases hhasα : has α
        · have hne : st1 rHasA ≠ st1 rOne := by rw [hhas_eq, hhasα, hst1_one]; decide
          refine ⟨st1, LSBigStep.ifLtTrue hcntM (LSBigStep.seq hP1 (LSBigStep.ifEqFalse hne (LSBigStep.skip st1))),
            hst1_α, by rw [hst1_lt rPow2K hP, hs3_lt rPow2K hP], validRegs_updateReg hB0 hvr_st1 _ _,
            by rw [updateReg_ne (by omega), hst1_cnt, hα_step, hhasα]; simp,
            by rw [updateReg_ne (by omega), hst1_sum, hα_step, hhasα]; simp,
            by rw [updateReg_ne (by omega), hst1_one], fun j hj => by rw [updateReg_ne (by omega), hst1_lt j hj]⟩
        · have heq : st1 rHasA = st1 rOne := by simp only [hhas_eq, hhasα, hst1_one, ↓reduceIte]
          have hcnt_lt_m : (simA α).1 < m := by rw [← hcnt_st]; rwa [hlt_st rM hM] at hcntM
          have hcnt1_B : (simA α).1 + 1 < B := lt_of_le_of_lt hcnt_lt_m ((hvr rM).1 (by omega))
          let t1 := updateReg r B st1 rCntA (st1 rCntA + 1); let t2 := updateReg r B t1 rNum 1
          let t3 := updateReg r B t2 rDen 1; let t4 := updateReg r B t3 rCntB 0
          have ht4_pres : ∀ j, j ≠ rCntA → j ≠ rNum → j ≠ rDen → j ≠ rCntB → t4 j = st1 j :=
            fun j h1 h2 h3 h4 => by
              dsimp only [t4, t3, t2, t1]; rw [updateReg_ne h4, updateReg_ne h3, updateReg_ne h2, updateReg_ne h1]
          have ht4_cntA : t4 rCntA = (simA α).1 + 1 := by
            dsimp only [t4, t3, t2, t1]; rw [updateReg_ne (by omega), updateReg_ne (by omega),
              updateReg_ne (by omega), updateReg_same (by omega), hst1_cnt, Nat.mod_eq_of_lt hcnt1_B]
          have ht4_num : t4 rNum = 1 := by
            dsimp only [t4, t3, t2]; rw [updateReg_ne (by omega), updateReg_ne (by omega),
              updateReg_same (by omega), Nat.mod_eq_of_lt hB2]
          have ht4_den : t4 rDen = 1 := by
            dsimp only [t4, t3]; rw [updateReg_ne (by omega), updateReg_same (by omega), Nat.mod_eq_of_lt hB2]
          have ht4_cntB : t4 rCntB = 0 := by dsimp only [t4]; rw [updateReg_same (by omega), Nat.zero_mod]
          have ht4_lt : ∀ j < base, t4 j = rg j :=
            fun j hj => by rw [ht4_pres j (by omega) (by omega) (by omega) (by omega), hst1_lt j hj]
          have hPreB : LSBigStep r B x
              (stmtSeqList [.inc rCntA, .setConst rNum 1, .setConst rDen 1, .setConst rCntB 0]) st1 t4 :=
            LSBigStep.seq (LSBigStep.inc _ st1) (LSBigStep.seq (LSBigStep.setConst _ _ t1)
              (LSBigStep.seq (LSBigStep.setConst _ _ t2) (LSBigStep.setConst _ _ t3)))
          let ndStep : Nat × Nat → Nat → Nat × Nat := fun p β =>
            if β = α then p else (gf2MulMod k f p.1 (gf2Xor z β), gf2MulMod k f p.2 (gf2Xor α β))
          let simB := fun u => (List.range u).foldl (fun (p : Nat × (Nat × Nat)) β =>
            if p.1 < m ∧ has β = true then (p.1 + 1, ndStep p.2 β) else p) (0, (1, 1))
          let PresB : (Nat → Nat) → Prop := fun stb =>
            stb rA = α ∧ stb rCntA = (simA α).1 + 1 ∧ stb rValA = val α ∧
            stb rSum = (simA α).2 ∧ stb rOne = 1 ∧ ∀ j < base, stb j = rg j
          let InvB : Nat → (Nat → Nat) → Prop := fun u stb =>
            ValidRegs B r stb ∧ stb rCntB = (simB u).1 ∧ stb rNum = (simB u).2.1 ∧
            stb rDen = (simB u).2.2 ∧ stb rNum < Q ∧ stb rDen < Q ∧ PresB stb
          have hPresB_upd : ∀ st rx v, rx ≠ rA → rx ≠ rCntA → rx ≠ rValA → rx ≠ rSum → rx ≠ rOne →
              base ≤ rx → PresB st → PresB (updateReg r B st rx v) :=
            fun st rx v h1 h2 h3 h4 h5 h6 ⟨pa, pc, pv, ps, po, pl⟩ =>
              ⟨by rw [updateReg_ne h1.symm, pa], by rw [updateReg_ne h2.symm, pc],
                by rw [updateReg_ne h3.symm, pv], by rw [updateReg_ne h4.symm, ps],
                by rw [updateReg_ne h5.symm, po], fun j hj => by rw [updateReg_ne (by omega), pl j hj]⟩
          have ht4_presB : PresB t4 :=
            ⟨by rw [ht4_pres rA (by omega) (by omega) (by omega) (by omega), hst1_α], ht4_cntA,
             by rw [ht4_pres rValA (by omega) (by omega) (by omega) (by omega), hval_eq],
             by rw [ht4_pres rSum (by omega) (by omega) (by omega) (by omega), hst1_sum],
             by rw [ht4_pres rOne (by omega) (by omega) (by omega) (by omega), hst1_one], ht4_lt⟩
          obtain ⟨t5, hLoopB, _, _, hInvB⟩ := lsBigStep_forLt (r := r) (B := B) (x := x)
            (rI := rB) (rBound := rPow2K) (body := bBody) (by omega) (by omega) InvB t4
            (by rw [ht4_lt rPow2K hP, hPow]; exact hQB)
            ⟨validRegs_updateReg hB0 (hPreB.validRegs hB0 hvr_st1) _ _,
             by rw [updateReg_ne (by omega), ht4_cntB]; rfl, by rw [updateReg_ne (by omega), ht4_num]; rfl,
             by rw [updateReg_ne (by omega), ht4_den]; rfl, by rw [updateReg_ne (by omega), ht4_num]; omega,
             by rw [updateReg_ne (by omega), ht4_den]; omega,
             hPresB_upd t4 rB 0 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) ht4_presB⟩
            (fun β stB hβlt hβ_st _ ⟨hvrB, hcntB, hnumB, hdenB, hnumLt, hdenLt, hPB_inv⟩ => by
              have ⟨hαB, hcntAB, hvalAB, hsumB, honeB, hltB⟩ := hPB_inv
              have hβ_Q : β < Q := by rw [ht4_lt rPow2K hP, hPow] at hβlt; exact hβlt
              have hβ_step : simB (β + 1) =
                  if (simB β).1 < m ∧ has β = true then ((simB β).1 + 1, ndStep (simB β).2 β) else simB β := by
                dsimp only [simB]; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
              have hFinB : ∀ st', st' rCntB = (simB (β + 1)).1 → st' rNum = (simB (β + 1)).2.1 →
                  st' rDen = (simB (β + 1)).2.2 → st' rNum < Q → st' rDen < Q → st' rB = β →
                  st' rPow2K = rg rPow2K → ValidRegs B r st' → PresB st' →
                  st' rB = β ∧ st' rPow2K = t4 rPow2K ∧
                    InvB (β + 1) (updateReg r B st' rB (β + 1)) := by
                intro st' hc hn hd hnl hdl hrb hrp hvr' hpr'
                exact ⟨hrb, by rw [hrp, ht4_lt rPow2K hP], validRegs_updateReg hB0 hvr' _ _,
                  by rw [updateReg_ne (by omega), hc], by rw [updateReg_ne (by omega), hn],
                  by rw [updateReg_ne (by omega), hd], by rw [updateReg_ne (by omega)]; exact hnl,
                  by rw [updateReg_ne (by omega)]; exact hdl,
                  hPresB_upd st' rB (β + 1) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hpr'⟩
              by_cases hcntBM : stB rCntB < stB rM
              · obtain ⟨u1, hPB, hvr_u1, hPB_has, _, hPB_pres⟩ :=
                  hProbe rB rHasB rValB stB (by omega) (by omega) (by omega) (by omega) hvrB hltB
                have hu1_lt : ∀ j < base, u1 j = rg j :=
                  fun j hj => by rw [hPB_pres j (by omega) (by omega) (by omega), hltB j hj]
                have hu1_pres : ∀ j < sub, j ≠ rHasB → j ≠ rValB → u1 j = stB j :=
                  fun j hj h1 h2 => hPB_pres j hj h1 h2
                have hu1_prB : PresB u1 :=
                  ⟨by rw [hu1_pres rA (by omega) (by omega) (by omega), hαB],
                   by rw [hu1_pres rCntA (by omega) (by omega) (by omega), hcntAB],
                   by rw [hu1_pres rValA (by omega) (by omega) (by omega), hvalAB],
                   by rw [hu1_pres rSum (by omega) (by omega) (by omega), hsumB],
                   by rw [hu1_pres rOne (by omega) (by omega) (by omega), honeB], hu1_lt⟩
                have hu1_has : u1 rHasB = (if has β then 1 else 0) := by rwa [hβ_st] at hPB_has
                cases hhasβ : has β
                · have hneB : u1 rHasB ≠ u1 rOne := by rw [hu1_has, hhasβ, hu1_prB.2.2.2.2.1]; decide
                  have hbS : LSBigStep r B x bBody stB u1 :=
                    LSBigStep.ifLtTrue hcntBM (LSBigStep.seq hPB (LSBigStep.ifEqFalse hneB (LSBigStep.skip u1)))
                  have hF := hFinB u1
                    (by rw [hu1_pres rCntB (by omega) (by omega) (by omega), hcntB, hβ_step, hhasβ]; simp)
                    (by rw [hu1_pres rNum (by omega) (by omega) (by omega), hnumB, hβ_step, hhasβ]; simp)
                    (by rw [hu1_pres rDen (by omega) (by omega) (by omega), hdenB, hβ_step, hhasβ]; simp)
                    (by rw [hu1_pres rNum (by omega) (by omega) (by omega)]; exact hnumLt)
                    (by rw [hu1_pres rDen (by omega) (by omega) (by omega)]; exact hdenLt)
                    (by rw [hu1_pres rB (by omega) (by omega) (by omega), hβ_st])
                    (hu1_lt rPow2K hP) hvr_u1 hu1_prB
                  exact ⟨u1, hbS, hF.1, hF.2.1, hF.2.2⟩
                · have heqB : u1 rHasB = u1 rOne := by simp only [hu1_has, hhasβ, hu1_prB.2.2.2.2.1, ↓reduceIte]
                  have hcntBM_lt : (simB β).1 < m := by rw [← hcntB]; rwa [hltB rM hM] at hcntBM
                  have hcntB1_B : (simB β).1 + 1 < B := lt_of_le_of_lt hcntBM_lt ((hvr rM).1 (by omega))
                  let u2 := updateReg r B u1 rCntB (u1 rCntB + 1)
                  have hvr_u2 : ValidRegs B r u2 := validRegs_updateReg hB0 hvr_u1 _ _
                  have hu2_pres : ∀ j, j ≠ rCntB → u2 j = u1 j := fun j hj => updateReg_ne hj u1
                  have hu2_cntB : u2 rCntB = (simB β).1 + 1 := by
                    dsimp only [u2]; rw [updateReg_same (by omega),
                      hu1_pres rCntB (by omega) (by omega) (by omega), hcntB, Nat.mod_eq_of_lt hcntB1_B]
                  have hu2_β : u2 rB = β := by
                    rw [hu2_pres rB (by omega), hu1_pres rB (by omega) (by omega) (by omega), hβ_st]
                  have hu2_num : u2 rNum = (simB β).2.1 := by
                    rw [hu2_pres rNum (by omega), hu1_pres rNum (by omega) (by omega) (by omega), hnumB]
                  have hu2_den : u2 rDen = (simB β).2.2 := by
                    rw [hu2_pres rDen (by omega), hu1_pres rDen (by omega) (by omega) (by omega), hdenB]
                  have hu2_prB : PresB u2 :=
                    hPresB_upd u1 rCntB (u1 rCntB + 1) (by omega) (by omega) (by omega) (by omega) (by omega)
                      (by omega) hu1_prB
                  by_cases hβα : β = α
                  · have hstep_nd : ndStep (simB β).2 β = (simB β).2 := by
                      dsimp only [ndStep]; simp only [hβα, ↓reduceIte]
                    have hbS : LSBigStep r B x bBody stB u2 := LSBigStep.ifLtTrue hcntBM (LSBigStep.seq hPB
                      (LSBigStep.ifEqTrue heqB (LSBigStep.seq (LSBigStep.inc rCntB u1)
                        (LSBigStep.ifEqTrue (show u2 rB = u2 rA by rw [hu2_β, hu2_prB.1, hβα]) (LSBigStep.skip u2)))))
                    have hF := hFinB u2
                      (by rw [hu2_cntB, hβ_step]; simp only [hcntBM_lt, hhasβ, and_self, ↓reduceIte])
                      (by rw [hu2_num, hβ_step]; simp only [hcntBM_lt, hhasβ, and_self, ↓reduceIte, hstep_nd])
                      (by rw [hu2_den, hβ_step]; simp only [hcntBM_lt, hhasβ, and_self, ↓reduceIte, hstep_nd])
                      (by rw [hu2_num, ← hnumB]; exact hnumLt) (by rw [hu2_den, ← hdenB]; exact hdenLt)
                      hu2_β (hu2_prB.2.2.2.2.2 rPow2K hP) hvr_u2 hu2_prB
                    exact ⟨u2, hbS, hF.1, hF.2.1, hF.2.2⟩
                  · have hneβα : u2 rB ≠ u2 rA := by rw [hu2_β, hu2_prB.1]; exact hβα
                    obtain ⟨u3, hx1, hvr_u3, hx1_o, hx1_p⟩ := hXor rZ rB rDiff u2 (by omega) (by omega) (by omega)
                      hvr_u2 hu2_prB.2.2.2.2.2 (by rw [hu2_prB.2.2.2.2.2 rZ hZ]; exact hZ_lt)
                      (by rw [hu2_β]; exact hβ_Q)
                    have hu3_lt : ∀ j < base, u3 j = rg j :=
                      fun j hj => by rw [hx1_p j (by omega) (by omega), hu2_prB.2.2.2.2.2 j hj]
                    have hu3_diff : u3 rDiff = gf2Xor z β := by rw [hx1_o, hu2_prB.2.2.2.2.2 rZ hZ, hu2_β]
                    obtain ⟨u4, hm1, hvr_u4, hm1_o, hm1_p⟩ := hMul rNum rDiff rNum u3 (by omega) (by omega) (by omega)
                      hvr_u3 hu3_lt (by rw [hx1_p rNum (by omega) (by omega), hu2_num, ← hnumB]; exact hnumLt)
                    have hu4_lt : ∀ j < base, u4 j = rg j :=
                      fun j hj => by rw [hm1_p j (by omega) (by omega), hu3_lt j hj]
                    have hu4_num : u4 rNum = gf2MulMod k f (simB β).2.1 (gf2Xor z β) := by
                      rw [hm1_o, hx1_p rNum (by omega) (by omega), hu2_num, hu3_diff]
                    have hu4_α : u4 rA = α := by
                      rw [hm1_p rA (by omega) (by omega), hx1_p rA (by omega) (by omega), hu2_prB.1]
                    have hu4_β : u4 rB = β := by
                      rw [hm1_p rB (by omega) (by omega), hx1_p rB (by omega) (by omega), hu2_β]
                    obtain ⟨u5, hx2, hvr_u5, hx2_o, hx2_p⟩ := hXor rA rB rDiff u4 (by omega) (by omega) (by omega)
                      hvr_u4 hu4_lt (by rw [hu4_α]; exact hα_Q) (by rw [hu4_β]; exact hβ_Q)
                    have hu5_lt : ∀ j < base, u5 j = rg j :=
                      fun j hj => by rw [hx2_p j (by omega) (by omega), hu4_lt j hj]
                    have hu5_diff : u5 rDiff = gf2Xor α β := by rw [hx2_o, hu4_α, hu4_β]
                    have hu5_den : u5 rDen = (simB β).2.2 := by
                      rw [hx2_p rDen (by omega) (by omega), hm1_p rDen (by omega) (by omega),
                        hx1_p rDen (by omega) (by omega), hu2_den]
                    obtain ⟨u6, hm2, hvr_u6, hm2_o, hm2_p⟩ := hMul rDen rDiff rDen u5 (by omega) (by omega) (by omega)
                      hvr_u5 hu5_lt (by rw [hu5_den, ← hdenB]; exact hdenLt)
                    have hstep_nd : ndStep (simB β).2 β =
                        (gf2MulMod k f (simB β).2.1 (gf2Xor z β), gf2MulMod k f (simB β).2.2 (gf2Xor α β)) := by
                      dsimp only [ndStep]; simp only [hβα, ↓reduceIte]
                    have hu6_den : u6 rDen = gf2MulMod k f (simB β).2.2 (gf2Xor α β) := by
                      rw [hm2_o, hu5_den, hu5_diff]
                    have hu6_pres : ∀ j < sub, j ≠ rNum → j ≠ rDen → j ≠ rDiff → u6 j = u2 j :=
                      fun j hj hn hd hdi => by rw [hm2_p j hj hd, hx2_p j hj hdi, hm1_p j hj hn, hx1_p j hj hdi]
                    have hu6_prB : PresB u6 :=
                      ⟨by rw [hu6_pres rA (by omega) (by omega) (by omega) (by omega), hu2_prB.1],
                       by rw [hu6_pres rCntA (by omega) (by omega) (by omega) (by omega), hu2_prB.2.1],
                       by rw [hu6_pres rValA (by omega) (by omega) (by omega) (by omega), hu2_prB.2.2.1],
                       by rw [hu6_pres rSum (by omega) (by omega) (by omega) (by omega), hu2_prB.2.2.2.1],
                       by rw [hu6_pres rOne (by omega) (by omega) (by omega) (by omega), hu2_prB.2.2.2.2.1],
                       fun j hj => by rw [hm2_p j (by omega) (by omega), hu5_lt j hj]⟩
                    have hbS : LSBigStep r B x bBody stB u6 := LSBigStep.ifLtTrue hcntBM (LSBigStep.seq hPB
                      (LSBigStep.ifEqTrue heqB (LSBigStep.seq (LSBigStep.inc rCntB u1) (LSBigStep.ifEqFalse hneβα
                        (LSBigStep.seq hx1 (LSBigStep.seq hm1 (LSBigStep.seq hx2 hm2)))))))
                    have hF := hFinB u6
                      (by rw [hu6_pres rCntB (by omega) (by omega) (by omega) (by omega), hu2_cntB, hβ_step]
                          simp only [hcntBM_lt, hhasβ, and_self, ↓reduceIte])
                      (by rw [hm2_p rNum (by omega) (by omega), hx2_p rNum (by omega) (by omega), hu4_num, hβ_step]
                          simp only [hcntBM_lt, hhasβ, and_self, ↓reduceIte, hstep_nd])
                      (by rw [hu6_den, hβ_step]; simp only [hcntBM_lt, hhasβ, and_self, ↓reduceIte, hstep_nd])
                      (by rw [hm2_p rNum (by omega) (by omega), hx2_p rNum (by omega) (by omega), hu4_num]
                          exact gf2MulMod_lt_pow hf1 hf2 (by rw [← hnumB]; exact hnumLt))
                      (by rw [hu6_den]; exact gf2MulMod_lt_pow hf1 hf2 (by rw [← hdenB]; exact hdenLt))
                      (by rw [hu6_pres rB (by omega) (by omega) (by omega) (by omega), hu2_β])
                      (hu6_prB.2.2.2.2.2 rPow2K hP) hvr_u6 hu6_prB
                    exact ⟨u6, hbS, hF.1, hF.2.1, hF.2.2⟩
              · have hcntB_ge : m ≤ (simB β).1 := by rw [← hcntB]; rw [hltB rM hM] at hcntBM; omega
                have hnotB : ¬ ((simB β).1 < m ∧ has β = true) := fun h => absurd h.1 (by omega)
                have hF := hFinB stB
                  (by rw [hcntB, hβ_step]; simp only [hnotB, ↓reduceIte])
                  (by rw [hnumB, hβ_step]; simp only [hnotB, ↓reduceIte])
                  (by rw [hdenB, hβ_step]; simp only [hnotB, ↓reduceIte])
                  hnumLt hdenLt hβ_st (hltB rPow2K hP) hvrB hPB_inv
                exact ⟨stB, LSBigStep.ifLtFalse hcntBM (LSBigStep.skip stB), hF.1, hF.2.1, hF.2.2⟩)
          have hpair_fst : ∀ (l : List Nat) (a b : Nat),
              (l.foldl ndStep (a, b)).1 =
                l.foldl (fun acc β => if β = α then acc else gf2MulMod k f acc (gf2Xor z β)) a := fun l => by
            induction l with
            | nil => intro a b; rfl
            | cons β rest ih => intro a b; dsimp only [List.foldl_cons, ndStep]; split_ifs <;> exact ih _ _
          have hpair_snd : ∀ (l : List Nat) (a b : Nat),
              (l.foldl ndStep (a, b)).2 =
                l.foldl (fun acc β => if β = α then acc else gf2MulMod k f acc (gf2Xor α β)) b := fun l => by
            induction l with
            | nil => intro a b; rfl
            | cons β rest ih => intro a b; dsimp only [List.foldl_cons, ndStep]; split_ifs <;> exact ih _ _
          obtain ⟨hvrB, _, hInv_numB, hInv_denB, hnum_ltB, _, hA_B, hcntA_B, hvalA_B, hsum_B, hone_B, ht5_lt⟩ := hInvB
          have hsimBQ : (simB Q).2 = pts.foldl ndStep (1, 1) := (foldl_range_firstM has ndStep m (1, 1) Q).2
          have ht5_num :
              t5 rNum = pts.foldl (fun acc β => if β = α then acc else gf2MulMod k f acc (gf2Xor z β)) 1 := by
            rw [hInv_numB, ht4_lt rPow2K hP, hPow, hsimBQ, hpair_fst]
          have ht5_den :
              t5 rDen = pts.foldl (fun acc β => if β = α then acc else gf2MulMod k f acc (gf2Xor α β)) 1 := by
            rw [hInv_denB, ht4_lt rPow2K hP, hPow, hsimBQ, hpair_snd]
          let t6 := updateReg r B t5 rExp (t5 rPow2K); let t7 := updateReg r B t6 rExp (t6 rExp - 1)
          let t8 := updateReg r B t7 rExp (t7 rExp - 1)
          have ht8_exp : t8 rExp = Q - 2 := by
            have ht6_e : t6 rExp = Q := by
              dsimp only [t6]; rw [updateReg_same (by omega), ht5_lt rPow2K hP, hPow, Nat.mod_eq_of_lt hQB]
            have ht7_e : t7 rExp = Q - 1 := by
              dsimp only [t7]; rw [updateReg_same (by omega), ht6_e, Nat.mod_eq_of_lt (by omega)]
            dsimp only [t8]; rw [updateReg_same (by omega), ht7_e, Nat.mod_eq_of_lt (by omega)]; omega
          have hvr_t8 : ValidRegs B r t8 :=
            validRegs_updateReg hB0 (validRegs_updateReg hB0 (validRegs_updateReg hB0 hvrB _ _) _ _) _ _
          have ht8_pres : ∀ j < sub, j ≠ rExp → t8 j = t5 j := fun j hj hne => by
            dsimp only [t8, t7, t6]; rw [updateReg_ne hne, updateReg_ne hne, updateReg_ne hne]
          have ht8_lt : ∀ j < base, t8 j = rg j :=
            fun j hj => by rw [ht8_pres j (by omega) (by omega), ht5_lt j hj]
          obtain ⟨t9, hPowS, ht9_o, ht9_p⟩ := stmtGf2PowMod_spec (base := sub) (rK := rK) (rF := rF)
            (rPow2K := rPow2K) (rA := rDen) (rExp := rExp) (rOut := rDenInv) (r := r) (B := B) (x := x) (rg := t8)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hvr_t8
            (by rw [ht8_lt rK hK]; exact hk1) (by rw [ht8_lt rPow2K hP, ht8_lt rK hK, hPow])
            (by rw [ht8_lt rK hK, ht8_lt rF hF]; exact hf1) (by rw [ht8_lt rK hK, ht8_lt rF hF]; exact hf2)
            (by rw [ht8_lt rK hK]; exact hPow2)
          have hvr_t9 : ValidRegs B r t9 := hPowS.validRegs hB0 hvr_t8
          have ht9_lt : ∀ j < base, t9 j = rg j := fun j hj => by rw [ht9_p j (by omega) (by omega), ht8_lt j hj]
          obtain ⟨t10, hm3, hvr_t10, hm3_o, hm3_p⟩ := hMul rNum rDenInv rTerm t9 (by omega) (by omega) (by omega)
            hvr_t9 ht9_lt
            (by rw [ht9_p rNum (by omega) (by omega), ht8_pres rNum (by omega) (by omega)]; exact hnum_ltB)
          have ht10_lt : ∀ j < base, t10 j = rg j := fun j hj => by rw [hm3_p j (by omega) (by omega), ht9_lt j hj]
          obtain ⟨t11, hm4, hvr_t11, hm4_o, hm4_p⟩ := hMul rValA rTerm rTerm t10 (by omega) (by omega) (by omega)
            hvr_t10 ht10_lt (by rw [hm3_p rValA (by omega) (by omega), ht9_p rValA (by omega) (by omega),
              ht8_pres rValA (by omega) (by omega), hvalA_B]; exact hval_lt α)
          have ht11_lt : ∀ j < base, t11 j = rg j := fun j hj => by rw [hm4_p j (by omega) (by omega), ht10_lt j hj]
          have ht11_term : t11 rTerm = natLagrangeTerm k f pts val α z := by
            rw [hm4_o, hm3_p rValA (by omega) (by omega), ht9_p rValA (by omega) (by omega),
              ht8_pres rValA (by omega) (by omega), hvalA_B, hm3_o, ht9_p rNum (by omega) (by omega),
              ht8_pres rNum (by omega) (by omega), ht5_num, ht9_o, ht8_lt rK hK, ht8_lt rF hF,
              ht8_pres rDen (by omega) (by omega), ht5_den, ht8_exp]
            rfl
          have ht11_sum : t11 rSum = (simA α).2 := by
            rw [hm4_p rSum (by omega) (by omega), hm3_p rSum (by omega) (by omega),
              ht9_p rSum (by omega) (by omega), ht8_pres rSum (by omega) (by omega), hsum_B]
          obtain ⟨t12, hx3, hvr_t12, hx3_o, hx3_p⟩ := hXor rSum rTerm rSum t11 (by omega) (by omega) (by omega)
            hvr_t11 ht11_lt (by rw [ht11_sum]; exact hsimA_lt α) (by rw [ht11_term]; exact hterm_lt α)
          have ht12_pres : ∀ j < sub, j ≠ rSum → j ≠ rTerm → j ≠ rDenInv → j ≠ rExp → t12 j = t5 j :=
            fun j hj hs ht hd he => by
              rw [hx3_p j hj hs, hm4_p j hj ht, hm3_p j hj ht, ht9_p j hj hd, ht8_pres j hj he]
          have hTailB := lsBigStep_seqList_append
            [.inc rCntA, .setConst rNum 1, .setConst rDen 1, .setConst rCntB 0]
            [stmtForLt rB rPow2K bBody, .copy rExp rPow2K, .dec rExp, .dec rExp,
             stmtGf2PowMod sub rK rF rPow2K rDen rExp rDenInv,
             stmtGf2MulMod sub rK rF rPow2K rNum rDenInv rTerm,
             stmtGf2MulMod sub rK rF rPow2K rValA rTerm rTerm,
             stmtGf2Xor sub rK rSum rTerm rSum]
            (by simp) (by simp) hPreB (LSBigStep.seq hLoopB (LSBigStep.seq (LSBigStep.copy _ _ t5)
              (LSBigStep.seq (LSBigStep.dec _ t6) (LSBigStep.seq (LSBigStep.dec _ t7)
                (LSBigStep.seq hPowS (LSBigStep.seq hm3 (LSBigStep.seq hm4 hx3)))))))
          refine ⟨t12, LSBigStep.ifLtTrue hcntM (LSBigStep.seq hP1 (LSBigStep.ifEqTrue heq hTailB)),
            by rw [ht12_pres rA (by omega) (by omega) (by omega) (by omega) (by omega), hA_B],
            by rw [ht12_pres rPow2K (by omega) (by omega) (by omega) (by omega) (by omega),
                ht5_lt rPow2K hP, hs3_lt rPow2K hP],
            validRegs_updateReg hB0 hvr_t12 _ _,
            by rw [updateReg_ne (by omega),
                ht12_pres rCntA (by omega) (by omega) (by omega) (by omega) (by omega), hcntA_B, hα_step]
               simp only [hcnt_lt_m, hhasα, and_self, ↓reduceIte],
            by rw [updateReg_ne (by omega), hx3_o, ht11_sum, ht11_term, hα_step]
               simp only [hcnt_lt_m, hhasα, and_self, ↓reduceIte]; rfl,
            by rw [updateReg_ne (by omega),
                ht12_pres rOne (by omega) (by omega) (by omega) (by omega) (by omega), hone_B],
            fun j hj => by rw [updateReg_ne (by omega),
              ht12_pres j (by omega) (by omega) (by omega) (by omega) (by omega), ht5_lt j hj]⟩
      · have hcnt_ge : m ≤ (simA α).1 := by rw [← hcnt_st]; rw [hlt_st rM hM] at hcntM; omega
        have hnotA : ¬ ((simA α).1 < m ∧ has α = true) := fun h => absurd h.1 (by omega)
        refine ⟨st, LSBigStep.ifLtFalse hcntM (LSBigStep.skip st), hα_st,
          by rw [hlt_st rPow2K hP, hs3_lt rPow2K hP], validRegs_updateReg hB0 hvr_st _ _,
          by rw [updateReg_ne (by omega), hcnt_st, hα_step]; simp only [hnotA, ↓reduceIte],
          by rw [updateReg_ne (by omega), hsum_st, hα_step]; simp only [hnotA, ↓reduceIte],
          by rw [updateReg_ne (by omega), hone_st], fun j hj => by rw [updateReg_ne (by omega), hlt_st j hj]⟩)
  let s5 := updateReg r B s4 rOut (s4 rSum)
  have hLagEq : (simA Q).2 = natLagrangeEval k f m has val z := (foldl_range_firstM has outerStep m 0 Q).2
  refine ⟨s5, lsBigStep_seqList_append preInit [stmtForLt rA rPow2K aBody, .copy rOut rSum]
      (by simp) (by simp) hPre (LSBigStep.seq hLoopA (LSBigStep.copy rOut rSum s4)), ?_, ?_⟩
  · dsimp only [s5]
    rw [updateReg_same (by omega), hInvA.2.2.1, hs3_lt rPow2K hP, hPow, hLagEq,
      Nat.mod_eq_of_lt (lt_trans (natLagrangeEval_lt hf1 hf2 (fun α _ _ => hval_lt α) z) hQB)]
  · intro j hj hje; dsimp only [s5]; rw [updateReg_ne hje, hInvA.2.2.2.2 j hj]

/-- `LSStmt` computing `natLagrangeDftBit` at index `rg rIdx` into `rOut`, using `56 + Mf.numRegs`
scratch registers at `base ..`. -/
def stmtLagrangeDftBit (Mf : LSMachine)
    (rK rF rPow2K rR rM rVLen rRedLen rCodeBound rCode0 rOmega rIdx rOut base : Nat) : LSStmt :=
  let rPow2Km1 := base; let rExp := base + 1; let rOmegaInv := base + 2; let rOmegaInvI := base + 3
  let rSum := base + 4; let rPowW := base + 5; let rPowWI := base + 6; let rS := base + 7
  let rEv := base + 8; let rProd := base + 9; let rOne := base + 10; let sub := base + 11
  stmtSeqList
    [ .copy rPow2Km1 rPow2K, .dec rPow2Km1, .copy rExp rPow2Km1, .dec rExp,
      stmtGf2PowMod sub rK rF rPow2K rOmega rExp rOmegaInv,
      stmtGf2PowMod sub rK rF rPow2K rOmegaInv rIdx rOmegaInvI,
      .setConst rSum 0, .setConst rPowW 1, .setConst rPowWI 1,
      stmtForLt rS rPow2Km1
        (stmtSeqList
          [ stmtLagrangeEval Mf rK rF rPow2K rR rM rVLen rRedLen rCodeBound rCode0 rPowW rEv sub,
            stmtGf2MulMod sub rK rF rPow2K rPowWI rEv rProd,
            stmtGf2Xor sub rK rSum rProd rSum,
            stmtGf2MulMod sub rK rF rPow2K rPowW rOmega rPowW,
            stmtGf2MulMod sub rK rF rPow2K rPowWI rOmegaInvI rPowWI ]),
      .setConst rOne 1,
      .ifEq rSum rOne (.setConst rOut 1) (.setConst rOut 0) ]

/-- Generalized structural validity of `stmtLagrangeDftBit` above `minB`. -/
theorem stmtLagrangeDftBit_valid_above {Mf : LSMachine} (hMf : Mf.WellFormed)
    {rK rF rPow2K rR rM rVLen rRedLen rCodeBound rCode0 rOmega rIdx rOut base r minB : Nat}
    (hK : rK < base) (hF : rF < base) (hP : rPow2K < base) (hR : rR < base)
    (hM : rM < base) (hVL : rVLen < base) (hRL : rRedLen < base) (hCB : rCodeBound < base)
    (hC0 : rCode0 < base) (hOm : rOmega < base) (hIdx : rIdx < base) (hO : rOut < base)
    (hr : base + 56 + Mf.numRegs ≤ r) (hmO : minB ≤ rOut) (hmB : minB ≤ base) :
    (stmtLagrangeDftBit Mf rK rF rPow2K rR rM rVLen rRedLen rCodeBound rCode0 rOmega rIdx rOut base).valid r minB =
      true := by
  have hp1 := stmtGf2PowMod_valid_above (base := base + 11) (rK := rK) (rF := rF) (rPow2K := rPow2K)
    (rA := rOmega) (rExp := base + 1) (rOut := base + 2) (r := r) (minB := base)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hp2 := stmtGf2PowMod_valid_above (base := base + 11) (rK := rK) (rF := rF) (rPow2K := rPow2K)
    (rA := base + 2) (rExp := rIdx) (rOut := base + 3) (r := r) (minB := base)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hlag := stmtLagrangeEval_valid_above hMf (rK := rK) (rF := rF) (rPow2K := rPow2K) (rR := rR)
    (rM := rM) (rVLen := rVLen) (rRedLen := rRedLen) (rCodeBound := rCodeBound) (rCode0 := rCode0)
    (rZ := base + 5) (rOut := base + 8) (base := base + 11) (r := r) (minB := base)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hm1 := stmtGf2MulMod_valid_above (base := base + 11) (rK := rK) (rF := rF) (rPow2K := rPow2K)
    (rA := base + 6) (rB := base + 8) (rOut := base + 9) (r := r) (minB := base)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hx1 := stmtGf2Xor_valid_above (base := base + 11) (rW := rK) (rA := base + 4) (rB := base + 9)
    (rOut := base + 4) (r := r) (minB := base)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hm2 := stmtGf2MulMod_valid_above (base := base + 11) (rK := rK) (rF := rF) (rPow2K := rPow2K)
    (rA := base + 5) (rB := rOmega) (rOut := base + 5) (r := r) (minB := base)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hm3 := stmtGf2MulMod_valid_above (base := base + 11) (rK := rK) (rF := rF) (rPow2K := rPow2K)
    (rA := base + 6) (rB := base + 3) (rOut := base + 6) (r := r) (minB := base)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hr1 : 1 ≤ r := by omega
  dsimp only [stmtLagrangeDftBit]
  refine stmtSeqList_valid _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simp [LSStmt.valid]; omega
  · simp [LSStmt.valid]; omega
  · simp [LSStmt.valid]; omega
  · simp [LSStmt.valid]; omega
  · exact LSStmt.valid_mono le_rfl hmB _ hp1
  · exact LSStmt.valid_mono le_rfl hmB _ hp2
  · simp [LSStmt.valid]; omega
  · simp [LSStmt.valid]; omega
  · simp [LSStmt.valid]; omega
  · refine LSStmt.valid_mono le_rfl hmB _ (stmtForLt_valid (base := base) (by omega) (by omega) (by omega)
      (stmtSeqList_valid _ fun s' hs' => ?_))
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    rcases hs' with rfl | rfl | rfl | rfl | rfl
    · exact hlag
    · exact hm1
    · exact hx1
    · exact hm2
    · exact hm3
  · simp [LSStmt.valid]; omega
  · simp [LSStmt.valid, hr1]; omega

/-- Big-step specification of `stmtLagrangeDftBit`. -/
theorem stmtLagrangeDftBit_spec {red : Word → Word} {redLen : Nat → Nat} {Mf : LSMachine}
    (hMf : Mf.WellFormed) (hr1f : 1 ≤ Mf.numRegs)
    (hflen : ∀ w, (red w).length = redLen w.length)
    (hbf : ∀ n, redLen n ≤ lsRegBound Mf.spaceExp n)
    (hspecf : ∀ w i, i < redLen w.length →
      lsHaltsWithFrom Mf w i (OracleCircuit.lookup (red w) i))
    {rK rF rPow2K rR rM rVLen rRedLen rCodeBound rCode0 rOmega rIdx rOut base r B : Nat}
    {x : Word} {rg : Nat → Nat}
    (hK : rK < base) (hF : rF < base) (hP : rPow2K < base) (hR : rR < base)
    (hM : rM < base) (hVL : rVLen < base) (hRL : rRedLen < base) (hCB : rCodeBound < base)
    (hC0 : rCode0 < base) (hOm : rOmega < base) (hIdx : rIdx < base) (hO : rOut < base)
    (hr : base + 56 + Mf.numRegs ≤ r) (hvr : ValidRegs B r rg)
    (hk2 : 2 ≤ rg rK) (hPow : rg rPow2K = 2 ^ rg rK)
    (hf1 : 2 ^ rg rK ≤ rg rF) (hf2 : rg rF < 2 ^ (rg rK + 1)) (hPow2 : 2 ^ (rg rK + 1) < B)
    (hCB_eq : rg rCodeBound = (2 ^ rg rK) ^ (2 * rg rR))
    (hVL_eq : rg rVLen = (2 * rg rR + 2) * rg rK + rg rR + 3 + x.length)
    (hRL_eq : rg rRedLen = redLen (rg rVLen))
    (hBMf : inlineLSBound Mf (rg rVLen) ≤ B)
    (hBPkt : (2 * rg rR + 2) * rg rK + rg rR + 4 ≤ B) :
    let Q := 2 ^ rg rK
    let pktRed := fun c => red (encodeTuplePacket x (rg rK) (rg rF) (rg rR) c)
    let has := tupleFiberHas Q (rg rR) pktRed (pktRed (rg rCode0))
    let val := tupleFiberVal Q (rg rR) pktRed (pktRed (rg rCode0))
    ∃ rg', LSBigStep r B x
        (stmtLagrangeDftBit Mf rK rF rPow2K rR rM rVLen rRedLen rCodeBound rCode0 rOmega rIdx rOut base) rg rg' ∧
      rg' rOut = (if natLagrangeDftBit (rg rK) (rg rF) (rg rOmega) (rg rM) has val (rg rIdx) then 1 else 0) ∧
      ∀ j < base, j ≠ rOut → rg' j = rg j := by
  intro Q pktRed has val
  let k := rg rK; let f := rg rF; let ω := rg rOmega; let m := rg rM
  have hk1 : 1 ≤ k := by omega
  have hB0 : 0 < B := by omega
  have hQpos : 0 < Q := Nat.pow_pos (by decide)
  have hQge4 : 4 ≤ Q := le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by decide) hk2)
  have hQB : Q < B := lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega)) hPow2
  have hB2 : 2 ≤ B := by omega
  have hB3 : 3 ≤ B := by omega
  let rPow2Km1 := base; let rExp := base + 1; let rOmegaInv := base + 2; let rOmegaInvI := base + 3
  let rSum := base + 4; let rPowW := base + 5; let rPowWI := base + 6; let rS := base + 7
  let rEv := base + 8; let rProd := base + 9; let rOne := base + 10; let sub := base + 11
  let s1 := updateReg r B rg rPow2Km1 (rg rPow2K); let s2 := updateReg r B s1 rPow2Km1 (s1 rPow2Km1 - 1)
  let s3 := updateReg r B s2 rExp (s2 rPow2Km1); let s4 := updateReg r B s3 rExp (s3 rExp - 1)
  have hs2_p1 : s2 rPow2Km1 = Q - 1 := by
    have hs1 : s1 rPow2Km1 = Q := by
      dsimp only [s1]; rw [updateReg_same (by omega), hPow, Nat.mod_eq_of_lt hQB]
    dsimp only [s2]; rw [updateReg_same (by omega), hs1, Nat.mod_eq_of_lt (by omega)]
  have hs4_p1 : s4 rPow2Km1 = Q - 1 := by
    dsimp only [s4, s3]; rw [updateReg_ne (by omega), updateReg_ne (by omega), hs2_p1]
  have hs4_exp : s4 rExp = Q - 2 := by
    have hs3 : s3 rExp = Q - 1 := by
      dsimp only [s3]; rw [updateReg_same (by omega), hs2_p1, Nat.mod_eq_of_lt (by omega)]
    dsimp only [s4]; rw [updateReg_same (by omega), hs3, Nat.mod_eq_of_lt (by omega)]; omega
  have hs4_lt : ∀ j < base, s4 j = rg j := fun j hj => by
    dsimp only [s4, s3, s2, s1]
    rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega), updateReg_ne (by omega)]
  have hPre1 : LSBigStep r B x
      (stmtSeqList [.copy rPow2Km1 rPow2K, .dec rPow2Km1, .copy rExp rPow2Km1, .dec rExp]) rg s4 :=
    LSBigStep.seq (LSBigStep.copy _ _ rg) (LSBigStep.seq (LSBigStep.dec _ s1)
      (LSBigStep.seq (LSBigStep.copy _ _ s2) (LSBigStep.dec _ s3)))
  have hvr4 : ValidRegs B r s4 := hPre1.validRegs hB0 hvr
  have hPowM : ∀ (rA rE rOut0 : Nat) (st : Nat → Nat),
      rA < sub → rE < sub → rOut0 < sub → ValidRegs B r st → (∀ j < base, st j = rg j) →
      ∃ st', LSBigStep r B x (stmtGf2PowMod sub rK rF rPow2K rA rE rOut0) st st' ∧
        ValidRegs B r st' ∧ st' rOut0 = gf2PowMod k f (st rA) (st rE) ∧
        ∀ j < sub, j ≠ rOut0 → st' j = st j := by
    intro rA rE rOut0 st ha he ho hvrS hltS
    obtain ⟨st', hS, hOut0, hPr⟩ := stmtGf2PowMod_spec (base := sub) (rK := rK) (rF := rF)
      (rPow2K := rPow2K) (rA := rA) (rExp := rE) (rOut := rOut0) (r := r) (B := B) (x := x) (rg := st)
      (by omega) (by omega) (by omega) ha he ho (by omega) hvrS
      (by rw [hltS rK hK]; exact hk1) (by rw [hltS rPow2K hP, hltS rK hK, hPow])
      (by rw [hltS rK hK, hltS rF hF]; exact hf1) (by rw [hltS rK hK, hltS rF hF]; exact hf2)
      (by rw [hltS rK hK]; exact hPow2)
    exact ⟨st', hS, hS.validRegs hB0 hvrS, by simpa only [hltS rK hK, hltS rF hF] using hOut0, hPr⟩
  have hMulM : ∀ (rA rB rOut0 : Nat) (st : Nat → Nat),
      rA < sub → rB < sub → rOut0 < sub → ValidRegs B r st → (∀ j < base, st j = rg j) →
      st rA < Q →
      ∃ st', LSBigStep r B x (stmtGf2MulMod sub rK rF rPow2K rA rB rOut0) st st' ∧
        ValidRegs B r st' ∧ st' rOut0 = gf2MulMod k f (st rA) (st rB) ∧
        ∀ j < sub, j ≠ rOut0 → st' j = st j := by
    intro rA rB rOut0 st ha hb ho hvrS hltS haQ
    obtain ⟨st', hS, hOut0, hPr⟩ := stmtGf2MulMod_spec (base := sub) (rK := rK) (rF := rF)
      (rPow2K := rPow2K) (rA := rA) (rB := rB) (rOut := rOut0) (r := r) (B := B) (x := x) (rg := st)
      (by omega) (by omega) (by omega) ha hb ho (by omega) hvrS
      (by rw [hltS rK hK]; exact hk1) (by rw [hltS rPow2K hP, hltS rK hK, hPow])
      (by rw [hltS rK hK, hltS rF hF]; exact hf1) (by rw [hltS rK hK, hltS rF hF]; exact hf2)
      (by rw [hltS rK hK]; exact hPow2) (by rw [hltS rK hK]; exact haQ)
    exact ⟨st', hS, hS.validRegs hB0 hvrS, by simpa only [hltS rK hK, hltS rF hF] using hOut0, hPr⟩
  obtain ⟨s5, hp1, hvr5, hs5_oi, hs5_p⟩ := hPowM rOmega rExp rOmegaInv s4
    (by omega) (by omega) (by omega) hvr4 hs4_lt
  have hs5_lt : ∀ j < base, s5 j = rg j := fun j hj => by rw [hs5_p j (by omega) (by omega), hs4_lt j hj]
  have hs5_p1 : s5 rPow2Km1 = Q - 1 := by rw [hs5_p rPow2Km1 (by omega) (by omega), hs4_p1]
  have hs5_oi' : s5 rOmegaInv = gf2PowMod k f ω (Q - 2) := by rw [hs5_oi, hs4_lt rOmega hOm, hs4_exp]
  obtain ⟨s6, hp2, hvr6, hs6_oii, hs6_p⟩ := hPowM rOmegaInv rIdx rOmegaInvI s5
    (by omega) (by omega) (by omega) hvr5 hs5_lt
  have hs6_lt : ∀ j < base, s6 j = rg j := fun j hj => by rw [hs6_p j (by omega) (by omega), hs5_lt j hj]
  let ωInv := gf2PowMod k f ω (Q - 2); let ωInvI := gf2PowMod k f ωInv (rg rIdx)
  have hs6_oii' : s6 rOmegaInvI = ωInvI := by rw [hs6_oii, hs5_lt rIdx hIdx, hs5_oi']
  let s7 := updateReg r B s6 rSum 0; let s8 := updateReg r B s7 rPowW 1; let s9 := updateReg r B s8 rPowWI 1
  have hs9_pres : ∀ j, j ≠ rSum → j ≠ rPowW → j ≠ rPowWI → s9 j = s6 j := fun j h1 h2 h3 => by
    dsimp only [s9, s8, s7]; rw [updateReg_ne h3, updateReg_ne h2, updateReg_ne h1]
  have hs9_sum : s9 rSum = 0 := by
    dsimp only [s9, s8, s7]
    rw [updateReg_ne (by omega), updateReg_ne (by omega), updateReg_same (by omega), Nat.zero_mod]
  have hs9_pw : s9 rPowW = 1 := by
    dsimp only [s9, s8]; rw [updateReg_ne (by omega), updateReg_same (by omega), Nat.mod_eq_of_lt hB2]
  have hs9_pwi : s9 rPowWI = 1 := by dsimp only [s9]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hB2]
  have hs9_p1 : s9 rPow2Km1 = Q - 1 := by
    rw [hs9_pres rPow2Km1 (by omega) (by omega) (by omega), hs6_p rPow2Km1 (by omega) (by omega), hs5_p1]
  have hs9_oii : s9 rOmegaInvI = ωInvI := by rw [hs9_pres rOmegaInvI (by omega) (by omega) (by omega), hs6_oii']
  have hs9_lt : ∀ j < base, s9 j = rg j := fun j hj => by
    rw [hs9_pres j (by omega) (by omega) (by omega), hs6_lt j hj]
  have hPre2 : LSBigStep r B x (stmtSeqList [.setConst rSum 0, .setConst rPowW 1, .setConst rPowWI 1]) s6 s9 :=
    LSBigStep.seq (LSBigStep.setConst _ _ s6) (LSBigStep.seq (LSBigStep.setConst _ _ s7) (LSBigStep.setConst _ _ s8))
  let loopFn : Nat → Nat × Nat × Nat := fun t => (List.range t).foldl (fun (p : Nat × Nat × Nat) _ =>
    let ev := natLagrangeEval k f m has val p.2.1
    (gf2Xor p.1 (gf2MulMod k f p.2.2 ev), gf2MulMod k f p.2.1 ω, gf2MulMod k f p.2.2 ωInvI)) (0, 1, 1)
  have hval_lt : ∀ α, val α < Q := fun α => tupleFiberVal_lt hQpos _ _ α
  have hloop_lt : ∀ t, (loopFn t).1 < Q ∧ (loopFn t).2.1 < Q ∧ (loopFn t).2.2 < Q := fun t => by
    induction t with
    | zero => exact ⟨hQpos, lt_of_lt_of_le (by decide : 1 < 4) hQge4, lt_of_lt_of_le (by decide : 1 < 4) hQge4⟩
    | succ t ih =>
        dsimp only [loopFn] at ih ⊢; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        exact ⟨gf2Xor_lt_pow ih.1 (gf2MulMod_lt_pow hf1 hf2 ih.2.2),
          gf2MulMod_lt_pow hf1 hf2 ih.2.1, gf2MulMod_lt_pow hf1 hf2 ih.2.2⟩
  let bodyLoop := stmtSeqList
    [stmtLagrangeEval Mf rK rF rPow2K rR rM rVLen rRedLen rCodeBound rCode0 rPowW rEv sub,
     stmtGf2MulMod sub rK rF rPow2K rPowWI rEv rProd, stmtGf2Xor sub rK rSum rProd rSum,
     stmtGf2MulMod sub rK rF rPow2K rPowW rOmega rPowW, stmtGf2MulMod sub rK rF rPow2K rPowWI rOmegaInvI rPowWI]
  let Inv : Nat → (Nat → Nat) → Prop := fun t st =>
    ValidRegs B r st ∧ st rSum = (loopFn t).1 ∧ st rPowW = (loopFn t).2.1 ∧ st rPowWI = (loopFn t).2.2 ∧
    st rOmegaInvI = ωInvI ∧ ∀ j < base, st j = rg j
  obtain ⟨s10, hLoop, _, _, hInv⟩ := lsBigStep_forLt (r := r) (B := B) (x := x)
    (rI := rS) (rBound := rPow2Km1) (body := bodyLoop) (by omega) (by omega) Inv s9 (by rw [hs9_p1]; omega)
    ⟨validRegs_updateReg hB0 (hPre2.validRegs hB0 hvr6) _ _,
     by rw [updateReg_ne (by omega), hs9_sum]; rfl, by rw [updateReg_ne (by omega), hs9_pw]; rfl,
     by rw [updateReg_ne (by omega), hs9_pwi]; rfl, by rw [updateReg_ne (by omega), hs9_oii],
     fun j hj => by rw [updateReg_ne (by omega), hs9_lt j hj]⟩
    (fun t st _ ht_st hb_st ⟨hvr_st, hsum_st, hpw_st, hpwi_st, hoii_st, hlt_st⟩ => by
      have hlt_t := hloop_lt t
      obtain ⟨u1, hlag, hlag_o, hlag_p⟩ := stmtLagrangeEval_spec hMf hr1f hflen hbf hspecf
        (rK := rK) (rF := rF) (rPow2K := rPow2K) (rR := rR) (rM := rM) (rVLen := rVLen)
        (rRedLen := rRedLen) (rCodeBound := rCodeBound) (rCode0 := rCode0) (rZ := rPowW) (rOut := rEv)
        (base := sub) (r := r) (B := B) (x := x) (rg := st)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) hvr_st (by rw [hlt_st rK hK]; exact hk2)
        (by rw [hlt_st rPow2K hP, hlt_st rK hK, hPow]) (by rw [hlt_st rK hK, hlt_st rF hF]; exact hf1)
        (by rw [hlt_st rK hK, hlt_st rF hF]; exact hf2) (by rw [hlt_st rK hK]; exact hPow2)
        (by rw [hlt_st rCodeBound hCB, hlt_st rR hR, hlt_st rK hK, hCB_eq])
        (by rw [hlt_st rVLen hVL, hlt_st rR hR, hlt_st rK hK, hVL_eq])
        (by rw [hlt_st rRedLen hRL, hlt_st rVLen hVL, hRL_eq])
        (by rw [hlt_st rK hK, hpw_st]; exact hlt_t.2.1) (by rw [hlt_st rVLen hVL]; exact hBMf)
        (by rw [hlt_st rR hR, hlt_st rK hK]; exact hBPkt)
      have hvr_u1 : ValidRegs B r u1 := hlag.validRegs hB0 hvr_st
      have hu1_lt : ∀ j < base, u1 j = rg j := fun j hj => by rw [hlag_p j (by omega) (by omega), hlt_st j hj]
      have hu1_ev : u1 rEv = natLagrangeEval k f m has val (loopFn t).2.1 := by
        simpa only [hlt_st rK hK, hlt_st rF hF, hlt_st rM hM, hlt_st rR hR, hlt_st rCode0 hC0, hpw_st] using hlag_o
      have hu1_pwi : u1 rPowWI = (loopFn t).2.2 := by rw [hlag_p rPowWI (by omega) (by omega), hpwi_st]
      obtain ⟨u2, hm1, hvr_u2, hm1_o, hm1_p⟩ := hMulM rPowWI rEv rProd u1 (by omega) (by omega) (by omega)
        hvr_u1 hu1_lt (by rw [hu1_pwi]; exact hlt_t.2.2)
      have hu2_lt : ∀ j < base, u2 j = rg j := fun j hj => by rw [hm1_p j (by omega) (by omega), hu1_lt j hj]
      have hu2_prod : u2 rProd = gf2MulMod k f (loopFn t).2.2 (natLagrangeEval k f m has val (loopFn t).2.1) := by
        rw [hm1_o, hu1_pwi, hu1_ev]
      have hu2_sum : u2 rSum = (loopFn t).1 := by
        rw [hm1_p rSum (by omega) (by omega), hlag_p rSum (by omega) (by omega), hsum_st]
      obtain ⟨u3, hx1, hx1_o, hx1_p⟩ := stmtGf2Xor_spec (base := sub) (rW := rK) (rA := rSum) (rB := rProd)
        (rOut := rSum) (r := r) (B := B) (x := x) (rg := u2)
        (by omega) (by omega) (by omega) (by omega) (by omega) hvr_u2 hB3
        (by rw [hu2_lt rK hK, hu2_sum]; exact hlt_t.1)
        (by rw [hu2_lt rK hK, hu2_prod]; exact gf2MulMod_lt_pow hf1 hf2 hlt_t.2.2)
        (by rw [hu2_lt rK hK]; exact hQB)
      have hvr_u3 : ValidRegs B r u3 := hx1.validRegs hB0 hvr_u2
      have hu3_lt : ∀ j < base, u3 j = rg j := fun j hj => by rw [hx1_p j (by omega) (by omega), hu2_lt j hj]
      have hu3_pw : u3 rPowW = (loopFn t).2.1 := by
        rw [hx1_p rPowW (by omega) (by omega), hm1_p rPowW (by omega) (by omega),
          hlag_p rPowW (by omega) (by omega), hpw_st]
      obtain ⟨u4, hm2, hvr_u4, hm2_o, hm2_p⟩ := hMulM rPowW rOmega rPowW u3 (by omega) (by omega) (by omega)
        hvr_u3 hu3_lt (by rw [hu3_pw]; exact hlt_t.2.1)
      have hu4_lt : ∀ j < base, u4 j = rg j := fun j hj => by rw [hm2_p j (by omega) (by omega), hu3_lt j hj]
      have hu4_pwi : u4 rPowWI = (loopFn t).2.2 := by
        rw [hm2_p rPowWI (by omega) (by omega), hx1_p rPowWI (by omega) (by omega),
          hm1_p rPowWI (by omega) (by omega), hu1_pwi]
      have hu4_oii : u4 rOmegaInvI = ωInvI := by
        rw [hm2_p rOmegaInvI (by omega) (by omega), hx1_p rOmegaInvI (by omega) (by omega),
          hm1_p rOmegaInvI (by omega) (by omega), hlag_p rOmegaInvI (by omega) (by omega), hoii_st]
      obtain ⟨u5, hm3, hvr_u5, hm3_o, hm3_p⟩ := hMulM rPowWI rOmegaInvI rPowWI u4 (by omega) (by omega) (by omega)
        hvr_u4 hu4_lt (by rw [hu4_pwi]; exact hlt_t.2.2)
      have hstep_eq : loopFn (t + 1) =
          (gf2Xor (loopFn t).1 (gf2MulMod k f (loopFn t).2.2 (natLagrangeEval k f m has val (loopFn t).2.1)),
           gf2MulMod k f (loopFn t).2.1 ω, gf2MulMod k f (loopFn t).2.2 ωInvI) := by
        dsimp only [loopFn]; rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hu5_pres : ∀ j < sub, j ≠ rEv → j ≠ rProd → j ≠ rSum → j ≠ rPowW → j ≠ rPowWI → u5 j = st j :=
        fun j hj he hp hs hpw hpwi => by
          rw [hm3_p j hj hpwi, hm2_p j hj hpw, hx1_p j hj hs, hm1_p j hj hp, hlag_p j hj he]
      refine ⟨u5, LSBigStep.seq hlag (LSBigStep.seq hm1 (LSBigStep.seq hx1 (LSBigStep.seq hm2 hm3))),
        by rw [hu5_pres rS (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ht_st],
        by rw [hu5_pres rPow2Km1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hb_st],
        validRegs_updateReg hB0 hvr_u5 _ _,
        by rw [updateReg_ne (by omega), hm3_p rSum (by omega) (by omega), hm2_p rSum (by omega) (by omega),
            hx1_o, hu2_sum, hu2_prod, hstep_eq],
        by rw [updateReg_ne (by omega), hm3_p rPowW (by omega) (by omega), hm2_o, hu3_lt rOmega hOm, hu3_pw, hstep_eq],
        by rw [updateReg_ne (by omega), hm3_o, hu4_pwi, hu4_oii, hstep_eq],
        by rw [updateReg_ne (by omega),
            hu5_pres rOmegaInvI (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hoii_st],
        fun j hj => by
          rw [updateReg_ne (by omega),
            hu5_pres j (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hlt_st j hj]⟩)
  let s11 := updateReg r B s10 rOne 1
  have hs11_one : s11 rOne = 1 := by dsimp only [s11]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hB2]
  have hs11_sum : s11 rSum = natLagrangeDft k f ω m has val (rg rIdx) := by
    dsimp only [s11]; rw [updateReg_ne (by omega), hInv.2.1, hs9_p1]; rfl
  have hs11_lt : ∀ j < base, s11 j = rg j := fun j hj => by
    dsimp only [s11]; rw [updateReg_ne (by omega), hInv.2.2.2.2.2 j hj]
  let preList : List LSStmt :=
    [.copy rPow2Km1 rPow2K, .dec rPow2Km1, .copy rExp rPow2Km1, .dec rExp,
     stmtGf2PowMod sub rK rF rPow2K rOmega rExp rOmegaInv,
     stmtGf2PowMod sub rK rF rPow2K rOmegaInv rIdx rOmegaInvI,
     .setConst rSum 0, .setConst rPowW 1, .setConst rPowWI 1]
  let tailList : List LSStmt :=
    [stmtForLt rS rPow2Km1 bodyLoop, .setConst rOne 1, .ifEq rSum rOne (.setConst rOut 1) (.setConst rOut 0)]
  have hPreStep : LSBigStep r B x (stmtSeqList preList) rg s9 :=
    lsBigStep_seqList_append [.copy rPow2Km1 rPow2K, .dec rPow2Km1, .copy rExp rPow2Km1, .dec rExp]
      [stmtGf2PowMod sub rK rF rPow2K rOmega rExp rOmegaInv,
       stmtGf2PowMod sub rK rF rPow2K rOmegaInv rIdx rOmegaInvI,
       .setConst rSum 0, .setConst rPowW 1, .setConst rPowWI 1]
      (by simp) (by simp) hPre1 (LSBigStep.seq hp1 (LSBigStep.seq hp2 hPre2))
  by_cases hdft : natLagrangeDft k f ω m has val (rg rIdx) = 1
  · have hsum1 : s11 rSum = s11 rOne := by rw [hs11_sum, hs11_one, hdft]
    have hTail : LSBigStep r B x (stmtSeqList tailList) s9 (updateReg r B s11 rOut 1) :=
      LSBigStep.seq hLoop (LSBigStep.seq (LSBigStep.setConst rOne 1 s10)
        (LSBigStep.ifEqTrue hsum1 (LSBigStep.setConst rOut 1 s11)))
    refine ⟨updateReg r B s11 rOut 1,
      lsBigStep_seqList_append preList tailList (by simp [preList]) (by simp [tailList]) hPreStep hTail,
      by rw [updateReg_same (by omega), Nat.mod_eq_of_lt hB2]
         dsimp only [natLagrangeDftBit, k, f, ω, m] at *; simp [hdft],
      fun j hj hje => by rw [updateReg_ne hje, hs11_lt j hj]⟩
  · have hsumNe : s11 rSum ≠ s11 rOne := by rw [hs11_sum, hs11_one]; exact hdft
    have hTail : LSBigStep r B x (stmtSeqList tailList) s9 (updateReg r B s11 rOut 0) :=
      LSBigStep.seq hLoop (LSBigStep.seq (LSBigStep.setConst rOne 1 s10)
        (LSBigStep.ifEqFalse hsumNe (LSBigStep.setConst rOut 0 s11)))
    refine ⟨updateReg r B s11 rOut 0,
      lsBigStep_seqList_append preList tailList (by simp [preList]) (by simp [tailList]) hPreStep hTail,
      by rw [updateReg_same (by omega), Nat.zero_mod]
         dsimp only [natLagrangeDftBit, k, f, ω, m] at *; simp [hdft],
      fun j hj hje => by rw [updateReg_ne hje, hs11_lt j hj]⟩

private theorem lsBigStep_searchLoop1D {r B rI rBound rOut : Nat} {x : Word} {body : LSStmt}
    (hI : rI < r) (_hO : rOut < r) (hneIO : rI ≠ rOut) (hneIB : rI ≠ rBound)
    (InvExtra : (Nat → Nat) → Prop) (rg₀ : Nat → Nat) (hBound_lt : rg₀ rBound < B) (hasHit : Prop)
    (expected : Nat) (_hexp_01 : expected = 0 ∨ expected = 1) (hHitImp : hasHit → expected = 1)
    (hInit : InvExtra (updateReg r B rg₀ rI 0)) (hInitOut : rg₀ rOut = 0 ∨ (rg₀ rOut = 1 ∧ expected = 1))
    (hStep : ∀ (i : Nat) (rg : Nat → Nat), i < rg₀ rBound → rg rI = i → rg rBound = rg₀ rBound →
      InvExtra rg → (rg rOut = 0 ∨ (rg rOut = 1 ∧ expected = 1)) →
      ∃ rg', LSBigStep r B x body rg rg' ∧ rg' rI = i ∧ rg' rBound = rg₀ rBound ∧
        InvExtra (updateReg r B rg' rI (i + 1)) ∧
        (rg' rOut = 0 ∨ (rg' rOut = 1 ∧ expected = 1)) ∧ (rg rOut = 1 → rg' rOut = 1))
    (hHit : hasHit → ∃ iStar < rg₀ rBound, ∀ (rg : Nat → Nat),
      rg rI = iStar → rg rBound = rg₀ rBound → InvExtra rg →
      (rg rOut = 0 ∨ (rg rOut = 1 ∧ expected = 1)) →
      ∃ rg', LSBigStep r B x body rg rg' ∧ rg' rI = iStar ∧ rg' rBound = rg₀ rBound ∧
        InvExtra (updateReg r B rg' rI (iStar + 1)) ∧ rg' rOut = 1) :
    ∃ rgEnd, LSBigStep r B x (stmtForLt rI rBound body) rg₀ rgEnd ∧
      rgEnd rI = rg₀ rBound ∧ rgEnd rBound = rg₀ rBound ∧ InvExtra rgEnd ∧
      (rgEnd rOut = 0 ∨ (rgEnd rOut = 1 ∧ expected = 1)) ∧
      (rg₀ rOut = 1 → rgEnd rOut = 1) ∧ (hasHit → rgEnd rOut = 1) := by
  let Inv : Nat → (Nat → Nat) → Prop := fun t rg =>
    InvExtra rg ∧ (rg rOut = 0 ∨ (rg rOut = 1 ∧ expected = 1)) ∧ (rg₀ rOut = 1 → rg rOut = 1) ∧
    (∀ iStar, hasHit → (∀ st : Nat → Nat, st rI = iStar → st rBound = rg₀ rBound →
      InvExtra st → (st rOut = 0 ∨ (st rOut = 1 ∧ expected = 1)) →
      ∃ st', LSBigStep r B x body st st' ∧ st' rI = iStar ∧ st' rBound = rg₀ rBound ∧
        InvExtra (updateReg r B st' rI (iStar + 1)) ∧ st' rOut = 1) → iStar < t → rg rOut = 1)
  obtain ⟨rgEnd, hLoop, hiE, hbE, hInvE⟩ := lsBigStep_forLt (r := r) (B := B) (x := x)
    (rI := rI) (rBound := rBound) (body := body) hI hneIB Inv rg₀ hBound_lt
    ⟨hInit, by rw [updateReg_ne hneIO.symm]; exact hInitOut,
     fun h => by rw [updateReg_ne hneIO.symm, h], fun _ _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
    (fun i rg hilt hi_rg hb_rg ⟨hEx, hOut01, hMono0, hPast⟩ => by
      have hi1_ne : ∀ rg', (updateReg r B rg' rI (i + 1)) rOut = rg' rOut := fun rg' => updateReg_ne hneIO.symm rg'
      by_cases hhitCase : ∃ (hh : hasHit) (hW : ∀ st, st rI = i → st rBound = rg₀ rBound →
          InvExtra st → (st rOut = 0 ∨ (st rOut = 1 ∧ expected = 1)) →
          ∃ st', LSBigStep r B x body st st' ∧ st' rI = i ∧ st' rBound = rg₀ rBound ∧
            InvExtra (updateReg r B st' rI (i + 1)) ∧ st' rOut = 1), True
      · obtain ⟨hh, hW, _⟩ := hhitCase
        obtain ⟨rg', hB, hi', hb', hEx', ho'⟩ := hW rg hi_rg hb_rg hEx hOut01
        refine ⟨rg', hB, hi', hb', hEx', by rw [hi1_ne]; exact Or.inr ⟨ho', hHitImp hh⟩,
          fun _ => by rw [hi1_ne, ho'], fun _ _ _ _ => by rw [hi1_ne, ho']⟩
      · obtain ⟨rg', hB, hi', hb', hEx', ho', hmono⟩ := hStep i rg hilt hi_rg hb_rg hEx hOut01
        refine ⟨rg', hB, hi', hb', hEx', by rw [hi1_ne]; exact ho',
          fun h0 => by rw [hi1_ne]; exact hmono (hMono0 h0),
          fun iStar hh hW hiLt => by
            rw [hi1_ne]
            by_cases hEq : iStar = i
            · subst hEq; exact absurd ⟨hh, hW, trivial⟩ hhitCase
            · exact hmono (hPast iStar hh hW (by omega))⟩)
  exact ⟨rgEnd, hLoop, hiE, hbE, hInvE.1, hInvE.2.1, hInvE.2.2.1, fun hh => by
    obtain ⟨iStar, hiLt, hW⟩ := hHit hh; exact hInvE.2.2.2 iStar hh hW hiLt⟩

/-- Shared 3-dimensional `(f, ω, code₀)` search wrapper used by both `NL` and `P/CVP` collapse proofs:
scans `f ∈ [2^k, 2^(k+1))`, `ω ∈ [1, 2^k)`, `code₀ ∈ [0, codeBound)`, runs `checkStmt` (which sets
`(rOk, rAcc)` and preserves everything `< sub`), and updates `rOut := rAcc` whenever `rOk = 1`. -/
def stmtTupleSearchLoop (rPow2K rPow2K1 rCodeBound rF rW rCode rOk rAcc rOut rZero rOne : Nat)
    (checkStmt : LSStmt) : LSStmt :=
  stmtSeqList
    [ .setConst rOut 0, .setConst rZero 0, .setConst rOne 1,
      stmtForLt rF rPow2K1
        (.ifLt rF rPow2K .skip
          (stmtForLt rW rPow2K
            (.ifEq rW rZero .skip
              (stmtForLt rCode rCodeBound
                (.seq checkStmt (.ifEq rOk rOne (.copy rOut rAcc) .skip)))))) ]

/-- Structural validity of `stmtTupleSearchLoop`. -/
theorem stmtTupleSearchLoop_valid {rPow2K rPow2K1 rCodeBound rF rW rCode rOk rAcc rOut rZero rOne r : Nat}
    {checkStmt : LSStmt}
    (h1 : rPow2K < r) (h2 : rPow2K1 < r) (h3 : rCodeBound < r) (h4 : rF < r) (h5 : rW < r)
    (h6 : rCode < r) (h7 : rOk < r) (h8 : rAcc < r) (h9 : rOut < r) (h10 : rZero < r) (h11 : rOne < r)
    (hChk : checkStmt.valid r 0 = true) :
    (stmtTupleSearchLoop rPow2K rPow2K1 rCodeBound rF rW rCode rOk rAcc rOut rZero rOne checkStmt).valid r 0 =
      true := by
  have hr1 : 1 ≤ r := by omega
  dsimp only [stmtTupleSearchLoop]
  refine stmtSeqList_valid _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · simp [LSStmt.valid]; omega
  · simp [LSStmt.valid]; omega
  · simp [LSStmt.valid]; omega
  · refine stmtForLt_valid (base := 0) h4 (Nat.zero_le _) h2 ?_
    dsimp only [LSStmt.valid]; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.and_true]
    refine ⟨⟨⟨hr1, h4⟩, h1⟩, stmtForLt_valid (base := 0) h5 (Nat.zero_le _) h1 ?_⟩
    dsimp only [LSStmt.valid]; simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.and_true]
    refine ⟨⟨⟨hr1, h5⟩, h10⟩, stmtForLt_valid (base := 0) h6 (Nat.zero_le _) h3 ?_⟩
    dsimp only [LSStmt.valid]
    simp [hChk, hr1]; omega

/-- Big-step specification of `stmtTupleSearchLoop`: if every accepting inner evaluation (`ok = 1`)
is sound (`acc = expected`), and when `expected = 1` at least one tuple `(f*, ω*, c₀*)` in range
passes with `ok = 1 ∧ acc = 1`, then `rg' rOut = expected`. -/
theorem stmtTupleSearchLoop_spec
    {rPow2K rPow2K1 rCodeBound rF rW rCode rOk rAcc rOut rZero rOne sub r B : Nat}
    {x : Word} {rg : Nat → Nat} {checkStmt : LSStmt} {expected : Nat}
    (h1 : rPow2K < sub) (h2 : rPow2K1 < sub) (h3 : rCodeBound < sub) (h4 : rF < sub)
    (h5 : rW < sub) (h6 : rCode < sub) (h9 : rOut < sub) (h10 : rZero < sub) (h11 : rOne < sub)
    (_h7 : sub ≤ rOk) (_h8 : sub ≤ rAcc) (_h7r : rOk < r) (_h8r : rAcc < r) (hrSub : sub ≤ r)
    (hNodup : [rPow2K, rPow2K1, rCodeBound, rF, rW, rCode, rOut, rZero, rOne].Nodup)
    (hvr : ValidRegs B r rg) (hB2 : 2 ≤ B) (hexp_01 : expected = 0 ∨ expected = 1)
    (hSound : ∀ st : Nat → Nat, ValidRegs B r st →
      (∀ j < sub, j ≠ rF → j ≠ rW → j ≠ rCode → j ≠ rOut → j ≠ rZero → j ≠ rOne → st j = rg j) →
      rg rPow2K ≤ st rF → st rF < rg rPow2K1 → 1 ≤ st rW → st rW < rg rPow2K → st rCode < rg rCodeBound →
      ∃ st', LSBigStep r B x checkStmt st st' ∧ ValidRegs B r st' ∧
        (∀ j < sub, st' j = st j) ∧ (st' rOk = 1 → st' rAcc = expected))
    (hComp : expected = 1 → ∃ fS ωS cS,
      rg rPow2K ≤ fS ∧ fS < rg rPow2K1 ∧ 1 ≤ ωS ∧ ωS < rg rPow2K ∧ cS < rg rCodeBound ∧
      ∀ st : Nat → Nat, ValidRegs B r st →
        (∀ j < sub, j ≠ rF → j ≠ rW → j ≠ rCode → j ≠ rOut → j ≠ rZero → j ≠ rOne → st j = rg j) →
        st rF = fS → st rW = ωS → st rCode = cS →
        ∃ st', LSBigStep r B x checkStmt st st' ∧ ValidRegs B r st' ∧
          (∀ j < sub, st' j = st j) ∧ st' rOk = 1 ∧ st' rAcc = 1) :
    ∃ rg', LSBigStep r B x
        (stmtTupleSearchLoop rPow2K rPow2K1 rCodeBound rF rW rCode rOk rAcc rOut rZero rOne checkStmt) rg rg' ∧
      rg' rOut = expected := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hNodup
  rcases hNodup with ⟨⟨_, _, hd1F, hd1W, hd1C, hd1O, hd1Z, hd11⟩,
    ⟨_, hd2F, hd2W, hd2C, hd2O, hd2Z, hd21⟩, ⟨hd3F, hd3W, hd3C, hd3O, hd3Z, hd31⟩,
    ⟨hdFW, hdFC, hdFO, hdFZ, hdF1⟩, ⟨hdWC, hdWO, hdWZ, hdW1⟩, ⟨hdCO, hdCZ, hdC1⟩,
    ⟨hdOZ, hdO1⟩, hdZ1, _⟩
  have hB0 : 0 < B := by omega
  let s1 := updateReg r B rg rOut 0; let s2 := updateReg r B s1 rZero 0; let s3 := updateReg r B s2 rOne 1
  have hs3_pres : ∀ j, j ≠ rOut → j ≠ rZero → j ≠ rOne → s3 j = rg j := fun j ha hb hc => by
    dsimp only [s3, s2, s1]; rw [updateReg_ne hc, updateReg_ne hb, updateReg_ne ha]
  have hs3_out : s3 rOut = 0 := by
    dsimp only [s3, s2, s1]; rw [updateReg_ne hdO1, updateReg_ne hdOZ, updateReg_same (by omega), Nat.zero_mod]
  have hs3_z : s3 rZero = 0 := by
    dsimp only [s3, s2]; rw [updateReg_ne hdZ1, updateReg_same (by omega), Nat.zero_mod]
  have hs3_one : s3 rOne = 1 := by
    dsimp only [s3]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hB2]
  have hPre : LSBigStep r B x (stmtSeqList [.setConst rOut 0, .setConst rZero 0, .setConst rOne 1]) rg s3 :=
    LSBigStep.seq (LSBigStep.setConst _ _ rg)
      (LSBigStep.seq (LSBigStep.setConst _ _ s1) (LSBigStep.setConst _ _ s2))
  let InvF (st : Nat → Nat) : Prop := ValidRegs B r st ∧ st rZero = 0 ∧ st rOne = 1 ∧
    ∀ j < sub, j ≠ rF → j ≠ rW → j ≠ rCode → j ≠ rOut → j ≠ rZero → j ≠ rOne → st j = rg j
  let InvW (f : Nat) (stW : Nat → Nat) : Prop := InvF stW ∧ stW rF = f
  let InvC (f w : Nat) (stC : Nat → Nat) : Prop := InvW f stC ∧ stC rW = w
  have hInvF_upd : ∀ st rX v, rX = rF ∨ rX = rW ∨ rX = rCode ∨ rX = rOut →
      InvF st → InvF (updateReg r B st rX v) := fun st rX v hX ⟨hvrS, hzS, hoS, hpS⟩ => by
    have hZ : rZero ≠ rX := by
      rcases hX with rfl | rfl | rfl | rfl
      · exact Ne.symm hdFZ
      · exact Ne.symm hdWZ
      · exact Ne.symm hdCZ
      · exact Ne.symm hdOZ
    have h1 : rOne ≠ rX := by
      rcases hX with rfl | rfl | rfl | rfl
      · exact Ne.symm hdF1
      · exact Ne.symm hdW1
      · exact Ne.symm hdC1
      · exact Ne.symm hdO1
    exact ⟨validRegs_updateReg hB0 hvrS _ _, by rw [updateReg_ne hZ, hzS], by rw [updateReg_ne h1, hoS],
      fun j hj h1' h2' h3' h4' h5' h6' => by
        have : j ≠ rX := by rcases hX with rfl | rfl | rfl | rfl <;> assumption
        rw [updateReg_ne this, hpS j hj h1' h2' h3' h4' h5' h6']⟩
  have hInvF_sub : ∀ st st', ValidRegs B r st' → InvF st → (∀ j < sub, st' j = st j) → InvF st' :=
    fun _ st' hvr' ⟨_, hz, ho, hp⟩ hs => ⟨hvr', by rw [hs rZero h10, hz], by rw [hs rOne h11, ho],
      fun j hj h1' h2' h3' h4' h5' h6' => by rw [hs j hj, hp j hj h1' h2' h3' h4' h5' h6']⟩
  have hRunC : ∀ (f w : Nat), rg rPow2K ≤ f → f < rg rPow2K1 → 1 ≤ w → w < rg rPow2K →
      ∀ stW, InvW f stW → stW rW = w → (stW rOut = 0 ∨ (stW rOut = 1 ∧ expected = 1)) →
      ∀ (hasHitC : Prop), (hasHitC → expected = 1) →
      (hasHitC → ∃ cS < rg rCodeBound, ∀ stC : Nat → Nat, ValidRegs B r stC →
        (∀ j < sub, j ≠ rF → j ≠ rW → j ≠ rCode → j ≠ rOut → j ≠ rZero → j ≠ rOne → stC j = rg j) →
        stC rF = f → stC rW = w → stC rCode = cS →
        ∃ stC', LSBigStep r B x checkStmt stC stC' ∧ ValidRegs B r stC' ∧
          (∀ j < sub, stC' j = stC j) ∧ stC' rOk = 1 ∧ stC' rAcc = 1) →
      ∃ stC_end, LSBigStep r B x
          (stmtForLt rCode rCodeBound (.seq checkStmt (.ifEq rOk rOne (.copy rOut rAcc) .skip))) stW stC_end ∧
        stC_end rCode = rg rCodeBound ∧ InvC f w stC_end ∧
        (stC_end rOut = 0 ∨ (stC_end rOut = 1 ∧ expected = 1)) ∧ (stW rOut = 1 → stC_end rOut = 1) ∧
        (hasHitC → stC_end rOut = 1) := by
    intro f w hf_ge hf_lt hw_ge hw_lt stW hstW hw_st hOutW hasHitC hImpC hWitC
    have hCB_eq : stW rCodeBound = rg rCodeBound :=
      hstW.1.2.2.2 rCodeBound h3 hd3F hd3W hd3C hd3O hd3Z hd31
    have hMkOut : ∀ stC stC' c v, stC rF = f → stC rW = w → stC rCode = c → stC rCodeBound = rg rCodeBound →
        InvC f w stC → ValidRegs B r stC' → (∀ j < sub, stC' j = stC j) →
        let stC'' := updateReg r B stC' rOut v
        stC'' rCode = c ∧ stC'' rCodeBound = rg rCodeBound ∧ InvC f w (updateReg r B stC'' rCode (c + 1)) := by
      intro stC stC' c v hfC hwC hc_st hbc hInv hvr' hsub stC''
      have hInv'' : InvC f w stC'' :=
        ⟨⟨hInvF_upd stC' rOut v (Or.inr (Or.inr (Or.inr rfl))) (hInvF_sub stC stC' hvr' hInv.1.1 hsub),
          by dsimp only [stC'']; rw [updateReg_ne hdFO, hsub rF h4, hfC]⟩,
         by dsimp only [stC'']; rw [updateReg_ne hdWO, hsub rW h5, hwC]⟩
      exact ⟨by dsimp only [stC'']; rw [updateReg_ne hdCO, hsub rCode h6, hc_st],
        by dsimp only [stC'']; rw [updateReg_ne hd3O, hsub rCodeBound h3, hbc],
        ⟨⟨hInvF_upd stC'' rCode (c + 1) (Or.inr (Or.inr (Or.inl rfl))) hInv''.1.1,
          by rw [updateReg_ne hdFC, hInv''.1.2]⟩, by rw [updateReg_ne hdWC, hInv''.2]⟩⟩
    obtain ⟨stC_end, hLoopC, hC_end, _, hInvCE, hOutC01, hMonoC, hHitC⟩ := lsBigStep_searchLoop1D
      (r := r) (B := B) (rI := rCode) (rBound := rCodeBound) (rOut := rOut) (x := x)
      (body := .seq checkStmt (.ifEq rOk rOne (.copy rOut rAcc) .skip))
      (by omega) (by omega) hdCO (Ne.symm hd3C) (InvC f w) stW
      (by rw [hCB_eq]; exact (hvr rCodeBound).1 (by omega)) hasHitC expected hexp_01 hImpC
      ⟨⟨hInvF_upd stW rCode 0 (Or.inr (Or.inr (Or.inl rfl))) hstW.1,
        by rw [updateReg_ne hdFC, hstW.2]⟩, by rw [updateReg_ne hdWC, hw_st]⟩
      hOutW
      (fun c stC hc_lt hc_st hbc hInv hOutC => by
        rw [hCB_eq] at hc_lt hbc
        obtain ⟨stC', hChkS, hvrC', hsub, hOkAcc⟩ := hSound stC hInv.1.1.1 hInv.1.1.2.2.2
          (by rw [hInv.1.2]; exact hf_ge) (by rw [hInv.1.2]; exact hf_lt)
          (by rw [hInv.2]; exact hw_ge) (by rw [hInv.2]; exact hw_lt) (by rw [hc_st]; exact hc_lt)
        by_cases hok : stC' rOk = 1
        · have heqOk : stC' rOk = stC' rOne := by rw [hok, hsub rOne h11, hInv.1.1.2.2.1]
          let stC'' := updateReg r B stC' rOut (stC' rAcc)
          have hOut'' : stC'' rOut = expected := by
            dsimp only [stC'']; rw [updateReg_same (by omega), hOkAcc hok,
              Nat.mod_eq_of_lt (by rcases hexp_01 with h | h <;> omega)]
          obtain ⟨hc'', hb'', hInv''⟩ := hMkOut stC stC' c (stC' rAcc) hInv.1.2 hInv.2 hc_st hbc hInv hvrC' hsub
          exact ⟨stC'', LSBigStep.seq hChkS (LSBigStep.ifEqTrue heqOk (LSBigStep.copy rOut rAcc stC')),
            hc'', hb''.trans hCB_eq.symm, hInv'',
            by rcases hexp_01 with h0 | h1'; exact Or.inl (by rw [hOut'', h0]); exact Or.inr ⟨by rw [hOut'', h1'], h1'⟩,
            fun h0 => by rcases hOutC with h | ⟨_, h1'⟩; exact absurd h0 (by rw [h]; decide); rw [hOut'', h1']⟩
        · have hneOk : stC' rOk ≠ stC' rOne := by rw [hsub rOne h11, hInv.1.1.2.2.1]; exact hok
          have hInv' : InvC f w stC' :=
            ⟨⟨hInvF_sub stC stC' hvrC' hInv.1.1 hsub, by rw [hsub rF h4, hInv.1.2]⟩, by rw [hsub rW h5, hInv.2]⟩
          refine ⟨stC', LSBigStep.seq hChkS (LSBigStep.ifEqFalse hneOk (LSBigStep.skip stC')),
            by rw [hsub rCode h6, hc_st], by rw [hsub rCodeBound h3, hbc, hCB_eq],
            ⟨⟨hInvF_upd stC' rCode (c + 1) (Or.inr (Or.inr (Or.inl rfl))) hInv'.1.1,
              by rw [updateReg_ne hdFC, hInv'.1.2]⟩, by rw [updateReg_ne hdWC, hInv'.2]⟩,
            by rw [hsub rOut h9]; exact hOutC, fun h0 => by rw [hsub rOut h9]; exact h0⟩)
      (fun hh => by
        obtain ⟨cS, hcS_lt, hW⟩ := hWitC hh
        refine ⟨cS, by rw [hCB_eq]; exact hcS_lt, fun stC hc_st hbc hInv _ => ?_⟩
        obtain ⟨stC', hChkS, hvrC', hsub, hOk1, hAcc1⟩ :=
          hW stC hInv.1.1.1 hInv.1.1.2.2.2 hInv.1.2 hInv.2 hc_st
        have heqOk : stC' rOk = stC' rOne := by rw [hOk1, hsub rOne h11, hInv.1.1.2.2.1]
        obtain ⟨hc'', hb'', hInv''⟩ := hMkOut stC stC' cS (stC' rAcc) hInv.1.2 hInv.2 hc_st
          (hbc.trans hCB_eq) hInv hvrC' hsub
        exact ⟨updateReg r B stC' rOut (stC' rAcc),
          LSBigStep.seq hChkS (LSBigStep.ifEqTrue heqOk (LSBigStep.copy rOut rAcc stC')),
          hc'', hb''.trans hCB_eq.symm, hInv'',
          by rw [updateReg_same (by omega), hAcc1, Nat.mod_eq_of_lt hB2]⟩)
    exact ⟨stC_end, hLoopC, by rw [← hCB_eq, hC_end], hInvCE, hOutC01, hMonoC, hHitC⟩
  have hRunW : ∀ (f : Nat), rg rPow2K ≤ f → f < rg rPow2K1 →
      ∀ st, InvF st → st rF = f → (st rOut = 0 ∨ (st rOut = 1 ∧ expected = 1)) →
      ∀ (hasHitW : Prop), (hasHitW → expected = 1) →
      (hasHitW → ∃ ωS cS, 1 ≤ ωS ∧ ωS < rg rPow2K ∧ cS < rg rCodeBound ∧ ∀ stC : Nat → Nat,
        ValidRegs B r stC →
        (∀ j < sub, j ≠ rF → j ≠ rW → j ≠ rCode → j ≠ rOut → j ≠ rZero → j ≠ rOne → stC j = rg j) →
        stC rF = f → stC rW = ωS → stC rCode = cS →
        ∃ stC', LSBigStep r B x checkStmt stC stC' ∧ ValidRegs B r stC' ∧
          (∀ j < sub, stC' j = stC j) ∧ stC' rOk = 1 ∧ stC' rAcc = 1) →
      ∃ stW_end, LSBigStep r B x
          (stmtForLt rW rPow2K (.ifEq rW rZero .skip
            (stmtForLt rCode rCodeBound (.seq checkStmt (.ifEq rOk rOne (.copy rOut rAcc) .skip))))) st stW_end ∧
        stW_end rF = f ∧ stW_end rPow2K1 = st rPow2K1 ∧ InvF stW_end ∧
        (stW_end rOut = 0 ∨ (stW_end rOut = 1 ∧ expected = 1)) ∧ (st rOut = 1 → stW_end rOut = 1) ∧
        (hasHitW → stW_end rOut = 1) := by
    intro f hf_ge hf_lt st hInv hf_st hOut_st hasHitW hImpW hWitW
    have hK_eq : st rPow2K = rg rPow2K := hInv.2.2.2 rPow2K h1 hd1F hd1W hd1C hd1O hd1Z hd11
    obtain ⟨stW_end, hLoopW, _, _, hInvWE, hOutW01, hMonoW, hHitW⟩ := lsBigStep_searchLoop1D
      (r := r) (B := B) (rI := rW) (rBound := rPow2K) (rOut := rOut) (x := x)
      (body := .ifEq rW rZero .skip
        (stmtForLt rCode rCodeBound (.seq checkStmt (.ifEq rOk rOne (.copy rOut rAcc) .skip))))
      (by omega) (by omega) hdWO (Ne.symm hd1W) (InvW f) st
      (by rw [hK_eq]; exact (hvr rPow2K).1 (by omega)) hasHitW expected hexp_01 hImpW
      ⟨hInvF_upd st rW 0 (Or.inr (Or.inl rfl)) hInv, by rw [updateReg_ne hdFW, hf_st]⟩
      hOut_st
      (fun w stW hw_lt hw_st hbw hInvW hOutW => by
        have hw_bound : w < rg rPow2K := by rwa [hK_eq] at hw_lt
        by_cases hw0 : w = 0
        · exact ⟨stW, LSBigStep.ifEqTrue (by rw [hw_st, hInvW.1.2.1, hw0]) (LSBigStep.skip stW), hw_st, hbw,
            ⟨hInvF_upd stW rW (w + 1) (Or.inr (Or.inl rfl)) hInvW.1,
             by rw [updateReg_ne hdFW, hInvW.2]⟩, hOutW, fun h => h⟩
        · obtain ⟨stC_end, hLoopC, _, hInvCE, hOutC01, hMonoC, _⟩ := hRunC f w hf_ge hf_lt
            (Nat.pos_of_ne_zero hw0) hw_bound stW hInvW hw_st hOutW False False.elim False.elim
          exact ⟨stC_end, LSBigStep.ifEqFalse (by rw [hw_st, hInvW.1.2.1]; exact hw0) hLoopC,
            hInvCE.2, by rw [hInvCE.1.1.2.2.2 rPow2K h1 hd1F hd1W hd1C hd1O hd1Z hd11, hK_eq],
            ⟨hInvF_upd stC_end rW (w + 1) (Or.inr (Or.inl rfl)) hInvCE.1.1,
             by rw [updateReg_ne hdFW, hInvCE.1.2]⟩, hOutC01, hMonoC⟩)
      (fun hh => by
        obtain ⟨ωS, cS, hw1, hw2, hc1, hWC⟩ := hWitW hh
        refine ⟨ωS, by rw [hK_eq]; exact hw2, fun stW hw_st hbw hInvW hOutW => ?_⟩
        obtain ⟨stC_end, hLoopC, _, hInvCE, _, _, hHitC⟩ := hRunC f ωS hf_ge hf_lt hw1 hw2 stW hInvW
          hw_st hOutW True (fun _ => hImpW hh) (fun _ => ⟨cS, hc1, hWC⟩)
        exact ⟨stC_end, LSBigStep.ifEqFalse (by rw [hw_st, hInvW.1.2.1]; omega) hLoopC,
          hInvCE.2, by rw [hInvCE.1.1.2.2.2 rPow2K h1 hd1F hd1W hd1C hd1O hd1Z hd11, hK_eq],
          ⟨hInvF_upd stC_end rW (ωS + 1) (Or.inr (Or.inl rfl)) hInvCE.1.1,
           by rw [updateReg_ne hdFW, hInvCE.1.2]⟩, hHitC trivial⟩)
    exact ⟨stW_end, hLoopW, hInvWE.2,
      by rw [hInvWE.1.2.2.2 rPow2K1 h2 hd2F hd2W hd2C hd2O hd2Z hd21,
             hInv.2.2.2 rPow2K1 h2 hd2F hd2W hd2C hd2O hd2Z hd21],
      hInvWE.1, hOutW01, hMonoW, hHitW⟩
  obtain ⟨sEnd, hLoopF, _, _, _, hOut01, _, hHit1⟩ := lsBigStep_searchLoop1D
    (r := r) (B := B) (rI := rF) (rBound := rPow2K1) (rOut := rOut) (x := x)
    (body := .ifLt rF rPow2K .skip
      (stmtForLt rW rPow2K (.ifEq rW rZero .skip
        (stmtForLt rCode rCodeBound (.seq checkStmt (.ifEq rOk rOne (.copy rOut rAcc) .skip))))))
    (by omega) (by omega) hdFO (Ne.symm hd2F) InvF s3
    (by rw [hs3_pres rPow2K1 hd2O hd2Z hd21]; exact (hvr rPow2K1).1 (by omega))
    (expected = 1) expected hexp_01 id
    ⟨validRegs_updateReg hB0 (hPre.validRegs hB0 hvr) _ _,
     by rw [updateReg_ne (Ne.symm hdFZ), hs3_z], by rw [updateReg_ne (Ne.symm hdF1), hs3_one],
     fun j hj h1' h2' h3' h4' h5' h6' => by rw [updateReg_ne h1', hs3_pres j h4' h5' h6']⟩
    (Or.inl hs3_out)
    (fun f st hf_lt hf_st hbound hInv hOut_st => by
      have hf_bound : f < rg rPow2K1 := by rwa [hs3_pres rPow2K1 hd2O hd2Z hd21] at hf_lt
      have hK_eq : st rPow2K = rg rPow2K := hInv.2.2.2 rPow2K h1 hd1F hd1W hd1C hd1O hd1Z hd11
      by_cases hflt : f < rg rPow2K
      · exact ⟨st, LSBigStep.ifLtTrue (by rw [hf_st, hK_eq]; exact hflt) (LSBigStep.skip st), hf_st, hbound,
          hInvF_upd st rF (f + 1) (Or.inl rfl) hInv, hOut_st, fun h => h⟩
      · obtain ⟨stW_end, hLoopW, hW_f, hW_b, hInvWE, hOutW01, hMonoW, _⟩ :=
          hRunW f (Nat.le_of_not_lt hflt) hf_bound st hInv hf_st hOut_st False False.elim False.elim
        exact ⟨stW_end, LSBigStep.ifLtFalse (by rw [hf_st, hK_eq]; exact hflt) hLoopW,
          hW_f, by rw [hW_b, hbound], hInvF_upd stW_end rF (f + 1) (Or.inl rfl) hInvWE, hOutW01, hMonoW⟩)
    (fun hex => by
      obtain ⟨fS, ωS, cS, hf1, hf2, hw1, hw2, hc1, hW⟩ := hComp hex
      refine ⟨fS, by rw [hs3_pres rPow2K1 hd2O hd2Z hd21]; exact hf2, fun st hf_st hbound hInv hOut_st => ?_⟩
      have hK_eq : st rPow2K = rg rPow2K := hInv.2.2.2 rPow2K h1 hd1F hd1W hd1C hd1O hd1Z hd11
      obtain ⟨stW_end, hLoopW, hW_f, hW_b, hInvWE, _, _, hHitW⟩ := hRunW fS hf1 hf2 st hInv
        hf_st hOut_st True (fun _ => hex) (fun _ => ⟨ωS, cS, hw1, hw2, hc1, hW⟩)
      exact ⟨stW_end, LSBigStep.ifLtFalse (by rw [hf_st, hK_eq]; omega) hLoopW,
        hW_f, by rw [hW_b, hbound], hInvF_upd stW_end rF (fS + 1) (Or.inl rfl) hInvWE, hHitW trivial⟩)
  refine ⟨sEnd, lsBigStep_seqList_append [.setConst rOut 0, .setConst rZero 0, .setConst rOne 1]
      [stmtForLt rF rPow2K1 (.ifLt rF rPow2K .skip
        (stmtForLt rW rPow2K (.ifEq rW rZero .skip
          (stmtForLt rCode rCodeBound (.seq checkStmt (.ifEq rOk rOne (.copy rOut rAcc) .skip))))))]
      (by simp) (by simp) hPre hLoopF, ?_⟩
  rcases hexp_01 with rfl | rfl
  · rcases hOut01 with h0 | ⟨_, h1⟩; exact h0; cases h1
  · exact hHit1 rfl

/-! ## Section 3: Configuration Decoding & Padded `NL` Tuple-Evaluation Language -/

private def stmtDecodeRegsAux (rPC rB baseRegs j : Nat) : Nat → LSStmt
  | 0 => .skip
  | rem + 1 =>
      .seq (.divMod rPC (baseRegs + j) rPC rB) (stmtDecodeRegsAux rPC rB baseRegs (j + 1) rem)

private theorem stmtDecodeRegsAux_valid_above {rPC rB baseRegs r minB : Nat}
    (hB : rB < baseRegs) (hPC : rPC < baseRegs) (hmP : minB ≤ rPC) (hmG : minB ≤ baseRegs) :
    ∀ j rem, baseRegs + j + rem ≤ r →
      (stmtDecodeRegsAux rPC rB baseRegs j rem).valid r minB = true
  | _, 0, _ => rfl
  | j, rem + 1, hr => by
      dsimp only [stmtDecodeRegsAux, LSStmt.valid]
      rw [stmtDecodeRegsAux_valid_above hB hPC hmP hmG (j + 1) rem (by omega)]
      simp only [Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; omega

private theorem stmtDecodeRegsAux_spec {rPC rB baseRegs r BM B c : Nat} {x : Word}
    (hBM_pos : 0 < BM) (hBM_le : BM ≤ B) (hB : rB < baseRegs) (hPC : rPC < baseRegs) (hNe : rB ≠ rPC) :
    ∀ j rem rg, baseRegs + j + rem ≤ r → ValidRegs B r rg →
      rg rPC = c / BM ^ j → rg rB = BM →
      ∃ rg', LSBigStep r B x (stmtDecodeRegsAux rPC rB baseRegs j rem) rg rg' ∧
        rg' rPC = c / BM ^ (j + rem) ∧
        (∀ i < rem, rg' (baseRegs + j + i) = (c / BM ^ (j + i)) % BM) ∧
        (∀ l < baseRegs + j, l ≠ rPC → rg' l = rg l) ∧
        (∀ l, baseRegs + j + rem ≤ l → rg' l = rg l)
  | j, 0, rg, _, _, hpc, _ =>
      ⟨rg, LSBigStep.skip rg, by simpa only [Nat.add_zero] using hpc,
        fun _ hi => absurd hi (Nat.not_lt_zero _), fun _ _ _ => rfl, fun _ _ => rfl⟩
  | j, rem + 1, rg, hr, hvr, hpc, hBM_eq => by
      have hB0 : 0 < B := lt_of_lt_of_le hBM_pos hBM_le
      let st1 := updateReg r B (updateReg r B rg rPC (if rg rB = 0 then 0 else rg rPC / rg rB))
        (baseRegs + j) (if rg rB = 0 then 0 else rg rPC % rg rB)
      have hBM_ne' : BM ≠ 0 := Nat.ne_of_gt hBM_pos
      have hdiv : c / BM ^ j / BM = c / BM ^ (j + 1) := by rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ]
      have hpc_ltB : c / BM ^ (j + 1) < B := by
        rw [← hdiv, ← hpc]; exact lt_of_le_of_lt (Nat.div_le_self _ _) ((hvr rPC).1 (by omega))
      have hst1_pc : st1 rPC = c / BM ^ (j + 1) := by
        dsimp only [st1]
        rw [updateReg_ne (by omega), updateReg_same (by omega), hBM_eq, hpc]
        simp only [hBM_ne', ↓reduceIte]; rw [hdiv, Nat.mod_eq_of_lt hpc_ltB]
      have hst1_bj : st1 (baseRegs + j) = (c / BM ^ j) % BM := by
        dsimp only [st1]; rw [updateReg_same (by omega), hBM_eq, hpc]
        simp only [hBM_ne', ↓reduceIte]
        exact Nat.mod_eq_of_lt (lt_of_lt_of_le (Nat.mod_lt _ hBM_pos) hBM_le)
      have hst1_B : st1 rB = BM := by
        dsimp only [st1]; rw [updateReg_ne (by omega), updateReg_ne hNe, hBM_eq]
      have hst1_lt : ∀ l < baseRegs + j, l ≠ rPC → st1 l = rg l := fun l hl hne => by
        dsimp only [st1]; rw [updateReg_ne (by omega), updateReg_ne hne]
      have hst1_gt : ∀ l, baseRegs + (j + 1) ≤ l → st1 l = rg l := fun l hl => by
        dsimp only [st1]; rw [updateReg_ne (by omega), updateReg_ne (by omega)]
      obtain ⟨rg', hrest, hpc', hreg', hlt', hgt'⟩ :=
        stmtDecodeRegsAux_spec hBM_pos hBM_le hB hPC hNe (j + 1) rem st1 (by omega)
          (validRegs_updateReg hB0 (validRegs_updateReg hB0 hvr _ _) _ _) hst1_pc hst1_B
      refine ⟨rg', LSBigStep.seq (LSBigStep.divMod rPC (baseRegs + j) rPC rB rg) hrest,
        by simpa only [show j + 1 + rem = j + (rem + 1) by omega] using hpc',
        fun i hi => ?_, fun l hl hne => by rw [hlt' l (by omega) hne, hst1_lt l hl hne],
        fun l hl => by rw [hgt' l (by omega), hst1_gt l (by omega)]⟩
      cases i with
      | zero =>
          rw [Nat.add_zero, hlt' (baseRegs + j) (by omega) (by omega), hst1_bj, Nat.add_zero]
      | succ i' =>
          simpa only [show baseRegs + j + (i' + 1) = baseRegs + (j + 1) + i' by omega,
            show j + 1 + i' = j + (i' + 1) by omega] using hreg' i' (by omega)

/-- `LSStmt` decoding mixed-radix configuration code `rg rC` modulo `rg rB = BM` into program
counter `rPC` and register block `baseRegs .. baseRegs + numRegs - 1`. -/
def stmtDecodeCfg (numRegs rC rB rPC baseRegs : Nat) : LSStmt :=
  .seq (.copy rPC rC) (stmtDecodeRegsAux rPC rB baseRegs 0 numRegs)

/-- Generalized structural validity of `stmtDecodeCfg` above `minB`. -/
theorem stmtDecodeCfg_valid_above {numRegs rC rB rPC baseRegs r minB : Nat}
    (hC : rC < r) (hB : rB < baseRegs) (hPC : rPC < baseRegs)
    (hmP : minB ≤ rPC) (hmG : minB ≤ baseRegs) (hr : baseRegs + numRegs ≤ r) :
    (stmtDecodeCfg numRegs rC rB rPC baseRegs).valid r minB = true := by
  dsimp only [stmtDecodeCfg, LSStmt.valid]
  rw [stmtDecodeRegsAux_valid_above hB hPC hmP hmG 0 numRegs (by omega)]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.and_true]; omega

/-- Big-step specification of `stmtDecodeCfg` decoding configuration `rg rC` under bound `BM ≤ B`. -/
theorem stmtDecodeCfg_spec {numRegs rC rB rPC baseRegs r BM B : Nat} {x : Word}
    {rg : Nat → Nat} (hBM_pos : 0 < BM) (hBM_le : BM ≤ B) (hC : rC < baseRegs)
    (hB : rB < baseRegs) (hPC : rPC < baseRegs) (_hCP : rC ≠ rPC) (hBP : rB ≠ rPC)
    (hr : baseRegs + numRegs ≤ r) (hvr : ValidRegs B r rg) (hBM_eq : rg rB = BM) :
    let c := rg rC
    ∃ rg', LSBigStep r B x (stmtDecodeCfg numRegs rC rB rPC baseRegs) rg rg' ∧
      ValidRegs B r rg' ∧ rg' rPC = pcOf BM numRegs c ∧
      (∀ i < numRegs, rg' (baseRegs + i) = decodeRegs BM numRegs c i) ∧
      (∀ l < baseRegs, l ≠ rPC → rg' l = rg l) ∧
      (∀ l, baseRegs + numRegs ≤ l → rg' l = rg l) := by
  intro c
  have hB0 : 0 < B := lt_of_lt_of_le hBM_pos hBM_le
  let s1 := updateReg r B rg rPC c
  have hs1_pc : s1 rPC = c / BM ^ 0 := by
    dsimp only [s1]
    rw [updateReg_same (by omega), Nat.pow_zero, Nat.div_one, Nat.mod_eq_of_lt ((hvr rC).1 (by omega))]
  have hs1_B : s1 rB = BM := by dsimp only [s1]; rw [updateReg_ne hBP, hBM_eq]
  obtain ⟨rg', hrest, hpc', hreg', hlt', hgt'⟩ := stmtDecodeRegsAux_spec hBM_pos hBM_le hB hPC hBP 0
    numRegs s1 (by omega) (validRegs_updateReg hB0 hvr _ _) hs1_pc hs1_B
  refine ⟨rg', LSBigStep.seq (LSBigStep.copy rPC rC rg) hrest,
    hrest.validRegs hB0 (validRegs_updateReg hB0 hvr _ _),
    by simpa only [Nat.zero_add, pcOf] using hpc',
    fun i hi => by simpa only [Nat.add_zero, Nat.zero_add, decodeRegs, hi, ↓reduceIte] using hreg' i hi,
    fun l hl hne => by rw [hlt' l (by omega) hne]; exact updateReg_ne hne rg,
    fun l hl => by rw [hgt' l (by omega)]; exact updateReg_ne (by omega) rg⟩

/-- `LSStmt` comparing two contiguous `k`-register blocks `baseA ..` and `baseB ..` into `rOut`. -/
def stmtRegsEq : Nat → Nat → Nat → Nat → LSStmt
  | 0, _, _, rOut => .setConst rOut 1
  | k + 1, bA, bB, rOut => .ifEq bA bB (stmtRegsEq k (bA + 1) (bB + 1) rOut) (.setConst rOut 0)

/-- Generalized structural validity of `stmtRegsEq` above `minB`. -/
theorem stmtRegsEq_valid_above {rOut r minB : Nat} (hr : 1 ≤ r) (ho : rOut < r) (hmO : minB ≤ rOut) :
    ∀ k bA bB, bA + k ≤ r → bB + k ≤ r → (stmtRegsEq k bA bB rOut).valid r minB = true
  | 0, _, _, _, _ => by simp only [stmtRegsEq, LSStmt.valid, Bool.and_eq_true, decide_eq_true_eq]; exact ⟨ho, hmO⟩
  | k + 1, bA, bB, hA, hB => by
      dsimp only [stmtRegsEq, LSStmt.valid]
      rw [stmtRegsEq_valid_above hr ho hmO k (bA + 1) (bB + 1) (by omega) (by omega)]
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.and_true]; omega

/-- Big-step specification of `stmtRegsEq`. -/
theorem stmtRegsEq_spec {rOut r B : Nat} {x : Word} (hB2 : 2 ≤ B) (ho : rOut < r) :
    ∀ k bA bB rg, bA + k ≤ r → bB + k ≤ r →
      ∃ rg', LSBigStep r B x (stmtRegsEq k bA bB rOut) rg rg' ∧
        rg' rOut = (if ∀ i < k, rg (bA + i) = rg (bB + i) then 1 else 0) ∧
        ∀ l, l ≠ rOut → rg' l = rg l
  | 0, _, _, rg, _, _ =>
      ⟨updateReg r B rg rOut 1, LSBigStep.setConst rOut 1 rg,
        by rw [updateReg_same ho, Nat.mod_eq_of_lt hB2]; simp, fun _ hne => updateReg_ne hne rg⟩
  | k + 1, bA, bB, rg, hA, hB => by
      by_cases heq : rg bA = rg bB
      · obtain ⟨rg', hstep, hout, hpres⟩ := stmtRegsEq_spec hB2 ho k (bA + 1) (bB + 1) rg (by omega) (by omega)
        refine ⟨rg', LSBigStep.ifEqTrue heq hstep, ?_, hpres⟩
        rw [hout]
        have hiff : (∀ i < k + 1, rg (bA + i) = rg (bB + i)) ↔ ∀ i < k, rg (bA + 1 + i) = rg (bB + 1 + i) :=
          ⟨fun h i hi => by rw [Nat.add_assoc, Nat.add_assoc]; exact h (1 + i) (by omega),
           fun h i hi => by cases i with
             | zero => simpa only [Nat.add_zero] using heq
             | succ i' => simpa only [show 1 + i' = i' + 1 by omega, Nat.add_assoc] using h i' (by omega)⟩
        by_cases hAll : ∀ i < k, rg (bA + 1 + i) = rg (bB + 1 + i)
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hAll),
            ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr hAll))]
        · have hnot : ¬ ∀ i < k + 1, rg (bA + i) = rg (bB + i) := fun h => hAll (hiff.mp h)
          rw [ite_eq_right_of_eq_false _ _ (eq_false hAll),
            ite_eq_right_of_eq_false _ _ (eq_false hnot)]
      · refine ⟨updateReg r B rg rOut 0, LSBigStep.ifEqFalse heq (LSBigStep.setConst rOut 0 rg), ?_,
          fun _ hne => updateReg_ne hne rg⟩
        rw [updateReg_same ho, Nat.zero_mod]
        have hnot : ¬ ∀ i < k + 1, rg (bA + i) = rg (bB + i) := fun h => heq (h 0 (Nat.zero_lt_succ k))
        simp only [hnot, ↓reduceIte]

/-- Checks that every write target of `s` lies strictly below upper bound `ub`. -/
def LSStmt.writesBelow (ub : Nat) : LSStmt → Bool
  | .skip => true
  | .setConst d _ | .setLen d | .copy d _ | .inc d | .dec d | .add d _ _ | .mul d _ _ =>
      decide (d < ub)
  | .divMod q rm _ _ => decide (q < ub) && decide (rm < ub)
  | .seq s₁ s₂ | .ifEq _ _ s₁ s₂ | .ifLt _ _ s₁ s₂ | .ifInput _ s₁ s₂ =>
      s₁.writesBelow ub && s₂.writesBelow ub
  | .whileLt _ _ body => body.writesBelow ub

/-- Every register at index `≥ ub` is preserved by any `LSBigStep` when `s.writesBelow ub = true`. -/
theorem LSBigStep.preservesAtOrAbove {r B ub : Nat} {x : Word} {s : LSStmt}
    {rg₀ rg₁ : Nat → Nat} (h : LSBigStep r B x s rg₀ rg₁) (hw : s.writesBelow ub = true) :
    ∀ j, ub ≤ j → rg₁ j = rg₀ j := by
  induction h with
  | skip _ => intro _ _; rfl
  | setConst d _ _ | setLen d _ | copy d _ _ | inc d _ | dec d _ | add d _ _ _ | mul d _ _ _ =>
      intro j hj; simp only [LSStmt.writesBelow, decide_eq_true_eq] at hw; exact updateReg_ne (by omega) _
  | divMod q rm _ _ _ =>
      intro j hj; simp only [LSStmt.writesBelow, Bool.and_eq_true, decide_eq_true_eq] at hw
      rw [updateReg_ne (by omega), updateReg_ne (by omega)]
  | seq _ _ ih₁ ih₂ =>
      simp only [LSStmt.writesBelow, Bool.and_eq_true] at hw
      intro j hj; exact (ih₂ hw.2 j hj).trans (ih₁ hw.1 j hj)
  | ifEqTrue _ _ ih | ifLtTrue _ _ ih | ifInputTrue _ _ ih =>
      simp only [LSStmt.writesBelow, Bool.and_eq_true] at hw; exact ih hw.1
  | ifEqFalse _ _ ih | ifLtFalse _ _ ih | ifInputFalse _ _ ih =>
      simp only [LSStmt.writesBelow, Bool.and_eq_true] at hw; exact ih hw.2
  | whileDone _ => intro _ _; rfl
  | whileStep _ _ _ ihB ihR =>
      simp only [LSStmt.writesBelow] at hw
      intro j hj; exact (ihR hw j hj).trans (ihB hw j hj)

/-- Finite program-counter dispatch over `prog : List NLInstr` starting at index `idx`. -/
def stmtDispatchNLPC (rPC rTmp : Nat) (mkArm : NLInstr → LSStmt) : Nat → List NLInstr → LSStmt
  | _, [] => .skip
  | idx, ins :: rest =>
      .seq (.setConst rTmp idx)
        (.ifEq rPC rTmp (mkArm ins) (stmtDispatchNLPC rPC rTmp mkArm (idx + 1) rest))

/-- Structural validity of `stmtDispatchNLPC` above `base`. -/
theorem stmtDispatchNLPC_valid {r base rPC rTmp : Nat} {mkArm : NLInstr → LSStmt}
    (hr1 : 1 ≤ r) (hpc : rPC < r) (htmp : rTmp < r) (htmpB : base ≤ rTmp) :
    ∀ (idx : Nat) (prog : List NLInstr),
      (∀ ins ∈ prog, (mkArm ins).valid r base = true) →
      (stmtDispatchNLPC rPC rTmp mkArm idx prog).valid r base = true
  | _, [], _ => rfl
  | idx, ins :: rest, h => by
      dsimp only [stmtDispatchNLPC, LSStmt.valid]
      have h1 := h ins (List.mem_cons_self ..)
      have h2 := stmtDispatchNLPC_valid hr1 hpc htmp htmpB (idx + 1) rest
        (fun u hu => h u (List.mem_cons_of_mem ins hu))
      simp only [h1, h2, Bool.and_eq_true, decide_eq_true_eq]
      repeat' first | omega | constructor

/-- Big-step specification of `stmtDispatchNLPC`. -/
theorem stmtDispatchNLPC_spec {r B rPC rTmp : Nat} {x : Word} {mkArm : NLInstr → LSStmt}
    (htmp : rTmp < r) (hne : rPC ≠ rTmp) :
    ∀ (idx : Nat) (prog : List NLInstr) (rg : Nat → Nat) (k : Nat) (ins : NLInstr),
      idx + prog.length ≤ B → k < prog.length → prog[k]? = some ins → rg rPC = idx + k →
      ∀ (P : (Nat → Nat) → Prop),
        (∀ st, (∀ j, j ≠ rTmp → st j = rg j) → st rTmp = idx + k →
          ∃ rg', LSBigStep r B x (mkArm ins) st rg' ∧ P rg') →
        ∃ rg', LSBigStep r B x (stmtDispatchNLPC rPC rTmp mkArm idx prog) rg rg' ∧ P rg'
  | _, [], _, _, _, _, hk, _, _, _, _ => absurd hk (Nat.not_lt_zero _)
  | idx, _ :: _, rg, 0, ins, hB, _, hget, hpc, _, hArm => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      let st := updateReg r B rg rTmp idx
      have hst_tmp : st rTmp = idx + 0 := by
        dsimp only [st]; rw [updateReg_same htmp, Nat.add_zero, Nat.mod_eq_of_lt (by simp at hB; omega)]
      have hst_pc : st rPC = idx + 0 := by dsimp only [st]; rw [updateReg_ne hne, hpc]
      obtain ⟨rg', hstep, hP⟩ := hArm st (fun _ hj => updateReg_ne hj rg) hst_tmp
      exact ⟨rg', LSBigStep.seq (LSBigStep.setConst rTmp idx rg)
        (LSBigStep.ifEqTrue (show st rPC = st rTmp by rw [hst_pc, hst_tmp]) hstep), hP⟩
  | idx, _ :: rest, rg, k + 1, ins, hB, hk, hget, hpc, P, hArm => by
      simp only [List.getElem?_cons_succ] at hget
      let st := updateReg r B rg rTmp idx
      have hst_tmp : st rTmp = idx := by
        dsimp only [st]; rw [updateReg_same htmp, Nat.mod_eq_of_lt (by simp at hB; omega)]
      have hst_pc : st rPC = idx + (k + 1) := by dsimp only [st]; rw [updateReg_ne hne, hpc]
      have hne_pc : st rPC ≠ st rTmp := by rw [hst_pc, hst_tmp]; omega
      obtain ⟨rg', hstep, hP⟩ := stmtDispatchNLPC_spec htmp hne (idx + 1) rest st k ins
        (by simp at hB; omega) (by simp at hk; omega) hget (by rw [hst_pc]; omega)
        P (fun u hu hut => hArm u (fun j hj => by rw [hu j hj]; exact updateReg_ne hj rg) (by omega))
      exact ⟨rg', LSBigStep.seq (LSBigStep.setConst rTmp idx rg) (LSBigStep.ifEqFalse hne_pc hstep), hP⟩

/-- Configuration equality from matching decoded `pcOf` and register values `< r`. -/
theorem encodeCfg_eq_of_decode_eq {B r pc' c2 : Nat} {regs' : Nat → Nat}
    (hB : 0 < B) (hpc : pcOf B r c2 = pc')
    (hreg : ∀ i < r, decodeRegs B r c2 i = regs' i) :
    c2 = encodeCfg B r pc' regs' := by
  rw [← encodeCfg_decode hB r c2, hpc]; dsimp only [encodeCfg]; congr 1
  have haux : ∀ k ≤ r, encodeRegs B k (decodeRegs B r c2) = encodeRegs B k regs' := fun k => by
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; dsimp only [encodeRegs]; rw [ih (by omega), hreg k hk]
  exact haux r (le_refl r)

/-- Counts the maximal leading run of `false` bits in a Boolean word. -/
def countLeadingZeros : Word → Nat
  | [] => 0
  | false :: rest => countLeadingZeros rest + 1
  | true :: _ => 0

/-- `countLeadingZeros` on `List.replicate z false ++ true :: rest` equals `z`. -/
theorem countLeadingZeros_rep_true : ∀ (z : Nat) (rest : Word),
    countLeadingZeros (List.replicate z false ++ true :: rest) = z
  | 0, _ => rfl
  | z + 1, rest => by
      dsimp only [List.replicate_succ, List.cons_append, countLeadingZeros]
      rw [countLeadingZeros_rep_true z rest]

/-- Length-uniformly padded tuple packet `List.replicate P true ++ false :: replicate (M - P) false ++ pkt`
where `M = lsRegBound padExp pkt.length` and `P = 2 ^ (k + 2)` when `2 ^ (k + 2) ≤ M`. -/
def padTuplePacket (padExp : Nat) (pkt : Word) : Word :=
  let M := lsRegBound padExp pkt.length
  let k := countLeadingOnes pkt
  let P := if 2 ^ (k + 2) ≤ M then 2 ^ (k + 2) else 0
  List.replicate P true ++ [false] ++ List.replicate (M - P) false ++ pkt

/-- Exact length of `padTuplePacket padExp pkt`, depending solely on `pkt.length`. -/
theorem padTuplePacket_length (padExp : Nat) (pkt : Word) :
    (padTuplePacket padExp pkt).length = lsRegBound padExp pkt.length + 1 + pkt.length := by
  dsimp only [padTuplePacket]
  split_ifs with h <;> simp only [List.length_append, List.length_replicate, List.length_singleton] <;> omega

/-- Decodes a padded tuple packet into `(x, k, f, r, pairs, 2^k)` when valid. -/
def decodePaddedPacket (w : Word) :
    Option (Word × Nat × Nat × Nat × List (Nat × Nat) × Nat) :=
  let P := countLeadingOnes w
  let Z := countLeadingZeros (w.drop P)
  if 1 ≤ Z ∧ P + Z ≤ w.length then
    match decodeTuplePacket (w.drop (P + Z)) with
    | none => none
    | some (x, k, f, r, pairs) =>
        if 2 ≤ k ∧ 1 ≤ r ∧ P = 2 ^ (k + 2) ∧ 2 ^ k ≤ f ∧ f < 2 ^ (k + 1) then
          some (x, k, f, r, pairs, 2 ^ k)
        else none
  else none

private theorem countLeadingOnes_rep_false_m3 : ∀ (k : Nat) (rest : Word),
    countLeadingOnes (List.replicate k true ++ false :: rest) = k
  | 0, _ => rfl
  | k + 1, rest => by
      dsimp only [List.replicate_succ, List.cons_append, countLeadingOnes]
      rw [countLeadingOnes_rep_false_m3 k rest]

/-- `decodePaddedPacket` inverts `padTuplePacket` on valid `encodeTuplePacket` packets. -/
theorem decodePaddedPacket_padTuplePacket (padExp : Nat) (x : Word) {k f r code : Nat}
    (hk : 2 ≤ k) (hr : 1 ≤ r) (hf1 : 2 ^ k ≤ f) (hf2 : f < 2 ^ (k + 1))
    (hPad : 2 ^ (k + 2) ≤ lsRegBound padExp (encodeTuplePacket x k f r code).length) :
    decodePaddedPacket (padTuplePacket padExp (encodeTuplePacket x k f r code)) =
      some (x, k, f, r, unpackPairs k r code, 2 ^ k) := by
  let pkt := encodeTuplePacket x k f r code
  have hPad' : 2 ^ (k + 2) ≤ lsRegBound padExp pkt.length := hPad
  let tail := natToBits (k + 1) f ++ List.replicate r true ++ [false] ++ natToBits (2 * r * k) code ++ x
  have hk_eq : countLeadingOnes pkt = k := by
    have : pkt = List.replicate k true ++ false :: tail := by simp [pkt, tail, encodeTuplePacket, List.append_assoc]
    rw [this]; exact countLeadingOnes_rep_false_m3 k _
  let M := lsRegBound padExp pkt.length; let Z := 1 + (M - 2 ^ (k + 2))
  have hP_eq : countLeadingOnes (padTuplePacket padExp pkt) = 2 ^ (k + 2) := by
    dsimp only [padTuplePacket]; rw [hk_eq, ite_eq_left_of_eq_true _ _ (eq_true hPad')]
    have : List.replicate (2 ^ (k + 2)) true ++ [false] ++
        List.replicate (M - 2 ^ (k + 2)) false ++ pkt =
        List.replicate (2 ^ (k + 2)) true ++ false :: (List.replicate (M - 2 ^ (k + 2)) false ++ pkt) := by
      simp [List.append_assoc]
    rw [this]; exact countLeadingOnes_rep_false_m3 _ _
  have hdropP : (padTuplePacket padExp pkt).drop (2 ^ (k + 2)) = List.replicate Z false ++ pkt := by
    dsimp only [padTuplePacket]; rw [hk_eq, ite_eq_left_of_eq_true _ _ (eq_true hPad')]
    have : List.replicate (2 ^ (k + 2)) true ++ [false] ++ List.replicate (M - 2 ^ (k + 2)) false ++ pkt =
        List.replicate (2 ^ (k + 2)) true ++ (List.replicate Z false ++ pkt) := by
      dsimp only [Z]; rw [show 1 + (M - 2 ^ (k + 2)) = 1 + (M - 2 ^ (k + 2)) by rfl,
        List.replicate_add, List.replicate_one]; simp [List.append_assoc]
    rw [this, List.drop_left' (by simp)]
  have hpkt_head : ∃ t, pkt = true :: t := by
    have hk_rep : List.replicate k true = true :: List.replicate (k - 1) true := by
      cases k with | zero => omega | succ m => rfl
    exact ⟨List.replicate (k - 1) true ++ [false] ++ tail, by simp [pkt, tail, encodeTuplePacket, hk_rep]⟩
  obtain ⟨t, ht⟩ := hpkt_head
  have hZ_eq : countLeadingZeros ((padTuplePacket padExp pkt).drop (2 ^ (k + 2))) = Z := by
    rw [hdropP, ht]; exact countLeadingZeros_rep_true Z t
  have hdropAll : (padTuplePacket padExp pkt).drop (2 ^ (k + 2) + Z) = pkt := by
    rw [← List.drop_drop, hdropP, List.drop_left' (by simp)]
  have hlen_le : 2 ^ (k + 2) + Z ≤ (padTuplePacket padExp pkt).length := by
    rw [padTuplePacket_length]; dsimp only [Z, M]; omega
  dsimp only [pkt] at hP_eq hZ_eq hdropAll hlen_le
  dsimp only [decodePaddedPacket]; rw [hP_eq, hZ_eq]
  rw [ite_eq_left_of_eq_true _ _ (eq_true (⟨by omega, hlen_le⟩ : 1 ≤ Z ∧ _)),
    hdropAll, decodeTuplePacket_encodeTuplePacket x hf2]
  dsimp only
  exact ite_eq_left_of_eq_true _ _ (eq_true (⟨hk, hr, rfl, hf1, hf2⟩ : 2 ≤ k ∧ _))

/-- Flattened `(V + 1) * V`-bit layered reachability vector for `NLMachine` `M` on input `x`. -/
def reachTranscriptVec (M : NLMachine) (x : Word) : Word :=
  let B := lsRegBound M.spaceExp x.length
  let V := M.configCount x.length
  (List.range ((V + 1) * V)).map fun idx =>
    graphReachBool (nlStep M.prog M.numRegs B x) V (idx / V) 0 (idx % V)

/-- Agreement between `reachTranscriptVec M x` and `reachTranscript (nlConfigGraph M x) ⟨0, hV⟩`. -/
theorem reachTranscriptVec_eval_eq (M : NLMachine) (hM : M.WellFormed) (x : Word) (k f α : Nat) :
    let hV : 0 < M.configCount x.length :=
      Nat.mul_pos hM.1 (Nat.pow_pos (lsRegBound_pos M.spaceExp x.length))
    let b := reachTranscriptVec M x
    streamGF2PolyEval k f (fun i : Fin b.length => OracleCircuit.lookup b i.val) α =
      streamGF2PolyEval k f (reachTranscript (nlConfigGraph M x) ⟨0, hV⟩) α := by
  intro hV b
  have hlen : b.length = (M.configCount x.length + 1) * M.configCount x.length := by
    simp [b, reachTranscriptVec]
  have hagree : ∀ (r : Nat) (h1 : r ≤ b.length) (h2 : r ≤ (M.configCount x.length + 1) * M.configCount x.length),
      streamGF2PolyEvalPrefix k f (fun i : Fin b.length => OracleCircuit.lookup b i.val) α r h1 =
        streamGF2PolyEvalPrefix k f (reachTranscript (nlConfigGraph M x) ⟨0, hV⟩) α r h2 := by
    intro r; induction r with
    | zero => intro _ _; rfl
    | succ r ih =>
        intro h1 h2
        have hih := ih (Nat.le_of_succ_le h1) (Nat.le_of_succ_le h2)
        dsimp only [streamGF2PolyEvalPrefix]; rw [hih]
        have hb : OracleCircuit.lookup b r =
            reachTranscript (nlConfigGraph M x) ⟨0, hV⟩ ⟨r, h2⟩ := by
          dsimp only [b, reachTranscriptVec, OracleCircuit.lookup]
          rw [List.getElem?_eq_getElem (by simp; exact h2), Option.getD_some,
            List.getElem_map, List.getElem_range]
          dsimp only [reachTranscript, layerIdxEquiv, Equiv.coe_fn_symm_mk]
          rw [Bool.eq_iff_iff, graphReachBool_eq_true_iff _ (M.configCount x.length)
              (fun _ _ _ he => (nlStep_lt M.prog M.numRegs (lsRegBound M.spaceExp x.length) x he).2),
            reachIn_nlConfigGraph_iff M x hV ⟨0, hV⟩ (r / M.configCount x.length)
              ⟨r % M.configCount x.length, Nat.mod_lt _ hV⟩]
          rfl
        simp only [hb]
  have hCast : ∀ {n : Nat} {g : Fin n → Bool} {r₁ r₂ : Nat} (hr : r₁ = r₂) (h1 : r₁ ≤ n) (h2 : r₂ ≤ n),
      streamGF2PolyEvalPrefix k f g α r₁ h1 = streamGF2PolyEvalPrefix k f g α r₂ h2 := by
    rintro n g r₁ _ rfl h1 h2; rfl
  dsimp only [streamGF2PolyEval]
  exact congrArg Prod.fst ((hagree b.length le_rfl hlen.le).trans (hCast hlen hlen.le le_rfl))

/-- Padded tuple-evaluation `NL` language for `M : NLMachine`: checks that `w` decodes as a
valid padded tuple packet `(x, k, f, r, pairs, 2^k)` and that every `(α, y) ∈ pairs` satisfies
`streamGF2PolyEval k f (reachTranscriptVec M x) α = y`. -/
def nlTupleEvalLang (M : NLMachine) (w : Word) : Bool :=
  match decodePaddedPacket w with
  | none => false
  | some (x, k, f, _, pairs, _) =>
      let b := reachTranscriptVec M x
      pairs.all fun p => decide (streamGF2PolyEval k f
        (fun i : Fin b.length => OracleCircuit.lookup b i.val) p.1 = p.2)


/-! ## Section 4: Pullback & Transitivity of `LogSpaceManyOneRed` -/

private theorem lsInline_evalBit_valid {M : LSMachine} (hM : M.WellFormed)
    {base rVLen rIdx rOut r minB : Nat} (hVL : rVLen < base) (hIx : rIdx < base)
    (hO : rOut < base) (hmO : minB ≤ rOut) (hmB : minB ≤ base) (hr : base + 7 + M.numRegs ≤ r) :
    (stmtInlineLS M base rVLen (fun _ i o => .ifInput i (.setConst o 1) (.setConst o 0))
      (some rIdx) rOut).valid r minB = true :=
  stmtInlineLS_valid_above hM hVL hO hmB hmO (fun _ h => by cases h; exact hIx)
    (fun j _ => by simp only [LSStmt.valid, Bool.and_eq_true, decide_eq_true_eq]; omega) (by omega)

private theorem lsInline_evalFnBit_spec {f : Word → Word} {M : LSMachine} (hM : M.WellFormed)
    (hr1 : 1 ≤ M.numRegs) {fLen : Nat → Nat} (hfl : ∀ x, (f x).length = fLen x.length)
    (hb : ∀ n, fLen n ≤ lsRegBound M.spaceExp n)
    (hspec : ∀ w i, i < fLen w.length → lsHaltsWithFrom M w i (OracleCircuit.lookup (f w) i))
    {r B rXLen rFLen base rIdx rOut : Nat} {x : Word} {rg : Nat → Nat}
    (hXL : rXLen < base) (hIx : rIdx < base) (hO : rOut < base)
    (hr : base + 7 + M.numRegs ≤ r) (hvr : ValidRegs B r rg) (hB2 : 2 ≤ B)
    (hBM : inlineLSBound M x.length ≤ B) (hxl : rg rXLen = x.length) (hfl_eq : rg rFLen = (f x).length) :
    ∃ rg', LSBigStep r B x (.ifLt rIdx rFLen (stmtInlineLS M base rXLen
        (fun _ i o => .ifInput i (.setConst o 1) (.setConst o 0)) (some rIdx) rOut)
      (.setConst rOut 0)) rg rg' ∧ rg' rOut = (if OracleCircuit.lookup (f x) (rg rIdx) then 1 else 0) ∧
      ∀ j < base, j ≠ rOut → rg' j = rg j := by
  by_cases hlt : rg rIdx < rg rFLen
  · have hilt : rg rIdx < fLen x.length := by rw [hfl_eq, hfl x] at hlt; exact hlt
    obtain ⟨st', hSub, hSubO, hSubP⟩ := stmtInlineLS_spec hM (base := base) (rVLen := rXLen)
      (rOut := rOut) (r := r) (B := B) (x := x) (v := x) (rg := rg)
      (vBitStmt := fun _ i o => .ifInput i (.setConst o 1) (.setConst o 0))
      (initReg0? := some rIdx) hXL hO hr hvr hBM hxl
      (fun _ hrI => by cases hrI; exact ⟨hIx, hr1, Nat.lt_of_lt_of_le hilt (hb x.length)⟩)
      (fun j u _ _ _ => by
        cases hb' : OracleCircuit.lookup x (u (base + 7 + j))
        · exact ⟨updateReg r B u (base + 6) 0, .ifInputFalse hb' (.setConst _ 0 u),
            by rw [updateReg_same (by omega), Nat.zero_mod]; rfl, fun _ _ hm => updateReg_ne hm u⟩
        · exact ⟨updateReg r B u (base + 6) 1, .ifInputTrue hb' (.setConst _ 1 u),
            by rw [updateReg_same (by omega), Nat.mod_eq_of_lt hB2]; rfl, fun _ _ hm => updateReg_ne hm u⟩)
    exact ⟨st', .ifLtTrue hlt hSub, by
      rw [hSubO, encodeCfg_reg0Init (B := lsRegBound M.spaceExp x.length) (r := M.numRegs)
        hr1 (lt_of_lt_of_le hilt (hb x.length)), lsIsHaltWith_true_eq_of_halts (hspec x (rg rIdx) hilt)], hSubP⟩
  · have hge : (f x).length ≤ rg rIdx := by rw [hfl_eq] at hlt; omega
    have hlook0 : OracleCircuit.lookup (f x) (rg rIdx) = false := by
      dsimp only [OracleCircuit.lookup]; rw [List.getElem?_eq_none hge, Option.getD_none]
    exact ⟨updateReg r B rg rOut 0, .ifLtFalse hlt (.setConst rOut 0 rg),
      by rw [updateReg_same (by omega), Nat.zero_mod, hlook0]; rfl, fun _ _ hm => updateReg_ne hm rg⟩

private theorem lsInline_vBit_valid {M₁ M₂ : LSMachine} (hM₁ : M₁.WellFormed) (hM₂ : M₂.WellFormed)
    {base rXL rFL rOut r : Nat} (hXL : rXL < base) (hFL : rFL < base) (hO : rOut < base)
    (initR? : Option Nat) (hInit : ∀ rI, initR? = some rI → rI < base)
    (hr : base + 7 + M₁.numRegs + (7 + M₂.numRegs) ≤ r) :
    (stmtInlineLS M₁ base rFL (fun sub idxReg outReg => .ifLt idxReg rFL
        (stmtInlineLS M₂ sub rXL (fun _ i o => .ifInput i (.setConst o 1) (.setConst o 0))
          (some idxReg) outReg)
        (.setConst outReg 0)) initR? rOut).valid r 0 = true :=
  stmtInlineLS_valid hM₁ hFL hO hInit (fun idxReg _ => by
    have hIn := lsInline_evalBit_valid hM₂ (base := base + 7 + M₁.numRegs) (rVLen := rXL)
      (rIdx := base + 7 + idxReg) (rOut := base + 6) (r := r) (minB := base)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only [LSStmt.valid]; rw [hIn]
    simp only [Bool.and_true, Bool.and_eq_true, decide_eq_true_eq]; omega) (by omega)

private theorem lsInline_mapped_spec {f : Word → Word} {Mf M₂ : LSMachine}
    (hMf : Mf.WellFormed) (hr1f : 1 ≤ Mf.numRegs) {fLen : Nat → Nat} (hfl : ∀ x, (f x).length = fLen x.length)
    (hbf : ∀ n, fLen n ≤ lsRegBound Mf.spaceExp n)
    (hspecf : ∀ w i, i < fLen w.length → lsHaltsWithFrom Mf w i (OracleCircuit.lookup (f w) i))
    (hM₂ : M₂.WellFormed) {r B rXL rFL rOut base : Nat} (initR? : Option Nat) {x : Word} {rg : Nat → Nat}
    (hXL : rXL < base) (hFL : rFL < base) (hO : rOut < base)
    (hr : base + 7 + M₂.numRegs + (7 + Mf.numRegs) ≤ r) (hvr : ValidRegs B r rg) (hB2 : 2 ≤ B)
    (hB₂ : inlineLSBound M₂ (f x).length ≤ B) (hBf : inlineLSBound Mf x.length ≤ B)
    (hxl : rg rXL = x.length) (hfl_eq : rg rFL = (f x).length)
    (hInit : ∀ rI, initR? = some rI → rI < base ∧ 1 ≤ M₂.numRegs ∧ rg rI < lsRegBound M₂.spaceExp (f x).length) :
    ∃ rg', LSBigStep r B x (stmtInlineLS M₂ base rFL (fun sub idxReg outReg => .ifLt idxReg rFL
        (stmtInlineLS Mf sub rXL (fun _ i o => .ifInput i (.setConst o 1) (.setConst o 0))
          (some idxReg) outReg) (.setConst outReg 0)) initR? rOut) rg rg' ∧
      rg' rOut = (if lsIsHaltWith M₂.prog M₂.numRegs (lsRegBound M₂.spaceExp (f x).length)
          (lsRunCfg M₂.prog M₂.numRegs (lsRegBound M₂.spaceExp (f x).length) (f x)
            (encodeCfg (lsRegBound M₂.spaceExp (f x).length) M₂.numRegs 0
              (match initR? with | none => zeroRegs | some rI => reg0Init (rg rI)))
            (M₂.configCount (f x).length)) true then 1 else 0) ∧
      ∀ j < base, j ≠ rOut → rg' j = rg j := by
  have h := stmtInlineLS_spec hM₂ (base := base) (rVLen := rFL) (rOut := rOut) (r := r) (B := B)
    (x := x) (v := f x) (rg := rg)
    (vBitStmt := fun sub idxReg outReg => .ifLt idxReg rFL (stmtInlineLS Mf sub rXL
      (fun _ i o => .ifInput i (.setConst o 1) (.setConst o 0)) (some idxReg) outReg) (.setConst outReg 0))
    (initReg0? := initR?) hFL hO (by omega) hvr hB₂ hfl_eq hInit
    (fun _ _ _ hvrs hst_lt => lsInline_evalFnBit_spec hMf hr1f hfl hbf hspecf (by omega) (by omega)
      (by omega) (by omega) hvrs hB2 hBf (by rw [hst_lt rXL hXL, hxl]) (by rw [hst_lt rFL hFL, hfl_eq]))
  cases initR? <;> exact h

private theorem lsInline_comp_valid {M₁ M₂ : LSMachine} (hM₁ : M₁.WellFormed) (hM₂ : M₂.WellFormed)
    {pl : PolyLen} {base rXL rFL rOut r : Nat} (hB1 : base + 1 ≤ r) (hXL : rXL < base) (hFL : rFL < base)
    (hO : rOut < base) (initR? : Option Nat) (hInit : ∀ rI, initR? = some rI → rI < base)
    (hr : base + max pl.scratch (7 + M₁.numRegs + (7 + M₂.numRegs)) ≤ r) :
    (stmtSeqList [.setLen rXL, pl.compileStmt base rXL rFL, stmtInlineLS M₁ base rFL
        (fun sub idxReg outReg => .ifLt idxReg rFL
          (stmtInlineLS M₂ sub rXL (fun _ i o => .ifInput i (.setConst o 1) (.setConst o 0))
            (some idxReg) outReg) (.setConst outReg 0)) initR? rOut]).valid r 0 = true := by
  refine stmtSeqList_valid _ fun s hs => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · simp [LSStmt.valid]; omega
  · exact pl.compileStmt_valid (by omega) (by omega) (by omega)
  · exact lsInline_vBit_valid hM₁ hM₂ hXL hFL hO initR? hInit (by omega)

/-- Closure of `InL` under logspace many-one reductions: if `A ≤^L_m B` and `B ∈ L`, then `A ∈ L`. -/
theorem logSpaceManyOneRed_pullback_inL {A B : Word → Bool}
    (hred : LogSpaceManyOneRed A B) (hB : InL B) : InL A := by
  rcases hred with ⟨f, pl, ⟨hflen, Mf, hMf, hr1f, hbf, hspecf⟩, hiff⟩; rcases hB with ⟨MB, hMB, hLB⟩
  obtain ⟨KB, _, hKB⟩ := exists_exp_inlineLSBound MB pl; obtain ⟨Kf, _, hKf⟩ := exists_exp_inlineLSBound Mf .var
  let K := max (max KB Kf) (max pl.boundExp 1); have hK1 : 1 ≤ K := by omega
  let rTot := 4 + max pl.scratch (7 + MB.numRegs + (7 + Mf.numRegs))
  let prog : LSStmt := stmtSeqList [.setLen 0, pl.compileStmt 4 0 1, stmtInlineLS MB 4 1
    (fun sub idxReg outReg => .ifLt idxReg 1 (stmtInlineLS Mf sub 0
      (fun _ i o => .ifInput i (.setConst o 1) (.setConst o 0)) (some idxReg) outReg) (.setConst outReg 0))
    none 2]
  have hprogV : prog.valid rTot 0 = true := lsInline_comp_valid hMB hMf (by dsimp [rTot]; omega)
    (by omega) (by omega) (by omega) none (fun _ h => by cases h) (by dsimp [rTot]; omega)
  refine prog.toInL hK1 (outReg := 2) (tmpReg := 3) (by omega) (by omega) (by decide) hprogV A fun x => ?_
  let Bnd := lsRegBound K x.length; have hBnd_pos : 0 < Bnd := lsRegBound_pos K x.length
  have hx_lt : x.length < Bnd := lt_of_lt_of_le (by dsimp [lsRegBound]; rw [Nat.pow_one]; omega)
    (lsRegBound_mono hK1 x.length)
  let rg1 := updateReg rTot Bnd zeroRegs 0 x.length
  have hrg1_0 : rg1 0 = x.length := by dsimp only [rg1]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hx_lt]
  obtain ⟨rg2, hplStep, hrg2_1, hrg2_p⟩ := pl.compileStmt_spec (base := 4) (rN := 0) (rOut := 1)
    (r := rTot) (B := Bnd) (x := x) (rg := rg1) (by omega) (by omega) (by decide) (by omega)
    (by rw [hrg1_0]; exact lsRegBound_mono (by omega) x.length)
  obtain ⟨rg3, hInStep, hrg3_out, _⟩ := lsInline_mapped_spec hMf hr1f hflen hbf hspecf hMB (base := 4)
    (rXL := 0) (rFL := 1) (rOut := 2) none (by omega) (by omega) (by omega) (by dsimp [rTot]; omega)
    (hplStep.validRegs hBnd_pos (validRegs_updateReg hBnd_pos (validRegs_zeroRegs hBnd_pos) _ _))
    (le_trans (by omega) (lsRegBound_ge_add_two hK1 x.length))
    (by rw [hflen x]; exact le_trans (hKB x.length) (lsRegBound_mono (by omega) x.length))
    (le_trans (hKf x.length) (lsRegBound_mono (by omega) x.length))
    (by rw [hrg2_p 0 (by omega) (by decide), hrg1_0]) (by rw [hrg2_1, hrg1_0, hflen x]) (fun _ h => by cases h)
  refine ⟨rg3, .seq (.setLen 0 zeroRegs) (.seq hplStep hInStep), ?_⟩
  rw [hrg3_out, hiff x, encodeCfg_zero (B := lsRegBound MB.spaceExp (f x).length) (r := MB.numRegs),
    lsIsHaltWith_true_eq_of_halts (hLB (f x))]

/-- Transitivity of `LogSpaceManyOneRed`: if `A ≤^L_m B` and `B ≤^L_m C`, then `A ≤^L_m C`. -/
theorem logSpaceManyOneRed_trans {A B C : Word → Bool}
    (h1 : LogSpaceManyOneRed A B) (h2 : LogSpaceManyOneRed B C) : LogSpaceManyOneRed A C := by
  rcases h1 with ⟨f, plf, ⟨hflen, Mf, hMf, hr1f, hbf, hspecf⟩, hiff1⟩
  rcases h2 with ⟨g, plg, ⟨hglen, Mg, hMg, hr1g, hbg, hspecg⟩, hiff2⟩
  refine ⟨fun x => g (f x), plg.comp plf, ?_, fun x => (hiff1 x).trans (hiff2 (f x))⟩
  obtain ⟨Kg, _, hKg⟩ := exists_exp_inlineLSBound Mg plf; obtain ⟨Kf, _, hKf⟩ := exists_exp_inlineLSBound Mf .var
  let K := max (max Kg Kf) (max (plg.comp plf).boundExp (max plf.boundExp 1)); have hK1 : 1 ≤ K := by omega
  let rTot := 6 + max plf.scratch (7 + Mg.numRegs + (7 + Mf.numRegs))
  let prog : LSStmt := stmtSeqList [.setLen 1, plf.compileStmt 6 1 2, stmtInlineLS Mg 6 2
    (fun sub idxReg outReg => .ifLt idxReg 2 (stmtInlineLS Mf sub 1
      (fun _ i o => .ifInput i (.setConst o 1) (.setConst o 0)) (some idxReg) outReg) (.setConst outReg 0))
    (some 0) 3]
  have hprogV : prog.valid rTot 0 = true := lsInline_comp_valid hMg hMf (by dsimp [rTot]; omega)
    (by omega) (by omega) (by omega) (some 0) (fun _ h => by cases h; omega) (by dsimp [rTot]; omega)
  refine prog.toLogSpaceWitnessable hK1 (by omega) (outReg := 3) (tmpReg := 4)
    (by omega) (by omega) (by decide) hprogV (fun x => g (f x)) (plg.comp plf).eval
    (fun x => by rw [hglen (f x), hflen x, PolyLen.eval_comp])
    (fun n => Nat.le_of_lt (Nat.lt_of_lt_of_le ((plg.comp plf).eval_lt_regBound n)
      (lsRegBound_mono (by omega) n))) fun x i hi => ?_
  let Bnd := lsRegBound K x.length; have hBnd_pos : 0 < Bnd := lsRegBound_pos K x.length
  have hx_lt : x.length < Bnd := lt_of_lt_of_le (by dsimp [lsRegBound]; rw [Nat.pow_one]; omega)
    (lsRegBound_mono hK1 x.length)
  have hi_Bnd : i < Bnd := lt_of_lt_of_le hi (Nat.le_of_lt (Nat.lt_of_lt_of_le
    ((plg.comp plf).eval_lt_regBound x.length) (lsRegBound_mono (by omega) x.length)))
  let rg1 := updateReg rTot Bnd (reg0Init i) 1 x.length
  have hrg1_0 : rg1 0 = i := by dsimp only [rg1]; rw [updateReg_ne (by decide)]; rfl
  have hrg1_1 : rg1 1 = x.length := by dsimp only [rg1]; rw [updateReg_same (by omega), Nat.mod_eq_of_lt hx_lt]
  obtain ⟨rg2, hplStep, hrg2_2, hrg2_p⟩ := plf.compileStmt_spec (base := 6) (rN := 1) (rOut := 2)
    (r := rTot) (B := Bnd) (x := x) (rg := rg1) (by omega) (by omega) (by decide) (by omega)
    (by rw [hrg1_1]; exact lsRegBound_mono (by omega) x.length)
  have hrg2_0 : rg2 0 = i := by rw [hrg2_p 0 (by omega) (by decide), hrg1_0]
  have hi_plg : i < plg.eval (f x).length := by rw [hflen x, ← PolyLen.eval_comp]; exact hi
  obtain ⟨rg3, hInStep, hrg3_out, _⟩ := lsInline_mapped_spec hMf hr1f hflen hbf hspecf hMg (base := 6)
    (rXL := 1) (rFL := 2) (rOut := 3) (some 0) (by omega) (by omega) (by omega) (by dsimp [rTot]; omega)
    (hplStep.validRegs hBnd_pos (validRegs_updateReg hBnd_pos (validRegs_reg0Init (by omega) hi_Bnd) _ _))
    (le_trans (by omega) (lsRegBound_ge_add_two hK1 x.length))
    (by rw [hflen x]; exact le_trans (hKg x.length) (lsRegBound_mono (by omega) x.length))
    (le_trans (hKf x.length) (lsRegBound_mono (by omega) x.length))
    (by rw [hrg2_p 1 (by omega) (by decide), hrg1_1]) (by rw [hrg2_2, hrg1_1, hflen x])
    (fun _ h => by cases h; exact ⟨by omega, hr1g, by rw [hrg2_0]; exact Nat.lt_of_lt_of_le hi_plg (hbg (f x).length)⟩)
  refine ⟨rg3, .seq (.setLen 1 (reg0Init i)) (.seq hplStep hInStep), ?_⟩
  rw [hrg3_out]; dsimp only []
  rw [show encodeCfg (lsRegBound Mg.spaceExp (f x).length) Mg.numRegs 0 (reg0Init (rg2 0)) = i by
    rw [hrg2_0]; exact encodeCfg_reg0Init hr1g (lt_of_lt_of_le hi_plg (hbg (f x).length)),
    lsIsHaltWith_true_eq_of_halts (hspecg (f x) i hi_plg)]

end PNP.CaiSivakumarSparse
