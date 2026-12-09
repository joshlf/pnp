/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ClockedClassRefutationAndKernelCore
import PNP.ClockedPathSumTapeATMCore
import PNP.ClockedFortune79RepairCore
import PNP.AaronsonDruckerMajorityCertQMAPoly

/-!
# Clocked Fortune '79, `GJS76`, and Exact-Integer Feynman `InClockedPSPACEPoly` Repair

This module completes the clocked `InClockedPSPACEPoly` inclusions and unifies them with the
clocked Fortune '79 and Garey–Johnson–Stockmeyer '76 repairs from `PNP.ClockedFortune79RepairCore`:

1. **Re-Anchored `PP/poly ⊆ InClockedPSPACEPoly` and `BQP/qpoly ⊆ InClockedPSPACEPoly` (`Section 1`):**
   Compiles every `PPAdviceVerifier` onto `RegJob` (`PNP.ClockedPathSumTapeATMCore`) to prove
   `clocked_ppPoly_subset_pspacePoly`, and derives `clocked_bqpQPoly_subset_pspacePoly` via
   Aaronson's `aaronson_bqp_qpoly_in_pp_poly` (`doi:10.4086/toc.2005.v001a001`,
   `doi:10.1137/110856939`).
2. **Exact-Integer Feynman Compiler for `QMA/poly ⊆ InClockedPSPACEPoly` & Synthesis (`Section 2`):**
   Expands `2 ^ (h * (2 * w + 2)) * Re Tr(E_x ^ (2 * w + 2))` as an exact integer sum of `{-1, 0, +1}`
   Feynman path products via `QuantumAdviceGentlePostselCore.circuitMatrix_entry_eq_feynman` and
   `trace_pow_qma_threshold` (`doi:10.1109/ccc.2006.36`), proving `clocked_qmaPoly_subset_pspacePoly`,
   `clocked_yqpStarPoly_subset_pspacePoly`, `clocked_aaronson06_qma_qpoly_deMerlinization_theorem`,
   and the unified summary `clocked_fortune79_gjs76_pspacePoly_repair_summary`.
-/

set_option autoImplicit false

namespace PNP.ClockedFortune79AndPSPACEPolyRepair

open PNP.CKSAlternatingTMCore
open PNP.CKSAPTimeEqPSPACETheorem
open PNP.ClockedClassRefutationAndKernelCore
open PNP.ClockedPathSumTapeATMCore
open PNP.ClockedFortune79RepairCore
open PNP.FS04ProbabilisticAdviceMachineCore
open PNP.QuantumAdviceGentlePostselCore
open PNP.AaronsonBQPQPolyInPPPolyTheorem
open PNP.AaronsonDruckerMajorityCertQMAPoly
open scoped BigOperators

/-- Binary word over `{false, true}`. -/
abbrev Word := List Bool

/-! ## Section 1: Re-Anchored `PP/poly ⊆ InClockedPSPACEPoly` & `BQP/qpoly ⊆ InClockedPSPACEPoly` -/

/-- Compile a single classical gate `{X, CNOT, CCX}` shifted to register offset `off`. -/
private def compileClassicalGate (off : ℕ) {q : ℕ} : QuantumGate q → List RegOp
  | .gateX t => [.flip (off + t.val)]
  | .gateCNOT c t _ => [.cnot (off + c.val) (off + t.val)]
  | .gateCCX c₁ c₂ t _ _ => [.ccx (off + c₁.val) (off + c₂.val) (off + t.val)]
  | _ => []

/-- Compile a list of classical gates shifted to register offset `off`. -/
private def compileClassicalCircuit (off : ℕ) {q : ℕ} (G : List (QuantumGate q)) : List RegOp :=
  G.flatMap (compileClassicalGate off)
private theorem compileClassicalCircuit_length_le (off : ℕ) {q : ℕ} (G : List (QuantumGate q)) :
    (compileClassicalCircuit off G).length ≤ G.length := by
  induction G with
  | nil => simp [compileClassicalCircuit]
  | cons g rest ih =>
      cases g <;> simp [compileClassicalCircuit, compileClassicalGate] at ih ⊢ <;> omega
private theorem compileClassicalCircuit_ws (off n C R : ℕ) {q : ℕ} (hq : off + q ≤ R)
    (G : List (QuantumGate q)) :
    ∀ op ∈ compileClassicalCircuit off G, op.WellScoped n C R := by
  intro op hop
  rw [compileClassicalCircuit, List.mem_flatMap] at hop
  rcases hop with ⟨g, _, hmem⟩
  cases g with
  | gateX t =>
      simp only [compileClassicalGate, List.mem_singleton] at hmem; subst hmem
      simp only [RegOp.WellScoped]; have := t.isLt; omega
  | gateCNOT c t _ =>
      simp only [compileClassicalGate, List.mem_singleton] at hmem; subst hmem
      simp only [RegOp.WellScoped]; have := c.isLt; have := t.isLt; omega
  | gateCCX c₁ c₂ t _ _ =>
      simp only [compileClassicalGate, List.mem_singleton] at hmem; subst hmem
      simp only [RegOp.WellScoped]; have := c₁.isLt; have := c₂.isLt; have := t.isLt; omega
  | gateZ _ => simp [compileClassicalGate] at hmem
  | gateH _ => simp [compileClassicalGate] at hmem
private theorem compileClassicalCircuit_spec (xBit coinBit : ℕ → Bool) (off : ℕ) {q : ℕ} :
    ∀ (G : List (QuantumGate q)), (∀ g ∈ G, isClassicalGate g = true) → ∀ (f : Fin q → Bool) (rf : ℕ → Bool),
        (∀ i : Fin q, rf (off + i.val) = f i) →
        let rf' := evalRegProg xBit coinBit (compileClassicalCircuit off G) rf
        (∀ i : Fin q, rf' (off + i.val) = evalPermCircuit G f i) ∧
        (∀ j, j < off ∨ off + q ≤ j → rf' j = rf j)
  | [], _, f, rf, hf => ⟨hf, fun _ _ => rfl⟩
  | g :: rest, hall, f, rf, hf => by
      have hg := hall g List.mem_cons_self
      have hrest : ∀ u ∈ rest, isClassicalGate u = true := fun u hu => hall u (List.mem_cons_of_mem g hu)
      simp only [compileClassicalCircuit, List.flatMap_cons, evalRegProg_append, evalPermCircuit, List.foldl_cons]
      have hstep :
          let rf1 := evalRegProg xBit coinBit (compileClassicalGate off g) rf
          (∀ i : Fin q, rf1 (off + i.val) = evalPermBits g f i) ∧
          (∀ j, j < off ∨ off + q ≤ j → rf1 j = rf j) := by
        cases g with
        | gateX t =>
            refine ⟨fun i => ?_, fun j hj => ?_⟩
            · simp only [compileClassicalGate, evalRegProg_cons, evalRegProg_nil, evalRegOp, evalPermBits]
              by_cases hi : i = t
              · subst hi; simp [Function.update_self, hf i]
              · have hne : off + i.val ≠ off + t.val := fun h => hi (Fin.ext (by omega))
                rw [Function.update_of_ne hne, Function.update_of_ne hi, hf i]
            · simp only [compileClassicalGate, evalRegProg_cons, evalRegProg_nil, evalRegOp]
              have := t.isLt; rw [Function.update_of_ne (by omega)]
        | gateCNOT c t _ =>
            refine ⟨fun i => ?_, fun j hj => ?_⟩
            · simp only [compileClassicalGate, evalRegProg_cons, evalRegProg_nil, evalRegOp, evalPermBits]
              by_cases hi : i = t
              · subst hi; simp [Function.update_self, hf i, hf c]
              · have hne : off + i.val ≠ off + t.val := fun h => hi (Fin.ext (by omega))
                rw [Function.update_of_ne hne, Function.update_of_ne hi, hf i]
            · simp only [compileClassicalGate, evalRegProg_cons, evalRegProg_nil, evalRegOp]
              have := t.isLt; rw [Function.update_of_ne (by omega)]
        | gateCCX c₁ c₂ t _ _ =>
            refine ⟨fun i => ?_, fun j hj => ?_⟩
            · simp only [compileClassicalGate, evalRegProg_cons, evalRegProg_nil, evalRegOp, evalPermBits]
              by_cases hi : i = t
              · subst hi; simp [Function.update_self, hf i, hf c₁, hf c₂]
              · have hne : off + i.val ≠ off + t.val := fun h => hi (Fin.ext (by omega))
                rw [Function.update_of_ne hne, Function.update_of_ne hi, hf i]
            · simp only [compileClassicalGate, evalRegProg_cons, evalRegProg_nil, evalRegOp]
              have := t.isLt; rw [Function.update_of_ne (by omega)]
        | gateZ _ => simp [isClassicalGate] at hg
        | gateH _ => simp [isClassicalGate] at hg
      have ih := compileClassicalCircuit_spec xBit coinBit off rest hrest (evalPermBits g f)
        (evalRegProg xBit coinBit (compileClassicalGate off g) rf) hstep.1
      exact ⟨ih.1, fun j hj => (ih.2 j hj).trans (hstep.2 j hj)⟩

/-- Compile a `PPAdviceVerifier L` at input length `n` into a `RegJob`. -/
private def ppRegJob {L : Word → Bool} (V : PPAdviceVerifier L) (n : ℕ) : RegJob :=
  let mAdv := V.advLen n
  let C := V.coinBits n
  let W := V.workBits n
  let Q := n + mAdv + C + W
  { numCoins := C
    accWidth := C + 2
    initAcc := natToBitsLE (C + 2) (2 ^ C - 1)
    regWidth := Q + 2
    prog := [.flip 0] ++
      loadRangeInput 2 n ++
      loadConstWord (2 + n) (V.advice n) ++
      loadRangeCoin 0 (2 + n + mAdv) C ++
      compileClassicalCircuit 2 (V.circuit n) ++
      [.flip 1, .cnot (2 + (V.outWire n).val) 1] }
private theorem ppRegJob_wellFormed {L : Word → Bool} (V : PPAdviceVerifier L) (n : ℕ) :
    (ppRegJob V n).WellFormed n := by
  have hlt : 2 ^ V.coinBits n - 1 < 2 ^ (V.coinBits n + 1) := by
    rw [Nat.pow_succ']; have := Nat.one_le_two_pow (n := V.coinBits n); omega
  have hlt2 : 2 ^ V.coinBits n - 1 < 2 ^ (V.coinBits n + 2) := by
    rw [show V.coinBits n + 2 = (V.coinBits n + 1) + 1 by omega, Nat.pow_succ']; omega
  unfold RegJob.WellFormed
  dsimp only [ppRegJob]
  refine ⟨rfl, natToBitsLE_length _ _, by rw [bitsToNatLE_natToBitsLE _ _ hlt2]; exact hlt,
    by omega, fun op hop => ?_⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with (((((rfl | h) | h) | h) | h) | (rfl | rfl))
  · simp [RegOp.WellScoped]
  · simp only [loadRangeInput, List.mem_map, List.mem_range] at h
    rcases h with ⟨i, hi, rfl⟩; simp only [RegOp.WellScoped]; omega
  · simp only [loadConstWord, List.mem_flatMap, List.mem_range] at h
    rcases h with ⟨i, hi, hmem⟩
    rw [V.advice_len n] at hi
    split_ifs at hmem with hb
    · simp only [List.mem_singleton] at hmem; subst hmem; simp only [RegOp.WellScoped]; omega
    · simp at hmem
  · simp only [loadRangeCoin, List.mem_map, List.mem_range] at h
    rcases h with ⟨i, hi, rfl⟩; simp only [RegOp.WellScoped]; omega
  · exact compileClassicalCircuit_ws 2 n (V.coinBits n) _ (by omega) (V.circuit n) op h
  · simp [RegOp.WellScoped]
  · simp only [RegOp.WellScoped]; have := (V.outWire n).isLt; omega

/-- **Clocked `PP/poly ⊆ InClockedPSPACEPoly` (`clocked_ppPoly_subset_pspacePoly`):**
Every `PPAdviceVerifier L` compiles to the uniform deterministic `pathSumTapeATM` via `ppRegJob`,
deciding `L` in polynomial work space with polynomial classical advice. -/
theorem clocked_ppPoly_subset_pspacePoly {L : Word → Bool} (hL : InPPPoly L) :
    InClockedPSPACEPoly L := by
  rcases hL with ⟨V⟩
  have hC_pb : PolyBounded V.coinBits := pb_mono V.coin_poly (pb_of_mul_pow V.cGate V.dGate)
  have hA_pb : PolyBounded V.advLen := pb_mono V.adv_poly (pb_of_mul_pow V.cAdv V.dAdv)
  have hW_pb : PolyBounded V.workBits := pb_mono V.work_poly (pb_of_mul_pow V.cGate V.dGate)
  have hG_pb : PolyBounded (fun n => (V.circuit n).length) := pb_mono V.circuit_poly (pb_of_mul_pow V.cGate V.dGate)
  have hR_pb : PolyBounded (fun n => (ppRegJob V n).regWidth) :=
    pb_add (pb_add (pb_add (pb_add pb_id hA_pb) hC_pb) hW_pb) (pb_const 2)
  have hP_pb : PolyBounded (fun n => (ppRegJob V n).prog.length) := by
    refine pb_mono (fun n => ?_)
      (pb_add (pb_add (pb_add (pb_add pb_id hA_pb) hC_pb) hG_pb) (pb_const 3))
    have hlc := loadConstWord_length_le (2 + n) (V.advice n)
    have hcc := compileClassicalCircuit_length_le 2 (V.circuit n)
    rw [V.advice_len n] at hlc
    simp only [ppRegJob, List.length_append, List.length_cons, List.length_nil,
      loadRangeInput, loadRangeCoin, List.length_map, List.length_range]
    omega
  refine evalRegJob_inClockedPSPACEPoly (ppRegJob V) (ppRegJob_wellFormed V)
    (pb_regJob_encode (ppRegJob_wellFormed V) hC_pb hR_pb hP_pb)
    (pb_regJob_space (ppRegJob_wellFormed V) hC_pb hR_pb) fun x => ?_
  let n := x.length
  let C := V.coinBits n
  have hwf := ppRegJob_wellFormed V n
  have hno := evalRegJob_no_overflow x hwf
  have hsum_eq : sumPathTerms (ppRegJob V n) x 0 (2 ^ C) = 2 * (Finset.univ.filter fun r : Fin (2 ^ C) =>
        let inp : Fin (n + V.advLen n + C + V.workBits n) → Bool := fun i =>
          ppInputBits x (V.advice n) C (V.workBits n) r ⟨i.val, by rw [V.advice_len]; exact i.isLt⟩
        evalPermCircuit (V.circuit n) inp (V.outWire n) = true).card := by
    rw [sumPathTerms_eq_fin_sum]
    have hterm : ∀ r : Fin (2 ^ C),
        let finReg := evalRegProg (fun j => x.getD j false) (fun j => (0 + r.val).testBit j)
          (ppRegJob V n).prog (fun _ => false)
        pathTerm (finReg 0) (finReg 1) = if evalPermCircuit (V.circuit n) (fun i =>
            ppInputBits x (V.advice n) C (V.workBits n) r
              ⟨i.val, by rw [V.advice_len]; exact i.isLt⟩) (V.outWire n) = true then 2 else 0 := by
      intro r
      let xBit : ℕ → Bool := fun j => x.getD j false
      let cBit : ℕ → Bool := fun j => (0 + r.val).testBit j
      let r1 := evalRegProg xBit cBit ([.flip 0] ++ loadRangeInput 2 n ++
        loadConstWord (2 + n) (V.advice n) ++ loadRangeCoin 0 (2 + n + V.advLen n) C) (fun _ => false)
      have hr1_0 : r1 0 = true := by
        dsimp only [r1]
        rw [evalRegProg_append, loadRangeCoin_spec, evalRegProg_append, loadConstWord_spec,
          evalRegProg_append, loadRangeInput_spec]
        simp [evalRegOp]
      have hr1_1 : r1 1 = false := by
        dsimp only [r1]
        rw [evalRegProg_append, loadRangeCoin_spec, evalRegProg_append, loadConstWord_spec,
          evalRegProg_append, loadRangeInput_spec]
        simp only [show ¬ (2 + n + V.advLen n ≤ 1 ∧ 1 < 2 + n + V.advLen n + C) by omega,
          show ¬ (2 + n ≤ 1 ∧ 1 < 2 + n + (V.advice n).length) by omega,
          show ¬ (2 ≤ 1 ∧ 1 < 2 + n) by omega, ↓reduceIte, evalRegProg_cons, evalRegProg_nil,
          evalRegOp, Function.update_of_ne (by decide : (1 : ℕ) ≠ 0)]
      have hr1_inp : ∀ i : Fin (n + V.advLen n + C + V.workBits n),
          r1 (2 + i.val) = ppInputBits x (V.advice n) C (V.workBits n) r
            ⟨i.val, by rw [V.advice_len]; exact i.isLt⟩ := by
        intro i
        dsimp only [r1]
        rw [evalRegProg_append, loadRangeCoin_spec, evalRegProg_append, loadConstWord_spec,
          evalRegProg_append, loadRangeInput_spec]
        simp only [evalRegProg_cons, evalRegProg_nil, evalRegOp, V.advice_len n,
          Function.update_of_ne (by omega : 2 + i.val ≠ 0), ppInputBits, n]
        by_cases h1 : i.val < x.length
        · have ha : ¬ (2 + x.length + V.advLen x.length ≤ 2 + i.val ∧
              2 + i.val < 2 + x.length + V.advLen x.length + C) := by omega
          have hb : ¬ (2 + x.length ≤ 2 + i.val ∧ 2 + i.val < 2 + x.length + V.advLen x.length) := by omega
          have hc : 2 ≤ 2 + i.val ∧ 2 + i.val < 2 + x.length := by omega
          simp only [ha, hb, hc, h1, ↓reduceIte, ↓reduceDIte, Nat.add_sub_cancel_left]
          simp [xBit, List.getD_eq_getElem?_getD, h1]
        · by_cases h2 : i.val < x.length + V.advLen x.length
          · have ha : ¬ (2 + x.length + V.advLen x.length ≤ 2 + i.val ∧
                2 + i.val < 2 + x.length + V.advLen x.length + C) := by omega
            have hb : 2 + x.length ≤ 2 + i.val ∧ 2 + i.val < 2 + x.length + V.advLen x.length := by omega
            have hc : ¬ (2 ≤ 2 + i.val ∧ 2 + i.val < 2 + x.length) := by omega
            have hlt_a : i.val - x.length < (V.advice x.length).length := by rw [V.advice_len]; omega
            simp only [ha, hb, hc, h1, h2, ↓reduceIte, ↓reduceDIte, Bool.false_xor,
              show 2 + i.val - (2 + x.length) = i.val - x.length by omega]
            simp [List.getD_eq_getElem?_getD, hlt_a]
          · by_cases h3 : i.val < x.length + V.advLen x.length + C
            · have ha : 2 + x.length + V.advLen x.length ≤ 2 + i.val ∧
                  2 + i.val < 2 + x.length + V.advLen x.length + C := by omega
              simp only [ha, h1, h2, h3, ↓reduceIte, ↓reduceDIte, Nat.zero_add, cBit,
                show 2 + i.val - (2 + x.length + V.advLen x.length) =
                  i.val - (x.length + V.advLen x.length) by omega]
              rfl
            · have ha : ¬ (2 + x.length + V.advLen x.length ≤ 2 + i.val ∧
                  2 + i.val < 2 + x.length + V.advLen x.length + C) := by omega
              have hb : ¬ (2 + x.length ≤ 2 + i.val ∧ 2 + i.val < 2 + x.length + V.advLen x.length) := by omega
              have hc : ¬ (2 ≤ 2 + i.val ∧ 2 + i.val < 2 + x.length) := by omega
              simp only [ha, hb, hc, h1, h2, h3, ↓reduceIte, ↓reduceDIte]
      have hcirc := compileClassicalCircuit_spec xBit cBit 2 (V.circuit n) (V.classical n)
        (fun i => ppInputBits x (V.advice n) C (V.workBits n) r
          ⟨i.val, by rw [V.advice_len]; exact i.isLt⟩) r1 hr1_inp
      let r2 := evalRegProg xBit cBit (compileClassicalCircuit 2 (V.circuit n)) r1
      have hfin_eq : evalRegProg xBit cBit (ppRegJob V n).prog (fun _ => false) =
          evalRegProg xBit cBit [.flip 1, .cnot (2 + (V.outWire n).val) 1] r2 := by
        simp only [ppRegJob, r2, r1, C, evalRegProg_append]
      have h0 : evalRegProg xBit cBit (ppRegJob V n).prog (fun _ => false) 0 = true := by
        rw [hfin_eq]; simp only [evalRegProg_cons, evalRegProg_nil, evalRegOp]
        rw [Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
        dsimp only [r2]
        rw [hcirc.2 0 (Or.inl (by decide)), hr1_0]
      have h1 : evalRegProg xBit cBit (ppRegJob V n).prog (fun _ => false) 1 =
          !(evalPermCircuit (V.circuit n) (fun i =>
            ppInputBits x (V.advice n) C (V.workBits n) r
              ⟨i.val, by rw [V.advice_len]; exact i.isLt⟩) (V.outWire n)) := by
        rw [hfin_eq]; simp only [evalRegProg_cons, evalRegProg_nil, evalRegOp]
        rw [Function.update_self, Function.update_self,
          Function.update_of_ne (by omega : 2 + (V.outWire n).val ≠ 1)]
        dsimp only [r2]
        rw [hcirc.2 1 (Or.inl (by decide)), hr1_1, hcirc.1 (V.outWire n)]
        cases evalPermCircuit (V.circuit n) _ (V.outWire n) <;> rfl
      dsimp only
      rw [h0, h1]
      cases evalPermCircuit (V.circuit n) _ (V.outWire n) <;> rfl
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, smul_eq_mul, mul_comm]
  have hinit_val : bitsToNatLE (ppRegJob V n).initAcc = 2 ^ C - 1 := by
    have hlt2 : 2 ^ C - 1 < 2 ^ (C + 2) := by
      rw [show C + 2 = (C + 1) + 1 by omega, Nat.pow_succ', Nat.pow_succ']
      have := Nat.one_le_two_pow (n := C); omega
    exact bitsToNatLE_natToBitsLE (C + 2) (2 ^ C - 1) hlt2
  have hdec := V.decides x
  dsimp only at hdec
  apply Bool.eq_iff_iff.mpr
  rw [hno.2, hinit_val]
  have hnumC : (ppRegJob V n).numCoins = C := rfl
  rw [hnumC, hsum_eq]
  have h2C : 1 ≤ 2 ^ C := Nat.one_le_two_pow
  have hpow1 : 2 ^ (C + 1) = 2 * 2 ^ C := by rw [Nat.pow_succ']
  cases hLx : L x with
  | true =>
      have hgt := hdec.1 hLx
      simp only [iff_true]
      dsimp only [C, n] at hpow1 h2C ⊢
      omega
  | false =>
      have hle := hdec.2 hLx
      simp only [Bool.false_eq_true, iff_false, not_le]
      dsimp only [C, n] at hpow1 h2C ⊢
      omega

/-- **Clocked `BQP/qpoly ⊆ InClockedPSPACEPoly` (`clocked_bqpQPoly_subset_pspacePoly`):**
Composes Aaronson's `BQP/qpoly ⊆ PP/poly` (`aaronson_bqp_qpoly_in_pp_poly`,
`doi:10.4086/toc.2005.v001a001`) with `clocked_ppPoly_subset_pspacePoly`. -/
theorem clocked_bqpQPoly_subset_pspacePoly {L : Word → Bool} (hL : InBQPQPoly L) :
    InClockedPSPACEPoly L :=
  clocked_ppPoly_subset_pspacePoly (aaronson_bqp_qpoly_in_pp_poly hL)

/-! ## Section 2: Exact-Integer Feynman Compiler for `QMA/poly ⊆ InClockedPSPACEPoly` & Synthesis -/

/-- Initial basis state after preparing `x ++ adv` onto the low wires of `|u⟩|0^{aTot}⟩`. -/
private def qmaInitSt (x adv : Word) (w anc : ℕ) (u : Fin (2 ^ w)) :
    Fin (2 ^ (w + (x.length + adv.length + anc))) :=
  bitsEquiv _ (evalPermCircuit (wordPrepareGatesAux 0 (x ++ adv))
    ((bitsEquiv _).symm (finPowAddEquiv w (x.length + adv.length + anc) (u, 0))))

private theorem qmaInitSt_testBit (x adv : Word) (w anc : ℕ) (u : Fin (2 ^ w)) {j : ℕ}
    (hj : j < w + (x.length + adv.length + anc)) :
    (qmaInitSt x adv w anc u).val.testBit j =
      if j < x.length then x.getD j false
      else if j < x.length + adv.length then adv.getD (j - x.length) false
      else if j < x.length + adv.length + anc then false
      else u.val.testBit (j - (x.length + adv.length + anc)) := by
  let aTot := x.length + adv.length + anc
  have hlen : 0 + (x ++ adv).length ≤ w + aTot := by simp [aTot]; omega
  have hbit : (qmaInitSt x adv w anc u).val.testBit j =
      ((bitsEquiv (w + aTot)).symm (qmaInitSt x adv w anc u)) ⟨j, hj⟩ := rfl
  rw [hbit, qmaInitSt, Equiv.symm_apply_apply,
    evalPermCircuit_wordPrepareGatesAux 0 (x ++ adv) hlen _ ⟨j, hj⟩]
  have hbase : ((bitsEquiv (w + aTot)).symm (finPowAddEquiv w aTot (u, 0))) ⟨j, hj⟩ =
      if j < aTot then false else u.val.testBit (j - aTot) := by
    change (finPowAddEquiv w aTot (u, 0)).val.testBit j = _; simp [finPowAddEquiv_testBit]
  rw [hbase]
  by_cases h1 : j < x.length
  · have ha : 0 ≤ j ∧ j < 0 + (x ++ adv).length := by simp; omega
    have hb : j < aTot := by omega
    simp only [h1, ha, hb, and_self, ↓reduceDIte, ↓reduceIte, Bool.false_xor, Nat.sub_zero,
      List.getElem_append_left h1, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, Option.getD_some]
  · by_cases h2 : j < x.length + adv.length
    · have ha : 0 ≤ j ∧ j < 0 + (x ++ adv).length := by simp; omega
      have hb : j < aTot := by omega
      have hsub : j - x.length < adv.length := by omega
      simp only [h1, h2, ha, hb, and_self, ↓reduceDIte, ↓reduceIte, Bool.false_xor, Nat.sub_zero,
        List.getElem_append_right (Nat.le_of_not_lt h1), List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hsub, Option.getD_some]
    · by_cases h3 : j < aTot
      · simp [h1, h2, h3, aTot]
      · simp [h1, h2, h3, aTot]

/-- Exact integer Feynman pair product `p₁.1 * p₂.1` when paths agree on `p₁.2 = p₂.2` with output bit `1`. -/
private def feynPairTerm {q : ℕ} (C : List (QuantumGate q)) (outIdx : ℕ)
    (s₁ s₂ : Fin (2 ^ q)) (r₁ r₂ : Fin (2 ^ hadamardCount C)) : ℤ :=
  let p₁ := evalCircuitPath C 1 s₁ (bitsOfFin (hadamardCount C) r₁)
  let p₂ := evalCircuitPath C 1 s₂ (bitsOfFin (hadamardCount C) r₂)
  if p₁.2 = p₂.2 ∧ p₁.2.val.testBit outIdx then p₁.1 * p₂.1 else 0

private theorem circuitMatrix_star_eq_self {q : ℕ} (C : List (QuantumGate q)) (y x : Fin (2 ^ q)) :
    star (circuitMatrix C y x) = circuitMatrix C y x := by
  rw [circuitMatrix_entry_eq_feynman, star_mul', star_pow, star_sum, Complex.star_def, Complex.conj_ofReal]
  congr 1; refine Finset.sum_congr rfl fun r _ => ?_
  dsimp only; split_ifs <;> simp

private theorem circuitOp_entry_eq_feynman_pair (x adv : Word) (w anc outIdx : ℕ)
    (C : List (QuantumGate (w + (x.length + adv.length + anc)))) (u' u : Fin (2 ^ w)) :
    circuitOp (wordPrepareGatesAux 0 (x ++ adv) ++ C)
        (singleBitMask (w + (x.length + adv.length + anc)) outIdx) u' u =
      ((1 / 2 : ℝ) : ℂ) ^ hadamardCount C *
        ∑ p : Fin (2 ^ hadamardCount C) × Fin (2 ^ hadamardCount C),
          (feynPairTerm C outIdx (qmaInitSt x adv w anc u') (qmaInitSt x adv w anc u) p.1 p.2 : ℂ) := by
  let aTot := x.length + adv.length + anc
  let q := w + aTot
  let W := wordPrepareGatesAux (q := q) 0 (x ++ adv)
  let h := hadamardCount C
  have hcol : ∀ (z : Fin (2 ^ q)) (v : Fin (2 ^ w)),
      (circuitMatrix (W ++ C) * ancillaZeroLift w aTot) z v =
        circuitMatrix C z (qmaInitSt x adv w anc v) := fun z v => by
    rw [Matrix.mul_apply, Finset.sum_eq_single (finPowAddEquiv w aTot (v, 0))]
    · simp only [ancillaZeroLift, ↓reduceIte, mul_one, circuitMatrix_append, Matrix.mul_apply]
      rw [Finset.sum_eq_single (qmaInitSt x adv w anc v)]
      · rw [circuitMatrix_classical W (wordPrepareGatesAux_classical 0 (x ++ adv))]
        change circuitMatrix C z (qmaInitSt x adv w anc v) *
          (if qmaInitSt x adv w anc v = qmaInitSt x adv w anc v then 1 else 0) = _
        simp
      · intro k _ hk
        rw [circuitMatrix_classical W (wordPrepareGatesAux_classical 0 (x ++ adv))]
        change circuitMatrix C z k * (if qmaInitSt x adv w anc v = k then 1 else 0) = 0
        simp [Ne.symm hk]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · intro k _ hk; simp [ancillaZeroLift, Ne.symm hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hEntry : circuitOp (W ++ C) (singleBitMask q outIdx) u' u =
      ∑ z : Fin (2 ^ q), (if z.val.testBit outIdx then (1 : ℂ) else 0) *
        circuitMatrix C z (qmaInitSt x adv w anc u') * circuitMatrix C z (qmaInitSt x adv w anc u) := by
    let V := circuitMatrix (W ++ C) * ancillaZeroLift w aTot
    let D : Matrix (Fin (2 ^ q)) (Fin (2 ^ q)) ℂ :=
      Matrix.diagonal fun z => if singleBitMask q outIdx z then (1 : ℂ) else 0
    have hV : circuitOp (W ++ C) (singleBitMask q outIdx) = V.conjTranspose * D * V := by
      dsimp only [circuitOp, V, D]; rw [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hV, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single z]
    · simp only [D, V, Matrix.diagonal_apply_eq, Matrix.conjTranspose_apply, singleBitMask, hcol,
        circuitMatrix_star_eq_self]
      rw [mul_comm (circuitMatrix C z (qmaInitSt x adv w anc u'))]; rfl
    · intro k _ hk; simp [D, hk]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  rw [hEntry]
  let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  have hc2 : c ^ h * c ^ h = ((1 / 2 : ℝ) : ℂ) ^ h := by
    rw [← mul_pow]; congr 1
    have hr : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    dsimp only [c]; exact_mod_cast hr
  have hexp : ∀ z : Fin (2 ^ q),
      (if z.val.testBit outIdx then (1 : ℂ) else 0) *
        circuitMatrix C z (qmaInitSt x adv w anc u') * circuitMatrix C z (qmaInitSt x adv w anc u) =
      ((1 / 2 : ℝ) : ℂ) ^ h * ∑ p : Fin (2 ^ h) × Fin (2 ^ h),
        let p₁ := evalCircuitPath C 1 (qmaInitSt x adv w anc u') (bitsOfFin h p.1)
        let p₂ := evalCircuitPath C 1 (qmaInitSt x adv w anc u) (bitsOfFin h p.2)
        if p₁.2 = z ∧ p₂.2 = z ∧ z.val.testBit outIdx then ((p₁.1 * p₂.1 : ℤ) : ℂ) else 0 := by
    intro z
    rw [circuitMatrix_entry_eq_feynman, circuitMatrix_entry_eq_feynman]
    have h1 : (if z.val.testBit outIdx then (1 : ℂ) else 0) *
        (c ^ h * ∑ r₁ : Fin (2 ^ h),
          let p₁ := evalCircuitPath C 1 (qmaInitSt x adv w anc u') (bitsOfFin h r₁)
          if p₁.2 = z then (p₁.1 : ℂ) else 0) *
        (c ^ h * ∑ r₂ : Fin (2 ^ h),
          let p₂ := evalCircuitPath C 1 (qmaInitSt x adv w anc u) (bitsOfFin h r₂)
          if p₂.2 = z then (p₂.1 : ℂ) else 0) =
        ((1 / 2 : ℝ) : ℂ) ^ h *
          ∑ r₁ : Fin (2 ^ h), ∑ r₂ : Fin (2 ^ h),
            (if z.val.testBit outIdx then (1 : ℂ) else 0) *
              (let p₁ := evalCircuitPath C 1 (qmaInitSt x adv w anc u') (bitsOfFin h r₁)
               if p₁.2 = z then (p₁.1 : ℂ) else 0) *
              (let p₂ := evalCircuitPath C 1 (qmaInitSt x adv w anc u) (bitsOfFin h r₂)
               if p₂.2 = z then (p₂.1 : ℂ) else 0) := by
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [← hc2]; ring
    rw [h1, Fintype.sum_prod_type]; congr 1
    refine Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => ?_
    dsimp only; split_ifs <;> simp_all
  simp_rw [hexp, ← Finset.mul_sum]
  rw [Finset.sum_comm]; congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_eq_single (evalCircuitPath C 1 (qmaInitSt x adv w anc u') (bitsOfFin h p.1)).2]
  · dsimp only [feynPairTerm]
    set p₁ := evalCircuitPath C 1 (qmaInitSt x adv w anc u') (bitsOfFin h p.1)
    set p₂ := evalCircuitPath C 1 (qmaInitSt x adv w anc u) (bitsOfFin h p.2)
    by_cases heq : p₁.2 = p₂.2
    · simp [heq]
    · simp [heq, Ne.symm heq]
  · intro z _ hz; simp [hz.symm]
  · intro hm; exact absurd (Finset.mem_univ _) hm

private def cycNext (K : ℕ) (hK : 0 < K) (t : Fin K) : Fin K := ⟨(t.val + 1) % K, Nat.mod_lt _ hK⟩

private theorem matrix_pow_succ_apply {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    ∀ (k : ℕ) (a b : Fin d), (M ^ (k + 1)) a b =
      ∑ v : Fin k → Fin d,
        M a (if h : 0 < k then v ⟨0, h⟩ else b) *
        ∏ i : Fin k, M (v i) (if h : i.val + 1 < k then v ⟨i.val + 1, h⟩ else b)
  | 0, a, b => by simp
  | k + 1, a, b => by
      rw [pow_succ', Matrix.mul_apply]
      simp_rw [matrix_pow_succ_apply M k _ b, Finset.mul_sum]
      rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 1) => Fin d)).symm]
      refine Finset.sum_congr rfl fun v _ => ?_
      change M a (v 0) * (M (v 0) (if h : 0 < k then v (Fin.succ ⟨0, h⟩) else b) *
          ∏ i : Fin k, M (v i.succ) (if h : i.val + 1 < k then v (Fin.succ ⟨i.val + 1, h⟩) else b)) = _
      rw [Fin.prod_univ_succ]
      simp only [Nat.zero_lt_succ, ↓reduceDIte, Fin.val_zero, zero_add, Fin.val_succ, Nat.add_lt_add_iff_right]
      have h0 : (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)) = 0 := rfl
      rw [h0]; congr 1; congr 1
      by_cases hk : 0 < k
      · simp [hk]
      · simp [hk]

private theorem matrix_pow_trace_eq_sum {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) (k : ℕ) :
    (M ^ (k + 1)).trace = ∑ u : Fin (k + 1) → Fin d,
      ∏ t : Fin (k + 1), M (u t) (u (cycNext (k + 1) (Nat.succ_pos k) t)) := by
  simp only [Matrix.trace, Matrix.diag, matrix_pow_succ_apply]
  rw [← Fintype.sum_prod_type', ← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 1) => Fin d)).symm]
  refine Finset.sum_congr rfl fun u _ => ?_
  have heq0 : (Fin.consEquiv (fun _ : Fin (k + 1) => Fin d)).symm u = (u 0, fun i => u i.succ) := rfl
  rw [heq0, Fin.prod_univ_succ]; congr 1
  · congr 1; ext; dsimp only [cycNext, Fin.val_zero, zero_add]
    by_cases hk : 0 < k
    · simp [hk, Nat.mod_eq_of_lt (by omega : 1 < k + 1)]
    · have hk0 : k = 0 := by omega
      subst hk0; simp
  · refine Finset.prod_congr rfl fun i _ => ?_
    congr 1; ext; dsimp only [cycNext, Fin.val_succ]
    by_cases hi : i.val + 1 < k
    · simp [hi, Nat.mod_eq_of_lt (by omega : i.val + 1 + 1 < k + 1)]
    · have htop : i.val + 1 + 1 = k + 1 := by omega
      simp [hi, htop]

/-- Exact integer Feynman trace sum `2 ^ (h * (2 * w + 2)) * Re Tr(E_x ^ (2 * w + 2))`. -/
private def qmaIntTraceSum {L : Word → Bool} (V : QMAPolyVerifier L) (x : Word) : ℤ :=
  let n := x.length; let w := V.witnessQubits n; let adv := V.advice n
  let anc := V.ancillaQubits n; let C := V.circuit n; let h := hadamardCount C
  let K := 2 * w + 2
  ∑ u : Fin K → Fin (2 ^ w), ∑ p : Fin K → Fin (2 ^ h) × Fin (2 ^ h),
    ∏ t : Fin K, feynPairTerm C (n + adv.length)
      (qmaInitSt x adv w anc (u t)) (qmaInitSt x adv w anc (u (cycNext K (by omega) t)))
      (p t).1 (p t).2

private theorem qma_trace_pow_eq_int_feynman {L : Word → Bool} (V : QMAPolyVerifier L) (x : Word) :
    let n := x.length; let w := V.witnessQubits n; let adv := V.advice n; let anc := V.ancillaQubits n
    let C := V.circuit n; let K := 2 * w + 2
    let E := circuitOp (wordPrepareGatesAux 0 (x ++ adv) ++ C)
      (singleBitMask (w + (n + adv.length + anc)) (n + adv.length))
    (E ^ K).trace.re = (1 / 2 : ℝ) ^ (hadamardCount C * K) * (qmaIntTraceSum V x : ℝ) := by
  intro n w adv anc C K E
  have htr : (E ^ K).trace = ((1 / 2 : ℝ) : ℂ) ^ (hadamardCount C * K) * (qmaIntTraceSum V x : ℂ) := by
    have hK : K = (2 * w + 1) + 1 := by omega
    rw [hK, matrix_pow_trace_eq_sum]
    have hE_f : ∀ t : Fin ((2 * w + 1) + 1), ∀ u : Fin ((2 * w + 1) + 1) → Fin (2 ^ w),
        E (u t) (u (cycNext ((2 * w + 1) + 1) (Nat.succ_pos _) t)) =
          ((1 / 2 : ℝ) : ℂ) ^ hadamardCount C *
            ∑ p : Fin (2 ^ hadamardCount C) × Fin (2 ^ hadamardCount C),
              (feynPairTerm C (n + adv.length)
                (qmaInitSt x adv w anc (u t))
                (qmaInitSt x adv w anc (u (cycNext ((2 * w + 1) + 1) (Nat.succ_pos _) t)))
                p.1 p.2 : ℂ) := fun t u =>
      circuitOp_entry_eq_feynman_pair x adv w anc (n + adv.length) C _ _
    simp_rw [hE_f, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul, ← Finset.mul_sum, ← hK]
    congr 1; simp only [qmaIntTraceSum, Int.cast_sum, Int.cast_prod]
    refine Finset.sum_congr rfl fun u _ => Fintype.prod_sum _
  rw [htr, show ((1 / 2 : ℝ) : ℂ) ^ (hadamardCount C * K) * (qmaIntTraceSum V x : ℂ) =
      (((1 / 2 : ℝ) ^ (hadamardCount C * K) * (qmaIntTraceSum V x : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    Complex.ofReal_re]

/-- Packing `(u, p)` across all `K` matrix-power slices into a single coin integer `< 2 ^ (K * (w + 2 * h))`. -/
private def qmaCoinEquiv (w h K : ℕ) (hw : 1 ≤ w) :
    ((Fin K → Fin (2 ^ w)) × (Fin K → Fin (2 ^ h) × Fin (2 ^ h))) ≃ Fin (2 ^ (K * (w + 2 * h))) where
  toFun up := bitsEquiv (K * (w + 2 * h)) fun idx =>
    let s := w + 2 * h
    have hs : 0 < s := by omega
    let t : Fin K := ⟨idx.val / s, Nat.div_lt_of_lt_mul
      (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm K (w + 2 * h)))⟩
    let rem := idx.val % s
    if rem < w then (up.1 t).val.testBit rem
    else if rem < w + h then (up.2 t).1.val.testBit (rem - w)
    else (up.2 t).2.val.testBit (rem - (w + h))
  invFun r :=
    (fun t => bitsEquiv w fun j => r.val.testBit (t.val * (w + 2 * h) + j.val),
     fun t => (bitsEquiv h fun j => r.val.testBit (t.val * (w + 2 * h) + w + j.val),
               bitsEquiv h fun j => r.val.testBit (t.val * (w + 2 * h) + w + h + j.val)))
  left_inv up := by
    have hs : 0 < w + 2 * h := by omega
    have hmul_lt : ∀ (t : Fin K) (r : ℕ), r < w + 2 * h → t.val * (w + 2 * h) + r < K * (w + 2 * h) :=
      fun t r hr => by
        have h1 : (t.val + 1) * (w + 2 * h) ≤ K * (w + 2 * h) := Nat.mul_le_mul_right _ t.isLt
        rw [Nat.add_mul, one_mul] at h1; omega
    have hdiv_eq : ∀ (t r : ℕ), r < w + 2 * h → (t * (w + 2 * h) + r) / (w + 2 * h) = t := fun t r hr => by
      rw [Nat.mul_comm t (w + 2 * h), Nat.mul_add_div hs, Nat.div_eq_of_lt hr, add_zero]
    have hmod_eq : ∀ (t r : ℕ), r < w + 2 * h → (t * (w + 2 * h) + r) % (w + 2 * h) = r := fun t r hr => by
      rw [Nat.mul_comm t (w + 2 * h), Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    apply Prod.ext <;> funext t
    · apply Fin.ext; apply Nat.eq_of_testBit_eq; intro j
      dsimp only [bitsEquiv, Equiv.coe_fn_mk]; rw [bitsVal_testBit]
      by_cases hj : j < w
      · have hidx := hmul_lt t j (by omega)
        simp only [hj, ↓reduceDIte, bitsVal_testBit, hidx, hdiv_eq t.val j (by omega),
          hmod_eq t.val j (by omega), ↓reduceIte]
      · simp only [hj, ↓reduceDIte]
        exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (up.1 t).isLt
          (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hj)))).symm
    · apply Prod.ext
      · apply Fin.ext; apply Nat.eq_of_testBit_eq; intro j
        dsimp only [bitsEquiv, Equiv.coe_fn_mk]; rw [bitsVal_testBit]
        by_cases hj : j < h
        · have hidx : t.val * (w + 2 * h) + (w + j) < K * (w + 2 * h) := hmul_lt t (w + j) (by omega)
          simp only [hj, ↓reduceDIte, bitsVal_testBit, Nat.add_assoc, hidx,
            hdiv_eq t.val (w + j) (by omega), hmod_eq t.val (w + j) (by omega),
            show ¬ (w + j < w) by omega, show w + j < w + h by omega, ↓reduceIte, Nat.add_sub_cancel_left]
        · simp only [hj, ↓reduceDIte]
          exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (up.2 t).1.isLt
            (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hj)))).symm
      · apply Fin.ext; apply Nat.eq_of_testBit_eq; intro j
        dsimp only [bitsEquiv, Equiv.coe_fn_mk]; rw [bitsVal_testBit]
        by_cases hj : j < h
        · have hidx : t.val * (w + 2 * h) + (w + h + j) < K * (w + 2 * h) :=
            hmul_lt t (w + h + j) (by omega)
          have heq : t.val * (w + 2 * h) + w + h + j = t.val * (w + 2 * h) + (w + h + j) := by omega
          simp only [hj, ↓reduceDIte, bitsVal_testBit, heq, hidx,
            hdiv_eq t.val (w + h + j) (by omega), hmod_eq t.val (w + h + j) (by omega),
            show ¬ (w + h + j < w) by omega, show ¬ (w + h + j < w + h) by omega, ↓reduceIte,
            Nat.add_sub_cancel_left]
        · simp only [hj, ↓reduceDIte]
          exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le (up.2 t).2.isLt
            (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hj)))).symm
  right_inv r := by
    have hs : 0 < w + 2 * h := by omega
    apply Fin.ext; apply Nat.eq_of_testBit_eq; intro k
    dsimp only [bitsEquiv, Equiv.coe_fn_mk]; rw [bitsVal_testBit]
    by_cases hk : k < K * (w + 2 * h)
    · simp only [hk, ↓reduceDIte]
      have hdm : k / (w + 2 * h) * (w + 2 * h) + k % (w + 2 * h) = k := by
        rw [Nat.mul_comm]; exact Nat.div_add_mod k (w + 2 * h)
      have hrem : k % (w + 2 * h) < w + 2 * h := Nat.mod_lt k hs
      by_cases h1 : k % (w + 2 * h) < w
      · simp only [h1, ↓reduceIte, bitsVal_testBit, ↓reduceDIte, hdm]
      · by_cases h2 : k % (w + 2 * h) < w + h
        · simp only [h1, h2, ↓reduceIte, bitsVal_testBit, show k % (w + 2 * h) - w < h by omega, ↓reduceDIte]
          congr 1; omega
        · simp only [h1, h2, ↓reduceIte, bitsVal_testBit,
            show k % (w + 2 * h) - (w + h) < h by omega, ↓reduceDIte]
          congr 1; omega
    · simp only [hk, ↓reduceDIte]
      exact (Nat.testBit_lt_two_pow (lt_of_lt_of_le r.isLt
        (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hk)))).symm

private theorem qmaCoinEquiv_testBit_w {w h K : ℕ} (hw : 1 ≤ w)
    (u : Fin K → Fin (2 ^ w)) (p : Fin K → Fin (2 ^ h) × Fin (2 ^ h)) (t : Fin K) {j : ℕ} (hj : j < w) :
    (qmaCoinEquiv w h K hw (u, p)).val.testBit (t.val * (w + 2 * h) + j) = (u t).val.testBit j := by
  have hL := congrArg (fun x => (x.1 t).val.testBit j) ((qmaCoinEquiv w h K hw).left_inv (u, p))
  change (bitsVal w fun i => (qmaCoinEquiv w h K hw (u, p)).val.testBit
    (t.val * (w + 2 * h) + i.val)).testBit j = (u t).val.testBit j at hL
  simp only [bitsVal_testBit, hj, ↓reduceDIte] at hL; exact hL

private theorem qmaCoinEquiv_testBit_r1 {w h K : ℕ} (hw : 1 ≤ w)
    (u : Fin K → Fin (2 ^ w)) (p : Fin K → Fin (2 ^ h) × Fin (2 ^ h)) (t : Fin K) {j : ℕ} (hj : j < h) :
    (qmaCoinEquiv w h K hw (u, p)).val.testBit (t.val * (w + 2 * h) + w + j) = (p t).1.val.testBit j := by
  have hL := congrArg (fun x => (x.2 t).1.val.testBit j) ((qmaCoinEquiv w h K hw).left_inv (u, p))
  change (bitsVal h fun i => (qmaCoinEquiv w h K hw (u, p)).val.testBit
    (t.val * (w + 2 * h) + w + i.val)).testBit j = (p t).1.val.testBit j at hL
  simp only [bitsVal_testBit, hj, ↓reduceDIte] at hL; exact hL

private theorem qmaCoinEquiv_testBit_r2 {w h K : ℕ} (hw : 1 ≤ w)
    (u : Fin K → Fin (2 ^ w)) (p : Fin K → Fin (2 ^ h) × Fin (2 ^ h)) (t : Fin K) {j : ℕ} (hj : j < h) :
    (qmaCoinEquiv w h K hw (u, p)).val.testBit (t.val * (w + 2 * h) + w + h + j) = (p t).2.val.testBit j := by
  have hL := congrArg (fun x => (x.2 t).2.val.testBit j) ((qmaCoinEquiv w h K hw).left_inv (u, p))
  change (bitsVal h fun i => (qmaCoinEquiv w h K hw (u, p)).val.testBit
    (t.val * (w + 2 * h) + w + h + i.val)).testBit j = (p t).2.val.testBit j at hL
  simp only [bitsVal_testBit, hj, ↓reduceDIte] at hL; exact hL

private theorem hadamardCount_le_length {q : ℕ} : ∀ C : List (QuantumGate q), hadamardCount C ≤ C.length
  | [] => Nat.le_refl 0
  | .gateH _ :: rest => by simp only [hadamardCount, List.length_cons]; have := hadamardCount_le_length rest; omega
  | .gateX _ :: rest | .gateZ _ :: rest | .gateCNOT _ _ _ :: rest | .gateCCX _ _ _ _ _ :: rest => by
      simp only [hadamardCount, List.length_cons]; have := hadamardCount_le_length rest; omega

/-! ### Quantum Feynman-Path Compiler into `RegOp` Programs -/

/-- Compiles a universal quantum gate list `{X, Z, CNOT, CCX, H}` on `q` qubits into `RegOp`s
operating on register slice `[stOff, stOff + q)`, XORing `-1` phases into register `1` using scratch `2`. -/
private def compileQuantumPath {q : ℕ} (stOff cBase : ℕ) : List (QuantumGate q) → ℕ → List RegOp
  | [], _ => []
  | .gateX t :: rest, idx => .flip (stOff + t.val) :: compileQuantumPath stOff cBase rest idx
  | .gateZ t :: rest, idx => .cnot (stOff + t.val) 1 :: compileQuantumPath stOff cBase rest idx
  | .gateCNOT c t _ :: rest, idx =>
      .cnot (stOff + c.val) (stOff + t.val) :: compileQuantumPath stOff cBase rest idx
  | .gateCCX c₁ c₂ t _ _ :: rest, idx =>
      .ccx (stOff + c₁.val) (stOff + c₂.val) (stOff + t.val) :: compileQuantumPath stOff cBase rest idx
  | .gateH t :: rest, idx =>
      [.loadCoin (cBase + idx) 2, .ccx (stOff + t.val) 2 1, .setZero (stOff + t.val),
       .cnot 2 (stOff + t.val)] ++ compileQuantumPath stOff cBase rest (idx + 1)

private theorem compileQuantumPath_length_le {q : ℕ} (stOff cBase : ℕ) :
    ∀ (C : List (QuantumGate q)) (idx : ℕ), (compileQuantumPath stOff cBase C idx).length ≤ 4 * C.length
  | [], _ => by simp [compileQuantumPath]
  | .gateX _ :: rest, idx | .gateZ _ :: rest, idx | .gateCNOT _ _ _ :: rest, idx
  | .gateCCX _ _ _ _ _ :: rest, idx => by
      simp only [compileQuantumPath, List.length_cons]
      have := compileQuantumPath_length_le stOff cBase rest idx; omega
  | .gateH _ :: rest, idx => by
      simp only [compileQuantumPath, List.length_append, List.length_cons, List.length_nil]
      have := compileQuantumPath_length_le stOff cBase rest (idx + 1); omega

private theorem compileQuantumPath_ws {q : ℕ} (stOff cBase n C_tot R : ℕ)
    (hOff : 4 ≤ stOff) (hq : stOff + q ≤ R) :
    ∀ (C : List (QuantumGate q)) (idx : ℕ), cBase + idx + hadamardCount C ≤ C_tot →
      ∀ op ∈ compileQuantumPath stOff cBase C idx, op.WellScoped n C_tot R
  | [], _, _, _, hop => nomatch hop
  | .gateX t :: rest, idx, hc, op, hop => by
      rcases List.mem_cons.mp hop with rfl | hmem
      · simp [RegOp.WellScoped]; omega
      · exact compileQuantumPath_ws stOff cBase n C_tot R hOff hq rest idx hc op hmem
  | .gateZ t :: rest, idx, hc, op, hop => by
      rcases List.mem_cons.mp hop with rfl | hmem
      · simp [RegOp.WellScoped]; omega
      · exact compileQuantumPath_ws stOff cBase n C_tot R hOff hq rest idx hc op hmem
  | .gateCNOT c t _ :: rest, idx, hc, op, hop => by
      rcases List.mem_cons.mp hop with rfl | hmem
      · simp [RegOp.WellScoped]; omega
      · exact compileQuantumPath_ws stOff cBase n C_tot R hOff hq rest idx hc op hmem
  | .gateCCX c₁ c₂ t _ _ :: rest, idx, hc, op, hop => by
      rcases List.mem_cons.mp hop with rfl | hmem
      · simp [RegOp.WellScoped]; omega
      · exact compileQuantumPath_ws stOff cBase n C_tot R hOff hq rest idx hc op hmem
  | .gateH t :: rest, idx, hc, op, hop => by
      simp only [compileQuantumPath, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hop
      rcases hop with (rfl | rfl | rfl | rfl) | hmem
      · simp [RegOp.WellScoped]; simp only [hadamardCount] at hc; omega
      · simp [RegOp.WellScoped]; omega
      · simp [RegOp.WellScoped]; omega
      · simp [RegOp.WellScoped]; omega
      · exact compileQuantumPath_ws stOff cBase n C_tot R hOff hq rest (idx + 1)
          (by simp only [hadamardCount] at hc; omega) op hmem

private theorem compileQuantumPath_spec (xBit coinBit : ℕ → Bool) {q : ℕ} (stOff cBase : ℕ)
    (hOff : 4 ≤ stOff) :
    ∀ (C : List (QuantumGate q)) (idx : ℕ) (st : Fin (2 ^ q)) (coins : List Bool),
      coins.length = hadamardCount C →
      (∀ (k : ℕ) (hk : k < coins.length), coins[k] = coinBit (cBase + idx + k)) →
      ∀ (rf : ℕ → Bool), (∀ j : Fin q, rf (stOff + j.val) = st.val.testBit j.val) →
        let rf' := evalRegProg xBit coinBit (compileQuantumPath stOff cBase C idx) rf
        let p := evalCircuitPath C 1 st coins
        (∀ j : Fin q, rf' (stOff + j.val) = p.2.val.testBit j.val) ∧
        rf' 1 = (rf 1 ^^ decide (p.1 = -1)) ∧
        (∀ j : ℕ, j ≠ 1 → j ≠ 2 → (j < stOff ∨ stOff + q ≤ j) → rf' j = rf j)
  | [], _, st, coins, _, _, rf, hst => by
      refine ⟨fun j => by simpa [compileQuantumPath, evalCircuitPath] using hst j,
        by simp [compileQuantumPath, evalCircuitPath], fun j _ _ _ => rfl⟩
  | .gateX t :: rest, idx, st, coins, hlen, hcoins, rf, hst => by
      let rf1 := Function.update rf (stOff + t.val) (!(rf (stOff + t.val)))
      have hst1 : ∀ j : Fin q, rf1 (stOff + j.val) = (flipBit q t st).val.testBit j.val := fun j => by
        have hbit : (flipBit q t st).val.testBit j.val = ((bitsEquiv q).symm (flipBit q t st)) j := rfl
        rw [hbit, bitsEquiv_symm_flipBit]; dsimp only [rf1, bitsEquiv, Equiv.coe_fn_symm_mk]
        by_cases hj : j = t
        · subst hj; simp [hst j]
        · simp [Function.update_of_ne (by omega : stOff + j.val ≠ stOff + t.val),
            Function.update_of_ne hj, hst j]
      have ih := compileQuantumPath_spec xBit coinBit stOff cBase hOff rest idx (flipBit q t st)
        coins hlen hcoins rf1 hst1
      have hr1 : rf1 1 = rf 1 := Function.update_of_ne (by omega) _ _
      refine ⟨ih.1, ?_, fun j hj1 hj2 hjout => ?_⟩
      · change evalRegProg xBit coinBit (compileQuantumPath stOff cBase rest idx) rf1 1 = _
        rw [ih.2.1, hr1]; rfl
      · have hne : j ≠ stOff + t.val := by omega
        simpa [compileQuantumPath, evalRegOp, rf1, Function.update_of_ne hne] using ih.2.2 j hj1 hj2 hjout
  | .gateZ t :: rest, idx, st, coins, hlen, hcoins, rf, hst => by
      let rf1 := Function.update rf 1 (rf 1 ^^ rf (stOff + t.val))
      have hst1 : ∀ j : Fin q, rf1 (stOff + j.val) = st.val.testBit j.val := fun j => by
        simp [rf1, Function.update_of_ne (by omega : stOff + j.val ≠ 1), hst j]
      have ih := compileQuantumPath_spec xBit coinBit stOff cBase hOff rest idx st coins hlen hcoins rf1 hst1
      have hsgn : (evalCircuitPath (.gateZ t :: rest) 1 st coins).1 =
          (if st.val.testBit t.val then -1 else 1) * (evalCircuitPath rest 1 st coins).1 := by
        simp only [evalCircuitPath]; rw [evalCircuitPath_sgn]
      have hst2 : (evalCircuitPath (.gateZ t :: rest) 1 st coins).2 =
          (evalCircuitPath rest 1 st coins).2 := by
        simp only [evalCircuitPath]; rw [evalCircuitPath_sgn]
      refine ⟨fun j => by simpa [compileQuantumPath, evalRegOp, rf1, hst2] using ih.1 j, ?_,
        fun j hj1 hj2 hjout => by
          simpa [compileQuantumPath, evalRegOp, rf1, Function.update_of_ne hj1] using ih.2.2 j hj1 hj2 hjout⟩
      change evalRegProg xBit coinBit (compileQuantumPath stOff cBase rest idx) rf1 1 = _
      rw [ih.2.1, hsgn]
      have h1 : rf1 1 = (rf 1 ^^ st.val.testBit t.val) := by simp [rf1, hst t]
      rw [h1]; rcases evalCircuitPath_sgn_abs rest 1 st coins (Or.inl rfl) with hp | hp <;>
        cases st.val.testBit t.val <;> simp [hp]
  | .gateCNOT c t hne :: rest, idx, st, coins, hlen, hcoins, rf, hst => by
      let rf1 := Function.update rf (stOff + t.val) (rf (stOff + t.val) ^^ rf (stOff + c.val))
      have hst1 : ∀ j : Fin q, rf1 (stOff + j.val) = (cnotPerm c t st).val.testBit j.val := fun j => by
        have hbit : (cnotPerm c t st).val.testBit j.val =
            ((bitsEquiv q).symm (cnotPerm c t st)) j := rfl
        rw [hbit, bitsEquiv_symm_cnotPerm]; dsimp only [rf1, bitsEquiv, Equiv.coe_fn_symm_mk]
        by_cases hj : j = t
        · subst hj; simp [hst c, hst j]
        · simp [Function.update_of_ne (by omega : stOff + j.val ≠ stOff + t.val),
            Function.update_of_ne hj, hst j]
      have ih := compileQuantumPath_spec xBit coinBit stOff cBase hOff rest idx (cnotPerm c t st)
        coins hlen hcoins rf1 hst1
      have hr1 : rf1 1 = rf 1 := Function.update_of_ne (by omega) _ _
      refine ⟨ih.1, ?_, fun j hj1 hj2 hjout => ?_⟩
      · change evalRegProg xBit coinBit (compileQuantumPath stOff cBase rest idx) rf1 1 = _
        rw [ih.2.1, hr1]; rfl
      · have hne' : j ≠ stOff + t.val := by omega
        simpa [compileQuantumPath, evalRegOp, rf1, Function.update_of_ne hne'] using ih.2.2 j hj1 hj2 hjout
  | .gateCCX c₁ c₂ t h₁ h₂ :: rest, idx, st, coins, hlen, hcoins, rf, hst => by
      let rf1 := Function.update rf (stOff + t.val)
        (rf (stOff + t.val) ^^ (rf (stOff + c₁.val) && rf (stOff + c₂.val)))
      have hst1 : ∀ j : Fin q, rf1 (stOff + j.val) = (ccxPerm c₁ c₂ t st).val.testBit j.val := fun j => by
        have hbit : (ccxPerm c₁ c₂ t st).val.testBit j.val =
            ((bitsEquiv q).symm (ccxPerm c₁ c₂ t st)) j := rfl
        rw [hbit, bitsEquiv_symm_ccxPerm]; dsimp only [rf1, bitsEquiv, Equiv.coe_fn_symm_mk]
        by_cases hj : j = t
        · subst hj; simp [hst c₁, hst c₂, hst j]
        · simp [Function.update_of_ne (by omega : stOff + j.val ≠ stOff + t.val),
            Function.update_of_ne hj, hst j]
      have ih := compileQuantumPath_spec xBit coinBit stOff cBase hOff rest idx (ccxPerm c₁ c₂ t st)
        coins hlen hcoins rf1 hst1
      have hr1 : rf1 1 = rf 1 := Function.update_of_ne (by omega) _ _
      refine ⟨ih.1, ?_, fun j hj1 hj2 hjout => ?_⟩
      · change evalRegProg xBit coinBit (compileQuantumPath stOff cBase rest idx) rf1 1 = _
        rw [ih.2.1, hr1]; rfl
      · have hne' : j ≠ stOff + t.val := by omega
        simpa [compileQuantumPath, evalRegOp, rf1, Function.update_of_ne hne'] using ih.2.2 j hj1 hj2 hjout
  | .gateH t :: rest, idx, st, coins, hlen, hcoins, rf, hst => by
      cases coins with
      | nil => simp [hadamardCount] at hlen
      | cons b cs =>
          have hlen' : cs.length = hadamardCount rest := by simp [hadamardCount] at hlen; omega
          have hb : b = coinBit (cBase + idx) := by
            have h0 := hcoins 0 (by simp)
            simpa only [List.getElem_cons_zero, Nat.add_zero] using h0
          have hcs : ∀ (k : ℕ) (hk : k < cs.length), cs[k] = coinBit (cBase + (idx + 1) + k) := fun k hk => by
            have := hcoins (k + 1) (by simp; omega)
            simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
          let pre : List RegOp := [.loadCoin (cBase + idx) 2, .ccx (stOff + t.val) 2 1,
            .setZero (stOff + t.val), .cnot 2 (stOff + t.val)]
          let rf1 := evalRegProg xBit coinBit pre rf
          have hrf1_1 : rf1 1 = (rf 1 ^^ (st.val.testBit t.val && b)) := by
            simp only [rf1, pre, evalRegProg_cons, evalRegProg_nil, evalRegOp]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_self, Function.update_of_ne (by decide),
              Function.update_of_ne (by omega), Function.update_self, hst t, ← hb]
          have hrf1_st : ∀ j : Fin q, rf1 (stOff + j.val) = (setBit q t b st).val.testBit j.val := fun j => by
            have hbit : (setBit q t b st).val.testBit j.val = ((bitsEquiv q).symm (setBit q t b st)) j := rfl
            rw [hbit, bitsEquiv_symm_setBit]; dsimp only [rf1, pre, bitsEquiv, Equiv.coe_fn_symm_mk]
            simp only [evalRegProg_cons, evalRegProg_nil, evalRegOp]
            by_cases hj : j = t
            · subst hj
              rw [Function.update_self, Function.update_self, Function.update_of_ne (by omega),
                Function.update_of_ne (by decide), Function.update_self, Bool.false_xor, ← hb,
                Function.update_self]
            · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega), Function.update_of_ne (by omega), hst j,
                Function.update_of_ne hj]
          have hrf1_out : ∀ j : ℕ, j ≠ 1 → j ≠ 2 → (j < stOff ∨ stOff + q ≤ j) → rf1 j = rf j :=
            fun j hj1 hj2 hjout => by
              simp only [rf1, pre, evalRegProg_cons, evalRegProg_nil, evalRegOp]
              rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne hj1, Function.update_of_ne hj2]
          have ih := compileQuantumPath_spec xBit coinBit stOff cBase hOff rest (idx + 1)
            (setBit q t b st) cs hlen' hcs rf1 hrf1_st
          have hsgn : (evalCircuitPath (.gateH t :: rest) 1 st (b :: cs)).1 =
              (if st.val.testBit t.val && b then -1 else 1) *
                (evalCircuitPath rest 1 (setBit q t b st) cs).1 := by
            simp only [evalCircuitPath]; rw [evalCircuitPath_sgn]
          have hst2 : (evalCircuitPath (.gateH t :: rest) 1 st (b :: cs)).2 =
              (evalCircuitPath rest 1 (setBit q t b st) cs).2 := by
            simp only [evalCircuitPath]; rw [evalCircuitPath_sgn]
          refine ⟨fun j => by simpa [compileQuantumPath, evalRegProg_append, pre, rf1, hst2] using ih.1 j,
            ?_, fun j hj1 hj2 hjout => ?_⟩
          · change evalRegProg xBit coinBit (compileQuantumPath stOff cBase rest (idx + 1)) rf1 1 = _
            rw [ih.2.1, hrf1_1, hsgn]
            rcases evalCircuitPath_sgn_abs rest 1 (setBit q t b st) cs (Or.inl rfl) with hp | hp <;>
              cases st.val.testBit t.val && b <;> simp [hp]
          · change evalRegProg xBit coinBit (compileQuantumPath stOff cBase rest (idx + 1)) rf1 j = rf j
            rw [ih.2.2 j hj1 hj2 hjout, hrf1_out j hj1 hj2 hjout]

private def andBitTrueProg (idx : ℕ) : List RegOp :=
  [.setZero 2, .cnot idx 2, .flip 2, .setZero 3, .ccx 0 2 3, .cnot 3 0]

private theorem andBitTrueProg_spec (xBit coinBit : ℕ → Bool) {idx : ℕ} (hidx : 4 ≤ idx) (rf : ℕ → Bool) :
    let rf' := evalRegProg xBit coinBit (andBitTrueProg idx) rf
    rf' 0 = (rf 0 && rf idx) ∧ rf' 1 = rf 1 ∧ (∀ j, 4 ≤ j → rf' j = rf j) := by
  dsimp only [andBitTrueProg, evalRegProg_cons, evalRegProg_nil, evalRegOp]
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · simp only [Function.update_self, Function.update_of_ne (by omega : idx ≠ 2),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 3), Function.update_of_ne (by decide : (2 : ℕ) ≠ 3),
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 2), Bool.false_xor]
    cases rf 0 <;> cases rf idx <;> rfl
  · simp [Function.update_of_ne]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

private def andEqBitProg (i₁ i₂ : ℕ) : List RegOp :=
  [.setZero 2, .cnot i₁ 2, .cnot i₂ 2, .setZero 3, .ccx 0 2 3, .cnot 3 0]

private theorem andEqBitProg_spec (xBit coinBit : ℕ → Bool) {i₁ i₂ : ℕ} (h1 : 4 ≤ i₁) (h2 : 4 ≤ i₂)
    (rf : ℕ → Bool) :
    let rf' := evalRegProg xBit coinBit (andEqBitProg i₁ i₂) rf
    rf' 0 = (rf 0 && (rf i₁ == rf i₂)) ∧ rf' 1 = rf 1 ∧ (∀ j, 4 ≤ j → rf' j = rf j) := by
  dsimp only [andEqBitProg, evalRegProg_cons, evalRegProg_nil, evalRegOp]
  refine ⟨?_, ?_, fun j hj => ?_⟩
  · simp only [Function.update_self, Function.update_of_ne (by omega : i₁ ≠ 2),
      Function.update_of_ne (by omega : i₂ ≠ 2), Function.update_of_ne (by decide : (0 : ℕ) ≠ 3),
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 3), Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
      Bool.false_xor]
    cases rf 0 <;> cases rf i₁ <;> cases rf i₂ <;> rfl
  · simp [Function.update_of_ne]
  · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]

private def andEqRangeProg (off1 off2 : ℕ) : ℕ → List RegOp
  | 0 => []
  | k + 1 => andEqRangeProg off1 off2 k ++ andEqBitProg (off1 + k) (off2 + k)

private theorem andEqRangeProg_length (off1 off2 : ℕ) : ∀ k : ℕ, (andEqRangeProg off1 off2 k).length = 6 * k
  | 0 => rfl
  | k + 1 => by simp [andEqRangeProg, andEqBitProg, andEqRangeProg_length off1 off2 k]; omega

private theorem andEqRangeProg_ws (off1 off2 n C R : ℕ) (h1 : 4 ≤ off1) (h2 : 4 ≤ off2) :
    ∀ k : ℕ, off1 + k ≤ R → off2 + k ≤ R →
      ∀ op ∈ andEqRangeProg off1 off2 k, op.WellScoped n C R
  | 0, _, _, _, hop => nomatch hop
  | k + 1, hk1, hk2, op, hop => by
      rw [andEqRangeProg, List.mem_append] at hop
      rcases hop with hpre | hcur
      · exact andEqRangeProg_ws off1 off2 n C R h1 h2 k (by omega) (by omega) op hpre
      · simp only [andEqBitProg, List.mem_cons, List.not_mem_nil, or_false] at hcur
        rcases hcur with rfl | rfl | rfl | rfl | rfl | rfl <;> (simp [RegOp.WellScoped]; omega)

private theorem andEqRangeProg_spec (xBit coinBit : ℕ → Bool) (off1 off2 : ℕ) (h1 : 4 ≤ off1) (h2 : 4 ≤ off2) :
    ∀ (k : ℕ) (rf : ℕ → Bool),
      let rf' := evalRegProg xBit coinBit (andEqRangeProg off1 off2 k) rf
      rf' 0 = (rf 0 && decide (∀ j < k, rf (off1 + j) = rf (off2 + j))) ∧
      rf' 1 = rf 1 ∧ (∀ j, 4 ≤ j → rf' j = rf j)
  | 0, rf => by simp [andEqRangeProg]
  | k + 1, rf => by
      have ih := andEqRangeProg_spec xBit coinBit off1 off2 h1 h2 k rf
      let rf1 := evalRegProg xBit coinBit (andEqRangeProg off1 off2 k) rf
      have hs := andEqBitProg_spec xBit coinBit (i₁ := off1 + k) (i₂ := off2 + k) (by omega) (by omega) rf1
      dsimp only at ih hs ⊢
      simp only [andEqRangeProg, evalRegProg_append]
      change evalRegProg xBit coinBit (andEqBitProg (off1 + k) (off2 + k)) rf1 0 = _ ∧
        evalRegProg xBit coinBit (andEqBitProg (off1 + k) (off2 + k)) rf1 1 = _ ∧
        ∀ j, 4 ≤ j → evalRegProg xBit coinBit (andEqBitProg (off1 + k) (off2 + k)) rf1 j = rf j
      refine ⟨?_, by rw [hs.2.1]; exact ih.2.1, fun j hj => by rw [hs.2.2 j hj]; exact ih.2.2 j hj⟩
      rw [hs.1, show rf1 0 = (rf 0 && decide (∀ j < k, rf (off1 + j) = rf (off2 + j))) from ih.1,
        show rf1 (off1 + k) = rf (off1 + k) from ih.2.2 (off1 + k) (by omega),
        show rf1 (off2 + k) = rf (off2 + k) from ih.2.2 (off2 + k) (by omega), Bool.and_assoc]
      congr 1; apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
      exact ⟨fun ⟨hl, hr⟩ j hj => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact hl j hlt
          · exact hr,
        fun hall => ⟨fun j hj => hall j (by omega), hall k (Nat.lt_succ_self k)⟩⟩

private def loadInitStProg (off n : ℕ) (adv : Word) (aTot w uCoinOff : ℕ) : List RegOp :=
  clearRange off (w + aTot) ++ loadRangeInput off n ++ loadConstWord (off + n) adv ++
    loadRangeCoin uCoinOff (off + aTot) w

private theorem loadInitStProg_length_le (off n : ℕ) (adv : Word) (aTot w uCoinOff : ℕ) :
    (loadInitStProg off n adv aTot w uCoinOff).length ≤ (w + aTot) + n + adv.length + w := by
  simp only [loadInitStProg, List.length_append, clearRange, loadRangeInput, loadRangeCoin,
    List.length_map, List.length_range]
  have := loadConstWord_length_le (off + n) adv; omega

private theorem loadInitStProg_ws (off n C R : ℕ) (adv : Word) (aTot w uCoinOff : ℕ)
    (ha : n + adv.length ≤ aTot) (hq : off + (w + aTot) ≤ R) (hc : uCoinOff + w ≤ C) :
    ∀ op ∈ loadInitStProg off n adv aTot w uCoinOff, op.WellScoped n C R := by
  intro op hop; simp only [loadInitStProg, List.mem_append] at hop
  rcases hop with ((h1 | h2) | h3) | h4
  · simp only [clearRange, List.mem_map, List.mem_range] at h1
    rcases h1 with ⟨i, hi, rfl⟩; simp [RegOp.WellScoped]; omega
  · simp only [loadRangeInput, List.mem_map, List.mem_range] at h2
    rcases h2 with ⟨i, hi, rfl⟩; simp [RegOp.WellScoped]; omega
  · simp only [loadConstWord, List.mem_flatMap, List.mem_range] at h3
    rcases h3 with ⟨i, hi, hmem⟩
    split_ifs at hmem
    · simp only [List.mem_singleton] at hmem; subst hmem; simp [RegOp.WellScoped]; omega
    · nomatch hmem
  · simp only [loadRangeCoin, List.mem_map, List.mem_range] at h4
    rcases h4 with ⟨i, hi, rfl⟩; simp [RegOp.WellScoped]; omega

private theorem loadInitStProg_spec (x adv : Word) (coinBit : ℕ → Bool) (off anc w uCoinOff : ℕ)
    (u : Fin (2 ^ w)) (hu : ∀ j < w, coinBit (uCoinOff + j) = u.val.testBit j) (rf : ℕ → Bool) :
    let aTot := x.length + adv.length + anc
    let rf' := evalRegProg (fun i => x.getD i false) coinBit
      (loadInitStProg off x.length adv aTot w uCoinOff) rf
    (∀ j : Fin (w + aTot), rf' (off + j.val) = (qmaInitSt x adv w anc u).val.testBit j.val) ∧
    (∀ j : ℕ, (j < off ∨ off + (w + aTot) ≤ j) → rf' j = rf j) := by
  intro aTot rf'
  have hev : ∀ j, rf' j =
      if off + aTot ≤ j ∧ j < off + aTot + w then coinBit (uCoinOff + (j - (off + aTot)))
      else if off + x.length ≤ j ∧ j < off + x.length + adv.length then adv.getD (j - (off + x.length)) false
      else if off ≤ j ∧ j < off + x.length then x.getD (j - off) false
      else if off ≤ j ∧ j < off + (w + aTot) then false else rf j := fun j => by
    dsimp only [rf', loadInitStProg]
    rw [evalRegProg_append, loadRangeCoin_spec, evalRegProg_append, loadConstWord_spec,
      evalRegProg_append, loadRangeInput_spec, clearRange_spec]
    by_cases h4 : off + aTot ≤ j ∧ j < off + aTot + w
    · simp only [h4, and_self, ↓reduceIte]
    · by_cases h3 : off + x.length ≤ j ∧ j < off + x.length + adv.length
      · have h2' : ¬ j < off + x.length := by omega
        have h1 : off ≤ j ∧ j < off + (w + aTot) := by omega
        simp only [h4, h3, h2', h1, and_false, and_self, ↓reduceIte, Bool.false_xor]
      · by_cases h2 : off ≤ j ∧ j < off + x.length
        · simp only [h4, h3, h2, and_self, ↓reduceIte]
        · simp only [h4, h3, h2, ↓reduceIte]
  refine ⟨fun j => ?_, fun j hj => ?_⟩
  · rw [hev (off + j.val), qmaInitSt_testBit x adv w anc u j.isLt]
    by_cases h1 : j.val < x.length
    · have ha : ¬ (off + aTot ≤ off + j.val ∧ off + j.val < off + aTot + w) := by omega
      have hb : ¬ (off + x.length ≤ off + j.val ∧ off + j.val < off + x.length + adv.length) := by omega
      have hc : off ≤ off + j.val ∧ off + j.val < off + x.length := by omega
      simp only [h1, ha, hb, hc, and_self, ↓reduceIte, Nat.add_sub_cancel_left]
    · by_cases h2 : j.val < x.length + adv.length
      · have ha : ¬ (off + aTot ≤ off + j.val ∧ off + j.val < off + aTot + w) := by omega
        have hb : off + x.length ≤ off + j.val ∧ off + j.val < off + x.length + adv.length := by omega
        simp only [h1, h2, ha, hb, and_self, ↓reduceIte,
          show off + j.val - (off + x.length) = j.val - x.length by omega]
      · by_cases h3 : j.val < aTot
        · have ha : ¬ (off + aTot ≤ off + j.val ∧ off + j.val < off + aTot + w) := by omega
          have hb : ¬ (off + x.length ≤ off + j.val ∧ off + j.val < off + x.length + adv.length) := by omega
          have hc' : ¬ off + j.val < off + x.length := by omega
          have hd : off ≤ off + j.val ∧ off + j.val < off + (w + aTot) := by omega
          simp only [h1, h2, h3, ha, hb, hc', hd, and_false, and_self, ↓reduceIte, aTot]
        · have ha : off + aTot ≤ off + j.val ∧ off + j.val < off + aTot + w := by omega
          have hjw : j.val - aTot < w := by omega
          simp only [h1, h2, h3, ha, and_self, ↓reduceIte, aTot,
            show off + j.val - (off + aTot) = j.val - aTot by omega, hu (j.val - aTot) hjw]
  · rw [hev j]
    have h4 : ¬ (off + aTot ≤ j ∧ j < off + aTot + w) := by omega
    have h3 : ¬ (off + x.length ≤ j ∧ j < off + x.length + adv.length) := by omega
    have h2 : ¬ (off ≤ j ∧ j < off + x.length) := by omega
    have h1 : ¬ (off ≤ j ∧ j < off + (w + aTot)) := by omega
    simp only [h4, h3, h2, h1, ↓reduceIte]

/-- Compiles slice `t` of the `K`-th matrix power trace into `RegOp`s. -/
private def qmaSliceProg {L : Word → Bool} (V : QMAPolyVerifier L) (n t : ℕ) : List RegOp :=
  let w := V.witnessQubits n; let adv := V.advice n; let anc := V.ancillaQubits n
  let aTot := n + adv.length + anc; let q := w + aTot; let C := V.circuit n
  let h := hadamardCount C; let K := 2 * w + 2; let s := w + 2 * h
  loadInitStProg 4 n adv aTot w (t * s) ++
    loadInitStProg (4 + q) n adv aTot w (((t + 1) % K) * s) ++
    compileQuantumPath 4 (t * s + w) C 0 ++
    compileQuantumPath (4 + q) (t * s + w + h) C 0 ++
    andBitTrueProg (4 + (n + adv.length)) ++
    andEqRangeProg 4 (4 + q) q

private def qmaSlicesPrefix {L : Word → Bool} (V : QMAPolyVerifier L) (n : ℕ) : ℕ → List RegOp
  | 0 => []
  | m + 1 => qmaSlicesPrefix V n m ++ qmaSliceProg V n m

/-- Exact-integer `RegJob` computing `2 ^ (h * K) * Re Tr(E_x ^ K) > thrInt` for a `QMAPolyVerifier`. -/
private def qmaRegJob {L : Word → Bool} (V : QMAPolyVerifier L) (n : ℕ) : RegJob :=
  let w := V.witnessQubits n; let adv := V.advice n; let anc := V.ancillaQubits n
  let q := w + (n + adv.length + anc); let h := hadamardCount (V.circuit n)
  let K := 2 * w + 2; let numC := K * (w + 2 * h)
  let thrInt := if h = 0 then 0 else 2 ^ (h * K - K)
  { numCoins := numC, accWidth := numC + 2, regWidth := 4 + 2 * q
    initAcc := natToBitsLE (numC + 2) (2 ^ numC - (thrInt + 1))
    prog := [.flip 0] ++ qmaSlicesPrefix V n K }

private theorem qmaRegJob_wellFormed {L : Word → Bool} (V : QMAPolyVerifier L) (n : ℕ) :
    (qmaRegJob V n).WellFormed n := by
  let w := V.witnessQubits n; let adv := V.advice n; let anc := V.ancillaQubits n
  let aTot := n + adv.length + anc; let q := w + aTot; let C := V.circuit n
  let h := hadamardCount C; let K := 2 * w + 2; let s := w + 2 * h; let numC := K * s
  have hw : 1 ≤ w := V.witness_pos n
  have hanc : 1 ≤ anc := V.ancilla_pos n
  have hq_def : q = w + aTot := rfl
  have haTot_def : aTot = n + adv.length + anc := rfl
  have hs_def : s = w + 2 * h := rfl
  have hK_def : K = 2 * w + 2 := rfl
  have hnumC_def : numC = K * s := rfl
  have hslice_ws : ∀ t < K, ∀ op ∈ qmaSliceProg V n t, op.WellScoped n numC (4 + 2 * q) := fun t ht op hop => by
    have hts : t * s + s ≤ numC := by
      have h1 : (t + 1) * s ≤ K * s := Nat.mul_le_mul_right s ht
      rw [Nat.add_mul, one_mul] at h1; exact h1
    have hns : ((t + 1) % K) * s + w ≤ numC := by
      have hm : (t + 1) % K < K := Nat.mod_lt _ (by omega)
      have h1 : ((t + 1) % K + 1) * s ≤ K * s := Nat.mul_le_mul_right s hm
      rw [Nat.add_mul, one_mul] at h1; omega
    simp only [qmaSliceProg, List.mem_append] at hop
    rcases hop with ((((h1 | h2) | h3) | h4) | h5) | h6
    · exact loadInitStProg_ws 4 n numC (4 + 2 * q) adv aTot w (t * s) (by omega) (by omega)
        (by omega) op h1
    · exact loadInitStProg_ws (4 + q) n numC (4 + 2 * q) adv aTot w (((t + 1) % K) * s)
        (by omega) (by omega) hns op h2
    · exact compileQuantumPath_ws 4 (t * s + w) n numC (4 + 2 * q) (by omega)
        (by dsimp only [q, aTot, w, adv, anc]; omega) C 0
        (by change t * s + w + 0 + h ≤ numC; omega) op h3
    · exact compileQuantumPath_ws (4 + q) (t * s + w + h) n numC (4 + 2 * q) (by omega)
        (by dsimp only [q, aTot, w, adv, anc]; omega) C 0
        (by change t * s + w + h + 0 + h ≤ numC; omega) op h4
    · simp only [andBitTrueProg, List.mem_cons, List.not_mem_nil, or_false] at h5
      rcases h5 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (simp [RegOp.WellScoped]; dsimp only [q, aTot, w, adv, anc]; omega)
    · exact andEqRangeProg_ws 4 (4 + q) n numC (4 + 2 * q) (by omega) (by omega) q (by omega) (by omega) op h6
  have hpre_ws : ∀ m ≤ K, ∀ op ∈ qmaSlicesPrefix V n m, op.WellScoped n numC (4 + 2 * q) := by
    intro m; induction m with
    | zero => intro _ _ hm; nomatch hm
    | succ m ih =>
        intro hm op hop; rw [qmaSlicesPrefix, List.mem_append] at hop
        exact hop.elim (ih (by omega) op) (hslice_ws m (by omega) op)
  refine ⟨rfl, by simp [qmaRegJob], ?_, by dsimp [qmaRegJob]; omega, ?_⟩
  · have hlt2 : 2 ^ numC - ((if h = 0 then 0 else 2 ^ (h * K - K)) + 1) < 2 ^ (numC + 2) := by
      rw [show numC + 2 = (numC + 1) + 1 by omega, Nat.pow_succ', Nat.pow_succ']
      have := Nat.one_le_two_pow (n := numC); omega
    change bitsToNatLE (natToBitsLE (numC + 2)
      (2 ^ numC - ((if h = 0 then 0 else 2 ^ (h * K - K)) + 1))) < 2 ^ (numC + 1)
    rw [bitsToNatLE_natToBitsLE (numC + 2) _ hlt2, Nat.pow_succ']
    have := Nat.one_le_two_pow (n := numC); omega
  · intro op hop; simp only [qmaRegJob, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hop
    rcases hop with rfl | hrest
    · simp [RegOp.WellScoped, qmaRegJob]
    · exact hpre_ws K (Nat.le_refl K) op hrest

/-- **Clocked De-Merlinization `QMA/poly ⊆ InClockedPSPACEPoly` (`clocked_qmaPoly_subset_pspacePoly`):**
Compiles the exact integer Feynman path-integral expansion of
`2 ^ (h * (2 * w + 2)) * Re Tr(E_x ^ (2 * w + 2))` onto `qmaRegJob V`, deciding every `InQMAPoly`
language inside `InClockedPSPACEPoly` via `evalRegJob_inClockedPSPACEPoly` and
`trace_pow_qma_threshold` (`doi:10.1109/ccc.2006.36`). -/
theorem clocked_qmaPoly_subset_pspacePoly {L : Word → Bool} (hL : InQMAPoly L) :
    InClockedPSPACEPoly L := by
  rcases hL with ⟨V⟩
  have hpoly_w : PolyBounded V.witnessQubits :=
    pb_mono V.witness_poly (pb_of_mul_pow V.cWit V.dWit)
  have hpoly_adv : PolyBounded (fun n => (V.advice n).length) :=
    pb_mono V.advice_poly (pb_of_mul_pow V.cAdv V.dAdv)
  have hpoly_anc : PolyBounded V.ancillaQubits :=
    pb_mono V.ancilla_poly (pb_of_mul_pow V.cGate V.dGate)
  have hpoly_circ : PolyBounded (fun n => (V.circuit n).length) :=
    pb_mono V.circuit_poly (pb_of_mul_pow V.cGate V.dGate)
  have hpoly_h : PolyBounded (fun n => hadamardCount (V.circuit n)) :=
    pb_mono (fun n => hadamardCount_le_length (V.circuit n)) hpoly_circ
  have hpoly_K : PolyBounded (fun n => 2 * V.witnessQubits n + 2) :=
    pb_add (pb_mul (pb_const 2) hpoly_w) (pb_const 2)
  have hpoly_q : PolyBounded (fun n => V.witnessQubits n + (n + (V.advice n).length + V.ancillaQubits n)) :=
    pb_add hpoly_w (pb_add (pb_add pb_id hpoly_adv) hpoly_anc)
  have hpoly_C : PolyBounded (fun n => (qmaRegJob V n).numCoins) :=
    pb_mul hpoly_K (pb_add hpoly_w (pb_mul (pb_const 2) hpoly_h))
  have hpoly_R : PolyBounded (fun n => (qmaRegJob V n).regWidth) :=
    pb_add (pb_const 4) (pb_mul (pb_const 2) hpoly_q)
  have hslice_len : ∀ n t, (qmaSliceProg V n t).length ≤
      10 * (V.witnessQubits n + (n + (V.advice n).length + V.ancillaQubits n)) +
      8 * (V.circuit n).length + 6 := fun n t => by
    simp only [qmaSliceProg, List.length_append, andBitTrueProg, List.length_cons, List.length_nil,
      andEqRangeProg_length]
    have h1 := loadInitStProg_length_le 4 n (V.advice n) (n + (V.advice n).length + V.ancillaQubits n)
      (V.witnessQubits n) (t * (V.witnessQubits n + 2 * hadamardCount (V.circuit n)))
    have h2 := loadInitStProg_length_le
      (4 + (V.witnessQubits n + (n + (V.advice n).length + V.ancillaQubits n))) n (V.advice n)
      (n + (V.advice n).length + V.ancillaQubits n) (V.witnessQubits n)
      (((t + 1) % (2 * V.witnessQubits n + 2)) * (V.witnessQubits n + 2 * hadamardCount (V.circuit n)))
    have h3 := compileQuantumPath_length_le 4
      (t * (V.witnessQubits n + 2 * hadamardCount (V.circuit n)) + V.witnessQubits n) (V.circuit n) 0
    have h4 := compileQuantumPath_length_le
      (4 + (V.witnessQubits n + (n + (V.advice n).length + V.ancillaQubits n)))
      (t * (V.witnessQubits n + 2 * hadamardCount (V.circuit n)) + V.witnessQubits n +
        hadamardCount (V.circuit n)) (V.circuit n) 0
    omega
  have hpre_len : ∀ n m, (qmaSlicesPrefix V n m).length ≤
      m * (10 * (V.witnessQubits n + (n + (V.advice n).length + V.ancillaQubits n)) +
      8 * (V.circuit n).length + 6) := fun n m => by
    induction m with
    | zero => simp [qmaSlicesPrefix]
    | succ m ih =>
        simp only [qmaSlicesPrefix, List.length_append, Nat.add_mul, one_mul]
        exact Nat.add_le_add ih (hslice_len n m)
  have hpoly_P : PolyBounded (fun n => (qmaRegJob V n).prog.length) :=
    pb_mono (fun n => by
      simp only [qmaRegJob, List.length_append, List.length_cons, List.length_nil]
      have := hpre_len n (2 * V.witnessQubits n + 2); omega)
      (pb_add (pb_const 1) (pb_mul hpoly_K
        (pb_add (pb_add (pb_mul (pb_const 10) hpoly_q) (pb_mul (pb_const 8) hpoly_circ)) (pb_const 6))))
  refine evalRegJob_inClockedPSPACEPoly (qmaRegJob V) (qmaRegJob_wellFormed V)
    (pb_regJob_encode (qmaRegJob_wellFormed V) hpoly_C hpoly_R hpoly_P)
    (pb_regJob_space (qmaRegJob_wellFormed V) hpoly_C hpoly_R) fun x => ?_
  let n := x.length; let w := V.witnessQubits n; let adv := V.advice n; let anc := V.ancillaQubits n
  let aTot := n + adv.length + anc; let q := w + aTot; let C := V.circuit n
  let h := hadamardCount C; let K := 2 * w + 2; let s := w + 2 * h; let numC := K * s
  let thrInt := if h = 0 then 0 else 2 ^ (h * K - K)
  have hw : 1 ≤ w := V.witness_pos n
  have hanc : 1 ≤ anc := V.ancilla_pos n
  have hno := evalRegJob_no_overflow x (qmaRegJob_wellFormed V n)
  let xBit : ℕ → Bool := fun j => x.getD j false
  have hpath_eq : ∀ (u : Fin K → Fin (2 ^ w)) (p : Fin K → Fin (2 ^ h) × Fin (2 ^ h)),
      let r := qmaCoinEquiv w h K hw (u, p)
      let finReg := evalRegProg xBit (fun j => r.val.testBit j) (qmaRegJob V n).prog (fun _ => false)
      (pathTerm (finReg 0) (finReg 1) : ℤ) =
        1 + ∏ t : Fin K, feynPairTerm C (n + adv.length)
          (qmaInitSt x adv w anc (u t)) (qmaInitSt x adv w anc (u (cycNext K (by omega) t)))
          (p t).1 (p t).2 := fun u p => by
    intro r
    let cBit : ℕ → Bool := fun j => r.val.testBit j
    have hslice_eval : ∀ (t : Fin K) (rf : ℕ → Bool),
        let rf' := evalRegProg xBit cBit (qmaSliceProg V n t.val) rf
        let s₁ := qmaInitSt x adv w anc (u t)
        let s₂ := qmaInitSt x adv w anc (u (cycNext K (by omega) t))
        let p₁ := evalCircuitPath C 1 s₁ (bitsOfFin h (p t).1)
        let p₂ := evalCircuitPath C 1 s₂ (bitsOfFin h (p t).2)
        rf' 0 = (rf 0 && decide (p₁.2 = p₂.2 ∧ p₁.2.val.testBit (n + adv.length) = true)) ∧
        rf' 1 = (rf 1 ^^ decide (p₁.1 = -1) ^^ decide (p₂.1 = -1)) := fun t rf => by
      dsimp only [qmaSliceProg]
      simp only [evalRegProg_append]
      let rf1 := evalRegProg xBit cBit (loadInitStProg 4 n adv aTot w (t.val * s)) rf
      let rf2 := evalRegProg xBit cBit (loadInitStProg (4 + q) n adv aTot w (((t.val + 1) % K) * s)) rf1
      let rf3 := evalRegProg xBit cBit (compileQuantumPath 4 (t.val * s + w) C 0) rf2
      let rf4 := evalRegProg xBit cBit (compileQuantumPath (4 + q) (t.val * s + w + h) C 0) rf3
      let rf5 := evalRegProg xBit cBit (andBitTrueProg (4 + (n + adv.length))) rf4
      have h1 := loadInitStProg_spec x adv cBit 4 anc w (t.val * s) (u t)
        (fun j hj => qmaCoinEquiv_testBit_w hw u p t hj) rf
      have h2 := loadInitStProg_spec x adv cBit (4 + q) anc w (((t.val + 1) % K) * s)
        (u (cycNext K (by omega) t))
        (fun j hj => qmaCoinEquiv_testBit_w hw u p (cycNext K (by omega) t) hj) rf1
      dsimp only at h1 h2
      have hrf2_st1 : ∀ j : Fin q, rf2 (4 + j.val) = (qmaInitSt x adv w anc (u t)).val.testBit j.val :=
        fun j => by
          dsimp only [rf2]; rw [h2.2 (4 + j.val) (Or.inl (by omega))]; exact h1.1 j
      have h3 := compileQuantumPath_spec xBit cBit 4 (t.val * s + w) (by omega) C 0
        (qmaInitSt x adv w anc (u t)) (bitsOfFin h (p t).1) (bitsOfFin_length h _)
        (fun k hk => by
          have hk' : k < h := by simpa [bitsOfFin_length] using hk
          simpa [bitsOfFin, cBit, r, add_zero] using (qmaCoinEquiv_testBit_r1 hw u p t hk').symm)
        rf2 hrf2_st1
      dsimp only at h3
      have hrf3_st2 : ∀ j : Fin q, rf3 (4 + q + j.val) =
          (qmaInitSt x adv w anc (u (cycNext K (by omega) t))).val.testBit j.val := fun j => by
        change evalRegProg xBit cBit (compileQuantumPath 4 (t.val * s + w) C 0) rf2 (4 + q + j.val) = _
        rw [h3.2.2 (4 + q + j.val) (by omega) (by omega)
          (Or.inr (by dsimp only [q, aTot, n, w, adv, anc]; omega))]
        exact h2.1 j
      have h4 := compileQuantumPath_spec xBit cBit (4 + q) (t.val * s + w + h) (by omega) C 0
        (qmaInitSt x adv w anc (u (cycNext K (by omega) t))) (bitsOfFin h (p t).2) (bitsOfFin_length h _)
        (fun k hk => by
          have hk' : k < h := by simpa [bitsOfFin_length] using hk
          simpa [bitsOfFin, cBit, r, add_zero] using (qmaCoinEquiv_testBit_r2 hw u p t hk').symm)
        rf3 hrf3_st2
      dsimp only at h4
      have hrf4_st1 : ∀ j : Fin q, rf4 (4 + j.val) =
          (evalCircuitPath C 1 (qmaInitSt x adv w anc (u t)) (bitsOfFin h (p t).1)).2.val.testBit j.val :=
        fun j => by
          change evalRegProg xBit cBit (compileQuantumPath (4 + q) (t.val * s + w + h) C 0) rf3 (4 + j.val) = _
          rw [h4.2.2 (4 + j.val) (by omega) (by omega) (Or.inl (by omega))]
          exact h3.1 j
      have hrf4_st2 : ∀ j : Fin q, rf4 (4 + q + j.val) =
          (evalCircuitPath C 1 (qmaInitSt x adv w anc (u (cycNext K (by omega) t)))
            (bitsOfFin h (p t).2)).2.val.testBit j.val := h4.1
      have h5 := andBitTrueProg_spec xBit cBit (idx := 4 + (n + adv.length)) (by omega) rf4
      have h6 := andEqRangeProg_spec xBit cBit 4 (4 + q) (by omega) (by omega) q rf5
      dsimp only at h5 h6
      have h0_4 : rf4 0 = rf 0 :=
        calc rf4 0 = rf3 0 := h4.2.2 0 (by decide) (by decide) (Or.inl (by omega))
          _ = rf2 0 := h3.2.2 0 (by decide) (by decide) (Or.inl (by omega))
          _ = rf1 0 := h2.2 0 (Or.inl (by omega))
          _ = rf 0 := h1.2 0 (Or.inl (by omega))
      have h1_2 : rf2 1 = rf 1 :=
        (h2.2 1 (Or.inl (by omega))).trans (h1.2 1 (Or.inl (by omega)))
      refine ⟨?_, ?_⟩
      · change evalRegProg xBit cBit (andEqRangeProg 4 (4 + q) q) rf5 0 = _
        rw [h6.1, show rf5 0 = (rf4 0 && rf4 (4 + (n + adv.length))) from h5.1, h0_4]
        have hout_idx : n + adv.length < q := by omega
        have hout : rf4 (4 + (n + adv.length)) =
            (evalCircuitPath C 1 (qmaInitSt x adv w anc (u t))
              (bitsOfFin h (p t).1)).2.val.testBit (n + adv.length) := hrf4_st1 ⟨n + adv.length, hout_idx⟩
        rw [hout, Bool.and_assoc]; congr 1
        apply Bool.eq_iff_iff.mpr
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨hbit, hall⟩
          refine ⟨Fin.ext (Nat.eq_of_testBit_eq fun j => ?_), hbit⟩
          by_cases hj : j < q
          · have hj5 := hall j hj
            rw [show rf5 (4 + j) = rf4 (4 + j) from h5.2.2 (4 + j) (by omega),
              show rf5 (4 + q + j) = rf4 (4 + q + j) from h5.2.2 (4 + q + j) (by omega),
              hrf4_st1 ⟨j, hj⟩, hrf4_st2 ⟨j, hj⟩] at hj5
            exact hj5
          · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (evalCircuitPath _ _ _ _).2.isLt
                (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hj))),
              Nat.testBit_lt_two_pow (lt_of_lt_of_le (evalCircuitPath _ _ _ _).2.isLt
                (Nat.pow_le_pow_right (by omega) (Nat.le_of_not_lt hj)))]
        · rintro ⟨heq, hbit⟩
          refine ⟨hbit, fun j hj => ?_⟩
          rw [show rf5 (4 + j) = rf4 (4 + j) from h5.2.2 (4 + j) (by omega),
            show rf5 (4 + q + j) = rf4 (4 + q + j) from h5.2.2 (4 + q + j) (by omega),
            hrf4_st1 ⟨j, hj⟩, hrf4_st2 ⟨j, hj⟩, heq]
      · change evalRegProg xBit cBit (andEqRangeProg 4 (4 + q) q) rf5 1 = _
        calc evalRegProg xBit cBit (andEqRangeProg 4 (4 + q) q) rf5 1 = rf5 1 := h6.2.1
          _ = rf4 1 := h5.2.1
          _ = (rf3 1 ^^ decide ((evalCircuitPath C 1 (qmaInitSt x adv w anc (u (cycNext K (by omega) t)))
                (bitsOfFin h (p t).2)).1 = -1)) := h4.2.1
          _ = (rf2 1 ^^ decide ((evalCircuitPath C 1 (qmaInitSt x adv w anc (u t))
                (bitsOfFin h (p t).1)).1 = -1) ^^
              decide ((evalCircuitPath C 1 (qmaInitSt x adv w anc (u (cycNext K (by omega) t)))
                (bitsOfFin h (p t).2)).1 = -1)) := by rw [show rf3 1 = _ from h3.2.1]
          _ = (rf 1 ^^ _ ^^ _) := by rw [h1_2]
    have hpre_eval : ∀ (m : ℕ) (hm : m ≤ K),
        let rfM := evalRegProg xBit cBit ([.flip 0] ++ qmaSlicesPrefix V n m) (fun _ => false)
        (if rfM 0 then (if rfM 1 then (-1 : ℤ) else 1) else 0) =
          ∏ t : Fin m, feynPairTerm C (n + adv.length)
            (qmaInitSt x adv w anc (u ⟨t.val, by omega⟩))
            (qmaInitSt x adv w anc (u (cycNext K (by omega) ⟨t.val, by omega⟩)))
            (p ⟨t.val, by omega⟩).1 (p ⟨t.val, by omega⟩).2 := by
      intro m; induction m with
      | zero => intro _; simp [qmaSlicesPrefix, evalRegOp]
      | succ m ih =>
          intro hm
          let rfPrev := evalRegProg xBit cBit ([.flip 0] ++ qmaSlicesPrefix V n m) (fun _ => false)
          have hstep := hslice_eval ⟨m, hm⟩ rfPrev
          have hprev := ih (by omega)
          dsimp only at hstep ⊢
          change (if rfPrev 0 then if rfPrev 1 then (-1 : ℤ) else 1 else 0) = _ at hprev
          have hrf_eq : evalRegProg xBit cBit ([.flip 0] ++ qmaSlicesPrefix V n (m + 1)) (fun _ => false) =
              evalRegProg xBit cBit (qmaSliceProg V n m) rfPrev := by
            simp only [qmaSlicesPrefix, ← List.append_assoc, evalRegProg_append, rfPrev]
          rw [hrf_eq, Fin.prod_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [← hprev, hstep.1, hstep.2]
          dsimp only [feynPairTerm]
          let p₁ := evalCircuitPath C 1 (qmaInitSt x adv w anc (u ⟨m, hm⟩)) (bitsOfFin h (p ⟨m, hm⟩).1)
          let p₂ := evalCircuitPath C 1 (qmaInitSt x adv w anc (u (cycNext K (by omega) ⟨m, hm⟩)))
            (bitsOfFin h (p ⟨m, hm⟩).2)
          have hs1 := evalCircuitPath_sgn_abs C 1 (qmaInitSt x adv w anc (u ⟨m, hm⟩))
            (bitsOfFin h (p ⟨m, hm⟩).1) (Or.inl rfl)
          have hs2 := evalCircuitPath_sgn_abs C 1 (qmaInitSt x adv w anc (u (cycNext K (by omega) ⟨m, hm⟩)))
            (bitsOfFin h (p ⟨m, hm⟩).2) (Or.inl rfl)
          cases rfPrev 0 <;> cases rfPrev 1 <;>
            by_cases hok : p₁.2 = p₂.2 ∧ p₁.2.val.testBit (n + adv.length) = true <;>
            rcases hs1 with h1v | h1v <;> rcases hs2 with h2v | h2v <;>
            simp [p₁, p₂, h] at hok h1v h2v ⊢ <;>
            simp [hok, h1v, h2v]
    have hK := hpre_eval K (Nat.le_refl K)
    change (pathTerm (evalRegProg xBit cBit ([.flip 0] ++ qmaSlicesPrefix V n K) (fun _ => false) 0)
        (evalRegProg xBit cBit ([.flip 0] ++ qmaSlicesPrefix V n K) (fun _ => false) 1) : ℤ) = _
    rw [← hK]
    cases evalRegProg xBit cBit ([.flip 0] ++ qmaSlicesPrefix V n K) (fun _ => false) 0 <;>
      cases evalRegProg xBit cBit ([.flip 0] ++ qmaSlicesPrefix V n K) (fun _ => false) 1 <;> rfl
  have hsum_int : (sumPathTerms (qmaRegJob V n) x 0 (2 ^ numC) : ℤ) =
      (2 ^ numC : ℤ) + qmaIntTraceSum V x := by
    rw [sumPathTerms_eq_fin_sum, Nat.cast_sum]
    rw [← Equiv.sum_comp (qmaCoinEquiv w h K hw), Fintype.sum_prod_type]
    have hpt : ∀ u : Fin K → Fin (2 ^ w), ∀ p : Fin K → Fin (2 ^ h) × Fin (2 ^ h),
        (pathTerm (evalRegProg (fun j => x.getD j false)
            (fun j => (0 + (qmaCoinEquiv w h K hw (u, p)).val).testBit j)
            (qmaRegJob V n).prog (fun _ => false) 0)
          (evalRegProg (fun j => x.getD j false)
            (fun j => (0 + (qmaCoinEquiv w h K hw (u, p)).val).testBit j)
            (qmaRegJob V n).prog (fun _ => false) 1) : ℤ) =
          1 + ∏ t : Fin K, feynPairTerm C (n + adv.length)
            (qmaInitSt x adv w anc (u t)) (qmaInitSt x adv w anc (u (cycNext K (by omega) t)))
            (p t).1 (p t).2 := fun u p => by
      have h0 : (fun j => (0 + (qmaCoinEquiv w h K hw (u, p)).val).testBit j) =
          (fun j => (qmaCoinEquiv w h K hw (u, p)).val.testBit j) := funext fun j => by simp
      rw [h0]; exact hpath_eq u p
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hcard : ((2 ^ w) ^ K : ℤ) * ((2 ^ h * 2 ^ h) ^ K : ℤ) = (2 ^ numC : ℤ) := by
      have hn : (2 ^ w) ^ K * (2 ^ h * 2 ^ h) ^ K = 2 ^ numC := by
        rw [← Nat.pow_add, ← Nat.mul_pow, ← Nat.pow_add, ← Nat.pow_mul, Nat.mul_comm,
          show h + h = 2 * h by omega]
      exact_mod_cast hn
    rw [← hcard]; rfl
  have hthr_le : thrInt + 1 ≤ 2 ^ numC := by
    dsimp only [thrInt]; split_ifs with hh
    · have := Nat.one_le_two_pow (n := numC); omega
    · have hexp : h * K - K + 1 ≤ numC := by
        have hh1 : 1 ≤ h := by omega
        have h1 : h * K - K + 1 ≤ h * K := by
          have hle : K ≤ h * K := Nat.le_mul_of_pos_left K hh1; omega
        have h2 : h * K ≤ numC := by
          calc h * K = K * h := Nat.mul_comm h K
            _ ≤ K * (w + 2 * h) := Nat.mul_le_mul_left K (by omega)
        omega
      calc 2 ^ (h * K - K) + 1 ≤ 2 ^ (h * K - K) + 2 ^ (h * K - K) :=
            Nat.add_le_add_left Nat.one_le_two_pow _
        _ = 2 ^ (h * K - K + 1) := by rw [Nat.pow_succ', Nat.two_mul]
        _ ≤ 2 ^ numC := Nat.pow_le_pow_right (by omega) hexp
  have hinit_val : bitsToNatLE (qmaRegJob V n).initAcc = 2 ^ numC - (thrInt + 1) := by
    have hlt2 : 2 ^ numC - (thrInt + 1) < 2 ^ (numC + 2) := by
      rw [show numC + 2 = (numC + 1) + 1 by omega, Nat.pow_succ', Nat.pow_succ']
      have := Nat.one_le_two_pow (n := numC); omega
    exact bitsToNatLE_natToBitsLE (numC + 2) _ hlt2
  have hiff : evalRegJob (qmaRegJob V n) x = true ↔ (thrInt : ℤ) < qmaIntTraceSum V x := by
    rw [hno.2, hinit_val]
    have hnumC : (qmaRegJob V n).numCoins = numC := rfl
    rw [hnumC]
    constructor
    · intro hle
      have hleZ : (2 ^ (numC + 1) : ℤ) ≤
          ((2 ^ numC - (thrInt + 1) : ℕ) : ℤ) + (sumPathTerms (qmaRegJob V n) x 0 (2 ^ numC) : ℤ) := by
        exact_mod_cast hle
      rw [hsum_int, Nat.cast_sub hthr_le] at hleZ
      have hpow : (2 ^ (numC + 1) : ℤ) = 2 * (2 ^ numC : ℤ) := by rw [pow_succ']
      push_cast at hleZ; omega
    · intro hgt
      have hleZ : (2 ^ (numC + 1) : ℤ) ≤
          ((2 ^ numC - (thrInt + 1) : ℕ) : ℤ) + (sumPathTerms (qmaRegJob V n) x 0 (2 ^ numC) : ℤ) := by
        rw [hsum_int, Nat.cast_sub hthr_le]
        have hpow : (2 ^ (numC + 1) : ℤ) = 2 * (2 ^ numC : ℤ) := by rw [pow_succ']
        push_cast; omega
      exact_mod_cast hleZ
  let E := circuitOp (wordPrepareGatesAux 0 (x ++ adv) ++ C) (singleBitMask q (n + adv.length))
  have hE : IsPOVMEffect E := circuitOp_isPOVMEffect _ _
  have hth := trace_pow_qma_threshold hE
  have hdec := V.decides x
  have htr_re : (E ^ K).trace.re = (1 / 2 : ℝ) ^ (h * K) * (qmaIntTraceSum V x : ℝ) :=
    qma_trace_pow_eq_int_feynman V x
  apply Bool.eq_iff_iff.mpr; rw [hiff]
  cases hLx : L x with
  | true =>
      simp only [iff_true]
      have hgtR : (1 / 2 : ℝ) ^ K < (1 / 2 : ℝ) ^ (h * K) * (qmaIntTraceSum V x : ℝ) := by
        rw [← htr_re]; exact hth.1 (hdec.1 hLx)
      by_cases hh : h = 0
      · simp only [thrInt, hh, ↓reduceIte, Nat.zero_mul, pow_zero, one_mul, Nat.cast_zero] at hgtR ⊢
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ K := by positivity
        have : (0 : ℝ) < (qmaIntTraceSum V x : ℝ) := hpos.trans hgtR
        exact_mod_cast this
      · simp only [thrInt, hh, ↓reduceIte]
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (h * K) := by positivity
        have hmul := mul_lt_mul_of_pos_right hgtR hpos2
        have hR : (1 / 2 : ℝ) ^ (h * K) * (qmaIntTraceSum V x : ℝ) * (2 : ℝ) ^ (h * K) =
            (qmaIntTraceSum V x : ℝ) := by
          rw [mul_right_comm, ← mul_pow]; norm_num
        have hL' : (1 / 2 : ℝ) ^ K * (2 : ℝ) ^ (h * K) = ((2 ^ (h * K - K) : ℕ) : ℝ) := by
          have hle : K ≤ h * K := Nat.le_mul_of_pos_left K (by omega)
          have hsub : K + (h * K - K) = h * K := by omega
          calc (1 / 2 : ℝ) ^ K * (2 : ℝ) ^ (h * K)
              = (1 / 2 : ℝ) ^ K * (2 : ℝ) ^ (K + (h * K - K)) := by rw [hsub]
            _ = ((1 / 2 : ℝ) * 2) ^ K * (2 : ℝ) ^ (h * K - K) := by
                rw [pow_add (2 : ℝ) K (h * K - K), ← mul_assoc, ← mul_pow]
            _ = ((2 ^ (h * K - K) : ℕ) : ℝ) := by push_cast; norm_num
        rw [hL', hR] at hmul; exact_mod_cast hmul
  | false =>
      simp only [Bool.false_eq_true, iff_false, not_lt]
      have hltR : (1 / 2 : ℝ) ^ (h * K) * (qmaIntTraceSum V x : ℝ) < (1 / 2 : ℝ) ^ K := by
        rw [← htr_re]; exact hth.2 (hdec.2 hLx)
      by_cases hh : h = 0
      · simp only [thrInt, hh, ↓reduceIte, Nat.zero_mul, pow_zero, one_mul, Nat.cast_zero] at hltR ⊢
        have hle1 : (1 / 2 : ℝ) ^ K ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
        have hlt1 : (qmaIntTraceSum V x : ℝ) < (1 : ℤ) := by push_cast; linarith
        have hltZ : qmaIntTraceSum V x < 1 := by exact_mod_cast hlt1
        omega
      · simp only [thrInt, hh, ↓reduceIte]
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (h * K) := by positivity
        have hmul := mul_lt_mul_of_pos_right hltR hpos2
        have hL' : (1 / 2 : ℝ) ^ (h * K) * (qmaIntTraceSum V x : ℝ) * (2 : ℝ) ^ (h * K) =
            (qmaIntTraceSum V x : ℝ) := by
          rw [mul_right_comm, ← mul_pow]; norm_num
        have hR : (1 / 2 : ℝ) ^ K * (2 : ℝ) ^ (h * K) = ((2 ^ (h * K - K) : ℕ) : ℝ) := by
          have hle : K ≤ h * K := Nat.le_mul_of_pos_left K (by omega)
          have hsub : K + (h * K - K) = h * K := by omega
          calc (1 / 2 : ℝ) ^ K * (2 : ℝ) ^ (h * K)
              = (1 / 2 : ℝ) ^ K * (2 : ℝ) ^ (K + (h * K - K)) := by rw [hsub]
            _ = ((1 / 2 : ℝ) * 2) ^ K * (2 : ℝ) ^ (h * K - K) := by
                rw [pow_add (2 : ℝ) K (h * K - K), ← mul_assoc, ← mul_pow]
            _ = ((2 ^ (h * K - K) : ℕ) : ℝ) := by push_cast; norm_num
        rw [hL', hR] at hmul
        have hltZ : qmaIntTraceSum V x < ((2 ^ (h * K - K) : ℕ) : ℤ) := by exact_mod_cast hmul
        omega

/-- **Clocked `YQP*/poly ⊆ InClockedPSPACEPoly` (`clocked_yqpStarPoly_subset_pspacePoly`):**
Direct corollary of `yqpStarPoly_subset_qmaPoly` (`doi:10.1137/110856939`) and
`clocked_qmaPoly_subset_pspacePoly`. -/
theorem clocked_yqpStarPoly_subset_pspacePoly {L : Word → Bool} (hL : InYQPStarPoly L) :
    InClockedPSPACEPoly L :=
  clocked_qmaPoly_subset_pspacePoly (yqpStarPoly_subset_qmaPoly hL)

/-- **Clocked Aaronson (*CCC* 2006, `doi:10.1109/ccc.2006.36`) `QMA/qpoly` De-Merlinization &
`InClockedPSPACEPoly` Theorem (`clocked_aaronson06_qma_qpoly_deMerlinization_theorem`):**
Re-anchors `aaronson06_qma_qpoly_deMerlinization_theorem` onto the genuine clocked
`InClockedPSPACEPoly` class, combining:
1. Mixed-to-pure advice purification for `QMA/qpoly`;
2. `QMA/poly ⊆ InClockedPSPACEPoly` and `YQP*/poly ⊆ InClockedPSPACEPoly`;
3. `PP/poly ⊆ InClockedPSPACEPoly` and `BQP/qpoly ⊆ InClockedPSPACEPoly`;
4. Uniform `PSPACE ⊆ InClockedPSPACEPoly` and the Shannon advice-entropy non-collapse witness
   `∃ L, ¬ InClockedPSPACEPoly L`;
5. `APTIME` complement closure (`aptime_pspace_simulations.2.2`). -/
theorem clocked_aaronson06_qma_qpoly_deMerlinization_theorem :
    (∀ L : Word → Bool, InQMAQPoly L → ∃ V : QMAQPolyVerifier L, ∀ n, ∃ ψ, V.adviceState n = pureProj ψ) ∧
    (∀ L : Word → Bool, InQMAPoly L → InClockedPSPACEPoly L) ∧
    (∀ L : Word → Bool, InYQPStarPoly L → InClockedPSPACEPoly L) ∧
    (∀ L : Word → Bool, InPPPoly L → InClockedPSPACEPoly L) ∧
    (∀ L : Word → Bool, InBQPQPoly L → InClockedPSPACEPoly L) ∧
    (∀ L : Word → Bool, PSPACE L → InClockedPSPACEPoly L) ∧
    (∃ L : Word → Bool, ¬ InClockedPSPACEPoly L) ∧
    (∀ L : Word → Bool, APTIME L → APTIME (fun x => !L x)) :=
  ⟨fun _ h => qmaQPoly_pure_advice_simulation h,
   fun _ h => clocked_qmaPoly_subset_pspacePoly h,
   fun _ h => clocked_yqpStarPoly_subset_pspacePoly h,
   fun _ h => clocked_ppPoly_subset_pspacePoly h,
   fun _ h => clocked_bqpQPoly_subset_pspacePoly h,
   fun _ h => pspace_subset_inClockedPSPACEPoly h,
   exists_not_inClockedPSPACEPoly,
   aptime_pspace_simulations.2.2⟩

/-- **Unified Clocked Fortune '79, `GJS76`, and `InClockedPSPACEPoly` Repair Summary
(`clocked_fortune79_gjs76_pspacePoly_repair_summary`):**
Packages the complete clocked Fortune '79 (`doi:10.1137/0208034`) sparse/co-sparse/tally
hardness collapse theorems and `GJS76` clocked `InBM_NP` repair (`PNP.ClockedFortune79RepairCore`)
together with the unclocked `InPSPACEPoly` refutation (`ad_unclocked_inPSPACEPoly_collapses_all`)
and the complete `clocked_aaronson06_qma_qpoly_deMerlinization_theorem` (`doi:10.1109/ccc.2006.36`,
`doi:10.1137/110856939`). -/
theorem clocked_fortune79_gjs76_pspacePoly_repair_summary :
    (∀ L : Word → Bool, InPSPACEPoly L) ∧
    (type_of% @gjs76_unclocked_npVerifier_collapses_all) ∧
    (type_of% @bmClockedFortune79World_non_collapsed) ∧
    (type_of% @exists_not_clockedPolyManyOneReduces_to_singletonNil) ∧
    (type_of% @clocked_fortune79_sparse_conp_hard_implies_p_eq_np) ∧
    (type_of% @clocked_fortune79_cosparse_np_hard_implies_p_eq_np) ∧
    (type_of% @clocked_fortune79_tally_np_or_conp_hard_implies_p_eq_np) ∧
    (type_of% @bm_fortune79_sparse_conp_hard_implies_p_eq_np) ∧
    (type_of% @gjs76_clocked_inBM_NP_and_reductions) ∧
    (type_of% @clocked_aaronson06_qma_qpoly_deMerlinization_theorem) :=
  ⟨ad_unclocked_inPSPACEPoly_collapses_all,
   @gjs76_unclocked_npVerifier_collapses_all,
   bmClockedFortune79World_non_collapsed,
   exists_not_clockedPolyManyOneReduces_to_singletonNil,
   @clocked_fortune79_sparse_conp_hard_implies_p_eq_np,
   @clocked_fortune79_cosparse_np_hard_implies_p_eq_np,
   @clocked_fortune79_tally_np_or_conp_hard_implies_p_eq_np,
   @bm_fortune79_sparse_conp_hard_implies_p_eq_np,
   gjs76_clocked_inBM_NP_and_reductions,
   clocked_aaronson06_qma_qpoly_deMerlinization_theorem⟩

end PNP.ClockedFortune79AndPSPACEPolyRepair
