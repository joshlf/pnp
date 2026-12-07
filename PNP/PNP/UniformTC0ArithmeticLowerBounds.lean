/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.HesseAllenderBarringtonUniformIMUL
import PNP.ModularBoundedArithSeparations
import PNP.SecondOrderBoundedArithHierarchy

/-!
# Constructive `TC⁰` Arithmetic Languages, `AC⁰`/`AC⁰[p]` Lower Bounds, & Completeness

This module builds directly on `PNP.SmallPrimeCRTAndLogTableCore`,
`PNP.BeameCookHooverTC0Division`, and `PNP.HesseAllenderBarringtonUniformIMUL` to formalize the
canonical `TC⁰` bit-query languages for `IMUL`, `POW`, `DIV`, and `MOD`, together with
unconditional `AC⁰`, `AC⁰[3]`, and `AC⁰[p]` separation and completeness theorems following Beame,
Cook, & Hoover (*SIAM J. Comput.* 15(4):994–1003, 1986, `doi:10.1137/0215070`), Hesse, Allender, &
Barrington (*J. Comput. System Sci.* 65(4):695–716, 2002, `doi:10.1016/S0022-0000(02)00025-9`),
Smolensky (*STOC* 1987), and Jeřábek (*Arch. Math. Logic* (2022),
`doi:10.1007/s00153-021-00810-6`):

1. **Constructive `TC⁰` Languages for `IMUL`, `POW`, `DIV`, and `MOD` (`Section 1`):**
   - Defines canonical bit-query languages `imulWord`, `powWord`, `divWord`, and `modWord`,
     compiles `imulTC0`, `powTC0`, and `divModTC0` into explicit single-output `TC0Circuit`
     families, and proves `uniformTC0_computes_imul_pow_div`.
2. **Unconditional `AC⁰`/`AC⁰[p]` Lower Bounds & `TC⁰`-Arithmetic Completeness (`Section 2`):**
   - Proves `ProjReduces` downward closure for `AC0Circuit` (`inAC0_3_of_projReduces`) and
     unified positive-projection Hamming-weight bit reductions to `MAJ` inside `AC0ModPCircuit`,
     yielding `parity_projReduces_imul`, `parity_projReduces_div`, `parity_projReduces_mod`,
     `imul_not_in_ac0`, `div_not_in_ac0`, `imul_not_in_ac0ModP`, `div_not_in_ac0ModP`,
     `mod_not_in_ac0ModP`, and `div_and_majority_complete_for_tc0_arith`.

All definitions and proofs rely solely on Lean's standard axioms
(`propext`, `Quot.sound`, `Classical.choice`).
-/

namespace PNP.UniformTC0ArithmeticLowerBounds

open PNP.OracleCircuit (Word lookup)
open PNP.ConstructiveKarpLipton (wordsOfLen mem_wordsOfLen_iff)
open PNP.ThresholdAndNaturalProofsFrontier (TC0GateOp TC0Circuit tc0EvalGates tc0Depths tc0GateDepth
  intSum intSum_cons ltfWireSum InTC0 InAC0_3 parity_not_in_AC0_3)
open PNP.AllenderKouckyTC0Amplification (WireSrc evalWireSrcWord TC0MultiCircuit appendTC0Subcircuit
  appendTC0Subcircuit_valid appendTC0Subcircuit_eval appendTC0Subcircuit_depths
  appendTC0Subcircuit_bounds)
open PNP.AlogtimeAndBFVP (BitProj evalProjList evalProjList_length lookup_evalProjList ProjReduces)
open PNP.AC0ParityLowerBound (AC0GateOp AC0Circuit ac0EvalGates ac0Depths ac0GateDepth parityWord)
open PNP.SmallPrimeCRTAndLogTableCore
open PNP.BeameCookHooverTC0Division
open PNP.HesseAllenderBarringtonUniformIMUL
open PNP.ModularBoundedArith (AC0ModPCircuit wordToFin lookup_eq_wordToFin modQFin majFin
  hammingWeight hammingWeight_wordToFin maj_not_in_ac0ModP)
open PNP.SecondOrderBoundedArith (InAC0NoXor inAC0NoXor_to_ac0Circuit)

/-! ## Section 1: Constructive `TC⁰` Languages for `IMUL`, `POW`, `DIV`, and `MOD` -/

private theorem any_lookup_eq_decide_pos_bitsToNat (x : Word) (off len : Nat) :
    ((List.range len).any fun j => lookup x (off + j)) =
      decide (0 < bitsToNat ((x.drop off).take len)) := by
  apply Bool.eq_iff_iff.mpr; rw [any_range_eq_decide, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj, hlu⟩
    have htb : (bitsToNat ((x.drop off).take len)).testBit j = true := by
      rw [← show smallDecodeNat x off len = bitsToNat ((x.drop off).take len) from rfl,
        testBit_smallDecodeNat x off len j hj]; exact hlu
    by_contra h0; have hzero : bitsToNat ((x.drop off).take len) = 0 := by omega
    rw [hzero, Nat.zero_testBit] at htb; cases htb
  · intro hpos
    have hne : bitsToNat ((x.drop off).take len) ≠ 0 := by omega
    have hlt : bitsToNat ((x.drop off).take len) < 2 ^ len := smallDecodeNat_lt x off len
    by_contra hno
    have hzero : bitsToNat ((x.drop off).take len) = 0 := by
      apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit]
      by_cases hj : j < len
      · rw [← show smallDecodeNat x off len = bitsToNat ((x.drop off).take len) from rfl,
          testBit_smallDecodeNat x off len j hj]
        cases hlu : lookup x (off + j) with
        | false => rfl
        | true => exact False.elim (hno ⟨j, hj, hlu⟩)
      · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) (by omega)))
    exact hne hzero

/-- Compiles a multi-output `TC0MultiCircuit` `C` into a single-output `TC0Circuit` answering
one-hot bit-selector queries on `C.outputs[qOff .. qOff + qLen)` with optional non-zero guard. -/
private def wrapMultiTC0Query (n : Nat) (C : TC0MultiCircuit) (qOff qLen selOff gOff gLen : Nat)
    (useGuard : Bool) : TC0Circuit :=
  let stC := appendTC0Subcircuit (inputTC0Layer n) C fun j => .wire j
  let gGate : TC0GateOp :=
    if useGuard then .ltf ((List.range gLen).map (gOff + ·)) (List.replicate gLen 1) 1
    else .ltf [] [] 0
  let stG := appendLTFLayer stC.1 [gGate]
  let gWire := stG.2.getD 0 0
  let stAnd := appendLTFLayer stG.1 ((List.range qLen).map fun b =>
    .ltf [stC.2.getD (qOff + b) 0, selOff + b, gWire] [1, 1, 1] 3)
  let stOr := appendLTFLayer stAnd.1 [.ltf stAnd.2 (List.replicate qLen 1) 1]
  { varCount := n, gates := stOr.1, output := stOr.2.getD 0 0 }

private theorem wrapMultiTC0Query_spec (n D : Nat) (C : TC0MultiCircuit)
    (qOff qLen selOff gOff gLen : Nat) (useGuard : Bool)
    (hC_wf : C.WellFormed) (hvc : C.varCount ≤ n) (hq : qOff + qLen ≤ C.outputs.length)
    (hC_dp : C.depth ≤ D) (hC_wt : C.maxAbsWeight ≤ 1)
    (hsel : selOff + qLen ≤ n) (hg : useGuard = true → gOff + gLen ≤ n) :
    let Q := wrapMultiTC0Query n C qOff qLen selOff gOff gLen useGuard
    Q.WellFormed ∧ Q.varCount = n ∧ Q.depth ≤ max D 1 + 2 ∧
    Q.gates.length = n + C.varCount + C.gates.length + qLen + 2 ∧ Q.maxAbsWeight ≤ 1 ∧
    ∀ x : Word, x.length = n →
      Q.eval x =
        ((if useGuard then decide (0 < bitsToNat ((x.drop gOff).take gLen)) else true) &&
          (List.range qLen).any fun b =>
            lookup x (selOff + b) && lookup (C.eval (x.take C.varCount)) (qOff + b)) := by
  dsimp only [wrapMultiTC0Query]
  obtain ⟨hi_len, hi_val, hi_dp, _, hi_wt, hi_ev⟩ := inputTC0Layer_spec n
  let pre := inputTC0Layer n
  let stC := appendTC0Subcircuit pre C fun j => .wire j
  have hc_val := appendTC0Subcircuit_valid n pre C (fun j => .wire j) hi_val hC_wf
    fun j hj => by dsimp only [WireSrc.valid]; rw [hi_len]; omega
  have hc_dp := appendTC0Subcircuit_depths n 0 D pre C (fun j => .wire j) (by rw [hi_len])
    (fun w _ => tc0Depths_getD_le_of_mem_le pre 0 hi_dp w)
    (fun d hd => le_trans (hi_dp d hd) (Nat.zero_le D)) (by omega) fun j hj => by omega
  have hc_bd := appendTC0Subcircuit_bounds pre C (fun j => .wire j)
  have hc_ev := appendTC0Subcircuit_eval pre C (fun j => .wire j) hC_wf fun j hj => by dsimp only; rw [hi_len]; omega
  have hc_len : stC.1.length = n + C.varCount + C.gates.length := by rw [hc_val.2.2.1, hi_len]
  have hc_wt : (TC0MultiCircuit.mk n stC.1 []).maxAbsWeight ≤ 1 := by
    have h1 : (TC0MultiCircuit.mk n stC.1 []).maxAbsWeight = (TC0MultiCircuit.mk 0 stC.1 stC.2).maxAbsWeight := rfl
    have h2 : (TC0MultiCircuit.mk 0 pre []).maxAbsWeight = 0 := hi_wt
    rw [h1, hc_bd.1, h2]; exact max_le (Nat.zero_le 1) hC_wt
  let gGate : TC0GateOp :=
    if useGuard then .ltf ((List.range gLen).map (gOff + ·)) (List.replicate gLen 1) 1 else .ltf [] [] 0
  let stG := appendLTFLayer stC.1 [gGate]
  have hG := appendLTFLayer_spec n 0 D 1 1 stC.1 [gGate] hc_val.2.1 hc_dp.2 hc_wt fun g hgm => by
    rw [List.mem_singleton.mp hgm]; dsimp only [gGate]; split_ifs with hu
    · refine ⟨_, _, _, rfl, by simp, fun w hw => ?_, fun w hw => ?_, fun wt hwt => ?_⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
        have := List.mem_range.mp hj; have := hg hu; rw [hc_len]; omega
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
        have := List.mem_range.mp hj; have := hg hu; exact hc_dp.1 (gOff + j) (by omega)
      · rw [(List.mem_replicate.mp hwt).2]; decide
    · exact ⟨[], [], 0, rfl, rfl, fun _ h => (by cases h), fun _ h => (by cases h), fun _ h => (by cases h)⟩
  obtain ⟨hG_len, hG_olen, hG_val, hG_dp, _, _, hG_wt, hG_ev⟩ := hG
  have hG_wt' : (TC0MultiCircuit.mk n stG.1 []).maxAbsWeight ≤ 1 := by
    simpa [TC0MultiCircuit.maxAbsWeight, max_self] using hG_wt
  let andGates := (List.range qLen).map fun b =>
    TC0GateOp.ltf [stC.2.getD (qOff + b) 0, selOff + b, stG.2.getD 0 0] [1, 1, 1] 3
  let stAnd := appendLTFLayer stG.1 andGates
  have hA := appendLTFLayer_spec n (max D 1) (max D 1) 1 1 stG.1 andGates hG_val hG_dp hG_wt' fun g hgm => by
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hgm; have hb' := List.mem_range.mp hb
    refine ⟨_, _, _, rfl, rfl, fun w hw => ?_, fun w _ => tc0Depths_getD_le_of_mem_le stG.1 (max D 1) hG_dp w,
      fun wt hwt => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hwt
        rcases hwt with rfl | rfl | rfl <;> decide⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · have hlt_o : qOff + b < stC.2.length := by rw [hc_val.2.2.2]; omega
      rw [List.getD_eq_getElem _ 0 hlt_o]
      have h1 : stC.2[qOff + b] < stC.1.length := hc_val.1 _ (List.getElem_mem hlt_o)
      have h2 : stG.1.length = stC.1.length + 1 := hG_len; omega
    · have h2 : stG.1.length = stC.1.length + 1 := hG_len; rw [h2, hc_len]; omega
    · rw [List.getD_eq_getElem _ 0 (by rw [hG_olen]; simp)]
      dsimp only [stG, appendLTFLayer]; simp
  obtain ⟨hA_len, hA_olen, hA_val, hA_dp, _, _, hA_wt, hA_ev⟩ := hA
  have hA_dp' : ∀ d ∈ tc0Depths stAnd.1, d ≤ max D 1 + 1 := fun d hd =>
    le_trans (hA_dp d hd) (max_le (Nat.le_succ _) (Nat.le_refl _))
  have hA_wt' : (TC0MultiCircuit.mk n stAnd.1 []).maxAbsWeight ≤ 1 := by
    simpa [TC0MultiCircuit.maxAbsWeight, max_self] using hA_wt
  let stOr := appendLTFLayer stAnd.1 [.ltf stAnd.2 (List.replicate qLen 1) 1]
  have hO := appendLTFLayer_spec n (max D 1 + 1) (max D 1 + 1) 1 1 stAnd.1
    [.ltf stAnd.2 (List.replicate qLen 1) 1] hA_val hA_dp' hA_wt' fun g hgm => by
    rw [List.mem_singleton.mp hgm]
    refine ⟨_, _, _, rfl, by rw [show stAnd.2.length = andGates.length from hA_olen]; simp [andGates],
      fun w hw => ?_, fun w _ => tc0Depths_getD_le_of_mem_le stAnd.1 (max D 1 + 1) hA_dp' w,
      fun wt hwt => by rw [(List.mem_replicate.mp hwt).2]; decide⟩
    dsimp only [stAnd, appendLTFLayer] at hw
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
    have := List.mem_range.mp hj; rw [hA_len]; omega
  obtain ⟨hO_len, _, hO_val, hO_dp, _, _, hO_wt, hO_ev⟩ := hO
  have hO_dp' : ∀ d ∈ tc0Depths stOr.1, d ≤ max D 1 + 2 := fun d hd =>
    le_trans (hO_dp d hd) (max_le (Nat.le_succ _) (Nat.le_refl _))
  have hOut_lt : stOr.2.getD 0 0 < stOr.1.length := by dsimp only [stOr, appendLTFLayer]; simp
  refine ⟨⟨hOut_lt, hO_val⟩, rfl, depth_le_of_mem_le _ _ hO_dp', ?_, ?_, fun x hx => ?_⟩
  · rw [hO_len, hA_len, hG_len, hc_len]; simp [andGates]; omega
  · exact le_trans hO_wt (max_le (Nat.le_refl 1) (Nat.le_refl 1))
  · have h_in_pre : ∀ j < n, lookup (tc0EvalGates x pre []) j = lookup x j := fun j hj => by
      rw [hi_ev x]; dsimp only [lookup]
      rw [List.getElem?_eq_getElem (by simp [hj]), List.getElem_map, List.getElem_range]; rfl
    have h_take : evalWireSrcWord x (tc0EvalGates x pre []) C.varCount (fun j => .wire j) =
        x.take C.varCount := by
      apply List.ext_getElem (by simp [evalWireSrcWord, hx, hvc])
      intro i h1 _
      simp only [evalWireSrcWord, List.getElem_map, List.getElem_range, List.getElem_take]
      have hi_n : i < n := lt_of_lt_of_le (by simpa [evalWireSrcWord] using h1) hvc
      dsimp only [WireSrc.eval]; rw [h_in_pre i hi_n]; dsimp only [lookup]
      rw [List.getElem?_eq_getElem (by omega)]; rfl
    have hG_wire : lookup (tc0EvalGates x stG.1 []) (stG.2.getD 0 0) =
        if useGuard then decide (0 < bitsToNat ((x.drop gOff).take gLen)) else true := by
      rw [(hG_ev x).2 0 (by simp)]; dsimp only [gGate]; split_ifs with hu
      · simp only [List.getElem_cons_zero, TC0GateOp.eval]
        have hls := ltfWireSum_pos_ones (tc0EvalGates x stC.1 []) ((List.range gLen).map (gOff + ·))
        simp only [List.length_map, List.length_range] at hls; rw [hls, List.countP_map]
        have hcon : (List.range gLen).countP (lookup (tc0EvalGates x stC.1 []) ∘ (gOff + ·)) =
            (List.range gLen).countP fun j => lookup x (gOff + j) :=
          countP_range_congr gLen fun j hj => by
            dsimp only [Function.comp_def]
            have hlt_n : gOff + j < n := by have := hg hu; omega
            rw [(hc_ev x).1 (gOff + j) (by rw [hi_len]; exact hlt_n), h_in_pre _ hlt_n]
        rw [hcon, ← any_lookup_eq_decide_pos_bitsToNat]
        apply Bool.eq_iff_iff.mpr; rw [decide_eq_true_eq, List.any_eq_true]
        exact ⟨fun h1 => List.countP_pos_iff.mp (by omega),
          fun ⟨j, hj, hlu⟩ => by
            have hpos : 0 < (List.range gLen).countP fun j => lookup x (gOff + j) :=
              List.countP_pos_iff.mpr ⟨j, hj, hlu⟩
            omega⟩
      · rfl
    have hA_wire : ∀ b < qLen, lookup (tc0EvalGates x stAnd.1 []) (stAnd.2.getD b 0) =
        (lookup (C.eval (x.take C.varCount)) (qOff + b) && lookup x (selOff + b) &&
          (if useGuard then decide (0 < bitsToNat ((x.drop gOff).take gLen)) else true)) := fun b hb => by
      rw [(hA_ev x).2 b (by simp [andGates, hb])]
      simp only [andGates, List.getElem_map, List.getElem_range, TC0GateOp.eval]
      have hlt_o : qOff + b < stC.2.length := by rw [hc_val.2.2.2]; omega
      have h1 : lookup (tc0EvalGates x stG.1 []) (stC.2.getD (qOff + b) 0) =
          lookup (C.eval (x.take C.varCount)) (qOff + b) := by
        rw [List.getD_eq_getElem _ 0 hlt_o, (hG_ev x).1 _ (hc_val.1 _ (List.getElem_mem hlt_o))]
        have hm := congrArg (fun l => lookup l (qOff + b)) (hc_ev x).2
        rw [h_take] at hm; rw [← hm]; dsimp only [lookup]
        rw [List.getElem?_map, List.getElem?_eq_getElem hlt_o]; rfl
      have h2 : lookup (tc0EvalGates x stG.1 []) (selOff + b) = lookup x (selOff + b) := by
        rw [(hG_ev x).1 _ (by rw [hc_len]; omega),
          (hc_ev x).1 _ (by rw [hi_len]; omega), h_in_pre _ (by omega)]
      have hsum : ltfWireSum (tc0EvalGates x stG.1 [])
          [stC.2.getD (qOff + b) 0, selOff + b, stG.2.getD 0 0] [1, 1, 1] =
          (if lookup (C.eval (x.take C.varCount)) (qOff + b) then (1 : Int) else 0) +
          (if lookup x (selOff + b) then 1 else 0) +
          (if (if useGuard then decide (0 < bitsToNat ((x.drop gOff).take gLen)) else true) then 1 else 0) := by
        simp only [ltfWireSum, List.zip_cons_cons, List.zip_nil_right, intSum, List.foldl_cons,
          List.foldl_nil, h1, h2, hG_wire]; omega
      rw [hsum]
      cases lookup (C.eval (x.take C.varCount)) (qOff + b) <;> cases lookup x (selOff + b) <;>
        cases (if useGuard then decide (0 < bitsToNat ((x.drop gOff).take gLen)) else true) <;> rfl
    dsimp only [TC0Circuit.eval]; rw [(hO_ev x).2 0 (by simp)]
    simp only [List.getElem_cons_zero, TC0GateOp.eval]
    have hls := ltfWireSum_pos_ones (tc0EvalGates x stAnd.1 []) stAnd.2
    rw [show stAnd.2.length = qLen by rw [show stAnd.2.length = andGates.length from hA_olen]; simp [andGates]] at hls
    rw [hls]
    have hcnt_eq : stAnd.2.countP (lookup (tc0EvalGates x stAnd.1 [])) =
        (List.range qLen).countP fun b =>
          (if useGuard then decide (0 < bitsToNat ((x.drop gOff).take gLen)) else true) &&
            (lookup x (selOff + b) && lookup (C.eval (x.take C.varCount)) (qOff + b)) := by
      have hmap : stAnd.2 = (List.range qLen).map fun b => stAnd.2.getD b 0 := by
        apply List.ext_getElem (by rw [show stAnd.2.length = andGates.length from hA_olen]; simp [andGates])
        intro i hi1 _; rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem _ 0 hi1]
      rw [hmap, List.countP_map]
      apply countP_range_congr qLen; intro b hb
      dsimp only [Function.comp_def]; rw [hA_wire b hb]
      cases lookup (C.eval (x.take C.varCount)) (qOff + b) <;> cases lookup x (selOff + b) <;>
        cases (if useGuard then decide (0 < bitsToNat ((x.drop gOff).take gLen)) else true) <;> rfl
    rw [hcnt_eq]; apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, Bool.and_eq_true, List.any_eq_true]
    exact ⟨fun h1 => by
        have hpos : 0 < (List.range qLen).countP fun b =>
            (if useGuard then decide (0 < bitsToNat ((x.drop gOff).take gLen)) else true) &&
              (lookup x (selOff + b) && lookup (C.eval (x.take C.varCount)) (qOff + b)) := by omega
        obtain ⟨b, hb, hbt⟩ := List.countP_pos_iff.mp hpos
        simp only [Bool.and_eq_true] at hbt; exact ⟨hbt.1, b, hb, by simp [hbt.2]⟩,
      fun ⟨hgv, b, hb, hbt⟩ => by
        have hpos : 0 < (List.range qLen).countP fun b =>
            (if useGuard then decide (0 < bitsToNat ((x.drop gOff).take gLen)) else true) &&
              (lookup x (selOff + b) && lookup (C.eval (x.take C.varCount)) (qOff + b)) :=
          List.countP_pos_iff.mpr ⟨b, hb, by simp [hgv, hbt]⟩
        omega⟩

/-- One-shot `InTC0` builder from a `wrapMultiTC0Query` circuit family (optionally constant `false`
for small `n < n₀`). -/
private theorem inTC0_of_wrapMultiQuery (L : Word → Bool) (n₀ D A k : Nat) (hA : 1 ≤ A)
    (C : Nat → TC0MultiCircuit) (qOff qLen selOff gOff gLen : Nat → Nat) (useGuard : Bool)
    (hspec : ∀ n, n₀ ≤ n →
      (C n).WellFormed ∧ (C n).varCount ≤ n ∧ qOff n + qLen n ≤ (C n).outputs.length ∧
      (C n).depth ≤ D ∧ (C n).maxAbsWeight ≤ 1 ∧ selOff n + qLen n ≤ n ∧
      (useGuard = true → gOff n + gLen n ≤ n) ∧
      n + (C n).varCount + (C n).gates.length + qLen n + 2 ≤ A * (n + 2) ^ k ∧
      ∀ x : Word, x.length = n →
        ((if useGuard then decide (0 < bitsToNat ((x.drop (gOff n)).take (gLen n))) else true) &&
          (List.range (qLen n)).any fun b =>
            lookup x (selOff n + b) && lookup ((C n).eval (x.take (C n).varCount)) (qOff n + b)) = L x)
    (hsmall : ∀ x : Word, x.length < n₀ → L x = false) :
    InTC0 L := by
  let fam (n : Nat) : TC0Circuit :=
    if n < n₀ then { varCount := n, gates := [.const false], output := 0 }
    else wrapMultiTC0Query n (C n) (qOff n) (qLen n) (selOff n) (gOff n) (gLen n) useGuard
  refine ⟨max D 1 + 2, A, k, fam, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_, fun n => ?_,
    fun n x hx => ?_⟩
  · dsimp only [fam]; split_ifs with hn
    · exact ⟨by simp, fun ⟨i, hi⟩ => by simp at hi; subst hi; rfl⟩
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, _, _⟩ := hspec n (by omega)
      exact (wrapMultiTC0Query_spec n D _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7).1
  · dsimp only [fam]; split_ifs <;> rfl
  · dsimp only [fam]; split_ifs with hn
    · exact Nat.zero_le _
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, _, _⟩ := hspec n (by omega)
      exact (wrapMultiTC0Query_spec n D _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7).2.2.1
  · dsimp only [fam]; split_ifs with hn
    · simp; exact Nat.mul_pos hA (Nat.pow_pos (by omega))
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, hsz, _⟩ := hspec n (by omega)
      rw [(wrapMultiTC0Query_spec n D _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7).2.2.2.1]; exact hsz
  · dsimp only [fam]; split_ifs with hn
    · exact Nat.zero_le _
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, _, _⟩ := hspec n (by omega)
      exact le_trans (wrapMultiTC0Query_spec n D _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7).2.2.2.2.1
        (Nat.mul_pos hA (Nat.pow_pos (by omega)))
  · have hlen : x.length = n := (mem_wordsOfLen_iff n x).mp hx
    dsimp only [fam]; split_ifs with hn
    · rw [hsmall x (by omega)]; rfl
    · obtain ⟨h1, h2, h3, h4, h5, h6, h7, _, hev⟩ := hspec n (by omega)
      rw [(wrapMultiTC0Query_spec n D _ _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 h7).2.2.2.2.2 x hlen, hev x hlen]

/-- Canonical `IMUL` bit-query language (`k = ⌊√(n/2)⌋` `k`-bit factors in `x[0..k²)`, one-hot
selector in `x[k²..2k²)`). -/
def imulWord (x : Word) : Bool :=
  let k := Nat.sqrt (x.length / 2)
  (List.range (k * k)).any fun b =>
    lookup x (k * k + b) &&
      (iterProd ((List.range k).map fun i => bitsToNat ((x.drop (i * k)).take k))).testBit b

/-- Canonical `POW` bit-query language (`k = ⌊√(n/4)⌋`, `eW = bitWidth k`, base `X` in `x[0..k)`,
exponent `E` in `x[k..k+eW)`, one-hot selector in `x[k+eW..k+eW+k²)`). -/
def powWord (x : Word) : Bool :=
  if x.length < 4 then false
  else
    let k := Nat.sqrt (x.length / 4); let eW := bitWidth k
    (List.range (k * k)).any fun b =>
      lookup x (k + eW + b) && ((bitsToNat (x.take k)) ^ (bitsToNat ((x.drop k).take eW))).testBit b

/-- Canonical exact integer division `DIV` bit-query language (`m = ⌊n/3⌋`, `X` in `x[0..m)`,
`D` in `x[m..2m)`, one-hot selector in `x[2m..3m)`). -/
def divWord (x : Word) : Bool :=
  let m := x.length / 3; let X := bitsToNat (x.take m); let D := bitsToNat ((x.drop m).take m)
  decide (0 < D) && (List.range m).any fun b => lookup x (2 * m + b) && (X / D).testBit b

/-- Canonical exact integer remainder `MOD` bit-query language (`m = ⌊n/3⌋`, `X` in `x[0..m)`,
`D` in `x[m..2m)`, one-hot selector in `x[2m..3m)`). -/
def modWord (x : Word) : Bool :=
  let m := x.length / 3; let X := bitsToNat (x.take m); let D := bitsToNat ((x.drop m).take m)
  decide (0 < D) && (List.range m).any fun b => lookup x (2 * m + b) && (X % D).testBit b

/-- `imulWord ∈ InTC0` (depth `≤ 32`, unit weights `≤ 1`, explicit `O(n¹⁰)` gates). -/
theorem imulWord_in_tc0 : InTC0 imulWord := by
  refine inTC0_of_wrapMultiQuery imulWord 0 30 (1024 ^ 5 * 8 ^ 10 + 4) 10 (by decide)
    (fun n => imulTC0 (Nat.sqrt (n / 2)) (Nat.sqrt (n / 2)))
    (fun _ => 0) (fun n => Nat.sqrt (n / 2) * Nat.sqrt (n / 2))
    (fun n => Nat.sqrt (n / 2) * Nat.sqrt (n / 2)) (fun _ => 0) (fun _ => 0) false (fun n _ => ?_)
    (fun _ h => by omega)
  set k := Nat.sqrt (n / 2); have hk : k * k ≤ n / 2 := Nat.sqrt_le (n / 2)
  have ⟨hwf, hvc, hol, hdp, hgl, hwt, hev⟩ := imulTC0_spec k k
  refine ⟨hwf, by omega, by omega, hdp, hwt, by omega, fun h => (by cases h), ?_, fun x hlen => ?_⟩
  · have hpow : (1024 * (k * k + 16) ^ 2) ^ 5 ≤ 1024 ^ 5 * 8 ^ 10 * (n + 2) ^ 10 := by
      calc (1024 * (k * k + 16) ^ 2) ^ 5 = 1024 ^ 5 * (k * k + 16) ^ 10 := by rw [Nat.mul_pow, ← Nat.pow_mul]
        _ ≤ 1024 ^ 5 * (8 * (n + 2)) ^ 10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 10)
        _ = 1024 ^ 5 * 8 ^ 10 * (n + 2) ^ 10 := by rw [Nat.mul_pow, Nat.mul_assoc]
    have hlin : n + k * k + k * k + 2 ≤ 4 * (n + 2) ^ 10 := by
      have : n + 2 ≤ (n + 2) ^ 10 := Nat.le_self_pow (by decide) (n + 2); omega
    rw [hvc, Nat.add_mul]; omega
  · dsimp only [imulWord]
    rw [hvc, hlen, show (if false = true then decide (0 < bitsToNat ((x.drop 0).take 0)) else true) = true from rfl,
      Bool.true_and, hev (x.take (k * k)) (by simp [hlen]; omega)]
    apply Bool.eq_iff_iff.mpr; simp only [any_range_eq_decide, Bool.and_eq_true]
    refine exists_congr fun b => and_congr_right fun hb => and_congr_right fun _ => ?_
    rw [Nat.zero_add, lookup_natToBits (k * k) _ b]; simp only [hb, ite_true]
    have hlist : ((List.range k).map fun i => bitsToNat (((x.take (k * k)).drop (i * k)).take k)) =
        ((List.range k).map fun i => bitsToNat ((x.drop (i * k)).take k)) := by
      apply List.map_congr_left; intro i hi; have hi' := List.mem_range.mp hi
      rw [List.drop_take, List.take_take, Nat.min_eq_left (by
        have : (i + 1) * k ≤ k * k := Nat.mul_le_mul_right k hi'; rw [Nat.add_mul, Nat.one_mul] at this; omega)]
    rw [hlist]

private theorem bitWidth_le_self {k : Nat} (hk : 1 ≤ k) : bitWidth k ≤ k := by
  have h1 : 2 ^ Nat.log 2 k ≤ k := Nat.pow_log_le_self 2 (by omega)
  have h2 : Nat.log 2 k < 2 ^ Nat.log 2 k := Nat.lt_two_pow_self
  dsimp only [bitWidth]; omega

/-- `powWord ∈ InTC0` (depth `≤ 36`, unit weights `≤ 1`, explicit `O(n¹²)` gates). -/
theorem powWord_in_tc0 : InTC0 powWord := by
  refine inTC0_of_wrapMultiQuery powWord 4 34 (4096 ^ 6 * 10 ^ 12 + 4) 12 (by decide)
    (fun n => powTC0 (Nat.sqrt (n / 4)) (2 ^ bitWidth (Nat.sqrt (n / 4)))
      (bitWidth (Nat.sqrt (n / 4))) (Nat.sqrt (n / 4) * Nat.sqrt (n / 4)))
    (fun _ => 0) (fun n => Nat.sqrt (n / 4) * Nat.sqrt (n / 4))
    (fun n => Nat.sqrt (n / 4) + bitWidth (Nat.sqrt (n / 4))) (fun _ => 0) (fun _ => 0) false
    (fun n hn => ?_) (fun x hx => by simp [powWord, hx])
  set k := Nat.sqrt (n / 4); set eW := bitWidth k
  have hk1 : 1 ≤ k := Nat.le_sqrt.mpr (by omega)
  have hkk : k * k ≤ n / 4 := Nat.sqrt_le (n / 4)
  have hew : eW ≤ k := bitWidth_le_self hk1
  have h2e : 2 ^ eW ≤ 2 * (k + 1) := two_pow_bitWidth_le k
  have hk_le : k ≤ k * k := Nat.le_mul_self k
  have ⟨hwf, hvc, hol, hdp, hgl, hwt, hev⟩ := powTC0_spec k (2 ^ eW) eW (k * k)
  refine ⟨hwf, by omega, by omega, hdp, hwt, by omega, fun h => (by cases h), ?_, fun x hlen => ?_⟩
  · have hmk : 2 ^ eW * k ≤ 4 * (k * k) := by
      have h1 := Nat.mul_le_mul_right k h2e
      have h2 : 2 * (k + 1) * k = 2 * (k * k) + 2 * k := by rw [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.mul_assoc]
      omega
    have hpow : (4096 * (k + eW + 2 ^ eW * k + 2 ^ eW + k * k + 16) ^ 2) ^ 6 ≤
        4096 ^ 6 * 10 ^ 12 * (n + 2) ^ 12 := by
      calc _ = 4096 ^ 6 * (k + eW + 2 ^ eW * k + 2 ^ eW + k * k + 16) ^ 12 := by rw [Nat.mul_pow, ← Nat.pow_mul]
        _ ≤ 4096 ^ 6 * (10 * (n + 2)) ^ 12 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 12)
        _ = 4096 ^ 6 * 10 ^ 12 * (n + 2) ^ 12 := by rw [Nat.mul_pow, Nat.mul_assoc]
    have hlin : n + (k + eW) + k * k + 2 ≤ 4 * (n + 2) ^ 12 := by
      have : n + 2 ≤ (n + 2) ^ 12 := Nat.le_self_pow (by decide) (n + 2); omega
    rw [hvc, Nat.add_mul]; omega
  · dsimp only [powWord]; simp only [hlen, show ¬ (n < 4) by omega, ite_false]
    have hdrop : (x.take (k + eW)).drop k = (x.drop k).take eW := by rw [List.drop_take, Nat.add_sub_cancel_left]
    have hE_le : bitsToNat ((x.take (k + eW)).drop k) ≤ 2 ^ eW := by
      rw [hdrop]; exact Nat.le_of_lt (smallDecodeNat_lt x k eW)
    rw [hvc, show (if false = true then decide (0 < bitsToNat ((x.drop 0).take 0)) else true) = true from rfl,
      Bool.true_and, hev (x.take (k + eW)) (by simp [hlen]; omega) hE_le, hdrop,
      List.take_take, Nat.min_eq_left (by omega)]
    apply Bool.eq_iff_iff.mpr; simp only [any_range_eq_decide, Bool.and_eq_true]
    refine exists_congr fun b => and_congr_right fun hb => and_congr_right fun _ => ?_
    rw [Nat.zero_add, lookup_natToBits (k * k) _ b]; simp only [hb, ite_true]; rfl

private theorem divOrModWord_in_tc0 (isMod : Bool) :
    InTC0 (if isMod then modWord else divWord) := by
  refine inTC0_of_wrapMultiQuery _ 0 123 (131072 ^ 6 * 2 ^ 24 + 4) 24 (by decide)
    (fun n => divModTC0 (n / 3)) (fun n => if isMod then n / 3 else 0) (fun n => n / 3)
    (fun n => 2 * (n / 3)) (fun n => n / 3) (fun n => n / 3) true (fun n _ => ?_) (fun _ h => by omega)
  set m := n / 3; have ⟨hwf, hvc, hol, hdp, hgl, hwt, hev⟩ := divModTC0_spec m
  have hq : (if isMod then m else 0) + m ≤ (divModTC0 m).outputs.length := by
    rw [hol]; cases isMod <;> simp <;> omega
  refine ⟨hwf, by omega, hq, hdp, hwt, by omega, fun _ => by omega, ?_, fun x hlen => ?_⟩
  · have hpow : (131072 * (m + 4) ^ 4) ^ 6 ≤ 131072 ^ 6 * 2 ^ 24 * (n + 2) ^ 24 := by
      calc _ = 131072 ^ 6 * (m + 4) ^ 24 := by rw [Nat.mul_pow, ← Nat.pow_mul]
        _ ≤ 131072 ^ 6 * (2 * (n + 2)) ^ 24 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 24)
        _ = 131072 ^ 6 * 2 ^ 24 * (n + 2) ^ 24 := by rw [Nat.mul_pow, Nat.mul_assoc]
    have hlin : n + 2 * m + m + 2 ≤ 4 * (n + 2) ^ 24 := by
      have : n + 2 ≤ (n + 2) ^ 24 := Nat.le_self_pow (by decide) (n + 2); omega
    rw [hvc, Nat.add_mul]; omega
  · have hdrop : (x.take (2 * m)).drop m = (x.drop m).take m := by rw [List.drop_take]; congr 1; omega
    have htake : (x.take (2 * m)).take m = x.take m := by rw [List.take_take, Nat.min_eq_left (by omega)]
    rw [hvc, show (if true = true then decide (0 < bitsToNat ((x.drop m).take m)) else true) =
      decide (0 < bitsToNat ((x.drop m).take m)) from rfl]
    by_cases hD : 0 < bitsToNat ((x.drop m).take m)
    · have hdm := hev (x.take (2 * m)) (by simp [hlen]; omega) (by rwa [hdrop])
      rw [htake, hdrop] at hdm
      cases isMod
      · change (decide (0 < bitsToNat ((x.drop m).take m)) && _) = divWord x
        dsimp only [divWord]; rw [hlen, show n / 3 = m from rfl]
        simp only [hD, decide_true, Bool.true_and, hdm, show (if false = true then m else 0) = 0 from rfl]
        apply Bool.eq_iff_iff.mpr; simp only [any_range_eq_decide, Bool.and_eq_true]
        refine exists_congr fun b => and_congr_right fun hb => and_congr_right fun _ => ?_
        rw [Nat.zero_add]; dsimp only [lookup]
        rw [List.getElem?_append_left (by rw [natToBits_length]; exact hb)]
        have hlt := lookup_natToBits m (bitsToNat (x.take m) / bitsToNat ((x.drop m).take m)) b
        simp only [hb, ite_true] at hlt; dsimp only [lookup] at hlt; rw [hlt]
      · change (decide (0 < bitsToNat ((x.drop m).take m)) && _) = modWord x
        dsimp only [modWord]; rw [hlen, show n / 3 = m from rfl]
        simp only [hD, decide_true, Bool.true_and, hdm, ite_true]
        apply Bool.eq_iff_iff.mpr; simp only [any_range_eq_decide, Bool.and_eq_true]
        refine exists_congr fun b => and_congr_right fun hb => and_congr_right fun _ => ?_
        dsimp only [lookup]
        rw [List.getElem?_append_right (by rw [natToBits_length]; omega), natToBits_length,
          Nat.add_sub_cancel_left]
        have hlt := lookup_natToBits m (bitsToNat (x.take m) % bitsToNat ((x.drop m).take m)) b
        simp only [hb, ite_true] at hlt; dsimp only [lookup] at hlt; rw [hlt]
    · have hDf : decide (0 < bitsToNat ((x.drop m).take m)) = false := decide_eq_false hD
      cases isMod
      · change (decide (0 < bitsToNat ((x.drop m).take m)) && _) = divWord x
        dsimp only [divWord]; rw [hlen, show n / 3 = m from rfl, hDf]; rfl
      · change (decide (0 < bitsToNat ((x.drop m).take m)) && _) = modWord x
        dsimp only [modWord]; rw [hlen, show n / 3 = m from rfl, hDf]; rfl

/-- Exact integer division `divWord` lies in `InTC0` (depth `≤ 125`, unit weights `≤ 1`). -/
theorem divWord_in_tc0 : InTC0 divWord := divOrModWord_in_tc0 false

/-- Exact integer remainder `modWord` lies in `InTC0` (depth `≤ 125`, unit weights `≤ 1`). -/
theorem modWord_in_tc0 : InTC0 modWord := divOrModWord_in_tc0 true

/-- **Constructive `TC⁰` Arithmetic Upper Bounds (`uniformTC0_computes_imul_pow_div`):**
`IMUL`, `POW`, `DIV`, and `MOD` all lie in `InTC0`, while `FOM = FOMUniformTC0` computes small-modulus
primality, exact division, and multi-modulus CRT reconstruction. -/
theorem uniformTC0_computes_imul_pow_div :
    InTC0 imulWord ∧ InTC0 powWord ∧ InTC0 divWord ∧ InTC0 modWord ∧
    FOMUniformTC0 smallPrimeWord ∧ FOMUniformTC0 smallDivBitWord ∧ FOMUniformTC0 smallCRTWord :=
  ⟨imulWord_in_tc0, powWord_in_tc0, divWord_in_tc0, modWord_in_tc0,
   (fom_eq_uniform_tc0 _).mp smallPrimeWord_in_fom,
   (fom_eq_uniform_tc0 _).mp smallDivBitWord_in_fom,
   (fom_eq_uniform_tc0 _).mp smallCRTWord_in_fom⟩

/-! ## Section 2: Unconditional `AC⁰`/`AC⁰[p]` Lower Bounds & `TC⁰`-Arithmetic Completeness -/

/-- Constant-depth, polynomial-size modular circuit class `AC⁰[p]` for languages on `Word`. -/
def InAC0ModP (p : Nat) (L : Word → Bool) : Prop :=
  ∃ (d k : Nat) (C : (n : Nat) → AC0ModPCircuit p n),
    (∀ n, (C n).depth ≤ d) ∧
    (∀ n, (C n).size ≤ (n + 2) ^ k) ∧
    (∀ (n : Nat) (x : Word) (hx : x.length = n), (C n).eval (wordToFin x hx) = L x)

/-- Every `InAC0NoXor` language lies in `InAC0_3`. -/
theorem inAC0NoXor_implies_inAC0_3 {L : Word → Bool} (h : InAC0NoXor L) : InAC0_3 L := by
  obtain ⟨d, k, C, hwf, hvc, hdep, hsz, hev⟩ := inAC0NoXor_to_ac0Circuit h
  exact ⟨d, 1, k, C, hwf, hvc, hdep, hsz, hev⟩

/-- Projection substitution into an `AC0Circuit`, preserving depth identically. -/
private def ac0SubstProj (n : Nat) (P : List BitProj) (C : AC0Circuit) : AC0Circuit :=
  let inLayer : List AC0GateOp := (List.range n).map .input
  let mapGate : AC0GateOp → AC0GateOp
    | .const b => .const b
    | .input idx => match P[idx]? with
        | some (.const b) => .const b
        | some (.bit j) => .input j
        | some (.negBit j) => .neg j
        | none => .const false
    | .neg s => .neg (n + s)
    | .andGate srcs => .andGate (srcs.map (n + ·))
    | .orGate srcs => .orGate (srcs.map (n + ·))
    | .mod3 srcs => .mod3 (srcs.map (n + ·))
  { varCount := n, gates := inLayer ++ C.gates.map mapGate, output := n + C.output }

/-- `InAC0_3` is closed downward under polynomial-size projection reductions (`ProjReduces`). -/
theorem inAC0_3_of_projReduces {L₁ L₂ : Word → Bool} (hred : ProjReduces L₁ L₂) (h₂ : InAC0_3 L₂) :
    InAC0_3 L₁ := by
  obtain ⟨Ap, kp, P, hPlen, hPval, hPeq⟩ := hred
  obtain ⟨d, Ac, kc, C, hCwf, hCvc, hCdp, hCsz, hCev⟩ := h₂
  let fam (n : Nat) : AC0Circuit := ac0SubstProj n (P n) (C (P n).length)
  have hspec : ∀ n,
      (fam n).WellFormed ∧ (fam n).varCount = n ∧ (fam n).depth ≤ d ∧
      (fam n).gates.length = n + (C (P n).length).gates.length ∧
      ∀ x : Word, x.length = n → (fam n).eval x = (C (P n).length).eval (evalProjList (P n) x) := by
    intro n; let ps := P n; let m := ps.length; let Cn := C m
    have hwf := hCwf m; have hvc : Cn.varCount = m := hCvc m; have hdp : Cn.depth ≤ d := hCdp m
    let inLayer : List AC0GateOp := (List.range n).map .input
    let mapGate : AC0GateOp → AC0GateOp
      | .const b => .const b
      | .input idx => match ps[idx]? with
          | some (.const b) => .const b
          | some (.bit j) => .input j
          | some (.negBit j) => .neg j
          | none => .const false
      | .neg s => .neg (n + s)
      | .andGate srcs => .andGate (srcs.map (n + ·))
      | .orGate srcs => .orGate (srcs.map (n + ·))
      | .mod3 srcs => .mod3 (srcs.map (n + ·))
    let allGates := inLayer ++ Cn.gates.map mapGate
    have hlen : allGates.length = n + Cn.gates.length := by simp [allGates, inLayer]
    have hval : ∀ i : Fin allGates.length,
        allGates[i.val].valid n i.val = true := fun ⟨i, hi⟩ => by
      dsimp only [allGates]
      by_cases hin : i < n
      · rw [List.getElem_append_left (by simp [inLayer, hin])]
        simp [inLayer, AC0GateOp.valid, hin]
      · have hge : inLayer.length ≤ i := by simp [inLayer]; omega
        rw [List.getElem_append_right hge, List.getElem_map]
        have hk : i - inLayer.length < Cn.gates.length := by simp [allGates, inLayer] at hi hge ⊢; omega
        have hgv : Cn.gates[i - inLayer.length].valid Cn.varCount (i - inLayer.length) = true :=
          hwf.2 ⟨i - inLayer.length, hk⟩
        have hinl : inLayer.length = n := by simp [inLayer]
        cases hg : Cn.gates[i - inLayer.length] with
        | const _ => rfl
        | input idx =>
            dsimp only [mapGate]
            cases hp : ps[idx]? with
            | none => rfl
            | some bp =>
                have hbv := hPval n bp (List.mem_of_getElem? hp)
                cases bp <;> simp [AC0GateOp.valid, BitProj.valid] at hbv ⊢ <;> omega
        | neg s =>
            rw [hg] at hgv
            simp only [AC0GateOp.valid, decide_eq_true_eq] at hgv
            simp only [mapGate, AC0GateOp.valid, decide_eq_true_eq]; omega
        | andGate srcs | orGate srcs | mod3 srcs =>
            rw [hg] at hgv
            simp only [AC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hgv
            simp only [mapGate, AC0GateOp.valid, List.all_eq_true, List.mem_map, decide_eq_true_eq]
            rintro _ ⟨s, hs, rfl⟩; have := hgv s hs; omega
    have hdp_eq : ac0Depths allGates =
        List.replicate n 0 ++ ac0Depths Cn.gates := by
      have hpre : ac0Depths inLayer = List.replicate n 0 := by
        have hgo : ∀ k, ac0Depths ((List.range k).map .input) = List.replicate k 0 := fun k => by
          induction k with
          | zero => rfl
          | succ k ih =>
              dsimp only [ac0Depths] at ih ⊢
              rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
                List.foldl_cons, List.foldl_nil, ih, List.replicate_succ']
              rfl
        exact hgo n
      have hfold : ∀ (gs : List AC0GateOp) (ds : List Nat),
          (gs.map mapGate).foldl (fun acc g => acc ++ [ac0GateDepth acc g]) (List.replicate n 0 ++ ds) =
            List.replicate n 0 ++ gs.foldl (fun acc g => acc ++ [ac0GateDepth acc g]) ds := by
        intro gs; induction gs with
        | nil => intro _; rfl
        | cons g gs ih =>
            intro ds; rw [List.map_cons, List.foldl_cons, List.foldl_cons]
            have hgd : ac0GateDepth (List.replicate n 0 ++ ds) (mapGate g) = ac0GateDepth ds g := by
              have hgetR : ∀ s, (List.replicate n 0 ++ ds).getD (n + s) 0 = ds.getD s 0 := fun s => by
                simp only [List.getD_eq_getElem?_getD,
                  List.getElem?_append_right (by simp : (List.replicate n 0).length ≤ n + s),
                  List.length_replicate, Nat.add_sub_cancel_left]
              have hfoldM : ∀ (srcs : List Nat) (a : Nat),
                  (srcs.map (n + ·)).foldl (fun acc s => max acc ((List.replicate n 0 ++ ds).getD s 0)) a =
                    srcs.foldl (fun acc s => max acc (ds.getD s 0)) a := fun srcs => by
                induction srcs with
                | nil => intro _; rfl
                | cons s ss ihs => intro a; rw [List.map_cons, List.foldl_cons, List.foldl_cons, hgetR, ihs]
              cases g with
              | const _ => rfl
              | input idx =>
                  dsimp only [mapGate, ac0GateDepth]
                  cases hp : ps[idx]? with
                  | none => rfl
                  | some bp =>
                      cases bp with
                      | const _ | bit _ => rfl
                      | negBit j =>
                          have hjn : j < n := by
                            have := hPval n _ (List.mem_of_getElem? hp); simpa [BitProj.valid] using this
                          dsimp only [ac0GateDepth]
                          rw [List.getD_eq_getElem?_getD,
                            List.getElem?_append_left (by simp [hjn]),
                            List.getElem?_eq_getElem (by simp [hjn]), List.getElem_replicate]; rfl
              | neg s => dsimp only [mapGate, ac0GateDepth]; exact hgetR s
              | andGate srcs | orGate srcs | mod3 srcs =>
                  dsimp only [mapGate, ac0GateDepth]; rw [hfoldM]
            rw [hgd, List.append_assoc, ih]
      dsimp only [allGates, ac0Depths]; rw [List.foldl_append]
      rw [show inLayer.foldl (fun acc g => acc ++ [ac0GateDepth acc g]) [] = List.replicate n 0 ++ [] by
        simpa [ac0Depths] using hpre]
      exact hfold Cn.gates []
    have hdp_le : (fam n).depth ≤ d := by
      dsimp only [fam, ac0SubstProj, AC0Circuit.depth]; rw [hdp_eq, List.foldl_append]
      have hrep0 : ∀ k, (List.replicate k 0).foldl max 0 = 0 := fun k => by
        induction k with | zero => rfl | succ k ih => simp [List.replicate_succ, ih]
      rw [hrep0]; exact hdp
    refine ⟨⟨by rw [show (fam n).gates = allGates from rfl, hlen]; exact Nat.add_lt_add_left hwf.1 n, hval⟩,
      rfl, hdp_le, hlen, fun x hx => ?_⟩
    have hev_pre : ac0EvalGates x inLayer [] = (List.range n).map (lookup x) := by
      have hgo : ∀ k, ac0EvalGates x ((List.range k).map .input) [] = (List.range k).map (lookup x) := fun k => by
        induction k with
        | zero => rfl
        | succ k ih =>
            dsimp only [ac0EvalGates] at ih ⊢
            rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.foldl_append,
              List.foldl_cons, List.foldl_nil, ih]
            simp only [List.map_append, List.map_cons, List.map_nil, AC0GateOp.eval]
      exact hgo n
    have hev_eq : ac0EvalGates x allGates [] =
        (List.range n).map (lookup x) ++ ac0EvalGates (evalProjList ps x) Cn.gates [] := by
      have hfold : ∀ (gs : List AC0GateOp) (prev : List Bool),
          ac0EvalGates x (gs.map mapGate) ((List.range n).map (lookup x) ++ prev) =
            (List.range n).map (lookup x) ++ ac0EvalGates (evalProjList ps x) gs prev := by
        intro gs; induction gs with
        | nil => intro _; rfl
        | cons g gs ih =>
            intro prev; dsimp only [ac0EvalGates] at ih ⊢
            rw [List.map_cons, List.foldl_cons, List.foldl_cons]
            have hge : (mapGate g).eval x ((List.range n).map (lookup x) ++ prev) =
                g.eval (evalProjList ps x) prev := by
              have hluR : ∀ s, lookup ((List.range n).map (lookup x) ++ prev) (n + s) = lookup prev s := fun s => by
                dsimp only [lookup]
                rw [List.getElem?_append_right (by simp), List.length_map, List.length_range, Nat.add_sub_cancel_left]
              cases g with
              | const _ => rfl
              | input idx =>
                  dsimp only [mapGate, AC0GateOp.eval]
                  by_cases hi : idx < ps.length
                  · rw [List.getElem?_eq_getElem hi, lookup_evalProjList ps x idx,
                      List.getD_eq_getElem _ _ hi]
                    cases hbp : ps[idx] with
                    | const b => rfl
                    | bit j => rfl
                    | negBit j =>
                        have hjn : j < n := by
                          have := hPval n _ (List.getElem_mem hi); rw [hbp] at this; simpa [BitProj.valid] using this
                        dsimp only [AC0GateOp.eval, BitProj.eval, lookup]
                        rw [List.getElem?_append_left (by simp [hjn]), List.getElem?_map,
                          List.getElem?_range hjn]; rfl
                  · rw [List.getElem?_eq_none (by omega)]
                    dsimp only [AC0GateOp.eval, lookup]
                    rw [List.getElem?_eq_none (by rw [evalProjList_length]; omega)]; rfl
              | neg s => dsimp only [mapGate, AC0GateOp.eval]; rw [hluR]
              | andGate srcs =>
                  dsimp only [mapGate, AC0GateOp.eval]; rw [List.all_map]
                  apply Bool.eq_iff_iff.mpr; simp only [List.all_eq_true, Function.comp_def, hluR]
              | orGate srcs =>
                  dsimp only [mapGate, AC0GateOp.eval]; rw [List.any_map]
                  apply Bool.eq_iff_iff.mpr; simp only [List.any_eq_true, Function.comp_def, hluR]
              | mod3 srcs =>
                  dsimp only [mapGate, AC0GateOp.eval]
                  have hfil : ((srcs.map (n + ·)).filter (lookup ((List.range n).map (lookup x) ++ prev))).length =
                      (srcs.filter (lookup prev)).length := by
                    rw [List.filter_map]; simp only [Function.comp_def, hluR, List.length_map]
                  rw [hfil]
            rw [hge, List.append_assoc, ih]
      dsimp only [allGates, ac0EvalGates]; rw [List.foldl_append]
      rw [show inLayer.foldl (fun prev g => prev ++ [g.eval x prev]) [] =
            (List.range n).map (lookup x) ++ [] by simpa [ac0EvalGates] using hev_pre]
      exact hfold Cn.gates []
    change lookup (ac0EvalGates x allGates []) (n + Cn.output) =
      lookup (ac0EvalGates (evalProjList ps x) Cn.gates []) Cn.output
    rw [hev_eq]; dsimp only [lookup]
    rw [List.getElem?_append_right (by simp), List.length_map, List.length_range, Nat.add_sub_cancel_left]
  refine ⟨d, Ac * (Ap + 2) ^ kc + 1, kp * kc + 1, fam, fun n => (hspec n).1, fun n => (hspec n).2.1,
    fun n => (hspec n).2.2.1, fun n => ?_, fun n x hx => ?_⟩
  · rw [(hspec n).2.2.2.1]
    have hP : (P n).length + 2 ≤ (Ap + 2) * (n + 2) ^ kp := by
      have hp : 1 ≤ (n + 2) ^ kp := Nat.pow_pos (by omega)
      have := hPlen n; rw [Nat.add_mul]; omega
    have hpow : (C (P n).length).gates.length ≤ Ac * (Ap + 2) ^ kc * (n + 2) ^ (kp * kc) := by
      calc (C (P n).length).gates.length ≤ Ac * ((P n).length + 2) ^ kc := hCsz (P n).length
        _ ≤ Ac * ((Ap + 2) * (n + 2) ^ kp) ^ kc := Nat.mul_le_mul_left Ac (Nat.pow_le_pow_left hP kc)
        _ = Ac * (Ap + 2) ^ kc * (n + 2) ^ (kp * kc) := by rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]
    have hmono : (n + 2) ^ (kp * kc) ≤ (n + 2) ^ (kp * kc + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
    have hn_le : n ≤ (n + 2) ^ (kp * kc + 1) := le_trans (by omega) (Nat.le_self_pow (by omega) (n + 2))
    rw [Nat.add_mul, Nat.one_mul]; have := Nat.mul_le_mul_left (Ac * (Ap + 2) ^ kc) hmono; omega
  · have hlen : x.length = n := (mem_wordsOfLen_iff n x).mp hx
    rw [(hspec n).2.2.2.2 x hlen, hCev (P n).length _ ((mem_wordsOfLen_iff _ _).mpr (evalProjList_length _ _)),
      ← hlen, ← hPeq x]

private theorem parityWord_eq_testBit_zero (x : Word) :
    parityWord x = (x.countP id).testBit 0 := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
      rw [AC0ParityLowerBound.parityWord_cons, List.countP_cons, ih]
      cases b
      · simp [Nat.testBit_zero]
      · simp only [id_eq, ite_true, Bool.true_xor, Nat.testBit_zero]
        by_cases h : xs.countP id % 2 = 1
        · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
        · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl

/-- Unified `AC⁰[p]` lower-bound engine: if every Hamming-weight bit `(x.countP id).testBit b`
(`b < bitWidth n + 1`) reduces to `L` by positive (`const`/`bit`) projections of polynomial length,
then `parityWord ≤_proj L` and `L ∉ InAC0ModP p` for every prime `p`. -/
private theorem lower_bounds_of_hammingBit_projs {L : Word → Bool}
    (A e : Nat) (P : Nat → Nat → List BitProj)
    (hPlen : ∀ n b, (P n b).length ≤ A * (n + 2) ^ e)
    (hPpos : ∀ n b, ∀ bp ∈ P n b, (∃ c, bp = .const c) ∨ (∃ j, j < n ∧ bp = .bit j))
    (hPev : ∀ (x : Word) (b : Nat), b < bitWidth x.length + 1 →
      L (evalProjList (P x.length b) x) = (x.countP id).testBit b) :
    ProjReduces parityWord L ∧ ∀ (p : Nat) [Fact p.Prime], ¬ InAC0ModP p L := by
  have hPval : ∀ n b, ∀ bp ∈ P n b, bp.valid n = true := fun n b bp hbp => by
    rcases hPpos n b bp hbp with ⟨_, rfl⟩ | ⟨j, hj, rfl⟩
    · rfl
    · simpa [BitProj.valid] using hj
  refine ⟨⟨A, e, fun n => P n 0, fun n => hPlen n 0, fun n => hPval n 0, fun x => by
    rw [hPev x 0 (by omega), parityWord_eq_testBit_zero]⟩, fun p _ hIn => ?_⟩
  obtain ⟨d, k, C, hCdp, hCsz, hCev⟩ := hIn
  let projWire (n b : Nat) (j : Fin (P n b).length) : AC0ModPCircuit p n :=
    let ps := P n b
    match ps[j.val] with
    | .const c => .const c
    | .bit i => if hi : i < n then .var ⟨i, hi⟩ else .const false
    | .negBit _ => .const false
  let B (n b : Nat) : AC0ModPCircuit p n := (C (P n b).length).substWires (projWire n b)
  let M (n : Nat) : AC0ModPCircuit p n :=
    let w := bitWidth n + 1
    .bigOr (((List.range (n + 1)).filter fun v => decide (n ≤ 2 * v)).map fun v =>
      .bigAnd ((List.range w).map fun b => if v.testBit b then B n b else .neg (B n b)))
  have hB_ds : ∀ n b, (B n b).depth ≤ d ∧ (B n b).size ≤ ((P n b).length + 2) ^ k := fun n b => by
    have hds := AC0ModPCircuit.depth_size_substWires_leaf (projWire n b)
      (fun j => by dsimp only [projWire]; split <;> [rfl; (split_ifs <;> rfl); rfl])
      (fun j => by dsimp only [projWire]; split <;> [rfl; (split_ifs <;> rfl); rfl]) (C (P n b).length)
    exact ⟨hds.1 ▸ hCdp _, hds.2 ▸ hCsz _⟩
  have hB_ev : ∀ (n b : Nat) (x : Fin n → Bool), b < bitWidth n + 1 →
      (B n b).eval x = (hammingWeight x).testBit b := fun n b x hb => by
    let xw : Word := (List.range n).map fun i => if hi : i < n then x ⟨i, hi⟩ else false
    have hxw_len : xw.length = n := by simp [xw]
    have hxw_fin : wordToFin xw hxw_len = x := by
      funext ⟨i, hi⟩; simp [wordToFin, xw, hi]
    have hproj_eq : (fun j : Fin (P n b).length => (projWire n b j).eval x) =
        wordToFin (evalProjList (P n b) xw) (evalProjList_length _ _) := by
      funext ⟨j, hj⟩
      let ps := P n b
      have hmem : ps[j] ∈ P n b := List.getElem_mem hj
      dsimp only [projWire, wordToFin, evalProjList]
      simp only [List.getElem_map]
      rcases hPpos n b ps[j] hmem with ⟨c, hc⟩ | ⟨i, hi, hbi⟩
      · simp [ps, hc, AC0ModPCircuit.eval, BitProj.eval]
      · simp only [ps] at hbi; simp only [hbi, hi, dite_true, AC0ModPCircuit.eval, BitProj.eval]
        rw [lookup_eq_wordToFin xw hxw_len i]; simp only [hi, dite_true, hxw_fin]
    have hPev_n : L (evalProjList (P n b) xw) = (xw.countP id).testBit b := by
      have := hPev xw b (by rw [hxw_len]; exact hb); rwa [hxw_len] at this
    dsimp only [B]; rw [AC0ModPCircuit.eval_substWires, hproj_eq, hCev _ _ (evalProjList_length _ _),
      hPev_n, ← hammingWeight_wordToFin xw hxw_len, hxw_fin]
  let K := (A + 2) * (e + 1) * (k + 1) + 6
  refine maj_not_in_ac0ModP (p := p) (d + 2) K M (fun n => ?_) (fun n => ?_) (fun n x => ?_)
  · dsimp only [M, AC0ModPCircuit.depth]
    refine le_trans (Nat.add_le_add_left (AC0ModPCircuit.listMaxDepth_le (d + 1) _ fun c hc => ?_) 1) (by omega)
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
    dsimp only [AC0ModPCircuit.depth]
    refine le_trans (Nat.add_le_add_left (AC0ModPCircuit.listMaxDepth_le d _ fun c' hc' => ?_) 1) (by omega)
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hc'
    split_ifs <;> [exact (hB_ds n b).1; exact (hB_ds n b).1]
  · dsimp only [M, AC0ModPCircuit.size]
    let w := bitWidth n + 1
    have hw_le : w ≤ n + 2 := by
      by_cases hn0 : n = 0
      · subst hn0; decide
      · have := bitWidth_le_self (show 1 ≤ n by omega); omega
    have hPbd : ∀ b, (P n b).length + 2 ≤ (n + 2) ^ (A + 2 + e) := fun b => by
      have h1 : (P n b).length + 2 ≤ (A + 2) * (n + 2) ^ e := by
        have := hPlen n b; have : 1 ≤ (n + 2) ^ e := Nat.pow_pos (by omega); rw [Nat.add_mul]; omega
      have h2 : A + 2 ≤ (n + 2) ^ (A + 2) :=
        le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by omega) _)
      calc (P n b).length + 2 ≤ (A + 2) * (n + 2) ^ e := h1
        _ ≤ (n + 2) ^ (A + 2) * (n + 2) ^ e := Nat.mul_le_mul_right _ h2
        _ = (n + 2) ^ (A + 2 + e) := (Nat.pow_add _ _ _).symm
    have hBsz : ∀ b, (B n b).size + 1 ≤ 2 * (n + 2) ^ ((A + 2 + e) * k) := fun b => by
      have h1 : (B n b).size ≤ (n + 2) ^ ((A + 2 + e) * k) :=
        le_trans (hB_ds n b).2 (by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (hPbd b) k)
      have : 1 ≤ (n + 2) ^ ((A + 2 + e) * k) := Nat.pow_pos (by omega); omega
    have hterm : ∀ c ∈ ((List.range (n + 1)).filter fun v => decide (n ≤ 2 * v)).map (fun v =>
        AC0ModPCircuit.bigAnd ((List.range w).map fun b => if v.testBit b then B n b else .neg (B n b))),
        c.size ≤ 1 + w * (2 * (n + 2) ^ ((A + 2 + e) * k)) := fun c hc => by
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hc
      dsimp only [AC0ModPCircuit.size]
      have hl := AC0ModPCircuit.listSumSize_le (2 * (n + 2) ^ ((A + 2 + e) * k))
        ((List.range w).map fun b => if v.testBit b then B n b else .neg (B n b)) fun c' hc' => by
          obtain ⟨b, _, rfl⟩ := List.mem_map.mp hc'
          split_ifs
          · have := hBsz b; omega
          · dsimp only [AC0ModPCircuit.size]; have := hBsz b; omega
      simp only [List.length_map, List.length_range] at hl; omega
    have hsum := AC0ModPCircuit.listSumSize_le _ _ hterm
    have hflen : (((List.range (n + 1)).filter fun v => decide (n ≤ 2 * v)).map (fun v =>
        AC0ModPCircuit.bigAnd ((List.range w).map fun b => if v.testBit b then B n b else .neg (B n b)))).length ≤
        n + 2 := by
      rw [List.length_map]; exact le_trans (List.length_filter_le _ _) (by simp)
    have hE_le : (A + 2 + e) * k + 5 ≤ K := by
      have : (A + 2 + e) * k ≤ (A + 2) * (e + 1) * (k + 1) := by
        have h1 : A + 2 + e ≤ (A + 2) * (e + 1) := by
          rw [Nat.mul_add, Nat.mul_one]; have : e ≤ 2 * e := by omega
          have : 2 * e ≤ (A + 2) * e := Nat.mul_le_mul_right e (by omega); omega
        exact Nat.mul_le_mul h1 (Nat.le_succ k)
      dsimp only [K]; omega
    have hpos : 1 ≤ (n + 2) ^ ((A + 2 + e) * k) := Nat.pow_pos (by omega)
    have hn2 : 2 ≤ n + 2 := by omega
    have hstep1 : 1 + w * (2 * (n + 2) ^ ((A + 2 + e) * k)) ≤ 4 * (n + 2) * (n + 2) ^ ((A + 2 + e) * k) := by
      have h1 : w * (2 * (n + 2) ^ ((A + 2 + e) * k)) ≤ (n + 2) * (2 * (n + 2) ^ ((A + 2 + e) * k)) :=
        Nat.mul_le_mul_right _ hw_le
      have h2 : 1 ≤ (n + 2) * (n + 2) ^ ((A + 2 + e) * k) := Nat.mul_pos (by omega) hpos
      rw [show (n + 2) * (2 * (n + 2) ^ ((A + 2 + e) * k)) = 2 * ((n + 2) * (n + 2) ^ ((A + 2 + e) * k)) by
        ac_rfl] at h1
      rw [show 4 * (n + 2) * (n + 2) ^ ((A + 2 + e) * k) = 4 * ((n + 2) * (n + 2) ^ ((A + 2 + e) * k)) by
        ac_rfl]; omega
    have hstep2 : 1 + (n + 2) * (4 * (n + 2) * (n + 2) ^ ((A + 2 + e) * k)) ≤ (n + 2) ^ ((A + 2 + e) * k + 5) := by
      have h8 : 8 ≤ (n + 2) ^ 3 := by
        have : 2 ^ 3 ≤ (n + 2) ^ 3 := Nat.pow_le_pow_left hn2 3; omega
      have h2_pow : 1 ≤ (n + 2) ^ 2 * (n + 2) ^ ((A + 2 + e) * k) := Nat.mul_pos (Nat.pow_pos (by omega)) hpos
      have h_eq : (n + 2) * (4 * (n + 2) * (n + 2) ^ ((A + 2 + e) * k)) =
          4 * ((n + 2) ^ 2 * (n + 2) ^ ((A + 2 + e) * k)) := by rw [Nat.pow_two]; ac_rfl
      have h8_pow : 8 * ((n + 2) ^ 2 * (n + 2) ^ ((A + 2 + e) * k)) ≤ (n + 2) ^ ((A + 2 + e) * k + 5) := by
        calc _ ≤ (n + 2) ^ 3 * ((n + 2) ^ 2 * (n + 2) ^ ((A + 2 + e) * k)) := Nat.mul_le_mul_right _ h8
          _ = (n + 2) ^ ((A + 2 + e) * k + 5) := by rw [← Nat.mul_assoc, ← Nat.pow_add, ← Nat.pow_add, Nat.add_comm 5]
      omega
    exact le_trans (Nat.add_le_add_left (le_trans hsum (Nat.mul_le_mul hflen hstep1)) 1)
      (le_trans hstep2 (Nat.pow_le_pow_right (by omega) hE_le))
  · dsimp only [M, AC0ModPCircuit.eval, majFin]
    rw [AC0ModPCircuit.evalListAny_eq, List.any_map]
    apply Bool.eq_iff_iff.mpr; rw [List.any_eq_true, decide_eq_true_eq]
    have hhw_le : hammingWeight x ≤ n := by
      dsimp only [hammingWeight]; exact le_trans (Finset.card_filter_le _ _) (by simp)
    have hhw_lt : hammingWeight x < 2 ^ (bitWidth n + 1) :=
      lt_trans (lt_of_le_of_lt hhw_le (lt_pow_bitWidth n)) (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
    have hterm_ev : ∀ v, v < 2 ^ (bitWidth n + 1) →
        (AC0ModPCircuit.bigAnd ((List.range (bitWidth n + 1)).map fun b =>
          if v.testBit b then B n b else .neg (B n b))).eval x = decide (hammingWeight x = v) := fun v hv => by
      dsimp only [AC0ModPCircuit.eval]; rw [AC0ModPCircuit.evalListAll_eq, List.all_map]
      apply Bool.eq_iff_iff.mpr; rw [List.all_eq_true, decide_eq_true_eq]
      constructor
      · intro hall; apply Nat.eq_of_testBit_eq; intro b
        by_cases hb : b < bitWidth n + 1
        · have hb' := hall b (List.mem_range.mpr hb)
          dsimp only [Function.comp_def] at hb'
          split_ifs at hb' with hv_b
          · rw [hB_ev n b x hb] at hb'; rw [hb', hv_b]
          · dsimp only [AC0ModPCircuit.eval] at hb'; rw [hB_ev n b x hb] at hb'
            have hf : v.testBit b = false := Bool.eq_false_iff.mpr hv_b
            simp only [Bool.not_eq_true'] at hb'; rw [hb', hf]
        · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hhw_lt (Nat.pow_le_pow_right (by decide) (by omega))),
            Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hv (Nat.pow_le_pow_right (by decide) (by omega)))]
      · intro heq b hb; have hb' := List.mem_range.mp hb
        dsimp only [Function.comp_def]; split_ifs with hv_b
        · rw [hB_ev n b x hb', heq, hv_b]
        · dsimp only [AC0ModPCircuit.eval]; rw [hB_ev n b x hb', heq, Bool.eq_false_iff.mpr hv_b]; rfl
    constructor
    · rintro ⟨v, hv, hve⟩
      have ⟨hvr, hvn⟩ := List.mem_filter.mp hv
      have hv_lt : v < 2 ^ (bitWidth n + 1) :=
        lt_trans (lt_of_le_of_lt (Nat.le_of_lt_succ (List.mem_range.mp hvr)) (lt_pow_bitWidth n))
          (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
      dsimp only [Function.comp_def] at hve; rw [hterm_ev v hv_lt, decide_eq_true_eq] at hve
      rw [hve]; exact decide_eq_true_eq.mp hvn
    · intro hmaj
      refine ⟨hammingWeight x, List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_le hhw_le),
        decide_eq_true hmaj⟩, ?_⟩
      dsimp only [Function.comp_def]; rw [hterm_ev _ hhw_lt, decide_eq_true rfl]

/-- `IMUL` Hamming-weight bit projections: `∏_{i<n} (1 + x_i · 2^w) ≡ 1 + (∑ x_i) · 2^w (mod 2^(2w))`. -/
private theorem imul_hammingBit_projs :
    ∃ (A e : Nat) (P : Nat → Nat → List BitProj),
      (∀ n b, (P n b).length ≤ A * (n + 2) ^ e) ∧
      (∀ n b, ∀ bp ∈ P n b, (∃ c, bp = .const c) ∨ (∃ j, j < n ∧ bp = .bit j)) ∧
      (∀ (x : Word) (b : Nat), b < bitWidth x.length + 1 →
        imulWord (evalProjList (P x.length b) x) = (x.countP id).testBit b) := by
  let P (n b : Nat) : List BitProj :=
    let w := bitWidth n + 1; let k := max n (2 * w)
    (List.range (k * k)).map (fun pos =>
      let i := pos / k; let j := pos % k
      if j = 0 then .const true else if j = w ∧ i < n then .bit i else .const false) ++
    (List.range (k * k)).map fun pos => .const (decide (pos = w + b))
  refine ⟨18, 2, P, fun n b => ?_, fun n b bp hbp => ?_, fun x b hb => ?_⟩
  · dsimp only [P]; simp only [List.length_append, List.length_map, List.length_range]
    set w := bitWidth n + 1; set k := max n (2 * w)
    have hw : w ≤ n + 2 := by
      by_cases hn0 : n = 0; · subst hn0; decide
      · have := bitWidth_le_self (show 1 ≤ n by omega); omega
    have hk : k ≤ 3 * (n + 2) := by dsimp only [k]; omega
    have hkk : k * k ≤ 9 * (n + 2) ^ 2 := by
      calc k * k ≤ (3 * (n + 2)) * (3 * (n + 2)) := Nat.mul_le_mul hk hk
        _ = 9 * (n + 2) ^ 2 := by rw [Nat.pow_two]; ring
    omega
  · dsimp only [P] at hbp
    rcases List.mem_append.mp hbp with h1 | h2
    · obtain ⟨pos, _, rfl⟩ := List.mem_map.mp h1
      split_ifs with h0 hw
      · exact Or.inl ⟨true, rfl⟩
      · exact Or.inr ⟨pos / max n (2 * (bitWidth n + 1)), hw.2, rfl⟩
      · exact Or.inl ⟨false, rfl⟩
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; exact Or.inl ⟨_, rfl⟩
  · set n := x.length; set w := bitWidth n + 1; set k := max n (2 * w)
    have hw_def : bitWidth n + 1 = w := rfl
    have hk_def : max n (2 * w) = k := rfl
    have hw2 : 2 ≤ w := by have := one_le_bitWidth n; omega
    have hnk : n ≤ k := le_max_left _ _
    have h2wk : 2 * w ≤ k := le_max_right _ _
    have hwb_lt : w + b < k * k := by
      have hk1 : 1 ≤ k := by omega
      have : k ≤ k * k := Nat.le_mul_self k; omega
    set y := evalProjList (P n b) x
    have hy_len : y.length = 2 * (k * k) := by
      dsimp only [y, P]; rw [evalProjList_length]
      simp only [List.length_append, List.length_map, List.length_range, hw_def, hk_def]; omega
    have hsqrt : Nat.sqrt (y.length / 2) = k := by rw [hy_len, Nat.mul_div_cancel_left _ (by decide), Nat.sqrt_eq]
    have hsel : ∀ pos < k * k, lookup y (k * k + pos) = decide (pos = w + b) := fun pos hpos => by
      have hlt : k * k + pos < (P n b).length := by
        dsimp only [P]; simp only [List.length_append, List.length_map, List.length_range, hw_def, hk_def]; omega
      rw [lookup_evalProjList (P n b) x _, List.getD_eq_getElem _ _ hlt]; dsimp only [P]
      simp only [hw_def, hk_def]
      rw [List.getElem_append_right (by simp)]; simp [BitProj.eval]
    have hfac : ∀ i < k, bitsToNat ((y.drop (i * k)).take k) =
        if i < n then 1 + (if lookup x i then 1 else 0) * 2 ^ w else 1 := fun i hi => by
      apply Nat.eq_of_testBit_eq; intro j
      have htb_lhs : (bitsToNat ((y.drop (i * k)).take k)).testBit j =
          if j < k then lookup y (i * k + j) else false := by
        by_cases hj : j < k
        · simp only [hj, ite_true]
          rw [← show smallDecodeNat y (i * k) k = bitsToNat ((y.drop (i * k)).take k) from rfl,
            testBit_smallDecodeNat y (i * k) k j hj]
        · simp only [hj, ite_false]
          exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (smallDecodeNat_lt y (i * k) k)
            (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [htb_lhs]
      have hlu_y : ∀ j < k, lookup y (i * k + j) =
          if j = 0 then true else if j = w ∧ i < n then lookup x i else false := fun j hj => by
        have hik_lt : i * k + j < k * k := by
          have : (i + 1) * k ≤ k * k := Nat.mul_le_mul_right k hi; rw [Nat.add_mul, Nat.one_mul] at this; omega
        have hlt_P : i * k + j < (P n b).length := by
          dsimp only [P]; simp only [List.length_append, List.length_map, List.length_range, hw_def, hk_def]; omega
        rw [lookup_evalProjList (P n b) x _, List.getD_eq_getElem _ _ hlt_P]
        dsimp only [P]; simp only [hw_def, hk_def]
        rw [List.getElem_append_left (by simp [hik_lt]), List.getElem_map, List.getElem_range]
        have hdiv : (i * k + j) / k = i := by
          rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]
        have hmod : (i * k + j) % k = j := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
        rw [hdiv, hmod]; split_ifs <;> rfl
      by_cases hj : j < k
      · simp only [hj, ite_true]; rw [hlu_y j hj]
        by_cases hj0 : j = 0
        · subst hj0; simp only [ite_true]
          by_cases hin : i < n
          · simp only [hin, ite_true, Nat.testBit_zero]
            have h2w_mod : 2 ^ w % 2 = 0 := by rw [← hw_def, Nat.pow_succ, Nat.mul_mod_left]
            cases lookup x i <;> simp [Nat.add_mod, h2w_mod]
          · simp only [hin, ite_false]; rfl
        · simp only [hj0, ite_false]
          by_cases hwn : j = w ∧ i < n
          · rcases hwn with ⟨rfl, hin⟩; simp only [hin, and_self, ite_true]
            have h1 : (1 + (if lookup x i then 1 else 0) * 2 ^ w) / 2 ^ w = if lookup x i then 1 else 0 := by
              rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
                Nat.div_eq_of_lt (Nat.one_lt_pow (by omega : w ≠ 0) (by decide : 1 < 2)), Nat.zero_add]
            rw [Nat.testBit, Nat.shiftRight_eq_div_pow, h1]; cases lookup x i <;> rfl
          · simp only [hwn, ite_false]
            by_cases hin : i < n
            · simp only [hin, ite_true]
              cases hxi : lookup x i
              · simp only [Bool.false_eq_true, ite_false, Nat.zero_mul, Nat.add_zero]
                exact (Nat.testBit_eq_false_of_lt (Nat.one_lt_pow hj0 (by decide : 1 < 2))).symm
              · simp only [ite_true, Nat.one_mul, Nat.testBit, Nat.shiftRight_eq_div_pow]
                by_cases hjw : j < w
                · have hdiv : (1 + 2 ^ w) / 2 ^ j = 2 ^ (w - j) := by
                    have hpw : 2 ^ w = 2 ^ (w - j) * 2 ^ j := by
                      rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hjw)]
                    rw [hpw, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
                      Nat.div_eq_of_lt (Nat.one_lt_pow (by omega : j ≠ 0) (by decide : 1 < 2)), Nat.zero_add]
                  rw [hdiv]; have hsub : 1 ≤ w - j := by omega
                  cases hwj : w - j with
                  | zero => omega
                  | succ m => simp [Nat.pow_succ]
                · have hgt : w < j := by omega
                  have hlt : 1 + 2 ^ w < 2 ^ j := by
                    have : 2 * 2 ^ w ≤ 2 ^ j := by
                      rw [Nat.mul_comm, ← Nat.pow_succ]; exact Nat.pow_le_pow_right (by decide) hgt
                    have : 1 < 2 ^ w := Nat.one_lt_pow (by omega : w ≠ 0) (by decide : 1 < 2); omega
                  rw [Nat.div_eq_of_lt hlt]; rfl
            · simp only [hin, ite_false]
              exact (Nat.testBit_eq_false_of_lt (Nat.one_lt_pow hj0 (by decide : 1 < 2))).symm
      · simp only [hj, ite_false]; symm; apply Nat.testBit_eq_false_of_lt
        have h1lt2w : 1 < 2 ^ w := Nat.one_lt_pow (by omega : w ≠ 0) (by decide : 1 < 2)
        have hlt2k : 1 + 2 ^ w < 2 ^ k := by
          have : 2 ^ (w + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
          rw [Nat.pow_succ] at this; omega
        have hk_le_j : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
        split_ifs <;> omega
    have hprod_mod : iterProd ((List.range k).map fun i => bitsToNat ((y.drop (i * k)).take k)) % 2 ^ (2 * w) =
        1 + (x.countP id) * 2 ^ w := by
      have hmap : ((List.range k).map fun i => bitsToNat ((y.drop (i * k)).take k)) =
          (List.range n).map (fun i => 1 + (if lookup x i then 1 else 0) * 2 ^ w) ++
            List.replicate (k - n) 1 := by
        apply List.ext_getElem (by simp; omega)
        intro i hi1 _; simp only [List.length_map, List.length_range] at hi1
        rw [List.getElem_map, List.getElem_range, hfac i hi1]
        by_cases hin : i < n
        · simp only [hin, ite_true]
          rw [List.getElem_append_left (by simp [hin]), List.getElem_map, List.getElem_range]
        · simp only [hin, ite_false]
          rw [List.getElem_append_right (by simp; omega), List.getElem_replicate]
      have hfold_mul : ∀ (l : List Nat) (acc : Nat), l.foldl (· * ·) acc = acc * l.foldl (· * ·) 1 := fun l => by
        induction l with
        | nil => intro acc; simp
        | cons a as ih => intro acc; simp only [List.foldl_cons, Nat.one_mul]; rw [ih, ih a, Nat.mul_assoc]
      have hip_app : ∀ l₁ l₂, iterProd (l₁ ++ l₂) = iterProd l₁ * iterProd l₂ := fun l₁ l₂ => by
        dsimp only [iterProd]; rw [List.foldl_append, hfold_mul]
      have hip_rep1 : ∀ m, iterProd (List.replicate m 1) = 1 := fun m => by
        induction m with
        | zero => rfl
        | succ m ih => dsimp only [iterProd] at ih ⊢; rw [List.replicate_succ, List.foldl_cons, Nat.one_mul, ih]
      rw [hmap, hip_app, hip_rep1, Nat.mul_one]
      have hind : ∀ m ≤ n,
          iterProd ((List.range m).map fun i => 1 + (if lookup x i then 1 else 0) * 2 ^ w) % 2 ^ (2 * w) =
            1 + ((x.take m).countP id) * 2 ^ w := fun m => by
        induction m with
        | zero =>
            intro _
            simp [iterProd, Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega : 2 * w ≠ 0) (by decide : 1 < 2))]
        | succ m ih =>
            intro hm
            rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, hip_app,
              show iterProd [1 + (if lookup x m then 1 else 0) * 2 ^ w] =
                1 + (if lookup x m then 1 else 0) * 2 ^ w by simp [iterProd],
              Nat.mul_mod, ih (by omega)]
            have htk : x.take (m + 1) = x.take m ++ [lookup x m] := by
              have hmlt : m < x.length := by omega
              rw [List.take_add_one, List.getElem?_eq_getElem hmlt]; simp [lookup, List.getElem?_eq_getElem hmlt]
            rw [htk, List.countP_append, List.countP_cons, List.countP_nil, Nat.zero_add]
            have hc_lt : (x.take m).countP id + 1 < 2 ^ w := by
              have h1 : (x.take m).countP id ≤ (x.take m).length := List.countP_le_length
              have h2 : (x.take m).length = m := by simp; omega
              have h3 : n < 2 ^ bitWidth n := lt_pow_bitWidth n
              have h4 : 2 ^ w = 2 * 2 ^ bitWidth n := by dsimp only [w]; rw [Nat.pow_succ, Nat.mul_comm]
              omega
            cases hxi : lookup x m
            · simp only [Bool.false_eq_true, id_eq, ite_false, Nat.zero_mul, Nat.add_zero,
                Nat.mul_mod_mod, Nat.mul_one]
              exact Nat.mod_eq_of_lt (by
                have h2w : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [← Nat.pow_add, show w + w = 2 * w by omega]
                have h1 : ((x.take m).countP id + 1) * 2 ^ w ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, Nat.one_mul] at h1
                have : 1 < 2 ^ w := Nat.one_lt_pow (by omega : w ≠ 0) (by decide : 1 < 2); omega)
            · simp only [ite_true, Nat.one_mul, id_eq, Nat.mul_mod_mod]
              have hexp : (1 + (x.take m).countP id * 2 ^ w) * (1 + 2 ^ w) =
                  (1 + ((x.take m).countP id + 1) * 2 ^ w) + (x.take m).countP id * 2 ^ (2 * w) := by
                have h2w : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [← Nat.pow_add, show w + w = 2 * w by omega]
                rw [h2w]; ring
              rw [hexp, Nat.add_mul_mod_self_right]
              exact Nat.mod_eq_of_lt (by
                have h2w : 2 ^ (2 * w) = 2 ^ w * 2 ^ w := by rw [← Nat.pow_add, show w + w = 2 * w by omega]
                have h1 : ((x.take m).countP id + 1 + 1) * 2 ^ w ≤ 2 ^ w * 2 ^ w := Nat.mul_le_mul_right _ hc_lt
                rw [Nat.add_mul, Nat.one_mul] at h1
                have : 1 < 2 ^ w := Nat.one_lt_pow (by omega : w ≠ 0) (by decide : 1 < 2); omega)
      have := hind n (Nat.le_refl n); rwa [List.take_length] at this
    dsimp only [imulWord]; rw [hsqrt]
    apply Bool.eq_iff_iff.mpr; rw [any_range_eq_decide]
    have hbit_eq : (iterProd ((List.range k).map fun i => bitsToNat ((y.drop (i * k)).take k))).testBit (w + b) =
        (x.countP id).testBit b := by
      have hmod_tb : ∀ N : Nat, N.testBit (w + b) = (N % 2 ^ (2 * w)).testBit (w + b) := fun N => by
        rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega), Bool.true_and]
      rw [hmod_tb, hprod_mod, Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.pow_add 2 w b, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide)),
        Nat.div_eq_of_lt (Nat.one_lt_pow (by omega : w ≠ 0) (by decide : 1 < 2)), Nat.zero_add]
    constructor
    · rintro ⟨pos, hpos, hcond⟩
      simp only [Bool.and_eq_true, hsel pos hpos, decide_eq_true_eq] at hcond
      rcases hcond with ⟨rfl, htb⟩; rwa [← hbit_eq]
    · intro htb; exact ⟨w + b, hwb_lt, by simp [hsel (w + b) hwb_lt, hbit_eq, htb]⟩

/-- Geometric radix-`2^w` sum `∑_{t=0}^i 2^(t*w)` satisfying `geoPow w i * (2^w - 1) + 1 = 2^((i+1)*w)`. -/
private def geoPow (w : Nat) : Nat → Nat
  | 0 => 1
  | i + 1 => 1 + 2 ^ w * geoPow w i

private theorem geoPow_spec (w : Nat) (hw : 2 ≤ w) : ∀ i,
    geoPow w i * (2 ^ w - 1) + 1 = 2 ^ ((i + 1) * w) ∧ geoPow w i % 2 ^ w = 1
  | 0 => ⟨by have : 1 ≤ 2 ^ w := Nat.pow_pos (by decide); simp [geoPow]; omega,
          by simp [geoPow, Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega : w ≠ 0) (by decide : 1 < 2))]⟩
  | i + 1 => by
      obtain ⟨h1, _⟩ := geoPow_spec w hw i
      have hpw : 1 ≤ 2 ^ w := Nat.pow_pos (by decide)
      refine ⟨?_, ?_⟩
      · dsimp only [geoPow]
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc,
          show 2 ^ w - 1 + 2 ^ w * (geoPow w i * (2 ^ w - 1)) + 1 =
            2 ^ w * (geoPow w i * (2 ^ w - 1) + 1) by rw [Nat.mul_add, Nat.mul_one]; omega,
          h1, ← Nat.pow_add, show w + (i + 1) * w = (i + 1 + 1) * w by ring]
      · dsimp only [geoPow]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (Nat.one_lt_pow (by omega : w ≠ 0) (by decide : 1 < 2))]

/-- Simultaneous `DIV` & `MOD` Hamming-weight bit projections via base-`2^w` geometric expansion
(`X = ∑ x_i · 2^((i+1)w)`, `D = 2^w - 1` ⇒ `X % D = ∑ x_i` and `(X / D) % 2^w = ∑ x_i`). -/
private theorem div_mod_hammingBit_projs :
    ∃ (A e : Nat) (P : Nat → Nat → List BitProj),
      (∀ n b, (P n b).length ≤ A * (n + 2) ^ e) ∧
      (∀ n b, ∀ bp ∈ P n b, (∃ c, bp = .const c) ∨ (∃ j, j < n ∧ bp = .bit j)) ∧
      (∀ (x : Word) (b : Nat), b < bitWidth x.length + 1 →
        divWord (evalProjList (P x.length b) x) = (x.countP id).testBit b ∧
        modWord (evalProjList (P x.length b) x) = (x.countP id).testBit b) := by
  let P (n b : Nat) : List BitProj :=
    let w := bitWidth n + 1; let m := (n + 1) * w
    (List.range m).map (fun j => if w ≤ j ∧ j % w = 0 then .bit (j / w - 1) else .const false) ++
    (List.range m).map (fun j => .const (decide (j < w))) ++
    (List.range m).map fun j => .const (decide (j = b))
  refine ⟨3, 2, P, fun n b => ?_, fun n b bp hbp => ?_, fun x b hb => ?_⟩
  · dsimp only [P]; simp only [List.length_append, List.length_map, List.length_range]
    have hw : bitWidth n + 1 ≤ n + 2 := by
      by_cases hn0 : n = 0; · subst hn0; decide
      · have := bitWidth_le_self (show 1 ≤ n by omega); omega
    have h1 : (n + 1) * (bitWidth n + 1) ≤ (n + 2) ^ 2 := by
      rw [Nat.pow_two]; exact Nat.mul_le_mul (by omega) hw
    omega
  · dsimp only [P] at hbp
    rcases List.mem_append.mp hbp with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.mp h1; have hj' := List.mem_range.mp hj
        split_ifs with hcond
        · refine Or.inr ⟨j / (bitWidth n + 1) - 1, ?_, rfl⟩
          have hdiv_lt : j / (bitWidth n + 1) < n + 1 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hj')
          have hdiv_ge : 1 ≤ j / (bitWidth n + 1) := Nat.div_pos hcond.1 (by omega)
          omega
        · exact Or.inl ⟨false, rfl⟩
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; exact Or.inl ⟨_, rfl⟩
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h3; exact Or.inl ⟨_, rfl⟩
  · set n := x.length; set w := bitWidth n + 1; set m := (n + 1) * w
    have hw_def : bitWidth n + 1 = w := rfl
    have hm_def : (n + 1) * w = m := rfl
    have hw2 : 2 ≤ w := by have := one_le_bitWidth n; omega
    have hwm : w ≤ m := by dsimp only [m]; rw [Nat.add_mul, Nat.one_mul]; omega
    set y := evalProjList (P n b) x
    have hy_len : y.length = 3 * m := by
      dsimp only [y, P]; rw [evalProjList_length]
      simp only [List.length_append, List.length_map, List.length_range, hw_def, hm_def]; omega
    have hdiv3 : y.length / 3 = m := by rw [hy_len, Nat.mul_div_cancel_left _ (by decide)]
    have hD_eq : bitsToNat ((y.drop m).take m) = 2 ^ w - 1 := by
      apply Nat.eq_of_testBit_eq; intro j
      have htb_lhs : (bitsToNat ((y.drop m).take m)).testBit j = if j < m then lookup y (m + j) else false := by
        by_cases hj : j < m
        · simp only [hj, ite_true]
          rw [← show smallDecodeNat y m m = bitsToNat ((y.drop m).take m) from rfl,
            testBit_smallDecodeNat y m m j hj]
        · simp only [hj, ite_false]
          exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (smallDecodeNat_lt y m m)
            (Nat.pow_le_pow_right (by decide) (by omega)))
      rw [htb_lhs, Nat.testBit_two_pow_sub_one]
      by_cases hj : j < m
      · have hlt_P : m + j < (P n b).length := by
          dsimp only [P]; simp only [List.length_append, List.length_map, List.length_range, hw_def, hm_def]; omega
        simp only [hj, ite_true]; rw [lookup_evalProjList (P n b) x _, List.getD_eq_getElem _ _ hlt_P]
        dsimp only [P]; simp only [hw_def, hm_def]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp)]
        simp [BitProj.eval]
      · simp only [hj, ite_false, decide_eq_false (by omega : ¬ j < w)]
    have hsel : ∀ j < m, lookup y (2 * m + j) = decide (j = b) := fun j hj => by
      have hlt_P : 2 * m + j < (P n b).length := by
        dsimp only [P]; simp only [List.length_append, List.length_map, List.length_range, hw_def, hm_def]; omega
      rw [lookup_evalProjList (P n b) x _, List.getD_eq_getElem _ _ hlt_P]
      dsimp only [P]; simp only [hw_def, hm_def]
      rw [List.getElem_append_right (by simp; omega)]
      have hsub : 2 * m + j - (m + m) = j := by omega
      simp [hsub, BitProj.eval]
    let Q := ((List.range n).map fun i => if lookup x i then geoPow w i else 0).sum
    let Xval := ((List.range n).map fun i => if lookup x i then 2 ^ ((i + 1) * w) else 0).sum
    have hX_eq : bitsToNat (y.take m) = Xval := by
      have hsum_tb : ∀ (k : Nat), k ≤ n →
          (((List.range k).map fun i => if lookup x i then 2 ^ ((i + 1) * w) else 0).sum) =
            bitsToNat ((y.take ((k + 1) * w))) := fun k => by
        induction k with
        | zero =>
            intro _; simp only [List.range_zero, List.map_nil, List.sum_nil, Nat.zero_add, Nat.one_mul]
            symm; apply Nat.eq_of_testBit_eq; intro j; rw [Nat.zero_testBit]
            by_cases hj : j < w
            · have hlt_P : j < (P n b).length := by
                dsimp only [P]
                simp only [List.length_append, List.length_map, List.length_range, hw_def, hm_def]; omega
              rw [← show smallDecodeNat y 0 w = bitsToNat (y.take w) by simp [smallDecodeNat],
                testBit_smallDecodeNat y 0 w j hj, Nat.zero_add,
                lookup_evalProjList (P n b) x j, List.getD_eq_getElem _ _ hlt_P]
              dsimp only [P]; simp only [hw_def, hm_def]
              rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
                List.getElem_map, List.getElem_range]
              simp [show ¬ (w ≤ j) by omega, BitProj.eval]
            · exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (smallDecodeNat_lt y 0 w)
                (Nat.pow_le_pow_right (by decide) (by omega)))
        | succ k ih =>
            intro hk
            rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append,
              List.sum_cons, List.sum_nil, Nat.add_zero, ih (by omega)]
            have hsplit : y.take ((k + 1 + 1) * w) = y.take ((k + 1) * w) ++ (y.drop ((k + 1) * w)).take w := by
              rw [show (k + 1 + 1) * w = (k + 1) * w + w by rw [Nat.add_mul, Nat.one_mul],
                ← List.take_append_drop ((k + 1) * w) (y.take ((k + 1) * w + w)),
                List.take_take, Nat.min_eq_left (by omega), List.drop_take, Nat.add_sub_cancel_left]
            have happ : ∀ l₁ l₂, bitsToNat (l₁ ++ l₂) = bitsToNat l₁ + 2 ^ l₁.length * bitsToNat l₂ := fun l₁ l₂ => by
              induction l₁ with
              | nil => simp [bitsToNat]
              | cons a as iha =>
                  simp only [List.cons_append, bitsToNat, List.length_cons, iha, Nat.pow_succ]
                  ring
            have hlen_l1 : (y.take ((k + 1) * w)).length = (k + 1) * w := by
              simp only [List.length_take, hy_len]
              exact Nat.min_eq_left (le_trans (Nat.mul_le_mul_right w (Nat.le_succ_of_le hk))
                (by rw [hm_def]; omega))
            have hslice : bitsToNat ((y.drop ((k + 1) * w)).take w) = if lookup x k then 1 else 0 := by
              apply Nat.eq_of_testBit_eq; intro j
              by_cases hj : j < w
              · rw [← show smallDecodeNat y ((k + 1) * w) w = bitsToNat ((y.drop ((k + 1) * w)).take w) from rfl,
                  testBit_smallDecodeNat y ((k + 1) * w) w j hj]
                have hlt_m : (k + 1) * w + j < m := by
                  have h1 : (k + 2) * w ≤ (n + 1) * w := Nat.mul_le_mul_right w (Nat.succ_le_succ hk)
                  have h2 : (k + 2) * w = (k + 1) * w + w := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega
                  dsimp only [m]; omega
                have hlt_3m : (k + 1) * w + j < (P n b).length := by
                  dsimp only [P]; simp only [List.length_append, List.length_map, List.length_range, hw_def, hm_def]
                  omega
                rw [lookup_evalProjList (P n b) x _, List.getD_eq_getElem _ _ hlt_3m]
                dsimp only [P]; simp only [hw_def, hm_def]
                rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
                  List.getElem_map, List.getElem_range]
                have hmod : ((k + 1) * w + j) % w = j := by rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
                have hdiv : ((k + 1) * w + j) / w = k + 1 := by
                  rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.add_zero]
                rw [hmod, hdiv]; cases j with
                | zero =>
                    have hge0 : w ≤ (k + 1) * w := by rw [Nat.add_mul, Nat.one_mul]; omega
                    simp only [Nat.add_zero, hge0, and_self, ite_true, Nat.add_sub_cancel, BitProj.eval]
                    cases lookup x k <;> rfl
                | succ j' =>
                    simp only [show ¬ (j' + 1 = 0) by omega, and_false, ite_false, BitProj.eval]
                    cases lookup x k
                    · simp
                    · simp only [ite_true]
                      exact (Nat.testBit_eq_false_of_lt (Nat.one_lt_pow (by omega) (by decide))).symm
              · rw [show bitsToNat ((y.drop ((k + 1) * w)).take w) = smallDecodeNat y ((k + 1) * w) w from rfl,
                  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (smallDecodeNat_lt y ((k + 1) * w) w)
                    (Nat.pow_le_pow_right (by decide) (by omega)))]
                symm; apply Nat.testBit_eq_false_of_lt
                have : 1 < 2 ^ j := Nat.one_lt_pow (by omega) (by decide)
                split_ifs <;> omega
            rw [hsplit, happ, hlen_l1, hslice]; cases lookup x k <;> simp
      exact (hsum_tb n (Nat.le_refl n)).symm
    have hQR : Xval = Q * (2 ^ w - 1) + x.countP id ∧ Q % 2 ^ w = x.countP id := by
      have hind : ∀ k ≤ n,
          ((List.range k).map fun i => if lookup x i then 2 ^ ((i + 1) * w) else 0).sum =
            ((List.range k).map fun i => if lookup x i then geoPow w i else 0).sum * (2 ^ w - 1) +
              (x.take k).countP id ∧
          ((List.range k).map fun i => if lookup x i then geoPow w i else 0).sum % 2 ^ w =
            (x.take k).countP id := fun k => by
        induction k with
        | zero => intro _; simp
        | succ k ih =>
            intro hk
            obtain ⟨ih1, ih2⟩ := ih (by omega)
            have htk : x.take (k + 1) = x.take k ++ [lookup x k] := by
              have hklt : k < x.length := by omega
              rw [List.take_add_one, List.getElem?_eq_getElem hklt]; simp [lookup, List.getElem?_eq_getElem hklt]
            rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, List.sum_append,
              List.sum_cons, List.sum_nil, Nat.add_zero, List.map_append, List.map_cons, List.map_nil,
              List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, htk, List.countP_append,
              List.countP_cons, List.countP_nil, Nat.add_zero]
            have hct_lt : (x.take k).countP id + 1 < 2 ^ w := by
              have h1 : (x.take k).countP id ≤ k := by
                have := @List.countP_le_length _ id (x.take k); simp at this; omega
              have h2 : n < 2 ^ bitWidth n := lt_pow_bitWidth n
              have h3 : 2 ^ w = 2 * 2 ^ bitWidth n := by dsimp only [w]; rw [Nat.pow_succ, Nat.mul_comm]
              omega
            cases hxk : lookup x k
            · simp only [Bool.false_eq_true, ite_false, Nat.add_zero]; exact ⟨ih1, ih2⟩
            · simp only [ite_true, id_eq, Nat.add_zero, Nat.zero_add]
              obtain ⟨hg1, hg2⟩ := geoPow_spec w hw2 k
              refine ⟨by rw [Nat.add_mul _ (geoPow w k), ih1, ← hg1]; omega, ?_⟩
              rw [Nat.add_mod, ih2, hg2, Nat.mod_eq_of_lt hct_lt]
      have := hind n (Nat.le_refl n); rwa [List.take_length] at this
    have hD_pos : 0 < 2 ^ w - 1 := by have : 2 < 2 ^ w := by have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hw2; omega
                                      omega
    have hc_lt_D : x.countP id < 2 ^ w - 1 := by
      have h1 : x.countP id ≤ n := List.countP_le_length
      have h2 : n < 2 ^ bitWidth n := lt_pow_bitWidth n
      have h3 : 2 ^ w = 2 * 2 ^ bitWidth n := by dsimp only [w]; rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have hdiv_eq : Xval / (2 ^ w - 1) = Q := by
      rw [hQR.1, Nat.add_comm, Nat.add_mul_div_right _ _ hD_pos, Nat.div_eq_of_lt hc_lt_D, Nat.zero_add]
    have hmod_eq : Xval % (2 ^ w - 1) = x.countP id := by
      rw [hQR.1, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc_lt_D]
    have hQ_tb : Q.testBit b = (x.countP id).testBit b := by
      rw [← hQR.2, Nat.testBit_mod_two_pow, decide_eq_true hb, Bool.true_and]
    constructor
    · dsimp only [divWord]; rw [hdiv3, hX_eq, hD_eq, hdiv_eq, decide_eq_true hD_pos, Bool.true_and]
      apply Bool.eq_iff_iff.mpr; rw [any_range_eq_decide]
      exact ⟨fun ⟨j, hj, hc⟩ => by
          simp only [Bool.and_eq_true, hsel j hj, decide_eq_true_eq] at hc
          rcases hc with ⟨rfl, ht⟩; rwa [← hQ_tb],
        fun ht => ⟨b, by omega, by simp [hsel b (by omega), hQ_tb, ht]⟩⟩
    · dsimp only [modWord]; rw [hdiv3, hX_eq, hD_eq, hmod_eq, decide_eq_true hD_pos, Bool.true_and]
      apply Bool.eq_iff_iff.mpr; rw [any_range_eq_decide]
      exact ⟨fun ⟨j, hj, hc⟩ => by
          simp only [Bool.and_eq_true, hsel j hj, decide_eq_true_eq] at hc
          rcases hc with ⟨rfl, ht⟩; exact ht,
        fun ht => ⟨b, by omega, by simp [hsel b (by omega), ht]⟩⟩

/-- `PARITY ≤_proj IMUL`: Boolean parity projection-reduces to `imulWord`. -/
theorem parity_projReduces_imul : ProjReduces parityWord imulWord := by
  obtain ⟨A, e, P, h1, h2, h3⟩ := imul_hammingBit_projs
  exact (lower_bounds_of_hammingBit_projs A e P h1 h2 h3).1

/-- `PARITY ≤_proj DIV`: Boolean parity projection-reduces to `divWord`. -/
theorem parity_projReduces_div : ProjReduces parityWord divWord := by
  obtain ⟨A, e, P, h1, h2, h3⟩ := div_mod_hammingBit_projs
  exact (lower_bounds_of_hammingBit_projs A e P h1 h2 fun x b hb => (h3 x b hb).1).1

/-- `PARITY ≤_proj MOD`: Boolean parity projection-reduces to `modWord`. -/
theorem parity_projReduces_mod : ProjReduces parityWord modWord := by
  obtain ⟨A, e, P, h1, h2, h3⟩ := div_mod_hammingBit_projs
  exact (lower_bounds_of_hammingBit_projs A e P h1 h2 fun x b hb => (h3 x b hb).2).1

/-- **Unconditional `IMUL ∉ AC⁰[3]` & `IMUL ∉ AC⁰` Separation (`imul_not_in_ac0`):** -/
theorem imul_not_in_ac0 : ¬ InAC0_3 imulWord ∧ ¬ InAC0NoXor imulWord :=
  ⟨fun h => parity_not_in_AC0_3 (inAC0_3_of_projReduces parity_projReduces_imul h),
   fun h => parity_not_in_AC0_3 (inAC0_3_of_projReduces parity_projReduces_imul (inAC0NoXor_implies_inAC0_3 h))⟩

/-- **Unconditional `DIV ∉ AC⁰[3]` & `DIV ∉ AC⁰` Separation (`div_not_in_ac0`):** -/
theorem div_not_in_ac0 : ¬ InAC0_3 divWord ∧ ¬ InAC0NoXor divWord :=
  ⟨fun h => parity_not_in_AC0_3 (inAC0_3_of_projReduces parity_projReduces_div h),
   fun h => parity_not_in_AC0_3 (inAC0_3_of_projReduces parity_projReduces_div (inAC0NoXor_implies_inAC0_3 h))⟩

/-- **Unconditional `IMUL ∉ AC⁰[p]` for Every Prime `p` (`imul_not_in_ac0ModP`):** -/
theorem imul_not_in_ac0ModP (p : Nat) [Fact p.Prime] : ¬ InAC0ModP p imulWord := by
  obtain ⟨A, e, P, h1, h2, h3⟩ := imul_hammingBit_projs
  exact (lower_bounds_of_hammingBit_projs A e P h1 h2 h3).2 p

/-- **Unconditional `DIV ∉ AC⁰[p]` for Every Prime `p` (`div_not_in_ac0ModP`):** -/
theorem div_not_in_ac0ModP (p : Nat) [Fact p.Prime] : ¬ InAC0ModP p divWord := by
  obtain ⟨A, e, P, h1, h2, h3⟩ := div_mod_hammingBit_projs
  exact (lower_bounds_of_hammingBit_projs A e P h1 h2 fun x b hb => (h3 x b hb).1).2 p

/-- **Unconditional `MOD ∉ AC⁰[p]` for Every Prime `p` (`mod_not_in_ac0ModP`):** -/
theorem mod_not_in_ac0ModP (p : Nat) [Fact p.Prime] : ¬ InAC0ModP p modWord := by
  obtain ⟨A, e, P, h1, h2, h3⟩ := div_mod_hammingBit_projs
  exact (lower_bounds_of_hammingBit_projs A e P h1 h2 fun x b hb => (h3 x b hb).2).2 p

/-- **`DIV`, `IMUL`, and `MAJ` Separation & Arithmetic Completeness for `TC⁰`
(`div_and_majority_complete_for_tc0_arith`):**
Synthesizes the Hesse–Allender–Barrington / Beame–Cook–Hoover `TC⁰` arithmetic picture:
1. `IMUL`, `POW`, `DIV`, `MOD ∈ InTC0`, while `FOM = FOMUniformTC0` computes small-modulus primality,
   division, and CRT reconstruction;
2. `PARITY ≤_proj IMUL`, `PARITY ≤_proj DIV`, `PARITY ≤_proj MOD`, placing `IMUL` and `DIV` strictly
   outside `AC⁰`, `AC⁰[3]`, and `AC⁰[p]` for every prime `p` (via Razborov–Smolensky `MAJ ∉ AC⁰[p]`),
   separating `TC⁰` strictly from `AC⁰` and `AC⁰[p]`. -/
theorem div_and_majority_complete_for_tc0_arith :
    (InTC0 imulWord ∧ InTC0 powWord ∧ InTC0 divWord ∧ InTC0 modWord) ∧
    (∀ L : Word → Bool, InFOM L ↔ FOMUniformTC0 L) ∧
    (ProjReduces parityWord imulWord ∧ ProjReduces parityWord divWord ∧ ProjReduces parityWord modWord) ∧
    (¬ InAC0_3 imulWord ∧ ¬ InAC0NoXor imulWord ∧ ¬ InAC0_3 divWord ∧ ¬ InAC0NoXor divWord) ∧
    (∀ (p : Nat) [Fact p.Prime], ¬ InAC0ModP p imulWord ∧ ¬ InAC0ModP p divWord ∧ ¬ InAC0ModP p modWord) :=
  ⟨⟨imulWord_in_tc0, powWord_in_tc0, divWord_in_tc0, modWord_in_tc0⟩,
   fom_eq_uniform_tc0,
   ⟨parity_projReduces_imul, parity_projReduces_div, parity_projReduces_mod⟩,
   ⟨imul_not_in_ac0.1, imul_not_in_ac0.2, div_not_in_ac0.1, div_not_in_ac0.2⟩,
   fun p _ => ⟨imul_not_in_ac0ModP p, div_not_in_ac0ModP p, mod_not_in_ac0ModP p⟩⟩

end PNP.UniformTC0ArithmeticLowerBounds
