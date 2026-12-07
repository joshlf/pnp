/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TC0SizeHierarchyCore
import PNP.FormulaEvalAndNC1Atlas
import PNP.BoundedArithUnprovabilityHorizonAtlas
import PNP.CompositeModularFregeAndV0m

/-!
# Unconditional `ACC⁰[m] ⊆ NC¹`, 7-Way Near-Linear `TC⁰` Collapse, & the `VTC⁰` Barrier Bridge

This module completes the structural, collapse-equivalence, and bounded-arithmetic layer atop
`PNP.TC0SizeHierarchyCore` and `PNP.AllenderKouckyTC0Amplification`, following Eric Allender &
Michal Koucký (*CCC 2008*, pp. 25–30; *J. ACM* 57(3):Article 14, 2010), David A. Mix Barrington
(*JCSS* 38(1):150–164, 1989), Stephen Cook & Phuong Nguyen (2010), and Ján Pich (*APAL* 2015;
*JCSS* 2015):

1. **Unconditional Compilation `InACC0 m ⊆ InLogDepthCircuit ⊆ InNC1` (`Section 1`):**
   - Compiles arbitrary `ACC⁰[m]` circuits (for every modulus `m : Nat`, prime, composite, `0`, or
     `1`) into `O(log n)`-depth, polynomial-size fan-in-2 `NC2Circuit`s via balanced divide-and-conquer
     one-hot `Fin m` residue addition (`emitModAddNC2`, `emitModListNC2`, `compileACC0ToNC2`),
     proving `inACC0_implies_inLogDepthCircuit` and `inACC0_implies_inNC1`.
2. **Two-Sided Strict `ACC⁰[m] ⊊ NC¹` & 7-Way Near-Linear Collapse Equivalences (`Section 2`):**
   - Combines `InACC0 m ⊆ InNC1 ∩ InTC0Wires ∩ InTC0` with Allender–Koucký amplification to obtain
     the full two-sided strict class separation `allender_koucky_strict_acc0_below_nc1`.
   - Proves the 7-way collapse equivalence `allender_koucky_implies_tc0_eq_nc1_iff_near_linear`
     (plus wire-count and `ACC⁰[m]` counterparts `allender_koucky_implies_tc0Wires_eq_nc1_iff_near_linear`
     and `allender_koucky_implies_acc0_eq_nc1_iff_near_linear`) equating `NC¹ ⊆ TC⁰` with both
     `∀ t ≥ 1, InNearLinearTC0 t` and `∃ t ≥ 1, InNearLinearTC0 t` (and `¬ DepthIndependentTC0LB`).
3. **Bridges to `CVP ↔ BFVP ↔ S_5`, `VTC⁰`/`VNC¹`, `AC⁰[m]`-Frege, & Pich's `VTC⁰` Horizon (`Section 3`):**
   - Links `wordProblemS5Word` to `cvpWord` and `KRWConjecture` (`cvp_reduces_to_wordProblemS5_iff_p_eq_nc1`,
     `krw_implies_cvp_not_reduces_to_wordProblemS5`).
   - Proves `vtc0_witnessed_lb_forces_near_linear_tc0` and `near_linear_tc0_lb_blocks_vtc0_witnessed_lb`:
     any `VTC⁰` proof of a witnessed circuit lower bound collapses all of `InNC1` into `InTC0` and
     forces `O(n^{1 + 1/t})` `TC⁰` circuits for `bfvpWord` and `wordProblemS5Word` at every `t ≥ 1`;
     contrapositively, even a depth-independent `n^{1 + 1/t}` `TC⁰` lower bound blocks all `VTC⁰`
     witnessed lower bounds, complementing Pich's `TC⁰`-PRF unprovability barrier and the
     propositional `AC⁰[m]`-Frege simulation hierarchy (`allender_koucky_pich_vtc0_unprovability_bridge`).

## Attribution & Prior Art

Builds on Allender–Koucký (*CCC 2008* / *JACM* 2010), Barrington (*JCSS* 1989), Cook–Nguyen (2010),
and Pich (*APAL* 2015 / *JCSS* 2015), connecting `PNP.TC0SizeHierarchyCore`,
`PNP.FormulaEvalAndNC1Atlas`, `PNP.BoundedArithUnprovabilityHorizonAtlas`, and
`PNP.CompositeModularFregeAndV0m`. Related Lean 4 prior art on `TC⁰` circuits and monoid branching
programs appears in `cslib-community/cslib-frontier` (`Computability/Circuit/Boolean/TC0/*`,
`Computability/BranchingProgram/MonoidProgram.lean`).

Standard open questions (`TC⁰ ≠ NC¹`, `ACC⁰[6] ≠ NC¹`, `P ≠ NC¹`, `TC⁰`-PRF security) remain open;
no unresolved separation is claimed or assumed. All proofs rely solely on Lean's standard axioms
(`[propext, Quot.sound, Classical.choice]`).
-/

namespace PNP.TC0SizeHierarchyAndBarrierBridge

open PNP.OracleCircuit (Word lookup)
open PNP.ConstructiveKarpLipton (InPPoly wordsOfLen mem_wordsOfLen_iff)
open PNP.ParisWilkieAC0FregeIndependence (NumTerm SigmaB0Form singleLen updateEnv satSigmaB0)
open PNP.SecondOrderBoundedArith (NC1Formula InNC1 InUniformAC0 InUniformTC0 InUniformNC1 InBM_P
  VTC0Proof VNC1Proof V1Proof BoolCircuitDAG circuitEncLen circuitEncLenTerm
  circuitWellFormedForm BFVSpec bfvForm isPow2TableForm pow2Table
  vtc0_eq_vnc1_implies_nc1_eq_tc0 vtc0_proves_bfv_implies_nc1_eq_tc0)
open PNP.VLVNLSecondOrder (NC2Gate NC2Circuit nc2EvalGates nc2GateDepth nc2Depths nc2MaxDepth
  nc2GatesValid nc2Depths_getD_last nc2Depths_getD_mono nc2EvalGates_lookup_last
  nc2EvalGates_lookup_mono nc2MaxDepth_le_of_bound)
open PNP.AlogtimeAndBFVP (ProjReduces NC1Reduces projReduces_trans nc1Reduces_trans
  projReduces_to_nc1Reduces bfvpWord bfvpWord_in_nc1 cvpWord cvp_reduces_to_bfvp_iff_p_eq_nc1
  InLogDepthCircuit nc2GatesValid_append_one nc1_circuit_in_alogtime inAlogtime_iff_inNC1)
open PNP.MultiplexorAndKRWToPNotInNC1 (KRWConjecture)
open PNP.FormulaEvalAndNC1Atlas (krw_implies_vnc1_strictly_below_v1_and_cvp_not_reduces)
open PNP.NaturalProofsBarrier (LargeDensity)
open PNP.ThresholdAndNaturalProofsFrontier (InTC0)
open PNP.Depth3TC0AndPRFFrontier (tc0CompiledPolyBound TC0Depth3PRF)
open PNP.WilliamsACC0Bridge (ACC0GateOp ACC0Circuit acc0EvalGates acc0GateDepth acc0Depths)
open PNP.VTC0AndVNC1KPTWitnessing (SecondOrderKPTProof inNC1_to_boolDAG ttBitAtWord circuitLBTTBodyS2)
open PNP.PichVTC0AndVNC1Unprovability (TC0PRF TC0PRFSecure
  witnessedCircuitLBMatrix vtc0_witnessed_lb_collapses_to_tc0
  vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf
  vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf)
open PNP.BussFregePHP (PSimulates pkFregeSystem)
open PNP.ModularFregeCore (ac0ModPFregeSystem)
open PNP.TC0Frege (tc0PKFregeSystem)
open PNP.CompositeModularFregeAndV0m (tc0_frege_p_simulates_ac0ModM frege_p_simulates_ac0ModM)
open PNP.AllenderKouckySelfReducibility
open PNP.AllenderKouckyTC0Amplification

/-! ## Section 1: Unconditional Compilation `InACC0 m ⊆ InLogDepthCircuit ⊆ InNC1` -/

/-- Balanced binary reduction of `AND` (`isAnd = true`) or `OR` (`isAnd = false`) over wire list
`ws` in an `NC2Gate` buffer, achieving depth `≤ D + h` when `ws.length ≤ 2 ^ h`. -/
def emitBalancedBoolNC2 (isAnd : Bool) : Nat → List NC2Gate → List Nat → List NC2Gate × Nat
  | _, buf, [] => (buf ++ [.const isAnd], buf.length)
  | _, buf, [w] => (buf, w)
  | 0, buf, _ :: _ :: _ => (buf ++ [.const isAnd], buf.length)
  | h + 1, buf, w₁ :: w₂ :: rest =>
      let ws := w₁ :: w₂ :: rest
      let mid := ws.length / 2
      let (buf₁, wl) := emitBalancedBoolNC2 isAnd h buf (ws.take mid)
      let (buf₂, wr) := emitBalancedBoolNC2 isAnd h buf₁ (ws.drop mid)
      (buf₂ ++ [if isAnd then .andGate wl wr else .orGate wl wr], buf₂.length)

private theorem emitBalancedBoolNC2_spec (isAnd : Bool) (vc : Nat) :
    ∀ (h : Nat) (buf : List NC2Gate) (ws : List Nat) (D : Nat),
      ws.length ≤ 2 ^ h →
      nc2GatesValid vc buf →
      (∀ w ∈ ws, w < buf.length ∧ (nc2Depths buf).getD w 0 ≤ D) →
      let res := emitBalancedBoolNC2 isAnd h buf ws
      (∃ sfx, res.1 = buf ++ sfx) ∧
      res.1.length ≤ buf.length + (if ws = [] then 1 else 2 * ws.length - 1) ∧
      res.2 < res.1.length ∧
      nc2GatesValid vc res.1 ∧
      (nc2Depths res.1).getD res.2 0 ≤ D + h ∧
      (∀ u, buf.length ≤ u → u < res.1.length → (nc2Depths res.1).getD u 0 ≤ D + h) ∧
      (∀ x : Word, lookup (nc2EvalGates x res.1 []) res.2 =
        if isAnd then ws.all (lookup (nc2EvalGates x buf []))
        else ws.any (lookup (nc2EvalGates x buf []))) := by
  intro h
  induction h with
  | zero =>
      intro buf ws D hlen hvb hws
      cases ws with
      | nil =>
          dsimp only [emitBalancedBoolNC2]
          refine ⟨⟨[.const isAnd], rfl⟩, by simp, by simp,
            nc2GatesValid_append_one buf _ hvb rfl,
            by rw [nc2Depths_getD_last]; exact Nat.zero_le _,
            fun u hu1 hu2 => ?_, fun x => ?_⟩
          · simp at hu2; have heq : u = buf.length := by omega
            subst heq; rw [nc2Depths_getD_last]; exact Nat.zero_le _
          · rw [nc2EvalGates_lookup_last]; cases isAnd <;> rfl
      | cons w rest =>
          cases rest with
          | nil =>
              dsimp only [emitBalancedBoolNC2]
              obtain ⟨hw_lt, hw_d⟩ := hws w List.mem_cons_self
              refine ⟨⟨[], by simp⟩, by simp, hw_lt, hvb, by omega,
                fun _ hu1 hu2 => absurd hu2 (Nat.not_lt_of_ge hu1), fun x => ?_⟩
              cases isAnd <;> simp
          | cons w₂ rest' =>
              simp at hlen
  | succ h ih =>
      intro buf ws D hlen hvb hws
      cases ws with
      | nil =>
          dsimp only [emitBalancedBoolNC2]
          refine ⟨⟨[.const isAnd], rfl⟩, by simp, by simp,
            nc2GatesValid_append_one buf _ hvb rfl,
            by rw [nc2Depths_getD_last]; exact Nat.zero_le _,
            fun u hu1 hu2 => ?_, fun x => ?_⟩
          · simp at hu2; have heq : u = buf.length := by omega
            subst heq; rw [nc2Depths_getD_last]; exact Nat.zero_le _
          · rw [nc2EvalGates_lookup_last]; cases isAnd <;> rfl
      | cons w₁ rest₁ =>
          cases rest₁ with
          | nil =>
              dsimp only [emitBalancedBoolNC2]
              obtain ⟨hw_lt, hw_d⟩ := hws w₁ List.mem_cons_self
              refine ⟨⟨[], by simp⟩, by simp, hw_lt, hvb, by omega,
                fun _ hu1 hu2 => absurd hu2 (Nat.not_lt_of_ge hu1), fun x => ?_⟩
              cases isAnd <;> simp
          | cons w₂ rest₂ =>
              let wsFull := w₁ :: w₂ :: rest₂
              let mid := wsFull.length / 2
              have hlen2 : 2 ≤ wsFull.length := by simp [wsFull]
              have hpow_succ : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ, Nat.mul_comm]
              have hlen_ws : wsFull.length ≤ 2 * 2 ^ h := by
                dsimp only [wsFull]; rw [← hpow_succ]; exact hlen
              have hmid_pos : 1 ≤ mid := by dsimp only [mid]; omega
              have hmid_lt : mid < wsFull.length := by dsimp only [mid]; omega
              have htake_len : (wsFull.take mid).length ≤ 2 ^ h := by
                rw [List.length_take_of_le (Nat.le_of_lt hmid_lt)]; dsimp only [mid]; omega
              have hdrop_len : (wsFull.drop mid).length ≤ 2 ^ h := by
                rw [List.length_drop]; dsimp only [mid]; omega
              have spL := ih buf (wsFull.take mid) D htake_len hvb
                fun w hw => hws w (List.mem_of_mem_take hw)
              rcases hL_eq : emitBalancedBoolNC2 isAnd h buf (wsFull.take mid) with ⟨buf₁, wl⟩
              rw [hL_eq] at spL
              rcases spL with ⟨⟨sfxL, hbuf₁⟩, hlenL, hwl_lt, hvb₁, hdl_out, hdl_new, hevL⟩
              dsimp only at hbuf₁ hlenL hwl_lt hvb₁ hdl_out hdl_new hevL
              have hbuf_le₁ : buf.length ≤ buf₁.length := by rw [hbuf₁, List.length_append]; omega
              have spR := ih buf₁ (wsFull.drop mid) D hdrop_len hvb₁ fun w hw => by
                obtain ⟨hw_b, hw_d⟩ := hws w (List.mem_of_mem_drop hw)
                refine ⟨Nat.lt_of_lt_of_le hw_b hbuf_le₁, ?_⟩
                rw [hbuf₁, nc2Depths_getD_mono buf sfxL hw_b]
                exact hw_d
              rcases hR_eq : emitBalancedBoolNC2 isAnd h buf₁ (wsFull.drop mid) with ⟨buf₂, wr⟩
              rw [hR_eq] at spR
              rcases spR with ⟨⟨sfxR, hbuf₂⟩, hlenR, hwr_lt, hvb₂, hdr_out, hdr_new, hevR⟩
              dsimp only at hbuf₂ hlenR hwr_lt hvb₂ hdr_out hdr_new hevR
              have hbuf₁_le₂ : buf₁.length ≤ buf₂.length := by rw [hbuf₂, List.length_append]; omega
              have hwl_lt₂ : wl < buf₂.length := Nat.lt_of_lt_of_le hwl_lt hbuf₁_le₂
              let binGate : NC2Gate := if isAnd then .andGate wl wr else .orGate wl wr
              have hres_eq : emitBalancedBoolNC2 isAnd (h + 1) buf wsFull =
                  (buf₂ ++ [binGate], buf₂.length) := by
                dsimp only [emitBalancedBoolNC2, wsFull]
                change (let x := emitBalancedBoolNC2 isAnd h buf (wsFull.take mid)
                  let y := emitBalancedBoolNC2 isAnd h x.1 (wsFull.drop mid)
                  (y.1 ++ [if isAnd then .andGate x.2 y.2 else .orGate x.2 y.2], y.1.length)) = _
                dsimp only
                rw [hL_eq, hR_eq]
              change (let res := emitBalancedBoolNC2 isAnd (h + 1) buf wsFull; _)
              rw [hres_eq]
              dsimp only
              have hdl_in₂ : (nc2Depths buf₂).getD wl 0 ≤ D + h := by
                rw [hbuf₂, nc2Depths_getD_mono buf₁ sfxR hwl_lt]
                exact hdl_out
              have hbin_d : nc2GateDepth (nc2Depths buf₂) binGate ≤ D + (h + 1) := by
                dsimp only [binGate]
                cases isAnd <;> simp only [↓reduceIte, Bool.false_eq_true, nc2GateDepth] <;> omega
              have hsum_td : (wsFull.take mid).length + (wsFull.drop mid).length = wsFull.length := by
                rw [← List.length_append, List.take_append_drop]
              have htk_ne : wsFull.take mid ≠ [] := by
                intro h0; have hl0 := congrArg List.length h0
                rw [List.length_take_of_le (Nat.le_of_lt hmid_lt), List.length_nil] at hl0
                dsimp only [mid] at hl0; omega
              have hdr_ne : wsFull.drop mid ≠ [] := by
                intro h0; have hl0 := congrArg List.length h0
                rw [List.length_drop] at hl0; simp at hl0; omega
              have htk_pos : 1 ≤ (wsFull.take mid).length := by
                rw [List.length_take_of_le (Nat.le_of_lt hmid_lt)]; exact hmid_pos
              have hdr_pos : 1 ≤ (wsFull.drop mid).length := by
                rw [List.length_drop]; have : mid < wsFull.length := hmid_lt; omega
              simp only [htk_ne, ↓reduceIte] at hlenL
              simp only [hdr_ne, ↓reduceIte] at hlenR
              refine ⟨⟨sfxL ++ sfxR ++ [binGate], by
                  rw [hbuf₂, hbuf₁]; simp only [List.append_assoc]⟩,
                by
                  rw [List.length_append, List.length_singleton]
                  simp only [reduceCtorEq, ↓reduceIte]
                  have hws_eq : (w₁ :: w₂ :: rest₂).length = wsFull.length := rfl
                  rw [hws_eq]
                  omega,
                by rw [List.length_append, List.length_singleton]; omega,
                nc2GatesValid_append_one buf₂ binGate hvb₂
                  (by dsimp only [binGate]; cases isAnd <;> simp [NC2Gate.valid, hwl_lt₂, hwr_lt]),
                by rw [nc2Depths_getD_last]; exact hbin_d,
                fun u hu1 hu2 => ?_, fun x => ?_⟩
              · rw [List.length_append, List.length_singleton] at hu2
                by_cases hu_lt₂ : u < buf₂.length
                · rw [nc2Depths_getD_mono buf₂ [binGate] hu_lt₂]
                  by_cases hu_lt₁ : u < buf₁.length
                  · rw [hbuf₂, nc2Depths_getD_mono buf₁ sfxR hu_lt₁]
                    have := hdl_new u hu1 hu_lt₁; omega
                  · have := hdr_new u (by omega) hu_lt₂; omega
                · have hueq : u = buf₂.length := by omega
                  subst hueq; rw [nc2Depths_getD_last]; exact hbin_d
              · rw [nc2EvalGates_lookup_last]
                have hwl_ev : lookup (nc2EvalGates x buf₂ []) wl =
                    lookup (nc2EvalGates x buf₁ []) wl := by
                  rw [hbuf₂, nc2EvalGates_lookup_mono x buf₁ sfxR hwl_lt]
                have hevR_buf : (if isAnd then (wsFull.drop mid).all (lookup (nc2EvalGates x buf₁ []))
                    else (wsFull.drop mid).any (lookup (nc2EvalGates x buf₁ []))) =
                    (if isAnd then (wsFull.drop mid).all (lookup (nc2EvalGates x buf []))
                    else (wsFull.drop mid).any (lookup (nc2EvalGates x buf []))) := by
                  cases isAnd with
                  | true =>
                      simp only [↓reduceIte]
                      apply list_all_congr_mem
                      intro w hw
                      have hw_b := (hws w (List.mem_of_mem_drop hw)).1
                      rw [hbuf₁, nc2EvalGates_lookup_mono x buf sfxL hw_b]
                  | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte]
                      apply list_any_congr_mem
                      intro w hw
                      have hw_b := (hws w (List.mem_of_mem_drop hw)).1
                      rw [hbuf₁, nc2EvalGates_lookup_mono x buf sfxL hw_b]
                have hsplit_ws : w₁ :: w₂ :: rest₂ = wsFull.take mid ++ wsFull.drop mid :=
                  (List.take_append_drop mid wsFull).symm
                dsimp only [binGate]
                cases isAnd with
                | true =>
                    simp only [↓reduceIte, NC2Gate.eval, hwl_ev, hevL x, hevR x]
                    simp only [↓reduceIte] at hevR_buf
                    rw [hevR_buf]
                    conv_rhs => rw [hsplit_ws, List.all_append]
                | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte, NC2Gate.eval, hwl_ev, hevL x, hevR x]
                    simp only [Bool.false_eq_true, ↓reduceIte] at hevR_buf
                    rw [hevR_buf]
                    conv_rhs => rw [hsplit_ws, List.any_append]

/-- Emits a linear OR chain over wire list `ws` in an `NC2Gate` buffer (used for fixed-width
`m`-way residue convolution where `m` is a constant modulus). -/
def emitLinearOrNC2 : List NC2Gate → List Nat → List NC2Gate × Nat
  | buf, [] => (buf ++ [.const false], buf.length)
  | buf, w :: ws =>
      let (buf₁, wRest) := emitLinearOrNC2 buf ws
      (buf₁ ++ [.orGate w wRest], buf₁.length)

private theorem emitLinearOrNC2_spec (vc : Nat) :
    ∀ (ws : List Nat) (buf : List NC2Gate) (D : Nat),
      nc2GatesValid vc buf →
      (∀ w ∈ ws, w < buf.length ∧ (nc2Depths buf).getD w 0 ≤ D) →
      let res := emitLinearOrNC2 buf ws
      (∃ sfx, res.1 = buf ++ sfx) ∧
      res.1.length = buf.length + ws.length + 1 ∧
      res.2 < res.1.length ∧
      nc2GatesValid vc res.1 ∧
      (nc2Depths res.1).getD res.2 0 ≤ D + ws.length ∧
      (∀ u, buf.length ≤ u → u < res.1.length → (nc2Depths res.1).getD u 0 ≤ D + ws.length) ∧
      (∀ x : Word, lookup (nc2EvalGates x res.1 []) res.2 =
        ws.any (lookup (nc2EvalGates x buf []))) := by
  intro ws
  induction ws with
  | nil =>
      intro buf D hvb _
      dsimp only [emitLinearOrNC2]
      refine ⟨⟨[.const false], rfl⟩, by simp, by simp,
        nc2GatesValid_append_one buf _ hvb rfl,
        by rw [nc2Depths_getD_last]; exact Nat.zero_le _,
        fun u hu1 hu2 => ?_, fun x => ?_⟩
      · simp at hu2; have heq : u = buf.length := by omega
        subst heq; rw [nc2Depths_getD_last]; exact Nat.zero_le _
      · rw [nc2EvalGates_lookup_last]; rfl
  | cons w ws ih =>
      intro buf D hvb hws
      obtain ⟨hw_lt, hw_d⟩ := hws w List.mem_cons_self
      have sp := ih buf D hvb fun u hu => hws u (List.mem_cons_of_mem _ hu)
      rcases hR : emitLinearOrNC2 buf ws with ⟨buf₁, wRest⟩
      rw [hR] at sp
      rcases sp with ⟨⟨sfx, hbuf₁⟩, hlen₁, hwR_lt, hvb₁, hdR_out, hdR_new, hevR⟩
      dsimp only at hbuf₁ hlen₁ hwR_lt hvb₁ hdR_out hdR_new hevR
      have hbuf_le₁ : buf.length ≤ buf₁.length := by rw [hbuf₁, List.length_append]; omega
      have hw_lt₁ : w < buf₁.length := Nat.lt_of_lt_of_le hw_lt hbuf_le₁
      have hw_d₁ : (nc2Depths buf₁).getD w 0 ≤ D := by
        rw [hbuf₁, nc2Depths_getD_mono buf sfx hw_lt]; exact hw_d
      have hres_eq : emitLinearOrNC2 buf (w :: ws) = (buf₁ ++ [.orGate w wRest], buf₁.length) := by
        dsimp only [emitLinearOrNC2]
        change (let x := emitLinearOrNC2 buf ws; (x.1 ++ [.orGate w x.2], x.1.length)) = _
        rw [hR]
      change (let res := emitLinearOrNC2 buf (w :: ws); _)
      rw [hres_eq]
      have hor_d : nc2GateDepth (nc2Depths buf₁) (.orGate w wRest) ≤ D + (w :: ws).length := by
        dsimp only [nc2GateDepth, List.length_cons]
        omega
      refine ⟨⟨sfx ++ [.orGate w wRest], by rw [hbuf₁, List.append_assoc]⟩,
        by rw [List.length_append, List.length_singleton, hlen₁, List.length_cons]; omega,
        by rw [List.length_append, List.length_singleton]; omega,
        nc2GatesValid_append_one buf₁ _ hvb₁ (by simp [NC2Gate.valid, hw_lt₁, hwR_lt]),
        by rw [nc2Depths_getD_last]; exact hor_d,
        fun u hu1 hu2 => ?_, fun x => ?_⟩
      · rw [List.length_append, List.length_singleton] at hu2
        by_cases hlt : u < buf₁.length
        · rw [nc2Depths_getD_mono buf₁ [.orGate w wRest] hlt]
          have := hdR_new u hu1 hlt
          dsimp only [List.length_cons]; omega
        · have hueq : u = buf₁.length := by omega
          subst hueq; rw [nc2Depths_getD_last]; exact hor_d
      · rw [nc2EvalGates_lookup_last]
        dsimp only [NC2Gate.eval, List.any_cons]
        rw [hevR x, hbuf₁, nc2EvalGates_lookup_mono x buf sfx hw_lt]

/-- Emits one residue `r < m` of the modular sum of two `m`-wire one-hot residue vectors `vL, vR`
in `NC2Gate`s (`2 * m + 1` gates, depth `+ (m + 1)`). -/
def emitModAddSingleNC2 (m r : Nat) (buf : List NC2Gate) (vL vR : Nat → Nat) :
    List NC2Gate × Nat :=
  let base := buf.length
  let ands := (List.range m).map fun i => NC2Gate.andGate (vL i) (vR ((r + m - i) % m))
  emitLinearOrNC2 (buf ++ ands) ((List.range m).map (base + ·))

private theorem emitModAddSingleNC2_spec {vc m : Nat} (hm : 1 ≤ m) (r : Nat) (hr : r < m)
    (buf : List NC2Gate) (vL vR : Nat → Nat) (D : Nat)
    (hvb : nc2GatesValid vc buf)
    (hvL : ∀ i < m, vL i < buf.length ∧ (nc2Depths buf).getD (vL i) 0 ≤ D)
    (hvR : ∀ i < m, vR i < buf.length ∧ (nc2Depths buf).getD (vR i) 0 ≤ D)
    (cL cR : Word → Nat)
    (hevL : ∀ (x : Word) (i : Nat), i < m →
      lookup (nc2EvalGates x buf []) (vL i) = decide (cL x % m = i))
    (hevR : ∀ (x : Word) (i : Nat), i < m →
      lookup (nc2EvalGates x buf []) (vR i) = decide (cR x % m = i)) :
    let res := emitModAddSingleNC2 m r buf vL vR
    (∃ sfx, res.1 = buf ++ sfx) ∧
    res.1.length = buf.length + (2 * m + 1) ∧
    res.2 < res.1.length ∧
    nc2GatesValid vc res.1 ∧
    (nc2Depths res.1).getD res.2 0 ≤ D + m + 1 ∧
    (∀ u, buf.length ≤ u → u < res.1.length → (nc2Depths res.1).getD u 0 ≤ D + m + 1) ∧
    (∀ x : Word, lookup (nc2EvalGates x res.1 []) res.2 =
      decide ((cL x + cR x) % m = r)) := by
  let base := buf.length
  -- Step 1: induction on `k ≤ m` for appending the `k` `.andGate`s
  have hands_step : ∀ k ≤ m,
      let ak := (List.range k).map fun i => NC2Gate.andGate (vL i) (vR ((r + m - i) % m))
      let bk := buf ++ ak
      bk.length = base + k ∧
      nc2GatesValid vc bk ∧
      (∀ j < k, (nc2Depths bk).getD (base + j) 0 ≤ D + 1) ∧
      (∀ x : Word, ∀ j < k,
        lookup (nc2EvalGates x bk []) (base + j) =
          (lookup (nc2EvalGates x buf []) (vL j) &&
           lookup (nc2EvalGates x buf []) (vR ((r + m - j) % m)))) := by
    intro k
    induction k with
    | zero =>
        intro _
        exact ⟨by simp [base], by simpa using hvb,
          fun _ hj => absurd hj (Nat.not_lt_zero _),
          fun _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
    | succ k ih =>
        intro hk
        dsimp only
        let ak := (List.range k).map fun i => NC2Gate.andGate (vL i) (vR ((r + m - i) % m))
        let bk := buf ++ ak
        have ih' : bk.length = base + k ∧ nc2GatesValid vc bk ∧
            (∀ j < k, (nc2Depths bk).getD (base + j) 0 ≤ D + 1) ∧
            (∀ x : Word, ∀ j < k,
              lookup (nc2EvalGates x bk []) (base + j) =
                (lookup (nc2EvalGates x buf []) (vL j) &&
                 lookup (nc2EvalGates x buf []) (vR ((r + m - j) % m)))) := ih (by omega)
        obtain ⟨hlen_k, hvb_k, hd_k, hev_k⟩ := ih'
        let idxR := (r + m - k) % m
        have hidxR_lt : idxR < m := Nat.mod_lt _ hm
        obtain ⟨hvLk_lt, hvLk_d⟩ := hvL k (by omega)
        obtain ⟨hvRk_lt, hvRk_d⟩ := hvR idxR hidxR_lt
        let gNew := NC2Gate.andGate (vL k) (vR idxR)
        have heq_ak : (buf ++ ((List.range (k + 1)).map fun i =>
            NC2Gate.andGate (vL i) (vR ((r + m - i) % m)))) = bk ++ [gNew] := by
          rw [List.range_succ, List.map_append, List.map_cons, List.map_nil, ← List.append_assoc]
        rw [heq_ak]
        have hbase_le : base ≤ bk.length := by omega
        have hvLk_bk : vL k < bk.length := Nat.lt_of_lt_of_le hvLk_lt hbase_le
        have hvRk_bk : vR idxR < bk.length := Nat.lt_of_lt_of_le hvRk_lt hbase_le
        have hd_gNew : nc2GateDepth (nc2Depths bk) gNew ≤ D + 1 := by
          dsimp only [gNew, nc2GateDepth]
          have hd1 : (nc2Depths bk).getD (vL k) 0 ≤ D := by
            dsimp only [bk]; rw [nc2Depths_getD_mono buf ak hvLk_lt]; exact hvLk_d
          have hd2 : (nc2Depths bk).getD (vR idxR) 0 ≤ D := by
            dsimp only [bk]; rw [nc2Depths_getD_mono buf ak hvRk_lt]; exact hvRk_d
          omega
        refine ⟨by rw [List.length_append, List.length_singleton, hlen_k]; omega,
          nc2GatesValid_append_one bk gNew hvb_k (by simp [gNew, NC2Gate.valid, hvLk_bk, hvRk_bk]),
          fun j hj => ?_, fun x j hj => ?_⟩
        · by_cases hjk : j < k
          · rw [nc2Depths_getD_mono bk [gNew] (by omega)]
            exact hd_k j hjk
          · have hjeq : j = k := by omega
            subst hjeq
            have hbk_eq : base + j = bk.length := hlen_k.symm
            rw [hbk_eq, nc2Depths_getD_last]
            exact hd_gNew
        · by_cases hjk : j < k
          · rw [nc2EvalGates_lookup_mono x bk [gNew] (by omega)]
            exact hev_k x j hjk
          · have hjeq : j = k := by omega
            subst hjeq
            have hbk_eq : base + j = bk.length := hlen_k.symm
            rw [hbk_eq, nc2EvalGates_lookup_last]
            dsimp only [gNew, NC2Gate.eval, bk]
            rw [nc2EvalGates_lookup_mono x buf ak hvLk_lt,
              nc2EvalGates_lookup_mono x buf ak hvRk_lt]
  obtain ⟨hb_len, hb_vb, hb_d, hb_ev⟩ := hands_step m (Nat.le_refl m)
  let ands := (List.range m).map fun i => NC2Gate.andGate (vL i) (vR ((r + m - i) % m))
  let bufA := buf ++ ands
  let orWires := (List.range m).map (base + ·)
  have hor_in : ∀ w ∈ orWires, w < bufA.length ∧ (nc2Depths bufA).getD w 0 ≤ D + 1 := by
    intro w hw
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
    have hj_lt : j < m := List.mem_range.mp hj
    have h1 : bufA.length = base + m := hb_len
    exact ⟨by omega, hb_d j hj_lt⟩
  have spOr := emitLinearOrNC2_spec vc orWires bufA (D + 1) hb_vb hor_in
  rcases hOr : emitLinearOrNC2 bufA orWires with ⟨outB, outW⟩
  rw [hOr] at spOr
  rcases spOr with ⟨⟨sfxOr, houtB⟩, hout_len, houtW_lt, hout_vb, hd_out, hd_new, hevOr⟩
  dsimp only at houtB hout_len houtW_lt hout_vb hd_out hd_new hevOr
  have hor_wlen : orWires.length = m := by dsimp only [orWires]; rw [List.length_map, List.length_range]
  have hres_eq : emitModAddSingleNC2 m r buf vL vR = (outB, outW) := hOr
  change (let res := emitModAddSingleNC2 m r buf vL vR; _)
  rw [hres_eq]
  dsimp only
  have hb_len' : bufA.length = buf.length + m := hb_len
  refine ⟨⟨ands ++ sfxOr, by rw [houtB]; dsimp only [bufA]; rw [List.append_assoc]⟩,
    by rw [hout_len, hb_len', hor_wlen]; omega,
    houtW_lt, hout_vb,
    by rw [hor_wlen] at hd_out; omega,
    fun u hu1 hu2 => ?_, fun x => ?_⟩
  · by_cases huA : u < bufA.length
    · rw [houtB, nc2Depths_getD_mono bufA sfxOr huA]
      have hj : u - base < m := by dsimp only [base]; omega
      have hueq : u = base + (u - base) := by dsimp only [base]; omega
      rw [hueq]
      dsimp only [bufA, ands]
      have := hb_d (u - base) hj; omega
    · have := hd_new u (Nat.le_of_not_lt huA) hu2
      rw [hor_wlen] at this; omega
  · rw [hevOr x]
    dsimp only [orWires]
    rw [List.any_map]
    apply Bool.eq_iff_iff.mpr
    rw [List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨i, hi_rng, htrue⟩
      have hi : i < m := List.mem_range.mp hi_rng
      dsimp only [Function.comp_apply] at htrue
      rw [hb_ev x i hi, hevL x i hi, hevR x ((r + m - i) % m) (Nat.mod_lt _ hm),
        Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at htrue
      have hsum_mod : (cL x + cR x) % m = (i + (r + m - i) % m) % m := by
        rw [Nat.add_mod (cL x), htrue.1, htrue.2]
      have hcancel : (i + (r + m - i) % m) % m = r := by
        rw [Nat.add_mod_mod]
        have hsub : i + (r + m - i) = r + m := by omega
        rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
      exact hsum_mod.trans hcancel
    · intro hmod
      let i := cL x % m
      have hi : i < m := Nat.mod_lt _ hm
      refine ⟨i, List.mem_range.mpr hi, ?_⟩
      dsimp only [Function.comp_apply]
      rw [hb_ev x i hi, hevL x i hi, hevR x ((r + m - i) % m) (Nat.mod_lt _ hm),
        Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
      refine ⟨rfl, ?_⟩
      -- Show `cR x % m = (r + m - i) % m` from `(cL x + cR x) % m = r`
      have h1 : (i + cR x % m) % m = r := by
        dsimp only [i]; rw [← Nat.add_mod, hmod]
      have h2 : ((i + cR x % m) + (m - i)) % m = (r + (m - i)) % m := by
        rw [Nat.add_mod (i + cR x % m), h1, Nat.add_mod_mod]
      have h3 : (i + cR x % m) + (m - i) = cR x % m + m := by omega
      have h4 : r + (m - i) = r + m - i := by omega
      rw [h3, Nat.add_mod_right, Nat.mod_mod, h4] at h2
      exact h2

/-- Emits all `m` output residue wires for the modular sum of two `m`-wire one-hot residue vectors
`vL, vR` (`m * (2 * m + 1)` gates, depth `+ (m + 1)`). -/
def emitModAddNC2 (m : Nat) (buf : List NC2Gate) (vL vR : Nat → Nat) :
    List NC2Gate × (Nat → Nat) :=
  let step (st : List NC2Gate × List Nat) (r : Nat) : List NC2Gate × List Nat :=
    let res := emitModAddSingleNC2 m r st.1 vL vR
    (res.1, st.2 ++ [res.2])
  let fin := (List.range m).foldl step (buf, [])
  (fin.1, fun r => fin.2.getD r 0)

private theorem emitModAddNC2_spec {vc m : Nat} (hm : 1 ≤ m)
    (buf : List NC2Gate) (vL vR : Nat → Nat) (D : Nat)
    (hvb : nc2GatesValid vc buf)
    (hvL : ∀ i < m, vL i < buf.length ∧ (nc2Depths buf).getD (vL i) 0 ≤ D)
    (hvR : ∀ i < m, vR i < buf.length ∧ (nc2Depths buf).getD (vR i) 0 ≤ D)
    (cL cR : Word → Nat)
    (hevL : ∀ (x : Word) (i : Nat), i < m →
      lookup (nc2EvalGates x buf []) (vL i) = decide (cL x % m = i))
    (hevR : ∀ (x : Word) (i : Nat), i < m →
      lookup (nc2EvalGates x buf []) (vR i) = decide (cR x % m = i)) :
    let res := emitModAddNC2 m buf vL vR
    (∃ sfx, res.1 = buf ++ sfx) ∧
    res.1.length = buf.length + m * (2 * m + 1) ∧
    nc2GatesValid vc res.1 ∧
    (∀ r < m, res.2 r < res.1.length ∧ (nc2Depths res.1).getD (res.2 r) 0 ≤ D + m + 1) ∧
    (∀ u, buf.length ≤ u → u < res.1.length → (nc2Depths res.1).getD u 0 ≤ D + m + 1) ∧
    (∀ (x : Word) (r : Nat), r < m →
      lookup (nc2EvalGates x res.1 []) (res.2 r) = decide ((cL x + cR x) % m = r)) := by
  let step (st : List NC2Gate × List Nat) (r : Nat) : List NC2Gate × List Nat :=
    let res := emitModAddSingleNC2 m r st.1 vL vR
    (res.1, st.2 ++ [res.2])
  have hfold : ∀ k ≤ m,
      let st := (List.range k).foldl step (buf, [])
      (∃ sfx, st.1 = buf ++ sfx) ∧
      st.1.length = buf.length + k * (2 * m + 1) ∧
      st.2.length = k ∧
      nc2GatesValid vc st.1 ∧
      (∀ r < k, st.2.getD r 0 < st.1.length ∧
        (nc2Depths st.1).getD (st.2.getD r 0) 0 ≤ D + m + 1) ∧
      (∀ u, buf.length ≤ u → u < st.1.length → (nc2Depths st.1).getD u 0 ≤ D + m + 1) ∧
      (∀ (x : Word) (r : Nat), r < k →
        lookup (nc2EvalGates x st.1 []) (st.2.getD r 0) = decide ((cL x + cR x) % m = r)) := by
    intro k
    induction k with
    | zero =>
        intro _
        exact ⟨⟨[], by simp⟩, by simp, rfl, hvb,
          fun _ hr => absurd hr (Nat.not_lt_zero _),
          fun _ hu1 hu2 => absurd hu2 (Nat.not_lt_of_ge hu1),
          fun _ _ hr => absurd hr (Nat.not_lt_zero _)⟩
    | succ k ih =>
        intro hk
        let st := (List.range k).foldl step (buf, [])
        have ih' : (∃ sfx, st.1 = buf ++ sfx) ∧
            st.1.length = buf.length + k * (2 * m + 1) ∧
            st.2.length = k ∧
            nc2GatesValid vc st.1 ∧
            (∀ r < k, st.2.getD r 0 < st.1.length ∧
              (nc2Depths st.1).getD (st.2.getD r 0) 0 ≤ D + m + 1) ∧
            (∀ u, buf.length ≤ u → u < st.1.length → (nc2Depths st.1).getD u 0 ≤ D + m + 1) ∧
            (∀ (x : Word) (r : Nat), r < k →
              lookup (nc2EvalGates x st.1 []) (st.2.getD r 0) =
                decide ((cL x + cR x) % m = r)) := ih (by omega)
        rcases ih' with ⟨⟨sfx₁, hst₁⟩, hlen₁, hwlen₁, hvb₁, hwk, hduk, hevk⟩
        have hbuf_le : buf.length ≤ st.1.length := by omega
        have hvL₁ : ∀ i < m, vL i < st.1.length ∧ (nc2Depths st.1).getD (vL i) 0 ≤ D := by
          intro i hi; obtain ⟨hlt, hd⟩ := hvL i hi
          refine ⟨Nat.lt_of_lt_of_le hlt hbuf_le, ?_⟩
          rw [hst₁, nc2Depths_getD_mono buf sfx₁ hlt]; exact hd
        have hvR₁ : ∀ i < m, vR i < st.1.length ∧ (nc2Depths st.1).getD (vR i) 0 ≤ D := by
          intro i hi; obtain ⟨hlt, hd⟩ := hvR i hi
          refine ⟨Nat.lt_of_lt_of_le hlt hbuf_le, ?_⟩
          rw [hst₁, nc2Depths_getD_mono buf sfx₁ hlt]; exact hd
        have hevL₁ : ∀ (x : Word) (i : Nat), i < m →
            lookup (nc2EvalGates x st.1 []) (vL i) = decide (cL x % m = i) := by
          intro x i hi
          rw [hst₁, nc2EvalGates_lookup_mono x buf sfx₁ (hvL i hi).1]
          exact hevL x i hi
        have hevR₁ : ∀ (x : Word) (i : Nat), i < m →
            lookup (nc2EvalGates x st.1 []) (vR i) = decide (cR x % m = i) := by
          intro x i hi
          rw [hst₁, nc2EvalGates_lookup_mono x buf sfx₁ (hvR i hi).1]
          exact hevR x i hi
        have spS := emitModAddSingleNC2_spec hm k hk st.1 vL vR D hvb₁ hvL₁ hvR₁ cL cR hevL₁ hevR₁
        rcases hS : emitModAddSingleNC2 m k st.1 vL vR with ⟨b₂, w₂⟩
        rw [hS] at spS
        rcases spS with ⟨⟨sfx₂, hb₂⟩, hlen₂, hw₂_lt, hvb₂, hd₂_out, hd₂_new, hev₂⟩
        dsimp only at hb₂ hlen₂ hw₂_lt hvb₂ hd₂_out hd₂_new hev₂
        have hstep_eq : (List.range (k + 1)).foldl step (buf, []) = (b₂, st.2 ++ [w₂]) := by
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          change (let res := emitModAddSingleNC2 m k st.1 vL vR; (res.1, st.2 ++ [res.2])) = _
          dsimp only; rw [hS]
        dsimp only
        rw [hstep_eq]
        dsimp only
        refine ⟨⟨sfx₁ ++ sfx₂, by rw [hb₂, hst₁, List.append_assoc]⟩,
          by rw [hlen₂, hlen₁]; ring,
          by rw [List.length_append, hwlen₁, List.length_singleton],
          hvb₂, fun r hr => ?_, fun u hu1 hu2 => ?_, fun x r hr => ?_⟩
        · by_cases hrk : r < k
          · have hw_eq : (st.2 ++ [w₂]).getD r 0 = st.2.getD r 0 := by
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by rw [hwlen₁]; exact hrk),
                ← List.getD_eq_getElem?_getD]
            rw [hw_eq]
            obtain ⟨hlt_r, hd_r⟩ := hwk r hrk
            refine ⟨by omega, ?_⟩
            rw [hb₂, nc2Depths_getD_mono st.1 sfx₂ hlt_r]; exact hd_r
          · have hreq : r = k := by omega
            subst hreq
            have hw_eq : (st.2 ++ [w₂]).getD r 0 = w₂ := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hwlen₁),
                hwlen₁, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            rw [hw_eq]; exact ⟨hw₂_lt, hd₂_out⟩
        · by_cases hu_st : u < st.1.length
          · rw [hb₂, nc2Depths_getD_mono st.1 sfx₂ hu_st]
            exact hduk u hu1 hu_st
          · exact hd₂_new u (Nat.le_of_not_lt hu_st) hu2
        · by_cases hrk : r < k
          · have hw_eq : (st.2 ++ [w₂]).getD r 0 = st.2.getD r 0 := by
              rw [List.getD_eq_getElem?_getD,
                List.getElem?_append_left (by rw [hwlen₁]; exact hrk),
                ← List.getD_eq_getElem?_getD]
            rw [hw_eq, hb₂, nc2EvalGates_lookup_mono x st.1 sfx₂ (hwk r hrk).1]
            exact hevk x r hrk
          · have hreq : r = k := by omega
            subst hreq
            have hw_eq : (st.2 ++ [w₂]).getD r 0 = w₂ := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hwlen₁),
                hwlen₁, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
            rw [hw_eq]; exact hev₂ x
  obtain ⟨hsfx, hlen, _, hvbF, hwF, hduF, hevF⟩ := hfold m (Nat.le_refl m)
  exact ⟨hsfx, hlen, hvbF, hwF, hduF, hevF⟩

/-- Balanced divide-and-conquer compilation of the modular residue vector of `ws` (`m ≥ 2`) into
an `NC2Gate` buffer, achieving depth `≤ D + h * (m + 1)` when `ws.length ≤ 2 ^ h`. -/
def emitModListNC2 (m : Nat) : Nat → List NC2Gate → List Nat → List NC2Gate × (Nat → Nat)
  | _, buf, [] =>
      (buf ++ [.const false, .const true], fun r => if r = 0 then buf.length + 1 else buf.length)
  | _, buf, [w] =>
      (buf ++ [.const false, .notGate w],
       fun r => if r = 0 then buf.length + 1 else if r = 1 then w else buf.length)
  | 0, buf, _ :: _ :: _ =>
      (buf ++ [.const false, .const true], fun r => if r = 0 then buf.length + 1 else buf.length)
  | h + 1, buf, w₁ :: w₂ :: rest =>
      let ws := w₁ :: w₂ :: rest
      let mid := ws.length / 2
      let (buf₁, vL) := emitModListNC2 m h buf (ws.take mid)
      let (buf₂, vR) := emitModListNC2 m h buf₁ (ws.drop mid)
      emitModAddNC2 m buf₂ vL vR

private theorem emitModListNC2_spec (vc m : Nat) (hm : 2 ≤ m) :
    let C_mod := m * (2 * m + 1) + 2
    ∀ (h : Nat) (buf : List NC2Gate) (ws : List Nat) (D : Nat),
      ws.length ≤ 2 ^ h →
      nc2GatesValid vc buf →
      (∀ w ∈ ws, w < buf.length ∧ (nc2Depths buf).getD w 0 ≤ D) →
      let res := emitModListNC2 m h buf ws
      (∃ sfx, res.1 = buf ++ sfx) ∧
      res.1.length ≤ buf.length + (if ws = [] then C_mod else (2 * ws.length - 1) * C_mod) ∧
      nc2GatesValid vc res.1 ∧
      (∀ r < m, res.2 r < res.1.length ∧ (nc2Depths res.1).getD (res.2 r) 0 ≤ D + h * (m + 1)) ∧
      (∀ u, buf.length ≤ u → u < res.1.length → (nc2Depths res.1).getD u 0 ≤ D + h * (m + 1)) ∧
      (∀ (x : Word) (r : Nat), r < m →
        lookup (nc2EvalGates x res.1 []) (res.2 r) =
          decide ((ws.filter (lookup (nc2EvalGates x buf []))).length % m = r)) := by
  intro C_mod h
  have hC2 : 2 ≤ C_mod := by dsimp only [C_mod]; omega
  -- Shared proofs for `[]` and `[w]`
  have hnil_case : ∀ (h₀ : Nat) (buf : List NC2Gate) (D : Nat),
      nc2GatesValid vc buf →
      let b1 := buf ++ [.const false]
      let b2 := b1 ++ [.const true]
      let v (r : Nat) := if r = 0 then buf.length + 1 else buf.length
      (∃ sfx, b2 = buf ++ sfx) ∧
      b2.length ≤ buf.length + C_mod ∧
      nc2GatesValid vc b2 ∧
      (∀ r < m, v r < b2.length ∧ (nc2Depths b2).getD (v r) 0 ≤ D + h₀ * (m + 1)) ∧
      (∀ u, buf.length ≤ u → u < b2.length → (nc2Depths b2).getD u 0 ≤ D + h₀ * (m + 1)) ∧
      (∀ (x : Word) (r : Nat), r < m →
        lookup (nc2EvalGates x b2 []) (v r) = decide (0 % m = r)) := by
    intro h₀ buf D hvb b1 b2 v
    have hvb1 : nc2GatesValid vc b1 := nc2GatesValid_append_one buf (.const false) hvb rfl
    have hvb2 : nc2GatesValid vc b2 := nc2GatesValid_append_one b1 (.const true) hvb1 rfl
    have hb1_len : b1.length = buf.length + 1 := by simp [b1]
    have hb2_len : b2.length = buf.length + 2 := by simp [b2, b1]
    have hd0 : (nc2Depths b2).getD buf.length 0 = 0 := by
      dsimp only [b2]; rw [nc2Depths_getD_mono b1 [.const true] (by omega)]
      dsimp only [b1]; rw [nc2Depths_getD_last]; rfl
    have hd1 : (nc2Depths b2).getD (buf.length + 1) 0 = 0 := by
      dsimp only [b2]; rw [← hb1_len, nc2Depths_getD_last]; rfl
    refine ⟨⟨[.const false, .const true], by simp [b2, b1, List.append_assoc]⟩,
      by rw [hb2_len]; omega, hvb2, fun r _ => ?_,
      fun u hu1 hu2 => ?_, fun x r _ => ?_⟩
    · dsimp only [v]; split_ifs <;> [exact ⟨by omega, by rw [hd1]; omega⟩;
        exact ⟨by omega, by rw [hd0]; omega⟩]
    · rw [hb2_len] at hu2
      have hor : u = buf.length ∨ u = buf.length + 1 := by omega
      rcases hor with rfl | rfl <;> [rw [hd0]; rw [hd1]] <;> omega
    · dsimp only [v]; rw [Nat.zero_mod]
      by_cases hr0 : r = 0
      · subst hr0; simp only [↓reduceIte, decide_true]
        dsimp only [b2]; rw [← hb1_len, nc2EvalGates_lookup_last]; rfl
      · simp only [hr0, ↓reduceIte]
        have hne0 : ¬ (0 = r) := fun h => hr0 h.symm
        simp only [decide_eq_false hne0]
        dsimp only [b2]; rw [nc2EvalGates_lookup_mono x b1 [.const true] (by omega)]
        dsimp only [b1]; rw [nc2EvalGates_lookup_last]; rfl
  have hsingle_case : ∀ (h₀ : Nat) (buf : List NC2Gate) (w D : Nat),
      nc2GatesValid vc buf → w < buf.length → (nc2Depths buf).getD w 0 ≤ D →
      let b1 := buf ++ [.const false]
      let b2 := b1 ++ [.notGate w]
      let v (r : Nat) := if r = 0 then buf.length + 1 else if r = 1 then w else buf.length
      (∃ sfx, b2 = buf ++ sfx) ∧
      b2.length ≤ buf.length + C_mod ∧
      nc2GatesValid vc b2 ∧
      (∀ r < m, v r < b2.length ∧ (nc2Depths b2).getD (v r) 0 ≤ D + h₀ * (m + 1)) ∧
      (∀ u, buf.length ≤ u → u < b2.length → (nc2Depths b2).getD u 0 ≤ D + h₀ * (m + 1)) ∧
      (∀ (x : Word) (r : Nat), r < m →
        lookup (nc2EvalGates x b2 []) (v r) =
          decide (([w].filter (lookup (nc2EvalGates x buf []))).length % m = r)) := by
    intro h₀ buf w D hvb hw_lt hw_d b1 b2 v
    have hb1_len : b1.length = buf.length + 1 := by simp [b1]
    have hb2_len : b2.length = buf.length + 2 := by simp [b2, b1]
    have hvb1 : nc2GatesValid vc b1 := nc2GatesValid_append_one buf (.const false) hvb rfl
    have hvb2 : nc2GatesValid vc b2 :=
      nc2GatesValid_append_one b1 (.notGate w) hvb1 (by simp [NC2Gate.valid, hb1_len]; omega)
    have hdw_b1 : (nc2Depths b1).getD w 0 ≤ D := by
      dsimp only [b1]; rw [nc2Depths_getD_mono buf [.const false] hw_lt]; exact hw_d
    have hdw_b2 : (nc2Depths b2).getD w 0 ≤ D := by
      dsimp only [b2]; rw [nc2Depths_getD_mono b1 [.notGate w] (by omega)]; exact hdw_b1
    have hd0 : (nc2Depths b2).getD buf.length 0 = 0 := by
      dsimp only [b2]; rw [nc2Depths_getD_mono b1 [.notGate w] (by omega)]
      dsimp only [b1]; rw [nc2Depths_getD_last]; rfl
    have hd1 : (nc2Depths b2).getD (buf.length + 1) 0 ≤ D := by
      dsimp only [b2]; rw [← hb1_len, nc2Depths_getD_last]
      dsimp only [nc2GateDepth]; exact hdw_b1
    refine ⟨⟨[.const false, .notGate w], by simp [b2, b1, List.append_assoc]⟩,
      by rw [hb2_len]; omega, hvb2, fun r _ => ?_, fun u hu1 hu2 => ?_, fun x r _ => ?_⟩
    · dsimp only [v]
      by_cases hr0 : r = 0
      · simp only [hr0, ↓reduceIte]; exact ⟨by omega, by omega⟩
      · simp only [hr0, ↓reduceIte]
        by_cases hr1 : r = 1
        · simp only [hr1, ↓reduceIte]; exact ⟨by omega, by omega⟩
        · simp only [hr1, ↓reduceIte]; exact ⟨by omega, by rw [hd0]; omega⟩
    · rw [hb2_len] at hu2
      have hor : u = buf.length ∨ u = buf.length + 1 := by omega
      rcases hor with rfl | rfl <;> [rw [hd0]; skip] <;> omega
    · have hev_w_b1 : lookup (nc2EvalGates x b1 []) w = lookup (nc2EvalGates x buf []) w := by
        dsimp only [b1]; exact nc2EvalGates_lookup_mono x buf [.const false] hw_lt
      have hev_w_b2 : lookup (nc2EvalGates x b2 []) w = lookup (nc2EvalGates x buf []) w := by
        dsimp only [b2]; rw [nc2EvalGates_lookup_mono x b1 [.notGate w] (by omega)]; exact hev_w_b1
      have hev_0 : lookup (nc2EvalGates x b2 []) buf.length = false := by
        dsimp only [b2]; rw [nc2EvalGates_lookup_mono x b1 [.notGate w] (by omega)]
        dsimp only [b1]; rw [nc2EvalGates_lookup_last]; rfl
      have hev_1 : lookup (nc2EvalGates x b2 []) (buf.length + 1) =
          !(lookup (nc2EvalGates x buf []) w) := by
        dsimp only [b2]; rw [← hb1_len, nc2EvalGates_lookup_last]
        dsimp only [NC2Gate.eval]; rw [hev_w_b1]
      have h1_mod : 1 % m = 1 := Nat.mod_eq_of_lt hm
      dsimp only [v]
      rw [List.filter_cons, List.filter_nil]
      cases hbw : lookup (nc2EvalGates x buf []) w with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.zero_mod]
          by_cases hr0 : r = 0
          · subst hr0; simp [hev_1, hbw]
          · have hne0 : ¬ (0 = r) := fun h => hr0 h.symm
            simp only [hr0, ↓reduceIte, decide_eq_false hne0]
            by_cases hr1 : r = 1 <;> simp [hr1, hev_w_b2, hev_0, hbw]
      | true =>
          simp only [↓reduceIte, List.length_cons, List.length_nil, h1_mod]
          by_cases hr0 : r = 0
          · subst hr0; simp [hev_1, hbw]
          · simp only [hr0, ↓reduceIte]
            by_cases hr1 : r = 1
            · subst hr1; simp [hev_w_b2, hbw]
            · have hne1 : ¬ (1 = r) := fun h => hr1 h.symm
              simp [hr1, hne1, hev_0]
  induction h with
  | zero =>
      intro buf ws D hlen hvb hws
      cases ws with
      | nil =>
          have hn := hnil_case 0 buf D hvb
          dsimp only [emitModListNC2] at hn ⊢
          simp only [↓reduceIte, List.append_assoc, List.cons_append, List.nil_append] at hn ⊢
          exact ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2⟩
      | cons w rest =>
          cases rest with
          | nil =>
              obtain ⟨hw_lt, hw_d⟩ := hws w List.mem_cons_self
              have hs := hsingle_case 0 buf w D hvb hw_lt hw_d
              dsimp only at hs
              dsimp only [emitModListNC2]
              simp only [reduceCtorEq, ↓reduceIte, List.length_singleton,
                List.append_assoc, List.cons_append, List.nil_append] at hs ⊢
              exact ⟨hs.1, by simpa using hs.2.1, hs.2.2.1, hs.2.2.2.1,
                hs.2.2.2.2.1, hs.2.2.2.2.2⟩
          | cons _ _ => simp at hlen
  | succ h ih =>
      intro buf ws D hlen hvb hws
      cases ws with
      | nil =>
          have hn := hnil_case (h + 1) buf D hvb
          dsimp only [emitModListNC2] at hn ⊢
          simp only [↓reduceIte, List.append_assoc, List.cons_append, List.nil_append] at hn ⊢
          exact ⟨hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1, hn.2.2.2.2.1, hn.2.2.2.2.2⟩
      | cons w₁ rest₁ =>
          cases rest₁ with
          | nil =>
              obtain ⟨hw_lt, hw_d⟩ := hws w₁ List.mem_cons_self
              have hs := hsingle_case (h + 1) buf w₁ D hvb hw_lt hw_d
              dsimp only at hs
              dsimp only [emitModListNC2]
              simp only [reduceCtorEq, ↓reduceIte, List.length_singleton,
                List.append_assoc, List.cons_append, List.nil_append] at hs ⊢
              exact ⟨hs.1, by simpa using hs.2.1, hs.2.2.1, hs.2.2.2.1,
                hs.2.2.2.2.1, hs.2.2.2.2.2⟩
          | cons w₂ rest₂ =>
              let wsFull := w₁ :: w₂ :: rest₂
              let mid := wsFull.length / 2
              have hlen2 : 2 ≤ wsFull.length := by simp [wsFull]
              have hpow_succ : 2 ^ (h + 1) = 2 * 2 ^ h := by rw [Nat.pow_succ, Nat.mul_comm]
              have hlen_ws : wsFull.length ≤ 2 * 2 ^ h := by
                dsimp only [wsFull]; rw [← hpow_succ]; exact hlen
              have hmid_pos : 1 ≤ mid := by dsimp only [mid]; omega
              have hmid_lt : mid < wsFull.length := by dsimp only [mid]; omega
              have htake_len : (wsFull.take mid).length ≤ 2 ^ h := by
                rw [List.length_take_of_le (Nat.le_of_lt hmid_lt)]; dsimp only [mid]; omega
              have hdrop_len : (wsFull.drop mid).length ≤ 2 ^ h := by
                rw [List.length_drop]; dsimp only [mid]; omega
              have spL := ih buf (wsFull.take mid) D htake_len hvb
                fun w hw => hws w (List.mem_of_mem_take hw)
              rcases hL_eq : emitModListNC2 m h buf (wsFull.take mid) with ⟨buf₁, vL⟩
              rw [hL_eq] at spL
              rcases spL with ⟨⟨sfxL, hbuf₁⟩, hlenL, hvb₁, hvL_sp, hdl_new, hevL⟩
              dsimp only at hbuf₁ hlenL hvb₁ hvL_sp hdl_new hevL
              have hbuf_le₁ : buf.length ≤ buf₁.length := by rw [hbuf₁, List.length_append]; omega
              have spR := ih buf₁ (wsFull.drop mid) D hdrop_len hvb₁ fun w hw => by
                obtain ⟨hw_b, hw_d⟩ := hws w (List.mem_of_mem_drop hw)
                refine ⟨Nat.lt_of_lt_of_le hw_b hbuf_le₁, ?_⟩
                rw [hbuf₁, nc2Depths_getD_mono buf sfxL hw_b]; exact hw_d
              rcases hR_eq : emitModListNC2 m h buf₁ (wsFull.drop mid) with ⟨buf₂, vR⟩
              rw [hR_eq] at spR
              rcases spR with ⟨⟨sfxR, hbuf₂⟩, hlenR, hvb₂, hvR_sp, hdr_new, hevR⟩
              dsimp only at hbuf₂ hlenR hvb₂ hvR_sp hdr_new hevR
              have hbuf₁_le₂ : buf₁.length ≤ buf₂.length := by rw [hbuf₂, List.length_append]; omega
              have hvL_in₂ : ∀ i < m,
                  vL i < buf₂.length ∧ (nc2Depths buf₂).getD (vL i) 0 ≤ D + h * (m + 1) := by
                intro i hi; obtain ⟨hlt, hd⟩ := hvL_sp i hi
                refine ⟨Nat.lt_of_lt_of_le hlt hbuf₁_le₂, ?_⟩
                rw [hbuf₂, nc2Depths_getD_mono buf₁ sfxR hlt]; exact hd
              have hevL_in₂ : ∀ (x : Word) (i : Nat), i < m →
                  lookup (nc2EvalGates x buf₂ []) (vL i) =
                    decide (((wsFull.take mid).filter (lookup (nc2EvalGates x buf []))).length % m = i) := by
                intro x i hi
                rw [hbuf₂, nc2EvalGates_lookup_mono x buf₁ sfxR (hvL_sp i hi).1]
                exact hevL x i hi
              have hevR_in₂ : ∀ (x : Word) (i : Nat), i < m →
                  lookup (nc2EvalGates x buf₂ []) (vR i) =
                    decide (((wsFull.drop mid).filter (lookup (nc2EvalGates x buf []))).length % m = i) := by
                intro x i hi
                have hflt : ((wsFull.drop mid).filter (lookup (nc2EvalGates x buf₁ []))).length =
                    ((wsFull.drop mid).filter (lookup (nc2EvalGates x buf []))).length := by
                  congr 1; apply List.filter_congr; intro w hw
                  rw [hbuf₁, nc2EvalGates_lookup_mono x buf sfxL (hws w (List.mem_of_mem_drop hw)).1]
                rw [hevR x i hi, hflt]
              have spAdd := emitModAddNC2_spec (vc := vc) (by omega : 1 ≤ m) buf₂ vL vR
                (D + h * (m + 1)) hvb₂ hvL_in₂ hvR_sp
                (fun x => ((wsFull.take mid).filter (lookup (nc2EvalGates x buf []))).length)
                (fun x => ((wsFull.drop mid).filter (lookup (nc2EvalGates x buf []))).length)
                hevL_in₂ hevR_in₂
              rcases hAdd_eq : emitModAddNC2 m buf₂ vL vR with ⟨buf₃, vOut⟩
              rw [hAdd_eq] at spAdd
              rcases spAdd with ⟨⟨sfxAdd, hbuf₃⟩, hlen₃, hvb₃, hvOut_sp, hdAdd_new, hevAdd⟩
              dsimp only at hbuf₃ hlen₃ hvb₃ hvOut_sp hdAdd_new hevAdd
              have hres_eq : emitModListNC2 m (h + 1) buf wsFull = (buf₃, vOut) := by
                dsimp only [emitModListNC2, wsFull]
                change (let x := emitModListNC2 m h buf (wsFull.take mid)
                  let y := emitModListNC2 m h x.1 (wsFull.drop mid)
                  emitModAddNC2 m y.1 x.2 y.2) = _
                dsimp only
                rw [hL_eq, hR_eq, hAdd_eq]
              change (let res := emitModListNC2 m (h + 1) buf wsFull; _)
              rw [hres_eq]
              dsimp only
              have hsum_td : (wsFull.take mid).length + (wsFull.drop mid).length = wsFull.length := by
                rw [← List.length_append, List.take_append_drop]
              have htk_ne : wsFull.take mid ≠ [] := by
                intro h0; have hl0 := congrArg List.length h0
                rw [List.length_take_of_le (Nat.le_of_lt hmid_lt), List.length_nil] at hl0
                dsimp only [mid] at hl0; omega
              have hdr_ne : wsFull.drop mid ≠ [] := by
                intro h0; have hl0 := congrArg List.length h0
                rw [List.length_drop] at hl0; simp at hl0; omega
              have htk_pos : 1 ≤ (wsFull.take mid).length := by
                rw [List.length_take_of_le (Nat.le_of_lt hmid_lt)]; exact hmid_pos
              have hdr_pos : 1 ≤ (wsFull.drop mid).length := by
                rw [List.length_drop]; have : mid < wsFull.length := hmid_lt; omega
              simp only [htk_ne, ↓reduceIte] at hlenL
              simp only [hdr_ne, ↓reduceIte] at hlenR
              have hdep_eq : D + h * (m + 1) + m + 1 = D + (h + 1) * (m + 1) := by ring
              refine ⟨⟨sfxL ++ sfxR ++ sfxAdd, by rw [hbuf₃, hbuf₂, hbuf₁]; simp [List.append_assoc]⟩,
                by
                  simp only [reduceCtorEq, ↓reduceIte]
                  have hws_eq : (w₁ :: w₂ :: rest₂).length = wsFull.length := rfl
                  rw [hws_eq]
                  have hC_ge : m * (2 * m + 1) ≤ C_mod := by dsimp only [C_mod]; omega
                  have hmul_sum : (2 * (wsFull.take mid).length - 1) * C_mod +
                      (2 * (wsFull.drop mid).length - 1) * C_mod + C_mod =
                      (2 * wsFull.length - 1) * C_mod := by
                    have hlin : (2 * (wsFull.take mid).length - 1) +
                        (2 * (wsFull.drop mid).length - 1) + 1 = 2 * wsFull.length - 1 := by omega
                    calc (2 * (wsFull.take mid).length - 1) * C_mod +
                          (2 * (wsFull.drop mid).length - 1) * C_mod + C_mod
                        = ((2 * (wsFull.take mid).length - 1) +
                            (2 * (wsFull.drop mid).length - 1) + 1) * C_mod := by ring
                      _ = (2 * wsFull.length - 1) * C_mod := by rw [hlin]
                  omega,
                hvb₃,
                fun r hr => by
                  obtain ⟨hlt, hd⟩ := hvOut_sp r hr
                  exact ⟨hlt, by rw [← hdep_eq]; exact hd⟩,
                fun u hu1 hu2 => by
                  by_cases hu₂ : u < buf₂.length
                  · rw [hbuf₃, nc2Depths_getD_mono buf₂ sfxAdd hu₂]
                    by_cases hu₁ : u < buf₁.length
                    · rw [hbuf₂, nc2Depths_getD_mono buf₁ sfxR hu₁]
                      have := hdl_new u hu1 hu₁
                      rw [← hdep_eq]; omega
                    · have := hdr_new u (by omega) hu₂
                      rw [← hdep_eq]; omega
                  · have := hdAdd_new u (by omega) hu2
                    rwa [hdep_eq] at this,
                fun x r hr => by
                  rw [hevAdd x r hr]
                  have hsplit : w₁ :: w₂ :: rest₂ = wsFull.take mid ++ wsFull.drop mid :=
                    (List.take_append_drop mid wsFull).symm
                  conv_rhs => rw [hsplit, List.filter_append, List.length_append]⟩

/-- Compiles any well-formed `ACC0Circuit m` into an `O(log G)`-depth, polynomial-size bounded
fan-in-2 `NC2Circuit`. -/
def compileACC0ToNC2 (m : Nat) (B : ACC0Circuit m) : NC2Circuit :=
  let G := B.gates.length
  let hTree := Nat.log2 (max m 1 * G + 2) + 1
  let step (st : List NC2Gate × List Nat) (g : ACC0GateOp) : List NC2Gate × List Nat :=
    let buf := st.1
    let wMap := st.2
    let i := wMap.length
    match g with
    | .const b => (buf ++ [.const b], wMap ++ [buf.length])
    | .input idx => (buf ++ [.input idx], wMap ++ [buf.length])
    | .neg s => (buf ++ [.notGate (wMap.getD s 0)], wMap ++ [buf.length])
    | .andGate srcs =>
        let us := (canonBoolSrcs i srcs).map (fun s => wMap.getD s 0)
        let res := emitBalancedBoolNC2 true hTree buf us
        (res.1, wMap ++ [res.2])
    | .orGate srcs =>
        let us := (canonBoolSrcs i srcs).map (fun s => wMap.getD s 0)
        let res := emitBalancedBoolNC2 false hTree buf us
        (res.1, wMap ++ [res.2])
    | .modGate srcs =>
        if m = 0 then
          let us := (canonBoolSrcs i srcs).map (fun s => wMap.getD s 0)
          let res := emitBalancedBoolNC2 false hTree buf us
          (res.1, wMap ++ [res.2])
        else if m = 1 then
          (buf ++ [.const false], wMap ++ [buf.length])
        else
          let us := (canonModSrcs m i srcs).map (fun s => wMap.getD s 0)
          let (bufM, vOut) := emitModListNC2 m hTree buf us
          (bufM ++ [.notGate (vOut 0)], wMap ++ [bufM.length])
  let fin := B.gates.foldl step ([], [])
  if fin.1.isEmpty then
    { varCount := B.varCount, gates := [.const false], output := 0 }
  else
    { varCount := B.varCount, gates := fin.1, output := fin.2.getD B.output 0 }

/-- **Unconditional Containment `InACC0 m ⊆ InLogDepthCircuit` (`inACC0_implies_inLogDepthCircuit`):**
Every language in `InACC0 m` is decided by an `O(log n)`-depth, polynomial-size bounded fan-in-2
Boolean circuit family (`NC2Circuit`). -/
theorem inACC0_implies_inLogDepthCircuit {m : Nat} {L : Word → Bool} (hL : InACC0 m L) :
    InLogDepthCircuit L := by
  rcases hL with ⟨d, A, k, C, hwf, hvc, hdep, hsz, hev⟩
  let m' := max m 2
  let C_mod := m * (2 * m + 1) + 2
  have hcomp : ∀ (B : ACC0Circuit m), B.WellFormed →
      let T := compileACC0ToNC2 m B
      let G := B.gates.length
      let hTree := Nat.log2 (max m 1 * G + 2) + 1
      let K := hTree * (m + 2)
      T.WellFormed ∧ T.varCount = B.varCount ∧ T.depth ≤ B.depth * K ∧
      T.gates.length ≤ G * (2 * m' * (G + 1) * (C_mod + 2)) + 1 ∧
      (∀ x : Word, T.eval x = B.eval x) := by
    intro B hB
    let vc := B.varCount
    let G := B.gates.length
    let hTree := Nat.log2 (max m 1 * G + 2) + 1
    let K := hTree * (m + 2)
    let S_step := 2 * m' * (G + 1) * (C_mod + 2)
    have hhTree_pow : max m 1 * G ≤ 2 ^ hTree := by
      have hlt := (Nat.log2_lt (by omega : max m 1 * G + 2 ≠ 0)).mp (Nat.lt_succ_self _)
      dsimp only [hTree]; omega
    let step (st : List NC2Gate × List Nat) (g : ACC0GateOp) : List NC2Gate × List Nat :=
      let buf := st.1
      let wMap := st.2
      let i := wMap.length
      match g with
      | .const b => (buf ++ [.const b], wMap ++ [buf.length])
      | .input idx => (buf ++ [.input idx], wMap ++ [buf.length])
      | .neg s => (buf ++ [.notGate (wMap.getD s 0)], wMap ++ [buf.length])
      | .andGate srcs =>
          let us := (canonBoolSrcs i srcs).map (fun s => wMap.getD s 0)
          let res := emitBalancedBoolNC2 true hTree buf us
          (res.1, wMap ++ [res.2])
      | .orGate srcs =>
          let us := (canonBoolSrcs i srcs).map (fun s => wMap.getD s 0)
          let res := emitBalancedBoolNC2 false hTree buf us
          (res.1, wMap ++ [res.2])
      | .modGate srcs =>
          if m = 0 then
            let us := (canonBoolSrcs i srcs).map (fun s => wMap.getD s 0)
            let res := emitBalancedBoolNC2 false hTree buf us
            (res.1, wMap ++ [res.2])
          else if m = 1 then
            (buf ++ [.const false], wMap ++ [buf.length])
          else
            let us := (canonModSrcs m i srcs).map (fun s => wMap.getD s 0)
            let (bufM, vOut) := emitModListNC2 m hTree buf us
            (bufM ++ [.notGate (vOut 0)], wMap ++ [bufM.length])
    let Inv (t₀ : Nat) (gs₀ : List ACC0GateOp) (st₀ : List NC2Gate × List Nat) : Prop :=
      st₀.2.length = t₀ ∧
      st₀.1.length ≤ t₀ * S_step ∧
      nc2GatesValid vc st₀.1 ∧
      (∀ j < t₀, st₀.2.getD j 0 < st₀.1.length) ∧
      (∀ j < t₀, (nc2Depths st₀.1).getD (st₀.2.getD j 0) 0 ≤ (acc0Depths gs₀).getD j 0 * K) ∧
      (∀ u < st₀.1.length, (nc2Depths st₀.1).getD u 0 ≤ (acc0Depths gs₀).foldl max 0 * K) ∧
      (∀ x : Word, ∀ j < t₀,
        lookup (nc2EvalGates x st₀.1 []) (st₀.2.getD j 0) =
          lookup (acc0EvalGates m x gs₀ []) j)
    have hpref : ∀ t ≤ G, Inv t (B.gates.take t) ((B.gates.take t).foldl step ([], [])) := by
      intro t
      induction t with
      | zero =>
          intro _
          exact ⟨rfl, Nat.zero_le _, fun i => absurd i.isLt (Nat.not_lt_zero _),
            fun _ hj => absurd hj (Nat.not_lt_zero _),
            fun _ hj => absurd hj (Nat.not_lt_zero _),
            fun _ hu => absurd hu (Nat.not_lt_zero _),
            fun _ _ hj => absurd hj (Nat.not_lt_zero _)⟩
      | succ t ih =>
          intro ht1
          have ht : t < G := by omega
          let gs := B.gates.take t
          let g := B.gates[t]'ht
          let st := gs.foldl step ([], [])
          have ih' : Inv t gs st := ih (by omega)
          obtain ⟨hwlen, hglen, hvb, hwlt, hwdep, halldep, heval⟩ := ih'
          have htake_succ : B.gates.take (t + 1) = gs ++ [g] := List.take_succ_eq_append_getElem ht
          have hst_succ : (B.gates.take (t + 1)).foldl step ([], []) = step st g := by
            rw [htake_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
          rw [hst_succ, htake_succ]
          have hgv : g.valid vc t = true := hB.2 ⟨t, ht⟩
          have hacc_ds : acc0Depths (gs ++ [g]) =
              acc0Depths gs ++ [acc0GateDepth (acc0Depths gs) g] := by
            dsimp only [acc0Depths]; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
          have hacc_dlen : (acc0Depths gs).length = t := by
            rw [acc0Depths_len_loc, List.length_take_of_le (by omega)]
          have hmax_mono : (acc0Depths gs).foldl max 0 ≤ (acc0Depths (gs ++ [g])).foldl max 0 := by
            rw [hacc_ds, List.foldl_append, List.foldl_cons, List.foldl_nil]
            exact Nat.le_max_left _ _
          have hnew_acc_le_max : acc0GateDepth (acc0Depths gs) g ≤
              (acc0Depths (gs ++ [g])).foldl max 0 := by
            rw [hacc_ds, List.foldl_append, List.foldl_cons, List.foldl_nil]
            exact Nat.le_max_right _ _
          have hS_ge1 : 1 ≤ S_step := by
            dsimp only [S_step]
            have hm'2 : 2 ≤ m' := Nat.le_max_right m 2
            exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
          -- Generic step helper when `(newBuf, outW)` extends `st.1` by `sfx`
          have hext_step : ∀ (newBuf : List NC2Gate) (outW : Nat),
              (∃ sfx, newBuf = st.1 ++ sfx) →
              newBuf.length ≤ st.1.length + S_step →
              outW < newBuf.length →
              nc2GatesValid vc newBuf →
              (nc2Depths newBuf).getD outW 0 ≤ acc0GateDepth (acc0Depths gs) g * K →
              (∀ u, st.1.length ≤ u → u < newBuf.length →
                (nc2Depths newBuf).getD u 0 ≤ acc0GateDepth (acc0Depths gs) g * K) →
              (∀ x : Word, lookup (nc2EvalGates x newBuf []) outW =
                g.eval m x (acc0EvalGates m x gs [])) →
              Inv (t + 1) (gs ++ [g]) (newBuf, st.2 ++ [outW]) := by
            rintro newBuf outW ⟨sfx, hnb⟩ hnb_len hout_lt hnb_vb hd_out hd_new hev_out
            dsimp only [Inv]
            refine ⟨by rw [List.length_append, hwlen, List.length_singleton],
              by rw [Nat.succ_mul]; omega, hnb_vb, fun j hj => ?_, fun j hj => ?_,
              fun u hu => ?_, fun x j hj => ?_⟩
            · by_cases hjt : j < t
              · rw [List.getD_eq_getElem?_getD,
                  List.getElem?_append_left (by rw [hwlen]; exact hjt),
                  ← List.getD_eq_getElem?_getD]
                have h1 := hwlt j hjt
                have h2 : st.1.length ≤ newBuf.length := by rw [hnb, List.length_append]; omega
                omega
              · have hjeq : j = t := by omega
                subst hjeq
                rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hwlen),
                  hwlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
                exact hout_lt
            · by_cases hjt : j < t
              · have hw_eq : (st.2 ++ [outW]).getD j 0 = st.2.getD j 0 := by
                  rw [List.getD_eq_getElem?_getD,
                    List.getElem?_append_left (by rw [hwlen]; exact hjt),
                    ← List.getD_eq_getElem?_getD]
                rw [hw_eq, hnb, nc2Depths_getD_mono st.1 sfx (hwlt j hjt),
                  acc0Depths_pref_loc gs [g] (by rw [List.length_take_of_le (by omega)]; exact hjt)]
                exact hwdep j hjt
              · have hjeq : j = t := by omega
                subst hjeq
                have hw_eq : (st.2 ++ [outW]).getD j 0 = outW := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hwlen),
                    hwlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
                have had_eq : (acc0Depths (gs ++ [g])).getD j 0 =
                    acc0GateDepth (acc0Depths gs) g := by
                  rw [hacc_ds, List.getD_eq_getElem?_getD,
                    List.getElem?_append_right (Nat.le_of_eq hacc_dlen), hacc_dlen, Nat.sub_self,
                    List.getElem?_cons_zero, Option.getD_some]
                rw [hw_eq, had_eq]
                exact hd_out
            · by_cases hust : u < st.1.length
              · rw [hnb, nc2Depths_getD_mono st.1 sfx hust]
                exact Nat.le_trans (halldep u hust) (Nat.mul_le_mul_right K hmax_mono)
              · exact Nat.le_trans (hd_new u (Nat.le_of_not_lt hust) hu)
                  (Nat.mul_le_mul_right K hnew_acc_le_max)
            · by_cases hjt : j < t
              · have hw_eq : (st.2 ++ [outW]).getD j 0 = st.2.getD j 0 := by
                  rw [List.getD_eq_getElem?_getD,
                    List.getElem?_append_left (by rw [hwlen]; exact hjt),
                    ← List.getD_eq_getElem?_getD]
                rw [hw_eq, hnb, nc2EvalGates_lookup_mono x st.1 sfx (hwlt j hjt), heval x j hjt]
                dsimp only [acc0EvalGates]
                rw [List.foldl_append]
                exact (acc0EvalGates_pref_loc m x [g] (acc0EvalGates m x gs [])
                  (by rw [acc0EvalGates_len_loc, List.length_take_of_le (by omega)]; omega)).symm
              · have hjeq : j = t := by omega
                subst hjeq
                have hw_eq : (st.2 ++ [outW]).getD j 0 = outW := by
                  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq hwlen),
                    hwlen, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
                have h2 : acc0EvalGates m x (gs ++ [g]) [] =
                    acc0EvalGates m x gs [] ++ [g.eval m x (acc0EvalGates m x gs [])] := by
                  dsimp only [acc0EvalGates]; rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
                have hv2_len : (acc0EvalGates m x gs []).length = j := by
                  rw [acc0EvalGates_len_loc, List.length_nil, Nat.zero_add,
                    List.length_take_of_le (by omega)]
                rw [hw_eq, hev_out x, h2]
                dsimp only [lookup]
                rw [List.getElem?_append_right (Nat.le_of_eq hv2_len), hv2_len, Nat.sub_self,
                  List.getElem?_cons_zero, Option.getD_some]
          -- Helper for max predecessor depth `s ∈ srcs`
          have hmem_le_fold : ∀ (srcs : List Nat) (s : Nat), s ∈ srcs →
              (acc0Depths gs).getD s 0 ≤
                srcs.foldl (fun acc v => max acc ((acc0Depths gs).getD v 0)) 0 := by
            intro srcs s hs
            induction srcs with
            | nil => cases hs
            | cons a rest ihr =>
                dsimp only [List.foldl_cons]
                rcases List.mem_cons.mp hs with rfl | hmem
                · suffices hm : ∀ (ys : List Nat) (v : Nat),
                      v ≤ ys.foldl (fun acc w => max acc ((acc0Depths gs).getD w 0)) v from
                    Nat.le_trans (Nat.le_max_right 0 _) (hm rest _)
                  intro ys; induction ys with
                  | nil => exact Nat.le_refl
                  | cons b ys ihy => intro v; exact Nat.le_trans (Nat.le_max_left _ _) (ihy _)
                · suffices hmono : ∀ (ys : List Nat) {p q : Nat}, p ≤ q →
                      ys.foldl (fun acc w => max acc ((acc0Depths gs).getD w 0)) p ≤
                        ys.foldl (fun acc w => max acc ((acc0Depths gs).getD w 0)) q from
                    Nat.le_trans (ihr hmem) (hmono rest (Nat.zero_le _))
                  intro ys; induction ys with
                  | nil => intro _ _ h; exact h
                  | cons b ys ihy =>
                      intro p q h
                      exact ihy (Nat.max_le.mpr ⟨Nat.le_trans h (Nat.le_max_left _ _),
                        Nat.le_max_right _ _⟩)
          -- Dispatch on gate `g`
          dsimp only [step]
          rw [hwlen]
          cases hg_eq : g with
          | const b =>
              rw [hg_eq] at hgv hnew_acc_le_max hext_step
              refine hext_step (st.1 ++ [.const b]) st.1.length ⟨[.const b], rfl⟩
                (by simp; omega) (by simp) (nc2GatesValid_append_one st.1 _ hvb rfl)
                (by rw [nc2Depths_getD_last]; exact Nat.zero_le _)
                (fun u hu1 hu2 => by
                  simp at hu2; have hueq : u = st.1.length := by omega
                  subst hueq; rw [nc2Depths_getD_last]; exact Nat.zero_le _)
                (fun x => by rw [nc2EvalGates_lookup_last]; rfl)
          | input idx =>
              rw [hg_eq] at hgv hnew_acc_le_max hext_step
              refine hext_step (st.1 ++ [.input idx]) st.1.length ⟨[.input idx], rfl⟩
                (by simp; omega) (by simp) (nc2GatesValid_append_one st.1 (.input idx) hvb hgv)
                (by rw [nc2Depths_getD_last]; exact Nat.zero_le _)
                (fun u hu1 hu2 => by
                  simp at hu2; have hueq : u = st.1.length := by omega
                  subst hueq; rw [nc2Depths_getD_last]; exact Nat.zero_le _)
                (fun x => by rw [nc2EvalGates_lookup_last]; rfl)
          | neg s =>
              rw [hg_eq] at hgv hnew_acc_le_max hext_step
              have hs_lt : s < t := decide_eq_true_eq.mp hgv
              have hws_lt : st.2.getD s 0 < st.1.length := hwlt s hs_lt
              refine hext_step (st.1 ++ [.notGate (st.2.getD s 0)]) st.1.length
                ⟨[.notGate (st.2.getD s 0)], rfl⟩
                (by simp; omega) (by simp)
                (nc2GatesValid_append_one st.1 (.notGate (st.2.getD s 0)) hvb (decide_eq_true hws_lt))
                (by rw [nc2Depths_getD_last]; exact hwdep s hs_lt)
                (fun u hu1 hu2 => by
                  simp at hu2; have hueq : u = st.1.length := by omega
                  subst hueq; rw [nc2Depths_getD_last]; exact hwdep s hs_lt)
                (fun x => by
                  rw [nc2EvalGates_lookup_last]
                  exact congrArg Bool.not (heval x s hs_lt))
          | andGate srcs =>
              rw [hg_eq] at hgv hnew_acc_le_max hext_step
              have hsrcs : ∀ s ∈ srcs, s < t := by
                simp only [ACC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hgv; exact hgv
              let us := (canonBoolSrcs t srcs).map (fun s => st.2.getD s 0)
              let μ := srcs.foldl (fun acc v => max acc ((acc0Depths gs).getD v 0)) 0
              have hus_len : us.length ≤ 2 ^ hTree := by
                have h1 : us.length ≤ t := by
                  dsimp only [us]; rw [List.length_map]; exact canonBoolSrcs_length_le t srcs
                have h2 : t ≤ max m 1 * G := by
                  calc t ≤ 1 * G := by omega
                    _ ≤ max m 1 * G := Nat.mul_le_mul_right G (Nat.le_max_right m 1)
                omega
              have hus_in : ∀ w ∈ us, w < st.1.length ∧ (nc2Depths st.1).getD w 0 ≤ μ * K := by
                intro w hw; obtain ⟨s, hs_c, rfl⟩ := List.mem_map.mp hw
                have hs : s ∈ srcs := (canonBoolSrcs_mem hsrcs s).mp hs_c
                exact ⟨hwlt s (hsrcs s hs),
                  Nat.le_trans (hwdep s (hsrcs s hs)) (Nat.mul_le_mul_right K (hmem_le_fold srcs s hs))⟩
              have spB := emitBalancedBoolNC2_spec true vc hTree st.1 us (μ * K) hus_len hvb hus_in
              let res := emitBalancedBoolNC2 true hTree st.1 us
              have hK_ge : hTree ≤ K := by
                dsimp only [K]; exact Nat.le_mul_of_pos_right hTree (by omega)
              have hd_bound : μ * K + hTree ≤ acc0GateDepth (acc0Depths gs) (.andGate srcs) * K := by
                change μ * K + hTree ≤ (1 + μ) * K
                calc μ * K + hTree ≤ μ * K + K := Nat.add_le_add_left hK_ge _
                  _ = (1 + μ) * K := by ring
              have hsz_bound : (if us = [] then 1 else 2 * us.length - 1) ≤ S_step := by
                have hu_le : us.length ≤ G := by
                  have h1 : us.length ≤ t := by
                    dsimp only [us]; rw [List.length_map]; exact canonBoolSrcs_length_le t srcs
                  omega
                have hm'2 : 2 ≤ m' := Nat.le_max_right m 2
                have hS_ge : 2 * (G + 1) ≤ S_step := by
                  dsimp only [S_step]
                  have h1 : 2 * (G + 1) ≤ 2 * m' * (G + 1) := by
                    have : 2 ≤ 2 * m' := by omega
                    exact Nat.mul_le_mul_right (G + 1) this
                  exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ (by omega))
                split_ifs <;> omega
              exact hext_step res.1 res.2 spB.1
                (by
                  have hsp_l : res.1.length ≤
                      st.1.length + (if us = [] then 1 else 2 * us.length - 1) := spB.2.1
                  exact Nat.le_trans hsp_l (Nat.add_le_add_left hsz_bound _)) spB.2.2.1 spB.2.2.2.1
                (Nat.le_trans spB.2.2.2.2.1 hd_bound)
                (fun u hu1 hu2 => Nat.le_trans (spB.2.2.2.2.2.1 u hu1 hu2) hd_bound)
                (fun x => by
                  have hev := spB.2.2.2.2.2.2 x
                  simp only [↓reduceIte] at hev
                  rw [hev]
                  dsimp only [us, ACC0GateOp.eval]
                  rw [List.all_map, ← canonBoolSrcs_all hsrcs]
                  apply list_all_congr_mem; intro s hs
                  exact heval x s (hsrcs s ((canonBoolSrcs_mem hsrcs s).mp hs)))
          | orGate srcs =>
              rw [hg_eq] at hgv hnew_acc_le_max hext_step
              have hsrcs : ∀ s ∈ srcs, s < t := by
                simp only [ACC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hgv; exact hgv
              let us := (canonBoolSrcs t srcs).map (fun s => st.2.getD s 0)
              let μ := srcs.foldl (fun acc v => max acc ((acc0Depths gs).getD v 0)) 0
              have hus_len : us.length ≤ 2 ^ hTree := by
                have h1 : us.length ≤ t := by
                  dsimp only [us]; rw [List.length_map]; exact canonBoolSrcs_length_le t srcs
                have h2 : t ≤ max m 1 * G := by
                  calc t ≤ 1 * G := by omega
                    _ ≤ max m 1 * G := Nat.mul_le_mul_right G (Nat.le_max_right m 1)
                omega
              have hus_in : ∀ w ∈ us, w < st.1.length ∧ (nc2Depths st.1).getD w 0 ≤ μ * K := by
                intro w hw; obtain ⟨s, hs_c, rfl⟩ := List.mem_map.mp hw
                have hs : s ∈ srcs := (canonBoolSrcs_mem hsrcs s).mp hs_c
                exact ⟨hwlt s (hsrcs s hs),
                  Nat.le_trans (hwdep s (hsrcs s hs)) (Nat.mul_le_mul_right K (hmem_le_fold srcs s hs))⟩
              have spB := emitBalancedBoolNC2_spec false vc hTree st.1 us (μ * K) hus_len hvb hus_in
              let res := emitBalancedBoolNC2 false hTree st.1 us
              have hK_ge : hTree ≤ K := by
                dsimp only [K]; exact Nat.le_mul_of_pos_right hTree (by omega)
              have hd_bound : μ * K + hTree ≤ acc0GateDepth (acc0Depths gs) (.orGate srcs) * K := by
                change μ * K + hTree ≤ (1 + μ) * K
                calc μ * K + hTree ≤ μ * K + K := Nat.add_le_add_left hK_ge _
                  _ = (1 + μ) * K := by ring
              have hsz_bound : (if us = [] then 1 else 2 * us.length - 1) ≤ S_step := by
                have hu_le : us.length ≤ G := by
                  have h1 : us.length ≤ t := by
                    dsimp only [us]; rw [List.length_map]; exact canonBoolSrcs_length_le t srcs
                  omega
                have hm'2 : 2 ≤ m' := Nat.le_max_right m 2
                have hS_ge : 2 * (G + 1) ≤ S_step := by
                  dsimp only [S_step]
                  have h1 : 2 * (G + 1) ≤ 2 * m' * (G + 1) :=
                    Nat.mul_le_mul_right (G + 1) (by omega)
                  exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ (by omega))
                split_ifs <;> omega
              exact hext_step res.1 res.2 spB.1
                (by
                  have hsp_l : res.1.length ≤
                      st.1.length + (if us = [] then 1 else 2 * us.length - 1) := spB.2.1
                  exact Nat.le_trans hsp_l (Nat.add_le_add_left hsz_bound _)) spB.2.2.1 spB.2.2.2.1
                (Nat.le_trans spB.2.2.2.2.1 hd_bound)
                (fun u hu1 hu2 => Nat.le_trans (spB.2.2.2.2.2.1 u hu1 hu2) hd_bound)
                (fun x => by
                  have hev := spB.2.2.2.2.2.2 x
                  simp only [Bool.false_eq_true, ↓reduceIte] at hev
                  rw [hev]
                  dsimp only [us, ACC0GateOp.eval]
                  rw [List.any_map, ← canonBoolSrcs_any hsrcs]
                  apply list_any_congr_mem; intro s hs
                  exact heval x s (hsrcs s ((canonBoolSrcs_mem hsrcs s).mp hs)))
          | modGate srcs =>
              rw [hg_eq] at hgv hnew_acc_le_max hext_step
              have hsrcs : ∀ s ∈ srcs, s < t := by
                simp only [ACC0GateOp.valid, List.all_eq_true, decide_eq_true_eq] at hgv; exact hgv
              by_cases hm0 : m = 0
              · simp only [hm0, ↓reduceIte]
                let us := (canonBoolSrcs t srcs).map (fun s => st.2.getD s 0)
                let μ := srcs.foldl (fun acc v => max acc ((acc0Depths gs).getD v 0)) 0
                have hus_len : us.length ≤ 2 ^ hTree := by
                  have h1 : us.length ≤ t := by
                    dsimp only [us]; rw [List.length_map]; exact canonBoolSrcs_length_le t srcs
                  have h2 : t ≤ max m 1 * G := by
                    calc t ≤ 1 * G := by omega
                      _ ≤ max m 1 * G := Nat.mul_le_mul_right G (Nat.le_max_right m 1)
                  omega
                have hus_in : ∀ w ∈ us, w < st.1.length ∧ (nc2Depths st.1).getD w 0 ≤ μ * K := by
                  intro w hw; obtain ⟨s, hs_c, rfl⟩ := List.mem_map.mp hw
                  have hs : s ∈ srcs := (canonBoolSrcs_mem hsrcs s).mp hs_c
                  exact ⟨hwlt s (hsrcs s hs),
                    Nat.le_trans (hwdep s (hsrcs s hs))
                      (Nat.mul_le_mul_right K (hmem_le_fold srcs s hs))⟩
                have spB := emitBalancedBoolNC2_spec false vc hTree st.1 us (μ * K) hus_len hvb hus_in
                let res := emitBalancedBoolNC2 false hTree st.1 us
                have hK_ge : hTree ≤ K := by
                  dsimp only [K]; exact Nat.le_mul_of_pos_right hTree (by omega)
                have hd_bound : μ * K + hTree ≤ acc0GateDepth (acc0Depths gs) (.modGate srcs) * K := by
                  change μ * K + hTree ≤ (1 + μ) * K
                  calc μ * K + hTree ≤ μ * K + K := Nat.add_le_add_left hK_ge _
                    _ = (1 + μ) * K := by ring
                have hsz_bound : (if us = [] then 1 else 2 * us.length - 1) ≤ S_step := by
                  have hu_le : us.length ≤ G := by
                    have h1 : us.length ≤ t := by
                      dsimp only [us]; rw [List.length_map]; exact canonBoolSrcs_length_le t srcs
                    omega
                  have hm'2 : 2 ≤ m' := Nat.le_max_right m 2
                  have hS_ge : 2 * (G + 1) ≤ S_step := by
                    dsimp only [S_step]
                    have h1 : 2 * (G + 1) ≤ 2 * m' * (G + 1) :=
                      Nat.mul_le_mul_right (G + 1) (by omega)
                    exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ (by omega))
                  split_ifs <;> omega
                subst hm0
                exact hext_step res.1 res.2 spB.1
                  (by
                    have hsp_l : res.1.length ≤
                        st.1.length + (if us = [] then 1 else 2 * us.length - 1) := spB.2.1
                    exact Nat.le_trans hsp_l (Nat.add_le_add_left hsz_bound _)) spB.2.2.1 spB.2.2.2.1
                  (Nat.le_trans spB.2.2.2.2.1 hd_bound)
                  (fun u hu1 hu2 => Nat.le_trans (spB.2.2.2.2.2.1 u hu1 hu2) hd_bound)
                  (fun x => by
                    have hev := spB.2.2.2.2.2.2 x
                    simp only [Bool.false_eq_true, ↓reduceIte] at hev
                    rw [hev]
                    dsimp only [us, ACC0GateOp.eval]
                    rw [Nat.mod_zero, List.any_map, canonBoolSrcs_any hsrcs]
                    have hany :
                        srcs.any (lookup (nc2EvalGates x st.1 []) ∘ fun s => st.2.getD s 0) =
                          srcs.any (lookup (acc0EvalGates 0 x gs [])) := by
                      apply list_any_congr_mem; intro s hs; exact heval x s (hsrcs s hs)
                    rw [hany]
                    apply Bool.eq_iff_iff.mpr
                    rw [List.any_eq_true, decide_eq_true_eq, ne_eq, List.length_eq_zero_iff,
                      List.filter_eq_nil_iff]
                    push Not; rfl)
              · simp only [hm0, ↓reduceIte]
                by_cases hm1 : m = 1
                · simp only [hm1, ↓reduceIte]
                  subst hm1
                  refine hext_step (st.1 ++ [.const false]) st.1.length ⟨[.const false], rfl⟩
                    (by simp; omega) (by simp) (nc2GatesValid_append_one st.1 _ hvb rfl)
                    (by rw [nc2Depths_getD_last]; exact Nat.zero_le _)
                    (fun u hu1 hu2 => by
                      simp at hu2; have hueq : u = st.1.length := by omega
                      subst hueq; rw [nc2Depths_getD_last]; exact Nat.zero_le _)
                    (fun x => by
                      rw [nc2EvalGates_lookup_last]
                      simp [ACC0GateOp.eval, NC2Gate.eval, Nat.mod_one])
                · simp only [hm1, ↓reduceIte]
                  have hm2 : 2 ≤ m := by omega
                  let us := (canonModSrcs m t srcs).map (fun s => st.2.getD s 0)
                  let μ := srcs.foldl (fun acc v => max acc ((acc0Depths gs).getD v 0)) 0
                  have hus_len_mt : us.length ≤ m * t := by
                    dsimp only [us]; rw [List.length_map]; exact canonModSrcs_length_le (by omega) srcs
                  have hus_len : us.length ≤ 2 ^ hTree := by
                    have hmt : m * t ≤ max m 1 * G :=
                      Nat.mul_le_mul (Nat.le_max_left m 1) (by omega)
                    omega
                  have hus_in : ∀ w ∈ us, w < st.1.length ∧ (nc2Depths st.1).getD w 0 ≤ μ * K := by
                    intro w hw; obtain ⟨s, hs_c, rfl⟩ := List.mem_map.mp hw
                    obtain ⟨hs_lt, hs_mem⟩ := canonModSrcs_subset hs_c
                    exact ⟨hwlt s hs_lt,
                      Nat.le_trans (hwdep s hs_lt)
                        (Nat.mul_le_mul_right K (hmem_le_fold srcs s hs_mem))⟩
                  have spM := emitModListNC2_spec vc m hm2 hTree st.1 us (μ * K) hus_len hvb hus_in
                  rcases hM_eq : emitModListNC2 m hTree st.1 us with ⟨bufM, vOut⟩
                  rw [hM_eq] at spM
                  rcases spM with ⟨⟨sfxM, hbufM⟩, hlenM, hvbM, hvOut_sp, hdM_new, hevM⟩
                  dsimp only at hbufM hlenM hvbM hvOut_sp hdM_new hevM
                  obtain ⟨hv0_lt, hv0_d⟩ := hvOut_sp 0 (by omega)
                  have hK_ge : hTree * (m + 1) ≤ K := by
                    dsimp only [K]; exact Nat.mul_le_mul_left hTree (by omega)
                  have hd_bound : μ * K + hTree * (m + 1) ≤
                      acc0GateDepth (acc0Depths gs) (.modGate srcs) * K := by
                    change μ * K + hTree * (m + 1) ≤ (1 + μ) * K
                    calc μ * K + hTree * (m + 1) ≤ μ * K + K := Nat.add_le_add_left hK_ge _
                      _ = (1 + μ) * K := by ring
                  have hsz_M : (if us = [] then C_mod else (2 * us.length - 1) * C_mod) + 1 ≤ S_step := by
                    have hm_le : m ≤ m' := Nat.le_max_left m 2
                    have hm'2 : 2 ≤ m' := Nat.le_max_right m 2
                    have hus_g : us.length ≤ m' * G :=
                      Nat.le_trans hus_len_mt (Nat.mul_le_mul hm_le (by omega))
                    have h2ug : 2 * us.length ≤ 2 * m' * (G + 1) := by
                      have : 2 * (m' * G) ≤ 2 * m' * (G + 1) := by ring_nf; omega
                      omega
                    by_cases hnil_u : us = []
                    · simp only [hnil_u, ↓reduceIte]
                      dsimp only [S_step]
                      have hpos_m : 1 ≤ 2 * m' * (G + 1) := Nat.mul_pos (by omega) (by omega)
                      calc C_mod + 1 ≤ 1 * (C_mod + 2) := by omega
                        _ ≤ 2 * m' * (G + 1) * (C_mod + 2) := Nat.mul_le_mul_right _ hpos_m
                    · simp only [hnil_u, ↓reduceIte]
                      dsimp only [S_step]
                      have h1 : (2 * us.length - 1) * C_mod + 1 ≤ (2 * m' * (G + 1)) * C_mod + 1 := by
                        have hsub : 2 * us.length - 1 ≤ 2 * m' * (G + 1) := by omega
                        have := Nat.mul_le_mul_right C_mod hsub; omega
                      have h2 : (2 * m' * (G + 1)) * C_mod + 1 ≤ 2 * m' * (G + 1) * (C_mod + 2) := by
                        have hpos_m : 1 ≤ 2 * m' * (G + 1) := Nat.mul_pos (by omega) (by omega)
                        have : (2 * m' * (G + 1)) * (C_mod + 2) =
                            (2 * m' * (G + 1)) * C_mod + 2 * (2 * m' * (G + 1)) := by ring
                        omega
                      omega
                  exact hext_step (bufM ++ [.notGate (vOut 0)]) bufM.length
                    ⟨sfxM ++ [.notGate (vOut 0)], by rw [hbufM, List.append_assoc]⟩
                    (by
                      rw [List.length_append, List.length_singleton]
                      calc bufM.length + 1
                          ≤ (st.1.length +
                              (if us = [] then C_mod else (2 * us.length - 1) * C_mod)) + 1 :=
                            Nat.add_le_add_right hlenM 1
                        _ = st.1.length +
                              ((if us = [] then C_mod else (2 * us.length - 1) * C_mod) + 1) :=
                            Nat.add_assoc _ _ _
                        _ ≤ st.1.length + S_step := Nat.add_le_add_left hsz_M _)
                    (by rw [List.length_append, List.length_singleton]; omega)
                    (nc2GatesValid_append_one bufM (.notGate (vOut 0)) hvbM (decide_eq_true hv0_lt))
                    (by rw [nc2Depths_getD_last]; dsimp only [nc2GateDepth]; exact Nat.le_trans hv0_d hd_bound)
                    (fun u hu1 hu2 => by
                      rw [List.length_append, List.length_singleton] at hu2
                      by_cases huM : u < bufM.length
                      · rw [nc2Depths_getD_mono bufM [.notGate (vOut 0)] huM]
                        exact Nat.le_trans (hdM_new u hu1 huM) hd_bound
                      · have hueq : u = bufM.length := by omega
                        subst hueq
                        rw [nc2Depths_getD_last]; dsimp only [nc2GateDepth]
                        exact Nat.le_trans hv0_d hd_bound)
                    (fun x => by
                      rw [nc2EvalGates_lookup_last]
                      dsimp only [NC2Gate.eval, ACC0GateOp.eval]
                      rw [hevM x 0 (by omega)]
                      have hflt_map :
                          (((canonModSrcs m t srcs).map (fun s => st.2.getD s 0)).filter
                            (lookup (nc2EvalGates x st.1 []))).length =
                          ((canonModSrcs m t srcs).filter
                            (lookup (acc0EvalGates m x gs []))).length := by
                        rw [List.filter_map, List.length_map]
                        congr 1; apply List.filter_congr; intro s hs
                        exact heval x s (canonModSrcs_subset hs).1
                      dsimp only [us]
                      rw [hflt_map, canonModSrcs_filter_mod hsrcs]
                      cases hrem : (srcs.filter (lookup (acc0EvalGates m x gs []))).length % m <;> simp)
    -- Apply `hpref` at `t = G`
    let fin := B.gates.foldl step ([], [])
    have hpG : Inv G B.gates fin := by
      have h0 := hpref G (Nat.le_refl G)
      have htakeG : B.gates.take G = B.gates := List.take_length
      rwa [htakeG] at h0
    obtain ⟨hwlen, hglen, hvb, hwlt, _, halldep, heval⟩ := hpG
    have hout_lt : B.output < G := hB.1
    have hfin_pos : 0 < fin.1.length := Nat.lt_of_le_of_lt (Nat.zero_le _) (hwlt B.output hout_lt)
    have hfin_ne : fin.1.isEmpty = false := by
      cases hf : fin.1 with
      | nil => simp [hf] at hfin_pos
      | cons _ _ => rfl
    dsimp only [compileACC0ToNC2]
    change (let fin := B.gates.foldl step ([], [])
      let T : NC2Circuit := if fin.1.isEmpty then
        { varCount := B.varCount, gates := [.const false], output := 0 }
      else
        { varCount := B.varCount, gates := fin.1, output := fin.2.getD B.output 0 }
      T.WellFormed ∧ T.varCount = B.varCount ∧ T.depth ≤ B.depth * K ∧
      T.gates.length ≤ G * S_step + 1 ∧ ∀ x, T.eval x = B.eval x)
    dsimp only
    rw [hfin_ne]
    simp only [Bool.false_eq_true, ↓reduceIte]
    refine ⟨⟨hwlt B.output hout_lt, hvb⟩, trivial, ?_, Nat.le_trans hglen (Nat.le_succ _),
      fun x => heval x B.output hout_lt⟩
    dsimp only [NC2Circuit.depth, ACC0Circuit.depth]
    exact nc2MaxDepth_le_of_bound fin.1 _ halldep
  -- Assemble `O(log n)` depth and polynomial size bounds across `n`
  have hlog2_mono : ∀ {a b : Nat}, a ≤ b → Nat.log2 a ≤ Nat.log2 b := by
    intro a b hab
    by_contra hgt
    have hlt : Nat.log2 b < Nat.log2 a := Nat.lt_of_not_le hgt
    have ha_ne : a ≠ 0 := by intro h0; subst h0; simp at hlt
    have hb_ne : b ≠ 0 := by omega
    have h1 : 2 ^ Nat.log2 a ≤ a := (Nat.le_log2 ha_ne).mp le_rfl
    have h2 : b < 2 ^ (Nat.log2 b + 1) := (Nat.log2_lt hb_ne).mp (Nat.lt_succ_self _)
    have h3 : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ Nat.log2 a := Nat.pow_le_pow_right (by decide) hlt
    omega
  have hlog2_poly : ∀ (M e n : Nat),
      Nat.log2 (M * (n + 2) ^ e) ≤ e * Nat.log2 (n + 2) + (Nat.log2 M + e + 1) := by
    intro M e n
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simp
    · have hlt : n + 2 < 2 ^ (Nat.log2 (n + 2) + 1) :=
        (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
      have hMlt : M < 2 ^ (Nat.log2 M + 1) := by
        rcases Nat.eq_zero_or_pos M with rfl | hpos
        · decide
        · exact (Nat.log2_lt (by omega)).mp (Nat.lt_succ_self _)
      have hpow : (n + 2) ^ e < 2 ^ ((Nat.log2 (n + 2) + 1) * e) := by
        calc (n + 2) ^ e < (2 ^ (Nat.log2 (n + 2) + 1)) ^ e := Nat.pow_lt_pow_left hlt (by omega)
          _ = 2 ^ ((Nat.log2 (n + 2) + 1) * e) := (Nat.pow_mul _ _ _).symm
      have hprod : M * (n + 2) ^ e < 2 ^ (e * Nat.log2 (n + 2) + (Nat.log2 M + e + 1) + 1) := by
        calc M * (n + 2) ^ e
            < 2 ^ (Nat.log2 M + 1) * 2 ^ ((Nat.log2 (n + 2) + 1) * e) :=
              Nat.mul_lt_mul_of_lt_of_lt hMlt hpow
          _ = 2 ^ ((Nat.log2 M + 1) + (Nat.log2 (n + 2) + 1) * e) := (Nat.pow_add _ _ _).symm
          _ ≤ 2 ^ (e * Nat.log2 (n + 2) + (Nat.log2 M + e + 1) + 1) :=
              Nat.pow_le_pow_right (by decide) (by ring_nf; omega)
      rcases Nat.eq_zero_or_pos (M * (n + 2) ^ e) with hz | hpos
      · rw [hz]; simp
      · have hlt2 := (Nat.log2_lt (by omega)).mpr hprod; omega
  let M_g := max m 1 * A + 2
  let k' := max k 1
  let c_out := d * (m + 2) * k'
  let d_out := d * (m + 2) * (Nat.log2 M_g + k' + 2)
  let A_out := 2 * m' * (C_mod + 2) * (A + 1) ^ 2 + 1
  let k_out := 2 * k'
  refine ⟨c_out, d_out, A_out, k_out, fun n => compileACC0ToNC2 m (C n),
    fun n => (hcomp (C n) (hwf n)).1,
    fun n => (hcomp (C n) (hwf n)).2.1.trans (hvc n),
    fun n => ?_, fun n => ?_,
    fun n x hx => ((hcomp (C n) (hwf n)).2.2.2.2 x).trans (hev n x ((mem_wordsOfLen_iff n x).mpr hx))⟩
  · have hpk : (n + 2) ^ k ≤ (n + 2) ^ k' := Nat.pow_le_pow_right (by omega) (Nat.le_max_left k 1)
    have h1p : 1 ≤ (n + 2) ^ k' := Nat.one_le_pow k' (n + 2) (by omega)
    have harg_le : max m 1 * (C n).gates.length + 2 ≤ M_g * (n + 2) ^ k' := by
      have hg : max m 1 * (C n).gates.length ≤ max m 1 * A * (n + 2) ^ k' := by
        calc max m 1 * (C n).gates.length
            ≤ max m 1 * (A * (n + 2) ^ k') :=
              Nat.mul_le_mul_left _ (Nat.le_trans (hsz n) (Nat.mul_le_mul_left A hpk))
          _ = max m 1 * A * (n + 2) ^ k' := (Nat.mul_assoc _ _ _).symm
      dsimp only [M_g]; rw [Nat.add_mul]; omega
    have hl1 : Nat.log2 (max m 1 * (C n).gates.length + 2) + 1 ≤
        k' * Nat.log2 (n + 2) + (Nat.log2 M_g + k' + 2) := by
      have hl0 := Nat.le_trans (hlog2_mono harg_le) (hlog2_poly M_g k' n)
      omega
    have hd0 := (hcomp (C n) (hwf n)).2.2.1
    calc (compileACC0ToNC2 m (C n)).depth
        ≤ (C n).depth * ((Nat.log2 (max m 1 * (C n).gates.length + 2) + 1) * (m + 2)) := hd0
      _ ≤ d * ((k' * Nat.log2 (n + 2) + (Nat.log2 M_g + k' + 2)) * (m + 2)) :=
          Nat.mul_le_mul (hdep n) (Nat.mul_le_mul_right (m + 2) hl1)
      _ = c_out * Nat.log2 (n + 2) + d_out := by dsimp only [c_out, d_out]; ring
  · have hpk : (n + 2) ^ k ≤ (n + 2) ^ k' := Nat.pow_le_pow_right (by omega) (Nat.le_max_left k 1)
    have h1p : 1 ≤ (n + 2) ^ k' := Nat.one_le_pow k' (n + 2) (by omega)
    have h1p2 : 1 ≤ (n + 2) ^ k_out := Nat.one_le_pow k_out (n + 2) (by omega)
    have hG1 : (C n).gates.length + 1 ≤ (A + 1) * (n + 2) ^ k' := by
      have hg := Nat.le_trans (hsz n) (Nat.mul_le_mul_left A hpk)
      rw [Nat.add_mul]; omega
    have hG_sq : (C n).gates.length * (2 * m' * ((C n).gates.length + 1) * (C_mod + 2)) ≤
        (2 * m' * (C_mod + 2) * (A + 1) ^ 2) * (n + 2) ^ k_out := by
      have hGG : (C n).gates.length * ((C n).gates.length + 1) ≤
          (A + 1) ^ 2 * (n + 2) ^ k_out := by
        calc (C n).gates.length * ((C n).gates.length + 1)
            ≤ ((C n).gates.length + 1) * ((C n).gates.length + 1) :=
              Nat.mul_le_mul_right _ (by omega)
          _ ≤ ((A + 1) * (n + 2) ^ k') * ((A + 1) * (n + 2) ^ k') := Nat.mul_le_mul hG1 hG1
          _ = (A + 1) ^ 2 * ((n + 2) ^ k' * (n + 2) ^ k') := by ring
          _ = (A + 1) ^ 2 * (n + 2) ^ k_out := by
              dsimp only [k_out]; rw [← Nat.pow_add, Nat.two_mul]
      calc (C n).gates.length * (2 * m' * ((C n).gates.length + 1) * (C_mod + 2))
          = (2 * m' * (C_mod + 2)) * ((C n).gates.length * ((C n).gates.length + 1)) := by ring
        _ ≤ (2 * m' * (C_mod + 2)) * ((A + 1) ^ 2 * (n + 2) ^ k_out) :=
            Nat.mul_le_mul_left _ hGG
        _ = (2 * m' * (C_mod + 2) * (A + 1) ^ 2) * (n + 2) ^ k_out := by ring
    have hsz0 := (hcomp (C n) (hwf n)).2.2.2.1
    calc (compileACC0ToNC2 m (C n)).gates.length
        ≤ (C n).gates.length * (2 * m' * ((C n).gates.length + 1) * (C_mod + 2)) + 1 := hsz0
      _ ≤ (2 * m' * (C_mod + 2) * (A + 1) ^ 2) * (n + 2) ^ k_out + 1 * (n + 2) ^ k_out :=
          Nat.add_le_add hG_sq (by omega)
      _ = A_out * (n + 2) ^ k_out := by dsimp only [A_out]; rw [Nat.add_mul, Nat.one_mul]

/-- **Unconditional Containment `InACC0 m ⊆ InNC1` (`inACC0_implies_inNC1`):**
For every modulus `m : Nat`, every language in `InACC0 m` belongs to `InNC1`. -/
theorem inACC0_implies_inNC1 {m : Nat} {L : Word → Bool} (hL : InACC0 m L) : InNC1 L :=
  (inAlogtime_iff_inNC1 L).mp (nc1_circuit_in_alogtime (inACC0_implies_inLogDepthCircuit hL))

/-! ## Section 2: Two-Sided Strict `ACC⁰[m] ⊊ NC¹` Amplification & 7-Way Collapse Equivalences -/

/-- **Two-Sided Strict `ACC⁰[m] ⊊ NC¹` Amplification (`allender_koucky_strict_acc0_below_nc1`):**
Combines unconditional inclusions `InACC0 m ⊆ InNC1 ∩ InTC0Wires ∩ InTC0` with Allender–Koucký
amplification: for any modulus `m : Nat`, a depth-independent `n^{1 + 1/t}` `ACC⁰[m]` lower bound
for `wordProblemS5Word` or `bfvpWord` establishes the full two-sided strict separation
`InACC0 m ⊊ InNC1` (`(∀ L, InACC0 m L → InNC1 L) ∧ (∃ L, InNC1 L ∧ ¬ InACC0 m L)`). -/
theorem allender_koucky_strict_acc0_below_nc1 (m : Nat) :
    (∀ L : Word → Bool, InACC0 m L → InNC1 L ∧ InTC0Wires L ∧ InTC0 L) ∧
    ((∃ t : Nat, 1 ≤ t ∧
        (¬ InNearLinearACC0 m t wordProblemS5Word ∨ ¬ InNearLinearACC0 m t bfvpWord)) →
      (∀ L : Word → Bool, InACC0 m L → InNC1 L) ∧
      (∃ L : Word → Bool, InNC1 L ∧ ¬ InACC0 m L)) :=
  ⟨fun _ hL => ⟨inACC0_implies_inNC1 hL, inACC0_implies_inTC0Wires hL, inACC0_implies_inTC0 hL⟩,
   fun hlb => ⟨fun _ hL => inACC0_implies_inNC1 hL,
     (allender_koucky_acc0_amplification m).2 hlb |>.2.2⟩⟩

/-- **7-Way `TC⁰` Collapse Equivalence (`allender_koucky_implies_tc0_eq_nc1_iff_near_linear`):**
*(Allender & Koucký CCC 2008 / JACM 2010)*
Equates polynomial-size `TC⁰` collapse of `NC¹` directly with near-linear `O(n^{1 + 1/t})`
constant-depth threshold circuits at **every** `t ≥ 1` (and even at **some** `t ≥ 1`):
1. `∀ L, InNC1 L → InTC0 L` (`NC¹ ⊆ TC⁰`),
2. `InTC0 bfvpWord`,
3. `InTC0 wordProblemS5Word`,
4. `∀ t ≥ 1, InNearLinearTC0 t bfvpWord ∧ InNearLinearTC0 t wordProblemS5Word`,
5. `∃ t ≥ 1, InNearLinearTC0 t bfvpWord ∨ InNearLinearTC0 t wordProblemS5Word`,
6. `¬ DepthIndependentTC0LB bfvpWord`,
7. `¬ DepthIndependentTC0LB wordProblemS5Word`. -/
theorem allender_koucky_implies_tc0_eq_nc1_iff_near_linear :
    ((∀ L : Word → Bool, InNC1 L → InTC0 L) ↔ InTC0 bfvpWord) ∧
    (InTC0 bfvpWord ↔ InTC0 wordProblemS5Word) ∧
    (InTC0 wordProblemS5Word ↔
      ∀ t : Nat, 1 ≤ t → InNearLinearTC0 t bfvpWord ∧ InNearLinearTC0 t wordProblemS5Word) ∧
    ((∀ t : Nat, 1 ≤ t → InNearLinearTC0 t bfvpWord ∧ InNearLinearTC0 t wordProblemS5Word) ↔
      ∃ t : Nat, 1 ≤ t ∧ (InNearLinearTC0 t bfvpWord ∨ InNearLinearTC0 t wordProblemS5Word)) ∧
    ((∃ t : Nat, 1 ≤ t ∧ (InNearLinearTC0 t bfvpWord ∨ InNearLinearTC0 t wordProblemS5Word)) ↔
      ¬ DepthIndependentTC0LB bfvpWord) ∧
    (¬ DepthIndependentTC0LB bfvpWord ↔ ¬ DepthIndependentTC0LB wordProblemS5Word) := by
  refine ⟨inTC0_s5_iff_bfvp_iff_nc1_sub_tc0.2.2.symm,
    inTC0_s5_iff_bfvp_iff_nc1_sub_tc0.1.symm,
    ⟨fun hs5 t ht => ⟨(allender_koucky_poly_to_near_linear_tc0.1 (Or.inl hs5) t ht).2,
      (allender_koucky_poly_to_near_linear_tc0.1 (Or.inl hs5) t ht).1⟩,
     fun hall => inNearLinearTC0_implies_inTC0 (by decide : 1 ≤ 1) (hall 1 (by decide)).2⟩,
    ⟨fun hall => ⟨1, by decide, Or.inl (hall 1 (by decide)).1⟩,
     fun ⟨t, ht, hor⟩ t' ht' => by
       have htc0 : InTC0 wordProblemS5Word ∨ InTC0 bfvpWord :=
         hor.elim (fun h => Or.inr (inNearLinearTC0_implies_inTC0 ht h))
           (fun h => Or.inl (inNearLinearTC0_implies_inTC0 ht h))
       exact ⟨(allender_koucky_poly_to_near_linear_tc0.1 htc0 t' ht').2,
         (allender_koucky_poly_to_near_linear_tc0.1 htc0 t' ht').1⟩⟩,
    ⟨fun ⟨t, ht, hor⟩ hlb => by
       have htc0 : InTC0 wordProblemS5Word ∨ InTC0 bfvpWord :=
         hor.elim (fun h => Or.inr (inNearLinearTC0_implies_inTC0 ht h))
           (fun h => Or.inl (inNearLinearTC0_implies_inTC0 ht h))
       obtain ⟨t₀, ht₀, hnot₀⟩ := (depthIndependentTC0LB_iff_exists_not_nearLinear bfvpWord).mp hlb
       exact hnot₀ (allender_koucky_poly_to_near_linear_tc0.1 htc0 t₀ ht₀).2,
     fun hn_lb => by
       have h1 : InNearLinearTC0 1 bfvpWord := by
         by_contra hnot1
         exact hn_lb ((depthIndependentTC0LB_iff_exists_not_nearLinear bfvpWord).mpr
           ⟨1, by decide, hnot1⟩)
       exact ⟨1, by decide, Or.inl h1⟩⟩,
    ⟨fun hn_bf hlb_s5 => by
       obtain ⟨t₀, ht₀, hnot_s5⟩ :=
         (depthIndependentTC0LB_iff_exists_not_nearLinear wordProblemS5Word).mp hlb_s5
       have h1 : InNearLinearTC0 1 bfvpWord := by
         by_contra hnot1
         exact hn_bf ((depthIndependentTC0LB_iff_exists_not_nearLinear bfvpWord).mpr
           ⟨1, by decide, hnot1⟩)
       have hbf : InTC0 bfvpWord := inNearLinearTC0_implies_inTC0 (by decide : 1 ≤ 1) h1
       exact hnot_s5 (allender_koucky_poly_to_near_linear_tc0.1 (Or.inr hbf) t₀ ht₀).1,
     fun hn_s5 hlb_bf => by
       obtain ⟨t₀, ht₀, hnot_bf⟩ :=
         (depthIndependentTC0LB_iff_exists_not_nearLinear bfvpWord).mp hlb_bf
       have h1 : InNearLinearTC0 1 wordProblemS5Word := by
         by_contra hnot1
         exact hn_s5 ((depthIndependentTC0LB_iff_exists_not_nearLinear wordProblemS5Word).mpr
           ⟨1, by decide, hnot1⟩)
       have hs5 : InTC0 wordProblemS5Word := inNearLinearTC0_implies_inTC0 (by decide : 1 ≤ 1) h1
       exact hnot_bf (allender_koucky_poly_to_near_linear_tc0.1 (Or.inl hs5) t₀ ht₀).2⟩⟩

/-- Wire-count counterpart equating `NC¹ ⊆ InTC0Wires`, `InTC0Wires bfvpWord`,
`InTC0Wires wordProblemS5Word`, `∀ t ≥ 1, InNearLinearTC0Wires t`, and `¬ DepthIndependentTC0WiresLB`. -/
theorem allender_koucky_implies_tc0Wires_eq_nc1_iff_near_linear :
    ((∀ L : Word → Bool, InNC1 L → InTC0Wires L) ↔ InTC0Wires bfvpWord) ∧
    (InTC0Wires bfvpWord ↔ InTC0Wires wordProblemS5Word) ∧
    (InTC0Wires wordProblemS5Word ↔
      ∀ t : Nat, 1 ≤ t →
        InNearLinearTC0Wires t bfvpWord ∧ InNearLinearTC0Wires t wordProblemS5Word) ∧
    ((∀ t : Nat, 1 ≤ t →
        InNearLinearTC0Wires t bfvpWord ∧ InNearLinearTC0Wires t wordProblemS5Word) ↔
      ¬ DepthIndependentTC0WiresLB wordProblemS5Word) := by
  refine ⟨inTC0Wires_s5_iff_bfvp_iff_nc1_sub_tc0Wires.2.2.symm,
    inTC0Wires_s5_iff_bfvp_iff_nc1_sub_tc0Wires.1.symm,
    ⟨fun hs5 t ht => ⟨(allender_koucky_poly_to_near_linear_tc0.2 (Or.inl hs5) t ht).2,
      (allender_koucky_poly_to_near_linear_tc0.2 (Or.inl hs5) t ht).1⟩,
     fun hall => (inNearLinearTC0Wires_implies (by decide : 1 ≤ 1) (hall 1 (by decide)).2).2⟩,
    ⟨fun hall hlb => by
       obtain ⟨t₀, ht₀, hnot₀⟩ :=
         (depthIndependentTC0WiresLB_iff_exists_not_nearLinear wordProblemS5Word).mp hlb
       exact hnot₀ (hall t₀ ht₀).2,
     fun hn_lb t ht => by
       have h1 : InNearLinearTC0Wires 1 wordProblemS5Word := by
         by_contra hnot1
         exact hn_lb ((depthIndependentTC0WiresLB_iff_exists_not_nearLinear wordProblemS5Word).mpr
           ⟨1, by decide, hnot1⟩)
       have hs5 : InTC0Wires wordProblemS5Word :=
         (inNearLinearTC0Wires_implies (by decide : 1 ≤ 1) h1).2
       exact ⟨(allender_koucky_poly_to_near_linear_tc0.2 (Or.inl hs5) t ht).2,
         (allender_koucky_poly_to_near_linear_tc0.2 (Or.inl hs5) t ht).1⟩⟩⟩

/-- Exact two-sided `ACC⁰[m] = NC¹` collapse equivalence (`InACC0 m L ↔ InNC1 L` for all `L` iff
`∀ t ≥ 1, InNearLinearACC0 m t bfvpWord ∧ InNearLinearACC0 m t wordProblemS5Word`). -/
theorem allender_koucky_implies_acc0_eq_nc1_iff_near_linear (m : Nat) :
    ((∀ L : Word → Bool, InACC0 m L ↔ InNC1 L) ↔ InACC0 m bfvpWord) ∧
    (InACC0 m bfvpWord ↔ InACC0 m wordProblemS5Word) ∧
    (InACC0 m wordProblemS5Word ↔
      ∀ t : Nat, 1 ≤ t → InNearLinearACC0 m t bfvpWord ∧ InNearLinearACC0 m t wordProblemS5Word) :=
  ⟨⟨fun heq => (heq bfvpWord).mpr bfvpWord_in_nc1,
    fun hbf L => ⟨inACC0_implies_inNC1, (inACC0_s5_iff_bfvp_iff_nc1_sub_acc0 m).2.2.mp hbf L⟩⟩,
   (inACC0_s5_iff_bfvp_iff_nc1_sub_acc0 m).1.symm,
   ⟨fun hs5 t ht => ⟨((allender_koucky_acc0_amplification m).1 (Or.inl hs5) t ht).2,
     ((allender_koucky_acc0_amplification m).1 (Or.inl hs5) t ht).1⟩,
    fun hall => inNearLinearACC0_implies_inACC0 (by decide : 1 ≤ 1) (hall 1 (by decide)).2⟩⟩

/-! ## Section 3: Bridges to `CVP ↔ BFVP ↔ S_5`, `VTC⁰`/`VNC¹`, & Pich's `VTC⁰` Horizon -/

/-- **5-Way `CVP ≤ S_5 ↔ P ⊆ NC¹` Collapse Equivalence (`cvp_reduces_to_wordProblemS5_iff_p_eq_nc1`):**
Links Barrington's `wordProblemS5Word` directly to Ladner's `P`-complete `cvpWord`:
`ProjReduces cvpWord wordProblemS5Word ↔ NC1Reduces cvpWord wordProblemS5Word ↔
ProjReduces cvpWord bfvpWord ↔ (∀ L, InBM_P L → InNC1 L) ↔ (∀ L, InPPoly L → InNC1 L)`. -/
theorem cvp_reduces_to_wordProblemS5_iff_p_eq_nc1 :
    (ProjReduces cvpWord wordProblemS5Word ↔ NC1Reduces cvpWord wordProblemS5Word) ∧
    (NC1Reduces cvpWord wordProblemS5Word ↔ ProjReduces cvpWord bfvpWord) ∧
    (ProjReduces cvpWord bfvpWord ↔ ∀ L : Word → Bool, InBM_P L → InNC1 L) ∧
    ((∀ L : Word → Bool, InBM_P L → InNC1 L) ↔ ∀ L : Word → Bool, InPPoly L → InNC1 L) := by
  have hs5_bf := s5_equiv_bfvp_proj_nc1
  have hcvp := cvp_reduces_to_bfvp_iff_p_eq_nc1
  refine ⟨⟨projReduces_to_nc1Reduces, fun hnc1 => ?_⟩,
    ⟨fun hnc1 => hcvp.1.mpr (nc1Reduces_trans hnc1 hs5_bf.2.2.1),
     fun hproj => projReduces_to_nc1Reduces (projReduces_trans hproj hs5_bf.2.1)⟩,
    hcvp.1.trans hcvp.2.1, hcvp.2.1.symm.trans hcvp.2.2.1⟩
  exact projReduces_trans (hcvp.1.mpr (nc1Reduces_trans hnc1 hs5_bf.2.2.1)) hs5_bf.2.1

/-- **KRW Non-Reducibility to `wordProblemS5Word` (`krw_implies_cvp_not_reduces_to_wordProblemS5`):**
Under `KRWConjecture`, `cvpWord` neither `NC¹`-reduces nor projection-reduces to `wordProblemS5Word`,
and `VNC¹ ≠_{Σ^B_1} V¹`. -/
theorem krw_implies_cvp_not_reduces_to_wordProblemS5 (hKRW : KRWConjecture) :
    ¬ NC1Reduces cvpWord wordProblemS5Word ∧
    ¬ ProjReduces cvpWord wordProblemS5Word ∧
    ¬ (∀ (lenTerm : NumTerm) (φ : SigmaB0Form),
        Nonempty (V1Proof [] [] [.bExStr 1 lenTerm φ]) →
        Nonempty (VNC1Proof [] [] [.bExStr 1 lenTerm φ])) := by
  obtain ⟨_, _, hnot_proj_bf, hneq_v1⟩ := krw_implies_vnc1_strictly_below_v1_and_cvp_not_reduces hKRW
  have hnot_nc1_s5 : ¬ NC1Reduces cvpWord wordProblemS5Word :=
    fun h => hnot_proj_bf (cvp_reduces_to_wordProblemS5_iff_p_eq_nc1.2.1.mp h)
  exact ⟨hnot_nc1_s5, fun hp => hnot_nc1_s5 (projReduces_to_nc1Reduces hp), hneq_v1⟩

/-- **`VTC⁰` Witnessed Lower-Bound Collapse Forces Near-Linear `O(n^{1+1/t})` `TC⁰` Circuits
(`vtc0_witnessed_lb_forces_near_linear_tc0`):**
For any witness-length term `lenTerm` dominating input length `N` (such as `lenTerm = .len 0`) and
any target formula `fBit`, a `VTC⁰` proof of `[.bExStr 1 lenTerm (witnessedCircuitLBMatrix fBit)]`
collapses **every** `InNC1` language into `InTC0` and forces `O(n^{1 + 1/t})` constant-depth `TC⁰`
circuits (`InNearLinearTC0 t`) for both `bfvpWord` and `wordProblemS5Word` at **every** `t ≥ 1`. -/
theorem vtc0_witnessed_lb_forces_near_linear_tc0 (lenTerm : NumTerm) (fBit : SigmaB0Form)
    (hLenDom : ∀ N : Nat, N ≤ lenTerm.evalLen (fun _ => 0) (singleLen N))
    (π : VTC0Proof [] [] [.bExStr 1 lenTerm (witnessedCircuitLBMatrix fBit)]) :
    (∀ L : Word → Bool, InNC1 L → InTC0 L) ∧
    (∀ t : Nat, 1 ≤ t →
      InNearLinearTC0 t bfvpWord ∧ InNearLinearTC0 t wordProblemS5Word) := by
  have hNC1_to_TC0 : ∀ L : Word → Bool, InNC1 L → InTC0 L := by
    intro L hL
    obtain ⟨c, k, hDAG⟩ := inNC1_to_boolDAG hL
    choose B hBwf hBvc hBsz hBeval using hDAG
    have hBsz' : ∀ n, (B n).gates.length ≤ max c 1 * (n + 2) ^ k := fun n =>
      Nat.le_trans (hBsz n) (Nat.mul_le_mul_right _ (Nat.le_max_left c 1))
    refine vtc0_witnessed_lb_collapses_to_tc0 lenTerm fBit π L (max c 1) k (Nat.le_max_right c 1)
      B hBwf hBvc hBsz'
      (fun n x hx => hBeval n x ((mem_wordsOfLen_iff n x).mp hx))
      (fun n => ?_)
    let s := (B n).gates.length
    let N := n + s + 2 + circuitEncLen n s
    exact Nat.le_trans (by dsimp only [N]; omega : n + s ≤ N) (hLenDom N)
  have hbf : InTC0 bfvpWord := hNC1_to_TC0 bfvpWord bfvpWord_in_nc1
  exact ⟨hNC1_to_TC0, fun t ht =>
    ⟨(allender_koucky_poly_to_near_linear_tc0.1 (Or.inr hbf) t ht).2,
     (allender_koucky_poly_to_near_linear_tc0.1 (Or.inr hbf) t ht).1⟩⟩

/-- **Near-Linear `n^{1+1/t}` `TC⁰` Lower Bounds Block All `VTC⁰` Witnessed Lower Bounds
(`near_linear_tc0_lb_blocks_vtc0_witnessed_lb`):**
Contrapositively, if either `wordProblemS5Word` or `bfvpWord` satisfies `DepthIndependentTC0LB`
(i.e. even a single fixed `t ≥ 1` near-linear `n^{1 + 1/t}` `TC⁰` gate lower bound across constant
depths), then `VTC⁰` **cannot prove** `[.bExStr 1 lenTerm (witnessedCircuitLBMatrix fBit)]` for any
input-dominating `lenTerm` (including `lenTerm = .len 0`) and any `fBit`. -/
theorem near_linear_tc0_lb_blocks_vtc0_witnessed_lb
    (hLB : DepthIndependentTC0LB wordProblemS5Word ∨ DepthIndependentTC0LB bfvpWord)
    (lenTerm : NumTerm) (fBit : SigmaB0Form)
    (hLenDom : ∀ N : Nat, N ≤ lenTerm.evalLen (fun _ => 0) (singleLen N)) :
    IsEmpty (VTC0Proof [] [] [.bExStr 1 lenTerm (witnessedCircuitLBMatrix fBit)]) := by
  refine ⟨fun π => ?_⟩
  have hforce := (vtc0_witnessed_lb_forces_near_linear_tc0 lenTerm fBit hLenDom π).2
  rcases hLB with hs5 | hbf
  · obtain ⟨t, ht, hnot⟩ := (depthIndependentTC0LB_iff_exists_not_nearLinear wordProblemS5Word).mp hs5
    exact hnot (hforce t ht).2
  · obtain ⟨t, ht, hnot⟩ := (depthIndependentTC0LB_iff_exists_not_nearLinear bfvpWord).mp hbf
    exact hnot (hforce t ht).1

/-- **Unified Allender–Koucký & Pich `VTC⁰` Unprovability Synergy
(`allender_koucky_pich_vtc0_unprovability_bridge`):**
Synthesizes the four logical and proof-complexity bridges around `TC⁰` amplification:
1. **Witnessed LB Barrier from Near-Linear `TC⁰` Hardness:** `DepthIndependentTC0LB` for
   `wordProblemS5Word` or `bfvpWord` simultaneously separates `InTC0` from `InNC1` and blocks all
   `VTC⁰` witnessed lower-bound proofs (specialized cleanly to `lenTerm = .len 0`);
2. **Bounded Reverse-Mathematics Collapse (`VTC⁰ ⊢ BFV` or `VTC⁰ =_{Σ^B_1} VNC¹`):** either
   hypothesis collapses `InUniformNC1` into `InUniformTC0 ∩ InTC0`;
3. **Pich's `TC⁰`-PRF Truth-Table Unprovability Horizon:** under any `TC0PRFSecure F invDenom` (or
   depth-3 `TC0Depth3PRF`), `VTC⁰` (`≡ TC⁰-Frege`) cannot prove super-polynomial truth-table
   circuit lower bounds `circuitLBTTBodyS2` under any large `InUniformTC0` property `P` — hence
   proving even a depth-independent `n^{1 + 1/t}` `TC⁰` lower bound for `S_5` or `BFVP` already
   implies super-polynomial `TC⁰` circuit lower bounds beyond the `VTC⁰` natural-proofs horizon;
4. **Propositional Proof-Complexity Parallel (`AC⁰[m]-Frege ≤_p TC⁰-Frege ≤_p Frege`):** for every
   modulus `m ≥ 1` and depth `d`, `tc0PKFregeSystem (3 * d + 6)` and `pkFregeSystem` polynomially
   `p`-simulate `ac0ModPFregeSystem m d`, mirroring `InACC0 m ⊆ InTC0` and `InACC0 m ⊆ InNC1`. -/
theorem allender_koucky_pich_vtc0_unprovability_bridge :
    -- (1) Depth-independent `n^{1+1/t}` LB separates `TC⁰` from `NC¹` and blocks `VTC⁰` witnessed LBs
    ((DepthIndependentTC0LB wordProblemS5Word ∨ DepthIndependentTC0LB bfvpWord) →
      (∃ L : Word → Bool, InNC1 L ∧ ¬ InTC0 L) ∧
      (∀ fBit : SigmaB0Form,
        IsEmpty (VTC0Proof [] [] [.bExStr 1 (.len 0) (witnessedCircuitLBMatrix fBit)]))) ∧
    -- (2) `VTC⁰ =_{Σ^B_1} VNC¹` or `VTC⁰ ⊢ BFV` collapses uniform `NC¹` to uniform `TC⁰`
    ((∀ (lenTerm : NumTerm) (φ : SigmaB0Form),
        Nonempty (VNC1Proof [] [] [.bExStr 1 lenTerm φ]) →
        Nonempty (VTC0Proof [] [] [.bExStr 1 lenTerm φ])) →
      ∀ L : Word → Bool, InUniformNC1 L → InUniformTC0 L ∧ InTC0 L) ∧
    ((∀ (spec : BFVSpec) (Y : Nat), spec.hasStrVar Y = false →
        Nonempty (VTC0Proof [] [] [.bExStr Y spec.lenTerm (bfvForm spec Y)])) →
      ∀ L : Word → Bool, InUniformNC1 L → InUniformTC0 L ∧ InTC0 L) ∧
    -- (3) Pich's `TC⁰`-PRF truth-table unprovability in `VTC⁰` (`≡ TC⁰-Frege`)
    (∀ {d A k : Nat} {invDenom : Nat → Nat} (F : TC0PRF d A k),
      TC0PRFSecure F invDenom →
      ∀ {tVar mVar cVar xVar wVar : Nat},
        tVar ≠ mVar → tVar ≠ cVar → tVar ≠ xVar → tVar ≠ wVar →
        mVar ≠ cVar → mVar ≠ xVar → mVar ≠ wVar →
        cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
        ∀ {nTerm pow2Term sTerm : NumTerm},
          nTerm.hasStrVar tVar = false → pow2Term.hasStrVar tVar = false →
          sTerm.hasStrVar tVar = false →
          nTerm.hasStrVar mVar = false → pow2Term.hasStrVar mVar = false →
          sTerm.hasStrVar mVar = false →
          nTerm.hasStrVar cVar = false → pow2Term.hasStrVar cVar = false →
          sTerm.hasStrVar cVar = false →
          nTerm.hasStrVar xVar = false → pow2Term.hasStrVar xVar = false →
          sTerm.hasStrVar xVar = false →
          nTerm.hasStrVar wVar = false → pow2Term.hasStrVar wVar = false →
          sTerm.hasStrVar wVar = false →
          ∀ (premForm : SigmaB0Form), premForm.hasStrVar cVar = false →
          ∀ (ρ : Nat → Nat → Nat) (n₀ : Nat),
            (∀ n ≥ n₀, nTerm.eval (ρ n) (fun _ => []) = n) →
            (∀ n ≥ n₀, pow2Term.eval (ρ n) (fun _ => []) = 2 ^ n) →
            (∀ n ≥ n₀, tc0CompiledPolyBound A k n + 1 ≤ sTerm.eval (ρ n) (fun _ => [])) →
            ∀ (P : Word → Bool), InUniformTC0 P → LargeDensity (fun _ T => P T) invDenom →
              (∀ n ≥ n₀, ∀ T : Word, T.length = 2 ^ n → P T = true →
                satSigmaB0 (ρ n) (updateEnv (updateEnv (fun _ => []) tVar T) mVar (pow2Table n))
                  premForm = true) →
              IsEmpty (SecondOrderKPTProof .vtc0
                [(tVar, pow2Term), (mVar, .mul nTerm pow2Term),
                 (cVar, circuitEncLenTerm nTerm sTerm)]
                [isPow2TableForm mVar nTerm pow2Term
                   (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1),
                 premForm,
                 circuitWellFormedForm cVar nTerm sTerm
                   (max (max nTerm.maxVar sTerm.maxVar)
                     (ttBitAtWord tVar mVar xVar nTerm pow2Term
                       (max nTerm.maxVar (max pow2Term.maxVar sTerm.maxVar) + 1)).maxVar + 1)]
                [circuitLBTTBodyS2 tVar mVar cVar xVar wVar nTerm pow2Term sTerm])) ∧
    -- (4) Propositional proof-complexity parallel `AC⁰[m]-Frege ≤_p TC⁰-Frege ≤_p Frege`
    (∀ (m d : Nat) (hm : 0 < m),
      PSimulates (tc0PKFregeSystem (3 * d + 6)) (ac0ModPFregeSystem m d hm) ∧
      PSimulates pkFregeSystem (ac0ModPFregeSystem m d hm)) := by
  refine ⟨fun hLB => ⟨?_, fun fBit =>
      near_linear_tc0_lb_blocks_vtc0_witnessed_lb hLB (.len 0) fBit fun _ => le_rfl⟩,
    fun hEq => vtc0_eq_vnc1_implies_nc1_eq_tc0 hEq,
    fun hBFV => vtc0_proves_bfv_implies_nc1_eq_tc0 hBFV,
    fun F hSec _ _ _ _ _ htm htc htx htw hmc hmx hmw hcx hcw hxw _ _ _
        ht_n ht_p ht_s hm_n hm_p hm_s hc_n hc_p hc_s hx_n hx_p hx_s hw_n hw_p hw_s
        premForm hprem_c ρ n₀ hn_eval hp2_eval hs_ge P hP_tc0 hLarge hP_prem =>
      vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf F hSec
        htm htc htx htw hmc hmx hmw hcx hcw hxw
        ht_n ht_p ht_s hm_n hm_p hm_s hc_n hc_p hc_s hx_n hx_p hx_s hw_n hw_p hw_s
        premForm hprem_c ρ n₀ hn_eval hp2_eval hs_ge P hP_tc0 hLarge hP_prem,
    fun m d hm => ⟨tc0_frege_p_simulates_ac0ModM m d hm, frege_p_simulates_ac0ModM m d hm⟩⟩
  rcases hLB with hs5 | hbf
  · obtain ⟨t, ht, hnot⟩ := (depthIndependentTC0LB_iff_exists_not_nearLinear wordProblemS5Word).mp hs5
    exact (allender_koucky_n_pow_1_plus_eps_separates_tc0_nc1.1 ⟨t, ht, Or.inl hnot⟩).2.2
  · obtain ⟨t, ht, hnot⟩ := (depthIndependentTC0LB_iff_exists_not_nearLinear bfvpWord).mp hbf
    exact (allender_koucky_n_pow_1_plus_eps_separates_tc0_nc1.1 ⟨t, ht, Or.inr hnot⟩).2.2

end PNP.TC0SizeHierarchyAndBarrierBridge
