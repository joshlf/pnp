/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.PY86DetCVPAndCompletenessCore

/-!
# Papadimitriou–Yannakakis (1986): Completeness, Exponential Separations, Sharpness & Witnesses

This module completes the formalization of Christos H. Papadimitriou and Mihalis Yannakakis (1986),
*"A note on succinct representations of graphs"*, *Information and Control* **71**(3):181–185
(`doi:10.1016/s0019-9958(86)80009-2`), together with the Galperin–Wigderson (1983) / Wagner (1986)
`EXP`-completeness of `SuccinctCVP`:

1. **Deterministic Tableau Equivalence (`Section 1`):**
   - `detTableauSuccinctCVP_iff`: exact equivalence between `cvpLang (expandTable (detTableauSuccinctCVP M x m))`
     and `M.detAcceptsIn x (2 ^ m - 1)`.
2. **Concrete Countable Basis `py86Basis` & Flagship Completeness Theorems (`Section 2`):**
   - `py86_sat3_proj_col3` and `py86_sat3_proj_indset` (`IsProjectionRed` instances),
   - `py86_succinct_3sat_nexp_complete` (`Succinct3SAT` is `InNEXP_TM`-hard and in `InNEXP py86Basis`),
   - `py86_succinct_3col_nexp_complete` and `py86_succinct_indset_nexp_complete` (via
     `py86_projection_red_lifts_to_succinct`),
   - `py86_succinct_cvp_exp_complete` (`SuccinctCVP` is `InEXP_TM`-hard and in `InEXP py86Basis`),
   - `py86_succinct_breaks_p_vs_exp_barrier` (unconditional `P → EXP \ P` and `NP → NEXP \ NP`
     complexity jumps under `SuccinctLang`, plus general hardness-exclusion corollaries).
3. **Sharpness Contrasts (`Section 3`):**
   - `py86_trivial_and_local_succinct_in_p`: `O(1)`-bit local property `edge01Lang` stays in
     `InP coreBasis` under `SuccinctLang`.
   - `py86_succinct_nonempty_is_np_complete`: `nonEmptyLang ∈ InP py86Basis` jumps to
     `CircuitSAT` (`InNP coreBasis` and `sat3Lang ≤_m^p SuccinctLang nonEmptyLang`).
   - `py86_nonlocal_reduction_fails_succinct_composition`: `parityBit` cannot be realized as any
     1-bit `projBit` lookup for `n ≥ 1`, proving projection locality is essential.
4. **Executable `decide` Witnesses (`Section 4`):**
   - Five kernel-checked `decide` witnesses exercising succinct 3-CNF formulas, projection
     composition, `Succinct(NonEmpty) = CircuitSAT`, `Succinct(Edge01)`, and `SuccinctCVP`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.PY86SharpnessAndWitnessTheorem

open PNP.PY86SuccinctCircuitAndNExpModelCore
open PNP.PY86Succinct3SATAndGraphNExpCompleteCore
open PNP.PY86CookLevinAndCVPCompletenessCore
open PNP.PY86DetCVPAndCompletenessCore

/-! ## Section 1: Exact Deterministic Tableau Equivalence (`detTableauSuccinctCVP_iff`) -/

private theorem pyntm_run_state_lt (M : PYNTM) (x : Word) (ch : Nat → Bool) :
    ∀ t : Nat, (M.run x ch t).state < clStates M
  | 0 => Nat.succ_pos _
  | t + 1 => by
      change (M.step (ch t) (M.run x ch t)).state < clStates M
      unfold PYNTM.step PYNTM.trans clStates; dsimp only
      exact Nat.mod_lt _ (Nat.succ_pos _)

private theorem cvpCellSlots_getD_body (M : PYNTM) {s : Nat} (hs : s < cvpTagBase M) :
    (cvpCellSlots M).getD s cvpFalseSlot =
      ((cvpBuildBody M).1.slots[s]'hs).shiftPrevT (cvpTagBase M) := by
  have hB := cvpSlotBits_spec M
  have hbase : cvpTagBase M = (cvpBuildBody M).1.slots.length := rfl
  have hacc1 : cvpAcc1Slot M = (cvpBuildBody M).1.slots.length + clNumCell M + 1 := rfl
  have haccP : cvpAccPrefSlot M = 2 ^ cvpSlotBits M - 1 := rfl
  rw [hacc1] at hB
  have hs' : s < (cvpBuildBody M).1.slots.length := hs
  unfold cvpCellSlots; dsimp only
  rw [List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp [haccP]; omega),
    List.getElem?_append_left (by simp; omega),
    List.getElem?_append_left (by simp; omega),
    List.getElem?_append_left (by simp; exact hs'),
    List.getElem?_eq_getElem (by simp; exact hs'), Option.getD_some]
  simp only [List.getElem_map]; rfl

private theorem cvpCellSlots_getD_tag (M : PYNTM) {c : Nat} (hc : c < clNumCell M) :
    (cvpCellSlots M).getD (cvpTagBase M + c) cvpFalseSlot =
      ⟨true, true, .same, (cvpBuildBody M).2.getD c 0, .same, 0⟩ := by
  have hB := cvpSlotBits_spec M
  have hbase : cvpTagBase M = (cvpBuildBody M).1.slots.length := rfl
  have hacc1 : cvpAcc1Slot M = (cvpBuildBody M).1.slots.length + clNumCell M + 1 := rfl
  have haccP : cvpAccPrefSlot M = 2 ^ cvpSlotBits M - 1 := rfl
  rw [hacc1] at hB
  unfold cvpCellSlots; dsimp only
  rw [hbase, List.getD_eq_getElem?_getD,
    List.getElem?_append_left (by simp [haccP]; omega),
    List.getElem?_append_left (by simp; omega),
    List.getElem?_append_left (by simp; omega),
    List.getElem?_append_right (by simp),
    List.getElem?_eq_getElem (by simp; omega), Option.getD_some]
  simp [show (cvpBuildBody M).1.slots.length + c - (cvpBuildBody M).1.slots.length = c by omega]

private theorem cvpCellSlots_getD_acc (M : PYNTM) :
    (cvpCellSlots M).getD (cvpTagBase M + clNumCell M) cvpFalseSlot =
      (if 1 < clStates M then
        ⟨true, true, .same, cvpTagBase M + clTagHead 1 0, .same, cvpTagBase M + clTagHead 1 1⟩
      else cvpFalseSlot) ∧
    (cvpCellSlots M).getD (cvpAcc1Slot M) cvpFalseSlot =
      (if 1 < clStates M then
        ⟨true, true, .same, cvpTagBase M + clNumCell M, .same, cvpTagBase M + clTagHead 1 2⟩
      else cvpFalseSlot) ∧
    (cvpCellSlots M).getD (cvpAccPrefSlot M) cvpFalseSlot =
      ⟨true, true, .prevP, cvpAccPrefSlot M, .same, cvpAcc1Slot M⟩ := by
  have hB := cvpSlotBits_spec M
  have hbase : cvpTagBase M = (cvpBuildBody M).1.slots.length := rfl
  have hacc1 : cvpAcc1Slot M = (cvpBuildBody M).1.slots.length + clNumCell M + 1 := rfl
  have haccP : cvpAccPrefSlot M = 2 ^ cvpSlotBits M - 1 := rfl
  rw [hacc1] at hB
  refine ⟨?_, ?_, ?_⟩
  · unfold cvpCellSlots; dsimp only
    rw [hbase, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [haccP]; try omega),
      List.getElem?_append_left (by simp; try omega),
      List.getElem?_append_right (by simp)]
    simp [show (cvpBuildBody M).1.slots.length + clNumCell M -
      ((cvpBuildBody M).1.slots.length + clNumCell M) = 0 by omega]
  · unfold cvpCellSlots; dsimp only
    rw [hacc1, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by simp [haccP]; try omega),
      List.getElem?_append_left (by simp; try omega),
      List.getElem?_append_right (by simp; try omega)]
    simp [show (cvpBuildBody M).1.slots.length + clNumCell M + 1 -
      ((cvpBuildBody M).1.slots.length + clNumCell M) = 1 by omega]; rfl
  · unfold cvpCellSlots; dsimp only
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by simp [haccP]; try omega)]
    have hlen : (((cvpBuildBody M).1.slots.map (CvpSlot.shiftPrevT (cvpBuildBody M).1.slots.length) ++
        (List.range (clNumCell M)).map (fun c =>
          (⟨true, true, .same, (cvpBuildBody M).2.getD c 0, .same, 0⟩ : CvpSlot)) ++
        [if 1 < clStates M then
          ⟨true, true, .same, (cvpBuildBody M).1.slots.length + clTagHead 1 0, .same,
            (cvpBuildBody M).1.slots.length + clTagHead 1 1⟩
         else cvpFalseSlot,
         if 1 < clStates M then
          ⟨true, true, .same, (cvpBuildBody M).1.slots.length + clNumCell M, .same,
            (cvpBuildBody M).1.slots.length + clTagHead 1 2⟩
         else cvpFalseSlot]) ++
        List.replicate (cvpAccPrefSlot M -
          ((cvpBuildBody M).1.slots.map (CvpSlot.shiftPrevT (cvpBuildBody M).1.slots.length) ++
           (List.range (clNumCell M)).map (fun c =>
             (⟨true, true, .same, (cvpBuildBody M).2.getD c 0, .same, 0⟩ : CvpSlot)) ++
           [if 1 < clStates M then
             ⟨true, true, .same, (cvpBuildBody M).1.slots.length + clTagHead 1 0, .same,
               (cvpBuildBody M).1.slots.length + clTagHead 1 1⟩
            else cvpFalseSlot,
            if 1 < clStates M then
             ⟨true, true, .same, (cvpBuildBody M).1.slots.length + clNumCell M, .same,
               (cvpBuildBody M).1.slots.length + clTagHead 1 2⟩
            else cvpFalseSlot]).length) cvpFalseSlot).length = cvpAccPrefSlot M := by
      simp [haccP]; omega
    rw [hlen, Nat.sub_self]; rfl

private theorem evalCvpBodySlots_getD_step (prevL prevC prevR : Nat → Bool) (isP0 : Bool)
    (slots : List CvpSlot) {i : Nat} (hi : i < slots.length) (h2 : 2 ≤ i) :
    let vals := evalCvpBodySlots prevL prevC prevR isP0 slots
    let sl := slots[i]
    let rd (r : CvpRel) (s : Nat) : Bool := match r with
      | .same => if s < i then vals.getD s false else false
      | .prevP => false | .prevTL => prevL s | .prevTC => prevC s | .prevTR => prevR s
    vals.getD i false = evalCvpOp sl.op0 sl.op1 (rd sl.uRel sl.uSlot) (rd sl.vRel sl.vSlot) := by
  have hgo : ∀ (idx : Nat) (acc : List Bool) (gs : List CvpSlot) (k : Nat)
      (hk : k < gs.length), acc.length = idx → 2 ≤ idx + k →
      let out := evalCvpBodySlots.go prevL prevC prevR isP0 idx acc gs
      let sl := gs[k]
      let rd (r : CvpRel) (s : Nat) : Bool := match r with
        | .same => if s < idx + k then out.getD s false else false
        | .prevP => false | .prevTL => prevL s | .prevTC => prevC s | .prevTR => prevR s
      out.getD (idx + k) false =
        evalCvpOp sl.op0 sl.op1 (rd sl.uRel sl.uSlot) (rd sl.vRel sl.vSlot) := by
    intro idx acc gs
    induction gs generalizing idx acc with
    | nil => intro k hk; cases hk
    | cons g rest ih =>
        intro k hk hacc hge2
        cases k with
        | zero =>
            dsimp only [evalCvpBodySlots.go]
            have hne1 : idx ≠ 1 := by omega
            have hpre (s : Nat) (hs : s < idx) (v : Bool) :
                (evalCvpBodySlots.go prevL prevC prevR isP0 (idx + 1) (acc ++ [v]) rest).getD
                  s false = acc.getD s false := by
              rw [evalCvpBodySlots_go_prefix _ _ _ _ _ _ _ (by simp [hacc]; omega),
                List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega),
                ← List.getD_eq_getElem?_getD]
            conv_lhs =>
              rw [evalCvpBodySlots_go_prefix _ _ _ _ _ _ _ (by simp [hacc]),
                List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hacc,
                show idx + 0 - idx = 0 by omega, List.getElem?_cons_zero, Option.getD_some]
            simp only [Nat.add_zero, hne1, ↓reduceIte, List.getElem_cons_zero]
            have hrd (v : Bool) (r : CvpRel) (s : Nat) :
                (match r with
                  | .same => acc.getD s false
                  | .prevP => false | .prevTL => prevL s | .prevTC => prevC s | .prevTR => prevR s) =
                (match r with
                  | .same => if s < idx then
                      (evalCvpBodySlots.go prevL prevC prevR isP0 (idx + 1) (acc ++ [v]) rest).getD
                        s false
                    else false
                  | .prevP => false | .prevTL => prevL s | .prevTC => prevC s | .prevTR => prevR s) := by
              cases r <;> try rfl
              by_cases hs : s < idx
              · simp only [hs, ↓reduceIte]; exact (hpre s hs v).symm
              · simp only [hs, ↓reduceIte]
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
            have hcongr : ∀ a₁ a₂ b₁ b₂ : Bool, a₁ = a₂ → b₁ = b₂ →
                evalCvpOp g.op0 g.op1 a₁ b₁ = evalCvpOp g.op0 g.op1 a₂ b₂ := by
              rintro _ _ _ _ rfl rfl; rfl
            exact hcongr _ _ _ _ (hrd _ g.uRel g.uSlot) (hrd _ g.vRel g.vSlot)
        | succ k' =>
            let nextAcc := acc ++ [if idx = 1 then isP0 else
              let read (r : CvpRel) (s : Nat) : Bool := match r with
                | .same => acc.getD s false
                | .prevP => false | .prevTL => prevL s | .prevTC => prevC s
                | .prevTR => prevR s
              evalCvpOp g.op0 g.op1 (read g.uRel g.uSlot) (read g.vRel g.vSlot)]
            have hstep := ih (idx + 1) nextAcc k' (by simpa using hk)
              (by simp [nextAcc, hacc]) (by omega)
            have hidx : idx + (k' + 1) = idx + 1 + k' := by omega
            dsimp only [evalCvpBodySlots.go]
            simp only [List.getElem_cons_succ, hidx]
            exact hstep
  cases slots with
  | nil => cases hi
  | cons g rest =>
      have hstep := hgo 0 [] (g :: rest) i hi rfl (by omega)
      simpa [evalCvpBodySlots] using hstep

private def detCvpCell (M : PYNTM) (m t p s : Nat) : Nat :=
  s + 2 ^ cvpSlotBits M * (p + 2 ^ m * t)

private abbrev detCvpVals (M : PYNTM) (x : Word) (m : Nat) : List Bool :=
  cvpEvalPrefix (detCvpK M m) (expandTable (detTableauSuccinctCVP M x m)) (2 ^ detCvpK M m)

private theorem detCvpCell_monoT (M : PYNTM) (m : Nat) {t1 t2 p1 p2 s1 s2 : Nat}
    (ht : t1 < t2) (hp1 : p1 < 2 ^ m) (hs1 : s1 < 2 ^ cvpSlotBits M) :
    detCvpCell M m t1 p1 s1 < detCvpCell M m t2 p2 s2 := by
  have h1 : p1 + 2 ^ m * t1 < 2 ^ m * t2 := by
    have : 2 ^ m * (t1 + 1) ≤ 2 ^ m * t2 := Nat.mul_le_mul_left _ ht
    rw [Nat.mul_add, Nat.mul_one] at this; omega
  have h2 : 2 ^ cvpSlotBits M * (p1 + 2 ^ m * t1 + 1) ≤ 2 ^ cvpSlotBits M * (p2 + 2 ^ m * t2) :=
    Nat.mul_le_mul_left _ (by omega)
  dsimp only [detCvpCell]; rw [Nat.mul_add, Nat.mul_one] at h2; omega

private theorem detCvpCell_monoP (M : PYNTM) (m : Nat) {t p1 p2 s1 s2 : Nat}
    (hp : p1 < p2) (hs1 : s1 < 2 ^ cvpSlotBits M) :
    detCvpCell M m t p1 s1 < detCvpCell M m t p2 s2 := by
  have h2 : 2 ^ cvpSlotBits M * (p1 + 2 ^ m * t + 1) ≤ 2 ^ cvpSlotBits M * (p2 + 2 ^ m * t) :=
    Nat.mul_le_mul_left _ (by omega)
  dsimp only [detCvpCell]; rw [Nat.mul_add, Nat.mul_one] at h2; omega

private theorem detCvp_wire_eq (M : PYNTM) (x : Word) (m : Nat) {t p s : Nat}
    (ht : t < 2 ^ m) (hp : p < 2 ^ m) (hs : s < 2 ^ cvpSlotBits M) :
    (detCvpVals M x m).getD (detCvpCell M m t p s) false =
      evalCvpOp (cvpGateSpec M x m t p s).1 (cvpGateSpec M x m t p s).2.1
        (if (cvpGateSpec M x m t p s).2.2.1 < detCvpCell M m t p s then
          (detCvpVals M x m).getD (cvpGateSpec M x m t p s).2.2.1 false else false)
        (if (cvpGateSpec M x m t p s).2.2.2 < detCvpCell M m t p s then
          (detCvpVals M x m).getD (cvpGateSpec M x m t p s).2.2.2 false else false) := by
  set g := detCvpCell M m t p s
  have hg_eq : s + 2 ^ cvpSlotBits M * (p + 2 ^ m * t) = g := rfl
  have hg : g < 2 ^ detCvpK M m :=
    (detCvp_slice_eval M ht hp hs (Nat.two_pow_pos (detCvpK M m + 2))).1
  obtain ⟨ho0, ho1, hu, hv⟩ := detTableauSuccinctCVP_gate_spec M x ht hp hs
  rw [hg_eq] at ho0 ho1 hu hv
  dsimp only [detCvpVals]
  rw [cvpEvalPrefix_getD_of_lt (detCvpK M m) _ hg, cvpEvalPrefix_last]
  unfold cvpEvalGate; dsimp only
  change evalCvpOp ((expandTable (detTableauSuccinctCVP M x m)).getD
      (g * 2 ^ (detCvpK M m + 2)) false)
    ((expandTable (detTableauSuccinctCVP M x m)).getD
      (g * 2 ^ (detCvpK M m + 2) + 1) false) _ _ = _
  rw [ho0, ho1, hu, hv]
  congr 1
  · by_cases hlt : (cvpGateSpec M x m t p s).2.2.1 < g
    · simp only [hlt, ↓reduceIte]
      rw [cvpEvalPrefix_getD_of_lt (detCvpK M m) _ hlt,
        cvpEvalPrefix_getD_of_lt (detCvpK M m) _ (Nat.lt_trans hlt hg)]
    · simp only [hlt, ↓reduceIte]
  · by_cases hlt : (cvpGateSpec M x m t p s).2.2.2 < g
    · simp only [hlt, ↓reduceIte]
      rw [cvpEvalPrefix_getD_of_lt (detCvpK M m) _ hlt,
        cvpEvalPrefix_getD_of_lt (detCvpK M m) _ (Nat.lt_trans hlt hg)]
    · simp only [hlt, ↓reduceIte]

private theorem detCvp_slot0_false (M : PYNTM) (x : Word) (m : Nat) {t p : Nat}
    (ht : t < 2 ^ m) (hp : p < 2 ^ m) :
    (detCvpVals M x m).getD (detCvpCell M m t p 0) false = false := by
  rw [detCvp_wire_eq M x m ht hp (Nat.two_pow_pos (cvpSlotBits M))]
  have h0b : 0 < cvpTagBase M := by
    have := (cvpBuildBody_spec M).1.1; dsimp only [cvpTagBase]; omega
  have h0sl : (cvpCellSlots M).getD 0 cvpFalseSlot = cvpFalseSlot := by
    rw [cvpCellSlots_getD_body M h0b]
    have h0w := (cvpBuildBody_spec M).1.2.1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0b, Option.getD_some] at h0w
    rw [h0w]; rfl
  have hspec : (cvpGateSpec M x m t p 0).1 = false ∧ (cvpGateSpec M x m t p 0).2.1 = false := by
    unfold cvpGateSpec; dsimp only; by_cases ht0 : t = 0
    · subst ht0
      simp [show ¬ cvpTagBase M ≤ 0 by omega, show ¬ cvpTagBase M + clNumCell M ≤ 0 by omega]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ht0),
        ite_eq_right_of_eq_false _ _ (eq_false (by decide : (0 : Nat) ≠ 1)), h0sl]
      exact ⟨rfl, rfl⟩
  rw [hspec.1, hspec.2]; rfl

private theorem detCvp_liftAcc (M : PYNTM) (x : Word) (m : Nat) {t : Nat} (ht : t < 2 ^ m)
    (hTags : ∀ p, p < 2 ^ m → ∀ c, c < clNumCell M →
      (detCvpVals M x m).getD (detCvpCell M m t p (cvpTagBase M + c)) false =
        decide (c = clExpectedTag (M.run x (fun _ => false) t) p)) :
    ∀ p, p < 2 ^ m →
      (detCvpVals M x m).getD (detCvpCell M m t p (cvpAccPrefSlot M)) false =
        decide ((M.run x (fun _ => false) t).head ≤ p ∧ (M.run x (fun _ => false) t).state = 1) := by
  set B := cvpSlotBits M
  have hB := cvpSlotBits_spec M
  have hB_eq : cvpSlotBits M = B := rfl
  rw [hB_eq] at hB
  obtain ⟨hAcc0Slot, hAcc1Slot, hAccPSlot⟩ := cvpCellSlots_getD_acc M
  have hbase3 : 3 ≤ cvpTagBase M := (cvpBuildBody_spec M).1.1
  have hAcc1Val (p : Nat) (hp : p < 2 ^ m) :
      (detCvpVals M x m).getD (detCvpCell M m t p (cvpAcc1Slot M)) false =
        decide ((M.run x (fun _ => false) t).head = p ∧ (M.run x (fun _ => false) t).state = 1) := by
    have hA0Lt : cvpTagBase M + clNumCell M < 2 ^ B := by dsimp only [cvpAcc1Slot] at hB; omega
    have hA1Lt : cvpAcc1Slot M < 2 ^ B := by omega
    have hA0Val : (detCvpVals M x m).getD (detCvpCell M m t p (cvpTagBase M + clNumCell M)) false =
        if 1 < clStates M then
          decide ((M.run x (fun _ => false) t).head = p ∧ (M.run x (fun _ => false) t).state = 1 ∧
            (((M.run x (fun _ => false) t).tape p).toNat = 0 ∨
              ((M.run x (fun _ => false) t).tape p).toNat = 1))
        else false := by
      rw [detCvp_wire_eq M x m ht hp hA0Lt]
      have hspec : cvpGateSpec M x m t p (cvpTagBase M + clNumCell M) =
          if 1 < clStates M then
            (true, true, detCvpCell M m t p (cvpTagBase M + clTagHead 1 0),
              detCvpCell M m t p (cvpTagBase M + clTagHead 1 1))
          else (false, false, detCvpCell M m t p 0, detCvpCell M m t p 0) := by
        unfold cvpGateSpec; dsimp only
        by_cases ht0 : t = 0
        · subst ht0
          simp only [show ¬ (cvpTagBase M + clNumCell M < cvpTagBase M + clNumCell M) by omega,
            decide_false, Bool.and_false, Bool.false_eq_true, Nat.le_refl, ↓reduceIte, hAcc0Slot]
          by_cases h1S : 1 < clStates M <;> simp [h1S, cvpFalseSlot, detCvpCell]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false ht0),
            ite_eq_right_of_eq_false _ _ (eq_false (by omega : cvpTagBase M + clNumCell M ≠ 1)),
            hAcc0Slot]
          by_cases h1S : 1 < clStates M <;> simp [h1S, cvpFalseSlot, detCvpCell]
      rw [hspec]; by_cases h1S : 1 < clStates M
      · simp only [h1S, ↓reduceIte, evalCvpOp]
        have h0c : clTagHead 1 0 < clNumCell M := by unfold clTagHead clNumCell; omega
        have h1c : clTagHead 1 1 < clNumCell M := by unfold clTagHead clNumCell; omega
        have hlt0 : detCvpCell M m t p (cvpTagBase M + clTagHead 1 0) <
            detCvpCell M m t p (cvpTagBase M + clNumCell M) := by dsimp only [detCvpCell]; omega
        have hlt1 : detCvpCell M m t p (cvpTagBase M + clTagHead 1 1) <
            detCvpCell M m t p (cvpTagBase M + clNumCell M) := by dsimp only [detCvpCell]; omega
        simp only [hlt0, hlt1, ↓reduceIte, hTags p hp _ h0c, hTags p hp _ h1c]
        apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, decide_eq_true_eq]
        unfold clExpectedTag clTagHead clTagSym; split_ifs with hph
        · have := tapeSym_toNat_lt ((M.run x (fun _ => false) t).tape p); omega
        · have := tapeSym_toNat_lt ((M.run x (fun _ => false) t).tape p); omega
      · simp [h1S, evalCvpOp]
    rw [detCvp_wire_eq M x m ht hp hA1Lt]
    have hspec : cvpGateSpec M x m t p (cvpAcc1Slot M) =
        if 1 < clStates M then
          (true, true, detCvpCell M m t p (cvpTagBase M + clNumCell M),
            detCvpCell M m t p (cvpTagBase M + clTagHead 1 2))
        else (false, false, detCvpCell M m t p 0, detCvpCell M m t p 0) := by
      unfold cvpGateSpec; dsimp only
      by_cases ht0 : t = 0
      · subst ht0
        simp only [show ¬ (cvpAcc1Slot M < cvpTagBase M + clNumCell M) by unfold cvpAcc1Slot; omega,
          show cvpTagBase M + clNumCell M ≤ cvpAcc1Slot M by unfold cvpAcc1Slot; omega,
          decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hAcc1Slot]
        by_cases h1S : 1 < clStates M <;> simp [h1S, cvpFalseSlot, detCvpCell]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false ht0),
          ite_eq_right_of_eq_false _ _ (eq_false (by unfold cvpAcc1Slot; omega)), hAcc1Slot]
        by_cases h1S : 1 < clStates M <;> simp [h1S, cvpFalseSlot, detCvpCell]
    rw [hspec]; by_cases h1S : 1 < clStates M
    · simp only [h1S, ↓reduceIte, evalCvpOp]
      have h2c : clTagHead 1 2 < clNumCell M := by unfold clTagHead clNumCell; omega
      have hlt0 : detCvpCell M m t p (cvpTagBase M + clNumCell M) <
          detCvpCell M m t p (cvpAcc1Slot M) := by dsimp only [detCvpCell, cvpAcc1Slot]; omega
      have hlt2 : detCvpCell M m t p (cvpTagBase M + clTagHead 1 2) <
          detCvpCell M m t p (cvpAcc1Slot M) := by dsimp only [detCvpCell, cvpAcc1Slot]; omega
      simp only [hlt0, hlt2, ↓reduceIte, hA0Val, h1S, hTags p hp _ h2c]
      apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, decide_eq_true_eq]
      unfold clExpectedTag clTagHead clTagSym; split_ifs with hph
      · have := tapeSym_toNat_lt ((M.run x (fun _ => false) t).tape p); omega
      · have := tapeSym_toNat_lt ((M.run x (fun _ => false) t).tape p); omega
    · have hst := pyntm_run_state_lt M x (fun _ => false) t
      simp [h1S, evalCvpOp, show (M.run x (fun _ => false) t).state ≠ 1 by omega]
  intro p hp
  induction p with
  | zero =>
      have hPLt : cvpAccPrefSlot M < 2 ^ B := by dsimp only [cvpAccPrefSlot]; rw [hB_eq]; omega
      rw [detCvp_wire_eq M x m ht hp hPLt]
      have hspec : cvpGateSpec M x m t 0 (cvpAccPrefSlot M) =
          (true, true, detCvpCell M m t 0 0, detCvpCell M m t 0 (cvpAcc1Slot M)) := by
        unfold cvpGateSpec; dsimp only; by_cases ht0 : t = 0
        · subst ht0
          simp only [show ¬ (cvpAccPrefSlot M < cvpTagBase M + clNumCell M) by
              dsimp only [cvpAccPrefSlot, cvpAcc1Slot] at hB ⊢; rw [hB_eq]; omega,
            show cvpTagBase M + clNumCell M ≤ cvpAccPrefSlot M by
              dsimp only [cvpAccPrefSlot, cvpAcc1Slot] at hB ⊢; rw [hB_eq]; omega,
            decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hAccPSlot]
          simp [detCvpCell]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false ht0),
            ite_eq_right_of_eq_false _ _ (eq_false (by
              dsimp only [cvpAccPrefSlot, cvpAcc1Slot] at hB ⊢; rw [hB_eq]; omega)),
            hAccPSlot]
          simp [detCvpCell]
      rw [hspec]; simp only [evalCvpOp]
      have hlt0 : detCvpCell M m t 0 0 < detCvpCell M m t 0 (cvpAccPrefSlot M) := by
        dsimp only [detCvpCell, cvpAccPrefSlot]; rw [hB_eq]; omega
      have hlt1 : detCvpCell M m t 0 (cvpAcc1Slot M) < detCvpCell M m t 0 (cvpAccPrefSlot M) := by
        dsimp only [detCvpCell, cvpAccPrefSlot]; rw [hB_eq]; omega
      simp only [hlt0, hlt1, ↓reduceIte, detCvp_slot0_false M x m ht hp, Bool.false_or, hAcc1Val 0 hp]
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
  | succ p' ihp =>
      have hPLt : cvpAccPrefSlot M < 2 ^ B := by dsimp only [cvpAccPrefSlot]; rw [hB_eq]; omega
      rw [detCvp_wire_eq M x m ht hp hPLt]
      have hspec : cvpGateSpec M x m t (p' + 1) (cvpAccPrefSlot M) =
          (true, true, detCvpCell M m t p' (cvpAccPrefSlot M),
            detCvpCell M m t (p' + 1) (cvpAcc1Slot M)) := by
        unfold cvpGateSpec; dsimp only; by_cases ht0 : t = 0
        · subst ht0
          simp only [show ¬ (cvpAccPrefSlot M < cvpTagBase M + clNumCell M) by
              dsimp only [cvpAccPrefSlot, cvpAcc1Slot] at hB ⊢; rw [hB_eq]; omega,
            show cvpTagBase M + clNumCell M ≤ cvpAccPrefSlot M by
              dsimp only [cvpAccPrefSlot, cvpAcc1Slot] at hB ⊢; rw [hB_eq]; omega,
            decide_false, Bool.and_false, Bool.false_eq_true, ↓reduceIte, hAccPSlot]
          simp [detCvpCell]
        · rw [ite_eq_right_of_eq_false _ _ (eq_false ht0),
            ite_eq_right_of_eq_false _ _ (eq_false (by
              dsimp only [cvpAccPrefSlot, cvpAcc1Slot] at hB ⊢; rw [hB_eq]; omega)),
            hAccPSlot]
          simp [detCvpCell]
      rw [hspec]; simp only [evalCvpOp]
      have hltP : detCvpCell M m t p' (cvpAccPrefSlot M) <
          detCvpCell M m t (p' + 1) (cvpAccPrefSlot M) :=
        detCvpCell_monoP M m (Nat.lt_succ_self p') hPLt
      have hlt1 : detCvpCell M m t (p' + 1) (cvpAcc1Slot M) <
          detCvpCell M m t (p' + 1) (cvpAccPrefSlot M) := by
        dsimp only [detCvpCell, cvpAccPrefSlot]; rw [hB_eq]; omega
      simp only [hltP, hlt1, ↓reduceIte, ihp (by omega), hAcc1Val (p' + 1) hp]
      apply Bool.eq_iff_iff.mpr; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega

private theorem detCvp_step_tags (M : PYNTM) (x : Word) (m : Nat) {t : Nat} (ht1 : t + 1 < 2 ^ m)
    (ihTags : ∀ p, p < 2 ^ m → ∀ c, c < clNumCell M →
      (detCvpVals M x m).getD (detCvpCell M m t p (cvpTagBase M + c)) false =
        decide (c = clExpectedTag (M.run x (fun _ => false) t) p)) :
    ∀ p, p < 2 ^ m → ∀ c, c < clNumCell M →
      (detCvpVals M x m).getD (detCvpCell M m (t + 1) p (cvpTagBase M + c)) false =
        decide (c = clExpectedTag (M.run x (fun _ => false) (t + 1)) p) := by
  set B := cvpSlotBits M
  have hB := cvpSlotBits_spec M
  have hB_eq : cvpSlotBits M = B := rfl
  rw [hB_eq] at hB
  intro p hp c hc
  let prevL (c' : Nat) : Bool :=
    decide (0 < p ∧ c' = clExpectedTag (M.run x (fun _ => false) t) (p - 1))
  let prevC (c' : Nat) : Bool := decide (c' = clExpectedTag (M.run x (fun _ => false) t) p)
  let prevR (c' : Nat) : Bool :=
    decide (p + 1 < 2 ^ m ∧ c' = clExpectedTag (M.run x (fun _ => false) t) (p + 1))
  have hwfBody := (cvpBuildBody_spec M).1
  have hBodyEval : ∀ s, s < cvpTagBase M →
      (detCvpVals M x m).getD (detCvpCell M m (t + 1) p s) false =
        (evalCvpBodySlots prevL prevC prevR (p == 0) (cvpBuildBody M).1.slots).getD s false := by
    intro s; induction s using Nat.strong_induction_on with
    | h s ihs =>
        intro hsB
        have hsLt : s < 2 ^ B := by dsimp only [cvpAcc1Slot] at hB; omega
        by_cases hs0 : s = 0
        · subst hs0
          rw [detCvp_slot0_false M x m ht1 hp,
            (cvpBuilder_eval_012 prevL prevC prevR (p == 0) hwfBody).1]
        · by_cases hs1 : s = 1
          · subst hs1
            rw [detCvp_wire_eq M x m ht1 hp hsLt]
            have hspec : cvpGateSpec M x m (t + 1) p 1 =
                (p == 0, false, detCvpCell M m (t + 1) p 0, detCvpCell M m (t + 1) p 0) := by
              unfold cvpGateSpec; simp [detCvpCell]
            rw [hspec]
            have hlt0 : detCvpCell M m (t + 1) p 0 < detCvpCell M m (t + 1) p 1 := by
              dsimp only [detCvpCell]; omega
            simp only [hlt0, ↓reduceIte, detCvp_slot0_false M x m ht1 hp,
              (cvpBuilder_eval_012 prevL prevC prevR (p == 0) hwfBody).2.1]
            cases (p == 0) <;> rfl
          · rw [detCvp_wire_eq M x m ht1 hp hsLt, evalCvpBodySlots_getD_step prevL prevC prevR
              (p == 0) _ hsB (by omega)]
            have hsl := cvpCellSlots_getD_body M hsB
            have hwi := hwfBody.2.2.2.2 s hsB
            set orig := (cvpBuildBody M).1.slots[s]'hsB
            have hspec : cvpGateSpec M x m (t + 1) p s =
                let sh := orig.shiftPrevT (cvpTagBase M)
                let res (r : CvpRel) (idx : Nat) : Nat := match r with
                  | .same => detCvpCell M m (t + 1) p idx
                  | .prevP => if p = 0 then detCvpCell M m (t + 1) 0 0
                      else detCvpCell M m (t + 1) (p - 1) idx
                  | .prevTL => if p = 0 then detCvpCell M m (t + 1) p 0
                      else detCvpCell M m t (p - 1) idx
                  | .prevTC => detCvpCell M m t p idx
                  | .prevTR => if p + 1 = 2 ^ m then detCvpCell M m (t + 1) p 0
                      else detCvpCell M m t (p + 1) idx
                (sh.op0, sh.op1, res sh.uRel sh.uSlot, res sh.vRel sh.vSlot) := by
              unfold cvpGateSpec; dsimp only
              rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.succ_ne_zero t)),
                ite_eq_right_of_eq_false _ _ (eq_false hs1), hsl]
              refine Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ ?_))
              · cases hu : ((cvpBuildBody M).1.slots[s]'hsB).uRel <;>
                  simp [CvpSlot.shiftPrevT, orig, hu, detCvpCell]
              · cases hv : ((cvpBuildBody M).1.slots[s]'hsB).vRel <;>
                  simp [CvpSlot.shiftPrevT, orig, hv, detCvpCell]
            rw [hspec]; dsimp only [CvpSlot.shiftPrevT]
            have hArg (r : CvpRel) (idx : Nat) :
                r ≠ .prevP → (r = .same → idx < s) → (r ≠ .same → idx < clNumCell M) →
                (let shIdx := match r with
                  | .prevTL | .prevTC | .prevTR => idx + cvpTagBase M | _ => idx
                 let u := match r with
                  | .same => detCvpCell M m (t + 1) p shIdx
                  | .prevP => if p = 0 then detCvpCell M m (t + 1) 0 0
                      else detCvpCell M m (t + 1) (p - 1) shIdx
                  | .prevTL => if p = 0 then detCvpCell M m (t + 1) p 0
                      else detCvpCell M m t (p - 1) shIdx
                  | .prevTC => detCvpCell M m t p shIdx
                  | .prevTR => if p + 1 = 2 ^ m then detCvpCell M m (t + 1) p 0
                      else detCvpCell M m t (p + 1) shIdx
                 if u < detCvpCell M m (t + 1) p s then (detCvpVals M x m).getD u false
                 else false) =
                (match r with
                  | .same => if idx < s then
                      (evalCvpBodySlots prevL prevC prevR (p == 0)
                        (cvpBuildBody M).1.slots).getD idx false else false
                  | .prevP => false | .prevTL => prevL idx | .prevTC => prevC idx
                  | .prevTR => prevR idx) := by
              intro hnoP hSm hPr
              cases r with
              | same =>
                  have hlt := hSm rfl
                  have hclt : detCvpCell M m (t + 1) p idx < detCvpCell M m (t + 1) p s := by
                    dsimp only [detCvpCell]; omega
                  simp only [hlt, hclt, ↓reduceIte]; exact ihs idx hlt (by omega)
              | prevP => exact False.elim (hnoP rfl)
              | prevTL =>
                  have hc' := hPr (by intro h; cases h)
                  have hltS : idx + cvpTagBase M < 2 ^ B := by
                    dsimp only [cvpAcc1Slot] at hB; omega
                  by_cases hp0 : p = 0
                  · subst hp0; simp only [↓reduceIte, prevL, Nat.lt_irrefl, false_and, decide_false]
                    have h0lt : detCvpCell M m (t + 1) 0 0 < detCvpCell M m (t + 1) 0 s := by
                      dsimp only [detCvpCell]; omega
                    simp only [h0lt, ↓reduceIte, detCvp_slot0_false M x m ht1 hp]
                  · simp only [hp0, ↓reduceIte, prevL, show 0 < p by omega, true_and]
                    have hclt := detCvpCell_monoT M m (t1 := t) (t2 := t + 1) (p1 := p - 1)
                      (p2 := p) (s1 := idx + cvpTagBase M) (s2 := s) (Nat.lt_succ_self t)
                      (by omega) hltS
                    simp only [hclt, ↓reduceIte]
                    rw [Nat.add_comm idx (cvpTagBase M), ihTags (p - 1) (by omega) idx hc']
              | prevTC =>
                  have hc' := hPr (by intro h; cases h)
                  have hltS : idx + cvpTagBase M < 2 ^ B := by
                    dsimp only [cvpAcc1Slot] at hB; omega
                  have hclt := detCvpCell_monoT M m (t1 := t) (t2 := t + 1) (p1 := p) (p2 := p)
                    (s1 := idx + cvpTagBase M) (s2 := s) (Nat.lt_succ_self t) hp hltS
                  simp only [hclt, ↓reduceIte]
                  rw [Nat.add_comm idx (cvpTagBase M), ihTags p hp idx hc']
              | prevTR =>
                  have hc' := hPr (by intro h; cases h)
                  have hltS : idx + cvpTagBase M < 2 ^ B := by
                    dsimp only [cvpAcc1Slot] at hB; omega
                  by_cases hpM : p + 1 = 2 ^ m
                  · simp only [hpM, ↓reduceIte, prevR, Nat.lt_irrefl, false_and, decide_false]
                    have h0lt : detCvpCell M m (t + 1) p 0 < detCvpCell M m (t + 1) p s := by
                      dsimp only [detCvpCell]; omega
                    simp only [h0lt, ↓reduceIte, detCvp_slot0_false M x m ht1 hp]
                  · simp only [hpM, ↓reduceIte, prevR, show p + 1 < 2 ^ m by omega, true_and]
                    have hclt := detCvpCell_monoT M m (t1 := t) (t2 := t + 1) (p1 := p + 1)
                      (p2 := p) (s1 := idx + cvpTagBase M) (s2 := s) (Nat.lt_succ_self t)
                      (by omega) hltS
                    simp only [hclt, ↓reduceIte]
                    rw [Nat.add_comm idx (cvpTagBase M), ihTags (p + 1) (by omega) idx hc']
            have hcongr : ∀ a₁ a₂ b₁ b₂ : Bool, a₁ = a₂ → b₁ = b₂ →
                evalCvpOp orig.op0 orig.op1 a₁ b₁ = evalCvpOp orig.op0 orig.op1 a₂ b₂ := by
              rintro _ _ _ _ rfl rfl; rfl
            exact hcongr _ _ _ _
              (hArg orig.uRel orig.uSlot hwi.1 (fun h => hwi.2.2.1 h (by omega)) hwi.2.2.2.2.1)
              (hArg orig.vRel orig.vSlot hwi.2.1 (fun h => hwi.2.2.2.1 h (by omega)) hwi.2.2.2.2.2)
  have hsLt : cvpTagBase M + c < 2 ^ B := by dsimp only [cvpAcc1Slot] at hB; omega
  rw [detCvp_wire_eq M x m ht1 hp hsLt]
  have hspec : cvpGateSpec M x m (t + 1) p (cvpTagBase M + c) =
      (true, true, detCvpCell M m (t + 1) p ((cvpBuildBody M).2.getD c 0),
        detCvpCell M m (t + 1) p 0) := by
    unfold cvpGateSpec; dsimp only
    have hne1 : cvpTagBase M + c ≠ 1 := by
      have := hwfBody.1; dsimp only [cvpTagBase]; omega
    rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.succ_ne_zero t)),
      ite_eq_right_of_eq_false _ _ (eq_false hne1), cvpCellSlots_getD_tag M hc]
    simp [detCvpCell]
  rw [hspec]; simp only [evalCvpOp]
  have hwLt : (cvpBuildBody M).2.getD c 0 < cvpTagBase M := (cvpBuildBody_spec M).2.2.1 c hc
  have hltW : detCvpCell M m (t + 1) p ((cvpBuildBody M).2.getD c 0) <
      detCvpCell M m (t + 1) p (cvpTagBase M + c) := by dsimp only [detCvpCell]; omega
  have hlt0 : detCvpCell M m (t + 1) p 0 < detCvpCell M m (t + 1) p (cvpTagBase M + c) := by
    have := hwfBody.1; dsimp only [detCvpCell, cvpTagBase]; omega
  simp only [hltW, hlt0, ↓reduceIte, detCvp_slot0_false M x m ht1 hp, Bool.or_false,
    hBodyEval _ hwLt]
  exact (cvpBuildBody_spec M).2.2.2 m p (M.run x (fun _ => false) t)
    (pyntm_run_state_lt M x (fun _ => false) t)
    (by have := M.run_head_le x (fun _ => false) t; omega) hp c hc

/-- Exact deterministic exponential tableau semantic equivalence for `detTableauSuccinctCVP M x m`:
the expanded `2 ^ (2 * detCvpK M m + 2)`-bit CVP table evaluates to `M.detAcceptsIn x (2 ^ m - 1)`. -/
theorem detTableauSuccinctCVP_iff (M : PYNTM) (x : Word) (m : Nat) :
    cvpLang (expandTable (detTableauSuccinctCVP M x m)) = M.detAcceptsIn x (2 ^ m - 1) := by
  set B := cvpSlotBits M; set k := detCvpK M m
  set T := expandTable (detTableauSuccinctCVP M x m)
  have hB := cvpSlotBits_spec M
  have hB_eq : cvpSlotBits M = B := rfl
  have hkDef : k = B + 2 * m := rfl
  rw [hB_eq] at hB
  have hTlen : T.length = 2 ^ (2 * k + 2) := by
    rw [expandTable_length, (detTableauSuccinctCVP_wf_size M x m).2.1]; rfl
  have hCvp : cvpLang T = (detCvpVals M x m).getD (2 ^ k - 1) false := by
    unfold cvpLang; dsimp only
    simp only [hTlen, nat_log2_two_pow, beq_self_eq_true,
      show decide (6 ≤ 2 * k + 2) = true by simp; omega,
      show ((2 * k + 2) % 2 == 0) = true by simp, Bool.true_and, ↓reduceIte,
      show (2 * k + 2 - 2) / 2 = k by omega]; rfl
  have hTagsAll : ∀ t, t < 2 ^ m → ∀ p, p < 2 ^ m → ∀ c, c < clNumCell M →
      (detCvpVals M x m).getD (detCvpCell M m t p (cvpTagBase M + c)) false =
        decide (c = clExpectedTag (M.run x (fun _ => false) t) p) := by
    intro t; induction t with
    | zero =>
        intro ht p hp c hc
        have hsLt : cvpTagBase M + c < 2 ^ B := by dsimp only [cvpAcc1Slot] at hB; omega
        rw [detCvp_wire_eq M x m ht hp hsLt]
        have hspec : cvpGateSpec M x m 0 p (cvpTagBase M + c) =
            (c == clExpectedTag (PYNTM.initConfig x) p, false,
              detCvpCell M m 0 p 0, detCvpCell M m 0 p 0) := by
          unfold cvpGateSpec
          simp [show cvpTagBase M + c < cvpTagBase M + clNumCell M by omega, detCvpCell]
        rw [hspec]
        have hlt0 : detCvpCell M m 0 p 0 < detCvpCell M m 0 p (cvpTagBase M + c) := by
          have := (cvpBuildBody_spec M).1.1; dsimp only [detCvpCell, cvpTagBase] at *; omega
        simp only [hlt0, ↓reduceIte, detCvp_slot0_false M x m ht hp]
        cases hEq : (c == clExpectedTag (PYNTM.initConfig x) p) <;>
          simp [evalCvpOp, PYNTM.run, PYNTM.runFrom, beq_iff_eq] at hEq ⊢ <;> simp [hEq]
    | succ t iht => intro ht1; exact detCvp_step_tags M x m ht1 (iht (by omega))
  rw [hCvp]
  have hmPos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hBPos : 1 ≤ 2 ^ B := Nat.one_le_two_pow
  have hLastEq : 2 ^ k - 1 = detCvpCell M m (2 ^ m - 1) (2 ^ m - 1) (cvpAccPrefSlot M) := by
    have hpow : 2 ^ k = 2 ^ B * (2 ^ m * 2 ^ m) := by
      rw [hkDef, Nat.pow_add, show 2 * m = m + m by omega, Nat.pow_add]
    have hmulSub : ∀ a b : Nat, 1 ≤ a → 1 ≤ b → (a - 1) + a * (b - 1) = a * b - 1 := by
      intro a b ha hb
      cases b with
      | zero => omega
      | succ b' => simp [Nat.mul_succ]; omega
    have h1 := hmulSub (2 ^ m) (2 ^ m) hmPos hmPos
    have h2 := hmulSub (2 ^ B) (2 ^ m * 2 ^ m) hBPos (Nat.mul_le_mul hmPos hmPos)
    dsimp only [detCvpCell, cvpAccPrefSlot]; rw [hB_eq, h1, h2, hpow]
  rw [hLastEq, detCvp_liftAcc M x m (by omega) (hTagsAll (2 ^ m - 1) (by omega)) (2 ^ m - 1) (by omega)]
  have hhd : (M.run x (fun _ => false) (2 ^ m - 1)).head ≤ 2 ^ m - 1 :=
    M.run_head_le x (fun _ => false) (2 ^ m - 1)
  simp only [hhd, true_and, PYNTM.detAcceptsIn]
  apply Bool.eq_iff_iff.mpr; simp

/-! ## Section 2: Concrete Countable Basis `py86Basis` & Flagship Completeness Theorems -/

/-- Bijective encoding of a `PYNTM` transition entry `(q', a', d)` into `Nat`. -/
def encodeTMEntry (e : Nat × TapeSym × TapeDir) : Nat :=
  e.1 * 9 + e.2.1.toNat * 3 + e.2.2.toNat

/-- Inverse decoder for `encodeTMEntry`. -/
def decodeTMEntry (n : Nat) : Nat × TapeSym × TapeDir :=
  let dir : TapeDir := match n % 3 with | 0 => .stay | 1 => .left | _ => .right
  let sym : TapeSym := match (n / 3) % 3 with | 0 => .blank | 1 => .b0 | _ => .b1
  (n / 9, sym, dir)

/-- Round-trip law for `decodeTMEntry ∘ encodeTMEntry`. -/
@[simp] theorem decodeTMEntry_encodeTMEntry (e : Nat × TapeSym × TapeDir) :
    decodeTMEntry (encodeTMEntry e) = e := by
  rcases e with ⟨q, a, d⟩
  unfold encodeTMEntry decodeTMEntry; dsimp only
  have h1 : (q * 9 + a.toNat * 3 + d.toNat) % 3 = d.toNat := by
    cases a <;> cases d <;> simp [TapeSym.toNat, TapeDir.toNat] <;> omega
  have h2 : ((q * 9 + a.toNat * 3 + d.toNat) / 3) % 3 = a.toNat := by
    cases a <;> cases d <;> simp [TapeSym.toNat, TapeDir.toNat] <;> omega
  have h3 : (q * 9 + a.toNat * 3 + d.toNat) / 9 = q := by
    cases a <;> cases d <;> simp [TapeSym.toNat, TapeDir.toNat] <;> omega
  rw [h1, h2, h3]; cases a <;> cases d <;> rfl

/-- Bijective encoding of a list of `Nat` into `Nat` via `Nat.pair`. -/
def encodeNatListNat : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.pair x (encodeNatListNat xs) + 1

/-- Inverse decoder for `encodeNatListNat`. -/
def decodeNatListNat (n : Nat) : List Nat :=
  if hn : n = 0 then []
  else
    let p := Nat.unpair (n - 1)
    have hp : p.2 < n := Nat.lt_of_le_of_lt (Nat.unpair_right_le (n - 1)) (by omega)
    p.1 :: decodeNatListNat p.2
termination_by n

/-- Round-trip law for `decodeNatListNat ∘ encodeNatListNat`. -/
@[simp] theorem decodeNatListNat_encodeNatListNat : ∀ l : List Nat,
    decodeNatListNat (encodeNatListNat l) = l
  | [] => by simp [encodeNatListNat, decodeNatListNat]
  | x :: xs => by
      conv => lhs; unfold encodeNatListNat decodeNatListNat
      simp [decodeNatListNat_encodeNatListNat xs]

/-- Bijective encoding of a `PYNTM` into `Nat`. -/
def encodePYNTM (M : PYNTM) : Nat :=
  Nat.pair M.numStates (encodeNatListNat (M.table.map encodeTMEntry))

/-- Inverse decoder for `encodePYNTM`. -/
def decodePYNTM (n : Nat) : PYNTM :=
  let p := Nat.unpair n
  ⟨p.1, (decodeNatListNat p.2).map decodeTMEntry⟩

/-- Round-trip law for `decodePYNTM ∘ encodePYNTM`. -/
@[simp] theorem decodePYNTM_encodePYNTM (M : PYNTM) :
    decodePYNTM (encodePYNTM M) = M := by
  cases M with | mk ns tbl =>
    simp [encodePYNTM, decodePYNTM, List.map_map, Function.comp_def]

/-- Build a `SuccCircuit` on `2 ^ (w - 1)` inputs (representing a truth assignment `α`) that
evaluates to `true` iff `α` satisfies every active 3-CNF clause in `2 ^ (3 * w)`-bit table `T`. -/
def sat3ToCircSatBuilder (w : Nat) (T : Word) : SuccCircuit :=
  let nVars := 2 ^ (w - 1)
  let expr := BExpr.andAll ((List.range (2 ^ (3 * w))).filterMap fun idx =>
    if T.getD idx false then
      let (l0, l1, l2) := decodeClauseTriple w idx
      let litE (l : Nat) : BExpr := if l % 2 = 0 then .wire (l / 2) else .not (.wire (l / 2))
      some (.or (.or (litE l0) (litE l1)) (litE l2))
    else none)
  mkSuccBExpr nVars expr

/-- Convert an arbitrary binary word `T` into a `CircuitSAT` instance equivalent to `sat3Lang T`. -/
def sat3ToCircSat (T : Word) : SuccCircuit :=
  let n := Nat.log2 T.length
  if T.length == 2 ^ n && isSat3Width n then
    sat3ToCircSatBuilder (n / 3) T
  else
    { numInputs := 1, gates := [.const false], outWire := 0 }

/-- Explicit constant-false `SuccCircuit` of arity `k` (1 gate). -/
def constFalseCircuit (k : Nat) : SuccCircuit :=
  { numInputs := k, gates := [.const false], outWire := 0 }

/-- Build a succinct `SuccCircuit` on `x.length + 2` inputs whose expanded `2 ^ (x.length + 2)`-bit
table has `x` as its exact length-`|x|` prefix (`expandTable.take x.length = x`). -/
def padWordCircuit (x : Word) : SuccCircuit :=
  let m := x.length + 2
  let ws := List.range m
  let expr := BExpr.orAll ((List.range x.length).filterMap fun i =>
    if x.getD i false then some (BExpr.eqNat ws m i) else none)
  mkSuccBExpr m expr

/-- Primitive polynomial-time operations forming the countable Papadimitriou–Yannakakis basis. -/
inductive PY86Op where
  -- Linear-time expanded `3SAT` verifier on `pairWord T α`.
  | sat3Verify
  -- Quadratic-time expanded `3-Colorability` verifier on `pairWord A w`.
  | col3Verify
  -- Quadratic-time expanded `IndependentSet` verifier on `pairWord A s`.
  | indSetVerify
  -- Linear-time expanded monotone-DAG `CVP` evaluator on `T`.
  | cvpEval
  -- Uniform projection address-circuit generator for `3SAT → 3Colorability`.
  | col3AddrGen
  -- Uniform projection mode-circuit generator for `3SAT → 3Colorability`.
  | col3ModeGen
  -- Uniform projection address-circuit generator for `3SAT → IndependentSet`.
  | indSetAddrGen
  -- Uniform projection mode-circuit generator for `3SAT → IndependentSet`.
  | indSetModeGen
  -- Polynomial-time Cook–Levin succinct 3SAT compiler for `(M, c, k)`.
  | cookLevinGen (M : PYNTM) (c k : Nat)
  -- Polynomial-time deterministic tableau succinct CVP compiler for `(M, c, k)`.
  | detCvpGen (M : PYNTM) (c k : Nat)
  -- Linear-time non-emptiness checker `w.any id`.
  | nonEmptyEval
  -- Polynomial-time `3SAT → CircuitSAT` (`Succinct(NonEmpty)`) compiler.
  | sat3ToCircSatGen
  -- Polynomial-time prefix-table padding circuit `x ↦ encodeSuccCircuit (padWordCircuit x)`.
  | padWordGen
  -- Polynomial-time Zak-length padding circuit `x ↦ encodeSuccCircuit (constFalseCircuit (4*(|x|+1)^2))`.
  | padZakGen
  -- Unpadded diagonal-table extractor `T ↦ T.take (Nat.log2 T.length - 2)` (for `expPadDiag`).
  | extractDiagPrefix
  -- Unpadded diagonal-table length guard `T.length == 2^k && 2 ≤ k` (for `expPadDiag`).
  | isDiagPadLen
  -- Unpadded Zak-table length checker (for `nexpPadZak`).
  | extractZakZeros
  deriving DecidableEq, Repr

/-- Bijective Gödel encoding of `PY86Op` into `Nat`. -/
def encodePY86Op : PY86Op → Nat
  | .sat3Verify => 0
  | .col3Verify => 1
  | .indSetVerify => 2
  | .cvpEval => 3
  | .col3AddrGen => 4
  | .col3ModeGen => 5
  | .indSetAddrGen => 6
  | .indSetModeGen => 7
  | .nonEmptyEval => 8
  | .sat3ToCircSatGen => 9
  | .padWordGen => 10
  | .padZakGen => 11
  | .extractDiagPrefix => 12
  | .isDiagPadLen => 13
  | .extractZakZeros => 14
  | .cookLevinGen M c k => 15 + 2 * Nat.pair (encodePYNTM M) (Nat.pair c k)
  | .detCvpGen M c k => 16 + 2 * Nat.pair (encodePYNTM M) (Nat.pair c k)

/-- Inverse decoder for `encodePY86Op`. -/
def decodePY86Op (n : Nat) : Option PY86Op :=
  match n with
  | 0 => some .sat3Verify
  | 1 => some .col3Verify
  | 2 => some .indSetVerify
  | 3 => some .cvpEval
  | 4 => some .col3AddrGen
  | 5 => some .col3ModeGen
  | 6 => some .indSetAddrGen
  | 7 => some .indSetModeGen
  | 8 => some .nonEmptyEval
  | 9 => some .sat3ToCircSatGen
  | 10 => some .padWordGen
  | 11 => some .padZakGen
  | 12 => some .extractDiagPrefix
  | 13 => some .isDiagPadLen
  | 14 => some .extractZakZeros
  | n' =>
      let q := (n' - 15) / 2
      let p := Nat.unpair q
      let ck := Nat.unpair p.2
      if (n' - 15) % 2 = 0 then some (.cookLevinGen (decodePYNTM p.1) ck.1 ck.2)
      else some (.detCvpGen (decodePYNTM p.1) ck.1 ck.2)

/-- Bijective round-trip law for `decodePY86Op ∘ encodePY86Op`. -/
theorem decodePY86Op_encodePY86Op (op : PY86Op) : decodePY86Op (encodePY86Op op) = some op := by
  have hge15 : ∀ m : Nat, 15 ≤ m → decodePY86Op m =
      let q := (m - 15) / 2; let p := Nat.unpair q; let ck := Nat.unpair p.2
      if (m - 15) % 2 = 0 then some (.cookLevinGen (decodePYNTM p.1) ck.1 ck.2)
      else some (.detCvpGen (decodePYNTM p.1) ck.1 ck.2) := by
    intro m hm
    rcases m with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
    all_goals try omega
    rfl
  cases op with
  | cookLevinGen M c k =>
      set v := Nat.pair (encodePYNTM M) (Nat.pair c k)
      change decodePY86Op (15 + 2 * v) = _
      rw [hge15 _ (by omega)]
      simp [show (15 + 2 * v - 15) / 2 = v by omega,
        show (15 + 2 * v - 15) % 2 = 0 by omega, v]
  | detCvpGen M c k =>
      set v := Nat.pair (encodePYNTM M) (Nat.pair c k)
      change decodePY86Op (16 + 2 * v) = _
      rw [hge15 _ (by omega)]
      simp [show (16 + 2 * v - 15) / 2 = v by omega,
        show (16 + 2 * v - 15) % 2 ≠ 0 by omega, v]
  | _ => rfl

/-- Decode a Zak-padded table length `T.length = 2 ^ (4 * (n + 1) ^ 2)` to `some n`. -/
def parseZakPadLen (T : Word) : Option Nat :=
  let k := Nat.log2 T.length
  if T.length == 2 ^ k && (k % 4 == 0) then
    let s := Nat.sqrt (k / 4)
    if 1 ≤ s && 4 * s * s == k then some (s - 1) else none
  else none

/-- Operational semantics of `PY86Op`. -/
def execPY86Op : PY86Op → Word → Word
  | .sat3Verify, w =>
      match unpairWord w with
      | some (T, α) =>
          let n := Nat.log2 T.length
          if T.length == 2 ^ n && isSat3Width n then [sat3Satisfies (n / 3) T α] else [false]
      | none => [false]
  | .col3Verify, w =>
      match unpairWord w with
      | some (A, c) =>
          let n := Nat.log2 A.length
          if A.length == 2 ^ n && decide (2 ≤ n) && (n % 2 == 0) then [col3Valid (n / 2) A c]
          else [false]
      | none => [false]
  | .indSetVerify, w =>
      match unpairWord w with
      | some (A, s) =>
          let n := Nat.log2 A.length
          if A.length == 2 ^ n && decide (4 ≤ n) && (n % 2 == 0) then [indSetValid (n / 2) A s]
          else [false]
      | none => [false]
  | .cvpEval, T => [cvpLang T]
  | .col3AddrGen, w =>
      match parseUnary w with | some (n, []) => encodeMultiSuccCircuit (col3AddrCircuit n) | _ => []
  | .col3ModeGen, w =>
      match parseUnary w with | some (n, []) => encodeMultiSuccCircuit (col3ModeCircuit n) | _ => []
  | .indSetAddrGen, w =>
      match parseUnary w with
      | some (n, []) => encodeMultiSuccCircuit (indSetAddrCircuit n) | _ => []
  | .indSetModeGen, w =>
      match parseUnary w with
      | some (n, []) => encodeMultiSuccCircuit (indSetModeCircuit n) | _ => []
  | .cookLevinGen M c k, x =>
      encodeSuccCircuit (cookLevinSuccinct3SAT M x (c * (x.length + 1) ^ k + 2))
  | .detCvpGen M c k, x =>
      encodeSuccCircuit (detTableauSuccinctCVP M x (c * (x.length + 1) ^ k + 2))
  | .nonEmptyEval, w => [w.any id]
  | .sat3ToCircSatGen, T => encodeSuccCircuit (sat3ToCircSat T)
  | .padWordGen, x => encodeSuccCircuit (padWordCircuit x)
  | .padZakGen, x => encodeSuccCircuit (constFalseCircuit (4 * (x.length + 1) ^ 2))
  | .extractDiagPrefix, T =>
      let k := Nat.log2 T.length
      if T.length == 2 ^ k && decide (2 ≤ k) then T.take (k - 2) else []
  | .isDiagPadLen, T =>
      let k := Nat.log2 T.length
      [T.length == 2 ^ k && decide (2 ≤ k)]
  | .extractZakZeros, T =>
      match parseZakPadLen T with | some n => List.replicate n false | none => []

/-- Explicit polynomial step costs for each operation in `PY86Op`. -/
def costPY86Op : PY86Op → Word → Nat
  | .sat3Verify, w => match unpairWord w with | some (T, _) => T.length + 1 | none => 1
  | .col3Verify, w => match unpairWord w with | some (A, _) => (A.length + 1) ^ 2 | none => 1
  | .indSetVerify, w => match unpairWord w with | some (A, _) => (A.length + 1) ^ 2 | none => 1
  | .cvpEval, w => (w.length + 1) ^ 2
  | .col3AddrGen, w => (w.length + 1) ^ 2
  | .col3ModeGen, w => (w.length + 1) ^ 2
  | .indSetAddrGen, w => (w.length + 1) ^ 2
  | .indSetModeGen, w => (w.length + 1) ^ 2
  | .cookLevinGen _ _ k, x => (x.length + 1) ^ (2 * k + 2)
  | .detCvpGen _ _ k, x => (x.length + 1) ^ (2 * k + 2)
  | .nonEmptyEval, w => w.length + 1
  | .sat3ToCircSatGen, w => (w.length + 1) ^ 2
  | .padWordGen, x => (x.length + 1) ^ 2
  | .padZakGen, x => (x.length + 1) ^ 2
  | .extractDiagPrefix, T => T.length + 1
  | .isDiagPadLen, T => T.length + 1
  | .extractZakZeros, T => T.length + 1

/-- Concrete countable Papadimitriou–Yannakakis polynomial-time clocked basis `py86Basis`. -/
def py86Basis : ClockedBasis where
  Op := PY86Op
  encodeOp := encodePY86Op
  decodeOp := decodePY86Op
  decodeOp_encodeOp := decodePY86Op_encodePY86Op
  execOp := execPY86Op
  costOp := costPY86Op

private theorem encodeMultiSuccCircuit_length_le {M : MultiSuccCircuit} (hM : M.WellFormed) :
    (encodeMultiSuccCircuit M).length ≤
      8 * (M.numInputs + M.size + M.outWires.length + 4) * (M.size + M.outWires.length + 4) := by
  have hsumG : ∀ (base : Nat) (gs : List SuccGate),
      gatesValidFrom M.numInputs base gs = true →
      ((gs.flatMap encodeGateNats).flatMap unary).length ≤
        gs.length * (2 * M.numInputs + 2 * (base + gs.length) + 8) := by
    intro base gs
    induction gs generalizing base with
    | nil => intro _; simp
    | cons g gs ih =>
        intro hv
        simp only [gatesValidFrom, Bool.and_eq_true] at hv
        have htail := ih (base + 1) hv.2
        have hg : ((encodeGateNats g).flatMap unary).length ≤
            2 * M.numInputs + 2 * (base + (gs.length + 1)) + 8 := by
          cases g with
          | const b => cases b <;> simp [encodeGateNats, unary]
          | input _ => simp only [SuccGate.valid, decide_eq_true_eq] at hv; simp [encodeGateNats, unary]; omega
          | not _ => simp only [SuccGate.valid, decide_eq_true_eq] at hv; simp [encodeGateNats, unary]; omega
          | and _ _ =>
              simp only [SuccGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
              simp [encodeGateNats, unary]; omega
          | or _ _ =>
              simp only [SuccGate.valid, Bool.and_eq_true, decide_eq_true_eq] at hv
              simp [encodeGateNats, unary]; omega
        have hglen : ((g :: gs).flatMap encodeGateNats).flatMap unary =
            (encodeGateNats g).flatMap unary ++ (gs.flatMap encodeGateNats).flatMap unary := by
          simp [List.flatMap_append]
        rw [hglen, List.length_append, List.length_cons, Nat.succ_mul]
        rw [show base + 1 + gs.length = base + (gs.length + 1) by omega] at htail
        omega
  have hflatLen : ∀ gs : List SuccGate, (gs.flatMap encodeGateNats).length = 3 * gs.length := by
    intro gs; induction gs with
    | nil => rfl
    | cons g gs ih =>
        cases g with
        | const b => cases b <;> simp [encodeGateNats, ih] <;> omega
        | input _ => simp [encodeGateNats, ih]; omega
        | not _ => simp [encodeGateNats, ih]; omega
        | and _ _ => simp [encodeGateNats, ih]; omega
        | or _ _ => simp [encodeGateNats, ih]; omega
  have houtSum : ∀ l : List Nat, (∀ w ∈ l, w < M.gates.length) →
      (l.flatMap unary).length ≤ l.length * (M.gates.length + 1) := by
    intro l; induction l with
    | nil => intro _; simp
    | cons a tl ih =>
        intro ha
        have h1 : a < M.gates.length := ha a (List.mem_cons_self ..)
        have h2 := ih fun w hw => ha w (List.mem_cons_of_mem _ hw)
        simp only [List.flatMap_cons, List.length_append, unary_length, List.length_cons,
          Nat.succ_mul]
        omega
  have h1 := houtSum M.outWires hM.2
  have h2 := hsumG 0 M.gates hM.1
  have hpLen : ∀ a b : Word, (pairWord a b).length = a.length + 1 + a.length + b.length := by
    intro a b; simp [pairWord, unary_length]; omega
  simp only [encodeMultiSuccCircuit, hpLen, encodeNatList, List.length_append, List.length_cons,
    List.flatMap_cons, unary_length, hflatLen, Nat.zero_add, MultiSuccCircuit.size] at h1 h2 ⊢
  nlinarith

private theorem isPolyTimeFn_opCall (op : PY86Op) (c k : Nat)
    (hcost : ∀ x : Word, costPY86Op op x + 2 ≤ c * (x.length + 1) ^ k)
    (hlen : ∀ x : Word, (execPY86Op op x).length ≤ c * (x.length + 1) ^ k) :
    IsPolyTimeFn py86Basis (execPY86Op op) := by
  refine ⟨.opCall op .idInput, c, k, fun x => ?_, hlen⟩
  have hge := hcost x
  obtain ⟨f2, htot⟩ : ∃ f2, c * (x.length + 1) ^ k = f2 + 2 :=
    ⟨c * (x.length + 1) ^ k - 2, by omega⟩
  change evalPY py86Basis (.opCall op .idInput) x (c * (x.length + 1) ^ k) = some (execPY86Op op x)
  rw [htot]
  simp only [evalPY, Bind.bind, Option.bind, py86Basis]
  have hle : costPY86Op op x ≤ f2 + 1 := by omega
  simp only [hle, ↓reduceIte]

/-- Expanded `sat3Lang` belongs to `InNP py86Basis`. -/
theorem sat3Lang_inNP : InNP py86Basis sat3Lang := by
  refine ⟨4, 1, .opCall .sat3Verify .idInput, fun T => ?_⟩
  have hrun (α : Word) :
      evalPY py86Basis (.opCall .sat3Verify .idInput) (pairWord T α) (4 * (T.length + 1) ^ 1) =
        some [let n := Nat.log2 T.length
              if T.length == 2 ^ n && isSat3Width n then sat3Satisfies (n / 3) T α else false] := by
    obtain ⟨f2, htot⟩ : ∃ f2, 4 * (T.length + 1) ^ 1 = f2 + 2 :=
      ⟨4 * T.length + 2, by simp; omega⟩
    rw [htot]
    simp only [evalPY, Bind.bind, Option.bind, py86Basis, costPY86Op, execPY86Op,
      unpairWord_pairWord, show T.length + 1 ≤ f2 + 1 by simp at htot; omega, ↓reduceIte]
    split_ifs <;> rfl
  set n := Nat.log2 T.length
  by_cases hG : (T.length == 2 ^ n && isSat3Width n) = true
  · have hTlen : T.length = 2 ^ n := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hG; exact hG.1
    have hW : 3 ≤ n ∧ n % 3 = 0 := by
      simp only [Bool.and_eq_true, isSat3Width, decide_eq_true_eq, beq_iff_eq] at hG; exact hG.2
    have hpow : 2 ^ (n / 3 - 1) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    constructor
    · intro hsat
      unfold sat3Lang at hsat; simp only [show Nat.log2 T.length = n from rfl, hG, ↓reduceIte,
        List.any_eq_true] at hsat
      rcases hsat with ⟨α, hmem, hval⟩
      have hlen := (mem_wordsOfLen_iff _ _).mp hmem
      refine ⟨α, by simp only [Nat.pow_one]; omega, ?_⟩
      rw [hrun α]; simp only [show Nat.log2 T.length = n from rfl, hG, ↓reduceIte, hval]
    · rintro ⟨α, _, hev⟩
      rw [hrun α] at hev
      simp only [show Nat.log2 T.length = n from rfl, hG, ↓reduceIte, Option.some.injEq,
        List.cons.injEq, and_true] at hev
      let α' : Word := (List.range (2 ^ (n / 3 - 1))).map fun v => α.getD v false
      have hlen' : α'.length = 2 ^ (n / 3 - 1) := by simp [α']
      have hsat' : sat3Satisfies (n / 3) T α' = true := by
        simp only [sat3Satisfies, List.all_eq_true, List.mem_range] at hev ⊢
        intro idx hidx
        have hi := hev idx hidx
        cases hact : T.getD idx false with
        | false => rfl
        | true =>
            simp only [hact, ↓reduceIte] at hi ⊢
            obtain ⟨h0, h1, h2, _⟩ := encodeClauseTriple_decode (w := n / 3) hidx
            have hlit (l : Nat) (hl : l < 2 ^ (n / 3)) : evalLitWord α' l = evalLitWord α l := by
              unfold evalLitWord evalLitIdx
              have hvl : l / 2 < 2 ^ (n / 3 - 1) := by
                have hp : 2 ^ (n / 3) = 2 ^ (n / 3 - 1) * 2 := by
                  rw [← Nat.pow_succ, show (n / 3 - 1).succ = n / 3 by omega]
                omega
              have hget : α'.getD (l / 2) false = α.getD (l / 2) false := by
                simp [α', List.getD_eq_getElem?_getD, hvl]
              dsimp only; rw [hget]
            unfold decodeClauseTriple at hi ⊢; dsimp only at hi ⊢
            rw [hlit _ h0, hlit _ h1, hlit _ h2]; exact hi
      unfold sat3Lang
      simp only [show Nat.log2 T.length = n from rfl, hG, ↓reduceIte, List.any_eq_true]
      exact ⟨α', (mem_wordsOfLen_iff _ _).mpr hlen', hsat'⟩
  · have hGf : (T.length == 2 ^ n && isSat3Width n) = false := Bool.eq_false_iff.mpr hG
    have hsat : sat3Lang T = false := by
      unfold sat3Lang; simp [show Nat.log2 T.length = n from rfl, hGf]
    rw [hsat]; simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro α _; rw [hrun α]
    simp [show Nat.log2 T.length = n from rfl, hGf]

/-- Expanded `col3Lang` belongs to `InNP py86Basis`. -/
theorem col3Lang_inNP : InNP py86Basis col3Lang := by
  refine ⟨4, 2, .opCall .col3Verify .idInput, fun A => ?_⟩
  have hrun (c : Word) :
      evalPY py86Basis (.opCall .col3Verify .idInput) (pairWord A c) (4 * (A.length + 1) ^ 2) =
        some [let n := Nat.log2 A.length
              if A.length == 2 ^ n && decide (2 ≤ n) && (n % 2 == 0) then col3Valid (n / 2) A c
              else false] := by
    have hpos : 1 ≤ (A.length + 1) ^ 2 := Nat.one_le_pow 2 (A.length + 1) (Nat.succ_pos _)
    obtain ⟨f2, htot⟩ : ∃ f2, 4 * (A.length + 1) ^ 2 = f2 + 2 :=
      ⟨4 * (A.length + 1) ^ 2 - 2, by omega⟩
    rw [htot]
    simp only [evalPY, Bind.bind, Option.bind, py86Basis, costPY86Op, execPY86Op,
      unpairWord_pairWord, show (A.length + 1) ^ 2 ≤ f2 + 1 by omega, ↓reduceIte]
    split_ifs <;> rfl
  set n := Nat.log2 A.length
  by_cases hG : (A.length == 2 ^ n && decide (2 ≤ n) && (n % 2 == 0)) = true
  · have hAlen : A.length = 2 ^ n := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hG; exact hG.1.1
    have hpow : 2 ^ (n / 2) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    constructor
    · intro hcol
      unfold col3Lang at hcol; simp only [show Nat.log2 A.length = n from rfl, hG, ↓reduceIte,
        List.any_eq_true] at hcol
      rcases hcol with ⟨c, hmem, hval⟩
      have hlen := (mem_wordsOfLen_iff _ _).mp hmem
      refine ⟨c, by nlinarith, ?_⟩
      rw [hrun c]; simp only [show Nat.log2 A.length = n from rfl, hG, ↓reduceIte, hval]
    · rintro ⟨c, _, hev⟩
      rw [hrun c] at hev
      simp only [show Nat.log2 A.length = n from rfl, hG, ↓reduceIte, Option.some.injEq,
        List.cons.injEq, and_true] at hev
      let c' : Word := (List.range (2 * 2 ^ (n / 2))).map fun i => c.getD i false
      have hlen' : c'.length = 2 * 2 ^ (n / 2) := by simp [c']
      have hcol' (u : Nat) (hu : u < 2 ^ (n / 2)) : col3Color c' u = col3Color c u := by
        unfold col3Color
        have h0 : c'.getD (2 * u) false = c.getD (2 * u) false := by
          simp [c', List.getD_eq_getElem?_getD, show 2 * u < 2 * 2 ^ (n / 2) by omega]
        have h1 : c'.getD (2 * u + 1) false = c.getD (2 * u + 1) false := by
          simp [c', List.getD_eq_getElem?_getD, show 2 * u + 1 < 2 * 2 ^ (n / 2) by omega]
        rw [h0, h1]
      have hval' : col3Valid (n / 2) A c' = true := by
        simp only [col3Valid, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hev ⊢
        refine ⟨fun u hu => by rw [hcol' u hu]; exact hev.1 u hu, fun u hu v hv => ?_⟩
        rw [hcol' u hu, hcol' v hv]; exact hev.2 u hu v hv
      unfold col3Lang
      simp only [show Nat.log2 A.length = n from rfl, hG, ↓reduceIte, List.any_eq_true]
      exact ⟨c', (mem_wordsOfLen_iff _ _).mpr hlen', hval'⟩
  · have hGf : (A.length == 2 ^ n && decide (2 ≤ n) && (n % 2 == 0)) = false :=
      Bool.eq_false_iff.mpr hG
    have hcol : col3Lang A = false := by
      unfold col3Lang; simp [show Nat.log2 A.length = n from rfl, hGf]
    rw [hcol]; simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro c _; rw [hrun c]
    simp [show Nat.log2 A.length = n from rfl, hGf]

/-- Expanded `indSetLang` belongs to `InNP py86Basis`. -/
theorem indSetLang_inNP : InNP py86Basis indSetLang := by
  refine ⟨4, 2, .opCall .indSetVerify .idInput, fun A => ?_⟩
  have hrun (s : Word) :
      evalPY py86Basis (.opCall .indSetVerify .idInput) (pairWord A s) (4 * (A.length + 1) ^ 2) =
        some [let n := Nat.log2 A.length
              if A.length == 2 ^ n && decide (4 ≤ n) && (n % 2 == 0) then indSetValid (n / 2) A s
              else false] := by
    have hpos : 1 ≤ (A.length + 1) ^ 2 := Nat.one_le_pow 2 (A.length + 1) (Nat.succ_pos _)
    obtain ⟨f2, htot⟩ : ∃ f2, 4 * (A.length + 1) ^ 2 = f2 + 2 :=
      ⟨4 * (A.length + 1) ^ 2 - 2, by omega⟩
    rw [htot]
    simp only [evalPY, Bind.bind, Option.bind, py86Basis, costPY86Op, execPY86Op,
      unpairWord_pairWord, show (A.length + 1) ^ 2 ≤ f2 + 1 by omega, ↓reduceIte]
    split_ifs <;> rfl
  set n := Nat.log2 A.length
  by_cases hG : (A.length == 2 ^ n && decide (4 ≤ n) && (n % 2 == 0)) = true
  · have hAlen : A.length = 2 ^ n := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hG; exact hG.1.1
    have hpow : 2 ^ (n / 2) ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
    constructor
    · intro his
      unfold indSetLang at his; simp only [show Nat.log2 A.length = n from rfl, hG, ↓reduceIte,
        List.any_eq_true] at his
      rcases his with ⟨s, hmem, hval⟩
      have hlen := (mem_wordsOfLen_iff _ _).mp hmem
      refine ⟨s, by nlinarith, ?_⟩
      rw [hrun s]; simp only [show Nat.log2 A.length = n from rfl, hG, ↓reduceIte, hval]
    · rintro ⟨s, _, hev⟩
      rw [hrun s] at hev
      simp only [show Nat.log2 A.length = n from rfl, hG, ↓reduceIte, Option.some.injEq,
        List.cons.injEq, and_true] at hev
      let s' : Word := (List.range (2 ^ (n / 2))).map fun u => s.getD u false
      have hlen' : s'.length = 2 ^ (n / 2) := by simp [s']
      have hget' (u : Nat) (hu : u < 2 ^ (n / 2)) : s'.getD u false = s.getD u false := by
        simp [s', List.getD_eq_getElem?_getD, hu]
      have hcnt : (List.range (2 ^ (n / 2))).countP (fun u => s'.getD u false) =
          (List.range (2 ^ (n / 2))).countP (fun u => s.getD u false) := by
        apply List.countP_congr; intro u hu; rw [List.mem_range] at hu; rw [hget' u hu]
      have hval' : indSetValid (n / 2) A s' = true := by
        simp only [indSetValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          List.mem_range] at hev ⊢
        refine ⟨by rw [hcnt]; exact hev.1, fun u hu => ?_⟩
        rw [hget' u hu]
        have hu' := hev.2 u hu
        split_ifs with hsu
        · simp only [hsu, ↓reduceIte, List.all_eq_true, List.mem_range] at hu' ⊢
          intro v hv; rw [hget' v hv]; exact hu' v hv
        · rfl
      unfold indSetLang
      simp only [show Nat.log2 A.length = n from rfl, hG, ↓reduceIte, List.any_eq_true]
      exact ⟨s', (mem_wordsOfLen_iff _ _).mpr hlen', hval'⟩
  · have hGf : (A.length == 2 ^ n && decide (4 ≤ n) && (n % 2 == 0)) = false :=
      Bool.eq_false_iff.mpr hG
    have his : indSetLang A = false := by
      unfold indSetLang; simp [show Nat.log2 A.length = n from rfl, hGf]
    rw [his]; simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro s _; rw [hrun s]
    simp [show Nat.log2 A.length = n from rfl, hGf]

/-- Expanded `cvpLang` belongs to `InP py86Basis`. -/
theorem cvpLang_inP : InP py86Basis cvpLang := by
  refine ⟨4, 2, .opCall .cvpEval .idInput, fun T => ?_⟩
  have hpos : 1 ≤ (T.length + 1) ^ 2 := Nat.one_le_pow 2 (T.length + 1) (Nat.succ_pos _)
  obtain ⟨f2, htot⟩ : ∃ f2, 4 * (T.length + 1) ^ 2 = f2 + 2 :=
    ⟨4 * (T.length + 1) ^ 2 - 2, by omega⟩
  change evalPY py86Basis (.opCall .cvpEval .idInput) T (4 * (T.length + 1) ^ 2) = some [cvpLang T]
  rw [htot]
  simp only [evalPY, Bind.bind, Option.bind, py86Basis, costPY86Op, execPY86Op,
    show (T.length + 1) ^ 2 ≤ f2 + 1 by omega, ↓reduceIte]

private theorem parseUnary_nil_len {w : Word} {n : Nat} (h : parseUnary w = some (n, [])) :
    n + 1 = w.length := by
  have hlen : ∀ (xs : Word) (m : Nat), parseUnary xs = some (m, []) → m + 1 = xs.length := by
    intro xs; induction xs with
    | nil => intro m h; simp [parseUnary] at h
    | cons b tl ih =>
        intro m h; cases b
        · simp [parseUnary] at h; rcases h with ⟨rfl, rfl⟩; rfl
        · simp only [parseUnary] at h
          cases hp : parseUnary tl with
          | none => simp [hp] at h
          | some r =>
              rcases r with ⟨m', tl'⟩
              simp only [hp, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have := ih m' hp; simp; omega
  exact hlen w n h

private theorem compileList_outLen : ∀ (es : List BExpr) (b : CBuilder),
    (BExpr.compileList b es).2.length = es.length
  | [], _ => rfl
  | e :: es, b => by
      simp only [BExpr.compileList, List.length_cons, compileList_outLen es (e.compile b).1]

private theorem mkMultiBExpr_outLen (N : Nat) (es : List BExpr) :
    (mkMultiBExpr N es).outWires.length = es.length :=
  compileList_outLen es _

private theorem col3ModeCircuit_outLen (n : Nat) : (col3ModeCircuit n).outWires.length = 2 := by
  unfold col3ModeCircuit; split_ifs
  · exact mkMultiBExpr_outLen _ _
  · rfl

private theorem indSetModeCircuit_outLen (n : Nat) : (indSetModeCircuit n).outWires.length = 2 := by
  unfold indSetModeCircuit; split_ifs
  · exact mkMultiBExpr_outLen _ _
  · rfl

/-- Uniform projection reduction `IsProjectionRed py86Basis sat3Lang col3Lang`. -/
def py86_sat3_proj_col3 : IsProjectionRed py86Basis sat3Lang col3Lang where
  addrOf := col3AddrCircuit
  modeOf := col3ModeCircuit
  addr_wf := fun n => (col3_circuits_spec n).1
  mode_wf := fun n => (col3_circuits_spec n).2.1
  in_eq := fun n => (col3_circuits_spec n).2.2.1
  addr_out := fun n => (col3_circuits_spec n).2.2.2.1
  addr_poly := isPolyTimeFn_opCall .col3AddrGen 4000000 4
    (fun w => by
      have h1 : (w.length + 1) ^ 2 ≤ (w.length + 1) ^ 4 :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
      have hpos : 1 ≤ (w.length + 1) ^ 4 := Nat.one_le_pow 4 (w.length + 1) (Nat.succ_pos _)
      dsimp only [costPY86Op]; nlinarith)
    (fun w => by
      dsimp only [execPY86Op]
      rcases hp : parseUnary w with _ | ⟨n, _ | _⟩
      · exact Nat.zero_le _
      · have hlen_w : n + 1 = w.length := parseUnary_nil_len hp
        have hspec := col3_circuits_spec n
        have hle := encodeMultiSuccCircuit_length_le hspec.1
        have hsz : (col3AddrCircuit n).size ≤ 500 * (n + 1) ^ 2 := by
          have := hspec.2.2.2.2.1; omega
        have hni : (col3AddrCircuit n).numInputs ≤ 4 * (n + 1) ^ 2 := hspec.2.2.2.2.2.1
        have hout : (col3AddrCircuit n).outWires.length = n := hspec.2.2.2.1
        have hN : n + 1 ≤ w.length + 1 := by omega
        have hsq : (n + 1) ^ 2 ≤ (w.length + 1) ^ 2 := Nat.pow_le_pow_left hN 2
        have hpos : 1 ≤ (w.length + 1) ^ 2 := Nat.one_le_pow 2 (w.length + 1) (Nat.succ_pos _)
        have h1 : (col3AddrCircuit n).numInputs + (col3AddrCircuit n).size +
            (col3AddrCircuit n).outWires.length + 4 ≤ 510 * (w.length + 1) ^ 2 := by
          have : n ≤ (n + 1) ^ 2 := by nlinarith
          nlinarith
        have h2 : (col3AddrCircuit n).size + (col3AddrCircuit n).outWires.length + 4 ≤
            510 * (w.length + 1) ^ 2 := by
          have : n ≤ (n + 1) ^ 2 := by nlinarith
          nlinarith
        have hmul := Nat.mul_le_mul h1 h2
        have hpow4 : (w.length + 1) ^ 2 * (w.length + 1) ^ 2 = (w.length + 1) ^ 4 := by
          rw [← Nat.pow_add]
        nlinarith
      · exact Nat.zero_le _)
  mode_poly := isPolyTimeFn_opCall .col3ModeGen 4000000 4
    (fun w => by
      have h1 : (w.length + 1) ^ 2 ≤ (w.length + 1) ^ 4 :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
      have hpos : 1 ≤ (w.length + 1) ^ 4 := Nat.one_le_pow 4 (w.length + 1) (Nat.succ_pos _)
      dsimp only [costPY86Op]; nlinarith)
    (fun w => by
      dsimp only [execPY86Op]
      rcases hp : parseUnary w with _ | ⟨n, _ | _⟩
      · exact Nat.zero_le _
      · have hlen_w : n + 1 = w.length := parseUnary_nil_len hp
        have hspec := col3_circuits_spec n
        have hle := encodeMultiSuccCircuit_length_le hspec.2.1
        have hsz : (col3ModeCircuit n).size ≤ 500 * (n + 1) ^ 2 := by
          have := hspec.2.2.2.2.1; omega
        have hni : (col3ModeCircuit n).numInputs ≤ 4 * (n + 1) ^ 2 := by
          rw [← hspec.2.2.1]; exact hspec.2.2.2.2.2.1
        have hout : (col3ModeCircuit n).outWires.length = 2 := col3ModeCircuit_outLen n
        have hN : n + 1 ≤ w.length + 1 := by omega
        have hsq : (n + 1) ^ 2 ≤ (w.length + 1) ^ 2 := Nat.pow_le_pow_left hN 2
        have hpos : 1 ≤ (w.length + 1) ^ 2 := Nat.one_le_pow 2 (w.length + 1) (Nat.succ_pos _)
        have h1 : (col3ModeCircuit n).numInputs + (col3ModeCircuit n).size +
            (col3ModeCircuit n).outWires.length + 4 ≤ 510 * (w.length + 1) ^ 2 := by
          nlinarith
        have h2 : (col3ModeCircuit n).size + (col3ModeCircuit n).outWires.length + 4 ≤
            510 * (w.length + 1) ^ 2 := by
          nlinarith
        have hmul := Nat.mul_le_mul h1 h2
        have hpow4 : (w.length + 1) ^ 2 * (w.length + 1) ^ 2 = (w.length + 1) ^ 4 := by
          rw [← Nat.pow_add]
        nlinarith
      · exact Nat.zero_le _)
  size_bound := ⟨500, 2, fun n => (col3_circuits_spec n).2.2.2.2.1⟩
  arity_bound := ⟨4, 2, fun n => (col3_circuits_spec n).2.2.2.2.2.1⟩
  correct := fun n x hx => (col3_circuits_spec n).2.2.2.2.2.2 x hx

/-- Uniform projection reduction `IsProjectionRed py86Basis sat3Lang indSetLang`. -/
def py86_sat3_proj_indset : IsProjectionRed py86Basis sat3Lang indSetLang where
  addrOf := indSetAddrCircuit
  modeOf := indSetModeCircuit
  addr_wf := fun n => (indSet_circuits_spec n).1
  mode_wf := fun n => (indSet_circuits_spec n).2.1
  in_eq := fun n => (indSet_circuits_spec n).2.2.1
  addr_out := fun n => (indSet_circuits_spec n).2.2.2.1
  addr_poly := isPolyTimeFn_opCall .indSetAddrGen 4000000 4
    (fun w => by
      have h1 : (w.length + 1) ^ 2 ≤ (w.length + 1) ^ 4 :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
      have hpos : 1 ≤ (w.length + 1) ^ 4 := Nat.one_le_pow 4 (w.length + 1) (Nat.succ_pos _)
      dsimp only [costPY86Op]; nlinarith)
    (fun w => by
      dsimp only [execPY86Op]
      rcases hp : parseUnary w with _ | ⟨n, _ | _⟩
      · exact Nat.zero_le _
      · have hlen_w : n + 1 = w.length := parseUnary_nil_len hp
        have hspec := indSet_circuits_spec n
        have hle := encodeMultiSuccCircuit_length_le hspec.1
        have hsz : (indSetAddrCircuit n).size ≤ 300 * (n + 1) ^ 2 := by
          have := hspec.2.2.2.2.1; omega
        have hni : (indSetAddrCircuit n).numInputs ≤ 4 * (n + 1) ^ 2 := hspec.2.2.2.2.2.1
        have hout : (indSetAddrCircuit n).outWires.length = n := hspec.2.2.2.1
        have hN : n + 1 ≤ w.length + 1 := by omega
        have hsq : (n + 1) ^ 2 ≤ (w.length + 1) ^ 2 := Nat.pow_le_pow_left hN 2
        have hpos : 1 ≤ (w.length + 1) ^ 2 := Nat.one_le_pow 2 (w.length + 1) (Nat.succ_pos _)
        have h1 : (indSetAddrCircuit n).numInputs + (indSetAddrCircuit n).size +
            (indSetAddrCircuit n).outWires.length + 4 ≤ 310 * (w.length + 1) ^ 2 := by
          have : n ≤ (n + 1) ^ 2 := by nlinarith
          nlinarith
        have h2 : (indSetAddrCircuit n).size + (indSetAddrCircuit n).outWires.length + 4 ≤
            310 * (w.length + 1) ^ 2 := by
          have : n ≤ (n + 1) ^ 2 := by nlinarith
          nlinarith
        have hmul := Nat.mul_le_mul h1 h2
        have hpow4 : (w.length + 1) ^ 2 * (w.length + 1) ^ 2 = (w.length + 1) ^ 4 := by
          rw [← Nat.pow_add]
        nlinarith
      · exact Nat.zero_le _)
  mode_poly := isPolyTimeFn_opCall .indSetModeGen 4000000 4
    (fun w => by
      have h1 : (w.length + 1) ^ 2 ≤ (w.length + 1) ^ 4 :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
      have hpos : 1 ≤ (w.length + 1) ^ 4 := Nat.one_le_pow 4 (w.length + 1) (Nat.succ_pos _)
      dsimp only [costPY86Op]; nlinarith)
    (fun w => by
      dsimp only [execPY86Op]
      rcases hp : parseUnary w with _ | ⟨n, _ | _⟩
      · exact Nat.zero_le _
      · have hlen_w : n + 1 = w.length := parseUnary_nil_len hp
        have hspec := indSet_circuits_spec n
        have hle := encodeMultiSuccCircuit_length_le hspec.2.1
        have hsz : (indSetModeCircuit n).size ≤ 300 * (n + 1) ^ 2 := by
          have := hspec.2.2.2.2.1; omega
        have hni : (indSetModeCircuit n).numInputs ≤ 4 * (n + 1) ^ 2 := by
          rw [← hspec.2.2.1]; exact hspec.2.2.2.2.2.1
        have hout : (indSetModeCircuit n).outWires.length = 2 := indSetModeCircuit_outLen n
        have hN : n + 1 ≤ w.length + 1 := by omega
        have hsq : (n + 1) ^ 2 ≤ (w.length + 1) ^ 2 := Nat.pow_le_pow_left hN 2
        have hpos : 1 ≤ (w.length + 1) ^ 2 := Nat.one_le_pow 2 (w.length + 1) (Nat.succ_pos _)
        have h1 : (indSetModeCircuit n).numInputs + (indSetModeCircuit n).size +
            (indSetModeCircuit n).outWires.length + 4 ≤ 310 * (w.length + 1) ^ 2 := by
          nlinarith
        have h2 : (indSetModeCircuit n).size + (indSetModeCircuit n).outWires.length + 4 ≤
            310 * (w.length + 1) ^ 2 := by
          nlinarith
        have hmul := Nat.mul_le_mul h1 h2
        have hpow4 : (w.length + 1) ^ 2 * (w.length + 1) ^ 2 = (w.length + 1) ^ 4 := by
          rw [← Nat.pow_add]
        nlinarith
      · exact Nat.zero_le _)
  size_bound := ⟨300, 2, fun n => (indSet_circuits_spec n).2.2.2.2.1⟩
  arity_bound := ⟨4, 2, fun n => (indSet_circuits_spec n).2.2.2.2.2.1⟩
  correct := fun n x hx => (indSet_circuits_spec n).2.2.2.2.2.2 x hx

/-- **Flagship Theorem 1 (`py86_succinct_3sat_nexp_complete`):**
`Succinct3SAT` belongs to `InNEXP py86Basis` and is `InNEXP_TM`-hard under polynomial-time
many-one reductions (`PolyManyOneRed py86Basis`). -/
theorem py86_succinct_3sat_nexp_complete :
    InNEXP py86Basis Succinct3SAT ∧
    ∀ L : Lang, InNEXP_TM L → PolyManyOneRed py86Basis L Succinct3SAT := by
  refine ⟨py86_succinct_np_in_nexp sat3Lang_inNP, fun L hL => ?_⟩
  rcases hL with ⟨M, c, k, hM⟩
  set K0 := 4 * k + 4
  set S0 := clSizeConst M * (c + 4) ^ 2 + 6 * (clTagBits M + c + 4) + 20
  set C0 := (4 * S0 + 20) * (S0 + 2) + 4
  refine ⟨execPY86Op (.cookLevinGen M c k), isPolyTimeFn_opCall (.cookLevinGen M c k) C0 K0
    (fun x => ?_) (fun x => ?_), fun x => ?_⟩
  · set N := x.length + 1
    have hN : 1 ≤ N := Nat.succ_pos _
    have hpow : N ^ (2 * k + 2) ≤ N ^ K0 := Nat.pow_le_pow_right hN (by dsimp only [K0]; omega)
    have hpos : 1 ≤ N ^ K0 := Nat.one_le_pow K0 N hN
    have hC0 : 4 ≤ C0 := by dsimp only [C0]; omega
    change N ^ (2 * k + 2) + 2 ≤ C0 * N ^ K0; nlinarith
  · set N := x.length + 1
    set m := c * N ^ k + 2
    set C := cookLevinSuccinct3SAT M x m
    obtain ⟨hwf, hni, hsz⟩ := cookLevinSuccinct3SAT_wf_size M x m
    have hlen := encodeSuccCircuit_length_le hwf
    have hN : 1 ≤ N := Nat.succ_pos _
    have hNk : 1 ≤ N ^ k := Nat.one_le_pow k N hN
    have hNle : N ≤ N ^ (k + 1) := by
      calc N = N ^ 1 := (Nat.pow_one N).symm
        _ ≤ N ^ (k + 1) := Nat.pow_le_pow_right hN (by omega)
    have hNkle : N ^ k ≤ N ^ (k + 1) := Nat.pow_le_pow_right hN (Nat.le_succ k)
    have hm_le : m + x.length + 1 ≤ (c + 4) * N ^ (k + 1) := by
      have hxN : x.length + 1 = N := rfl
      have hcm : c * N ^ k ≤ c * N ^ (k + 1) := Nat.mul_le_mul_left c hNkle
      have hmDef : m = c * N ^ k + 2 := rfl
      nlinarith
    have hsq : (m + x.length + 1) ^ 2 ≤ (c + 4) ^ 2 * N ^ (2 * k + 2) := by
      calc (m + x.length + 1) ^ 2 ≤ ((c + 4) * N ^ (k + 1)) ^ 2 := Nat.pow_le_pow_left hm_le 2
        _ = (c + 4) ^ 2 * (N ^ (k + 1)) ^ 2 := Nat.mul_pow _ _ 2
        _ = (c + 4) ^ 2 * N ^ (2 * k + 2) := by rw [← Nat.pow_mul, show (k + 1) * 2 = 2 * k + 2 by omega]
    have hN2 : 1 ≤ N ^ (2 * k + 2) := Nat.one_le_pow (2 * k + 2) N hN
    have hCsz : C.size ≤ S0 * N ^ (2 * k + 2) := by
      have h1 : C.size ≤ clSizeConst M * ((c + 4) ^ 2 * N ^ (2 * k + 2)) :=
        Nat.le_trans hsz (Nat.mul_le_mul_left _ hsq)
      rw [← Nat.mul_assoc] at h1
      have h2 : clSizeConst M * (c + 4) ^ 2 ≤ S0 := by dsimp only [S0]; omega
      have h3 := Nat.mul_le_mul_right (N ^ (2 * k + 2)) h2
      linarith
    have hCni : C.numInputs ≤ S0 * N ^ (2 * k + 2) := by
      rw [hni]; unfold clLitWidth
      have hNk2 : N ^ k ≤ N ^ (2 * k + 2) := Nat.pow_le_pow_right hN (by omega)
      have h1 : 3 * (clTagBits M + 1 + m + m) ≤ (6 * (clTagBits M + c + 4)) * N ^ (2 * k + 2) := by
        have hmDef : m = c * N ^ k + 2 := rfl
        have hcm : c * N ^ k ≤ c * N ^ (2 * k + 2) := Nat.mul_le_mul_left c hNk2
        nlinarith
      have h2 : 6 * (clTagBits M + c + 4) ≤ S0 := by dsimp only [S0]; omega
      exact Nat.le_trans h1 (Nat.mul_le_mul_right _ h2)
    have hf1 : 2 * C.numInputs + 2 * C.size + 12 ≤ (4 * S0 + 20) * N ^ (2 * k + 2) := by nlinarith
    have hf2 : C.size + 1 ≤ (S0 + 2) * N ^ (2 * k + 2) := by nlinarith
    have hmul := Nat.mul_le_mul hf1 hf2
    have hpow4 : N ^ (2 * k + 2) * N ^ (2 * k + 2) = N ^ K0 := by
      rw [← Nat.pow_add]; congr 1; dsimp only [K0]; omega
    change (encodeSuccCircuit C).length ≤ C0 * N ^ K0
    calc (encodeSuccCircuit C).length
        ≤ (2 * C.numInputs + 2 * C.size + 12) * (C.size + 1) := hlen
      _ ≤ ((4 * S0 + 20) * N ^ (2 * k + 2)) * ((S0 + 2) * N ^ (2 * k + 2)) := hmul
      _ = ((4 * S0 + 20) * (S0 + 2)) * N ^ K0 := by rw [← hpow4]; ring
      _ ≤ C0 * N ^ K0 := Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
  · set m := c * (x.length + 1) ^ k + 2
    set C := cookLevinSuccinct3SAT M x m
    have hwf : C.WellFormed := (cookLevinSuccinct3SAT_wf_size M x m).1
    apply Bool.eq_iff_iff.mpr
    rw [hM x]
    change M.acceptsIn x (2 ^ m - 1) ↔ SuccinctLang sat3Lang (encodeSuccCircuit C) = true
    unfold SuccinctLang
    rw [decodeSuccCircuit_encodeSuccCircuit]; dsimp only
    rw [(SuccCircuit.wellFormedBool_iff C).mpr hwf, Bool.true_and]
    exact (cookLevinSuccinct3SAT_iff M x m).symm

/-- **Flagship Theorem 2 (`py86_succinct_3col_nexp_complete`, Papadimitriou–Yannakakis 1986):**
`Succinct3Colorability` belongs to `InNEXP py86Basis` and is `InNEXP_TM`-hard via the uniform
projection reduction `py86_sat3_proj_col3` lifted by `py86_projection_red_lifts_to_succinct`. -/
theorem py86_succinct_3col_nexp_complete :
    InNEXP py86Basis Succinct3Colorability ∧
    ∀ L : Lang, InNEXP_TM L → PolyManyOneRed py86Basis L Succinct3Colorability :=
  ⟨py86_succinct_np_in_nexp col3Lang_inNP, fun L hL =>
    polyManyOneRed_trans (py86_succinct_3sat_nexp_complete.2 L hL)
      (py86_projection_red_lifts_to_succinct py86_sat3_proj_col3)⟩

/-- **Flagship Theorem 3 (`py86_succinct_indset_nexp_complete`, Papadimitriou–Yannakakis 1986):**
`SuccinctIndependentSet` belongs to `InNEXP py86Basis` and is `InNEXP_TM`-hard via the uniform
projection reduction `py86_sat3_proj_indset` lifted by `py86_projection_red_lifts_to_succinct`. -/
theorem py86_succinct_indset_nexp_complete :
    InNEXP py86Basis SuccinctIndependentSet ∧
    ∀ L : Lang, InNEXP_TM L → PolyManyOneRed py86Basis L SuccinctIndependentSet :=
  ⟨py86_succinct_np_in_nexp indSetLang_inNP, fun L hL =>
    polyManyOneRed_trans (py86_succinct_3sat_nexp_complete.2 L hL)
      (py86_projection_red_lifts_to_succinct py86_sat3_proj_indset)⟩

/-- **Flagship Theorem 4 (`py86_succinct_cvp_exp_complete`, Galperin–Wigderson 1983 / PY 1986):**
`SuccinctCVP` belongs to `InEXP py86Basis` and is `InEXP_TM`-hard under polynomial-time
many-one reductions (`PolyManyOneRed py86Basis`). -/
theorem py86_succinct_cvp_exp_complete :
    InEXP py86Basis SuccinctCVP ∧
    ∀ L : Lang, InEXP_TM L → PolyManyOneRed py86Basis L SuccinctCVP := by
  refine ⟨py86_succinct_p_in_exp cvpLang_inP, fun L hL => ?_⟩
  rcases hL with ⟨M, c, k, _, hM⟩
  set K0 := 4 * k + 4
  set S0 := detCvpSizeConst M * (c + 4) ^ 2 + 4 * (cvpSlotBits M + c + 4) + 20
  set C0 := (4 * S0 + 20) * (S0 + 2) + 4
  refine ⟨execPY86Op (.detCvpGen M c k), isPolyTimeFn_opCall (.detCvpGen M c k) C0 K0
    (fun x => ?_) (fun x => ?_), fun x => ?_⟩
  · set N := x.length + 1
    have hN : 1 ≤ N := Nat.succ_pos _
    have hpow : N ^ (2 * k + 2) ≤ N ^ K0 := Nat.pow_le_pow_right hN (by dsimp only [K0]; omega)
    have hpos : 1 ≤ N ^ K0 := Nat.one_le_pow K0 N hN
    have hC0 : 4 ≤ C0 := by dsimp only [C0]; omega
    change N ^ (2 * k + 2) + 2 ≤ C0 * N ^ K0; nlinarith
  · set N := x.length + 1
    set m := c * N ^ k + 2
    set C := detTableauSuccinctCVP M x m
    obtain ⟨hwf, hni, hsz⟩ := detTableauSuccinctCVP_wf_size M x m
    have hlen := encodeSuccCircuit_length_le hwf
    have hN : 1 ≤ N := Nat.succ_pos _
    have hNk : 1 ≤ N ^ k := Nat.one_le_pow k N hN
    have hNle : N ≤ N ^ (k + 1) := by
      calc N = N ^ 1 := (Nat.pow_one N).symm
        _ ≤ N ^ (k + 1) := Nat.pow_le_pow_right hN (by omega)
    have hNkle : N ^ k ≤ N ^ (k + 1) := Nat.pow_le_pow_right hN (Nat.le_succ k)
    have hm_le : m + x.length + 1 ≤ (c + 4) * N ^ (k + 1) := by
      have hxN : x.length + 1 = N := rfl
      have hcm : c * N ^ k ≤ c * N ^ (k + 1) := Nat.mul_le_mul_left c hNkle
      have hmDef : m = c * N ^ k + 2 := rfl
      nlinarith
    have hsq : (m + x.length + 1) ^ 2 ≤ (c + 4) ^ 2 * N ^ (2 * k + 2) := by
      calc (m + x.length + 1) ^ 2 ≤ ((c + 4) * N ^ (k + 1)) ^ 2 := Nat.pow_le_pow_left hm_le 2
        _ = (c + 4) ^ 2 * (N ^ (k + 1)) ^ 2 := Nat.mul_pow _ _ 2
        _ = (c + 4) ^ 2 * N ^ (2 * k + 2) := by rw [← Nat.pow_mul, show (k + 1) * 2 = 2 * k + 2 by omega]
    have hN2 : 1 ≤ N ^ (2 * k + 2) := Nat.one_le_pow (2 * k + 2) N hN
    have hCsz : C.size ≤ S0 * N ^ (2 * k + 2) := by
      have h1 : C.size ≤ detCvpSizeConst M * ((c + 4) ^ 2 * N ^ (2 * k + 2)) :=
        Nat.le_trans hsz (Nat.mul_le_mul_left _ hsq)
      rw [← Nat.mul_assoc] at h1
      have h2 : detCvpSizeConst M * (c + 4) ^ 2 ≤ S0 := by dsimp only [S0]; omega
      have h3 := Nat.mul_le_mul_right (N ^ (2 * k + 2)) h2
      linarith
    have hCni : C.numInputs ≤ S0 * N ^ (2 * k + 2) := by
      rw [hni]; unfold detCvpInputs detCvpK
      have hNk2 : N ^ k ≤ N ^ (2 * k + 2) := Nat.pow_le_pow_right hN (by omega)
      have h1 : 2 * (cvpSlotBits M + 2 * m) + 2 ≤ (4 * (cvpSlotBits M + c + 4)) * N ^ (2 * k + 2) := by
        have hmDef : m = c * N ^ k + 2 := rfl
        have hcm : c * N ^ k ≤ c * N ^ (2 * k + 2) := Nat.mul_le_mul_left c hNk2
        nlinarith
      have h2 : 4 * (cvpSlotBits M + c + 4) ≤ S0 := by dsimp only [S0]; omega
      exact Nat.le_trans h1 (Nat.mul_le_mul_right _ h2)
    have hf1 : 2 * C.numInputs + 2 * C.size + 12 ≤ (4 * S0 + 20) * N ^ (2 * k + 2) := by nlinarith
    have hf2 : C.size + 1 ≤ (S0 + 2) * N ^ (2 * k + 2) := by nlinarith
    have hmul := Nat.mul_le_mul hf1 hf2
    have hpow4 : N ^ (2 * k + 2) * N ^ (2 * k + 2) = N ^ K0 := by
      rw [← Nat.pow_add]; congr 1; dsimp only [K0]; omega
    change (encodeSuccCircuit C).length ≤ C0 * N ^ K0
    calc (encodeSuccCircuit C).length
        ≤ (2 * C.numInputs + 2 * C.size + 12) * (C.size + 1) := hlen
      _ ≤ ((4 * S0 + 20) * N ^ (2 * k + 2)) * ((S0 + 2) * N ^ (2 * k + 2)) := hmul
      _ = ((4 * S0 + 20) * (S0 + 2)) * N ^ K0 := by rw [← hpow4]; ring
      _ ≤ C0 * N ^ K0 := Nat.mul_le_mul_right _ (by dsimp only [C0]; omega)
  · set m := c * (x.length + 1) ^ k + 2
    set C := detTableauSuccinctCVP M x m
    have hwf : C.WellFormed := (detTableauSuccinctCVP_wf_size M x m).1
    change L x = SuccinctLang cvpLang (encodeSuccCircuit C)
    unfold SuccinctLang
    rw [decodeSuccCircuit_encodeSuccCircuit]; dsimp only
    rw [(SuccCircuit.wellFormedBool_iff C).mpr hwf, Bool.true_and, detTableauSuccinctCVP_iff, hM x]

/-! ### 2.1 Unconditional `P → EXP \ P` and `NP → NEXP \ NP` Succinct Complexity Jumps -/

/-- Padded diagonal language `expPadDiag`: lies in `InP py86Basis`, while `SuccinctLang expPadDiag`
lies in `InEXP py86Basis \ InP py86Basis`. -/
def expPadDiag (T : Word) : Bool :=
  let k := Nat.log2 T.length
  if T.length == 2 ^ k && decide (2 ≤ k) then diagExpLang py86Basis (T.take (k - 2)) else false

/-- Padded Zak (1983) language `nexpPadZak`: lies in `InNP py86Basis`, while `SuccinctLang nexpPadZak`
lies in `InNEXP py86Basis \ InNP py86Basis`. -/
def nexpPadZak (T : Word) : Bool :=
  match parseZakPadLen T with
  | some n => zakNExpLang py86Basis (List.replicate n false)
  | none => false

private theorem diagExpLang_not_inP (B : ClockedBasis) : ¬ InP B (diagExpLang B) := by
  rintro ⟨c, k, p, hp⟩
  set e := encodePYProg B p
  set t := c + k + e + 4
  set n := 2 ^ (t + 1) - 1
  have hsq : (t + 1) ^ 2 ≤ 2 ^ (t + 1) := sq_le_two_pow_of_ge_four (t + 1) (by dsimp only [t]; omega)
  have hn_succ : n + 1 = 2 ^ (t + 1) := by
    have := @Nat.one_le_two_pow (t + 1); dsimp only [n]; omega
  have he_lt : e + 1 ≤ n := by
    have h1 : t + 1 ≤ (t + 1) ^ 2 := by nlinarith
    dsimp only [t, n] at h1 hsq ⊢; omega
  let x : Word := unary e ++ List.replicate (n - (e + 1)) false
  have hx_len : x.length = n := by simp [x]; omega
  have hparse : parseUnary x = some (e, List.replicate (n - (e + 1)) false) := parseUnary_append e _
  have hdom : c * (x.length + 1) ^ k ≤ 2 ^ (x.length + 2) := by
    rw [hx_len, hn_succ]
    have hc2 : c ≤ 2 ^ c := Nat.le_of_lt Nat.lt_two_pow_self
    have hmul : c * (2 ^ (t + 1)) ^ k ≤ 2 ^ (c + k * (t + 1)) := by
      calc c * (2 ^ (t + 1)) ^ k = c * 2 ^ ((t + 1) * k) := by rw [← Nat.pow_mul]
        _ = c * 2 ^ (k * (t + 1)) := by rw [Nat.mul_comm (t + 1) k]
        _ ≤ 2 ^ c * 2 ^ (k * (t + 1)) := Nat.mul_le_mul_right _ hc2
        _ = 2 ^ (c + k * (t + 1)) := (Nat.pow_add 2 c _).symm
    have hexp : c + k * (t + 1) ≤ n + 2 := by
      have h1 : c + k * (t + 1) ≤ (t + 1) ^ 2 := by dsimp only [t]; nlinarith
      omega
    exact Nat.le_trans hmul (Nat.pow_le_pow_right (by omega) hexp)
  have hev := evalPY_mono B _ (2 ^ (x.length + 2)) p x [diagExpLang B x] (hp x) hdom
  have hdiag : diagExpLang B x = !(evalPY B p x (2 ^ (x.length + 2)) == some [true]) := by
    unfold diagExpLang; dsimp only; rw [hparse, decodePYProg_encodePYProg]
  rw [hev] at hdiag
  cases hval : diagExpLang B x <;> simp [hval] at hdiag

private theorem zakNExpLang_not_inNP (B : ClockedBasis) : ¬ InNP B (zakNExpLang B) := by
  rintro ⟨c, k, p, hp⟩
  let p' : PYProg B := .capClock (.poly c k) p
  set e' := encodePYProg B p'
  set i := Nat.pair e' (c + k + 4)
  have hi_fst : (Nat.unpair i).1 = e' := by simp [i]
  have hi_ge : c + k + 4 ≤ i := by
    have := Nat.unpair_right_le i
    have hr : (Nat.unpair i).2 = c + k + 4 := by simp [i]
    omega
  have hsim (r : Nat) (hr : 2 ≤ r) :
      zakAcceptsAt B e' i r = zakNExpLang B (List.replicate r false) := by
    set bd := zakStepBound i r
    have hbd_ge : c * (r + 1) ^ k + 1 ≤ bd := by
      have hc_pow : c + 1 ≤ (r + 1) ^ c := by
        have h3c : ∀ m : Nat, m + 1 ≤ 3 ^ m := by
          intro m; induction m with | zero => decide | succ m ihm => rw [Nat.pow_succ]; omega
        exact Nat.le_trans (h3c c) (Nat.pow_le_pow_left (by omega) c)
      have h1 : (c + 1) * (r + 1) ^ k ≤ (r + 1) ^ (c + k) := by
        calc (c + 1) * (r + 1) ^ k ≤ (r + 1) ^ c * (r + 1) ^ k := Nat.mul_le_mul_right _ hc_pow
          _ = (r + 1) ^ (c + k) := (Nat.pow_add (r + 1) c k).symm
      have h2 : (r + 1) ^ (c + k) ≤ (r + 1) ^ (i + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hpos := Nat.one_le_pow k (r + 1) (by omega)
      dsimp only [bd, zakStepBound]; nlinarith
    apply Bool.eq_iff_iff.mpr
    rw [hp (List.replicate r false)]
    simp only [zakAcceptsAt, List.any_eq_true, List.length_replicate, beq_iff_eq]
    obtain ⟨bd', hbd_eq⟩ : ∃ bd', zakStepBound i r = bd' + 1 := ⟨bd - 1, by omega⟩
    have hbd_le : c * (r + 1) ^ k ≤ bd' := by omega
    constructor
    · rintro ⟨w, _, hev⟩
      rw [decodePYProg_encodePYProg, hbd_eq] at hev
      simp only [p', evalPY, unpairWord_pairWord, evalTimeSpec, List.length_replicate,
        hbd_le, ↓reduceDIte] at hev
      by_cases hw : w.length ≤ c * (r + 1) ^ k
      · simp only [hw, ↓reduceIte, Option.some.injEq, List.cons.injEq, and_true, beq_iff_eq] at hev
        exact ⟨w, hw, hev⟩
      · simp only [hw, ↓reduceIte] at hev; cases hev
    · rintro ⟨w, hwl, hwv⟩
      refine ⟨w, (mem_wordsUpTo_iff (zakStepBound i r) w).mpr (by omega), ?_⟩
      rw [decodePYProg_encodePYProg, hbd_eq]
      simp only [p', evalPY, unpairWord_pairWord, evalTimeSpec, List.length_replicate,
        hbd_le, ↓reduceDIte, hwl, ↓reduceIte, hwv, beq_self_eq_true]
  have hchain : ∀ d : Nat, zakStart i + d < zakStart (i + 1) →
      zakNExpLang B (List.replicate (zakStart i) false) =
        zakNExpLang B (List.replicate (zakStart i + d) false) := by
    intro d; induction d with
    | zero => intro _; rfl
    | succ d ih =>
        intro hlt
        have hlt_prev : zakStart i + d < zakStart (i + 1) := by omega
        rw [ih hlt_prev]
        set r := zakStart i + d
        have hblk : zakBlockOf r = i := zakBlockOf_eq (Nat.le_add_right _ _) hlt_prev
        have hne : r + 1 ≠ zakStart (i + 1) := by omega
        have hr_ge : 2 ≤ r := Nat.le_trans (zakStart_ge_two i) (Nat.le_add_right _ _)
        have hstep : zakNExpLang B (List.replicate r false) = zakAcceptsAt B e' i (r + 1) := by
          unfold zakNExpLang
          simp only [List.length_replicate, show ¬ r < 2 by omega, ↓reduceIte, hblk, hi_fst, hne]
        rw [hstep, hsim (r + 1) (by omega)]; rfl
  have hlt_start : zakStart i < zakStart (i + 1) := zakStart_lt_succ i
  set last := zakStart (i + 1) - 1
  have hlast_eq : zakStart i + (last - zakStart i) = last := by dsimp only [last]; omega
  have hsame := hchain (last - zakStart i) (by rw [hlast_eq]; dsimp only [last]; omega)
  rw [hlast_eq] at hsame
  have hlast_ge : 2 ≤ last := Nat.le_trans (zakStart_ge_two i) (by dsimp only [last]; omega)
  have hlast_blk : zakBlockOf last = i :=
    zakBlockOf_eq (by dsimp only [last]; omega) (by dsimp only [last]; omega)
  have hlast_end : last + 1 = zakStart (i + 1) := by dsimp only [last]; omega
  have hflip : zakNExpLang B (List.replicate last false) =
      !(zakNExpLang B (List.replicate (zakStart i) false)) := by
    conv => lhs; unfold zakNExpLang
    simp only [List.length_replicate, show ¬ last < 2 by omega, ↓reduceIte, hlast_blk, hi_fst,
      hlast_end]
    rw [hsim (zakStart i) (zakStart_ge_two i)]
  rw [← hsame] at hflip
  cases hval : zakNExpLang B (List.replicate (zakStart i) false) <;> simp [hval] at hflip

/-- `expPadDiag` belongs to `InP py86Basis`. -/
theorem expPadDiag_inP : InP py86Basis expPadDiag := by
  let p : PYProg py86Basis :=
    .ifHead (.opCall .isDiagPadLen .idInput)
      (.notBit (.univSim (.opCall .extractDiagPrefix .idInput)
        (.opCall .extractDiagPrefix .idInput) (.exp 1 1 1)))
      (.constW [false])
  refine ⟨10, 1, p, fun T => ?_⟩
  obtain ⟨f5, htot⟩ : ∃ f5, 10 * (T.length + 1) ^ 1 = f5 + 6 := ⟨10 * T.length + 4, by simp; omega⟩
  have hf5 : f5 = 10 * T.length + 4 := by simp at htot; omega
  set k := Nat.log2 T.length
  change evalPY py86Basis p T (10 * (T.length + 1) ^ 1) = some [expPadDiag T]
  rw [htot]
  simp only [p, evalPY, Bind.bind, Option.bind, py86Basis, costPY86Op, execPY86Op,
    show T.length + 1 ≤ f5 + 4 by omega, ↓reduceIte, List.getD_cons_zero]
  by_cases hG : (T.length == 2 ^ k && decide (2 ≤ k)) = true
  · have hTlen : T.length = 2 ^ k := by
      simp only [Bool.and_eq_true, beq_iff_eq] at hG; exact hG.1
    have hk2 : 2 ≤ k := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hG; exact hG.2
    have hk_le : k - 2 ≤ T.length := by
      have : k < 2 ^ k := Nat.lt_two_pow_self; omega
    have htakeLen : (T.take (k - 2)).length = k - 2 := by simp; omega
    have hG' : (T.length == 2 ^ Nat.log2 T.length && decide (2 ≤ Nat.log2 T.length)) = true := hG
    simp only [hG', ↓reduceIte, evalPY, Bind.bind, Option.bind, py86Basis, costPY86Op, execPY86Op,
      show T.length + 1 ≤ f5 + 2 by omega]
    have hts : evalTimeSpec (.exp 1 1 1) (T.take (Nat.log2 T.length - 2)).length = T.length := by
      have hlen : (T.take (Nat.log2 T.length - 2)).length = k - 2 := htakeLen
      rw [hlen]
      simp only [evalTimeSpec, Nat.pow_one, Nat.one_mul, show k - 2 + 1 + 1 = k by omega, hTlen]
    have hbd : evalTimeSpec (.exp 1 1 1) (T.take (Nat.log2 T.length - 2)).length ≤ f5 + 3 := by
      omega
    simp only [hbd, ↓reduceDIte, List.getD_cons_zero]
    unfold expPadDiag diagExpLang
    have hts2 : evalTimeSpec (.exp 1 1 1) (T.take (Nat.log2 T.length - 2)).length =
        2 ^ ((T.take (Nat.log2 T.length - 2)).length + 2) := by
      simp only [evalTimeSpec, Nat.pow_one, Nat.one_mul,
        show (T.take (Nat.log2 T.length - 2)).length + 1 + 1 =
          (T.take (Nat.log2 T.length - 2)).length + 2 by omega]
    simp only [hG', ↓reduceIte, hts2]; rfl
  · have hGf : (T.length == 2 ^ Nat.log2 T.length && decide (2 ≤ Nat.log2 T.length)) = false :=
      Bool.eq_false_iff.mpr hG
    simp only [hGf, Bool.false_eq_true, ↓reduceIte, evalPY, List.length_singleton,
      show 1 ≤ f5 + 4 by omega]
    unfold expPadDiag; simp [hGf]

private theorem bexpr_valid_orAll {lim : Nat} : ∀ {es : List BExpr},
    (∀ e ∈ es, e.Valid lim) → (BExpr.orAll es).Valid lim
  | [], _ => trivial
  | e :: _, h => ⟨h e (List.mem_cons_self ..), bexpr_valid_orAll fun e' he' =>
      h e' (List.mem_cons_of_mem _ he')⟩

private theorem bexpr_valid_andAll {lim : Nat} : ∀ {es : List BExpr},
    (∀ e ∈ es, e.Valid lim) → (BExpr.andAll es).Valid lim
  | [], _ => trivial
  | e :: _, h => ⟨h e (List.mem_cons_self ..), bexpr_valid_andAll fun e' he' =>
      h e' (List.mem_cons_of_mem _ he')⟩

private theorem bexpr_eqNat_valid {lim : Nat} {ws : List Nat} {K c : Nat}
    (hlen : ws.length = K) (hws : ∀ w ∈ ws, w < lim) : (BExpr.eqNat ws K c).Valid lim := by
  unfold BExpr.eqNat; exact ⟨by rw [hlen, bitsOfNat_length], hws⟩

private theorem bexpr_eqNat_gateBound (ws : List Nat) (K c : Nat) :
    (BExpr.eqNat ws K c).gateBound = 2 * ws.length + 1 := by
  simp [BExpr.eqNat, BExpr.gateBound]

private theorem padWordCircuit_spec (x : Word) :
    (padWordCircuit x).WellFormed ∧
    (padWordCircuit x).numInputs = x.length + 2 ∧
    (padWordCircuit x).size ≤ 10 * (x.length + 2) ^ 2 ∧
    (expandTable (padWordCircuit x)).take x.length = x := by
  set m := x.length + 2
  set ws := List.range m
  set es := (List.range x.length).filterMap fun i =>
    if x.getD i false then some (BExpr.eqNat ws m i) else none
  have hwsV : ∀ w ∈ ws, w < m := fun w hw => by simpa [ws] using hw
  have hwsL : ws.length = m := List.length_range
  have hesV : ∀ e ∈ es, e.Valid m := by
    intro e he
    simp only [es, List.mem_filterMap, List.mem_range] at he
    rcases he with ⟨i, _, hi⟩
    split_ifs at hi
    injection hi with hEq; subst hEq
    exact bexpr_eqNat_valid hwsL hwsV
  have hval : (BExpr.orAll es).Valid m := bexpr_valid_orAll hesV
  obtain ⟨hwf, hni, hsz, hev⟩ := mkSuccBExpr_spec m (BExpr.orAll es) hval
  have hesLen : es.length ≤ x.length := by
    dsimp only [es]
    exact Nat.le_trans (List.length_filterMap_le _ _) (by simp)
  have hgb_sum : (es.map BExpr.gateBound).sum ≤ es.length * (2 * m + 4) := by
    have h1 : ∀ e ∈ es, e.gateBound ≤ 2 * m + 4 := by
      intro e he
      simp only [es, List.mem_filterMap] at he
      rcases he with ⟨i, _, hi⟩; split_ifs at hi
      injection hi with hEq; subst hEq
      rw [bexpr_eqNat_gateBound, hwsL]; omega
    have h2 : ∀ l : List BExpr, (∀ e ∈ l, e.gateBound ≤ 2 * m + 4) →
        (l.map BExpr.gateBound).sum ≤ l.length * (2 * m + 4) := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a tl ih =>
          intro ha
          have h1' := ha a (List.mem_cons_self ..)
          have h2' := ih fun e he => ha e (List.mem_cons_of_mem _ he)
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; linarith
    exact h2 es h1
  have hgb_or : (BExpr.orAll es).gateBound = (es.map BExpr.gateBound).sum + es.length + 1 := by
    have hgo : ∀ l : List BExpr, (BExpr.orAll l).gateBound = (l.map BExpr.gateBound).sum + l.length + 1 := by
      intro l; induction l with
      | nil => rfl
      | cons a tl ih => simp [BExpr.orAll, BExpr.gateBound, ih]; omega
    exact hgo es
  have hsz_le : (padWordCircuit x).size ≤ 10 * m ^ 2 := by
    change (mkSuccBExpr m (BExpr.orAll es)).size ≤ 10 * m ^ 2
    have : es.length * (2 * m + 4) ≤ x.length * (2 * m + 4) := Nat.mul_le_mul_right _ hesLen
    dsimp only [m] at *; nlinarith
  refine ⟨hwf, hni, hsz_le, ?_⟩
  have hlt2m : x.length < 2 ^ m := by
    have := Nat.lt_two_pow_self (n := x.length)
    have : 2 ^ x.length ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by dsimp only [m]; omega)
    omega
  apply List.ext_getElem
  · rw [List.length_take]; change min x.length (expandTable (mkSuccBExpr m (BExpr.orAll es))).length = x.length
    rw [expandTable_length, hni]; omega
  · intro j hj1 hj2
    have hjm : j < 2 ^ m := by omega
    rw [List.getElem_take]
    change (expandTable (mkSuccBExpr m (BExpr.orAll es)))[j]'(by
      rw [expandTable_length, hni]; exact hjm) = x[j]
    have hget := expandTable_getD (mkSuccBExpr m (BExpr.orAll es)) (by rw [hni]; exact hjm)
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [expandTable_length, hni]; exact hjm),
      Option.getD_some] at hget
    rw [hget, hni, hev, BExpr.eval_orAll]
    have hmapW : ws.map (fun w => (bitsOfNat m j).getD w false) = bitsOfNat m j := by
      apply List.ext_getElem (by simp [ws])
      intro b hb1 hb2
      simp only [List.length_map, List.length_range] at hb1
      simp only [ws, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hb2, Option.getD_some]
    apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, es, List.mem_filterMap, List.mem_range]
    constructor
    · rintro ⟨e, ⟨i, hiL, hiEq⟩, hEv⟩
      split_ifs at hiEq with hxi
      injection hiEq with hEq; subst hEq
      rw [BExpr.eval_eqNat _ hwsL (by omega : i < 2 ^ m), hmapW,
        natOfBits_bitsOfNat_of_lt hjm, beq_iff_eq] at hEv
      subst hEv
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2] using hxi
    · intro hxj
      have hxj' : x.getD j false = true := by
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2] using hxj
      refine ⟨BExpr.eqNat ws m j, ⟨j, hj2, by simp only [hxj', ↓reduceIte]⟩, ?_⟩
      rw [BExpr.eval_eqNat _ hwsL hjm, hmapW, natOfBits_bitsOfNat_of_lt hjm, beq_self_eq_true]

/-- `nexpPadZak` belongs to `InNP py86Basis`. -/
theorem nexpPadZak_inNP : InNP py86Basis nexpPadZak := by
  let p : PYProg py86Basis :=
    .seq (.pairW (.opCall .extractZakZeros (.fstW .idInput)) (.sndW .idInput)) .zakStep
  refine ⟨10, 1, p, fun T => ?_⟩
  obtain ⟨f4, htot⟩ : ∃ f4, 10 * (T.length + 1) ^ 1 = f4 + 6 := ⟨10 * T.length + 4, by simp; omega⟩
  have hf4 : f4 = 10 * T.length + 4 := by simp at htot; omega
  have hrun (w : Word) :
      evalPY py86Basis p (pairWord T w) (10 * (T.length + 1) ^ 1) =
        evalPY py86Basis .zakStep
          (pairWord (match parseZakPadLen T with | some n => List.replicate n false | none => []) w)
          (f4 + 5) := by
    rw [htot]
    simp only [p, evalPY, Bind.bind, Option.bind, py86Basis, costPY86Op, execPY86Op,
      unpairWord_pairWord, show T.length + 1 ≤ f4 + 3 by omega, ↓reduceIte]
  cases hpz : parseZakPadLen T with
  | none =>
      have hn : nexpPadZak T = false := by unfold nexpPadZak; simp [hpz]
      rw [hn]; simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro w _; rw [hrun w, hpz]
      simp only [evalPY, unpairWord_pairWord, List.length_nil, show (0 : Nat) < 2 by decide,
        ↓reduceIte]
      decide
  | some n =>
      have hTlen : T.length = 2 ^ (4 * (n + 1) ^ 2) := by
        unfold parseZakPadLen at hpz; dsimp only at hpz
        split_ifs at hpz with h1 h2
        · injection hpz with hEq
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1 h2
          set k := Nat.log2 T.length; set s := Nat.sqrt (k / 4)
          have hs : s = n + 1 := by omega
          have hk : k = 4 * (n + 1) ^ 2 := by rw [← h2.2, hs]; ring
          rw [h1.1, hk]
      have hzakEq : nexpPadZak T = zakNExpLang py86Basis (List.replicate n false) := by
        unfold nexpPadZak; simp [hpz]
      rw [hzakEq]
      set x := List.replicate n false
      have hxlen : x.length = n := List.length_replicate
      have hT_le : 2 ^ (4 * (n + 1) ^ 2) ≤ f4 + 5 := by omega
      by_cases hn2 : n < 2
      · have hz : zakNExpLang py86Basis x = false := by unfold zakNExpLang; simp [hxlen, hn2]
        rw [hz]; simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
        intro w _; rw [hrun w, hpz]
        simp only [evalPY, unpairWord_pairWord, show (List.replicate n false).length = n from hxlen,
          hn2, ↓reduceIte]
        decide
      · have hn_ge : 2 ≤ n := by omega
        obtain ⟨hbi_lo, hbi_hi⟩ := zakBlockOf_spec hn_ge
        set i := zakBlockOf n
        set e := (Nat.unpair i).1
        by_cases hend : n + 1 = zakStart (i + 1)
        · set m := zakStart i; set bd := zakStepBound i m
          have hcost : 2 ^ (bd + 1) * (bd + 1) ≤ f4 + 4 := by
            have h1 : 2 ^ (bd + 1) * (bd + 1) ≤ 2 ^ (2 * bd + 2) := by
              calc 2 ^ (bd + 1) * (bd + 1)
                  ≤ 2 ^ (bd + 1) * 2 ^ (bd + 1) :=
                    Nat.mul_le_mul_left _ (Nat.le_of_lt Nat.lt_two_pow_self)
                _ = 2 ^ (2 * bd + 2) := by rw [← Nat.pow_add]; ring_nf
            have h2 : 2 * bd + 2 ≤ 4 * (m + 2) ^ (i + 2) := by
              have hpow : (m + 1) ^ (i + 1) ≤ (m + 2) ^ (i + 2) :=
                Nat.le_trans (Nat.pow_le_pow_left (by omega) (i + 1))
                  (Nat.pow_le_pow_right (by omega) (Nat.le_succ (i + 1)))
              have hpos := Nat.one_le_pow (i + 2) (m + 2) (by omega)
              dsimp only [bd, zakStepBound]; nlinarith
            have h3 : 2 ^ (2 * bd + 2) ≤ zakStart (i + 1) := Nat.pow_le_pow_right (by omega) h2
            have h4 : n + 2 ≤ T.length := by
              have hlt : n + 2 < 2 ^ (n + 2) := Nat.lt_two_pow_self
              have he : n + 2 ≤ 4 * (n + 1) ^ 2 := by nlinarith
              rw [hTlen]; exact Nat.le_trans (Nat.le_of_lt hlt) (Nat.pow_le_pow_right (by omega) he)
            omega
          have hzak : zakNExpLang py86Basis x = !(zakAcceptsAt py86Basis e i m) := by
            unfold zakNExpLang; simp only [hxlen, hn2, ↓reduceIte, hend, i, e, m]
          rw [hzak]
          have hev (w : Word) :
              evalPY py86Basis p (pairWord T w) (10 * (T.length + 1) ^ 1) =
                some [!(zakAcceptsAt py86Basis e i m)] := by
            rw [hrun w, hpz]
            simp only [evalPY, unpairWord_pairWord, List.length_replicate, hn2, ↓reduceIte,
              hend, hcost, ↓reduceDIte, zakAcceptsAt, i, e, m, bd]
          constructor
          · intro hacc; exact ⟨[], Nat.zero_le _, by rw [hev [], hacc]⟩
          · rintro ⟨w, _, hw⟩; rw [hev w] at hw; injection hw with hl; injection hl
        · set bd := zakStepBound i (n + 1)
          have hcost : bd ≤ f4 + 4 := by
            have hi_lt : i < n := Nat.lt_of_lt_of_le (lt_zakStart i) hbi_lo
            have h1 : n + 2 ≤ 2 ^ (n + 2) := Nat.le_of_lt Nat.lt_two_pow_self
            have h2 : bd ≤ 2 ^ ((n + 2) * n) := by
              calc bd = (n + 2) ^ (i + 1) := rfl
                _ ≤ (n + 2) ^ n := Nat.pow_le_pow_right (by omega) (by omega)
                _ ≤ (2 ^ (n + 2)) ^ n := Nat.pow_le_pow_left h1 n
                _ = 2 ^ ((n + 2) * n) := (Nat.pow_mul 2 (n + 2) n).symm
            have h3 : (n + 2) * n ≤ 4 * (n + 1) ^ 2 := by nlinarith
            have h4 : 2 ^ ((n + 2) * n) ≤ T.length := by
              rw [hTlen]; exact Nat.pow_le_pow_right (by omega) h3
            omega
          have hbd_le_T : bd ≤ 10 * (T.length + 1) ^ 1 := by simp only [Nat.pow_one]; omega
          have hzak : zakNExpLang py86Basis x = zakAcceptsAt py86Basis e i (n + 1) := by
            unfold zakNExpLang; simp only [hxlen, hn2, ↓reduceIte, hend, i, e]
          rw [hzak]; simp only [zakAcceptsAt, List.any_eq_true]
          have hev (w : Word) :
              evalPY py86Basis p (pairWord T w) (10 * (T.length + 1) ^ 1) =
                some [decide (w.length ≤ bd) &&
                  (evalPY py86Basis (decodePYProg py86Basis e)
                    (pairWord (List.replicate (n + 1) false) w) bd == some [true])] := by
            rw [hrun w, hpz]
            have hcost' : zakStepBound (zakBlockOf n) (n + 1) ≤ f4 + 4 := hcost
            have hend' : ¬ n + 1 = zakStart (zakBlockOf n + 1) := hend
            simp only [evalPY, unpairWord_pairWord, List.length_replicate, hn2, ↓reduceIte,
              hend', hcost', ↓reduceDIte]
            by_cases hw : w.length ≤ bd
            · have hw' : w.length ≤ zakStepBound (zakBlockOf n) (n + 1) := hw
              simp [hw, hw', bd, i, e]
            · have hw' : ¬ w.length ≤ zakStepBound (zakBlockOf n) (n + 1) := hw
              simp [hw, hw']
          constructor
          · rintro ⟨w, hmem, hbeq⟩
            have hlen := (mem_wordsUpTo_iff bd w).mp hmem
            refine ⟨w, Nat.le_trans hlen hbd_le_T, ?_⟩
            rw [hev w]; simp [hlen, hbeq, bd]
          · rintro ⟨w, _, hw⟩
            rw [hev w] at hw
            simp only [Option.some.injEq, List.cons.injEq, and_true, Bool.and_eq_true,
              decide_eq_true_eq, beq_iff_eq] at hw
            exact ⟨w, (mem_wordsUpTo_iff bd w).mpr hw.1, by simp [hw.2, bd]⟩

/-- **Flagship Theorem 5 (`py86_succinct_breaks_p_vs_exp_barrier`):**
Unconditional exponential complexity jumps under `SuccinctLang`:
1. `∃ L ∈ InP py86Basis` with `SuccinctLang L ∈ InEXP py86Basis \ InP py86Basis`,
2. `∃ L ∈ InNP py86Basis` with `SuccinctLang L ∈ InNEXP py86Basis \ InNP py86Basis`,
3. Every `InEXP B`-hard language lies outside `InP B`, and every `InNEXP B`-hard language lies
   outside `InNP B`. -/
theorem py86_succinct_breaks_p_vs_exp_barrier :
    (∃ L : Lang, InP py86Basis L ∧ InEXP py86Basis (SuccinctLang L) ∧
      ¬ InP py86Basis (SuccinctLang L)) ∧
    (∃ L : Lang, InNP py86Basis L ∧ InNEXP py86Basis (SuccinctLang L) ∧
      ¬ InNP py86Basis (SuccinctLang L)) ∧
    (∀ {B : ClockedBasis} {U : Lang},
      (∀ L, InEXP B L → PolyManyOneRed B L U) → ¬ InP B U) ∧
    (∀ {B : ClockedBasis} {U : Lang},
      (∀ L, InNEXP B L → PolyManyOneRed B L U) → ¬ InNP B U) := by
  have hRedExp : PolyManyOneRed py86Basis (diagExpLang py86Basis) (SuccinctLang expPadDiag) := by
    refine ⟨execPY86Op .padWordGen, isPolyTimeFn_opCall .padWordGen 10000 4
      (fun x => by
        have h1 : (x.length + 1) ^ 2 ≤ (x.length + 1) ^ 4 :=
          Nat.pow_le_pow_right (Nat.succ_pos _) (by decide)
        have hpos : 1 ≤ (x.length + 1) ^ 4 := Nat.one_le_pow 4 (x.length + 1) (Nat.succ_pos _)
        dsimp only [costPY86Op]; nlinarith)
      (fun x => by
        obtain ⟨hwf, hni, hsz, _⟩ := padWordCircuit_spec x
        have hlen := encodeSuccCircuit_length_le hwf
        have hN : 1 ≤ x.length + 1 := Nat.succ_pos _
        have hm : x.length + 2 ≤ 2 * (x.length + 1) := by omega
        have hsq : (x.length + 2) ^ 2 ≤ 4 * (x.length + 1) ^ 2 := by nlinarith
        have hpos : 1 ≤ (x.length + 1) ^ 2 := Nat.one_le_pow 2 (x.length + 1) hN
        have h1 : 2 * (padWordCircuit x).numInputs + 2 * (padWordCircuit x).size + 12 ≤
            100 * (x.length + 1) ^ 2 := by nlinarith
        have h2 : (padWordCircuit x).size + 1 ≤ 50 * (x.length + 1) ^ 2 := by nlinarith
        have hmul := Nat.mul_le_mul h1 h2
        have hpow4 : (x.length + 1) ^ 2 * (x.length + 1) ^ 2 = (x.length + 1) ^ 4 := by
          rw [← Nat.pow_add]
        dsimp only [execPY86Op]; nlinarith), fun x => ?_⟩
    obtain ⟨hwf, hni, _, htake⟩ := padWordCircuit_spec x
    change diagExpLang py86Basis x = SuccinctLang expPadDiag (encodeSuccCircuit (padWordCircuit x))
    unfold SuccinctLang; rw [decodeSuccCircuit_encodeSuccCircuit]; dsimp only
    rw [(SuccCircuit.wellFormedBool_iff _).mpr hwf, Bool.true_and]
    unfold expPadDiag
    have hTlen : (expandTable (padWordCircuit x)).length = 2 ^ (x.length + 2) := by
      rw [expandTable_length, hni]
    simp only [hTlen, nat_log2_two_pow, beq_self_eq_true, show decide (2 ≤ x.length + 2) = true by
      simp, Bool.true_and, ↓reduceIte, show x.length + 2 - 2 = x.length by omega, htake]
  have hRedNExp : PolyManyOneRed py86Basis (zakNExpLang py86Basis) (SuccinctLang nexpPadZak) := by
    refine ⟨execPY86Op .padZakGen, isPolyTimeFn_opCall .padZakGen 200 2
      (fun x => by
        have hpos : 1 ≤ (x.length + 1) ^ 2 := Nat.one_le_pow 2 (x.length + 1) (Nat.succ_pos _)
        dsimp only [costPY86Op]; nlinarith)
      (fun x => by
        have hwf : (constFalseCircuit (4 * (x.length + 1) ^ 2)).WellFormed := by
          refine ⟨by simp [constFalseCircuit, gatesValidFrom, SuccGate.valid], by simp [constFalseCircuit]⟩
        have hlen := encodeSuccCircuit_length_le hwf
        have hpos : 1 ≤ (x.length + 1) ^ 2 := Nat.one_le_pow 2 (x.length + 1) (Nat.succ_pos _)
        dsimp only [execPY86Op, constFalseCircuit, SuccCircuit.size] at hlen ⊢
        simp only [List.length_singleton] at hlen; nlinarith), fun x => ?_⟩
    set k := 4 * (x.length + 1) ^ 2
    have hwf : (constFalseCircuit k).WellFormed :=
      ⟨by simp [constFalseCircuit, gatesValidFrom, SuccGate.valid], by simp [constFalseCircuit]⟩
    change zakNExpLang py86Basis x = SuccinctLang nexpPadZak (encodeSuccCircuit (constFalseCircuit k))
    unfold SuccinctLang; rw [decodeSuccCircuit_encodeSuccCircuit]; dsimp only
    rw [(SuccCircuit.wellFormedBool_iff _).mpr hwf, Bool.true_and]
    unfold nexpPadZak
    have hparse : parseZakPadLen (expandTable (constFalseCircuit k)) = some x.length := by
      unfold parseZakPadLen
      have hlen : (expandTable (constFalseCircuit k)).length = 2 ^ k := by
        rw [expandTable_length]; rfl
      have hdiv : k / 4 = (x.length + 1) ^ 2 := by dsimp only [k]; omega
      have hsqrt : Nat.sqrt ((x.length + 1) ^ 2) = x.length + 1 := by
        rw [Nat.pow_two]; exact Nat.sqrt_eq (x.length + 1)
      have hmul : 4 * (x.length + 1) * (x.length + 1) = k := by dsimp only [k]; ring
      simp only [hlen, nat_log2_two_pow, beq_self_eq_true, show k % 4 = 0 by dsimp only [k]; omega,
        Bool.true_and, ↓reduceIte, hdiv, hsqrt, show 1 ≤ x.length + 1 by omega, hmul,
        show x.length + 1 - 1 = x.length by omega, decide_true]
    rw [hparse]
    unfold zakNExpLang; simp only [List.length_replicate]
  exact ⟨⟨expPadDiag, expPadDiag_inP, py86_succinct_p_in_exp expPadDiag_inP,
      fun hP => diagExpLang_not_inP py86Basis (inP_closed_polyManyOneRed hRedExp hP)⟩,
    ⟨nexpPadZak, nexpPadZak_inNP, py86_succinct_np_in_nexp nexpPadZak_inNP,
      fun hNP => zakNExpLang_not_inNP py86Basis (inNP_closed_polyManyOneRed hRedNExp hNP)⟩,
    fun h => py86_exp_hard_not_in_p h, fun h => py86_nexp_hard_not_in_np h⟩

/-! ## Section 3: Sharpness Contrasts -/

/-- Local 1-bit property `edge01Lang w := w.getD 1 false` (testing edge `(0, 1)` of an adjacency
matrix or bit `1` of an expanded truth table). -/
def edge01Lang (w : Word) : Bool := w.getD 1 false

private theorem evalWires_congr_inputs {n : Nat} {u₁ u₂ : Word}
    (hu : ∀ i < n, u₁.getD i false = u₂.getD i false) :
    ∀ (base : Nat) (gs : List SuccGate) (acc : List Bool),
      gatesValidFrom n base gs = true → acc.length = base →
      evalWires u₁ gs acc = evalWires u₂ gs acc
  | _, [], _, _, _ => rfl
  | base, g :: gs, acc, hv, hacc => by
      simp only [gatesValidFrom, Bool.and_eq_true] at hv
      have hg : evalGate u₁ acc g = evalGate u₂ acc g := by
        cases g with
        | const _ => rfl
        | input i =>
            simp only [SuccGate.valid, decide_eq_true_eq] at hv
            exact hu i hv.1
        | not _ => rfl
        | and _ _ => rfl
        | or _ _ => rfl
      simp only [evalWires, hg]
      exact evalWires_congr_inputs hu (base + 1) gs (acc ++ [evalGate u₂ acc g]) hv.2
        (by simp [hacc])

/-- **Sharpness Contrast 1 (`py86_trivial_and_local_succinct_in_p`):**
`SuccinctLang edge01Lang` remains unconditionally in `InP coreBasis` (a single circuit evaluation
at bit-vector `1`, never expanding the `2^n`-bit table). -/
theorem py86_trivial_and_local_succinct_in_p : InP coreBasis (SuccinctLang edge01Lang) := by
  let p : PYProg coreBasis :=
    .ifHead (.circNumInputs .idInput)
      (.evalCirc .idInput (.bitsOfLen (.circNumInputs .idInput) 1))
      (.constW [false])
  refine ⟨10, 1, p, fun w => ?_⟩
  obtain ⟨f4, htot⟩ : ∃ f4, 10 * (w.length + 1) ^ 1 = f4 + 6 := ⟨10 * w.length + 4, by simp; omega⟩
  have hf4 : f4 = 10 * w.length + 4 := by simp at htot; omega
  change evalPY coreBasis p w (10 * (w.length + 1) ^ 1) = some [SuccinctLang edge01Lang w]
  rw [htot]
  simp only [p, evalPY, Bind.bind, Option.bind]
  cases hd : decodeSuccCircuit w with
  | none =>
      simp only [List.getD_nil, Bool.false_eq_true, ↓reduceIte, evalPY, List.length_singleton,
        show 1 ≤ f4 + 4 by omega, SuccinctLang, hd]
  | some C =>
      obtain ⟨hni, hsz⟩ := decodeSuccCircuit_bounds hd
      simp only [evalPY, Bind.bind, Option.bind, hd]
      cases hni0 : C.numInputs with
      | zero =>
          simp only [unary, List.replicate_zero, List.nil_append, List.getD_cons_zero,
            Bool.false_eq_true, ↓reduceIte, evalPY, List.length_singleton,
            show 1 ≤ f4 + 4 by omega]
          have hE : SuccinctLang edge01Lang w = false := by
            unfold SuccinctLang edge01Lang; rw [hd]; dsimp only
            have hlen : (expandTable C).length = 1 := by rw [expandTable_length, hni0]; rfl
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp
          rw [hE]
      | succ k =>
          simp only [unary, List.replicate_succ, List.cons_append, List.getD_cons_zero,
            ↓reduceIte, List.length_cons, List.length_append, List.length_replicate, List.length_nil,
            show k + 1 + 1 ≤ f4 + 3 by omega, show C.size ≤ f4 + 4 by omega]
          unfold SuccinctLang edge01Lang; rw [hd]; dsimp only
          cases hwf : C.wellFormedBool with
          | false => simp
          | true =>
              simp only [Bool.true_and]
              have hCwf : C.WellFormed := (SuccCircuit.wellFormedBool_iff C).mp hwf
              have h1lt : 1 < 2 ^ C.numInputs := by
                rw [hni0]; have := @Nat.one_le_two_pow k; rw [Nat.pow_succ]; omega
              rw [expandTable_getD C h1lt, hni0]
              have hcongr : evalSuccCircuit C (bitsOfNat (k + 1 + 1) 1) =
                  evalSuccCircuit C (bitsOfNat (k + 1) 1) := by
                unfold evalSuccCircuit
                have hgo := evalWires_congr_inputs (n := C.numInputs)
                  (u₁ := bitsOfNat (k + 1 + 1) 1) (u₂ := bitsOfNat (k + 1) 1)
                  (fun i hi => by
                    rw [hni0] at hi
                    rw [bitsOfNat_getD_of_lt (by omega), bitsOfNat_getD_of_lt hi])
                  0 C.gates [] hCwf.1 rfl
                rw [hgo]
              rw [hcongr]

/-- Expanded non-emptiness language `nonEmptyLang w := w.any id` (`∃ i, w[i] = true`). -/
def nonEmptyLang (w : Word) : Bool := w.any id

private theorem sat3ToCircSatBuilder_spec {w : Nat} (hw : 1 ≤ w) (T : Word) :
    (sat3ToCircSatBuilder w T).WellFormed ∧
    (sat3ToCircSatBuilder w T).numInputs = 2 ^ (w - 1) ∧
    (sat3ToCircSatBuilder w T).size ≤ 2 ^ (w - 1) + 12 * 2 ^ (3 * w) + 2 ∧
    ∀ u : Word, evalSuccCircuit (sat3ToCircSatBuilder w T) u = sat3Satisfies w T u := by
  set nVars := 2 ^ (w - 1)
  have hpowW : 2 ^ w = 2 * nVars := by
    dsimp only [nVars]; rw [Nat.mul_comm, ← Nat.pow_succ, show (w - 1).succ = w by omega]
  let litE (l : Nat) : BExpr := if l % 2 = 0 then .wire (l / 2) else .not (.wire (l / 2))
  let es : List BExpr := (List.range (2 ^ (3 * w))).filterMap fun idx =>
    if T.getD idx false then
      let (l0, l1, l2) := decodeClauseTriple w idx
      some (BExpr.or (.or (litE l0) (litE l1)) (litE l2))
    else none
  have hlitV (l : Nat) (hl : l < 2 ^ w) : (litE l).Valid nVars := by
    dsimp only [litE]; split_ifs <;> simp [BExpr.Valid] <;> omega
  have hlitGB (l : Nat) : (litE l).gateBound ≤ 2 := by
    dsimp only [litE]; split_ifs <;> simp [BExpr.gateBound]
  have hlitEv (u : Word) (l : Nat) :
      (litE l).eval (fun v => u.getD v false) = evalLitWord u l := by
    dsimp only [litE]; unfold evalLitWord evalLitIdx
    by_cases h0 : l % 2 = 0
    · simp [h0, BExpr.eval]
    · simp [h0, show (l % 2 == 1) = true by simp; omega, BExpr.eval]
  have hesV : ∀ e ∈ es, e.Valid nVars := by
    intro e he
    simp only [es, List.mem_filterMap, List.mem_range] at he
    rcases he with ⟨idx, hidx, hi⟩
    split_ifs at hi
    rcases hdec : decodeClauseTriple w idx with ⟨l0, l1, l2⟩
    simp only [hdec, Option.some.injEq] at hi; subst hi
    obtain ⟨hl0, hl1, hl2, _⟩ := encodeClauseTriple_decode (w := w) hidx
    unfold decodeClauseTriple at hdec
    injection hdec with e0 hdec'; injection hdec' with e1 e2
    rw [← e0, ← e1, ← e2]
    exact ⟨⟨hlitV _ hl0, hlitV _ hl1⟩, hlitV _ hl2⟩
  have hval : (BExpr.andAll es).Valid nVars := bexpr_valid_andAll hesV
  obtain ⟨hwf, hni, hsz, hev⟩ := mkSuccBExpr_spec nVars (BExpr.andAll es) hval
  have hesLen : es.length ≤ 2 ^ (3 * w) :=
    Nat.le_trans (List.length_filterMap_le _ _) (by simp)
  have hgb_e : ∀ e ∈ es, e.gateBound ≤ 8 := by
    intro e he
    simp only [es, List.mem_filterMap] at he
    rcases he with ⟨idx, _, hi⟩
    split_ifs at hi
    rcases hdec : decodeClauseTriple w idx with ⟨l0, l1, l2⟩
    simp only [hdec, Option.some.injEq] at hi; subst hi
    simp only [BExpr.gateBound]
    have := hlitGB l0; have := hlitGB l1; have := hlitGB l2; omega
  have hgb_sum : (es.map BExpr.gateBound).sum ≤ 8 * es.length := by
    have hgo : ∀ l : List BExpr, (∀ e ∈ l, e.gateBound ≤ 8) →
        (l.map BExpr.gateBound).sum ≤ 8 * l.length := by
      intro l; induction l with
      | nil => intro _; simp
      | cons a tl ih =>
          intro ha
          have h1 := ha a (List.mem_cons_self ..)
          have h2 := ih fun e he => ha e (List.mem_cons_of_mem _ he)
          simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    exact hgo es hgb_e
  have hgb_and : (BExpr.andAll es).gateBound = (es.map BExpr.gateBound).sum + es.length + 1 := by
    have hgo : ∀ l : List BExpr, (BExpr.andAll l).gateBound =
        (l.map BExpr.gateBound).sum + l.length + 1 := by
      intro l; induction l with
      | nil => rfl
      | cons a tl ih => simp [BExpr.andAll, BExpr.gateBound, ih]; omega
    exact hgo es
  have hsz_le : (sat3ToCircSatBuilder w T).size ≤ nVars + 12 * 2 ^ (3 * w) + 2 := by
    change (mkSuccBExpr nVars (BExpr.andAll es)).size ≤ _; omega
  refine ⟨hwf, hni, hsz_le, fun u => ?_⟩
  change evalSuccCircuit (mkSuccBExpr nVars (BExpr.andAll es)) u = sat3Satisfies w T u
  rw [hev u, BExpr.eval_andAll]
  unfold sat3Satisfies
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true, es, List.mem_filterMap, List.mem_range]
  constructor
  · intro hall idx hidx
    cases hact : T.getD idx false with
    | false => rfl
    | true =>
        simp only [↓reduceIte]
        rcases hdec : decodeClauseTriple w idx with ⟨l0, l1, l2⟩
        have he := hall (BExpr.or (.or (litE l0) (litE l1)) (litE l2))
          ⟨idx, hidx, by simp only [hact, ↓reduceIte, hdec]⟩
        simp only [BExpr.eval, hlitEv] at he
        exact he
  · rintro hall e ⟨idx, hidx, hi⟩
    split_ifs at hi with hact
    rcases hdec : decodeClauseTriple w idx with ⟨l0, l1, l2⟩
    simp only [hdec, Option.some.injEq] at hi; subst hi
    have hi' := hall idx hidx
    simp only [hact, ↓reduceIte, hdec] at hi'
    simp only [BExpr.eval, hlitEv]
    exact hi'

/-- **Sharpness Contrast 2 (`py86_succinct_nonempty_is_np_complete`):**
`nonEmptyLang ∈ InP py86Basis` jumps to exact `CircuitSAT` under `SuccinctLang`: it is in
`InNP coreBasis` and `sat3Lang ≤_m^p SuccinctLang nonEmptyLang` over `py86Basis`. -/
theorem py86_succinct_nonempty_is_np_complete :
    InP py86Basis nonEmptyLang ∧
    (∀ C : SuccCircuit, C.WellFormed →
      (SuccinctLang nonEmptyLang (encodeSuccCircuit C) = true ↔
        ∃ u : Word, u.length = C.numInputs ∧ evalSuccCircuit C u = true)) ∧
    InNP coreBasis (SuccinctLang nonEmptyLang) ∧
    PolyManyOneRed py86Basis sat3Lang (SuccinctLang nonEmptyLang) := by
  have hInP : InP py86Basis nonEmptyLang := by
    refine ⟨4, 1, .opCall .nonEmptyEval .idInput, fun w => ?_⟩
    obtain ⟨f2, htot⟩ : ∃ f2, 4 * (w.length + 1) ^ 1 = f2 + 2 := ⟨4 * w.length + 2, by simp; omega⟩
    change evalPY py86Basis (.opCall .nonEmptyEval .idInput) w (4 * (w.length + 1) ^ 1) =
      some [nonEmptyLang w]
    rw [htot]
    simp only [evalPY, Bind.bind, Option.bind, py86Basis, costPY86Op, execPY86Op,
      show w.length + 1 ≤ f2 + 1 by simp at htot; omega, ↓reduceIte]; rfl
  have hCircSat : ∀ C : SuccCircuit, C.WellFormed →
      (SuccinctLang nonEmptyLang (encodeSuccCircuit C) = true ↔
        ∃ u : Word, u.length = C.numInputs ∧ evalSuccCircuit C u = true) := by
    intro C hwf
    unfold SuccinctLang nonEmptyLang expandTable
    rw [decodeSuccCircuit_encodeSuccCircuit]; dsimp only
    rw [(SuccCircuit.wellFormedBool_iff C).mpr hwf, Bool.true_and]
    simp only [List.any_map, List.any_eq_true, List.mem_range, Function.comp_def, id_eq]
    constructor
    · rintro ⟨j, _, hj⟩
      exact ⟨bitsOfNat C.numInputs j, bitsOfNat_length _ _, hj⟩
    · rintro ⟨u, hu, hev⟩
      refine ⟨natOfBits u, by rw [← hu]; exact natOfBits_lt_pow u, ?_⟩
      rwa [← hu, bitsOfNat_natOfBits u]
  have hInNP : InNP coreBasis (SuccinctLang nonEmptyLang) := by
    refine ⟨4, 1, .evalCirc (.fstW .idInput) (.sndW .idInput), fun w => ?_⟩
    obtain ⟨f3, htot⟩ : ∃ f3, 4 * (w.length + 1) ^ 1 = f3 + 3 := ⟨4 * w.length + 1, by simp; omega⟩
    have hf3 : f3 = 4 * w.length + 1 := by simp at htot; omega
    cases hd : decodeSuccCircuit w with
    | none =>
        have hS : SuccinctLang nonEmptyLang w = false := by unfold SuccinctLang; simp [hd]
        rw [hS]; simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
        intro u _; rw [htot]; simp [evalPY, unpairWord_pairWord, hd]
    | some C =>
        obtain ⟨hni, hsz⟩ := decodeSuccCircuit_bounds hd
        cases hwf : C.wellFormedBool with
        | false =>
            have hS : SuccinctLang nonEmptyLang w = false := by unfold SuccinctLang; simp [hd, hwf]
            rw [hS]; simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
            intro u _; rw [htot]
            simp [evalPY, unpairWord_pairWord, hd, hwf, show C.size ≤ f3 + 2 by omega]
        | true =>
            have hCwf : C.WellFormed := (SuccCircuit.wellFormedBool_iff C).mp hwf
            have hrun (u : Word) :
                evalPY coreBasis (.evalCirc (.fstW .idInput) (.sndW .idInput)) (pairWord w u)
                  (4 * (w.length + 1) ^ 1) = some [evalSuccCircuit C u] := by
              rw [htot]
              simp only [evalPY, Bind.bind, Option.bind, unpairWord_pairWord, hd,
                show C.size ≤ f3 + 2 by omega, ↓reduceIte, hwf, Bool.true_and]
            have hS : SuccinctLang nonEmptyLang w = true ↔
                ∃ u : Word, u.length = C.numInputs ∧ evalSuccCircuit C u = true := by
              have h1 := hCircSat C hCwf
              simp only [SuccinctLang, decodeSuccCircuit_encodeSuccCircuit,
                (SuccCircuit.wellFormedBool_iff C).mpr hCwf, hd, hwf, Bool.true_and] at h1 ⊢
              exact h1
            rw [hS]; constructor
            · rintro ⟨u, hu, hev⟩
              exact ⟨u, by simp only [Nat.pow_one]; omega, by rw [hrun u, hev]⟩
            · rintro ⟨u, _, hev⟩
              rw [hrun u] at hev
              simp only [Option.some.injEq, List.cons.injEq, and_true] at hev
              let u' : Word := (List.range C.numInputs).map fun i => u.getD i false
              have hu' : u'.length = C.numInputs := by simp [u']
              have hcongr : evalSuccCircuit C u' = evalSuccCircuit C u := by
                unfold evalSuccCircuit
                have hgo := evalWires_congr_inputs (n := C.numInputs) (u₁ := u') (u₂ := u)
                  (fun i hi => by simp [u', List.getD_eq_getElem?_getD, hi]) 0 C.gates [] hCwf.1 rfl
                rw [hgo]
              exact ⟨u', hu', by rw [hcongr, hev]⟩
  have hRed : PolyManyOneRed py86Basis sat3Lang (SuccinctLang nonEmptyLang) := by
    refine ⟨execPY86Op .sat3ToCircSatGen, isPolyTimeFn_opCall .sat3ToCircSatGen 2000 2
      (fun T => by
        have hpos : 1 ≤ (T.length + 1) ^ 2 := Nat.one_le_pow 2 (T.length + 1) (Nat.succ_pos _)
        dsimp only [costPY86Op]; nlinarith)
      (fun T => by
        dsimp only [execPY86Op, sat3ToCircSat]
        set n := Nat.log2 T.length
        by_cases hG : (T.length == 2 ^ n && isSat3Width n) = true
        · simp only [hG, ↓reduceIte]
          have hTlen : T.length = 2 ^ n := by
            simp only [Bool.and_eq_true, beq_iff_eq] at hG; exact hG.1
          have hW : 3 ≤ n ∧ n % 3 = 0 := by
            simp only [Bool.and_eq_true, isSat3Width, decide_eq_true_eq, beq_iff_eq] at hG; exact hG.2
          have hw1 : 1 ≤ n / 3 := by omega
          have h3w : 3 * (n / 3) = n := by omega
          obtain ⟨hwf, hni, hsz, _⟩ := sat3ToCircSatBuilder_spec hw1 T
          have hlen := encodeSuccCircuit_length_le hwf
          have hpow1 : 2 ^ (n / 3 - 1) ≤ T.length := by
            rw [hTlen]; exact Nat.pow_le_pow_right (by omega) (by omega)
          have hpow3 : 2 ^ (3 * (n / 3)) = T.length := by rw [h3w, hTlen]
          have hsz' : (sat3ToCircSatBuilder (n / 3) T).size ≤ 16 * (T.length + 1) := by omega
          have hni' : (sat3ToCircSatBuilder (n / 3) T).numInputs ≤ T.length + 1 := by omega
          have hpos : 1 ≤ T.length + 1 := Nat.succ_pos _
          nlinarith
        · have hGf : (T.length == 2 ^ n && isSat3Width n) = false := Bool.eq_false_iff.mpr hG
          simp only [hGf, Bool.false_eq_true, ↓reduceIte]
          have hwf : ({ numInputs := 1, gates := [.const false], outWire := 0 } : SuccCircuit).WellFormed :=
            ⟨by simp [gatesValidFrom, SuccGate.valid], by simp⟩
          have hlen := encodeSuccCircuit_length_le hwf
          have hpos : 1 ≤ (T.length + 1) ^ 2 := Nat.one_le_pow 2 (T.length + 1) (Nat.succ_pos _)
          simp only [SuccCircuit.size, List.length_singleton] at hlen; nlinarith), fun T => ?_⟩
    set n := Nat.log2 T.length
    change sat3Lang T = SuccinctLang nonEmptyLang (encodeSuccCircuit (sat3ToCircSat T))
    apply Bool.eq_iff_iff.mpr
    by_cases hG : (T.length == 2 ^ n && isSat3Width n) = true
    · have hTlen : T.length = 2 ^ n := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hG; exact hG.1
      have hW : 3 ≤ n ∧ n % 3 = 0 := by
        simp only [Bool.and_eq_true, isSat3Width, decide_eq_true_eq, beq_iff_eq] at hG; exact hG.2
      have hw1 : 1 ≤ n / 3 := by omega
      have hCeq : sat3ToCircSat T = sat3ToCircSatBuilder (n / 3) T := by
        unfold sat3ToCircSat; simp [show Nat.log2 T.length = n from rfl, hG]
      rw [hCeq]
      obtain ⟨hwf, hni, _, hev⟩ := sat3ToCircSatBuilder_spec hw1 T
      rw [hCircSat _ hwf, hni]
      unfold sat3Lang
      simp only [show Nat.log2 T.length = n from rfl, hG, ↓reduceIte, List.any_eq_true]
      constructor
      · rintro ⟨u, hmem, hsat⟩
        exact ⟨u, (mem_wordsOfLen_iff _ _).mp hmem, by rw [hev u, hsat]⟩
      · rintro ⟨u, hu, hsat⟩
        rw [hev u] at hsat
        exact ⟨u, (mem_wordsOfLen_iff _ _).mpr hu, hsat⟩
    · have hGf : (T.length == 2 ^ n && isSat3Width n) = false := Bool.eq_false_iff.mpr hG
      have hCeq : sat3ToCircSat T = { numInputs := 1, gates := [.const false], outWire := 0 } := by
        unfold sat3ToCircSat; simp [show Nat.log2 T.length = n from rfl, hGf]
      have hS : sat3Lang T = false := by
        unfold sat3Lang; simp [show Nat.log2 T.length = n from rfl, hGf]
      rw [hCeq, hS]
      have hwf : ({ numInputs := 1, gates := [.const false], outWire := 0 } : SuccCircuit).WellFormed :=
        ⟨by simp [gatesValidFrom, SuccGate.valid], by simp⟩
      rw [hCircSat _ hwf]
      simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
      intro u _ h
      simp [evalSuccCircuit, evalWires, evalGate] at h
  exact ⟨hInP, hCircSat, hInNP, hRed⟩

/-- Global parity bit `parityBit x := x.foldl xor false` (depends sensitively on every input bit). -/
def parityBit (x : Word) : Bool := x.foldl xor false

private theorem parityBit_replicate_false : ∀ k : Nat, parityBit (List.replicate k false) = false := by
  have hgo : ∀ (k : Nat) (b : Bool), (List.replicate k false).foldl xor b = b := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro b; simp [List.replicate_succ, ih]
  intro k; exact hgo k false

private theorem parityBit_single_true (m j : Nat) (hj : j < m) :
    parityBit ((List.range m).map fun i => i == j) = true := by
  have hgo : ∀ (l : List Nat) (b : Bool),
      (l.map fun i => i == j).foldl xor b =
        if l.countP (fun i => i == j) % 2 == 1 then !b else b := by
    intro l; induction l with
    | nil => intro b; simp
    | cons a tl ih =>
        intro b; simp only [List.map_cons, List.foldl_cons, ih, List.countP_cons]
        by_cases h : (a == j) = true
        · simp only [h, ↓reduceIte, Bool.xor_true]
          cases hmod : (tl.countP (fun i => i == j)) % 2 with
          | zero =>
              have h1 : (tl.countP (fun i => i == j) + 1) % 2 = 1 := by omega
              simp [h1]
          | succ r =>
              have hr : r = 0 := by omega
              subst hr
              have h0 : (tl.countP (fun i => i == j) + 1) % 2 = 0 := by omega
              simp [h0]
        · have hf : (a == j) = false := Bool.eq_false_iff.mpr h
          simp [hf]
  have hcnt : (List.range m).countP (fun i => i == j) = 1 := by
    have hNodup : (List.range m).Nodup := List.nodup_range
    have hmem : j ∈ List.range m := List.mem_range.mpr hj
    have hfilt : (List.range m).filter (fun i => i == j) = [j] := by
      have hlen1 : ∀ l : List Nat, l.Nodup → j ∈ l → l.filter (fun i => i == j) = [j] := by
        intro l; induction l with
        | nil => intro _ h; cases h
        | cons a tl ih =>
            intro hnd hmj
            rw [List.nodup_cons] at hnd
            simp only [List.mem_cons] at hmj
            rcases hmj with rfl | htl
            · simp only [List.filter_cons, beq_self_eq_true, ↓reduceIte, List.cons.injEq, true_and]
              exact List.filter_eq_nil_iff.mpr fun x hx => by
                simp only [beq_iff_eq]; intro hEq; subst hEq; exact hnd.1 hx
            · have hne : (a == j) = false := by
                simp only [beq_eq_false_iff_ne]; intro hEq; subst hEq; exact hnd.1 htl
              simp only [List.filter_cons, hne, Bool.false_eq_true, ↓reduceIte]
              exact ih hnd.2 htl
      exact hlen1 (List.range m) hNodup hmem
    rw [List.countP_eq_length_filter, hfilt]; rfl
  unfold parityBit; rw [hgo, hcnt]; rfl

/-- **Sharpness Contrast 3 (`py86_nonlocal_reduction_fails_succinct_composition`):**
For every `n ≥ 1`, no single-bit projection lookup `projBit m0 m1 (x.getD target false)` can
compute `parityBit x` across all `2^n`-bit strings `x`. Projection locality is essential. -/
theorem py86_nonlocal_reduction_fails_succinct_composition :
    ∀ (n : Nat), 1 ≤ n → ∀ (target : Nat) (m0 m1 : Bool),
      ∃ x : Word, x.length = 2 ^ n ∧
        projBit m0 m1 (x.getD target false) ≠ parityBit x := by
  intro n hn target m0 m1
  have h2n : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hn
  let j : Nat := if target = 0 then 1 else 0
  have hj_lt : j < 2 ^ n := by dsimp only [j]; split_ifs <;> omega
  have hj_ne : j ≠ target := by dsimp only [j]; split_ifs <;> omega
  let x0 : Word := List.replicate (2 ^ n) false
  let x1 : Word := (List.range (2 ^ n)).map fun i => i == j
  have hx0_len : x0.length = 2 ^ n := List.length_replicate
  have hx1_len : x1.length = 2 ^ n := by simp [x1]
  have hget0 : x0.getD target false = false := by
    by_cases ht : target < 2 ^ n
    · simp [x0, List.getD_eq_getElem?_getD, ht]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [x0]; omega)]; rfl
  have hget1 : x1.getD target false = false := by
    by_cases ht : target < 2 ^ n
    · simp [x1, List.getD_eq_getElem?_getD, ht, show target ≠ j from hj_ne.symm]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp [x1]; omega)]; rfl
  have hp0 : parityBit x0 = false := parityBit_replicate_false (2 ^ n)
  have hp1 : parityBit x1 = true := parityBit_single_true (2 ^ n) j hj_lt
  cases hb : projBit m0 m1 false with
  | false => exact ⟨x1, hx1_len, by rw [hget1, hb, hp1]; decide⟩
  | true => exact ⟨x0, hx0_len, by rw [hget0, hb, hp0]; decide⟩

/-! ## Section 4: Executable Kernel-Checked `decide` Witnesses -/

/-- Concrete 3-input satisfiable succinct 3-CNF circuit (encodes the single clause `(x₀ ∨ x₀ ∨ x₀)`
at address `0`). -/
def py86WitnessSat3Circ : SuccCircuit :=
  { numInputs := 3
    gates := [.input 0, .input 1, .input 2, .not 0, .not 1, .not 2, .and 3 4, .and 6 5]
    outWire := 7 }

/-- Concrete 3-input unsatisfiable succinct 3-CNF circuit (all 8 clauses active, including
`(x₀ ∨ x₀ ∨ x₀)` and `(¬x₀ ∨ ¬x₀ ∨ ¬x₀)`). -/
def py86WitnessUnsat3Circ : SuccCircuit :=
  { numInputs := 3, gates := [.const true], outWire := 0 }

/-- **Witness 1 (`py86_witness_succinct_3sat_sat_unsat`):**
Kernel-checked `decide` witness verifying `Succinct3SAT` accepts `py86WitnessSat3Circ` and rejects
`py86WitnessUnsat3Circ`. -/
theorem py86_witness_succinct_3sat_sat_unsat :
    Succinct3SAT (encodeSuccCircuit py86WitnessSat3Circ) = true ∧
    Succinct3SAT (encodeSuccCircuit py86WitnessUnsat3Circ) = false := by
  decide

/-- Concrete projection pair `(addr, mode)` reversing 2-bit addresses and negating bit values. -/
def py86WitnessProjAddr : MultiSuccCircuit :=
  { numInputs := 2, gates := [.input 0, .input 1], outWires := [1, 0] }

/-- Concrete mode circuit outputting `(false, true)` (`projBit false true b = !b`). -/
def py86WitnessProjMode : MultiSuccCircuit :=
  { numInputs := 2, gates := [.const false, .const true], outWires := [0, 1] }

/-- Concrete 2-input base circuit computing `x₀ ∧ x₁`. -/
def py86WitnessBaseCirc : SuccCircuit :=
  { numInputs := 2, gates := [.input 0, .input 1, .and 0 1], outWire := 2 }

/-- **Witness 2 (`py86_witness_projection_transfer_composition`):**
Kernel-checked `decide` witness verifying exact agreement between expanding
`composeProjectionCircuit` and applying `projEval` to `expandTable`, plus concrete Stockmeyer
`indSetEdgeKind` gadget checks. -/
theorem py86_witness_projection_transfer_composition :
    expandTable (composeProjectionCircuit py86WitnessBaseCirc
      py86WitnessProjAddr py86WitnessProjMode) =
      projEval py86WitnessProjAddr py86WitnessProjMode (expandTable py86WitnessBaseCirc) ∧
    indSetEdgeKind 1 0 1 = 1 ∧ indSetEdgeKind 1 3 4 = 2 := by
  decide

/-- Concrete 3-input `CircuitSAT` (`SuccinctLang nonEmptyLang`) satisfiable witness
(`x₀ ∧ x₁ ∧ ¬x₂`). -/
def py86WitnessCircSatTrue : SuccCircuit :=
  { numInputs := 3
    gates := [.input 0, .input 1, .input 2, .not 2, .and 0 1, .and 4 3]
    outWire := 5 }

/-- Concrete 3-input unsatisfiable `CircuitSAT` witness (`x₀ ∧ ¬x₀`). -/
def py86WitnessCircSatFalse : SuccCircuit :=
  { numInputs := 3, gates := [.input 0, .not 0, .and 0 1], outWire := 2 }

/-- **Witness 3 (`py86_witness_succinct_nonempty_circuitsat`):**
Kernel-checked `decide` witness verifying `SuccinctLang nonEmptyLang` acts as `CircuitSAT` on
concrete 3-input circuits. -/
theorem py86_witness_succinct_nonempty_circuitsat :
    SuccinctLang nonEmptyLang (encodeSuccCircuit py86WitnessCircSatTrue) = true ∧
    SuccinctLang nonEmptyLang (encodeSuccCircuit py86WitnessCircSatFalse) = false := by
  decide

/-- **Witness 4 (`py86_witness_succinct_edge01_single_eval`):**
Kernel-checked `decide` witness verifying `SuccinctLang edge01Lang` matches a single evaluation at
`bitsOfNat 2 1` (`[true, false]`). -/
theorem py86_witness_succinct_edge01_single_eval :
    SuccinctLang edge01Lang (encodeSuccCircuit py86WitnessBaseCirc) = false ∧
    SuccinctLang edge01Lang (encodeSuccCircuit
      { numInputs := 2, gates := [.input 0], outWire := 0 }) = true ∧
    evalSuccCircuit { numInputs := 2, gates := [.input 0], outWire := 0 } (bitsOfNat 2 1) = true := by
  decide

/-- Concrete `k = 2` (6-input, 4-gate) `SuccinctCVP` witness: gates `0..2` are `const false` and
gate `3` has `(op0, op1) = (true, false)` (`NOT` of gate `0`), so gate `3` evaluates to `true`. -/
def py86WitnessCvpTrue : SuccCircuit :=
  { numInputs := 6
    gates := [.input 0, .input 1, .input 2, .input 3, .input 4, .input 5,
      .not 0, .not 1, .not 2, .not 3,
      .and 6 7, .and 10 8, .and 11 9, .and 12 4, .and 13 5]
    outWire := 14 }

/-- **Witness 5 (`py86_witness_succinct_cvp_eval`):**
Kernel-checked `decide` witness verifying `SuccinctCVP` evaluates `py86WitnessCvpTrue` to `true`
and the constant-false 6-input circuit to `false`. -/
theorem py86_witness_succinct_cvp_eval :
    SuccinctCVP (encodeSuccCircuit py86WitnessCvpTrue) = true ∧
    SuccinctCVP (encodeSuccCircuit (constFalseCircuit 6)) = false := by
  decide

end PNP.PY86SharpnessAndWitnessTheorem
