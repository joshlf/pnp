/-
Copyright (c) 2026 Josh Liebow-Feeser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PNP.T12ToG1LRNEval

/-!
# Pure `G_0^*` Fixed-Bit-Length Evaluator for `bitNotLenPV1`

Under a fixed highest-bit branch `L ≤ W_c` produced by `gStarB_highestBit_cases`, `bitNotLenPV1 (c, a)`
evaluates bit-by-bit in pure `G_0^*` to `bitNotWordTarget a L j := if j < L then ¬a[j] else ⊥`
without existential cuts or auxiliary induction.

## Contents

1. **Section 1 — Target Specifications & `aSh = shrPV1(shrPV1(cur, c), a)` Evaluator:**
   `bitNotStepTarget`, `bitNotWordTarget`, `bitNotStepTarget_at_L`, and `g0StarB_eval_aSh`.
2. **Section 2 — Parity-Step & Full `LRN` Evaluator for `bitNotLenPV1`:**
   `g0StarB_bitNot_step_zero`, `g0StarB_bitNot_step_eval`, and `g0StarB_bitNotLen_fixedL`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.S12ToG1Star

open PNP.QuantifiedFregeG
open PNP.PV1BoundedArithmetic
open PNP.BussS12Witnessing
open PNP.S12FreeCutElimination
open PNP.KPTStudentTeacherAndT12PLS hiding evalTermPure bitLenTerm bitLen_le_self

/-! ## Section 1: Target Specifications & `aSh` Evaluator -/

/-- Step-`t` bit target `if j < t then ¬a[L - t + j] else ⊥` for `bitNotLenPV1` under `|c| = L`. -/
def bitNotStepTarget {Wa : Nat} (a : BitVecQ Wa) (L t j : Nat) : QForm :=
  if j < t then .neg (bitAt a (L - t + j)) else .bot

/-- Final bit target `if j < L then ¬a[j] else ⊥` for `bitNotLenPV1 (c, a)` under `|c| = L`. -/
def bitNotWordTarget {Wa : Nat} (a : BitVecQ Wa) (L j : Nat) : QForm :=
  if j < L then .neg (bitAt a j) else .bot

/-- At `t = L`, `bitNotStepTarget a L L j` coincides with `bitNotWordTarget a L j`. -/
theorem bitNotStepTarget_at_L {Wa : Nat} (a : BitVecQ Wa) (L j : Nat) :
    bitNotStepTarget a L L j = bitNotWordTarget a L j := by
  simp only [bitNotStepTarget, bitNotWordTarget, Nat.sub_self, Nat.zero_add]

/-- `bitNotStepTarget a L t j` is quantifier-free for atomic `a`. -/
theorem isQFree_bitNotStepTarget {Wa : Nat} {a : BitVecQ Wa} (ha : BitVecAtom a) (L t j : Nat) :
    IsQFree (bitNotStepTarget a L t j) = true := by
  dsimp only [bitNotStepTarget]
  split
  · have h := isQFree_bitAt ha (L - t + j)
    simp only [IsQFree, noQuant, lcQ] at h ⊢
    exact h
  · rfl

/-- `bitNotStepTarget a L t j` has `qSize ≤ 2` for atomic `a`. -/
theorem qSize_bitNotStepTarget_le {Wa : Nat} {a : BitVecQ Wa} (ha : BitVecAtom a) (L t j : Nat) :
    qSize (bitNotStepTarget a L t j) ≤ 2 := by
  dsimp only [bitNotStepTarget]
  split
  · simp only [qSize, qSize_bitAt ha (L - t + j)]
    exact Nat.le_refl 2
  · decide

/-- `bitNotWordTarget a L j` is quantifier-free for atomic `a`. -/
theorem isQFree_bitNotWordTarget {Wa : Nat} {a : BitVecQ Wa} (ha : BitVecAtom a) (L j : Nat) :
    IsQFree (bitNotWordTarget a L j) = true := by
  rw [← bitNotStepTarget_at_L]
  exact isQFree_bitNotStepTarget ha L L j

/-- `bitNotWordTarget a L j` has `qSize ≤ 2` for atomic `a`. -/
theorem qSize_bitNotWordTarget_le {Wa : Nat} {a : BitVecQ Wa} (ha : BitVecAtom a) (L j : Nat) :
    qSize (bitNotWordTarget a L j) ≤ 2 := by
  rw [← bitNotStepTarget_at_L]
  exact qSize_bitNotStepTarget_le ha L L j

/-- Extract sub-circuit extensions from a 2-element `compileCWireFam`. -/
private theorem compileCWireFam2_extends {outWs : Fin 2 → Nat} {c cTot : QCircuit}
    (s : ∀ (j : Fin 2) (c' : QCircuit), c.LogicExtends c' → CWireVec c' (outWs j))
    (hExt : (compileCWireFam c s).circuit.Extends cTot) :
    (s 0 c c.logicExtends_refl).circuit.Extends cTot ∧
      (s 1 (s 0 c c.logicExtends_refl).circuit
        (c.logicExtends_trans (s 0 c c.logicExtends_refl).ext
          (s 0 c c.logicExtends_refl).circuit.logicExtends_refl)).circuit.Extends cTot := by
  dsimp only [compileCWireFam] at hExt
  let r0 := s 0 c c.logicExtends_refl
  let r1 := s 1 r0.circuit (c.logicExtends_trans r0.ext r0.circuit.logicExtends_refl)
  have e1 : r1.circuit.Extends cTot := hExt
  exact ⟨r0.circuit.extends_trans (r0.circuit.extends_of_logicExtends r1.ext) e1, e1⟩

/-- Extract sub-circuit extensions from a 3-element `compileCWireFam`. -/
private theorem compileCWireFam3_extends {outWs : Fin 3 → Nat} {c cTot : QCircuit}
    (s : ∀ (j : Fin 3) (c' : QCircuit), c.LogicExtends c' → CWireVec c' (outWs j))
    (hExt : (compileCWireFam c s).circuit.Extends cTot) :
    let r0 := s 0 c c.logicExtends_refl
    let r1 := s 1 r0.circuit (c.logicExtends_trans r0.ext r0.circuit.logicExtends_refl)
    let r2 := s 2 r1.circuit
      (c.logicExtends_trans r0.ext (r0.circuit.logicExtends_trans r1.ext r1.circuit.logicExtends_refl))
    r0.circuit.Extends cTot ∧ r1.circuit.Extends cTot ∧ r2.circuit.Extends cTot := by
  dsimp only [compileCWireFam] at hExt
  let r0 := s 0 c c.logicExtends_refl
  let r1 := s 1 r0.circuit (c.logicExtends_trans r0.ext r0.circuit.logicExtends_refl)
  let r2 := s 2 r1.circuit
    (c.logicExtends_trans r0.ext (r0.circuit.logicExtends_trans r1.ext r1.circuit.logicExtends_refl))
  have e2 : r2.circuit.Extends cTot := hExt
  have e1 : r1.circuit.Extends cTot :=
    r1.circuit.extends_trans (r1.circuit.extends_of_logicExtends r2.ext) e2
  have e0 : r0.circuit.Extends cTot :=
    r0.circuit.extends_trans (r0.circuit.extends_of_logicExtends r1.ext) e1
  exact ⟨e0, e1, e2⟩

/-- Truth-table polarity transfer `(u ↔ v), (v ↔ ⊥) ⊢ (u ↔ ⊥)`. -/
private theorem iff_bot_trans_valid :
    boolSeqValidAll (k := 2)
      [BoolForm.iff (.var 0) (.var 1), BoolForm.iff (.var 1) .bot]
      [BoolForm.iff (.var 0) .bot] = true := by
  decide

/-- Truth-table polarity transfer `(u ↔ v), (v ↔ ⊤) ⊢ (u ↔ ⊤)`. -/
private theorem iff_top_trans_valid :
    boolSeqValidAll (k := 2)
      [BoolForm.iff (.var 0) (.var 1), BoolForm.iff (.var 1) .top]
      [BoolForm.iff (.var 0) .top] = true := by
  decide

/-- Truth-table symmetric constant-false flip `(z ↔ ⊥) ⊢ (⊥ ↔ z)`. -/
private theorem bot_iff_of_iff_bot_valid :
    boolSeqValidAll (k := 1)
      [BoolForm.iff (.var 0) .bot]
      [BoolForm.iff .bot (.var 0)] = true := by
  decide

/-- Truth-table bit-0 parity contradiction `(x0 ↔ a), a, (z0 ↔ ⊥), (x0 ↔ z0) ⊢ ⊥`. -/
private theorem eq0_contra_valid :
    boolSeqValidAll (k := 3)
      [BoolForm.iff (.var 0) (.var 1),
       .var 1,
       BoolForm.iff (.var 2) .bot,
       BoolForm.iff (.var 0) (.var 2)]
      [] = true := by
  decide

/-- Truth-table negation-to-false biconditional `¬p ⊢ (p ↔ ⊥)`. -/
private theorem neg_to_iff_bot_valid :
    boolSeqValidAll (k := 1)
      [.neg (.var 0)]
      [BoolForm.iff (.var 0) .bot] = true := by
  decide

/-- Truth-table affirmation-to-true biconditional `p ⊢ (p ↔ ⊤)`. -/
private theorem pos_to_iff_top_valid :
    boolSeqValidAll (k := 1)
      [.var 0]
      [BoolForm.iff (.var 0) .top] = true := by
  decide

/-- Truth-table bit-0 equality when `¬a`: `(x0 ↔ a), ¬a, (z0 ↔ ⊥) ⊢ (x0 ↔ z0)`. -/
private theorem eq0_of_neg_valid :
    boolSeqValidAll (k := 3)
      [BoolForm.iff (.var 0) (.var 1),
       .neg (.var 1),
       BoolForm.iff (.var 2) .bot]
      [BoolForm.iff (.var 0) (.var 2)] = true := by
  decide

/-- Truth-table ite-true selection `(out ↔ ite z s0 s1), z, (s0 ↔ ⊥), a ⊢ (out ↔ ¬a)`. -/
private theorem ite_true_pos_valid :
    boolSeqValidAll (k := 5)
      [BoolForm.iff (.var 0) (qIteBF (.var 1) (.var 2) (.var 3)),
       .var 1,
       BoolForm.iff (.var 2) .bot,
       .var 4]
      [BoolForm.iff (.var 0) (.neg (.var 4))] = true := by
  decide

/-- Truth-table ite-false selection `(out ↔ ite z s0 s1), ¬z, (s1 ↔ ⊤), ¬a ⊢ (out ↔ ¬a)`. -/
private theorem ite_false_neg_valid :
    boolSeqValidAll (k := 5)
      [BoolForm.iff (.var 0) (qIteBF (.var 1) (.var 2) (.var 3)),
       .neg (.var 1),
       BoolForm.iff (.var 3) .top,
       .neg (.var 4)]
      [BoolForm.iff (.var 0) (.neg (.var 4))] = true := by
  decide

/-- Truth-table symmetric equality `(a ↔ t), (b ↔ t) ⊢ (a ↔ b)`. -/
private theorem iff_same_rhs_valid :
    boolSeqValidAll (k := 3)
      [BoolForm.iff (.var 0) (.var 2), BoolForm.iff (.var 1) (.var 2)]
      [BoolForm.iff (.var 0) (.var 1)] = true := by
  decide

/-- Inner `aSh = shrPV1(shrPV1(cur, c), a)` sub-function inside `bitNotLenPV1`. -/
private def bitNotAShFunc : PV1Func false 4 :=
  .comp shrPV1 (vec2 (.comp shrPV1 (vec2 (.proj 0) (.proj 2))) (.proj 3))

/-- Inner `isEven = eqB(aSh, s0(half(aSh)))` sub-function inside `bitNotLenPV1`. -/
private def bitNotIsEvenFunc : PV1Func false 4 :=
  .comp .eqB (vec2 bitNotAShFunc (.comp .s0 (vec1 (.comp .half (vec1 bitNotAShFunc)))))

/-- Inner `step = cond(isEven, s1(prev), s0(prev))` sub-function inside `bitNotLenPV1`. -/
private def bitNotStepFunc : PV1Func false 4 :=
  .comp .cond (vec3 bitNotIsEvenFunc (.comp .s1 (vec1 (.proj 1))) (.comp .s0 (vec1 (.proj 1))))

/-- Accumulate `qIff (.fvar (b + remW ⟨m, hm⟩)) .bot` for `m ∈ [L - t1, Wrem)` from `shrWordTarget cV`. -/
private def g0StarB_rem_hiBot {Wrem Wc : Nat} (hWrem : Wrem = Wc)
    (remW : Fin Wrem → Nat) (cW : Fin Wc → Nat)
    (L t1 : Nat) (_hL : L ≤ Wc) (_ht1L : t1 ≤ L)
    (BCont : Nat) {b : Nat} {Γ Δ : List QForm}
    (hHiBotC : ∀ m (hm : m < Wc), L ≤ m → qIff (.fvar (b + cW ⟨m, hm⟩)) .bot ∈ Γ)
    (hRemSpec : ∀ j < Wc + Wc + 2,
      targetSpec (shrWordTarget (circuitBitVec b cW)) t1 (circuitBitVec b remW) j ∈ Γ)
    (dCont : GStarBounded 0
      (accumList (fun m => if hm : m < Wrem then
        if L - t1 ≤ m then qIff (.fvar (b + remW ⟨m, hm⟩)) .bot else .top else .top) Wrem ++ Γ)
      Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost ((Wrem + 1) * 5200) Γ Δ) := by
  let F : Nat → QForm := fun m =>
    if hm : m < Wrem then
      if L - t1 ≤ m then qIff (.fvar (b + remW ⟨m, hm⟩)) .bot else .top
    else .top
  have hFQF : ∀ m, IsQFree (F m) = true := fun m => by
    by_cases hm : m < Wrem <;> by_cases hGe : L - t1 ≤ m <;>
      simp only [F, hm, hGe, ↓reduceDIte, ↓reduceIte] <;> rfl
  have hFSz : ∀ m < Wrem, qSize (F m) ≤ 7 := fun m _ => by
    by_cases hm : m < Wrem <;> by_cases hGe : L - t1 ≤ m <;>
      simp only [F, hm, hGe, ↓reduceDIte, ↓reduceIte, qIff, qSize] <;> decide
  refine (g0StarBAccumCuts F hFQF 5000 7 BCont Wrem hFSz
    (fun m hm => by
      let Γm := accumList F m ++ Γ
      if hGe : L - t1 ≤ m then
        have hF : F m = qIff (.fvar (b + remW ⟨m, hm⟩)) .bot := by
          dsimp only [F]; simp only [hm, hGe, ↓reduceDIte, ↓reduceIte]
        rw [hF]
        have hmN : m < Wc + Wc + 2 := by omega
        have hSpec := hRemSpec m hmN
        if hmt : m + t1 < Wc then
          have hSpec' : qIff (.fvar (b + remW ⟨m, hm⟩)) (.fvar (b + cW ⟨m + t1, hmt⟩)) ∈ Γ := by
            simpa only [targetSpec, shrWordTarget, bitAt, circuitBitVec, hm, hmt, ↓reduceDIte]
              using hSpec
          have hCBot := hHiBotC (m + t1) hmt (by omega)
          exact ((g0StarBRule (k := 2) ![.fvar (b + remW ⟨m, hm⟩), .fvar (b + cW ⟨m + t1, hmt⟩)]
            (fun r => by
              match r with
              | ⟨0, _⟩ => rfl
              | ⟨1, _⟩ => rfl
              | ⟨_ + 2, h⟩ => nomatch h)
            [BoolForm.iff (.var 0) (.var 1), BoolForm.iff (.var 1) .bot]
            (BoolForm.iff (.var 0) .bot) Γm Δ iff_bot_trans_valid
            (fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl
              · exact List.mem_append_right _ hSpec'
              · exact List.mem_append_right _ hCBot)
            1 (Nat.le_refl 1)
            (fun r => by
              match r with
              | ⟨0, _⟩ => exact Nat.le_refl 1
              | ⟨1, _⟩ => exact Nat.le_refl 1
              | ⟨_ + 2, h⟩ => nomatch h)
            (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
            ⟨(fun g hg => by
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
              rcases hg with rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl),
             Nat.le_of_ble_eq_true rfl⟩).castHeadR rfl).mono (polyCost_mono (by decide) Γm Δ)
        else
          have hSpec' : qIff (.fvar (b + remW ⟨m, hm⟩)) .bot ∈ Γ := by
            simpa only [targetSpec, shrWordTarget, bitAt, circuitBitVec, hm, hmt, ↓reduceDIte]
              using hSpec
          exact g0StarB_mem_qFree rfl (by simp only [qIff, qSize]; decide)
            (List.mem_append_right _ hSpec')
      else
        have hF : F m = .top := by
          dsimp only [F]; simp only [hm, hGe, ↓reduceDIte, ↓reduceIte]
        rw [hF]
        exact (g0StarB_topR Γm Δ).mono (polyCost_mono (by decide) Γm Δ))
    dCont).mono (Nat.add_le_add_left (polyCost_mono (by
      have hSplit : (Wrem + 1) * 5200 = Wrem * 5200 + 5200 := by
        rw [Nat.add_mul Wrem 1, Nat.one_mul]
      rw [hSplit, Nat.add_assoc (Wrem * _)]
      exact Nat.add_le_add (Nat.mul_le_mul_left Wrem (by decide)) (by decide)) Γ Δ) BCont)

/-- Monotonicity of `n ↦ n^6 * C` for `a ≤ b`. -/
private theorem pow6_mul_mono {a b : Nat} (h : a ≤ b) (C : Nat) :
    a * a * a * a * a * a * C ≤ b * b * b * b * b * b * C :=
  Nat.mul_le_mul_right C
    (Nat.mul_le_mul
      (Nat.mul_le_mul
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h h) h) h) h) h)

/-- Pure `Nat` budget envelope for `g0StarB_eval_aSh` (`S := 2 * Wc + Wa + 6`). -/
private theorem eval_aSh_arith (Wc Wa : Nat) :
    ((Wc + Wc + 4) * (Wc + Wc + 4) * (Wc + Wc + 4) *
      (Wc + Wc + 4) * (Wc + Wc + 4) * (Wc + Wc + 4) * 5000000 +
      ((Wc + 1) * 5200 +
        ((2 * 4000 + 7 + 3) +
          (Wc + Wa + 4) * (Wc + Wa + 4) * (Wc + Wa + 4) *
            (Wc + Wa + 4) * (Wc + Wa + 4) * (Wc + Wa + 4) * 5000000 +
          1 + 7 + (Wa + Wc + 2) + (Wa + Wc + 2) * 9 + 32) +
        Wc + Wc * 7 + (Wa + Wc + 2) + (Wa + Wc + 2) * 9 + 32) +
      (Wc + Wc + 2) + (Wc + Wc + 2) * 9 + (Wa + Wc + 2) + (Wa + Wc + 2) * 9 + 32) ≤
    (2 * Wc + Wa + 6) * (2 * Wc + Wa + 6) * (2 * Wc + Wa + 6) *
      (2 * Wc + Wa + 6) * (2 * Wc + Wa + 6) * (2 * Wc + Wa + 6) * 12000000 := by
  let S := 2 * Wc + Wa + 6
  have hS1 : 1 ≤ S := by omega
  have hS5 : 1 ≤ S * S * S * S * S :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hS1 hS1) hS1) hS1) hS1
  have h1 : (Wc + Wc + 4) * (Wc + Wc + 4) * (Wc + Wc + 4) *
      (Wc + Wc + 4) * (Wc + Wc + 4) * (Wc + Wc + 4) * 5000000 ≤
      (S * S * S * S * S * S) * 5000000 :=
    pow6_mul_mono (by dsimp only [S]; omega) 5000000
  have h2 : (Wc + Wa + 4) * (Wc + Wa + 4) * (Wc + Wa + 4) *
      (Wc + Wa + 4) * (Wc + Wa + 4) * (Wc + Wa + 4) * 5000000 ≤
      (S * S * S * S * S * S) * 5000000 :=
    pow6_mul_mono (by dsimp only [S]; omega) 5000000
  have h3 : (Wc + 1) * 5200 + (2 * 4000 + 7 + 3) +
      (1 + 7 + (Wa + Wc + 2) + (Wa + Wc + 2) * 9 + 32 +
        Wc + Wc * 7 + (Wa + Wc + 2) + (Wa + Wc + 2) * 9 + 32 +
        (Wc + Wc + 2) + (Wc + Wc + 2) * 9 + (Wa + Wc + 2) + (Wa + Wc + 2) * 9 + 32) ≤
      (S * S * S * S * S * S) * 2000000 := by
    have ha : (Wc + 1) * 5200 ≤ S * 5200 :=
      Nat.mul_le_mul_right 5200 (by dsimp only [S]; omega)
    have hb : (2 * 4000 + 7 + 3) ≤ S * 8100 := by
      have hm := Nat.mul_le_mul_right 8100 hS1
      rw [Nat.one_mul] at hm
      exact Nat.le_trans (by decide : 2 * 4000 + 7 + 3 ≤ 8100) hm
    have hc : 1 + 7 + (Wa + Wc + 2) + (Wa + Wc + 2) * 9 + 32 +
        Wc + Wc * 7 + (Wa + Wc + 2) + (Wa + Wc + 2) * 9 + 32 +
        (Wc + Wc + 2) + (Wc + Wc + 2) * 9 + (Wa + Wc + 2) + (Wa + Wc + 2) * 9 + 32 ≤
        S * 1000 := by
      have hSmall : 1 + 7 + (Wa + Wc + 2) + (Wa + Wc + 2) * 9 + 32 +
          Wc + Wc * 7 + (Wa + Wc + 2) + (Wa + Wc + 2) * 9 + 32 +
          (Wc + Wc + 2) + (Wc + Wc + 2) * 9 + (Wa + Wc + 2) + (Wa + Wc + 2) * 9 + 32 ≤
          S * 40 := by dsimp only [S]; omega
      exact Nat.le_trans hSmall (Nat.mul_le_mul_left S (by decide))
    have hs := Nat.add_le_add (Nat.add_le_add ha hb) hc
    rw [← Nat.mul_add S, ← Nat.mul_add S] at hs
    have hSLift : S * 20000 ≤ (S * S * S * S * S * S) * 2000000 := by
      have hm := Nat.mul_le_mul_left S hS5
      rw [Nat.mul_one] at hm
      have hS6Eq : S * (S * S * S * S * S) = S * S * S * S * S * S := by
        simp only [Nat.mul_assoc]
      rw [hS6Eq] at hm
      exact Nat.le_trans (Nat.mul_le_mul_left S (by decide : 20000 ≤ 2000000))
        (Nat.mul_le_mul_right 2000000 hm)
    exact Nat.le_trans hs
      (Nat.le_trans (Nat.mul_le_mul_left S (by decide : 5200 + 8100 + 1000 ≤ 20000)) hSLift)
  have hReBig : ∀ p1 b1 b2 p2 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : Nat,
      (p1 + (b1 + (b2 + p2 + c1 + c2 + c3 + c4 + c5) + c6 + c7 + c8 + c9 + c10) +
        c11 + c12 + c13 + c14 + c15) =
      (p1 + p2) + (b1 + b2 +
        (c1 + c2 + c3 + c4 + c5 + c6 + c7 + c8 + c9 + c10 + c11 + c12 + c13 + c14 + c15)) := by
    intro p1 b1 b2 p2 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15; omega
  rw [hReBig
    ((Wc + Wc + 4) * (Wc + Wc + 4) * (Wc + Wc + 4) *
      (Wc + Wc + 4) * (Wc + Wc + 4) * (Wc + Wc + 4) * 5000000)
    ((Wc + 1) * 5200) (2 * 4000 + 7 + 3)
    ((Wc + Wa + 4) * (Wc + Wa + 4) * (Wc + Wa + 4) *
      (Wc + Wa + 4) * (Wc + Wa + 4) * (Wc + Wa + 4) * 5000000)
    1 7 (Wa + Wc + 2) ((Wa + Wc + 2) * 9) 32
    Wc (Wc * 7) (Wa + Wc + 2) ((Wa + Wc + 2) * 9) 32
    (Wc + Wc + 2) ((Wc + Wc + 2) * 9) (Wa + Wc + 2) ((Wa + Wc + 2) * 9) 32]
  have hAll := Nat.add_le_add (Nat.add_le_add h1 h2) h3
  rw [← Nat.mul_add (S * S * S * S * S * S), ← Nat.mul_add (S * S * S * S * S * S)] at hAll
  exact Nat.le_trans hAll (Nat.mul_le_mul_left _ (by decide))

/-- Evaluate `bitNotAShFunc = shrPV1(shrPV1(cur, c), a)` under `|c| = L` and `|cur| = t1 ≤ L`. -/
private def g0StarB_eval_aSh {Wprev : Nat} {c₀ cTot : QCircuit} {ws : Fin 2 → Nat}
    {iw : ∀ i : Fin 4,
      Fin (consBounds (ws 0) (consBounds Wprev (consBounds (ws 0) (fun _ : Fin 1 => ws 1))) i) → Nat}
    (hiw : ∀ i j, iw i j < c₀.size)
    (curW cW : Fin (ws 0) → Nat) (aW : Fin (ws 1) → Nat)
    (h0 : iw 0 = curW) (h2 : iw 2 = cW) (h3 : iw 3 = aW)
    (L t1 : Nat) (hL : L ≤ ws 0) (ht1L : t1 ≤ L) (ht1Pos : 0 < t1)
    (hExt : (compileFuncCore bitNotAShFunc c₀ iw hiw).circuit.Extends cTot)
    (BCont : Nat) {b : Nat} {Γ Δ : List QForm}
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (hHiBotC : ∀ m (hm : m < ws 0), L ≤ m → qIff (.fvar (b + cW ⟨m, hm⟩)) .bot ∈ Γ)
    (hTopLC : ∀ (hPos : 0 < L),
      qIff (.fvar (b + cW ⟨L - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hPos Nat.one_pos) hL⟩)) .top ∈ Γ)
    (hHiBotCur : ∀ m (hm : m < ws 0), t1 ≤ m → qIff (.fvar (b + curW ⟨m, hm⟩)) .bot ∈ Γ)
    (hTopCur : qIff (.fvar (b + curW
      ⟨t1 - 1, Nat.lt_of_lt_of_le (Nat.sub_lt ht1Pos Nat.one_pos) (Nat.le_trans ht1L hL)⟩)) .top ∈ Γ)
    (dCont : GStarBounded 0
      (accumList (targetSpec (shrWordTarget (circuitBitVec b aW)) (L - t1)
        (circuitBitVec b (compileFuncCore bitNotAShFunc c₀ iw hiw).wires))
        (ws 1 + Nat.max (ws 0) (ws 0) + 2) ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ
      (BCont + polyCost
        ((2 * ws 0 + ws 1 + 6) * (2 * ws 0 + ws 1 + 6) * (2 * ws 0 + ws 1 + 6) *
          (2 * ws 0 + ws 1 + 6) * (2 * ws 0 + ws 1 + 6) * (2 * ws 0 + ws 1 + 6) * 12000000)
        Γ Δ) := by
  let Wc := ws 0
  let Wa := ws 1
  let Wrem := Nat.max Wc Wc
  have hWrem : Wrem = Wc := nat_max_self Wc
  let sASh : ∀ (j : Fin 2) (c' : QCircuit), c₀.LogicExtends c' →
      CWireVec c' (funcOutWidth (vec2 (.comp shrPV1 (vec2 (.proj 0) (.proj 2))) (.proj 3) j)
        (consBounds Wc (consBounds Wprev (consBounds Wc (fun _ : Fin 1 => Wa))))) :=
    fun j c' he =>
      let hSz := c₀.size_le_of_extends (c₀.extends_of_logicExtends he)
      compileFuncCore (vec2 (.comp shrPV1 (vec2 (.proj 0) (.proj 2))) (.proj 3) j) c' iw
        (fun i r => Nat.lt_of_lt_of_le (hiw i r) hSz)
  let rFam := compileCWireFam c₀ sASh
  let rAShOut := compileFunc rFam.circuit (shrPV1 (b := false)) rFam.wires rFam.lt
  have eAShOut : rAShOut.circuit.Extends cTot := hExt
  have eFam : rFam.circuit.Extends cTot :=
    rFam.circuit.extends_trans (rFam.circuit.extends_of_logicExtends rAShOut.ext) eAShOut
  have hFamExt := compileCWireFam2_extends sASh eFam
  let sRemArgs : ∀ (j : Fin 2) (c' : QCircuit), c₀.LogicExtends c' →
      CWireVec c' (funcOutWidth (vec2 (.proj 0) (.proj 2) j)
        (consBounds Wc (consBounds Wprev (consBounds Wc (fun _ : Fin 1 => Wa))))) :=
    fun j c' he =>
      let hSz := c₀.size_le_of_extends (c₀.extends_of_logicExtends he)
      compileFuncCore (vec2 (.proj 0) (.proj 2) j) c' iw
        (fun i r => Nat.lt_of_lt_of_le (hiw i r) hSz)
  let rRemArgs := compileCWireFam c₀ sRemArgs
  let rRem := compileFunc rRemArgs.circuit (shrPV1 (b := false)) rRemArgs.wires rRemArgs.lt
  have eRem : rRem.circuit.Extends cTot := hFamExt.1
  have hRemArgs0 : rRemArgs.wires 0 = curW := by
    dsimp only [rRemArgs, sRemArgs, compileCWireFam, vec2, compileFuncCore]
    exact h0
  have hRemArgs1 : rRemArgs.wires 1 = cW := by
    dsimp only [rRemArgs, sRemArgs, compileCWireFam, vec2, compileFuncCore]
    exact h2
  have hFam0 : rFam.wires 0 = rRem.wires := rfl
  have hFam1 : rFam.wires 1 = aW := by
    dsimp only [rFam, sASh, compileCWireFam, vec2, compileFuncCore]
    exact h3
  let E_rem := accumList (targetSpec (shrWordTarget (circuitBitVec b (rRemArgs.wires 1))) t1
    (circuitBitVec b rRem.wires)) (Wc + Wc + 2)
  let F_bot : Nat → QForm := fun m =>
    if hm : m < Wrem then
      if L - t1 ≤ m then qIff (.fvar (b + rRem.wires ⟨m, hm⟩)) .bot else .top
    else .top
  let E_bot := accumList F_bot Wrem
  let E_out := accumList (targetSpec (shrWordTarget (circuitBitVec b (rFam.wires 1))) (L - t1)
    (circuitBitVec b rAShOut.wires)) (Wa + Wrem + 2)
  have hERemLen : E_rem.length ≤ Wc + Wc + 2 := Nat.le_of_eq (accumList_length _ _)
  have hERemSz : qListSize E_rem ≤ (Wc + Wc + 2) * 9 :=
    qListSize_accumList_le _ 9 _
      (fun j _ => qSize_targetSpec_le
        (qSize_shrWordTarget_le (bitVecAtom_circuitBitVec b _)) t1
        (bitVecAtom_circuitBitVec b _) j)
  have hEBotLen : E_bot.length ≤ Wc := by
    dsimp only [E_bot]
    rw [accumList_length]
    exact Nat.le_of_eq hWrem
  have hEBotSz : qListSize E_bot ≤ Wc * 7 := by
    dsimp only [E_bot]
    have hq := qListSize_accumList_le F_bot 7 Wrem (fun m _ => by
      by_cases hm : m < Wrem <;> by_cases hGe : L - t1 ≤ m <;>
        simp only [F_bot, hm, hGe, ↓reduceDIte, ↓reduceIte, qIff, qSize] <;> decide)
    exact Nat.le_trans hq (Nat.le_of_eq (congrArg (· * 7) hWrem))
  have hEOutLen : E_out.length ≤ Wa + Wc + 2 := by
    dsimp only [E_out]
    rw [accumList_length]
    exact Nat.le_of_eq (by rw [hWrem])
  have hEOutSz : qListSize E_out ≤ (Wa + Wc + 2) * 9 := by
    dsimp only [E_out]
    have hq := qListSize_accumList_le
      (targetSpec (shrWordTarget (circuitBitVec b (rFam.wires 1))) (L - t1)
        (circuitBitVec b rAShOut.wires))
      9 (Wa + Wrem + 2)
      (fun j _ => qSize_targetSpec_le
        (qSize_shrWordTarget_le (bitVecAtom_circuitBitVec b (rFam.wires 1))) (L - t1)
        (bitVecAtom_circuitBitVec b rAShOut.wires) j)
    exact Nat.le_trans hq (Nat.le_of_eq (by rw [hWrem]))
  have dCont' : GStarBounded 0 (E_out ++ Γ) Δ BCont := by
    dsimp only [E_out, rAShOut, rFam]
    rw [hFam1]
    exact dCont
  let Krem := L - t1
  have hKrem : Krem ≤ Wrem := by rw [hWrem]; omega
  let qTopRem : QForm :=
    if hPosR : 0 < Krem then
      qIff (.fvar (b + rRem.wires
        ⟨Krem - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hPosR Nat.one_pos) hKrem⟩)) .top
    else .top
  have hQTopQF : IsQFree qTopRem = true := by
    dsimp only [qTopRem]; split <;> rfl
  have hQTopSz : qSize qTopRem ≤ 7 := by
    dsimp only [qTopRem]; split
    · simp only [qIff, qSize]; decide
    · decide
  let dAll := g0StarB_pipe_ctx (E₁ := E_rem) (E₂ := E_out)
    hERemLen hERemSz hEOutLen hEOutSz
    (fun B1 d1 => g0StarB_shrPV1_fixedK rRemArgs.wires rRemArgs.lt t1 (Nat.le_trans ht1L hL)
      eRem B1 hDef
      (fun m hm htm => by rw [hRemArgs0]; exact hHiBotCur m hm htm)
      (fun _ => by rw [hRemArgs0]; exact hTopCur)
      d1)
    (fun B2 d2 => g0StarB_pipe_ctx (Γ := E_rem ++ Γ) (E₁ := E_bot) (E₂ := E_out)
      hEBotLen hEBotSz hEOutLen hEOutSz
      (fun B3 d3 => g0StarB_rem_hiBot hWrem rRem.wires cW L t1 hL ht1L B3
        (fun m hm hLm => List.mem_append_right _ (hHiBotC m hm hLm))
        (fun j hj => by
          rw [← hRemArgs1]
          exact List.mem_append_left Γ (mem_accumList_of_lt _ hj))
        d3)
      (fun B4 d4 => g0StarB_pipe_ctx (Γ := E_bot ++ (E_rem ++ Γ)) (E₁ := [qTopRem]) (E₂ := E_out)
        (K₁ := 1) (Q₁ := 7) (by simp)
        (by simp only [qListSize]; omega) hEOutLen hEOutSz
        (fun B5 d5 => g0StarB_cut1_ctx (Pstep := 4000) qTopRem hQTopQF hQTopSz
          (by
            let Γ4 := E_bot ++ (E_rem ++ Γ)
            if hPosR : 0 < Krem then
              have hQT : qTopRem = qIff (.fvar (b + rRem.wires
                  ⟨Krem - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hPosR Nat.one_pos) hKrem⟩)) .top := by
                dsimp only [qTopRem]; simp only [hPosR, ↓reduceDIte]
              rw [hQT]
              have hPosL : 0 < L := by omega
              have hkLtRem : Krem - 1 < Wrem :=
                Nat.lt_of_lt_of_le (Nat.sub_lt hPosR Nat.one_pos) hKrem
              have hkN : Krem - 1 < Wc + Wc + 2 := by omega
              have hSumEq : (Krem - 1) + t1 = L - 1 := by dsimp only [Krem]; omega
              have hL1Lt : (Krem - 1) + t1 < Wc := by omega
              have hSpecMem : targetSpec (shrWordTarget (circuitBitVec b (rRemArgs.wires 1))) t1
                  (circuitBitVec b rRem.wires) (Krem - 1) ∈ Γ4 :=
                List.mem_append_right E_bot (List.mem_append_left Γ (mem_accumList_of_lt _ hkN))
              have hSpecEq : targetSpec (shrWordTarget (circuitBitVec b (rRemArgs.wires 1))) t1
                  (circuitBitVec b rRem.wires) (Krem - 1) =
                  qIff (.fvar (b + rRem.wires ⟨Krem - 1, hkLtRem⟩))
                    (.fvar (b + cW ⟨(Krem - 1) + t1, hL1Lt⟩)) := by
                have hkLtRem' : Krem - 1 < funcOutWidth (shrPV1 (b := false))
                    (fun j => funcOutWidth (vec2 (.proj 0) (.proj 2) j)
                      (consBounds Wc (consBounds Wprev (consBounds Wc (fun _ : Fin 1 => Wa))))) :=
                  hkLtRem
                have hL1Lt' : (Krem - 1) + t1 < funcOutWidth (vec2 (.proj 0) (.proj 2) 1)
                    (consBounds Wc (consBounds Wprev (consBounds Wc (fun _ : Fin 1 => Wa)))) :=
                  hL1Lt
                dsimp only [targetSpec, shrWordTarget, bitAt, circuitBitVec]
                simp only [hkLtRem', hL1Lt', ↓reduceDIte]
                exact congrArg (fun w : Fin Wc → Nat =>
                  qIff (.fvar (b + rRem.wires ⟨Krem - 1, hkLtRem⟩))
                    (.fvar (b + w ⟨(Krem - 1) + t1, hL1Lt⟩))) hRemArgs1
              have hSpec' : qIff (.fvar (b + rRem.wires ⟨Krem - 1, hkLtRem⟩))
                  (.fvar (b + cW ⟨(Krem - 1) + t1, hL1Lt⟩)) ∈ Γ4 := by
                rw [← hSpecEq]; exact hSpecMem
              have hFinC : (⟨(Krem - 1) + t1, hL1Lt⟩ : Fin Wc) =
                  ⟨L - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hPosL Nat.one_pos) hL⟩ :=
                Fin.ext hSumEq
              have hCTop : qIff (.fvar (b + cW ⟨(Krem - 1) + t1, hL1Lt⟩)) .top ∈ Γ4 := by
                rw [hFinC]
                exact List.mem_append_right _ (List.mem_append_right _ (hTopLC hPosL))
              exact ((g0StarBRule (k := 2)
                ![.fvar (b + rRem.wires ⟨Krem - 1, hkLtRem⟩),
                  .fvar (b + cW ⟨(Krem - 1) + t1, hL1Lt⟩)]
                (fun r => by
                  match r with
                  | ⟨0, _⟩ => rfl
                  | ⟨1, _⟩ => rfl
                  | ⟨_ + 2, h⟩ => nomatch h)
                [BoolForm.iff (.var 0) (.var 1), BoolForm.iff (.var 1) .top]
                (BoolForm.iff (.var 0) .top) Γ4 Δ iff_top_trans_valid
                (fun g hg => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                  rcases hg with rfl | rfl
                  · exact hSpec'
                  · exact hCTop)
                1 (Nat.le_refl 1)
                (fun r => by
                  match r with
                  | ⟨0, _⟩ => exact Nat.le_refl 1
                  | ⟨1, _⟩ => exact Nat.le_refl 1
                  | ⟨_ + 2, h⟩ => nomatch h)
                (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
                ⟨(fun g hg => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                  rcases hg with rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl),
                 Nat.le_of_ble_eq_true rfl⟩).castHeadR rfl).mono (polyCost_mono (by decide) Γ4 Δ)
            else
              have hQT : qTopRem = .top := by
                dsimp only [qTopRem]; simp only [hPosR, ↓reduceDIte]
              rw [hQT]
              exact (g0StarB_topR Γ4 Δ).mono (polyCost_mono (by decide) Γ4 Δ))
          (d5.castL (by simp only [List.singleton_append])))
        (fun B6 d6 => g0StarB_shrPV1_fixedK rFam.wires rFam.lt Krem hKrem eAShOut B6
          (fun φ hφ => List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_right _ (hDef φ hφ))))
          (fun m hm hKm => by
            have hm' : m < Wrem := hm
            have hEqF : F_bot m = qIff (.fvar (b + rRem.wires ⟨m, hm'⟩)) .bot := by
              dsimp only [F_bot, Krem] at hKm ⊢
              simp only [hm', hKm, ↓reduceDIte, ↓reduceIte]
            have hMem : F_bot m ∈ [qTopRem] ++ (E_bot ++ (E_rem ++ Γ)) :=
              List.mem_append_right [qTopRem]
                (List.mem_append_left (E_rem ++ Γ) (mem_accumList_of_lt F_bot hm'))
            rw [hEqF] at hMem
            exact hFam0 ▸ hMem)
          (fun hPosR => by
            have hEqQT : qTopRem = qIff (.fvar (b + rRem.wires
                ⟨Krem - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hPosR Nat.one_pos) hKrem⟩)) .top := by
              dsimp only [qTopRem]; simp only [hPosR, ↓reduceDIte]
            have hMem : qIff (.fvar (b + rRem.wires
                ⟨Krem - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hPosR Nat.one_pos) hKrem⟩)) .top ∈
                [qTopRem] ++ (E_bot ++ (E_rem ++ Γ)) :=
              List.mem_append_left _ (List.mem_cons.mpr (Or.inl hEqQT.symm))
            exact hFam0 ▸ hMem)
          d6)
        d4)
      d2)
    dCont'
  refine dAll.mono (Nat.add_le_add_left (polyCost_mono ?_ Γ Δ) BCont)
  have hW0Rem : funcOutWidth (vec2 (.proj 0) (.proj 2) 0)
      (consBounds Wc (consBounds Wprev (consBounds Wc (fun _ : Fin 1 => Wa)))) = Wc := rfl
  have hW1Rem : funcOutWidth (vec2 (.proj 0) (.proj 2) 1)
      (consBounds Wc (consBounds Wprev (consBounds Wc (fun _ : Fin 1 => Wa)))) = Wc := rfl
  have hW0Fam : funcOutWidth (vec2 (.comp shrPV1 (vec2 (.proj 0) (.proj 2))) (.proj 3) 0)
      (consBounds Wc (consBounds Wprev (consBounds Wc (fun _ : Fin 1 => Wa)))) = Wrem := rfl
  have hW1Fam : funcOutWidth (vec2 (.comp shrPV1 (vec2 (.proj 0) (.proj 2))) (.proj 3) 1)
      (consBounds Wc (consBounds Wprev (consBounds Wc (fun _ : Fin 1 => Wa)))) = Wa := rfl
  rw [hW0Rem, hW1Rem, hW0Fam, hW1Fam, hWrem]
  exact eval_aSh_arith (ws 0) (ws 1)

/-! ## Section 2: Parity-Step & Full `LRN` Evaluator for `bitNotLenPV1` -/

/-- Accumulate `k = 0 ↦ ⊤` and `1 ≤ k < max WaM (WaM + 1) ↦ bvBitEq aSh₁V s0EvenV k` from the two
`aSh` evaluations and `rHalfZ ↔ ⊥`. -/
private def g0StarB_bitNot_isEven_hiEq {Wa Wc WaM : Nat} (hWaM : WaM = Wa)
    (aSh₁W aSh₂W : Fin WaM → Nat) (s0EvenW : Fin (WaM + 1) → Nat) (aW : Fin Wa → Nat)
    (rHalfZW ksh BCont : Nat) {b : Nat} {Γ Δ : List QForm}
    (hS0Even : ∀ m (hm : m < WaM) (hm1 : m + 1 < WaM + 1),
      s0EvenW ⟨m + 1, hm1⟩ = shiftRightWires 1 aSh₂W rHalfZW ⟨m, hm⟩)
    (hASh1 : ∀ j < Wa + Wc + 2,
      targetSpec (shrWordTarget (circuitBitVec b aW)) ksh (circuitBitVec b aSh₁W) j ∈ Γ)
    (hASh2 : ∀ j < Wa + Wc + 2,
      targetSpec (shrWordTarget (circuitBitVec b aW)) ksh (circuitBitVec b aSh₂W) j ∈ Γ)
    (hHalfZBot : qIff (.fvar (b + rHalfZW)) .bot ∈ Γ)
    (dCont : GStarBounded 0
      (accumList (fun k => if k = 0 then .top
        else bvBitEq (circuitBitVec b aSh₁W) (circuitBitVec b s0EvenW) k)
        (Nat.max WaM (WaM + 1)) ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ (BCont + polyCost ((Wa + 2) * 5200) Γ Δ) := by
  let aSh₁V := circuitBitVec b aSh₁W
  let aSh₂V := circuitBitVec b aSh₂W
  let s0EvenV := circuitBitVec b s0EvenW
  let aV := circuitBitVec b aW
  have ha1 := bitVecAtom_circuitBitVec b aSh₁W
  have ha2 := bitVecAtom_circuitBitVec b aSh₂W
  have hs0 := bitVecAtom_circuitBitVec b s0EvenW
  have ha := bitVecAtom_circuitBitVec b aW
  let F : Nat → QForm := fun k => if k = 0 then .top else bvBitEq aSh₁V s0EvenV k
  have hFQF : ∀ k, IsQFree (F k) = true := fun k => by
    by_cases hk0 : k = 0 <;> simp only [F, hk0, ↓reduceIte]
    · rfl
    · exact isQFree_bvBitEq ha1 hs0 k
  have hFSz : ∀ k < Nat.max WaM (WaM + 1), qSize (F k) ≤ 7 := fun k _ => by
    by_cases hk0 : k = 0 <;> simp only [F, hk0, ↓reduceIte]
    · decide
    · exact Nat.le_of_eq (qSize_bvBitEq ha1 hs0 k)
  have hNeq : Nat.max WaM (WaM + 1) = Wa + 1 := by
    rw [hWaM]; simp only [Nat.max_def]; split <;> omega
  refine (g0StarBAccumCuts F hFQF 5000 7 BCont (Nat.max WaM (WaM + 1)) hFSz
    (fun k hk => by
      let Γk := accumList F k ++ Γ
      cases k with
      | zero =>
          exact (g0StarB_topR Γk Δ).mono (polyCost_mono (by decide) Γk Δ)
      | succ m =>
          have hm : m < WaM := by rw [hNeq] at hk; omega
          have hm1S : m + 1 < WaM + 1 := Nat.succ_lt_succ hm
          change GStarBounded 0 Γk (bvBitEq aSh₁V s0EvenV (m + 1) :: Δ) (polyCost 5000 Γk Δ)
          if hm1 : m + 1 < WaM then
            have hm1N : m + 1 < Wa + Wc + 2 := by omega
            have hBitS0 : bitAt s0EvenV (m + 1) = bitAt aSh₂V (m + 1) := by
              dsimp only [s0EvenV, aSh₂V, bitAt, circuitBitVec]
              simp only [hm1S, hm1, ↓reduceDIte, hS0Even m hm hm1S]
              dsimp only [shiftRightWires]
              simp only [hm1, ↓reduceDIte]
            dsimp only [bvBitEq]
            rw [hBitS0]
            exact ((g0StarBRule (k := 3)
              ![bitAt aSh₁V (m + 1), bitAt aSh₂V (m + 1), bitAt aV ((m + 1) + ksh)]
              (fun r => by
                match r with
                | ⟨0, _⟩ => exact isQFree_bitAt ha1 (m + 1)
                | ⟨1, _⟩ => exact isQFree_bitAt ha2 (m + 1)
                | ⟨2, _⟩ => exact isQFree_bitAt ha ((m + 1) + ksh)
                | ⟨_ + 3, h⟩ => nomatch h)
              [BoolForm.iff (.var 0) (.var 2), BoolForm.iff (.var 1) (.var 2)]
              (BoolForm.iff (.var 0) (.var 1)) Γk Δ iff_same_rhs_valid
              (fun g hg => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl
                · exact List.mem_append_right _ (hASh1 (m + 1) hm1N)
                · exact List.mem_append_right _ (hASh2 (m + 1) hm1N))
              2 (by decide)
              (fun r => by
                match r with
                | ⟨0, _⟩ => exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt ha1 (m + 1))) (by decide)
                | ⟨1, _⟩ => exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt ha2 (m + 1))) (by decide)
                | ⟨2, _⟩ =>
                    exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt ha ((m + 1) + ksh))) (by decide)
                | ⟨_ + 3, h⟩ => nomatch h)
              (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
              ⟨(fun g hg => by
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
                rcases hg with rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl),
               Nat.le_of_ble_eq_true rfl⟩).castHeadR rfl).mono (polyCost_mono (by decide) Γk Δ)
          else
            have hBitA1 : bitAt aSh₁V (m + 1) = .bot := by
              dsimp only [aSh₁V, bitAt]; simp only [hm1, ↓reduceDIte]
            have hBitS0 : bitAt s0EvenV (m + 1) = .fvar (b + rHalfZW) := by
              dsimp only [s0EvenV, bitAt, circuitBitVec]
              simp only [hm1S, ↓reduceDIte, hS0Even m hm hm1S]
              dsimp only [shiftRightWires]
              simp only [hm1, ↓reduceDIte]
            dsimp only [bvBitEq]
            rw [hBitA1, hBitS0]
            exact ((g0StarBRule (k := 1) ![.fvar (b + rHalfZW)]
              (fun r => by
                match r with
                | ⟨0, _⟩ => rfl
                | ⟨_ + 1, h⟩ => nomatch h)
              [BoolForm.iff (.var 0) .bot] (BoolForm.iff .bot (.var 0)) Γk Δ
              bot_iff_of_iff_bot_valid
              (fun g hg => by
                rcases List.mem_singleton.mp hg with rfl
                exact List.mem_append_right _ hHalfZBot)
              1 (Nat.le_refl 1)
              (fun r => by
                match r with
                | ⟨0, _⟩ => exact Nat.le_refl 1
                | ⟨_ + 1, h⟩ => nomatch h)
              (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
              ⟨(fun g hg => by
                rcases List.mem_singleton.mp hg with rfl
                exact Nat.le_of_ble_eq_true rfl),
               Nat.le_of_ble_eq_true rfl⟩).castHeadR rfl).mono (polyCost_mono (by decide) Γk Δ))
    dCont).mono (Nat.add_le_add_left (polyCost_mono (by
      rw [hNeq]
      have hSplit : (Wa + 2) * 5200 = (Wa + 1) * 5200 + 5200 := by
        show ((Wa + 1) + 1) * 5200 = _
        rw [Nat.add_mul (Wa + 1) 1, Nat.one_mul]
      rw [hSplit, Nat.add_assoc ((Wa + 1) * _)]
      exact Nat.add_le_add (Nat.mul_le_mul_left (Wa + 1) (by decide)) (by decide)) Γ Δ) BCont)

/-- Pure `Nat` budget helper for `g0StarB_bitNot_step_zero` Branch 1a. -/
private theorem bitNot_step_zero_br1a_arith (Wa : Nat) :
    2000 + (Wa + 1) ≤ (Wa + 3) * 25000 ∧
    2000 + (Wa + 1) * 7 ≤ (Wa + 3) * 25000 ∧
    ((Wa + 1 + 1) * 21500 + 21500) + 0 ≤ (Wa + 3) * 25000 ∧
    2000 + ((Wa + 1 + 1) * 21500 + 21500) ≤ (Wa + 3) * 25000 := by
  have h1 : 2000 + (Wa + 1) * 7 ≤ (Wa + 3) * 25000 := by
    have ha : 2000 ≤ 1 * 25000 := by rw [Nat.one_mul]; decide
    have hb : (Wa + 1) * 7 ≤ (Wa + 2) * 25000 :=
      Nat.mul_le_mul (by omega) (by decide)
    have hs := Nat.add_le_add ha hb
    have hEq : 1 * 25000 + (Wa + 2) * 25000 = (Wa + 3) * 25000 := by
      rw [← Nat.add_mul]
      exact congrArg (· * 25000) (by omega)
    rw [hEq] at hs; exact hs
  have h0 : 2000 + (Wa + 1) ≤ (Wa + 3) * 25000 :=
    Nat.le_trans (Nat.add_le_add_left (by omega : Wa + 1 ≤ (Wa + 1) * 7) 2000) h1
  have h3 : 2000 + ((Wa + 1 + 1) * 21500 + 21500) ≤ (Wa + 3) * 25000 := by
    have ha : (Wa + 1 + 1) * 21500 ≤ (Wa + 2) * 25000 :=
      Nat.mul_le_mul (by omega) (by decide)
    have hb : 2000 + 21500 ≤ 1 * 25000 := by rw [Nat.one_mul]; decide
    have hRe : ∀ c1 x c2 : Nat, c1 + (x + c2) = x + (c1 + c2) := by intro c1 x c2; omega
    rw [hRe 2000 ((Wa + 1 + 1) * 21500) 21500]
    have hs := Nat.add_le_add ha hb
    have hEq : (Wa + 2) * 25000 + 1 * 25000 = (Wa + 3) * 25000 := by
      rw [← Nat.add_mul]
    rw [hEq] at hs; exact hs
  have h2 : ((Wa + 1 + 1) * 21500 + 21500) + 0 ≤ (Wa + 3) * 25000 := by
    rw [Nat.add_zero]
    exact Nat.le_trans (Nat.le_add_left _ 2000) h3
  exact ⟨h0, h1, h2, h3⟩

/-- Pure `Nat` budget helper for `g0StarB_bitNot_step_zero`. -/
private theorem bitNot_step_zero_arith (Wa : Nat) :
    8500 +
      ((Wa + 3) * 25000 + 9000 + 1 + 10 +
        (2000 +
          ((Wa + 1 + 1) * 10550 + 10550 +
            (2000 + (1 * 1500 + 3000 + (400 * 2 + 1000) + 2 + 5) + 7 + 5) +
            1 + 5) +
          7 + 5) +
        2 + 10) +
      25 + 5 + 11 + 2 ≤
    (Wa + 3) * 80000 := by
  have hA : (Wa + 3) * 25000 ≤ (Wa + 3) * 25000 := Nat.le_refl _
  have hB : (Wa + 1 + 1) * 10550 ≤ (Wa + 3) * 11000 :=
    Nat.mul_le_mul (by omega) (by decide)
  have hC : 8500 + 9000 + 1 + 10 + 2000 + 10550 +
      ((2000 + (1 * 1500 + 3000 + (400 * 2 + 1000) + 2 + 5) + 7 + 5) +
        1 + 5 + 7 + 5 + 2 + 10 + 25 + 5 + 11 + 2) ≤
      (Wa + 3) * 40000 := by
    have hm := Nat.mul_le_mul_right 40000 (by omega : 1 ≤ Wa + 3)
    rw [Nat.one_mul] at hm
    exact Nat.le_trans (by decide) hm
  have hRe : ∀ k1 p1 k2 k3 p2 k4 k5 : Nat,
      k1 + (p1 + k2 + 1 + 10 + (k3 + (p2 + k4 + k5 + 1 + 5) + 7 + 5) + 2 + 10) +
        25 + 5 + 11 + 2 =
      p1 + p2 + (k1 + k2 + 1 + 10 + k3 + k4 +
        (k5 + 1 + 5 + 7 + 5 + 2 + 10 + 25 + 5 + 11 + 2)) := by
    intro k1 p1 k2 k3 p2 k4 k5; omega
  rw [hRe 8500 ((Wa + 3) * 25000) 9000 2000 ((Wa + 1 + 1) * 10550) 10550
    (2000 + (1 * 1500 + 3000 + (400 * 2 + 1000) + 2 + 5) + 7 + 5)]
  have hs := Nat.add_le_add (Nat.add_le_add hA hB) hC
  rw [← Nat.mul_add (Wa + 3), ← Nat.mul_add (Wa + 3)] at hs
  exact Nat.le_trans hs (Nat.mul_le_mul_left (Wa + 3) (by decide))

/-- Bit-`0` step conclusion `qIff (bitAt outV 0) (.neg aBit)` for `bitNotStepFunc`. -/
private def g0StarB_bitNot_step_zero {Wa WaM Wprev : Nat} (hWaM : WaM = Wa)
    {cEq cZCond cOut cTot : QCircuit}
    (aSh₁W : Fin WaM → Nat) (s0EvenW : Fin (WaM + 1) → Nat)
    (hu0 : ∀ j, aSh₁W j < cEq.size) (hu1 : ∀ j, s0EvenW j < cEq.size)
    (eEq : (addBvEqFlex cEq aSh₁W s0EvenW hu0 hu1).circuit.Extends cTot)
    (isEvenW : Fin 1 → Nat) (hz0 : ∀ j, isEvenW j < cZCond.size)
    (hIsEven0 : isEvenW ⟨0, Nat.zero_lt_one⟩ = (addBvEqFlex cEq aSh₁W s0EvenW hu0 hu1).wire)
    (hIsEvenAll : ∀ r : Fin 1, isEvenW r = (addBvEqFlex cEq aSh₁W s0EvenW hu0 hu1).wire)
    (eZCond : (addIsZero cZCond isEvenW hz0).circuit.Extends cTot)
    (zCondW : Nat) (s0CondW s1CondW : Fin (Wprev + 1) → Nat)
    (hc : zCondW < cOut.size) (hs0 : ∀ j, s0CondW j < cOut.size) (hs1 : ∀ j, s1CondW j < cOut.size)
    (hzCondW : zCondW = (addIsZero cZCond isEvenW hz0).wire)
    (eOut : (addBvIte cOut (Nat.max (Wprev + 1) (Wprev + 1)) zCondW s0CondW s1CondW
      hc hs0 hs1).circuit.Extends cTot)
    (aBit : QForm) (haQF : IsQFree aBit = true) (haSz : qSize aBit ≤ 2)
    {b : Nat} {Γ Δ : List QForm}
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (hHiEq : ∀ k < Nat.max WaM (WaM + 1), k ≠ 0 →
      bvBitEq (circuitBitVec b aSh₁W) (circuitBitVec b s0EvenW) k ∈ Γ)
    (hA0 : qIff (bitAt (circuitBitVec b aSh₁W) 0) aBit ∈ Γ)
    (hS00 : qIff (bitAt (circuitBitVec b s0EvenW) 0) .bot ∈ Γ)
    (hCondS10 : qIff (bitAt (circuitBitVec b s1CondW) 0) .top ∈ Γ)
    (hCondS00 : qIff (bitAt (circuitBitVec b s0CondW) 0) .bot ∈ Γ) :
    GStarBounded 0 Γ
      (qIff (bitAt (circuitBitVec b (addBvIte cOut (Nat.max (Wprev + 1) (Wprev + 1))
        zCondW s0CondW s1CondW hc hs0 hs1).wires) 0) (.neg aBit) :: Δ)
      (polyCost ((Wa + 3) * 80000) Γ Δ) := by
  let aSh₁V := circuitBitVec b aSh₁W
  let s0EvenV := circuitBitVec b s0EvenW
  let s0CondV := circuitBitVec b s0CondW
  let s1CondV := circuitBitVec b s1CondW
  let outV := circuitBitVec b
    (addBvIte cOut (Nat.max (Wprev + 1) (Wprev + 1)) zCondW s0CondW s1CondW hc hs0 hs1).wires
  have ha1 := bitVecAtom_circuitBitVec b aSh₁W
  have hs0E := bitVecAtom_circuitBitVec b s0EvenW
  have hs0C := bitVecAtom_circuitBitVec b s0CondW
  have hs1C := bitVecAtom_circuitBitVec b s1CondW
  have hOutA := bitVecAtom_circuitBitVec b
    (addBvIte cOut (Nat.max (Wprev + 1) (Wprev + 1)) zCondW s0CondW s1CondW hc hs0 hs1).wires
  have hNeq : Nat.max WaM (WaM + 1) = Wa + 1 := by
    rw [hWaM]; simp only [Nat.max_def]; split <;> omega
  let goal := qIff (bitAt outV 0) (.neg aBit)
  have hGoalSz : qSize goal ≤ 11 := by
    dsimp only [goal, outV, qIff]
    simp only [qSize, qSize_bitAt hOutA 0]
    omega
  let qI0 := qIff (bitAt outV 0)
    (qIte (.fvar (b + zCondW)) (bitAt s0CondV 0) (bitAt s1CondV 0))
  have hqI0QF : IsQFree qI0 = true :=
    isQFree_qIff (isQFree_bitAt hOutA 0) (isQFree_qIte rfl (isQFree_bitAt hs0C 0) (isQFree_bitAt hs1C 0))
  have hqI0Sz : qSize qI0 ≤ 25 := by
    dsimp only [qI0, outV, s0CondV, s1CondV, qIff, qIte]
    simp only [qSize, qSize_bitAt hOutA 0, qSize_bitAt hs0C 0, qSize_bitAt hs1C 0]
    decide
  let dI0 := g0StarB_addBvIte_bit
    (Nat.le_max_left (Wprev + 1) (Wprev + 1))
    (Nat.le_max_right (Wprev + 1) (Wprev + 1))
    eOut (Γ := Γ) (Δ := goal :: Δ) hDef 0
  let Γ0 := qI0 :: Γ
  let eqF := QForm.fvar (b + (addBvEqFlex cEq aSh₁W s0EvenW hu0 hu1).wire)
  let zCondF := QForm.fvar (b + (addIsZero cZCond isEvenW hz0).wire)
  -- Branch 1: `aBit :: Γ0 ⊢ goal :: Δ`
  let ΓT := aBit :: Γ0
  let dBr1a : GStarBounded 0 (eqF :: ΓT) (goal :: Δ)
      (polyCost ((Wa + 3) * 25000) (eqF :: ΓT) (goal :: Δ)) := by
    let ΓTE := eqF :: ΓT
    have h0Lt : 0 < Nat.max WaM (WaM + 1) := by rw [hNeq]; exact Nat.zero_lt_succ Wa
    let dContra : GStarBounded 0 (bvEqList aSh₁V s0EvenV ++ ΓTE) (goal :: Δ)
        (polyCost 2000 (bvEqList aSh₁V s0EvenV ++ ΓTE) (goal :: Δ)) :=
      (g0StarBRuleBot (k := 3) ![bitAt aSh₁V 0, aBit, bitAt s0EvenV 0]
        (fun r => by
          match r with
          | ⟨0, _⟩ => exact isQFree_bitAt ha1 0
          | ⟨1, _⟩ => exact haQF
          | ⟨2, _⟩ => exact isQFree_bitAt hs0E 0
          | ⟨_ + 3, h⟩ => nomatch h)
        [BoolForm.iff (.var 0) (.var 1), .var 1,
         BoolForm.iff (.var 2) .bot, BoolForm.iff (.var 0) (.var 2)]
        (bvEqList aSh₁V s0EvenV ++ ΓTE) (goal :: Δ) eq0_contra_valid
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl
          · exact List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hA0)))
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self)
          · exact List.mem_append_right _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hS00)))
          · exact List.mem_append_left _ (mem_accumList_of_lt _ h0Lt))
        2 (by decide)
        (fun r => by
          match r with
          | ⟨0, _⟩ => exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt ha1 0)) (by decide)
          | ⟨1, _⟩ => exact haSz
          | ⟨2, _⟩ => exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hs0E 0)) (by decide)
          | ⟨_ + 3, h⟩ => nomatch h)
        (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl)).mono
        (polyCost_mono (by decide) _ _)
    let dElim := g0StarB_addBvEqFlex_elim eEq (Γ := ΓTE) (Δ := goal :: Δ)
      (polyCost 2000 (bvEqList aSh₁V s0EvenV ++ ΓTE) (goal :: Δ))
      (fun φ hφ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (hDef φ hφ))))
      List.mem_cons_self dContra
    have ⟨hb0, hb1, hb2, hb3⟩ := bitNot_step_zero_br1a_arith Wa
    have hL1 : (bvEqList aSh₁V s0EvenV).length + ([] : List QForm).length ≤ Wa + 1 := by
      simp only [bvEqList, bvEqListN, accumList_length, List.length_nil, Nat.add_zero]
      exact Nat.le_of_eq hNeq
    have hQ1 : qListSize (bvEqList aSh₁V s0EvenV) + qListSize [] ≤ (Wa + 1) * 7 := by
      simp only [bvEqList, bvEqListN, qListSize, Nat.add_zero]
      have hq := qListSize_accumList_le (bvBitEq aSh₁V s0EvenV) 7 (Nat.max WaM (WaM + 1))
        (fun k _ => Nat.le_of_eq (qSize_bvBitEq ha1 hs0E k))
      exact Nat.le_trans hq (Nat.le_of_eq (congrArg (· * 7) hNeq))
    exact dElim.mono (by
      rw [hNeq]
      simpa only [List.nil_append] using
        polyCost_add_ext (P₁ := 2000) (P₂ := (Wa + 1 + 1) * 21500 + 21500)
          (P := (Wa + 3) * 25000) (K₁ := Wa + 1) (Q₁ := (Wa + 1) * 7) (K₂ := 0) (Q₂ := 0)
          ΓTE (goal :: Δ) (bvEqList aSh₁V s0EvenV) [] [] []
          hL1 hQ1 (Nat.le_refl 0) (Nat.le_refl 0) hb0 hb1 hb2 hb2 hb3)
  let dBr1b : GStarBounded 0 (.neg eqF :: ΓT) (goal :: Δ)
      (polyCost 9000 (.neg eqF :: ΓT) (goal :: Δ)) := by
    let ΓTN := QForm.neg eqF :: ΓT
    let qEqBot := qIff eqF .bot
    let dEqBot : GStarBounded 0 ΓTN (qEqBot :: goal :: Δ) (polyCost 2000 ΓTN (goal :: Δ)) :=
      ((g0StarBRule (k := 1) ![eqF]
        (fun r => by
          match r with
          | ⟨0, _⟩ => rfl
          | ⟨_ + 1, h⟩ => nomatch h)
        [.neg (.var 0)] (BoolForm.iff (.var 0) .bot) ΓTN (goal :: Δ) neg_to_iff_bot_valid
        (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
        1 (Nat.le_refl 1)
        (fun r => by
          match r with
          | ⟨0, _⟩ => exact Nat.le_refl 1
          | ⟨_ + 1, h⟩ => nomatch h)
        (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
        ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact Nat.le_of_ble_eq_true rfl),
         Nat.le_of_ble_eq_true rfl⟩).castHeadR rfl).mono (polyCost_mono (by decide) _ _)
    let dZIntro := g0StarB_addIsZero_intro isEvenW hz0 eZCond
      (Γ := qEqBot :: ΓTN) (Δ := goal :: Δ)
      (fun φ hφ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hDef φ hφ)))))
      (fun r => by rw [hIsEvenAll r]; exact List.mem_cons_self)
    let dEnd : GStarBounded 0 (zCondF :: qEqBot :: ΓTN) (goal :: Δ)
        (polyCost (400 * 2 + 1000) (zCondF :: qEqBot :: ΓTN) (goal :: Δ)) :=
      ((g0StarBRule (k := 5)
        ![bitAt outV 0, .fvar (b + zCondW), bitAt s0CondV 0, bitAt s1CondV 0, aBit]
        (fun r => by
          match r with
          | ⟨0, _⟩ => exact isQFree_bitAt hOutA 0
          | ⟨1, _⟩ => rfl
          | ⟨2, _⟩ => exact isQFree_bitAt hs0C 0
          | ⟨3, _⟩ => exact isQFree_bitAt hs1C 0
          | ⟨4, _⟩ => exact haQF
          | ⟨_ + 5, h⟩ => nomatch h)
        [BoolForm.iff (.var 0) (qIteBF (.var 1) (.var 2) (.var 3)),
         .var 1, BoolForm.iff (.var 2) .bot, .var 4]
        (BoolForm.iff (.var 0) (.neg (.var 4)))
        (zCondF :: qEqBot :: ΓTN) Δ ite_true_pos_valid
        (fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self)))
          · simp only [BoolForm.inst, hzCondW]; exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hCondS00))))
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ List.mem_cons_self)))
        2 (by decide)
        (fun r => by
          match r with
          | ⟨0, _⟩ => exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hOutA 0)) (by decide)
          | ⟨1, _⟩ => exact Nat.le_succ 1
          | ⟨2, _⟩ => exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hs0C 0)) (by decide)
          | ⟨3, _⟩ => exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hs1C 0)) (by decide)
          | ⟨4, _⟩ => exact haSz
          | ⟨_ + 5, h⟩ => nomatch h)
        (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
        ⟨(fun g hg => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl),
         Nat.le_of_ble_eq_true rfl⟩).castHeadR rfl).mono (polyCost_mono_consR _ _ Δ goal)
    let dC1 := g0StarBCutPolyGen (Q := zCondF) 1 rfl (Nat.le_refl 1) dZIntro dEnd
    let dC2 := g0StarBCutPolyGen (Q := qEqBot) 7 rfl
      (by dsimp only [qEqBot, qIff, eqF]; simp only [qSize]; decide) dEqBot dC1
    exact dC2.mono (polyCost_mono (by decide) ΓTN (goal :: Δ))
  let dBr1 := g0StarB_caseSplit eqF 1 rfl (Nat.le_refl 1) dBr1a dBr1b
  -- Branch 2: `.neg aBit :: Γ0 ⊢ goal :: Δ`
  let ΓF := QForm.neg aBit :: Γ0
  let eq0F := bvBitEq aSh₁V s0EvenV 0
  let dEq0 : GStarBounded 0 ΓF (eq0F :: goal :: Δ) (polyCost 2000 ΓF (goal :: Δ)) :=
    ((g0StarBRule (k := 3) ![bitAt aSh₁V 0, aBit, bitAt s0EvenV 0]
      (fun r => by
        match r with
        | ⟨0, _⟩ => exact isQFree_bitAt ha1 0
        | ⟨1, _⟩ => exact haQF
        | ⟨2, _⟩ => exact isQFree_bitAt hs0E 0
        | ⟨_ + 3, h⟩ => nomatch h)
      [BoolForm.iff (.var 0) (.var 1), .neg (.var 1), BoolForm.iff (.var 2) .bot]
      (BoolForm.iff (.var 0) (.var 2)) ΓF (goal :: Δ) eq0_of_neg_valid
      (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hA0)
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hS00))
      2 (by decide)
      (fun r => by
        match r with
        | ⟨0, _⟩ => exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt ha1 0)) (by decide)
        | ⟨1, _⟩ => exact haSz
        | ⟨2, _⟩ => exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hs0E 0)) (by decide)
        | ⟨_ + 3, h⟩ => nomatch h)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      ⟨(fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl),
       Nat.le_of_ble_eq_true rfl⟩).castHeadR rfl).mono (polyCost_mono (by decide) _ _)
  let dEqIntro := g0StarB_addBvEqFlex_intro eEq (Γ := eq0F :: ΓF) (Δ := goal :: Δ)
    (fun φ hφ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (hDef φ hφ))))
    (fun k hk => by
      by_cases hk0 : k = 0
      · subst hk0; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (hHiEq k hk hk0))))
  let qEqTop := qIff eqF .top
  let dEqTop : GStarBounded 0 (eqF :: eq0F :: ΓF) (qEqTop :: goal :: Δ)
      (polyCost 2000 (eqF :: eq0F :: ΓF) (goal :: Δ)) :=
    ((g0StarBRule (k := 1) ![eqF]
      (fun r => by
        match r with
        | ⟨0, _⟩ => rfl
        | ⟨_ + 1, h⟩ => nomatch h)
      [.var 0] (BoolForm.iff (.var 0) .top) (eqF :: eq0F :: ΓF) (goal :: Δ) pos_to_iff_top_valid
      (fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact List.mem_cons_self)
      1 (Nat.le_refl 1)
      (fun r => by
        match r with
        | ⟨0, _⟩ => exact Nat.le_refl 1
        | ⟨_ + 1, h⟩ => nomatch h)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      ⟨(fun g hg => by rcases List.mem_singleton.mp hg with rfl; exact Nat.le_of_ble_eq_true rfl),
       Nat.le_of_ble_eq_true rfl⟩).castHeadR rfl).mono (polyCost_mono (by decide) _ _)
  let dNotZ := g0StarB_notIsZero_of_bitTop isEvenW hz0 eZCond
    (Γ := qEqTop :: eqF :: eq0F :: ΓF) (Δ := goal :: Δ)
    (fun φ hφ => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hDef φ hφ))))))
    ⟨0, Nat.zero_lt_one⟩
    (by rw [hIsEven0]; exact List.mem_cons_self)
  let dEndF : GStarBounded 0 (.neg zCondF :: qEqTop :: eqF :: eq0F :: ΓF) (goal :: Δ)
      (polyCost (400 * 2 + 1000) (.neg zCondF :: qEqTop :: eqF :: eq0F :: ΓF) (goal :: Δ)) :=
    ((g0StarBRule (k := 5)
      ![bitAt outV 0, .fvar (b + zCondW), bitAt s0CondV 0, bitAt s1CondV 0, aBit]
      (fun r => by
        match r with
        | ⟨0, _⟩ => exact isQFree_bitAt hOutA 0
        | ⟨1, _⟩ => rfl
        | ⟨2, _⟩ => exact isQFree_bitAt hs0C 0
        | ⟨3, _⟩ => exact isQFree_bitAt hs1C 0
        | ⟨4, _⟩ => exact haQF
        | ⟨_ + 5, h⟩ => nomatch h)
      [BoolForm.iff (.var 0) (qIteBF (.var 1) (.var 2) (.var 3)),
       .neg (.var 1), BoolForm.iff (.var 3) .top, .neg (.var 4)]
      (BoolForm.iff (.var 0) (.neg (.var 4)))
      (.neg zCondF :: qEqTop :: eqF :: eq0F :: ΓF) Δ ite_false_neg_valid
      (fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
        · simp only [BoolForm.inst, hzCondW]; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hCondS10)))))
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
            (List.mem_cons_of_mem _ List.mem_cons_self))))
      2 (by decide)
      (fun r => by
        match r with
        | ⟨0, _⟩ => exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hOutA 0)) (by decide)
        | ⟨1, _⟩ => exact Nat.le_succ 1
        | ⟨2, _⟩ => exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hs0C 0)) (by decide)
        | ⟨3, _⟩ => exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hs1C 0)) (by decide)
        | ⟨4, _⟩ => exact haSz
        | ⟨_ + 5, h⟩ => nomatch h)
      (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
      ⟨(fun g hg => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
        rcases hg with rfl | rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl),
       Nat.le_of_ble_eq_true rfl⟩).castHeadR rfl).mono (polyCost_mono_consR _ _ Δ goal)
  let dCF1 := g0StarBCutPolyGen (Q := .neg zCondF) 2 rfl
    (by dsimp only [zCondF]; simp only [qSize]; decide) dNotZ dEndF
  let dCF2 := g0StarBCutPolyGen (Q := qEqTop) 7 rfl
    (by dsimp only [qEqTop, qIff, eqF]; simp only [qSize]; decide) dEqTop dCF1
  let dCF3 := g0StarBCutPolyGen (Q := eqF) 1 rfl (Nat.le_refl 1) dEqIntro dCF2
  let dBr2 := g0StarBCutPolyGen (Q := eq0F) 7 (isQFree_bvBitEq ha1 hs0E 0)
    (Nat.le_of_eq (qSize_bvBitEq ha1 hs0E 0)) dEq0 dCF3
  let dSplit := g0StarB_caseSplit aBit 2 haQF haSz dBr1 dBr2
  let dAll := (g0StarBCutPolyGen (Q := qI0) 25 hqI0QF hqI0Sz dI0 dSplit).dropRPoly
    (R := goal) (Rsz := 11) hGoalSz
  refine dAll.mono (polyCost_mono ?_ Γ Δ)
  rw [hNeq]
  exact bitNot_step_zero_arith Wa

/-- Abstract `Nat` subtraction-drop bounds avoiding large-constant `omega` expansion. -/
private theorem sub20_drop_bounds (X : Nat) (h : 20 ≤ X) :
    X - 20 + 11 + 2 ≤ X ∧ X - 10 + 1 + 2 ≤ X := by
  omega

/-- Pure `Nat` budget helper combining the 4 nested `polyCost` terms at `j = 0` in
`g0StarB_bitNot_step_eval`. -/
private theorem bitNot_step_eval_zero_arith (Wc Wa : Nat) :
    let S := 2 * Wc + Wa + 6
    let P_aSh := S * S * S * S * S * S * 12000000
    let P_hi := (Wa + 2) * 5200
    let P_z := (Wa + 3) * 80000
    let P_tot := S * S * S * S * S * S * 30000000
    (P_z + (3 * Wa + 2 * Wc + 6) ≤ P_tot - 20) ∧
    (P_z + (25 * Wa + 18 * Wc + 45) ≤ P_tot - 20) ∧
    (P_hi + (2 * Wa + 2 * Wc + 5) ≤ P_tot - 20) ∧
    (P_hi + (18 * Wa + 18 * Wc + 36) ≤ P_tot - 20) ∧
    (P_aSh + (Wa + Wc + 3) ≤ P_tot - 20) ∧
    (P_aSh + (9 * Wa + 9 * Wc + 18) ≤ P_tot - 20) ∧
    (P_z + P_hi + P_aSh + P_aSh ≤ P_tot - 20) := by
  let S := 2 * Wc + Wa + 6
  have hS1 : 1 ≤ S := by omega
  have hS5 : 1 ≤ S * S * S * S * S :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hS1 hS1) hS1) hS1) hS1
  have hS6 : 1 ≤ S * S * S * S * S * S := Nat.mul_pos hS5 hS1
  have hSLift : ∀ C : Nat, S * C ≤ (S * S * S * S * S * S) * C := fun C => by
    have hm := Nat.mul_le_mul_left S hS5
    rw [Nat.mul_one] at hm
    have hEq : S * (S * S * S * S * S) = S * S * S * S * S * S := by simp only [Nat.mul_assoc]
    rw [hEq] at hm
    exact Nat.mul_le_mul_right C hm
  have hSub20 : (S * S * S * S * S * S) * (290 * 100000) ≤
      (S * S * S * S * S * S) * 30000000 - 20 := by
    have h20 : 20 ≤ (S * S * S * S * S * S) * (10 * 100000) := by
      have hm := Nat.mul_le_mul_right (10 * 100000) hS6
      rw [Nat.one_mul] at hm
      have h20a : 20 ≤ 10 * 100000 :=
        Nat.le_trans (by decide : 20 ≤ 10 * 2) (Nat.mul_le_mul_left 10 (by decide : 2 ≤ 100000))
      exact Nat.le_trans h20a hm
    have hSplit : (S * S * S * S * S * S) * (290 * 100000) +
        (S * S * S * S * S * S) * (10 * 100000) =
        (S * S * S * S * S * S) * 30000000 := by
      rw [← Nat.mul_add, ← Nat.add_mul]
    exact Nat.le_sub_of_add_le (by rw [← hSplit]; exact Nat.add_le_add_left h20 _)
  have h80k : 80000 ≤ 1 * 100000 := by
    rw [Nat.one_mul]
    exact Nat.mul_le_mul_right 1000 (by decide : 80 ≤ 100)
  have h52k : 5200 ≤ 1 * 100000 := by
    rw [Nat.one_mul]
    exact Nat.mul_le_mul_right 100 (by decide : 52 ≤ 1000)
  have h25k : 25 ≤ 1 * 100000 := by
    rw [Nat.one_mul]
    exact Nat.le_trans (by decide : 25 ≤ 100) (Nat.mul_le_mul_right 100 (by decide : 1 ≤ 1000))
  have hPz : (Wa + 3) * 80000 ≤ (S * S * S * S * S * S) * (1 * 100000) :=
    Nat.le_trans (Nat.mul_le_mul (by dsimp only [S]; omega : Wa + 3 ≤ S) h80k)
      (hSLift (1 * 100000))
  have hPhi : (Wa + 2) * 5200 ≤ (S * S * S * S * S * S) * (1 * 100000) :=
    Nat.le_trans (Nat.mul_le_mul (by dsimp only [S]; omega : Wa + 2 ≤ S) h52k)
      (hSLift (1 * 100000))
  have hK : 25 * Wa + 18 * Wc + 45 ≤ (S * S * S * S * S * S) * (1 * 100000) :=
    Nat.le_trans (Nat.le_trans (by dsimp only [S]; omega : 25 * Wa + 18 * Wc + 45 ≤ S * 25)
      (Nat.mul_le_mul_left S h25k)) (hSLift (1 * 100000))
  have h12M : (S * S * S * S * S * S) * 12000000 =
      (S * S * S * S * S * S) * (120 * 100000) := rfl
  have h1 : (Wa + 3) * 80000 + (25 * Wa + 18 * Wc + 45) ≤
      (S * S * S * S * S * S) * 30000000 - 20 := by
    have hs := Nat.add_le_add hPz hK
    rw [← Nat.mul_add (S * S * S * S * S * S), ← Nat.add_mul] at hs
    exact Nat.le_trans hs
      (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 100000 (by decide : 1 + 1 ≤ 290))) hSub20)
  have h0 : (Wa + 3) * 80000 + (3 * Wa + 2 * Wc + 6) ≤
      (S * S * S * S * S * S) * 30000000 - 20 :=
    Nat.le_trans (Nat.add_le_add_left (by omega) _) h1
  have h3 : (Wa + 2) * 5200 + (18 * Wa + 18 * Wc + 36) ≤
      (S * S * S * S * S * S) * 30000000 - 20 := by
    have hs := Nat.add_le_add hPhi (Nat.le_trans (by omega : 18 * Wa + 18 * Wc + 36 ≤ 25 * Wa + 18 * Wc + 45) hK)
    rw [← Nat.mul_add (S * S * S * S * S * S), ← Nat.add_mul] at hs
    exact Nat.le_trans hs
      (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 100000 (by decide : 1 + 1 ≤ 290))) hSub20)
  have h2 : (Wa + 2) * 5200 + (2 * Wa + 2 * Wc + 5) ≤
      (S * S * S * S * S * S) * 30000000 - 20 :=
    Nat.le_trans (Nat.add_le_add_left (by omega) _) h3
  have h5 : (S * S * S * S * S * S) * 12000000 + (9 * Wa + 9 * Wc + 18) ≤
      (S * S * S * S * S * S) * 30000000 - 20 := by
    have hs := Nat.add_le_add (Nat.le_of_eq h12M)
      (Nat.le_trans (by omega : 9 * Wa + 9 * Wc + 18 ≤ 25 * Wa + 18 * Wc + 45) hK)
    rw [← Nat.mul_add (S * S * S * S * S * S), ← Nat.add_mul] at hs
    exact Nat.le_trans hs
      (Nat.le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 100000 (by decide : 120 + 1 ≤ 290))) hSub20)
  have h4 : (S * S * S * S * S * S) * 12000000 + (Wa + Wc + 3) ≤
      (S * S * S * S * S * S) * 30000000 - 20 :=
    Nat.le_trans (Nat.add_le_add_left (by omega) _) h5
  have h6 : (Wa + 3) * 80000 + (Wa + 2) * 5200 +
      (S * S * S * S * S * S) * 12000000 + (S * S * S * S * S * S) * 12000000 ≤
      (S * S * S * S * S * S) * 30000000 - 20 := by
    have hs := Nat.add_le_add
      (Nat.add_le_add (Nat.add_le_add hPz hPhi) (Nat.le_of_eq h12M))
      (Nat.le_of_eq h12M)
    rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add,
      ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul] at hs
    exact Nat.le_trans hs
      (Nat.le_trans
        (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right 100000 (by decide : 1 + 1 + 120 + 120 ≤ 290)))
        hSub20)
  exact ⟨h0, h1, h2, h3, h4, h5, h6⟩

/-- Standalone `polyCost` envelope combiner for `g0StarB_bitNot_step_eval` (`j = 0`), keeping all
circuit terms and large constants out of `omega`'s context. -/
private theorem bitNot_step_eval_mono_le (Wc Wa : Nat) (Γ Δ1 E1 E2 E3 : List QForm)
    (hE1L : E1.length = Wa + Wc + 2) (hE2L : E2.length = Wa + Wc + 2) (hE3L : E3.length = Wa + 1)
    (hE1Q : qListSize E1 ≤ (Wa + Wc + 2) * 9) (hE2Q : qListSize E2 ≤ (Wa + Wc + 2) * 9)
    (hE3Q : qListSize E3 ≤ (Wa + 1) * 7) :
    let S := 2 * Wc + Wa + 6
    let P_aSh := S * S * S * S * S * S * 12000000
    let P_tot := S * S * S * S * S * S * 30000000
    ((polyCost ((Wa + 3) * 80000) (E3 ++ (E2 ++ (E1 ++ Γ))) Δ1 +
        polyCost ((Wa + 2) * 5200) (E2 ++ (E1 ++ Γ)) Δ1) +
        polyCost P_aSh (E1 ++ Γ) Δ1) +
      polyCost P_aSh Γ Δ1 ≤
    polyCost (P_tot - 20) Γ Δ1 := by
  have hK1 : (E3 ++ E2 ++ E1).length + ([] : List QForm).length ≤ 3 * Wa + 2 * Wc + 6 := by
    simp only [List.length_append, hE1L, hE2L, hE3L, List.length_nil]; omega
  have hQ1 : qListSize (E3 ++ E2 ++ E1) + qListSize [] ≤ 25 * Wa + 18 * Wc + 45 := by
    simp only [qListSize_append, qListSize]; omega
  have hK2 : (E2 ++ E1).length + ([] : List QForm).length ≤ 2 * Wa + 2 * Wc + 5 := by
    simp only [List.length_append, hE1L, hE2L, List.length_nil]; omega
  have hQ2 : qListSize (E2 ++ E1) + qListSize [] ≤ 18 * Wa + 18 * Wc + 36 := by
    simp only [qListSize_append, qListSize]; omega
  have hK3 : E1.length + ([] : List QForm).length ≤ Wa + Wc + 3 := by
    simp only [hE1L, List.length_nil]; omega
  have hQ3 : qListSize E1 + qListSize [] ≤ 9 * Wa + 9 * Wc + 18 := by
    simp only [qListSize]; omega
  let S := 2 * Wc + Wa + 6
  let P_aSh := S * S * S * S * S * S * 12000000
  let P_tot := S * S * S * S * S * S * 30000000
  let A := (Γ.length + Δ1.length + (P_tot - 20) + 20) ^ 2
  let M := seqSize Γ Δ1 + (P_tot - 20) + 20
  have ⟨hz0K, hz0Q, hhiK, hhiQ, hashK, hashQ, hSum4⟩ := bitNot_step_eval_zero_arith Wc Wa
  have hp1 : polyCost ((Wa + 3) * 80000) (E3 ++ (E2 ++ (E1 ++ Γ))) Δ1 ≤
      ((Wa + 3) * 80000) * A * M := by
    have hAssoc : E3 ++ (E2 ++ (E1 ++ Γ)) = (E3 ++ E2 ++ E1) ++ Γ := by
      simp only [List.append_assoc]
    rw [hAssoc]
    simpa only [List.nil_append] using
      polyCost_ext (P₁ := (Wa + 3) * 80000) (P₂ := P_tot - 20)
        (K := 3 * Wa + 2 * Wc + 6) (Q := 25 * Wa + 18 * Wc + 45)
        Γ Δ1 (E3 ++ E2 ++ E1) [] hK1 hQ1 hz0K hz0Q
  have hp2 : polyCost ((Wa + 2) * 5200) (E2 ++ (E1 ++ Γ)) Δ1 ≤
      ((Wa + 2) * 5200) * A * M := by
    have hAssoc : E2 ++ (E1 ++ Γ) = (E2 ++ E1) ++ Γ := by simp only [List.append_assoc]
    rw [hAssoc]
    simpa only [List.nil_append] using
      polyCost_ext (P₁ := (Wa + 2) * 5200) (P₂ := P_tot - 20)
        (K := 2 * Wa + 2 * Wc + 5) (Q := 18 * Wa + 18 * Wc + 36)
        Γ Δ1 (E2 ++ E1) [] hK2 hQ2 hhiK hhiQ
  have hp3 : polyCost P_aSh (E1 ++ Γ) Δ1 ≤ P_aSh * A * M := by
    simpa only [List.nil_append] using
      polyCost_ext (P₁ := P_aSh) (P₂ := P_tot - 20)
        (K := Wa + Wc + 3) (Q := 9 * Wa + 9 * Wc + 18)
        Γ Δ1 E1 [] hK3 hQ3 hashK hashQ
  have hPLe : P_aSh ≤ P_tot - 20 :=
    Nat.le_trans (by dsimp only [P_aSh, S]; exact Nat.le_add_right _ (Wa + Wc + 3)) hashK
  have hp4 : polyCost P_aSh Γ Δ1 ≤ P_aSh * A * M := by
    dsimp only [polyCost, A, M]
    have hA : (Γ.length + Δ1.length + P_aSh + 20) ^ 2 ≤
        (Γ.length + Δ1.length + (P_tot - 20) + 20) ^ 2 :=
      Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.add_le_add_left hPLe _) 20) 2
    have hM : seqSize Γ Δ1 + P_aSh + 20 ≤ seqSize Γ Δ1 + (P_tot - 20) + 20 :=
      Nat.add_le_add_right (Nat.add_le_add_left hPLe _) 20
    exact Nat.mul_le_mul (Nat.mul_le_mul_left P_aSh hA) hM
  have hs := Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hp1 hp2) hp3) hp4
  rw [← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul, ← Nat.add_mul,
    ← Nat.add_mul] at hs
  exact Nat.le_trans hs (Nat.mul_le_mul_right M (Nat.mul_le_mul_right A hSum4))

/-- Proof-irrelevance equality for `compileFuncCore` over an opaque `PV1Func`, avoiding symbolic
circuit unfolding in `isDefEq`. -/
private theorem compileFuncCore_irrel {arity : Nat} (f : PV1Func false arity)
    {ws : Fin arity → Nat} (c : QCircuit) (iw : ∀ i, Fin (ws i) → Nat)
    (h₁ h₂ : ∀ i j, iw i j < c.size) :
    compileFuncCore f c iw h₁ = compileFuncCore f c iw h₂ := rfl

/-- Unfold `.comp .s0 (vec1 (.comp .half (vec1 f)))` for an opaque `f` without unfolding `f`. -/
private theorem comp_s0_half_eq {ws : Fin 4 → Nat} (f : PV1Func false 4)
    (c : QCircuit) (iw : ∀ i, Fin (ws i) → Nat) (hiw : ∀ i q, iw i q < c.size) :
    (compileFuncCore (.comp .s0 (vec1 (.comp .half (vec1 f)))) c iw hiw).circuit =
      (addConstFalse (addConstFalse (compileFuncCore f c iw hiw).circuit).circuit).circuit ∧
    (compileFuncCore (.comp .s0 (vec1 (.comp .half (vec1 f)))) c iw hiw).wires =
      Fin.cases (addConstFalse (addConstFalse (compileFuncCore f c iw hiw).circuit).circuit).wire
        (shiftRightWires 1 (compileFuncCore f c iw hiw).wires
          (addConstFalse (compileFuncCore f c iw hiw).circuit).wire) :=
  ⟨rfl, rfl⟩

/-- Active step evaluator for `bitNotStepFunc` at bit `j < ws 0 + 2` under `|c| = L` and
`t' + 1 ≤ L`. -/
private def g0StarB_bitNot_step_eval {Wprev : Nat} {c₀ cTot : QCircuit} {ws : Fin 2 → Nat}
    {iw : ∀ i : Fin 4,
      Fin (consBounds (ws 0) (consBounds Wprev (consBounds (ws 0) (fun _ : Fin 1 => ws 1))) i) → Nat}
    (hiw : ∀ i j, iw i j < c₀.size)
    (curW cW : Fin (ws 0) → Nat) (prevW : Fin Wprev → Nat) (aW : Fin (ws 1) → Nat)
    (h0 : iw 0 = curW) (h1 : iw 1 = prevW) (h2 : iw 2 = cW) (h3 : iw 3 = aW)
    (L t' : Nat) (hL : L ≤ ws 0) (ht1L : t' + 1 ≤ L)
    (hExt : (compileFuncCore bitNotStepFunc c₀ iw hiw).circuit.Extends cTot)
    (j : Nat) (hj : j < ws 0 + 2) {b : Nat} {Γ Δ : List QForm}
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (hHiBotC : ∀ m (hm : m < ws 0), L ≤ m → qIff (.fvar (b + cW ⟨m, hm⟩)) .bot ∈ Γ)
    (hTopLC : ∀ (hPos : 0 < L),
      qIff (.fvar (b + cW ⟨L - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hPos Nat.one_pos) hL⟩)) .top ∈ Γ)
    (hHiBotCur : ∀ m (hm : m < ws 0), t' + 1 ≤ m → qIff (.fvar (b + curW ⟨m, hm⟩)) .bot ∈ Γ)
    (hTopCur : qIff (.fvar (b + curW
      ⟨t', Nat.lt_of_lt_of_le (Nat.lt_succ_self t') (Nat.le_trans ht1L hL)⟩)) .top ∈ Γ)
    (hPrev : ∀ i < ws 0 + 2,
      targetSpec (bitNotStepTarget (circuitBitVec b aW) L) t' (circuitBitVec b prevW) i ∈ Γ) :
    GStarBounded 0 Γ
      (targetSpec (bitNotStepTarget (circuitBitVec b aW) L) (t' + 1)
        (circuitBitVec b (compileFuncCore bitNotStepFunc c₀ iw hiw).wires) j :: Δ)
      (polyCost
        ((2 * ws 0 + ws 1 + 6) * (2 * ws 0 + ws 1 + 6) * (2 * ws 0 + ws 1 + 6) *
          (2 * ws 0 + ws 1 + 6) * (2 * ws 0 + ws 1 + 6) * (2 * ws 0 + ws 1 + 6) * 30000000)
        Γ Δ) := by
  let Wc := ws 0
  let Wa := ws 1
  let S := 2 * Wc + Wa + 6
  let P_tot := S * S * S * S * S * S * 30000000
  have hS1 : 1 ≤ S := by omega
  have hS6 : 1 ≤ S * S * S * S * S * S :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hS1 hS1) hS1) hS1) hS1) hS1
  let sCond : ∀ (r : Fin 3) (c' : QCircuit), c₀.LogicExtends c' →
      CWireVec c' (funcOutWidth
        (vec3 bitNotIsEvenFunc (.comp .s1 (vec1 (.proj 1))) (.comp .s0 (vec1 (.proj 1))) r)
        (consBounds Wc (consBounds Wprev (consBounds Wc (fun _ : Fin 1 => Wa))))) :=
    fun r c' he =>
      let hSz := c₀.size_le_of_extends (c₀.extends_of_logicExtends he)
      compileFuncCore
        (vec3 bitNotIsEvenFunc (.comp .s1 (vec1 (.proj 1))) (.comp .s0 (vec1 (.proj 1))) r)
        c' iw (fun i q => Nat.lt_of_lt_of_le (hiw i q) hSz)
  let rCondFam := compileCWireFam c₀ sCond
  let rZCond := addIsZero rCondFam.circuit (rCondFam.wires 0) (rCondFam.lt 0)
  let hsZCond := rCondFam.circuit.size_le_of_extends (rCondFam.circuit.extends_of_logicExtends rZCond.ext)
  let rOut := addBvIte rZCond.circuit (Nat.max (Wprev + 1) (Wprev + 1)) rZCond.wire
    (rCondFam.wires 2) (rCondFam.wires 1) rZCond.lt
    (fun q => Nat.lt_of_lt_of_le (rCondFam.lt 2 q) hsZCond)
    (fun q => Nat.lt_of_lt_of_le (rCondFam.lt 1 q) hsZCond)
  have eOut : rOut.circuit.Extends cTot := hExt
  have eZCond : rZCond.circuit.Extends cTot :=
    rZCond.circuit.extends_trans (rZCond.circuit.extends_of_logicExtends rOut.ext) eOut
  have eCondFam : rCondFam.circuit.Extends cTot :=
    rCondFam.circuit.extends_trans (rCondFam.circuit.extends_of_logicExtends rZCond.ext) eZCond
  have ⟨e0, e1, e2⟩ := compileCWireFam3_extends sCond eCondFam
  let r0 := sCond 0 c₀ c₀.logicExtends_refl
  let r1 := sCond 1 r0.circuit (c₀.logicExtends_trans r0.ext r0.circuit.logicExtends_refl)

  have hA := bitVecAtom_circuitBitVec b aW
  cases j with
  | succ i =>
      have hiN : i < Wc + 2 := by omega
      have hTargetStep : bitNotStepTarget (circuitBitVec b aW) L (t' + 1) (i + 1) =
          bitNotStepTarget (circuitBitVec b aW) L t' i := by
        dsimp only [bitNotStepTarget]
        have hLtEq : (i + 1 < t' + 1) ↔ (i < t') := Nat.succ_lt_succ_iff
        have hIdxEq : L - (t' + 1) + (i + 1) = L - t' + i := by omega
        simp only [hLtEq, hIdxEq]
      have hBitS1 : bitAt (circuitBitVec b (rCondFam.wires 1)) (i + 1) =
          bitAt (circuitBitVec b prevW) i := by
        change bitAt (circuitBitVec (W := Wprev + 1) b
            (Fin.cases (addConstTrue r0.circuit).wire (iw 1))) (i + 1) =
          bitAt (circuitBitVec b prevW) i
        rw [h1]
        by_cases hiP : i < Wprev
        · have hiP1 : i + 1 < Wprev + 1 := Nat.succ_lt_succ hiP
          dsimp only [bitAt, circuitBitVec]
          simp only [hiP1, hiP, ↓reduceDIte]
          rfl
        · have hiP1 : ¬(i + 1 < Wprev + 1) := by omega
          dsimp only [bitAt, circuitBitVec]
          simp only [hiP1, hiP, ↓reduceDIte]
      have hBitS0 : bitAt (circuitBitVec b (rCondFam.wires 2)) (i + 1) =
          bitAt (circuitBitVec b prevW) i := by
        change bitAt (circuitBitVec (W := Wprev + 1) b
            (Fin.cases (addConstFalse r1.circuit).wire (iw 1))) (i + 1) =
          bitAt (circuitBitVec b prevW) i
        rw [h1]
        by_cases hiP : i < Wprev
        · have hiP1 : i + 1 < Wprev + 1 := Nat.succ_lt_succ hiP
          dsimp only [bitAt, circuitBitVec]
          simp only [hiP1, hiP, ↓reduceDIte]
          rfl
        · have hiP1 : ¬(i + 1 < Wprev + 1) := by omega
          dsimp only [bitAt, circuitBitVec]
          simp only [hiP1, hiP, ↓reduceDIte]
      let outV := circuitBitVec b rOut.wires
      let prevV := circuitBitVec b prevW
      have hOutA := bitVecAtom_circuitBitVec b rOut.wires
      have hPrevA := bitVecAtom_circuitBitVec b prevW
      let tgt := bitNotStepTarget (circuitBitVec b aW) L t' i
      have hTgtQF := isQFree_bitNotStepTarget hA L t' i
      have hTgtSz := qSize_bitNotStepTarget_le hA L t' i
      let goal := qIff (bitAt outV (i + 1)) tgt
      have hGoalEq : targetSpec (bitNotStepTarget (circuitBitVec b aW) L) (t' + 1)
          (circuitBitVec b rOut.wires) (i + 1) = goal := by
        dsimp only [targetSpec, goal, outV, tgt]; rw [hTargetStep]
      change GStarBounded 0 Γ
        (targetSpec (bitNotStepTarget (circuitBitVec b aW) L) (t' + 1)
          (circuitBitVec b rOut.wires) (i + 1) :: Δ) _
      rw [hGoalEq]
      let qI := qIff (bitAt outV (i + 1))
        (qIte (.fvar (b + rZCond.wire)) (bitAt prevV i) (bitAt prevV i))
      have hqIQF : IsQFree qI = true :=
        isQFree_qIff (isQFree_bitAt hOutA (i + 1))
          (isQFree_qIte rfl (isQFree_bitAt hPrevA i) (isQFree_bitAt hPrevA i))
      have hqISz : qSize qI ≤ 25 := by
        dsimp only [qI, outV, prevV, qIff, qIte]
        simp only [qSize, qSize_bitAt hOutA (i + 1), qSize_bitAt hPrevA i]
        decide
      let dI : GStarBounded 0 Γ (qI :: goal :: Δ) (polyCost 8500 Γ (goal :: Δ)) := by
        let d0 := g0StarB_addBvIte_bit
          (Nat.le_max_left (Wprev + 1) (Wprev + 1))
          (Nat.le_max_right (Wprev + 1) (Wprev + 1))
          eOut (Γ := Γ) (Δ := goal :: Δ) hDef (i + 1)
        exact d0.castHeadR (by
          change qIff (bitAt outV (i + 1))
            (qIte (.fvar (b + rZCond.wire))
              (bitAt (circuitBitVec b (rCondFam.wires 2)) (i + 1))
              (bitAt (circuitBitVec b (rCondFam.wires 1)) (i + 1))) = qI
          rw [hBitS0, hBitS1])
      let dComb : GStarBounded 0 (qI :: Γ) (goal :: Δ) (polyCost (400 * 2 + 1000) (qI :: Γ) (goal :: Δ)) :=
        ((g0StarBRule (k := 5) ![bitAt outV (i + 1), .fvar (b + rZCond.wire), bitAt prevV i, bitAt prevV i, tgt]
          (fun r => by
            match r with
            | ⟨0, _⟩ => exact isQFree_bitAt hOutA (i + 1)
            | ⟨1, _⟩ => rfl
            | ⟨2, _⟩ => exact isQFree_bitAt hPrevA i
            | ⟨3, _⟩ => exact isQFree_bitAt hPrevA i
            | ⟨4, _⟩ => exact hTgtQF
            | ⟨_ + 5, h⟩ => nomatch h)
          [BoolForm.iff (.var 0) (qIteBF (.var 1) (.var 2) (.var 3)),
           BoolForm.iff (.var 2) (.var 4),
           BoolForm.iff (.var 3) (.var 4)]
          (BoolForm.iff (.var 0) (.var 4)) (qI :: Γ) Δ ite_same_target_valid
          (fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem _ (hPrev i hiN)
            · exact List.mem_cons_of_mem _ (hPrev i hiN))
          2 (by decide)
          (fun r => by
            match r with
            | ⟨0, _⟩ => exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hOutA (i + 1))) (by decide)
            | ⟨1, _⟩ => exact Nat.le_succ 1
            | ⟨2, _⟩ => exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hPrevA i)) (by decide)
            | ⟨3, _⟩ => exact Nat.le_trans (Nat.le_of_eq (qSize_bitAt hPrevA i)) (by decide)
            | ⟨4, _⟩ => exact hTgtSz
            | ⟨_ + 5, h⟩ => nomatch h)
          (Nat.le_of_ble_eq_true rfl) (Nat.le_of_ble_eq_true rfl)
          ⟨(fun g hg => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
            rcases hg with rfl | rfl | rfl <;> exact Nat.le_of_ble_eq_true rfl),
           Nat.le_of_ble_eq_true rfl⟩).castHeadR rfl).mono (polyCost_mono_consR _ _ Δ goal)
      let dCut := (g0StarBCutPolyGen (Q := qI) 25 hqIQF hqISz dI dComb).dropRPoly
        (R := goal) (Rsz := 11)
        (by dsimp only [goal, outV, tgt, qIff]; simp only [qSize, qSize_bitAt hOutA (i + 1)]; omega)
      have h12k : 8500 + (400 * 2 + 1000) + 25 + 5 + 11 + 2 ≤ P_tot := by
        have hm := Nat.mul_le_mul_right 30000000 hS6
        rw [Nat.one_mul] at hm
        exact Nat.le_trans (by decide : 8500 + (400 * 2 + 1000) + 25 + 5 + 11 + 2 ≤ 30000000) hm
      exact dCut.mono (polyCost_mono h12k Γ Δ)
  | zero =>
      let WaM := Nat.max Wa Wa
      have hWaM : WaM = Wa := nat_max_self Wa
      let Wrem := Nat.max Wc Wc
      have hWrem : Wrem = Wc := nat_max_self Wc
      let sEq : ∀ (r : Fin 2) (c' : QCircuit), c₀.LogicExtends c' →
          CWireVec c' (funcOutWidth
            (vec2 bitNotAShFunc (.comp .s0 (vec1 (.comp .half (vec1 bitNotAShFunc)))) r)
            (consBounds Wc (consBounds Wprev (consBounds Wc (fun _ : Fin 1 => Wa))))) :=
        fun r c' he =>
          let hSz := c₀.size_le_of_extends (c₀.extends_of_logicExtends he)
          compileFuncCore
            (vec2 bitNotAShFunc (.comp .s0 (vec1 (.comp .half (vec1 bitNotAShFunc)))) r)
            c' iw (fun i q => Nat.lt_of_lt_of_le (hiw i q) hSz)
      let rEqFam := compileCWireFam c₀ sEq
      let rEq := addBvEqFlex rEqFam.circuit (rEqFam.wires 0) (rEqFam.wires 1)
        (rEqFam.lt 0) (rEqFam.lt 1)
      have eEq : rEq.circuit.Extends cTot := e0
      have eEqFam : rEqFam.circuit.Extends cTot :=
        rEqFam.circuit.extends_trans (rEqFam.circuit.extends_of_logicExtends rEq.ext) eEq
      have ⟨eASh₁0, eS0Even⟩ := compileCWireFam2_extends sEq eEqFam
      let rASh₁ := compileFuncCore bitNotAShFunc c₀ iw hiw
      have hR0Eq : sEq 0 c₀ c₀.logicExtends_refl = rASh₁ :=
        compileFuncCore_irrel bitNotAShFunc c₀ iw _ hiw
      have eASh₁ : rASh₁.circuit.Extends cTot := by rw [← hR0Eq]; exact eASh₁0
      let hSzASh₁ := c₀.size_le_of_extends (c₀.extends_of_logicExtends rASh₁.ext)
      let hiw₂ : ∀ i q, iw i q < rASh₁.circuit.size :=
        fun i q => Nat.lt_of_lt_of_le (hiw i q) hSzASh₁
      let rASh₂ := compileFuncCore bitNotAShFunc rASh₁.circuit iw hiw₂
      let rHalfZ := addConstFalse rASh₂.circuit
      let rS0Z := addConstFalse rHalfZ.circuit
      have hR1Comp : rEqFam.circuit =
          (compileFuncCore (.comp .s0 (vec1 (.comp .half (vec1 bitNotAShFunc))))
            rASh₁.circuit iw hiw₂).circuit ∧
          rEqFam.wires 1 =
          (compileFuncCore (.comp .s0 (vec1 (.comp .half (vec1 bitNotAShFunc))))
            rASh₁.circuit iw hiw₂).wires := by
        have hSub : ∀ (r0 : CWireVec c₀ WaM)
            (h1 : ∀ i q, iw i q < r0.circuit.size)
            (h2 : ∀ i q, iw i q < rASh₁.circuit.size),
            r0 = rASh₁ →
            (compileFuncCore (.comp .s0 (vec1 (.comp .half (vec1 bitNotAShFunc))))
              r0.circuit iw h1).circuit =
            (compileFuncCore (.comp .s0 (vec1 (.comp .half (vec1 bitNotAShFunc))))
              rASh₁.circuit iw h2).circuit ∧
            (compileFuncCore (.comp .s0 (vec1 (.comp .half (vec1 bitNotAShFunc))))
              r0.circuit iw h1).wires =
            (compileFuncCore (.comp .s0 (vec1 (.comp .half (vec1 bitNotAShFunc))))
              rASh₁.circuit iw h2).wires := by
          intro r0 h1 h2 hr
          subst hr
          exact ⟨rfl, rfl⟩
        exact hSub (sEq 0 c₀ c₀.logicExtends_refl)
          (fun i q => Nat.lt_of_lt_of_le (hiw i q)
            (c₀.size_le_of_extends (c₀.extends_of_logicExtends
              (c₀.logicExtends_trans (sEq 0 c₀ c₀.logicExtends_refl).ext
                (sEq 0 c₀ c₀.logicExtends_refl).circuit.logicExtends_refl))))
          hiw₂ hR0Eq
      have hComp := comp_s0_half_eq bitNotAShFunc rASh₁.circuit iw hiw₂
      have eS0Z : rS0Z.circuit.Extends cTot := by
        have ec : (sEq 1 (sEq 0 c₀ c₀.logicExtends_refl).circuit
            (c₀.logicExtends_trans (sEq 0 c₀ c₀.logicExtends_refl).ext
              (sEq 0 c₀ c₀.logicExtends_refl).circuit.logicExtends_refl)).circuit =
            rS0Z.circuit :=
          Eq.trans hR1Comp.1 hComp.1
        rw [← ec]; exact eS0Even
      have eHalfZ : rHalfZ.circuit.Extends cTot :=
        rHalfZ.circuit.extends_trans (rHalfZ.circuit.extends_of_logicExtends rS0Z.ext) eS0Z
      have eASh₂ : rASh₂.circuit.Extends cTot :=
        rASh₂.circuit.extends_trans (rASh₂.circuit.extends_of_logicExtends rHalfZ.ext) eHalfZ
      have hS0ZBot : qIff (.fvar (b + rS0Z.wire)) .bot ∈ Γ := mem_addConstFalse eS0Z hDef
      have hHalfZBot : qIff (.fvar (b + rHalfZ.wire)) .bot ∈ Γ := mem_addConstFalse eHalfZ hDef
      have hCondS1Top : qIff (.fvar (b + (addConstTrue r0.circuit).wire)) .top ∈ Γ :=
        mem_addConstTrue e1 hDef
      have hCondS0Bot : qIff (.fvar (b + (addConstFalse r1.circuit).wire)) .bot ∈ Γ :=
        mem_addConstFalse e2 hDef
      let ksh := L - (t' + 1)
      let aV := circuitBitVec b aW
      let aBit := bitAt aV ksh
      let outV := circuitBitVec b rOut.wires
      have hOutA := bitVecAtom_circuitBitVec b rOut.wires
      let goal0 := qIff (bitAt outV 0) (.neg aBit)
      have hGoal0Eq : targetSpec (bitNotStepTarget (circuitBitVec b aW) L) (t' + 1)
          (circuitBitVec b rOut.wires) 0 = goal0 := by
        dsimp only [targetSpec, bitNotStepTarget, goal0, outV, aBit, aV, ksh]
        simp only [Nat.zero_lt_succ, ↓reduceIte, Nat.add_zero]
      change GStarBounded 0 Γ
        (targetSpec (bitNotStepTarget (circuitBitVec b aW) L) (t' + 1)
          (circuitBitVec b rOut.wires) 0 :: Δ) _
      rw [hGoal0Eq]
      let E1 := accumList (targetSpec (shrWordTarget aV) ksh (circuitBitVec b rASh₁.wires))
        (Wa + Wrem + 2)
      let E2 := accumList (targetSpec (shrWordTarget aV) ksh (circuitBitVec b rASh₂.wires))
        (Wa + Wrem + 2)
      let F_hi : Nat → QForm := fun k =>
        if k = 0 then .top
        else bvBitEq (circuitBitVec b rASh₁.wires) (circuitBitVec b (rEqFam.wires 1)) k
      let E3 := accumList F_hi (Nat.max WaM (WaM + 1))
      let Δ1 := goal0 :: Δ
      have hS0EvenEq : rEqFam.wires 1 =
          Fin.cases rS0Z.wire (shiftRightWires 1 rASh₂.wires rHalfZ.wire) :=
        Eq.trans hR1Comp.2 hComp.2
      have hASh1Eq : rEqFam.wires 0 = rASh₁.wires :=
        congrArg CWireVec.wires hR0Eq
      have h0N : 0 < Wa + Wrem + 2 := Nat.zero_lt_succ _
      let dZero := g0StarB_bitNot_step_zero hWaM (rEqFam.wires 0) (rEqFam.wires 1)
        (rEqFam.lt 0) (rEqFam.lt 1) eEq
        (rCondFam.wires 0) (rCondFam.lt 0) rfl (fun _ => rfl) eZCond
        rZCond.wire (rCondFam.wires 2) (rCondFam.wires 1)
        rZCond.lt (fun q => Nat.lt_of_lt_of_le (rCondFam.lt 2 q) hsZCond)
        (fun q => Nat.lt_of_lt_of_le (rCondFam.lt 1 q) hsZCond) rfl eOut
        aBit (isQFree_bitAt hA ksh) (Nat.le_trans (Nat.le_of_eq (qSize_bitAt hA ksh)) (by decide))
        (Γ := E3 ++ (E2 ++ (E1 ++ Γ))) (Δ := Δ)
        (fun φ hφ => List.mem_append_right _ (List.mem_append_right _
          (List.mem_append_right _ (hDef φ hφ))))
        (fun k hk hk0 => by
          have hm := List.mem_append_left (E2 ++ (E1 ++ Γ)) (mem_accumList_of_lt F_hi hk)
          dsimp only [F_hi] at hm
          simp only [hk0, ↓reduceIte] at hm
          exact hASh1Eq ▸ hm)
        (by
          have hm := List.mem_append_right E3 (List.mem_append_right E2
            (List.mem_append_left Γ
              (mem_accumList_of_lt
                (targetSpec (shrWordTarget aV) ksh (circuitBitVec b rASh₁.wires)) h0N)))
          have hEq0 : targetSpec (shrWordTarget aV) ksh (circuitBitVec b rASh₁.wires) 0 =
              qIff (bitAt (circuitBitVec b rASh₁.wires) 0) aBit := by
            dsimp only [targetSpec, shrWordTarget, aBit]
            rw [Nat.zero_add]
          rw [hEq0] at hm
          exact hASh1Eq ▸ hm)
        (by
          rw [hS0EvenEq]
          exact List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_right _ hS0ZBot)))
        (by
          have hW1 : rCondFam.wires 1 = Fin.cases (addConstTrue r0.circuit).wire (iw 1) := rfl
          change qIff (bitAt (circuitBitVec (W := Wprev + 1) b (rCondFam.wires 1)) 0) .top ∈ _
          rw [hW1]
          exact List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_right _ hCondS1Top)))
        (by
          have hW2 : rCondFam.wires 2 = Fin.cases (addConstFalse r1.circuit).wire (iw 1) := rfl
          change qIff (bitAt (circuitBitVec (W := Wprev + 1) b (rCondFam.wires 2)) 0) .bot ∈ _
          rw [hW2]
          exact List.mem_append_right _ (List.mem_append_right _
            (List.mem_append_right _ hCondS0Bot)))
      let dHi := g0StarB_bitNot_isEven_hiEq hWaM rASh₁.wires rASh₂.wires (rEqFam.wires 1) aW
        rHalfZ.wire ksh (polyCost ((Wa + 3) * 80000) (E3 ++ (E2 ++ (E1 ++ Γ))) Δ1)
        (Γ := E2 ++ (E1 ++ Γ)) (Δ := Δ1)
        (fun m hm hm1 => by rw [hS0EvenEq]; rfl)
        (fun q hq => by
          have hq' : q < Wa + Wrem + 2 := by rw [hWrem]; exact hq
          exact List.mem_append_right E2 (List.mem_append_left Γ (mem_accumList_of_lt _ hq')))
        (fun q hq => by
          have hq' : q < Wa + Wrem + 2 := by rw [hWrem]; exact hq
          exact List.mem_append_left (E1 ++ Γ) (mem_accumList_of_lt _ hq'))
        (List.mem_append_right _ (List.mem_append_right _ hHalfZBot))
        (dZero.mono (polyCost_mono_consR _ _ Δ goal0))
      let dASh2 := g0StarB_eval_aSh hiw₂ curW cW aW h0 h2 h3 L (t' + 1) hL ht1L
        (Nat.succ_pos t') eASh₂ _
        (Γ := E1 ++ Γ) (Δ := Δ1)
        (fun φ hφ => List.mem_append_right _ (hDef φ hφ))
        (fun m hm hLm => List.mem_append_right _ (hHiBotC m hm hLm))
        (fun hPos => List.mem_append_right _ (hTopLC hPos))
        (fun m hm htm => List.mem_append_right _ (hHiBotCur m hm htm))
        (List.mem_append_right _ hTopCur)
        dHi
      let dASh1 := g0StarB_eval_aSh hiw curW cW aW h0 h2 h3 L (t' + 1) hL ht1L
        (Nat.succ_pos t') eASh₁ _
        (Γ := Γ) (Δ := Δ1)
        hDef hHiBotC hTopLC hHiBotCur hTopCur dASh2
      have hNeq : Nat.max WaM (WaM + 1) = Wa + 1 := by
        rw [hWaM]; simp only [Nat.max_def]; split <;> omega
      have hE1L : E1.length = Wa + Wc + 2 := by
        dsimp only [E1]; rw [accumList_length, hWrem]
      have hE2L : E2.length = Wa + Wc + 2 := by
        dsimp only [E2]; rw [accumList_length, hWrem]
      have hE3L : E3.length = Wa + 1 := by
        dsimp only [E3]; rw [accumList_length, hNeq]
      have hE1Q : qListSize E1 ≤ (Wa + Wc + 2) * 9 := by
        dsimp only [E1]
        have hq := qListSize_accumList_le
          (targetSpec (shrWordTarget aV) ksh (circuitBitVec b rASh₁.wires))
          9 (Wa + Wrem + 2)
          (fun q _ => qSize_targetSpec_le (qSize_shrWordTarget_le hA) ksh
            (bitVecAtom_circuitBitVec b rASh₁.wires) q)
        exact Nat.le_trans hq (Nat.le_of_eq (by rw [hWrem]))
      have hE2Q : qListSize E2 ≤ (Wa + Wc + 2) * 9 := by
        dsimp only [E2]
        have hq := qListSize_accumList_le
          (targetSpec (shrWordTarget aV) ksh (circuitBitVec b rASh₂.wires))
          9 (Wa + Wrem + 2)
          (fun q _ => qSize_targetSpec_le (qSize_shrWordTarget_le hA) ksh
            (bitVecAtom_circuitBitVec b rASh₂.wires) q)
        exact Nat.le_trans hq (Nat.le_of_eq (by rw [hWrem]))
      have hE3Q : qListSize E3 ≤ (Wa + 1) * 7 := by
        dsimp only [E3]
        have hq := qListSize_accumList_le F_hi 7 (Nat.max WaM (WaM + 1)) (fun k _ => by
          by_cases hk0 : k = 0 <;> simp only [F_hi, hk0, ↓reduceIte]
          · decide
          · exact Nat.le_of_eq (qSize_bvBitEq (bitVecAtom_circuitBitVec b _)
              (bitVecAtom_circuitBitVec b _) k))
        exact Nat.le_trans hq (Nat.le_of_eq (congrArg (· * 7) hNeq))
      have h20P : 20 ≤ P_tot := by
        have hm := Nat.mul_le_mul_right 30000000 hS6
        rw [Nat.one_mul] at hm
        have h20a : 20 ≤ 30000000 :=
          Nat.le_trans (by decide : 20 ≤ 30 * 1)
            (Nat.mul_le_mul_left 30 (by decide : 1 ≤ 1000000))
        exact Nat.le_trans h20a hm
      let dComb4 : GStarBounded 0 Γ Δ1 (polyCost (P_tot - 20) Γ Δ1) :=
        dASh1.mono (bitNot_step_eval_mono_le Wc Wa Γ Δ1 E1 E2 E3
          hE1L hE2L hE3L hE1Q hE2Q hE3Q)
      exact (dComb4.dropRPoly (R := goal0) (Rsz := 11)
        (by
          dsimp only [goal0, outV, aBit, aV, qIff]
          simp only [qSize, qSize_bitAt hOutA 0, qSize_bitAt hA ksh]
          decide)).mono
        (polyCost_mono (sub20_drop_bounds P_tot h20P).1 Γ Δ)

/-- Pure `Nat` budget helper for `hLe` inside `g0StarB_bitNotLen_fixedL`. -/
private theorem bitNotLen_hLe_arith (Wc Wa L : Nat) (_hL : L ≤ Wc) :
    let S := 2 * Wc + Wa + 6
    let PStep := S * S * S * S * S * S * 30000000
    (((Wc + 2 + 1) * (9000 + 1500) + 9000 + 1500) + (Wc + 2) ≤ PStep - 10) ∧
    (((Wc + 2 + 1) * (9000 + 1500) + 9000 + 1500) + (Wc + 2) * 9 ≤ PStep - 10) ∧
    (((Wc + 4) * (Wc + 4) * (Wc + 4) * (Wc + 4) * 5000000) + 0 ≤ PStep - 10) ∧
    ((((Wc + 2 + 1) * (9000 + 1500) + 9000 + 1500) +
      ((Wc + 4) * (Wc + 4) * (Wc + 4) * (Wc + 4) * 5000000)) ≤ PStep - 10) := by
  let S := 2 * Wc + Wa + 6
  have hS1 : 1 ≤ S := by omega
  have hS4 : (Wc + 4) * (Wc + 4) * (Wc + 4) * (Wc + 4) ≤ S * S * S * S := by
    have h0 : Wc + 4 ≤ S := by dsimp only [S]; omega
    exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 h0) h0) h0
  have hS6 : S * S * S * S ≤ S * S * S * S * S * S := by
    have hSS : 1 ≤ S * S := Nat.mul_pos hS1 hS1
    have hm := Nat.mul_le_mul_left (S * S * S * S) hSS
    rw [Nat.mul_one, ← Nat.mul_assoc] at hm
    exact hm
  have hS6Pos : 1 ≤ S * S * S * S * S * S :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hS1 hS1) hS1) hS1) hS1) hS1
  have hSub10 : (S * S * S * S * S * S) * 20000000 ≤
      (S * S * S * S * S * S) * 30000000 - 10 := by
    have h10 : 10 ≤ (S * S * S * S * S * S) * 10000000 := by
      have hm := Nat.mul_le_mul_right 10000000 hS6Pos
      rw [Nat.one_mul] at hm
      exact Nat.le_trans (by decide : 10 ≤ 10000000) hm
    have hSplit : (S * S * S * S * S * S) * 20000000 + (S * S * S * S * S * S) * 10000000 =
        (S * S * S * S * S * S) * 30000000 := by rw [← Nat.mul_add]
    exact Nat.le_sub_of_add_le (by rw [← hSplit]; exact Nat.add_le_add_left h10 _)
  have hOnes : (Wc + 4) * (Wc + 4) * (Wc + 4) * (Wc + 4) * 5000000 ≤
      (S * S * S * S * S * S) * 5000000 :=
    Nat.mul_le_mul_right 5000000 (Nat.le_trans hS4 hS6)
  have hLeCost : ((Wc + 2 + 1) * (9000 + 1500) + 9000 + 1500) + (Wc + 2) * 9 ≤
      (S * S * S * S * S * S) * 100000 := by
    have hLin : (Wc + 2 + 1) * 10500 + 9000 + 1500 + (Wc + 2) * 9 ≤ S * 25000 := by
      have ha : (Wc + 2 + 1) * 10500 ≤ (Wc + 3) * 20000 :=
        Nat.mul_le_mul (Nat.le_refl _) (by decide)
      have hb : 9000 + 1500 ≤ 1 * 20000 := by rw [Nat.one_mul]; decide
      have hc : (Wc + 2) * 9 ≤ (Wc + 2) * 20000 :=
        Nat.mul_le_mul (Nat.le_refl _) (by decide)
      have hs := Nat.add_le_add (Nat.add_le_add ha hb) hc
      rw [← Nat.add_mul, ← Nat.add_mul] at hs
      rw [Nat.add_assoc ((Wc + 2 + 1) * 10500) 9000 1500]
      exact Nat.le_trans hs (Nat.mul_le_mul (by dsimp only [S]; omega) (by decide))
    have hS5 : 1 ≤ S * S * S * S * S :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hS1 hS1) hS1) hS1) hS1
    have hm := Nat.mul_le_mul_left S hS5
    rw [Nat.mul_one] at hm
    have hEq : S * (S * S * S * S * S) = S * S * S * S * S * S := by simp only [Nat.mul_assoc]
    rw [hEq] at hm
    exact Nat.le_trans hLin (Nat.le_trans (Nat.mul_le_mul_left S (by decide : 25000 ≤ 100000))
      (Nat.mul_le_mul_right 100000 hm))
  have h1 : ((Wc + 2 + 1) * (9000 + 1500) + 9000 + 1500) + (Wc + 2) * 9 ≤
      (S * S * S * S * S * S) * 30000000 - 10 :=
    Nat.le_trans hLeCost (Nat.le_trans (Nat.mul_le_mul_left _ (by decide)) hSub10)
  have h0 : ((Wc + 2 + 1) * (9000 + 1500) + 9000 + 1500) + (Wc + 2) ≤
      (S * S * S * S * S * S) * 30000000 - 10 :=
    Nat.le_trans (Nat.add_le_add_left (by omega) _) h1
  have h3 : ((Wc + 2 + 1) * (9000 + 1500) + 9000 + 1500) +
      ((Wc + 4) * (Wc + 4) * (Wc + 4) * (Wc + 4) * 5000000) ≤
      (S * S * S * S * S * S) * 30000000 - 10 := by
    have hs := Nat.add_le_add (Nat.le_trans (Nat.le_add_right _ _) hLeCost) hOnes
    rw [← Nat.mul_add] at hs
    exact Nat.le_trans hs (Nat.le_trans (Nat.mul_le_mul_left _ (by decide)) hSub10)
  have h2 : ((Wc + 4) * (Wc + 4) * (Wc + 4) * (Wc + 4) * 5000000) + 0 ≤
      (S * S * S * S * S * S) * 30000000 - 10 := by
    rw [Nat.add_zero]
    exact Nat.le_trans hOnes (Nat.le_trans (Nat.mul_le_mul_left _ (by decide)) hSub10)
  exact ⟨h0, h1, h2, h3⟩

/-- Pure `Nat` outer polynomial envelope for `g0StarB_bitNotLen_fixedL`. -/
private theorem bitNotLen_fixedL_arith (Wc Wa L : Nat) (hL : L ≤ Wc) :
    let S0 := 2 * Wc + Wa + 6
    let PStep := S0 * S0 * S0 * S0 * S0 * S0 * 30000000
    (L + 1) * ((Wc + (Wc + 1) + (Wc + 2) + (Wc + 1) + (Wc + 2) + 4) *
      (Wc + (Wc + 1) + (Wc + 2) + (Wc + 1) + (Wc + 2) + 4) *
      (5000 + 4 * PStep + 120000)) ≤
    (2 * Wc + Wa + 8) ^ 9 * 4000000000 := by
  let S := 2 * Wc + Wa + 8
  let S0 := 2 * Wc + Wa + 6
  have hS1 : 1 ≤ S := by omega
  have hS6 : S0 * S0 * S0 * S0 * S0 * S0 ≤ S ^ 6 := by
    have h0 : S0 ≤ S := by dsimp only [S0, S]; omega
    have hm := Nat.mul_le_mul
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h0 h0) h0) h0) h0) h0
    have hPow6 : S * S * S * S * S * S = S ^ 6 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
    rw [hPow6] at hm; exact hm
  have hS6Pos : 1 ≤ S ^ 6 := Nat.one_le_pow 6 S hS1
  have hL1 : L + 1 ≤ S := by dsimp only [S]; omega
  have hM : Wc + (Wc + 1) + (Wc + 2) + (Wc + 1) + (Wc + 2) + 4 ≤ S * 5 := by
    dsimp only [S]; omega
  have hP : 5000 + 4 * (S0 * S0 * S0 * S0 * S0 * S0 * 30000000) + 120000 ≤
      S ^ 6 * 125000000 := by
    have ha : 4 * (S0 * S0 * S0 * S0 * S0 * S0 * 30000000) ≤ S ^ 6 * 120000000 := by
      have hm := Nat.mul_le_mul_left 4 (Nat.mul_le_mul_right 30000000 hS6)
      have hEq : 4 * (S ^ 6 * 30000000) = S ^ 6 * (4 * 30000000) := by
        rw [← Nat.mul_assoc 4 (S ^ 6), Nat.mul_comm 4 (S ^ 6), Nat.mul_assoc (S ^ 6) 4]
      rw [hEq] at hm
      exact hm
    have hb : 5000 + 120000 ≤ S ^ 6 * 5000000 := by
      have hm := Nat.mul_le_mul_right 5000000 hS6Pos
      rw [Nat.one_mul] at hm
      exact Nat.le_trans (by decide : 5000 + 120000 ≤ 5000000) hm
    have hRe : ∀ c1 x c2 : Nat, c1 + x + c2 = x + (c1 + c2) := by intro c1 x c2; omega
    rw [hRe 5000 (4 * (S0 * S0 * S0 * S0 * S0 * S0 * 30000000)) 120000]
    have hs := Nat.add_le_add ha hb
    rw [← Nat.mul_add (S ^ 6)] at hs
    exact hs
  have hProd := Nat.mul_le_mul hL1 (Nat.mul_le_mul (Nat.mul_le_mul hM hM) hP)
  have hM2 : (S * 5) * (S * 5) = (S * S) * 25 := by
    rw [Nat.mul_mul_mul_comm S 5 S 5]
  rw [hM2] at hProd
  have hAssoc : S * ((S * S * 25) * (S ^ 6 * 125000000)) =
      S ^ 9 * (25 * 125000000) := by
    have hPow9 : S * (S * S * S ^ 6) = S ^ 9 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul, Nat.mul_assoc]
    rw [Nat.mul_comm (S * S) 25, Nat.mul_assoc 25 (S * S) (S ^ 6 * 125000000),
      ← Nat.mul_assoc (S * S) (S ^ 6) 125000000,
      Nat.mul_comm 25 (_ * 125000000),
      ← Nat.mul_assoc S _ 25, ← Nat.mul_assoc S _ 125000000,
      hPow9, Nat.mul_assoc (S ^ 9) 125000000 25, Nat.mul_comm 125000000 25]
  rw [hAssoc] at hProd
  exact Nat.le_trans hProd (Nat.mul_le_mul_left (S ^ 9) (by decide))

/-- Reindex an input wire family along `ws₁ = ws₂`. -/
private def castInputWires {arity : Nat} {ws₁ ws₂ : Fin arity → Nat} (hws : ws₁ = ws₂)
    (iw : ∀ i, Fin (ws₁ i) → Nat) : ∀ i, Fin (ws₂ i) → Nat :=
  fun i r => iw i ⟨r.val, by rw [hws]; exact r.isLt⟩

/-- Bounds preservation for `castInputWires`. -/
private theorem castInputWires_lt {arity : Nat} {ws₁ ws₂ : Fin arity → Nat} (hws : ws₁ = ws₂)
    {n : Nat} {iw : ∀ i, Fin (ws₁ i) → Nat} (hiw : ∀ i r, iw i r < n) :
    ∀ i r, castInputWires hws iw i r < n :=
  fun i r => hiw i ⟨r.val, by rw [hws]; exact r.isLt⟩

/-- Congruence of `compileFuncCore` across propositionally equal input-width families `ws₁ = ws₂`. -/
private theorem compileFuncCore_cast_ws {arity : Nat} (f : PV1Func false arity)
    {ws₁ ws₂ : Fin arity → Nat} (hws : ws₁ = ws₂) (c : QCircuit)
    (iw : ∀ i, Fin (ws₁ i) → Nat) (hiw : ∀ i r, iw i r < c.size) (b j : Nat) :
    (compileFuncCore f c (castInputWires hws iw) (castInputWires_lt hws hiw)).circuit =
      (compileFuncCore f c iw hiw).circuit ∧
    bitAt (circuitBitVec b
      (compileFuncCore f c (castInputWires hws iw) (castInputWires_lt hws hiw)).wires) j =
      bitAt (circuitBitVec b (compileFuncCore f c iw hiw).wires) j := by
  subst hws
  exact ⟨rfl, rfl⟩

/-- Fixed-length `G_0^*` evaluator for `bitNotLenPV1`: under fixed highest-bit length `L ≤ ws 0` of
`inWires 0` (`c`), derives `targetSpec (bitNotWordTarget aV) L outV j` (`if j < L then ¬a[j] else ⊥`)
for all `j < ws 0 + 2` in pure `G_0^*` with zero existential cuts. -/
def g0StarB_bitNotLen_fixedL {c cTot : QCircuit} {ws : Fin 2 → Nat}
    (inWires : ∀ i : Fin 2, Fin (ws i) → Nat) (hin : ∀ i j, inWires i j < c.size)
    (L : Nat) (hL : L ≤ ws 0)
    (hExt : (compileFunc c (bitNotLenPV1 (b := false)) inWires hin).circuit.Extends cTot)
    (BCont : Nat) {b : Nat} {Γ Δ : List QForm}
    (hDef : ∀ φ ∈ circuitDefList cTot b, φ ∈ Γ)
    (hHiBotC : ∀ m (hm : m < ws 0), L ≤ m → qIff (.fvar (b + inWires 0 ⟨m, hm⟩)) .bot ∈ Γ)
    (hTopLC : ∀ (hPos : 0 < L),
      qIff (.fvar (b + inWires 0 ⟨L - 1, Nat.lt_of_lt_of_le (Nat.sub_lt hPos Nat.one_pos) hL⟩))
        .top ∈ Γ)
    (dCont : GStarBounded 0
      (accumList (targetSpec (bitNotWordTarget (circuitBitVec b (inWires 1))) L
        (circuitBitVec b (compileFunc c (bitNotLenPV1 (b := false)) inWires hin).wires))
        (ws 0 + 2) ++ Γ) Δ BCont) :
    GStarBounded 0 Γ Δ
      (BCont + polyCost ((2 * ws 0 + ws 1 + 8) ^ 9 * 4000000000) Γ Δ) := by
  let Wc := ws 0
  let Wa := ws 1
  let aV := circuitBitVec b (inWires 1)
  have haA := bitVecAtom_circuitBitVec b (inWires 1)
  let S0 := 2 * Wc + Wa + 6
  let PStep := S0 * S0 * S0 * S0 * S0 * S0 * 30000000
  let sTop : ∀ (j : Fin 3) (c' : QCircuit), c.LogicExtends c' →
      CWireVec c' (funcOutWidth (vec3 (.proj 0) (.proj 0) (.proj 1) j) ws) :=
    fun j c' he =>
      let hSz := c.size_le_of_extends (c.extends_of_logicExtends he)
      compileFuncCore (vec3 (.proj 0) (.proj 0) (.proj 1) j) c' inWires
        (fun i r => Nat.lt_of_lt_of_le (hin i r) hSz)
  let rArgs := compileCWireFam c sTop
  let ws3 : Fin 3 → Nat := fun j => funcOutWidth (vec3 (.proj 0) (.proj 0) (.proj 1) j) ws
  have hWs30 : funcOutWidth (vec3 (.proj 0) (.proj 0) (.proj 1) 0) ws = Wc := rfl
  let boundF : PV1Func false 3 := .comp onesLenFunc (vec1 (.proj 1))
  have hWbd : funcOutWidth boundF ws3 = Wc + 1 := by
    dsimp only [boundF, onesLenFunc, funcOutWidth, vec1]
    rw [nat_zero_max]
    rfl
  have hWb : funcOutWidth (.zero 2) (fun i => ws3 i.succ) = 0 := rfl
  have hWout : Nat.max (funcOutWidth (.zero 2) (fun i => ws3 i.succ))
      (funcOutWidth boundF ws3) = Wc + 1 := by
    rw [hWb, hWbd, nat_zero_max]
  have hStepW : funcOutWidth bitNotStepFunc
      (consBounds (ws3 0)
        (consBounds (Nat.max (funcOutWidth (.zero 2) (fun i => ws3 i.succ))
          (funcOutWidth boundF ws3)) (fun r => ws3 r.succ))) = Wc + 2 := by
    dsimp only [bitNotStepFunc, funcOutWidth, vec3, vec1, consBounds]
    change Nat.max
      (Fin.cases (ws3 0)
        (Fin.cases (Nat.max (funcOutWidth (.zero 2) (fun i => ws3 i.succ))
          (funcOutWidth boundF ws3)) (fun r => ws3 r.succ))
        (Fin.succ (0 : Fin 3)) + 1)
      (Fin.cases (ws3 0)
        (Fin.cases (Nat.max (funcOutWidth (.zero 2) (fun i => ws3 i.succ))
          (funcOutWidth boundF ws3)) (fun r => ws3 r.succ))
        (Fin.succ (0 : Fin 3)) + 1) = Wc + 2
    rw [Fin.cases_succ, Fin.cases_zero, nat_max_self, hWout]
  have hContEq : targetSpec (bitNotStepTarget (circuitBitVec b (inWires 1)) L) L
      (circuitBitVec b (compileFunc rArgs.circuit
        (.lrn (.zero 2) bitNotStepFunc bitNotStepFunc boundF) rArgs.wires rArgs.lt).wires) =
      targetSpec (bitNotWordTarget (circuitBitVec b (inWires 1))) L
        (circuitBitVec b (compileFunc c (bitNotLenPV1 (b := false)) inWires hin).wires) := by
    funext j
    dsimp only [targetSpec]
    rw [bitNotStepTarget_at_L]
    rfl
  let dLoop := g0StarB_compileFunc_lrn_target (.zero 2)
    bitNotStepFunc bitNotStepFunc boundF
    rArgs.wires rArgs.lt L hL hExt
    (isQFree_bitNotStepTarget haA L) (qSize_bitNotStepTarget_le haA L)
    (Wc + 2) 5000 PStep BCont hDef hHiBotC hTopLC
    (fun {rBase zW} hrBase _ hZ j _ {Γ' Δ'} hSub => by
      subst hrBase
      change GStarBounded 0 Γ'
        (targetSpec (bitNotStepTarget aV L) 0
          (circuitBitVec b (padWireVec
            (Nat.max (funcOutWidth (.zero 2) (fun i => ws3 i.succ)) (funcOutWidth boundF ws3))
            Fin.elim0 zW)) j :: Δ')
        (polyCost 5000 Γ' Δ')
      rw [hWout]
      if hjOut : j < Wc + 1 then
        have hGoal : targetSpec (bitNotStepTarget aV L) 0
            (circuitBitVec b (padWireVec (Wc + 1) Fin.elim0 zW)) j =
            qIff (.fvar (b + zW)) .bot := by
          dsimp only [targetSpec, bitNotStepTarget, bitAt, circuitBitVec, padWireVec]
          simp only [hjOut, Nat.not_lt_zero, ↓reduceDIte, ↓reduceIte]
        rw [hGoal]
        exact g0StarB_mem_qFree rfl (by simp only [qIff, qSize]; decide) (hSub _ hZ)
      else
        have hGoal : targetSpec (bitNotStepTarget aV L) 0
            (circuitBitVec b (padWireVec (Wc + 1) Fin.elim0 zW)) j =
            qIff .bot .bot := by
          dsimp only [targetSpec, bitNotStepTarget, bitAt, circuitBitVec]
          simp only [hjOut, Nat.not_lt_zero, ↓reduceDIte, ↓reduceIte]
        rw [hGoal]
        exact (g0StarB_qIff_refl .bot rfl (by decide)).mono
          (polyCost_mono (by decide) Γ' Δ'))
    (fun t' ht'L {zW c' curW prevW hiw} hZ hcur heS0 j hj {Γ' Δ'} hSub hP => by
      have hBndEq : consBounds (ws3 0)
          (consBounds (Nat.max (funcOutWidth (.zero 2) (fun i => ws3 i.succ))
            (funcOutWidth boundF ws3)) (fun r => ws3 r.succ)) =
          consBounds (ws 0)
            (consBounds (Nat.max (funcOutWidth (.zero 2) (fun i => ws3 i.succ))
              (funcOutWidth boundF ws3))
              (consBounds (ws 0) (fun _ : Fin 1 => ws 1))) := by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i1 =>
            cases i1 using Fin.cases with
            | zero => rfl
            | succ i2 =>
                cases i2 using Fin.cases with
                | zero => rfl
                | succ i3 => cases i3 using Fin.cases with | zero => rfl | succ i4 => nomatch i4
      have hCast := compileFuncCore_cast_ws bitNotStepFunc hBndEq c'
        (consWires curW (consWires prevW (fun q => rArgs.wires q.succ))) hiw b j
      have heS0' : (compileFuncCore bitNotStepFunc c'
          (castInputWires hBndEq (consWires curW (consWires prevW (fun q => rArgs.wires q.succ))))
          (castInputWires_lt hBndEq hiw)).circuit.Extends cTot := by
        rw [hCast.1]; exact heS0
      have hHiCur : ∀ m (hm : m < ws 0), t' + 1 ≤ m → qIff (.fvar (b + curW ⟨m, hm⟩)) .bot ∈ Γ' :=
        fun m hm htm =>
          hSub _ (shiftRightWires_bot_above (by omega) hcur hZ hHiBotC m hm htm)
      have hPosL : 0 < L := by omega
      have hTopCur : qIff (.fvar (b + curW
          ⟨t', Nat.lt_of_lt_of_le (Nat.lt_succ_self t') (Nat.le_trans ht'L hL)⟩)) .top ∈ Γ' :=
        hSub _ (shiftRightWires_top_at _ hPosL hL (by omega) hcur (hTopLC hPosL))
      let dS := g0StarB_bitNot_step_eval
        (castInputWires_lt hBndEq hiw)
        curW (inWires 0) prevW (inWires 1)
        rfl rfl rfl rfl L t' hL ht'L heS0' j hj
        (fun φ hφ => hSub φ (hDef φ hφ))
        (fun m hm hLm => hSub _ (hHiBotC m hm hLm))
        (fun hPos => hSub _ (hTopLC hPos))
        hHiCur hTopCur hP (Δ := Δ')
      exact dS.castHeadR (by dsimp only [targetSpec]; rw [hCast.2]))
    (fun t' ht'L {zW c' curW prevW hiw} hZ hcur heS1 j hj {Γ' Δ'} hSub hP => by
      have hBndEq : consBounds (ws3 0)
          (consBounds (Nat.max (funcOutWidth (.zero 2) (fun i => ws3 i.succ))
            (funcOutWidth boundF ws3)) (fun r => ws3 r.succ)) =
          consBounds (ws 0)
            (consBounds (Nat.max (funcOutWidth (.zero 2) (fun i => ws3 i.succ))
              (funcOutWidth boundF ws3))
              (consBounds (ws 0) (fun _ : Fin 1 => ws 1))) := by
        funext i
        cases i using Fin.cases with
        | zero => rfl
        | succ i1 =>
            cases i1 using Fin.cases with
            | zero => rfl
            | succ i2 =>
                cases i2 using Fin.cases with
                | zero => rfl
                | succ i3 => cases i3 using Fin.cases with | zero => rfl | succ i4 => nomatch i4
      have hCast := compileFuncCore_cast_ws bitNotStepFunc hBndEq c'
        (consWires curW (consWires prevW (fun q => rArgs.wires q.succ))) hiw b j
      have heS1' : (compileFuncCore bitNotStepFunc c'
          (castInputWires hBndEq (consWires curW (consWires prevW (fun q => rArgs.wires q.succ))))
          (castInputWires_lt hBndEq hiw)).circuit.Extends cTot := by
        rw [hCast.1]; exact heS1
      have hHiCur : ∀ m (hm : m < ws 0), t' + 1 ≤ m → qIff (.fvar (b + curW ⟨m, hm⟩)) .bot ∈ Γ' :=
        fun m hm htm =>
          hSub _ (shiftRightWires_bot_above (by omega) hcur hZ hHiBotC m hm htm)
      have hPosL : 0 < L := by omega
      have hTopCur : qIff (.fvar (b + curW
          ⟨t', Nat.lt_of_lt_of_le (Nat.lt_succ_self t') (Nat.le_trans ht'L hL)⟩)) .top ∈ Γ' :=
        hSub _ (shiftRightWires_top_at _ hPosL hL (by omega) hcur (hTopLC hPosL))
      let dS := g0StarB_bitNot_step_eval
        (castInputWires_lt hBndEq hiw)
        curW (inWires 0) prevW (inWires 1)
        rfl rfl rfl rfl L t' hL ht'L heS1' j hj
        (fun φ hφ => hSub φ (hDef φ hφ))
        (fun m hm hLm => hSub _ (hHiBotC m hm hLm))
        (fun hPos => hSub _ (hTopLC hPos))
        hHiCur hTopCur hP (Δ := Δ')
      exact dS.castHeadR (by dsimp only [targetSpec]; rw [hCast.2]))
    (fun t' ht'L {zW c' curW hiw rawW} WbdEq hrawB hbdB _ _ heLe {Γ' Δ'} hSub hRaw => by
      let rBdC := compileFuncCore boundF c'
        (consWires curW (fun i => rArgs.wires i.succ)) hiw
      let bdW : Fin (funcOutWidth boundF ws3) → Nat :=
        fun q => rBdC.wires ⟨q.val, by rw [WbdEq]; exact q.isLt⟩
      let sOnes : ∀ (q : Fin 1) (c'' : QCircuit), c'.LogicExtends c'' →
          CWireVec c'' (funcOutWidth (vec1 (.proj 1) q)
            (consBounds (ws3 0) (fun i => ws3 i.succ))) :=
        fun q c'' he =>
          let hSz := c'.size_le_of_extends (c'.extends_of_logicExtends he)
          compileFuncCore (vec1 (.proj 1) q) c''
            (consWires curW (fun i => rArgs.wires i.succ))
            (fun i r => Nat.lt_of_lt_of_le (hiw i r) hSz)
      let rOnesArgs := compileCWireFam c' sOnes
      have eBdC : rBdC.circuit.Extends cTot :=
        rBdC.circuit.extends_trans
          (rBdC.circuit.extends_of_logicExtends (addBvLeFlex rBdC.circuit rawW bdW hrawB hbdB).ext)
          heLe
      have hBdV : circuitBitVec b bdW = circuitBitVec b rBdC.wires := by
        have hWbd0 : funcOutWidth boundF (consBounds (ws3 0) (fun i => ws3 i.succ)) =
            funcOutWidth boundF ws3 := WbdEq
        cases hWbd0; rfl
      let E_ones := accumList (targetSpec onesWordTarget L (circuitBitVec b rBdC.wires)) (Wc + 2)
      let outLeF := QForm.fvar (b + (addBvLeFlex rBdC.circuit rawW bdW hrawB hbdB).wire)
      let ch := leChain_addBvLeFlex rawW bdW hrawB hbdB heLe b (E_ones ++ Γ')
        (fun φ hφ => List.mem_append_right _ (hSub φ (hDef φ hφ)))
      have hNWidth : Nat.max
          (Nat.max
            (funcOutWidth bitNotStepFunc
              (consBounds (ws3 0)
                (consBounds (Nat.max (funcOutWidth (.zero 2) (fun i => ws3 i.succ))
                  (funcOutWidth boundF ws3)) (fun r => ws3 r.succ))))
            (funcOutWidth bitNotStepFunc
              (consBounds (ws3 0)
                (consBounds (Nat.max (funcOutWidth (.zero 2) (fun i => ws3 i.succ))
                  (funcOutWidth boundF ws3)) (fun r => ws3 r.succ)))))
          (funcOutWidth boundF ws3) = Wc + 2 := by
        rw [hStepW, nat_max_self, hWbd]
        simp only [Nat.max_def]; split <;> omega
      let dLeCore := g0StarB_le_onesWord
        (bitVecAtom_circuitBitVec b rawW) (bitVecAtom_circuitBitVec b bdW) ch L
        (fun k hkL _ => by
          have hkN : k < Wc + 2 := by omega
          have hm := List.mem_append_left Γ'
            (mem_accumList_of_lt (targetSpec onesWordTarget L (circuitBitVec b rBdC.wires)) hkN)
          dsimp only [targetSpec, onesWordTarget] at hm
          simp only [hkL, ↓reduceIte] at hm
          rw [hBdV]; exact hm)
        (fun k hLk hkN => by
          rw [hNWidth] at hkN
          have hm := hRaw k hkN
          have hNotLt : ¬(k < t' + 1) := by omega
          dsimp only [targetSpec, bitNotStepTarget] at hm
          simp only [hNotLt, ↓reduceIte] at hm
          exact List.mem_append_right _ hm)
        (Δ := Δ')
      let dOnes := g0StarB_onesLen_fixedL rOnesArgs.wires rOnesArgs.lt L hL eBdC
        _ (Γ := Γ') (Δ := outLeF :: Δ')
        (fun φ hφ => hSub φ (hDef φ hφ))
        (fun m hm hLm => hSub _ (hHiBotC m hm hLm))
        (fun hPos => hSub _ (hTopLC hPos))
        (dLeCore.mono (polyCost_mono_consR _ _ Δ' outLeF))
      have ⟨hle0, hle1, hle2, hle3⟩ := bitNotLen_hLe_arith Wc Wa L hL
      have hEO_L : E_ones.length + ([] : List QForm).length ≤ Wc + 2 := by
        simp only [E_ones, accumList_length, List.length_nil, Nat.add_zero]
        exact Nat.le_refl _
      have hEO_Q : qListSize E_ones + qListSize [] ≤ (Wc + 2) * 9 := by
        simp only [E_ones, qListSize, Nat.add_zero]
        exact qListSize_accumList_le
          (targetSpec onesWordTarget L (circuitBitVec b rBdC.wires)) 9 (Wc + 2)
          (fun q _ => qSize_targetSpec_le qSize_onesWordTarget_le L
            (bitVecAtom_circuitBitVec b rBdC.wires) q)
      let dComb : GStarBounded 0 Γ' (outLeF :: Δ')
          (polyCost (PStep - 10) Γ' (outLeF :: Δ')) := by
        refine dOnes.mono ?_
        rw [hNWidth]
        have hW0Ones : funcOutWidth (vec1 (.proj 1) 0)
            (consBounds (ws3 0) (fun i => ws3 i.succ)) = Wc := rfl
        rw [hW0Ones]
        simpa only [List.nil_append] using
          polyCost_add_ext
            (P₁ := (Wc + 2 + 1) * (9000 + 1500) + 9000 + 1500)
            (P₂ := (Wc + 4) * (Wc + 4) * (Wc + 4) * (Wc + 4) * 5000000)
            (P := PStep - 10)
            (K₁ := Wc + 2) (Q₁ := (Wc + 2) * 9) (K₂ := 0) (Q₂ := 0)
            Γ' (outLeF :: Δ') E_ones [] [] []
            hEO_L hEO_Q (Nat.le_refl 0) (Nat.le_refl 0)
            hle0 hle1 hle2 hle2 hle3
      have hPStep10 : PStep - 10 + 1 + 2 ≤ PStep := by
        have hS1' : 1 ≤ S0 := by dsimp only [S0]; omega
        have hS6' : 1 ≤ S0 * S0 * S0 * S0 * S0 * S0 :=
          Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hS1' hS1') hS1') hS1') hS1') hS1'
        have h20 : 20 ≤ PStep := by
          have hm := Nat.mul_le_mul_right 30000000 hS6'
          rw [Nat.one_mul] at hm
          exact Nat.le_trans (by decide : 20 ≤ 30000000) hm
        exact (sub20_drop_bounds PStep h20).2
      exact (dComb.dropRPoly (R := outLeF) (Rsz := 1) (Nat.le_refl 1)).mono
        (polyCost_mono hPStep10 Γ' Δ'))
    (dCont.castL (by rw [← hContEq]))
  refine dLoop.mono (Nat.add_le_add_left (polyCost_mono ?_ Γ Δ) BCont)
  rw [hStepW, nat_max_self, hWout, hWbd, hWs30]
  exact bitNotLen_fixedL_arith (ws 0) (ws 1) L hL

end PNP.S12ToG1Star

