/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PhysicalTMWordVM

/-!
# Verified `WordVM` Stack, Pairing, Unranking, and Unary-Arithmetic Library in `Peano`

This module builds a verified library of reusable structured `WProg R` subroutines on top of
`PNP.PhysicalTMWordVM` (`WRunV`, `WRunV.whilePop_ind`), proving exact register transformations
and polynomial physical two-tape transition bounds inside `Peano`.

## Architecture

1. **Stack & Word Manipulation:**
   - `wClear`, `wRevMove`, `wDupRev`, `wAppendCopy`, `wCopy`, `wPushUnaryNat`, `wAppendUnaryLen`,
     and `wMakePairWord` (forming the self-delimiting binary pairing `pairWordHFS x y`).

2. **Direct Dyadic Unranking:**
   - `wDiv2Push` (unary division by `2` with remainder bit push) and `wWordUnrank` (exact
     internal dyadic unranking `wordUnrankHFS r`).

3. **Unary Subtraction & Rosenberg-Strong Unpairing:**
   - `wUnarySubFlag` (unary comparison and restoring/non-restoring subtraction) and `wUnaryUnpair`
     (exact Rosenberg-Strong unpairing matching FFL's `π₁` and `π₂`).

**Scope boundary:** All theorems are verified inside Lean 4 using only the standard axioms
`[propext, Quot.sound, Classical.choice]`, operating strictly on physical two-tape
`OracleTapeMachine` semantics (`WRunV`).
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PhysicalTMWordLib

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.OracleTapeMachine PNP.HFSWordTable PNP.WordNormalization
open PNP.ArithmeticCoding PNP.ArithmeticMachine PNP.ArithmeticInput
open PNP.ArithmeticEvaluator PNP.ArithmeticPowerLaws PNP.ArithmeticOracleCore
open PNP.ArithmeticCircuitClosure hiding revWord
open PNP.ArithmeticOracleSchedule PNP.BitLengthTFNPBridge
open PNP.TFNPUniversalQ4 (pa_ind_param)
open PNP.PhysicalTMPrimitives PNP.PhysicalTMWordVM

local notation "Seq" => FFL.FirstOrder.Arithmetic.Seq
local notation "wlen" => WordNormalization.length


local macro "ul_fast_pa" v:term : tactic => `(tactic| (
  have : ($v)↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := PNP.TFNPUniversalQ4.FastORing.instISigma1OfPeano;
  have : ($v)↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := PNP.TFNPUniversalQ4.FastORing.instPAminusOfPeano;
  have : CharZero $v := PNP.TFNPUniversalQ4.FastORingSimp.instCharZeroORing))

local macro "ul_fast_is1" v:term : tactic => `(tactic| (
  have : ($v)↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := PNP.TFNPUniversalQ4.FastORing.instPAminusOfISigma1;
  have : CharZero $v := PNP.TFNPUniversalQ4.FastORingSimp.instCharZeroORing))

private theorem ul_fin_succ_3 {n : Nat} : (Fin.succ (3 : Fin (n + 4))) = 4 := rfl
private theorem ul_fin_succ_4 {n : Nat} : (Fin.succ (4 : Fin (n + 5))) = 5 := rfl
private theorem ul_fin_succ_5 {n : Nat} : (Fin.succ (5 : Fin (n + 6))) = 6 := rfl
private theorem ul_fin_succ_6 {n : Nat} : (Fin.succ (6 : Fin (n + 7))) = 7 := rfl
private theorem ul_fin_succ_7 {n : Nat} : (Fin.succ (7 : Fin (n + 8))) = 8 := rfl
private theorem ul_fin_succ_8 {n : Nat} : (Fin.succ (8 : Fin (n + 9))) = 9 := rfl
private theorem ul_fin_succ_9 {n : Nat} : (Fin.succ (9 : Fin (n + 10))) = 10 := rfl
private theorem ul_fin_succ_10 {n : Nat} : (Fin.succ (10 : Fin (n + 11))) = 11 := rfl
private theorem ul_fin_succ_11 {n : Nat} : (Fin.succ (11 : Fin (n + 12))) = 12 := rfl
private theorem ul_fin_succ_12 {n : Nat} : (Fin.succ (12 : Fin (n + 13))) = 13 := rfl
private theorem ul_fin_succ_13 {n : Nat} : (Fin.succ (13 : Fin (n + 14))) = 14 := rfl
private theorem ul_fin_succ_14 {n : Nat} : (Fin.succ (14 : Fin (n + 15))) = 15 := rfl
private theorem ul_fin_succ_15 {n : Nat} : (Fin.succ (15 : Fin (n + 16))) = 16 := rfl
private theorem ul_fin_succ_16 {n : Nat} : (Fin.succ (16 : Fin (n + 17))) = 17 := rfl
private theorem ul_fin_succ_17 {n : Nat} : (Fin.succ (17 : Fin (n + 18))) = 18 := rfl
private theorem ul_fin_succ_18 {n : Nat} : (Fin.succ (18 : Fin (n + 19))) = 19 := rfl
private theorem ul_fin_succ_19 {n : Nat} : (Fin.succ (19 : Fin (n + 20))) = 20 := rfl
private theorem ul_cons_app_10 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 10) → α) :
    Matrix.vecCons a v 10 = v 9 := rfl
private theorem ul_cons_app_11 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 11) → α) :
    Matrix.vecCons a v 11 = v 10 := rfl
private theorem ul_cons_app_12 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 12) → α) :
    Matrix.vecCons a v 12 = v 11 := rfl
private theorem ul_cons_app_13 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 13) → α) :
    Matrix.vecCons a v 13 = v 12 := rfl
private theorem ul_cons_app_14 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 14) → α) :
    Matrix.vecCons a v 14 = v 13 := rfl
private theorem ul_cons_app_15 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 15) → α) :
    Matrix.vecCons a v 15 = v 14 := rfl
private theorem ul_cons_app_16 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 16) → α) :
    Matrix.vecCons a v 16 = v 15 := rfl
private theorem ul_cons_app_17 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 17) → α) :
    Matrix.vecCons a v 17 = v 16 := rfl
private theorem ul_cons_app_18 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 18) → α) :
    Matrix.vecCons a v 18 = v 17 := rfl
private theorem ul_cons_app_19 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 19) → α) :
    Matrix.vecCons a v 19 = v 18 := rfl
private theorem ul_cons_app_20 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 20) → α) :
    Matrix.vecCons a v 20 = v 19 := rfl
private theorem ul_op_num_val {α : Type*} [ORingStructure α] (n : Nat) (v : Fin 0 → α) :
    (Semiterm.Operator.numeral ℒₒᵣ n).val v = ORingStructure.numeral n := by
  rw [show v = ![] from funext fun i => Fin.elim0 i]; simp
private theorem ul_op_add_val {α : Type*} [ORingStructure α] (v : Fin 2 → α) :
    (Semiterm.Operator.Add.add (L := ℒₒᵣ)).val v = v 0 + v 1 := by
  rw [Matrix.fun_eq_vec_two v]; simp
private theorem ul_op_mul_val {α : Type*} [ORingStructure α] (v : Fin 2 → α) :
    (Semiterm.Operator.Mul.mul (L := ℒₒᵣ)).val v = v 0 * v 1 := by
  rw [Matrix.fun_eq_vec_two v]; simp
private theorem ul_comp₅ {α β : Type*} (g : α → β) (a b c d e : α) :
    g ∘ ![a, b, c, d, e] = ![g a, g b, g c, g d, g e] :=
  funext fun ⟨i, hi⟩ => match i with
    | 0 | 1 | 2 | 3 | 4 => rfl
    | _ + 5 => absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 5 _))
private theorem ul_comp₆ {α β : Type*} (g : α → β) (a b c d e f : α) :
    g ∘ ![a, b, c, d, e, f] = ![g a, g b, g c, g d, g e, g f] :=
  funext fun ⟨i, hi⟩ => match i with
    | 0 | 1 | 2 | 3 | 4 | 5 => rfl
    | _ + 6 => absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 6 _))
private theorem ul_comp₇ {α β : Type*} (g : α → β) (a b c d e f h : α) :
    g ∘ ![a, b, c, d, e, f, h] = ![g a, g b, g c, g d, g e, g f, g h] :=
  funext fun ⟨i, hi⟩ => match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl
    | _ + 7 => absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 7 _))
private theorem ul_comp₈ {α β : Type*} (g : α → β) (a b c d e f h k : α) :
    g ∘ ![a, b, c, d, e, f, h, k] = ![g a, g b, g c, g d, g e, g f, g h, g k] :=
  funext fun ⟨i, hi⟩ => match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl
    | _ + 8 => absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 8 _))

local syntax "ul_evalb_simp" " [" Lean.Parser.Tactic.simpLemma,* "]"
  (Lean.Parser.Tactic.location)? : tactic
local macro_rules
  | `(tactic| ul_evalb_simp [$ts,*] $[$loc]?) => `(tactic| simp only [
      $ts,*, Semiformula.Evalb, Function.comp_apply, Nat.succ_eq_add_one, Nat.reduceAdd,
      Fin.isValue, Fin.Fin1.eq_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Fin.succ_two_eq_three, ul_fin_succ_3, ul_fin_succ_4, ul_fin_succ_5, ul_fin_succ_6,
      ul_fin_succ_7, ul_fin_succ_8, ul_fin_succ_9, ul_fin_succ_10, ul_fin_succ_11,
      ul_fin_succ_12, ul_fin_succ_13, ul_fin_succ_14, ul_fin_succ_15, ul_fin_succ_16,
      ul_fin_succ_17, ul_fin_succ_18, ul_fin_succ_19,
      Bounding.HierarchySymbol.Semiformula.val_mkSigma,
      Bounding.HierarchySymbol.Semiformula.val_mkPi,
      Bounding.HierarchySymbol.Semiformula.val_sigma,
      Bounding.HierarchySymbol.Defined.iff,
      Semiformula.eval_ex, Semiformula.eval_all, Semiformula.eval_ballLT,
      Semiformula.eval_bexsLT, Semiformula.eval_ballLE, Semiformula.eval_bexsLE,
      eval_bexsLTSucc', eval_ballLTSucc',
      Semiformula.eval_substs, Semiformula.eval_operator, Semiformula.eval_rel,
      Rewriting.subst1_bvar0_eq,
      LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_or,
      LogicalConnective.HomClass.map_neg, LogicalConnective.HomClass.map_imply,
      LogicalConnective.HomClass.map_iff,
      LogicalConnective.Prop.and_eq, LogicalConnective.Prop.or_eq,
      LogicalConnective.Prop.neg_eq, LogicalConnective.Prop.arrow_eq,
      LogicalConnective.Prop.iff_eq,
      Semiterm.val_bvar, Semiterm.val_operator, ul_op_num_val, ul_op_add_val, ul_op_mul_val,
      Matrix.comp₀, Matrix.comp₁, Matrix.comp₂, Matrix.comp₃, Matrix.comp₄,
      ul_comp₅, ul_comp₆, ul_comp₇, ul_comp₈,
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_app_two,
      Matrix.cons_app_three, Matrix.cons_app_four, Matrix.cons_app_five, Matrix.cons_app_six,
      Matrix.cons_app_seven, Matrix.cons_app_eight, Language.TermRec.Construction.cons_app_9,
      ul_cons_app_10, ul_cons_app_11, ul_cons_app_12, ul_cons_app_13, ul_cons_app_14,
      ul_cons_app_15, ul_cons_app_16, ul_cons_app_17, ul_cons_app_18, ul_cons_app_19,
      ul_cons_app_20,
      Tarski.Structure.Mul.mul, Tarski.Structure.LE.le,
      Tarski.Structure.eq_iff_eq, Tarski.Structure.lt_iff_lt,
      ORingStructure.zero_eq_zero, ORingStructure.one_eq_one, numeral_two_eq_two,
      numeral_three_eq_three, numeral_eq_natCast, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one,
      pi₁_pair, pi₂_pair, ↓existsAndEq, exists_and_left, exists_eq_left, exists_eq_right,
      exists_eq_right_right, exists_eq_left', exists_eq_right', forall_eq, forall_eq',
      true_and, and_true, ne_eq] $[$loc]?)

/-! ### `WordVM` Stack, Unranking, and Unary-Arithmetic Subroutines -/

/-- Clear register `r` to `0`. -/
def wClear {R : Nat} (r : Fin R) : WProg R :=
  .whilePop r .nop .nop

/-- Pop all bits of `src` and push them (in reverse) onto `dst`. -/
def wRevMove {R : Nat} (src dst : Fin R) : WProg R :=
  .whilePop src (.push dst false) (.push dst true)

/-- Pop all bits of `src` and push each bit (in reverse) onto both `a` and `b`. -/
def wDupRev {R : Nat} (src a b : Fin R) : WProg R :=
  .whilePop src (.seq (.push a false) (.push b false)) (.seq (.push a true) (.push b true))

/-- Copy `src` verbatim into `dst` using blank scratch `tmp` (preserving `src` and `tmp = 0`). -/
def wCopy {R : Nat} (src dst tmp : Fin R) : WProg R :=
  .seq (wClear dst) (.seq (wRevMove src tmp) (wDupRev tmp src dst))

/-- Append `src` verbatim onto `dst` using blank scratch `tmp` (preserving `src` and `tmp = 0`). -/
def wAppendCopy {R : Nat} (src dst tmp : Fin R) : WProg R :=
  .seq (wRevMove src tmp) (wDupRev tmp src dst)

/-- Append `1^{lh (regs src)}` onto `dst` using blank scratch `tmp` (preserving `src` and `tmp = 0`). -/
def wAppendUnaryLen {R : Nat} (src dst tmp : Fin R) : WProg R :=
  .seq (wRevMove src tmp)
    (.whilePop tmp (.seq (.push src false) (.push dst true)) (.seq (.push src true) (.push dst true)))

/-- Form `pairWordHFS (regs xReg) (regs yReg)` in `xyReg` using blank scratch `tmp`. -/
def wMakePairWord {R : Nat} (xReg yReg xyReg tmp : Fin R) : WProg R :=
  .seq (wClear xyReg) <|
  .seq (wAppendUnaryLen xReg xyReg tmp) <|
  .seq (.push xyReg false) <|
  .seq (wAppendCopy xReg xyReg tmp) <|
  wAppendCopy yReg xyReg tmp

/-- One step of unary division by `2` on `rReg`, pushing the remainder bit onto `yReg` and
storing the quotient in `rReg` via blank scratch `tmp`. -/
def wDiv2Push {R : Nat} (rReg yReg tmp flagReg : Fin R) : WProg R :=
  .seq (.push flagReg true) <|
  .whilePop flagReg .nop <|
    .popBranch rReg
      (.seq (.push yReg false) (wRevMove tmp rReg))
      (.popBranch rReg
        (.seq (.push yReg true) (wRevMove tmp rReg))
        (.seq (.push tmp true) (.push flagReg true))
        (.seq (.push tmp true) (.push flagReg true)))
      (.popBranch rReg
        (.seq (.push yReg true) (wRevMove tmp rReg))
        (.seq (.push tmp true) (.push flagReg true))
        (.seq (.push tmp true) (.push flagReg true)))

/-- Direct dyadic unranking in `WordVM`: given `rReg = unaryWord r` and blank `yReg, tmp, flagReg`,
computes `yReg = wordUnrankHFS r` and clears `rReg`. -/
def wWordUnrank {R : Nat} (rReg yReg tmp flagReg : Fin R) : WProg R :=
  .whilePop rReg (wDiv2Push rReg yReg tmp flagReg) (wDiv2Push rReg yReg tmp flagReg)

/-- Unary comparison/subtraction writing result directly into `resFlag` (`0` = `a < b`, `[1]` = `b ≤ a`),
restoring `aReg` on `a < b` and setting `aReg = unaryWord (a - b)` on `b ≤ a`, always preserving `bReg`. -/
def wUnarySubFlag {R : Nat} (aReg bReg tmpA tmpB flagReg resFlag : Fin R) : WProg R :=
  .seq (wClear resFlag) <|
  .seq (.push flagReg true) <|
  .whilePop flagReg .nop <|
    .popBranch bReg
      (.seq (wRevMove tmpB bReg) (.seq (wClear tmpA) (.push resFlag true)))
      (.seq (.push tmpB true)
        (.popBranch aReg
          (.seq (wRevMove tmpB bReg) (wRevMove tmpA aReg))
          (.seq (.push tmpA true) (.push flagReg true))
          (.seq (.push tmpA true) (.push flagReg true))))
      (.seq (.push tmpB true)
        (.popBranch aReg
          (.seq (wRevMove tmpB bReg) (wRevMove tmpA aReg))
          (.seq (.push tmpA true) (.push flagReg true))
          (.seq (.push tmpA true) (.push flagReg true))))

/-- Rosenberg-Strong unary unpairing: given `nReg = unaryWord n` and blank scratch registers
`aReg, bReg, mReg, oddReg, tmpA, tmpB, flagReg, resFlag`, sets `aReg = unaryWord (π₁ n)`,
`bReg = unaryWord (π₂ n)`, and clears all other listed registers to `0`. -/
def wUnaryUnpair {R : Nat} (nReg aReg bReg mReg oddReg tmpA tmpB flagReg resFlag : Fin R) : WProg R :=
  .seq (.push oddReg true) <|
  .seq (.push flagReg true) <|
  .seq (.whilePop flagReg .nop <|
    .seq (wUnarySubFlag nReg oddReg tmpA tmpB resFlag aReg) <|
    .popBranch aReg
      (wClear oddReg)
      (.seq (.push mReg true) (.seq (.push oddReg true) (.seq (.push oddReg true) (.push flagReg true))))
      (.seq (.push mReg true) (.seq (.push oddReg true) (.seq (.push oddReg true) (.push flagReg true))))) <|
  .seq (wUnarySubFlag nReg mReg tmpA tmpB flagReg resFlag) <|
  .popBranch resFlag
    (.seq (wRevMove nReg aReg) (wRevMove mReg bReg))
    (.seq (wRevMove mReg aReg) (wRevMove nReg bReg))
    (.seq (wRevMove mReg aReg) (wRevMove nReg bReg))

/-- Push a fixed standard natural number `n : Nat` in unary (`1^n`) onto register `r`. -/
def wPushUnaryNat {R : Nat} (r : Fin R) : Nat → WProg R
  | 0 => .nop
  | n + 1 => .seq (.push r true) (wPushUnaryNat r n)

section Section2BLibProofs
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]

/-- Exact `WRunV` specification of `wClear r`: clears register `r` to `0` in
`≤ (lh (regs r) + 1) * (10 * totLen regs + 10 * R + 7)` transitions. -/
theorem wClear_runV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} (r : Fin R)
    (param : V) (regs : Fin R → V) (hW : AllWords regs) :
    WRunV hO (wClear r) param regs (slotSet regs r 0) 0
      ((lh (regs r) + 1) * (10 * totLen regs + 10 * (R : V) + 7)) := by
  ul_fast_pa V
  let n := lh (regs r)
  let C : V := 10 * totLen regs + 10 * (R : V) + 7
  let regsK : V → Fin R → V := fun k => slotSet regs r (sliceWord (regs r) 0 (n - k))
  let BK : V → V := fun k => k * C
  let StepDef : ArithmeticSemisentence 3 :=
    “out k pV. ∃ rVec0 w0 l0 c0 nk sw rvk bk,
      !pi₁Def rVec0 pV ∧ !pi₂Def c0 pV ∧ !znthDef w0 rVec0 ↑r.val ∧
      !lhDef l0 w0 ∧ !subDef nk l0 k ∧ !sliceWordDef.val sw w0 0 nk ∧
      !(vecSetDef R r).val rvk rVec0 sw ∧ bk = k * c0 ∧ !pairDef out rvk bk”
  have hStepDef : ∀ k out : V, StepDef.Evalb ![out, k, ⟪packRegs R regs, C⟫] ↔
      out = ⟪packRegs R (regsK k), BK k⟫ := by
    intro k out
    ul_evalb_simp [StepDef, vecSetDef_eval, unpackRegs_packRegs, znth_packRegs, regsK, BK, n]
  have hStep : ∀ k : V, k < n →
      ∃ w' b dB : V, AllWords (regsK k) ∧ Word w' ∧ (b = 0 ∨ b = 1) ∧ regsK k r = w' ⁀' b ∧
        BK k + ((10 * totLen (regsK k) + 10 * (R : V) + 6) + dB) ≤ BK (k + 1) ∧
        WRunV hO (if b = 0 then .nop else .nop) param (slotSet (regsK k) r w') (regsK (k + 1)) 0 dB := by
    intro k hk
    have hnk_eq : n - k = (n - (k + 1)) + 1 := by
      have h1 : (n - k) + k = n := sub_add_self_of_le (le_of_lt hk)
      have h2 : (n - (k + 1)) + (k + 1) = n := sub_add_self_of_le (lt_iff_succ_le.mp hk)
      have h3 : ((n - (k + 1)) + 1) + k = n := by
        calc ((n - (k + 1)) + 1) + k = (n - (k + 1)) + (k + 1) := by ac_rfl
          _ = n := h2
      exact (add_left_inj k).mp (h1.trans h3.symm)
    have hnk1_le : 0 + (n - (k + 1)) ≤ n := by
      rw [zero_add]; exact le_trans le_self_add (by rw [sub_add_self_of_le (lt_iff_succ_le.mp hk)])
    have hnk_le : 0 + (n - k) ≤ n := by
      rw [zero_add]; exact le_trans le_self_add (by rw [sub_add_self_of_le (le_of_lt hk)])
    have hwK : Word (sliceWord (regs r) 0 (n - k)) := sliceWord_word (hW r) hnk_le
    have hw' : Word (sliceWord (regs r) 0 (n - (k + 1))) := sliceWord_word (hW r) hnk1_le
    have hWk : AllWords (regsK k) := allWords_slotSet hW hwK
    have hbLt : znth (regs r) (n - (k + 1)) < 2 := (hW r).2 _ (by
      have hlt : n - (k + 1) < (n - (k + 1)) + 1 := lt_add_one _
      rw [← hnk_eq] at hlt
      have hnk_le' : n - k ≤ n := by rw [zero_add] at hnk_le; exact hnk_le
      exact lt_of_lt_of_le hlt hnk_le')
    have hb01 : znth (regs r) (n - (k + 1)) = 0 ∨ znth (regs r) (n - (k + 1)) = 1 := by
      rcases zero_or_succ (znth (regs r) (n - (k + 1))) with h0 | ⟨j, hj⟩
      · exact Or.inl h0
      · rcases zero_or_succ j with rfl | ⟨j', rfl⟩
        · exact Or.inr (by simpa using hj)
        · exfalso; rw [hj] at hbLt
          exact not_le_of_gt hbLt (by
            rw [show (2 : V) = 0 + 1 + 1 by norm_num]
            exact add_le_add_left (add_le_add_left (Arithmetic.zero_le j') 1) 1)
    have hSnoc : regsK k r = sliceWord (regs r) 0 (n - (k + 1)) ⁀' znth (regs r) (n - (k + 1)) := by
      simp only [regsK, slotSet, ↓reduceIte]
      rw [hnk_eq, sliceWord_succ, zero_add]
    have hTotLe : totLen (regsK k) ≤ totLen regs := by
      apply totLen_slotSet_le_of_le
      rw [sliceWord_lh]; rw [zero_add] at hnk_le; exact hnk_le
    have hSlotEq : slotSet (regsK k) r (sliceWord (regs r) 0 (n - (k + 1))) = regsK (k + 1) := by
      funext j; by_cases hj : j = r <;> simp [regsK, slotSet, hj]
    refine ⟨sliceWord (regs r) 0 (n - (k + 1)), znth (regs r) (n - (k + 1)), 1, hWk, hw', hb01, hSnoc, ?_, ?_⟩
    · simp only [BK, add_mul, one_mul]
      apply add_le_add_right
      dsimp only [C]
      have h10 : 10 * totLen (regsK k) ≤ 10 * totLen regs := Arithmetic.mul_le_mul_left hTotLe
      calc (10 * totLen (regsK k) + 10 * (R : V) + 6) + 1
          = 10 * totLen (regsK k) + 10 * (R : V) + 7 := by simp only [add_assoc]; norm_num
        _ ≤ 10 * totLen regs + 10 * (R : V) + 7 := add_le_add_left (add_le_add_left h10 _) 7
    · rw [hSlotEq]; split_ifs <;> exact WRunV.nop hO param (regsK (k + 1))
  have hRegs0 : regsK 0 = regs := by
    funext j; by_cases hj : j = r
    · subst hj; simp only [regsK, slotSet, ↓reduceIte, Arithmetic.sub_zero, n, sliceWord_self (hW j).1]
    · simp [regsK, slotSet, hj]
  have hRegsN : regsK n = slotSet regs r 0 := by
    funext j; by_cases hj : j = r
    · subst hj; simp only [regsK, slotSet, ↓reduceIte, Arithmetic.sub_self, sliceWord_zero]
    · simp [regsK, slotSet, hj]
  have hEnd : WRunV hO (wClear r) param (regsK n) (slotSet regs r 0) 0 C := by
    rw [hRegsN]
    have hWn : AllWords (slotSet regs r 0) := allWords_slotSet hW word_zero
    have hEmpty := WRunV.whilePop_empty hO r .nop .nop param (slotSet regs r 0) hWn (by simp [slotSet])
    refine hEmpty.weaken ?_
    have hTotN : totLen (slotSet regs r 0) ≤ totLen regs :=
      totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])
    dsimp only [C]
    calc 10 * totLen (slotSet regs r 0) + 10 * (R : V) + 6
        ≤ 10 * totLen regs + 10 * (R : V) + 6 :=
          add_le_add_left (add_le_add_left (Arithmetic.mul_le_mul_left hTotN) _) 6
      _ ≤ 10 * totLen regs + 10 * (R : V) + 7 := add_le_add_right (by norm_num) _
  have hMain := WRunV.whilePop_ind StepDef ⟪packRegs R regs, C⟫ regsK BK hStepDef hStep hEnd
  rw [hRegs0] at hMain
  simpa only [wClear, BK, add_mul, one_mul, C, n] using hMain

/-- Exact `WRunV` specification of `wRevMove src dst` (`src ≠ dst`): pops `src` onto `dst` in reverse
(`totLen` invariant) in `≤ (lh (regs src) + 1) * (2 * wUnit R (totLen regs))` transitions. -/
theorem wRevMove_runV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} {src dst : Fin R} (hne : src ≠ dst)
    (param : V) (regs : Fin R → V) (hW : AllWords regs) :
    WRunV hO (wRevMove src dst) param regs
      (slotSet (slotSet regs src 0) dst (concatWord (regs dst) (revWord (regs src)))) 0
      ((lh (regs src) + 1) * (2 * wUnit R (totLen regs))) := by
  ul_fast_pa V
  let n := lh (regs src)
  let C : V := 2 * wUnit R (totLen regs)
  let regsK : V → Fin R → V := fun k =>
    slotSet (slotSet regs src (sliceWord (regs src) 0 (n - k))) dst
      (concatWord (regs dst) (revWordIter (regs src) k))
  let BK : V → V := fun k => k * C
  let StepDef : ArithmeticSemisentence 3 :=
    “out k pV. ∃ rVec0 ws wd l0 c0 nk sw rv c1 r1 r2 bk,
      !pi₁Def rVec0 pV ∧ !pi₂Def c0 pV ∧ !znthDef ws rVec0 ↑src.val ∧ !znthDef wd rVec0 ↑dst.val ∧
      !lhDef l0 ws ∧ !subDef nk l0 k ∧ !sliceWordDef.val sw ws 0 nk ∧
      !revWordIterDef.val rv k ws ∧ !concatWordDef c1 wd rv ∧
      !(vecSetDef R src).val r1 rVec0 sw ∧ !(vecSetDef R dst).val r2 r1 c1 ∧
      bk = k * c0 ∧ !pairDef out r2 bk”
  have hStepDef : ∀ k out : V, StepDef.Evalb ![out, k, ⟪packRegs R regs, C⟫] ↔
      out = ⟪packRegs R (regsK k), BK k⟫ := fun k out => by
    ul_evalb_simp [StepDef, vecSetDef_eval, unpackRegs_packRegs, znth_packRegs, regsK, BK, n]
  have hStep : ∀ k : V, k < n →
      ∃ w' b dB : V, AllWords (regsK k) ∧ Word w' ∧ (b = 0 ∨ b = 1) ∧ regsK k src = w' ⁀' b ∧
        BK k + ((10 * totLen (regsK k) + 10 * (R : V) + 6) + dB) ≤ BK (k + 1) ∧
        WRunV hO (if b = 0 then .push dst false else .push dst true) param
          (slotSet (regsK k) src w') (regsK (k + 1)) 0 dB := by
    intro k hk
    obtain ⟨hwK, hw', hb01, hLhK, hSnoc⟩ := word_slice_peel (hW src) hk
    have hRevK : Word (revWordIter (regs src) k) := revWordIter_word (hW src) (le_of_lt hk)
    have hWk : AllWords (regsK k) :=
      allWords_slotSet (allWords_slotSet hW hwK) (concatWord_word _ _)
    have hWk' : AllWords (slotSet (regsK k) src (sliceWord (regs src) 0 (n - (k + 1)))) :=
      allWords_slotSet hWk hw'
    have hTotEq : totLen (regsK k) = totLen regs := by
      have h1 := totLen_slotSet_add (slotSet regs src (sliceWord (regs src) 0 (n - k))) dst
        (concatWord (regs dst) (revWordIter (regs src) k))
      have h2 := totLen_slotSet_add regs src (sliceWord (regs src) 0 (n - k))
      have hDst : slotSet regs src (sliceWord (regs src) 0 (n - k)) dst = regs dst := by
        simp [slotSet, hne.symm]
      rw [hDst, concatWord_lh, length_of_word (hW dst), length_of_word hRevK,
        lh_revWordIter (hW src) (le_of_lt hk)] at h1
      have hsum : (n - k) + k = n := sub_add_self_of_le (le_of_lt hk)
      have h3 : totLen (regsK k) + (lh (regs dst) + n) = totLen regs + (lh (regs dst) + n) := by
        calc totLen (regsK k) + (lh (regs dst) + n)
            = (totLen (regsK k) + lh (regs dst)) + n := by ac_rfl
          _ = (totLen (slotSet regs src (sliceWord (regs src) 0 (n - k))) + (lh (regs dst) + k)) + n := by
              rw [h1]
          _ = (totLen (slotSet regs src (sliceWord (regs src) 0 (n - k))) + n) + (lh (regs dst) + k) := by ac_rfl
          _ = (totLen regs + lh (sliceWord (regs src) 0 (n - k))) + (lh (regs dst) + k) := by rw [h2]
          _ = totLen regs + lh (regs dst) + ((n - k) + k) := by rw [hLhK]; ac_rfl
          _ = totLen regs + (lh (regs dst) + n) := by rw [hsum]; ac_rfl
      exact (add_left_inj _).mp h3
    have hTot' : totLen (slotSet (regsK k) src (sliceWord (regs src) 0 (n - (k + 1)))) ≤ totLen regs := by
      rw [← hTotEq]
      apply totLen_slotSet_le_of_le
      simp only [regsK, slotSet, hne, ↓reduceIte]
      rw [hSnoc, hw'.1.lh_seqCons]; exact le_self_add
    have hSrcEq : regsK k src = sliceWord (regs src) 0 (n - (k + 1)) ⁀' znth (regs src) (n - (k + 1)) := by
      simpa [regsK, slotSet, hne] using hSnoc
    let b := znth (regs src) (n - (k + 1))
    refine ⟨sliceWord (regs src) 0 (n - (k + 1)), b, wUnit R (totLen regs), hWk, hw', hb01, hSrcEq, ?_, ?_⟩
    · simp only [BK, add_mul, one_mul, C, two_mul]
      apply add_le_add_right
      exact add_le_add_left (wStep_le_wUnit (le_of_eq hTotEq)) _
    · have hPushEq : ∀ (bb : Bool),
          (if bb then (1 : V) else 0) = b →
          slotSet (slotSet (regsK k) src (sliceWord (regs src) 0 (n - (k + 1)))) dst
            (slotSet (regsK k) src (sliceWord (regs src) 0 (n - (k + 1))) dst ⁀' (if bb then 1 else 0)) =
            regsK (k + 1) := by
        intro bb hbb
        have hdst0 : slotSet (regsK k) src (sliceWord (regs src) 0 (n - (k + 1))) dst =
            concatWord (regs dst) (revWordIter (regs src) k) := by simp [regsK, slotSet, hne.symm]
        have hbLt : b < 2 := by
          rcases hb01 with h0 | h1
          · rw [show b = 0 from h0]; norm_num
          · rw [show b = 1 from h1]; norm_num
        have hRevSucc : revWordIter (regs src) k ⁀' b = revWordIter (regs src) (k + 1) := by
          rw [revWordIter_succ]
        rw [hdst0, hbb, ← concatWord_seqCons (hW dst) hRevK hbLt, hRevSucc]
        funext j
        by_cases hjd : j = dst
        · rw [hjd]; simp [regsK, slotSet]
        · by_cases hjs : j = src
          · rw [hjs]; simp [regsK, slotSet, hne]
          · simp [regsK, slotSet, hjd, hjs]
      rcases hb01 with h0 | h1
      · have hb0 : b = 0 := h0
        simp only [hb0, ↓reduceIte]
        have hp := WRunV.push hO dst false param _ hWk'
        rw [hPushEq false hb0.symm] at hp
        exact hp.weaken (wStep_le_wUnit hTot')
      · have hb1 : b = 1 := h1
        have h10 : (1 : V) ≠ 0 := Arithmetic.one_ne_zero
        simp only [hb1, h10, ↓reduceIte]
        have hp := WRunV.push hO dst true param _ hWk'
        rw [hPushEq true hb1.symm] at hp
        exact hp.weaken (wStep_le_wUnit hTot')
  have hRegs0 : regsK 0 = regs := by
    funext j; by_cases hjd : j = dst
    · rw [hjd]; simp [regsK, slotSet, concatWord_zero_right (hW dst)]
    · by_cases hjs : j = src
      · rw [hjs]; simp [regsK, slotSet, hne, n, sliceWord_self (hW src).1]
      · simp [regsK, slotSet, hjd, hjs]
  have hRegsN : regsK n = slotSet (slotSet regs src 0) dst (concatWord (regs dst) (revWord (regs src))) := by
    funext j; by_cases hjd : j = dst
    · rw [hjd]; simp [regsK, slotSet, revWord, n]
    · by_cases hjs : j = src
      · rw [hjs]; simp [regsK, slotSet, hne]
      · simp [regsK, slotSet, hjd, hjs]
  have hEnd : WRunV hO (wRevMove src dst) param (regsK n) (regsK n) 0 C := by
    have hWn : AllWords (regsK n) := by
      rw [hRegsN]; exact allWords_slotSet (allWords_slotSet hW word_zero) (concatWord_word _ _)
    have hTotN : totLen (regsK n) ≤ totLen regs := by
      rw [hRegsN]
      have h1 := totLen_slotSet_add (slotSet regs src 0) dst (concatWord (regs dst) (revWord (regs src)))
      have h2 := totLen_slotSet_add regs src 0
      have hDst : slotSet regs src 0 dst = regs dst := by simp [slotSet, hne.symm]
      rw [hDst, concatWord_lh, length_of_word (hW dst), length_of_word (revWord_word (hW src)),
        lh_revWord (hW src)] at h1
      have h3 : totLen (slotSet (slotSet regs src 0) dst (concatWord (regs dst) (revWord (regs src)))) +
          (lh (regs dst) + lh (regs src)) = totLen regs + (lh (regs dst) + lh (regs src)) := by
        calc _ = (totLen (slotSet (slotSet regs src 0) dst (concatWord (regs dst) (revWord (regs src)))) +
                lh (regs dst)) + lh (regs src) := by ac_rfl
          _ = (totLen (slotSet regs src 0) + lh (regs src)) + (lh (regs dst) + lh (regs src)) := by rw [h1]; ac_rfl
          _ = totLen regs + (lh (regs dst) + lh (regs src)) := by rw [h2]; simp [add_comm]
      exact le_of_eq ((add_left_inj _).mp h3)
    exact (WRunV.whilePop_empty hO src (.push dst false) (.push dst true) param (regsK n) hWn
      (by rw [hRegsN]; simp [slotSet, hne])).weaken
      ((wStep_le_wUnit hTotN).trans (by dsimp only [C]; rw [two_mul]; exact le_self_add))
  have hMain := WRunV.whilePop_ind StepDef ⟪packRegs R regs, C⟫ regsK BK hStepDef hStep hEnd
  rw [hRegs0, hRegsN] at hMain
  simpa only [wRevMove, BK, add_mul, one_mul, C, n] using hMain

/-- Exact `WRunV` specification of `wDupRev src a b` (pairwise distinct): pops `src` and appends
`revWord (regs src)` to both `a` and `b` in `≤ (lh (regs src) + 1) * (3 * wUnit R (2 * totLen regs))` transitions. -/
theorem wDupRev_runV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} {src a b : Fin R}
    (hsa : src ≠ a) (hsb : src ≠ b) (hab : a ≠ b)
    (param : V) (regs : Fin R → V) (hW : AllWords regs) :
    WRunV hO (wDupRev src a b) param regs
      (slotSet (slotSet (slotSet regs src 0) a (concatWord (regs a) (revWord (regs src))))
        b (concatWord (regs b) (revWord (regs src)))) 0
      ((lh (regs src) + 1) * (3 * wUnit R (2 * totLen regs))) := by
  ul_fast_pa V
  let n := lh (regs src)
  let M : V := 2 * totLen regs
  let C : V := 3 * wUnit R M
  let regsK : V → Fin R → V := fun k =>
    slotSet (slotSet (slotSet regs src (sliceWord (regs src) 0 (n - k)))
      a (concatWord (regs a) (revWordIter (regs src) k)))
      b (concatWord (regs b) (revWordIter (regs src) k))
  let BK : V → V := fun k => k * C
  let StepDef : ArithmeticSemisentence 3 :=
    “out k pV. ∃ rVec0 ws wa wb l0 c0 nk sw rv ca cb r1 r2 r3 bk,
      !pi₁Def rVec0 pV ∧ !pi₂Def c0 pV ∧ !znthDef ws rVec0 ↑src.val ∧
      !znthDef wa rVec0 ↑a.val ∧ !znthDef wb rVec0 ↑b.val ∧
      !lhDef l0 ws ∧ !subDef nk l0 k ∧ !sliceWordDef.val sw ws 0 nk ∧
      !revWordIterDef.val rv k ws ∧ !concatWordDef ca wa rv ∧ !concatWordDef cb wb rv ∧
      !(vecSetDef R src).val r1 rVec0 sw ∧ !(vecSetDef R a).val r2 r1 ca ∧
      !(vecSetDef R b).val r3 r2 cb ∧ bk = k * c0 ∧ !pairDef out r3 bk”
  have hStepDef : ∀ k out : V, StepDef.Evalb ![out, k, ⟪packRegs R regs, C⟫] ↔
      out = ⟪packRegs R (regsK k), BK k⟫ := fun k out => by
    ul_evalb_simp [StepDef, vecSetDef_eval, unpackRegs_packRegs, znth_packRegs, regsK, BK, n]
  have hSrcLeTot : n ≤ totLen regs := lh_slot_le_totLen regs src
  have hTotLe : ∀ k : V, k ≤ n → totLen (regsK k) = totLen regs + k := by
    intro k hk
    have hRevK := revWordIter_word (hW src) hk
    have hS0 := totLen_slotSet_add regs src (sliceWord (regs src) 0 (n - k))
    have hSa := totLen_slotSet_add (slotSet regs src (sliceWord (regs src) 0 (n - k))) a
      (concatWord (regs a) (revWordIter (regs src) k))
    have hSb := totLen_slotSet_add
      (slotSet (slotSet regs src (sliceWord (regs src) 0 (n - k))) a
        (concatWord (regs a) (revWordIter (regs src) k)))
      b (concatWord (regs b) (revWordIter (regs src) k))
    have hAeq : slotSet regs src (sliceWord (regs src) 0 (n - k)) a = regs a := by simp [slotSet, hsa.symm]
    have hBeq : slotSet (slotSet regs src (sliceWord (regs src) 0 (n - k))) a
        (concatWord (regs a) (revWordIter (regs src) k)) b = regs b := by
      simp [slotSet, hab.symm, hsb.symm]
    rw [hAeq, concatWord_lh, length_of_word (hW a), length_of_word hRevK, lh_revWordIter (hW src) hk] at hSa
    rw [hBeq, concatWord_lh, length_of_word (hW b), length_of_word hRevK, lh_revWordIter (hW src) hk] at hSb
    have hLhSw : lh (sliceWord (regs src) 0 (n - k)) = n - k := sliceWord_lh _ _ _
    have hsum : (n - k) + k = n := sub_add_self_of_le hk
    have hBig : totLen (regsK k) + (lh (regs b) + lh (regs a) + n) =
        (totLen regs + k) + (lh (regs b) + lh (regs a) + n) := by
      calc totLen (regsK k) + (lh (regs b) + lh (regs a) + n)
          = (totLen (regsK k) + lh (regs b)) + lh (regs a) + n := by ac_rfl
        _ = ((totLen (slotSet (slotSet regs src (sliceWord (regs src) 0 (n - k))) a
              (concatWord (regs a) (revWordIter (regs src) k))) + lh (regs a)) + n) +
              (lh (regs b) + k) := by rw [hSb]; ac_rfl
        _ = ((totLen (slotSet regs src (sliceWord (regs src) 0 (n - k))) + (lh (regs a) + k)) + n) +
              (lh (regs b) + k) := by rw [hSa]
        _ = (totLen (slotSet regs src (sliceWord (regs src) 0 (n - k))) + n) +
              (lh (regs a) + k) + (lh (regs b) + k) := by ac_rfl
        _ = (totLen regs + (n - k)) + (lh (regs a) + k) + (lh (regs b) + k) := by rw [hS0, hLhSw]
        _ = (totLen regs + k) + (lh (regs b) + lh (regs a) + ((n - k) + k)) := by ac_rfl
        _ = (totLen regs + k) + (lh (regs b) + lh (regs a) + n) := by rw [hsum]
    exact (add_left_inj _).mp hBig
  have hStep : ∀ k : V, k < n →
      ∃ w' bit dB : V, AllWords (regsK k) ∧ Word w' ∧ (bit = 0 ∨ bit = 1) ∧ regsK k src = w' ⁀' bit ∧
        BK k + ((10 * totLen (regsK k) + 10 * (R : V) + 6) + dB) ≤ BK (k + 1) ∧
        WRunV hO (if bit = 0 then .seq (.push a false) (.push b false)
            else .seq (.push a true) (.push b true)) param
          (slotSet (regsK k) src w') (regsK (k + 1)) 0 dB := by
    intro k hk
    obtain ⟨hwK, hw', hb01, _, hSnoc⟩ := word_slice_peel (hW src) hk
    have hRevK := revWordIter_word (hW src) (le_of_lt hk)
    have hWk : AllWords (regsK k) :=
      allWords_slotSet (allWords_slotSet (allWords_slotSet hW hwK) (concatWord_word _ _)) (concatWord_word _ _)
    have hWk1 : AllWords (slotSet (regsK k) src (sliceWord (regs src) 0 (n - (k + 1)))) :=
      allWords_slotSet hWk hw'
    have hTotK : totLen (regsK k) ≤ M := by
      dsimp only [M]; rw [hTotLe k (le_of_lt hk), two_mul]; exact add_le_add_right ((le_of_lt hk).trans hSrcLeTot) _
    have hTot1 : totLen (slotSet (regsK k) src (sliceWord (regs src) 0 (n - (k + 1)))) ≤ M := by
      refine (totLen_slotSet_le_of_le ?_).trans hTotK
      simp only [regsK, slotSet, hsa, hsb, ↓reduceIte]
      rw [hSnoc, hw'.1.lh_seqCons]; exact le_self_add
    have hSrcEq : regsK k src = sliceWord (regs src) 0 (n - (k + 1)) ⁀' znth (regs src) (n - (k + 1)) := by
      simpa [regsK, slotSet, hsa, hsb] using hSnoc
    let bit := znth (regs src) (n - (k + 1))
    refine ⟨sliceWord (regs src) 0 (n - (k + 1)), bit, 2 * wUnit R M, hWk, hw', hb01, hSrcEq, ?_, ?_⟩
    · simp only [BK, add_mul, one_mul, C, show (3 : V) * wUnit R M = wUnit R M + 2 * wUnit R M by
        rw [show (3 : V) = 1 + 2 by norm_num, add_mul, one_mul]]
      exact add_le_add_right (add_le_add_left (wStep_le_wUnit hTotK) _) _
    · have hDo : ∀ (bb : Bool), (if bb then (1 : V) else 0) = bit →
          WRunV hO (.seq (.push a bb) (.push b bb)) param
            (slotSet (regsK k) src (sliceWord (regs src) 0 (n - (k + 1)))) (regsK (k + 1)) 0 (2 * wUnit R M) := by
        intro bb hbb
        let r1 := slotSet (regsK k) src (sliceWord (regs src) 0 (n - (k + 1)))
        let r2 := slotSet r1 a (r1 a ⁀' (if bb then 1 else 0))
        have hW2 : AllWords r2 := allWords_slotSet hWk1 ((hWk1 a).append (by cases bb <;> norm_num))
        have hTot2 : totLen r2 ≤ M := by
          have hadd := totLen_slotSet_add r1 a (r1 a ⁀' (if bb then 1 else 0))
          rw [(hWk1 a).1.lh_seqCons] at hadd
          have h2eq : totLen r2 = totLen r1 + 1 := (add_left_inj (lh (r1 a))).mp (by rw [hadd]; ac_rfl)
          have h1eq : totLen r1 + 1 = totLen (regsK k) := by
            have ha := totLen_slotSet_add (regsK k) src (sliceWord (regs src) 0 (n - (k + 1)))
            rw [hSrcEq, hw'.1.lh_seqCons] at ha
            exact (add_left_inj (lh (sliceWord (regs src) 0 (n - (k + 1))))).mp (by rw [← ha]; ac_rfl)
          rw [h2eq, h1eq]; exact hTotK
        have hp1 := (WRunV.push hO a bb param r1 hWk1).weaken (wStep_le_wUnit hTot1)
        have hp2 := (WRunV.push hO b bb param r2 hW2).weaken (wStep_le_wUnit hTot2)
        have hEqEnd : slotSet r2 b (r2 b ⁀' (if bb then 1 else 0)) = regsK (k + 1) := by
          have ha0 : r1 a = concatWord (regs a) (revWordIter (regs src) k) := by
            simp [r1, regsK, slotSet, hsa.symm, hab]
          have hb0 : r2 b = concatWord (regs b) (revWordIter (regs src) k) := by
            simp [r2, r1, regsK, slotSet, hsb.symm, hab.symm]
          have hbitLt : bit < 2 := by
            rcases hb01 with h0 | h1
            · rw [show bit = 0 from h0]; norm_num
            · rw [show bit = 1 from h1]; norm_num
          have hRevSucc : revWordIter (regs src) k ⁀' bit = revWordIter (regs src) (k + 1) := by
            rw [revWordIter_succ]
          funext j
          by_cases hjb : j = b
          · rw [hjb]; simp only [slotSet, ↓reduceIte, hb0, hbb, regsK]
            rw [← concatWord_seqCons (hW b) hRevK hbitLt, hRevSucc]
          · by_cases hja : j = a
            · rw [hja]; simp only [slotSet, hab, ↓reduceIte, r2, ha0, hbb, regsK]
              rw [← concatWord_seqCons (hW a) hRevK hbitLt, hRevSucc]
            · by_cases hjs : j = src
              · rw [hjs]; simp [slotSet, hsa, hsb, r2, r1, regsK]
              · simp [slotSet, hjb, hja, hjs, r2, r1, regsK]
        rw [hEqEnd] at hp2
        simpa only [two_mul] using WRunV.seq_cont hp1 hp2
      rcases hb01 with h0 | h1
      · have hb0 : bit = 0 := h0
        simp only [hb0, ↓reduceIte]; exact hDo false hb0.symm
      · have hb1 : bit = 1 := h1
        have h10 : (1 : V) ≠ 0 := Arithmetic.one_ne_zero
        simp only [hb1, h10, ↓reduceIte]; exact hDo true hb1.symm
  have hRegs0 : regsK 0 = regs := by
    funext j; by_cases hjb : j = b
    · rw [hjb]; simp [regsK, slotSet, concatWord_zero_right (hW b)]
    · by_cases hja : j = a
      · rw [hja]; simp [regsK, slotSet, hab, concatWord_zero_right (hW a)]
      · by_cases hjs : j = src
        · rw [hjs]; simp [regsK, slotSet, hsa, hsb, n, sliceWord_self (hW src).1]
        · simp [regsK, slotSet, hjb, hja, hjs]
  have hRegsN : regsK n = slotSet (slotSet (slotSet regs src 0)
      a (concatWord (regs a) (revWord (regs src)))) b (concatWord (regs b) (revWord (regs src))) := by
    funext j; by_cases hjb : j = b
    · rw [hjb]; simp [regsK, slotSet, revWord, n]
    · by_cases hja : j = a
      · rw [hja]; simp [regsK, slotSet, hab, revWord, n]
      · by_cases hjs : j = src
        · rw [hjs]; simp [regsK, slotSet, hsa, hsb]
        · simp [regsK, slotSet, hjb, hja, hjs]
  have hEnd : WRunV hO (wDupRev src a b) param (regsK n) (regsK n) 0 C := by
    have hWn : AllWords (regsK n) := by
      rw [hRegsN]; exact allWords_slotSet (allWords_slotSet (allWords_slotSet hW word_zero)
        (concatWord_word _ _)) (concatWord_word _ _)
    have hTotN : totLen (regsK n) ≤ M := by
      dsimp only [M]; rw [hTotLe n (le_refl _), two_mul]; exact add_le_add_right hSrcLeTot _
    exact (WRunV.whilePop_empty hO src _ _ param (regsK n) hWn
      (by rw [hRegsN]; simp [slotSet, hsa, hsb])).weaken
      ((wStep_le_wUnit hTotN).trans (by
        dsimp only [C]; rw [show (3 : V) = 1 + 2 by norm_num, add_mul, one_mul]; exact le_self_add))
  have hMain := WRunV.whilePop_ind StepDef ⟪packRegs R regs, C⟫ regsK BK hStepDef hStep hEnd
  rw [hRegs0, hRegsN] at hMain
  simpa only [wDupRev, BK, add_mul, one_mul, C, M, n] using hMain

/-- Exact `WRunV` specification of `wAppendCopy src dst tmp` (pairwise distinct, `regs tmp = 0`):
appends `regs src` verbatim onto `regs dst`, preserving `src` and `tmp = 0`. -/
theorem wAppendCopy_runV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} {src dst tmp : Fin R}
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (param : V) (regs : Fin R → V) (hW : AllWords regs) (ht0 : regs tmp = 0) :
    WRunV hO (wAppendCopy src dst tmp) param regs
      (slotSet regs dst (concatWord (regs dst) (regs src))) 0
      ((lh (regs src) + 1) * (5 * wUnit R (2 * totLen regs))) := by
  ul_fast_pa V
  have h1 := wRevMove_runV hO hst param regs hW
  let r1 := slotSet (slotSet regs src 0) tmp (concatWord (regs tmp) (revWord (regs src)))
  have hr1Eq : r1 = slotSet (slotSet regs src 0) tmp (revWord (regs src)) := by
    simp [r1, ht0, concatWord_zero_left (revWord_word (hW src))]
  have hW1 : AllWords r1 := by
    rw [hr1Eq]; exact allWords_slotSet (allWords_slotSet hW word_zero) (revWord_word (hW src))
  have hTot1 : totLen r1 = totLen regs := by
    rw [hr1Eq]
    have ha := totLen_slotSet_add (slotSet regs src 0) tmp (revWord (regs src))
    have hb := totLen_slotSet_add regs src 0
    have htmp : slotSet regs src 0 tmp = 0 := by simp [slotSet, hst.symm, ht0]
    rw [htmp, lh_revWord (hW src)] at ha
    have hsum : totLen (slotSet (slotSet regs src 0) tmp (revWord (regs src))) + lh (regs src) =
        totLen regs + lh (regs src) := by
      calc _ = (totLen (slotSet regs src 0) + lh (regs src)) + lh (regs src) := by
              rw [show totLen (slotSet (slotSet regs src 0) tmp (revWord (regs src))) =
                  totLen (slotSet regs src 0) + lh (regs src) by simpa using ha]
        _ = totLen regs + lh (regs src) := by rw [hb]; simp
    exact (add_left_inj _).mp hsum
  have h2 := wDupRev_runV hO hst.symm hdt.symm hsd param r1 hW1
  have hr2Eq : slotSet (slotSet (slotSet r1 tmp 0) src (concatWord (r1 src) (revWord (r1 tmp))))
      dst (concatWord (r1 dst) (revWord (r1 tmp))) =
      slotSet regs dst (concatWord (regs dst) (regs src)) := by
    have hrt : r1 tmp = revWord (regs src) := by rw [hr1Eq]; simp [slotSet]
    have hrs : r1 src = 0 := by rw [hr1Eq]; simp [slotSet, hst]
    have hrd : r1 dst = regs dst := by rw [hr1Eq]; simp [slotSet, hdt, hsd.symm]
    funext j
    by_cases hjd : j = dst
    · rw [hjd]; simp [slotSet, hrd, hrt, revWord_revWord (hW src)]
    · by_cases hjs : j = src
      · rw [hjs]; simp [slotSet, hsd, hrs, hrt, revWord_revWord (hW src), concatWord_zero_left (hW src)]
      · by_cases hjt : j = tmp
        · rw [hjt]; simp [slotSet, hdt.symm, hst.symm, ht0]
        · simp [slotSet, hjd, hjs, hjt, hr1Eq]
  have hLh1 : lh (r1 tmp) = lh (regs src) := by rw [hr1Eq]; simp [slotSet, lh_revWord (hW src)]
  rw [hr2Eq, hLh1, hTot1] at h2
  have hComp := WRunV.seq_cont h1 h2
  refine hComp.weaken ?_
  have hU : wUnit R (totLen regs) ≤ wUnit R (2 * totLen regs) :=
    wUnit_mono (by rw [two_mul]; exact le_self_add)
  calc (lh (regs src) + 1) * (2 * wUnit R (totLen regs)) +
        (lh (regs src) + 1) * (3 * wUnit R (2 * totLen regs))
      ≤ (lh (regs src) + 1) * (2 * wUnit R (2 * totLen regs)) +
        (lh (regs src) + 1) * (3 * wUnit R (2 * totLen regs)) :=
          add_le_add_left (Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left hU)) _
    _ = (lh (regs src) + 1) * (5 * wUnit R (2 * totLen regs)) := by
          rw [← mul_add, ← add_mul, show (2 : V) + 3 = 5 by norm_num]

/-- Exact `WRunV` specification of `wCopy src dst tmp` (pairwise distinct, `regs tmp = 0`):
sets `regs dst := regs src`, preserving `src` and `tmp = 0`. -/
theorem wCopy_runV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} {src dst tmp : Fin R}
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (param : V) (regs : Fin R → V) (hW : AllWords regs) (ht0 : regs tmp = 0) :
    WRunV hO (wCopy src dst tmp) param regs (slotSet regs dst (regs src)) 0
      ((lh (regs dst) + lh (regs src) + 2) * (5 * wUnit R (2 * totLen regs))) := by
  ul_fast_pa V
  have h1 := wClear_runV hO dst param regs hW
  let r1 := slotSet regs dst 0
  have hW1 : AllWords r1 := allWords_slotSet hW word_zero
  have hTot1 : totLen r1 ≤ totLen regs := totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])
  have h2 := wAppendCopy_runV hO hsd hst hdt param r1 hW1 (by simp [r1, slotSet, hdt.symm, ht0])
  have hr2Eq : slotSet r1 dst (concatWord (r1 dst) (r1 src)) = slotSet regs dst (regs src) := by
    have hr1d : r1 dst = 0 := by simp [r1, slotSet]
    have hr1s : r1 src = regs src := by simp [r1, slotSet, hsd]
    funext j; by_cases hjd : j = dst
    · subst hjd; simp [slotSet, hr1d, hr1s, concatWord_zero_left (hW src)]
    · simp [slotSet, hjd, r1]
  have hLh1 : lh (r1 src) = lh (regs src) := by simp [r1, slotSet, hsd]
  rw [hr2Eq, hLh1] at h2
  have hComp := WRunV.seq_cont h1 h2
  refine hComp.weaken ?_
  have hU1 : 10 * totLen regs + 10 * (R : V) + 7 ≤ 5 * wUnit R (2 * totLen regs) := by
    have h0 : 10 * totLen regs + 10 * (R : V) + 7 ≤ wUnit R (2 * totLen regs) := by
      dsimp only [wUnit]
      exact (add_le_add_left (add_le_add_left (Arithmetic.mul_le_mul_left (by rw [two_mul]; exact le_self_add)) _) 7).trans
        (add_le_add_right (by norm_num) _)
    exact h0.trans (by rw [show (5 : V) = 1 + 4 by norm_num, add_mul, one_mul]; exact le_self_add)
  have hU2 : 5 * wUnit R (2 * totLen r1) ≤ 5 * wUnit R (2 * totLen regs) :=
    Arithmetic.mul_le_mul_left (wUnit_mono (Arithmetic.mul_le_mul_left hTot1))
  calc (lh (regs dst) + 1) * (10 * totLen regs + 10 * (R : V) + 7) +
        (lh (regs src) + 1) * (5 * wUnit R (2 * totLen r1))
      ≤ (lh (regs dst) + 1) * (5 * wUnit R (2 * totLen regs)) +
        (lh (regs src) + 1) * (5 * wUnit R (2 * totLen regs)) :=
          add_le_add (Arithmetic.mul_le_mul_left hU1) (Arithmetic.mul_le_mul_left hU2)
    _ = (lh (regs dst) + lh (regs src) + 2) * (5 * wUnit R (2 * totLen regs)) := by
          rw [← add_mul]; congr 1; rw [show (2 : V) = 1 + 1 by norm_num]; ac_rfl

/-- `unaryWord 1 = 0 ⁀' 1` in every `Peano` model. -/
@[simp] theorem unaryWord_one : unaryWord (1 : V) = 0 ⁀' 1 := by
  have h1 : (1 : V) = 0 + 1 := (zero_add (1 : V)).symm
  conv_lhs => rw [h1]
  rw [unaryWord_succ, unaryWord_zero]

/-- Every bit `i < n` of `unaryWord n` equals `1`. -/
theorem znth_unaryWord (n i : V) (hi : i < n) : znth (unaryWord n) i = 1 := by
  ul_fast_pa V
  have hall : ∀ m : V, i < m → znth (unaryWord m) i = 1 := by
    intro m
    let φ : ArithmeticSemisentence 2 :=
      “m i. i < m → ∃ u b, !unaryWordDef.val u m ∧ !znthDef b u i ∧ b = 1”
    refine pa_ind_param φ ![i] (fun m => i < m → znth (unaryWord m) i = 1)
      (fun m => by ul_evalb_simp [φ])
      (fun h0 => absurd h0 (not_lt_of_ge (Arithmetic.zero_le i)))
      (fun m ih him1 => by
        rw [unaryWord_succ]
        rcases lt_or_eq_of_le (lt_iff_succ_le.mp him1) with hlt | heq
        · have him : i < m := (add_lt_add_iff_right 1).mp (by simpa using hlt)
          rw [znth_append_old (unaryWord_word m).1 (by rwa [lh_unaryWord])]; exact ih him
        · have him : i = m := (add_left_inj 1).mp heq
          rw [him]
          have hlast := znth_append_last (a := (1 : V)) (unaryWord_word m).1
          rwa [lh_unaryWord] at hlast) m
  exact hall n hi

/-- Product monotonicity in `Peano` models: `a ≤ b → c ≤ d → a * c ≤ b * d`. -/
theorem mul_le_mul_v {a b c d : V} (h1 : a ≤ b) (h2 : c ≤ d) : a * c ≤ b * d :=
  (Arithmetic.mul_le_mul_right h1).trans (Arithmetic.mul_le_mul_left h2)

/-- `revWord (unaryWord n) = unaryWord n` in every `Peano` model. -/
@[simp] theorem revWord_unaryWord (n : V) : revWord (unaryWord n) = unaryWord n := by
  ul_fast_pa V
  apply word_ext (revWord_word (unaryWord_word n)) (unaryWord_word n)
  · simp [lh_revWord (unaryWord_word n), lh_unaryWord]
  · intro i hi
    rw [lh_revWord (unaryWord_word n), lh_unaryWord] at hi
    rw [revWord, znth_revWordIter (unaryWord_word n) (le_refl _) (by rwa [lh_unaryWord]),
      lh_unaryWord, znth_unaryWord n i hi, znth_unaryWord n (n - (i + 1))]
    have h1 : (n - (i + 1)) + (i + 1) = n := sub_add_self_of_le (lt_iff_succ_le.mp hi)
    calc n - (i + 1) < (n - (i + 1)) + (i + 1) :=
          lt_add_of_pos_right _ (add_pos_of_nonneg_of_pos (Arithmetic.zero_le i) Arithmetic.zero_lt_one)
      _ = n := h1

/-- `concatWord (unaryWord a) (unaryWord b) = unaryWord (a + b)` in every `Peano` model. -/
theorem concatWord_unaryWord (a b : V) :
    concatWord (unaryWord a) (unaryWord b) = unaryWord (a + b) := by
  ul_fast_pa V
  apply word_ext (concatWord_word _ _) (unaryWord_word (a + b))
  · rw [concatWord_lh, length_of_word (unaryWord_word a), length_of_word (unaryWord_word b),
      lh_unaryWord, lh_unaryWord, lh_unaryWord]
  · intro i hi
    rw [concatWord_lh, length_of_word (unaryWord_word a), length_of_word (unaryWord_word b),
      lh_unaryWord, lh_unaryWord] at hi
    rw [znth_unaryWord (a + b) i hi]
    by_cases hia : i < a
    · rw [concatWord_znth_left _ _ (by rw [length_of_word (unaryWord_word a), lh_unaryWord]; exact hia),
        norm_of_word (unaryWord_word a), znth_unaryWord a i hia]
    · obtain ⟨j, hj⟩ := le_iff_exists_add.mp (le_of_not_gt hia)
      have hjb : j < b := (add_lt_add_iff_left a).mp (hj ▸ hi)
      have hr := concatWord_znth_right (unaryWord a) (unaryWord b)
        (by rw [length_of_word (unaryWord_word b), lh_unaryWord]; exact hjb)
      rw [length_of_word (unaryWord_word a), lh_unaryWord, norm_of_word (unaryWord_word b)] at hr
      rw [hj, hr, znth_unaryWord b j hjb]

/-- `WRunV` specification of `wPushUnaryNat r n`: appends `1^n` onto register `r`
(yielding `unaryWord (n : V)` when `regs r = 0`). -/
theorem wPushUnaryNat_runV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} (r : Fin R) :
    ∀ (n : Nat) (param : V) (regs : Fin R → V) (_hW : AllWords regs),
      WRunV hO (wPushUnaryNat r n) param regs
        (slotSet regs r (concatWord (regs r) (unaryWord (n : V)))) 0
        (((n : V) + 1) * wUnit R (totLen regs + (n : V)))
  | 0, param, regs, hW => by
    ul_fast_pa V
    have hEq : slotSet regs r (concatWord (regs r) (unaryWord ((0 : Nat) : V))) = regs := by
      funext j; by_cases hj : j = r
      · rw [hj]; simp [slotSet, concatWord_zero_right (hW r)]
      · simp [slotSet, hj]
    rw [hEq, Nat.cast_zero, zero_add, one_mul]
    exact (WRunV.nop hO param regs).weaken (one_le_wUnit R _)
  | n + 1, param, regs, hW => by
    ul_fast_pa V
    have hp1 := (WRunV.push hO r true param regs hW).weaken
      (wStep_le_wUnit (le_self_add (a := totLen regs) (b := ((n + 1 : Nat) : V))))
    let r1 := slotSet regs r (regs r ⁀' 1)
    have hW1 : AllWords r1 := allWords_slotSet hW ((hW r).append (by norm_num))
    have hTot1 : totLen r1 + (n : V) ≤ totLen regs + ((n + 1 : Nat) : V) := by
      have ha := totLen_slotSet_add regs r (regs r ⁀' 1)
      rw [(hW r).1.lh_seqCons] at ha
      have h1 : totLen r1 = totLen regs + 1 := (add_left_inj (lh (regs r))).mp (by rw [ha]; ac_rfl)
      rw [h1, Nat.cast_add_one]; exact le_of_eq (by ac_rfl)
    have h2 := wPushUnaryNat_runV hO r n param r1 hW1
    have hEq : slotSet r1 r (concatWord (r1 r) (unaryWord (n : V))) =
        slotSet regs r (concatWord (regs r) (unaryWord ((n + 1 : Nat) : V))) := by
      have hconcat : concatWord (regs r ⁀' 1) (unaryWord (n : V)) =
          concatWord (regs r) (unaryWord ((n + 1 : Nat) : V)) := by
        apply word_ext (concatWord_word _ _) (concatWord_word _ _)
        · rw [concatWord_lh, concatWord_lh, length_of_word ((hW r).append (by norm_num)),
            length_of_word (hW r), length_of_word (unaryWord_word _), length_of_word (unaryWord_word _),
            (hW r).1.lh_seqCons, lh_unaryWord, lh_unaryWord, Nat.cast_add_one]; ac_rfl
        · intro i hi
          rw [concatWord_lh, length_of_word ((hW r).append (by norm_num)), (hW r).1.lh_seqCons,
            length_of_word (unaryWord_word _), lh_unaryWord] at hi
          by_cases hlt : i < lh (regs r)
          · rw [concatWord_znth_left _ _ (by rw [length_of_word ((hW r).append (by norm_num)), (hW r).1.lh_seqCons]; exact lt_of_lt_of_le hlt le_self_add),
              norm_of_word ((hW r).append (by norm_num)), znth_append_old (hW r).1 hlt,
              concatWord_znth_left _ _ (by rwa [length_of_word (hW r)]), norm_of_word (hW r)]
          · obtain ⟨j, hj⟩ := le_iff_exists_add.mp (le_of_not_gt hlt)
            have hjLt : j < (n : V) + 1 := by
              rw [hj] at hi
              exact (add_lt_add_iff_left (lh (regs r))).mp (by calc lh (regs r) + j < lh (regs r) + 1 + (n : V) := hi
                _ = lh (regs r) + ((n : V) + 1) := by ac_rfl)
            rw [hj, ← length_of_word (hW r),
              concatWord_znth_right _ _ (by rw [length_of_word (unaryWord_word _), lh_unaryWord, Nat.cast_add_one]; exact hjLt),
              norm_of_word (unaryWord_word _), znth_unaryWord _ j (by rwa [Nat.cast_add_one])]
            rcases zero_or_succ j with rfl | ⟨j', rfl⟩
            · rw [add_zero, concatWord_znth_left _ _ (by rw [length_of_word ((hW r).append (by norm_num)), (hW r).1.lh_seqCons, length_of_word (hW r)]; exact lt_add_one _),
                norm_of_word ((hW r).append (by norm_num)), length_of_word (hW r), znth_append_last (hW r).1]
            · have hj'Lt : j' < (n : V) := (add_lt_add_iff_right 1).mp hjLt
              rw [show wlen (regs r) + (j' + 1) = wlen (regs r ⁀' 1) + j' by
                rw [length_of_word (hW r), length_of_word ((hW r).append (by norm_num)), (hW r).1.lh_seqCons]; ac_rfl,
                concatWord_znth_right _ _ (by rw [length_of_word (unaryWord_word _), lh_unaryWord]; exact hj'Lt),
                norm_of_word (unaryWord_word _), znth_unaryWord _ j' hj'Lt]
      funext j; by_cases hj : j = r
      · rw [hj]; simp [r1, slotSet, hconcat]
      · simp [r1, slotSet, hj]
    rw [hEq] at h2
    refine (WRunV.seq_cont hp1 h2).weaken ?_
    have hU := wUnit_mono (R := R) hTot1
    calc wUnit R (totLen regs + ((n + 1 : Nat) : V)) + ((n : V) + 1) * wUnit R (totLen r1 + (n : V))
        ≤ 1 * wUnit R (totLen regs + ((n + 1 : Nat) : V)) +
          ((n : V) + 1) * wUnit R (totLen regs + ((n + 1 : Nat) : V)) := by
            rw [one_mul]; exact add_le_add_right (Arithmetic.mul_le_mul_left hU) _
      _ = (((n + 1 : Nat) : V) + 1) * wUnit R (totLen regs + ((n + 1 : Nat) : V)) := by
            rw [← add_mul, Nat.cast_add_one]; congr 1; ac_rfl

/-- Exact `WRunV` specification of `wAppendUnaryLen src dst tmp` (pairwise distinct, `regs tmp = 0`):
appends `unaryWord (lh (regs src))` onto `dst`, preserving `src` and `tmp = 0`. -/
theorem wAppendUnaryLen_runV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} {src dst tmp : Fin R}
    (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (param : V) (regs : Fin R → V) (hW : AllWords regs) (ht0 : regs tmp = 0) :
    WRunV hO (wAppendUnaryLen src dst tmp) param regs
      (slotSet regs dst (concatWord (regs dst) (unaryWord (lh (regs src))))) 0
      ((lh (regs src) + 1) * (5 * wUnit R (2 * totLen regs))) := by
  ul_fast_pa V
  have h1 := wRevMove_runV hO hst param regs hW
  let r1 := slotSet (slotSet regs src 0) tmp (concatWord (regs tmp) (revWord (regs src)))
  have hr1Eq : r1 = slotSet (slotSet regs src 0) tmp (revWord (regs src)) := by
    simp [r1, ht0, concatWord_zero_left (revWord_word (hW src))]
  have hW1 : AllWords r1 := by
    rw [hr1Eq]; exact allWords_slotSet (allWords_slotSet hW word_zero) (revWord_word (hW src))
  have hTot1 : totLen r1 = totLen regs := by
    rw [hr1Eq]
    have ha := totLen_slotSet_add (slotSet regs src 0) tmp (revWord (regs src))
    have hb := totLen_slotSet_add regs src 0
    have htmp : slotSet regs src 0 tmp = 0 := by simp [slotSet, hst.symm, ht0]
    rw [htmp, lh_revWord (hW src)] at ha
    have hsum : totLen (slotSet (slotSet regs src 0) tmp (revWord (regs src))) + lh (regs src) =
        totLen regs + lh (regs src) := by
      calc _ = (totLen (slotSet regs src 0) + lh (regs src)) + lh (regs src) := by
              rw [show totLen (slotSet (slotSet regs src 0) tmp (revWord (regs src))) =
                  totLen (slotSet regs src 0) + lh (regs src) by simpa using ha]
        _ = totLen regs + lh (regs src) := by rw [hb]; simp
    exact (add_left_inj _).mp hsum
  let n := lh (regs src)
  let M : V := 2 * totLen regs
  let C : V := 3 * wUnit R M
  let wRev := revWord (regs src)
  have hwRev : Word wRev := revWord_word (hW src)
  have hLhRev : lh wRev = n := lh_revWord (hW src)
  let regsK : V → Fin R → V := fun k =>
    slotSet (slotSet (slotSet r1 tmp (sliceWord wRev 0 (n - k)))
      src (revWordIter wRev k)) dst (concatWord (regs dst) (unaryWord k))
  let BK : V → V := fun k => k * C
  let StepDef : ArithmeticSemisentence 3 :=
    “out k pV. ∃ rVec1 wt wd l0 c0 nk sw rv uk cd rA rB rC bk,
      !pi₁Def rVec1 pV ∧ !pi₂Def c0 pV ∧ !znthDef wt rVec1 ↑tmp.val ∧ !znthDef wd rVec1 ↑dst.val ∧
      !lhDef l0 wt ∧ !subDef nk l0 k ∧ !sliceWordDef.val sw wt 0 nk ∧
      !revWordIterDef.val rv k wt ∧ !unaryWordDef.val uk k ∧ !concatWordDef cd wd uk ∧
      !(vecSetDef R tmp).val rA rVec1 sw ∧ !(vecSetDef R src).val rB rA rv ∧
      !(vecSetDef R dst).val rC rB cd ∧ bk = k * c0 ∧ !pairDef out rC bk”
  have hr1t : r1 tmp = wRev := by rw [hr1Eq]; simp [slotSet, wRev]
  have hr1d : r1 dst = regs dst := by rw [hr1Eq]; simp [slotSet, hdt, hsd.symm]
  have hr1s : r1 src = 0 := by rw [hr1Eq]; simp [slotSet, hst]
  have hStepDef : ∀ k out : V, StepDef.Evalb ![out, k, ⟪packRegs R r1, C⟫] ↔
      out = ⟪packRegs R (regsK k), BK k⟫ := fun k out => by
    ul_evalb_simp [StepDef, vecSetDef_eval, unpackRegs_packRegs, znth_packRegs, hr1t, hr1d, hLhRev, regsK, BK]
  have hSrcLeTot : n ≤ totLen regs := lh_slot_le_totLen regs src
  have hTotK : ∀ k : V, k ≤ n → totLen (regsK k) ≤ M := by
    intro k hk
    have hdst_eq : slotSet (slotSet r1 tmp (sliceWord wRev 0 (n - k))) src (revWordIter wRev k) dst = regs dst := by
      simp [slotSet, hsd.symm, hdt, hr1d]
    have h3' := totLen_slotSet_add (slotSet (slotSet r1 tmp (sliceWord wRev 0 (n - k))) src (revWordIter wRev k))
      dst (concatWord (regs dst) (unaryWord k))
    rw [hdst_eq, concatWord_lh, length_of_word (hW dst), length_of_word (unaryWord_word k), lh_unaryWord] at h3'
    have h3eq : totLen (regsK k) = totLen (slotSet (slotSet r1 tmp (sliceWord wRev 0 (n - k))) src (revWordIter wRev k)) + k :=
      (add_left_inj (lh (regs dst))).mp (by rw [h3']; ac_rfl)
    have h2le : totLen (slotSet (slotSet r1 tmp (sliceWord wRev 0 (n - k))) src (revWordIter wRev k)) ≤ totLen regs := by
      have ha := totLen_slotSet_add (slotSet r1 tmp (sliceWord wRev 0 (n - k))) src (revWordIter wRev k)
      have hsr : slotSet r1 tmp (sliceWord wRev 0 (n - k)) src = 0 := by simp [slotSet, hst, hr1s]
      rw [hsr, show lh (0 : V) = 0 by simp, add_zero, lh_revWordIter hwRev (by rwa [hLhRev])] at ha
      have hb := totLen_slotSet_add r1 tmp (sliceWord wRev 0 (n - k))
      rw [hr1t, hLhRev, hTot1, sliceWord_lh] at hb
      have hsum : (n - k) + k = n := sub_add_self_of_le hk
      have heq : totLen (slotSet (slotSet r1 tmp (sliceWord wRev 0 (n - k))) src (revWordIter wRev k)) + n = totLen regs + n := by
        calc _ = (totLen (slotSet r1 tmp (sliceWord wRev 0 (n - k))) + n) + k := by rw [ha]; ac_rfl
          _ = (totLen regs + (n - k)) + k := by rw [hb]
          _ = totLen regs + n := by rw [add_assoc, hsum]
      exact le_of_eq ((add_left_inj n).mp heq)
    rw [h3eq]; dsimp only [M]; rw [two_mul]
    exact add_le_add h2le (hk.trans hSrcLeTot)
  have hStep : ∀ k : V, k < n →
      ∃ w' bit dB : V, AllWords (regsK k) ∧ Word w' ∧ (bit = 0 ∨ bit = 1) ∧ regsK k tmp = w' ⁀' bit ∧
        BK k + ((10 * totLen (regsK k) + 10 * (R : V) + 6) + dB) ≤ BK (k + 1) ∧
        WRunV hO (if bit = 0 then .seq (.push src false) (.push dst true)
            else .seq (.push src true) (.push dst true)) param
          (slotSet (regsK k) tmp w') (regsK (k + 1)) 0 dB := by
    intro k hk
    have hkRev : k < lh wRev := by rwa [hLhRev]
    obtain ⟨hwK, hw', hb01, _, hSnoc⟩ := word_slice_peel hwRev hkRev
    rw [hLhRev] at hwK hw' hb01 hSnoc
    have hRevK : Word (revWordIter wRev k) := revWordIter_word hwRev (le_of_lt hkRev)
    have hWk : AllWords (regsK k) :=
      allWords_slotSet (allWords_slotSet (allWords_slotSet hW1 hwK) hRevK) (concatWord_word (regs dst) (unaryWord k))
    have hWk1 : AllWords (slotSet (regsK k) tmp (sliceWord wRev 0 (n - (k + 1)))) := allWords_slotSet hWk hw'
    have hTotKk := hTotK k (le_of_lt hk)
    have hTmpEq : regsK k tmp = sliceWord wRev 0 (n - (k + 1)) ⁀' znth wRev (n - (k + 1)) := by
      simpa [regsK, slotSet, hst.symm, hdt.symm] using hSnoc
    have hTot1k : totLen (slotSet (regsK k) tmp (sliceWord wRev 0 (n - (k + 1)))) ≤ M := by
      refine (totLen_slotSet_le_of_le ?_).trans hTotKk
      rw [hTmpEq, hw'.1.lh_seqCons]; exact le_self_add
    let bit := znth wRev (n - (k + 1))
    refine ⟨sliceWord wRev 0 (n - (k + 1)), bit, 2 * wUnit R M, hWk, hw', hb01, hTmpEq, ?_, ?_⟩
    · simp only [BK, add_mul, one_mul, C, show (3 : V) * wUnit R M = wUnit R M + 2 * wUnit R M by
        rw [show (3 : V) = 1 + 2 by norm_num, add_mul, one_mul]]
      exact add_le_add_right (add_le_add_left (wStep_le_wUnit hTotKk) _) _
    · have hDo : ∀ (bb : Bool), (if bb then (1 : V) else 0) = bit →
          WRunV hO (.seq (.push src bb) (.push dst true)) param
            (slotSet (regsK k) tmp (sliceWord wRev 0 (n - (k + 1)))) (regsK (k + 1)) 0 (2 * wUnit R M) := by
        intro bb hbb
        let s1 := slotSet (regsK k) tmp (sliceWord wRev 0 (n - (k + 1)))
        let s2 := slotSet s1 src (s1 src ⁀' (if bb then 1 else 0))
        have hW2 : AllWords s2 := allWords_slotSet hWk1 ((hWk1 src).append (by cases bb <;> norm_num))
        have hTot2 : totLen s2 ≤ M := by
          have ha := totLen_slotSet_add s1 src (s1 src ⁀' (if bb then 1 else 0))
          rw [(hWk1 src).1.lh_seqCons] at ha
          have h2eq : totLen s2 = totLen s1 + 1 := (add_left_inj (lh (s1 src))).mp (by rw [ha]; ac_rfl)
          have h1eq : totLen s1 + 1 = totLen (regsK k) := by
            have hb := totLen_slotSet_add (regsK k) tmp (sliceWord wRev 0 (n - (k + 1)))
            rw [hTmpEq, hw'.1.lh_seqCons] at hb
            exact (add_left_inj (lh (sliceWord wRev 0 (n - (k + 1))))).mp (by rw [← hb]; ac_rfl)
          rw [h2eq, h1eq]; exact hTotKk
        have hp1 := (WRunV.push hO src bb param s1 hWk1).weaken (wStep_le_wUnit hTot1k)
        have hp2 := (WRunV.push hO dst true param s2 hW2).weaken (wStep_le_wUnit hTot2)
        simp only [↓reduceIte] at hp2
        have hEqEnd : slotSet s2 dst (s2 dst ⁀' 1) = regsK (k + 1) := by
          have hs0 : s1 src = revWordIter wRev k := by simp [s1, regsK, slotSet, hst, hsd]
          have hd0 : s2 dst = concatWord (regs dst) (unaryWord k) := by simp [s2, s1, regsK, slotSet, hdt, hsd.symm]
          have hRevSucc : revWordIter wRev k ⁀' bit = revWordIter wRev (k + 1) := by
            rw [revWordIter_succ, hLhRev]
          have hU1 : concatWord (regs dst) (unaryWord k) ⁀' 1 = concatWord (regs dst) (unaryWord (k + 1)) := by
            rw [← concatWord_seqCons (hW dst) (unaryWord_word k) (by norm_num), unaryWord_succ]
          funext j
          by_cases hjd : j = dst
          · rw [hjd]; simp only [slotSet, ↓reduceIte, hd0, hU1, regsK]
          · by_cases hjs : j = src
            · rw [hjs]; simp only [slotSet, hsd, ↓reduceIte, s2, hs0, hbb, hRevSucc, regsK]
            · by_cases hjt : j = tmp
              · rw [hjt]; simp [slotSet, hdt.symm, hst.symm, s2, s1, regsK]
              · simp [slotSet, hjd, hjs, hjt, s2, s1, regsK]
        rw [hEqEnd] at hp2
        simpa only [two_mul] using WRunV.seq_cont hp1 hp2
      rcases hb01 with h0 | h1
      · have hb0 : bit = 0 := h0
        simp only [hb0, ↓reduceIte]; exact hDo false hb0.symm
      · have hb1 : bit = 1 := h1
        have h10 : (1 : V) ≠ 0 := Arithmetic.one_ne_zero
        simp only [hb1, h10, ↓reduceIte]; exact hDo true hb1.symm
  have hRegs0 : regsK 0 = r1 := by
    funext j; by_cases hjd : j = dst
    · rw [hjd]; simp [regsK, slotSet, unaryWord_zero, concatWord_zero_right (hW dst), hr1d]
    · by_cases hjs : j = src
      · rw [hjs]; simp [regsK, slotSet, hsd, hr1s]
      · by_cases hjt : j = tmp
        · rw [hjt]; simp [regsK, slotSet, hdt.symm, hst.symm, ← hLhRev, sliceWord_self hwRev.1, hr1t]
        · simp [regsK, slotSet, hjd, hjs, hjt]
  have hRegsN : regsK n = slotSet regs dst (concatWord (regs dst) (unaryWord n)) := by
    funext j; by_cases hjd : j = dst
    · rw [hjd]; simp [regsK, slotSet]
    · by_cases hjs : j = src
      · rw [hjs]; simp [regsK, slotSet, hsd, ← hLhRev, show revWordIter wRev (lh wRev) = revWord wRev from rfl,
          wRev, revWord_revWord (hW src)]
      · by_cases hjt : j = tmp
        · rw [hjt]; simp [regsK, slotSet, hdt.symm, hst.symm, ht0]
        · simp [regsK, slotSet, hjd, hjs, hjt, hr1Eq]
  have hEnd : WRunV hO (.whilePop tmp (.seq (.push src false) (.push dst true))
      (.seq (.push src true) (.push dst true))) param (regsK n) (regsK n) 0 C := by
    have hWn : AllWords (regsK n) := by rw [hRegsN]; exact allWords_slotSet hW (concatWord_word _ _)
    exact (WRunV.whilePop_empty hO tmp _ _ param (regsK n) hWn
      (by rw [hRegsN]; simp [slotSet, hdt.symm, ht0])).weaken
      ((wStep_le_wUnit (hTotK n (le_refl _))).trans (by
        dsimp only [C]; rw [show (3 : V) = 1 + 2 by norm_num, add_mul, one_mul]; exact le_self_add))
  have hLoop := WRunV.whilePop_ind StepDef ⟪packRegs R r1, C⟫ regsK BK hStepDef hStep hEnd
  rw [hRegs0, hRegsN] at hLoop
  have hComp := WRunV.seq_cont h1 hLoop
  refine hComp.weaken ?_
  have hU : wUnit R (totLen regs) ≤ wUnit R (2 * totLen regs) :=
    wUnit_mono (by rw [two_mul]; exact le_self_add)
  calc (n + 1) * (2 * wUnit R (totLen regs)) + (n * C + C)
      = (n + 1) * (2 * wUnit R (totLen regs)) + (n + 1) * (3 * wUnit R (2 * totLen regs)) := by
          dsimp only [C, M]; congr 1; rw [add_mul, one_mul]
    _ ≤ (n + 1) * (2 * wUnit R (2 * totLen regs)) + (n + 1) * (3 * wUnit R (2 * totLen regs)) :=
          add_le_add_left (Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left hU)) _
    _ = (n + 1) * (5 * wUnit R (2 * totLen regs)) := by
          rw [← mul_add, ← add_mul, show (2 : V) + 3 = 5 by norm_num]

/-- Exact `WRunV` specification of `wMakePairWord xReg yReg xyReg tmp` (pairwise distinct,
`regs tmp = 0`): writes `pairWordHFS (regs xReg) (regs yReg)` into `xyReg`, preserving `xReg`,
`yReg`, and `tmp = 0`. -/
theorem wMakePairWord_runV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} {xReg yReg xyReg tmp : Fin R}
    (_hxy : xReg ≠ yReg) (hxxy : xReg ≠ xyReg) (hxt : xReg ≠ tmp)
    (hyxy : yReg ≠ xyReg) (hyt : yReg ≠ tmp) (hxyt : xyReg ≠ tmp)
    (param : V) (regs : Fin R → V) (hW : AllWords regs) (ht0 : regs tmp = 0) :
    WRunV hO (wMakePairWord xReg yReg xyReg tmp) param regs
      (slotSet regs xyReg (pairWordHFS (regs xReg) (regs yReg))) 0
      ((lh (regs xyReg) + 2 * lh (regs xReg) + lh (regs yReg) + 5) *
        (5 * wUnit R (6 * totLen regs + 2))) := by
  ul_fast_pa V
  let M : V := 6 * totLen regs + 2
  let r1 := slotSet regs xyReg 0
  have hW1 : AllWords r1 := allWords_slotSet hW word_zero
  have hT1 : totLen r1 ≤ totLen regs := totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])
  have h1 := wClear_runV hO xyReg param regs hW
  have h2 := wAppendUnaryLen_runV hO hxxy hxt hxyt param r1 hW1 (by simp [r1, slotSet, hxyt.symm, ht0])
  let r2 := slotSet r1 xyReg (concatWord (r1 xyReg) (unaryWord (lh (r1 xReg))))
  have hr2xy : r2 xyReg = unaryWord (lh (regs xReg)) := by
    simp [r2, r1, slotSet, hxxy, concatWord_zero_left (unaryWord_word _)]
  have hW2 : AllWords r2 := allWords_slotSet hW1 (concatWord_word _ _)
  have hT2 : totLen r2 ≤ 2 * totLen regs := by
    calc totLen r2 ≤ totLen r1 + lh (unaryWord (lh (regs xReg))) := by
            have := totLen_slotSet_le_add r1 xyReg (unaryWord (lh (regs xReg)))
            rwa [show slotSet r1 xyReg (unaryWord (lh (regs xReg))) = r2 by
              funext j; by_cases hj : j = xyReg <;> simp [r2, r1, slotSet, hj, hxxy, concatWord_zero_left (unaryWord_word _)]] at this
      _ = totLen r1 + lh (regs xReg) := by rw [lh_unaryWord]
      _ ≤ totLen regs + totLen regs := add_le_add hT1 (lh_slot_le_totLen regs xReg)
      _ = 2 * totLen regs := (two_mul _).symm
  have h3 := WRunV.push hO xyReg false param r2 hW2
  let r3 := slotSet r2 xyReg (r2 xyReg ⁀' 0)
  have hW3 : AllWords r3 := allWords_slotSet hW2 ((hW2 xyReg).append (by norm_num))
  have hr3xy : r3 xyReg = testWord (wlen (regs xReg)) 0 := by
    simp only [r3, slotSet, ↓reduceIte, hr2xy, testWord, unaryWord, length_of_word (hW xReg),
      repeat_succ, repeat_zero]
  have hT3 : totLen r3 ≤ 2 * totLen regs + 1 := by
    have ha := totLen_slotSet_add r2 xyReg (r2 xyReg ⁀' 0)
    rw [(hW2 xyReg).1.lh_seqCons] at ha
    have heq : totLen r3 = totLen r2 + 1 := (add_left_inj (lh (r2 xyReg))).mp (by rw [ha]; ac_rfl)
    rw [heq]; exact add_le_add_left hT2 1
  have h4 := wAppendCopy_runV hO hxxy hxt hxyt param r3 hW3 (by simp [r3, r2, r1, slotSet, hxyt.symm, ht0])
  let r4 := slotSet r3 xyReg (concatWord (r3 xyReg) (r3 xReg))
  have hW4 : AllWords r4 := allWords_slotSet hW3 (concatWord_word _ _)
  have hr4x : r3 xReg = regs xReg := by simp [r3, r2, r1, slotSet, hxxy]
  have hr4xy : r4 xyReg = concatWord (testWord (wlen (regs xReg)) 0) (regs xReg) := by
    simp [r4, slotSet, hr3xy, hr4x]
  have hT4 : totLen r4 ≤ 3 * totLen regs + 1 := by
    have ha := totLen_slotSet_add r3 xyReg (concatWord (r3 xyReg) (r3 xReg))
    rw [concatWord_lh, length_of_word (hW3 xyReg), length_of_word (hW3 xReg)] at ha
    have heq : totLen r4 = totLen r3 + lh (regs xReg) :=
      (add_left_inj (lh (r3 xyReg))).mp (by rw [ha, hr4x]; ac_rfl)
    rw [heq]
    calc totLen r3 + lh (regs xReg) ≤ (2 * totLen regs + 1) + totLen regs := add_le_add hT3 (lh_slot_le_totLen regs xReg)
      _ = 3 * totLen regs + 1 := by
          rw [show (3 : V) = 2 + 1 by norm_num, add_mul, one_mul]; ac_rfl
  have h5 := wAppendCopy_runV hO hyxy hyt hxyt param r4 hW4 (by simp [r4, r3, r2, r1, slotSet, hxyt.symm, ht0])
  have hr5Eq : slotSet r4 xyReg (concatWord (r4 xyReg) (r4 yReg)) =
      slotSet regs xyReg (pairWordHFS (regs xReg) (regs yReg)) := by
    have hr4y : r4 yReg = regs yReg := by simp [r4, r3, r2, r1, slotSet, hyxy]
    funext j; by_cases hj : j = xyReg
    · rw [hj]; simp [slotSet, hr4xy, hr4y, pairWordHFS]
    · simp [slotSet, hj, r4, r3, r2, r1]
  rw [hr5Eq] at h5
  have hAll := WRunV.seq_cont h1 (WRunV.seq_cont h2 (WRunV.seq_cont h3 (WRunV.seq_cont h4 h5)))
  refine hAll.weaken ?_
  have hM1 : 10 * totLen regs + 10 * (R : V) + 7 ≤ 5 * wUnit R M := by
    have h0 : 10 * totLen regs + 10 * (R : V) + 7 ≤ wUnit R M := by
      dsimp only [wUnit, M]
      refine (add_le_add_left (add_le_add_left (Arithmetic.mul_le_mul_left ?_) _) 7).trans (add_le_add_right (by norm_num) _)
      rw [show (6 : V) = 1 + 5 by norm_num, add_mul, one_mul]; exact le_self_add.trans le_self_add
    exact h0.trans (by rw [show (5 : V) = 1 + 4 by norm_num, add_mul, one_mul]; exact le_self_add)
  have hM2 : 2 * totLen r1 ≤ M := by
    dsimp only [M]
    calc 2 * totLen r1 ≤ 2 * totLen regs := Arithmetic.mul_le_mul_left hT1
      _ ≤ 6 * totLen regs + 2 := (Arithmetic.mul_le_mul_right (by norm_num)).trans le_self_add
  have hM3 : totLen r2 ≤ M := by
    dsimp only [M]
    exact hT2.trans ((Arithmetic.mul_le_mul_right (by norm_num)).trans le_self_add)
  have hM4 : 2 * totLen r3 ≤ M := by
    dsimp only [M]
    calc 2 * totLen r3 ≤ 2 * (2 * totLen regs + 1) := Arithmetic.mul_le_mul_left hT3
      _ = 4 * totLen regs + 2 := by rw [mul_add, ← mul_assoc]; norm_num
      _ ≤ 6 * totLen regs + 2 := add_le_add_left (Arithmetic.mul_le_mul_right (by norm_num)) 2
  have hM5 : 2 * totLen r4 ≤ M := by
    dsimp only [M]
    calc 2 * totLen r4 ≤ 2 * (3 * totLen regs + 1) := Arithmetic.mul_le_mul_left hT4
      _ = 6 * totLen regs + 2 := by rw [mul_add, ← mul_assoc]; norm_num
  have hS3 : 10 * totLen r2 + 10 * (R : V) + 6 ≤ 1 * (5 * wUnit R M) := by
    rw [one_mul]; exact (wStep_le_wUnit hM3).trans (by rw [show (5 : V) = 1 + 4 by norm_num, add_mul, one_mul]; exact le_self_add)
  have hr1x : r1 xReg = regs xReg := by simp [r1, slotSet, hxxy]
  have hr4y : r4 yReg = regs yReg := by simp [r4, r3, r2, r1, slotSet, hyxy]
  rw [hr1x, hr4x, hr4y]
  have hB1 : (lh (regs xyReg) + 1) * (10 * totLen regs + 10 * (R : V) + 7) ≤ (lh (regs xyReg) + 1) * (5 * wUnit R M) :=
    Arithmetic.mul_le_mul_left hM1
  have hB2 : (lh (regs xReg) + 1) * (5 * wUnit R (2 * totLen r1)) ≤ (lh (regs xReg) + 1) * (5 * wUnit R M) :=
    Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left (wUnit_mono hM2))
  have hB4 : (lh (regs xReg) + 1) * (5 * wUnit R (2 * totLen r3)) ≤ (lh (regs xReg) + 1) * (5 * wUnit R M) :=
    Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left (wUnit_mono hM4))
  have hB5 : (lh (regs yReg) + 1) * (5 * wUnit R (2 * totLen r4)) ≤ (lh (regs yReg) + 1) * (5 * wUnit R M) :=
    Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left (wUnit_mono hM5))
  calc _ ≤ (lh (regs xyReg) + 1) * (5 * wUnit R M) +
        ((lh (regs xReg) + 1) * (5 * wUnit R M) +
          (1 * (5 * wUnit R M) +
            ((lh (regs xReg) + 1) * (5 * wUnit R M) + (lh (regs yReg) + 1) * (5 * wUnit R M)))) :=
        add_le_add hB1 (add_le_add hB2 (add_le_add hS3 (add_le_add hB4 hB5)))
    _ = (lh (regs xyReg) + 2 * lh (regs xReg) + lh (regs yReg) + 5) * (5 * wUnit R M) := by
        simp only [← add_mul]; congr 1
        rw [two_mul, show (5 : V) = 1 + 1 + 1 + 1 + 1 by norm_num]; ac_rfl

/-- Uniform `totLen` upper bound `(R : V) * B` when every register has length `≤ B`. -/
theorem totLen_le_mul {R : Nat} (regs : Fin R → V) (B : V)
    (h : ∀ j : Fin R, lh (regs j) ≤ B) : totLen regs ≤ (R : V) * B := by
  have hS : ∀ n i : Nat, i + n ≤ R → slotSum R regs i n ≤ (n : V) * B := by
    intro n; induction n with
    | zero => intro _ _; simp [slotSum]
    | succ m ih =>
      intro i him
      have hi : i < R := by omega
      simp only [slotSum, hi, ↓reduceDIte, Nat.cast_add_one, add_mul, one_mul]
      rw [add_comm ((m : V) * B) B]
      exact add_le_add (h ⟨i, hi⟩) (ih (i + 1) (by omega))
  exact hS R 0 (by omega)

/-- Single continuing step of `.whilePop r on0 on1` composed with a residual `WRunV` run. -/
theorem WRunV.whilePop_step_cont {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    {hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef} {R : Nat} {r : Fin R} {on0 on1 : WProg R}
    {param w' b b1 b2 : V} {regs regs1 regs2 : Fin R → V} {exIdx : Fin 3}
    (hW : AllWords regs) (hw' : Word w') (hb : b = 0 ∨ b = 1) (hEq : regs r = w' ⁀' b)
    (hBody : WRunV hO (if b = 0 then on0 else on1) param (slotSet regs r w') regs1 0 b1)
    (hRest : WRunV hO (.whilePop r on0 on1) param regs1 regs2 exIdx b2) :
    WRunV hO (.whilePop r on0 on1) param regs regs2 exIdx
      ((10 * totLen regs + 10 * (R : V) + 6) + b1 + b2) := by
  ul_fast_pa V
  intro p base exits hInst wl tailW ql qr tr hB
  obtain ⟨t1, ql1, q1, tr1, dt1, ht1, hql1, hq1, hdt1, hr1⟩ :=
    WRunV.whilePop_iter_reach hInst hW hw' hb hEq hBody wl tailW ql qr tr hB.1 hB.2.1 hB.2.2.1 hB.2.2.2
  simp only [unpackRegs_packRegs] at hr1
  obtain ⟨t2, ql2, q2, tr2, dt2, ht2, hql2, hq2, h1b, hdt2, hr2⟩ :=
    hRest p base exits hInst wl t1 ql1 q1 tr1 ⟨hB.1, ht1, hql1, hq1⟩
  exact ⟨t2, ql2, q2, tr2, dt1 + dt2, ht2, hql2, hq2, h1b.trans le_add_self,
    add_le_add hdt1 hdt2, by rw [runOracle_add, hr1, hr2]⟩

/-- Every individual slot length is `≤ B` whenever `totLen regs ≤ B`. -/
theorem totLen_slotSet_mul {R : Nat} {regs : Fin R → V} {B : V}
    (hB : totLen regs ≤ B) : ∀ j : Fin R, lh (regs j) ≤ B :=
  fun j => (lh_slot_le_totLen regs j).trans hB

/-- Exact `WRunV` specification of `wDiv2Push rReg yReg tmp flagReg` (pairwise distinct,
`regs rReg = unaryWord c`, `regs tmp = 0`, `regs flagReg = 0`): replaces `rReg` with
`unaryWord (c / 2)` and pushes `c % 2` onto `yReg`, restoring `tmp = flagReg = 0`. -/
theorem wDiv2Push_runV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} {rReg yReg tmp flagReg : Fin R}
    (hry : rReg ≠ yReg) (hrt : rReg ≠ tmp) (hrf : rReg ≠ flagReg)
    (hyt : yReg ≠ tmp) (hyf : yReg ≠ flagReg) (htf : tmp ≠ flagReg)
    (param : V) (regs : Fin R → V) (c : V) (hW : AllWords regs)
    (hr : regs rReg = unaryWord c) (ht0 : regs tmp = 0) (hf0 : regs flagReg = 0) :
    WRunV hO (wDiv2Push rReg yReg tmp flagReg) param regs
      (slotSet (slotSet regs rReg (unaryWord (c / 2))) yReg (regs yReg ⁀' (c % 2))) 0
      ((c + 3) * (6 * wUnit R ((R : V) * (totLen regs + c + 3)))) := by
  ul_fast_pa V
  let q := c / 2; let rem := c % 2
  have hdiv : 2 * q + rem = c := div_add_mod c 2
  have hremLt : rem < 2 := mod_lt c Arithmetic.two_pos
  have hqLe : q ≤ c := div_le c 2
  let B : V := totLen regs + c + 3
  let M : V := (R : V) * B
  let C : V := 6 * wUnit R M
  have hRegB : ∀ j : Fin R, lh (regs j) ≤ B :=
    totLen_slotSet_mul (le_self_add.trans le_self_add)
  have h1B : (1 : V) ≤ B := le_trans (by norm_num) le_add_self
  have hcB : c ≤ B := le_trans le_add_self le_self_add
  let rInit := slotSet regs flagReg (unaryWord 1)
  have hPushFlag : WRunV hO (.push flagReg true) param regs rInit 0 (wUnit R M) := by
    have hp := (WRunV.push hO flagReg true param regs hW).weaken (wStep_le_wUnit (totLen_le_mul regs B hRegB))
    simp only [↓reduceIte] at hp
    have hEq : slotSet regs flagReg (regs flagReg ⁀' 1) = rInit := by
      funext j; by_cases hj : j = flagReg
      · rw [hj]; simp [rInit, slotSet, hf0, unaryWord_one]
      · simp [rInit, slotSet, hj]
    rwa [hEq] at hp
  let regsK : V → Fin R → V := fun k =>
    slotSet (slotSet (slotSet regs rReg (unaryWord (c - 2 * k))) tmp (unaryWord k)) flagReg (unaryWord 1)
  let BK : V → V := fun k => k * C
  let StepDef : ArithmeticSemisentence 3 :=
    “out k pV. ∃ rVec0 c0 p2 cVal lc u1 u2 u3 r1 r2 r3 bk,
      !pi₁Def rVec0 pV ∧ !pi₂Def p2 pV ∧ !pi₁Def cVal p2 ∧ !pi₂Def c0 p2 ∧
      !subDef lc cVal (2 * k) ∧ !unaryWordDef.val u1 lc ∧ !unaryWordDef.val u2 k ∧
      !unaryWordDef.val u3 1 ∧ !(vecSetDef R rReg).val r1 rVec0 u1 ∧
      !(vecSetDef R tmp).val r2 r1 u2 ∧ !(vecSetDef R flagReg).val r3 r2 u3 ∧
      bk = k * c0 ∧ !pairDef out r3 bk”
  have hStepDef : ∀ k out : V, StepDef.Evalb ![out, k, ⟪packRegs R regs, ⟪c, C⟫⟫] ↔
      out = ⟪packRegs R (regsK k), BK k⟫ := fun k out => by
    ul_evalb_simp [StepDef, vecSetDef_eval, unpackRegs_packRegs, regsK, BK]
  have hBoundK : ∀ k : V, k ≤ q → ∀ j : Fin R, lh (regsK k j) ≤ B := by
    intro k hk j
    by_cases h1 : j = flagReg
    · rw [h1]; simp only [regsK, slotSet, ↓reduceIte, lh_unaryWord]; exact h1B
    · by_cases h2 : j = tmp
      · rw [h2]; simp only [regsK, slotSet, htf, ↓reduceIte, lh_unaryWord]; exact (hk.trans hqLe).trans hcB
      · by_cases h3 : j = rReg
        · rw [h3]; simp only [regsK, slotSet, hrf, hrt, ↓reduceIte, lh_unaryWord]
          have h2k : 2 * k ≤ c := (Arithmetic.mul_le_mul_left hk).trans (by rw [← hdiv]; exact le_self_add)
          exact (le_trans le_self_add (by rw [sub_add_self_of_le h2k])).trans hcB
        · simp [regsK, slotSet, h1, h2, h3, hRegB j]
  have hStep : ∀ k : V, k < q →
      ∃ w' bit dB : V, AllWords (regsK k) ∧ Word w' ∧ (bit = 0 ∨ bit = 1) ∧ regsK k flagReg = w' ⁀' bit ∧
        BK k + ((10 * totLen (regsK k) + 10 * (R : V) + 6) + dB) ≤ BK (k + 1) ∧
        WRunV hO (if bit = 0 then .nop else
            .popBranch rReg (.seq (.push yReg false) (wRevMove tmp rReg))
              (.popBranch rReg (.seq (.push yReg true) (wRevMove tmp rReg))
                (.seq (.push tmp true) (.push flagReg true)) (.seq (.push tmp true) (.push flagReg true)))
              (.popBranch rReg (.seq (.push yReg true) (wRevMove tmp rReg))
                (.seq (.push tmp true) (.push flagReg true)) (.seq (.push tmp true) (.push flagReg true))))
          param (slotSet (regsK k) flagReg w') (regsK (k + 1)) 0 dB := by
    intro k hk
    have hWk : AllWords (regsK k) :=
      allWords_slotSet (allWords_slotSet (allWords_slotSet hW (unaryWord_word _)) (unaryWord_word _)) (unaryWord_word _)
    have hFlagEq : regsK k flagReg = 0 ⁀' 1 := by simp [regsK, slotSet, unaryWord_one]
    have hTotKk : totLen (regsK k) ≤ M := totLen_le_mul _ B (hBoundK k (le_of_lt hk))
    let s0 := slotSet (regsK k) flagReg 0
    have hW0 : AllWords s0 := allWords_slotSet hWk word_zero
    have hT0 : totLen s0 ≤ M := (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans hTotKk
    have h2k2 : 2 * (k + 1) ≤ c := (Arithmetic.mul_le_mul_left (lt_iff_succ_le.mp hk)).trans (by rw [← hdiv]; exact le_self_add)
    have hSub2 : c - 2 * k = (c - 2 * (k + 1)) + 2 := by
      have h1 : (c - 2 * k) + 2 * k = c := sub_add_self_of_le (le_trans (Arithmetic.mul_le_mul_left le_self_add) h2k2)
      have h2 : (c - 2 * (k + 1)) + 2 * (k + 1) = c := sub_add_self_of_le h2k2
      have h3 : ((c - 2 * (k + 1)) + 2) + 2 * k = c := by
        calc _ = (c - 2 * (k + 1)) + (2 * k + 2) := by ac_rfl
          _ = (c - 2 * (k + 1)) + 2 * (k + 1) := by rw [mul_add, mul_one]
          _ = c := h2
      exact (add_left_inj (2 * k)).mp (h1.trans h3.symm)
    let m := c - 2 * (k + 1)
    have hs0r : s0 rReg = unaryWord (m + 1) ⁀' 1 := by
      simp [s0, regsK, slotSet, hrt, hrf, hSub2, m, show m + 2 = (m + 1) + 1 by rw [add_assoc, one_add_one_eq_two],
        unaryWord_succ]
    let s1 := slotSet s0 rReg (unaryWord (m + 1))
    have hW1 : AllWords s1 := allWords_slotSet hW0 (unaryWord_word _)
    have hT1 : totLen s1 ≤ M := (totLen_slotSet_le_of_le (by rw [hs0r, (unaryWord_word _).1.lh_seqCons]; exact le_self_add)).trans hT0
    have hs1r : s1 rReg = unaryWord m ⁀' 1 := by simp [s1, slotSet, unaryWord_succ]
    let s2 := slotSet s1 rReg (unaryWord m)
    have hW2 : AllWords s2 := allWords_slotSet hW1 (unaryWord_word _)
    have hT2 : totLen s2 ≤ M := (totLen_slotSet_le_of_le (by rw [hs1r, (unaryWord_word _).1.lh_seqCons]; exact le_self_add)).trans hT1
    let s3 := slotSet s2 tmp (s2 tmp ⁀' 1)
    have hW3 : AllWords s3 := allWords_slotSet hW2 ((hW2 tmp).append (by norm_num))
    have hs2t : s2 tmp = unaryWord k := by simp [s2, s1, s0, regsK, slotSet, hrt.symm, htf]
    have hT3 : totLen s3 ≤ M := totLen_le_mul s3 B fun j => by
      by_cases hj : j = tmp
      · rw [hj]; simp only [s3, slotSet, ↓reduceIte, hs2t, (unaryWord_word k).1.lh_seqCons, lh_unaryWord]
        exact ((lt_iff_succ_le.mp hk).trans hqLe).trans hcB
      · simp only [s3, slotSet, hj, ↓reduceIte]
        by_cases hjr : j = rReg
        · rw [hjr]; simp only [s2, slotSet, ↓reduceIte, lh_unaryWord]
          exact (le_trans le_self_add (by rw [sub_add_self_of_le h2k2])).trans hcB
        · by_cases hjf : j = flagReg
          · rw [hjf]; simp [s2, s1, s0, slotSet, hrf.symm, Arithmetic.zero_le]
          · simpa [s2, s1, s0, slotSet, hjr, hjf] using hBoundK k (le_of_lt hk) j
    have hpTmp := (WRunV.push hO tmp true param s2 hW2).weaken (wStep_le_wUnit hT2)
    have hpFlag := (WRunV.push hO flagReg true param s3 hW3).weaken (wStep_le_wUnit hT3)
    simp only [↓reduceIte] at hpTmp hpFlag
    have hEndEq : slotSet s3 flagReg (s3 flagReg ⁀' 1) = regsK (k + 1) := by
      have hf_eq : s3 flagReg = 0 := by simp [s3, s2, s1, s0, slotSet, htf.symm, hrf.symm]
      funext j; by_cases h1 : j = flagReg
      · rw [h1]; simp [slotSet, hf_eq, regsK, unaryWord_one]
      · by_cases h2 : j = tmp
        · rw [h2]; simp [slotSet, htf, s3, hs2t, regsK, unaryWord_succ]
        · by_cases h3 : j = rReg
          · rw [h3]; simp [slotSet, hrf, hrt, s3, s2, regsK, m]
          · simp [slotSet, h1, h2, h3, s3, s2, s1, s0, regsK]
    rw [hEndEq] at hpFlag
    refine ⟨0, 1, 4 * wUnit R M, hWk, word_zero, Or.inr rfl, hFlagEq, ?_, ?_⟩
    · simp only [BK, add_mul, one_mul, C]
      apply add_le_add_right
      calc (10 * totLen (regsK k) + 10 * (R : V) + 6) + 4 * wUnit R M
          ≤ 1 * wUnit R M + 4 * wUnit R M := add_le_add_left (by rw [one_mul]; exact wStep_le_wUnit hTotKk) _
        _ ≤ 6 * wUnit R M := by rw [← add_mul]; exact Arithmetic.mul_le_mul_right (by norm_num)
    · simp only [Arithmetic.one_ne_zero, ↓reduceIte]
      refine (WRunV.popBranch_bit (r := rReg) hW0 (unaryWord_word (m + 1)) (Or.inr rfl) hs0r
        (by
          simp only [Arithmetic.one_ne_zero, ↓reduceIte]
          exact WRunV.popBranch_bit (r := rReg) hW1 (unaryWord_word m) (Or.inr rfl) hs1r
            (by simpa [Arithmetic.one_ne_zero, s1, s2, unaryWord_succ] using WRunV.seq_cont hpTmp hpFlag))).weaken ?_
      calc (10 * totLen s0 + 10 * (R : V) + 6) + ((10 * totLen s1 + 10 * (R : V) + 6) + (wUnit R M + wUnit R M))
          ≤ wUnit R M + (wUnit R M + (wUnit R M + wUnit R M)) :=
            add_le_add (wStep_le_wUnit hT0) (add_le_add (wStep_le_wUnit hT1) (le_refl _))
        _ = 4 * wUnit R M := by rw [show (4 : V) = 1 + (1 + (1 + 1)) by norm_num, add_mul, add_mul, add_mul, one_mul]
  have hRegs0 : regsK 0 = rInit := by
    funext j; by_cases h1 : j = flagReg
    · rw [h1]; simp [regsK, rInit, slotSet]
    · by_cases h2 : j = tmp
      · rw [h2]; simp [regsK, rInit, slotSet, htf, ht0, unaryWord_zero]
      · by_cases h3 : j = rReg
        · rw [h3]; simp [regsK, rInit, slotSet, hrf, hrt, hr]
        · simp [regsK, rInit, slotSet, h1, h2, h3]
  have hSubQ : c - 2 * q = rem := (add_left_inj (2 * q)).mp (by
    rw [sub_add_self_of_le (by rw [← hdiv]; exact le_self_add), add_comm, hdiv])
  let rFinal := slotSet (slotSet regs rReg (unaryWord q)) yReg (regs yReg ⁀' rem)
  have hEnd : WRunV hO (.whilePop flagReg .nop <|
      .popBranch rReg (.seq (.push yReg false) (wRevMove tmp rReg))
        (.popBranch rReg (.seq (.push yReg true) (wRevMove tmp rReg))
          (.seq (.push tmp true) (.push flagReg true)) (.seq (.push tmp true) (.push flagReg true)))
        (.popBranch rReg (.seq (.push yReg true) (wRevMove tmp rReg))
          (.seq (.push tmp true) (.push flagReg true)) (.seq (.push tmp true) (.push flagReg true))))
      param (regsK q) rFinal 0 ((q + 2) * C) := by
    have hWq : AllWords (regsK q) :=
      allWords_slotSet (allWords_slotSet (allWords_slotSet hW (unaryWord_word _)) (unaryWord_word _)) (unaryWord_word _)
    have hTotQ : totLen (regsK q) ≤ M := totLen_le_mul _ B (hBoundK q (le_refl _))
    let s0 := slotSet (regsK q) flagReg 0
    have hW0 : AllWords s0 := allWords_slotSet hWq word_zero
    have hT0 : totLen s0 ≤ M := (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans hTotQ
    have hWFinal : AllWords rFinal :=
      allWords_slotSet (allWords_slotSet hW (unaryWord_word q)) ((hW yReg).append hremLt)
    have hTFinal : totLen rFinal ≤ M := totLen_le_mul rFinal B fun j => by
      by_cases h1 : j = yReg
      · rw [h1]; simp only [rFinal, slotSet, ↓reduceIte, (hW yReg).1.lh_seqCons]
        exact (add_le_add_left (lh_slot_le_totLen regs yReg) 1).trans (le_trans (add_le_add_left le_self_add 1) (add_le_add_right (by norm_num) _))
      · by_cases h2 : j = rReg
        · rw [h2]; simp only [rFinal, slotSet, hry, ↓reduceIte, lh_unaryWord]; exact hqLe.trans hcB
        · simp [rFinal, slotSet, h1, h2, hRegB j]
    have hBodyFin : WRunV hO
        (.popBranch rReg (.seq (.push yReg false) (wRevMove tmp rReg))
          (.popBranch rReg (.seq (.push yReg true) (wRevMove tmp rReg))
            (.seq (.push tmp true) (.push flagReg true)) (.seq (.push tmp true) (.push flagReg true)))
          (.popBranch rReg (.seq (.push yReg true) (wRevMove tmp rReg))
            (.seq (.push tmp true) (.push flagReg true)) (.seq (.push tmp true) (.push flagReg true))))
        param s0 rFinal 0 ((q + 1) * (5 * wUnit R M)) := by
      have hDoExit : ∀ (sBase : Fin R → V) (bb : Bool),
          AllWords sBase → totLen sBase ≤ M →
          sBase rReg = 0 → sBase tmp = unaryWord q → sBase flagReg = 0 → sBase yReg = regs yReg →
          (∀ j : Fin R, j ≠ rReg → j ≠ yReg → j ≠ tmp → j ≠ flagReg → sBase j = regs j) →
          (if bb then (1 : V) else 0) = rem →
          WRunV hO (.seq (.push yReg bb) (wRevMove tmp rReg)) param sBase rFinal 0
            (wUnit R M + (q + 1) * (2 * wUnit R M)) := by
        intro sBase bb hWb hTb hsr hst hsf hsy hsRest hbb
        have hpY := (WRunV.push hO yReg bb param sBase hWb).weaken (wStep_le_wUnit hTb)
        let sY := slotSet sBase yReg (sBase yReg ⁀' (if bb then 1 else 0))
        have hWY : AllWords sY := allWords_slotSet hWb ((hWb yReg).append (by cases bb <;> norm_num))
        have hTY : totLen sY ≤ M := totLen_le_mul sY B fun j => by
          by_cases h1 : j = yReg
          · rw [h1]; simp only [sY, slotSet, ↓reduceIte, hsy, (hW yReg).1.lh_seqCons]
            exact (add_le_add_left (lh_slot_le_totLen regs yReg) 1).trans (le_trans (add_le_add_left le_self_add 1) (add_le_add_right (by norm_num) _))
          · by_cases h2 : j = tmp
            · rw [h2]; simp only [sY, slotSet, hyt.symm, ↓reduceIte, hst, lh_unaryWord]; exact hqLe.trans hcB
            · by_cases h3 : j = rReg
              · rw [h3]; simp [sY, slotSet, hry, hsr, Arithmetic.zero_le]
              · by_cases h4 : j = flagReg
                · rw [h4]; simp [sY, slotSet, hyf.symm, hsf, Arithmetic.zero_le]
                · simp [sY, slotSet, h1, hsRest j h3 h1 h2 h4, hRegB j]
        have hMove := wRevMove_runV hO hrt.symm param sY hWY
        have hsYt : sY tmp = unaryWord q := by simp [sY, slotSet, hyt.symm, hst]
        have hsYr : sY rReg = 0 := by simp [sY, slotSet, hry, hsr]
        have hEndEq : slotSet (slotSet sY tmp 0) rReg (concatWord (sY rReg) (revWord (sY tmp))) = rFinal := by
          funext j; by_cases h1 : j = yReg
          · rw [h1]; simp [rFinal, slotSet, hry.symm, hyt, sY, hsy, hbb]
          · by_cases h2 : j = rReg
            · rw [h2]; simp [rFinal, slotSet, hry, hsYr, hsYt, concatWord_zero_left (unaryWord_word q)]
            · by_cases h3 : j = tmp
              · rw [h3]; simp [rFinal, slotSet, hyt.symm, hrt.symm, ht0]
              · by_cases h4 : j = flagReg
                · rw [h4]; simp [rFinal, slotSet, hyf.symm, hrf.symm, htf.symm, sY, hsf, hf0]
                · simp [rFinal, slotSet, h1, h2, h3, h4, sY, hsRest j h2 h1 h3 h4]
        rw [hEndEq, hsYt, lh_unaryWord] at hMove
        exact WRunV.seq_cont hpY (hMove.weaken (Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left (wUnit_mono hTY))))
      rcases zero_or_succ rem with hrem0 | ⟨j, hj⟩
      · have hs0r : s0 rReg = 0 := by simp [s0, regsK, slotSet, hrf, hrt, hSubQ, hrem0, unaryWord_zero]
        have hSeq := hDoExit s0 false hW0 hT0 hs0r (by simp [s0, regsK, slotSet, htf])
          (by simp [s0, slotSet]) (by simp [s0, regsK, slotSet, hyf, hyt, hry.symm])
          (fun j h1 _ h3 h4 => by simp [s0, regsK, slotSet, h1, h3, h4]) hrem0.symm
        refine (WRunV.popBranch_empty (r := rReg) hW0 hs0r hSeq).weaken ?_
        calc (10 * totLen s0 + 10 * (R : V) + 6) + (wUnit R M + (q + 1) * (2 * wUnit R M))
            ≤ 2 * wUnit R M + (q + 1) * (2 * wUnit R M) := by
              rw [two_mul, ← add_assoc]
              exact add_le_add_left (add_le_add_left (wStep_le_wUnit hT0) _) _
          _ ≤ (q + 1) * (3 * wUnit R M) + (q + 1) * (2 * wUnit R M) := add_le_add_left (by
              calc 2 * wUnit R M ≤ 1 * (3 * wUnit R M) := by rw [one_mul]; exact Arithmetic.mul_le_mul_right (by norm_num)
                _ ≤ (q + 1) * (3 * wUnit R M) := Arithmetic.mul_le_mul_right le_add_self) _
          _ = (q + 1) * (5 * wUnit R M) := by rw [← mul_add, ← add_mul, show (3 : V) + 2 = 5 by norm_num]
      · have hrem1 : rem = 1 := by
          rcases zero_or_succ j with rfl | ⟨j', rfl⟩
          · simpa using hj
          · exfalso; rw [hj] at hremLt
            exact not_le_of_gt hremLt (by
              rw [show (2 : V) = 0 + 1 + 1 by norm_num]
              exact add_le_add_left (add_le_add_left (Arithmetic.zero_le j') 1) 1)
        have hs0r : s0 rReg = 0 ⁀' 1 := by simp [s0, regsK, slotSet, hrf, hrt, hSubQ, hrem1, unaryWord_one]
        let s1 := slotSet s0 rReg 0
        have hW1 : AllWords s1 := allWords_slotSet hW0 word_zero
        have hT1 : totLen s1 ≤ M := (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans hT0
        have hSeq := hDoExit s1 true hW1 hT1 (by simp [s1, slotSet]) (by simp [s1, s0, regsK, slotSet, hrt.symm, htf])
          (by simp [s1, s0, slotSet, hrf.symm]) (by simp [s1, s0, regsK, slotSet, hry.symm, hyf, hyt])
          (fun j h1 _ h3 h4 => by simp [s1, s0, regsK, slotSet, h1, h3, h4]) hrem1.symm
        refine (WRunV.popBranch_bit (r := rReg) hW0 word_zero (Or.inr rfl) hs0r
          (by
            simp only [Arithmetic.one_ne_zero, ↓reduceIte]
            exact WRunV.popBranch_empty (r := rReg) hW1 (by simp [s1, slotSet]) hSeq)).weaken ?_
        calc (10 * totLen s0 + 10 * (R : V) + 6) +
              ((10 * totLen s1 + 10 * (R : V) + 6) + (wUnit R M + (q + 1) * (2 * wUnit R M)))
            ≤ 3 * wUnit R M + (q + 1) * (2 * wUnit R M) := by
              rw [show (3 : V) * wUnit R M = wUnit R M + wUnit R M + wUnit R M by
                rw [show (3 : V) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]]
              calc _ = ((10 * totLen s0 + 10 * (R : V) + 6) + (10 * totLen s1 + 10 * (R : V) + 6) + wUnit R M) +
                    (q + 1) * (2 * wUnit R M) := by ac_rfl
                _ ≤ (wUnit R M + wUnit R M + wUnit R M) + (q + 1) * (2 * wUnit R M) :=
                    add_le_add_left (add_le_add_left (add_le_add (wStep_le_wUnit hT0) (wStep_le_wUnit hT1)) _) _
          _ ≤ (q + 1) * (3 * wUnit R M) + (q + 1) * (2 * wUnit R M) := add_le_add_left (by
              simpa [one_mul] using Arithmetic.mul_le_mul_right (a := 3 * wUnit R M) (le_add_self : (1 : V) ≤ q + 1)) _
          _ = (q + 1) * (5 * wUnit R M) := by rw [← mul_add, ← add_mul, show (3 : V) + 2 = 5 by norm_num]
    refine (WRunV.whilePop_step_cont hWq word_zero (Or.inr rfl)
      (by simp [regsK, slotSet, unaryWord_one]) (by simpa [Arithmetic.one_ne_zero] using hBodyFin)
      ((WRunV.whilePop_empty hO flagReg _ _ param rFinal hWFinal
        (by simp [rFinal, slotSet, hyf.symm, hrf.symm, hf0])).weaken (wStep_le_wUnit hTFinal))).weaken ?_
    dsimp only [C]
    calc (10 * totLen (regsK q) + 10 * (R : V) + 6) + (q + 1) * (5 * wUnit R M) + wUnit R M
        ≤ (q + 1) * (5 * wUnit R M) + 2 * wUnit R M := by
          rw [two_mul]; calc _ = (q + 1) * (5 * wUnit R M) + ((10 * totLen (regsK q) + 10 * (R : V) + 6) + wUnit R M) := by ac_rfl
            _ ≤ _ := add_le_add_right (add_le_add_left (wStep_le_wUnit hTotQ) _) _
      _ ≤ (q + 1) * (6 * wUnit R M) + 1 * (6 * wUnit R M) := add_le_add
          (Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_right (by norm_num)))
          (by rw [one_mul]; exact Arithmetic.mul_le_mul_right (by norm_num))
      _ = (q + 2) * (6 * wUnit R M) := by
          rw [← add_mul, add_assoc, one_add_one_eq_two]
  have hLoop := WRunV.whilePop_ind StepDef ⟪packRegs R regs, ⟪c, C⟫⟫ regsK BK hStepDef hStep hEnd
  rw [hRegs0] at hLoop
  refine (WRunV.seq_cont hPushFlag hLoop).weaken ?_
  have h2q : 2 * q ≤ c := by rw [← hdiv]; exact le_self_add
  calc wUnit R M + (q * C + (q + 2) * C)
      ≤ 1 * C + (q * C + (q + 2) * C) := add_le_add_left (by
          dsimp only [C]; rw [one_mul, show (6 : V) = 1 + 5 by norm_num, add_mul, one_mul]; exact le_self_add) _
    _ = (2 * q + 3) * C := by
        rw [← add_mul, ← add_mul, two_mul]; congr 1
        rw [show (3 : V) = 1 + 2 by norm_num]; ac_rfl
    _ ≤ (c + 3) * C := Arithmetic.mul_le_mul_right (add_le_add_left h2q 3)

/-- Exact `WRunV` specification of `wWordUnrank rReg yReg tmp flagReg` (pairwise distinct,
`regs rReg = unaryWord r`, `regs yReg = regs tmp = regs flagReg = 0`): writes
`wordUnrankHFS r` into `yReg` and clears `rReg, tmp, flagReg` to `0`. -/
theorem wWordUnrank_runV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} {rReg yReg tmp flagReg : Fin R}
    (hry : rReg ≠ yReg) (hrt : rReg ≠ tmp) (hrf : rReg ≠ flagReg)
    (hyt : yReg ≠ tmp) (hyf : yReg ≠ flagReg) (htf : tmp ≠ flagReg)
    (param : V) (regs : Fin R → V) (r : V) (hW : AllWords regs)
    (hr : regs rReg = unaryWord r) (hy0 : regs yReg = 0)
    (ht0 : regs tmp = 0) (hf0 : regs flagReg = 0) :
    WRunV hO (wWordUnrank rReg yReg tmp flagReg) param regs
      (slotSet (slotSet regs rReg 0) yReg (wordUnrankHFS r)) 0
      ((r + 1) * ((r + 4) * (6 * wUnit R ((R : V) * ((R : V) * (totLen regs + 2 * r + 4) + r + 3))))) := by
  ul_fast_pa V
  -- Find least kStar ≤ r with π₂ (wordUnrankIter r kStar) = 0
  have hIterProps : ∀ k : V, Word (π₁ (wordUnrankIter r k)) ∧
      lh (π₁ (wordUnrankIter r k)) ≤ k ∧ π₂ (wordUnrankIter r k) ≤ r - k := by
    intro k
    let φ : ArithmeticSemisentence 2 :=
      “k r. ∃ z s c ls rk, !wordUnrankIterDef.val z k r ∧ !pi₁Def s z ∧ !pi₂Def c z ∧
        !lhDef ls s ∧ !subDef rk r k ∧ !WordNormalization.wordDef.val s ∧ ls ≤ k ∧ c ≤ rk”
    refine pa_ind_param φ ![r]
      (fun k => Word (π₁ (wordUnrankIter r k)) ∧ lh (π₁ (wordUnrankIter r k)) ≤ k ∧ π₂ (wordUnrankIter r k) ≤ r - k)
      (fun k => by ul_evalb_simp [φ, wordUnrankIter_defined.iff])
      ⟨by simp [wordUnrankIter, wordUnrankConstruction, word_zero],
       by simp [wordUnrankIter, wordUnrankConstruction],
       by simp [wordUnrankIter, wordUnrankConstruction]⟩
      (fun k ih => by
        obtain ⟨hw, hlh, hle⟩ := ih
        rw [show wordUnrankIter r (k + 1) = wordUnrankStep (wordUnrankIter r k) by
          simp [wordUnrankIter, wordUnrankConstruction], wordUnrankStep]
        by_cases hc : π₂ (wordUnrankIter r k) = 0
        · simp only [hc, ↓reduceIte]; exact ⟨hw, hlh.trans le_self_add, Arithmetic.zero_le _⟩
        · simp only [hc, ↓reduceIte, pi₁_pair, pi₂_pair]
          have hrem := mod_lt (π₂ (wordUnrankIter r k) - 1) Arithmetic.two_pos
          refine ⟨hw.append hrem, by rw [hw.1.lh_seqCons]; exact add_le_add_left hlh 1, ?_⟩
          rw [← Arithmetic.sub_sub]; exact (div_le _ _).trans (tsub_le_tsub_right hle 1)) k
  have hExistLeast : ∃ kStar ≤ r, π₂ (wordUnrankIter r kStar) = 0 ∧
      ∀ j < kStar, π₂ (wordUnrankIter r j) ≠ 0 := by
    have hall : ∀ t : V, (∃ k ≤ t, π₂ (wordUnrankIter r k) = 0) →
        ∃ kStar ≤ t, π₂ (wordUnrankIter r kStar) = 0 ∧ ∀ j < kStar, π₂ (wordUnrankIter r j) ≠ 0 := by
      intro t
      let φ : ArithmeticSemisentence 2 :=
        “t r. (∃ k ≤ t, ∃ z c, !wordUnrankIterDef.val z k r ∧ !pi₂Def c z ∧ c = 0) →
          ∃ ks ≤ t, (∃ z c, !wordUnrankIterDef.val z ks r ∧ !pi₂Def c z ∧ c = 0) ∧
            ∀ j < ks, ∃ z c, !wordUnrankIterDef.val z j r ∧ !pi₂Def c z ∧ c ≠ 0”
      refine pa_ind_param φ ![r]
        (fun t => (∃ k ≤ t, π₂ (wordUnrankIter r k) = 0) →
          ∃ ks ≤ t, π₂ (wordUnrankIter r ks) = 0 ∧ ∀ j < ks, π₂ (wordUnrankIter r j) ≠ 0)
        (fun t => by ul_evalb_simp [φ, wordUnrankIter_defined.iff])
        (fun ⟨k, hk, h0⟩ => by
          have hk0 : k = 0 := le_antisymm hk (Arithmetic.zero_le k)
          subst hk0; exact ⟨0, le_refl 0, h0, fun j hj => absurd hj (not_lt_of_ge (Arithmetic.zero_le j))⟩)
        (fun t ih ⟨k, hk, h0⟩ => by
          by_cases hPrev : ∃ j ≤ t, π₂ (wordUnrankIter r j) = 0
          · obtain ⟨ks, hks, hz, hmin⟩ := ih hPrev
            exact ⟨ks, hks.trans le_self_add, hz, hmin⟩
          · push Not at hPrev
            have hkEq : k = t + 1 := by
              rcases lt_or_eq_of_le hk with hlt | rfl
              · exact False.elim (hPrev k (Arithmetic.lt_succ_iff_le.mp hlt) h0)
              · rfl
            subst hkEq
            exact ⟨t + 1, le_refl _, h0, fun j hj => hPrev j (Arithmetic.lt_succ_iff_le.mp hj)⟩) t
    exact hall r ⟨r, le_refl r, le_antisymm (by simpa using (hIterProps r).2.2) (Arithmetic.zero_le _)⟩
  obtain ⟨kStar, hkStarLe, hkStar0, hkStarMin⟩ := hExistLeast
  have hFreeze : ∀ m : V, wordUnrankIter r (kStar + m) = wordUnrankIter r kStar := by
    intro m
    let φ : ArithmeticSemisentence 3 :=
      “m r ks. ∃ z1 z2, !wordUnrankIterDef.val z1 (ks + m) r ∧ !wordUnrankIterDef.val z2 ks r ∧ z1 = z2”
    refine pa_ind_param φ ![r, kStar]
      (fun m => wordUnrankIter r (kStar + m) = wordUnrankIter r kStar)
      (fun m => by ul_evalb_simp [φ, wordUnrankIter_defined.iff])
      (by simp)
      (fun m ih => by
        rw [← add_assoc, show wordUnrankIter r (kStar + m + 1) = wordUnrankStep (wordUnrankIter r (kStar + m)) by
          simp [wordUnrankIter, wordUnrankConstruction], ih, wordUnrankStep, hkStar0]; simp) m
  have hUnrankEq : π₁ (wordUnrankIter r kStar) = wordUnrankHFS r := by
    obtain ⟨m, hm⟩ := le_iff_exists_add.mp hkStarLe
    have h := hFreeze m
    rw [← hm] at h
    exact congrArg (fun z => π₁ z) h.symm
  let B0 : V := totLen regs + 2 * r + 4
  let M0 : V := (R : V) * B0
  let C : V := (r + 4) * (6 * wUnit R ((R : V) * (M0 + r + 3)))
  let regsK : V → Fin R → V := fun k =>
    slotSet (slotSet regs rReg (unaryWord (π₂ (wordUnrankIter r k)))) yReg (π₁ (wordUnrankIter r k))
  let BK : V → V := fun k => k * C
  let StepDef : ArithmeticSemisentence 3 :=
    “out k pV. ∃ rVec0 p2 rVal c0 z s c uc r1 r2 bk,
      !pi₁Def rVec0 pV ∧ !pi₂Def p2 pV ∧ !pi₁Def rVal p2 ∧ !pi₂Def c0 p2 ∧
      !wordUnrankIterDef.val z k rVal ∧ !pi₁Def s z ∧ !pi₂Def c z ∧ !unaryWordDef.val uc c ∧
      !(vecSetDef R rReg).val r1 rVec0 uc ∧ !(vecSetDef R yReg).val r2 r1 s ∧
      bk = k * c0 ∧ !pairDef out r2 bk”
  have hStepDef : ∀ k out : V, StepDef.Evalb ![out, k, ⟪packRegs R regs, ⟪r, C⟫⟫] ↔
      out = ⟪packRegs R (regsK k), BK k⟫ := fun k out => by
    ul_evalb_simp [StepDef, vecSetDef_eval, unpackRegs_packRegs, wordUnrankIter_defined.iff, regsK, BK]
  have hRegB0 : ∀ j : Fin R, lh (regs j) ≤ B0 := totLen_slotSet_mul (le_self_add.trans le_self_add)
  have hrB0 : r ≤ B0 := (le_trans (by rw [two_mul]; exact le_self_add) le_add_self).trans le_self_add
  have hTotK : ∀ k : V, k ≤ r → totLen (regsK k) ≤ M0 := fun k hk =>
    totLen_le_mul (regsK k) B0 fun j => by
      by_cases h1 : j = yReg
      · rw [h1]; simp only [regsK, slotSet, ↓reduceIte]; exact ((hIterProps k).2.1.trans hk).trans hrB0
      · by_cases h2 : j = rReg
        · rw [h2]; simp only [regsK, slotSet, hry, ↓reduceIte, lh_unaryWord]
          exact ((hIterProps k).2.2.trans (le_trans le_self_add (by rw [sub_add_self_of_le hk]))).trans hrB0
        · simp [regsK, slotSet, h1, h2, hRegB0 j]
  have hStep : ∀ k : V, k < kStar →
      ∃ w' bit dB : V, AllWords (regsK k) ∧ Word w' ∧ (bit = 0 ∨ bit = 1) ∧ regsK k rReg = w' ⁀' bit ∧
        BK k + ((10 * totLen (regsK k) + 10 * (R : V) + 6) + dB) ≤ BK (k + 1) ∧
        WRunV hO (if bit = 0 then wDiv2Push rReg yReg tmp flagReg else wDiv2Push rReg yReg tmp flagReg)
          param (slotSet (regsK k) rReg w') (regsK (k + 1)) 0 dB := by
    intro k hk
    have hkLe : k ≤ r := (le_of_lt hk).trans hkStarLe
    have hcnz : π₂ (wordUnrankIter r k) ≠ 0 := hkStarMin k hk
    have hc1 : (1 : V) ≤ π₂ (wordUnrankIter r k) := pos_iff_one_le.mp (pos_iff_ne_zero.mpr hcnz)
    let c := π₂ (wordUnrankIter r k) - 1
    have hcEq : π₂ (wordUnrankIter r k) = c + 1 := (sub_add_self_of_le hc1).symm
    have hcLe : c ≤ r := (le_self_add.trans (le_of_eq hcEq.symm)).trans
      ((hIterProps k).2.2.trans (le_trans le_self_add (by rw [sub_add_self_of_le hkLe])))
    have hWk : AllWords (regsK k) :=
      allWords_slotSet (allWords_slotSet hW (unaryWord_word _)) (hIterProps k).1
    have hTotKk : totLen (regsK k) ≤ M0 := hTotK k hkLe
    have hrEq : regsK k rReg = unaryWord c ⁀' 1 := by
      simp [regsK, slotSet, hry, hcEq, unaryWord_succ]
    let rPop := slotSet (regsK k) rReg (unaryWord c)
    have hWPop : AllWords rPop := allWords_slotSet hWk (unaryWord_word c)
    have hTPop : totLen rPop ≤ M0 :=
      (totLen_slotSet_le_of_le (by rw [hrEq, (unaryWord_word c).1.lh_seqCons]; exact le_self_add)).trans hTotKk
    have hDiv := wDiv2Push_runV hO hry hrt hrf hyt hyf htf param rPop c hWPop
      (by simp [rPop, slotSet]) (by simp [rPop, regsK, slotSet, hrt.symm, hyt.symm, ht0])
      (by simp [rPop, regsK, slotSet, hrf.symm, hyf.symm, hf0])
    have hNextEq : slotSet (slotSet rPop rReg (unaryWord (c / 2))) yReg (rPop yReg ⁀' (c % 2)) = regsK (k + 1) := by
      have hStepW : wordUnrankIter r (k + 1) = ⟪π₁ (wordUnrankIter r k) ⁀' (c % 2), c / 2⟫ := by
        rw [show wordUnrankIter r (k + 1) = wordUnrankStep (wordUnrankIter r k) by
          simp [wordUnrankIter, wordUnrankConstruction], wordUnrankStep]
        simp [hcnz, c]
      funext j; by_cases h1 : j = yReg
      · rw [h1]; simp [rPop, regsK, slotSet, hry.symm, hStepW]
      · by_cases h2 : j = rReg
        · rw [h2]; simp [rPop, regsK, slotSet, hry, hStepW]
        · simp [rPop, regsK, slotSet, h1, h2]
    rw [hNextEq] at hDiv
    have hDivW := hDiv.weaken (mul_le_mul_v (add_le_add_left hcLe 3)
      (Arithmetic.mul_le_mul_left (wUnit_mono (Arithmetic.mul_le_mul_left
        (add_le_add_left (add_le_add hTPop hcLe) 3)))))
    refine ⟨unaryWord c, 1, (r + 3) * (6 * wUnit R ((R : V) * (M0 + r + 3))),
      hWk, unaryWord_word c, Or.inr rfl, hrEq, ?_, by simpa [Arithmetic.one_ne_zero] using hDivW⟩
    dsimp only [BK]
    rw [add_mul k 1 C, one_mul]
    apply add_le_add_right
    have hM0Le : M0 ≤ (R : V) * (M0 + r + 3) := by
      have h1R : (1 : V) ≤ (R : V) := by
        have hpos : 0 < R := Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ rReg))
        exact_mod_cast hpos
      calc M0 = 1 * M0 := (one_mul M0).symm
        _ ≤ (R : V) * M0 := Arithmetic.mul_le_mul_right h1R
        _ ≤ (R : V) * (M0 + r + 3) := Arithmetic.mul_le_mul_left (le_self_add.trans le_self_add)
    dsimp only [C]
    calc (10 * totLen (regsK k) + 10 * (R : V) + 6) + (r + 3) * (6 * wUnit R ((R : V) * (M0 + r + 3)))
        ≤ 1 * (6 * wUnit R ((R : V) * (M0 + r + 3))) + (r + 3) * (6 * wUnit R ((R : V) * (M0 + r + 3))) :=
          add_le_add_left ((wStep_le_wUnit (hTotKk.trans hM0Le)).trans (by
            rw [one_mul, show (6 : V) = 1 + 5 by norm_num, add_mul, one_mul]; exact le_self_add)) _
      _ = (r + 4) * (6 * wUnit R ((R : V) * (M0 + r + 3))) := by
          rw [← add_mul]; congr 1; rw [show (4 : V) = 1 + 3 by norm_num]; ac_rfl
  have hRegs0 : regsK 0 = regs := by
    funext j; by_cases h1 : j = yReg
    · rw [h1]; simp [regsK, slotSet, wordUnrankIter, wordUnrankConstruction, hy0]
    · by_cases h2 : j = rReg
      · rw [h2]; simp [regsK, slotSet, hry, wordUnrankIter, wordUnrankConstruction, hr]
      · simp [regsK, slotSet, h1, h2]
  have hRegsEnd : regsK kStar = slotSet (slotSet regs rReg 0) yReg (wordUnrankHFS r) := by
    funext j; by_cases h1 : j = yReg
    · rw [h1]; simp [regsK, slotSet, hUnrankEq]
    · by_cases h2 : j = rReg
      · rw [h2]; simp [regsK, slotSet, hry, hkStar0, unaryWord_zero]
      · simp [regsK, slotSet, h1, h2]
  have hEnd : WRunV hO (wWordUnrank rReg yReg tmp flagReg) param (regsK kStar) (regsK kStar) 0 C := by
    have hWn : AllWords (regsK kStar) :=
      allWords_slotSet (allWords_slotSet hW (unaryWord_word _)) (hIterProps kStar).1
    have hM0Le : M0 ≤ (R : V) * (M0 + r + 3) := by
      have h1R : (1 : V) ≤ (R : V) := by
        have hpos : 0 < R := Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ rReg))
        exact_mod_cast hpos
      calc M0 = 1 * M0 := (one_mul M0).symm
        _ ≤ (R : V) * M0 := Arithmetic.mul_le_mul_right h1R
        _ ≤ (R : V) * (M0 + r + 3) := Arithmetic.mul_le_mul_left (le_self_add.trans le_self_add)
    refine (WRunV.whilePop_empty hO rReg _ _ param (regsK kStar) hWn
      (by simp [regsK, slotSet, hry, hkStar0, unaryWord_zero])).weaken ?_
    refine (wStep_le_wUnit ((hTotK kStar hkStarLe).trans hM0Le)).trans ?_
    dsimp only [C]
    let U := wUnit R ((R : V) * (M0 + r + 3))
    calc U ≤ 6 * U := by rw [show (6 : V) = 1 + 5 by norm_num, add_mul, one_mul]; exact le_self_add
      _ = 1 * (6 * U) := (one_mul _).symm
      _ ≤ (r + 4) * (6 * U) := Arithmetic.mul_le_mul_right (le_trans (by norm_num) le_add_self)
  have hMain := WRunV.whilePop_ind StepDef ⟪packRegs R regs, ⟪r, C⟫⟫ regsK BK hStepDef hStep hEnd
  rw [hRegs0, hRegsEnd] at hMain
  refine hMain.weaken ?_
  dsimp only [BK]
  rw [show kStar * C + C = (kStar + 1) * C by rw [add_mul, one_mul]]
  exact Arithmetic.mul_le_mul_right (add_le_add_left hkStarLe 1)

/-- Exact `WRunV` specification of `wUnarySubFlag aReg bReg tmpA tmpB flagReg resFlag` (pairwise
distinct, `aReg = unaryWord a`, `bReg = unaryWord b`, blank `tmpA, tmpB, flagReg`):
sets `resFlag = [1]` and `aReg = unaryWord (a - b)` when `b ≤ a`, or `resFlag = 0` and preserves
`aReg = unaryWord a` when `a < b`, always preserving `bReg` and clearing `tmpA, tmpB, flagReg`. -/
theorem wUnarySubFlag_runV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat}
    {aReg bReg tmpA tmpB flagReg resFlag : Fin R}
    (hab : aReg ≠ bReg) (hata : aReg ≠ tmpA) (hatb : aReg ≠ tmpB) (haf : aReg ≠ flagReg)
    (har : aReg ≠ resFlag) (hbta : bReg ≠ tmpA) (hbtb : bReg ≠ tmpB) (hbf : bReg ≠ flagReg)
    (hbr : bReg ≠ resFlag) (htab : tmpA ≠ tmpB) (htaf : tmpA ≠ flagReg) (htar : tmpA ≠ resFlag)
    (htbf : tmpB ≠ flagReg) (htbr : tmpB ≠ resFlag) (hfr : flagReg ≠ resFlag)
    (param : V) (regs : Fin R → V) (a b : V) (hW : AllWords regs)
    (ha : regs aReg = unaryWord a) (hb : regs bReg = unaryWord b)
    (hta0 : regs tmpA = 0) (htb0 : regs tmpB = 0) (hf0 : regs flagReg = 0) :
    WRunV hO (wUnarySubFlag aReg bReg tmpA tmpB flagReg resFlag) param regs
      (slotSet (slotSet regs aReg (unaryWord (by classical exact if b ≤ a then a - b else a)))
        resFlag (by classical exact if b ≤ a then unaryWord 1 else 0)) 0
      ((lh (regs resFlag) + a + b + 4) * (10 * wUnit R ((R : V) * (totLen regs + a + b + 4)))) := by
  classical
  ul_fast_pa V
  let B : V := totLen regs + a + b + 4
  let M : V := (R : V) * B
  let C : V := 10 * wUnit R M
  have hRegB : ∀ j : Fin R, lh (regs j) ≤ B :=
    totLen_slotSet_mul (le_self_add.trans (le_self_add.trans le_self_add))
  have haB : a ≤ B := (le_add_self.trans le_self_add).trans le_self_add
  have hbB : b ≤ B := le_add_self.trans le_self_add
  have h1B : (1 : V) ≤ B := le_trans (by norm_num) le_add_self
  have hR1 : (1 : V) ≤ (R : V) := by
    have hpos : 0 < R := Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ aReg))
    exact_mod_cast hpos
  have hTotLeM : totLen regs ≤ M := totLen_le_mul regs B hRegB
  let r0 := slotSet regs resFlag 0
  have hW0 : AllWords r0 := allWords_slotSet hW word_zero
  have hClearRes : WRunV hO (wClear resFlag) param regs r0 0 ((lh (regs resFlag) + 1) * C) :=
    (wClear_runV hO resFlag param regs hW).weaken (Arithmetic.mul_le_mul_left (by
      have h0 : 10 * totLen regs + 10 * (R : V) + 7 ≤ wUnit R M := by
        dsimp only [wUnit]
        exact (add_le_add_left (add_le_add_left (Arithmetic.mul_le_mul_left hTotLeM) _) 7).trans
          (add_le_add_right (by norm_num) _)
      exact h0.trans (by dsimp only [C]; rw [show (10 : V) = 1 + 9 by norm_num, add_mul, one_mul]; exact le_self_add)))
  let r1 := slotSet r0 flagReg (unaryWord 1)
  have hT0 : totLen r0 ≤ M := (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans hTotLeM
  have hPushF : WRunV hO (.push flagReg true) param r0 r1 0 (wUnit R M) := by
    have hp := (WRunV.push hO flagReg true param r0 hW0).weaken (wStep_le_wUnit hT0)
    simp only [↓reduceIte] at hp
    have hEq : slotSet r0 flagReg (r0 flagReg ⁀' 1) = r1 := by
      funext j; by_cases hj : j = flagReg
      · rw [hj]; simp [r1, r0, slotSet, hfr, hf0, unaryWord_one]
      · simp [r1, slotSet, hj]
    rwa [hEq] at hp
  let m := if b ≤ a then b else a
  have hma : m ≤ a := by dsimp only [m]; split_ifs with h; exact h; exact le_refl a
  have hmb : m ≤ b := by dsimp only [m]; split_ifs with h; exact le_refl b; exact le_of_lt (lt_of_not_ge h)
  let regsK : V → Fin R → V := fun k =>
    slotSet (slotSet (slotSet (slotSet (slotSet r0 aReg (unaryWord (a - k)))
      bReg (unaryWord (b - k))) tmpA (unaryWord k)) tmpB (unaryWord k)) flagReg (unaryWord 1)
  let BK : V → V := fun k => k * C
  let StepDef : ArithmeticSemisentence 3 :=
    “out k pV. ∃ rv0 p2 p3 aV bV c0 ak bk u1 u2 u3 u4 r1 r2 r3 r4 r5 bval,
      !pi₁Def rv0 pV ∧ !pi₂Def p2 pV ∧ !pi₁Def aV p2 ∧ !pi₂Def p3 p2 ∧ !pi₁Def bV p3 ∧ !pi₂Def c0 p3 ∧
      !subDef ak aV k ∧ !subDef bk bV k ∧ !unaryWordDef.val u1 ak ∧ !unaryWordDef.val u2 bk ∧
      !unaryWordDef.val u3 k ∧ !unaryWordDef.val u4 1 ∧
      !(vecSetDef R aReg).val r1 rv0 u1 ∧ !(vecSetDef R bReg).val r2 r1 u2 ∧
      !(vecSetDef R tmpA).val r3 r2 u3 ∧ !(vecSetDef R tmpB).val r4 r3 u3 ∧
      !(vecSetDef R flagReg).val r5 r4 u4 ∧ bval = k * c0 ∧ !pairDef out r5 bval”
  have hStepDef : ∀ k out : V, StepDef.Evalb ![out, k, ⟪packRegs R r0, ⟪a, ⟪b, C⟫⟫⟫] ↔
      out = ⟪packRegs R (regsK k), BK k⟫ := fun k out => by
    ul_evalb_simp [StepDef, vecSetDef_eval, unpackRegs_packRegs, regsK, BK]
  have hBoundK : ∀ k : V, k ≤ m → ∀ j : Fin R, lh (regsK k j) ≤ B := fun k hk j => by
    by_cases h1 : j = flagReg
    · rw [h1]; simp only [regsK, slotSet, ↓reduceIte, lh_unaryWord]; exact h1B
    · by_cases h2 : j = tmpB
      · rw [h2]; simp only [regsK, slotSet, htbf, ↓reduceIte, lh_unaryWord]; exact (hk.trans hmb).trans hbB
      · by_cases h3 : j = tmpA
        · rw [h3]; simp only [regsK, slotSet, htaf, htab, ↓reduceIte, lh_unaryWord]; exact (hk.trans hma).trans haB
        · by_cases h4 : j = bReg
          · rw [h4]; simp only [regsK, slotSet, hbf, hbtb, hbta, ↓reduceIte, lh_unaryWord]
            exact (le_trans le_self_add (by rw [sub_add_self_of_le (hk.trans hmb)])).trans hbB
          · by_cases h5 : j = aReg
            · rw [h5]; simp only [regsK, slotSet, haf, hatb, hata, hab, ↓reduceIte, lh_unaryWord]
              exact (le_trans le_self_add (by rw [sub_add_self_of_le (hk.trans hma)])).trans haB
            · by_cases h6 : j = resFlag
              · rw [h6]; simp [regsK, r0, slotSet, hfr.symm, htbr.symm, htar.symm, hbr.symm, har.symm, Arithmetic.zero_le]
              · simp [regsK, r0, slotSet, h1, h2, h3, h4, h5, h6, hRegB j]
  have hSub1 : ∀ {x k : V}, k < x → x - k = (x - (k + 1)) + 1 := fun {x k} hk => by
    have h1 := sub_add_self_of_le (le_of_lt hk)
    have h2 := sub_add_self_of_le (lt_iff_succ_le.mp hk)
    have h3 : ((x - (k + 1)) + 1) + k = x := by
      calc ((x - (k + 1)) + 1) + k = (x - (k + 1)) + (k + 1) := by ac_rfl
        _ = x := h2
    exact (add_left_inj k).mp (h1.trans h3.symm)
  have hStep : ∀ k : V, k < m →
      ∃ w' bit dB : V, AllWords (regsK k) ∧ Word w' ∧ (bit = 0 ∨ bit = 1) ∧ regsK k flagReg = w' ⁀' bit ∧
        BK k + ((10 * totLen (regsK k) + 10 * (R : V) + 6) + dB) ≤ BK (k + 1) ∧
        WRunV hO (if bit = 0 then .nop else
            .popBranch bReg (.seq (wRevMove tmpB bReg) (.seq (wClear tmpA) (.push resFlag true)))
              (.seq (.push tmpB true) (.popBranch aReg (.seq (wRevMove tmpB bReg) (wRevMove tmpA aReg))
                (.seq (.push tmpA true) (.push flagReg true)) (.seq (.push tmpA true) (.push flagReg true))))
              (.seq (.push tmpB true) (.popBranch aReg (.seq (wRevMove tmpB bReg) (wRevMove tmpA aReg))
                (.seq (.push tmpA true) (.push flagReg true)) (.seq (.push tmpA true) (.push flagReg true)))))
          param (slotSet (regsK k) flagReg w') (regsK (k + 1)) 0 dB := by
    intro k hk
    have hWk : AllWords (regsK k) := allWords_slotSet (allWords_slotSet (allWords_slotSet
      (allWords_slotSet (allWords_slotSet hW0 (unaryWord_word _)) (unaryWord_word _))
      (unaryWord_word _)) (unaryWord_word _)) (unaryWord_word _)
    have hTk : totLen (regsK k) ≤ M := totLen_le_mul _ B (hBoundK k (le_of_lt hk))
    let s0 := slotSet (regsK k) flagReg 0
    have hW0k : AllWords s0 := allWords_slotSet hWk word_zero
    have hT0k : totLen s0 ≤ M := (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans hTk
    have hbk : b - k = (b - (k + 1)) + 1 := hSub1 (lt_of_lt_of_le hk hmb)
    have hak : a - k = (a - (k + 1)) + 1 := hSub1 (lt_of_lt_of_le hk hma)
    have hs0b : s0 bReg = unaryWord (b - (k + 1)) ⁀' 1 := by
      simp [s0, regsK, slotSet, hbf, hbtb, hbta, hbk, unaryWord_succ]
    let s1 := slotSet s0 bReg (unaryWord (b - (k + 1)))
    have hW1k : AllWords s1 := allWords_slotSet hW0k (unaryWord_word _)
    have hT1k : totLen s1 ≤ M := (totLen_slotSet_le_of_le (by rw [hs0b, (unaryWord_word _).1.lh_seqCons]; exact le_self_add)).trans hT0k
    let s2 := slotSet s1 tmpB (unaryWord (k + 1))
    have hW2k : AllWords s2 := allWords_slotSet hW1k (unaryWord_word _)
    have hT2k : totLen s2 ≤ M := totLen_le_mul s2 B fun j => by
      by_cases h1 : j = tmpB
      · rw [h1]; simp only [s2, slotSet, ↓reduceIte, lh_unaryWord]; exact ((lt_iff_succ_le.mp hk).trans hmb).trans hbB
      · by_cases h2 : j = bReg
        · rw [h2]; simp only [s2, s1, slotSet, hbtb, ↓reduceIte, lh_unaryWord]
          exact (le_trans le_self_add (by rw [sub_add_self_of_le ((lt_iff_succ_le.mp hk).trans hmb)])).trans hbB
        · by_cases h3 : j = flagReg
          · rw [h3]; simp [s2, s1, s0, slotSet, htbf.symm, hbf.symm, Arithmetic.zero_le]
          · simpa [s2, s1, s0, slotSet, h1, h2, h3] using hBoundK k (le_of_lt hk) j
    have hpTB : WRunV hO (.push tmpB true) param s1 s2 0 (wUnit R M) := by
      have hp := (WRunV.push hO tmpB true param s1 hW1k).weaken (wStep_le_wUnit hT1k)
      simp only [↓reduceIte] at hp
      have hEq : slotSet s1 tmpB (s1 tmpB ⁀' 1) = s2 := by
        funext j; by_cases hj : j = tmpB
        · rw [hj]; simp [s2, s1, s0, regsK, slotSet, hbtb.symm, htbf, unaryWord_succ]
        · simp [s2, slotSet, hj]
      rwa [hEq] at hp
    have hs2a : s2 aReg = unaryWord (a - (k + 1)) ⁀' 1 := by
      simp [s2, s1, s0, regsK, slotSet, hatb, hab, haf, hata, hak, unaryWord_succ]
    let s3 := slotSet s2 aReg (unaryWord (a - (k + 1)))
    have hW3k : AllWords s3 := allWords_slotSet hW2k (unaryWord_word _)
    have hT3k : totLen s3 ≤ M := (totLen_slotSet_le_of_le (by rw [hs2a, (unaryWord_word _).1.lh_seqCons]; exact le_self_add)).trans hT2k
    let s4 := slotSet s3 tmpA (unaryWord (k + 1))
    have hW4k : AllWords s4 := allWords_slotSet hW3k (unaryWord_word _)
    have hT4k : totLen s4 ≤ M := totLen_le_mul s4 B fun j => by
      by_cases h1 : j = tmpA
      · rw [h1]; simp only [s4, slotSet, ↓reduceIte, lh_unaryWord]; exact ((lt_iff_succ_le.mp hk).trans hma).trans haB
      · by_cases h2 : j = aReg
        · rw [h2]; simp only [s4, s3, slotSet, hata, ↓reduceIte, lh_unaryWord]
          exact (le_trans le_self_add (by rw [sub_add_self_of_le ((lt_iff_succ_le.mp hk).trans hma)])).trans haB
        · by_cases h3 : j = tmpB
          · rw [h3]; simp only [s4, s3, s2, slotSet, htab.symm, hatb.symm, ↓reduceIte, lh_unaryWord]
            exact ((lt_iff_succ_le.mp hk).trans hmb).trans hbB
          · by_cases h4 : j = bReg
            · rw [h4]; simp only [s4, s3, s2, s1, slotSet, hbta, hab.symm, hbtb, ↓reduceIte, lh_unaryWord]
              exact (le_trans le_self_add (by rw [sub_add_self_of_le ((lt_iff_succ_le.mp hk).trans hmb)])).trans hbB
            · by_cases h5 : j = flagReg
              · rw [h5]; simp [s4, s3, s2, s1, s0, slotSet, htaf.symm, haf.symm, htbf.symm, hbf.symm, Arithmetic.zero_le]
              · simpa [s4, s3, s2, s1, s0, slotSet, h1, h2, h3, h4, h5] using hBoundK k (le_of_lt hk) j
    have hpTA : WRunV hO (.push tmpA true) param s3 s4 0 (wUnit R M) := by
      have hp := (WRunV.push hO tmpA true param s3 hW3k).weaken (wStep_le_wUnit hT3k)
      simp only [↓reduceIte] at hp
      have hEq : slotSet s3 tmpA (s3 tmpA ⁀' 1) = s4 := by
        funext j; by_cases hj : j = tmpA
        · rw [hj]; simp [s4, s3, s2, s1, s0, regsK, slotSet, hata.symm, htab, hbta.symm, htaf, unaryWord_succ]
        · simp [s4, slotSet, hj]
      rwa [hEq] at hp
    have hpF2 : WRunV hO (.push flagReg true) param s4 (regsK (k + 1)) 0 (wUnit R M) := by
      have hp := (WRunV.push hO flagReg true param s4 hW4k).weaken (wStep_le_wUnit hT4k)
      simp only [↓reduceIte] at hp
      have hEq : slotSet s4 flagReg (s4 flagReg ⁀' 1) = regsK (k + 1) := by
        funext j; by_cases h1 : j = flagReg
        · rw [h1]; simp [s4, s3, s2, s1, s0, regsK, slotSet, htaf.symm, haf.symm, htbf.symm, hbf.symm, unaryWord_one]
        · by_cases h2 : j = tmpB
          · rw [h2]; simp [s4, s3, s2, regsK, slotSet, htab.symm, hatb.symm, htbf]
          · by_cases h3 : j = tmpA
            · rw [h3]; simp [s4, regsK, slotSet, htab, htaf]
            · by_cases h4 : j = bReg
              · rw [h4]; simp [s4, s3, s2, s1, regsK, slotSet, hbta, hab.symm, hbtb, hbf]
              · by_cases h5 : j = aReg
                · rw [h5]; simp [s4, s3, regsK, slotSet, hata, hab, hatb, haf]
                · simp [s4, s3, s2, s1, s0, regsK, slotSet, h1, h2, h3, h4, h5]
      rwa [hEq] at hp
    refine ⟨0, 1, 5 * wUnit R M, hWk, word_zero, Or.inr rfl, by simp [regsK, slotSet, unaryWord_one], ?_, ?_⟩
    · dsimp only [BK, C]; rw [add_mul, one_mul]; apply add_le_add_right
      calc (10 * totLen (regsK k) + 10 * (R : V) + 6) + 5 * wUnit R M
          ≤ 1 * wUnit R M + 5 * wUnit R M := add_le_add_left (by rw [one_mul]; exact wStep_le_wUnit hTk) _
        _ ≤ 10 * wUnit R M := by rw [← add_mul]; exact Arithmetic.mul_le_mul_right (by norm_num)
    · simp only [Arithmetic.one_ne_zero, ↓reduceIte]
      refine (WRunV.popBranch_bit (r := bReg) hW0k (unaryWord_word (b - (k + 1))) (Or.inr rfl) hs0b
        (by
          simp only [Arithmetic.one_ne_zero, ↓reduceIte]
          exact WRunV.seq_cont hpTB (WRunV.popBranch_bit (r := aReg) hW2k (unaryWord_word (a - (k + 1)))
            (Or.inr rfl) hs2a (by simpa [Arithmetic.one_ne_zero] using WRunV.seq_cont hpTA hpF2)))).weaken ?_
      calc (10 * totLen s0 + 10 * (R : V) + 6) + (wUnit R M + ((10 * totLen s2 + 10 * (R : V) + 6) + (wUnit R M + wUnit R M)))
          ≤ wUnit R M + (wUnit R M + (wUnit R M + (wUnit R M + wUnit R M))) :=
            add_le_add (wStep_le_wUnit hT0k) (add_le_add (le_refl _) (add_le_add (wStep_le_wUnit hT2k) (le_refl _)))
        _ = 5 * wUnit R M := by rw [show (5 : V) = 1 + (1 + (1 + (1 + 1))) by norm_num, add_mul, add_mul, add_mul, add_mul, one_mul]
  have hRegs0 : regsK 0 = r1 := by
    funext j; by_cases h1 : j = flagReg
    · rw [h1]; simp [regsK, r1, slotSet]
    · by_cases h2 : j = tmpB
      · rw [h2]; simp [regsK, r1, r0, slotSet, htbf, htbr, htb0, unaryWord_zero]
      · by_cases h3 : j = tmpA
        · rw [h3]; simp [regsK, r1, r0, slotSet, htaf, htab, htar, hta0, unaryWord_zero]
        · by_cases h4 : j = bReg
          · rw [h4]; simp [regsK, r1, r0, slotSet, hbf, hbtb, hbta, hbr, hb]
          · by_cases h5 : j = aReg
            · rw [h5]; simp [regsK, r1, r0, slotSet, haf, hatb, hata, hab, har, ha]
            · simp [regsK, r1, slotSet, h1, h2, h3, h4, h5]
  let rFinal := slotSet (slotSet regs aReg (unaryWord (if b ≤ a then a - b else a)))
    resFlag (if b ≤ a then unaryWord 1 else 0)
  have hWFinal : AllWords rFinal := allWords_slotSet (allWords_slotSet hW (unaryWord_word _))
    (by split_ifs; exact unaryWord_word 1; exact word_zero)
  have hTFinal : totLen rFinal ≤ M := totLen_le_mul rFinal B fun j => by
    by_cases h1 : j = resFlag
    · rw [h1]; simp only [rFinal, slotSet, ↓reduceIte]; split_ifs
      · rw [lh_unaryWord]; exact h1B
      · simp [Arithmetic.zero_le]
    · by_cases h2 : j = aReg
      · rw [h2]; simp only [rFinal, slotSet, har, ↓reduceIte, lh_unaryWord]; split_ifs with hle
        · exact (le_trans le_self_add (by rw [sub_add_self_of_le hle])).trans haB
        · exact haB
      · simp [rFinal, slotSet, h1, h2, hRegB j]
  have hEnd : WRunV hO (.whilePop flagReg .nop <|
      .popBranch bReg (.seq (wRevMove tmpB bReg) (.seq (wClear tmpA) (.push resFlag true)))
        (.seq (.push tmpB true) (.popBranch aReg (.seq (wRevMove tmpB bReg) (wRevMove tmpA aReg))
          (.seq (.push tmpA true) (.push flagReg true)) (.seq (.push tmpA true) (.push flagReg true))))
        (.seq (.push tmpB true) (.popBranch aReg (.seq (wRevMove tmpB bReg) (wRevMove tmpA aReg))
          (.seq (.push tmpA true) (.push flagReg true)) (.seq (.push tmpA true) (.push flagReg true)))))
      param (regsK m) rFinal 0 ((m + 2) * C) := by
    have hWm : AllWords (regsK m) := allWords_slotSet (allWords_slotSet (allWords_slotSet
      (allWords_slotSet (allWords_slotSet hW0 (unaryWord_word _)) (unaryWord_word _))
      (unaryWord_word _)) (unaryWord_word _)) (unaryWord_word _)
    have hTm : totLen (regsK m) ≤ M := totLen_le_mul _ B (hBoundK m (le_refl _))
    let s0 := slotSet (regsK m) flagReg 0
    have hW0m : AllWords s0 := allWords_slotSet hWm word_zero
    have hT0m : totLen s0 ≤ M := (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans hTm
    have hBodyFin : WRunV hO
        (.popBranch bReg (.seq (wRevMove tmpB bReg) (.seq (wClear tmpA) (.push resFlag true)))
          (.seq (.push tmpB true) (.popBranch aReg (.seq (wRevMove tmpB bReg) (wRevMove tmpA aReg))
            (.seq (.push tmpA true) (.push flagReg true)) (.seq (.push tmpA true) (.push flagReg true))))
          (.seq (.push tmpB true) (.popBranch aReg (.seq (wRevMove tmpB bReg) (wRevMove tmpA aReg))
            (.seq (.push tmpA true) (.push flagReg true)) (.seq (.push tmpA true) (.push flagReg true)))))
        param s0 rFinal 0 ((m + 1) * (9 * wUnit R M)) := by
      by_cases hba : b ≤ a
      · have hmEq : m = b := by simp only [m, hba, ↓reduceIte]
        have hs0b : s0 bReg = 0 := by simp [s0, regsK, slotSet, hbf, hbtb, hbta, hmEq, Arithmetic.sub_self]
        have hs0tb : s0 tmpB = unaryWord b := by simp [s0, regsK, slotSet, htbf, hmEq]
        have hM1 := (wRevMove_runV hO hbtb.symm param s0 hW0m).weaken
          (Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left (wUnit_mono hT0m)))
        let s1 := slotSet (slotSet s0 tmpB 0) bReg (concatWord (s0 bReg) (revWord (s0 tmpB)))
        have hW1m : AllWords s1 := allWords_slotSet (allWords_slotSet hW0m word_zero) (concatWord_word _ _)
        have hT1m : totLen s1 ≤ M := totLen_le_mul s1 B fun j => by
          by_cases h1 : j = bReg
          · rw [h1]; simp only [s1, slotSet, ↓reduceIte, hs0b, hs0tb, revWord_unaryWord,
              concatWord_zero_left (unaryWord_word b), lh_unaryWord]; exact hbB
          · by_cases h2 : j = tmpB
            · rw [h2]; simp [s1, slotSet, hbtb.symm, Arithmetic.zero_le]
            · by_cases h3 : j = flagReg
              · rw [h3]; simp [s1, s0, slotSet, hbf.symm, htbf.symm, Arithmetic.zero_le]
              · simpa [s1, s0, slotSet, h1, h2, h3] using hBoundK m (le_refl _) j
        have hs1ta : s1 tmpA = unaryWord b := by simp [s1, s0, regsK, slotSet, hbta.symm, htab, htaf, hmEq]
        have hClr : WRunV hO (wClear tmpA) param s1 (slotSet s1 tmpA 0) 0 ((lh (s1 tmpA) + 1) * wUnit R M) :=
          (wClear_runV hO tmpA param s1 hW1m).weaken (Arithmetic.mul_le_mul_left (by
            dsimp only [wUnit]
            exact (add_le_add_left (add_le_add_left (Arithmetic.mul_le_mul_left hT1m) _) 7).trans
              (add_le_add_right (by norm_num) _)))
        let s2 := slotSet s1 tmpA 0
        have hW2m : AllWords s2 := allWords_slotSet hW1m word_zero
        have hT2m : totLen s2 ≤ M := (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans hT1m
        have hpRes : WRunV hO (.push resFlag true) param s2 rFinal 0 (wUnit R M) := by
          have hp := (WRunV.push hO resFlag true param s2 hW2m).weaken (wStep_le_wUnit hT2m)
          simp only [↓reduceIte] at hp
          have hEq : slotSet s2 resFlag (s2 resFlag ⁀' 1) = rFinal := by
            funext j; by_cases h1 : j = resFlag
            · rw [h1]; simp [rFinal, s2, s1, s0, regsK, r0, slotSet, hba, htar.symm, hbr.symm, htbr.symm, hfr.symm,
                har.symm, unaryWord_one]
            · by_cases h2 : j = aReg
              · rw [h2]; simp [rFinal, s2, s1, s0, regsK, slotSet, hba, har, hata, hab, hatb, haf, hmEq]
              · by_cases h3 : j = bReg
                · rw [h3]; simp [rFinal, s2, s1, slotSet, hbr, hab.symm, hbta, hs0b, hs0tb, revWord_unaryWord,
                    concatWord_zero_left (unaryWord_word b), hb]
                · by_cases h4 : j = tmpA
                  · rw [h4]; simp [rFinal, s2, slotSet, htar, hata.symm, hta0]
                  · by_cases h5 : j = tmpB
                    · rw [h5]; simp [rFinal, s2, s1, slotSet, htbr, hatb.symm, hbtb.symm, htab.symm, htb0]
                    · by_cases h6 : j = flagReg
                      · rw [h6]; simp [rFinal, s2, s1, s0, slotSet, hfr, haf.symm, hbf.symm, htaf.symm, htbf.symm, hf0]
                      · simp [rFinal, s2, s1, s0, regsK, r0, slotSet, h1, h2, h3, h4, h5, h6]
          rwa [hEq] at hp
        have hM1' : WRunV hO (wRevMove tmpB bReg) param s0 s1 0 ((m + 1) * (2 * wUnit R M)) :=
          hM1.weaken (by rw [hs0tb, lh_unaryWord, ← hmEq])
        have hClr' : WRunV hO (wClear tmpA) param s1 s2 0 ((m + 1) * wUnit R M) :=
          hClr.weaken (by rw [hs1ta, lh_unaryWord, ← hmEq])
        refine (WRunV.popBranch_empty (r := bReg) hW0m hs0b (WRunV.seq_cont hM1' (WRunV.seq_cont hClr' hpRes))).weaken ?_
        calc (10 * totLen s0 + 10 * (R : V) + 6) + ((m + 1) * (2 * wUnit R M) + ((m + 1) * wUnit R M + wUnit R M))
            = ((10 * totLen s0 + 10 * (R : V) + 6) + wUnit R M) + (m + 1) * (2 * wUnit R M + wUnit R M) := by
              rw [mul_add]; ac_rfl
          _ ≤ (wUnit R M + wUnit R M) + (m + 1) * (3 * wUnit R M) := by
              rw [show (3 : V) * wUnit R M = 2 * wUnit R M + wUnit R M by
                rw [show (3 : V) = 2 + 1 by norm_num, add_mul, one_mul]]
              exact add_le_add_left (add_le_add_left (wStep_le_wUnit hT0m) _) _
          _ = 2 * wUnit R M + (m + 1) * (3 * wUnit R M) := by rw [← two_mul]
          _ ≤ (m + 1) * (6 * wUnit R M) + (m + 1) * (3 * wUnit R M) := add_le_add_left (by
              calc 2 * wUnit R M ≤ 1 * (6 * wUnit R M) := by rw [one_mul]; exact Arithmetic.mul_le_mul_right (by norm_num)
                _ ≤ (m + 1) * (6 * wUnit R M) := Arithmetic.mul_le_mul_right le_add_self) _
          _ = (m + 1) * (9 * wUnit R M) := by rw [← mul_add, ← add_mul, show (6 : V) + 3 = 9 by norm_num]
      · have hmEq : m = a := by simp only [m, hba, ↓reduceIte]
        have habLt : a < b := lt_of_not_ge hba
        have hbk : b - a = (b - (a + 1)) + 1 := hSub1 habLt
        have hs0b : s0 bReg = unaryWord (b - (a + 1)) ⁀' 1 := by
          simp [s0, regsK, slotSet, hbf, hbtb, hbta, hmEq, hbk, unaryWord_succ]
        let s1 := slotSet s0 bReg (unaryWord (b - (a + 1)))
        have hW1m : AllWords s1 := allWords_slotSet hW0m (unaryWord_word _)
        have hT1m : totLen s1 ≤ M := (totLen_slotSet_le_of_le (by rw [hs0b, (unaryWord_word _).1.lh_seqCons]; exact le_self_add)).trans hT0m
        let s2 := slotSet s1 tmpB (unaryWord (a + 1))
        have hW2m : AllWords s2 := allWords_slotSet hW1m (unaryWord_word _)
        have hT2m : totLen s2 ≤ M := totLen_le_mul s2 B fun j => by
          by_cases h1 : j = tmpB
          · rw [h1]; simp only [s2, slotSet, ↓reduceIte, lh_unaryWord]; exact (lt_iff_succ_le.mp habLt).trans hbB
          · by_cases h2 : j = bReg
            · rw [h2]; simp only [s2, s1, slotSet, hbtb, ↓reduceIte, lh_unaryWord]
              exact (le_trans le_self_add (by rw [sub_add_self_of_le (lt_iff_succ_le.mp habLt)])).trans hbB
            · by_cases h3 : j = flagReg
              · rw [h3]; simp [s2, s1, s0, slotSet, htbf.symm, hbf.symm, Arithmetic.zero_le]
              · simpa [s2, s1, s0, slotSet, h1, h2, h3] using hBoundK m (le_refl _) j
        have hpTB : WRunV hO (.push tmpB true) param s1 s2 0 (wUnit R M) := by
          have hp := (WRunV.push hO tmpB true param s1 hW1m).weaken (wStep_le_wUnit hT1m)
          simp only [↓reduceIte] at hp
          have hEq : slotSet s1 tmpB (s1 tmpB ⁀' 1) = s2 := by
            funext j; by_cases hj : j = tmpB
            · rw [hj]; simp [s2, s1, s0, regsK, slotSet, hbtb.symm, htbf, hmEq, unaryWord_succ]
            · simp [s2, slotSet, hj]
          rwa [hEq] at hp
        have hs2a : s2 aReg = 0 := by simp [s2, s1, s0, regsK, slotSet, hatb, hab, haf, hata, hmEq, Arithmetic.sub_self]
        have hs2tb : s2 tmpB = unaryWord (a + 1) := by simp [s2, slotSet]
        have hs2b : s2 bReg = unaryWord (b - (a + 1)) := by simp [s2, s1, slotSet, hbtb]
        have hM1 := (wRevMove_runV hO hbtb.symm param s2 hW2m).weaken
          (Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left (wUnit_mono hT2m)))
        let s3 := slotSet (slotSet s2 tmpB 0) bReg (concatWord (s2 bReg) (revWord (s2 tmpB)))
        have hW3m : AllWords s3 := allWords_slotSet (allWords_slotSet hW2m word_zero) (concatWord_word _ _)
        have hs3b : s3 bReg = unaryWord b := by
          simp only [s3, slotSet, ↓reduceIte, hs2b, hs2tb, revWord_unaryWord, concatWord_unaryWord,
            sub_add_self_of_le (lt_iff_succ_le.mp habLt)]
        have hT3m : totLen s3 ≤ M := totLen_le_mul s3 B fun j => by
          by_cases h1 : j = bReg
          · rw [h1]; simp only [hs3b, lh_unaryWord]; exact hbB
          · by_cases h2 : j = tmpB
            · rw [h2]; simp [s3, slotSet, hbtb.symm, Arithmetic.zero_le]
            · by_cases h3 : j = flagReg
              · rw [h3]; simp [s3, s2, s1, s0, slotSet, hbf.symm, htbf.symm, Arithmetic.zero_le]
              · simpa [s3, s2, s1, s0, slotSet, h1, h2, h3] using hBoundK m (le_refl _) j
        have hs3ta : s3 tmpA = unaryWord a := by
          simp [s3, s2, s1, s0, regsK, slotSet, hbta.symm, htab, htaf, hmEq]
        have hs3a : s3 aReg = 0 := by simp [s3, slotSet, hab, hatb, hs2a]
        have hM2 := (wRevMove_runV hO hata.symm param s3 hW3m).weaken
          (Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left (wUnit_mono hT3m)))
        have hEndEq : slotSet (slotSet s3 tmpA 0) aReg (concatWord (s3 aReg) (revWord (s3 tmpA))) = rFinal := by
          funext j; by_cases h1 : j = aReg
          · rw [h1]; simp [rFinal, slotSet, hba, har, hs3a, hs3ta, concatWord_zero_left (unaryWord_word a)]
          · by_cases h2 : j = resFlag
            · rw [h2]; simp [rFinal, s3, s2, s1, s0, regsK, r0, slotSet, hba, htar.symm, hbr.symm, htbr.symm, hfr.symm, har.symm]
            · by_cases h3 : j = bReg
              · rw [h3]; simp [rFinal, slotSet, hab.symm, hbr, hbta, hs3b, hb]
              · by_cases h4 : j = tmpA
                · rw [h4]; simp [rFinal, slotSet, hata.symm, htar, hta0]
                · by_cases h5 : j = tmpB
                  · rw [h5]; simp [rFinal, s3, slotSet, hatb.symm, htbr, hbtb.symm, htab.symm, htb0]
                  · by_cases h6 : j = flagReg
                    · rw [h6]; simp [rFinal, s3, s2, s1, s0, slotSet, haf.symm, hfr, hbf.symm, htaf.symm, htbf.symm, hf0]
                    · simp [rFinal, s3, s2, s1, s0, regsK, r0, slotSet, h1, h2, h3, h4, h5, h6]
        have hM1' : WRunV hO (wRevMove tmpB bReg) param s2 s3 0 ((m + 1 + 1) * (2 * wUnit R M)) :=
          hM1.weaken (by rw [hs2tb, lh_unaryWord, ← hmEq])
        rw [hEndEq] at hM2
        have hM2' : WRunV hO (wRevMove tmpA aReg) param s3 rFinal 0 ((m + 1) * (2 * wUnit R M)) :=
          hM2.weaken (by rw [hs3ta, lh_unaryWord, ← hmEq])
        refine (WRunV.popBranch_bit (r := bReg) hW0m (unaryWord_word (b - (a + 1))) (Or.inr rfl) hs0b
          (by
            simp only [Arithmetic.one_ne_zero, ↓reduceIte]
            exact WRunV.seq_cont hpTB (WRunV.popBranch_empty (r := aReg) hW2m hs2a
              (WRunV.seq_cont hM1' hM2')))).weaken ?_
        calc (10 * totLen s0 + 10 * (R : V) + 6) + (wUnit R M + ((10 * totLen s2 + 10 * (R : V) + 6) +
              ((m + 1 + 1) * (2 * wUnit R M) + (m + 1) * (2 * wUnit R M))))
            ≤ 3 * wUnit R M + ((m + 1) * (2 * wUnit R M) + 2 * wUnit R M + (m + 1) * (2 * wUnit R M)) := by
              rw [show (3 : V) * wUnit R M = wUnit R M + wUnit R M + wUnit R M by
                rw [show (3 : V) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul],
                add_mul (m + 1) 1 (2 * wUnit R M), one_mul]
              calc _ = ((10 * totLen s0 + 10 * (R : V) + 6) + (10 * totLen s2 + 10 * (R : V) + 6) + wUnit R M) +
                    ((m + 1) * (2 * wUnit R M) + 2 * wUnit R M + (m + 1) * (2 * wUnit R M)) := by ac_rfl
                _ ≤ _ := add_le_add_left (add_le_add_left (add_le_add (wStep_le_wUnit hT0m) (wStep_le_wUnit hT2m)) _) _
          _ = 5 * wUnit R M + (m + 1) * (4 * wUnit R M) := by
              rw [show (4 : V) * wUnit R M = 2 * wUnit R M + 2 * wUnit R M by
                rw [show (4 : V) = 2 + 2 by norm_num, add_mul],
                show (5 : V) * wUnit R M = 3 * wUnit R M + 2 * wUnit R M by
                  rw [show (5 : V) = 3 + 2 by norm_num, add_mul], mul_add]; ac_rfl
          _ ≤ (m + 1) * (5 * wUnit R M) + (m + 1) * (4 * wUnit R M) := add_le_add_left (by
              calc 5 * wUnit R M = 1 * (5 * wUnit R M) := (one_mul _).symm
                _ ≤ (m + 1) * (5 * wUnit R M) := Arithmetic.mul_le_mul_right le_add_self) _
          _ = (m + 1) * (9 * wUnit R M) := by rw [← mul_add, ← add_mul, show (5 : V) + 4 = 9 by norm_num]
    refine (WRunV.whilePop_step_cont hWm word_zero (Or.inr rfl)
      (by simp [regsK, slotSet, unaryWord_one]) (by simpa [Arithmetic.one_ne_zero] using hBodyFin)
      ((WRunV.whilePop_empty hO flagReg _ _ param rFinal hWFinal
        (by simp [rFinal, slotSet, hfr, haf.symm, hf0])).weaken (wStep_le_wUnit hTFinal))).weaken ?_
    dsimp only [C]
    calc (10 * totLen (regsK m) + 10 * (R : V) + 6) + (m + 1) * (9 * wUnit R M) + wUnit R M
        ≤ 2 * wUnit R M + (m + 1) * (9 * wUnit R M) := by
          rw [two_mul]
          calc _ = ((10 * totLen (regsK m) + 10 * (R : V) + 6) + wUnit R M) + (m + 1) * (9 * wUnit R M) := by ac_rfl
            _ ≤ _ := add_le_add_left (add_le_add_left (wStep_le_wUnit hTm) _) _
      _ ≤ 1 * (10 * wUnit R M) + (m + 1) * (10 * wUnit R M) := add_le_add
          (by rw [one_mul]; exact Arithmetic.mul_le_mul_right (by norm_num))
          (Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_right (by norm_num)))
      _ = (m + 2) * (10 * wUnit R M) := by
          rw [← add_mul]; congr 1; rw [show (2 : V) = 1 + 1 by norm_num]; ac_rfl
  have hLoop := WRunV.whilePop_ind StepDef ⟪packRegs R r0, ⟪a, ⟪b, C⟫⟫⟫ regsK BK hStepDef hStep hEnd
  rw [hRegs0] at hLoop
  refine (WRunV.seq_cont hClearRes (WRunV.seq_cont hPushF hLoop)).weaken ?_
  dsimp only [BK]
  have hmLe : 2 * m ≤ a + b := by rw [two_mul]; exact add_le_add hma hmb
  calc (lh (regs resFlag) + 1) * C + (wUnit R M + (m * C + (m + 2) * C))
      ≤ (lh (regs resFlag) + 1) * C + (1 * C + (m * C + (m + 2) * C)) :=
        add_le_add_right (add_le_add_left (by
          dsimp only [C]; rw [one_mul, show (10 : V) = 1 + 9 by norm_num, add_mul, one_mul]; exact le_self_add) _) _
    _ = (lh (regs resFlag) + 2 * m + 4) * C := by
        simp only [← add_mul]; congr 1
        rw [two_mul, show (4 : V) = 1 + 1 + 2 by norm_num]; ac_rfl
    _ ≤ (lh (regs resFlag) + a + b + 4) * C :=
        Arithmetic.mul_le_mul_right (by
          calc lh (regs resFlag) + 2 * m + 4 ≤ lh (regs resFlag) + (a + b) + 4 :=
                add_le_add_left (add_le_add_right hmLe _) 4
            _ = lh (regs resFlag) + a + b + 4 := by ac_rfl)

/-- Exact `WRunV` specification of `wUnaryUnpair`: given `nReg = unaryWord n` and blank scratch
registers `aReg, bReg, mReg, oddReg, tmpA, tmpB, flagReg, resFlag` (all pairwise distinct), sets
`aReg = unaryWord (π₁ n)`, `bReg = unaryWord (π₂ n)`, and clears all other listed registers. -/
theorem wUnaryUnpair_runV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat}
    {nReg aReg bReg mReg oddReg tmpA tmpB flagReg resFlag : Fin R}
    (hDist : List.Nodup [nReg, aReg, bReg, mReg, oddReg, tmpA, tmpB, flagReg, resFlag])
    (param : V) (regs : Fin R → V) (n : V) (hW : AllWords regs)
    (hn : regs nReg = unaryWord n) (ha0 : regs aReg = 0) (hb0 : regs bReg = 0)
    (hm0 : regs mReg = 0) (ho0 : regs oddReg = 0) (hta0 : regs tmpA = 0)
    (htb0 : regs tmpB = 0) (hf0 : regs flagReg = 0) (hr0 : regs resFlag = 0) :
    WRunV hO (wUnaryUnpair nReg aReg bReg mReg oddReg tmpA tmpB flagReg resFlag) param regs
      (slotSet (slotSet (slotSet regs nReg 0) aReg (unaryWord (π₁ n))) bReg (unaryWord (π₂ n))) 0
      ((n + 5) * ((3 * n + 8) * (10 * wUnit R ((R : V) * ((R : V) * (totLen regs + 4 * n + 8) + 4 * n + 8))))) := by
  classical
  ul_fast_pa V
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hDist
  obtain ⟨⟨hna, hnb, hnm, hno, hnta, hntb, hnf, hnr⟩,
    ⟨hab, ham, hao, hata, hatb, haf, har⟩,
    ⟨hbm, hbo, hbta, hbtb, hbf, hbr⟩,
    ⟨hmo, hmta, hmtb, hmf, hmr⟩,
    ⟨hota, hotb, hof, hor⟩,
    ⟨htab, htaf, htar⟩, ⟨htbf, htbr⟩, hfr, _⟩ := hDist
  let a := π₁ n; let b := π₂ n
  let m := if a < b then b else a
  have hPair : (a < b ∧ n = b * b + a) ∨ (b ≤ a ∧ n = a * a + a + b) :=
    pair_graph.mp (pair_unpair n).symm
  have hmLe : m ≤ n := by
    dsimp only [m]; split_ifs; exact pi₂_le_self n; exact pi₁_le_self n
  have hmSqLe : m * m ≤ n := by
    rcases hPair with ⟨habLt, hEq⟩ | ⟨hbaLe, hEq⟩
    · simp only [m, habLt, ↓reduceIte, hEq]; exact le_self_add
    · simp only [m, not_lt_of_ge hbaLe, ↓reduceIte, hEq]; exact le_self_add.trans le_self_add
  have hRemLt : n - m * m < 2 * m + 1 := by
    rcases hPair with ⟨habLt, hEq⟩ | ⟨hbaLe, hEq⟩
    · have hmEq : m = b := by simp only [m, habLt, ↓reduceIte]
      have hSub : n - m * m = a := (add_left_inj (m * m)).mp (by
        rw [sub_add_self_of_le hmSqLe, hmEq, hEq, add_comm])
      rw [hSub, hmEq]
      exact lt_of_lt_of_le habLt (le_trans (by rw [two_mul]; exact le_self_add) le_self_add)
    · have hmEq : m = a := by simp only [m, not_lt_of_ge hbaLe, ↓reduceIte]
      have hSub : n - m * m = m + b := (add_left_inj (m * m)).mp (by
        rw [sub_add_self_of_le hmSqLe, hmEq, hEq]; ac_rfl)
      rw [hSub, two_mul]
      exact lt_of_le_of_lt (add_le_add_right (hmEq ▸ hbaLe) m) (lt_add_one _)
  have hSqStep : ∀ k : V, k * k + (2 * k + 1) = (k + 1) * (k + 1) := fun k => by
    rw [mul_add, add_mul, add_mul, mul_one, one_mul, one_mul, two_mul]; ac_rfl
  let B0 : V := totLen regs + 4 * n + 8
  let M0 : V := (R : V) * B0
  let M1 : V := (R : V) * (M0 + 4 * n + 8)
  let C : V := (3 * n + 8) * (10 * wUnit R M1)
  have hR1 : (1 : V) ≤ (R : V) := by
    have hpos : 0 < R := Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ nReg))
    exact_mod_cast hpos
  have hM0M1 : M0 ≤ M1 := by
    dsimp only [M1]
    calc M0 = 1 * M0 := (one_mul M0).symm
      _ ≤ (R : V) * M0 := Arithmetic.mul_le_mul_right hR1
      _ ≤ (R : V) * (M0 + 4 * n + 8) := Arithmetic.mul_le_mul_left (le_self_add.trans le_self_add)
  have hRegB0 : ∀ j : Fin R, lh (regs j) ≤ B0 := totLen_slotSet_mul (le_self_add.trans le_self_add)
  have h1B0 : (1 : V) ≤ B0 := le_trans (by norm_num) le_add_self
  have h2n1B0 : 2 * n + 1 ≤ B0 := by
    dsimp only [B0]
    have h24 : 2 * n ≤ 4 * n := Arithmetic.mul_le_mul_right (by norm_num)
    exact (add_le_add h24 (by norm_num : (1 : V) ≤ 8)).trans (by rw [add_assoc]; exact le_add_self)
  have hnB0 : n ≤ B0 := (le_trans (by rw [two_mul]; exact le_self_add) le_self_add).trans h2n1B0
  have hTot0 : totLen regs ≤ M0 := totLen_le_mul regs B0 hRegB0
  -- Push oddReg := [1], flagReg := [1]
  let rInit1 := slotSet regs oddReg (unaryWord 1)
  let rInit := slotSet rInit1 flagReg (unaryWord 1)
  have hWInit1 : AllWords rInit1 := allWords_slotSet hW (unaryWord_word 1)
  have hTInit1 : totLen rInit1 ≤ M0 := totLen_le_mul rInit1 B0 fun j => by
    by_cases hj : j = oddReg
    · rw [hj]; simp only [rInit1, slotSet, ↓reduceIte, lh_unaryWord]; exact h1B0
    · simp [rInit1, slotSet, hj, hRegB0 j]
  have hpOdd : WRunV hO (.push oddReg true) param regs rInit1 0 (wUnit R M1) := by
    have hp1 := (WRunV.push hO oddReg true param regs hW).weaken (wStep_le_wUnit (hTot0.trans hM0M1))
    simp only [↓reduceIte] at hp1
    have he1 : slotSet regs oddReg (regs oddReg ⁀' 1) = rInit1 := by
      funext j; by_cases hj : j = oddReg
      · rw [hj]; simp [rInit1, slotSet, ho0, unaryWord_one]
      · simp [rInit1, slotSet, hj]
    rwa [he1] at hp1
  have hpFlag : WRunV hO (.push flagReg true) param rInit1 rInit 0 (wUnit R M1) := by
    have hp2 := (WRunV.push hO flagReg true param rInit1 hWInit1).weaken (wStep_le_wUnit (hTInit1.trans hM0M1))
    simp only [↓reduceIte] at hp2
    have he2 : slotSet rInit1 flagReg (rInit1 flagReg ⁀' 1) = rInit := by
      funext j; by_cases hj : j = flagReg
      · rw [hj]; simp [rInit, rInit1, slotSet, hof.symm, hf0, unaryWord_one]
      · simp [rInit, slotSet, hj]
    rwa [he2] at hp2
  -- Loop state at iteration k ≤ m: nReg = n - k*k, mReg = k, oddReg = 2*k + 1, flagReg = 1
  let regsK : V → Fin R → V := fun k =>
    slotSet (slotSet (slotSet (slotSet regs nReg (unaryWord (n - k * k)))
      mReg (unaryWord k)) oddReg (unaryWord (2 * k + 1))) flagReg (unaryWord 1)
  let BK : V → V := fun k => k * C
  let StepDef : ArithmeticSemisentence 3 :=
    “out k pV. ∃ rv0 p2 nV c0 nk u1 u2 u3 u4 r1 r2 r3 r4 bv,
      !pi₁Def rv0 pV ∧ !pi₂Def p2 pV ∧ !pi₁Def nV p2 ∧ !pi₂Def c0 p2 ∧
      !subDef nk nV (k * k) ∧ !unaryWordDef.val u1 nk ∧ !unaryWordDef.val u2 k ∧
      !unaryWordDef.val u3 (2 * k + 1) ∧ !unaryWordDef.val u4 1 ∧
      !(vecSetDef R nReg).val r1 rv0 u1 ∧ !(vecSetDef R mReg).val r2 r1 u2 ∧
      !(vecSetDef R oddReg).val r3 r2 u3 ∧ !(vecSetDef R flagReg).val r4 r3 u4 ∧
      bv = k * c0 ∧ !pairDef out r4 bv”
  have hStepDef : ∀ k out : V, StepDef.Evalb ![out, k, ⟪packRegs R regs, ⟪n, C⟫⟫] ↔
      out = ⟪packRegs R (regsK k), BK k⟫ := fun k out => by
    ul_evalb_simp [StepDef, vecSetDef_eval, unpackRegs_packRegs, regsK, BK]
  have hBoundK : ∀ k : V, k ≤ m → ∀ j : Fin R, lh (regsK k j) ≤ B0 := fun k hk j => by
    by_cases h1 : j = flagReg
    · rw [h1]; simp only [regsK, slotSet, ↓reduceIte, lh_unaryWord]; exact h1B0
    · by_cases h2 : j = oddReg
      · rw [h2]; simp only [regsK, slotSet, hof, ↓reduceIte, lh_unaryWord]
        exact (add_le_add_left (Arithmetic.mul_le_mul_left (hk.trans hmLe)) 1).trans h2n1B0
      · by_cases h3 : j = mReg
        · rw [h3]; simp only [regsK, slotSet, hmf, hmo, ↓reduceIte, lh_unaryWord]; exact (hk.trans hmLe).trans hnB0
        · by_cases h4 : j = nReg
          · rw [h4]; simp only [regsK, slotSet, hnf, hno, hnm, ↓reduceIte, lh_unaryWord]
            have hksq : k * k ≤ n := (mul_le_mul_v hk hk).trans hmSqLe
            exact (le_trans le_self_add (by rw [sub_add_self_of_le hksq])).trans hnB0
          · simp [regsK, slotSet, h1, h2, h3, h4, hRegB0 j]
  have hStep : ∀ k : V, k < m →
      ∃ w' bit dB : V, AllWords (regsK k) ∧ Word w' ∧ (bit = 0 ∨ bit = 1) ∧ regsK k flagReg = w' ⁀' bit ∧
        BK k + ((10 * totLen (regsK k) + 10 * (R : V) + 6) + dB) ≤ BK (k + 1) ∧
        WRunV hO (if bit = 0 then .nop else
            .seq (wUnarySubFlag nReg oddReg tmpA tmpB resFlag aReg) <|
            .popBranch aReg (wClear oddReg)
              (.seq (.push mReg true) (.seq (.push oddReg true) (.seq (.push oddReg true) (.push flagReg true))))
              (.seq (.push mReg true) (.seq (.push oddReg true) (.seq (.push oddReg true) (.push flagReg true)))))
          param (slotSet (regsK k) flagReg w') (regsK (k + 1)) 0 dB := by
    intro k hk
    have hWk : AllWords (regsK k) := allWords_slotSet (allWords_slotSet (allWords_slotSet
      (allWords_slotSet hW (unaryWord_word _)) (unaryWord_word _)) (unaryWord_word _)) (unaryWord_word _)
    have hTk : totLen (regsK k) ≤ M0 := totLen_le_mul _ B0 (hBoundK k (le_of_lt hk))
    let s0 := slotSet (regsK k) flagReg 0
    have hW0k : AllWords s0 := allWords_slotSet hWk word_zero
    have hT0k : totLen s0 ≤ M0 := (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans hTk
    have hk1 : k + 1 ≤ m := lt_iff_succ_le.mp hk
    have hk1Sq : (k + 1) * (k + 1) ≤ n := (mul_le_mul_v hk1 hk1).trans hmSqLe
    have hkSq : k * k ≤ n := (mul_le_mul_v (le_of_lt hk) (le_of_lt hk)).trans hmSqLe
    have hOddLe : 2 * k + 1 ≤ n - k * k := by
      have h1 : k * k + (2 * k + 1) ≤ k * k + (n - k * k) := by
        rw [hSqStep k, add_comm (k * k), sub_add_self_of_le hkSq]; exact hk1Sq
      exact (add_le_add_iff_left (k * k)).mp h1
    have hSubStep : (n - k * k) - (2 * k + 1) = n - (k + 1) * (k + 1) := by
      apply (add_left_inj ((k + 1) * (k + 1))).mp
      rw [sub_add_self_of_le hk1Sq, ← hSqStep k]
      calc (n - k * k) - (2 * k + 1) + (k * k + (2 * k + 1))
          = ((n - k * k) - (2 * k + 1) + (2 * k + 1)) + k * k := by ac_rfl
        _ = (n - k * k) + k * k := by rw [sub_add_self_of_le hOddLe]
        _ = n := sub_add_self_of_le hkSq
    have hSubRun := wUnarySubFlag_runV hO hno hnta hntb hnr hna hota hotb hor hao.symm
      htab htar hata.symm htbr hatb.symm har.symm param s0 (n - k * k) (2 * k + 1) hW0k
      (by simp [s0, regsK, slotSet, hnf, hno, hnm]) (by simp [s0, regsK, slotSet, hof])
      (by simp [s0, regsK, slotSet, htaf, hota.symm, hmta.symm, hnta.symm, hta0])
      (by simp [s0, regsK, slotSet, htbf, hotb.symm, hmtb.symm, hntb.symm, htb0])
      (by simp [s0, regsK, slotSet, hfr.symm, hor.symm, hmr.symm, hnr.symm, hr0])
    simp only [hOddLe, ↓reduceIte, hSubStep] at hSubRun
    let s1 := slotSet (slotSet s0 nReg (unaryWord (n - (k + 1) * (k + 1)))) aReg (unaryWord 1)
    have hW1k : AllWords s1 := allWords_slotSet (allWords_slotSet hW0k (unaryWord_word _)) (unaryWord_word 1)
    have hBoundS1 : ∀ j : Fin R, lh (s1 j) ≤ B0 := fun j => by
      by_cases h1 : j = aReg
      · rw [h1]; simp only [s1, slotSet, ↓reduceIte, lh_unaryWord]; exact h1B0
      · by_cases h2 : j = nReg
        · rw [h2]; simp only [s1, slotSet, hna, ↓reduceIte, lh_unaryWord]
          exact (le_trans le_self_add (by rw [sub_add_self_of_le hk1Sq])).trans hnB0
        · by_cases h3 : j = flagReg
          · rw [h3]; simp [s1, s0, slotSet, haf.symm, hnf.symm, Arithmetic.zero_le]
          · simpa [s1, s0, slotSet, h1, h2, h3] using hBoundK k (le_of_lt hk) j
    have hT1k : totLen s1 ≤ M0 := totLen_le_mul s1 B0 hBoundS1
    let s2 := slotSet s1 aReg 0
    have hW2k : AllWords s2 := allWords_slotSet hW1k word_zero
    have hT2k : totLen s2 ≤ M0 := (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans hT1k
    let s3 := slotSet s2 mReg (unaryWord (k + 1))
    let s4 := slotSet s3 oddReg (unaryWord (2 * k + 2))
    let s5 := slotSet s4 oddReg (unaryWord (2 * (k + 1) + 1))
    have hW3k : AllWords s3 := allWords_slotSet hW2k (unaryWord_word _)
    have hW4k : AllWords s4 := allWords_slotSet hW3k (unaryWord_word _)
    have hW5k : AllWords s5 := allWords_slotSet hW4k (unaryWord_word _)
    have hBoundMid : ∀ (wM wO : V), lh wM ≤ B0 → lh wO ≤ B0 →
        totLen (slotSet (slotSet s2 mReg wM) oddReg wO) ≤ M0 := fun wM wO hwM hwO =>
      totLen_le_mul _ B0 fun j => by
        by_cases h1 : j = oddReg
        · rw [h1]; simp only [slotSet, ↓reduceIte]; exact hwO
        · by_cases h2 : j = mReg
          · rw [h2]; simp only [slotSet, hmo, ↓reduceIte]; exact hwM
          · by_cases h3 : j = aReg
            · rw [h3]; simp [s2, slotSet, hao, ham, Arithmetic.zero_le]
            · simpa [s2, slotSet, h1, h2, h3] using hBoundS1 j
    have hT3k : totLen s3 ≤ M0 := by
      have := hBoundMid (unaryWord (k + 1)) (s2 oddReg)
        (by rw [lh_unaryWord]; exact (hk1.trans hmLe).trans hnB0)
        (by simp [s2, slotSet, hao.symm]; exact hBoundS1 oddReg)
      rwa [show slotSet (slotSet s2 mReg (unaryWord (k + 1))) oddReg (s2 oddReg) = s3 by
        funext j; by_cases hj : j = oddReg <;> simp [s3, slotSet, hj, hmo.symm]] at this
    have hT4k : totLen s4 ≤ M0 := hBoundMid (unaryWord (k + 1)) (unaryWord (2 * k + 2))
      (by rw [lh_unaryWord]; exact (hk1.trans hmLe).trans hnB0)
      (by
        rw [lh_unaryWord]
        have : 2 * k + 2 ≤ 2 * (k + 1) + 1 := by rw [mul_add, mul_one]; exact le_self_add
        exact this.trans ((add_le_add_left (Arithmetic.mul_le_mul_left (hk1.trans hmLe)) 1).trans h2n1B0))
    have hT5k : totLen s5 ≤ M0 := by
      have hs5 : s5 = slotSet (slotSet s2 mReg (unaryWord (k + 1))) oddReg (unaryWord (2 * (k + 1) + 1)) := by
        funext j; by_cases hj : j = oddReg <;> simp [s5, s4, s3, slotSet, hj]
      rw [hs5]
      exact hBoundMid (unaryWord (k + 1)) (unaryWord (2 * (k + 1) + 1))
        (by rw [lh_unaryWord]; exact (hk1.trans hmLe).trans hnB0)
        (by rw [lh_unaryWord]; exact (add_le_add_left (Arithmetic.mul_le_mul_left (hk1.trans hmLe)) 1).trans h2n1B0)
    have hpM : WRunV hO (.push mReg true) param s2 s3 0 (wUnit R M1) := by
      have hp := (WRunV.push hO mReg true param s2 hW2k).weaken (wStep_le_wUnit (hT2k.trans hM0M1))
      simp only [↓reduceIte] at hp
      have he : slotSet s2 mReg (s2 mReg ⁀' 1) = s3 := by
        funext j; by_cases hj : j = mReg
        · rw [hj]; simp [s3, s2, s1, s0, regsK, slotSet, ham.symm, hnm.symm, hmf, hmo, unaryWord_succ]
        · simp [s3, slotSet, hj]
      rwa [he] at hp
    have hpO1 : WRunV hO (.push oddReg true) param s3 s4 0 (wUnit R M1) := by
      have hp := (WRunV.push hO oddReg true param s3 hW3k).weaken (wStep_le_wUnit (hT3k.trans hM0M1))
      simp only [↓reduceIte] at hp
      have he : slotSet s3 oddReg (s3 oddReg ⁀' 1) = s4 := by
        funext j; by_cases hj : j = oddReg
        · rw [hj]; simp [s4, s3, s2, s1, s0, regsK, slotSet, hmo.symm, hao.symm, hno.symm, hof,
            show 2 * k + 2 = (2 * k + 1) + 1 by rw [add_assoc, one_add_one_eq_two], unaryWord_succ]
        · simp [s4, slotSet, hj]
      rwa [he] at hp
    have hpO2 : WRunV hO (.push oddReg true) param s4 s5 0 (wUnit R M1) := by
      have hp := (WRunV.push hO oddReg true param s4 hW4k).weaken (wStep_le_wUnit (hT4k.trans hM0M1))
      simp only [↓reduceIte] at hp
      have he : slotSet s4 oddReg (s4 oddReg ⁀' 1) = s5 := by
        funext j; by_cases hj : j = oddReg
        · rw [hj]; simp [s5, s4, slotSet,
            show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by rw [mul_add, mul_one], unaryWord_succ]
        · simp [s5, slotSet, hj]
      rwa [he] at hp
    have hpF : WRunV hO (.push flagReg true) param s5 (regsK (k + 1)) 0 (wUnit R M1) := by
      have hp := (WRunV.push hO flagReg true param s5 hW5k).weaken (wStep_le_wUnit (hT5k.trans hM0M1))
      simp only [↓reduceIte] at hp
      have he : slotSet s5 flagReg (s5 flagReg ⁀' 1) = regsK (k + 1) := by
        funext j; by_cases h1 : j = flagReg
        · rw [h1]; simp [s5, s4, s3, s2, s1, s0, regsK, slotSet, hof.symm, hmf.symm, haf.symm, hnf.symm, unaryWord_one]
        · by_cases h2 : j = oddReg
          · rw [h2]; simp [s5, regsK, slotSet, hof]
          · by_cases h3 : j = mReg
            · rw [h3]; simp [s5, s4, s3, regsK, slotSet, hmo, hmf]
            · by_cases h4 : j = aReg
              · rw [h4]; simp [s5, s4, s3, s2, regsK, slotSet, hao, ham, haf, hna.symm, ha0]
              · by_cases h5 : j = nReg
                · rw [h5]; simp [s5, s4, s3, s2, s1, regsK, slotSet, hno, hnm, hna, hnf]
                · simp [s5, s4, s3, s2, s1, s0, regsK, slotSet, h1, h2, h3, h4, h5]
      rwa [he] at hp
    have hs0a : s0 aReg = 0 := by simp [s0, regsK, slotSet, haf, hao, ham, hna.symm, ha0]
    have hSubArgLe : (lh (s0 aReg) + (n - k * k) + (2 * k + 1) + 4) ≤ 3 * n + 6 := by
      rw [hs0a, show lh (0 : V) = 0 by simp, zero_add]
      have hnk : n - k * k ≤ n := le_trans le_self_add (by rw [sub_add_self_of_le hkSq])
      have h2k : 2 * k + 1 ≤ 2 * n + 1 := add_le_add_left (Arithmetic.mul_le_mul_left ((le_of_lt hk).trans hmLe)) 1
      calc (n - k * k) + (2 * k + 1) + 4 ≤ n + (2 * n + 1) + 4 := add_le_add_left (add_le_add hnk h2k) 4
        _ = 3 * n + 5 := by
            rw [show (3 : V) = 1 + 2 by norm_num, add_mul, one_mul, show (5 : V) = 1 + 4 by norm_num]; ac_rfl
        _ ≤ 3 * n + 6 := add_le_add_right (by norm_num) _
    have hSubMLe : (R : V) * (totLen s0 + (n - k * k) + (2 * k + 1) + 4) ≤ M1 := by
      apply Arithmetic.mul_le_mul_left
      have hnk : n - k * k ≤ n := le_trans le_self_add (by rw [sub_add_self_of_le hkSq])
      have h2k : 2 * k + 1 ≤ 2 * n + 1 := add_le_add_left (Arithmetic.mul_le_mul_left ((le_of_lt hk).trans hmLe)) 1
      calc totLen s0 + (n - k * k) + (2 * k + 1) + 4 ≤ M0 + n + (2 * n + 1) + 4 :=
            add_le_add_left (add_le_add (add_le_add hT0k hnk) h2k) 4
        _ ≤ M0 + 4 * n + 8 := by
            have : n + (2 * n + 1) + 4 ≤ 4 * n + 8 := by
              rw [show (4 : V) * n = n + 2 * n + n by
                rw [show (4 : V) = 1 + 2 + 1 by norm_num, add_mul, add_mul, one_mul]]
              calc n + (2 * n + 1) + 4 = (n + 2 * n) + 5 := by rw [show (5 : V) = 1 + 4 by norm_num]; ac_rfl
                _ ≤ (n + 2 * n + n) + 8 := add_le_add le_self_add (by norm_num)
            calc M0 + n + (2 * n + 1) + 4 = M0 + (n + (2 * n + 1) + 4) := by ac_rfl
              _ ≤ M0 + (4 * n + 8) := add_le_add_right this M0
              _ = M0 + 4 * n + 8 := (add_assoc _ _ _).symm
    refine ⟨0, 1, (3 * n + 7) * (10 * wUnit R M1), hWk, word_zero, Or.inr rfl,
      by simp [regsK, slotSet, unaryWord_one], ?_, ?_⟩
    · dsimp only [BK]; rw [add_mul k 1 C, one_mul]; apply add_le_add_right; dsimp only [C]
      calc (10 * totLen (regsK k) + 10 * (R : V) + 6) + (3 * n + 7) * (10 * wUnit R M1)
          ≤ 1 * (10 * wUnit R M1) + (3 * n + 7) * (10 * wUnit R M1) :=
            add_le_add_left ((wStep_le_wUnit (hTk.trans hM0M1)).trans (by
              rw [one_mul, show (10 : V) = 1 + 9 by norm_num, add_mul, one_mul]; exact le_self_add)) _
        _ = (3 * n + 8) * (10 * wUnit R M1) := by
            rw [← add_mul]; congr 1; rw [show (8 : V) = 1 + 7 by norm_num]; ac_rfl
    · simp only [Arithmetic.one_ne_zero, ↓reduceIte]
      refine (WRunV.seq_cont hSubRun (WRunV.popBranch_bit (r := aReg) hW1k word_zero (Or.inr rfl)
        (by simp [s1, slotSet, unaryWord_one])
        (by simpa [Arithmetic.one_ne_zero, s2, s1, unaryWord_one] using
          WRunV.seq_cont hpM (WRunV.seq_cont hpO1 (WRunV.seq_cont hpO2 hpF))))).weaken ?_
      calc (lh (s0 aReg) + (n - k * k) + (2 * k + 1) + 4) *
              (10 * wUnit R ((R : V) * (totLen s0 + (n - k * k) + (2 * k + 1) + 4))) +
            ((10 * totLen s1 + 10 * (R : V) + 6) + (wUnit R M1 + (wUnit R M1 + (wUnit R M1 + wUnit R M1))))
          ≤ (3 * n + 6) * (10 * wUnit R M1) + 5 * wUnit R M1 := add_le_add
              (mul_le_mul_v hSubArgLe (Arithmetic.mul_le_mul_left (wUnit_mono hSubMLe)))
              (by
                rw [show (5 : V) = 1 + (1 + (1 + (1 + 1))) by norm_num, add_mul, add_mul, add_mul, add_mul, one_mul]
                exact add_le_add (wStep_le_wUnit (hT1k.trans hM0M1)) (le_refl _))
        _ ≤ (3 * n + 6) * (10 * wUnit R M1) + 1 * (10 * wUnit R M1) := add_le_add_right (by
              rw [one_mul]; exact Arithmetic.mul_le_mul_right (by norm_num)) _
        _ = (3 * n + 7) * (10 * wUnit R M1) := by
              rw [← add_mul]; congr 1; rw [show (7 : V) = 6 + 1 by norm_num]; ac_rfl
  have hRegs0 : regsK 0 = rInit := by
    funext j; by_cases h1 : j = flagReg
    · rw [h1]; simp [regsK, rInit, slotSet]
    · by_cases h2 : j = oddReg
      · rw [h2]; simp [regsK, rInit, rInit1, slotSet, hof]
      · by_cases h3 : j = mReg
        · rw [h3]; simp [regsK, rInit, rInit1, slotSet, hmf, hmo, hm0, unaryWord_zero]
        · by_cases h4 : j = nReg
          · rw [h4]; simp [regsK, rInit, rInit1, slotSet, hnf, hno, hnm, hn]
          · simp [regsK, rInit, rInit1, slotSet, h1, h2, h3, h4]
  let rMid := slotSet (slotSet regs nReg (unaryWord (n - m * m))) mReg (unaryWord m)
  have hWMid : AllWords rMid := allWords_slotSet (allWords_slotSet hW (unaryWord_word _)) (unaryWord_word m)
  have hTMid : totLen rMid ≤ M0 := totLen_le_mul rMid B0 fun j => by
    by_cases h1 : j = mReg
    · rw [h1]; simp only [rMid, slotSet, ↓reduceIte, lh_unaryWord]; exact hmLe.trans hnB0
    · by_cases h2 : j = nReg
      · rw [h2]; simp only [rMid, slotSet, hnm, ↓reduceIte, lh_unaryWord]
        exact (le_trans le_self_add (by rw [sub_add_self_of_le hmSqLe])).trans hnB0
      · simp [rMid, slotSet, h1, h2, hRegB0 j]
  have hEnd : WRunV hO (.whilePop flagReg .nop <|
      .seq (wUnarySubFlag nReg oddReg tmpA tmpB resFlag aReg) <|
      .popBranch aReg (wClear oddReg)
        (.seq (.push mReg true) (.seq (.push oddReg true) (.seq (.push oddReg true) (.push flagReg true))))
        (.seq (.push mReg true) (.seq (.push oddReg true) (.seq (.push oddReg true) (.push flagReg true)))))
      param (regsK m) rMid 0 (2 * C) := by
    have hWm : AllWords (regsK m) := allWords_slotSet (allWords_slotSet (allWords_slotSet
      (allWords_slotSet hW (unaryWord_word _)) (unaryWord_word _)) (unaryWord_word _)) (unaryWord_word _)
    have hTm : totLen (regsK m) ≤ M0 := totLen_le_mul _ B0 (hBoundK m (le_refl _))
    let s0 := slotSet (regsK m) flagReg 0
    have hW0m : AllWords s0 := allWords_slotSet hWm word_zero
    have hT0m : totLen s0 ≤ M0 := (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans hTm
    have hSubRun := wUnarySubFlag_runV hO hno hnta hntb hnr hna hota hotb hor hao.symm
      htab htar hata.symm htbr hatb.symm har.symm param s0 (n - m * m) (2 * m + 1) hW0m
      (by simp [s0, regsK, slotSet, hnf, hno, hnm]) (by simp [s0, regsK, slotSet, hof])
      (by simp [s0, regsK, slotSet, htaf, hota.symm, hmta.symm, hnta.symm, hta0])
      (by simp [s0, regsK, slotSet, htbf, hotb.symm, hmtb.symm, hntb.symm, htb0])
      (by simp [s0, regsK, slotSet, hfr.symm, hor.symm, hmr.symm, hnr.symm, hr0])
    have hNotLe : ¬(2 * m + 1 ≤ n - m * m) := not_le_of_gt hRemLt
    simp only [hNotLe, ↓reduceIte] at hSubRun
    have hs1Eq : slotSet (slotSet s0 nReg (unaryWord (n - m * m))) aReg 0 = s0 := by
      funext j; by_cases h1 : j = aReg
      · rw [h1]; simp [s0, regsK, slotSet, haf, hao, ham, hna.symm, ha0]
      · by_cases h2 : j = nReg
        · rw [h2]; simp [s0, regsK, slotSet, hna, hnf, hno, hnm]
        · simp [slotSet, h1, h2]
    rw [hs1Eq] at hSubRun
    have hClrO := wClear_runV hO oddReg param s0 hW0m
    have hs0o : s0 oddReg = unaryWord (2 * m + 1) := by simp [s0, regsK, slotSet, hof]
    have hClrEq : slotSet s0 oddReg 0 = rMid := by
      funext j; by_cases h1 : j = oddReg
      · rw [h1]; simp [rMid, slotSet, hmo.symm, hno.symm, ho0]
      · by_cases h2 : j = flagReg
        · rw [h2]; simp [rMid, s0, slotSet, hof.symm, hmf.symm, hnf.symm, hf0]
        · by_cases h3 : j = mReg
          · rw [h3]; simp [rMid, s0, regsK, slotSet, hmo, hmf]
          · by_cases h4 : j = nReg
            · rw [h4]; simp [rMid, s0, regsK, slotSet, hno, hnf, hnm]
            · simp [rMid, s0, regsK, slotSet, h1, h2, h3, h4]
    rw [hs0o, lh_unaryWord, hClrEq] at hClrO
    refine (WRunV.whilePop_step_cont hWm word_zero (Or.inr rfl)
      (by simp [regsK, slotSet, unaryWord_one])
      (by
        simpa [Arithmetic.one_ne_zero] using
          WRunV.seq_cont hSubRun
            (WRunV.popBranch_empty (r := aReg) hW0m
              (by simp [s0, regsK, slotSet, haf, hao, ham, hna.symm, ha0]) hClrO))
      ((WRunV.whilePop_empty hO flagReg _ _ param rMid hWMid
        (by simp [rMid, slotSet, hmf.symm, hnf.symm, hf0])).weaken (wStep_le_wUnit (hTMid.trans hM0M1)))).weaken ?_
    have hs0a : s0 aReg = 0 := by simp [s0, regsK, slotSet, haf, hao, ham, hna.symm, ha0]
    have hnmLe : n - m * m ≤ n := le_trans le_self_add (by rw [sub_add_self_of_le hmSqLe])
    have h2mLe : 2 * m + 1 ≤ 2 * n + 1 := add_le_add_left (Arithmetic.mul_le_mul_left hmLe) 1
    have hSubArg : lh (s0 aReg) + (n - m * m) + (2 * m + 1) + 4 ≤ 3 * n + 5 := by
      rw [hs0a, show lh (0 : V) = 0 by simp, zero_add]
      calc (n - m * m) + (2 * m + 1) + 4 ≤ n + (2 * n + 1) + 4 := add_le_add_left (add_le_add hnmLe h2mLe) 4
        _ = 3 * n + 5 := by
            rw [show (3 : V) = 1 + 2 by norm_num, add_mul, one_mul, show (5 : V) = 1 + 4 by norm_num]; ac_rfl
    have hSubM : (R : V) * (totLen s0 + (n - m * m) + (2 * m + 1) + 4) ≤ M1 := by
      apply Arithmetic.mul_le_mul_left
      calc totLen s0 + (n - m * m) + (2 * m + 1) + 4 ≤ M0 + n + (2 * n + 1) + 4 :=
            add_le_add_left (add_le_add (add_le_add hT0m hnmLe) h2mLe) 4
        _ ≤ M0 + 4 * n + 8 := by
            have : n + (2 * n + 1) + 4 ≤ 4 * n + 8 := by
              rw [show (4 : V) * n = n + 2 * n + n by
                rw [show (4 : V) = 1 + 2 + 1 by norm_num, add_mul, add_mul, one_mul]]
              calc n + (2 * n + 1) + 4 = (n + 2 * n) + 5 := by rw [show (5 : V) = 1 + 4 by norm_num]; ac_rfl
                _ ≤ (n + 2 * n + n) + 8 := add_le_add le_self_add (by norm_num)
            calc M0 + n + (2 * n + 1) + 4 = M0 + (n + (2 * n + 1) + 4) := by ac_rfl
              _ ≤ M0 + (4 * n + 8) := add_le_add_right this M0
              _ = M0 + 4 * n + 8 := (add_assoc _ _ _).symm
    have h7 : 10 * totLen s0 + 10 * (R : V) + 7 ≤ wUnit R M1 := by
      dsimp only [wUnit]
      exact (add_le_add_left (add_le_add_left (Arithmetic.mul_le_mul_left (hT0m.trans hM0M1)) _) 7).trans
        (add_le_add_right (by norm_num) _)
    have hSubPart : (lh (s0 aReg) + (n - m * m) + (2 * m + 1) + 4) *
        (10 * wUnit R ((R : V) * (totLen s0 + (n - m * m) + (2 * m + 1) + 4))) ≤ C :=
      mul_le_mul_v (hSubArg.trans (add_le_add_right (by norm_num) _)) (Arithmetic.mul_le_mul_left (wUnit_mono hSubM))
    have hRestPart : (10 * totLen (regsK m) + 10 * (R : V) + 6) +
        ((10 * totLen s0 + 10 * (R : V) + 6) + (2 * m + 1 + 1) * (10 * totLen s0 + 10 * (R : V) + 7)) +
        wUnit R M1 ≤ C := by
      have hU : (10 * totLen (regsK m) + 10 * (R : V) + 6) +
          ((10 * totLen s0 + 10 * (R : V) + 6) + (2 * m + 1 + 1) * (10 * totLen s0 + 10 * (R : V) + 7)) +
          wUnit R M1 ≤ (2 * n + 5) * wUnit R M1 := by
        calc _ ≤ wUnit R M1 + (wUnit R M1 + (2 * n + 1 + 1) * wUnit R M1) + wUnit R M1 :=
              add_le_add_left (add_le_add (wStep_le_wUnit (hTm.trans hM0M1))
                (add_le_add (wStep_le_wUnit (hT0m.trans hM0M1)) (mul_le_mul_v (add_le_add_left h2mLe 1) h7))) _
          _ = (2 * n + 5) * wUnit R M1 := by
              rw [show (5 : V) = 1 + 1 + 1 + 1 + 1 by norm_num]
              simp only [add_mul, one_mul]; ac_rfl
      have h2n5 : 2 * n + 5 ≤ 3 * n + 8 := by
        rw [show (3 : V) = 2 + 1 by norm_num, add_mul, one_mul]
        exact add_le_add le_self_add (by norm_num)
      exact hU.trans ((Arithmetic.mul_le_mul_right h2n5).trans (Arithmetic.mul_le_mul_left (by
        rw [show (10 : V) = 1 + 9 by norm_num, add_mul, one_mul]; exact le_self_add)))
    rw [two_mul C]
    calc _ = (lh (s0 aReg) + (n - m * m) + (2 * m + 1) + 4) *
            (10 * wUnit R ((R : V) * (totLen s0 + (n - m * m) + (2 * m + 1) + 4))) +
          ((10 * totLen (regsK m) + 10 * (R : V) + 6) +
            ((10 * totLen s0 + 10 * (R : V) + 6) + (2 * m + 1 + 1) * (10 * totLen s0 + 10 * (R : V) + 7)) +
            wUnit R M1) := by ac_rfl
      _ ≤ C + C := add_le_add hSubPart hRestPart
  have hLoop := WRunV.whilePop_ind StepDef ⟪packRegs R regs, ⟪n, C⟫⟫ regsK BK hStepDef hStep hEnd
  rw [hRegs0] at hLoop
  -- Final subtraction `wUnarySubFlag nReg mReg tmpA tmpB flagReg resFlag` + `.popBranch resFlag`
  have hSub2 := wUnarySubFlag_runV hO hnm hnta hntb hnf hnr hmta hmtb hmf hmr htab htaf htar htbf htbr hfr
    param rMid (n - m * m) m hWMid (by simp [rMid, slotSet, hnm]) (by simp [rMid, slotSet])
    (by simp [rMid, slotSet, hmta.symm, hnta.symm, hta0])
    (by simp [rMid, slotSet, hmtb.symm, hntb.symm, htb0])
    (by simp [rMid, slotSet, hmf.symm, hnf.symm, hf0])
  let rFinal := slotSet (slotSet (slotSet regs nReg 0) aReg (unaryWord a)) bReg (unaryWord b)
  let rAfter := slotSet (slotSet rMid nReg (unaryWord (if m ≤ n - m * m then (n - m * m) - m else n - m * m)))
    resFlag (if m ≤ n - m * m then unaryWord 1 else 0)
  have hWAfter : AllWords rAfter := allWords_slotSet (allWords_slotSet hWMid (unaryWord_word _))
    (by split_ifs; exact unaryWord_word 1; exact word_zero)
  have hnmLe : n - m * m ≤ n := le_trans le_self_add (by rw [sub_add_self_of_le hmSqLe])
  have hTAfter : totLen rAfter ≤ M0 := totLen_le_mul rAfter B0 fun j => by
    by_cases h1 : j = resFlag
    · rw [h1]; simp only [rAfter, slotSet, ↓reduceIte]; split_ifs
      · rw [lh_unaryWord]; exact h1B0
      · simp [Arithmetic.zero_le]
    · by_cases h2 : j = nReg
      · rw [h2]; simp only [rAfter, slotSet, hnr, ↓reduceIte, lh_unaryWord]; split_ifs with hle
        · exact (le_trans le_self_add (by rw [sub_add_self_of_le hle])).trans (hnmLe.trans hnB0)
        · exact hnmLe.trans hnB0
      · by_cases h3 : j = mReg
        · rw [h3]; simp only [rAfter, rMid, slotSet, hmr, hnm.symm, ↓reduceIte, lh_unaryWord]; exact hmLe.trans hnB0
        · simp [rAfter, rMid, slotSet, h1, h2, h3, hRegB0 j]
  have hTailBranch : WRunV hO
      (.popBranch resFlag (.seq (wRevMove nReg aReg) (wRevMove mReg bReg))
        (.seq (wRevMove mReg aReg) (wRevMove nReg bReg))
        (.seq (wRevMove mReg aReg) (wRevMove nReg bReg)))
      param rAfter rFinal 0 C := by
    rcases hPair with ⟨habLt, hEq⟩ | ⟨hbaLe, hEq⟩
    · have hmEq : m = b := by simp only [m, habLt, ↓reduceIte]
      have hSubEq : n - m * m = a := (add_left_inj (m * m)).mp (by
        rw [sub_add_self_of_le hmSqLe, hmEq, hEq, add_comm])
      have hNotM : ¬(m ≤ n - m * m) := by rw [hSubEq, hmEq]; exact not_le_of_gt habLt
      have hrA_res : rAfter resFlag = 0 := by simp [rAfter, slotSet, hNotM]
      have hrA_n : rAfter nReg = unaryWord a := by
        dsimp only [rAfter]; simp only [slotSet, hnr, ↓reduceIte, hNotM]; rw [hSubEq]
      have hrA_m : rAfter mReg = unaryWord b := by simp [rAfter, rMid, slotSet, hmr, hnm.symm, hmEq]
      have hM1 := (wRevMove_runV hO hna param rAfter hWAfter).weaken
        (Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left (wUnit_mono (hTAfter.trans hM0M1))))
      let s1 := slotSet (slotSet rAfter nReg 0) aReg (concatWord (rAfter aReg) (revWord (rAfter nReg)))
      have hWs1 : AllWords s1 := allWords_slotSet (allWords_slotSet hWAfter word_zero) (concatWord_word _ _)
      have hs1a : s1 aReg = unaryWord a := by
        have hra : rAfter aReg = 0 := by simp [rAfter, rMid, slotSet, har, hna.symm, ham, ha0]
        simp [s1, slotSet, hra, hrA_n, concatWord_zero_left (unaryWord_word a)]
      have hs1m : s1 mReg = unaryWord b := by simp [s1, slotSet, ham.symm, hnm.symm, hrA_m]
      have hs1b : s1 bReg = 0 := by simp [s1, rAfter, rMid, slotSet, hab.symm, hnb.symm, hbr, hbm, hb0]
      have hTs1 : totLen s1 ≤ M0 := totLen_le_mul s1 B0 fun j => by
        by_cases h1 : j = aReg
        · rw [h1, hs1a, lh_unaryWord]; exact (pi₁_le_self n).trans hnB0
        · by_cases h2 : j = nReg
          · rw [h2]; simp [s1, slotSet, hna, Arithmetic.zero_le]
          · by_cases h3 : j = mReg
            · rw [h3, hs1m, lh_unaryWord]; exact (pi₂_le_self n).trans hnB0
            · by_cases h4 : j = resFlag
              · rw [h4]; simp [s1, slotSet, har.symm, hnr.symm, hrA_res, Arithmetic.zero_le]
              · simp [s1, rAfter, rMid, slotSet, h1, h2, h3, h4, hRegB0 j]
      have hM2 := (wRevMove_runV hO hbm.symm param s1 hWs1).weaken
        (Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left (wUnit_mono (hTs1.trans hM0M1))))
      have hEqFin : slotSet (slotSet s1 mReg 0) bReg (concatWord (s1 bReg) (revWord (s1 mReg))) = rFinal := by
        funext j; by_cases h1 : j = bReg
        · rw [h1]; simp [rFinal, slotSet, hs1b, hs1m, concatWord_zero_left (unaryWord_word b)]
        · by_cases h2 : j = aReg
          · rw [h2]; simp [rFinal, slotSet, hab, ham, hs1a]
          · by_cases h3 : j = nReg
            · rw [h3]; simp [rFinal, s1, slotSet, hnb, hna, hnm]
            · by_cases h4 : j = mReg
              · rw [h4]; simp [rFinal, slotSet, hbm.symm, ham.symm, hnm.symm, hm0]
              · by_cases h5 : j = resFlag
                · rw [h5]; simp [rFinal, s1, slotSet, hbr.symm, har.symm, hnr.symm, hmr.symm, hrA_res, hr0]
                · simp [rFinal, s1, rAfter, rMid, slotSet, h1, h2, h3, h4, h5]
      have hM1' : WRunV hO (wRevMove nReg aReg) param rAfter s1 0 ((a + 1) * (2 * wUnit R M1)) :=
        hM1.weaken (by rw [hrA_n, lh_unaryWord])
      rw [hEqFin] at hM2
      have hM2' : WRunV hO (wRevMove mReg bReg) param s1 rFinal 0 ((b + 1) * (2 * wUnit R M1)) :=
        hM2.weaken (by rw [hs1m, lh_unaryWord])
      refine (WRunV.popBranch_empty (r := resFlag) hWAfter hrA_res (WRunV.seq_cont hM1' hM2')).weaken ?_
      dsimp only [C]
      have haLe : a ≤ n := pi₁_le_self n
      have hbLe : b ≤ n := pi₂_le_self n
      calc (10 * totLen rAfter + 10 * (R : V) + 6) + ((a + 1) * (2 * wUnit R M1) + (b + 1) * (2 * wUnit R M1))
          ≤ wUnit R M1 + (2 * n + 2) * (2 * wUnit R M1) := add_le_add (wStep_le_wUnit (hTAfter.trans hM0M1)) (by
            rw [← add_mul]; refine Arithmetic.mul_le_mul_right ?_
            rw [two_mul, show (2 : V) = 1 + 1 by norm_num]
            calc a + 1 + (b + 1) = (a + b) + (1 + 1) := by ac_rfl
              _ ≤ (n + n) + (1 + 1) := add_le_add_left (add_le_add haLe hbLe) _)
        _ ≤ (3 * n + 8) * (10 * wUnit R M1) := by
            have h1 : wUnit R M1 + (2 * n + 2) * (2 * wUnit R M1) = (4 * n + 5) * wUnit R M1 := by
              rw [add_mul, mul_right_comm 2 n (2 * wUnit R M1), ← mul_assoc 2 2,
                show (2 : V) * 2 = 4 by norm_num, mul_right_comm 4 (wUnit R M1) n,
                show (5 : V) = 1 + 4 by norm_num, add_mul, add_mul, one_mul]; ac_rfl
            rw [h1, ← mul_assoc]
            refine Arithmetic.mul_le_mul_right ?_
            rw [add_mul, mul_right_comm 3 n 10]
            exact add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num)
    · have hmEq : m = a := by simp only [m, not_lt_of_ge hbaLe, ↓reduceIte]
      have hSubEq : n - m * m = m + b := (add_left_inj (m * m)).mp (by
        rw [sub_add_self_of_le hmSqLe, hmEq, hEq]; ac_rfl)
      have hMLe : m ≤ n - m * m := by rw [hSubEq]; exact le_self_add
      have hSub2Eq : (n - m * m) - m = b := (add_left_inj m).mp (by
        rw [sub_add_self_of_le hMLe, hSubEq, add_comm])
      have hrA_res : rAfter resFlag = 0 ⁀' 1 := by simp [rAfter, slotSet, hMLe, unaryWord_one]
      let s0 := slotSet rAfter resFlag 0
      have hW0a : AllWords s0 := allWords_slotSet hWAfter word_zero
      have hT0a : totLen s0 ≤ M0 := (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans hTAfter
      have hs0m : s0 mReg = unaryWord a := by simp [s0, rAfter, rMid, slotSet, hmr, hnm.symm, hmEq]
      have hs0n : s0 nReg = unaryWord b := by simp [s0, rAfter, slotSet, hnr, hMLe, hSub2Eq]
      have hM1 := (wRevMove_runV hO ham.symm param s0 hW0a).weaken
        (Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left (wUnit_mono (hT0a.trans hM0M1))))
      let s1 := slotSet (slotSet s0 mReg 0) aReg (concatWord (s0 aReg) (revWord (s0 mReg)))
      have hWs1 : AllWords s1 := allWords_slotSet (allWords_slotSet hW0a word_zero) (concatWord_word _ _)
      have hs1a : s1 aReg = unaryWord a := by
        have hsa : s0 aReg = 0 := by simp [s0, rAfter, rMid, slotSet, har, hna.symm, ham, ha0]
        simp [s1, slotSet, hsa, hs0m, concatWord_zero_left (unaryWord_word a)]
      have hs1n : s1 nReg = unaryWord b := by simp [s1, slotSet, hna, hnm, hs0n]
      have hs1b : s1 bReg = 0 := by simp [s1, s0, rAfter, rMid, slotSet, hab.symm, hbm, hbr, hnb.symm, hb0]
      have hTs1 : totLen s1 ≤ M0 := totLen_le_mul s1 B0 fun j => by
        by_cases h1 : j = aReg
        · rw [h1, hs1a, lh_unaryWord]; exact (pi₁_le_self n).trans hnB0
        · by_cases h2 : j = mReg
          · rw [h2]; simp [s1, slotSet, ham.symm, Arithmetic.zero_le]
          · by_cases h3 : j = nReg
            · rw [h3, hs1n, lh_unaryWord]; exact (pi₂_le_self n).trans hnB0
            · by_cases h4 : j = resFlag
              · rw [h4]; simp [s1, s0, slotSet, har.symm, hmr.symm, Arithmetic.zero_le]
              · simp [s1, s0, rAfter, rMid, slotSet, h1, h2, h3, h4, hRegB0 j]
      have hM2 := (wRevMove_runV hO hnb param s1 hWs1).weaken
        (Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left (wUnit_mono (hTs1.trans hM0M1))))
      have hEqFin : slotSet (slotSet s1 nReg 0) bReg (concatWord (s1 bReg) (revWord (s1 nReg))) = rFinal := by
        funext j; by_cases h1 : j = bReg
        · rw [h1]; simp [rFinal, slotSet, hs1b, hs1n, concatWord_zero_left (unaryWord_word b)]
        · by_cases h2 : j = aReg
          · rw [h2]; simp [rFinal, slotSet, hab, hna.symm, hs1a]
          · by_cases h3 : j = nReg
            · rw [h3]; simp [rFinal, slotSet, hnb, hna]
            · by_cases h4 : j = mReg
              · rw [h4]; simp [rFinal, s1, slotSet, hbm.symm, ham.symm, hnm.symm, hm0]
              · by_cases h5 : j = resFlag
                · rw [h5]; simp [rFinal, s1, s0, slotSet, hbr.symm, har.symm, hnr.symm, hmr.symm, hr0]
                · simp [rFinal, s1, s0, rAfter, rMid, slotSet, h1, h2, h3, h4, h5]
      have hM1' : WRunV hO (wRevMove mReg aReg) param s0 s1 0 ((a + 1) * (2 * wUnit R M1)) :=
        hM1.weaken (by rw [hs0m, lh_unaryWord])
      rw [hEqFin] at hM2
      have hM2' : WRunV hO (wRevMove nReg bReg) param s1 rFinal 0 ((b + 1) * (2 * wUnit R M1)) :=
        hM2.weaken (by rw [hs1n, lh_unaryWord])
      refine (WRunV.popBranch_bit (r := resFlag) hWAfter word_zero (Or.inr rfl) hrA_res
        (by simpa [Arithmetic.one_ne_zero] using WRunV.seq_cont hM1' hM2')).weaken ?_
      dsimp only [C]
      have haLe : a ≤ n := pi₁_le_self n
      have hbLe : b ≤ n := pi₂_le_self n
      calc (10 * totLen rAfter + 10 * (R : V) + 6) + ((a + 1) * (2 * wUnit R M1) + (b + 1) * (2 * wUnit R M1))
          ≤ wUnit R M1 + (2 * n + 2) * (2 * wUnit R M1) := add_le_add (wStep_le_wUnit (hTAfter.trans hM0M1)) (by
            rw [← add_mul]; refine Arithmetic.mul_le_mul_right ?_
            rw [two_mul, show (2 : V) = 1 + 1 by norm_num]
            calc a + 1 + (b + 1) = (a + b) + (1 + 1) := by ac_rfl
              _ ≤ (n + n) + (1 + 1) := add_le_add_left (add_le_add haLe hbLe) _)
        _ ≤ (3 * n + 8) * (10 * wUnit R M1) := by
            have h1 : wUnit R M1 + (2 * n + 2) * (2 * wUnit R M1) = (4 * n + 5) * wUnit R M1 := by
              rw [add_mul, mul_right_comm 2 n (2 * wUnit R M1), ← mul_assoc 2 2,
                show (2 : V) * 2 = 4 by norm_num, mul_right_comm 4 (wUnit R M1) n,
                show (5 : V) = 1 + 4 by norm_num, add_mul, add_mul, one_mul]; ac_rfl
            rw [h1, ← mul_assoc]
            refine Arithmetic.mul_le_mul_right ?_
            rw [add_mul, mul_right_comm 3 n 10]
            exact add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num)
  have hSub2W : WRunV hO (wUnarySubFlag nReg mReg tmpA tmpB flagReg resFlag) param rMid rAfter 0 C := by
    refine hSub2.weaken ?_
    have hrMidRes : rMid resFlag = 0 := by simp [rMid, slotSet, hmr.symm, hnr.symm, hr0]
    have hArg : lh (rMid resFlag) + (n - m * m) + m + 4 ≤ 3 * n + 8 := by
      rw [hrMidRes, show lh (0 : V) = 0 by simp, zero_add]
      calc (n - m * m) + m + 4 ≤ n + n + 4 := add_le_add_left (add_le_add hnmLe hmLe) 4
        _ ≤ 3 * n + 8 := by
            rw [show (3 : V) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
            exact add_le_add le_self_add (by norm_num)
    have hM : (R : V) * (totLen rMid + (n - m * m) + m + 4) ≤ M1 := by
      apply Arithmetic.mul_le_mul_left
      calc totLen rMid + (n - m * m) + m + 4 ≤ M0 + n + n + 4 :=
            add_le_add_left (add_le_add (add_le_add hTMid hnmLe) hmLe) 4
        _ ≤ M0 + 4 * n + 8 := by
            have : n + n + 4 ≤ 4 * n + 8 := by
              rw [show (4 : V) = 1 + 1 + 2 by norm_num, add_mul, add_mul, one_mul]
              exact add_le_add le_self_add (by norm_num)
            calc M0 + n + n + 4 = M0 + (n + n + 4) := by ac_rfl
              _ ≤ M0 + (4 * n + 8) := add_le_add_right this M0
              _ = M0 + 4 * n + 8 := (add_assoc _ _ _).symm
    exact mul_le_mul_v hArg (Arithmetic.mul_le_mul_left (wUnit_mono hM))
  have hAll := WRunV.seq_cont hpOdd (WRunV.seq_cont hpFlag (WRunV.seq_cont hLoop (WRunV.seq_cont hSub2W hTailBranch)))
  refine hAll.weaken ?_
  dsimp only [BK]
  have hInitC : wUnit R M1 + wUnit R M1 ≤ 1 * C := by
    rw [one_mul, ← two_mul]; dsimp only [C]
    calc 2 * wUnit R M1 ≤ 10 * wUnit R M1 := Arithmetic.mul_le_mul_right (by norm_num)
      _ = 1 * (10 * wUnit R M1) := (one_mul _).symm
      _ ≤ (3 * n + 8) * (10 * wUnit R M1) := Arithmetic.mul_le_mul_right (le_trans (by norm_num) le_add_self)
  calc wUnit R M1 + (wUnit R M1 + ((m * C + 2 * C) + (C + C)))
      = (wUnit R M1 + wUnit R M1) + ((m * C + 2 * C) + (C + C)) := by ac_rfl
    _ ≤ 1 * C + ((m * C + 2 * C) + (C + C)) := add_le_add_left hInitC _
    _ = (m + 5) * C := by
        rw [show (5 : V) = 1 + 2 + 1 + 1 by norm_num]
        simp only [add_mul, one_mul]; ac_rfl
    _ ≤ (n + 5) * C := Arithmetic.mul_le_mul_right (add_le_add_left hmLe 5)

end Section2BLibProofs

end PNP.PhysicalTMWordLib
