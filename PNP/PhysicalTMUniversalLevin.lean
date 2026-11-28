/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PhysicalTMUniversalSim

/-!
# Physical Two-Tape `OracleTapeMachine` Universal Levin Search in `Peano`

This module builds the explicit physical two-tape `OracleTapeMachine` universal Levin search
program `uTMTFNPCode vCode : Nat` on top of the 30-register physical universal simulator in
`PNP.PhysicalTMUniversalSim`, and proves its soundness, witness completeness, and polynomial-time
universality inside every model `V` of `Peano` arithmetic relative to any `𝚺ᴬ₁`-defined
functional oracle `OVal`.

## Architecture

1. **Two-Sided Levin Search Program (`wTryVerify`, `wLevinSideA`, `wLevinSideB`, `uTMTFNPProg`):**
   - At outer stage `s`, Side A simulates every candidate program `cand ≤ s` on input `x` for `s`
     steps via `wSimTM rX`, extracts `y = readWorkWord cfg` whenever `obs = 2`, builds
     `pairWordHFS x y`, and runs `vCode` for `s` steps via `wTryVerify vCode`.
   - Side B unpairs `s` via `wUnaryUnpair`, unranks `y = wordUnrankHFS (π₁ s)` via `wWordUnrank`,
     and verifies `pairWordHFS x y` with `vCode` for `s` steps, guaranteeing termination whenever
     any valid witness exists.
2. **Stage Execution & Lower-Bounded Outer Loop Reachability (`wLevinStage_runV`, `WReachGe`):**
   - Every non-accepting stage `s` advances `(stageBodyRegs x s) ↦ (stageRegs x (s + 1))` in at
     least `1` and at most `(s + 10)^2 * wSimStepB Z_stage` physical transitions.
   - Because every `WState` carries a blank work-tape head symbol (`wH = 0`), `observeOracle`
     vanishes at every stage boundary; combining this with `evalWordCodeV_mono` yields soundness.
3. **Exported Universality Theorems (`uTMTFNP_soundV`, `uTMTFNP_halts_of_witnessV`,
   `uTMTFNP_halts_of_solverV`):**
   - `uTMTFNP_soundV`: any halting output `y` of `uTMTFNPCode vCode` is a normalized binary word
     accepted by `vCode` on `pairWordHFS x y`.
   - `uTMTFNP_halts_of_witnessV`: existence of any verified witness implies halting with a verified
     witness.
   - `uTMTFNP_halts_of_solverV`: existence of any two-tape solver `e0` halting on `x` in `t0`
     steps with a witness verified by `vCode` in `tV` steps implies `uTMTFNPCode vCode` halts with
     a verified witness in at most `uTMTFNPConst vCode * (e0 + t0 + tV + lh x + 2) ^ uTMTFNPExp`
     physical transitions.

**Scope boundary:** All theorems are verified inside Lean 4 using only the standard axioms
`[propext, Quot.sound, Classical.choice]`, operating strictly on physical two-tape
`OracleTapeMachine` semantics (`evalWordCodeV`, `evalOracle`, `execOracle`).
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PhysicalTMUniversalLevin

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.OracleTapeMachine PNP.HFSWordTable PNP.WordNormalization
open PNP.ArithmeticCoding PNP.ArithmeticMachine PNP.ArithmeticInput
open PNP.ArithmeticEvaluator PNP.ArithmeticPowerLaws PNP.ArithmeticOracleCore
open PNP.ArithmeticCircuitClosure hiding revWord
open PNP.ArithmeticOracleSchedule PNP.BitLengthTFNPBridge
open PNP.TFNPUniversalQ4 (pa_ind_param)
open PNP.PhysicalTMPrimitives PNP.PhysicalTMWordVM PNP.PhysicalTMWordLib
open PNP.PhysicalTMTwoBitTape PNP.PhysicalTMUniversalSim

local notation "Seq" => FFL.FirstOrder.Arithmetic.Seq
local notation "wlen" => WordNormalization.length

local macro "ul_fast_pa" v:term : tactic => `(tactic| (
  have : ($v)↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := PNP.TFNPUniversalQ4.FastORing.instISigma1OfPeano;
  have : ($v)↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := PNP.TFNPUniversalQ4.FastORing.instPAminusOfPeano;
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
      ul_fin_succ_17,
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
      ul_cons_app_10, ul_cons_app_11, ul_cons_app_12, ul_cons_app_13,
      ul_cons_app_14, ul_cons_app_15, ul_cons_app_16, ul_cons_app_17, ul_cons_app_18,
      Tarski.Structure.Mul.mul, Tarski.Structure.LE.le,
      Tarski.Structure.eq_iff_eq, Tarski.Structure.lt_iff_lt,
      ORingStructure.zero_eq_zero, ORingStructure.one_eq_one, numeral_two_eq_two,
      numeral_three_eq_three, numeral_eq_natCast, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one,
      pi₁_pair, pi₂_pair, ↓existsAndEq, exists_and_left, exists_eq_left, exists_eq_right,
      exists_eq_right_right, exists_eq_left', exists_eq_right', forall_eq, forall_eq',
      true_and, and_true, ne_eq] $[$loc]?)

/-! ## Section 1: Two-Sided Universal Levin Search Program (`uTMTFNPProg`, `uTMTFNPCode`) -/

/-- Branch on whether `rObs = unaryWord 2` (for `obs < 3`), consuming `rObs` to `0` on all paths. -/
def wCheckObsEq2 (onAccept onReject : WProg RUni) : WProg RUni :=
  .popBranch rObs onReject
    (.popBranch rObs onReject onAccept onAccept)
    (.popBranch rObs onReject onAccept onAccept)

/-- Copy the accepted witness from `rCandY` into output register `rX` (`0`) and halt accepting. -/
def wAcceptFromCandY : WProg RUni :=
  .seq (wClear rX) (.seq (wCopy rCandY rX rS0) .haltAccept)

/-- Run verifier `vCode` on `rPair` for `rStage` simulated steps; if `obs = 2`, halt accepting
with `rX := rCandY`, otherwise clear simulator state, `rPair`, and `rCandY` and continue. -/
def wTryVerify (vCode : Nat) : WProg RUni :=
  .seq (wPushUnaryNat rESim vCode) <|
  .seq (wCopy rStage rSteps rS0) <|
  .seq (wSimTM rPair) <|
  wCheckObsEq2 wAcceptFromCandY (.seq wClearSim (.seq (wClear rPair) (wClear rCandY)))

/-- One Side A candidate iteration: simulate `rCand` on `rX` for `rStage` steps; if `obs = 2`,
extract `y = readWorkWord` into `rCandY`, form `rPair = pairWordHFS x y`, and verify via
`wTryVerify vCode`; if not accepted, increment `rCand` and continue. -/
def wLevinCandStep (vCode : Nat) : WProg RUni :=
  .seq (wCopy rCand rESim rS0) <|
  .seq (wCopy rStage rSteps rS0) <|
  .seq (wSimTM rX) <|
  wCheckObsEq2
    (.seq (wExtractFromEnc2 rWR rCandY) <|
     .seq wClearSim <|
     .seq (wMakePairWord rX rCandY rPair rS0) <|
     .seq (wTryVerify vCode) (.push rCand true))
    (.seq wClearSim (.push rCand true))

/-- Side A of outer stage `s`: test every candidate program `cand = 0..s` on `rX` for `s` steps. -/
def wLevinSideA (vCode : Nat) : WProg RUni :=
  .seq (.seq (wCopy rStage rCandRem rS0) (.push rCandRem true)) <|
  .seq (.whilePop rCandRem (wLevinCandStep vCode) (wLevinCandStep vCode))
    (wClear rCand)

/-- Side B of outer stage `s`: unpair `s`, unrank `y = wordUnrankHFS (π₁ s)`, form
`pairWordHFS x y`, and verify with `vCode` for `s` steps. -/
def wLevinSideB (vCode : Nat) : WProg RUni :=
  .seq (wCopy rStage rS0 rS1) <|
  .seq (wUnaryUnpair rS0 rCand rS1 rS2 rS3 rS4 rS5 rS6 rS7) <|
  .seq (wClear rS1) <|
  .seq (wWordUnrank rCand rCandY rS0 rS1) <|
  .seq (wMakePairWord rX rCandY rPair rS0) <|
  wTryVerify vCode

/-- Full outer stage body: run Side A, then Side B, and if neither accepts, advance `rStage`
and push `rLoop := [1]` to continue the outer loop. -/
def wLevinStage (vCode : Nat) : WProg RUni :=
  .seq (wLevinSideA vCode) <|
  .seq (wLevinSideB vCode) <|
  .seq (.push rStage true) (.push rLoop true)

/-- Physical 30-register `WordVM` universal Levin search program for verifier code `vCode`. -/
def uTMTFNPProg (vCode : Nat) : WProg RUni :=
  .seq (.push rLoop true) (.whilePop rLoop (wLevinStage vCode) (wLevinStage vCode))

/-- Compiled physical two-tape `OracleTapeMachine` code for universal Levin search on `vCode`. -/
def uTMTFNPCode (vCode : Nat) : Nat :=
  compileWProgCode (uTMTFNPProg vCode)

/-- Uniform polynomial exponent for the physical two-tape universal Levin search overhead. -/
def uTMTFNPExp : Nat := 10

/-- Uniform polynomial constant for `uTMTFNPCode vCode` depending only on `vCode`. -/
def uTMTFNPConst (vCode : Nat) : Nat :=
  10 ^ 40 * (vCode + 20) ^ 10

/-! ## Section 2: Stage Execution Semantics & Lower-Bounded Outer Loop Reachability -/

section Section2LevinProofs
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]

/-- Predicate asserting Side A candidate `cand` produces a witness verified by `vCode` at stage `s`. -/
def CandAccepts {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (vCode : Nat) (x s cand : V) : Prop :=
  evalOracle OVal hO 0 cand x s = 2 ∧
  evalOracle OVal hO 0 (vCode : V)
    (pairWordHFS x (readWorkWord (π₁ (execOracle OVal hO 0 cand x s)))) s = 2

/-- Predicate asserting Side B unranked witness `wordUnrankHFS (π₁ s)` is verified by `vCode` at stage `s`. -/
def SideBAccepts {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (vCode : Nat) (x s : V) : Prop :=
  evalOracle OVal hO 0 (vCode : V) (pairWordHFS x (wordUnrankHFS (π₁ s))) s = 2

/-- Predicate asserting outer stage `s` accepts (either via some Side A `cand ≤ s` or Side B). -/
def StageAccepts {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (vCode : Nat) (x s : V) : Prop :=
  (∃ cand ≤ s, CandAccepts hO vCode x s cand) ∨ SideBAccepts hO vCode x s

/-- Register state at the top of outer loop stage `s` (`rX = x`, `rStage = unaryWord s`, `rLoop = [1]`). -/
noncomputable def stageRegs (x s : V) : Fin RUni → V :=
  slotSet (slotSet (initRegs RUni x) rStage (unaryWord s)) rLoop (unaryWord 1)

/-- Register state right after `.whilePop rLoop` pops `rLoop` at entry to stage `s`. -/
noncomputable def stageBodyRegs (x s : V) : Fin RUni → V :=
  slotSet (initRegs RUni x) rStage (unaryWord s)

/-- Scale envelope `stageScale vCode x s = 20 * (s + vCode + lh x + 20)` for stage `s`. -/
noncomputable def stageScale (vCode : Nat) (x s : V) : V :=
  20 * (s + (vCode : V) + lh x + 20)

private theorem linear_wSimUnit_le_step {a b Z : V} (ha : a ≤ 100) (hb : b ≤ 1000) :
    (a * Z + b) * wSimUnit Z ≤ wSimStepB Z := by
  ul_fast_pa V
  dsimp only [wSimStepB]
  refine Arithmetic.mul_le_mul_right ?_
  calc a * Z + b ≤ 100 * Z + 1000 := add_le_add (Arithmetic.mul_le_mul_right ha) hb
    _ = 10 * (10 * Z + 100) := by rw [mul_add, ← mul_assoc]; norm_num
    _ ≤ (10 * Z + 100) * (10 * Z + 100) := Arithmetic.mul_le_mul_right (le_trans (by norm_num) le_add_self)

private theorem levin_z_le_500Z (Z : V) : Z ≤ 500 * Z + 2000 := by
  ul_fast_pa V
  have h1 : Z ≤ 500 * Z := by rw [show (500 : V) = 1 + 499 by norm_num, add_mul, one_mul]; exact le_self_add
  exact h1.trans le_self_add

private theorem levin_step_le_unit {M Z : V} (hM : M ≤ 500 * Z + 2000) :
    10 * M + 10 * (RUni : V) + 6 ≤ wSimUnit Z := by
  ul_fast_pa V
  refine le_trans ?_ (wUnit_le_wSimUnit (le_refl _))
  dsimp only [wUnit]
  exact (add_le_add_left (add_le_add_left (Arithmetic.mul_le_mul_left hM) _) 6).trans
    (add_le_add_right (by norm_num) _)

private theorem levin_clear_sim {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (r : Fin RUni) (st : Fin RUni → V)
    (Z : V) (hW : AllWords st) (hT : totLen st ≤ Z) :
    WRunV hO (wClear r) 0 st (slotSet st r 0) 0 ((Z + 1) * wSimUnit Z) := by
  ul_fast_pa V
  refine (wClear_runV hO r 0 st hW).weaken (mul_le_mul_v
    (add_le_add_left ((lh_slot_le_totLen st r).trans hT) 1) ?_)
  calc 10 * totLen st + 10 * (RUni : V) + 7 ≤ wUnit RUni (500 * Z + 2000) := by
        dsimp only [wUnit]
        exact (add_le_add_left (add_le_add_left (Arithmetic.mul_le_mul_left (hT.trans (levin_z_le_500Z Z))) _) 7).trans
          (add_le_add_right (by norm_num) _)
    _ ≤ wSimUnit Z := wUnit_le_wSimUnit (le_refl _)

private theorem wCheckObsEq2_runV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (onAcc onRej : WProg RUni)
    (param : V) (regs regs' : Fin RUni → V) (obs Z B : V) (exIdx : Fin 3)
    (hW : AllWords regs) (hObs : regs rObs = unaryWord obs) (hObs3 : obs < 3)
    (hTotZ : totLen regs ≤ Z)
    (hRun : WRunV hO (if obs = 2 then onAcc else onRej) param (slotSet regs rObs 0) regs' exIdx B) :
    WRunV hO (wCheckObsEq2 onAcc onRej) param regs regs' exIdx (2 * wSimUnit Z + B) := by
  ul_fast_pa V
  have h10 : (1 : V) ≠ 0 := Arithmetic.one_ne_zero
  have h20 : (2 : V) ≠ 0 := by norm_num
  have h21 : (2 : V) ≠ 1 := by norm_num
  have hStep0 : 10 * totLen regs + 10 * (RUni : V) + 6 ≤ wSimUnit Z :=
    (wStep_le_wUnit hTotZ).trans (wUnit_le_wSimUnit (levin_z_le_500Z Z))
  have hCases : obs = 0 ∨ obs = 1 ∨ obs = 2 := by
    rcases zero_or_succ obs with rfl | ⟨a1, rfl⟩
    · exact Or.inl rfl
    · rcases zero_or_succ a1 with rfl | ⟨a2, rfl⟩
      · exact Or.inr (Or.inl (by simp))
      · rcases zero_or_succ a2 with rfl | ⟨a3, rfl⟩
        · exact Or.inr (Or.inr (by rw [zero_add, one_add_one_eq_two]))
        · exfalso; refine not_le_of_gt hObs3 ?_
          rw [show (3 : V) = 0 + 1 + 1 + 1 by norm_num]
          exact add_le_add_left (add_le_add_left (add_le_add_left (Arithmetic.zero_le a3) 1) 1) 1
  rcases hCases with rfl | rfl | rfl
  · simp only [h20.symm, ↓reduceIte] at hRun
    have hEq0 : slotSet regs rObs 0 = regs := by
      funext j; by_cases hj : j = rObs
      · rw [hj]; simp [slotSet, hObs]
      · simp [slotSet, hj]
    rw [hEq0] at hRun
    refine (WRunV.popBranch_empty (r := rObs) hW (by simp [hObs]) hRun).weaken ?_
    rw [two_mul]; exact add_le_add_left (hStep0.trans le_self_add) B
  · simp only [h21.symm, ↓reduceIte] at hRun
    let s1 := slotSet regs rObs 0
    have hW1 : AllWords s1 := allWords_slotSet hW word_zero
    have hT1 : totLen s1 ≤ Z := (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans hTotZ
    have hStep1 : 10 * totLen s1 + 10 * (RUni : V) + 6 ≤ wSimUnit Z :=
      (wStep_le_wUnit hT1).trans (wUnit_le_wSimUnit (levin_z_le_500Z Z))
    refine (WRunV.popBranch_bit (r := rObs) hW word_zero (Or.inr rfl) (by simp [hObs, unaryWord_one])
      (by simp only [h10, ↓reduceIte]; exact WRunV.popBranch_empty (r := rObs) hW1 (by simp [s1, slotSet]) hRun)).weaken ?_
    calc (10 * totLen regs + 10 * (RUni : V) + 6) + ((10 * totLen s1 + 10 * (RUni : V) + 6) + B)
        ≤ wSimUnit Z + (wSimUnit Z + B) := add_le_add hStep0 (add_le_add_left hStep1 B)
      _ = 2 * wSimUnit Z + B := by rw [two_mul]; ac_rfl
  · simp only [↓reduceIte] at hRun
    have hObsBit : regs rObs = unaryWord 1 ⁀' 1 := by
      rw [hObs, show (2 : V) = 1 + 1 by norm_num, unaryWord_succ]
    let s1 := slotSet regs rObs (unaryWord 1)
    have hW1 : AllWords s1 := allWords_slotSet hW (unaryWord_word 1)
    have hT1 : totLen s1 ≤ Z := (totLen_slotSet_le_of_le (by
      rw [hObsBit, (unaryWord_word (1 : V)).1.lh_seqCons]; exact le_self_add)).trans hTotZ
    have hStep1 : 10 * totLen s1 + 10 * (RUni : V) + 6 ≤ wSimUnit Z :=
      (wStep_le_wUnit hT1).trans (wUnit_le_wSimUnit (levin_z_le_500Z Z))
    have hPop2 : slotSet s1 rObs 0 = slotSet regs rObs 0 := by
      funext j; by_cases hj : j = rObs <;> simp [s1, slotSet, hj]
    have hRun2 : WRunV hO onAcc param (slotSet s1 rObs 0) regs' exIdx B := by rwa [hPop2]
    refine (WRunV.popBranch_bit (r := rObs) hW (unaryWord_word 1) (Or.inr rfl) hObsBit
      (by
        simp only [h10, ↓reduceIte]
        exact WRunV.popBranch_bit (r := rObs) hW1 word_zero (Or.inr rfl)
          (by simp [s1, slotSet, unaryWord_one])
          (by simp only [h10, ↓reduceIte]; exact hRun2))).weaken ?_
    calc (10 * totLen regs + 10 * (RUni : V) + 6) + ((10 * totLen s1 + 10 * (RUni : V) + 6) + B)
        ≤ wSimUnit Z + (wSimUnit Z + B) := add_le_add hStep0 (add_le_add_left hStep1 B)
      _ = 2 * wSimUnit Z + B := by rw [two_mul]; ac_rfl

/-- Exact `WRunV` specification of `wTryVerify vCode`. -/
theorem wTryVerify_runV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (vCode : Nat)
    (regs : Fin RUni → V) (x y s Z : V) (hW : AllWords regs)
    (_hx : regs rX = x) (hs : regs rStage = unaryWord s)
    (hy : regs rCandY = y) (hp : regs rPair = pairWordHFS x y)
    (hBlank : ∀ j : Fin RUni, 6 ≤ j.val → regs j = 0)
    (hTotZ : totLen regs + 5 * (vCode : V) + 5 * s + 3 * lh (pairWordHFS x y) + 20 ≤ Z) :
    (evalOracle OVal hO 0 (vCode : V) (pairWordHFS x y) s = 2 →
      ∃ regs' : Fin RUni → V, AllWords regs' ∧ regs' rX = y ∧
        WRunV hO (wTryVerify vCode) 0 regs regs' 1 ((s + 6) * wSimStepB Z)) ∧
    (evalOracle OVal hO 0 (vCode : V) (pairWordHFS x y) s ≠ 2 →
      WRunV hO (wTryVerify vCode) 0 regs (slotSet (slotSet regs rPair 0) rCandY 0) 0
        ((s + 6) * wSimStepB Z)) := by
  ul_fast_pa V
  have hTotLe : totLen regs ≤ Z :=
    (le_self_add.trans (le_self_add.trans (le_self_add.trans (le_self_add)))).trans hTotZ
  have hvZ : (vCode : V) ≤ Z := by
    have : (vCode : V) ≤ 5 * (vCode : V) := by rw [show (5 : V) = 1 + 4 by norm_num, add_mul, one_mul]; exact le_self_add
    exact ((this.trans le_add_self).trans (le_self_add.trans (le_self_add.trans le_self_add))).trans hTotZ
  have hsZ : s ≤ Z := by
    have : s ≤ 5 * s := by rw [show (5 : V) = 1 + 4 by norm_num, add_mul, one_mul]; exact le_self_add
    exact ((this.trans le_add_self).trans (le_self_add.trans le_self_add)).trans hTotZ
  have hUnitLeStep : wSimUnit Z ≤ wSimStepB Z := by
    dsimp only [wSimStepB]
    calc wSimUnit Z = 1 * wSimUnit Z := (one_mul _).symm
      _ ≤ (10 * Z + 100) * (10 * Z + 100) * wSimUnit Z := Arithmetic.mul_le_mul_right
          (le_trans (by norm_num) (mul_le_mul_v (le_add_self (a := 100)) (le_add_self (a := 100))))
  -- Step 1: push vCode into rESim
  have hP1 := (wPushUnaryNat_runV hO rESim vCode 0 regs hW).weaken (b2 := (Z + 1) * wSimUnit Z) (by
    refine mul_le_mul_v (add_le_add_left hvZ 1) (wUnit_le_wSimUnit ?_)
    calc totLen regs + (vCode : V) ≤ Z + Z := add_le_add hTotLe hvZ
      _ = 2 * Z := (two_mul Z).symm
      _ ≤ 500 * Z + 2000 := (Arithmetic.mul_le_mul_right (by norm_num)).trans le_self_add)
  let s1 := slotSet regs rESim (unaryWord (vCode : V))
  have hP1' : WRunV hO (wPushUnaryNat rESim vCode) 0 regs s1 0 ((Z + 1) * wSimUnit Z) := by
    simpa [s1, hBlank rESim (by decide), concatWord_zero_left (unaryWord_word _)] using hP1
  have hW1 : AllWords s1 := allWords_slotSet hW (unaryWord_word _)
  have hT1 : totLen s1 ≤ totLen regs + (vCode : V) := by
    have := totLen_slotSet_le_add regs rESim (unaryWord (vCode : V)); rwa [lh_unaryWord] at this
  -- Step 2: copy rStage -> rSteps
  have hC1 := (wCopy_runV hO (src := rStage) (dst := rSteps) (tmp := rS0)
    (by decide) (by decide) (by decide) 0 s1 hW1
    (by simp [s1, slotSet, hBlank rS0 (by decide)])).weaken (b2 := (Z + 2) * (5 * wSimUnit Z)) (by
      simp only [s1, slotSet, show rSteps ≠ rESim by decide, show rStage ≠ rESim by decide, ↓reduceIte,
        hBlank rSteps (by decide), show lh (0 : V) = 0 by simp, zero_add, hs, lh_unaryWord]
      refine mul_le_mul_v (add_le_add_left hsZ 2) (Arithmetic.mul_le_mul_left (wUnit_le_wSimUnit ?_))
      have hT1Z : totLen s1 ≤ 2 * Z := by rw [two_mul]; exact hT1.trans (add_le_add hTotLe hvZ)
      calc 2 * totLen s1 ≤ 2 * (2 * Z) := Arithmetic.mul_le_mul_left hT1Z
        _ = 4 * Z := by rw [← mul_assoc]; norm_num
        _ ≤ 500 * Z + 2000 := (Arithmetic.mul_le_mul_right (by norm_num)).trans le_self_add)
  let s2 := slotSet s1 rSteps (unaryWord s)
  have hS1Stage : s1 rStage = unaryWord s := by
    simp only [s1, slotSet, show rStage ≠ rESim by decide, ↓reduceIte, hs]
  have hC1' : WRunV hO (wCopy rStage rSteps rS0) 0 s1 s2 0 ((Z + 2) * (5 * wSimUnit Z)) := by
    simpa only [s2, hS1Stage] using hC1
  have hW2 : AllWords s2 := allWords_slotSet hW1 (unaryWord_word _)
  have hT2 : totLen s2 ≤ totLen regs + (vCode : V) + s := by
    have := totLen_slotSet_le_add s1 rSteps (unaryWord s); rw [lh_unaryWord] at this
    exact this.trans (add_le_add_left hT1 _)
  -- Step 3: wSimTM rPair
  have hSim := wSimTM_runV hO (Or.inr rfl) 0 s2 (vCode : V) s Z hW2
    (by simp [s2, s1, slotSet]) (by simp [s2, slotSet])
    (fun j hj => by
      have hne1 : j ≠ rSteps := by
        rcases hj with rfl | hj
        · decide
        · intro h; subst h; simp [rSteps] at hj
      have hne2 : j ≠ rESim := by
        rcases hj with rfl | hj
        · decide
        · intro h; subst h; simp [rESim] at hj
      have hj6 : 6 ≤ j.val := by
        rcases hj with rfl | hj
        · decide
        · omega
      simp [s2, s1, slotSet, hne1, hne2, hBlank j hj6])
    (by
      have hpEq : s2 rPair = pairWordHFS x y := by simp [s2, s1, slotSet, hp]
      rw [hpEq]
      calc totLen s2 + 3 * (vCode : V) + 3 * s + 2 * lh (pairWordHFS x y) + 10
          ≤ (totLen regs + (vCode : V) + s) + 3 * (vCode : V) + 3 * s + 2 * lh (pairWordHFS x y) + 10 :=
            add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left hT2 _) _) _) 10
        _ = totLen regs + 4 * (vCode : V) + 4 * s + 2 * lh (pairWordHFS x y) + 10 := by
            rw [show (4 : V) = 1 + 3 by norm_num]; simp only [add_mul, one_mul]; ac_rfl
        _ ≤ totLen regs + 5 * (vCode : V) + 5 * s + 3 * lh (pairWordHFS x y) + 20 :=
            add_le_add (add_le_add (add_le_add (add_le_add_right
              (Arithmetic.mul_le_mul_right (by norm_num)) _) (Arithmetic.mul_le_mul_right (by norm_num)))
              (Arithmetic.mul_le_mul_right (by norm_num))) (by norm_num)
        _ ≤ Z := hTotZ)
  let cfgEnd := π₁ (execOracle OVal hO 0 (vCode : V) (pairWordHFS x y) s)
  let obs := evalOracle OVal hO 0 (vCode : V) (pairWordHFS x y) s
  have hp2 : s2 rPair = pairWordHFS x y := by simp [s2, s1, slotSet, hp]
  simp only [hp2] at hSim
  let s3 := slotSet (setSimCfg (slotSet (slotSet s2 rELen (unaryWord (len (vCode : V)))) rSteps 0) cfgEnd)
    rObs (unaryWord obs)
  have hW3 : AllWords s3 := allWords_slotSet (allWords_setSimCfg (allWords_slotSet
    (allWords_slotSet hW2 (unaryWord_word _)) word_zero) cfgEnd) (unaryWord_word _)
  have hT3 : totLen s3 ≤ Z := by
    have hv := execOracle_valid hO 0 (vCode : V) (pairWordHFS_word x y) s
    have hBase : totLen (slotSet (slotSet s2 rELen (unaryWord (len (vCode : V)))) rSteps 0) ≤
        totLen regs + 2 * (vCode : V) + s := by
      have a1 : totLen (slotSet (slotSet s2 rELen (unaryWord (len (vCode : V)))) rSteps 0) ≤
          totLen (slotSet s2 rELen (unaryWord (len (vCode : V)))) :=
        totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])
      have a2 := totLen_slotSet_le_add s2 rELen (unaryWord (len (vCode : V)))
      rw [lh_unaryWord] at a2
      calc _ ≤ (totLen regs + (vCode : V) + s) + (vCode : V) :=
            a1.trans (a2.trans (add_le_add hT2 (PhysicalTMTwoBitTape.len_le_self _)))
        _ = totLen regs + 2 * (vCode : V) + s := by rw [two_mul]; ac_rfl
    have hSet := totLen_setSimCfg_le (regs := slotSet (slotSet s2 rELen (unaryWord (len (vCode : V)))) rSteps 0) hv
    have hO := totLen_slotSet_le_add
      (setSimCfg (slotSet (slotSet s2 rELen (unaryWord (len (vCode : V)))) rSteps 0) cfgEnd)
      rObs (unaryWord obs)
    rw [lh_unaryWord] at hO
    have hObsLe : obs ≤ 2 := by
      rcases observeOracle_range (vCode : V) cfgEnd with h | h | h
      · unfold obs evalOracle; rw [h]; exact Arithmetic.zero_le 2
      · unfold obs evalOracle; rw [h]; norm_num
      · unfold obs evalOracle; rw [h]
    calc totLen s3 ≤ (totLen regs + 2 * (vCode : V) + s) + (vCode : V) + 2 * (lh (pairWordHFS x y) + s) + 4 + 2 :=
          hO.trans (add_le_add (hSet.trans (add_le_add_left (add_le_add_left (add_le_add_left hBase _) _) 4)) hObsLe)
      _ = totLen regs + 3 * (vCode : V) + 3 * s + 2 * lh (pairWordHFS x y) + 6 := by
          rw [mul_add, show (3 : V) = 2 + 1 by norm_num, show (6 : V) = 4 + 2 by norm_num]
          simp only [add_mul, one_mul]; ac_rfl
      _ ≤ totLen regs + 5 * (vCode : V) + 5 * s + 3 * lh (pairWordHFS x y) + 20 :=
          add_le_add (add_le_add (add_le_add (add_le_add_right
            (Arithmetic.mul_le_mul_right (by norm_num)) _) (Arithmetic.mul_le_mul_right (by norm_num)))
            (Arithmetic.mul_le_mul_right (by norm_num))) (by norm_num)
      _ ≤ Z := hTotZ
  have hPreLe : (Z + 1) * wSimUnit Z + ((Z + 2) * (5 * wSimUnit Z) + (2 * wSimUnit Z + (30 * Z + 50) * wSimUnit Z)) ≤
      wSimStepB Z := by
    dsimp only [wSimStepB]
    have hEq : (Z + 1) * wSimUnit Z + ((Z + 2) * (5 * wSimUnit Z) + (2 * wSimUnit Z + (30 * Z + 50) * wSimUnit Z)) =
        (36 * Z + 63) * wSimUnit Z := by
      rw [← mul_assoc (Z + 2) 5, ← add_mul, ← add_mul, ← add_mul]
      congr 1; rw [add_mul Z 2, mul_comm Z 5, show (2 : V) * 5 = 10 by norm_num]
      calc Z + 1 + (5 * Z + 10 + (2 + (30 * Z + 50)))
          = (1 + 5 + 30) * Z + (1 + 10 + 2 + 50) := by simp only [add_mul, one_mul]; ac_rfl
        _ = 36 * Z + 63 := by norm_num
    rw [hEq]; refine Arithmetic.mul_le_mul_right ?_
    calc 36 * Z + 63 ≤ 4 * (10 * Z + 100) := by
          rw [mul_add, ← mul_assoc]; norm_num
          exact add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num)
      _ ≤ (10 * Z + 100) * (10 * Z + 100) := Arithmetic.mul_le_mul_right (le_trans (by norm_num) le_add_self)
  constructor
  · intro hAcc
    let s4 := slotSet s3 rObs 0
    have hW4 : AllWords s4 := allWords_slotSet hW3 word_zero
    have hT4 : totLen s4 ≤ Z := (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans hT3
    have hClrX := (wClear_runV hO rX 0 s4 hW4).weaken (b2 := (Z + 1) * wSimUnit Z) (by
      refine mul_le_mul_v (add_le_add_left ((lh_slot_le_totLen s4 rX).trans hT4) 1) ?_
      calc 10 * totLen s4 + 10 * (RUni : V) + 7 ≤ wUnit RUni Z := by
            dsimp only [wUnit]
            exact (add_le_add_left (add_le_add_left (Arithmetic.mul_le_mul_left hT4) _) 7).trans
              (add_le_add_right (by norm_num) _)
        _ ≤ wSimUnit Z := wUnit_le_wSimUnit (levin_z_le_500Z Z))
    let s5 := slotSet s4 rX 0
    have hW5 : AllWords s5 := allWords_slotSet hW4 word_zero
    have hT5 : totLen s5 ≤ Z := (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans hT4
    have hs5Y : s5 rCandY = y := by simp [s5, s4, s3, setSimCfg, s2, s1, slotSet, hy]
    have hCpyY := (wCopy_runV hO (src := rCandY) (dst := rX) (tmp := rS0)
      (by decide) (by decide) (by decide) 0 s5 hW5
      (by simp [s5, s4, s3, setSimCfg, s2, s1, slotSet, hBlank rS0 (by decide)])).weaken
        (b2 := (Z + 2) * (5 * wSimUnit Z)) (by
      have hs5X : s5 rX = 0 := by simp [s5, slotSet]
      rw [hs5X, show lh (0 : V) = 0 by simp, zero_add]
      refine mul_le_mul_v (add_le_add_left ((lh_slot_le_totLen s5 rCandY).trans hT5) 2)
        (Arithmetic.mul_le_mul_left (wUnit_le_wSimUnit ?_))
      calc 2 * totLen s5 ≤ 2 * Z := Arithmetic.mul_le_mul_left hT5
        _ ≤ 500 * Z + 2000 := (Arithmetic.mul_le_mul_right (by norm_num)).trans le_self_add)
    let s6 := slotSet s5 rX y
    have hCpyY' : WRunV hO (wCopy rCandY rX rS0) 0 s5 s6 0 ((Z + 2) * (5 * wSimUnit Z)) := by
      simpa [s6, hs5Y] using hCpyY
    have hAccRun : WRunV hO wAcceptFromCandY 0 s4 s6 1 ((30 * Z + 50) * wSimUnit Z) := by
      refine (WRunV.seq_cont hClrX (WRunV.seq_cont hCpyY' (WRunV.haltAccept hO 0 s6))).weaken ?_
      calc (Z + 1) * wSimUnit Z + ((Z + 2) * (5 * wSimUnit Z) + 1)
          ≤ (Z + 1) * wSimUnit Z + ((Z + 2) * (5 * wSimUnit Z) + 1 * wSimUnit Z) := by
            rw [one_mul]; exact add_le_add_right (add_le_add_right (one_le_wSimUnit Z) _) _
        _ = (6 * Z + 12) * wSimUnit Z := by
            rw [← mul_assoc (Z + 2) 5, ← add_mul, ← add_mul]
            congr 1; rw [add_mul Z 2, mul_comm Z 5, show (2 : V) * 5 = 10 by norm_num]
            calc Z + 1 + (5 * Z + 10 + 1) = (1 + 5) * Z + (1 + 10 + 1) := by simp only [add_mul, one_mul]; ac_rfl
              _ = 6 * Z + 12 := by norm_num
        _ ≤ (30 * Z + 50) * wSimUnit Z := Arithmetic.mul_le_mul_right
            (add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num))
    have hChk := wCheckObsEq2_runV hO wAcceptFromCandY (.seq wClearSim (.seq (wClear rPair) (wClear rCandY)))
      0 s3 s6 obs Z ((30 * Z + 50) * wSimUnit Z) 1
      hW3 (by simp [s3, slotSet]) (observeOracle_lt_three _ _) hT3 (by simp only [obs, hAcc, ↓reduceIte]; exact hAccRun)
    refine ⟨s6, allWords_slotSet hW5 (by rw [← hy]; exact hW rCandY), by simp [s6, slotSet], ?_⟩
    refine (WRunV.seq_cont hP1' (WRunV.seq_cont hC1' (WRunV.seq_cont hSim hChk))).weaken ?_
    calc (Z + 1) * wSimUnit Z + ((Z + 2) * (5 * wSimUnit Z) +
          ((s + 4) * wSimStepB Z + (2 * wSimUnit Z + (30 * Z + 50) * wSimUnit Z)))
        = (s + 4) * wSimStepB Z + ((Z + 1) * wSimUnit Z +
          ((Z + 2) * (5 * wSimUnit Z) + (2 * wSimUnit Z + (30 * Z + 50) * wSimUnit Z))) := by ac_rfl
      _ ≤ (s + 4) * wSimStepB Z + wSimStepB Z := add_le_add_right hPreLe _
      _ = (s + 5) * wSimStepB Z := by
          rw [show (5 : V) = 4 + 1 by norm_num, ← add_assoc, add_mul (s + 4) 1, one_mul]
      _ ≤ (s + 6) * wSimStepB Z := Arithmetic.mul_le_mul_right (add_le_add_right (by norm_num) _)
  · intro hRej
    let s4 := slotSet s3 rObs 0
    have hW4 : AllWords s4 := allWords_slotSet hW3 word_zero
    have hT4 : totLen s4 ≤ Z := (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans hT3
    have hCS := wClearSim_runV hO 0 s4 Z hW4 hT4
    have hS5Eq : clearSimRegs s4 = regs := by
      funext j; rcases j with ⟨i, hi⟩
      by_cases h6 : 6 ≤ i
      · by_cases h19 : i ≤ 19
        · simp [clearSimRegs, h6, h19, hBlank ⟨i, hi⟩ h6]
        · have h20 : 20 ≤ i := by omega
          simp [clearSimRegs, h19, s4, s3, setSimCfg, s2, s1, slotSet,
            show (⟨i, hi⟩ : Fin RUni) ≠ rObs by intro h; cases h; omega,
            show (⟨i, hi⟩ : Fin RUni) ≠ rQR by intro h; cases h; omega,
            show (⟨i, hi⟩ : Fin RUni) ≠ rQH by intro h; cases h; omega,
            show (⟨i, hi⟩ : Fin RUni) ≠ rQL by intro h; cases h; omega,
            show (⟨i, hi⟩ : Fin RUni) ≠ rWR by intro h; cases h; omega,
            show (⟨i, hi⟩ : Fin RUni) ≠ rWH by intro h; cases h; omega,
            show (⟨i, hi⟩ : Fin RUni) ≠ rWL by intro h; cases h; omega,
            show (⟨i, hi⟩ : Fin RUni) ≠ rQSim by intro h; cases h; omega,
            show (⟨i, hi⟩ : Fin RUni) ≠ rSteps by intro h; cases h; omega,
            show (⟨i, hi⟩ : Fin RUni) ≠ rELen by intro h; cases h; omega,
            show (⟨i, hi⟩ : Fin RUni) ≠ rESim by intro h; cases h; omega]
      · simp [clearSimRegs, h6, s4, s3, setSimCfg, s2, s1, slotSet,
          show (⟨i, hi⟩ : Fin RUni) ≠ rObs by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rQR by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rQH by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rQL by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rWR by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rWH by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rWL by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rQSim by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rSteps by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rELen by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rESim by intro h; cases h; omega]
    rw [hS5Eq] at hCS
    have hClrP := (wClear_runV hO rPair 0 regs hW).weaken (b2 := (Z + 1) * wSimUnit Z) (by
      refine mul_le_mul_v (add_le_add_left ((lh_slot_le_totLen regs rPair).trans hTotLe) 1) ?_
      calc 10 * totLen regs + 10 * (RUni : V) + 7 ≤ wUnit RUni Z := by
            dsimp only [wUnit]
            exact (add_le_add_left (add_le_add_left (Arithmetic.mul_le_mul_left hTotLe) _) 7).trans
              (add_le_add_right (by norm_num) _)
        _ ≤ wSimUnit Z := wUnit_le_wSimUnit (levin_z_le_500Z Z))
    let s6 := slotSet regs rPair 0
    have hW6 : AllWords s6 := allWords_slotSet hW word_zero
    have hT6 : totLen s6 ≤ Z := (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans hTotLe
    have hClrY := (wClear_runV hO rCandY 0 s6 hW6).weaken (b2 := (Z + 1) * wSimUnit Z) (by
      refine mul_le_mul_v (add_le_add_left ((lh_slot_le_totLen s6 rCandY).trans hT6) 1) ?_
      calc 10 * totLen s6 + 10 * (RUni : V) + 7 ≤ wUnit RUni Z := by
            dsimp only [wUnit]
            exact (add_le_add_left (add_le_add_left (Arithmetic.mul_le_mul_left hT6) _) 7).trans
              (add_le_add_right (by norm_num) _)
        _ ≤ wSimUnit Z := wUnit_le_wSimUnit (levin_z_le_500Z Z))
    have hRejRun : WRunV hO (.seq wClearSim (.seq (wClear rPair) (wClear rCandY)))
        0 s4 (slotSet s6 rCandY 0) 0 ((30 * Z + 50) * wSimUnit Z) := by
      refine (WRunV.seq_cont hCS (WRunV.seq_cont hClrP hClrY)).weaken ?_
      calc (14 * Z + 14) * wSimUnit Z + ((Z + 1) * wSimUnit Z + (Z + 1) * wSimUnit Z)
          = (16 * Z + 16) * wSimUnit Z := by
            rw [show (16 : V) = 14 + 1 + 1 by norm_num]; simp only [add_mul, one_mul]; ac_rfl
        _ ≤ (30 * Z + 50) * wSimUnit Z := Arithmetic.mul_le_mul_right
            (add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num))
    have hChk := wCheckObsEq2_runV hO wAcceptFromCandY (.seq wClearSim (.seq (wClear rPair) (wClear rCandY)))
      0 s3 (slotSet s6 rCandY 0) obs Z ((30 * Z + 50) * wSimUnit Z) 0
      hW3 (by simp [s3, slotSet]) (observeOracle_lt_three _ _) hT3 (by simp only [obs, hRej, ↓reduceIte]; exact hRejRun)
    refine (WRunV.seq_cont hP1' (WRunV.seq_cont hC1' (WRunV.seq_cont hSim hChk))).weaken ?_
    calc (Z + 1) * wSimUnit Z + ((Z + 2) * (5 * wSimUnit Z) +
          ((s + 4) * wSimStepB Z + (2 * wSimUnit Z + (30 * Z + 50) * wSimUnit Z)))
        = (s + 4) * wSimStepB Z + ((Z + 1) * wSimUnit Z +
          ((Z + 2) * (5 * wSimUnit Z) + (2 * wSimUnit Z + (30 * Z + 50) * wSimUnit Z))) := by ac_rfl
      _ ≤ (s + 4) * wSimStepB Z + wSimStepB Z := add_le_add_right hPreLe _
      _ = (s + 5) * wSimStepB Z := by
          rw [show (5 : V) = 4 + 1 by norm_num, ← add_assoc, add_mul (s + 4) 1, one_mul]
      _ ≤ (s + 6) * wSimStepB Z := Arithmetic.mul_le_mul_right (add_le_add_right (by norm_num) _)

private theorem pa_least_le (φ : ArithmeticSemisentence 2) (p : V) (P : V → Prop)
    (hφ : ∀ k, φ.Evalb ![k, p] ↔ P k) {n : V} (hn : P n) :
    ∃ k ≤ n, P k ∧ ∀ j < k, ¬P j := by
  ul_fast_pa V
  let ψ : ArithmeticSemisentence 2 :=
    “k p. (∃ j ≤ k, !φ j p) → ∃ m ≤ k, !φ m p ∧ ∀ j < m, ¬!φ j p”
  have hInd : ∀ k : V, (∃ j ≤ k, P j) → ∃ m ≤ k, P m ∧ ∀ j < m, ¬P j :=
    pa_ind_param ψ ![p]
      (fun k => (∃ j ≤ k, P j) → ∃ m ≤ k, P m ∧ ∀ j < m, ¬P j)
      (fun k => by ul_evalb_simp [ψ, hφ])
      (fun ⟨j, hj0, hjP⟩ => by
        have hjEq : j = 0 := le_antisymm hj0 (Arithmetic.zero_le j)
        rw [hjEq] at hjP
        exact ⟨0, le_refl 0, hjP, fun i hi => absurd hi (not_lt_of_ge (Arithmetic.zero_le i))⟩)
      (fun k ih ⟨j, hjk1, hjP⟩ => by
        by_cases hEx : ∃ i ≤ k, P i
        · obtain ⟨m, hmk, hmP, hmMin⟩ := ih hEx
          exact ⟨m, hmk.trans le_self_add, hmP, hmMin⟩
        · have hjEq : j = k + 1 := by
            by_cases hjk : j ≤ k
            · exact absurd ⟨j, hjk, hjP⟩ hEx
            · exact le_antisymm hjk1 (lt_iff_succ_le.mp (lt_of_not_ge hjk))
          rw [hjEq] at hjP
          exact ⟨k + 1, le_refl _, hjP, fun i hi hiP => hEx ⟨i, lt_succ_iff_le.mp hi, hiP⟩⟩)
  exact hInd n ⟨n, le_refl n, hn⟩

private def candAccDef (OValDef : 𝚺ᴬ₁.Semisentence 3) : ArithmeticSemisentence 2 :=
  “cand p. ∃ vCode p1 x s ex cfg y xy,
    !pi₁Def.val vCode p ∧ !pi₂Def.val p1 p ∧ !pi₁Def.val x p1 ∧ !pi₂Def.val s p1 ∧
    !(evalOracleDef OValDef).val 2 0 cand x s ∧
    !(execOracleBlueprint OValDef).resultDef.val ex s cand x 0 ∧
    !pi₁Def.val cfg ex ∧ !readWorkWordDef.val y cfg ∧ !pairWordHFSDef.val xy x y ∧
    !(evalOracleDef OValDef).val 2 0 vCode xy s”

private theorem candAccDef_eval {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (vCode : Nat) (x s cand : V) :
    (candAccDef OValDef).Evalb ![cand, ⟪(vCode : V), ⟪x, s⟫⟫] ↔ CandAccepts hO vCode x s cand := by
  ul_fast_pa V
  have hEx : ∀ r c0 : V, (execOracleBlueprint OValDef).resultDef.val.Evalb ![r, s, c0, x, 0] ↔
      r = execOracle OVal hO 0 c0 x s := fun r c0 => by
    simp [execOracle, Matrix.fun_eq_vec_three,
      (execOracleConstruction OVal OValDef hO).result_defined_iff]
  have hEv : ∀ r e0 w0 t0 : V, (evalOracleDef OValDef).val.Evalb ![r, 0, e0, w0, t0] ↔
      r = evalOracle OVal hO 0 e0 w0 t0 := fun r e0 w0 t0 =>
    evalOracleDef_eval OVal hO r 0 e0 w0 t0
  ul_evalb_simp [candAccDef, CandAccepts, hEx, hEv, readWorkWordDef_eval, pairWordHFSDef_eval]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2.symm⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1.symm, h2.symm⟩

private def stageAccDef (OValDef : 𝚺ᴬ₁.Semisentence 3) : ArithmeticSemisentence 2 :=
  “s p. ∃ vCode x, !pi₁Def.val vCode p ∧ !pi₂Def.val x p ∧
    ((∃ cand ≤ s, ∃ p1 p2, !pairDef.val p1 x s ∧ !pairDef.val p2 vCode p1 ∧ !(candAccDef OValDef) cand p2) ∨
     (∃ r y xy, !pi₁Def.val r s ∧ !HFSWordTable.wordUnrankHFSDef.val y r ∧ !pairWordHFSDef.val xy x y ∧
       !(evalOracleDef OValDef).val 2 0 vCode xy s))”

private theorem stageAccDef_eval {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (vCode : Nat) (x s : V) :
    (stageAccDef OValDef).Evalb ![s, ⟪(vCode : V), x⟫] ↔ StageAccepts hO vCode x s := by
  ul_fast_pa V
  have hEv : ∀ r e0 w0 t0 : V, (evalOracleDef OValDef).val.Evalb ![r, 0, e0, w0, t0] ↔
      r = evalOracle OVal hO 0 e0 w0 t0 := fun r e0 w0 t0 =>
    evalOracleDef_eval OVal hO r 0 e0 w0 t0
  ul_evalb_simp [stageAccDef, StageAccepts, SideBAccepts, candAccDef_eval hO, hEv,
    HFSWordTable.wordUnrankHFSDef_eval, pairWordHFSDef_eval]
  constructor
  · rintro (h | h); · exact Or.inl h
    · exact Or.inr h.symm
  · rintro (h | h); · exact Or.inl h
    · exact Or.inr h.symm

private theorem wordUnrankHFS_lh_le (r : V) : lh (wordUnrankHFS r) ≤ r := by
  ul_fast_pa V
  have h1 : lh (wordUnrankHFS r) = bitLen r := by
    rw [bitLen, length_of_word (wordUnrankHFS_word r)]
  rw [h1]; exact bitLen_le_self r

private theorem lh_pairWordHFS {x y : V} (hx : Word x) (hy : Word y) :
    lh (pairWordHFS x y) = 2 * lh x + 1 + lh y := by
  ul_fast_pa V
  have htw : testWord (lh x) 0 = unaryWord (lh x) ⁀' 0 := by
    simp only [testWord, unaryWord, repeat_succ, repeat_zero]
  have htwW : Word (testWord (lh x) 0) := htw ▸ (unaryWord_word (lh x)).append (by norm_num)
  unfold pairWordHFS
  rw [length_of_word hx, concatWord_lh, length_of_word (concatWord_word _ _), length_of_word hy,
    concatWord_lh, length_of_word htwW, length_of_word hx, htw,
    (unaryWord_word (lh x)).1.lh_seqCons, lh_unaryWord, two_mul]
  ac_rfl

private theorem wRunV_whilePop_halt {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    {hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef} {R : Nat} {r : Fin R} {on0 on1 : WProg R}
    {param w' b : V} {regs regs' : Fin R → V} {exIdx : Fin 3} {bBody : V}
    (hNe : exIdx ≠ 0) (hW : AllWords regs) (hw' : Word w') (hb : b = 0 ∨ b = 1)
    (heq : regs r = w' ⁀' b)
    (hBody : WRunV hO (if b = 0 then on0 else on1) param (slotSet regs r w') regs' exIdx bBody) :
    WRunV hO (.whilePop r on0 on1) param regs regs' exIdx
      ((10 * totLen regs + 10 * (R : V) + 6) + bBody) := by
  intro p base exits hInst wl tailW ql qr tr hB
  have hHeadPos : 0 < (popHeadBlock R r).len := by
    simp only [popHeadBlock, OBlock.seq, OBlock.seq3, OBlock.atom_len, OBlock.branchW_len]; omega
  obtain ⟨hHead, hB0, hB1⟩ := hInst.loop3_parts hHeadPos
  obtain ⟨t1, q1, dt1, ht1, hq1, h1a, hdt1, hr1⟩ :=
    (popHeadBlock_execV hO r hHead param regs wl tailW ql qr tr hW hB).2 w' b hw' hb heq
  have hEx : oExits3 base (exits 1) (exits 2) exIdx = exits exIdx := by
    rcases exIdx with ⟨_ | _ | _ | _, hi⟩
    · exact absurd rfl hNe
    · rfl
    · rfl
    · omega
  rcases hb with rfl | rfl
  · simp only [↓reduceIte, oExits3_1, oEntry_pos (compileWProg_len_pos on0)] at hr1 hBody
    obtain ⟨t2, ql2, q2, tr2, dt2, ht2, hql2, hq2, _, hdt2, hr2⟩ :=
      hBody p _ _ hB0 wl t1 ql q1 tr ⟨hB.1, ht1, hB.2.2.1, hq1⟩
    rw [hEx] at hr2
    exact ⟨t2, ql2, q2, tr2, dt1 + dt2, ht2, hql2, hq2, h1a.trans le_self_add,
      add_le_add hdt1 hdt2, by rw [runOracle_add, hr1, hr2]⟩
  · have h10 : (1 : V) ≠ 0 := Arithmetic.one_ne_zero
    simp only [h10, ↓reduceIte, oExits3_2, oEntry_pos (compileWProg_len_pos on1)] at hr1 hBody
    obtain ⟨t2, ql2, q2, tr2, dt2, ht2, hql2, hq2, _, hdt2, hr2⟩ :=
      hBody p _ _ hB1 wl t1 ql q1 tr ⟨hB.1, ht1, hB.2.2.1, hq1⟩
    rw [hEx] at hr2
    exact ⟨t2, ql2, q2, tr2, dt1 + dt2, ht2, hql2, hq2, h1a.trans le_self_add,
      add_le_add hdt1 hdt2, by rw [runOracle_add, hr1, hr2]⟩

private noncomputable def candRegs (x s k : V) : Fin RUni → V :=
  slotSet (slotSet (stageBodyRegs x s) rCand (unaryWord k)) rCandRem (unaryWord (s + 1 - k))

private noncomputable def candPopRegs (x s k : V) : Fin RUni → V :=
  slotSet (slotSet (stageBodyRegs x s) rCand (unaryWord k)) rCandRem (unaryWord (s - k))

private theorem stageScale_lin (vCode : Nat) (x s : V) :
    ∀ a b c d : V, a ≤ 20 → b ≤ 20 → c ≤ 20 → d ≤ 400 →
      a * s + b * (vCode : V) + c * lh x + d ≤ stageScale vCode x s := by
  ul_fast_pa V
  intro a b c d ha hb hc hd
  dsimp only [stageScale]; rw [mul_add, mul_add, mul_add]
  exact add_le_add (add_le_add (add_le_add
    (Arithmetic.mul_le_mul_right ha) (Arithmetic.mul_le_mul_right hb))
    (Arithmetic.mul_le_mul_right hc)) (hd.trans (by norm_num))

private theorem stageBody_props {x : V} (hx : Word x) (s : V) :
    AllWords (initRegs RUni x) ∧ totLen (initRegs RUni x) = lh x ∧
    AllWords (stageBodyRegs x s) ∧ totLen (stageBodyRegs x s) ≤ lh x + s ∧
    (∀ j : Fin RUni, 6 ≤ j.val → stageBodyRegs x s j = 0) := by
  ul_fast_pa V
  have hWInit : AllWords (initRegs RUni x) := fun j => by
    unfold initRegs; split_ifs; exact hx; exact word_zero
  have hTInit : totLen (initRegs RUni x) = lh x := by
    have hS : ∀ n i : Nat, i + n ≤ RUni →
        slotSum RUni (initRegs RUni x) i n = if i = 0 ∧ 0 < n then lh x else 0 := by
      intro n; induction n with
      | zero => intro i _; simp [slotSum]
      | succ m ih =>
        intro i him; have hi : i < RUni := by omega
        simp only [slotSum, hi, ↓reduceDIte, ih (i + 1) (by omega)]
        by_cases hi0 : i = 0
        · subst hi0; simp [initRegs]
        · simp [initRegs, hi0]
    simpa [totLen] using hS RUni 0 (by omega)
  have hWBody : AllWords (stageBodyRegs x s) := allWords_slotSet hWInit (unaryWord_word s)
  have hTBody : totLen (stageBodyRegs x s) ≤ lh x + s := by
    have := totLen_slotSet_le_add (initRegs RUni x) rStage (unaryWord s)
    rwa [hTInit, lh_unaryWord] at this
  have hBlankBody6 : ∀ j : Fin RUni, 6 ≤ j.val → stageBodyRegs x s j = 0 := fun j hj => by
    have hne1 : j ≠ rStage := fun h => by subst h; simp [rStage] at hj
    have hj0 : j.val ≠ 0 := by omega
    simp only [stageBodyRegs, initRegs, slotSet, hne1, hj0, ↓reduceIte]
  exact ⟨hWInit, hTInit, hWBody, hTBody, hBlankBody6⟩

private theorem candRegs_props {x : V} (hx : Word x) (s : V) :
    (∀ k : V, AllWords (candRegs x s k)) ∧
    (∀ k : V, AllWords (candPopRegs x s k)) ∧
    (∀ k ≤ s + 1, totLen (candRegs x s k) ≤ lh x + 2 * s + 1) ∧
    (∀ k ≤ s, totLen (candPopRegs x s k) ≤ lh x + 2 * s) := by
  ul_fast_pa V
  obtain ⟨_, _, hWBody, hTBody, _⟩ := stageBody_props hx s
  refine ⟨fun k => allWords_slotSet (allWords_slotSet hWBody (unaryWord_word _)) (unaryWord_word _),
    fun k => allWords_slotSet (allWords_slotSet hWBody (unaryWord_word _)) (unaryWord_word _),
    fun k hk => ?_, fun k hk => ?_⟩
  · have a1 := totLen_slotSet_le_add (stageBodyRegs x s) rCand (unaryWord k)
    have a2 := totLen_slotSet_le_add (slotSet (stageBodyRegs x s) rCand (unaryWord k)) rCandRem (unaryWord (s + 1 - k))
    rw [lh_unaryWord] at a1 a2
    calc totLen (candRegs x s k) ≤ (lh x + s) + k + (s + 1 - k) := a2.trans (add_le_add_left (a1.trans (add_le_add_left hTBody _)) _)
      _ = lh x + s + ((s + 1 - k) + k) := by ac_rfl
      _ = lh x + s + (s + 1) := by rw [sub_add_self_of_le hk]
      _ = lh x + 2 * s + 1 := by rw [two_mul]; ac_rfl
  · have a1 := totLen_slotSet_le_add (stageBodyRegs x s) rCand (unaryWord k)
    have a2 := totLen_slotSet_le_add (slotSet (stageBodyRegs x s) rCand (unaryWord k)) rCandRem (unaryWord (s - k))
    rw [lh_unaryWord] at a1 a2
    calc totLen (candPopRegs x s k) ≤ (lh x + s) + k + (s - k) := a2.trans (add_le_add_left (a1.trans (add_le_add_left hTBody _)) _)
      _ = lh x + s + ((s - k) + k) := by ac_rfl
      _ = lh x + s + s := by rw [sub_add_self_of_le hk]
      _ = lh x + 2 * s := by rw [two_mul]; ac_rfl

private theorem wLevinCandStep_runV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (vCode : Nat) {x : V} (hx : Word x) (s k : V) (hk : k ≤ s) :
    let Z := stageScale vCode x s
    (CandAccepts hO vCode x s k →
      ∃ (regs' : Fin RUni → V) (y : V),
        AllWords regs' ∧ regs' rX = y ∧ Word y ∧
        evalOracle OVal hO 0 (vCode : V) (pairWordHFS x y) s = 2 ∧
        WRunV hO (wLevinCandStep vCode) 0 (candPopRegs x s k) regs' 1 ((2 * s + 14) * wSimStepB Z)) ∧
    (¬CandAccepts hO vCode x s k →
      WRunV hO (wLevinCandStep vCode) 0 (candPopRegs x s k) (candRegs x s (k + 1)) 0 ((2 * s + 14) * wSimStepB Z)) := by
  classical
  ul_fast_pa V
  intro Z
  have hUnitLeStep : wSimUnit Z ≤ wSimStepB Z := by
    simpa using linear_wSimUnit_le_step (a := 0) (b := 1) (Z := Z) (by norm_num) (by norm_num)
  have hZLin := stageScale_lin vCode x s
  have hsZ : s ≤ Z := by simpa using hZLin 1 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hvZ : (vCode : V) ≤ Z := by simpa using hZLin 0 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlxZ : lh x ≤ Z := by simpa using hZLin 0 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, _, _, _, hBlankBody6⟩ := stageBody_props hx s
  obtain ⟨_, hWCandPop, _, hTCandPop⟩ := candRegs_props hx s
  have hkZ : k ≤ Z := hk.trans hsZ
  have hWk := hWCandPop k
  have hTk := hTCandPop k hk
  have hTkZ : totLen (candPopRegs x s k) ≤ Z := by
    have := hZLin 2 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact hTk.trans (by simpa [add_comm] using this)
  have hBlank6 : ∀ j : Fin RUni, 6 ≤ j.val → candPopRegs x s k j = 0 := fun j hj => by
    have hne1 : j ≠ rCandRem := fun h => by subst h; simp [rCandRem] at hj
    have hne2 : j ≠ rCand := fun h => by subst h; simp [rCand] at hj
    simp only [candPopRegs, slotSet, hne1, hne2, ↓reduceIte, hBlankBody6 j hj]
  have hC1 := (wCopy_runV hO (src := rCand) (dst := rESim) (tmp := rS0)
    (by decide) (by decide) (by decide) 0 (candPopRegs x s k) hWk (hBlank6 rS0 (by decide))).weaken
    (b2 := (Z + 2) * (5 * wSimUnit Z)) (by
      rw [hBlank6 rESim (by decide), show lh (0 : V) = 0 by simp, zero_add]
      have hrc : candPopRegs x s k rCand = unaryWord k := by simp [candPopRegs, slotSet]
      rw [hrc, lh_unaryWord]
      refine mul_le_mul_v (add_le_add_left hkZ 2) (Arithmetic.mul_le_mul_left (wUnit_le_wSimUnit ?_))
      calc 2 * totLen (candPopRegs x s k) ≤ 2 * Z := Arithmetic.mul_le_mul_left hTkZ
        _ ≤ 500 * Z + 2000 := (Arithmetic.mul_le_mul_right (by norm_num)).trans le_self_add)
  let u1 := slotSet (candPopRegs x s k) rESim (unaryWord k)
  have hC1' : WRunV hO (wCopy rCand rESim rS0) 0 (candPopRegs x s k) u1 0 ((Z + 2) * (5 * wSimUnit Z)) := by
    simpa [u1, candPopRegs, slotSet] using hC1
  have hWu1 : AllWords u1 := allWords_slotSet hWk (unaryWord_word _)
  have hTu1 : totLen u1 ≤ lh x + 3 * s := by
    have := totLen_slotSet_le_add (candPopRegs x s k) rESim (unaryWord k); rw [lh_unaryWord] at this
    calc totLen u1 ≤ (lh x + 2 * s) + s := this.trans (add_le_add hTk hk)
      _ = lh x + 3 * s := by rw [show (3 : V) = 2 + 1 by norm_num, add_mul, one_mul]; ac_rfl
  have hC2 := (wCopy_runV hO (src := rStage) (dst := rSteps) (tmp := rS0)
    (by decide) (by decide) (by decide) 0 u1 hWu1
    (by simp [u1, slotSet, hBlank6 rS0 (by decide)])).weaken (b2 := (Z + 2) * (5 * wSimUnit Z)) (by
    simp only [u1, slotSet, show rSteps ≠ rESim by decide, show rStage ≠ rESim by decide, ↓reduceIte,
      hBlank6 rSteps (by decide), show lh (0 : V) = 0 by simp, zero_add,
      show candPopRegs x s k rStage = unaryWord s by simp [candPopRegs, stageBodyRegs, slotSet], lh_unaryWord]
    refine mul_le_mul_v (add_le_add_left hsZ 2) (Arithmetic.mul_le_mul_left (wUnit_le_wSimUnit ?_))
    have hTu1Z : totLen u1 ≤ 2 * Z := by
      rw [two_mul]
      have hAdd : totLen u1 ≤ totLen (candPopRegs x s k) + k := by
        have h := totLen_slotSet_le_add (candPopRegs x s k) rESim (unaryWord k)
        rw [lh_unaryWord] at h; exact h
      exact hAdd.trans (add_le_add hTkZ hkZ)
    calc 2 * totLen u1 ≤ 2 * (2 * Z) := Arithmetic.mul_le_mul_left hTu1Z
      _ = 4 * Z := by rw [← mul_assoc]; norm_num
      _ ≤ 500 * Z + 2000 := (Arithmetic.mul_le_mul_right (by norm_num)).trans le_self_add)
  let u2 := slotSet u1 rSteps (unaryWord s)
  have hC2' : WRunV hO (wCopy rStage rSteps rS0) 0 u1 u2 0 ((Z + 2) * (5 * wSimUnit Z)) := by
    simpa [u2, u1, candPopRegs, stageBodyRegs, slotSet] using hC2
  have hWu2 : AllWords u2 := allWords_slotSet hWu1 (unaryWord_word _)
  have hTu2 : totLen u2 ≤ lh x + 4 * s := by
    have := totLen_slotSet_le_add u1 rSteps (unaryWord s); rw [lh_unaryWord] at this
    calc totLen u2 ≤ (lh x + 3 * s) + s := this.trans (add_le_add_left hTu1 s)
      _ = lh x + 4 * s := by rw [show (4 : V) = 3 + 1 by norm_num, add_mul, one_mul]; ac_rfl
  have hu2X : u2 rX = x := by simp [u2, u1, candPopRegs, stageBodyRegs, initRegs, slotSet]
  have hSim1 := wSimTM_runV hO (Or.inl rfl) 0 u2 k s Z hWu2
    (by simp [u2, u1, slotSet]) (by simp [u2, slotSet])
    (fun j hj => by
      have hne1 : j ≠ rSteps := by
        rcases hj with rfl | hj
        · decide
        · intro h; subst h; simp [rSteps] at hj
      have hne2 : j ≠ rESim := by
        rcases hj with rfl | hj
        · decide
        · intro h; subst h; simp [rESim] at hj
      have hj6 : 6 ≤ j.val := by
        rcases hj with rfl | hj
        · decide
        · omega
      simp [u2, u1, slotSet, hne1, hne2, hBlank6 j hj6])
    (by
      rw [hu2X]
      calc totLen u2 + 3 * k + 3 * s + 2 * lh x + 10
          ≤ (lh x + 4 * s) + 3 * s + 3 * s + 2 * lh x + 10 :=
            add_le_add_left (add_le_add_left (add_le_add_left (add_le_add hTu2 (Arithmetic.mul_le_mul_left hk)) _) _) 10
        _ = 10 * s + 0 * (vCode : V) + 3 * lh x + 10 := by
            rw [zero_mul, add_zero, show (10 : V) = 4 + 3 + 3 by norm_num, show (3 : V) = 1 + 2 by norm_num]
            simp only [add_mul, one_mul]; ac_rfl
        _ ≤ Z := hZLin 10 0 3 10 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  simp only [hu2X] at hSim1
  let cfg1 := π₁ (execOracle OVal hO 0 k x s)
  let obs1 := evalOracle OVal hO 0 k x s
  let u3 := slotSet (setSimCfg (slotSet (slotSet u2 rELen (unaryWord (len k))) rSteps 0) cfg1)
    rObs (unaryWord obs1)
  have hWu3 : AllWords u3 := allWords_slotSet (allWords_setSimCfg (allWords_slotSet
    (allWords_slotSet hWu2 (unaryWord_word _)) word_zero) cfg1) (unaryWord_word _)
  have hv1 := execOracle_valid hO 0 k hx s
  have hTu3 : totLen u3 ≤ 3 * lh x + 8 * s + 6 := by
    have hBase : totLen (slotSet (slotSet u2 rELen (unaryWord (len k))) rSteps 0) ≤ lh x + 5 * s := by
      have a1 : totLen (slotSet (slotSet u2 rELen (unaryWord (len k))) rSteps 0) ≤
          totLen (slotSet u2 rELen (unaryWord (len k))) := totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])
      have a2 := totLen_slotSet_le_add u2 rELen (unaryWord (len k)); rw [lh_unaryWord] at a2
      calc _ ≤ (lh x + 4 * s) + s := a1.trans (a2.trans (add_le_add hTu2 ((PhysicalTMTwoBitTape.len_le_self k).trans hk)))
        _ = lh x + 5 * s := by rw [show (5 : V) = 4 + 1 by norm_num, add_mul, one_mul]; ac_rfl
    have hSet := totLen_setSimCfg_le (regs := slotSet (slotSet u2 rELen (unaryWord (len k))) rSteps 0) hv1
    have hO := totLen_slotSet_le_add (setSimCfg (slotSet (slotSet u2 rELen (unaryWord (len k))) rSteps 0) cfg1)
      rObs (unaryWord obs1); rw [lh_unaryWord] at hO
    have hObsLe : obs1 ≤ 2 := by
      rcases observeOracle_range k cfg1 with h | h | h
      · unfold obs1 evalOracle; rw [h]; exact Arithmetic.zero_le 2
      · unfold obs1 evalOracle; rw [h]; norm_num
      · unfold obs1 evalOracle; rw [h]
    calc totLen u3 ≤ (lh x + 5 * s) + s + 2 * (lh x + s) + 4 + 2 :=
          hO.trans (add_le_add (hSet.trans (add_le_add_left (add_le_add (add_le_add hBase hk) (le_refl _)) 4)) hObsLe)
      _ = 3 * lh x + 8 * s + 6 := by
          rw [mul_add, show (3 : V) = 1 + 2 by norm_num, show (8 : V) = 5 + 1 + 2 by norm_num,
            show (6 : V) = 4 + 2 by norm_num]; simp only [add_mul, one_mul]; ac_rfl
  have hTu3Z : totLen u3 ≤ Z := by
    have := hZLin 8 0 3 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact hTu3.trans (by simpa [add_comm, add_left_comm, add_assoc] using this)
  let u4 := slotSet u3 rObs 0
  have hWu4 : AllWords u4 := allWords_slotSet hWu3 word_zero
  have hTu4 : totLen u4 ≤ 3 * lh x + 8 * s + 6 := (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans hTu3
  have hTu4Z : totLen u4 ≤ Z := (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans hTu3Z
  have hIncCand : WRunV hO (.push rCand true) 0 (candPopRegs x s k) (candRegs x s (k + 1)) 0 (wSimUnit Z) := by
    have hp := (WRunV.push hO rCand true 0 (candPopRegs x s k) hWk).weaken
      (levin_step_le_unit (hTkZ.trans (levin_z_le_500Z Z)))
    have hEq : slotSet (candPopRegs x s k) rCand (candPopRegs x s k rCand ⁀' (if true then 1 else 0)) = candRegs x s (k + 1) := by
      have hSubEq : s + 1 - (k + 1) = s - k := by
        have h1 := sub_add_self_of_le hk; have h2 := sub_add_self_of_le (add_le_add_left hk 1)
        refine (add_left_inj (k + 1)).mp ?_
        rw [h2]; symm
        calc (s - k) + (k + 1) = (s - k + k) + 1 := by ac_rfl
          _ = s + 1 := by rw [h1]
      funext j; by_cases j1 : j = rCandRem
      · rw [j1]; simp [candRegs, candPopRegs, slotSet, hSubEq]
      · by_cases j2 : j = rCand
        · rw [j2]; simp [candRegs, candPopRegs, slotSet, unaryWord_succ]
        · simp [candRegs, candPopRegs, slotSet, j1, j2]
    rwa [hEq] at hp
  have hClrU4Eq : clearSimRegs u4 = candPopRegs x s k := by
    funext j; rcases j with ⟨i, hi⟩
    by_cases h6 : 6 ≤ i
    · by_cases h19 : i ≤ 19
      · simp [clearSimRegs, h6, h19, hBlank6 ⟨i, hi⟩ h6]
      · simp [clearSimRegs, h19, u4, u3, setSimCfg, u2, u1, slotSet,
          show (⟨i, hi⟩ : Fin RUni) ≠ rObs by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rQR by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rQH by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rQL by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rWR by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rWH by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rWL by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rQSim by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rSteps by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rELen by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rESim by intro h; cases h; omega]
    · simp [clearSimRegs, h6, u4, u3, setSimCfg, u2, u1, slotSet,
        show (⟨i, hi⟩ : Fin RUni) ≠ rObs by intro h; cases h; omega,
        show (⟨i, hi⟩ : Fin RUni) ≠ rQR by intro h; cases h; omega,
        show (⟨i, hi⟩ : Fin RUni) ≠ rQH by intro h; cases h; omega,
        show (⟨i, hi⟩ : Fin RUni) ≠ rQL by intro h; cases h; omega,
        show (⟨i, hi⟩ : Fin RUni) ≠ rWR by intro h; cases h; omega,
        show (⟨i, hi⟩ : Fin RUni) ≠ rWH by intro h; cases h; omega,
        show (⟨i, hi⟩ : Fin RUni) ≠ rWL by intro h; cases h; omega,
        show (⟨i, hi⟩ : Fin RUni) ≠ rQSim by intro h; cases h; omega,
        show (⟨i, hi⟩ : Fin RUni) ≠ rSteps by intro h; cases h; omega,
        show (⟨i, hi⟩ : Fin RUni) ≠ rELen by intro h; cases h; omega,
        show (⟨i, hi⟩ : Fin RUni) ≠ rESim by intro h; cases h; omega]
  let y1 := readWorkWord cfg1
  have hy1W : Word y1 := readWorkWord_word cfg1
  have hWrLen : len (exponent (coefficient cfg1)) ≤ lh x + s :=
    ((le_add_self.trans le_self_add).trans le_self_add).trans hv1.2.2.2.2.2.2.2
  have hy1Len : lh y1 ≤ lh x + s := by
    have h1 : y1 = π₁ (queryScanIter (exponent (coefficient cfg1)) (len (exponent (coefficient cfg1)))) :=
      queryWordHFS_eq_scan_len _
    rw [h1]; exact ((queryScanIter_props hv1.2.2.2.1 _).2.1).trans hWrLen
  have hPairLen : lh (pairWordHFS x y1) ≤ 3 * lh x + s + 1 := by
    rw [lh_pairWordHFS hx hy1W]
    calc 2 * lh x + 1 + lh y1 ≤ 2 * lh x + 1 + (lh x + s) := add_le_add_right hy1Len _
      _ = 3 * lh x + s + 1 := by rw [show (3 : V) = 2 + 1 by norm_num, add_mul, one_mul]; ac_rfl
  let u6 := slotSet (candPopRegs x s k) rCandY y1
  let u7 := slotSet u6 rPair (pairWordHFS x y1)
  have hWu6 : AllWords u6 := allWords_slotSet hWk hy1W
  have hWu7 : AllWords u7 := allWords_slotSet hWu6 (pairWordHFS_word x y1)
  have hTu6 : totLen u6 ≤ 2 * lh x + 3 * s := by
    have := totLen_slotSet_le_add (candPopRegs x s k) rCandY y1
    calc totLen u6 ≤ (lh x + 2 * s) + (lh x + s) := this.trans (add_le_add hTk hy1Len)
      _ = 2 * lh x + 3 * s := by rw [two_mul (lh x), show (3 : V) = 2 + 1 by norm_num, add_mul, one_mul]; ac_rfl
  have hTu7 : totLen u7 ≤ 5 * lh x + 4 * s + 1 := by
    have := totLen_slotSet_le_add u6 rPair (pairWordHFS x y1)
    calc totLen u7 ≤ (2 * lh x + 3 * s) + (3 * lh x + s + 1) := this.trans (add_le_add hTu6 hPairLen)
      _ = 5 * lh x + 4 * s + 1 := by
          rw [show (5 : V) = 2 + 3 by norm_num, show (4 : V) = 3 + 1 by norm_num]; simp only [add_mul, one_mul]; ac_rfl
  have hWrZ : len (exponent (coefficient cfg1)) ≤ Z := by
    have := hZLin 1 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact hWrLen.trans (by simpa [add_comm] using this)
  have hExt := (wExtractFromEnc2_runV hO (src := rWR) (dst := rCandY) (by decide) 0 u4
    (exponent (coefficient cfg1)) hWu4 hv1.2.2.2.1 (by simp [u4, u3, setSimCfg, slotSet])).weaken
    (b2 := wSimStepB Z) (by
      have hUnitZ : wUnit RUni (totLen u4 + len (exponent (coefficient cfg1)) + 2) ≤ wSimUnit Z :=
        wUnit_le_wSimUnit (by
          calc totLen u4 + len (exponent (coefficient cfg1)) + 2 ≤ Z + Z + 2 := add_le_add_left (add_le_add hTu4Z hWrZ) 2
            _ = 2 * Z + 2 := by rw [two_mul]
            _ ≤ 500 * Z + 2000 := add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num))
      calc (len (exponent (coefficient cfg1)) + 2) * ((2 * len (exponent (coefficient cfg1)) + 5) *
            wUnit RUni (totLen u4 + len (exponent (coefficient cfg1)) + 2))
          ≤ (Z + 2) * ((2 * Z + 5) * wSimUnit Z) :=
            mul_le_mul_v (add_le_add_left hWrZ 2)
              (mul_le_mul_v (add_le_add_left (Arithmetic.mul_le_mul_left hWrZ) 5) hUnitZ)
        _ = (Z + 2) * (2 * Z + 5) * wSimUnit Z := (mul_assoc _ _ _).symm
        _ ≤ wSimStepB Z := by
            dsimp only [wSimStepB]
            refine Arithmetic.mul_le_mul_right (mul_le_mul_v
              (add_le_add (by rw [show (10 : V) = 1 + 9 by norm_num, add_mul, one_mul]; exact le_self_add) (by norm_num))
              (add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num))))
  let u5 := slotSet (slotSet u4 rWR 0) rCandY y1
  have hU5Eq : slotSet (slotSet u4 rWR 0) rCandY
      (concatWord (u4 rCandY) (queryWordHFS (fstIdx (exponent (coefficient cfg1)))
        (sndIdx (exponent (coefficient cfg1))))) = u5 := by
    have hY0 : u4 rCandY = 0 := by simp [u4, u3, setSimCfg, u2, u1, candPopRegs, stageBodyRegs, initRegs, slotSet]
    rw [hY0, concatWord_zero_left (queryWordHFS_word _ _)]; rfl
  rw [hU5Eq] at hExt
  have hWu5 : AllWords u5 := allWords_slotSet (allWords_slotSet hWu4 word_zero) hy1W
  have hTu5Z : totLen u5 ≤ Z := by
    have a1 : totLen (slotSet u4 rWR 0) ≤ totLen u4 := totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])
    have a2 := totLen_slotSet_le_add (slotSet u4 rWR 0) rCandY y1
    have h1 : totLen u5 ≤ 4 * lh x + 9 * s + 6 := by
      calc totLen u5 ≤ (3 * lh x + 8 * s + 6) + (lh x + s) := a2.trans (add_le_add (a1.trans hTu4) hy1Len)
        _ = 4 * lh x + 9 * s + 6 := by
            rw [show (4 : V) = 3 + 1 by norm_num, show (9 : V) = 8 + 1 by norm_num]
            simp only [add_mul, one_mul]; ac_rfl
    have h2 := hZLin 9 0 4 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact h1.trans (by simpa [add_comm, add_left_comm, add_assoc] using h2)
  have hCS5 := wClearSim_runV hO 0 u5 Z hWu5 hTu5Z
  have hU6Eq : clearSimRegs u5 = u6 := by
    funext j; rcases j with ⟨i, hi⟩
    by_cases h6 : 6 ≤ i
    · by_cases h19 : i ≤ 19
      · simp [clearSimRegs, h6, h19, u6, slotSet,
          show (⟨i, hi⟩ : Fin RUni) ≠ rCandY by intro h; cases h; omega, hBlank6 ⟨i, hi⟩ h6]
      · simp [clearSimRegs, h19, u5, u6, u4, u3, setSimCfg, u2, u1, slotSet,
          show (⟨i, hi⟩ : Fin RUni) ≠ rCandY by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rObs by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rQR by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rQH by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rQL by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rWR by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rWH by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rWL by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rQSim by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rSteps by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rELen by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rESim by intro h; cases h; omega]
    · by_cases h4 : i = 4
      · subst h4; simp [clearSimRegs, u5, u6, slotSet, rCandY]
      · simp [clearSimRegs, h6, u5, u6, u4, u3, setSimCfg, u2, u1, slotSet,
          show (⟨i, hi⟩ : Fin RUni) ≠ rCandY by intro h; cases h; exact h4 rfl,
          show (⟨i, hi⟩ : Fin RUni) ≠ rObs by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rQR by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rQH by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rQL by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rWR by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rWH by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rWL by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rQSim by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rSteps by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rELen by intro h; cases h; omega,
          show (⟨i, hi⟩ : Fin RUni) ≠ rESim by intro h; cases h; omega]
  rw [hU6Eq] at hCS5
  have hPair := (wMakePairWord_runV hO (xReg := rX) (yReg := rCandY) (xyReg := rPair) (tmp := rS0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 0 u6 hWu6
    (by simp [u6, slotSet, hBlank6 rS0 (by decide)])).weaken (b2 := (15 * Z + 25) * wSimUnit Z) (by
      have hu6X : u6 rX = x := by simp [u6, candPopRegs, stageBodyRegs, initRegs, slotSet]
      have hu6Y : u6 rCandY = y1 := by simp [u6, slotSet]
      have hu6P : u6 rPair = 0 := by simp [u6, candPopRegs, stageBodyRegs, initRegs, slotSet]
      rw [hu6P, hu6X, hu6Y, show lh (0 : V) = 0 by simp, zero_add]
      have hy1Z : lh y1 ≤ Z := hy1Len.trans (by
        have := hZLin 1 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        simpa [add_comm] using this)
      have hTu6Z : totLen u6 ≤ Z := hTu6.trans (by
        have := hZLin 3 0 2 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        simpa [add_comm] using this)
      rw [show (15 * Z + 25) * wSimUnit Z = (3 * Z + 5) * (5 * wSimUnit Z) by
        rw [← mul_assoc (3 * Z + 5) 5]; congr 1; rw [add_mul, mul_comm (3 * Z) 5, ← mul_assoc]; norm_num]
      refine mul_le_mul_v (by
        calc 2 * lh x + lh y1 + 5 ≤ 2 * Z + Z + 5 := add_le_add_left (add_le_add (Arithmetic.mul_le_mul_left hlxZ) hy1Z) 5
          _ = 3 * Z + 5 := by rw [show (3 : V) = 2 + 1 by norm_num, add_mul, one_mul])
        (Arithmetic.mul_le_mul_left (wUnit_le_wSimUnit (by
          calc 6 * totLen u6 + 2 ≤ 6 * Z + 2 := add_le_add_left (Arithmetic.mul_le_mul_left hTu6Z) 2
            _ ≤ 500 * Z + 2000 := add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num)))))
  have hU7Eq : slotSet u6 rPair (pairWordHFS (u6 rX) (u6 rCandY)) = u7 := by
    simp [u7, u6, candPopRegs, stageBodyRegs, initRegs, slotSet]
  rw [hU7Eq] at hPair
  have hCSPairB : (14 * Z + 14) * wSimUnit Z + (15 * Z + 25) * wSimUnit Z ≤ wSimStepB Z := by
    rw [← add_mul]
    calc (14 * Z + 14 + (15 * Z + 25)) * wSimUnit Z = (29 * Z + 39) * wSimUnit Z := by
          congr 1; rw [show (29 : V) = 14 + 15 by norm_num, show (39 : V) = 14 + 25 by norm_num, add_mul]; ac_rfl
      _ ≤ wSimStepB Z := linear_wSimUnit_le_step (by norm_num) (by norm_num)
  have hVer := wTryVerify_runV hO vCode u7 x y1 s Z hWu7
    (by simp [u7, u6, candPopRegs, stageBodyRegs, initRegs, slotSet])
    (by simp [u7, u6, candPopRegs, stageBodyRegs, slotSet])
    (by simp [u7, u6, slotSet]) (by simp [u7, slotSet])
    (fun j hj => by
      have hne1 : j ≠ rPair := fun h => by subst h; simp [rPair] at hj
      have hne2 : j ≠ rCandY := fun h => by subst h; simp [rCandY] at hj
      simp only [u7, u6, slotSet, hne1, hne2, ↓reduceIte, hBlank6 j hj])
    (by
      calc totLen u7 + 5 * (vCode : V) + 5 * s + 3 * lh (pairWordHFS x y1) + 20
          ≤ (5 * lh x + 4 * s + 1) + 5 * (vCode : V) + 5 * s + 3 * (3 * lh x + s + 1) + 20 :=
            add_le_add_left (add_le_add (add_le_add_left (add_le_add_left hTu7 _) _)
              (Arithmetic.mul_le_mul_left hPairLen)) 20
        _ = 12 * s + 5 * (vCode : V) + 14 * lh x + 24 := by
            rw [mul_add, mul_add, ← mul_assoc 3 3, show (3 : V) * 3 = 9 by norm_num, mul_one,
              show (12 : V) = 4 + 5 + 3 by norm_num, show (14 : V) = 5 + 9 by norm_num,
              show (24 : V) = 1 + 3 + 20 by norm_num]; simp only [add_mul]; ac_rfl
        _ ≤ Z := hZLin 12 5 14 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hPreComb : (Z + 2) * (5 * wSimUnit Z) + ((Z + 2) * (5 * wSimUnit Z) + 2 * wSimUnit Z) ≤ wSimStepB Z := by
    have hEq : (Z + 2) * (5 * wSimUnit Z) + ((Z + 2) * (5 * wSimUnit Z) + 2 * wSimUnit Z) = (10 * Z + 22) * wSimUnit Z := by
      rw [← mul_assoc (Z + 2) 5, ← add_mul, ← add_mul]; congr 1
      rw [add_mul Z 2, mul_comm Z 5, show (2 : V) * 5 = 10 by norm_num]
      calc 5 * Z + 10 + (5 * Z + 10 + 2) = (5 + 5) * Z + (10 + 10 + 2) := by simp only [add_mul]; ac_rfl
        _ = 10 * Z + 22 := by norm_num
    rw [hEq]; exact linear_wSimUnit_le_step (by norm_num) (by norm_num)
  constructor
  · rintro ⟨hObsEq, hVerEq⟩
    obtain ⟨regs', hW', hX', hTryAcc⟩ := hVer.1 hVerEq
    have hBranch := (WRunV.seq_cont hExt (WRunV.seq_cont hCS5 (WRunV.seq_cont hPair
      (WRunV.seq_halt (p2 := .push rCand true) (by decide) hTryAcc)))).weaken
        (b2 := 2 * wSimStepB Z + (s + 6) * wSimStepB Z) (by
        rw [two_mul, add_assoc]
        exact add_le_add_right (by
          calc (14 * Z + 14) * wSimUnit Z + ((15 * Z + 25) * wSimUnit Z + (s + 6) * wSimStepB Z)
              = ((14 * Z + 14) * wSimUnit Z + (15 * Z + 25) * wSimUnit Z) + (s + 6) * wSimStepB Z := by ac_rfl
            _ ≤ wSimStepB Z + (s + 6) * wSimStepB Z := add_le_add_left hCSPairB _) _)
    have hChk := wCheckObsEq2_runV hO
      (.seq (wExtractFromEnc2 rWR rCandY) (.seq wClearSim (.seq (wMakePairWord rX rCandY rPair rS0)
        (.seq (wTryVerify vCode) (.push rCand true)))))
      (.seq wClearSim (.push rCand true))
      0 u3 regs' obs1 Z (2 * wSimStepB Z + (s + 6) * wSimStepB Z) 1
      hWu3 (by simp [u3, slotSet]) (observeOracle_lt_three _ _) hTu3Z (by simpa [obs1, hObsEq, u4] using hBranch)
    refine ⟨regs', y1, hW', hX', hy1W, hVerEq, ?_⟩
    refine (WRunV.seq_cont hC1' (WRunV.seq_cont hC2' (WRunV.seq_cont hSim1 hChk))).weaken ?_
    calc (Z + 2) * (5 * wSimUnit Z) + ((Z + 2) * (5 * wSimUnit Z) +
          ((s + 4) * wSimStepB Z + (2 * wSimUnit Z + (2 * wSimStepB Z + (s + 6) * wSimStepB Z))))
        = ((Z + 2) * (5 * wSimUnit Z) + ((Z + 2) * (5 * wSimUnit Z) + 2 * wSimUnit Z)) +
          ((s + 4) * wSimStepB Z + 2 * wSimStepB Z + (s + 6) * wSimStepB Z) := by ac_rfl
      _ ≤ 1 * wSimStepB Z + ((s + 4) * wSimStepB Z + 2 * wSimStepB Z + (s + 6) * wSimStepB Z) := by
          rw [one_mul]; exact add_le_add_left hPreComb _
      _ = (2 * s + 13) * wSimStepB Z := by
          rw [← add_mul, ← add_mul, ← add_mul]; congr 1
          rw [two_mul, show (13 : V) = 1 + 4 + 2 + 6 by norm_num]; ac_rfl
      _ ≤ (2 * s + 14) * wSimStepB Z := Arithmetic.mul_le_mul_right (add_le_add_right (by norm_num) _)
  · intro hNotAcc
    have hBranch : WRunV hO (if obs1 = 2 then
        (.seq (wExtractFromEnc2 rWR rCandY) (.seq wClearSim (.seq (wMakePairWord rX rCandY rPair rS0)
          (.seq (wTryVerify vCode) (.push rCand true)))))
        else (.seq wClearSim (.push rCand true)))
        0 u4 (candRegs x s (k + 1)) 0 (2 * wSimStepB Z + (s + 6) * wSimStepB Z + wSimUnit Z) := by
      by_cases hObs2 : obs1 = 2
      · simp only [hObs2, ↓reduceIte]
        have hVerNe : evalOracle OVal hO 0 (vCode : V) (pairWordHFS x y1) s ≠ 2 := fun h => hNotAcc ⟨hObs2, h⟩
        have hTryRej := hVer.2 hVerNe
        have hResetEq : slotSet (slotSet u7 rPair 0) rCandY 0 = candPopRegs x s k := by
          funext j; by_cases j1 : j = rCandY
          · rw [j1]; simp [candPopRegs, stageBodyRegs, initRegs, slotSet]
          · by_cases j2 : j = rPair
            · rw [j2]; simp [candPopRegs, stageBodyRegs, initRegs, slotSet, j1]
            · simp [u7, u6, slotSet, j1, j2]
        rw [hResetEq] at hTryRej
        refine (WRunV.seq_cont hExt (WRunV.seq_cont hCS5 (WRunV.seq_cont hPair
          (WRunV.seq_cont hTryRej hIncCand)))).weaken ?_
        calc wSimStepB Z + ((14 * Z + 14) * wSimUnit Z +
              ((15 * Z + 25) * wSimUnit Z + ((s + 6) * wSimStepB Z + wSimUnit Z)))
            = wSimStepB Z + ((14 * Z + 14) * wSimUnit Z + (15 * Z + 25) * wSimUnit Z) +
              ((s + 6) * wSimStepB Z + wSimUnit Z) := by ac_rfl
          _ ≤ (wSimStepB Z + wSimStepB Z) + ((s + 6) * wSimStepB Z + wSimUnit Z) :=
              add_le_add_left (add_le_add_right hCSPairB _) _
          _ = 2 * wSimStepB Z + (s + 6) * wSimStepB Z + wSimUnit Z := by rw [two_mul]; ac_rfl
      · simp only [hObs2, ↓reduceIte]
        have hCS := wClearSim_runV hO 0 u4 Z hWu4 hTu4Z
        rw [hClrU4Eq] at hCS
        refine (WRunV.seq_cont hCS hIncCand).weaken ?_
        have h14 : (14 * Z + 14) * wSimUnit Z ≤ 2 * wSimStepB Z + (s + 6) * wSimStepB Z := by
          have hA : wSimStepB Z ≤ 2 * wSimStepB Z := by rw [two_mul]; exact le_self_add
          exact (linear_wSimUnit_le_step (by norm_num) (by norm_num)).trans (hA.trans le_self_add)
        exact add_le_add_left h14 _
    have hChk := wCheckObsEq2_runV hO _ _ 0 u3 (candRegs x s (k + 1)) obs1 Z
      (2 * wSimStepB Z + (s + 6) * wSimStepB Z + wSimUnit Z) 0
      hWu3 (by simp [u3, slotSet]) (observeOracle_lt_three _ _) hTu3Z (by simpa [u4] using hBranch)
    refine (WRunV.seq_cont hC1' (WRunV.seq_cont hC2' (WRunV.seq_cont hSim1 hChk))).weaken ?_
    calc (Z + 2) * (5 * wSimUnit Z) + ((Z + 2) * (5 * wSimUnit Z) +
          ((s + 4) * wSimStepB Z + (2 * wSimUnit Z + (2 * wSimStepB Z + (s + 6) * wSimStepB Z + wSimUnit Z))))
        = ((Z + 2) * (5 * wSimUnit Z) + ((Z + 2) * (5 * wSimUnit Z) + 2 * wSimUnit Z)) +
          wSimUnit Z + ((s + 4) * wSimStepB Z + 2 * wSimStepB Z + (s + 6) * wSimStepB Z) := by ac_rfl
      _ ≤ 1 * wSimStepB Z + 1 * wSimStepB Z + ((s + 4) * wSimStepB Z + 2 * wSimStepB Z + (s + 6) * wSimStepB Z) := by
          rw [one_mul]; exact add_le_add_left (add_le_add hPreComb hUnitLeStep) _
      _ = (2 * s + 14) * wSimStepB Z := by
          rw [← add_mul, ← add_mul, ← add_mul, ← add_mul]; congr 1
          rw [two_mul, show (14 : V) = 1 + 1 + 4 + 2 + 6 by norm_num]; ac_rfl

private theorem wLevinSideA_runV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (vCode : Nat) {x : V} (hx : Word x) (s : V) :
    let Z := stageScale vCode x s
    ((∃ cand ≤ s, CandAccepts hO vCode x s cand) →
      ∃ (regs' : Fin RUni → V) (y : V),
        AllWords regs' ∧ regs' rX = y ∧ Word y ∧
        evalOracle OVal hO 0 (vCode : V) (pairWordHFS x y) s = 2 ∧
        WRunV hO (wLevinSideA vCode) 0 (stageBodyRegs x s) regs' 1 (((s + 1) * (2 * s + 15) + 3) * wSimStepB Z)) ∧
    ((∀ cand ≤ s, ¬CandAccepts hO vCode x s cand) →
      WRunV hO (wLevinSideA vCode) 0 (stageBodyRegs x s) (stageBodyRegs x s) 0
        (((s + 1) * (2 * s + 15) + 3) * wSimStepB Z)) := by
  classical
  ul_fast_pa V
  intro Z
  have h10 : (1 : V) ≠ 0 := Arithmetic.one_ne_zero
  have hUnitLeStep : wSimUnit Z ≤ wSimStepB Z := by
    simpa using linear_wSimUnit_le_step (a := 0) (b := 1) (Z := Z) (by norm_num) (by norm_num)
  have hZLin := stageScale_lin vCode x s
  have hsZ : s ≤ Z := by simpa using hZLin 1 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, _, hWBody, hTBody, hBlankBody6⟩ := stageBody_props hx s
  have hTBodyZ : totLen (stageBodyRegs x s) ≤ Z := by
    have := hZLin 1 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact hTBody.trans (by simpa [add_comm] using this)
  obtain ⟨hWCand, _, hTCand, _⟩ := candRegs_props hx s
  -- Side A prefix: copy rStage -> rCandRem, push 1 -> candRegs x s 0
  have hPreA : WRunV hO (.seq (wCopy rStage rCandRem rS0) (.push rCandRem true))
      0 (stageBodyRegs x s) (candRegs x s 0) 0 (wSimStepB Z) := by
    have hC := (wCopy_runV hO (src := rStage) (dst := rCandRem) (tmp := rS0)
      (by decide) (by decide) (by decide) 0 (stageBodyRegs x s) hWBody (hBlankBody6 rS0 (by decide))).weaken
      (b2 := (Z + 2) * (5 * wSimUnit Z)) (by
        have hCR0 : stageBodyRegs x s rCandRem = 0 := by simp [stageBodyRegs, initRegs, slotSet]
        have hStS : stageBodyRegs x s rStage = unaryWord s := by simp [stageBodyRegs, slotSet]
        rw [hCR0, hStS, show lh (0 : V) = 0 by simp, zero_add, lh_unaryWord]
        refine mul_le_mul_v (add_le_add_left hsZ 2) (Arithmetic.mul_le_mul_left (wUnit_le_wSimUnit ?_))
        calc 2 * totLen (stageBodyRegs x s) ≤ 2 * Z := Arithmetic.mul_le_mul_left hTBodyZ
          _ ≤ 500 * Z + 2000 := (Arithmetic.mul_le_mul_right (by norm_num)).trans le_self_add)
    let p1 := slotSet (stageBodyRegs x s) rCandRem (unaryWord s)
    have hC' : WRunV hO (wCopy rStage rCandRem rS0) 0 (stageBodyRegs x s) p1 0 ((Z + 2) * (5 * wSimUnit Z)) := by
      simpa [p1, stageBodyRegs, slotSet] using hC
    have hWp1 : AllWords p1 := allWords_slotSet hWBody (unaryWord_word _)
    have hTp1Z : totLen p1 ≤ Z := by
      have := totLen_slotSet_le_add (stageBodyRegs x s) rCandRem (unaryWord s); rw [lh_unaryWord] at this
      have h1 : totLen p1 ≤ lh x + 2 * s := by
        calc totLen p1 ≤ (lh x + s) + s := this.trans (add_le_add_left hTBody s)
          _ = lh x + 2 * s := by rw [two_mul]; ac_rfl
      have h2 := hZLin 2 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact h1.trans (by simpa [add_comm] using h2)
    have hP := (WRunV.push hO rCandRem true 0 p1 hWp1).weaken (levin_step_le_unit (hTp1Z.trans (levin_z_le_500Z Z)))
    have hEq0 : slotSet p1 rCandRem (p1 rCandRem ⁀' (if true then 1 else 0)) = candRegs x s 0 := by
      funext j; by_cases j1 : j = rCandRem
      · rw [j1]; simp [p1, candRegs, slotSet, Arithmetic.sub_zero, unaryWord_succ]
      · by_cases j2 : j = rCand
        · rw [j2]; simp [p1, candRegs, stageBodyRegs, initRegs, slotSet, j1]
        · simp [p1, candRegs, slotSet, j1, j2]
    rw [hEq0] at hP
    refine (WRunV.seq_cont hC' hP).weaken ?_
    calc (Z + 2) * (5 * wSimUnit Z) + wSimUnit Z = ((Z + 2) * 5 + 1) * wSimUnit Z := by
          rw [← mul_assoc (Z + 2) 5, add_mul ((Z + 2) * 5) 1, one_mul]
      _ = (5 * Z + 11) * wSimUnit Z := by
          congr 1; rw [add_mul Z 2, mul_comm Z 5, show (2 : V) * 5 = 10 by norm_num, add_assoc (5 * Z) 10 1]; norm_num
      _ ≤ wSimStepB Z := linear_wSimUnit_le_step (by norm_num) (by norm_num)
  -- Side A inner loop step definability
  let Ccand : V := (2 * s + 15) * wSimStepB Z
  let BCand : V → V := fun k => k * Ccand
  let CandStepDef : ArithmeticSemisentence 3 :=
    “out k p. ∃ baseV p1 sV cV rem uK uRem r1 r2 bVal,
      !pi₁Def.val baseV p ∧ !pi₂Def.val p1 p ∧ !pi₁Def.val sV p1 ∧ !pi₂Def.val cV p1 ∧
      !subDef.val rem (sV + 1) k ∧ !unaryWordDef.val uK k ∧ !unaryWordDef.val uRem rem ∧
      !(vecSetDef RUni rCand).val r1 baseV uK ∧ !(vecSetDef RUni rCandRem).val r2 r1 uRem ∧
      bVal = k * cV ∧ !pairDef.val out r2 bVal”
  have hCandStepDef : ∀ k out : V,
      CandStepDef.Evalb ![out, k, ⟪packRegs RUni (stageBodyRegs x s), ⟪s, Ccand⟫⟫] ↔
        out = ⟪packRegs RUni (candRegs x s k), BCand k⟫ := fun k out => by
    ul_evalb_simp [CandStepDef, candRegs, BCand, vecSetDef_eval, unpackRegs_packRegs]
  have hCandIterBound : ∀ k ≤ s + 1,
      (∀ j < k, ¬CandAccepts hO vCode x s j) →
      ∀ j < k, ∃ w' bit dB : V, AllWords (candRegs x s j) ∧ Word w' ∧ (bit = 0 ∨ bit = 1) ∧
        candRegs x s j rCandRem = w' ⁀' bit ∧
        BCand j + (10 * totLen (candRegs x s j) + 10 * (RUni : V) + 6 + dB) ≤ BCand (j + 1) ∧
        WRunV hO (if bit = 0 then wLevinCandStep vCode else wLevinCandStep vCode)
          0 (slotSet (candRegs x s j) rCandRem w') (candRegs x s (j + 1)) 0 dB := by
    intro k hk hNo j hj
    have hjLe : j ≤ s := lt_succ_iff_le.mp (lt_of_lt_of_le hj hk)
    have hSub : s + 1 - j = (s - j) + 1 := by
      have h1 := sub_add_self_of_le (hjLe.trans (le_self_add (b := 1)))
      have h2 := sub_add_self_of_le hjLe
      refine (add_left_inj j).mp ?_
      rw [h1]; symm
      calc (s - j) + 1 + j = (s - j + j) + 1 := by ac_rfl
        _ = s + 1 := by rw [h2]
    have hPopEq : slotSet (candRegs x s j) rCandRem (unaryWord (s - j)) = candPopRegs x s j := by
      funext i; by_cases hi : i = rCandRem <;> simp [candRegs, candPopRegs, slotSet, hi]
    have hTjZ : totLen (candRegs x s j) ≤ Z := (hTCand j (hjLe.trans le_self_add)).trans (by
      have := hZLin 2 0 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      simpa [add_comm, add_left_comm, add_assoc] using this)
    refine ⟨unaryWord (s - j), 1, (2 * s + 14) * wSimStepB Z, hWCand j, unaryWord_word _, Or.inr rfl,
      by simp [candRegs, slotSet, hSub, unaryWord_succ], ?_, ?_⟩
    · dsimp only [BCand, Ccand]; rw [add_mul j 1, one_mul]; apply add_le_add_right
      have hStep1 : 10 * totLen (candRegs x s j) + 10 * (RUni : V) + 6 ≤ wSimStepB Z :=
        (levin_step_le_unit (hTjZ.trans (levin_z_le_500Z Z))).trans hUnitLeStep
      calc (10 * totLen (candRegs x s j) + 10 * (RUni : V) + 6) + (2 * s + 14) * wSimStepB Z
          ≤ 1 * wSimStepB Z + (2 * s + 14) * wSimStepB Z := by rw [one_mul]; exact add_le_add_left hStep1 _
        _ = (2 * s + 15) * wSimStepB Z := by rw [← add_mul, show (15 : V) = 1 + 14 by norm_num]; ac_rfl
    · simp only [h10, ↓reduceIte, hPopEq]; exact (wLevinCandStep_runV hO vCode hx s j hjLe).2 (hNo j hj)
  -- Side A summary: either accepts (`exit 1`) or returns cleanly to `stageBodyRegs x s` (`exit 0`)
  constructor
  · rintro ⟨c0, hc0, hAcc0⟩
    obtain ⟨kStar, hkStarLe, hAccStar, hMinStar⟩ :=
      pa_least_le (candAccDef OValDef) ⟪(vCode : V), ⟪x, s⟫⟫ (CandAccepts hO vCode x s)
        (candAccDef_eval hO vCode x s) hAcc0
    have hkS : kStar ≤ s := hkStarLe.trans hc0
    obtain ⟨regs', y, hW', hX', hyW, hVerEq, hRunStar⟩ := (wLevinCandStep_runV hO vCode hx s kStar hkS).1 hAccStar
    have hSubStar : s + 1 - kStar = (s - kStar) + 1 := by
      have h1 := sub_add_self_of_le (hkS.trans (le_self_add (b := 1)))
      have h2 := sub_add_self_of_le hkS
      refine (add_left_inj kStar).mp ?_
      rw [h1]; symm
      calc (s - kStar) + 1 + kStar = (s - kStar + kStar) + 1 := by ac_rfl
        _ = s + 1 := by rw [h2]
    have hPopStar : slotSet (candRegs x s kStar) rCandRem (unaryWord (s - kStar)) = candPopRegs x s kStar := by
      funext i; by_cases hi : i = rCandRem <;> simp [candRegs, candPopRegs, slotSet, hi]
    have hTStarZ : totLen (candRegs x s kStar) ≤ Z := (hTCand kStar (hkS.trans le_self_add)).trans (by
      have := hZLin 2 0 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      simpa [add_comm, add_left_comm, add_assoc] using this)
    have hHaltEnd : WRunV hO (.whilePop rCandRem (wLevinCandStep vCode) (wLevinCandStep vCode))
        0 (candRegs x s kStar) regs' 1 Ccand := by
      refine (wRunV_whilePop_halt (w' := unaryWord (s - kStar)) (b := 1) (by decide)
        (hWCand kStar) (unaryWord_word _) (Or.inr rfl)
        (by simp only [candRegs, slotSet, ↓reduceIte, hSubStar, unaryWord_succ])
        (by simp only [h10, ↓reduceIte, hPopStar]; exact hRunStar)).weaken ?_
      have hStep1 : 10 * totLen (candRegs x s kStar) + 10 * (RUni : V) + 6 ≤ wSimStepB Z :=
        (levin_step_le_unit (hTStarZ.trans (levin_z_le_500Z Z))).trans hUnitLeStep
      calc (10 * totLen (candRegs x s kStar) + 10 * (RUni : V) + 6) + (2 * s + 14) * wSimStepB Z
          ≤ 1 * wSimStepB Z + (2 * s + 14) * wSimStepB Z := by rw [one_mul]; exact add_le_add_left hStep1 _
        _ = Ccand := by dsimp only [Ccand]; rw [← add_mul, show (15 : V) = 1 + 14 by norm_num]; ac_rfl
    have hLoopHalt := WRunV.whilePop_ind CandStepDef ⟪packRegs RUni (stageBodyRegs x s), ⟪s, Ccand⟫⟫
      (candRegs x s) BCand hCandStepDef (hCandIterBound kStar (hkS.trans le_self_add) hMinStar) hHaltEnd
    refine ⟨regs', y, hW', hX', hyW, hVerEq, ?_⟩
    dsimp only [wLevinSideA]
    refine (WRunV.seq_cont hPreA (WRunV.seq_halt (by decide) hLoopHalt)).weaken ?_
    have hk1 : kStar + 1 ≤ s + 1 := add_le_add_left hkS 1
    calc wSimStepB Z + (BCand kStar + Ccand) = wSimStepB Z + (kStar + 1) * Ccand := by
          dsimp only [BCand]; rw [add_mul kStar 1, one_mul]
      _ ≤ 3 * wSimStepB Z + (s + 1) * Ccand := add_le_add
          (by rw [show (3 : V) = 1 + 2 by norm_num, add_mul, one_mul]; exact le_self_add)
          (Arithmetic.mul_le_mul_right hk1)
      _ = ((s + 1) * (2 * s + 15) + 3) * wSimStepB Z := by
          dsimp only [Ccand]; rw [← mul_assoc (s + 1), ← add_mul, add_comm (3 : V)]
  · intro hNoA
    have hTFinZ : totLen (candRegs x s (s + 1)) ≤ Z := (hTCand (s + 1) (le_refl _)).trans (by
      have := hZLin 2 0 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      simpa [add_comm, add_left_comm, add_assoc] using this)
    have hLoopEnd : WRunV hO (.whilePop rCandRem (wLevinCandStep vCode) (wLevinCandStep vCode))
        0 (candRegs x s (s + 1)) (candRegs x s (s + 1)) 0 (wSimStepB Z) :=
      (WRunV.whilePop_empty hO rCandRem _ _ 0 (candRegs x s (s + 1)) (hWCand (s + 1))
        (by simp [candRegs, slotSet, Arithmetic.sub_self])).weaken
        ((levin_step_le_unit (hTFinZ.trans (levin_z_le_500Z Z))).trans hUnitLeStep)
    have hLoop := WRunV.whilePop_ind CandStepDef ⟪packRegs RUni (stageBodyRegs x s), ⟪s, Ccand⟫⟫
      (candRegs x s) BCand hCandStepDef
      (fun j hj => hCandIterBound (s + 1) (le_refl _)
        (fun i hi => hNoA i (lt_succ_iff_le.mp hi)) j hj)
      hLoopEnd
    have hClrC := (levin_clear_sim hO rCand (candRegs x s (s + 1)) Z (hWCand (s + 1)) hTFinZ).weaken
      (by simpa only [one_mul] using linear_wSimUnit_le_step (a := 1) (b := 1) (Z := Z) (by norm_num) (by norm_num))
    have hClrEq : slotSet (candRegs x s (s + 1)) rCand 0 = stageBodyRegs x s := by
      funext j; by_cases j1 : j = rCand
      · rw [j1]; simp [stageBodyRegs, initRegs, slotSet]
      · by_cases j2 : j = rCandRem
        · rw [j2]; simp [candRegs, stageBodyRegs, initRegs, slotSet, Arithmetic.sub_self]
        · simp [candRegs, slotSet, j1, j2]
    rw [hClrEq] at hClrC
    dsimp only [wLevinSideA]
    refine (WRunV.seq_cont hPreA (WRunV.seq_cont hLoop hClrC)).weaken (le_of_eq ?_)
    calc wSimStepB Z + ((BCand (s + 1) + wSimStepB Z) + wSimStepB Z)
        = (s + 1) * Ccand + 3 * wSimStepB Z := by
          dsimp only [BCand]; rw [show (3 : V) = 1 + 1 + 1 by norm_num]; simp only [add_mul, one_mul]; ac_rfl
      _ = ((s + 1) * (2 * s + 15) + 3) * wSimStepB Z := by
          dsimp only [Ccand]; rw [← mul_assoc (s + 1), ← add_mul]

private theorem wLevinSideB_runV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (vCode : Nat) {x : V} (hx : Word x) (s : V) :
    let Z := stageScale vCode x s
    let yB := wordUnrankHFS (π₁ s)
    (SideBAccepts hO vCode x s →
      ∃ (regs' : Fin RUni → V), AllWords regs' ∧ regs' rX = yB ∧
        WRunV hO (wLevinSideB vCode) 0 (stageBodyRegs x s) regs' 1 ((s + 11) * wSimStepB Z)) ∧
    (¬SideBAccepts hO vCode x s →
      WRunV hO (wLevinSideB vCode) 0 (stageBodyRegs x s) (stageBodyRegs x s) 0 ((s + 11) * wSimStepB Z)) := by
  classical
  ul_fast_pa V
  intro Z yB
  have hUnitLeStep : wSimUnit Z ≤ wSimStepB Z := by
    simpa using linear_wSimUnit_le_step (a := 0) (b := 1) (Z := Z) (by norm_num) (by norm_num)
  have hZLin := stageScale_lin vCode x s
  have hsZ : s ≤ Z := by simpa using hZLin 1 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hvZ : (vCode : V) ≤ Z := by simpa using hZLin 0 1 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlxZ : lh x ≤ Z := by simpa using hZLin 0 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, _, hWBody, hTBody, hBlankBody6⟩ := stageBody_props hx s
  have hTBodyZ : totLen (stageBodyRegs x s) ≤ Z := by
    have := hZLin 1 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact hTBody.trans (by simpa [add_comm] using this)
  have hyBW : Word yB := wordUnrankHFS_word _
  have hyBLen : lh yB ≤ s := (wordUnrankHFS_lh_le _).trans (pi₁_le_self s)
  have hPairBLen : lh (pairWordHFS x yB) ≤ 2 * lh x + s + 1 := by
    rw [lh_pairWordHFS hx hyBW]
    calc 2 * lh x + 1 + lh yB ≤ 2 * lh x + 1 + s := add_le_add_right hyBLen _
      _ = 2 * lh x + s + 1 := by ac_rfl
  -- 1. wCopy rStage rS0 rS1
  have hBC1 := (wCopy_runV hO (src := rStage) (dst := rS0) (tmp := rS1)
    (by decide) (by decide) (by decide) 0 (stageBodyRegs x s) hWBody (hBlankBody6 rS1 (by decide))).weaken
    (b2 := wSimStepB Z) (by
      rw [hBlankBody6 rS0 (by decide), show lh (0 : V) = 0 by simp, zero_add,
        show stageBodyRegs x s rStage = unaryWord s by simp [stageBodyRegs, slotSet], lh_unaryWord]
      have hUnitZ : wUnit RUni (2 * totLen (stageBodyRegs x s)) ≤ wSimUnit Z :=
        wUnit_le_wSimUnit (by
          calc 2 * totLen (stageBodyRegs x s) ≤ 2 * Z := Arithmetic.mul_le_mul_left hTBodyZ
            _ ≤ 500 * Z + 2000 := (Arithmetic.mul_le_mul_right (by norm_num)).trans le_self_add)
      calc (s + 2) * (5 * wUnit RUni (2 * totLen (stageBodyRegs x s)))
          ≤ (Z + 2) * (5 * wSimUnit Z) := mul_le_mul_v (add_le_add_left hsZ 2) (Arithmetic.mul_le_mul_left hUnitZ)
        _ = (5 * Z + 10) * wSimUnit Z := by
            rw [← mul_assoc (Z + 2) 5, add_mul Z 2, mul_comm Z 5, show (2 : V) * 5 = 10 by norm_num]
        _ ≤ wSimStepB Z := linear_wSimUnit_le_step (by norm_num) (by norm_num))
  let b1 := slotSet (stageBodyRegs x s) rS0 (unaryWord s)
  have hBC1' : WRunV hO (wCopy rStage rS0 rS1) 0 (stageBodyRegs x s) b1 0 (wSimStepB Z) := by
    simpa [b1, stageBodyRegs, slotSet] using hBC1
  have hWb1 : AllWords b1 := allWords_slotSet hWBody (unaryWord_word _)
  have hTb1Z : totLen b1 ≤ Z := by
    have := totLen_slotSet_le_add (stageBodyRegs x s) rS0 (unaryWord s); rw [lh_unaryWord] at this
    have h1 : totLen b1 ≤ lh x + 2 * s := by
      calc totLen b1 ≤ (lh x + s) + s := this.trans (add_le_add_left hTBody s)
        _ = lh x + 2 * s := by rw [two_mul]; ac_rfl
    have h2 := hZLin 2 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact h1.trans (by simpa [add_comm] using h2)
  -- 2. wUnaryUnpair rS0 rCand rS1 rS2..rS7
  have hBU := (wUnaryUnpair_runV hO (nReg := rS0) (aReg := rCand) (bReg := rS1)
    (mReg := rS2) (oddReg := rS3) (tmpA := rS4) (tmpB := rS5) (flagReg := rS6) (resFlag := rS7)
    (by decide) 0 b1 s hWb1
    (by simp [b1, slotSet]) (by simp [b1, stageBodyRegs, initRegs, slotSet])
    (by simp [b1, slotSet, hBlankBody6 rS1 (by decide)])
    (by simp [b1, slotSet, hBlankBody6 rS2 (by decide)])
    (by simp [b1, slotSet, hBlankBody6 rS3 (by decide)])
    (by simp [b1, slotSet, hBlankBody6 rS4 (by decide)])
    (by simp [b1, slotSet, hBlankBody6 rS5 (by decide)])
    (by simp [b1, slotSet, hBlankBody6 rS6 (by decide)])
    (by simp [b1, slotSet, hBlankBody6 rS7 (by decide)])).weaken (b2 := wSimStepB Z) (by
      refine le_trans ?_ hUnitLeStep
      have hM : totLen b1 ≤ 500 * Z + 2000 := hTb1Z.trans (levin_z_le_500Z Z)
      have hI : s ≤ 500 * Z + 2000 := hsZ.trans (levin_z_le_500Z Z)
      dsimp only [wSimUnit, wPoly, RUni]
      exact mul_le_mul_v (add_le_add_left hI 5) (mul_le_mul_v
        (add_le_add_left (Arithmetic.mul_le_mul_left hI) 8)
        (Arithmetic.mul_le_mul_left (wUnit_mono (Arithmetic.mul_le_mul_left (add_le_add_left
          (add_le_add (Arithmetic.mul_le_mul_left (add_le_add_left
            (add_le_add hM (Arithmetic.mul_le_mul_left hI)) 8))
            (Arithmetic.mul_le_mul_left hI)) 8))))))
  let b2 := slotSet (slotSet (stageBodyRegs x s) rCand (unaryWord (π₁ s))) rS1 (unaryWord (π₂ s))
  have hB2Eq : slotSet (slotSet (slotSet b1 rS0 0) rCand (unaryWord (π₁ s))) rS1 (unaryWord (π₂ s)) = b2 := by
    funext j; by_cases j1 : j = rS1
    · rw [j1]; simp [b2, slotSet]
    · by_cases j2 : j = rCand
      · rw [j2]; simp [b2, slotSet, j1]
      · by_cases j3 : j = rS0
        · rw [j3]; simp [b2, slotSet, j1, j2, hBlankBody6 rS0 (by decide)]
        · simp [b2, b1, slotSet, j1, j2, j3]
  rw [hB2Eq] at hBU
  have hWb2 : AllWords b2 := allWords_slotSet (allWords_slotSet hWBody (unaryWord_word _)) (unaryWord_word _)
  have hTb2Z : totLen b2 ≤ Z := by
    have a1 := totLen_slotSet_le_add (stageBodyRegs x s) rCand (unaryWord (π₁ s))
    have a2 := totLen_slotSet_le_add (slotSet (stageBodyRegs x s) rCand (unaryWord (π₁ s))) rS1 (unaryWord (π₂ s))
    rw [lh_unaryWord] at a1 a2
    have h1 : totLen b2 ≤ lh x + 3 * s := by
      calc totLen b2 ≤ (lh x + s) + s + s :=
            a2.trans (add_le_add (a1.trans (add_le_add hTBody (pi₁_le_self s))) (pi₂_le_self s))
        _ = lh x + 3 * s := by rw [show (3 : V) = 1 + 1 + 1 by norm_num]; simp only [add_mul, one_mul]; ac_rfl
    have h2 := hZLin 3 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact h1.trans (by simpa [add_comm] using h2)
  -- 3. wClear rS1
  have hBClr := (levin_clear_sim hO rS1 b2 Z hWb2 hTb2Z).weaken
    (by simpa only [one_mul] using linear_wSimUnit_le_step (a := 1) (b := 1) (Z := Z) (by norm_num) (by norm_num))
  let b3 := slotSet (stageBodyRegs x s) rCand (unaryWord (π₁ s))
  have hB3Eq : slotSet b2 rS1 0 = b3 := by
    funext j; by_cases hj : j = rS1
    · rw [hj]; simp [b3, slotSet, hBlankBody6 rS1 (by decide)]
    · simp [b3, b2, slotSet, hj]
  rw [hB3Eq] at hBClr
  have hWb3 : AllWords b3 := allWords_slotSet hWBody (unaryWord_word _)
  have hTb3Z : totLen b3 ≤ Z := by
    have := totLen_slotSet_le_add (stageBodyRegs x s) rCand (unaryWord (π₁ s)); rw [lh_unaryWord] at this
    have h1 : totLen b3 ≤ lh x + 2 * s := by
      calc totLen b3 ≤ (lh x + s) + s := this.trans (add_le_add hTBody (pi₁_le_self s))
        _ = lh x + 2 * s := by rw [two_mul]; ac_rfl
    have h2 := hZLin 2 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact h1.trans (by simpa [add_comm] using h2)
  -- 4. wWordUnrank rCand rCandY rS0 rS1
  have hBUnr := (wWordUnrank_runV hO (rReg := rCand) (yReg := rCandY) (tmp := rS0) (flagReg := rS1)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 0 b3 (π₁ s) hWb3
    (by simp [b3, slotSet]) (by simp [b3, stageBodyRegs, initRegs, slotSet])
    (by simp [b3, slotSet, hBlankBody6 rS0 (by decide)])
    (by simp [b3, slotSet, hBlankBody6 rS1 (by decide)])).weaken (b2 := wSimStepB Z) (by
      have hPi1 : π₁ s ≤ Z := (pi₁_le_self s).trans hsZ
      have hULe : 6 * wUnit RUni ((RUni : V) * ((RUni : V) * (totLen b3 + 2 * π₁ s + 4) + π₁ s + 3)) ≤ wSimUnit Z := by
        dsimp only [wSimUnit, wPoly, RUni]
        have hM : totLen b3 ≤ 500 * Z + 2000 := hTb3Z.trans (levin_z_le_500Z Z)
        have hI : π₁ s ≤ 500 * Z + 2000 := hPi1.trans (levin_z_le_500Z Z)
        let bigN : V := (30 : V) * ((30 : V) * (500 * Z + 2000 + 4 * (500 * Z + 2000) + 8) + 4 * (500 * Z + 2000) + 8)
        have hWMono : wUnit 30 ((30 : V) * ((30 : V) * (totLen b3 + 2 * π₁ s + 4) + π₁ s + 3)) ≤
            wUnit 30 bigN :=
          wUnit_mono (Arithmetic.mul_le_mul_left (add_le_add (add_le_add
            (Arithmetic.mul_le_mul_left (add_le_add (add_le_add hM
              ((Arithmetic.mul_le_mul_left hI).trans (Arithmetic.mul_le_mul_right (by norm_num)))) (by norm_num)))
            (hI.trans (by rw [show (4 : V) = 1 + 3 by norm_num, add_mul, one_mul]; exact le_self_add))) (by norm_num)))
        calc 6 * wUnit 30 ((30 : V) * ((30 : V) * (totLen b3 + 2 * π₁ s + 4) + π₁ s + 3))
            ≤ 10 * wUnit 30 bigN := mul_le_mul_v (by norm_num) hWMono
          _ = 1 * (1 * (10 * wUnit 30 bigN)) := by rw [one_mul, one_mul]
          _ ≤ (500 * Z + 2000 + 5) * ((3 * (500 * Z + 2000) + 8) * (10 * wUnit 30 bigN)) :=
              mul_le_mul_v (le_trans (by norm_num) le_add_self)
                (mul_le_mul_v (le_trans (by norm_num) le_add_self) (le_refl _))
      dsimp only [wSimStepB]
      calc (π₁ s + 1) * ((π₁ s + 4) * (6 * wUnit RUni _))
          ≤ (Z + 1) * ((Z + 4) * wSimUnit Z) :=
            mul_le_mul_v (add_le_add_left hPi1 1) (mul_le_mul_v (add_le_add_left hPi1 4) hULe)
        _ = (Z + 1) * (Z + 4) * wSimUnit Z := (mul_assoc _ _ _).symm
        _ ≤ (10 * Z + 100) * (10 * Z + 100) * wSimUnit Z := Arithmetic.mul_le_mul_right (mul_le_mul_v
            (add_le_add (by rw [show (10 : V) = 1 + 9 by norm_num, add_mul, one_mul]; exact le_self_add) (by norm_num))
            (add_le_add (by rw [show (10 : V) = 1 + 9 by norm_num, add_mul, one_mul]; exact le_self_add) (by norm_num))))
  let b4 := slotSet (stageBodyRegs x s) rCandY yB
  have hB4Eq : slotSet (slotSet b3 rCand 0) rCandY (wordUnrankHFS (π₁ s)) = b4 := by
    funext j; by_cases j1 : j = rCandY
    · rw [j1]; simp [b4, yB, slotSet]
    · by_cases j2 : j = rCand
      · rw [j2]; simp [b4, stageBodyRegs, initRegs, slotSet, j1]
      · simp [b4, b3, slotSet, j1, j2]
  rw [hB4Eq] at hBUnr
  have hWb4 : AllWords b4 := allWords_slotSet hWBody hyBW
  have hTb4 : totLen b4 ≤ lh x + 2 * s := by
    have := totLen_slotSet_le_add (stageBodyRegs x s) rCandY yB
    calc totLen b4 ≤ (lh x + s) + s := this.trans (add_le_add hTBody hyBLen)
      _ = lh x + 2 * s := by rw [two_mul]; ac_rfl
  -- 5. wMakePairWord rX rCandY rPair rS0
  have hBPair := (wMakePairWord_runV hO (xReg := rX) (yReg := rCandY) (xyReg := rPair) (tmp := rS0)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 0 b4 hWb4
    (by simp [b4, slotSet, hBlankBody6 rS0 (by decide)])).weaken (b2 := wSimStepB Z) (by
      have hb4X : b4 rX = x := by simp [b4, stageBodyRegs, initRegs, slotSet]
      have hb4Y : b4 rCandY = yB := by simp [b4, slotSet]
      have hb4P : b4 rPair = 0 := by simp [b4, stageBodyRegs, initRegs, slotSet]
      rw [hb4P, hb4X, hb4Y, show lh (0 : V) = 0 by simp, zero_add]
      have hTb4Z : totLen b4 ≤ Z := hTb4.trans (by
        have := hZLin 2 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        simpa [add_comm] using this)
      refine le_trans (mul_le_mul_v (by
        calc 2 * lh x + lh yB + 5 ≤ 2 * Z + Z + 5 := add_le_add_left (add_le_add (Arithmetic.mul_le_mul_left hlxZ) (hyBLen.trans hsZ)) 5
          _ = 3 * Z + 5 := by rw [show (3 : V) = 2 + 1 by norm_num, add_mul, one_mul])
        (Arithmetic.mul_le_mul_left (wUnit_le_wSimUnit (by
          calc 6 * totLen b4 + 2 ≤ 6 * Z + 2 := add_le_add_left (Arithmetic.mul_le_mul_left hTb4Z) 2
            _ ≤ 500 * Z + 2000 := add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num))))) ?_
      rw [← mul_assoc (3 * Z + 5) 5, add_mul, mul_comm (3 * Z) 5, ← mul_assoc]; norm_num
      exact linear_wSimUnit_le_step (by norm_num) (by norm_num))
  let b5 := slotSet b4 rPair (pairWordHFS x yB)
  have hB5Eq : slotSet b4 rPair (pairWordHFS (b4 rX) (b4 rCandY)) = b5 := by
    simp [b5, b4, stageBodyRegs, initRegs, slotSet]
  rw [hB5Eq] at hBPair
  have hWb5 : AllWords b5 := allWords_slotSet hWb4 (pairWordHFS_word x yB)
  have hTb5 : totLen b5 ≤ 3 * lh x + 3 * s + 1 := by
    have := totLen_slotSet_le_add b4 rPair (pairWordHFS x yB)
    calc totLen b5 ≤ (lh x + 2 * s) + (2 * lh x + s + 1) := this.trans (add_le_add hTb4 hPairBLen)
      _ = 3 * lh x + 3 * s + 1 := by
          simp only [show (3 : V) = 1 + 2 by norm_num, add_mul, one_mul]; ac_rfl
  -- 6. wTryVerify vCode
  have hBVer := wTryVerify_runV hO vCode b5 x yB s Z hWb5
    (by simp [b5, b4, stageBodyRegs, initRegs, slotSet])
    (by simp [b5, b4, stageBodyRegs, slotSet])
    (by simp [b5, b4, slotSet]) (by simp [b5, slotSet])
    (fun j hj => by
      have hne1 : j ≠ rPair := fun h => by subst h; simp [rPair] at hj
      have hne2 : j ≠ rCandY := fun h => by subst h; simp [rCandY] at hj
      simp only [b5, b4, slotSet, hne1, hne2, ↓reduceIte, hBlankBody6 j hj])
    (by
      calc totLen b5 + 5 * (vCode : V) + 5 * s + 3 * lh (pairWordHFS x yB) + 20
          ≤ (3 * lh x + 3 * s + 1) + 5 * (vCode : V) + 5 * s + 3 * (2 * lh x + s + 1) + 20 :=
            add_le_add_left (add_le_add (add_le_add_left (add_le_add_left hTb5 _) _)
              (Arithmetic.mul_le_mul_left hPairBLen)) 20
        _ = 11 * s + 5 * (vCode : V) + 9 * lh x + 24 := by
            rw [mul_add, mul_add, ← mul_assoc 3 2, show (3 : V) * 2 = 6 by norm_num, mul_one,
              show (11 : V) = 3 + 5 + 3 by norm_num, show (9 : V) = 3 + 6 by norm_num,
              show (24 : V) = 1 + 3 + 20 by norm_num]; simp only [add_mul]; ac_rfl
        _ ≤ Z := hZLin 11 5 9 24 (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hBCombine : wSimStepB Z + (wSimStepB Z + (wSimStepB Z + (wSimStepB Z +
      (wSimStepB Z + (s + 6) * wSimStepB Z)))) = (s + 11) * wSimStepB Z := by
    have h5 : wSimStepB Z + (wSimStepB Z + (wSimStepB Z + (wSimStepB Z + wSimStepB Z))) = 5 * wSimStepB Z := by
      rw [show (5 : V) = 1 + (1 + (1 + (1 + 1))) by norm_num]; simp only [add_mul, one_mul]
    calc _ = (wSimStepB Z + (wSimStepB Z + (wSimStepB Z + (wSimStepB Z + wSimStepB Z)))) + (s + 6) * wSimStepB Z := by ac_rfl
      _ = 5 * wSimStepB Z + (s + 6) * wSimStepB Z := by rw [h5]
      _ = (s + 11) * wSimStepB Z := by rw [← add_mul, show (11 : V) = 5 + 6 by norm_num]; ac_rfl
  constructor
  · intro hAccB
    obtain ⟨regs', hW', hX', hTryB⟩ := hBVer.1 hAccB
    refine ⟨regs', hW', hX', ?_⟩
    dsimp only [wLevinSideB]
    exact (WRunV.seq_cont hBC1' (WRunV.seq_cont hBU (WRunV.seq_cont hBClr
      (WRunV.seq_cont hBUnr (WRunV.seq_cont hBPair hTryB))))).weaken (le_of_eq hBCombine)
  · intro hRejB
    have hTryB := hBVer.2 hRejB
    have hResetB : slotSet (slotSet b5 rPair 0) rCandY 0 = stageBodyRegs x s := by
      funext j; by_cases j1 : j = rCandY
      · rw [j1]; simp [stageBodyRegs, initRegs, slotSet]
      · by_cases j2 : j = rPair
        · rw [j2]; simp [stageBodyRegs, initRegs, slotSet, j1]
        · simp [b5, b4, slotSet, j1, j2]
    rw [hResetB] at hTryB
    dsimp only [wLevinSideB]
    exact (WRunV.seq_cont hBC1' (WRunV.seq_cont hBU (WRunV.seq_cont hBClr
      (WRunV.seq_cont hBUnr (WRunV.seq_cont hBPair hTryB))))).weaken (le_of_eq hBCombine)

/-- Exact `WRunV` specification of one outer stage `wLevinStage vCode`:
- If `¬StageAccepts hO vCode x s`, continues (`exit 0`) to `stageRegs x (s + 1)`.
- If `StageAccepts hO vCode x s`, halts accepting (`exit 1`) with a verified witness `y` in `rX`. -/
theorem wLevinStage_runV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (vCode : Nat) {x : V} (hx : Word x) (s : V) :
    let Z := stageScale vCode x s
    let B := (2 * s + 20) * (2 * s + 20) * wSimStepB Z
    (¬StageAccepts hO vCode x s →
      WRunV hO (wLevinStage vCode) 0 (stageBodyRegs x s) (stageRegs x (s + 1)) 0 B) ∧
    (StageAccepts hO vCode x s →
      ∃ (regs' : Fin RUni → V) (y : V),
        AllWords regs' ∧ regs' rX = y ∧ Word y ∧
        evalOracle OVal hO 0 (vCode : V) (pairWordHFS x y) s = 2 ∧
        WRunV hO (wLevinStage vCode) 0 (stageBodyRegs x s) regs' 1 B) := by
  classical
  ul_fast_pa V
  intro Z B
  have hUnitLeStep : wSimUnit Z ≤ wSimStepB Z := by
    simpa using linear_wSimUnit_le_step (a := 0) (b := 1) (Z := Z) (by norm_num) (by norm_num)
  have hZLin := stageScale_lin vCode x s
  obtain ⟨hWInit, hTInit, hWBody, hTBody, _⟩ := stageBody_props hx s
  have hTBodyZ : totLen (stageBodyRegs x s) ≤ Z := by
    have := hZLin 1 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    exact hTBody.trans (by simpa [add_comm] using this)
  have hSideA := wLevinSideA_runV hO vCode hx s
  have hSideB := wLevinSideB_runV hO vCode hx s
  let yB := wordUnrankHFS (π₁ s)
  have hyBW : Word yB := wordUnrankHFS_word _
  -- Final stage bound algebra: ((s + 1) * (2 * s + 15) + 3) + (s + 11) + 2 ≤ (2 * s + 20) * (2 * s + 20)
  have hStageBLe : (((s + 1) * (2 * s + 15) + 3) + ((s + 11) + 2)) * wSimStepB Z ≤ B := by
    dsimp only [B]; refine Arithmetic.mul_le_mul_right ?_
    have hL : (s + 1) * (2 * s + 15) + 3 + (s + 11 + 2) = 2 * s * s + 18 * s + 31 := by
      rw [add_mul s 1, mul_add s, one_mul, mul_comm s 15, show (18 : V) = 15 + 2 + 1 by norm_num,
        show (31 : V) = 15 + 3 + 11 + 2 by norm_num]
      simp only [add_mul, one_mul]; ac_rfl
    have hR : (2 * s + 20) * (2 * s + 20) = 4 * s * s + 80 * s + 400 := by
      rw [add_mul, mul_add (2 * s), mul_add 20, ← mul_assoc 20 2, show (20 : V) * 2 = 40 by norm_num,
        show (20 : V) * 20 = 400 by norm_num]
      calc (2 * s) * (2 * s) + (2 * s) * 20 + (40 * s + 400)
          = (2 * 2) * s * s + (40 + 40) * s + 400 := by
            have h1 : (2 * s) * (2 * s) = (2 * 2) * s * s := by ac_rfl
            have h2 : (2 * s) * 20 = 40 * s := by rw [mul_comm (2 * s) 20, ← mul_assoc]; norm_num
            rw [h1, h2, add_mul]; ac_rfl
        _ = 4 * s * s + 80 * s + 400 := by norm_num
    rw [hL, hR]
    exact add_le_add (add_le_add (Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_right (by norm_num)))
      (Arithmetic.mul_le_mul_right (by norm_num))) (by norm_num)
  constructor
  · intro hNotAcc
    have hNoA : ∀ cand ≤ s, ¬CandAccepts hO vCode x s cand := fun c hc h => hNotAcc (Or.inl ⟨c, hc, h⟩)
    have hNoB : ¬SideBAccepts hO vCode x s := fun h => hNotAcc (Or.inr h)
    have hRA := hSideA.2 hNoA
    have hRB := hSideB.2 hNoB
    have hPSt := (WRunV.push hO rStage true 0 (stageBodyRegs x s) hWBody).weaken
      ((levin_step_le_unit (hTBodyZ.trans (levin_z_le_500Z Z))).trans hUnitLeStep)
    have hEqSt : slotSet (stageBodyRegs x s) rStage (stageBodyRegs x s rStage ⁀' (if true then 1 else 0)) =
        stageBodyRegs x (s + 1) := by
      funext j; by_cases hj : j = rStage
      · rw [hj]; simp [stageBodyRegs, slotSet, unaryWord_succ]
      · simp only [stageBodyRegs, slotSet, hj, ↓reduceIte]
    rw [hEqSt] at hPSt
    have hWBody1 : AllWords (stageBodyRegs x (s + 1)) := allWords_slotSet hWInit (unaryWord_word _)
    have hTBody1Z : totLen (stageBodyRegs x (s + 1)) ≤ Z := by
      have := totLen_slotSet_le_add (initRegs RUni x) rStage (unaryWord (s + 1))
      rw [hTInit, lh_unaryWord] at this
      have h2 := hZLin 1 0 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      exact this.trans (by simpa [add_comm, add_left_comm, add_assoc] using h2)
    have hPLoop := (WRunV.push hO rLoop true 0 (stageBodyRegs x (s + 1)) hWBody1).weaken
      ((levin_step_le_unit (hTBody1Z.trans (levin_z_le_500Z Z))).trans hUnitLeStep)
    have hEqLp : slotSet (stageBodyRegs x (s + 1)) rLoop (stageBodyRegs x (s + 1) rLoop ⁀' (if true then 1 else 0)) =
        stageRegs x (s + 1) := by
      funext j; by_cases hj : j = rLoop
      · rw [hj]; simp [stageRegs, stageBodyRegs, initRegs, slotSet, unaryWord_one]
      · simp [stageRegs, stageBodyRegs, slotSet, hj]
    rw [hEqLp] at hPLoop
    dsimp only [wLevinStage]
    refine (WRunV.seq_cont hRA (WRunV.seq_cont hRB (WRunV.seq_cont hPSt hPLoop))).weaken ?_
    refine le_trans (le_of_eq ?_) hStageBLe
    rw [show (2 : V) = 1 + 1 by norm_num]; simp only [add_mul, one_mul]; rfl
  · intro hAcc
    by_cases hExA : ∃ cand ≤ s, CandAccepts hO vCode x s cand
    · obtain ⟨regs', y, hW', hX', hyW, hVerEq, hRunA⟩ := hSideA.1 hExA
      refine ⟨regs', y, hW', hX', hyW, hVerEq, ?_⟩
      dsimp only [wLevinStage]
      refine (WRunV.seq_halt (by decide) hRunA).weaken ?_
      exact (Arithmetic.mul_le_mul_right le_self_add).trans hStageBLe
    · have hNoA : ∀ cand ≤ s, ¬CandAccepts hO vCode x s cand := fun c hc h => hExA ⟨c, hc, h⟩
      have hAccB : SideBAccepts hO vCode x s := by
        rcases hAcc with hA | hB
        · exact absurd hA hExA
        · exact hB
      have hRA := hSideA.2 hNoA
      obtain ⟨regs', hW', hX', hRunB⟩ := hSideB.1 hAccB
      refine ⟨regs', yB, hW', hX', hyBW, hAccB, ?_⟩
      dsimp only [wLevinStage]
      refine (WRunV.seq_cont hRA (WRunV.seq_halt (by decide) hRunB)).weaken ?_
      refine le_trans ?_ hStageBLe
      rw [← add_mul]; exact Arithmetic.mul_le_mul_right (add_le_add_right le_self_add _)

/-! ## Section 3: Outer-Loop Induction & Exported Universality Theorems -/

/-- Coarse monotone time envelope `outerTimeBound vCode x k` bounding total physical transitions
of `uTMTFNPCode vCode` from start through stage `k`. -/
noncomputable def outerTimeBound (vCode : Nat) (x k : V) : V :=
  (k + 2) * ((2 * k + 20) * (2 * k + 20) * wSimStepB (stageScale vCode x k))

private theorem outerTimeBound_mono (vCode : Nat) (x : V) {a b : V} (hab : a ≤ b) :
    outerTimeBound vCode x a ≤ outerTimeBound vCode x b := by
  ul_fast_pa V
  dsimp only [outerTimeBound, stageScale, wSimStepB, wSimUnit, wPoly, wUnit]
  have hZ : 20 * (a + (vCode : V) + lh x + 20) ≤ 20 * (b + (vCode : V) + lh x + 20) :=
    Arithmetic.mul_le_mul_left (add_le_add_left (add_le_add_left (add_le_add_left hab _) _) 20)
  have hM : 500 * (20 * (a + (vCode : V) + lh x + 20)) + 2000 ≤
      500 * (20 * (b + (vCode : V) + lh x + 20)) + 2000 :=
    add_le_add_left (Arithmetic.mul_le_mul_left hZ) 2000
  have hU : wUnit RUni ((RUni : V) * ((RUni : V) * (500 * (20 * (a + (vCode : V) + lh x + 20)) + 2000 +
      4 * (500 * (20 * (a + (vCode : V) + lh x + 20)) + 2000) + 8) +
      4 * (500 * (20 * (a + (vCode : V) + lh x + 20)) + 2000) + 8)) ≤
      wUnit RUni ((RUni : V) * ((RUni : V) * (500 * (20 * (b + (vCode : V) + lh x + 20)) + 2000 +
      4 * (500 * (20 * (b + (vCode : V) + lh x + 20)) + 2000) + 8) +
      4 * (500 * (20 * (b + (vCode : V) + lh x + 20)) + 2000) + 8)) :=
    wUnit_mono (Arithmetic.mul_le_mul_left (add_le_add_left (add_le_add
      (Arithmetic.mul_le_mul_left (add_le_add_left (add_le_add hM (Arithmetic.mul_le_mul_left hM)) 8))
      (Arithmetic.mul_le_mul_left hM)) 8))
  have hW : wSimStepB (stageScale vCode x a) ≤ wSimStepB (stageScale vCode x b) := by
    dsimp only [wSimStepB, wSimUnit, wPoly]
    exact mul_le_mul_v
      (mul_le_mul_v (add_le_add_left (Arithmetic.mul_le_mul_left hZ) 100)
        (add_le_add_left (Arithmetic.mul_le_mul_left hZ) 100))
      (mul_le_mul_v (add_le_add_left hM 5) (mul_le_mul_v
        (add_le_add_left (Arithmetic.mul_le_mul_left hM) 8) (Arithmetic.mul_le_mul_left hU)))
  exact mul_le_mul_v (add_le_add_left hab 2) (mul_le_mul_v
    (mul_le_mul_v (add_le_add_left (Arithmetic.mul_le_mul_left hab) 20)
      (add_le_add_left (Arithmetic.mul_le_mul_left hab) 20)) hW)

private theorem outerTimeBound_step (vCode : Nat) (x k : V) :
    outerTimeBound vCode x k + (wSimStepB (stageScale vCode x k) +
      (2 * k + 20) * (2 * k + 20) * wSimStepB (stageScale vCode x k)) ≤
      outerTimeBound vCode x (k + 1) := by
  ul_fast_pa V
  let Zk := stageScale vCode x k
  let Zk1 := stageScale vCode x (k + 1)
  have hMonoW : (2 * k + 20) * (2 * k + 20) * wSimStepB Zk ≤
      (2 * (k + 1) + 20) * (2 * (k + 1) + 20) * wSimStepB Zk1 := by
    have h1 := outerTimeBound_mono vCode x (le_self_add : k ≤ k + 1)
    -- Direct monotonicity without outer factor
    have hZ : Zk ≤ Zk1 := Arithmetic.mul_le_mul_left (add_le_add_left (add_le_add_left (add_le_add_left le_self_add _) _) 20)
    have hM : 500 * Zk + 2000 ≤ 500 * Zk1 + 2000 := add_le_add_left (Arithmetic.mul_le_mul_left hZ) 2000
    have hW : wSimStepB Zk ≤ wSimStepB Zk1 := by
      dsimp only [wSimStepB, wSimUnit, wPoly]
      exact mul_le_mul_v
        (mul_le_mul_v (add_le_add_left (Arithmetic.mul_le_mul_left hZ) 100)
          (add_le_add_left (Arithmetic.mul_le_mul_left hZ) 100))
        (mul_le_mul_v (add_le_add_left hM 5) (mul_le_mul_v
          (add_le_add_left (Arithmetic.mul_le_mul_left hM) 8)
          (Arithmetic.mul_le_mul_left (wUnit_mono (Arithmetic.mul_le_mul_left (add_le_add_left (add_le_add
            (Arithmetic.mul_le_mul_left (add_le_add_left (add_le_add hM (Arithmetic.mul_le_mul_left hM)) 8))
            (Arithmetic.mul_le_mul_left hM)) 8))))))
    exact mul_le_mul_v (mul_le_mul_v (add_le_add_left (Arithmetic.mul_le_mul_left le_self_add) 20)
      (add_le_add_left (Arithmetic.mul_le_mul_left le_self_add) 20)) hW
  have hSub2 : wSimStepB Zk + (2 * k + 20) * (2 * k + 20) * wSimStepB Zk ≤
      (2 * (k + 1) + 20) * (2 * (k + 1) + 20) * wSimStepB Zk1 := by
    have h1 : 1 + (2 * k + 20) * (2 * k + 20) ≤ (2 * (k + 1) + 20) * (2 * (k + 1) + 20) := by
      have h2 : 2 * (k + 1) + 20 = (2 * k + 20) + 2 := by rw [mul_add, mul_one]; ac_rfl
      conv_rhs => rw [h2, add_mul (2 * k + 20) 2, mul_add (2 * k + 20), mul_add 2]
      calc 1 + (2 * k + 20) * (2 * k + 20) ≤ (2 * k + 20) * (2 * k + 20) + 4 := by
            rw [add_comm]; exact add_le_add_right (by norm_num) _
        _ ≤ (2 * k + 20) * (2 * k + 20) + (2 * k + 20) * 2 + (2 * (2 * k + 20) + 2 * 2) := by
            rw [show (4 : V) = 2 * 2 by norm_num]
            have hA : (2 * k + 20) * (2 * k + 20) + 2 * 2 ≤
                (2 * k + 20) * (2 * k + 20) + (2 * (2 * k + 20) + 2 * 2) := add_le_add_right le_add_self _
            have hB : (2 * k + 20) * (2 * k + 20) + (2 * (2 * k + 20) + 2 * 2) ≤
                ((2 * k + 20) * (2 * k + 20) + (2 * k + 20) * 2) + (2 * (2 * k + 20) + 2 * 2) :=
              add_le_add_left le_self_add _
            exact hA.trans hB
    have hW : wSimStepB Zk ≤ wSimStepB Zk1 := by
      have hZ : Zk ≤ Zk1 := Arithmetic.mul_le_mul_left (add_le_add_left (add_le_add_left (add_le_add_left le_self_add _) _) 20)
      have hM : 500 * Zk + 2000 ≤ 500 * Zk1 + 2000 := add_le_add_left (Arithmetic.mul_le_mul_left hZ) 2000
      dsimp only [wSimStepB, wSimUnit, wPoly]
      exact mul_le_mul_v
        (mul_le_mul_v (add_le_add_left (Arithmetic.mul_le_mul_left hZ) 100)
          (add_le_add_left (Arithmetic.mul_le_mul_left hZ) 100))
        (mul_le_mul_v (add_le_add_left hM 5) (mul_le_mul_v
          (add_le_add_left (Arithmetic.mul_le_mul_left hM) 8)
          (Arithmetic.mul_le_mul_left (wUnit_mono (Arithmetic.mul_le_mul_left (add_le_add_left (add_le_add
            (Arithmetic.mul_le_mul_left (add_le_add_left (add_le_add hM (Arithmetic.mul_le_mul_left hM)) 8))
            (Arithmetic.mul_le_mul_left hM)) 8))))))
    calc wSimStepB Zk + (2 * k + 20) * (2 * k + 20) * wSimStepB Zk
        = (1 + (2 * k + 20) * (2 * k + 20)) * wSimStepB Zk := by rw [add_mul 1, one_mul]
      _ ≤ (2 * (k + 1) + 20) * (2 * (k + 1) + 20) * wSimStepB Zk1 := mul_le_mul_v h1 hW
  dsimp only [outerTimeBound]
  calc (k + 2) * ((2 * k + 20) * (2 * k + 20) * wSimStepB Zk) +
        (wSimStepB Zk + (2 * k + 20) * (2 * k + 20) * wSimStepB Zk)
      ≤ (k + 2) * ((2 * (k + 1) + 20) * (2 * (k + 1) + 20) * wSimStepB Zk1) +
        1 * ((2 * (k + 1) + 20) * (2 * (k + 1) + 20) * wSimStepB Zk1) := by
          rw [one_mul]; exact add_le_add (Arithmetic.mul_le_mul_left hMonoW) hSub2
    _ = ((k + 1) + 2) * ((2 * (k + 1) + 20) * (2 * (k + 1) + 20) * wSimStepB Zk1) := by
          rw [← add_mul]; congr 1; ac_rfl

/-- Parametric installation decomposition for a top-level program of the form
`WProg.seq (.push r true) (.whilePop r b0 b1)`, avoiding any concrete reduction of `b0` or `b1`. -/
private theorem compileWProgTop_seq_whilePop_parts {R : Nat} (r : Fin R) (b0 b1 : WProg R) :
    let P := WProg.seq (.push r true) (.whilePop r b0 b1)
    let p := compileWProgTop P
    let B := (initSlotsBlock R).seq (compileWProg P)
    let qLoop := (initSlotsBlock R).len + (compileWProg (.push r true)).len
    OInstalled (initSlotsBlock R) p 0 (oExits1 (initSlotsBlock R).len) ∧
    OInstalled (compileWProg (.push r true)) p (initSlotsBlock R).len
      (oExits3 qLoop B.len (B.len + 1)) ∧
    OInstalled (popHeadBlock R r) p qLoop
      (oExits3 (B.len + 1)
        (qLoop + (popHeadBlock R r).len)
        (qLoop + (popHeadBlock R r).len + (compileWProg b0).len)) ∧
    OInstalled (compileWProg b1) p
      (qLoop + (popHeadBlock R r).len + (compileWProg b0).len)
      (oExits3 qLoop B.len (B.len + 1)) := by
  intro P p B qLoop
  have hInit : OInstalled (initSlotsBlock R) p 0
      (oExits1 (oEntry (compileWProg P) (initSlotsBlock R).len (oExits3 (B.len + 1) B.len (B.len + 1)))) := by
    simpa only [Nat.zero_add] using (compileWProgTop_installed P).seq_left (Or.inl (by decide))
  rw [oEntry_pos (compileWProg_len_pos P)] at hInit
  have hBody : OInstalled ((compileWProg (.push r true)).seq3Pass (compileWProg (.whilePop r b0 b1)))
      p (initSlotsBlock R).len (oExits3 (B.len + 1) B.len (B.len + 1)) :=
    compileWProgTop_body_installed P
  obtain ⟨hPush0, hLoop⟩ := OInstalled.seq3Pass_parts hBody
  have hPush : OInstalled (compileWProg (.push r true)) p (initSlotsBlock R).len
      (oExits3 qLoop B.len (B.len + 1)) := by
    simpa only [qLoop, oEntry_pos (compileWProg_len_pos (.whilePop r b0 b1)), oExits3_1, oExits3_2] using hPush0
  have hHeadPos : 0 < (popHeadBlock R r).len := by
    simp only [popHeadBlock, OBlock.seq, OBlock.seq3, OBlock.atom_len, OBlock.branchW_len]; omega
  obtain ⟨hHead0, _, hBody1⟩ := hLoop.loop3_parts hHeadPos
  have hHead : OInstalled (popHeadBlock R r) p qLoop
      (oExits3 (B.len + 1)
        (qLoop + (popHeadBlock R r).len)
        (qLoop + (popHeadBlock R r).len + (compileWProg b0).len)) := by
    simpa only [oExits3_0, oEntry_pos (compileWProg_len_pos b0), oEntry_pos (compileWProg_len_pos b1)] using hHead0
  exact ⟨hInit, hPush, hHead, hBody1⟩

private def outerBoundDef : ArithmeticSemisentence 4 :=
  “B k vC lxV. ∃ Z M U W h t20,
    t20 = 2 * 10 ∧ h = 10 * 10 ∧
    Z = t20 * (k + vC + lxV + t20) ∧
    M = 5 * h * Z + t20 * h ∧
    U = 10 * (3 * 10 * (3 * 10 * (M + 4 * M + 8) + 4 * M + 8)) + (3 * h + 10) ∧
    W = (10 * Z + h) * (10 * Z + h) * ((M + 5) * ((3 * M + 8) * (10 * U))) ∧
    B = (k + 2) * ((2 * k + t20) * (2 * k + t20) * W)”

private theorem outerBoundDef_eval (vCode : Nat) (x B0 k : V) :
    outerBoundDef.Evalb ![B0, k, (vCode : V), lh x] ↔ B0 = outerTimeBound vCode x k := by
  ul_fast_pa V
  have hEq :
      let t20 : V := 2 * 10
      let h : V := 10 * 10
      let Z : V := t20 * (k + (vCode : V) + lh x + t20)
      let M : V := 5 * h * Z + t20 * h
      let U : V := 10 * (3 * 10 * (3 * 10 * (M + 4 * M + 8) + 4 * M + 8)) + (3 * h + 10)
      let W : V := (10 * Z + h) * (10 * Z + h) * ((M + 5) * ((3 * M + 8) * (10 * U)))
      (k + 2) * ((2 * k + t20) * (2 * k + t20) * W) = outerTimeBound vCode x k := by
    dsimp only [outerTimeBound, stageScale, wSimStepB, wSimUnit, wPoly, wUnit, RUni]
    simp only [Nat.cast_ofNat]
    have h20 : (2 : V) * 10 = 20 := by norm_num
    have h30 : (3 : V) * 10 = 30 := by norm_num
    have h100 : (10 : V) * 10 = 100 := by norm_num
    have h500 : (5 : V) * (10 * 10) = 500 := by norm_num
    have h2000 : (2 : V) * 10 * (10 * 10) = 2000 := by norm_num
    have h310 : (3 : V) * (10 * 10) + 10 = 10 * 30 + 10 := by norm_num
    rw [h500, h2000, h310, h30, h100, h20, ← add_assoc]
  ul_evalb_simp [outerBoundDef]; exact ⟨fun h => h.trans hEq, fun h => h.trans hEq.symm⟩

private def stageRegsDef : ArithmeticSemisentence 3 :=
  “r2 k initV. ∃ uK u1 r1, !unaryWordDef.val uK k ∧ !unaryWordDef.val u1 1 ∧
    !(vecSetDef RUni rStage).val r1 initV uK ∧ !(vecSetDef RUni rLoop).val r2 r1 u1”

private theorem stageRegsDef_eval (x r2 k : V) :
    stageRegsDef.Evalb ![r2, k, packRegs RUni (initRegs RUni x)] ↔
      r2 = packRegs RUni (stageRegs x k) := by
  ul_fast_pa V
  ul_evalb_simp [stageRegsDef, vecSetDef_eval, unpackRegs_packRegs, stageRegs]

private def outerReachPhi (OValDef : 𝚺ᴬ₁.Semisentence 3) : ArithmeticSemisentence 8 :=
  “k nV vC xV lxV qL codeV initV. k ≤ nV → ∃ tailW ql qr tr T B r2 sOut,
    !PhysicalTMWordVM.allBlankDef tailW ∧ !PhysicalTMWordVM.allBlankDef ql ∧
    !PhysicalTMWordVM.allBlankDef qr ∧ k ≤ T ∧
    !outerBoundDef B k vC lxV ∧ T ≤ B ∧ !stageRegsDef r2 k initV ∧
    !(wStateVecDef RUni).val sOut qL r2 0 tailW ql qr tr ∧
    !(execOracleBlueprint OValDef).resultDef.val sOut T codeV xV 0”

private theorem outerReachPhi_eval {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (vCode : Nat) (x n qL codeV k : V) :
    (outerReachPhi OValDef).Evalb ![k, n, (vCode : V), x, lh x, qL, codeV,
        packRegs RUni (initRegs RUni x)] ↔
      (k ≤ n → ∃ tailW ql qr tr T : V,
        AllBlank tailW ∧ AllBlank ql ∧ AllBlank qr ∧
        k ≤ T ∧ T ≤ outerTimeBound vCode x k ∧
        execOracle OVal hO 0 codeV x T =
          WState qL (stageRegs x k) 0 tailW ql qr tr) := by
  ul_fast_pa V
  have hEx : ∀ r t0 : V, (execOracleBlueprint OValDef).resultDef.val.Evalb
      ![r, t0, codeV, x, 0] ↔ r = execOracle OVal hO 0 codeV x t0 := fun r t0 => by
    have h := (execOracleConstruction OVal OValDef hO).result_defined_iff ![r, t0, codeV, x, 0]
    have hf : (fun i : Fin 3 => (![r, t0, codeV, x, 0] : Fin 5 → V) i.succ.succ) = ![codeV, x, 0] :=
      funext fun ⟨i, hi⟩ => match i with
        | 0 | 1 | 2 => rfl
        | _ + 3 => absurd hi (by omega)
    rw [hf] at h
    simpa only [execOracle, Matrix.cons_val_zero, Matrix.cons_val_one] using h
  have hAB : ∀ s : V, PhysicalTMWordVM.allBlankDef.Evalb ![s] ↔ AllBlank s :=
    fun s => allBlankDef_eval s
  have hRaw : (outerReachPhi OValDef).Evalb ![k, n, (vCode : V), x, lh x, qL, codeV,
      packRegs RUni (initRegs RUni x)] ↔
      (k ≤ n → ∃ tailW ql qr tr T B r2 sOut : V,
        AllBlank tailW ∧ AllBlank ql ∧ AllBlank qr ∧ k ≤ T ∧
        B = outerTimeBound vCode x k ∧ T ≤ B ∧ r2 = packRegs RUni (stageRegs x k) ∧
        sOut = WState qL (unpackRegs RUni r2) 0 tailW ql qr tr ∧
        sOut = execOracle OVal hO 0 codeV x T) := by
    simp only [outerReachPhi, Semiformula.Evalb, Function.comp_apply, Nat.succ_eq_add_one, Nat.reduceAdd,
      Fin.isValue, Fin.Fin1.eq_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Fin.succ_two_eq_three, ul_fin_succ_3, ul_fin_succ_4, ul_fin_succ_5, ul_fin_succ_6,
      ul_fin_succ_7, ul_fin_succ_8, ul_fin_succ_9, ul_fin_succ_10, ul_fin_succ_11,
      ul_fin_succ_12, ul_fin_succ_13, ul_fin_succ_14, ul_fin_succ_15, ul_fin_succ_16,
      ul_fin_succ_17,
      Semiformula.eval_ex, Semiformula.eval_substs, Semiformula.eval_operator, Semiformula.eval_rel,
      LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_imply,
      LogicalConnective.Prop.and_eq, LogicalConnective.Prop.arrow_eq,
      Semiterm.val_bvar, Semiterm.val_operator, ul_op_num_val,
      Matrix.comp₀, Matrix.comp₁, Matrix.comp₂, Matrix.comp₃, Matrix.comp₄,
      ul_comp₅, ul_comp₆, ul_comp₇, ul_comp₈,
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_app_two,
      Matrix.cons_app_three, Matrix.cons_app_four, Matrix.cons_app_five, Matrix.cons_app_six,
      Matrix.cons_app_seven, Matrix.cons_app_eight, Language.TermRec.Construction.cons_app_9,
      ul_cons_app_10, ul_cons_app_11, ul_cons_app_12, ul_cons_app_13,
      ul_cons_app_14, ul_cons_app_15, ul_cons_app_16, ul_cons_app_17, ul_cons_app_18,
      Tarski.Structure.LE.le, ORingStructure.zero_eq_zero,
      hAB, outerBoundDef_eval vCode x, stageRegsDef_eval x, wStateVecDef_eval, hEx]
  rw [hRaw]
  constructor
  · intro h hk
    obtain ⟨tailW, ql, qr, tr, T, B, r2, sOut, ht, hql, hqr, hle1, rfl, hle2, rfl, hS1, hS2⟩ := h hk
    rw [unpackRegs_packRegs] at hS1
    exact ⟨tailW, ql, qr, tr, T, ht, hql, hqr, hle1, hle2, hS2.symm.trans hS1⟩
  · intro h hk
    obtain ⟨tailW, ql, qr, tr, T, ht, hql, hqr, hle1, hle2, hEq⟩ := h hk
    exact ⟨tailW, ql, qr, tr, T, outerTimeBound vCode x k, packRegs RUni (stageRegs x k),
      execOracle OVal hO 0 codeV x T,
      ht, hql, hqr, hle1, rfl, hle2, rfl, by rw [unpackRegs_packRegs]; exact hEq, rfl⟩

/-- Outer-loop reachability theorem: if no stage `s < n` accepts, then `uTMTFNPCode vCode` reaches
the top of the outer loop at stage `n` at some physical transition time `T` satisfying
`n ≤ T ≤ outerTimeBound vCode x n`. -/
private theorem uTMTFNP_outer_reach {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (vCode : Nat) {x : V} (hx : Word x) (n : V)
    (hNo : ∀ s < n, ¬StageAccepts hO vCode x s) :
    let qLoop : Nat := (initSlotsBlock RUni).len + (compileWProg (.push rLoop true)).len
    ∃ tailW ql qr tr T : V,
      AllBlank tailW ∧ AllBlank ql ∧ AllBlank qr ∧
      n ≤ T ∧ T ≤ outerTimeBound vCode x n ∧
      execOracle OVal hO 0 (uTMTFNPCode vCode : V) x T =
        WState (qLoop : V) (stageRegs x n) 0 tailW ql qr tr := by
  ul_fast_pa V
  intro qLoop
  let P := WProg.seq (.push rLoop true) (.whilePop rLoop (wLevinStage vCode) (wLevinStage vCode))
  let p := compileWProgTop P
  let B := (initSlotsBlock RUni).seq (compileWProg P)
  obtain ⟨hInitInst, hPushInst, hHeadInst, hBody1Inst⟩ :=
    compileWProgTop_seq_whilePop_parts rLoop (wLevinStage vCode) (wLevinStage vCode)
  have hCodeEq : (uTMTFNPCode vCode : V) = ((Encodable.encode p : Nat) : V) :=
    congrArg (fun n : Nat => (n : V)) (congrArg compileWProgCode (rfl : uTMTFNPProg vCode = P))
  -- Base case k = 0
  have hBase : ∃ tailW ql qr tr T : V,
      AllBlank tailW ∧ AllBlank ql ∧ AllBlank qr ∧ 0 ≤ T ∧ T ≤ outerTimeBound vCode x 0 ∧
      execOracle OVal hO 0 (uTMTFNPCode vCode : V) x T =
        WState (qLoop : V) (stageRegs x 0) 0 tailW ql qr tr := by
    obtain ⟨tailW, htW, hRunInit⟩ := initSlotsBlock_execV hO (by decide : 0 < RUni) hInitInst 0 x hx
    have hWInit : AllWords (initRegs RUni x) := fun j => by unfold initRegs; split_ifs; exact hx; exact word_zero
    have hTInit : totLen (initRegs RUni x) ≤ lh x := by
      have hS : ∀ m i : Nat, i + m ≤ RUni →
          slotSum RUni (initRegs RUni x) i m = if i = 0 ∧ 0 < m then lh x else 0 := by
        intro m; induction m with
        | zero => intro i _; simp [slotSum]
        | succ m ih =>
          intro i him; have hi : i < RUni := by omega
          simp only [slotSum, hi, ↓reduceDIte, ih (i + 1) (by omega)]
          by_cases hi0 : i = 0
          · subst hi0; simp [initRegs]
          · simp [initRegs, hi0]
      exact le_of_eq (by simpa [totLen] using hS RUni 0 (by omega))
    have hPush := WRunV.push hO rLoop true 0 (initRegs RUni x) hWInit
    obtain ⟨tailW', ql', qr', tr', dt, htW', hql', hqr', _, hdt, hRunPush⟩ :=
      hPush p (initSlotsBlock RUni).len _ hPushInst 0 tailW 0 0 0
        ⟨allBlank_zero, htW, allBlank_zero, allBlank_zero⟩
    have hEq0 : slotSet (initRegs RUni x) rLoop (initRegs RUni x rLoop ⁀' (if true then 1 else 0)) = stageRegs x 0 := by
      funext j; by_cases j1 : j = rLoop
      · rw [j1]; simp [stageRegs, initRegs, slotSet, unaryWord_one]
      · by_cases j2 : j = rStage
        · rw [j2]; simp [stageRegs, initRegs, slotSet, j1]
        · have j2' : j ≠ 1 := j2
          simp [stageRegs, slotSet, j1, j2, j2']
    rw [hEq0] at hRunPush
    have hInit' : execOracle OVal hO 0 (uTMTFNPCode vCode : V) x (2 * lh x + 2 * (RUni : V) + 5) =
        WState ((initSlotsBlock RUni).len : V) (initRegs RUni x) 0 tailW 0 0 0 := by
      rw [hCodeEq]; simpa only [oExits1_0] using hRunInit
    have hAt : execOracle OVal hO 0 (uTMTFNPCode vCode : V) x ((2 * lh x + 2 * (RUni : V) + 5) + dt) =
        WState (qLoop : V) (stageRegs x 0) 0 tailW' ql' qr' tr' := by
      rw [execOracle_eq_runOracle, runOracle_add, ← execOracle_eq_runOracle, hInit', hCodeEq]
      simpa only [oExits3_0] using hRunPush
    refine ⟨tailW', ql', qr', tr', (2 * lh x + 2 * (RUni : V) + 5) + dt, htW', hql', hqr',
      Arithmetic.zero_le _, ?_, hAt⟩
    let Z0 := stageScale vCode x 0
    have hlxZ0 : lh x ≤ Z0 := by
      dsimp only [Z0, stageScale]; rw [mul_add, mul_add, mul_add]
      have h1 : lh x ≤ 20 * lh x := by rw [show (20 : V) = 1 + 19 by norm_num, add_mul, one_mul]; exact le_self_add
      exact (h1.trans le_add_self).trans le_self_add
    have hP1 : 2 * lh x + 2 * (RUni : V) + 5 ≤ wSimUnit Z0 := by
      refine le_trans ?_ (levin_step_le_unit (hlxZ0.trans (levin_z_le_500Z Z0)))
      exact add_le_add (add_le_add (Arithmetic.mul_le_mul_right (by norm_num))
        (Arithmetic.mul_le_mul_right (by norm_num))) (by norm_num)
    have hP2 : dt ≤ wSimUnit Z0 := hdt.trans (levin_step_le_unit ((hTInit.trans hlxZ0).trans (levin_z_le_500Z Z0)))
    have hU2 : wSimUnit Z0 + wSimUnit Z0 ≤ outerTimeBound vCode x 0 := by
      dsimp only [outerTimeBound, wSimStepB]
      have h1 : 2 ≤ (0 + 2 : V) * ((2 * 0 + 20) * (2 * 0 + 20) * ((10 * Z0 + 100) * (10 * Z0 + 100))) := by
        rw [zero_add, mul_zero, zero_add]
        have hA : (1 : V) ≤ 20 * 20 * ((10 * Z0 + 100) * (10 * Z0 + 100)) :=
          le_trans (by norm_num) (mul_le_mul_v (le_refl _) (mul_le_mul_v (le_add_self (a := 100)) (le_add_self (a := 100))))
        simpa [mul_one] using Arithmetic.mul_le_mul_left (a := (2 : V)) hA
      rw [← two_mul]; calc 2 * wSimUnit Z0 ≤ _ * wSimUnit Z0 := Arithmetic.mul_le_mul_right h1
        _ = (0 + 2) * ((2 * 0 + 20) * (2 * 0 + 20) * ((10 * Z0 + 100) * (10 * Z0 + 100) * wSimUnit Z0)) := by ac_rfl
    exact (add_le_add hP1 hP2).trans hU2
  have hInd : ∀ k : V, k ≤ n → ∃ tailW ql qr tr T : V,
      AllBlank tailW ∧ AllBlank ql ∧ AllBlank qr ∧
      k ≤ T ∧ T ≤ outerTimeBound vCode x k ∧
      execOracle OVal hO 0 (uTMTFNPCode vCode : V) x T =
        WState (qLoop : V) (stageRegs x k) 0 tailW ql qr tr :=
    pa_ind_param (outerReachPhi OValDef) ![n, (vCode : V), x, lh x, (qLoop : V), (uTMTFNPCode vCode : V),
      packRegs RUni (initRegs RUni x)]
      (fun k => k ≤ n → ∃ tailW ql qr tr T : V,
        AllBlank tailW ∧ AllBlank ql ∧ AllBlank qr ∧
        k ≤ T ∧ T ≤ outerTimeBound vCode x k ∧
        execOracle OVal hO 0 (uTMTFNPCode vCode : V) x T =
          WState (qLoop : V) (stageRegs x k) 0 tailW ql qr tr)
      (fun k => (outerReachPhi_eval hO vCode x n (qLoop : V) (uTMTFNPCode vCode : V) k).symm)
      (fun _ => hBase)
      (fun k ih hk1 => by
        have hk : k < n := lt_of_lt_of_le (lt_add_one k) hk1
        obtain ⟨tailW, ql, qr, tr, T, htW, hql, hqr, hkT, hTB, hAt⟩ := ih (le_of_lt hk)
        have hWInit : AllWords (initRegs RUni x) := fun j => by unfold initRegs; split_ifs; exact hx; exact word_zero
        have hWSt : AllWords (stageRegs x k) := allWords_slotSet (allWords_slotSet hWInit (unaryWord_word _)) (unaryWord_word _)
        obtain ⟨t1, q1, dt1, ht1, hq1, _, hdt1, hr1⟩ :=
          (popHeadBlock_execV hO rLoop hHeadInst 0 (stageRegs x k) 0 tailW ql qr tr hWSt
            ⟨allBlank_zero, htW, hql, hqr⟩).2 0 1 word_zero (Or.inr rfl)
            (by simp [stageRegs, slotSet, unaryWord_one])
        have hPopEq : slotSet (stageRegs x k) rLoop 0 = stageBodyRegs x k := by
          funext j; by_cases hj : j = rLoop
          · rw [hj]; simp [stageBodyRegs, initRegs, slotSet]
          · simp [stageRegs, stageBodyRegs, slotSet, hj]
        rw [hPopEq] at hr1
        have hStage := (wLevinStage_runV hO vCode hx k).1 (hNo k hk)
        obtain ⟨t2, ql2, q2, tr2, dt2, ht2, hql2, hq2, h1dt2, hdt2, hr2⟩ :=
          hStage p _ _ hBody1Inst 0 t1 ql q1 tr ⟨allBlank_zero, ht1, hql, hq1⟩
        simp only [oExits3_0] at hr2
        simp only [oExits3_2, Arithmetic.one_ne_zero, ↓reduceIte] at hr1
        have hAt' : execOracle OVal hO 0 (uTMTFNPCode vCode : V) x (T + (dt1 + dt2)) =
            WState (qLoop : V) (stageRegs x (k + 1)) 0 t2 ql2 q2 tr2 := by
          rw [execOracle_eq_runOracle, runOracle_add, ← execOracle_eq_runOracle, hAt, hCodeEq]
          rw [runOracle_add, hr1, hr2]
        have hTkZ : totLen (stageRegs x k) ≤ stageScale vCode x k := by
          have hTInit : totLen (initRegs RUni x) = lh x := by
            have hS : ∀ m i : Nat, i + m ≤ RUni →
                slotSum RUni (initRegs RUni x) i m = if i = 0 ∧ 0 < m then lh x else 0 := by
              intro m; induction m with
              | zero => intro i _; simp [slotSum]
              | succ m ih =>
                intro i him; have hi : i < RUni := by omega
                simp only [slotSum, hi, ↓reduceDIte, ih (i + 1) (by omega)]
                by_cases hi0 : i = 0
                · subst hi0; simp [initRegs]
                · simp [initRegs, hi0]
            simpa [totLen] using hS RUni 0 (by omega)
          have a1 := totLen_slotSet_le_add (initRegs RUni x) rStage (unaryWord k)
          have a2 := totLen_slotSet_le_add (slotSet (initRegs RUni x) rStage (unaryWord k)) rLoop (unaryWord 1)
          rw [hTInit, lh_unaryWord] at a1; rw [lh_unaryWord] at a2
          dsimp only [stageScale]; rw [mul_add, mul_add, mul_add]
          have hk20 : k ≤ 20 * k := by rw [show (20 : V) = 1 + 19 by norm_num, add_mul, one_mul]; exact le_self_add
          have hx20 : lh x ≤ 20 * lh x := by rw [show (20 : V) = 1 + 19 by norm_num, add_mul, one_mul]; exact le_self_add
          calc totLen (stageRegs x k) ≤ lh x + k + 1 := a2.trans (add_le_add_left a1 1)
            _ = k + lh x + 1 := by ac_rfl
            _ ≤ (20 * k + 20 * (vCode : V)) + 20 * lh x + 20 * 20 :=
                add_le_add (add_le_add (hk20.trans le_self_add) hx20) (by norm_num)
        have hdt1Le : dt1 ≤ wSimStepB (stageScale vCode x k) :=
          hdt1.trans ((levin_step_le_unit (hTkZ.trans (levin_z_le_500Z _))).trans
            (by simpa using linear_wSimUnit_le_step (a := 0) (b := 1) (Z := stageScale vCode x k) (by norm_num) (by norm_num)))
        exact ⟨t2, ql2, q2, tr2, T + (dt1 + dt2), ht2, hql2, hq2,
          add_le_add hkT (h1dt2.trans le_add_self),
          (add_le_add hTB (add_le_add hdt1Le hdt2)).trans (outerTimeBound_step vCode x k), hAt'⟩)
  exact hInd n (le_refl n)

/-- Given the least accepting stage `sStar` (`StageAccepts hO vCode x sStar` and no earlier stage
accepts), `uTMTFNPCode vCode` halts accepting at time `t ≤ outerTimeBound vCode x (sStar + 1) + 1`
with a normalized witness `y` verified by `vCode` within `sStar` steps. -/
private theorem uTMTFNP_accept_at_least_stage {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (vCode : Nat) {x sStar : V} (hx : Word x)
    (hAcc : StageAccepts hO vCode x sStar) (hMin : ∀ s < sStar, ¬StageAccepts hO vCode x s) :
    ∃ t y : V, t ≤ outerTimeBound vCode x (sStar + 1) + 1 ∧ Word y ∧
      evalWordCodeV OVal hO 0 (uTMTFNPCode vCode : V) x t = y + 1 ∧
      evalOracle OVal hO 0 (vCode : V) (pairWordHFS x y) sStar = 2 := by
  ul_fast_pa V
  let P := WProg.seq (.push rLoop true) (.whilePop rLoop (wLevinStage vCode) (wLevinStage vCode))
  let p := compileWProgTop P
  let B := (initSlotsBlock RUni).seq (compileWProg P)
  let qLoop : Nat := (initSlotsBlock RUni).len + (compileWProg (.push rLoop true)).len
  obtain ⟨_, _, hHeadInst, hBody1Inst⟩ :=
    compileWProgTop_seq_whilePop_parts rLoop (wLevinStage vCode) (wLevinStage vCode)
  have hCodeEq : (uTMTFNPCode vCode : V) = ((compileWProgCode P : Nat) : V) :=
    congrArg (fun n : Nat => (n : V)) (congrArg compileWProgCode (rfl : uTMTFNPProg vCode = P))
  obtain ⟨tailW, ql, qr, tr, T, htW, hql, hqr, _, hTB, hAt⟩ :=
    uTMTFNP_outer_reach hO vCode hx sStar hMin
  have hWInit : AllWords (initRegs RUni x) := fun j => by unfold initRegs; split_ifs; exact hx; exact word_zero
  have hWSt : AllWords (stageRegs x sStar) := allWords_slotSet (allWords_slotSet hWInit (unaryWord_word _)) (unaryWord_word _)
  obtain ⟨t1, q1, dt1, ht1, hq1, _, hdt1, hr1⟩ :=
    (popHeadBlock_execV hO rLoop hHeadInst 0 (stageRegs x sStar) 0 tailW ql qr tr hWSt
      ⟨allBlank_zero, htW, hql, hqr⟩).2 0 1 word_zero (Or.inr rfl)
      (by simp [stageRegs, slotSet, unaryWord_one])
  have hPopEq : slotSet (stageRegs x sStar) rLoop 0 = stageBodyRegs x sStar := by
    funext j; by_cases hj : j = rLoop
    · rw [hj]; simp [stageBodyRegs, initRegs, slotSet]
    · simp [stageRegs, stageBodyRegs, slotSet, hj]
  rw [hPopEq] at hr1
  obtain ⟨regs', y, hW', hX', hyW, hVerEq, hRunAcc⟩ := (wLevinStage_runV hO vCode hx sStar).2 hAcc
  obtain ⟨t2, ql2, q2, tr2, dt2, _, _, _, _, hdt2, hr2⟩ :=
    hRunAcc p _ _ hBody1Inst 0 t1 ql q1 tr ⟨allBlank_zero, ht1, hql, hq1⟩
  simp only [oExits3_1] at hr2
  simp only [oExits3_2, Arithmetic.one_ne_zero, ↓reduceIte] at hr1
  have hAtAcc : execOracle OVal hO 0 ((compileWProgCode P : Nat) : V) x (T + (dt1 + dt2)) =
      WState (B.len : V) regs' 0 t2 ql2 q2 tr2 := by
    rw [← hCodeEq, execOracle_eq_runOracle, runOracle_add, ← execOracle_eq_runOracle, hAt, hCodeEq]
    rw [runOracle_add]
    change runOracle OVal hO 0 ((Encodable.encode p : Nat) : V)
        (runOracle OVal hO 0 ((Encodable.encode p : Nat) : V) _ dt1) dt2 = _
    rw [hr1, hr2]
  obtain ⟨hWordAcc0, _⟩ := compileWProgTop_accept_from_WState hO (by decide : 0 < RUni) P hW' hX' hAtAcc
  have hWordAcc : evalWordCodeV OVal hO 0 (uTMTFNPCode vCode : V) x ((T + (dt1 + dt2)) + 1) = y + 1 := by
    rw [hCodeEq]; exact hWordAcc0
  have hTkZ : totLen (stageRegs x sStar) ≤ stageScale vCode x sStar := by
    have hTInit : totLen (initRegs RUni x) = lh x := by
      have hS : ∀ m i : Nat, i + m ≤ RUni →
          slotSum RUni (initRegs RUni x) i m = if i = 0 ∧ 0 < m then lh x else 0 := by
        intro m; induction m with
        | zero => intro i _; simp [slotSum]
        | succ m ih =>
          intro i him; have hi : i < RUni := by omega
          simp only [slotSum, hi, ↓reduceDIte, ih (i + 1) (by omega)]
          by_cases hi0 : i = 0
          · subst hi0; simp [initRegs]
          · simp [initRegs, hi0]
      simpa [totLen] using hS RUni 0 (by omega)
    have a1 := totLen_slotSet_le_add (initRegs RUni x) rStage (unaryWord sStar)
    have a2 := totLen_slotSet_le_add (slotSet (initRegs RUni x) rStage (unaryWord sStar)) rLoop (unaryWord 1)
    rw [hTInit, lh_unaryWord] at a1; rw [lh_unaryWord] at a2
    dsimp only [stageScale]; rw [mul_add, mul_add, mul_add]
    have hs20 : sStar ≤ 20 * sStar := by rw [show (20 : V) = 1 + 19 by norm_num, add_mul, one_mul]; exact le_self_add
    have hx20 : lh x ≤ 20 * lh x := by rw [show (20 : V) = 1 + 19 by norm_num, add_mul, one_mul]; exact le_self_add
    calc totLen (stageRegs x sStar) ≤ lh x + sStar + 1 := a2.trans (add_le_add_left a1 1)
      _ = sStar + lh x + 1 := by ac_rfl
      _ ≤ (20 * sStar + 20 * (vCode : V)) + 20 * lh x + 20 * 20 :=
          add_le_add (add_le_add (hs20.trans le_self_add) hx20) (by norm_num)
  have hdt1Le : dt1 ≤ wSimStepB (stageScale vCode x sStar) :=
    hdt1.trans ((levin_step_le_unit (hTkZ.trans (levin_z_le_500Z _))).trans
      (by simpa using linear_wSimUnit_le_step (a := 0) (b := 1) (Z := stageScale vCode x sStar) (by norm_num) (by norm_num)))
  exact ⟨(T + (dt1 + dt2)) + 1, y,
    add_le_add_left ((add_le_add hTB (add_le_add hdt1Le hdt2)).trans (outerTimeBound_step vCode x sStar)) 1,
    hyW, hWordAcc, hVerEq⟩

/-- **Soundness of physical universal Levin search:** whenever `uTMTFNPCode vCode` halts on `x`
with output `y` (`evalWordCodeV = y + 1`), `y` is a normalized binary `Word` accepted by `vCode`
on `pairWordHFS x y` at some step count `s`. -/
theorem uTMTFNP_soundV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (vCode : Nat) {x t y : V} (hx : Word x)
    (hEval : evalWordCodeV OVal hO 0 (uTMTFNPCode vCode : V) x t = y + 1) :
    Word y ∧ ∃ s : V, evalOracle OVal hO 0 (vCode : V) (pairWordHFS x y) s = 2 := by
  ul_fast_pa V
  have hExAcc : ∃ s ≤ t, StageAccepts hO vCode x s := by
    by_contra hNone
    have hNo : ∀ s < t + 1, ¬StageAccepts hO vCode x s := fun s hs hA => hNone ⟨s, lt_succ_iff_le.mp hs, hA⟩
    obtain ⟨tailW, ql, qr, tr, T, _, _, _, hGe, _, hAt⟩ := uTMTFNP_outer_reach hO vCode hx (t + 1) hNo
    have htLeT : t ≤ T := le_self_add.trans hGe
    have hMono := evalWordCodeV_mono OVal hO htLeT hEval
    have hObs0 : observeOracle (uTMTFNPCode vCode : V) (π₁ (execOracle OVal hO 0 (uTMTFNPCode vCode : V) x T)) = 0 := by
      rw [hAt]; exact observeOracle_WState _ _ _ _ _ _ _ _
    unfold evalWordCodeV at hMono; dsimp only at hMono
    rw [hObs0] at hMono
    have h02 : (0 : V) ≠ 2 := by norm_num
    simp only [h02, ↓reduceIte] at hMono
    exact Arithmetic.succ_ne_zero y hMono.symm
  obtain ⟨s0, _, hAcc0⟩ := hExAcc
  obtain ⟨sStar, _, hAccStar, hMinStar⟩ :=
    pa_least_le (stageAccDef OValDef) ⟪(vCode : V), x⟫ (StageAccepts hO vCode x)
      (stageAccDef_eval hO vCode x) hAcc0
  obtain ⟨tStar, yStar, _, hyStarW, hEvalStar, hVerStar⟩ :=
    uTMTFNP_accept_at_least_stage hO vCode hx hAccStar hMinStar
  have hyEq : y = yStar := evalWordCodeV_unique hO hEval hEvalStar
  rw [hyEq]; exact ⟨hyStarW, sStar, hVerStar⟩

/-- **Witness completeness of physical universal Levin search:** if any normalized witness `y0`
is verified by `vCode` on `pairWordHFS x y0` within `tV` steps, then `uTMTFNPCode vCode` halts
with a verified witness `y`. -/
theorem uTMTFNP_halts_of_witnessV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (vCode : Nat) {x y0 tV : V} (hx : Word x)
    (hy0 : Word y0) (hv0 : evalOracle OVal hO 0 (vCode : V) (pairWordHFS x y0) tV = 2) :
    ∃ t y s : V, Word y ∧ evalWordCodeV OVal hO 0 (uTMTFNPCode vCode : V) x t = y + 1 ∧
      evalOracle OVal hO 0 (vCode : V) (pairWordHFS x y) s = 2 := by
  ul_fast_pa V
  let s0 : V := ⟪wordRankHFS y0, tV⟫
  have hSideB0 : SideBAccepts hO vCode x s0 := by
    unfold SideBAccepts; simp only [s0, pi₁_pair, wordUnrankHFS_wordRankHFS, norm_of_word hy0]
    have htLe : tV ≤ s0 := by simp [s0]
    have hM := evalOracle_mono OVal hO htLe (by rw [hv0]; norm_num : evalOracle OVal hO 0 (vCode : V) (pairWordHFS x y0) tV ≠ 0)
    exact hM.trans hv0
  obtain ⟨sStar, _, hAccStar, hMinStar⟩ :=
    pa_least_le (stageAccDef OValDef) ⟪(vCode : V), x⟫ (StageAccepts hO vCode x)
      (stageAccDef_eval hO vCode x) (Or.inr hSideB0)
  obtain ⟨t, y, _, hyW, hEval, hVer⟩ := uTMTFNP_accept_at_least_stage hO vCode hx hAccStar hMinStar
  exact ⟨t, y, sStar, hyW, hEval, hVer⟩

/-- **Polynomial-time universality of physical universal Levin search:** if any two-tape solver `e0`
halts on `x` within `t0` steps outputting a witness `y0` verified by `vCode` within `tV` steps, then
`uTMTFNPCode vCode` halts with a verified witness in at most
`uTMTFNPConst vCode * (e0 + t0 + tV + lh x + 2) ^ uTMTFNPExp` physical transitions. -/
theorem uTMTFNP_halts_of_solverV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (vCode : Nat) {x e0 t0 y0 tV : V} (hx : Word x)
    (he0 : evalWordCodeV OVal hO 0 e0 x t0 = y0 + 1)
    (hv0 : evalOracle OVal hO 0 (vCode : V) (pairWordHFS x y0) tV = 2) :
    ∃ t y s : V,
      t ≤ (uTMTFNPConst vCode : V) * power (e0 + t0 + tV + lh x + 2) (uTMTFNPExp : V) ∧
      Word y ∧ evalWordCodeV OVal hO 0 (uTMTFNPCode vCode : V) x t = y + 1 ∧
      evalOracle OVal hO 0 (vCode : V) (pairWordHFS x y) s = 2 := by
  ul_fast_pa V
  let s0 : V := e0 + t0 + tV
  have he0Le : e0 ≤ s0 := le_self_add.trans le_self_add
  have ht0Le : t0 ≤ s0 := le_add_self.trans le_self_add
  have htVLe : tV ≤ s0 := le_add_self
  have hCand0 : CandAccepts hO vCode x s0 e0 := by
    have hMonoE := evalWordCodeV_mono OVal hO ht0Le he0
    have hObsE : evalOracle OVal hO 0 e0 x s0 = 2 := by
      unfold evalWordCodeV at hMonoE; dsimp only at hMonoE
      by_cases h2 : observeOracle e0 (π₁ (execOracle OVal hO 0 e0 x s0)) = 2
      · exact h2
      · simp only [h2, ↓reduceIte] at hMonoE; exact absurd hMonoE.symm (Arithmetic.succ_ne_zero y0)
    have hReadY : readWorkWord (π₁ (execOracle OVal hO 0 e0 x s0)) = y0 := by
      unfold evalWordCodeV at hMonoE; dsimp only at hMonoE
      have h2 : observeOracle e0 (π₁ (execOracle OVal hO 0 e0 x s0)) = 2 := hObsE
      simp only [h2, ↓reduceIte] at hMonoE
      exact (add_left_inj 1).mp hMonoE
    have hMonoV := evalOracle_mono OVal hO htVLe
      (by rw [hv0]; norm_num : evalOracle OVal hO 0 (vCode : V) (pairWordHFS x y0) tV ≠ 0)
    exact ⟨hObsE, by rw [hReadY]; exact hMonoV.trans hv0⟩
  obtain ⟨sStar, hsStarLe, hAccStar, hMinStar⟩ :=
    pa_least_le (stageAccDef OValDef) ⟪(vCode : V), x⟫ (StageAccepts hO vCode x)
      (stageAccDef_eval hO vCode x) (Or.inl ⟨e0, he0Le, hCand0⟩)
  obtain ⟨t, y, htLe, hyW, hEval, hVer⟩ := uTMTFNP_accept_at_least_stage hO vCode hx hAccStar hMinStar
  let M : V := e0 + t0 + tV + lh x + 2
  have hM2 : (2 : V) ≤ M := le_add_self
  have hM1 : (1 : V) ≤ M := le_trans (by norm_num) hM2
  have hs1Le : sStar + 1 ≤ M := by
    dsimp only [M, s0]
    calc sStar + 1 ≤ (e0 + t0 + tV) + 1 := add_le_add_left hsStarLe 1
      _ ≤ (e0 + t0 + tV) + lh x + 2 := add_le_add le_self_add (by norm_num)
  have hTimePoly : outerTimeBound vCode x (sStar + 1) + 1 ≤
      (uTMTFNPConst vCode : V) * power M (uTMTFNPExp : V) := by
    have hMonoB := outerTimeBound_mono vCode x hs1Le
    let V0 : V := (vCode : V) + 20
    let B0 : V := V0 * M
    have hV0_20 : (20 : V) ≤ V0 := le_add_self
    have hV0_1 : (1 : V) ≤ V0 := le_trans (by norm_num) hV0_20
    have hB0_40 : (40 : V) ≤ B0 := by
      calc (40 : V) = 20 * 2 := by norm_num
        _ ≤ V0 * M := mul_le_mul_v hV0_20 hM2
    have hB0_1 : (1 : V) ≤ B0 := le_trans (by norm_num) hB0_40
    let ZM := stageScale vCode x M
    have hZM_le : ZM ≤ 40 * B0 := by
      dsimp only [ZM, stageScale]
      have hS1 : M + (vCode : V) + lh x + 20 ≤ 2 * B0 := by
        have hLxM : lh x ≤ M := le_add_self.trans le_self_add
        calc M + (vCode : V) + lh x + 20 ≤ M + V0 + M := by
              have h1 : M + (vCode : V) + lh x + 20 = M + V0 + lh x := by dsimp only [V0]; ac_rfl
              rw [h1]; exact add_le_add_right hLxM _
          _ = 2 * M + V0 := by rw [two_mul]; ac_rfl
          _ ≤ 2 * M + B0 := add_le_add_right (by simpa [B0, mul_one] using Arithmetic.mul_le_mul_left hM1) _
          _ ≤ B0 + B0 := add_le_add_left (Arithmetic.mul_le_mul_right (le_trans (by norm_num) hV0_20)) _
          _ = 2 * B0 := (two_mul B0).symm
      calc 20 * (M + (vCode : V) + lh x + 20) ≤ 20 * (2 * B0) := Arithmetic.mul_le_mul_left hS1
        _ = 40 * B0 := by rw [← mul_assoc]; norm_num
    let Mu : V := 500 * ZM + 2000
    have hMu_le : Mu ≤ 21000 * B0 := by
      calc 500 * ZM + 2000 ≤ 500 * (40 * B0) + 50 * B0 :=
            add_le_add (Arithmetic.mul_le_mul_left hZM_le)
              (by calc (2000 : V) = 50 * 40 := by norm_num
                    _ ≤ 50 * B0 := Arithmetic.mul_le_mul_left hB0_40)
        _ = 20050 * B0 := by rw [← mul_assoc 500 40, ← add_mul]; norm_num
        _ ≤ 21000 * B0 := Arithmetic.mul_le_mul_right (by norm_num)
    have hMu_2000 : (2000 : V) ≤ Mu := le_add_self
    have hU_le : wUnit RUni (RUni * (RUni * (Mu + 4 * Mu + 8) + 4 * Mu + 8)) ≤ ((2 * 10 ^ 9 : Nat) : V) * B0 := by
      dsimp only [wUnit, RUni]; simp only [Nat.cast_ofNat]
      have hA : Mu + 4 * Mu + 8 ≤ 6 * Mu := by
        calc Mu + 4 * Mu + 8 ≤ 5 * Mu + Mu := by
              rw [show (5 : V) = 1 + 4 by norm_num, add_mul, one_mul]
              exact add_le_add_right (le_trans (by norm_num) hMu_2000) _
          _ = 6 * Mu := by rw [show (6 : V) = 5 + 1 by norm_num, add_mul, one_mul]
      have hB : 30 * (Mu + 4 * Mu + 8) + 4 * Mu + 8 ≤ 185 * Mu := by
        calc 30 * (Mu + 4 * Mu + 8) + 4 * Mu + 8 ≤ 30 * (6 * Mu) + 4 * Mu + Mu :=
              add_le_add (add_le_add_left (Arithmetic.mul_le_mul_left hA) _)
                (le_trans (by norm_num) hMu_2000)
          _ = 185 * Mu := by
              rw [show (185 : V) = (30 * 6 + 4) + 1 by norm_num, add_mul, one_mul, add_mul, mul_assoc]
      have hNat1 : ((55501 : Nat) : V) * ((21000 : Nat) : V) ≤ ((2 * 10 ^ 9 : Nat) : V) := by
        rw [← Nat.cast_mul]; exact Nat.cast_le.mpr (by decide)
      calc 10 * (30 * (30 * (Mu + 4 * Mu + 8) + 4 * Mu + 8)) + 10 * 30 + 10
          ≤ 10 * (30 * (185 * Mu)) + Mu := by
            rw [add_assoc]; exact add_le_add (Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left hB))
              (le_trans (by norm_num) hMu_2000)
        _ = ((55501 : Nat) : V) * Mu := by
            simp only [Nat.cast_ofNat]
            rw [← mul_assoc 30 185, ← mul_assoc 10,
              show (55501 : V) = 10 * (30 * 185) + 1 by norm_num, add_mul, one_mul]
        _ ≤ ((55501 : Nat) : V) * (((21000 : Nat) : V) * B0) := by
            simpa only [Nat.cast_ofNat] using Arithmetic.mul_le_mul_left (a := ((55501 : Nat) : V)) hMu_le
        _ = (((55501 : Nat) : V) * ((21000 : Nat) : V)) * B0 := (mul_assoc _ _ _).symm
        _ ≤ ((2 * 10 ^ 9 : Nat) : V) * B0 := Arithmetic.mul_le_mul_right hNat1
    have hW_le : wSimStepB ZM ≤ ((6 * 10 ^ 25 : Nat) : V) * (B0 * B0 * B0 * B0 * B0) := by
      dsimp only [wSimStepB, wSimUnit, wPoly]
      have h10Z : 10 * ZM + 100 ≤ ((1000 : Nat) : V) * B0 := by
        simp only [Nat.cast_ofNat]
        calc 10 * ZM + 100 ≤ 10 * (40 * B0) + 3 * B0 :=
              add_le_add (Arithmetic.mul_le_mul_left hZM_le)
                (by calc (100 : V) ≤ 3 * 40 := by norm_num
                      _ ≤ 3 * B0 := Arithmetic.mul_le_mul_left hB0_40)
          _ = 403 * B0 := by rw [← mul_assoc 10 40, ← add_mul]; norm_num
          _ ≤ 1000 * B0 := Arithmetic.mul_le_mul_right (by norm_num)
      have hM5 : Mu + 5 ≤ ((30000 : Nat) : V) * B0 := by
        simp only [Nat.cast_ofNat]
        calc Mu + 5 ≤ 21000 * B0 + B0 := add_le_add hMu_le (le_trans (by norm_num) hB0_40)
          _ = 21001 * B0 := by rw [show (21001 : V) = 21000 + 1 by norm_num, add_mul, one_mul]
          _ ≤ 30000 * B0 := Arithmetic.mul_le_mul_right (by norm_num)
      have h3M8 : 3 * Mu + 8 ≤ ((100000 : Nat) : V) * B0 := by
        simp only [Nat.cast_ofNat]
        calc 3 * Mu + 8 ≤ 3 * (21000 * B0) + B0 :=
              add_le_add (Arithmetic.mul_le_mul_left hMu_le) (le_trans (by norm_num) hB0_40)
          _ = 63001 * B0 := by rw [← mul_assoc 3 21000, show (63001 : V) = 3 * 21000 + 1 by norm_num, add_mul, one_mul]
          _ ≤ 100000 * B0 := Arithmetic.mul_le_mul_right (by norm_num)
      have h10U : 10 * wUnit RUni (RUni * (RUni * (Mu + 4 * Mu + 8) + 4 * Mu + 8)) ≤ ((2 * 10 ^ 10 : Nat) : V) * B0 := by
        have hEq10 : ((10 : Nat) : V) * ((2 * 10 ^ 9 : Nat) : V) = ((2 * 10 ^ 10 : Nat) : V) := by
          rw [← Nat.cast_mul]; congr 1
        calc 10 * wUnit RUni (RUni * (RUni * (Mu + 4 * Mu + 8) + 4 * Mu + 8))
            ≤ ((10 : Nat) : V) * (((2 * 10 ^ 9 : Nat) : V) * B0) := by
              simpa only [Nat.cast_ofNat] using Arithmetic.mul_le_mul_left (a := (10 : V)) hU_le
          _ = (((10 : Nat) : V) * ((2 * 10 ^ 9 : Nat) : V)) * B0 := (mul_assoc _ _ _).symm
          _ = ((2 * 10 ^ 10 : Nat) : V) * B0 := by rw [hEq10]
      have hComb := mul_le_mul_v (mul_le_mul_v h10Z h10Z)
        (mul_le_mul_v hM5 (mul_le_mul_v h3M8 h10U))
      refine hComb.trans (le_of_eq ?_)
      have hC : ((1000 : Nat) : V) * ((1000 : Nat) : V) *
          (((30000 : Nat) : V) * (((100000 : Nat) : V) * ((2 * 10 ^ 10 : Nat) : V))) =
          ((6 * 10 ^ 25 : Nat) : V) := by
        simp only [← Nat.cast_mul]; congr 1
      rw [← hC]; ac_rfl
    have hM2Le : M + 2 ≤ 2 * M := by rw [two_mul]; exact add_le_add_right hM2 M
    have h2M20Le : 2 * M + 20 ≤ 12 * M := by
      calc 2 * M + 20 ≤ 2 * M + 10 * M :=
            add_le_add_right (by calc (20 : V) = 10 * 2 := by norm_num
                                   _ ≤ 10 * M := Arithmetic.mul_le_mul_left hM2) _
        _ = 12 * M := by rw [← add_mul]; norm_num
    have hOB_ge1 : (1 : V) ≤ outerTimeBound vCode x M := by
      dsimp only [outerTimeBound, wSimStepB, wSimUnit, wPoly, wUnit]
      exact le_trans (by norm_num) (mul_le_mul_v (le_add_self (a := (2 : V)))
        (mul_le_mul_v (mul_le_mul_v (le_add_self (a := (20 : V))) (le_add_self (a := (20 : V))))
          (mul_le_mul_v (mul_le_mul_v (le_add_self (a := (100 : V))) (le_add_self (a := (100 : V))))
            (mul_le_mul_v (le_add_self (a := (5 : V)))
              (mul_le_mul_v (le_add_self (a := (8 : V)))
                (Arithmetic.mul_le_mul_left (le_add_self (a := (10 : V)))))))))
    have hPow10 : power M (uTMTFNPExp : V) = M * M * M * M * M * M * M * M * M * M := by
      have hS : ∀ k : V, power M (k + 1) = power M k * M := fun k => by rw [power_add, power_one]
      have h10 : (uTMTFNPExp : V) = 9 + 1 := by dsimp only [uTMTFNPExp]; norm_num
      rw [h10, hS, show (9 : V) = 8 + 1 by norm_num, hS,
        show (8 : V) = 7 + 1 by norm_num, hS, show (7 : V) = 6 + 1 by norm_num, hS,
        show (6 : V) = 5 + 1 by norm_num, hS, show (5 : V) = 4 + 1 by norm_num, hS,
        show (4 : V) = 3 + 1 by norm_num, hS, show (3 : V) = 2 + 1 by norm_num, hS,
        show (2 : V) = 1 + 1 by norm_num, hS, show (1 : V) = 0 + 1 by norm_num, hS, power_zero, one_mul]
    have hConstEq : (uTMTFNPConst vCode : V) = ((10 ^ 40 : Nat) : V) * (V0 * V0 * V0 * V0 * V0 * V0 * V0 * V0 * V0 * V0) := by
      have hPow10N : ∀ a : Nat, a ^ 10 = a * a * a * a * a * a * a * a * a * a := fun a => by
        simp [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      have hNat : uTMTFNPConst vCode = (10 ^ 40) * ((vCode + 20) * (vCode + 20) * (vCode + 20) *
          (vCode + 20) * (vCode + 20) * (vCode + 20) * (vCode + 20) * (vCode + 20) *
          (vCode + 20) * (vCode + 20)) := by
        dsimp only [uTMTFNPConst]; rw [hPow10N]
      rw [hNat, Nat.cast_mul]; congr 1
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, V0]
    have hOB_le : outerTimeBound vCode x M ≤ ((1728 * 10 ^ 25 : Nat) : V) * (V0 * V0 * V0 * V0 * V0) *
        (M * M * M * M * M * M * M * M) := by
      dsimp only [outerTimeBound]
      have h1 := mul_le_mul_v hM2Le (mul_le_mul_v (mul_le_mul_v h2M20Le h2M20Le) hW_le)
      refine h1.trans (le_of_eq ?_)
      have hC : ((2 : Nat) : V) * ((((12 : Nat) : V) * ((12 : Nat) : V)) * ((6 * 10 ^ 25 : Nat) : V)) =
          ((1728 * 10 ^ 25 : Nat) : V) := by
        simp only [← Nat.cast_mul]; congr 1
      simp only [Nat.cast_ofNat] at hC
      dsimp only [B0]; rw [← hC]; ac_rfl
    have hV5 : V0 * V0 * V0 * V0 * V0 ≤ V0 * V0 * V0 * V0 * V0 * V0 * V0 * V0 * V0 * V0 := by
      have h1 : (1 : V) ≤ V0 * V0 * V0 * V0 * V0 :=
        le_trans (by norm_num) (mul_le_mul_v (mul_le_mul_v (mul_le_mul_v (mul_le_mul_v hV0_1 hV0_1) hV0_1) hV0_1) hV0_1)
      simpa [mul_one, mul_assoc] using Arithmetic.mul_le_mul_left (a := V0 * V0 * V0 * V0 * V0) h1
    have hM8 : M * M * M * M * M * M * M * M ≤ M * M * M * M * M * M * M * M * M * M := by
      have h1 : (1 : V) ≤ M * M := le_trans (by norm_num) (mul_le_mul_v hM1 hM1)
      simpa [mul_one, mul_assoc] using Arithmetic.mul_le_mul_left (a := M * M * M * M * M * M * M * M) h1
    have hNatFinal : ((3456 * 10 ^ 25 : Nat) : V) ≤ ((10 ^ 40 : Nat) : V) :=
      Nat.cast_le.mpr (by decide)
    calc outerTimeBound vCode x (sStar + 1) + 1
        ≤ outerTimeBound vCode x M + 1 := add_le_add_left hMonoB 1
      _ ≤ outerTimeBound vCode x M + outerTimeBound vCode x M := add_le_add_right hOB_ge1 _
      _ = 2 * outerTimeBound vCode x M := (two_mul _).symm
      _ ≤ 2 * (((1728 * 10 ^ 25 : Nat) : V) * (V0 * V0 * V0 * V0 * V0) * (M * M * M * M * M * M * M * M)) :=
          Arithmetic.mul_le_mul_left hOB_le
      _ = ((3456 * 10 ^ 25 : Nat) : V) * (V0 * V0 * V0 * V0 * V0) * (M * M * M * M * M * M * M * M) := by
          have h3456 : ((2 : Nat) : V) * ((1728 * 10 ^ 25 : Nat) : V) = ((3456 * 10 ^ 25 : Nat) : V) := by
            rw [← Nat.cast_mul]; congr 1
          simp only [Nat.cast_ofNat] at h3456
          rw [← h3456]; ac_rfl
      _ ≤ ((10 ^ 40 : Nat) : V) * (V0 * V0 * V0 * V0 * V0 * V0 * V0 * V0 * V0 * V0) *
          (M * M * M * M * M * M * M * M * M * M) :=
          mul_le_mul_v (mul_le_mul_v hNatFinal hV5) hM8
      _ = (uTMTFNPConst vCode : V) * power M (uTMTFNPExp : V) := by
          rw [hPow10, hConstEq]
  exact ⟨t, y, sStar, htLe.trans hTimePoly, hyW, hEval, hVer⟩

end Section2LevinProofs

end PNP.PhysicalTMUniversalLevin
