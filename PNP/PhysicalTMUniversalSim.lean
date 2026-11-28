/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PhysicalTMTwoBitTape

/-!
# Physical Two-Tape `OracleTapeMachine` Universal Simulator in `Peano`

This module constructs an explicit, finite physical two-tape `OracleTapeMachine` universal
step and multi-step simulator (`wLookupIns`, `wObserve`, `wCheckGeELen`, `wSimStep`,
`wClearSim`, `wSimTM`) over a fixed 30-register `WordVM` layout (`RUni = 30`), and proves
its exact agreement with `ArithmeticOracleCore.execOracle` and `observeOracle` inside every
model `V` of `Peano` arithmetic relative to any `𝚺ᴬ₁`-defined functional oracle `OVal`.

## Architecture

1. **Fixed 30-Register Machine Layout & Uniform Polynomial Envelope (`RUni = 30`):**
   - Registers `0..5` hold outer search state (`rX`, `rStage`, `rCand`, `rCandRem`, `rCandY`,
     `rPair`).
   - Registers `6..15` hold simulated two-tape `OracleTapeMachine` state (`rESim`, `rELen`,
     `rSteps`, `rQSim`, `rWL`, `rWH`, `rWR`, `rQL`, `rQH`, `rQR`).
   - Registers `16..19` hold decoded transition fields and observation tags (`rQF`, `rQT`, `rOp`,
     `rObs`), while `20..29` provide scratch space and loop control (`rLoop`).
2. **Exact Physical Universal Simulator (`wLookupIns`, `wObserve`, `wSimStep`, `wSimTM`):**
   - `wLookupIns` looks up `lookupOracle e q wH qH` and unpacks `(qF, qT, op)` in unary.
   - `wSimStep` reproduces `ArithmeticOracleCore.stepCfgByAnswer` across all opcodes `0..11`
     (including real `.queryBranch` oracle queries on `cfgQueryWord`) and out-of-bounds states.
   - `wSimTM` initializes the two-bit tapes from an input word register, runs `t` physical
     simulation steps matching `execOracle`, and computes `rObs = unaryWord (observeOracle e cfg)`.

**Scope boundary:** All theorems are verified inside Lean 4 using only the standard axioms
`[propext, Quot.sound, Classical.choice]`, operating strictly on physical two-tape
`OracleTapeMachine` semantics (`WRunV`, `execOracle`, `observeOracle`).
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PhysicalTMUniversalSim

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.OracleTapeMachine PNP.HFSWordTable PNP.WordNormalization
open PNP.ArithmeticCoding PNP.ArithmeticMachine PNP.ArithmeticInput
open PNP.ArithmeticEvaluator PNP.ArithmeticPowerLaws PNP.ArithmeticOracleCore
open PNP.ArithmeticCircuitClosure hiding revWord
open PNP.ArithmeticOracleSchedule PNP.BitLengthTFNPBridge
open PNP.TFNPUniversalQ4 (pa_ind_param)
open PNP.PhysicalTMPrimitives PNP.PhysicalTMWordVM PNP.PhysicalTMWordLib PNP.PhysicalTMTwoBitTape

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
private theorem ul_cons_app_10 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 10) → α) : Matrix.vecCons a v 10 = v 9 := rfl
private theorem ul_cons_app_11 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 11) → α) : Matrix.vecCons a v 11 = v 10 := rfl
private theorem ul_cons_app_12 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 12) → α) : Matrix.vecCons a v 12 = v 11 := rfl
private theorem ul_cons_app_13 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 13) → α) : Matrix.vecCons a v 13 = v 12 := rfl
private theorem ul_cons_app_14 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 14) → α) : Matrix.vecCons a v 14 = v 13 := rfl
private theorem ul_cons_app_15 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 15) → α) : Matrix.vecCons a v 15 = v 14 := rfl
private theorem ul_cons_app_16 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 16) → α) : Matrix.vecCons a v 16 = v 15 := rfl
private theorem ul_cons_app_17 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 17) → α) : Matrix.vecCons a v 17 = v 16 := rfl
private theorem ul_cons_app_18 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 18) → α) : Matrix.vecCons a v 18 = v 17 := rfl
private theorem ul_cons_app_19 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 19) → α) : Matrix.vecCons a v 19 = v 18 := rfl
private theorem ul_cons_app_20 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 20) → α) : Matrix.vecCons a v 20 = v 19 := rfl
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

/-! ## Section 1: 30-Register Universal Machine Layout, Envelope, and Configuration Invariants -/

/-- Register count of the physical universal two-tape Levin search machine. -/
abbrev RUni : Nat := 30

/-- Register `0`: input word `x`, overwritten with accepted witness `y` right before `.haltAccept`. -/
abbrev rX : Fin RUni := ⟨0, by decide⟩
/-- Register `1`: outer Levin stage counter `unaryWord s`. -/
abbrev rStage : Fin RUni := ⟨1, by decide⟩
/-- Register `2`: Side A candidate program index `unaryWord cand` (reused on Side B for `π₁ s`). -/
abbrev rCand : Fin RUni := ⟨2, by decide⟩
/-- Register `3`: Side A remaining candidate countdown `unaryWord (s + 1 - cand)`. -/
abbrev rCandRem : Fin RUni := ⟨3, by decide⟩
/-- Register `4`: candidate witness word `y` under verification. -/
abbrev rCandY : Fin RUni := ⟨4, by decide⟩
/-- Register `5`: paired input word `pairWordHFS x y` passed to the verifier simulation. -/
abbrev rPair : Fin RUni := ⟨5, by decide⟩
/-- Register `6`: simulated program code `unaryWord e`. -/
abbrev rESim : Fin RUni := ⟨6, by decide⟩
/-- Register `7`: cached program table length `unaryWord (len e)`. -/
abbrev rELen : Fin RUni := ⟨7, by decide⟩
/-- Register `8`: remaining simulated step counter `unaryWord rem`. -/
abbrev rSteps : Fin RUni := ⟨8, by decide⟩
/-- Register `9`: simulated control state `unaryWord q`. -/
abbrev rQSim : Fin RUni := ⟨9, by decide⟩
/-- Register `10`: simulated work-tape left stack `enc2Tape wL`. -/
abbrev rWL : Fin RUni := ⟨10, by decide⟩
/-- Register `11`: simulated work-tape head symbol `enc2Head wH`. -/
abbrev rWH : Fin RUni := ⟨11, by decide⟩
/-- Register `12`: simulated work-tape right stack `enc2Tape wR`. -/
abbrev rWR : Fin RUni := ⟨12, by decide⟩
/-- Register `13`: simulated query-tape left stack `enc2Tape qL`. -/
abbrev rQL : Fin RUni := ⟨13, by decide⟩
/-- Register `14`: simulated query-tape head symbol `enc2Head qH`. -/
abbrev rQH : Fin RUni := ⟨14, by decide⟩
/-- Register `15`: simulated query-tape right stack `enc2Tape qR`. -/
abbrev rQR : Fin RUni := ⟨15, by decide⟩
/-- Register `16`: decoded false/ordinary target state `unaryWord qF`. -/
abbrev rQF : Fin RUni := ⟨16, by decide⟩
/-- Register `17`: decoded true-branch target state `unaryWord qT`. -/
abbrev rQT : Fin RUni := ⟨17, by decide⟩
/-- Register `18`: decoded opcode `unaryWord op`. -/
abbrev rOp : Fin RUni := ⟨18, by decide⟩
/-- Register `19`: lookup/observation tag `unaryWord obs`. -/
abbrev rObs : Fin RUni := ⟨19, by decide⟩
/-- Scratch register `0` (index `20`). -/
abbrev rS0 : Fin RUni := ⟨20, by decide⟩
/-- Scratch register `1` (index `21`). -/
abbrev rS1 : Fin RUni := ⟨21, by decide⟩
/-- Scratch register `2` (index `22`). -/
abbrev rS2 : Fin RUni := ⟨22, by decide⟩
/-- Scratch register `3` (index `23`). -/
abbrev rS3 : Fin RUni := ⟨23, by decide⟩
/-- Scratch register `4` (index `24`). -/
abbrev rS4 : Fin RUni := ⟨24, by decide⟩
/-- Scratch register `5` (index `25`). -/
abbrev rS5 : Fin RUni := ⟨25, by decide⟩
/-- Scratch register `6` (index `26`). -/
abbrev rS6 : Fin RUni := ⟨26, by decide⟩
/-- Scratch register `7` (index `27`). -/
abbrev rS7 : Fin RUni := ⟨27, by decide⟩
/-- Scratch register `8` (index `28`). -/
abbrev rS8 : Fin RUni := ⟨28, by decide⟩
/-- Register `29`: outer `.whilePop` continuation flag (zero throughout each stage body). -/
abbrev rLoop : Fin RUni := ⟨29, by decide⟩

section Section1Helpers
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]

/-- Single halting iteration of `.whilePop r on0 on1` exiting at `exIdx ≠ 0` for `WRunV`. -/
theorem WRunV.whilePop_halt {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    {hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef} {R : Nat} {r : Fin R} {on0 on1 : WProg R}
    {param w' b : V} {regs regs' : Fin R → V} {exIdx : Fin 3} {bBody : V}
    (hNe : exIdx ≠ 0) (hW : AllWords regs) (hw' : Word w') (hb : b = 0 ∨ b = 1) (heq : regs r = w' ⁀' b)
    (hBody : WRunV hO (if b = 0 then on0 else on1) param (slotSet regs r w') regs' exIdx bBody) :
    WRunV hO (.whilePop r on0 on1) param regs regs' exIdx
      ((10 * totLen regs + 10 * (R : V) + 6) + bBody) := by
  intro p base exits hInst wl tailW ql qr tr hB
  obtain ⟨hHead, hB0, hB1⟩ := hInst.loop3_parts (by
    simp only [popHeadBlock, OBlock.seq, OBlock.seq3, OBlock.atom_len, OBlock.branchW_len]; omega)
  obtain ⟨t1, q1, dt1, ht1, hq1, h1a, hdt1, hr1⟩ :=
    (popHeadBlock_execV hO r hHead param regs wl tailW ql qr tr hW hB).2 w' b hw' hb heq
  have hEx : oExits3 base (exits 1) (exits 2) exIdx = exits exIdx := by
    rcases exIdx with ⟨i, hi⟩
    match i with
    | 0 => exact absurd rfl hNe
    | 1 | 2 => rfl
    | _ + 3 => omega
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

/-- Uniform cubic `WordVM` scale envelope `wSimUnit Z = wPoly 30 (500 * Z + 2000)` for `RUni = 30`. -/
noncomputable def wSimUnit (Z : V) : V := wPoly RUni (500 * Z + 2000)

/-- Uniform per-step polynomial budget `wSimStepB Z = (10 * Z + 100) * (10 * Z + 100) * wSimUnit Z`. -/
noncomputable def wSimStepB (Z : V) : V := (10 * Z + 100) * (10 * Z + 100) * wSimUnit Z

/-- Monotonicity of `wSimUnit` in `Z`. -/
theorem wSimUnit_mono {Z₁ Z₂ : V} (h : Z₁ ≤ Z₂) : wSimUnit Z₁ ≤ wSimUnit Z₂ :=
  wPoly_mono (add_le_add_left (Arithmetic.mul_le_mul_left h) 2000)

/-- Monotonicity of `wSimStepB` in `Z`. -/
theorem wSimStepB_mono {Z₁ Z₂ : V} (h : Z₁ ≤ Z₂) : wSimStepB Z₁ ≤ wSimStepB Z₂ :=
  mul_le_mul_v
    (mul_le_mul_v (add_le_add_left (Arithmetic.mul_le_mul_left h) 100)
      (add_le_add_left (Arithmetic.mul_le_mul_left h) 100))
    (wSimUnit_mono h)

/-- Lower bound `wUnit 30 M ≤ wSimUnit Z` whenever `M ≤ 500 * Z + 2000`. -/
theorem wUnit_le_wSimUnit {M Z : V} (h : M ≤ 500 * Z + 2000) : wUnit RUni M ≤ wSimUnit Z :=
  (wUnit_mono h).trans (wUnit_le_wPoly (by norm_num) _)

/-- Lower bound `wPoly 30 M ≤ wSimUnit Z` whenever `M ≤ 500 * Z + 2000`. -/
theorem wPoly_le_wSimUnit {M Z : V} (h : M ≤ 500 * Z + 2000) : wPoly RUni M ≤ wSimUnit Z :=
  wPoly_mono h

/-- Lower bound `1 ≤ wSimUnit Z`. -/
theorem one_le_wSimUnit (Z : V) : (1 : V) ≤ wSimUnit Z :=
  (one_le_wUnit RUni (500 * Z + 2000)).trans (wUnit_le_wSimUnit (le_refl _))

/-- Crude polynomial upper bound `wUnit 30 X ≤ 1000 * (X + 2)`. -/
theorem wUnit_30_le_linear (X : V) : wUnit RUni X ≤ 1000 * (X + 2) := by
  ul_fast_pa V
  dsimp only [wUnit, RUni]
  rw [mul_add]
  have h1 : (10 : V) * (30 : V) + 10 ≤ 1000 * 2 := by norm_num
  have h2 : (10 : V) * X ≤ 1000 * X := Arithmetic.mul_le_mul_right (by norm_num)
  calc 10 * X + 10 * (30 : V) + 10 = 10 * X + (10 * (30 : V) + 10) := by ac_rfl
    _ ≤ 1000 * X + 1000 * 2 := add_le_add h2 h1

/-- Crude cubic upper bound `wPoly 30 X ≤ 10 ^ 11 * power (X + 2) 3`. -/
theorem wPoly_30_le_cubic (X : V) :
    wPoly RUni X ≤ (100000000000 : V) * power (X + 2) 3 := by
  ul_fast_pa V
  dsimp only [wPoly, RUni]
  have h1 : X + 5 ≤ 5 * (X + 2) := by
    rw [mul_add]; exact add_le_add (by rw [show (5 : V) = 1 + 4 by norm_num, add_mul, one_mul]; exact le_self_add) (by norm_num)
  have h2 : 3 * X + 8 ≤ 5 * (X + 2) := by
    rw [mul_add]; exact add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num)
  have hInner : (30 : V) * ((30 : V) * (X + 4 * X + 8) + 4 * X + 8) + 2 ≤ 10000 * (X + 2) := by
    have ha : X + 4 * X + 8 ≤ 5 * (X + 2) := by
      rw [mul_add, show (5 : V) = 1 + 4 by norm_num, add_mul, one_mul]
      exact add_le_add (by ac_rfl |> le_of_eq) (by norm_num)
    have hb : (30 : V) * (X + 4 * X + 8) + 4 * X + 8 ≤ 200 * (X + 2) := by
      have h30 : (30 : V) * (X + 4 * X + 8) ≤ 150 * (X + 2) := by
        calc (30 : V) * (X + 4 * X + 8) ≤ 30 * (5 * (X + 2)) := Arithmetic.mul_le_mul_left ha
          _ = 150 * (X + 2) := by rw [← mul_assoc]; norm_num
      have h4 : 4 * X + 8 ≤ 50 * (X + 2) := by
        rw [mul_add]; exact add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num)
      calc (30 : V) * (X + 4 * X + 8) + 4 * X + 8
          = 30 * (X + 4 * X + 8) + (4 * X + 8) := by ac_rfl
        _ ≤ 150 * (X + 2) + 50 * (X + 2) := add_le_add h30 h4
        _ = 200 * (X + 2) := by rw [← add_mul]; norm_num
    have hc : (30 : V) * ((30 : V) * (X + 4 * X + 8) + 4 * X + 8) ≤ 6000 * (X + 2) := by
      calc (30 : V) * ((30 : V) * (X + 4 * X + 8) + 4 * X + 8) ≤ 30 * (200 * (X + 2)) :=
            Arithmetic.mul_le_mul_left hb
        _ = 6000 * (X + 2) := by rw [← mul_assoc]; norm_num
    have h2l : (2 : V) ≤ 4000 * (X + 2) := by
      rw [mul_add]; exact le_trans (by norm_num) le_add_self
    calc (30 : V) * ((30 : V) * (X + 4 * X + 8) + 4 * X + 8) + 2
        ≤ 6000 * (X + 2) + 4000 * (X + 2) := add_le_add hc h2l
      _ = 10000 * (X + 2) := by rw [← add_mul]; norm_num
  have h3 : 10 * wUnit RUni ((30 : V) * ((30 : V) * (X + 4 * X + 8) + 4 * X + 8)) ≤
      100000000 * (X + 2) := by
    calc 10 * wUnit RUni _ ≤ 10 * (1000 * (((30 : V) * ((30 : V) * (X + 4 * X + 8) + 4 * X + 8)) + 2)) :=
          Arithmetic.mul_le_mul_left (wUnit_30_le_linear _)
      _ ≤ 10 * (1000 * (10000 * (X + 2))) :=
          Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left hInner)
      _ = 100000000 * (X + 2) := by rw [← mul_assoc, ← mul_assoc]; norm_num
  have hPow3 : power (X + 2) 3 = (X + 2) * ((X + 2) * (X + 2)) := by
    rw [show (3 : V) = 1 + 1 + 1 by norm_num, power_add, power_add, power_one]; ac_rfl
  calc (X + 5) * ((3 * X + 8) * (10 * wUnit RUni _))
      ≤ (5 * (X + 2)) * ((5 * (X + 2)) * (100000000 * (X + 2))) :=
        mul_le_mul_v h1 (mul_le_mul_v h2 h3)
    _ = (5 * (5 * 100000000)) * ((X + 2) * ((X + 2) * (X + 2))) := by ac_rfl
    _ ≤ (100000000000 : V) * power (X + 2) 3 := by
        rw [hPow3]; exact Arithmetic.mul_le_mul_right (by norm_num)

/-- Crude degree-5 upper bound `wSimStepB Z ≤ 10 ^ 24 * power (Z + 2) 5`. -/
theorem wSimStepB_le_pow5 (Z : V) :
    wSimStepB Z ≤ (1000000000000000000000000 : V) * power (Z + 2) 5 := by
  ul_fast_pa V
  dsimp only [wSimStepB, wSimUnit]
  have hLin : 10 * Z + 100 ≤ 50 * (Z + 2) := by
    rw [mul_add]; exact add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num)
  have hScale : 500 * Z + 2000 + 2 ≤ 1500 * (Z + 2) := by
    rw [add_assoc, show (2000 : V) + 2 = 2002 by norm_num, mul_add]
    exact add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num)
  have hCube : power (500 * Z + 2000 + 2) 3 ≤ (1500 * 1500 * 1500 : V) * power (Z + 2) 3 := by
    have h1 := power_base_mono hScale 3
    rw [mul_power, show (3 : V) = 1 + 1 + 1 by norm_num, power_add, power_add, power_one] at h1
    simpa [show (3 : V) = 1 + 1 + 1 by norm_num, power_add, power_one] using h1
  have hUnit : wPoly RUni (500 * Z + 2000) ≤ (350000000000000000000 : V) * power (Z + 2) 3 := by
    calc wPoly RUni (500 * Z + 2000) ≤ (100000000000 : V) * power (500 * Z + 2000 + 2) 3 :=
          wPoly_30_le_cubic _
      _ ≤ (100000000000 : V) * ((1500 * 1500 * 1500 : V) * power (Z + 2) 3) :=
          Arithmetic.mul_le_mul_left hCube
      _ = ((100000000000 : V) * (1500 * 1500 * 1500 : V)) * power (Z + 2) 3 := by ac_rfl
      _ ≤ (350000000000000000000 : V) * power (Z + 2) 3 := Arithmetic.mul_le_mul_right (by norm_num)
  have hPow5 : power (Z + 2) 5 = (Z + 2) * (Z + 2) * power (Z + 2) 3 := by
    rw [show (5 : V) = 1 + 1 + 3 by norm_num, power_add, power_add, power_one]
  calc (10 * Z + 100) * (10 * Z + 100) * wPoly RUni (500 * Z + 2000)
      ≤ (50 * (Z + 2)) * (50 * (Z + 2)) * ((350000000000000000000 : V) * power (Z + 2) 3) :=
        mul_le_mul_v (mul_le_mul_v hLin hLin) hUnit
    _ = ((50 * 50 : V) * 350000000000000000000) * ((Z + 2) * (Z + 2) * power (Z + 2) 3) := by ac_rfl
    _ ≤ (1000000000000000000000000 : V) * power (Z + 2) 5 := by
        rw [hPow5]; exact Arithmetic.mul_le_mul_right (by norm_num)

/-- Semantic validity invariant for an encoded two-tape configuration `cfg` of program `e`
within tape-length bound `L`: all tape cells lie in `{0, 1, 2}`, control state `q ≤ e`, and
total tape list length is at most `L`. -/
def CfgValid (e L cfg : V) : Prop :=
  let w := coefficient cfg; let qt := exponent cfg
  program cfg ≤ e ∧
  TapeSymsLt3 (program w) ∧ coefficient w < 3 ∧ TapeSymsLt3 (exponent w) ∧
  TapeSymsLt3 (program qt) ∧ coefficient qt < 3 ∧ TapeSymsLt3 (exponent qt) ∧
  len (program w) + len (exponent w) + len (program qt) + len (exponent qt) ≤ L

/-- `ArithmeticExecution.action` preserves `TapeSymsLt3` and increases total tape list length by `≤ 1`. -/
theorem action_preserves_valid {op l h r : V}
    (hl3 : TapeSymsLt3 l) (hh3 : h < 3) (hr3 : TapeSymsLt3 r) :
    let t' := π₂ (PNP.ArithmeticExecution.action 0 op ⟪0, pack l h r⟫)
    TapeSymsLt3 (program t') ∧ coefficient t' < 3 ∧ TapeSymsLt3 (exponent t') ∧
    len (program t') + len (exponent t') ≤ len l + len r + 1 := by
  ul_fast_pa V
  have hFst3 : ∀ s : V, TapeSymsLt3 s → fstIdx s < 3 := fun s hs => by
    rcases nil_or_adjoin s with rfl | ⟨a, tl, rfl⟩
    · simp [fstIdx, pi₁_zero]
    · have := (tapeSymsLt3_head_tail hs).1; simpa [fstIdx_adjoin] using this
  have hSnd3 : ∀ s : V, TapeSymsLt3 s → TapeSymsLt3 (sndIdx s) := fun s hs => by
    rcases nil_or_adjoin s with rfl | ⟨a, tl, rfl⟩
    · simp [sndIdx, pi₂_zero, tapeSymsLt3_zero]
    · have := (tapeSymsLt3_head_tail hs).2; simpa [sndIdx_adjoin] using this
  have hLenSnd : ∀ s : V, len (sndIdx s) ≤ len s := fun s => by
    rcases nil_or_adjoin s with rfl | ⟨a, tl, rfl⟩
    · simp [sndIdx, pi₂_zero]
    · simp [sndIdx_adjoin, len_adjoin]
  unfold PNP.ArithmeticExecution.action
  simp only [PNP.ArithmeticExecution.leftTape, PNP.ArithmeticExecution.head,
    PNP.ArithmeticExecution.rightTape, PNP.ArithmeticExecution.state,
    pack, program, coefficient, exponent, pi₁_pair, pi₂_pair]
  split_ifs
  · simp only [pi₁_pair, pi₂_pair, len_adjoin]
    refine ⟨hSnd3 l hl3, hFst3 l hl3, tapeSymsLt3_adjoin hh3 hr3, ?_⟩
    calc len (sndIdx l) + (len r + 1) ≤ len l + (len r + 1) := add_le_add_left (hLenSnd l) _
      _ = len l + len r + 1 := by ac_rfl
  · simp only [pi₁_pair, pi₂_pair, len_adjoin]
    refine ⟨tapeSymsLt3_adjoin hh3 hl3, hFst3 r hr3, hSnd3 r hr3, ?_⟩
    calc (len l + 1) + len (sndIdx r) ≤ (len l + 1) + len r := add_le_add_right (hLenSnd r) _
      _ = len l + len r + 1 := by ac_rfl
  · simp only [pi₁_pair, pi₂_pair]; exact ⟨hl3, by norm_num, hr3, le_self_add⟩
  · simp only [pi₁_pair, pi₂_pair]; exact ⟨hl3, by norm_num, hr3, le_self_add⟩
  · simp only [pi₁_pair, pi₂_pair]; exact ⟨hl3, by norm_num, hr3, le_self_add⟩
  · simp only [pi₁_pair, pi₂_pair]; exact ⟨hl3, hh3, hr3, le_self_add⟩

/-- `initOracle x` satisfies `CfgValid e (lh x)` for every `Word x` and every program `e`. -/
theorem initOracle_valid (e : V) {x : V} (hx : Word x) : CfgValid e (lh x) (initOracle x) := by
  ul_fast_pa V
  have hIn3 : TapeSymsLt3 (input x) := tapeSymsLt3_input hx
  have hFst : fstIdx (input x) < 3 := (tapeSymsLt3_head_tail hIn3).1
  have hSnd : TapeSymsLt3 (sndIdx (input x)) := (tapeSymsLt3_head_tail hIn3).2
  have hLen : len (sndIdx (input x)) ≤ lh x := by
    have h1 : len (sndIdx (input x)) ≤ len (input x) := by
      rcases nil_or_adjoin (input x) with h0 | ⟨a, tl, hEq⟩
      · rw [h0]; simp [sndIdx, pi₂_zero]
      · rw [hEq, sndIdx_adjoin, len_adjoin]; exact le_self_add
    rwa [input_length, length_of_word hx] at h1
  unfold CfgValid initOracle PNP.ArithmeticEvaluator.init PNP.ArithmeticExecution.state
  simp only [pack, program, coefficient, exponent, pi₁_pair, pi₂_pair,
    Arithmetic.zero_le, tapeSymsLt3_zero, zero_lt_three, show len (0 : V) = 0 by simp,
    zero_add, add_zero, true_and]
  exact ⟨hFst, hSnd, hLen⟩

/-- Single transition `stepCfgByAnswer` preserves `CfgValid`, advancing tape-length bound by `1`. -/
theorem stepCfgByAnswer_valid {e L cfg ans : V} (hv : CfgValid e L cfg) :
    CfgValid e (L + 1) (stepCfgByAnswer e cfg ans) := by
  ul_fast_pa V
  obtain ⟨hqe, hwl3, hwh3, hwr3, hql3, hqh3, hqr3, hlen⟩ := hv
  have hCfgEq : pack (program (coefficient cfg)) (coefficient (coefficient cfg)) (exponent (coefficient cfg)) =
      coefficient cfg := by simp [pack, program, coefficient, exponent]
  have hQtEq : pack (program (exponent cfg)) (coefficient (exponent cfg)) (exponent (exponent cfg)) =
      exponent cfg := by simp [pack, program, coefficient, exponent]
  unfold stepCfgByAnswer; dsimp only
  by_cases hm2 : oracleBranchMode e cfg = 2
  · simp only [hm2, ↓reduceIte]
    have hMode : oracleBranchMode e cfg = 2 := hm2
    unfold oracleBranchMode at hMode; dsimp only at hMode
    split_ifs at hMode with hcond
    · have hqF : program (lookupOracle e (program cfg) (coefficient (coefficient cfg)) (coefficient (exponent cfg)) - 1) ≤ e :=
        (le_of_lt hcond.2.2.1).trans (PhysicalTMTwoBitTape.len_le_self e)
      have hqT : coefficient (lookupOracle e (program cfg) (coefficient (coefficient cfg)) (coefficient (exponent cfg)) - 1) ≤ e :=
        (le_of_lt hcond.2.2.2).trans (PhysicalTMTwoBitTape.len_le_self e)
      unfold CfgValid; simp only [program_pack, coefficient_pack, exponent_pack]
      exact ⟨by split_ifs <;> assumption, hwl3, hwh3, hwr3, hql3, hqh3, hqr3, hlen.trans le_self_add⟩
    · norm_num at hMode
    · norm_num at hMode
  · simp only [hm2, ↓reduceIte]
    by_cases hm1 : oracleBranchMode e cfg = 1
    · simp only [hm1, ↓reduceIte]
      have hMode : oracleBranchMode e cfg = 1 := hm1
      unfold oracleBranchMode at hMode; dsimp only at hMode
      split_ifs at hMode with hcond2 hcond1
      · norm_num at hMode
      · have hqF : program (lookupOracle e (program cfg) (coefficient (coefficient cfg)) (coefficient (exponent cfg)) - 1) ≤ e :=
          (le_of_lt hcond1.2.2.2).trans (PhysicalTMTwoBitTape.len_le_self e)
        unfold ordinaryOracle; split_ifs
        · have ha := action_preserves_valid (op := exponent (lookupOracle e (program cfg)
              (coefficient (coefficient cfg)) (coefficient (exponent cfg)) - 1)) hwl3 hwh3 hwr3
          rw [hCfgEq] at ha; unfold CfgValid; simp only [program_pack, coefficient_pack, exponent_pack]
          refine ⟨hqF, ha.1, ha.2.1, ha.2.2.1, hql3, hqh3, hqr3, ?_⟩
          calc len _ + len _ + len (program (exponent cfg)) + len (exponent (exponent cfg))
              ≤ (len (program (coefficient cfg)) + len (exponent (coefficient cfg)) + 1) +
                len (program (exponent cfg)) + len (exponent (exponent cfg)) :=
                add_le_add_left (add_le_add_left ha.2.2.2 _) _
            _ = (len (program (coefficient cfg)) + len (exponent (coefficient cfg)) +
                len (program (exponent cfg)) + len (exponent (exponent cfg))) + 1 := by ac_rfl
            _ ≤ L + 1 := add_le_add_left hlen 1
        · have ha := action_preserves_valid (op := exponent (lookupOracle e (program cfg)
              (coefficient (coefficient cfg)) (coefficient (exponent cfg)) - 1) - 5) hql3 hqh3 hqr3
          rw [hQtEq] at ha; unfold CfgValid; simp only [program_pack, coefficient_pack, exponent_pack]
          refine ⟨hqF, hwl3, hwh3, hwr3, ha.1, ha.2.1, ha.2.2.1, ?_⟩
          calc len (program (coefficient cfg)) + len (exponent (coefficient cfg)) + len _ + len _
              = (len (program (coefficient cfg)) + len (exponent (coefficient cfg))) + (len _ + len _) := by ac_rfl
            _ ≤ (len (program (coefficient cfg)) + len (exponent (coefficient cfg))) +
                (len (program (exponent cfg)) + len (exponent (exponent cfg)) + 1) :=
                add_le_add_right ha.2.2.2 _
            _ = (len (program (coefficient cfg)) + len (exponent (coefficient cfg)) +
                len (program (exponent cfg)) + len (exponent (exponent cfg))) + 1 := by ac_rfl
            _ ≤ L + 1 := add_le_add_left hlen 1
        · exact ⟨hqe, hwl3, hwh3, hwr3, hql3, hqh3, hqr3, hlen.trans le_self_add⟩
      · norm_num at hMode
    · simp only [hm1, ↓reduceIte]
      exact ⟨hqe, hwl3, hwh3, hwr3, hql3, hqh3, hqr3, hlen.trans le_self_add⟩

/-- `ℒₒᵣ` formula asserting `TapeSymsLt3 tL ∧ tH < 3 ∧ TapeSymsLt3 tR` for an encoded tape `t = pack tL tH tR`. -/
def tapeValidDef : ArithmeticSemisentence 1 :=
  “t. ∃ tL tH tR lL lR, !programDef tL t ∧ !coefficientDef tH t ∧ !exponentDef tR t ∧
    !lenDef lL tL ∧ !lenDef lR tR ∧ tH < 3 ∧
    (∀ i < lL, ∃ a, !nthDef a tL i ∧ a < 3) ∧
    (∀ i < lR, ∃ a, !nthDef a tR i ∧ a < 3)”

/-- `execOracle` maintains `CfgValid e (lh x + k)` after `k` steps for every `Word x`. -/
theorem execOracle_valid {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (param e : V) {x : V} (hx : Word x) (k : V) :
    CfgValid e (lh x + k) (π₁ (execOracle OVal hO param e x k)) := by
  ul_fast_pa V
  have hTV : ∀ t : V, tapeValidDef.Evalb ![t] ↔
      TapeSymsLt3 (program t) ∧ coefficient t < 3 ∧ TapeSymsLt3 (exponent t) := fun t => by
    ul_evalb_simp [tapeValidDef, TapeSymsLt3]; tauto
  let φ : ArithmeticSemisentence 4 :=
    “k e x param. ∃ ex cfg q w qt wL wR qL qR lwL lwR lqL lqR lx,
      !(execOracleBlueprint OValDef).resultDef ex k e x param ∧ !pi₁Def cfg ex ∧
      !programDef q cfg ∧ !coefficientDef w cfg ∧ !exponentDef qt cfg ∧
      !programDef wL w ∧ !exponentDef wR w ∧ !programDef qL qt ∧ !exponentDef qR qt ∧
      !lenDef lwL wL ∧ !lenDef lwR wR ∧ !lenDef lqL qL ∧ !lenDef lqR qR ∧ !lhDef lx x ∧
      q ≤ e ∧ !tapeValidDef w ∧ !tapeValidDef qt ∧ lwL + lwR + lqL + lqR ≤ lx + k”
  refine pa_ind_param φ ![e, x, param]
    (fun k => CfgValid e (lh x + k) (π₁ (execOracle OVal hO param e x k)))
    (fun k => by
      have hEx : ∀ r : V, (execOracleBlueprint OValDef).resultDef.val.Evalb ![r, k, e, x, param] ↔
          r = execOracle OVal hO param e x k := fun r => by
        simp [execOracle, Matrix.fun_eq_vec_three,
          (execOracleConstruction OVal OValDef hO).result_defined_iff]
      ul_evalb_simp [φ, CfgValid, hTV, hEx]; tauto)
    (by
      have h0 : π₁ (execOracle OVal hO param e x 0) = initOracle x := by
        simp [execOracle, execOracleConstruction]
      rw [h0, add_zero]; exact initOracle_valid e hx)
    (fun k ih => by
      have hs : π₁ (execOracle OVal hO param e x (k + 1)) =
          stepCfgByAnswer e (π₁ (execOracle OVal hO param e x k))
            (OVal param (cfgQueryWord (π₁ (execOracle OVal hO param e x k)))) := by
        rw [show execOracle OVal hO param e x (k + 1) =
            stepOracleVal OVal param e (execOracle OVal hO param e x k) from
          (execOracleConstruction OVal OValDef hO).result_succ ![e, x, param] k]
        unfold stepOracleVal; dsimp only; split_ifs <;> simp
      rw [hs, ← add_assoc]
      exact stepCfgByAnswer_valid ih) k

/-- Register-map overlay updating the 7 simulated configuration registers `rQSim..rQR` from `cfg`. -/
noncomputable def setSimCfg (regs : Fin RUni → V) (cfg : V) : Fin RUni → V :=
  let w := coefficient cfg; let qt := exponent cfg
  slotSet (slotSet (slotSet (slotSet (slotSet (slotSet (slotSet regs
    rQSim (unaryWord (program cfg)))
    rWL (enc2Tape (program w)))
    rWH (enc2Head (coefficient w)))
    rWR (enc2Tape (exponent w)))
    rQL (enc2Tape (program qt)))
    rQH (enc2Head (coefficient qt)))
    rQR (enc2Tape (exponent qt))

/-- `𝚺ᴬ₁` graph formula for `enc2Head` (`a ↦ push2Sym 0 a`). -/
def enc2HeadDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “w a. ∃ z1,
    (a = 2 ∧ !seqConsDef z1 0 1 ∧ !seqConsDef w z1 0) ∨
    (a = 1 ∧ !seqConsDef z1 0 0 ∧ !seqConsDef w z1 1) ∨
    (a ≠ 1 ∧ a ≠ 2 ∧ !seqConsDef z1 0 0 ∧ !seqConsDef w z1 0)”

/-- Graph correspondence for `enc2HeadDef`. -/
@[simp] theorem enc2HeadDef_eval (w a : V) : enc2HeadDef.val.Evalb ![w, a] ↔ w = enc2Head a := by
  ul_fast_pa V
  ul_evalb_simp [enc2HeadDef, enc2Head, push2Sym]
  by_cases h2 : a = 2
  · have h21 : (2 : V) ≠ 1 := by norm_num
    simp [h2, h21]
  · by_cases h1 : a = 1 <;> simp [h2, h1]

/-- `𝚺ᴬ₁` graph formula updating `rQSim, rWL, rWH, rWR` from `(q, w)`. -/
def setSimWorkDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “out rVec q w. ∃ wL wH wR uq ewL ewH ewR r1 r2 r3,
    !programDef wL w ∧ !coefficientDef wH w ∧ !exponentDef wR w ∧
    !unaryWordDef.val uq q ∧ !enc2TapeDef.val ewL wL ∧ !enc2HeadDef.val ewH wH ∧ !enc2TapeDef.val ewR wR ∧
    !(vecSetDef RUni rQSim).val r1 rVec uq ∧
    !(vecSetDef RUni rWL).val r2 r1 ewL ∧
    !(vecSetDef RUni rWH).val r3 r2 ewH ∧
    !(vecSetDef RUni rWR).val out r3 ewR”

/-- `𝚺ᴬ₁` graph formula updating `rQL, rQH, rQR` from `qt`. -/
def setSimQueryDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “out rVec qt. ∃ qL qH qR eqL eqH eqR r1 r2,
    !programDef qL qt ∧ !coefficientDef qH qt ∧ !exponentDef qR qt ∧
    !enc2TapeDef.val eqL qL ∧ !enc2HeadDef.val eqH qH ∧ !enc2TapeDef.val eqR qR ∧
    !(vecSetDef RUni rQL).val r1 rVec eqL ∧
    !(vecSetDef RUni rQH).val r2 r1 eqH ∧
    !(vecSetDef RUni rQR).val out r2 eqR”

/-- Exact `𝚺ᴬ₁` graph formula for `packRegs RUni (setSimCfg (unpackRegs RUni rVec) cfg)`. -/
def setSimCfgExactDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “out rVec cfg. ∃ q w qt mid,
    !programDef q cfg ∧ !coefficientDef w cfg ∧ !exponentDef qt cfg ∧
    !setSimWorkDef.val mid rVec q w ∧ !setSimQueryDef.val out mid qt”

/-- Graph correspondence for `setSimCfgExactDef`. -/
@[simp] theorem setSimCfgExactDef_eval (out rVec cfg : V) :
    setSimCfgExactDef.val.Evalb ![out, rVec, cfg] ↔
      out = packRegs RUni (setSimCfg (unpackRegs RUni rVec) cfg) := by
  ul_fast_pa V
  have hW : ∀ o r q w : V, setSimWorkDef.val.Evalb ![o, r, q, w] ↔
      o = packRegs RUni (slotSet (slotSet (slotSet (slotSet (unpackRegs RUni r)
        rQSim (unaryWord q)) rWL (enc2Tape (program w))) rWH (enc2Head (coefficient w)))
        rWR (enc2Tape (exponent w))) := fun o r q w => by
    ul_evalb_simp [setSimWorkDef, unaryWordDef_eval, enc2TapeDef_eval, enc2HeadDef_eval,
      vecSetDef_eval, unpackRegs_packRegs]
  have hQ : ∀ o r qt : V, setSimQueryDef.val.Evalb ![o, r, qt] ↔
      o = packRegs RUni (slotSet (slotSet (slotSet (unpackRegs RUni r)
        rQL (enc2Tape (program qt))) rQH (enc2Head (coefficient qt))) rQR (enc2Tape (exponent qt))) := fun o r qt => by
    ul_evalb_simp [setSimQueryDef, enc2TapeDef_eval, enc2HeadDef_eval, vecSetDef_eval, unpackRegs_packRegs]
  ul_evalb_simp [setSimCfgExactDef, setSimCfg, hW, hQ, unpackRegs_packRegs]

/-- `setSimCfg` preserves `AllWords`. -/
theorem allWords_setSimCfg {regs : Fin RUni → V} (hW : AllWords regs) (cfg : V) :
    AllWords (setSimCfg regs cfg) :=
  allWords_slotSet (allWords_slotSet (allWords_slotSet (allWords_slotSet
    (allWords_slotSet (allWords_slotSet (allWords_slotSet hW (unaryWord_word _))
      (enc2Tape_word_and_lh _).1) (enc2Head_word_and_lh _).1)
      (enc2Tape_word_and_lh _).1) (enc2Tape_word_and_lh _).1)
      (enc2Head_word_and_lh _).1) (enc2Tape_word_and_lh _).1

/-- Total-length bound for `setSimCfg regs cfg` when `CfgValid e L cfg`. -/
theorem totLen_setSimCfg_le {regs : Fin RUni → V} {e L cfg : V}
    (hv : CfgValid e L cfg) :
    totLen (setSimCfg regs cfg) ≤ totLen regs + e + 2 * L + 4 := by
  ul_fast_pa V
  obtain ⟨hqe, _, _, _, _, _, _, hlen⟩ := hv
  let r1 := slotSet regs rQSim (unaryWord (program cfg))
  let r2 := slotSet r1 rWL (enc2Tape (program (coefficient cfg)))
  let r3 := slotSet r2 rWH (enc2Head (coefficient (coefficient cfg)))
  let r4 := slotSet r3 rWR (enc2Tape (exponent (coefficient cfg)))
  let r5 := slotSet r4 rQL (enc2Tape (program (exponent cfg)))
  let r6 := slotSet r5 rQH (enc2Head (coefficient (exponent cfg)))
  have h1 := totLen_slotSet_le_add regs rQSim (unaryWord (program cfg))
  have h2 := totLen_slotSet_le_add r1 rWL (enc2Tape (program (coefficient cfg)))
  have h3 := totLen_slotSet_le_add r2 rWH (enc2Head (coefficient (coefficient cfg)))
  have h4 := totLen_slotSet_le_add r3 rWR (enc2Tape (exponent (coefficient cfg)))
  have h5 := totLen_slotSet_le_add r4 rQL (enc2Tape (program (exponent cfg)))
  have h6 := totLen_slotSet_le_add r5 rQH (enc2Head (coefficient (exponent cfg)))
  have h7 := totLen_slotSet_le_add r6 rQR (enc2Tape (exponent (exponent cfg)))
  rw [lh_unaryWord] at h1
  rw [(enc2Tape_word_and_lh _).2] at h2 h4 h5 h7
  rw [(enc2Head_word_and_lh _).2] at h3 h6
  have hSum : totLen (setSimCfg regs cfg) ≤
      totLen regs + program cfg +
      2 * (len (program (coefficient cfg)) + len (exponent (coefficient cfg)) +
           len (program (exponent cfg)) + len (exponent (exponent cfg))) + 4 := by
    have hChain : totLen (setSimCfg regs cfg) ≤
        totLen regs + program cfg + 2 * len (program (coefficient cfg)) + 2 +
        2 * len (exponent (coefficient cfg)) + 2 * len (program (exponent cfg)) + 2 +
        2 * len (exponent (exponent cfg)) :=
      h7.trans (add_le_add_left (h6.trans (add_le_add_left (h5.trans
        (add_le_add_left (h4.trans (add_le_add_left (h3.trans (add_le_add_left (h2.trans
        (add_le_add_left h1 _)) _)) _)) _)) _)) _)
    have hEq : totLen regs + program cfg + 2 * len (program (coefficient cfg)) + 2 +
        2 * len (exponent (coefficient cfg)) + 2 * len (program (exponent cfg)) + 2 +
        2 * len (exponent (exponent cfg)) =
        totLen regs + program cfg +
        2 * (len (program (coefficient cfg)) + len (exponent (coefficient cfg)) +
             len (program (exponent cfg)) + len (exponent (exponent cfg))) + 4 := by
      simp only [mul_add]; rw [show (4 : V) = 2 + 2 by norm_num]; ac_rfl
    exact hChain.trans (le_of_eq hEq)
  exact hSum.trans (add_le_add_left (add_le_add (add_le_add_right hqe _)
    (Arithmetic.mul_le_mul_left hlen)) 4)

end Section1Helpers

/-! ## Section 2: Physical Universal `OracleTapeMachine` Simulator (`wLookupIns`, `wObserve`, `wSimStep`, `wSimTM`) -/

/-- Decode `lookupOracle e q wH qH`: preserves registers `0..15`, expects `16..29` to be `0`,
and leaves `rS0..rLoop` zero with:
- if `lookupOracle e q wH qH = 0`: `rObs = rQF = rQT = rOp = 0`;
- if `lookupOracle e q wH qH = ins1 + 1`: `rObs = [1]`, `rQF = unaryWord (program ins1)`,
  `rQT = unaryWord (coefficient ins1)`, `rOp = unaryWord (exponent ins1)`. -/
def wLookupIns : WProg RUni :=
  let computeIdx : WProg RUni :=
    .seq (wBranch2Head rWH .nop (wPushUnaryNat rS1 3) (wPushUnaryNat rS1 6))
      (wBranch2Head rQH .nop (wPushUnaryNat rS1 1) (wPushUnaryNat rS1 2))
  let decodeIns : WProg RUni :=
    .seq (wUnaryUnpair rS0 rQF rS1 rS2 rS3 rS4 rS5 rS6 rS7)
      (wUnaryUnpair rS1 rQT rOp rS2 rS3 rS4 rS5 rS6 rS7)
  let lookupCell : WProg RUni :=
    .seq computeIdx <|
    .seq (wUnaryNth rQF rS1 rS0 rObs rS2 rS3 rS4 rS5 rS6 rS7 rS8 rLoop) <|
    .popBranch rObs .nop
      (.seq (.push rObs true) decodeIns)
      (.seq (.push rObs true) decodeIns)
  .seq (wCopy rESim rS0 rS1) <|
  .seq (wCopy rQSim rS1 rS2) <|
  .seq (wUnaryNth rS0 rS1 rQF rQT rS2 rS3 rS4 rS5 rS6 rS7 rS8 rLoop) <|
  .popBranch rQT .nop lookupCell lookupCell

/-- Compute `rObs = unaryWord (observeOracle e cfg)` on a simulated configuration (`16..29` zero),
leaving `0..15` preserved and `rQF, rQT, rOp, rS0..rLoop` zero. -/
def wObserve : WProg RUni :=
  let onFound : WProg RUni :=
    .seq (wClear rQF) <|
    .seq (wClear rQT) <|
    .popBranch rOp
      (wBranch2Head rWH .nop (.push rObs true) (.seq (.push rObs true) (.push rObs true)))
      (wClear rOp)
      (wClear rOp)
  .seq wLookupIns <|
  .popBranch rObs .nop onFound onFound

/-- Test whether unary `srcReg < rELen`, leaving `srcReg` and `rELen` preserved, `rS0..rS3` zero,
and setting `rS4 = 0` iff `srcReg < rELen` (else `rS4 = [1]`). -/
def wCheckGeELen (srcReg : Fin RUni) : WProg RUni :=
  .seq (wCopy srcReg rS0 rS1) <|
  .seq (wUnarySubFlag rS0 rELen rS1 rS2 rS3 rS4) <|
  wClear rS0

/-- Execute a single simulated transition `stepCfgByAnswer e cfg (OVal param (cfgQueryWord cfg))`
on registers `6..15` (with `rELen = unaryWord (len e)` and `16..29` zero), preserving `0..8`
and restoring `16..29` to zero. -/
def wSimStep : WProg RUni :=
  let setQFromQF : WProg RUni :=
    .seq (wClear rQT) (.seq (wClear rQSim) (wRevMove rQF rQSim))
  let clearDecoded : WProg RUni :=
    .seq (wClear rQF) (.seq (wClear rQT) (wClear rOp))
  let doWork (op : Nat) : WProg RUni :=
    .seq setQFromQF (wSimTapeOp op rWL rWH rWR)
  let doQuery (op : Nat) : WProg RUni :=
    .seq setQFromQF (wSimTapeOp op rQL rQH rQR)
  let doOracleQuery : WProg RUni :=
    .seq (wCheckGeELen rQT) <|
    .popBranch rS4
      (.seq (wCopy rQR rS1 rS2) <|
       .seq (wBranch2Head rQH (wPush2 rS1 0) (wPush2 rS1 1) (wPush2 rS1 2)) <|
       .seq (wExtractFromEnc2 rS1 rS0) <|
       .queryBranch rS0
         (.seq (wClear rS0) (.seq (wClear rQT) (.seq (wClear rQSim) (wRevMove rQF rQSim))))
         (.seq (wClear rS0) (.seq (wClear rQF) (.seq (wClear rQSim) (wRevMove rQT rQSim)))))
      (.seq (wClear rQF) (wClear rQT))
      (.seq (wClear rQF) (wClear rQT))
  let branchOp : WProg RUni :=
    let pop1 (onE onB : WProg RUni) : WProg RUni := .popBranch rOp onE onB onB
    pop1 (.seq (wClear rQF) (wClear rQT)) <|
    pop1 (doWork 1) <|
    pop1 (doWork 2) <|
    pop1 (doWork 3) <|
    pop1 (doWork 4) <|
    pop1 (doWork 5) <|
    pop1 (doQuery 1) <|
    pop1 (doQuery 2) <|
    pop1 (doQuery 3) <|
    pop1 (doQuery 4) <|
    pop1 (doQuery 5) <|
    pop1 doOracleQuery clearDecoded
  .seq wLookupIns <|
  .popBranch rObs .nop
    (.seq (wCheckGeELen rQF) (.popBranch rS4 branchOp clearDecoded clearDecoded))
    (.seq (wCheckGeELen rQF) (.popBranch rS4 branchOp clearDecoded clearDecoded))

/-- Clear all simulator state registers `rESim..rObs` (`6..19`). -/
def wClearSim : WProg RUni :=
  .seq (wClear rESim) <| .seq (wClear rELen) <| .seq (wClear rSteps) <|
  .seq (wClear rQSim) <| .seq (wClear rWL) <| .seq (wClear rWH) <|
  .seq (wClear rWR) <| .seq (wClear rQL) <| .seq (wClear rQH) <|
  .seq (wClear rQR) <| .seq (wClear rQF) <| .seq (wClear rQT) <|
  .seq (wClear rOp) (wClear rObs)

/-- Full physical two-tape simulator: given `rESim = unaryWord e`, `rSteps = unaryWord steps`,
input word in `inReg` (`inReg ∈ {rX, rPair}`), and `rELen, rQSim..rLoop` all zero, initializes
the two-bit tapes from `inReg`, executes `steps` simulated transitions of `e`, and computes
`rObs = unaryWord (observeOracle e cfg)` with `rQSim..rQR` holding `cfg = π₁ (execOracle ...)`. -/
def wSimTM (inReg : Fin RUni) : WProg RUni :=
  .seq (wCopy rESim rS0 rS1) <|
  .seq (wUnaryLen rS0 rELen rS1 rS2 rS3 rS4 rS5 rS6 rS7 rS8) <|
  .seq (wInitWorkTape inReg rS0 rS1 rWH rWR) <|
  .seq (wPush2 rQH 0) <|
  .seq (.whilePop rSteps wSimStep wSimStep) wObserve

section Section2SimProofs
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]

private theorem nth_le_self (e q : V) : e.[q] ≤ e := by
  ul_fast_pa V
  by_cases hq : q < len e
  · have hNE : tailIter e q ≠ 0 := mt (tailIter_props e q).1.mp (not_le_of_gt hq)
    rcases nil_or_adjoin (tailIter e q) with h0 | ⟨hd, tl, hEq⟩
    · exact absurd h0 hNE
    · have hHd : hd = e.[q] := by
        have := (tailIter_props e q).2; rw [hEq, fstIdx_adjoin] at this; exact this
      have hPair : ⟪hd, tl⟫ ≤ e :=
        (le_trans le_self_add (le_of_eq (by rw [hEq, adjoin_def]))).trans (tailIter_le e q)
      rw [← hHd]; exact (by simp : hd ≤ ⟪hd, tl⟫).trans hPair
  · have h0 : tailIter e q = 0 := (tailIter_props e q).1.mpr (le_of_not_gt hq)
    have hZ : e.[q] = 0 := by
      have := (tailIter_props e q).2; rw [h0] at this; simpa [fstIdx, pi₁_zero] using this.symm
    rw [hZ]; exact Arithmetic.zero_le e

private theorem sq_lin_expand (a b Z : V) :
    (a * Z + b) * (a * Z + b) = (a * a) * Z * Z + (2 * a * b) * Z + b * b := by
  ul_fast_pa V
  rw [add_mul, mul_add (a * Z), mul_add b, two_mul a, add_mul, add_mul]
  have h1 : (a * Z) * (a * Z) = (a * a) * Z * Z := by ac_rfl
  have h2 : (a * Z) * b = a * b * Z := by ac_rfl
  have h3 : b * (a * Z) = a * b * Z := by ac_rfl
  rw [h1, h2, h3]; ac_rfl

private theorem lt_three_cases {a : V} (ha : a < 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  ul_fast_pa V
  rcases zero_or_succ a with rfl | ⟨a1, rfl⟩
  · exact Or.inl rfl
  · rcases zero_or_succ a1 with rfl | ⟨a2, rfl⟩
    · exact Or.inr (Or.inl (by simp))
    · rcases zero_or_succ a2 with rfl | ⟨a3, rfl⟩
      · exact Or.inr (Or.inr (by rw [zero_add, one_add_one_eq_two]))
      · exfalso; refine not_le_of_gt ha ?_
        rw [show (3 : V) = 0 + 1 + 1 + 1 by norm_num]
        exact add_le_add_left (add_le_add_left (add_le_add_left (Arithmetic.zero_le a3) 1) 1) 1

private theorem z_le_500Z (Z : V) : Z ≤ 500 * Z + 2000 := by
  ul_fast_pa V
  have h1 : Z ≤ 500 * Z := by rw [show (500 : V) = 1 + 499 by norm_num, add_mul, one_mul]; exact le_self_add
  exact h1.trans le_self_add

private theorem mul_le_500Z {k : V} (hk : k ≤ 500) {c : V} (hc : c ≤ 2000) (Z : V) :
    k * Z + c ≤ 500 * Z + 2000 := by
  ul_fast_pa V
  exact add_le_add (Arithmetic.mul_le_mul_right hk) hc

private theorem wStep_le_wSimUnit {M Z : V} (hM : M ≤ 500 * Z + 2000) :
    10 * M + 10 * (RUni : V) + 6 ≤ wSimUnit Z := by
  ul_fast_pa V
  refine le_trans ?_ (wUnit_le_wSimUnit (le_refl _))
  dsimp only [wUnit]
  exact (add_le_add_left (add_le_add_left (Arithmetic.mul_le_mul_left hM) _) 6).trans
    (add_le_add_right (by norm_num) _)

private theorem wClear_sim {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (r : Fin RUni) (param : V) (st : Fin RUni → V)
    (Z : V) (hW : AllWords st) (hT : totLen st ≤ 500 * Z + 2000) (hL : lh (st r) ≤ Z) :
    WRunV hO (wClear r) param st (slotSet st r 0) 0 ((Z + 1) * wSimUnit Z) := by
  ul_fast_pa V
  refine (wClear_runV hO r param st hW).weaken (mul_le_mul_v (add_le_add_left hL 1) ?_)
  calc 10 * totLen st + 10 * (RUni : V) + 7 ≤ wUnit RUni (500 * Z + 2000) := by
        dsimp only [wUnit]
        exact (add_le_add_left (add_le_add_left (Arithmetic.mul_le_mul_left hT) _) 7).trans
          (add_le_add_right (by norm_num) _)
    _ ≤ wSimUnit Z := wUnit_le_wSimUnit (le_refl _)

private theorem wUnpair_bound_le_wSimUnit {M x Z : V} (hM : M ≤ 500 * Z + 2000) (hx : x ≤ Z) :
    (x + 5) * ((3 * x + 8) * (10 * wUnit RUni (RUni * (RUni * (M + 4 * x + 8) + 4 * x + 8)))) ≤
      wSimUnit Z := by
  ul_fast_pa V
  have hI : x ≤ 500 * Z + 2000 := hx.trans (z_le_500Z Z)
  dsimp only [wSimUnit, wPoly, RUni]
  refine mul_le_mul_v (add_le_add_left hI 5) (mul_le_mul_v
    (add_le_add_left (Arithmetic.mul_le_mul_left hI) 8)
    (Arithmetic.mul_le_mul_left (wUnit_mono (Arithmetic.mul_le_mul_left (add_le_add_left
      (add_le_add (Arithmetic.mul_le_mul_left (add_le_add_left
        (add_le_add hM (Arithmetic.mul_le_mul_left hI)) 8))
        (Arithmetic.mul_le_mul_left hI)) 8)))))

/-- Exact `WRunV` specification of `wLookupIns` within `30 * (Z + 10) * wSimUnit Z`. -/
theorem wLookupIns_runV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (param : V) (regs : Fin RUni → V)
    (e q wH qH Z : V) (hW : AllWords regs)
    (he : regs rESim = unaryWord e) (hq : regs rQSim = unaryWord q)
    (hwH : regs rWH = enc2Head wH) (hqH : regs rQH = enc2Head qH)
    (hwH3 : wH < 3) (hqH3 : qH < 3)
    (hBlank : ∀ j : Fin RUni, 16 ≤ j.val → regs j = 0)
    (hTotZ : totLen regs ≤ Z) (heZ : e ≤ Z) (hqZ : q ≤ Z) :
    let ins := lookupOracle e q wH qH
    let rOut :=
      if ins = 0 then regs
      else slotSet (slotSet (slotSet (slotSet regs
        rQF (unaryWord (program (ins - 1))))
        rQT (unaryWord (coefficient (ins - 1))))
        rOp (unaryWord (exponent (ins - 1))))
        rObs (unaryWord 1)
    WRunV hO wLookupIns param regs rOut 0 ((30 * Z + 200) * wSimUnit Z) := by
  classical
  ul_fast_pa V
  have h10 : (1 : V) ≠ 0 := Arithmetic.one_ne_zero
  have h20 : (2 : V) ≠ 0 := by norm_num
  have h21 : (2 : V) ≠ 1 := by norm_num
  have hZ0 : (0 : V) ≤ Z := Arithmetic.zero_le Z
  have hBlankAt : ∀ (j : Fin RUni), (16 ≤ j.val) → regs j = 0 := hBlank
  -- Step 1: copy rESim -> rS0
  have hC1 := (wCopy_runV hO (src := rESim) (dst := rS0) (tmp := rS1)
    (by decide) (by decide) (by decide) param regs hW
    (hBlankAt rS1 (by decide))).weaken (b2 := (Z + 2) * (5 * wSimUnit Z)) (by
      rw [hBlankAt rS0 (by decide), show lh (0 : V) = 0 by simp, zero_add, he, lh_unaryWord]
      refine mul_le_mul_v (add_le_add_left heZ 2) (Arithmetic.mul_le_mul_left (wUnit_le_wSimUnit ?_))
      calc 2 * totLen regs ≤ 2 * Z := Arithmetic.mul_le_mul_left hTotZ
        _ ≤ 500 * Z + 2000 := (Arithmetic.mul_le_mul_right (by norm_num)).trans le_self_add)
  let s1 := slotSet regs rS0 (unaryWord e)
  rw [he] at hC1
  have hW1 : AllWords s1 := allWords_slotSet hW (unaryWord_word e)
  have hT1 : totLen s1 ≤ 2 * Z := by
    have := totLen_slotSet_le_add regs rS0 (unaryWord e)
    rw [lh_unaryWord] at this; rw [two_mul]; exact this.trans (add_le_add hTotZ heZ)
  -- Step 2: copy rQSim -> rS1
  have hC2 := (wCopy_runV hO (src := rQSim) (dst := rS1) (tmp := rS2)
    (by decide) (by decide) (by decide) param s1 hW1
    (by simp [s1, slotSet, hBlankAt rS2 (by decide)])).weaken (b2 := (Z + 2) * (5 * wSimUnit Z)) (by
      simp only [s1, slotSet, show rS1 ≠ rS0 by decide, show rQSim ≠ rS0 by decide, ↓reduceIte,
        hBlankAt rS1 (by decide), show lh (0 : V) = 0 by simp, zero_add, hq, lh_unaryWord]
      refine mul_le_mul_v (add_le_add_left hqZ 2) (Arithmetic.mul_le_mul_left (wUnit_le_wSimUnit ?_))
      calc 2 * totLen s1 ≤ 2 * (2 * Z) := Arithmetic.mul_le_mul_left hT1
        _ = 4 * Z := by rw [← mul_assoc]; norm_num
        _ ≤ 500 * Z + 2000 := (Arithmetic.mul_le_mul_right (by norm_num)).trans le_self_add)
  let s2 := slotSet s1 rS1 (unaryWord q)
  have hC2' : WRunV hO (wCopy rQSim rS1 rS2) param s1 s2 0 ((Z + 2) * (5 * wSimUnit Z)) := by
    simpa [s2, s1, slotSet, hq] using hC2
  have hW2 : AllWords s2 := allWords_slotSet hW1 (unaryWord_word q)
  have hT2 : totLen s2 ≤ 3 * Z := by
    have := totLen_slotSet_le_add s1 rS1 (unaryWord q)
    rw [lh_unaryWord] at this
    calc totLen s2 ≤ totLen s1 + q := this
      _ ≤ 2 * Z + Z := add_le_add hT1 hqZ
      _ = 3 * Z := by rw [show (3 : V) = 2 + 1 by norm_num, add_mul, one_mul]
  -- Step 3: wUnaryNth rS0 rS1 rQF rQT rS2..rS8 rLoop
  have hN1 := (wUnaryNth_runV hO (eReg := rS0) (idxReg := rS1) (outReg := rQF) (okReg := rQT)
    (aReg := rS2) (bReg := rS3) (mReg := rS4) (oddReg := rS5) (tmpA := rS6) (tmpB := rS7)
    (flagReg := rS8) (resFlag := rLoop) (by decide) param s2 e q hW2
    (by simp [s2, s1, slotSet]) (by simp [s2, slotSet])
    (by simp [s2, s1, slotSet, hBlankAt rQF (by decide)])
    (by simp [s2, s1, slotSet, hBlankAt rQT (by decide)])
    (by simp [s2, s1, slotSet, hBlankAt rS2 (by decide)])
    (by simp [s2, s1, slotSet, hBlankAt rS3 (by decide)])
    (by simp [s2, s1, slotSet, hBlankAt rS4 (by decide)])
    (by simp [s2, s1, slotSet, hBlankAt rS5 (by decide)])
    (by simp [s2, s1, slotSet, hBlankAt rS6 (by decide)])
    (by simp [s2, s1, slotSet, hBlankAt rS7 (by decide)])
    (by simp [s2, s1, slotSet, hBlankAt rS8 (by decide)])
    (by simp [s2, s1, slotSet, hBlankAt rLoop (by decide)])).weaken
      (b2 := (2 * Z + 5) * (6 * wSimUnit Z)) (by
      refine mul_le_mul_v (add_le_add_left (by rw [two_mul]; exact add_le_add heZ hqZ) 5)
        (Arithmetic.mul_le_mul_left (wPoly_le_wSimUnit ?_))
      dsimp only [RUni]
      calc (30 : V) * (totLen s2 + e + q + 4) ≤ 30 * (3 * Z + Z + Z + 4) :=
            Arithmetic.mul_le_mul_left (add_le_add_left (add_le_add (add_le_add hT2 heZ) hqZ) 4)
        _ = 150 * Z + 120 := by
            rw [show (3 : V) * Z + Z + Z = 5 * Z by
              rw [show (5 : V) = 3 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]]
            rw [mul_add, ← mul_assoc]; norm_num
        _ ≤ 500 * Z + 2000 := mul_le_500Z (by norm_num) (by norm_num) Z)
  let s3 := slotSet (slotSet (slotSet (slotSet s2 rS0 0) rS1 0)
    rQF (if q < len e then unaryWord e.[q] else 0)) rQT (if q < len e then unaryWord 1 else 0)
  have hS3Clean : s3 = slotSet (slotSet regs rQF (if q < len e then unaryWord e.[q] else 0))
      rQT (if q < len e then unaryWord 1 else 0) := by
    funext j; rcases j with ⟨i, hi⟩; dsimp only [RUni] at hi
    match i with
    | 16 | 17 | 20 | 21 => simp [s3, s2, s1, slotSet, hBlankAt rS0 (by decide), hBlankAt rS1 (by decide)]
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
    | 18 | 19 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => simp [s3, s2, s1, slotSet]
    | _ + 30 => omega
  change WRunV hO _ param s2 s3 0 _ at hN1
  rw [hS3Clean] at hN1
  let s3' := slotSet (slotSet regs rQF (if q < len e then unaryWord e.[q] else 0))
    rQT (if q < len e then unaryWord 1 else 0)
  have hW3 : AllWords s3' := allWords_slotSet
    (allWords_slotSet hW (by split_ifs; exact unaryWord_word _; exact word_zero))
    (by split_ifs; exact unaryWord_word _; exact word_zero)
  have hRowLe : e.[q] ≤ e := nth_le_self e q
  have hT3 : totLen s3' ≤ 2 * Z + 1 := by
    have h1 := totLen_slotSet_le_add regs rQF (if q < len e then unaryWord e.[q] else 0)
    have h2 := totLen_slotSet_le_add (slotSet regs rQF (if q < len e then unaryWord e.[q] else 0))
      rQT (if q < len e then unaryWord 1 else 0)
    have hL1 : lh (if q < len e then unaryWord e.[q] else 0) ≤ Z := by
      split_ifs; · rw [lh_unaryWord]; exact hRowLe.trans heZ
      · simp [hZ0]
    have hL2 : lh (if q < len e then unaryWord (1 : V) else 0) ≤ 1 := by
      split_ifs; · rw [lh_unaryWord]
      · simp
    calc totLen s3' ≤ totLen regs + lh _ + lh _ := h2.trans (add_le_add_left h1 _)
      _ ≤ Z + Z + 1 := add_le_add (add_le_add hTotZ hL1) hL2
      _ = 2 * Z + 1 := by rw [two_mul]
  -- Step 4: branch on rQT
  let rOut :=
    if lookupOracle e q wH qH = 0 then regs
    else slotSet (slotSet (slotSet (slotSet regs
      rQF (unaryWord (program (lookupOracle e q wH qH - 1))))
      rQT (unaryWord (coefficient (lookupOracle e q wH qH - 1))))
      rOp (unaryWord (exponent (lookupOracle e q wH qH - 1))))
      rObs (unaryWord 1)
  dsimp only [wLookupIns]
  refine (WRunV.seq_cont hC1 (WRunV.seq_cont hC2' (WRunV.seq_cont hN1 (b2 := (8 * Z + 150) * wSimUnit Z) ?_))).weaken (le_of_eq (by
    rw [← mul_assoc (Z + 2) 5, ← mul_assoc (2 * Z + 5) 6, ← add_mul, ← add_mul, ← add_mul]
    congr 1
    rw [add_mul Z 2, add_mul (2 * Z) 5, mul_comm Z 5, mul_comm (2 * Z) 6, ← mul_assoc 6 2,
      show (2 : V) * 5 = 10 by norm_num, show (6 : V) * 2 = 12 by norm_num,
      show (5 : V) * 6 = 30 by norm_num]
    calc 5 * Z + 10 + (5 * Z + 10 + (12 * Z + 30 + (8 * Z + 150)))
        = (5 + 5 + 12 + 8) * Z + (10 + 10 + 30 + 150) := by simp only [add_mul]; ac_rfl
      _ = 30 * Z + 200 := by norm_num))
  · change WRunV hO _ param s3' rOut 0 ((8 * Z + 150) * wSimUnit Z)
    by_cases hqLen : q < len e
    · have hS3QT : s3' rQT = 0 ⁀' 1 := by simp [s3', slotSet, hqLen, unaryWord_one]
      let s4 := slotSet s3' rQT 0
      have hS4Eq : s4 = slotSet regs rQF (unaryWord e.[q]) := by
        funext j; by_cases h1 : j = rQT
        · rw [h1]; simp [s4, slotSet, hBlankAt rQT (by decide)]
        · by_cases h2 : j = rQF
          · rw [h2]; simp [s4, s3', slotSet, h1, hqLen]
          · simp [s4, s3', slotSet, h1, h2]
      have hW4 : AllWords s4 := allWords_slotSet hW3 word_zero
      have hT4 : totLen s4 ≤ 2 * Z := by
        rw [hS4Eq]
        have := totLen_slotSet_le_add regs rQF (unaryWord e.[q])
        rw [lh_unaryWord] at this; rw [two_mul]; exact this.trans (add_le_add hTotZ (hRowLe.trans heZ))
      -- Compute idx2 = 3 * wH + qH in rS1
      have hIdx1 : WRunV hO (wBranch2Head rWH .nop (wPushUnaryNat rS1 3) (wPushUnaryNat rS1 6))
          param s4 (slotSet s4 rS1 (unaryWord (3 * wH))) 0 (12 * wSimUnit Z) := by
        have hW4T : totLen s4 + 6 ≤ 500 * Z + 2000 :=
          (add_le_add_left hT4 6).trans (mul_le_500Z (by norm_num) (by norm_num) Z)
        refine (wBranch2Head_runV hO rWH _ _ _ param s4 _ wH (8 * wSimUnit Z) 0 hW4 hwH3
          (by rw [hS4Eq]; simp [slotSet, hwH]) ?_).weaken ?_
        · rcases lt_three_cases hwH3 with rfl | rfl | rfl
          · simp only [↓reduceIte, mul_zero, unaryWord_zero]
            have hEq : s4 = slotSet s4 rS1 0 := by
              funext j; by_cases hj : j = rS1
              · rw [hj, hS4Eq]; simp [slotSet, hBlankAt rS1 (by decide)]
              · simp [slotSet, hj]
            rw [← hEq]; exact (WRunV.nop hO param s4).weaken
              ((one_le_wSimUnit Z).trans (by rw [show (8 : V) = 1 + 7 by norm_num, add_mul, one_mul]; exact le_self_add))
          · simp only [h10, ↓reduceIte, mul_one]
            have hp := (wPushUnaryNat_runV hO rS1 3 param s4 hW4).weaken (b2 := 8 * wSimUnit Z) (by
              simp only [Nat.cast_ofNat]
              calc (3 + 1 : V) * wUnit RUni (totLen s4 + 3) ≤ 4 * wSimUnit Z := by
                    rw [show (3 : V) + 1 = 4 by norm_num]
                    exact Arithmetic.mul_le_mul_left (wUnit_le_wSimUnit ((add_le_add_right (by norm_num) _).trans hW4T))
                _ ≤ 8 * wSimUnit Z := Arithmetic.mul_le_mul_right (by norm_num))
            have hEq : slotSet s4 rS1 (concatWord (s4 rS1) (unaryWord (3 : V))) = slotSet s4 rS1 (unaryWord 3) := by
              have h0 : s4 rS1 = 0 := by rw [hS4Eq]; simp [slotSet, hBlankAt rS1 (by decide)]
              rw [h0, concatWord_zero_left (unaryWord_word 3)]
            simpa [Nat.cast_ofNat, hEq] using hp
          · simp only [h20, h21, ↓reduceIte, show (3 : V) * 2 = 6 by norm_num]
            have hp := (wPushUnaryNat_runV hO rS1 6 param s4 hW4).weaken (b2 := 8 * wSimUnit Z) (by
              simp only [Nat.cast_ofNat]
              calc (6 + 1 : V) * wUnit RUni (totLen s4 + 6) ≤ 7 * wSimUnit Z := by
                    rw [show (6 : V) + 1 = 7 by norm_num]
                    exact Arithmetic.mul_le_mul_left (wUnit_le_wSimUnit hW4T)
                _ ≤ 8 * wSimUnit Z := Arithmetic.mul_le_mul_right (by norm_num))
            have hEq : slotSet s4 rS1 (concatWord (s4 rS1) (unaryWord (6 : V))) = slotSet s4 rS1 (unaryWord 6) := by
              have h0 : s4 rS1 = 0 := by rw [hS4Eq]; simp [slotSet, hBlankAt rS1 (by decide)]
              rw [h0, concatWord_zero_left (unaryWord_word 6)]
            simpa [Nat.cast_ofNat, hEq] using hp
        · rw [show (12 : V) = 4 + 8 by norm_num, add_mul]
          exact add_le_add_left (Arithmetic.mul_le_mul_left (wUnit_le_wSimUnit ((add_le_add_right (by norm_num) _).trans hW4T))) _
      let s5 := slotSet s4 rS1 (unaryWord (3 * wH))
      have hW5 : AllWords s5 := allWords_slotSet hW4 (unaryWord_word _)
      have h3wH : 3 * wH ≤ 6 := by
        rcases lt_three_cases hwH3 with rfl | rfl | rfl <;> norm_num
      have hT5 : totLen s5 ≤ 2 * Z + 6 := by
        have := totLen_slotSet_le_add s4 rS1 (unaryWord (3 * wH))
        rw [lh_unaryWord] at this; exact this.trans (add_le_add hT4 h3wH)
      have hIdx2 : WRunV hO (wBranch2Head rQH .nop (wPushUnaryNat rS1 1) (wPushUnaryNat rS1 2))
          param s5 (slotSet s4 rS1 (unaryWord (3 * wH + qH))) 0 (12 * wSimUnit Z) := by
        have hW5T : totLen s5 + 2 ≤ 500 * Z + 2000 := by
          calc totLen s5 + 2 ≤ (2 * Z + 6) + 2 := add_le_add_left hT5 2
            _ = 2 * Z + 8 := by rw [add_assoc]; norm_num
            _ ≤ 500 * Z + 2000 := mul_le_500Z (by norm_num) (by norm_num) Z
        refine (wBranch2Head_runV hO rQH .nop (wPushUnaryNat rS1 1) (wPushUnaryNat rS1 2)
          param s5 (slotSet s4 rS1 (unaryWord (3 * wH + qH))) qH (8 * wSimUnit Z) 0 hW5 hqH3
          (by simp [s5, hS4Eq, slotSet, hqH]) ?_).weaken ?_
        · have hCatU : ∀ a b : V, concatWord (unaryWord a) (unaryWord b) = unaryWord (a + b) := fun a b => by
            induction b using ISigma1.sigma1_succ_induction
            · definability
            case zero => simp [concatWord_zero_right (unaryWord_word a)]
            case succ b ih =>
              rw [unaryWord_succ, concatWord_seqCons (unaryWord_word a) (unaryWord_word b) (by norm_num),
                ih, ← add_assoc, unaryWord_succ]
          rcases lt_three_cases hqH3 with rfl | rfl | rfl
          · simp only [↓reduceIte, add_zero]
            exact (WRunV.nop hO param s5).weaken
              ((one_le_wSimUnit Z).trans (by rw [show (8 : V) = 1 + 7 by norm_num, add_mul, one_mul]; exact le_self_add))
          · simp only [h10, ↓reduceIte]
            have hp := (wPushUnaryNat_runV hO rS1 1 param s5 hW5).weaken (b2 := 8 * wSimUnit Z) (by
              simp only [Nat.cast_one]
              calc (1 + 1 : V) * wUnit RUni (totLen s5 + 1) ≤ 2 * wSimUnit Z := by
                    rw [one_add_one_eq_two]
                    exact Arithmetic.mul_le_mul_left (wUnit_le_wSimUnit ((add_le_add_right (by norm_num) _).trans hW5T))
                _ ≤ 8 * wSimUnit Z := Arithmetic.mul_le_mul_right (by norm_num))
            have hEq : slotSet s5 rS1 (concatWord (s5 rS1) (unaryWord (1 : V))) =
                slotSet s4 rS1 (unaryWord (3 * wH + 1)) := by
              funext j; by_cases hj : j = rS1
              · rw [hj]; simp only [s5, slotSet, ↓reduceIte, hCatU]
              · simp [s5, slotSet, hj]
            rw [Nat.cast_one, hEq] at hp; exact hp
          · simp only [h20, h21, ↓reduceIte]
            have hp := (wPushUnaryNat_runV hO rS1 2 param s5 hW5).weaken (b2 := 8 * wSimUnit Z) (by
              simp only [Nat.cast_ofNat]
              calc (2 + 1 : V) * wUnit RUni (totLen s5 + 2) ≤ 3 * wSimUnit Z := by
                    rw [show (2 : V) + 1 = 3 by norm_num]
                    exact Arithmetic.mul_le_mul_left (wUnit_le_wSimUnit hW5T)
                _ ≤ 8 * wSimUnit Z := Arithmetic.mul_le_mul_right (by norm_num))
            have hEq : slotSet s5 rS1 (concatWord (s5 rS1) (unaryWord (2 : V))) =
                slotSet s4 rS1 (unaryWord (3 * wH + 2)) := by
              funext j; by_cases hj : j = rS1
              · rw [hj]; simp only [s5, slotSet, ↓reduceIte, hCatU]
              · simp [s5, slotSet, hj]
            rw [Nat.cast_ofNat, hEq] at hp; exact hp
        · rw [show (12 : V) = 4 + 8 by norm_num, add_mul]
          exact add_le_add_left (Arithmetic.mul_le_mul_left (wUnit_le_wSimUnit hW5T)) _
      let s6 := slotSet s4 rS1 (unaryWord (3 * wH + qH))
      have hW6 : AllWords s6 := allWords_slotSet hW4 (unaryWord_word _)
      have hIdxLe : 3 * wH + qH ≤ 8 := by
        have hq2 : qH ≤ 2 := by rcases lt_three_cases hqH3 with rfl | rfl | rfl <;> norm_num
        calc 3 * wH + qH ≤ 6 + 2 := add_le_add h3wH hq2
          _ = 8 := by norm_num
      have hT6 : totLen s6 ≤ 2 * Z + 8 := by
        have := totLen_slotSet_le_add s4 rS1 (unaryWord (3 * wH + qH))
        rw [lh_unaryWord] at this; exact this.trans (add_le_add hT4 hIdxLe)
      -- 2nd wUnaryNth: rQF = e.[q], rS1 = 3*wH + qH, out = rS0, ok = rObs
      have hN2 := (wUnaryNth_runV hO (eReg := rQF) (idxReg := rS1) (outReg := rS0) (okReg := rObs)
        (aReg := rS2) (bReg := rS3) (mReg := rS4) (oddReg := rS5) (tmpA := rS6) (tmpB := rS7)
        (flagReg := rS8) (resFlag := rLoop) (by decide) param s6 e.[q] (3 * wH + qH) hW6
        (by simp [s6, hS4Eq, slotSet]) (by simp [s6, slotSet])
        (by simp [s6, hS4Eq, slotSet, hBlankAt rS0 (by decide)])
        (by simp [s6, hS4Eq, slotSet, hBlankAt rObs (by decide)])
        (by simp [s6, hS4Eq, slotSet, hBlankAt rS2 (by decide)])
        (by simp [s6, hS4Eq, slotSet, hBlankAt rS3 (by decide)])
        (by simp [s6, hS4Eq, slotSet, hBlankAt rS4 (by decide)])
        (by simp [s6, hS4Eq, slotSet, hBlankAt rS5 (by decide)])
        (by simp [s6, hS4Eq, slotSet, hBlankAt rS6 (by decide)])
        (by simp [s6, hS4Eq, slotSet, hBlankAt rS7 (by decide)])
        (by simp [s6, hS4Eq, slotSet, hBlankAt rS8 (by decide)])
        (by simp [s6, hS4Eq, slotSet, hBlankAt rLoop (by decide)])).weaken
          (b2 := (Z + 13) * (6 * wSimUnit Z)) (by
          refine mul_le_mul_v (by
            calc e.[q] + (3 * wH + qH) + 5 ≤ Z + 8 + 5 := add_le_add_left (add_le_add (hRowLe.trans heZ) hIdxLe) 5
              _ = Z + 13 := by rw [add_assoc]; norm_num)
            (Arithmetic.mul_le_mul_left (wPoly_le_wSimUnit ?_))
          dsimp only [RUni]
          calc (30 : V) * (totLen s6 + e.[q] + (3 * wH + qH) + 4)
              ≤ 30 * (2 * Z + 8 + Z + 8 + 4) :=
                Arithmetic.mul_le_mul_left (add_le_add_left (add_le_add (add_le_add hT6 (hRowLe.trans heZ)) hIdxLe) 4)
            _ = 90 * Z + 600 := by
                have hA : 2 * Z + 8 + Z + 8 + 4 = 3 * Z + 20 := by
                  rw [show (3 : V) = 2 + 1 by norm_num, add_mul, one_mul, show (20 : V) = 8 + 8 + 4 by norm_num]; ac_rfl
                rw [hA, mul_add, ← mul_assoc]; norm_num
            _ ≤ 500 * Z + 2000 := mul_le_500Z (by norm_num) (by norm_num) Z)
      let s7 := slotSet (slotSet (slotSet (slotSet s6 rQF 0) rS1 0)
        rS0 (if 3 * wH + qH < len e.[q] then unaryWord e.[q].[3 * wH + qH] else 0))
        rObs (if 3 * wH + qH < len e.[q] then unaryWord 1 else 0)
      have hS7Clean : s7 = slotSet (slotSet regs rS0
          (if 3 * wH + qH < len e.[q] then unaryWord e.[q].[3 * wH + qH] else 0))
          rObs (if 3 * wH + qH < len e.[q] then unaryWord 1 else 0) := by
        funext j; rcases j with ⟨i, hi⟩; dsimp only [RUni] at hi
        match i with
        | 16 | 19 | 20 | 21 => simp [s7, s6, hS4Eq, slotSet, hBlankAt rS1 (by decide), hBlankAt rQF (by decide)]
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
        | 17 | 18 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => simp [s7, s6, hS4Eq, slotSet]
        | _ + 30 => omega
      change WRunV hO _ param s6 s7 0 _ at hN2
      rw [hS7Clean] at hN2
      let s7' := slotSet (slotSet regs rS0
          (if 3 * wH + qH < len e.[q] then unaryWord e.[q].[3 * wH + qH] else 0))
          rObs (if 3 * wH + qH < len e.[q] then unaryWord 1 else 0)
      have hW7 : AllWords s7' := allWords_slotSet
        (allWords_slotSet hW (by split_ifs; exact unaryWord_word _; exact word_zero))
        (by split_ifs; exact unaryWord_word _; exact word_zero)
      have hCellLe : e.[q].[3 * wH + qH] ≤ Z := ((nth_le_self _ _).trans hRowLe).trans heZ
      have hT7 : totLen s7' ≤ 2 * Z + 1 := by
        have h1 := totLen_slotSet_le_add regs rS0 (if 3 * wH + qH < len e.[q] then unaryWord e.[q].[3 * wH + qH] else 0)
        have h2 := totLen_slotSet_le_add (slotSet regs rS0 (if 3 * wH + qH < len e.[q] then unaryWord e.[q].[3 * wH + qH] else 0))
          rObs (if 3 * wH + qH < len e.[q] then unaryWord 1 else 0)
        have hL1 : lh (if 3 * wH + qH < len e.[q] then unaryWord e.[q].[3 * wH + qH] else 0) ≤ Z := by
          split_ifs; · rw [lh_unaryWord]; exact hCellLe
          · simp [hZ0]
        have hL2 : lh (if 3 * wH + qH < len e.[q] then unaryWord (1 : V) else 0) ≤ 1 := by
          split_ifs; · rw [lh_unaryWord]
          · simp
        calc totLen s7' ≤ totLen regs + lh _ + lh _ := h2.trans (add_le_add_left h1 _)
          _ ≤ Z + Z + 1 := add_le_add (add_le_add hTotZ hL1) hL2
          _ = 2 * Z + 1 := by rw [two_mul]
      let onDec : WProg RUni :=
        .seq (.push rObs true) <|
        .seq (wUnaryUnpair rS0 rQF rS1 rS2 rS3 rS4 rS5 rS6 rS7) <|
        wUnaryUnpair rS1 rQT rOp rS2 rS3 rS4 rS5 rS6 rS7
      have hDec : WRunV hO (.popBranch rObs .nop onDec onDec) param s7' rOut 0 (10 * wSimUnit Z) := by
        by_cases hIn : 3 * wH + qH < len e.[q]
        · have hInsEq : lookupOracle e q wH qH = e.[q].[3 * wH + qH] + 1 := by
            unfold lookupOracle; simp [hqLen, hwH3, hqH3, hIn]
          have hInsNe : lookupOracle e q wH qH ≠ 0 := by rw [hInsEq]; exact Arithmetic.succ_ne_zero _
          have hInsSub : lookupOracle e q wH qH - 1 = e.[q].[3 * wH + qH] := by rw [hInsEq, add_sub_self]
          have hObsBit : s7' rObs = 0 ⁀' 1 := by simp [s7', slotSet, hIn, unaryWord_one]
          let s8 := slotSet s7' rObs 0
          have hS8Eq : s8 = slotSet regs rS0 (unaryWord e.[q].[3 * wH + qH]) := by
            funext j; by_cases h1 : j = rObs
            · rw [h1]; simp [s8, slotSet, hBlankAt rObs (by decide)]
            · by_cases h2 : j = rS0
              · rw [h2]; simp [s8, s7', slotSet, h1, hIn]
              · simp [s8, s7', slotSet, h1, h2]
          have hW8 : AllWords s8 := allWords_slotSet hW7 word_zero
          have hT8 : totLen s8 ≤ 2 * Z := by
            rw [hS8Eq]; have := totLen_slotSet_le_add regs rS0 (unaryWord e.[q].[3 * wH + qH])
            rw [lh_unaryWord] at this; rw [two_mul]; exact this.trans (add_le_add hTotZ hCellLe)
          have hpObs := (WRunV.push hO rObs true param s8 hW8).weaken (b2 := wSimUnit Z)
            (wStep_le_wSimUnit (hT8.trans ((Arithmetic.mul_le_mul_right (by norm_num)).trans le_self_add)))
          let s9 := slotSet s8 rObs (unaryWord 1)
          have hS9Eq : slotSet s8 rObs (s8 rObs ⁀' (if true then 1 else 0)) = s9 := by
            funext j; by_cases hj : j = rObs
            · rw [hj, hS8Eq]; simp [s9, slotSet, hBlankAt rObs (by decide), unaryWord_one]
            · simp [s9, slotSet, hj]
          rw [hS9Eq] at hpObs
          have hW9 : AllWords s9 := allWords_slotSet hW8 (unaryWord_word 1)
          have hT9 : totLen s9 ≤ 2 * Z + 1 := by
            have := totLen_slotSet_le_add s8 rObs (unaryWord 1)
            rw [lh_unaryWord] at this; exact this.trans (add_le_add_left hT8 1)
          -- Unpair 1: rS0 -> (rQF, rS1)
          let ins1 := e.[q].[3 * wH + qH]
          have hU1 := (wUnaryUnpair_runV hO (nReg := rS0) (aReg := rQF) (bReg := rS1)
            (mReg := rS2) (oddReg := rS3) (tmpA := rS4) (tmpB := rS5) (flagReg := rS6) (resFlag := rS7)
            (by decide) param s9 ins1 hW9
            (by simp [s9, hS8Eq, slotSet, ins1])
            (by simp [s9, hS8Eq, slotSet, hBlankAt rQF (by decide)])
            (by simp [s9, hS8Eq, slotSet, hBlankAt rS1 (by decide)])
            (by simp [s9, hS8Eq, slotSet, hBlankAt rS2 (by decide)])
            (by simp [s9, hS8Eq, slotSet, hBlankAt rS3 (by decide)])
            (by simp [s9, hS8Eq, slotSet, hBlankAt rS4 (by decide)])
            (by simp [s9, hS8Eq, slotSet, hBlankAt rS5 (by decide)])
            (by simp [s9, hS8Eq, slotSet, hBlankAt rS6 (by decide)])
            (by simp [s9, hS8Eq, slotSet, hBlankAt rS7 (by decide)])).weaken (b2 := wSimUnit Z)
              (wUnpair_bound_le_wSimUnit (hT9.trans (mul_le_500Z (by norm_num) (by norm_num) Z)) hCellLe)
          let s10 := slotSet (slotSet (slotSet s9 rS0 0) rQF (unaryWord (π₁ ins1))) rS1 (unaryWord (π₂ ins1))
          have hW10 : AllWords s10 := allWords_slotSet (allWords_slotSet (allWords_slotSet hW9 word_zero)
            (unaryWord_word _)) (unaryWord_word _)
          have hT10 : totLen s10 ≤ 4 * Z + 1 := by
            have h1 : totLen (slotSet s9 rS0 0) ≤ totLen s9 := totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])
            have h2 := totLen_slotSet_le_add (slotSet s9 rS0 0) rQF (unaryWord (π₁ ins1))
            have h3 := totLen_slotSet_le_add (slotSet (slotSet s9 rS0 0) rQF (unaryWord (π₁ ins1)))
              rS1 (unaryWord (π₂ ins1))
            rw [lh_unaryWord] at h2 h3
            calc totLen s10 ≤ totLen s9 + π₁ ins1 + π₂ ins1 :=
                  h3.trans (add_le_add_left (h2.trans (add_le_add_left h1 _)) _)
              _ ≤ (2 * Z + 1) + Z + Z := add_le_add (add_le_add hT9 ((pi₁_le_self _).trans hCellLe))
                  ((pi₂_le_self _).trans hCellLe)
              _ = 4 * Z + 1 := by rw [show (4 : V) = 2 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]; ac_rfl
          -- Unpair 2: rS1 -> (rQT, rOp)
          have hU2 := (wUnaryUnpair_runV hO (nReg := rS1) (aReg := rQT) (bReg := rOp)
            (mReg := rS2) (oddReg := rS3) (tmpA := rS4) (tmpB := rS5) (flagReg := rS6) (resFlag := rS7)
            (by decide) param s10 (π₂ ins1) hW10
            (by simp [s10, slotSet])
            (by simp [s10, s9, hS8Eq, slotSet, hBlankAt rQT (by decide)])
            (by simp [s10, s9, hS8Eq, slotSet, hBlankAt rOp (by decide)])
            (by simp [s10, s9, hS8Eq, slotSet, hBlankAt rS2 (by decide)])
            (by simp [s10, s9, hS8Eq, slotSet, hBlankAt rS3 (by decide)])
            (by simp [s10, s9, hS8Eq, slotSet, hBlankAt rS4 (by decide)])
            (by simp [s10, s9, hS8Eq, slotSet, hBlankAt rS5 (by decide)])
            (by simp [s10, s9, hS8Eq, slotSet, hBlankAt rS6 (by decide)])
            (by simp [s10, s9, hS8Eq, slotSet, hBlankAt rS7 (by decide)])).weaken (b2 := wSimUnit Z)
              (wUnpair_bound_le_wSimUnit (hT10.trans (mul_le_500Z (by norm_num) (by norm_num) Z))
                ((pi₂_le_self _).trans hCellLe))
          have hEqOut : slotSet (slotSet (slotSet s10 rS1 0) rQT (unaryWord (π₁ (π₂ ins1))))
              rOp (unaryWord (π₂ (π₂ ins1))) = rOut := by
            funext j; dsimp only [rOut]; rw [ite_eq_right hInsNe, hInsSub]
            rcases j with ⟨i, hi⟩; dsimp only [RUni] at hi
            match i with
            | 16 | 17 | 18 | 19 | 20 | 21 =>
              simp [s10, s9, hS8Eq, slotSet, program, coefficient, exponent, ins1,
                hBlankAt rS0 (by decide), hBlankAt rS1 (by decide)]
            | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
            | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => simp [s10, s9, hS8Eq, slotSet]
            | _ + 30 => omega
          rw [hEqOut] at hU2
          refine (WRunV.popBranch_bit (r := rObs) hW7 word_zero (Or.inr rfl) hObsBit
            (by simpa [h10, s8] using WRunV.seq_cont hpObs (WRunV.seq_cont hU1 hU2))).weaken ?_
          calc (10 * totLen s7' + 10 * (RUni : V) + 6) + (wSimUnit Z + (wSimUnit Z + wSimUnit Z))
              ≤ wSimUnit Z + (wSimUnit Z + (wSimUnit Z + wSimUnit Z)) :=
                add_le_add_left (wStep_le_wSimUnit (hT7.trans (mul_le_500Z (by norm_num) (by norm_num) Z))) _
            _ ≤ 10 * wSimUnit Z := by
                rw [show (10 : V) = 1 + (1 + (1 + (1 + 6))) by norm_num]
                simp only [add_mul, one_mul]
                exact add_le_add_right (add_le_add_right (add_le_add_right le_self_add _) _) _
        · have hIns0 : lookupOracle e q wH qH = 0 := by unfold lookupOracle; simp [hIn]
          have hS7Eq : s7' = regs := by
            funext j; by_cases h1 : j = rObs
            · rw [h1]; simp [s7', slotSet, hIn, hBlankAt rObs (by decide)]
            · by_cases h2 : j = rS0
              · rw [h2]; simp [s7', slotSet, h1, hIn, hBlankAt rS0 (by decide)]
              · simp [s7', slotSet, h1, h2]
          have hOutEq : rOut = regs := by dsimp only [rOut]; rw [ite_eq_left hIns0]
          rw [hS7Eq, hOutEq]
          refine (WRunV.popBranch_empty (r := rObs) hW (hBlankAt rObs (by decide))
            (WRunV.nop hO param regs)).weaken ?_
          calc (10 * totLen regs + 10 * (RUni : V) + 6) + 1 ≤ wSimUnit Z + wSimUnit Z :=
                add_le_add (wStep_le_wSimUnit (hTotZ.trans (z_le_500Z Z))) (one_le_wSimUnit Z)
            _ ≤ 10 * wSimUnit Z := by
                rw [show (10 : V) = 1 + 1 + 8 by norm_num, add_mul, add_mul, one_mul]; exact le_self_add
      refine (WRunV.popBranch_bit (r := rQT) hW3 word_zero (Or.inr rfl) hS3QT
        (by
          simp only [h10, ↓reduceIte]
          exact WRunV.seq_cont (WRunV.seq_cont hIdx1 hIdx2) (WRunV.seq_cont hN2 hDec))).weaken ?_
      calc (10 * totLen s3' + 10 * (RUni : V) + 6) +
            ((12 * wSimUnit Z + 12 * wSimUnit Z) + ((Z + 13) * (6 * wSimUnit Z) + 10 * wSimUnit Z))
          ≤ 1 * wSimUnit Z + ((12 * wSimUnit Z + 12 * wSimUnit Z) + ((Z + 13) * (6 * wSimUnit Z) + 10 * wSimUnit Z)) := by
            rw [one_mul]; exact add_le_add_left (wStep_le_wSimUnit (hT3.trans (mul_le_500Z (by norm_num) (by norm_num) Z))) _
        _ = (6 * Z + 113) * wSimUnit Z := by
            rw [← mul_assoc (Z + 13) 6, ← add_mul, ← add_mul, ← add_mul, ← add_mul]
            congr 1
            rw [add_mul Z 13, mul_comm Z 6, show (13 : V) * 6 = 78 by norm_num]
            calc 1 + (12 + 12 + (6 * Z + 78 + 10)) = 6 * Z + (1 + 12 + 12 + 78 + 10) := by ac_rfl
              _ = 6 * Z + 113 := by norm_num
        _ ≤ (8 * Z + 150) * wSimUnit Z :=
            Arithmetic.mul_le_mul_right (add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num))
    · have hIns0 : lookupOracle e q wH qH = 0 := by unfold lookupOracle; simp [hqLen]
      have hS3Eq : s3' = regs := by
        funext j; by_cases h1 : j = rQT
        · rw [h1]; simp [s3', slotSet, hqLen, hBlankAt rQT (by decide)]
        · by_cases h2 : j = rQF
          · rw [h2]; simp [s3', slotSet, h1, hqLen, hBlankAt rQF (by decide)]
          · simp [s3', slotSet, h1, h2]
      have hOutEq : rOut = regs := by dsimp only [rOut]; rw [ite_eq_left hIns0]
      rw [hS3Eq, hOutEq]
      refine (WRunV.popBranch_empty (r := rQT) hW (hBlankAt rQT (by decide))
        (WRunV.nop hO param regs)).weaken ?_
      calc (10 * totLen regs + 10 * (RUni : V) + 6) + 1 ≤ 2 * wSimUnit Z := by
            rw [two_mul]; exact add_le_add (wStep_le_wSimUnit (hTotZ.trans (z_le_500Z Z))) (one_le_wSimUnit Z)
        _ ≤ (8 * Z + 150) * wSimUnit Z :=
            Arithmetic.mul_le_mul_right (le_trans (by norm_num) le_add_self)

/-- Exact `WRunV` specification of `wObserve` within `(40 * Z + 250) * wSimUnit Z`. -/
theorem wObserve_runV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (param : V) (regs : Fin RUni → V)
    (e cfg Z : V) (hW : AllWords regs)
    (he : regs rESim = unaryWord e)
    (hq : regs rQSim = unaryWord (program cfg))
    (hwH : regs rWH = enc2Head (coefficient (coefficient cfg)))
    (hqH : regs rQH = enc2Head (coefficient (exponent cfg)))
    (hwH3 : coefficient (coefficient cfg) < 3) (hqH3 : coefficient (exponent cfg) < 3)
    (hBlank : ∀ j : Fin RUni, 16 ≤ j.val → regs j = 0)
    (hTotZ : totLen regs ≤ Z) (heZ : e ≤ Z) (hqZ : program cfg ≤ Z) :
    WRunV hO wObserve param regs (slotSet regs rObs (unaryWord (observeOracle e cfg))) 0
      ((40 * Z + 250) * wSimUnit Z) := by
  classical
  ul_fast_pa V
  have h10 : (1 : V) ≠ 0 := Arithmetic.one_ne_zero
  have h20 : (2 : V) ≠ 0 := by norm_num
  have h21 : (2 : V) ≠ 1 := by norm_num
  let wH := coefficient (coefficient cfg)
  let qH := coefficient (exponent cfg)
  let ins := lookupOracle e (program cfg) wH qH
  have hL := wLookupIns_runV hO param regs e (program cfg) wH qH Z hW he hq hwH hqH hwH3 hqH3 hBlank hTotZ heZ hqZ
  dsimp only at hL
  let s1 :=
    if ins = 0 then regs
    else slotSet (slotSet (slotSet (slotSet regs
      rQF (unaryWord (program (ins - 1))))
      rQT (unaryWord (coefficient (ins - 1))))
      rOp (unaryWord (exponent (ins - 1))))
      rObs (unaryWord 1)
  dsimp only [wObserve]
  refine (WRunV.seq_cont hL (b2 := (10 * Z + 50) * wSimUnit Z) ?_).weaken (le_of_eq (by
    rw [← add_mul, show (40 : V) = 30 + 10 by norm_num, show (250 : V) = 200 + 50 by norm_num]
    simp only [add_mul]; ac_rfl))
  · change WRunV hO _ param s1 (slotSet regs rObs (unaryWord (observeOracle e cfg))) 0 ((10 * Z + 50) * wSimUnit Z)
    by_cases hIns0 : ins = 0
    · have hS1Eq : s1 = regs := by dsimp only [s1]; rw [ite_eq_left hIns0]
      have hObs0 : observeOracle e cfg = 0 := by unfold observeOracle; simp [ins, wH, qH, hIns0]
      have hOutEq : slotSet regs rObs (unaryWord (observeOracle e cfg)) = regs := by
        rw [hObs0, unaryWord_zero]; funext j; by_cases hj : j = rObs
        · rw [hj]; simp [slotSet, hBlank rObs (by decide)]
        · simp [slotSet, hj]
      rw [hS1Eq, hOutEq]
      refine (WRunV.popBranch_empty (r := rObs) hW (hBlank rObs (by decide)) (WRunV.nop hO param regs)).weaken ?_
      calc (10 * totLen regs + 10 * (RUni : V) + 6) + 1 ≤ 2 * wSimUnit Z := by
            rw [two_mul]; exact add_le_add (wStep_le_wSimUnit (hTotZ.trans (z_le_500Z Z))) (one_le_wSimUnit Z)
        _ ≤ (10 * Z + 50) * wSimUnit Z := Arithmetic.mul_le_mul_right (le_trans (by norm_num) le_add_self)
    · have hInsLe : ins - 1 ≤ Z := by
        have h1 : ins = e.[program cfg].[3 * wH + qH] + 1 := by
          unfold ins lookupOracle at hIns0 ⊢; split_ifs at hIns0 ⊢ with hc
          · rfl
          · exact absurd rfl hIns0
        rw [h1, add_sub_self]; exact ((nth_le_self _ _).trans (nth_le_self _ _)).trans heZ
      have hQFLe : program (ins - 1) ≤ Z := (pi₁_le_self _).trans hInsLe
      have hQTLe : coefficient (ins - 1) ≤ Z := ((pi₁_le_self _).trans (pi₂_le_self _)).trans hInsLe
      have hOpLe : exponent (ins - 1) ≤ Z := ((pi₂_le_self _).trans (pi₂_le_self _)).trans hInsLe
      have hS1Eq : s1 = slotSet (slotSet (slotSet (slotSet regs
          rQF (unaryWord (program (ins - 1)))) rQT (unaryWord (coefficient (ins - 1))))
          rOp (unaryWord (exponent (ins - 1)))) rObs (unaryWord 1) := by
        dsimp only [s1]; rw [ite_eq_right hIns0]
      have hW1 : AllWords s1 := by
        rw [hS1Eq]; exact allWords_slotSet (allWords_slotSet (allWords_slotSet
          (allWords_slotSet hW (unaryWord_word _)) (unaryWord_word _)) (unaryWord_word _)) (unaryWord_word _)
      have hT1 : totLen s1 ≤ 4 * Z + 1 := by
        rw [hS1Eq]
        have a1 := totLen_slotSet_le_add regs rQF (unaryWord (program (ins - 1)))
        have a2 := totLen_slotSet_le_add (slotSet regs rQF (unaryWord (program (ins - 1))))
          rQT (unaryWord (coefficient (ins - 1)))
        have a3 := totLen_slotSet_le_add (slotSet (slotSet regs rQF (unaryWord (program (ins - 1))))
          rQT (unaryWord (coefficient (ins - 1)))) rOp (unaryWord (exponent (ins - 1)))
        have a4 := totLen_slotSet_le_add (slotSet (slotSet (slotSet regs rQF (unaryWord (program (ins - 1))))
          rQT (unaryWord (coefficient (ins - 1)))) rOp (unaryWord (exponent (ins - 1)))) rObs (unaryWord 1)
        rw [lh_unaryWord] at a1 a2 a3 a4
        calc totLen _ ≤ totLen regs + program (ins - 1) + coefficient (ins - 1) + exponent (ins - 1) + 1 :=
              a4.trans (add_le_add_left (a3.trans (add_le_add_left (a2.trans (add_le_add_left a1 _)) _)) _)
          _ ≤ Z + Z + Z + Z + 1 := add_le_add_left (add_le_add (add_le_add (add_le_add hTotZ hQFLe) hQTLe) hOpLe) 1
          _ = 4 * Z + 1 := by rw [show (4 : V) = 1 + 1 + 1 + 1 by norm_num]; simp only [add_mul, one_mul]
      let s2 := slotSet s1 rObs 0
      have hW2 : AllWords s2 := allWords_slotSet hW1 word_zero
      have hT2 : totLen s2 ≤ 4 * Z + 1 := (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans hT1
      have hClr1 := wClear_sim hO rQF param s2 Z hW2
        (hT2.trans (mul_le_500Z (by norm_num) (by norm_num) Z))
        (by simp [s2, hS1Eq, slotSet, hQFLe])
      let s3 := slotSet s2 rQF 0
      have hW3 : AllWords s3 := allWords_slotSet hW2 word_zero
      have hT3 : totLen s3 ≤ 4 * Z + 1 := (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans hT2
      have hClr2 := wClear_sim hO rQT param s3 Z hW3
        (hT3.trans (mul_le_500Z (by norm_num) (by norm_num) Z))
        (by simp [s3, s2, hS1Eq, slotSet, hQTLe])
      let s4 := slotSet s3 rQT 0
      have hS4Eq : s4 = slotSet regs rOp (unaryWord (exponent (ins - 1))) := by
        funext j; rcases j with ⟨i, hi⟩; dsimp only [RUni] at hi
        match i with
        | 16 | 17 | 18 | 19 =>
          simp [s4, s3, s2, hS1Eq, slotSet, hBlank rQT (by decide), hBlank rQF (by decide), hBlank rObs (by decide)]
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
        | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => simp [s4, s3, s2, hS1Eq, slotSet]
        | _ + 30 => omega
      have hW4 : AllWords s4 := allWords_slotSet hW3 word_zero
      have hT4 : totLen s4 ≤ 2 * Z := by
        rw [hS4Eq]; have := totLen_slotSet_le_add regs rOp (unaryWord (exponent (ins - 1)))
        rw [lh_unaryWord] at this; rw [two_mul]; exact this.trans (add_le_add hTotZ hOpLe)
      have hOpRun : WRunV hO (.popBranch rOp
          (wBranch2Head rWH .nop (.push rObs true) (.seq (.push rObs true) (.push rObs true)))
          (wClear rOp) (wClear rOp)) param s4
          (slotSet regs rObs (unaryWord (observeOracle e cfg))) 0 ((Z + 10) * wSimUnit Z) := by
        rcases zero_or_succ (exponent (ins - 1)) with hOp0 | ⟨kOp, hOpS⟩
        · have hS4Regs : s4 = regs := by
            rw [hS4Eq, hOp0, unaryWord_zero]; funext j; by_cases hj : j = rOp
            · rw [hj]; simp [slotSet, hBlank rOp (by decide)]
            · simp [slotSet, hj]
          rw [hS4Regs]
          have hBr : WRunV hO (wBranch2Head rWH .nop (.push rObs true) (.seq (.push rObs true) (.push rObs true)))
              param regs (slotSet regs rObs (unaryWord (observeOracle e cfg))) 0 (8 * wSimUnit Z) := by
            refine (wBranch2Head_runV hO rWH .nop (.push rObs true) (.seq (.push rObs true) (.push rObs true))
              param regs (slotSet regs rObs (unaryWord (observeOracle e cfg))) wH (4 * wSimUnit Z) 0 hW hwH3 hwH ?_).weaken ?_
            · have hObsDef : observeOracle e cfg =
                  if ins ≠ 0 ∧ exponent (ins - 1) = 0 ∧ (wH = 1 ∨ wH = 2) then wH else 0 := rfl
              rcases lt_three_cases (show wH < 3 from hwH3) with hw0 | hw1 | hw2
              · have hObs0 : observeOracle e cfg = 0 := by rw [hObsDef, hw0]; simp
                simp only [hw0, ↓reduceIte, hObs0, unaryWord_zero]
                have hEq : slotSet regs rObs 0 = regs := by
                  funext j; by_cases hj : j = rObs
                  · rw [hj]; simp [slotSet, hBlank rObs (by decide)]
                  · simp [slotSet, hj]
                rw [hEq]; exact (WRunV.nop hO param regs).weaken (b2 := 4 * wSimUnit Z)
                  ((one_le_wSimUnit Z).trans (by rw [show (4 : V) = 1 + 3 by norm_num, add_mul, one_mul]; exact le_self_add))
              · have hObs1 : observeOracle e cfg = 1 := by
                  rw [hObsDef, ite_eq_left ⟨hIns0, hOp0, Or.inl hw1⟩]; exact hw1
                simp only [hw1, h10, ↓reduceIte, hObs1]
                have hp := (WRunV.push hO rObs true param regs hW).weaken (b2 := 4 * wSimUnit Z)
                  ((wStep_le_wSimUnit (hTotZ.trans (z_le_500Z Z))).trans
                    (by rw [show (4 : V) = 1 + 3 by norm_num, add_mul, one_mul]; exact le_self_add))
                have hEq1 : slotSet regs rObs (regs rObs ⁀' (if true then 1 else 0)) = slotSet regs rObs (unaryWord 1) := by
                  funext j; by_cases hj : j = rObs
                  · rw [hj]; simp [slotSet, hBlank rObs (by decide), unaryWord_one]
                  · simp [slotSet, hj]
                rwa [hEq1] at hp
              · have hObs2 : observeOracle e cfg = 2 := by
                  rw [hObsDef, ite_eq_left ⟨hIns0, hOp0, Or.inr hw2⟩]; exact hw2
                simp only [hw2, h20, h21, ↓reduceIte, hObs2]
                have hp1 := (WRunV.push hO rObs true param regs hW).weaken (b2 := 2 * wSimUnit Z)
                  ((wStep_le_wSimUnit (hTotZ.trans (z_le_500Z Z))).trans (by rw [two_mul]; exact le_self_add))
                let r1 := slotSet regs rObs (regs rObs ⁀' 1)
                have hWr1 : AllWords r1 := allWords_slotSet hW ((hW rObs).append (by norm_num))
                have hTr1 : totLen r1 ≤ Z + 1 := by
                  have h1 := totLen_slotSet_le_add regs rObs (regs rObs ⁀' 1)
                  have hL : lh (regs rObs ⁀' (1 : V)) = 1 := by
                    rw [hBlank rObs (by decide), (word_zero (V := V)).1.lh_seqCons, show lh (0 : V) = 0 by simp, zero_add]
                  rw [hL] at h1; exact h1.trans (add_le_add_left hTotZ 1)
                have hp2 := (WRunV.push hO rObs true param r1 hWr1).weaken (b2 := 2 * wSimUnit Z)
                  ((wStep_le_wSimUnit (hTr1.trans (add_le_add
                    (by rw [show (500 : V) = 1 + 499 by norm_num, add_mul, one_mul]; exact le_self_add)
                    (by norm_num)))).trans (by rw [two_mul]; exact le_self_add))
                have hEq2 : slotSet r1 rObs (r1 rObs ⁀' 1) = slotSet regs rObs (unaryWord 2) := by
                  funext j; by_cases hj : j = rObs
                  · rw [hj]; simp [r1, slotSet, hBlank rObs (by decide),
                      show (2 : V) = 1 + 1 by norm_num, unaryWord_succ, unaryWord_one]
                  · simp [r1, slotSet, hj]
                simp only [↓reduceIte] at hp1 hp2
                rw [hEq2] at hp2
                exact (WRunV.seq_cont hp1 hp2).weaken (b2 := 4 * wSimUnit Z) (le_of_eq (by rw [show (4 : V) = 2 + 2 by norm_num, add_mul]))
            · rw [show (8 : V) = 4 + 4 by norm_num, add_mul]
              exact add_le_add_left (Arithmetic.mul_le_mul_left (wUnit_le_wSimUnit
                ((add_le_add_left hTotZ 2).trans (add_le_add
                  (by rw [show (500 : V) = 1 + 499 by norm_num, add_mul, one_mul]; exact le_self_add) (by norm_num))))) _
          refine (WRunV.popBranch_empty (r := rOp) hW (hBlank rOp (by decide)) hBr).weaken ?_
          calc (10 * totLen regs + 10 * (RUni : V) + 6) + 8 * wSimUnit Z
              ≤ wSimUnit Z + 8 * wSimUnit Z := add_le_add_left (wStep_le_wSimUnit (hTotZ.trans (z_le_500Z Z))) _
            _ = 9 * wSimUnit Z := by rw [show (9 : V) = 1 + 8 by norm_num, add_mul, one_mul]
            _ ≤ (Z + 10) * wSimUnit Z := Arithmetic.mul_le_mul_right (le_trans (by norm_num) le_add_self)
        · have hOpNe : exponent (ins - 1) ≠ 0 := by rw [hOpS]; exact Arithmetic.succ_ne_zero _
          have hObs0 : observeOracle e cfg = 0 := by
            unfold observeOracle; dsimp only; change (if ins ≠ 0 ∧ exponent (ins - 1) = 0 ∧ _ then _ else 0) = 0
            simp [hOpNe]
          have hOutEq : slotSet regs rObs (unaryWord (observeOracle e cfg)) = regs := by
            rw [hObs0, unaryWord_zero]; funext j; by_cases hj : j = rObs
            · rw [hj]; simp [slotSet, hBlank rObs (by decide)]
            · simp [slotSet, hj]
          have hOpBit : s4 rOp = unaryWord kOp ⁀' 1 := by rw [hS4Eq, hOpS]; simp [slotSet, unaryWord_succ]
          let s5 := slotSet s4 rOp (unaryWord kOp)
          have hW5 : AllWords s5 := allWords_slotSet hW4 (unaryWord_word kOp)
          have hT5 : totLen s5 ≤ 2 * Z := (totLen_slotSet_le_of_le (by
            rw [hOpBit, (unaryWord_word kOp).1.lh_seqCons]; exact le_self_add)).trans hT4
          have hkLe : kOp ≤ Z := le_trans le_self_add (hOpS ▸ hOpLe)
          have hClrOp := wClear_sim hO rOp param s5 Z hW5
            (hT5.trans ((Arithmetic.mul_le_mul_right (by norm_num)).trans le_self_add))
            (by simp [s5, slotSet, hkLe])
          have hS5Clr : slotSet s5 rOp 0 = regs := by
            funext j; by_cases hj : j = rOp
            · rw [hj]; simp [slotSet, hBlank rOp (by decide)]
            · simp [s5, hS4Eq, slotSet, hj]
          rw [hS5Clr, ← hOutEq] at hClrOp
          refine (WRunV.popBranch_bit (r := rOp) hW4 (unaryWord_word kOp) (Or.inr rfl) hOpBit
            (by simpa [h10, s5] using hClrOp)).weaken ?_
          calc (10 * totLen s4 + 10 * (RUni : V) + 6) + (Z + 1) * wSimUnit Z
              ≤ 1 * wSimUnit Z + (Z + 1) * wSimUnit Z := by
                rw [one_mul]; exact add_le_add_left (wStep_le_wSimUnit
                  (hT4.trans ((Arithmetic.mul_le_mul_right (by norm_num)).trans le_self_add))) _
            _ = (Z + 2) * wSimUnit Z := by rw [← add_mul, show (2 : V) = 1 + 1 by norm_num]; ac_rfl
            _ ≤ (Z + 10) * wSimUnit Z := Arithmetic.mul_le_mul_right (add_le_add_right (by norm_num) _)
      refine (WRunV.popBranch_bit (r := rObs) hW1 word_zero (Or.inr rfl) (by simp [hS1Eq, slotSet, unaryWord_one])
        (by simpa [h10, s2] using WRunV.seq_cont hClr1 (WRunV.seq_cont hClr2 hOpRun))).weaken ?_
      calc (10 * totLen s1 + 10 * (RUni : V) + 6) +
            ((Z + 1) * wSimUnit Z + ((Z + 1) * wSimUnit Z + (Z + 10) * wSimUnit Z))
          ≤ 1 * wSimUnit Z + ((Z + 1) * wSimUnit Z + ((Z + 1) * wSimUnit Z + (Z + 10) * wSimUnit Z)) := by
            rw [one_mul]; exact add_le_add_left (wStep_le_wSimUnit (hT1.trans (mul_le_500Z (by norm_num) (by norm_num) Z))) _
        _ = (3 * Z + 13) * wSimUnit Z := by
            rw [show (3 : V) = 1 + 1 + 1 by norm_num, show (13 : V) = 1 + 1 + 1 + 10 by norm_num]
            simp only [add_mul, one_mul]; ac_rfl
        _ ≤ (10 * Z + 50) * wSimUnit Z :=
            Arithmetic.mul_le_mul_right (add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num))

/-- Exact `WRunV` specification of `wCheckGeELen srcReg` (`srcReg ∈ {rQF, rQT}`). -/
theorem wCheckGeELen_runV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {srcReg : Fin RUni}
    (hSrc : srcReg = rQF ∨ srcReg = rQT)
    (param : V) (regs : Fin RUni → V) (vVal lVal Z : V) (hW : AllWords regs)
    (hv : regs srcReg = unaryWord vVal) (hl : regs rELen = unaryWord lVal)
    (hBlankS : ∀ j : Fin RUni, 20 ≤ j.val → regs j = 0)
    (hTotZ : totLen regs ≤ 6 * Z + 10) (hvZ : vVal ≤ Z) (hlZ : lVal ≤ Z) :
    WRunV hO (wCheckGeELen srcReg) param regs
      (slotSet regs rS4 (by classical exact if lVal ≤ vVal then unaryWord 1 else 0)) 0
      ((30 * Z + 60) * wSimUnit Z) := by
  classical
  ul_fast_pa V
  have hSrcNe0 : srcReg ≠ rS0 := by rcases hSrc with rfl | rfl <;> decide
  have hSrcNe1 : srcReg ≠ rS1 := by rcases hSrc with rfl | rfl <;> decide
  -- Copy srcReg -> rS0
  have hC := (wCopy_runV hO (src := srcReg) (dst := rS0) (tmp := rS1) hSrcNe0 hSrcNe1 (by decide)
    param regs hW (hBlankS rS1 (by decide))).weaken
    (b2 := (Z + 2) * (5 * wSimUnit Z)) (by
      rw [hBlankS rS0 (by decide), show lh (0 : V) = 0 by simp, zero_add, hv, lh_unaryWord]
      refine mul_le_mul_v (add_le_add_left hvZ 2) (Arithmetic.mul_le_mul_left (wUnit_le_wSimUnit ?_))
      calc 2 * totLen regs ≤ 2 * (6 * Z + 10) := Arithmetic.mul_le_mul_left hTotZ
        _ = 12 * Z + 20 := by rw [mul_add, ← mul_assoc]; norm_num
        _ ≤ 500 * Z + 2000 := mul_le_500Z (by norm_num) (by norm_num) Z)
  let s1 := slotSet regs rS0 (unaryWord vVal)
  rw [hv] at hC
  have hW1 : AllWords s1 := allWords_slotSet hW (unaryWord_word _)
  have hT1 : totLen s1 ≤ 7 * Z + 10 := by
    have := totLen_slotSet_le_add regs rS0 (unaryWord vVal)
    rw [lh_unaryWord] at this
    calc totLen s1 ≤ (6 * Z + 10) + Z := this.trans (add_le_add hTotZ hvZ)
      _ = 7 * Z + 10 := by rw [show (7 : V) = 6 + 1 by norm_num, add_mul, one_mul]; ac_rfl
  -- wUnarySubFlag rS0 rELen rS1 rS2 rS3 rS4
  have hSub := (wUnarySubFlag_runV hO (aReg := rS0) (bReg := rELen) (tmpA := rS1) (tmpB := rS2)
    (flagReg := rS3) (resFlag := rS4) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) param s1 vVal lVal hW1
    (by simp [s1, slotSet]) (by simp [s1, slotSet, hl])
    (by simp [s1, slotSet, hBlankS rS1 (by decide)])
    (by simp [s1, slotSet, hBlankS rS2 (by decide)])
    (by simp [s1, slotSet, hBlankS rS3 (by decide)])).weaken
      (b2 := (2 * Z + 4) * (10 * wSimUnit Z)) (by
      have hr4 : s1 rS4 = 0 := by simp [s1, slotSet, hBlankS rS4 (by decide)]
      rw [hr4, show lh (0 : V) = 0 by simp, zero_add]
      refine mul_le_mul_v (add_le_add_left (by rw [two_mul]; exact add_le_add hvZ hlZ) 4)
        (Arithmetic.mul_le_mul_left (wUnit_le_wSimUnit ?_))
      dsimp only [RUni]
      calc (30 : V) * (totLen s1 + vVal + lVal + 4) ≤ 30 * (7 * Z + 10 + Z + Z + 4) :=
            Arithmetic.mul_le_mul_left (add_le_add_left (add_le_add (add_le_add hT1 hvZ) hlZ) 4)
        _ = 270 * Z + 420 := by
            have hA : 7 * Z + 10 + Z + Z + 4 = 9 * Z + 14 := by
              rw [show (9 : V) = 7 + 1 + 1 by norm_num, show (14 : V) = 10 + 4 by norm_num, add_mul, add_mul, one_mul]; ac_rfl
            rw [hA, mul_add, ← mul_assoc]; norm_num
        _ ≤ 500 * Z + 2000 := mul_le_500Z (by norm_num) (by norm_num) Z)
  let s2 := slotSet (slotSet s1 rS0 (unaryWord (if lVal ≤ vVal then vVal - lVal else vVal)))
    rS4 (if lVal ≤ vVal then unaryWord 1 else 0)
  have hW2 : AllWords s2 := allWords_slotSet (allWords_slotSet hW1 (unaryWord_word _))
    (by split_ifs; exact unaryWord_word _; exact word_zero)
  have hT2 : totLen s2 ≤ 7 * Z + 11 := by
    have h1 : totLen (slotSet s1 rS0 (unaryWord (if lVal ≤ vVal then vVal - lVal else vVal))) ≤ totLen s1 := by
      refine totLen_slotSet_le_of_le ?_
      simp only [s1, slotSet, ↓reduceIte, lh_unaryWord]
      split_ifs with hle
      · exact le_self_add.trans (le_of_eq (sub_add_self_of_le hle))
      · exact le_refl _
    have h2 := totLen_slotSet_le_add (slotSet s1 rS0 (unaryWord (if lVal ≤ vVal then vVal - lVal else vVal))) rS4
      (if lVal ≤ vVal then unaryWord (1 : V) else 0)
    have hL : lh (if lVal ≤ vVal then unaryWord (1 : V) else 0) ≤ (1 : V) := by
      split_ifs; · rw [lh_unaryWord]
      · simp
    exact h2.trans ((add_le_add (h1.trans hT1) hL).trans (by rw [add_assoc (7 * Z) 10 1]; norm_num))
  have hRemLe : lh (s2 rS0) ≤ Z := by
    simp only [s2, slotSet, show rS0 ≠ rS4 by decide, ↓reduceIte, lh_unaryWord]
    split_ifs with hle
    · exact (le_self_add.trans (le_of_eq (sub_add_self_of_le hle))).trans hvZ
    · exact hvZ
  have hClr := wClear_sim hO rS0 param s2 Z hW2
    (hT2.trans (mul_le_500Z (by norm_num) (by norm_num) Z)) hRemLe
  have hEqFin : slotSet s2 rS0 0 = slotSet regs rS4 (if lVal ≤ vVal then unaryWord 1 else 0) := by
    funext j; by_cases h1 : j = rS0
    · rw [h1]; simp [slotSet, hBlankS rS0 (by decide)]
    · by_cases h2 : j = rS4
      · rw [h2]; simp [s2, slotSet, h1]
      · simp [s2, s1, slotSet, h1, h2]
  rw [hEqFin] at hClr
  refine (WRunV.seq_cont hC (WRunV.seq_cont hSub hClr)).weaken ?_
  calc (Z + 2) * (5 * wSimUnit Z) + ((2 * Z + 4) * (10 * wSimUnit Z) + (Z + 1) * wSimUnit Z)
      = (26 * Z + 51) * wSimUnit Z := by
        rw [add_mul Z 2, add_mul (2 * Z) 4, ← mul_assoc Z 5, mul_comm Z 5, ← mul_assoc 2 5,
          ← mul_assoc (2 * Z) 10, mul_comm (2 * Z) 10, ← mul_assoc 10 2, ← mul_assoc 4 10]
        norm_num; rw [show (26 : V) = 5 + 20 + 1 by norm_num, show (51 : V) = 10 + 40 + 1 by norm_num]
        simp only [add_mul, one_mul]; ac_rfl
    _ ≤ (30 * Z + 60) * wSimUnit Z :=
        Arithmetic.mul_le_mul_right (add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num))

/-- Exact `WRunV` specification of `wSimStep`: executes one full simulated transition
`stepCfgByAnswer e cfg (OVal param (cfgQueryWord cfg))` within `wSimStepB Z`. -/
theorem wSimStep_runV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (param : V) (regs : Fin RUni → V)
    (e cfg L Z : V) (hW : AllWords regs) (hv : CfgValid e L cfg)
    (he : regs rESim = unaryWord e) (heLen : regs rELen = unaryWord (len e))
    (hCfg : regs = setSimCfg regs cfg)
    (hBlank : ∀ j : Fin RUni, 16 ≤ j.val → regs j = 0)
    (hTotZ : totLen regs ≤ Z) (heZ : e ≤ Z) (hLZ : L ≤ Z) :
    WRunV hO wSimStep param regs
      (setSimCfg regs (stepCfgByAnswer e cfg (OVal param (cfgQueryWord cfg)))) 0 (wSimStepB Z) := by
  classical
  ul_fast_pa V
  have h10 : (1 : V) ≠ 0 := Arithmetic.one_ne_zero
  obtain ⟨hqe, hwl3, hwh3, hwr3, hql3, hqh3, hqr3, hLenSum⟩ := hv
  have hqZ : program cfg ≤ Z := hqe.trans heZ
  have hLenEZ : len e ≤ Z := (PhysicalTMTwoBitTape.len_le_self e).trans heZ
  have hqR : regs rQSim = unaryWord (program cfg) := by conv_lhs => rw [hCfg]; simp [setSimCfg, slotSet]
  have hwLR : regs rWL = enc2Tape (program (coefficient cfg)) := by conv_lhs => rw [hCfg]; simp [setSimCfg, slotSet]
  have hwHR : regs rWH = enc2Head (coefficient (coefficient cfg)) := by conv_lhs => rw [hCfg]; simp [setSimCfg, slotSet]
  have hwRR : regs rWR = enc2Tape (exponent (coefficient cfg)) := by conv_lhs => rw [hCfg]; simp [setSimCfg, slotSet]
  have hqLR : regs rQL = enc2Tape (program (exponent cfg)) := by conv_lhs => rw [hCfg]; simp [setSimCfg, slotSet]
  have hqHR : regs rQH = enc2Head (coefficient (exponent cfg)) := by conv_lhs => rw [hCfg]; simp [setSimCfg, slotSet]
  have hqRR : regs rQR = enc2Tape (exponent (exponent cfg)) := by conv_lhs => rw [hCfg]; simp [setSimCfg, slotSet]
  have hCfgEq : pack (program (coefficient cfg)) (coefficient (coefficient cfg)) (exponent (coefficient cfg)) =
      coefficient cfg := by simp [pack, program, coefficient, exponent]
  have hQtEq : pack (program (exponent cfg)) (coefficient (exponent cfg)) (exponent (exponent cfg)) =
      exponent cfg := by simp [pack, program, coefficient, exponent]
  have hClrReg : ∀ (r : Fin RUni) (st : Fin RUni → V), AllWords st → totLen st ≤ 6 * Z + 10 →
      lh (st r) ≤ Z → WRunV hO (wClear r) param st (slotSet st r 0) 0 ((Z + 1) * wSimUnit Z) :=
    fun r st hWs hTs hLr => wClear_sim hO r param st Z hWs (hTs.trans (mul_le_500Z (by norm_num) (by norm_num) Z)) hLr
  let wH := coefficient (coefficient cfg)
  let qH := coefficient (exponent cfg)
  let ins := lookupOracle e (program cfg) wH qH
  have hL := wLookupIns_runV hO param regs e (program cfg) wH qH Z hW he hqR hwHR hqHR hwh3 hqh3 hBlank hTotZ heZ hqZ
  dsimp only at hL
  let s1 :=
    if ins = 0 then regs
    else slotSet (slotSet (slotSet (slotSet regs
      rQF (unaryWord (program (ins - 1))))
      rQT (unaryWord (coefficient (ins - 1))))
      rOp (unaryWord (exponent (ins - 1))))
      rObs (unaryWord 1)
  let cfg' := stepCfgByAnswer e cfg (OVal param (cfgQueryWord cfg))
  dsimp only [wSimStep]
  refine (WRunV.seq_cont hL (b2 := (10 * Z + 90) * (10 * Z + 90) * wSimUnit Z) ?_).weaken (by
    dsimp only [wSimStepB]; rw [← add_mul, sq_lin_expand 10 90 Z, sq_lin_expand 10 100 Z]; norm_num
    refine Arithmetic.mul_le_mul_right ?_
    calc 30 * Z + 200 + (100 * Z * Z + 1800 * Z + 8100)
        = 100 * Z * Z + 1830 * Z + 8300 := by
          rw [show (1830 : V) = 30 + 1800 by norm_num, show (8300 : V) = 200 + 8100 by norm_num, add_mul]; ac_rfl
      _ ≤ 100 * Z * Z + 2000 * Z + 10000 := add_le_add (add_le_add (le_refl _)
          (Arithmetic.mul_le_mul_right (by norm_num))) (by norm_num))
  · change WRunV hO _ param s1 (setSimCfg regs cfg') 0 ((10 * Z + 90) * (10 * Z + 90) * wSimUnit Z)
    by_cases hIns0 : ins = 0
    · have hS1Eq : s1 = regs := by dsimp only [s1]; rw [ite_eq_left hIns0]
      have hMode0 : oracleBranchMode e cfg = 0 := by
        unfold oracleBranchMode; dsimp only; change (if ins ≠ 0 ∧ _ then _ else if ins ≠ 0 ∧ _ then _ else 0) = 0
        simp [hIns0]
      have hCfg'Eq : cfg' = cfg := by unfold cfg' stepCfgByAnswer; dsimp only; rw [hMode0]; simp
      rw [hS1Eq, hCfg'Eq, ← hCfg]
      refine (WRunV.popBranch_empty (r := rObs) hW (hBlank rObs (by decide)) (WRunV.nop hO param regs)).weaken ?_
      calc (10 * totLen regs + 10 * (RUni : V) + 6) + 1 ≤ 2 * wSimUnit Z := by
            rw [two_mul]; exact add_le_add (wStep_le_wSimUnit (hTotZ.trans (z_le_500Z Z))) (one_le_wSimUnit Z)
        _ ≤ (10 * Z + 90) * (10 * Z + 90) * wSimUnit Z := Arithmetic.mul_le_mul_right
            (le_trans (by norm_num) (mul_le_mul_v (le_add_self (a := 90)) (le_add_self (a := 90))))
    · have hInsLe : ins - 1 ≤ Z := by
        have h1 : ins = e.[program cfg].[3 * wH + qH] + 1 := by
          unfold ins lookupOracle at hIns0 ⊢; split_ifs at hIns0 ⊢ with hc
          · rfl
          · exact absurd rfl hIns0
        rw [h1, add_sub_self]; exact ((nth_le_self _ _).trans (nth_le_self _ _)).trans heZ
      let qF := program (ins - 1); let qT := coefficient (ins - 1); let op := exponent (ins - 1)
      have hQFLe : qF ≤ Z := (pi₁_le_self _).trans hInsLe
      have hQTLe : qT ≤ Z := ((pi₁_le_self _).trans (pi₂_le_self _)).trans hInsLe
      have hOpLe : op ≤ Z := ((pi₂_le_self _).trans (pi₂_le_self _)).trans hInsLe
      have hS1Eq : s1 = slotSet (slotSet (slotSet (slotSet regs rQF (unaryWord qF))
          rQT (unaryWord qT)) rOp (unaryWord op)) rObs (unaryWord 1) := by
        dsimp only [s1]; rw [ite_eq_right hIns0]
      have hW1 : AllWords s1 := by
        rw [hS1Eq]; exact allWords_slotSet (allWords_slotSet (allWords_slotSet
          (allWords_slotSet hW (unaryWord_word _)) (unaryWord_word _)) (unaryWord_word _)) (unaryWord_word _)
      have hT1 : totLen s1 ≤ 4 * Z + 1 := by
        rw [hS1Eq]
        have a1 := totLen_slotSet_le_add regs rQF (unaryWord qF)
        have a2 := totLen_slotSet_le_add (slotSet regs rQF (unaryWord qF)) rQT (unaryWord qT)
        have a3 := totLen_slotSet_le_add (slotSet (slotSet regs rQF (unaryWord qF)) rQT (unaryWord qT)) rOp (unaryWord op)
        have a4 := totLen_slotSet_le_add (slotSet (slotSet (slotSet regs rQF (unaryWord qF)) rQT (unaryWord qT)) rOp (unaryWord op)) rObs (unaryWord 1)
        rw [lh_unaryWord] at a1 a2 a3 a4
        calc totLen _ ≤ totLen regs + qF + qT + op + 1 :=
              a4.trans (add_le_add_left (a3.trans (add_le_add_left (a2.trans (add_le_add_left a1 _)) _)) _)
          _ ≤ Z + Z + Z + Z + 1 := add_le_add_left (add_le_add (add_le_add (add_le_add hTotZ hQFLe) hQTLe) hOpLe) 1
          _ = 4 * Z + 1 := by rw [show (4 : V) = 1 + 1 + 1 + 1 by norm_num]; simp only [add_mul, one_mul]
      let s2 := slotSet s1 rObs 0
      have hS2Eq : s2 = slotSet (slotSet (slotSet regs rQF (unaryWord qF)) rQT (unaryWord qT)) rOp (unaryWord op) := by
        funext j; by_cases h1 : j = rObs
        · rw [h1]; simp [s2, slotSet, hBlank rObs (by decide)]
        · simp [s2, hS1Eq, slotSet, h1]
      have hW2 : AllWords s2 := allWords_slotSet hW1 word_zero
      have hT2 : totLen s2 ≤ 4 * Z + 1 := (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans hT1
      have hChkF := wCheckGeELen_runV hO (Or.inl rfl) param s2 qF (len e) Z hW2
        (by simp [hS2Eq, slotSet]) (by simp [hS2Eq, slotSet, heLen])
        (fun j hj => by
          have hne1 : j ≠ rOp := fun h => by subst h; norm_num at hj
          have hne2 : j ≠ rQT := fun h => by subst h; norm_num at hj
          have hne3 : j ≠ rQF := fun h => by subst h; norm_num at hj
          simp [hS2Eq, slotSet, hne1, hne2, hne3, hBlank j (by omega)])
        (hT2.trans (add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num))) hQFLe hLenEZ
      let s3 := slotSet s2 rS4 (if len e ≤ qF then unaryWord 1 else 0)
      have hW3 : AllWords s3 := allWords_slotSet hW2 (by split_ifs; exact unaryWord_word _; exact word_zero)
      have hT3 : totLen s3 ≤ 4 * Z + 2 := by
        have := totLen_slotSet_le_add s2 rS4 (if len e ≤ qF then unaryWord 1 else 0)
        have hL : lh (if len e ≤ qF then unaryWord (1 : V) else 0) ≤ 1 := by
          split_ifs; · rw [lh_unaryWord]
          · simp
        exact this.trans ((add_le_add hT2 hL).trans (by rw [add_assoc]; norm_num))
      have hClrDecRun : ∀ (st : Fin RUni → V), AllWords st → totLen st ≤ 6 * Z + 10 →
          lh (st rQF) ≤ Z → lh (st rQT) ≤ Z → lh (st rOp) ≤ Z →
          (∀ j : Fin RUni, j ≠ rQF → j ≠ rQT → j ≠ rOp → st j = regs j) →
          WRunV hO (.seq (wClear rQF) (.seq (wClear rQT) (wClear rOp))) param st regs 0
            ((3 * Z + 3) * wSimUnit Z) := by
        intro st hWs hTs h1 h2 h3 hAgree
        have c1 := hClrReg rQF st hWs hTs h1
        let u1 := slotSet st rQF 0
        have hWu1 : AllWords u1 := allWords_slotSet hWs word_zero
        have hTu1 : totLen u1 ≤ 6 * Z + 10 := (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans hTs
        have c2 := hClrReg rQT u1 hWu1 hTu1 (by simpa [u1, slotSet] using h2)
        let u2 := slotSet u1 rQT 0
        have hWu2 : AllWords u2 := allWords_slotSet hWu1 word_zero
        have hTu2 : totLen u2 ≤ 6 * Z + 10 := (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans hTu1
        have c3 := hClrReg rOp u2 hWu2 hTu2 (by simpa [u2, u1, slotSet] using h3)
        have hEqR : slotSet u2 rOp 0 = regs := by
          funext j; by_cases j1 : j = rOp
          · rw [j1]; simp [slotSet, hBlank rOp (by decide)]
          · by_cases j2 : j = rQT
            · rw [j2]; simp [u2, slotSet, j1, hBlank rQT (by decide)]
            · by_cases j3 : j = rQF
              · rw [j3]; simp [u2, u1, slotSet, j1, j2, hBlank rQF (by decide)]
              · simp [u2, u1, slotSet, j1, j2, j3, hAgree j j3 j2 j1]
        rw [hEqR] at c3
        refine (WRunV.seq_cont c1 (WRunV.seq_cont c2 c3)).weaken (le_of_eq ?_)
        rw [show (3 : V) = 1 + (1 + 1) by norm_num]; simp only [add_mul, one_mul]; ac_rfl
      refine (WRunV.popBranch_bit (r := rObs) hW1 word_zero (Or.inr rfl) (by simp [hS1Eq, slotSet, unaryWord_one])
        (bSub := (30 * Z + 60) * wSimUnit Z + (10 * Z + 50) * (10 * Z + 50) * wSimUnit Z) ?_).weaken (by
          have hTop : 10 * totLen s1 + 10 * (RUni : V) + 6 ≤ wSimUnit Z :=
            wStep_le_wSimUnit (hT1.trans (mul_le_500Z (by norm_num) (by norm_num) Z))
          calc (10 * totLen s1 + 10 * (RUni : V) + 6) +
                ((30 * Z + 60) * wSimUnit Z + (10 * Z + 50) * (10 * Z + 50) * wSimUnit Z)
              ≤ 1 * wSimUnit Z + ((30 * Z + 60) * wSimUnit Z + (10 * Z + 50) * (10 * Z + 50) * wSimUnit Z) := by
                rw [one_mul]; exact add_le_add_left hTop _
            _ = (1 + (30 * Z + 60) + (10 * Z + 50) * (10 * Z + 50)) * wSimUnit Z := by simp only [add_mul, one_mul]; ac_rfl
            _ ≤ (10 * Z + 90) * (10 * Z + 90) * wSimUnit Z := by
                rw [sq_lin_expand 10 50 Z, sq_lin_expand 10 90 Z]; norm_num
                refine Arithmetic.mul_le_mul_right ?_
                calc 1 + (30 * Z + 60) + (100 * Z * Z + 1000 * Z + 2500)
                    = 100 * Z * Z + 1030 * Z + 2561 := by
                      rw [show (1030 : V) = 30 + 1000 by norm_num, show (2561 : V) = 1 + 60 + 2500 by norm_num, add_mul]; ac_rfl
                  _ ≤ 100 * Z * Z + 1800 * Z + 8100 := add_le_add (add_le_add (le_refl _)
                      (Arithmetic.mul_le_mul_right (by norm_num))) (by norm_num))
      · simp only [h10, ↓reduceIte]
        refine WRunV.seq_cont (show WRunV hO (wCheckGeELen rQF) param (slotSet s1 rObs 0) s3 0 _ from hChkF) ?_
        by_cases hGeF : len e ≤ qF
        · have hNotLt : ¬(qF < len e) := not_lt_of_ge hGeF
          have hMode0 : oracleBranchMode e cfg = 0 := by
            unfold oracleBranchMode; dsimp only
            change (if ins ≠ 0 ∧ op = 11 ∧ qF < len e ∧ qT < len e then 2
                    else if ins ≠ 0 ∧ op ≠ 0 ∧ op ≠ 11 ∧ qF < len e then 1 else 0) = 0
            simp [hNotLt]
          have hCfg'Eq : cfg' = cfg := by unfold cfg' stepCfgByAnswer; dsimp only; rw [hMode0]; simp
          have hS3Bit : s3 rS4 = 0 ⁀' 1 := by simp [s3, slotSet, hGeF, unaryWord_one]
          have hS3Pop : slotSet s3 rS4 0 = s2 := by
            funext j; by_cases hj : j = rS4
            · rw [hj]; simp [hS2Eq, slotSet, hBlank rS4 (by decide)]
            · simp [s3, slotSet, hj]
          have hCD := hClrDecRun s2 hW2 (hT2.trans (add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num)))
            (by simp [hS2Eq, slotSet, hQFLe]) (by simp [hS2Eq, slotSet, hQTLe]) (by simp [hS2Eq, slotSet, hOpLe])
            (fun j j1 j2 j3 => by simp [hS2Eq, slotSet, j1, j2, j3])
          rw [hCfg'Eq, ← hCfg]
          refine (WRunV.popBranch_bit (r := rS4) hW3 word_zero (Or.inr rfl) hS3Bit
            (by simpa [h10, hS3Pop] using hCD)).weaken ?_
          calc (10 * totLen s3 + 10 * (RUni : V) + 6) + (3 * Z + 3) * wSimUnit Z
              ≤ 1 * wSimUnit Z + (3 * Z + 3) * wSimUnit Z := by
                rw [one_mul]; exact add_le_add_left ((wStep_le_wUnit hT3).trans (wUnit_le_wSimUnit
                  (add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num)))) _
            _ = (3 * Z + 4) * wSimUnit Z := by rw [← add_mul, show (4 : V) = 1 + 3 by norm_num]; ac_rfl
            _ ≤ (10 * Z + 50) * (10 * Z + 50) * wSimUnit Z := Arithmetic.mul_le_mul_right (by
                calc 3 * Z + 4 ≤ 1 * (10 * Z + 50) := by
                      rw [one_mul]; exact add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num)
                  _ ≤ (10 * Z + 50) * (10 * Z + 50) :=
                      Arithmetic.mul_le_mul_right (le_trans (by norm_num) le_add_self))
        · have hLtF : qF < len e := lt_of_not_ge hGeF
          have hS3Eq : s3 = s2 := by
            funext j; by_cases hj : j = rS4
            · rw [hj]; simp [s3, hS2Eq, slotSet, hGeF, hBlank rS4 (by decide)]
            · simp [s3, slotSet, hj]
          rw [hS3Eq]
          let sNoOp := slotSet (slotSet regs rQF (unaryWord qF)) rQT (unaryWord qT)
          have hWNoOp : AllWords sNoOp := allWords_slotSet (allWords_slotSet hW (unaryWord_word _)) (unaryWord_word _)
          have hTNoOp : totLen sNoOp ≤ 3 * Z := by
            have a1 := totLen_slotSet_le_add regs rQF (unaryWord qF)
            have a2 := totLen_slotSet_le_add (slotSet regs rQF (unaryWord qF)) rQT (unaryWord qT)
            rw [lh_unaryWord] at a1 a2
            calc totLen sNoOp ≤ totLen regs + qF + qT := a2.trans (add_le_add_left a1 _)
              _ ≤ Z + Z + Z := add_le_add (add_le_add hTotZ hQFLe) hQTLe
              _ = 3 * Z := by rw [show (3 : V) = 1 + 1 + 1 by norm_num]; simp only [add_mul, one_mul]
          have hSetReg : ∀ (src clr : Fin RUni) (v : V),
              (src = rQF ∧ clr = rQT ∧ v = qF) ∨ (src = rQT ∧ clr = rQF ∧ v = qT) →
              WRunV hO (.seq (wClear clr) (.seq (wClear rQSim) (wRevMove src rQSim)))
                param sNoOp (slotSet regs rQSim (unaryWord v)) 0 ((5 * Z + 5) * wSimUnit Z) := by
            intro src clr v hSC
            have hvLe : v ≤ Z := by rcases hSC with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩; exact hQFLe; exact hQTLe
            have hSrcV : sNoOp src = unaryWord v := by
              rcases hSC with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [sNoOp, slotSet]
            have hClrLe : lh (sNoOp clr) ≤ Z := by
              rcases hSC with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [sNoOp, slotSet, hQFLe, hQTLe]
            have hSrcNeQ : src ≠ rQSim := by rcases hSC with ⟨rfl, _, _⟩ | ⟨rfl, _, _⟩ <;> decide
            have hSrcNeC : src ≠ clr := by rcases hSC with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> decide
            have hClrNeQ : clr ≠ rQSim := by rcases hSC with ⟨_, rfl, _⟩ | ⟨_, rfl, _⟩ <;> decide
            have c1 := hClrReg clr sNoOp hWNoOp
              (hTNoOp.trans ((Arithmetic.mul_le_mul_right (by norm_num)).trans le_self_add)) hClrLe
            let u1 := slotSet sNoOp clr 0
            have hWu1 : AllWords u1 := allWords_slotSet hWNoOp word_zero
            have hTu1 : totLen u1 ≤ 3 * Z := (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans hTNoOp
            have c2 := hClrReg rQSim u1 hWu1
              (hTu1.trans ((Arithmetic.mul_le_mul_right (by norm_num)).trans le_self_add))
              (by simp [u1, sNoOp, slotSet, hClrNeQ.symm, hqR, hqZ])
            let u2 := slotSet u1 rQSim 0
            have hWu2 : AllWords u2 := allWords_slotSet hWu1 word_zero
            have hTu2 : totLen u2 ≤ 3 * Z := (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans hTu1
            have c3 := (wRevMove_runV hO (src := src) (dst := rQSim) hSrcNeQ param u2 hWu2).weaken
              (b2 := (Z + 1) * (2 * wSimUnit Z)) (by
                have hEq : u2 src = unaryWord v := by simp [u2, u1, slotSet, hSrcNeQ, hSrcNeC, hSrcV]
                rw [hEq, lh_unaryWord]
                exact mul_le_mul_v (add_le_add_left hvLe 1)
                  (Arithmetic.mul_le_mul_left (wUnit_le_wSimUnit
                    (hTu2.trans ((Arithmetic.mul_le_mul_right (by norm_num)).trans le_self_add)))))
            have hEqOut : slotSet (slotSet u2 src 0) rQSim (concatWord (u2 rQSim) (revWord (u2 src))) =
                slotSet regs rQSim (unaryWord v) := by
              funext j; by_cases h1 : j = rQSim
              · rw [h1]; simp [u2, u1, slotSet, hSrcNeQ, hSrcNeC, hSrcV, concatWord_zero_left (unaryWord_word _)]
              · by_cases h2 : j = src
                · rw [h2]; rcases hSC with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
                    simp [slotSet, h1, hBlank rQF (by decide), hBlank rQT (by decide)]
                · by_cases h3 : j = clr
                  · rw [h3]; rcases hSC with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
                      simp [u2, u1, slotSet, h1, h2, hBlank rQF (by decide), hBlank rQT (by decide)]
                  · rcases hSC with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [u2, u1, sNoOp, slotSet, h1, h2, h3]
            rw [hEqOut] at c3
            refine (WRunV.seq_cont c1 (WRunV.seq_cont c2 c3)).weaken ?_
            calc (Z + 1) * wSimUnit Z + ((Z + 1) * wSimUnit Z + (Z + 1) * (2 * wSimUnit Z))
                = (4 * Z + 4) * wSimUnit Z := by
                  rw [← mul_assoc (Z + 1) 2, mul_comm (Z + 1) 2, show (4 : V) = 1 + 1 + 2 by norm_num]
                  simp only [add_mul, mul_add, one_mul]; ac_rfl
              _ ≤ (5 * Z + 5) * wSimUnit Z :=
                  Arithmetic.mul_le_mul_right (add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num))
          have hSetQF := hSetReg rQF rQT qF (Or.inl ⟨rfl, rfl, rfl⟩)
          have hDoWork : ∀ (k : Nat), 1 ≤ k ∧ k ≤ 5 → op = (k : V) →
              WRunV hO (.seq (.seq (wClear rQT) (.seq (wClear rQSim) (wRevMove rQF rQSim)))
                  (wSimTapeOp k rWL rWH rWR))
                param sNoOp (setSimCfg regs cfg') 0 ((5 * Z + 20) * wSimUnit Z) := by
            intro k hk hopEq
            have hOpNe0 : op ≠ 0 := by rw [hopEq]; exact_mod_cast (by omega : k ≠ 0)
            have hOpNe11 : op ≠ 11 := by rw [hopEq]; exact_mod_cast (by omega : k ≠ 11)
            have hMode1 : oracleBranchMode e cfg = 1 := by
              unfold oracleBranchMode; dsimp only
              change (if ins ≠ 0 ∧ op = 11 ∧ qF < len e ∧ qT < len e then 2
                      else if ins ≠ 0 ∧ op ≠ 0 ∧ op ≠ 11 ∧ qF < len e then 1 else 0) = 1
              simp [hIns0, hOpNe0, hOpNe11, hLtF]
            have hOrdDisj : op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 := by
              rw [hopEq]; match k, hk with
              | 1, _ => exact Or.inl (by norm_num)
              | 2, _ => exact Or.inr (Or.inl (by norm_num))
              | 3, _ => exact Or.inr (Or.inr (Or.inl (by norm_num)))
              | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inl (by norm_num))))
              | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (by norm_num))))
            have hCfg'Eq : cfg' = pack qF (π₂ (PNP.ArithmeticExecution.action 0 (k : V) ⟪0, coefficient cfg⟫))
                (exponent cfg) := by
              have h12 : (1 : V) ≠ 2 := by norm_num
              unfold cfg' stepCfgByAnswer; dsimp only; rw [hMode1]
              simp only [h12, ↓reduceIte, ordinaryOracle]
              change (if op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 then
                pack qF (π₂ (PNP.ArithmeticExecution.action 0 op ⟪0, coefficient cfg⟫)) (exponent cfg) else _) = _
              rw [ite_eq_left hOrdDisj, hopEq]
            let rQ := slotSet regs rQSim (unaryWord qF)
            have hWrQ : AllWords rQ := allWords_slotSet hW (unaryWord_word _)
            have hTrQ : totLen rQ ≤ 2 * Z := by
              have := totLen_slotSet_le_add regs rQSim (unaryWord qF)
              rw [lh_unaryWord] at this; rw [two_mul]; exact this.trans (add_le_add hTotZ hQFLe)
            have hOpRun := (wSimTapeOp_runV hO (lReg := rWL) (hReg := rWH) (rReg := rWR)
              (by decide) (by decide) (by decide) k hk param rQ
              (program (coefficient cfg)) (coefficient (coefficient cfg)) (exponent (coefficient cfg))
              hWrQ hwl3 hwh3 hwr3 (by simp [rQ, slotSet, hwLR]) (by simp [rQ, slotSet, hwHR])
              (by simp [rQ, slotSet, hwRR])).weaken (b2 := 8 * wSimUnit Z) (by
                exact Arithmetic.mul_le_mul_left (wUnit_le_wSimUnit
                  ((add_le_add_left hTrQ 4).trans (mul_le_500Z (by norm_num) (by norm_num) Z))))
            have hEqFin : slotSet (slotSet (slotSet rQ rWL
                (enc2Tape (program (π₂ (PNP.ArithmeticExecution.action 0 (k : V) ⟪0, coefficient cfg⟫)))))
                rWH (enc2Head (coefficient (π₂ (PNP.ArithmeticExecution.action 0 (k : V) ⟪0, coefficient cfg⟫)))))
                rWR (enc2Tape (exponent (π₂ (PNP.ArithmeticExecution.action 0 (k : V) ⟪0, coefficient cfg⟫)))) =
                setSimCfg regs cfg' := by
              rw [hCfg'Eq]; funext j; rcases j with ⟨i, hi⟩; dsimp only [RUni] at hi
              match i with
              | 9 | 10 | 11 | 12 | 13 | 14 | 15 => simp [rQ, setSimCfg, slotSet, hqLR, hqHR, hqRR]
              | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 16 | 17 | 18 | 19 | 20
              | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => simp [rQ, setSimCfg, slotSet]
              | _ + 30 => omega
            rw [hCfgEq] at hOpRun; rw [hEqFin] at hOpRun
            refine (WRunV.seq_cont hSetQF hOpRun).weaken ?_
            rw [← add_mul, add_assoc]; exact Arithmetic.mul_le_mul_right (add_le_add_right (by norm_num) _)
          have hDoQuery : ∀ (k : Nat), 1 ≤ k ∧ k ≤ 5 → op = ((k + 5 : Nat) : V) →
              WRunV hO (.seq (.seq (wClear rQT) (.seq (wClear rQSim) (wRevMove rQF rQSim)))
                  (wSimTapeOp k rQL rQH rQR))
                param sNoOp (setSimCfg regs cfg') 0 ((5 * Z + 20) * wSimUnit Z) := by
            intro k hk hopEq
            have hOpNe0 : op ≠ 0 := by rw [hopEq]; exact_mod_cast (by omega : k + 5 ≠ 0)
            have hOpNe11 : op ≠ 11 := by rw [hopEq]; exact_mod_cast (by omega : k + 5 ≠ 11)
            have hMode1 : oracleBranchMode e cfg = 1 := by
              unfold oracleBranchMode; dsimp only
              change (if ins ≠ 0 ∧ op = 11 ∧ qF < len e ∧ qT < len e then 2
                      else if ins ≠ 0 ∧ op ≠ 0 ∧ op ≠ 11 ∧ qF < len e then 1 else 0) = 1
              simp [hIns0, hOpNe0, hOpNe11, hLtF]
            have hNotWork : ¬(op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5) := by
              rw [hopEq]; rintro (h | h | h | h | h)
              · have := Nat.cast_inj.mp (show ((k + 5 : Nat) : V) = ((1 : Nat) : V) by simpa using h); omega
              · have := Nat.cast_inj.mp (show ((k + 5 : Nat) : V) = ((2 : Nat) : V) by simpa using h); omega
              · have := Nat.cast_inj.mp (show ((k + 5 : Nat) : V) = ((3 : Nat) : V) by simpa using h); omega
              · have := Nat.cast_inj.mp (show ((k + 5 : Nat) : V) = ((4 : Nat) : V) by simpa using h); omega
              · have := Nat.cast_inj.mp (show ((k + 5 : Nat) : V) = ((5 : Nat) : V) by simpa using h); omega
            have hQueryDisj : op = 6 ∨ op = 7 ∨ op = 8 ∨ op = 9 ∨ op = 10 := by
              rw [hopEq]; match k, hk with
              | 1, _ => exact Or.inl (by norm_num)
              | 2, _ => exact Or.inr (Or.inl (by norm_num))
              | 3, _ => exact Or.inr (Or.inr (Or.inl (by norm_num)))
              | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inl (by norm_num))))
              | 5, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (by norm_num))))
            have hOpSub : op - 5 = (k : V) := by rw [hopEq, Nat.cast_add, Nat.cast_ofNat, add_sub_self]
            have hCfg'Eq : cfg' = pack qF (coefficient cfg)
                (π₂ (PNP.ArithmeticExecution.action 0 (k : V) ⟪0, exponent cfg⟫)) := by
              have h12 : (1 : V) ≠ 2 := by norm_num
              unfold cfg' stepCfgByAnswer; dsimp only; rw [hMode1]
              simp only [h12, ↓reduceIte, ordinaryOracle]
              change (if op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 then _
                else if op = 6 ∨ op = 7 ∨ op = 8 ∨ op = 9 ∨ op = 10 then
                  pack qF (coefficient cfg) (π₂ (PNP.ArithmeticExecution.action 0 (op - 5) ⟪0, exponent cfg⟫)) else _) = _
              rw [ite_eq_right hNotWork, ite_eq_left hQueryDisj, hOpSub]
            let rQ := slotSet regs rQSim (unaryWord qF)
            have hWrQ : AllWords rQ := allWords_slotSet hW (unaryWord_word _)
            have hTrQ : totLen rQ ≤ 2 * Z := by
              have := totLen_slotSet_le_add regs rQSim (unaryWord qF)
              rw [lh_unaryWord] at this; rw [two_mul]; exact this.trans (add_le_add hTotZ hQFLe)
            have hOpRun := (wSimTapeOp_runV hO (lReg := rQL) (hReg := rQH) (rReg := rQR)
              (by decide) (by decide) (by decide) k hk param rQ
              (program (exponent cfg)) (coefficient (exponent cfg)) (exponent (exponent cfg))
              hWrQ hql3 hqh3 hqr3 (by simp [rQ, slotSet, hqLR]) (by simp [rQ, slotSet, hqHR])
              (by simp [rQ, slotSet, hqRR])).weaken (b2 := 8 * wSimUnit Z) (by
                exact Arithmetic.mul_le_mul_left (wUnit_le_wSimUnit
                  ((add_le_add_left hTrQ 4).trans (mul_le_500Z (by norm_num) (by norm_num) Z))))
            have hEqFin : slotSet (slotSet (slotSet rQ rQL
                (enc2Tape (program (π₂ (PNP.ArithmeticExecution.action 0 (k : V) ⟪0, exponent cfg⟫)))))
                rQH (enc2Head (coefficient (π₂ (PNP.ArithmeticExecution.action 0 (k : V) ⟪0, exponent cfg⟫)))))
                rQR (enc2Tape (exponent (π₂ (PNP.ArithmeticExecution.action 0 (k : V) ⟪0, exponent cfg⟫)))) =
                setSimCfg regs cfg' := by
              rw [hCfg'Eq]; funext j; rcases j with ⟨i, hi⟩; dsimp only [RUni] at hi
              match i with
              | 9 | 10 | 11 | 12 | 13 | 14 | 15 => simp [rQ, setSimCfg, slotSet, hwLR, hwHR, hwRR]
              | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 16 | 17 | 18 | 19 | 20
              | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => simp [rQ, setSimCfg, slotSet]
              | _ + 30 => omega
            rw [hQtEq] at hOpRun; rw [hEqFin] at hOpRun
            refine (WRunV.seq_cont hSetQF hOpRun).weaken ?_
            rw [← add_mul, add_assoc]; exact Arithmetic.mul_le_mul_right (add_le_add_right (by norm_num) _)
          have hDoOracle : op = 11 →
              WRunV hO (.seq (wCheckGeELen rQT) (.popBranch rS4
                (.seq (wCopy rQR rS1 rS2) <|
                 .seq (wBranch2Head rQH (wPush2 rS1 0) (wPush2 rS1 1) (wPush2 rS1 2)) <|
                 .seq (wExtractFromEnc2 rS1 rS0) <|
                 .queryBranch rS0
                   (.seq (wClear rS0) (.seq (wClear rQT) (.seq (wClear rQSim) (wRevMove rQF rQSim))))
                   (.seq (wClear rS0) (.seq (wClear rQF) (.seq (wClear rQSim) (wRevMove rQT rQSim)))))
                (.seq (wClear rQF) (wClear rQT)) (.seq (wClear rQF) (wClear rQT))))
                param sNoOp (setSimCfg regs cfg') 0 ((8 * Z + 40) * (8 * Z + 40) * wSimUnit Z) := by
            intro hop11
            have hChkT := wCheckGeELen_runV hO (Or.inr rfl) param sNoOp qT (len e) Z hWNoOp
              (by simp [sNoOp, slotSet]) (by simp [sNoOp, slotSet, heLen])
              (fun j hj => by
                have hne1 : j ≠ rQT := fun h => by subst h; norm_num at hj
                have hne2 : j ≠ rQF := fun h => by subst h; norm_num at hj
                simp [sNoOp, slotSet, hne1, hne2, hBlank j (by omega)])
              (hTNoOp.trans ((Arithmetic.mul_le_mul_right (by norm_num)).trans le_self_add)) hQTLe hLenEZ
            let uT := slotSet sNoOp rS4 (if len e ≤ qT then unaryWord 1 else 0)
            have hWuT : AllWords uT := allWords_slotSet hWNoOp (by split_ifs; exact unaryWord_word _; exact word_zero)
            have hTuT : totLen uT ≤ 3 * Z + 1 := by
              have := totLen_slotSet_le_add sNoOp rS4 (if len e ≤ qT then unaryWord 1 else 0)
              have hL : lh (if len e ≤ qT then unaryWord (1 : V) else 0) ≤ 1 := by
                split_ifs; · rw [lh_unaryWord]
                · simp
              exact this.trans (add_le_add hTNoOp hL)
            refine (WRunV.seq_cont hChkT (b2 := (7 * Z + 30) * (7 * Z + 30) * wSimUnit Z) ?_).weaken (by
              rw [← add_mul, sq_lin_expand 7 30 Z, sq_lin_expand 8 40 Z]; norm_num
              refine Arithmetic.mul_le_mul_right ?_
              calc 30 * Z + 60 + (49 * Z * Z + 420 * Z + 900)
                  = 49 * Z * Z + 450 * Z + 960 := by
                    rw [show (450 : V) = 30 + 420 by norm_num, show (960 : V) = 60 + 900 by norm_num, add_mul]; ac_rfl
                _ ≤ 64 * Z * Z + 640 * Z + 1600 := add_le_add (add_le_add
                    (Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_right (by norm_num)))
                    (Arithmetic.mul_le_mul_right (by norm_num))) (by norm_num))
            · by_cases hGeT : len e ≤ qT
              · have hNotLtT : ¬(qT < len e) := not_lt_of_ge hGeT
                have hMode0 : oracleBranchMode e cfg = 0 := by
                  unfold oracleBranchMode; dsimp only
                  change (if ins ≠ 0 ∧ op = 11 ∧ qF < len e ∧ qT < len e then 2
                          else if ins ≠ 0 ∧ op ≠ 0 ∧ op ≠ 11 ∧ qF < len e then 1 else 0) = 0
                  simp [hop11, hNotLtT]
                have hCfg'Eq : cfg' = cfg := by unfold cfg' stepCfgByAnswer; dsimp only; rw [hMode0]; simp
                have hBit : uT rS4 = 0 ⁀' 1 := by simp [uT, slotSet, hGeT, unaryWord_one]
                have hPopEq : slotSet uT rS4 0 = sNoOp := by
                  funext j; by_cases hj : j = rS4
                  · rw [hj]; simp [sNoOp, slotSet, hBlank rS4 (by decide)]
                  · simp [uT, slotSet, hj]
                have c1 := hClrReg rQF sNoOp hWNoOp
                  (hTNoOp.trans ((Arithmetic.mul_le_mul_right (by norm_num)).trans le_self_add))
                  (by simp [sNoOp, slotSet, hQFLe])
                let v1 := slotSet sNoOp rQF 0
                have hWv1 : AllWords v1 := allWords_slotSet hWNoOp word_zero
                have hTv1 : totLen v1 ≤ 3 * Z := (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans hTNoOp
                have c2 := hClrReg rQT v1 hWv1
                  (hTv1.trans ((Arithmetic.mul_le_mul_right (by norm_num)).trans le_self_add))
                  (by simp [v1, sNoOp, slotSet, hQTLe])
                have hEqR : slotSet v1 rQT 0 = regs := by
                  funext j; by_cases j1 : j = rQT
                  · rw [j1]; simp [slotSet, hBlank rQT (by decide)]
                  · by_cases j2 : j = rQF
                    · rw [j2]; simp [v1, slotSet, j1, hBlank rQF (by decide)]
                    · simp [v1, sNoOp, slotSet, j1, j2]
                rw [hEqR] at c2; rw [hCfg'Eq, ← hCfg]
                refine (WRunV.popBranch_bit (r := rS4) hWuT word_zero (Or.inr rfl) hBit
                  (by simpa [h10, hPopEq] using WRunV.seq_cont c1 c2)).weaken ?_
                calc (10 * totLen uT + 10 * (RUni : V) + 6) + ((Z + 1) * wSimUnit Z + (Z + 1) * wSimUnit Z)
                    ≤ 1 * wSimUnit Z + ((Z + 1) * wSimUnit Z + (Z + 1) * wSimUnit Z) := by
                      rw [one_mul]; exact add_le_add_left ((wStep_le_wUnit hTuT).trans (wUnit_le_wSimUnit
                        (add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num)))) _
                  _ = (2 * Z + 3) * wSimUnit Z := by
                      rw [two_mul, show (3 : V) = 1 + 1 + 1 by norm_num]; simp only [add_mul, one_mul]; ac_rfl
                  _ ≤ (7 * Z + 30) * (7 * Z + 30) * wSimUnit Z := Arithmetic.mul_le_mul_right (by
                      calc 2 * Z + 3 ≤ 1 * (7 * Z + 30) := by
                            rw [one_mul]; exact add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num)
                        _ ≤ (7 * Z + 30) * (7 * Z + 30) :=
                            Arithmetic.mul_le_mul_right (le_trans (by norm_num) le_add_self))
              · have hLtT : qT < len e := lt_of_not_ge hGeT
                have hMode2 : oracleBranchMode e cfg = 2 := by
                  unfold oracleBranchMode; dsimp only
                  change (if ins ≠ 0 ∧ op = 11 ∧ qF < len e ∧ qT < len e then 2 else _) = 2
                  simp [hIns0, hop11, hLtF, hLtT]
                have hCfg'Eq : cfg' = pack (if OVal param (cfgQueryWord cfg) = 1 then qT else qF)
                    (coefficient cfg) (exponent cfg) := by
                  unfold cfg' stepCfgByAnswer; dsimp only; rw [hMode2]; simp only [↓reduceIte]; rfl
                have huTEq : uT = sNoOp := by
                  funext j; by_cases hj : j = rS4
                  · rw [hj]; simp [uT, sNoOp, slotSet, hGeT, hBlank rS4 (by decide)]
                  · simp [uT, slotSet, hj]
                change WRunV hO _ param uT _ 0 _
                rw [huTEq]
                have hQRLe : len (exponent (exponent cfg)) ≤ Z := (le_add_self.trans hLenSum).trans hLZ
                have hCpyQR := (wCopy_runV hO (src := rQR) (dst := rS1) (tmp := rS2)
                  (by decide) (by decide) (by decide) param sNoOp hWNoOp
                  (by simp [sNoOp, slotSet, hBlank rS2 (by decide)])).weaken
                    (b2 := (2 * Z + 2) * (5 * wSimUnit Z)) (by
                  simp only [sNoOp, slotSet, show rS1 ≠ rQT by decide, show rS1 ≠ rQF by decide,
                    show rQR ≠ rQT by decide, show rQR ≠ rQF by decide, ↓reduceIte,
                    hBlank rS1 (by decide), show lh (0 : V) = 0 by simp, zero_add, hqRR, (enc2Tape_word_and_lh _).2]
                  refine mul_le_mul_v (add_le_add_left (Arithmetic.mul_le_mul_left hQRLe) 2)
                    (Arithmetic.mul_le_mul_left (wUnit_le_wSimUnit ?_))
                  calc 2 * totLen sNoOp ≤ 2 * (3 * Z) := Arithmetic.mul_le_mul_left hTNoOp
                    _ = 6 * Z := by rw [← mul_assoc]; norm_num
                    _ ≤ 500 * Z + 2000 := (Arithmetic.mul_le_mul_right (by norm_num)).trans le_self_add)
                let v1 := slotSet sNoOp rS1 (enc2Tape (exponent (exponent cfg)))
                have hCpyQR' : WRunV hO (wCopy rQR rS1 rS2) param sNoOp v1 0 ((2 * Z + 2) * (5 * wSimUnit Z)) := by
                  simpa [v1, sNoOp, slotSet, hqRR] using hCpyQR
                have hWv1 : AllWords v1 := allWords_slotSet hWNoOp (enc2Tape_word_and_lh _).1
                have hTv1 : totLen v1 ≤ 5 * Z := by
                  have := totLen_slotSet_le_add sNoOp rS1 (enc2Tape (exponent (exponent cfg)))
                  rw [(enc2Tape_word_and_lh _).2] at this
                  calc totLen v1 ≤ 3 * Z + 2 * Z := this.trans (add_le_add hTNoOp (Arithmetic.mul_le_mul_left hQRLe))
                    _ = 5 * Z := by rw [show (5 : V) = 3 + 2 by norm_num, add_mul]
                let v2 := slotSet sNoOp rS1 (enc2Tape (qH ∷ exponent (exponent cfg)))
                have hPushQH : WRunV hO (wBranch2Head rQH (wPush2 rS1 0) (wPush2 rS1 1) (wPush2 rS1 2))
                    param v1 v2 0 (6 * wSimUnit Z) := by
                  have hTv12 : totLen v1 + 2 ≤ 500 * Z + 2000 :=
                    (add_le_add_left hTv1 2).trans (mul_le_500Z (by norm_num) (by norm_num) Z)
                  refine (wBranch2Head_runV hO rQH (wPush2 rS1 0) (wPush2 rS1 1) (wPush2 rS1 2)
                    param v1 v2 qH (2 * wSimUnit Z) 0 hWv1 hqh3
                    (by simp only [v1, sNoOp, slotSet, show rQH ≠ rS1 by decide, show rQH ≠ rQT by decide,
                      show rQH ≠ rQF by decide, ↓reduceIte]; exact hqHR) ?_).weaken ?_
                  · have hPushK : ∀ k : Nat, qH = (k : V) → WRunV hO (wPush2 rS1 k) param v1 v2 0 (2 * wSimUnit Z) := by
                      intro k hk
                      have hp := (wPush2_runV hO rS1 k param v1 hWv1).weaken (Arithmetic.mul_le_mul_left (wUnit_le_wSimUnit hTv12))
                      have hEq : slotSet v1 rS1 (push2Sym (v1 rS1) (k : V)) = v2 := by
                        funext j; by_cases hj : j = rS1
                        · rw [hj]; simp [v2, v1, slotSet, ← hk, enc2Tape_adjoin]
                        · simp [v2, v1, slotSet, hj]
                      rwa [hEq] at hp
                    rcases lt_three_cases (show qH < 3 from hqh3) with h0 | h1 | h2
                    · simp only [h0, ↓reduceIte]; exact hPushK 0 (by simpa using h0)
                    · simp only [h1, h10, ↓reduceIte]; exact hPushK 1 (by simpa using h1)
                    · have h20 : (2 : V) ≠ 0 := by norm_num
                      have h21 : (2 : V) ≠ 1 := by norm_num
                      simp only [h2, h20, h21, ↓reduceIte]; exact hPushK 2 (by simpa using h2)
                  · rw [show (6 : V) = 4 + 2 by norm_num, add_mul]
                    exact add_le_add_left (Arithmetic.mul_le_mul_left (wUnit_le_wSimUnit hTv12)) _
                have hWv2 : AllWords v2 := allWords_slotSet hWNoOp (enc2Tape_word_and_lh _).1
                have hTv2 : totLen v2 ≤ 5 * Z + 2 := by
                  have := totLen_slotSet_le_add sNoOp rS1 (enc2Tape (qH ∷ exponent (exponent cfg)))
                  rw [(enc2Tape_word_and_lh _).2, len_adjoin, mul_add, mul_one] at this
                  calc totLen v2 ≤ 3 * Z + (2 * Z + 2) := this.trans
                        (add_le_add hTNoOp (add_le_add_left (Arithmetic.mul_le_mul_left hQRLe) 2))
                    _ = 5 * Z + 2 := by rw [show (5 : V) = 3 + 2 by norm_num, add_mul]; ac_rfl
                have hExt := (wExtractFromEnc2_runV hO (src := rS1) (dst := rS0) (by decide) param v2
                  (qH ∷ exponent (exponent cfg)) hWv2 (tapeSymsLt3_adjoin hqh3 hqr3)
                  (by simp [v2, slotSet])).weaken
                    (b2 := (Z + 3) * ((2 * Z + 7) * wSimUnit Z)) (by
                  rw [len_adjoin]
                  refine mul_le_mul_v (by rw [add_assoc, show (1 : V) + 2 = 3 by norm_num]; exact add_le_add_left hQRLe 3)
                    (mul_le_mul_v (by
                      rw [mul_add, mul_one, add_assoc, show (2 : V) + 5 = 7 by norm_num]
                      exact add_le_add_left (Arithmetic.mul_le_mul_left hQRLe) 7)
                      (wUnit_le_wSimUnit ?_))
                  calc totLen v2 + (len (exponent (exponent cfg)) + 1) + 2
                      ≤ (5 * Z + 2) + (Z + 1) + 2 := add_le_add_left (add_le_add hTv2 (add_le_add_left hQRLe 1)) 2
                    _ = 6 * Z + 5 := by
                        rw [show (6 : V) = 5 + 1 by norm_num, add_mul, one_mul, show (5 : V) = 2 + 1 + 2 by norm_num]; ac_rfl
                    _ ≤ 500 * Z + 2000 := mul_le_500Z (by norm_num) (by norm_num) Z)
                let v3 := slotSet sNoOp rS0 (cfgQueryWord cfg)
                have hV3Eq : slotSet (slotSet v2 rS1 0) rS0
                    (concatWord (v2 rS0) (queryWordHFS (fstIdx (qH ∷ exponent (exponent cfg)))
                      (sndIdx (qH ∷ exponent (exponent cfg))))) = v3 := by
                  funext j; by_cases j1 : j = rS0
                  · rw [j1]; simp [v3, v2, sNoOp, slotSet, hBlank rS0 (by decide), fstIdx_adjoin, sndIdx_adjoin,
                      concatWord_zero_left (queryWordHFS_word _ _), cfgQueryWord, qH]
                  · by_cases j2 : j = rS1
                    · rw [j2]; simp [v3, sNoOp, slotSet, j1, hBlank rS1 (by decide)]
                    · simp [v3, v2, slotSet, j1, j2]
                rw [hV3Eq] at hExt
                have hWv3 : AllWords v3 := allWords_slotSet hWNoOp (cfgQueryWord_word cfg)
                have hQwLen : lh (cfgQueryWord cfg) ≤ Z + 1 := by
                  have h1 : cfgQueryWord cfg = π₁ (queryScanIter (qH ∷ exponent (exponent cfg))
                      (len (qH ∷ exponent (exponent cfg)))) := by
                    have h := queryWordHFS_eq_scan_len (qH ∷ exponent (exponent cfg))
                    simpa [fstIdx_adjoin, sndIdx_adjoin, cfgQueryWord, qH] using h
                  rw [h1]
                  exact ((queryScanIter_props (tapeSymsLt3_adjoin hqh3 hqr3) _).2.1).trans
                    (by rw [len_adjoin]; exact add_le_add_left hQRLe 1)
                have hTv3 : totLen v3 ≤ 4 * Z + 1 := by
                  have := totLen_slotSet_le_add sNoOp rS0 (cfgQueryWord cfg)
                  calc totLen v3 ≤ 3 * Z + (Z + 1) := this.trans (add_le_add hTNoOp hQwLen)
                    _ = 4 * Z + 1 := by rw [show (4 : V) = 3 + 1 by norm_num, add_mul, one_mul]; ac_rfl
                have hQBr : WRunV hO (.queryBranch rS0
                    (.seq (wClear rS0) (.seq (wClear rQT) (.seq (wClear rQSim) (wRevMove rQF rQSim))))
                    (.seq (wClear rS0) (.seq (wClear rQF) (.seq (wClear rQSim) (wRevMove rQT rQSim)))))
                    param v3 (setSimCfg regs cfg') 0 ((8 * Z + 20) * wSimUnit Z) := by
                  refine (WRunV.queryBranch (r := rS0) hWv3 (bSub := (7 * Z + 15) * wSimUnit Z) ?_).weaken ?_
                  · have hv3S0 : v3 rS0 = cfgQueryWord cfg := by simp [v3, slotSet]
                    rw [hv3S0]
                    have hClrS0 : WRunV hO (wClear rS0) param v3 sNoOp 0 ((Z + 2) * wSimUnit Z) := by
                      have hc := (wClear_runV hO rS0 param v3 hWv3).weaken (b2 := (Z + 2) * wSimUnit Z) (by
                        rw [hv3S0]
                        refine mul_le_mul_v (by rw [show (2 : V) = 1 + 1 by norm_num, ← add_assoc]; exact add_le_add_left hQwLen 1) ?_
                        calc 10 * totLen v3 + 10 * (RUni : V) + 7 ≤ wUnit RUni (4 * Z + 1) := by
                              dsimp only [wUnit]
                              exact (add_le_add_left (add_le_add_left (Arithmetic.mul_le_mul_left hTv3) _) 7).trans
                                (add_le_add_right (by norm_num) _)
                          _ ≤ wSimUnit Z := wUnit_le_wSimUnit (mul_le_500Z (by norm_num) (by norm_num) Z))
                      have hEq : slotSet v3 rS0 0 = sNoOp := by
                        funext j; by_cases hj : j = rS0
                        · rw [hj]; simp [sNoOp, slotSet, hBlank rS0 (by decide)]
                        · simp [v3, slotSet, hj]
                      rwa [hEq] at hc
                    have hSetQT := hSetReg rQT rQF qT (Or.inr ⟨rfl, rfl, rfl⟩)
                    have hSetEq : ∀ q' : V, slotSet regs rQSim (unaryWord q') =
                        setSimCfg regs (pack q' (coefficient cfg) (exponent cfg)) := fun q' => by
                      funext j; rcases j with ⟨i, hi⟩; dsimp only [RUni] at hi
                      match i with
                      | 9 | 10 | 11 | 12 | 13 | 14 | 15 => simp [setSimCfg, slotSet, hwLR, hwHR, hwRR, hqLR, hqHR, hqRR]
                      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 16 | 17 | 18 | 19 | 20
                      | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => simp [setSimCfg, slotSet]
                      | _ + 30 => omega
                    by_cases hAns : OVal param (cfgQueryWord cfg) = 1
                    · simp only [hAns, ↓reduceIte]; rw [hCfg'Eq, ite_eq_left hAns, ← hSetEq qT]
                      refine (WRunV.seq_cont hClrS0 hSetQT).weaken ?_
                      rw [← add_mul]; exact Arithmetic.mul_le_mul_right (by
                        calc (Z + 2) + (5 * Z + 5) = 6 * Z + 7 := by
                              rw [show (6 : V) = 1 + 5 by norm_num, show (7 : V) = 2 + 5 by norm_num, add_mul, one_mul]; ac_rfl
                          _ ≤ 7 * Z + 15 := add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num))
                    · simp only [hAns, ↓reduceIte]; rw [hCfg'Eq, ite_eq_right hAns, ← hSetEq qF]
                      refine (WRunV.seq_cont hClrS0 hSetQF).weaken ?_
                      rw [← add_mul]; exact Arithmetic.mul_le_mul_right (by
                        calc (Z + 2) + (5 * Z + 5) = 6 * Z + 7 := by
                              rw [show (6 : V) = 1 + 5 by norm_num, show (7 : V) = 2 + 5 by norm_num, add_mul, one_mul]; ac_rfl
                          _ ≤ 7 * Z + 15 := add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num))
                  · have hStepQ : 9 * totLen v3 + 4 * (RUni : V) + 9 ≤ wSimUnit Z := by
                      refine le_trans ?_ (wUnit_le_wSimUnit (mul_le_500Z (k := 4) (by norm_num) (c := 1) (by norm_num) Z))
                      dsimp only [wUnit]
                      exact add_le_add (add_le_add
                        ((Arithmetic.mul_le_mul_right (by norm_num)).trans (Arithmetic.mul_le_mul_left hTv3))
                        (Arithmetic.mul_le_mul_right (by norm_num))) (by norm_num)
                    calc (9 * totLen v3 + 4 * (RUni : V) + 9) + (7 * Z + 15) * wSimUnit Z
                        ≤ 1 * wSimUnit Z + (7 * Z + 15) * wSimUnit Z := by rw [one_mul]; exact add_le_add_left hStepQ _
                      _ = (7 * Z + 16) * wSimUnit Z := by rw [← add_mul, show (16 : V) = 1 + 15 by norm_num]; ac_rfl
                      _ ≤ (8 * Z + 20) * wSimUnit Z := Arithmetic.mul_le_mul_right
                          (add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num))
                have hSeq := WRunV.seq_cont hCpyQR' (WRunV.seq_cont hPushQH (WRunV.seq_cont hExt hQBr))
                refine (WRunV.popBranch_empty (r := rS4) hWNoOp (by simp [sNoOp, slotSet, hBlank rS4 (by decide)]) hSeq).weaken ?_
                have hTop1 : 10 * totLen sNoOp + 10 * (RUni : V) + 6 ≤ wSimUnit Z :=
                  wStep_le_wSimUnit (hTNoOp.trans ((Arithmetic.mul_le_mul_right (by norm_num)).trans le_self_add))
                have hA : (2 * Z + 2) * (5 * wSimUnit Z) = (10 * Z + 10) * wSimUnit Z := by
                  rw [add_mul, ← mul_assoc (2 * Z) 5, mul_comm (2 * Z) 5, ← mul_assoc 5 2,
                    show (5 : V) * 2 = 10 by norm_num, ← mul_assoc 2 5, show (2 : V) * 5 = 10 by norm_num, ← add_mul]
                have hB : (Z + 3) * ((2 * Z + 7) * wSimUnit Z) ≤ (2 * Z * Z + 13 * Z + 21) * wSimUnit Z := by
                  rw [← mul_assoc]; apply Arithmetic.mul_le_mul_right
                  have : (Z + 3) * (2 * Z + 7) = 2 * Z * Z + 13 * Z + 21 := by
                    rw [add_mul, mul_add Z, mul_add 3, ← mul_assoc 3 2, show (3 : V) * 2 = 6 by norm_num,
                      show (3 : V) * 7 = 21 by norm_num]
                    calc Z * (2 * Z) + Z * 7 + (6 * Z + 21) = 2 * Z * Z + (7 + 6) * Z + 21 := by
                          rw [add_mul]; ac_rfl
                      _ = 2 * Z * Z + 13 * Z + 21 := by norm_num
                  exact le_of_eq this
                calc (10 * totLen sNoOp + 10 * (RUni : V) + 6) +
                      ((2 * Z + 2) * (5 * wSimUnit Z) + (6 * wSimUnit Z +
                        ((Z + 3) * ((2 * Z + 7) * wSimUnit Z) + (8 * Z + 20) * wSimUnit Z)))
                    ≤ 1 * wSimUnit Z + ((10 * Z + 10) * wSimUnit Z + (6 * wSimUnit Z +
                        ((2 * Z * Z + 13 * Z + 21) * wSimUnit Z + (8 * Z + 20) * wSimUnit Z))) := by
                      rw [one_mul, hA]
                      exact add_le_add hTop1 (add_le_add_right (add_le_add_right (add_le_add_left hB _) _) _)
                  _ = (2 * Z * Z + 31 * Z + 58) * wSimUnit Z := by
                      rw [show (31 : V) = 10 + 13 + 8 by norm_num, show (58 : V) = 1 + 10 + 6 + 21 + 20 by norm_num]
                      simp only [add_mul, one_mul]; ac_rfl
                  _ ≤ (7 * Z + 30) * (7 * Z + 30) * wSimUnit Z := by
                      rw [sq_lin_expand 7 30 Z]; norm_num
                      exact Arithmetic.mul_le_mul_right (add_le_add (add_le_add
                        (Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_right (by norm_num)))
                        (Arithmetic.mul_le_mul_right (by norm_num))) (by norm_num))
          have hPopOp : ∀ (m : V) (onE onB : WProg RUni) (bSub : V), m ≤ op →
              (m = 0 → WRunV hO onE param sNoOp (setSimCfg regs cfg') 0 bSub) →
              (∀ m', m = m' + 1 → WRunV hO onB param (slotSet sNoOp rOp (unaryWord m')) (setSimCfg regs cfg') 0 bSub) →
              WRunV hO (.popBranch rOp onE onB onB) param (slotSet sNoOp rOp (unaryWord m)) (setSimCfg regs cfg') 0
                (wSimUnit Z + bSub) := by
            intro m onE onB bSub hm hE hB
            have hWm : AllWords (slotSet sNoOp rOp (unaryWord m)) := allWords_slotSet hWNoOp (unaryWord_word m)
            have hTm : totLen (slotSet sNoOp rOp (unaryWord m)) ≤ 4 * Z := by
              have := totLen_slotSet_le_add sNoOp rOp (unaryWord m)
              rw [lh_unaryWord] at this
              calc totLen _ ≤ 3 * Z + Z := this.trans (add_le_add hTNoOp (hm.trans hOpLe))
                _ = 4 * Z := by rw [show (4 : V) = 3 + 1 by norm_num, add_mul, one_mul]
            have hStepM : 10 * totLen (slotSet sNoOp rOp (unaryWord m)) + 10 * (RUni : V) + 6 ≤ wSimUnit Z :=
              (wStep_le_wUnit hTm).trans (wUnit_le_wSimUnit ((Arithmetic.mul_le_mul_right (by norm_num)).trans le_self_add))
            rcases zero_or_succ m with rfl | ⟨m', rfl⟩
            · have hEq0 : slotSet sNoOp rOp (unaryWord (0 : V)) = sNoOp := by
                funext j; by_cases hj : j = rOp
                · rw [hj]; simp [sNoOp, slotSet, hBlank rOp (by decide)]
                · simp [slotSet, hj]
              rw [hEq0]
              exact (WRunV.popBranch_empty (r := rOp) hWNoOp (by simp [sNoOp, slotSet, hBlank rOp (by decide)])
                (hE rfl)).weaken (add_le_add_left (by rw [← hEq0]; exact hStepM) _)
            · have hPop : slotSet (slotSet sNoOp rOp (unaryWord (m' + 1))) rOp (unaryWord m') =
                  slotSet sNoOp rOp (unaryWord m') := by
                funext j; by_cases hj : j = rOp <;> simp [slotSet, hj]
              refine (WRunV.popBranch_bit (r := rOp) hWm (unaryWord_word m') (Or.inr rfl)
                (by simp [slotSet, unaryWord_succ])
                (by simp only [h10, ↓reduceIte, hPop]; exact hB m' rfl)).weaken (add_le_add_left hStepM _)
          let bLeaf : V := (8 * Z + 40) * (8 * Z + 40) * wSimUnit Z
          have hLinLeLeaf : (5 * Z + 20) * wSimUnit Z ≤ bLeaf := Arithmetic.mul_le_mul_right (by
            calc 5 * Z + 20 ≤ 1 * (8 * Z + 40) := by
                  rw [one_mul]; exact add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num)
              _ ≤ (8 * Z + 40) * (8 * Z + 40) :=
                  Arithmetic.mul_le_mul_right (le_trans (by norm_num) le_add_self))
          have hClr2 : WRunV hO (.seq (wClear rQF) (wClear rQT)) param sNoOp regs 0 ((5 * Z + 20) * wSimUnit Z) := by
            have c1 := hClrReg rQF sNoOp hWNoOp
              (hTNoOp.trans ((Arithmetic.mul_le_mul_right (by norm_num)).trans le_self_add))
              (by simp [sNoOp, slotSet, hQFLe])
            let v1 := slotSet sNoOp rQF 0
            have hWv1 : AllWords v1 := allWords_slotSet hWNoOp word_zero
            have hTv1 : totLen v1 ≤ 3 * Z := (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans hTNoOp
            have c2 := hClrReg rQT v1 hWv1
              (hTv1.trans ((Arithmetic.mul_le_mul_right (by norm_num)).trans le_self_add))
              (by simp [v1, sNoOp, slotSet, hQTLe])
            have hEqR : slotSet v1 rQT 0 = regs := by
              funext j; by_cases j1 : j = rQT
              · rw [j1]; simp [slotSet, hBlank rQT (by decide)]
              · by_cases j2 : j = rQF
                · rw [j2]; simp [v1, slotSet, j1, hBlank rQF (by decide)]
                · simp [v1, sNoOp, slotSet, j1, j2]
            rw [hEqR] at c2
            refine (WRunV.seq_cont c1 c2).weaken ?_
            rw [← add_mul]; exact Arithmetic.mul_le_mul_right (by
              calc Z + 1 + (Z + 1) = 2 * Z + 2 := by rw [two_mul, show (2 : V) = 1 + 1 by norm_num]; ac_rfl
                _ ≤ 5 * Z + 20 := add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num))
          refine (WRunV.popBranch_empty (r := rS4) hW2 (by simp [hS2Eq, slotSet, hBlank rS4 (by decide)])
            (show WRunV hO _ param s2 (setSimCfg regs cfg') 0 (12 * wSimUnit Z + bLeaf) from ?_)).weaken (by
            have hTop : 10 * totLen s2 + 10 * (RUni : V) + 6 ≤ wSimUnit Z :=
              wStep_le_wSimUnit (hT2.trans (mul_le_500Z (by norm_num) (by norm_num) Z))
            calc (10 * totLen s2 + 10 * (RUni : V) + 6) + (12 * wSimUnit Z + bLeaf)
                ≤ 1 * wSimUnit Z + (12 * wSimUnit Z + bLeaf) := by rw [one_mul]; exact add_le_add_left hTop _
              _ = (13 + (8 * Z + 40) * (8 * Z + 40)) * wSimUnit Z := by
                  dsimp only [bLeaf]; rw [show (13 : V) = 1 + 12 by norm_num]; simp only [add_mul, one_mul]; ac_rfl
              _ ≤ (10 * Z + 50) * (10 * Z + 50) * wSimUnit Z := by
                  rw [sq_lin_expand 8 40 Z, sq_lin_expand 10 50 Z]; norm_num
                  refine Arithmetic.mul_le_mul_right ?_
                  calc 13 + (64 * Z * Z + 640 * Z + 1600) = 64 * Z * Z + 640 * Z + 1613 := by
                        rw [show (1613 : V) = 13 + 1600 by norm_num]; ac_rfl
                    _ ≤ 100 * Z * Z + 1000 * Z + 2500 := add_le_add (add_le_add
                        (Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_right (by norm_num)))
                        (Arithmetic.mul_le_mul_right (by norm_num))) (by norm_num))
          · rw [hS2Eq]
            refine (hPopOp op _ _ (11 * wSimUnit Z + bLeaf) (le_refl _)
              (fun h0 => by
                have hMode0 : oracleBranchMode e cfg = 0 := by
                  unfold oracleBranchMode; dsimp only
                  change (if ins ≠ 0 ∧ op = 11 ∧ _ then 2 else if ins ≠ 0 ∧ op ≠ 0 ∧ _ then 1 else 0) = 0
                  simp [h0]
                have hCfg'Eq : cfg' = cfg := by unfold cfg' stepCfgByAnswer; dsimp only; rw [hMode0]; simp
                rw [hCfg'Eq, ← hCfg]; exact hClr2.weaken (hLinLeLeaf.trans le_add_self))
              (fun m1 hm1 => ?_)).weaken (by rw [show (12 : V) = 1 + 11 by norm_num, add_mul, one_mul, add_assoc])
            have hm1Le : m1 ≤ op := by rw [hm1]; exact le_self_add
            have hSubLe : ∀ {a b : V}, a ≤ op → a = b + 1 → b ≤ op := fun ha h =>
              le_trans (by rw [h]; exact le_self_add) ha
            have hStepPop : ∀ (k : Nat) (m : V) (onE onB : WProg RUni), m ≤ op →
                (m = 0 → WRunV hO onE param sNoOp (setSimCfg regs cfg') 0 ((k : V) * wSimUnit Z + bLeaf)) →
                (∀ m', m = m' + 1 → WRunV hO onB param (slotSet sNoOp rOp (unaryWord m')) (setSimCfg regs cfg') 0
                  ((k : V) * wSimUnit Z + bLeaf)) →
                WRunV hO (.popBranch rOp onE onB onB) param (slotSet sNoOp rOp (unaryWord m)) (setSimCfg regs cfg') 0
                  (((k + 1 : Nat) : V) * wSimUnit Z + bLeaf) := fun k m onE onB hm hE hB =>
              (hPopOp m onE onB ((k : V) * wSimUnit Z + bLeaf) hm hE hB).weaken
                (by rw [Nat.cast_add, Nat.cast_one, add_comm (k : V) 1, add_mul, one_mul, add_assoc])
            refine hStepPop 10 m1 _ _ hm1Le
              (fun h0 => (hDoWork 1 (by omega) (by rw [hm1, h0]; norm_num)).weaken (hLinLeLeaf.trans le_add_self))
              (fun m2 hm2 => let l2 := hSubLe hm1Le hm2; hStepPop 9 m2 _ _ l2
              (fun h0 => (hDoWork 2 (by omega) (by rw [hm1, hm2, h0]; norm_num)).weaken (hLinLeLeaf.trans le_add_self))
              (fun m3 hm3 => let l3 := hSubLe l2 hm3; hStepPop 8 m3 _ _ l3
              (fun h0 => (hDoWork 3 (by omega) (by rw [hm1, hm2, hm3, h0]; norm_num)).weaken (hLinLeLeaf.trans le_add_self))
              (fun m4 hm4 => let l4 := hSubLe l3 hm4; hStepPop 7 m4 _ _ l4
              (fun h0 => (hDoWork 4 (by omega) (by rw [hm1, hm2, hm3, hm4, h0]; norm_num)).weaken (hLinLeLeaf.trans le_add_self))
              (fun m5 hm5 => let l5 := hSubLe l4 hm5; hStepPop 6 m5 _ _ l5
              (fun h0 => (hDoWork 5 (by omega) (by rw [hm1, hm2, hm3, hm4, hm5, h0]; norm_num)).weaken (hLinLeLeaf.trans le_add_self))
              (fun m6 hm6 => let l6 := hSubLe l5 hm6; hStepPop 5 m6 _ _ l6
              (fun h0 => (hDoQuery 1 (by omega) (by rw [hm1, hm2, hm3, hm4, hm5, hm6, h0]; norm_num)).weaken (hLinLeLeaf.trans le_add_self))
              (fun m7 hm7 => let l7 := hSubLe l6 hm7; hStepPop 4 m7 _ _ l7
              (fun h0 => (hDoQuery 2 (by omega) (by rw [hm1, hm2, hm3, hm4, hm5, hm6, hm7, h0]; norm_num)).weaken (hLinLeLeaf.trans le_add_self))
              (fun m8 hm8 => let l8 := hSubLe l7 hm8; hStepPop 3 m8 _ _ l8
              (fun h0 => (hDoQuery 3 (by omega) (by rw [hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, h0]; norm_num)).weaken (hLinLeLeaf.trans le_add_self))
              (fun m9 hm9 => let l9 := hSubLe l8 hm9; hStepPop 2 m9 _ _ l9
              (fun h0 => (hDoQuery 4 (by omega) (by rw [hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, h0]; norm_num)).weaken (hLinLeLeaf.trans le_add_self))
              (fun m10 hm10 => let l10 := hSubLe l9 hm10; hStepPop 1 m10 _ _ l10
              (fun h0 => (hDoQuery 5 (by omega) (by rw [hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, h0]; norm_num)).weaken (hLinLeLeaf.trans le_add_self))
              (fun m11 hm11 => (hPopOp m11 _ _ bLeaf (hSubLe l10 hm11)
              (fun h0 => hDoOracle (by rw [hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, h0]; norm_num))
              (fun m12 hm12 => ?_)).weaken (by rw [Nat.cast_one, one_mul])))))))))))
            have hOpEq12 : op = m12 + 12 := by
              rw [hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8, hm9, hm10, hm11, hm12]
              simp only [add_assoc]; norm_num
            have hOpGt11 : (11 : V) < op := by
              rw [hOpEq12, show (12 : V) = 11 + 1 by norm_num, ← add_assoc]
              exact lt_of_le_of_lt le_add_self (lt_add_one _)
            have hNotSmall : ∀ k : Nat, k ≤ 11 → op ≠ (k : V) := fun k hk heq => by
              have hle : (k : V) ≤ 11 := by exact_mod_cast hk
              rw [heq] at hOpGt11; exact not_le_of_gt hOpGt11 hle
            have hMode1 : oracleBranchMode e cfg = 1 := by
              unfold oracleBranchMode; dsimp only
              change (if ins ≠ 0 ∧ op = 11 ∧ _ then 2 else if ins ≠ 0 ∧ op ≠ 0 ∧ op ≠ 11 ∧ qF < len e then 1 else 0) = 1
              simp [hIns0, show op ≠ 0 by simpa using hNotSmall 0 (by omega),
                show op ≠ 11 by simpa using hNotSmall 11 (by omega), hLtF]
            have hCfg'Eq : cfg' = cfg := by
              have h12 : (1 : V) ≠ 2 := by norm_num
              have hNot15 : ¬(op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5) := by
                rintro (h | h | h | h | h)
                · exact hNotSmall 1 (by omega) (by simpa using h)
                · exact hNotSmall 2 (by omega) (by simpa using h)
                · exact hNotSmall 3 (by omega) (by simpa using h)
                · exact hNotSmall 4 (by omega) (by simpa using h)
                · exact hNotSmall 5 (by omega) (by simpa using h)
              have hNot610 : ¬(op = 6 ∨ op = 7 ∨ op = 8 ∨ op = 9 ∨ op = 10) := by
                rintro (h | h | h | h | h)
                · exact hNotSmall 6 (by omega) (by simpa using h)
                · exact hNotSmall 7 (by omega) (by simpa using h)
                · exact hNotSmall 8 (by omega) (by simpa using h)
                · exact hNotSmall 9 (by omega) (by simpa using h)
                · exact hNotSmall 10 (by omega) (by simpa using h)
              unfold cfg' stepCfgByAnswer; dsimp only; rw [hMode1]
              simp only [h12, ↓reduceIte, ordinaryOracle]
              change (if op = 1 ∨ op = 2 ∨ op = 3 ∨ op = 4 ∨ op = 5 then _
                else if op = 6 ∨ op = 7 ∨ op = 8 ∨ op = 9 ∨ op = 10 then _ else cfg) = cfg
              rw [ite_eq_right hNot15, ite_eq_right hNot610]
            have hm12Le : m12 ≤ Z := (by rw [hOpEq12]; exact le_self_add : m12 ≤ op).trans hOpLe
            let st12 := slotSet sNoOp rOp (unaryWord m12)
            have hW12 : AllWords st12 := allWords_slotSet hWNoOp (unaryWord_word m12)
            have hT12 : totLen st12 ≤ 4 * Z := by
              have := totLen_slotSet_le_add sNoOp rOp (unaryWord m12)
              rw [lh_unaryWord] at this
              calc totLen st12 ≤ 3 * Z + Z := this.trans (add_le_add hTNoOp hm12Le)
                _ = 4 * Z := by rw [show (4 : V) = 3 + 1 by norm_num, add_mul, one_mul]
            rw [hCfg'Eq, ← hCfg]
            exact (hClrDecRun st12 hW12 (hT12.trans ((Arithmetic.mul_le_mul_right (by norm_num)).trans le_self_add))
              (by simp [st12, sNoOp, slotSet, hQFLe]) (by simp [st12, sNoOp, slotSet, hQTLe])
              (by simp [st12, slotSet, hm12Le])
              (fun j j1 j2 j3 => by simp [st12, sNoOp, slotSet, j1, j2, j3])).weaken
              ((Arithmetic.mul_le_mul_right (add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num))).trans hLinLeLeaf)

/-- Register-map helper clearing all simulator slots `6..19`. -/
def clearSimRegs (regs : Fin RUni → V) : Fin RUni → V :=
  fun j => if 6 ≤ j.val ∧ j.val ≤ 19 then 0 else regs j

/-- Exact `WRunV` specification of `wClearSim`: clears registers `6..19` within `(14 * Z + 14) * wSimUnit Z`. -/
theorem wClearSim_runV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (param : V) (regs : Fin RUni → V) (Z : V)
    (hW : AllWords regs) (hTotZ : totLen regs ≤ Z) :
    WRunV hO wClearSim param regs (clearSimRegs regs) 0 ((14 * Z + 14) * wSimUnit Z) := by
  ul_fast_pa V
  have hStep : ∀ (r : Fin RUni) (st : Fin RUni → V), AllWords st → totLen st ≤ Z →
      WRunV hO (wClear r) param st (slotSet st r 0) 0 ((Z + 1) * wSimUnit Z) :=
    fun r st hWs hTs => wClear_sim hO r param st Z hWs (hTs.trans (z_le_500Z Z)) ((lh_slot_le_totLen st r).trans hTs)
  have hDec : ∀ (r : Fin RUni) (st : Fin RUni → V), AllWords st → totLen st ≤ Z →
      AllWords (slotSet st r 0) ∧ totLen (slotSet st r 0) ≤ Z := fun r st hWs hTs =>
    ⟨allWords_slotSet hWs word_zero, (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans hTs⟩
  let s1 := slotSet regs rESim 0; have h1 := hDec rESim regs hW hTotZ
  let s2 := slotSet s1 rELen 0; have h2 := hDec rELen s1 h1.1 h1.2
  let s3 := slotSet s2 rSteps 0; have h3 := hDec rSteps s2 h2.1 h2.2
  let s4 := slotSet s3 rQSim 0; have h4 := hDec rQSim s3 h3.1 h3.2
  let s5 := slotSet s4 rWL 0; have h5 := hDec rWL s4 h4.1 h4.2
  let s6 := slotSet s5 rWH 0; have h6 := hDec rWH s5 h5.1 h5.2
  let s7 := slotSet s6 rWR 0; have h7 := hDec rWR s6 h6.1 h6.2
  let s8 := slotSet s7 rQL 0; have h8 := hDec rQL s7 h7.1 h7.2
  let s9 := slotSet s8 rQH 0; have h9 := hDec rQH s8 h8.1 h8.2
  let s10 := slotSet s9 rQR 0; have h10 := hDec rQR s9 h9.1 h9.2
  let s11 := slotSet s10 rQF 0; have h11 := hDec rQF s10 h10.1 h10.2
  let s12 := slotSet s11 rQT 0; have h12 := hDec rQT s11 h11.1 h11.2
  let s13 := slotSet s12 rOp 0; have h13 := hDec rOp s12 h12.1 h12.2
  let s14 := slotSet s13 rObs 0
  have hEq : s14 = clearSimRegs regs := by
    funext j; rcases j with ⟨i, hi⟩; dsimp only [RUni] at hi
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
    | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 =>
      simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, clearSimRegs, slotSet]
    | _ + 30 => omega
  have hAll := WRunV.seq_cont (hStep rESim regs hW hTotZ)
    (WRunV.seq_cont (hStep rELen s1 h1.1 h1.2)
    (WRunV.seq_cont (hStep rSteps s2 h2.1 h2.2)
    (WRunV.seq_cont (hStep rQSim s3 h3.1 h3.2)
    (WRunV.seq_cont (hStep rWL s4 h4.1 h4.2)
    (WRunV.seq_cont (hStep rWH s5 h5.1 h5.2)
    (WRunV.seq_cont (hStep rWR s6 h6.1 h6.2)
    (WRunV.seq_cont (hStep rQL s7 h7.1 h7.2)
    (WRunV.seq_cont (hStep rQH s8 h8.1 h8.2)
    (WRunV.seq_cont (hStep rQR s9 h9.1 h9.2)
    (WRunV.seq_cont (hStep rQF s10 h10.1 h10.2)
    (WRunV.seq_cont (hStep rQT s11 h11.1 h11.2)
    (WRunV.seq_cont (hStep rOp s12 h12.1 h12.2)
      (hStep rObs s13 h13.1 h13.2)))))))))))))
  change WRunV hO wClearSim param regs s14 0 _ at hAll
  rw [hEq] at hAll
  refine hAll.weaken ?_
  have h14 : (14 : V) * Z + 14 = 14 * (Z + 1) := by rw [mul_add, mul_one]
  rw [h14, mul_assoc]
  rw [show (14 : V) = 1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + 1)))))))))))) by norm_num]
  simp only [add_mul, one_mul]; exact le_refl _

/-- Exact `WRunV` specification of `wSimTM inReg` (`inReg ∈ {rX, rPair}`): runs `e` on `regs inReg`
for `steps` physical transitions matching `execOracle`, placing `cfg = π₁ (execOracle ...)` in
`rQSim..rQR` and `unaryWord (observeOracle e cfg)` in `rObs` within `(steps + 4) * wSimStepB Z`. -/
theorem wSimTM_runV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {inReg : Fin RUni}
    (hIn : inReg = rX ∨ inReg = rPair)
    (param : V) (regs : Fin RUni → V) (e steps Z : V) (hW : AllWords regs)
    (he : regs rESim = unaryWord e) (hSt : regs rSteps = unaryWord steps)
    (hBlank : ∀ j : Fin RUni, j = rELen ∨ 9 ≤ j.val → regs j = 0)
    (hTotZ : totLen regs + 3 * e + 3 * steps + 2 * lh (regs inReg) + 10 ≤ Z) :
    let cfgEnd := π₁ (execOracle OVal hO param e (regs inReg) steps)
    let rOut := slotSet (setSimCfg (slotSet (slotSet regs rELen (unaryWord (len e))) rSteps 0) cfgEnd)
      rObs (unaryWord (observeOracle e cfgEnd))
    WRunV hO (wSimTM inReg) param regs rOut 0 ((steps + 4) * wSimStepB Z) := by
  classical
  ul_fast_pa V
  have h10 : (1 : V) ≠ 0 := Arithmetic.one_ne_zero
  let xIn := regs inReg
  have hxW : Word xIn := hW inReg
  have hTotLe : totLen regs ≤ Z := (le_self_add.trans (le_self_add.trans (le_self_add.trans le_self_add))).trans hTotZ
  have heZ : e ≤ Z := by
    have : e ≤ 3 * e := by rw [show (3 : V) = 1 + 2 by norm_num, add_mul, one_mul]; exact le_self_add
    exact ((this.trans le_add_self).trans (le_self_add.trans (le_self_add.trans le_self_add))).trans hTotZ
  have hStZ : steps ≤ Z := by
    have : steps ≤ 3 * steps := by rw [show (3 : V) = 1 + 2 by norm_num, add_mul, one_mul]; exact le_self_add
    exact ((this.trans le_add_self).trans (le_self_add.trans le_self_add)).trans hTotZ
  have hLxZ : lh xIn ≤ Z := by
    have : lh xIn ≤ 2 * lh xIn := by rw [two_mul]; exact le_self_add
    exact ((this.trans le_add_self).trans le_self_add).trans hTotZ
  have hLenEZ : len e ≤ Z := (PhysicalTMTwoBitTape.len_le_self e).trans heZ
  have hB : ∀ j : Fin RUni, 9 ≤ j.val → regs j = 0 := fun j hj => hBlank j (Or.inr hj)
  have hEL0 : regs rELen = 0 := hBlank rELen (Or.inl rfl)
  have hC1 := (wCopy_runV hO (src := rESim) (dst := rS0) (tmp := rS1) (by decide) (by decide) (by decide)
    param regs hW (hB rS1 (by decide))).weaken
    (b2 := (Z + 2) * (5 * wSimUnit Z)) (by
      rw [hB rS0 (by decide), show lh (0 : V) = 0 by simp, zero_add, he, lh_unaryWord]
      refine mul_le_mul_v (add_le_add_left heZ 2) (Arithmetic.mul_le_mul_left (wUnit_le_wSimUnit ?_))
      calc 2 * totLen regs ≤ 2 * Z := Arithmetic.mul_le_mul_left hTotLe
        _ ≤ 500 * Z + 2000 := (Arithmetic.mul_le_mul_right (by norm_num)).trans le_self_add)
  let s1 := slotSet regs rS0 (unaryWord e)
  have hC1' : WRunV hO (wCopy rESim rS0 rS1) param regs s1 0 ((Z + 2) * (5 * wSimUnit Z)) := by
    simpa [s1, he] using hC1
  have hW1 : AllWords s1 := allWords_slotSet hW (unaryWord_word _)
  have hT1 : totLen s1 ≤ totLen regs + e := by
    have := totLen_slotSet_le_add regs rS0 (unaryWord e); rwa [lh_unaryWord] at this
  have hLenRun := (wUnaryLen_runV hO (eReg := rS0) (outReg := rELen) (aReg := rS1) (bReg := rS2)
    (mReg := rS3) (oddReg := rS4) (tmpA := rS5) (tmpB := rS6) (flagReg := rS7) (resFlag := rS8)
    (by decide) param s1 e hW1
    (by simp [s1, slotSet]) (by simp [s1, slotSet, hEL0])
    (by simp [s1, slotSet, hB rS1 (by decide)]) (by simp [s1, slotSet, hB rS2 (by decide)])
    (by simp [s1, slotSet, hB rS3 (by decide)]) (by simp [s1, slotSet, hB rS4 (by decide)])
    (by simp [s1, slotSet, hB rS5 (by decide)]) (by simp [s1, slotSet, hB rS6 (by decide)])
    (by simp [s1, slotSet, hB rS7 (by decide)]) (by simp [s1, slotSet, hB rS8 (by decide)])).weaken
      (b2 := (Z + 2) * (5 * wSimUnit Z)) (by
      refine mul_le_mul_v (add_le_add_left hLenEZ 2) (Arithmetic.mul_le_mul_left (wPoly_le_wSimUnit ?_))
      dsimp only [RUni]
      have hT1Z : totLen s1 ≤ 2 * Z := by rw [two_mul]; exact hT1.trans (add_le_add hTotLe heZ)
      calc (30 : V) * (totLen s1 + e + 4) ≤ 30 * (2 * Z + Z + 4) :=
            Arithmetic.mul_le_mul_left (add_le_add_left (add_le_add hT1Z heZ) 4)
        _ = 90 * Z + 120 := by
            rw [show 2 * Z + Z = 3 * Z by rw [show (3 : V) = 2 + 1 by norm_num, add_mul, one_mul]]
            rw [mul_add, ← mul_assoc]; norm_num
        _ ≤ 500 * Z + 2000 := mul_le_500Z (by norm_num) (by norm_num) Z)
  let s2 := slotSet regs rELen (unaryWord (len e))
  have hS2Eq : slotSet (slotSet s1 rS0 0) rELen (unaryWord (len e)) = s2 := by
    funext j; by_cases j1 : j = rELen
    · rw [j1]; simp [s2, slotSet]
    · by_cases j2 : j = rS0
      · rw [j2]; simp [s2, slotSet, j1, hB rS0 (by decide)]
      · simp [s2, s1, slotSet, j1, j2]
  rw [hS2Eq] at hLenRun
  have hW2 : AllWords s2 := allWords_slotSet hW (unaryWord_word _)
  have hT2 : totLen s2 ≤ totLen regs + e := by
    have := totLen_slotSet_le_add regs rELen (unaryWord (len e))
    rw [lh_unaryWord] at this; exact this.trans (add_le_add_right (PhysicalTMTwoBitTape.len_le_self e) _)
  have hInDist : List.Nodup [inReg, rS0, rS1, rWH, rWR] := by rcases hIn with rfl | rfl <;> decide
  have hInNeEL : inReg ≠ rELen := by rcases hIn with rfl | rfl <;> decide
  have hInitW := (wInitWorkTape_runV hO (xSrc := inReg) (tmpCopy := rS0) (tmpAux := rS1) (wH := rWH) (wR := rWR)
    hInDist param s2 xIn hW2
    (by simp [s2, slotSet, hInNeEL, xIn]) (by simp [s2, slotSet, hB rS0 (by decide)])
    (by simp [s2, slotSet, hB rS1 (by decide)]) (by simp [s2, slotSet, hB rWH (by decide)])
    (by simp [s2, slotSet, hB rWR (by decide)])).weaken (b2 := (10 * Z + 20) * wSimUnit Z) (by
      refine mul_le_mul_v (add_le_add_left (Arithmetic.mul_le_mul_left hLxZ) 20) (wUnit_le_wSimUnit ?_)
      have hT2Z : totLen s2 ≤ 2 * Z := by rw [two_mul]; exact hT2.trans (add_le_add hTotLe heZ)
      calc 2 * totLen s2 + 4 * lh xIn + 4 ≤ 2 * (2 * Z) + 4 * Z + 4 :=
            add_le_add_left (add_le_add (Arithmetic.mul_le_mul_left hT2Z) (Arithmetic.mul_le_mul_left hLxZ)) 4
        _ = 8 * Z + 4 := by
            rw [← mul_assoc 2 2, show (2 : V) * 2 = 4 by norm_num, ← add_mul, show (4 : V) + 4 = 8 by norm_num]
        _ ≤ 500 * Z + 2000 := mul_le_500Z (by norm_num) (by norm_num) Z)
  let s3 := slotSet (slotSet s2 rWR (enc2Tape (sndIdx (input xIn)))) rWH (enc2Head (fstIdx (input xIn)))
  have hW3 : AllWords s3 := allWords_slotSet (allWords_slotSet hW2 (enc2Tape_word_and_lh _).1) (enc2Head_word_and_lh _).1
  have hT3 : totLen s3 ≤ totLen regs + e + 2 * lh xIn + 2 := by
    have a1 := totLen_slotSet_le_add s2 rWR (enc2Tape (sndIdx (input xIn)))
    have a2 := totLen_slotSet_le_add (slotSet s2 rWR (enc2Tape (sndIdx (input xIn))))
      rWH (enc2Head (fstIdx (input xIn)))
    rw [(enc2Tape_word_and_lh _).2] at a1; rw [(enc2Head_word_and_lh _).2] at a2
    have hLenSnd : len (sndIdx (input xIn)) ≤ lh xIn := by
      have h1 : len (sndIdx (input xIn)) ≤ len (input xIn) := by
        rcases nil_or_adjoin (input xIn) with h0 | ⟨a, tl, hEq⟩
        · rw [h0]; simp [sndIdx, pi₂_zero]
        · rw [hEq, sndIdx_adjoin, len_adjoin]; exact le_self_add
      rwa [input_length, length_of_word hxW] at h1
    exact a2.trans (add_le_add_left (a1.trans (add_le_add hT2 (Arithmetic.mul_le_mul_left hLenSnd))) 2)
  have hPushQH := (wPush2_runV hO rQH 0 param s3 hW3).weaken (b2 := 2 * wSimUnit Z) (by
    refine Arithmetic.mul_le_mul_left (wUnit_le_wSimUnit ?_)
    have hT3Z : totLen s3 ≤ Z := by
      have he3 : e ≤ 3 * e := by rw [show (3 : V) = 1 + 2 by norm_num, add_mul, one_mul]; exact le_self_add
      calc totLen s3 ≤ totLen regs + e + 2 * lh xIn + 2 := hT3
        _ ≤ totLen regs + 3 * e + 2 * lh xIn + 2 := add_le_add_left (add_le_add_left (add_le_add_right he3 _) _) 2
        _ ≤ totLen regs + 3 * e + 3 * steps + 2 * lh xIn + 10 := by
            exact add_le_add (add_le_add_left (le_self_add (a := totLen regs + 3 * e) (b := 3 * steps)) _) (by norm_num)
        _ ≤ Z := hTotZ
    calc totLen s3 + 2 ≤ Z + 2 := add_le_add_left hT3Z 2
      _ ≤ 500 * Z + 2000 := add_le_add (by rw [show (500 : V) = 1 + 499 by norm_num, add_mul, one_mul]; exact le_self_add) (by norm_num))
  let regsK : V → Fin RUni → V := fun k =>
    setSimCfg (slotSet s2 rSteps (unaryWord (steps - k))) (π₁ (execOracle OVal hO param e xIn k))
  have hRegs0 : regsK 0 = slotSet s3 rQH (push2Sym (s3 rQH) ((0 : Nat) : V)) := by
    have hEx0 : π₁ (execOracle OVal hO param e xIn 0) = initOracle xIn := by
      simp [execOracle, execOracleConstruction]
    have hQH0 : s3 rQH = 0 := by simp [s3, s2, slotSet, hB rQH (by decide)]
    funext j; dsimp only [regsK]; rw [hEx0, Arithmetic.sub_zero, hQH0, Nat.cast_zero]
    rcases j with ⟨i, hi⟩; dsimp only [RUni] at hi
    match i with
    | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 =>
      simp [s3, s2, setSimCfg, initOracle, PNP.ArithmeticEvaluator.init,
        PNP.ArithmeticExecution.state, pack, program, coefficient, exponent, pi₁_zero, pi₂_zero,
        slotSet, enc2Head, enc2Tape_zero, hSt,
        hB rQSim (by decide), hB rWL (by decide), hB rQL (by decide), hB rQR (by decide)]
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 16 | 17 | 18 | 19 | 20
    | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 => simp [s3, setSimCfg, slotSet]
    | _ + 30 => omega
  rw [← hRegs0] at hPushQH
  let Cstep : V := wSimUnit Z + wSimStepB Z
  let BKS : V → V := fun k => k * Cstep
  let StepDef : ArithmeticSemisentence 3 :=
    ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹
      (pi₁Def.val/[#14, #17] ⋏ pi₂Def.val/[#13, #17] ⋏
       pi₁Def.val/[#12, #13] ⋏ pi₂Def.val/[#11, #13] ⋏
       pi₁Def.val/[#10, #11] ⋏ pi₂Def.val/[#9, #11] ⋏
       pi₁Def.val/[#8, #9] ⋏ pi₂Def.val/[#7, #9] ⋏
       pi₁Def.val/[#6, #7] ⋏ pi₂Def.val/[#5, #7] ⋏
       subDef.val/[#4, #10, #16] ⋏ unaryWordDef.val/[#3, #4] ⋏
       (vecSetDef RUni rSteps).val/[#2, #14, #3] ⋏
       (execOracleBlueprint OValDef).resultDef.val/[#1, #16, #12, #8, #6] ⋏
       pi₁Def.val/[#0, #1] ⋏
       (∃¹ ∃¹ (setSimCfgExactDef.val/[#1, #4, #2] ⋏ “#0 = #18 * #7” ⋏ pairDef.val/[#17, #1, #0])))
  have hStepDef : ∀ k out : V,
      StepDef.Evalb ![out, k, ⟪packRegs RUni s2, ⟪e, ⟪steps, ⟪xIn, ⟪param, Cstep⟫⟫⟫⟫⟫] ↔
        out = ⟪packRegs RUni (regsK k), BKS k⟫ := fun k out => by
    have hEx : ∀ r : V, (execOracleBlueprint OValDef).resultDef.val.Evalb ![r, k, e, xIn, param] ↔
        r = execOracle OVal hO param e xIn k := fun r => by
      simp [execOracle, Matrix.fun_eq_vec_three,
        (execOracleConstruction OVal OValDef hO).result_defined_iff]
    ul_evalb_simp [StepDef, regsK, BKS, vecSetDef_eval, setSimCfgExactDef_eval, unpackRegs_packRegs, hEx]
  have hTotK : ∀ k ≤ steps, totLen (regsK k) ≤ Z := fun k hk => by
    have hv := execOracle_valid hO param e hxW k
    have hBase : totLen (slotSet s2 rSteps (unaryWord (steps - k))) ≤ totLen regs + e := by
      have h1 : totLen (slotSet s2 rSteps (unaryWord (steps - k))) ≤ totLen s2 := by
        refine totLen_slotSet_le_of_le ?_
        simp only [s2, slotSet, show rSteps ≠ rELen by decide, ↓reduceIte, hSt, lh_unaryWord]
        exact le_self_add.trans (le_of_eq (sub_add_self_of_le hk))
      exact h1.trans hT2
    have hTot := (totLen_setSimCfg_le hv).trans (add_le_add_left (add_le_add (add_le_add_left hBase _)
      (Arithmetic.mul_le_mul_left (add_le_add_right hk _))) 4)
    calc totLen (regsK k) ≤ totLen regs + e + e + 2 * (lh xIn + steps) + 4 := hTot
      _ = totLen regs + 2 * e + 2 * steps + 2 * lh xIn + 4 := by rw [mul_add, two_mul e]; ac_rfl
      _ ≤ totLen regs + 3 * e + 3 * steps + 2 * lh xIn + 10 :=
          add_le_add (add_le_add_left (add_le_add (add_le_add_right
            (Arithmetic.mul_le_mul_right (by norm_num)) _) (Arithmetic.mul_le_mul_right (by norm_num))) _) (by norm_num)
      _ ≤ Z := hTotZ
  have hBlank16K : ∀ k : V, ∀ j : Fin RUni, 16 ≤ j.val → regsK k j = 0 := fun k j hj => by
    have hne : j ≠ rSteps ∧ j ≠ rELen ∧ j ≠ rQSim ∧ j ≠ rWL ∧ j ≠ rWH ∧ j ≠ rWR ∧
        j ≠ rQL ∧ j ≠ rQH ∧ j ≠ rQR := by
      rcases j with ⟨i, hi⟩; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        (intro h; cases h; norm_num at hj)
    simp [regsK, s2, setSimCfg, slotSet, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1,
      hne.2.2.2.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2,
      hB j (by omega)]
  have hLoopStep : ∀ k < steps, ∃ w' bit dB : V, AllWords (regsK k) ∧ Word w' ∧ (bit = 0 ∨ bit = 1) ∧
      regsK k rSteps = w' ⁀' bit ∧ BKS k + (10 * totLen (regsK k) + 10 * (RUni : V) + 6 + dB) ≤ BKS (k + 1) ∧
      WRunV hO (if bit = 0 then wSimStep else wSimStep) param (slotSet (regsK k) rSteps w') (regsK (k + 1)) 0 dB := by
    intro k hk
    have hv := execOracle_valid hO param e hxW k
    have hWk : AllWords (regsK k) := allWords_setSimCfg (allWords_slotSet hW2 (unaryWord_word _)) _
    have hTk : totLen (regsK k) ≤ Z := hTotK k (le_of_lt hk)
    have hSub : steps - k = (steps - (k + 1)) + 1 := by
      have h1 := sub_add_self_of_le (lt_iff_succ_le.mp hk)
      have h2 := sub_add_self_of_le (le_of_lt hk)
      refine (add_left_inj k).mp ?_
      rw [h2]; symm
      calc (steps - (k + 1)) + 1 + k = (steps - (k + 1)) + (k + 1) := by ac_rfl
        _ = steps := h1
    let stPop := slotSet (regsK k) rSteps (unaryWord (steps - (k + 1)))
    have hWPop : AllWords stPop := allWords_slotSet hWk (unaryWord_word _)
    have hTPop : totLen stPop ≤ Z := (totLen_slotSet_le_of_le (by
      simp only [regsK, setSimCfg, slotSet, show rSteps ≠ rQR by decide, show rSteps ≠ rQH by decide,
        show rSteps ≠ rQL by decide, show rSteps ≠ rWR by decide, show rSteps ≠ rWH by decide,
        show rSteps ≠ rWL by decide, show rSteps ≠ rQSim by decide, ↓reduceIte, lh_unaryWord, hSub]
      exact le_self_add)).trans hTk
    have hCfgPop : stPop = setSimCfg stPop (π₁ (execOracle OVal hO param e xIn k)) := by
      funext j; rcases j with ⟨i, hi⟩; dsimp only [RUni] at hi
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
      | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 =>
        simp [stPop, regsK, setSimCfg, slotSet]
      | _ + 30 => omega
    have hSim1 := wSimStep_runV hO param stPop e (π₁ (execOracle OVal hO param e xIn k)) (lh xIn + k) Z
      hWPop hv (by simp [stPop, regsK, s2, setSimCfg, slotSet, he])
      (by simp [stPop, regsK, s2, setSimCfg, slotSet]) hCfgPop
      (fun j hj => by
        have hne : j ≠ rSteps := fun h => by subst h; norm_num at hj
        simp [stPop, slotSet, hne, hBlank16K k j hj])
      hTPop heZ (by
        calc lh xIn + k ≤ lh xIn + steps := add_le_add_right (le_of_lt hk) _
          _ ≤ 2 * lh xIn + 3 * steps := add_le_add (by rw [two_mul]; exact le_self_add)
              (by rw [show (3 : V) = 1 + 2 by norm_num, add_mul, one_mul]; exact le_self_add)
          _ ≤ Z := by
              have h1 : 3 * steps + 2 * lh xIn ≤ (totLen regs + 3 * e) + (3 * steps + 2 * lh xIn) := le_add_self
              have h2 : (totLen regs + 3 * e) + (3 * steps + 2 * lh xIn) =
                  totLen regs + 3 * e + 3 * steps + 2 * lh xIn := by ac_rfl
              rw [add_comm (2 * lh xIn)]; exact ((h1.trans (le_of_eq h2)).trans le_self_add).trans hTotZ)
    have hNextCfg : stepCfgByAnswer e (π₁ (execOracle OVal hO param e xIn k))
        (OVal param (cfgQueryWord (π₁ (execOracle OVal hO param e xIn k)))) =
        π₁ (execOracle OVal hO param e xIn (k + 1)) := by
      have h1 := (execOracleConstruction OVal OValDef hO).result_succ ![e, xIn, param] k
      change _ = π₁ ((execOracleConstruction OVal OValDef hO).result ![e, xIn, param] (k + 1))
      rw [h1]; change _ = π₁ (stepOracleVal OVal param e (execOracle OVal hO param e xIn k))
      unfold stepOracleVal; dsimp only; split_ifs <;> simp
    have hEqNext : setSimCfg stPop (π₁ (execOracle OVal hO param e xIn (k + 1))) = regsK (k + 1) := by
      funext j; rcases j with ⟨i, hi⟩; dsimp only [RUni] at hi
      match i with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15
      | 16 | 17 | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 =>
        simp [stPop, regsK, setSimCfg, slotSet]
      | _ + 30 => omega
    rw [hNextCfg, hEqNext] at hSim1
    refine ⟨unaryWord (steps - (k + 1)), 1, wSimStepB Z, hWk, unaryWord_word _, Or.inr rfl,
      by simp [regsK, setSimCfg, slotSet, hSub, unaryWord_succ], ?_, by simpa [h10, stPop] using hSim1⟩
    dsimp only [BKS, Cstep]; rw [add_mul k 1, one_mul]; apply add_le_add_right
    exact add_le_add_left (wStep_le_wSimUnit (hTk.trans (z_le_500Z Z))) _
  have hWEnd : AllWords (regsK steps) := allWords_setSimCfg (allWords_slotSet hW2 (unaryWord_word _)) _
  have hTEnd : totLen (regsK steps) ≤ Z := hTotK steps (le_refl _)
  have hLoopEnd : WRunV hO (.whilePop rSteps wSimStep wSimStep) param (regsK steps) (regsK steps) 0 (wSimUnit Z) :=
    (WRunV.whilePop_empty hO rSteps wSimStep wSimStep param (regsK steps) hWEnd
      (by simp [regsK, setSimCfg, slotSet, Arithmetic.sub_self])).weaken
      (wStep_le_wSimUnit (hTEnd.trans (z_le_500Z Z)))
  have hLoop := WRunV.whilePop_ind StepDef
    ⟪packRegs RUni s2, ⟪e, ⟪steps, ⟪xIn, ⟪param, Cstep⟫⟫⟫⟫⟫ regsK BKS hStepDef hLoopStep hLoopEnd
  have hvEnd := execOracle_valid hO param e hxW steps
  have hObs := wObserve_runV hO param (regsK steps) e (π₁ (execOracle OVal hO param e xIn steps)) Z hWEnd
    (by simp [regsK, s2, setSimCfg, slotSet, he]) (by simp [regsK, setSimCfg, slotSet])
    (by simp [regsK, setSimCfg, slotSet]) (by simp [regsK, setSimCfg, slotSet])
    hvEnd.2.2.1 hvEnd.2.2.2.2.2.1 (hBlank16K steps) hTEnd heZ (hvEnd.1.trans heZ)
  have hFinalEq : slotSet (regsK steps) rObs (unaryWord (observeOracle e (π₁ (execOracle OVal hO param e xIn steps)))) =
      slotSet (setSimCfg (slotSet (slotSet regs rELen (unaryWord (len e))) rSteps 0)
        (π₁ (execOracle OVal hO param e xIn steps))) rObs
        (unaryWord (observeOracle e (π₁ (execOracle OVal hO param e xIn steps)))) := by
    simp only [regsK, s2, Arithmetic.sub_self, unaryWord_zero]
  rw [hFinalEq] at hObs
  refine (WRunV.seq_cont hC1' (WRunV.seq_cont hLenRun (WRunV.seq_cont hInitW
    (WRunV.seq_cont hPushQH (WRunV.seq_cont hLoop hObs))))).weaken ?_
  have hPre : (Z + 2) * (5 * wSimUnit Z) + ((Z + 2) * (5 * wSimUnit Z) +
      ((10 * Z + 20) * wSimUnit Z + (2 * wSimUnit Z + (wSimUnit Z + (40 * Z + 250) * wSimUnit Z)))) ≤
      wSimStepB Z := by
    dsimp only [wSimStepB]
    have hEq : (Z + 2) * (5 * wSimUnit Z) + ((Z + 2) * (5 * wSimUnit Z) +
        ((10 * Z + 20) * wSimUnit Z + (2 * wSimUnit Z + (wSimUnit Z + (40 * Z + 250) * wSimUnit Z)))) =
        (60 * Z + 293) * wSimUnit Z := by
      rw [show wSimUnit Z + (40 * Z + 250) * wSimUnit Z = (1 + (40 * Z + 250)) * wSimUnit Z by
        rw [add_mul 1, one_mul], ← mul_assoc (Z + 2) 5, ← add_mul, ← add_mul, ← add_mul, ← add_mul]
      congr 1; rw [add_mul Z 2, mul_comm Z 5, show (2 : V) * 5 = 10 by norm_num]
      calc 5 * Z + 10 + (5 * Z + 10 + (10 * Z + 20 + (2 + (1 + (40 * Z + 250)))))
          = (5 + 5 + 10 + 40) * Z + (10 + 10 + 20 + 2 + 1 + 250) := by simp only [add_mul]; ac_rfl
        _ = 60 * Z + 293 := by norm_num
    rw [hEq]; refine Arithmetic.mul_le_mul_right ?_
    calc 60 * Z + 293 ≤ 6 * (10 * Z + 100) := by
          rw [mul_add, ← mul_assoc]; norm_num
      _ ≤ (10 * Z + 100) * (10 * Z + 100) := Arithmetic.mul_le_mul_right (le_trans (by norm_num) le_add_self)
  have hStepsB : BKS steps ≤ (steps + 1) * wSimStepB Z + steps * wSimUnit Z := by
    dsimp only [BKS, Cstep]; rw [mul_add, add_mul, one_mul]
    exact (le_of_eq (by ac_rfl)).trans (add_le_add_left le_self_add _)
  have hStUnit : steps * wSimUnit Z ≤ wSimStepB Z := by
    dsimp only [wSimStepB]; refine Arithmetic.mul_le_mul_right ?_
    calc steps ≤ 10 * Z + 100 := (hStZ.trans (by rw [show (10 : V) = 1 + 9 by norm_num, add_mul, one_mul]; exact le_self_add)).trans le_self_add
      _ = 1 * (10 * Z + 100) := (one_mul _).symm
      _ ≤ (10 * Z + 100) * (10 * Z + 100) := Arithmetic.mul_le_mul_right (le_trans (by norm_num) le_add_self)
  calc (Z + 2) * (5 * wSimUnit Z) + ((Z + 2) * (5 * wSimUnit Z) +
        ((10 * Z + 20) * wSimUnit Z + (2 * wSimUnit Z + ((BKS steps + wSimUnit Z) + (40 * Z + 250) * wSimUnit Z))))
      = BKS steps + ((Z + 2) * (5 * wSimUnit Z) + ((Z + 2) * (5 * wSimUnit Z) +
        ((10 * Z + 20) * wSimUnit Z + (2 * wSimUnit Z + (wSimUnit Z + (40 * Z + 250) * wSimUnit Z))))) := by ac_rfl
    _ ≤ ((steps + 1) * wSimStepB Z + steps * wSimUnit Z) + wSimStepB Z := add_le_add hStepsB hPre
    _ ≤ ((steps + 1) * wSimStepB Z + wSimStepB Z) + wSimStepB Z := add_le_add_left (add_le_add_right hStUnit _) _
    _ = (steps + 3) * wSimStepB Z := by rw [show (3 : V) = 1 + 1 + 1 by norm_num]; simp only [add_mul, one_mul]; ac_rfl
    _ ≤ (steps + 4) * wSimStepB Z := Arithmetic.mul_le_mul_right (add_le_add_right (by norm_num) _)

end Section2SimProofs
end PNP.PhysicalTMUniversalSim
