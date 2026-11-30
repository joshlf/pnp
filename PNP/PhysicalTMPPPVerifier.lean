/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PhysicalTMTwoBitTape

/-!
# Physical Two-Tape `PPP^O` Verifier, Clocking, and Pigeonhole Totality in `Peano`

This module constructs and verifies the concrete physical two-tape `OracleTapeMachine` `PPP^O`
collision verifier used for the arithmetized bit-length `PPP^O` separation in `Peano` arithmetic:

- **Physical Two-Tape `PPP^O` Verifier (`vProgTMPPP`, `vCodeTMPPP`):**
  Compiled from a 10-register `WordVM` program (`RPP = 10`) that parses `1^N 0 ++ x ++ u ++ v`,
  checks `|u| = |v| = N + 1`, checks `u ≠ v`, and queries the oracle at `1^i 0 ++ u` and
  `1^i 0 ++ v` for every `i < N`.
- **Unconditional `Peano` Clocking & Totality (`pa_vCodeTMPPP_clocked`, `pa_vCodeTMPPP_total`):**
  Always halts in `≤ cVTMPPP * (|z| + 2)^3` physical transitions on every normalized word `z`
  (`vCodeTMPPP_execV`, `pa_vCodeTMPPP_clocked`), and admits a `(2 * |x| + 2)`-bit collision witness
  for every `𝚺ᴬ₁`-defined functional oracle `OValDef` via first-order Pigeonhole
  (`tm_ppp_pigeonhole`, `pa_vCodeTMPPP_total`).
- **Linear-Step Baseline `PPP^O` Solver & Fallback Block (`baseTMPPPSolverCode`, `canonTMPPPWitness`):**
  Constructs a 12-state physical two-tape machine that outputs the canonical witness `0^{2|x|+1} 1`
  in `8 * |x| + 6 ≤ 10 * (|x| + 2)` transitions (`baseTMPPPSolverCode_execV`), together with the
  generic shifted fallback scan/emit execution lemmas (`fallback_scan_execV`, `fallback_emit_execV`)
  reused by the linear-step tape-patching family.

**Scope boundary:** All theorems are verified inside Lean 4 using only the standard axioms
`[propext, Quot.sound, Classical.choice]`, operating strictly on physical two-tape
`OracleTapeMachine` semantics.
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PhysicalTMPPPVerifier

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.OracleTapeMachine PNP.HFSWordTable PNP.WordNormalization
open PNP.ArithmeticCoding PNP.ArithmeticMachine PNP.ArithmeticInput
open PNP.ArithmeticEvaluator PNP.ArithmeticPowerLaws PNP.ArithmeticOracleCore
open PNP.ArithmeticCircuitClosure hiding revWord
open PNP.ArithmeticOracleSchedule
open PNP.BitLengthTFNPBridge PNP.PhysicalTMPrimitives PNP.PhysicalTMWordVM PNP.PhysicalTMWordLib
open PNP.PhysicalTMTwoBitTape
open PNP.ArithmeticRegisterExecution (pair_natCast)
open PNP.TFNPUniversalQ4 (pa_ind_param pigeonhole_pa)

local notation "Seq" => FFL.FirstOrder.Arithmetic.Seq
local notation "wlen" => WordNormalization.length

local macro "ptm_fast_pa" v:term : tactic => `(tactic| (
  have : ($v)↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := PNP.TFNPUniversalQ4.FastORing.instISigma1OfPeano;
  have : ($v)↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := PNP.TFNPUniversalQ4.FastORing.instPAminusOfPeano;
  have : CharZero $v := PNP.TFNPUniversalQ4.FastORingSimp.instCharZeroORing))

private theorem ptm_fin_succ_3 {n : Nat} : (Fin.succ (3 : Fin (n + 4))) = 4 := rfl
private theorem ptm_fin_succ_4 {n : Nat} : (Fin.succ (4 : Fin (n + 5))) = 5 := rfl
private theorem ptm_fin_succ_5 {n : Nat} : (Fin.succ (5 : Fin (n + 6))) = 6 := rfl
private theorem ptm_fin_succ_6 {n : Nat} : (Fin.succ (6 : Fin (n + 7))) = 7 := rfl
private theorem ptm_fin_succ_7 {n : Nat} : (Fin.succ (7 : Fin (n + 8))) = 8 := rfl
private theorem ptm_fin_succ_8 {n : Nat} : (Fin.succ (8 : Fin (n + 9))) = 9 := rfl
private theorem ptm_fin_succ_9 {n : Nat} : (Fin.succ (9 : Fin (n + 10))) = 10 := rfl
private theorem ptm_fin_succ_10 {n : Nat} : (Fin.succ (10 : Fin (n + 11))) = 11 := rfl
private theorem ptm_fin_succ_11 {n : Nat} : (Fin.succ (11 : Fin (n + 12))) = 12 := rfl
private theorem ptm_fin_succ_12 {n : Nat} : (Fin.succ (12 : Fin (n + 13))) = 13 := rfl
private theorem ptm_fin_succ_13 {n : Nat} : (Fin.succ (13 : Fin (n + 14))) = 14 := rfl
private theorem ptm_fin_succ_14 {n : Nat} : (Fin.succ (14 : Fin (n + 15))) = 15 := rfl
private theorem ptm_fin_succ_15 {n : Nat} : (Fin.succ (15 : Fin (n + 16))) = 16 := rfl
private theorem ptm_fin_succ_16 {n : Nat} : (Fin.succ (16 : Fin (n + 17))) = 17 := rfl
private theorem ptm_fin_succ_17 {n : Nat} : (Fin.succ (17 : Fin (n + 18))) = 18 := rfl
private theorem ptm_fin_succ_18 {n : Nat} : (Fin.succ (18 : Fin (n + 19))) = 19 := rfl
private theorem ptm_fin_succ_19 {n : Nat} : (Fin.succ (19 : Fin (n + 20))) = 20 := rfl
private theorem ptm_cons_app_10 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 10) → α) :
    Matrix.vecCons a v 10 = v 9 := rfl
private theorem ptm_cons_app_11 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 11) → α) :
    Matrix.vecCons a v 11 = v 10 := rfl
private theorem ptm_cons_app_12 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 12) → α) :
    Matrix.vecCons a v 12 = v 11 := rfl
private theorem ptm_cons_app_13 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 13) → α) :
    Matrix.vecCons a v 13 = v 12 := rfl
private theorem ptm_cons_app_14 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 14) → α) :
    Matrix.vecCons a v 14 = v 13 := rfl
private theorem ptm_cons_app_15 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 15) → α) :
    Matrix.vecCons a v 15 = v 14 := rfl
private theorem ptm_cons_app_16 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 16) → α) :
    Matrix.vecCons a v 16 = v 15 := rfl
private theorem ptm_cons_app_17 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 17) → α) :
    Matrix.vecCons a v 17 = v 16 := rfl
private theorem ptm_cons_app_18 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 18) → α) :
    Matrix.vecCons a v 18 = v 17 := rfl
private theorem ptm_cons_app_19 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 19) → α) :
    Matrix.vecCons a v 19 = v 18 := rfl
private theorem ptm_cons_app_20 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 20) → α) :
    Matrix.vecCons a v 20 = v 19 := rfl
private theorem ptm_op_num_val {α : Type*} [ORingStructure α] (n : Nat) (v : Fin 0 → α) :
    (Semiterm.Operator.numeral ℒₒᵣ n).val v = ORingStructure.numeral n := by
  rw [show v = ![] from funext fun i => Fin.elim0 i]; simp
private theorem ptm_op_add_val {α : Type*} [ORingStructure α] (v : Fin 2 → α) :
    (Semiterm.Operator.Add.add (L := ℒₒᵣ)).val v = v 0 + v 1 := by
  rw [Matrix.fun_eq_vec_two v]; simp
private theorem ptm_op_mul_val {α : Type*} [ORingStructure α] (v : Fin 2 → α) :
    (Semiterm.Operator.Mul.mul (L := ℒₒᵣ)).val v = v 0 * v 1 := by
  rw [Matrix.fun_eq_vec_two v]; simp
private theorem ptm_comp₅ {α β : Type*} (g : α → β) (a b c d e : α) :
    g ∘ ![a, b, c, d, e] = ![g a, g b, g c, g d, g e] :=
  funext fun ⟨i, hi⟩ => match i with
    | 0 | 1 | 2 | 3 | 4 => rfl
    | _ + 5 => absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 5 _))

local syntax "ptm_evalb_simp" " [" Lean.Parser.Tactic.simpLemma,* "]"
  (Lean.Parser.Tactic.location)? : tactic
local macro_rules
  | `(tactic| ptm_evalb_simp [$ts,*] $[$loc]?) => `(tactic| simp only [
      $ts,*, Semiformula.Evalb, Function.comp_apply, Nat.succ_eq_add_one, Nat.reduceAdd,
      Fin.isValue, Fin.Fin1.eq_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Fin.succ_two_eq_three, ptm_fin_succ_3, ptm_fin_succ_4, ptm_fin_succ_5, ptm_fin_succ_6,
      ptm_fin_succ_7, ptm_fin_succ_8, ptm_fin_succ_9, ptm_fin_succ_10, ptm_fin_succ_11,
      ptm_fin_succ_12, ptm_fin_succ_13, ptm_fin_succ_14, ptm_fin_succ_15, ptm_fin_succ_16,
      ptm_fin_succ_17, ptm_fin_succ_18, ptm_fin_succ_19,
      Bounding.HierarchySymbol.Semiformula.val_mkSigma,
      Bounding.HierarchySymbol.Semiformula.val_mkPi,
      Bounding.HierarchySymbol.Semiformula.val_sigma,
      Bounding.HierarchySymbol.Defined.iff,
      Semiformula.eval_ex, Semiformula.eval_all, Semiformula.eval_ballLT,
      Semiformula.eval_bexsLT, Semiformula.eval_ballLE, Semiformula.eval_bexsLE,
      eval_bexsLTSucc', eval_ballLTSucc',
      Semiformula.eval_substs, Semiformula.eval_operator, Semiformula.eval_rel, Semiformula.eval_nrel,
      Rewriting.subst1_bvar0_eq,
      LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_or,
      LogicalConnective.HomClass.map_neg, LogicalConnective.HomClass.map_imply,
      LogicalConnective.HomClass.map_iff,
      LogicalConnective.Prop.and_eq, LogicalConnective.Prop.or_eq,
      LogicalConnective.Prop.neg_eq, LogicalConnective.Prop.arrow_eq,
      LogicalConnective.Prop.iff_eq,
      Semiterm.val_bvar, Semiterm.val_operator, ptm_op_num_val, ptm_op_add_val, ptm_op_mul_val,
      Matrix.comp₀, Matrix.comp₁, Matrix.comp₂, Matrix.comp₃, Matrix.comp₄, ptm_comp₅,
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_app_two,
      Matrix.cons_app_three, Matrix.cons_app_four, Matrix.cons_app_five, Matrix.cons_app_six,
      Matrix.cons_app_seven, Matrix.cons_app_eight, Language.TermRec.Construction.cons_app_9,
      ptm_cons_app_10, ptm_cons_app_11, ptm_cons_app_12, ptm_cons_app_13, ptm_cons_app_14,
      ptm_cons_app_15, ptm_cons_app_16, ptm_cons_app_17, ptm_cons_app_18, ptm_cons_app_19,
      ptm_cons_app_20,
      Tarski.Structure.Mul.mul, Tarski.Structure.LE.le,
      Tarski.Structure.eq_iff_eq, Tarski.Structure.lt_iff_lt,
      ORingStructure.zero_eq_zero, ORingStructure.one_eq_one, numeral_two_eq_two,
      numeral_three_eq_three, numeral_eq_natCast, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one,
      pi₁_pair, pi₂_pair, ↓existsAndEq, exists_and_left, exists_eq_left, exists_eq_right,
      exists_eq_right_right, exists_eq_left', exists_eq_right', forall_eq, forall_eq',
      true_and, and_true, ne_eq] $[$loc]?)

/-! ### Part 4B: Physical Two-Tape `PPP^O` Verifier `vProgTMPPP` & `vCodeTMPPP` -/

/-- Register count (`10`) of the physical two-tape `PPP^O` collision verifier `vProgTMPPP`. -/
abbrev RPP : Nat := 10
/-- Input / extracted `x` register (`0`). -/
abbrev rpIn : Fin RPP := ⟨0, by decide⟩
/-- Reversed input stream register (`1`). -/
abbrev rpRev : Fin RPP := ⟨1, by decide⟩
/-- Parsed unary instance length `1^N` register (`2`). -/
abbrev rpN : Fin RPP := ⟨2, by decide⟩
/-- First candidate preimage `u` (`N + 1` bits, register `3`). -/
abbrev rpU : Fin RPP := ⟨3, by decide⟩
/-- Second candidate preimage `v` (`N + 1` bits, register `4`). -/
abbrev rpV : Fin RPP := ⟨4, by decide⟩
/-- Oracle query bit-index counter `1^i` register (`5`). -/
abbrev rpI : Fin RPP := ⟨5, by decide⟩
/-- Oracle query buffer `1^i 0 ++ arg` register (`6`). -/
abbrev rpQ : Fin RPP := ⟨6, by decide⟩
/-- Scratch / countdown register `1` (index `7`). -/
abbrev rpT1 : Fin RPP := ⟨7, by decide⟩
/-- Scratch register `2` (index `8`). -/
abbrev rpT2 : Fin RPP := ⟨8, by decide⟩
/-- Loop-control / inequality-flag register (`9`). -/
abbrev rpLoop : Fin RPP := ⟨9, by decide⟩

/-- Parse leading `1^N 0` from `rpRev`, storing `1^N` in `rpN` and rejecting if no `0` occurs. -/
def wPPParseN : WProg RPP :=
  .seq (.push rpLoop true)
    (.whilePop rpLoop .nop
      (.popBranch rpRev .haltReject .nop (.seq (.push rpN true) (.push rpLoop true))))

/-- Pop `lh (regs cntReg)` bits from `rpRev` into `dstReg`, rejecting if `rpRev` runs out. -/
def wPPTakeBits (cntReg dstReg : Fin RPP) : WProg RPP :=
  .whilePop cntReg .nop
    (.popBranch rpRev .haltReject (.push dstReg false) (.push dstReg true))

/-- Check `regs rpU ≠ regs rpV` (assuming equal lengths), leaving `rpT1 = rpT2 = rpQ = rpLoop = 0`. -/
def wPPCheckNeq : WProg RPP :=
  .seq (wCopy rpU rpT1 rpQ) <|
  .seq (wCopy rpV rpT2 rpQ) <|
  .seq (.whilePop rpT1
      (.popBranch rpT2 .haltReject .nop (.seq (wClear rpT1) (.seq (wClear rpT2) (.push rpLoop true))))
      (.popBranch rpT2 .haltReject (.seq (wClear rpT1) (.seq (wClear rpT2) (.push rpLoop true))) .nop)) <|
    .popBranch rpLoop .haltReject .nop .nop

/-- Build `concatWord (unaryWord i ⁀' 0) arg` in blank `rpQ` using blank scratch `rpT2`. -/
def wPPQueryOne (argReg : Fin RPP) : WProg RPP :=
  .seq (wCopy rpI rpQ rpT2) <| .seq (.push rpQ false) (wAppendCopy argReg rpQ rpT2)

/-- Verify `OVal 0 (1^i 0 ++ u) = 1 ↔ OVal 0 (1^i 0 ++ v) = 1` for all `i < N`. -/
def wPPQueryLoop : WProg RPP :=
  .seq (wCopy rpN rpT1 rpT2) <|
  .whilePop rpT1 .nop
    (.seq (wPPQueryOne rpU) <|
     .seq (.queryBranch rpQ
        (.seq (wClear rpQ) (.seq (wPPQueryOne rpV) (.seq (.queryBranch rpQ .nop .haltReject) (wClear rpQ))))
        (.seq (wClear rpQ) (.seq (wPPQueryOne rpV) (.seq (.queryBranch rpQ .haltReject .nop) (wClear rpQ)))))
      (.push rpI true))

/-- Complete physical two-tape `PPP^O` collision verifier on `WordVM 10`. -/
def vProgTMPPP : WProg RPP :=
  .seq (wRevMove rpIn rpRev) <|
  .seq wPPParseN <|
  .seq (wCopy rpN rpT1 rpT2) <|
  .seq (wPPTakeBits rpT1 rpIn) <|
  .seq (wCopy rpN rpT1 rpT2) <|
  .seq (.push rpT1 true) <|
  .seq (wPPTakeBits rpT1 rpU) <|
  .seq (wCopy rpN rpT1 rpT2) <|
  .seq (.push rpT1 true) <|
  .seq (wPPTakeBits rpT1 rpV) <|
  .seq (.popBranch rpRev .nop .haltReject .haltReject) <|
  .seq wPPCheckNeq <|
  .seq wPPQueryLoop .haltAccept

/-- Compiled `OracleTapeMachine` program code for the physical `PPP^O` verifier `vProgTMPPP`. -/
def vCodeTMPPP : Nat := compileWProgCode vProgTMPPP

/-- Polynomial clock coefficient for `vCodeTMPPP` (`cV = 100000`, `kV = 3`). -/
def cVTMPPP : Nat := 100000

/-- Polynomial clock exponent for `vCodeTMPPP` (`kV = 3`). -/
def kVTMPPP : Nat := 3

section PhysicalTMPPPVerifier
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]

private theorem wRunV_whilePop_step_halt {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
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

private theorem slotSet_same {R : Nat} {f : Fin R → V} (r : Fin R) (a b : V) :
    slotSet (slotSet f r a) r b = slotSet f r b := by
  funext j; by_cases h : j = r <;> simp [slotSet, h]

private theorem slotSet_eq_self {R : Nat} {f : Fin R → V} {r : Fin R} {v : V} (h : f r = v) :
    slotSet f r v = f := by
  funext j; by_cases hj : j = r <;> simp [slotSet, hj, h]

private theorem slotSet_comm {R : Nat} {f : Fin R → V} {r1 r2 : Fin R} (hne : r1 ≠ r2) (a b : V) :
    slotSet (slotSet f r1 a) r2 b = slotSet (slotSet f r2 b) r1 a := by
  funext j; by_cases h1 : j = r2
  · subst h1; simp [slotSet, hne.symm]
  · by_cases h2 : j = r1 <;> simp [slotSet, h1, h2, hne]

private theorem slotSum_ite_eq {R : Nat} (regs : Fin R → V) (r : Fin R) (w : V)
    (h : ∀ j : Fin R, regs j = if j = r then w else 0) :
    ∀ m i : Nat, i + m = R → slotSum R regs i m = if i ≤ r.val ∧ r.val < i + m then lh w else 0 := by
  intro m; induction m with
  | zero => intro i _; simp [slotSum]
  | succ m ih =>
    intro i hm; have hi : i < R := by omega
    simp only [slotSum, hi, ↓reduceDIte, ih (i + 1) (by omega), h ⟨i, hi⟩]
    by_cases hEq : i = r.val
    · subst hEq; simp
    · have hne : (⟨i, hi⟩ : Fin R) ≠ r := fun hh => hEq (congrArg Fin.val hh)
      have hiff : (i ≤ r.val ∧ r.val < i + (m + 1)) ↔ (i + 1 ≤ r.val ∧ r.val < i + 1 + m) := by omega
      simp [hne, hEq, hiff]

private theorem totLen_ite_single {R : Nat} (regs : Fin R → V) (r : Fin R) (w : V)
    (h : ∀ j : Fin R, regs j = if j = r then w else 0) : totLen regs = lh w := by
  simpa [totLen, r.isLt] using slotSum_ite_eq regs r w h R 0 (Nat.zero_add R)

private theorem totLen_zeroRegs {R : Nat} (regs : Fin R → V) (h : ∀ j : Fin R, regs j = 0) :
    totLen regs = 0 := by
  have h1 : ∀ m i : Nat, i + m = R → slotSum R regs i m = 0 := by
    intro m; induction m with
    | zero => intro i _; simp [slotSum]
    | succ m ih =>
      intro i hm; have hi : i < R := by omega
      simp [slotSum, hi, ih (i + 1) (by omega), h ⟨i, hi⟩]
  simpa [totLen] using h1 R 0 (Nat.zero_add R)

private theorem sub_add_one_pred {a b : V} (h : b < a) : a - b = (a - (b + 1)) + 1 := by
  ptm_fast_pa V
  have h1 : (a - b) + b = a := sub_add_self_of_le (le_of_lt h)
  have h2 : ((a - (b + 1)) + 1) + b = a := by
    calc ((a - (b + 1)) + 1) + b = (a - (b + 1)) + (b + 1) := by ac_rfl
      _ = a := sub_add_self_of_le (lt_iff_succ_le.mp h)
  exact (add_left_inj b).mp (h1.trans h2.symm)

private theorem sub_lt_self_of_pos {a b : V} (hb : 0 < b) (h : b ≤ a) : a - b < a := by
  ptm_fast_pa V
  calc a - b < (a - b) + b := lt_add_of_pos_right _ hb
    _ = a := sub_add_self_of_le h

private theorem bit_eq_one_of_ne_zero {b : V} (hb : b < 2) (hne : b ≠ 0) : b = 1 := by
  ptm_fast_pa V
  rcases zero_or_succ b with h0 | ⟨j, hj⟩
  · exact absurd h0 hne
  · rcases zero_or_succ j with rfl | ⟨j', rfl⟩
    · simpa using hj
    · exfalso; rw [hj] at hb
      exact not_le_of_gt hb (by
        rw [show (2 : V) = 0 + 1 + 1 by norm_num]
        exact add_le_add_left (add_le_add_left (Arithmetic.zero_le j') 1) 1)

private theorem exists_natCast_of_lt (n : Nat) {j : V} (hj : j < (n : V)) :
    ∃ k : Nat, k < n ∧ j = (k : V) := by
  ptm_fast_pa V
  induction n generalizing j with
  | zero => exact absurd hj (not_lt_of_ge (by simp))
  | succ n ih =>
    have hjLe : j ≤ (n : V) := (add_le_add_iff_right 1).mp (lt_iff_succ_le.mp (by simpa [Nat.cast_succ] using hj))
    rcases lt_or_eq_of_le hjLe with hlt | heq
    · obtain ⟨k, hk, rfl⟩ := ih hlt; exact ⟨k, Nat.lt_succ_of_lt hk, rfl⟩
    · exact ⟨n, Nat.lt_succ_self n, heq⟩

private theorem revWord_slice_peel {w k : V} (hw : Word w) (hk : k < lh w) :
    let tail := sliceWord w k (lh w - k)
    let tail' := sliceWord w (k + 1) (lh w - (k + 1))
    Word tail ∧ Word tail' ∧ (znth w k = 0 ∨ znth w k = 1) ∧
    revWord tail = revWord tail' ⁀' znth w k := by
  ptm_fast_pa V
  have hle0 : k + (lh w - k) ≤ lh w := le_of_eq (by rw [add_comm, sub_add_self_of_le (le_of_lt hk)])
  have hk1 : k + 1 ≤ lh w := lt_iff_succ_le.mp hk
  have hle1 : (k + 1) + (lh w - (k + 1)) ≤ lh w := le_of_eq (by rw [add_comm, sub_add_self_of_le hk1])
  have hWt : Word (sliceWord w k (lh w - k)) := sliceWord_word hw hle0
  have hWt' : Word (sliceWord w (k + 1) (lh w - (k + 1))) := sliceWord_word hw hle1
  have hbLt : znth w k < 2 := hw.2 k hk
  have hb01 : znth w k = 0 ∨ znth w k = 1 :=
    (eq_or_ne (znth w k) 0).imp_right fun hne => bit_eq_one_of_ne_zero hbLt hne
  have hsubEq : lh w - k = (lh w - (k + 1)) + 1 := sub_add_one_pred hk
  refine ⟨hWt, hWt', hb01, word_ext (revWord_word hWt) ((revWord_word hWt').append hbLt) ?_ fun i hi => ?_⟩
  · rw [lh_revWord hWt, sliceWord_lh, (revWord_word hWt').1.lh_seqCons, lh_revWord hWt', sliceWord_lh, hsubEq]
  · rw [lh_revWord hWt, sliceWord_lh] at hi
    rw [revWord, znth_revWordIter hWt (le_refl _) (by rwa [sliceWord_lh]), sliceWord_lh]
    rw [hsubEq] at hi
    rcases lt_or_eq_of_le (lt_iff_succ_le.mp hi) with hlt | heq
    · have hi' : i < lh w - (k + 1) := (add_lt_add_iff_right 1).mp (by simpa using hlt)
      rw [znth_append_old (revWord_word hWt').1 (by rwa [lh_revWord hWt', sliceWord_lh]),
        revWord, znth_revWordIter hWt' (le_refl _) (by rwa [sliceWord_lh]), sliceWord_lh]
      have hidx : (lh w - k) - (i + 1) = (lh w - (k + 1) - (i + 1)) + 1 := by
        have h1 : (lh w - (k + 1) - (i + 1)) + (i + 1) = lh w - (k + 1) := sub_add_self_of_le (lt_iff_succ_le.mp hi')
        have h2 : ((lh w - k) - (i + 1)) + (i + 1) = lh w - k :=
          sub_add_self_of_le (by rw [hsubEq]; exact (lt_iff_succ_le.mp hi').trans le_self_add)
        refine (add_left_inj (i + 1)).mp (h2.trans ?_)
        rw [hsubEq]; calc lh w - (k + 1) + 1 = (lh w - (k + 1) - (i + 1) + (i + 1)) + 1 := by rw [h1]
          _ = (lh w - (k + 1) - (i + 1) + 1) + (i + 1) := by ac_rfl
      have hlt2 : lh w - (k + 1) - (i + 1) < lh w - (k + 1) :=
        sub_lt_self_of_pos (add_pos_of_nonneg_of_pos (Arithmetic.zero_le i) Arithmetic.zero_lt_one)
          (lt_iff_succ_le.mp hi')
      rw [hidx, sliceWord_znth _ _ _ _ (by rw [hsubEq]; exact add_lt_add_left hlt2 1),
        sliceWord_znth _ _ _ _ hlt2]
      congr 1; ac_rfl
    · have hiEq : i = lh w - (k + 1) := (add_left_inj 1).mp heq
      have hL : lh (revWord (sliceWord w (k + 1) (lh w - (k + 1)))) = lh w - (k + 1) := by
        rw [lh_revWord hWt', sliceWord_lh]
      have hLast := znth_append_last (a := znth w k) (revWord_word hWt').1
      rw [hL] at hLast
      rw [hiEq, hLast, ← hsubEq, Arithmetic.sub_self,
        sliceWord_znth _ _ _ _
          (by rw [hsubEq]; exact add_pos_of_nonneg_of_pos (Arithmetic.zero_le _) Arithmetic.zero_lt_one),
        add_zero]

private theorem pp_unit_bound {M : V} {regs : Fin RPP → V} (hT : totLen regs ≤ M) :
    10 * totLen regs + 10 * (RPP : V) + 6 ≤ wUnit RPP M :=
  wStep_le_wUnit hT

private theorem pp_query_bound {M : V} {regs : Fin RPP → V} (hT : totLen regs ≤ M) :
    9 * totLen regs + 4 * (RPP : V) + 9 ≤ wUnit RPP M := by
  dsimp only [wUnit]
  exact add_le_add (add_le_add (mul_le_mul_v (by norm_num) hT) (Arithmetic.mul_le_mul_right (by norm_num)))
    (by norm_num)

private theorem wPPTakeBits_runV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {cntReg dstReg : Fin RPP}
    (hcd : cntReg ≠ dstReg) (hcr : cntReg ≠ rpRev) (hdr : dstReg ≠ rpRev)
    (param : V) (regs : Fin RPP → V) (k rem M : V) (hW : AllWords regs) (hRem : Word rem)
    (hCnt : regs cntReg = unaryWord k) (hRev : regs rpRev = revWord rem) (hDst : regs dstReg = 0)
    (hM : totLen regs + k + lh rem ≤ M) :
    (k ≤ lh rem →
      WRunV hO (wPPTakeBits cntReg dstReg) param regs
        (slotSet (slotSet (slotSet regs cntReg 0) rpRev (revWord (sliceWord rem k (lh rem - k))))
          dstReg (sliceWord rem 0 k))
        0 ((k + 1) * (3 * wUnit RPP M))) ∧
    (lh rem < k → ∃ regsEnd,
      WRunV hO (wPPTakeBits cntReg dstReg) param regs regsEnd 2 ((lh rem + 2) * (3 * wUnit RPP M))) := by
  ptm_fast_pa V
  let regsK : V → Fin RPP → V := fun j =>
    slotSet (slotSet (slotSet regs cntReg (unaryWord (k - j))) rpRev
      (revWord (sliceWord rem j (lh rem - j)))) dstReg (sliceWord rem 0 j)
  let BK : V → V := fun j => j * (3 * wUnit RPP M)
  let ParamsDef : ArithmeticSemisentence 5 :=
    “r0 kV remV bU pV. ∃ c1 c2,
      !pi₁Def r0 pV ∧ !pi₂Def c1 pV ∧ !pi₁Def kV c1 ∧ !pi₂Def c2 c1 ∧ !pi₁Def remV c2 ∧ !pi₂Def bU c2”
  let SubUnaryDef : ArithmeticSemisentence 3 :=
    “uK kV j. ∃ dk, !subDef dk kV j ∧ !unaryWordDef.val uK dk”
  let RemDef : ArithmeticSemisentence 4 :=
    “revT slD remV j. ∃ lRem dr slT,
      !lhDef lRem remV ∧ !subDef dr lRem j ∧ !sliceWordDef.val slT remV j dr ∧
      !PhysicalTMWordVM.revWordDef.val revT slT ∧ !sliceWordDef.val slD remV 0 j”
  let SetsDef : ArithmeticSemisentence 5 :=
    “s3 r0 uK revT slD. ∃ s1 s2,
      !(vecSetDef RPP cntReg).val s1 r0 uK ∧ !(vecSetDef RPP rpRev).val s2 s1 revT ∧
      !(vecSetDef RPP dstReg).val s3 s2 slD”
  let StepDef : ArithmeticSemisentence 3 :=
    “out j pV. ∃ r0 kV remV bU uK revT slD s3,
      !ParamsDef r0 kV remV bU pV ∧ !SubUnaryDef uK kV j ∧ !RemDef revT slD remV j ∧
      !SetsDef s3 r0 uK revT slD ∧ !pairDef out s3 (j * bU)”
  have hParams : ∀ r0 kV remV bU : V,
      ParamsDef.Evalb ![r0, kV, remV, bU, ⟪packRegs RPP regs, ⟪k, ⟪rem, 3 * wUnit RPP M⟫⟫⟫] ↔
        r0 = packRegs RPP regs ∧ kV = k ∧ remV = rem ∧ bU = 3 * wUnit RPP M := by
    intro r0 kV remV bU; ptm_evalb_simp [ParamsDef]
  have hSubU : ∀ uK kV j : V, SubUnaryDef.Evalb ![uK, kV, j] ↔ uK = unaryWord (kV - j) := by
    intro uK kV j; ptm_evalb_simp [SubUnaryDef]
  have hRemEval : ∀ revT slD remV j : V,
      RemDef.Evalb ![revT, slD, remV, j] ↔
        revT = revWord (sliceWord remV j (lh remV - j)) ∧ slD = sliceWord remV 0 j := by
    intro revT slD remV j; ptm_evalb_simp [RemDef, PhysicalTMWordVM.revWordDef_eval]
  have hSets : ∀ s3 r0 uK revT slD : V,
      SetsDef.Evalb ![s3, r0, uK, revT, slD] ↔
        s3 = packRegs RPP (slotSet (slotSet (slotSet (unpackRegs RPP r0) cntReg uK) rpRev revT) dstReg slD) := by
    intro s3 r0 uK revT slD; ptm_evalb_simp [SetsDef, vecSetDef_eval, unpackRegs_packRegs]
  have hStepDef : ∀ j out : V, StepDef.Evalb ![out, j, ⟪packRegs RPP regs, ⟪k, ⟪rem, 3 * wUnit RPP M⟫⟫⟫] ↔
      out = ⟪packRegs RPP (regsK j), BK j⟫ := fun j out => by
    ptm_evalb_simp [StepDef, hParams, hSubU, hRemEval, hSets, unpackRegs_packRegs, regsK, BK]
  have hR0 : regsK 0 = regs := by
    funext i; by_cases h1 : i = dstReg
    · rw [h1]; simp only [regsK, slotSet, ↓reduceIte, sliceWord_zero, hDst]
    · by_cases h2 : i = rpRev
      · rw [h2]; simp only [regsK, slotSet, hdr.symm, ↓reduceIte, Arithmetic.sub_zero, sliceWord_self hRem.1, hRev]
      · by_cases h3 : i = cntReg
        · rw [h3]; simp only [regsK, slotSet, hcd, hcr, ↓reduceIte, Arithmetic.sub_zero, hCnt]
        · simp only [regsK, slotSet, h1, h2, h3, ↓reduceIte]
  have hStepInv : ∀ j : V, j ≤ k → j ≤ lh rem →
      AllWords (regsK j) ∧ totLen (regsK j) ≤ M := fun j hjK hjR => by
    have hleT : j + (lh rem - j) ≤ lh rem := le_of_eq (by rw [add_comm, sub_add_self_of_le hjR])
    have hWt : Word (sliceWord rem j (lh rem - j)) := sliceWord_word hRem hleT
    have hWd : Word (sliceWord rem 0 j) := sliceWord_word hRem (by rwa [zero_add])
    refine ⟨allWords_slotSet (allWords_slotSet (allWords_slotSet hW (unaryWord_word _)) (revWord_word hWt)) hWd, ?_⟩
    have hT1 : totLen (slotSet regs cntReg (unaryWord (k - j))) ≤ totLen regs := by
      refine totLen_slotSet_le_of_le ?_
      rw [hCnt, lh_unaryWord, lh_unaryWord]
      exact (le_self_add (b := j)).trans (le_of_eq (sub_add_self_of_le hjK))
    have hT2 : totLen (slotSet (slotSet regs cntReg (unaryWord (k - j)))
        rpRev (revWord (sliceWord rem j (lh rem - j)))) ≤
        totLen (slotSet regs cntReg (unaryWord (k - j))) := by
      refine totLen_slotSet_le_of_le ?_
      simp only [slotSet, hcr.symm, ↓reduceIte, hRev, lh_revWord hRem, lh_revWord hWt, sliceWord_lh]
      exact (le_self_add (b := j)).trans (le_of_eq (sub_add_self_of_le hjR))
    have hT3 := totLen_slotSet_le_add
      (slotSet (slotSet regs cntReg (unaryWord (k - j))) rpRev (revWord (sliceWord rem j (lh rem - j))))
      dstReg (sliceWord rem 0 j)
    rw [sliceWord_lh] at hT3
    have hMid : totLen regs + lh rem ≤ totLen regs + k + lh rem := by
      have h1 : totLen regs + lh rem ≤ totLen regs + lh rem + k := le_self_add
      exact h1.trans (le_of_eq (by ac_rfl))
    exact hT3.trans ((add_le_add (hT2.trans hT1) hjR).trans (hMid.trans hM))
  have hOneStep : ∀ j : V, j < k → j < lh rem →
      ∃ w' b dB : V, AllWords (regsK j) ∧ Word w' ∧ (b = 0 ∨ b = 1) ∧ regsK j cntReg = w' ⁀' b ∧
        BK j + ((10 * totLen (regsK j) + 10 * (RPP : V) + 6) + dB) ≤ BK (j + 1) ∧
        WRunV hO (if b = 0 then .nop else .popBranch rpRev .haltReject (.push dstReg false) (.push dstReg true))
          param (slotSet (regsK j) cntReg w') (regsK (j + 1)) 0 dB := fun j hjK hjR => by
    obtain ⟨hWj, hTj⟩ := hStepInv j (le_of_lt hjK) (le_of_lt hjR)
    have hSub : k - j = (k - (j + 1)) + 1 := sub_add_one_pred hjK
    obtain ⟨hWt, hWt', hb01, hRevPeel⟩ := revWord_slice_peel hRem hjR
    let stPop := slotSet (regsK j) cntReg (unaryWord (k - (j + 1)))
    have hWpop : AllWords stPop := allWords_slotSet hWj (unaryWord_word _)
    have hTpop : totLen stPop ≤ M := by
      have h1 : totLen stPop ≤ totLen (regsK j) := totLen_slotSet_le_of_le (by
        simp only [regsK, slotSet, hcd, hcr, ↓reduceIte, hSub, unaryWord_succ, lh_unaryWord,
          (unaryWord_word _).1.lh_seqCons]; exact le_self_add)
      exact h1.trans hTj
    let stPop2 := slotSet stPop rpRev (revWord (sliceWord rem (j + 1) (lh rem - (j + 1))))
    have hWpop2 : AllWords stPop2 := allWords_slotSet hWpop (revWord_word hWt')
    have hTpop2 : totLen stPop2 ≤ M := by
      have h1 : totLen stPop2 ≤ totLen stPop := totLen_slotSet_le_of_le (by
        simp only [stPop, regsK, slotSet, hcr.symm, hdr.symm, ↓reduceIte, hRevPeel,
          (revWord_word hWt').1.lh_seqCons]; exact le_self_add)
      exact h1.trans hTpop
    have hEqFinal : slotSet stPop2 dstReg (stPop2 dstReg ⁀' (if znth rem j = 0 then 0 else 1)) = regsK (j + 1) := by
      have hBitEq : (if znth rem j = 0 then (0 : V) else 1) = znth rem j := by
        rcases hb01 with h0 | h1
        · simp [h0]
        · simp [h1, Arithmetic.one_ne_zero]
      rw [hBitEq]
      funext i; by_cases h1 : i = dstReg
      · rw [h1]; simp only [stPop2, stPop, regsK, slotSet, hcd.symm, hdr, ↓reduceIte, sliceWord_succ, zero_add]
      · by_cases h2 : i = rpRev
        · rw [h2]; simp only [stPop2, stPop, regsK, slotSet, hdr.symm, ↓reduceIte]
        · by_cases h3 : i = cntReg
          · rw [h3]; simp only [stPop2, stPop, regsK, slotSet, hcd, hcr, ↓reduceIte]
          · simp only [stPop2, stPop, regsK, slotSet, h1, h2, h3, ↓reduceIte]
    have hBody : WRunV hO (.popBranch rpRev .haltReject (.push dstReg false) (.push dstReg true))
        param stPop (regsK (j + 1)) 0 (2 * wUnit RPP M) := by
      have hBranch : WRunV hO (if znth rem j = 0 then .push dstReg false else .push dstReg true)
          param stPop2 (regsK (j + 1)) 0 (wUnit RPP M) := by
        rcases hb01 with h0 | h1
        · simp only [h0, ↓reduceIte]
          have hEq0 : slotSet stPop2 dstReg (stPop2 dstReg ⁀' (if false then 1 else 0)) = regsK (j + 1) := by
            simpa [h0] using hEqFinal
          rw [← hEq0]; exact (WRunV.push hO dstReg false param stPop2 hWpop2).weaken (pp_unit_bound hTpop2)
        · have h10 : (1 : V) ≠ 0 := Arithmetic.one_ne_zero
          simp only [h1, h10, ↓reduceIte]
          have hEq1 : slotSet stPop2 dstReg (stPop2 dstReg ⁀' (if true then 1 else 0)) = regsK (j + 1) := by
            simpa [h1, h10] using hEqFinal
          rw [← hEq1]; exact (WRunV.push hO dstReg true param stPop2 hWpop2).weaken (pp_unit_bound hTpop2)
      have hPBr := WRunV.popBranch_bit (onE := .haltReject) (on0 := .push dstReg false) (on1 := .push dstReg true)
        hWpop (revWord_word hWt') hb01
          (by simp only [stPop, regsK, slotSet, hcr.symm, hdr.symm, ↓reduceIte, hRevPeel]) hBranch
      exact hPBr.weaken (by rw [two_mul]; exact add_le_add_left (pp_unit_bound hTpop) _)
    refine ⟨unaryWord (k - (j + 1)), 1, 2 * wUnit RPP M, hWj, unaryWord_word _, Or.inr rfl,
      by simp only [regsK, slotSet, hcd, hcr, ↓reduceIte, hSub, unaryWord_succ], ?_, ?_⟩
    · dsimp only [BK]; rw [add_mul j 1, one_mul]
      refine add_le_add_right ?_ _
      calc (10 * totLen (regsK j) + 10 * (RPP : V) + 6) + 2 * wUnit RPP M
          ≤ wUnit RPP M + 2 * wUnit RPP M := add_le_add_left (pp_unit_bound hTj) _
        _ = 3 * wUnit RPP M := by rw [show (3 : V) = 1 + 2 by norm_num, add_mul, one_mul]
    · have h10 : (1 : V) ≠ 0 := Arithmetic.one_ne_zero
      simpa only [h10, ↓reduceIte] using hBody
  constructor
  · intro hkLe
    obtain ⟨hWk, hTk⟩ := hStepInv k (le_refl k) hkLe
    have hEnd := (WRunV.whilePop_empty hO cntReg .nop
      (.popBranch rpRev .haltReject (.push dstReg false) (.push dstReg true)) param (regsK k) hWk
      (by simp only [regsK, slotSet, hcd, hcr, ↓reduceIte, Arithmetic.sub_self, unaryWord_zero])).weaken
      (b2 := 3 * wUnit RPP M)
      ((pp_unit_bound hTk).trans (by rw [show (3 : V) = 1 + 2 by norm_num, add_mul, one_mul]; exact le_self_add))
    have hLoop := WRunV.whilePop_ind StepDef ⟪packRegs RPP regs, ⟪k, ⟪rem, 3 * wUnit RPP M⟫⟫⟫ regsK BK hStepDef
      (fun j hj => hOneStep j hj (lt_of_lt_of_le hj hkLe)) hEnd
    rw [hR0] at hLoop
    have hFinEq : regsK k = slotSet (slotSet (slotSet regs cntReg 0) rpRev (revWord (sliceWord rem k (lh rem - k))))
        dstReg (sliceWord rem 0 k) := by simp [regsK, Arithmetic.sub_self]
    rw [hFinEq] at hLoop
    exact hLoop.weaken (by dsimp only [BK]; rw [add_mul k 1, one_mul])
  · intro hRemLt
    let n := lh rem
    obtain ⟨hWn, hTn⟩ := hStepInv n (le_of_lt hRemLt) (le_refl n)
    have hSub : k - n = (k - (n + 1)) + 1 := sub_add_one_pred hRemLt
    let stPop := slotSet (regsK n) cntReg (unaryWord (k - (n + 1)))
    have hWpop : AllWords stPop := allWords_slotSet hWn (unaryWord_word _)
    have hTpop : totLen stPop ≤ M := (totLen_slotSet_le_of_le (by
      simp only [regsK, slotSet, hcd, hcr, ↓reduceIte, hSub, unaryWord_succ, lh_unaryWord,
        (unaryWord_word _).1.lh_seqCons]; exact le_self_add)).trans hTn
    have hRejBody : WRunV hO (.popBranch rpRev .haltReject (.push dstReg false) (.push dstReg true))
        param stPop stPop 2 (2 * wUnit RPP M) :=
      (WRunV.popBranch_empty (r := rpRev) hWpop (by
        simp only [stPop, regsK, slotSet, hcr.symm, hdr.symm, ↓reduceIte, n, Arithmetic.sub_self, sliceWord_zero,
          revWord, show lh (0 : V) = 0 by simp, revWordIter_zero])
        (WRunV.haltReject hO param stPop)).weaken
        (by rw [two_mul]; exact add_le_add (pp_unit_bound hTpop) (one_le_wUnit RPP M))
    have hEnd : WRunV hO (wPPTakeBits cntReg dstReg) param (regsK n) stPop 2 (3 * wUnit RPP M) :=
      (wRunV_whilePop_step_halt (w' := unaryWord (k - (n + 1))) (b := 1) (by decide) hWn (unaryWord_word _) (Or.inr rfl)
        (by simp only [regsK, slotSet, hcd, hcr, ↓reduceIte, hSub, unaryWord_succ])
        (by simpa [Arithmetic.one_ne_zero] using hRejBody)).weaken
        (by rw [show (3 : V) = 1 + 2 by norm_num, add_mul, one_mul]; exact add_le_add_left (pp_unit_bound hTn) _)
    have hLoop := WRunV.whilePop_ind StepDef ⟪packRegs RPP regs, ⟪k, ⟪rem, 3 * wUnit RPP M⟫⟫⟫ regsK BK hStepDef
      (fun j hj => hOneStep j (lt_trans hj hRemLt) hj) hEnd
    rw [hR0] at hLoop
    exact ⟨stPop, hLoop.weaken (by
      dsimp only [BK, n]
      calc lh rem * (3 * wUnit RPP M) + 3 * wUnit RPP M
          = (lh rem + 1) * (3 * wUnit RPP M) := by rw [add_mul, one_mul]
        _ ≤ (lh rem + 2) * (3 * wUnit RPP M) := Arithmetic.mul_le_mul_right (add_le_add_right (by norm_num) _))⟩

private theorem ptm_least_le (φ : ArithmeticSemisentence 2) (p : V) (P : V → Prop)
    (hφ : ∀ k : V, φ.Evalb ![k, p] ↔ P k) {n : V} (hn : P n) :
    ∃ m : V, m ≤ n ∧ P m ∧ ∀ j < m, ¬P j := by
  ptm_fast_pa V
  by_contra hno
  let ψ : ArithmeticSemisentence 2 := “k p. ∀ j < k, ¬!φ j p”
  have hall : ∀ k : V, ∀ j < k, ¬P j := fun k =>
    pa_ind_param ψ ![p] (fun k => ∀ j < k, ¬P j)
      (fun k => by ptm_evalb_simp [ψ, hφ])
      (fun j hj => absurd hj (not_lt_of_ge (Arithmetic.zero_le j)))
      (fun k ih j hj => by
        rcases lt_or_eq_of_le (lt_iff_succ_le.mp hj) with hlt | heq
        · exact ih j ((add_lt_add_iff_right 1).mp (by simpa using hlt))
        · have hjk : j = k := (add_left_inj 1).mp heq
          intro hPk; rw [hjk] at hPk
          by_cases hkn : k ≤ n
          · exact hno ⟨k, hkn, hPk, ih⟩
          · exact ih n (lt_of_not_ge hkn) hn) k
  exact hall (n + 1) n (lt_add_one n) hn

private theorem wPPParseN_runV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (param : V) (z M : V) (hz : Word z)
    (hM : 2 * lh z + 4 ≤ M) :
    let regs0 := slotSet (slotSet (initRegs RPP z) rpIn 0) rpRev (revWord z)
    ((∀ k < lh z, znth z k = 1) →
      ∃ regsEnd, WRunV hO wPPParseN param regs0 regsEnd 2 ((lh z + 3) * (4 * wUnit RPP M))) ∧
    (∀ N < lh z, (∀ i < N, znth z i = 1) → znth z N = 0 →
      WRunV hO wPPParseN param regs0
        (slotSet (slotSet regs0 rpRev (revWord (sliceWord z (N + 1) (lh z - (N + 1))))) rpN (unaryWord N))
        0 ((N + 3) * (4 * wUnit RPP M))) := by
  ptm_fast_pa V
  let regs0 := slotSet (slotSet (initRegs RPP z) rpIn 0) rpRev (revWord z)
  have hW0 : AllWords regs0 := by
    intro j; by_cases h1 : j = rpRev
    · rw [h1]; simp [regs0, slotSet, revWord_word hz]
    · by_cases h2 : j = rpIn
      · rw [h2]; simp [regs0, slotSet, h1, word_zero]
      · have hj0 : j.val ≠ 0 := fun h => h2 (Fin.ext h)
        have h1' : j ≠ 1 := h1
        simp [regs0, slotSet, initRegs, h1, h1', h2, hj0, word_zero]
  have hT0 : totLen regs0 ≤ lh z := by
    have h1 : ∀ j : Fin RPP, regs0 j = if j = rpRev then revWord z else 0 := fun j => by
      by_cases h1 : j = rpRev
      · rw [h1]; simp [regs0, slotSet]
      · by_cases h2 : j = rpIn
        · rw [h2]; simp [regs0, slotSet, h1]
        · have hj0 : j.val ≠ 0 := fun h => h2 (Fin.ext h)
          simp [regs0, slotSet, initRegs, h1, h2, hj0]
    rw [totLen_ite_single regs0 rpRev (revWord z) h1, lh_revWord hz]
  let regsK : V → Fin RPP → V := fun k =>
    slotSet (slotSet (slotSet regs0 rpLoop (unaryWord 1)) rpRev
      (revWord (sliceWord z k (lh z - k)))) rpN (unaryWord k)
  let BK : V → V := fun k => k * (4 * wUnit RPP M)
  let SliceRevDef : ArithmeticSemisentence 3 :=
    “revT zV k. ∃ lz dz slT,
      !lhDef lz zV ∧ !subDef dz lz k ∧ !sliceWordDef.val slT zV k dz ∧
      !PhysicalTMWordVM.revWordDef.val revT slT”
  let SetsDef : ArithmeticSemisentence 4 :=
    “s3 r0 revT uK. ∃ u1 s1 s2,
      !unaryWordDef.val u1 1 ∧ !(vecSetDef RPP rpLoop).val s1 r0 u1 ∧
      !(vecSetDef RPP rpRev).val s2 s1 revT ∧ !(vecSetDef RPP rpN).val s3 s2 uK”
  let StepDef : ArithmeticSemisentence 3 :=
    “out k pV. ∃ r0 zV bU revT uK s3 c1,
      !pi₁Def r0 pV ∧ !pi₂Def c1 pV ∧ !pi₁Def zV c1 ∧ !pi₂Def bU c1 ∧
      !SliceRevDef revT zV k ∧ !unaryWordDef.val uK k ∧ !SetsDef s3 r0 revT uK ∧ !pairDef out s3 (k * bU)”
  have hSR : ∀ revT zV k : V, SliceRevDef.Evalb ![revT, zV, k] ↔
      revT = revWord (sliceWord zV k (lh zV - k)) := by
    intro revT zV k; ptm_evalb_simp [SliceRevDef, PhysicalTMWordVM.revWordDef_eval]
  have hSets : ∀ s3 r0 revT uK : V, SetsDef.Evalb ![s3, r0, revT, uK] ↔
      s3 = packRegs RPP (slotSet (slotSet (slotSet (unpackRegs RPP r0) rpLoop (unaryWord 1)) rpRev revT) rpN uK) := by
    intro s3 r0 revT uK; ptm_evalb_simp [SetsDef, vecSetDef_eval, unpackRegs_packRegs]
  have hStepDef : ∀ k out : V, StepDef.Evalb ![out, k, ⟪packRegs RPP regs0, ⟪z, 4 * wUnit RPP M⟫⟫] ↔
      out = ⟪packRegs RPP (regsK k), BK k⟫ := fun k out => by
    ptm_evalb_simp [StepDef, hSR, hSets, unpackRegs_packRegs, regsK, BK]
  have hPush0 : WRunV hO (.push rpLoop true) param regs0 (regsK 0) 0 (wUnit RPP M) := by
    have hEq : slotSet regs0 rpLoop (regs0 rpLoop ⁀' (if true then 1 else 0)) = regsK 0 := by
      funext j; by_cases h1 : j = rpN
      · rw [h1]; simp only [regsK, regs0, slotSet, initRegs, show rpN ≠ rpLoop by decide, show rpN ≠ rpRev by decide,
          show rpN ≠ rpIn by decide, show rpN.val ≠ 0 by decide, ↓reduceIte, unaryWord_zero]
      · by_cases h2 : j = rpRev
        · rw [h2]; simp only [regsK, regs0, slotSet, show rpRev ≠ rpN by decide, show rpRev ≠ rpLoop by decide,
            ↓reduceIte, Arithmetic.sub_zero, sliceWord_self hz.1]
        · by_cases h3 : j = rpLoop
          · rw [h3]; simp only [regsK, regs0, slotSet, initRegs, show rpLoop ≠ rpN by decide,
              show rpLoop ≠ rpRev by decide, show rpLoop ≠ rpIn by decide, show rpLoop.val ≠ 0 by decide,
              ↓reduceIte, unaryWord_one]
          · simp only [regsK, slotSet, h1, h2, h3, ↓reduceIte]
    rw [← hEq]
    exact (WRunV.push hO rpLoop true param regs0 hW0).weaken
      (pp_unit_bound (hT0.trans (le_trans (by rw [two_mul]; exact le_self_add) (le_trans le_self_add hM))))
  have hInv : ∀ k : V, k ≤ lh z → AllWords (regsK k) ∧ totLen (regsK k) + 2 ≤ M := fun k hk => by
    have hWt : Word (sliceWord z k (lh z - k)) :=
      sliceWord_word hz (le_of_eq (by rw [add_comm, sub_add_self_of_le hk]))
    refine ⟨allWords_slotSet (allWords_slotSet (allWords_slotSet hW0 (unaryWord_word _))
      (revWord_word hWt)) (unaryWord_word _), ?_⟩
    let a1 := slotSet regs0 rpLoop (unaryWord (1 : V))
    let a2 := slotSet a1 rpRev (revWord (sliceWord z k (lh z - k)))
    have h1 := totLen_slotSet_le_add regs0 rpLoop (unaryWord (1 : V))
    have h2 : totLen a2 ≤ totLen a1 := totLen_slotSet_le_of_le (by
      simp only [a1, regs0, slotSet, show rpRev ≠ rpLoop by decide, ↓reduceIte, lh_revWord hz,
        lh_revWord hWt, sliceWord_lh]
      exact le_self_add.trans (le_of_eq (sub_add_self_of_le hk)))
    have h3 := totLen_slotSet_le_add a2 rpN (unaryWord k)
    rw [lh_unaryWord] at h1 h3
    calc totLen (regsK k) + 2 ≤ ((totLen regs0 + 1) + k) + 2 :=
          add_le_add_left (h3.trans (add_le_add_left (h2.trans h1) k)) 2
      _ ≤ ((lh z + 1) + lh z) + 2 := add_le_add_left (add_le_add (add_le_add_left hT0 1) hk) 2
      _ = 2 * lh z + 3 := by rw [two_mul]; simp only [show (3 : V) = 1 + 2 by norm_num]; ac_rfl
      _ ≤ M := le_trans (add_le_add_right (by norm_num) _) hM
  have hIter1 : ∀ k : V, k < lh z → znth z k = 1 →
      ∃ w' b dB : V, AllWords (regsK k) ∧ Word w' ∧ (b = 0 ∨ b = 1) ∧ regsK k rpLoop = w' ⁀' b ∧
        BK k + ((10 * totLen (regsK k) + 10 * (RPP : V) + 6) + dB) ≤ BK (k + 1) ∧
        WRunV hO (if b = 0 then .nop else .popBranch rpRev .haltReject .nop (.seq (.push rpN true) (.push rpLoop true)))
          param (slotSet (regsK k) rpLoop w') (regsK (k + 1)) 0 dB := fun k hk hzk => by
    obtain ⟨hWk, hTk2⟩ := hInv k (le_of_lt hk)
    have hTk : totLen (regsK k) ≤ M := le_self_add.trans hTk2
    obtain ⟨_, hWt', hb01, hRevP⟩ := revWord_slice_peel hz hk
    let s1 := slotSet (regsK k) rpLoop 0
    have hW1 : AllWords s1 := allWords_slotSet hWk word_zero
    have hT1 : totLen s1 + 2 ≤ M := (add_le_add_left (totLen_slotSet_le_of_le (by simp)) 2).trans hTk2
    let s2 := slotSet s1 rpRev (revWord (sliceWord z (k + 1) (lh z - (k + 1))))
    have hW2 : AllWords s2 := allWords_slotSet hW1 (revWord_word hWt')
    have hT2 : totLen s2 + 2 ≤ M := (add_le_add_left (totLen_slotSet_le_of_le (by
      simp only [s1, regsK, slotSet, show rpRev ≠ rpLoop by decide, show rpRev ≠ rpN by decide, ↓reduceIte,
        hRevP, (revWord_word hWt').1.lh_seqCons]; exact le_self_add)) 2).trans hT1
    let s3 := slotSet s2 rpN (s2 rpN ⁀' 1)
    have hW3 : AllWords s3 := allWords_slotSet hW2 ((hW2 rpN).append (by norm_num))
    have hS2Eq : s2 = slotSet (slotSet (slotSet regs0 rpLoop 0) rpRev
        (revWord (sliceWord z (k + 1) (lh z - (k + 1))))) rpN (unaryWord k) := by
      dsimp only [s2, s1, regsK]
      rw [slotSet_comm (by decide : rpN ≠ rpLoop), slotSet_comm (by decide : rpRev ≠ rpLoop),
        slotSet_same, slotSet_comm (by decide : rpN ≠ rpRev), slotSet_same]
    have hS3Eq : s3 = slotSet (slotSet (slotSet regs0 rpLoop 0) rpRev
        (revWord (sliceWord z (k + 1) (lh z - (k + 1))))) rpN (unaryWord (k + 1)) := by
      dsimp only [s3]; rw [hS2Eq, slotSet_same]
      simp only [slotSet, show rpN ≠ rpRev by decide, show rpN ≠ rpLoop by decide, ↓reduceIte, unaryWord_succ]
    have hT3 : totLen s3 ≤ M := by
      rw [hS3Eq]
      let b1 := slotSet regs0 rpLoop 0
      let b2 := slotSet b1 rpRev (revWord (sliceWord z (k + 1) (lh z - (k + 1))))
      have hBase : totLen b2 ≤ lh z := by
        have hA : totLen b1 ≤ totLen regs0 := totLen_slotSet_le_of_le (by simp)
        have hB : totLen b2 ≤ totLen b1 := totLen_slotSet_le_of_le (by
          simp only [b1, regs0, slotSet, initRegs, show rpRev ≠ rpLoop by decide, show rpRev ≠ rpIn by decide,
            ↓reduceIte, lh_revWord hz, lh_revWord hWt', sliceWord_lh]
          exact (le_self_add (b := k + 1)).trans (le_of_eq (sub_add_self_of_le (lt_iff_succ_le.mp hk))))
        exact hB.trans (hA.trans hT0)
      have hAdd := totLen_slotSet_le_add b2 rpN (unaryWord (k + 1))
      rw [lh_unaryWord] at hAdd
      calc totLen (slotSet b2 rpN (unaryWord (k + 1))) ≤ lh z + (k + 1) := hAdd.trans (add_le_add_left hBase _)
        _ ≤ lh z + lh z := add_le_add_right (lt_iff_succ_le.mp hk) _
        _ = 2 * lh z := (two_mul _).symm
        _ ≤ M := le_trans le_self_add hM
    have hPushN : WRunV hO (.push rpN true) param s2 s3 0 (wUnit RPP M) :=
      (WRunV.push hO rpN true param s2 hW2).weaken (pp_unit_bound (le_self_add.trans hT2))
    have hPushL : WRunV hO (.push rpLoop true) param s3 (regsK (k + 1)) 0 (wUnit RPP M) := by
      have hEq : slotSet s3 rpLoop (s3 rpLoop ⁀' (if true then 1 else 0)) = regsK (k + 1) := by
        rw [hS3Eq, slotSet_comm (by decide : rpN ≠ rpLoop), slotSet_comm (by decide : rpRev ≠ rpLoop),
          slotSet_same]
        simp only [regsK, slotSet, show rpLoop ≠ rpN by decide, show rpLoop ≠ rpRev by decide,
          ↓reduceIte, unaryWord_one, slotSet_comm (by decide : rpN ≠ rpRev)]
      rw [← hEq]
      exact (WRunV.push hO rpLoop true param s3 hW3).weaken (pp_unit_bound hT3)
    have hBody : WRunV hO (.popBranch rpRev .haltReject .nop (.seq (.push rpN true) (.push rpLoop true)))
        param s1 (regsK (k + 1)) 0 (3 * wUnit RPP M) := by
      have h10 : (1 : V) ≠ 0 := Arithmetic.one_ne_zero
      have hBr := WRunV.popBranch_bit (r := rpRev) (onE := .haltReject) (on0 := .nop)
        (on1 := .seq (.push rpN true) (.push rpLoop true)) hW1 (revWord_word hWt') hb01
        (by simp only [s1, regsK, slotSet, show rpRev ≠ rpLoop by decide, show rpRev ≠ rpN by decide,
          ↓reduceIte, hRevP])
        (by simpa only [hzk, h10, ↓reduceIte] using WRunV.seq_cont hPushN hPushL)
      exact hBr.weaken (by
        rw [show (3 : V) = 1 + 2 by norm_num, add_mul, one_mul, two_mul]
        exact add_le_add_left (pp_unit_bound ((le_self_add (b := 2)).trans hT1)) (wUnit RPP M + wUnit RPP M))
    refine ⟨0, 1, 3 * wUnit RPP M, hWk, word_zero, Or.inr rfl,
      by simp [regsK, slotSet, unaryWord_one], ?_, by simpa [Arithmetic.one_ne_zero] using hBody⟩
    dsimp only [BK]; rw [add_mul k 1, one_mul]; refine add_le_add_right ?_ _
    rw [show (4 : V) = 1 + 3 by norm_num, add_mul, one_mul]
    exact add_le_add_left (pp_unit_bound hTk) _
  constructor
  · intro hAll1
    let n := lh z
    obtain ⟨hWn, hTn2⟩ := hInv n (le_refl n)
    have hTn : totLen (regsK n) ≤ M := (le_self_add (b := 2)).trans hTn2
    let s1 := slotSet (regsK n) rpLoop 0
    have hW1 : AllWords s1 := allWords_slotSet hWn word_zero
    have hT1 : totLen s1 ≤ M := (totLen_slotSet_le_of_le (by simp)).trans hTn
    have hRejBody := (WRunV.popBranch_empty (r := rpRev) (on0 := .nop)
      (on1 := .seq (.push rpN true) (.push rpLoop true)) hW1
      (by simp only [s1, regsK, slotSet, show rpRev ≠ rpLoop by decide, show rpRev ≠ rpN by decide,
        ↓reduceIte, n, Arithmetic.sub_self, sliceWord_zero, revWord, show lh (0 : V) = 0 by simp, revWordIter_zero])
      (WRunV.haltReject hO param s1)).weaken
      (b2 := 2 * wUnit RPP M) (by rw [two_mul]; exact add_le_add (pp_unit_bound hT1) (one_le_wUnit RPP M))
    have hEnd := (wRunV_whilePop_step_halt (r := rpLoop) (on0 := .nop) (exIdx := 2) (w' := 0) (b := 1)
      (by decide) hWn word_zero (Or.inr rfl) (by simp [regsK, slotSet, unaryWord_one])
      (by simpa [Arithmetic.one_ne_zero] using hRejBody)).weaken (b2 := 3 * wUnit RPP M)
      (by rw [show (3 : V) = 1 + 2 by norm_num, add_mul, one_mul]; exact add_le_add_left (pp_unit_bound hTn) _)
    have hLoop := WRunV.whilePop_ind StepDef ⟪packRegs RPP regs0, ⟪z, 4 * wUnit RPP M⟫⟫ regsK BK hStepDef
      (fun k hk => hIter1 k hk (hAll1 k hk)) hEnd
    exact ⟨s1, (WRunV.seq_cont hPush0 hLoop).weaken (by
      dsimp only [BK, n]
      calc wUnit RPP M + (lh z * (4 * wUnit RPP M) + 3 * wUnit RPP M)
          = (lh z + 1) * (4 * wUnit RPP M) := by
            rw [add_mul, one_mul, show (4 : V) = 1 + 3 by norm_num, add_mul 1 3, one_mul]; ac_rfl
        _ ≤ (lh z + 3) * (4 * wUnit RPP M) := Arithmetic.mul_le_mul_right (add_le_add_right (by norm_num) _))⟩
  · intro N hNlt hAll1 hZero
    obtain ⟨hWN, hTN2⟩ := hInv N (le_of_lt hNlt)
    have hTN : totLen (regsK N) ≤ M := (le_self_add (b := 2)).trans hTN2
    obtain ⟨_, hWt', hb01, hRevP⟩ := revWord_slice_peel hz hNlt
    let s1 := slotSet (regsK N) rpLoop 0
    have hW1 : AllWords s1 := allWords_slotSet hWN word_zero
    have hT1 : totLen s1 ≤ M := (totLen_slotSet_le_of_le (by simp)).trans hTN
    let sFin := slotSet (slotSet regs0 rpRev (revWord (sliceWord z (N + 1) (lh z - (N + 1))))) rpN (unaryWord N)
    have hEqFin : slotSet s1 rpRev (revWord (sliceWord z (N + 1) (lh z - (N + 1)))) = sFin := by
      dsimp only [s1, regsK, sFin]
      rw [slotSet_comm (by decide : rpN ≠ rpLoop), slotSet_comm (by decide : rpRev ≠ rpLoop),
        slotSet_same, slotSet_eq_self (show regs0 rpLoop = 0 by simp [regs0, slotSet, initRegs]),
        slotSet_comm (by decide : rpN ≠ rpRev), slotSet_same]
    have hWFin : AllWords sFin := allWords_slotSet (allWords_slotSet hW0 (revWord_word hWt')) (unaryWord_word _)
    have hTFin : totLen sFin ≤ M := by
      rw [← hEqFin]
      exact (totLen_slotSet_le_of_le (by
        simp only [s1, regsK, slotSet, show rpRev ≠ rpLoop by decide, show rpRev ≠ rpN by decide, ↓reduceIte,
          hRevP, (revWord_word hWt').1.lh_seqCons]; exact le_self_add)).trans hT1
    have hStep0 : WRunV hO (.popBranch rpRev .haltReject .nop (.seq (.push rpN true) (.push rpLoop true)))
        param s1 sFin 0 (2 * wUnit RPP M) := by
      have hBr := WRunV.popBranch_bit (r := rpRev) (onE := .haltReject) (on0 := .nop)
        (on1 := .seq (.push rpN true) (.push rpLoop true)) hW1 (revWord_word hWt') hb01
        (by simp only [s1, regsK, slotSet, show rpRev ≠ rpLoop by decide, show rpRev ≠ rpN by decide,
          ↓reduceIte, hRevP])
        (by rw [hZero, hEqFin]; simpa using WRunV.nop hO param sFin)
      exact hBr.weaken (by rw [two_mul]; exact add_le_add (pp_unit_bound hT1) (one_le_wUnit RPP M))
    have hEndEmpty := (WRunV.whilePop_empty hO rpLoop .nop
      (.popBranch rpRev .haltReject .nop (.seq (.push rpN true) (.push rpLoop true))) param sFin hWFin
      (by simp [sFin, regs0, slotSet, initRegs])).weaken (pp_unit_bound hTFin)
    have hEnd := (WRunV.whilePop_step_cont hWN word_zero (Or.inr rfl)
      (by simp [regsK, slotSet, unaryWord_one]) (by simpa [Arithmetic.one_ne_zero] using hStep0) hEndEmpty).weaken
      (b2 := 4 * wUnit RPP M) (by
        rw [show (4 : V) = (1 + 2) + 1 by norm_num, add_mul, add_mul, one_mul]
        exact add_le_add (add_le_add (pp_unit_bound hTN) (le_refl _)) (le_refl _))
    have hLoop := WRunV.whilePop_ind StepDef ⟪packRegs RPP regs0, ⟪z, 4 * wUnit RPP M⟫⟫ regsK BK hStepDef
      (fun k hk => hIter1 k (lt_trans hk hNlt) (hAll1 k hk)) hEnd
    exact (WRunV.seq_cont hPush0 hLoop).weaken (by
      dsimp only [BK]
      calc wUnit RPP M + (N * (4 * wUnit RPP M) + 4 * wUnit RPP M)
          ≤ 4 * wUnit RPP M + (N * (4 * wUnit RPP M) + 4 * wUnit RPP M) :=
            add_le_add_left (by rw [show (4 : V) = 1 + 3 by norm_num, add_mul, one_mul]; exact le_self_add) _
        _ = (N + 2) * (4 * wUnit RPP M) := by rw [add_mul, show (2 : V) = 1 + 1 by norm_num, add_mul, one_mul]; ac_rfl
        _ ≤ (N + 3) * (4 * wUnit RPP M) := Arithmetic.mul_le_mul_right (add_le_add_right (by norm_num) _))

private theorem wPPCheckNeq_runV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (param : V) (regs : Fin RPP → V) (u v L M : V)
    (hW : AllWords regs) (hu : regs rpU = u) (hv : regs rpV = v)
    (hlu : lh u = L) (hlv : lh v = L)
    (hBlank : regs rpQ = 0 ∧ regs rpT1 = 0 ∧ regs rpT2 = 0 ∧ regs rpLoop = 0)
    (hM : 2 * totLen regs + 4 * L + 8 ≤ M) :
    (u ≠ v → WRunV hO wPPCheckNeq param regs regs 0 ((4 * L + 16) * (6 * wUnit RPP M))) ∧
    (u = v → ∃ regsEnd, WRunV hO wPPCheckNeq param regs regsEnd 2 ((4 * L + 16) * (6 * wUnit RPP M))) := by
  ptm_fast_pa V
  have huW : Word u := hu ▸ hW rpU
  have hvW : Word v := hv ▸ hW rpV
  have hCopyU := (wCopy_runV hO (src := rpU) (dst := rpT1) (tmp := rpQ) (by decide) (by decide) (by decide)
    param regs hW hBlank.1).weaken (b2 := (L + 2) * (5 * wUnit RPP M)) (by
      rw [hBlank.2.1, show lh (0 : V) = 0 by simp, zero_add, hu, hlu]
      exact Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left
        (wUnit_mono (le_trans le_self_add (le_trans le_self_add hM)))))
  let s1 := slotSet regs rpT1 u
  rw [hu] at hCopyU
  have hW1 : AllWords s1 := allWords_slotSet hW huW
  have hT1 : totLen s1 ≤ totLen regs + L := by simpa [hlu] using totLen_slotSet_le_add regs rpT1 u
  have hCopyV := (wCopy_runV hO (src := rpV) (dst := rpT2) (tmp := rpQ) (by decide) (by decide) (by decide)
    param s1 hW1 (by simp [s1, slotSet, hBlank.1])).weaken (b2 := (L + 2) * (5 * wUnit RPP M)) (by
      simp only [s1, slotSet, show rpT2 ≠ rpT1 by decide, show rpV ≠ rpT1 by decide, ↓reduceIte,
        hBlank.2.2.1, show lh (0 : V) = 0 by simp, zero_add, hv, hlv]
      refine Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left (wUnit_mono ?_))
      calc 2 * totLen s1 ≤ 2 * (totLen regs + L) := Arithmetic.mul_le_mul_left hT1
        _ = 2 * totLen regs + 2 * L := mul_add _ _ _
        _ ≤ 2 * totLen regs + 4 * L := add_le_add_right (Arithmetic.mul_le_mul_right (by norm_num)) _
        _ ≤ M := le_self_add.trans hM)
  let s2 := slotSet s1 rpT2 v
  have hV1 : s1 rpV = v := by simp [s1, slotSet, hv]
  rw [hV1] at hCopyV
  have hW2 : AllWords s2 := allWords_slotSet hW1 hvW
  have hT2 : totLen s2 + 2 ≤ M := by
    have hA := (totLen_slotSet_le_add s1 rpT2 v).trans (add_le_add hT1 (le_of_eq hlv))
    have h2L : L + L ≤ 4 * L := by
      rw [← two_mul L]; exact Arithmetic.mul_le_mul_right (by norm_num)
    calc totLen s2 + 2 ≤ (totLen regs + L + L) + 2 := add_le_add_left hA 2
      _ = (totLen regs + (L + L)) + 2 := by ac_rfl
      _ ≤ (2 * totLen regs + 4 * L) + 8 := add_le_add (add_le_add
          (by rw [two_mul]; exact le_self_add) h2L) (by norm_num)
      _ ≤ M := hM
  let regsK : V → Fin RPP → V := fun k =>
    slotSet (slotSet s2 rpT1 (sliceWord u 0 (L - k))) rpT2 (sliceWord v 0 (L - k))
  let BK : V → V := fun k => k * (3 * wUnit RPP M)
  let ParamsDef : ArithmeticSemisentence 5 :=
    “r2 uvV LV bU pV. ∃ c1 c2,
      !pi₁Def r2 pV ∧ !pi₂Def c1 pV ∧ !pi₁Def uvV c1 ∧ !pi₂Def c2 c1 ∧
      !pi₁Def LV c2 ∧ !pi₂Def bU c2”
  let SlicesDef : ArithmeticSemisentence 5 :=
    “su sv uvV LV k. ∃ uV vV dL,
      !pi₁Def uV uvV ∧ !pi₂Def vV uvV ∧ !subDef dL LV k ∧
      !sliceWordDef.val su uV 0 dL ∧ !sliceWordDef.val sv vV 0 dL”
  let SetsDef : ArithmeticSemisentence 4 :=
    “s2' r2 su sv. ∃ s1',
      !(vecSetDef RPP rpT1).val s1' r2 su ∧ !(vecSetDef RPP rpT2).val s2' s1' sv”
  let StepDef : ArithmeticSemisentence 3 :=
    “out k pV. ∃ r2 uvV LV bU su sv s2',
      !ParamsDef r2 uvV LV bU pV ∧ !SlicesDef su sv uvV LV k ∧
      !SetsDef s2' r2 su sv ∧ !pairDef out s2' (k * bU)”
  have hParams : ∀ r2 uvV LV bU : V,
      ParamsDef.Evalb ![r2, uvV, LV, bU, ⟪packRegs RPP s2, ⟪⟪u, v⟫, ⟪L, 3 * wUnit RPP M⟫⟫⟫] ↔
        r2 = packRegs RPP s2 ∧ uvV = ⟪u, v⟫ ∧ LV = L ∧ bU = 3 * wUnit RPP M := by
    intro r2 uvV LV bU; ptm_evalb_simp [ParamsDef]
  have hSlices : ∀ su sv uvV LV k : V,
      SlicesDef.Evalb ![su, sv, uvV, LV, k] ↔
        su = sliceWord (π₁ uvV) 0 (LV - k) ∧ sv = sliceWord (π₂ uvV) 0 (LV - k) := by
    intro su sv uvV LV k; ptm_evalb_simp [SlicesDef]
  have hSets : ∀ s2' r2 su sv : V,
      SetsDef.Evalb ![s2', r2, su, sv] ↔
        s2' = packRegs RPP (slotSet (slotSet (unpackRegs RPP r2) rpT1 su) rpT2 sv) := by
    intro s2' r2 su sv; ptm_evalb_simp [SetsDef, vecSetDef_eval, unpackRegs_packRegs]
  have hStepDef : ∀ k out : V, StepDef.Evalb ![out, k, ⟪packRegs RPP s2, ⟪⟪u, v⟫, ⟪L, 3 * wUnit RPP M⟫⟫⟫] ↔
      out = ⟪packRegs RPP (regsK k), BK k⟫ := fun k out => by
    ptm_evalb_simp [StepDef, hParams, hSlices, hSets, unpackRegs_packRegs, regsK, BK]
  have hR0 : regsK 0 = s2 := by
    funext j; by_cases h1 : j = rpT2
    · simp [h1, regsK, s2, slotSet, ← hlv, sliceWord_self hvW.1]
    · by_cases h2 : j = rpT1 <;> simp [h1, h2, regsK, s2, s1, slotSet, ← hlu, sliceWord_self huW.1]
  have hInv : ∀ k : V, k ≤ L → AllWords (regsK k) ∧ totLen (regsK k) + 2 ≤ M := fun k hk => by
    have hsub : L - k ≤ L := (le_self_add (b := k)).trans (le_of_eq (sub_add_self_of_le hk))
    have hWu : Word (sliceWord u 0 (L - k)) := sliceWord_word huW (by rw [zero_add, hlu]; exact hsub)
    have hWv : Word (sliceWord v 0 (L - k)) := sliceWord_word hvW (by rw [zero_add, hlv]; exact hsub)
    refine ⟨allWords_slotSet (allWords_slotSet hW2 hWu) hWv, ?_⟩
    have h1 : totLen (slotSet s2 rpT1 (sliceWord u 0 (L - k))) ≤ totLen s2 := totLen_slotSet_le_of_le (by
      simp [s2, s1, slotSet, hlu, sliceWord_lh, hsub])
    have h2 : totLen (regsK k) ≤ totLen (slotSet s2 rpT1 (sliceWord u 0 (L - k))) := totLen_slotSet_le_of_le (by
      simp [s2, slotSet, hlv, sliceWord_lh, hsub])
    exact (add_le_add_left (h2.trans h1) 2).trans hT2
  have hMatchStep : ∀ k : V, k < L → znth u (L - (k + 1)) = znth v (L - (k + 1)) →
      ∃ w' b dB : V, AllWords (regsK k) ∧ Word w' ∧ (b = 0 ∨ b = 1) ∧ regsK k rpT1 = w' ⁀' b ∧
        BK k + ((10 * totLen (regsK k) + 10 * (RPP : V) + 6) + dB) ≤ BK (k + 1) ∧
        WRunV hO (if b = 0 then .popBranch rpT2 .haltReject .nop
            (.seq (wClear rpT1) (.seq (wClear rpT2) (.push rpLoop true)))
                  else .popBranch rpT2 .haltReject (.seq (wClear rpT1) (.seq (wClear rpT2) (.push rpLoop true))) .nop)
          param (slotSet (regsK k) rpT1 w') (regsK (k + 1)) 0 dB := fun k hk hEqB => by
    obtain ⟨hWk, hTk2⟩ := hInv k (le_of_lt hk)
    obtain ⟨_, hWu', hb01, _, hPu⟩ := word_slice_peel huW (hlu.symm ▸ hk)
    obtain ⟨_, hWv', _, _, hPv⟩ := word_slice_peel hvW (hlv.symm ▸ hk)
    rw [hlu] at hWu' hb01 hPu; rw [hlv] at hWv' hPv
    let st1 := slotSet (regsK k) rpT1 (sliceWord u 0 (L - (k + 1)))
    have hWst1 : AllWords st1 := allWords_slotSet hWk hWu'
    have hTst1 : totLen st1 ≤ M := (totLen_slotSet_le_of_le (by
      simp only [regsK, slotSet, show rpT1 ≠ rpT2 by decide, ↓reduceIte, hPu, hWu'.1.lh_seqCons]
      exact le_self_add)).trans (le_self_add.trans hTk2)
    have hEqNext : slotSet st1 rpT2 (sliceWord v 0 (L - (k + 1))) = regsK (k + 1) := by
      dsimp only [st1, regsK]
      rw [slotSet_comm (by decide : rpT2 ≠ rpT1), slotSet_same, slotSet_same]
    refine ⟨sliceWord u 0 (L - (k + 1)), znth u (L - (k + 1)), 2 * wUnit RPP M, hWk, hWu', hb01,
      by simp only [regsK, slotSet, show rpT1 ≠ rpT2 by decide, ↓reduceIte, hPu], ?_, ?_⟩
    · dsimp only [BK]; rw [add_mul k 1, one_mul]; refine add_le_add_right ?_ _
      rw [show (3 : V) = 1 + 2 by norm_num, add_mul, one_mul]
      exact add_le_add_left (pp_unit_bound (le_self_add.trans hTk2)) _
    · have hB : (10 * totLen st1 + 10 * (RPP : V) + 6) + 1 ≤ 2 * wUnit RPP M := by
        rw [two_mul]; exact add_le_add (pp_unit_bound hTst1) (one_le_wUnit RPP M)
      rcases hb01 with h0 | h1
      · simp only [h0, ↓reduceIte]
        exact (WRunV.popBranch_bit (r := rpT2) (onE := .haltReject) (on0 := .nop)
          (on1 := .seq (wClear rpT1) (.seq (wClear rpT2) (.push rpLoop true)))
          hWst1 hWv' (Or.inl (hEqB.symm.trans h0))
          (by simp only [st1, regsK, slotSet, show rpT2 ≠ rpT1 by decide, ↓reduceIte, hPv, ← hEqB, h0])
          (by rw [hEqB.symm.trans h0, hEqNext]; simpa using WRunV.nop hO param (regsK (k + 1)))).weaken hB
      · have h10 : (1 : V) ≠ 0 := Arithmetic.one_ne_zero
        simp only [h1, h10, ↓reduceIte]
        exact (WRunV.popBranch_bit (r := rpT2) (onE := .haltReject)
          (on0 := .seq (wClear rpT1) (.seq (wClear rpT2) (.push rpLoop true))) (on1 := .nop)
          hWst1 hWv' (Or.inr (hEqB.symm.trans h1))
          (by simp only [st1, regsK, slotSet, show rpT2 ≠ rpT1 by decide, ↓reduceIte, hPv, ← hEqB, h1])
          (by rw [hEqB.symm.trans h1]; simpa [h10, hEqNext] using WRunV.nop hO param (regsK (k + 1)))).weaken hB
  constructor
  · intro hNeq
    have hex : ∃ k < L, znth u (L - (k + 1)) ≠ znth v (L - (k + 1)) := by
      by_contra hall; push Not at hall
      apply hNeq; apply word_ext huW hvW (hlu.trans hlv.symm); intro i hi
      rw [hlu] at hi
      have h1 := sub_add_self_of_le (lt_iff_succ_le.mp hi)
      have hkLt : L - (i + 1) < L := (lt_add_of_pos_right _
        (add_pos_of_nonneg_of_pos (Arithmetic.zero_le i) Arithmetic.zero_lt_one)).trans_eq h1
      have hsub : L - (L - (i + 1) + 1) = i := by
        have h2 : i + (L - (i + 1) + 1) = L :=
          (by ac_rfl : i + (L - (i + 1) + 1) = (L - (i + 1)) + (i + 1)).trans h1
        exact (add_left_inj (L - (i + 1) + 1)).mp
          ((sub_add_self_of_le (le_trans le_add_self (le_of_eq h2))).trans h2.symm)
      simpa [hsub] using hall (L - (i + 1)) hkLt
    obtain ⟨k0, hk0Lt, hDiff0⟩ := hex
    let φDiff : ArithmeticSemisentence 2 :=
      “k p. ∃ uV vV LV bu bv dL, !pi₁Def uV p ∧ !pi₂Def vV p ∧ !lhDef LV uV ∧
        k < LV ∧ !subDef dL LV (k + 1) ∧ !znthDef bu uV dL ∧ !znthDef bv vV dL ∧ bu ≠ bv”
    obtain ⟨kMin, _, ⟨hkMinLt, hDiffMin⟩, hMin⟩ :=
      ptm_least_le φDiff ⟪u, v⟫ (fun k => k < L ∧ znth u (L - (k + 1)) ≠ znth v (L - (k + 1)))
        (fun k => by ptm_evalb_simp [φDiff, hlu]) ⟨hk0Lt, hDiff0⟩
    obtain ⟨hWk, hTk2⟩ := hInv kMin (le_of_lt hkMinLt)
    obtain ⟨_, hWu', hbU, _, hPu⟩ := word_slice_peel huW (hlu.symm ▸ hkMinLt)
    obtain ⟨_, hWv', hbV, _, hPv⟩ := word_slice_peel hvW (hlv.symm ▸ hkMinLt)
    rw [hlu] at hWu' hbU hPu; rw [hlv] at hWv' hbV hPv
    let st1 := slotSet (regsK kMin) rpT1 (sliceWord u 0 (L - (kMin + 1)))
    have hWst1 : AllWords st1 := allWords_slotSet hWk hWu'
    have hTst1 : totLen st1 + 2 ≤ M := (add_le_add_left (totLen_slotSet_le_of_le (by
      simp only [regsK, slotSet, show rpT1 ≠ rpT2 by decide, ↓reduceIte, hPu, hWu'.1.lh_seqCons]
      exact le_self_add)) 2).trans hTk2
    let st2 := slotSet st1 rpT2 (sliceWord v 0 (L - (kMin + 1)))
    have hWst2 : AllWords st2 := allWords_slotSet hWst1 hWv'
    have hTst2 : totLen st2 + 2 ≤ M := (add_le_add_left (totLen_slotSet_le_of_le (by
      simp only [st1, regsK, slotSet, show rpT2 ≠ rpT1 by decide, ↓reduceIte, hPv, hWv'.1.lh_seqCons]
      exact le_self_add)) 2).trans hTst1
    have hClr : ∀ (r : Fin RPP) (s : Fin RPP → V), AllWords s → totLen s + 2 ≤ M →
        s r = sliceWord (if r = rpT1 then u else v) 0 (L - (kMin + 1)) →
        WRunV hO (wClear r) param s (slotSet s r 0) 0 ((L + 1) * wUnit RPP M) := fun r s hWs hTs hsr =>
      (wClear_runV hO r param s hWs).weaken (b2 := (L + 1) * wUnit RPP M) (by
        refine mul_le_mul_v (add_le_add_left ?_ 1) ?_
        · rw [hsr, sliceWord_lh]; exact le_self_add.trans (le_of_eq (sub_add_self_of_le (lt_iff_succ_le.mp hkMinLt)))
        · dsimp only [wUnit]
          exact add_le_add (add_le_add_left (Arithmetic.mul_le_mul_left (le_self_add.trans hTs)) _) (by norm_num))
    have hC1 := hClr rpT1 st2 hWst2 hTst2 (by simp [st2, st1, slotSet])
    let st3 := slotSet st2 rpT1 0
    have hWst3 : AllWords st3 := allWords_slotSet hWst2 word_zero
    have hTst3 : totLen st3 + 2 ≤ M := (add_le_add_left (totLen_slotSet_le_of_le (by simp)) 2).trans hTst2
    have hC2 := hClr rpT2 st3 hWst3 hTst3 (by simp [st3, st2, slotSet, show rpT2 ≠ rpT1 by decide])
    have hEqSt4 : slotSet st3 rpT2 0 = regs := by
      dsimp only [st3, st2, st1, regsK, s2, s1]
      rw [slotSet_comm (by decide : rpT1 ≠ rpT2), slotSet_same,
        slotSet_comm (by decide : rpT1 ≠ rpT2), slotSet_same, slotSet_same,
        slotSet_comm (by decide : rpT1 ≠ rpT2), slotSet_same, slotSet_same,
        slotSet_comm (by decide : rpT1 ≠ rpT2), slotSet_same,
        slotSet_eq_self hBlank.2.2.1, slotSet_eq_self hBlank.2.1]
    rw [hEqSt4] at hC2
    let stFlag := slotSet regs rpLoop (unaryWord 1)
    have hPFlag : WRunV hO (.push rpLoop true) param regs stFlag 0 (wUnit RPP M) := by
      have hEq : slotSet regs rpLoop (regs rpLoop ⁀' (if true then 1 else 0)) = stFlag := by
        simp [stFlag, hBlank.2.2.2, unaryWord_one]
      rw [← hEq]
      exact (WRunV.push hO rpLoop true param regs hW).weaken
        (pp_unit_bound (le_trans (by rw [two_mul]; exact le_self_add) (le_trans le_self_add (le_trans le_self_add hM))))
    have hWFlag : AllWords stFlag := allWords_slotSet hW (unaryWord_word _)
    have hTFlag : totLen stFlag ≤ M := by
      have h1 := totLen_slotSet_le_add regs rpLoop (unaryWord (1 : V)); rw [lh_unaryWord] at h1
      exact h1.trans (le_trans (add_le_add (by rw [two_mul]; exact le_self_add : totLen regs ≤ 2 * totLen regs)
        (by norm_num : (1 : V) ≤ 8))
        ((add_le_add_left (le_self_add (a := 2 * totLen regs) (b := 4 * L)) 8).trans hM))
    have hClearSeq := WRunV.seq_cont hC1 (WRunV.seq_cont hC2 hPFlag)
    have hDiffStep : WRunV hO (if znth u (L - (kMin + 1)) = 0
        then .popBranch rpT2 .haltReject .nop (.seq (wClear rpT1) (.seq (wClear rpT2) (.push rpLoop true)))
        else .popBranch rpT2 .haltReject (.seq (wClear rpT1) (.seq (wClear rpT2) (.push rpLoop true))) .nop)
        param st1 stFlag 0 ((2 * L + 4) * wUnit RPP M) := by
      refine WRunV.weaken ?_ (by
        calc (10 * totLen st1 + 10 * (RPP : V) + 6) +
              ((L + 1) * wUnit RPP M + ((L + 1) * wUnit RPP M + wUnit RPP M))
            ≤ wUnit RPP M + ((L + 1) * wUnit RPP M + ((L + 1) * wUnit RPP M + wUnit RPP M)) :=
              add_le_add_left (pp_unit_bound (le_self_add.trans hTst1)) _
          _ = (2 * L + 4) * wUnit RPP M := by
              rw [two_mul L, show (4 : V) = 1 + 1 + 1 + 1 by norm_num]
              simp only [add_mul, one_mul]; ac_rfl)
      have h10 : (1 : V) ≠ 0 := Arithmetic.one_ne_zero
      rcases hbU with hu0 | hu1 <;> rcases hbV with hv0 | hv1
      · exact absurd (hu0.trans hv0.symm) hDiffMin
      · simp only [hu0, ↓reduceIte]
        exact WRunV.popBranch_bit (onE := .haltReject) (on0 := .nop)
          (on1 := .seq (wClear rpT1) (.seq (wClear rpT2) (.push rpLoop true))) hWst1 hWv' (Or.inr hv1)
          (by simp only [st1, regsK, slotSet, show rpT2 ≠ rpT1 by decide, ↓reduceIte, hPv])
          (by simpa only [hv1, h10, ↓reduceIte] using hClearSeq)
      · simp only [hu1, h10, ↓reduceIte]
        exact WRunV.popBranch_bit (onE := .haltReject)
          (on0 := .seq (wClear rpT1) (.seq (wClear rpT2) (.push rpLoop true))) (on1 := .nop) hWst1 hWv' (Or.inl hv0)
          (by simp only [st1, regsK, slotSet, show rpT2 ≠ rpT1 by decide, ↓reduceIte, hPv])
          (by simpa only [hv0, ↓reduceIte] using hClearSeq)
      · exact absurd (hu1.trans hv1.symm) hDiffMin
    have hEndEmpty := (WRunV.whilePop_empty hO rpT1
      (.popBranch rpT2 .haltReject .nop (.seq (wClear rpT1) (.seq (wClear rpT2) (.push rpLoop true))))
      (.popBranch rpT2 .haltReject (.seq (wClear rpT1) (.seq (wClear rpT2) (.push rpLoop true))) .nop)
      param stFlag hWFlag
      (by simp [stFlag, slotSet, hBlank.2.1])).weaken (pp_unit_bound hTFlag)
    have hEnd := WRunV.whilePop_step_cont hWk hWu' hbU
      (by simp only [regsK, slotSet, show rpT1 ≠ rpT2 by decide, ↓reduceIte, hPu]) hDiffStep hEndEmpty
    have hLoop := WRunV.whilePop_ind StepDef ⟪packRegs RPP s2, ⟪⟪u, v⟫, ⟪L, 3 * wUnit RPP M⟫⟫⟫ regsK BK hStepDef
      (fun k hk => hMatchStep k (lt_trans hk hkMinLt) (by
        by_contra hne; exact hMin k hk ⟨lt_trans hk hkMinLt, hne⟩)) hEnd
    rw [hR0] at hLoop
    have hPopFlag : WRunV hO (.popBranch rpLoop .haltReject .nop .nop) param stFlag regs 0 (2 * wUnit RPP M) := by
      have hEq : slotSet stFlag rpLoop 0 = regs := by
        dsimp only [stFlag]; rw [slotSet_same, slotSet_eq_self hBlank.2.2.2]
      exact (WRunV.popBranch_bit (onE := .haltReject) (on0 := .nop) (on1 := .nop) hWFlag word_zero (Or.inr rfl)
        (by simp [stFlag, slotSet, unaryWord_one])
        (by rw [hEq]; simpa [Arithmetic.one_ne_zero] using WRunV.nop hO param regs)).weaken
        (by rw [two_mul]; exact add_le_add (pp_unit_bound hTFlag) (one_le_wUnit RPP M))
    refine (WRunV.seq_cont hCopyU (WRunV.seq_cont hCopyV (WRunV.seq_cont hLoop hPopFlag))).weaken ?_
    have hkLeL : kMin ≤ L := le_of_lt hkMinLt
    calc (L + 2) * (5 * wUnit RPP M) + ((L + 2) * (5 * wUnit RPP M) +
          ((BK kMin + (((10 * totLen (regsK kMin) + 10 * (RPP : V) + 6) + (2 * L + 4) * wUnit RPP M) + wUnit RPP M)) +
            2 * wUnit RPP M))
        ≤ (L + 2) * (5 * wUnit RPP M) + ((L + 2) * (5 * wUnit RPP M) +
            ((L * (3 * wUnit RPP M) + ((wUnit RPP M + (2 * L + 4) * wUnit RPP M) + wUnit RPP M)) +
              2 * wUnit RPP M)) :=
          add_le_add_right (add_le_add_right (add_le_add_left (add_le_add
            (Arithmetic.mul_le_mul_right hkLeL)
            (add_le_add_left (add_le_add_left (pp_unit_bound (le_self_add.trans hTk2)) _) _)) _) _) _
      _ = (15 * L + 28) * wUnit RPP M := by
          rw [← mul_assoc (L + 2) 5, ← mul_assoc L 3, mul_comm L 3, add_mul L 2, mul_comm L 5,
            show (2 : V) * 5 = 10 by norm_num]
          have h1 : (5 * L + 10) * wUnit RPP M + ((5 * L + 10) * wUnit RPP M +
              ((3 * L * wUnit RPP M + ((wUnit RPP M + (2 * L + 4) * wUnit RPP M) + wUnit RPP M)) + 2 * wUnit RPP M)) =
              (5 * L + 10 + (5 * L + 10 + (3 * L + (1 + (2 * L + 4) + 1) + 2))) * wUnit RPP M := by
            simp only [add_mul, one_mul]
          rw [h1]; congr 1
          calc 5 * L + 10 + (5 * L + 10 + (3 * L + (1 + (2 * L + 4) + 1) + 2))
              = (5 + 5 + 3 + 2) * L + (10 + 10 + 1 + 4 + 1 + 2) := by simp only [add_mul]; ac_rfl
            _ = 15 * L + 28 := by norm_num
      _ ≤ (24 * L + 96) * wUnit RPP M :=
          Arithmetic.mul_le_mul_right (add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num))
      _ = (4 * L + 16) * (6 * wUnit RPP M) := by
          rw [← mul_assoc]; congr 1
          rw [add_mul, mul_comm (4 * L) 6, ← mul_assoc 6 4]; norm_num
  · intro hEqUV
    obtain ⟨hWL, hTL2⟩ := hInv L (le_refl L)
    have hEqEnd : regsK L = regs := by
      dsimp only [regsK, s2, s1]
      rw [Arithmetic.sub_self, sliceWord_zero, sliceWord_zero,
        slotSet_comm (by decide : rpT1 ≠ rpT2), slotSet_same,
        slotSet_comm (by decide : rpT1 ≠ rpT2), slotSet_same,
        slotSet_eq_self hBlank.2.2.1, slotSet_eq_self hBlank.2.1]
    have hEnd := (WRunV.whilePop_empty hO rpT1
      (.popBranch rpT2 .haltReject .nop (.seq (wClear rpT1) (.seq (wClear rpT2) (.push rpLoop true))))
      (.popBranch rpT2 .haltReject (.seq (wClear rpT1) (.seq (wClear rpT2) (.push rpLoop true))) .nop)
      param (regsK L) hWL
      (by simp [regsK, slotSet, Arithmetic.sub_self])).weaken (pp_unit_bound (le_self_add.trans hTL2))
    have hLoop := WRunV.whilePop_ind StepDef ⟪packRegs RPP s2, ⟪⟪u, v⟫, ⟪L, 3 * wUnit RPP M⟫⟫⟫ regsK BK hStepDef
      (fun k hk => hMatchStep k hk (by rw [hEqUV])) hEnd
    rw [hR0, hEqEnd] at hLoop
    have hRej := (WRunV.popBranch_empty (r := rpLoop) (on0 := .nop) (on1 := .nop) hW hBlank.2.2.2
      (WRunV.haltReject hO param regs)).weaken
      (b2 := 2 * wUnit RPP M) (by
        rw [two_mul]
        exact add_le_add (pp_unit_bound (le_trans (by rw [two_mul]; exact le_self_add)
          (le_trans le_self_add (le_trans le_self_add hM)))) (one_le_wUnit RPP M))
    refine ⟨regs, (WRunV.seq_cont hCopyU (WRunV.seq_cont hCopyV (WRunV.seq_cont hLoop hRej))).weaken ?_⟩
    calc (L + 2) * (5 * wUnit RPP M) + ((L + 2) * (5 * wUnit RPP M) + ((BK L + wUnit RPP M) + 2 * wUnit RPP M))
        = (13 * L + 23) * wUnit RPP M := by
          dsimp only [BK]
          rw [← mul_assoc (L + 2) 5, ← mul_assoc L 3, mul_comm L 3, add_mul L 2, mul_comm L 5,
            show (2 : V) * 5 = 10 by norm_num]
          have h1 : (5 * L + 10) * wUnit RPP M + ((5 * L + 10) * wUnit RPP M +
              ((3 * L * wUnit RPP M + wUnit RPP M) + 2 * wUnit RPP M)) =
              (5 * L + 10 + (5 * L + 10 + (3 * L + 1 + 2))) * wUnit RPP M := by
            simp only [add_mul, one_mul]
          rw [h1]; congr 1
          calc 5 * L + 10 + (5 * L + 10 + (3 * L + 1 + 2))
              = (5 + 5 + 3) * L + (10 + 10 + 1 + 2) := by simp only [add_mul]; ac_rfl
            _ = 13 * L + 23 := by norm_num
      _ ≤ (24 * L + 96) * wUnit RPP M :=
          Arithmetic.mul_le_mul_right (add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num))
      _ = (4 * L + 16) * (6 * wUnit RPP M) := by
          rw [← mul_assoc]; congr 1
          rw [add_mul, mul_comm (4 * L) 6, ← mul_assoc 6 4]; norm_num

private theorem wPPQueryOne_runV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {argReg : Fin RPP}
    (hArg : argReg = rpU ∨ argReg = rpV) (param : V) (regs : Fin RPP → V) (i arg N M : V)
    (hW : AllWords regs) (hi : regs rpI = unaryWord i) (harg : regs argReg = arg)
    (hq0 : regs rpQ = 0) (ht2 : regs rpT2 = 0)
    (hiN : i ≤ N) (hargL : lh arg = N + 1) (hM : 2 * totLen regs + 4 * N + 8 ≤ M) :
    WRunV hO (wPPQueryOne argReg) param regs
      (slotSet regs rpQ (concatWord (unaryWord i ⁀' 0) arg)) 0 ((2 * N + 6) * (5 * wUnit RPP M)) := by
  ptm_fast_pa V
  have hArgNeQ : argReg ≠ rpQ := by rcases hArg with rfl | rfl <;> decide
  have hArgNeT2 : argReg ≠ rpT2 := by rcases hArg with rfl | rfl <;> decide
  have hargW : Word arg := harg ▸ hW argReg
  have hC1 := (wCopy_runV hO (src := rpI) (dst := rpQ) (tmp := rpT2) (by decide) (by decide) (by decide)
    param regs hW ht2).weaken (b2 := (N + 2) * (5 * wUnit RPP M)) (by
      rw [hq0, show lh (0 : V) = 0 by simp, zero_add, hi, lh_unaryWord]
      exact mul_le_mul_v (add_le_add_left hiN 2) (Arithmetic.mul_le_mul_left (wUnit_mono
        (le_trans le_self_add (le_trans le_self_add hM)))))
  let s1 := slotSet regs rpQ (unaryWord i)
  rw [hi] at hC1
  have hW1 : AllWords s1 := allWords_slotSet hW (unaryWord_word _)
  have hT1 : totLen s1 ≤ totLen regs + N := by
    have h := totLen_slotSet_le_add regs rpQ (unaryWord i); rw [lh_unaryWord] at h
    exact h.trans (add_le_add_right hiN _)
  have hP0 := (WRunV.push hO rpQ false param s1 hW1).weaken (b2 := wUnit RPP M) (pp_unit_bound (by
    calc totLen s1 ≤ totLen regs + N := hT1
      _ ≤ 2 * totLen regs + 4 * N := add_le_add (by rw [two_mul]; exact le_self_add)
            (by rw [show (4 : V) = 1 + 3 by norm_num, add_mul, one_mul]; exact le_self_add)
      _ ≤ 2 * totLen regs + 4 * N + 8 := le_self_add
      _ ≤ M := hM))
  let s2 := slotSet regs rpQ (unaryWord i ⁀' 0)
  have hEq2 : slotSet s1 rpQ (s1 rpQ ⁀' (if false then 1 else 0)) = s2 := by
    dsimp only [s2, s1]; rw [slotSet_same]; simp only [slotSet, Bool.false_eq_true, ↓reduceIte]
  rw [hEq2] at hP0
  have hW2 : AllWords s2 := allWords_slotSet hW ((unaryWord_word i).append (by norm_num))
  have hT2 : totLen s2 ≤ totLen regs + N + 1 := by
    have h := totLen_slotSet_le_add regs rpQ (unaryWord i ⁀' 0)
    rw [(unaryWord_word i).1.lh_seqCons, lh_unaryWord, ← add_assoc] at h
    exact h.trans (add_le_add_left (add_le_add_right hiN _) 1)
  have hApp := (wAppendCopy_runV hO (src := argReg) (dst := rpQ) (tmp := rpT2) hArgNeQ hArgNeT2 (by decide)
    param s2 hW2 (by simp [s2, slotSet, ht2])).weaken (b2 := (N + 2) * (5 * wUnit RPP M)) (by
      simp only [s2, slotSet, hArgNeQ, ↓reduceIte, harg, hargL]
      refine mul_le_mul_v (by rw [add_assoc]; norm_num) (Arithmetic.mul_le_mul_left (wUnit_mono ?_))
      calc 2 * totLen s2 ≤ 2 * (totLen regs + N + 1) := Arithmetic.mul_le_mul_left hT2
        _ = 2 * totLen regs + 2 * N + 2 := by rw [mul_add, mul_add, mul_one]
        _ ≤ 2 * totLen regs + 4 * N + 8 :=
          add_le_add (add_le_add_right (Arithmetic.mul_le_mul_right (by norm_num)) _) (by norm_num)
        _ ≤ M := hM)
  have hEq3 : slotSet s2 rpQ (concatWord (s2 rpQ) (s2 argReg)) =
      slotSet regs rpQ (concatWord (unaryWord i ⁀' 0) arg) := by
    dsimp only [s2]; rw [slotSet_same]
    simp only [slotSet, hArgNeQ, ↓reduceIte, harg]
  rw [hEq3] at hApp
  refine (WRunV.seq_cont hC1 (WRunV.seq_cont hP0 hApp)).weaken ?_
  calc (N + 2) * (5 * wUnit RPP M) + (wUnit RPP M + (N + 2) * (5 * wUnit RPP M))
      ≤ (N + 2) * (5 * wUnit RPP M) + (5 * wUnit RPP M + (N + 2) * (5 * wUnit RPP M)) :=
        add_le_add_right (add_le_add_left
          (by rw [show (5 : V) = 1 + 4 by norm_num, add_mul, one_mul]; exact le_self_add) _) _
    _ = (2 * N + 5) * (5 * wUnit RPP M) := by
        have h1 : (N + 2) + (1 + (N + 2)) = 2 * N + 5 := by rw [two_mul N, show (5 : V) = 2 + 1 + 2 by norm_num]; ac_rfl
        rw [← h1, add_mul (N + 2), add_mul 1, one_mul]
    _ ≤ (2 * N + 6) * (5 * wUnit RPP M) := Arithmetic.mul_le_mul_right (add_le_add_right (by norm_num) _)

private theorem wPPQueryLoop_runV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (param : V) (regs : Fin RPP → V) (N u v M : V)
    (hW : AllWords regs) (hN : regs rpN = unaryWord N) (hu : regs rpU = u) (hv : regs rpV = v)
    (hlu : lh u = N + 1) (hlv : lh v = N + 1)
    (hBlank : regs rpI = 0 ∧ regs rpQ = 0 ∧ regs rpT1 = 0 ∧ regs rpT2 = 0)
    (hM : 2 * totLen regs + 12 * N + 24 ≤ M) :
    ((∀ i < N, (OVal param (concatWord (unaryWord i ⁀' 0) u) = 1 ↔ OVal param (concatWord (unaryWord i ⁀' 0) v) = 1)) →
      ∃ regsEnd, AllWords regsEnd ∧
        WRunV hO wPPQueryLoop param regs regsEnd 0 ((N + 2) * ((6 * N + 24) * (5 * wUnit RPP M)))) ∧
    ((∃ i < N, ¬(OVal param (concatWord (unaryWord i ⁀' 0) u) = 1 ↔ OVal param (concatWord (unaryWord i ⁀' 0) v) = 1)) →
      ∃ regsEnd, WRunV hO wPPQueryLoop param regs regsEnd 2 ((N + 2) * ((6 * N + 24) * (5 * wUnit RPP M)))) := by
  ptm_fast_pa V
  have hCopyN := (wCopy_runV hO (src := rpN) (dst := rpT1) (tmp := rpT2) (by decide) (by decide) (by decide)
    param regs hW hBlank.2.2.2).weaken (b2 := (N + 2) * (5 * wUnit RPP M)) (by
      rw [hBlank.2.2.1, show lh (0 : V) = 0 by simp, zero_add, hN, lh_unaryWord]
      exact Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left (wUnit_mono
        (le_trans le_self_add (le_trans le_self_add hM)))))
  let s0 := slotSet regs rpT1 (unaryWord N)
  rw [hN] at hCopyN
  let regsK : V → Fin RPP → V := fun k =>
    slotSet (slotSet regs rpT1 (unaryWord (N - k))) rpI (unaryWord k)
  let BStep : V := (6 * N + 24) * (5 * wUnit RPP M)
  let BK : V → V := fun k => k * BStep
  let SetsDef : ArithmeticSemisentence 4 :=
    “s2 r0 uRem uK. ∃ s1, !(vecSetDef RPP rpT1).val s1 r0 uRem ∧ !(vecSetDef RPP rpI).val s2 s1 uK”
  let StepDef : ArithmeticSemisentence 3 :=
    “out k pV. ∃ r0 NV bS uRem uK s2 c1 dN,
      !pi₁Def r0 pV ∧ !pi₂Def c1 pV ∧ !pi₁Def NV c1 ∧ !pi₂Def bS c1 ∧
      !subDef dN NV k ∧ !unaryWordDef.val uRem dN ∧ !unaryWordDef.val uK k ∧
      !SetsDef s2 r0 uRem uK ∧ !pairDef out s2 (k * bS)”
  have hSets : ∀ s2 r0 uRem uK : V, SetsDef.Evalb ![s2, r0, uRem, uK] ↔
      s2 = packRegs RPP (slotSet (slotSet (unpackRegs RPP r0) rpT1 uRem) rpI uK) := by
    intro s2 r0 uRem uK; ptm_evalb_simp [SetsDef, vecSetDef_eval, unpackRegs_packRegs]
  have hStepDef : ∀ k out : V, StepDef.Evalb ![out, k, ⟪packRegs RPP regs, ⟪N, BStep⟫⟫] ↔
      out = ⟪packRegs RPP (regsK k), BK k⟫ := fun k out => by
    ptm_evalb_simp [StepDef, hSets, unpackRegs_packRegs, regsK, BK]
  have hR0 : regsK 0 = s0 := by
    funext j; by_cases h1 : j = rpI
    · rw [h1]; simp [regsK, s0, slotSet, hBlank.1]
    · simp [regsK, s0, slotSet, h1]
  have hInv : ∀ k : V, k ≤ N → AllWords (regsK k) ∧ 2 * totLen (regsK k) + 8 * N + 16 ≤ M := fun k hk => by
    refine ⟨allWords_slotSet (allWords_slotSet hW (unaryWord_word _)) (unaryWord_word _), ?_⟩
    have h1 := totLen_slotSet_le_add regs rpT1 (unaryWord (N - k))
    have h2 := totLen_slotSet_le_add (slotSet regs rpT1 (unaryWord (N - k))) rpI (unaryWord k)
    rw [lh_unaryWord] at h1 h2
    have hTk : totLen (regsK k) ≤ totLen regs + N :=
      (h2.trans (add_le_add_left h1 k)).trans_eq (by rw [add_assoc, sub_add_self_of_le hk])
    calc 2 * totLen (regsK k) + 8 * N + 16 ≤ 2 * (totLen regs + N) + 8 * N + 16 :=
          add_le_add_left (add_le_add_left (Arithmetic.mul_le_mul_left hTk) _) 16
      _ = 2 * totLen regs + 10 * N + 16 := by rw [mul_add, show (10 : V) = 2 + 8 by norm_num, add_mul]; ac_rfl
      _ ≤ 2 * totLen regs + 12 * N + 24 :=
          add_le_add (add_le_add_right (Arithmetic.mul_le_mul_right (by norm_num)) _) (by norm_num)
      _ ≤ M := hM
  have hBodyStep : ∀ k : V, k < N →
      let stPop := slotSet (regsK k) rpT1 (unaryWord (N - (k + 1)))
      let qu := concatWord (unaryWord k ⁀' 0) u
      let qv := concatWord (unaryWord k ⁀' 0) v
      ((OVal param qu = 1 ↔ OVal param qv = 1) →
        WRunV hO (.seq (wPPQueryOne rpU) (.seq (.queryBranch rpQ
            (.seq (wClear rpQ) (.seq (wPPQueryOne rpV) (.seq (.queryBranch rpQ .nop .haltReject) (wClear rpQ))))
            (.seq (wClear rpQ) (.seq (wPPQueryOne rpV) (.seq (.queryBranch rpQ .haltReject .nop) (wClear rpQ)))))
          (.push rpI true))) param stPop (regsK (k + 1)) 0 ((6 * N + 22) * (5 * wUnit RPP M))) ∧
      (¬(OVal param qu = 1 ↔ OVal param qv = 1) → ∃ regsEnd,
        WRunV hO (.seq (wPPQueryOne rpU) (.seq (.queryBranch rpQ
            (.seq (wClear rpQ) (.seq (wPPQueryOne rpV) (.seq (.queryBranch rpQ .nop .haltReject) (wClear rpQ))))
            (.seq (wClear rpQ) (.seq (wPPQueryOne rpV) (.seq (.queryBranch rpQ .haltReject .nop) (wClear rpQ)))))
          (.push rpI true))) param stPop regsEnd 2 ((6 * N + 22) * (5 * wUnit RPP M))) := fun k hk => by
    intro stPop qu qv
    obtain ⟨hWk, hTkM⟩ := hInv k (le_of_lt hk)
    have hWpop : AllWords stPop := allWords_slotSet hWk (unaryWord_word _)
    have hTpopM : 2 * totLen stPop + 8 * N + 16 ≤ M := by
      have hSub : N - k = (N - (k + 1)) + 1 := sub_add_one_pred hk
      have hLe : totLen stPop ≤ totLen (regsK k) := totLen_slotSet_le_of_le (by
        simp only [regsK, slotSet, show rpT1 ≠ rpI by decide, ↓reduceIte, hSub, unaryWord_succ,
          lh_unaryWord, (unaryWord_word _).1.lh_seqCons]; exact le_self_add)
      exact (add_le_add_left (add_le_add_left (Arithmetic.mul_le_mul_left hLe) _) 16).trans hTkM
    have hTpopLe : totLen stPop ≤ M := by
      have h1 : totLen stPop ≤ 2 * totLen stPop := by rw [two_mul]; exact le_self_add
      exact h1.trans (le_self_add.trans (le_self_add.trans hTpopM))
    have hClrQ : ∀ q : V, Word q → lh q ≤ 2 * N + 2 →
        let sq := slotSet stPop rpQ q
        AllWords sq ∧ totLen sq ≤ M ∧
          WRunV hO (wClear rpQ) param sq stPop 0 ((2 * N + 3) * wUnit RPP M) := fun q hWq hLq => by
      intro sq
      have hWsq : AllWords sq := allWords_slotSet hWpop hWq
      have hTsq : totLen sq ≤ M := by
        have h := (totLen_slotSet_le_add stPop rpQ q).trans (add_le_add_right hLq _)
        calc totLen sq ≤ totLen stPop + (2 * N + 2) := h
          _ ≤ 2 * totLen stPop + 8 * N + 16 := by
              have hA : totLen stPop ≤ 2 * totLen stPop := by rw [two_mul]; exact le_self_add
              have hB : 2 * N + 2 ≤ 8 * N + 16 :=
                add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num)
              exact (add_le_add hA hB).trans (le_of_eq (by ac_rfl))
          _ ≤ M := hTpopM
      have hClr := (wClear_runV hO rpQ param sq hWsq).weaken (b2 := (2 * N + 3) * wUnit RPP M) (by
        have hq : sq rpQ = q := by simp [sq, slotSet]
        have hL3 : lh q + 1 ≤ 2 * N + 3 := by
          calc lh q + 1 ≤ (2 * N + 2) + 1 := add_le_add_left hLq 1
            _ = 2 * N + 3 := by rw [add_assoc]; norm_num
        rw [hq]; refine mul_le_mul_v hL3 ?_
        dsimp only [wUnit]
        exact add_le_add (add_le_add_left (Arithmetic.mul_le_mul_left hTsq) _) (by norm_num))
      have hClrEq : slotSet sq rpQ 0 = stPop := by
        dsimp only [sq]; rw [slotSet_same]
        exact slotSet_eq_self (by simp [stPop, regsK, slotSet, hBlank.2.1])
      rw [hClrEq] at hClr
      exact ⟨hWsq, hTsq, hClr⟩
    have hQOne : ∀ {argReg : Fin RPP} (hArg : argReg = rpU ∨ argReg = rpV) {a : V},
        regs argReg = a → lh a = N + 1 →
        let q := concatWord (unaryWord k ⁀' 0) a
        lh q ≤ 2 * N + 2 ∧
          WRunV hO (wPPQueryOne argReg) param stPop (slotSet stPop rpQ q) 0 ((2 * N + 6) * (5 * wUnit RPP M)) :=
      fun {argReg} hArg {a} ha hla => by
      intro q
      have hLq : lh q ≤ 2 * N + 2 := by
        dsimp only [q]
        rw [concatWord_lh, length_of_word ((unaryWord_word k).append (by norm_num)),
          length_of_word (ha ▸ hW argReg), (unaryWord_word k).1.lh_seqCons, lh_unaryWord, hla]
        exact (add_le_add_left (add_le_add_left (le_of_lt hk) 1) _).trans_eq
          (by rw [two_mul, show (2 : V) = 1 + 1 by norm_num]; ac_rfl)
      have hNe : argReg ≠ rpI ∧ argReg ≠ rpT1 := by rcases hArg with rfl | rfl <;> decide
      have hRun := wPPQueryOne_runV hO hArg param stPop k a N M hWpop
        (by simp [stPop, regsK, slotSet])
        (by simp [stPop, regsK, slotSet, hNe.1, hNe.2, ha])
        (by simp [stPop, regsK, slotSet, hBlank.2.1])
        (by simp [stPop, regsK, slotSet, hBlank.2.2.2])
        (le_of_lt hk) hla
        ((add_le_add (add_le_add_right (Arithmetic.mul_le_mul_right (by norm_num)) _) (by norm_num)).trans hTpopM)
      exact ⟨hLq, hRun⟩
    obtain ⟨hLqu, hQU⟩ := hQOne (Or.inl rfl) hu hlu
    let sqU := slotSet stPop rpQ qu
    change WRunV hO (wPPQueryOne rpU) param stPop sqU 0 ((2 * N + 6) * (5 * wUnit RPP M)) at hQU
    obtain ⟨hWqu, hTqu, hClrU⟩ := hClrQ qu (concatWord_word _ _) hLqu
    obtain ⟨hLqv, hQV⟩ := hQOne (Or.inr rfl) hv hlv
    let sqV := slotSet stPop rpQ qv
    change WRunV hO (wPPQueryOne rpV) param stPop sqV 0 ((2 * N + 6) * (5 * wUnit RPP M)) at hQV
    obtain ⟨hWqv, hTqv, hClrV⟩ := hClrQ qv (concatWord_word _ _) hLqv
    have hPushI : WRunV hO (.push rpI true) param stPop (regsK (k + 1)) 0 (wUnit RPP M) := by
      have hEq : slotSet stPop rpI (stPop rpI ⁀' (if true then 1 else 0)) = regsK (k + 1) := by
        dsimp only [stPop, regsK]
        rw [slotSet_comm (by decide : rpI ≠ rpT1), slotSet_same, slotSet_same]
        simp only [slotSet, show rpI ≠ rpT1 by decide, ↓reduceIte, unaryWord_succ]
      rw [← hEq]; exact (WRunV.push hO rpI true param stPop hWpop).weaken (pp_unit_bound hTpopLe)
    have hSumLe : (2 * N + 6) * (5 * wUnit RPP M) +
        (((9 * totLen sqU + 4 * (RPP : V) + 9) + ((2 * N + 3) * wUnit RPP M +
          ((2 * N + 6) * (5 * wUnit RPP M) +
            (((9 * totLen sqV + 4 * (RPP : V) + 9) + 1) + (2 * N + 3) * wUnit RPP M)))) +
        wUnit RPP M) ≤ (6 * N + 22) * (5 * wUnit RPP M) := by
      have h1U : 9 * totLen sqU + 4 * (RPP : V) + 9 ≤ wUnit RPP M := pp_query_bound hTqu
      have h1V : (9 * totLen sqV + 4 * (RPP : V) + 9) + 1 ≤ 2 * wUnit RPP M := by
        rw [two_mul]; exact add_le_add (pp_query_bound hTqv) (one_le_wUnit RPP M)
      calc _ ≤ (2 * N + 6) * (5 * wUnit RPP M) +
            ((wUnit RPP M + ((2 * N + 3) * wUnit RPP M +
              ((2 * N + 6) * (5 * wUnit RPP M) + (2 * wUnit RPP M + (2 * N + 3) * wUnit RPP M)))) + wUnit RPP M) :=
            add_le_add_right (add_le_add_left (add_le_add h1U
              (add_le_add_right (add_le_add_right (add_le_add_left h1V _) _) _)) _) _
        _ = (24 * N + 70) * wUnit RPP M := by
            rw [← mul_assoc (2 * N + 6) 5, add_mul (2 * N) 6, mul_comm (2 * N) 5, ← mul_assoc 5 2,
              show (5 : V) * 2 = 10 by norm_num, show (6 : V) * 5 = 30 by norm_num]
            have hA : (10 * N + 30) * wUnit RPP M + ((wUnit RPP M + ((2 * N + 3) * wUnit RPP M +
                ((10 * N + 30) * wUnit RPP M + (2 * wUnit RPP M + (2 * N + 3) * wUnit RPP M)))) + wUnit RPP M) =
                (10 * N + 30 + (1 + (2 * N + 3 + (10 * N + 30 + (2 + (2 * N + 3))))) + 1) * wUnit RPP M := by
              simp only [add_mul, one_mul]; ac_rfl
            rw [hA]; congr 1
            rw [show (24 : V) = 10 + 2 + 10 + 2 by norm_num, add_mul, add_mul, add_mul,
              show (70 : V) = 30 + 1 + 3 + 30 + 2 + 3 + 1 by norm_num]; ac_rfl
        _ ≤ (6 * N + 22) * (5 * wUnit RPP M) := by
            rw [← mul_assoc (6 * N + 22) 5, add_mul (6 * N) 22, mul_comm (6 * N) 5, ← mul_assoc 5 6,
              show (5 : V) * 6 = 30 by norm_num, show (22 : V) * 5 = 110 by norm_num]
            exact Arithmetic.mul_le_mul_right (add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num))
    constructor
    · intro hAgree
      have hQVBr : WRunV hO (if OVal param qu = 1 then .queryBranch rpQ .haltReject .nop
          else .queryBranch rpQ .nop .haltReject) param sqV sqV 0 ((9 * totLen sqV + 4 * (RPP : V) + 9) + 1) := by
        by_cases hu1 : OVal param qu = 1 <;> simp only [hu1, ↓reduceIte]
        · exact WRunV.queryBranch hWqv (by
            simp only [sqV, slotSet, hAgree.mp hu1, ↓reduceIte]; exact WRunV.nop hO param _)
        · exact WRunV.queryBranch hWqv (by
            simp only [sqV, slotSet, eq_false (fun h => hu1 (hAgree.mpr h)), ↓reduceIte]; exact WRunV.nop hO param _)
      have hBr : WRunV hO (.queryBranch rpQ
          (.seq (wClear rpQ) (.seq (wPPQueryOne rpV) (.seq (.queryBranch rpQ .nop .haltReject) (wClear rpQ))))
          (.seq (wClear rpQ) (.seq (wPPQueryOne rpV) (.seq (.queryBranch rpQ .haltReject .nop) (wClear rpQ)))))
          param sqU stPop 0 _ :=
        WRunV.queryBranch hWqu (by
          by_cases hu1 : OVal param qu = 1 <;>
            simp only [sqU, slotSet, hu1, ↓reduceIte] at hQVBr ⊢ <;>
            exact WRunV.seq_cont hClrU (WRunV.seq_cont hQV (WRunV.seq_cont hQVBr hClrV)))
      exact (WRunV.seq_cont hQU (WRunV.seq_cont hBr hPushI)).weaken hSumLe
    · intro hDis
      have hQVBr : WRunV hO (if OVal param qu = 1 then .queryBranch rpQ .haltReject .nop
          else .queryBranch rpQ .nop .haltReject) param sqV sqV 2 ((9 * totLen sqV + 4 * (RPP : V) + 9) + 1) := by
        by_cases hu1 : OVal param qu = 1
        · have hv0 : OVal param qv ≠ 1 := fun hv1 => hDis ⟨fun _ => hv1, fun _ => hu1⟩
          simp only [hu1, ↓reduceIte]
          exact WRunV.queryBranch hWqv (by
            simp only [sqV, slotSet, hv0, ↓reduceIte]; exact WRunV.haltReject hO param _)
        · have hv1 : OVal param qv = 1 := by
            by_contra hv0; exact hDis ⟨fun h => absurd h hu1, fun h => absurd h hv0⟩
          simp only [hu1, ↓reduceIte]
          exact WRunV.queryBranch hWqv (by
            simp only [sqV, slotSet, hv1, ↓reduceIte]; exact WRunV.haltReject hO param _)
      have hBr : WRunV hO (.queryBranch rpQ
          (.seq (wClear rpQ) (.seq (wPPQueryOne rpV) (.seq (.queryBranch rpQ .nop .haltReject) (wClear rpQ))))
          (.seq (wClear rpQ) (.seq (wPPQueryOne rpV) (.seq (.queryBranch rpQ .haltReject .nop) (wClear rpQ)))))
          param sqU sqV 2 _ :=
        WRunV.queryBranch hWqu (by
          by_cases hu1 : OVal param qu = 1 <;>
            simp only [sqU, slotSet, hu1, ↓reduceIte] at hQVBr ⊢ <;>
            exact WRunV.seq_cont hClrU (WRunV.seq_cont hQV (WRunV.seq_halt (by decide) hQVBr)))
      refine ⟨sqV, (WRunV.seq_cont hQU (WRunV.seq_halt (by decide) hBr)).weaken ?_⟩
      refine le_trans ?_ hSumLe
      exact add_le_add_right
        (le_trans (add_le_add_right (add_le_add_right (add_le_add_right le_self_add _) _) _) le_self_add) _
  have hStepB : ∀ k : V, totLen (regsK k) ≤ M →
      (10 * totLen (regsK k) + 10 * (RPP : V) + 6) + (6 * N + 22) * (5 * wUnit RPP M) ≤ BStep := fun k hkLe => by
    have hWLe10 : wUnit RPP M ≤ 2 * (5 * wUnit RPP M) :=
      ((one_mul _).symm.trans_le (Arithmetic.mul_le_mul_right (by norm_num : (1 : V) ≤ 10))).trans_eq
        (by rw [← mul_assoc]; norm_num)
    dsimp only [BStep]
    exact (add_le_add_left ((pp_unit_bound hkLe).trans hWLe10) _).trans_eq (by
      rw [← add_mul]; congr 1; rw [show (24 : V) = 22 + 2 by norm_num]; ac_rfl)
  have hTkM : ∀ k, k ≤ N → totLen (regsK k) ≤ M := fun k hk =>
    (by rw [two_mul]; exact le_self_add : totLen (regsK k) ≤ 2 * totLen (regsK k)).trans
      (le_self_add.trans (le_self_add.trans (hInv k hk).2))
  have hIterStep : ∀ k : V, k < N →
      (OVal param (concatWord (unaryWord k ⁀' 0) u) = 1 ↔ OVal param (concatWord (unaryWord k ⁀' 0) v) = 1) →
      ∃ w' b dB : V, AllWords (regsK k) ∧ Word w' ∧ (b = 0 ∨ b = 1) ∧ regsK k rpT1 = w' ⁀' b ∧
        BK k + ((10 * totLen (regsK k) + 10 * (RPP : V) + 6) + dB) ≤ BK (k + 1) ∧
        WRunV hO (if b = 0 then .nop else _) param (slotSet (regsK k) rpT1 w') (regsK (k + 1)) 0 dB :=
    fun k hk hAg => by
      obtain ⟨hWk, _⟩ := hInv k (le_of_lt hk)
      refine ⟨unaryWord (N - (k + 1)), 1, (6 * N + 22) * (5 * wUnit RPP M), hWk, unaryWord_word _, Or.inr rfl,
        by simp only [regsK, slotSet, show rpT1 ≠ rpI by decide, ↓reduceIte, sub_add_one_pred hk, unaryWord_succ],
        by dsimp only [BK]; rw [add_mul k 1, one_mul]; exact add_le_add_right (hStepB k (hTkM k (le_of_lt hk))) _,
        by simpa [Arithmetic.one_ne_zero] using (hBodyStep k hk).1 hAg⟩
  have hCopyLe : (N + 2) * (5 * wUnit RPP M) ≤ BStep := Arithmetic.mul_le_mul_right
    (add_le_add (by rw [show (6 : V) = 1 + 5 by norm_num, add_mul, one_mul]; exact le_self_add) (by norm_num))
  constructor
  · intro hAll
    obtain ⟨hWN, _⟩ := hInv N (le_refl N)
    have hEnd := (WRunV.whilePop_empty hO rpT1 .nop
      (.seq (wPPQueryOne rpU)
        (.seq (.queryBranch rpQ
          (.seq (wClear rpQ) (.seq (wPPQueryOne rpV) (.seq (.queryBranch rpQ .nop .haltReject) (wClear rpQ))))
          (.seq (wClear rpQ) (.seq (wPPQueryOne rpV) (.seq (.queryBranch rpQ .haltReject .nop) (wClear rpQ)))))
          (.push rpI true)))
      param (regsK N) hWN
      (by simp [regsK, slotSet, Arithmetic.sub_self])).weaken (b2 := BStep)
      ((pp_unit_bound (hTkM N (le_refl N))).trans (by
        dsimp only [BStep]
        exact ((one_mul _).symm.trans_le (Arithmetic.mul_le_mul_right
          (le_trans (by norm_num) (Arithmetic.mul_le_mul_right le_add_self) : (1 : V) ≤ (6 * N + 24) * 5))).trans_eq
          (mul_assoc _ _ _)))
    have hLoop := WRunV.whilePop_ind StepDef ⟪packRegs RPP regs, ⟪N, BStep⟫⟫ regsK BK hStepDef
      (fun k hk => hIterStep k hk (hAll k hk)) hEnd
    rw [hR0] at hLoop
    refine ⟨regsK N, hWN, (WRunV.seq_cont hCopyN hLoop).weaken ?_⟩
    dsimp only [BK]
    calc (N + 2) * (5 * wUnit RPP M) + (N * BStep + BStep) ≤ BStep + (N * BStep + BStep) :=
          add_le_add_left hCopyLe _
      _ = (N + 2) * BStep := by rw [add_mul, show (2 : V) = 1 + 1 by norm_num, add_mul, one_mul]; ac_rfl
  · rintro ⟨i0, hi0Lt, hDis0⟩
    let φParams : ArithmeticSemisentence 5 :=
      “NV uV vV paramV p. ∃ c1 c2,
        !pi₁Def NV p ∧ !pi₂Def c1 p ∧ !pi₁Def uV c1 ∧ !pi₂Def c2 c1 ∧ !pi₁Def vV c2 ∧ !pi₂Def paramV c2”
    let φQBit : ArithmeticSemisentence 4 :=
      “i paramV uV vV. ∃ ui ui0 qu qv ou ov,
        !unaryWordDef.val ui i ∧ !seqConsDef ui0 ui 0 ∧ !concatWordDef.val qu ui0 uV ∧
        !concatWordDef.val qv ui0 vV ∧ !OValDef.val ou paramV qu ∧ !OValDef.val ov paramV qv ∧ ¬(ou = 1 ↔ ov = 1)”
    let φDis : ArithmeticSemisentence 2 :=
      “i p. ∃ NV uV vV paramV, !φParams NV uV vV paramV p ∧ i < NV ∧ !φQBit i paramV uV vV”
    have hParams : ∀ NV uV vV paramV : V,
        φParams.Evalb ![NV, uV, vV, paramV, ⟪N, ⟪u, ⟪v, param⟫⟫⟫] ↔
          NV = N ∧ uV = u ∧ vV = v ∧ paramV = param := fun NV uV vV paramV => by
      ptm_evalb_simp [φParams]
    have hQBit : ∀ i paramV uV vV : V,
        φQBit.Evalb ![i, paramV, uV, vV] ↔
          ¬(OVal paramV (concatWord (unaryWord i ⁀' 0) uV) = 1 ↔
            OVal paramV (concatWord (unaryWord i ⁀' 0) vV) = 1) := fun i paramV uV vV => by
      ptm_evalb_simp [φQBit, hO.iff]
    obtain ⟨iMin, _, ⟨hiMinLt, hDisMin⟩, hMin⟩ :=
      ptm_least_le φDis ⟪N, ⟪u, ⟪v, param⟫⟫⟫
        (fun i => i < N ∧
          ¬(OVal param (concatWord (unaryWord i ⁀' 0) u) = 1 ↔ OVal param (concatWord (unaryWord i ⁀' 0) v) = 1))
        (fun i => by ptm_evalb_simp [φDis, hParams, hQBit]) ⟨hi0Lt, hDis0⟩
    obtain ⟨hWi, _⟩ := hInv iMin (le_of_lt hiMinLt)
    obtain ⟨regsEnd, hRejBody⟩ := (hBodyStep iMin hiMinLt).2 hDisMin
    have hEnd := (wRunV_whilePop_step_halt (r := rpT1) (on0 := .nop) (exIdx := 2)
      (w' := unaryWord (N - (iMin + 1))) (b := 1) (by decide) hWi (unaryWord_word _) (Or.inr rfl)
      (by simp only [regsK, slotSet, show rpT1 ≠ rpI by decide, ↓reduceIte,
        sub_add_one_pred hiMinLt, unaryWord_succ])
      (by simpa [Arithmetic.one_ne_zero] using hRejBody)).weaken (hStepB iMin (hTkM iMin (le_of_lt hiMinLt)))
    have hLoop := WRunV.whilePop_ind StepDef ⟪packRegs RPP regs, ⟪N, BStep⟫⟫ regsK BK hStepDef
      (fun k hk => hIterStep k (lt_trans hk hiMinLt) (by
        by_contra hDis; exact hMin k hk ⟨lt_trans hk hiMinLt, hDis⟩)) hEnd
    rw [hR0] at hLoop
    refine ⟨regsEnd, (WRunV.seq_cont hCopyN hLoop).weaken ?_⟩
    dsimp only [BK]
    calc (N + 2) * (5 * wUnit RPP M) + (iMin * BStep + BStep)
        ≤ BStep + (N * BStep + BStep) := add_le_add hCopyLe
          (add_le_add_left (Arithmetic.mul_le_mul_right (le_of_lt hiMinLt)) _)
      _ = (N + 2) * BStep := by rw [add_mul, show (2 : V) = 1 + 1 by norm_num, add_mul, one_mul]; ac_rfl

private theorem sliceWord_concat_left {a b : V} (ha : Word a) (hb : Word b) :
    sliceWord (concatWord a b) 0 (lh a) = a := by
  ptm_fast_pa V
  have hle : 0 + lh a ≤ lh (concatWord a b) := by
    rw [zero_add, concatWord_lh, length_of_word ha, length_of_word hb]; exact le_self_add
  apply word_ext (sliceWord_word (concatWord_word a b) hle) ha (sliceWord_lh _ _ _)
  intro i hi; rw [sliceWord_lh] at hi
  rw [sliceWord_znth _ _ _ _ hi, zero_add, concatWord_znth_left a b (by rwa [length_of_word ha]), norm_of_word ha]

private theorem sliceWord_concat_right {a b : V} (ha : Word a) (hb : Word b) :
    sliceWord (concatWord a b) (lh a) (lh b) = b := by
  ptm_fast_pa V
  have hle : lh a + lh b ≤ lh (concatWord a b) := by
    rw [concatWord_lh, length_of_word ha, length_of_word hb]
  apply word_ext (sliceWord_word (concatWord_word a b) hle) hb (sliceWord_lh _ _ _)
  intro i hi; rw [sliceWord_lh] at hi
  rw [sliceWord_znth _ _ _ _ hi, ← length_of_word ha,
    concatWord_znth_right a b (by rwa [length_of_word hb]), norm_of_word hb]

private theorem sliceWord_sliceWord {w s1 l1 s2 l2 : V} (hw : Word w)
    (h1 : s1 + l1 ≤ lh w) (h2 : s2 + l2 ≤ l1) :
    sliceWord (sliceWord w s1 l1) s2 l2 = sliceWord w (s1 + s2) l2 := by
  ptm_fast_pa V
  have hw1 : Word (sliceWord w s1 l1) := sliceWord_word hw h1
  have hle : s2 + l2 ≤ lh (sliceWord w s1 l1) := by rwa [sliceWord_lh]
  have hle2 : (s1 + s2) + l2 ≤ lh w := by rw [add_assoc]; exact (add_le_add_right h2 s1).trans h1
  apply word_ext (sliceWord_word hw1 hle) (sliceWord_word hw hle2) (by simp [sliceWord_lh])
  intro i hi; rw [sliceWord_lh] at hi
  have his : s2 + i < l1 := lt_of_lt_of_le (add_lt_add_right hi s2) h2
  rw [sliceWord_znth _ _ _ _ hi, sliceWord_znth _ _ _ _ his, sliceWord_znth _ _ _ _ hi, add_assoc]

private theorem concatWord_assoc {a b c : V} (ha : Word a) (hb : Word b) (hc : Word c) :
    concatWord (concatWord a b) c = concatWord a (concatWord b c) := by
  ptm_fast_pa V
  have hab := concatWord_word a b
  have hbc := concatWord_word b c
  have hla := length_of_word ha; have hlb := length_of_word hb; have hlc := length_of_word hc
  have hlab : wlen (concatWord a b) = lh a + lh b := (length_of_word hab).trans (by rw [concatWord_lh, hla, hlb])
  have hlbc : wlen (concatWord b c) = lh b + lh c := (length_of_word hbc).trans (by rw [concatWord_lh, hlb, hlc])
  apply word_ext (concatWord_word _ _) (concatWord_word _ _)
    (by rw [concatWord_lh, hlab, hlc, concatWord_lh, hla, hlbc, add_assoc])
  intro i hi; rw [concatWord_lh, hlab, hlc] at hi
  by_cases h1 : i < lh a
  · rw [concatWord_znth_left _ c (hlab.symm ▸ lt_of_lt_of_le h1 le_self_add), norm_of_word hab,
      concatWord_znth_left a b (hla.symm ▸ h1), concatWord_znth_left a (concatWord b c) (hla.symm ▸ h1)]
  · obtain ⟨j, hj⟩ := le_iff_exists_add.mp (le_of_not_gt h1)
    have hjLt : j < lh b + lh c := (add_lt_add_iff_left (lh a)).mp (by rwa [← hj, ← add_assoc])
    rw [hj, ← hla, concatWord_znth_right a (concatWord b c) (hlbc.symm ▸ hjLt), norm_of_word hbc, hla]
    by_cases h2 : j < lh b
    · rw [concatWord_znth_left _ c (hlab.symm ▸ add_lt_add_right h2 (lh a)), norm_of_word hab,
        ← hla, concatWord_znth_right a b (hlb.symm ▸ h2), concatWord_znth_left b c (hlb.symm ▸ h2)]
    · obtain ⟨r, hr⟩ := le_iff_exists_add.mp (le_of_not_gt h2)
      have hrc : r < wlen c := hlc.symm ▸ (add_lt_add_iff_left (lh b)).mp (hr ▸ hjLt)
      rw [hr, ← add_assoc, ← hlab, concatWord_znth_right _ c hrc, ← hlb, concatWord_znth_right b c hrc]

private theorem pairWordHFS_split_props {z x y : V} (hx : Word x) (hy : Word y)
    (hz : z = pairWordHFS x y) :
    lh x < lh z ∧ (∀ i < lh x, znth z i = 1) ∧ znth z (lh x) = 0 ∧
      sliceWord z (lh x + 1) (lh z - (lh x + 1)) = concatWord x y := by
  ptm_fast_pa V
  have htw : testWord (wlen x) 0 = unaryWord (lh x) ⁀' 0 := by
    simp only [testWord, unaryWord, length_of_word hx, repeat_succ, repeat_zero]
  have hpref : Word (unaryWord (lh x) ⁀' 0) := (unaryWord_word (lh x)).append (by norm_num)
  have hLpref : wlen (unaryWord (lh x) ⁀' 0) = lh x + 1 := by
    rw [length_of_word hpref, (unaryWord_word (lh x)).1.lh_seqCons, lh_unaryWord]
  have hzc : z = concatWord (unaryWord (lh x) ⁀' 0) (concatWord x y) := by
    rw [hz, pairWordHFS, htw]; exact concatWord_assoc hpref hx hy
  have hLz : lh z = (lh x + 1) + lh (concatWord x y) := by
    rw [hzc, concatWord_lh, hLpref, length_of_word (concatWord_word x y)]
  have hLt : lh x < lh z := by rw [hLz]; exact lt_of_lt_of_le (lt_add_one (lh x)) le_self_add
  refine ⟨hLt, fun i hi => ?_, ?_, ?_⟩
  · rw [hzc, concatWord_znth_left _ _ (hLpref.symm ▸ lt_trans hi (lt_add_one _)),
      norm_of_word hpref, znth_append_old (unaryWord_word (lh x)).1 (by rwa [lh_unaryWord]),
      znth_unaryWord (lh x) i hi]
  · rw [hzc, concatWord_znth_left _ _ (hLpref.symm ▸ lt_add_one _), norm_of_word hpref]
    simpa [lh_unaryWord] using znth_append_last (a := (0 : V)) (unaryWord_word (lh x)).1
  · have hSub : lh z - (lh x + 1) = lh (concatWord x y) :=
      (add_left_inj (lh x + 1)).mp ((sub_add_self_of_le (lt_iff_succ_le.mp hLt)).trans (by rw [hLz, add_comm]))
    rw [hSub, hzc]
    simpa [(unaryWord_word (lh x)).1.lh_seqCons, lh_unaryWord] using
      sliceWord_concat_right hpref (concatWord_word x y)

private theorem word_eq_pairWordHFS_of_slices {z N xW yW : V}
    (hz : Word z) (hx : Word xW) (hy : Word yW)
    (hNLt : N < lh z) (hAll1 : ∀ i < N, znth z i = 1) (hZ0 : znth z N = 0)
    (hlx : lh xW = N)
    (hRem : sliceWord z (N + 1) (lh z - (N + 1)) = concatWord xW yW) :
    z = pairWordHFS xW yW := by
  ptm_fast_pa V
  have htw : testWord (wlen xW) 0 = unaryWord N ⁀' 0 := by
    simp only [testWord, unaryWord, length_of_word hx, hlx, repeat_succ, repeat_zero]
  have hpref : Word (unaryWord N ⁀' 0) := (unaryWord_word N).append (by norm_num)
  have hLpref : wlen (unaryWord N ⁀' 0) = N + 1 := by
    rw [length_of_word hpref, (unaryWord_word N).1.lh_seqCons, lh_unaryWord]
  have hPair : pairWordHFS xW yW = concatWord (unaryWord N ⁀' 0) (concatWord xW yW) := by
    rw [pairWordHFS, htw]; exact concatWord_assoc hpref hx hy
  have hLrem : lh (sliceWord z (N + 1) (lh z - (N + 1))) = lh (concatWord xW yW) := by rw [hRem]
  have hLz : lh z = (N + 1) + lh (concatWord xW yW) := by
    have h1 : (N + 1) + (lh z - (N + 1)) = lh z := by
      rw [add_comm]; exact sub_add_self_of_le (lt_iff_succ_le.mp hNLt)
    rw [← h1, ← sliceWord_lh z (N + 1) (lh z - (N + 1)), hLrem]
  rw [hPair]
  apply word_ext hz (concatWord_word _ _) (by
    simp only [hLz, concatWord_lh, hLpref, length_of_word (concatWord_word xW yW)])
  intro i hi
  by_cases h1 : i < N + 1
  · rw [concatWord_znth_left _ _ (hLpref.symm ▸ h1), norm_of_word hpref]
    rcases lt_or_eq_of_le (lt_iff_succ_le.mp h1) with hlt | heq
    · have hiN : i < N := (add_lt_add_iff_right 1).mp (by simpa using hlt)
      rw [znth_append_old (unaryWord_word N).1 (by rwa [lh_unaryWord]), znth_unaryWord N i hiN, hAll1 i hiN]
    · have hiN : i = N := (add_left_inj 1).mp heq
      rw [hiN, hZ0]; symm
      simpa [lh_unaryWord] using znth_append_last (a := (0 : V)) (unaryWord_word N).1
  · obtain ⟨k, hk⟩ := le_iff_exists_add.mp (le_of_not_gt h1)
    have hkLt : k < lh (concatWord xW yW) := by
      rw [hk, hLz] at hi; exact (add_lt_add_iff_left (N + 1)).mp hi
    have hkSub : k < lh z - (N + 1) := by rwa [← sliceWord_lh z (N + 1) (lh z - (N + 1)), hLrem]
    rw [hk, ← hLpref, concatWord_znth_right _ _ (by rwa [length_of_word (concatWord_word xW yW)]),
      norm_of_word (concatWord_word xW yW), hLpref, ← hRem, sliceWord_znth z (N + 1) (lh z - (N + 1)) k hkSub]

private theorem vCodeTMPPP_budget_le (L : V) :
    let M : V := 40 * L + 80
    (2 * L + 2 * (RPP : V) + 5) +
      ((L + 1) * (2 * wUnit RPP M) + ((L + 3) * (4 * wUnit RPP M) +
      ((L + 2) * (5 * wUnit RPP M) + ((L + 2) * (3 * wUnit RPP M) +
      ((L + 2) * (5 * wUnit RPP M) + (wUnit RPP M + ((L + 2) * (3 * wUnit RPP M) +
      ((L + 2) * (5 * wUnit RPP M) + (wUnit RPP M + ((L + 2) * (3 * wUnit RPP M) +
      (2 * wUnit RPP M + ((4 * (L + 1) + 16) * (6 * wUnit RPP M) +
      ((L + 2) * ((6 * L + 24) * (5 * wUnit RPP M)) + 1))))))))))))) + 1 ≤
      (cVTMPPP : V) * power (L + 2) (kVTMPPP : V) := by
  ptm_fast_pa V
  intro M
  let U := wUnit RPP M
  have h1U : 1 ≤ U := one_le_wUnit RPP M
  have hL2 : (1 : V) ≤ L + 2 := le_trans (by norm_num) le_add_self
  have hU_le : U ≤ 500 * (L + 2) := by
    dsimp only [U, wUnit, M, RPP]; simp only [Nat.cast_ofNat]
    rw [mul_add, ← mul_assoc 10 40, show (10 : V) * 40 = 400 by norm_num,
      show (10 : V) * 80 = 800 by norm_num, show (10 : V) * 10 = 100 by norm_num]
    calc 400 * L + 800 + 100 + 10 = 400 * L + (800 + 100 + 10) := by ac_rfl
      _ ≤ 500 * L + 1000 :=
          add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num)
      _ = 500 * (L + 2) := by rw [mul_add]; norm_num
  have hPow3 : power (L + 2) (kVTMPPP : V) = (L + 2) * (L + 2) * (L + 2) := by
    dsimp only [kVTMPPP]
    rw [show ((3 : Nat) : V) = (1 + 1) + 1 by norm_num, power_add, power_add, power_one]
  have hPre1 : (2 * L + 2 * (RPP : V) + 5) ≤ 15 * (L + 2) * U := by
    dsimp only [RPP]; simp only [Nat.cast_ofNat]
    calc 2 * L + 2 * 10 + 5 ≤ 15 * L + 30 := by
          rw [add_assoc (2 * L), show (2 : V) * 10 + 5 = 25 by norm_num]
          exact add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num)
      _ = 15 * (L + 2) * 1 := by rw [mul_one, mul_add]; norm_num
      _ ≤ 15 * (L + 2) * U := Arithmetic.mul_le_mul_left h1U
  have h1 : (L + 1) * (2 * U) ≤ 2 * (L + 2) * U := by
    rw [← mul_assoc]; refine Arithmetic.mul_le_mul_right ?_
    rw [mul_comm (L + 1) 2, mul_add, mul_add]
    exact add_le_add_right (by norm_num : (2 : V) * 1 ≤ 2 * 2) _
  have h2 : (L + 3) * (4 * U) ≤ 8 * (L + 2) * U := by
    rw [← mul_assoc]; refine Arithmetic.mul_le_mul_right ?_
    calc (L + 3) * 4 ≤ ((L + 2) + (L + 2)) * 4 := Arithmetic.mul_le_mul_right (by
          rw [show L + 3 = (L + 2) + 1 by rw [add_assoc]; norm_num]
          exact add_le_add_right (le_trans (by norm_num : (1 : V) ≤ 2) le_add_self) _)
      _ = 8 * (L + 2) := by
          rw [← two_mul (L + 2), mul_comm (2 * (L + 2)) 4, ← mul_assoc]; norm_num
  have h5 : (L + 2) * (5 * U) = 5 * (L + 2) * U := by rw [← mul_assoc, mul_comm (L + 2) 5]
  have h3 : (L + 2) * (3 * U) = 3 * (L + 2) * U := by rw [← mul_assoc, mul_comm (L + 2) 3]
  have hU1 : U ≤ 1 * (L + 2) * U := by
    rw [one_mul]; calc U = 1 * U := (one_mul U).symm
      _ ≤ (L + 2) * U := Arithmetic.mul_le_mul_right hL2
  have hU2 : 2 * U ≤ 2 * (L + 2) * U := by
    refine Arithmetic.mul_le_mul_right ?_
    calc (2 : V) = 2 * 1 := (mul_one 2).symm
      _ ≤ 2 * (L + 2) := Arithmetic.mul_le_mul_left hL2
  have hNeq : (4 * (L + 1) + 16) * (6 * U) ≤ 60 * (L + 2) * U := by
    rw [← mul_assoc]; refine Arithmetic.mul_le_mul_right ?_
    calc (4 * (L + 1) + 16) * 6 = 24 * L + 120 := by
          rw [mul_add, mul_one, add_assoc, show (4 : V) + 16 = 20 by norm_num, add_mul,
            mul_comm (4 * L) 6, ← mul_assoc]; norm_num
      _ ≤ 60 * L + 120 := add_le_add_left (Arithmetic.mul_le_mul_right (by norm_num)) 120
      _ = 60 * (L + 2) := by rw [mul_add]; norm_num
  have hQL : (L + 2) * ((6 * L + 24) * (5 * U)) ≤ 60 * (L + 2) * (L + 2) * U := by
    rw [← mul_assoc, ← mul_assoc]; refine Arithmetic.mul_le_mul_right ?_
    have h6 : (6 * L + 24) * 5 ≤ 60 * (L + 2) := by
      calc (6 * L + 24) * 5 = 30 * L + 120 := by rw [add_mul, mul_comm (6 * L) 5, ← mul_assoc]; norm_num
        _ ≤ 60 * L + 120 := add_le_add_left (Arithmetic.mul_le_mul_right (by norm_num)) 120
        _ = 60 * (L + 2) := by rw [mul_add]; norm_num
    calc (L + 2) * (6 * L + 24) * 5 = (L + 2) * ((6 * L + 24) * 5) := mul_assoc _ _ _
      _ ≤ (L + 2) * (60 * (L + 2)) := Arithmetic.mul_le_mul_left h6
      _ = 60 * (L + 2) * (L + 2) := by ac_rfl
  have hOne : (1 : V) ≤ 1 * (L + 2) * U := by
    rw [one_mul]; calc (1 : V) ≤ L + 2 := hL2
      _ = (L + 2) * 1 := (mul_one _).symm
      _ ≤ (L + 2) * U := Arithmetic.mul_le_mul_left h1U
  have hMid : (2 * L + 2 * (RPP : V) + 5) +
      ((L + 1) * (2 * U) + ((L + 3) * (4 * U) +
      ((L + 2) * (5 * U) + ((L + 2) * (3 * U) +
      ((L + 2) * (5 * U) + (U + ((L + 2) * (3 * U) +
      ((L + 2) * (5 * U) + (U + ((L + 2) * (3 * U) +
      (2 * U + ((4 * (L + 1) + 16) * (6 * U) +
      ((L + 2) * ((6 * L + 24) * (5 * U)) + 1))))))))))))) + 1 ≤
      160 * (L + 2) * (L + 2) * U := by
    have hSumLin : 15 * (L + 2) * U + (2 * (L + 2) * U + (8 * (L + 2) * U +
        (5 * (L + 2) * U + (3 * (L + 2) * U + (5 * (L + 2) * U + (1 * (L + 2) * U +
        (3 * (L + 2) * U + (5 * (L + 2) * U + (1 * (L + 2) * U + (3 * (L + 2) * U +
        (2 * (L + 2) * U + (60 * (L + 2) * U + 1 * (L + 2) * U)))))))))))) + 1 * (L + 2) * U ≤
        100 * (L + 2) * (L + 2) * U := by
      have hCoef : (15 + (2 + (8 + (5 + (3 + (5 + (1 + (3 + (5 + (1 + (3 + (2 + (60 + 1)))))))))))) + 1 : V) *
          ((L + 2) * U) ≤ 100 * (L + 2) * (L + 2) * U := by
        rw [show (15 + (2 + (8 + (5 + (3 + (5 + (1 + (3 + (5 + (1 + (3 + (2 + (60 + 1)))))))))))) + 1 : V) = 115
          by norm_num]
        rw [← mul_assoc]
        exact Arithmetic.mul_le_mul_right ((Arithmetic.mul_le_mul_right (by norm_num : (115 : V) ≤ 100 * 2)).trans
          (Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_left le_add_self)))
      simpa only [← add_mul, mul_assoc] using hCoef
    have hBnd := add_le_add (add_le_add hPre1 (add_le_add h1 (add_le_add h2 (add_le_add (le_of_eq h5)
      (add_le_add (le_of_eq h3) (add_le_add (le_of_eq h5) (add_le_add hU1 (add_le_add (le_of_eq h3)
      (add_le_add (le_of_eq h5) (add_le_add hU1 (add_le_add (le_of_eq h3) (add_le_add hU2
      (add_le_add hNeq (add_le_add hQL hOne)))))))))))))) hOne
    calc _ ≤ 15 * (L + 2) * U + (2 * (L + 2) * U + (8 * (L + 2) * U +
          (5 * (L + 2) * U + (3 * (L + 2) * U + (5 * (L + 2) * U + (1 * (L + 2) * U +
          (3 * (L + 2) * U + (5 * (L + 2) * U + (1 * (L + 2) * U + (3 * (L + 2) * U +
          (2 * (L + 2) * U + (60 * (L + 2) * U + (60 * (L + 2) * (L + 2) * U + 1 * (L + 2) * U))))))))))))) +
          1 * (L + 2) * U := hBnd
      _ = 15 * (L + 2) * U + (2 * (L + 2) * U + (8 * (L + 2) * U +
          (5 * (L + 2) * U + (3 * (L + 2) * U + (5 * (L + 2) * U + (1 * (L + 2) * U +
          (3 * (L + 2) * U + (5 * (L + 2) * U + (1 * (L + 2) * U + (3 * (L + 2) * U +
          (2 * (L + 2) * U + (60 * (L + 2) * U + 1 * (L + 2) * U)))))))))))) + 1 * (L + 2) * U +
          60 * (L + 2) * (L + 2) * U := by ac_rfl
      _ ≤ 100 * (L + 2) * (L + 2) * U + 60 * (L + 2) * (L + 2) * U := add_le_add_left hSumLin _
      _ = 160 * (L + 2) * (L + 2) * U := by rw [← add_mul, ← add_mul, ← add_mul]; norm_num
  calc _ ≤ 160 * (L + 2) * (L + 2) * U := hMid
    _ ≤ 160 * (L + 2) * (L + 2) * (500 * (L + 2)) := Arithmetic.mul_le_mul_left hU_le
    _ = 80000 * ((L + 2) * (L + 2) * (L + 2)) := by
        have h8 : (160 : V) * 500 = 80000 := by norm_num
        rw [← h8]; ac_rfl
    _ ≤ (cVTMPPP : V) * power (L + 2) (kVTMPPP : V) := by
        rw [hPow3]; dsimp only [cVTMPPP]; simp only [Nat.cast_ofNat]
        exact Arithmetic.mul_le_mul_right (by norm_num)

set_option maxHeartbeats 2400000 in
/-- Exact physical two-tape execution of `vCodeTMPPP` on any normalized word `z`:
always halts within `cVTMPPP * (lh z + 2)^3` physical transitions (returning `2` iff `z` parses as
`pairWordHFS x y` with `lh y = 2 * lh x + 2`, `u ≠ v`, and oracle agreement on all `i < lh x`,
and returning `1` otherwise). -/
theorem vCodeTMPPP_execV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (param z : V) (hz : Word z) :
    let T := (cVTMPPP : V) * power (lh z + 2) (kVTMPPP : V)
    evalOracle OVal hO param (vCodeTMPPP : V) z T ≠ 0 ∧
    (evalOracle OVal hO param (vCodeTMPPP : V) z T = 2 ↔
      ∃ x y : V, Word x ∧ Word y ∧ z = pairWordHFS x y ∧ lh y = 2 * lh x + 2 ∧
        let u := sliceWord y 0 (lh x + 1)
        let v := sliceWord y (lh x + 1) (lh x + 1)
        u ≠ v ∧ ∀ i < lh x,
          (OVal param (concatWord (unaryWord i ⁀' 0) u) = 1 ↔
           OVal param (concatWord (unaryWord i ⁀' 0) v) = 1)) := by
  ptm_fast_pa V
  intro T
  let L := lh z
  let M : V := 40 * L + 80
  let B11 : V := (L + 2) * ((6 * L + 24) * (5 * wUnit RPP M)) + 1
  let B10 : V := (4 * (L + 1) + 16) * (6 * wUnit RPP M) + B11
  let B9 : V := 2 * wUnit RPP M + B10
  let B7 : V := (L + 2) * (5 * wUnit RPP M) + (wUnit RPP M + ((L + 2) * (3 * wUnit RPP M) + B9))
  let B5 : V := (L + 2) * (5 * wUnit RPP M) + (wUnit RPP M + ((L + 2) * (3 * wUnit RPP M) + B7))
  let B3 : V := (L + 2) * (5 * wUnit RPP M) + ((L + 2) * (3 * wUnit RPP M) + B5)
  let B1 : V := (L + 3) * (4 * wUnit RPP M) + B3
  let BFull : V := (L + 1) * (2 * wUnit RPP M) + B1
  have hBudgetLe : (2 * L + 2 * (RPP : V) + 5) + BFull + 1 ≤ T := vCodeTMPPP_budget_le L
  let regsInit := initRegs RPP z
  have hWInit : AllWords regsInit := allWords_initRegs hz
  have hTInit : totLen regsInit ≤ L := le_of_eq (totLen_ite_single regsInit rpIn z fun j => by
    by_cases h0 : j = rpIn <;> simp [regsInit, initRegs, h0])
  have hRevMove := (wRevMove_runV hO (src := rpIn) (dst := rpRev) (by decide) param regsInit hWInit).weaken
    (b2 := (L + 1) * (2 * wUnit RPP M)) (by
      have h0 : regsInit rpIn = z := by simp [regsInit, initRegs]
      have h40 : L ≤ 40 * L := by rw [show (40 : V) = 1 + 39 by norm_num, add_mul, one_mul]; exact le_self_add
      rw [h0]
      exact Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left (wUnit_mono
        (hTInit.trans (h40.trans le_self_add)))))
  let s1 := slotSet (slotSet regsInit rpIn 0) rpRev (revWord z)
  have hS1Eq :
      slotSet (slotSet regsInit rpIn 0) rpRev (concatWord (regsInit rpRev) (revWord (regsInit rpIn))) = s1 := by
    rw [show regsInit rpIn = z from rfl, show regsInit rpRev = 0 from rfl,
      concatWord_zero_left (revWord_word hz)]
  rw [hS1Eq] at hRevMove
  have hMParse : 2 * lh z + 4 ≤ M :=
    add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num)
  let tail11 : WProg RPP := .seq wPPQueryLoop .haltAccept
  let tail10 : WProg RPP := .seq wPPCheckNeq tail11
  let tail9 : WProg RPP := .seq (.popBranch rpRev .nop .haltReject .haltReject) tail10
  let tail7 : WProg RPP := .seq (wCopy rpN rpT1 rpT2) (.seq (.push rpT1 true) (.seq (wPPTakeBits rpT1 rpV) tail9))
  let tail5 : WProg RPP := .seq (wCopy rpN rpT1 rpT2) (.seq (.push rpT1 true) (.seq (wPPTakeBits rpT1 rpU) tail7))
  let tail3 : WProg RPP := .seq (wCopy rpN rpT1 rpT2) (.seq (wPPTakeBits rpT1 rpIn) tail5)
  let tail1 : WProg RPP := .seq wPPParseN tail3
  -- Helper: lift any WRunV exit 1/2 from initRegs within B ≤ big budget to evalOracle
  have hLiftRej : ∀ {regsEnd : Fin RPP → V} {b : V},
      WRunV hO vProgTMPPP param regsInit regsEnd 2 b →
      b ≤ BFull →
      evalOracle OVal hO param (vCodeTMPPP : V) z T = 1 := fun {regsEnd b} hRun hb => by
    dsimp only [vCodeTMPPP]
    have h1 := WRunV.to_reject (by decide : 0 < RPP) hz (Or.inr rfl) hRun
    have hLe : (2 * L + 2 * (RPP : V) + 5) + b + 1 ≤ T :=
      (add_le_add_left (add_le_add_right hb _) 1).trans hBudgetLe
    exact (evalOracle_mono OVal hO hLe (by rw [h1]; norm_num)).trans h1
  have hLiftAcc : ∀ {regsEnd : Fin RPP → V} {b : V},
      AllWords regsEnd → WRunV hO vProgTMPPP param regsInit regsEnd 1 b →
      b ≤ BFull →
      evalOracle OVal hO param (vCodeTMPPP : V) z T = 2 := fun {regsEnd b} hWe hRun hb => by
    dsimp only [vCodeTMPPP]
    have h2 := (WRunV.to_accept (by decide : 0 < RPP) hz hWe rfl hRun).2
    have hLe : (2 * L + 2 * (RPP : V) + 5) + b + 1 ≤ T :=
      (add_le_add_left (add_le_add_right hb _) 1).trans hBudgetLe
    exact (evalOracle_mono OVal hO hLe (by rw [h2]; norm_num)).trans h2
  have rej1 : ∀ {regsEnd : Fin RPP → V} {b : V},
      WRunV hO tail1 param s1 regsEnd 2 b → b ≤ B1 →
      evalOracle OVal hO param (vCodeTMPPP : V) z T = 1 := fun h hb =>
    hLiftRej (WRunV.seq_cont hRevMove h) (add_le_add_right hb _)
  -- Helper: close any rejection branch given contradiction against a valid witness
  have hRejClose : evalOracle OVal hO param (vCodeTMPPP : V) z T = 1 →
      (∀ x' y' : V, Word x' → Word y' → z = pairWordHFS x' y' → lh y' = 2 * lh x' + 2 →
        (let u := sliceWord y' 0 (lh x' + 1); let v := sliceWord y' (lh x' + 1) (lh x' + 1);
          u ≠ v → (∀ i < lh x', (OVal param (concatWord (unaryWord i ⁀' 0) u) = 1 ↔
            OVal param (concatWord (unaryWord i ⁀' 0) v) = 1)) → False)) →
      evalOracle OVal hO param (vCodeTMPPP : V) z T ≠ 0 ∧
      (evalOracle OVal hO param (vCodeTMPPP : V) z T = 2 ↔
        ∃ x y : V, Word x ∧ Word y ∧ z = pairWordHFS x y ∧ lh y = 2 * lh x + 2 ∧
          (let u := sliceWord y 0 (lh x + 1); let v := sliceWord y (lh x + 1) (lh x + 1);
            u ≠ v ∧ ∀ i < lh x, (OVal param (concatWord (unaryWord i ⁀' 0) u) = 1 ↔
              OVal param (concatWord (unaryWord i ⁀' 0) v) = 1))) := fun h1 hContra =>
    have hne : (1 : V) ≠ 0 ∧ (1 : V) ≠ 2 := ⟨by norm_num, by norm_num⟩
    ⟨by rw [h1]; exact hne.1,
      ⟨fun h2 => absurd (h1.symm.trans h2) hne.2,
        fun ⟨x', y', hx', hy', hz', hly', huv', hAg'⟩ =>
          False.elim (hContra x' y' hx' hy' hz' hly' huv' hAg')⟩⟩
  -- Branch 1: does z contain a 0 bit?
  by_cases hHas0 : ∃ k < L, znth z k = 0
  · obtain ⟨k0, hk0Lt, hz0⟩ := hHas0
    let φZ : ArithmeticSemisentence 2 := “k zV. ∃ lz b, !lhDef lz zV ∧ k < lz ∧ !znthDef b zV k ∧ b = 0”
    obtain ⟨N, _, ⟨hNLt, hZN0⟩, hNMin⟩ :=
      ptm_least_le φZ z (fun k => k < L ∧ znth z k = 0) (fun k => by ptm_evalb_simp [φZ, L]) ⟨hk0Lt, hz0⟩
    have hAll1 : ∀ i < N, znth z i = 1 := fun i hi => by
      have hiL : i < L := lt_trans hi hNLt
      exact bit_eq_one_of_ne_zero (hz.2 i hiL) (fun h0 => hNMin i hi ⟨hiL, h0⟩)
    have hParse := (wPPParseN_runV hO param z M hz hMParse).2 N hNLt hAll1 hZN0
    let rem1 := sliceWord z (N + 1) (L - (N + 1))
    have hRem1W : Word rem1 :=
      sliceWord_word hz (le_of_eq (by rw [add_comm, sub_add_self_of_le (lt_iff_succ_le.mp hNLt)]))
    let s2 := slotSet (slotSet s1 rpRev (revWord rem1)) rpN (unaryWord N)
    have hWs2 : AllWords s2 := by
      refine allWords_slotSet (allWords_slotSet ?_ (revWord_word hRem1W)) (unaryWord_word _)
      exact allWords_slotSet (allWords_slotSet hWInit word_zero) (revWord_word hz)
    have hTs2 : totLen s2 ≤ 2 * L := by
      have h1 : totLen s1 ≤ L := by
        have hA : totLen (slotSet regsInit rpIn 0) = 0 := totLen_zeroRegs _ fun j => by
          by_cases h0 : j = rpIn
          · rw [h0]; simp [slotSet]
          · have hj0 : j.val ≠ 0 := fun h => h0 (Fin.ext h)
            simp [slotSet, regsInit, initRegs, h0, hj0]
        have hB := totLen_slotSet_le_add (slotSet regsInit rpIn 0) rpRev (revWord z)
        rw [hA, zero_add, lh_revWord hz] at hB; exact hB
      have h2 : totLen (slotSet s1 rpRev (revWord rem1)) ≤ L :=
        (totLen_slotSet_le_of_le (by
          simp only [s1, slotSet, ↓reduceIte, lh_revWord hz, lh_revWord hRem1W]
          dsimp only [rem1]; rw [sliceWord_lh]
          have hSub : L - (N + 1) + (N + 1) = lh z := sub_add_self_of_le (lt_iff_succ_le.mp hNLt)
          exact (le_self_add (b := N + 1)).trans (le_of_eq hSub))).trans h1
      have h3 := totLen_slotSet_le_add (slotSet s1 rpRev (revWord rem1)) rpN (unaryWord N)
      rw [lh_unaryWord] at h3
      rw [two_mul]; exact h3.trans (add_le_add h2 (le_of_lt hNLt))
    have hNLeL : N ≤ L := le_of_lt hNLt
    have rej3 : ∀ {regsEnd : Fin RPP → V} {b : V},
        WRunV hO tail3 param s2 regsEnd 2 b → b ≤ B3 →
        evalOracle OVal hO param (vCodeTMPPP : V) z T = 1 := fun h hb =>
      rej1 (WRunV.seq_cont (hParse.weaken (Arithmetic.mul_le_mul_right (add_le_add_left hNLeL 3))) h)
        (add_le_add_right hb _)
    -- Helper: if z = pairWordHFS x y, then lh x = N and rem1 = concatWord x y
    have hPairForces : ∀ x y : V, Word x → Word y → z = pairWordHFS x y →
        lh x = N ∧ rem1 = concatWord x y := fun x y hxW hyW hzEq => by
      obtain ⟨hLtZ, hOnes, hZeroAt, hSliceEq⟩ := pairWordHFS_split_props hxW hyW hzEq
      have hNLe : N ≤ lh x := by
        by_contra hlt; exact hNMin (lh x) (lt_of_not_ge hlt) ⟨hLtZ, hZeroAt⟩
      have hLxEq : lh x = N := by
        rcases lt_or_eq_of_le hNLe with hNltX | hEq
        · exact absurd (hZN0.symm.trans (hOnes N hNltX)) Arithmetic.one_ne_zero.symm
        · exact hEq.symm
      refine ⟨hLxEq, ?_⟩
      dsimp only [rem1]; rw [← hLxEq]; exact hSliceEq
    -- Step 3: copy rpN -> rpT1, take N bits into rpIn
    have hCopyN1 := (wCopy_runV hO (src := rpN) (dst := rpT1) (tmp := rpT2) (by decide) (by decide) (by decide)
      param s2 hWs2 rfl).weaken (b2 := (L + 2) * (5 * wUnit RPP M)) (by
        have h0 : s2 rpT1 = 0 := rfl
        have hN2 : s2 rpN = unaryWord N := rfl
        rw [h0, hN2, show lh (0 : V) = 0 by simp, zero_add, lh_unaryWord]
        refine mul_le_mul_v (add_le_add_left hNLeL 2) (Arithmetic.mul_le_mul_left (wUnit_mono ?_))
        calc 2 * totLen s2 ≤ 2 * (2 * L) := Arithmetic.mul_le_mul_left hTs2
          _ = 4 * L := by rw [← mul_assoc]; norm_num
          _ ≤ M := (Arithmetic.mul_le_mul_right (by norm_num)).trans le_self_add)
    let s3 := slotSet s2 rpT1 (unaryWord N)
    have hS3Eq : slotSet s2 rpT1 (s2 rpN) = s3 := by simp [s3, s2, slotSet]
    rw [hS3Eq] at hCopyN1
    have hWs3 : AllWords s3 := allWords_slotSet hWs2 (unaryWord_word _)
    have hTs3 : totLen s3 ≤ 3 * L := by
      have h := totLen_slotSet_le_add s2 rpT1 (unaryWord N); rw [lh_unaryWord] at h
      calc totLen s3 ≤ 2 * L + L := h.trans (add_le_add hTs2 hNLeL)
        _ = 3 * L := by rw [show (3 : V) = 2 + 1 by norm_num, add_mul, one_mul]
    have hRem1Le : lh rem1 ≤ L := by
      dsimp only [rem1]; rw [sliceWord_lh]
      exact le_self_add.trans (le_of_eq (sub_add_self_of_le (lt_iff_succ_le.mp hNLt)))
    have hTake1 := wPPTakeBits_runV hO (cntReg := rpT1) (dstReg := rpIn) (by decide) (by decide) (by decide)
      param s3 N rem1 M hWs3 hRem1W rfl rfl rfl (by
        calc totLen s3 + N + lh rem1 ≤ 3 * L + L + L := add_le_add (add_le_add hTs3 hNLeL) hRem1Le
          _ = 5 * L := by rw [show (5 : V) = 3 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
          _ ≤ M := (Arithmetic.mul_le_mul_right (by norm_num)).trans le_self_add)
    by_cases hLen1 : N ≤ lh rem1
    · have hTk1 := (hTake1.1 hLen1).weaken (b2 := (L + 2) * (3 * wUnit RPP M))
        (Arithmetic.mul_le_mul_right (add_le_add hNLeL (by norm_num)))
      let rem2 := sliceWord rem1 N (lh rem1 - N)
      let xW := sliceWord rem1 0 N
      have hRem2W : Word rem2 := sliceWord_word hRem1W (le_of_eq (by rw [add_comm, sub_add_self_of_le hLen1]))
      have hxWW : Word xW := sliceWord_word hRem1W (by rwa [zero_add])
      let s4 := slotSet (slotSet (slotSet s3 rpT1 0) rpRev (revWord rem2)) rpIn xW
      have hWs4 : AllWords s4 :=
        allWords_slotSet (allWords_slotSet (allWords_slotSet hWs3 word_zero) (revWord_word hRem2W)) hxWW
      have hTs4 : totLen s4 ≤ 4 * L := by
        have a1 : totLen (slotSet s3 rpT1 0) ≤ totLen s3 := totLen_slotSet_le_of_le (by simp)
        have a2 : totLen (slotSet (slotSet s3 rpT1 0) rpRev (revWord rem2)) ≤ totLen (slotSet s3 rpT1 0) :=
          totLen_slotSet_le_of_le (by
            simp only [s3, s2, slotSet, show rpRev ≠ rpT1 by decide, show rpRev ≠ rpN by decide, ↓reduceIte,
              lh_revWord hRem1W, lh_revWord hRem2W]
            dsimp only [rem2]; rw [sliceWord_lh]
            exact (le_self_add (b := N)).trans (le_of_eq (sub_add_self_of_le hLen1)))
        have a3 := totLen_slotSet_le_add (slotSet (slotSet s3 rpT1 0) rpRev (revWord rem2)) rpIn xW
        rw [show lh xW = N by exact sliceWord_lh _ _ _] at a3
        calc totLen s4 ≤ 3 * L + L := a3.trans (add_le_add ((a2.trans a1).trans hTs3) hNLeL)
          _ = 4 * L := by rw [show (4 : V) = 3 + 1 by norm_num, add_mul, one_mul]
      have rej5 : ∀ {regsEnd : Fin RPP → V} {b : V},
          WRunV hO tail5 param s4 regsEnd 2 b → b ≤ B5 →
          evalOracle OVal hO param (vCodeTMPPP : V) z T = 1 := fun h hb =>
        rej3 (WRunV.seq_cont hCopyN1 (WRunV.seq_cont hTk1 h)) (add_le_add_right (add_le_add_right hb _) _)
      -- Shared Step 4 / Step 5 helper: copy rpN -> rpT1, push 1 -> rpT1 (N+1), take N+1 bits into dst
      have hTakeN1 : ∀ {dst : Fin RPP}, dst ≠ rpT1 → dst ≠ rpRev →
          ∀ {s : Fin RPP → V} {rem : V}, AllWords s → totLen s ≤ 6 * L + 2 → Word rem → lh rem ≤ L →
          s rpN = unaryWord N → s rpT1 = 0 → s rpT2 = 0 → s dst = 0 → s rpRev = revWord rem →
          let rem' := sliceWord rem (N + 1) (lh rem - (N + 1))
          let w' := sliceWord rem 0 (N + 1)
          let sNext := slotSet (slotSet s rpRev (revWord rem')) dst w'
          (N + 1 ≤ lh rem →
            AllWords sNext ∧ totLen sNext ≤ totLen s + (L + 1) ∧
            ∀ {tailNext : WProg RPP} {regsEnd : Fin RPP → V} {ex : Fin 3} {b : V},
              WRunV hO tailNext param sNext regsEnd ex b →
              WRunV hO (.seq (wCopy rpN rpT1 rpT2) (.seq (.push rpT1 true) (.seq (wPPTakeBits rpT1 dst) tailNext)))
                param s regsEnd ex ((L + 2) * (5 * wUnit RPP M) + (wUnit RPP M + ((L + 2) * (3 * wUnit RPP M) + b)))) ∧
          (lh rem < N + 1 → ∀ (tailNext : WProg RPP), ∃ regsEnd,
            WRunV hO (.seq (wCopy rpN rpT1 rpT2) (.seq (.push rpT1 true) (.seq (wPPTakeBits rpT1 dst) tailNext)))
              param s regsEnd 2 ((L + 2) * (5 * wUnit RPP M) + (wUnit RPP M + (L + 2) * (3 * wUnit RPP M)))) :=
        fun {dst} hdT1 hdR {s rem} hWs hTs hRemW hRemLe hsN hsT1 hsT2 hsDst hsRev => by
        intro rem' w' sNext
        have hCopy := (wCopy_runV hO (src := rpN) (dst := rpT1) (tmp := rpT2)
          (by decide) (by decide) (by decide) param s hWs hsT2).weaken (b2 := (L + 2) * (5 * wUnit RPP M)) (by
            rw [hsT1, hsN, show lh (0 : V) = 0 by simp, zero_add, lh_unaryWord]
            refine mul_le_mul_v (add_le_add_left hNLeL 2) (Arithmetic.mul_le_mul_left (wUnit_mono ?_))
            calc 2 * totLen s ≤ 2 * (6 * L + 2) := Arithmetic.mul_le_mul_left hTs
              _ = 12 * L + 4 := by rw [mul_add, ← mul_assoc]; norm_num
              _ ≤ M := add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num))
        let sa := slotSet s rpT1 (unaryWord N)
        rw [show slotSet s rpT1 (s rpN) = sa by simp [sa, hsN]] at hCopy
        have hWsa : AllWords sa := allWords_slotSet hWs (unaryWord_word _)
        have hTsa : totLen sa ≤ 7 * L + 2 := by
          have h := totLen_slotSet_le_add s rpT1 (unaryWord N); rw [lh_unaryWord] at h
          calc totLen sa ≤ (6 * L + 2) + L := h.trans (add_le_add hTs hNLeL)
            _ = 7 * L + 2 := by rw [show (7 : V) = 6 + 1 by norm_num, add_mul, one_mul]; ac_rfl
        have hPush := (WRunV.push hO rpT1 true param sa hWsa).weaken (b2 := wUnit RPP M)
          (pp_unit_bound (hTsa.trans (add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num))))
        let sb := slotSet s rpT1 (unaryWord (N + 1))
        have hSbEq : slotSet sa rpT1 (sa rpT1 ⁀' (if true then 1 else 0)) = sb := by
          dsimp only [sa, sb]; rw [slotSet_same]
          simp only [slotSet, ↓reduceIte, unaryWord_succ]
        rw [hSbEq] at hPush
        have hWsb : AllWords sb := allWords_slotSet hWs (unaryWord_word _)
        have hTsb : totLen sb ≤ 7 * L + 3 := by
          have h := totLen_slotSet_le_add s rpT1 (unaryWord (N + 1)); rw [lh_unaryWord] at h
          calc totLen sb ≤ (6 * L + 2) + (L + 1) := h.trans (add_le_add hTs (add_le_add_left hNLeL 1))
            _ = 7 * L + 3 := by
                rw [show (7 : V) = 6 + 1 by norm_num, add_mul, one_mul,
                  show (3 : V) = 2 + 1 by norm_num]; ac_rfl
        have hTake := wPPTakeBits_runV hO (cntReg := rpT1) (dstReg := dst) hdT1.symm (by decide) hdR
          param sb (N + 1) rem M hWsb hRemW
          (by simp only [sb, slotSet, ↓reduceIte])
          (by simp only [sb, slotSet, show rpRev ≠ rpT1 by decide, ↓reduceIte, hsRev])
          (by simp only [sb, slotSet, hdT1, ↓reduceIte, hsDst]) (by
            calc totLen sb + (N + 1) + lh rem ≤ (7 * L + 3) + (L + 1) + L :=
                  add_le_add (add_le_add hTsb (add_le_add_left hNLeL 1)) hRemLe
              _ = 9 * L + 4 := by
                  rw [show (9 : V) = 7 + 1 + 1 by norm_num, add_mul, add_mul, one_mul,
                    show (4 : V) = 3 + 1 by norm_num]; ac_rfl
              _ ≤ M := add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num))
        constructor
        · intro hLen
          have hTk := (hTake.1 hLen).weaken (b2 := (L + 2) * (3 * wUnit RPP M))
            (Arithmetic.mul_le_mul_right (by rw [add_assoc, one_add_one_eq_two]; exact add_le_add_left hNLeL 2))
          have hRem'W : Word rem' := sliceWord_word hRemW (le_of_eq (by rw [add_comm, sub_add_self_of_le hLen]))
          have hw'W : Word w' := sliceWord_word hRemW (by rwa [zero_add])
          have hSNextEq : slotSet (slotSet (slotSet sb rpT1 0) rpRev (revWord rem')) dst w' = sNext := by
            dsimp only [sb, sNext]; rw [slotSet_same, slotSet_eq_self hsT1]
          rw [hSNextEq] at hTk
          refine ⟨allWords_slotSet (allWords_slotSet hWs (revWord_word hRem'W)) hw'W, ?_,
            fun hTail => WRunV.seq_cont hCopy (WRunV.seq_cont hPush (WRunV.seq_cont hTk hTail))⟩
          have a2 : totLen (slotSet s rpRev (revWord rem')) ≤ totLen s := totLen_slotSet_le_of_le (by
            rw [hsRev, lh_revWord hRemW, lh_revWord hRem'W]; dsimp only [rem']; rw [sliceWord_lh]
            exact (le_self_add (b := N + 1)).trans (le_of_eq (sub_add_self_of_le hLen)))
          have a3 := totLen_slotSet_le_add (slotSet s rpRev (revWord rem')) dst w'
          rw [show lh w' = N + 1 by exact sliceWord_lh _ _ _] at a3
          exact a3.trans (add_le_add a2 (add_le_add_left hNLeL 1))
        · intro hLt tailNext
          obtain ⟨regsEnd, hTkR⟩ := hTake.2 hLt
          have hTkR' := hTkR.weaken (b2 := (L + 2) * (3 * wUnit RPP M))
            (Arithmetic.mul_le_mul_right (add_le_add_left hRemLe 2))
          exact ⟨regsEnd, WRunV.seq_cont hCopy (WRunV.seq_cont hPush (WRunV.seq_halt (by decide) hTkR'))⟩
      have hTakeLen : ∀ {r w : V}, w ≤ lh r → w + lh (sliceWord r w (lh r - w)) = lh r :=
        fun {r w} hw => by rw [sliceWord_lh, add_comm]; exact sub_add_self_of_le hw
      -- Step 4: take N + 1 bits into rpU
      have hRem2Le : lh rem2 ≤ L := (le_add_self.trans (le_of_eq (hTakeLen hLen1))).trans hRem1Le
      have hStep4 := hTakeN1 (dst := rpU) (by decide) (by decide)
        hWs4 (hTs4.trans ((Arithmetic.mul_le_mul_right (by norm_num)).trans le_self_add))
        hRem2W hRem2Le rfl rfl rfl rfl rfl
      by_cases hLen2 : N + 1 ≤ lh rem2
      · obtain ⟨hWs6, hTs6', hRun4⟩ := hStep4.1 hLen2
        let rem3 := sliceWord rem2 (N + 1) (lh rem2 - (N + 1))
        let uW := sliceWord rem2 0 (N + 1)
        let s6 := slotSet (slotSet s4 rpRev (revWord rem3)) rpU uW
        have hRem3W : Word rem3 := sliceWord_word hRem2W (le_of_eq (by rw [add_comm, sub_add_self_of_le hLen2]))
        have huWW : Word uW := sliceWord_word hRem2W (by rwa [zero_add])
        have hTs6 : totLen s6 ≤ 5 * L + 1 := by
          calc totLen s6 ≤ totLen s4 + (L + 1) := hTs6'
            _ ≤ 4 * L + (L + 1) := add_le_add_left hTs4 _
            _ = 5 * L + 1 := by rw [show (5 : V) = 4 + 1 by norm_num, add_mul, one_mul]; ac_rfl
        have rej7 : ∀ {regsEnd : Fin RPP → V} {b : V},
            WRunV hO tail7 param s6 regsEnd 2 b → b ≤ B7 →
            evalOracle OVal hO param (vCodeTMPPP : V) z T = 1 := fun h hb =>
          rej5 (hRun4 h) (by dsimp only [B5]; exact add_le_add_right (add_le_add_right (add_le_add_right hb _) _) _)
        -- Step 5: take N + 1 bits into rpV
        have hRem3Le : lh rem3 ≤ L := (le_add_self.trans (le_of_eq (hTakeLen hLen2))).trans hRem2Le
        have hStep5 := hTakeN1 (dst := rpV) (by decide) (by decide)
          hWs6 (hTs6.trans (add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num)))
          hRem3W hRem3Le rfl rfl rfl rfl rfl
        by_cases hLen3 : N + 1 ≤ lh rem3
        · obtain ⟨hWs8, hTs8', hRun5⟩ := hStep5.1 hLen3
          let rem4 := sliceWord rem3 (N + 1) (lh rem3 - (N + 1))
          let vW := sliceWord rem3 0 (N + 1)
          let s8 := slotSet (slotSet s6 rpRev (revWord rem4)) rpV vW
          have hRem4W : Word rem4 := sliceWord_word hRem3W (le_of_eq (by rw [add_comm, sub_add_self_of_le hLen3]))
          have hvWW : Word vW := sliceWord_word hRem3W (by rwa [zero_add])
          have hTs8 : totLen s8 ≤ 6 * L + 2 := by
            calc totLen s8 ≤ totLen s6 + (L + 1) := hTs8'
              _ ≤ (5 * L + 1) + (L + 1) := add_le_add_left hTs6 _
              _ = 6 * L + 2 := by
                  rw [show (6 : V) = 5 + 1 by norm_num, add_mul, one_mul,
                    show (2 : V) = 1 + 1 by norm_num]; ac_rfl
          have rej9 : ∀ {regsEnd : Fin RPP → V} {b : V},
              WRunV hO tail9 param s8 regsEnd 2 b → b ≤ B9 →
              evalOracle OVal hO param (vCodeTMPPP : V) z T = 1 := fun h hb =>
            rej7 (hRun5 h) (by dsimp only [B7]; exact add_le_add_right (add_le_add_right (add_le_add_right hb _) _) _)
          -- Exact length relation: lh rem4 = 0 ↔ lh rem1 = 3 * N + 2
          have hRem1Sum : lh rem1 = N + (N + 1) + (N + 1) + lh rem4 := by
            rw [← hTakeLen hLen1, ← hTakeLen hLen2, ← hTakeLen hLen3]; ac_rfl
          have hS8Rev : s8 rpRev = revWord rem4 := by
            dsimp only [s8]; simp only [slotSet, show rpRev ≠ rpV by decide, ↓reduceIte]
          by_cases hRem4Zero : lh rem4 = 0
          · have hRem4Eq0 : rem4 = 0 := by
              apply word_ext hRem4W word_zero (by simpa using hRem4Zero)
              intro i hi; rw [hRem4Zero] at hi; exact absurd hi (not_lt_of_ge (Arithmetic.zero_le i))
            have hPopEmpty := (WRunV.popBranch_empty (r := rpRev) (on0 := .haltReject) (on1 := .haltReject)
              hWs8 (show s8 rpRev = 0 by rw [hS8Rev, hRem4Eq0]; simp [revWord])
              (WRunV.nop hO param s8)).weaken
              (b2 := 2 * wUnit RPP M) (by
                rw [two_mul]
                exact add_le_add (pp_unit_bound (hTs8.trans (add_le_add (Arithmetic.mul_le_mul_right (by norm_num))
                  (by norm_num)))) (one_le_wUnit RPP M))
            -- Check uW ≠ vW
            have hCheckNeq := wPPCheckNeq_runV hO param s8 uW vW (N + 1) M hWs8
              rfl rfl (sliceWord_lh _ _ _) (sliceWord_lh _ _ _)
              ⟨rfl, rfl, rfl, rfl⟩ (by
                calc 2 * totLen s8 + 4 * (N + 1) + 8
                    ≤ 2 * (8 * L + 4) + 4 * (L + 1) + 8 :=
                      add_le_add_left (add_le_add
                        (Arithmetic.mul_le_mul_left (hTs8.trans (add_le_add
                          (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num))))
                        (Arithmetic.mul_le_mul_left (add_le_add_left hNLeL 1))) 8
                  _ = 20 * L + 20 := by
                      rw [mul_add, mul_add, ← mul_assoc 2 8, show (2 : V) * 8 = 16 by norm_num,
                        show (2 : V) * 4 = 8 by norm_num, mul_one]
                      nth_rw 1 [show (20 : V) = 16 + 4 by norm_num]
                      rw [add_mul, show (20 : V) = 8 + 4 + 8 by norm_num]; ac_rfl
                  _ ≤ M := add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num))
            -- Establish exact z = pairWordHFS xW yW and uW, vW slices
            let yW := sliceWord rem1 N (2 * N + 2)
            have hRem1Len : lh rem1 = 3 * N + 2 := by
              rw [hRem1Sum, hRem4Zero, add_zero, show (3 : V) = 1 + 1 + 1 by norm_num,
                show (2 : V) = 1 + 1 by norm_num]; simp only [add_mul, one_mul]; ac_rfl
            have hyWW : Word yW := sliceWord_word hRem1W (le_of_eq (by
              rw [hRem1Len, show (3 : V) = 1 + 2 by norm_num, add_mul, one_mul]; ac_rfl))
            have hyWLen : lh yW = 2 * N + 2 := sliceWord_lh rem1 N (2 * N + 2)
            have hrem2Eq : rem2 = yW := by
              dsimp only [rem2, yW]; congr 1
              exact (add_left_inj N).mp ((sub_add_self_of_le hLen1).trans (by
                rw [hRem1Len, show (3 : V) = 2 + 1 by norm_num, add_mul, one_mul]; ac_rfl))
            have huSlice : uW = sliceWord yW 0 (N + 1) := by
              rw [show uW = sliceWord rem2 0 (N + 1) from rfl, hrem2Eq]
            have hvSlice : vW = sliceWord yW (N + 1) (N + 1) := by
              have h2 : (N + 1) + (N + 1) = 2 * N + 2 := by
                rw [two_mul, show (2 : V) = 1 + 1 by norm_num]; ac_rfl
              have hSub2Y : lh yW - (N + 1) = N + 1 := (add_left_inj (N + 1)).mp
                ((sub_add_self_of_le (hrem2Eq ▸ hLen2)).trans (hyWLen.trans h2.symm))
              have hRem3Eq : rem3 = sliceWord yW (N + 1) (N + 1) := by
                dsimp only [rem3]; rw [hrem2Eq, hSub2Y]
              change sliceWord rem3 0 (N + 1) = _
              rw [hRem3Eq, sliceWord_sliceWord hyWW (le_of_eq (h2.trans hyWLen.symm))
                (by rw [zero_add]), add_zero]
            have hzIsPair : z = pairWordHFS xW yW := by
              have hrem1Eq : rem1 = concatWord xW yW := by
                have hlxW : lh xW = N := sliceWord_lh rem1 0 N
                have hwxW : wlen xW = N := (length_of_word hxWW).trans hlxW
                have hwyW : wlen yW = 2 * N + 2 := (length_of_word hyWW).trans hyWLen
                apply word_ext hRem1W (concatWord_word xW yW) (by
                  rw [concatWord_lh, hwxW, hwyW, hRem1Len,
                    show (3 : V) = 1 + 2 by norm_num, add_mul, one_mul]; ac_rfl)
                intro i hi; rw [hRem1Len] at hi
                by_cases hiN : i < N
                · rw [concatWord_znth_left xW yW (hwxW.symm ▸ hiN),
                    norm_of_word hxWW, sliceWord_znth rem1 0 N i hiN, zero_add]
                · obtain ⟨j, hj⟩ := le_iff_exists_add.mp (le_of_not_gt hiN)
                  have hjLt : j < 2 * N + 2 := by
                    rw [hj] at hi
                    have h3 : 3 * N + 2 = N + (2 * N + 2) := by
                      rw [show (3 : V) = 1 + 2 by norm_num, add_mul, one_mul]; ac_rfl
                    rw [h3] at hi; exact (add_lt_add_iff_left N).mp hi
                  rw [hj, ← hwxW, concatWord_znth_right xW yW (hwyW.symm ▸ hjLt),
                    norm_of_word hyWW, hwxW, sliceWord_znth rem1 N (2 * N + 2) j hjLt]
              exact word_eq_pairWordHFS_of_slices hz hxWW hyWW hNLt hAll1 hZN0
                (sliceWord_lh rem1 0 N) hrem1Eq
            have hyEqOf : ∀ {x' y' : V}, Word x' → Word y' → lh x' = N →
                rem1 = concatWord x' y' → y' = yW := fun {x' y'} hx' hy' hlx' hrem' => by
              have h1' := sliceWord_concat_right hx' hy'
              rw [← hrem', hlx'] at h1'
              dsimp only [yW]; rw [← h1']; congr 1
              have h3 : N + lh y' = N + (2 * N + 2) := by
                calc N + lh y' = lh rem1 := by
                      rw [hrem', concatWord_lh, length_of_word hx', length_of_word hy', hlx']
                  _ = 3 * N + 2 := hRem1Len
                  _ = N + (2 * N + 2) := by rw [show (3 : V) = 1 + 2 by norm_num, add_mul, one_mul]; ac_rfl
              exact (add_right_inj N).mp h3
            have rej10 : ∀ {regsEnd : Fin RPP → V} {b : V},
                WRunV hO tail10 param s8 regsEnd 2 b → b ≤ B10 →
                evalOracle OVal hO param (vCodeTMPPP : V) z T = 1 := fun h hb =>
              rej9 (WRunV.seq_cont hPopEmpty h) (add_le_add_right hb _)
            by_cases huv : uW ≠ vW
            · have hNeqRun := (hCheckNeq.1 huv).weaken (b2 := (4 * (L + 1) + 16) * (6 * wUnit RPP M))
                (Arithmetic.mul_le_mul_right
                  (add_le_add_left (Arithmetic.mul_le_mul_left (add_le_add_left hNLeL 1)) 16))
              have hQLoop := wPPQueryLoop_runV hO param s8 N uW vW M hWs8
                rfl rfl rfl (sliceWord_lh _ _ _) (sliceWord_lh _ _ _)
                ⟨rfl, rfl, rfl, rfl⟩ (by
                  calc 2 * totLen s8 + 12 * N + 24 ≤ 2 * (8 * L + 4) + 12 * L + 24 :=
                        add_le_add_left (add_le_add
                          (Arithmetic.mul_le_mul_left (hTs8.trans (add_le_add
                            (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num))))
                          (Arithmetic.mul_le_mul_left hNLeL)) 24
                    _ = 28 * L + 32 := by
                        rw [mul_add, ← mul_assoc 2 8, show (2 : V) * 8 = 16 by norm_num,
                          show (2 : V) * 4 = 8 by norm_num, show (28 : V) = 16 + 12 by norm_num, add_mul]
                        have h32 : (8 : V) + 24 = 32 := by norm_num
                        rw [← h32]; ac_rfl
                    _ ≤ M := add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num))
              by_cases hAgree : ∀ i < N, (OVal param (concatWord (unaryWord i ⁀' 0) uW) = 1 ↔
                  OVal param (concatWord (unaryWord i ⁀' 0) vW) = 1)
              · obtain ⟨regsEnd, hWend, hQRun⟩ := hQLoop.1 hAgree
                have hQRun' := hQRun.weaken (b2 := (L + 2) * ((6 * L + 24) * (5 * wUnit RPP M)))
                  (mul_le_mul_v (add_le_add_left hNLeL 2)
                    (Arithmetic.mul_le_mul_right (add_le_add_left (Arithmetic.mul_le_mul_left hNLeL) 24)))
                have hFull : WRunV hO vProgTMPPP param regsInit regsEnd 1 BFull :=
                  WRunV.seq_cont hRevMove
                    (WRunV.seq_cont (hParse.weaken (Arithmetic.mul_le_mul_right (add_le_add_left hNLeL 3)))
                    (WRunV.seq_cont hCopyN1 (WRunV.seq_cont hTk1 (hRun4 (hRun5
                    (WRunV.seq_cont hPopEmpty (WRunV.seq_cont hNeqRun
                    (WRunV.seq_cont hQRun' (WRunV.haltAccept hO param regsEnd)))))))))
                have h2 := hLiftAcc hWend hFull (le_refl BFull)
                refine ⟨by rw [h2]; norm_num, ⟨fun _ => ⟨xW, yW, hxWW, hyWW, hzIsPair,
                  by rw [hyWLen, show lh xW = N by exact sliceWord_lh _ _ _],
                  by simpa only [show lh xW = N by exact sliceWord_lh _ _ _, ← huSlice, ← hvSlice]
                      using ⟨huv, hAgree⟩⟩,
                  fun _ => h2⟩⟩
              · have hExDis : ∃ i < N, ¬(OVal param (concatWord (unaryWord i ⁀' 0) uW) = 1 ↔
                    OVal param (concatWord (unaryWord i ⁀' 0) vW) = 1) := by
                  obtain ⟨i0, hi0⟩ := Classical.not_forall.mp hAgree
                  obtain ⟨hi0Lt, hDis0⟩ := Classical.not_imp.mp hi0
                  exact ⟨i0, hi0Lt, hDis0⟩
                obtain ⟨regsEnd, hQRun⟩ := hQLoop.2 hExDis
                have hQRun' := hQRun.weaken (b2 := (L + 2) * ((6 * L + 24) * (5 * wUnit RPP M)))
                  (mul_le_mul_v (add_le_add_left hNLeL 2)
                    (Arithmetic.mul_le_mul_right (add_le_add_left (Arithmetic.mul_le_mul_left hNLeL) 24)))
                have h1 := rej10 (WRunV.seq_cont hNeqRun (WRunV.seq_halt (by decide) hQRun'))
                  (add_le_add_right le_self_add _)
                refine hRejClose h1 fun x' y' hx' hy' hz' _ _ hAg' => ?_
                obtain ⟨hlx', hrem'⟩ := hPairForces x' y' hx' hy' hz'
                have hyEq' := hyEqOf hx' hy' hlx' hrem'
                obtain ⟨i0, hi0, hDis0⟩ := hExDis
                exact absurd (by simpa only [hlx', hyEq', ← huSlice, ← hvSlice] using hAg' i0 (hlx'.symm ▸ hi0)) hDis0
            · push Not at huv
              obtain ⟨regsEnd, hNeqRej⟩ := hCheckNeq.2 huv
              have hNeqRej' := hNeqRej.weaken (b2 := (4 * (L + 1) + 16) * (6 * wUnit RPP M))
                (Arithmetic.mul_le_mul_right
                  (add_le_add_left (Arithmetic.mul_le_mul_left (add_le_add_left hNLeL 1)) 16))
              have h1 := rej10 (WRunV.seq_halt (by decide) hNeqRej') le_self_add
              refine hRejClose h1 fun x' y' hx' hy' hz' _ huv' _ => ?_
              obtain ⟨hlx', hrem'⟩ := hPairForces x' y' hx' hy' hz'
              have hyEq' := hyEqOf hx' hy' hlx' hrem'
              exact absurd (by simpa only [hlx', hyEq', ← huSlice, ← hvSlice] using huv) huv'
          · -- lh rem4 > 0: popBranch rpRev rejects!
            have hPos : 0 < lh rem4 := lt_of_le_of_ne (Arithmetic.zero_le _) (Ne.symm hRem4Zero)
            obtain ⟨_, hRem4', hb4, hPeel4⟩ := revWord_slice_peel hRem4W hPos
            rw [Arithmetic.sub_zero, sliceWord_self hRem4W.1, zero_add] at hPeel4
            rw [zero_add] at hRem4'
            have hPopRej : WRunV hO (.popBranch rpRev .nop .haltReject .haltReject) param s8
                (slotSet s8 rpRev (revWord (sliceWord rem4 1 (lh rem4 - 1)))) 2 (2 * wUnit RPP M) :=
              (WRunV.popBranch_bit (r := rpRev) (onE := .nop) (on0 := .haltReject) (on1 := .haltReject)
                hWs8 (revWord_word hRem4') hb4
                (show s8 rpRev = revWord (sliceWord rem4 1 (lh rem4 - 1)) ⁀' znth rem4 0 from
                  hS8Rev.trans hPeel4)
                (by rcases hb4 with h0 | h1 <;>
                      [simp only [h0, ↓reduceIte]; simp only [h1, Arithmetic.one_ne_zero, ↓reduceIte]] <;>
                    exact WRunV.haltReject hO param _)).weaken
                (by rw [two_mul]; exact add_le_add (pp_unit_bound (hTs8.trans (add_le_add
                  (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num)))) (one_le_wUnit RPP M))
            have h1 := rej9 (WRunV.seq_halt (by decide) hPopRej) le_self_add
            refine hRejClose h1 fun x' y' hx' hy' hz' hly' _ _ => ?_
            obtain ⟨hlx', hrem'⟩ := hPairForces x' y' hx' hy' hz'
            have hEqLen : N + (N + 1) + (N + 1) + lh rem4 = N + (N + 1) + (N + 1) + 0 := by
              rw [← hRem1Sum, hrem', concatWord_lh, length_of_word hx', length_of_word hy',
                hly', hlx', two_mul, add_zero, show (2 : V) = 1 + 1 by norm_num]; ac_rfl
            exact absurd ((add_right_inj (N + (N + 1) + (N + 1))).mp hEqLen) hRem4Zero
        · -- lh rem3 < N + 1: hStep5 rejects!
          obtain ⟨regsEnd, hRun5R⟩ := hStep5.2 (lt_of_not_ge hLen3) tail9
          have h1 := rej7 hRun5R (by dsimp only [B7]; exact add_le_add_right (add_le_add_right le_self_add _) _)
          refine hRejClose h1 fun x' y' hx' hy' hz' hly' _ _ => ?_
          obtain ⟨hlx', hrem'⟩ := hPairForces x' y' hx' hy' hz'
          have hR3 : lh rem3 = N + 1 := by
            have e3 : N + ((N + 1) + lh rem3) = N + ((N + 1) + (N + 1)) := by
              rw [hTakeLen hLen2, hTakeLen hLen1, hrem', concatWord_lh, length_of_word hx',
                length_of_word hy', hly', hlx', two_mul, show (2 : V) = 1 + 1 by norm_num]; ac_rfl
            exact (add_right_inj (N + 1)).mp ((add_right_inj N).mp e3)
          exact absurd (le_of_eq hR3.symm) hLen3
      · -- lh rem2 < N + 1: hStep4 rejects!
        obtain ⟨regsEnd, hRun4R⟩ := hStep4.2 (lt_of_not_ge hLen2) tail7
        have h1 := rej5 hRun4R (by dsimp only [B5]; exact add_le_add_right (add_le_add_right le_self_add _) _)
        refine hRejClose h1 fun x' y' hx' hy' hz' hly' _ _ => ?_
        obtain ⟨hlx', hrem'⟩ := hPairForces x' y' hx' hy' hz'
        have hR2 : lh rem2 = 2 * N + 2 := by
          have e1 : N + lh rem2 = lh rem1 := by
            dsimp only [rem2]; rw [sliceWord_lh, add_comm]; exact sub_add_self_of_le hLen1
          have e3 : lh rem1 = N + (2 * N + 2) := by
            rw [hrem', concatWord_lh, length_of_word hx', length_of_word hy', hly', hlx']
          exact (add_right_inj N).mp (e1.trans e3)
        exact absurd (by rw [hR2, two_mul]; exact add_le_add le_self_add (by norm_num)) hLen2
    · -- lh rem1 < N: hTake1 rejects!
      obtain ⟨regsEnd, hTk1R⟩ := hTake1.2 (lt_of_not_ge hLen1)
      have hTk1R' := hTk1R.weaken (b2 := (L + 2) * (3 * wUnit RPP M))
        (Arithmetic.mul_le_mul_right (add_le_add_left hRem1Le 2))
      have h1 := rej3 (WRunV.seq_cont hCopyN1 (WRunV.seq_halt (by decide) hTk1R')) (add_le_add_right le_self_add _)
      refine hRejClose h1 fun x' y' hx' hy' hz' _ _ _ => ?_
      obtain ⟨hlx', hrem'⟩ := hPairForces x' y' hx' hy' hz'
      exact absurd (by rw [hrem', concatWord_lh, length_of_word hx', length_of_word hy', hlx']; exact le_self_add) hLen1
  · -- z has no 0 bit: wPPParseN rejects!
    push Not at hHas0
    have hAll1 : ∀ k < L, znth z k = 1 := fun k hk => bit_eq_one_of_ne_zero (hz.2 k hk) (hHas0 k hk)
    obtain ⟨regsEnd, hRejP⟩ := (wPPParseN_runV hO param z M hz hMParse).1 hAll1
    have h1 := rej1 (WRunV.seq_halt (by decide) hRejP) le_self_add
    refine hRejClose h1 fun x' y' hx' hy' hz' _ _ _ => ?_
    obtain ⟨hLtL, _, hZ0, _⟩ := pairWordHFS_split_props hx' hy' hz'
    exact absurd hZ0 (hHas0 (lh x') hLtL)

/-! ### Pigeonhole Totality & `Peano` Clocking of `vCodeTMPPP` -/

/-- `PR.Blueprint` mapping `(L, a)` to the `L`-bit word whose `i`-th bit is `1` iff `i ∈ a`. -/
def bitsWordBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “z a. z = 0”
  succ := .mkSigma “u z i a. ∃ b, ((i ∈ a ∧ b = 1) ∨ (i ∉ a ∧ b = 0)) ∧ !seqConsDef u z b”

/-- `PR.Blueprint` computing the `k`-bit Horner integer of oracle responses on `(1^i 0 ++ u)` (`i < k`). -/
def oracleBitsBlueprint (OValDef : 𝚺ᴬ₁.Semisentence 3) : PR.Blueprint 2 where
  zero := .mkSigma “z param u. z = 0”
  succ := .mkSigma “r z i param u. ∃ ui ui0 q o b,
    !unaryWordDef.val ui i ∧ !seqConsDef ui0 ui 0 ∧ !concatWordDef.val q ui0 u ∧
    !OValDef.val o param q ∧ ((o = 1 ∧ b = 1) ∨ (o ≠ 1 ∧ b = 0)) ∧ r = 2 * z + b”

/-- `𝚺ᴬ₁` 2-argument oracle-image function `(N, a) ↦ oracleBitsHFS N (bitsWordHFS (N + 1) a)` for `pigeonhole_pa`. -/
def oracleVecOfIdxDef (OValDef : 𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “r N a. ∃ u, !bitsWordBlueprint.resultDef.val u (N + 1) a ∧
    !(oracleBitsBlueprint OValDef).resultDef.val r N 0 u”

private noncomputable def bitsWordConstruction : PR.Construction V bitsWordBlueprint where
  zero := fun _ => 0
  succ := fun v i z => z ⁀' (by classical exact if i ∈ v 0 then 1 else 0)
  zero_defined := .mk fun v => by ptm_evalb_simp [bitsWordBlueprint]
  succ_defined := .mk fun v => by
    ptm_evalb_simp [bitsWordBlueprint]
    by_cases hm : v 2 ∈ v 3 <;> simp [hm, Arithmetic.one_ne_zero]

private noncomputable def bitsWordHFS (L a : V) : V :=
  bitsWordConstruction.result ![a] L

private theorem bitsWordHFS_props (L a : V) :
    Word (bitsWordHFS L a) ∧ lh (bitsWordHFS L a) = L ∧
    ∀ i < L, znth (bitsWordHFS L a) i = (by classical exact if i ∈ a then 1 else 0) := by
  classical
  ptm_fast_pa V
  let φ : ArithmeticSemisentence 2 :=
    “k a. ∃ w lw, !bitsWordBlueprint.resultDef.val w k a ∧ !WordNormalization.wordDef.val w ∧
      !lhDef lw w ∧ lw = k ∧ ∀ i < k, ∃ b, !znthDef b w i ∧ ((i ∈ a ∧ b = 1) ∨ (i ∉ a ∧ b = 0))”
  refine pa_ind_param φ ![a]
    (fun k => Word (bitsWordHFS k a) ∧ lh (bitsWordHFS k a) = k ∧
      ∀ i < k, znth (bitsWordHFS k a) i = if i ∈ a then 1 else 0)
    (fun k => by
      have hRes : ∀ r : V, bitsWordBlueprint.resultDef.val.Evalb ![r, k, a] ↔ r = bitsWordHFS k a := fun r => by
        have h := (bitsWordConstruction (V := V)).result_defined_iff ![r, k, a]
        have hf : (fun i : Fin 1 => (![r, k, a] : Fin 3 → V) i.succ.succ) = ![a] :=
          funext fun ⟨i, hi⟩ => match i with | 0 => rfl | _ + 1 => absurd hi (by omega)
        rw [hf] at h; simpa only [bitsWordHFS, Matrix.cons_val_zero, Matrix.cons_val_one] using h
      ptm_evalb_simp [φ, hRes, WordNormalization.wordDef_eval]
      constructor
      · rintro ⟨hw, hl, hall⟩; refine ⟨hw, hl, fun i hi => ?_⟩
        by_cases hm : i ∈ a
        · left; exact ⟨by simpa using hm, by simpa [hm] using hall i hi⟩
        · right; exact ⟨by simpa using hm, by simpa [hm] using hall i hi⟩
      · rintro ⟨hw, hl, hall⟩; refine ⟨hw, hl, fun i hi => ?_⟩
        rcases hall i hi with ⟨hm, h1⟩ | ⟨hm, h0⟩
        · simp at hm; simp [hm, h1]
        · simp at hm; simp [hm, h0])
    ⟨by simp [bitsWordHFS, bitsWordConstruction, word_zero],
     by simp [bitsWordHFS, bitsWordConstruction],
     fun i hi => absurd hi (not_lt_of_ge (Arithmetic.zero_le i))⟩
    (fun k ih => by
      obtain ⟨hWk, hLhk, hZk⟩ := ih
      have hSucc : bitsWordHFS (k + 1) a = bitsWordHFS k a ⁀' (if k ∈ a then 1 else 0) := by
        simp [bitsWordHFS, bitsWordConstruction]
      have hbLt : (if k ∈ a then (1 : V) else 0) < 2 := by split_ifs <;> norm_num
      refine ⟨hSucc ▸ hWk.append hbLt, by rw [hSucc, hWk.1.lh_seqCons, hLhk], fun i hi => ?_⟩
      rw [hSucc]
      rcases lt_or_eq_of_le (lt_iff_succ_le.mp hi) with hlt | heq
      · have hik : i < k := (add_lt_add_iff_right 1).mp (by simpa using hlt)
        rw [znth_append_old hWk.1 (by rwa [hLhk])]; exact hZk i hik
      · have hik : i = k := (add_left_inj 1).mp heq
        have hLast := znth_append_last (a := if k ∈ a then (1 : V) else 0) hWk.1
        rw [hLhk] at hLast; rw [hik, hLast]) L

private noncomputable def oracleBitsConstruction {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) : PR.Construction V (oracleBitsBlueprint OValDef) where
  zero := fun _ => 0
  succ := fun v i z => 2 * z +
    (by classical exact if OVal (v 0) (concatWord (unaryWord i ⁀' 0) (v 1)) = 1 then 1 else 0)
  zero_defined := .mk fun v => by ptm_evalb_simp [oracleBitsBlueprint]
  succ_defined := .mk fun v => by
    ptm_evalb_simp [oracleBitsBlueprint, hO.iff]
    by_cases h1 : OVal (v 3) (concatWord (unaryWord (v 2) ⁀' 0) (v 4)) = 1 <;> simp [h1, Arithmetic.one_ne_zero]

private noncomputable def oracleBitsHFS {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (param u k : V) : V :=
  (oracleBitsConstruction hO).result ![param, u] k

private theorem oracleBitsHFS_lt_pow2 {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (param u k : V) :
    oracleBitsHFS hO param u k < power 2 k := by
  classical
  ptm_fast_pa V
  let φ : ArithmeticSemisentence 3 :=
    “k param u. ∃ r p, !(oracleBitsBlueprint OValDef).resultDef.val r k param u ∧
      !powerDef.val p k 2 ∧ r < p”
  refine pa_ind_param φ ![param, u] (fun k => oracleBitsHFS hO param u k < power 2 k)
    (fun k => by
      have hRes : ∀ r : V, (oracleBitsBlueprint OValDef).resultDef.val.Evalb ![r, k, param, u] ↔
          r = oracleBitsHFS hO param u k := fun r => by
        have h := (oracleBitsConstruction hO).result_defined_iff ![r, k, param, u]
        have hf : (fun i : Fin 2 => (![r, k, param, u] : Fin 4 → V) i.succ.succ) = ![param, u] :=
          funext fun ⟨i, hi⟩ => match i with | 0 | 1 => rfl | _ + 2 => absurd hi (by omega)
        rw [hf] at h; simpa only [oracleBitsHFS, Matrix.cons_val_zero, Matrix.cons_val_one] using h
      ptm_evalb_simp [φ, hRes])
    (by simp [oracleBitsHFS, oracleBitsConstruction])
    (fun k ih => by
      have hSucc : oracleBitsHFS hO param u (k + 1) =
          2 * oracleBitsHFS hO param u k + (if OVal param (concatWord (unaryWord k ⁀' 0) u) = 1 then 1 else 0) := by
        simp [oracleBitsHFS, oracleBitsConstruction]
      rw [hSucc, power_add, power_one, mul_comm (power 2 k) 2]
      have hle : oracleBitsHFS hO param u k + 1 ≤ power 2 k := lt_iff_succ_le.mp ih
      have hb : (if OVal param (concatWord (unaryWord k ⁀' 0) u) = 1 then (1 : V) else 0) < 2 := by
        split_ifs <;> norm_num
      calc 2 * oracleBitsHFS hO param u k + (if OVal param (concatWord (unaryWord k ⁀' 0) u) = 1 then 1 else 0)
          < 2 * oracleBitsHFS hO param u k + 2 := add_lt_add_right hb _
        _ = 2 * (oracleBitsHFS hO param u k + 1) := by rw [mul_add, mul_one]
        _ ≤ 2 * power 2 k := Arithmetic.mul_le_mul_left hle) k

private theorem oracleBitsHFS_eq_imp_agree {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (param u v k : V) :
    oracleBitsHFS hO param u k = oracleBitsHFS hO param v k →
    ∀ i < k, (OVal param (concatWord (unaryWord i ⁀' 0) u) = 1 ↔
              OVal param (concatWord (unaryWord i ⁀' 0) v) = 1) := by
  classical
  ptm_fast_pa V
  let φ : ArithmeticSemisentence 4 :=
    “k param u v. ∃ ru rv, !(oracleBitsBlueprint OValDef).resultDef.val ru k param u ∧
      !(oracleBitsBlueprint OValDef).resultDef.val rv k param v ∧
      (ru = rv → ∀ i < k, ∃ ui ui0 qu qv ou ov, !unaryWordDef.val ui i ∧ !seqConsDef ui0 ui 0 ∧
        !concatWordDef.val qu ui0 u ∧ !concatWordDef.val qv ui0 v ∧
        !OValDef.val ou param qu ∧ !OValDef.val ov param qv ∧ (ou = 1 ↔ ov = 1))”
  refine pa_ind_param φ ![param, u, v]
    (fun k => oracleBitsHFS hO param u k = oracleBitsHFS hO param v k →
      ∀ i < k, (OVal param (concatWord (unaryWord i ⁀' 0) u) = 1 ↔
                OVal param (concatWord (unaryWord i ⁀' 0) v) = 1))
    (fun k => by
      have hRes : ∀ r w : V, (oracleBitsBlueprint OValDef).resultDef.val.Evalb ![r, k, param, w] ↔
          r = oracleBitsHFS hO param w k := fun r w => by
        have h := (oracleBitsConstruction hO).result_defined_iff ![r, k, param, w]
        have hf : (fun i : Fin 2 => (![r, k, param, w] : Fin 4 → V) i.succ.succ) = ![param, w] :=
          funext fun ⟨i, hi⟩ => match i with | 0 | 1 => rfl | _ + 2 => absurd hi (by omega)
        rw [hf] at h; simpa only [oracleBitsHFS, Matrix.cons_val_zero, Matrix.cons_val_one] using h
      ptm_evalb_simp [φ, hRes, hO.iff])
    (fun _ i hi => absurd hi (not_lt_of_ge (Arithmetic.zero_le i)))
    (fun k ih hEq i hi => by
      have hSu : oracleBitsHFS hO param u (k + 1) =
          2 * oracleBitsHFS hO param u k + (if OVal param (concatWord (unaryWord k ⁀' 0) u) = 1 then 1 else 0) := by
        simp [oracleBitsHFS, oracleBitsConstruction]
      have hSv : oracleBitsHFS hO param v (k + 1) =
          2 * oracleBitsHFS hO param v k + (if OVal param (concatWord (unaryWord k ⁀' 0) v) = 1 then 1 else 0) := by
        simp [oracleBitsHFS, oracleBitsConstruction]
      rw [hSu, hSv] at hEq
      have hSplit : oracleBitsHFS hO param u k = oracleBitsHFS hO param v k ∧
          (if OVal param (concatWord (unaryWord k ⁀' 0) u) = 1 then (1 : V) else 0) =
          (if OVal param (concatWord (unaryWord k ⁀' 0) v) = 1 then 1 else 0) := by
        have hBit : ∀ a1 a2 b1 b2 : V, b1 < 2 → b2 < 2 → 2 * a1 + b1 = 2 * a2 + b2 → a1 = a2 ∧ b1 = b2 := by
          intro a1 a2 b1 b2 hb1 hb2 he
          have hLtImp : ∀ x y bx by_ : V, bx < 2 → x < y → 2 * x + bx < 2 * y + by_ := fun x y bx by_ hbx hxy =>
            lt_of_lt_of_le (add_lt_add_right hbx _) ((le_of_eq (by rw [mul_add, mul_one] :
              2 * x + 2 = 2 * (x + 1))).trans ((Arithmetic.mul_le_mul_left (lt_iff_succ_le.mp hxy)).trans
              le_self_add))
          have ha : a1 = a2 := by
            rcases lt_trichotomy a1 a2 with hlt | rfl | hgt
            · exact absurd he (ne_of_lt (hLtImp _ _ _ _ hb1 hlt))
            · rfl
            · exact absurd he (ne_of_gt (hLtImp _ _ _ _ hb2 hgt))
          rw [ha] at he; exact ⟨ha, (add_right_inj (2 * a2)).mp he⟩
        exact hBit _ _ _ _ (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) hEq
      rcases lt_or_eq_of_le (lt_iff_succ_le.mp hi) with hlt | heq
      · exact ih hSplit.1 i ((add_lt_add_iff_right 1).mp (by simpa using hlt))
      · have hik : i = k := (add_left_inj 1).mp heq
        rw [hik]; have hb := hSplit.2
        by_cases hu1 : OVal param (concatWord (unaryWord k ⁀' 0) u) = 1 <;>
        by_cases hv1 : OVal param (concatWord (unaryWord k ⁀' 0) v) = 1 <;>
          simp [hu1, hv1, Arithmetic.one_ne_zero] at hb ⊢) k

/-- First-order Pigeonhole collision existence in `Peano` for any `𝚺ᴬ₁`-defined oracle `OVal`:
for every bit-length `N : V`, there exists a normalized witness `y` of length `2 * N + 2` whose
two `(N + 1)`-bit halves `u ≠ v` produce identical oracle responses on all `i < N`. -/
theorem tm_ppp_pigeonhole {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (N : V) :
    ∃ y : V, Word y ∧ lh y = 2 * N + 2 ∧
      let u := sliceWord y 0 (N + 1)
      let v := sliceWord y (N + 1) (N + 1)
      u ≠ v ∧ ∀ i < N,
        (OVal 0 (concatWord (unaryWord i ⁀' 0) u) = 1 ↔
         OVal 0 (concatWord (unaryWord i ⁀' 0) v) = 1) := by
  classical
  ptm_fast_pa V
  let F : V → V → V := fun n a => oracleBitsHFS hO 0 (bitsWordHFS (n + 1) a) n
  have hFDef : 𝚺ᴬ₁-Function₂[V] F via oracleVecOfIdxDef OValDef := .mk fun v => by
    have h1 : ∀ u : V, bitsWordBlueprint.resultDef.val.Evalb ![u, v 1 + 1, v 2] ↔
        u = bitsWordHFS (v 1 + 1) (v 2) := fun u => by
      have h := (bitsWordConstruction (V := V)).result_defined_iff ![u, v 1 + 1, v 2]
      have hf : (fun i : Fin 1 => (![u, v 1 + 1, v 2] : Fin 3 → V) i.succ.succ) = ![v 2] :=
        funext fun ⟨i, hi⟩ => match i with | 0 => rfl | _ + 1 => absurd hi (by omega)
      rw [hf] at h; simpa only [bitsWordHFS, Matrix.cons_val_zero, Matrix.cons_val_one] using h
    have h2 : ∀ r u : V, (oracleBitsBlueprint OValDef).resultDef.val.Evalb ![r, v 1, 0, u] ↔
        r = oracleBitsHFS hO 0 u (v 1) := fun r u => by
      have h := (oracleBitsConstruction hO).result_defined_iff ![r, v 1, 0, u]
      have hf : (fun i : Fin 2 => (![r, v 1, 0, u] : Fin 4 → V) i.succ.succ) = ![0, u] :=
        funext fun ⟨i, hi⟩ => match i with | 0 | 1 => rfl | _ + 2 => absurd hi (by omega)
      rw [hf] at h; simpa only [oracleBitsHFS, Matrix.cons_val_zero, Matrix.cons_val_one] using h
    ptm_evalb_simp [oracleVecOfIdxDef, h1, h2, F]
  obtain ⟨a, b, hab, hbLe, hFeq⟩ :=
    pigeonhole_pa (ODef := oracleVecOfIdxDef OValDef) (O := F) (hO := hFDef)
      (n := N) (m := power 2 N) (fun a _ => oracleBitsHFS_lt_pow2 hO 0 (bitsWordHFS (N + 1) a) N)
  let u := bitsWordHFS (N + 1) a
  let v := bitsWordHFS (N + 1) b
  obtain ⟨huW, hlu, hzu⟩ := bitsWordHFS_props (N + 1) a
  obtain ⟨hvW, hlv, hzv⟩ := bitsWordHFS_props (N + 1) b
  have huv : u ≠ v := by
    intro hEq
    have hLtExpB : b < Exp.exp (N + 1) := by
      rw [← power_two_eq_exp, power_add, power_one]
      have hPos : 0 < power 2 N := power_pos (by norm_num) N
      calc b ≤ power 2 N := hbLe
        _ < power 2 N + power 2 N := lt_add_of_pos_right _ hPos
        _ = power 2 N * 2 := by rw [mul_comm, two_mul]
    have hLtExpA : a < Exp.exp (N + 1) := lt_trans hab hLtExpB
    apply ne_of_lt hab
    refine mem_ext fun i => ?_
    by_cases hi : i < N + 1
    · have hz := congrArg (fun w => znth w i) hEq
      rw [hzu i hi, hzv i hi] at hz
      by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;> simp [ha, hb, Arithmetic.one_ne_zero] at hz ⊢
    · exact iff_of_false (fun hm => hi (lt_exp_iff.mp hLtExpA i hm)) (fun hm => hi (lt_exp_iff.mp hLtExpB i hm))
  let y := concatWord u v
  have hyW : Word y := concatWord_word u v
  have hly : lh y = 2 * N + 2 := by
    dsimp only [y]; rw [concatWord_lh, length_of_word huW, length_of_word hvW, hlu, hlv, two_mul]
    rw [show (2 : V) = 1 + 1 by norm_num]; ac_rfl
  have huSl : sliceWord y 0 (N + 1) = u := by simpa [y, hlu] using sliceWord_concat_left huW hvW
  have hvSl : sliceWord y (N + 1) (N + 1) = v := by simpa [y, hlu, hlv] using sliceWord_concat_right huW hvW
  exact ⟨y, hyW, hly, by rw [huSl, hvSl]; exact ⟨huv, oracleBitsHFS_eq_imp_agree hO 0 u v N hFeq⟩⟩

end PhysicalTMPPPVerifier

/-! ### Part 3: Linear-Step Baseline `PPP^O` Solver & Fallback Block (`baseTMPPPSolverCode`) -/

/-- `PR.Blueprint` building the all-zero binary word `0^n`. -/
def zeroWordBlueprint : PR.Blueprint 0 where
  zero := .mkSigma “z. z = 0”
  succ := .mkSigma “u z i. !seqConsDef u z 0”

/-- `PR.Blueprint` building a tape stack of `k` ones (`1 ∷ 1 ∷ ... ∷ 0`). -/
def oneTapeBlueprint : PR.Blueprint 0 where
  zero := .mkSigma “z. z = 0”
  succ := .mkSigma “u z i. !adjoinDef u 1 z”

/-- 12-state physical two-tape baseline solver outputting `0^{2 * |x| + 1} 1` in `8 * |x| + 6` transitions. -/
def baseTMPPPSolverProg : OracleTapeMachine.Program :=
  [ rowW (3, 3, 5) (1, 1, 9) (1, 1, 9),
    rowAll (2, 2, 7),
    rowAll (0, 0, 2),
    rowAll (4, 4, 1),
    rowAll (5, 5, 4),
    rowAll (6, 6, 1),
    rowAll (7, 7, 6),
    rowQ (11, 11, 5) (8, 8, 4) (8, 8, 4),
    rowAll (9, 9, 1),
    rowAll (10, 10, 4),
    rowAll (6, 6, 1),
    rowAll (0, 0, 0) ]

/-- Encoded `OracleTapeMachine` program code for `baseTMPPPSolverProg`. -/
def baseTMPPPSolverCode : Nat := Encodable.encode baseTMPPPSolverProg

/-- `𝚺ᴬ₁` graph formula for a constant 9-entry `OracleTapeMachine` row. -/
def hfsRowAllDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “r i. ∃ s1 s2 s3 s4 s5 s6 s7 s8,
    !adjoinDef s1 i 0 ∧ !adjoinDef s2 i s1 ∧ !adjoinDef s3 i s2 ∧ !adjoinDef s4 i s3 ∧
    !adjoinDef s5 i s4 ∧ !adjoinDef s6 i s5 ∧ !adjoinDef s7 i s6 ∧ !adjoinDef s8 i s7 ∧ !adjoinDef r i s8”

/-- `𝚺ᴬ₁` graph formula for a work-head-branching 9-entry `OracleTapeMachine` row. -/
def hfsRowWDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “r i0 i1 i2. ∃ s1 s2 s3 s4 s5 s6 s7 s8,
    !adjoinDef s1 i2 0 ∧ !adjoinDef s2 i2 s1 ∧ !adjoinDef s3 i2 s2 ∧ !adjoinDef s4 i1 s3 ∧
    !adjoinDef s5 i1 s4 ∧ !adjoinDef s6 i1 s5 ∧ !adjoinDef s7 i0 s6 ∧ !adjoinDef s8 i0 s7 ∧ !adjoinDef r i0 s8”

/-- `𝚺ᴬ₁` graph formula for a query-head-branching 9-entry `OracleTapeMachine` row. -/
def hfsRowQDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “r i0 i1 i2. ∃ s1 s2 s3 s4 s5 s6 s7 s8,
    !adjoinDef s1 i2 0 ∧ !adjoinDef s2 i1 s1 ∧ !adjoinDef s3 i0 s2 ∧ !adjoinDef s4 i2 s3 ∧
    !adjoinDef s5 i1 s4 ∧ !adjoinDef s6 i0 s5 ∧ !adjoinDef s7 i2 s6 ∧ !adjoinDef s8 i1 s7 ∧ !adjoinDef r i0 s8”

/-- `𝚺ᴬ₁` graph formula for the `j`-th row of the shifted 12-state fallback block at base state `B`. -/
def fallbackRowDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “r B j. ∃ p0 p1 p2,
    (j = 0 ∧ !packDef p0 (B + 3) (B + 3) 5 ∧ !packDef p1 (B + 1) (B + 1) 9 ∧ !hfsRowWDef r p0 p1 p1) ∨
    (j = 1 ∧ !packDef p0 (B + 2) (B + 2) 7 ∧ !hfsRowAllDef r p0) ∨
    (j = 2 ∧ !packDef p0 B B 2 ∧ !hfsRowAllDef r p0) ∨
    (j = 3 ∧ !packDef p0 (B + 4) (B + 4) 1 ∧ !hfsRowAllDef r p0) ∨
    (j = 4 ∧ !packDef p0 (B + 5) (B + 5) 4 ∧ !hfsRowAllDef r p0) ∨
    (j = 5 ∧ !packDef p0 (B + 6) (B + 6) 1 ∧ !hfsRowAllDef r p0) ∨
    (j = 6 ∧ !packDef p0 (B + 7) (B + 7) 6 ∧ !hfsRowAllDef r p0) ∨
    (j = 7 ∧ !packDef p0 (B + 11) (B + 11) 5 ∧ !packDef p1 (B + 8) (B + 8) 4 ∧ !hfsRowQDef r p0 p1 p1) ∨
    (j = 8 ∧ !packDef p0 (B + 9) (B + 9) 1 ∧ !hfsRowAllDef r p0) ∨
    (j = 9 ∧ !packDef p0 (B + 10) (B + 10) 4 ∧ !hfsRowAllDef r p0) ∨
    (j = 10 ∧ !packDef p0 (B + 6) (B + 6) 1 ∧ !hfsRowAllDef r p0) ∨
    (11 ≤ j ∧ !packDef p0 0 0 0 ∧ !hfsRowAllDef r p0)”

section BaselineSolver
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]

private noncomputable def zeroWordConstruction : PR.Construction V zeroWordBlueprint where
  zero := fun _ => 0
  succ := fun _ _ z => z ⁀' 0
  zero_defined := .mk fun _ => by ptm_evalb_simp [zeroWordBlueprint]
  succ_defined := .mk fun _ => by ptm_evalb_simp [zeroWordBlueprint]

/-- All-zero normalized binary word `0^n` of length `n`. -/
noncomputable def zeroWord (n : V) : V := zeroWordConstruction.result ![] n

/-- Canonical collision witness `0^{2 * N + 1} 1` for an identically-zero oracle. -/
noncomputable def canonTMPPPWitness (N : V) : V := zeroWord (2 * N + 1) ⁀' 1

private theorem zeroWordDef_eval (r n : V) :
    zeroWordBlueprint.resultDef.val.Evalb ![r, n] ↔ r = zeroWord n := by
  have h := (zeroWordConstruction (V := V)).result_defined_iff ![r, n]
  have hf : (fun i : Fin 0 => (![r, n] : Fin 2 → V) i.succ.succ) = ![] :=
    funext fun i => Fin.elim0 i
  rw [hf] at h; simpa only [zeroWord, Matrix.cons_val_zero, Matrix.cons_val_one] using h

/-- Evaluation correspondence for `runOracleBlueprint.resultDef` in any `Peano` model. -/
theorem ptm_runOracle_eval {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (r t0 e param s0 : V) :
    (runOracleBlueprint OValDef).resultDef.val.Evalb ![r, t0, e, param, s0] ↔
      r = runOracle OVal hO param e s0 t0 := by
  have h := (runOracleConstruction OVal OValDef hO).result_defined_iff ![r, t0, e, param, s0]
  have hf : (fun i : Fin 3 => (![r, t0, e, param, s0] : Fin 5 → V) i.succ.succ) = ![e, param, s0] :=
    funext fun ⟨i, hi⟩ => match i with | 0 | 1 | 2 => rfl | _ + 3 => absurd hi (by omega)
  rw [hf] at h; simpa only [runOracle, Matrix.cons_val_zero, Matrix.cons_val_one] using h

private theorem zeroWord_props (n : V) :
    Word (zeroWord n) ∧ lh (zeroWord n) = n ∧ ∀ i < n, znth (zeroWord n) i = 0 := by
  ptm_fast_pa V
  let φ : ArithmeticSemisentence 1 :=
    “k. ∃ w lw, !zeroWordBlueprint.resultDef.val w k ∧ !WordNormalization.wordDef.val w ∧
      !lhDef lw w ∧ lw = k ∧ ∀ i < k, !znthDef 0 w i”
  refine pa_ind_param φ ![] (fun k => Word (zeroWord k) ∧ lh (zeroWord k) = k ∧ ∀ i < k, znth (zeroWord k) i = 0)
    (fun k => by
      ptm_evalb_simp [φ, zeroWordDef_eval, WordNormalization.wordDef_eval]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun i hi => (h3 i hi).symm⟩,
        fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun i hi => (h3 i hi).symm⟩⟩)
    ⟨by simp [zeroWord, zeroWordConstruction, word_zero], by simp [zeroWord, zeroWordConstruction],
     fun i hi => absurd hi (not_lt_of_ge (Arithmetic.zero_le i))⟩
    (fun k ih => by
      have hS : zeroWord (k + 1) = zeroWord k ⁀' 0 := by simp [zeroWord, zeroWordConstruction]
      refine ⟨hS ▸ ih.1.append (by norm_num), by rw [hS, ih.1.1.lh_seqCons, ih.2.1], fun i hi => ?_⟩
      rw [hS]
      rcases lt_or_eq_of_le (lt_iff_succ_le.mp hi) with hlt | heq
      · rw [znth_append_old ih.1.1 (by rw [ih.2.1]; exact (add_lt_add_iff_right 1).mp (by simpa using hlt))]
        exact ih.2.2 i ((add_lt_add_iff_right 1).mp (by simpa using hlt))
      · have hiEq : i = lh (zeroWord k) := ((add_left_inj 1).mp heq).trans ih.2.1.symm
        rw [hiEq, znth_append_last ih.1.1]) n

/-- Canonical witness `canonTMPPPWitness N` is a normalized `(2 * N + 2)`-bit word with distinct halves. -/
theorem canonTMPPPWitness_props (N : V) :
    Word (canonTMPPPWitness N) ∧ lh (canonTMPPPWitness N) = 2 * N + 2 ∧
    sliceWord (canonTMPPPWitness N) 0 (N + 1) ≠ sliceWord (canonTMPPPWitness N) (N + 1) (N + 1) := by
  ptm_fast_pa V
  obtain ⟨hZw, hZl, hZz⟩ := zeroWord_props (2 * N + 1)
  have hW : Word (canonTMPPPWitness N) := hZw.append (by norm_num)
  have hL : lh (canonTMPPPWitness N) = 2 * N + 2 := by
    dsimp only [canonTMPPPWitness]; rw [hZw.1.lh_seqCons, hZl, add_assoc]; norm_num
  refine ⟨hW, hL, fun hEq => ?_⟩
  have hz := congrArg (fun w => znth w N) hEq
  rw [sliceWord_znth _ _ _ _ (lt_add_one N), sliceWord_znth _ _ _ _ (lt_add_one N), zero_add] at hz
  have hNlt : N < 2 * N + 1 := by
    rw [two_mul]; exact lt_of_le_of_lt le_self_add (lt_add_one _)
  have hLhs : znth (canonTMPPPWitness N) N = 0 := by
    dsimp only [canonTMPPPWitness]; rw [znth_append_old hZw.1 (by rwa [hZl])]; exact hZz N hNlt
  have hRhs : znth (canonTMPPPWitness N) (N + 1 + N) = 1 := by
    dsimp only [canonTMPPPWitness]
    rw [show N + 1 + N = lh (zeroWord (2 * N + 1)) by rw [hZl, two_mul]; ac_rfl, znth_append_last hZw.1]
  rw [hLhs, hRhs] at hz; exact Arithmetic.one_ne_zero hz.symm

private noncomputable def oneTapeConstruction : PR.Construction V oneTapeBlueprint where
  zero := fun _ => 0
  succ := fun _ _ z => 1 ∷ z
  zero_defined := .mk fun _ => by ptm_evalb_simp [oneTapeBlueprint]
  succ_defined := .mk fun _ => by ptm_evalb_simp [oneTapeBlueprint]

/-- HFS tape stack `1 ∷ 1 ∷ ... ∷ 0` of `n` ones. -/
noncomputable def oneTape (n : V) : V := oneTapeConstruction.result ![] n

/-- Graph correspondence for `oneTapeBlueprint.resultDef`. -/
theorem oneTapeDef_eval (r n : V) :
    oneTapeBlueprint.resultDef.val.Evalb ![r, n] ↔ r = oneTape n := by
  have h := (oneTapeConstruction (V := V)).result_defined_iff ![r, n]
  have hf : (fun i : Fin 0 => (![r, n] : Fin 2 → V) i.succ.succ) = ![] :=
    funext fun i => Fin.elim0 i
  rw [hf] at h; simpa only [oneTape, Matrix.cons_val_zero, Matrix.cons_val_one] using h

/-- Base case: `oneTape 0 = 0`. -/
@[simp] theorem oneTape_zero : oneTape (0 : V) = 0 := by simp [oneTape, oneTapeConstruction]
/-- Step law: `oneTape (n + 1) = 1 ∷ oneTape n`. -/
theorem oneTape_succ (n : V) : oneTape (n + 1) = 1 ∷ oneTape n := by
  simp [oneTape, oneTapeConstruction]

/-- HFS encoding of a 9-entry `OracleTapeMachine` row with constant instruction `i`. -/
noncomputable def hfsRowAll (i : V) : V := i ∷ i ∷ i ∷ i ∷ i ∷ i ∷ i ∷ i ∷ i ∷ 0
/-- HFS encoding of a 9-entry `OracleTapeMachine` row branching on the work head symbol. -/
noncomputable def hfsRowW (i0 i1 i2 : V) : V := i0 ∷ i0 ∷ i0 ∷ i1 ∷ i1 ∷ i1 ∷ i2 ∷ i2 ∷ i2 ∷ 0
/-- HFS encoding of a 9-entry `OracleTapeMachine` row branching on the query head symbol. -/
noncomputable def hfsRowQ (i0 i1 i2 : V) : V := i0 ∷ i1 ∷ i2 ∷ i0 ∷ i1 ∷ i2 ∷ i0 ∷ i1 ∷ i2 ∷ 0

/-- Every `hfsRowAll` row has HFS length `9`. -/
theorem hfsRowAll_len (i : V) : len (hfsRowAll i) = 9 := by
  unfold hfsRowAll; simp [len_adjoin]; norm_num
/-- Every `hfsRowW` row has HFS length `9`. -/
theorem hfsRowW_len (i0 i1 i2 : V) : len (hfsRowW i0 i1 i2) = 9 := by
  unfold hfsRowW; simp [len_adjoin]; norm_num
/-- Every `hfsRowQ` row has HFS length `9`. -/
theorem hfsRowQ_len (i0 i1 i2 : V) : len (hfsRowQ i0 i1 i2) = 9 := by
  unfold hfsRowQ; simp [len_adjoin]; norm_num

/-- Binary case split: `a < 2 → a = 0 ∨ a = 1` in any `Peano` model. -/
theorem lt_two_cases_pp {a : V} (ha : a < 2) : a = 0 ∨ a = 1 := by
  ptm_fast_pa V
  rcases zero_or_succ a with rfl | ⟨a1, rfl⟩
  · exact Or.inl rfl
  · rcases zero_or_succ a1 with rfl | ⟨a2, rfl⟩
    · exact Or.inr (by simp)
    · exfalso; exact not_le_of_gt ha (by
        rw [show (2 : V) = 0 + 1 + 1 by norm_num]
        exact add_le_add_left (add_le_add_left (Arithmetic.zero_le a2) 1) 1)

/-- Ternary case split: `a < 3 → a = 0 ∨ a = 1 ∨ a = 2` in any `Peano` model. -/
theorem lt_three_cases_pp {a : V} (ha : a < 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  ptm_fast_pa V
  rcases zero_or_succ a with rfl | ⟨a1, rfl⟩
  · exact Or.inl rfl
  · rcases zero_or_succ a1 with rfl | ⟨a2, rfl⟩
    · exact Or.inr (Or.inl (by simp))
    · rcases zero_or_succ a2 with rfl | ⟨a3, rfl⟩
      · exact Or.inr (Or.inr (by rw [zero_add, one_add_one_eq_two]))
      · exfalso; exact not_le_of_gt ha (by
          rw [show (3 : V) = 0 + 1 + 1 + 1 by norm_num]
          exact add_le_add_left (add_le_add_left (add_le_add_left (Arithmetic.zero_le a3) 1) 1) 1)

private theorem nth_adjoin_small (a0 a1 a2 a3 a4 a5 a6 a7 a8 : V) :
    let r := a0 ∷ a1 ∷ a2 ∷ a3 ∷ a4 ∷ a5 ∷ a6 ∷ a7 ∷ a8 ∷ 0
    nth r 0 = a0 ∧ nth r 1 = a1 ∧ nth r 2 = a2 ∧ nth r 3 = a3 ∧ nth r 4 = a4 ∧
    nth r 5 = a5 ∧ nth r 6 = a6 ∧ nth r 7 = a7 ∧ nth r 8 = a8 := by
  have s1 {a t : V} : nth (a ∷ t) 1 = nth t 0 := by rw [← zero_add (1 : V), nth_adjoin_succ]
  have s2 {a t : V} : nth (a ∷ t) 2 = nth t 1 := by rw [← one_add_one_eq_two, nth_adjoin_succ]
  have s3 {a t : V} : nth (a ∷ t) 3 = nth t 2 := by rw [show (3 : V) = 2 + 1 by norm_num, nth_adjoin_succ]
  have s4 {a t : V} : nth (a ∷ t) 4 = nth t 3 := by rw [show (4 : V) = 3 + 1 by norm_num, nth_adjoin_succ]
  have s5 {a t : V} : nth (a ∷ t) 5 = nth t 4 := by rw [show (5 : V) = 4 + 1 by norm_num, nth_adjoin_succ]
  have s6 {a t : V} : nth (a ∷ t) 6 = nth t 5 := by rw [show (6 : V) = 5 + 1 by norm_num, nth_adjoin_succ]
  have s7 {a t : V} : nth (a ∷ t) 7 = nth t 6 := by rw [show (7 : V) = 6 + 1 by norm_num, nth_adjoin_succ]
  have s8 {a t : V} : nth (a ∷ t) 8 = nth t 7 := by rw [show (8 : V) = 7 + 1 by norm_num, nth_adjoin_succ]
  simp only [s8, s7, s6, s5, s4, s3, s2, s1, nth_adjoin_zero, and_self]

/-- Ordinary non-query physical `OracleTapeMachine` transition lemma for an HFS-encoded row. -/
theorem step_hfs_ord {OVal : V → V → V} {e q q' wL wH wR qL qH qR tr param : V}
    (op : V) (hq : q < len e) (hq' : q' < len e) (hwH : wH < 3) (hqH : qH < 3)
    (hRowLen : len (nth e q) = 9) (hIns : nth (nth e q) (3 * wH + qH) = pack q' q' op)
    (hop1 : 1 ≤ op := by norm_num) (hop10 : op ≤ 10 := by norm_num) :
    stepOracleVal OVal param e ⟪pack q (pack wL wH wR) (pack qL qH qR), tr⟫ =
      ⟪ordinaryOracle q' op (pack q (pack wL wH wR) (pack qL qH qR)), tr⟫ := by
  ptm_fast_pa V
  have h3lt : 3 * wH + qH < 9 := by
    rcases lt_three_cases_pp hwH with rfl | rfl | rfl <;> rcases lt_three_cases_pp hqH with rfl | rfl | rfl <;> norm_num
  have hLk : lookupOracle e q wH qH = pack q' q' op + 1 := by
    unfold lookupOracle; simp only [hq, hwH, hqH, hRowLen, h3lt, and_self, ↓reduceIte, hIns]
  have hopNe11 : op ≠ 11 := ne_of_lt (lt_of_le_of_lt hop10 (by norm_num))
  have hopNe0 : op ≠ 0 := ne_of_gt (lt_of_lt_of_le Arithmetic.zero_lt_one hop1)
  have hMode : oracleBranchMode e (pack q (pack wL wH wR) (pack qL qH qR)) = 1 := by
    unfold oracleBranchMode; dsimp only
    simp [program_pack, coefficient_pack, exponent_pack, hLk,
      Arithmetic.succ_ne_zero, add_sub_self, hopNe11, hopNe0, hq']
  unfold stepOracleVal stepCfgByAnswer; dsimp only
  simp only [pi₁_pair, pi₂_pair, hMode, show (1 : V) ≠ 2 by norm_num, ↓reduceIte,
    program_pack, coefficient_pack, exponent_pack, hLk, add_sub_self]

/-- Halting observation lemma for an HFS-encoded `OracleTapeMachine` row with `op = 0`. -/
theorem observe_hfs_halt {e q wL wR qL qH qR : V}
    (hq : q < len e) (hqH : qH < 3) (hRowLen : len (nth e q) = 9)
    (hIns : nth (nth e q) (3 * 2 + qH) = pack 0 0 0) :
    observeOracle e (pack q (pack wL 2 wR) (pack qL qH qR)) = 2 := by
  ptm_fast_pa V
  have h3lt : 3 * (2 : V) + qH < 9 := by rcases lt_three_cases_pp hqH with rfl | rfl | rfl <;> norm_num
  have hLk : lookupOracle e q 2 qH = pack 0 0 0 + 1 := by
    unfold lookupOracle; simp only [hq, show (2 : V) < 3 by norm_num, hqH, hRowLen, h3lt, and_self, ↓reduceIte, hIns]
  unfold observeOracle; dsimp only
  simp [program_pack, coefficient_pack, exponent_pack, hLk, Arithmetic.succ_ne_zero, add_sub_self]

/-- Shifted 12-state fallback block row `j` anchored at base state `B`. -/
noncomputable def fallbackRow (B j : V) : V :=
  if j = 0 then hfsRowW (pack (B + 3) (B + 3) 5) (pack (B + 1) (B + 1) 9) (pack (B + 1) (B + 1) 9)
  else if j = 1 then hfsRowAll (pack (B + 2) (B + 2) 7)
  else if j = 2 then hfsRowAll (pack B B 2)
  else if j = 3 then hfsRowAll (pack (B + 4) (B + 4) 1)
  else if j = 4 then hfsRowAll (pack (B + 5) (B + 5) 4)
  else if j = 5 then hfsRowAll (pack (B + 6) (B + 6) 1)
  else if j = 6 then hfsRowAll (pack (B + 7) (B + 7) 6)
  else if j = 7 then hfsRowQ (pack (B + 11) (B + 11) 5) (pack (B + 8) (B + 8) 4) (pack (B + 8) (B + 8) 4)
  else if j = 8 then hfsRowAll (pack (B + 9) (B + 9) 1)
  else if j = 9 then hfsRowAll (pack (B + 10) (B + 10) 4)
  else if j = 10 then hfsRowAll (pack (B + 6) (B + 6) 1)
  else hfsRowAll (pack 0 0 0)

private theorem fallbackRow_7 (B : V) :
    fallbackRow B 7 =
      hfsRowQ (pack (B + 11) (B + 11) 5) (pack (B + 8) (B + 8) 4) (pack (B + 8) (B + 8) 4) := by
  simp only [fallbackRow, show (7 : V) ≠ 0 by norm_num, show (7 : V) ≠ 1 by norm_num,
    show (7 : V) ≠ 2 by norm_num, show (7 : V) ≠ 3 by norm_num, show (7 : V) ≠ 4 by norm_num,
    show (7 : V) ≠ 5 by norm_num, show (7 : V) ≠ 6 by norm_num, ↓reduceIte]

private theorem fallbackRow_11 (B : V) : fallbackRow B 11 = hfsRowAll (pack 0 0 0) := by
  simp only [fallbackRow, show (11 : V) ≠ 0 by norm_num, show (11 : V) ≠ 1 by norm_num,
    show (11 : V) ≠ 2 by norm_num, show (11 : V) ≠ 3 by norm_num, show (11 : V) ≠ 4 by norm_num,
    show (11 : V) ≠ 5 by norm_num, show (11 : V) ≠ 6 by norm_num, show (11 : V) ≠ 7 by norm_num,
    show (11 : V) ≠ 8 by norm_num, show (11 : V) ≠ 9 by norm_num, show (11 : V) ≠ 10 by norm_num, ↓reduceIte]

private theorem pp_sub_five {a b : V} (hle : 5 ≤ a) (h : b + 5 = a) : a - 5 = b :=
  (add_left_inj 5).mp ((sub_add_self_of_le hle).trans h.symm)

/-- Ordinary action `op = 6` (move query head left) on a packed two-tape configuration. -/
theorem pp_ord_op6 (q' q w ql qh qr : V) :
    ordinaryOracle q' 6 (pack q w (pack ql qh qr)) =
      pack q' w (pack (sndIdx ql) (fstIdx ql) (qh ∷ qr)) := by
  simp [ordinaryOracle,
    show ¬((6 : V) = 1 ∨ (6 : V) = 2 ∨ (6 : V) = 3 ∨ (6 : V) = 4 ∨ (6 : V) = 5) by norm_num,
    pp_sub_five (by norm_num : (5 : V) ≤ 6) (by norm_num : (1 : V) + 5 = 6),
    PNP.ArithmeticExecution.action, PNP.ArithmeticExecution.state, PNP.ArithmeticExecution.leftTape,
    PNP.ArithmeticExecution.head, PNP.ArithmeticExecution.rightTape, coefficient, exponent, pack]

/-- Ordinary action `op = 7` (move query head right) on a packed two-tape configuration. -/
theorem pp_ord_op7 (q' q w ql qh qr : V) :
    ordinaryOracle q' 7 (pack q w (pack ql qh qr)) =
      pack q' w (pack (qh ∷ ql) (fstIdx qr) (sndIdx qr)) := by
  simp [ordinaryOracle,
    show ¬((7 : V) = 1 ∨ (7 : V) = 2 ∨ (7 : V) = 3 ∨ (7 : V) = 4 ∨ (7 : V) = 5) by norm_num,
    pp_sub_five (by norm_num : (5 : V) ≤ 7) (by norm_num : (2 : V) + 5 = 7),
    (by norm_num : (2 : V) ≠ 1), PNP.ArithmeticExecution.action, PNP.ArithmeticExecution.state,
    PNP.ArithmeticExecution.leftTape, PNP.ArithmeticExecution.head, PNP.ArithmeticExecution.rightTape,
    coefficient, exponent, pack]

/-- Ordinary action `op = 9` (write `1` on query tape) on a packed two-tape configuration. -/
theorem pp_ord_op9 (q' q w ql qh qr : V) :
    ordinaryOracle q' 9 (pack q w (pack ql qh qr)) = pack q' w (pack ql 1 qr) := by
  simp [ordinaryOracle,
    show ¬((9 : V) = 1 ∨ (9 : V) = 2 ∨ (9 : V) = 3 ∨ (9 : V) = 4 ∨ (9 : V) = 5) by norm_num,
    pp_sub_five (by norm_num : (5 : V) ≤ 9) (by norm_num : (4 : V) + 5 = 9),
    (by norm_num : (4 : V) ≠ 1), (by norm_num : (4 : V) ≠ 2), (by norm_num : (4 : V) ≠ 3),
    PNP.ArithmeticExecution.action, PNP.ArithmeticExecution.state, PNP.ArithmeticExecution.leftTape,
    PNP.ArithmeticExecution.head, PNP.ArithmeticExecution.rightTape, coefficient, exponent, pack]

/-- Arithmetic semisentence asserting `TapeSymsLt3 s`. -/
def tapeSymsLt3Def : ArithmeticSemisentence 1 :=
  “s. ∃ l, !lenDef l s ∧ ∀ i < l, ∃ a, !nthDef a s i ∧ a < 3”

/-- Evaluation correspondence for `tapeSymsLt3Def`. -/
theorem tapeSymsLt3Def_eval (s : V) :
    tapeSymsLt3Def.Evalb ![s] ↔ TapeSymsLt3 s := by
  ptm_evalb_simp [tapeSymsLt3Def, TapeSymsLt3]

/-- Cell lookup in `hfsRowAll (pack q' q' op)` returns `pack q' q' op`. -/
theorem hfsRowAll_nth {q' op wH qH : V} (hwH : wH < 3) (hqH : qH < 3) :
    nth (hfsRowAll (pack q' q' op)) (3 * wH + qH) = pack q' q' op := by
  dsimp only [hfsRowAll]
  have hA := nth_adjoin_small (pack q' q' op) (pack q' q' op) (pack q' q' op) (pack q' q' op)
    (pack q' q' op) (pack q' q' op) (pack q' q' op) (pack q' q' op) (pack q' q' op)
  rcases lt_three_cases_pp hwH with rfl | rfl | rfl <;> rcases lt_three_cases_pp hqH with rfl | rfl | rfl
  · rw [show (3 : V) * 0 + 0 = 0 by norm_num]; exact hA.1
  · rw [show (3 : V) * 0 + 1 = 1 by norm_num]; exact hA.2.1
  · rw [show (3 : V) * 0 + 2 = 2 by norm_num]; exact hA.2.2.1
  · rw [show (3 : V) * 1 + 0 = 3 by norm_num]; exact hA.2.2.2.1
  · rw [show (3 : V) * 1 + 1 = 4 by norm_num]; exact hA.2.2.2.2.1
  · rw [show (3 : V) * 1 + 2 = 5 by norm_num]; exact hA.2.2.2.2.2.1
  · rw [show (3 : V) * 2 + 0 = 6 by norm_num]; exact hA.2.2.2.2.2.2.1
  · rw [show (3 : V) * 2 + 1 = 7 by norm_num]; exact hA.2.2.2.2.2.2.2.1
  · rw [show (3 : V) * 2 + 2 = 8 by norm_num]; exact hA.2.2.2.2.2.2.2.2

/-- Cell lookup in `hfsRowW i0 i1 i2` branches on the work head symbol `wH`. -/
theorem hfsRowW_nth {i0 i1 i2 wH qH : V} (hwH : wH < 3) (hqH : qH < 3) :
    nth (hfsRowW i0 i1 i2) (3 * wH + qH) = if wH = 0 then i0 else if wH = 1 then i1 else i2 := by
  dsimp only [hfsRowW]
  have hA := nth_adjoin_small i0 i0 i0 i1 i1 i1 i2 i2 i2
  have h10 : (1 : V) ≠ 0 := by norm_num
  have h20 : (2 : V) ≠ 0 := by norm_num
  have h21 : (2 : V) ≠ 1 := by norm_num
  rcases lt_three_cases_pp hwH with rfl | rfl | rfl <;> rcases lt_three_cases_pp hqH with rfl | rfl | rfl
  · simp only [show (3 : V) * 0 + 0 = 0 by norm_num, ↓reduceIte]; exact hA.1
  · simp only [show (3 : V) * 0 + 1 = 1 by norm_num, ↓reduceIte]; exact hA.2.1
  · simp only [show (3 : V) * 0 + 2 = 2 by norm_num, ↓reduceIte]; exact hA.2.2.1
  · simp only [show (3 : V) * 1 + 0 = 3 by norm_num, h10, ↓reduceIte]; exact hA.2.2.2.1
  · simp only [show (3 : V) * 1 + 1 = 4 by norm_num, h10, ↓reduceIte]; exact hA.2.2.2.2.1
  · simp only [show (3 : V) * 1 + 2 = 5 by norm_num, h10, ↓reduceIte]; exact hA.2.2.2.2.2.1
  · simp only [show (3 : V) * 2 + 0 = 6 by norm_num, h20, h21, ↓reduceIte]; exact hA.2.2.2.2.2.2.1
  · simp only [show (3 : V) * 2 + 1 = 7 by norm_num, h20, h21, ↓reduceIte]; exact hA.2.2.2.2.2.2.2.1
  · simp only [show (3 : V) * 2 + 2 = 8 by norm_num, h20, h21, ↓reduceIte]; exact hA.2.2.2.2.2.2.2.2

/-- Cell lookup in `hfsRowQ i0 i1 i2` branches on the query head symbol `qH`. -/
theorem hfsRowQ_nth {i0 i1 i2 wH qH : V} (hwH : wH < 3) (hqH : qH < 3) :
    nth (hfsRowQ i0 i1 i2) (3 * wH + qH) = if qH = 0 then i0 else if qH = 1 then i1 else i2 := by
  dsimp only [hfsRowQ]
  have hA := nth_adjoin_small i0 i1 i2 i0 i1 i2 i0 i1 i2
  have h10 : (1 : V) ≠ 0 := by norm_num
  have h20 : (2 : V) ≠ 0 := by norm_num
  have h21 : (2 : V) ≠ 1 := by norm_num
  rcases lt_three_cases_pp hwH with rfl | rfl | rfl <;> rcases lt_three_cases_pp hqH with rfl | rfl | rfl
  · simp only [show (3 : V) * 0 + 0 = 0 by norm_num, ↓reduceIte]; exact hA.1
  · simp only [show (3 : V) * 0 + 1 = 1 by norm_num, h10, ↓reduceIte]; exact hA.2.1
  · simp only [show (3 : V) * 0 + 2 = 2 by norm_num, h20, h21, ↓reduceIte]; exact hA.2.2.1
  · simp only [show (3 : V) * 1 + 0 = 3 by norm_num, ↓reduceIte]; exact hA.2.2.2.1
  · simp only [show (3 : V) * 1 + 1 = 4 by norm_num, h10, ↓reduceIte]; exact hA.2.2.2.2.1
  · simp only [show (3 : V) * 1 + 2 = 5 by norm_num, h20, h21, ↓reduceIte]; exact hA.2.2.2.2.2.1
  · simp only [show (3 : V) * 2 + 0 = 6 by norm_num, ↓reduceIte]; exact hA.2.2.2.2.2.2.1
  · simp only [show (3 : V) * 2 + 1 = 7 by norm_num, h10, ↓reduceIte]; exact hA.2.2.2.2.2.2.2.1
  · simp only [show (3 : V) * 2 + 2 = 8 by norm_num, h20, h21, ↓reduceIte]; exact hA.2.2.2.2.2.2.2.2

/-- Suffix-peeling identity for `encodeSymsIter` at index `k < lh x`. -/
theorem encodeSymsIter_suffix_succ {x k : V} (hk : k < lh x) :
    encodeSymsIter x (lh x) 0 (lh x - k) = (znth x k + 1) ∷ encodeSymsIter x (lh x) 0 (lh x - (k + 1)) := by
  ptm_fast_pa V
  have hk1 : k + 1 ≤ lh x := lt_iff_succ_le.mp hk
  have h1 := sub_add_self_of_le (le_of_lt hk)
  have h2 := sub_add_self_of_le hk1
  have hSub : lh x - k = (lh x - (k + 1)) + 1 := (add_left_inj k).mp
    (h1.trans (by calc lh x = (lh x - (k + 1)) + (k + 1) := h2.symm
      _ = ((lh x - (k + 1)) + 1) + k := by ac_rfl))
  have hle : lh x - k ≤ lh x := le_iff_exists_add.mpr ⟨k, h1.symm⟩
  have hIdx : lh x - ((lh x - (k + 1)) + 1) = k := by
    rw [← hSub]
    exact (add_left_inj (lh x - k)).mp ((sub_add_self_of_le hle).trans (by rw [add_comm, h1]))
  rw [hSub, encodeSymsIter_succ, hIdx]

/-- Generic execution of the emit phase of the 12-state fallback block (`B + 3 .. B + 11`):
starting from `(B + 3, wL, 2, 0, oneTape k, 0, 0)` with `TapeSymsLt3 wL` halts at `B + 11` in
`5 * k + 5` transitions with `wH = 2` and `wR = encodeSyms (canonTMPPPWitness k) 0`. -/
theorem fallback_emit_execV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {e B : V}
    (hLen : B + 12 ≤ len e) (hRows : ∀ j < 12, nth e (B + j) = fallbackRow B j)
    (param wL k tr : V) (hWL3 : TapeSymsLt3 wL) :
    ∃ wL' qR' : V,
      runOracle OVal hO param e ⟪pack (B + 3) (pack wL 2 0) (pack (oneTape k) 0 0), tr⟫ (5 * k + 5) =
        ⟪pack (B + 11) (pack wL' 2 (encodeSyms (canonTMPPPWitness k) 0)) (pack 0 0 qR'), tr⟫ := by
  ptm_fast_pa V
  have hLt : ∀ j : V, j < 12 → B + j < len e := fun j hj => lt_of_lt_of_le (add_lt_add_right hj B) hLen
  have hf0 : fstIdx (0 : V) = 0 := by simp [fstIdx, pi₁_zero]
  have hs0 : sndIdx (0 : V) = 0 := by simp [sndIdx, pi₂_zero]
  have hRowAll : ∀ j j' op : V, j < 12 → fallbackRow B j = hfsRowAll (pack (B + j') (B + j') op) →
      j' < 12 → 1 ≤ op → op ≤ 10 →
      ∀ {wl wh wr ql qh qr : V}, wh < 3 → qh < 3 →
        stepOracleVal OVal param e ⟪pack (B + j) (pack wl wh wr) (pack ql qh qr), tr⟫ =
          ⟪ordinaryOracle (B + j') op (pack (B + j) (pack wl wh wr) (pack ql qh qr)), tr⟫ := by
    intro j j' op hj hFb hj' ho1 ho10 wl wh wr ql qh qr hwh hqh
    refine step_hfs_ord op (hLt j hj) (hLt j' hj') hwh hqh (by rw [hRows j hj, hFb, hfsRowAll_len]) ?_ ho1 ho10
    rw [hRows j hj, hFb]; exact hfsRowAll_nth hwh hqh
  have hEnc0 : encodeSyms (canonTMPPPWitness (0 : V)) 0 = 1 ∷ 2 ∷ 0 := by
    have hzw1 : zeroWord (1 : V) = 0 ⁀' 0 := by
      rw [show (1 : V) = 0 + 1 by norm_num]
      exact (zeroWordConstruction.result_succ (V := V) ![] 0).trans (by simp [zeroWordConstruction])
    have hcw : canonTMPPPWitness (0 : V) = (0 ⁀' 0) ⁀' 1 := by simp [canonTMPPPWitness, hzw1]
    rw [hcw, encodeSyms_seqCons ((word_zero.append (by norm_num)).1), encodeSyms_seqCons word_zero.1, encodeSyms_zero]
    norm_num
  have hEncZWSucc : ∀ n t : V, encodeSyms (zeroWord (n + 1)) t = 1 ∷ encodeSyms (zeroWord n) t := by
    intro n t
    have hEq : encodeSymsIter (zeroWord (n + 1)) (n + 1) t n = encodeSymsIter (zeroWord n) n t n := by
      let ψ : ArithmeticSemisentence 3 :=
        “k n t. k ≤ n → ∃ z1 z2 r1 r2, !zeroWordBlueprint.resultDef.val z1 (n + 1) ∧
          !zeroWordBlueprint.resultDef.val z2 n ∧ !encodeSymsIterDef.val r1 k z1 (n + 1) t ∧
          !encodeSymsIterDef.val r2 k z2 n t ∧ r1 = r2”
      refine pa_ind_param ψ ![n, t]
        (fun k => k ≤ n → encodeSymsIter (zeroWord (n + 1)) (n + 1) t k = encodeSymsIter (zeroWord n) n t k)
        (fun k => by ptm_evalb_simp [ψ, zeroWordDef_eval, encodeSymsIter_defined.iff])
        (fun _ => by simp)
        (fun k ih hk1 => by
          have hpos : (0 : V) < k + 1 := add_pos_of_nonneg_of_pos (Arithmetic.zero_le k) Arithmetic.zero_lt_one
          rw [encodeSymsIter_succ, encodeSymsIter_succ,
            (zeroWord_props (n + 1)).2.2 _ (sub_lt_self_of_pos hpos (hk1.trans le_self_add)),
            (zeroWord_props n).2.2 _ (sub_lt_self_of_pos hpos hk1), ih (le_self_add.trans hk1)]) n (le_refl n)
    unfold encodeSyms
    rw [(zeroWord_props (n + 1)).2.1, (zeroWord_props n).2.1, encodeSymsIter_succ,
      (zeroWord_props (n + 1)).2.2 _ (by
        rw [Arithmetic.sub_self]; exact add_pos_of_nonneg_of_pos (Arithmetic.zero_le n) Arithmetic.zero_lt_one),
      zero_add, hEq]
  have hEncSucc : ∀ m : V, encodeSyms (canonTMPPPWitness (m + 1)) 0 = 1 ∷ 1 ∷ encodeSyms (canonTMPPPWitness m) 0 := by
    intro m
    dsimp only [canonTMPPPWitness]
    rw [encodeSyms_seqCons (zeroWord_props _).1.1, encodeSyms_seqCons (zeroWord_props _).1.1,
      show 2 * (m + 1) + 1 = (2 * m + 1) + 1 + 1 by
        rw [mul_add, mul_one, show (2 : V) = 1 + 1 by norm_num]; ac_rfl,
      hEncZWSucc, hEncZWSucc]
  -- Initial 3 steps: B+3 -> B+4 -> B+5 -> B+6
  let s0 : V := ⟪pack (B + 3) (pack wL 2 0) (pack (oneTape k) 0 0), tr⟫
  have hBase : ∃ wLm wHm qHm qRm : V, TapeSymsLt3 wLm ∧ wHm < 3 ∧ qHm < 3 ∧
      runOracle OVal hO param e s0 3 =
        ⟪pack (B + 6) (pack wLm wHm (encodeSyms (canonTMPPPWitness 0) 0)) (pack (oneTape k) qHm qRm), tr⟫ := by
    have ⟨hf1, hs1⟩ := tapeSymsLt3_head_tail hWL3
    have ⟨hf2, hs2⟩ := tapeSymsLt3_head_tail hs1
    refine ⟨sndIdx (sndIdx wL), fstIdx (sndIdx wL), 0, 0, hs2, hf2, by norm_num, ?_⟩
    have step1 : stepOracleVal OVal param e s0 =
        ⟪pack (B + 4) (pack (sndIdx wL) (fstIdx wL) (2 ∷ 0)) (pack (oneTape k) 0 0), tr⟫ := by
      rw [hRowAll 3 4 1 (by norm_num) (by simp [fallbackRow])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), tm_ord_op1]
    have step2 : stepOracleVal OVal param e
        ⟪pack (B + 4) (pack (sndIdx wL) (fstIdx wL) (2 ∷ 0)) (pack (oneTape k) 0 0), tr⟫ =
        ⟪pack (B + 5) (pack (sndIdx wL) 1 (2 ∷ 0)) (pack (oneTape k) 0 0), tr⟫ := by
      rw [hRowAll 4 5 4 (by norm_num) (by simp [fallbackRow])
        (by norm_num) (by norm_num) (by norm_num) hf1 (by norm_num), tm_ord_op4]
    have step3 : stepOracleVal OVal param e
        ⟪pack (B + 5) (pack (sndIdx wL) 1 (2 ∷ 0)) (pack (oneTape k) 0 0), tr⟫ =
        ⟪pack (B + 6) (pack (sndIdx (sndIdx wL)) (fstIdx (sndIdx wL)) (1 ∷ 2 ∷ 0)) (pack (oneTape k) 0 0), tr⟫ := by
      rw [hRowAll 5 6 1 (by norm_num) (by simp [fallbackRow])
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), tm_ord_op1]
    rw [show (3 : V) = 0 + 1 + 1 + 1 by norm_num, runOracle_succ, runOracle_succ, runOracle_succ, runOracle_zero,
      step1, step2, step3, hEnc0]
  -- Loop invariant for m ≤ k at time 3 + 5 * m
  let φWork : ArithmeticSemisentence 2 :=
    “wt m. ∃ wLm wHm zw cw ew,
      !tapeSymsLt3Def wLm ∧ wHm < 3 ∧ !zeroWordBlueprint.resultDef.val zw (2 * m + 1) ∧
      !seqConsDef cw zw 1 ∧ !encodeSymsDef.val ew cw 0 ∧ !packDef wt wLm wHm ew”
  let φQuery : ArithmeticSemisentence 3 :=
    “qt m kV. ∃ qHm qRm km ot,
      qHm < 3 ∧ !subDef km kV m ∧ !oneTapeBlueprint.resultDef.val ot km ∧ !packDef qt ot qHm qRm”
  let φ : ArithmeticSemisentence 7 :=
    “m paramV eV BV kV trV s0V. m ≤ kV → ∃ wt qt cfg st,
      !φWork wt m ∧ !φQuery qt m kV ∧ !packDef cfg (BV + 6) wt qt ∧ !pairDef st cfg trV ∧
      !(runOracleBlueprint OValDef).resultDef.val st (3 + 5 * m) eV paramV s0V”
  have hWork : ∀ wt m : V, φWork.Evalb ![wt, m] ↔
      ∃ wLm wHm : V, TapeSymsLt3 wLm ∧ wHm < 3 ∧ wt = pack wLm wHm (encodeSyms (canonTMPPPWitness m) 0) := by
    intro wt m; ptm_evalb_simp [φWork, tapeSymsLt3Def_eval, zeroWordDef_eval, encodeSymsDef_eval, canonTMPPPWitness]
  have hQuery : ∀ qt m : V, φQuery.Evalb ![qt, m, k] ↔
      ∃ qHm qRm : V, qHm < 3 ∧ qt = pack (oneTape (k - m)) qHm qRm := by
    intro qt m; ptm_evalb_simp [φQuery, oneTapeDef_eval]
  have hLoop : ∀ m : V, m ≤ k → ∃ wLm wHm qHm qRm : V, TapeSymsLt3 wLm ∧ wHm < 3 ∧ qHm < 3 ∧
      runOracle OVal hO param e s0 (3 + 5 * m) =
        ⟪pack (B + 6) (pack wLm wHm (encodeSyms (canonTMPPPWitness m) 0)) (pack (oneTape (k - m)) qHm qRm), tr⟫ :=
    pa_ind_param φ ![param, e, B, k, tr, s0]
      (fun m => m ≤ k → ∃ wLm wHm qHm qRm : V, TapeSymsLt3 wLm ∧ wHm < 3 ∧ qHm < 3 ∧
        runOracle OVal hO param e s0 (3 + 5 * m) =
          ⟪pack (B + 6) (pack wLm wHm (encodeSyms (canonTMPPPWitness m) 0)) (pack (oneTape (k - m)) qHm qRm), tr⟫)
      (fun m => by
        ptm_evalb_simp [φ, hWork, hQuery, ptm_runOracle_eval hO]
        constructor
        · intro h hm
          obtain ⟨wLm, hwL, wHm, hwH, qHm, hqH, qRm, heq⟩ := h hm
          exact ⟨wLm, wHm, ⟨hwL, hwH⟩, qHm, hqH, qRm, heq.symm⟩
        · intro h hm
          obtain ⟨wLm, wHm, ⟨hwL, hwH⟩, qHm, hqH, qRm, heq⟩ := h hm
          exact ⟨wLm, hwL, wHm, hwH, qHm, hqH, qRm, heq.symm⟩)
      (fun _ => by simpa [mul_zero, add_zero, Arithmetic.sub_zero] using hBase)
      (fun m ih hm1 => by
        have hm : m < k := lt_of_lt_of_le (lt_add_one m) hm1
        obtain ⟨wLm, wHm, qHm, qRm, hWLm, hwHm, hqHm, hAt⟩ := ih (le_of_lt hm)
        have hSub : k - m = (k - (m + 1)) + 1 := sub_add_one_pred hm
        have ⟨hf1, hs1⟩ := tapeSymsLt3_head_tail hWLm
        have ⟨hf2, hs2⟩ := tapeSymsLt3_head_tail hs1
        let ew := encodeSyms (canonTMPPPWitness m) 0
        have st1 : stepOracleVal OVal param e
            ⟪pack (B + 6) (pack wLm wHm ew) (pack (oneTape (k - m)) qHm qRm), tr⟫ =
            ⟪pack (B + 7) (pack wLm wHm ew) (pack (oneTape (k - (m + 1))) 1 (qHm ∷ qRm)), tr⟫ := by
          rw [hRowAll 6 7 6 (by norm_num) (by simp [fallbackRow]) (by norm_num) (by norm_num) (by norm_num) hwHm hqHm,
            pp_ord_op6, hSub, oneTape_succ, sndIdx_adjoin, fstIdx_adjoin]
        have st2 : stepOracleVal OVal param e
            ⟪pack (B + 7) (pack wLm wHm ew) (pack (oneTape (k - (m + 1))) 1 (qHm ∷ qRm)), tr⟫ =
            ⟪pack (B + 8) (pack wLm 1 ew) (pack (oneTape (k - (m + 1))) 1 (qHm ∷ qRm)), tr⟫ := by
          refine (step_hfs_ord 4 (hLt 7 (by norm_num)) (hLt 8 (by norm_num)) hwHm (by norm_num)
            (by rw [hRows 7 (by norm_num), fallbackRow_7, hfsRowQ_len]) ?_).trans (by rw [tm_ord_op4])
          rw [hRows 7 (by norm_num), fallbackRow_7, hfsRowQ_nth hwHm (by norm_num)]; simp
        have st3 : stepOracleVal OVal param e
            ⟪pack (B + 8) (pack wLm 1 ew) (pack (oneTape (k - (m + 1))) 1 (qHm ∷ qRm)), tr⟫ =
            ⟪pack (B + 9) (pack (sndIdx wLm) (fstIdx wLm) (1 ∷ ew))
              (pack (oneTape (k - (m + 1))) 1 (qHm ∷ qRm)), tr⟫ := by
          rw [hRowAll 8 9 1 (by norm_num) (by simp [fallbackRow])
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), tm_ord_op1]
        have st4 : stepOracleVal OVal param e
            ⟪pack (B + 9) (pack (sndIdx wLm) (fstIdx wLm) (1 ∷ ew)) (pack (oneTape (k - (m + 1))) 1 (qHm ∷ qRm)), tr⟫ =
            ⟪pack (B + 10) (pack (sndIdx wLm) 1 (1 ∷ ew)) (pack (oneTape (k - (m + 1))) 1 (qHm ∷ qRm)), tr⟫ := by
          rw [hRowAll 9 10 4 (by norm_num) (by simp [fallbackRow])
            (by norm_num) (by norm_num) (by norm_num) hf1 (by norm_num), tm_ord_op4]
        have st5 : stepOracleVal OVal param e
            ⟪pack (B + 10) (pack (sndIdx wLm) 1 (1 ∷ ew)) (pack (oneTape (k - (m + 1))) 1 (qHm ∷ qRm)), tr⟫ =
            ⟪pack (B + 6) (pack (sndIdx (sndIdx wLm)) (fstIdx (sndIdx wLm)) (1 ∷ 1 ∷ ew))
              (pack (oneTape (k - (m + 1))) 1 (qHm ∷ qRm)), tr⟫ := by
          rw [hRowAll 10 6 1 (by norm_num) (by simp [fallbackRow])
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num), tm_ord_op1]
        refine ⟨sndIdx (sndIdx wLm), fstIdx (sndIdx wLm), 1, qHm ∷ qRm, hs2, hf2, by norm_num, ?_⟩
        rw [show 3 + 5 * (m + 1) = (3 + 5 * m) + 1 + 1 + 1 + 1 + 1 by
            rw [mul_add, mul_one, show (5 : V) = 1 + 1 + 1 + 1 + 1 by norm_num]; ac_rfl,
          runOracle_succ, runOracle_succ, runOracle_succ, runOracle_succ, runOracle_succ,
          hAt, st1, st2, st3, st4, st5, hEncSucc m])
  obtain ⟨wLk, wHk, qHk, qRk, _, hwHk, hqHk, hAtK⟩ := hLoop k (le_refl k)
  rw [Arithmetic.sub_self, oneTape_zero] at hAtK
  -- Final 2 steps: B+6 -> B+7 (qH=0) -> B+11 (wH=2)
  have stF1 : stepOracleVal OVal param e
      ⟪pack (B + 6) (pack wLk wHk (encodeSyms (canonTMPPPWitness k) 0)) (pack 0 qHk qRk), tr⟫ =
      ⟪pack (B + 7) (pack wLk wHk (encodeSyms (canonTMPPPWitness k) 0)) (pack 0 0 (qHk ∷ qRk)), tr⟫ := by
    rw [hRowAll 6 7 6 (by norm_num) (by simp [fallbackRow]) (by norm_num) (by norm_num) (by norm_num) hwHk hqHk,
      pp_ord_op6, hs0, hf0]
  have stF2 : stepOracleVal OVal param e
      ⟪pack (B + 7) (pack wLk wHk (encodeSyms (canonTMPPPWitness k) 0)) (pack 0 0 (qHk ∷ qRk)), tr⟫ =
      ⟪pack (B + 11) (pack wLk 2 (encodeSyms (canonTMPPPWitness k) 0)) (pack 0 0 (qHk ∷ qRk)), tr⟫ := by
    refine (step_hfs_ord 5 (hLt 7 (by norm_num)) (hLt 11 (by norm_num)) hwHk (by norm_num)
      (by rw [hRows 7 (by norm_num), fallbackRow_7, hfsRowQ_len]) ?_).trans (by rw [tm_ord_op5])
    rw [hRows 7 (by norm_num), fallbackRow_7, hfsRowQ_nth hwHk (by norm_num)]; simp
  refine ⟨wLk, qHk ∷ qRk, ?_⟩
  rw [show 5 * k + 5 = (3 + 5 * k) + 1 + 1 by rw [show (5 : V) = 3 + 1 + 1 by norm_num]; ac_rfl,
    runOracle_succ, runOracle_succ, hAtK, stF1, stF2]

/-- Generic execution of the scan phase of the 12-state fallback block (`B + 0 .. B + 2`):
starting at `B + 0` with `k ≤ lh x` bits already counted onto `qL = oneTape k` and the suffix
`encodeSymsIter x (lh x) 0 (lh x - k)` under/right of the work head, reaches `B + 3` in
`3 * (lh x - k) + 1` steps with `wH = 2, wR = 0, qL = oneTape (lh x)`. -/
theorem fallback_scan_execV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {e B x : V} (hx : Word x)
    (hLen : B + 12 ≤ len e) (hRows : ∀ j < 12, nth e (B + j) = fallbackRow B j)
    (param wL k tr : V) (hWL3 : TapeSymsLt3 wL) (hk : k ≤ lh x) :
    ∃ wL' : V, TapeSymsLt3 wL' ∧
      runOracle OVal hO param e
        ⟪pack B (pack wL (fstIdx (encodeSymsIter x (lh x) 0 (lh x - k)))
          (sndIdx (encodeSymsIter x (lh x) 0 (lh x - k)))) (pack (oneTape k) 0 0), tr⟫
        (3 * (lh x - k) + 1) =
        ⟪pack (B + 3) (pack wL' 2 0) (pack (oneTape (lh x)) 0 0), tr⟫ := by
  ptm_fast_pa V
  have hLt : ∀ j : V, j < 12 → B + j < len e := fun j hj => lt_of_lt_of_le (add_lt_add_right hj B) hLen
  have hRow0 : nth e B = fallbackRow B 0 := by simpa only [add_zero] using hRows 0 (by norm_num)
  have hLen0 : len (nth e B) = 9 := by rw [hRow0]; simp [fallbackRow, hfsRowW_len]
  have hr0 : nth e B =
      hfsRowW (pack (B + 3) (B + 3) 5) (pack (B + 1) (B + 1) 9) (pack (B + 1) (B + 1) 9) := by
    rw [hRow0]; simp [fallbackRow]
  have hf0 : fstIdx (0 : V) = 0 := by simp [fstIdx, pi₁_zero]
  have hs0 : sndIdx (0 : V) = 0 := by simp [sndIdx, pi₂_zero]
  let s0 : V := ⟪pack B (pack wL (fstIdx (encodeSymsIter x (lh x) 0 (lh x - k)))
    (sndIdx (encodeSymsIter x (lh x) 0 (lh x - k)))) (pack (oneTape k) 0 0), tr⟫
  let φSuf : ArithmeticSemisentence 4 :=
    “wt xV kV j. ∃ wLj suf fh sh dj lx,
      !tapeSymsLt3Def wLj ∧ !lhDef lx xV ∧ !subDef dj lx (kV + j) ∧
      !encodeSymsIterDef.val suf dj xV lx 0 ∧ !fstIdxDef.val fh suf ∧ !sndIdxDef.val sh suf ∧
      !packDef wt wLj fh sh”
  let φ : ArithmeticSemisentence 8 :=
    “j paramV eV BV xV kV trV s0V. ∃ lx rem, !lhDef lx xV ∧ !subDef rem lx kV ∧ (j ≤ rem →
      ∃ wt ot qt cfg st, !φSuf wt xV kV j ∧ !oneTapeBlueprint.resultDef.val ot (kV + j) ∧
      !packDef qt ot 0 0 ∧ !packDef cfg BV wt qt ∧ !pairDef st cfg trV ∧
      !(runOracleBlueprint OValDef).resultDef.val st (3 * j) eV paramV s0V)”
  have hSuf : ∀ wt j : V, φSuf.Evalb ![wt, x, k, j] ↔
      ∃ wLj : V, TapeSymsLt3 wLj ∧
        wt = pack wLj (fstIdx (encodeSymsIter x (lh x) 0 (lh x - (k + j))))
          (sndIdx (encodeSymsIter x (lh x) 0 (lh x - (k + j)))) := by
    intro wt j; ptm_evalb_simp [φSuf, tapeSymsLt3Def_eval, encodeSymsIter_defined.iff]
  have hLoop : ∀ j : V, j ≤ lh x - k → ∃ wLj : V, TapeSymsLt3 wLj ∧
      runOracle OVal hO param e s0 (3 * j) =
        ⟪pack B (pack wLj (fstIdx (encodeSymsIter x (lh x) 0 (lh x - (k + j))))
          (sndIdx (encodeSymsIter x (lh x) 0 (lh x - (k + j))))) (pack (oneTape (k + j)) 0 0), tr⟫ :=
    pa_ind_param φ ![param, e, B, x, k, tr, s0]
      (fun j => j ≤ lh x - k → ∃ wLj : V, TapeSymsLt3 wLj ∧
        runOracle OVal hO param e s0 (3 * j) =
          ⟪pack B (pack wLj (fstIdx (encodeSymsIter x (lh x) 0 (lh x - (k + j))))
            (sndIdx (encodeSymsIter x (lh x) 0 (lh x - (k + j))))) (pack (oneTape (k + j)) 0 0), tr⟫)
      (fun j => by
        ptm_evalb_simp [φ, hSuf, oneTapeDef_eval, ptm_runOracle_eval hO]
        exact ⟨fun h hj => let ⟨w, h1, h2⟩ := h hj; ⟨w, h1, h2.symm⟩,
          fun h hj => let ⟨w, h1, h2⟩ := h hj; ⟨w, h1, h2.symm⟩⟩)
      (fun _ => ⟨wL, hWL3, by simp [s0]⟩)
      (fun j ih hj1 => by
        have hj : j < lh x - k := lt_of_lt_of_le (lt_add_one j) hj1
        have hkjLt : k + j < lh x := (add_lt_add_right hj k).trans_eq (by rw [add_comm, sub_add_self_of_le hk])
        obtain ⟨wLj, hWLj, hAt⟩ := ih (le_of_lt hj)
        have hSuf := encodeSymsIter_suffix_succ hkjLt
        have hBit : znth x (k + j) < 2 := hx.2 (k + j) hkjLt
        have hSym3 : znth x (k + j) + 1 < 3 := by rcases lt_two_cases_pp hBit with h | h <;> rw [h] <;> norm_num
        let nxt := encodeSymsIter x (lh x) 0 (lh x - (k + j + 1))
        have hAt' : runOracle OVal hO param e s0 (3 * j) =
            ⟪pack B (pack wLj (znth x (k + j) + 1) nxt) (pack (oneTape (k + j)) 0 0), tr⟫ := by
          rw [hAt, hSuf, fstIdx_adjoin, sndIdx_adjoin]
        have st1 : stepOracleVal OVal param e
            ⟪pack B (pack wLj (znth x (k + j) + 1) nxt) (pack (oneTape (k + j)) 0 0), tr⟫ =
            ⟪pack (B + 1) (pack wLj (znth x (k + j) + 1) nxt) (pack (oneTape (k + j)) 1 0), tr⟫ := by
          refine (step_hfs_ord 9 (by simpa using hLt 0 (by norm_num)) (hLt 1 (by norm_num)) hSym3 (by norm_num)
            hLen0 ?_).trans (by rw [pp_ord_op9])
          rw [hr0, hfsRowW_nth hSym3 (by norm_num)]
          rcases lt_two_cases_pp hBit with h | h <;>
            simp [h, show (1 : V) ≠ 0 by norm_num, show (2 : V) ≠ 0 by norm_num, show (2 : V) ≠ 1 by norm_num]
        have st2 : stepOracleVal OVal param e
            ⟪pack (B + 1) (pack wLj (znth x (k + j) + 1) nxt) (pack (oneTape (k + j)) 1 0), tr⟫ =
            ⟪pack (B + 2) (pack wLj (znth x (k + j) + 1) nxt) (pack (oneTape (k + j + 1)) 0 0), tr⟫ := by
          refine (step_hfs_ord 7 (hLt 1 (by norm_num)) (hLt 2 (by norm_num))
            hSym3 (by norm_num) (by rw [hRows 1 (by norm_num)]; simp [fallbackRow, hfsRowAll_len]) ?_).trans
            (by rw [pp_ord_op7, oneTape_succ, hf0, hs0])
          rw [hRows 1 (by norm_num)]; simp only [fallbackRow, show (1 : V) ≠ 0 by norm_num, ↓reduceIte]
          exact hfsRowAll_nth hSym3 (by norm_num)
        have st3 : stepOracleVal OVal param e
            ⟪pack (B + 2) (pack wLj (znth x (k + j) + 1) nxt) (pack (oneTape (k + j + 1)) 0 0), tr⟫ =
            ⟪pack B (pack ((znth x (k + j) + 1) ∷ wLj) (fstIdx nxt) (sndIdx nxt))
              (pack (oneTape (k + j + 1)) 0 0), tr⟫ := by
          refine (step_hfs_ord 2 (hLt 2 (by norm_num)) (by simpa using hLt 0 (by norm_num))
            hSym3 (by norm_num) (by rw [hRows 2 (by norm_num)]; simp [fallbackRow, hfsRowAll_len]) ?_).trans
            (by rw [tm_ord_op2])
          rw [hRows 2 (by norm_num)]
          simp only [fallbackRow, show (2 : V) ≠ 0 by norm_num, show (2 : V) ≠ 1 by norm_num, ↓reduceIte]
          exact hfsRowAll_nth hSym3 (by norm_num)
        refine ⟨(znth x (k + j) + 1) ∷ wLj, tapeSymsLt3_adjoin hSym3 hWLj, ?_⟩
        rw [show 3 * (j + 1) = 3 * j + 1 + 1 + 1 by rw [mul_add, mul_one, show (3 : V) = 1 + 1 + 1 by norm_num]; ac_rfl,
          runOracle_succ, runOracle_succ, runOracle_succ, hAt', st1, st2, st3]
        dsimp only [nxt]; rw [add_assoc])
  obtain ⟨wLf, hWLf, hAtF⟩ := hLoop (lh x - k) (le_refl _)
  have hSum : k + (lh x - k) = lh x := by rw [add_comm, sub_add_self_of_le hk]
  rw [hSum, Arithmetic.sub_self, encodeSymsIter_zero, hf0, hs0] at hAtF
  have stEnd : stepOracleVal OVal param e ⟪pack B (pack wLf 0 0) (pack (oneTape (lh x)) 0 0), tr⟫ =
      ⟪pack (B + 3) (pack wLf 2 0) (pack (oneTape (lh x)) 0 0), tr⟫ := by
    refine (step_hfs_ord 5 (by simpa using hLt 0 (by norm_num)) (hLt 3 (by norm_num))
      (by norm_num) (by norm_num) hLen0 ?_).trans (by rw [tm_ord_op5])
    rw [hr0, hfsRowW_nth (by norm_num) (by norm_num)]; simp
  refine ⟨wLf, hWLf, ?_⟩
  rw [runOracle_succ, hAtF, stEnd]

private theorem encode_list_cons_cast {α : Type*} [Encodable α] (a : α) (xs : List α) :
    ((Encodable.encode (a :: xs) : Nat) : V) =
      ((Encodable.encode a : Nat) : V) ∷ ((Encodable.encode xs : Nat) : V) := by
  rw [ArithmeticMachine.encode_list_cons, adjoin_def, nat_pair_eq,
    Nat.cast_add, Nat.cast_one, pair_natCast, ← adjoin_def]

private theorem encode_rowAll_cast (a b c : Nat) :
    ((Encodable.encode (rowAll (a, b, c)) : Nat) : V) = hfsRowAll (pack (a : V) (b : V) (c : V)) := by
  simp only [rowAll, List.replicate, encode_list_cons_cast, pack_natCast, hfsRowAll]; simp

private theorem encode_rowW_cast (a0 b0 c0 a1 b1 c1 a2 b2 c2 : Nat) :
    ((Encodable.encode (rowW (a0, b0, c0) (a1, b1, c1) (a2, b2, c2)) : Nat) : V) =
      hfsRowW (pack (a0 : V) (b0 : V) (c0 : V)) (pack (a1 : V) (b1 : V) (c1 : V))
        (pack (a2 : V) (b2 : V) (c2 : V)) := by
  simp only [rowW, encode_list_cons_cast, pack_natCast, hfsRowW]; simp

private theorem encode_rowQ_cast (a0 b0 c0 a1 b1 c1 a2 b2 c2 : Nat) :
    ((Encodable.encode (rowQ (a0, b0, c0) (a1, b1, c1) (a2, b2, c2)) : Nat) : V) =
      hfsRowQ (pack (a0 : V) (b0 : V) (c0 : V)) (pack (a1 : V) (b1 : V) (c1 : V))
        (pack (a2 : V) (b2 : V) (c2 : V)) := by
  simp only [rowQ, encode_list_cons_cast, pack_natCast, hfsRowQ]
  simp

/-- Derives `evalWordCodeV = y + 1` from a halting configuration at time `t0 ≤ T`. -/
theorem evalWordCodeV_of_halt_at {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {param e x y t0 T q wL qL qH qR tr : V}
    (hy : Word y) (ht : t0 ≤ T) (hq : q < len e) (hqH : qH < 3)
    (hRowLen : len (nth e q) = 9) (hIns : nth (nth e q) (3 * 2 + qH) = pack 0 0 0)
    (hAt : execOracle OVal hO param e x t0 = ⟪pack q (pack wL 2 (encodeSyms y 0)) (pack qL qH qR), tr⟫) :
    evalWordCodeV OVal hO param e x T = y + 1 := by
  ptm_fast_pa V
  have hObs : observeOracle e (π₁ (execOracle OVal hO param e x t0)) = 2 := by
    rw [hAt, pi₁_pair]; exact observe_hfs_halt hq hqH hRowLen hIns
  have hRead : readWorkWord (π₁ (execOracle OVal hO param e x t0)) = y := by
    rw [hAt, pi₁_pair]; unfold readWorkWord
    simp only [coefficient_pack, exponent_pack]
    exact queryWordHFS_encodeSyms hy (by simp [fstIdx, pi₁_zero])
  have hEv0 : evalWordCodeV OVal hO param e x t0 = y + 1 := by
    unfold evalWordCodeV; dsimp only; simp only [hObs, ↓reduceIte, hRead]
  exact evalWordCodeV_mono OVal hO ht hEv0

/-- Rewrites `initOracle x` into suffix-encoding form at offset `0`. -/
theorem initOracle_eq_suffix0 {x : V} (hx : Word x) :
    initOracle x = pack 0 (pack 0 (fstIdx (encodeSymsIter x (lh x) 0 (lh x - 0)))
      (sndIdx (encodeSymsIter x (lh x) 0 (lh x - 0)))) (pack 0 0 0) := by
  rw [Arithmetic.sub_zero]
  change initOracle x = pack 0 (pack 0 (fstIdx (encodeSyms x 0)) (sndIdx (encodeSyms x 0))) (pack 0 0 0)
  simp [initOracle, PNP.ArithmeticEvaluator.init, PNP.ArithmeticExecution.state, encodeSyms_eq_input hx, pack]

/-- Execution theorem for `baseTMPPPSolverCode`: on every normalized binary input `x`,
`baseTMPPPSolverCode` halts within `10 * power (lh x + 2) 1` physical tape transitions and outputs
`canonTMPPPWitness (lh x)`. -/
theorem baseTMPPPSolverCode_execV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (param x : V) (hx : Word x) :
    evalWordCodeV OVal hO param (baseTMPPPSolverCode : V) x (10 * power (lh x + 2) 1) =
      canonTMPPPWitness (lh x) + 1 := by
  ptm_fast_pa V
  have hLen : (0 : V) + 12 ≤ len (baseTMPPPSolverCode : V) := by
    rw [zero_add, show baseTMPPPSolverCode = Encodable.encode baseTMPPPSolverProg from rfl,
      len_encode_list_cast]; simp [baseTMPPPSolverProg]
  have hRows : ∀ j < (12 : V), nth (baseTMPPPSolverCode : V) (0 + j) = fallbackRow 0 j := by
    intro j hj; rw [zero_add]
    obtain ⟨k, hk, rfl⟩ := exists_natCast_of_lt 12 hj
    rw [show baseTMPPPSolverCode = Encodable.encode baseTMPPPSolverProg from rfl,
      nth_encode_list_cast baseTMPPPSolverProg k (by simpa [baseTMPPPSolverProg] using hk)]
    match k with
    | 0 => simp [baseTMPPPSolverProg, fallbackRow, encode_rowW_cast]
    | 1 => simp [baseTMPPPSolverProg, fallbackRow, encode_rowAll_cast]
    | 2 => simp [baseTMPPPSolverProg, fallbackRow, encode_rowAll_cast]
    | 3 => simp [baseTMPPPSolverProg, fallbackRow, encode_rowAll_cast]
    | 4 => simp [baseTMPPPSolverProg, fallbackRow, encode_rowAll_cast]
    | 5 => simp [baseTMPPPSolverProg, fallbackRow, encode_rowAll_cast]
    | 6 => simp [baseTMPPPSolverProg, fallbackRow, encode_rowAll_cast]
    | 7 => rw [show (baseTMPPPSolverProg[7]'(by decide)) = rowQ (11, 11, 5) (8, 8, 4) (8, 8, 4) from rfl,
        encode_rowQ_cast]; simpa [zero_add] using (fallbackRow_7 (0 : V)).symm
    | 8 => simp [baseTMPPPSolverProg, fallbackRow, encode_rowAll_cast]
    | 9 => simp [baseTMPPPSolverProg, fallbackRow, encode_rowAll_cast]
    | 10 => simp [baseTMPPPSolverProg, fallbackRow, encode_rowAll_cast]
    | 11 => rw [show (baseTMPPPSolverProg[11]'(by decide)) = rowAll (0, 0, 0) from rfl,
        encode_rowAll_cast]; simp only [Nat.cast_ofNat]; exact (fallbackRow_11 (0 : V)).symm
    | _ + 12 => exact absurd hk (by omega)
  obtain ⟨wL1, hWL1, hScan⟩ := fallback_scan_execV hO hx hLen hRows param 0 0 0 tapeSymsLt3_zero (Arithmetic.zero_le _)
  obtain ⟨wL2, qR2, hEmit⟩ := fallback_emit_execV hO hLen hRows param wL1 (lh x) 0 hWL1
  have hAt : execOracle OVal hO param (baseTMPPPSolverCode : V) x ((3 * lh x + 1) + (5 * lh x + 5)) =
      ⟪pack (0 + 11) (pack wL2 2 (encodeSyms (canonTMPPPWitness (lh x)) 0)) (pack 0 0 qR2), 0⟫ := by
    rw [oneTape_zero] at hScan
    rw [execOracle_eq_runOracle, runOracle_add, initOracle_eq_suffix0 hx,
      show (3 * lh x + 1) = 3 * (lh x - 0) + 1 by rw [Arithmetic.sub_zero], hScan, hEmit]
  have hTime : (3 * lh x + 1) + (5 * lh x + 5) ≤ 10 * power (lh x + 2) 1 := by
    rw [power_one, mul_add]
    calc (3 * lh x + 1) + (5 * lh x + 5) = 8 * lh x + 6 := by
          rw [show (8 : V) = 3 + 5 by norm_num, add_mul, show (6 : V) = 1 + 5 by norm_num]; ac_rfl
      _ ≤ 10 * lh x + 10 * 2 := add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num)
  have hRow11 := hRows 11 (by norm_num)
  rw [zero_add, fallbackRow_11] at hRow11
  rw [zero_add] at hAt
  exact evalWordCodeV_of_halt_at hO (canonTMPPPWitness_props (lh x)).1 hTime
    (lt_of_lt_of_le (by norm_num) hLen) (by norm_num)
    (by rw [hRow11, hfsRowAll_len]) (by rw [hRow11]; exact hfsRowAll_nth (by norm_num) (by norm_num)) hAt

end BaselineSolver

end PNP.PhysicalTMPPPVerifier
