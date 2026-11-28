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
  have hb01 : znth w k = 0 ∨ znth w k = 1 := by
    rcases zero_or_succ (znth w k) with h0 | ⟨j, hj⟩
    · exact Or.inl h0
    · rcases zero_or_succ j with rfl | ⟨j', rfl⟩
      · exact Or.inr (by simpa using hj)
      · exfalso; rw [hj] at hbLt
        exact not_le_of_gt hbLt (by rw [show (2 : V) = 0 + 1 + 1 by norm_num]; exact add_le_add_left (add_le_add_left (Arithmetic.zero_le j') 1) 1)
  have hsubEq : lh w - k = (lh w - (k + 1)) + 1 := by
    have h1 : (lh w - k) + k = lh w := sub_add_self_of_le (le_of_lt hk)
    have h2 : ((lh w - (k + 1)) + 1) + k = lh w := by
      calc ((lh w - (k + 1)) + 1) + k = (lh w - (k + 1)) + (k + 1) := by ac_rfl
        _ = lh w := sub_add_self_of_le hk1
    exact (add_left_inj k).mp (h1.trans h2.symm)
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
      have hlt2 : lh w - (k + 1) - (i + 1) < lh w - (k + 1) := by
        have h1 := sub_add_self_of_le (lt_iff_succ_le.mp hi')
        calc lh w - (k + 1) - (i + 1) < (lh w - (k + 1) - (i + 1)) + (i + 1) :=
              lt_add_of_pos_right _ (add_pos_of_nonneg_of_pos (Arithmetic.zero_le i) Arithmetic.zero_lt_one)
          _ = lh w - (k + 1) := h1
      rw [hidx, sliceWord_znth _ _ _ _ (by rw [hsubEq]; exact add_lt_add_left hlt2 1),
        sliceWord_znth _ _ _ _ hlt2]
      congr 1; ac_rfl
    · have hiEq : i = lh w - (k + 1) := (add_left_inj 1).mp heq
      have hL : lh (revWord (sliceWord w (k + 1) (lh w - (k + 1)))) = lh w - (k + 1) := by
        rw [lh_revWord hWt', sliceWord_lh]
      have hLast := znth_append_last (a := znth w k) (revWord_word hWt').1
      rw [hL] at hLast
      rw [hiEq, hLast, ← hsubEq, Arithmetic.sub_self,
        sliceWord_znth _ _ _ _ (by rw [hsubEq]; exact add_pos_of_nonneg_of_pos (Arithmetic.zero_le _) Arithmetic.zero_lt_one),
        add_zero]

private theorem pp_unit_bound {M : V} {regs : Fin RPP → V} (hT : totLen regs ≤ M) :
    10 * totLen regs + 10 * (RPP : V) + 6 ≤ wUnit RPP M :=
  wStep_le_wUnit hT

private theorem pp_query_bound {M : V} {regs : Fin RPP → V} (hT : totLen regs ≤ M) :
    9 * totLen regs + 4 * (RPP : V) + 9 ≤ wUnit RPP M := by
  dsimp only [wUnit]
  exact add_le_add (add_le_add (mul_le_mul_v (by norm_num) hT) (Arithmetic.mul_le_mul_right (by norm_num))) (by norm_num)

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
  let StepDef : ArithmeticSemisentence 3 :=
    “out j pV. ∃ r0 kV remV lRem bU s1 s2 s3 uK slT revT slD c1 c2 dk dr,
      !pi₁Def r0 pV ∧ !pi₂Def c1 pV ∧ !pi₁Def kV c1 ∧ !pi₂Def c2 c1 ∧ !pi₁Def remV c2 ∧ !pi₂Def bU c2 ∧
      !lhDef lRem remV ∧ !subDef dk kV j ∧ !unaryWordDef.val uK dk ∧
      !subDef dr lRem j ∧ !sliceWordDef.val slT remV j dr ∧ !PhysicalTMWordVM.revWordDef.val revT slT ∧
      !sliceWordDef.val slD remV 0 j ∧
      !(vecSetDef RPP cntReg).val s1 r0 uK ∧ !(vecSetDef RPP rpRev).val s2 s1 revT ∧
      !(vecSetDef RPP dstReg).val s3 s2 slD ∧ !pairDef out s3 (j * bU)”
  have hStepDef : ∀ j out : V, StepDef.Evalb ![out, j, ⟪packRegs RPP regs, ⟪k, ⟪rem, 3 * wUnit RPP M⟫⟫⟫] ↔
      out = ⟪packRegs RPP (regsK j), BK j⟫ := fun j out => by
    ptm_evalb_simp [StepDef, vecSetDef_eval, unpackRegs_packRegs, PhysicalTMWordVM.revWordDef_eval, regsK, BK]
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
    have hT2 : totLen (slotSet (slotSet regs cntReg (unaryWord (k - j))) rpRev (revWord (sliceWord rem j (lh rem - j)))) ≤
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
    have hSub : k - j = (k - (j + 1)) + 1 := by
      have h1 : (k - j) + j = k := sub_add_self_of_le (le_of_lt hjK)
      have h2 : ((k - (j + 1)) + 1) + j = k := by
        calc ((k - (j + 1)) + 1) + j = (k - (j + 1)) + (j + 1) := by ac_rfl
          _ = k := sub_add_self_of_le (lt_iff_succ_le.mp hjK)
      exact (add_left_inj j).mp (h1.trans h2.symm)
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
        hWpop (revWord_word hWt') hb01 (by simp only [stPop, regsK, slotSet, hcr.symm, hdr.symm, ↓reduceIte, hRevPeel]) hBranch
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
    have hSub : k - n = (k - (n + 1)) + 1 := by
      have h1 : (k - n) + n = k := sub_add_self_of_le (le_of_lt hRemLt)
      have h2 : ((k - (n + 1)) + 1) + n = k := by
        calc ((k - (n + 1)) + 1) + n = (k - (n + 1)) + (n + 1) := by ac_rfl
          _ = k := sub_add_self_of_le (lt_iff_succ_le.mp hRemLt)
      exact (add_left_inj n).mp (h1.trans h2.symm)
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
    have hS : ∀ m i : Nat, i + m = RPP →
        slotSum RPP regs0 i m = if i ≤ rpRev.val ∧ rpRev.val < i + m then lh z else 0 := by
      intro m; induction m with
      | zero => intro i _; simp [slotSum]
      | succ m ih =>
        intro i hm; have hi : i < RPP := by omega
        simp only [slotSum, hi, ↓reduceDIte, ih (i + 1) (by omega), h1 ⟨i, hi⟩]
        by_cases hEq : i = 1
        · subst hEq; simp [rpRev, lh_revWord hz]
        · have hne : (⟨i, hi⟩ : Fin RPP) ≠ rpRev := fun h => hEq (congrArg Fin.val h)
          have hiff : (i ≤ 1 ∧ 1 < i + (m + 1)) ↔ (i + 1 ≤ 1 ∧ 1 < i + 1 + m) := by omega
          simp [hne, hEq, rpRev, hiff]
    exact le_of_eq (by simpa [totLen] using hS RPP 0 (by omega))
  let regsK : V → Fin RPP → V := fun k =>
    slotSet (slotSet (slotSet regs0 rpLoop (unaryWord 1)) rpRev
      (revWord (sliceWord z k (lh z - k)))) rpN (unaryWord k)
  let BK : V → V := fun k => k * (4 * wUnit RPP M)
  let StepDef : ArithmeticSemisentence 3 :=
    “out k pV. ∃ r0 zV lz bU u1 uK slT revT s1 s2 s3 c1 dz,
      !pi₁Def r0 pV ∧ !pi₂Def c1 pV ∧ !pi₁Def zV c1 ∧ !pi₂Def bU c1 ∧
      !lhDef lz zV ∧ !unaryWordDef.val u1 1 ∧ !unaryWordDef.val uK k ∧
      !subDef dz lz k ∧ !sliceWordDef.val slT zV k dz ∧ !PhysicalTMWordVM.revWordDef.val revT slT ∧
      !(vecSetDef RPP rpLoop).val s1 r0 u1 ∧ !(vecSetDef RPP rpRev).val s2 s1 revT ∧
      !(vecSetDef RPP rpN).val s3 s2 uK ∧ !pairDef out s3 (k * bU)”
  have hStepDef : ∀ k out : V, StepDef.Evalb ![out, k, ⟪packRegs RPP regs0, ⟪z, 4 * wUnit RPP M⟫⟫] ↔
      out = ⟪packRegs RPP (regsK k), BK k⟫ := fun k out => by
    ptm_evalb_simp [StepDef, vecSetDef_eval, unpackRegs_packRegs, PhysicalTMWordVM.revWordDef_eval, regsK, BK]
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
    refine ⟨allWords_slotSet (allWords_slotSet (allWords_slotSet hW0 (unaryWord_word _)) (revWord_word hWt)) (unaryWord_word _), ?_⟩
    have h1 := totLen_slotSet_le_add regs0 rpLoop (unaryWord (1 : V))
    have h2 : totLen (slotSet (slotSet regs0 rpLoop (unaryWord 1)) rpRev (revWord (sliceWord z k (lh z - k)))) ≤
        totLen (slotSet regs0 rpLoop (unaryWord 1)) := totLen_slotSet_le_of_le (by
      simp only [regs0, slotSet, show rpRev ≠ rpLoop by decide, ↓reduceIte, lh_revWord hz, lh_revWord hWt, sliceWord_lh]
      exact le_self_add.trans (le_of_eq (sub_add_self_of_le hk)))
    have h3 := totLen_slotSet_le_add (slotSet (slotSet regs0 rpLoop (unaryWord 1)) rpRev (revWord (sliceWord z k (lh z - k)))) rpN (unaryWord k)
    rw [lh_unaryWord] at h1 h3
    calc totLen (regsK k) + 2 ≤ ((totLen regs0 + 1) + k) + 2 :=
          add_le_add_left (h3.trans (add_le_add_left (h2.trans h1) k)) 2
      _ ≤ ((lh z + 1) + lh z) + 2 := add_le_add_left (add_le_add (add_le_add_left hT0 1) hk) 2
      _ = 2 * lh z + 3 := by rw [two_mul]; simp only [show (3 : V) = 1 + 2 by norm_num]; ac_rfl
      _ ≤ 2 * lh z + 4 := add_le_add_right (by norm_num) _
      _ ≤ M := hM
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
    have hT3 : totLen s3 ≤ M := by
      have hS2Eq : s2 = slotSet (slotSet (slotSet regs0 rpLoop 0) rpRev
          (revWord (sliceWord z (k + 1) (lh z - (k + 1))))) rpN (unaryWord k) := by
        funext j; by_cases h1 : j = rpRev
        · rw [h1]; simp only [s2, slotSet, show rpRev ≠ rpN by decide, ↓reduceIte]
        · by_cases h2 : j = rpN
          · rw [h2]; simp only [s2, s1, regsK, slotSet, show rpN ≠ rpRev by decide,
              show rpN ≠ rpLoop by decide, ↓reduceIte]
          · by_cases h3 : j = rpLoop
            · rw [h3]; simp only [s2, s1, slotSet, show rpLoop ≠ rpRev by decide, show rpLoop ≠ rpN by decide, ↓reduceIte]
            · simp only [s2, s1, regsK, slotSet, h1, h2, h3, ↓reduceIte]
      have hS3Eq : s3 = slotSet (slotSet (slotSet regs0 rpLoop 0) rpRev
          (revWord (sliceWord z (k + 1) (lh z - (k + 1))))) rpN (unaryWord (k + 1)) := by
        funext j; by_cases h1 : j = rpN
        · rw [h1]; simp only [s3, s2, s1, regsK, slotSet, show rpN ≠ rpRev by decide,
            show rpN ≠ rpLoop by decide, ↓reduceIte, unaryWord_succ]
        · rw [show s3 j = s2 j by simp [s3, slotSet, h1], hS2Eq]
          simp only [slotSet, h1, ↓reduceIte]
      rw [hS3Eq]
      have hBase : totLen (slotSet (slotSet regs0 rpLoop 0) rpRev
          (revWord (sliceWord z (k + 1) (lh z - (k + 1))))) ≤ lh z := by
        have hA : totLen (slotSet regs0 rpLoop 0) ≤ totLen regs0 := totLen_slotSet_le_of_le (by simp)
        have hB : totLen (slotSet (slotSet regs0 rpLoop 0) rpRev
            (revWord (sliceWord z (k + 1) (lh z - (k + 1))))) ≤ totLen (slotSet regs0 rpLoop 0) :=
          totLen_slotSet_le_of_le (by
            simp only [regs0, slotSet, initRegs, show rpRev ≠ rpLoop by decide, show rpRev ≠ rpIn by decide,
              ↓reduceIte, lh_revWord hz, lh_revWord hWt', sliceWord_lh]
            exact (le_self_add (b := k + 1)).trans (le_of_eq (sub_add_self_of_le (lt_iff_succ_le.mp hk))))
        exact hB.trans (hA.trans hT0)
      have hAdd := totLen_slotSet_le_add (slotSet (slotSet regs0 rpLoop 0) rpRev
        (revWord (sliceWord z (k + 1) (lh z - (k + 1))))) rpN (unaryWord (k + 1))
      rw [lh_unaryWord] at hAdd
      have hK1 : k + 1 ≤ lh z := lt_iff_succ_le.mp hk
      calc totLen (slotSet (slotSet (slotSet regs0 rpLoop 0) rpRev
            (revWord (sliceWord z (k + 1) (lh z - (k + 1))))) rpN (unaryWord (k + 1)))
          ≤ lh z + (k + 1) := hAdd.trans (add_le_add_left hBase _)
        _ ≤ lh z + lh z := add_le_add_right hK1 _
        _ = 2 * lh z := (two_mul _).symm
        _ ≤ 2 * lh z + 4 := le_self_add
        _ ≤ M := hM
    have hPushN : WRunV hO (.push rpN true) param s2 s3 0 (wUnit RPP M) :=
      (WRunV.push hO rpN true param s2 hW2).weaken (pp_unit_bound (le_self_add.trans hT2))
    have hPushL : WRunV hO (.push rpLoop true) param s3 (regsK (k + 1)) 0 (wUnit RPP M) := by
      have hEq : slotSet s3 rpLoop (s3 rpLoop ⁀' (if true then 1 else 0)) = regsK (k + 1) := by
        funext j; by_cases h1 : j = rpN
        · rw [h1]; simp only [s3, s2, s1, regsK, slotSet, show rpN ≠ rpLoop by decide, show rpN ≠ rpRev by decide,
            ↓reduceIte, unaryWord_succ]
        · by_cases h2 : j = rpRev
          · rw [h2]; simp only [s3, s2, s1, regsK, slotSet, show rpRev ≠ rpLoop by decide, show rpRev ≠ rpN by decide, ↓reduceIte]
          · by_cases h3 : j = rpLoop
            · rw [h3]; simp only [s3, s2, s1, regsK, slotSet, show rpLoop ≠ rpN by decide, show rpLoop ≠ rpRev by decide,
                ↓reduceIte, unaryWord_one]
            · simp only [s3, s2, s1, regsK, slotSet, h1, h2, h3, ↓reduceIte]
      rw [← hEq]
      exact (WRunV.push hO rpLoop true param s3 hW3).weaken (pp_unit_bound hT3)
    have hBody : WRunV hO (.popBranch rpRev .haltReject .nop (.seq (.push rpN true) (.push rpLoop true)))
        param s1 (regsK (k + 1)) 0 (3 * wUnit RPP M) := by
      have h10 : (1 : V) ≠ 0 := Arithmetic.one_ne_zero
      have hBr := WRunV.popBranch_bit (r := rpRev) (onE := .haltReject) (on0 := .nop)
        (on1 := .seq (.push rpN true) (.push rpLoop true)) hW1 (revWord_word hWt') hb01
        (by simp only [s1, regsK, slotSet, show rpRev ≠ rpLoop by decide, show rpRev ≠ rpN by decide, ↓reduceIte, hRevP])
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
    have hEnd := (wRunV_whilePop_step_halt (r := rpLoop) (on0 := .nop) (exIdx := 2) (w' := 0) (b := 1) (by decide) hWn word_zero (Or.inr rfl)
      (by simp [regsK, slotSet, unaryWord_one]) (by simpa [Arithmetic.one_ne_zero] using hRejBody)).weaken
      (b2 := 3 * wUnit RPP M) (by rw [show (3 : V) = 1 + 2 by norm_num, add_mul, one_mul]; exact add_le_add_left (pp_unit_bound hTn) _)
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
      funext j; by_cases h1 : j = rpRev
      · rw [h1]; simp only [sFin, slotSet, show rpRev ≠ rpN by decide, ↓reduceIte]
      · by_cases h2 : j = rpN
        · rw [h2]; simp only [s1, regsK, sFin, slotSet, show rpN ≠ rpRev by decide, show rpN ≠ rpLoop by decide, ↓reduceIte]
        · by_cases h3 : j = rpLoop
          · rw [h3]; simp only [s1, regsK, sFin, regs0, slotSet, initRegs, show rpLoop ≠ rpRev by decide,
              show rpLoop ≠ rpN by decide, show rpLoop ≠ rpIn by decide, show rpLoop.val ≠ 0 by decide, ↓reduceIte]
          · simp only [s1, regsK, sFin, slotSet, h1, h2, h3, ↓reduceIte]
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
        (by simp only [s1, regsK, slotSet, show rpRev ≠ rpLoop by decide, show rpRev ≠ rpN by decide, ↓reduceIte, hRevP])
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
      exact Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left (wUnit_mono (le_trans le_self_add (le_trans le_self_add hM)))))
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
  let StepDef : ArithmeticSemisentence 3 :=
    “out k pV. ∃ r2 uV vV LV bU su sv s1' s2' c1 c2 c3 dL,
      !pi₁Def r2 pV ∧ !pi₂Def c1 pV ∧ !pi₁Def uV c1 ∧ !pi₂Def c2 c1 ∧
      !pi₁Def vV c2 ∧ !pi₂Def c3 c2 ∧ !pi₁Def LV c3 ∧ !pi₂Def bU c3 ∧
      !subDef dL LV k ∧ !sliceWordDef.val su uV 0 dL ∧ !sliceWordDef.val sv vV 0 dL ∧
      !(vecSetDef RPP rpT1).val s1' r2 su ∧ !(vecSetDef RPP rpT2).val s2' s1' sv ∧
      !pairDef out s2' (k * bU)”
  have hStepDef : ∀ k out : V, StepDef.Evalb ![out, k, ⟪packRegs RPP s2, ⟪u, ⟪v, ⟪L, 3 * wUnit RPP M⟫⟫⟫⟫] ↔
      out = ⟪packRegs RPP (regsK k), BK k⟫ := fun k out => by
    ptm_evalb_simp [StepDef, vecSetDef_eval, unpackRegs_packRegs, regsK, BK]
  have hR0 : regsK 0 = s2 := by
    funext j; by_cases h1 : j = rpT2
    · rw [h1]; simp only [regsK, s2, slotSet, ↓reduceIte, Arithmetic.sub_zero, ← hlv, sliceWord_self hvW.1]
    · by_cases h2 : j = rpT1
      · rw [h2]; simp only [regsK, s2, s1, slotSet, show rpT1 ≠ rpT2 by decide, ↓reduceIte, Arithmetic.sub_zero, ← hlu, sliceWord_self huW.1]
      · simp only [regsK, slotSet, h1, h2, ↓reduceIte]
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
        WRunV hO (if b = 0 then .popBranch rpT2 .haltReject .nop (.seq (wClear rpT1) (.seq (wClear rpT2) (.push rpLoop true)))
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
      funext j; by_cases h1 : j = rpT2
      · rw [h1]; simp [regsK, slotSet]
      · by_cases h2 : j = rpT1
        · rw [h2]; simp [st1, regsK, slotSet, h1]
        · simp [st1, regsK, slotSet, h1, h2]
    refine ⟨sliceWord u 0 (L - (k + 1)), znth u (L - (k + 1)), 2 * wUnit RPP M, hWk, hWu', hb01,
      by simp only [regsK, slotSet, show rpT1 ≠ rpT2 by decide, ↓reduceIte, hPu], ?_, ?_⟩
    · dsimp only [BK]; rw [add_mul k 1, one_mul]; refine add_le_add_right ?_ _
      rw [show (3 : V) = 1 + 2 by norm_num, add_mul, one_mul]
      exact add_le_add_left (pp_unit_bound (le_self_add.trans hTk2)) _
    · rcases hb01 with h0 | h1
      · simp only [h0, ↓reduceIte]
        have hBr := WRunV.popBranch_bit (r := rpT2) (onE := .haltReject) (on0 := .nop)
          (on1 := .seq (wClear rpT1) (.seq (wClear rpT2) (.push rpLoop true))) hWst1 hWv' (Or.inl (hEqB.symm.trans h0))
          (by simp only [st1, regsK, slotSet, show rpT2 ≠ rpT1 by decide, ↓reduceIte, hPv, ← hEqB, h0])
          (by rw [hEqB.symm.trans h0, hEqNext]; simpa using WRunV.nop hO param (regsK (k + 1)))
        exact hBr.weaken (by rw [two_mul]; exact add_le_add (pp_unit_bound hTst1) (one_le_wUnit RPP M))
      · have h10 : (1 : V) ≠ 0 := Arithmetic.one_ne_zero
        simp only [h1, h10, ↓reduceIte]
        have hBr := WRunV.popBranch_bit (r := rpT2) (onE := .haltReject)
          (on0 := .seq (wClear rpT1) (.seq (wClear rpT2) (.push rpLoop true))) (on1 := .nop)
          hWst1 hWv' (Or.inr (hEqB.symm.trans h1))
          (by simp only [st1, regsK, slotSet, show rpT2 ≠ rpT1 by decide, ↓reduceIte, hPv, ← hEqB, h1])
          (by rw [hEqB.symm.trans h1]; simpa [h10, hEqNext] using WRunV.nop hO param (regsK (k + 1)))
        exact hBr.weaken (by rw [two_mul]; exact add_le_add (pp_unit_bound hTst1) (one_le_wUnit RPP M))
  constructor
  · intro hNeq
    have hex : ∃ k < L, znth u (L - (k + 1)) ≠ znth v (L - (k + 1)) := by
      by_contra hall; push Not at hall
      apply hNeq; apply word_ext huW hvW (hlu.trans hlv.symm); intro i hi
      rw [hlu] at hi
      have hkLt : L - (i + 1) < L := by
        have h1 := sub_add_self_of_le (lt_iff_succ_le.mp hi)
        calc L - (i + 1) < (L - (i + 1)) + (i + 1) :=
              lt_add_of_pos_right _ (add_pos_of_nonneg_of_pos (Arithmetic.zero_le i) Arithmetic.zero_lt_one)
          _ = L := h1
      have hsub : L - (L - (i + 1) + 1) = i := by
        have h1 := sub_add_self_of_le (lt_iff_succ_le.mp hi)
        have h2 : i + (L - (i + 1) + 1) = L := by
          calc i + (L - (i + 1) + 1) = (L - (i + 1)) + (i + 1) := by ac_rfl
            _ = L := h1
        exact (add_left_inj (L - (i + 1) + 1)).mp ((sub_add_self_of_le (le_trans le_add_self (le_of_eq h2))).trans h2.symm)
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
      simp only [regsK, slotSet, show rpT1 ≠ rpT2 by decide, ↓reduceIte, hPu, hWu'.1.lh_seqCons]; exact le_self_add)) 2).trans hTk2
    let st2 := slotSet st1 rpT2 (sliceWord v 0 (L - (kMin + 1)))
    have hWst2 : AllWords st2 := allWords_slotSet hWst1 hWv'
    have hTst2 : totLen st2 + 2 ≤ M := (add_le_add_left (totLen_slotSet_le_of_le (by
      simp only [st1, regsK, slotSet, show rpT2 ≠ rpT1 by decide, ↓reduceIte, hPv, hWv'.1.lh_seqCons]; exact le_self_add)) 2).trans hTst1
    have hC1 := (wClear_runV hO rpT1 param st2 hWst2).weaken (b2 := (L + 1) * wUnit RPP M) (by
      refine mul_le_mul_v (add_le_add_left ?_ 1) ?_
      · simp only [st2, st1, slotSet, show rpT1 ≠ rpT2 by decide, ↓reduceIte, sliceWord_lh]
        exact le_self_add.trans (le_of_eq (sub_add_self_of_le (lt_iff_succ_le.mp hkMinLt)))
      · dsimp only [wUnit]; exact add_le_add (add_le_add_left (Arithmetic.mul_le_mul_left (le_self_add.trans hTst2)) _) (by norm_num))
    let st3 := slotSet st2 rpT1 0
    have hWst3 : AllWords st3 := allWords_slotSet hWst2 word_zero
    have hTst3 : totLen st3 + 2 ≤ M := (add_le_add_left (totLen_slotSet_le_of_le (by simp)) 2).trans hTst2
    have hC2 := (wClear_runV hO rpT2 param st3 hWst3).weaken (b2 := (L + 1) * wUnit RPP M) (by
      refine mul_le_mul_v (add_le_add_left ?_ 1) ?_
      · simp only [st3, st2, slotSet, show rpT2 ≠ rpT1 by decide, ↓reduceIte, sliceWord_lh]
        exact le_self_add.trans (le_of_eq (sub_add_self_of_le (lt_iff_succ_le.mp hkMinLt)))
      · dsimp only [wUnit]; exact add_le_add (add_le_add_left (Arithmetic.mul_le_mul_left (le_self_add.trans hTst3)) _) (by norm_num))
    let st4 := slotSet st3 rpT2 0
    have hEqSt4 : st4 = regs := by
      funext j; by_cases h1 : j = rpT2
      · rw [h1]; simp [st4, slotSet, hBlank.2.2.1]
      · by_cases h2 : j = rpT1
        · rw [h2]; simp [st4, st3, slotSet, h1, hBlank.2.1]
        · simp [st4, st3, st2, st1, regsK, s2, s1, slotSet, h1, h2]
    change WRunV hO (wClear rpT2) param st3 st4 0 ((L + 1) * wUnit RPP M) at hC2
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
      have h1 := totLen_slotSet_le_add regs rpLoop (unaryWord (1 : V))
      rw [lh_unaryWord] at h1
      exact h1.trans (le_trans (add_le_add (a := totLen regs) (b := 2 * totLen regs) (c := 1) (d := 8)
          (by rw [two_mul]; exact le_self_add) (by norm_num))
        (by calc 2 * totLen regs + 8 ≤ 2 * totLen regs + 4 * L + 8 := by
                  have : 2 * totLen regs + 8 ≤ 2 * totLen regs + 8 + 4 * L := le_self_add
                  exact this.trans (le_of_eq (by ac_rfl))
             _ ≤ M := hM))
    have hClearSeq := WRunV.seq_cont hC1 (WRunV.seq_cont hC2 hPFlag)
    have hDiffStep : WRunV hO (if znth u (L - (kMin + 1)) = 0
        then .popBranch rpT2 .haltReject .nop (.seq (wClear rpT1) (.seq (wClear rpT2) (.push rpLoop true)))
        else .popBranch rpT2 .haltReject (.seq (wClear rpT1) (.seq (wClear rpT2) (.push rpLoop true))) .nop)
        param st1 stFlag 0 ((2 * L + 4) * wUnit RPP M) := by
      have hB : (10 * totLen st1 + 10 * (RPP : V) + 6) + ((L + 1) * wUnit RPP M + ((L + 1) * wUnit RPP M + wUnit RPP M)) ≤
          (2 * L + 4) * wUnit RPP M := by
        calc _ ≤ wUnit RPP M + ((L + 1) * wUnit RPP M + ((L + 1) * wUnit RPP M + wUnit RPP M)) :=
              add_le_add_left (pp_unit_bound (le_self_add.trans hTst1)) _
          _ = (2 * L + 4) * wUnit RPP M := by
              rw [two_mul L, show (4 : V) = 1 + 1 + 1 + 1 by norm_num]
              simp only [add_mul, one_mul]; ac_rfl
      rcases hbU with hu0 | hu1 <;> rcases hbV with hv0 | hv1
      · exact absurd (hu0.trans hv0.symm) hDiffMin
      · have h10 : (1 : V) ≠ 0 := Arithmetic.one_ne_zero
        simp only [hu0, ↓reduceIte]
        exact (WRunV.popBranch_bit (onE := .haltReject) (on0 := .nop)
          (on1 := .seq (wClear rpT1) (.seq (wClear rpT2) (.push rpLoop true))) hWst1 hWv' (Or.inr hv1)
          (by simp only [st1, regsK, slotSet, show rpT2 ≠ rpT1 by decide, ↓reduceIte, hPv])
          (by simpa only [hv1, h10, ↓reduceIte] using hClearSeq)).weaken hB
      · have h10 : (1 : V) ≠ 0 := Arithmetic.one_ne_zero
        simp only [hu1, h10, ↓reduceIte]
        exact (WRunV.popBranch_bit (onE := .haltReject)
          (on0 := .seq (wClear rpT1) (.seq (wClear rpT2) (.push rpLoop true))) (on1 := .nop) hWst1 hWv' (Or.inl hv0)
          (by simp only [st1, regsK, slotSet, show rpT2 ≠ rpT1 by decide, ↓reduceIte, hPv])
          (by simpa only [hv0, ↓reduceIte] using hClearSeq)).weaken hB
      · exact absurd (hu1.trans hv1.symm) hDiffMin
    have hEndEmpty := (WRunV.whilePop_empty hO rpT1
      (.popBranch rpT2 .haltReject .nop (.seq (wClear rpT1) (.seq (wClear rpT2) (.push rpLoop true))))
      (.popBranch rpT2 .haltReject (.seq (wClear rpT1) (.seq (wClear rpT2) (.push rpLoop true))) .nop)
      param stFlag hWFlag
      (by simp [stFlag, slotSet, hBlank.2.1])).weaken (pp_unit_bound hTFlag)
    have hEnd := WRunV.whilePop_step_cont hWk hWu' hbU
      (by simp only [regsK, slotSet, show rpT1 ≠ rpT2 by decide, ↓reduceIte, hPu]) hDiffStep hEndEmpty
    have hLoop := WRunV.whilePop_ind StepDef ⟪packRegs RPP s2, ⟪u, ⟪v, ⟪L, 3 * wUnit RPP M⟫⟫⟫⟫ regsK BK hStepDef
      (fun k hk => hMatchStep k (lt_trans hk hkMinLt) (by
        by_contra hne; exact hMin k hk ⟨lt_trans hk hkMinLt, hne⟩)) hEnd
    rw [hR0] at hLoop
    have hPopFlag : WRunV hO (.popBranch rpLoop .haltReject .nop .nop) param stFlag regs 0 (2 * wUnit RPP M) := by
      have hEq : slotSet stFlag rpLoop 0 = regs := by
        funext j; by_cases h1 : j = rpLoop
        · rw [h1]; simp [slotSet, hBlank.2.2.2]
        · simp [stFlag, slotSet, h1]
      exact (WRunV.popBranch_bit (onE := .haltReject) (on0 := .nop) (on1 := .nop) hWFlag word_zero (Or.inr rfl)
        (by simp [stFlag, slotSet, unaryWord_one]) (by rw [hEq]; simpa [Arithmetic.one_ne_zero] using WRunV.nop hO param regs)).weaken
        (by rw [two_mul]; exact add_le_add (pp_unit_bound hTFlag) (one_le_wUnit RPP M))
    refine (WRunV.seq_cont hCopyU (WRunV.seq_cont hCopyV (WRunV.seq_cont hLoop hPopFlag))).weaken ?_
    have hkLeL : kMin ≤ L := le_of_lt hkMinLt
    have hMain : (L + 2) * (5 * wUnit RPP M) + ((L + 2) * (5 * wUnit RPP M) +
        ((BK kMin + (((10 * totLen (regsK kMin) + 10 * (RPP : V) + 6) + (2 * L + 4) * wUnit RPP M) + wUnit RPP M)) +
          2 * wUnit RPP M)) ≤ (4 * L + 16) * (6 * wUnit RPP M) := by
      calc _ ≤ (L + 2) * (5 * wUnit RPP M) + ((L + 2) * (5 * wUnit RPP M) +
            ((L * (3 * wUnit RPP M) + ((wUnit RPP M + (2 * L + 4) * wUnit RPP M) + wUnit RPP M)) + 2 * wUnit RPP M)) :=
            add_le_add_right (add_le_add_right (add_le_add_left (add_le_add
              (Arithmetic.mul_le_mul_right hkLeL) (add_le_add_left (add_le_add_left (pp_unit_bound (le_self_add.trans hTk2)) _) _)) _) _) _
        _ = (15 * L + 28) * wUnit RPP M := by
            rw [← mul_assoc (L + 2) 5, ← mul_assoc L 3, mul_comm L 3, add_mul L 2, mul_comm L 5,
              show (2 : V) * 5 = 10 by norm_num]
            have h1 : (5 * L + 10) * wUnit RPP M + ((5 * L + 10) * wUnit RPP M +
                ((3 * L * wUnit RPP M + ((1 * wUnit RPP M + (2 * L + 4) * wUnit RPP M) + 1 * wUnit RPP M)) +
                  2 * wUnit RPP M)) =
                (5 * L + 10 + (5 * L + 10 + (3 * L + (1 + (2 * L + 4) + 1) + 2))) * wUnit RPP M := by
              simp only [add_mul, one_mul]
            simpa only [one_mul] using h1.trans (by
              congr 1; calc 5 * L + 10 + (5 * L + 10 + (3 * L + (1 + (2 * L + 4) + 1) + 2))
                  = (5 + 5 + 3 + 2) * L + (10 + 10 + 1 + 4 + 1 + 2) := by simp only [add_mul]; ac_rfl
                _ = 15 * L + 28 := by norm_num)
        _ ≤ (24 * L + 96) * wUnit RPP M := Arithmetic.mul_le_mul_right (add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num))
        _ = (4 * L + 16) * (6 * wUnit RPP M) := by
            rw [← mul_assoc]; congr 1
            rw [add_mul, mul_comm (4 * L) 6, ← mul_assoc 6 4]; norm_num
    exact hMain
  · intro hEqUV
    obtain ⟨hWL, hTL2⟩ := hInv L (le_refl L)
    have hEqEnd : regsK L = regs := by
      funext j; by_cases h1 : j = rpT2
      · rw [h1]; simp [regsK, slotSet, Arithmetic.sub_self, hBlank.2.2.1]
      · by_cases h2 : j = rpT1
        · rw [h2]; simp [regsK, slotSet, h1, Arithmetic.sub_self, hBlank.2.1]
        · simp [regsK, s2, s1, slotSet, h1, h2]
    have hEnd := (WRunV.whilePop_empty hO rpT1
      (.popBranch rpT2 .haltReject .nop (.seq (wClear rpT1) (.seq (wClear rpT2) (.push rpLoop true))))
      (.popBranch rpT2 .haltReject (.seq (wClear rpT1) (.seq (wClear rpT2) (.push rpLoop true))) .nop)
      param (regsK L) hWL
      (by simp [regsK, slotSet, Arithmetic.sub_self])).weaken (pp_unit_bound (le_self_add.trans hTL2))
    have hLoop := WRunV.whilePop_ind StepDef ⟪packRegs RPP s2, ⟪u, ⟪v, ⟪L, 3 * wUnit RPP M⟫⟫⟫⟫ regsK BK hStepDef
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
              ((3 * L * wUnit RPP M + 1 * wUnit RPP M) + 2 * wUnit RPP M)) =
              (5 * L + 10 + (5 * L + 10 + (3 * L + 1 + 2))) * wUnit RPP M := by
            simp only [add_mul, one_mul]
          simpa only [one_mul] using h1.trans (by
            congr 1; calc 5 * L + 10 + (5 * L + 10 + (3 * L + 1 + 2))
                = (5 + 5 + 3) * L + (10 + 10 + 1 + 2) := by simp only [add_mul]; ac_rfl
              _ = 13 * L + 23 := by norm_num)
      _ ≤ (24 * L + 96) * wUnit RPP M := Arithmetic.mul_le_mul_right (add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num))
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
    funext j; by_cases hj : j = rpQ <;> simp [s2, s1, slotSet, hj]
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
        _ ≤ 2 * totLen regs + 4 * N + 8 := add_le_add (add_le_add_right (Arithmetic.mul_le_mul_right (by norm_num)) _) (by norm_num)
        _ ≤ M := hM)
  have hEq3 : slotSet s2 rpQ (concatWord (s2 rpQ) (s2 argReg)) = slotSet regs rpQ (concatWord (unaryWord i ⁀' 0) arg) := by
    funext j; by_cases hj : j = rpQ
    · rw [hj]; simp [s2, slotSet, hArgNeQ, harg]
    · simp [s2, slotSet, hj]
  rw [hEq3] at hApp
  refine (WRunV.seq_cont hC1 (WRunV.seq_cont hP0 hApp)).weaken ?_
  calc (N + 2) * (5 * wUnit RPP M) + (wUnit RPP M + (N + 2) * (5 * wUnit RPP M))
      ≤ (N + 2) * (5 * wUnit RPP M) + (5 * wUnit RPP M + (N + 2) * (5 * wUnit RPP M)) :=
        add_le_add_right (add_le_add_left (by rw [show (5 : V) = 1 + 4 by norm_num, add_mul, one_mul]; exact le_self_add) _) _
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
      ∃ regsEnd, AllWords regsEnd ∧ WRunV hO wPPQueryLoop param regs regsEnd 0 ((N + 2) * ((6 * N + 24) * (5 * wUnit RPP M)))) ∧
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
  let StepDef : ArithmeticSemisentence 3 :=
    “out k pV. ∃ r0 NV bS uRem uK s1 s2 c1 dN,
      !pi₁Def r0 pV ∧ !pi₂Def c1 pV ∧ !pi₁Def NV c1 ∧ !pi₂Def bS c1 ∧
      !subDef dN NV k ∧ !unaryWordDef.val uRem dN ∧ !unaryWordDef.val uK k ∧
      !(vecSetDef RPP rpT1).val s1 r0 uRem ∧ !(vecSetDef RPP rpI).val s2 s1 uK ∧
      !pairDef out s2 (k * bS)”
  have hStepDef : ∀ k out : V, StepDef.Evalb ![out, k, ⟪packRegs RPP regs, ⟪N, BStep⟫⟫] ↔
      out = ⟪packRegs RPP (regsK k), BK k⟫ := fun k out => by
    ptm_evalb_simp [StepDef, vecSetDef_eval, unpackRegs_packRegs, regsK, BK]
  have hR0 : regsK 0 = s0 := by
    funext j; by_cases h1 : j = rpI
    · rw [h1]; simp [regsK, s0, slotSet, hBlank.1]
    · simp [regsK, s0, slotSet, h1]
  have hInv : ∀ k : V, k ≤ N → AllWords (regsK k) ∧ 2 * totLen (regsK k) + 8 * N + 16 ≤ M := fun k hk => by
    refine ⟨allWords_slotSet (allWords_slotSet hW (unaryWord_word _)) (unaryWord_word _), ?_⟩
    have h1 := totLen_slotSet_le_add regs rpT1 (unaryWord (N - k))
    have h2 := totLen_slotSet_le_add (slotSet regs rpT1 (unaryWord (N - k))) rpI (unaryWord k)
    rw [lh_unaryWord] at h1 h2
    have hTk : totLen (regsK k) ≤ totLen regs + N := by
      calc totLen (regsK k) ≤ totLen regs + (N - k) + k := h2.trans (add_le_add_left h1 k)
        _ = totLen regs + ((N - k) + k) := by ac_rfl
        _ = totLen regs + N := by rw [sub_add_self_of_le hk]
    calc 2 * totLen (regsK k) + 8 * N + 16 ≤ 2 * (totLen regs + N) + 8 * N + 16 :=
          add_le_add_left (add_le_add_left (Arithmetic.mul_le_mul_left hTk) _) 16
      _ = 2 * totLen regs + 10 * N + 16 := by rw [mul_add, show (10 : V) = 2 + 8 by norm_num, add_mul]; ac_rfl
      _ ≤ 2 * totLen regs + 12 * N + 24 := add_le_add (add_le_add_right (Arithmetic.mul_le_mul_right (by norm_num)) _) (by norm_num)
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
      have hSub : N - k = (N - (k + 1)) + 1 := by
        have h1 : (N - k) + k = N := sub_add_self_of_le (le_of_lt hk)
        have h2 : ((N - (k + 1)) + 1) + k = N := by
          calc ((N - (k + 1)) + 1) + k = (N - (k + 1)) + (k + 1) := by ac_rfl
            _ = N := sub_add_self_of_le (lt_iff_succ_le.mp hk)
        exact (add_left_inj k).mp (h1.trans h2.symm)
      have hLe : totLen stPop ≤ totLen (regsK k) := totLen_slotSet_le_of_le (by
        simp only [regsK, slotSet, show rpT1 ≠ rpI by decide, ↓reduceIte, hSub, unaryWord_succ,
          lh_unaryWord, (unaryWord_word _).1.lh_seqCons]; exact le_self_add)
      exact (add_le_add_left (add_le_add_left (Arithmetic.mul_le_mul_left hLe) _) 16).trans hTkM
    have hTpopLe : totLen stPop ≤ M := by
      have h1 : totLen stPop ≤ 2 * totLen stPop := by rw [two_mul]; exact le_self_add
      exact h1.trans (le_self_add.trans (le_self_add.trans hTpopM))
    have hQU := wPPQueryOne_runV hO (Or.inl rfl) param stPop k u N M hWpop
      (by simp [stPop, regsK, slotSet]) (by simp [stPop, regsK, slotSet, hu])
      (by simp [stPop, regsK, slotSet, hBlank.2.1]) (by simp [stPop, regsK, slotSet, hBlank.2.2.2])
      (le_of_lt hk) hlu ((add_le_add (add_le_add_right (Arithmetic.mul_le_mul_right (by norm_num)) _) (by norm_num)).trans hTpopM)
    let sqU := slotSet stPop rpQ qu
    have hWqu : AllWords sqU := allWords_slotSet hWpop (concatWord_word _ _)
    have hLqu : lh qu ≤ 2 * N + 2 := by
      dsimp only [qu]; rw [concatWord_lh, length_of_word ((unaryWord_word k).append (by norm_num)),
        length_of_word (hu ▸ hW rpU), (unaryWord_word k).1.lh_seqCons, lh_unaryWord, hlu]
      calc k + 1 + (N + 1) ≤ N + 1 + (N + 1) := add_le_add_left (add_le_add_left (le_of_lt hk) 1) _
        _ = 2 * N + 2 := by rw [two_mul, show (2 : V) = 1 + 1 by norm_num]; ac_rfl
    have hTqu : totLen sqU ≤ M := by
      have h := (totLen_slotSet_le_add stPop rpQ qu).trans (add_le_add_right hLqu _)
      calc totLen sqU ≤ totLen stPop + (2 * N + 2) := h
        _ ≤ 2 * totLen stPop + 8 * N + 16 := by
            have hA : totLen stPop ≤ 2 * totLen stPop := by rw [two_mul]; exact le_self_add
            have hB : 2 * N + 2 ≤ 8 * N + 16 := add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num)
            exact (add_le_add hA hB).trans (le_of_eq (by ac_rfl))
        _ ≤ M := hTpopM
    have hClrU := (wClear_runV hO rpQ param sqU hWqu).weaken (b2 := (2 * N + 3) * wUnit RPP M) (by
      have hq : sqU rpQ = qu := by simp [sqU, slotSet]
      have hL3 : lh qu + 1 ≤ 2 * N + 3 := by
        calc lh qu + 1 ≤ (2 * N + 2) + 1 := add_le_add_left hLqu 1
          _ = 2 * N + 3 := by rw [add_assoc]; norm_num
      rw [hq]; refine mul_le_mul_v hL3 ?_
      dsimp only [wUnit]; exact add_le_add (add_le_add_left (Arithmetic.mul_le_mul_left hTqu) _) (by norm_num))
    have hClrUEq : slotSet sqU rpQ 0 = stPop := by
      funext j; by_cases hj : j = rpQ
      · rw [hj]; simp [stPop, regsK, slotSet, hBlank.2.1]
      · simp [sqU, slotSet, hj]
    rw [hClrUEq] at hClrU
    have hQV := wPPQueryOne_runV hO (Or.inr rfl) param stPop k v N M hWpop
      (by simp [stPop, regsK, slotSet]) (by simp [stPop, regsK, slotSet, hv])
      (by simp [stPop, regsK, slotSet, hBlank.2.1]) (by simp [stPop, regsK, slotSet, hBlank.2.2.2])
      (le_of_lt hk) hlv ((add_le_add (add_le_add_right (Arithmetic.mul_le_mul_right (by norm_num)) _) (by norm_num)).trans hTpopM)
    let sqV := slotSet stPop rpQ qv
    have hWqv : AllWords sqV := allWords_slotSet hWpop (concatWord_word _ _)
    have hLqv : lh qv ≤ 2 * N + 2 := by
      dsimp only [qv]; rw [concatWord_lh, length_of_word ((unaryWord_word k).append (by norm_num)),
        length_of_word (hv ▸ hW rpV), (unaryWord_word k).1.lh_seqCons, lh_unaryWord, hlv]
      calc k + 1 + (N + 1) ≤ N + 1 + (N + 1) := add_le_add_left (add_le_add_left (le_of_lt hk) 1) _
        _ = 2 * N + 2 := by rw [two_mul, show (2 : V) = 1 + 1 by norm_num]; ac_rfl
    have hTqv : totLen sqV ≤ M := by
      have h := (totLen_slotSet_le_add stPop rpQ qv).trans (add_le_add_right hLqv _)
      calc totLen sqV ≤ totLen stPop + (2 * N + 2) := h
        _ ≤ 2 * totLen stPop + 8 * N + 16 := by
            have hA : totLen stPop ≤ 2 * totLen stPop := by rw [two_mul]; exact le_self_add
            have hB : 2 * N + 2 ≤ 8 * N + 16 := add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num)
            exact (add_le_add hA hB).trans (le_of_eq (by ac_rfl))
        _ ≤ M := hTpopM
    have hClrV := (wClear_runV hO rpQ param sqV hWqv).weaken (b2 := (2 * N + 3) * wUnit RPP M) (by
      have hq : sqV rpQ = qv := by simp [sqV, slotSet]
      have hL3 : lh qv + 1 ≤ 2 * N + 3 := by
        calc lh qv + 1 ≤ (2 * N + 2) + 1 := add_le_add_left hLqv 1
          _ = 2 * N + 3 := by rw [add_assoc]; norm_num
      rw [hq]; refine mul_le_mul_v hL3 ?_
      dsimp only [wUnit]; exact add_le_add (add_le_add_left (Arithmetic.mul_le_mul_left hTqv) _) (by norm_num))
    have hClrVEq : slotSet sqV rpQ 0 = stPop := by
      funext j; by_cases hj : j = rpQ
      · rw [hj]; simp [stPop, regsK, slotSet, hBlank.2.1]
      · simp [sqV, slotSet, hj]
    rw [hClrVEq] at hClrV
    have hPushI : WRunV hO (.push rpI true) param stPop (regsK (k + 1)) 0 (wUnit RPP M) := by
      have hEq : slotSet stPop rpI (stPop rpI ⁀' (if true then 1 else 0)) = regsK (k + 1) := by
        funext j; by_cases h1 : j = rpI
        · rw [h1]; simp [stPop, regsK, slotSet, unaryWord_succ]
        · by_cases h2 : j = rpT1
          · rw [h2]; simp [stPop, regsK, slotSet, h1]
          · simp [stPop, regsK, slotSet, h1, h2]
      rw [← hEq]; exact (WRunV.push hO rpI true param stPop hWpop).weaken (pp_unit_bound hTpopLe)
    have hSumLe : (2 * N + 6) * (5 * wUnit RPP M) +
        (((9 * totLen sqU + 4 * (RPP : V) + 9) + ((2 * N + 3) * wUnit RPP M +
          ((2 * N + 6) * (5 * wUnit RPP M) + (((9 * totLen sqV + 4 * (RPP : V) + 9) + 1) + (2 * N + 3) * wUnit RPP M)))) +
        wUnit RPP M) ≤ (6 * N + 22) * (5 * wUnit RPP M) := by
      have h1U : 9 * totLen sqU + 4 * (RPP : V) + 9 ≤ wUnit RPP M := pp_query_bound hTqu
      have h1V : (9 * totLen sqV + 4 * (RPP : V) + 9) + 1 ≤ 2 * wUnit RPP M := by
        rw [two_mul]; exact add_le_add (pp_query_bound hTqv) (one_le_wUnit RPP M)
      calc _ ≤ (2 * N + 6) * (5 * wUnit RPP M) +
            ((wUnit RPP M + ((2 * N + 3) * wUnit RPP M +
              ((2 * N + 6) * (5 * wUnit RPP M) + (2 * wUnit RPP M + (2 * N + 3) * wUnit RPP M)))) + wUnit RPP M) :=
            add_le_add_right (add_le_add_left (add_le_add h1U (add_le_add_right (add_le_add_right (add_le_add_left h1V _) _) _)) _) _
        _ = (24 * N + 70) * wUnit RPP M := by
            rw [← mul_assoc (2 * N + 6) 5, add_mul (2 * N) 6, mul_comm (2 * N) 5, ← mul_assoc 5 2,
              show (5 : V) * 2 = 10 by norm_num, show (6 : V) * 5 = 30 by norm_num]
            have hA : (10 * N + 30) * wUnit RPP M + ((1 * wUnit RPP M + ((2 * N + 3) * wUnit RPP M +
                ((10 * N + 30) * wUnit RPP M + (2 * wUnit RPP M + (2 * N + 3) * wUnit RPP M)))) + 1 * wUnit RPP M) =
                (10 * N + 30 + (1 + (2 * N + 3 + (10 * N + 30 + (2 + (2 * N + 3))))) + 1) * wUnit RPP M := by
              simp only [add_mul, one_mul]; ac_rfl
            simpa only [one_mul] using hA.trans (by
              congr 1; calc 10 * N + 30 + (1 + (2 * N + 3 + (10 * N + 30 + (2 + (2 * N + 3))))) + 1
                  = (10 + 2 + 10 + 2) * N + (30 + 1 + 3 + 30 + 2 + 3 + 1) := by simp only [add_mul]; ac_rfl
                _ = 24 * N + 70 := by norm_num)
        _ ≤ (30 * N + 110) * wUnit RPP M :=
            Arithmetic.mul_le_mul_right (add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num))
        _ = (6 * N + 22) * (5 * wUnit RPP M) := by
            rw [← mul_assoc (6 * N + 22) 5, add_mul (6 * N) 22, mul_comm (6 * N) 5, ← mul_assoc 5 6]; norm_num
    constructor
    · intro hAgree
      by_cases hu1 : OVal param qu = 1
      · have hv1 : OVal param qv = 1 := hAgree.mp hu1
        have hQVBr : WRunV hO (.queryBranch rpQ .haltReject .nop) param sqV sqV 0 ((9 * totLen sqV + 4 * (RPP : V) + 9) + 1) :=
          WRunV.queryBranch hWqv (by simp only [sqV, slotSet, hv1, ↓reduceIte]; exact WRunV.nop hO param sqV)
        have hBranch : WRunV hO (.queryBranch rpQ
            (.seq (wClear rpQ) (.seq (wPPQueryOne rpV) (.seq (.queryBranch rpQ .nop .haltReject) (wClear rpQ))))
            (.seq (wClear rpQ) (.seq (wPPQueryOne rpV) (.seq (.queryBranch rpQ .haltReject .nop) (wClear rpQ)))))
            param sqU stPop 0 _ :=
          WRunV.queryBranch hWqu (by
            simp only [sqU, slotSet, hu1, ↓reduceIte]
            exact WRunV.seq_cont hClrU (WRunV.seq_cont hQV (WRunV.seq_cont hQVBr hClrV)))
        exact (WRunV.seq_cont hQU (WRunV.seq_cont hBranch hPushI)).weaken hSumLe
      · have hv0 : OVal param qv ≠ 1 := fun h => hu1 (hAgree.mpr h)
        have hQVBr : WRunV hO (.queryBranch rpQ .nop .haltReject) param sqV sqV 0 ((9 * totLen sqV + 4 * (RPP : V) + 9) + 1) :=
          WRunV.queryBranch hWqv (by simp only [sqV, slotSet, hv0, ↓reduceIte]; exact WRunV.nop hO param sqV)
        have hBranch : WRunV hO (.queryBranch rpQ
            (.seq (wClear rpQ) (.seq (wPPQueryOne rpV) (.seq (.queryBranch rpQ .nop .haltReject) (wClear rpQ))))
            (.seq (wClear rpQ) (.seq (wPPQueryOne rpV) (.seq (.queryBranch rpQ .haltReject .nop) (wClear rpQ)))))
            param sqU stPop 0 _ :=
          WRunV.queryBranch hWqu (by
            simp only [sqU, slotSet, hu1, ↓reduceIte]
            exact WRunV.seq_cont hClrU (WRunV.seq_cont hQV (WRunV.seq_cont hQVBr hClrV)))
        exact (WRunV.seq_cont hQU (WRunV.seq_cont hBranch hPushI)).weaken hSumLe
    · intro hDis
      by_cases hu1 : OVal param qu = 1
      · have hv0 : OVal param qv ≠ 1 := fun hv1 => hDis ⟨fun _ => hv1, fun _ => hu1⟩
        have hQVBr : WRunV hO (.queryBranch rpQ .haltReject .nop) param sqV sqV 2 ((9 * totLen sqV + 4 * (RPP : V) + 9) + 1) :=
          WRunV.queryBranch hWqv (by simp only [sqV, slotSet, hv0, ↓reduceIte]; exact WRunV.haltReject hO param sqV)
        have hBranch : WRunV hO (.queryBranch rpQ
            (.seq (wClear rpQ) (.seq (wPPQueryOne rpV) (.seq (.queryBranch rpQ .nop .haltReject) (wClear rpQ))))
            (.seq (wClear rpQ) (.seq (wPPQueryOne rpV) (.seq (.queryBranch rpQ .haltReject .nop) (wClear rpQ)))))
            param sqU sqV 2 _ :=
          WRunV.queryBranch hWqu (by
            simp only [sqU, slotSet, hu1, ↓reduceIte]
            exact WRunV.seq_cont hClrU (WRunV.seq_cont hQV (WRunV.seq_halt (by decide) hQVBr)))
        refine ⟨sqV, (WRunV.seq_cont hQU (WRunV.seq_halt (by decide) hBranch)).weaken ?_⟩
        refine le_trans ?_ hSumLe
        exact add_le_add_right (le_trans (add_le_add_right (add_le_add_right (add_le_add_right le_self_add _) _) _) le_self_add) _
      · have hv1 : OVal param qv = 1 := by
          by_contra hv0; exact hDis ⟨fun h => absurd h hu1, fun h => absurd h hv0⟩
        have hQVBr : WRunV hO (.queryBranch rpQ .nop .haltReject) param sqV sqV 2 ((9 * totLen sqV + 4 * (RPP : V) + 9) + 1) :=
          WRunV.queryBranch hWqv (by simp only [sqV, slotSet, hv1, ↓reduceIte]; exact WRunV.haltReject hO param sqV)
        have hBranch : WRunV hO (.queryBranch rpQ
            (.seq (wClear rpQ) (.seq (wPPQueryOne rpV) (.seq (.queryBranch rpQ .nop .haltReject) (wClear rpQ))))
            (.seq (wClear rpQ) (.seq (wPPQueryOne rpV) (.seq (.queryBranch rpQ .haltReject .nop) (wClear rpQ)))))
            param sqU sqV 2 _ :=
          WRunV.queryBranch hWqu (by
            simp only [sqU, slotSet, hu1, ↓reduceIte]
            exact WRunV.seq_cont hClrU (WRunV.seq_cont hQV (WRunV.seq_halt (by decide) hQVBr)))
        refine ⟨sqV, (WRunV.seq_cont hQU (WRunV.seq_halt (by decide) hBranch)).weaken ?_⟩
        refine le_trans ?_ hSumLe
        exact add_le_add_right (le_trans (add_le_add_right (add_le_add_right (add_le_add_right le_self_add _) _) _) le_self_add) _
  have hIterStep : ∀ k : V, k < N →
      (OVal param (concatWord (unaryWord k ⁀' 0) u) = 1 ↔ OVal param (concatWord (unaryWord k ⁀' 0) v) = 1) →
      ∃ w' b dB : V, AllWords (regsK k) ∧ Word w' ∧ (b = 0 ∨ b = 1) ∧ regsK k rpT1 = w' ⁀' b ∧
        BK k + ((10 * totLen (regsK k) + 10 * (RPP : V) + 6) + dB) ≤ BK (k + 1) ∧
        WRunV hO (if b = 0 then .nop else _) param (slotSet (regsK k) rpT1 w') (regsK (k + 1)) 0 dB := fun k hk hAg => by
    obtain ⟨hWk, hTkM⟩ := hInv k (le_of_lt hk)
    have hSub : N - k = (N - (k + 1)) + 1 := by
      have h1 : (N - k) + k = N := sub_add_self_of_le (le_of_lt hk)
      have h2 : ((N - (k + 1)) + 1) + k = N := by
        calc ((N - (k + 1)) + 1) + k = (N - (k + 1)) + (k + 1) := by ac_rfl
          _ = N := sub_add_self_of_le (lt_iff_succ_le.mp hk)
      exact (add_left_inj k).mp (h1.trans h2.symm)
    have hTkLe : totLen (regsK k) ≤ M := by
      have h1 : totLen (regsK k) ≤ 2 * totLen (regsK k) := by rw [two_mul]; exact le_self_add
      exact h1.trans (le_self_add.trans (le_self_add.trans hTkM))
    refine ⟨unaryWord (N - (k + 1)), 1, (6 * N + 22) * (5 * wUnit RPP M), hWk, unaryWord_word _, Or.inr rfl,
      by simp only [regsK, slotSet, show rpT1 ≠ rpI by decide, ↓reduceIte, hSub, unaryWord_succ], ?_,
      by simpa [Arithmetic.one_ne_zero] using (hBodyStep k hk).1 hAg⟩
    dsimp only [BK, BStep]; rw [add_mul k 1, one_mul]; refine add_le_add_right ?_ _
    have hWLe10 : wUnit RPP M ≤ 2 * (5 * wUnit RPP M) := by
      calc wUnit RPP M = 1 * wUnit RPP M := (one_mul _).symm
        _ ≤ 10 * wUnit RPP M := Arithmetic.mul_le_mul_right (by norm_num)
        _ = 2 * (5 * wUnit RPP M) := by rw [← mul_assoc]; norm_num
    calc (10 * totLen (regsK k) + 10 * (RPP : V) + 6) + (6 * N + 22) * (5 * wUnit RPP M)
        ≤ 2 * (5 * wUnit RPP M) + (6 * N + 22) * (5 * wUnit RPP M) :=
          add_le_add_left ((pp_unit_bound hTkLe).trans hWLe10) _
      _ = (6 * N + 24) * (5 * wUnit RPP M) := by rw [← add_mul]; congr 1; rw [show (24 : V) = 22 + 2 by norm_num]; ac_rfl
  have hCopyLe : (N + 2) * (5 * wUnit RPP M) ≤ BStep :=
    Arithmetic.mul_le_mul_right (add_le_add (by rw [show (6 : V) = 1 + 5 by norm_num, add_mul, one_mul]; exact le_self_add) (by norm_num))
  constructor
  · intro hAll
    obtain ⟨hWN, hTNM⟩ := hInv N (le_refl N)
    have hTNLe : totLen (regsK N) ≤ M := by
      have h1 : totLen (regsK N) ≤ 2 * totLen (regsK N) := by rw [two_mul]; exact le_self_add
      exact h1.trans (le_self_add.trans (le_self_add.trans hTNM))
    have hEnd := (WRunV.whilePop_empty hO rpT1 .nop
      (.seq (wPPQueryOne rpU)
        (.seq (.queryBranch rpQ
          (.seq (wClear rpQ) (.seq (wPPQueryOne rpV) (.seq (.queryBranch rpQ .nop .haltReject) (wClear rpQ))))
          (.seq (wClear rpQ) (.seq (wPPQueryOne rpV) (.seq (.queryBranch rpQ .haltReject .nop) (wClear rpQ)))))
          (.push rpI true)))
      param (regsK N) hWN
      (by simp [regsK, slotSet, Arithmetic.sub_self])).weaken (b2 := BStep)
      ((pp_unit_bound hTNLe).trans (by
        dsimp only [BStep]
        have h1 : (1 : V) ≤ (6 * N + 24) * 5 := le_trans (by norm_num) (Arithmetic.mul_le_mul_right le_add_self)
        calc wUnit RPP M = 1 * wUnit RPP M := (one_mul _).symm
          _ ≤ ((6 * N + 24) * 5) * wUnit RPP M := Arithmetic.mul_le_mul_right h1
          _ = (6 * N + 24) * (5 * wUnit RPP M) := mul_assoc _ _ _))
    have hLoop := WRunV.whilePop_ind StepDef ⟪packRegs RPP regs, ⟪N, BStep⟫⟫ regsK BK hStepDef
      (fun k hk => hIterStep k hk (hAll k hk)) hEnd
    rw [hR0] at hLoop
    refine ⟨regsK N, hWN, (WRunV.seq_cont hCopyN hLoop).weaken ?_⟩
    dsimp only [BK]
    calc (N + 2) * (5 * wUnit RPP M) + (N * BStep + BStep) ≤ BStep + (N * BStep + BStep) := add_le_add_left hCopyLe _
      _ = (N + 2) * BStep := by rw [add_mul, show (2 : V) = 1 + 1 by norm_num, add_mul, one_mul]; ac_rfl
  · rintro ⟨i0, hi0Lt, hDis0⟩
    let φDis : ArithmeticSemisentence 2 :=
      “i p. ∃ NV uV vV paramV ui ui0 qu qv ou ov c1 c2,
        !pi₁Def NV p ∧ !pi₂Def c1 p ∧ !pi₁Def uV c1 ∧ !pi₂Def c2 c1 ∧ !pi₁Def vV c2 ∧ !pi₂Def paramV c2 ∧
        i < NV ∧ !unaryWordDef.val ui i ∧ !seqConsDef ui0 ui 0 ∧
        !concatWordDef.val qu ui0 uV ∧ !concatWordDef.val qv ui0 vV ∧
        !OValDef.val ou paramV qu ∧ !OValDef.val ov paramV qv ∧ ¬(ou = 1 ↔ ov = 1)”
    obtain ⟨iMin, _, ⟨hiMinLt, hDisMin⟩, hMin⟩ :=
      ptm_least_le φDis ⟪N, ⟪u, ⟪v, param⟫⟫⟫
        (fun i => i < N ∧ ¬(OVal param (concatWord (unaryWord i ⁀' 0) u) = 1 ↔ OVal param (concatWord (unaryWord i ⁀' 0) v) = 1))
        (fun i => by ptm_evalb_simp [φDis, hO.iff]) ⟨hi0Lt, hDis0⟩
    obtain ⟨hWi, hTiM⟩ := hInv iMin (le_of_lt hiMinLt)
    have hTiLe : totLen (regsK iMin) ≤ M := by
      have h1 : totLen (regsK iMin) ≤ 2 * totLen (regsK iMin) := by rw [two_mul]; exact le_self_add
      exact h1.trans (le_self_add.trans (le_self_add.trans hTiM))
    have hSub : N - iMin = (N - (iMin + 1)) + 1 := by
      have h1 : (N - iMin) + iMin = N := sub_add_self_of_le (le_of_lt hiMinLt)
      have h2 : ((N - (iMin + 1)) + 1) + iMin = N := by
        calc ((N - (iMin + 1)) + 1) + iMin = (N - (iMin + 1)) + (iMin + 1) := by ac_rfl
          _ = N := sub_add_self_of_le (lt_iff_succ_le.mp hiMinLt)
      exact (add_left_inj iMin).mp (h1.trans h2.symm)
    obtain ⟨regsEnd, hRejBody⟩ := (hBodyStep iMin hiMinLt).2 hDisMin
    have hWLe10 : wUnit RPP M ≤ 2 * (5 * wUnit RPP M) := by
      calc wUnit RPP M = 1 * wUnit RPP M := (one_mul _).symm
        _ ≤ 10 * wUnit RPP M := Arithmetic.mul_le_mul_right (by norm_num)
        _ = 2 * (5 * wUnit RPP M) := by rw [← mul_assoc]; norm_num
    have hEnd := (wRunV_whilePop_step_halt (r := rpT1) (on0 := .nop) (exIdx := 2)
      (w' := unaryWord (N - (iMin + 1))) (b := 1) (by decide) hWi (unaryWord_word _) (Or.inr rfl)
      (by simp only [regsK, slotSet, show rpT1 ≠ rpI by decide, ↓reduceIte, hSub, unaryWord_succ])
      (by simpa [Arithmetic.one_ne_zero] using hRejBody)).weaken (b2 := BStep) (by
        dsimp only [BStep]
        calc (10 * totLen (regsK iMin) + 10 * (RPP : V) + 6) + (6 * N + 22) * (5 * wUnit RPP M)
            ≤ 2 * (5 * wUnit RPP M) + (6 * N + 22) * (5 * wUnit RPP M) :=
              add_le_add_left ((pp_unit_bound hTiLe).trans hWLe10) _
          _ = (6 * N + 24) * (5 * wUnit RPP M) := by rw [← add_mul]; congr 1; rw [show (24 : V) = 22 + 2 by norm_num]; ac_rfl)
    have hLoop := WRunV.whilePop_ind StepDef ⟪packRegs RPP regs, ⟪N, BStep⟫⟫ regsK BK hStepDef
      (fun k hk => hIterStep k (lt_trans hk hiMinLt) (by
        by_contra hDis; exact hMin k hk ⟨lt_trans hk hiMinLt, hDis⟩)) hEnd
    rw [hR0] at hLoop
    refine ⟨regsEnd, (WRunV.seq_cont hCopyN hLoop).weaken ?_⟩
    dsimp only [BK]
    calc (N + 2) * (5 * wUnit RPP M) + (iMin * BStep + BStep)
        ≤ BStep + (N * BStep + BStep) := add_le_add hCopyLe (add_le_add_left (Arithmetic.mul_le_mul_right (le_of_lt hiMinLt)) _)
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
  rw [sliceWord_znth _ _ _ _ hi, ← length_of_word ha, concatWord_znth_right a b (by rwa [length_of_word hb]), norm_of_word hb]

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

private theorem word_eq_pairWordHFS_of_slices {z N xW yW : V}
    (hz : Word z) (hx : Word xW) (hy : Word yW)
    (hNLt : N < lh z) (hAll1 : ∀ i < N, znth z i = 1) (hZ0 : znth z N = 0)
    (hlx : lh xW = N)
    (hRem : sliceWord z (N + 1) (lh z - (N + 1)) = concatWord xW yW) :
    z = pairWordHFS xW yW := by
  ptm_fast_pa V
  have htw : testWord (wlen xW) 0 = unaryWord N ⁀' 0 := by
    simp only [testWord, unaryWord, length_of_word hx, hlx, repeat_succ, repeat_zero]
  have htwW : Word (testWord (wlen xW) 0) := htw ▸ (unaryWord_word N).append (by norm_num)
  have hLtw : lh (testWord (wlen xW) 0) = N + 1 := by
    rw [htw, (unaryWord_word N).1.lh_seqCons, lh_unaryWord]
  have hLrem : lh (sliceWord z (N + 1) (lh z - (N + 1))) = lh xW + lh yW := by
    rw [hRem, concatWord_lh, length_of_word hx, length_of_word hy]
  have hLz : lh z = (N + 1) + (lh xW + lh yW) := by
    have h1 : (N + 1) + (lh z - (N + 1)) = lh z := by
      rw [add_comm]; exact sub_add_self_of_le (lt_iff_succ_le.mp hNLt)
    rw [← h1, ← sliceWord_lh z (N + 1) (lh z - (N + 1)), hLrem]
  have hLpair : lh (pairWordHFS xW yW) = (N + 1) + (lh xW + lh yW) := by
    rw [pairWordHFS, concatWord_lh, length_of_word (concatWord_word (testWord (wlen xW) 0) xW),
      length_of_word hy, concatWord_lh, length_of_word htwW, hLtw, length_of_word hx, add_assoc]
  apply word_ext hz (pairWordHFS_word xW yW) (hLz.trans hLpair.symm)
  intro i hi
  by_cases h1 : i < N + 1
  · have hlt1 : i < wlen (concatWord (testWord (wlen xW) 0) xW) := by
      rw [length_of_word (concatWord_word (testWord (wlen xW) 0) xW), concatWord_lh,
        length_of_word htwW, hLtw, length_of_word hx]
      exact lt_of_lt_of_le h1 le_self_add
    have hlt2 : i < wlen (testWord (wlen xW) 0) := by rwa [length_of_word htwW, hLtw]
    rw [pairWordHFS, concatWord_znth_left _ yW hlt1,
      norm_of_word (concatWord_word (testWord (wlen xW) 0) xW),
      concatWord_znth_left _ xW hlt2, norm_of_word htwW, htw]
    rcases lt_or_eq_of_le (lt_iff_succ_le.mp h1) with hlt | heq
    · have hiN : i < N := (add_lt_add_iff_right 1).mp (by simpa using hlt)
      rw [znth_append_old (unaryWord_word N).1 (by rwa [lh_unaryWord]), znth_unaryWord N i hiN, hAll1 i hiN]
    · have hiN : i = N := (add_left_inj 1).mp heq
      rw [hiN, hZ0]; symm
      simpa [lh_unaryWord] using znth_append_last (a := (0 : V)) (unaryWord_word N).1
  · obtain ⟨k, hk⟩ := le_iff_exists_add.mp (le_of_not_gt h1)
    have hkLt : k < lh xW + lh yW := by
      rw [hk, hLz] at hi; exact (add_lt_add_iff_left (N + 1)).mp hi
    have hkSub : k < lh z - (N + 1) := by
      rw [← sliceWord_lh z (N + 1) (lh z - (N + 1)), hLrem]; exact hkLt
    have hZeq : znth z ((N + 1) + k) = znth (concatWord xW yW) k := by
      rw [← hRem, sliceWord_znth z (N + 1) (lh z - (N + 1)) k hkSub]
    rw [hk, hZeq, pairWordHFS]
    by_cases hkX : k < lh xW
    · have hlt1 : (N + 1) + k < wlen (concatWord (testWord (wlen xW) 0) xW) := by
        rw [length_of_word (concatWord_word (testWord (wlen xW) 0) xW), concatWord_lh,
          length_of_word htwW, hLtw, length_of_word hx]
        exact add_lt_add_right hkX (N + 1)
      have hWtw : N + 1 = wlen (testWord (wlen xW) 0) := by rw [length_of_word htwW, hLtw]
      rw [concatWord_znth_left xW yW (by rwa [length_of_word hx]), norm_of_word hx,
        concatWord_znth_left _ yW hlt1,
        norm_of_word (concatWord_word (testWord (wlen xW) 0) xW),
        hWtw, concatWord_znth_right (testWord (wlen xW) 0) xW (by rwa [length_of_word hx]),
        norm_of_word hx]
    · obtain ⟨r, hr⟩ := le_iff_exists_add.mp (le_of_not_gt hkX)
      have hrLt : r < lh yW := by
        rw [hr] at hkLt; exact (add_lt_add_iff_left (lh xW)).mp hkLt
      have hWx : lh xW = wlen xW := (length_of_word hx).symm
      have hWtx : (N + 1) + lh xW = wlen (concatWord (testWord (wlen xW) 0) xW) := by
        rw [length_of_word (concatWord_word (testWord (wlen xW) 0) xW), concatWord_lh,
          length_of_word htwW, hLtw, length_of_word hx]
      have hStep1 : znth (concatWord xW yW) (lh xW + r) = znth yW r := by
        rw [hWx, concatWord_znth_right xW yW (by rwa [length_of_word hy]), norm_of_word hy]
      have hStep2 : znth (concatWord (concatWord (testWord (wlen xW) 0) xW) yW) ((N + 1) + (lh xW + r)) =
          znth yW r := by
        rw [← add_assoc, hWtx,
          concatWord_znth_right (concatWord (testWord (wlen xW) 0) xW) yW (by rwa [length_of_word hy]),
          norm_of_word hy]
      rw [hr, hStep1, hStep2]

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
  have hU_le : wUnit RPP M ≤ 400 * L + 910 := by
    dsimp only [wUnit, M, RPP]; simp only [Nat.cast_ofNat]
    rw [mul_add, ← mul_assoc 10 40, show (10 : V) * 40 = 400 by norm_num,
      show (10 : V) * 80 = 800 by norm_num, show (10 : V) * 10 = 100 by norm_num]
    rw [add_assoc (400 * L) 800 100, add_assoc (400 * L) _ 10]; norm_num
  have hL2 : (1 : V) ≤ L + 2 := le_trans (by norm_num) le_add_self
  have hPow3 : power (L + 2) (kVTMPPP : V) = (L + 2) * (L + 2) * (L + 2) := by
    dsimp only [kVTMPPP]
    rw [show ((3 : Nat) : V) = (1 + 1) + 1 by norm_num, power_add, power_add, power_one]
  have hU : wUnit RPP M ≤ 500 * (L + 2) := by
    calc wUnit RPP M ≤ 400 * L + 910 := hU_le
      _ ≤ 500 * L + 1000 := add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num)
      _ = 500 * (L + 2) := by rw [mul_add]; norm_num
  have hQuad : ∀ a b : V, a ≤ 100 → b ≤ 200 → (a * L + b) * wUnit RPP M ≤ 100 * (L + 2) * wUnit RPP M := fun a b ha hb => by
    refine Arithmetic.mul_le_mul_right ?_
    calc a * L + b ≤ 100 * L + 200 := add_le_add (Arithmetic.mul_le_mul_right ha) hb
      _ = 100 * (L + 2) := by rw [mul_add]; norm_num
  have hStepAll : (2 * L + 2 * (RPP : V) + 5) +
      ((L + 1) * (2 * wUnit RPP M) + ((L + 3) * (4 * wUnit RPP M) +
      ((L + 2) * (5 * wUnit RPP M) + ((L + 2) * (3 * wUnit RPP M) +
      ((L + 2) * (5 * wUnit RPP M) + (wUnit RPP M + ((L + 2) * (3 * wUnit RPP M) +
      ((L + 2) * (5 * wUnit RPP M) + (wUnit RPP M + ((L + 2) * (3 * wUnit RPP M) +
      (2 * wUnit RPP M + ((4 * (L + 1) + 16) * (6 * wUnit RPP M) +
      ((L + 2) * ((6 * L + 24) * (5 * wUnit RPP M)) + 1))))))))))))) + 1 ≤
      (160 * (L + 2) * (L + 2)) * wUnit RPP M := by
    have hPre1 : (2 * L + 2 * (RPP : V) + 5) + 1 + 1 ≤ 15 * (L + 2) * wUnit RPP M := by
      dsimp only [RPP]; simp only [Nat.cast_ofNat]
      calc (2 * L + 2 * 10 + 5) + 1 + 1 = 2 * L + (2 * 10 + 5 + 1 + 1) := by ac_rfl
        _ = 2 * L + 27 := by norm_num
        _ ≤ 15 * L + 30 := add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num)
        _ = 15 * (L + 2) * 1 := by rw [mul_one, mul_add]; norm_num
        _ ≤ 15 * (L + 2) * wUnit RPP M := Arithmetic.mul_le_mul_left (one_le_wUnit RPP M)
    have hPre2 : (L + 1) * (2 * wUnit RPP M) + ((L + 3) * (4 * wUnit RPP M) +
        ((L + 2) * (5 * wUnit RPP M) + ((L + 2) * (3 * wUnit RPP M) +
        ((L + 2) * (5 * wUnit RPP M) + (wUnit RPP M + ((L + 2) * (3 * wUnit RPP M) +
        ((L + 2) * (5 * wUnit RPP M) + (wUnit RPP M + ((L + 2) * (3 * wUnit RPP M) +
        (2 * wUnit RPP M + (4 * (L + 1) + 16) * (6 * wUnit RPP M))))))))))) ≤
        100 * (L + 2) * wUnit RPP M := by
      have hEq : (L + 1) * (2 * wUnit RPP M) + ((L + 3) * (4 * wUnit RPP M) +
          ((L + 2) * (5 * wUnit RPP M) + ((L + 2) * (3 * wUnit RPP M) +
          ((L + 2) * (5 * wUnit RPP M) + (wUnit RPP M + ((L + 2) * (3 * wUnit RPP M) +
          ((L + 2) * (5 * wUnit RPP M) + (wUnit RPP M + ((L + 2) * (3 * wUnit RPP M) +
          (2 * wUnit RPP M + (4 * (L + 1) + 16) * (6 * wUnit RPP M))))))))))) =
          (54 * L + 186) * wUnit RPP M := by
        rw [show wUnit RPP M = 1 * wUnit RPP M from (one_mul _).symm]
        simp only [← mul_assoc, ← add_mul]; congr 1
        simp only [add_mul, mul_add, one_mul, mul_one]
        have hc : ∀ a b : V, a * b = b * a := mul_comm
        calc L * 2 + 2 + (L * 4 + 3 * 4 + (L * 5 + 2 * 5 + (L * 3 + 2 * 3 +
              (L * 5 + 2 * 5 + (1 + (L * 3 + 2 * 3 + (L * 5 + 2 * 5 +
              (1 + (L * 3 + 2 * 3 + (2 + (4 * L * 6 + 4 * 6 + 16 * 6)))))))))))
            = (2 + 4 + 5 + 3 + 5 + 3 + 5 + 3 + 4 * 6) * L +
              (2 + 3 * 4 + 2 * 5 + 2 * 3 + 2 * 5 + 1 + 2 * 3 + 2 * 5 + 1 + 2 * 3 + 2 + 4 * 6 + 16 * 6) := by
              have h46 : 4 * L * 6 = 4 * 6 * L := by ac_rfl
              rw [h46, hc L 2, hc L 4, hc L 5, hc L 3]
              simp only [add_mul]; ac_rfl
          _ = 54 * L + 186 := by norm_num
      rw [hEq]; exact hQuad 54 186 (by norm_num) (by norm_num)
    have hLoop3 : (L + 2) * ((6 * L + 24) * (5 * wUnit RPP M)) ≤ 60 * (L + 2) * (L + 2) * wUnit RPP M := by
      rw [← mul_assoc, ← mul_assoc]
      refine Arithmetic.mul_le_mul_right ?_
      have h6 : (6 * L + 24) * 5 ≤ 60 * (L + 2) := by
        calc (6 * L + 24) * 5 = 30 * L + 120 := by
              rw [add_mul, mul_comm (6 * L) 5, ← mul_assoc]; norm_num
          _ ≤ 60 * L + 120 := add_le_add_left (Arithmetic.mul_le_mul_right (by norm_num)) 120
          _ = 60 * (L + 2) := by rw [mul_add]; norm_num
      calc (L + 2) * (6 * L + 24) * 5 = (L + 2) * ((6 * L + 24) * 5) := mul_assoc _ _ _
        _ ≤ (L + 2) * (60 * (L + 2)) := Arithmetic.mul_le_mul_left h6
        _ = 60 * (L + 2) * (L + 2) := by ac_rfl
    have hLin : 15 * (L + 2) * wUnit RPP M + 100 * (L + 2) * wUnit RPP M ≤ 100 * (L + 2) * (L + 2) * wUnit RPP M := by
      have h1 : 15 * (L + 2) + 100 * (L + 2) = 115 * (L + 2) := by rw [← add_mul]; norm_num
      rw [← add_mul, h1]
      refine Arithmetic.mul_le_mul_right ?_
      calc 115 * (L + 2) ≤ 200 * (L + 2) := Arithmetic.mul_le_mul_right (by norm_num)
        _ = 100 * 2 * (L + 2) := by norm_num
        _ ≤ 100 * (L + 2) * (L + 2) := Arithmetic.mul_le_mul_right (Arithmetic.mul_le_mul_left le_add_self)
    calc _ = ((2 * L + 2 * (RPP : V) + 5) + 1 + 1) +
          (((L + 1) * (2 * wUnit RPP M) + ((L + 3) * (4 * wUnit RPP M) +
          ((L + 2) * (5 * wUnit RPP M) + ((L + 2) * (3 * wUnit RPP M) +
          ((L + 2) * (5 * wUnit RPP M) + (wUnit RPP M + ((L + 2) * (3 * wUnit RPP M) +
          ((L + 2) * (5 * wUnit RPP M) + (wUnit RPP M + ((L + 2) * (3 * wUnit RPP M) +
          (2 * wUnit RPP M + (4 * (L + 1) + 16) * (6 * wUnit RPP M)))))))))))) +
          (L + 2) * ((6 * L + 24) * (5 * wUnit RPP M))) := by ac_rfl
      _ ≤ 15 * (L + 2) * wUnit RPP M + (100 * (L + 2) * wUnit RPP M + 60 * (L + 2) * (L + 2) * wUnit RPP M) :=
          add_le_add hPre1 (add_le_add hPre2 hLoop3)
      _ = (15 * (L + 2) * wUnit RPP M + 100 * (L + 2) * wUnit RPP M) + 60 * (L + 2) * (L + 2) * wUnit RPP M := by ac_rfl
      _ ≤ 100 * (L + 2) * (L + 2) * wUnit RPP M + 60 * (L + 2) * (L + 2) * wUnit RPP M := add_le_add_left hLin _
      _ = 160 * (L + 2) * (L + 2) * wUnit RPP M := by
          rw [← add_mul, ← add_mul, ← add_mul]; norm_num
  calc _ ≤ 160 * (L + 2) * (L + 2) * wUnit RPP M := hStepAll
    _ ≤ 160 * (L + 2) * (L + 2) * (500 * (L + 2)) := Arithmetic.mul_le_mul_left hU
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
  let BFull : V :=
    (L + 1) * (2 * wUnit RPP M) + ((L + 3) * (4 * wUnit RPP M) +
    ((L + 2) * (5 * wUnit RPP M) + ((L + 2) * (3 * wUnit RPP M) +
    ((L + 2) * (5 * wUnit RPP M) + (wUnit RPP M + ((L + 2) * (3 * wUnit RPP M) +
    ((L + 2) * (5 * wUnit RPP M) + (wUnit RPP M + ((L + 2) * (3 * wUnit RPP M) +
    (2 * wUnit RPP M + ((4 * (L + 1) + 16) * (6 * wUnit RPP M) +
    ((L + 2) * ((6 * L + 24) * (5 * wUnit RPP M)) + 1))))))))))))
  have hBudgetLe : (2 * L + 2 * (RPP : V) + 5) + BFull + 1 ≤ T := vCodeTMPPP_budget_le L
  let regsInit := initRegs RPP z
  have hWInit : AllWords regsInit := allWords_initRegs hz
  have hTInit : totLen regsInit ≤ L := by
    have hS : ∀ m i : Nat, i + m = RPP → slotSum RPP regsInit i m = if i = 0 ∧ 0 < m then L else 0 := by
      intro m; induction m with
      | zero => intro i _; simp [slotSum]
      | succ m ih =>
        intro i hm; have hi : i < RPP := by omega
        simp only [slotSum, hi, ↓reduceDIte, ih (i + 1) (by omega)]
        by_cases h0 : i = 0
        · subst h0; simp [regsInit, initRegs, L]
        · simp [regsInit, initRegs, h0]
    exact le_of_eq (by simpa [totLen] using hS RPP 0 (by omega))
  have hRevMove := (wRevMove_runV hO (src := rpIn) (dst := rpRev) (by decide) param regsInit hWInit).weaken
    (b2 := (L + 1) * (2 * wUnit RPP M)) (by
      have h0 : regsInit rpIn = z := by simp [regsInit, initRegs]
      have h40 : L ≤ 40 * L := by rw [show (40 : V) = 1 + 39 by norm_num, add_mul, one_mul]; exact le_self_add
      rw [h0]
      exact Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left (wUnit_mono
        (hTInit.trans (h40.trans le_self_add)))))
  let s1 := slotSet (slotSet regsInit rpIn 0) rpRev (revWord z)
  have hS1Eq : slotSet (slotSet regsInit rpIn 0) rpRev (concatWord (regsInit rpRev) (revWord (regsInit rpIn))) = s1 := by
    have h0 : regsInit rpIn = z := by simp [regsInit, initRegs]
    have h1 : regsInit rpRev = 0 := by simp [regsInit, initRegs]
    rw [h0, h1, concatWord_zero_left (revWord_word hz)]
  rw [hS1Eq] at hRevMove
  have hMParse : 2 * lh z + 4 ≤ M :=
    add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num)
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
  -- Helper: characterize valid pairWordHFS x y inputs directly via prefix structure of z
  have hNoValidOfRej : evalOracle OVal hO param (vCodeTMPPP : V) z T = 1 →
      evalOracle OVal hO param (vCodeTMPPP : V) z T ≠ 0 ∧
      evalOracle OVal hO param (vCodeTMPPP : V) z T ≠ 2 := fun h1 => by rw [h1]; exact ⟨by norm_num, by norm_num⟩
  -- Branch 1: does z contain a 0 bit?
  by_cases hHas0 : ∃ k < L, znth z k = 0
  · obtain ⟨k0, hk0Lt, hz0⟩ := hHas0
    let φZ : ArithmeticSemisentence 2 := “k zV. ∃ lz b, !lhDef lz zV ∧ k < lz ∧ !znthDef b zV k ∧ b = 0”
    obtain ⟨N, _, ⟨hNLt, hZN0⟩, hNMin⟩ :=
      ptm_least_le φZ z (fun k => k < L ∧ znth z k = 0) (fun k => by ptm_evalb_simp [φZ, L]) ⟨hk0Lt, hz0⟩
    have hAll1 : ∀ i < N, znth z i = 1 := fun i hi => by
      have hiL : i < L := lt_trans hi hNLt
      have hbi : znth z i < 2 := hz.2 i hiL
      have hne0 : znth z i ≠ 0 := fun h0 => hNMin i hi ⟨hiL, h0⟩
      rcases zero_or_succ (znth z i) with h0 | ⟨j, hj⟩
      · exact absurd h0 hne0
      · rcases zero_or_succ j with rfl | ⟨j', rfl⟩
        · simpa using hj
        · exfalso; rw [hj] at hbi
          exact not_le_of_gt hbi (by rw [show (2 : V) = 0 + 1 + 1 by norm_num]; exact add_le_add_left (add_le_add_left (Arithmetic.zero_le j') 1) 1)
    have hParse := (wPPParseN_runV hO param z M hz hMParse).2 N hNLt hAll1 hZN0
    let rem1 := sliceWord z (N + 1) (L - (N + 1))
    have hRem1W : Word rem1 := sliceWord_word hz (le_of_eq (by rw [add_comm, sub_add_self_of_le (lt_iff_succ_le.mp hNLt)]))
    let s2 := slotSet (slotSet s1 rpRev (revWord rem1)) rpN (unaryWord N)
    have hWs2 : AllWords s2 := by
      refine allWords_slotSet (allWords_slotSet ?_ (revWord_word hRem1W)) (unaryWord_word _)
      exact allWords_slotSet (allWords_slotSet hWInit word_zero) (revWord_word hz)
    have hTs2 : totLen s2 ≤ 2 * L := by
      have h1 : totLen s1 ≤ L := by
        have hA : totLen (slotSet regsInit rpIn 0) = 0 := by
          have hS : ∀ m i : Nat, i + m = RPP → slotSum RPP (slotSet regsInit rpIn 0) i m = 0 := by
            intro m; induction m with
            | zero => intro i _; simp [slotSum]
            | succ m ih =>
              intro i hm; have hi : i < RPP := by omega
              simp only [slotSum, hi, ↓reduceDIte, ih (i + 1) (by omega)]
              by_cases h0 : i = 0
              · subst h0; simp [slotSet, rpIn]
              · simp [slotSet, rpIn, regsInit, initRegs, h0]
          simpa [totLen] using hS RPP 0 (by omega)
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
    -- Helper: if z = pairWordHFS x y, then lh x = N and rem1 = concatWord x y
    have hPairForces : ∀ x y : V, Word x → Word y → z = pairWordHFS x y →
        lh x = N ∧ rem1 = concatWord x y := fun x y hxW hyW hzEq => by
      have htw : testWord (wlen x) 0 = unaryWord (lh x) ⁀' 0 := by
        simp only [testWord, unaryWord, length_of_word hxW, repeat_succ, repeat_zero]
      have htwW : Word (testWord (wlen x) 0) := htw ▸ (unaryWord_word (lh x)).append (by norm_num)
      have hzC : z = concatWord (unaryWord (lh x) ⁀' 0) (concatWord x y) := by
        rw [hzEq, pairWordHFS]
        apply word_ext (concatWord_word _ _) (concatWord_word _ _)
        · rw [concatWord_lh, length_of_word (concatWord_word _ _), length_of_word hyW,
            concatWord_lh, length_of_word htwW, htw, length_of_word hxW,
            concatWord_lh, length_of_word ((unaryWord_word (lh x)).append (by norm_num)),
            length_of_word (concatWord_word x y), concatWord_lh, length_of_word hxW, length_of_word hyW]
          ac_rfl
        · intro i hi
          rw [concatWord_lh, length_of_word (concatWord_word _ _), length_of_word hyW,
            concatWord_lh, length_of_word htwW, length_of_word hxW] at hi
          by_cases h1 : i < lh (testWord (wlen x) 0)
          · have hlt1 : i < wlen (concatWord (testWord (wlen x) 0) x) := by
              rw [length_of_word (concatWord_word _ _), concatWord_lh, length_of_word htwW]
              exact lt_of_lt_of_le h1 le_self_add
            rw [concatWord_znth_left _ y hlt1,
              norm_of_word (concatWord_word _ _), concatWord_znth_left _ x (by rwa [length_of_word htwW]), norm_of_word htwW,
              concatWord_znth_left _ (concatWord x y) (by rwa [length_of_word ((unaryWord_word (lh x)).append (by norm_num)), ← htw]),
              norm_of_word ((unaryWord_word (lh x)).append (by norm_num)), htw]
          · obtain ⟨j, hj⟩ := le_iff_exists_add.mp (le_of_not_gt h1)
            have hjLt : j < lh x + lh y := by
              rw [hj, add_assoc] at hi
              rw [length_of_word hxW] at hi
              exact (add_lt_add_iff_left (lh (testWord (lh x) 0))).mp hi
            have hLtw : wlen (unaryWord (lh x) ⁀' 0) = lh (testWord (wlen x) 0) := by
              rw [length_of_word ((unaryWord_word (lh x)).append (by norm_num)), htw]
            rw [hj, ← hLtw, concatWord_znth_right (unaryWord (lh x) ⁀' 0) (concatWord x y)
              (by rw [length_of_word (concatWord_word x y), concatWord_lh, length_of_word hxW, length_of_word hyW]; exact hjLt),
              norm_of_word (concatWord_word x y)]
            by_cases h2 : j < lh x
            · have hlt1 : lh (testWord (wlen x) 0) + j < wlen (concatWord (testWord (wlen x) 0) x) := by
                rw [length_of_word (concatWord_word _ _), concatWord_lh, length_of_word htwW]
                rw [length_of_word hxW]
                exact add_lt_add_right h2 (lh (testWord (lh x) 0))
              rw [hLtw, concatWord_znth_left _ y hlt1,
                norm_of_word (concatWord_word _ _), ← length_of_word htwW, concatWord_znth_right _ x (by rwa [length_of_word hxW]),
                norm_of_word hxW, concatWord_znth_left x y (by rwa [length_of_word hxW]), norm_of_word hxW]
            · obtain ⟨r, hr⟩ := le_iff_exists_add.mp (le_of_not_gt h2)
              have hrLt : r < lh y := by rw [hr] at hjLt; exact (add_lt_add_iff_left _).mp hjLt
              rw [hr, hLtw, ← add_assoc, show lh (testWord (wlen x) 0) + lh x = wlen (concatWord (testWord (wlen x) 0) x) by
                  rw [length_of_word (concatWord_word _ _), concatWord_lh, length_of_word htwW, length_of_word hxW],
                concatWord_znth_right _ y (by rwa [length_of_word hyW]), norm_of_word hyW,
                ← length_of_word hxW, concatWord_znth_right x y (by rwa [length_of_word hyW]), norm_of_word hyW]
      have hLxEq : lh x = N := by
        have hLtZ : lh x < L := by
          dsimp only [L]; rw [hzC, concatWord_lh, length_of_word ((unaryWord_word (lh x)).append (by norm_num)),
            (unaryWord_word (lh x)).1.lh_seqCons, lh_unaryWord]
          exact lt_of_lt_of_le (lt_add_one (lh x)) le_self_add
        have hZeroAt : znth z (lh x) = 0 := by
          rw [hzC, concatWord_znth_left _ _ (by rw [length_of_word ((unaryWord_word (lh x)).append (by norm_num)),
            (unaryWord_word (lh x)).1.lh_seqCons, lh_unaryWord]; exact lt_add_one _),
            norm_of_word ((unaryWord_word (lh x)).append (by norm_num))]
          simpa [lh_unaryWord] using znth_append_last (a := (0 : V)) (unaryWord_word (lh x)).1
        have hNLe : N ≤ lh x := by
          by_contra hlt; exact hNMin (lh x) (lt_of_not_ge hlt) ⟨hLtZ, hZeroAt⟩
        rcases lt_or_eq_of_le hNLe with hNltX | hEq
        · have hOneAt : znth z N = 1 := by
            rw [hzC, concatWord_znth_left _ _ (by rw [length_of_word ((unaryWord_word (lh x)).append (by norm_num)),
              (unaryWord_word (lh x)).1.lh_seqCons, lh_unaryWord]; exact lt_trans hNltX (lt_add_one _)),
              norm_of_word ((unaryWord_word (lh x)).append (by norm_num)),
              znth_append_old (a := (0 : V)) (unaryWord_word (lh x)).1 (by rwa [lh_unaryWord]), znth_unaryWord (lh x) N hNltX]
          exact absurd (hZN0.symm.trans hOneAt) Arithmetic.one_ne_zero.symm
        · exact hEq.symm
      refine ⟨hLxEq, ?_⟩
      have hSub : L - (N + 1) = lh (concatWord x y) := by
        have hL : L = (N + 1) + lh (concatWord x y) := by
          dsimp only [L]; rw [hzC, concatWord_lh, length_of_word ((unaryWord_word (lh x)).append (by norm_num)),
            (unaryWord_word (lh x)).1.lh_seqCons, lh_unaryWord, hLxEq, length_of_word (concatWord_word x y)]
        exact (add_left_inj (N + 1)).mp ((sub_add_self_of_le (lt_iff_succ_le.mp hNLt)).trans (by rw [hL, add_comm]))
      dsimp only [rem1]; rw [hSub, hzC, hLxEq]
      simpa [(unaryWord_word N).1.lh_seqCons, lh_unaryWord] using
        sliceWord_concat_right ((unaryWord_word N).append (by norm_num)) (concatWord_word x y)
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
      have hWs4 : AllWords s4 := allWords_slotSet (allWords_slotSet (allWords_slotSet hWs3 word_zero) (revWord_word hRem2W)) hxWW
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
      -- Step 4: copy rpN -> rpT1, push 1 -> rpT1 (N + 1), take N + 1 bits into rpU
      have hCopyN2 := (wCopy_runV hO (src := rpN) (dst := rpT1) (tmp := rpT2) (by decide) (by decide) (by decide)
        param s4 hWs4 rfl).weaken (b2 := (L + 2) * (5 * wUnit RPP M)) (by
          have h0 : s4 rpT1 = 0 := rfl
          have hN4 : s4 rpN = unaryWord N := rfl
          rw [h0, hN4, show lh (0 : V) = 0 by simp, zero_add, lh_unaryWord]
          refine mul_le_mul_v (add_le_add_left hNLeL 2) (Arithmetic.mul_le_mul_left (wUnit_mono ?_))
          calc 2 * totLen s4 ≤ 2 * (4 * L) := Arithmetic.mul_le_mul_left hTs4
            _ = 8 * L := by rw [← mul_assoc]; norm_num
            _ ≤ M := (Arithmetic.mul_le_mul_right (by norm_num)).trans le_self_add)
      let s5a := slotSet s4 rpT1 (unaryWord N)
      have hS5aEq : slotSet s4 rpT1 (s4 rpN) = s5a := by simp [s5a, s4, s3, s2, slotSet]
      rw [hS5aEq] at hCopyN2
      have hWs5a : AllWords s5a := allWords_slotSet hWs4 (unaryWord_word _)
      have hTs5a : totLen s5a ≤ 5 * L := by
        have h := totLen_slotSet_le_add s4 rpT1 (unaryWord N); rw [lh_unaryWord] at h
        calc totLen s5a ≤ 4 * L + L := h.trans (add_le_add hTs4 hNLeL)
          _ = 5 * L := by rw [show (5 : V) = 4 + 1 by norm_num, add_mul, one_mul]
      have hPushU := (WRunV.push hO rpT1 true param s5a hWs5a).weaken (b2 := wUnit RPP M)
        (pp_unit_bound (hTs5a.trans ((Arithmetic.mul_le_mul_right (by norm_num)).trans le_self_add)))
      let s5 := slotSet s4 rpT1 (unaryWord (N + 1))
      have hS5Eq : slotSet s5a rpT1 (s5a rpT1 ⁀' (if true then 1 else 0)) = s5 := by
        funext j; by_cases hj : j = rpT1 <;> simp [s5, s5a, slotSet, hj, unaryWord_succ]
      rw [hS5Eq] at hPushU
      have hWs5 : AllWords s5 := allWords_slotSet hWs4 (unaryWord_word _)
      have hTs5 : totLen s5 ≤ 5 * L + 1 := by
        have h := totLen_slotSet_le_add s4 rpT1 (unaryWord (N + 1)); rw [lh_unaryWord] at h
        calc totLen s5 ≤ 4 * L + (L + 1) := h.trans (add_le_add hTs4 (add_le_add_left hNLeL 1))
          _ = 5 * L + 1 := by rw [show (5 : V) = 4 + 1 by norm_num, add_mul, one_mul]; ac_rfl
      have hRem2Le : lh rem2 ≤ L := by
        dsimp only [rem2]; rw [sliceWord_lh]
        exact (le_self_add.trans (le_of_eq (sub_add_self_of_le hLen1))).trans hRem1Le
      have hTake2 := wPPTakeBits_runV hO (cntReg := rpT1) (dstReg := rpU) (by decide) (by decide) (by decide)
        param s5 (N + 1) rem2 M hWs5 hRem2W rfl rfl rfl (by
          calc totLen s5 + (N + 1) + lh rem2 ≤ (5 * L + 1) + (L + 1) + L :=
                add_le_add (add_le_add hTs5 (add_le_add_left hNLeL 1)) hRem2Le
            _ = 7 * L + 2 := by rw [show (7 : V) = 5 + 1 + 1 by norm_num, add_mul, add_mul, one_mul, show (2 : V) = 1 + 1 by norm_num]; ac_rfl
            _ ≤ M := add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num))
      by_cases hLen2 : N + 1 ≤ lh rem2
      · have hTk2 := (hTake2.1 hLen2).weaken (b2 := (L + 2) * (3 * wUnit RPP M))
          (Arithmetic.mul_le_mul_right (by rw [add_assoc, one_add_one_eq_two]; exact add_le_add_left hNLeL 2))
        let rem3 := sliceWord rem2 (N + 1) (lh rem2 - (N + 1))
        let uW := sliceWord rem2 0 (N + 1)
        have hRem3W : Word rem3 := sliceWord_word hRem2W (le_of_eq (by rw [add_comm, sub_add_self_of_le hLen2]))
        have huWW : Word uW := sliceWord_word hRem2W (by rwa [zero_add])
        let s6 := slotSet (slotSet (slotSet s5 rpT1 0) rpRev (revWord rem3)) rpU uW
        have hWs6 : AllWords s6 := allWords_slotSet (allWords_slotSet (allWords_slotSet hWs5 word_zero) (revWord_word hRem3W)) huWW
        have hTs6 : totLen s6 ≤ 6 * L + 2 := by
          have a1 : totLen (slotSet s5 rpT1 0) ≤ totLen s5 := totLen_slotSet_le_of_le (by simp)
          have a2 : totLen (slotSet (slotSet s5 rpT1 0) rpRev (revWord rem3)) ≤ totLen (slotSet s5 rpT1 0) :=
            totLen_slotSet_le_of_le (by
              simp only [s5, s4, slotSet, show rpRev ≠ rpT1 by decide, show rpRev ≠ rpIn by decide, ↓reduceIte,
                lh_revWord hRem2W, lh_revWord hRem3W]
              dsimp only [rem3]; rw [sliceWord_lh]
              exact (le_self_add (b := N + 1)).trans (le_of_eq (sub_add_self_of_le hLen2)))
          have a3 := totLen_slotSet_le_add (slotSet (slotSet s5 rpT1 0) rpRev (revWord rem3)) rpU uW
          rw [show lh uW = N + 1 by exact sliceWord_lh _ _ _] at a3
          calc totLen s6 ≤ (5 * L + 1) + (L + 1) := a3.trans (add_le_add ((a2.trans a1).trans hTs5) (add_le_add_left hNLeL 1))
            _ = 6 * L + 2 := by rw [show (6 : V) = 5 + 1 by norm_num, add_mul, one_mul, show (2 : V) = 1 + 1 by norm_num]; ac_rfl
        -- Step 5: copy rpN -> rpT1, push 1 -> rpT1 (N + 1), take N + 1 bits into rpV
        have hCopyN3 := (wCopy_runV hO (src := rpN) (dst := rpT1) (tmp := rpT2) (by decide) (by decide) (by decide)
          param s6 hWs6 rfl).weaken (b2 := (L + 2) * (5 * wUnit RPP M)) (by
            have h0 : s6 rpT1 = 0 := rfl
            have hN6 : s6 rpN = unaryWord N := rfl
            rw [h0, hN6, show lh (0 : V) = 0 by simp, zero_add, lh_unaryWord]
            refine mul_le_mul_v (add_le_add_left hNLeL 2) (Arithmetic.mul_le_mul_left (wUnit_mono ?_))
            calc 2 * totLen s6 ≤ 2 * (6 * L + 2) := Arithmetic.mul_le_mul_left hTs6
              _ = 12 * L + 4 := by rw [mul_add, ← mul_assoc]; norm_num
              _ ≤ M := add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num))
        let s7a := slotSet s6 rpT1 (unaryWord N)
        have hS7aEq : slotSet s6 rpT1 (s6 rpN) = s7a := by simp [s7a, s6, s5, s4, s3, s2, slotSet]
        rw [hS7aEq] at hCopyN3
        have hWs7a : AllWords s7a := allWords_slotSet hWs6 (unaryWord_word _)
        have hTs7a : totLen s7a ≤ 7 * L + 2 := by
          have h := totLen_slotSet_le_add s6 rpT1 (unaryWord N); rw [lh_unaryWord] at h
          calc totLen s7a ≤ (6 * L + 2) + L := h.trans (add_le_add hTs6 hNLeL)
            _ = 7 * L + 2 := by rw [show (7 : V) = 6 + 1 by norm_num, add_mul, one_mul]; ac_rfl
        have hPushV := (WRunV.push hO rpT1 true param s7a hWs7a).weaken (b2 := wUnit RPP M)
          (pp_unit_bound (hTs7a.trans (add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num))))
        let s7 := slotSet s6 rpT1 (unaryWord (N + 1))
        have hS7Eq : slotSet s7a rpT1 (s7a rpT1 ⁀' (if true then 1 else 0)) = s7 := by
          funext j; by_cases hj : j = rpT1 <;> simp [s7, s7a, slotSet, hj, unaryWord_succ]
        rw [hS7Eq] at hPushV
        have hWs7 : AllWords s7 := allWords_slotSet hWs6 (unaryWord_word _)
        have hTs7 : totLen s7 ≤ 7 * L + 3 := by
          have h := totLen_slotSet_le_add s6 rpT1 (unaryWord (N + 1)); rw [lh_unaryWord] at h
          calc totLen s7 ≤ (6 * L + 2) + (L + 1) := h.trans (add_le_add hTs6 (add_le_add_left hNLeL 1))
            _ = 7 * L + 3 := by rw [show (7 : V) = 6 + 1 by norm_num, add_mul, one_mul, show (3 : V) = 2 + 1 by norm_num]; ac_rfl
        have hRem3Le : lh rem3 ≤ L := by
          dsimp only [rem3]; rw [sliceWord_lh]
          exact (le_self_add.trans (le_of_eq (sub_add_self_of_le hLen2))).trans hRem2Le
        have hTake3 := wPPTakeBits_runV hO (cntReg := rpT1) (dstReg := rpV) (by decide) (by decide) (by decide)
          param s7 (N + 1) rem3 M hWs7 hRem3W rfl rfl rfl (by
            calc totLen s7 + (N + 1) + lh rem3 ≤ (7 * L + 3) + (L + 1) + L :=
                  add_le_add (add_le_add hTs7 (add_le_add_left hNLeL 1)) hRem3Le
              _ = 9 * L + 4 := by rw [show (9 : V) = 7 + 1 + 1 by norm_num, add_mul, add_mul, one_mul, show (4 : V) = 3 + 1 by norm_num]; ac_rfl
              _ ≤ M := add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num))
        by_cases hLen3 : N + 1 ≤ lh rem3
        · have hTk3 := (hTake3.1 hLen3).weaken (b2 := (L + 2) * (3 * wUnit RPP M))
            (Arithmetic.mul_le_mul_right (by rw [add_assoc, one_add_one_eq_two]; exact add_le_add_left hNLeL 2))
          let rem4 := sliceWord rem3 (N + 1) (lh rem3 - (N + 1))
          let vW := sliceWord rem3 0 (N + 1)
          have hRem4W : Word rem4 := sliceWord_word hRem3W (le_of_eq (by rw [add_comm, sub_add_self_of_le hLen3]))
          have hvWW : Word vW := sliceWord_word hRem3W (by rwa [zero_add])
          let s8 := slotSet (slotSet (slotSet s7 rpT1 0) rpRev (revWord rem4)) rpV vW
          have hWs8 : AllWords s8 := allWords_slotSet (allWords_slotSet (allWords_slotSet hWs7 word_zero) (revWord_word hRem4W)) hvWW
          have hTs8 : totLen s8 ≤ 8 * L + 4 := by
            have a1 : totLen (slotSet s7 rpT1 0) ≤ totLen s7 := totLen_slotSet_le_of_le (by simp)
            have a2 : totLen (slotSet (slotSet s7 rpT1 0) rpRev (revWord rem4)) ≤ totLen (slotSet s7 rpT1 0) :=
              totLen_slotSet_le_of_le (by
                simp only [s7, s6, slotSet, show rpRev ≠ rpT1 by decide, show rpRev ≠ rpU by decide, ↓reduceIte,
                  lh_revWord hRem3W, lh_revWord hRem4W]
                dsimp only [rem4]; rw [sliceWord_lh]
                exact (le_self_add (b := N + 1)).trans (le_of_eq (sub_add_self_of_le hLen3)))
            have a3 := totLen_slotSet_le_add (slotSet (slotSet s7 rpT1 0) rpRev (revWord rem4)) rpV vW
            rw [show lh vW = N + 1 by exact sliceWord_lh _ _ _] at a3
            calc totLen s8 ≤ (7 * L + 3) + (L + 1) := a3.trans (add_le_add ((a2.trans a1).trans hTs7) (add_le_add_left hNLeL 1))
              _ = 8 * L + 4 := by rw [show (8 : V) = 7 + 1 by norm_num, add_mul, one_mul, show (4 : V) = 3 + 1 by norm_num]; ac_rfl
          -- Exact length relation: lh rem4 = 0 ↔ lh rem1 = 3 * N + 2
          have hRem1Sum : lh rem1 = N + (N + 1) + (N + 1) + lh rem4 := by
            have e1 : lh rem1 = N + lh rem2 := by
              rw [show lh rem2 = lh rem1 - N from sliceWord_lh _ _ _, add_comm]; exact (sub_add_self_of_le hLen1).symm
            have e2 : lh rem2 = (N + 1) + lh rem3 := by
              rw [show lh rem3 = lh rem2 - (N + 1) from sliceWord_lh _ _ _, add_comm]; exact (sub_add_self_of_le hLen2).symm
            have e3 : lh rem3 = (N + 1) + lh rem4 := by
              rw [show lh rem4 = lh rem3 - (N + 1) from sliceWord_lh _ _ _, add_comm]; exact (sub_add_self_of_le hLen3).symm
            rw [e1, e2, e3]; ac_rfl
          by_cases hRem4Zero : lh rem4 = 0
          · have hRem4Eq0 : rem4 = 0 := by
              apply word_ext hRem4W word_zero (by simpa using hRem4Zero)
              intro i hi; rw [hRem4Zero] at hi; exact absurd hi (not_lt_of_ge (Arithmetic.zero_le i))
            have hPopEmpty := (WRunV.popBranch_empty (r := rpRev) (on0 := .haltReject) (on1 := .haltReject)
              hWs8 (by simp [s8, slotSet, hRem4Eq0, revWord]) (WRunV.nop hO param s8)).weaken (b2 := 2 * wUnit RPP M) (by
                rw [two_mul]; exact add_le_add (pp_unit_bound (hTs8.trans (add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num)))) (one_le_wUnit RPP M))
            -- Check uW ≠ vW
            have hCheckNeq := wPPCheckNeq_runV hO param s8 uW vW (N + 1) M hWs8
              rfl rfl (sliceWord_lh _ _ _) (sliceWord_lh _ _ _)
              ⟨rfl, rfl, rfl, rfl⟩ (by
                calc 2 * totLen s8 + 4 * (N + 1) + 8 ≤ 2 * (8 * L + 4) + 4 * (L + 1) + 8 :=
                      add_le_add_left (add_le_add (Arithmetic.mul_le_mul_left hTs8) (Arithmetic.mul_le_mul_left (add_le_add_left hNLeL 1))) 8
                  _ = 20 * L + 20 := by
                      rw [mul_add, mul_add, ← mul_assoc 2 8, show (2 : V) * 8 = 16 by norm_num,
                        show (2 : V) * 4 = 8 by norm_num, mul_one]
                      calc 16 * L + 8 + (4 * L + 4) + 8 = (16 + 4) * L + (8 + 4 + 8) := by rw [add_mul]; ac_rfl
                        _ = 20 * L + 20 := by norm_num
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
              have hLen2Y : N + 1 ≤ lh yW := by rw [← hrem2Eq]; exact hLen2
              have hSub2Y : lh yW - (N + 1) = N + 1 := by
                have h2 : (N + 1) + (N + 1) = 2 * N + 2 := by
                  rw [two_mul, show (2 : V) = 1 + 1 by norm_num]; ac_rfl
                exact (add_left_inj (N + 1)).mp ((sub_add_self_of_le hLen2Y).trans (hyWLen.trans h2.symm))
              have hRem3Eq : rem3 = sliceWord yW (N + 1) (N + 1) := by
                dsimp only [rem3]; rw [hrem2Eq, hSub2Y]
              have hvW0 : vW = sliceWord rem3 0 (N + 1) := rfl
              rw [hvW0, hRem3Eq, sliceWord_sliceWord hyWW
                (by rw [hyWLen]; exact le_of_eq (by rw [two_mul, show (2 : V) = 1 + 1 by norm_num]; ac_rfl))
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
            by_cases huv : uW ≠ vW
            · have hNeqRun := (hCheckNeq.1 huv).weaken (b2 := (4 * (L + 1) + 16) * (6 * wUnit RPP M))
                (Arithmetic.mul_le_mul_right (add_le_add_left (Arithmetic.mul_le_mul_left (add_le_add_left hNLeL 1)) 16))
              have hQLoop := wPPQueryLoop_runV hO param s8 N uW vW M hWs8
                rfl rfl rfl (sliceWord_lh _ _ _) (sliceWord_lh _ _ _)
                ⟨rfl, rfl, rfl, rfl⟩ (by
                  calc 2 * totLen s8 + 12 * N + 24 ≤ 2 * (8 * L + 4) + 12 * L + 24 :=
                        add_le_add_left (add_le_add (Arithmetic.mul_le_mul_left hTs8) (Arithmetic.mul_le_mul_left hNLeL)) 24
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
                  (mul_le_mul_v (add_le_add_left hNLeL 2) (Arithmetic.mul_le_mul_right (add_le_add_left (Arithmetic.mul_le_mul_left hNLeL) 24)))
                have hFull : WRunV hO vProgTMPPP param regsInit regsEnd 1 _ :=
                  WRunV.seq_cont hRevMove (WRunV.seq_cont (hParse.weaken (Arithmetic.mul_le_mul_right (add_le_add_left hNLeL 3)))
                    (WRunV.seq_cont hCopyN1 (WRunV.seq_cont hTk1 (WRunV.seq_cont hCopyN2 (WRunV.seq_cont hPushU
                      (WRunV.seq_cont hTk2 (WRunV.seq_cont hCopyN3 (WRunV.seq_cont hPushV
                        (WRunV.seq_cont hTk3 (WRunV.seq_cont hPopEmpty (WRunV.seq_cont hNeqRun
                          (WRunV.seq_cont hQRun' (WRunV.haltAccept hO param regsEnd)))))))))))))
                have h2 := hLiftAcc hWend hFull (le_refl BFull)
                refine ⟨by rw [h2]; norm_num, ⟨fun _ => ⟨xW, yW, hxWW, hyWW, hzIsPair,
                  by rw [hyWLen, show lh xW = N by exact sliceWord_lh _ _ _],
                  by simpa only [show lh xW = N by exact sliceWord_lh _ _ _, ← huSlice, ← hvSlice] using ⟨huv, hAgree⟩⟩,
                  fun _ => h2⟩⟩
              · have hExDis : ∃ i < N, ¬(OVal param (concatWord (unaryWord i ⁀' 0) uW) = 1 ↔
                    OVal param (concatWord (unaryWord i ⁀' 0) vW) = 1) := by
                  obtain ⟨i0, hi0⟩ := Classical.not_forall.mp hAgree
                  obtain ⟨hi0Lt, hDis0⟩ := Classical.not_imp.mp hi0
                  exact ⟨i0, hi0Lt, hDis0⟩
                obtain ⟨regsEnd, hQRun⟩ := hQLoop.2 hExDis
                have hQRun' := hQRun.weaken (b2 := (L + 2) * ((6 * L + 24) * (5 * wUnit RPP M)))
                  (mul_le_mul_v (add_le_add_left hNLeL 2) (Arithmetic.mul_le_mul_right (add_le_add_left (Arithmetic.mul_le_mul_left hNLeL) 24)))
                have hFull : WRunV hO vProgTMPPP param regsInit regsEnd 2 _ :=
                  WRunV.seq_cont hRevMove (WRunV.seq_cont (hParse.weaken (Arithmetic.mul_le_mul_right (add_le_add_left hNLeL 3)))
                    (WRunV.seq_cont hCopyN1 (WRunV.seq_cont hTk1 (WRunV.seq_cont hCopyN2 (WRunV.seq_cont hPushU
                      (WRunV.seq_cont hTk2 (WRunV.seq_cont hCopyN3 (WRunV.seq_cont hPushV
                        (WRunV.seq_cont hTk3 (WRunV.seq_cont hPopEmpty (WRunV.seq_cont hNeqRun
                          (WRunV.seq_halt (by decide) hQRun'))))))))))))
                have h1 := hLiftRej hFull (by dsimp only [BFull]; repeat (first | exact le_self_add | refine add_le_add_right ?_ _))
                refine ⟨(hNoValidOfRej h1).1, ⟨fun h => absurd h (hNoValidOfRej h1).2, fun ⟨x', y', hx', hy', hz', _, _, hAg'⟩ => ?_⟩⟩
                obtain ⟨hlx', hrem'⟩ := hPairForces x' y' hx' hy' hz'
                have hyEq' : y' = yW := by
                  have h1' := sliceWord_concat_right hx' hy'
                  rw [← hrem', hlx'] at h1'
                  dsimp only [yW]; rw [← h1']; congr 1
                  have h3 : N + lh y' = N + (2 * N + 2) := by
                    calc N + lh y' = lh rem1 := by rw [hrem', concatWord_lh, length_of_word hx', length_of_word hy', hlx']
                      _ = 3 * N + 2 := hRem1Len
                      _ = N + (2 * N + 2) := by rw [show (3 : V) = 1 + 2 by norm_num, add_mul, one_mul]; ac_rfl
                  exact (add_right_inj N).mp h3
                obtain ⟨i0, hi0, hDis0⟩ := hExDis
                exact absurd (by simpa only [hlx', hyEq', ← huSlice, ← hvSlice] using hAg' i0 (hlx'.symm ▸ hi0)) hDis0
            · push Not at huv
              obtain ⟨regsEnd, hNeqRej⟩ := hCheckNeq.2 huv
              have hNeqRej' := hNeqRej.weaken (b2 := (4 * (L + 1) + 16) * (6 * wUnit RPP M))
                (Arithmetic.mul_le_mul_right (add_le_add_left (Arithmetic.mul_le_mul_left (add_le_add_left hNLeL 1)) 16))
              have hFull : WRunV hO vProgTMPPP param regsInit regsEnd 2 _ :=
                WRunV.seq_cont hRevMove (WRunV.seq_cont (hParse.weaken (Arithmetic.mul_le_mul_right (add_le_add_left hNLeL 3)))
                  (WRunV.seq_cont hCopyN1 (WRunV.seq_cont hTk1 (WRunV.seq_cont hCopyN2 (WRunV.seq_cont hPushU
                    (WRunV.seq_cont hTk2 (WRunV.seq_cont hCopyN3 (WRunV.seq_cont hPushV
                      (WRunV.seq_cont hTk3 (WRunV.seq_cont hPopEmpty (WRunV.seq_halt (by decide) hNeqRej')))))))))))
              have h1 := hLiftRej hFull (by dsimp only [BFull]; repeat (first | exact le_self_add | refine add_le_add_right ?_ _))
              refine ⟨(hNoValidOfRej h1).1, ⟨fun h => absurd h (hNoValidOfRej h1).2, fun ⟨x', y', hx', hy', hz', _, huv', _⟩ => ?_⟩⟩
              obtain ⟨hlx', hrem'⟩ := hPairForces x' y' hx' hy' hz'
              have hyEq' : y' = yW := by
                have h1' := sliceWord_concat_right hx' hy'; rw [← hrem', hlx'] at h1'
                dsimp only [yW]; rw [← h1']; congr 1
                have h3 : N + lh y' = N + (2 * N + 2) := by
                  calc N + lh y' = lh rem1 := by rw [hrem', concatWord_lh, length_of_word hx', length_of_word hy', hlx']
                    _ = 3 * N + 2 := hRem1Len
                    _ = N + (2 * N + 2) := by rw [show (3 : V) = 1 + 2 by norm_num, add_mul, one_mul]; ac_rfl
                exact (add_right_inj N).mp h3
              exact absurd (by simpa only [hlx', hyEq', ← huSlice, ← hvSlice] using huv) huv'
          · -- lh rem4 > 0: popBranch rpRev rejects!
            have hPos : 0 < lh rem4 := lt_of_le_of_ne (Arithmetic.zero_le _) (Ne.symm hRem4Zero)
            obtain ⟨_, hRem4', hb4, hPeel4⟩ := revWord_slice_peel hRem4W hPos
            rw [Arithmetic.sub_zero, sliceWord_self hRem4W.1, zero_add] at hPeel4
            rw [zero_add] at hRem4'
            have hPopRej : WRunV hO (.popBranch rpRev .nop .haltReject .haltReject) param s8
                (slotSet s8 rpRev (revWord (sliceWord rem4 1 (lh rem4 - 1)))) 2 (2 * wUnit RPP M) :=
              (WRunV.popBranch_bit (r := rpRev) (onE := .nop) (on0 := .haltReject) (on1 := .haltReject) hWs8 (revWord_word hRem4') hb4
                (by simp only [s8, slotSet, show rpRev ≠ rpV by decide, ↓reduceIte, hPeel4])
                (by rcases hb4 with h0 | h1 <;> [simp only [h0, ↓reduceIte]; simp only [h1, Arithmetic.one_ne_zero, ↓reduceIte]] <;>
                    exact WRunV.haltReject hO param _)).weaken
                (by rw [two_mul]; exact add_le_add (pp_unit_bound (hTs8.trans (add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num)))) (one_le_wUnit RPP M))
            have hFull : WRunV hO vProgTMPPP param regsInit _ 2 _ :=
              WRunV.seq_cont hRevMove (WRunV.seq_cont (hParse.weaken (Arithmetic.mul_le_mul_right (add_le_add_left hNLeL 3)))
                (WRunV.seq_cont hCopyN1 (WRunV.seq_cont hTk1 (WRunV.seq_cont hCopyN2 (WRunV.seq_cont hPushU
                  (WRunV.seq_cont hTk2 (WRunV.seq_cont hCopyN3 (WRunV.seq_cont hPushV
                    (WRunV.seq_cont hTk3 (WRunV.seq_halt (by decide) hPopRej))))))))))
            have h1 := hLiftRej hFull (by dsimp only [BFull]; repeat (first | exact le_self_add | refine add_le_add_right ?_ _))
            refine ⟨(hNoValidOfRej h1).1, ⟨fun h => absurd h (hNoValidOfRej h1).2, fun ⟨x', y', hx', hy', hz', hly', _⟩ => ?_⟩⟩
            obtain ⟨hlx', hrem'⟩ := hPairForces x' y' hx' hy' hz'
            have hEqLen : N + (N + 1) + (N + 1) + lh rem4 = N + (N + 1) + (N + 1) + 0 := by
              rw [← hRem1Sum, hrem', concatWord_lh, length_of_word hx', length_of_word hy', hly', hlx', two_mul, add_zero]
              rw [show (2 : V) = 1 + 1 by norm_num]; ac_rfl
            exact absurd ((add_right_inj (N + (N + 1) + (N + 1))).mp hEqLen) hRem4Zero
        · -- lh rem3 < N + 1: hTake3 rejects!
          obtain ⟨regsEnd, hTk3R⟩ := hTake3.2 (lt_of_not_ge hLen3)
          have hTk3R' := hTk3R.weaken (b2 := (L + 2) * (3 * wUnit RPP M)) (Arithmetic.mul_le_mul_right (add_le_add_left hRem3Le 2))
          have hFull : WRunV hO vProgTMPPP param regsInit regsEnd 2 _ :=
            WRunV.seq_cont hRevMove (WRunV.seq_cont (hParse.weaken (Arithmetic.mul_le_mul_right (add_le_add_left hNLeL 3)))
              (WRunV.seq_cont hCopyN1 (WRunV.seq_cont hTk1 (WRunV.seq_cont hCopyN2 (WRunV.seq_cont hPushU
                (WRunV.seq_cont hTk2 (WRunV.seq_cont hCopyN3 (WRunV.seq_cont hPushV
                  (WRunV.seq_halt (by decide) hTk3R')))))))))
          have h1 := hLiftRej hFull (by dsimp only [BFull]; repeat (first | exact le_self_add | refine add_le_add_right ?_ _))
          refine ⟨(hNoValidOfRej h1).1, ⟨fun h => absurd h (hNoValidOfRej h1).2, fun ⟨x', y', hx', hy', hz', hly', _⟩ => ?_⟩⟩
          obtain ⟨hlx', hrem'⟩ := hPairForces x' y' hx' hy' hz'
          have hR3 : lh rem3 = N + 1 := by
            have e1 : N + lh rem2 = lh rem1 := by dsimp only [rem2]; rw [sliceWord_lh, add_comm]; exact sub_add_self_of_le hLen1
            have e2 : (N + 1) + lh rem3 = lh rem2 := by dsimp only [rem3]; rw [sliceWord_lh, add_comm]; exact sub_add_self_of_le hLen2
            have e3 : N + ((N + 1) + lh rem3) = N + ((N + 1) + (N + 1)) := by
              rw [e2, e1, hrem', concatWord_lh, length_of_word hx', length_of_word hy', hly', hlx', two_mul, show (2 : V) = 1 + 1 by norm_num]; ac_rfl
            exact (add_right_inj (N + 1)).mp ((add_right_inj N).mp e3)
          exact absurd (le_of_eq hR3.symm) hLen3
      · -- lh rem2 < N + 1: hTake2 rejects!
        obtain ⟨regsEnd, hTk2R⟩ := hTake2.2 (lt_of_not_ge hLen2)
        have hTk2R' := hTk2R.weaken (b2 := (L + 2) * (3 * wUnit RPP M)) (Arithmetic.mul_le_mul_right (add_le_add_left hRem2Le 2))
        have hFull : WRunV hO vProgTMPPP param regsInit regsEnd 2 _ :=
          WRunV.seq_cont hRevMove (WRunV.seq_cont (hParse.weaken (Arithmetic.mul_le_mul_right (add_le_add_left hNLeL 3)))
            (WRunV.seq_cont hCopyN1 (WRunV.seq_cont hTk1 (WRunV.seq_cont hCopyN2 (WRunV.seq_cont hPushU
              (WRunV.seq_halt (by decide) hTk2R'))))))
        have h1 := hLiftRej hFull (by dsimp only [BFull]; repeat (first | exact le_self_add | refine add_le_add_right ?_ _))
        refine ⟨(hNoValidOfRej h1).1, ⟨fun h => absurd h (hNoValidOfRej h1).2, fun ⟨x', y', hx', hy', hz', hly', _⟩ => ?_⟩⟩
        obtain ⟨hlx', hrem'⟩ := hPairForces x' y' hx' hy' hz'
        have hR2 : lh rem2 = 2 * N + 2 := by
          have e1 : N + lh rem2 = lh rem1 := by dsimp only [rem2]; rw [sliceWord_lh, add_comm]; exact sub_add_self_of_le hLen1
          have e3 : lh rem1 = N + (2 * N + 2) := by rw [hrem', concatWord_lh, length_of_word hx', length_of_word hy', hly', hlx']
          exact (add_right_inj N).mp (e1.trans e3)
        exact absurd (by rw [hR2, two_mul]; exact add_le_add le_self_add (by norm_num)) hLen2
    · -- lh rem1 < N: hTake1 rejects!
      obtain ⟨regsEnd, hTk1R⟩ := hTake1.2 (lt_of_not_ge hLen1)
      have hTk1R' := hTk1R.weaken (b2 := (L + 2) * (3 * wUnit RPP M)) (Arithmetic.mul_le_mul_right (add_le_add_left hRem1Le 2))
      have hFull : WRunV hO vProgTMPPP param regsInit regsEnd 2 _ :=
        WRunV.seq_cont hRevMove (WRunV.seq_cont (hParse.weaken (Arithmetic.mul_le_mul_right (add_le_add_left hNLeL 3)))
          (WRunV.seq_cont hCopyN1 (WRunV.seq_halt (by decide) hTk1R')))
      have h1 := hLiftRej hFull (by dsimp only [BFull]; repeat (first | exact le_self_add | refine add_le_add_right ?_ _))
      refine ⟨(hNoValidOfRej h1).1, ⟨fun h => absurd h (hNoValidOfRej h1).2, fun ⟨x', y', hx', hy', hz', _, _⟩ => ?_⟩⟩
      obtain ⟨hlx', hrem'⟩ := hPairForces x' y' hx' hy' hz'
      exact absurd (by rw [hrem', concatWord_lh, length_of_word hx', length_of_word hy', hlx']; exact le_self_add) hLen1
  · -- z has no 0 bit: wPPParseN rejects!
    push Not at hHas0
    have hAll1 : ∀ k < L, znth z k = 1 := fun k hk => by
      have hb : znth z k < 2 := hz.2 k hk
      rcases zero_or_succ (znth z k) with h0 | ⟨j, hj⟩
      · exact absurd h0 (hHas0 k hk)
      · rcases zero_or_succ j with rfl | ⟨j', rfl⟩
        · simpa using hj
        · exfalso; rw [hj] at hb
          exact not_le_of_gt hb (by rw [show (2 : V) = 0 + 1 + 1 by norm_num]; exact add_le_add_left (add_le_add_left (Arithmetic.zero_le j') 1) 1)
    obtain ⟨regsEnd, hRejP⟩ := (wPPParseN_runV hO param z M hz hMParse).1 hAll1
    have hFull : WRunV hO vProgTMPPP param regsInit regsEnd 2 _ :=
      WRunV.seq_cont hRevMove (WRunV.seq_halt (by decide) hRejP)
    have h1 := hLiftRej hFull (by dsimp only [BFull]; repeat (first | exact le_self_add | refine add_le_add_right ?_ _))
    refine ⟨(hNoValidOfRej h1).1, ⟨fun h => absurd h (hNoValidOfRej h1).2, fun ⟨x', y', hx', hy', hz', _⟩ => ?_⟩⟩
    have htw : testWord (wlen x') 0 = unaryWord (lh x') ⁀' 0 := by
      simp only [testWord, unaryWord, length_of_word hx', repeat_succ, repeat_zero]
    have htwW : Word (testWord (wlen x') 0) := htw ▸ (unaryWord_word (lh x')).append (by norm_num)
    have hLtL : lh x' < L := by
      dsimp only [L]; rw [hz', pairWordHFS, concatWord_lh, length_of_word (concatWord_word _ _),
        concatWord_lh, length_of_word htwW, htw, (unaryWord_word (lh x')).1.lh_seqCons, lh_unaryWord]
      exact lt_of_lt_of_le (lt_add_one (lh x')) (le_self_add.trans le_self_add)
    have hZ0 : znth z (lh x') = 0 := by
      have hLeft1 : lh x' < wlen (concatWord (testWord (wlen x') 0) x') := by
        rw [length_of_word (concatWord_word _ _), concatWord_lh, length_of_word htwW, htw,
          (unaryWord_word (lh x')).1.lh_seqCons, lh_unaryWord]
        exact lt_of_lt_of_le (lt_add_one _) le_self_add
      have hLeft2 : lh x' < wlen (testWord (wlen x') 0) := by
        rw [length_of_word htwW, htw, (unaryWord_word (lh x')).1.lh_seqCons, lh_unaryWord]
        exact lt_add_one _
      rw [hz', pairWordHFS, concatWord_znth_left _ y' hLeft1,
        norm_of_word (concatWord_word _ _), concatWord_znth_left _ x' hLeft2,
        norm_of_word htwW, htw]
      simpa [lh_unaryWord] using znth_append_last (a := (0 : V)) (unaryWord_word (lh x')).1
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
  succ := fun v i z => 2 * z + (by classical exact if OVal (v 0) (concatWord (unaryWord i ⁀' 0) (v 1)) = 1 then 1 else 0)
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
          have ha : a1 = a2 := by
            rcases lt_trichotomy a1 a2 with hlt | hEqA | hgt
            · exfalso; have hle := lt_iff_succ_le.mp hlt
              have h1 : 2 * a1 + b1 < 2 * a1 + 2 := add_lt_add_right hb1 _
              have h2 : 2 * a1 + 2 ≤ 2 * a2 + b2 := by
                calc 2 * a1 + 2 = 2 * (a1 + 1) := by rw [mul_add, mul_one]
                  _ ≤ 2 * a2 := Arithmetic.mul_le_mul_left hle
                  _ ≤ 2 * a2 + b2 := le_self_add
              exact not_lt_of_ge h2 (he ▸ h1)
            · exact hEqA
            · exfalso; have hle := lt_iff_succ_le.mp hgt
              have h1 : 2 * a2 + b2 < 2 * a2 + 2 := add_lt_add_right hb2 _
              have h2 : 2 * a2 + 2 ≤ 2 * a1 + b1 := by
                calc 2 * a2 + 2 = 2 * (a2 + 1) := by rw [mul_add, mul_one]
                  _ ≤ 2 * a1 := Arithmetic.mul_le_mul_left hle
                  _ ≤ 2 * a1 + b1 := le_self_add
              exact not_lt_of_ge h2 (he.symm ▸ h1)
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
    have h1 : ∀ u : V, bitsWordBlueprint.resultDef.val.Evalb ![u, v 1 + 1, v 2] ↔ u = bitsWordHFS (v 1 + 1) (v 2) := fun u => by
      have h := (bitsWordConstruction (V := V)).result_defined_iff ![u, v 1 + 1, v 2]
      have hf : (fun i : Fin 1 => (![u, v 1 + 1, v 2] : Fin 3 → V) i.succ.succ) = ![v 2] :=
        funext fun ⟨i, hi⟩ => match i with | 0 => rfl | _ + 1 => absurd hi (by omega)
      rw [hf] at h; simpa only [bitsWordHFS, Matrix.cons_val_zero, Matrix.cons_val_one] using h
    have h2 : ∀ r u : V, (oracleBitsBlueprint OValDef).resultDef.val.Evalb ![r, v 1, 0, u] ↔ r = oracleBitsHFS hO 0 u (v 1) := fun r u => by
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

/-- Ordinary action `op = 6` (move query head left) on a packed two-tape configuration. -/
theorem pp_ord_op6 (q' q w ql qh qr : V) :
    ordinaryOracle q' 6 (pack q w (pack ql qh qr)) =
      pack q' w (pack (sndIdx ql) (fstIdx ql) (qh ∷ qr)) := by
  have hw : ¬((6 : V) = 1 ∨ (6 : V) = 2 ∨ (6 : V) = 3 ∨ (6 : V) = 4 ∨ (6 : V) = 5) := by norm_num
  have hs : (6 : V) - 5 = 1 :=
    (add_left_inj 5).mp ((sub_add_self_of_le (by norm_num)).trans (by norm_num))
  simp [ordinaryOracle, hw, hs, PNP.ArithmeticExecution.action, PNP.ArithmeticExecution.state,
    PNP.ArithmeticExecution.leftTape, PNP.ArithmeticExecution.head,
    PNP.ArithmeticExecution.rightTape, coefficient, exponent, pack]

/-- Ordinary action `op = 7` (move query head right) on a packed two-tape configuration. -/
theorem pp_ord_op7 (q' q w ql qh qr : V) :
    ordinaryOracle q' 7 (pack q w (pack ql qh qr)) =
      pack q' w (pack (qh ∷ ql) (fstIdx qr) (sndIdx qr)) := by
  have hw : ¬((7 : V) = 1 ∨ (7 : V) = 2 ∨ (7 : V) = 3 ∨ (7 : V) = 4 ∨ (7 : V) = 5) := by norm_num
  have hs : (7 : V) - 5 = 2 :=
    (add_left_inj 5).mp ((sub_add_self_of_le (by norm_num)).trans (by norm_num))
  have h2 : ¬((2 : V) = 1) := by norm_num
  simp [ordinaryOracle, hw, hs, h2, PNP.ArithmeticExecution.action, PNP.ArithmeticExecution.state,
    PNP.ArithmeticExecution.leftTape, PNP.ArithmeticExecution.head,
    PNP.ArithmeticExecution.rightTape, coefficient, exponent, pack]

/-- Ordinary action `op = 9` (write `1` on query tape) on a packed two-tape configuration. -/
theorem pp_ord_op9 (q' q w ql qh qr : V) :
    ordinaryOracle q' 9 (pack q w (pack ql qh qr)) = pack q' w (pack ql 1 qr) := by
  have hw : ¬((9 : V) = 1 ∨ (9 : V) = 2 ∨ (9 : V) = 3 ∨ (9 : V) = 4 ∨ (9 : V) = 5) := by norm_num
  have hs : (9 : V) - 5 = 4 :=
    (add_left_inj 5).mp ((sub_add_self_of_le (by norm_num)).trans (by norm_num))
  have h1 : ¬((4 : V) = 1) := by norm_num
  have h2 : ¬((4 : V) = 2) := by norm_num
  have h3 : ¬((4 : V) = 3) := by norm_num
  simp [ordinaryOracle, hw, hs, h1, h2, h3, PNP.ArithmeticExecution.action, PNP.ArithmeticExecution.state,
    PNP.ArithmeticExecution.leftTape, PNP.ArithmeticExecution.head,
    PNP.ArithmeticExecution.rightTape, coefficient, exponent, pack]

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
  have hRowAll : ∀ j q' op : V, j < 12 → fallbackRow B j = hfsRowAll (pack q' q' op) →
      q' < len e → 1 ≤ op → op ≤ 10 →
      ∀ wl wh wr ql qh qr : V, wh < 3 → qh < 3 →
        stepOracleVal OVal param e ⟪pack (B + j) (pack wl wh wr) (pack ql qh qr), tr⟫ =
          ⟪ordinaryOracle q' op (pack (B + j) (pack wl wh wr) (pack ql qh qr)), tr⟫ := by
    intro j q' op hj hFb hq' ho1 ho10 wl wh wr ql qh qr hwh hqh
    refine step_hfs_ord op (hLt j hj) hq' hwh hqh (by rw [hRows j hj, hFb, hfsRowAll_len]) ?_ ho1 ho10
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
          have hk1' : k + 1 ≤ n + 1 := hk1.trans le_self_add
          have h1 : n + 1 - (k + 1) < n + 1 := by
            calc n + 1 - (k + 1) < (n + 1 - (k + 1)) + (k + 1) :=
                  lt_add_of_pos_right _ (add_pos_of_nonneg_of_pos (Arithmetic.zero_le k) Arithmetic.zero_lt_one)
              _ = n + 1 := sub_add_self_of_le hk1'
          have h2 : n - (k + 1) < n := by
            calc n - (k + 1) < (n - (k + 1)) + (k + 1) :=
                  lt_add_of_pos_right _ (add_pos_of_nonneg_of_pos (Arithmetic.zero_le k) Arithmetic.zero_lt_one)
              _ = n := sub_add_self_of_le hk1
          rw [encodeSymsIter_succ, encodeSymsIter_succ,
            (zeroWord_props (n + 1)).2.2 _ h1, (zeroWord_props n).2.2 _ h2, ih (le_self_add.trans hk1)]) n (le_refl n)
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
      rw [hRowAll 3 (B + 4) 1 (by norm_num) (by simp [fallbackRow]) (hLt 4 (by norm_num)) (by norm_num) (by norm_num) _ _ _ _ _ _ (by norm_num) (by norm_num), tm_ord_op1]
    have step2 : stepOracleVal OVal param e
        ⟪pack (B + 4) (pack (sndIdx wL) (fstIdx wL) (2 ∷ 0)) (pack (oneTape k) 0 0), tr⟫ =
        ⟪pack (B + 5) (pack (sndIdx wL) 1 (2 ∷ 0)) (pack (oneTape k) 0 0), tr⟫ := by
      rw [hRowAll 4 (B + 5) 4 (by norm_num) (by simp [fallbackRow]) (hLt 5 (by norm_num)) (by norm_num) (by norm_num) _ _ _ _ _ _ hf1 (by norm_num), tm_ord_op4]
    have step3 : stepOracleVal OVal param e
        ⟪pack (B + 5) (pack (sndIdx wL) 1 (2 ∷ 0)) (pack (oneTape k) 0 0), tr⟫ =
        ⟪pack (B + 6) (pack (sndIdx (sndIdx wL)) (fstIdx (sndIdx wL)) (1 ∷ 2 ∷ 0)) (pack (oneTape k) 0 0), tr⟫ := by
      rw [hRowAll 5 (B + 6) 1 (by norm_num) (by simp [fallbackRow]) (hLt 6 (by norm_num)) (by norm_num) (by norm_num) _ _ _ _ _ _ (by norm_num) (by norm_num), tm_ord_op1]
    rw [show (3 : V) = 0 + 1 + 1 + 1 by norm_num, runOracle_succ, runOracle_succ, runOracle_succ, runOracle_zero,
      step1, step2, step3, hEnc0]
  -- Loop invariant for m ≤ k at time 3 + 5 * m
  let φ : ArithmeticSemisentence 6 :=
    “m paramV eV BV kV s0V. m ≤ kV → ∃ wLm wHm qHm qRm zw cw ew km ot wt qt cfg trV st,
      !tapeSymsLt3Def wLm ∧ wHm < 3 ∧ qHm < 3 ∧
      !zeroWordBlueprint.resultDef.val zw (2 * m + 1) ∧ !seqConsDef cw zw 1 ∧
      !encodeSymsDef.val ew cw 0 ∧ !subDef km kV m ∧ !oneTapeBlueprint.resultDef.val ot km ∧
      !packDef wt wLm wHm ew ∧ !packDef qt ot qHm qRm ∧ !packDef cfg (BV + 6) wt qt ∧
      !pi₂Def trV s0V ∧ !pairDef st cfg trV ∧
      !(runOracleBlueprint OValDef).resultDef.val st (3 + 5 * m) eV paramV s0V”
  have hLoop : ∀ m : V, m ≤ k → ∃ wLm wHm qHm qRm : V, TapeSymsLt3 wLm ∧ wHm < 3 ∧ qHm < 3 ∧
      runOracle OVal hO param e s0 (3 + 5 * m) =
        ⟪pack (B + 6) (pack wLm wHm (encodeSyms (canonTMPPPWitness m) 0)) (pack (oneTape (k - m)) qHm qRm), tr⟫ :=
    pa_ind_param φ ![param, e, B, k, s0]
      (fun m => m ≤ k → ∃ wLm wHm qHm qRm : V, TapeSymsLt3 wLm ∧ wHm < 3 ∧ qHm < 3 ∧
        runOracle OVal hO param e s0 (3 + 5 * m) =
          ⟪pack (B + 6) (pack wLm wHm (encodeSyms (canonTMPPPWitness m) 0)) (pack (oneTape (k - m)) qHm qRm), tr⟫)
      (fun m => by
        ptm_evalb_simp [φ, tapeSymsLt3Def_eval, zeroWordDef_eval, encodeSymsDef_eval, oneTapeDef_eval,
          ptm_runOracle_eval hO, canonTMPPPWitness, s0, pi₂_pair]
        constructor
        · intro h hm; obtain ⟨wLm, wHm, qHm, qRm, h1, h2, h3, h4⟩ := h hm
          exact ⟨wLm, wHm, qHm, qRm, h1, h2, h3, h4.symm⟩
        · intro h hm; obtain ⟨wLm, wHm, qHm, qRm, h1, h2, h3, h4⟩ := h hm
          exact ⟨wLm, wHm, qHm, qRm, h1, h2, h3, h4.symm⟩)
      (fun _ => by simpa [mul_zero, add_zero, Arithmetic.sub_zero] using hBase)
      (fun m ih hm1 => by
        have hm : m < k := lt_of_lt_of_le (lt_add_one m) hm1
        obtain ⟨wLm, wHm, qHm, qRm, hWLm, hwHm, hqHm, hAt⟩ := ih (le_of_lt hm)
        have hSub : k - m = (k - (m + 1)) + 1 := by
          have h1 := sub_add_self_of_le (le_of_lt hm)
          have h2 := sub_add_self_of_le hm1
          exact (add_left_inj m).mp (h1.trans (by calc k = (k - (m + 1)) + (m + 1) := h2.symm
            _ = ((k - (m + 1)) + 1) + m := by ac_rfl))
        have ⟨hf1, hs1⟩ := tapeSymsLt3_head_tail hWLm
        have ⟨hf2, hs2⟩ := tapeSymsLt3_head_tail hs1
        let ew := encodeSyms (canonTMPPPWitness m) 0
        have st1 : stepOracleVal OVal param e
            ⟪pack (B + 6) (pack wLm wHm ew) (pack (oneTape (k - m)) qHm qRm), tr⟫ =
            ⟪pack (B + 7) (pack wLm wHm ew) (pack (oneTape (k - (m + 1))) 1 (qHm ∷ qRm)), tr⟫ := by
          rw [hRowAll 6 (B + 7) 6 (by norm_num) (by simp [fallbackRow]) (hLt 7 (by norm_num)) (by norm_num) (by norm_num) _ _ _ _ _ _ hwHm hqHm,
            pp_ord_op6, hSub, oneTape_succ, sndIdx_adjoin, fstIdx_adjoin]
        have st2 : stepOracleVal OVal param e
            ⟪pack (B + 7) (pack wLm wHm ew) (pack (oneTape (k - (m + 1))) 1 (qHm ∷ qRm)), tr⟫ =
            ⟪pack (B + 8) (pack wLm 1 ew) (pack (oneTape (k - (m + 1))) 1 (qHm ∷ qRm)), tr⟫ := by
          refine (step_hfs_ord 4 (hLt 7 (by norm_num)) (hLt 8 (by norm_num)) hwHm (by norm_num)
            (by rw [hRows 7 (by norm_num)]; simp [fallbackRow, hfsRowQ_len]) ?_).trans (by rw [tm_ord_op4])
          rw [hRows 7 (by norm_num)]; simp only [fallbackRow, show (7 : V) ≠ 0 by norm_num, show (7 : V) ≠ 1 by norm_num,
            show (7 : V) ≠ 2 by norm_num, show (7 : V) ≠ 3 by norm_num, show (7 : V) ≠ 4 by norm_num,
            show (7 : V) ≠ 5 by norm_num, show (7 : V) ≠ 6 by norm_num, ↓reduceIte]
          rw [hfsRowQ_nth hwHm (by norm_num)]; simp
        have st3 : stepOracleVal OVal param e
            ⟪pack (B + 8) (pack wLm 1 ew) (pack (oneTape (k - (m + 1))) 1 (qHm ∷ qRm)), tr⟫ =
            ⟪pack (B + 9) (pack (sndIdx wLm) (fstIdx wLm) (1 ∷ ew)) (pack (oneTape (k - (m + 1))) 1 (qHm ∷ qRm)), tr⟫ := by
          rw [hRowAll 8 (B + 9) 1 (by norm_num) (by simp [fallbackRow]) (hLt 9 (by norm_num)) (by norm_num) (by norm_num) _ _ _ _ _ _ (by norm_num) (by norm_num), tm_ord_op1]
        have st4 : stepOracleVal OVal param e
            ⟪pack (B + 9) (pack (sndIdx wLm) (fstIdx wLm) (1 ∷ ew)) (pack (oneTape (k - (m + 1))) 1 (qHm ∷ qRm)), tr⟫ =
            ⟪pack (B + 10) (pack (sndIdx wLm) 1 (1 ∷ ew)) (pack (oneTape (k - (m + 1))) 1 (qHm ∷ qRm)), tr⟫ := by
          rw [hRowAll 9 (B + 10) 4 (by norm_num) (by simp [fallbackRow]) (hLt 10 (by norm_num)) (by norm_num) (by norm_num) _ _ _ _ _ _ hf1 (by norm_num), tm_ord_op4]
        have st5 : stepOracleVal OVal param e
            ⟪pack (B + 10) (pack (sndIdx wLm) 1 (1 ∷ ew)) (pack (oneTape (k - (m + 1))) 1 (qHm ∷ qRm)), tr⟫ =
            ⟪pack (B + 6) (pack (sndIdx (sndIdx wLm)) (fstIdx (sndIdx wLm)) (1 ∷ 1 ∷ ew)) (pack (oneTape (k - (m + 1))) 1 (qHm ∷ qRm)), tr⟫ := by
          rw [hRowAll 10 (B + 6) 1 (by norm_num) (by simp [fallbackRow]) (hLt 6 (by norm_num)) (by norm_num) (by norm_num) _ _ _ _ _ _ (by norm_num) (by norm_num), tm_ord_op1]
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
    rw [hRowAll 6 (B + 7) 6 (by norm_num) (by simp [fallbackRow]) (hLt 7 (by norm_num)) (by norm_num) (by norm_num) _ _ _ _ _ _ hwHk hqHk,
      pp_ord_op6, show sndIdx (0 : V) = 0 by simp [sndIdx, pi₂_zero], show fstIdx (0 : V) = 0 by simp [fstIdx, pi₁_zero]]
  have stF2 : stepOracleVal OVal param e
      ⟪pack (B + 7) (pack wLk wHk (encodeSyms (canonTMPPPWitness k) 0)) (pack 0 0 (qHk ∷ qRk)), tr⟫ =
      ⟪pack (B + 11) (pack wLk 2 (encodeSyms (canonTMPPPWitness k) 0)) (pack 0 0 (qHk ∷ qRk)), tr⟫ := by
    refine (step_hfs_ord 5 (hLt 7 (by norm_num)) (hLt 11 (by norm_num)) hwHk (by norm_num)
      (by rw [hRows 7 (by norm_num)]; simp [fallbackRow, hfsRowQ_len]) ?_).trans (by rw [tm_ord_op5])
    rw [hRows 7 (by norm_num)]; simp only [fallbackRow, show (7 : V) ≠ 0 by norm_num, show (7 : V) ≠ 1 by norm_num,
      show (7 : V) ≠ 2 by norm_num, show (7 : V) ≠ 3 by norm_num, show (7 : V) ≠ 4 by norm_num,
      show (7 : V) ≠ 5 by norm_num, show (7 : V) ≠ 6 by norm_num, ↓reduceIte]
    rw [hfsRowQ_nth hwHk (by norm_num)]; simp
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
  let s0 : V := ⟪pack B (pack wL (fstIdx (encodeSymsIter x (lh x) 0 (lh x - k)))
    (sndIdx (encodeSymsIter x (lh x) 0 (lh x - k)))) (pack (oneTape k) 0 0), tr⟫
  let φ : ArithmeticSemisentence 7 :=
    “j paramV eV BV xV kV s0V. ∃ lx rem, !lhDef lx xV ∧ !subDef rem lx kV ∧ (j ≤ rem →
      ∃ wLj suf fh sh ot wt qt cfg trV st dj,
        !tapeSymsLt3Def wLj ∧ !subDef dj lx (kV + j) ∧ !encodeSymsIterDef.val suf dj xV lx 0 ∧
        !fstIdxDef.val fh suf ∧ !sndIdxDef.val sh suf ∧ !oneTapeBlueprint.resultDef.val ot (kV + j) ∧
        !packDef wt wLj fh sh ∧ !packDef qt ot 0 0 ∧ !packDef cfg BV wt qt ∧
        !pi₂Def trV s0V ∧ !pairDef st cfg trV ∧
        !(runOracleBlueprint OValDef).resultDef.val st (3 * j) eV paramV s0V)”
  have hLoop : ∀ j : V, j ≤ lh x - k → ∃ wLj : V, TapeSymsLt3 wLj ∧
      runOracle OVal hO param e s0 (3 * j) =
        ⟪pack B (pack wLj (fstIdx (encodeSymsIter x (lh x) 0 (lh x - (k + j))))
          (sndIdx (encodeSymsIter x (lh x) 0 (lh x - (k + j))))) (pack (oneTape (k + j)) 0 0), tr⟫ :=
    pa_ind_param φ ![param, e, B, x, k, s0]
      (fun j => j ≤ lh x - k → ∃ wLj : V, TapeSymsLt3 wLj ∧
        runOracle OVal hO param e s0 (3 * j) =
          ⟪pack B (pack wLj (fstIdx (encodeSymsIter x (lh x) 0 (lh x - (k + j))))
            (sndIdx (encodeSymsIter x (lh x) 0 (lh x - (k + j))))) (pack (oneTape (k + j)) 0 0), tr⟫)
      (fun j => by
        ptm_evalb_simp [φ, tapeSymsLt3Def_eval, encodeSymsIter_defined.iff, oneTapeDef_eval,
          ptm_runOracle_eval hO, s0, pi₂_pair]
        constructor
        · intro h hj; obtain ⟨wLj, h1, h2⟩ := h hj; exact ⟨wLj, h1, h2.symm⟩
        · intro h hj; obtain ⟨wLj, h1, h2⟩ := h hj; exact ⟨wLj, h1, h2.symm⟩)
      (fun _ => ⟨wL, hWL3, by simp [s0]⟩)
      (fun j ih hj1 => by
        have hj : j < lh x - k := lt_of_lt_of_le (lt_add_one j) hj1
        have hkjLt : k + j < lh x := by
          have h1 := sub_add_self_of_le hk
          calc k + j < k + (lh x - k) := add_lt_add_right hj k
            _ = lh x := by rw [add_comm, h1]
        obtain ⟨wLj, hWLj, hAt⟩ := ih (le_of_lt hj)
        have hSuf := encodeSymsIter_suffix_succ hkjLt
        have hBit : znth x (k + j) < 2 := hx.2 (k + j) hkjLt
        have hSym3 : znth x (k + j) + 1 < 3 := by
          rcases lt_two_cases_pp hBit with h | h <;> rw [h] <;> norm_num
        have hSymNe0 : znth x (k + j) + 1 ≠ 0 := Arithmetic.succ_ne_zero _
        let nxt := encodeSymsIter x (lh x) 0 (lh x - (k + j + 1))
        have hAt' : runOracle OVal hO param e s0 (3 * j) =
            ⟪pack B (pack wLj (znth x (k + j) + 1) nxt) (pack (oneTape (k + j)) 0 0), tr⟫ := by
          rw [hAt, hSuf, fstIdx_adjoin, sndIdx_adjoin]
        have st1 : stepOracleVal OVal param e
            ⟪pack B (pack wLj (znth x (k + j) + 1) nxt) (pack (oneTape (k + j)) 0 0), tr⟫ =
            ⟪pack (B + 1) (pack wLj (znth x (k + j) + 1) nxt) (pack (oneTape (k + j)) 1 0), tr⟫ := by
          refine (step_hfs_ord 9 (by simpa using hLt 0 (by norm_num)) (hLt 1 (by norm_num))
            hSym3 (by norm_num) (by have hr := hRows 0 (by norm_num); simp [fallbackRow] at hr; rw [hr, hfsRowW_len]) ?_).trans
            (by rw [pp_ord_op9])
          have hr := hRows 0 (by norm_num); simp only [add_zero, fallbackRow, ↓reduceIte] at hr
          rw [hr, hfsRowW_nth hSym3 (by norm_num)]
          rcases lt_two_cases_pp hBit with h | h <;> simp [h, show (1 : V) ≠ 0 by norm_num, show (2 : V) ≠ 0 by norm_num, show (2 : V) ≠ 1 by norm_num]
        have st2 : stepOracleVal OVal param e
            ⟪pack (B + 1) (pack wLj (znth x (k + j) + 1) nxt) (pack (oneTape (k + j)) 1 0), tr⟫ =
            ⟪pack (B + 2) (pack wLj (znth x (k + j) + 1) nxt) (pack (oneTape (k + j + 1)) 0 0), tr⟫ := by
          refine (step_hfs_ord 7 (hLt 1 (by norm_num)) (hLt 2 (by norm_num))
            hSym3 (by norm_num) (by rw [hRows 1 (by norm_num)]; simp [fallbackRow, hfsRowAll_len]) ?_).trans
            (by rw [pp_ord_op7, oneTape_succ, show fstIdx (0 : V) = 0 by simp [fstIdx, pi₁_zero],
              show sndIdx (0 : V) = 0 by simp [sndIdx, pi₂_zero]])
          rw [hRows 1 (by norm_num)]; simp only [fallbackRow, show (1 : V) ≠ 0 by norm_num, ↓reduceIte]
          exact hfsRowAll_nth hSym3 (by norm_num)
        have st3 : stepOracleVal OVal param e
            ⟪pack (B + 2) (pack wLj (znth x (k + j) + 1) nxt) (pack (oneTape (k + j + 1)) 0 0), tr⟫ =
            ⟪pack B (pack ((znth x (k + j) + 1) ∷ wLj) (fstIdx nxt) (sndIdx nxt)) (pack (oneTape (k + j + 1)) 0 0), tr⟫ := by
          refine (step_hfs_ord 2 (hLt 2 (by norm_num)) (by simpa using hLt 0 (by norm_num))
            hSym3 (by norm_num) (by rw [hRows 2 (by norm_num)]; simp [fallbackRow, hfsRowAll_len]) ?_).trans
            (by rw [tm_ord_op2])
          rw [hRows 2 (by norm_num)]; simp only [fallbackRow, show (2 : V) ≠ 0 by norm_num, show (2 : V) ≠ 1 by norm_num, ↓reduceIte]
          exact hfsRowAll_nth hSym3 (by norm_num)
        refine ⟨(znth x (k + j) + 1) ∷ wLj, tapeSymsLt3_adjoin hSym3 hWLj, ?_⟩
        rw [show 3 * (j + 1) = 3 * j + 1 + 1 + 1 by rw [mul_add, mul_one, show (3 : V) = 1 + 1 + 1 by norm_num]; ac_rfl,
          runOracle_succ, runOracle_succ, runOracle_succ, hAt', st1, st2, st3]
        dsimp only [nxt]; rw [add_assoc])
  obtain ⟨wLf, hWLf, hAtF⟩ := hLoop (lh x - k) (le_refl _)
  have hSum : k + (lh x - k) = lh x := by rw [add_comm, sub_add_self_of_le hk]
  rw [hSum, Arithmetic.sub_self, encodeSymsIter_zero, show fstIdx (0 : V) = 0 by simp [fstIdx, pi₁_zero],
    show sndIdx (0 : V) = 0 by simp [sndIdx, pi₂_zero]] at hAtF
  have stEnd : stepOracleVal OVal param e ⟪pack B (pack wLf 0 0) (pack (oneTape (lh x)) 0 0), tr⟫ =
      ⟪pack (B + 3) (pack wLf 2 0) (pack (oneTape (lh x)) 0 0), tr⟫ := by
    refine (step_hfs_ord 5 (by simpa using hLt 0 (by norm_num)) (hLt 3 (by norm_num))
      (by norm_num) (by norm_num) (by have hr := hRows 0 (by norm_num); simp [fallbackRow] at hr; rw [hr, hfsRowW_len]) ?_).trans
      (by rw [tm_ord_op5])
    have hr := hRows 0 (by norm_num); simp only [add_zero, fallbackRow, ↓reduceIte] at hr
    rw [hr, hfsRowW_nth (by norm_num) (by norm_num)]; simp
  refine ⟨wLf, hWLf, ?_⟩
  rw [runOracle_succ, hAtF, stEnd]

private theorem encode_list_cons_cast {α : Type*} [Encodable α] (a : α) (xs : List α) :
    ((Encodable.encode (a :: xs) : Nat) : V) =
      ((Encodable.encode a : Nat) : V) ∷ ((Encodable.encode xs : Nat) : V) := by
  rw [ArithmeticMachine.encode_list_cons, adjoin_def, nat_pair_eq,
    Nat.cast_add, Nat.cast_one, pair_natCast, ← adjoin_def]

private theorem encode_rowAll_cast (a b c : Nat) :
    ((Encodable.encode (rowAll (a, b, c)) : Nat) : V) = hfsRowAll (pack (a : V) (b : V) (c : V)) := by
  simp only [rowAll, List.replicate, encode_list_cons_cast, pack_natCast, hfsRowAll]
  simp

private theorem encode_rowW_cast (a0 b0 c0 a1 b1 c1 a2 b2 c2 : Nat) :
    ((Encodable.encode (rowW (a0, b0, c0) (a1, b1, c1) (a2, b2, c2)) : Nat) : V) =
      hfsRowW (pack (a0 : V) (b0 : V) (c0 : V)) (pack (a1 : V) (b1 : V) (c1 : V))
        (pack (a2 : V) (b2 : V) (c2 : V)) := by
  simp only [rowW, encode_list_cons_cast, pack_natCast, hfsRowW]
  simp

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
    have hstep : ∀ k : Nat, k < 12 → (j = (k : V) → nth (baseTMPPPSolverCode : V) j = fallbackRow 0 j) := by
      intro k hk heq; subst heq
      rw [show baseTMPPPSolverCode = Encodable.encode baseTMPPPSolverProg from rfl,
        nth_encode_list_cast baseTMPPPSolverProg k (by simpa [baseTMPPPSolverProg] using hk)]
      match k with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 =>
          simp [baseTMPPPSolverProg, fallbackRow, encode_rowW_cast, encode_rowAll_cast, encode_rowQ_cast]
      | _ + 12 => exact absurd hk (by omega)
    rcases zero_or_succ j with rfl | ⟨j1, rfl⟩; · exact hstep 0 (by decide) (by simp)
    rcases zero_or_succ j1 with rfl | ⟨j2, rfl⟩; · exact hstep 1 (by decide) (by simp)
    rcases zero_or_succ j2 with rfl | ⟨j3, rfl⟩; · exact hstep 2 (by decide) (by norm_num)
    rcases zero_or_succ j3 with rfl | ⟨j4, rfl⟩; · exact hstep 3 (by decide) (by norm_num)
    rcases zero_or_succ j4 with rfl | ⟨j5, rfl⟩; · exact hstep 4 (by decide) (by norm_num)
    rcases zero_or_succ j5 with rfl | ⟨j6, rfl⟩; · exact hstep 5 (by decide) (by norm_num)
    rcases zero_or_succ j6 with rfl | ⟨j7, rfl⟩; · exact hstep 6 (by decide) (by norm_num)
    rcases zero_or_succ j7 with rfl | ⟨j8, rfl⟩; · exact hstep 7 (by decide) (by norm_num)
    rcases zero_or_succ j8 with rfl | ⟨j9, rfl⟩; · exact hstep 8 (by decide) (by norm_num)
    rcases zero_or_succ j9 with rfl | ⟨j10, rfl⟩; · exact hstep 9 (by decide) (by norm_num)
    rcases zero_or_succ j10 with rfl | ⟨j11, rfl⟩; · exact hstep 10 (by decide) (by norm_num)
    rcases zero_or_succ j11 with rfl | ⟨j12, rfl⟩; · exact hstep 11 (by decide) (by norm_num)
    exfalso; exact not_le_of_gt hj (by
      rw [show (12 : V) = 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by norm_num]
      exact add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left
        (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left
          (add_le_add_left (add_le_add_left (Arithmetic.zero_le j12) 1) 1) 1) 1) 1) 1) 1) 1) 1) 1) 1) 1)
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
  simp only [fallbackRow, show (11 : V) ≠ 0 by norm_num, show (11 : V) ≠ 1 by norm_num,
    show (11 : V) ≠ 2 by norm_num, show (11 : V) ≠ 3 by norm_num, show (11 : V) ≠ 4 by norm_num,
    show (11 : V) ≠ 5 by norm_num, show (11 : V) ≠ 6 by norm_num, show (11 : V) ≠ 7 by norm_num,
    show (11 : V) ≠ 8 by norm_num, show (11 : V) ≠ 9 by norm_num, show (11 : V) ≠ 10 by norm_num, ↓reduceIte] at hRow11
  exact evalWordCodeV_of_halt_at hO (canonTMPPPWitness_props (lh x)).1 hTime
    (lt_of_lt_of_le (by norm_num) hLen) (by norm_num)
    (by rw [hRow11, hfsRowAll_len]) (by rw [hRow11]; exact hfsRowAll_nth (by norm_num) (by norm_num)) hAt

end BaselineSolver

end PNP.PhysicalTMPPPVerifier
