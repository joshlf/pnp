/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PhysicalTMUniversalLevin
import PNP.PhysicalTMPPPVerifier

/-!
# Arithmetized `Peano`/`Heyting` `TFNP^O` and Switched `PPP^O` Separation on Physical Two-Tape `OracleTapeMachine`

This module closes the specification-fidelity gap between unit-cost `OracleRAM` and physical
two-tape oracle Turing machines (`PNP.OracleTapeMachine.Program`, `ArithmeticOracleCore.evalOracle`,
and `BitLengthTFNPBridge.evalWordCodeDef`) inside `Peano` and `Heyting` arithmetic. Every public
definition and theorem operates strictly on physical two-tape `OracleTapeMachine` semantics with
zero `OracleRAM` in any public signature.

## Architecture

1. **Section 3 — Arithmetized Physical `TMBitLengthTFNP_Q1`–`TMBitLengthTFNP_Q4` & Universal `Q4`:**
   - Instantiates the `𝚷ᴬ₁`/`PrenexBounded` bit-length `TFNP^O` certification predicates
     (`tmBitLengthCert`, `tmBitLengthRunsWithinMatrix`, `tmBitLengthPsiMatrix`, `tmBitLengthCorrect`,
     `tmBitLengthVerifierClocked`, `tmBitLengthSearchTotal`) directly over `evalWordCodeDef OValDef`
     and `evalOracleDef OValDef`.
   - Proves unconditional `TMBitLengthTFNP_Q4` via the physical universal Levin solver
     `uTMTFNPCode vCode` (`tm_bitLength_tfnp_q4_unconditional`) and the exact 3-way clock-extraction
     characterization of `TMBitLengthTFNP_Q1` (`tm_bitLength_tfnp_q1_iff_clock_extraction`).

2. **Section 4 — Physical Two-Tape Switched `PPP^O` Separation (`TMBitLengthTFNP_Q4 ∧ ¬Q1 ∧ ¬Q2 ∧ ¬Q3`):**
   - Compiles a concrete physical two-tape `PPP^O` collision verifier `vCodeTMPPP` making `2 * |x|`
     Boolean oracle queries in `O((|x| + 2)^3)` physical transitions, proving `Peano` clocking and
     bounded-length totality via first-order Pigeonhole (`pigeonhole_pa`).
   - Constructs a consistency-switched Boolean oracle `switchedTMPPPOracleDef` (identically `0` on
     `ℕ` under `[Entailment.Consistent Peano]`, matching computable `switchedTMPPPOracleNat`, while
     lazily defeating every clocked `OracleTapeMachine` candidate `w < d₀` on `x_N = 1^N` in
     inconsistent models).
   - Constructs a baseline physical solver `baseTMPPPSolverCode` and a genuine `O(N)`-state
     linear-step tape-patching machine `patchTMWordCode N wStar` that scans `x` and writes the
     hardcoded `O(N)`-bit collision witness cell-by-cell in `O(|x| + 2)` physical transitions.
   - Proves the headline separation `tm_bitLength_ppp_switched_separation`: unconditional `Peano`
     totality, `tmBitLengthExists`, `TMBitLengthTFNP_Q4`, and `Peano ⊢ tmBitLengthPsi/[uTMTFNPCode]`,
     paired under `[Entailment.Consistent Peano]` with `¬Q1 ∧ ¬Q2 ∧ ¬Q3`, `Peano` unprovability of
     every standard polynomial clock for `uTMTFNPCode`, and `Heyting` double-negation,
     unprovability, and Markov-rule instability consequences.

**Scope boundary:** All theorems are verified inside Lean 4 using only the standard axioms
`[propext, Quot.sound, Classical.choice]`, operating strictly on physical two-tape
`OracleTapeMachine` semantics.
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PhysicalTMArithmetizedTFNP

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.OracleTapeMachine PNP.HFSWordTable PNP.WordNormalization
open PNP.ArithmeticCoding PNP.ArithmeticMachine PNP.ArithmeticInput
open PNP.ArithmeticEvaluator PNP.ArithmeticPowerLaws PNP.ArithmeticOracleCore
open PNP.ArithmeticCircuitClosure hiding revWord
open PNP.ArithmeticOracleSchedule
open PNP.BitLengthTFNPBridge PNP.PhysicalTMPrimitives PNP.PhysicalTMWordVM PNP.PhysicalTMWordLib
open PNP.PhysicalTMTwoBitTape PNP.PhysicalTMUniversalLevin PNP.PhysicalTMPPPVerifier
open PNP.PrimitiveProofPredicate PNP.FiniteObstruction PNP.ConstructivePrenex
open PNP.BoundedTranslation PNP.ExistentialClockErasure PNP.StandardRoot
open PNP.ReadingTranslation PNP.TranslationErasure PNP.SlowProgram
open PNP.ArithmeticRegisterExecution (pair_natCast)
open PNP.TFNPUniversalQ4 (pa_ind_param NoDupSeq PrefixSeq lookup1V insertKeyV
  insertKeyDef lookup1Def lookup1_defined insertKey_defined advTableBlueprintOf
  pigeonhole_pa noDupSeq_zero prefixSeq_refl
  prefixSeq_trans insertKeyV_props lookup1V_mono_prefix lookup1V_inj_of_noDup lookup1V_le_lh)

local notation "Seq" => FFL.FirstOrder.Arithmetic.Seq
local notation "wlen" => WordNormalization.length

local macro "ptm_fast_pa" v:term : tactic => `(tactic| (
  have : ($v)↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := PNP.TFNPUniversalQ4.FastORing.instISigma1OfPeano;
  have : ($v)↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := PNP.TFNPUniversalQ4.FastORing.instPAminusOfPeano;
  have : CharZero $v := PNP.TFNPUniversalQ4.FastORingSimp.instCharZeroORing))

local macro "ptm_fast_is1" v:term : tactic => `(tactic| (
  have : ($v)↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := PNP.TFNPUniversalQ4.FastORing.instPAminusOfISigma1;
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
      Semiformula.eval_bexsLT, Semiformula.eval_ballLE, eval_bexsLTSucc', eval_ballLTSucc',
      Semiformula.eval_substs, Semiformula.eval_operator, Semiformula.eval_rel,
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
      pi₁_pair, pi₂_pair, pairWordHFSDef_eval, ↓existsAndEq, exists_and_left, exists_eq_left, exists_eq_right,
      exists_eq_right_right, exists_eq_left', exists_eq_right', forall_eq, forall_eq',
      true_and, and_true, ne_eq] $[$loc]?)

/-! ## Section 3: Arithmetized Physical `OracleTapeMachine` `TMBitLengthTFNP_Q1`–`Q4` -/

section PhysicalTMTFNPFormulas

/-- Existential assertion that the physical two-tape `OracleTapeMachine` `TFNP^O` instance
`(OValDef, vCode, cV, kV)` admits a polynomial-time physical two-tape solver. -/
def tmBitLengthExists (OValDef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) : ArithmeticSentence :=
  ∃¹ (tmBitLengthCert OValDef vCode cV kV)

/-- `𝚷ᴬ₁` polynomial-clock halting predicate for physical two-tape `OracleTapeMachine` solver `e`
(`#0 = k, #1 = c, #2 = e`): halts with `evalWordCodeDef ≠ 0` within `c * (|x| + 2)^k` transitions
on every normalized binary input `x`. -/
def tmBitLengthRunsWithinPi (OValDef : 𝚺ᴬ₁.Semisentence 3) : 𝚷ᴬ₁.Semisentence 3 := .mkPi
  “k c e. ∀ x lx p,
    !WordNormalization.wordDef.val x → !WordNormalization.lengthDef.val lx x →
    !powerDef.val p k (lx + 2) → ¬!(evalWordCodeDef OValDef).val 0 0 e x (c * p)”

/-- Constructive `PrenexBounded` matrix for `tmBitLengthRunsWithinPi`. -/
def tmBitLengthRunsWithinMatrix (OValDef : 𝚺ᴬ₁.Semisentence 3) : ArithmeticSemisentence 3 :=
  ∀¹ (collectPi1 (tmBitLengthRunsWithinPi OValDef).val)

/-- Constructive boundedness proof (`PrenexBounded`) for `tmBitLengthRunsWithinMatrix`. -/
theorem tmBitLengthRunsWithinMatrix_supported (OValDef : 𝚺ᴬ₁.Semisentence 3) :
    PrenexBounded (tmBitLengthRunsWithinMatrix OValDef) :=
  collectPi1_prenexBounded (tmBitLengthRunsWithinPi OValDef).pi_prop

/-- `∃ c k, ∀ x, ...` physical bit-length polynomial-time halting formula for solver `e`. -/
def tmBitLengthPolytime (OValDef : 𝚺ᴬ₁.Semisentence 3) : ArithmeticSemisentence 1 :=
  rawCert (tmBitLengthRunsWithinMatrix OValDef)

/-- `𝚷ᴬ₁` combined correctness, witness-length, and polynomial-clock matrix (`#0 = k, #1 = c, #2 = e`)
for physical two-tape `OracleTapeMachine` solver `e` against `(OValDef, vCode, cV, kV)`. -/
def tmBitLengthPsiPi (OValDef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) :
    𝚷ᴬ₁.Semisentence 3 := .mkPi
  “k c e. ∀ x lx p q r1,
    !WordNormalization.wordDef.val x → !WordNormalization.lengthDef.val lx x →
    !powerDef.val p k (lx + 2) → !powerDef.val q ↑kV (lx + 2) →
    !(evalWordCodeDef OValDef).val r1 0 e x (c * p) →
    (r1 ≠ 0 ∧ ∀ y ly xy lxy qxy r2,
      r1 = y + 1 → !WordNormalization.lengthDef.val ly y →
      !pairWordHFSDef.val xy x y → !WordNormalization.lengthDef.val lxy xy →
      !powerDef.val qxy ↑kV (lxy + 2) →
      !(evalOracleDef OValDef).val r2 0 ↑vCode xy (↑cV * qxy) →
      ly ≤ ↑cV * q ∧ r2 = 2)”

/-- Constructive `PrenexBounded` matrix for `tmBitLengthPsiPi`. -/
def tmBitLengthPsiMatrix (OValDef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) :
    ArithmeticSemisentence 3 :=
  ∀¹ (collectPi1 (tmBitLengthPsiPi OValDef vCode cV kV).val)

/-- Constructive boundedness proof (`PrenexBounded`) for `tmBitLengthPsiMatrix`. -/
theorem tmBitLengthPsiMatrix_supported (OValDef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) :
    PrenexBounded (tmBitLengthPsiMatrix OValDef vCode cV kV) :=
  collectPi1_prenexBounded (tmBitLengthPsiPi OValDef vCode cV kV).pi_prop

/-- `rawCert`-packaged combined specification `(correctness ∧ physical polynomial clock)` for `e`. -/
def tmBitLengthPsi (OValDef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) :
    ArithmeticSemisentence 1 :=
  rawCert (tmBitLengthPsiMatrix OValDef vCode cV kV)

/-- Arithmetic predicate asserting physical `OracleTapeMachine` solver `e` is total and sound
against `(OValDef, vCode, cV, kV)` on all normalized binary inputs `x`. -/
def tmBitLengthCorrect (OValDef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) :
    ArithmeticSemisentence 1 :=
  “e. ∀ x lx q, !WordNormalization.wordDef.val x → !WordNormalization.lengthDef.val lx x →
    !powerDef.val q ↑kV (lx + 2) →
    ((∃ t y ly xy lxy qxy,
        !(evalWordCodeDef OValDef).val (y + 1) 0 e x t ∧
        !WordNormalization.lengthDef.val ly y ∧ ly ≤ ↑cV * q ∧
        !pairWordHFSDef.val xy x y ∧ !WordNormalization.lengthDef.val lxy xy ∧
        !powerDef.val qxy ↑kV (lxy + 2) ∧
        !(evalOracleDef OValDef).val 2 0 ↑vCode xy (↑cV * qxy)) ∧
     ∀ t y ly xy lxy qxy r2,
        !(evalWordCodeDef OValDef).val (y + 1) 0 e x t →
        !WordNormalization.lengthDef.val ly y →
        !pairWordHFSDef.val xy x y → !WordNormalization.lengthDef.val lxy xy →
        !powerDef.val qxy ↑kV (lxy + 2) →
        !(evalOracleDef OValDef).val r2 0 ↑vCode xy (↑cV * qxy) →
        ly ≤ ↑cV * q ∧ r2 = 2)”

/-- Arithmetic sentence asserting physical two-tape verifier `vCode` halts on every normalized
pair `(x, y)` within `cV * (|pairWordHFS x y| + 2)^kV` transitions and only accepts witnesses
satisfying `|y| ≤ cV * (|x| + 2)^kV`. -/
def tmBitLengthVerifierClocked (OValDef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) :
    ArithmeticSentence :=
  “∀ x y lx ly xy lxy q qxy,
    !WordNormalization.wordDef.val x → !WordNormalization.wordDef.val y →
    !WordNormalization.lengthDef.val lx x → !WordNormalization.lengthDef.val ly y →
    !pairWordHFSDef.val xy x y → !WordNormalization.lengthDef.val lxy xy →
    !powerDef.val q ↑kV (lx + 2) → !powerDef.val qxy ↑kV (lxy + 2) →
    (¬!(evalOracleDef OValDef).val 0 0 ↑vCode xy (↑cV * qxy) ∧
     (!(evalOracleDef OValDef).val 2 0 ↑vCode xy (↑cV * qxy) → ly ≤ ↑cV * q))”

/-- `TMBitLengthTFNP_Q1`: whenever `Peano ⊢ tmBitLengthExists`, `Heyting` proves the existential
physical two-tape `OracleTapeMachine` solver certificate. -/
def TMBitLengthTFNP_Q1 (OValDef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) : Prop :=
  (Peano ⊢ tmBitLengthExists OValDef vCode cV kV) →
    (StandardRoot.Heyting ⊢ ∃¹ intuitionisticReading (tmBitLengthCert OValDef vCode cV kV))

/-- `TMBitLengthTFNP_Q2`: Markov stability in `Heyting` for the existential physical two-tape
`OracleTapeMachine` certificate. -/
def TMBitLengthTFNP_Q2 (OValDef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) : Prop :=
  StandardRoot.Heyting ⊢
    (∼∼(∃¹ intuitionisticReading (tmBitLengthCert OValDef vCode cV kV)) 🡒
      ∃¹ intuitionisticReading (tmBitLengthCert OValDef vCode cV kV))

/-- `TMBitLengthTFNP_Q3`: reflection extraction of a standard `Peano`-provable physical
two-tape `OracleTapeMachine` solver certificate from truth in `ℕ`. -/
def TMBitLengthTFNP_Q3 (OValDef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) : Prop :=
  (tmBitLengthExists OValDef vCode cV kV).Evalb (M := Nat) ![] →
    ∃ w : Nat, Peano ⊢ (tmBitLengthCert OValDef vCode cV kV)/[(↑w : ClosedTerm ℒₒᵣ)]

/-- `TMBitLengthTFNP_Q4`: existence of a uniform physical two-tape `OracleTapeMachine` code `U : Nat`
that `Peano` proves correct and conditionally polynomial-time whenever `tmBitLengthExists` holds. -/
def TMBitLengthTFNP_Q4 (OValDef : 𝚺ᴬ₁.Semisentence 3) (vCode cV kV : Nat) : Prop :=
  ∃ U : Nat,
    (Peano ⊢ (tmBitLengthCorrect OValDef vCode cV kV)/[(↑U : ClosedTerm ℒₒᵣ)]) ∧
    (Peano ⊢ (tmBitLengthExists OValDef vCode cV kV 🡒
      (tmBitLengthPolytime OValDef)/[(↑U : ClosedTerm ℒₒᵣ)]))

end PhysicalTMTFNPFormulas

section PhysicalTMTFNPEval
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]

private theorem ptm_collectPi1_eval_iff {n : Nat} (P : 𝚷ᴬ₁.Semisentence n) (v : Fin n → V) :
    (∀¹ (collectPi1 P.val)).Evalb v ↔ P.val.Evalb v := by
  have hs := Theory.Proof.sound (collectPi1_provable P.pi_prop) (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  simp [models_iff] at hs
  simpa [Semiformula.Evalb] using (hs v).symm

private theorem ptm_models_subst1_eval (φ : ArithmeticSemisentence 1) (e : Nat) :
    (V↓[ℒₒᵣ] ⊧ φ/[(↑e : ClosedTerm ℒₒᵣ)]) ↔ φ.Evalb ![(e : V)] := by
  simp [models_iff, Semiformula.eval_substs, Semiformula.Evalb, numeral_eq_natCast]

private theorem ptm_models_subst3_eval (φ : ArithmeticSemisentence 3) (a b c : Nat) :
    (V↓[ℒₒᵣ] ⊧ φ/[(↑a : ClosedTerm ℒₒᵣ), ↑b, ↑c]) ↔ φ.Evalb ![(a : V), (b : V), (c : V)] := by
  have hv : (Semiterm.val (M := V) ![] Empty.elim ∘
      ⇑(Rew.subst ![(↑a : ClosedTerm ℒₒᵣ), ↑b, ↑c]) ∘ Semiterm.bvar) =
      ![(a : V), (b : V), (c : V)] := by
    funext j; match j with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp [Function.comp_def, numeral_eq_natCast]
    | ⟨_ + 3, hj⟩ => exact absurd hj (Nat.not_lt_of_ge (Nat.le_add_left 3 _))
  simp only [models_iff, Rewriting.subst, Semiformula.eval_rew, hv, Empty.eq_elim, Semiformula.Evalb]

private theorem ptm_models_rawCert_subst (M : ArithmeticSemisentence 3) (e : Nat) :
    (V↓[ℒₒᵣ] ⊧ (rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)]) ↔ ∃ c k : V, M.Evalb ![k, c, (e : V)] := by
  simp only [models_iff, rawCert, Rewriting.subst, Semiformula.eval_ex, Semiformula.eval_rew, Empty.eq_elim]
  refine exists_congr fun c => exists_congr fun k =>
    iff_of_eq (congrArg₂ (Semiformula.Eval · · M) ?_ (funext fun x => Empty.elim x))
  funext j; match j with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ => simp [Function.comp_def, numeral_eq_natCast]
  | ⟨_ + 3, hj⟩ => exact absurd hj (Nat.not_lt_of_ge (Nat.le_add_left 3 _))

private theorem ptm_evalOracleDef_eval {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (z param e x t : V) :
    (evalOracleDef OValDef).val.Evalb ![z, param, e, x, t] ↔ z = evalOracle OVal hO param e x t := by
  ptm_fast_pa V
  exact evalOracleDef_eval OVal hO z param e x t

/-- Semantic evaluation of `tmBitLengthCert` in any `Peano` model `V`. -/
theorem tmBitLengthCert_evalV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (vCode cV kV : Nat) (w : V) :
    (tmBitLengthCert OValDef vCode cV kV).Evalb ![w] ↔
      ∀ x : V, Word x → ∃ y : V,
        evalWordCodeV OVal hO 0 (program w) x (coefficient w * power (lh x + 2) (exponent w)) = y + 1 ∧
        wlen y ≤ (cV : V) * power (lh x + 2) (kV : V) ∧
        evalOracle OVal hO 0 (vCode : V) (pairWordHFS x y)
          ((cV : V) * power (lh (pairWordHFS x y) + 2) (kV : V)) = 2 := by
  ptm_fast_pa V
  rw [tmBitLengthCert, ptm_collectPi1_eval_iff]
  have hev : (tmBitLengthCertPi OValDef vCode cV kV).val.Evalb ![w] ↔
      ∀ x e c k lx p q r1 : V, e = program w → c = coefficient w → k = exponent w →
        Word x → lx = wlen x → p = power (lx + 2) k → q = power (lx + 2) (kV : V) →
        r1 = evalWordCodeV OVal hO 0 e x (c * p) →
        r1 ≠ 0 ∧ ∀ y ly xy lxy qxy r2 : V, r1 = y + 1 → ly = wlen y → xy = pairWordHFS x y →
          lxy = wlen xy → qxy = power (lxy + 2) (kV : V) →
          r2 = evalOracle OVal hO 0 (vCode : V) xy ((cV : V) * qxy) → ly ≤ (cV : V) * q ∧ r2 = 2 := by
    ptm_evalb_simp [tmBitLengthCertPi, evalWordCodeDef_eval OVal hO, ptm_evalOracleDef_eval hO]
  rw [hev]; constructor
  · intro h x hx
    obtain ⟨hne, hv⟩ := h x _ _ _ _ _ _ _ rfl rfl rfl hx rfl rfl rfl rfl
    rw [length_of_word hx] at hne hv
    rcases zero_or_succ (evalWordCodeV OVal hO 0 (program w) x (coefficient w * power (lh x + 2) (exponent w))) with h0 | ⟨y, hy⟩
    · exact absurd h0 hne
    · obtain ⟨hlen, hr2⟩ := hv y (wlen y) (pairWordHFS x y) (wlen (pairWordHFS x y)) _ _ hy rfl rfl rfl rfl rfl
      rw [length_of_word (pairWordHFS_word x y)] at hr2
      exact ⟨y, hy, hlen, hr2⟩
  · rintro h x _ _ _ _ _ _ _ rfl rfl rfl hx rfl rfl rfl rfl
    rw [length_of_word hx]
    obtain ⟨y, hy, hlen, hv⟩ := h x hx
    refine ⟨by rw [hy]; exact ne_of_gt (add_pos_of_nonneg_of_pos (Arithmetic.zero_le y) Arithmetic.zero_lt_one),
      fun y' ly' xy' lxy' qxy' r2 hy' hly' hxy' hlxy' hqxy' hr2 => ?_⟩
    have hyEq : y' = y := (add_left_inj 1).mp (hy'.symm.trans hy)
    subst hyEq; subst hly'; subst hxy'; subst hlxy'; subst hqxy'; subst hr2
    rw [length_of_word (pairWordHFS_word x y')]
    exact ⟨hlen, hv⟩

/-- Semantic evaluation of `tmBitLengthRunsWithinMatrix` in any `Peano` model `V`. -/
theorem tmBitLengthRunsWithinMatrix_evalV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (k c e : V) :
    (tmBitLengthRunsWithinMatrix OValDef).Evalb ![k, c, e] ↔
      ∀ x : V, Word x → evalWordCodeV OVal hO 0 e x (c * power (lh x + 2) k) ≠ 0 := by
  ptm_fast_pa V
  rw [tmBitLengthRunsWithinMatrix, ptm_collectPi1_eval_iff]
  have hev : (tmBitLengthRunsWithinPi OValDef).val.Evalb ![k, c, e] ↔
      ∀ x lx p : V, Word x → lx = wlen x → p = power (lx + 2) k →
        (0 : V) ≠ evalWordCodeV OVal hO 0 e x (c * p) := by
    ptm_evalb_simp [tmBitLengthRunsWithinPi, evalWordCodeDef_eval OVal hO]
  rw [hev]; constructor
  · intro h x hx h0
    exact h x (wlen x) (power (lh x + 2) k) hx rfl (by rw [length_of_word hx]) h0.symm
  · rintro h x _ _ hx rfl rfl h0
    rw [length_of_word hx] at h0; exact h x hx h0.symm

/-- Semantic evaluation of `tmBitLengthPsiMatrix` in any `Peano` model `V`. -/
theorem tmBitLengthPsiMatrix_evalV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (vCode cV kV : Nat) (k c e : V) :
    (tmBitLengthPsiMatrix OValDef vCode cV kV).Evalb ![k, c, e] ↔
      ∀ x : V, Word x → ∃ y : V,
        evalWordCodeV OVal hO 0 e x (c * power (lh x + 2) k) = y + 1 ∧
        wlen y ≤ (cV : V) * power (lh x + 2) (kV : V) ∧
        evalOracle OVal hO 0 (vCode : V) (pairWordHFS x y)
          ((cV : V) * power (lh (pairWordHFS x y) + 2) (kV : V)) = 2 := by
  ptm_fast_pa V
  rw [tmBitLengthPsiMatrix, ptm_collectPi1_eval_iff]
  have hev : (tmBitLengthPsiPi OValDef vCode cV kV).val.Evalb ![k, c, e] ↔
      ∀ x lx p q r1 : V, Word x → lx = wlen x → p = power (lx + 2) k → q = power (lx + 2) (kV : V) →
        r1 = evalWordCodeV OVal hO 0 e x (c * p) →
        r1 ≠ 0 ∧ ∀ y ly xy lxy qxy r2 : V, r1 = y + 1 → ly = wlen y → xy = pairWordHFS x y →
          lxy = wlen xy → qxy = power (lxy + 2) (kV : V) →
          r2 = evalOracle OVal hO 0 (vCode : V) xy ((cV : V) * qxy) → ly ≤ (cV : V) * q ∧ r2 = 2 := by
    ptm_evalb_simp [tmBitLengthPsiPi, evalWordCodeDef_eval OVal hO, ptm_evalOracleDef_eval hO]
  rw [hev]; constructor
  · intro h x hx
    obtain ⟨hne, hv⟩ := h x _ _ _ _ hx rfl rfl rfl rfl
    rw [length_of_word hx] at hne hv
    rcases zero_or_succ (evalWordCodeV OVal hO 0 e x (c * power (lh x + 2) k)) with h0 | ⟨y, hy⟩
    · exact absurd h0 hne
    · obtain ⟨hlen, hr2⟩ := hv y (wlen y) (pairWordHFS x y) (wlen (pairWordHFS x y)) _ _ hy rfl rfl rfl rfl rfl
      rw [length_of_word (pairWordHFS_word x y)] at hr2
      exact ⟨y, hy, hlen, hr2⟩
  · rintro h x _ _ _ _ hx rfl rfl rfl rfl
    rw [length_of_word hx]
    obtain ⟨y, hy, hlen, hv⟩ := h x hx
    refine ⟨by rw [hy]; exact ne_of_gt (add_pos_of_nonneg_of_pos (Arithmetic.zero_le y) Arithmetic.zero_lt_one),
      fun y' ly' xy' lxy' qxy' r2 hy' hly' hxy' hlxy' hqxy' hr2 => ?_⟩
    have hyEq : y' = y := (add_left_inj 1).mp (hy'.symm.trans hy)
    subst hyEq; subst hly'; subst hxy'; subst hlxy'; subst hqxy'; subst hr2
    rw [length_of_word (pairWordHFS_word x y')]
    exact ⟨hlen, hv⟩

/-- Semantic evaluation of `tmBitLengthCorrect` in any `Peano` model `V`. -/
theorem tmBitLengthCorrect_evalV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (vCode cV kV : Nat) (e : V) :
    (tmBitLengthCorrect OValDef vCode cV kV).Evalb ![e] ↔
      ∀ x : V, Word x →
        (∃ t y : V,
          evalWordCodeV OVal hO 0 e x t = y + 1 ∧
          wlen y ≤ (cV : V) * power (lh x + 2) (kV : V) ∧
          evalOracle OVal hO 0 (vCode : V) (pairWordHFS x y)
            ((cV : V) * power (lh (pairWordHFS x y) + 2) (kV : V)) = 2) ∧
        (∀ t y : V, evalWordCodeV OVal hO 0 e x t = y + 1 →
          wlen y ≤ (cV : V) * power (lh x + 2) (kV : V) ∧
          evalOracle OVal hO 0 (vCode : V) (pairWordHFS x y)
            ((cV : V) * power (lh (pairWordHFS x y) + 2) (kV : V)) = 2) := by
  ptm_fast_pa V
  have hev : (tmBitLengthCorrect OValDef vCode cV kV).Evalb ![e] ↔
      ∀ x lx q : V, Word x → lx = wlen x → q = power (lx + 2) (kV : V) →
        (∃ t y ly xy lxy qxy : V,
          y + 1 = evalWordCodeV OVal hO 0 e x t ∧ ly = wlen y ∧ ly ≤ (cV : V) * q ∧
          xy = pairWordHFS x y ∧ lxy = wlen xy ∧ qxy = power (lxy + 2) (kV : V) ∧
          (2 : V) = evalOracle OVal hO 0 (vCode : V) xy ((cV : V) * qxy)) ∧
        (∀ t y ly xy lxy qxy r2 : V,
          y + 1 = evalWordCodeV OVal hO 0 e x t → ly = wlen y → xy = pairWordHFS x y →
          lxy = wlen xy → qxy = power (lxy + 2) (kV : V) →
          r2 = evalOracle OVal hO 0 (vCode : V) xy ((cV : V) * qxy) → ly ≤ (cV : V) * q ∧ r2 = 2) := by
    ptm_evalb_simp [tmBitLengthCorrect, evalWordCodeDef_eval OVal hO, ptm_evalOracleDef_eval hO]
  rw [hev]; constructor
  · intro h x hx
    obtain ⟨hEx, hAll⟩ := h x (wlen x) _ hx rfl rfl
    rw [length_of_word hx] at hEx hAll
    refine ⟨?_, fun t y hy => ?_⟩
    · obtain ⟨t, y, _, _, _, _, heq, rfl, hlen, rfl, rfl, rfl, h2⟩ := hEx
      rw [length_of_word (pairWordHFS_word x y)] at h2
      exact ⟨t, y, heq.symm, hlen, h2.symm⟩
    · have ha := hAll t y (wlen y) (pairWordHFS x y) (wlen (pairWordHFS x y)) _ _ hy.symm rfl rfl rfl rfl rfl
      rw [length_of_word (pairWordHFS_word x y)] at ha
      exact ha
  · rintro h x _ _ hx rfl rfl
    rw [length_of_word hx]
    obtain ⟨⟨t, y, heq, hlen, h2⟩, hAll⟩ := h x hx
    refine ⟨⟨t, y, wlen y, pairWordHFS x y, wlen (pairWordHFS x y), _, heq.symm, rfl, hlen,
      rfl, rfl, rfl, by rw [length_of_word (pairWordHFS_word x y)]; exact h2.symm⟩, ?_⟩
    rintro t' y' _ _ _ _ _ heq' rfl rfl rfl rfl rfl
    rw [length_of_word (pairWordHFS_word x y')]
    exact hAll t' y' heq'.symm

/-- Semantic evaluation of `tmBitLengthVerifierClocked` in any `Peano` model `V`. -/
theorem tmBitLengthVerifierClocked_evalV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (vCode cV kV : Nat) :
    (tmBitLengthVerifierClocked OValDef vCode cV kV).Evalb (M := V) ![] ↔
      ∀ x y : V, Word x → Word y →
        evalOracle OVal hO 0 (vCode : V) (pairWordHFS x y)
          ((cV : V) * power (lh (pairWordHFS x y) + 2) (kV : V)) ≠ 0 ∧
        (evalOracle OVal hO 0 (vCode : V) (pairWordHFS x y)
          ((cV : V) * power (lh (pairWordHFS x y) + 2) (kV : V)) = 2 →
          wlen y ≤ (cV : V) * power (lh x + 2) (kV : V)) := by
  ptm_fast_pa V
  have hev : (tmBitLengthVerifierClocked OValDef vCode cV kV).Evalb (M := V) ![] ↔
      ∀ x y lx ly xy lxy q qxy : V, Word x → Word y → lx = wlen x → ly = wlen y →
        xy = pairWordHFS x y → lxy = wlen xy → q = power (lx + 2) (kV : V) →
        qxy = power (lxy + 2) (kV : V) →
        ((0 : V) ≠ evalOracle OVal hO 0 (vCode : V) xy ((cV : V) * qxy) ∧
         ((2 : V) = evalOracle OVal hO 0 (vCode : V) xy ((cV : V) * qxy) → ly ≤ (cV : V) * q)) := by
    ptm_evalb_simp [tmBitLengthVerifierClocked, ptm_evalOracleDef_eval hO]
  rw [hev]; constructor
  · intro h x y hx hy
    have h1 := h x y (wlen x) (wlen y) (pairWordHFS x y) (wlen (pairWordHFS x y)) _ _
      hx hy rfl rfl rfl rfl rfl rfl
    rw [length_of_word hx, length_of_word (pairWordHFS_word x y)] at h1
    exact ⟨Ne.symm h1.1, fun h2 => h1.2 h2.symm⟩
  · rintro h x y _ _ _ _ _ _ hx hy rfl rfl rfl rfl rfl rfl
    rw [length_of_word hx, length_of_word (pairWordHFS_word x y)]
    obtain ⟨h0, h2⟩ := h x y hx hy
    exact ⟨Ne.symm h0, fun heq => h2 heq.symm⟩

/-- Semantic evaluation of `tmBitLengthSearchTotal` in any `Peano` model `V`. -/
theorem tmBitLengthSearchTotal_evalV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (vCode cV kV : Nat) :
    (tmBitLengthSearchTotal OValDef vCode cV kV).Evalb (M := V) ![] ↔
      ∀ x : V, Word x → ∃ y : V, Word y ∧
        wlen y ≤ (cV : V) * power (lh x + 2) (kV : V) ∧
        evalOracle OVal hO 0 (vCode : V) (pairWordHFS x y)
          ((cV : V) * power (lh (pairWordHFS x y) + 2) (kV : V)) = 2 := by
  ptm_fast_pa V
  have hev : (tmBitLengthSearchTotal OValDef vCode cV kV).Evalb (M := V) ![] ↔
      ∀ x : V, Word x → ∃ y lx ly q xy lxy qxy : V,
        Word y ∧ lx = wlen x ∧ ly = wlen y ∧ q = power (lx + 2) (kV : V) ∧
        ly ≤ (cV : V) * q ∧ xy = pairWordHFS x y ∧ lxy = wlen xy ∧
        qxy = power (lxy + 2) (kV : V) ∧
        (2 : V) = evalOracle OVal hO 0 (vCode : V) xy ((cV : V) * qxy) := by
    ptm_evalb_simp [tmBitLengthSearchTotal, ptm_evalOracleDef_eval hO]
  rw [hev]; constructor
  · intro h x hx
    obtain ⟨y, _, _, _, _, _, _, hy, rfl, rfl, rfl, hlen, rfl, rfl, rfl, h2⟩ := h x hx
    rw [length_of_word hx] at hlen
    rw [length_of_word (pairWordHFS_word x y)] at h2
    exact ⟨y, hy, hlen, h2.symm⟩
  · intro h x hx
    obtain ⟨y, hy, hlen, h2⟩ := h x hx
    exact ⟨y, wlen x, wlen y, power (wlen x + 2) (kV : V), pairWordHFS x y,
      wlen (pairWordHFS x y), power (wlen (pairWordHFS x y) + 2) (kV : V),
      hy, rfl, rfl, rfl, by rwa [length_of_word hx], rfl, rfl, rfl,
      by rw [length_of_word (pairWordHFS_word x y)]; exact h2.symm⟩

private theorem ptm_verifier_output_eq_of_clocked {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {e x tClk s : V}
    (hClk : evalOracle OVal hO 0 e x tClk ≠ 0) (hAcc : evalOracle OVal hO 0 e x s = 2) :
    evalOracle OVal hO 0 e x tClk = 2 := by
  ptm_fast_pa V
  rcases le_total s tClk with hle | hle
  · exact (evalOracle_mono OVal hO hle (by rw [hAcc]; norm_num)).trans hAcc
  · have hm := evalOracle_mono OVal hO hle hClk
    rw [hAcc] at hm; exact hm.symm

private theorem ptm_lh_pairWordHFS {x y : V} (hx : Word x) (hy : Word y) :
    lh (pairWordHFS x y) = 2 * lh x + lh y + 1 := by
  ptm_fast_pa V
  unfold pairWordHFS
  rw [concatWord_lh, length_of_word (concatWord_word _ _), concatWord_lh,
    length_of_word (testWord_word _ _), testWord_length, length_of_word hx, length_of_word hy]
  rw [show (2 : V) * lh x = lh x + lh x by rw [two_mul]]; ac_rfl

private theorem ptm_levin_clock_bound (vCode cV kV : Nat) (e0 c0 k0 x y : V)
    (hx : Word x) (hy : Word y) (hyLen : wlen y ≤ (cV : V) * power (lh x + 2) (kV : V)) :
    (uTMTFNPConst vCode : V) *
      power (e0 + c0 * power (lh x + 2) k0 +
        (cV : V) * power (lh (pairWordHFS x y) + 2) (kV : V) + lh x + 2) (uTMTFNPExp : V) ≤
      ((uTMTFNPConst vCode : V) *
        power (e0 + c0 + (cV : V) * power ((cV : V) + 3) (kV : V) + 3) (uTMTFNPExp : V)) *
      power (lh x + 2) ((k0 + (kV : V) * ((kV : V) + 1) + 1) * (uTMTFNPExp : V)) := by
  ptm_fast_pa V
  let kM : V := k0 + (kV : V) * ((kV : V) + 1) + 1
  let A : V := e0 + c0 + (cV : V) * power ((cV : V) + 3) (kV : V) + 3
  have hx1 : (1 : V) ≤ lh x + 2 := le_trans (by norm_num) le_add_self
  have hp1 : (1 : V) ≤ power (lh x + 2) kM := one_le_power hx1 kM
  have hpk0 : power (lh x + 2) k0 ≤ power (lh x + 2) kM :=
    power_exp_mono hx1 (le_trans le_self_add le_self_add)
  have hpx1 : lh x + 2 ≤ power (lh x + 2) kM := by
    calc lh x + 2 = power (lh x + 2) 1 := (power_one _).symm
      _ ≤ power (lh x + 2) kM := power_exp_mono hx1 le_add_self
  have hPairLe : lh (pairWordHFS x y) + 2 ≤ ((cV : V) + 3) * power (lh x + 2) ((kV : V) + 1) := by
    rw [ptm_lh_pairWordHFS hx hy]
    rw [length_of_word hy] at hyLen
    have hpkv1 : (1 : V) ≤ power (lh x + 2) (kV : V) := one_le_power hx1 _
    have hpkv_le : power (lh x + 2) (kV : V) ≤ power (lh x + 2) ((kV : V) + 1) :=
      power_exp_mono hx1 le_self_add
    have hlin_le : lh x + 2 ≤ power (lh x + 2) ((kV : V) + 1) := by
      calc lh x + 2 = power (lh x + 2) 1 := (power_one _).symm
        _ ≤ power (lh x + 2) ((kV : V) + 1) := power_exp_mono hx1 le_add_self
    calc 2 * lh x + lh y + 1 + 2
        ≤ 2 * (lh x + 2) + (cV : V) * power (lh x + 2) (kV : V) + 1 := by
          rw [mul_add]
          calc 2 * lh x + lh y + 1 + 2
              ≤ 2 * lh x + (cV : V) * power (lh x + 2) (kV : V) + 1 + 2 :=
                add_le_add_left (add_le_add_left (add_le_add_right hyLen _) 1) 2
            _ ≤ 2 * lh x + 2 * 2 + (cV : V) * power (lh x + 2) (kV : V) + 1 := by
                have h35 : (1 : V) + 2 ≤ 2 * 2 + 1 := by norm_num
                calc _ = (2 * lh x + (cV : V) * power (lh x + 2) (kV : V)) + (1 + 2) := by ac_rfl
                  _ ≤ (2 * lh x + (cV : V) * power (lh x + 2) (kV : V)) + (2 * 2 + 1) :=
                        add_le_add_right h35 _
                  _ = _ := by ac_rfl
      _ ≤ 2 * power (lh x + 2) ((kV : V) + 1) + (cV : V) * power (lh x + 2) ((kV : V) + 1) +
          power (lh x + 2) ((kV : V) + 1) :=
          add_le_add (add_le_add (Arithmetic.mul_le_mul_left hlin_le) (Arithmetic.mul_le_mul_left hpkv_le))
            (hpkv1.trans hpkv_le)
      _ = ((cV : V) + 3) * power (lh x + 2) ((kV : V) + 1) := by
          rw [show (3 : V) = 2 + 1 by norm_num, add_mul, add_mul, one_mul]; ac_rfl
  have htVLe : (cV : V) * power (lh (pairWordHFS x y) + 2) (kV : V) ≤
      ((cV : V) * power ((cV : V) + 3) (kV : V)) * power (lh x + 2) kM := by
    have hp := power_base_mono hPairLe (kV : V)
    rw [mul_power, ← power_mul] at hp
    have hExpLe : ((kV : V) + 1) * (kV : V) ≤ kM := by
      dsimp only [kM]; rw [mul_comm]; exact le_trans le_add_self le_self_add
    calc (cV : V) * power (lh (pairWordHFS x y) + 2) (kV : V)
        ≤ (cV : V) * (power ((cV : V) + 3) (kV : V) * power (lh x + 2) (((kV : V) + 1) * (kV : V))) :=
          Arithmetic.mul_le_mul_left hp
      _ = ((cV : V) * power ((cV : V) + 3) (kV : V)) * power (lh x + 2) (((kV : V) + 1) * (kV : V)) :=
          (mul_assoc _ _ _).symm
      _ ≤ ((cV : V) * power ((cV : V) + 3) (kV : V)) * power (lh x + 2) kM :=
          Arithmetic.mul_le_mul_left (power_exp_mono hx1 hExpLe)
  have hBase : e0 + c0 * power (lh x + 2) k0 +
      (cV : V) * power (lh (pairWordHFS x y) + 2) (kV : V) + lh x + 2 ≤ A * power (lh x + 2) kM := by
    calc e0 + c0 * power (lh x + 2) k0 + (cV : V) * power (lh (pairWordHFS x y) + 2) (kV : V) + lh x + 2
        = e0 * 1 + c0 * power (lh x + 2) k0 + (cV : V) * power (lh (pairWordHFS x y) + 2) (kV : V) + (lh x + 2) := by
          rw [mul_one]; ac_rfl
      _ ≤ e0 * power (lh x + 2) kM + c0 * power (lh x + 2) kM +
          ((cV : V) * power ((cV : V) + 3) (kV : V)) * power (lh x + 2) kM +
          3 * power (lh x + 2) kM := by
          have h3 : lh x + 2 ≤ 3 * power (lh x + 2) kM :=
            hpx1.trans (by rw [show (3 : V) = 1 + 2 by norm_num, add_mul, one_mul]; exact le_self_add)
          exact add_le_add (add_le_add (add_le_add (Arithmetic.mul_le_mul_left hp1)
            (Arithmetic.mul_le_mul_left hpk0)) htVLe) h3
      _ = A * power (lh x + 2) kM := by dsimp only [A]; rw [add_mul, add_mul, add_mul]
  have hPow := power_base_mono hBase (uTMTFNPExp : V)
  rw [mul_power, ← power_mul] at hPow
  calc (uTMTFNPConst vCode : V) * power _ (uTMTFNPExp : V)
      ≤ (uTMTFNPConst vCode : V) * (power A (uTMTFNPExp : V) * power (lh x + 2) (kM * (uTMTFNPExp : V))) :=
        Arithmetic.mul_le_mul_left hPow
    _ = ((uTMTFNPConst vCode : V) * power A (uTMTFNPExp : V)) * power (lh x + 2) (kM * (uTMTFNPExp : V)) :=
        (mul_assoc _ _ _).symm

end PhysicalTMTFNPEval

section PhysicalTMTFNPTheorems

/-- Unconditional `Peano` correctness of the physical two-tape universal Levin solver
`uTMTFNPCode vCode` for any `Peano`-provably clocked and total physical `TFNP^O` verifier. -/
theorem pa_tm_uTMTFNP_correct (OValDef : 𝚺ᴬ₁.Semisentence 3)
    (hO : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano],
      ∃ OVal : M → M → M, 𝚺ᴬ₁-Function₂ OVal via OValDef)
    (vCode cV kV : Nat)
    (hClk : Peano ⊢ tmBitLengthVerifierClocked OValDef vCode cV kV)
    (hTot : Peano ⊢ tmBitLengthSearchTotal OValDef vCode cV kV) :
    Peano ⊢ (tmBitLengthCorrect OValDef vCode cV kV)/[(↑(uTMTFNPCode vCode) : ClosedTerm ℒₒᵣ)] := by
  apply complete.{0} Peano _; intro M _ _
  obtain ⟨OVal, hOM⟩ := hO M
  have hClkM := (tmBitLengthVerifierClocked_evalV hOM vCode cV kV).mp
    (by simpa [models_iff] using Theory.Proof.sound hClk (inferInstance : M↓[ℒₒᵣ] ⊧* Peano))
  have hTotM := (tmBitLengthSearchTotal_evalV hOM vCode cV kV).mp
    (by simpa [models_iff] using Theory.Proof.sound hTot (inferInstance : M↓[ℒₒᵣ] ⊧* Peano))
  rw [ptm_models_subst1_eval, tmBitLengthCorrect_evalV hOM]
  intro x hx; constructor
  · obtain ⟨y0, hy0, _, hv0⟩ := hTotM x hx
    obtain ⟨t, y, s, hyW, hEval, hVer⟩ := uTMTFNP_halts_of_witnessV hOM vCode hx hy0 hv0
    have hv2 := ptm_verifier_output_eq_of_clocked hOM (hClkM x y hx hyW).1 hVer
    exact ⟨t, y, hEval, (hClkM x y hx hyW).2 hv2, hv2⟩
  · intro t y hEval
    obtain ⟨hyW, s, hVer⟩ := uTMTFNP_soundV hOM vCode hx hEval
    have hv2 := ptm_verifier_output_eq_of_clocked hOM (hClkM x y hx hyW).1 hVer
    exact ⟨(hClkM x y hx hyW).2 hv2, hv2⟩

/-- Unconditional `Peano` conditional polynomial-time theorem for `uTMTFNPCode vCode`: in every
model of `Peano` where ANY physical two-tape polynomial-time solver exists, `uTMTFNPCode vCode`
runs in model polynomial bit-length time `C' * (|x| + 2)^{K'}`. -/
theorem pa_tm_uTMTFNP_conditional_polytime (OValDef : 𝚺ᴬ₁.Semisentence 3)
    (hO : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano],
      ∃ OVal : M → M → M, 𝚺ᴬ₁-Function₂ OVal via OValDef)
    (vCode cV kV : Nat) :
    Peano ⊢ tmBitLengthExists OValDef vCode cV kV 🡒
      (tmBitLengthPolytime OValDef)/[(↑(uTMTFNPCode vCode) : ClosedTerm ℒₒᵣ)] := by
  apply complete.{0} Peano _; intro M _ _
  ptm_fast_pa M
  obtain ⟨OVal, hOM⟩ := hO M
  simp only [models_iff, LogicalConnective.HomClass.map_imply, LogicalConnective.Prop.arrow_eq]
  intro hEx
  simp only [tmBitLengthExists, Semiformula.eval_ex] at hEx
  obtain ⟨w, hw⟩ := hEx
  rw [← models_iff]
  have hw' := (tmBitLengthCert_evalV hOM vCode cV kV w).mp hw
  let e0 := program w; let c0 := coefficient w; let k0 := exponent w
  rw [tmBitLengthPolytime, ptm_models_rawCert_subst]
  refine ⟨(uTMTFNPConst vCode : M) *
      power (e0 + c0 + (cV : M) * power ((cV : M) + 3) (kV : M) + 3) (uTMTFNPExp : M),
    (k0 + (kV : M) * ((kV : M) + 1) + 1) * (uTMTFNPExp : M),
    (tmBitLengthRunsWithinMatrix_evalV hOM _ _ _).mpr fun x hx => ?_⟩
  obtain ⟨y0, he0, hyLen, hv0⟩ := hw' x hx
  have hy0W : Word y0 := by
    dsimp only [evalWordCodeV] at he0
    split_ifs at he0 with h2
    · rw [← (add_left_inj 1).mp he0]; exact readWorkWord_word _
    · exact False.elim (ne_of_lt (add_pos_of_nonneg_of_pos (Arithmetic.zero_le y0) Arithmetic.zero_lt_one) he0)
  obtain ⟨t, y, _, ht, _, hEval, _⟩ := uTMTFNP_halts_of_solverV hOM vCode hx he0 hv0
  have hle := ht.trans (ptm_levin_clock_bound vCode cV kV e0 c0 k0 x y0 hx hy0W hyLen)
  have hmono := evalWordCodeV_mono OVal hOM hle hEval
  rw [hmono]; exact ne_of_gt (add_pos_of_nonneg_of_pos (Arithmetic.zero_le y) Arithmetic.zero_lt_one)

/-- **Unconditional Physical `OracleTapeMachine` Universal `Q4` Theorem:**
For any physical two-tape `TFNP^O` specification `(OValDef, vCode, cV, kV)` whose verifier clock,
witness-length bound, and bounded-length totality are provable in `Peano`, `TMBitLengthTFNP_Q4`
holds unconditionally via `uTMTFNPCode vCode`. -/
theorem tm_bitLength_tfnp_q4_unconditional (OValDef : 𝚺ᴬ₁.Semisentence 3)
    (hO : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano],
      ∃ OVal : M → M → M, 𝚺ᴬ₁-Function₂ OVal via OValDef)
    (vCode cV kV : Nat)
    (hClk : Peano ⊢ tmBitLengthVerifierClocked OValDef vCode cV kV)
    (hTot : Peano ⊢ tmBitLengthSearchTotal OValDef vCode cV kV) :
    TMBitLengthTFNP_Q4 OValDef vCode cV kV :=
  ⟨uTMTFNPCode vCode,
    pa_tm_uTMTFNP_correct OValDef hO vCode cV kV hClk hTot,
    pa_tm_uTMTFNP_conditional_polytime OValDef hO vCode cV kV⟩

/-- Equivalence `(tmBitLengthCorrect ∧ tmBitLengthPolytime) ↔ tmBitLengthPsi` in `Peano`. -/
theorem pa_tm_correct_and_polytime_iff_psi (OValDef : 𝚺ᴬ₁.Semisentence 3)
    (hO : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano],
      ∃ OVal : M → M → M, 𝚺ᴬ₁-Function₂ OVal via OValDef)
    (vCode cV kV U : Nat) :
    Peano ⊢ (((tmBitLengthCorrect OValDef vCode cV kV)/[(↑U : ClosedTerm ℒₒᵣ)] ⋏
      (tmBitLengthPolytime OValDef)/[(↑U : ClosedTerm ℒₒᵣ)]) 🡘
      (tmBitLengthPsi OValDef vCode cV kV)/[(↑U : ClosedTerm ℒₒᵣ)]) := by
  apply complete.{0} Peano _; intro M _ _
  ptm_fast_pa M
  obtain ⟨OVal, hOM⟩ := hO M
  simp only [models_iff, LogicalConnective.HomClass.map_iff, LogicalConnective.HomClass.map_and,
    LogicalConnective.Prop.iff_eq, LogicalConnective.Prop.and_eq]
  simp only [← models_iff]
  rw [ptm_models_subst1_eval, tmBitLengthCorrect_evalV hOM,
    tmBitLengthPolytime, ptm_models_rawCert_subst, tmBitLengthPsi, ptm_models_rawCert_subst]
  constructor
  · rintro ⟨hCorr, c, k, hRun⟩
    have hRun' := (tmBitLengthRunsWithinMatrix_evalV hOM k c (U : M)).mp hRun
    refine ⟨c, k, (tmBitLengthPsiMatrix_evalV hOM vCode cV kV k c (U : M)).mpr fun x hx => ?_⟩
    rcases zero_or_succ (evalWordCodeV OVal hOM 0 (U : M) x (c * power (lh x + 2) k)) with h0 | ⟨y, hy⟩
    · exact absurd h0 (hRun' x hx)
    · obtain ⟨hlen, hv⟩ := (hCorr x hx).2 _ y hy
      exact ⟨y, hy, hlen, hv⟩
  · rintro ⟨c, k, hPsi⟩
    have hPsi' := (tmBitLengthPsiMatrix_evalV hOM vCode cV kV k c (U : M)).mp hPsi
    refine ⟨fun x hx => ?_, c, k, (tmBitLengthRunsWithinMatrix_evalV hOM k c (U : M)).mpr fun x hx => ?_⟩
    · obtain ⟨y, hy, hlen, hv⟩ := hPsi' x hx
      refine ⟨⟨c * power (lh x + 2) k, y, hy, hlen, hv⟩, fun t y' hy' => ?_⟩
      have hEq : y' = y := evalWordCodeV_unique hOM hy' hy
      rw [hEq]; exact ⟨hlen, hv⟩
    · obtain ⟨y, hy, _, _⟩ := hPsi' x hx
      rw [hy]; exact ne_of_gt (add_pos_of_nonneg_of_pos (Arithmetic.zero_le y) Arithmetic.zero_lt_one)

/-- Combined `Peano` implication `tmBitLengthExists → tmBitLengthPsi/[↑(uTMTFNPCode vCode)]`. -/
theorem pa_tm_uTMTFNP_conditional_psi (OValDef : 𝚺ᴬ₁.Semisentence 3)
    (hO : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano],
      ∃ OVal : M → M → M, 𝚺ᴬ₁-Function₂ OVal via OValDef)
    (vCode cV kV : Nat)
    (hClk : Peano ⊢ tmBitLengthVerifierClocked OValDef vCode cV kV)
    (hTot : Peano ⊢ tmBitLengthSearchTotal OValDef vCode cV kV) :
    Peano ⊢ tmBitLengthExists OValDef vCode cV kV 🡒
      (tmBitLengthPsi OValDef vCode cV kV)/[(↑(uTMTFNPCode vCode) : ClosedTerm ℒₒᵣ)] :=
  Entailment.C_trans
    (Entailment.CK_of_C_of_C
      (Entailment.C_of_conseq (pa_tm_uTMTFNP_correct OValDef hO vCode cV kV hClk hTot))
      (pa_tm_uTMTFNP_conditional_polytime OValDef hO vCode cV kV))
    (Entailment.C_of_E_mp (pa_tm_correct_and_polytime_iff_psi OValDef hO vCode cV kV (uTMTFNPCode vCode)))

private theorem ptm_heyting_rawCert_of_pa_clock (M : ArithmeticSemisentence 3) (hM : PrenexBounded M)
    (e c k : Nat) (hp : Peano ⊢ M/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑e]) :
    StandardRoot.Heyting ⊢ intuitionisticReading ((rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)]) := by
  have hcl (ω : Rew ℒₒᵣ Empty 0 Empty 0) (u : ClosedTerm ℒₒᵣ) : ω u = u := by
    rw [show ω = Rew.id by ext x; exact Fin.elim0 x; exact Empty.elim x]; simp
  have hrew : Rew.subst ![(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑e] =
      (Rew.subst ![(↑k : ClosedTerm ℒₒᵣ)]).comp
        ((Rew.subst ![(↑c : ClosedTerm ℒₒᵣ)]).q.comp (Rew.subst ![(↑e : ClosedTerm ℒₒᵣ)]).q.q) := by
    ext j
    · rcases j with ⟨_ | _ | _ | _, hj⟩
      · rfl
      · exact (hcl ((Rew.subst ![(↑k : ClosedTerm ℒₒᵣ)]).comp Rew.bShift) ↑c).symm
      · exact (hcl (((Rew.subst ![(↑k : ClosedTerm ℒₒᵣ)]).comp (Rew.subst ![(↑c : ClosedTerm ℒₒᵣ)]).q).comp
          (Rew.bShift.comp Rew.bShift)) ↑e).symm
      · omega
    · exact Empty.elim j
  obtain ⟨d⟩ : StandardRoot.Heyting ⊢ (intuitionisticReading M ⇜ ![(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑e]) := by
    simpa only [Rewriting.subst, reading_rew] using (reading_provable_iff_pa _ (hM.rew _)).mpr hp
  let N : Semisentenceᵢ ℒₒᵣ 2 := (Rew.subst ![(↑e : ClosedTerm ℒₒᵣ)]).q.q ▹ intuitionisticReading M
  let N1 : Semisentenceᵢ ℒₒᵣ 1 := (Rew.subst ![(↑c : ClosedTerm ℒₒᵣ)]).q ▹ N
  have d1 : StandardRoot.Heyting.Proof (N1/[(↑k : ClosedTerm ℒₒᵣ)]) := by
    simpa only [N1, N, Rewriting.subst, ← TransitiveRewriting.comp_app, ← hrew] using d
  have d2 : StandardRoot.Heyting.Proof ((∃¹ N)/[(↑c : ClosedTerm ℒₒᵣ)]) := by
    simpa only [N1, Rewriting.subst, Rewriting.app_exs] using
      PNP.NegativeCertificates.existsIntro N1 (↑k : ClosedTerm ℒₒᵣ) d1
  have d3 : StandardRoot.Heyting.Proof (∃¹ (∃¹ N)) :=
    PNP.NegativeCertificates.existsIntro (∃¹ N) (↑c : ClosedTerm ℒₒᵣ) d2
  exact ⟨by simpa only [N, rawCert, Rewriting.subst, Rewriting.app_exs,
    reading_rew, intuitionisticReading] using d3⟩

private theorem ptm_pow_natCast {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano] (a : V) (n : Nat) :
    power a (n : V) = power a (n : V) := rfl

private theorem ptm_nat_pow_eq_power {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano] (a b : Nat) :
    ((a ^ b : Nat) : V) = power (a : V) (b : V) := by
  ptm_fast_pa V
  induction b with
  | zero => simp
  | succ m ih =>
    rw [Nat.pow_succ, Nat.cast_mul, ih, Nat.cast_add, Nat.cast_one, power_succ, mul_comm]

/-- **Physical `TMBitLengthTFNP_Q1` Clock-Extraction Equivalence:**
Whenever `Peano ⊢ tmBitLengthExists`, `TMBitLengthTFNP_Q1` holds iff `Peano` certifies a standard
bit-length polynomial clock `(c, k)` for `uTMTFNPCode vCode`, iff `Peano` certifies `(c, k)` for
`tmBitLengthPsiMatrix`, iff `Heyting` proves `intuitionisticReading (tmBitLengthPsi/[uTMTFNPCode])`. -/
theorem tm_bitLength_tfnp_q1_iff_clock_extraction (OValDef : 𝚺ᴬ₁.Semisentence 3)
    (hO : ∀ (M : Type) [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano],
      ∃ OVal : M → M → M, 𝚺ᴬ₁-Function₂ OVal via OValDef)
    (vCode cV kV : Nat)
    (hClk : Peano ⊢ tmBitLengthVerifierClocked OValDef vCode cV kV)
    (hTot : Peano ⊢ tmBitLengthSearchTotal OValDef vCode cV kV)
    (hEx : Peano ⊢ tmBitLengthExists OValDef vCode cV kV) :
    (TMBitLengthTFNP_Q1 OValDef vCode cV kV ↔
      ∃ c k : Nat, Peano ⊢ (tmBitLengthRunsWithinMatrix OValDef)/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑(uTMTFNPCode vCode)]) ∧
    (TMBitLengthTFNP_Q1 OValDef vCode cV kV ↔
      ∃ c k : Nat, Peano ⊢ (tmBitLengthPsiMatrix OValDef vCode cV kV)/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑(uTMTFNPCode vCode)]) ∧
    (TMBitLengthTFNP_Q1 OValDef vCode cV kV ↔
      StandardRoot.Heyting ⊢ intuitionisticReading
        ((tmBitLengthPsi OValDef vCode cV kV)/[(↑(uTMTFNPCode vCode) : ClosedTerm ℒₒᵣ)])) := by
  have hQ1Cert : TMBitLengthTFNP_Q1 OValDef vCode cV kV ↔
      ∃ w : Nat, Peano ⊢ (tmBitLengthCert OValDef vCode cV kV)/[(↑w : ClosedTerm ℒₒᵣ)] :=
    ⟨fun h1 => (existential_iff_pa_certificate _ (tmBitLengthCert_supported OValDef vCode cV kV)).mp (h1 hEx),
     fun hw _ => (existential_iff_pa_certificate _ (tmBitLengthCert_supported OValDef vCode cV kV)).mpr hw⟩
  have hCorr := pa_tm_uTMTFNP_correct OValDef hO vCode cV kV hClk hTot
  have hClockToPsi : ∀ c k : Nat,
      (Peano ⊢ (tmBitLengthRunsWithinMatrix OValDef)/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑(uTMTFNPCode vCode)]) →
      Peano ⊢ (tmBitLengthPsiMatrix OValDef vCode cV kV)/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑(uTMTFNPCode vCode)] := by
    intro c k hRun
    apply complete.{0} Peano _; intro M _ _
    obtain ⟨OVal, hOM⟩ := hO M
    have hRunM := (tmBitLengthRunsWithinMatrix_evalV hOM (k : M) (c : M) (uTMTFNPCode vCode : M)).mp
      ((ptm_models_subst3_eval _ k c (uTMTFNPCode vCode)).mp
        (Theory.Proof.sound hRun (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)))
    have hCorrM := (tmBitLengthCorrect_evalV hOM vCode cV kV (uTMTFNPCode vCode : M)).mp
      ((ptm_models_subst1_eval _ (uTMTFNPCode vCode)).mp
        (Theory.Proof.sound hCorr (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)))
    rw [ptm_models_subst3_eval, tmBitLengthPsiMatrix_evalV hOM]
    intro x hx
    rcases zero_or_succ (evalWordCodeV OVal hOM 0 (uTMTFNPCode vCode : M) x ((c : M) * power (lh x + 2) (k : M))) with h0 | ⟨y, hy⟩
    · exact absurd h0 (hRunM x hx)
    · obtain ⟨hlen, hv⟩ := (hCorrM x hx).2 _ y hy
      exact ⟨y, hy, hlen, hv⟩
  have hPsiToCert : ∀ c k : Nat,
      (Peano ⊢ (tmBitLengthPsiMatrix OValDef vCode cV kV)/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑(uTMTFNPCode vCode)]) →
      ∃ w : Nat, Peano ⊢ (tmBitLengthCert OValDef vCode cV kV)/[(↑w : ClosedTerm ℒₒᵣ)] := by
    intro c k hPsi
    let w := PNP.CodedClockedFamily.index (uTMTFNPCode vCode) c k
    refine ⟨w, complete.{0} Peano _ fun M _ _ => ?_⟩
    obtain ⟨OVal, hOM⟩ := hO M
    have hPsiM := (tmBitLengthPsiMatrix_evalV hOM vCode cV kV (k : M) (c : M) (uTMTFNPCode vCode : M)).mp
      ((ptm_models_subst3_eval _ k c (uTMTFNPCode vCode)).mp
        (Theory.Proof.sound hPsi (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)))
    have hwEq : (w : M) = pack (uTMTFNPCode vCode : M) (c : M) (k : M) := by
      simp [w, PNP.CodedClockedFamily.index, pack, pair_natCast]
    rw [ptm_models_subst1_eval, tmBitLengthCert_evalV hOM, hwEq]
    simpa using hPsiM
  have hCertToClock : (∃ w : Nat, Peano ⊢ (tmBitLengthCert OValDef vCode cV kV)/[(↑w : ClosedTerm ℒₒᵣ)]) →
      ∃ c k : Nat, Peano ⊢ (tmBitLengthRunsWithinMatrix OValDef)/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑(uTMTFNPCode vCode)] := by
    rintro ⟨w, hw⟩
    let e0 := w.unpair.1; let c0 := w.unpair.2.unpair.1; let k0 := w.unpair.2.unpair.2
    let C := uTMTFNPConst vCode * (e0 + c0 + cV * (cV + 3) ^ kV + 3) ^ uTMTFNPExp
    let K := (k0 + kV * (kV + 1) + 1) * uTMTFNPExp
    refine ⟨C, K, complete.{0} Peano _ fun M _ _ => ?_⟩
    ptm_fast_pa M
    obtain ⟨OVal, hOM⟩ := hO M
    have hwM := (tmBitLengthCert_evalV hOM vCode cV kV (w : M)).mp
      ((ptm_models_subst1_eval _ w).mp (Theory.Proof.sound hw (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)))
    have hwEq : (w : M) = pack (e0 : M) (c0 : M) (k0 : M) := by
      have hn : w = Nat.pair e0 (Nat.pair c0 k0) := by
        dsimp only [e0, c0, k0]; rw [Nat.pair_unpair (w.unpair.2), Nat.pair_unpair w]
      rw [hn, pack, pair_natCast, pair_natCast]
    rw [hwEq, program_pack, coefficient_pack, exponent_pack] at hwM
    rw [ptm_models_subst3_eval, tmBitLengthRunsWithinMatrix_evalV hOM]
    intro x hx
    obtain ⟨y0, he0, hyLen, hv0⟩ := hwM x hx
    have hy0W : Word y0 := by
      unfold evalWordCodeV at he0; dsimp only at he0
      by_cases h2 : observeOracle (e0 : M) (π₁ (execOracle OVal hOM 0 (e0 : M) x ((c0 : M) * power (lh x + 2) (k0 : M)))) = 2
      · simp only [h2, ↓reduceIte] at he0
        rw [← (add_left_inj 1).mp he0]; exact readWorkWord_word _
      · simp only [h2, ↓reduceIte] at he0
        exact False.elim (ne_of_lt (add_pos_of_nonneg_of_pos (Arithmetic.zero_le y0) Arithmetic.zero_lt_one) he0)
    obtain ⟨t, y, _, ht, _, hEval, _⟩ := uTMTFNP_halts_of_solverV hOM vCode hx he0 hv0
    have hCeq : (C : M) = (uTMTFNPConst vCode : M) *
        power ((e0 : M) + (c0 : M) + (cV : M) * power ((cV : M) + 3) (kV : M) + 3) (uTMTFNPExp : M) := by
      dsimp only [C]
      rw [Nat.cast_mul, ptm_nat_pow_eq_power]
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ptm_nat_pow_eq_power]
    have hKeq : (K : M) = ((k0 : M) + (kV : M) * ((kV : M) + 1) + 1) * (uTMTFNPExp : M) := by
      simp only [K, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    rw [hCeq, hKeq]
    have hmono := evalWordCodeV_mono OVal hOM
      (ht.trans (ptm_levin_clock_bound vCode cV kV (e0 : M) (c0 : M) (k0 : M) x y0 hx hy0W hyLen)) hEval
    rw [hmono]; exact ne_of_gt (add_pos_of_nonneg_of_pos (Arithmetic.zero_le y) Arithmetic.zero_lt_one)
  have h1 : TMBitLengthTFNP_Q1 OValDef vCode cV kV ↔
      ∃ c k : Nat, Peano ⊢ (tmBitLengthRunsWithinMatrix OValDef)/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑(uTMTFNPCode vCode)] :=
    hQ1Cert.trans ⟨hCertToClock, fun ⟨c, k, h⟩ => hPsiToCert c k (hClockToPsi c k h)⟩
  have h2 : TMBitLengthTFNP_Q1 OValDef vCode cV kV ↔
      ∃ c k : Nat, Peano ⊢ (tmBitLengthPsiMatrix OValDef vCode cV kV)/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑(uTMTFNPCode vCode)] :=
    hQ1Cert.trans ⟨fun h => let ⟨c, k, hc⟩ := hCertToClock h; ⟨c, k, hClockToPsi c k hc⟩,
      fun ⟨c, k, h⟩ => hPsiToCert c k h⟩
  have h3 : TMBitLengthTFNP_Q1 OValDef vCode cV kV ↔
      StandardRoot.Heyting ⊢ intuitionisticReading
        ((tmBitLengthPsi OValDef vCode cV kV)/[(↑(uTMTFNPCode vCode) : ClosedTerm ℒₒᵣ)]) :=
    h2.trans ⟨fun ⟨c, k, hp⟩ => ptm_heyting_rawCert_of_pa_clock _ (tmBitLengthPsiMatrix_supported OValDef vCode cV kV) _ c k hp,
      fun hh => heyting_rawCert_instance_has_pa_clock _ (uTMTFNPCode vCode) hh⟩
  exact ⟨h1, h2, h3⟩

end PhysicalTMTFNPTheorems

/-! ## Section 4: Physical Two-Tape Switched `PPP^O` Separation (`TMBitLengthTFNP_Q4 ∧ ¬Q1 ∧ ¬Q2 ∧ ¬Q3`) -/

/-! ### Part 4A: Query Parsing & Physical Two-Tape Lazy Injective Switched Boolean Oracle -/

/-- Primitive-recursive blueprint scanning binary word `q` for the least index `i < lh q` with
`znth q i = 0` (returning `lh q` if none exists). -/
def firstZeroBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “z q. !lhDef z q”
  succ := .mkSigma “u z i q. ∃ l b, !lhDef l q ∧ !znthDef b q i ∧
    ((z < l ∧ u = z) ∨ (l ≤ z ∧ ((b = 0 ∧ u = i) ∨ (b ≠ 0 ∧ u = z))))”

/-- `𝚺ᴬ₁` graph formula for `firstZeroIter` (`(out, k, q)`). -/
def firstZeroIterDef : 𝚺ᴬ₁.Semisentence 3 := firstZeroBlueprint.resultDef

/-- `𝚺ᴬ₁` graph formula for `firstZeroIdx q`, parameterized over `FItDef`. -/
private def firstZeroIdxDefOf (FItDef : 𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “r q. ∃ l, !lhDef l q ∧ !FItDef.val r l q”

/-- `𝚺ᴬ₁` graph formula for `firstZeroIdx q`. -/
def firstZeroIdxDef : 𝚺ᴬ₁.Semisentence 2 := firstZeroIdxDefOf firstZeroIterDef

/-- Parametric `𝚺ᴬ₁` query parser `q = 1^i 0 ++ u ↦ ⟪ok, ⟪i, ⟪u, n⟫⟫⟫`. -/
private def parseQueryDefOf (FIdxDef : 𝚺ᴬ₁.Semisentence 2) : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “res q. ∃ l i rem u n,
    !lhDef l q ∧ !FIdxDef.val i q ∧ !subDef rem l (i + 1) ∧
    !sliceWordDef.val u q (i + 1) rem ∧ !subDef n rem 1 ∧
    ((!WordNormalization.wordDef.val q ∧ i < l ∧ 1 ≤ rem ∧ i < n ∧
        ∃ p1 p2, !pairDef p1 u n ∧ !pairDef p2 i p1 ∧ !pairDef res 1 p2) ∨
     ((¬!WordNormalization.wordDef.val q ∨ l ≤ i ∨ rem = 0 ∨ n ≤ i) ∧ res = 0))”

/-- `𝚺ᴬ₁` graph formula parsing a query word `q = 1^i 0 ++ u` into `⟪ok, ⟪i, ⟪u, n⟫⟫⟫` where
`ok = 1` iff `Word q`, `i = firstZeroIdx q < lh q`, `u = sliceWord q (i + 1) (lh q - (i + 1))`,
`1 ≤ lh u`, and `i < lh u - 1` (`n = lh u - 1`). -/
def parseQueryDef : 𝚺ᴬ₁.Semisentence 2 := parseQueryDefOf firstZeroIdxDef

/-- Parametric `𝚺ᴬ₁` single-step lazy diagonalization transition for physical `OracleTapeMachine`. -/
private def tmLazyStepDefOf (PQDef : 𝚺ᴬ₁.Semisentence 2) (InsDef LkpDef : 𝚺ᴬ₁.Semisentence 3) :
    𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “st' e N st. ∃ cfg L m,
    !pi₁Def cfg st ∧ !pi₂Def L st ∧ !oracleBranchModeDef m e cfg ∧
    ((m = 2 ∧ ∃ q pq ok,
        !cfgQueryWordDef q cfg ∧ !PQDef.val pq q ∧ !pi₁Def ok pq ∧
        ((ok = 1 ∧ ∃ p2 i p1 u n,
            !pi₂Def p2 pq ∧ !pi₁Def i p2 ∧ !pi₂Def p1 p2 ∧ !pi₁Def u p1 ∧ !pi₂Def n p1 ∧
            ((n = N ∧ ∃ L' val bit cfg',
                !InsDef.val L' L u ∧ !LkpDef.val val L' u ∧
                ((i ∈ val ∧ bit = 1) ∨ (i ∉ val ∧ bit = 0)) ∧
                !stepCfgByAnswerDef cfg' e cfg bit ∧ !pairDef st' cfg' L') ∨
             (n ≠ N ∧ ∃ cfg', !stepCfgByAnswerDef cfg' e cfg 0 ∧ !pairDef st' cfg' L))) ∨
         (ok ≠ 1 ∧ ∃ cfg', !stepCfgByAnswerDef cfg' e cfg 0 ∧ !pairDef st' cfg' L))) ∨
     (m ≠ 2 ∧ ∃ cfg', !stepCfgByAnswerDef cfg' e cfg 0 ∧ !pairDef st' cfg' L))”

/-- `𝚺ᴬ₁` single-step lazy diagonalization transition for physical `OracleTapeMachine` `e` at
trigger bit-length `N`: on oracle query steps (`oracleBranchMode e cfg = 2`), parses `q = cfgQueryWord cfg`;
if `q = 1^i 0 ++ u` has `queryLen = N`, inserts `u` into table `L` and answers bit `i ∈ lookup1V L' u`. -/
def tmLazyStepDef : 𝚺ᴬ₁.Semisentence 4 := tmLazyStepDefOf parseQueryDef insertKeyDef lookup1Def

/-- Parametric primitive-recursive blueprint iterating `StepDef` for `t` steps. -/
private def tmLazyRunBlueprintOf (StepDef : 𝚺ᴬ₁.Semisentence 4) : PR.Blueprint 3 where
  zero := .mkSigma “z e N st0. z = st0”
  succ := .mkSigma “u z i e N st0. !StepDef.val u e N z”

/-- Primitive-recursive blueprint iterating `tmLazyStepDef` for `t` steps (`params = ![e, N, st0]`). -/
def tmLazyRunBlueprint : PR.Blueprint 3 := tmLazyRunBlueprintOf tmLazyStepDef

/-- `𝚺ᴬ₁` graph formula for `tmLazyRunV` (`(out, t, e, N, st0)`). -/
def tmLazyRunDef : 𝚺ᴬ₁.Semisentence 5 := tmLazyRunBlueprint.resultDef

/-- Parametric `𝚺ᴬ₁` single-candidate physical `OracleTapeMachine` diagonalization step. -/
private def tmDefeatOneDefOf (RunDef : 𝚺ᴬ₁.Semisentence 5) (InsDef : 𝚺ᴬ₁.Semisentence 3) :
    𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “r w N L. ∃ e pck c k pw T xN c0 st0 st cfg L1 obs,
    !pi₁Def e w ∧ !pi₂Def pck w ∧ !pi₁Def c pck ∧ !pi₂Def k pck ∧
    !powerDef.val pw k (N + 2) ∧ T = c * pw ∧
    !unaryWordDef.val xN N ∧ !initOracleDef c0 xN ∧ !pairDef st0 c0 L ∧
    !RunDef.val st T e N st0 ∧ !pi₁Def cfg st ∧ !pi₂Def L1 st ∧
    !observeOracleDef obs e cfg ∧
    ((obs = 2 ∧ ∃ y ly, !readWorkWordDef.val y cfg ∧ !lhDef ly y ∧
        ((ly = 2 * N + 2 ∧ ∃ u v L2,
            !sliceWordDef.val u y 0 (N + 1) ∧ !sliceWordDef.val v y (N + 1) (N + 1) ∧
            !InsDef.val L2 L1 u ∧ !InsDef.val r L2 v) ∨
         (ly ≠ 2 * N + 2 ∧ r = L1))) ∨
     (obs ≠ 2 ∧ r = L1))”

/-- `𝚺ᴬ₁` single-candidate physical `OracleTapeMachine` diagonalization step at trigger length `N`:
runs `program w` on `x_N = 1^N` for `T = coefficient w * (N + 2)^{exponent w}` steps via
`tmLazyRunDef`; if it halts with `observeOracle = 2` and witness `y` of length `2 * N + 2`,
inserts both `(N + 1)`-bit halves `u, v` of `y` into the injective table. -/
def tmDefeatOneDef : 𝚺ᴬ₁.Semisentence 4 := tmDefeatOneDefOf tmLazyRunDef insertKeyDef

/-- Primitive-recursive blueprint accumulating physical-TM diagonalization tables for `w < d`. -/
def tmAdvTableBlueprint : PR.Blueprint 1 := advTableBlueprintOf tmDefeatOneDef

/-- `𝚺ᴬ₁` graph definition for the accumulated physical-TM adversarial table `tmAdvTableV`. -/
def tmAdvTableDef : 𝚺ᴬ₁.Semisentence 3 := tmAdvTableBlueprint.resultDef

/-- Parametric `𝚺ᴬ₁` consistency-switched Boolean oracle formula. -/
private def switchedTMPPPOracleDefOf (PQDef TrDef : 𝚺ᴬ₁.Semisentence 2)
    (LPS : 𝚺ᴬ₁.Semisentence 1) (LPP : 𝚷ᴬ₁.Semisentence 1)
    (AdvDef LkpDef : 𝚺ᴬ₁.Semisentence 3) : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “r param q. ∃ pq ok, !PQDef.val pq q ∧ !pi₁Def ok pq ∧
    ((ok = 1 ∧ ∃ p2 i p1 u n,
        !pi₂Def p2 pq ∧ !pi₁Def i p2 ∧ !pi₂Def p1 p2 ∧ !pi₁Def u p1 ∧ !pi₂Def n p1 ∧
        ((∃ d <⁺ n, !LPS.val d ∧ !TrDef.val n d ∧
            ∃ L val, !AdvDef.val L d n ∧ !LkpDef.val val L u ∧
            ((i ∈ val ∧ r = 1) ∨ (i ∉ val ∧ r = 0))) ∨
         ((∀ d <⁺ n, ¬!LPP.val d ∨ ∃ m, !TrDef.val m d ∧ m ≠ n) ∧ r = 0))) ∨
     (ok ≠ 1 ∧ r = 0))”

/-- Concrete `𝚺ᴬ₁` definition of the consistency-switched Boolean `OracleTapeMachine` oracle
`(out, param, q)`: returns `0` everywhere unless `q = 1^i 0 ++ u` (`validQueryHFS q`) has
`queryLen q = triggerNBL d` for the least `Peano` contradiction proof `d ≤ queryLen q`, in which
case it returns `1` iff `i ∈ lookup1V (tmAdvTableV (queryLen q) d) u`. -/
def switchedTMPPPOracleDef : 𝚺ᴬ₁.Semisentence 3 :=
  switchedTMPPPOracleDefOf parseQueryDef triggerNBLDef leastProofSigmaComp leastProofPiComp
    tmAdvTableDef lookup1Def

section SwitchedTMPPPOracleISigma1
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `PR.Construction` realizing `firstZeroBlueprint` in any `𝗜𝚺₁` model `V`. -/
noncomputable def firstZeroConstruction : PR.Construction V firstZeroBlueprint where
  zero v := lh (v 0)
  succ v i z := if z < lh (v 0) then z else if znth (v 0) i = 0 then i else z
  zero_defined := .mk fun _ => by simp [firstZeroBlueprint]
  succ_defined := .mk fun v => by
    ptm_evalb_simp [firstZeroBlueprint]
    by_cases hz : v 1 < lh (v 3)
    · simp [hz, not_le_of_gt hz]
    · have hle : lh (v 3) ≤ v 1 := le_of_not_gt hz
      by_cases hb : znth (v 3) (v 2) = 0 <;> simp [hz, hle, hb]

/-- Partial scan for the first `0`-bit in `q` across indices `< k`. -/
noncomputable def firstZeroIter (q k : V) : V := firstZeroConstruction.result ![q] k

/-- Least index `i < lh q` with `znth q i = 0`, or `lh q` if none exists. -/
noncomputable def firstZeroIdx (q : V) : V := firstZeroIter q (lh q)

/-- Graph correspondence for `firstZeroIterDef`. -/
@[simp] theorem firstZeroIterDef_eval (r k q : V) :
    firstZeroIterDef.val.Evalb ![r, k, q] ↔ r = firstZeroIter q k := by
  have hv : (fun _ : Fin 1 => q) = ![q] := funext fun j => j.cases rfl fun j => Fin.elim0 j
  simpa [firstZeroIterDef, firstZeroIter, hv] using firstZeroConstruction.result_defined_iff ![r, k, q]

attribute [irreducible] firstZeroIterDef

/-- Graph correspondence for `firstZeroIdxDef`. -/
@[simp] theorem firstZeroIdxDef_eval (r q : V) :
    firstZeroIdxDef.val.Evalb ![r, q] ↔ r = firstZeroIdx q := by
  ptm_evalb_simp [firstZeroIdxDef, firstZeroIdxDefOf, firstZeroIdx, firstZeroIterDef_eval]

attribute [irreducible] firstZeroIdxDef

/-- Query validity predicate: `q = 1^i 0 ++ u` with `Word q`, `lh u ≥ 1`, and `i < lh u - 1`. -/
def validQueryHFS (q : V) : Prop :=
  Word q ∧ firstZeroIdx q < lh q ∧ 1 ≤ lh q - (firstZeroIdx q + 1) ∧
    firstZeroIdx q < (lh q - (firstZeroIdx q + 1)) - 1

/-- Parsed bit index `i` of query `q = 1^i 0 ++ u`. -/
noncomputable def queryIdx (q : V) : V := firstZeroIdx q

/-- Parsed argument word `u` of query `q = 1^i 0 ++ u`. -/
noncomputable def queryArg (q : V) : V := sliceWord q (firstZeroIdx q + 1) (lh q - (firstZeroIdx q + 1))

/-- Parsed security parameter `n = lh u - 1` of query `q = 1^i 0 ++ u`. -/
noncomputable def queryLen (q : V) : V := (lh q - (firstZeroIdx q + 1)) - 1

/-- Packed query parse result matching `parseQueryDef`. -/
noncomputable def parseQueryV (q : V) : V := by
  classical exact if validQueryHFS q then ⟪1, ⟪queryIdx q, ⟪queryArg q, queryLen q⟫⟫⟫ else 0

private theorem parseQueryDefOf_eval (FIdxDef : 𝚺ᴬ₁.Semisentence 2)
    (hF : ∀ r q : V, FIdxDef.val.Evalb ![r, q] ↔ r = firstZeroIdx q) (res q : V) :
    (parseQueryDefOf FIdxDef).val.Evalb ![res, q] ↔ res = parseQueryV q := by
  classical
  have h1 : (parseQueryDefOf FIdxDef).val.Evalb ![res, q] ↔
      (validQueryHFS q ∧ res = ⟪1, ⟪queryIdx q, ⟪queryArg q, queryLen q⟫⟫⟫) ∨
      ((¬Word q ∨ lh q ≤ firstZeroIdx q ∨ lh q - (firstZeroIdx q + 1) = 0 ∨
        (lh q - (firstZeroIdx q + 1)) - 1 ≤ firstZeroIdx q) ∧ res = 0) := by
    ptm_evalb_simp [parseQueryDefOf, validQueryHFS, queryIdx, queryArg, queryLen, hF]
    simp only [and_assoc]
  have hneg : (¬Word q ∨ lh q ≤ firstZeroIdx q ∨ lh q - (firstZeroIdx q + 1) = 0 ∨
      (lh q - (firstZeroIdx q + 1)) - 1 ≤ firstZeroIdx q) ↔ ¬validQueryHFS q := by
    unfold validQueryHFS
    have hrem : lh q - (firstZeroIdx q + 1) = 0 ↔ ¬((1 : V) ≤ lh q - (firstZeroIdx q + 1)) := by
      rcases zero_or_succ (lh q - (firstZeroIdx q + 1)) with h0 | ⟨m, hm⟩
      · simp [h0]
      · rw [hm]; exact iff_of_false (ne_of_gt (add_pos_of_nonneg_of_pos (Arithmetic.zero_le m) Arithmetic.zero_lt_one))
          (not_not.mpr le_add_self)
    have h1' : lh q ≤ firstZeroIdx q ↔ ¬(firstZeroIdx q < lh q) := not_lt.symm
    have h2' : (lh q - (firstZeroIdx q + 1)) - 1 ≤ firstZeroIdx q ↔
        ¬(firstZeroIdx q < (lh q - (firstZeroIdx q + 1)) - 1) := not_lt.symm
    rw [hrem, h1', h2']
    simp only [not_and_or, not_not]
  rw [h1, hneg]; unfold parseQueryV
  by_cases hv : validQueryHFS q <;> simp [hv]

private theorem ptm_pi1_zero : π₁ (0 : V) = 0 :=
  le_antisymm (pi₁_le_self 0) (Arithmetic.zero_le _)

/-- Graph correspondence for `parseQueryDef`. -/
@[simp] theorem parseQueryDef_eval (res q : V) :
    parseQueryDef.val.Evalb ![res, q] ↔ res = parseQueryV q :=
  parseQueryDefOf_eval firstZeroIdxDef firstZeroIdxDef_eval res q

attribute [irreducible] parseQueryDef

/-- Single lazy diagonalization step in any `𝗜𝚺₁` model `V`. -/
noncomputable def tmLazyStepV (e N st : V) : V := by
  classical
  let cfg := π₁ st; let L := π₂ st
  exact if oracleBranchMode e cfg = 2 then
    let q := cfgQueryWord cfg
    if validQueryHFS q ∧ queryLen q = N then
      let L' := insertKeyV L (queryArg q)
      let bit : V := if queryIdx q ∈ lookup1V L' (queryArg q) then 1 else 0
      ⟪stepCfgByAnswer e cfg bit, L'⟫
    else ⟪stepCfgByAnswer e cfg 0, L⟫
  else ⟪stepCfgByAnswer e cfg 0, L⟫

private theorem tmLazyStepDefOf_eval (PQDef : 𝚺ᴬ₁.Semisentence 2) (InsDef LkpDef : 𝚺ᴬ₁.Semisentence 3)
    (hPQ : ∀ r q : V, PQDef.val.Evalb ![r, q] ↔ r = parseQueryV q)
    (hIns : 𝚺ᴬ₁-Function₂[V] insertKeyV via InsDef) (hLkp : 𝚺ᴬ₁-Function₂[V] lookup1V via LkpDef)
    (st' e N st : V) :
    (tmLazyStepDefOf PQDef InsDef LkpDef).val.Evalb ![st', e, N, st] ↔ st' = tmLazyStepV e N st := by
  classical
  ptm_evalb_simp [tmLazyStepDefOf, hPQ, hIns.iff, hLkp.iff]
  unfold tmLazyStepV; dsimp only
  by_cases hm : oracleBranchMode e (π₁ st) = 2
  · simp only [hm, ↓reduceIte, not_true_eq_false, false_and, or_false, true_and]
    unfold parseQueryV
    by_cases hv : validQueryHFS (cfgQueryWord (π₁ st))
    · simp only [hv, ↓reduceIte, pi₁_pair, pi₂_pair, true_and, not_true_eq_false, false_and, or_false]
      by_cases hn : queryLen (cfgQueryWord (π₁ st)) = N
      · simp only [hn, ↓reduceIte, not_true_eq_false, false_and, or_false, true_and]
        by_cases hmem : queryIdx (cfgQueryWord (π₁ st)) ∈
            lookup1V (insertKeyV (π₂ st) (queryArg (cfgQueryWord (π₁ st)))) (queryArg (cfgQueryWord (π₁ st))) <;>
          simp [hmem]
      · simp [hn]
    · have h01 : (0 : V) ≠ 1 := zero_ne_one
      simp [hv, ptm_pi1_zero, h01]
  · simp [hm]

/-- Graph correspondence for `tmLazyStepDef`. -/
@[simp] theorem tmLazyStepDef_eval (st' e N st : V) :
    tmLazyStepDef.val.Evalb ![st', e, N, st] ↔ st' = tmLazyStepV e N st :=
  tmLazyStepDefOf_eval parseQueryDef insertKeyDef lookup1Def parseQueryDef_eval
    insertKey_defined lookup1_defined st' e N st

attribute [irreducible] tmLazyStepDef

private noncomputable def tmLazyRunConstructionOf (StepDef : 𝚺ᴬ₁.Semisentence 4)
    (hS : ∀ st' e N st : V, StepDef.val.Evalb ![st', e, N, st] ↔ st' = tmLazyStepV e N st) :
    PR.Construction V (tmLazyRunBlueprintOf StepDef) where
  zero v := v 2
  succ v _ z := tmLazyStepV (v 0) (v 1) z
  zero_defined := .mk fun _ => by ptm_evalb_simp [tmLazyRunBlueprintOf]
  succ_defined := .mk fun _ => by ptm_evalb_simp [tmLazyRunBlueprintOf, hS]

/-- `PR.Construction` realizing `tmLazyRunBlueprint` in any `𝗜𝚺₁` model `V`. -/
noncomputable def tmLazyRunConstruction : PR.Construction V tmLazyRunBlueprint :=
  tmLazyRunConstructionOf tmLazyStepDef tmLazyStepDef_eval

/-- `t`-step lazy run of physical `OracleTapeMachine` `e` at trigger length `N`. -/
noncomputable def tmLazyRunV (e N st0 t : V) : V := tmLazyRunConstruction.result ![e, N, st0] t

/-- Graph correspondence for `tmLazyRunDef`. -/
@[simp] theorem tmLazyRunDef_eval (st t e N st0 : V) :
    tmLazyRunDef.val.Evalb ![st, t, e, N, st0] ↔ st = tmLazyRunV e N st0 t := by
  have h := (tmLazyRunConstruction (V := V)).result_defined_iff ![st, t, e, N, st0]
  have hf : (fun i : Fin 3 => (![st, t, e, N, st0] : Fin 5 → V) i.succ.succ) = ![e, N, st0] :=
    funext fun ⟨i, hi⟩ => match i with | 0 | 1 | 2 => rfl | _ + 3 => absurd hi (by omega)
  rw [hf] at h
  simpa only [tmLazyRunDef, tmLazyRunV, Matrix.cons_val_zero, Matrix.cons_val_one] using h

attribute [irreducible] tmLazyRunDef

/-- Base case: `tmLazyRunV e N st0 0 = st0`. -/
@[simp] theorem tmLazyRunV_zero (e N st0 : V) : tmLazyRunV e N st0 0 = st0 :=
  tmLazyRunConstruction.result_zero ![e, N, st0]

/-- Step law: `tmLazyRunV e N st0 (t + 1) = tmLazyStepV e N (tmLazyRunV e N st0 t)`. -/
@[simp] theorem tmLazyRunV_succ (e N st0 t : V) :
    tmLazyRunV e N st0 (t + 1) = tmLazyStepV e N (tmLazyRunV e N st0 t) :=
  tmLazyRunConstruction.result_succ ![e, N, st0] t

/-- Single-candidate physical-TM diagonalization step in any `𝗜𝚺₁` model `V`. -/
noncomputable def tmDefeatOneV (w N L : V) : V := by
  classical
  let e := program w; let c := coefficient w; let k := exponent w
  let T := c * power (N + 2) k
  let st := tmLazyRunV e N ⟪initOracle (unaryWord N), L⟫ T
  let cfg := π₁ st; let L1 := π₂ st
  exact if observeOracle e cfg = 2 then
    let y := readWorkWord cfg
    if lh y = 2 * N + 2 then
      insertKeyV (insertKeyV L1 (sliceWord y 0 (N + 1))) (sliceWord y (N + 1) (N + 1))
    else L1
  else L1

private theorem tmDefeatOneDefOf_eval (RunDef : 𝚺ᴬ₁.Semisentence 5) (InsDef : 𝚺ᴬ₁.Semisentence 3)
    (hRun : ∀ st t e N st0 : V, RunDef.val.Evalb ![st, t, e, N, st0] ↔ st = tmLazyRunV e N st0 t)
    (hIns : 𝚺ᴬ₁-Function₂[V] insertKeyV via InsDef) (r w N L : V) :
    (tmDefeatOneDefOf RunDef InsDef).val.Evalb ![r, w, N, L] ↔ r = tmDefeatOneV w N L := by
  classical
  ptm_evalb_simp [tmDefeatOneDefOf, hRun, hIns.iff]
  unfold tmDefeatOneV; dsimp only [program, coefficient, exponent]
  by_cases h2 : observeOracle (π₁ w)
      (π₁ (tmLazyRunV (π₁ w) N ⟪initOracle (unaryWord N), L⟫ (π₁ (π₂ w) * power (N + 2) (π₂ (π₂ w))))) = 2
  · simp only [h2, ↓reduceIte, not_true_eq_false, false_and, or_false, true_and]
    by_cases hl : lh (readWorkWord (π₁ (tmLazyRunV (π₁ w) N ⟪initOracle (unaryWord N), L⟫
        (π₁ (π₂ w) * power (N + 2) (π₂ (π₂ w)))))) = 2 * N + 2 <;> simp [hl]
  · simp [h2]

/-- Graph correspondence for `tmDefeatOneDef`. -/
@[simp] theorem tmDefeatOneDef_eval (r w N L : V) :
    tmDefeatOneDef.val.Evalb ![r, w, N, L] ↔ r = tmDefeatOneV w N L :=
  tmDefeatOneDefOf_eval tmLazyRunDef insertKeyDef tmLazyRunDef_eval insertKey_defined r w N L

instance tmDefeatOne_defined : 𝚺ᴬ₁-Function₃[V] tmDefeatOneV via tmDefeatOneDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_four v]; exact tmDefeatOneDef_eval _ _ _ _

attribute [irreducible] tmDefeatOneDef

private noncomputable def tmAdvTableConstructionOf (DefDef : 𝚺ᴬ₁.Semisentence 4)
    (hD : 𝚺ᴬ₁-Function₃[V] tmDefeatOneV via DefDef) :
    PR.Construction V (advTableBlueprintOf DefDef) where
  zero _ := 0
  succ v w L := tmDefeatOneV w (v 0) L
  zero_defined := .mk fun _ => by simp [advTableBlueprintOf]
  succ_defined := .mk fun _ => by simp [advTableBlueprintOf, hD.iff]

/-- `PR.Construction` realizing `tmAdvTableBlueprint` in any `𝗜𝚺₁` model `V`. -/
noncomputable def tmAdvTableConstruction : PR.Construction V tmAdvTableBlueprint :=
  tmAdvTableConstructionOf tmDefeatOneDef tmDefeatOne_defined

/-- Accumulated physical-TM adversarial table `tmAdvTableV N d` defeating candidates `w < d`. -/
noncomputable def tmAdvTableV (N d : V) : V := tmAdvTableConstruction.result ![N] d

/-- Graph correspondence for `tmAdvTableDef`. -/
@[simp] theorem tmAdvTableDef_eval (L d N : V) :
    tmAdvTableDef.val.Evalb ![L, d, N] ↔ L = tmAdvTableV N d := by
  have hv : (fun _ : Fin 1 => N) = ![N] := funext fun j => j.cases rfl fun j => Fin.elim0 j
  simpa [tmAdvTableDef, tmAdvTableV, hv] using tmAdvTableConstruction.result_defined_iff ![L, d, N]

attribute [irreducible] tmAdvTableDef

/-- Base case: `tmAdvTableV N 0 = 0`. -/
@[simp] theorem tmAdvTableV_zero (N : V) : tmAdvTableV N 0 = 0 :=
  tmAdvTableConstruction.result_zero ![N]

/-- Step law: `tmAdvTableV N (d + 1) = tmDefeatOneV d N (tmAdvTableV N d)`. -/
@[simp] theorem tmAdvTableV_succ (N d : V) :
    tmAdvTableV N (d + 1) = tmDefeatOneV d N (tmAdvTableV N d) :=
  tmAdvTableConstruction.result_succ ![N] d

private theorem ptm_leastProof_unique_V {d1 d2 : V}
    (h1 : leastProof.val.Evalb ![d1]) (h2 : leastProof.val.Evalb ![d2]) : d1 = d2 := by
  rw [leastProof_eval] at h1 h2
  rcases lt_trichotomy d1 d2 with hlt | rfl | hgt
  · exact False.elim (h2.2 d1 hlt h1.1)
  · rfl
  · exact False.elim (h1.2 d2 hgt h2.1)

private theorem switchedTMPPPOracleDefOf_eval_iff (PQDef TrDef : 𝚺ᴬ₁.Semisentence 2)
    (LPS : 𝚺ᴬ₁.Semisentence 1) (LPP : 𝚷ᴬ₁.Semisentence 1)
    (AdvDef LkpDef : 𝚺ᴬ₁.Semisentence 3)
    (hPQ : ∀ r q : V, PQDef.val.Evalb ![r, q] ↔ r = parseQueryV q)
    (hTr : 𝚺ᴬ₁-Function₁[V] triggerNBL via TrDef)
    (hLPS : ∀ d : V, LPS.val.Evalb ![d] ↔ leastProof.val.Evalb ![d])
    (hLPP : ∀ d : V, LPP.val.Evalb ![d] ↔ leastProof.val.Evalb ![d])
    (hAdv : ∀ L d n : V, AdvDef.val.Evalb ![L, d, n] ↔ L = tmAdvTableV n d)
    (hLkp : 𝚺ᴬ₁-Function₂[V] lookup1V via LkpDef) (r param q : V) :
    (switchedTMPPPOracleDefOf PQDef TrDef LPS LPP AdvDef LkpDef).val.Evalb ![r, param, q] ↔
      (validQueryHFS q ∧
        ((∃ d ≤ queryLen q, leastProof.val.Evalb ![d] ∧ queryLen q = triggerNBL d ∧
            r = by classical exact if queryIdx q ∈ lookup1V (tmAdvTableV (queryLen q) d) (queryArg q) then 1 else 0) ∨
         ((∀ d ≤ queryLen q, ¬leastProof.val.Evalb ![d] ∨ triggerNBL d ≠ queryLen q) ∧ r = 0))) ∨
      (¬validQueryHFS q ∧ r = 0) := by
  classical
  ptm_evalb_simp [switchedTMPPPOracleDefOf, hPQ, hAdv, hLPS, hLPP, hTr.iff, hLkp.iff]
  unfold parseQueryV
  by_cases hv : validQueryHFS q
  · simp only [hv, ↓reduceIte, pi₁_pair, pi₂_pair, true_and, not_true_eq_false, false_and, or_false]
    constructor
    · rintro (⟨d, hdn, hdL, hnd, hmem⟩ | ⟨hno, hr0⟩)
      · left; refine ⟨d, hdn, hdL, hnd, ?_⟩
        rcases hmem with ⟨hm, rfl⟩ | ⟨hm, rfl⟩
        · simp at hm; simp [hm]
        · simp at hm; simp [hm]
      · right; exact ⟨hno, hr0⟩
    · rintro (⟨d, hdn, hdL, hnd, rfl⟩ | ⟨hno, hr0⟩)
      · left; refine ⟨d, hdn, hdL, hnd, ?_⟩
        by_cases hm : queryIdx q ∈ lookup1V (tmAdvTableV (queryLen q) d) (queryArg q) <;> simp [hm]
      · right; exact ⟨hno, hr0⟩
  · have h01 : (0 : V) ≠ 1 := zero_ne_one
    simp [hv, ptm_pi1_zero, h01]

private theorem switchedTMPPPOracleDef_eval_iff (r param q : V) :
    switchedTMPPPOracleDef.val.Evalb ![r, param, q] ↔
      (validQueryHFS q ∧
        ((∃ d ≤ queryLen q, leastProof.val.Evalb ![d] ∧ queryLen q = triggerNBL d ∧
            r = by classical exact if queryIdx q ∈ lookup1V (tmAdvTableV (queryLen q) d) (queryArg q) then 1 else 0) ∨
         ((∀ d ≤ queryLen q, ¬leastProof.val.Evalb ![d] ∨ triggerNBL d ≠ queryLen q) ∧ r = 0))) ∨
      (¬validQueryHFS q ∧ r = 0) :=
  switchedTMPPPOracleDefOf_eval_iff parseQueryDef triggerNBLDef leastProofSigmaComp leastProofPiComp
    tmAdvTableDef lookup1Def parseQueryDef_eval triggerNBL_defined leastProofSigmaComp_eval
    leastProofPiComp_eval tmAdvTableDef_eval lookup1_defined r param q

private theorem switchedTMPPPOracle_exists_unique (param q : V) :
    ∃! r : V, switchedTMPPPOracleDef.val.Evalb ![r, param, q] := by
  classical
  have hev := fun r => switchedTMPPPOracleDef_eval_iff r param q
  by_cases hv : validQueryHFS q
  · by_cases hex : ∃ d ≤ queryLen q, leastProof.val.Evalb ![d] ∧ queryLen q = triggerNBL d
    · obtain ⟨d, hdn, hdL, hnd⟩ := hex
      refine ⟨if queryIdx q ∈ lookup1V (tmAdvTableV (queryLen q) d) (queryArg q) then 1 else 0,
        (hev _).mpr (Or.inl ⟨hv, Or.inl ⟨d, hdn, hdL, hnd, rfl⟩⟩), fun r' hr' => ?_⟩
      dsimp only at hr'; rw [hev] at hr'
      rcases hr' with ⟨_, ⟨d', _, hd'L, _, rfl⟩ | ⟨hno, _⟩⟩ | ⟨hnv, _⟩
      · rw [ptm_leastProof_unique_V hd'L hdL]
      · rcases hno d hdn with hnot | hne
        · exact False.elim (hnot hdL)
        · exact False.elim (hne hnd.symm)
      · exact False.elim (hnv hv)
    · push Not at hex
      refine ⟨0, (hev 0).mpr (Or.inl ⟨hv, Or.inr ⟨fun d hdn => by
          by_cases hdL : leastProof.val.Evalb ![d]
          · exact Or.inr (Ne.symm (hex d hdn hdL))
          · exact Or.inl hdL, rfl⟩⟩), fun r' hr' => ?_⟩
      dsimp only at hr'; rw [hev] at hr'
      rcases hr' with ⟨_, ⟨d, hdn, hdL, hnd, _⟩ | ⟨_, rfl⟩⟩ | ⟨_, rfl⟩
      · exact False.elim (hex d hdn hdL hnd)
      · rfl
      · rfl
  · refine ⟨0, (hev 0).mpr (Or.inr ⟨hv, rfl⟩), fun r' hr' => ?_⟩
    dsimp only at hr'; rw [hev] at hr'
    rcases hr' with ⟨hv', _⟩ | ⟨_, rfl⟩
    · exact False.elim (hv hv')
    · rfl

/-- Consistency-switched Boolean `OracleTapeMachine` oracle function in any `𝗜𝚺₁` model `V`. -/
noncomputable def switchedTMPPPOracleV (param q : V) : V :=
  Classical.choose (switchedTMPPPOracle_exists_unique param q)

/-- Graph correspondence for `switchedTMPPPOracleDef`. -/
@[simp] theorem switchedTMPPPOracleDef_eval (r param q : V) :
    switchedTMPPPOracleDef.val.Evalb ![r, param, q] ↔ r = switchedTMPPPOracleV param q :=
  let h := Classical.choose_spec (switchedTMPPPOracle_exists_unique param q)
  ⟨fun hr => h.2 r hr, fun heq => heq ▸ h.1⟩

instance switchedTMPPPOracle_defined :
    𝚺ᴬ₁-Function₂[V] switchedTMPPPOracleV via switchedTMPPPOracleDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_three v]; exact switchedTMPPPOracleDef_eval _ _ _

attribute [irreducible] switchedTMPPPOracleDef

/-- `switchedTMPPPOracleV` is strictly Boolean (`< 2`) on every query word. -/
theorem switchedTMPPPOracleV_lt_two (param q : V) : switchedTMPPPOracleV param q < 2 := by
  classical
  have h := (switchedTMPPPOracleDef_eval_iff _ param q).mp ((switchedTMPPPOracleDef_eval _ param q).mpr rfl)
  rcases h with ⟨_, ⟨_, _, _, _, heq⟩ | ⟨_, h0⟩⟩ | ⟨_, h0⟩
  · rw [heq]; split_ifs <;> norm_num
  · rw [h0]; norm_num
  · rw [h0]; norm_num

/-- When no contradiction proof of `Peano` exists in `V`, `switchedTMPPPOracleV` vanishes identically. -/
theorem switchedTMPPPOracleV_eq_zero_of_no_proof (hNo : ∀ d : V, ¬leastProof.val.Evalb ![d])
    (param q : V) : switchedTMPPPOracleV param q = 0 := by
  rw [eq_comm, ← switchedTMPPPOracleDef_eval, switchedTMPPPOracleDef_eval_iff]
  by_cases hv : validQueryHFS q
  · left; exact ⟨hv, Or.inr ⟨fun d _ => Or.inl (hNo d), rfl⟩⟩
  · right; exact ⟨hv, rfl⟩

/-- When a least contradiction proof `d0` exists in `V`, `switchedTMPPPOracleV` answers trigger-length
queries `q = 1^i 0 ++ u` (`queryLen q = triggerNBL d0`) via bit `i ∈ lookup1V (tmAdvTableV N d0) u`
and returns `0` on all other queries. -/
theorem switchedTMPPPOracleV_at_trigger {d0 : V} (hd0 : leastProof.val.Evalb ![d0])
    (param q : V) :
    switchedTMPPPOracleV param q = by
      classical exact
        if validQueryHFS q ∧ queryLen q = triggerNBL d0 then
          if queryIdx q ∈ lookup1V (tmAdvTableV (triggerNBL d0) d0) (queryArg q) then 1 else 0
        else 0 := by
  classical
  by_cases hv : validQueryHFS q
  · by_cases hn : queryLen q = triggerNBL d0
    · simp only [hv, hn, and_self, ↓reduceIte]
      rw [eq_comm, ← switchedTMPPPOracleDef_eval, switchedTMPPPOracleDef_eval_iff]
      have hdle : d0 ≤ triggerNBL d0 :=
        (explicit_domination (((d0 + 2) * (d0 + 2) + 4) * power 2 d0) d0 d0).1
      left; exact ⟨hv, Or.inl ⟨d0, hn ▸ hdle, hd0, hn, by simp [hn]⟩⟩
    · simp only [hv, hn, and_false, ↓reduceIte]
      rw [eq_comm, ← switchedTMPPPOracleDef_eval, switchedTMPPPOracleDef_eval_iff]
      left; refine ⟨hv, Or.inr ⟨fun d _ => ?_, rfl⟩⟩
      by_cases hd : leastProof.val.Evalb ![d]
      · right; rw [ptm_leastProof_unique_V hd hd0]; exact Ne.symm hn
      · exact Or.inl hd
  · simp only [hv, false_and, ↓reduceIte]
    rw [eq_comm, ← switchedTMPPPOracleDef_eval, switchedTMPPPOracleDef_eval_iff]
    right; exact ⟨hv, rfl⟩

end SwitchedTMPPPOracleISigma1

section SwitchedTMPPPOraclePeano
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]

private theorem firstZeroIter_zero (q : V) : firstZeroIter q 0 = lh q :=
  firstZeroConstruction.result_zero ![q]

private theorem firstZeroIter_succ (q k : V) :
    firstZeroIter q (k + 1) =
      if firstZeroIter q k < lh q then firstZeroIter q k
      else if znth q k = 0 then k else firstZeroIter q k :=
  firstZeroConstruction.result_succ ![q] k

/-- Parsing theorem for formatted query words `q = (unaryWord i ⁀' 0) ++ u` with `Word u`,
`lh u = n + 1`, and `i < n`: verifies `validQueryHFS q` and recovers `queryIdx = i`,
`queryArg = u`, and `queryLen = n`. -/
theorem parseQuery_concat_unary_zero {u n i : V} (hu : Word u) (hlu : lh u = n + 1) (hi : i < n) :
    let q := concatWord (unaryWord i ⁀' 0) u
    validQueryHFS q ∧ queryIdx q = i ∧ queryArg q = u ∧ queryLen q = n := by
  ptm_fast_pa V
  intro q
  have hpW : Word (unaryWord i ⁀' 0) := (unaryWord_word i).append (by norm_num)
  have hqW : Word q := concatWord_word _ _
  have hlp : lh (unaryWord i ⁀' 0) = i + 1 := by rw [(unaryWord_word i).1.lh_seqCons, lh_unaryWord]
  have hlq : lh q = (i + 1) + (n + 1) := by
    rw [concatWord_lh, length_of_word hpW, length_of_word hu, hlp, hlu]
  have hznth_lt : ∀ j < i, znth q j = 1 := fun j hj => by
    have hjp : j < wlen (unaryWord i ⁀' 0) := by
      rw [length_of_word hpW, hlp]; exact lt_of_lt_of_le hj le_self_add
    rw [concatWord_znth_left _ _ hjp, norm_of_word hpW,
      znth_append_old (unaryWord_word i).1 (by rwa [lh_unaryWord]), znth_unaryWord i j hj]
  have hznth_i : znth q i = 0 := by
    have hip : i < wlen (unaryWord i ⁀' 0) := by rw [length_of_word hpW, hlp]; exact lt_add_one i
    have hL := znth_append_last (a := (0 : V)) (unaryWord_word i).1
    rw [lh_unaryWord] at hL
    rw [concatWord_znth_left _ _ hip, norm_of_word hpW, hL]
  have hPre : ∀ k : V, k ≤ i → firstZeroIter q k = lh q := by
    intro k
    let φ : ArithmeticSemisentence 3 :=
      “k q i. ∃ r l, !firstZeroIterDef.val r k q ∧ !lhDef l q ∧ (k ≤ i → r = l)”
    refine pa_ind_param φ ![q, i] (fun k => k ≤ i → firstZeroIter q k = lh q)
      (fun k => by ptm_evalb_simp [φ, firstZeroIterDef_eval])
      (fun _ => firstZeroIter_zero q)
      (fun k ih hk1 => by
        have hk : k < i := lt_of_lt_of_le (lt_add_one k) hk1
        rw [firstZeroIter_succ, ih (le_of_lt hk)]
        simp [_root_.lt_irrefl, hznth_lt k hk, Arithmetic.one_ne_zero]) k
  have hAtI1 : firstZeroIter q (i + 1) = i := by
    rw [firstZeroIter_succ, hPre i (le_refl i)]
    simp [_root_.lt_irrefl, hznth_i]
  have hTail : ∀ m : V, firstZeroIter q ((i + 1) + m) = i := by
    intro m
    let φ : ArithmeticSemisentence 3 :=
      “m q i. ∃ r, !firstZeroIterDef.val r ((i + 1) + m) q ∧ r = i”
    refine pa_ind_param φ ![q, i] (fun m => firstZeroIter q ((i + 1) + m) = i)
      (fun m => by ptm_evalb_simp [φ, firstZeroIterDef_eval])
      (by simpa [add_zero] using hAtI1)
      (fun m ih => by
        rw [← add_assoc, firstZeroIter_succ, ih]
        have hilt : i < lh q := by
          rw [hlq]; exact lt_of_lt_of_le (lt_add_one i) le_self_add
        simp [hilt]) m
  have hfz : firstZeroIdx q = i := by
    unfold firstZeroIdx; rw [hlq]; exact hTail (n + 1)
  have hrem : lh q - (i + 1) = n + 1 := (add_left_inj (i + 1)).mp (by
    rw [sub_add_self_of_le (by rw [hlq]; exact le_self_add), add_comm, hlq])
  have hrem1 : (n + 1) - 1 = n := (add_left_inj 1).mp (sub_add_self_of_le le_add_self)
  have harg : queryArg q = u := by
    unfold queryArg; rw [hfz, hrem]
    apply word_ext (sliceWord_word hqW (by rw [hlq])) hu (by rw [sliceWord_lh, hlu])
    intro j hj
    rw [sliceWord_lh] at hj
    rw [sliceWord_znth _ _ _ _ hj, ← hlp, ← length_of_word hpW,
      concatWord_znth_right _ _ (by rw [length_of_word hu, hlu]; exact hj), norm_of_word hu]
  refine ⟨⟨hqW, by rw [hfz, hlq]; exact lt_of_lt_of_le (lt_add_one i) le_self_add,
    by rw [hfz, hrem]; exact le_add_self, by rw [hfz, hrem, hrem1]; exact hi⟩,
    hfz, harg, by unfold queryLen; rw [hfz, hrem, hrem1]⟩

private def ptmNoDupSeqDef : ArithmeticSemisentence 1 :=
  “L. :Seq L ∧ ∃ l, !lhDef l L ∧ ∀ i < l, ∀ j < l, ∀ a, !znthDef a L i → !znthDef a L j → i = j”

private theorem ptmNoDupSeqDef_eval (L : V) : ptmNoDupSeqDef.Evalb ![L] ↔ NoDupSeq L := by
  ptm_evalb_simp [ptmNoDupSeqDef, NoDupSeq]

private def ptmPrefixSeqDef : ArithmeticSemisentence 2 :=
  “L1 L2. :Seq L1 ∧ :Seq L2 ∧ ∃ l1 l2, !lhDef l1 L1 ∧ !lhDef l2 L2 ∧ l1 ≤ l2 ∧
    ∀ i < l1, ∃ a, !znthDef a L1 i ∧ !znthDef a L2 i”

private theorem ptmPrefixSeqDef_eval (L1 L2 : V) :
    ptmPrefixSeqDef.Evalb ![L1, L2] ↔ PrefixSeq L1 L2 := by
  ptm_evalb_simp [ptmPrefixSeqDef, PrefixSeq]

private theorem tmLazyStepV_props (e N cfg L : V) (hND : NoDupSeq L) :
    NoDupSeq (π₂ (tmLazyStepV e N ⟪cfg, L⟫)) ∧ PrefixSeq L (π₂ (tmLazyStepV e N ⟪cfg, L⟫)) ∧
    lh (π₂ (tmLazyStepV e N ⟪cfg, L⟫)) ≤ lh L + 1 := by
  classical
  unfold tmLazyStepV; simp only [pi₁_pair, pi₂_pair]
  by_cases hm : oracleBranchMode e cfg = 2
  · simp only [hm, ↓reduceIte]
    by_cases hv : validQueryHFS (cfgQueryWord cfg) ∧ queryLen (cfgQueryWord cfg) = N
    · simp only [hv, and_self, ↓reduceIte, pi₂_pair]
      obtain ⟨h1, h2, h3, _⟩ := insertKeyV_props hND (queryArg (cfgQueryWord cfg))
      exact ⟨h1, h2, h3⟩
    · simp only [hv, ↓reduceIte, pi₂_pair]; exact ⟨hND, prefixSeq_refl hND.1, le_self_add⟩
  · simp only [hm, ↓reduceIte, pi₂_pair]; exact ⟨hND, prefixSeq_refl hND.1, le_self_add⟩

private theorem tmLazyStepV_agrees_with_oracle {OVal : V → V → V} {param e N cfg L LFinal tr : V}
    (hOeq : ∀ q : V, OVal param q = by
      classical exact
        if validQueryHFS q ∧ queryLen q = N then
          if queryIdx q ∈ lookup1V LFinal (queryArg q) then 1 else 0
        else 0)
    (hND : NoDupSeq L) (hPre : PrefixSeq (π₂ (tmLazyStepV e N ⟪cfg, L⟫)) LFinal) :
    π₁ (tmLazyStepV e N ⟪cfg, L⟫) = π₁ (stepOracleVal OVal param e ⟪cfg, tr⟫) := by
  classical
  unfold tmLazyStepV at hPre ⊢; unfold stepOracleVal
  simp only [pi₁_pair, pi₂_pair] at hPre ⊢
  by_cases hm : oracleBranchMode e cfg = 2
  · simp only [hm, ↓reduceIte, pi₁_pair, pi₂_pair] at hPre ⊢
    by_cases hv : validQueryHFS (cfgQueryWord cfg) ∧ queryLen (cfgQueryWord cfg) = N
    · simp only [hv, and_self, ↓reduceIte, pi₁_pair, pi₂_pair] at hPre ⊢
      obtain ⟨_, _, _, hNZ⟩ := insertKeyV_props hND (queryArg (cfgQueryWord cfg))
      have hLookup := lookup1V_mono_prefix hPre hNZ
      rw [hOeq (cfgQueryWord cfg)]; simp only [hv, and_self, ↓reduceIte, hLookup]
    · simp only [hv, ↓reduceIte, pi₁_pair]
      rw [hOeq (cfgQueryWord cfg)]; simp only [hv, ↓reduceIte]
  · simp only [hm, ↓reduceIte, pi₁_pair]
    exact stepCfgByAnswer_nonquery hm

private theorem tmLazyRunV_add (e N st0 t1 t2 : V) :
    tmLazyRunV e N st0 (t1 + t2) = tmLazyRunV e N (tmLazyRunV e N st0 t1) t2 := by
  let φ : ArithmeticSemisentence 5 :=
    “t2 t1 e N st0. ∃ s1 s2, !tmLazyRunDef.val s1 t1 e N st0 ∧
      !tmLazyRunDef.val s2 (t1 + t2) e N st0 ∧ !tmLazyRunDef.val s2 t2 e N s1”
  refine pa_ind_param φ ![t1, e, N, st0]
    (fun k => tmLazyRunV e N st0 (t1 + k) = tmLazyRunV e N (tmLazyRunV e N st0 t1) k)
    (fun k => by ptm_evalb_simp [φ, tmLazyRunDef_eval])
    (by simp) (fun k ih => by rw [← add_assoc, tmLazyRunV_succ, tmLazyRunV_succ, ih]) t2

private theorem tmLazyRunV_props (e N st0 t : V) (hND : NoDupSeq (π₂ st0)) :
    NoDupSeq (π₂ (tmLazyRunV e N st0 t)) ∧ PrefixSeq (π₂ st0) (π₂ (tmLazyRunV e N st0 t)) ∧
    lh (π₂ (tmLazyRunV e N st0 t)) ≤ lh (π₂ st0) + t := by
  let φ : ArithmeticSemisentence 4 :=
    “t e N st0. ∃ L0 st L l0 l, !pi₂Def L0 st0 ∧ !tmLazyRunDef.val st t e N st0 ∧
      !pi₂Def L st ∧ !lhDef l0 L0 ∧ !lhDef l L ∧
      (!ptmNoDupSeqDef L0 → !ptmNoDupSeqDef L ∧ !ptmPrefixSeqDef L0 L ∧ l ≤ l0 + t)”
  refine (pa_ind_param φ ![e, N, st0]
    (fun k => NoDupSeq (π₂ st0) → NoDupSeq (π₂ (tmLazyRunV e N st0 k)) ∧
      PrefixSeq (π₂ st0) (π₂ (tmLazyRunV e N st0 k)) ∧ lh (π₂ (tmLazyRunV e N st0 k)) ≤ lh (π₂ st0) + k)
    (fun k => by ptm_evalb_simp [φ, tmLazyRunDef_eval, ptmNoDupSeqDef_eval, ptmPrefixSeqDef_eval])
    (fun h => by rw [tmLazyRunV_zero]; exact ⟨h, prefixSeq_refl h.1, by simp⟩)
    (fun k ih h => by
      obtain ⟨hNDk, hPrek, hLhk⟩ := ih h
      have hst := tmLazyStepV_props e N (π₁ (tmLazyRunV e N st0 k)) (π₂ (tmLazyRunV e N st0 k)) hNDk
      simp only [pair_unpair] at hst
      rw [tmLazyRunV_succ]
      exact ⟨hst.1, prefixSeq_trans hPrek hst.2.1,
        hst.2.2.trans (by rw [← add_assoc]; exact add_le_add_left hLhk 1)⟩) t) hND

private theorem tmLazyRunV_agrees_with_oracle {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {param e N x L0 t LFinal : V}
    (hOeq : ∀ q : V, OVal param q = by
      classical exact
        if validQueryHFS q ∧ queryLen q = N then
          if queryIdx q ∈ lookup1V LFinal (queryArg q) then 1 else 0
        else 0)
    (hND : NoDupSeq L0) (hPre : PrefixSeq (π₂ (tmLazyRunV e N ⟪initOracle x, L0⟫ t)) LFinal) :
    π₁ (tmLazyRunV e N ⟪initOracle x, L0⟫ t) = π₁ (execOracle OVal hO param e x t) := by
  let φ : ArithmeticSemisentence 7 :=
    “k t e N x L0 param. k ≤ t → ∃ c0 st0 st cf ex cf2,
      !initOracleDef c0 x ∧ !pairDef st0 c0 L0 ∧ !tmLazyRunDef.val st k e N st0 ∧
      !pi₁Def cf st ∧ !(execOracleBlueprint OValDef).resultDef.val ex k e x param ∧
      !pi₁Def cf2 ex ∧ cf = cf2”
  have hEx : ∀ ex k' : V, (execOracleBlueprint OValDef).resultDef.val.Evalb
      ![ex, k', e, x, param] ↔ ex = execOracle OVal hO param e x k' := fun ex k' => by
    have h := (execOracleConstruction OVal OValDef hO).result_defined_iff ![ex, k', e, x, param]
    have hf : (fun i : Fin 3 => (![ex, k', e, x, param] : Fin 5 → V) i.succ.succ) = ![e, x, param] :=
      funext fun ⟨i, hi⟩ => match i with
        | 0 | 1 | 2 => rfl
        | _ + 3 => absurd hi (by omega)
    rw [hf] at h
    simpa only [execOracle, Matrix.cons_val_zero, Matrix.cons_val_one] using h
  have hall : ∀ k : V, k ≤ t →
      π₁ (tmLazyRunV e N ⟪initOracle x, L0⟫ k) = π₁ (execOracle OVal hO param e x k) := fun k => by
    refine pa_ind_param φ ![t, e, N, x, L0, param]
      (fun k => k ≤ t → π₁ (tmLazyRunV e N ⟪initOracle x, L0⟫ k) = π₁ (execOracle OVal hO param e x k))
      (fun k => by ptm_evalb_simp [φ, tmLazyRunDef_eval, hEx])
      (fun _ => by
        rw [tmLazyRunV_zero]; simp [execOracle, execOracleConstruction])
      (fun k ih hk1 => by
        have hk : k ≤ t := le_trans le_self_add hk1
        have hEqK := ih hk
        obtain ⟨hNDk, _, _⟩ := tmLazyRunV_props e N ⟪initOracle x, L0⟫ k (by simpa using hND)
        obtain ⟨d, hd⟩ := le_iff_exists_add.mp hk1
        have hPreK1 : PrefixSeq (π₂ (tmLazyRunV e N ⟪initOracle x, L0⟫ (k + 1))) LFinal := by
          have hNDk1 := (tmLazyRunV_props e N ⟪initOracle x, L0⟫ (k + 1) (by simpa using hND)).1
          have hRem := (tmLazyRunV_props e N (tmLazyRunV e N ⟪initOracle x, L0⟫ (k + 1)) d hNDk1).2.1
          rw [← tmLazyRunV_add, ← hd] at hRem
          exact prefixSeq_trans hRem hPre
        have hStep := tmLazyStepV_agrees_with_oracle (OVal := OVal) (param := param)
          (e := e) (N := N) (cfg := π₁ (tmLazyRunV e N ⟪initOracle x, L0⟫ k))
          (L := π₂ (tmLazyRunV e N ⟪initOracle x, L0⟫ k)) (tr := π₂ (execOracle OVal hO param e x k))
          hOeq hNDk (by rw [pair_unpair, ← tmLazyRunV_succ]; exact hPreK1)
        rw [pair_unpair, ← tmLazyRunV_succ] at hStep
        rw [hStep, hEqK, pair_unpair]
        simp [execOracle, execOracleConstruction]) k
  exact hall t (le_refl t)

private theorem tmDefeatOneV_props {w N L : V} (hND : NoDupSeq L) :
    NoDupSeq (tmDefeatOneV w N L) ∧ PrefixSeq L (tmDefeatOneV w N L) ∧
    lh (tmDefeatOneV w N L) ≤ lh L + coefficient w * power (N + 2) (exponent w) + 2 := by
  classical
  let e := program w; let c := coefficient w; let k := exponent w
  let T := c * power (N + 2) k
  let st := tmLazyRunV e N ⟪initOracle (unaryWord N), L⟫ T
  obtain ⟨hND1, hPre1, hLh1⟩ := tmLazyRunV_props e N ⟪initOracle (unaryWord N), L⟫ T (by simpa using hND)
  simp only [pi₂_pair] at hPre1 hLh1
  have hDef : tmDefeatOneV w N L =
      if observeOracle e (π₁ st) = 2 then
        if lh (readWorkWord (π₁ st)) = 2 * N + 2 then
          insertKeyV (insertKeyV (π₂ st) (sliceWord (readWorkWord (π₁ st)) 0 (N + 1)))
            (sliceWord (readWorkWord (π₁ st)) (N + 1) (N + 1))
        else π₂ st
      else π₂ st := rfl
  rw [hDef]
  by_cases h2 : observeOracle e (π₁ st) = 2
  · simp only [h2, ↓reduceIte]
    by_cases hl : lh (readWorkWord (π₁ st)) = 2 * N + 2
    · simp only [hl, ↓reduceIte]
      let y := readWorkWord (π₁ st)
      obtain ⟨hND2, hPre2, hLh2, _⟩ := insertKeyV_props hND1 (sliceWord y 0 (N + 1))
      obtain ⟨hND3, hPre3, hLh3, _⟩ := insertKeyV_props hND2 (sliceWord y (N + 1) (N + 1))
      refine ⟨hND3, prefixSeq_trans hPre1 (prefixSeq_trans hPre2 hPre3), ?_⟩
      calc lh (insertKeyV (insertKeyV (π₂ st) (sliceWord y 0 (N + 1))) (sliceWord y (N + 1) (N + 1)))
          ≤ lh (insertKeyV (π₂ st) (sliceWord y 0 (N + 1))) + 1 := hLh3
        _ ≤ (lh (π₂ st) + 1) + 1 := add_le_add_left hLh2 1
        _ ≤ ((lh L + T) + 1) + 1 := add_le_add_left (add_le_add_left hLh1 1) 1
        _ = lh L + T + 2 := by rw [add_assoc (lh L + T), one_add_one_eq_two]
    · simp only [hl, ↓reduceIte]; exact ⟨hND1, hPre1, hLh1.trans le_self_add⟩
  · simp only [h2, ↓reduceIte]; exact ⟨hND1, hPre1, hLh1.trans le_self_add⟩

private theorem tmAdvTableV_props (N d : V) :
    NoDupSeq (tmAdvTableV N d) ∧ lh (tmAdvTableV N d) ≤ d * (d * power (N + 2) d + 2) ∧
    ∀ w ≤ d, PrefixSeq (tmAdvTableV N w) (tmAdvTableV N d) := by
  let φ : ArithmeticSemisentence 2 :=
    “d N. ∃ L l p, !tmAdvTableDef.val L d N ∧ !lhDef l L ∧ !powerDef.val p d (N + 2) ∧
      !ptmNoDupSeqDef L ∧ l ≤ d * (d * p + 2) ∧
      ∀ w ≤ d, ∃ Lw, !tmAdvTableDef.val Lw w N ∧ !ptmPrefixSeqDef Lw L”
  refine pa_ind_param φ ![N]
    (fun k => NoDupSeq (tmAdvTableV N k) ∧ lh (tmAdvTableV N k) ≤ k * (k * power (N + 2) k + 2) ∧
      ∀ w ≤ k, PrefixSeq (tmAdvTableV N w) (tmAdvTableV N k))
    (fun k => by ptm_evalb_simp [φ, tmAdvTableDef_eval, ptmNoDupSeqDef_eval, ptmPrefixSeqDef_eval])
    ⟨by simpa using noDupSeq_zero, by simp, fun w hw => by
      have hw0 : w = 0 := le_antisymm hw (Arithmetic.zero_le w)
      subst hw0; exact prefixSeq_refl (by simpa using sequence_zero)⟩
    (fun k ih => by
      obtain ⟨hNDk, hLhk, hPrek⟩ := ih
      obtain ⟨hND1, hPre1, hLh1⟩ := tmDefeatOneV_props (w := k) (N := N) hNDk
      rw [tmAdvTableV_succ]
      have hck : coefficient k ≤ k := le_trans (pi₁_le_self _) (pi₂_le_self _)
      have hkk : exponent k ≤ k := le_trans (pi₂_le_self _) (pi₂_le_self _)
      have hpow_le : power (N + 2) (exponent k) ≤ power (N + 2) k :=
        power_exp_mono (le_trans (by norm_num) (le_add_self : (2 : V) ≤ N + 2)) hkk
      have hpow_mono : power (N + 2) k ≤ power (N + 2) (k + 1) :=
        power_exp_mono (le_trans (by norm_num) (le_add_self : (2 : V) ≤ N + 2)) le_self_add
      have hTle : coefficient k * power (N + 2) (exponent k) ≤ k * power (N + 2) k :=
        mul_le_mul_v hck hpow_le
      refine ⟨hND1, ?_, fun w hw => ?_⟩
      · calc lh (tmDefeatOneV k N (tmAdvTableV N k))
            ≤ lh (tmAdvTableV N k) + coefficient k * power (N + 2) (exponent k) + 2 := hLh1
          _ ≤ k * (k * power (N + 2) k + 2) + k * power (N + 2) k + 2 :=
              add_le_add_left (add_le_add hLhk hTle) 2
          _ = (k + 1) * (k * power (N + 2) k + 2) := by rw [add_mul, one_mul, add_assoc]
          _ ≤ (k + 1) * ((k + 1) * power (N + 2) (k + 1) + 2) :=
              Arithmetic.mul_le_mul_left (add_le_add (mul_le_mul_v le_self_add hpow_mono) (le_refl 2))
      · rcases lt_or_eq_of_le hw with hlt | rfl
        · exact prefixSeq_trans (hPrek w (Arithmetic.lt_succ_iff_le.mp hlt)) hPre1
        · rw [tmAdvTableV_succ]; exact prefixSeq_refl hND1.1) d

/-- Every entry of `tmAdvTableV (triggerNBL d) d` fits strictly below `2^{triggerNBL d}`. -/
theorem tmAdvTableV_lookup_lt_pow2 (d u : V) :
    lookup1V (tmAdvTableV (triggerNBL d) d) u < power 2 (triggerNBL d) := by
  ptm_fast_pa V
  let N := triggerNBL d
  have hlh := (tmAdvTableV_props N d).2.1
  have hdom := (explicit_domination (((d + 2) * (d + 2) + 4) * power 2 d) d d).2
  have h1pow : (1 : V) ≤ power (N + 2) d :=
    one_le_power (le_trans (by norm_num) (le_add_self : (2 : V) ≤ N + 2)) d
  have hmul : d * (d * power (N + 2) d + 2) ≤ ((d + 2) * (d + 2) + 4) * power (N + 2) d := by
    calc d * (d * power (N + 2) d + 2)
        = d * d * power (N + 2) d + (2 * d) * 1 := by rw [mul_add, mul_assoc, mul_comm d 2, mul_one]
      _ ≤ d * d * power (N + 2) d + (2 * d) * power (N + 2) d :=
          add_le_add_right (Arithmetic.mul_le_mul_left h1pow) _
      _ ≤ ((d + 2) * (d + 2) + 4) * power (N + 2) d := by
          rw [← add_mul]; refine Arithmetic.mul_le_mul_right ?_
          rw [mul_add, add_mul, add_mul, mul_comm d 2]
          calc d * d + 2 * d ≤ d * d + 2 * d + (2 * d + (2 * 2 + 4)) := le_self_add
            _ = d * d + 2 * d + (2 * d + 2 * 2) + 4 := by simp only [add_assoc]
  have hN2 : N + 2 ≤ 2 * (N + 1) := by
    rw [two_mul]
    calc N + 2 = N + (1 + 1) := by rw [show (2 : V) = 1 + 1 by norm_num]
      _ = (N + 1) + 1 := (add_assoc N 1 1).symm
      _ ≤ (N + 1) + (N + 1) := add_le_add_right le_add_self _
  have hpow2 : ((d + 2) * (d + 2) + 4) * power (N + 2) d ≤
      (((d + 2) * (d + 2) + 4) * power 2 d) * power (N + 1) d := by
    calc ((d + 2) * (d + 2) + 4) * power (N + 2) d
        ≤ ((d + 2) * (d + 2) + 4) * power (2 * (N + 1)) d :=
          Arithmetic.mul_le_mul_left (power_base_mono hN2 d)
      _ = (((d + 2) * (d + 2) + 4) * power 2 d) * power (N + 1) d := by rw [mul_power, mul_assoc]
  exact lt_of_le_of_lt ((lookup1V_le_lh _ _).trans (hlh.trans (hmul.trans hpow2))) hdom

/-- Every physical two-tape candidate `w < d0` fails to output an `N`-bit collision under
`switchedTMPPPOracleV` on input `xN = unaryWord (triggerNBL d0)` (`lh xN = triggerNBL d0`). -/
theorem switchedTMPPPOracleV_defeats_lt {d0 w : V} (hd0 : leastProof.val.Evalb ![d0]) (hw : w < d0) :
    let N := triggerNBL d0
    let xN := unaryWord N
    ¬∃ y : V,
      evalWordCodeV switchedTMPPPOracleV switchedTMPPPOracle_defined 0 (program w) xN
        (coefficient w * power (lh xN + 2) (exponent w)) = y + 1 ∧
      Word y ∧ lh y = 2 * N + 2 ∧
      let u := sliceWord y 0 (N + 1)
      let v := sliceWord y (N + 1) (N + 1)
      u ≠ v ∧
      ∀ i < N,
        switchedTMPPPOracleV 0 (concatWord (unaryWord i ⁀' 0) u) =
          switchedTMPPPOracleV 0 (concatWord (unaryWord i ⁀' 0) v) := by
  classical
  ptm_fast_pa V
  intro N xN ⟨y, heval, hyW, hly, huv, hAgree⟩
  let u := sliceWord y 0 (N + 1)
  let v := sliceWord y (N + 1) (N + 1)
  have hlx : lh xN = N := lh_unaryWord N
  rw [hlx] at heval
  let LFinal := tmAdvTableV N d0
  have hOspec : ∀ q : V, switchedTMPPPOracleV 0 q =
      if validQueryHFS q ∧ queryLen q = N then
        if queryIdx q ∈ lookup1V LFinal (queryArg q) then 1 else 0
      else 0 := switchedTMPPPOracleV_at_trigger hd0 0
  have hNDw : NoDupSeq (tmAdvTableV N w) := (tmAdvTableV_props N w).1
  have hPreW1 : PrefixSeq (tmAdvTableV N (w + 1)) LFinal :=
    (tmAdvTableV_props N d0).2.2 (w + 1) (lt_iff_succ_le.mp hw)
  rw [tmAdvTableV_succ] at hPreW1
  let e := program w; let T := coefficient w * power (N + 2) (exponent w)
  let st := tmLazyRunV e N ⟪initOracle xN, tmAdvTableV N w⟫ T
  obtain ⟨hND1, _, _⟩ := tmLazyRunV_props e N ⟪initOracle xN, tmAdvTableV N w⟫ T (by simpa using hNDw)
  have hDefEq0 : tmDefeatOneV w N (tmAdvTableV N w) =
      if observeOracle e (π₁ st) = 2 then
        if lh (readWorkWord (π₁ st)) = 2 * N + 2 then
          insertKeyV (insertKeyV (π₂ st) (sliceWord (readWorkWord (π₁ st)) 0 (N + 1)))
            (sliceWord (readWorkWord (π₁ st)) (N + 1) (N + 1))
        else π₂ st
      else π₂ st := rfl
  have hPreL1 : PrefixSeq (π₂ st) (tmDefeatOneV w N (tmAdvTableV N w)) := by
    rw [hDefEq0]
    by_cases h2 : observeOracle e (π₁ st) = 2
    · simp only [h2, ↓reduceIte]
      by_cases hl : lh (readWorkWord (π₁ st)) = 2 * N + 2
      · simp only [hl, ↓reduceIte]
        let y' := readWorkWord (π₁ st)
        obtain ⟨hND2, hPre2, _, _⟩ := insertKeyV_props hND1 (sliceWord y' 0 (N + 1))
        exact prefixSeq_trans hPre2 (insertKeyV_props hND2 (sliceWord y' (N + 1) (N + 1))).2.1
      · simp only [hl, ↓reduceIte]; exact prefixSeq_refl hND1.1
    · simp only [h2, ↓reduceIte]; exact prefixSeq_refl hND1.1
  have hCfEq : π₁ st = π₁ (execOracle switchedTMPPPOracleV switchedTMPPPOracle_defined 0 e xN T) :=
    tmLazyRunV_agrees_with_oracle switchedTMPPPOracle_defined hOspec hNDw (prefixSeq_trans hPreL1 hPreW1)
  unfold evalWordCodeV at heval; dsimp only at heval
  by_cases h2 : observeOracle e (π₁ (execOracle switchedTMPPPOracleV switchedTMPPPOracle_defined 0 e xN T)) = 2
  · simp only [h2, ↓reduceIte, e, T] at heval
    have hyEq : readWorkWord (π₁ st) = y := by rw [hCfEq]; exact (add_left_inj 1).mp heval
    have h2St : observeOracle e (π₁ st) = 2 := hCfEq ▸ h2
    have hDefEq : tmDefeatOneV w N (tmAdvTableV N w) =
        insertKeyV (insertKeyV (π₂ st) u) v := by
      rw [hDefEq0]; simp only [h2St, ↓reduceIte, hyEq, hly, u, v]
    rw [hDefEq] at hPreW1
    obtain ⟨hND2, _, _, hNZ1⟩ := insertKeyV_props hND1 u
    obtain ⟨_, hPre3, _, _⟩ := insertKeyV_props hND2 v
    have hPre1F : PrefixSeq (insertKeyV (π₂ st) u) LFinal := prefixSeq_trans hPre3 hPreW1
    have hLF1NZ : lookup1V LFinal u ≠ 0 := by rw [lookup1V_mono_prefix hPre1F hNZ1]; exact hNZ1
    have huW : Word u := sliceWord_word hyW (by rw [zero_add, hly, two_mul]; exact add_le_add le_self_add (by norm_num))
    have hvW : Word v := sliceWord_word hyW (by
      rw [hly, two_mul]; exact le_of_eq (by rw [show (2 : V) = 1 + 1 by norm_num]; ac_rfl))
    have hLFeq : lookup1V LFinal u = lookup1V LFinal v := by
      refine mem_ext fun i => ?_
      by_cases hi : i < N
      · have hpu := parseQuery_concat_unary_zero huW (sliceWord_lh _ _ _) hi
        have hpv := parseQuery_concat_unary_zero hvW (sliceWord_lh _ _ _) hi
        have hAg : switchedTMPPPOracleV 0 (concatWord (unaryWord i ⁀' 0) u) =
            switchedTMPPPOracleV 0 (concatWord (unaryWord i ⁀' 0) v) := hAgree i hi
        rw [hOspec _, hOspec _] at hAg
        simp only [hpu.1, hpu.2.2.2, hpv.1, hpv.2.2.2, and_self, ↓reduceIte,
          hpu.2.1, hpu.2.2.1, hpv.2.1, hpv.2.2.1] at hAg
        by_cases hmu : i ∈ lookup1V LFinal u <;> by_cases hmv : i ∈ lookup1V LFinal v <;>
          simp [hmu, hmv, Arithmetic.one_ne_zero] at hAg ⊢
      · have hltU : lookup1V LFinal u < Exp.exp N := by
          rw [← power_two_eq_exp]; exact tmAdvTableV_lookup_lt_pow2 d0 u
        have hltV : lookup1V LFinal v < Exp.exp N := by
          rw [← power_two_eq_exp]; exact tmAdvTableV_lookup_lt_pow2 d0 v
        exact iff_of_false (fun hm => hi (lt_exp_iff.mp hltU i hm)) (fun hm => hi (lt_exp_iff.mp hltV i hm))
    exact huv (lookup1V_inj_of_noDup hLF1NZ hLFeq)
  · simp only [h2, ↓reduceIte, e, T] at heval
    exact absurd heval.symm (Arithmetic.succ_ne_zero y)

end SwitchedTMPPPOraclePeano

/-! ### Part 4C: Linear-Step Physical Baseline & Tape-Patching Solvers (`baseTMPPPSolverCode`, `patchTMWordCode`) -/

private def patchRowDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “r N yS q. ∃ B qW qEnd,
    B = 7 * N + 7 ∧ qW = 3 * N + 2 ∧ qEnd = 7 * N + 6 ∧
    ((q < 3 * N ∧
      ((∃ j <⁺ q, q = 3 * j ∧ ∃ p0 p1, !packDef p0 (B + 3) (B + 3) 5 ∧ !packDef p1 (q + 1) (q + 1) 9 ∧ !hfsRowWDef r p0 p1 p1) ∨
       (∃ j <⁺ q, q = 3 * j + 1 ∧ ∃ p0, !packDef p0 (q + 1) (q + 1) 7 ∧ !hfsRowAllDef r p0) ∨
       (∃ j <⁺ q, q = 3 * j + 2 ∧ ∃ p0, !packDef p0 (q + 1) (q + 1) 2 ∧ !hfsRowAllDef r p0))) ∨
     (q = 3 * N ∧ ∃ p0 p1, !packDef p0 (3 * N + 1) (3 * N + 1) 3 ∧ !packDef p1 (B + 1) (B + 1) 9 ∧ !hfsRowWDef r p0 p1 p1) ∨
     (q = 3 * N + 1 ∧ ∃ p0, !packDef p0 qW qW 3 ∧ !hfsRowAllDef r p0) ∨
     (qW ≤ q ∧ q < qEnd ∧
      ((∃ j <⁺ q, q = qW + 2 * j ∧ ∃ idx b op p0, !subDef idx (2 * N + 2) (j + 1) ∧ !znthDef b yS idx ∧
          ((b = 0 ∧ op = 4) ∨ (b ≠ 0 ∧ op = 5)) ∧ !packDef p0 (q + 1) (q + 1) op ∧ !hfsRowAllDef r p0) ∨
       (∃ j <⁺ q, q = qW + 2 * j + 1 ∧ ∃ p0, !packDef p0 (q + 1) (q + 1) 1 ∧ !hfsRowAllDef r p0))) ∨
     (q = qEnd ∧ ∃ p0, !packDef p0 (B + 11) (B + 11) 5 ∧ !hfsRowAllDef r p0) ∨
     (B ≤ q ∧ ∃ d, !subDef d q B ∧ !fallbackRowDef r B d))”

/-- `PR.Blueprint` constructing the `(7 * N + 19)`-state linear-step tape-patching machine
`patchTMWordCode N yStar` by prepending rows from `q = 7 * N + 18` down to `0`. -/
def patchTMBuildBlueprint : PR.Blueprint 2 where
  zero := .mkSigma “z N yS. z = 0”
  succ := .mkSigma “u z k N yS. ∃ q row, !subDef q (7 * N + 19) (k + 1) ∧
    !patchRowDef row N yS q ∧ !adjoinDef u row z”

section LinearStepTM
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]

private noncomputable def patchRow (N yStar q : V) : V := by
  classical
  let B := 7 * N + 7
  let qW := 3 * N + 2
  let qEnd := 7 * N + 6
  exact if q < 3 * N then
    if ∃ j : V, q = 3 * j then hfsRowW (pack (B + 3) (B + 3) 5) (pack (q + 1) (q + 1) 9) (pack (q + 1) (q + 1) 9)
    else if ∃ j : V, q = 3 * j + 1 then hfsRowAll (pack (q + 1) (q + 1) 7)
    else hfsRowAll (pack (q + 1) (q + 1) 2)
  else if q = 3 * N then hfsRowW (pack (3 * N + 1) (3 * N + 1) 3) (pack (B + 1) (B + 1) 9) (pack (B + 1) (B + 1) 9)
  else if q = 3 * N + 1 then hfsRowAll (pack qW qW 3)
  else if qW ≤ q ∧ q < qEnd then
    if h : ∃ j : V, q = qW + 2 * j then
      let j := Classical.choose h
      let op : V := if znth yStar ((2 * N + 2) - (j + 1)) = 0 then 4 else 5
      hfsRowAll (pack (q + 1) (q + 1) op)
    else hfsRowAll (pack (q + 1) (q + 1) 1)
  else if q = qEnd then hfsRowAll (pack (B + 11) (B + 11) 5)
  else fallbackRow B (q - B)

private theorem div3_cases (q : V) :
    (∃ j : V, q = 3 * j) ∨ (∃ j : V, q = 3 * j + 1) ∨ (∃ j : V, q = 3 * j + 2) := by
  ptm_fast_pa V
  let φ : ArithmeticSemisentence 1 :=
    “q. (∃ j <⁺ q, q = 3 * j) ∨ (∃ j <⁺ q, q = 3 * j + 1) ∨ (∃ j <⁺ q, q = 3 * j + 2)”
  have h := pa_ind_param φ ![]
    (fun q => (∃ j ≤ q, q = 3 * j) ∨ (∃ j ≤ q, q = 3 * j + 1) ∨ (∃ j ≤ q, q = 3 * j + 2))
    (fun q => by ptm_evalb_simp [φ])
    (Or.inl ⟨0, le_refl 0, by simp⟩)
    (fun k ih => by
      rcases ih with ⟨j, hjk, rfl⟩ | ⟨j, hjk, rfl⟩ | ⟨j, hjk, rfl⟩
      · exact Or.inr (Or.inl ⟨j, hjk.trans le_self_add, rfl⟩)
      · exact Or.inr (Or.inr ⟨j, hjk.trans le_self_add, by rw [add_assoc, one_add_one_eq_two]⟩)
      · exact Or.inl ⟨j + 1, add_le_add_left hjk 1, by
          rw [mul_add, mul_one, add_assoc]; norm_num⟩) q
  rcases h with ⟨j, _, hq⟩ | ⟨j, _, hq⟩ | ⟨j, _, hq⟩
  · exact Or.inl ⟨j, hq⟩
  · exact Or.inr (Or.inl ⟨j, hq⟩)
  · exact Or.inr (Or.inr ⟨j, hq⟩)

private theorem div2_cases (d : V) : (∃ j : V, d = 2 * j) ∨ (∃ j : V, d = 2 * j + 1) := by
  ptm_fast_pa V
  let φ : ArithmeticSemisentence 1 := “d. (∃ j <⁺ d, d = 2 * j) ∨ (∃ j <⁺ d, d = 2 * j + 1)”
  have h := pa_ind_param φ ![] (fun d => (∃ j ≤ d, d = 2 * j) ∨ (∃ j ≤ d, d = 2 * j + 1))
    (fun d => by ptm_evalb_simp [φ]) (Or.inl ⟨0, le_refl 0, by simp⟩)
    (fun k ih => by
      rcases ih with ⟨j, hjk, rfl⟩ | ⟨j, hjk, rfl⟩
      · exact Or.inr ⟨j, hjk.trans le_self_add, rfl⟩
      · exact Or.inl ⟨j + 1, add_le_add_left hjk 1, by rw [mul_add, mul_one, add_assoc, one_add_one_eq_two]⟩) d
  rcases h with ⟨j, _, hd⟩ | ⟨j, _, hd⟩
  · exact Or.inl ⟨j, hd⟩
  · exact Or.inr ⟨j, hd⟩

private theorem three_mul_disjoint (a b : V) :
    3 * a ≠ 3 * b + 1 ∧ 3 * a ≠ 3 * b + 2 ∧ 3 * a + 1 ≠ 3 * b + 2 := by
  ptm_fast_pa V
  have hDiff : ∀ x y r : V, 0 < r → r < 3 → 3 * x ≠ 3 * y + r := by
    intro x y r hr0 hr3 heq
    rcases lt_trichotomy x y with hlt | rfl | hgt
    · have hle : 3 * x + 3 ≤ 3 * y := by
        calc 3 * x + 3 = 3 * (x + 1) := by rw [mul_add, mul_one]
          _ ≤ 3 * y := Arithmetic.mul_le_mul_left (lt_iff_succ_le.mp hlt)
      have hle2 : 3 * x + 3 ≤ 3 * x := by
        calc 3 * x + 3 ≤ 3 * y := hle
          _ ≤ 3 * y + r := le_self_add
          _ = 3 * x := heq.symm
      exact not_lt_of_ge hle2 (lt_add_of_pos_right (3 * x) (by norm_num : (0 : V) < 3))
    · exact ne_of_gt hr0 ((add_right_inj (3 * x)).mp (by simpa using heq.symm))
    · have hle : 3 * y + 3 ≤ 3 * x := by
        calc 3 * y + 3 = 3 * (y + 1) := by rw [mul_add, mul_one]
          _ ≤ 3 * x := Arithmetic.mul_le_mul_left (lt_iff_succ_le.mp hgt)
      exact not_lt_of_ge hle (heq ▸ add_lt_add_right hr3 (3 * y))
  exact ⟨hDiff a b 1 (by norm_num) (by norm_num), hDiff a b 2 (by norm_num) (by norm_num), fun h => by
    have h1 : 3 * a + 1 = (3 * b + 1) + 1 := by rw [h, add_assoc, one_add_one_eq_two]
    exact hDiff a b 1 (by norm_num) (by norm_num) ((add_left_inj 1).mp h1)⟩

private theorem two_mul_disjoint (a b : V) : 2 * a ≠ 2 * b + 1 := by
  ptm_fast_pa V; intro heq
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hle : 2 * a + 2 ≤ 2 * b := by
      calc 2 * a + 2 = 2 * (a + 1) := by rw [mul_add, mul_one]
        _ ≤ 2 * b := Arithmetic.mul_le_mul_left (lt_iff_succ_le.mp hlt)
    have hle2 : 2 * a + 2 ≤ 2 * a := by
      calc 2 * a + 2 ≤ 2 * b := hle
        _ ≤ 2 * b + 1 := le_self_add
        _ = 2 * a := heq.symm
    exact not_lt_of_ge hle2 (lt_add_of_pos_right (2 * a) (by norm_num : (0 : V) < 2))
  · exact Arithmetic.one_ne_zero ((add_right_inj (2 * a)).mp (by simpa using heq.symm))
  · have hle : 2 * b + 2 ≤ 2 * a := by
      calc 2 * b + 2 = 2 * (b + 1) := by rw [mul_add, mul_one]
        _ ≤ 2 * a := Arithmetic.mul_le_mul_left (lt_iff_succ_le.mp hgt)
    exact not_lt_of_ge hle (heq ▸ add_lt_add_right (by norm_num) (2 * b))

private theorem two_mul_inj {a b : V} (h : 2 * a = 2 * b) : a = b := by
  ptm_fast_pa V
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exfalso; exact not_le_of_gt (by calc 2 * a < 2 * a + 2 := lt_add_of_pos_right _ (by norm_num)
      _ = 2 * (a + 1) := by rw [mul_add, mul_one]
      _ ≤ 2 * b := Arithmetic.mul_le_mul_left (lt_iff_succ_le.mp hlt)) (le_of_eq h.symm)
  · rfl
  · exfalso; exact not_le_of_gt (by calc 2 * b < 2 * b + 2 := lt_add_of_pos_right _ (by norm_num)
      _ = 2 * (b + 1) := by rw [mul_add, mul_one]
      _ ≤ 2 * a := Arithmetic.mul_le_mul_left (lt_iff_succ_le.mp hgt)) (le_of_eq h)

private theorem patchRowDef_eval (r N yStar q : V) :
    patchRowDef.val.Evalb ![r, N, yStar, q] ↔ r = patchRow N yStar q := by
  classical
  ptm_fast_pa V
  have hAll : ∀ a b : V, hfsRowAllDef.val.Evalb ![a, b] ↔ a = hfsRowAll b := fun a b => by
    ptm_evalb_simp [hfsRowAllDef, hfsRowAll]
  have hW : ∀ a i0 i1 i2 : V, hfsRowWDef.val.Evalb ![a, i0, i1, i2] ↔ a = hfsRowW i0 i1 i2 := fun a i0 i1 i2 => by
    ptm_evalb_simp [hfsRowWDef, hfsRowW]
  have hQ : ∀ a i0 i1 i2 : V, hfsRowQDef.val.Evalb ![a, i0, i1, i2] ↔ a = hfsRowQ i0 i1 i2 := fun a i0 i1 i2 => by
    ptm_evalb_simp [hfsRowQDef, hfsRowQ]
  have hFb : ∀ a B j : V, fallbackRowDef.val.Evalb ![a, B, j] ↔ a = fallbackRow B j := fun a B j => by
    ptm_evalb_simp [fallbackRowDef, hAll, hW, hQ]
    unfold fallbackRow
    by_cases h11 : (11 : V) ≤ j
    · have hne : ∀ k : V, k < 11 → j ≠ k := fun k hk h => not_le_of_gt (h ▸ hk) h11
      simp [h11, hne 0 (by norm_num), hne 1 (by norm_num), hne 2 (by norm_num), hne 3 (by norm_num),
        hne 4 (by norm_num), hne 5 (by norm_num), hne 6 (by norm_num), hne 7 (by norm_num),
        hne 8 (by norm_num), hne 9 (by norm_num), hne 10 (by norm_num)]
    · have hj := lt_of_not_ge h11
      have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨
          j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := by
        rcases zero_or_succ j with rfl | ⟨j1, rfl⟩; · exact Or.inl rfl
        rcases zero_or_succ j1 with rfl | ⟨j2, rfl⟩; · exact Or.inr (Or.inl (by simp))
        rcases zero_or_succ j2 with rfl | ⟨j3, rfl⟩; · exact Or.inr (Or.inr (Or.inl (by norm_num)))
        rcases zero_or_succ j3 with rfl | ⟨j4, rfl⟩; · exact Or.inr (Or.inr (Or.inr (Or.inl (by norm_num))))
        rcases zero_or_succ j4 with rfl | ⟨j5, rfl⟩; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by norm_num)))))
        rcases zero_or_succ j5 with rfl | ⟨j6, rfl⟩; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by norm_num))))))
        rcases zero_or_succ j6 with rfl | ⟨j7, rfl⟩; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by norm_num)))))))
        rcases zero_or_succ j7 with rfl | ⟨j8, rfl⟩; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by norm_num))))))))
        rcases zero_or_succ j8 with rfl | ⟨j9, rfl⟩; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by norm_num)))))))))
        rcases zero_or_succ j9 with rfl | ⟨j10, rfl⟩; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by norm_num))))))))))
        rcases zero_or_succ j10 with rfl | ⟨j11, rfl⟩; · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by norm_num))))))))))
        exfalso; exact not_le_of_gt hj (by
          rw [show (11 : V) = 0 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 by norm_num]
          exact add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left
            (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left
              (add_le_add_left (Arithmetic.zero_le j11) 1) 1) 1) 1) 1) 1) 1) 1) 1) 1) 1)
      rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  ptm_evalb_simp [patchRowDef, hAll, hW, hQ, hFb]
  unfold patchRow; dsimp only
  let B := 7 * N + 7; let qW := 3 * N + 2; let qEnd := 7 * N + 6
  have h1 : 3 * N < 3 * N + 1 := lt_add_one _
  have h2 : 3 * N + 1 < qW := by dsimp only [qW]; rw [show (2 : V) = 1 + 1 by norm_num, ← add_assoc]; exact lt_add_one _
  have h3 : qW < qEnd := by
    dsimp only [qW, qEnd]; rw [show (7 : V) = 3 + 4 by norm_num, add_mul, show (6 : V) = 2 + 4 by norm_num]
    calc 3 * N + 2 < 3 * N + 2 + 4 := lt_add_of_pos_right _ (by norm_num)
      _ ≤ 3 * N + 4 * N + (2 + 4) := by have : 3 * N + 2 + 4 ≤ 3 * N + 2 + 4 + 4 * N := le_self_add; exact this.trans (le_of_eq (by ac_rfl))
  have h4 : qEnd < B := by dsimp only [qEnd, B]; rw [show (7 : V) = 6 + 1 by norm_num, ← add_assoc]; exact lt_add_one _
  by_cases hc1 : q < 3 * N
  · have hn2 : q ≠ 3 * N := ne_of_lt hc1
    have hn3 : q ≠ 3 * N + 1 := ne_of_lt (lt_trans hc1 h1)
    have hn4 : ¬(qW ≤ q) := not_le.mpr (lt_trans hc1 (lt_trans h1 h2))
    have hn5 : q ≠ qEnd := ne_of_lt (lt_trans hc1 (lt_trans h1 (lt_trans h2 h3)))
    have hn6 : ¬(B ≤ q) := not_le.mpr (lt_trans hc1 (lt_trans h1 (lt_trans h2 (lt_trans h3 h4))))
    simp only [qW, qEnd, B] at hn4 hn5 hn6 ⊢
    simp only [hc1, hn2, hn3, hn4, hn5, hn6, false_and, true_and, false_or, or_false, ↓reduceIte]
    rcases div3_cases q with ⟨j, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have hjle : j ≤ 3 * j := by rw [show (3 : V) = 1 + 2 by norm_num, add_mul, one_mul]; exact le_self_add
      have hne1 : ¬∃ k : V, 3 * j = 3 * k + 1 := fun ⟨k, hk⟩ => (three_mul_disjoint j k).1 hk
      have hne2 : ¬∃ k : V, 3 * j = 3 * k + 2 := fun ⟨k, hk⟩ => (three_mul_disjoint j k).2.1 hk
      simp only [show ∃ k : V, 3 * j = 3 * k from ⟨j, rfl⟩, ↓reduceIte]
      constructor
      · rintro (⟨_, _, _, hr⟩ | ⟨k, _, hk, _⟩ | ⟨k, _, hk, _⟩)
        · exact hr
        · exact absurd hk (three_mul_disjoint j k).1
        · exact absurd hk (three_mul_disjoint j k).2.1
      · intro hr; exact Or.inl ⟨j, hjle, rfl, hr⟩
    · have hjle : j ≤ 3 * j + 1 :=
        (show j ≤ 3 * j by rw [show (3 : V) = 1 + 2 by norm_num, add_mul, one_mul]; exact le_self_add).trans le_self_add
      have hne0 : ¬∃ k : V, 3 * j + 1 = 3 * k := fun ⟨k, hk⟩ => (three_mul_disjoint k j).1 hk.symm
      simp only [hne0, show ∃ k : V, 3 * j + 1 = 3 * k + 1 from ⟨j, rfl⟩, ↓reduceIte]
      constructor
      · rintro (⟨k, _, hk, _⟩ | ⟨_, _, _, hr⟩ | ⟨k, _, hk, _⟩)
        · exact absurd hk.symm (three_mul_disjoint k j).1
        · exact hr
        · exact absurd hk (three_mul_disjoint j k).2.2
      · intro hr; exact Or.inr (Or.inl ⟨j, hjle, rfl, hr⟩)
    · have hjle : j ≤ 3 * j + 2 :=
        (show j ≤ 3 * j by rw [show (3 : V) = 1 + 2 by norm_num, add_mul, one_mul]; exact le_self_add).trans le_self_add
      have hne0 : ¬∃ k : V, 3 * j + 2 = 3 * k := fun ⟨k, hk⟩ => (three_mul_disjoint k j).2.1 hk.symm
      have hne1 : ¬∃ k : V, 3 * j + 2 = 3 * k + 1 := fun ⟨k, hk⟩ => (three_mul_disjoint k j).2.2 hk.symm
      simp only [hne0, hne1, ↓reduceIte]
      constructor
      · rintro (⟨k, _, hk, _⟩ | ⟨k, _, hk, _⟩ | ⟨_, _, _, hr⟩)
        · exact absurd hk.symm (three_mul_disjoint k j).2.1
        · exact absurd hk.symm (three_mul_disjoint k j).2.2
        · exact hr
      · intro hr; exact Or.inr (Or.inr ⟨j, hjle, rfl, hr⟩)
  · by_cases hc2 : q = 3 * N
    · subst hc2
      simp only [qW, qEnd, B] at h1 h2 h3 h4 ⊢
      simp only [_root_.lt_irrefl, ne_of_lt h1, not_le.mpr (lt_trans h1 h2), ne_of_lt (lt_trans h1 (lt_trans h2 h3)),
        not_le.mpr (lt_trans h1 (lt_trans h2 (lt_trans h3 h4))), false_and, true_and, false_or, or_false, ↓reduceIte]
    · by_cases hc3 : q = 3 * N + 1
      · subst hc3
        simp only [qW, qEnd, B] at h1 h2 h3 h4 ⊢
        simp only [not_lt.mpr (le_of_lt h1), (ne_of_lt h1).symm, not_le.mpr h2, ne_of_lt (lt_trans h2 h3),
          not_le.mpr (lt_trans h2 (lt_trans h3 h4)), false_and, true_and, false_or, or_false, ↓reduceIte]
      · by_cases hc4 : qW ≤ q ∧ q < qEnd
        · have hn5 : q ≠ qEnd := ne_of_lt hc4.2
          have hn6 : ¬(B ≤ q) := not_le.mpr (lt_trans hc4.2 h4)
          simp only [qW, qEnd, B] at hc4 hn5 hn6 ⊢
          simp only [hc1, hc2, hc3, hc4.1, hc4.2, hn5, hn6, false_and, true_and, false_or, or_false, ↓reduceIte]
          obtain ⟨d, rfl⟩ := le_iff_exists_add.mp hc4.1
          rcases div2_cases d with ⟨j, rfl⟩ | ⟨j, rfl⟩
          · have hEx : ∃ k : V, qW + 2 * j = qW + 2 * k := ⟨j, rfl⟩
            have hChoose : Classical.choose hEx = j := two_mul_inj ((add_right_inj qW).mp (Classical.choose_spec hEx).symm)
            have hjle : j ≤ qW + 2 * j := (show j ≤ 2 * j by rw [two_mul]; exact le_self_add).trans le_add_self
            simp only [qW] at hEx hChoose hjle
            simp only [hEx, ↓reduceDIte, hChoose]
            constructor
            · rintro (⟨k, _, hk, hBit⟩ | ⟨k, _, hk⟩)
              · have hkj : k = j := two_mul_inj ((add_right_inj (3 * N + 2)).mp hk.symm)
                rw [hkj] at hBit
                obtain ⟨op, hBit, hr⟩ := hBit
                rcases hBit with ⟨h0, rfl⟩ | ⟨h0, rfl⟩ <;> simp [h0, hr]
              · exact absurd ((add_right_inj (3 * N + 2)).mp (by rw [← add_assoc]; exact hk.1)) (two_mul_disjoint j k)
            · intro hr; left; refine ⟨j, hjle, rfl, ?_⟩
              by_cases h0 : znth yStar ((2 * N + 2) - (j + 1)) = 0
              · exact ⟨4, Or.inl ⟨h0, rfl⟩, by simpa [h0] using hr⟩
              · exact ⟨5, Or.inr ⟨h0, rfl⟩, by simpa [h0] using hr⟩
          · have hNo : ¬∃ k : V, qW + (2 * j + 1) = qW + 2 * k := fun ⟨k, hk⟩ =>
              two_mul_disjoint k j ((add_right_inj qW).mp hk).symm
            have hjle : j ≤ qW + (2 * j + 1) :=
              ((show j ≤ 2 * j by rw [two_mul]; exact le_self_add).trans le_self_add).trans le_add_self
            simp only [qW] at hNo hjle
            simp only [hNo, ↓reduceDIte]
            constructor
            · rintro (⟨k, _, hk, _⟩ | ⟨_, _, _, hr⟩)
              · exact absurd ⟨k, hk⟩ hNo
              · exact hr
            · intro hr; right; exact ⟨j, hjle, by ac_rfl, hr⟩
        · by_cases hc5 : q = qEnd
          · subst hc5
            simp only [qW, qEnd, B] at hc1 hc2 hc3 h4 ⊢
            simp only [hc1, hc2, hc3, _root_.lt_irrefl, and_false, not_le.mpr h4, false_and, true_and, false_or, or_false, ↓reduceIte]
          · have hc6 : B ≤ q := by
              by_contra hlt; have hqB : q < B := lt_of_not_ge hlt
              have hqLeEnd : q ≤ qEnd := lt_succ_iff_le.mp (by dsimp only [B, qEnd] at hqB ⊢; rwa [show (7 : V) = 6 + 1 by norm_num, ← add_assoc] at hqB)
              have hqLtEnd : q < qEnd := lt_of_le_of_ne hqLeEnd hc5
              have hqGeQW : qW ≤ q := by
                have h1' : 3 * N ≤ q := le_of_not_gt hc1
                have h2' : 3 * N + 1 ≤ q := lt_iff_succ_le.mp (lt_of_le_of_ne h1' (Ne.symm hc2))
                have h3' : 3 * N + 2 ≤ q := by
                  rw [show (2 : V) = 1 + 1 by norm_num, ← add_assoc]
                  exact lt_iff_succ_le.mp (lt_of_le_of_ne h2' (Ne.symm hc3))
                exact h3'
              exact hc4 ⟨hqGeQW, hqLtEnd⟩
            simp only [qW, qEnd, B] at hc1 hc2 hc3 hc4 hc5 hc6 ⊢
            simp only [hc1, hc2, hc3, hc4, hc5, hc6, false_and, true_and, false_or, or_false, ↓reduceIte]
            exact ⟨fun h => h.elim (fun h' => absurd ⟨h'.1, h'.2.1⟩ hc4) id, Or.inr⟩

private noncomputable def patchTMBuildConstruction : PR.Construction V patchTMBuildBlueprint where
  zero := fun _ => 0
  succ := fun v k z => patchRow (v 0) (v 1) ((7 * v 0 + 19) - (k + 1)) ∷ z
  zero_defined := .mk fun _ => by ptm_evalb_simp [patchTMBuildBlueprint]
  succ_defined := .mk fun v => by ptm_evalb_simp [patchTMBuildBlueprint, patchRowDef_eval]

/-- Genuine linear-step `(7 * N + 19)`-state physical two-tape patching machine `patchTMWordCode N yStar`
constructed in `Peano`: scans `x` bit-by-bit, writes `yStar` cell-by-cell onto `wR` in `4 * N + 4`
physical write/shift transitions on `lh x = N`, and runs the 12-state fallback on `lh x ≠ N`. -/
noncomputable def patchTMWordCode (N yStar : V) : V :=
  patchTMBuildConstruction.result ![N, yStar] (7 * N + 19)

private theorem patchTMWordCode_rows (N yStar : V) :
    len (patchTMWordCode N yStar) = 7 * N + 19 ∧
    ∀ q < 7 * N + 19, nth (patchTMWordCode N yStar) q = patchRow N yStar q := by
  ptm_fast_pa V
  let L := 7 * N + 19
  let iter : V → V := fun m => patchTMBuildConstruction.result ![N, yStar] m
  let φ : ArithmeticSemisentence 3 :=
    “m N yS. ∃ e le, !patchTMBuildBlueprint.resultDef.val e m N yS ∧ !lenDef le e ∧
      (m ≤ 7 * N + 19 → le = m ∧ ∀ i < m, ∃ q row, !subDef q (7 * N + 19) m ∧
        !patchRowDef row N yS (q + i) ∧ !nthDef row e i)”
  have hInd : ∀ m : V, m ≤ L → len (iter m) = m ∧ ∀ i < m, nth (iter m) i = patchRow N yStar (L - m + i) :=
    pa_ind_param φ ![N, yStar]
      (fun m => m ≤ L → len (iter m) = m ∧ ∀ i < m, nth (iter m) i = patchRow N yStar (L - m + i))
      (fun m => by
        have hRes : ∀ r : V, patchTMBuildBlueprint.resultDef.val.Evalb ![r, m, N, yStar] ↔ r = iter m := fun r => by
          have h := (patchTMBuildConstruction (V := V)).result_defined_iff ![r, m, N, yStar]
          have hf : (fun i : Fin 2 => (![r, m, N, yStar] : Fin 4 → V) i.succ.succ) = ![N, yStar] :=
            funext fun ⟨i, hi⟩ => match i with | 0 | 1 => rfl | _ + 2 => absurd hi (by omega)
          rw [hf] at h; simpa only [iter, Matrix.cons_val_zero, Matrix.cons_val_one] using h
        ptm_evalb_simp [φ, hRes, patchRowDef_eval, L]
        exact ⟨fun h hm => ⟨(h hm).1, fun i hi => ((h hm).2 i hi).symm⟩,
          fun h hm => ⟨(h hm).1, fun i hi => ((h hm).2 i hi).symm⟩⟩)
      (fun _ => ⟨by simp [iter, patchTMBuildConstruction], fun i hi => absurd hi (not_lt_of_ge (Arithmetic.zero_le i))⟩)
      (fun m ih hm1 => by
        have hm : m ≤ L := le_self_add.trans hm1
        obtain ⟨hLm, hNm⟩ := ih hm
        have hS : iter (m + 1) = patchRow N yStar (L - (m + 1)) ∷ iter m := by
          simp [iter, patchTMBuildConstruction, L]
        refine ⟨by rw [hS, len_adjoin, hLm], fun i hi => ?_⟩
        rw [hS]
        rcases zero_or_succ i with rfl | ⟨j, rfl⟩
        · rw [nth_adjoin_zero, add_zero]
        · rw [nth_adjoin_succ, hNm j ((add_lt_add_iff_right 1).mp (by simpa using hi))]
          congr 1
          have h1 := sub_add_self_of_le hm1
          have h2 := sub_add_self_of_le hm
          have hSub : L - m = (L - (m + 1)) + 1 := (add_left_inj m).mp
            (h2.trans (by calc L = (L - (m + 1)) + (m + 1) := h1.symm
              _ = ((L - (m + 1)) + 1) + m := by ac_rfl))
          rw [hSub]; ac_rfl)
  obtain ⟨hLen, hNth⟩ := hInd L (le_refl L)
  refine ⟨hLen, fun q hq => ?_⟩
  have h0 := hNth q hq
  rw [Arithmetic.sub_self, zero_add] at h0
  exact h0

/-- Execution theorem for the linear-step tape-patching machine `patchTMWordCode N yStar`:
for any normalized `(2 * N + 2)`-bit witness `yStar` and any normalized binary input `x`,
`patchTMWordCode N yStar` halts within `10 * power (lh x + 2) 1` physical two-tape transitions,
writing `yStar` cell-by-cell onto the work tape on `lh x = N` and outputting
`canonTMPPPWitness (lh x)` on `lh x ≠ N`. -/
theorem patchTMWordCode_execV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (param N yStar x : V)
    (hy : Word yStar) (hly : lh yStar = 2 * N + 2) (hx : Word x) :
    evalWordCodeV OVal hO param (patchTMWordCode N yStar) x (10 * power (lh x + 2) 1) =
      (by classical exact if lh x = N then yStar else canonTMPPPWitness (lh x)) + 1 := by
  classical
  ptm_fast_pa V
  let e := patchTMWordCode N yStar
  let B := 7 * N + 7
  let qW := 3 * N + 2
  let qEnd := 7 * N + 6
  obtain ⟨hLenE, hNthE⟩ := patchTMWordCode_rows N yStar
  have hLenFb : B + 12 ≤ len e := by
    rw [hLenE]; dsimp only [B]; rw [add_assoc]; norm_num
  have hRowsFb : ∀ j < (12 : V), nth e (B + j) = fallbackRow B j := fun j hj => by
    have hqLt : B + j < 7 * N + 19 := lt_of_lt_of_le (add_lt_add_right hj B)
      (by show (7 * N + 7) + 12 ≤ 7 * N + 19; rw [add_assoc]; norm_num)
    rw [hNthE (B + j) hqLt]; unfold patchRow; dsimp only
    have h3N : ¬(B + j < 3 * N) := not_lt.mpr (le_trans (Arithmetic.mul_le_mul_right (by norm_num)) (le_self_add.trans le_self_add))
    have hEq3N : B + j ≠ 3 * N := ne_of_gt (lt_of_lt_of_le (by
      calc 3 * N < 3 * N + 7 := lt_add_of_pos_right _ (by norm_num)
        _ ≤ 7 * N + 7 := add_le_add_left (Arithmetic.mul_le_mul_right (by norm_num)) 7) le_self_add)
    have hEq3N1 : B + j ≠ 3 * N + 1 := ne_of_gt (lt_of_lt_of_le (by
      calc 3 * N + 1 < 3 * N + 7 := add_lt_add_right (by norm_num) _
        _ ≤ 7 * N + 7 := add_le_add_left (Arithmetic.mul_le_mul_right (by norm_num)) 7) le_self_add)
    have hNotW : ¬(qW ≤ B + j ∧ B + j < qEnd) := fun h => not_lt_of_ge (by
      dsimp only [qEnd, B]; exact (add_le_add_right (by norm_num) (7 * N)).trans le_self_add) h.2
    have hNeEnd : B + j ≠ qEnd := ne_of_gt (lt_of_lt_of_le (by dsimp only [qEnd, B]; exact add_lt_add_right (by norm_num) _) le_self_add)
    simp only [qW, qEnd, B] at h3N hEq3N hEq3N1 hNotW hNeEnd ⊢
    simp only [h3N, hEq3N, hEq3N1, hNotW, hNeEnd, ↓reduceIte, show (7 * N + 7) + j - (7 * N + 7) = j by rw [add_comm, add_sub_self]]
  have hLtAll : ∀ q : V, q < 7 * N + 19 → q < len e := fun q hq => hLenE ▸ hq
  -- Prefix scan induction: for k ≤ N and k ≤ lh x, reach (3 * k, wLk, fstIdx s_k, sndIdx s_k, oneTape k, 0, 0) in 3 * k steps
  let s0 : V := ⟪initOracle x, 0⟫
  let φPre2 : ArithmeticSemisentence 6 :=
    “k paramV eV NV xV s0V. ∃ lx rem, !lhDef lx xV ∧ !subDef rem lx k ∧ (k ≤ NV ∧ k ≤ lx →
      ∃ wLk suf fh sh ot wt qt cfg st,
        !tapeSymsLt3Def wLk ∧ !encodeSymsIterDef.val suf rem xV lx 0 ∧
        !fstIdxDef.val fh suf ∧ !sndIdxDef.val sh suf ∧ !oneTapeBlueprint.resultDef.val ot k ∧
        !packDef wt wLk fh sh ∧ !packDef qt ot 0 0 ∧ !packDef cfg (3 * k) wt qt ∧
        !pairDef st cfg 0 ∧ !(runOracleBlueprint OValDef).resultDef.val st (3 * k) eV paramV s0V)”
  have hPre : ∀ k : V, k ≤ N ∧ k ≤ lh x → ∃ wLk : V, TapeSymsLt3 wLk ∧
      runOracle OVal hO param e s0 (3 * k) =
        ⟪pack (3 * k) (pack wLk (fstIdx (encodeSymsIter x (lh x) 0 (lh x - k)))
          (sndIdx (encodeSymsIter x (lh x) 0 (lh x - k)))) (pack (oneTape k) 0 0), 0⟫ :=
    pa_ind_param φPre2 ![param, e, N, x, s0]
      (fun k => k ≤ N ∧ k ≤ lh x → ∃ wLk : V, TapeSymsLt3 wLk ∧
        runOracle OVal hO param e s0 (3 * k) =
          ⟪pack (3 * k) (pack wLk (fstIdx (encodeSymsIter x (lh x) 0 (lh x - k)))
            (sndIdx (encodeSymsIter x (lh x) 0 (lh x - k)))) (pack (oneTape k) 0 0), 0⟫)
      (fun k => by
        ptm_evalb_simp [φPre2, tapeSymsLt3Def_eval, encodeSymsIter_defined.iff, oneTapeDef_eval,
          ptm_runOracle_eval hO]
        constructor
        · intro h hk; obtain ⟨wLk, h1, h2⟩ := h hk; exact ⟨wLk, h1, h2.symm⟩
        · intro h hk; obtain ⟨wLk, h1, h2⟩ := h hk; exact ⟨wLk, h1, h2.symm⟩)
      (fun _ => ⟨0, tapeSymsLt3_zero, by simp [s0, initOracle_eq_suffix0 hx]⟩)
      (fun k ih ⟨hkN1, hkX1⟩ => by
        have hkN : k < N := lt_of_lt_of_le (lt_add_one k) hkN1
        have hkX : k < lh x := lt_of_lt_of_le (lt_add_one k) hkX1
        obtain ⟨wLk, hWLk, hAt⟩ := ih ⟨le_of_lt hkN, le_of_lt hkX⟩
        have hSuf := encodeSymsIter_suffix_succ hkX
        have hBit : znth x k < 2 := hx.2 k hkX
        have hSym3 : znth x k + 1 < 3 := by rcases lt_two_cases_pp hBit with h | h <;> rw [h] <;> norm_num
        let nxt := encodeSymsIter x (lh x) 0 (lh x - (k + 1))
        have hAt' : runOracle OVal hO param e s0 (3 * k) =
            ⟪pack (3 * k) (pack wLk (znth x k + 1) nxt) (pack (oneTape k) 0 0), 0⟫ := by
          rw [hAt, hSuf, fstIdx_adjoin, sndIdx_adjoin]
        have h3kLt3N : 3 * k + 2 < 3 * N := by
          calc 3 * k + 2 < 3 * k + 3 := add_lt_add_right (by norm_num : (2 : V) < 3) (3 * k)
            _ = 3 * (k + 1) := by rw [mul_add, mul_one]
            _ ≤ 3 * N := Arithmetic.mul_le_mul_left hkN1
        have h3NLeE : 3 * N < 7 * N + 19 :=
          lt_of_le_of_lt (Arithmetic.mul_le_mul_right (by norm_num)) (lt_add_of_pos_right _ (by norm_num))
        have hq0Lt : 3 * k < 3 * N := lt_trans (lt_add_of_pos_right (3 * k) (by norm_num : (0 : V) < 2)) h3kLt3N
        have hq1Lt : 3 * k + 1 < 3 * N := lt_trans (add_lt_add_right (by norm_num : (1 : V) < 2) (3 * k)) h3kLt3N
        have hR0 : nth e (3 * k) = hfsRowW (pack (B + 3) (B + 3) 5) (pack (3 * k + 1) (3 * k + 1) 9) (pack (3 * k + 1) (3 * k + 1) 9) := by
          rw [hNthE _ (lt_trans hq0Lt h3NLeE)]; unfold patchRow; simp only [hq0Lt, show ∃ j : V, 3 * k = 3 * j from ⟨k, rfl⟩, ↓reduceIte, B]
        have hR1 : nth e (3 * k + 1) = hfsRowAll (pack (3 * k + 2) (3 * k + 2) 7) := by
          rw [hNthE _ (lt_trans hq1Lt h3NLeE)]; unfold patchRow
          have hno0 : ¬∃ j : V, 3 * k + 1 = 3 * j := fun ⟨j, hj⟩ => (three_mul_disjoint j k).1 hj.symm
          simp only [hq1Lt, hno0, show ∃ j : V, 3 * k + 1 = 3 * j + 1 from ⟨k, rfl⟩, ↓reduceIte, add_assoc, one_add_one_eq_two]
        have hR2 : nth e (3 * k + 2) = hfsRowAll (pack (3 * (k + 1)) (3 * (k + 1)) 2) := by
          rw [hNthE _ (lt_trans h3kLt3N h3NLeE)]; unfold patchRow
          have hno0 : ¬∃ j : V, 3 * k + 2 = 3 * j := fun ⟨j, hj⟩ => (three_mul_disjoint j k).2.1 hj.symm
          have hno1 : ¬∃ j : V, 3 * k + 2 = 3 * j + 1 := fun ⟨j, hj⟩ => (three_mul_disjoint j k).2.2 hj.symm
          simp only [h3kLt3N, hno0, hno1, ↓reduceIte]
          rw [mul_add, mul_one, add_assoc, show (2 : V) + 1 = 3 by norm_num]
        have st1 : stepOracleVal OVal param e ⟪pack (3 * k) (pack wLk (znth x k + 1) nxt) (pack (oneTape k) 0 0), 0⟫ =
            ⟪pack (3 * k + 1) (pack wLk (znth x k + 1) nxt) (pack (oneTape k) 1 0), 0⟫ := by
          refine (step_hfs_ord 9 (hLtAll _ (lt_trans hq0Lt h3NLeE)) (hLtAll _ (lt_trans hq1Lt h3NLeE))
            hSym3 (by norm_num) (by rw [hR0, hfsRowW_len]) ?_).trans (by rw [pp_ord_op9])
          rw [hR0, hfsRowW_nth hSym3 (by norm_num)]
          rcases lt_two_cases_pp hBit with h | h <;> simp [h, show (1 : V) ≠ 0 by norm_num, show (2 : V) ≠ 0 by norm_num, show (2 : V) ≠ 1 by norm_num]
        have st2 : stepOracleVal OVal param e ⟪pack (3 * k + 1) (pack wLk (znth x k + 1) nxt) (pack (oneTape k) 1 0), 0⟫ =
            ⟪pack (3 * k + 2) (pack wLk (znth x k + 1) nxt) (pack (oneTape (k + 1)) 0 0), 0⟫ := by
          refine (step_hfs_ord 7 (hLtAll _ (lt_trans hq1Lt h3NLeE)) (hLtAll _ (lt_trans h3kLt3N h3NLeE))
            hSym3 (by norm_num) (by rw [hR1, hfsRowAll_len]) (by rw [hR1]; exact hfsRowAll_nth hSym3 (by norm_num))).trans
            (by rw [pp_ord_op7, oneTape_succ, show fstIdx (0 : V) = 0 by simp [fstIdx, pi₁_zero],
              show sndIdx (0 : V) = 0 by simp [sndIdx, pi₂_zero]])
        have st3 : stepOracleVal OVal param e ⟪pack (3 * k + 2) (pack wLk (znth x k + 1) nxt) (pack (oneTape (k + 1)) 0 0), 0⟫ =
            ⟪pack (3 * (k + 1)) (pack ((znth x k + 1) ∷ wLk) (fstIdx nxt) (sndIdx nxt)) (pack (oneTape (k + 1)) 0 0), 0⟫ := by
          refine (step_hfs_ord 2 (hLtAll _ (lt_trans h3kLt3N h3NLeE))
            (hLtAll _ (lt_of_le_of_lt (Arithmetic.mul_le_mul_left hkN1) h3NLeE))
            hSym3 (by norm_num) (by rw [hR2, hfsRowAll_len]) (by rw [hR2]; exact hfsRowAll_nth hSym3 (by norm_num))).trans
            (by rw [tm_ord_op2])
        refine ⟨(znth x k + 1) ∷ wLk, tapeSymsLt3_adjoin hSym3 hWLk, ?_⟩
        have hT3 : 3 * (k + 1) = 3 * k + 1 + 1 + 1 := by
          rw [mul_add, mul_one, show (3 : V) = 1 + 1 + 1 by norm_num]; ac_rfl
        conv_lhs => rw [hT3]
        rw [runOracle_succ, runOracle_succ, runOracle_succ, hAt', st1, st2, st3])
  have hRowHalt : nth e (B + 11) = hfsRowAll (pack 0 0 0) := by
    have hr := hRowsFb 11 (by norm_num)
    simp only [fallbackRow, show (11 : V) ≠ 0 by norm_num, show (11 : V) ≠ 1 by norm_num,
      show (11 : V) ≠ 2 by norm_num, show (11 : V) ≠ 3 by norm_num, show (11 : V) ≠ 4 by norm_num,
      show (11 : V) ≠ 5 by norm_num, show (11 : V) ≠ 6 by norm_num, show (11 : V) ≠ 7 by norm_num,
      show (11 : V) ≠ 8 by norm_num, show (11 : V) ≠ 9 by norm_num, show (11 : V) ≠ 10 by norm_num, ↓reduceIte] at hr
    exact hr
  have hB11Lt : B + 11 < len e := lt_of_lt_of_le (add_lt_add_right (by norm_num : (11 : V) < 12) B) hLenFb
  have hTime86 : (3 * lh x + 1) + (5 * lh x + 5) ≤ 10 * power (lh x + 2) 1 := by
    rw [power_one, mul_add]
    calc (3 * lh x + 1) + (5 * lh x + 5) = 8 * lh x + 6 := by
          rw [show (8 : V) = 3 + 5 by norm_num, add_mul, show (6 : V) = 1 + 5 by norm_num]; ac_rfl
      _ ≤ 10 * lh x + 10 * 2 := add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num)
  rcases lt_trichotomy (lh x) N with hLtN | hEqN | hGtN
  · -- Case 1: lh x < N
    simp only [ne_of_lt hLtN, ↓reduceIte]
    obtain ⟨wL1, hWL1, hAtPre⟩ := hPre (lh x) ⟨le_of_lt hLtN, le_refl _⟩
    rw [Arithmetic.sub_self, encodeSymsIter_zero, show fstIdx (0 : V) = 0 by simp [fstIdx, pi₁_zero],
      show sndIdx (0 : V) = 0 by simp [sndIdx, pi₂_zero]] at hAtPre
    have h3xLt3N : 3 * lh x < 3 * N := by
      have h1 : lh x + 1 ≤ N := lt_iff_succ_le.mp hLtN
      calc 3 * lh x < 3 * lh x + 3 := lt_add_of_pos_right _ (by norm_num)
        _ = 3 * (lh x + 1) := by rw [mul_add, mul_one]
        _ ≤ 3 * N := Arithmetic.mul_le_mul_left h1
    have h3NLeE : 3 * N < 7 * N + 19 := lt_of_le_of_lt (Arithmetic.mul_le_mul_right (by norm_num)) (lt_add_of_pos_right _ (by norm_num))
    have hR0 : nth e (3 * lh x) = hfsRowW (pack (B + 3) (B + 3) 5) (pack (3 * lh x + 1) (3 * lh x + 1) 9) (pack (3 * lh x + 1) (3 * lh x + 1) 9) := by
      rw [hNthE _ (lt_trans h3xLt3N h3NLeE)]; unfold patchRow; simp only [h3xLt3N, show ∃ j : V, 3 * lh x = 3 * j from ⟨lh x, rfl⟩, ↓reduceIte, B]
    have hJump : stepOracleVal OVal param e ⟪pack (3 * lh x) (pack wL1 0 0) (pack (oneTape (lh x)) 0 0), 0⟫ =
        ⟪pack (B + 3) (pack wL1 2 0) (pack (oneTape (lh x)) 0 0), 0⟫ := by
      refine (step_hfs_ord 5 (hLtAll _ (lt_trans h3xLt3N h3NLeE))
        (lt_of_lt_of_le (add_lt_add_right (by norm_num : (3 : V) < 12) B) hLenFb)
        (by norm_num) (by norm_num) (by rw [hR0, hfsRowW_len]) ?_).trans (by rw [tm_ord_op5])
      rw [hR0, hfsRowW_nth (by norm_num) (by norm_num)]; simp
    obtain ⟨wL2, qR2, hEmit⟩ := fallback_emit_execV hO hLenFb hRowsFb param wL1 (lh x) 0 hWL1
    have hAt : execOracle OVal hO param e x ((3 * lh x + 1) + (5 * lh x + 5)) =
        ⟪pack (B + 11) (pack wL2 2 (encodeSyms (canonTMPPPWitness (lh x)) 0)) (pack 0 0 qR2), 0⟫ := by
      rw [execOracle_eq_runOracle, runOracle_add, runOracle_succ, show ⟪initOracle x, 0⟫ = s0 from rfl, hAtPre, hJump, hEmit]
    exact evalWordCodeV_of_halt_at hO (canonTMPPPWitness_props (lh x)).1 hTime86 hB11Lt (by norm_num)
      (by rw [hRowHalt, hfsRowAll_len]) (by rw [hRowHalt]; exact hfsRowAll_nth (by norm_num) (by norm_num)) hAt
  · -- Case 2: lh x = N (linear-step cell-by-cell write of yStar!)
    simp only [hEqN, ↓reduceIte]
    obtain ⟨wL1, hWL1, hAtPre⟩ := hPre N ⟨le_refl N, le_of_eq hEqN.symm⟩
    rw [hEqN, Arithmetic.sub_self, encodeSymsIter_zero, show fstIdx (0 : V) = 0 by simp [fstIdx, pi₁_zero],
      show sndIdx (0 : V) = 0 by simp [sndIdx, pi₂_zero]] at hAtPre
    have h3NLtE : 3 * N + 2 < 7 * N + 19 :=
      add_lt_add_of_le_of_lt (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num)
    have h3N0LtE : 3 * N < 7 * N + 19 := lt_trans (lt_add_of_pos_right (3 * N) (by norm_num : (0 : V) < 2)) h3NLtE
    have h3N1LtE : 3 * N + 1 < 7 * N + 19 := lt_trans (add_lt_add_right (by norm_num : (1 : V) < 2) (3 * N)) h3NLtE
    have hR3N : nth e (3 * N) = hfsRowW (pack (3 * N + 1) (3 * N + 1) 3) (pack (B + 1) (B + 1) 9) (pack (B + 1) (B + 1) 9) := by
      rw [hNthE _ h3N0LtE]; unfold patchRow; simp [B]
    have hR3N1 : nth e (3 * N + 1) = hfsRowAll (pack qW qW 3) := by
      rw [hNthE _ h3N1LtE]; unfold patchRow
      simp [show ¬(3 * N + 1 < 3 * N) from not_lt.mpr le_self_add, show 3 * N + 1 ≠ 3 * N from ne_of_gt (lt_add_one _), qW]
    have hStA : stepOracleVal OVal param e ⟪pack (3 * N) (pack wL1 0 0) (pack (oneTape N) 0 0), 0⟫ =
        ⟪pack (3 * N + 1) (pack wL1 0 0) (pack (oneTape N) 0 0), 0⟫ := by
      refine (step_hfs_ord 3 (hLtAll _ h3N0LtE) (hLtAll _ h3N1LtE)
        (by norm_num) (by norm_num) (by rw [hR3N, hfsRowW_len]) ?_).trans (by rw [tm_ord_op3])
      rw [hR3N, hfsRowW_nth (by norm_num) (by norm_num)]; simp
    have hStB : stepOracleVal OVal param e ⟪pack (3 * N + 1) (pack wL1 0 0) (pack (oneTape N) 0 0), 0⟫ =
        ⟪pack qW (pack wL1 0 0) (pack (oneTape N) 0 0), 0⟫ := by
      refine (step_hfs_ord 3 (hLtAll _ h3N1LtE) (hLtAll _ h3NLtE) (by norm_num) (by norm_num)
        (by rw [hR3N1, hfsRowAll_len]) (by rw [hR3N1]; exact hfsRowAll_nth (by norm_num) (by norm_num))).trans (by rw [tm_ord_op3])
    have hAtQW : runOracle OVal hO param e s0 (3 * N + 2) =
        ⟪pack qW (pack wL1 0 0) (pack (oneTape N) 0 0), 0⟫ := by
      rw [show (3 * N + 2 : V) = 3 * N + 1 + 1 by rw [add_assoc, one_add_one_eq_two],
        runOracle_succ, runOracle_succ, hAtPre, hStA, hStB]
    -- Write loop induction: for j ≤ 2 * N + 2, write j cells of yStar in 2 * j steps
    let φWr : ArithmeticSemisentence 7 :=
      “j paramV eV NV ySV qWV s0V. j ≤ 2 * NV + 2 →
        ∃ wLj wHj enc ot wt qt cfg st,
          !tapeSymsLt3Def wLj ∧ wHj < 3 ∧
          !encodeSymsIterDef.val enc j ySV (2 * NV + 2) 0 ∧
          !oneTapeBlueprint.resultDef.val ot NV ∧
          !packDef wt wLj wHj enc ∧ !packDef qt ot 0 0 ∧ !packDef cfg (qWV + 2 * j) wt qt ∧
          !pairDef st cfg 0 ∧ !(runOracleBlueprint OValDef).resultDef.val st (qWV + 2 * j) eV paramV s0V”
    have hWr : ∀ j : V, j ≤ 2 * N + 2 → ∃ wLj wHj : V, TapeSymsLt3 wLj ∧ wHj < 3 ∧
        runOracle OVal hO param e s0 (qW + 2 * j) =
          ⟪pack (qW + 2 * j) (pack wLj wHj (encodeSymsIter yStar (2 * N + 2) 0 j)) (pack (oneTape N) 0 0), 0⟫ :=
      pa_ind_param φWr ![param, e, N, yStar, qW, s0]
        (fun j => j ≤ 2 * N + 2 → ∃ wLj wHj : V, TapeSymsLt3 wLj ∧ wHj < 3 ∧
          runOracle OVal hO param e s0 (qW + 2 * j) =
            ⟪pack (qW + 2 * j) (pack wLj wHj (encodeSymsIter yStar (2 * N + 2) 0 j)) (pack (oneTape N) 0 0), 0⟫)
        (fun j => by
          ptm_evalb_simp [φWr, tapeSymsLt3Def_eval, encodeSymsIter_defined.iff, oneTapeDef_eval,
            ptm_runOracle_eval hO]
          constructor
          · intro h hj; obtain ⟨wLj, wHj, h1, h2, h3⟩ := h hj; exact ⟨wLj, wHj, h1, h2, h3.symm⟩
          · intro h hj; obtain ⟨wLj, wHj, h1, h2, h3⟩ := h hj; exact ⟨wLj, wHj, h1, h2, h3.symm⟩)
        (fun _ => ⟨wL1, 0, hWL1, by norm_num, by simpa [qW] using hAtQW⟩)
        (fun j ih hj1 => by
          have hj : j < 2 * N + 2 := lt_of_lt_of_le (lt_add_one j) hj1
          obtain ⟨wLj, wHj, hWLj, hwHj, hAtJ⟩ := ih (le_of_lt hj)
          have hqEndEq : qW + 2 * (2 * N + 2) = qEnd := by
            dsimp only [qW, qEnd]; rw [mul_add, ← mul_assoc, show (2 : V) * 2 = 4 by norm_num,
              show (7 : V) = 3 + 4 by norm_num, add_mul, show (6 : V) = 2 + 4 by norm_num]; ac_rfl
          have hq1LtEnd : qW + 2 * j + 1 < qEnd := by
            rw [← hqEndEq]
            calc qW + 2 * j + 1 < qW + 2 * j + 2 := add_lt_add_right (by norm_num) _
              _ = qW + 2 * (j + 1) := by rw [mul_add, mul_one, add_assoc]
              _ ≤ qW + 2 * (2 * N + 2) := add_le_add_right (Arithmetic.mul_le_mul_left hj1) _
          have hq0LtEnd : qW + 2 * j < qEnd := lt_trans (lt_add_one _) hq1LtEnd
          have hEndLtE : qEnd < 7 * N + 19 := add_lt_add_right (by norm_num) _
          have hgeQW0 : qW ≤ qW + 2 * j := le_self_add
          have hgeQW1 : qW ≤ qW + 2 * j + 1 := le_self_add.trans le_self_add
          have hNotLow : ∀ q : V, qW ≤ q → ¬(q < 3 * N) ∧ q ≠ 3 * N ∧ q ≠ 3 * N + 1 := fun q hq => by
            have h1 : 3 * N + 1 < qW := by dsimp only [qW]; rw [show (2 : V) = 1 + 1 by norm_num, ← add_assoc]; exact lt_add_one _
            exact ⟨not_lt.mpr (le_trans (le_self_add.trans (le_of_lt h1)) hq),
              ne_of_gt (lt_of_lt_of_le (lt_trans (lt_add_one _) h1) hq),
              ne_of_gt (lt_of_lt_of_le h1 hq)⟩
          have hR0 : nth e (qW + 2 * j) = hfsRowAll (pack (qW + 2 * j + 1) (qW + 2 * j + 1)
              (if znth yStar ((2 * N + 2) - (j + 1)) = 0 then 4 else 5)) := by
            rw [hNthE _ (lt_trans hq0LtEnd hEndLtE)]; unfold patchRow; dsimp only
            obtain ⟨c1, c2, c3⟩ := hNotLow (qW + 2 * j) hgeQW0
            have hEx : ∃ k : V, qW + 2 * j = qW + 2 * k := ⟨j, rfl⟩
            have hCh : Classical.choose hEx = j := two_mul_inj ((add_right_inj qW).mp (Classical.choose_spec hEx).symm)
            simp only [c1, c2, c3, hgeQW0, hq0LtEnd, and_self, ↓reduceIte, hEx, ↓reduceDIte, hCh, qW, qEnd]
          have hR1 : nth e (qW + 2 * j + 1) = hfsRowAll (pack (qW + 2 * (j + 1)) (qW + 2 * (j + 1)) 1) := by
            rw [hNthE _ (lt_trans hq1LtEnd hEndLtE)]; unfold patchRow; dsimp only
            obtain ⟨c1, c2, c3⟩ := hNotLow (qW + 2 * j + 1) hgeQW1
            have hNo : ¬∃ k : V, qW + 2 * j + 1 = qW + 2 * k := fun ⟨k, hk⟩ => by
              rw [add_assoc] at hk; exact two_mul_disjoint k j ((add_right_inj qW).mp hk).symm
            simp only [c1, c2, c3, hgeQW1, hq1LtEnd, and_self, ↓reduceIte, hNo, ↓reduceDIte, qW, qEnd]
            rw [mul_add, mul_one, add_assoc, add_assoc, one_add_one_eq_two]
          have hIdxLt : (2 * N + 2) - (j + 1) < lh yStar := by
            rw [hly]; have h1 := sub_add_self_of_le hj1
            calc (2 * N + 2) - (j + 1) < ((2 * N + 2) - (j + 1)) + (j + 1) :=
                  lt_add_of_pos_right _ (add_pos_of_nonneg_of_pos (Arithmetic.zero_le j) Arithmetic.zero_lt_one)
              _ = 2 * N + 2 := h1
          have hBit : znth yStar ((2 * N + 2) - (j + 1)) < 2 := hy.2 _ hIdxLt
          have hSt1 : stepOracleVal OVal param e
              ⟪pack (qW + 2 * j) (pack wLj wHj (encodeSymsIter yStar (2 * N + 2) 0 j)) (pack (oneTape N) 0 0), 0⟫ =
              ⟪pack (qW + 2 * j + 1) (pack wLj (znth yStar ((2 * N + 2) - (j + 1)) + 1)
                (encodeSymsIter yStar (2 * N + 2) 0 j)) (pack (oneTape N) 0 0), 0⟫ := by
            rcases lt_two_cases_pp hBit with h0 | h1
            · refine (step_hfs_ord 4 (hLtAll _ (lt_trans hq0LtEnd hEndLtE)) (hLtAll _ (lt_trans hq1LtEnd hEndLtE))
                hwHj (by norm_num) (by rw [hR0, hfsRowAll_len])
                (by rw [hR0, h0]; simp only [↓reduceIte]; exact hfsRowAll_nth hwHj (by norm_num))).trans
                (by rw [tm_ord_op4, h0, zero_add])
            · refine (step_hfs_ord 5 (hLtAll _ (lt_trans hq0LtEnd hEndLtE)) (hLtAll _ (lt_trans hq1LtEnd hEndLtE))
                hwHj (by norm_num) (by rw [hR0, hfsRowAll_len])
                (by rw [hR0, h1]; simp only [Arithmetic.one_ne_zero, ↓reduceIte]; exact hfsRowAll_nth hwHj (by norm_num))).trans
                (by rw [tm_ord_op5, h1, one_add_one_eq_two])
          have hSym3 : znth yStar ((2 * N + 2) - (j + 1)) + 1 < 3 := by
            rcases lt_two_cases_pp hBit with h | h <;> rw [h] <;> norm_num
          have hSt2 : stepOracleVal OVal param e
              ⟪pack (qW + 2 * j + 1) (pack wLj (znth yStar ((2 * N + 2) - (j + 1)) + 1)
                (encodeSymsIter yStar (2 * N + 2) 0 j)) (pack (oneTape N) 0 0), 0⟫ =
              ⟪pack (qW + 2 * (j + 1)) (pack (sndIdx wLj) (fstIdx wLj)
                (encodeSymsIter yStar (2 * N + 2) 0 (j + 1))) (pack (oneTape N) 0 0), 0⟫ := by
            have hNextLt : qW + 2 * (j + 1) < 7 * N + 19 :=
              lt_of_le_of_lt (by rw [← hqEndEq]; exact add_le_add_right (Arithmetic.mul_le_mul_left hj1) _) hEndLtE
            refine (step_hfs_ord 1 (hLtAll _ (lt_trans hq1LtEnd hEndLtE)) (hLtAll _ hNextLt)
              hSym3 (by norm_num) (by rw [hR1, hfsRowAll_len])
              (by rw [hR1]; exact hfsRowAll_nth hSym3 (by norm_num))).trans (by rw [tm_ord_op1, encodeSymsIter_succ])
          have ⟨hf, hs⟩ := tapeSymsLt3_head_tail hWLj
          refine ⟨sndIdx wLj, fstIdx wLj, hs, hf, ?_⟩
          have hT2 : qW + 2 * (j + 1) = (qW + 2 * j) + 1 + 1 := by
            rw [mul_add, mul_one, show (2 : V) = 1 + 1 by norm_num]; ac_rfl
          conv_lhs => rw [hT2]
          rw [runOracle_succ, runOracle_succ, hAtJ, hSt1, hSt2])
    obtain ⟨wLf, wHf, _, hwHf, hAtEnd⟩ := hWr (2 * N + 2) (le_refl _)
    have hqEndEq : qW + 2 * (2 * N + 2) = qEnd := by
      dsimp only [qW, qEnd]; rw [mul_add, ← mul_assoc, show (2 : V) * 2 = 4 by norm_num,
        show (7 : V) = 3 + 4 by norm_num, add_mul, show (6 : V) = 2 + 4 by norm_num]; ac_rfl
    rw [hqEndEq, ← hly] at hAtEnd
    have hREnd : nth e qEnd = hfsRowAll (pack (B + 11) (B + 11) 5) := by
      rw [hNthE qEnd (add_lt_add_right (by norm_num) _)]; unfold patchRow; dsimp only
      have h1 : ¬(qEnd < 3 * N) := not_lt.mpr ((Arithmetic.mul_le_mul_right (by norm_num)).trans le_self_add)
      have h2 : qEnd ≠ 3 * N := ne_of_gt (lt_of_le_of_lt (Arithmetic.mul_le_mul_right (by norm_num)) (lt_add_of_pos_right _ (by norm_num)))
      have h3 : qEnd ≠ 3 * N + 1 := ne_of_gt (add_lt_add_of_le_of_lt (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num))
      simp only [h1, h2, h3, _root_.lt_irrefl, and_false, ↓reduceIte, qEnd, B]
    have hStFin : stepOracleVal OVal param e
        ⟪pack qEnd (pack wLf wHf (encodeSyms yStar 0)) (pack (oneTape N) 0 0), 0⟫ =
        ⟪pack (B + 11) (pack wLf 2 (encodeSyms yStar 0)) (pack (oneTape N) 0 0), 0⟫ := by
      refine (step_hfs_ord 5 (hLtAll _ (add_lt_add_right (by norm_num) _)) hB11Lt
        hwHf (by norm_num) (by rw [hREnd, hfsRowAll_len])
        (by rw [hREnd]; exact hfsRowAll_nth hwHf (by norm_num))).trans (by rw [tm_ord_op5])
    have hAt : execOracle OVal hO param e x (qEnd + 1) =
        ⟪pack (B + 11) (pack wLf 2 (encodeSyms yStar 0)) (pack (oneTape N) 0 0), 0⟫ := by
      change runOracle OVal hO param e s0 qEnd =
        ⟪pack qEnd (pack wLf wHf (encodeSyms yStar 0)) (pack (oneTape N) 0 0), 0⟫ at hAtEnd
      rw [execOracle_eq_runOracle, runOracle_succ, show ⟪initOracle x, 0⟫ = s0 from rfl, hAtEnd, hStFin]
    have hTimeEq : qEnd + 1 ≤ 10 * power (N + 2) 1 := by
      rw [power_one, mul_add]; dsimp only [qEnd]
      calc 7 * N + 6 + 1 = 7 * N + 7 := by rw [add_assoc]; norm_num
        _ ≤ 10 * N + 10 * 2 := add_le_add (Arithmetic.mul_le_mul_right (by norm_num)) (by norm_num)
    exact evalWordCodeV_of_halt_at hO hy hTimeEq hB11Lt (by norm_num)
      (by rw [hRowHalt, hfsRowAll_len]) (by rw [hRowHalt]; exact hfsRowAll_nth (by norm_num) (by norm_num)) hAt
  · -- Case 3: N < lh x
    simp only [ne_of_gt hGtN, ↓reduceIte]
    obtain ⟨wL1, hWL1, hAtPre⟩ := hPre N ⟨le_refl N, le_of_lt hGtN⟩
    have hSuf := encodeSymsIter_suffix_succ hGtN
    have hBit : znth x N < 2 := hx.2 N hGtN
    have hSym3 : znth x N + 1 < 3 := by rcases lt_two_cases_pp hBit with h | h <;> rw [h] <;> norm_num
    let nxt := encodeSymsIter x (lh x) 0 (lh x - (N + 1))
    rw [hSuf, fstIdx_adjoin, sndIdx_adjoin] at hAtPre
    have h3NLtE : 3 * N < 7 * N + 19 := lt_of_le_of_lt (Arithmetic.mul_le_mul_right (by norm_num)) (lt_add_of_pos_right _ (by norm_num))
    have hR3N : nth e (3 * N) = hfsRowW (pack (3 * N + 1) (3 * N + 1) 3) (pack (B + 1) (B + 1) 9) (pack (B + 1) (B + 1) 9) := by
      rw [hNthE _ h3NLtE]; unfold patchRow; simp [B]
    have st1 : stepOracleVal OVal param e ⟪pack (3 * N) (pack wL1 (znth x N + 1) nxt) (pack (oneTape N) 0 0), 0⟫ =
        ⟪pack (B + 1) (pack wL1 (znth x N + 1) nxt) (pack (oneTape N) 1 0), 0⟫ := by
      refine (step_hfs_ord 9 (hLtAll _ h3NLtE)
        (lt_of_lt_of_le (add_lt_add_right (by norm_num : (1 : V) < 12) B) hLenFb)
        hSym3 (by norm_num) (by rw [hR3N, hfsRowW_len]) ?_).trans (by rw [pp_ord_op9])
      rw [hR3N, hfsRowW_nth hSym3 (by norm_num)]
      rcases lt_two_cases_pp hBit with h | h <;> simp [h, show (1 : V) ≠ 0 by norm_num, show (2 : V) ≠ 0 by norm_num, show (2 : V) ≠ 1 by norm_num]
    have st2 : stepOracleVal OVal param e ⟪pack (B + 1) (pack wL1 (znth x N + 1) nxt) (pack (oneTape N) 1 0), 0⟫ =
        ⟪pack (B + 2) (pack wL1 (znth x N + 1) nxt) (pack (oneTape (N + 1)) 0 0), 0⟫ := by
      refine (step_hfs_ord 7 (lt_of_lt_of_le (add_lt_add_right (by norm_num : (1 : V) < 12) B) hLenFb)
        (lt_of_lt_of_le (add_lt_add_right (by norm_num : (2 : V) < 12) B) hLenFb)
        hSym3 (by norm_num) (by rw [hRowsFb 1 (by norm_num)]; simp [fallbackRow, hfsRowAll_len]) ?_).trans
        (by rw [pp_ord_op7, oneTape_succ, show fstIdx (0 : V) = 0 by simp [fstIdx, pi₁_zero],
          show sndIdx (0 : V) = 0 by simp [sndIdx, pi₂_zero]])
      rw [hRowsFb 1 (by norm_num)]; simp only [fallbackRow, show (1 : V) ≠ 0 by norm_num, ↓reduceIte]
      exact hfsRowAll_nth hSym3 (by norm_num)
    have st3 : stepOracleVal OVal param e ⟪pack (B + 2) (pack wL1 (znth x N + 1) nxt) (pack (oneTape (N + 1)) 0 0), 0⟫ =
        ⟪pack B (pack ((znth x N + 1) ∷ wL1) (fstIdx nxt) (sndIdx nxt)) (pack (oneTape (N + 1)) 0 0), 0⟫ := by
      refine (step_hfs_ord 2 (lt_of_lt_of_le (add_lt_add_right (by norm_num : (2 : V) < 12) B) hLenFb)
        (lt_of_lt_of_le (lt_add_of_pos_right B (by norm_num : (0 : V) < 12)) hLenFb)
        hSym3 (by norm_num)
        (by rw [hRowsFb 2 (by norm_num)]; simp [fallbackRow, hfsRowAll_len]) ?_).trans (by rw [tm_ord_op2])
      rw [hRowsFb 2 (by norm_num)]; simp only [fallbackRow, show (2 : V) ≠ 0 by norm_num, show (2 : V) ≠ 1 by norm_num, ↓reduceIte]
      exact hfsRowAll_nth hSym3 (by norm_num)
    have hN1Le : N + 1 ≤ lh x := lt_iff_succ_le.mp hGtN
    obtain ⟨wL2, hWL2, hScan⟩ := fallback_scan_execV hO hx hLenFb hRowsFb param ((znth x N + 1) ∷ wL1) (N + 1) 0
      (tapeSymsLt3_adjoin hSym3 hWL1) hN1Le
    obtain ⟨wL3, qR3, hEmit⟩ := fallback_emit_execV hO hLenFb hRowsFb param wL2 (lh x) 0 hWL2
    have h3N3 : runOracle OVal hO param e s0 (3 * N + 3) =
        ⟪pack B (pack ((znth x N + 1) ∷ wL1) (fstIdx nxt) (sndIdx nxt)) (pack (oneTape (N + 1)) 0 0), 0⟫ := by
      rw [show (3 * N + 3 : V) = 3 * N + 1 + 1 + 1 by rw [add_assoc, add_assoc]; norm_num,
        runOracle_succ, runOracle_succ, runOracle_succ, hAtPre, st1, st2, st3]
    have hAt : execOracle OVal hO param e x (((3 * N + 3) + (3 * (lh x - (N + 1)) + 1)) + (5 * lh x + 5)) =
        ⟪pack (B + 11) (pack wL3 2 (encodeSyms (canonTMPPPWitness (lh x)) 0)) (pack 0 0 qR3), 0⟫ := by
      rw [execOracle_eq_runOracle, runOracle_add, runOracle_add (u := 3 * N + 3),
        show ⟪initOracle x, 0⟫ = s0 from rfl, h3N3, hScan, hEmit]
    have hTimeEq : ((3 * N + 3) + (3 * (lh x - (N + 1)) + 1)) + (5 * lh x + 5) = (3 * lh x + 1) + (5 * lh x + 5) := by
      have h1 : 3 * N + 3 + 3 * (lh x - (N + 1)) = 3 * lh x := by
        calc 3 * N + 3 + 3 * (lh x - (N + 1)) = 3 * (N + 1) + 3 * (lh x - (N + 1)) := by rw [mul_add, mul_one]
          _ = 3 * ((lh x - (N + 1)) + (N + 1)) := by rw [← mul_add, add_comm]
          _ = 3 * lh x := by rw [sub_add_self_of_le hN1Le]
      calc ((3 * N + 3) + (3 * (lh x - (N + 1)) + 1)) + (5 * lh x + 5)
          = ((3 * N + 3 + 3 * (lh x - (N + 1))) + 1) + (5 * lh x + 5) := by ac_rfl
        _ = (3 * lh x + 1) + (5 * lh x + 5) := by rw [h1]
    exact evalWordCodeV_of_halt_at hO (canonTMPPPWitness_props (lh x)).1 (hTimeEq ▸ hTime86) hB11Lt (by norm_num)
      (by rw [hRowHalt, hfsRowAll_len]) (by rw [hRowHalt]; exact hfsRowAll_nth (by norm_num) (by norm_num)) hAt

end LinearStepTM

/-! ### Part 4D: Computable `switchedTMPPPOracleNat` & Headline Physical `PPP^O` Separation -/

/-- Computable `#[]`-axiom standard-model Boolean oracle matching `switchedTMPPPOracleV` under
`[Entailment.Consistent Peano]` (identically `0` on `ℕ` when `Peano` is consistent). -/
def switchedTMPPPOracleNat (_param q : Nat) : Nat :=
  if (List.range (q + 1)).any (fun d => leastProofBool d && (q == triggerNBLNat d)) then 1 else 0

/-- Under `[Entailment.Consistent Peano]`, `switchedTMPPPOracleNat` vanishes everywhere in `ℕ`. -/
theorem switchedTMPPPOracleNat_eq_zero_of_consistent [Entailment.Consistent Peano] (param q : Nat) :
    switchedTMPPPOracleNat param q = 0 := by
  have hno : ∀ d : Nat, leastProofBool d = false := fun d => by
    cases h : leastProofBool d with
    | false => rfl
    | true =>
      have hp := (leastProof_eval (V := Nat) d).mp ((leastProofBool_iff d).mp h)
      exact False.elim (((standard_consistent Peano).mpr inferInstance) ⟨d, hp.1⟩)
  simp [switchedTMPPPOracleNat, hno]

/-- Exact standard-model agreement between `switchedTMPPPOracleNat` and `switchedTMPPPOracleV` under
`[Entailment.Consistent Peano]`. -/
theorem switchedTMPPPOracleNat_eq_switchedTMPPPOracleV_of_consistent [Entailment.Consistent Peano]
    (param q : Nat) : switchedTMPPPOracleNat param q = switchedTMPPPOracleV (V := Nat) param q := by
  rw [switchedTMPPPOracleNat_eq_zero_of_consistent param q]
  symm; apply switchedTMPPPOracleV_eq_zero_of_no_proof
  intro d hd
  exact ((standard_consistent Peano).mpr inferInstance) ⟨d, (leastProof_eval (V := Nat) d).mp hd |>.1⟩

private theorem tm_ppp_len_le_poly {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano] (N : V) :
    2 * N + 2 ≤ (cVTMPPP : V) * power (N + 2) (kVTMPPP : V) := by
  ptm_fast_pa V
  have hPow : N + 2 ≤ power (N + 2) (kVTMPPP : V) := by
    dsimp only [kVTMPPP]
    have h1 : (1 : V) ≤ (N + 2) * (N + 2) :=
      le_trans (by norm_num) (mul_le_mul_v (le_add_self (a := 2)) (le_add_self (a := 2)))
    rw [show ((3 : Nat) : V) = 1 + (1 + 1) by norm_num, power_add, power_add, power_one]
    simpa [mul_one] using Arithmetic.mul_le_mul_left (a := N + 2) h1
  calc 2 * N + 2 ≤ 2 * (N + 2) := by rw [mul_add]; exact add_le_add_right (by norm_num) _
    _ ≤ (cVTMPPP : V) * power (N + 2) (kVTMPPP : V) := by
        dsimp only [cVTMPPP]; simp only [Nat.cast_ofNat]
        exact mul_le_mul_v (by norm_num) hPow

private theorem pairWordHFS_inj_V {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]
    {x1 y1 x2 y2 : V} (hx1 : Word x1) (hy1 : Word y1) (hx2 : Word x2) (hy2 : Word y2)
    (hEq : pairWordHFS x1 y1 = pairWordHFS x2 y2) : x1 = x2 ∧ y1 = y2 := by
  ptm_fast_pa V
  have htw : ∀ w : V, Word w → testWord (wlen w) 0 = unaryWord (lh w) ⁀' 0 := fun w hw => by
    simp only [testWord, unaryWord, length_of_word hw, repeat_succ, repeat_zero]
  have hZ : ∀ w y : V, Word w → Word y →
      znth (pairWordHFS w y) (lh w) = 0 ∧ ∀ i < lh w, znth (pairWordHFS w y) i = 1 := fun w y hw hy => by
    have htwW : Word (testWord (wlen w) 0) := htw w hw ▸ (unaryWord_word (lh w)).append (by norm_num)
    have hL1 : lh (testWord (wlen w) 0) = lh w + 1 := by
      rw [htw w hw, (unaryWord_word (lh w)).1.lh_seqCons, lh_unaryWord]
    refine ⟨?_, fun i hi => ?_⟩
    · have hL1' : lh w < wlen (concatWord (testWord (wlen w) 0) w) := by
        rw [length_of_word (concatWord_word _ _), concatWord_lh, length_of_word htwW, hL1]
        exact lt_of_lt_of_le (lt_add_one _) le_self_add
      rw [pairWordHFS, concatWord_znth_left _ y hL1',
        norm_of_word (concatWord_word _ _),
        concatWord_znth_left _ w (by rw [length_of_word htwW, hL1]; exact lt_add_one _),
        norm_of_word htwW, htw w hw]
      simpa [lh_unaryWord] using znth_append_last (a := (0 : V)) (unaryWord_word (lh w)).1
    · have hLi' : i < wlen (concatWord (testWord (wlen w) 0) w) := by
        rw [length_of_word (concatWord_word _ _), concatWord_lh, length_of_word htwW, hL1]
        exact lt_of_lt_of_le (lt_trans hi (lt_add_one _)) le_self_add
      rw [pairWordHFS, concatWord_znth_left _ y hLi',
        norm_of_word (concatWord_word _ _),
        concatWord_znth_left _ w (by rw [length_of_word htwW, hL1]; exact lt_trans hi (lt_add_one _)),
        norm_of_word htwW, htw w hw,
        znth_append_old (a := (0 : V)) (unaryWord_word (lh w)).1 (by rwa [lh_unaryWord]),
        znth_unaryWord (lh w) i hi]
  have hlx : lh x1 = lh x2 := by
    rcases lt_trichotomy (lh x1) (lh x2) with hlt | heq | hgt
    · have h0 := (hZ x1 y1 hx1 hy1).1; have h1 := (hZ x2 y2 hx2 hy2).2 (lh x1) hlt
      rw [hEq] at h0; exact absurd (h0.symm.trans h1) Arithmetic.one_ne_zero.symm
    · exact heq
    · have h0 := (hZ x2 y2 hx2 hy2).1; have h1 := (hZ x1 y1 hx1 hy1).2 (lh x2) hgt
      rw [← hEq] at h0; exact absurd (h0.symm.trans h1) Arithmetic.one_ne_zero.symm
  have hLPair : ∀ w y : V, Word w → Word y → lh (pairWordHFS w y) = 2 * lh w + 1 + lh y := fun w y hw hy => by
    have htwW : Word (testWord (wlen w) 0) := htw w hw ▸ (unaryWord_word (lh w)).append (by norm_num)
    rw [pairWordHFS, concatWord_lh, length_of_word (concatWord_word _ _), concatWord_lh,
      length_of_word htwW, htw w hw, (unaryWord_word (lh w)).1.lh_seqCons, lh_unaryWord,
      length_of_word hw, length_of_word hy, two_mul]; ac_rfl
  have hly : lh y1 = lh y2 := by
    have h1 := congrArg lh hEq
    rw [hLPair x1 y1 hx1 hy1, hLPair x2 y2 hx2 hy2, hlx] at h1
    exact (add_right_inj (2 * lh x2 + 1)).mp h1
  have htw12 : testWord (wlen x1) 0 = testWord (wlen x2) 0 := by rw [htw x1 hx1, htw x2 hx2, hlx]
  have htwW : Word (testWord (wlen x1) 0) := htw x1 hx1 ▸ (unaryWord_word (lh x1)).append (by norm_num)
  have hLtw : lh (testWord (wlen x1) 0) = lh x1 + 1 := by
    rw [htw x1 hx1, (unaryWord_word (lh x1)).1.lh_seqCons, lh_unaryWord]
  refine ⟨word_ext hx1 hx2 hlx fun i hi => ?_, word_ext hy1 hy2 hly fun i hi => ?_⟩
  · have hz := congrArg (fun w => znth w (lh x1 + 1 + i)) hEq
    have hSide : ∀ x y : V, Word x → Word y → lh x = lh x1 → i < lh x →
        znth (pairWordHFS x y) (lh x1 + 1 + i) = znth x i := fun x y hx hy hl hi' => by
      have htw' : testWord (wlen x) 0 = testWord (wlen x1) 0 := by rw [htw x hx, htw x1 hx1, hl]
      rw [pairWordHFS, htw', concatWord_znth_left _ y (by
          rw [length_of_word (concatWord_word _ _), concatWord_lh, length_of_word htwW, hLtw, length_of_word hx]
          exact add_lt_add_right hi' _),
        norm_of_word (concatWord_word _ _), show lh x1 + 1 = wlen (testWord (wlen x1) 0) by rw [length_of_word htwW, hLtw],
        concatWord_znth_right _ x (by rwa [length_of_word hx]), norm_of_word hx]
    rw [hSide x1 y1 hx1 hy1 rfl hi, hSide x2 y2 hx2 hy2 hlx.symm (hlx ▸ hi)] at hz
    exact hz
  · have hz := congrArg (fun w => znth w (2 * lh x1 + 1 + i)) hEq
    have hSide : ∀ x y : V, Word x → Word y → lh x = lh x1 → i < lh y →
        znth (pairWordHFS x y) (2 * lh x1 + 1 + i) = znth y i := fun x y hx hy hl hi' => by
      have htw' : testWord (wlen x) 0 = testWord (wlen x1) 0 := by rw [htw x hx, htw x1 hx1, hl]
      have hL : 2 * lh x1 + 1 = wlen (concatWord (testWord (wlen x1) 0) x) := by
        rw [length_of_word (concatWord_word _ _), concatWord_lh, length_of_word htwW, hLtw, length_of_word hx, hl, two_mul]; ac_rfl
      rw [pairWordHFS, htw', hL, concatWord_znth_right _ y (by rwa [length_of_word hy]), norm_of_word hy]
    rw [hSide x1 y1 hx1 hy1 rfl hi, hSide x2 y2 hx2 hy2 hlx.symm (hly ▸ hi)] at hz
    exact hz

/-- Unconditional `Peano` provability that `vCodeTMPPP` is bit-length clocked at
`(cVTMPPP, kVTMPPP)` relative to `switchedTMPPPOracleDef`. -/
theorem tm_bitLength_ppp_verifier_clocked :
    Peano ⊢ tmBitLengthVerifierClocked switchedTMPPPOracleDef vCodeTMPPP cVTMPPP kVTMPPP := by
  apply complete.{0} Peano _; intro M _ _
  ptm_fast_pa M
  rw [models_iff, tmBitLengthVerifierClocked_evalV (V := M) (OVal := switchedTMPPPOracleV (V := M))
    switchedTMPPPOracle_defined]
  intro x y hx hy
  have hEx := vCodeTMPPP_execV (V := M) (OVal := switchedTMPPPOracleV (V := M))
    switchedTMPPPOracle_defined 0 (pairWordHFS x y) (pairWordHFS_word x y)
  refine ⟨hEx.1, fun hAcc => ?_⟩
  obtain ⟨x', y', hx', hy', hEq, hly', _, _⟩ := hEx.2.mp hAcc
  obtain ⟨rfl, rfl⟩ := pairWordHFS_inj_V hx hy hx' hy' hEq
  rw [length_of_word hy, hly']; exact tm_ppp_len_le_poly (lh x)

/-- Unconditional `Peano` provability of bounded-length totality `tmBitLengthSearchTotal` for
`vCodeTMPPP` relative to `switchedTMPPPOracleDef`. -/
theorem tm_bitLength_ppp_search_total :
    Peano ⊢ tmBitLengthSearchTotal switchedTMPPPOracleDef vCodeTMPPP cVTMPPP kVTMPPP := by
  apply complete.{0} Peano _; intro M _ _
  ptm_fast_pa M
  rw [models_iff, tmBitLengthSearchTotal_evalV (V := M) (OVal := switchedTMPPPOracleV (V := M))
    switchedTMPPPOracle_defined]
  intro x hx
  obtain ⟨y, hyW, hly, huv, hAgree⟩ :=
    tm_ppp_pigeonhole (V := M) (OVal := switchedTMPPPOracleV (V := M)) switchedTMPPPOracle_defined (lh x)
  have hVer := (vCodeTMPPP_execV (V := M) (OVal := switchedTMPPPOracleV (V := M))
    switchedTMPPPOracle_defined 0 (pairWordHFS x y) (pairWordHFS_word x y)).2.mpr
    ⟨x, y, hx, hyW, rfl, hly, huv, hAgree⟩
  exact ⟨y, hyW, by rw [length_of_word hyW, hly]; exact tm_ppp_len_le_poly (lh x), hVer⟩

/-- Unconditional `Peano` provability of `tmBitLengthExists` for the physical two-tape switched
`PPP^O` problem `(switchedTMPPPOracleDef, vCodeTMPPP, cVTMPPP, kVTMPPP)` (witnessed by
`baseTMPPPSolverCode` in consistent models and by the linear-step tape-patching machine
`patchTMWordCode N yStar` in models containing a least contradiction proof `d0`). -/
theorem tm_bitLength_ppp_pa_tfnpExists :
    Peano ⊢ tmBitLengthExists switchedTMPPPOracleDef vCodeTMPPP cVTMPPP kVTMPPP := by
  classical
  apply complete.{0} Peano _; intro M _ _
  ptm_fast_pa M
  rw [models_iff, tmBitLengthExists, Semiformula.eval_ex]
  by_cases hex : ∃ d : M, leastProof.val.Evalb ![d]
  · obtain ⟨d0, hd0⟩ := hex
    let N := triggerNBL d0
    obtain ⟨yStar, hyStarW, hlyStar, huvStar, hAgreeStar⟩ :=
      tm_ppp_pigeonhole (V := M) (OVal := switchedTMPPPOracleV (V := M)) switchedTMPPPOracle_defined N
    refine ⟨pack (patchTMWordCode N yStar) 10 1,
      (tmBitLengthCert_evalV (V := M) (OVal := switchedTMPPPOracleV (V := M))
        switchedTMPPPOracle_defined vCodeTMPPP cVTMPPP kVTMPPP _).mpr fun x hx => ?_⟩
    rw [program_pack, coefficient_pack, exponent_pack]
    let y : M := if lh x = N then yStar else canonTMPPPWitness (lh x)
    have hEv := patchTMWordCode_execV (V := M) (OVal := switchedTMPPPOracleV (V := M))
      switchedTMPPPOracle_defined 0 N yStar x hyStarW hlyStar hx
    refine ⟨y, by simpa [y] using hEv, ?_, ?_⟩
    · by_cases hxN : lh x = N
      · simp only [y, hxN, ↓reduceIte]
        rw [length_of_word hyStarW, hlyStar]; exact tm_ppp_len_le_poly N
      · simp only [y, hxN, ↓reduceIte]
        rw [length_of_word (canonTMPPPWitness_props (lh x)).1, (canonTMPPPWitness_props (lh x)).2.1]
        exact tm_ppp_len_le_poly (lh x)
    · have hyW : Word y := by
        by_cases hxN : lh x = N
        · simpa [y, hxN] using hyStarW
        · simpa [y, hxN] using (canonTMPPPWitness_props (lh x)).1
      refine (vCodeTMPPP_execV (V := M) (OVal := switchedTMPPPOracleV (V := M))
        switchedTMPPPOracle_defined 0 (pairWordHFS x y) (pairWordHFS_word x y)).2.mpr
        ⟨x, y, hx, hyW, rfl, ?_, ?_, ?_⟩
      · by_cases hxN : lh x = N
        · simp only [y, hxN, ↓reduceIte]; exact hlyStar
        · simp only [y, hxN, ↓reduceIte]; exact (canonTMPPPWitness_props (lh x)).2.1
      · by_cases hxN : lh x = N
        · simp only [y, hxN, ↓reduceIte]; exact huvStar
        · simp only [y, hxN, ↓reduceIte]; exact (canonTMPPPWitness_props (lh x)).2.2
      · intro i hi
        by_cases hxN : lh x = N
        · simp only [y, hxN, ↓reduceIte]; exact hAgreeStar i (hxN ▸ hi)
        · simp only [y, hxN, ↓reduceIte]
          have hCw := canonTMPPPWitness_props (lh x)
          have huW : Word (sliceWord (canonTMPPPWitness (lh x)) 0 (lh x + 1)) :=
            sliceWord_word hCw.1 (by rw [zero_add, hCw.2.1, two_mul]; exact add_le_add le_self_add (by norm_num))
          have hvW : Word (sliceWord (canonTMPPPWitness (lh x)) (lh x + 1) (lh x + 1)) :=
            sliceWord_word hCw.1 (le_of_eq (by rw [hCw.2.1, two_mul, show (2 : M) = 1 + 1 by norm_num]; ac_rfl))
          have hpu := parseQuery_concat_unary_zero huW (sliceWord_lh _ _ _) hi
          have hpv := parseQuery_concat_unary_zero hvW (sliceWord_lh _ _ _) hi
          rw [switchedTMPPPOracleV_at_trigger hd0 0 _, switchedTMPPPOracleV_at_trigger hd0 0 _,
            hpu.2.2.2, hpv.2.2.2]
          simp only [show ¬(lh x = triggerNBL d0) from hxN, and_false, ↓reduceIte]
  · push Not at hex
    refine ⟨pack (baseTMPPPSolverCode : M) 10 1,
      (tmBitLengthCert_evalV (V := M) (OVal := switchedTMPPPOracleV (V := M))
        switchedTMPPPOracle_defined vCodeTMPPP cVTMPPP kVTMPPP _).mpr fun x hx => ?_⟩
    rw [program_pack, coefficient_pack, exponent_pack]
    have hCw := canonTMPPPWitness_props (lh x)
    refine ⟨canonTMPPPWitness (lh x),
      baseTMPPPSolverCode_execV (V := M) (OVal := switchedTMPPPOracleV (V := M))
        switchedTMPPPOracle_defined 0 x hx,
      by rw [length_of_word hCw.1, hCw.2.1]; exact tm_ppp_len_le_poly (lh x), ?_⟩
    refine (vCodeTMPPP_execV (V := M) (OVal := switchedTMPPPOracleV (V := M))
      switchedTMPPPOracle_defined 0
      (pairWordHFS x (canonTMPPPWitness (lh x))) (pairWordHFS_word x (canonTMPPPWitness (lh x)))).2.mpr
      ⟨x, canonTMPPPWitness (lh x), hx, hCw.1, rfl, hCw.2.1, hCw.2.2, fun i _ => ?_⟩
    simp [switchedTMPPPOracleV_eq_zero_of_no_proof hex]

/-- Unconditional `TMBitLengthTFNP_Q4` for the physical two-tape switched `PPP^O` instance
(witnessed by `uTMTFNPCode vCodeTMPPP`). -/
theorem tm_bitLength_ppp_q4 :
    TMBitLengthTFNP_Q4 switchedTMPPPOracleDef vCodeTMPPP cVTMPPP kVTMPPP :=
  tm_bitLength_tfnp_q4_unconditional switchedTMPPPOracleDef
    (fun M _ _ => ⟨switchedTMPPPOracleV (V := M), inferInstance⟩)
    vCodeTMPPP cVTMPPP kVTMPPP tm_bitLength_ppp_verifier_clocked tm_bitLength_ppp_search_total

/-- Unconditional `Peano` provability of `tmBitLengthPsi/[↑(uTMTFNPCode vCodeTMPPP)]`. -/
theorem tm_bitLength_ppp_uTMTFNP_psi :
    Peano ⊢ (tmBitLengthPsi switchedTMPPPOracleDef vCodeTMPPP cVTMPPP kVTMPPP)/[(↑(uTMTFNPCode vCodeTMPPP) : ClosedTerm ℒₒᵣ)] :=
  Entailment.mdp
    (pa_tm_uTMTFNP_conditional_psi switchedTMPPPOracleDef
      (fun M _ _ => ⟨switchedTMPPPOracleV (V := M), inferInstance⟩)
      vCodeTMPPP cVTMPPP kVTMPPP tm_bitLength_ppp_verifier_clocked tm_bitLength_ppp_search_total)
    tm_bitLength_ppp_pa_tfnpExists

/-- Every fixed standard certificate `w : Nat` forces the least contradiction proof `d0` to satisfy
`d0 ≤ w` in `Peano`. -/
theorem tm_bitLength_ppp_tfnpCert_forces_cutoff (w : Nat) :
    Peano ⊢ (tmBitLengthCert switchedTMPPPOracleDef vCodeTMPPP cVTMPPP kVTMPPP)/[(↑w : ClosedTerm ℒₒᵣ)] 🡒
      firstProofAtMost w := by
  apply complete.{0} Peano _; intro M _ _
  ptm_fast_pa M
  simp only [models_iff, LogicalConnective.HomClass.map_imply, LogicalConnective.Prop.arrow_eq]
  intro hw
  rw [← models_iff] at hw
  have hwM := (tmBitLengthCert_evalV (V := M) (OVal := switchedTMPPPOracleV (V := M))
    switchedTMPPPOracle_defined vCodeTMPPP cVTMPPP kVTMPPP (w : M)).mp ((ptm_models_subst1_eval _ w).mp hw)
  have hgoal : ∀ d0 : M, leastProof.val.Evalb ![d0] → d0 ≤ (w : M) := by
    intro d0 hd0
    by_contra hgt
    have hlt : (w : M) < d0 := lt_of_not_ge hgt
    let N : M := triggerNBL d0
    let xN : M := unaryWord N
    obtain ⟨y, heval, _, hver⟩ := hwM xN (unaryWord_word N)
    have hyW : Word y := by
      unfold evalWordCodeV at heval; dsimp only at heval
      by_cases h2 : observeOracle (program (w : M)) (π₁ (execOracle switchedTMPPPOracleV
          switchedTMPPPOracle_defined 0 (program (w : M)) xN
          (coefficient (w : M) * power (lh xN + 2) (exponent (w : M))))) = 2
      · simp only [h2, ↓reduceIte] at heval
        have hyEq := (add_left_inj 1).mp heval
        rw [← hyEq]; exact queryWordHFS_word _ _
      · simp only [h2, ↓reduceIte] at heval; exact absurd heval.symm (Arithmetic.succ_ne_zero y)
    obtain ⟨x', y', hx', hy', hEq, hly', huv', hAg'⟩ :=
      (vCodeTMPPP_execV (V := M) (OVal := switchedTMPPPOracleV (V := M)) switchedTMPPPOracle_defined 0
        (pairWordHFS xN y) (pairWordHFS_word xN y)).2.mp hver
    obtain ⟨rfl, rfl⟩ := pairWordHFS_inj_V (unaryWord_word N) hyW hx' hy' hEq
    rw [lh_unaryWord] at hly' huv' hAg'
    have hEqVal : ∀ i < N,
        switchedTMPPPOracleV (V := M) 0 (concatWord (unaryWord i ⁀' 0) (sliceWord y 0 (N + 1))) =
        switchedTMPPPOracleV (V := M) 0 (concatWord (unaryWord i ⁀' 0) (sliceWord y (N + 1) (N + 1))) := fun i hi => by
      have h1 := switchedTMPPPOracleV_lt_two (V := M) 0 (concatWord (unaryWord i ⁀' 0) (sliceWord y 0 (N + 1)))
      have h2 := switchedTMPPPOracleV_lt_two (V := M) 0 (concatWord (unaryWord i ⁀' 0) (sliceWord y (N + 1) (N + 1)))
      have hIff := hAg' i hi
      rcases lt_two_cases_pp h1 with ha | ha <;> rcases lt_two_cases_pp h2 with hb | hb <;>
        (rw [ha, hb] at hIff ⊢; try simp [Arithmetic.one_ne_zero] at hIff ⊢)
    exact switchedTMPPPOracleV_defeats_lt hd0 hlt ⟨y, heval, hyW, hly', huv', hEqVal⟩
  ptm_evalb_simp [firstProofAtMost]; exact hgoal

/-- Under `[Entailment.Consistent Peano]`, no standard certificate `w : Nat` can be proved in `Peano`. -/
theorem tm_bitLength_ppp_no_pa_cert [Entailment.Consistent Peano] (w : Nat) :
    Peano ⊬ (tmBitLengthCert switchedTMPPPOracleDef vCodeTMPPP cVTMPPP kVTMPPP)/[(↑w : ClosedTerm ℒₒᵣ)] :=
  least_proof_obstruction _ w (tm_bitLength_ppp_tfnpCert_forces_cutoff w)

/-- Under `[Entailment.Consistent Peano]`, `¬TMBitLengthTFNP_Q1` holds for physical two-tape switched `PPP^O`. -/
theorem tm_bitLength_ppp_not_q1 [Entailment.Consistent Peano] :
    ¬TMBitLengthTFNP_Q1 switchedTMPPPOracleDef vCodeTMPPP cVTMPPP kVTMPPP := by
  intro h1
  obtain ⟨w, hw⟩ := (existential_iff_pa_certificate _ (tmBitLengthCert_supported switchedTMPPPOracleDef vCodeTMPPP cVTMPPP kVTMPPP)).mp
    (h1 tm_bitLength_ppp_pa_tfnpExists)
  exact tm_bitLength_ppp_no_pa_cert w hw

/-- Under `[Entailment.Consistent Peano]`, `¬TMBitLengthTFNP_Q2` holds for physical two-tape switched `PPP^O`. -/
theorem tm_bitLength_ppp_not_q2 [Entailment.Consistent Peano] :
    ¬TMBitLengthTFNP_Q2 switchedTMPPPOracleDef vCodeTMPPP cVTMPPP kVTMPPP := by
  intro h2
  obtain ⟨w, hw⟩ :=
    (stability_iff_conditional_pa_certificate _ (tmBitLengthCert_supported switchedTMPPPOracleDef vCodeTMPPP cVTMPPP kVTMPPP)).mp h2
  exact tm_bitLength_ppp_no_pa_cert w (Entailment.mdp hw tm_bitLength_ppp_pa_tfnpExists)

/-- Under `[Entailment.Consistent Peano]`, `¬TMBitLengthTFNP_Q3` holds for physical two-tape switched `PPP^O`. -/
theorem tm_bitLength_ppp_not_q3 [Entailment.Consistent Peano] :
    ¬TMBitLengthTFNP_Q3 switchedTMPPPOracleDef vCodeTMPPP cVTMPPP kVTMPPP := by
  intro h3
  have hNat : (tmBitLengthExists switchedTMPPPOracleDef vCodeTMPPP cVTMPPP kVTMPPP).Evalb (M := Nat) ![] := by
    simpa [models_iff] using Theory.Proof.sound tm_bitLength_ppp_pa_tfnpExists (inferInstance : ℕ↓[ℒₒᵣ] ⊧* Peano)
  obtain ⟨w, hw⟩ := h3 hNat
  exact tm_bitLength_ppp_no_pa_cert w hw

/-- Under `[Entailment.Consistent Peano]`, `Peano` certifies no standard bit-length polynomial clock
`(c, k)` for `uTMTFNPCode vCodeTMPPP`. -/
theorem tm_bitLength_ppp_uTMTFNP_no_pa_clock [Entailment.Consistent Peano] (c k : Nat) :
    Peano ⊬ (tmBitLengthRunsWithinMatrix switchedTMPPPOracleDef)/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑(uTMTFNPCode vCodeTMPPP)] := by
  intro hck
  have hiff := (tm_bitLength_tfnp_q1_iff_clock_extraction switchedTMPPPOracleDef
    (fun M _ _ => ⟨switchedTMPPPOracleV (V := M), inferInstance⟩)
    vCodeTMPPP cVTMPPP kVTMPPP tm_bitLength_ppp_verifier_clocked tm_bitLength_ppp_search_total tm_bitLength_ppp_pa_tfnpExists).1
  exact tm_bitLength_ppp_not_q1 (hiff.mpr ⟨c, k, hck⟩)

/-- Under `[Entailment.Consistent Peano]`, `Peano` certifies no standard bit-length polynomial clock
`(c, k)` for the combined specification `tmBitLengthPsiMatrix` of `uTMTFNPCode vCodeTMPPP`. -/
theorem tm_bitLength_ppp_uTMTFNP_no_pa_psi_clock [Entailment.Consistent Peano] (c k : Nat) :
    Peano ⊬ (tmBitLengthPsiMatrix switchedTMPPPOracleDef vCodeTMPPP cVTMPPP kVTMPPP)/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑(uTMTFNPCode vCodeTMPPP)] := by
  intro hck
  have hiff := (tm_bitLength_tfnp_q1_iff_clock_extraction switchedTMPPPOracleDef
    (fun M _ _ => ⟨switchedTMPPPOracleV (V := M), inferInstance⟩)
    vCodeTMPPP cVTMPPP kVTMPPP tm_bitLength_ppp_verifier_clocked tm_bitLength_ppp_search_total tm_bitLength_ppp_pa_tfnpExists).2.1
  exact tm_bitLength_ppp_not_q1 (hiff.mpr ⟨c, k, hck⟩)

/-- `Heyting` double-negation, unprovability, and Markov-rule instability consequences for the
physical two-tape universal Levin solver `uTMTFNPCode vCodeTMPPP` on switched `PPP^O`. -/
theorem tm_bitLength_ppp_heyting_consequences [Entailment.Consistent Peano] :
    let uT : ClosedTerm ℒₒᵣ := ↑(uTMTFNPCode vCodeTMPPP)
    let φ := intuitionisticReading
      ((tmBitLengthPsi switchedTMPPPOracleDef vCodeTMPPP cVTMPPP kVTMPPP)/[uT])
    (StandardRoot.Heyting ⊢ ∼∼φ) ∧ (StandardRoot.Heyting ⊬ φ) ∧
    (StandardRoot.Heyting ⊬ (∼∼φ 🡒 φ)) :=
  rawCert_instance_faithful_consequences
    (tmBitLengthPsiMatrix switchedTMPPPOracleDef vCodeTMPPP cVTMPPP kVTMPPP)
    (tmBitLengthPsiMatrix_supported switchedTMPPPOracleDef vCodeTMPPP cVTMPPP kVTMPPP)
    (uTMTFNPCode vCodeTMPPP)
    tm_bitLength_ppp_uTMTFNP_psi
    tm_bitLength_ppp_uTMTFNP_no_pa_psi_clock

/-- **Headline Physical Two-Tape Switched `PPP^O` Separation (`TMBitLengthTFNP_Q4 ∧ ¬Q1 ∧ ¬Q2 ∧ ¬Q3`):**
For the concrete physical two-tape `OracleTapeMachine` switched `PPP^O` problem
`(switchedTMPPPOracleDef, vCodeTMPPP, cVTMPPP, kVTMPPP)` (zero `OracleRAM` anywhere in the
specification, verifier, universal Levin solver, or linear-step tape-patching family):
- Unconditionally in `Peano`: `vCodeTMPPP` is bit-length clocked and bounded-length total
  (by first-order Pigeonhole), `tmBitLengthExists` holds (via `baseTMPPPSolverCode` in consistent
  models and linear-step `patchTMWordCode` in inconsistent models), **`TMBitLengthTFNP_Q4` holds**
  via `uTMTFNPCode vCodeTMPPP`, and `Peano ⊢ tmBitLengthPsi/[↑(uTMTFNPCode vCodeTMPPP)]`.
- Under `[Entailment.Consistent Peano]`: **`¬TMBitLengthTFNP_Q1 ∧ ¬TMBitLengthTFNP_Q2 ∧ ¬TMBitLengthTFNP_Q3`**,
  `Peano` certifies no standard bit-length polynomial clock `(c, k)` for `uTMTFNPCode vCodeTMPPP`,
  and in `Heyting`, `intuitionisticReading (tmBitLengthPsi/[↑(uTMTFNPCode vCodeTMPPP)])` is doubly
  negated (`HA ⊢ ∼∼φ`) yet unprovable (`HA ⊬ φ`) and Markov-unstable (`HA ⊬ ∼∼φ 🡒 φ`). -/
theorem tm_bitLength_ppp_switched_separation [Entailment.Consistent Peano] :
    let uT : ClosedTerm ℒₒᵣ := ↑(uTMTFNPCode vCodeTMPPP)
    let φ := intuitionisticReading
      ((tmBitLengthPsi switchedTMPPPOracleDef vCodeTMPPP cVTMPPP kVTMPPP)/[uT])
    (Peano ⊢ tmBitLengthVerifierClocked switchedTMPPPOracleDef vCodeTMPPP cVTMPPP kVTMPPP) ∧
    (Peano ⊢ tmBitLengthSearchTotal switchedTMPPPOracleDef vCodeTMPPP cVTMPPP kVTMPPP) ∧
    (Peano ⊢ tmBitLengthExists switchedTMPPPOracleDef vCodeTMPPP cVTMPPP kVTMPPP) ∧
    TMBitLengthTFNP_Q4 switchedTMPPPOracleDef vCodeTMPPP cVTMPPP kVTMPPP ∧
    (Peano ⊢ (tmBitLengthPsi switchedTMPPPOracleDef vCodeTMPPP cVTMPPP kVTMPPP)/[uT]) ∧
    ¬TMBitLengthTFNP_Q1 switchedTMPPPOracleDef vCodeTMPPP cVTMPPP kVTMPPP ∧
    ¬TMBitLengthTFNP_Q2 switchedTMPPPOracleDef vCodeTMPPP cVTMPPP kVTMPPP ∧
    ¬TMBitLengthTFNP_Q3 switchedTMPPPOracleDef vCodeTMPPP cVTMPPP kVTMPPP ∧
    (∀ c k : Nat,
      Peano ⊬ (tmBitLengthRunsWithinMatrix switchedTMPPPOracleDef)/[(↑k : ClosedTerm ℒₒᵣ), ↑c, uT]) ∧
    (StandardRoot.Heyting ⊢ ∼∼φ) ∧ (StandardRoot.Heyting ⊬ φ) ∧
    (StandardRoot.Heyting ⊬ (∼∼φ 🡒 φ)) :=
  ⟨tm_bitLength_ppp_verifier_clocked, tm_bitLength_ppp_search_total, tm_bitLength_ppp_pa_tfnpExists,
   tm_bitLength_ppp_q4, tm_bitLength_ppp_uTMTFNP_psi,
   tm_bitLength_ppp_not_q1, tm_bitLength_ppp_not_q2, tm_bitLength_ppp_not_q3,
   tm_bitLength_ppp_uTMTFNP_no_pa_clock,
   tm_bitLength_ppp_heyting_consequences.1,
   tm_bitLength_ppp_heyting_consequences.2.1,
   tm_bitLength_ppp_heyting_consequences.2.2⟩

end PNP.PhysicalTMArithmetizedTFNP
