/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BitLengthTFNPBridge
import PNP.ArithmeticCircuitClosure
import PNP.ArithmeticOracleSchedule

/-!
# Physical Two-Tape `OracleTapeMachine` Primitives and `OBlock` Combinators in `Peano`

This module builds the low-level two-tape oracle Turing machine infrastructure (`OBlock` combinators,
tape codecs, and five verified physical primitives) inside `𝗜𝚺₁` and `Peano` (`ArithmeticOracleCore.execOracle`
and `evalWordCodeV`), serving as the foundation for the structured `WProg` compiler.

## Architecture

1. **Section 1A — Physical Two-Tape Lemmas & Tape Codecs (`𝗜𝚺₁` / `Peano`):**
   - Establishes step-monotonicity for `evalOracle` and `evalWordCodeV`, cons-list absoluteness
     (`len`/`nth` on standard encoded programs), `AllBlank` invariants, parameterized `𝚷ᴬ₁`/`𝚺ᴬ₁`
     induction in `𝗜𝚺₁`, and unary/binary tape encodings (`encodeSyms`, `revSyms`,
     `queryWordHFS_encodeSyms`, `readWorkWord_encodeSyms`).

2. **Section 1B — Relocatable `OBlock` State-Machine Combinators:**
   - Defines relocatable multi-exit `OracleTapeMachine` blocks (`OBlock k`), installation
     predicates (`OInstalled`), and `𝗜𝚺₁` single-step transition lemmas (`step_rowAll`,
     `step_rowW`, `step_rowQ`, `step_rowQuery`, `observe_rowHalt`).

3. **Section 1C — Verified Two-Tape Primitives:**
   - Compiles and proves five core physical primitives (`skipRight1`, `skipLeft1`, `shiftSlotToQ1`,
     `restoreSlotFromQ1`, `queryWord1`) with exact step counts (`|w| + 2`, `4|w| + 3`, `7|w| + 9`).


**Scope boundary:** All theorems are verified inside Lean 4 using only the standard axioms
`[propext, Quot.sound, Classical.choice]`, operating strictly on physical two-tape
`OracleTapeMachine` semantics (`execOracle`, `evalOracle`, `evalWordCodeV`).
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PhysicalTMPrimitives

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.OracleTapeMachine PNP.HFSWordTable PNP.WordNormalization
open PNP.ArithmeticCoding PNP.ArithmeticMachine PNP.ArithmeticInput
open PNP.ArithmeticEvaluator PNP.ArithmeticPowerLaws PNP.ArithmeticOracleCore
open PNP.ArithmeticCircuitClosure PNP.ArithmeticOracleSchedule
open PNP.BitLengthTFNPBridge
open PNP.PrimitiveProofPredicate PNP.FiniteObstruction PNP.ConstructivePrenex
open PNP.BoundedTranslation PNP.ExistentialClockErasure PNP.StandardRoot
open PNP.ReadingTranslation PNP.TranslationErasure PNP.SlowProgram
open PNP.ArithmeticRegisterExecution (pair_natCast)

local notation "Seq" => FFL.FirstOrder.Arithmetic.Seq
local notation "wlen" => WordNormalization.length

local macro "tm_fast_pa" v:term : tactic => `(tactic| (
  have : ($v)↓[ℒₒᵣ] ⊧* 𝗜𝚺₁ := PNP.TFNPUniversalQ4.FastORing.instISigma1OfPeano;
  have : ($v)↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := PNP.TFNPUniversalQ4.FastORing.instPAminusOfPeano;
  have : CharZero $v := PNP.TFNPUniversalQ4.FastORingSimp.instCharZeroORing))

local macro "tm_fast_is1" v:term : tactic => `(tactic| (
  have : ($v)↓[ℒₒᵣ] ⊧* 𝗣𝗔⁻ := PNP.TFNPUniversalQ4.FastORing.instPAminusOfISigma1;
  have : CharZero $v := PNP.TFNPUniversalQ4.FastORingSimp.instCharZeroORing))

private theorem tm_fin_succ_3 {n : Nat} : (Fin.succ (3 : Fin (n + 4))) = 4 := rfl
private theorem tm_fin_succ_4 {n : Nat} : (Fin.succ (4 : Fin (n + 5))) = 5 := rfl
private theorem tm_fin_succ_5 {n : Nat} : (Fin.succ (5 : Fin (n + 6))) = 6 := rfl
private theorem tm_fin_succ_6 {n : Nat} : (Fin.succ (6 : Fin (n + 7))) = 7 := rfl
private theorem tm_fin_succ_7 {n : Nat} : (Fin.succ (7 : Fin (n + 8))) = 8 := rfl
private theorem tm_fin_succ_8 {n : Nat} : (Fin.succ (8 : Fin (n + 9))) = 9 := rfl
private theorem tm_fin_succ_9 {n : Nat} : (Fin.succ (9 : Fin (n + 10))) = 10 := rfl
private theorem tm_fin_succ_10 {n : Nat} : (Fin.succ (10 : Fin (n + 11))) = 11 := rfl
private theorem tm_fin_succ_11 {n : Nat} : (Fin.succ (11 : Fin (n + 12))) = 12 := rfl
private theorem tm_fin_succ_12 {n : Nat} : (Fin.succ (12 : Fin (n + 13))) = 13 := rfl
private theorem tm_fin_succ_13 {n : Nat} : (Fin.succ (13 : Fin (n + 14))) = 14 := rfl
private theorem tm_fin_succ_14 {n : Nat} : (Fin.succ (14 : Fin (n + 15))) = 15 := rfl
private theorem tm_fin_succ_15 {n : Nat} : (Fin.succ (15 : Fin (n + 16))) = 16 := rfl
private theorem tm_fin_succ_16 {n : Nat} : (Fin.succ (16 : Fin (n + 17))) = 17 := rfl
private theorem tm_fin_succ_17 {n : Nat} : (Fin.succ (17 : Fin (n + 18))) = 18 := rfl
private theorem tm_fin_succ_18 {n : Nat} : (Fin.succ (18 : Fin (n + 19))) = 19 := rfl
private theorem tm_fin_succ_19 {n : Nat} : (Fin.succ (19 : Fin (n + 20))) = 20 := rfl
private theorem tm_fin_succ_20 {n : Nat} : (Fin.succ (20 : Fin (n + 21))) = 21 := rfl
private theorem tm_fin_succ_21 {n : Nat} : (Fin.succ (21 : Fin (n + 22))) = 22 := rfl
private theorem tm_fin_succ_22 {n : Nat} : (Fin.succ (22 : Fin (n + 23))) = 23 := rfl
private theorem tm_fin_succ_23 {n : Nat} : (Fin.succ (23 : Fin (n + 24))) = 24 := rfl
private theorem tm_fin_succ_24 {n : Nat} : (Fin.succ (24 : Fin (n + 25))) = 25 := rfl
private theorem tm_fin_succ_25 {n : Nat} : (Fin.succ (25 : Fin (n + 26))) = 26 := rfl
private theorem tm_fin_succ_26 {n : Nat} : (Fin.succ (26 : Fin (n + 27))) = 27 := rfl
private theorem tm_fin_succ_27 {n : Nat} : (Fin.succ (27 : Fin (n + 28))) = 28 := rfl
private theorem tm_fin_succ_28 {n : Nat} : (Fin.succ (28 : Fin (n + 29))) = 29 := rfl
private theorem tm_fin_succ_29 {n : Nat} : (Fin.succ (29 : Fin (n + 30))) = 30 := rfl
private theorem tm_cons_app_10 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 10) → α) :
    Matrix.vecCons a v 10 = v 9 := rfl
private theorem tm_cons_app_11 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 11) → α) :
    Matrix.vecCons a v 11 = v 10 := rfl
private theorem tm_cons_app_12 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 12) → α) :
    Matrix.vecCons a v 12 = v 11 := rfl
private theorem tm_cons_app_13 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 13) → α) :
    Matrix.vecCons a v 13 = v 12 := rfl
private theorem tm_cons_app_14 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 14) → α) :
    Matrix.vecCons a v 14 = v 13 := rfl
private theorem tm_cons_app_15 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 15) → α) :
    Matrix.vecCons a v 15 = v 14 := rfl
private theorem tm_cons_app_16 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 16) → α) :
    Matrix.vecCons a v 16 = v 15 := rfl
private theorem tm_cons_app_17 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 17) → α) :
    Matrix.vecCons a v 17 = v 16 := rfl
private theorem tm_cons_app_18 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 18) → α) :
    Matrix.vecCons a v 18 = v 17 := rfl
private theorem tm_cons_app_19 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 19) → α) :
    Matrix.vecCons a v 19 = v 18 := rfl
private theorem tm_cons_app_20 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 20) → α) :
    Matrix.vecCons a v 20 = v 19 := rfl
private theorem tm_cons_app_21 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 21) → α) :
    Matrix.vecCons a v 21 = v 20 := rfl
private theorem tm_cons_app_22 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 22) → α) :
    Matrix.vecCons a v 22 = v 21 := rfl
private theorem tm_cons_app_23 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 23) → α) :
    Matrix.vecCons a v 23 = v 22 := rfl
private theorem tm_cons_app_24 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 24) → α) :
    Matrix.vecCons a v 24 = v 23 := rfl
private theorem tm_cons_app_25 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 25) → α) :
    Matrix.vecCons a v 25 = v 24 := rfl
private theorem tm_cons_app_26 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 26) → α) :
    Matrix.vecCons a v 26 = v 25 := rfl
private theorem tm_cons_app_27 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 27) → α) :
    Matrix.vecCons a v 27 = v 26 := rfl
private theorem tm_cons_app_28 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 28) → α) :
    Matrix.vecCons a v 28 = v 27 := rfl
private theorem tm_cons_app_29 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 29) → α) :
    Matrix.vecCons a v 29 = v 28 := rfl
private theorem tm_cons_app_30 {α : Type*} {n : Nat} (a : α) (v : Fin (n + 30) → α) :
    Matrix.vecCons a v 30 = v 29 := rfl
private theorem tm_op_num_val {α : Type*} [ORingStructure α] (n : Nat) (v : Fin 0 → α) :
    (Semiterm.Operator.numeral ℒₒᵣ n).val v = ORingStructure.numeral n := by
  rw [show v = ![] from funext fun i => Fin.elim0 i]; simp
private theorem tm_op_add_val {α : Type*} [ORingStructure α] (v : Fin 2 → α) :
    (Semiterm.Operator.Add.add (L := ℒₒᵣ)).val v = v 0 + v 1 := by
  rw [Matrix.fun_eq_vec_two v]; simp
private theorem tm_op_mul_val {α : Type*} [ORingStructure α] (v : Fin 2 → α) :
    (Semiterm.Operator.Mul.mul (L := ℒₒᵣ)).val v = v 0 * v 1 := by
  rw [Matrix.fun_eq_vec_two v]; simp
private theorem tm_comp₅ {α β : Type*} (g : α → β) (a b c d e : α) :
    g ∘ ![a, b, c, d, e] = ![g a, g b, g c, g d, g e] :=
  funext fun ⟨i, hi⟩ => match i with
    | 0 | 1 | 2 | 3 | 4 => rfl
    | _ + 5 => absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 5 _))
private theorem tm_comp₆ {α β : Type*} (g : α → β) (a b c d e f : α) :
    g ∘ ![a, b, c, d, e, f] = ![g a, g b, g c, g d, g e, g f] :=
  funext fun ⟨i, hi⟩ => match i with
    | 0 | 1 | 2 | 3 | 4 | 5 => rfl
    | _ + 6 => absurd hi (Nat.not_lt_of_ge (Nat.le_add_left 6 _))

local syntax "tm_evalb_simp" " [" Lean.Parser.Tactic.simpLemma,* "]"
  (Lean.Parser.Tactic.location)? : tactic
local macro_rules
  | `(tactic| tm_evalb_simp [$ts,*] $[$loc]?) => `(tactic| simp only [
      $ts,*, Semiformula.Evalb, Function.comp_apply, Nat.succ_eq_add_one, Nat.reduceAdd,
      Fin.isValue, Fin.Fin1.eq_one, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
      Fin.succ_two_eq_three, tm_fin_succ_3, tm_fin_succ_4, tm_fin_succ_5, tm_fin_succ_6,
      tm_fin_succ_7, tm_fin_succ_8, tm_fin_succ_9, tm_fin_succ_10, tm_fin_succ_11,
      tm_fin_succ_12, tm_fin_succ_13, tm_fin_succ_14, tm_fin_succ_15, tm_fin_succ_16,
      tm_fin_succ_17, tm_fin_succ_18, tm_fin_succ_19, tm_fin_succ_20, tm_fin_succ_21,
      tm_fin_succ_22, tm_fin_succ_23, tm_fin_succ_24, tm_fin_succ_25, tm_fin_succ_26,
      tm_fin_succ_27, tm_fin_succ_28, tm_fin_succ_29,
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
      Semiterm.val_bvar, Semiterm.val_operator, tm_op_num_val, tm_op_add_val, tm_op_mul_val,
      Matrix.comp₀, Matrix.comp₁, Matrix.comp₂, Matrix.comp₃, Matrix.comp₄, tm_comp₅, tm_comp₆,
      Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_app_two,
      Matrix.cons_app_three, Matrix.cons_app_four, Matrix.cons_app_five, Matrix.cons_app_six,
      Matrix.cons_app_seven, Matrix.cons_app_eight, Language.TermRec.Construction.cons_app_9,
      tm_cons_app_10, tm_cons_app_11, tm_cons_app_12, tm_cons_app_13, tm_cons_app_14,
      tm_cons_app_15, tm_cons_app_16, tm_cons_app_17, tm_cons_app_18, tm_cons_app_19,
      tm_cons_app_20, tm_cons_app_21, tm_cons_app_22, tm_cons_app_23, tm_cons_app_24,
      tm_cons_app_25, tm_cons_app_26, tm_cons_app_27, tm_cons_app_28, tm_cons_app_29,
      tm_cons_app_30,
      Tarski.Structure.Mul.mul, Tarski.Structure.LE.le,
      Tarski.Structure.eq_iff_eq, Tarski.Structure.lt_iff_lt, Tarski.Structure.mem_iff_mem,
      ORingStructure.zero_eq_zero, ORingStructure.one_eq_one, numeral_two_eq_two,
      numeral_three_eq_three, numeral_eq_natCast, Nat.cast_ofNat, Nat.cast_zero, Nat.cast_one,
      pi₁_pair, pi₂_pair,
      ↓existsAndEq, exists_and_left, exists_eq_left, exists_eq_right, exists_eq_right_right,
      exists_eq_left', exists_eq_right', forall_eq, forall_eq', true_and, and_true, ne_eq]
      $[$loc]?)

/-! ## Section 1: Core Physical Two-Tape Lemmas & `WordVM` Compiler (`𝗜𝚺₁` / `Peano`) -/

section CoreTMLemmas
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- `stepOracleVal` fixes any configuration whose `observeOracle` output is nonzero. -/
theorem stepOracleVal_fixed_of_observe_ne_zero (OVal : V → V → V) (param e cfg tr : V)
    (hobs : observeOracle e cfg ≠ 0) :
    stepOracleVal OVal param e ⟪cfg, tr⟫ = ⟪cfg, tr⟫ := by
  have hm : oracleBranchMode e cfg = 0 := by
    unfold observeOracle at hobs
    dsimp only at hobs
    split_ifs at hobs with h
    · unfold oracleBranchMode
      dsimp only
      have h0 : exponent (lookupOracle e (program cfg) (coefficient (coefficient cfg))
          (coefficient (exponent cfg)) - 1) = 0 := h.2.1
      have hne11 : (0 : V) ≠ 11 := by norm_num
      simp [h0, hne11]
    · exact absurd rfl hobs
  have hm2 : oracleBranchMode e cfg ≠ 2 := by rw [hm]; norm_num
  have hm1 : oracleBranchMode e cfg ≠ 1 := by rw [hm]; norm_num
  simp [stepOracleVal, stepCfgByAnswer, hm, hm2, hm1]

/-- Monotonicity of `evalOracle`: once `evalOracle` returns a nonzero tag (`1` or `2`),
increasing the step budget preserves the exact tag. -/
theorem evalOracle_mono (OVal : V → V → V) {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {param e x t₁ t₂ : V}
    (hle : t₁ ≤ t₂) (hobs : evalOracle OVal hO param e x t₁ ≠ 0) :
    evalOracle OVal hO param e x t₂ = evalOracle OVal hO param e x t₁ := by
  obtain ⟨u, rfl⟩ := le_iff_exists_add.mp hle
  unfold evalOracle at hobs ⊢
  rw [execOracle_eq_runOracle, execOracle_eq_runOracle, runOracle_add]
  set z := runOracle OVal hO param e ⟪initOracle x, 0⟫ t₁
  have hfix : stepOracleVal OVal param e z = z := by
    have hz : z = ⟪π₁ z, π₂ z⟫ := (pair_unpair z).symm
    rw [hz]
    exact stepOracleVal_fixed_of_observe_ne_zero OVal param e (π₁ z) (π₂ z) hobs
  rw [runOracle_fixed OVal hO hfix u]

/-- Monotonicity of `evalWordCodeV`: once `evalWordCodeV` halts with `y + 1`, increasing
the step budget preserves the exact output word `y + 1`. -/
theorem evalWordCodeV_mono (OVal : V → V → V) {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {param e x t₁ t₂ y : V}
    (hle : t₁ ≤ t₂) (h : evalWordCodeV OVal hO param e x t₁ = y + 1) :
    evalWordCodeV OVal hO param e x t₂ = y + 1 := by
  obtain ⟨u, rfl⟩ := le_iff_exists_add.mp hle
  unfold evalWordCodeV at h ⊢
  dsimp only at h ⊢
  split_ifs at h with h2
  · have hne : observeOracle e (π₁ (execOracle OVal hO param e x t₁)) ≠ 0 := by
      rw [h2]; norm_num
    rw [execOracle_eq_runOracle] at h2 hne h ⊢
    rw [runOracle_add]
    set z := runOracle OVal hO param e ⟪initOracle x, 0⟫ t₁
    have hfix : stepOracleVal OVal param e z = z := by
      have hz : z = ⟪π₁ z, π₂ z⟫ := (pair_unpair z).symm
      rw [hz]
      exact stepOracleVal_fixed_of_observe_ne_zero OVal param e (π₁ z) (π₂ z) hne
    rw [runOracle_fixed OVal hO hfix u]
    simp [h2, h]
  · exact absurd h (zero_ne_add_one y)

/-- Standard-list length absoluteness: `len (Encodable.encode xs : V) = xs.length`. -/
theorem len_encode_list_cast {α : Type*} [Encodable α] (xs : List α) :
    len ((Encodable.encode xs : Nat) : V) = (xs.length : V) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      rw [ArithmeticMachine.encode_list_cons, adjoin_def, nat_pair_eq,
        Nat.cast_add, Nat.cast_one, pair_natCast, ← adjoin_def, len_adjoin, ih]
      simp

/-- Standard-list indexing absoluteness: `nth (Encodable.encode xs : V) i = Encodable.encode xs[i]`. -/
theorem nth_encode_list_cast {α : Type*} [Encodable α] (xs : List α) (i : Nat)
    (hi : i < xs.length) :
    nth ((Encodable.encode xs : Nat) : V) (i : V) = ((Encodable.encode xs[i] : Nat) : V) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
      rw [ArithmeticMachine.encode_list_cons, adjoin_def, nat_pair_eq,
        Nat.cast_add, Nat.cast_one, pair_natCast, ← adjoin_def]
      cases i with
      | zero => simp [nth_adjoin_zero]
      | succ j =>
          simp only [Nat.cast_add, Nat.cast_one, List.getElem_cons_succ]
          rw [nth_adjoin_succ]
          exact ih j (by simpa using hi)

/-- Standard `pack` cast law: `((pack a b c : Nat) : V) = pack (a : V) (b : V) (c : V)`. -/
theorem pack_natCast (a b c : Nat) :
    ((Encodable.encode ((a, b, c) : OracleTapeMachine.Instruction) : Nat) : V) =
      pack (a : V) (b : V) (c : V) := by
  simp [pack, Encodable.encode_prod_val, pair_natCast]

/-- Predicate asserting every entry of cons-coded symbol list `s` is blank (`0`). -/
def AllBlank (s : V) : Prop := ∀ i < len s, s.[i] = 0

/-- The empty symbol list `0` is `AllBlank`. -/
theorem allBlank_zero : AllBlank (0 : V) := fun i hi => by simp at hi

/-- Prepending a blank (`0`) preserves `AllBlank`. -/
theorem allBlank_adjoin {s : V} (h : AllBlank s) : AllBlank (0 ∷ s) := by
  intro i hi
  rw [len_adjoin] at hi
  rcases zero_or_succ i with rfl | ⟨j, rfl⟩
  · simp [nth_adjoin_zero]
  · rw [nth_adjoin_succ]
    exact h j (by simpa using hi)

/-- Any `AllBlank` list has head `fstIdx s = 0`. -/
theorem allBlank_fst {s : V} (h : AllBlank s) : fstIdx s = 0 := by
  rcases zero_or_succ s with rfl | ⟨m, hm⟩
  · simp [fstIdx, pi₁_zero]
  · have hs : s = π₁ m ∷ π₂ m := by rw [hm, adjoin_def, pair_unpair]
    have hpos : (0 : V) < len s := by
      rw [hs, len_adjoin]
      exact lt_of_le_of_lt (Arithmetic.zero_le _) (lt_add_one _)
    have h0 := h 0 hpos
    rw [hs, nth_adjoin_zero] at h0
    simpa [fstIdx, hm] using h0

/-- Any `AllBlank` list has `AllBlank` tail `sndIdx s`. -/
theorem allBlank_snd {s : V} (h : AllBlank s) : AllBlank (sndIdx s) := by
  rcases zero_or_succ s with rfl | ⟨m, hm⟩
  · simpa [sndIdx, pi₂_zero] using (allBlank_zero (V := V))
  · have hs : s = π₁ m ∷ π₂ m := by rw [hm, adjoin_def, pair_unpair]
    have hsnd : sndIdx s = π₂ m := by simp [sndIdx, hm]
    rw [hsnd]
    intro j hj
    have hj1 : j + 1 < len s := by rw [hs, len_adjoin]; exact add_lt_add_left hj 1
    have h1 := h (j + 1) hj1
    rw [hs, nth_adjoin_succ] at h1
    exact h1

/-- Subtraction characterization helper in `𝗜𝚺₁`: if `b + c = a`, then `a - b = c`. -/
private theorem tm_sub_of_add {a b c : V} (h : b + c = a) : a - b = c := by
  have h1 : b + (a - b) = a := by
    rw [add_comm]
    exact sub_add_self_of_le (h ▸ le_self_add)
  exact add_left_cancel (h1.trans h.symm)

/-- Fast `𝚷ᴬ₁` induction on `n : V` from a concrete `𝚷ᴬ₁.Semisentence (k + 1)` and parameters. -/
private theorem pi1_ind_param {k : Nat} (φ : 𝚷ᴬ₁.Semisentence (k + 1)) (params : Fin k → V)
    (P : V → Prop) (hiff : ∀ n : V, P n ↔ φ.val.Evalb (n :> params))
    (hz : P 0) (hs : ∀ n : V, P n → P (n + 1)) (n : V) : P n := by
  let ω : Rew ℒₒᵣ Empty (k + 1) (Fin k) 1 := Rew.bind (#0 :> fun i => &i) Empty.elim
  have hd : 𝚷ᴬ₁-Predicate[V] (fun x : V => (ω ▹ φ.val).Eval ![x] params) :=
    Bounding.definablePred_of_hierarchy (φ.pi_prop.rew ω) params
  have heq : ∀ x : V, (ω ▹ φ.val).Eval ![x] params ↔ P x := fun x => by
    rw [hiff x, Semiformula.Evalb, Semiformula.eval_rew]
    refine iff_of_eq (congrArg₂ (Semiformula.Eval · · φ.val) ?_ (funext fun e => Empty.elim e))
    funext j; cases j using Fin.cases with | zero => rfl | succ _ => rfl
  refine (heq n).mp ?_
  induction n using ISigma1.pi1_succ_induction
  · exact hd
  case zero => exact (heq 0).mpr hz
  case succ n ih => exact (heq (n + 1)).mpr (hs n ((heq n).mp ih))

/-- Fast `𝚺ᴬ₁` induction on `n : V` from a concrete `𝚺ᴬ₁.Semisentence (k + 1)` and parameters. -/
private theorem sig1_ind_param {k : Nat} (φ : 𝚺ᴬ₁.Semisentence (k + 1)) (params : Fin k → V)
    (P : V → Prop) (hiff : ∀ n : V, P n ↔ φ.val.Evalb (n :> params))
    (hz : P 0) (hs : ∀ n : V, P n → P (n + 1)) (n : V) : P n := by
  let ω : Rew ℒₒᵣ Empty (k + 1) (Fin k) 1 := Rew.bind (#0 :> fun i => &i) Empty.elim
  have hd : 𝚺ᴬ₁-Predicate[V] (fun x : V => (ω ▹ φ.val).Eval ![x] params) :=
    Bounding.definablePred_of_hierarchy (φ.sigma_prop.rew ω) params
  have heq : ∀ x : V, (ω ▹ φ.val).Eval ![x] params ↔ P x := fun x => by
    rw [hiff x, Semiformula.Evalb, Semiformula.eval_rew]
    refine iff_of_eq (congrArg₂ (Semiformula.Eval · · φ.val) ?_ (funext fun e => Empty.elim e))
    funext j; cases j using Fin.cases with | zero => rfl | succ _ => rfl
  refine (heq n).mp ?_
  induction n using ISigma1.sigma1_succ_induction
  · exact hd
  case zero => exact (heq 0).mpr hz
  case succ n ih => exact (heq (n + 1)).mpr (hs n ((heq n).mp ih))

/-- `PR.Blueprint` reversing a prefix of HFS word `w` onto a cons-coded symbol list `acc`,
shifting each bit `b ∈ {0, 1}` to tape symbol `b + 1 ∈ {1, 2}`. -/
def revSymsBlueprint : PR.Blueprint 2 where
  zero := .mkSigma “z w acc. z = acc”
  succ := .mkSigma “u z i w acc. ∃ b, !znthDef b w i ∧ !adjoinDef u (b + 1) z”

/-- Model-level realization of `revSymsBlueprint`. -/
noncomputable def revSymsConstruction : PR.Construction V revSymsBlueprint where
  zero := fun v => v 1
  succ := fun v i z => (znth (v 0) i + 1) ∷ z
  zero_defined := .mk fun _ => by simp [revSymsBlueprint]
  succ_defined := .mk fun _ => by simp [revSymsBlueprint]

/-- `k`-step reversed symbol encoding of `w` onto `acc`. -/
noncomputable def revSymsIter (w acc k : V) : V :=
  revSymsConstruction.result ![w, acc] k

/-- `𝚺ᴬ₁` graph formula for `fun k w acc => revSymsIter w acc k`. -/
def revSymsIterDef : 𝚺ᴬ₁.Semisentence 4 := revSymsBlueprint.resultDef

instance revSymsIter_defined :
    𝚺ᴬ₁-Function₃[V] (fun k w acc => revSymsIter w acc k) via revSymsIterDef :=
  .mk fun _ => by simp [revSymsIterDef, revSymsConstruction.result_defined_iff]; rfl

instance revSymsIter_definable :
    𝚺ᴬ₁-Function₃[V] (fun k w acc => revSymsIter w acc k) :=
  revSymsIter_defined.to_definable

/-- Full reversed symbol encoding `revSyms w acc` of HFS word `w` onto `acc`. -/
noncomputable def revSyms (w acc : V) : V := revSymsIter w acc (lh w)

/-- Base case of `revSymsIter`. -/
@[simp] theorem revSymsIter_zero (w acc : V) : revSymsIter w acc 0 = acc := by
  simp [revSymsIter, revSymsConstruction]

/-- Step law of `revSymsIter`. -/
@[simp] theorem revSymsIter_succ (w acc k : V) :
    revSymsIter w acc (k + 1) = (znth w k + 1) ∷ revSymsIter w acc k := by
  simp [revSymsIter, revSymsConstruction]

/-- `revSyms 0 acc = acc`. -/
@[simp] theorem revSyms_zero (acc : V) : revSyms 0 acc = acc := by
  simp [revSyms]

private def revSymsCongrDef : 𝚷ᴬ₁.Semisentence 5 := .mkPi
  “m k w1 w2 acc. m ≤ k → ∀ r1 r2, !revSymsIterDef.val r1 m w1 acc →
    !revSymsIterDef.val r2 m w2 acc → r1 = r2”

private theorem revSymsIter_congr {w₁ w₂ acc k : V} (h : ∀ i < k, znth w₁ i = znth w₂ i) :
    revSymsIter w₁ acc k = revSymsIter w₂ acc k := by
  refine pi1_ind_param revSymsCongrDef ![k, w₁, w₂, acc]
    (fun m => m ≤ k → revSymsIter w₁ acc m = revSymsIter w₂ acc m)
    (fun m => by
      tm_evalb_simp [revSymsCongrDef, revSymsIter_defined.iff]
      simp)
    (fun _ => by simp)
    (fun m ih hm => by
      have hm_lt : m < k := Arithmetic.succ_le_iff_lt.mp hm
      rw [revSymsIter_succ, revSymsIter_succ, h m hm_lt, ih (le_of_lt hm_lt)])
    k (le_refl k)

/-- Appending one bit to HFS sequence `w` prepends `b + 1` onto `revSyms w acc`. -/
theorem revSyms_seqCons {w : V} (hw : Seq w) (b acc : V) :
    revSyms (w ⁀' b) acc = (b + 1) ∷ revSyms w acc := by
  unfold revSyms
  rw [hw.lh_seqCons, revSymsIter_succ, znth_append_last hw]
  congr 1
  exact revSymsIter_congr fun i hi => znth_append_old hw hi b

/-- `PR.Blueprint` scanning backward over the last `k` bits of HFS word `w` (length `l`)
and prepending `znth w (l - (i + 1)) + 1` onto `tail`. -/
def encodeSymsBlueprint : PR.Blueprint 3 where
  zero := .mkSigma “z w l tail. z = tail”
  succ := .mkSigma “u z i w l tail. ∃ j b, !subDef j l (i + 1) ∧ !znthDef b w j ∧ !adjoinDef u (b + 1) z”

/-- Model-level realization of `encodeSymsBlueprint`. -/
noncomputable def encodeSymsConstruction : PR.Construction V encodeSymsBlueprint where
  zero := fun v => v 2
  succ := fun v i z => (znth (v 0) (v 1 - (i + 1)) + 1) ∷ z
  zero_defined := .mk fun _ => by simp [encodeSymsBlueprint]
  succ_defined := .mk fun _ => by simp [encodeSymsBlueprint]

/-- Backward `k`-step forward-order symbol encoding of `w` onto `tail`. -/
noncomputable def encodeSymsIter (w l tail k : V) : V :=
  encodeSymsConstruction.result ![w, l, tail] k

/-- `𝚺ᴬ₁` graph formula for `encodeSymsIter`. -/
def encodeSymsIterDef : 𝚺ᴬ₁.Semisentence 5 := encodeSymsBlueprint.resultDef

instance encodeSymsIter_defined :
    𝚺ᴬ₁.DefinedFunction (fun v : Fin 4 → V => encodeSymsIter (v 1) (v 2) (v 3) (v 0))
      encodeSymsIterDef :=
  .mk fun _ => by simp [encodeSymsIterDef, encodeSymsConstruction.result_defined_iff]; rfl

instance encodeSymsIter_definable :
    𝚺ᴬ₁.DefinableFunction (fun v : Fin 4 → V => encodeSymsIter (v 1) (v 2) (v 3) (v 0)) :=
  encodeSymsIter_defined.to_definable

/-- Full forward-order tape symbol encoding of HFS word `w` followed by `tail`. -/
noncomputable def encodeSyms (w tail : V) : V := encodeSymsIter w (lh w) tail (lh w)

/-- Base case of `encodeSymsIter`. -/
@[simp] theorem encodeSymsIter_zero (w l tail : V) : encodeSymsIter w l tail 0 = tail := by
  simp [encodeSymsIter, encodeSymsConstruction]

/-- Step law of `encodeSymsIter`. -/
@[simp] theorem encodeSymsIter_succ (w l tail k : V) :
    encodeSymsIter w l tail (k + 1) = (znth w (l - (k + 1)) + 1) ∷ encodeSymsIter w l tail k := by
  simp [encodeSymsIter, encodeSymsConstruction]

/-- `encodeSyms 0 tail = tail`. -/
@[simp] theorem encodeSyms_zero (tail : V) : encodeSyms 0 tail = tail := by
  simp [encodeSyms]

private def encodeSymsShiftDef : 𝚷ᴬ₁.Semisentence 4 := .mkPi
  “m w l tail. m ≤ l → ∀ b t' r1 r2, !znthDef b w l → !adjoinDef t' (b + 1) tail →
    !encodeSymsIterDef.val r1 (m + 1) w (l + 1) tail →
    !encodeSymsIterDef.val r2 m w l t' → r1 = r2”

/-- Suffix-stepping law for `encodeSymsIter`: splitting off the first step onto `tail`. -/
theorem encodeSymsIter_shift (w l tail k : V) (hk : k ≤ l) :
    encodeSymsIter w (l + 1) tail (k + 1) =
      encodeSymsIter w l ((znth w l + 1) ∷ tail) k := by
  refine pi1_ind_param encodeSymsShiftDef ![w, l, tail]
    (fun m => m ≤ l → encodeSymsIter w (l + 1) tail (m + 1) =
      encodeSymsIter w l ((znth w l + 1) ∷ tail) m)
    (fun m => by
      tm_evalb_simp [encodeSymsShiftDef, encodeSymsIter_defined.iff]
      constructor
      · intro h hm _ _ _ _ rfl rfl rfl rfl; exact h hm
      · intro h hm; exact h hm _ _ _ _ rfl rfl rfl rfl)
    (fun _ => by
      rw [encodeSymsIter_succ, encodeSymsIter_zero, encodeSymsIter_zero, zero_add, add_sub_self])
    (fun m ih hm => by
      have hml : m < l := Arithmetic.succ_le_iff_lt.mp hm
      have hsub : (l + 1) - (m + 1 + 1) = l - (m + 1) := by
        refine tm_sub_of_add ?_
        have h1 : (l - (m + 1)) + (m + 1) = l := sub_add_self_of_le hm
        calc (m + 1 + 1) + (l - (m + 1))
            = (l - (m + 1) + (m + 1)) + 1 := by ac_rfl
          _ = l + 1 := by rw [h1]
      rw [encodeSymsIter_succ w (l + 1) tail (m + 1), encodeSymsIter_succ w l _ m,
        hsub, ih (le_of_lt hml)])
    k hk

private def encodeSymsCongrDef : 𝚷ᴬ₁.Semisentence 5 := .mkPi
  “m l w1 w2 tail. m ≤ l → ∀ r1 r2, !encodeSymsIterDef.val r1 m w1 l tail →
    !encodeSymsIterDef.val r2 m w2 l tail → r1 = r2”

/-- Congruence of `encodeSymsIter` when `w₁, w₂` agree on indices `< l`. -/
theorem encodeSymsIter_congr {w₁ w₂ l tail k : V} (hk : k ≤ l)
    (h : ∀ i < l, znth w₁ i = znth w₂ i) :
    encodeSymsIter w₁ l tail k = encodeSymsIter w₂ l tail k := by
  refine pi1_ind_param encodeSymsCongrDef ![l, w₁, w₂, tail]
    (fun m => m ≤ l → encodeSymsIter w₁ l tail m = encodeSymsIter w₂ l tail m)
    (fun m => by
      tm_evalb_simp [encodeSymsCongrDef, encodeSymsIter_defined.iff]
      simp)
    (fun _ => by simp)
    (fun m ih hm => by
      have hlt : l - (m + 1) < l := by
        have hpos : (0 : V) < m + 1 := lt_of_le_of_lt (Arithmetic.zero_le _) (lt_add_one _)
        have hsum : (l - (m + 1)) + (m + 1) = l := sub_add_self_of_le hm
        calc l - (m + 1) < (l - (m + 1)) + (m + 1) := lt_add_of_pos_right (l - (m + 1)) hpos
          _ = l := hsum
      rw [encodeSymsIter_succ, encodeSymsIter_succ, h _ hlt, ih (le_trans le_self_add hm)])
    k hk

/-- Appending one bit `b` onto HFS sequence `w` pushes `(b + 1)` into `tail` under `encodeSyms`. -/
theorem encodeSyms_seqCons {w : V} (hw : Seq w) (b tail : V) :
    encodeSyms (w ⁀' b) tail = encodeSyms w ((b + 1) ∷ tail) := by
  unfold encodeSyms
  rw [hw.lh_seqCons, encodeSymsIter_shift (w ⁀' b) (lh w) tail (lh w) (le_refl _),
    znth_append_last hw]
  exact encodeSymsIter_congr (le_refl _) fun i hi => znth_append_old hw hi b

private def encodeSymsInputDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “k w l. ∃ r, !encodeSymsIterDef.val r k w l 0 ∧ !scanDef.val r k w l”

/-- `encodeSyms w 0` equals `ArithmeticInput.input w` for every normalized HFS `Word w`. -/
theorem encodeSyms_eq_input {w : V} (hw : Word w) : encodeSyms w 0 = input w := by
  unfold encodeSyms input
  rw [norm_of_word hw, length_of_word hw]
  exact sig1_ind_param encodeSymsInputDef ![w, lh w]
    (fun k => encodeSymsIter w (lh w) 0 k = scan w (lh w) k)
    (fun k => by tm_evalb_simp [encodeSymsInputDef, encodeSymsIter_defined.iff, scan_defined.iff])
    (by simp)
    (fun k ih => by rw [encodeSymsIter_succ, scan_succ, ih])
    (lh w)

private def encodeSymsLenDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “k w l tail. ∃ r lr lt, !encodeSymsIterDef.val r k w l tail ∧ !lenDef lr r ∧ !lenDef lt tail ∧ lr = k + lt”

/-- `encodeSyms w tail` has length `lh w + len tail`. -/
theorem encodeSyms_len (w tail : V) : len (encodeSyms w tail) = lh w + len tail := by
  unfold encodeSyms
  exact sig1_ind_param encodeSymsLenDef ![w, lh w, tail]
    (fun k => len (encodeSymsIter w (lh w) tail k) = k + len tail)
    (fun k => by tm_evalb_simp [encodeSymsLenDef, encodeSymsIter_defined.iff])
    (by simp)
    (fun k ih => by rw [encodeSymsIter_succ, len_adjoin, ih]; ac_rfl)
    (lh w)

private def queryScanEncInvDef : 𝚷ᴬ₁.Semisentence 4 := .mkPi
  “i w tail enc. ∀ lw, !lhDef lw w → i ≤ lw → ∀ qs sw rem d,
    !queryScanIterDef.val qs i enc → !sliceWordDef.val sw w 0 i →
    !subDef d lw i → !encodeSymsIterDef.val rem d w lw tail →
    !pairDef qs sw rem”

private def queryScanFixDef : 𝚺ᴬ₁.Semisentence 4 := .mkSigma
  “u w tail enc. ∃ lw qs, !lhDef lw w ∧ !queryScanIterDef.val qs (lw + u) enc ∧
    !pi₁Def w qs ∧ (!pi₂Def tail qs ∨ !pi₂Def 0 qs)”

private theorem queryScanIter_zero (r : V) : queryScanIter r 0 = ⟪0, r⟫ := by
  simp [queryScanIter, queryScanConstruction]

private theorem queryScanIter_succ (r t : V) :
    queryScanIter r (t + 1) = queryScanStep (queryScanIter r t) := by
  simp [queryScanIter, queryScanConstruction]

/-- Reading `queryScanIter` from `encodeSyms w tail` (where `fstIdx tail = 0`) recovers `w`
after at least `lh w` iterations. -/
theorem queryScanIter_encodeSyms {w : V} (hw : Word w) {tail : V} (ht0 : fstIdx tail = 0) :
    ∀ k, lh w ≤ k →
      π₁ (queryScanIter (encodeSyms w tail) k) = w := by
  have hinv : ∀ i : V, i ≤ lh w →
      queryScanIter (encodeSyms w tail) i =
        ⟪sliceWord w 0 i, encodeSymsIter w (lh w) tail (lh w - i)⟫ := by
    intro i
    refine pi1_ind_param queryScanEncInvDef ![w, tail, encodeSyms w tail]
      (fun i => i ≤ lh w →
        queryScanIter (encodeSyms w tail) i =
          ⟪sliceWord w 0 i, encodeSymsIter w (lh w) tail (lh w - i)⟫)
      (fun i => by
        tm_evalb_simp [queryScanEncInvDef, queryScanIter_defined.iff,
          sliceWord_defined.iff, encodeSymsIter_defined.iff]
        constructor
        · intro h hi _ _ _ _ rfl rfl rfl rfl; exact h hi
        · intro h hi; exact h hi _ _ _ _ rfl rfl rfl rfl)
      (fun _ => by simp [queryScanIter_zero, encodeSyms])
      (fun i ih hi => by
        have hil : i < lh w := Arithmetic.succ_le_iff_lt.mp hi
        have hsub : lh w - i = (lh w - (i + 1)) + 1 := by
          have h1 := sub_add_self_of_le (le_of_lt hil)
          have h2 := sub_add_self_of_le hi
          have h3 : ((lh w - (i + 1)) + 1) + i = lh w := by
            rw [add_assoc, add_comm 1 i, h2]
          exact add_right_cancel (h1.trans h3.symm)
        have hsub2 : lh w - (lh w - (i + 1) + 1) = i := by
          rw [← hsub]
          exact tm_sub_of_add (sub_add_self_of_le (le_of_lt hil))
        rw [queryScanIter_succ, ih (le_of_lt hil), hsub, encodeSymsIter_succ, hsub2]
        unfold queryScanStep
        simp only [pi₁_pair, pi₂_pair, fstIdx_adjoin, sndIdx_adjoin]
        have hbit : znth w i = 0 ∨ znth w i = 1 :=
          le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp (hw.2 i hil))
        have hne0 : (znth w i + 1) ∷ encodeSymsIter w (lh w) tail (lh w - (i + 1)) ≠ 0 := by
          rw [adjoin_def]; exact ne_of_gt (lt_of_le_of_lt (Arithmetic.zero_le _) (lt_add_one _))
        have h12 : znth w i + 1 = 1 ∨ znth w i + 1 = 2 := by
          rcases hbit with hb | hb
          · left; rw [hb, zero_add]
          · right; rw [hb, one_add_one_eq_two]
        have hcond : (znth w i + 1) ∷ encodeSymsIter w (lh w) tail (lh w - (i + 1)) ≠ 0 ∧
            (znth w i + 1 = 1 ∨ znth w i + 1 = 2) := ⟨hne0, h12⟩
        rw [ite_eq_left_iff.mpr (fun hn => absurd hcond hn), add_sub_self, sliceWord_succ, zero_add])
      i
  have hfix : ∀ u : V,
      π₁ (queryScanIter (encodeSyms w tail) (lh w + u)) = w ∧
      (π₂ (queryScanIter (encodeSyms w tail) (lh w + u)) = tail ∨
       π₂ (queryScanIter (encodeSyms w tail) (lh w + u)) = 0) := by
    intro u
    refine sig1_ind_param queryScanFixDef ![w, tail, encodeSyms w tail]
      (fun u => π₁ (queryScanIter (encodeSyms w tail) (lh w + u)) = w ∧
        (π₂ (queryScanIter (encodeSyms w tail) (lh w + u)) = tail ∨
         π₂ (queryScanIter (encodeSyms w tail) (lh w + u)) = 0))
      (fun u => by
        tm_evalb_simp [queryScanFixDef, queryScanIter_defined.iff, eq_comm])
      (by
        rw [add_zero, hinv (lh w) (le_refl _), Arithmetic.sub_self, encodeSymsIter_zero,
          sliceWord_self hw.1, pi₁_pair, pi₂_pair]
        exact ⟨rfl, Or.inl rfl⟩)
      (fun u ih => by
        rw [← add_assoc, queryScanIter_succ]
        unfold queryScanStep
        rcases ih.2 with h2 | h2
        · have hnot : ¬(π₂ (queryScanIter (encodeSyms w tail) (lh w + u)) ≠ 0 ∧
              (fstIdx (π₂ (queryScanIter (encodeSyms w tail) (lh w + u))) = 1 ∨
               fstIdx (π₂ (queryScanIter (encodeSyms w tail) (lh w + u))) = 2)) := by
            rw [h2, ht0]; norm_num
          simp [hnot, ih.1]
        · have hnot : ¬(π₂ (queryScanIter (encodeSyms w tail) (lh w + u)) ≠ 0 ∧
              (fstIdx (π₂ (queryScanIter (encodeSyms w tail) (lh w + u))) = 1 ∨
               fstIdx (π₂ (queryScanIter (encodeSyms w tail) (lh w + u))) = 2)) := by
            rw [h2]; simp
          simp [hnot, ih.1])
      u
  intro k hk
  obtain ⟨u, rfl⟩ := le_iff_exists_add.mp hk
  exact (hfix u).1

private def lenLeSelfDef : 𝚷ᴬ₁.Semisentence 1 := .mkPi
  “n. ∀ s < n + 1, ∀ l, !lenDef l s → l ≤ s”

/-- Any cons-coded list has `len s ≤ s`. -/
theorem len_le_self (s : V) : len s ≤ s := by
  have hall : ∀ n : V, ∀ s < n + 1, len s ≤ s := fun n =>
    pi1_ind_param lenLeSelfDef ![]
      (fun n => ∀ s < n + 1, len s ≤ s)
      (fun n => by
        tm_evalb_simp [lenLeSelfDef])
      (fun s hs => by
        have hs0 : s = 0 := le_antisymm (lt_succ_iff_le.mp (by simpa using hs)) (Arithmetic.zero_le _)
        subst hs0; simp)
      (fun n ih s hs => by
        rcases zero_or_succ s with rfl | ⟨m, hm⟩
        · simp
        · have hs' : s = π₁ m ∷ π₂ m := by rw [hm, adjoin_def, pair_unpair]
          have hlt : π₂ m ≤ m := pi₂_le_self m
          have hmle : m < n + 1 := by
            have : m + 1 < n + 1 + 1 := hm ▸ hs
            exact (add_lt_add_iff_right 1).mp this
          have hrec := ih (π₂ m) (lt_of_le_of_lt hlt hmle)
          rw [hs', len_adjoin, ← hs', hm]
          exact add_le_add_left (hrec.trans hlt) 1)
      n
  exact hall s s (lt_add_one s)

private def queryScanZeroStepDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “k r. !queryScanIterDef.val 0 (1 + k) r”

/-- `queryWordHFS` on `encodeSyms w tail` (where `fstIdx tail = 0`) recovers `w` exactly. -/
theorem queryWordHFS_encodeSyms {w : V} (hw : Word w) {tail : V} (ht0 : fstIdx tail = 0) :
    queryWordHFS (fstIdx (encodeSyms w tail)) (sndIdx (encodeSyms w tail)) = w := by
  unfold queryWordHFS
  rcases zero_or_succ (lh w) with hl0 | ⟨m, hm⟩
  · have hw0 : w = 0 := by
      have := sliceWord_self hw.1
      rw [hl0, sliceWord_zero] at this
      exact this.symm
    subst hw0
    simp only [encodeSyms_zero, ht0]
    have hp00 : (⟪(0 : V), 0⟫ : V) = 0 := by simp [FFL.FirstOrder.Arithmetic.pair]
    have h1 : queryScanIter (0 ∷ sndIdx tail) 1 = 0 := by
      rw [show (1 : V) = 0 + 1 by simp, queryScanIter_succ, queryScanIter_zero]
      unfold queryScanStep
      have hnot : ¬(0 ∷ sndIdx tail ≠ 0 ∧ ((0 : V) = 1 ∨ (0 : V) = 2)) := by norm_num
      simp [hnot, hp00]
    have hloop : ∀ k : V, queryScanIter (0 ∷ sndIdx tail) (1 + k) = 0 := fun k =>
      sig1_ind_param queryScanZeroStepDef ![0 ∷ sndIdx tail]
        (fun k => queryScanIter (0 ∷ sndIdx tail) (1 + k) = 0)
        (fun k => by tm_evalb_simp [queryScanZeroStepDef, queryScanIter_defined.iff, eq_comm])
        (by simpa using h1)
        (fun k ih => by
          rw [← add_assoc, queryScanIter_succ, ih]
          unfold queryScanStep
          simp [pi₁_zero, pi₂_zero, hp00])
        k
    have hne : (0 : V) < 0 ∷ sndIdx tail := by
      rw [adjoin_def]; exact lt_of_le_of_lt (Arithmetic.zero_le _) (lt_add_one _)
    obtain ⟨u, hu⟩ := le_iff_exists_add.mp (pos_iff_one_le.mp hne)
    have hst : queryScanIter (0 ∷ sndIdx tail) (0 ∷ sndIdx tail) = 0 := by
      conv_lhs => arg 2; rw [hu]
      exact hloop u
    rw [hst, pi₁_zero]
  · have hne : encodeSyms w tail ≠ 0 := by
      unfold encodeSyms
      rw [hm, encodeSymsIter_succ, adjoin_def]
      exact ne_of_gt (lt_of_le_of_lt (Arithmetic.zero_le _) (lt_add_one _))
    have hrecons : fstIdx (encodeSyms w tail) ∷ sndIdx (encodeSyms w tail) = encodeSyms w tail := by
      obtain ⟨k, hk⟩ := (zero_or_succ _).resolve_left hne
      simp [fstIdx, sndIdx, adjoin_def, hk, pair_unpair]
    rw [hrecons]
    have hle : lh w ≤ encodeSyms w tail := by
      calc lh w ≤ lh w + len tail := le_self_add
        _ = len (encodeSyms w tail) := (encodeSyms_len w tail).symm
        _ ≤ encodeSyms w tail := len_le_self _
    exact queryScanIter_encodeSyms hw ht0 (encodeSyms w tail) hle

/-- `readWorkWord` on a halted work tape with head `2` and right tape `encodeSyms w (0 ∷ tail)`
recovers `w` exactly. -/
theorem readWorkWord_encodeSyms {q wl w tail qt : V} (hw : Word w) :
    readWorkWord (pack q (pack wl 2 (encodeSyms w (0 ∷ tail))) qt) = w := by
  unfold readWorkWord
  simp only [coefficient_pack, exponent_pack]
  exact queryWordHFS_encodeSyms hw (fstIdx_adjoin 0 tail)

end CoreTMLemmas

/-! ### Section 1B: Relocatable Two-Tape `OBlock` Combinators & Tape Primitives in `𝗜𝚺₁` -/

section OBlockInfra

/-- Relocatable `k`-exit two-tape `OracleTapeMachine` program block. -/
structure OBlock (k : Nat) where
  len : Nat
  rows : Nat → (Fin k → Nat) → OracleTapeMachine.Program
  rows_length : ∀ base exits, (rows base exits).length = len

/-- Entry state index of `B` installed at `base` with exits `exits`. -/
def oEntry {k : Nat} (B : OBlock k) (base : Nat) (exits : Fin k → Nat) : Nat :=
  if B.len = 0 then (if h : 0 < k then exits ⟨0, h⟩ else base) else base

/-- Single-exit array helper. -/
def oExits1 (e0 : Nat) : Fin 1 → Nat := fun _ => e0

/-- Two-exit array helper. -/
def oExits2 (e0 e1 : Nat) : Fin 2 → Nat := fun i => if i.1 = 0 then e0 else e1

/-- Three-exit array helper. -/
def oExits3 (e0 e1 e2 : Nat) : Fin 3 → Nat := fun i =>
  if i.1 = 0 then e0 else if i.1 = 1 then e1 else e2

/-- Installation predicate asserting `B` sits verbatim inside `p` starting at `base`. -/
def OInstalled {k : Nat} (B : OBlock k) (p : OracleTapeMachine.Program) (base : Nat)
    (exits : Fin k → Nat) : Prop :=
  (∀ i : Fin k, exits i < p.length) ∧ base + B.len ≤ p.length ∧
  ∀ j < B.len, GetElem?.getElem? p (base + j) = GetElem?.getElem? (B.rows base exits) j

private theorem OInstalled.entry_lt {k : Nat} {B : OBlock k} {p : OracleTapeMachine.Program}
    {base : Nat} {exits : Fin k → Nat} (h : OInstalled B p base exits)
    (hne : 0 < k ∨ 0 < B.len) : oEntry B base exits < p.length := by
  obtain ⟨he, hb, _⟩ := h; unfold oEntry; split
  · split
    · exact he _
    · rcases hne with _ | _ <;> omega
  · omega

/-- Constant 9-entry row applying instruction `ins` on all `(workHead, queryHead)` pairs. -/
def rowAll (ins : OracleTapeMachine.Instruction) : List OracleTapeMachine.Instruction :=
  List.replicate 9 ins

/-- 9-entry row branching only on `workHead ∈ {0, 1, 2}` (ignoring `queryHead`). -/
def rowW (i0 i1 i2 : OracleTapeMachine.Instruction) : List OracleTapeMachine.Instruction :=
  [i0, i0, i0, i1, i1, i1, i2, i2, i2]

/-- 9-entry row branching only on `queryHead ∈ {0, 1, 2}` (ignoring `workHead`). -/
def rowQ (i0 i1 i2 : OracleTapeMachine.Instruction) : List OracleTapeMachine.Instruction :=
  [i0, i1, i2, i0, i1, i2, i0, i1, i2]

/-- Empty 1-exit block (0 states). -/
def OBlock.nop : OBlock 1 := ⟨0, fun _ _ => [], fun _ _ => rfl⟩

@[simp] private theorem OBlock.nop_len : OBlock.nop.len = 0 := rfl
@[simp] private theorem oEntry_nop (base : Nat) (exits : Fin 1 → Nat) :
    oEntry OBlock.nop base exits = exits 0 := rfl

/-- Retarget exits of an `m`-exit block into a `k`-exit interface. -/
def OBlock.retarget {m k : Nat} (B : OBlock m) (f : Fin m → Fin k) : OBlock k :=
  ⟨B.len, fun base exits => B.rows base (fun i => exits (f i)), fun _ _ => B.rows_length _ _⟩

/-- Single-state unconditional opcode block (`op ∈ {1..10}`). -/
def OBlock.atom (op : Nat) : OBlock 1 :=
  ⟨1, fun _ exits => [rowAll (exits 0, exits 0, op)], fun _ _ => rfl⟩

/-- Every `OBlock.atom` occupies exactly `1` state. -/
@[simp] theorem OBlock.atom_len (op : Nat) : (OBlock.atom op).len = 1 := rfl

/-- Single-state oracle-query block (`op = 11`): exits on `0` (`false`) or `1` (`true`). -/
def OBlock.query : OBlock 2 :=
  ⟨1, fun _ exits => [rowAll (exits 0, exits 1, 11)], fun _ _ => rfl⟩

/-- Single-state 3-way work-head branch (`wH = 0/1/2` executes `op0/op1/op2` and exits `0/1/2`). -/
def OBlock.branchW (op0 op1 op2 : Nat) : OBlock 3 :=
  ⟨1, fun _ exits => [rowW (exits 0, exits 0, op0) (exits 1, exits 1, op1) (exits 2, exits 2, op2)],
    fun _ _ => rfl⟩

/-- Every `OBlock.branchW` occupies exactly `1` state. -/
@[simp] theorem OBlock.branchW_len (op0 op1 op2 : Nat) :
    (OBlock.branchW op0 op1 op2).len = 1 := rfl

/-- Single-state 3-way query-head branch (`qH = 0/1/2` executes `op0/op1/op2` and exits `0/1/2`). -/
def OBlock.branchQ (op0 op1 op2 : Nat) : OBlock 3 :=
  ⟨1, fun _ exits => [rowQ (exits 0, exits 0, op0) (exits 1, exits 1, op1) (exits 2, exits 2, op2)],
    fun _ _ => rfl⟩

/-- Single-state 2-way work-head blank check (`wH = 0` exits `0` with `op0`, else exits `1` with `op12`). -/
def OBlock.branchW0 (op0 op12 : Nat) : OBlock 2 :=
  ⟨1, fun _ exits => [rowW (exits 0, exits 0, op0) (exits 1, exits 1, op12) (exits 1, exits 1, op12)],
    fun _ _ => rfl⟩

/-- Single-state 2-way query-head blank check (`qH = 0` exits `0` with `op0`, else exits `1` with `op12`). -/
def OBlock.branchQ0 (op0 op12 : Nat) : OBlock 2 :=
  ⟨1, fun _ exits => [rowQ (exits 0, exits 0, op0) (exits 1, exits 1, op12) (exits 1, exits 1, op12)],
    fun _ _ => rfl⟩

/-- Sequential composition of a 1-exit block with a `k`-exit block. -/
def OBlock.seq {k : Nat} (B₁ : OBlock 1) (B₂ : OBlock k) : OBlock k :=
  ⟨B₁.len + B₂.len, fun base exits =>
    B₁.rows base (oExits1 (oEntry B₂ (base + B₁.len) exits)) ++ B₂.rows (base + B₁.len) exits,
    fun _ _ => by simp [B₁.rows_length, B₂.rows_length]⟩

/-- 2-way branch dispatch `B.seq2 C₀ C₁`. -/
def OBlock.seq2 {k : Nat} (B : OBlock 2) (C₀ C₁ : OBlock k) : OBlock k :=
  ⟨B.len + C₀.len + C₁.len, fun base exits =>
    B.rows base (oExits2 (oEntry C₀ (base + B.len) exits)
        (oEntry C₁ (base + B.len + C₀.len) exits)) ++
      C₀.rows (base + B.len) exits ++ C₁.rows (base + B.len + C₀.len) exits,
    fun _ _ => by simp [B.rows_length, C₀.rows_length, C₁.rows_length, Nat.add_assoc]⟩

/-- 3-way branch dispatch `B.seq3 C₀ C₁ C₂`. -/
def OBlock.seq3 {k : Nat} (B : OBlock 3) (C₀ C₁ C₂ : OBlock k) : OBlock k :=
  ⟨B.len + C₀.len + C₁.len + C₂.len, fun base exits =>
    B.rows base (oExits3 (oEntry C₀ (base + B.len) exits)
        (oEntry C₁ (base + B.len + C₀.len) exits)
        (oEntry C₂ (base + B.len + C₀.len + C₁.len) exits)) ++
      C₀.rows (base + B.len) exits ++
      C₁.rows (base + B.len + C₀.len) exits ++
      C₂.rows (base + B.len + C₀.len + C₁.len) exits,
    fun _ _ => by simp [B.rows_length, C₀.rows_length, C₁.rows_length, C₂.rows_length, Nat.add_assoc]⟩

/-- Loop a 2-exit block: `exit 0` breaks out to `exits 0`, `exit 1` jumps back to `base`. -/
def OBlock.loop (body : OBlock 2) : OBlock 1 :=
  ⟨body.len, fun base exits => body.rows base (oExits2 (exits 0) base),
    fun _ _ => body.rows_length _ _⟩

/-- Sequential composition of two 3-exit blocks (`exit 0` flows into `B₂`, `exits 1, 2` pass through). -/
def OBlock.seq3Pass (B₁ B₂ : OBlock 3) : OBlock 3 :=
  ⟨B₁.len + B₂.len, fun base exits =>
    B₁.rows base (oExits3 (oEntry B₂ (base + B₁.len) exits) (exits 1) (exits 2)) ++
      B₂.rows (base + B₁.len) exits,
    fun _ _ => by simp [B₁.rows_length, B₂.rows_length]⟩

/-- Lift a 1-exit block into a 3-exit block (continuing on `exit 0`). -/
def OBlock.lift13 (B : OBlock 1) : OBlock 3 :=
  B.retarget (fun _ => ⟨0, by decide⟩)

/-- Repeat a 1-exit block `n` times in sequence. -/
def oRepSeq : Nat → OBlock 1 → OBlock 1
  | 0, _ => OBlock.nop
  | n + 1, B => B.seq (oRepSeq n B)

/-- 3-exit loop: `head` branches `0 → exit 0`, `1 → body₁ → loop`, `2 → body₂ → loop`,
with `body₁`/`body₂` exits `1, 2` (haltAccept/haltReject) passing straight through. -/
def OBlock.loop3 (head : OBlock 3) (body₁ body₂ : OBlock 3) : OBlock 3 :=
  ⟨head.len + body₁.len + body₂.len, fun base exits =>
    head.rows base (oExits3 (exits 0)
        (oEntry body₁ (base + head.len) (oExits3 base (exits 1) (exits 2)))
        (oEntry body₂ (base + head.len + body₁.len) (oExits3 base (exits 1) (exits 2)))) ++
      body₁.rows (base + head.len) (oExits3 base (exits 1) (exits 2)) ++
      body₂.rows (base + head.len + body₁.len) (oExits3 base (exits 1) (exits 2)),
    fun _ _ => by simp [head.rows_length, body₁.rows_length, body₂.rows_length, Nat.add_assoc]⟩

/-- Retargeting preserves block installation with composed exits. -/
theorem OInstalled.retarget {m k : Nat} {B : OBlock m} {f : Fin m → Fin k}
    {p : OracleTapeMachine.Program} {base : Nat} {exits : Fin k → Nat}
    (h : OInstalled (B.retarget f) p base exits) :
    OInstalled B p base (fun i => exits (f i)) :=
  ⟨fun i => h.1 (f i), h.2.1, h.2.2⟩

/-- Installation of `B₁.seq B₂` implies installation of `B₂` at `base + B₁.len`. -/
theorem OInstalled.seq_right {k : Nat} {B₁ : OBlock 1} {B₂ : OBlock k}
    {p : OracleTapeMachine.Program} {base : Nat} {exits : Fin k → Nat}
    (h : OInstalled (B₁.seq B₂) p base exits) :
    OInstalled B₂ p (base + B₁.len) exits :=
  ⟨h.1, by have := h.2.1; simp [OBlock.seq] at this; omega, fun j hj => by
    have hr := h.2.2 (B₁.len + j) (by simp [OBlock.seq]; omega)
    rw [← Nat.add_assoc] at hr; rw [hr]; dsimp only [OBlock.seq]
    rw [List.getElem?_append_right (by rw [B₁.rows_length]; omega)]
    simp [B₁.rows_length]⟩

/-- Installation of `B₁.seq B₂` implies installation of `B₁` exiting to `B₂`'s entry. -/
theorem OInstalled.seq_left {k : Nat} {B₁ : OBlock 1} {B₂ : OBlock k}
    {p : OracleTapeMachine.Program} {base : Nat} {exits : Fin k → Nat}
    (h : OInstalled (B₁.seq B₂) p base exits) (hne : 0 < k ∨ 0 < B₂.len) :
    OInstalled B₁ p base (oExits1 (oEntry B₂ (base + B₁.len) exits)) :=
  ⟨fun _ => h.seq_right.entry_lt hne, by have := h.2.1; simp [OBlock.seq] at this; omega, fun j hj => by
    rw [h.2.2 j (by simp [OBlock.seq]; omega)]; dsimp only [OBlock.seq]
    exact List.getElem?_append_left (by rw [B₁.rows_length]; exact hj)⟩

/-- Decompose `OInstalled (B.seq2 C₀ C₁)` into installations of `B`, `C₀`, and `C₁`. -/
theorem OInstalled.seq2_parts {k : Nat} {B : OBlock 2} {C₀ C₁ : OBlock k}
    {p : OracleTapeMachine.Program} {base : Nat} {exits : Fin k → Nat}
    (h : OInstalled (B.seq2 C₀ C₁) p base exits)
    (h0 : 0 < k ∨ 0 < C₀.len) (h1 : 0 < k ∨ 0 < C₁.len) :
    OInstalled B p base (oExits2 (oEntry C₀ (base + B.len) exits)
      (oEntry C₁ (base + B.len + C₀.len) exits)) ∧
    OInstalled C₀ p (base + B.len) exits ∧ OInstalled C₁ p (base + B.len + C₀.len) exits := by
  obtain ⟨he, hb, hg⟩ := h; simp only [OBlock.seq2] at hb hg
  have hc0 : OInstalled C₀ p (base + B.len) exits := ⟨he, by omega, fun j hj => by
    have hr := hg (B.len + j) (by omega); rw [← Nat.add_assoc] at hr
    rw [hr, List.append_assoc, List.getElem?_append_right (by rw [B.rows_length]; omega),
      List.getElem?_append_left (by rw [B.rows_length, C₀.rows_length]; omega)]
    simp [B.rows_length]⟩
  have hc1 : OInstalled C₁ p (base + B.len + C₀.len) exits := ⟨he, by omega, fun j hj => by
    have hr := hg (B.len + C₀.len + j) (by omega)
    rw [show base + (B.len + C₀.len + j) = base + B.len + C₀.len + j by omega] at hr
    rw [hr, List.getElem?_append_right (by simp [B.rows_length, C₀.rows_length])]
    simp [B.rows_length, C₀.rows_length]⟩
  refine ⟨⟨fun | ⟨0, _⟩ => hc0.entry_lt h0 | ⟨_ + 1, _⟩ => hc1.entry_lt h1, by omega, fun j hj => ?_⟩,
    hc0, hc1⟩
  rw [hg j (by omega), List.append_assoc, List.getElem?_append_left (by rw [B.rows_length]; exact hj)]

/-- Decompose `OInstalled (B.seq3 C₀ C₁ C₂)` into installations of `B`, `C₀`, `C₁`, and `C₂`. -/
theorem OInstalled.seq3_parts {k : Nat} {B : OBlock 3} {C₀ C₁ C₂ : OBlock k}
    {p : OracleTapeMachine.Program} {base : Nat} {exits : Fin k → Nat}
    (h : OInstalled (B.seq3 C₀ C₁ C₂) p base exits)
    (h0 : 0 < k ∨ 0 < C₀.len) (h1 : 0 < k ∨ 0 < C₁.len) (h2 : 0 < k ∨ 0 < C₂.len) :
    OInstalled B p base (oExits3 (oEntry C₀ (base + B.len) exits)
      (oEntry C₁ (base + B.len + C₀.len) exits)
      (oEntry C₂ (base + B.len + C₀.len + C₁.len) exits)) ∧
    OInstalled C₀ p (base + B.len) exits ∧
    OInstalled C₁ p (base + B.len + C₀.len) exits ∧
    OInstalled C₂ p (base + B.len + C₀.len + C₁.len) exits := by
  obtain ⟨he, hb, hg⟩ := h; simp only [OBlock.seq3] at hb hg
  have hc0 : OInstalled C₀ p (base + B.len) exits := ⟨he, by omega, fun j hj => by
    have hr := hg (B.len + j) (by omega); rw [← Nat.add_assoc] at hr
    rw [hr, List.append_assoc, List.append_assoc,
      List.getElem?_append_right (by rw [B.rows_length]; omega),
      List.getElem?_append_left (by simp [B.rows_length, C₀.rows_length]; omega)]
    simp [B.rows_length]⟩
  have hc1 : OInstalled C₁ p (base + B.len + C₀.len) exits := ⟨he, by omega, fun j hj => by
    have hr := hg (B.len + C₀.len + j) (by omega)
    rw [show base + (B.len + C₀.len + j) = base + B.len + C₀.len + j by omega] at hr
    rw [hr, List.getElem?_append_left (by simp [B.rows_length, C₀.rows_length, C₁.rows_length]; omega),
      List.getElem?_append_right (by simp [B.rows_length, C₀.rows_length])]
    simp [B.rows_length, C₀.rows_length]⟩
  have hc2 : OInstalled C₂ p (base + B.len + C₀.len + C₁.len) exits := ⟨he, by omega, fun j hj => by
    have hr := hg (B.len + C₀.len + C₁.len + j) (by omega)
    rw [show base + (B.len + C₀.len + C₁.len + j) = base + B.len + C₀.len + C₁.len + j by omega] at hr
    rw [hr, List.getElem?_append_right (by simp [B.rows_length, C₀.rows_length, C₁.rows_length]; omega)]
    have hidx : B.len + C₀.len + C₁.len + j -
        (B.rows base (oExits3 (oEntry C₀ (base + B.len) exits)
          (oEntry C₁ (base + B.len + C₀.len) exits)
          (oEntry C₂ (base + B.len + C₀.len + C₁.len) exits)) ++
          C₀.rows (base + B.len) exits ++
          C₁.rows (base + B.len + C₀.len) exits).length = j := by
      simp only [List.length_append, B.rows_length, C₀.rows_length, C₁.rows_length]; omega
    rw [hidx]⟩
  refine ⟨⟨fun i => match i with
      | ⟨0, _⟩ => hc0.entry_lt h0
      | ⟨1, _⟩ => hc1.entry_lt h1
      | ⟨_ + 2, _⟩ => hc2.entry_lt h2,
    by omega, fun j hj => ?_⟩, hc0, hc1, hc2⟩
  rw [hg j (by omega), List.append_assoc, List.append_assoc,
    List.getElem?_append_left (by rw [B.rows_length]; exact hj)]

private theorem OInstalled.loop_body {body : OBlock 2} {p : OracleTapeMachine.Program}
    {base : Nat} {exits : Fin 1 → Nat} (hpos : 0 < body.len)
    (h : OInstalled (OBlock.loop body) p base exits) :
    OInstalled body p base (oExits2 (exits 0) base) :=
  ⟨fun i => match i with
    | ⟨0, _⟩ => h.1 0
    | ⟨_ + 1, _⟩ => by
        have := h.2.1; simp [OBlock.loop, oExits2] at this ⊢; omega,
   h.2.1, h.2.2⟩

/-- Decompose `OInstalled (B₁.seq3Pass B₂)` into installations of `B₁` and `B₂`. -/
theorem OInstalled.seq3Pass_parts {B₁ B₂ : OBlock 3} {p : OracleTapeMachine.Program}
    {base : Nat} {exits : Fin 3 → Nat} (h : OInstalled (B₁.seq3Pass B₂) p base exits) :
    OInstalled B₁ p base (oExits3 (oEntry B₂ (base + B₁.len) exits) (exits 1) (exits 2)) ∧
    OInstalled B₂ p (base + B₁.len) exits := by
  obtain ⟨he, hb, hg⟩ := h; simp only [OBlock.seq3Pass] at hb hg
  have hb2 : OInstalled B₂ p (base + B₁.len) exits := ⟨he, by omega, fun j hj => by
    have hr := hg (B₁.len + j) (by omega); rw [← Nat.add_assoc] at hr
    rw [hr, List.getElem?_append_right (by rw [B₁.rows_length]; omega)]
    simp [B₁.rows_length]⟩
  refine ⟨⟨fun i => match i with
      | ⟨0, _⟩ => hb2.entry_lt (Or.inl (by decide))
      | ⟨1, _⟩ => he 1
      | ⟨_ + 2, _⟩ => he 2,
    by omega, fun j hj => ?_⟩, hb2⟩
  rw [hg j (by omega), List.getElem?_append_left (by rw [B₁.rows_length]; exact hj)]

/-- Decompose `OInstalled (OBlock.loop3 head body₁ body₂)` into installations of `head`, `body₁`, and `body₂`. -/
theorem OInstalled.loop3_parts {head body₁ body₂ : OBlock 3}
    {p : OracleTapeMachine.Program} {base : Nat} {exits : Fin 3 → Nat}
    (hpos : 0 < head.len) (h : OInstalled (OBlock.loop3 head body₁ body₂) p base exits) :
    OInstalled head p base (oExits3 (exits 0)
      (oEntry body₁ (base + head.len) (oExits3 base (exits 1) (exits 2)))
      (oEntry body₂ (base + head.len + body₁.len) (oExits3 base (exits 1) (exits 2)))) ∧
    OInstalled body₁ p (base + head.len) (oExits3 base (exits 1) (exits 2)) ∧
    OInstalled body₂ p (base + head.len + body₁.len) (oExits3 base (exits 1) (exits 2)) := by
  obtain ⟨he, hb, hg⟩ := h; simp only [OBlock.loop3] at hb hg
  have hbase_lt : base < p.length := by omega
  have hex3 : ∀ i : Fin 3, oExits3 base (exits 1) (exits 2) i < p.length := fun i => match i with
    | ⟨0, _⟩ => hbase_lt | ⟨1, _⟩ => he 1 | ⟨_ + 2, _⟩ => he 2
  have hb1 : OInstalled body₁ p (base + head.len) (oExits3 base (exits 1) (exits 2)) :=
    ⟨hex3, by omega, fun j hj => by
      have hr := hg (head.len + j) (by omega); rw [← Nat.add_assoc] at hr
      rw [hr, List.append_assoc, List.getElem?_append_right (by rw [head.rows_length]; omega),
        List.getElem?_append_left (by rw [head.rows_length, body₁.rows_length]; omega)]
      simp [head.rows_length]⟩
  have hb2 : OInstalled body₂ p (base + head.len + body₁.len) (oExits3 base (exits 1) (exits 2)) :=
    ⟨hex3, by omega, fun j hj => by
      have hr := hg (head.len + body₁.len + j) (by omega)
      rw [show base + (head.len + body₁.len + j) = base + head.len + body₁.len + j by omega] at hr
      rw [hr, List.getElem?_append_right (by simp [head.rows_length, body₁.rows_length])]
      simp [head.rows_length, body₁.rows_length]⟩
  refine ⟨⟨fun i => match i with
      | ⟨0, _⟩ => he 0
      | ⟨1, _⟩ => hb1.entry_lt (Or.inl (by decide))
      | ⟨_ + 2, _⟩ => hb2.entry_lt (Or.inl (by decide)),
    by omega, fun j hj => ?_⟩, hb1, hb2⟩
  rw [hg j (by omega), List.append_assoc, List.getElem?_append_left (by rw [head.rows_length]; exact hj)]

section OBlockEvalV
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Effect of ordinary work-tape opcode `1` (move work head left). -/
theorem tm_ord_op1 (q' q wl wh wr qt : V) :
    ordinaryOracle q' 1 (pack q (pack wl wh wr) qt) =
      pack q' (pack (sndIdx wl) (fstIdx wl) (wh ∷ wr)) qt := by
  simp [ordinaryOracle, PNP.ArithmeticExecution.action, PNP.ArithmeticExecution.state,
    PNP.ArithmeticExecution.leftTape, PNP.ArithmeticExecution.head,
    PNP.ArithmeticExecution.rightTape, coefficient, exponent, pack]

/-- Effect of ordinary work-tape opcode `2` (move work head right). -/
theorem tm_ord_op2 (q' q wl wh wr qt : V) :
    ordinaryOracle q' 2 (pack q (pack wl wh wr) qt) =
      pack q' (pack (wh ∷ wl) (fstIdx wr) (sndIdx wr)) qt := by
  have h : ¬((2 : V) = 1) := by norm_num
  simp [ordinaryOracle, PNP.ArithmeticExecution.action, PNP.ArithmeticExecution.state,
    PNP.ArithmeticExecution.leftTape, PNP.ArithmeticExecution.head,
    PNP.ArithmeticExecution.rightTape, coefficient, exponent, pack, h]

/-- Effect of ordinary work-tape opcode `3` (write blank `0` on work head). -/
theorem tm_ord_op3 (q' q wl wh wr qt : V) :
    ordinaryOracle q' 3 (pack q (pack wl wh wr) qt) = pack q' (pack wl 0 wr) qt := by
  have h1 : ¬((3 : V) = 1) := by norm_num
  have h2 : ¬((3 : V) = 2) := by norm_num
  simp [ordinaryOracle, PNP.ArithmeticExecution.action, PNP.ArithmeticExecution.state,
    PNP.ArithmeticExecution.leftTape, PNP.ArithmeticExecution.head,
    PNP.ArithmeticExecution.rightTape, coefficient, exponent, pack, h1, h2]

/-- Effect of ordinary work-tape opcode `4` (write `1` on work head). -/
theorem tm_ord_op4 (q' q wl wh wr qt : V) :
    ordinaryOracle q' 4 (pack q (pack wl wh wr) qt) = pack q' (pack wl 1 wr) qt := by
  have h1 : ¬((4 : V) = 1) := by norm_num
  have h2 : ¬((4 : V) = 2) := by norm_num
  have h3 : ¬((4 : V) = 3) := by norm_num
  simp [ordinaryOracle, PNP.ArithmeticExecution.action, PNP.ArithmeticExecution.state,
    PNP.ArithmeticExecution.leftTape, PNP.ArithmeticExecution.head,
    PNP.ArithmeticExecution.rightTape, coefficient, exponent, pack, h1, h2, h3]

/-- Effect of ordinary work-tape opcode `5` (write `2` on work head). -/
theorem tm_ord_op5 (q' q wl wh wr qt : V) :
    ordinaryOracle q' 5 (pack q (pack wl wh wr) qt) = pack q' (pack wl 2 wr) qt := by
  have h1 : ¬((5 : V) = 1) := by norm_num
  have h2 : ¬((5 : V) = 2) := by norm_num
  have h3 : ¬((5 : V) = 3) := by norm_num
  have h4 : ¬((5 : V) = 4) := by norm_num
  simp [ordinaryOracle, PNP.ArithmeticExecution.action, PNP.ArithmeticExecution.state,
    PNP.ArithmeticExecution.leftTape, PNP.ArithmeticExecution.head,
    PNP.ArithmeticExecution.rightTape, coefficient, exponent, pack, h1, h2, h3, h4]

private theorem tm_ord_op6 (q' q w ql qh qr : V) :
    ordinaryOracle q' 6 (pack q w (pack ql qh qr)) =
      pack q' w (pack (sndIdx ql) (fstIdx ql) (qh ∷ qr)) := by
  have hw : ¬((6 : V) = 1 ∨ (6 : V) = 2 ∨ (6 : V) = 3 ∨ (6 : V) = 4 ∨ (6 : V) = 5) := by norm_num
  have hs : (6 : V) - 5 = 1 := tm_sub_of_add (by norm_num)
  simp [ordinaryOracle, hw, hs, PNP.ArithmeticExecution.action, PNP.ArithmeticExecution.state,
    PNP.ArithmeticExecution.leftTape, PNP.ArithmeticExecution.head,
    PNP.ArithmeticExecution.rightTape, coefficient, exponent, pack]

private theorem tm_ord_op7 (q' q w ql qh qr : V) :
    ordinaryOracle q' 7 (pack q w (pack ql qh qr)) =
      pack q' w (pack (qh ∷ ql) (fstIdx qr) (sndIdx qr)) := by
  have hw : ¬((7 : V) = 1 ∨ (7 : V) = 2 ∨ (7 : V) = 3 ∨ (7 : V) = 4 ∨ (7 : V) = 5) := by norm_num
  have hs : (7 : V) - 5 = 2 := tm_sub_of_add (by norm_num)
  have h2 : ¬((2 : V) = 1) := by norm_num
  simp [ordinaryOracle, hw, hs, PNP.ArithmeticExecution.action, PNP.ArithmeticExecution.state,
    PNP.ArithmeticExecution.leftTape, PNP.ArithmeticExecution.head,
    PNP.ArithmeticExecution.rightTape, coefficient, exponent, pack, h2]

private theorem tm_ord_op8 (q' q w ql qh qr : V) :
    ordinaryOracle q' 8 (pack q w (pack ql qh qr)) = pack q' w (pack ql 0 qr) := by
  have hw : ¬((8 : V) = 1 ∨ (8 : V) = 2 ∨ (8 : V) = 3 ∨ (8 : V) = 4 ∨ (8 : V) = 5) := by norm_num
  have hs : (8 : V) - 5 = 3 := tm_sub_of_add (by norm_num)
  have h1 : ¬((3 : V) = 1) := by norm_num
  have h2 : ¬((3 : V) = 2) := by norm_num
  simp [ordinaryOracle, hw, hs, PNP.ArithmeticExecution.action, PNP.ArithmeticExecution.state,
    PNP.ArithmeticExecution.leftTape, PNP.ArithmeticExecution.head,
    PNP.ArithmeticExecution.rightTape, coefficient, exponent, pack, h1, h2]

private theorem tm_ord_op9 (q' q w ql qh qr : V) :
    ordinaryOracle q' 9 (pack q w (pack ql qh qr)) = pack q' w (pack ql 1 qr) := by
  have hw : ¬((9 : V) = 1 ∨ (9 : V) = 2 ∨ (9 : V) = 3 ∨ (9 : V) = 4 ∨ (9 : V) = 5) := by norm_num
  have hs : (9 : V) - 5 = 4 := tm_sub_of_add (by norm_num)
  have h1 : ¬((4 : V) = 1) := by norm_num
  have h2 : ¬((4 : V) = 2) := by norm_num
  have h3 : ¬((4 : V) = 3) := by norm_num
  simp [ordinaryOracle, hw, hs, PNP.ArithmeticExecution.action, PNP.ArithmeticExecution.state,
    PNP.ArithmeticExecution.leftTape, PNP.ArithmeticExecution.head,
    PNP.ArithmeticExecution.rightTape, coefficient, exponent, pack, h1, h2, h3]

private theorem tm_ord_op10 (q' q w ql qh qr : V) :
    ordinaryOracle q' 10 (pack q w (pack ql qh qr)) = pack q' w (pack ql 2 qr) := by
  have hw : ¬((10 : V) = 1 ∨ (10 : V) = 2 ∨ (10 : V) = 3 ∨ (10 : V) = 4 ∨ (10 : V) = 5) := by norm_num
  have hs : (10 : V) - 5 = 5 := tm_sub_of_add (by norm_num)
  have h1 : ¬((5 : V) = 1) := by norm_num
  have h2 : ¬((5 : V) = 2) := by norm_num
  have h3 : ¬((5 : V) = 3) := by norm_num
  have h4 : ¬((5 : V) = 4) := by norm_num
  simp [ordinaryOracle, hw, hs, PNP.ArithmeticExecution.action, PNP.ArithmeticExecution.state,
    PNP.ArithmeticExecution.leftTape, PNP.ArithmeticExecution.head,
    PNP.ArithmeticExecution.rightTape, coefficient, exponent, pack, h1, h2, h3, h4]

private theorem lt_three_cases {a : V} (h : a < 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  rcases zero_or_succ a with rfl | ⟨b, rfl⟩
  · exact Or.inl rfl
  · rcases zero_or_succ b with rfl | ⟨c, rfl⟩
    · exact Or.inr (Or.inl (zero_add 1))
    · rcases zero_or_succ c with rfl | ⟨d, rfl⟩
      · exact Or.inr (Or.inr (by rw [zero_add, one_add_one_eq_two]))
      · have h3 : (3 : V) ≤ d + 1 + 1 + 1 := by
          rw [show (3 : V) = 0 + 1 + 1 + 1 by norm_num]
          exact add_le_add_left (add_le_add_left (add_le_add_left (Arithmetic.zero_le d) 1) 1) 1
        exact absurd h (not_lt_of_ge h3)

private theorem lt_three_nat {a : V} (h : a < 3) : ∃ i : Nat, i < 3 ∧ a = (i : V) := by
  rcases lt_three_cases h with rfl | rfl | rfl
  · exact ⟨0, by decide, by simp⟩
  · exact ⟨1, by decide, by simp⟩
  · exact ⟨2, by decide, by simp⟩

private theorem lookupOracle_row_cast {p : OracleTapeMachine.Program} {q : Nat}
    {row : List OracleTapeMachine.Instruction} (hq : q < p.length) (hrow : p[q]? = some row)
    {wH qH : V} (hw : wH < 3) (hqH : qH < 3) (hrow9 : row.length = 9) :
    ∀ wi qi : Nat, wH = (wi : V) → qH = (qi : V) → (hwi : wi < 3) → (hqi : qi < 3) →
      lookupOracle ((Encodable.encode p : Nat) : V) (q : V) wH qH =
        ((Encodable.encode (row[3 * wi + qi]'(by omega)) : Nat) : V) + 1 := by
  tm_fast_is1 V
  intro wi qi rfl rfl hwi hqi
  have hqV : (q : V) < len ((Encodable.encode p : Nat) : V) := by
    rw [len_encode_list_cast]; exact Nat.cast_lt.mpr hq
  have hpq : p[q] = row := by simpa [List.getElem?_eq_getElem hq] using hrow
  have hnthQ : nth ((Encodable.encode p : Nat) : V) (q : V) = ((Encodable.encode row : Nat) : V) := by
    rw [nth_encode_list_cast p q hq, hpq]
  have hidx_nat : 3 * wi + qi < row.length := by omega
  have hidx_eq : (3 : V) * (wi : V) + (qi : V) = ((3 * wi + qi : Nat) : V) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  have hidxV : (3 : V) * (wi : V) + (qi : V) < len ((Encodable.encode row : Nat) : V) := by
    rw [hidx_eq, len_encode_list_cast]; exact Nat.cast_lt.mpr hidx_nat
  unfold lookupOracle
  rw [hnthQ]
  have hcond : (q : V) < len ((Encodable.encode p : Nat) : V) ∧ (wi : V) < 3 ∧ (qi : V) < 3 ∧
      (3 : V) * (wi : V) + (qi : V) < len ((Encodable.encode row : Nat) : V) :=
    ⟨hqV, hw, hqH, hidxV⟩
  rw [ite_eq_left_iff.mpr (fun hn => absurd hcond hn), hidx_eq, nth_encode_list_cast row _ hidx_nat]

private theorem lookup_rowAll_cast {p : OracleTapeMachine.Program} {q qF qT op : Nat}
    (hq : q < p.length) (hrow : p[q]? = some (rowAll (qF, qT, op)))
    {wH qH : V} (hw : wH < 3) (hqH : qH < 3) :
    lookupOracle ((Encodable.encode p : Nat) : V) (q : V) wH qH =
      pack (qF : V) (qT : V) (op : V) + 1 := by
  obtain ⟨wi, hwi, hweq⟩ := lt_three_nat hw
  obtain ⟨qi, hqi, hqeq⟩ := lt_three_nat hqH
  have h := lookupOracle_row_cast (V := V) hq hrow hw hqH (by simp [rowAll]) wi qi hweq hqeq hwi hqi
  have hent : GetElem.getElem (rowAll (qF, qT, op)) (3 * wi + qi) (by simp [rowAll]; omega) =
      (qF, qT, op) := by
    simp only [rowAll, List.getElem_replicate]
  rw [hent, pack_natCast] at h
  exact h

/-- Single-step evaluation of a constant ordinary `rowAll` state in `𝗜𝚺₁`. -/
theorem step_rowAll {OVal : V → V → V} {p : OracleTapeMachine.Program} {q q' op : Nat}
    (hq : q < p.length) (hq' : q' < p.length) (hop : 1 ≤ op ∧ op ≤ 10)
    (hrow : p[q]? = some (rowAll (q', q', op)))
    (param w qt tr : V) (hw : coefficient w < 3) (hqH : coefficient qt < 3) :
    stepOracleVal OVal param ((Encodable.encode p : Nat) : V) ⟪pack (q : V) w qt, tr⟫ =
      ⟪ordinaryOracle (q' : V) (op : V) (pack (q : V) w qt), tr⟫ := by
  tm_fast_is1 V
  have hl := lookup_rowAll_cast (V := V) hq hrow hw hqH
  have hq'V : (q' : V) < len ((Encodable.encode p : Nat) : V) := by
    rw [len_encode_list_cast]; exact Nat.cast_lt.mpr hq'
  have hop0 : (op : V) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hop11 : (op : V) ≠ 11 := by
    rw [← Nat.cast_ofNat (n := 11)]; exact Nat.cast_injective.ne (show op ≠ 11 by omega)
  have hm : oracleBranchMode ((Encodable.encode p : Nat) : V) (pack (q : V) w qt) = 1 := by
    simp [oracleBranchMode, hl, hq'V, hop0, hop11]
  have hm2 : oracleBranchMode ((Encodable.encode p : Nat) : V) (pack (q : V) w qt) ≠ 2 := by
    rw [hm]; norm_num
  simp [stepOracleVal, stepCfgByAnswer, hl, hm, hm2]

private theorem rowW_get (i0 i1 i2 : OracleTapeMachine.Instruction) (wi qi : Nat)
    (hwi : wi < 3) (hqi : qi < 3) :
    GetElem.getElem (rowW i0 i1 i2) (3 * wi + qi) (by simp [rowW]; omega) =
      if wi = 0 then i0 else if wi = 1 then i1 else i2 := by
  rcases wi with _ | _ | _ | _ <;> rcases qi with _ | _ | _ | _ <;>
    first | rfl | omega

private theorem rowQ_get (i0 i1 i2 : OracleTapeMachine.Instruction) (wi qi : Nat)
    (hwi : wi < 3) (hqi : qi < 3) :
    GetElem.getElem (rowQ i0 i1 i2) (3 * wi + qi) (by simp [rowQ]; omega) =
      if qi = 0 then i0 else if qi = 1 then i1 else i2 := by
  rcases wi with _ | _ | _ | _ <;> rcases qi with _ | _ | _ | _ <;>
    first | rfl | omega

private theorem step_rowW {OVal : V → V → V} {p : OracleTapeMachine.Program}
    {q q0 q1 q2 op0 op1 op2 : Nat}
    (hq : q < p.length) (hq0 : q0 < p.length) (hq1 : q1 < p.length) (hq2 : q2 < p.length)
    (ho0 : 1 ≤ op0 ∧ op0 ≤ 10) (ho1 : 1 ≤ op1 ∧ op1 ≤ 10) (ho2 : 1 ≤ op2 ∧ op2 ≤ 10)
    (hrow : p[q]? = some (rowW (q0, q0, op0) (q1, q1, op1) (q2, q2, op2)))
    (param w qt tr : V) (hw : coefficient w < 3) (hqH : coefficient qt < 3) :
    (coefficient w = 0 → stepOracleVal OVal param ((Encodable.encode p : Nat) : V)
      ⟪pack (q : V) w qt, tr⟫ = ⟪ordinaryOracle (q0 : V) (op0 : V) (pack (q : V) w qt), tr⟫) ∧
    (coefficient w = 1 → stepOracleVal OVal param ((Encodable.encode p : Nat) : V)
      ⟪pack (q : V) w qt, tr⟫ = ⟪ordinaryOracle (q1 : V) (op1 : V) (pack (q : V) w qt), tr⟫) ∧
    (coefficient w = 2 → stepOracleVal OVal param ((Encodable.encode p : Nat) : V)
      ⟪pack (q : V) w qt, tr⟫ = ⟪ordinaryOracle (q2 : V) (op2 : V) (pack (q : V) w qt), tr⟫) := by
  tm_fast_is1 V
  have go : ∀ (wi q' op' : Nat), wi < 3 → q' < p.length → 1 ≤ op' ∧ op' ≤ 10 →
      (if wi = 0 then (q0, q0, op0) else if wi = 1 then (q1, q1, op1) else (q2, q2, op2)) =
        (q', q', op') →
      coefficient w = (wi : V) →
      stepOracleVal OVal param ((Encodable.encode p : Nat) : V) ⟪pack (q : V) w qt, tr⟫ =
        ⟪ordinaryOracle (q' : V) (op' : V) (pack (q : V) w qt), tr⟫ := by
    intro wi q' op' hwi hq' hop' hent hwEq
    obtain ⟨qi, hqi, hqeq⟩ := lt_three_nat hqH
    have hl : lookupOracle ((Encodable.encode p : Nat) : V) (q : V) (coefficient w) (coefficient qt) =
        pack (q' : V) (q' : V) (op' : V) + 1 := by
      have h := lookupOracle_row_cast (V := V) hq hrow hw hqH (by simp [rowW]) wi qi hwEq hqeq hwi hqi
      rw [rowW_get _ _ _ wi qi hwi hqi, hent, pack_natCast] at h; exact h
    have hq'V : (q' : V) < len ((Encodable.encode p : Nat) : V) := by
      rw [len_encode_list_cast]; exact Nat.cast_lt.mpr hq'
    have hop0 : (op' : V) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hop11 : (op' : V) ≠ 11 := by
      rw [← Nat.cast_ofNat (n := 11)]; exact Nat.cast_injective.ne (show op' ≠ 11 by omega)
    have hm : oracleBranchMode ((Encodable.encode p : Nat) : V) (pack (q : V) w qt) = 1 := by
      simp [oracleBranchMode, hl, hq'V, hop0, hop11]
    have hm2 : oracleBranchMode ((Encodable.encode p : Nat) : V) (pack (q : V) w qt) ≠ 2 := by
      rw [hm]; norm_num
    simp [stepOracleVal, stepCfgByAnswer, hl, hm, hm2]
  exact ⟨fun h => go 0 q0 op0 (by decide) hq0 ho0 rfl (by simpa using h),
    fun h => go 1 q1 op1 (by decide) hq1 ho1 rfl (by simpa using h),
    fun h => go 2 q2 op2 (by decide) hq2 ho2 rfl (by simpa using h)⟩

private theorem step_rowQ {OVal : V → V → V} {p : OracleTapeMachine.Program}
    {q q0 q1 q2 op0 op1 op2 : Nat}
    (hq : q < p.length) (hq0 : q0 < p.length) (hq1 : q1 < p.length) (hq2 : q2 < p.length)
    (ho0 : 1 ≤ op0 ∧ op0 ≤ 10) (ho1 : 1 ≤ op1 ∧ op1 ≤ 10) (ho2 : 1 ≤ op2 ∧ op2 ≤ 10)
    (hrow : p[q]? = some (rowQ (q0, q0, op0) (q1, q1, op1) (q2, q2, op2)))
    (param w qt tr : V) (hw : coefficient w < 3) (hqH : coefficient qt < 3) :
    (coefficient qt = 0 → stepOracleVal OVal param ((Encodable.encode p : Nat) : V)
      ⟪pack (q : V) w qt, tr⟫ = ⟪ordinaryOracle (q0 : V) (op0 : V) (pack (q : V) w qt), tr⟫) ∧
    (coefficient qt = 1 → stepOracleVal OVal param ((Encodable.encode p : Nat) : V)
      ⟪pack (q : V) w qt, tr⟫ = ⟪ordinaryOracle (q1 : V) (op1 : V) (pack (q : V) w qt), tr⟫) ∧
    (coefficient qt = 2 → stepOracleVal OVal param ((Encodable.encode p : Nat) : V)
      ⟪pack (q : V) w qt, tr⟫ = ⟪ordinaryOracle (q2 : V) (op2 : V) (pack (q : V) w qt), tr⟫) := by
  tm_fast_is1 V
  have go : ∀ (qi q' op' : Nat), qi < 3 → q' < p.length → 1 ≤ op' ∧ op' ≤ 10 →
      (if qi = 0 then (q0, q0, op0) else if qi = 1 then (q1, q1, op1) else (q2, q2, op2)) =
        (q', q', op') →
      coefficient qt = (qi : V) →
      stepOracleVal OVal param ((Encodable.encode p : Nat) : V) ⟪pack (q : V) w qt, tr⟫ =
        ⟪ordinaryOracle (q' : V) (op' : V) (pack (q : V) w qt), tr⟫ := by
    intro qi q' op' hqi hq' hop' hent hqEq
    obtain ⟨wi, hwi, hweq⟩ := lt_three_nat hw
    have hl : lookupOracle ((Encodable.encode p : Nat) : V) (q : V) (coefficient w) (coefficient qt) =
        pack (q' : V) (q' : V) (op' : V) + 1 := by
      have h := lookupOracle_row_cast (V := V) hq hrow hw hqH (by simp [rowQ]) wi qi hweq hqEq hwi hqi
      rw [rowQ_get _ _ _ wi qi hwi hqi, hent, pack_natCast] at h; exact h
    have hq'V : (q' : V) < len ((Encodable.encode p : Nat) : V) := by
      rw [len_encode_list_cast]; exact Nat.cast_lt.mpr hq'
    have hop0 : (op' : V) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hop11 : (op' : V) ≠ 11 := by
      rw [← Nat.cast_ofNat (n := 11)]; exact Nat.cast_injective.ne (show op' ≠ 11 by omega)
    have hm : oracleBranchMode ((Encodable.encode p : Nat) : V) (pack (q : V) w qt) = 1 := by
      simp [oracleBranchMode, hl, hq'V, hop0, hop11]
    have hm2 : oracleBranchMode ((Encodable.encode p : Nat) : V) (pack (q : V) w qt) ≠ 2 := by
      rw [hm]; norm_num
    simp [stepOracleVal, stepCfgByAnswer, hl, hm, hm2]
  exact ⟨fun h => go 0 q0 op0 (by decide) hq0 ho0 rfl (by simpa using h),
    fun h => go 1 q1 op1 (by decide) hq1 ho1 rfl (by simpa using h),
    fun h => go 2 q2 op2 (by decide) hq2 ho2 rfl (by simpa using h)⟩

private theorem step_rowQuery {OVal : V → V → V} {p : OracleTapeMachine.Program} {q qF qT : Nat}
    (hq : q < p.length) (hqF : qF < p.length) (hqT : qT < p.length)
    (hrow : p[q]? = some (rowAll (qF, qT, 11)))
    (param w qt tr : V) (hw : coefficient w < 3) (hqH : coefficient qt < 3) :
    stepOracleVal OVal param ((Encodable.encode p : Nat) : V) ⟪pack (q : V) w qt, tr⟫ =
      ⟪pack (if OVal param (queryWordHFS (coefficient qt) (exponent qt)) = 1 then (qT : V) else (qF : V))
        w qt, tr ⁀' queryWordHFS (coefficient qt) (exponent qt)⟫ := by
  tm_fast_is1 V
  have hl : lookupOracle ((Encodable.encode p : Nat) : V) (q : V) (coefficient w) (coefficient qt) =
      pack (qF : V) (qT : V) 11 + 1 := by
    simpa [Nat.cast_ofNat] using lookup_rowAll_cast (V := V) hq hrow hw hqH
  have hqFV : (qF : V) < len ((Encodable.encode p : Nat) : V) := by
    rw [len_encode_list_cast]; exact Nat.cast_lt.mpr hqF
  have hqTV : (qT : V) < len ((Encodable.encode p : Nat) : V) := by
    rw [len_encode_list_cast]; exact Nat.cast_lt.mpr hqT
  have hm : oracleBranchMode ((Encodable.encode p : Nat) : V) (pack (q : V) w qt) = 2 := by
    simp [oracleBranchMode, hl, hqFV, hqTV]
  simp [stepOracleVal, stepCfgByAnswer, cfgQueryWord, hl, hm]

/-- Observation of a halting `rowAll (0, 0, 0)` state in `𝗜𝚺₁`. -/
theorem observe_rowHalt {p : OracleTapeMachine.Program} {q : Nat}
    (hq : q < p.length) (hrow : p[q]? = some (rowAll (0, 0, 0)))
    (w qt : V) (hw : coefficient w = 1 ∨ coefficient w = 2) (hqH : coefficient qt < 3) :
    observeOracle ((Encodable.encode p : Nat) : V) (pack (q : V) w qt) = coefficient w := by
  tm_fast_is1 V
  have hw3 : coefficient w < 3 := by
    rcases hw with h1 | h2
    · rw [h1]; norm_num
    · rw [h2]; norm_num
  have hl : lookupOracle ((Encodable.encode p : Nat) : V) (q : V) (coefficient w) (coefficient qt) =
      pack (0 : V) 0 0 + 1 := by
    simpa using lookup_rowAll_cast (V := V) hq hrow hw3 hqH
  simp [observeOracle, hl, hw]

/-- Peeling the first symbol of `encodeSymsIter` when `m < lh w`. -/
theorem encodeSymsIter_step_sub {w tail m : V} (hm : m < lh w) :
    encodeSymsIter w (lh w) tail (lh w - m) =
      (znth w m + 1) ∷ encodeSymsIter w (lh w) tail (lh w - (m + 1)) := by
  have hm1 : m + 1 ≤ lh w := lt_iff_succ_le.mp hm
  have hsub : lh w - m = (lh w - (m + 1)) + 1 := by
    have h1 := sub_add_self_of_le (le_of_lt hm)
    have h2 := sub_add_self_of_le hm1
    have h3 : ((lh w - (m + 1)) + 1) + m = lh w := by rw [add_assoc, add_comm 1 m, h2]
    exact add_right_cancel (h1.trans h3.symm)
  have hsub2 : lh w - (lh w - (m + 1) + 1) = m := by
    rw [← hsub]
    exact tm_sub_of_add (sub_add_self_of_le (le_of_lt hm))
  rw [hsub, encodeSymsIter_succ, hsub2]

private theorem word_bit_plus_one_cases {w i : V} (hw : Word w) (hi : i < lh w) :
    znth w i + 1 = 1 ∨ znth w i + 1 = 2 := by
  rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp (hw.2 i hi)) with h0 | h1
  · left; rw [h0, zero_add]
  · right; rw [h1, one_add_one_eq_two]

/-- Every encoded binary-word symbol `znth w i + 1` satisfies `< 3`. -/
theorem word_bit_plus_one_lt3 {w i : V} (hw : Word w) (hi : i < lh w) :
    znth w i + 1 < 3 := by
  rcases word_bit_plus_one_cases hw hi with h1 | h2
  · rw [h1]; norm_num
  · rw [h2]; norm_num

end OBlockEvalV

/-! ### Section 1C: Five Physical Two-Tape Primitives (`skipRight1`, `skipLeft1`, `shiftSlotToQ1`,
`restoreSlotFromQ1`, `queryWord1`) -/

/-- Move work-tape head right across one nonblank word from its preceding blank to its following blank. -/
def skipRight1 : OBlock 1 :=
  (OBlock.atom 2).seq (OBlock.loop (OBlock.branchW0 3 2))

/-- Move work-tape head left across one nonblank word from its following blank to its preceding blank. -/
def skipLeft1 : OBlock 1 :=
  (OBlock.atom 1).seq (OBlock.loop (OBlock.branchW0 3 1))

/-- Loop body of `shiftSlotToQ1`: copies one work-tape bit onto the query tape, erases the work cell,
and steps left on the work tape; exits when the work head reaches blank (`0`). -/
def shiftSlotStep : OBlock 2 :=
  (OBlock.branchW 3 9 10).seq3
    (OBlock.nop.retarget (fun _ => ⟨0, by decide⟩))
    (((OBlock.atom 7).seq ((OBlock.atom 3).seq (OBlock.atom 1))).retarget (fun _ => ⟨1, by decide⟩))
    (((OBlock.atom 7).seq ((OBlock.atom 3).seq (OBlock.atom 1))).retarget (fun _ => ⟨1, by decide⟩))

/-- Move work tape left across one slot, erasing it to blank while pushing its bits (plus a separating
blank) onto the query tape. -/
def shiftSlotToQ1 : OBlock 1 :=
  (OBlock.atom 7).seq ((OBlock.atom 1).seq (OBlock.loop shiftSlotStep))

/-- Loop body of `restoreSlotFromQ1`: copies one query-tape bit back onto the work tape, erases the
query cell, and steps left on the query tape; exits when the query head reaches blank (`0`). -/
def restoreSlotStep : OBlock 2 :=
  (OBlock.branchQ 8 4 5).seq3
    (OBlock.nop.retarget (fun _ => ⟨0, by decide⟩))
    (((OBlock.atom 2).seq ((OBlock.atom 8).seq (OBlock.atom 6))).retarget (fun _ => ⟨1, by decide⟩))
    (((OBlock.atom 2).seq ((OBlock.atom 8).seq (OBlock.atom 6))).retarget (fun _ => ⟨1, by decide⟩))

/-- Restore one slot from the query tape back onto the work tape, leaving the query tape blank. -/
def restoreSlotFromQ1 : OBlock 1 :=
  (OBlock.atom 2).seq ((OBlock.atom 6).seq (OBlock.loop restoreSlotStep))

/-- Loop body copying a work-tape word onto the query tape without erasing the work tape. -/
def copyToQStep : OBlock 2 :=
  (OBlock.branchW 3 9 10).seq3
    (OBlock.nop.retarget (fun _ => ⟨0, by decide⟩))
    (((OBlock.atom 7).seq (OBlock.atom 2)).retarget (fun _ => ⟨1, by decide⟩))
    (((OBlock.atom 7).seq (OBlock.atom 2)).retarget (fun _ => ⟨1, by decide⟩))

/-- Copy the work-tape word immediately to the right of the head onto the query tape. -/
def copyToQ : OBlock 1 :=
  (OBlock.atom 2).seq (OBlock.loop copyToQStep)

/-- Rewind the query tape left across the copied word so its head points to the first bit. -/
def rewindQ : OBlock 1 :=
  (OBlock.atom 6).seq ((OBlock.loop (OBlock.branchQ0 8 6)).seq (OBlock.atom 7))

/-- Erase the query tape from the current head rightward until blank (`0`). -/
def eraseQ : OBlock 1 :=
  OBlock.loop ((OBlock.branchQ0 8 8).seq2
    (OBlock.nop.retarget (fun _ => ⟨0, by decide⟩))
    ((OBlock.atom 7).retarget (fun _ => ⟨1, by decide⟩)))

/-- Copy the work-tape word at the current slot onto the query tape, issue a physical oracle query
(`op = 11`), erase the query tape, rewind the work tape back to the slot boundary, and branch on
the oracle answer (`exit 0` = `false`, `exit 1` = `true`). -/
def queryWord1 : OBlock 2 :=
  copyToQ.seq (rewindQ.seq (OBlock.query.seq2
    (eraseQ.seq (skipLeft1.retarget (fun _ => ⟨0, by decide⟩)))
    (eraseQ.seq (skipLeft1.retarget (fun _ => ⟨1, by decide⟩)))))

section PrimitivesEvalV
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

@[simp] private theorem oEntry_atom (op base : Nat) (exits : Fin 1 → Nat) :
    oEntry (OBlock.atom op) base exits = base := rfl

@[simp] private theorem oEntry_query (base : Nat) (exits : Fin 2 → Nat) :
    oEntry OBlock.query base exits = base := rfl

@[simp] private theorem oEntry_branchW (op0 op1 op2 base : Nat) (exits : Fin 3 → Nat) :
    oEntry (OBlock.branchW op0 op1 op2) base exits = base := rfl

@[simp] private theorem oEntry_branchQ (op0 op1 op2 base : Nat) (exits : Fin 3 → Nat) :
    oEntry (OBlock.branchQ op0 op1 op2) base exits = base := rfl

@[simp] private theorem oEntry_branchW0 (op0 op12 base : Nat) (exits : Fin 2 → Nat) :
    oEntry (OBlock.branchW0 op0 op12) base exits = base := rfl

@[simp] private theorem oEntry_branchQ0 (op0 op12 base : Nat) (exits : Fin 2 → Nat) :
    oEntry (OBlock.branchQ0 op0 op12) base exits = base := rfl

/-- Single-step execution of an installed `OBlock.atom op` in `𝗜𝚺₁`. -/
theorem installed_atom_step {OVal : V → V → V} {op : Nat} (hop : 1 ≤ op ∧ op ≤ 10)
    {p : OracleTapeMachine.Program} {base : Nat} {exits : Fin 1 → Nat}
    (h : OInstalled (OBlock.atom op) p base exits) (param w qt tr : V)
    (hw : coefficient w < 3) (hqH : coefficient qt < 3) :
    stepOracleVal OVal param ((Encodable.encode p : Nat) : V) ⟪pack (base : V) w qt, tr⟫ =
      ⟪ordinaryOracle (exits 0 : V) (op : V) (pack (base : V) w qt), tr⟫ := by
  have h0 := h.2.2 0 (by simp [OBlock.atom])
  simp only [Nat.add_zero, OBlock.atom, List.getElem?_cons_zero, oExits1] at h0
  exact step_rowAll (by have := h.2.1; simp [OBlock.atom] at this; omega) (h.1 0) hop h0
    param w qt tr hw hqH

/-- Single-step 3-way execution of an installed `OBlock.branchW` in `𝗜𝚺₁`. -/
theorem installed_branchW_step {OVal : V → V → V} {op0 op1 op2 : Nat}
    (ho0 : 1 ≤ op0 ∧ op0 ≤ 10) (ho1 : 1 ≤ op1 ∧ op1 ≤ 10) (ho2 : 1 ≤ op2 ∧ op2 ≤ 10)
    {p : OracleTapeMachine.Program} {base : Nat} {exits : Fin 3 → Nat}
    (h : OInstalled (OBlock.branchW op0 op1 op2) p base exits) (param w qt tr : V)
    (hw : coefficient w < 3) (hqH : coefficient qt < 3) :
    (coefficient w = 0 → stepOracleVal OVal param ((Encodable.encode p : Nat) : V)
      ⟪pack (base : V) w qt, tr⟫ = ⟪ordinaryOracle (exits 0 : V) (op0 : V) (pack (base : V) w qt), tr⟫) ∧
    (coefficient w = 1 → stepOracleVal OVal param ((Encodable.encode p : Nat) : V)
      ⟪pack (base : V) w qt, tr⟫ = ⟪ordinaryOracle (exits 1 : V) (op1 : V) (pack (base : V) w qt), tr⟫) ∧
    (coefficient w = 2 → stepOracleVal OVal param ((Encodable.encode p : Nat) : V)
      ⟪pack (base : V) w qt, tr⟫ = ⟪ordinaryOracle (exits 2 : V) (op2 : V) (pack (base : V) w qt), tr⟫) := by
  have h0 := h.2.2 0 (by simp [OBlock.branchW])
  simp only [Nat.add_zero, OBlock.branchW, List.getElem?_cons_zero] at h0
  exact step_rowW (by have := h.2.1; simp [OBlock.branchW] at this; omega)
    (h.1 0) (h.1 1) (h.1 2) ho0 ho1 ho2 h0 param w qt tr hw hqH

private theorem installed_branchQ_step {OVal : V → V → V} {op0 op1 op2 : Nat}
    (ho0 : 1 ≤ op0 ∧ op0 ≤ 10) (ho1 : 1 ≤ op1 ∧ op1 ≤ 10) (ho2 : 1 ≤ op2 ∧ op2 ≤ 10)
    {p : OracleTapeMachine.Program} {base : Nat} {exits : Fin 3 → Nat}
    (h : OInstalled (OBlock.branchQ op0 op1 op2) p base exits) (param w qt tr : V)
    (hw : coefficient w < 3) (hqH : coefficient qt < 3) :
    (coefficient qt = 0 → stepOracleVal OVal param ((Encodable.encode p : Nat) : V)
      ⟪pack (base : V) w qt, tr⟫ = ⟪ordinaryOracle (exits 0 : V) (op0 : V) (pack (base : V) w qt), tr⟫) ∧
    (coefficient qt = 1 → stepOracleVal OVal param ((Encodable.encode p : Nat) : V)
      ⟪pack (base : V) w qt, tr⟫ = ⟪ordinaryOracle (exits 1 : V) (op1 : V) (pack (base : V) w qt), tr⟫) ∧
    (coefficient qt = 2 → stepOracleVal OVal param ((Encodable.encode p : Nat) : V)
      ⟪pack (base : V) w qt, tr⟫ = ⟪ordinaryOracle (exits 2 : V) (op2 : V) (pack (base : V) w qt), tr⟫) := by
  have h0 := h.2.2 0 (by simp [OBlock.branchQ])
  simp only [Nat.add_zero, OBlock.branchQ, List.getElem?_cons_zero] at h0
  exact step_rowQ (by have := h.2.1; simp [OBlock.branchQ] at this; omega)
    (h.1 0) (h.1 1) (h.1 2) ho0 ho1 ho2 h0 param w qt tr hw hqH

private theorem installed_branchW0_step {OVal : V → V → V} {op0 op12 : Nat}
    (ho0 : 1 ≤ op0 ∧ op0 ≤ 10) (ho12 : 1 ≤ op12 ∧ op12 ≤ 10)
    {p : OracleTapeMachine.Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : OInstalled (OBlock.branchW0 op0 op12) p base exits) (param w qt tr : V)
    (hw : coefficient w < 3) (hqH : coefficient qt < 3) :
    (coefficient w = 0 → stepOracleVal OVal param ((Encodable.encode p : Nat) : V)
      ⟪pack (base : V) w qt, tr⟫ = ⟪ordinaryOracle (exits 0 : V) (op0 : V) (pack (base : V) w qt), tr⟫) ∧
    ((coefficient w = 1 ∨ coefficient w = 2) → stepOracleVal OVal param ((Encodable.encode p : Nat) : V)
      ⟪pack (base : V) w qt, tr⟫ = ⟪ordinaryOracle (exits 1 : V) (op12 : V) (pack (base : V) w qt), tr⟫) := by
  have h0 := h.2.2 0 (by simp [OBlock.branchW0])
  simp only [Nat.add_zero, OBlock.branchW0, List.getElem?_cons_zero] at h0
  have hsw := step_rowW (OVal := OVal) (by have := h.2.1; simp [OBlock.branchW0] at this; omega)
    (h.1 0) (h.1 1) (h.1 1) ho0 ho12 ho12 h0 param w qt tr hw hqH
  exact ⟨hsw.1, fun h12 => h12.elim hsw.2.1 hsw.2.2⟩

private theorem installed_branchQ0_step {OVal : V → V → V} {op0 op12 : Nat}
    (ho0 : 1 ≤ op0 ∧ op0 ≤ 10) (ho12 : 1 ≤ op12 ∧ op12 ≤ 10)
    {p : OracleTapeMachine.Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : OInstalled (OBlock.branchQ0 op0 op12) p base exits) (param w qt tr : V)
    (hw : coefficient w < 3) (hqH : coefficient qt < 3) :
    (coefficient qt = 0 → stepOracleVal OVal param ((Encodable.encode p : Nat) : V)
      ⟪pack (base : V) w qt, tr⟫ = ⟪ordinaryOracle (exits 0 : V) (op0 : V) (pack (base : V) w qt), tr⟫) ∧
    ((coefficient qt = 1 ∨ coefficient qt = 2) → stepOracleVal OVal param ((Encodable.encode p : Nat) : V)
      ⟪pack (base : V) w qt, tr⟫ = ⟪ordinaryOracle (exits 1 : V) (op12 : V) (pack (base : V) w qt), tr⟫) := by
  have h0 := h.2.2 0 (by simp [OBlock.branchQ0])
  simp only [Nat.add_zero, OBlock.branchQ0, List.getElem?_cons_zero] at h0
  have hsq := step_rowQ (OVal := OVal) (by have := h.2.1; simp [OBlock.branchQ0] at this; omega)
    (h.1 0) (h.1 1) (h.1 1) ho0 ho12 ho12 h0 param w qt tr hw hqH
  exact ⟨hsq.1, fun h12 => h12.elim hsq.2.1 hsq.2.2⟩

private theorem installed_query_step {OVal : V → V → V}
    {p : OracleTapeMachine.Program} {base : Nat} {exits : Fin 2 → Nat}
    (h : OInstalled OBlock.query p base exits) (param w qt tr : V)
    (hw : coefficient w < 3) (hqH : coefficient qt < 3) :
    stepOracleVal OVal param ((Encodable.encode p : Nat) : V) ⟪pack (base : V) w qt, tr⟫ =
      ⟪pack (if OVal param (queryWordHFS (coefficient qt) (exponent qt)) = 1
          then (exits 1 : V) else (exits 0 : V)) w qt,
        tr ⁀' queryWordHFS (coefficient qt) (exponent qt)⟫ := by
  have h0 := h.2.2 0 (by simp [OBlock.query])
  simp only [Nat.add_zero, OBlock.query, List.getElem?_cons_zero] at h0
  exact step_rowQuery (by have := h.2.1; simp [OBlock.query] at this; omega)
    (h.1 0) (h.1 1) h0 param w qt tr hw hqH

@[simp] private theorem runOracleBlueprint_resultDef_eval {OVal : V → V → V}
    {OValDef : 𝚺ᴬ₁.Semisentence 3} (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) (r t e param z0 : V) :
    (runOracleBlueprint OValDef).resultDef.val.Evalb ![r, t, e, param, z0] ↔
      r = runOracle OVal hO param e z0 t := by
  simp [runOracle, (runOracleConstruction OVal OValDef hO).result_defined_iff, Matrix.fun_eq_vec_three]

@[simp] private theorem encodeSymsIterDef_eval (r k w lw t : V) :
    encodeSymsIterDef.val.Evalb ![r, k, w, lw, t] ↔ r = encodeSymsIter w lw t k := by
  simp [encodeSymsIter, encodeSymsIterDef, encodeSymsConstruction.result_defined_iff,
    Matrix.fun_eq_vec_three]

@[simp] private theorem revSymsIterDef_eval (r i w acc : V) :
    revSymsIterDef.val.Evalb ![r, i, w, acc] ↔ r = revSymsIter w acc i := by
  simp [revSymsIter, revSymsIterDef, revSymsConstruction.result_defined_iff,
    Matrix.fun_eq_vec_two]

/-- Evaluation of `oExits1` at index `0`. -/
@[simp] theorem oExits1_0 (a : Nat) : oExits1 a 0 = a := rfl
/-- Evaluation of `oExits2` at index `0`. -/
@[simp] theorem oExits2_0 (a b : Nat) : oExits2 a b 0 = a := rfl
/-- Evaluation of `oExits2` at index `1`. -/
@[simp] theorem oExits2_1 (a b : Nat) : oExits2 a b 1 = b := rfl
/-- Evaluation of `oExits3` at index `0`. -/
@[simp] theorem oExits3_0 (a b c : Nat) : oExits3 a b c 0 = a := rfl
/-- Evaluation of `oExits3` at index `1`. -/
@[simp] theorem oExits3_1 (a b c : Nat) : oExits3 a b c 1 = b := rfl
/-- Evaluation of `oExits3` at index `2`. -/
@[simp] theorem oExits3_2 (a b c : Nat) : oExits3 a b c 2 = c := rfl

/-- Entry state of any positive-length `OBlock` equals `base`. -/
theorem oEntry_pos {k : Nat} {B : OBlock k} (h : 0 < B.len) (base : Nat) (exits : Fin k → Nat) :
    oEntry B base exits = base := by
  simp [oEntry, Nat.ne_of_gt h]

/-- Entry state of a positive-length retargeted block matches its underlying block. -/
theorem oEntry_retarget {k m : Nat} {B : OBlock k} (hpos : 0 < B.len) (f : Fin k → Fin m)
    (base : Nat) (exits : Fin m → Nat) :
    oEntry (B.retarget f) base exits = oEntry B base (exits ∘ f) := by
  simp [oEntry, OBlock.retarget, Nat.ne_of_gt hpos]

/-- `skipRight1` scans right across one binary word `w` from its preceding blank to a blank
terminator (`fstIdx tail = 0`) in exactly `lh w + 2` transitions. -/
theorem skipRight1_execV_blank {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {p : OracleTapeMachine.Program}
    {base : Nat} {exits : Fin 1 → Nat} (hInst : OInstalled skipRight1 p base exits)
    (param wl w tail qt tr : V) (hw : Word w) (ht0 : fstIdx tail = 0) (hqH : coefficient qt < 3) :
    runOracle OVal hO param ((Encodable.encode p : Nat) : V)
      ⟪pack (base : V) (pack wl 0 (encodeSyms w tail)) qt, tr⟫ (lh w + 2) =
      ⟪pack (exits 0 : V) (pack (revSyms w (0 ∷ wl)) 0 (sndIdx tail)) qt, tr⟫ := by
  have hAt : OInstalled (OBlock.atom 2) p base (oExits1 (base + 1)) :=
    hInst.seq_left (Or.inl (by decide))
  have hLp : OInstalled (OBlock.branchW0 3 2) p (base + 1) (oExits2 (exits 0) (base + 1)) :=
    (hInst.seq_right).loop_body (by decide)
  set eV : V := ((Encodable.encode p : Nat) : V)
  set qL : Nat := base + 1
  have hStep0 : stepOracleVal OVal param eV
      ⟪pack (base : V) (pack wl 0 (encodeSyms w tail)) qt, tr⟫ =
      ⟪pack (qL : V) (pack (0 ∷ wl) (fstIdx (encodeSyms w tail))
        (sndIdx (encodeSyms w tail))) qt, tr⟫ := by
    have hs := installed_atom_step (OVal := OVal) (by omega) hAt param
      (pack wl 0 (encodeSyms w tail)) qt tr (by simp) hqH
    simp only [oExits1_0, Nat.cast_ofNat] at hs
    rw [hs, tm_ord_op2]
  have hLoop : ∀ i : V, i ≤ lh w →
      runOracle OVal hO param eV
        ⟪pack (qL : V) (pack (0 ∷ wl) (fstIdx (encodeSyms w tail))
          (sndIdx (encodeSyms w tail))) qt, tr⟫ i =
        ⟪pack (qL : V) (pack (revSymsIter w (0 ∷ wl) i)
          (fstIdx (encodeSymsIter w (lh w) tail (lh w - i)))
          (sndIdx (encodeSymsIter w (lh w) tail (lh w - i)))) qt, tr⟫ := by
    let zStart : V := ⟪pack (qL : V) (pack (0 ∷ wl) (fstIdx (encodeSyms w tail))
      (sndIdx (encodeSyms w tail))) qt, tr⟫
    let φ : 𝚷ᴬ₁.Semisentence 10 := .mkPi
      “i e param qL w wl0 t0 qt tr zS. ∀ lw, !lhDef lw w → i ≤ lw →
        ∀ z1 rv d enc fh sh wt cf zEnd,
          !(runOracleBlueprint OValDef).resultDef z1 i e param zS →
          !revSymsIterDef.val rv i w wl0 → !subDef d lw i →
          !encodeSymsIterDef.val enc d w lw t0 →
          !fstIdxDef fh enc → !sndIdxDef sh enc → !packDef wt rv fh sh →
          !packDef cf qL wt qt → !pairDef zEnd cf tr → z1 = zEnd”
    intro i
    refine pi1_ind_param φ ![eV, param, (qL : V), w, 0 ∷ wl, tail, qt, tr, zStart]
      (fun i => i ≤ lh w →
        runOracle OVal hO param eV zStart i =
          ⟪pack (qL : V) (pack (revSymsIter w (0 ∷ wl) i)
            (fstIdx (encodeSymsIter w (lh w) tail (lh w - i)))
            (sndIdx (encodeSymsIter w (lh w) tail (lh w - i)))) qt, tr⟫)
      (fun i => by
        tm_evalb_simp [φ, runOracleBlueprint_resultDef_eval hO, encodeSymsIterDef_eval,
          revSymsIterDef_eval]
        constructor
        · rintro h hi _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl; exact h hi
        · intro h hi; exact h hi _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      (fun _ => by simp [zStart, runOracle_zero, encodeSyms])
      (fun i ih hi => by
        have hil : i < lh w := Arithmetic.succ_le_iff_lt.mp hi
        rw [runOracle_succ, ih (le_of_lt hil), encodeSymsIter_step_sub hil,
          fstIdx_adjoin, sndIdx_adjoin]
        have hs := (installed_branchW0_step (OVal := OVal) (by omega) (by omega) hLp param
          (pack (revSymsIter w (0 ∷ wl) i) (znth w i + 1)
            (encodeSymsIter w (lh w) tail (lh w - (i + 1)))) qt tr
          (by simpa using word_bit_plus_one_lt3 hw hil) hqH).2
          (by simpa using word_bit_plus_one_cases hw hil)
        simp only [oExits2_1, Nat.cast_ofNat] at hs
        rw [hs, tm_ord_op2, revSymsIter_succ])
      i
  have hEnd := hLoop (lh w) (le_refl _)
  rw [Arithmetic.sub_self, encodeSymsIter_zero, ht0] at hEnd
  rw [show lh w + 2 = (1 + lh w) + 1 by rw [show (2 : V) = 1 + 1 by norm_num]; ac_rfl,
    runOracle_succ, add_comm 1 (lh w), runOracle_succ_front, hStep0, hEnd]
  have hs := (installed_branchW0_step (OVal := OVal) (by omega) (by omega) hLp param
    (pack (revSyms w (0 ∷ wl)) 0 (sndIdx tail)) qt tr (by simp) hqH).1 (by simp)
  simp only [oExits2_0, Nat.cast_ofNat] at hs
  rw [show revSymsIter w (0 ∷ wl) (lh w) = revSyms w (0 ∷ wl) from rfl, hs, tm_ord_op3]

/-- `skipRight1` scans right across one binary word `w` from its preceding blank to its following blank
in exactly `lh w + 2` transitions. -/
theorem skipRight1_execV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {p : OracleTapeMachine.Program}
    {base : Nat} {exits : Fin 1 → Nat} (hInst : OInstalled skipRight1 p base exits)
    (param wl w tail qt tr : V) (hw : Word w) (hqH : coefficient qt < 3) :
    runOracle OVal hO param ((Encodable.encode p : Nat) : V)
      ⟪pack (base : V) (pack wl 0 (encodeSyms w (0 ∷ tail))) qt, tr⟫ (lh w + 2) =
      ⟪pack (exits 0 : V) (pack (revSyms w (0 ∷ wl)) 0 tail) qt, tr⟫ := by
  simpa [sndIdx_adjoin] using skipRight1_execV_blank hO hInst param wl w (0 ∷ tail) qt tr hw
    (fstIdx_adjoin 0 tail) hqH

/-- `skipLeft1` scans left across one binary word `w` from its following blank to its preceding blank
in exactly `lh w + 2` transitions. -/
theorem skipLeft1_execV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {p : OracleTapeMachine.Program}
    {base : Nat} {exits : Fin 1 → Nat} (hInst : OInstalled skipLeft1 p base exits)
    (param wl w tail qt tr : V) (hw : Word w) (hqH : coefficient qt < 3) :
    runOracle OVal hO param ((Encodable.encode p : Nat) : V)
      ⟪pack (base : V) (pack (revSyms w (0 ∷ wl)) 0 tail) qt, tr⟫ (lh w + 2) =
      ⟪pack (exits 0 : V) (pack wl 0 (encodeSyms w (0 ∷ tail))) qt, tr⟫ := by
  have hAt : OInstalled (OBlock.atom 1) p base (oExits1 (base + 1)) :=
    hInst.seq_left (Or.inl (by decide))
  have hLp : OInstalled (OBlock.branchW0 3 1) p (base + 1) (oExits2 (exits 0) (base + 1)) :=
    (hInst.seq_right).loop_body (by decide)
  set eV : V := ((Encodable.encode p : Nat) : V)
  set qL : Nat := base + 1
  have hLoop : ∀ m : V, m ≤ lh w →
      runOracle OVal hO param eV
        ⟪pack (qL : V) (pack (sndIdx (revSymsIter w (0 ∷ wl) m)) (fstIdx (revSymsIter w (0 ∷ wl) m))
          (encodeSymsIter w (lh w) (0 ∷ tail) (lh w - m))) qt, tr⟫ (m + 1) =
        ⟪pack (exits 0 : V) (pack wl 0 (encodeSyms w (0 ∷ tail))) qt, tr⟫ := by
    let zEnd : V := ⟪pack (exits 0 : V) (pack wl 0 (encodeSyms w (0 ∷ tail))) qt, tr⟫
    let φ : 𝚷ᴬ₁.Semisentence 10 := .mkPi
      “m e param qL w wl0 t0 qt tr zE. ∀ lw, !lhDef lw w → m ≤ lw →
        ∀ rv sRv fRv d enc wt cf z0 res,
          !revSymsIterDef.val rv m w wl0 → !sndIdxDef sRv rv → !fstIdxDef fRv rv →
          !subDef d lw m → !encodeSymsIterDef.val enc d w lw t0 →
          !packDef wt sRv fRv enc → !packDef cf qL wt qt → !pairDef z0 cf tr →
          !(runOracleBlueprint OValDef).resultDef res (m + 1) e param z0 → res = zE”
    intro m
    refine pi1_ind_param φ ![eV, param, (qL : V), w, 0 ∷ wl, 0 ∷ tail, qt, tr, zEnd]
      (fun m => m ≤ lh w →
        runOracle OVal hO param eV
          ⟪pack (qL : V) (pack (sndIdx (revSymsIter w (0 ∷ wl) m)) (fstIdx (revSymsIter w (0 ∷ wl) m))
            (encodeSymsIter w (lh w) (0 ∷ tail) (lh w - m))) qt, tr⟫ (m + 1) = zEnd)
      (fun m => by
        tm_evalb_simp [φ, runOracleBlueprint_resultDef_eval hO, encodeSymsIterDef_eval,
          revSymsIterDef_eval]
        constructor
        · rintro h hm _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl; exact h hm
        · intro h hm; exact h hm _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
      (fun _ => by
        rw [zero_add, show (1 : V) = 0 + 1 by simp, runOracle_succ_front, runOracle_zero,
          revSymsIter_zero, fstIdx_adjoin, sndIdx_adjoin, Arithmetic.sub_zero]
        have hs := (installed_branchW0_step (OVal := OVal) (by omega) (by omega) hLp param
          (pack wl 0 (encodeSyms w (0 ∷ tail))) qt tr (by simp) hqH).1 (by simp)
        simp only [oExits2_0, Nat.cast_ofNat] at hs
        rw [show encodeSymsIter w (lh w) (0 ∷ tail) (lh w) = encodeSyms w (0 ∷ tail) from rfl,
          hs, tm_ord_op3])
      (fun m ih hm => by
        have hml : m < lh w := Arithmetic.succ_le_iff_lt.mp hm
        rw [runOracle_succ_front, revSymsIter_succ, fstIdx_adjoin, sndIdx_adjoin]
        have hs := (installed_branchW0_step (OVal := OVal) (by omega) (by omega) hLp param
          (pack (revSymsIter w (0 ∷ wl) m) (znth w m + 1)
            (encodeSymsIter w (lh w) (0 ∷ tail) (lh w - (m + 1)))) qt tr
          (by simpa using word_bit_plus_one_lt3 hw hml) hqH).2
          (by simpa using word_bit_plus_one_cases hw hml)
        simp only [oExits2_1, Nat.cast_one] at hs
        rw [hs, tm_ord_op1, ← encodeSymsIter_step_sub hml]
        exact ih (le_of_lt hml))
      m
  rw [show lh w + 2 = (lh w + 1) + 1 by rw [show (2 : V) = 1 + 1 by norm_num]; ac_rfl,
    runOracle_succ_front]
  have hs0 := installed_atom_step (OVal := OVal) (by omega) hAt param
    (pack (revSyms w (0 ∷ wl)) 0 tail) qt tr (by simp) hqH
  simp only [oExits1_0, Nat.cast_one] at hs0
  rw [hs0, tm_ord_op1]
  have hEnd := hLoop (lh w) (le_refl _)
  rw [Arithmetic.sub_self, encodeSymsIter_zero] at hEnd
  exact hEnd

/-- First-order formula characterizing `AllBlank s`. -/
def allBlankDef : ArithmeticSemisentence 1 :=
  “s. ∃ l, !lenDef l s ∧ ∀ i < l, !nthDef 0 s i”

private theorem allBlankDef_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (s : V) :
    allBlankDef.Evalb ![s] ↔ AllBlank s := by
  tm_evalb_simp [allBlankDef, AllBlank, eq_comm]

section PrimitivesPeano
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]

/-- `shiftSlotToQ1` moves work tape left across one slot `w`, erasing `w` to blank while pushing
`encodeSyms w (0 ∷ ql)` onto the query tape in `4 * lh w + 3` transitions. -/
theorem shiftSlotToQ1_execV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {p : OracleTapeMachine.Program}
    {base : Nat} {exits : Fin 1 → Nat} (hInst : OInstalled shiftSlotToQ1 p base exits)
    (param wl w tailW ql qr tr : V) (hw : Word w) (htW : AllBlank tailW) (hqr : AllBlank qr) :
    ∃ tailW' qr' : V, AllBlank tailW' ∧ AllBlank qr' ∧
      runOracle OVal hO param ((Encodable.encode p : Nat) : V)
        ⟪pack (base : V) (pack (revSyms w (0 ∷ wl)) 0 tailW) (pack ql 0 qr), tr⟫ (4 * lh w + 3) =
        ⟪pack (exits 0 : V) (pack wl 0 tailW') (pack (encodeSyms w (0 ∷ ql)) 0 qr'), tr⟫ := by
  tm_fast_pa V
  have hAt7 : OInstalled (OBlock.atom 7) p base (oExits1 (base + 1)) :=
    hInst.seq_left (Or.inl (by decide))
  have hR1 := hInst.seq_right
  have hAt1 : OInstalled (OBlock.atom 1) p (base + 1) (oExits1 (base + 2)) :=
    hR1.seq_left (Or.inl (by decide))
  have hLp := (hR1.seq_right).loop_body (by decide)
  obtain ⟨hBrRaw, _, hC1Raw, hC2Raw⟩ :=
    hLp.seq3_parts (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  have hBr : OInstalled (OBlock.branchW 3 9 10) p (base + 2)
      (oExits3 (exits 0) (base + 3) (base + 6)) := hBrRaw
  have hC1' : OInstalled ((OBlock.atom 7).seq ((OBlock.atom 3).seq (OBlock.atom 1))) p
      (base + 3) (oExits1 (base + 2)) := hC1Raw.retarget
  have hC2' : OInstalled ((OBlock.atom 7).seq ((OBlock.atom 3).seq (OBlock.atom 1))) p
      (base + 6) (oExits1 (base + 2)) := hC2Raw.retarget
  set eV : V := ((Encodable.encode p : Nat) : V)
  set qL : Nat := base + 2
  have hTailStep : ∀ (bPos : Nat)
      (hB : OInstalled ((OBlock.atom 7).seq ((OBlock.atom 3).seq (OBlock.atom 1))) p bPos (oExits1 qL))
      (wL wH wR qL' qH' qR' : V), wH < 3 → qH' < 3 → AllBlank qR' →
      runOracle OVal hO param eV ⟪pack (bPos : V) (pack wL wH wR) (pack qL' qH' qR'), tr⟫ 3 =
        ⟪pack (qL : V) (pack (sndIdx wL) (fstIdx wL) (0 ∷ wR))
          (pack (qH' ∷ qL') 0 (sndIdx qR')), tr⟫ := by
    intro bPos hB wL wH wR qL' qH' qR' hwH hqH' hqR'
    have h7 : OInstalled (OBlock.atom 7) p bPos (oExits1 (bPos + 1)) := hB.seq_left (Or.inl (by decide))
    have hR := hB.seq_right
    have h3 : OInstalled (OBlock.atom 3) p (bPos + 1) (oExits1 (bPos + 2)) := hR.seq_left (Or.inl (by decide))
    have h1 : OInstalled (OBlock.atom 1) p (bPos + 2) (oExits1 qL) := hR.seq_right
    rw [show (3 : V) = (0 + 1) + 1 + 1 by norm_num, runOracle_succ_front, runOracle_succ_front,
      runOracle_succ_front, runOracle_zero]
    have s7 := installed_atom_step (OVal := OVal) (by omega) h7 param (pack wL wH wR) (pack qL' qH' qR') tr
      (by simpa using hwH) (by simpa using hqH')
    simp only [oExits1_0, Nat.cast_ofNat] at s7
    rw [s7, tm_ord_op7, allBlank_fst hqR']
    have s3 := installed_atom_step (OVal := OVal) (by omega) h3 param (pack wL wH wR)
      (pack (qH' ∷ qL') 0 (sndIdx qR')) tr (by simpa using hwH) (by simp)
    simp only [oExits1_0, Nat.cast_ofNat] at s3
    rw [s3, tm_ord_op3]
    have s1 := installed_atom_step (OVal := OVal) (by omega) h1 param (pack wL 0 wR)
      (pack (qH' ∷ qL') 0 (sndIdx qR')) tr (by simp) (by simp)
    simp only [oExits1_0, Nat.cast_one] at s1
    rw [s1, tm_ord_op1]
  have hLoop : ∀ m : V, m ≤ lh w →
      ∀ tw qR : V, AllBlank tw → AllBlank qR →
        ∃ tw' qR' : V, AllBlank tw' ∧ AllBlank qR' ∧
          runOracle OVal hO param eV
            ⟪pack (qL : V) (pack (sndIdx (revSymsIter w (0 ∷ wl) m)) (fstIdx (revSymsIter w (0 ∷ wl) m)) tw)
              (pack (encodeSymsIter w (lh w) (0 ∷ ql) (lh w - m)) 0 qR), tr⟫ (4 * m + 1) =
            ⟪pack (exits 0 : V) (pack wl 0 tw') (pack (encodeSyms w (0 ∷ ql)) 0 qR'), tr⟫ := by
    let φ : ArithmeticSemisentence 12 :=
      “m e param qL qE w wl wl0 ql0 encAll tr lw. m ≤ lw →
        ∀ tw qR, !allBlankDef tw → !allBlankDef qR →
        ∃ tw' qR' rv sRv fRv d enc wt qt cf z0 wtE qtE cfE zEnd,
          !allBlankDef tw' ∧ !allBlankDef qR' ∧
          !revSymsIterDef.val rv m w wl0 ∧ !sndIdxDef sRv rv ∧ !fstIdxDef fRv rv ∧
          !subDef d lw m ∧ !encodeSymsIterDef.val enc d w lw ql0 ∧
          !packDef wt sRv fRv tw ∧ !packDef qt enc 0 qR ∧ !packDef cf qL wt qt ∧ !pairDef z0 cf tr ∧
          !packDef wtE wl 0 tw' ∧ !packDef qtE encAll 0 qR' ∧ !packDef cfE qE wtE qtE ∧ !pairDef zEnd cfE tr ∧
          !(runOracleBlueprint OValDef).resultDef zEnd (4 * m + 1) e param z0”
    intro m
    refine PNP.TFNPUniversalQ4.pa_ind_param φ
      ![eV, param, (qL : V), (exits 0 : V), w, wl, 0 ∷ wl, 0 ∷ ql, encodeSyms w (0 ∷ ql), tr, lh w]
      (fun m => m ≤ lh w → ∀ tw qR : V, AllBlank tw → AllBlank qR →
        ∃ tw' qR' : V, AllBlank tw' ∧ AllBlank qR' ∧
          runOracle OVal hO param eV
            ⟪pack (qL : V) (pack (sndIdx (revSymsIter w (0 ∷ wl) m)) (fstIdx (revSymsIter w (0 ∷ wl) m)) tw)
              (pack (encodeSymsIter w (lh w) (0 ∷ ql) (lh w - m)) 0 qR), tr⟫ (4 * m + 1) =
            ⟪pack (exits 0 : V) (pack wl 0 tw') (pack (encodeSyms w (0 ∷ ql)) 0 qR'), tr⟫)
      (fun m => by
        tm_evalb_simp [φ, allBlankDef_eval, runOracleBlueprint_resultDef_eval hO,
          encodeSymsIterDef_eval, revSymsIterDef_eval, eq_comm])
      (fun _ tw qR htw hqR => by
        refine ⟨tw, qR, htw, hqR, ?_⟩
        rw [mul_zero, zero_add, show (1 : V) = 0 + 1 by simp, runOracle_succ_front, runOracle_zero,
          revSymsIter_zero, fstIdx_adjoin, sndIdx_adjoin, Arithmetic.sub_zero]
        have hs := (installed_branchW_step (OVal := OVal) (by omega) (by omega) (by omega) hBr param
          (pack wl 0 tw) (pack (encodeSyms w (0 ∷ ql)) 0 qR) tr (by simp) (by simp)).1 (by simp)
        simp only [oExits3_0, Nat.cast_ofNat] at hs
        rw [show encodeSymsIter w (lh w) (0 ∷ ql) (lh w) = encodeSyms w (0 ∷ ql) from rfl,
          hs, tm_ord_op3])
      (fun m ih hm tw qR htw hqR => by
        have hml : m < lh w := Arithmetic.succ_le_iff_lt.mp hm
        have h4 : 4 * (m + 1) + 1 = (3 + 1) + (4 * m + 1) := by
          rw [mul_add, mul_one, show (4 : V) = 3 + 1 by norm_num]; ac_rfl
        rw [h4, runOracle_add (u := 3 + 1) (v := 4 * m + 1), runOracle_succ_front (t := 3),
          revSymsIter_succ, fstIdx_adjoin, sndIdx_adjoin]
        have hbr := installed_branchW_step (OVal := OVal) (by omega) (by omega) (by omega) hBr param
          (pack (revSymsIter w (0 ∷ wl) m) (znth w m + 1) tw)
          (pack (encodeSymsIter w (lh w) (0 ∷ ql) (lh w - (m + 1))) 0 qR) tr
          (by simpa using word_bit_plus_one_lt3 hw hml) (by simp)
        rcases word_bit_plus_one_cases hw hml with hb1 | hb2
        · have hs := hbr.2.1 (by simpa using hb1)
          simp only [oExits3_1, Nat.cast_ofNat] at hs
          rw [hs, tm_ord_op9]
          have ht3 := hTailStep (base + 3) hC1'
            (revSymsIter w (0 ∷ wl) m) (znth w m + 1) tw
            (encodeSymsIter w (lh w) (0 ∷ ql) (lh w - (m + 1))) 1 qR
            (word_bit_plus_one_lt3 hw hml) (by norm_num) hqR
          rw [ht3]
          have hsub' := encodeSymsIter_step_sub (tail := 0 ∷ ql) hml
          rw [hb1] at hsub'
          rw [← hsub']
          exact ih (le_of_lt hml) (0 ∷ tw) (sndIdx qR) (allBlank_adjoin htw) (allBlank_snd hqR)
        · have hs := hbr.2.2 (by simpa using hb2)
          simp only [oExits3_2, Nat.cast_ofNat] at hs
          rw [hs, tm_ord_op10]
          have ht3 := hTailStep (base + 6) hC2'
            (revSymsIter w (0 ∷ wl) m) (znth w m + 1) tw
            (encodeSymsIter w (lh w) (0 ∷ ql) (lh w - (m + 1))) 2 qR
            (word_bit_plus_one_lt3 hw hml) (by norm_num) hqR
          rw [ht3]
          have hsub' := encodeSymsIter_step_sub (tail := 0 ∷ ql) hml
          rw [hb2] at hsub'
          rw [← hsub']
          exact ih (le_of_lt hml) (0 ∷ tw) (sndIdx qR) (allBlank_adjoin htw) (allBlank_snd hqR))
      m
  obtain ⟨tw', qR', htw', hqR', hrun⟩ :=
    hLoop (lh w) (le_refl _) (0 ∷ tailW) (sndIdx qr) (allBlank_adjoin htW) (allBlank_snd hqr)
  refine ⟨tw', qR', htw', hqR', ?_⟩
  rw [show 4 * lh w + 3 = ((4 * lh w + 1) + 1) + 1 by rw [add_assoc, add_assoc]; norm_num,
    runOracle_succ_front, runOracle_succ_front]
  have s7 := installed_atom_step (OVal := OVal) (by omega) hAt7 param
    (pack (revSyms w (0 ∷ wl)) 0 tailW) (pack ql 0 qr) tr (by simp) (by simp)
  simp only [oExits1_0, Nat.cast_ofNat] at s7
  rw [s7, tm_ord_op7, allBlank_fst hqr]
  have s1 := installed_atom_step (OVal := OVal) (by omega) hAt1 param
    (pack (revSyms w (0 ∷ wl)) 0 tailW) (pack (0 ∷ ql) 0 (sndIdx qr)) tr (by simp) (by simp)
  simp only [oExits1_0, Nat.cast_one] at s1
  rw [s1, tm_ord_op1]
  rw [Arithmetic.sub_self, encodeSymsIter_zero] at hrun
  exact hrun

/-- `restoreSlotFromQ1` moves query tape left across one slot `w`, erasing the query tape back to
blank while restoring `revSyms w (0 ∷ wl)` onto the work tape in `4 * lh w + 3` transitions. -/
theorem restoreSlotFromQ1_execV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {p : OracleTapeMachine.Program}
    {base : Nat} {exits : Fin 1 → Nat} (hInst : OInstalled restoreSlotFromQ1 p base exits)
    (param wl w tailW ql qr tr : V) (hw : Word w) (htW : AllBlank tailW) (hqr : AllBlank qr) :
    ∃ tailW' qr' : V, AllBlank tailW' ∧ AllBlank qr' ∧
      runOracle OVal hO param ((Encodable.encode p : Nat) : V)
        ⟪pack (base : V) (pack wl 0 tailW) (pack (encodeSyms w (0 ∷ ql)) 0 qr), tr⟫ (4 * lh w + 3) =
        ⟪pack (exits 0 : V) (pack (revSyms w (0 ∷ wl)) 0 tailW') (pack ql 0 qr'), tr⟫ := by
  tm_fast_pa V
  have hAt2 : OInstalled (OBlock.atom 2) p base (oExits1 (base + 1)) :=
    hInst.seq_left (Or.inl (by decide))
  have hR1 := hInst.seq_right
  have hAt6 : OInstalled (OBlock.atom 6) p (base + 1) (oExits1 (base + 2)) :=
    hR1.seq_left (Or.inl (by decide))
  have hLp := (hR1.seq_right).loop_body (by decide)
  obtain ⟨hBrRaw, _, hC1Raw, hC2Raw⟩ :=
    hLp.seq3_parts (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
  have hBr : OInstalled (OBlock.branchQ 8 4 5) p (base + 2)
      (oExits3 (exits 0) (base + 3) (base + 6)) := hBrRaw
  have hC1' : OInstalled ((OBlock.atom 2).seq ((OBlock.atom 8).seq (OBlock.atom 6))) p
      (base + 3) (oExits1 (base + 2)) := hC1Raw.retarget
  have hC2' : OInstalled ((OBlock.atom 2).seq ((OBlock.atom 8).seq (OBlock.atom 6))) p
      (base + 6) (oExits1 (base + 2)) := hC2Raw.retarget
  set eV : V := ((Encodable.encode p : Nat) : V)
  set qL : Nat := base + 2
  have hTailStep : ∀ (bPos : Nat)
      (hB : OInstalled ((OBlock.atom 2).seq ((OBlock.atom 8).seq (OBlock.atom 6))) p bPos (oExits1 qL))
      (wL wH wR qL' qH' qR' : V), wH < 3 → qH' < 3 → AllBlank wR →
      runOracle OVal hO param eV ⟪pack (bPos : V) (pack wL wH wR) (pack qL' qH' qR'), tr⟫ 3 =
        ⟪pack (qL : V) (pack (wH ∷ wL) 0 (sndIdx wR))
          (pack (sndIdx qL') (fstIdx qL') (0 ∷ qR')), tr⟫ := by
    intro bPos hB wL wH wR qL' qH' qR' hwH hqH' hwR
    have h2 : OInstalled (OBlock.atom 2) p bPos (oExits1 (bPos + 1)) := hB.seq_left (Or.inl (by decide))
    have hR := hB.seq_right
    have h8 : OInstalled (OBlock.atom 8) p (bPos + 1) (oExits1 (bPos + 2)) := hR.seq_left (Or.inl (by decide))
    have h6 : OInstalled (OBlock.atom 6) p (bPos + 2) (oExits1 qL) := hR.seq_right
    rw [show (3 : V) = (0 + 1) + 1 + 1 by norm_num, runOracle_succ_front, runOracle_succ_front,
      runOracle_succ_front, runOracle_zero]
    have s2 := installed_atom_step (OVal := OVal) (by omega) h2 param (pack wL wH wR) (pack qL' qH' qR') tr
      (by simpa using hwH) (by simpa using hqH')
    simp only [oExits1_0, Nat.cast_ofNat] at s2
    rw [s2, tm_ord_op2, allBlank_fst hwR]
    have s8 := installed_atom_step (OVal := OVal) (by omega) h8 param
      (pack (wH ∷ wL) 0 (sndIdx wR)) (pack qL' qH' qR') tr (by simp) (by simpa using hqH')
    simp only [oExits1_0, Nat.cast_ofNat] at s8
    rw [s8, tm_ord_op8]
    have s6 := installed_atom_step (OVal := OVal) (by omega) h6 param
      (pack (wH ∷ wL) 0 (sndIdx wR)) (pack qL' 0 qR') tr (by simp) (by simp)
    simp only [oExits1_0, Nat.cast_ofNat] at s6
    rw [s6, tm_ord_op6]
  have hLoop : ∀ i : V, i ≤ lh w →
      ∃ tw' qR' : V, AllBlank tw' ∧ AllBlank qR' ∧
        runOracle OVal hO param eV
          ⟪pack (qL : V) (pack (0 ∷ wl) 0 (sndIdx tailW))
            (pack (sndIdx (encodeSyms w (0 ∷ ql))) (fstIdx (encodeSyms w (0 ∷ ql))) (0 ∷ qr)), tr⟫ (4 * i) =
          ⟪pack (qL : V) (pack (revSymsIter w (0 ∷ wl) i) 0 tw')
            (pack (sndIdx (encodeSymsIter w (lh w) (0 ∷ ql) (lh w - i)))
              (fstIdx (encodeSymsIter w (lh w) (0 ∷ ql) (lh w - i))) qR'), tr⟫ := by
    let zStart : V := ⟪pack (qL : V) (pack (0 ∷ wl) 0 (sndIdx tailW))
      (pack (sndIdx (encodeSyms w (0 ∷ ql))) (fstIdx (encodeSyms w (0 ∷ ql))) (0 ∷ qr)), tr⟫
    let φ : ArithmeticSemisentence 10 :=
      “i e param qL w wl0 ql0 tr zS lw. i ≤ lw →
        ∃ tw' qR' rv d enc sE fE wt qt cf z1,
          !allBlankDef tw' ∧ !allBlankDef qR' ∧
          !revSymsIterDef.val rv i w wl0 ∧ !subDef d lw i ∧
          !encodeSymsIterDef.val enc d w lw ql0 ∧ !sndIdxDef sE enc ∧ !fstIdxDef fE enc ∧
          !packDef wt rv 0 tw' ∧ !packDef qt sE fE qR' ∧ !packDef cf qL wt qt ∧ !pairDef z1 cf tr ∧
          !(runOracleBlueprint OValDef).resultDef z1 (4 * i) e param zS”
    intro i
    refine PNP.TFNPUniversalQ4.pa_ind_param φ
      ![eV, param, (qL : V), w, 0 ∷ wl, 0 ∷ ql, tr, zStart, lh w]
      (fun i => i ≤ lh w → ∃ tw' qR' : V, AllBlank tw' ∧ AllBlank qR' ∧
        runOracle OVal hO param eV zStart (4 * i) =
          ⟪pack (qL : V) (pack (revSymsIter w (0 ∷ wl) i) 0 tw')
            (pack (sndIdx (encodeSymsIter w (lh w) (0 ∷ ql) (lh w - i)))
              (fstIdx (encodeSymsIter w (lh w) (0 ∷ ql) (lh w - i))) qR'), tr⟫)
      (fun i => by
        tm_evalb_simp [φ, allBlankDef_eval, runOracleBlueprint_resultDef_eval hO,
          encodeSymsIterDef_eval, revSymsIterDef_eval, eq_comm])
      (fun _ => ⟨sndIdx tailW, 0 ∷ qr, allBlank_snd htW, allBlank_adjoin hqr, by
        simp [zStart, runOracle_zero, encodeSyms]⟩)
      (fun i ih hi => by
        have hil : i < lh w := Arithmetic.succ_le_iff_lt.mp hi
        obtain ⟨tw', qR', htw', hqR', hrun⟩ := ih (le_of_lt hil)
        refine ⟨sndIdx tw', 0 ∷ qR', allBlank_snd htw', allBlank_adjoin hqR', ?_⟩
        rw [mul_add, mul_one, runOracle_add, hrun, encodeSymsIter_step_sub hil,
          fstIdx_adjoin, sndIdx_adjoin, show (4 : V) = 3 + 1 by norm_num, runOracle_succ_front]
        have hbr := installed_branchQ_step (OVal := OVal) (by omega) (by omega) (by omega) hBr param
          (pack (revSymsIter w (0 ∷ wl) i) 0 tw')
          (pack (encodeSymsIter w (lh w) (0 ∷ ql) (lh w - (i + 1))) (znth w i + 1) qR') tr
          (by simp) (by simpa using word_bit_plus_one_lt3 hw hil)
        rcases word_bit_plus_one_cases hw hil with hb1 | hb2
        · have hs := hbr.2.1 (by simpa using hb1)
          simp only [oExits3_1, Nat.cast_ofNat] at hs
          rw [hs, tm_ord_op4]
          have ht3 := hTailStep (base + 3) hC1'
            (revSymsIter w (0 ∷ wl) i) 1 tw'
            (encodeSymsIter w (lh w) (0 ∷ ql) (lh w - (i + 1))) (znth w i + 1) qR'
            (by norm_num) (word_bit_plus_one_lt3 hw hil) htw'
          rw [ht3, revSymsIter_succ, hb1]
        · have hs := hbr.2.2 (by simpa using hb2)
          simp only [oExits3_2, Nat.cast_ofNat] at hs
          rw [hs, tm_ord_op5]
          have ht3 := hTailStep (base + 6) hC2'
            (revSymsIter w (0 ∷ wl) i) 2 tw'
            (encodeSymsIter w (lh w) (0 ∷ ql) (lh w - (i + 1))) (znth w i + 1) qR'
            (by norm_num) (word_bit_plus_one_lt3 hw hil) htw'
          rw [ht3, revSymsIter_succ, hb2])
      i
  obtain ⟨tw', qR', htw', hqR', hrun⟩ := hLoop (lh w) (le_refl _)
  rw [Arithmetic.sub_self, encodeSymsIter_zero, fstIdx_adjoin, sndIdx_adjoin] at hrun
  refine ⟨tw', qR', htw', hqR', ?_⟩
  rw [show 4 * lh w + 3 = (2 + 4 * lh w) + 1 by rw [show (3 : V) = 2 + 1 by norm_num]; ac_rfl,
    runOracle_succ,
    show 2 + 4 * lh w = (4 * lh w + 1) + 1 by rw [show (2 : V) = 1 + 1 by norm_num]; ac_rfl,
    runOracle_succ_front, runOracle_succ_front]
  have s2 := installed_atom_step (OVal := OVal) (by omega) hAt2 param
    (pack wl 0 tailW) (pack (encodeSyms w (0 ∷ ql)) 0 qr) tr (by simp) (by simp)
  simp only [oExits1_0, Nat.cast_ofNat] at s2
  rw [s2, tm_ord_op2, allBlank_fst htW]
  have s6 := installed_atom_step (OVal := OVal) (by omega) hAt6 param
    (pack (0 ∷ wl) 0 (sndIdx tailW)) (pack (encodeSyms w (0 ∷ ql)) 0 qr) tr
    (by simp) (by simp)
  simp only [oExits1_0, Nat.cast_ofNat] at s6
  rw [s6, tm_ord_op6, hrun]
  have hs := (installed_branchQ_step (OVal := OVal) (by omega) (by omega) (by omega) hBr param
    (pack (revSyms w (0 ∷ wl)) 0 tw') (pack ql 0 qR') tr (by simp) (by simp)).1 (by simp)
  simp only [oExits3_0, Nat.cast_ofNat] at hs
  rw [show revSymsIter w (0 ∷ wl) (lh w) = revSyms w (0 ∷ wl) from rfl, hs, tm_ord_op8]

/-- `queryWord1` copies word `w` onto the query tape, issues a physical oracle query (`op = 11`),
erases the query tape back to blank, rewinds the work tape, and branches to `exits 1` iff
`OVal param w = 1` (else `exits 0`) in `7 * lh w + 9` transitions. -/
theorem queryWord1_execV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {p : OracleTapeMachine.Program}
    {base : Nat} {exits : Fin 2 → Nat} (hInst : OInstalled queryWord1 p base exits)
    (param wl w tail ql qr tr : V) (hw : Word w) (hql : AllBlank ql) (hqr : AllBlank qr) :
    ∃ ql' qr' : V, AllBlank ql' ∧ AllBlank qr' ∧
      runOracle OVal hO param ((Encodable.encode p : Nat) : V)
        ⟪pack (base : V) (pack wl 0 (encodeSyms w (0 ∷ tail))) (pack ql 0 qr), tr⟫ (7 * lh w + 9) =
        ⟪pack (if OVal param w = 1 then (exits 1 : V) else (exits 0 : V))
          (pack wl 0 (encodeSyms w (0 ∷ tail))) (pack ql' 0 qr'), tr ⁀' w⟫ := by
  tm_fast_pa V
  have hCopyInst : OInstalled copyToQ p base (oExits1 (base + 6)) := hInst.seq_left (Or.inl (by decide))
  have hR1 := hInst.seq_right
  have hRewInst : OInstalled rewindQ p (base + 6) (oExits1 (base + 9)) := hR1.seq_left (Or.inl (by decide))
  have hR2 := hR1.seq_right
  obtain ⟨hQRaw, hBr0Raw, hBr1Raw⟩ := hR2.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
  have hQInst : OInstalled OBlock.query p (base + 9) (oExits2 (base + 10) (base + 14)) := hQRaw
  set eV : V := ((Encodable.encode p : Nat) : V)
  have hCopyRun : ∃ qr1 : V, AllBlank qr1 ∧
      runOracle OVal hO param eV
        ⟪pack (base : V) (pack wl 0 (encodeSyms w (0 ∷ tail))) (pack ql 0 qr), tr⟫ (3 * lh w + 2) =
        ⟪pack ((base + 6 : Nat) : V) (pack (revSyms w (0 ∷ wl)) 0 tail)
          (pack (revSyms w ql) 0 qr1), tr⟫ := by
    have hAt2 : OInstalled (OBlock.atom 2) p base (oExits1 (base + 1)) :=
      hCopyInst.seq_left (Or.inl (by decide))
    have hLp := (hCopyInst.seq_right).loop_body (by decide)
    obtain ⟨hBrRaw, _, hC1Raw, hC2Raw⟩ :=
      hLp.seq3_parts (Or.inl (by decide)) (Or.inl (by decide)) (Or.inl (by decide))
    have hBr : OInstalled (OBlock.branchW 3 9 10) p (base + 1)
        (oExits3 (base + 6) (base + 2) (base + 4)) := hBrRaw
    have hC1' : OInstalled ((OBlock.atom 7).seq (OBlock.atom 2)) p
        (base + 2) (oExits1 (base + 1)) := hC1Raw.retarget
    have hC2' : OInstalled ((OBlock.atom 7).seq (OBlock.atom 2)) p
        (base + 4) (oExits1 (base + 1)) := hC2Raw.retarget
    set qL : Nat := base + 1
    have hPair2 : ∀ (bPos : Nat) (hB : OInstalled ((OBlock.atom 7).seq (OBlock.atom 2)) p bPos (oExits1 qL))
        (wL wH wR qL' qH' qR' : V), wH < 3 → qH' < 3 → AllBlank qR' →
        runOracle OVal hO param eV ⟪pack (bPos : V) (pack wL wH wR) (pack qL' qH' qR'), tr⟫ 2 =
          ⟪pack (qL : V) (pack (wH ∷ wL) (fstIdx wR) (sndIdx wR))
            (pack (qH' ∷ qL') 0 (sndIdx qR')), tr⟫ := by
      intro bPos hB wL wH wR qL' qH' qR' hwH hqH' hqR'
      have h7 : OInstalled (OBlock.atom 7) p bPos (oExits1 (bPos + 1)) := hB.seq_left (Or.inl (by decide))
      have h2 : OInstalled (OBlock.atom 2) p (bPos + 1) (oExits1 qL) := hB.seq_right
      rw [runOracle_two]
      have s7 := installed_atom_step (OVal := OVal) (by omega) h7 param (pack wL wH wR) (pack qL' qH' qR') tr
        (by simpa using hwH) (by simpa using hqH')
      simp only [oExits1_0, Nat.cast_ofNat] at s7
      rw [s7, tm_ord_op7, allBlank_fst hqR']
      have s2 := installed_atom_step (OVal := OVal) (by omega) h2 param (pack wL wH wR)
        (pack (qH' ∷ qL') 0 (sndIdx qR')) tr (by simpa using hwH) (by simp)
      simp only [oExits1_0, Nat.cast_ofNat] at s2
      rw [s2, tm_ord_op2]
    have hLoop : ∀ i : V, i ≤ lh w → ∃ qr' : V, AllBlank qr' ∧
        runOracle OVal hO param eV
          ⟪pack (qL : V) (pack (0 ∷ wl) (fstIdx (encodeSyms w (0 ∷ tail)))
            (sndIdx (encodeSyms w (0 ∷ tail)))) (pack ql 0 qr), tr⟫ (3 * i) =
          ⟪pack (qL : V) (pack (revSymsIter w (0 ∷ wl) i)
            (fstIdx (encodeSymsIter w (lh w) (0 ∷ tail) (lh w - i)))
            (sndIdx (encodeSymsIter w (lh w) (0 ∷ tail) (lh w - i))))
            (pack (revSymsIter w ql i) 0 qr'), tr⟫ := by
      let zStart : V := ⟪pack (qL : V) (pack (0 ∷ wl) (fstIdx (encodeSyms w (0 ∷ tail)))
        (sndIdx (encodeSyms w (0 ∷ tail)))) (pack ql 0 qr), tr⟫
      let φ : ArithmeticSemisentence 11 :=
        “i e param qL w wl0 t0 ql tr zS lw. i ≤ lw →
          ∃ qr' rvw rvq d enc fh sh wt qt cf z1,
            !allBlankDef qr' ∧
            !revSymsIterDef.val rvw i w wl0 ∧ !revSymsIterDef.val rvq i w ql ∧
            !subDef d lw i ∧ !encodeSymsIterDef.val enc d w lw t0 ∧
            !fstIdxDef fh enc ∧ !sndIdxDef sh enc ∧ !packDef wt rvw fh sh ∧ !packDef qt rvq 0 qr' ∧
            !packDef cf qL wt qt ∧ !pairDef z1 cf tr ∧
            !(runOracleBlueprint OValDef).resultDef z1 (3 * i) e param zS”
      intro i
      refine PNP.TFNPUniversalQ4.pa_ind_param φ
        ![eV, param, (qL : V), w, 0 ∷ wl, 0 ∷ tail, ql, tr, zStart, lh w]
        (fun i => i ≤ lh w → ∃ qr' : V, AllBlank qr' ∧
          runOracle OVal hO param eV zStart (3 * i) =
            ⟪pack (qL : V) (pack (revSymsIter w (0 ∷ wl) i)
              (fstIdx (encodeSymsIter w (lh w) (0 ∷ tail) (lh w - i)))
              (sndIdx (encodeSymsIter w (lh w) (0 ∷ tail) (lh w - i))))
              (pack (revSymsIter w ql i) 0 qr'), tr⟫)
        (fun i => by
          tm_evalb_simp [φ, allBlankDef_eval, runOracleBlueprint_resultDef_eval hO,
            encodeSymsIterDef_eval, revSymsIterDef_eval, eq_comm])
        (fun _ => ⟨qr, hqr, by simp [zStart, runOracle_zero, encodeSyms]⟩)
        (fun i ih hi => by
          have hil : i < lh w := Arithmetic.succ_le_iff_lt.mp hi
          obtain ⟨qr', hqr', hrun⟩ := ih (le_of_lt hil)
          refine ⟨sndIdx qr', allBlank_snd hqr', ?_⟩
          rw [mul_add, mul_one, runOracle_add, hrun, encodeSymsIter_step_sub hil,
            fstIdx_adjoin, sndIdx_adjoin, show (3 : V) = 2 + 1 by norm_num, runOracle_succ_front]
          have hbr := installed_branchW_step (OVal := OVal) (by omega) (by omega) (by omega) hBr param
            (pack (revSymsIter w (0 ∷ wl) i) (znth w i + 1)
              (encodeSymsIter w (lh w) (0 ∷ tail) (lh w - (i + 1))))
            (pack (revSymsIter w ql i) 0 qr') tr
            (by simpa using word_bit_plus_one_lt3 hw hil) (by simp)
          rcases word_bit_plus_one_cases hw hil with hb1 | hb2
          · have hs := hbr.2.1 (by simpa using hb1)
            simp only [oExits3_1, Nat.cast_ofNat] at hs
            rw [hs, tm_ord_op9]
            have hp2 := hPair2 (base + 2) hC1'
              (revSymsIter w (0 ∷ wl) i) (znth w i + 1)
              (encodeSymsIter w (lh w) (0 ∷ tail) (lh w - (i + 1)))
              (revSymsIter w ql i) 1 qr' (word_bit_plus_one_lt3 hw hil) (by norm_num) hqr'
            rw [hp2, revSymsIter_succ, revSymsIter_succ, hb1]
          · have hs := hbr.2.2 (by simpa using hb2)
            simp only [oExits3_2, Nat.cast_ofNat] at hs
            rw [hs, tm_ord_op10]
            have hp2 := hPair2 (base + 4) hC2'
              (revSymsIter w (0 ∷ wl) i) (znth w i + 1)
              (encodeSymsIter w (lh w) (0 ∷ tail) (lh w - (i + 1)))
              (revSymsIter w ql i) 2 qr' (word_bit_plus_one_lt3 hw hil) (by norm_num) hqr'
            rw [hp2, revSymsIter_succ, revSymsIter_succ, hb2])
        i
    obtain ⟨qr1, hqr1, hrun⟩ := hLoop (lh w) (le_refl _)
    rw [Arithmetic.sub_self, encodeSymsIter_zero, fstIdx_adjoin, sndIdx_adjoin] at hrun
    refine ⟨qr1, hqr1, ?_⟩
    rw [show 3 * lh w + 2 = (1 + 3 * lh w) + 1 by rw [show (2 : V) = 1 + 1 by norm_num]; ac_rfl,
      runOracle_succ, add_comm (1 : V) (3 * lh w), runOracle_succ_front]
    have s2 := installed_atom_step (OVal := OVal) (by omega) hAt2 param
      (pack wl 0 (encodeSyms w (0 ∷ tail))) (pack ql 0 qr) tr (by simp) (by simp)
    simp only [oExits1_0, Nat.cast_ofNat] at s2
    rw [s2, tm_ord_op2, hrun]
    have hs := (installed_branchW_step (OVal := OVal) (by omega) (by omega) (by omega) hBr param
      (pack (revSyms w (0 ∷ wl)) 0 tail) (pack (revSyms w ql) 0 qr1) tr
      (by simp) (by simp)).1 (by simp)
    simp only [oExits3_0, Nat.cast_ofNat] at hs
    rw [show revSymsIter w (0 ∷ wl) (lh w) = revSyms w (0 ∷ wl) from rfl,
      show revSymsIter w ql (lh w) = revSyms w ql from rfl, hs, tm_ord_op3]
  obtain ⟨qr1, hqr1, hCopyEq⟩ := hCopyRun
  have hRewRun :
      runOracle OVal hO param eV
        ⟪pack ((base + 6 : Nat) : V) (pack (revSyms w (0 ∷ wl)) 0 tail) (pack (revSyms w ql) 0 qr1), tr⟫ (lh w + 3) =
        ⟪pack ((base + 9 : Nat) : V) (pack (revSyms w (0 ∷ wl)) 0 tail)
          (pack (0 ∷ sndIdx ql) (fstIdx (encodeSyms w (0 ∷ qr1)))
            (sndIdx (encodeSyms w (0 ∷ qr1)))), tr⟫ := by
    have hAt6 : OInstalled (OBlock.atom 6) p (base + 6) (oExits1 (base + 7)) :=
      hRewInst.seq_left (Or.inl (by decide))
    have hRR := hRewInst.seq_right
    have hLp : OInstalled (OBlock.branchQ0 8 6) p (base + 7) (oExits2 (base + 8) (base + 7)) :=
      (hRR.seq_left (Or.inl (by decide))).loop_body (by decide)
    have hAt7 : OInstalled (OBlock.atom 7) p (base + 8) (oExits1 (base + 9)) := hRR.seq_right
    set qL : Nat := base + 7
    set q7 : Nat := base + 8
    have hLoop : ∀ m : V, m ≤ lh w →
        runOracle OVal hO param eV
          ⟪pack (qL : V) (pack (revSyms w (0 ∷ wl)) 0 tail)
            (pack (sndIdx (revSymsIter w ql m)) (fstIdx (revSymsIter w ql m))
              (encodeSymsIter w (lh w) (0 ∷ qr1) (lh w - m))), tr⟫ (m + 1) =
          ⟪pack (q7 : V) (pack (revSyms w (0 ∷ wl)) 0 tail)
            (pack (sndIdx ql) 0 (encodeSyms w (0 ∷ qr1))), tr⟫ := by
      let wtF : V := pack (revSyms w (0 ∷ wl)) 0 tail
      let zEnd : V := ⟪pack (q7 : V) wtF (pack (sndIdx ql) 0 (encodeSyms w (0 ∷ qr1))), tr⟫
      let φ' : ArithmeticSemisentence 11 :=
        “m e param qL w wtF ql qr0 tr zE lw. m ≤ lw →
          ∀ rv sRv fRv d enc qt cf z0 res,
            !revSymsIterDef.val rv m w ql → !sndIdxDef sRv rv → !fstIdxDef fRv rv →
            !subDef d lw m → !encodeSymsIterDef.val enc d w lw qr0 →
            !packDef qt sRv fRv enc → !packDef cf qL wtF qt → !pairDef z0 cf tr →
            !(runOracleBlueprint OValDef).resultDef res (m + 1) e param z0 → res = zE”
      intro m
      refine PNP.TFNPUniversalQ4.pa_ind_param φ'
        ![eV, param, (qL : V), w, wtF, ql, 0 ∷ qr1, tr, zEnd, lh w]
        (fun m => m ≤ lh w →
          runOracle OVal hO param eV
            ⟪pack (qL : V) wtF
              (pack (sndIdx (revSymsIter w ql m)) (fstIdx (revSymsIter w ql m))
                (encodeSymsIter w (lh w) (0 ∷ qr1) (lh w - m))), tr⟫ (m + 1) = zEnd)
        (fun m => by
          tm_evalb_simp [φ', runOracleBlueprint_resultDef_eval hO, encodeSymsIterDef_eval,
            revSymsIterDef_eval]
          constructor
          · rintro h hm _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl; exact h hm
          · intro h hm; exact h hm _ _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl rfl)
        (fun _ => by
          rw [zero_add, show (1 : V) = 0 + 1 by simp, runOracle_succ_front, runOracle_zero,
            revSymsIter_zero, allBlank_fst hql, Arithmetic.sub_zero]
          have hs := (installed_branchQ0_step (OVal := OVal) (by omega) (by omega) hLp param
            wtF (pack (sndIdx ql) 0 (encodeSyms w (0 ∷ qr1))) tr (by simp [wtF]) (by simp)).1 (by simp)
          simp only [oExits2_0, Nat.cast_ofNat] at hs
          rw [show encodeSymsIter w (lh w) (0 ∷ qr1) (lh w) = encodeSyms w (0 ∷ qr1) from rfl,
            hs, tm_ord_op8])
        (fun m ih hm => by
          have hml : m < lh w := Arithmetic.succ_le_iff_lt.mp hm
          rw [runOracle_succ_front, revSymsIter_succ, fstIdx_adjoin, sndIdx_adjoin]
          have hs := (installed_branchQ0_step (OVal := OVal) (by omega) (by omega) hLp param
            wtF (pack (revSymsIter w ql m) (znth w m + 1)
              (encodeSymsIter w (lh w) (0 ∷ qr1) (lh w - (m + 1)))) tr
            (by simp [wtF]) (by simpa using word_bit_plus_one_lt3 hw hml)).2
            (by simpa using word_bit_plus_one_cases hw hml)
          simp only [oExits2_1, Nat.cast_ofNat] at hs
          rw [hs, tm_ord_op6, ← encodeSymsIter_step_sub hml]
          exact ih (le_of_lt hml))
        m
    rw [show lh w + 3 = (1 + (lh w + 1)) + 1 by rw [show (3 : V) = 1 + 1 + 1 by norm_num]; ac_rfl,
      runOracle_succ, add_comm (1 : V) (lh w + 1), runOracle_succ_front]
    have s6 := installed_atom_step (OVal := OVal) (by omega) hAt6 param
      (pack (revSyms w (0 ∷ wl)) 0 tail) (pack (revSyms w ql) 0 qr1) tr (by simp) (by simp)
    simp only [oExits1_0, Nat.cast_ofNat] at s6
    rw [s6, tm_ord_op6]
    have hEnd := hLoop (lh w) (le_refl _)
    rw [Arithmetic.sub_self, encodeSymsIter_zero] at hEnd
    rw [show revSyms w ql = revSymsIter w ql (lh w) from rfl, hEnd]
    have s7 := installed_atom_step (OVal := OVal) (by omega) hAt7 param
      (pack (revSyms w (0 ∷ wl)) 0 tail) (pack (sndIdx ql) 0 (encodeSyms w (0 ∷ qr1))) tr
      (by simp) (by simp)
    simp only [oExits1_0, Nat.cast_ofNat] at s7
    rw [s7, tm_ord_op7]
  have hEraseRun : ∀ (bPos bOut : Nat) (hE : OInstalled eraseQ p bPos (oExits1 bOut)) (tr' : V),
      ∃ ql' : V, AllBlank ql' ∧
        runOracle OVal hO param eV
          ⟪pack (bPos : V) (pack (revSyms w (0 ∷ wl)) 0 tail)
            (pack (0 ∷ sndIdx ql) (fstIdx (encodeSyms w (0 ∷ qr1)))
              (sndIdx (encodeSyms w (0 ∷ qr1)))), tr'⟫ (2 * lh w + 1) =
          ⟪pack (bOut : V) (pack (revSyms w (0 ∷ wl)) 0 tail) (pack ql' 0 qr1), tr'⟫ := by
    intro bPos bOut hE tr'
    have hLp := hE.loop_body (by decide)
    obtain ⟨hBrRaw, _, hC1Raw⟩ := hLp.seq2_parts (Or.inl (by decide)) (Or.inl (by decide))
    have hBr : OInstalled (OBlock.branchQ0 8 8) p bPos (oExits2 bOut (bPos + 1)) := hBrRaw
    have hAt7 : OInstalled (OBlock.atom 7) p (bPos + 1) (oExits1 bPos) := hC1Raw.retarget
    let wtF : V := pack (revSyms w (0 ∷ wl)) 0 tail
    have hLoop : ∀ i : V, i ≤ lh w → ∃ ql' : V, AllBlank ql' ∧
        runOracle OVal hO param eV
          ⟪pack (bPos : V) wtF
            (pack (0 ∷ sndIdx ql) (fstIdx (encodeSyms w (0 ∷ qr1)))
              (sndIdx (encodeSyms w (0 ∷ qr1)))), tr'⟫ (2 * i) =
          ⟪pack (bPos : V) wtF
            (pack ql' (fstIdx (encodeSymsIter w (lh w) (0 ∷ qr1) (lh w - i)))
              (sndIdx (encodeSymsIter w (lh w) (0 ∷ qr1) (lh w - i)))), tr'⟫ := by
      let zStart : V := ⟪pack (bPos : V) wtF
        (pack (0 ∷ sndIdx ql) (fstIdx (encodeSyms w (0 ∷ qr1)))
          (sndIdx (encodeSyms w (0 ∷ qr1)))), tr'⟫
      let φ : ArithmeticSemisentence 10 :=
        “i e param bPos w wtF qr0 tr' zS lw. i ≤ lw →
          ∃ ql' d enc fh sh qt cf z1,
            !allBlankDef ql' ∧
            !subDef d lw i ∧ !encodeSymsIterDef.val enc d w lw qr0 ∧
            !fstIdxDef fh enc ∧ !sndIdxDef sh enc ∧ !packDef qt ql' fh sh ∧
            !packDef cf bPos wtF qt ∧ !pairDef z1 cf tr' ∧
            !(runOracleBlueprint OValDef).resultDef z1 (2 * i) e param zS”
      intro i
      refine PNP.TFNPUniversalQ4.pa_ind_param φ
        ![eV, param, (bPos : V), w, wtF, 0 ∷ qr1, tr', zStart, lh w]
        (fun i => i ≤ lh w → ∃ ql' : V, AllBlank ql' ∧
          runOracle OVal hO param eV zStart (2 * i) =
            ⟪pack (bPos : V) wtF
              (pack ql' (fstIdx (encodeSymsIter w (lh w) (0 ∷ qr1) (lh w - i)))
                (sndIdx (encodeSymsIter w (lh w) (0 ∷ qr1) (lh w - i)))), tr'⟫)
        (fun i => by
          tm_evalb_simp [φ, allBlankDef_eval, runOracleBlueprint_resultDef_eval hO,
            encodeSymsIterDef_eval, eq_comm])
        (fun _ => ⟨0 ∷ sndIdx ql, allBlank_adjoin (allBlank_snd hql), by simp [zStart, runOracle_zero, encodeSyms]⟩)
        (fun i ih hi => by
          have hil : i < lh w := Arithmetic.succ_le_iff_lt.mp hi
          obtain ⟨ql', hql', hrun⟩ := ih (le_of_lt hil)
          refine ⟨0 ∷ ql', allBlank_adjoin hql', ?_⟩
          rw [mul_add, mul_one, runOracle_add, hrun, encodeSymsIter_step_sub hil,
            fstIdx_adjoin, sndIdx_adjoin, runOracle_two]
          have hs := (installed_branchQ0_step (OVal := OVal) (by omega) (by omega) hBr param
            wtF (pack ql' (znth w i + 1) (encodeSymsIter w (lh w) (0 ∷ qr1) (lh w - (i + 1)))) tr'
            (by simp [wtF]) (by simpa using word_bit_plus_one_lt3 hw hil)).2
            (by simpa using word_bit_plus_one_cases hw hil)
          simp only [oExits2_1, Nat.cast_ofNat] at hs
          rw [hs, tm_ord_op8]
          have s7 := installed_atom_step (OVal := OVal) (by omega) hAt7 param
            wtF (pack ql' 0 (encodeSymsIter w (lh w) (0 ∷ qr1) (lh w - (i + 1)))) tr'
            (by simp [wtF]) (by simp)
          simp only [oExits1_0, Nat.cast_ofNat] at s7
          rw [s7, tm_ord_op7])
        i
    obtain ⟨ql', hql', hrun⟩ := hLoop (lh w) (le_refl _)
    rw [Arithmetic.sub_self, encodeSymsIter_zero, fstIdx_adjoin, sndIdx_adjoin] at hrun
    refine ⟨ql', hql', ?_⟩
    rw [runOracle_succ, hrun]
    have hs := (installed_branchQ0_step (OVal := OVal) (by omega) (by omega) hBr param
      wtF (pack ql' 0 qr1) tr' (by simp [wtF]) (by simp)).1 (by simp)
    simp only [oExits2_0, Nat.cast_ofNat] at hs
    rw [hs, tm_ord_op8]
  have hQword : queryWordHFS (fstIdx (encodeSyms w (0 ∷ qr1))) (sndIdx (encodeSyms w (0 ∷ qr1))) = w :=
    queryWordHFS_encodeSyms hw (fstIdx_adjoin 0 qr1)
  have hqH_lt3 : fstIdx (encodeSyms w (0 ∷ qr1)) < 3 := by
    rcases zero_or_succ (lh w) with hl0 | ⟨m, hm⟩
    · have hw0 : w = 0 := by
        have := sliceWord_self hw.1; rw [hl0, sliceWord_zero] at this; exact this.symm
      subst hw0; simp
    · have h0lt : (0 : V) < lh w := by rw [hm]; exact lt_of_le_of_lt (Arithmetic.zero_le _) (lt_add_one _)
      have hstep := encodeSymsIter_step_sub (tail := 0 ∷ qr1) h0lt
      rw [Arithmetic.sub_zero] at hstep
      unfold encodeSyms; rw [hstep, fstIdx_adjoin]
      exact word_bit_plus_one_lt3 hw h0lt
  have hQStep := installed_query_step (OVal := OVal) hQInst param
    (pack (revSyms w (0 ∷ wl)) 0 tail)
    (pack (0 ∷ sndIdx ql) (fstIdx (encodeSyms w (0 ∷ qr1))) (sndIdx (encodeSyms w (0 ∷ qr1)))) tr
    (by simp) (by simpa using hqH_lt3)
  simp only [coefficient_pack, exponent_pack, hQword, oExits2_0, oExits2_1] at hQStep
  have hSum : 7 * lh w + 9 =
      ((((3 * lh w + 2) + (lh w + 3)) + 1) + (2 * lh w + 1)) + (lh w + 2) := by
    have h7 : (7 : V) = 3 + 1 + 2 + 1 := by norm_num
    rw [h7, add_mul, add_mul, add_mul, one_mul]
    calc 3 * lh w + lh w + 2 * lh w + lh w + 9
        = 3 * lh w + lh w + 2 * lh w + lh w + (2 + 3 + 1 + 1 + 2) := by norm_num
      _ = ((((3 * lh w + 2) + (lh w + 3)) + 1) + (2 * lh w + 1)) + (lh w + 2) := by ac_rfl
  have hPhase3 :
      runOracle OVal hO param eV
        ⟪pack (base : V) (pack wl 0 (encodeSyms w (0 ∷ tail))) (pack ql 0 qr), tr⟫
        (((3 * lh w + 2) + (lh w + 3)) + 1) =
      ⟪pack (if OVal param w = 1 then ((base + 14 : Nat) : V) else ((base + 10 : Nat) : V))
        (pack (revSyms w (0 ∷ wl)) 0 tail)
        (pack (0 ∷ sndIdx ql) (fstIdx (encodeSyms w (0 ∷ qr1)))
          (sndIdx (encodeSyms w (0 ∷ qr1)))), tr ⁀' w⟫ := by
    rw [runOracle_succ, runOracle_add, hCopyEq, hRewRun]
    exact hQStep
  by_cases hAns : OVal param w = 1
  · have hE1 : OInstalled eraseQ p (base + 14) (oExits1 (base + 16)) := hBr1Raw.seq_left (Or.inl (by decide))
    have hL1 : OInstalled skipLeft1 p (base + 16) (oExits1 (exits 1)) := (hBr1Raw.seq_right).retarget
    obtain ⟨ql', hql', hEr⟩ := hEraseRun (base + 14) (base + 16) hE1 (tr ⁀' w)
    refine ⟨ql', qr1, hql', hqr1, ?_⟩
    rw [hSum, runOracle_add _ _ _ _ _ ((((3 * lh w + 2) + (lh w + 3)) + 1) + (2 * lh w + 1)),
      runOracle_add _ _ _ _ _ (((3 * lh w + 2) + (lh w + 3)) + 1), hPhase3]
    simp only [hAns, ↓reduceIte]
    rw [hEr]
    have hSL := skipLeft1_execV hO hL1 param wl w tail (pack ql' 0 qr1) (tr ⁀' w) hw (by simp)
    simpa only [oExits1_0] using hSL
  · have hE0 : OInstalled eraseQ p (base + 10) (oExits1 (base + 12)) := hBr0Raw.seq_left (Or.inl (by decide))
    have hL0 : OInstalled skipLeft1 p (base + 12) (oExits1 (exits 0)) := (hBr0Raw.seq_right).retarget
    obtain ⟨ql', hql', hEr⟩ := hEraseRun (base + 10) (base + 12) hE0 (tr ⁀' w)
    refine ⟨ql', qr1, hql', hqr1, ?_⟩
    rw [hSum, runOracle_add _ _ _ _ _ ((((3 * lh w + 2) + (lh w + 3)) + 1) + (2 * lh w + 1)),
      runOracle_add _ _ _ _ _ (((3 * lh w + 2) + (lh w + 3)) + 1), hPhase3]
    simp only [hAns, ↓reduceIte]
    rw [hEr]
    have hSL := skipLeft1_execV hO hL0 param wl w tail (pack ql' 0 qr1) (tr ⁀' w) hw (by simp)
    simpa only [oExits1_0] using hSL

end PrimitivesPeano

end PrimitivesEvalV
end OBlockInfra


end PNP.PhysicalTMPrimitives
