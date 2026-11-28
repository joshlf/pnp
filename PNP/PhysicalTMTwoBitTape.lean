/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PhysicalTMWordLib

/-!
# Two-Bit Simulated Tape Operations & Unary List Library for Physical `OracleTapeMachine`

This module extends `PNP.PhysicalTMWordLib` with the two-bit ternary tape stack encoding and
unary cons-list primitives needed to build the universal two-tape `OracleTapeMachine` simulator
in `PNP.PhysicalTMUniversalLevin`.

## Architecture

1. **Two-Bit Tape Stack Encoding (`enc2Tape`, `enc2Head`):**
   - Exact two-bit stack encoding (`0 ↦ 00`, `1 ↦ 01`, `2 ↦ 10`) matching
     `ArithmeticOracleCore.stepOracleVal` on the nose (`enc2Tape_adjoin`, `enc2Tape_word_and_lh`).
2. **Unary Cons-List Operations (`wUnaryLen`, `wUnaryNth`, `wPoly`):**
   - Polynomial-step `WordVM` programs for cons-list length and `idx`-th element lookup over
     coded machine transition tables, bounded uniformly by the cubic envelope `wPoly`.
3. **Two-Bit Simulated Tape Primitives (`wPush2`, `wBranch2Head`, `wPop2ToHead`,
   `wMoveHeadToStack`, `wSimTapeOp`, `wExtractFromEnc2`, `wInitWorkTape`):**
   - Exact physical `WordVM` implementations of `ArithmeticExecution.action`,
     `ArithmeticInput.input` work-tape initialization, and `queryWordHFS` extraction.

**Scope boundary:** All theorems are verified inside Lean 4 using only the standard axioms
`[propext, Quot.sound, Classical.choice]`, operating strictly on physical two-tape
`OracleTapeMachine` semantics (`WRunV`, `execOracle`).
-/

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PhysicalTMTwoBitTape

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.OracleTapeMachine PNP.HFSWordTable PNP.WordNormalization
open PNP.ArithmeticCoding PNP.ArithmeticMachine PNP.ArithmeticInput
open PNP.ArithmeticEvaluator PNP.ArithmeticPowerLaws PNP.ArithmeticOracleCore
open PNP.ArithmeticCircuitClosure hiding revWord
open PNP.ArithmeticOracleSchedule PNP.BitLengthTFNPBridge
open PNP.TFNPUniversalQ4 (pa_ind_param)
open PNP.PhysicalTMPrimitives PNP.PhysicalTMWordVM PNP.PhysicalTMWordLib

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

/-! ## Section 2B: Two-Bit Tape Encoding & `WordVM` Arithmetic/Unranking Library -/

section Section2BEnc2
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Primitive-recursive blueprint for two-bit stack encoding of a symbol cons-list `s` (`len s` steps):
`0 ↦ 00`, `1 ↦ 01`, `2 ↦ 10`, pushed from tail to head so popping 2 bits from the top reads `fstIdx s`. -/
def enc2TapeBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “z s. z = 0”
  succ := .mkSigma “u z i s. ∃ l idx sym z1, !lenDef l s ∧ !subDef idx l (i + 1) ∧
    !nthDef sym s idx ∧
    ((sym = 2 ∧ !seqConsDef z1 z 1 ∧ !seqConsDef u z1 0) ∨
     (sym = 1 ∧ !seqConsDef z1 z 0 ∧ !seqConsDef u z1 1) ∨
     (sym ≠ 1 ∧ sym ≠ 2 ∧ !seqConsDef z1 z 0 ∧ !seqConsDef u z1 0))”

/-- Two-bit append step for a single ternary tape symbol `sym ∈ {0, 1, 2}`. -/
noncomputable def push2Sym (z sym : V) : V :=
  if sym = 2 then (z ⁀' 1) ⁀' 0 else if sym = 1 then (z ⁀' 0) ⁀' 1 else (z ⁀' 0) ⁀' 0

/-- `PR.Construction` realizing `enc2TapeBlueprint` in any `𝗜𝚺₁` model `V`. -/
noncomputable def enc2TapeConstruction : PR.Construction V enc2TapeBlueprint where
  zero _ := 0
  succ v i z := push2Sym z (v 0).[len (v 0) - (i + 1)]
  zero_defined := .mk fun _ => by simp [enc2TapeBlueprint]
  succ_defined := .mk fun v => by
    ul_evalb_simp [enc2TapeBlueprint, push2Sym]
    by_cases h2 : (v 3).[len (v 3) - (v 2 + 1)] = 2
    · have h21 : (2 : V) ≠ 1 := by norm_num
      simp [h2, h21]
    · by_cases h1 : (v 3).[len (v 3) - (v 2 + 1)] = 1 <;> simp [h2, h1]

/-- Partial two-bit stack encoding of the trailing `k` symbols of cons-list `s`. -/
noncomputable def enc2TapeIter (s k : V) : V := enc2TapeConstruction.result ![s] k

/-- Exact two-bit stack encoding of a cons-list `s` of tape symbols `{0, 1, 2}`:
`enc2Tape 0 = 0` and `enc2Tape (a ∷ s) = push2Sym (enc2Tape s) a`. -/
noncomputable def enc2Tape (s : V) : V := enc2TapeIter s (len s)

/-- `𝚺ᴬ₁` graph formula for `enc2TapeIter` (`(out, k, s)`). -/
def enc2TapeIterDef : 𝚺ᴬ₁.Semisentence 3 := enc2TapeBlueprint.resultDef

/-- `𝚺ᴬ₁` graph formula for `enc2Tape`. -/
def enc2TapeDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma “w s. ∃ l, !lenDef l s ∧ !enc2TapeIterDef.val w l s”

/-- Graph correspondence for `enc2TapeIterDef`. -/
@[simp] theorem enc2TapeIterDef_eval (w k s : V) :
    enc2TapeIterDef.val.Evalb ![w, k, s] ↔ w = enc2TapeIter s k := by
  have hv : (fun _ : Fin 1 => s) = ![s] := funext fun j => j.cases rfl fun j => Fin.elim0 j
  simpa [enc2TapeIterDef, enc2TapeIter, hv] using enc2TapeConstruction.result_defined_iff ![w, k, s]

/-- Argument-reordered `𝚺ᴬ₁` graph formula for `enc2TapeIter` (`(out, s, k)`). -/
def enc2TapeIterOrderedDef : 𝚺ᴬ₁.Semisentence 3 := enc2TapeIterDef.rew (Rew.subst ![#0, #2, #1])

instance enc2TapeIter_defined : 𝚺ᴬ₁-Function₂[V] (fun k s => enc2TapeIter s k) via enc2TapeIterDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_three v]; exact enc2TapeIterDef_eval _ _ _
instance enc2TapeIter_definable : 𝚺ᴬ₁-Function₂[V] (fun k s => enc2TapeIter s k) := enc2TapeIter_defined.to_definable
instance enc2TapeIter_ord_defined : 𝚺ᴬ₁-Function₂[V] enc2TapeIter via enc2TapeIterOrderedDef :=
  .mk fun _ => by simp [enc2TapeIterOrderedDef]
instance enc2TapeIter_ord_definable : 𝚺ᴬ₁-Function₂[V] enc2TapeIter := enc2TapeIter_ord_defined.to_definable

/-- Step law for `enc2TapeIter`. -/
@[simp] theorem enc2TapeIter_succ (s k : V) :
    enc2TapeIter s (k + 1) = push2Sym (enc2TapeIter s k) s.[len s - (k + 1)] :=
  enc2TapeConstruction.result_succ ![s] k

/-- Graph correspondence for `enc2TapeDef`. -/
@[simp] theorem enc2TapeDef_eval (w s : V) : enc2TapeDef.val.Evalb ![w, s] ↔ w = enc2Tape s := by
  ul_evalb_simp [enc2TapeDef, enc2Tape]

/-- `enc2Tape 0 = 0`. -/
@[simp] theorem enc2Tape_zero : enc2Tape (0 : V) = 0 := by
  simp [enc2Tape, enc2TapeIter, enc2TapeConstruction]

/-- Exact cons law for `enc2Tape`: prepending symbol `a` pushes its 2-bit encoding onto the stack. -/
theorem enc2Tape_adjoin (a s : V) : enc2Tape (a ∷ s) = push2Sym (enc2Tape s) a := by
  ul_fast_is1 V
  have hEq : ∀ k : V, k ≤ len s → enc2TapeIter (a ∷ s) k = enc2TapeIter s k := by
    intro k; induction k using ISigma1.pi1_succ_induction
    · definability
    case zero => intro _; simp [enc2TapeIter, enc2TapeConstruction]
    case succ k ih =>
      intro hk
      have hlt : k < len s := lt_of_lt_of_le (lt_add_one k) hk
      have hsub : len (a ∷ s) - (k + 1) = (len s - (k + 1)) + 1 := by
        rw [len_adjoin]
        have h1 : (len s - (k + 1)) + (k + 1) = len s := sub_add_self_of_le hk
        have h2 : ((len s - (k + 1)) + 1) + (k + 1) = len s + 1 := by
          calc ((len s - (k + 1)) + 1) + (k + 1) = ((len s - (k + 1)) + (k + 1)) + 1 := by ac_rfl
            _ = len s + 1 := by rw [h1]
        have h3 := sub_add_self_of_le (le_trans hk le_self_add : k + 1 ≤ len s + 1)
        exact (add_left_inj (k + 1)).mp (h3.trans h2.symm)
      rw [enc2TapeIter_succ, enc2TapeIter_succ, ih (le_of_lt hlt), hsub, nth_adjoin_succ]
  unfold enc2Tape
  rw [len_adjoin, enc2TapeIter_succ, hEq (len s) (le_refl _), len_adjoin, Arithmetic.sub_self, nth_adjoin_zero]

/-- `push2Sym z a` preserves `Word`. -/
theorem push2Sym_word {z : V} (hz : Word z) (a : V) : Word (push2Sym z a) := by
  unfold push2Sym; split_ifs
  · exact (hz.append (by norm_num)).append (by norm_num)
  · exact (hz.append (by norm_num)).append (by norm_num)
  · exact (hz.append (by norm_num)).append (by norm_num)

/-- `lh (push2Sym z a) = lh z + 2` whenever `Word z`. -/
theorem lh_push2Sym {z : V} (hz : Word z) (a : V) : lh (push2Sym z a) = lh z + 2 := by
  unfold push2Sym; split_ifs
  · rw [(hz.append (by norm_num)).1.lh_seqCons, hz.1.lh_seqCons, add_assoc, one_add_one_eq_two]
  · rw [(hz.append (by norm_num)).1.lh_seqCons, hz.1.lh_seqCons, add_assoc, one_add_one_eq_two]
  · rw [(hz.append (by norm_num)).1.lh_seqCons, hz.1.lh_seqCons, add_assoc, one_add_one_eq_two]

/-- `enc2TapeIter s k` is always a normalized binary `Word` of length `2 * k`. -/
theorem enc2TapeIter_word_and_lh (s k : V) :
    Word (enc2TapeIter s k) ∧ lh (enc2TapeIter s k) = 2 * k := by
  ul_fast_is1 V
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    exact ⟨by simp [enc2TapeIter, enc2TapeConstruction, word_zero],
      by simp [enc2TapeIter, enc2TapeConstruction]⟩
  case succ k ih =>
    rw [enc2TapeIter_succ]
    refine ⟨push2Sym_word ih.1 _, ?_⟩
    rw [lh_push2Sym ih.1, ih.2, mul_add, mul_one]

/-- `enc2Tape s` is always a normalized binary `Word` of length `2 * len s`. -/
theorem enc2Tape_word_and_lh (s : V) : Word (enc2Tape s) ∧ lh (enc2Tape s) = 2 * len s :=
  enc2TapeIter_word_and_lh s (len s)

/-- 2-bit head symbol encoding (`0 ↦ 00`, `1 ↦ 01`, `2 ↦ 10`). -/
noncomputable def enc2Head (a : V) : V := push2Sym 0 a

/-- `enc2Head a` is a normalized binary `Word` of length `2`. -/
theorem enc2Head_word_and_lh (a : V) : Word (enc2Head a) ∧ lh (enc2Head a) = 2 := by
  refine ⟨push2Sym_word word_zero a, ?_⟩
  rw [enc2Head, lh_push2Sym word_zero a]; simp


end Section2BEnc2


/-- Unary cons-list length: consumes `eReg = unaryWord e` (with blank `outReg` and scratch),
writing `outReg = unaryWord (len e)` and leaving all other listed registers `0`. -/
def wUnaryLen {R : Nat}
    (eReg outReg aReg bReg mReg oddReg tmpA tmpB flagReg resFlag : Fin R) : WProg R :=
  let step :=
    .seq (wUnaryUnpair eReg aReg bReg mReg oddReg tmpA tmpB flagReg resFlag) <|
    .seq (wClear aReg) <|
    .seq (wRevMove bReg eReg) (.push outReg true)
  .whilePop eReg step step

/-- Unary cons-list indexing: consumes `eReg = unaryWord e` and `idxReg = unaryWord idx` (with blank
`outReg, okReg` and scratch), setting `okReg = [1]` and `outReg = unaryWord (nth e idx)` if
`idx < len e`, or `okReg = 0` and `outReg = 0` otherwise, leaving all other listed registers `0`. -/
def wUnaryNth {R : Nat}
    (eReg idxReg outReg okReg aReg bReg mReg oddReg tmpA tmpB flagReg resFlag : Fin R) : WProg R :=
  let advance :=
    .popBranch eReg
      (wClear idxReg)
      (.seq (wUnaryUnpair eReg aReg bReg mReg oddReg tmpA tmpB flagReg resFlag) <|
        .seq (wClear aReg) (wRevMove bReg eReg))
      (.seq (wUnaryUnpair eReg aReg bReg mReg oddReg tmpA tmpB flagReg resFlag) <|
        .seq (wClear aReg) (wRevMove bReg eReg))
  let readHead :=
    .popBranch eReg .nop
      (.seq (wUnaryUnpair eReg outReg bReg mReg oddReg tmpA tmpB flagReg resFlag) <|
        .seq (wClear bReg) (.push okReg true))
      (.seq (wUnaryUnpair eReg outReg bReg mReg oddReg tmpA tmpB flagReg resFlag) <|
        .seq (wClear bReg) (.push okReg true))
  .seq (.whilePop idxReg advance advance) readHead

section Section2BPoly
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]

/-- Uniform cubic `WordVM` step-budget envelope at scale `X` (majorizing `wUnaryUnpair` and all
linear `WordVM` primitives on states of total length and operand magnitude `≤ X`). -/
noncomputable def wPoly (R : Nat) (X : V) : V :=
  (X + 5) * ((3 * X + 8) * (10 * wUnit R ((R : V) * ((R : V) * (X + 4 * X + 8) + 4 * X + 8))))

/-- Monotonicity of `wPoly R` in its scale parameter. -/
theorem wPoly_mono {R : Nat} {X Y : V} (h : X ≤ Y) : wPoly R X ≤ wPoly R Y := by
  ul_fast_pa V; unfold wPoly
  refine mul_le_mul_v (add_le_add_left h 5) (mul_le_mul_v
    (add_le_add_left (Arithmetic.mul_le_mul_left h) 8)
    (Arithmetic.mul_le_mul_left (wUnit_mono (Arithmetic.mul_le_mul_left (add_le_add_left
      (add_le_add (Arithmetic.mul_le_mul_left (add_le_add_left
        (add_le_add h (Arithmetic.mul_le_mul_left h)) 8))
        (Arithmetic.mul_le_mul_left h)) 8)))))

/-- `wUnit R X ≤ wPoly R X` whenever `R ≥ 1`. -/
theorem wUnit_le_wPoly {R : Nat} (hR : (1 : V) ≤ (R : V)) (X : V) : wUnit R X ≤ wPoly R X := by
  ul_fast_pa V; unfold wPoly
  have hX : X ≤ (R : V) * ((R : V) * (X + 4 * X + 8) + 4 * X + 8) := by
    have h1 : X ≤ (R : V) * (X + 4 * X + 8) := by
      calc X = 1 * X := (one_mul X).symm
        _ ≤ (R : V) * X := Arithmetic.mul_le_mul_right hR
        _ ≤ (R : V) * (X + 4 * X + 8) := Arithmetic.mul_le_mul_left (le_self_add.trans le_self_add)
    calc X ≤ (R : V) * (X + 4 * X + 8) := h1
      _ = 1 * ((R : V) * (X + 4 * X + 8)) := (one_mul _).symm
      _ ≤ (R : V) * ((R : V) * (X + 4 * X + 8)) := Arithmetic.mul_le_mul_right hR
      _ ≤ (R : V) * ((R : V) * (X + 4 * X + 8) + 4 * X + 8) :=
          Arithmetic.mul_le_mul_left (le_self_add.trans le_self_add)
  have h10 : wUnit R X ≤ 10 * wUnit R ((R : V) * ((R : V) * (X + 4 * X + 8) + 4 * X + 8)) :=
    (wUnit_mono hX).trans (by rw [show (10 : V) = 1 + 9 by norm_num, add_mul, one_mul]; exact le_self_add)
  calc wUnit R X = 1 * (1 * wUnit R X) := by rw [one_mul, one_mul]
    _ ≤ (X + 5) * ((3 * X + 8) * (10 * wUnit R _)) :=
        mul_le_mul_v (le_trans (by norm_num) le_add_self)
          (mul_le_mul_v (le_trans (by norm_num) le_add_self) h10)

end Section2BPoly

section Section2BListOps
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Primitive-recursive blueprint iterating `sndIdx` `k` times on a cons-list `e`. -/
def tailIterBlueprint : PR.Blueprint 1 where
  zero := .mkSigma “z e. z = e”
  succ := .mkSigma “u z i e. !sndIdxDef u z”

/-- `PR.Construction` realizing `tailIterBlueprint` in `V`. -/
noncomputable def tailIterConstruction : PR.Construction V tailIterBlueprint where
  zero v := v 0
  succ _ _ z := sndIdx z
  zero_defined := .mk fun _ => by simp [tailIterBlueprint]
  succ_defined := .mk fun _ => by simp [tailIterBlueprint]

/-- `k`-fold tail `sndIdx^[k] e` of a cons-coded list `e`. -/
noncomputable def tailIter (e k : V) : V := tailIterConstruction.result ![e] k

/-- `𝚺ᴬ₁` graph formula for `fun k e => tailIter e k`. -/
def tailIterDef : 𝚺ᴬ₁.Semisentence 3 := tailIterBlueprint.resultDef

/-- Graph correspondence for `tailIterDef`. -/
@[simp] theorem tailIterDef_eval (w k e : V) :
    tailIterDef.val.Evalb ![w, k, e] ↔ w = tailIter e k := by
  have hv : (fun _ : Fin 1 => e) = ![e] := funext fun j => j.cases rfl fun j => Fin.elim0 j
  simpa [tailIterDef, tailIter, hv] using tailIterConstruction.result_defined_iff ![w, k, e]

/-- Argument-reordered `𝚺ᴬ₁` graph formula for `tailIter` (`(out, e, k)`). -/
def tailIterOrderedDef : 𝚺ᴬ₁.Semisentence 3 := tailIterDef.rew (Rew.subst ![#0, #2, #1])

instance tailIter_defined : 𝚺ᴬ₁-Function₂[V] (fun k e => tailIter e k) via tailIterDef :=
  .mk fun v => by rw [Matrix.fun_eq_vec_three v]; exact tailIterDef_eval _ _ _
instance tailIter_definable : 𝚺ᴬ₁-Function₂[V] (fun k e => tailIter e k) := tailIter_defined.to_definable
instance tailIter_ord_defined : 𝚺ᴬ₁-Function₂[V] tailIter via tailIterOrderedDef :=
  .mk fun _ => by simp [tailIterOrderedDef]
instance tailIter_ord_definable : 𝚺ᴬ₁-Function₂[V] tailIter := tailIter_ord_defined.to_definable

/-- `tailIter e 0 = e`. -/
@[simp] theorem tailIter_zero (e : V) : tailIter e 0 = e :=
  tailIterConstruction.result_zero ![e]

/-- `tailIter e (k + 1) = sndIdx (tailIter e k)`. -/
@[simp] theorem tailIter_succ (e k : V) : tailIter e (k + 1) = sndIdx (tailIter e k) :=
  tailIterConstruction.result_succ ![e] k

/-- Subtraction never exceeds the minuend in any `𝗜𝚺₁` model. -/
private theorem sub_le_self_v (a b : V) : a - b ≤ a := by
  by_cases h : b ≤ a
  · exact le_trans le_self_add (le_of_eq (sub_add_self_of_le h))
  · rw [Arithmetic.sub_eq_zero_iff_le.mpr (le_of_not_ge h)]; exact Arithmetic.zero_le a

/-- `tailIter e k ≤ e`. -/
theorem tailIter_le (e k : V) : tailIter e k ≤ e := by
  ul_fast_is1 V
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ k ih =>
    rw [tailIter_succ]
    exact (le_trans (pi₂_le_self _) (sub_le_self_v _ _)).trans ih

/-- `tailIter (a ∷ s) (k + 1) = tailIter s k`. -/
theorem tailIter_adjoin_succ (a s k : V) : tailIter (a ∷ s) (k + 1) = tailIter s k := by
  ul_fast_is1 V
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero => rw [tailIter_succ, tailIter_zero, sndIdx_adjoin, tailIter_zero]
  case succ k ih => rw [tailIter_succ, ih, tailIter_succ]

/-- `tailIter 0 k = 0`. -/
@[simp] theorem tailIter_zero_left (k : V) : tailIter (0 : V) k = 0 :=
  nonpos_iff_eq_zero.mp (tailIter_le 0 k)

/-- `len e ≤ e` for every cons-coded list `e`. -/
theorem len_le_self (e : V) : len e ≤ e := by
  ul_fast_is1 V
  induction e using adjoin_ISigma1.sigma1_succ_induction
  · definability
  case nil => simp
  case adjoin a s ih =>
    rw [len_adjoin, adjoin_def]
    exact add_le_add_left (ih.trans (le_pair_right a s)) 1

/-- `tailIter e k = 0 ↔ len e ≤ k`, and `fstIdx (tailIter e k) = e.[k]`. -/
theorem tailIter_props (e k : V) :
    (tailIter e k = 0 ↔ len e ≤ k) ∧ fstIdx (tailIter e k) = e.[k] := by
  ul_fast_is1 V
  induction e using adjoin_ISigma1.pi1_succ_induction generalizing k
  · definability
  case nil =>
    simp [fstIdx, pi₁_zero, Arithmetic.zero_le]
  case adjoin a s ih =>
    rcases zero_or_succ k with rfl | ⟨k', rfl⟩
    · simp [len_adjoin]
    · rw [tailIter_adjoin_succ, len_adjoin, nth_adjoin_succ]
      exact ⟨(ih k').1.trans ⟨fun h => add_le_add_left h 1, fun h => (add_le_add_iff_right 1).mp h⟩, (ih k').2⟩

/-- `wUnaryLen` computes `unaryWord (len e)` in polynomial `WordVM` steps. -/
theorem wUnaryLen_runV {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]
    {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat}
    {eReg outReg aReg bReg mReg oddReg tmpA tmpB flagReg resFlag : Fin R}
    (hDist : List.Nodup [eReg, outReg, aReg, bReg, mReg, oddReg, tmpA, tmpB, flagReg, resFlag])
    (param : V) (regs : Fin R → V) (e : V) (hW : AllWords regs)
    (he : regs eReg = unaryWord e) (ho0 : regs outReg = 0)
    (ha0 : regs aReg = 0) (hb0 : regs bReg = 0) (hm0 : regs mReg = 0)
    (hod0 : regs oddReg = 0) (hta0 : regs tmpA = 0) (htb0 : regs tmpB = 0)
    (hf0 : regs flagReg = 0) (hr0 : regs resFlag = 0) :
    WRunV hO (wUnaryLen eReg outReg aReg bReg mReg oddReg tmpA tmpB flagReg resFlag) param regs
      (slotSet (slotSet regs eReg 0) outReg (unaryWord (len e))) 0
      ((len e + 2) * (5 * wPoly R ((R : V) * (totLen regs + e + 4)))) := by
  classical
  ul_fast_pa V
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hDist
  obtain ⟨⟨heo, hea, heb, hem, heod, heta, hetb, hef, her⟩,
    ⟨hoa, hob, hom, hood, hota, hotb, hof, hor⟩,
    ⟨hab, ham, haod, hata, hatb, haf, har⟩,
    ⟨hbm, hbod, hbta, hbtb, hbf, hbr⟩,
    ⟨hmod, hmta, hmtb, hmf, hmr⟩,
    ⟨hodta, hodtb, hodf, hodr⟩,
    ⟨htab, htaf, htar⟩, ⟨htbf, htbr⟩, hfr, _⟩ := hDist
  have hR1 : (1 : V) ≤ (R : V) := by
    have hpos : 0 < R := Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ eReg))
    exact_mod_cast hpos
  let B : V := totLen regs + e + 4
  let X : V := (R : V) * B
  let C : V := 5 * wPoly R X
  have hRegB : ∀ j : Fin R, lh (regs j) ≤ B := totLen_slotSet_mul (le_self_add.trans le_self_add)
  have heB : e ≤ B := (le_add_self : e ≤ totLen regs + e).trans le_self_add
  have hlenLe : len e ≤ e := len_le_self e
  have hBX : B ≤ X := by simpa [one_mul] using Arithmetic.mul_le_mul_right (a := B) hR1
  have heX : e ≤ X := heB.trans hBX
  have hULeP : wUnit R X ≤ wPoly R X := wUnit_le_wPoly hR1 X
  let regsK : V → Fin R → V := fun k =>
    slotSet (slotSet regs eReg (unaryWord (tailIter e k))) outReg (unaryWord k)
  let BK : V → V := fun k => k * C
  let StepDef : ArithmeticSemisentence 3 :=
    ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹
      (pi₁Def.val/[#9, #12] ⋏ pi₂Def.val/[#8, #12] ⋏
       pi₁Def.val/[#7, #8] ⋏ pi₂Def.val/[#6, #8] ⋏
       tailIterDef.val/[#5, #11, #7] ⋏ unaryWordDef.val/[#4, #5] ⋏ unaryWordDef.val/[#3, #11] ⋏
       (vecSetDef R eReg).val/[#2, #9, #4] ⋏ (vecSetDef R outReg).val/[#1, #2, #3] ⋏
       “#0 = #11 * #6” ⋏ pairDef.val/[#10, #1, #0])
  have hStepDef : ∀ k out : V, StepDef.Evalb ![out, k, ⟪packRegs R regs, ⟪e, C⟫⟫] ↔
      out = ⟪packRegs R (regsK k), BK k⟫ := fun k out => by
    ul_evalb_simp [StepDef, regsK, BK, vecSetDef_eval, unpackRegs_packRegs]
  have hBoundK : ∀ k ≤ len e, ∀ j : Fin R, lh (regsK k j) ≤ B := fun k hk j => by
    by_cases h1 : j = outReg
    · rw [h1]; simp only [regsK, slotSet, ↓reduceIte, lh_unaryWord]; exact (hk.trans hlenLe).trans heB
    · by_cases h2 : j = eReg
      · rw [h2]; simp only [regsK, slotSet, heo, ↓reduceIte, lh_unaryWord]
        exact (tailIter_le e k).trans heB
      · simp [regsK, slotSet, h1, h2, hRegB j]
  have hStep : ∀ k < len e, ∃ w' bit dB : V, AllWords (regsK k) ∧ Word w' ∧ (bit = 0 ∨ bit = 1) ∧
      regsK k eReg = w' ⁀' bit ∧ BK k + (10 * totLen (regsK k) + 10 * (R : V) + 6 + dB) ≤ BK (k + 1) ∧
      WRunV hO (if bit = 0 then
          .seq (wUnaryUnpair eReg aReg bReg mReg oddReg tmpA tmpB flagReg resFlag)
            (.seq (wClear aReg) (.seq (wRevMove bReg eReg) (.push outReg true)))
        else
          .seq (wUnaryUnpair eReg aReg bReg mReg oddReg tmpA tmpB flagReg resFlag)
            (.seq (wClear aReg) (.seq (wRevMove bReg eReg) (.push outReg true))))
        param (slotSet (regsK k) eReg w') (regsK (k + 1)) 0 dB := by
    intro k hk
    have hWk : AllWords (regsK k) := allWords_slotSet (allWords_slotSet hW (unaryWord_word _)) (unaryWord_word _)
    have hTk : totLen (regsK k) ≤ X := totLen_le_mul _ B (hBoundK k (le_of_lt hk))
    have hNE : tailIter e k ≠ 0 := mt (tailIter_props e k).1.mp (not_le_of_gt hk)
    rcases nil_or_adjoin (tailIter e k) with h0 | ⟨hd, tl, hEq⟩
    · exact absurd h0 hNE
    · have hTlEq : tailIter e (k + 1) = tl := by rw [tailIter_succ, hEq, sndIdx_adjoin]
      have hPairLe : ⟪hd, tl⟫ ≤ e := (le_trans le_self_add (le_of_eq (by rw [hEq, adjoin_def] : ⟪hd, tl⟫ + 1 = tailIter e k))).trans (tailIter_le e k)
      have hHdLe : hd ≤ e := (by simp : hd ≤ ⟪hd, tl⟫).trans hPairLe
      have hTlLe : tl ≤ e := (by simp : tl ≤ ⟪hd, tl⟫).trans hPairLe
      let s0 := slotSet (regsK k) eReg (unaryWord ⟪hd, tl⟫)
      have hW0 : AllWords s0 := allWords_slotSet hWk (unaryWord_word _)
      have hT0 : totLen s0 ≤ X := totLen_le_mul s0 B fun j => by
        by_cases h1 : j = eReg
        · rw [h1]; simp only [s0, slotSet, ↓reduceIte, lh_unaryWord]; exact hPairLe.trans heB
        · simpa [s0, slotSet, h1] using hBoundK k (le_of_lt hk) j
      have hDist9 : List.Nodup [eReg, aReg, bReg, mReg, oddReg, tmpA, tmpB, flagReg, resFlag] := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq]
        exact ⟨⟨hea, heb, hem, heod, heta, hetb, hef, her⟩, ⟨hab, ham, haod, hata, hatb, haf, har⟩,
          ⟨hbm, hbod, hbta, hbtb, hbf, hbr⟩, ⟨hmod, hmta, hmtb, hmf, hmr⟩,
          ⟨hodta, hodtb, hodf, hodr⟩, ⟨htab, htaf, htar⟩, ⟨htbf, htbr⟩, hfr, not_false, List.nodup_nil⟩
      have hUnp := (wUnaryUnpair_runV hO hDist9 param s0 ⟪hd, tl⟫ hW0 (by simp [s0, slotSet])
        (by simp [s0, regsK, slotSet, hea.symm, hoa.symm, ha0])
        (by simp [s0, regsK, slotSet, heb.symm, hob.symm, hb0])
        (by simp [s0, regsK, slotSet, hem.symm, hom.symm, hm0])
        (by simp [s0, regsK, slotSet, heod.symm, hood.symm, hod0])
        (by simp [s0, regsK, slotSet, heta.symm, hota.symm, hta0])
        (by simp [s0, regsK, slotSet, hetb.symm, hotb.symm, htb0])
        (by simp [s0, regsK, slotSet, hef.symm, hof.symm, hf0])
        (by simp [s0, regsK, slotSet, her.symm, hor.symm, hr0])).weaken (b2 := wPoly R X) (by
          dsimp only [wPoly]
          have hP : ⟪hd, tl⟫ ≤ X := hPairLe.trans heX
          refine mul_le_mul_v (add_le_add_left hP 5) (mul_le_mul_v
            (add_le_add_left (Arithmetic.mul_le_mul_left hP) 8)
            (Arithmetic.mul_le_mul_left (wUnit_mono (Arithmetic.mul_le_mul_left (add_le_add_left
              (add_le_add (Arithmetic.mul_le_mul_left (add_le_add_left
                (add_le_add hT0 (Arithmetic.mul_le_mul_left hP)) 8))
                (Arithmetic.mul_le_mul_left hP)) 8))))))
      simp only [pi₁_pair, pi₂_pair] at hUnp
      let s1 := slotSet (slotSet (slotSet s0 eReg 0) aReg (unaryWord hd)) bReg (unaryWord tl)
      have hW1 : AllWords s1 := allWords_slotSet (allWords_slotSet (allWords_slotSet hW0 word_zero)
        (unaryWord_word _)) (unaryWord_word _)
      have hT1 : totLen s1 ≤ X := totLen_le_mul s1 B fun j => by
        by_cases h1 : j = bReg
        · rw [h1]; simp only [s1, slotSet, ↓reduceIte, lh_unaryWord]; exact hTlLe.trans heB
        · by_cases h2 : j = aReg
          · rw [h2]; simp only [s1, slotSet, hab, ↓reduceIte, lh_unaryWord]; exact hHdLe.trans heB
          · by_cases h3 : j = eReg
            · rw [h3]; simp [s1, slotSet, heb, hea, Arithmetic.zero_le]
            · simpa [s1, s0, slotSet, h1, h2, h3] using hBoundK k (le_of_lt hk) j
      have hClrA : WRunV hO (wClear aReg) param s1 (slotSet s1 aReg 0) 0 ((hd + 1) * wUnit R X) := by
        have hc := wClear_runV hO aReg param s1 hW1
        have hsa : s1 aReg = unaryWord hd := by simp [s1, slotSet, hab]
        refine hc.weaken ?_
        rw [hsa, lh_unaryWord]
        refine Arithmetic.mul_le_mul_left ?_
        dsimp only [wUnit]
        exact (add_le_add_left (add_le_add_left (Arithmetic.mul_le_mul_left hT1) _) 7).trans
          (add_le_add_right (by norm_num) _)
      let s2 := slotSet s1 aReg 0
      have hW2 : AllWords s2 := allWords_slotSet hW1 word_zero
      have hT2 : totLen s2 ≤ X := (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans hT1
      have hs2b : s2 bReg = unaryWord tl := by simp [s2, s1, slotSet, hab.symm]
      have hs2e : s2 eReg = 0 := by simp [s2, s1, slotSet, hea, heb]
      let s3 := slotSet (slotSet s2 bReg 0) eReg (concatWord (s2 eReg) (revWord (s2 bReg)))
      have hMov : WRunV hO (wRevMove bReg eReg) param s2 s3 0 ((tl + 1) * (2 * wUnit R X)) :=
        (wRevMove_runV hO heb.symm param s2 hW2).weaken (by
          rw [hs2b, lh_unaryWord]; exact Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left (wUnit_mono hT2)))
      have hW3 : AllWords s3 := allWords_slotSet (allWords_slotSet hW2 word_zero) (concatWord_word _ _)
      have hs3e : s3 eReg = unaryWord tl := by
        simp [s3, slotSet, hs2e, hs2b, concatWord_zero_left (unaryWord_word tl)]
      have hT3 : totLen s3 ≤ X := totLen_le_mul s3 B fun j => by
        by_cases h1 : j = eReg
        · rw [h1, hs3e, lh_unaryWord]; exact hTlLe.trans heB
        · by_cases h2 : j = bReg
          · rw [h2]; simp [s3, slotSet, heb.symm, Arithmetic.zero_le]
          · by_cases h3 : j = aReg
            · rw [h3]; simp [s3, s2, slotSet, hea.symm, hab, Arithmetic.zero_le]
            · simpa [s3, s2, s1, s0, slotSet, h1, h2, h3] using hBoundK k (le_of_lt hk) j
      have hpO : WRunV hO (.push outReg true) param s3 (regsK (k + 1)) 0 (wUnit R X) := by
        have hp := (WRunV.push hO outReg true param s3 hW3).weaken (wStep_le_wUnit hT3)
        simp only [↓reduceIte] at hp
        have hEqS : slotSet s3 outReg (s3 outReg ⁀' 1) = regsK (k + 1) := by
          funext j; by_cases h1 : j = outReg
          · rw [h1]; simp [regsK, s3, s2, s1, s0, slotSet, heo.symm, hob, hoa, unaryWord_succ]
          · by_cases h2 : j = eReg
            · rw [h2]; simp [regsK, slotSet, heo, hs3e, hTlEq]
            · by_cases h3 : j = bReg
              · rw [h3]; simp [regsK, s3, slotSet, hob.symm, heb.symm, hb0]
              · by_cases h4 : j = aReg
                · rw [h4]; simp [regsK, s3, s2, slotSet, hoa.symm, hea.symm, hab, ha0]
                · simp [regsK, s3, s2, s1, s0, slotSet, h1, h2, h3, h4]
        rwa [hEqS] at hp
      have hStepPoly : wPoly R X + ((hd + 1) * wUnit R X + ((tl + 1) * (2 * wUnit R X) + wUnit R X)) ≤
          4 * wPoly R X := by
        have hLin : (hd + 1) * wUnit R X + ((tl + 1) * (2 * wUnit R X) + wUnit R X) ≤ 3 * wPoly R X := by
          have h1 : (hd + 1) * wUnit R X ≤ wPoly R X := by
            unfold wPoly
            have hhdX : hd + 1 ≤ X + 5 := add_le_add (hHdLe.trans heX) (by norm_num)
            have h10 : wUnit R X ≤ (3 * X + 8) * (10 * wUnit R ((R : V) * ((R : V) * (X + 4 * X + 8) + 4 * X + 8))) := by
              have hX1 : (1 : V) ≤ 3 * X + 8 := le_trans (by norm_num) le_add_self
              have hX10 : wUnit R X ≤ 10 * wUnit R ((R : V) * ((R : V) * (X + 4 * X + 8) + 4 * X + 8)) := by
                have hX' : X ≤ (R : V) * ((R : V) * (X + 4 * X + 8) + 4 * X + 8) := by
                  have h1' : X ≤ (R : V) * (X + 4 * X + 8) := by
                    calc X = 1 * X := (one_mul X).symm
                      _ ≤ (R : V) * X := Arithmetic.mul_le_mul_right hR1
                      _ ≤ (R : V) * (X + 4 * X + 8) := Arithmetic.mul_le_mul_left (le_self_add.trans le_self_add)
                  calc X ≤ (R : V) * (X + 4 * X + 8) := h1'
                    _ = 1 * ((R : V) * (X + 4 * X + 8)) := (one_mul _).symm
                    _ ≤ (R : V) * ((R : V) * (X + 4 * X + 8)) := Arithmetic.mul_le_mul_right hR1
                    _ ≤ (R : V) * ((R : V) * (X + 4 * X + 8) + 4 * X + 8) :=
                        Arithmetic.mul_le_mul_left (le_self_add.trans le_self_add)
                exact (wUnit_mono hX').trans (by rw [show (10 : V) = 1 + 9 by norm_num, add_mul, one_mul]; exact le_self_add)
              calc wUnit R X = 1 * wUnit R X := (one_mul _).symm
                _ ≤ (3 * X + 8) * (10 * wUnit R _) := mul_le_mul_v hX1 hX10
            exact mul_le_mul_v hhdX h10
          have h2 : (tl + 1) * (2 * wUnit R X) ≤ wPoly R X := by
            unfold wPoly
            have htlX : tl + 1 ≤ X + 5 := add_le_add (hTlLe.trans heX) (by norm_num)
            have h20 : 2 * wUnit R X ≤ (3 * X + 8) * (10 * wUnit R ((R : V) * ((R : V) * (X + 4 * X + 8) + 4 * X + 8))) := by
              have hX' : X ≤ (R : V) * ((R : V) * (X + 4 * X + 8) + 4 * X + 8) := by
                have h1' : X ≤ (R : V) * (X + 4 * X + 8) := by
                  calc X = 1 * X := (one_mul X).symm
                    _ ≤ (R : V) * X := Arithmetic.mul_le_mul_right hR1
                    _ ≤ (R : V) * (X + 4 * X + 8) := Arithmetic.mul_le_mul_left (le_self_add.trans le_self_add)
                calc X ≤ (R : V) * (X + 4 * X + 8) := h1'
                  _ = 1 * ((R : V) * (X + 4 * X + 8)) := (one_mul _).symm
                  _ ≤ (R : V) * ((R : V) * (X + 4 * X + 8)) := Arithmetic.mul_le_mul_right hR1
                  _ ≤ (R : V) * ((R : V) * (X + 4 * X + 8) + 4 * X + 8) :=
                      Arithmetic.mul_le_mul_left (le_self_add.trans le_self_add)
              calc 2 * wUnit R X ≤ 1 * (10 * wUnit R ((R : V) * ((R : V) * (X + 4 * X + 8) + 4 * X + 8))) := by
                    rw [one_mul]; exact mul_le_mul_v (by norm_num) (wUnit_mono hX')
                _ ≤ (3 * X + 8) * (10 * wUnit R _) := Arithmetic.mul_le_mul_right (le_trans (by norm_num) le_add_self)
            exact mul_le_mul_v htlX h20
          calc (hd + 1) * wUnit R X + ((tl + 1) * (2 * wUnit R X) + wUnit R X)
              ≤ wPoly R X + (wPoly R X + wPoly R X) := add_le_add h1 (add_le_add h2 hULeP)
            _ = 3 * wPoly R X := by rw [show (3 : V) = 1 + (1 + 1) by norm_num, add_mul, add_mul, one_mul]
        calc wPoly R X + ((hd + 1) * wUnit R X + ((tl + 1) * (2 * wUnit R X) + wUnit R X))
            ≤ wPoly R X + 3 * wPoly R X := add_le_add_right hLin _
          _ = 4 * wPoly R X := by rw [show (4 : V) = 1 + 3 by norm_num, add_mul, one_mul]
      refine ⟨unaryWord ⟪hd, tl⟫, 1, 4 * wPoly R X, hWk, unaryWord_word _, Or.inr rfl,
        by simp [regsK, slotSet, heo, hEq, adjoin_def, unaryWord_succ], ?_, ?_⟩
      · dsimp only [BK]; rw [add_mul k 1 C, one_mul]; apply add_le_add_right; dsimp only [C]
        calc (10 * totLen (regsK k) + 10 * (R : V) + 6) + 4 * wPoly R X
            ≤ wPoly R X + 4 * wPoly R X := add_le_add_left ((wStep_le_wUnit hTk).trans hULeP) _
          _ = 5 * wPoly R X := by rw [show (5 : V) = 1 + 4 by norm_num, add_mul, one_mul]
      · simp only [Arithmetic.one_ne_zero, ↓reduceIte]
        exact (WRunV.seq_cont hUnp (WRunV.seq_cont hClrA (WRunV.seq_cont hMov hpO))).weaken hStepPoly
  have hRegs0 : regsK 0 = regs := by
    funext j; by_cases h1 : j = outReg
    · rw [h1]; simp [regsK, slotSet, ho0]
    · by_cases h2 : j = eReg
      · rw [h2]; simp [regsK, slotSet, heo, he]
      · simp [regsK, slotSet, h1, h2]
  let rFinal := slotSet (slotSet regs eReg 0) outReg (unaryWord (len e))
  have hRegsN : regsK (len e) = rFinal := by
    funext j; by_cases h1 : j = outReg
    · rw [h1]; simp [regsK, rFinal, slotSet]
    · by_cases h2 : j = eReg
      · rw [h2]; simp [regsK, rFinal, slotSet, heo, (tailIter_props e (len e)).1.mpr (le_refl _)]
      · simp [regsK, rFinal, slotSet, h1, h2]
  have hWFinal : AllWords rFinal := allWords_slotSet (allWords_slotSet hW word_zero) (unaryWord_word _)
  have hTFinal : totLen rFinal ≤ X := by
    rw [← hRegsN]; exact totLen_le_mul _ B (hBoundK (len e) (le_refl _))
  have hEnd : WRunV hO (wUnaryLen eReg outReg aReg bReg mReg oddReg tmpA tmpB flagReg resFlag)
      param (regsK (len e)) rFinal 0 (2 * C) := by
    rw [hRegsN]
    refine (WRunV.whilePop_empty hO eReg _ _ param rFinal hWFinal (by simp [rFinal, slotSet, heo])).weaken ?_
    dsimp only [C]
    calc 10 * totLen rFinal + 10 * (R : V) + 6 ≤ wPoly R X := (wStep_le_wUnit hTFinal).trans hULeP
      _ = 1 * wPoly R X := (one_mul _).symm
      _ ≤ 2 * (5 * wPoly R X) := by rw [← mul_assoc]; exact Arithmetic.mul_le_mul_right (by norm_num)
  have hLoop := WRunV.whilePop_ind StepDef ⟪packRegs R regs, ⟪e, C⟫⟫ regsK BK hStepDef hStep hEnd
  rw [hRegs0] at hLoop
  refine hLoop.weaken ?_
  dsimp only [BK]; rw [add_mul]

/-- `wUnaryNth` looks up `e.[idx]` (and sets `okReg = [1]` iff `idx < len e`) in polynomial
`WordVM` steps. -/
theorem wUnaryNth_runV {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]
    {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat}
    {eReg idxReg outReg okReg aReg bReg mReg oddReg tmpA tmpB flagReg resFlag : Fin R}
    (hDist : List.Nodup [eReg, idxReg, outReg, okReg, aReg, bReg, mReg, oddReg, tmpA, tmpB, flagReg, resFlag])
    (param : V) (regs : Fin R → V) (e idx : V) (hW : AllWords regs)
    (he : regs eReg = unaryWord e) (hi : regs idxReg = unaryWord idx)
    (ho0 : regs outReg = 0) (hok0 : regs okReg = 0)
    (ha0 : regs aReg = 0) (hb0 : regs bReg = 0) (hm0 : regs mReg = 0)
    (hod0 : regs oddReg = 0) (hta0 : regs tmpA = 0) (htb0 : regs tmpB = 0)
    (hf0 : regs flagReg = 0) (hr0 : regs resFlag = 0) :
    WRunV hO (wUnaryNth eReg idxReg outReg okReg aReg bReg mReg oddReg tmpA tmpB flagReg resFlag) param regs
      (slotSet (slotSet (slotSet (slotSet regs eReg 0) idxReg 0)
        outReg (if idx < len e then unaryWord e.[idx] else 0))
        okReg (if idx < len e then unaryWord 1 else 0)) 0
      ((e + idx + 5) * (6 * wPoly R ((R : V) * (totLen regs + e + idx + 4)))) := by
  classical
  ul_fast_pa V
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hDist
  obtain ⟨⟨hei, heo, heok, hea, heb, hem, heod, heta, hetb, hef, her⟩,
    ⟨hio, hiok, hia, hib, him, hiod, hita, hitb, hif, hir⟩,
    ⟨hook, hoa, hob, hom, hood, hota, hotb, hof, hor⟩,
    ⟨hoka, hokb, hokm, hokod, hokta, hoktb, hokf, hokr⟩,
    ⟨hab, ham, haod, hata, hatb, haf, har⟩,
    ⟨hbm, hbod, hbta, hbtb, hbf, hbr⟩,
    ⟨hmod, hmta, hmtb, hmf, hmr⟩,
    ⟨hodta, hodtb, hodf, hodr⟩,
    ⟨htab, htaf, htar⟩, ⟨htbf, htbr⟩, hfr, _⟩ := hDist
  have hR1 : (1 : V) ≤ (R : V) := by
    have hpos : 0 < R := Nat.pos_of_ne_zero (fun h0 => Fin.elim0 (h0 ▸ eReg))
    exact_mod_cast hpos
  let B : V := totLen regs + e + idx + 4
  let X : V := (R : V) * B
  let C : V := 6 * wPoly R X
  have hRegB : ∀ j : Fin R, lh (regs j) ≤ B := totLen_slotSet_mul (by
    calc totLen regs ≤ totLen regs + e := le_self_add
      _ ≤ totLen regs + e + idx := le_self_add
      _ ≤ B := le_self_add)
  have heB : e ≤ B := le_trans le_add_self (le_self_add.trans le_self_add)
  have hiB : idx ≤ B := le_trans le_add_self le_self_add
  have hBX : B ≤ X := by simpa [one_mul] using Arithmetic.mul_le_mul_right (a := B) hR1
  have heX : e ≤ X := heB.trans hBX
  have hiX : idx ≤ X := hiB.trans hBX
  have hULeP : wUnit R X ≤ wPoly R X := wUnit_le_wPoly hR1 X
  have hLinW : ∀ z : V, z ≤ X → (z + 1) * (2 * wUnit R X) ≤ wPoly R X := fun z hz => by
    unfold wPoly
    have hX' : X ≤ (R : V) * ((R : V) * (X + 4 * X + 8) + 4 * X + 8) := by
      have h1' : X ≤ (R : V) * (X + 4 * X + 8) := by
        calc X = 1 * X := (one_mul X).symm
          _ ≤ (R : V) * X := Arithmetic.mul_le_mul_right hR1
          _ ≤ (R : V) * (X + 4 * X + 8) := Arithmetic.mul_le_mul_left (le_self_add.trans le_self_add)
      calc X ≤ (R : V) * (X + 4 * X + 8) := h1'
        _ = 1 * ((R : V) * (X + 4 * X + 8)) := (one_mul _).symm
        _ ≤ (R : V) * ((R : V) * (X + 4 * X + 8)) := Arithmetic.mul_le_mul_right hR1
        _ ≤ (R : V) * ((R : V) * (X + 4 * X + 8) + 4 * X + 8) :=
            Arithmetic.mul_le_mul_left (le_self_add.trans le_self_add)
    refine mul_le_mul_v (add_le_add hz (by norm_num)) ?_
    calc 2 * wUnit R X ≤ 1 * (10 * wUnit R ((R : V) * ((R : V) * (X + 4 * X + 8) + 4 * X + 8))) := by
          rw [one_mul]; exact mul_le_mul_v (by norm_num) (wUnit_mono hX')
      _ ≤ (3 * X + 8) * (10 * wUnit R _) := Arithmetic.mul_le_mul_right (le_trans (by norm_num) le_add_self)
  have hLinW1 : ∀ z : V, z ≤ X → (z + 1) * wUnit R X ≤ wPoly R X := fun z hz =>
    (Arithmetic.mul_le_mul_left (by rw [two_mul]; exact le_self_add)).trans (hLinW z hz)
  have hDist9a : List.Nodup [eReg, aReg, bReg, mReg, oddReg, tmpA, tmpB, flagReg, resFlag] := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq]
    exact ⟨⟨hea, heb, hem, heod, heta, hetb, hef, her⟩, ⟨hab, ham, haod, hata, hatb, haf, har⟩,
      ⟨hbm, hbod, hbta, hbtb, hbf, hbr⟩, ⟨hmod, hmta, hmtb, hmf, hmr⟩,
      ⟨hodta, hodtb, hodf, hodr⟩, ⟨htab, htaf, htar⟩, ⟨htbf, htbr⟩, hfr, not_false, List.nodup_nil⟩
  have hDist9o : List.Nodup [eReg, outReg, bReg, mReg, oddReg, tmpA, tmpB, flagReg, resFlag] := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq]
    exact ⟨⟨heo, heb, hem, heod, heta, hetb, hef, her⟩, ⟨hob, hom, hood, hota, hotb, hof, hor⟩,
      ⟨hbm, hbod, hbta, hbtb, hbf, hbr⟩, ⟨hmod, hmta, hmtb, hmf, hmr⟩,
      ⟨hodta, hodtb, hodf, hodr⟩, ⟨htab, htaf, htar⟩, ⟨htbf, htbr⟩, hfr, not_false, List.nodup_nil⟩
  let m : V := if idx < len e then idx else len e
  have hmIdx : m ≤ idx := by dsimp only [m]; split_ifs with h; exact le_refl _; exact le_of_not_gt h
  have hmLen : m ≤ len e := by dsimp only [m]; split_ifs with h; exact le_of_lt h; exact le_refl _
  let regsK : V → Fin R → V := fun k =>
    slotSet (slotSet regs eReg (unaryWord (tailIter e k))) idxReg (unaryWord (idx - k))
  let BK : V → V := fun k => k * C
  let StepDef : ArithmeticSemisentence 3 :=
    ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹
      (pi₁Def.val/[#12, #15] ⋏ pi₂Def.val/[#11, #15] ⋏
       pi₁Def.val/[#10, #11] ⋏ pi₂Def.val/[#9, #11] ⋏
       pi₁Def.val/[#8, #9] ⋏ pi₂Def.val/[#7, #9] ⋏
       tailIterDef.val/[#6, #14, #10] ⋏ subDef.val/[#5, #8, #14] ⋏
       unaryWordDef.val/[#4, #6] ⋏ unaryWordDef.val/[#3, #5] ⋏
       (vecSetDef R eReg).val/[#2, #12, #4] ⋏ (vecSetDef R idxReg).val/[#1, #2, #3] ⋏
       “#0 = #14 * #7” ⋏ pairDef.val/[#13, #1, #0])
  have hStepDef : ∀ k out : V, StepDef.Evalb ![out, k, ⟪packRegs R regs, ⟪e, ⟪idx, C⟫⟫⟫] ↔
      out = ⟪packRegs R (regsK k), BK k⟫ := fun k out => by
    ul_evalb_simp [StepDef, regsK, BK, vecSetDef_eval, unpackRegs_packRegs]
  have hBoundK : ∀ k ≤ m, ∀ j : Fin R, lh (regsK k j) ≤ B := fun k hk j => by
    by_cases h1 : j = idxReg
    · rw [h1]; simp only [regsK, slotSet, ↓reduceIte, lh_unaryWord]
      exact (le_trans le_self_add (by rw [sub_add_self_of_le (hk.trans hmIdx)])).trans hiB
    · by_cases h2 : j = eReg
      · rw [h2]; simp only [regsK, slotSet, hei, ↓reduceIte, lh_unaryWord]
        exact (tailIter_le e k).trans heB
      · simp [regsK, slotSet, h1, h2, hRegB j]
  have hSub1 : ∀ {x k : V}, k < x → x - k = (x - (k + 1)) + 1 := fun {x k} hkx => by
    have hk1 : k + 1 ≤ x := lt_iff_succ_le.mp hkx
    have h1 := sub_add_self_of_le hk1
    have h2 := sub_add_self_of_le (le_of_lt hkx)
    exact (add_left_inj k).mp (by
      rw [h2]; symm; calc (x - (k + 1)) + 1 + k = (x - (k + 1)) + (k + 1) := by ac_rfl
        _ = x := h1)
  have hStep : ∀ k < m, ∃ w' bit dB : V, AllWords (regsK k) ∧ Word w' ∧ (bit = 0 ∨ bit = 1) ∧
      regsK k idxReg = w' ⁀' bit ∧ BK k + (10 * totLen (regsK k) + 10 * (R : V) + 6 + dB) ≤ BK (k + 1) ∧
      WRunV hO (if bit = 0 then
          .popBranch eReg (wClear idxReg)
            (.seq (wUnaryUnpair eReg aReg bReg mReg oddReg tmpA tmpB flagReg resFlag) (.seq (wClear aReg) (wRevMove bReg eReg)))
            (.seq (wUnaryUnpair eReg aReg bReg mReg oddReg tmpA tmpB flagReg resFlag) (.seq (wClear aReg) (wRevMove bReg eReg)))
        else
          .popBranch eReg (wClear idxReg)
            (.seq (wUnaryUnpair eReg aReg bReg mReg oddReg tmpA tmpB flagReg resFlag) (.seq (wClear aReg) (wRevMove bReg eReg)))
            (.seq (wUnaryUnpair eReg aReg bReg mReg oddReg tmpA tmpB flagReg resFlag) (.seq (wClear aReg) (wRevMove bReg eReg))))
        param (slotSet (regsK k) idxReg w') (regsK (k + 1)) 0 dB := by
    intro k hk
    have hWk : AllWords (regsK k) := allWords_slotSet (allWords_slotSet hW (unaryWord_word _)) (unaryWord_word _)
    have hTk : totLen (regsK k) ≤ X := totLen_le_mul _ B (hBoundK k (le_of_lt hk))
    have hkIdx : k < idx := lt_of_lt_of_le hk hmIdx
    have hkLen : k < len e := lt_of_lt_of_le hk hmLen
    have hNE : tailIter e k ≠ 0 := mt (tailIter_props e k).1.mp (not_le_of_gt hkLen)
    rcases nil_or_adjoin (tailIter e k) with h0 | ⟨hd, tl, hEq⟩
    · exact absurd h0 hNE
    · have hTlEq : tailIter e (k + 1) = tl := by rw [tailIter_succ, hEq, sndIdx_adjoin]
      have hPairLe : ⟪hd, tl⟫ ≤ e := (le_trans le_self_add (le_of_eq (by rw [hEq, adjoin_def]))).trans (tailIter_le e k)
      have hHdLe : hd ≤ e := (by simp : hd ≤ ⟪hd, tl⟫).trans hPairLe
      have hTlLe : tl ≤ e := (by simp : tl ≤ ⟪hd, tl⟫).trans hPairLe
      let s0 := slotSet (regsK k) idxReg (unaryWord (idx - (k + 1)))
      have hW0 : AllWords s0 := allWords_slotSet hWk (unaryWord_word _)
      have hT0 : totLen s0 ≤ X := totLen_le_mul s0 B fun j => by
        by_cases h1 : j = idxReg
        · rw [h1]; simp only [s0, slotSet, ↓reduceIte, lh_unaryWord]
          exact (le_trans le_self_add (by rw [sub_add_self_of_le (lt_iff_succ_le.mp hkIdx)])).trans hiB
        · simpa [s0, slotSet, h1] using hBoundK k (le_of_lt hk) j
      let s1 := slotSet s0 eReg (unaryWord ⟪hd, tl⟫)
      have hW1 : AllWords s1 := allWords_slotSet hW0 (unaryWord_word _)
      have hT1 : totLen s1 ≤ X := totLen_le_mul s1 B fun j => by
        by_cases h1 : j = eReg
        · rw [h1]; simp only [s1, slotSet, ↓reduceIte, lh_unaryWord]; exact hPairLe.trans heB
        · by_cases h2 : j = idxReg
          · rw [h2]; simp only [s1, s0, slotSet, hei.symm, ↓reduceIte, lh_unaryWord]
            exact (le_trans le_self_add (by rw [sub_add_self_of_le (lt_iff_succ_le.mp hkIdx)])).trans hiB
          · simpa [s1, s0, slotSet, h1, h2] using hBoundK k (le_of_lt hk) j
      have hUnp := (wUnaryUnpair_runV hO hDist9a param s1 ⟪hd, tl⟫ hW1 (by simp [s1, slotSet])
        (by simp [s1, s0, regsK, slotSet, hea.symm, hia.symm, ha0])
        (by simp [s1, s0, regsK, slotSet, heb.symm, hib.symm, hb0])
        (by simp [s1, s0, regsK, slotSet, hem.symm, him.symm, hm0])
        (by simp [s1, s0, regsK, slotSet, heod.symm, hiod.symm, hod0])
        (by simp [s1, s0, regsK, slotSet, heta.symm, hita.symm, hta0])
        (by simp [s1, s0, regsK, slotSet, hetb.symm, hitb.symm, htb0])
        (by simp [s1, s0, regsK, slotSet, hef.symm, hif.symm, hf0])
        (by simp [s1, s0, regsK, slotSet, her.symm, hir.symm, hr0])).weaken (b2 := wPoly R X) (by
          dsimp only [wPoly]
          have hP : ⟪hd, tl⟫ ≤ X := hPairLe.trans heX
          refine mul_le_mul_v (add_le_add_left hP 5) (mul_le_mul_v
            (add_le_add_left (Arithmetic.mul_le_mul_left hP) 8)
            (Arithmetic.mul_le_mul_left (wUnit_mono (Arithmetic.mul_le_mul_left (add_le_add_left
              (add_le_add (Arithmetic.mul_le_mul_left (add_le_add_left
                (add_le_add hT1 (Arithmetic.mul_le_mul_left hP)) 8))
                (Arithmetic.mul_le_mul_left hP)) 8))))))
      simp only [pi₁_pair, pi₂_pair] at hUnp
      let s2 := slotSet (slotSet (slotSet s1 eReg 0) aReg (unaryWord hd)) bReg (unaryWord tl)
      have hW2 : AllWords s2 := allWords_slotSet (allWords_slotSet (allWords_slotSet hW1 word_zero)
        (unaryWord_word _)) (unaryWord_word _)
      have hT2 : totLen s2 ≤ X := totLen_le_mul s2 B fun j => by
        by_cases h1 : j = bReg
        · rw [h1]; simp only [s2, slotSet, ↓reduceIte, lh_unaryWord]; exact hTlLe.trans heB
        · by_cases h2 : j = aReg
          · rw [h2]; simp only [s2, slotSet, hab, ↓reduceIte, lh_unaryWord]; exact hHdLe.trans heB
          · by_cases h3 : j = eReg
            · rw [h3]; simp [s2, slotSet, heb, hea, Arithmetic.zero_le]
            · by_cases h4 : j = idxReg
              · rw [h4]; simp only [s2, s1, s0, slotSet, hib, hia, hei.symm, ↓reduceIte, lh_unaryWord]
                exact (le_trans le_self_add (by rw [sub_add_self_of_le (lt_iff_succ_le.mp hkIdx)])).trans hiB
              · simpa [s2, s1, s0, slotSet, h1, h2, h3, h4] using hBoundK k (le_of_lt hk) j
      have hClrA : WRunV hO (wClear aReg) param s2 (slotSet s2 aReg 0) 0 ((hd + 1) * wUnit R X) := by
        have hc := wClear_runV hO aReg param s2 hW2
        have hsa : s2 aReg = unaryWord hd := by simp [s2, slotSet, hab]
        refine hc.weaken ?_; rw [hsa, lh_unaryWord]; apply Arithmetic.mul_le_mul_left
        dsimp only [wUnit]
        exact (add_le_add_left (add_le_add_left (Arithmetic.mul_le_mul_left hT2) _) 7).trans
          (add_le_add_right (by norm_num) _)
      let s3 := slotSet s2 aReg 0
      have hW3 : AllWords s3 := allWords_slotSet hW2 word_zero
      have hT3 : totLen s3 ≤ X := (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans hT2
      have hs3b : s3 bReg = unaryWord tl := by simp [s3, s2, slotSet, hab.symm]
      have hs3e : s3 eReg = 0 := by simp [s3, s2, slotSet, hea, heb]
      have hEndEq : slotSet (slotSet s3 bReg 0) eReg (concatWord (s3 eReg) (revWord (s3 bReg))) = regsK (k + 1) := by
        funext j; by_cases h1 : j = idxReg
        · rw [h1]; simp [regsK, s3, s2, s1, s0, slotSet, hei.symm, hib, hia]
        · by_cases h2 : j = eReg
          · rw [h2]; simp [regsK, slotSet, hei, hs3e, hs3b, concatWord_zero_left (unaryWord_word tl), hTlEq]
          · by_cases h3 : j = bReg
            · rw [h3]; simp [regsK, slotSet, hib.symm, heb.symm, hb0]
            · by_cases h4 : j = aReg
              · rw [h4]; simp [regsK, s3, slotSet, hia.symm, hea.symm, hab, ha0]
              · simp [regsK, s3, s2, s1, s0, slotSet, h1, h2, h3, h4]
      have hMov : WRunV hO (wRevMove bReg eReg) param s3 (regsK (k + 1)) 0 ((tl + 1) * (2 * wUnit R X)) := by
        have hm := (wRevMove_runV hO heb.symm param s3 hW3).weaken (b2 := (tl + 1) * (2 * wUnit R X)) (by
          rw [hs3b, lh_unaryWord]; exact Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left (wUnit_mono hT3)))
        rwa [hEndEq] at hm
      refine ⟨unaryWord (idx - (k + 1)), 1, 5 * wPoly R X, hWk, unaryWord_word _, Or.inr rfl,
        by simp [regsK, slotSet, hSub1 hkIdx, unaryWord_succ], ?_, ?_⟩
      · dsimp only [BK]; rw [add_mul k 1 C, one_mul]; apply add_le_add_right; dsimp only [C]
        calc (10 * totLen (regsK k) + 10 * (R : V) + 6) + 5 * wPoly R X
            ≤ wPoly R X + 5 * wPoly R X := add_le_add_left ((wStep_le_wUnit hTk).trans hULeP) _
          _ = 6 * wPoly R X := by rw [show (6 : V) = 1 + 5 by norm_num, add_mul, one_mul]
      · simp only [Arithmetic.one_ne_zero, ↓reduceIte]
        refine (WRunV.popBranch_bit (r := eReg) hW0 (unaryWord_word ⟪hd, tl⟫) (Or.inr rfl)
          (by simp [s0, regsK, slotSet, hei, hEq, adjoin_def, unaryWord_succ])
          (by simpa [Arithmetic.one_ne_zero, s1] using WRunV.seq_cont hUnp (WRunV.seq_cont hClrA hMov))).weaken ?_
        calc (10 * totLen s0 + 10 * (R : V) + 6) + (wPoly R X + ((hd + 1) * wUnit R X + (tl + 1) * (2 * wUnit R X)))
            ≤ wPoly R X + (wPoly R X + (wPoly R X + wPoly R X)) :=
              add_le_add ((wStep_le_wUnit hT0).trans hULeP)
                (add_le_add (le_refl _) (add_le_add (hLinW1 hd (hHdLe.trans heX)) (hLinW tl (hTlLe.trans heX))))
          _ ≤ 5 * wPoly R X := by
              rw [show (5 : V) = 1 + (1 + (1 + (1 + 1))) by norm_num, add_mul, add_mul, add_mul, add_mul, one_mul]
              exact add_le_add_right (add_le_add_right (add_le_add_right le_self_add _) _) _
  have hRegs0 : regsK 0 = regs := by
    funext j; by_cases h1 : j = idxReg
    · rw [h1]; simp [regsK, slotSet, hi]
    · by_cases h2 : j = eReg
      · rw [h2]; simp [regsK, slotSet, hei, he]
      · simp [regsK, slotSet, h1, h2]
  let rMid := slotSet (slotSet regs eReg (unaryWord (tailIter e m))) idxReg 0
  have hWMid : AllWords rMid := allWords_slotSet (allWords_slotSet hW (unaryWord_word _)) word_zero
  have hTMid : totLen rMid ≤ X := totLen_le_mul rMid B fun j => by
    by_cases h1 : j = idxReg
    · rw [h1]; simp [rMid, slotSet, Arithmetic.zero_le]
    · by_cases h2 : j = eReg
      · rw [h2]; simp only [rMid, slotSet, hei, ↓reduceIte, lh_unaryWord]; exact (tailIter_le e m).trans heB
      · simp [rMid, slotSet, h1, h2, hRegB j]
  have hEnd : WRunV hO (.whilePop idxReg
      (.popBranch eReg (wClear idxReg)
        (.seq (wUnaryUnpair eReg aReg bReg mReg oddReg tmpA tmpB flagReg resFlag) (.seq (wClear aReg) (wRevMove bReg eReg)))
        (.seq (wUnaryUnpair eReg aReg bReg mReg oddReg tmpA tmpB flagReg resFlag) (.seq (wClear aReg) (wRevMove bReg eReg))))
      (.popBranch eReg (wClear idxReg)
        (.seq (wUnaryUnpair eReg aReg bReg mReg oddReg tmpA tmpB flagReg resFlag) (.seq (wClear aReg) (wRevMove bReg eReg)))
        (.seq (wUnaryUnpair eReg aReg bReg mReg oddReg tmpA tmpB flagReg resFlag) (.seq (wClear aReg) (wRevMove bReg eReg)))))
      param (regsK m) rMid 0 (2 * C) := by
    by_cases hlt : idx < len e
    · have hmEq : m = idx := by simp only [m, hlt, ↓reduceIte]
      have hEqMid : regsK m = rMid := by
        funext j; by_cases h1 : j = idxReg
        · rw [h1]; simp [regsK, rMid, slotSet, hmEq, Arithmetic.sub_self]
        · simp [regsK, rMid, slotSet, h1]
      rw [hEqMid]
      refine (WRunV.whilePop_empty hO idxReg _ _ param rMid hWMid (by simp [rMid, slotSet])).weaken ?_
      dsimp only [C]
      calc 10 * totLen rMid + 10 * (R : V) + 6 ≤ wPoly R X := (wStep_le_wUnit hTMid).trans hULeP
        _ = 1 * wPoly R X := (one_mul _).symm
        _ ≤ 2 * (6 * wPoly R X) := by rw [← mul_assoc]; exact Arithmetic.mul_le_mul_right (by norm_num)
    · have hmEq : m = len e := by simp only [m, hlt, ↓reduceIte]
      have hTail0 : tailIter e m = 0 := (tailIter_props e m).1.mpr (by rw [hmEq])
      rcases eq_or_lt_of_le (le_of_not_gt hlt) with hEqI | hLtI
      · have hEqMid : regsK m = rMid := by
          funext j; by_cases h1 : j = idxReg
          · rw [h1]; simp [regsK, rMid, slotSet, hmEq, hEqI, Arithmetic.sub_self]
          · simp [regsK, rMid, slotSet, h1]
        rw [hEqMid]
        refine (WRunV.whilePop_empty hO idxReg _ _ param rMid hWMid (by simp [rMid, slotSet])).weaken ?_
        dsimp only [C]
        calc 10 * totLen rMid + 10 * (R : V) + 6 ≤ wPoly R X := (wStep_le_wUnit hTMid).trans hULeP
          _ = 1 * wPoly R X := (one_mul _).symm
          _ ≤ 2 * (6 * wPoly R X) := by rw [← mul_assoc]; exact Arithmetic.mul_le_mul_right (by norm_num)
      · have hWm : AllWords (regsK m) := allWords_slotSet (allWords_slotSet hW (unaryWord_word _)) (unaryWord_word _)
        have hTm : totLen (regsK m) ≤ X := totLen_le_mul _ B (hBoundK m (le_refl _))
        have hSubM : idx - m = (idx - (m + 1)) + 1 := hSub1 (by rwa [hmEq])
        let s0 := slotSet (regsK m) idxReg (unaryWord (idx - (m + 1)))
        have hW0 : AllWords s0 := allWords_slotSet hWm (unaryWord_word _)
        have hT0 : totLen s0 ≤ X := totLen_le_mul s0 B fun j => by
          by_cases h1 : j = idxReg
          · rw [h1]; simp only [s0, slotSet, ↓reduceIte, lh_unaryWord]
            exact (le_trans le_self_add (by rw [sub_add_self_of_le (lt_iff_succ_le.mp (hmEq ▸ hLtI))])).trans hiB
          · simpa [s0, slotSet, h1] using hBoundK m (le_refl _) j
        have hClrI : WRunV hO (wClear idxReg) param s0 rMid 0 ((idx - (m + 1) + 1) * wUnit R X) := by
          have hc := wClear_runV hO idxReg param s0 hW0
          have hEqR : slotSet s0 idxReg 0 = rMid := by
            funext j; by_cases h1 : j = idxReg
            · rw [h1]; simp [rMid, slotSet]
            · simp [rMid, s0, regsK, slotSet, h1]
          rw [hEqR] at hc
          refine hc.weaken ?_; simp only [s0, slotSet, ↓reduceIte, lh_unaryWord]
          apply Arithmetic.mul_le_mul_left; dsimp only [wUnit]
          exact (add_le_add_left (add_le_add_left (Arithmetic.mul_le_mul_left hT0) _) 7).trans
            (add_le_add_right (by norm_num) _)
        refine (WRunV.whilePop_step_cont hWm (unaryWord_word (idx - (m + 1))) (Or.inr rfl)
          (by simp only [regsK, slotSet, ↓reduceIte, hSubM, unaryWord_succ])
          (by
            simp only [Arithmetic.one_ne_zero, ↓reduceIte]
            exact WRunV.popBranch_empty (r := eReg) hW0 (by simp [s0, regsK, slotSet, hei, hTail0]) hClrI)
          ((WRunV.whilePop_empty hO idxReg _ _ param rMid hWMid (by simp [rMid, slotSet])).weaken
            (wStep_le_wUnit hTMid))).weaken ?_
        have hSubLeX : idx - (m + 1) ≤ X :=
          (le_trans le_self_add (by rw [sub_add_self_of_le (lt_iff_succ_le.mp (hmEq ▸ hLtI))])).trans hiX
        dsimp only [C]
        calc (10 * totLen (regsK m) + 10 * (R : V) + 6) +
              ((10 * totLen s0 + 10 * (R : V) + 6) + (idx - (m + 1) + 1) * wUnit R X) + wUnit R X
            ≤ wPoly R X + (wPoly R X + wPoly R X) + wPoly R X :=
              add_le_add (add_le_add ((wStep_le_wUnit hTm).trans hULeP)
                (add_le_add ((wStep_le_wUnit hT0).trans hULeP) (hLinW1 _ hSubLeX))) hULeP
          _ = 4 * wPoly R X := by rw [show (4 : V) = 1 + (1 + 1) + 1 by norm_num, add_mul, add_mul, add_mul, one_mul]
          _ ≤ 2 * (6 * wPoly R X) := by rw [← mul_assoc]; exact Arithmetic.mul_le_mul_right (by norm_num)
  have hLoop := WRunV.whilePop_ind StepDef ⟪packRegs R regs, ⟪e, ⟪idx, C⟫⟫⟫ regsK BK hStepDef hStep hEnd
  rw [hRegs0] at hLoop
  -- Final `readHead` step
  let rFinal := slotSet (slotSet (slotSet (slotSet regs eReg 0) idxReg 0)
    outReg (if idx < len e then unaryWord e.[idx] else 0))
    okReg (if idx < len e then unaryWord 1 else 0)
  have hRead : WRunV hO (.popBranch eReg .nop
      (.seq (wUnaryUnpair eReg outReg bReg mReg oddReg tmpA tmpB flagReg resFlag) (.seq (wClear bReg) (.push okReg true)))
      (.seq (wUnaryUnpair eReg outReg bReg mReg oddReg tmpA tmpB flagReg resFlag) (.seq (wClear bReg) (.push okReg true))))
      param rMid rFinal 0 C := by
    by_cases hlt : idx < len e
    · have hmEq : m = idx := by simp only [m, hlt, ↓reduceIte]
      have hNE : tailIter e idx ≠ 0 := mt (tailIter_props e idx).1.mp (not_le_of_gt hlt)
      rcases nil_or_adjoin (tailIter e idx) with h0 | ⟨hd, tl, hEq⟩
      · exact absurd h0 hNE
      · have hHdEq : hd = e.[idx] := by
          have := (tailIter_props e idx).2; rw [hEq, fstIdx_adjoin] at this; exact this
        have hPairLe : ⟪hd, tl⟫ ≤ e := (le_trans le_self_add (le_of_eq (by rw [hEq, adjoin_def]))).trans (tailIter_le e idx)
        have hHdLe : hd ≤ e := (by simp : hd ≤ ⟪hd, tl⟫).trans hPairLe
        have hTlLe : tl ≤ e := (by simp : tl ≤ ⟪hd, tl⟫).trans hPairLe
        let s1 := slotSet rMid eReg (unaryWord ⟪hd, tl⟫)
        have hW1 : AllWords s1 := allWords_slotSet hWMid (unaryWord_word _)
        have hT1 : totLen s1 ≤ X := totLen_le_mul s1 B fun j => by
          by_cases h1 : j = eReg
          · rw [h1]; simp only [s1, slotSet, ↓reduceIte, lh_unaryWord]; exact hPairLe.trans heB
          · by_cases h2 : j = idxReg
            · rw [h2]; simp [s1, rMid, slotSet, hei.symm, Arithmetic.zero_le]
            · simp [s1, rMid, slotSet, h1, h2, hRegB j]
        have hUnp := (wUnaryUnpair_runV hO hDist9o param s1 ⟪hd, tl⟫ hW1 (by simp [s1, slotSet])
          (by simp [s1, rMid, slotSet, heo.symm, hio.symm, ho0])
          (by simp [s1, rMid, slotSet, heb.symm, hib.symm, hb0])
          (by simp [s1, rMid, slotSet, hem.symm, him.symm, hm0])
          (by simp [s1, rMid, slotSet, heod.symm, hiod.symm, hod0])
          (by simp [s1, rMid, slotSet, heta.symm, hita.symm, hta0])
          (by simp [s1, rMid, slotSet, hetb.symm, hitb.symm, htb0])
          (by simp [s1, rMid, slotSet, hef.symm, hif.symm, hf0])
          (by simp [s1, rMid, slotSet, her.symm, hir.symm, hr0])).weaken (b2 := wPoly R X) (by
            dsimp only [wPoly]; have hP : ⟪hd, tl⟫ ≤ X := hPairLe.trans heX
            refine mul_le_mul_v (add_le_add_left hP 5) (mul_le_mul_v
              (add_le_add_left (Arithmetic.mul_le_mul_left hP) 8)
              (Arithmetic.mul_le_mul_left (wUnit_mono (Arithmetic.mul_le_mul_left (add_le_add_left
                (add_le_add (Arithmetic.mul_le_mul_left (add_le_add_left
                  (add_le_add hT1 (Arithmetic.mul_le_mul_left hP)) 8))
                  (Arithmetic.mul_le_mul_left hP)) 8))))))
        simp only [pi₁_pair, pi₂_pair] at hUnp
        let s2 := slotSet (slotSet (slotSet s1 eReg 0) outReg (unaryWord hd)) bReg (unaryWord tl)
        have hW2 : AllWords s2 := allWords_slotSet (allWords_slotSet (allWords_slotSet hW1 word_zero)
          (unaryWord_word _)) (unaryWord_word _)
        have hT2 : totLen s2 ≤ X := totLen_le_mul s2 B fun j => by
          by_cases h1 : j = bReg
          · rw [h1]; simp only [s2, slotSet, ↓reduceIte, lh_unaryWord]; exact hTlLe.trans heB
          · by_cases h2 : j = outReg
            · rw [h2]; simp only [s2, slotSet, hob, ↓reduceIte, lh_unaryWord]; exact hHdLe.trans heB
            · by_cases h3 : j = eReg
              · rw [h3]; simp [s2, slotSet, heb, heo, Arithmetic.zero_le]
              · by_cases h4 : j = idxReg
                · rw [h4]; simp [s2, s1, rMid, slotSet, hib, hio, hei.symm, Arithmetic.zero_le]
                · simp [s2, s1, rMid, slotSet, h1, h2, h3, h4, hRegB j]
        have hClrB : WRunV hO (wClear bReg) param s2 (slotSet s2 bReg 0) 0 ((tl + 1) * wUnit R X) := by
          have hc := wClear_runV hO bReg param s2 hW2
          refine hc.weaken ?_; simp only [s2, slotSet, ↓reduceIte, lh_unaryWord]
          apply Arithmetic.mul_le_mul_left; dsimp only [wUnit]
          exact (add_le_add_left (add_le_add_left (Arithmetic.mul_le_mul_left hT2) _) 7).trans
            (add_le_add_right (by norm_num) _)
        let s3 := slotSet s2 bReg 0
        have hW3 : AllWords s3 := allWords_slotSet hW2 word_zero
        have hT3 : totLen s3 ≤ X := (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans hT2
        have hpOk : WRunV hO (.push okReg true) param s3 rFinal 0 (wUnit R X) := by
          have hp := (WRunV.push hO okReg true param s3 hW3).weaken (wStep_le_wUnit hT3)
          simp only [↓reduceIte] at hp
          have hEqF : slotSet s3 okReg (s3 okReg ⁀' 1) = rFinal := by
            funext j; by_cases h1 : j = okReg
            · rw [h1]; simp [rFinal, s3, s2, s1, rMid, slotSet, hlt, hokb, hook.symm, heok.symm, hiok.symm, hok0, unaryWord_one]
            · by_cases h2 : j = outReg
              · rw [h2]; dsimp only [rFinal, s3, s2, slotSet]; simp [hlt, hook, hob, hHdEq]
              · by_cases h3 : j = idxReg
                · rw [h3]; simp [rFinal, s3, s2, s1, rMid, slotSet, hiok, hio, hib, hei.symm]
                · by_cases h4 : j = eReg
                  · rw [h4]; simp [rFinal, s3, s2, slotSet, heok, heo, hei, heb]
                  · by_cases h5 : j = bReg
                    · rw [h5]; simp [rFinal, s3, slotSet, hokb.symm, hob.symm, hib.symm, heb.symm, hb0]
                    · simp [rFinal, s3, s2, s1, rMid, slotSet, h1, h2, h3, h4, h5]
          rwa [hEqF] at hp
        refine (WRunV.popBranch_bit (r := eReg) hWMid (unaryWord_word ⟪hd, tl⟫) (Or.inr rfl)
          (by simp [rMid, slotSet, hei, hmEq, hEq, adjoin_def, unaryWord_succ])
          (by simpa [Arithmetic.one_ne_zero, s1] using WRunV.seq_cont hUnp (WRunV.seq_cont hClrB hpOk))).weaken ?_
        dsimp only [C]
        calc (10 * totLen rMid + 10 * (R : V) + 6) + (wPoly R X + ((tl + 1) * wUnit R X + wUnit R X))
            ≤ wPoly R X + (wPoly R X + (wPoly R X + wPoly R X)) :=
              add_le_add ((wStep_le_wUnit hTMid).trans hULeP)
                (add_le_add (le_refl _) (add_le_add (hLinW1 tl (hTlLe.trans heX)) hULeP))
          _ ≤ 6 * wPoly R X := by
              rw [show (6 : V) = 1 + (1 + (1 + (1 + 2))) by norm_num, add_mul, add_mul, add_mul, add_mul, one_mul]
              exact add_le_add_right (add_le_add_right (add_le_add_right le_self_add _) _) _
    · have hmEq : m = len e := by simp only [m, hlt, ↓reduceIte]
      have hTail0 : tailIter e m = 0 := (tailIter_props e m).1.mpr (by rw [hmEq])
      have hEqF : rMid = rFinal := by
        funext j; by_cases h1 : j = okReg
        · rw [h1]; simp [rFinal, rMid, slotSet, hlt, hiok.symm, heok.symm, hok0]
        · by_cases h2 : j = outReg
          · rw [h2]; simp [rFinal, rMid, slotSet, hlt, hook, hio.symm, heo.symm, ho0]
          · by_cases h3 : j = idxReg
            · rw [h3]; simp [rFinal, rMid, slotSet, hiok, hio]
            · by_cases h4 : j = eReg
              · rw [h4]; simp [rFinal, rMid, slotSet, heok, heo, hei, hTail0]
              · simp [rFinal, rMid, slotSet, h1, h2, h3, h4]
      rw [← hEqF]
      refine (WRunV.popBranch_empty (r := eReg) hWMid (by simp [rMid, slotSet, hei, hTail0])
        (WRunV.nop hO param rMid)).weaken ?_
      dsimp only [C]
      calc (10 * totLen rMid + 10 * (R : V) + 6) + 1 ≤ wUnit R X := by
            dsimp only [wUnit]
            calc 10 * totLen rMid + 10 * (R : V) + 6 + 1 = 10 * totLen rMid + 10 * (R : V) + 7 := by rw [add_assoc]; norm_num
              _ ≤ 10 * X + 10 * (R : V) + 10 := add_le_add (add_le_add_left (Arithmetic.mul_le_mul_left hTMid) _) (by norm_num)
        _ ≤ wPoly R X := hULeP
        _ = 1 * wPoly R X := (one_mul _).symm
        _ ≤ 6 * wPoly R X := Arithmetic.mul_le_mul_right (by norm_num)
  refine (WRunV.seq_cont hLoop hRead).weaken ?_
  dsimp only [BK]
  calc m * C + 2 * C + C = (m + 3) * C := by
        rw [show (3 : V) = 2 + 1 by norm_num, add_mul, add_mul, one_mul, add_assoc]
    _ ≤ (e + idx + 5) * C := Arithmetic.mul_le_mul_right (add_le_add (hmIdx.trans le_add_self) (by norm_num))

end Section2BListOps

/-! ## Section 2C: Two-Bit Simulated Tape Operations & Query/Work Extraction -/

/-- Push a fixed ternary symbol `sym ∈ {0, 1, 2}` in two-bit stack order (`0 ↦ 00`, `1 ↦ 01`, `2 ↦ 10`). -/
def wPush2 {R : Nat} (r : Fin R) (sym : Nat) : WProg R :=
  if sym = 2 then .seq (.push r true) (.push r false)
  else if sym = 1 then .seq (.push r false) (.push r true)
  else .seq (.push r false) (.push r false)

/-- Non-destructively branch on the two-bit head register `hReg = enc2Head a`, restoring `hReg`
before running `on0` (`a = 0`), `on1` (`a = 1`), or `on2` (`a = 2`). -/
def wBranch2Head {R : Nat} (hReg : Fin R) (on0 on1 on2 : WProg R) : WProg R :=
  .popBranch hReg .nop
    (.popBranch hReg .nop (.seq (wPush2 hReg 0) on0) (.seq (wPush2 hReg 2) on2))
    (.popBranch hReg .nop (.seq (wPush2 hReg 1) on1) (.seq (wPush2 hReg 1) on1))

/-- Pop the top two-bit symbol from stack `sReg = enc2Tape s` into empty head register `hReg`,
writing `enc2Head (fstIdx s)` (or `enc2Head 0` if empty) and leaving `sReg = enc2Tape (sndIdx s)`. -/
def wPop2ToHead {R : Nat} (sReg hReg : Fin R) : WProg R :=
  .popBranch sReg
    (wPush2 hReg 0)
    (.popBranch sReg (wPush2 hReg 0) (wPush2 hReg 0) (wPush2 hReg 2))
    (.popBranch sReg (wPush2 hReg 1) (wPush2 hReg 1) (wPush2 hReg 1))

/-- Consume two-bit head register `hReg = enc2Head a` and push `a` onto `sReg = enc2Tape s`,
leaving `hReg = 0` and `sReg = enc2Tape (a ∷ s)`. -/
def wMoveHeadToStack {R : Nat} (hReg sReg : Fin R) : WProg R :=
  .popBranch hReg .nop
    (.popBranch hReg .nop (wPush2 sReg 0) (wPush2 sReg 2))
    (.popBranch hReg .nop (wPush2 sReg 1) (wPush2 sReg 1))

/-- Execute a single simulated tape opcode `op ∈ {1..5}` (`1`=left, `2`=right, `3/4/5`=write `0/1/2`)
on two-bit tape registers `(lReg, hReg, rReg)`. -/
def wSimTapeOp {R : Nat} (op : Nat) (lReg hReg rReg : Fin R) : WProg R :=
  match op with
  | 1 => .seq (wMoveHeadToStack hReg rReg) (wPop2ToHead lReg hReg)
  | 2 => .seq (wMoveHeadToStack hReg lReg) (wPop2ToHead rReg hReg)
  | 3 => .seq (wClear hReg) (wPush2 hReg 0)
  | 4 => .seq (wClear hReg) (wPush2 hReg 1)
  | 5 => .seq (wClear hReg) (wPush2 hReg 2)
  | _ => .nop

/-- Extract `queryWordHFS (fstIdx s) (sndIdx s)` from `src = enc2Tape s` (consuming `src := 0`)
and append it onto `dst`. Used for both `cfgQueryWord` and `readWorkWord`. -/
def wExtractFromEnc2 {R : Nat} (src dst : Fin R) : WProg R :=
  .whilePop src
    (.popBranch src .nop (wClear src) (.push dst true))
    (.popBranch src .nop (.push dst false) (.push dst false))

/-- Initialize the simulated work tape `(wL, wH, wR)` from `xSrc = x` (preserving `xSrc` via copy
into `tmpCopy`, using `tmpAux`), setting `wL = 0`, `wH = enc2Head (fstIdx (input x))`, and
`wR = enc2Tape (sndIdx (input x))`. -/
def wInitWorkTape {R : Nat} (xSrc tmpCopy tmpAux wH wR : Fin R) : WProg R :=
  .seq (wCopy xSrc tmpCopy tmpAux) <|
  .seq (.whilePop tmpCopy (wPush2 wR 1) (wPush2 wR 2)) (wPop2ToHead wR wH)

section Section2CTapeProofs
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]

/-- Predicate asserting that every symbol in cons-coded tape list `s` lies in `{0, 1, 2}`. -/
def TapeSymsLt3 (s : V) : Prop := ∀ i : V, i < len s → s.[i] < 3

/-- The empty tape satisfies `TapeSymsLt3`. -/
theorem tapeSymsLt3_zero : TapeSymsLt3 (0 : V) := fun _ hi => absurd hi (not_lt_of_ge (by simp [Arithmetic.zero_le]))

/-- Adjoining `a < 3` preserves `TapeSymsLt3`. -/
theorem tapeSymsLt3_adjoin {a s : V} (ha : a < 3) (hs : TapeSymsLt3 s) : TapeSymsLt3 (a ∷ s) := by
  intro i hi; rw [len_adjoin] at hi
  rcases zero_or_succ i with rfl | ⟨i', rfl⟩
  · simpa using ha
  · rw [nth_adjoin_succ]; exact hs i' ((add_lt_add_iff_right 1).mp hi)

/-- Head and tail of a `TapeSymsLt3` list satisfy `fstIdx s < 3` and `TapeSymsLt3 (sndIdx s)`. -/
theorem tapeSymsLt3_head_tail {s : V} (hs : TapeSymsLt3 s) : fstIdx s < 3 ∧ TapeSymsLt3 (sndIdx s) := by
  ul_fast_pa V
  rcases nil_or_adjoin s with rfl | ⟨a, tl, rfl⟩
  · exact ⟨by simp [fstIdx, pi₁_zero], by simp [sndIdx, pi₂_zero, tapeSymsLt3_zero]⟩
  · refine ⟨by simpa using hs 0 (by rw [len_adjoin]; exact lt_of_le_of_lt (Arithmetic.zero_le _) (lt_add_one _)), fun i hi => ?_⟩
    rw [sndIdx_adjoin] at hi ⊢
    simpa [nth_adjoin_succ] using hs (i + 1) (by rw [len_adjoin]; exact add_lt_add_left hi 1)

/-- `input x` has all symbols `< 3` whenever `Word x`. -/
theorem tapeSymsLt3_input {x : V} (hx : Word x) : TapeSymsLt3 (input x) := by
  ul_fast_pa V
  intro i hi
  rw [input_length] at hi
  rw [input_nth x i hi, norm_of_word hx]
  have h2 := hx.2 i (by rwa [← length_of_word hx])
  rw [show (3 : V) = 2 + 1 by norm_num]
  exact add_lt_add_left h2 1

/-- `wPush2 r sym` appends the 2-bit encoding of `sym` onto `regs r` in `2 * wUnit R (totLen regs + 2)`. -/
theorem wPush2_runV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} (r : Fin R) (sym : Nat)
    (param : V) (regs : Fin R → V) (hW : AllWords regs) :
    WRunV hO (wPush2 r sym) param regs (slotSet regs r (push2Sym (regs r) (sym : V))) 0
      (2 * wUnit R (totLen regs + 2)) := by
  ul_fast_pa V
  have hStep : ∀ b1 b2 : Bool,
      WRunV hO (.seq (.push r b1) (.push r b2)) param regs
        (slotSet regs r ((regs r ⁀' (if b1 then 1 else 0)) ⁀' (if b2 then 1 else 0))) 0
        (2 * wUnit R (totLen regs + 2)) := fun b1 b2 => by
    have hp1 := (WRunV.push hO r b1 param regs hW).weaken (wStep_le_wUnit (le_self_add : totLen regs ≤ totLen regs + 2))
    let s1 := slotSet regs r (regs r ⁀' (if b1 then 1 else 0))
    have hW1 : AllWords s1 := allWords_slotSet hW ((hW r).append (by cases b1 <;> norm_num))
    have hT1 : totLen s1 ≤ totLen regs + 2 := by
      have := totLen_slotSet_add regs r (regs r ⁀' (if b1 then 1 else 0))
      rw [(hW r).1.lh_seqCons] at this
      have hsub : totLen s1 ≤ totLen regs + 1 := by
        have hle := lh_slot_le_totLen regs r
        have hstep : totLen s1 + lh (regs r) ≤ (totLen regs + 1) + lh (regs r) :=
          le_of_eq (by rw [this]; ac_rfl)
        exact (add_le_add_iff_right _).mp hstep
      exact hsub.trans (add_le_add_right (by norm_num) _)
    have hp2 := (WRunV.push hO r b2 param s1 hW1).weaken (wStep_le_wUnit hT1)
    have hEq : slotSet s1 r (s1 r ⁀' (if b2 then 1 else 0)) =
        slotSet regs r ((regs r ⁀' (if b1 then 1 else 0)) ⁀' (if b2 then 1 else 0)) := by
      funext j; by_cases hj : j = r <;> simp [s1, slotSet, hj]
    rw [hEq] at hp2
    simpa [two_mul] using WRunV.seq_cont hp1 hp2
  unfold wPush2 push2Sym
  by_cases h2 : sym = 2
  · subst h2; simp only [↓reduceIte, Nat.cast_ofNat]
    simpa using hStep true false
  · by_cases h1 : sym = 1
    · subst h1
      have h12 : (1 : V) ≠ 2 := by norm_num
      simp only [h2, h12, ↓reduceIte, Nat.cast_one]
      simpa using hStep false true
    · have hne2 : (sym : V) ≠ 2 := by exact_mod_cast h2
      have hne1 : (sym : V) ≠ 1 := by exact_mod_cast h1
      simp only [h2, h1, hne2, hne1, ↓reduceIte]
      simpa using hStep false false

/-- `wBranch2Head` dispatches on `a < 3` from `hReg = enc2Head a`, restoring `hReg` unchanged. -/
theorem wBranch2Head_runV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} (hReg : Fin R) (on0 on1 on2 : WProg R)
    (param : V) (regs regs' : Fin R → V) (a B : V) (o : Fin 3) (hW : AllWords regs)
    (ha : a < 3) (hh : regs hReg = enc2Head a)
    (hRun : WRunV hO (if a = 0 then on0 else if a = 1 then on1 else on2) param regs regs' o B) :
    WRunV hO (wBranch2Head hReg on0 on1 on2) param regs regs' o (4 * wUnit R (totLen regs + 2) + B) := by
  ul_fast_pa V
  have h10 : (1 : V) ≠ 0 := Arithmetic.one_ne_zero
  have h20 : (2 : V) ≠ 0 := by norm_num
  have h21 : (2 : V) ≠ 1 := by norm_num
  have hT0 : totLen regs ≤ totLen regs + 2 := le_self_add
  have hCases : a = 0 ∨ a = 1 ∨ a = 2 := by
    rcases zero_or_succ a with rfl | ⟨a1, rfl⟩
    · exact Or.inl rfl
    · rcases zero_or_succ a1 with rfl | ⟨a2, rfl⟩
      · exact Or.inr (Or.inl (by simp))
      · rcases zero_or_succ a2 with rfl | ⟨a3, rfl⟩
        · exact Or.inr (Or.inr (by rw [zero_add, one_add_one_eq_two]))
        · exfalso; refine not_le_of_gt ha ?_
          rw [show (3 : V) = 0 + 1 + 1 + 1 by norm_num]
          exact add_le_add_left (add_le_add_left (add_le_add_left (Arithmetic.zero_le a3) 1) 1) 1
  rcases hCases with rfl | rfl | rfl
  · simp only [↓reduceIte] at hRun
    have hhh : regs hReg = (0 ⁀' 0) ⁀' 0 := by rw [hh]; simp [enc2Head, push2Sym]
    let s1 := slotSet regs hReg (0 ⁀' 0)
    have hW1 : AllWords s1 := allWords_slotSet hW (word_zero.append (by norm_num))
    have hT1 : totLen s1 ≤ totLen regs + 2 := (totLen_slotSet_le_of_le (by
      rw [hhh, (word_zero.append (by norm_num)).1.lh_seqCons]; exact le_self_add)).trans hT0
    let s2 := slotSet s1 hReg 0
    have hW2 : AllWords s2 := allWords_slotSet hW1 word_zero
    have hT2 : totLen s2 ≤ totLen regs := (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans
      (totLen_slotSet_le_of_le (by rw [hhh, (word_zero.append (by norm_num)).1.lh_seqCons]; exact le_self_add))
    have hp0 := (wPush2_runV hO hReg 0 param s2 hW2).weaken (Arithmetic.mul_le_mul_left (wUnit_mono (add_le_add_left hT2 2)))
    simp only [Nat.cast_zero] at hp0
    have hEqR : slotSet s2 hReg (push2Sym (s2 hReg) (0 : V)) = regs := by
      funext j; by_cases hj : j = hReg
      · rw [hj]; simp [s2, s1, slotSet, hhh, push2Sym]
      · simp [s2, s1, slotSet, hj]
    rw [hEqR] at hp0
    refine (WRunV.popBranch_bit (r := hReg) hW (word_zero.append (by norm_num)) (Or.inl rfl) hhh
      (by
        simp only [↓reduceIte]
        exact WRunV.popBranch_bit (r := hReg) hW1 word_zero (Or.inl rfl) (by simp [s1, slotSet])
          (by simpa [s2] using WRunV.seq_cont hp0 hRun))).weaken ?_
    calc (10 * totLen regs + 10 * (R : V) + 6) +
          ((10 * totLen s1 + 10 * (R : V) + 6) + (2 * wUnit R (totLen regs + 2) + B))
        ≤ wUnit R (totLen regs + 2) + (wUnit R (totLen regs + 2) + (2 * wUnit R (totLen regs + 2) + B)) :=
          add_le_add (wStep_le_wUnit hT0) (add_le_add (wStep_le_wUnit hT1) (le_refl _))
      _ = 4 * wUnit R (totLen regs + 2) + B := by
          rw [show (4 : V) = 1 + (1 + 2) by norm_num, add_mul, add_mul, one_mul]; ac_rfl
  · simp only [h10, ↓reduceIte] at hRun
    have hhh : regs hReg = (0 ⁀' 0) ⁀' 1 := by rw [hh]; simp [enc2Head, push2Sym, h21.symm]
    let s1 := slotSet regs hReg (0 ⁀' 0)
    have hW1 : AllWords s1 := allWords_slotSet hW (word_zero.append (by norm_num))
    have hT1 : totLen s1 ≤ totLen regs + 2 := (totLen_slotSet_le_of_le (by
      rw [hhh, (word_zero.append (by norm_num)).1.lh_seqCons]; exact le_self_add)).trans hT0
    let s2 := slotSet s1 hReg 0
    have hW2 : AllWords s2 := allWords_slotSet hW1 word_zero
    have hT2 : totLen s2 ≤ totLen regs := (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans
      (totLen_slotSet_le_of_le (by rw [hhh, (word_zero.append (by norm_num)).1.lh_seqCons]; exact le_self_add))
    have hp1 := (wPush2_runV hO hReg 1 param s2 hW2).weaken (Arithmetic.mul_le_mul_left (wUnit_mono (add_le_add_left hT2 2)))
    simp only [Nat.cast_one] at hp1
    have hEqR : slotSet s2 hReg (push2Sym (s2 hReg) (1 : V)) = regs := by
      funext j; by_cases hj : j = hReg
      · rw [hj]; simp [s2, s1, slotSet, hhh, push2Sym, h21.symm]
      · simp [s2, s1, slotSet, hj]
    rw [hEqR] at hp1
    refine (WRunV.popBranch_bit (r := hReg) hW (word_zero.append (by norm_num)) (Or.inr rfl) hhh
      (by
        simp only [h10, ↓reduceIte]
        exact WRunV.popBranch_bit (r := hReg) hW1 word_zero (Or.inl rfl) (by simp [s1, slotSet])
          (by simpa [s2] using WRunV.seq_cont hp1 hRun))).weaken ?_
    calc (10 * totLen regs + 10 * (R : V) + 6) +
          ((10 * totLen s1 + 10 * (R : V) + 6) + (2 * wUnit R (totLen regs + 2) + B))
        ≤ wUnit R (totLen regs + 2) + (wUnit R (totLen regs + 2) + (2 * wUnit R (totLen regs + 2) + B)) :=
          add_le_add (wStep_le_wUnit hT0) (add_le_add (wStep_le_wUnit hT1) (le_refl _))
      _ = 4 * wUnit R (totLen regs + 2) + B := by
          rw [show (4 : V) = 1 + (1 + 2) by norm_num, add_mul, add_mul, one_mul]; ac_rfl
  · simp only [h20, h21, ↓reduceIte] at hRun
    have hhh : regs hReg = (0 ⁀' 1) ⁀' 0 := by rw [hh]; simp [enc2Head, push2Sym]
    let s1 := slotSet regs hReg (0 ⁀' 1)
    have hW1 : AllWords s1 := allWords_slotSet hW (word_zero.append (by norm_num))
    have hT1 : totLen s1 ≤ totLen regs + 2 := (totLen_slotSet_le_of_le (by
      rw [hhh, (word_zero.append (by norm_num)).1.lh_seqCons]; exact le_self_add)).trans hT0
    let s2 := slotSet s1 hReg 0
    have hW2 : AllWords s2 := allWords_slotSet hW1 word_zero
    have hT2 : totLen s2 ≤ totLen regs := (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans
      (totLen_slotSet_le_of_le (by rw [hhh, (word_zero.append (by norm_num)).1.lh_seqCons]; exact le_self_add))
    have hp2 := (wPush2_runV hO hReg 2 param s2 hW2).weaken (Arithmetic.mul_le_mul_left (wUnit_mono (add_le_add_left hT2 2)))
    simp only [Nat.cast_ofNat] at hp2
    have hEqR : slotSet s2 hReg (push2Sym (s2 hReg) (2 : V)) = regs := by
      funext j; by_cases hj : j = hReg
      · rw [hj]; simp [s2, s1, slotSet, hhh, push2Sym]
      · simp [s2, s1, slotSet, hj]
    rw [hEqR] at hp2
    refine (WRunV.popBranch_bit (r := hReg) hW (word_zero.append (by norm_num)) (Or.inl rfl) hhh
      (by
        simp only [↓reduceIte]
        exact WRunV.popBranch_bit (r := hReg) hW1 word_zero (Or.inr rfl) (by simp [s1, slotSet])
          (by simpa [h10, s2] using WRunV.seq_cont hp2 hRun))).weaken ?_
    calc (10 * totLen regs + 10 * (R : V) + 6) +
          ((10 * totLen s1 + 10 * (R : V) + 6) + (2 * wUnit R (totLen regs + 2) + B))
        ≤ wUnit R (totLen regs + 2) + (wUnit R (totLen regs + 2) + (2 * wUnit R (totLen regs + 2) + B)) :=
          add_le_add (wStep_le_wUnit hT0) (add_le_add (wStep_le_wUnit hT1) (le_refl _))
      _ = 4 * wUnit R (totLen regs + 2) + B := by
          rw [show (4 : V) = 1 + (1 + 2) by norm_num, add_mul, add_mul, one_mul]; ac_rfl

/-- `wPop2ToHead` pops `fstIdx s` from `sReg = enc2Tape s` into empty `hReg` in `4 * wUnit R (totLen regs + 2)`. -/
theorem wPop2ToHead_runV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} {sReg hReg : Fin R} (hne : sReg ≠ hReg)
    (param : V) (regs : Fin R → V) (s : V) (hW : AllWords regs) (hs3 : TapeSymsLt3 s)
    (hs : regs sReg = enc2Tape s) (hh0 : regs hReg = 0) :
    WRunV hO (wPop2ToHead sReg hReg) param regs
      (slotSet (slotSet regs sReg (enc2Tape (sndIdx s))) hReg (enc2Head (fstIdx s))) 0
      (4 * wUnit R (totLen regs + 2)) := by
  ul_fast_pa V
  have h10 : (1 : V) ≠ 0 := Arithmetic.one_ne_zero
  have h21 : (2 : V) ≠ 1 := by norm_num
  have hT0 : totLen regs ≤ totLen regs + 2 := le_self_add
  rcases nil_or_adjoin s with rfl | ⟨a, tl, rfl⟩
  · have hp0 := wPush2_runV hO hReg 0 param regs hW
    simp only [Nat.cast_zero] at hp0
    have hEq : slotSet regs hReg (push2Sym (regs hReg) (0 : V)) =
        slotSet (slotSet regs sReg (enc2Tape (sndIdx 0))) hReg (enc2Head (fstIdx 0)) := by
      funext j; by_cases h1 : j = hReg
      · rw [h1]; simp [slotSet, hh0, enc2Head, fstIdx, pi₁_zero]
      · by_cases h2 : j = sReg
        · rw [h2]; simp [slotSet, hne, hs, sndIdx, pi₂_zero]
        · simp [slotSet, h1, h2]
    rw [hEq] at hp0
    refine (WRunV.popBranch_empty (r := sReg) hW (by simp [hs]) hp0).weaken ?_
    rw [show (4 : V) = 1 + (2 + 1) by norm_num, add_mul, add_mul, one_mul]
    exact add_le_add (wStep_le_wUnit hT0) le_self_add
  · have ha3 : a < 3 := by
      have := (tapeSymsLt3_head_tail hs3).1; simpa [fstIdx_adjoin] using this
    have hTlW : Word (enc2Tape tl) := (enc2Tape_word_and_lh tl).1
    have hCases : a = 0 ∨ a = 1 ∨ a = 2 := by
      rcases zero_or_succ a with rfl | ⟨a1, rfl⟩
      · exact Or.inl rfl
      · rcases zero_or_succ a1 with rfl | ⟨a2, rfl⟩
        · exact Or.inr (Or.inl (by simp))
        · rcases zero_or_succ a2 with rfl | ⟨a3, rfl⟩
          · exact Or.inr (Or.inr (by rw [zero_add, one_add_one_eq_two]))
          · exfalso; refine not_le_of_gt ha3 ?_
            rw [show (3 : V) = 0 + 1 + 1 + 1 by norm_num]
            exact add_le_add_left (add_le_add_left (add_le_add_left (Arithmetic.zero_le a3) 1) 1) 1
    rcases hCases with rfl | rfl | rfl
    · have hss : regs sReg = (enc2Tape tl ⁀' 0) ⁀' 0 := by rw [hs, enc2Tape_adjoin]; simp [push2Sym]
      let s1 := slotSet regs sReg (enc2Tape tl ⁀' 0)
      have hW1 : AllWords s1 := allWords_slotSet hW (hTlW.append (by norm_num))
      have hT1 : totLen s1 ≤ totLen regs := totLen_slotSet_le_of_le (by
        rw [hss, (hTlW.append (by norm_num)).1.lh_seqCons]; exact le_self_add)
      let s2 := slotSet s1 sReg (enc2Tape tl)
      have hW2 : AllWords s2 := allWords_slotSet hW1 hTlW
      have hT2 : totLen s2 ≤ totLen regs := (totLen_slotSet_le_of_le (by
        simp only [s1, slotSet, ↓reduceIte, hTlW.1.lh_seqCons]; exact le_self_add)).trans hT1
      have hp0 := (wPush2_runV hO hReg 0 param s2 hW2).weaken (Arithmetic.mul_le_mul_left (wUnit_mono (add_le_add_left hT2 2)))
      simp only [Nat.cast_zero] at hp0
      have hEq : slotSet s2 hReg (push2Sym (s2 hReg) (0 : V)) =
          slotSet (slotSet regs sReg (enc2Tape (sndIdx (0 ∷ tl)))) hReg (enc2Head (fstIdx (0 ∷ tl))) := by
        funext j; by_cases h1 : j = hReg
        · rw [h1]; simp [s2, s1, slotSet, hne.symm, hh0, enc2Head]
        · by_cases h2 : j = sReg
          · rw [h2]; simp [s2, s1, slotSet, hne]
          · simp [s2, s1, slotSet, h1, h2]
      rw [hEq] at hp0
      refine (WRunV.popBranch_bit (r := sReg) hW (hTlW.append (by norm_num)) (Or.inl rfl) hss
        (by
          simp only [↓reduceIte]
          exact WRunV.popBranch_bit (r := sReg) hW1 hTlW (Or.inl rfl) (by simp [s1, slotSet])
            (by simpa [s2] using hp0))).weaken ?_
      rw [show (4 : V) = 1 + (1 + 2) by norm_num, add_mul, add_mul, one_mul]
      exact add_le_add (wStep_le_wUnit hT0) (add_le_add (wStep_le_wUnit (hT1.trans hT0)) (le_refl _))
    · have hss : regs sReg = (enc2Tape tl ⁀' 0) ⁀' 1 := by rw [hs, enc2Tape_adjoin]; simp [push2Sym, h21.symm]
      let s1 := slotSet regs sReg (enc2Tape tl ⁀' 0)
      have hW1 : AllWords s1 := allWords_slotSet hW (hTlW.append (by norm_num))
      have hT1 : totLen s1 ≤ totLen regs := totLen_slotSet_le_of_le (by
        rw [hss, (hTlW.append (by norm_num)).1.lh_seqCons]; exact le_self_add)
      let s2 := slotSet s1 sReg (enc2Tape tl)
      have hW2 : AllWords s2 := allWords_slotSet hW1 hTlW
      have hT2 : totLen s2 ≤ totLen regs := (totLen_slotSet_le_of_le (by
        simp only [s1, slotSet, ↓reduceIte, hTlW.1.lh_seqCons]; exact le_self_add)).trans hT1
      have hp1 := (wPush2_runV hO hReg 1 param s2 hW2).weaken (Arithmetic.mul_le_mul_left (wUnit_mono (add_le_add_left hT2 2)))
      simp only [Nat.cast_one] at hp1
      have hEq : slotSet s2 hReg (push2Sym (s2 hReg) (1 : V)) =
          slotSet (slotSet regs sReg (enc2Tape (sndIdx (1 ∷ tl)))) hReg (enc2Head (fstIdx (1 ∷ tl))) := by
        funext j; by_cases h1 : j = hReg
        · rw [h1]; simp [s2, s1, slotSet, hne.symm, hh0, enc2Head]
        · by_cases h2 : j = sReg
          · rw [h2]; simp [s2, s1, slotSet, hne]
          · simp [s2, s1, slotSet, h1, h2]
      rw [hEq] at hp1
      refine (WRunV.popBranch_bit (r := sReg) hW (hTlW.append (by norm_num)) (Or.inr rfl) hss
        (by
          simp only [h10, ↓reduceIte]
          exact WRunV.popBranch_bit (r := sReg) hW1 hTlW (Or.inl rfl) (by simp [s1, slotSet])
            (by simpa [s2] using hp1))).weaken ?_
      rw [show (4 : V) = 1 + (1 + 2) by norm_num, add_mul, add_mul, one_mul]
      exact add_le_add (wStep_le_wUnit hT0) (add_le_add (wStep_le_wUnit (hT1.trans hT0)) (le_refl _))
    · have hss : regs sReg = (enc2Tape tl ⁀' 1) ⁀' 0 := by rw [hs, enc2Tape_adjoin]; simp [push2Sym]
      let s1 := slotSet regs sReg (enc2Tape tl ⁀' 1)
      have hW1 : AllWords s1 := allWords_slotSet hW (hTlW.append (by norm_num))
      have hT1 : totLen s1 ≤ totLen regs := totLen_slotSet_le_of_le (by
        rw [hss, (hTlW.append (by norm_num)).1.lh_seqCons]; exact le_self_add)
      let s2 := slotSet s1 sReg (enc2Tape tl)
      have hW2 : AllWords s2 := allWords_slotSet hW1 hTlW
      have hT2 : totLen s2 ≤ totLen regs := (totLen_slotSet_le_of_le (by
        simp only [s1, slotSet, ↓reduceIte, hTlW.1.lh_seqCons]; exact le_self_add)).trans hT1
      have hp2 := (wPush2_runV hO hReg 2 param s2 hW2).weaken (Arithmetic.mul_le_mul_left (wUnit_mono (add_le_add_left hT2 2)))
      simp only [Nat.cast_ofNat] at hp2
      have hEq : slotSet s2 hReg (push2Sym (s2 hReg) (2 : V)) =
          slotSet (slotSet regs sReg (enc2Tape (sndIdx (2 ∷ tl)))) hReg (enc2Head (fstIdx (2 ∷ tl))) := by
        funext j; by_cases h1 : j = hReg
        · rw [h1]; simp [s2, s1, slotSet, hne.symm, hh0, enc2Head]
        · by_cases h2 : j = sReg
          · rw [h2]; simp [s2, s1, slotSet, hne]
          · simp [s2, s1, slotSet, h1, h2]
      rw [hEq] at hp2
      refine (WRunV.popBranch_bit (r := sReg) hW (hTlW.append (by norm_num)) (Or.inl rfl) hss
        (by
          simp only [↓reduceIte]
          exact WRunV.popBranch_bit (r := sReg) hW1 hTlW (Or.inr rfl) (by simp [s1, slotSet])
            (by simpa [h10, s2] using hp2))).weaken ?_
      rw [show (4 : V) = 1 + (1 + 2) by norm_num, add_mul, add_mul, one_mul]
      exact add_le_add (wStep_le_wUnit hT0) (add_le_add (wStep_le_wUnit (hT1.trans hT0)) (le_refl _))

/-- `wMoveHeadToStack` moves `hReg = enc2Head a` onto `sReg = enc2Tape s` in `4 * wUnit R (totLen regs + 2)`. -/
theorem wMoveHeadToStack_runV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} {hReg sReg : Fin R} (hne : hReg ≠ sReg)
    (param : V) (regs : Fin R → V) (a s : V) (hW : AllWords regs) (ha3 : a < 3)
    (hh : regs hReg = enc2Head a) (hs : regs sReg = enc2Tape s) :
    WRunV hO (wMoveHeadToStack hReg sReg) param regs
      (slotSet (slotSet regs hReg 0) sReg (enc2Tape (a ∷ s))) 0
      (4 * wUnit R (totLen regs + 2)) := by
  ul_fast_pa V
  have h10 : (1 : V) ≠ 0 := Arithmetic.one_ne_zero
  have h21 : (2 : V) ≠ 1 := by norm_num
  have hT0 : totLen regs ≤ totLen regs + 2 := le_self_add
  have hCases : a = 0 ∨ a = 1 ∨ a = 2 := by
    rcases zero_or_succ a with rfl | ⟨a1, rfl⟩
    · exact Or.inl rfl
    · rcases zero_or_succ a1 with rfl | ⟨a2, rfl⟩
      · exact Or.inr (Or.inl (by simp))
      · rcases zero_or_succ a2 with rfl | ⟨a3, rfl⟩
        · exact Or.inr (Or.inr (by rw [zero_add, one_add_one_eq_two]))
        · exfalso; refine not_le_of_gt ha3 ?_
          rw [show (3 : V) = 0 + 1 + 1 + 1 by norm_num]
          exact add_le_add_left (add_le_add_left (add_le_add_left (Arithmetic.zero_le a3) 1) 1) 1
  rcases hCases with rfl | rfl | rfl
  · have hhh : regs hReg = (0 ⁀' 0) ⁀' 0 := by rw [hh]; simp [enc2Head, push2Sym]
    let s1 := slotSet regs hReg (0 ⁀' 0)
    have hW1 : AllWords s1 := allWords_slotSet hW (word_zero.append (by norm_num))
    have hT1 : totLen s1 ≤ totLen regs := totLen_slotSet_le_of_le (by
      rw [hhh, (word_zero.append (by norm_num)).1.lh_seqCons]; exact le_self_add)
    let s2 := slotSet s1 hReg 0
    have hW2 : AllWords s2 := allWords_slotSet hW1 word_zero
    have hT2 : totLen s2 ≤ totLen regs := (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans hT1
    have hp := (wPush2_runV hO sReg 0 param s2 hW2).weaken (Arithmetic.mul_le_mul_left (wUnit_mono (add_le_add_left hT2 2)))
    simp only [Nat.cast_zero] at hp
    have hEq : slotSet s2 sReg (push2Sym (s2 sReg) (0 : V)) =
        slotSet (slotSet regs hReg 0) sReg (enc2Tape (0 ∷ s)) := by
      funext j; by_cases h1 : j = sReg
      · rw [h1]; simp [s2, s1, slotSet, hne.symm, hs, enc2Tape_adjoin]
      · by_cases h2 : j = hReg
        · rw [h2]; simp [s2, s1, slotSet, hne]
        · simp [s2, s1, slotSet, h1, h2]
    rw [hEq] at hp
    refine (WRunV.popBranch_bit (r := hReg) hW (word_zero.append (by norm_num)) (Or.inl rfl) hhh
      (by
        simp only [↓reduceIte]
        exact WRunV.popBranch_bit (r := hReg) hW1 word_zero (Or.inl rfl) (by simp [s1, slotSet])
          (by simpa [s2] using hp))).weaken ?_
    rw [show (4 : V) = 1 + (1 + 2) by norm_num, add_mul, add_mul, one_mul]
    exact add_le_add (wStep_le_wUnit hT0) (add_le_add (wStep_le_wUnit (hT1.trans hT0)) (le_refl _))
  · have hhh : regs hReg = (0 ⁀' 0) ⁀' 1 := by rw [hh]; simp [enc2Head, push2Sym, h21.symm]
    let s1 := slotSet regs hReg (0 ⁀' 0)
    have hW1 : AllWords s1 := allWords_slotSet hW (word_zero.append (by norm_num))
    have hT1 : totLen s1 ≤ totLen regs := totLen_slotSet_le_of_le (by
      rw [hhh, (word_zero.append (by norm_num)).1.lh_seqCons]; exact le_self_add)
    let s2 := slotSet s1 hReg 0
    have hW2 : AllWords s2 := allWords_slotSet hW1 word_zero
    have hT2 : totLen s2 ≤ totLen regs := (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans hT1
    have hp := (wPush2_runV hO sReg 1 param s2 hW2).weaken (Arithmetic.mul_le_mul_left (wUnit_mono (add_le_add_left hT2 2)))
    simp only [Nat.cast_one] at hp
    have hEq : slotSet s2 sReg (push2Sym (s2 sReg) (1 : V)) =
        slotSet (slotSet regs hReg 0) sReg (enc2Tape (1 ∷ s)) := by
      funext j; by_cases h1 : j = sReg
      · rw [h1]; simp [s2, s1, slotSet, hne.symm, hs, enc2Tape_adjoin]
      · by_cases h2 : j = hReg
        · rw [h2]; simp [s2, s1, slotSet, hne]
        · simp [s2, s1, slotSet, h1, h2]
    rw [hEq] at hp
    refine (WRunV.popBranch_bit (r := hReg) hW (word_zero.append (by norm_num)) (Or.inr rfl) hhh
      (by
        simp only [h10, ↓reduceIte]
        exact WRunV.popBranch_bit (r := hReg) hW1 word_zero (Or.inl rfl) (by simp [s1, slotSet])
          (by simpa [s2] using hp))).weaken ?_
    rw [show (4 : V) = 1 + (1 + 2) by norm_num, add_mul, add_mul, one_mul]
    exact add_le_add (wStep_le_wUnit hT0) (add_le_add (wStep_le_wUnit (hT1.trans hT0)) (le_refl _))
  · have hhh : regs hReg = (0 ⁀' 1) ⁀' 0 := by rw [hh]; simp [enc2Head, push2Sym]
    let s1 := slotSet regs hReg (0 ⁀' 1)
    have hW1 : AllWords s1 := allWords_slotSet hW (word_zero.append (by norm_num))
    have hT1 : totLen s1 ≤ totLen regs := totLen_slotSet_le_of_le (by
      rw [hhh, (word_zero.append (by norm_num)).1.lh_seqCons]; exact le_self_add)
    let s2 := slotSet s1 hReg 0
    have hW2 : AllWords s2 := allWords_slotSet hW1 word_zero
    have hT2 : totLen s2 ≤ totLen regs := (totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])).trans hT1
    have hp := (wPush2_runV hO sReg 2 param s2 hW2).weaken (Arithmetic.mul_le_mul_left (wUnit_mono (add_le_add_left hT2 2)))
    simp only [Nat.cast_ofNat] at hp
    have hEq : slotSet s2 sReg (push2Sym (s2 sReg) (2 : V)) =
        slotSet (slotSet regs hReg 0) sReg (enc2Tape (2 ∷ s)) := by
      funext j; by_cases h1 : j = sReg
      · rw [h1]; simp [s2, s1, slotSet, hne.symm, hs, enc2Tape_adjoin]
      · by_cases h2 : j = hReg
        · rw [h2]; simp [s2, s1, slotSet, hne]
        · simp [s2, s1, slotSet, h1, h2]
    rw [hEq] at hp
    refine (WRunV.popBranch_bit (r := hReg) hW (word_zero.append (by norm_num)) (Or.inl rfl) hhh
      (by
        simp only [↓reduceIte]
        exact WRunV.popBranch_bit (r := hReg) hW1 word_zero (Or.inr rfl) (by simp [s1, slotSet])
          (by simpa [h10, s2] using hp))).weaken ?_
    rw [show (4 : V) = 1 + (1 + 2) by norm_num, add_mul, add_mul, one_mul]
    exact add_le_add (wStep_le_wUnit hT0) (add_le_add (wStep_le_wUnit (hT1.trans hT0)) (le_refl _))

/-- `wSimTapeOp op` reproduces `ArithmeticExecution.action` on a two-bit encoded tape `(l, h, r)`
in `8 * wUnit R (totLen regs + 4)` steps. -/
theorem wSimTapeOp_runV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} {lReg hReg rReg : Fin R}
    (hlh : lReg ≠ hReg) (hlr : lReg ≠ rReg) (hhr : hReg ≠ rReg) (op : Nat) (hop : 1 ≤ op ∧ op ≤ 5)
    (param : V) (regs : Fin R → V) (l h r : V) (hW : AllWords regs)
    (hl3 : TapeSymsLt3 l) (hh3 : h < 3) (hr3 : TapeSymsLt3 r)
    (hl : regs lReg = enc2Tape l) (hh : regs hReg = enc2Head h) (hr : regs rReg = enc2Tape r) :
    let t' := π₂ (PNP.ArithmeticExecution.action 0 (op : V) ⟪0, pack l h r⟫)
    WRunV hO (wSimTapeOp op lReg hReg rReg) param regs
      (slotSet (slotSet (slotSet regs lReg (enc2Tape (program t'))) hReg (enc2Head (coefficient t')))
        rReg (enc2Tape (exponent t'))) 0 (8 * wUnit R (totLen regs + 4)) := by
  ul_fast_pa V
  have hT_add2 : totLen regs + 2 ≤ totLen regs + 4 := add_le_add_right (by norm_num) _
  match op, hop with
  | 0, h => omega
  | 1, _ =>
    -- op = 1 (left)
    have ht' : π₂ (PNP.ArithmeticExecution.action 0 (1 : V) ⟪0, pack l h r⟫) =
        pack (sndIdx l) (fstIdx l) (h ∷ r) := by
      simp [PNP.ArithmeticExecution.action, PNP.ArithmeticExecution.leftTape,
        PNP.ArithmeticExecution.head, PNP.ArithmeticExecution.rightTape,
        PNP.ArithmeticExecution.state, pack, coefficient, exponent]
    dsimp only; simp only [Nat.cast_one, Nat.cast_ofNat]; rw [ht', program_pack, coefficient_pack, exponent_pack]
    have hM := wMoveHeadToStack_runV hO hhr param regs h r hW hh3 hh hr
    let s1 := slotSet (slotSet regs hReg 0) rReg (enc2Tape (h ∷ r))
    have hW1 : AllWords s1 := allWords_slotSet (allWords_slotSet hW word_zero) (enc2Tape_word_and_lh _).1
    have hT1 : totLen s1 ≤ totLen regs + 2 := by
      have h1 : totLen (slotSet regs hReg 0) ≤ totLen regs :=
        totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])
      have h2 := totLen_slotSet_add (slotSet regs hReg 0) rReg (enc2Tape (h ∷ r))
      have hr1 : slotSet regs hReg 0 rReg = enc2Tape r := by simp [slotSet, hhr.symm, hr]
      rw [hr1, (enc2Tape_word_and_lh r).2, (enc2Tape_word_and_lh (h ∷ r)).2, len_adjoin, mul_add, mul_one] at h2
      have hle : totLen s1 + 2 * len r ≤ (totLen regs + 2) + 2 * len r := by
        rw [h2]; calc totLen (slotSet regs hReg 0) + (2 * len r + 2)
            = (totLen (slotSet regs hReg 0) + 2) + 2 * len r := by ac_rfl
          _ ≤ (totLen regs + 2) + 2 * len r := add_le_add_left (add_le_add_left h1 2) _
      exact (add_le_add_iff_right _).mp hle
    have hP := wPop2ToHead_runV hO hlh param s1 l hW1 hl3 (by simp [s1, slotSet, hlr, hlh, hl])
      (by simp [s1, slotSet, hhr])
    have hEq : slotSet (slotSet s1 lReg (enc2Tape (sndIdx l))) hReg (enc2Head (fstIdx l)) =
        slotSet (slotSet (slotSet regs lReg (enc2Tape (sndIdx l))) hReg (enc2Head (fstIdx l)))
          rReg (enc2Tape (h ∷ r)) := by
      funext j; by_cases h1 : j = rReg
      · rw [h1]; simp [s1, slotSet, hhr.symm, hlr.symm]
      · by_cases h2 : j = hReg
        · rw [h2]; simp [s1, slotSet, hhr]
        · by_cases h3 : j = lReg
          · rw [h3]; simp [s1, slotSet, hlr, hlh]
          · simp [s1, slotSet, h1, h2, h3]
    rw [hEq] at hP
    refine (WRunV.seq_cont hM hP).weaken ?_
    rw [show (8 : V) = 4 + 4 by norm_num, add_mul]
    exact add_le_add (Arithmetic.mul_le_mul_left (wUnit_mono hT_add2))
      (Arithmetic.mul_le_mul_left (wUnit_mono (by
        calc totLen s1 + 2 ≤ totLen regs + 2 + 2 := add_le_add_left hT1 2
          _ = totLen regs + 4 := by rw [add_assoc]; norm_num)))
  | 2, _ =>
    -- op = 2 (right)
    have ht' : π₂ (PNP.ArithmeticExecution.action 0 (2 : V) ⟪0, pack l h r⟫) =
        pack (h ∷ l) (fstIdx r) (sndIdx r) := by
      have h21 : (2 : V) ≠ 1 := by norm_num
      simp [PNP.ArithmeticExecution.action, PNP.ArithmeticExecution.leftTape,
        PNP.ArithmeticExecution.head, PNP.ArithmeticExecution.rightTape,
        PNP.ArithmeticExecution.state, pack, coefficient, exponent, h21]
    dsimp only; simp only [Nat.cast_one, Nat.cast_ofNat]; rw [ht', program_pack, coefficient_pack, exponent_pack]
    have hM := wMoveHeadToStack_runV hO hlh.symm param regs h l hW hh3 hh hl
    let s1 := slotSet (slotSet regs hReg 0) lReg (enc2Tape (h ∷ l))
    have hW1 : AllWords s1 := allWords_slotSet (allWords_slotSet hW word_zero) (enc2Tape_word_and_lh _).1
    have hT1 : totLen s1 ≤ totLen regs + 2 := by
      have h1 : totLen (slotSet regs hReg 0) ≤ totLen regs :=
        totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])
      have h2 := totLen_slotSet_add (slotSet regs hReg 0) lReg (enc2Tape (h ∷ l))
      have hl1 : slotSet regs hReg 0 lReg = enc2Tape l := by simp [slotSet, hlh, hl]
      rw [hl1, (enc2Tape_word_and_lh l).2, (enc2Tape_word_and_lh (h ∷ l)).2, len_adjoin, mul_add, mul_one] at h2
      have hle : totLen s1 + 2 * len l ≤ (totLen regs + 2) + 2 * len l := by
        rw [h2]; calc totLen (slotSet regs hReg 0) + (2 * len l + 2)
            = (totLen (slotSet regs hReg 0) + 2) + 2 * len l := by ac_rfl
          _ ≤ (totLen regs + 2) + 2 * len l := add_le_add_left (add_le_add_left h1 2) _
      exact (add_le_add_iff_right _).mp hle
    have hP := wPop2ToHead_runV hO hhr.symm param s1 r hW1 hr3 (by simp [s1, slotSet, hlr.symm, hhr.symm, hr])
      (by simp [s1, slotSet, hlh.symm])
    have hEq : slotSet (slotSet s1 rReg (enc2Tape (sndIdx r))) hReg (enc2Head (fstIdx r)) =
        slotSet (slotSet (slotSet regs lReg (enc2Tape (h ∷ l))) hReg (enc2Head (fstIdx r)))
          rReg (enc2Tape (sndIdx r)) := by
      funext j; by_cases h1 : j = rReg
      · rw [h1]; simp [s1, slotSet, hhr.symm]
      · by_cases h2 : j = hReg
        · rw [h2]; simp [s1, slotSet, hhr]
        · by_cases h3 : j = lReg
          · rw [h3]; simp [s1, slotSet, hlr, hlh]
          · simp [s1, slotSet, h1, h2, h3]
    rw [hEq] at hP
    refine (WRunV.seq_cont hM hP).weaken ?_
    rw [show (8 : V) = 4 + 4 by norm_num, add_mul]
    exact add_le_add (Arithmetic.mul_le_mul_left (wUnit_mono hT_add2))
      (Arithmetic.mul_le_mul_left (wUnit_mono (by
        calc totLen s1 + 2 ≤ totLen regs + 2 + 2 := add_le_add_left hT1 2
          _ = totLen regs + 4 := by rw [add_assoc]; norm_num)))
  | 3, _ =>
    -- op = 3 (write 0)
    have ht' : π₂ (PNP.ArithmeticExecution.action 0 (3 : V) ⟪0, pack l h r⟫) = pack l 0 r := by
      have h31 : (3 : V) ≠ 1 := by norm_num
      have h32 : (3 : V) ≠ 2 := by norm_num
      simp [PNP.ArithmeticExecution.action, PNP.ArithmeticExecution.leftTape,
        PNP.ArithmeticExecution.head, PNP.ArithmeticExecution.rightTape,
        PNP.ArithmeticExecution.state, pack, coefficient, exponent, h31, h32]
    dsimp only; simp only [Nat.cast_one, Nat.cast_ofNat]; rw [ht', program_pack, coefficient_pack, exponent_pack]
    have hClr := wClear_runV hO hReg param regs hW
    let s1 := slotSet regs hReg 0
    have hW1 : AllWords s1 := allWords_slotSet hW word_zero
    have hT1 : totLen s1 ≤ totLen regs := totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])
    have hp := wPush2_runV hO hReg 0 param s1 hW1
    simp only [Nat.cast_zero] at hp
    have hEq : slotSet s1 hReg (push2Sym (s1 hReg) (0 : V)) =
        slotSet (slotSet (slotSet regs lReg (enc2Tape l)) hReg (enc2Head 0)) rReg (enc2Tape r) := by
      funext j; by_cases h1 : j = hReg
      · rw [h1]; simp [s1, slotSet, hhr, enc2Head]
      · by_cases h2 : j = rReg
        · rw [h2]; simp [s1, slotSet, hhr.symm, hr]
        · by_cases h3 : j = lReg
          · rw [h3]; simp [s1, slotSet, hlh, hlr, hl]
          · simp [s1, slotSet, h1, h2, h3]
    rw [hEq] at hp
    refine (WRunV.seq_cont hClr hp).weaken ?_
    rw [hh, (enc2Head_word_and_lh h).2]
    have h7 : 10 * totLen regs + 10 * (R : V) + 7 ≤ wUnit R (totLen regs + 4) := by
      dsimp only [wUnit]
      exact (add_le_add_left (add_le_add_left (Arithmetic.mul_le_mul_left le_self_add) _) 7).trans
        (add_le_add_right (by norm_num) _)
    calc (2 + 1) * (10 * totLen regs + 10 * (R : V) + 7) + 2 * wUnit R (totLen s1 + 2)
        ≤ 3 * wUnit R (totLen regs + 4) + 2 * wUnit R (totLen regs + 4) :=
          add_le_add (Arithmetic.mul_le_mul_left h7)
            (Arithmetic.mul_le_mul_left (wUnit_mono ((add_le_add_left hT1 2).trans hT_add2)))
      _ = 5 * wUnit R (totLen regs + 4) := by rw [← add_mul]; norm_num
      _ ≤ 8 * wUnit R (totLen regs + 4) := Arithmetic.mul_le_mul_right (by norm_num)
  | 4, _ =>
    -- op = 4 (write 1)
    have ht' : π₂ (PNP.ArithmeticExecution.action 0 (4 : V) ⟪0, pack l h r⟫) = pack l 1 r := by
      have h41 : (4 : V) ≠ 1 := by norm_num
      have h42 : (4 : V) ≠ 2 := by norm_num
      have h43 : (4 : V) ≠ 3 := by norm_num
      simp [PNP.ArithmeticExecution.action, PNP.ArithmeticExecution.leftTape,
        PNP.ArithmeticExecution.head, PNP.ArithmeticExecution.rightTape,
        PNP.ArithmeticExecution.state, pack, coefficient, exponent, h41, h42, h43]
    dsimp only; simp only [Nat.cast_one, Nat.cast_ofNat]; rw [ht', program_pack, coefficient_pack, exponent_pack]
    have hClr := wClear_runV hO hReg param regs hW
    let s1 := slotSet regs hReg 0
    have hW1 : AllWords s1 := allWords_slotSet hW word_zero
    have hT1 : totLen s1 ≤ totLen regs := totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])
    have hp := wPush2_runV hO hReg 1 param s1 hW1
    simp only [Nat.cast_one] at hp
    have hEq : slotSet s1 hReg (push2Sym (s1 hReg) (1 : V)) =
        slotSet (slotSet (slotSet regs lReg (enc2Tape l)) hReg (enc2Head 1)) rReg (enc2Tape r) := by
      funext j; by_cases h1 : j = hReg
      · rw [h1]; simp [s1, slotSet, hhr, enc2Head]
      · by_cases h2 : j = rReg
        · rw [h2]; simp [s1, slotSet, hhr.symm, hr]
        · by_cases h3 : j = lReg
          · rw [h3]; simp [s1, slotSet, hlh, hlr, hl]
          · simp [s1, slotSet, h1, h2, h3]
    rw [hEq] at hp
    refine (WRunV.seq_cont hClr hp).weaken ?_
    rw [hh, (enc2Head_word_and_lh h).2]
    have h7 : 10 * totLen regs + 10 * (R : V) + 7 ≤ wUnit R (totLen regs + 4) := by
      dsimp only [wUnit]
      exact (add_le_add_left (add_le_add_left (Arithmetic.mul_le_mul_left le_self_add) _) 7).trans
        (add_le_add_right (by norm_num) _)
    calc (2 + 1) * (10 * totLen regs + 10 * (R : V) + 7) + 2 * wUnit R (totLen s1 + 2)
        ≤ 3 * wUnit R (totLen regs + 4) + 2 * wUnit R (totLen regs + 4) :=
          add_le_add (Arithmetic.mul_le_mul_left h7)
            (Arithmetic.mul_le_mul_left (wUnit_mono ((add_le_add_left hT1 2).trans hT_add2)))
      _ = 5 * wUnit R (totLen regs + 4) := by rw [← add_mul]; norm_num
      _ ≤ 8 * wUnit R (totLen regs + 4) := Arithmetic.mul_le_mul_right (by norm_num)
  | 5, _ =>
    -- op = 5 (write 2)
    have ht' : π₂ (PNP.ArithmeticExecution.action 0 (5 : V) ⟪0, pack l h r⟫) = pack l 2 r := by
      have h51 : (5 : V) ≠ 1 := by norm_num
      have h52 : (5 : V) ≠ 2 := by norm_num
      have h53 : (5 : V) ≠ 3 := by norm_num
      have h54 : (5 : V) ≠ 4 := by norm_num
      simp [PNP.ArithmeticExecution.action, PNP.ArithmeticExecution.leftTape,
        PNP.ArithmeticExecution.head, PNP.ArithmeticExecution.rightTape,
        PNP.ArithmeticExecution.state, pack, coefficient, exponent, h51, h52, h53, h54]
    dsimp only; simp only [Nat.cast_one, Nat.cast_ofNat]; rw [ht', program_pack, coefficient_pack, exponent_pack]
    have hClr := wClear_runV hO hReg param regs hW
    let s1 := slotSet regs hReg 0
    have hW1 : AllWords s1 := allWords_slotSet hW word_zero
    have hT1 : totLen s1 ≤ totLen regs := totLen_slotSet_le_of_le (by simp [Arithmetic.zero_le])
    have hp := wPush2_runV hO hReg 2 param s1 hW1
    simp only [Nat.cast_ofNat] at hp
    have hEq : slotSet s1 hReg (push2Sym (s1 hReg) (2 : V)) =
        slotSet (slotSet (slotSet regs lReg (enc2Tape l)) hReg (enc2Head 2)) rReg (enc2Tape r) := by
      funext j; by_cases h1 : j = hReg
      · rw [h1]; simp [s1, slotSet, hhr, enc2Head]
      · by_cases h2 : j = rReg
        · rw [h2]; simp [s1, slotSet, hhr.symm, hr]
        · by_cases h3 : j = lReg
          · rw [h3]; simp [s1, slotSet, hlh, hlr, hl]
          · simp [s1, slotSet, h1, h2, h3]
    rw [hEq] at hp
    refine (WRunV.seq_cont hClr hp).weaken ?_
    rw [hh, (enc2Head_word_and_lh h).2]
    have h7 : 10 * totLen regs + 10 * (R : V) + 7 ≤ wUnit R (totLen regs + 4) := by
      dsimp only [wUnit]
      exact (add_le_add_left (add_le_add_left (Arithmetic.mul_le_mul_left le_self_add) _) 7).trans
        (add_le_add_right (by norm_num) _)
    calc (2 + 1) * (10 * totLen regs + 10 * (R : V) + 7) + 2 * wUnit R (totLen s1 + 2)
        ≤ 3 * wUnit R (totLen regs + 4) + 2 * wUnit R (totLen regs + 4) :=
          add_le_add (Arithmetic.mul_le_mul_left h7)
            (Arithmetic.mul_le_mul_left (wUnit_mono ((add_le_add_left hT1 2).trans hT_add2)))
      _ = 5 * wUnit R (totLen regs + 4) := by rw [← add_mul]; norm_num
      _ ≤ 8 * wUnit R (totLen regs + 4) := Arithmetic.mul_le_mul_right (by norm_num)
  | _ + 6, h => omega

/-- Stabilization of `queryScanIter`: once `π₂ (queryScanIter s k) = 0`, all subsequent iterates agree. -/
theorem queryScanIter_fixed_of_zero {s k : V} (hz : π₂ (queryScanIter s k) = 0) (j : V) :
    queryScanIter s (k + j) = queryScanIter s k := by
  ul_fast_pa V
  induction j using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ j ih =>
    rw [← add_assoc, show queryScanIter s (k + j + 1) = queryScanStep (queryScanIter s (k + j)) by
      simp [queryScanIter, queryScanConstruction], ih, queryScanStep]
    simp only [hz, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
    rw [← hz, pair_unpair]

/-- Invariants of `queryScanIter s k`: `Word (π₁ ...)`, `lh (π₁ ...) ≤ k`, `len (π₂ ...) ≤ len s - k`,
and `TapeSymsLt3 (π₂ ...)`. -/
theorem queryScanIter_props {s : V} (hs3 : TapeSymsLt3 s) (k : V) :
    Word (π₁ (queryScanIter s k)) ∧ lh (π₁ (queryScanIter s k)) ≤ k ∧
      len (π₂ (queryScanIter s k)) ≤ len s - k ∧ TapeSymsLt3 (π₂ (queryScanIter s k)) := by
  ul_fast_pa V
  induction k using ISigma1.sigma1_succ_induction
  · definability
  case zero =>
    simp [queryScanIter, queryScanConstruction, word_zero, hs3]
  case succ k ih =>
    obtain ⟨hW, hLh, hLen, hT3⟩ := ih
    rw [show queryScanIter s (k + 1) = queryScanStep (queryScanIter s k) by
      simp [queryScanIter, queryScanConstruction], queryScanStep]
    split_ifs with h
    · simp only [pi₁_pair, pi₂_pair]
      have hBit : fstIdx (π₂ (queryScanIter s k)) - 1 < 2 := by
        rcases h.2 with h1 | h2
        · rw [h1, Arithmetic.sub_self]; exact Arithmetic.two_pos
        · rw [h2, show (2 : V) - 1 = 1 by rw [← one_add_one_eq_two, add_sub_self]]; exact one_lt_two
      rcases nil_or_adjoin (π₂ (queryScanIter s k)) with h0 | ⟨a, tl, hEq⟩
      · exact absurd h0 h.1
      · have hW1 : Word (π₁ (queryScanIter s k) ⁀' (fstIdx (π₂ (queryScanIter s k)) - 1)) := hW.append hBit
        have hT3' : TapeSymsLt3 tl := by
          have := (tapeSymsLt3_head_tail (hEq ▸ hT3)).2; simpa [sndIdx_adjoin] using this
        rw [hEq] at hW1 hLen
        rw [hEq, sndIdx_adjoin]
        rw [len_adjoin] at hLen
        have hkLt : k < len s := by
          by_contra hge
          have hsub0 : len s - k = 0 := Arithmetic.sub_eq_zero_iff_le.mpr (le_of_not_gt hge)
          rw [hsub0] at hLen
          exact not_le_of_gt (lt_of_le_of_lt (Arithmetic.zero_le _) (lt_add_one (len tl))) hLen
        have hk1 : k + 1 ≤ len s := lt_iff_succ_le.mp hkLt
        refine ⟨hW1, by rw [hW.1.lh_seqCons]; exact add_le_add_left hLh 1, ?_, hT3'⟩
        exact (add_le_add_iff_right (k + 1)).mp (by
          rw [sub_add_self_of_le hk1]
          have h1 := add_le_add_left hLen k
          rw [sub_add_self_of_le (le_of_lt hkLt)] at h1
          calc len tl + (k + 1) = (len tl + 1) + k := by ac_rfl
            _ ≤ len s := h1)
    · simp only [pi₁_pair, pi₂_pair]
      exact ⟨hW, hLh.trans le_self_add, by simp [Arithmetic.zero_le], tapeSymsLt3_zero⟩

/-- `queryWordHFS (fstIdx s) (sndIdx s)` equals `π₁ (queryScanIter s (len s))` for any `s`. -/
theorem queryWordHFS_eq_scan_len (s : V) :
    queryWordHFS (fstIdx s) (sndIdx s) = π₁ (queryScanIter s (len s)) := by
  ul_fast_pa V
  rcases nil_or_adjoin s with rfl | ⟨a, tl, rfl⟩
  · have h0 : (0 : V) ∷ (0 : V) = 1 := by simp [adjoin_def]
    have hf1 : fstIdx (1 : V) = 0 := by simp [fstIdx, Arithmetic.sub_self, pi₁_zero]
    have hq1 : queryScanIter (1 : V) (1 : V) = queryScanStep (queryScanIter (1 : V) 0) := by
      have h := queryScanConstruction.result_succ ![(1 : V)] 0
      simpa [queryScanIter, queryScanConstruction, zero_add] using h
    unfold queryWordHFS
    rw [show fstIdx (0 : V) = 0 by simp [fstIdx, pi₁_zero],
      show sndIdx (0 : V) = 0 by simp [sndIdx, pi₂_zero], h0, hq1]
    simp [queryScanIter, queryScanConstruction, queryScanStep, hf1]
  · have hEq : fstIdx (a ∷ tl) ∷ sndIdx (a ∷ tl) = a ∷ tl := by simp
    unfold queryWordHFS; rw [hEq]
    have hLe : len (a ∷ tl) ≤ a ∷ tl := len_le_self _
    have hZero : π₂ (queryScanIter (a ∷ tl) (len (a ∷ tl))) = 0 := by
      have hLen : ∀ k : V, len (π₂ (queryScanIter (a ∷ tl) k)) ≤ len (a ∷ tl) - k := by
        intro k; induction k using ISigma1.sigma1_succ_induction
        · definability
        case zero => simp [queryScanIter, queryScanConstruction]
        case succ k ih =>
          rw [show queryScanIter (a ∷ tl) (k + 1) = queryScanStep (queryScanIter (a ∷ tl) k) by
            simp [queryScanIter, queryScanConstruction], queryScanStep]
          split_ifs with h
          · simp only [pi₂_pair]
            rcases nil_or_adjoin (π₂ (queryScanIter (a ∷ tl) k)) with h0 | ⟨b, t2, hEq2⟩
            · exact absurd h0 h.1
            · rw [hEq2, sndIdx_adjoin]; rw [hEq2, len_adjoin] at ih
              have hkLt : k < len (a ∷ tl) := by
                by_contra hge
                rw [Arithmetic.sub_eq_zero_iff_le.mpr (le_of_not_gt hge)] at ih
                exact not_le_of_gt (lt_of_le_of_lt (Arithmetic.zero_le _) (lt_add_one (len t2))) ih
              have hk1 := lt_iff_succ_le.mp hkLt
              exact (add_le_add_iff_right (k + 1)).mp (by
                rw [sub_add_self_of_le hk1]
                have h1 := add_le_add_left ih k
                rw [sub_add_self_of_le (le_of_lt hkLt)] at h1
                calc len t2 + (k + 1) = (len t2 + 1) + k := by ac_rfl
                  _ ≤ len (a ∷ tl) := h1)
          · simp [Arithmetic.zero_le]
      have hz := hLen (len (a ∷ tl))
      rw [Arithmetic.sub_self] at hz
      rcases nil_or_adjoin (π₂ (queryScanIter (a ∷ tl) (len (a ∷ tl)))) with h0 | ⟨b, t2, hEq2⟩
      · exact h0
      · rw [hEq2, len_adjoin] at hz
        exact absurd hz (not_le_of_gt (lt_of_le_of_lt (Arithmetic.zero_le _) (lt_add_one (len t2))))
    have hFix := queryScanIter_fixed_of_zero hZero ((a ∷ tl) - len (a ∷ tl))
    rw [add_comm, sub_add_self_of_le hLe] at hFix
    rw [hFix]

/-- `wExtractFromEnc2` consumes `src = enc2Tape s` and appends `queryWordHFS (fstIdx s) (sndIdx s)`
onto `dst` in linear `WordVM` steps. -/
theorem wExtractFromEnc2_runV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} {src dst : Fin R} (hne : src ≠ dst)
    (param : V) (regs : Fin R → V) (s : V) (hW : AllWords regs) (hs3 : TapeSymsLt3 s)
    (hsrc : regs src = enc2Tape s) :
    WRunV hO (wExtractFromEnc2 src dst) param regs
      (slotSet (slotSet regs src 0) dst (concatWord (regs dst) (queryWordHFS (fstIdx s) (sndIdx s)))) 0
      ((len s + 2) * ((2 * len s + 5) * wUnit R (totLen regs + len s + 2))) := by
  classical
  ul_fast_pa V
  have h10 : (1 : V) ≠ 0 := Arithmetic.one_ne_zero
  have h21 : (2 : V) ≠ 1 := by norm_num
  -- Find least `kStar ≤ len s` where `π₂ (queryScanIter s kStar) = 0`
  have hEx0 : ∃ k : V, π₂ (queryScanIter s k) = 0 := by
    refine ⟨len s, ?_⟩
    have hz := (queryScanIter_props hs3 (len s)).2.2.1
    rw [Arithmetic.sub_self] at hz
    rcases nil_or_adjoin (π₂ (queryScanIter s (len s))) with h0 | ⟨a, tl, hEq⟩
    · exact h0
    · rw [hEq, len_adjoin] at hz
      exact absurd hz (not_le_of_gt (lt_of_le_of_lt (Arithmetic.zero_le _) (lt_add_one (len tl))))
  have hMin : ∃ kStar : V, π₂ (queryScanIter s kStar) = 0 ∧ ∀ j < kStar, π₂ (queryScanIter s j) ≠ 0 := by
    let P : 𝚺ᴬ₁.Semisentence 2 := .mkSigma “k s. ∃ z, !queryScanIterDef.val z k s ∧ !pi₂Def.val 0 z”
    have hP : ∀ k : V, P.val.Evalb ![k, s] ↔ π₂ (queryScanIter s k) = 0 := fun k => by
      ul_evalb_simp [P]; exact eq_comm
    rcases hEx0 with ⟨k0, hk0⟩
    have hL := InductionOnHierarchy.least_number_sigma 𝚺 1
      (P := fun k : V => P.val.Evalb ![k, s]) (by definability) ((hP k0).mpr hk0)
    rcases hL with ⟨kStar, hkStar, hlt⟩
    exact ⟨kStar, (hP kStar).mp hkStar, fun j hj => mt (hP j).mpr (hlt j hj)⟩
  obtain ⟨kStar, hkZero, hkNe⟩ := hMin
  have hkStarLe : kStar ≤ len s := by
    by_contra hgt
    have hz : π₂ (queryScanIter s (len s)) = 0 := by
      have h := (queryScanIter_props hs3 (len s)).2.2.1; rw [Arithmetic.sub_self] at h
      rcases nil_or_adjoin (π₂ (queryScanIter s (len s))) with h0 | ⟨a, tl, hEq⟩
      · exact h0
      · rw [hEq, len_adjoin] at h
        exact absurd h (not_le_of_gt (lt_of_le_of_lt (Arithmetic.zero_le _) (lt_add_one (len tl))))
    exact hkNe (len s) (lt_of_not_ge hgt) hz
  let M : V := totLen regs + len s + 2
  let C : V := (2 * len s + 5) * wUnit R M
  let regsK : V → Fin R → V := fun k =>
    slotSet (slotSet regs src (enc2Tape (π₂ (queryScanIter s k))))
      dst (concatWord (regs dst) (π₁ (queryScanIter s k)))
  let BK : V → V := fun k => k * C
  let StepDef : ArithmeticSemisentence 3 :=
    ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹
      (pi₁Def.val/[#13, #16] ⋏ pi₂Def.val/[#12, #16] ⋏
       pi₁Def.val/[#11, #12] ⋏ pi₂Def.val/[#10, #12] ⋏
       pi₁Def.val/[#9, #10] ⋏ pi₂Def.val/[#8, #10] ⋏
       queryScanIterDef.val/[#7, #15, #11] ⋏ pi₁Def.val/[#6, #7] ⋏ pi₂Def.val/[#5, #7] ⋏
       enc2TapeDef.val/[#4, #5] ⋏ concatWordDef.val/[#3, #9, #6] ⋏
       (vecSetDef R src).val/[#2, #13, #4] ⋏ (vecSetDef R dst).val/[#1, #2, #3] ⋏
       “#0 = #15 * #8” ⋏ pairDef.val/[#14, #1, #0])
  have hStepDef : ∀ k out : V, StepDef.Evalb ![out, k, ⟪packRegs R regs, ⟪s, ⟪regs dst, C⟫⟫⟫] ↔
      out = ⟪packRegs R (regsK k), BK k⟫ := fun k out => by
    ul_evalb_simp [StepDef, regsK, BK, enc2TapeDef_eval, vecSetDef_eval, unpackRegs_packRegs]
  have hTotK : ∀ k : V, totLen (regsK k) ≤ M := fun k => by
    obtain ⟨hW1, hLh1, hLen2, _⟩ := queryScanIter_props hs3 k
    have h1 : totLen (slotSet regs src (enc2Tape (π₂ (queryScanIter s k)))) ≤ totLen regs := by
      refine totLen_slotSet_le_of_le ?_
      rw [hsrc, (enc2Tape_word_and_lh _).2, (enc2Tape_word_and_lh s).2]
      exact Arithmetic.mul_le_mul_left (hLen2.trans (sub_le_self_v _ _))
    have h2 := totLen_slotSet_add (slotSet regs src (enc2Tape (π₂ (queryScanIter s k)))) dst
      (concatWord (regs dst) (π₁ (queryScanIter s k)))
    have hdst : slotSet regs src (enc2Tape (π₂ (queryScanIter s k))) dst = regs dst := by
      simp [slotSet, hne.symm]
    rw [hdst, concatWord_lh, length_of_word (hW dst), length_of_word hW1] at h2
    have hLhK : lh (π₁ (queryScanIter s k)) ≤ len s := by
      by_cases hk : k ≤ len s
      · exact hLh1.trans hk
      · have hz : π₂ (queryScanIter s (len s)) = 0 := by
          have h := (queryScanIter_props hs3 (len s)).2.2.1; rw [Arithmetic.sub_self] at h
          rcases nil_or_adjoin (π₂ (queryScanIter s (len s))) with h0 | ⟨a, tl, hEq⟩
          · exact h0
          · rw [hEq, len_adjoin] at h
            exact absurd h (not_le_of_gt (lt_of_le_of_lt (Arithmetic.zero_le _) (lt_add_one _)))
        have hFix := queryScanIter_fixed_of_zero hz (k - len s)
        rw [add_comm, sub_add_self_of_le (le_of_not_ge hk)] at hFix
        rw [hFix]; exact (queryScanIter_props hs3 (len s)).2.1
    have hle : totLen (regsK k) + lh (regs dst) ≤ (totLen regs + len s) + lh (regs dst) := by
      rw [h2]
      calc totLen (slotSet regs src _) + (lh (regs dst) + lh (π₁ (queryScanIter s k)))
          = (totLen (slotSet regs src _) + lh (π₁ (queryScanIter s k))) + lh (regs dst) := by ac_rfl
        _ ≤ (totLen regs + len s) + lh (regs dst) := add_le_add_left (add_le_add h1 hLhK) _
    exact ((add_le_add_iff_right _).mp hle).trans le_self_add
  have hStep : ∀ k < kStar, ∃ w' bit dB : V, AllWords (regsK k) ∧ Word w' ∧ (bit = 0 ∨ bit = 1) ∧
      regsK k src = w' ⁀' bit ∧ BK k + (10 * totLen (regsK k) + 10 * (R : V) + 6 + dB) ≤ BK (k + 1) ∧
      WRunV hO (if bit = 0 then .popBranch src .nop (wClear src) (.push dst true)
                else .popBranch src .nop (.push dst false) (.push dst false))
        param (slotSet (regsK k) src w') (regsK (k + 1)) 0 dB := by
    intro k hk
    obtain ⟨hW1, _, hLen2, hT3⟩ := queryScanIter_props hs3 k
    have hWk : AllWords (regsK k) := allWords_slotSet (allWords_slotSet hW (enc2Tape_word_and_lh _).1)
      (concatWord_word _ _)
    have hTk : totLen (regsK k) ≤ M := hTotK k
    have hNE := hkNe k hk
    rcases nil_or_adjoin (π₂ (queryScanIter s k)) with h0 | ⟨a, tl, hEq⟩
    · exact absurd h0 hNE
    · have ha3 : a < 3 := by
        have := (tapeSymsLt3_head_tail (hEq ▸ hT3)).1; simpa [fstIdx_adjoin] using this
      have hTlW : Word (enc2Tape tl) := (enc2Tape_word_and_lh tl).1
      have hCases : a = 0 ∨ a = 1 ∨ a = 2 := by
        rcases zero_or_succ a with rfl | ⟨a1, rfl⟩
        · exact Or.inl rfl
        · rcases zero_or_succ a1 with rfl | ⟨a2, rfl⟩
          · exact Or.inr (Or.inl (by simp))
          · rcases zero_or_succ a2 with rfl | ⟨a3, rfl⟩
            · exact Or.inr (Or.inr (by rw [zero_add, one_add_one_eq_two]))
            · exfalso; refine not_le_of_gt ha3 ?_
              rw [show (3 : V) = 0 + 1 + 1 + 1 by norm_num]
              exact add_le_add_left (add_le_add_left (add_le_add_left (Arithmetic.zero_le a3) 1) 1) 1
      have hNext : queryScanIter s (k + 1) = queryScanStep (queryScanIter s k) := by
        simp [queryScanIter, queryScanConstruction]
      rcases hCases with rfl | rfl | rfl
      · -- a = 0: pops 0, pops 0, clears src
        have hStepEq : queryScanIter s (k + 1) = ⟪π₁ (queryScanIter s k), 0⟫ := by
          rw [hNext, queryScanStep, hEq, fstIdx_adjoin]; simp
        have hSrcEq : regsK k src = (enc2Tape tl ⁀' 0) ⁀' 0 := by
          simp [regsK, slotSet, hne, hEq, enc2Tape_adjoin, push2Sym]
        let s1 := slotSet (regsK k) src (enc2Tape tl ⁀' 0)
        have hW1s : AllWords s1 := allWords_slotSet hWk (hTlW.append (by norm_num))
        have hT1s : totLen s1 ≤ M := (totLen_slotSet_le_of_le (by
          rw [hSrcEq, (hTlW.append (by norm_num)).1.lh_seqCons]; exact le_self_add)).trans hTk
        let s2 := slotSet s1 src (enc2Tape tl)
        have hW2s : AllWords s2 := allWords_slotSet hW1s hTlW
        have hT2s : totLen s2 ≤ M := (totLen_slotSet_le_of_le (by
          simp only [s1, slotSet, ↓reduceIte, hTlW.1.lh_seqCons]; exact le_self_add)).trans hT1s
        have hClr := wClear_runV hO src param s2 hW2s
        have hEqClr : slotSet s2 src 0 = regsK (k + 1) := by
          funext j; by_cases h1 : j = src
          · rw [h1]; simp [regsK, slotSet, hne, hStepEq]
          · by_cases h2 : j = dst
            · rw [h2]; simp [regsK, s2, s1, slotSet, hne.symm, hStepEq]
            · simp [regsK, s2, s1, slotSet, h1, h2]
        rw [hEqClr] at hClr
        have hLenTl : len tl ≤ len s := by
          rw [hEq, len_adjoin] at hLen2
          exact (le_self_add.trans hLen2).trans (sub_le_self_v _ _)
        refine ⟨enc2Tape tl ⁀' 0, 0, (2 * len s + 4) * wUnit R M, hWk, hTlW.append (by norm_num), Or.inl rfl,
          hSrcEq, ?_, ?_⟩
        · dsimp only [BK]; rw [add_mul k 1 C, one_mul]; apply add_le_add_right; dsimp only [C]
          calc (10 * totLen (regsK k) + 10 * (R : V) + 6) + (2 * len s + 4) * wUnit R M
              ≤ 1 * wUnit R M + (2 * len s + 4) * wUnit R M := by
                rw [one_mul]; exact add_le_add_left (wStep_le_wUnit hTk) _
            _ = (2 * len s + 5) * wUnit R M := by rw [← add_mul, show (5 : V) = 1 + 4 by norm_num]; ac_rfl
        · simp only [↓reduceIte]
          refine (WRunV.popBranch_bit (r := src) hW1s hTlW (Or.inl rfl) (by simp [s1, slotSet])
            (by simpa [s2] using hClr)).weaken ?_
          have h7 : 10 * totLen s2 + 10 * (R : V) + 7 ≤ wUnit R M := by
            dsimp only [wUnit]
            exact (add_le_add_left (add_le_add_left (Arithmetic.mul_le_mul_left hT2s) _) 7).trans
              (add_le_add_right (by norm_num) _)
          have hs2l : lh (s2 src) = 2 * len tl := by simp [s2, slotSet, (enc2Tape_word_and_lh tl).2]
          rw [hs2l]
          calc (10 * totLen s1 + 10 * (R : V) + 6) + (2 * len tl + 1) * (10 * totLen s2 + 10 * (R : V) + 7)
              ≤ 1 * wUnit R M + (2 * len s + 1) * wUnit R M := by
                rw [one_mul]
                exact add_le_add (wStep_le_wUnit hT1s)
                  (mul_le_mul_v (add_le_add_left (Arithmetic.mul_le_mul_left hLenTl) 1) h7)
            _ = (2 * len s + 2) * wUnit R M := by rw [← add_mul, show (2 : V) = 1 + 1 by norm_num]; ac_rfl
            _ ≤ (2 * len s + 4) * wUnit R M := Arithmetic.mul_le_mul_right (add_le_add_right (by norm_num) _)
      · -- a = 1: pops 1, pops 0, pushes 0 to dst
        have hStepEq : queryScanIter s (k + 1) = ⟪π₁ (queryScanIter s k) ⁀' 0, tl⟫ := by
          rw [hNext, queryScanStep, hEq, fstIdx_adjoin, sndIdx_adjoin]; simp [Arithmetic.sub_self]
        have hSrcEq : regsK k src = (enc2Tape tl ⁀' 0) ⁀' 1 := by
          simp [regsK, slotSet, hne, hEq, enc2Tape_adjoin, push2Sym, h21.symm]
        let s1 := slotSet (regsK k) src (enc2Tape tl ⁀' 0)
        have hW1s : AllWords s1 := allWords_slotSet hWk (hTlW.append (by norm_num))
        have hT1s : totLen s1 ≤ M := (totLen_slotSet_le_of_le (by
          rw [hSrcEq, (hTlW.append (by norm_num)).1.lh_seqCons]; exact le_self_add)).trans hTk
        let s2 := slotSet s1 src (enc2Tape tl)
        have hW2s : AllWords s2 := allWords_slotSet hW1s hTlW
        have hT2s : totLen s2 ≤ M := (totLen_slotSet_le_of_le (by
          simp only [s1, slotSet, ↓reduceIte, hTlW.1.lh_seqCons]; exact le_self_add)).trans hT1s
        have hp0 : WRunV hO (.push dst false) param s2 (regsK (k + 1)) 0 (wUnit R M) := by
          have hp := (WRunV.push hO dst false param s2 hW2s).weaken (wStep_le_wUnit hT2s)
          simp only [Bool.false_eq_true, ↓reduceIte] at hp
          have hEqP : slotSet s2 dst (s2 dst ⁀' 0) = regsK (k + 1) := by
            funext j; by_cases h1 : j = dst
            · rw [h1]; simp only [regsK, s2, s1, slotSet, hne.symm, ↓reduceIte, hStepEq, pi₁_pair]
              exact (concatWord_seqCons (hW dst) hW1 (by norm_num)).symm
            · by_cases h2 : j = src
              · rw [h2]; simp [regsK, s2, slotSet, hne, hStepEq]
              · simp [regsK, s2, s1, slotSet, h1, h2]
          rwa [hEqP] at hp
        refine ⟨enc2Tape tl ⁀' 0, 1, (2 * len s + 4) * wUnit R M, hWk, hTlW.append (by norm_num), Or.inr rfl,
          hSrcEq, ?_, ?_⟩
        · dsimp only [BK]; rw [add_mul k 1 C, one_mul]; apply add_le_add_right; dsimp only [C]
          calc (10 * totLen (regsK k) + 10 * (R : V) + 6) + (2 * len s + 4) * wUnit R M
              ≤ 1 * wUnit R M + (2 * len s + 4) * wUnit R M := by
                rw [one_mul]; exact add_le_add_left (wStep_le_wUnit hTk) _
            _ = (2 * len s + 5) * wUnit R M := by rw [← add_mul, show (5 : V) = 1 + 4 by norm_num]; ac_rfl
        · simp only [h10, ↓reduceIte]
          refine (WRunV.popBranch_bit (r := src) hW1s hTlW (Or.inl rfl) (by simp [s1, slotSet])
            (by simpa [s2] using hp0)).weaken ?_
          calc (10 * totLen s1 + 10 * (R : V) + 6) + wUnit R M
              ≤ 2 * wUnit R M := by rw [two_mul]; exact add_le_add_left (wStep_le_wUnit hT1s) _
            _ ≤ (2 * len s + 4) * wUnit R M := Arithmetic.mul_le_mul_right (le_trans (by norm_num) le_add_self)
      · -- a = 2: pops 0, pops 1, pushes 1 to dst
        have hStepEq : queryScanIter s (k + 1) = ⟪π₁ (queryScanIter s k) ⁀' 1, tl⟫ := by
          rw [hNext, queryScanStep, hEq, fstIdx_adjoin, sndIdx_adjoin]
          simp [show (2 : V) - 1 = 1 by rw [← one_add_one_eq_two, add_sub_self]]
        have hSrcEq : regsK k src = (enc2Tape tl ⁀' 1) ⁀' 0 := by
          simp [regsK, slotSet, hne, hEq, enc2Tape_adjoin, push2Sym]
        let s1 := slotSet (regsK k) src (enc2Tape tl ⁀' 1)
        have hW1s : AllWords s1 := allWords_slotSet hWk (hTlW.append (by norm_num))
        have hT1s : totLen s1 ≤ M := (totLen_slotSet_le_of_le (by
          rw [hSrcEq, (hTlW.append (by norm_num)).1.lh_seqCons]; exact le_self_add)).trans hTk
        let s2 := slotSet s1 src (enc2Tape tl)
        have hW2s : AllWords s2 := allWords_slotSet hW1s hTlW
        have hT2s : totLen s2 ≤ M := (totLen_slotSet_le_of_le (by
          simp only [s1, slotSet, ↓reduceIte, hTlW.1.lh_seqCons]; exact le_self_add)).trans hT1s
        have hp1 : WRunV hO (.push dst true) param s2 (regsK (k + 1)) 0 (wUnit R M) := by
          have hp := (WRunV.push hO dst true param s2 hW2s).weaken (wStep_le_wUnit hT2s)
          simp only [↓reduceIte] at hp
          have hEqP : slotSet s2 dst (s2 dst ⁀' 1) = regsK (k + 1) := by
            funext j; by_cases h1 : j = dst
            · rw [h1]; simp only [regsK, s2, s1, slotSet, hne.symm, ↓reduceIte, hStepEq, pi₁_pair]
              exact (concatWord_seqCons (hW dst) hW1 (by norm_num)).symm
            · by_cases h2 : j = src
              · rw [h2]; simp [regsK, s2, slotSet, hne, hStepEq]
              · simp [regsK, s2, s1, slotSet, h1, h2]
          rwa [hEqP] at hp
        refine ⟨enc2Tape tl ⁀' 1, 0, (2 * len s + 4) * wUnit R M, hWk, hTlW.append (by norm_num), Or.inl rfl,
          hSrcEq, ?_, ?_⟩
        · dsimp only [BK]; rw [add_mul k 1 C, one_mul]; apply add_le_add_right; dsimp only [C]
          calc (10 * totLen (regsK k) + 10 * (R : V) + 6) + (2 * len s + 4) * wUnit R M
              ≤ 1 * wUnit R M + (2 * len s + 4) * wUnit R M := by
                rw [one_mul]; exact add_le_add_left (wStep_le_wUnit hTk) _
            _ = (2 * len s + 5) * wUnit R M := by rw [← add_mul, show (5 : V) = 1 + 4 by norm_num]; ac_rfl
        · simp only [↓reduceIte]
          refine (WRunV.popBranch_bit (r := src) hW1s hTlW (Or.inr rfl) (by simp [s1, slotSet])
            (by simpa [h10, s2] using hp1)).weaken ?_
          calc (10 * totLen s1 + 10 * (R : V) + 6) + wUnit R M
              ≤ 2 * wUnit R M := by rw [two_mul]; exact add_le_add_left (wStep_le_wUnit hT1s) _
            _ ≤ (2 * len s + 4) * wUnit R M := Arithmetic.mul_le_mul_right (le_trans (by norm_num) le_add_self)
  have hRegs0 : regsK 0 = regs := by
    funext j; by_cases h1 : j = dst
    · rw [h1]; simp [regsK, slotSet, queryScanIter, queryScanConstruction, concatWord_zero_right (hW dst)]
    · by_cases h2 : j = src
      · rw [h2]; simp [regsK, slotSet, hne, queryScanIter, queryScanConstruction, hsrc]
      · simp [regsK, slotSet, h1, h2]
  have hScanEq : π₁ (queryScanIter s kStar) = queryWordHFS (fstIdx s) (sndIdx s) := by
    rw [queryWordHFS_eq_scan_len]
    have hFix := queryScanIter_fixed_of_zero hkZero (len s - kStar)
    rw [add_comm, sub_add_self_of_le hkStarLe] at hFix
    rw [hFix]
  let rFinal := slotSet (slotSet regs src 0) dst (concatWord (regs dst) (queryWordHFS (fstIdx s) (sndIdx s)))
  have hRegsEnd : regsK kStar = rFinal := by
    funext j; by_cases h1 : j = dst
    · rw [h1]; simp [regsK, rFinal, slotSet, hScanEq]
    · by_cases h2 : j = src
      · rw [h2]; simp [regsK, rFinal, slotSet, hne, hkZero]
      · simp [regsK, rFinal, slotSet, h1, h2]
  have hWFinal : AllWords rFinal := allWords_slotSet (allWords_slotSet hW word_zero)
    (concatWord_word _ _)
  have hTFinal : totLen rFinal ≤ M := by rw [← hRegsEnd]; exact hTotK kStar
  have hEnd : WRunV hO (wExtractFromEnc2 src dst) param (regsK kStar) rFinal 0 (2 * C) := by
    rw [hRegsEnd]
    refine (WRunV.whilePop_empty hO src _ _ param rFinal hWFinal (by simp [rFinal, slotSet, hne])).weaken ?_
    dsimp only [C]
    calc 10 * totLen rFinal + 10 * (R : V) + 6 ≤ 1 * wUnit R M := by rw [one_mul]; exact wStep_le_wUnit hTFinal
      _ ≤ (2 * len s + 5) * wUnit R M := Arithmetic.mul_le_mul_right (le_trans (by norm_num) le_add_self)
      _ ≤ 2 * ((2 * len s + 5) * wUnit R M) := by
          rw [two_mul ((2 * len s + 5) * wUnit R M)]; exact le_self_add
  have hLoop := WRunV.whilePop_ind StepDef ⟪packRegs R regs, ⟪s, ⟪regs dst, C⟫⟫⟫ regsK BK hStepDef hStep hEnd
  rw [hRegs0] at hLoop
  refine hLoop.weaken ?_
  dsimp only [BK]; rw [← add_mul]
  exact Arithmetic.mul_le_mul_right (add_le_add_left hkStarLe 2)

/-- `wInitWorkTape` initializes `(wH, wR)` from `xSrc = x` (preserving `xSrc` and zeroing scratch),
yielding `wH = enc2Head (fstIdx (input x))` and `wR = enc2Tape (sndIdx (input x))`. -/
theorem wInitWorkTape_runV {OVal : V → V → V} {OValDef : 𝚺ᴬ₁.Semisentence 3}
    (hO : 𝚺ᴬ₁-Function₂[V] OVal via OValDef) {R : Nat} {xSrc tmpCopy tmpAux wH wR : Fin R}
    (hDist : List.Nodup [xSrc, tmpCopy, tmpAux, wH, wR])
    (param : V) (regs : Fin R → V) (x : V) (hW : AllWords regs)
    (hx : regs xSrc = x) (htc0 : regs tmpCopy = 0) (hta0 : regs tmpAux = 0)
    (hwh0 : regs wH = 0) (hwr0 : regs wR = 0) :
    WRunV hO (wInitWorkTape xSrc tmpCopy tmpAux wH wR) param regs
      (slotSet (slotSet regs wR (enc2Tape (sndIdx (input x)))) wH (enc2Head (fstIdx (input x)))) 0
      ((10 * lh x + 20) * wUnit R (2 * totLen regs + 4 * lh x + 4)) := by
  classical
  ul_fast_pa V
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, ← ne_eq] at hDist
  obtain ⟨⟨hxc, hxa, hxwh, hxwr⟩, ⟨hca, hcwh, hcwr⟩, ⟨hawh, hawr⟩, hwhr, _⟩ := hDist
  have hxW : Word x := hx ▸ hW xSrc
  let M : V := 2 * totLen regs + 4 * lh x + 4
  have hTotM0 : totLen regs ≤ 2 * totLen regs := by rw [two_mul]; exact le_self_add
  -- Step 1: `wCopy xSrc tmpCopy tmpAux`
  have hCpy := wCopy_runV hO hxc hxa hca param regs hW hta0
  let r1 := slotSet regs tmpCopy x
  have hCpy' : WRunV hO (wCopy xSrc tmpCopy tmpAux) param regs r1 0 ((lh x + 2) * (5 * wUnit R M)) := by
    have hEq1 : slotSet regs tmpCopy (regs xSrc) = r1 := by simp [r1, hx]
    rw [hEq1, hx, htc0, show lh (0 : V) = 0 by simp, zero_add] at hCpy
    exact hCpy.weaken (Arithmetic.mul_le_mul_left (Arithmetic.mul_le_mul_left (wUnit_mono
      (le_self_add.trans le_self_add))))
  have hW1 : AllWords r1 := allWords_slotSet hW hxW
  -- Step 2: pop `tmpCopy` right-to-left pushing 2-bit symbols into `wR`, building `enc2Tape (input x)`
  let C : V := 3 * wUnit R M
  let regsK : V → Fin R → V := fun k =>
    slotSet (slotSet r1 tmpCopy (sliceWord x 0 (lh x - k))) wR (enc2TapeIter (input x) k)
  let BK : V → V := fun k => k * C
  let StepDef : ArithmeticSemisentence 3 :=
    ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹ ∃¹
      (pi₁Def.val/[#11, #14] ⋏ pi₂Def.val/[#10, #14] ⋏
       pi₁Def.val/[#9, #10] ⋏ pi₂Def.val/[#8, #10] ⋏
       lhDef.val/[#7, #9] ⋏ subDef.val/[#6, #7, #13] ⋏
       sliceWordDef.val/[#5, #9, (Semiterm.Operator.numeral ℒₒᵣ 0).const, #6] ⋏
       inputDef.val/[#4, #9] ⋏ enc2TapeIterDef.val/[#3, #13, #4] ⋏
       (vecSetDef R tmpCopy).val/[#2, #11, #5] ⋏ (vecSetDef R wR).val/[#1, #2, #3] ⋏
       “#0 = #13 * #8” ⋏ pairDef.val/[#12, #1, #0])
  have hStepDef : ∀ k out : V, StepDef.Evalb ![out, k, ⟪packRegs R r1, ⟪x, C⟫⟫] ↔
      out = ⟪packRegs R (regsK k), BK k⟫ := fun k out => by
    ul_evalb_simp [StepDef, regsK, BK, vecSetDef_eval, unpackRegs_packRegs]
  have hTotK : ∀ k ≤ lh x, totLen (regsK k) ≤ totLen regs + 3 * lh x := fun k hk => by
    have h1 : totLen r1 ≤ totLen regs + lh x := by
      have := totLen_slotSet_add regs tmpCopy x
      rw [htc0, show lh (0 : V) = 0 by simp, add_zero] at this
      exact le_of_eq this
    have h2 : totLen (slotSet r1 tmpCopy (sliceWord x 0 (lh x - k))) ≤ totLen r1 := by
      refine totLen_slotSet_le_of_le ?_
      simp only [r1, slotSet, ↓reduceIte, sliceWord_lh]; exact sub_le_self_v _ _
    have h3 := totLen_slotSet_add (slotSet r1 tmpCopy (sliceWord x 0 (lh x - k))) wR (enc2TapeIter (input x) k)
    have hwr : slotSet r1 tmpCopy (sliceWord x 0 (lh x - k)) wR = 0 := by
      simp [r1, slotSet, hcwr.symm, hwr0]
    rw [hwr, show lh (0 : V) = 0 by simp, add_zero] at h3
    have hLhEnc : lh (enc2TapeIter (input x) k) = 2 * k := (enc2TapeIter_word_and_lh (input x) k).2
    rw [h3, hLhEnc]
    calc totLen (slotSet r1 tmpCopy _) + 2 * k ≤ (totLen regs + lh x) + 2 * lh x :=
          add_le_add (h2.trans h1) (Arithmetic.mul_le_mul_left hk)
      _ = totLen regs + 3 * lh x := by
          rw [show (3 : V) = 1 + 2 by norm_num, add_mul, one_mul, add_assoc]
  have hStep : ∀ k < lh x, ∃ w' bit dB : V, AllWords (regsK k) ∧ Word w' ∧ (bit = 0 ∨ bit = 1) ∧
      regsK k tmpCopy = w' ⁀' bit ∧ BK k + (10 * totLen (regsK k) + 10 * (R : V) + 6 + dB) ≤ BK (k + 1) ∧
      WRunV hO (if bit = 0 then wPush2 wR 1 else wPush2 wR 2)
        param (slotSet (regsK k) tmpCopy w') (regsK (k + 1)) 0 dB := by
    intro k hk
    have hEncW : Word (enc2TapeIter (input x) k) := (enc2TapeIter_word_and_lh (input x) k).1
    obtain ⟨hSw1, hSw2, hBitDisj, _, hPeelEq⟩ := word_slice_peel hxW hk
    have hWk : AllWords (regsK k) := allWords_slotSet (allWords_slotSet hW1 hSw1) hEncW
    have hTk : totLen (regsK k) ≤ totLen regs + 3 * lh x := hTotK k (le_of_lt hk)
    have hTkM : totLen (regsK k) ≤ M := hTk.trans (le_trans
      (add_le_add hTotM0 (Arithmetic.mul_le_mul_right (by norm_num))) le_self_add)
    have hk1 : k + 1 ≤ lh x := lt_iff_succ_le.mp hk
    have hSub : lh x - k = (lh x - (k + 1)) + 1 := by
      have h1 := sub_add_self_of_le hk1
      have h2 := sub_add_self_of_le (le_of_lt hk)
      exact (add_left_inj k).mp (by
        rw [h2]; symm; calc (lh x - (k + 1)) + 1 + k = (lh x - (k + 1)) + (k + 1) := by ac_rfl
          _ = lh x := h1)
    let s0 := slotSet (regsK k) tmpCopy (sliceWord x 0 (lh x - (k + 1)))
    have hW0 : AllWords s0 := allWords_slotSet hWk hSw2
    have hT0 : totLen s0 + 2 ≤ M := by
      have hle : totLen s0 ≤ totLen (regsK k) := totLen_slotSet_le_of_le (by
        simp only [regsK, slotSet, hcwr, ↓reduceIte, sliceWord_lh, hSub]; exact le_self_add)
      calc totLen s0 + 2 ≤ (totLen regs + 3 * lh x) + 2 := add_le_add_left (hle.trans hTk) 2
        _ ≤ 2 * totLen regs + 4 * lh x + 4 := add_le_add
            (add_le_add hTotM0 (Arithmetic.mul_le_mul_right (by norm_num))) (by norm_num)
    have hInNth : (input x).[wlen x - (k + 1)] = znth x (lh x - (k + 1)) + 1 := by
      have hlt : lh x - (k + 1) < wlen x := by
        rw [length_of_word hxW]
        calc lh x - (k + 1) < (lh x - (k + 1)) + 1 := lt_add_one _
          _ = lh x - k := hSub.symm
          _ ≤ lh x := sub_le_self_v _ _
      rw [length_of_word hxW, input_nth x _ hlt, norm_of_word hxW]
    refine ⟨sliceWord x 0 (lh x - (k + 1)), znth x (lh x - (k + 1)), 2 * wUnit R M, hWk,
      hSw2, hBitDisj, by simp [regsK, slotSet, hcwr, hPeelEq], ?_, ?_⟩
    · dsimp only [BK]; rw [add_mul k 1 C, one_mul]; apply add_le_add_right; dsimp only [C]
      calc (10 * totLen (regsK k) + 10 * (R : V) + 6) + 2 * wUnit R M
          ≤ wUnit R M + 2 * wUnit R M := add_le_add_left (wStep_le_wUnit hTkM) _
        _ = 3 * wUnit R M := by rw [show (3 : V) = 1 + 2 by norm_num, add_mul, one_mul]
    · rcases hBitDisj with h0 | h1
      · simp only [h0, ↓reduceIte]
        have hp := (wPush2_runV hO wR 1 param s0 hW0).weaken (Arithmetic.mul_le_mul_left (wUnit_mono hT0))
        simp only [Nat.cast_one] at hp
        have hEqS : slotSet s0 wR (push2Sym (s0 wR) (1 : V)) = regsK (k + 1) := by
          funext j; by_cases h1 : j = wR
          · rw [h1]; simp [regsK, s0, slotSet, hcwr.symm, enc2TapeIter_succ, hInNth, h0]
          · by_cases h2 : j = tmpCopy
            · rw [h2]; simp [regsK, s0, slotSet, hcwr]
            · simp [regsK, s0, slotSet, h1, h2]
        rwa [hEqS] at hp
      · simp only [h1, Arithmetic.one_ne_zero, ↓reduceIte]
        have hp := (wPush2_runV hO wR 2 param s0 hW0).weaken (Arithmetic.mul_le_mul_left (wUnit_mono hT0))
        simp only [Nat.cast_ofNat] at hp
        have hEqS : slotSet s0 wR (push2Sym (s0 wR) (2 : V)) = regsK (k + 1) := by
          funext j; by_cases hj1 : j = wR
          · rw [hj1]; simp [regsK, s0, slotSet, hcwr.symm, enc2TapeIter_succ, hInNth, h1, one_add_one_eq_two]
          · by_cases hj2 : j = tmpCopy
            · rw [hj2]; simp [regsK, s0, slotSet, hcwr]
            · simp [regsK, s0, slotSet, hj1, hj2]
        rwa [hEqS] at hp
  have hRegs0 : regsK 0 = r1 := by
    funext j; by_cases h1 : j = wR
    · rw [h1]; simp [regsK, r1, slotSet, hcwr.symm, hwr0, enc2TapeIter, enc2TapeConstruction]
    · by_cases h2 : j = tmpCopy
      · rw [h2]; simp [regsK, r1, slotSet, hcwr, sliceWord_self hxW.1]
      · simp [regsK, slotSet, h1, h2]
  let r2 := slotSet regs wR (enc2Tape (input x))
  have hRegsEnd : regsK (lh x) = r2 := by
    funext j; by_cases h1 : j = wR
    · rw [h1]; simp [regsK, r2, slotSet, enc2Tape, input_length, length_of_word hxW]
    · by_cases h2 : j = tmpCopy
      · rw [h2]; simp [regsK, r2, slotSet, hcwr, htc0, Arithmetic.sub_self, sliceWord_zero]
      · simp [regsK, r2, r1, slotSet, h1, h2]
  have hW2 : AllWords r2 := allWords_slotSet hW (enc2Tape_word_and_lh _).1
  have hT2 : totLen r2 + 2 ≤ M := by
    have hle : totLen r2 ≤ totLen regs + 3 * lh x := by rw [← hRegsEnd]; exact hTotK (lh x) (le_refl _)
    calc totLen r2 + 2 ≤ (totLen regs + 3 * lh x) + 2 := add_le_add_left hle 2
      _ ≤ 2 * totLen regs + 4 * lh x + 4 := add_le_add
          (add_le_add hTotM0 (Arithmetic.mul_le_mul_right (by norm_num))) (by norm_num)
  have hEnd : WRunV hO (.whilePop tmpCopy (wPush2 wR 1) (wPush2 wR 2)) param (regsK (lh x)) r2 0 (2 * C) := by
    rw [hRegsEnd]
    refine (WRunV.whilePop_empty hO tmpCopy _ _ param r2 hW2 (by simp [r2, slotSet, hcwr, htc0])).weaken ?_
    dsimp only [C]
    calc 10 * totLen r2 + 10 * (R : V) + 6 ≤ wUnit R M := wStep_le_wUnit (le_self_add.trans hT2)
      _ = 1 * wUnit R M := (one_mul _).symm
      _ ≤ 2 * (3 * wUnit R M) := by rw [← mul_assoc]; exact Arithmetic.mul_le_mul_right (by norm_num)
  have hLoop := WRunV.whilePop_ind StepDef ⟪packRegs R r1, ⟪x, C⟫⟫ regsK BK hStepDef hStep hEnd
  rw [hRegs0] at hLoop
  -- Step 3: `wPop2ToHead wR wH`
  have hPop := (wPop2ToHead_runV hO hwhr.symm param r2 (input x) hW2 (tapeSymsLt3_input hxW)
    (by simp [r2, slotSet]) (by simp [r2, slotSet, hwhr, hwh0])).weaken
    (Arithmetic.mul_le_mul_left (wUnit_mono hT2))
  have hEqFin : slotSet (slotSet r2 wR (enc2Tape (sndIdx (input x)))) wH (enc2Head (fstIdx (input x))) =
      slotSet (slotSet regs wR (enc2Tape (sndIdx (input x)))) wH (enc2Head (fstIdx (input x))) := by
    funext j; by_cases h1 : j = wH
    · rw [h1]; simp [slotSet]
    · by_cases h2 : j = wR
      · rw [h2]; simp [slotSet, hwhr.symm]
      · simp [r2, slotSet, h1, h2]
  rw [hEqFin] at hPop
  refine (WRunV.seq_cont hCpy' (WRunV.seq_cont hLoop hPop)).weaken ?_
  dsimp only [BK, C]
  have h1 : (lh x + 2) * (5 * wUnit R M) + (lh x * (3 * wUnit R M) + 2 * (3 * wUnit R M) + 4 * wUnit R M) =
      (8 * lh x + 20) * wUnit R M := by
    rw [add_mul, ← mul_assoc (lh x) 5, mul_comm (lh x) 5, ← mul_assoc (lh x) 3, mul_comm (lh x) 3,
      ← mul_assoc 2 5, ← mul_assoc 2 3, show (2 : V) * 5 = 10 by norm_num, show (2 : V) * 3 = 6 by norm_num,
      show (8 : V) = 5 + 3 by norm_num, show (20 : V) = 10 + 6 + 4 by norm_num]
    simp only [add_mul, mul_assoc]
    calc 5 * (lh x * wUnit R M) + 10 * wUnit R M + (3 * (lh x * wUnit R M) + 6 * wUnit R M + 4 * wUnit R M)
        = (5 * (lh x * wUnit R M) + 3 * (lh x * wUnit R M)) + (10 * wUnit R M + 6 * wUnit R M + 4 * wUnit R M) := by ac_rfl
      _ = 5 * (lh x * wUnit R M) + 3 * (lh x * wUnit R M) + (10 * wUnit R M + 6 * wUnit R M + 4 * wUnit R M) := rfl
  rw [h1]
  exact Arithmetic.mul_le_mul_right (add_le_add_left (Arithmetic.mul_le_mul_right (by norm_num)) 20)

end Section2CTapeProofs

end PNP.PhysicalTMTwoBitTape
