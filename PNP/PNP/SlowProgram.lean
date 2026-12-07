import PNP.ArithmeticRegisterExecution
import PNP.PrimitiveProofPredicate
import PNP.FiniteObstruction
import PNP.ArithmeticPowerLaws
import PNP.ArithmeticEvaluationPersistence
import PNP.ArithmeticCorrespondence
import PNP.ExistentialClockErasure

/-!
# Fixed Slow Program with Unextractable Polynomial Clock (`PNP.SlowProgram`)

This module constructs a single concrete `BinaryMachine` program `slowProgram`
(with Gödel code `e_slow : Nat`) deciding the constant-`false` language and
separates an internal `Peano`-provable existential polynomial time bound from a
standard `Peano`-provable `(c, k)` polynomial clock:

1. **Standard-model quadratic runtime (`e_slow_evaluate_nat_quadratic`,
   `slowProgram_halts_false_quadratic`, `evalCode_e_slow_quadratic`)**:
   `slowProgram` wraps `checkProofPeanoAST` at code `13` (`⌜⊥⌝` in
   `PrimitiveProofPredicate`) so it searches for a PA contradiction proof on
   each input before outputting `false`. Assuming `Consistent Peano`, no proof
   of `⊥` exists in `Nat`, so the search times out after a linear number of
   register steps and `slowProgram` halts with `false` within
   `c_slow_nat * (|x| + 1)^2` machine steps.
2. **Unextractable polynomial clock in `Peano` (`e_slow_unextractable_timeBound`,
   `e_slow_unextractable_constFalseCert`, `fixed_slow_program_theorem`)**:
   `Peano` proves both `correctFalse/[↑e_slow]` and the existential clock
   statement `∃ c k, timeBound(e_slow, c, k)` (and similarly for
   `constFalseCert`). Yet for every standard pair `c k : Nat`, `Peano` proves
   that `runsWithin(e_slow, c, k)` forces any contradiction proof to have code
   `≤ k`, so `FiniteObstruction.finite_obstruction_inclusive` rules out
   `Peano ⊢ timeBound(e_slow, c, k)` under `Consistent Peano`.
3. **Intuitionistic non-extractability and non-stability (`e_slow_heyting_timeBound_consequences`,
   `e_slow_heyting_constFalse_consequences`)**: Rewriting the `𝚷ᴬ₁` clock
   matrices into `PrenexBounded` normal forms (`runsWithinMatrix`,
   `constFalseMatrix`), `Heyting` proves the double negation of the existential
   clock sentence `slowPolytime/[↑e_slow]`, while refuting neither the
   unnegated existential nor its double-negation stability (both are
   unprovable in `Heyting` under `Consistent Peano`).

## Modeling Boundary

The separation here applies to a fixed constant-`false` program whose runtime
depends on a PA-inconsistency search, showing why `PA ⊢ ∃ c k, runsWithin(e, c, k)`
does not in general allow extracting standard numerals `c, k : Nat` with
`PA ⊢ runsWithin(e, c, k)`.
-/

namespace PNP.SlowProgram
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ReifiedPartrec PNP.ComputablePeanoProof PNP.PrimitiveProofPredicate PNP.ArithmeticCoding
open PNP.ArithmeticEvaluator PNP.ArithmeticPowerLaws PNP.ArithmeticEvaluationPersistence
open PNP.ArithmeticRegisterExecution PNP.BoundedTranslation PNP.ExistentialClockErasure
open PNP.StandardRoot PNP.Witnesses PNP.LJPropositional PNP.ReadingTranslation PNP.TranslationErasure
open PNP.FiniteObstruction PNP.ConstructivePrenex
open Semiformula (Evalb eval_substs eval_rew eval_ex eval_allClosure rew_doubleNegation)
open LogicalConnective.HomClass (map_iff map_imply)
open LogicalConnective.Prop (iff_eq arrow_eq)
/-! ### 1. Fixed Slow Program (`slowProgram`, `e_slow`) & Standard `Nat` Quadratic Runtime -/

/-- Quadratic-clock leading constant `96 * (rTot + 8) + 1` for the compiled
`slowDelayProgram` built from `ast` and target sentence code `φ₀`, where `rTot`
is the register count of `slowDelayRegProg ast φ₀`. -/
def cSlowCode (ast : PrimrecAST) (φ₀ : Nat) : Nat := 96 * ((slowDelayRegProg ast φ₀).1 + 8) + 1
/-- Concrete constant-`false` `BinaryMachine` program that searches for a PA
proof of `⊥` (code `13`) via `checkProofPeanoAST` before halting with `false`. -/
def slowProgram : PNP.BinaryMachine.Program := slowDelayProgram checkProofPeanoAST 13
/-- Gödel code `Encodable.encode slowProgram` of the fixed slow program. -/
def e_slow : Nat := slowDelayCode checkProofPeanoAST 13
/-- Explicit quadratic runtime constant for `slowProgram` on standard inputs
under `Consistent Peano`. -/
def c_slow_nat : Nat := cSlowCode checkProofPeanoAST 13
/-- `e_slow` is definitionally `Encodable.encode slowProgram`. -/
theorem e_slow_eq_encode : e_slow = Encodable.encode slowProgram := rfl
-- Model-parametric shorthand stating that code `e` outputs `1` (`some false`) on `x` in `c * (|x| + 1)^2` steps.
private def QuadEvalV (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano] (e c : Nat) (x : V) : Prop :=
  evaluate ((e : Nat) : V) x (((c : Nat) : V) * power (WordNormalization.length x + 1) (2 : V)) = 1

-- When no witness `d : V` makes `ast` accept `⟨d, φ₀⟩`, `slowDelayRegProg` times out linearly and compiles to a quadratic `BinaryMachine` bound.
private theorem slowDelay_timeout_quadraticV {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]
    (ast : PrimrecAST) (φ₀ : Nat) (hno : ¬∃ d : V, (toBlueprint_construction ast V).result ![] ⟪d, ((φ₀ : Nat) : V)⟫ ≠ 0) (x : V) :
    QuadEvalV V (slowDelayCode ast φ₀) (cSlowCode ast φ₀) x := by
  unfold QuadEvalV cSlowCode; let rTot := (slowDelayRegProg ast φ₀).1; let n := WordNormalization.length x
  obtain ⟨T_reg, hT_hi, hhalt⟩ := slowDelayRegProg_timeoutV ast φ₀ n fun u _ h0 =>
    (searchASTProg_witness_of_stepZeroV ast φ₀ u h0).elim fun d hd => hno ⟨d, hd.2⟩
  obtain ⟨T_tot, _, htot_hi, hge, _⟩ := compileUnboundedProg_evalV_of_halts (Nat.succ_pos _) (slowDelayRegProg ast φ₀).2 false x hhalt; apply hge
  -- Bound the compiler's `16 * (T_reg + 1) * (T_reg + 2*n + rTot + 4) + 1` step count by `(96 * (rTot + 8) + 1) * (n + 1)^2`.
  have h1 : T_reg + 1 ≤ 6 * (n + 1) := by rw [mul_add, mul_one]; exact (add_le_add hT_hi (le_refl 1)).trans (by rw [add_assoc]; exact add_le_add (le_refl _) (by norm_num))
  have h2a : 6 * n + 2 + 2 * n + (rTot : V) + 4 ≤ 8 * n + 8 + (rTot : V) := by
    rw [show 6 * n + 2 + 2 * n = 8 * n + 2 by rw [add_right_comm, ← add_mul]; norm_num,
      add_right_comm (8 * n) 2 (rTot : V), add_assoc (8 * n + (rTot : V)) 2 4, add_right_comm (8 * n) (rTot : V)]
    exact add_le_add (add_le_add (le_refl _) (by norm_num)) (le_refl _)
  have h2b : 8 * n + 8 + (rTot : V) ≤ ((rTot : V) + 8) * (n + 1) := by
    rw [add_mul, mul_add, mul_add, mul_one, mul_one, add_comm ((rTot : V) * n + (rTot : V))]; exact add_le_add (le_refl _) le_add_self
  have h2 : T_reg + 2 * n + (rTot : V) + 4 ≤ ((rTot : V) + 8) * (n + 1) :=
    (add_le_add (add_le_add (add_le_add hT_hi (le_refl _)) (le_refl _)) (le_refl _)).trans (h2a.trans h2b)
  have hp2 : power (n + 1) (2 : V) = (n + 1) * (n + 1) := by rw [show (2 : V) = 1 + 1 by norm_num, power_succ, power_one]
  push_cast
  have h3 : 16 * (6 * (n + 1)) * (((rTot : V) + 8) * (n + 1)) = 96 * ((rTot : V) + 8) * power (n + 1) (2 : V) := by
    rw [hp2, ← mul_assoc 16 6, show (16 : V) * 6 = 96 by norm_num, mul_assoc 96 (n + 1), mul_left_comm (n + 1) ((rTot : V) + 8), ← mul_assoc 96]
  have h4 := htot_hi.trans (add_le_add (_root_.mul_le_mul (Arithmetic.mul_le_mul_left h1) h2 (Arithmetic.zero_le _) (Arithmetic.zero_le _)) (le_refl 1))
  rw [h3] at h4; rw [add_mul, one_mul]; exact h4.trans (add_le_add (le_refl _) (one_le_power le_add_self 2))

private theorem quadEval_nat {e c x : Nat} (h : QuadEvalV Nat e c x) : evaluate e x (c * (WordNormalization.length x + 1) ^ 2) = 1 := by
  unfold QuadEvalV at h; simpa only [OfNat.ofNat, One.one, natCast_nat, power_nat] using h
private theorem slowDelay_ne_two_nat (ast : PrimrecAST) (φ₀ x t : Nat) : evaluate (slowDelayCode ast φ₀) x t ≠ 2 := by
  have h := (slowDelay_correct_falseV (V := Nat) ast φ₀ x).2 t; rw [natCast_nat] at h; exact fun ht => h (by rw [ht]; rfl)
private theorem binary_halts_false_of_quad {p : PNP.BinaryMachine.Program} {e c : Nat} (he : e = Encodable.encode p)
    (hq : ∀ x : Nat, evaluate e x (c * (WordNormalization.length x + 1) ^ 2) = 1) (hcorr : ∀ x t : Nat, evaluate e x t ≠ 2) (xs : List Bool) :
    PNP.BinaryMachine.evaluate p xs (c * (xs.length + 1) ^ 2) = some false ∧ ∀ t : Nat, PNP.BinaryMachine.evaluate p xs t ≠ some true := by
  have h1 := hq (encodeWord (V := Nat) xs)
  rw [(WordNormalization.length_encodeWord (V := Nat) xs).trans (natCast_nat xs.length), he, PNP.ArithmeticCorrespondence.evaluate_encodeWord] at h1
  refine ⟨Encodable.encode_injective (h1.trans (rfl : 1 = Encodable.encode (some false))), fun t ht => ?_⟩
  have h2 := hcorr (encodeWord (V := Nat) xs) t; rw [he, PNP.ArithmeticCorrespondence.evaluate_encodeWord, ht] at h2; exact h2 rfl
private theorem evalCode_of_evaluate {p : PNP.BinaryMachine.Program} {e fuel : Nat} {xs : List Bool}
    (he : e = Encodable.encode p) (h : PNP.BinaryMachine.evaluate p xs fuel = some false) :
    PNP.BinaryMachine.evalCode e xs fuel = some false := by rw [he, PNP.BinaryBlock.evalCode_encode_eq_evaluate]; exact h

/-- Assuming `Consistent Peano`, the arithmetic evaluator on `e_slow` returns
`1` (encoding `some false`) on every `x : Nat` within `c_slow_nat * (|x| + 1)^2` steps. -/
theorem e_slow_evaluate_nat_quadratic [Entailment.Consistent Peano] (x : Nat) :
    evaluate e_slow x (c_slow_nat * (WordNormalization.length x + 1) ^ 2) = 1 := by
  dsimp only [e_slow, c_slow_nat]
  have hcon : ¬someProof.Evalb (M := Nat) ![] := by rw [someProof_eval]; exact (standard_consistent Peano).mpr inferInstance
  exact quadEval_nat (slowDelay_timeout_quadraticV (V := Nat) checkProofPeanoAST 13
    ((exists_checkProofPeanoAST_result_ne_zero_iff_someProof Nat).not.mpr hcon) x)
/-- Assuming `Consistent Peano`, `slowProgram` halts with `some false` on every
binary input `xs` within `c_slow_nat * (xs.length + 1)^2` steps and never
outputs `some true` at any fuel. -/
theorem slowProgram_halts_false_quadratic [Entailment.Consistent Peano] (xs : List Bool) :
    PNP.BinaryMachine.evaluate slowProgram xs (c_slow_nat * (xs.length + 1) ^ 2) = some false ∧
      ∀ t : Nat, PNP.BinaryMachine.evaluate slowProgram xs t ≠ some true :=
  binary_halts_false_of_quad e_slow_eq_encode e_slow_evaluate_nat_quadratic
    (fun x t => by exact slowDelay_ne_two_nat checkProofPeanoAST 13 x t) xs
/-- Assuming `Consistent Peano`, `BinaryMachine.evalCode e_slow` halts with
`some false` on every input `xs` within `c_slow_nat * (xs.length + 1)^2` steps. -/
theorem evalCode_e_slow_quadratic [Entailment.Consistent Peano] (xs : List Bool) :
    PNP.BinaryMachine.evalCode e_slow xs (c_slow_nat * (xs.length + 1) ^ 2) = some false :=
  evalCode_of_evaluate e_slow_eq_encode (slowProgram_halts_false_quadratic xs).1
/-! ### 2. First-Order `Peano` Formulas & Unextractable Polynomial Bound -/

/-- First-order arithmetic formula `correctFalse(e)` asserting that program
code `e` halts with output `1` (`some false`) on every input `x` and never
outputs `2` (`some true`). -/
def correctFalse : ArithmeticSemisentence 1 := “e. ∀ x, (∃ t, !evaluateDef.val 1 e x t) ∧ ∀ t, ¬!evaluateDef.val 2 e x t”
/-- First-order arithmetic formula `runsWithin(e, c, k)` asserting that program
code `e` halts (output `z > 0`) on every input `x` within `c * (|x| + 1)^k` steps. -/
def runsWithin : ArithmeticSemisentence 3 :=
  “e c k. ∀ x, ∃ l p z, !WordNormalization.lengthDef.val l x ∧ !powerDef.val p k (l + 1) ∧ !evaluateDef.val z e x (c * p) ∧ 0 < z”
/-- Alias for `runsWithin`, naming the polynomial time-bound relation on `(e, c, k)`. -/
abbrev timeBound : ArithmeticSemisentence 3 := runsWithin
/-- First-order arithmetic formula `constFalseCert(e, c, k)` asserting that
program code `e` halts with output `1` (`some false`) on every input `x` within
`c * (|x| + 1)^k` steps. -/
def constFalseCert : ArithmeticSemisentence 3 :=
  “e c k. ∀ x, ∃ l p, !WordNormalization.lengthDef.val l x ∧ !powerDef.val p k (l + 1) ∧ !evaluateDef.val 1 e x (c * p)”

private theorem fin3_eq {α : Type*} {f g : Fin 3 → α} (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : f = g :=
  funext (Fin.cases h0 (Fin.cases h1 (Fin.cases h2 fun i => i.elim0)))

section FormulaEval
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
/-- Semantic characterization of `correctFalse` in any `𝗜𝚺₁` model `V`. -/
@[simp] theorem correctFalse_eval (e : V) : correctFalse.Evalb ![e] ↔ ∀ x : V, (∃ t : V, evaluate e x t = 1) ∧ ∀ t : V, evaluate e x t ≠ 2 := by
  simp [correctFalse, eval_substs, Evalb, Matrix.fun_eq_vec_four, eq_comm]
/-- Semantic characterization of `runsWithin` in any `𝗜𝚺₁` model `V`. -/
@[simp] theorem runsWithin_eval (e c k : V) : runsWithin.Evalb ![e, c, k] ↔ ∀ x : V, evaluate e x (c * power (WordNormalization.length x + 1) k) ≠ 0 := by
  simp [runsWithin, eval_substs, Evalb, Matrix.fun_eq_vec_two, Matrix.fun_eq_vec_three, Matrix.fun_eq_vec_four, pos_iff_ne_zero]
/-- Semantic characterization of `constFalseCert` in any `𝗜𝚺₁` model `V`. -/
@[simp] theorem constFalseCert_eval (e c k : V) : constFalseCert.Evalb ![e, c, k] ↔ ∀ x : V, evaluate e x (c * power (WordNormalization.length x + 1) k) = 1 := by
  simp [constFalseCert, eval_substs, Evalb, Matrix.fun_eq_vec_two, Matrix.fun_eq_vec_three, Matrix.fun_eq_vec_four, eq_comm]
private theorem val_closed_num (n : Nat) :
    Semiterm.val (M := V) ![] Empty.elim (↑n : ClosedTerm ℒₒᵣ) = (n : V) := by simp [numeral_eq_natCast]
private theorem models_subst3 {φ : ArithmeticSemisentence 3} (e c k : Nat) :
    (V↓[ℒₒᵣ] ⊧ φ/[(↑e : ClosedTerm ℒₒᵣ), ↑c, ↑k]) ↔ φ.Evalb ![(e : V), (c : V), (k : V)] := by
  have hv : (Semiterm.val (M := V) ![] Empty.elim ∘ ⇑(Rew.subst ![(↑e : ClosedTerm ℒₒᵣ), ↑c, ↑k]) ∘ Semiterm.bvar) = ![(e : V), (c : V), (k : V)] :=
    fin3_eq (val_closed_num e) (val_closed_num c) (val_closed_num k)
  simp only [models_iff, Rewriting.subst, eval_rew, hv, Empty.eq_elim, Evalb]
private theorem models_exists2_subst3 {φ : ArithmeticSemisentence 3} (e : Nat) :
    (V↓[ℒₒᵣ] ⊧ ∃¹ ∃¹ (φ/[(↑e : Semiterm ℒₒᵣ Empty 2), #1, #0])) ↔ ∃ c k : V, φ.Evalb ![(e : V), c, k] := by
  simp only [models_iff, eval_ex, Rewriting.subst, eval_rew, Empty.eq_elim, Evalb]
  refine exists_congr fun c => exists_congr fun k => iff_of_eq <|
    congrArg₂ (Semiformula.Eval · · φ) (fin3_eq (by simp [numeral_eq_natCast]) rfl rfl) rfl
end FormulaEval

private theorem pa_correctFalse_of_eval {e : Nat} (h : ∀ {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano], correctFalse.Evalb (M := M) ![(e : M)]) :
    Peano ⊢ correctFalse/[(↑e : ClosedTerm ℒₒᵣ)] :=
  complete.{0} Peano _ fun M _ _ => by simpa [models_iff, eval_substs, Evalb, Matrix.constant_eq_singleton, numeral_eq_natCast] using h (M := M)
/-- `Peano` proves that `e_slow` is a total constant-`false` program. -/
theorem pa_e_slow_correctFalse : Peano ⊢ correctFalse/[(↑e_slow : ClosedTerm ℒₒᵣ)] :=
  pa_correctFalse_of_eval fun {M} _ _ => (correctFalse_eval (e_slow : M)).mpr (by exact slowDelay_correct_falseV (V := M) checkProofPeanoAST 13)
/-- `Peano` proves the existential polynomial clock certificate
`∃ c k, constFalseCert(e_slow, c, k)`. -/
theorem pa_e_slow_exists_constFalseCert : Peano ⊢ ∃¹ ∃¹ (constFalseCert/[(↑e_slow : Semiterm ℒₒᵣ Empty 2), #1, #0]) :=
  complete.{0} Peano _ fun M _ _ => (models_exists2_subst3 e_slow).mpr <|
    (slowDelay_poly_clock_existsV (V := M) checkProofPeanoAST 13).elim fun c hc => hc.elim fun k hk =>
      ⟨c, k, (constFalseCert_eval _ _ _).mpr fun x => by exact hk.2 x⟩
/-- `Peano` proves the existential polynomial time bound
`∃ c k, runsWithin(e_slow, c, k)`. -/
theorem pa_e_slow_exists_runsWithin : Peano ⊢ ∃¹ ∃¹ (runsWithin/[(↑e_slow : Semiterm ℒₒᵣ Empty 2), #1, #0]) :=
  complete.{0} Peano _ fun M _ _ => (models_exists2_subst3 e_slow).mpr <|
    (slowDelay_poly_clock_existsV (V := M) checkProofPeanoAST 13).elim fun c hc => hc.elim fun k hk =>
      ⟨c, k, (runsWithin_eval _ _ _).mpr fun x => by dsimp only [e_slow]; rw [hk.2 x]; exact Arithmetic.one_ne_zero⟩

private theorem pa_constFalse_imp_runsWithin (e c k : Nat) :
    Peano ⊢ constFalseCert/[(↑e : ClosedTerm ℒₒᵣ), ↑c, ↑k] 🡒 runsWithin/[(↑e : ClosedTerm ℒₒᵣ), ↑c, ↑k] :=
  complete.{0} Peano _ fun M _ _ => by
    simp only [models_iff, map_imply, arrow_eq]
    intro hc; have hc' := (constFalseCert_eval _ _ _).mp ((models_subst3 e c k).mp hc)
    exact (models_subst3 e c k).mpr ((runsWithin_eval _ _ _).mpr fun x => by rw [hc' x]; exact Arithmetic.one_ne_zero)
/-- For any standard numerals `c k : Nat`, `Peano` proves that
`runsWithin(e_slow, c, k)` forces the least contradiction proof (if one exists)
to have code at most `k` (`firstProofAtMost k`). -/
theorem e_slow_runsWithin_firstProofAtMost (c k : Nat) :
    Peano ⊢ runsWithin/[(↑e_slow : ClosedTerm ℒₒᵣ), ↑c, ↑k] 🡒 firstProofAtMost k :=
  complete.{0} Peano _ fun M _ _ => by
    simp only [models_iff, map_imply, arrow_eq]
    intro hruns; have hclock := (runsWithin_eval _ _ _).mp ((models_subst3 e_slow c k).mp hruns); dsimp only [e_slow] at hclock
    simp [firstProofAtMost, leastProof, numeral_eq_natCast]
    -- A least contradiction proof `d₀ > k` triggers a delay exceeding `c * (|x| + 1)^k`, contradicting `hclock`.
    exact fun d₀ hd_prf hd_min => slowDelay_least_witness_forces_cutoff checkProofPeanoAST 13 c k d₀
      ((checkProofPeanoAST_result_ne_zero_iff_proof M d₀).mpr hd_prf)
      (fun q hq => Classical.not_not.mp fun hne => hd_min q hq ((checkProofPeanoAST_result_ne_zero_iff_proof M q).mp hne)) hclock
/-- For any standard `c k : Nat`, `Peano` proves
`runsWithin(e_slow, c, k) → (someProof → boundedProofLE k)`. -/
theorem e_slow_runsWithin_forces_cutoff (c k : Nat) :
    Peano ⊢ runsWithin/[(↑e_slow : ClosedTerm ℒₒᵣ), ↑c, ↑k] 🡒 (someProof 🡒 boundedProofLE k) :=
  Entailment.C_trans (e_slow_runsWithin_firstProofAtMost c k) (firstProofAtMost_forces_cutoff k)
/-- For any standard `c k : Nat`, `Peano` proves
`constFalseCert(e_slow, c, k) → (someProof → boundedProofLE k)`. -/
theorem e_slow_constFalseCert_forces_cutoff (c k : Nat) :
    Peano ⊢ constFalseCert/[(↑e_slow : ClosedTerm ℒₒᵣ), ↑c, ↑k] 🡒 (someProof 🡒 boundedProofLE k) :=
  Entailment.C_trans (pa_constFalse_imp_runsWithin e_slow c k) (e_slow_runsWithin_forces_cutoff c k)
/-- Assuming `Consistent Peano`, no standard `(c, k)` time bound for `e_slow`
is provable in `Peano`. -/
theorem no_certified_runsWithin [Entailment.Consistent Peano] (c k : Nat) : Peano ⊬ runsWithin/[(↑e_slow : ClosedTerm ℒₒᵣ), ↑c, ↑k] :=
  finite_obstruction_inclusive _ k (e_slow_runsWithin_forces_cutoff c k)
/-- Assuming `Consistent Peano`, no standard `(c, k)` constant-`false` clock
certificate for `e_slow` is provable in `Peano`. -/
theorem no_certified_constFalseCert [Entailment.Consistent Peano] (c k : Nat) : Peano ⊬ constFalseCert/[(↑e_slow : ClosedTerm ℒₒᵣ), ↑c, ↑k] :=
  finite_obstruction_inclusive _ k (e_slow_constFalseCert_forces_cutoff c k)

/-- Combined unextractability statement for `e_slow` and `timeBound`: `Peano`
proves `correctFalse/[↑e_slow]` and `∃ c k, timeBound(e_slow, c, k)`, yet under
`Consistent Peano` proves `timeBound(e_slow, c, k)` for no standard `c, k : Nat`. -/
theorem e_slow_unextractable_timeBound [Entailment.Consistent Peano] :
    (Peano ⊢ correctFalse/[(↑e_slow : ClosedTerm ℒₒᵣ)]) ∧ (Peano ⊢ ∃¹ ∃¹ (timeBound/[(↑e_slow : Semiterm ℒₒᵣ Empty 2), #1, #0])) ∧
    ∀ c k : Nat, Peano ⊬ timeBound/[(↑e_slow : ClosedTerm ℒₒᵣ), ↑c, ↑k] := ⟨pa_e_slow_correctFalse, pa_e_slow_exists_runsWithin, no_certified_runsWithin⟩
/-- Combined unextractability statement for `e_slow` and `constFalseCert`:
`Peano` proves `correctFalse/[↑e_slow]` and `∃ c k, constFalseCert(e_slow, c, k)`,
yet under `Consistent Peano` proves `constFalseCert(e_slow, c, k)` for no
standard `c, k : Nat`. -/
theorem e_slow_unextractable_constFalseCert [Entailment.Consistent Peano] :
    (Peano ⊢ correctFalse/[(↑e_slow : ClosedTerm ℒₒᵣ)]) ∧ (Peano ⊢ ∃¹ ∃¹ (constFalseCert/[(↑e_slow : Semiterm ℒₒᵣ Empty 2), #1, #0])) ∧
    ∀ c k : Nat, Peano ⊬ constFalseCert/[(↑e_slow : ClosedTerm ℒₒᵣ), ↑c, ↑k] := ⟨pa_e_slow_correctFalse, pa_e_slow_exists_constFalseCert, no_certified_constFalseCert⟩
/-- Existential packaging of `e_slow_unextractable_timeBound`: assuming
`Consistent Peano`, there exists a program code `e : Nat` with PA-provable
`correctFalse` and existential `timeBound` but no PA-provable standard `(c, k)`
time bound. -/
theorem fixed_slow_program_theorem [Entailment.Consistent Peano] :
    ∃ e : Nat, (Peano ⊢ correctFalse/[(↑e : ClosedTerm ℒₒᵣ)]) ∧ (Peano ⊢ ∃¹ ∃¹ (timeBound/[(↑e : Semiterm ℒₒᵣ Empty 2), #1, #0])) ∧
      ∀ c k : Nat, Peano ⊬ timeBound/[(↑e : ClosedTerm ℒₒᵣ), ↑c, ↑k] := ⟨e_slow, e_slow_unextractable_timeBound⟩
/-- Existential packaging of `e_slow_unextractable_constFalseCert`: assuming
`Consistent Peano`, there exists a program code `e : Nat` with PA-provable
`correctFalse` and existential `constFalseCert` but no PA-provable standard
`(c, k)` clock certificate. -/
theorem fixed_slow_program_constFalse_theorem [Entailment.Consistent Peano] :
    ∃ e : Nat, (Peano ⊢ correctFalse/[(↑e : ClosedTerm ℒₒᵣ)]) ∧ (Peano ⊢ ∃¹ ∃¹ (constFalseCert/[(↑e : Semiterm ℒₒᵣ Empty 2), #1, #0])) ∧
      ∀ c k : Nat, Peano ⊬ constFalseCert/[(↑e : ClosedTerm ℒₒᵣ), ↑c, ↑k] := ⟨e_slow, e_slow_unextractable_constFalseCert⟩
/-! ### 3. Constructive `PrenexBounded` Normal Forms & `Heyting` Non-Extractability -/

/-- `𝚷ᴬ₁` formulation of `runsWithin` with variable order `(k, c, e)` matching
`ExistentialClockErasure.rawCert`. -/
def runsWithinPi : 𝚷ᴬ₁.Semisentence 3 := .mkPi “k c e. ∀ x l p, !WordNormalization.lengthDef.val l x → !powerDef.val p k (l + 1) → ¬!evaluateDef.val 0 e x (c * p)”
/-- `𝚷ᴬ₁` formulation of `constFalseCert` with variable order `(k, c, e)`
matching `ExistentialClockErasure.rawCert`. -/
def constFalseCertPi : 𝚷ᴬ₁.Semisentence 3 := .mkPi “k c e. ∀ x l p z, !WordNormalization.lengthDef.val l x → !powerDef.val p k (l + 1) → !evaluateDef.val z e x (c * p) → z = 1”
/-- `PrenexBounded` single-universal normal form of `runsWithinPi` obtained via
`ConstructivePrenex.collectPi1`. -/
def runsWithinMatrix : ArithmeticSemisentence 3 := ∀¹ (collectPi1 runsWithinPi.val)
/-- `PrenexBounded` single-universal normal form of `constFalseCertPi` obtained
via `ConstructivePrenex.collectPi1`. -/
def constFalseMatrix : ArithmeticSemisentence 3 := ∀¹ (collectPi1 constFalseCertPi.val)
/-- Existential-clock formula `∃ c k, runsWithinMatrix(k, c, e)` in
`ExistentialClockErasure.rawCert` form. -/
def slowPolytime : ArithmeticSemisentence 1 := rawCert runsWithinMatrix
/-- Existential-clock formula `∃ c k, constFalseMatrix(k, c, e)` in
`ExistentialClockErasure.rawCert` form. -/
def slowConstFalsePsi : ArithmeticSemisentence 1 := rawCert constFalseMatrix
/-- `runsWithinMatrix` satisfies the syntactic `PrenexBounded` predicate needed
for `ExistentialClockErasure`. -/
theorem runsWithinMatrix_supported : PrenexBounded runsWithinMatrix := collectPi1_prenexBounded runsWithinPi.pi_prop
/-- `constFalseMatrix` satisfies the syntactic `PrenexBounded` predicate needed
for `ExistentialClockErasure`. -/
theorem constFalseMatrix_supported : PrenexBounded constFalseMatrix := collectPi1_prenexBounded constFalseCertPi.pi_prop
/-- Semantic equivalence between `runsWithinPi(k, c, e)` and `runsWithin(e, c, k)`
in every `𝗜𝚺₁` model `V`. -/
@[simp] theorem runsWithinPi_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k c e : V) :
    runsWithinPi.val.Evalb ![k, c, e] ↔ runsWithin.Evalb ![e, c, k] := by rw [runsWithin_eval]; simp [runsWithinPi, Evalb, eq_comm]
/-- Semantic equivalence between `constFalseCertPi(k, c, e)` and
`constFalseCert(e, c, k)` in every `𝗜𝚺₁` model `V`. -/
@[simp] theorem constFalseCertPi_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k c e : V) :
    constFalseCertPi.val.Evalb ![k, c, e] ↔ constFalseCert.Evalb ![e, c, k] := by
  rw [constFalseCert_eval, show constFalseCertPi.val.Evalb ![k, c, e] ↔ ∀ x x₁ x₂ x₃ : V,
    x₁ = WordNormalization.length x → x₂ = power (x₁ + 1) k → x₃ = evaluate e x (c * x₂) → x₃ = 1 by simp [constFalseCertPi, Evalb]]
  exact ⟨fun h x => h x _ _ _ rfl rfl rfl, by rintro h x _ _ _ rfl rfl hz; exact hz.trans (h x)⟩

-- Uniformly transfer `Peano` provability between the original `φ` and the `collectPi1` `rawCert` normal form (both existentially and per fixed `(c, k)`).
private theorem pa_pi3_rawCert_equiv (P : 𝚷ᴬ₁.Semisentence 3) (φ : ArithmeticSemisentence 3)
    (heval : ∀ {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano] (k c e : M), P.val.Evalb ![k, c, e] ↔ φ.Evalb ![e, c, k]) (e : Nat) :
    (Peano ⊢ (∃¹ ∃¹ (φ/[(↑e : Semiterm ℒₒᵣ Empty 2), #1, #0])) 🡘 (rawCert (∀¹ (collectPi1 P.val)))/[(↑e : ClosedTerm ℒₒᵣ)]) ∧
    ∀ c k : Nat, Peano ⊢ φ/[(↑e : ClosedTerm ℒₒᵣ), ↑c, ↑k] 🡘 (∀¹ (collectPi1 P.val))/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑e] := by
  have hp := collectPi1_provable P.pi_prop
  have hs_iff : ∀ {M : Type} [ORingStructure M] (hM : M↓[ℒₒᵣ] ⊧* Peano) (k c e : M), P.val.Evalb ![k, c, e] ↔ (∀¹ (collectPi1 P.val)).Evalb ![k, c, e] := fun hM k c e => by
    have hs := Theory.Proof.sound hp hM; simp only [models_iff, eval_allClosure, map_iff, iff_eq] at hs; simpa only [Evalb] using hs ![k, c, e]
  refine ⟨complete.{0} Peano _ fun M _ hM => ?_, fun c k => complete.{0} Peano _ fun M _ hM => ?_⟩
  · simp only [models_iff, map_iff, iff_eq]; change (M↓[ℒₒᵣ] ⊧ _) ↔ (M↓[ℒₒᵣ] ⊧ _)
    rw [models_exists2_subst3]; simp only [models_iff, rawCert, Rewriting.subst, eval_ex, eval_rew, Empty.eq_elim]
    refine exists_congr fun c => exists_congr fun k => ?_; rw [← heval k c (e : M), hs_iff hM k c (e : M)]
    exact iff_of_eq (congrArg₂ (Semiformula.Eval · · _) (fin3_eq rfl rfl (by dsimp; exact (val_closed_num e).symm)) (funext fun x => x.elim))
  · simp only [models_iff, map_iff, iff_eq]; change (M↓[ℒₒᵣ] ⊧ _) ↔ (M↓[ℒₒᵣ] ⊧ _); rw [models_subst3, models_subst3, ← heval, hs_iff hM]

/-- For any `PrenexBounded` 3-ary matrix `M` and fixed `e : Nat`,
`Peano ⊢ (rawCert M)/[↑e]` is equivalent to
`Heyting ⊢ ∼∼(intuitionisticReading ((rawCert M)/[↑e]))`. -/
theorem pa_rawCert_instance_iff_heyting_doubleNeg (M : ArithmeticSemisentence 3) (hM : PrenexBounded M) (e : Nat) :
    (Peano ⊢ (rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)]) ↔ (Heyting ⊢ ∼∼(intuitionisticReading ((rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)]))) := by
  have herase : H ⊢ ((((rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)])ᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) 🡘
      ((∼∼(intuitionisticReading ((rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)])) : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) := by
    simpa only [map_iff] using OpenTheory.ofTheory (T := H) (heyting_rawCert_instance_doubleNeg_erasure M hM e)
  have hiff := Entailment.iff_of_E herase
  refine ⟨fun hpa => OpenTheory.toTheory (T := H) (hiff.mp (by simpa only [rew_doubleNegation] using OpenTheory.ofTheory (T := H) (PNP.HANegativeTranslation.pa_to_heyting hpa))),
    fun hha => (PNP.NegativeCertificates.pa_negative_provable_iff _).mp (PNP.HAClassicalEmbedding.heyting_to_pa (OpenTheory.toTheory (T := H) (hiff.mpr (OpenTheory.ofTheory (T := H) hha))))⟩

/-- Numerical existence property for `rawCert M` via the standard-root Kripke
model: if `Heyting ⊢ intuitionisticReading ((rawCert M)/[↑e])`, then there
exist standard numerals `c k : Nat` with `Peano ⊢ M/[↑k, ↑c, ↑e]`. -/
theorem heyting_rawCert_instance_has_pa_clock (M : ArithmeticSemisentence 3) (e : Nat) (h : Heyting ⊢ intuitionisticReading ((rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)])) :
    ∃ c k : Nat, Peano ⊢ M/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑e] := by
  classical
  -- If every `(c, k)` had a PA countermodel `Mod (c, k)`, gluing them below a standard root would falsify `rawCert M` at the root.
  by_contra hn; choose Mod hMod using fun i : Nat × Nat => exists_countermodel _ fun hp => hn ⟨i.1, i.2, hp⟩
  obtain ⟨d⟩ := h; obtain ⟨c, k, hf⟩ := heyting_sound (fun i : Nat × Nat => (Mod i).Domain) d
  let N : ArithmeticSemisentence 2 := (Rew.subst ![(↑e : ClosedTerm ℒₒᵣ)]).q.q ▹ M
  have htr := (reading_truth (V := (Mod (c, k)).Domain) N (arithmeticEmbeddings (fun i : Nat × Nat => (Mod i).Domain) (c, k) ∘ ![k, c]) Empty.elim).mp
    (by simpa [N, rawCert, Rewriting.subst, reading_rew, intuitionisticReading, leaf, Truth, Empty.eq_elim] using persistence _ _ (intuitionisticReading N) ![k, c] Empty.elim hf (c, k))
  apply hMod (c, k); rw [models_subst3]; dsimp only [Evalb]
  have htr' : ((Rew.subst ![(↑e : ClosedTerm ℒₒᵣ)]).q.q ▹ M).Eval (arithmeticEmbeddings (fun i : Nat × Nat => (Mod i).Domain) (c, k) ∘ ![k, c]) Empty.elim := htr
  rw [eval_rew] at htr'; convert htr' using 2
  exact fin3_eq rfl rfl (by change _ = FirstOrder.Semiterm.val _ Empty.elim (Rew.bShift (Rew.bShift (↑e : ClosedTerm ℒₒᵣ))); simp [Matrix.empty_eq, numeral_eq_natCast])

/-- Whenever `Peano` proves `(rawCert M)/[↑e]` for a `PrenexBounded` matrix `M`
but proves `M/[↑k, ↑c, ↑e]` for no standard `c, k : Nat`, `Heyting` proves
`∼∼(intuitionisticReading ((rawCert M)/[↑e]))` while proving neither the
unnegated existential nor its double-negation stability. -/
theorem rawCert_instance_faithful_consequences (M : ArithmeticSemisentence 3) (hM : PrenexBounded M) (e : Nat)
    (hex : Peano ⊢ (rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)]) (hno : ∀ c k : Nat, Peano ⊬ M/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑e]) :
    (Heyting ⊢ ∼∼(intuitionisticReading ((rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)]))) ∧ (Heyting ⊬ intuitionisticReading ((rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)])) ∧
    (Heyting ⊬ (∼∼(intuitionisticReading ((rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)])) 🡒 intuitionisticReading ((rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)]))) :=
  have hnn := (pa_rawCert_instance_iff_heyting_doubleNeg M hM e).mp hex
  have hnot := fun h => (heyting_rawCert_instance_has_pa_clock M e h).elim fun c hc => hc.elim fun k hck => hno c k hck
  ⟨hnn, hnot, PNP.ObjectLogic.not_stable hnn hnot⟩

/-- `Peano` proves the `PrenexBounded` existential-clock sentence
`slowPolytime/[↑e_slow]`. -/
theorem pa_e_slow_slowPolytime : Peano ⊢ slowPolytime/[(↑e_slow : ClosedTerm ℒₒᵣ)] :=
  (Entailment.iff_of_E (pa_pi3_rawCert_equiv runsWithinPi runsWithin runsWithinPi_eval e_slow).1).mp pa_e_slow_exists_runsWithin
/-- `Peano` proves the `PrenexBounded` existential-clock sentence
`slowConstFalsePsi/[↑e_slow]`. -/
theorem pa_e_slow_slowConstFalsePsi : Peano ⊢ slowConstFalsePsi/[(↑e_slow : ClosedTerm ℒₒᵣ)] :=
  (Entailment.iff_of_E (pa_pi3_rawCert_equiv constFalseCertPi constFalseCert constFalseCertPi_eval e_slow).1).mp pa_e_slow_exists_constFalseCert
/-- Assuming `Consistent Peano`, `Peano` proves `runsWithinMatrix/[↑k, ↑c, ↑e_slow]`
for no standard `c, k : Nat`. -/
theorem no_certified_runsWithinMatrix [Entailment.Consistent Peano] (c k : Nat) : Peano ⊬ runsWithinMatrix/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑e_slow] :=
  fun hm => no_certified_runsWithin c k ((Entailment.iff_of_E ((pa_pi3_rawCert_equiv runsWithinPi runsWithin runsWithinPi_eval e_slow).2 c k)).mpr hm)
/-- Assuming `Consistent Peano`, `Peano` proves `constFalseMatrix/[↑k, ↑c, ↑e_slow]`
for no standard `c, k : Nat`. -/
theorem no_certified_constFalseMatrix [Entailment.Consistent Peano] (c k : Nat) : Peano ⊬ constFalseMatrix/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑e_slow] :=
  fun hm => no_certified_constFalseCert c k ((Entailment.iff_of_E ((pa_pi3_rawCert_equiv constFalseCertPi constFalseCert constFalseCertPi_eval e_slow).2 c k)).mpr hm)
/-- Under `Consistent Peano`, `Heyting` proves the double negation of
`intuitionisticReading (slowPolytime/[↑e_slow])`, while proving neither the
unnegated existential nor its double-negation stability. -/
theorem e_slow_heyting_timeBound_consequences [Entailment.Consistent Peano] :
    (Heyting ⊢ ∼∼(intuitionisticReading (slowPolytime/[(↑e_slow : ClosedTerm ℒₒᵣ)]))) ∧ (Heyting ⊬ intuitionisticReading (slowPolytime/[(↑e_slow : ClosedTerm ℒₒᵣ)])) ∧
    (Heyting ⊬ (∼∼(intuitionisticReading (slowPolytime/[(↑e_slow : ClosedTerm ℒₒᵣ)])) 🡒 intuitionisticReading (slowPolytime/[(↑e_slow : ClosedTerm ℒₒᵣ)]))) :=
  rawCert_instance_faithful_consequences runsWithinMatrix runsWithinMatrix_supported e_slow pa_e_slow_slowPolytime no_certified_runsWithinMatrix
/-- Under `Consistent Peano`, `Heyting` proves the double negation of
`intuitionisticReading (slowConstFalsePsi/[↑e_slow])`, while proving neither
the unnegated existential nor its double-negation stability. -/
theorem e_slow_heyting_constFalse_consequences [Entailment.Consistent Peano] :
    (Heyting ⊢ ∼∼(intuitionisticReading (slowConstFalsePsi/[(↑e_slow : ClosedTerm ℒₒᵣ)]))) ∧ (Heyting ⊬ intuitionisticReading (slowConstFalsePsi/[(↑e_slow : ClosedTerm ℒₒᵣ)])) ∧
    (Heyting ⊬ (∼∼(intuitionisticReading (slowConstFalsePsi/[(↑e_slow : ClosedTerm ℒₒᵣ)])) 🡒 intuitionisticReading (slowConstFalsePsi/[(↑e_slow : ClosedTerm ℒₒᵣ)]))) :=
  rawCert_instance_faithful_consequences constFalseMatrix constFalseMatrix_supported e_slow pa_e_slow_slowConstFalsePsi no_certified_constFalseMatrix

end PNP.SlowProgram
