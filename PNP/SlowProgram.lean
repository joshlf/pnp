import PNP.ArithmeticRegisterExecution
import PNP.PrimitiveProofPredicate
import PNP.FiniteObstruction
import PNP.ArithmeticPowerLaws
import PNP.ArithmeticEvaluationPersistence
import PNP.ArithmeticCorrespondence
import PNP.ExistentialClockErasure

/-! Fixed slow constant-`false` `BinaryMachine` program `slowProgram` (`e_slow`) with a
`Peano`-provable existential polynomial clock, quadratic standard `Nat` runtime under
consistency, and no `Peano`-provable standard `(c, k)` polynomial bound (`#54` Part 2, `I.10`). -/
set_option maxHeartbeats 1600000

namespace PNP.SlowProgram
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ReifiedPartrec PNP.ComputablePeanoProof PNP.PrimitiveProofPredicate PNP.ArithmeticCoding
open PNP.ArithmeticEvaluator PNP.ArithmeticPowerLaws PNP.ArithmeticEvaluationPersistence
open PNP.ArithmeticRegisterExecution PNP.BoundedTranslation PNP.ExistentialClockErasure
open PNP.StandardRoot PNP.Witnesses PNP.LJPropositional PNP.ReadingTranslation PNP.TranslationErasure

/-! ### 1. Fixed Slow Program (`slowProgram`, `e_slow`) & Standard `Nat` Quadratic Runtime -/

def cSlowCode (ast : PrimrecAST) (φ₀ : Nat) : Nat := 96 * ((slowDelayRegProg ast φ₀).1 + 8) + 1
def slowProgram : PNP.BinaryMachine.Program := slowDelayProgram checkProofPeanoAST 13
def e_slow : Nat := slowDelayCode checkProofPeanoAST 13
def c_slow_nat : Nat := cSlowCode checkProofPeanoAST 13
theorem e_slow_eq_encode : e_slow = Encodable.encode slowProgram := rfl
private theorem e_slow_def : e_slow = slowDelayCode checkProofPeanoAST 13 := rfl
private theorem c_slow_def : c_slow_nat = cSlowCode checkProofPeanoAST 13 := rfl
private def QuadEvalV (V : Type*) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano] (e c : Nat) (x : V) : Prop :=
  evaluate ((e : Nat) : V) x (((c : Nat) : V) * power (WordNormalization.length x + 1) (2 : V)) = 1

private theorem slowDelay_timeout_quadraticV {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]
    (ast : PrimrecAST) (φ₀ : Nat) (hno : ¬∃ d : V, (toBlueprint_construction ast V).result ![] ⟪d, ((φ₀ : Nat) : V)⟫ ≠ 0) (x : V) :
    QuadEvalV V (slowDelayCode ast φ₀) (cSlowCode ast φ₀) x := by
  unfold QuadEvalV cSlowCode; let rTot := (slowDelayRegProg ast φ₀).1; let n := WordNormalization.length x
  have hr_pos : 0 < rTot := Nat.succ_pos _
  obtain ⟨T_reg, hT_hi, hhalt⟩ := slowDelayRegProg_timeoutV ast φ₀ n fun u _ h0 =>
    (searchASTProg_witness_of_stepZeroV ast φ₀ u h0).elim fun d hd => hno ⟨d, hd.2⟩
  obtain ⟨T_tot, _, htot_hi, hge, _⟩ := compileUnboundedProg_evalV_of_halts hr_pos (slowDelayRegProg ast φ₀).2 false x hhalt
  apply hge
  have h1 : T_reg + 1 ≤ 6 * (n + 1) := by rw [mul_add, mul_one]; exact (add_le_add hT_hi (le_refl 1)).trans (by rw [add_assoc]; exact add_le_add (le_refl _) (by norm_num))
  have h2 : T_reg + 2 * n + (rTot : V) + 4 ≤ ((rTot : V) + 8) * (n + 1) := by
    have h2a : 6 * n + 2 + 2 * n + (rTot : V) + 4 ≤ 8 * n + 8 + (rTot : V) := by
      rw [show 6 * n + 2 + 2 * n = 8 * n + 2 by rw [add_right_comm, ← add_mul]; norm_num,
        add_right_comm (8 * n) 2 (rTot : V), add_assoc (8 * n + (rTot : V)) 2 4, add_right_comm (8 * n) (rTot : V)]
      exact add_le_add (add_le_add (le_refl _) (by norm_num)) (le_refl _)
    have h2b : 8 * n + 8 + (rTot : V) ≤ ((rTot : V) + 8) * (n + 1) := by
      rw [add_mul, mul_add, mul_add, mul_one, mul_one, add_comm ((rTot : V) * n + (rTot : V))]; exact add_le_add (le_refl _) le_add_self
    exact (add_le_add (add_le_add (add_le_add hT_hi (le_refl _)) (le_refl _)) (le_refl _)).trans (h2a.trans h2b)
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

theorem e_slow_evaluate_nat_quadratic [Entailment.Consistent Peano] (x : Nat) :
    evaluate e_slow x (c_slow_nat * (WordNormalization.length x + 1) ^ 2) = 1 := by
  rw [e_slow_def, c_slow_def]
  have hcon : ¬PNP.FiniteObstruction.someProof.Evalb (M := Nat) ![] := by
    rw [PNP.FiniteObstruction.someProof_eval]; exact (standard_consistent Peano).mpr inferInstance
  exact quadEval_nat (slowDelay_timeout_quadraticV (V := Nat) checkProofPeanoAST 13
    ((exists_checkProofPeanoAST_result_ne_zero_iff_someProof Nat).not.mpr hcon) x)
theorem slowProgram_halts_false_quadratic [Entailment.Consistent Peano] (xs : List Bool) :
    PNP.BinaryMachine.evaluate slowProgram xs (c_slow_nat * (xs.length + 1) ^ 2) = some false ∧
      ∀ t : Nat, PNP.BinaryMachine.evaluate slowProgram xs t ≠ some true :=
  binary_halts_false_of_quad e_slow_eq_encode e_slow_evaluate_nat_quadratic
    (fun x t => by rw [e_slow_def]; exact slowDelay_ne_two_nat checkProofPeanoAST 13 x t) xs
theorem evalCode_e_slow_quadratic [Entailment.Consistent Peano] (xs : List Bool) :
    PNP.BinaryMachine.evalCode e_slow xs (c_slow_nat * (xs.length + 1) ^ 2) = some false :=
  evalCode_of_evaluate e_slow_eq_encode (slowProgram_halts_false_quadratic xs).1

/-! ### 2. First-Order `Peano` Formulas & `I.10` Unextractable Polynomial Bound (`#54`) -/

def correctFalse : ArithmeticSemisentence 1 := “e. ∀ x, (∃ t, !evaluateDef.val 1 e x t) ∧ ∀ t, ¬!evaluateDef.val 2 e x t”
def runsWithin : ArithmeticSemisentence 3 :=
  “e c k. ∀ x, ∃ l p z, !WordNormalization.lengthDef.val l x ∧ !powerDef.val p k (l + 1) ∧ !evaluateDef.val z e x (c * p) ∧ 0 < z”
abbrev timeBound : ArithmeticSemisentence 3 := runsWithin
def constFalseCert : ArithmeticSemisentence 3 :=
  “e c k. ∀ x, ∃ l p, !WordNormalization.lengthDef.val l x ∧ !powerDef.val p k (l + 1) ∧ !evaluateDef.val 1 e x (c * p)”

private theorem fin3_eq {α : Type*} {f g : Fin 3 → α} (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : f = g :=
  funext fun | ⟨0, _⟩ => h0 | ⟨1, _⟩ => h1 | ⟨2, _⟩ => h2

section FormulaEval
variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]
@[simp] theorem correctFalse_eval (e : V) : correctFalse.Evalb ![e] ↔ ∀ x : V, (∃ t : V, evaluate e x t = 1) ∧ ∀ t : V, evaluate e x t ≠ 2 := by
  simp [correctFalse, Semiformula.eval_substs, Semiformula.Evalb, Matrix.fun_eq_vec_four, eq_comm]
@[simp] theorem runsWithin_eval (e c k : V) : runsWithin.Evalb ![e, c, k] ↔ ∀ x : V, evaluate e x (c * power (WordNormalization.length x + 1) k) ≠ 0 := by
  simp [runsWithin, Semiformula.eval_substs, Semiformula.Evalb, Matrix.fun_eq_vec_two, Matrix.fun_eq_vec_three, Matrix.fun_eq_vec_four, pos_iff_ne_zero]
@[simp] theorem constFalseCert_eval (e c k : V) : constFalseCert.Evalb ![e, c, k] ↔ ∀ x : V, evaluate e x (c * power (WordNormalization.length x + 1) k) = 1 := by
  simp [constFalseCert, Semiformula.eval_substs, Semiformula.Evalb, Matrix.fun_eq_vec_two, Matrix.fun_eq_vec_three, Matrix.fun_eq_vec_four, eq_comm]
private theorem models_subst3 {φ : ArithmeticSemisentence 3} (e c k : Nat) :
    (V↓[ℒₒᵣ] ⊧ φ/[(↑e : ClosedTerm ℒₒᵣ), ↑c, ↑k]) ↔ φ.Evalb ![(e : V), (c : V), (k : V)] := by
  have hv : (Semiterm.val (M := V) ![] Empty.elim ∘ ⇑(Rew.subst ![(↑e : ClosedTerm ℒₒᵣ), ↑c, ↑k]) ∘ Semiterm.bvar) = ![(e : V), (c : V), (k : V)] :=
    fin3_eq (by simp [numeral_eq_natCast]) (by simp [numeral_eq_natCast]) (by simp [numeral_eq_natCast])
  simp only [models_iff, Rewriting.subst, Semiformula.eval_rew, hv, Empty.eq_elim, Semiformula.Evalb]
private theorem models_exists2_subst3 {φ : ArithmeticSemisentence 3} (e : Nat) :
    (V↓[ℒₒᵣ] ⊧ ∃¹ ∃¹ (φ/[(↑e : Semiterm ℒₒᵣ Empty 2), #1, #0])) ↔ ∃ c k : V, φ.Evalb ![(e : V), c, k] := by
  simp only [models_iff, Semiformula.eval_ex, Rewriting.subst, Semiformula.eval_rew, Empty.eq_elim, Semiformula.Evalb]
  refine exists_congr fun c => exists_congr fun k => iff_of_eq <|
    congrArg₂ (Semiformula.Eval · · φ) (fin3_eq (by simp [numeral_eq_natCast]) rfl rfl) rfl
end FormulaEval

private theorem pa_correctFalse_of_eval {e : Nat} (h : ∀ {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano], correctFalse.Evalb (M := M) ![(e : M)]) :
    Peano ⊢ correctFalse/[(↑e : ClosedTerm ℒₒᵣ)] :=
  complete.{0} Peano _ fun M _ _ => by simpa [models_iff, Semiformula.eval_substs, Semiformula.Evalb, Matrix.constant_eq_singleton, numeral_eq_natCast] using h (M := M)
theorem pa_e_slow_correctFalse : Peano ⊢ correctFalse/[(↑e_slow : ClosedTerm ℒₒᵣ)] :=
  pa_correctFalse_of_eval fun {M} _ _ => (correctFalse_eval (e_slow : M)).mpr (by rw [e_slow_def]; exact slowDelay_correct_falseV (V := M) checkProofPeanoAST 13)
theorem pa_e_slow_exists_constFalseCert : Peano ⊢ ∃¹ ∃¹ (constFalseCert/[(↑e_slow : Semiterm ℒₒᵣ Empty 2), #1, #0]) :=
  complete.{0} Peano _ fun M _ _ => (models_exists2_subst3 e_slow).mpr <|
    (slowDelay_poly_clock_existsV (V := M) checkProofPeanoAST 13).elim fun c hc => hc.elim fun k hk =>
      ⟨c, k, (constFalseCert_eval _ _ _).mpr fun x => by rw [e_slow_def]; exact hk.2 x⟩
theorem pa_e_slow_exists_runsWithin : Peano ⊢ ∃¹ ∃¹ (runsWithin/[(↑e_slow : Semiterm ℒₒᵣ Empty 2), #1, #0]) :=
  complete.{0} Peano _ fun M _ _ => (models_exists2_subst3 e_slow).mpr <|
    (slowDelay_poly_clock_existsV (V := M) checkProofPeanoAST 13).elim fun c hc => hc.elim fun k hk =>
      ⟨c, k, (runsWithin_eval _ _ _).mpr fun x => by rw [e_slow_def, hk.2 x]; exact Arithmetic.one_ne_zero⟩

private theorem pa_constFalse_imp_runsWithin (e c k : Nat) :
    Peano ⊢ constFalseCert/[(↑e : ClosedTerm ℒₒᵣ), ↑c, ↑k] 🡒 runsWithin/[(↑e : ClosedTerm ℒₒᵣ), ↑c, ↑k] :=
  complete.{0} Peano _ fun M _ _ => by
    suffices (M↓[ℒₒᵣ] ⊧ constFalseCert/[(↑e : ClosedTerm ℒₒᵣ), ↑c, ↑k]) → (M↓[ℒₒᵣ] ⊧ runsWithin/[(↑e : ClosedTerm ℒₒᵣ), ↑c, ↑k]) by simpa [models_iff] using this
    intro hc; have hc' := (constFalseCert_eval _ _ _).mp ((models_subst3 e c k).mp hc)
    exact (models_subst3 e c k).mpr ((runsWithin_eval _ _ _).mpr fun x => by rw [hc' x]; exact Arithmetic.one_ne_zero)
theorem e_slow_runsWithin_firstProofAtMost (c k : Nat) :
    Peano ⊢ runsWithin/[(↑e_slow : ClosedTerm ℒₒᵣ), ↑c, ↑k] 🡒 PNP.FiniteObstruction.firstProofAtMost k :=
  complete.{0} Peano _ fun M _ _ => by
    suffices (M↓[ℒₒᵣ] ⊧ runsWithin/[(↑e_slow : ClosedTerm ℒₒᵣ), ↑c, ↑k]) → (M↓[ℒₒᵣ] ⊧ PNP.FiniteObstruction.firstProofAtMost k) by simpa [models_iff] using this
    intro hruns; have hclock := (runsWithin_eval _ _ _).mp ((models_subst3 e_slow c k).mp hruns); rw [e_slow_def] at hclock
    simp [models_iff, PNP.FiniteObstruction.firstProofAtMost, PNP.FiniteObstruction.leastProof, numeral_eq_natCast]
    exact fun d₀ hd_prf hd_min => slowDelay_least_witness_forces_cutoff checkProofPeanoAST 13 c k d₀
      ((checkProofPeanoAST_result_ne_zero_iff_proof M d₀).mpr hd_prf)
      (fun q hq => Classical.not_not.mp fun hne => hd_min q hq ((checkProofPeanoAST_result_ne_zero_iff_proof M q).mp hne)) hclock
theorem e_slow_runsWithin_forces_cutoff (c k : Nat) :
    Peano ⊢ runsWithin/[(↑e_slow : ClosedTerm ℒₒᵣ), ↑c, ↑k] 🡒 (PNP.FiniteObstruction.someProof 🡒 PNP.FiniteObstruction.boundedProofLE k) :=
  Entailment.C_trans (e_slow_runsWithin_firstProofAtMost c k) (PNP.FiniteObstruction.firstProofAtMost_forces_cutoff k)
theorem e_slow_constFalseCert_forces_cutoff (c k : Nat) :
    Peano ⊢ constFalseCert/[(↑e_slow : ClosedTerm ℒₒᵣ), ↑c, ↑k] 🡒 (PNP.FiniteObstruction.someProof 🡒 PNP.FiniteObstruction.boundedProofLE k) :=
  Entailment.C_trans (pa_constFalse_imp_runsWithin e_slow c k) (e_slow_runsWithin_forces_cutoff c k)
theorem no_certified_runsWithin [Entailment.Consistent Peano] (c k : Nat) : Peano ⊬ runsWithin/[(↑e_slow : ClosedTerm ℒₒᵣ), ↑c, ↑k] :=
  PNP.FiniteObstruction.finite_obstruction_inclusive _ k (e_slow_runsWithin_forces_cutoff c k)
theorem no_certified_constFalseCert [Entailment.Consistent Peano] (c k : Nat) : Peano ⊬ constFalseCert/[(↑e_slow : ClosedTerm ℒₒᵣ), ↑c, ↑k] :=
  PNP.FiniteObstruction.finite_obstruction_inclusive _ k (e_slow_constFalseCert_forces_cutoff c k)

theorem e_slow_unextractable_timeBound [Entailment.Consistent Peano] :
    (Peano ⊢ correctFalse/[(↑e_slow : ClosedTerm ℒₒᵣ)]) ∧ (Peano ⊢ ∃¹ ∃¹ (timeBound/[(↑e_slow : Semiterm ℒₒᵣ Empty 2), #1, #0])) ∧
    ∀ c k : Nat, Peano ⊬ timeBound/[(↑e_slow : ClosedTerm ℒₒᵣ), ↑c, ↑k] := ⟨pa_e_slow_correctFalse, pa_e_slow_exists_runsWithin, no_certified_runsWithin⟩
theorem e_slow_unextractable_constFalseCert [Entailment.Consistent Peano] :
    (Peano ⊢ correctFalse/[(↑e_slow : ClosedTerm ℒₒᵣ)]) ∧ (Peano ⊢ ∃¹ ∃¹ (constFalseCert/[(↑e_slow : Semiterm ℒₒᵣ Empty 2), #1, #0])) ∧
    ∀ c k : Nat, Peano ⊬ constFalseCert/[(↑e_slow : ClosedTerm ℒₒᵣ), ↑c, ↑k] := ⟨pa_e_slow_correctFalse, pa_e_slow_exists_constFalseCert, no_certified_constFalseCert⟩
theorem fixed_slow_program_theorem [Entailment.Consistent Peano] :
    ∃ e : Nat, (Peano ⊢ correctFalse/[(↑e : ClosedTerm ℒₒᵣ)]) ∧ (Peano ⊢ ∃¹ ∃¹ (timeBound/[(↑e : Semiterm ℒₒᵣ Empty 2), #1, #0])) ∧
      ∀ c k : Nat, Peano ⊬ timeBound/[(↑e : ClosedTerm ℒₒᵣ), ↑c, ↑k] := ⟨e_slow, e_slow_unextractable_timeBound⟩
theorem fixed_slow_program_constFalse_theorem [Entailment.Consistent Peano] :
    ∃ e : Nat, (Peano ⊢ correctFalse/[(↑e : ClosedTerm ℒₒᵣ)]) ∧ (Peano ⊢ ∃¹ ∃¹ (constFalseCert/[(↑e : Semiterm ℒₒᵣ Empty 2), #1, #0])) ∧
      ∀ c k : Nat, Peano ⊬ constFalseCert/[(↑e : ClosedTerm ℒₒᵣ), ↑c, ↑k] := ⟨e_slow, e_slow_unextractable_constFalseCert⟩

/-! ### 3. Constructive `PrenexBounded` Normal Forms & `Heyting` Non-Extractability -/

def runsWithinPi : 𝚷ᴬ₁.Semisentence 3 := .mkPi “k c e. ∀ x l p, !WordNormalization.lengthDef.val l x → !powerDef.val p k (l + 1) → ¬!evaluateDef.val 0 e x (c * p)”
def constFalseCertPi : 𝚷ᴬ₁.Semisentence 3 := .mkPi “k c e. ∀ x l p z, !WordNormalization.lengthDef.val l x → !powerDef.val p k (l + 1) → !evaluateDef.val z e x (c * p) → z = 1”
def runsWithinMatrix : ArithmeticSemisentence 3 := ∀¹ (PNP.ConstructivePrenex.collectPi1 runsWithinPi.val)
def constFalseMatrix : ArithmeticSemisentence 3 := ∀¹ (PNP.ConstructivePrenex.collectPi1 constFalseCertPi.val)
def slowPolytime : ArithmeticSemisentence 1 := rawCert runsWithinMatrix
def slowConstFalsePsi : ArithmeticSemisentence 1 := rawCert constFalseMatrix
theorem runsWithinMatrix_supported : PrenexBounded runsWithinMatrix := PNP.ConstructivePrenex.collectPi1_prenexBounded runsWithinPi.pi_prop
theorem constFalseMatrix_supported : PrenexBounded constFalseMatrix := PNP.ConstructivePrenex.collectPi1_prenexBounded constFalseCertPi.pi_prop
@[simp] theorem runsWithinPi_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k c e : V) :
    runsWithinPi.val.Evalb ![k, c, e] ↔ runsWithin.Evalb ![e, c, k] := by simp [runsWithinPi, runsWithin_eval, Semiformula.Evalb, eq_comm]
@[simp] theorem constFalseCertPi_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (k c e : V) :
    constFalseCertPi.val.Evalb ![k, c, e] ↔ constFalseCert.Evalb ![e, c, k] := by
  rw [constFalseCert_eval]
  have hev : constFalseCertPi.val.Evalb ![k, c, e] ↔ ∀ x x₁ x₂ x₃ : V, x₁ = WordNormalization.length x → x₂ = power (x₁ + 1) k → x₃ = evaluate e x (c * x₂) → x₃ = 1 := by
    simp [constFalseCertPi, Semiformula.Evalb]
  rw [hev]; exact ⟨fun h x => h x _ _ _ rfl rfl rfl, by rintro h x _ _ _ rfl rfl hz; exact hz.trans (h x)⟩

private theorem pa_pi3_rawCert_equiv (P : 𝚷ᴬ₁.Semisentence 3) (φ : ArithmeticSemisentence 3)
    (heval : ∀ {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano] (k c e : M), P.val.Evalb ![k, c, e] ↔ φ.Evalb ![e, c, k]) (e : Nat) :
    (Peano ⊢ (∃¹ ∃¹ (φ/[(↑e : Semiterm ℒₒᵣ Empty 2), #1, #0])) 🡘 (rawCert (∀¹ (PNP.ConstructivePrenex.collectPi1 P.val)))/[(↑e : ClosedTerm ℒₒᵣ)]) ∧
    ∀ c k : Nat, Peano ⊢ φ/[(↑e : ClosedTerm ℒₒᵣ), ↑c, ↑k] 🡘 (∀¹ (PNP.ConstructivePrenex.collectPi1 P.val))/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑e] := by
  have hp := PNP.ConstructivePrenex.collectPi1_provable P.pi_prop; refine ⟨?_, fun c k => ?_⟩
  · apply complete.{0} Peano _; intro M _ _; have hs := Theory.Proof.sound hp (inferInstance : M↓[ℒₒᵣ] ⊧* Peano); simp [models_iff] at hs
    suffices (M↓[ℒₒᵣ] ⊧ ∃¹ ∃¹ (φ/[(↑e : Semiterm ℒₒᵣ Empty 2), #1, #0])) ↔ (M↓[ℒₒᵣ] ⊧ (rawCert (∀¹ (PNP.ConstructivePrenex.collectPi1 P.val)))/[(↑e : ClosedTerm ℒₒᵣ)]) by simpa [models_iff] using this
    rw [models_exists2_subst3]; simp only [models_iff, rawCert, Rewriting.subst, Semiformula.eval_ex, Semiformula.eval_rew, Empty.eq_elim]
    refine exists_congr fun c => exists_congr fun k => ?_
    have hs' : P.val.Evalb ![k, c, (e : M)] ↔ (∀¹ (PNP.ConstructivePrenex.collectPi1 P.val)).Evalb ![k, c, (e : M)] := by simpa [Semiformula.Evalb] using hs ![k, c, (e : M)]
    rw [← heval k c (e : M), hs']
    exact iff_of_eq (congrArg₂ (Semiformula.Eval · · _) (fin3_eq rfl rfl (by simp [Function.comp_def, numeral_eq_natCast])) (funext fun x => x.elim))
  · apply complete.{0} Peano _; intro M _ _; have hs := Theory.Proof.sound hp (inferInstance : M↓[ℒₒᵣ] ⊧* Peano); simp [models_iff] at hs
    suffices (M↓[ℒₒᵣ] ⊧ φ/[(↑e : ClosedTerm ℒₒᵣ), ↑c, ↑k]) ↔ (M↓[ℒₒᵣ] ⊧ (∀¹ (PNP.ConstructivePrenex.collectPi1 P.val))/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑e]) by simpa [models_iff] using this
    rw [models_subst3, models_subst3, ← heval]; simpa [Semiformula.Evalb] using hs ![(k : M), (c : M), (e : M)]

theorem pa_rawCert_instance_iff_heyting_doubleNeg (M : ArithmeticSemisentence 3) (hM : PrenexBounded M) (e : Nat) :
    (Peano ⊢ (rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)]) ↔ (Heyting ⊢ ∼∼(intuitionisticReading ((rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)]))) := by
  have herase : H ⊢ ((((rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)])ᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) 🡘
      ((∼∼(intuitionisticReading ((rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)])) : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) := by
    simpa only [LogicalConnective.HomClass.map_iff] using OpenTheory.ofTheory (T := H) (heyting_rawCert_instance_doubleNeg_erasure M hM e)
  have hiff := Entailment.iff_of_E herase
  refine ⟨fun hpa => OpenTheory.toTheory (T := H) (hiff.mp (by simpa only [Semiformula.rew_doubleNegation] using OpenTheory.ofTheory (T := H) (PNP.HANegativeTranslation.pa_to_heyting hpa))),
    fun hha => (PNP.NegativeCertificates.pa_negative_provable_iff _).mp (PNP.HAClassicalEmbedding.heyting_to_pa (OpenTheory.toTheory (T := H) (hiff.mpr (OpenTheory.ofTheory (T := H) hha))))⟩

theorem heyting_rawCert_instance_has_pa_clock (M : ArithmeticSemisentence 3) (e : Nat) (h : Heyting ⊢ intuitionisticReading ((rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)])) :
    ∃ c k : Nat, Peano ⊢ M/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑e] := by
  classical
  by_contra hn; choose Mod hMod using fun i : Nat × Nat => exists_countermodel _ fun hp => hn ⟨i.1, i.2, hp⟩
  obtain ⟨d⟩ := h; obtain ⟨c, k, hf⟩ := heyting_sound (fun i : Nat × Nat => (Mod i).Domain) d
  let N : ArithmeticSemisentence 2 := (Rew.subst ![(↑e : ClosedTerm ℒₒᵣ)]).q.q ▹ M
  have htr := (reading_truth (V := (Mod (c, k)).Domain) N (arithmeticEmbeddings (fun i : Nat × Nat => (Mod i).Domain) (c, k) ∘ ![k, c]) Empty.elim).mp
    (by simpa [N, rawCert, Rewriting.subst, reading_rew, intuitionisticReading, leaf, Truth, Empty.eq_elim] using persistence _ _ (intuitionisticReading N) ![k, c] Empty.elim hf (c, k))
  apply hMod (c, k); rw [models_subst3]; dsimp only [Semiformula.Evalb]
  have htr' : ((Rew.subst ![(↑e : ClosedTerm ℒₒᵣ)]).q.q ▹ M).Eval (arithmeticEmbeddings (fun i : Nat × Nat => (Mod i).Domain) (c, k) ∘ ![k, c]) Empty.elim := htr
  rw [Semiformula.eval_rew] at htr'; convert htr' using 2
  exact fin3_eq rfl rfl (by change _ = FirstOrder.Semiterm.val _ Empty.elim (Rew.bShift (Rew.bShift (↑e : ClosedTerm ℒₒᵣ))); simp [Matrix.empty_eq, numeral_eq_natCast])

theorem rawCert_instance_faithful_consequences (M : ArithmeticSemisentence 3) (hM : PrenexBounded M) (e : Nat)
    (hex : Peano ⊢ (rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)]) (hno : ∀ c k : Nat, Peano ⊬ M/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑e]) :
    (Heyting ⊢ ∼∼(intuitionisticReading ((rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)]))) ∧ (Heyting ⊬ intuitionisticReading ((rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)])) ∧
    (Heyting ⊬ (∼∼(intuitionisticReading ((rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)])) 🡒 intuitionisticReading ((rawCert M)/[(↑e : ClosedTerm ℒₒᵣ)]))) :=
  have hnn := (pa_rawCert_instance_iff_heyting_doubleNeg M hM e).mp hex
  have hnot := fun h => (heyting_rawCert_instance_has_pa_clock M e h).elim fun c hc => hc.elim fun k hck => hno c k hck
  ⟨hnn, hnot, PNP.ObjectLogic.not_stable hnn hnot⟩

theorem pa_e_slow_slowPolytime : Peano ⊢ slowPolytime/[(↑e_slow : ClosedTerm ℒₒᵣ)] :=
  (Entailment.iff_of_E (pa_pi3_rawCert_equiv runsWithinPi runsWithin runsWithinPi_eval e_slow).1).mp pa_e_slow_exists_runsWithin
theorem pa_e_slow_slowConstFalsePsi : Peano ⊢ slowConstFalsePsi/[(↑e_slow : ClosedTerm ℒₒᵣ)] :=
  (Entailment.iff_of_E (pa_pi3_rawCert_equiv constFalseCertPi constFalseCert constFalseCertPi_eval e_slow).1).mp pa_e_slow_exists_constFalseCert
theorem no_certified_runsWithinMatrix [Entailment.Consistent Peano] (c k : Nat) : Peano ⊬ runsWithinMatrix/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑e_slow] :=
  fun hm => no_certified_runsWithin c k ((Entailment.iff_of_E ((pa_pi3_rawCert_equiv runsWithinPi runsWithin runsWithinPi_eval e_slow).2 c k)).mpr hm)
theorem no_certified_constFalseMatrix [Entailment.Consistent Peano] (c k : Nat) : Peano ⊬ constFalseMatrix/[(↑k : ClosedTerm ℒₒᵣ), ↑c, ↑e_slow] :=
  fun hm => no_certified_constFalseCert c k ((Entailment.iff_of_E ((pa_pi3_rawCert_equiv constFalseCertPi constFalseCert constFalseCertPi_eval e_slow).2 c k)).mpr hm)
theorem e_slow_heyting_timeBound_consequences [Entailment.Consistent Peano] :
    (Heyting ⊢ ∼∼(intuitionisticReading (slowPolytime/[(↑e_slow : ClosedTerm ℒₒᵣ)]))) ∧ (Heyting ⊬ intuitionisticReading (slowPolytime/[(↑e_slow : ClosedTerm ℒₒᵣ)])) ∧
    (Heyting ⊬ (∼∼(intuitionisticReading (slowPolytime/[(↑e_slow : ClosedTerm ℒₒᵣ)])) 🡒 intuitionisticReading (slowPolytime/[(↑e_slow : ClosedTerm ℒₒᵣ)]))) :=
  rawCert_instance_faithful_consequences runsWithinMatrix runsWithinMatrix_supported e_slow pa_e_slow_slowPolytime no_certified_runsWithinMatrix
theorem e_slow_heyting_constFalse_consequences [Entailment.Consistent Peano] :
    (Heyting ⊢ ∼∼(intuitionisticReading (slowConstFalsePsi/[(↑e_slow : ClosedTerm ℒₒᵣ)]))) ∧ (Heyting ⊬ intuitionisticReading (slowConstFalsePsi/[(↑e_slow : ClosedTerm ℒₒᵣ)])) ∧
    (Heyting ⊬ (∼∼(intuitionisticReading (slowConstFalsePsi/[(↑e_slow : ClosedTerm ℒₒᵣ)])) 🡒 intuitionisticReading (slowConstFalsePsi/[(↑e_slow : ClosedTerm ℒₒᵣ)]))) :=
  rawCert_instance_faithful_consequences constFalseMatrix constFalseMatrix_supported e_slow pa_e_slow_slowConstFalsePsi no_certified_constFalseMatrix

end PNP.SlowProgram
