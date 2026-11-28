import PNP.ArithmeticRectangularSolver

/-! A separate consistency switch indexed by raw program code. Its certificate
quantifies over coefficient and exponent inside PA. It does not reinterpret the
older switch indexed by a packed program/clock triple. -/
namespace PNP.ArithmeticRawProgramSwitch
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.ArithmeticEvaluator PNP.LanguageTransport
open PNP.ArithmeticRawProgramDiagonal PNP.FiniteObstruction

/-- A specified raw program has some polynomial clock for the language. -/
def rawCertificate (A : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  “e. ∃ c k w, !packDef w e c k ∧ !(certificate relation A) w”

/-- The program coordinate is outside the internally existential clock. -/
def rawFamilyCertificate : ArithmeticSemisentence 2 :=
  “p e. ∃ c k, !certificateDef p e c k”

noncomputable def language : ArithmeticSemisentence 1 := boundedSwitched familyDef
noncomputable def matrix : ArithmeticSemisentence 1 := rawCertificate language

def baseline : ArithmeticSemisentence 1 := rawCertificate emptyLanguage

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]

@[simp] theorem rawCertificate_eval (A : ArithmeticSemisentence 1) (e : V) :
    (rawCertificate A).Evalb ![e] ↔ ∃ c k,
      (certificate relation A).Evalb ![pack e c k] := by
  simp [rawCertificate,Semiformula.eval_substs,Matrix.fun_eq_vec_four]

@[simp] theorem rawFamilyCertificate_eval (p e : V) :
    rawFamilyCertificate.Evalb ![p,e] ↔ ∃ c k, Certificate p e c k := by
  simp [rawFamilyCertificate,Semiformula.eval_substs,Matrix.fun_eq_vec_four]

/-- Accepted words are longer than the raw-family cutoff, uniformly in PA. -/
theorem pa_prefix : Peano ⊢ prefixCondition familyDef := by
  apply complete.{0} Peano _
  intro M _ _
  simp [prefixCondition,models_iff,Semiformula.eval_substs,Matrix.fun_eq_vec_two]
  rintro p x ⟨e,_,n,hn,rfl,_⟩
  rw [testWord_length]
  exact hn.1.trans (le_add_self.trans le_self_add)

/-- The existing internal language transport also preserves an existential
clock. No code or coefficient is selected outside the model. -/
theorem pa_baseline_transport : Peano ⊢
    PNP.ConsistencySwitch.baselineTransport matrix baseline := by
  apply complete.{0} Peano _
  intro M _ _
  have ht := Theory.Proof.sound (bounded_baseline_transport relation familyDef pa_prefix)
    (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
  simp only [models_iff] at ht ⊢
  simp [PNP.ConsistencySwitch.baselineTransport,Semiformula.eval_substs] at ht ⊢
  intro h e
  simp only [matrix,baseline,rawCertificate_eval,language]
  exact exists_congr fun c => exists_congr fun k => ht h (pack e c k)

theorem pa_family_transport : Peano ⊢
    PNP.ConsistencySwitch.familyTransport matrix rawFamilyCertificate := by
  apply complete.{0} Peano _
  intro M _ _
  have ht := Theory.Proof.sound (bounded_family_transport relation familyDef pa_prefix)
    (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
  simp only [models_iff] at ht ⊢
  simp [PNP.ConsistencySwitch.familyTransport,Semiformula.eval_substs,Matrix.fun_eq_vec_two] at ht ⊢
  intro p hp e
  simp only [matrix,rawCertificate_eval,language]
  apply exists_congr
  intro c
  apply exists_congr
  intro k
  have he := ht p hp (pack e c k)
  simpa [familyCertificate,Certificate,Semiformula.eval_substs,Rew.q_subst,
    Function.comp_def,Matrix.fun_eq_vec_two,Matrix.fun_eq_vec_three,
    one_add_one_eq_two] using he

/-- Defeat is quantified over all clocks inside the theory. -/
theorem pa_family_defeat : Peano ⊢
    PNP.ConsistencySwitch.familyDefeat rawFamilyCertificate := by
  apply complete.{0} Peano _
  intro M _ _
  simp [PNP.ConsistencySwitch.familyDefeat,models_iff,Semiformula.eval_substs,
    Matrix.fun_eq_vec_two]
  intro p e he c k
  exact defeats_all_clocks p e c k he

/-- The rectangular compiler supplies the family solver with the explicit
clock (1,1), before the clock is existentially hidden. -/
theorem pa_family_solvable : Peano ⊢
    PNP.ConsistencySwitch.familySolvable rawFamilyCertificate := by
  apply complete.{0} Peano _
  intro M _ _
  simp [models_iff,PNP.ConsistencySwitch.familySolvable,
    Semiformula.eval_substs,Matrix.fun_eq_vec_two]
  intro p
  obtain ⟨e,he⟩ := PNP.ArithmeticRectangularSolver.raw_solver_exists (V := M) p
  exact ⟨e,1,1,he⟩

/-- The zero-channel family is empty, so it also supplies the baseline. -/
theorem pa_baseline_solvable : Peano ⊢ ∃¹ baseline := by
  apply complete.{0} Peano _
  intro M _ _
  simp only [models_iff]
  obtain ⟨e,he⟩ := PNP.ArithmeticRectangularSolver.raw_solver_exists (V := M) 0
  refine ⟨e,?_⟩
  change baseline.Evalb ![e]
  rw [baseline,rawCertificate_eval]
  refine ⟨1,1,?_⟩
  have hfalse (x : M) : ¬Family 0 x := by simp [Family]
  simp [certificate,emptyLanguage,Semiformula.eval_substs,
    Matrix.fun_eq_vec_three]
  intro x
  simpa only [PNP.ArithmeticEvaluator.power_one,one_mul] using (he x).2 (hfalse x)

/-- PA proves solver existence for this distinct raw-program language. -/
theorem pa_solver_exists : Peano ⊢ ∃¹ matrix :=
  PNP.ConsistencySwitch.pa_solver_exists matrix baseline rawFamilyCertificate
    pa_baseline_solvable pa_family_solvable pa_baseline_transport pa_family_transport

/-- A fixed raw program's internally existential clock would bound the least
contradiction-proof code by that program numeral. -/
theorem named_program_forces_cutoff (e : Nat) : Peano ⊢
    matrix/[(↑e : ClosedTerm ℒₒᵣ)] 🡒 firstProofAtMost e :=
  PNP.ConsistencySwitch.named_certificate_forces_cutoff matrix rawFamilyCertificate e
    pa_family_defeat pa_family_transport

/-- This is the stronger quantifier order: PA cannot prove that a specified
raw program has any polynomial clock for the new switched language. -/
theorem no_named_program [Entailment.Consistent Peano] (e : Nat) :
    Peano ⊬ matrix/[(↑e : ClosedTerm ℒₒᵣ)] :=
  PNP.ConsistencySwitch.no_named_certificate matrix rawFamilyCertificate
    pa_family_defeat pa_family_transport e

/-- All arithmetic/machine premises are discharged. Consistency is the sole
metatheoretic hypothesis of the nonprovability conclusion. -/
theorem ordinary_switch [Entailment.Consistent Peano] :
    (Peano ⊢ ∃¹ matrix) ∧ ∀ e : Nat, Peano ⊬ matrix/[(↑e : ClosedTerm ℒₒᵣ)] :=
  ⟨pa_solver_exists,no_named_program⟩

/-- The established negative translation gives the corresponding Heyting
obstruction; no unsupported faithful-erasure or hierarchy claim is made. -/
theorem constructive_consequences [Entailment.Consistent Peano] :
    (Peano ⊢ ∃¹ matrix) ∧
    (PNP.StandardRoot.Heyting ⊢ ∼∼(∃¹ matrixᴺ)) ∧
    (PNP.StandardRoot.Heyting ⊬ ∃¹ matrixᴺ) ∧
    (PNP.StandardRoot.Heyting ⊬ (∼∼(∃¹ matrixᴺ) 🡒 ∃¹ matrixᴺ)) :=
  PNP.ConsistencySwitch.switch_constructive_consequences matrix baseline rawFamilyCertificate
    pa_baseline_solvable pa_family_solvable pa_family_defeat
    pa_baseline_transport pa_family_transport

end PNP.ArithmeticRawProgramSwitch
