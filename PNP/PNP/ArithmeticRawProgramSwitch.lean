import PNP.ArithmeticRectangularSolver

/-!
# Raw-Program Consistency Switch (`PNP.ArithmeticRawProgramSwitch`)

This module constructs a consistency-switched language (`language`) whose
certificate `matrix(e)` quantifies over *raw program code* `e` on the outside
and keeps the polynomial clock parameters `(c, k)` existentially quantified
inside PA:

- `rawCertificate A` expresses: "program `e` has *some* polynomial clock `(c, k)`
  under which `pack e c k` decides `A`."
- `pa_solver_exists` proves `Peano ⊢ ∃¹ matrix` (discharging both the baseline
  empty-language case and the switched rectangular-family case via
  `ArithmeticRectangularSolver.raw_solver_exists` with explicit linear clock
  `(1, 1)`).
- `no_named_program` proves that under PA consistency, for *every* standard
  numeral `e : Nat`, `Peano ⊬ matrix/[↑e]`—so PA cannot certify any fixed
  standard program as deciding `language` under *any* polynomial clock.
- `constructive_consequences` instantiates the negative-translation Heyting
  obstructions for `matrixᴺ`.

**Scope boundary:** This switch is a distinct language from the earlier switch
indexed by packed `(e, c, k)` triples (`ArithmeticSquareConsequences`). Its
`constructive_consequences` theorem applies to the negative translation
`matrixᴺ` and makes no unsupported faithful-erasure or complexity-hierarchy
claim.
-/
namespace PNP.ArithmeticRawProgramSwitch
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.ArithmeticEvaluator PNP.LanguageTransport
open PNP.ArithmeticRawProgramDiagonal PNP.FiniteObstruction

/-- Certificate formula on raw program code `e`: there exist internal clock
parameters `c, k` such that `pack e c k` certifies `A` under `relation`. -/
def rawCertificate (A : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  “e. ∃ c k w, !packDef w e c k ∧ !(certificate relation A) w”

/-- Two-variable family certificate on `(p, e)`: program `e` admits some
internal polynomial clock `(c, k)` deciding `familyDef p`. -/
def rawFamilyCertificate : ArithmeticSemisentence 2 :=
  “p e. ∃ c k, !certificateDef p e c k”

/-- The length-bounded consistency-switched language built from the raw-program
diagonal family `familyDef`. -/
noncomputable def language : ArithmeticSemisentence 1 := boundedSwitched familyDef

/-- The main single-variable certificate matrix: raw program `e` solves
`language` under some internal polynomial clock. -/
noncomputable def matrix : ArithmeticSemisentence 1 := rawCertificate language

/-- Baseline certificate: raw program `e` solves the empty language under some
internal polynomial clock. -/
def baseline : ArithmeticSemisentence 1 := rawCertificate emptyLanguage

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano]

/-- Semantic evaluation of `rawCertificate A` in any model of PA. -/
@[simp] theorem rawCertificate_eval (A : ArithmeticSemisentence 1) (e : V) :
    (rawCertificate A).Evalb ![e] ↔ ∃ c k,
      (certificate relation A).Evalb ![pack e c k] := by
  simp [rawCertificate,Semiformula.eval_substs,Matrix.fun_eq_vec_four]

/-- Semantic evaluation of `rawFamilyCertificate` in any model of PA. -/
@[simp] theorem rawFamilyCertificate_eval (p e : V) :
    rawFamilyCertificate.Evalb ![p,e] ↔ ∃ c k, Certificate p e c k := by
  simp [rawFamilyCertificate,Semiformula.eval_substs,Matrix.fun_eq_vec_four]

/-- PA proves `prefixCondition familyDef`: every word accepted by `familyDef p`
has length at least `p` (since `n ≥ p` implies `lh (testWord e n) = e + n + 1 ≥ p`). -/
theorem pa_prefix : Peano ⊢ prefixCondition familyDef := by
  apply complete.{0} Peano _
  intro M _ _
  simp [prefixCondition,models_iff,Semiformula.eval_substs,Matrix.fun_eq_vec_two]
  rintro p x ⟨e,_,n,hn,rfl,_⟩
  rw [testWord_length]
  exact hn.1.trans (le_add_self.trans le_self_add)

/-- PA baseline transport: assuming PA consistency (no contradiction proof),
`matrix(e)` and `baseline(e)` are equivalent by transporting the existential
clock inside the model. -/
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

/-- PA family transport: if `p` is the least PA contradiction-proof code, then
`matrix(e)` is equivalent to `rawFamilyCertificate(p, e)`. -/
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

/-- PA family defeat: for every `e < p`, no polynomial clock certifies raw
program `e` on `familyDef p`. -/
theorem pa_family_defeat : Peano ⊢
    PNP.ConsistencySwitch.familyDefeat rawFamilyCertificate := by
  apply complete.{0} Peano _
  intro M _ _
  simp [PNP.ConsistencySwitch.familyDefeat,models_iff,Semiformula.eval_substs,
    Matrix.fun_eq_vec_two]
  intro p e he c k
  exact defeats_all_clocks p e c k he

/-- PA family solvability: for every cutoff `p`, the rectangular compiler
(`ArithmeticRectangularSolver.raw_solver_exists`) produces a raw program `e`
solving `familyDef p` under the explicit linear clock `(1, 1)`. -/
theorem pa_family_solvable : Peano ⊢
    PNP.ConsistencySwitch.familySolvable rawFamilyCertificate := by
  apply complete.{0} Peano _
  intro M _ _
  simp [models_iff,PNP.ConsistencySwitch.familySolvable,
    Semiformula.eval_substs,Matrix.fun_eq_vec_two]
  intro p
  obtain ⟨e,he⟩ := PNP.ArithmeticRectangularSolver.raw_solver_exists (V := M) p
  exact ⟨e,1,1,he⟩

/-- PA baseline solvability: specializing `raw_solver_exists` to `p = 0`
(where `Family 0` is empty) exhibits a solver for `emptyLanguage` with linear
clock `(1, 1)`. -/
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

/-- PA proves classical existence of a raw program solving `language` under
some polynomial clock. -/
theorem pa_solver_exists : Peano ⊢ ∃¹ matrix :=
  PNP.ConsistencySwitch.pa_solver_exists matrix baseline rawFamilyCertificate
    pa_baseline_solvable pa_family_solvable pa_baseline_transport pa_family_transport

/-- Any PA proof that a fixed standard raw program `e` has *some* polynomial
clock for `language` implies in PA that the least contradiction-proof code is
at most `e`. -/
theorem named_program_forces_cutoff (e : Nat) : Peano ⊢
    matrix/[(↑e : ClosedTerm ℒₒᵣ)] 🡒 firstProofAtMost e :=
  PNP.ConsistencySwitch.named_certificate_forces_cutoff matrix rawFamilyCertificate e
    pa_family_defeat pa_family_transport

/-- Assuming PA is consistent, PA cannot prove for any fixed standard raw
program `e : Nat` that `e` has *any* polynomial clock deciding `language`. -/
theorem no_named_program [Entailment.Consistent Peano] (e : Nat) :
    Peano ⊬ matrix/[(↑e : ClosedTerm ℒₒᵣ)] :=
  PNP.ConsistencySwitch.no_named_certificate matrix rawFamilyCertificate
    pa_family_defeat pa_family_transport e

/-- Main classical separation for the raw-program switch: with all machine and
compiler premises discharged, PA consistency alone yields both
`Peano ⊢ ∃¹ matrix` and `∀ e : Nat, Peano ⊬ matrix/[↑e]`. -/
theorem ordinary_switch [Entailment.Consistent Peano] :
    (Peano ⊢ ∃¹ matrix) ∧ ∀ e : Nat, Peano ⊬ matrix/[(↑e : ClosedTerm ℒₒᵣ)] :=
  ⟨pa_solver_exists,no_named_program⟩

/-- Constructive (Heyting) consequences via the negative translation `matrixᴺ`
under PA consistency. No faithful-erasure or complexity-hierarchy claim is made
here. -/
theorem constructive_consequences [Entailment.Consistent Peano] :
    (Peano ⊢ ∃¹ matrix) ∧
    (PNP.StandardRoot.Heyting ⊢ ∼∼(∃¹ matrixᴺ)) ∧
    (PNP.StandardRoot.Heyting ⊬ ∃¹ matrixᴺ) ∧
    (PNP.StandardRoot.Heyting ⊬ (∼∼(∃¹ matrixᴺ) 🡒 ∃¹ matrixᴺ)) :=
  PNP.ConsistencySwitch.switch_constructive_consequences matrix baseline rawFamilyCertificate
    pa_baseline_solvable pa_family_solvable pa_family_defeat
    pa_baseline_transport pa_family_transport

end PNP.ArithmeticRawProgramSwitch
