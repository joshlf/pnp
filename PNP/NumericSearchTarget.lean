import PNP.NumericFormulaTemplates

/-! The existing mode-specific proof-search matrix, as a computable function
of raw certificate codes. Arithmetic quotation is justified by Foundation's
quotation theorems; it is not identified with an unrelated code by convention. -/
namespace PNP.NumericSearchTarget
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Encodable
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open NumericAnnotatedChecker AnnotatedHeytingChecker

private theorem subst_one_cast {m : Nat} (h : 1≤m) (A : ArithmeticSemisentence 1) :
    A/[#⟨0,by omega⟩] = Rew.castLE h ▹ A := by
  have hr : (Rew.subst ![#⟨0,by omega⟩] : Rew ℒₒᵣ Empty 1 Empty m)=Rew.castLE h := by
    ext i
    · have hi : i=0 := Fin.fin_one_eq_zero i
      subst i
      simp
      exact Fin.ext rfl
    · exact i.elim
  exact congrArg (fun r : Rew ℒₒᵣ Empty 1 Empty m => r ▹ A) hr

private theorem conditional_eq (A : ArithmeticSemisentence 1) :
    EffectiveWitnessSearch.conditionalMatrix A =
      (Rew.castLE (show 0≤1 by decide) ▹ (∃¹ A)) 🡒 A := by
  unfold EffectiveWitnessSearch.conditionalMatrix
  have h2 : (A/[#0] : ArithmeticSemisentence 2) = Rew.castLE (show 1≤2 by decide) ▹ A :=
    subst_one_cast (by decide) A
  have h1 : (A/[#0] : ArithmeticSemisentence 1) = Rew.castLE (show 1≤1 by decide) ▹ A :=
    subst_one_cast (by decide) A
  rw [h2,h1]
  simp only [Rewriting.app_exs, Rew.q_castLE, Rew.castLe_eq_id, ReflectiveRewriting.id_app]


private theorem quote_castLE {n m : Nat} (A : ArithmeticSemisentence n) (h : n≤m) :
    (⌜(Rew.castLE h ▹ A : ArithmeticSemisentence m)⌝ : Nat)=⌜A⌝ := by
  have he : (Rew.emb : Rew ℒₒᵣ Empty m Nat m).comp (Rew.castLE h) =
      (Rew.castLE h).comp (Rew.emb : Rew ℒₒᵣ Empty n Nat n) := by
    ext i
    · rfl
    · exact i.elim
  simp only [Sentence.quote_def, Rewriting.emb, ← TransitiveRewriting.comp_app, he]
  rw [TransitiveRewriting.comp_app]
  exact Semiformula.quote_castLE _ h

/-- This is Foundation's represented implication constructor, applied to the
existing existential and matrix codes. It has a verified Σ₁ computation. -/
noncomputable def conditionalCode (a : Nat) : Nat := Bootstrapping.imp ℒₒᵣ (qqExs a) a

theorem conditionalCode_computable : Computable conditionalCode := by
  unfold conditionalCode
  exact computable_iff_sigma1.mpr (by definability)

theorem conditionalCode_correct (A : ArithmeticSemisentence 1) :
    conditionalCode (encode A)=(⌜EffectiveWitnessSearch.conditionalMatrix A⌝ : Nat) := by
  rw [conditional_eq]
  have hi (B C : ArithmeticSemisentence 1) : (⌜B 🡒 C⌝ : Nat)=Bootstrapping.imp ℒₒᵣ ⌜B⌝ ⌜C⌝ := by
    simp [Sentence.quote_eq]
  rw [hi,quote_castLE,Sentence.quote_ex,Sentence.quote_eq_encode_nat]
  rfl

/-- Failed whole-certificate parses retain a zero projection. Successful
parses choose exactly the search matrix prescribed by the original mode. -/
noncomputable def target (q : Nat) : Nat :=
  bif NumericCheckerComputability.certificateOk q then
    bif decide (NumericAnnotatedChecker.mode q=0) then NumericAnnotatedChecker.matrixCode q
    else conditionalCode (NumericAnnotatedChecker.matrixCode q)
  else 0

theorem target_computable : Computable target := by
  have hc := NumericCheckerComputability.primrec_certificateOk.to_comp
  have hm := ((Primrec.eq.comp NumericCheckerComputability.primrec_mode (Primrec.const 0)).decide).to_comp
  have ha := NumericCheckerComputability.primrec_matrixCode.to_comp
  unfold target
  exact Computable.cond hc (Computable.cond hm ha (conditionalCode_computable.comp ha))
    (Computable.const 0)

theorem target_eq (q : Nat) : target q=
    match decodeCertificate q with
    | none => 0
    | some c => (⌜searchMatrix c⌝ : Nat) := by
  unfold target
  rw [NumericCheckerComputability.certificateOk_eq]
  cases h : decodeCertificate q with
  | none => simp
  | some c =>
    simp only [Option.isSome_some]
    simp only [NumericAnnotatedChecker.mode, NumericAnnotatedChecker.matrixCode, h]
    cases hm : c.mode <;>
      simp [modeCode,searchMatrix,hm,conditionalCode_correct,Sentence.quote_eq_encode_nat]

theorem target_of_parsed {q : Nat} {c : Certificate} (h : decodeCertificate q=some c) :
    target q=(⌜searchMatrix c⌝ : Nat) := by rw [target_eq,h]

end PNP.NumericSearchTarget
