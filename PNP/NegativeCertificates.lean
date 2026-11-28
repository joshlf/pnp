import PNP.Witnesses
import PNP.NegativeTranslation
import PNP.HANegativeTranslation

/-!
Negative translated matrices connect actual HA existential proofs with actual
PA numeral certificates. All proof predicates refer to the Foundation syntax.
The semantic equivalences use classical completeness; they are existence
results and do not claim a numerical primitive-recursive certificate compiler.
-/

namespace PNP.NegativeCertificates

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.StandardRoot PNP.Witnesses
open FFL.FirstOrder.LJ LJ.Derivation

variable {L : Language} {ξ : Type*} {n : Nat}

/-- In a classical structure, the classical reading of the syntactic negative
translation has exactly the original formula's truth value. -/
theorem negative_truth {V : Type*} [Tarski.Structure L V]
    (A : Semiformula L ξ n) (bv : Fin n → V) (fv : ξ → V) :
    Truth bv fv Aᴺ ↔ A.Eval bv fv := by
  classical
  induction A using Semiformula.rec' with
  | hrel => simp [Truth, classicalReading, Semiformulaᵢ.neg_def]
  | hnrel => simp [Truth, classicalReading, Semiformulaᵢ.neg_def]
  | hverum => simp [Truth, classicalReading, Semiformulaᵢ.neg_def]
  | hfalsum => rfl
  | hand A B ihA ihB => simpa using and_congr (ihA bv) (ihB bv)
  | hor A B ihA ihB =>
      simpa [Semiformulaᵢ.neg_def, imp_iff_not_or] using or_congr (ihA bv) (ihB bv)
  | hall A ih =>
      simp only [Semiformula.doubleNegation_all, truth_all, Semiformula.eval_all]
      exact forall_congr' (fun x => ih (x :> bv))
  | hexs A ih =>
      simpa [Semiformulaᵢ.neg_def] using exists_congr (fun x => ih (x :> bv))

/-- PA proves the equivalence between a sentence and the classical reading
of its actual negative translation. -/
theorem pa_negative_equiv (A : ArithmeticSentence) :
    Peano ⊢ classicalReading Aᴺ 🡘 A := by
  apply complete.{0} Peano _
  intro V _ _
  simpa [models_iff, Truth] using negative_truth (V := V) A ![] Empty.elim

theorem pa_negative_provable_iff (A : ArithmeticSentence) :
    (Peano ⊢ classicalReading Aᴺ) ↔ (Peano ⊢ A) :=
  Entailment.iff_of_E (pa_negative_equiv A)

/-- Numeral substitution commutes with the syntactic negative translation,
so the PA numeral certificate is for the unmodified classical matrix. -/
theorem negative_instance_provable_iff (A : ArithmeticSemisentence 1) (m : Nat) :
    (Peano ⊢ classicalReading (numeralInstance Aᴺ m)) ↔
      (Peano ⊢ A/[(↑m : ClosedTerm ℒₒᵣ)]) := by
  simpa only [numeralInstance, Semiformula.subst_doubleNegation]
    using pa_negative_provable_iff (A/[(↑m : ClosedTerm ℒₒᵣ)])

/-- A verified HA proof of the translated existential has a standard numeral
with a verified PA certificate for the original arithmetic matrix. -/
theorem negative_existential_has_pa_certificate (A : ArithmeticSemisentence 1)
    (h : Heyting ⊢ ∃¹ Aᴺ) : ∃ m : Nat, Peano ⊢ A/[(↑m : ClosedTerm ℒₒᵣ)] := by
  obtain ⟨m, hm⟩ := heyting_standard_witness Aᴺ h
  exact ⟨m, (negative_instance_provable_iff A m).mp hm⟩

/-- Existential introduction retains the finite list of used axioms. -/
def existsIntro [L.DecidableEq] {T : Theoryᵢ L} (A : Semisentenceᵢ L 1)
    (t : ClosedTerm L) (d : T.Proof (A/[t])) : T.Proof (∃¹ A) := by
  refine ⟨d.axioms, d.axioms_mem, ?_⟩
  exact (positiveExists (φ := (Rewriting.emb A : Semipropositionᵢ L 1))
    (t := (t : SyntacticTerm L))
    (d.derivation.cast (heq := by simp [Rewriting.emb_subst_eq_subst_coe₁]))).cast
      (heq := by simp)

/-- A PA proof of a numeral instance yields an actual HA proof of the
negative translated existential. -/
noncomputable def certificateToExistential (A : ArithmeticSemisentence 1) (m : Nat)
    (d : Peano.Proof (A/[(↑m : ClosedTerm ℒₒᵣ)])) : Heyting.Proof (∃¹ Aᴺ) := by
  apply existsIntro Aᴺ (↑m : ClosedTerm ℒₒᵣ)
  simpa only [Semiformula.subst_doubleNegation] using
    PNP.HANegativeTranslation.paToHeyting d

/-- Exact certificate characterization for arbitrary arithmetic matrices.
There is no assumed PA-to-HA axiom bridge or witness property. -/
theorem negative_existential_iff_pa_certificate (A : ArithmeticSemisentence 1) :
    (Heyting ⊢ ∃¹ Aᴺ) ↔ ∃ m : Nat, Peano ⊢ A/[(↑m : ClosedTerm ℒₒᵣ)] := by
  constructor
  · exact negative_existential_has_pa_certificate A
  · rintro ⟨m, ⟨d⟩⟩
    exact ⟨certificateToExistential A m d⟩

/-- Translate an existential PA proof, making the remaining double negation
explicit inside the actual HA proof calculus. -/
noncomputable def paExistentialToHeyting {A : ArithmeticSemisentence 1}
    (d : Peano.Proof (∃¹ A)) : Heyting.Proof (∼∼(∃¹ Aᴺ)) := by
  have e : InterDerivation ℒₒᵣ
      (((∃¹ A)ᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ)
      ((∼∼(∃¹ Aᴺ) : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) := by
    simpa [Semiformula.emb_doubleNegation] using
      PNP.NegativeTranslation.negForallNegIffDoubleNegExists
        ((Rewriting.emb A : ArithmeticSemiproposition 1)ᴺ)
  exact PNP.NegativeTranslation.transport e (PNP.HANegativeTranslation.paToHeyting d)

/-- A second classical semantic equivalence discharges the return direction
without assuming a conservativity theorem. -/
theorem pa_double_negative_existential_equiv (A : ArithmeticSemisentence 1) :
    Peano ⊢ classicalReading (∼∼(∃¹ Aᴺ)) 🡘 (∃¹ A) := by
  apply complete.{0} Peano _
  intro V _ _
  have ht := exists_congr (fun x : V => negative_truth (V := V) A ![x] Empty.elim)
  simpa [models_iff, Truth, classicalReading, Semiformulaᵢ.neg_def] using ht

/-- Exact negative translation of PA existential derivability into HA. -/
theorem pa_existential_iff_heyting_double_negation (A : ArithmeticSemisentence 1) :
    (Peano ⊢ ∃¹ A) ↔ (Heyting ⊢ ∼∼(∃¹ Aᴺ)) := by
  constructor
  · exact Nonempty.map paExistentialToHeyting
  · intro h
    exact (Entailment.iff_of_E (pa_double_negative_existential_equiv A)).mp
      (PNP.HAClassicalEmbedding.heyting_to_pa h)

/-- When PA proves the original existential, stability of its negative
translated HA existential is exactly existence of a standard PA certificate. -/
theorem negative_existential_stability_iff_certificate (A : ArithmeticSemisentence 1)
    (h : Peano ⊢ ∃¹ A) :
    (Heyting ⊢ (∼∼(∃¹ Aᴺ) 🡒 ∃¹ Aᴺ)) ↔
      ∃ m : Nat, Peano ⊢ A/[(↑m : ClosedTerm ℒₒᵣ)] :=
  (PNP.ObjectLogic.stability_iff_provable
    ((pa_existential_iff_heyting_double_negation A).mp h)).trans
      (negative_existential_iff_pa_certificate A)

/-- A false standard Π₁ numeral instance has an actual PA refutation, by
Σ₁ completeness applied to its negation. -/
theorem false_pi_one_instance_refutable (A : ArithmeticSemisentence 1)
    (hA : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 A)
    (hfalse : ¬ (∃¹ A).Eval (M := Nat) ![] Empty.elim) (m : Nat) :
    Peano ⊢ ∼(A/[(↑m : ClosedTerm ℒₒᵣ)]) := by
  apply sigma_one_completeness (by simp [hA])
  have hm : ¬ A.Eval (M := Nat) ![m] Empty.elim :=
    fun hm => hfalse ⟨m, hm⟩
  simpa [models_iff, Semiformula.eval_rew, Function.comp_def,
    Matrix.empty_eq, Matrix.constant_eq_singleton, numeral_eq_natCast] using hm

/-- The negative-premise witness theorem turns stability into a particular
conditional certificate. A false Π₁ instance then refutes the whole existential. -/
theorem stability_refutes_false_pi_one_existential (A : ArithmeticSemisentence 1)
    (hA : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 A)
    (hfalse : ¬ (∃¹ A).Eval (M := Nat) ![] Empty.elim)
    (h : Heyting ⊢ (∼∼(∃¹ Aᴺ) 🡒 ∃¹ Aᴺ)) : Peano ⊢ ∼(∃¹ A) := by
  obtain ⟨m, hm⟩ := heyting_negative_premise_witness (∃¹ Aᴺ) Aᴺ h
  have hn := false_pi_one_instance_refutable A hA hfalse m
  apply complete.{0} Peano _
  intro V _ _
  have hi := consequence_iff.mp (Theory.Proof.sound hm) V inferInstance
  have hr := consequence_iff.mp (Theory.Proof.sound hn) V inferInstance
  have hi' : Truth (V := V) ![] Empty.elim (∃¹ Aᴺ) →
      Truth (V := V) ![] Empty.elim (numeralInstance Aᴺ m) := by
    simpa [models_iff, Truth] using hi
  have hr' : ¬ (A/[(↑m : ClosedTerm ℒₒᵣ)]).Eval (M := V) ![] Empty.elim := by
    simpa [models_iff] using hr
  suffices hnot : ¬ (∃¹ A).Eval (M := V) ![] Empty.elim by
    simpa [models_iff] using hnot
  rintro ⟨x, hx⟩
  apply hr'
  apply (negative_truth (V := V) (A/[(↑m : ClosedTerm ℒₒᵣ)]) ![] Empty.elim).mp
  have hw := hi' ⟨x, (negative_truth A ![x] Empty.elim).mpr hx⟩
  simpa only [numeralInstance, Semiformula.subst_doubleNegation] using hw

/-- A PA refutation translates to an actual HA refutation of the existential
with the negative translated matrix. Triple negation is removed by an LJ proof. -/
noncomputable def paRefutationToHeyting {A : ArithmeticSemisentence 1}
    (d : Peano.Proof (∼(∃¹ A))) : Heyting.Proof (∼(∃¹ Aᴺ)) := by
  have ee : InterDerivation ℒₒᵣ
      (((∃¹ A)ᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ)
      ((∼∼(∃¹ Aᴺ) : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) := by
    simpa [Semiformula.emb_doubleNegation] using
      PNP.NegativeTranslation.negForallNegIffDoubleNegExists
        ((Rewriting.emb A : ArithmeticSemiproposition 1)ᴺ)
  have en : InterDerivation ℒₒᵣ
      (((∼(∃¹ A))ᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ)
      ((∼(∃¹ A)ᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) := by
    simpa [Semiformula.emb_doubleNegation] using
      (negDoubleNegation ((∃¹ Rewriting.emb A) : ArithmeticProposition)).symm
  have et : InterDerivation ℒₒᵣ
      ((∼∼∼(∃¹ Aᴺ) : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ)
      ((∼(∃¹ Aᴺ) : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) := by
    simpa using (InterDerivation.dne
      (φ := ∼(∃¹ (Rewriting.emb Aᴺ : Semipropositionᵢ ℒₒᵣ 1))) (by simp))
  exact PNP.NegativeTranslation.transport (en.trans (ee.neg.trans et))
    (PNP.HANegativeTranslation.paToHeyting d)

/-- R02 for the actual arithmetic hierarchy: if the Π₁-matrix existential is
false in the standard model, its translated HA existential is stable exactly
when PA proves the original existential's negation. -/
theorem false_pi_one_stability_iff_pa_refutation (A : ArithmeticSemisentence 1)
    (hA : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 A)
    (hfalse : ¬ (∃¹ A).Eval (M := Nat) ![] Empty.elim) :
    (Heyting ⊢ (∼∼(∃¹ Aᴺ) 🡒 ∃¹ Aᴺ)) ↔ (Peano ⊢ ∼(∃¹ A)) := by
  constructor
  · exact stability_refutes_false_pi_one_existential A hA hfalse
  · rintro ⟨d⟩
    exact ⟨PNP.ObjectLogic.stabilityOfRefutation (paRefutationToHeyting d)⟩

/-- The conditional certificate returned by the standard-root witness theorem
has precisely the original classical existential and matrix as its PA reading. -/
theorem conditional_certificate_provable_iff (A : ArithmeticSemisentence 1) (m : Nat) :
    (Peano ⊢ (classicalReading (∃¹ Aᴺ) 🡒
      classicalReading (numeralInstance Aᴺ m))) ↔
    (Peano ⊢ ((∃¹ A) 🡒 A/[(↑m : ClosedTerm ℒₒᵣ)])) := by
  have he : Peano ⊢
      (classicalReading (∃¹ Aᴺ) 🡒 classicalReading (numeralInstance Aᴺ m)) 🡘
      ((∃¹ A) 🡒 A/[(↑m : ClosedTerm ℒₒᵣ)]) := by
    apply complete.{0} Peano _
    intro V _ _
    have ha := exists_congr (fun x : V => negative_truth (V := V) A ![x] Empty.elim)
    have hb := negative_truth (V := V) (A/[(↑m : ClosedTerm ℒₒᵣ)]) ![] Empty.elim
    simpa [models_iff, Truth, classicalReading, numeralInstance,
      Semiformula.subst_doubleNegation] using imp_congr ha hb
  exact Entailment.iff_of_E he

/-- An actual conditional instance proof yields an existential conditional proof
by the LJ implication and existential rules. -/
def existsConsequent [L.DecidableEq] {T : Theoryᵢ L} {P : Sentenceᵢ L}
    (A : Semisentenceᵢ L 1) (t : ClosedTerm L)
    (d : T.Proof (P 🡒 A/[t])) : T.Proof (P 🡒 ∃¹ A) := by
  refine ⟨d.axioms, d.axioms_mem, ?_⟩
  have lift : ⦃((P 🡒 A/[t] : Sentenceᵢ L) : Propositionᵢ L)⦄ ⊢ᴸᴶ¹
      ((P 🡒 ∃¹ A : Sentenceᵢ L) : Propositionᵢ L) := by
    have dd : ⦃(P : Propositionᵢ L) 🡒 (Rewriting.emb A : Semipropositionᵢ L 1)/[(t : SyntacticTerm L)]⦄ ⊢ᴸᴶ¹
        (P : Propositionᵢ L) 🡒 (∃¹ (Rewriting.emb A : Semipropositionᵢ L 1)) := by
      apply positiveImply
      have di := (eta ((P : Propositionᵢ L) 🡒
        (Rewriting.emb A : Semipropositionᵢ L 1)/[(t : SyntacticTerm L)])).weakening
          (φ := (P : Propositionᵢ L))
      have hp : ⦃(P : Propositionᵢ L) 🡒
          (Rewriting.emb A : Semipropositionᵢ L 1)/[(t : SyntacticTerm L)]⦄ + ⦃(P : Propositionᵢ L)⦄ ⊢ᴸᴶ¹
          (P : Propositionᵢ L) :=
        assumption ((Multiset.Traversal.atom _).succ _) (by simp)
      exact positiveExists (φ := (Rewriting.emb A : Semipropositionᵢ L 1))
        (t := (t : SyntacticTerm L)) (modusPonens di hp)
    exact dd.cast (by simp [Rewriting.emb_subst_eq_subst_coe₁])
      (by simp)
  exact cutOne d.derivation lift

/-- Translate one PA conditional numeral certificate into an actual HA
stability proof, using the syntactic implication and quantifier equivalences. -/
noncomputable def conditionalCertificateToStability (A : ArithmeticSemisentence 1)
    (m : Nat) (d : Peano.Proof ((∃¹ A) 🡒 A/[(↑m : ClosedTerm ℒₒᵣ)])) :
    Heyting.Proof (∼∼(∃¹ Aᴺ) 🡒 ∃¹ Aᴺ) := by
  have ei : InterDerivation ℒₒᵣ
      ((((∃¹ A) 🡒 A/[(↑m : ClosedTerm ℒₒᵣ)])ᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ)
      (((∃¹ A)ᴺ 🡒 (A/[(↑m : ClosedTerm ℒₒᵣ)])ᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) := by
    simpa [Semiformula.emb_doubleNegation, Rewriting.emb_subst_eq_subst_coe₁] using
      PNP.ArithmeticTranslation.implicationTranslation
        (Rewriting.emb (∃¹ A)) (Rewriting.emb (A/[(↑m : ClosedTerm ℒₒᵣ)]))
  have ee : InterDerivation ℒₒᵣ
      (((∃¹ A)ᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ)
      ((∼∼(∃¹ Aᴺ) : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) := by
    simpa [Semiformula.emb_doubleNegation] using
      PNP.NegativeTranslation.negForallNegIffDoubleNegExists
        ((Rewriting.emb A : ArithmeticSemiproposition 1)ᴺ)
  have di : Heyting.Proof ((∃¹ A)ᴺ 🡒 (A/[(↑m : ClosedTerm ℒₒᵣ)])ᴺ) :=
    PNP.NegativeTranslation.transport ei (PNP.HANegativeTranslation.paToHeyting d)
  have de : Heyting.Proof (∼∼(∃¹ Aᴺ) 🡒 (A/[(↑m : ClosedTerm ℒₒᵣ)])ᴺ) :=
    PNP.NegativeTranslation.transport
      (PNP.ArithmeticTranslation.implyCongr ee (InterDerivation.refl _)) di
  apply existsConsequent Aᴺ (↑m : ClosedTerm ℒₒᵣ)
  simpa only [Semiformula.subst_doubleNegation] using de

/-- R01 for every actual arithmetic matrix: stability of the translated
existential is equivalent to one standard conditional PA numeral certificate. -/
theorem stability_iff_conditional_pa_certificate (A : ArithmeticSemisentence 1) :
    (Heyting ⊢ (∼∼(∃¹ Aᴺ) 🡒 ∃¹ Aᴺ)) ↔
      ∃ m : Nat, Peano ⊢ ((∃¹ A) 🡒 A/[(↑m : ClosedTerm ℒₒᵣ)]) := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := heyting_negative_premise_witness (∃¹ Aᴺ) Aᴺ h
    exact ⟨m, (conditional_certificate_provable_iff A m).mp hm⟩
  · rintro ⟨m, ⟨d⟩⟩
    exact ⟨conditionalCertificateToStability A m d⟩

end PNP.NegativeCertificates
