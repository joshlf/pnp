import PNP.Witnesses
import PNP.NegativeTranslation
import PNP.HANegativeTranslation

/-!
# Negative-Translated Existentials and PA Numeral Certificates

Connects Heyting Arithmetic (`Heyting`) derivability and double-negation
stability of negative-translated existentials `∃¹ Aᴺ` with standard numeral
certificates in Peano Arithmetic (`Peano`):
- `Heyting ⊢ ∃¹ Aᴺ` iff there exists a standard numeral `m` with
  `Peano ⊢ A/[↑m]` (`negative_existential_iff_pa_certificate`).
- `Heyting ⊢ ∼∼(∃¹ Aᴺ) 🡒 ∃¹ Aᴺ` iff there exists a standard numeral `m` with
  the conditional certificate `Peano ⊢ (∃¹ A) 🡒 A/[↑m]`
  (`stability_iff_conditional_pa_certificate`).
- For a false standard `Π₁`-matrix existential, stability of `∃¹ Aᴺ` in
  `Heyting` is equivalent to `Peano ⊢ ∼(∃¹ A)`
  (`false_pi_one_stability_iff_pa_refutation`).

## Scope and modeling boundaries
- All proof predicates refer directly to Foundation's first-order arithmetic
  syntax (`Heyting` and `Peano`).
- Semantic equivalences use classical completeness for `Peano` and establish
  existence of derivations without claiming a primitive-recursive numerical
  proof compiler.
-/

namespace PNP.NegativeCertificates

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.StandardRoot PNP.Witnesses
open FFL.FirstOrder.LJ LJ.Derivation

variable {L : Language} {ξ : Type*} {n : Nat}

/-- In any classical `L`-structure `V`, the classical reading of the syntactic
negative translation `Aᴺ` has the same truth value as `A`. -/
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

/-- `Peano` proves the biconditional between any arithmetic sentence `A` and
the classical reading of its syntactic negative translation `Aᴺ`. -/
theorem pa_negative_equiv (A : ArithmeticSentence) :
    Peano ⊢ classicalReading Aᴺ 🡘 A := by
  apply complete.{0} Peano _
  intro V _ _
  simpa [models_iff, Truth] using negative_truth (V := V) A ![] Empty.elim

/-- `Peano` proves `classicalReading Aᴺ` if and only if `Peano` proves `A`. -/
theorem pa_negative_provable_iff (A : ArithmeticSentence) :
    (Peano ⊢ classicalReading Aᴺ) ↔ (Peano ⊢ A) :=
  Entailment.iff_of_E (pa_negative_equiv A)

/-- Numeral substitution commutes with the syntactic negative translation, so a
PA proof of `classicalReading (numeralInstance Aᴺ m)` is equivalent to a PA
numeral certificate `Peano ⊢ A/[↑m]`. -/
theorem negative_instance_provable_iff (A : ArithmeticSemisentence 1) (m : Nat) :
    (Peano ⊢ classicalReading (numeralInstance Aᴺ m)) ↔
      (Peano ⊢ A/[(↑m : ClosedTerm ℒₒᵣ)]) := by
  simpa only [numeralInstance, Semiformula.subst_doubleNegation]
    using pa_negative_provable_iff (A/[(↑m : ClosedTerm ℒₒᵣ)])

/-- Every verified `Heyting` proof of `∃¹ Aᴺ` yields a standard numeral `m`
with a verified `Peano` certificate `Peano ⊢ A/[↑m]`. -/
theorem negative_existential_has_pa_certificate (A : ArithmeticSemisentence 1)
    (h : Heyting ⊢ ∃¹ Aᴺ) : ∃ m : Nat, Peano ⊢ A/[(↑m : ClosedTerm ℒₒᵣ)] := by
  obtain ⟨m, hm⟩ := heyting_standard_witness Aᴺ h
  exact ⟨m, (negative_instance_provable_iff A m).mp hm⟩

/-- Existential introduction on closed-sentence `T.Proof`, retaining the exact
finite multiset of axioms used in `d`. -/
def existsIntro [L.DecidableEq] {T : Theoryᵢ L} (A : Semisentenceᵢ L 1)
    (t : ClosedTerm L) (d : T.Proof (A/[t])) : T.Proof (∃¹ A) := by
  refine ⟨d.axioms, d.axioms_mem, ?_⟩
  exact (positiveExists (φ := (Rewriting.emb A : Semipropositionᵢ L 1))
    (t := (t : SyntacticTerm L))
    (d.derivation.cast (heq := by simp [Rewriting.emb_subst_eq_subst_coe₁]))).cast
      (heq := by simp)

/-- Converts a `Peano` proof of a numeral instance `A/[↑m]` into an explicit
`Heyting` proof of the negative-translated existential `∃¹ Aᴺ`. -/
noncomputable def certificateToExistential (A : ArithmeticSemisentence 1) (m : Nat)
    (d : Peano.Proof (A/[(↑m : ClosedTerm ℒₒᵣ)])) : Heyting.Proof (∃¹ Aᴺ) := by
  apply existsIntro Aᴺ (↑m : ClosedTerm ℒₒᵣ)
  simpa only [Semiformula.subst_doubleNegation] using
    PNP.HANegativeTranslation.paToHeyting d

/-- Exact characterization of `Heyting ⊢ ∃¹ Aᴺ` for arbitrary arithmetic
matrices `A`: derivability holds iff some standard numeral `m` satisfies
`Peano ⊢ A/[↑m]`. -/
theorem negative_existential_iff_pa_certificate (A : ArithmeticSemisentence 1) :
    (Heyting ⊢ ∃¹ Aᴺ) ↔ ∃ m : Nat, Peano ⊢ A/[(↑m : ClosedTerm ℒₒᵣ)] := by
  constructor
  · exact negative_existential_has_pa_certificate A
  · rintro ⟨m, ⟨d⟩⟩
    exact ⟨certificateToExistential A m d⟩

/-- Translates an existential `Peano` proof `Peano.Proof (∃¹ A)` into an
explicit `Heyting` proof of `∼∼(∃¹ Aᴺ)`. -/
noncomputable def paExistentialToHeyting {A : ArithmeticSemisentence 1}
    (d : Peano.Proof (∃¹ A)) : Heyting.Proof (∼∼(∃¹ Aᴺ)) := by
  have e : InterDerivation ℒₒᵣ
      (((∃¹ A)ᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ)
      ((∼∼(∃¹ Aᴺ) : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) := by
    simpa [Semiformula.emb_doubleNegation] using
      PNP.NegativeTranslation.negForallNegIffDoubleNegExists
        ((Rewriting.emb A : ArithmeticSemiproposition 1)ᴺ)
  exact PNP.NegativeTranslation.transport e (PNP.HANegativeTranslation.paToHeyting d)

/-- `Peano` proves equivalence between `classicalReading (∼∼(∃¹ Aᴺ))` and the
original existential sentence `∃¹ A`. -/
theorem pa_double_negative_existential_equiv (A : ArithmeticSemisentence 1) :
    Peano ⊢ classicalReading (∼∼(∃¹ Aᴺ)) 🡘 (∃¹ A) := by
  apply complete.{0} Peano _
  intro V _ _
  have ht := exists_congr (fun x : V => negative_truth (V := V) A ![x] Empty.elim)
  simpa [models_iff, Truth, classicalReading, Semiformulaᵢ.neg_def] using ht

/-- Exact negative-translation equivalence: `Peano ⊢ ∃¹ A` iff
`Heyting ⊢ ∼∼(∃¹ Aᴺ)`. -/
theorem pa_existential_iff_heyting_double_negation (A : ArithmeticSemisentence 1) :
    (Peano ⊢ ∃¹ A) ↔ (Heyting ⊢ ∼∼(∃¹ Aᴺ)) := by
  constructor
  · exact Nonempty.map paExistentialToHeyting
  · intro h
    exact (Entailment.iff_of_E (pa_double_negative_existential_equiv A)).mp
      (PNP.HAClassicalEmbedding.heyting_to_pa h)

/-- When `Peano` already proves `∃¹ A`, double-negation stability of `∃¹ Aᴺ` in
`Heyting` is equivalent to the existence of a standard `Peano` numeral
certificate `Peano ⊢ A/[↑m]`. -/
theorem negative_existential_stability_iff_certificate (A : ArithmeticSemisentence 1)
    (h : Peano ⊢ ∃¹ A) :
    (Heyting ⊢ (∼∼(∃¹ Aᴺ) 🡒 ∃¹ Aᴺ)) ↔
      ∃ m : Nat, Peano ⊢ A/[(↑m : ClosedTerm ℒₒᵣ)] :=
  (PNP.ObjectLogic.stability_iff_provable
    ((pa_existential_iff_heyting_double_negation A).mp h)).trans
      (negative_existential_iff_pa_certificate A)

/-- For a `Π₁` matrix `A` whose existential `∃¹ A` is false in the standard
model `Nat`, every numeral instance `A/[↑m]` is refuted in `Peano` by `Σ₁`
completeness applied to `∼A`. -/
theorem false_pi_one_instance_refutable (A : ArithmeticSemisentence 1)
    (hA : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 A)
    (hfalse : ¬ (∃¹ A).Eval (M := Nat) ![] Empty.elim) (m : Nat) :
    Peano ⊢ ∼(A/[(↑m : ClosedTerm ℒₒᵣ)]) := by
  apply sigma_one_completeness (by simp [hA])
  have hm : ¬ A.Eval (M := Nat) ![m] Empty.elim :=
    fun hm => hfalse ⟨m, hm⟩
  simpa [models_iff, Semiformula.eval_rew, Function.comp_def,
    Matrix.empty_eq, Matrix.constant_eq_singleton, numeral_eq_natCast] using hm

/-- If a `Π₁`-matrix existential `∃¹ A` is false in `Nat` yet `∃¹ Aᴺ` is
double-negation stable in `Heyting`, the negative-premise witness theorem and
`Σ₁` completeness combine to give `Peano ⊢ ∼(∃¹ A)`. -/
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

/-- Translates a `Peano` refutation `∼(∃¹ A)` into an explicit `Heyting`
refutation `∼(∃¹ Aᴺ)` by eliminating the resulting triple negation in `LJ`. -/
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

/-- Exact refutation equivalence for a standardly false `Π₁`-matrix existential:
double-negation stability of `∃¹ Aᴺ` in `Heyting` holds iff `Peano ⊢ ∼(∃¹ A)`. -/
theorem false_pi_one_stability_iff_pa_refutation (A : ArithmeticSemisentence 1)
    (hA : ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 A)
    (hfalse : ¬ (∃¹ A).Eval (M := Nat) ![] Empty.elim) :
    (Heyting ⊢ (∼∼(∃¹ Aᴺ) 🡒 ∃¹ Aᴺ)) ↔ (Peano ⊢ ∼(∃¹ A)) := by
  constructor
  · exact stability_refutes_false_pi_one_existential A hA hfalse
  · rintro ⟨d⟩
    exact ⟨PNP.ObjectLogic.stabilityOfRefutation (paRefutationToHeyting d)⟩

/-- Translating a conditional instance certificate from `classicalReading` back
to the original classical matrix in `Peano`. -/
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

/-- Existential introduction in the consequent of an implication inside `T.Proof`,
retaining the finite axiom multiset of `d`. -/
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

/-- Converts a conditional `Peano` numeral certificate `(∃¹ A) 🡒 A/[↑m]` into an
explicit `Heyting` proof of double-negation stability `∼∼(∃¹ Aᴺ) 🡒 ∃¹ Aᴺ`. -/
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

/-- Exact stability characterization for every arithmetic matrix `A`:
`Heyting ⊢ ∼∼(∃¹ Aᴺ) 🡒 ∃¹ Aᴺ` holds iff there exists a standard numeral `m`
with the conditional certificate `Peano ⊢ (∃¹ A) 🡒 A/[↑m]`. -/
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
