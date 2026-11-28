import PNP.LJPropositional
import PNP.NegativeCertificates
import PNP.HAClassicalEmbedding

/-! Actual intuitionistic derivations erasing negative translation for explicitly
specified arithmetic syntax. No classical hierarchy conversion is used. -/
namespace PNP.TranslationErasure
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.StandardRoot PNP.LJPropositional

abbrev H : OpenTheory ℒₒᵣ := ⟨Heyting⟩

lemma reading_allClosure {L : Language} {ξ : Type*} {n : Nat}
    (A : Semiformula L ξ n) : intuitionisticReading (∀¹* A) = ∀¹* intuitionisticReading A := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [allClosure_succ, intuitionisticReading] using ih (∀¹ A)

lemma base {A : ArithmeticSentence} (hA : A ∈ PeanoMinus) :
    H ⊢ intuitionisticReading (Rewriting.emb A : ArithmeticProposition) := by
  simpa only [PNP.ReadingTranslation.reading_rew] using
    (OpenTheory.byAxiom (T := H) (Or.inl ⟨A, hA, rfl⟩))

theorem equality_refl (t : SyntacticTerm ℒₒᵣ) :
    H ⊢ Semiformulaᵢ.rel Language.Eq.eq ![t, t] := by
  have h := OpenTheory.specialize (base (PeanoMinus.equal _ (Theory.eqAxiom.refl))) t
  simp [Semiformula.Operator.eq_def,
    intuitionisticReading, Semiformula.rewAux, Rewriting.subst,
    Semiformulaᵢ.rew_rel, Matrix.fun_eq_vec_two] at h
  simpa using h


private theorem reflexive_ext_decidable (P Q R : Propositionᵢ ℒₒᵣ)
    (h : H ⊢ (∼P ⋎ ∼Q ⋎ ⊥) ⋎ (∼R ⋎ R))
    (hp : H ⊢ P) (hq : H ⊢ Q) : H ⊢ R ⋎ ∼R := by
  have core : (LJ.symbol (L := Language.oRing)) ⊢ ((∼P ⋎ ∼Q ⋎ ⊥) ⋎ (∼R ⋎ R)) 🡒 P 🡒 Q 🡒 (R ⋎ ∼R) := by
    int_prover
  exact Entailment.mdp (Entailment.mdp (Entailment.mdp (OpenTheory.ofPure core) h) hp) hq

/-- Equality relation-extensionality in the NNF arithmetic base, specialized to
identical tuples, proves decidability of each arithmetic atom. -/
theorem atom_decidable (r : Language.ORing.Rel 2) (s t : SyntacticTerm ℒₒᵣ) :
    H ⊢ (Semiformulaᵢ.rel r ![s, t] ⋎ ∼Semiformulaᵢ.rel r ![s, t]) := by
  have he := base (PeanoMinus.equal _ (Theory.eqAxiom.relExt r))
  simp only [Theory.Eq.relExt, PNP.ReadingTranslation.reading_rew,
    reading_allClosure] at he
  have hs := OpenTheory.specializeClosure he ![s,t,s,t]
  have hss := equality_refl s
  have htt := equality_refl t
  simp [Semiformula.Operator.eq_def,
    intuitionisticReading, Matrix.conj, Matrix.vecTail, Rewriting.subst,
    Semiformula.neg, Semiformulaᵢ.rewAux, Semiformulaᵢ.rew_rel,
    Matrix.fun_eq_vec_two] at hs
  simp [Fin.addCast] at hs
  simp only [← Semiformulaᵢ.neg_def] at hs
  have hs' : H ⊢
      (∼Semiformulaᵢ.rel Language.Eq.eq ![s,s] ⋎
        ∼Semiformulaᵢ.rel Language.Eq.eq ![t,t] ⋎ ⊥) ⋎
      (∼Semiformulaᵢ.rel r ![s,t] ⋎ Semiformulaᵢ.rel r ![s,t]) := hs
  exact reflexive_ext_decidable _ _ _ hs' hss htt

private theorem decNeg (P : Propositionᵢ ℒₒᵣ) : H ⊢ (P ⋎ ∼P) 🡒 (∼P ⋎ ∼∼P) := by
  apply OpenTheory.ofPure
  int_prover

private theorem decAnd (P Q : Propositionᵢ ℒₒᵣ) :
    H ⊢ (P ⋎ ∼P) 🡒 (Q ⋎ ∼Q) 🡒 ((P ⋏ Q) ⋎ ∼(P ⋏ Q)) := by
  apply OpenTheory.ofPure
  int_prover

private theorem decOr (P Q : Propositionᵢ ℒₒᵣ) :
    H ⊢ (P ⋎ ∼P) 🡒 (Q ⋎ ∼Q) 🡒 ((P ⋎ Q) ⋎ ∼(P ⋎ Q)) := by
  apply OpenTheory.ofPure
  int_prover

private theorem decErasure (P : Propositionᵢ ℒₒᵣ) : H ⊢ (P ⋎ ∼P) 🡒 (∼∼P 🡘 P) := by
  apply OpenTheory.ofPure
  int_prover

private theorem andErasure (P Q R S : Propositionᵢ ℒₒᵣ) :
    H ⊢ (P 🡘 R) 🡒 (Q 🡘 S) 🡒 ((P ⋏ Q) 🡘 (R ⋏ S)) := by
  apply OpenTheory.ofPure
  int_prover

private theorem orErasure (P Q R S : Propositionᵢ ℒₒᵣ) :
    H ⊢ (R ⋎ ∼R) 🡒 (S ⋎ ∼S) 🡒 (P 🡘 R) 🡒 (Q 🡘 S) 🡒
      (∼(∼P ⋏ ∼Q) 🡘 (R ⋎ S)) := by
  apply OpenTheory.ofPure
  int_prover 1024

/-- Decidability of each quantifier-free arithmetic formula is derived from
actual arithmetic axioms, not supplied as a hypothesis. -/
theorem quantifierFree_decidable : (A : ArithmeticProposition) → A.Open →
    H ⊢ intuitionisticReading A ⋎ ∼intuitionisticReading A
  | .rel r v, _ => by
      cases r <;> simpa only [intuitionisticReading, ← Matrix.fun_eq_vec_two v] using
        atom_decidable _ (v 0) (v 1)
  | .nrel r v, _ => by
      have ha : H ⊢ Semiformulaᵢ.rel r v ⋎ ∼Semiformulaᵢ.rel r v := by
        cases r <;> simpa only [← Matrix.fun_eq_vec_two v] using
          atom_decidable _ (v 0) (v 1)
      exact Entailment.mdp (decNeg _) ha
  | ⊤, _ => by apply OpenTheory.ofPure; change _ ⊢ (∼(⊥ : Propositionᵢ ℒₒᵣ)) ⋎ ∼(∼⊥); int_prover
  | ⊥, _ => by apply OpenTheory.ofPure; change _ ⊢ (⊥ : Propositionᵢ ℒₒᵣ) ⋎ ∼⊥; int_prover
  | A ⋏ B, h => Entailment.mdp
      (Entailment.mdp (decAnd _ _) (quantifierFree_decidable A (by exact (show A.Open ∧ B.Open from by simpa using h).1)))
      (quantifierFree_decidable B (by exact (show A.Open ∧ B.Open from by simpa using h).2))
  | A ⋎ B, h => Entailment.mdp
      (Entailment.mdp (decOr _ _) (quantifierFree_decidable A (by exact (show A.Open ∧ B.Open from by simpa using h).1)))
      (quantifierFree_decidable B (by exact (show A.Open ∧ B.Open from by simpa using h).2))
  | ∀¹ _, h => by simp at h
  | ∃¹ _, h => by simp at h

/-- Actual H equivalence for the quantifier-free syntactic fragment. -/
theorem quantifierFree_erasure : (A : ArithmeticProposition) → A.Open →
    H ⊢ Aᴺ 🡘 intuitionisticReading A
  | .rel r v, h => Entailment.mdp (decErasure _) (quantifierFree_decidable (.rel r v) h)
  | .nrel _ _, _ => by apply OpenTheory.ofPure; change _ ⊢ _ 🡘 _; int_prover
  | ⊤, _ => by apply OpenTheory.ofPure; change _ ⊢ _ 🡘 _; int_prover
  | ⊥, _ => by apply OpenTheory.ofPure; change _ ⊢ _ 🡘 _; int_prover
  | A ⋏ B, h => Entailment.mdp
      (Entailment.mdp (andErasure _ _ _ _) (quantifierFree_erasure A (by exact (show A.Open ∧ B.Open from by simpa using h).1)))
      (quantifierFree_erasure B (by exact (show A.Open ∧ B.Open from by simpa using h).2))
  | A ⋎ B, h => Entailment.mdp
      (Entailment.mdp
        (Entailment.mdp
          (Entailment.mdp (orErasure _ _ _ _) (quantifierFree_decidable A (by exact (show A.Open ∧ B.Open from by simpa using h).1)))
          (quantifierFree_decidable B (by exact (show A.Open ∧ B.Open from by simpa using h).2)))
        (quantifierFree_erasure A (by exact (show A.Open ∧ B.Open from by simpa using h).1)))
      (quantifierFree_erasure B (by exact (show A.Open ∧ B.Open from by simpa using h).2))
  | ∀¹ _, h => by simp at h
  | ∃¹ _, h => by simp at h

/-- An explicitly prenex universal prefix over a quantifier-free arithmetic
matrix. This is a syntactic class, strictly smaller than general bounded matrices. -/
inductive UniversalQF {ξ : Type*} : {n : Nat} → Semiformula ℒₒᵣ ξ n → Prop
  | matrix {n : Nat} {A : Semiformula ℒₒᵣ ξ n} : A.Open → UniversalQF A
  | universal {n : Nat} {A : Semiformula ℒₒᵣ ξ (n + 1)} :
      UniversalQF A → UniversalQF (∀¹ A)

/-- The class is syntactic under term substitution, including free-variable
renaming and embedding. -/
theorem UniversalQF.rew {ξ ζ : Type*} {n m : Nat} {A : Semiformula ℒₒᵣ ξ n}
    (h : UniversalQF A) (ω : Rew ℒₒᵣ ξ n ζ m) : UniversalQF (ω ▹ A) := by
  induction h generalizing m with
  | matrix h => exact .matrix (by simpa using h)
  | universal _ ih => simpa using UniversalQF.universal (ih ω.q)

/-- Open-formula erasure for every explicit universal/quantifier-free matrix,
with all arithmetic atom decidability obligations already discharged. -/
theorem universalQF_erasure_rew {ξ : Type*} {n : Nat} {A : Semiformula ℒₒᵣ ξ n}
    (h : UniversalQF A) : ∀ ω : Rew ℒₒᵣ ξ n Nat 0,
      H ⊢ (ω ▹ A)ᴺ 🡘 intuitionisticReading (ω ▹ A) := by
  induction h with
  | matrix h =>
      intro ω
      exact quantifierFree_erasure _ (by simpa using h)
  | @universal n A _ ih =>
      intro ω
      have hi := ih (Rew.free.comp ω.q)
      have hi' : H ⊢ Rewriting.free (ω.q ▹ A)ᴺ 🡘
          Rewriting.free (intuitionisticReading (ω.q ▹ A)) := by
        simpa only [TransitiveRewriting.comp_app,
          ← Semiformula.rew_doubleNegation, PNP.ReadingTranslation.reading_rew] using hi
      have hab := OpenTheory.allImp (Entailment.C_of_E_mp hi')
      have hba := OpenTheory.allImp (Entailment.C_of_E_mpr hi')
      exact Entailment.E_intro hab hba

theorem universalQF_erasure (A : ArithmeticProposition) (h : UniversalQF A) :
    H ⊢ Aᴺ 🡘 intuitionisticReading A := by
  simpa using universalQF_erasure_rew h Rew.id

/-- The closed arithmetic equivalence requested for a supported one-variable
matrix: the universal prefix is syntactic and the terminal matrix quantifier-free. -/
theorem heyting_universal_erasure (A : ArithmeticSemisentence 1) (hA : UniversalQF A) :
    Heyting ⊢ ∀¹ (Aᴺ 🡘 intuitionisticReading A) := by
  have hi := universalQF_erasure_rew hA (Rew.free.comp Rew.emb)
  have hi' : H ⊢ Rewriting.free
      (Rewriting.emb (Aᴺ 🡘 intuitionisticReading A) : Semipropositionᵢ ℒₒᵣ 1) := by
    simpa only [TransitiveRewriting.comp_app, ← Semiformula.rew_doubleNegation,
      PNP.ReadingTranslation.reading_rew, LogicalConnective.HomClass.map_iff] using hi
  apply OpenTheory.toTheory (T := H)
  simpa only [Rewriting.app_all, Rew.q_emb] using OpenTheory.generalize hi'

/-- Existential quantification preserves the proved matrix equivalence. -/
theorem heyting_existential_erasure (A : ArithmeticSemisentence 1) (hA : UniversalQF A) :
    Heyting ⊢ (∃¹ Aᴺ) 🡘 (∃¹ intuitionisticReading A) := by
  have hi := universalQF_erasure_rew hA (Rew.free.comp Rew.emb)
  have hi' : H ⊢ Rewriting.free (Rewriting.emb Aᴺ : Semipropositionᵢ ℒₒᵣ 1) 🡘
      Rewriting.free (Rewriting.emb (intuitionisticReading A) : Semipropositionᵢ ℒₒᵣ 1) := by
    simpa only [TransitiveRewriting.comp_app, ← Semiformula.rew_doubleNegation,
      PNP.ReadingTranslation.reading_rew] using hi
  have he := Entailment.E_intro
    (OpenTheory.existsImp (Entailment.C_of_E_mp hi'))
    (OpenTheory.existsImp (Entailment.C_of_E_mpr hi'))
  apply OpenTheory.toTheory (T := H)
  simpa only [LogicalConnective.HomClass.map_iff, Rewriting.app_exs, Rew.q_emb] using he

private theorem theory_iff_of_open_equiv {P Q : Sentenceᵢ ℒₒᵣ}
    (h : H ⊢ (P : Propositionᵢ ℒₒᵣ) 🡘 (Q : Propositionᵢ ℒₒᵣ)) :
    (Heyting ⊢ P) ↔ (Heyting ⊢ Q) := by
  constructor
  · intro hp
    exact OpenTheory.toTheory ((Entailment.iff_of_E h).mp (OpenTheory.ofTheory hp))
  · intro hq
    exact OpenTheory.toTheory ((Entailment.iff_of_E h).mpr (OpenTheory.ofTheory hq))

theorem existential_provability_erasure (A : ArithmeticSemisentence 1)
    (hA : UniversalQF A) :
    (Heyting ⊢ ∃¹ Aᴺ) ↔ (Heyting ⊢ ∃¹ intuitionisticReading A) := by
  apply theory_iff_of_open_equiv
  simpa only [LogicalConnective.HomClass.map_iff] using
    OpenTheory.ofTheory (T := H) (heyting_existential_erasure A hA)

/-- Unwrapped certificate characterization for the genuinely supported syntax. -/
theorem existential_iff_pa_certificate (A : ArithmeticSemisentence 1)
    (hA : UniversalQF A) :
    (Heyting ⊢ ∃¹ intuitionisticReading A) ↔
      ∃ m : Nat, Peano ⊢ A/[(↑m : ClosedTerm ℒₒᵣ)] :=
  (existential_provability_erasure A hA).symm.trans
    (PNP.NegativeCertificates.negative_existential_iff_pa_certificate A)

private theorem stabilityCongr (P Q : Propositionᵢ ℒₒᵣ) :
    H ⊢ (P 🡘 Q) 🡒 ((∼∼P 🡒 P) 🡘 (∼∼Q 🡒 Q)) := by
  apply OpenTheory.ofPure
  int_prover 1024

theorem stability_provability_erasure (A : ArithmeticSemisentence 1)
    (hA : UniversalQF A) :
    (Heyting ⊢ (∼∼(∃¹ Aᴺ) 🡒 ∃¹ Aᴺ)) ↔
    (Heyting ⊢ (∼∼(∃¹ intuitionisticReading A) 🡒 ∃¹ intuitionisticReading A)) := by
  have he := OpenTheory.ofTheory (T := H) (heyting_existential_erasure A hA)
  have he' : H ⊢ ((∃¹ Aᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) 🡘
      ((∃¹ intuitionisticReading A : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) := by
    simpa only [LogicalConnective.HomClass.map_iff] using he
  have hs := Entailment.mdp (stabilityCongr _ _) he'
  apply theory_iff_of_open_equiv
  simpa only [LogicalConnective.HomClass.map_imply, LogicalConnective.HomClass.map_neg] using hs

/-- Unwrapped R01: no hidden extraction or translation-erasure premise remains
for an explicit universal prefix over a quantifier-free arithmetic matrix. -/
theorem stability_iff_conditional_pa_certificate (A : ArithmeticSemisentence 1)
    (hA : UniversalQF A) :
    (Heyting ⊢ (∼∼(∃¹ intuitionisticReading A) 🡒 ∃¹ intuitionisticReading A)) ↔
      ∃ m : Nat, Peano ⊢ ((∃¹ A) 🡒 A/[(↑m : ClosedTerm ℒₒᵣ)]) :=
  (stability_provability_erasure A hA).symm.trans
    (PNP.NegativeCertificates.stability_iff_conditional_pa_certificate A)

/-- Sentence-level erasure for the same explicit syntax. -/
theorem heyting_sentence_erasure (A : ArithmeticSentence) (hA : UniversalQF A) :
    Heyting ⊢ Aᴺ 🡘 intuitionisticReading A := by
  apply OpenTheory.toTheory (T := H)
  simpa only [LogicalConnective.HomClass.map_iff,
    ← Semiformula.rew_doubleNegation, PNP.ReadingTranslation.reading_rew] using
    universalQF_erasure_rew hA Rew.emb

/-- PA and the faithful H reading agree on provability for the supported
universal syntax. The reverse implication uses the proved actual PA-to-H
translation and erasure, with no semantic H-completeness assumption. -/
theorem reading_provable_iff_pa (A : ArithmeticSentence) (hA : UniversalQF A) :
    (Heyting ⊢ intuitionisticReading A) ↔ (Peano ⊢ A) := by
  constructor
  · intro h
    exact (PNP.HAClassicalEmbedding.reading_provable_iff A).mp
      (PNP.HAClassicalEmbedding.heyting_to_pa h)
  · intro h
    have he := universalQF_erasure_rew hA Rew.emb
    have hn := OpenTheory.ofTheory (T := H) (PNP.HANegativeTranslation.pa_to_heyting h)
    apply OpenTheory.toTheory (T := H)
    simpa only [PNP.ReadingTranslation.reading_rew] using
      (Entailment.iff_of_E he).mp (by
        simpa only [Semiformula.rew_doubleNegation] using hn)

/-- A single bounded universal with a quantifier-free body is already a
literal universal prefix over a quantifier-free guard/body. The bound may
contain variables. This does not assert decidability of arbitrary bounded
formulas or cover bounded existential quantification. -/
theorem boundedUniversalQF_mem {ξ : Type*} {n : Nat}
    (t : Semiterm ℒₒᵣ ξ n) (A : Semiformula ℒₒᵣ ξ (n + 1)) (hA : A.Open) :
    UniversalQF (A.ballLT t) := by
  apply UniversalQF.universal
  apply UniversalQF.matrix
  simpa using hA

end PNP.TranslationErasure
