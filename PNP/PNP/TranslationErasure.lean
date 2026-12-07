import PNP.LJPropositional
import PNP.NegativeCertificates
import PNP.HAClassicalEmbedding

/-!
# Intuitionistic Erasure of Negative Translations for Universal Quantifier-Free Syntax (`PNP.TranslationErasure`)

This module derives intuitionistic equivalences `Heyting ⊢ Aᴺ 🡘 intuitionisticReading A`
for arithmetic formulas in the explicit syntactic class `UniversalQF` (a finite
prefix of universal quantifiers over a quantifier-free arithmetic matrix),
discharging all atomic decidability obligations directly from the equality
extensionality axioms of `PeanoMinus`.

Main results:
- `atom_decidable`, `quantifierFree_decidable`, `quantifierFree_erasure`:
  derives decidability of every atomic and quantifier-free arithmetic formula
  in `H := ⟨Heyting⟩`, hence erasing the Gödel–Gentzen double-negation
  translation on quantifier-free formulas.
- `UniversalQF` and `universalQF_erasure` / `heyting_universal_erasure` /
  `heyting_existential_erasure`: extends translation erasure across arbitrary
  universal prefixes and lifts it across a leading existential quantifier.
- `existential_iff_pa_certificate` and
  `stability_iff_conditional_pa_certificate`: removes the negative-translation
  wrapper from the witness-extraction characterizations in
  `PNP.NegativeCertificates` for any `UniversalQF` matrix `A`.
- `reading_provable_iff_pa`: shows `Heyting` and `Peano` prove the exact same
  `UniversalQF` sentences (under `intuitionisticReading`), without assuming
  semantic completeness of `Heyting`.

**Scope boundary:** `UniversalQF` is a strictly syntactic class of prenex
universal quantifiers over quantifier-free matrices (`boundedUniversalQF_mem`
handles a single bounded universal over a quantifier-free body, but neither
general bounded formulas nor bounded existential quantifiers are covered here).
-/
namespace PNP.TranslationErasure
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.StandardRoot PNP.LJPropositional

/-- Open-formula intuitionistic arithmetic theory backed by `Heyting`. -/
abbrev H : OpenTheory ℒₒᵣ := ⟨Heyting⟩

/-- `intuitionisticReading` commutes with universal closure `∀¹*`. -/
lemma reading_allClosure {L : Language} {ξ : Type*} {n : Nat}
    (A : Semiformula L ξ n) : intuitionisticReading (∀¹* A) = ∀¹* intuitionisticReading A := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [allClosure_succ, intuitionisticReading] using ih (∀¹ A)

/-- Every base axiom of `PeanoMinus`, embedded as an open proposition and read
faithfully via `intuitionisticReading`, is provable in `H`. -/
lemma base {A : ArithmeticSentence} (hA : A ∈ PeanoMinus) :
    H ⊢ intuitionisticReading (Rewriting.emb A : ArithmeticProposition) := by
  simpa only [PNP.ReadingTranslation.reading_rew] using
    (OpenTheory.byAxiom (T := H) (Or.inl ⟨A, hA, rfl⟩))

/-- Reflexivity of arithmetic equality `t = t` in the open theory `H`. -/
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

/-- Decidability `r(s, t) ⋎ ∼r(s, t)` of every binary arithmetic relation
symbol `r` in `H`, derived by specializing the NNF relation-extensionality
axiom to identical tuples `(s, t, s, t)`. -/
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

/-- Every quantifier-free arithmetic proposition `A` is decidable in `H` under
`intuitionisticReading`, proved structurally from `atom_decidable`. -/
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

/-- Erasure of the Gödel–Gentzen negative translation in `H` for every
quantifier-free arithmetic proposition `A`: `H ⊢ Aᴺ 🡘 intuitionisticReading A`. -/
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

/-- Syntactic class of arithmetic formulas consisting of a finite prefix of
universal quantifiers over a quantifier-free matrix (`A.Open`). Strictly
narrower than general bounded-quantifier formulas. -/
inductive UniversalQF {ξ : Type*} : {n : Nat} → Semiformula ℒₒᵣ ξ n → Prop
  -- Base case: any quantifier-free semiformula.
  | matrix {n : Nat} {A : Semiformula ℒₒᵣ ξ n} : A.Open → UniversalQF A
  -- Inductive step: prepending one universal quantifier.
  | universal {n : Nat} {A : Semiformula ℒₒᵣ ξ (n + 1)} :
      UniversalQF A → UniversalQF (∀¹ A)

/-- `UniversalQF` is preserved under every term substitution, renaming, and
embedding `ω : Rew ℒₒᵣ ξ n ζ m`. -/
theorem UniversalQF.rew {ξ ζ : Type*} {n m : Nat} {A : Semiformula ℒₒᵣ ξ n}
    (h : UniversalQF A) (ω : Rew ℒₒᵣ ξ n ζ m) : UniversalQF (ω ▹ A) := by
  induction h generalizing m with
  | matrix h => exact .matrix (by simpa using h)
  | universal _ ih => simpa using UniversalQF.universal (ih ω.q)

/-- Open-formula erasure in `H` for every `UniversalQF` semiformula instantiated
by an arbitrary substitution `ω : Rew ℒₒᵣ ξ n Nat 0`. -/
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

/-- Specialization of `universalQF_erasure_rew` to `Rew.id`: for any
`UniversalQF` proposition `A`, `H ⊢ Aᴺ 🡘 intuitionisticReading A`. -/
theorem universalQF_erasure (A : ArithmeticProposition) (h : UniversalQF A) :
    H ⊢ Aᴺ 🡘 intuitionisticReading A := by
  simpa using universalQF_erasure_rew h Rew.id

/-- Closed universally quantified equivalence in `Heyting` for any
one-variable `UniversalQF` matrix `A`. -/
theorem heyting_universal_erasure (A : ArithmeticSemisentence 1) (hA : UniversalQF A) :
    Heyting ⊢ ∀¹ (Aᴺ 🡘 intuitionisticReading A) := by
  have hi := universalQF_erasure_rew hA (Rew.free.comp Rew.emb)
  have hi' : H ⊢ Rewriting.free
      (Rewriting.emb (Aᴺ 🡘 intuitionisticReading A) : Semipropositionᵢ ℒₒᵣ 1) := by
    simpa only [TransitiveRewriting.comp_app, ← Semiformula.rew_doubleNegation,
      PNP.ReadingTranslation.reading_rew, LogicalConnective.HomClass.map_iff] using hi
  apply OpenTheory.toTheory (T := H)
  simpa only [Rewriting.app_all, Rew.q_emb] using OpenTheory.generalize hi'

/-- Existential equivalence in `Heyting` for any one-variable `UniversalQF`
matrix `A`: `Heyting ⊢ (∃¹ Aᴺ) 🡘 (∃¹ intuitionisticReading A)`. -/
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

/-- Provability equivalence in `Heyting` between `∃¹ Aᴺ` and the faithful
existential `∃¹ intuitionisticReading A` for any `UniversalQF` matrix `A`. -/
theorem existential_provability_erasure (A : ArithmeticSemisentence 1)
    (hA : UniversalQF A) :
    (Heyting ⊢ ∃¹ Aᴺ) ↔ (Heyting ⊢ ∃¹ intuitionisticReading A) := by
  apply theory_iff_of_open_equiv
  simpa only [LogicalConnective.HomClass.map_iff] using
    OpenTheory.ofTheory (T := H) (heyting_existential_erasure A hA)

/-- Unwrapped existential witness characterization: for a `UniversalQF` matrix
`A`, `Heyting ⊢ ∃¹ intuitionisticReading A` iff `Peano` proves some standard
numeral instance `A/[↑m]`. -/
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

/-- Provability equivalence in `Heyting` between double-negation stability for
`∃¹ Aᴺ` and double-negation stability for `∃¹ intuitionisticReading A` when
`A` is `UniversalQF`. -/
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

/-- Unwrapped stability characterization: for any `UniversalQF` matrix `A`,
`Heyting` proves double-negation stability for `∃¹ intuitionisticReading A`
iff there is a standard numeral `m` such that `Peano ⊢ (∃¹ A) 🡒 A/[↑m]`. -/
theorem stability_iff_conditional_pa_certificate (A : ArithmeticSemisentence 1)
    (hA : UniversalQF A) :
    (Heyting ⊢ (∼∼(∃¹ intuitionisticReading A) 🡒 ∃¹ intuitionisticReading A)) ↔
      ∃ m : Nat, Peano ⊢ ((∃¹ A) 🡒 A/[(↑m : ClosedTerm ℒₒᵣ)]) :=
  (stability_provability_erasure A hA).symm.trans
    (PNP.NegativeCertificates.stability_iff_conditional_pa_certificate A)

/-- Sentence-level erasure in `Heyting` for any closed `UniversalQF` sentence
`A`: `Heyting ⊢ Aᴺ 🡘 intuitionisticReading A`. -/
theorem heyting_sentence_erasure (A : ArithmeticSentence) (hA : UniversalQF A) :
    Heyting ⊢ Aᴺ 🡘 intuitionisticReading A := by
  apply OpenTheory.toTheory (T := H)
  simpa only [LogicalConnective.HomClass.map_iff,
    ← Semiformula.rew_doubleNegation, PNP.ReadingTranslation.reading_rew] using
    universalQF_erasure_rew hA Rew.emb

/-- Conservativity of `Peano` over `Heyting` on `UniversalQF` sentences:
`Heyting ⊢ intuitionisticReading A` iff `Peano ⊢ A`. The reverse direction
combines `HANegativeTranslation.pa_to_heyting` with syntactic erasure, without
assuming semantic completeness of `Heyting`. -/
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

/-- A single bounded universal quantifier `∀ x < t, A` over a quantifier-free
body `A` belongs to `UniversalQF` (since `ballLT` expands to a universal over
a quantifier-free implication). Does not cover arbitrary bounded formulas or
bounded existential quantifiers. -/
theorem boundedUniversalQF_mem {ξ : Type*} {n : Nat}
    (t : Semiterm ℒₒᵣ ξ n) (A : Semiformula ℒₒᵣ ξ (n + 1)) (hA : A.Open) :
    UniversalQF (A.ballLT t) := by
  apply UniversalQF.universal
  apply UniversalQF.matrix
  simpa using hA

end PNP.TranslationErasure
