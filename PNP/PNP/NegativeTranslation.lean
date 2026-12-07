import Foundation.FirstOrder.LJ.GoedelGentzen

/-!
# Object-language quantifiers and negative translation

These elementary bridges are constructed as actual Foundation LJ derivations.
They supply logical ingredients of the thread's negative-translation arguments;
they do not assert the missing PA-to-HA arithmetic interpretation.
-/

namespace PNP.NegativeTranslation

open FFL FFL.FirstOrder
open scoped FFL.FirstOrder
open FFL.FirstOrder.LJ LJ.Derivation
open Rewriting LawfulSyntacticRewriting

variable {L : Language} [L.DecidableEq]

/-- Universal negation and negated existence are intuitionistically equivalent. -/
def forallNegIffNegExists (A : Semipropositionᵢ L 1) :
    InterDerivation L (∀¹ ∼A) (∼(∃¹ A)) := by
  constructor
  · apply positiveNeg
    apply negativeExists
    have d : ⦃Rewriting.free A⦄ + ⦃∼Rewriting.free A⦄ ⊢ᴸᴶ¹
        (⊥ : Propositionᵢ L) :=
      (eta (Rewriting.free A)).negativeNeg.weakeningRight
    have d' : ⦃Rewriting.free A⦄ + ⦃∀¹ Rewriting.shift (∼A)⦄ ⊢ᴸᴶ¹
        (⊥ : Propositionᵢ L) :=
      negativeForall (φ := Rewriting.shift (∼A)) (t := &0)
        (d.cast (by simp) (heq := rfl))
    exact d'.cast (by simp [add_comm]) (by simp)
  · apply positiveForall
    have d : ⦃Rewriting.free A⦄ ⊢ᴸᴶ¹ (∃¹ Rewriting.shift A : Propositionᵢ L) :=
      positiveExists (φ := Rewriting.shift A) (t := &0)
        ((eta (Rewriting.free A)).cast (heq := by simp))
    exact d.contrapose.cast (by simp) (by simp)

/-- The existential negative translation is exactly double negation of
existence, in intuitionistic first-order logic. -/
def negForallNegIffDoubleNegExists (A : Semipropositionᵢ L 1) :
    InterDerivation L (∼(∀¹ ∼A)) (∼∼(∃¹ A)) :=
  (forallNegIffNegExists A).neg

/-- Gödel--Gentzen translation carries the finite used axiom list along with
the proof. The target theory consists of the translated source axioms. -/
def translateTheory {T : Theory L} {σ : Sentence L}
    (d : T.Proof σ) : T.doubleNegation.Proof σᴺ := by
  refine ⟨d.axioms.map Semiformula.doubleNegation, ?_, ?_⟩
  · intro ψ hψ
    obtain ⟨φ, hφ, rfl⟩ := Multiset.mem_map.mp hψ
    exact ⟨φ, d.axioms_mem φ hφ, rfl⟩
  · have db : ⊢ᴸᴷ¹ (∼LK.Sequent.embed d.axioms) + ⦃Rewriting.emb σ⦄ :=
      LK.Derivation.cast d.derivation
        (by simp [LK.Sequent.embed, add_comm, Multiset.map_tilde_comm])
    have dg : (∼(∼LK.Sequent.embed d.axioms))ᴺ ⊢ᴸᴶ¹
        (Rewriting.emb σ : Proposition L)ᴺ :=
      cutOne (LK.Derivation.deductNeg (LK.Derivation.gödelGentzen db))
        (negDoubleNegation' (Rewriting.emb σ)).1
    exact dg.cast
      (by simp [LK.Sequent.embed, LK.Sequent.doubleNegation, Multiset.map_map,
        Semiformula.emb_doubleNegation])
      (by simp [Semiformula.emb_doubleNegation])

/-- Mutual derivability is usable inside any intuitionistic first-order theory. -/
def transport {T : Theoryᵢ L} {p q : Sentenceᵢ L}
    (e : InterDerivation L (p : Propositionᵢ L) (q : Propositionᵢ L))
    (d : T.Proof p) : T.Proof q :=
  ⟨d.axioms, d.axioms_mem, cutOne d.derivation e.1⟩

/-- Translate a classical existential proof, displaying the remaining double
negation and retaining the translated matrix. Removing that matrix's negative
translation still requires its own arithmetic proof. -/
def translateExistential {T : Theory L} {A : Semisentence L 1}
    (d : T.Proof (∃¹ A)) : T.doubleNegation.Proof (∼∼(∃¹ Aᴺ)) := by
  have e : InterDerivation L
      (((∃¹ A)ᴺ : Sentenceᵢ L) : Propositionᵢ L)
      ((∼∼(∃¹ Aᴺ) : Sentenceᵢ L) : Propositionᵢ L) := by
    simpa [Semiformula.emb_doubleNegation] using
      negForallNegIffDoubleNegExists ((Rewriting.emb A : Semiproposition L 1)ᴺ)
  exact transport e (translateTheory d)

end PNP.NegativeTranslation
