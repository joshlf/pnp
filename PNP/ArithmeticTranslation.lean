import PNP.NegativeTranslation
import Foundation.FirstOrder.Arithmetic.Schemata

/-! Actual LJ equivalences for translating implications and arithmetic induction.
These lemmas address the induction-axiom part of the proposed PA-to-HA bridge.
No identification of the translated theory with HA is built into the statements.
-/

namespace PNP.ArithmeticTranslation
open FFL FFL.FirstOrder
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.LJ LJ.Derivation
open Rewriting LawfulSyntacticRewriting

variable {L : Language} [L.DecidableEq]

/-- Stable consequents turn the negative encoding of implication into implication. -/
def negativeImply (A B : Propositionᵢ L) (stable : B.IsNegative) :
    InterDerivation L (∼(A ⋏ ∼B)) (A 🡒 B) := by
  constructor
  · apply positiveImply
    apply ofDNOfNegative (h := stable)
    apply positiveNeg
    let t : ((⦃∼(A ⋏ ∼B)⦄ + ⦃A⦄) + ⦃∼B⦄ : LJ.Sequent L).Traversal :=
      ((Multiset.Traversal.atom _).succ A).succ (∼B)
    have da := assumption (φ := A) t (by simp)
    have db := assumption (φ := (∼B : Propositionᵢ L)) t (by simp)
    have dn := assumption (φ := (∼(A ⋏ ∼B) : Propositionᵢ L)) t (by simp)
    exact negElim dn (positiveAnd da db)
  · apply positiveNeg
    have di : ⦃A 🡒 B⦄ + ⦃A ⋏ ∼B⦄ ⊢ᴸᴶ¹ A 🡒 B := (eta _).weakening
    have dc : ⦃A 🡒 B⦄ + ⦃A ⋏ ∼B⦄ ⊢ᴸᴶ¹ A ⋏ ∼B :=
      assumption ((Multiset.Traversal.atom _).succ _) (by simp)
    exact negElim (andRight dc) (modusPonens di (andLeft dc))

/-- Foundation's classical syntax uses NNF; this equivalence repairs the
apparent nonstructural translation of its derived implication connective. -/
def implicationTranslation (A B : Proposition L) :
    InterDerivation L ((A 🡒 B)ᴺ) (Aᴺ 🡒 Bᴺ) := by
  rw [Semiformula.doubleNegation_imply]
  exact ((negDoubleNegation' A).and (InterDerivation.refl _)).neg |>.trans
    (negativeImply Aᴺ Bᴺ (by simp))

def implyCongr {A₁ A₂ B₁ B₂ : Propositionᵢ L}
    (ea : InterDerivation L A₁ A₂) (eb : InterDerivation L B₁ B₂) :
    InterDerivation L (A₁ 🡒 B₁) (A₂ 🡒 B₂) := by
  let lift : ∀ {A₁ A₂ B₁ B₂ : Propositionᵢ L},
      (⦃A₂⦄ ⊢ᴸᴶ¹ A₁) → (⦃B₁⦄ ⊢ᴸᴶ¹ B₂) →
      (⦃A₁ 🡒 B₁⦄ ⊢ᴸᴶ¹ A₂ 🡒 B₂) := by
    intro A₁ A₂ B₁ B₂ da db
    apply positiveImply
    let t : (⦃A₁ 🡒 B₁⦄ + ⦃A₂⦄ : LJ.Sequent L).Traversal :=
      (Multiset.Traversal.atom _).succ _
    have di := assumption (φ := A₁ 🡒 B₁) t (by simp)
    have ha := assumption (φ := A₂) t (by simp)
    exact cutOne (modusPonens di (cutOne ha da)) db
  exact ⟨lift ea.2 eb.1, lift ea.1 eb.2⟩

variable [L.ORing]

/-- The intuitionistic successor induction axiom, with free parameters. -/
def succIndI (A : Semipropositionᵢ L 1) : Propositionᵢ L :=
  A/[‘0’] 🡒 (∀¹ (A 🡒 (A ⇜ ![‘#0 + 1’]))) 🡒 ∀¹ A

/-- Translation of the actual classical PA induction body is interderivable
with intuitionistic induction on the translated formula. -/
def inductionTranslation (A : Semiproposition L 1) :
    InterDerivation L (Arithmetic.succInd A)ᴺ (succIndI Aᴺ) := by
  have outer := implicationTranslation (A/[‘0’]) ((∀¹ (A 🡒 (A ⇜ ![‘#0 + 1’]))) 🡒 ∀¹ A)
  have inner := implicationTranslation (∀¹ (A 🡒 (A ⇜ ![‘#0 + 1’]))) (∀¹ A)
  have step := implicationTranslation (Rewriting.free A)
    (Rewriting.free (A ⇜ ![‘#0 + 1’]))
  have step' : InterDerivation L
      (Rewriting.free ((A 🡒 (A ⇜ ![‘#0 + 1’]))ᴺ))
      (Rewriting.free (Aᴺ 🡒 (Aᴺ ⇜ ![‘#0 + 1’]))) := by
    simpa [Semiformula.rew_doubleNegation] using step
  have allStep := InterDerivation.all step'
  have e := outer.trans (implyCongr (InterDerivation.refl _)
    (inner.trans (implyCongr allStep (InterDerivation.refl _))))
  simpa [Arithmetic.succInd, succIndI, Semiformula.subst_doubleNegation] using e

end PNP.ArithmeticTranslation
