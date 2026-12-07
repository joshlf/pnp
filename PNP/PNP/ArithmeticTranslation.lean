import PNP.NegativeTranslation
import Foundation.FirstOrder.Arithmetic.Schemata

/-!
# Intuitionistic `LJ` Equivalences for Implication and Induction Translation (`PNP.ArithmeticTranslation`)

This module proves explicit `LJ` interderivability (`InterDerivation`) lemmas
used to translate classical implications and the classical successor-induction
schema under the double-negation translation `·ᴺ`:

- `negativeImply` and `implicationTranslation` show that because Foundation's
  classical syntax is in negation normal form (where `A 🡒 B` is defined via
  `∼A ⋎ B`), `(A 🡒 B)ᴺ` is `LJ`-interderivable with `Aᴺ 🡒 Bᴺ`.
- `inductionTranslation` composes `implicationTranslation` and `implyCongr` to
  show that the negative translation of classical `Arithmetic.succInd A` is
  `LJ`-interderivable with the intuitionistic successor-induction axiom
  `succIndI Aᴺ`.

**Scope boundary:** These lemmas construct pure `LJ` interderivations for
implications and induction axioms; identifying the translated classical theory
with `HA` is handled separately (not built into these statements).
-/

namespace PNP.ArithmeticTranslation
open FFL FFL.FirstOrder
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.LJ LJ.Derivation
open Rewriting LawfulSyntacticRewriting

variable {L : Language} [L.DecidableEq]

/-- When `B` is negative (double-negation stable), `∼(A ⋏ ∼B)` is
`LJ`-interderivable with `A 🡒 B`. -/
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

/-- `LJ` interderivability between `(A 🡒 B)ᴺ` and `Aᴺ 🡒 Bᴺ`, bridging
Foundation's NNF encoding of classical implication (`∼A ⋎ B`) to genuine
intuitionistic implication. -/
def implicationTranslation (A B : Proposition L) :
    InterDerivation L ((A 🡒 B)ᴺ) (Aᴺ 🡒 Bᴺ) := by
  rw [Semiformula.doubleNegation_imply]
  exact ((negDoubleNegation' A).and (InterDerivation.refl _)).neg |>.trans
    (negativeImply Aᴺ Bᴺ (by simp))

/-- Congruence of `LJ` interderivability under intuitionistic implication `🡒`. -/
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

/-- Intuitionistic successor induction formula for a 1-bound-variable
intuitionistic semiproposition `A` (allowing free parameters). -/
def succIndI (A : Semipropositionᵢ L 1) : Propositionᵢ L :=
  A/[‘0’] 🡒 (∀¹ (A 🡒 (A ⇜ ![‘#0 + 1’]))) 🡒 ∀¹ A

/-- The negative translation of classical successor induction `Arithmetic.succInd A`
is `LJ`-interderivable with intuitionistic successor induction `succIndI Aᴺ` on
the translated formula. -/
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
