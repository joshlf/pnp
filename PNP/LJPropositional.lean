import PNP.ObjectLogic
import PNP.HANegativeTranslation
import Foundation.Meta.IntProver

/-! Propositional intuitionistic reasoning over actual LJ proofs with finite
closed axiom lists. Every logical-rule instance below is proved by LJ rules. -/
namespace PNP.LJPropositional
open FFL FFL.FirstOrder
open scoped FFL.FirstOrder
open FFL.FirstOrder.LJ LJ.Derivation

variable {L : Language} [L.DecidableEq]

noncomputable instance pureInt : Entailment.Int (𝐋𝐉¹[L]) where
  mdp := by
    rintro A B ⟨d⟩ ⟨e⟩
    exact ⟨modusPonens d e⟩
  neg_equiv := by
    intro A
    refine ⟨positiveAnd ?_ ?_⟩ <;>
      exact positiveImply ((eta (A 🡒 ⊥)).cast (by simp [Semiformulaᵢ.neg_def]) (by simp [Semiformulaᵢ.neg_def]))
  verum := ⟨LJ.Derivation.verum⟩
  implyK := by
    intro A B
    refine ⟨positiveImply (positiveImply ?_)⟩
    exact assumption default (by simp)
  implyS := by
    intro A B C
    refine ⟨positiveImply (positiveImply (positiveImply ?_))⟩
    apply modusPonens (φ := B)
    · apply modusPonens (φ := A)
      · exact assumption default (by simp)
      · exact assumption default (by simp)
    · apply modusPonens (φ := A)
      · exact assumption default (by simp)
      · exact assumption default (by simp)
  and₁ := by
    intro A B
    exact ⟨positiveImply ((andLeft (eta (A ⋏ B))).cast (by simp))⟩
  and₂ := by
    intro A B
    exact ⟨positiveImply ((andRight (eta (A ⋏ B))).cast (by simp))⟩
  and₃ := by
    intro A B
    refine ⟨positiveImply (positiveImply (positiveAnd ?_ ?_))⟩ <;>
      exact assumption default (by simp)
  or₁ := by
    intro A B
    exact ⟨positiveImply (positiveOrLeft ((eta A).cast (by simp)))⟩
  or₂ := by
    intro A B
    exact ⟨positiveImply (positiveOrRight ((eta B).cast (by simp)))⟩
  or₃ := by
    intro A B C
    refine ⟨positiveImply (positiveImply (positiveImply (negativeOr ?_ ?_)))⟩
    · apply modusPonens (φ := A) <;> exact assumption default (by simp)
    · apply modusPonens (φ := B) <;> exact assumption default (by simp)
  efq := by
    intro A
    exact ⟨positiveImply ((LJ.Derivation.falsum.weakeningRight (φ := A)).cast (by simp))⟩

/-- A wrapper distinguishing open-formula derivability from sentence derivability. -/
structure OpenTheory (L : Language) where
  theory : Theoryᵢ L

structure OpenTheory.Proof (T : OpenTheory L) (A : Propositionᵢ L) where
  axioms : Multiset (Sentenceᵢ L)
  axioms_mem : ∀ B ∈ axioms, B ∈ T.theory
  derivation : axioms.map Rewriting.emb ⊢ᴸᴶ¹ A

instance : Entailment (OpenTheory L) (Propositionᵢ L) :=
  ⟨fun T A => Nonempty (T.Proof A)⟩

namespace OpenTheory
variable {T : OpenTheory L} {A B : Propositionᵢ L}

omit [L.DecidableEq] in
theorem ofPure (h : 𝐋𝐉¹[L] ⊢ A) : T ⊢ A := by
  obtain ⟨d⟩ := h
  exact ⟨⟨0, by simp, d.cast (by simp)⟩⟩

theorem mp (hi : T ⊢ A 🡒 B) (ha : T ⊢ A) : T ⊢ B := by
  obtain ⟨di⟩ := hi
  obtain ⟨da⟩ := ha
  refine ⟨⟨di.axioms + da.axioms, ?_, ?_⟩⟩
  · intro C hC
    rcases Multiset.mem_add.mp hC with hC | hC
    · exact di.axioms_mem C hC
    · exact da.axioms_mem C hC
  · let Γ : LJ.Sequent L := (di.axioms + da.axioms).map Rewriting.emb
    have ti : Γ.Traversal :=
      (di.derivation.traversal.add da.derivation.traversal).cast (by simp [Γ])
    exact modusPonens
      (di.derivation.contra ti (by intro C hC; simp [hC]))
      (da.derivation.contra ti (by intro C hC; simp [hC]))

instance int (T : OpenTheory L) : Entailment.Int T where
  mdp := mp
  neg_equiv := ofPure Entailment.neg_equiv
  verum := ofPure Entailment.verum
  implyK := ofPure Entailment.implyK
  implyS := ofPure Entailment.implyS
  and₁ := ofPure Entailment.and₁
  and₂ := ofPure Entailment.and₂
  and₃ := ofPure Entailment.and₃
  or₁ := ofPure Entailment.or₁
  or₂ := ofPure Entailment.or₂
  or₃ := ofPure Entailment.or₃
  efq := ofPure Entailment.efq

omit [L.DecidableEq] in
theorem byAxiom {A : Sentenceᵢ L} (hA : A ∈ T.theory) : T ⊢ (A : Propositionᵢ L) :=
  ⟨⟨⦃A⦄, by simpa, (eta (A : Propositionᵢ L)).cast (by simp)⟩⟩

omit [L.DecidableEq] in
theorem toTheory {A : Sentenceᵢ L} (h : T ⊢ (A : Propositionᵢ L)) : T.theory ⊢ A := by
  obtain ⟨d⟩ := h
  exact ⟨⟨d.axioms, d.axioms_mem, d.derivation⟩⟩

omit [L.DecidableEq] in
theorem ofTheory {A : Sentenceᵢ L} (h : T.theory ⊢ A) : T ⊢ (A : Propositionᵢ L) := by
  obtain ⟨d⟩ := h
  exact ⟨⟨d.axioms, d.axioms_mem, d.derivation⟩⟩

omit [L.DecidableEq] in
theorem specialize {A : Semipropositionᵢ L 1} (h : T ⊢ ∀¹ A)
    (t : SyntacticTerm L) : T ⊢ A/[t] := by
  obtain ⟨d⟩ := h
  exact ⟨⟨d.axioms, d.axioms_mem, LJ.Derivation.specialize d.derivation t⟩⟩

omit [L.DecidableEq] in
theorem generalize {A : Semipropositionᵢ L 1} (h : T ⊢ Rewriting.free A) :
    T ⊢ ∀¹ A := by
  obtain ⟨d⟩ := h
  exact ⟨⟨d.axioms, d.axioms_mem,
    positiveForall (d.derivation.cast (by simp))⟩⟩

omit [L.DecidableEq] in
theorem close {A : Propositionᵢ L} (h : T ⊢ A) (n : Nat) :
    T ⊢ ∀¹* (Rew.fixitr 0 n ▹ A) := by
  obtain ⟨d⟩ := h
  exact ⟨⟨d.axioms, d.axioms_mem,
    PNP.HANegativeTranslation.closeDerivation (by simp) d.derivation n⟩⟩

omit [L.DecidableEq] in
theorem specializeClosure {n : Nat} {A : Semipropositionᵢ L n}
    (h : T ⊢ ∀¹* A) (ts : Fin n → SyntacticTerm L) : T ⊢ A ⇜ ts := by
  obtain ⟨d⟩ := h
  exact ⟨⟨d.axioms, d.axioms_mem,
    PNP.HANegativeTranslation.specializeClosure d.derivation ts⟩⟩

theorem allImp {A B : Semipropositionᵢ L 1}
    (h : T ⊢ Rewriting.free A 🡒 Rewriting.free B) :
    T ⊢ (∀¹ A) 🡒 ∀¹ B := by
  obtain ⟨d⟩ := h
  refine ⟨⟨d.axioms, d.axioms_mem, positiveImply (positiveForall ?_)⟩⟩
  have di := d.derivation.weakening (φ := ∀¹ Rewriting.shift A)
  have da := LJ.Derivation.specialize
    (assumption (φ := ∀¹ Rewriting.shift A) di.traversal (by simp)) (&0)
  exact (modusPonens di (da.cast (heq := by simp))).cast (by simp) (by rfl)

theorem existsImp {A B : Semipropositionᵢ L 1}
    (h : T ⊢ Rewriting.free A 🡒 Rewriting.free B) :
    T ⊢ (∃¹ A) 🡒 ∃¹ B := by
  obtain ⟨d⟩ := h
  refine ⟨⟨d.axioms, d.axioms_mem, positiveImply (negativeExists ?_)⟩⟩
  have di := d.derivation.weakening (φ := Rewriting.free A)
  have db := modusPonens di (assumption di.traversal (by simp))
  have de := positiveExists (φ := Rewriting.shift B) (t := &0)
    (db.cast (seq := rfl) (heq := by simp))
  exact de.cast (by simp) (by simp)

end OpenTheory
end PNP.LJPropositional

namespace PNP.LJPropositional.OpenTheory
open FFL FFL.FirstOrder
open scoped FFL.FirstOrder
open FFL.FirstOrder.LJ LJ.Derivation
variable {L : Language} [L.DecidableEq] {T : OpenTheory L}

omit [L.DecidableEq] in
theorem shift {A : Propositionᵢ L} (h : T ⊢ A) : T ⊢ Rewriting.shift A := by
  obtain ⟨d⟩ := h
  exact ⟨⟨d.axioms, d.axioms_mem, d.derivation.shift.cast (by simp) (by rfl)⟩⟩

theorem allImpUnder {P : Propositionᵢ L} {A B : Semipropositionᵢ L 1}
    (h : T ⊢ Rewriting.shift P 🡒 (Rewriting.free A 🡒 Rewriting.free B)) :
    T ⊢ P 🡒 ((∀¹ A) 🡒 ∀¹ B) := by
  obtain ⟨d⟩ := h
  refine ⟨⟨d.axioms, d.axioms_mem, positiveImply (positiveImply (positiveForall ?_))⟩⟩
  have di := (d.derivation.weakening (φ := Rewriting.shift P)).weakening
    (φ := ∀¹ Rewriting.shift A)
  have ha := LJ.Derivation.specialize
    (assumption (φ := ∀¹ Rewriting.shift A) di.traversal (by simp)) (&0)
  have dp := modusPonens di (assumption di.traversal (by simp))
  exact (modusPonens dp (ha.cast (heq := by simp))).cast (by simp) (by rfl)

theorem existsImpUnder {P : Propositionᵢ L} {A B : Semipropositionᵢ L 1}
    (h : T ⊢ Rewriting.shift P 🡒 (Rewriting.free A 🡒 Rewriting.free B)) :
    T ⊢ P 🡒 ((∃¹ A) 🡒 ∃¹ B) := by
  obtain ⟨d⟩ := h
  refine ⟨⟨d.axioms, d.axioms_mem, positiveImply (positiveImply (negativeExists ?_))⟩⟩
  have di := (d.derivation.weakening (φ := Rewriting.shift P)).weakening
    (φ := Rewriting.free A)
  have dp := modusPonens di (assumption di.traversal (by simp))
  have db := modusPonens dp (assumption di.traversal (by simp))
  have de := positiveExists (φ := Rewriting.shift B) (t := &0)
    (db.cast (seq := rfl) (heq := by simp))
  exact de.cast (by simp) (by simp)

end PNP.LJPropositional.OpenTheory

namespace PNP.LJPropositional.OpenTheory
open FFL FFL.FirstOrder
open scoped FFL.FirstOrder
open FFL.FirstOrder.LJ LJ.Derivation
variable {L : Language} [L.DecidableEq] {T : OpenTheory L}

theorem forallUnder {P : Propositionᵢ L} {A : Semipropositionᵢ L 1}
    (h : T ⊢ Rewriting.shift P 🡒 Rewriting.free A) : T ⊢ P 🡒 ∀¹ A := by
  obtain ⟨d⟩ := h
  refine ⟨⟨d.axioms, d.axioms_mem, positiveImply (positiveForall ?_)⟩⟩
  have di := d.derivation.weakening (φ := Rewriting.shift P)
  exact (modusPonens di (assumption di.traversal (by simp))).cast (by simp) (by rfl)

theorem existsElim {P : Propositionᵢ L} {A : Semipropositionᵢ L 1}
    (h : T ⊢ Rewriting.free A 🡒 Rewriting.shift P) : T ⊢ (∃¹ A) 🡒 P := by
  obtain ⟨d⟩ := h
  refine ⟨⟨d.axioms, d.axioms_mem, positiveImply (negativeExists ?_)⟩⟩
  have di := d.derivation.weakening (φ := Rewriting.free A)
  exact (modusPonens di (assumption di.traversal (by simp))).cast (by simp) (by rfl)

omit [L.DecidableEq] in
theorem forallSpecialize (A : Semipropositionᵢ L 1) (t : SyntacticTerm L) :
    T ⊢ (∀¹ A) 🡒 A/[t] :=
  ofPure ⟨positiveImply ((LJ.Derivation.specialize (eta (∀¹ A)) t).cast (by simp))⟩

omit [L.DecidableEq] in
theorem existsIntro (A : Semipropositionᵢ L 1) (t : SyntacticTerm L) :
    T ⊢ A/[t] 🡒 ∃¹ A :=
  ofPure ⟨positiveImply (positiveExists (t := t) ((eta (A/[t])).cast (by simp)))⟩

end PNP.LJPropositional.OpenTheory
