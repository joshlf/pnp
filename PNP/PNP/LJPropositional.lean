import PNP.ObjectLogic
import PNP.HANegativeTranslation
import Foundation.Meta.IntProver

/-!
# Propositional and Quantifier Intuitionistic Reasoning in LJ

Equips Foundation's intuitionistic sequent calculus `𝐋𝐉¹[L]` and open-formula
derivability over closed theories (`OpenTheory L`) with `Entailment.Int`
instances and derived quantifier/implication rules (`specialize`, `generalize`,
`close`, `allImp`, `existsImp`, `forallUnder`, `existsElim`, etc.).

## Scope and modeling boundaries
- Every propositional axiom and quantifier rule is proved directly by explicit
  `LJ.Derivation` terms over finite multisets of closed theory axioms.
- `OpenTheory L` separates derivability of open formulas (`Propositionᵢ L`) from
  closed-sentence derivability (`Sentenceᵢ L`) while preserving the finite
  multiset of used axioms (`OpenTheory.Proof`).
-/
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

/-- Wrapper around a closed intuitionistic theory `Theoryᵢ L` distinguishing
open-formula derivability (`Propositionᵢ L`) from sentence derivability. -/
structure OpenTheory (L : Language) where
  theory : Theoryᵢ L

/-- Concrete `LJ` proof of an open formula `A : Propositionᵢ L` from a finite
multiset of closed axioms belonging to `T.theory`. -/
structure OpenTheory.Proof (T : OpenTheory L) (A : Propositionᵢ L) where
  axioms : Multiset (Sentenceᵢ L)
  axioms_mem : ∀ B ∈ axioms, B ∈ T.theory
  derivation : axioms.map Rewriting.emb ⊢ᴸᴶ¹ A

instance : Entailment (OpenTheory L) (Propositionᵢ L) :=
  ⟨fun T A => Nonempty (T.Proof A)⟩

namespace OpenTheory
variable {T : OpenTheory L} {A B : Propositionᵢ L}

omit [L.DecidableEq] in
/-- Lifts a pure intuitionistic `𝐋𝐉¹[L]` theorem into any `OpenTheory` with no
theory axioms. -/
theorem ofPure (h : 𝐋𝐉¹[L] ⊢ A) : T ⊢ A := by
  obtain ⟨d⟩ := h
  exact ⟨⟨0, by simp, d.cast (by simp)⟩⟩

/-- Modus ponens in `OpenTheory`, merging the finite axiom multisets of the
implication and premise derivations. -/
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
/-- Derives any closed axiom `A ∈ T.theory` as an embedded `Propositionᵢ L`. -/
theorem byAxiom {A : Sentenceᵢ L} (hA : A ∈ T.theory) : T ⊢ (A : Propositionᵢ L) :=
  ⟨⟨⦃A⦄, by simpa, (eta (A : Propositionᵢ L)).cast (by simp)⟩⟩

omit [L.DecidableEq] in
/-- Projects an `OpenTheory` derivation of an embedded closed sentence back to
`T.theory ⊢ A`. -/
theorem toTheory {A : Sentenceᵢ L} (h : T ⊢ (A : Propositionᵢ L)) : T.theory ⊢ A := by
  obtain ⟨d⟩ := h
  exact ⟨⟨d.axioms, d.axioms_mem, d.derivation⟩⟩

omit [L.DecidableEq] in
/-- Embeds a closed-sentence derivation `T.theory ⊢ A` into `OpenTheory`. -/
theorem ofTheory {A : Sentenceᵢ L} (h : T.theory ⊢ A) : T ⊢ (A : Propositionᵢ L) := by
  obtain ⟨d⟩ := h
  exact ⟨⟨d.axioms, d.axioms_mem, d.derivation⟩⟩

omit [L.DecidableEq] in
/-- Universal instantiation in `OpenTheory`: from `T ⊢ ∀¹ A`, derives `T ⊢ A/[t]`. -/
theorem specialize {A : Semipropositionᵢ L 1} (h : T ⊢ ∀¹ A)
    (t : SyntacticTerm L) : T ⊢ A/[t] := by
  obtain ⟨d⟩ := h
  exact ⟨⟨d.axioms, d.axioms_mem, LJ.Derivation.specialize d.derivation t⟩⟩

omit [L.DecidableEq] in
/-- Universal generalization in `OpenTheory`: from `T ⊢ Rewriting.free A`,
derives `T ⊢ ∀¹ A` (safe because all theory axioms are closed). -/
theorem generalize {A : Semipropositionᵢ L 1} (h : T ⊢ Rewriting.free A) :
    T ⊢ ∀¹ A := by
  obtain ⟨d⟩ := h
  exact ⟨⟨d.axioms, d.axioms_mem,
    positiveForall (d.derivation.cast (by simp))⟩⟩

omit [L.DecidableEq] in
/-- Iterated universal closure of the first `n` free variables of `A`. -/
theorem close {A : Propositionᵢ L} (h : T ⊢ A) (n : Nat) :
    T ⊢ ∀¹* (Rew.fixitr 0 n ▹ A) := by
  obtain ⟨d⟩ := h
  exact ⟨⟨d.axioms, d.axioms_mem,
    PNP.HANegativeTranslation.closeDerivation (by simp) d.derivation n⟩⟩

omit [L.DecidableEq] in
/-- Simultaneous instantiation of an `n`-fold universally closed formula
`∀¹* A` with a tuple of terms `ts`. -/
theorem specializeClosure {n : Nat} {A : Semipropositionᵢ L n}
    (h : T ⊢ ∀¹* A) (ts : Fin n → SyntacticTerm L) : T ⊢ A ⇜ ts := by
  obtain ⟨d⟩ := h
  exact ⟨⟨d.axioms, d.axioms_mem,
    PNP.HANegativeTranslation.specializeClosure d.derivation ts⟩⟩

/-- Monotonicity of universal quantification under derivable implication. -/
theorem allImp {A B : Semipropositionᵢ L 1}
    (h : T ⊢ Rewriting.free A 🡒 Rewriting.free B) :
    T ⊢ (∀¹ A) 🡒 ∀¹ B := by
  obtain ⟨d⟩ := h
  refine ⟨⟨d.axioms, d.axioms_mem, positiveImply (positiveForall ?_)⟩⟩
  have di := d.derivation.weakening (φ := ∀¹ Rewriting.shift A)
  have da := LJ.Derivation.specialize
    (assumption (φ := ∀¹ Rewriting.shift A) di.traversal (by simp)) (&0)
  exact (modusPonens di (da.cast (heq := by simp))).cast (by simp) (by rfl)

/-- Monotonicity of existential quantification under derivable implication. -/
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
/-- Shifts all free variable indices of a derivable formula `A` upward by one. -/
theorem shift {A : Propositionᵢ L} (h : T ⊢ A) : T ⊢ Rewriting.shift A := by
  obtain ⟨d⟩ := h
  exact ⟨⟨d.axioms, d.axioms_mem, d.derivation.shift.cast (by simp) (by rfl)⟩⟩

/-- Monotonicity of `∀¹` under a contextual premise `P` (shifted to avoid
variable capture). -/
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

/-- Monotonicity of `∃¹` under a contextual premise `P` (shifted to avoid
variable capture). -/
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

/-- Universal introduction under an implication premise `P`: from
`T ⊢ Rewriting.shift P 🡒 Rewriting.free A`, derives `T ⊢ P 🡒 ∀¹ A`. -/
theorem forallUnder {P : Propositionᵢ L} {A : Semipropositionᵢ L 1}
    (h : T ⊢ Rewriting.shift P 🡒 Rewriting.free A) : T ⊢ P 🡒 ∀¹ A := by
  obtain ⟨d⟩ := h
  refine ⟨⟨d.axioms, d.axioms_mem, positiveImply (positiveForall ?_)⟩⟩
  have di := d.derivation.weakening (φ := Rewriting.shift P)
  exact (modusPonens di (assumption di.traversal (by simp))).cast (by simp) (by rfl)

/-- Existential elimination into an implication consequent `P`: from
`T ⊢ Rewriting.free A 🡒 Rewriting.shift P`, derives `T ⊢ (∃¹ A) 🡒 P`. -/
theorem existsElim {P : Propositionᵢ L} {A : Semipropositionᵢ L 1}
    (h : T ⊢ Rewriting.free A 🡒 Rewriting.shift P) : T ⊢ (∃¹ A) 🡒 P := by
  obtain ⟨d⟩ := h
  refine ⟨⟨d.axioms, d.axioms_mem, positiveImply (negativeExists ?_)⟩⟩
  have di := d.derivation.weakening (φ := Rewriting.free A)
  exact (modusPonens di (assumption di.traversal (by simp))).cast (by simp) (by rfl)

omit [L.DecidableEq] in
/-- Implicational universal elimination axiom `T ⊢ (∀¹ A) 🡒 A/[t]`. -/
theorem forallSpecialize (A : Semipropositionᵢ L 1) (t : SyntacticTerm L) :
    T ⊢ (∀¹ A) 🡒 A/[t] :=
  ofPure ⟨positiveImply ((LJ.Derivation.specialize (eta (∀¹ A)) t).cast (by simp))⟩

omit [L.DecidableEq] in
/-- Implicational existential introduction axiom `T ⊢ A/[t] 🡒 ∃¹ A`. -/
theorem existsIntro (A : Semipropositionᵢ L 1) (t : SyntacticTerm L) :
    T ⊢ A/[t] 🡒 ∃¹ A :=
  ofPure ⟨positiveImply (positiveExists (t := t) ((eta (A/[t])).cast (by simp)))⟩

end PNP.LJPropositional.OpenTheory
