import PNP.StandardRoot
import PNP.ArithmeticTranslation
import PNP.ObjectLogic

/-!
# Constructive Bridge from Faithful NNF Readings to Negative Translations (`PNP.ReadingTranslation`)

This module constructs pure intuitionistic sequent derivations (`LJ`) showing
that for any first-order formula `A` in negation normal form, its faithful
intuitionistic reading `intuitionisticReading A` entails its Gödel–Gentzen
double-negation translation `Aᴺ` (`readingToNegative`).

It also provides explicit theory-interpretation combinators (`replaceAxiomList`
and `replaceTheory`) that eliminate source-theory axioms from a `Theoryᵢ.Proof`
given derivations of those axioms in a target intuitionistic theory `T`.

**Scope boundary:** `readingToNegative` and `replaceAxiomList` are purely
structural proof transformations in `LJ` requiring no arithmetic truth or
decidability axioms. The wrapper `replaceTheory` is `noncomputable` only
because it extracts a finite list from a `Multiset` of used axioms; no
numerical program-code effectiveness claim is made for that wrapper.
-/
namespace PNP.ReadingTranslation
open FFL FFL.FirstOrder
open scoped FFL.FirstOrder
open FFL.FirstOrder.LJ LJ.Derivation
open Rewriting LawfulSyntacticRewriting
open PNP.StandardRoot

variable {L : Language} [L.DecidableEq]

omit [L.DecidableEq] in
/-- `intuitionisticReading` commutes with every first-order syntactic
rewriting `ω : Rew L ξ₁ n₁ ξ₂ n₂`. -/
lemma reading_rew {ξ₁ ξ₂ : Type*} {n₁ n₂ : Nat}
    (ω : Rew L ξ₁ n₁ ξ₂ n₂) (A : Semiformula L ξ₁ n₁) :
    intuitionisticReading (ω ▹ A) = ω ▹ intuitionisticReading A := by
  induction A using Semiformula.rec' generalizing n₂ <;>
    simp [intuitionisticReading, Semiformulaᵢ.rew_rel, Function.comp_def, *]

/-- Functoriality of universal quantification in `LJ`: lifts an open derivation
from `free A` to `free B` into a derivation of `⦃∀¹ A⦄ ⊢ᴸᴶ¹ ∀¹ B`. -/
def allMap {A B : Semipropositionᵢ L 1}
    (d : ⦃Rewriting.free A⦄ ⊢ᴸᴶ¹ Rewriting.free B) :
    ⦃∀¹ A⦄ ⊢ᴸᴶ¹ ∀¹ B :=
  positiveForall <| cutOne
    (cast (specialize (eta (∀¹ Rewriting.shift A)) &0) (by simp) (by simp)) d

/-- Functoriality of existential quantification in `LJ`: lifts an open
derivation from `free A` to `free B` into a derivation of `⦃∃¹ A⦄ ⊢ᴸᴶ¹ ∃¹ B`. -/
def existsMap {A B : Semipropositionᵢ L 1}
    (d : ⦃Rewriting.free A⦄ ⊢ᴸᴶ¹ Rewriting.free B) :
    ⦃∃¹ A⦄ ⊢ᴸᴶ¹ ∃¹ B := by
  have de : ⦃Rewriting.free A⦄ ⊢ᴸᴶ¹ ∃¹ Rewriting.shift B :=
    positiveExists (φ := Rewriting.shift B) (t := &0) (d.cast (heq := by simp))
  exact (negativeExists (Γ := 0) (φ := A) (Ξ := ∃¹ B)
    (de.cast (by simp) (by simp))).cast (by simp) (by rfl)

/-- Intuitionistic sequent derivation of `⦃A ⋎ B⦄ ⊢ᴸᴶ¹ ∼(∼A ⋏ ∼B)`, translating
disjunction into its Gödel–Gentzen negative form. -/
def orToNegative (A B : Propositionᵢ L) :
    ⦃A ⋎ B⦄ ⊢ᴸᴶ¹ (∼(∼A ⋏ ∼B) : Propositionᵢ L) := by
  have left : ⦃A⦄ ⊢ᴸᴶ¹ (∼(∼A ⋏ ∼B) : Propositionᵢ L) := by
    apply positiveNeg
    let t : (⦃A⦄ + ⦃∼A ⋏ ∼B⦄ : LJ.Sequent L).Traversal :=
      (Multiset.Traversal.atom _).succ _
    exact negElim (φ := A)
      (andLeft (φ := ∼A) (ψ := ∼B) (assumption (φ := ∼A ⋏ ∼B) t (by simp)))
      (assumption (φ := A) t (by simp))
  have right : ⦃B⦄ ⊢ᴸᴶ¹ (∼(∼A ⋏ ∼B) : Propositionᵢ L) := by
    apply positiveNeg
    let t : (⦃B⦄ + ⦃∼A ⋏ ∼B⦄ : LJ.Sequent L).Traversal :=
      (Multiset.Traversal.atom _).succ _
    exact negElim (φ := B)
      (andRight (φ := ∼A) (ψ := ∼B) (assumption (φ := ∼A ⋏ ∼B) t (by simp)))
      (assumption (φ := B) t (by simp))
  exact (negativeOr (Γ := 0) (φ := A) (ψ := B) (Ξ := ∼(∼A ⋏ ∼B)) (left.cast (by simp))
    (right.cast (by simp))).cast (by simp)

/-- Functoriality of disjunction in `LJ`: combines `⦃A⦄ ⊢ᴸᴶ¹ C` and
`⦃B⦄ ⊢ᴸᴶ¹ D` into `⦃A ⋎ B⦄ ⊢ᴸᴶ¹ C ⋎ D`. -/
def orMap {A B C D : Propositionᵢ L}
    (a : ⦃A⦄ ⊢ᴸᴶ¹ C) (b : ⦃B⦄ ⊢ᴸᴶ¹ D) :
    ⦃A ⋎ B⦄ ⊢ᴸᴶ¹ C ⋎ D :=
  (negativeOr (Γ := 0) (φ := A) (ψ := B) (Ξ := C ⋎ D)
    ((positiveOrLeft (φ := C) (ψ := D) a).cast (by simp))
    ((positiveOrRight (φ := C) (ψ := D) b).cast (by simp))).cast (by simp)

/-- Constructive `LJ` derivation `⦃intuitionisticReading A⦄ ⊢ᴸᴶ¹ Aᴺ` for every
NNF proposition `A`, by structural recursion on `A.complexity`. -/
def readingToNegative : (A : Proposition L) →
    ⦃intuitionisticReading A⦄ ⊢ᴸᴶ¹ Aᴺ
  | .rel r v => dni (eta _)
  | .nrel r v => eta _
  | ⊤ => eta _
  | ⊥ => eta _
  | A ⋏ B => positiveAnd
      (cutOne (andLeft (eta _)) (readingToNegative A))
      (cutOne (andRight (eta _)) (readingToNegative B))
  | A ⋎ B => cutOne (orMap (readingToNegative A) (readingToNegative B))
      (orToNegative Aᴺ Bᴺ)
  | ∀¹ A => by
      apply allMap
      simpa [reading_rew, Semiformula.rew_doubleNegation] using
        readingToNegative (Rewriting.free A)
  | ∃¹ A => by
      have dm : ⦃Rewriting.free (intuitionisticReading A)⦄ ⊢ᴸᴶ¹ Rewriting.free Aᴺ := by
        simpa [reading_rew, Semiformula.rew_doubleNegation] using
          readingToNegative (Rewriting.free A)
      exact cutOne (dni (existsMap dm))
        (PNP.NegativeTranslation.negForallNegIffDoubleNegExists Aᴺ).2
termination_by A => A.complexity
decreasing_by
  all_goals first
  | exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
  | exact Nat.lt_succ_of_le (Nat.le_max_right _ _)
  | simp

/-- Discharges an explicit finite list of sentence assumptions from an `LJ`
derivation using target-theory proofs in `T`, recursively building a concrete
`T.Proof p`. -/
def replaceAxiomList (T : Theoryᵢ L) :
    (axioms : List (Sentenceᵢ L)) → (p : Sentenceᵢ L) →
    ((axioms : Multiset (Sentenceᵢ L)).map Rewriting.emb ⊢ᴸᴶ¹ (p : Propositionᵢ L)) →
    (∀ a ∈ axioms, T.Proof a) → T.Proof p
  | [], p, d, _ => ⟨0, by simp, d.cast (by simp)⟩
  | a :: axioms, p, d, h => by
      have di : (axioms : Multiset (Sentenceᵢ L)).map Rewriting.emb ⊢ᴸᴶ¹
          ((a 🡒 p : Sentenceᵢ L) : Propositionᵢ L) :=
        positiveImply (φ := (a : Propositionᵢ L)) (ψ := (p : Propositionᵢ L))
          (d.cast (by
            simp only [Multiset.map_coe, List.map_cons]
            rw [add_comm]
            rfl))
      exact PNP.ObjectLogic.mp
        (replaceAxiomList T axioms (a 🡒 p) di (fun b hb => h b (by simp [hb])))
        (h a (by simp))

/-- Translates a proof `d : S.Proof p` into `T.Proof p` whenever every axiom of
`S` is provable in `T`. Uses `Multiset.toList` (hence `noncomputable`) to
delegate the actual derivation construction to `replaceAxiomList`; no numerical
code-effectiveness claim is made for this wrapper. -/
noncomputable def replaceTheory {S T : Theoryᵢ L} {p : Sentenceᵢ L}
    (axiomProof : ∀ a, a ∈ S → T.Proof a) (d : S.Proof p) : T.Proof p :=
  replaceAxiomList T d.axioms.toList p
    (d.derivation.cast (by simp))
    (fun a ha => axiomProof a (d.axioms_mem a (by simpa using ha)))

end PNP.ReadingTranslation
