import PNP.StandardRoot
import PNP.ArithmeticTranslation
import PNP.ObjectLogic

/-! A constructive bridge for all NNF arithmetic base axioms: their faithful
intuitionistic reading entails their Goedel--Gentzen translation in actual LJ.
This structural theorem needs no axiom about arithmetic truth or decidability. -/
namespace PNP.ReadingTranslation
open FFL FFL.FirstOrder
open scoped FFL.FirstOrder
open FFL.FirstOrder.LJ LJ.Derivation
open Rewriting LawfulSyntacticRewriting
open PNP.StandardRoot

variable {L : Language} [L.DecidableEq]

omit [L.DecidableEq] in
lemma reading_rew {ξ₁ ξ₂ : Type*} {n₁ n₂ : Nat}
    (ω : Rew L ξ₁ n₁ ξ₂ n₂) (A : Semiformula L ξ₁ n₁) :
    intuitionisticReading (ω ▹ A) = ω ▹ intuitionisticReading A := by
  induction A using Semiformula.rec' generalizing n₂ <;>
    simp [intuitionisticReading, Semiformulaᵢ.rew_rel, Function.comp_def, *]

def allMap {A B : Semipropositionᵢ L 1}
    (d : ⦃Rewriting.free A⦄ ⊢ᴸᴶ¹ Rewriting.free B) :
    ⦃∀¹ A⦄ ⊢ᴸᴶ¹ ∀¹ B :=
  positiveForall <| cutOne
    (cast (specialize (eta (∀¹ Rewriting.shift A)) &0) (by simp) (by simp)) d

def existsMap {A B : Semipropositionᵢ L 1}
    (d : ⦃Rewriting.free A⦄ ⊢ᴸᴶ¹ Rewriting.free B) :
    ⦃∃¹ A⦄ ⊢ᴸᴶ¹ ∃¹ B := by
  have de : ⦃Rewriting.free A⦄ ⊢ᴸᴶ¹ ∃¹ Rewriting.shift B :=
    positiveExists (φ := Rewriting.shift B) (t := &0) (d.cast (heq := by simp))
  exact (negativeExists (Γ := 0) (φ := A) (Ξ := ∃¹ B)
    (de.cast (by simp) (by simp))).cast (by simp) (by rfl)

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

def orMap {A B C D : Propositionᵢ L}
    (a : ⦃A⦄ ⊢ᴸᴶ¹ C) (b : ⦃B⦄ ⊢ᴸᴶ¹ D) :
    ⦃A ⋎ B⦄ ⊢ᴸᴶ¹ C ⋎ D :=
  (negativeOr (Γ := 0) (φ := A) (ψ := B) (Ξ := C ⋎ D)
    ((positiveOrLeft (φ := C) (ψ := D) a).cast (by simp))
    ((positiveOrRight (φ := C) (ψ := D) b).cast (by simp))).cast (by simp)

/-- All faithful NNF readings constructively imply their negative translation. -/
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

/-- Discharge a concrete finite list of assumptions using proofs in the target
theory. This recursively constructs actual theory proof objects. -/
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

/-- Replace every used source-theory axiom by its proof in the target theory.
The noncomputable wrapper chooses an ordering of the stored multiset; the
finite list transformer above performs the actual derivation construction.
No numerical program-code effectiveness claim is made for this wrapper. -/
noncomputable def replaceTheory {S T : Theoryᵢ L} {p : Sentenceᵢ L}
    (axiomProof : ∀ a, a ∈ S → T.Proof a) (d : S.Proof p) : T.Proof p :=
  replaceAxiomList T d.axioms.toList p
    (d.derivation.cast (by simp))
    (fun a ha => axiomProof a (d.axioms_mem a (by simpa using ha)))

end PNP.ReadingTranslation
