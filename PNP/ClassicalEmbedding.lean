import PNP.StandardRoot
import Foundation.FirstOrder.LK.Completeness

/-!
# Classical reading of actual intuitionistic theory proofs

The source and target are Foundation's first-order proof systems. This is a
noncomputable proof-existence embedding through classical soundness and
completeness, not an effective coded proof transformer. It applies to any
intuitionistic theory. Identifying the classical image of a chosen HA axiom
presentation with PA is a separate obligation.
-/

namespace PNP.ClassicalEmbedding

open FFL FFL.FirstOrder
open scoped FFL.FirstOrder
open PNP.StandardRoot

universe u
variable {L : Language.{u}}

/-- Apply the direct classical reading to the actual intuitionistic axioms. -/
def classicalTheory (T : Theoryᵢ L) : Theory L := classicalReading '' T

@[simp] lemma truth_emb {V : Type*} [Tarski.Structure L V]
    {n : Nat} (A : Semisentenceᵢ L n) (bv : Fin n → V) (fv : Nat → V) :
    Truth bv fv (Rewriting.emb A) ↔ Truth bv Empty.elim A := by
  simp [Rewriting.emb, truth_rew, Empty.eq_elim]

/-- Any classical model of the axiom readings satisfies the reading of every
actual intuitionistic theory proof. -/
theorem theory_classical_sound {V : Type*} [Nonempty V] [Tarski.Structure L V]
    {T : Theoryᵢ L} {A : Sentenceᵢ L}
    (hT : V↓[L] ⊧* classicalTheory T) (d : T.Proof A) :
    V↓[L] ⊧ classicalReading A := by
  classical
  let v : V := Classical.choice inferInstance
  have hd := truth_sound d.derivation (fun _ => v) (fun B hB => by
    obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.mp hB
    have hC' : V↓[L] ⊧ classicalReading C :=
      (models_theory_iff.mp hT) _ ⟨C, d.axioms_mem C hC, rfl⟩
    apply (truth_emb C ![] (fun _ => v)).mpr
    simpa [models_iff, Truth] using hC')
  change Truth ![] (fun _ => v) (Rewriting.emb A) at hd
  have hread := (truth_emb A ![] (fun _ => v)).mp hd
  simpa [Truth, models_iff] using hread

/-- Provability in the actual intuitionistic theory implies provability of its
classical reading in the theory of classical axiom readings. -/
theorem proof_embedding {T : Theoryᵢ L} {A : Sentenceᵢ L} (d : T.Proof A) :
    classicalTheory T ⊢ classicalReading A := by
  apply Theory.Proof.small_complete
  apply consequence_iff.mpr
  intro V _ _ hT
  exact theory_classical_sound hT d

theorem provability_embedding {T : Theoryᵢ L} {A : Sentenceᵢ L}
    (h : T ⊢ A) : classicalTheory T ⊢ classicalReading A := by
  obtain ⟨d⟩ := h
  exact proof_embedding d

/-- Return an actual classical proof object; choice of that object through
completeness makes this conversion noncomputable. -/
noncomputable def proofObjectEmbedding {T : Theoryᵢ L} {A : Sentenceᵢ L}
    (d : T.Proof A) : (classicalTheory T).Proof (classicalReading A) :=
  Classical.choice (proof_embedding d)

/-- A concrete target theory suffices once it proves every axiom reading.
This isolates the remaining finite HA-to-PA axiom checks. -/
theorem embed_into_theory [L.DecidableEq] {T : Theoryᵢ L} {U : Theory L}
    (haxioms : ∀ B ∈ T, U ⊢ classicalReading B)
    {A : Sentenceᵢ L} (h : T ⊢ A) : U ⊢ classicalReading A := by
  apply Theory.Proof.cut (U := classicalTheory T) ?_ (provability_embedding h)
  rintro B ⟨C, hC, rfl⟩
  exact haxioms C hC

end PNP.ClassicalEmbedding
