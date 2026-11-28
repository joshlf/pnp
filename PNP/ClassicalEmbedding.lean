import PNP.StandardRoot
import Foundation.FirstOrder.LK.Completeness

/-!
# Classical reading of intuitionistic first-order theory proofs

This module embeds provability in any intuitionistic first-order theory
`T : Theoryᵢ L` into classical first-order provability (`Theory L`) under the
direct `classicalReading` translation, using Foundation's classical soundness
and completeness (`Theory.Proof.small_complete`).

Scope note: this is a noncomputable proof-existence embedding via semantics
and completeness, not an effective coded proof transformer. It applies to any
intuitionistic theory; verifying that a concrete classical target theory (such
as Peano arithmetic) proves the `classicalReading` of a chosen intuitionistic
axiom set is isolated by `embed_into_theory` as a separate obligation.
-/

namespace PNP.ClassicalEmbedding

open FFL FFL.FirstOrder
open scoped FFL.FirstOrder
open PNP.StandardRoot

universe u
variable {L : Language.{u}}

/-- Image of an intuitionistic theory `T` under the direct classical reading
of its axioms (`classicalReading '' T`). -/
def classicalTheory (T : Theoryᵢ L) : Theory L := classicalReading '' T

/-- Embedding a semisentence `A` (which has no free variables) into the space
of formulas with free variables does not affect Tarski truth, regardless of the
free-variable assignment `fv`. -/
@[simp] lemma truth_emb {V : Type*} [Tarski.Structure L V]
    {n : Nat} (A : Semisentenceᵢ L n) (bv : Fin n → V) (fv : Nat → V) :
    Truth bv fv (Rewriting.emb A) ↔ Truth bv Empty.elim A := by
  simp [Rewriting.emb, truth_rew, Empty.eq_elim]

/-- Semantic soundness of intuitionistic theory proofs in classical models:
every nonempty classical `L`-structure satisfying `classicalTheory T` satisfies
`classicalReading A` whenever `T` proves `A`. -/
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

/-- Any intuitionistic proof `d : T.Proof A` witnesses classical provability
`classicalTheory T ⊢ classicalReading A`, obtained via `theory_classical_sound`
and classical completeness. -/
theorem proof_embedding {T : Theoryᵢ L} {A : Sentenceᵢ L} (d : T.Proof A) :
    classicalTheory T ⊢ classicalReading A := by
  apply Theory.Proof.small_complete
  apply consequence_iff.mpr
  intro V _ _ hT
  exact theory_classical_sound hT d

/-- Provability-level form of `proof_embedding`: unpacks `T ⊢ A` to conclude
`classicalTheory T ⊢ classicalReading A`. -/
theorem provability_embedding {T : Theoryᵢ L} {A : Sentenceᵢ L}
    (h : T ⊢ A) : classicalTheory T ⊢ classicalReading A := by
  obtain ⟨d⟩ := h
  exact proof_embedding d

/-- Extracts an explicit classical proof object from an intuitionistic proof
`d : T.Proof A`. Noncomputable because it invokes `Classical.choice` on
`proof_embedding d`. -/
noncomputable def proofObjectEmbedding {T : Theoryᵢ L} {A : Sentenceᵢ L}
    (d : T.Proof A) : (classicalTheory T).Proof (classicalReading A) :=
  Classical.choice (proof_embedding d)

/-- Transfers intuitionistic provability `T ⊢ A` into any classical target
theory `U` that proves `classicalReading B` for every axiom `B ∈ T`, via
`Theory.Proof.cut`. This isolates theory-specific checks (such as HA-to-PA
axiom translations) from the general embedding. -/
theorem embed_into_theory [L.DecidableEq] {T : Theoryᵢ L} {U : Theory L}
    (haxioms : ∀ B ∈ T, U ⊢ classicalReading B)
    {A : Sentenceᵢ L} (h : T ⊢ A) : U ⊢ classicalReading A := by
  apply Theory.Proof.cut (U := classicalTheory T) ?_ (provability_embedding h)
  rintro B ⟨C, hC, rfl⟩
  exact haxioms C hC

end PNP.ClassicalEmbedding
