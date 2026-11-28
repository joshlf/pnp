import PNP.ArithmeticCertificateNormalForm
import Foundation.FirstOrder.Arithmetic.R0.Representation

/-! A separately named witness-bounded trigger. Its stage is not the original
least contradiction-proof code. The fixed bounded witness matrix is selected
from the proved normal-form theorem; no executable normalizer numeral is claimed. -/
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.WitnessBoundedTrigger
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

noncomputable def proofPositive : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “p. !(proof Peano).sigma p !!(⌜(⊥ : ArithmeticSentence)⌝)”

/-- The particular original proof predicate has one literal bounded witness
body, uniformly equivalent over IΣ₁ and hence over PA. -/
theorem exists_proof_witness : ∃ A : ℬ[<, ℒₒᵣ].Semisentence 2,
    𝗜𝚺₁ ⊢ ∀¹ (proofPositive.val 🡘 ∃¹ A.val) :=
  ISigma1.exists_matrix_provable proofPositive.sigma_prop

noncomputable def witness : ℬ[<, ℒₒᵣ].Semisentence 2 :=
  Classical.choose exists_proof_witness

theorem pa_proof_witness : Peano ⊢ ∀¹ (proofPositive.val 🡘 ∃¹ witness.val) :=
  Entailment.WeakerThan.pbl (Classical.choose_spec exists_proof_witness)

@[simp] theorem witness_hierarchy {Γ : Polarity} {s : Nat} :
    ℬ[<, ℒₒᵣ].Hierarchy Γ s witness.val :=
  .bounded _ _ _ witness.bounded

theorem witness_supported : PNP.BoundedTranslation.Bounded witness.val :=
  PNP.ArithmeticCertificateNormalForm.bounded_of_closure witness.bounded

open scoped Classical in
/-- Boolean characteristic of this fixed bounded witness body. Its PR proof
below is structural bounded evaluation, not an inference from executability. -/
noncomputable def witnessTest (p u : Nat) : Bool := decide (witness.val.Evalb ![u,p])

theorem witnessTest_primrec : Primrec₂ witnessTest := by
  classical
  have h := delta0_primrec (Empty.elim : Empty → Nat)
    (witness_hierarchy (Γ := 𝚺) (s := 0))
  have hv : Primrec (fun a : Nat × Nat =>
      a.2 ::ᵥ a.1 ::ᵥ List.Vector.nil) :=
    Primrec.vector_cons.comp Primrec.snd
      (Primrec.vector_cons.comp Primrec.fst (Primrec.const List.Vector.nil))
  exact (h.comp hv).decide.of_eq (fun a => by
    simp [witnessTest, Semiformula.Evalb, List.Vector.cons_get])

/-- Search both the original proof-code coordinate and its witness coordinate
through the proposed stage, including the endpoint. -/
noncomputable def hitDef : 𝚺ᴬ₀.Semisentence 1 := .mkSigma
  “s. ∃ p <⁺ s, ∃ u <⁺ s, !witness.val u p”

noncomputable def hit (s : Nat) : Bool :=
  (List.range (s+1)).any fun p =>
    (List.range (s+1)).any fun u => witnessTest p u

@[simp] theorem hit_iff (s : Nat) : hit s = true ↔ hitDef.val.Evalb ![s] := by
  simp [hit, hitDef, witnessTest, Nat.lt_succ_iff, Semiformula.Evalb,
    Arithmetic.le_def, Nat.le_iff_lt_or_eq, or_comm]

theorem hit_primrec : Primrec hit := by
  classical
  have h := delta0_primrec (Empty.elim : Empty → Nat) hitDef.sigma_prop
  have hv : Primrec (fun s : Nat => s ::ᵥ List.Vector.nil) :=
    Primrec.vector_cons.comp Primrec.id (Primrec.const List.Vector.nil)
  exact (h.comp hv).decide.of_eq (fun s => by
    apply Bool.eq_iff_iff.mpr
    simp [hit_iff, Semiformula.Evalb, List.Vector.cons_get])

/-- An actual bounded graph of the fixed witness test, with false/true tags 0/1. -/
noncomputable def testGraph : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “z p u. (z=1 ∧ !witness.val u p) ∨ (z=0 ∧ ¬!witness.val u p)”

noncomputable def hitGraph : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “z s. (z=1 ∧ !hitDef.val s) ∨ (z=0 ∧ ¬!hitDef.val s)”

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Uniform graph correctness, including nonstandard parameters. -/
@[simp] theorem testGraph_eval (z p u : V) :
    testGraph.val.Evalb ![z,p,u] ↔
      (z=1 ∧ witness.val.Evalb ![u,p]) ∨ (z=0 ∧ ¬witness.val.Evalb ![u,p]) := by
  simp [testGraph, Semiformula.eval_substs, Matrix.fun_eq_vec_two]

@[simp] theorem hitGraph_eval (z s : V) :
    hitGraph.val.Evalb ![z,s] ↔
      (z=1 ∧ hitDef.val.Evalb ![s]) ∨ (z=0 ∧ ¬hitDef.val.Evalb ![s]) := by
  simp [hitGraph, Semiformula.eval_substs, Matrix.constant_eq_singleton]

/-- PA verifies the test's Boolean meaning and total unique output. -/
theorem pa_testGraph_contract : Peano ⊢ (“∀ p u,
    (!testGraph.val 1 p u ↔ !witness.val u p) ∧
    (∃ z, !testGraph.val z p u ∧ ∀ z', !testGraph.val z' p u → z'=z)” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simp [models_iff, Semiformula.eval_substs, Matrix.fun_eq_vec_two,
    Matrix.fun_eq_vec_three]
  intro p u
  by_cases h : witness.val.Evalb (M := M) ![u,p]
  · exact ⟨1, Or.inl ⟨rfl,h⟩, fun _ hz => hz.elim And.left (fun hn => False.elim (hn.2 h))⟩
  · exact ⟨0, Or.inr ⟨rfl,h⟩, fun _ hz => hz.elim (fun hp => False.elim (h hp.2)) And.left⟩

theorem testGraph_nat (p u : Nat) :
    testGraph.val.Evalb ![(if witnessTest p u then 1 else 0),p,u] := by
  classical
  by_cases h : witness.val.Evalb (M := Nat) ![u,p] <;>
    simp [testGraph_eval, witnessTest, h]

theorem hitGraph_nat (s : Nat) :
    hitGraph.val.Evalb ![(if hit s then 1 else 0),s] := by
  cases h : hit s <;> simp [hitGraph_eval, ←hit_iff, h]

/-- The normalized witness concerns exactly the original PA proof code p. -/
theorem proof_iff_witness (p : V) :
    Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : V) ↔
      ∃ u : V, witness.val.Evalb ![u,p] := by
  have hp : 𝗜𝚺₁ ⊢ ∀¹ (proofPositive.val 🡘 ∃¹ witness.val) :=
    Classical.choose_spec exists_proof_witness
  have he := Theory.Proof.sound hp
    (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁)
  simp [models_iff, proofPositive] at he
  exact he p

@[simp] theorem hitDef_eval (s : V) : hitDef.val.Evalb ![s] ↔
    ∃ p : V, p ≤ s ∧ ∃ u : V, u ≤ s ∧ witness.val.Evalb ![u,p] := by
  simp [hitDef, Semiformula.eval_substs, Matrix.fun_eq_vec_two]

theorem hit_implies_proof (s : V) (h : hitDef.val.Evalb ![s]) :
    ∃ p : V, p ≤ s ∧ Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : V) := by
  obtain ⟨p,hp,u,_,hu⟩ := (hitDef_eval s).mp h
  exact ⟨p,hp,(proof_iff_witness p).mpr ⟨u,hu⟩⟩

theorem exists_hit_iff_proof : (∃ s : V, hitDef.val.Evalb ![s]) ↔
    ∃ p : V, Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : V) := by
  constructor
  · rintro ⟨s,hs⟩
    obtain ⟨p,_,hp⟩ := hit_implies_proof s hs
    exact ⟨p,hp⟩
  · rintro ⟨p,hp⟩
    obtain ⟨u,hu⟩ := (proof_iff_witness p).mp hp
    exact ⟨p+u,(hitDef_eval _).mpr ⟨p,le_self_add,u,le_add_self,hu⟩⟩

/-- PA proves hit soundness at the same numerical stage bound. -/
theorem pa_hit_sound : Peano ⊢ (“∀ s, !hitDef.val s →
    ∃ p ≤ s, !(proof Peano).sigma p !!(⌜(⊥ : ArithmeticSentence)⌝)” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simpa [models_iff] using hit_implies_proof (V := M)

/-- Hit existence is internally equivalent to contradiction-proof existence.
It does not equate a hit stage with the least proof code. -/
theorem pa_exists_hit : Peano ⊢ (∃¹ hitDef.val) 🡘 PNP.FiniteObstruction.someProof := by
  apply complete.{0} Peano _
  intro M _ _
  simpa [models_iff, PNP.FiniteObstruction.someProof_eval] using
    (exists_hit_iff_proof (V := M))

end PNP.WitnessBoundedTrigger
