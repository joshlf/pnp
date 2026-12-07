import PNP.ArithmeticCertificateNormalForm
import Foundation.FirstOrder.Arithmetic.R0.Representation

/-!
# Bounded-Witness Contradiction Trigger (`PNP.WitnessBoundedTrigger`)

This module constructs a strictly bounded (`Σ₀`) trigger predicate `hitDef`
for `Peano` contradiction proofs by extracting a bounded witness matrix
`witness : ℬ[<, ℒₒᵣ].Semisentence 2` for the `Σ₁` proof predicate
`proofPositive` over `IΣ₁` (`exists_proof_witness`, `pa_proof_witness`), and
bounding both the proof-code coordinate `p ≤ s` and its internal witness
coordinate `u ≤ s` by a single stage parameter `s` (`hitDef`).

Main exports:
- **Bounded witness & stage trigger:** `witness`, `witnessTest`, `hitDef`, and
  `hit`, together with structural primitive-recursiveness proofs
  (`witnessTest_primrec`, `hit_primrec`) via `delta0_primrec`.
- **Arithmetic graphs:** `testGraph` and `hitGraph` with `0`/`1` Boolean tags,
  uniform model evaluation (`testGraph_eval`, `hitGraph_eval`), and PA totality
  and functionality (`pa_testGraph_contract`).
- **Soundness and existential equivalence in PA:** `hit_implies_proof` /
  `pa_hit_sound` (every hit at stage `s` implies a `Peano` contradiction proof
  `p ≤ s`) and `exists_hit_iff_proof` / `pa_exists_hit` (`∃ s, hitDef s` is
  provably equivalent in `Peano` to `FiniteObstruction.someProof`).

**Scope boundary:** `witness` is chosen classically from
`ISigma1.exists_matrix_provable`; no explicit numeral normalizer is claimed.
The hit stage `s` is an upper bound on both `p` and `u`, not identical to the
least contradiction-proof code itself.
-/
set_option maxHeartbeats 200000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.WitnessBoundedTrigger
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- `Σ₁` semisentence asserting that `p` codes a `Peano` proof of `⊥`. -/
noncomputable def proofPositive : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “p. !(proof Peano).sigma p !!(⌜(⊥ : ArithmeticSentence)⌝)”

/-- Over `IΣ₁`, `proofPositive` is uniformly equivalent to an existential
quantifier over a single bounded (`ℬ[<, ℒₒᵣ]`) two-variable matrix `A`. -/
theorem exists_proof_witness : ∃ A : ℬ[<, ℒₒᵣ].Semisentence 2,
    𝗜𝚺₁ ⊢ ∀¹ (proofPositive.val 🡘 ∃¹ A.val) :=
  ISigma1.exists_matrix_provable proofPositive.sigma_prop

/-- Fixed bounded two-variable witness matrix selected from
`exists_proof_witness` via `Classical.choose`. -/
noncomputable def witness : ℬ[<, ℒₒᵣ].Semisentence 2 :=
  Classical.choose exists_proof_witness

/-- `Peano` proves `∀ p, proofPositive p ↔ ∃ u, witness u p`. -/
theorem pa_proof_witness : Peano ⊢ ∀¹ (proofPositive.val 🡘 ∃¹ witness.val) :=
  Entailment.WeakerThan.pbl (Classical.choose_spec exists_proof_witness)

/-- `witness.val` belongs to every level `Hierarchy Γ s` of the bounded
arithmetic hierarchy because it is bounded. -/
@[simp] theorem witness_hierarchy {Γ : Polarity} {s : Nat} :
    ℬ[<, ℒₒᵣ].Hierarchy Γ s witness.val :=
  .bounded _ _ _ witness.bounded

/-- `witness.val` lies in the bounded-translation fragment
`PNP.BoundedTranslation.Bounded`. -/
theorem witness_supported : PNP.BoundedTranslation.Bounded witness.val :=
  PNP.ArithmeticCertificateNormalForm.bounded_of_closure witness.bounded

open scoped Classical in
/-- Standard-model Boolean characteristic function of `witness.val` on `(p, u)`.
Primitive recursiveness below is proved structurally from `delta0_primrec`, not
from computability of `Classical.choose`. -/
noncomputable def witnessTest (p u : Nat) : Bool := decide (witness.val.Evalb ![u,p])

/-- `witnessTest p u` is binary primitive recursive via `delta0_primrec`. -/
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

/-- `Σ₀` stage trigger formula: holds at `s` iff some proof code `p ≤ s` and
witness `u ≤ s` satisfy `witness u p`. -/
noncomputable def hitDef : 𝚺ᴬ₀.Semisentence 1 := .mkSigma
  “s. ∃ p <⁺ s, ∃ u <⁺ s, !witness.val u p”

/-- Standard-model Boolean evaluator for `hitDef`, searching `p ≤ s` and
`u ≤ s` inclusively. -/
noncomputable def hit (s : Nat) : Bool :=
  (List.range (s+1)).any fun p =>
    (List.range (s+1)).any fun u => witnessTest p u

/-- `hit s = true` if and only if `hitDef` holds at `s` in `Nat`. -/
@[simp] theorem hit_iff (s : Nat) : hit s = true ↔ hitDef.val.Evalb ![s] := by
  simp [hit, hitDef, witnessTest, Nat.lt_succ_iff, Semiformula.Evalb,
    Arithmetic.le_def, Nat.le_iff_lt_or_eq, or_comm]

/-- `hit : Nat → Bool` is primitive recursive via `delta0_primrec` on `hitDef`. -/
theorem hit_primrec : Primrec hit := by
  classical
  have h := delta0_primrec (Empty.elim : Empty → Nat) hitDef.sigma_prop
  have hv : Primrec (fun s : Nat => s ::ᵥ List.Vector.nil) :=
    Primrec.vector_cons.comp Primrec.id (Primrec.const List.Vector.nil)
  exact (h.comp hv).decide.of_eq (fun s => by
    apply Bool.eq_iff_iff.mpr
    simp [hit_iff, Semiformula.Evalb, List.Vector.cons_get])

/-- `Σ₀` relational graph of `witnessTest` encoding `false`/`true` as `0`/`1`. -/
noncomputable def testGraph : 𝚺ᴬ₀.Semisentence 3 := .mkSigma
  “z p u. (z=1 ∧ !witness.val u p) ∨ (z=0 ∧ ¬!witness.val u p)”

/-- `Σ₀` relational graph of `hit` encoding `false`/`true` as `0`/`1`. -/
noncomputable def hitGraph : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “z s. (z=1 ∧ !hitDef.val s) ∨ (z=0 ∧ ¬!hitDef.val s)”

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Uniform evaluation of `testGraph` in every model `V ⊧* 𝗜𝚺₁`, including
nonstandard parameters. -/
@[simp] theorem testGraph_eval (z p u : V) :
    testGraph.val.Evalb ![z,p,u] ↔
      (z=1 ∧ witness.val.Evalb ![u,p]) ∨ (z=0 ∧ ¬witness.val.Evalb ![u,p]) := by
  simp [testGraph, Semiformula.eval_substs, Matrix.fun_eq_vec_two]

/-- Uniform evaluation of `hitGraph` in every model `V ⊧* 𝗜𝚺₁`. -/
@[simp] theorem hitGraph_eval (z s : V) :
    hitGraph.val.Evalb ![z,s] ↔
      (z=1 ∧ hitDef.val.Evalb ![s]) ∨ (z=0 ∧ ¬hitDef.val.Evalb ![s]) := by
  simp [hitGraph, Semiformula.eval_substs, Matrix.constant_eq_singleton]

/-- `Peano` proves that `testGraph` is a total, functional `0`/`1` graph whose
output `1` corresponds to `witness u p`. -/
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

/-- Standard-model agreement of `testGraph` with `witnessTest`. -/
theorem testGraph_nat (p u : Nat) :
    testGraph.val.Evalb ![(if witnessTest p u then 1 else 0),p,u] := by
  classical
  by_cases h : witness.val.Evalb (M := Nat) ![u,p] <;>
    simp [testGraph_eval, witnessTest, h]

/-- Standard-model agreement of `hitGraph` with `hit`. -/
theorem hitGraph_nat (s : Nat) :
    hitGraph.val.Evalb ![(if hit s then 1 else 0),s] := by
  cases h : hit s <;> simp [hitGraph_eval, ←hit_iff, h]

/-- In any model `V ⊧* 𝗜𝚺₁`, `p` codes a `Peano` proof of `⊥` iff there exists
`u : V` satisfying `witness.val.Evalb ![u, p]`. -/
theorem proof_iff_witness (p : V) :
    Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : V) ↔
      ∃ u : V, witness.val.Evalb ![u,p] := by
  have hp : 𝗜𝚺₁ ⊢ ∀¹ (proofPositive.val 🡘 ∃¹ witness.val) :=
    Classical.choose_spec exists_proof_witness
  have he := Theory.Proof.sound hp
    (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁)
  simp [models_iff, proofPositive] at he
  exact he p

/-- Semantic evaluation of `hitDef` in any model `V ⊧* 𝗜𝚺₁`. -/
@[simp] theorem hitDef_eval (s : V) : hitDef.val.Evalb ![s] ↔
    ∃ p : V, p ≤ s ∧ ∃ u : V, u ≤ s ∧ witness.val.Evalb ![u,p] := by
  simp [hitDef, Semiformula.eval_substs, Matrix.fun_eq_vec_two]

/-- Every hit at stage `s` in `V ⊧* 𝗜𝚺₁` yields a `Peano` contradiction proof
code `p ≤ s`. -/
theorem hit_implies_proof (s : V) (h : hitDef.val.Evalb ![s]) :
    ∃ p : V, p ≤ s ∧ Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : V) := by
  obtain ⟨p,hp,u,_,hu⟩ := (hitDef_eval s).mp h
  exact ⟨p,hp,(proof_iff_witness p).mpr ⟨u,hu⟩⟩

/-- Existence of a hit stage `s` in `V ⊧* 𝗜𝚺₁` is equivalent to existence of a
`Peano` contradiction proof `p` (taking `s = p + u`). -/
theorem exists_hit_iff_proof : (∃ s : V, hitDef.val.Evalb ![s]) ↔
    ∃ p : V, Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : V) := by
  constructor
  · rintro ⟨s,hs⟩
    obtain ⟨p,_,hp⟩ := hit_implies_proof s hs
    exact ⟨p,hp⟩
  · rintro ⟨p,hp⟩
    obtain ⟨u,hu⟩ := (proof_iff_witness p).mp hp
    exact ⟨p+u,(hitDef_eval _).mpr ⟨p,le_self_add,u,le_add_self,hu⟩⟩

/-- `Peano` proves hit soundness: any hit stage `s` bounds an actual
contradiction-proof code `p ≤ s`. -/
theorem pa_hit_sound : Peano ⊢ (“∀ s, !hitDef.val s →
    ∃ p ≤ s, !(proof Peano).sigma p !!(⌜(⊥ : ArithmeticSentence)⌝)” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simpa [models_iff] using hit_implies_proof (V := M)

/-- `Peano` proves that `∃ s, hitDef s` is equivalent to
`FiniteObstruction.someProof`, without identifying a hit stage with the least
proof code. -/
theorem pa_exists_hit : Peano ⊢ (∃¹ hitDef.val) 🡘 PNP.FiniteObstruction.someProof := by
  apply complete.{0} Peano _
  intro M _ _
  simpa [models_iff, PNP.FiniteObstruction.someProof_eval] using
    (exists_hit_iff_proof (V := M))

end PNP.WitnessBoundedTrigger
