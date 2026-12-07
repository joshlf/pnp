import Foundation.FirstOrder.Incompleteness.Second

/-!
The thread's consistency-based counterexample (I.6), in Foundation's actual
arithmetic syntax.  Zero asks for consistency; a successor asks for a proof of
contradiction with that predecessor code.
-/

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

namespace PNP.Incompleteness

/-- `𝚷ᴬ₁` predicate asserting `x = 0 → Con(PA)` and `x = p + 1 → Proof_PA(p, ⊥)`. -/
noncomputable def counterexample : 𝚷ᴬ₁.Semisentence 1 := .mkPi
  “x. (x = 0 → !Peano.consistent) ∧
    ∀ p, x = p + 1 → !(proof Peano).pi p !!(⌜(⊥ : ArithmeticSentence)⌝)”

/-- Specialization `counterexample/[n]` of the `𝚷ᴬ₁` witness formula at standard numeral `n`. -/
noncomputable def instanceAt (n : ℕ) : ArithmeticSentence :=
  counterexample.val/[n]

/-- The `𝚺ᴬ₂` existential sentence `∃ x, counterexample(x)` provable in `Peano` by classical dichotomy on `Con(PA)` yet having no `Peano`-provable numeral instance. -/
noncomputable def existential : ArithmeticSentence := ∃¹ counterexample.val

/-- Semantic evaluation of `counterexample` in any `𝗜𝚺₁` model `V`. -/
lemma counterexample_eval {V : Type*} [ORingStructure V]
    [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x : V) :
    counterexample.val.Evalb ![x] ↔
      (x = 0 → Peano.Consistent V) ∧
      ∀ p : V, x = p + 1 → Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : V) := by
  simp [counterexample]

/-- Syntactic complexity witness: `counterexample.val` belongs to `𝚷ᴬ₁`. -/
lemma counterexample_pi_one :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 counterexample.val := by simp

/-- Syntactic complexity witness: `existential` belongs to `𝚺ᴬ₂`. -/
lemma existential_sigma_two :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 2 existential := by
  simpa [existential] using counterexample_pi_one.strict_mono 𝚺 (by decide : 1 < 2)

/-- PA classically proves that a witness exists. -/
theorem existential_provable : Peano ⊢ existential := by
  apply complete.{0} Peano _
  intro V _ _
  have h : ∃ x : V, (x = 0 → Peano.Consistent V) ∧
      ∀ p : V, x = p + 1 → Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : V) := by
    classical
    by_cases hc : Peano.Consistent V
    · refine ⟨0, fun _ => hc, ?_⟩
      intro p hp
      have hp' : 0 < p + 1 := lt_of_le_of_lt (Arithmetic.zero_le p) (lt_add_one p)
      exact False.elim ((ne_of_gt hp') hp.symm)
    · change ¬ ¬ ∃ p : V, Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : V) at hc
      obtain ⟨p, hp⟩ := Classical.not_not.mp hc
      refine ⟨p + 1, ?_, ?_⟩
      · intro hz
        have hp' : 0 < p + 1 := lt_of_le_of_lt (Arithmetic.zero_le p) (lt_add_one p)
        exact False.elim ((ne_of_gt hp') hz)
      · intro q heq
        have hpq : p = q := add_right_cancel heq
        simpa [← hpq] using hp
  simpa [existential, models_iff, counterexample_eval] using h

/-- The zero instance entails PA's own arithmetized consistency sentence. -/
theorem zero_implies_consistency : Peano ⊢ instanceAt 0 🡒 Peano.consistent.val := by
  apply complete.{0} Peano _
  intro V _ _
  simp [instanceAt, counterexample, models_iff, Semiformula.eval_substs]
  tauto

/-- The arithmetical statement that a particular code proves contradiction. -/
noncomputable def badProof (n : ℕ) : ArithmeticSentence :=
  (proof Peano).pi.val/[n, ⌜(⊥ : ArithmeticSentence)⌝]

/-- The negation `∼badProof n` of a numeralwise `Peano` inconsistency claim is `𝚺ᴬ₁`. -/
lemma badProof_sigma_neg (n : ℕ) : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 (∼badProof n) := by
  simp [badProof]

/-- Under consistency, PA can refute every individual false proof-code claim. -/
theorem finite_proof_refutation [Entailment.Consistent Peano] (n : ℕ) :
    Peano ⊢ ∼badProof n := by
  apply sigma_one_completeness (badProof_sigma_neg n)
  have hc : Peano.Consistent ℕ := (standard_consistent Peano).mpr inferInstance
  have hn : ¬Proof Peano n (⌜(⊥ : ArithmeticSentence)⌝ : ℕ) :=
    fun hn => hc ⟨n, hn⟩
  simpa [badProof, models_iff] using hn

/-- Semantic evaluation of `instanceAt n` in any `𝗜𝚺₁` model `V`. -/
lemma instanceAt_eval {V : Type*} [ORingStructure V]
    [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (n : ℕ) :
    (instanceAt n).Evalb (M := V) ![] ↔
      (ORingStructure.numeral n = (0 : V) → Peano.Consistent V) ∧
      ∀ p : V, ORingStructure.numeral n = p + 1 →
        Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : V) := by
  simpa [instanceAt, Semiformula.eval_rew, Function.comp_def, Matrix.empty_eq,
    Matrix.constant_eq_singleton] using
    counterexample_eval (ORingStructure.numeral n : V)

/-- In the standard model, the zero instance says exactly that PA is consistent. -/
lemma zero_instance_meaning :
    (instanceAt 0).Evalb (M := ℕ) ![] ↔ Peano.Consistent ℕ := by
  rw [instanceAt_eval]
  simp

/-- A successor instance names one concrete PA proof code for contradiction. -/
lemma successor_instance_meaning (n : ℕ) :
    (instanceAt (n + 1)).Evalb (M := ℕ) ![] ↔
      Proof Peano n (⌜(⊥ : ArithmeticSentence)⌝ : ℕ) := by
  rw [instanceAt_eval]
  simp

/-- `Peano` proves that every positive instance `instanceAt (n + 1)` implies `badProof n` (`Proof_PA(n, ⊥)`). -/
lemma successor_implies_badProof (n : ℕ) :
    Peano ⊢ instanceAt (n + 1) 🡒 badProof n := by
  apply complete.{0} Peano _
  intro V _ _
  have himp : (instanceAt (n + 1)).Evalb (M := V) ![] →
      (badProof n).Evalb (M := V) ![] := by
    rw [instanceAt_eval]
    intro h
    have hp := h.2 (ORingStructure.numeral n) (by simp [numeral_eq_natCast])
    simpa [badProof] using hp
  simpa [models_iff] using himp

/-- No numeral instance has a PA proof, assuming consistency of PA. -/
theorem no_provable_instance [Entailment.Consistent Peano] (n : ℕ) :
    Peano ⊬ instanceAt n := by
  intro hn
  cases n with
  | zero =>
    exact consistent_unprovable Peano (Entailment.mdp zero_implies_consistency hn)
  | succ n =>
    have hb := Entailment.mdp (successor_implies_badProof n) hn
    exact Entailment.Consistent.not_bot (Entailment.neg_mdp (finite_proof_refutation n) hb)

/-- A PA-provable existential sentence with no PA-provable numeral instance. -/
theorem classical_existence_without_certified_instance [Entailment.Consistent Peano] :
    (Peano ⊢ existential) ∧ ∀ n : ℕ, Peano ⊬ instanceAt n :=
  ⟨existential_provable, no_provable_instance⟩

end PNP.Incompleteness
