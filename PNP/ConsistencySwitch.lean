import PNP.FiniteObstruction
import PNP.NegativeCertificates

/-! The consistency-switch implication of §6, over actual arithmetic formulas
and PA proofs. The uniform family/transport proofs are explicit inputs: this
module does not assume that extensional equality supplies internal equality,
or claim that the finite-language or oracle family already satisfies them. -/

namespace PNP.ConsistencySwitch
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open PNP.FiniteObstruction
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- Uniform solver existence for a two-variable family G(p,e). -/
def familySolvable (G : ArithmeticSemisentence 2) : ArithmeticSentence :=
  “∀ p, ∃ e, !G p e”

/-- Every family member defeats all smaller program codes. -/
def familyDefeat (G : ArithmeticSemisentence 2) : ArithmeticSentence :=
  “∀ p, ∀ e, e < p → ¬!G p e”

/-- Internal transport from a trigger-free object to its baseline. -/
noncomputable def baselineTransport (A B : ArithmeticSemisentence 1) :
    ArithmeticSentence :=
  “¬!someProof → ∀ e, (!A e ↔ !B e)”

/-- Internal transport when p is the least contradiction-proof code. -/
noncomputable def familyTransport (A : ArithmeticSemisentence 1)
    (G : ArithmeticSemisentence 2) : ArithmeticSentence :=
  “∀ p, !leastProof.sigma p → ∀ e, (!A e ↔ !G p e)”

/-- Classical PA case analysis gives the existential solver. Both branches
are internal PA statements, including the family theorem at nonstandard p. -/
theorem pa_solver_exists (A B : ArithmeticSemisentence 1)
    (G : ArithmeticSemisentence 2)
    (hbase : Peano ⊢ ∃¹ B)
    (hfamily : Peano ⊢ familySolvable G)
    (hno : Peano ⊢ baselineTransport A B)
    (hyes : Peano ⊢ familyTransport A G) : Peano ⊢ ∃¹ A := by
  apply complete.{0} Peano _
  intro V _ _
  have hb := Theory.Proof.sound hbase (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  have hf := Theory.Proof.sound hfamily (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  have hn := Theory.Proof.sound hno (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  have hy := Theory.Proof.sound hyes (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  have hl := Theory.Proof.sound someProof_has_least
    (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  simp [models_iff, familySolvable, baselineTransport, familyTransport,
    someProof, Provable, leastProof] at hb hf hn hy hl ⊢
  by_cases h : ∃ p : V, Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : V)
  · obtain ⟨q, hq⟩ := h
    obtain ⟨p, hp, hmin⟩ := hl q hq
    obtain ⟨e, he⟩ := hf p
    exact ⟨e, (hy p hp hmin e).mpr he⟩
  · obtain ⟨e, he⟩ := hb
    exact ⟨e, (hn (fun q hq => h ⟨q, hq⟩) e).mpr he⟩

/-- A particular certificate forces the least contradiction proof below the
same numeral. This is the noncertification reduction, not an assumption of it. -/
theorem named_certificate_forces_cutoff (A : ArithmeticSemisentence 1)
    (G : ArithmeticSemisentence 2) (e : Nat)
    (hdefeat : Peano ⊢ familyDefeat G)
    (htransport : Peano ⊢ familyTransport A G) :
    Peano ⊢ A/[(↑e : ClosedTerm ℒₒᵣ)] 🡒 firstProofAtMost e := by
  apply complete.{0} Peano _
  intro V _ _
  have hd := Theory.Proof.sound hdefeat (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  have ht := Theory.Proof.sound htransport (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  simp [models_iff, familyDefeat, familyTransport, firstProofAtMost,
    leastProof, numeral_eq_natCast] at hd ht ⊢
  intro ha p hp hmin
  by_contra h
  have he : (e : V) < p := lt_of_not_ge h
  exact hd p (e : V) he ((ht p hp hmin (e : V)).mp ha)

/-- Assuming consistency, no standard program code can be PA-certified.
The uniform family and internal transport premises must still be implemented
for the intended language/oracle encoding. -/
theorem no_named_certificate [Entailment.Consistent Peano]
    (A : ArithmeticSemisentence 1) (G : ArithmeticSemisentence 2)
    (hdefeat : Peano ⊢ familyDefeat G)
    (htransport : Peano ⊢ familyTransport A G) (e : Nat) :
    Peano ⊬ A/[(↑e : ClosedTerm ℒₒᵣ)] :=
  least_proof_obstruction _ e
    (named_certificate_forces_cutoff A G e hdefeat htransport)

/-- The general switch theorem, with every computational/arithmetic input
visible as an actual PA derivation. -/
theorem switch_theorem [Entailment.Consistent Peano]
    (A B : ArithmeticSemisentence 1) (G : ArithmeticSemisentence 2)
    (hbase : Peano ⊢ ∃¹ B)
    (hfamily : Peano ⊢ familySolvable G)
    (hdefeat : Peano ⊢ familyDefeat G)
    (hno : Peano ⊢ baselineTransport A B)
    (hyes : Peano ⊢ familyTransport A G) :
    (Peano ⊢ ∃¹ A) ∧ ∀ e : Nat, Peano ⊬ A/[(↑e : ClosedTerm ℒₒᵣ)] :=
  ⟨pa_solver_exists A B G hbase hfamily hno hyes,
    no_named_certificate A G hdefeat hyes⟩

/-- Once the explicit PA family and transport obligations are supplied, the
completed arithmetic translations/witness rules give the claimed constructive
obstruction for the negative-translated matrix. No additional HA extraction
hypothesis is needed. The ordinary SAT/oracle checker still needs its own
HA-provable translation-equivalence to remove this translation. -/
theorem switch_constructive_consequences [Entailment.Consistent Peano]
    (A B : ArithmeticSemisentence 1) (G : ArithmeticSemisentence 2)
    (hbase : Peano ⊢ ∃¹ B)
    (hfamily : Peano ⊢ familySolvable G)
    (hdefeat : Peano ⊢ familyDefeat G)
    (hno : Peano ⊢ baselineTransport A B)
    (hyes : Peano ⊢ familyTransport A G) :
    (Peano ⊢ ∃¹ A) ∧
    (PNP.StandardRoot.Heyting ⊢ ∼∼(∃¹ Aᴺ)) ∧
    (PNP.StandardRoot.Heyting ⊬ ∃¹ Aᴺ) ∧
    (PNP.StandardRoot.Heyting ⊬ (∼∼(∃¹ Aᴺ) 🡒 ∃¹ Aᴺ)) := by
  obtain ⟨hpa, hnamed⟩ := switch_theorem A B G hbase hfamily hdefeat hno hyes
  have hnn := (PNP.NegativeCertificates.pa_existential_iff_heyting_double_negation A).mp hpa
  have hnot : PNP.StandardRoot.Heyting ⊬ ∃¹ Aᴺ := by
    intro h
    obtain ⟨e, he⟩ := (PNP.NegativeCertificates.negative_existential_iff_pa_certificate A).mp h
    exact hnamed e he
  exact ⟨hpa, hnn, hnot, PNP.ObjectLogic.not_stable hnn hnot⟩

end PNP.ConsistencySwitch
