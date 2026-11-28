import PNP.ConsistencySwitch
import Foundation.FirstOrder.Arithmetic.HFS.Seq

/-! Ordinary-language certification depends on the target only through its
membership specification. Its evaluator/clock remains unchanged under language
equality. These are actual PA formula transformations; no machine induction is
needed. The evaluator and uniform family contracts remain explicit parameters. -/
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace PNP.LanguageTransport
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open PNP.FiniteObstruction
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

@[simp] private theorem operator_numeral_val {V : Type*} [ORingStructure V]
    (n : Nat) (v : Fin 0 → V) :
    (Semiterm.Operator.numeral ℒₒᵣ n).val v = ORingStructure.numeral n := by
  have hv : v = ![] := funext (fun i => Fin.elim0 i)
  rw [hv]
  simp

/-- R(w,x,b) means successful Boolean output b of candidate w on x under
its supplied clock. Both answers require success; timeout is not rejection. -/
def certificate (R : ArithmeticSemisentence 3) (A : ArithmeticSemisentence 1) :
    ArithmeticSemisentence 1 :=
  “w. ∀ x, (!A x → !R w x 1) ∧ (¬!A x → !R w x 0)”

def familyCertificate (R : ArithmeticSemisentence 3) (G : ArithmeticSemisentence 2) :
    ArithmeticSemisentence 2 :=
  “p w. ∀ x, (!G p x → !R w x 1) ∧ (¬!G p x → !R w x 0)”

def sameLanguage (A B : ArithmeticSemisentence 1) : ArithmeticSentence :=
  “∀ x, (!A x ↔ !B x)”

def sameFamilyMember (A : ArithmeticSemisentence 1) (G : ArithmeticSemisentence 2) :
    ArithmeticSemisentence 1 := “p. ∀ x, (!A x ↔ !G p x)”

def emptyLanguage : ArithmeticSemisentence 1 := ⊥

/-- Extensional equivalence proved inside PA transports ordinary certificates
without any analysis of the evaluator's computations. -/
theorem certificate_transport (R : ArithmeticSemisentence 3)
    (A B : ArithmeticSemisentence 1) :
    Peano ⊢ sameLanguage A B 🡒 “∀ w, (!(certificate R A) w ↔ !(certificate R B) w)” := by
  apply complete.{0} Peano _
  intro V _ _
  simp [Semiformula.eval_substs, Rew.q_subst, Function.comp_def, Matrix.fun_eq_vec_three, Matrix.fun_eq_vec_two, Matrix.constant_eq_singleton, models_iff, sameLanguage, certificate]
  intro he w
  simp only [he]

theorem family_certificate_transport (R : ArithmeticSemisentence 3)
    (A : ArithmeticSemisentence 1) (G : ArithmeticSemisentence 2) :
    Peano ⊢ “∀ p, !(sameFamilyMember A G) p →
      ∀ w, (!(certificate R A) w ↔ !(familyCertificate R G) p w)” := by
  apply complete.{0} Peano _
  intro V _ _
  simp [Semiformula.eval_substs, Rew.q_subst, Function.comp_def, Matrix.fun_eq_vec_three, Matrix.fun_eq_vec_two, Matrix.constant_eq_singleton, models_iff, sameFamilyMember, certificate, familyCertificate]
  intro p he w
  simp only [he]

/-- The logical switch. This unbounded formula is used to isolate transport;
no primitive-recursive presentation is claimed for it. -/
noncomputable def switched (G : ArithmeticSemisentence 2) : ArithmeticSemisentence 1 :=
  “x. ∃ p, !leastProof.sigma p ∧ !G p x”

/-- An explicitly length-bounded switch over Foundation-coded input sequences.
The actual machine's word encoding must later be connected to this length. -/
noncomputable def boundedSwitched (G : ArithmeticSemisentence 2) : ArithmeticSemisentence 1 :=
  “x. ∃ n, !lhDef n x ∧ ∃ p ≤ n, !leastProof.sigma p ∧ !G p x”

/-- The only extra family condition needed for the bounded presentation is
that accepted words are long enough to contain the least-proof trigger. -/
def prefixCondition (G : ArithmeticSemisentence 2) : ArithmeticSentence :=
  “∀ p, ∀ x, !G p x → ∃ n, !lhDef n x ∧ p ≤ n”

theorem switched_empty (G : ArithmeticSemisentence 2) :
    Peano ⊢ ∼someProof 🡒 sameLanguage (switched G) emptyLanguage := by
  apply complete.{0} Peano _
  intro V _ _
  simp [Semiformula.eval_substs, Rew.q_subst, Function.comp_def, Matrix.fun_eq_vec_three, Matrix.fun_eq_vec_two, Matrix.constant_eq_singleton, models_iff, someProof, Provable, sameLanguage, switched, emptyLanguage, leastProof]
  intro h x p hp _
  exact False.elim (h p hp)

theorem switched_family (G : ArithmeticSemisentence 2) :
    Peano ⊢ “∀ p, !leastProof.sigma p → !(sameFamilyMember (switched G) G) p” := by
  apply complete.{0} Peano _
  intro V _ _
  have hu := Theory.Proof.sound leastProof_unique (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  simp [Semiformula.eval_substs, Rew.q_subst, Function.comp_def, Matrix.fun_eq_vec_three, Matrix.fun_eq_vec_two, Matrix.constant_eq_singleton, models_iff, sameFamilyMember, switched, leastProof] at hu ⊢
  intro p hp hmin x
  constructor
  · rintro ⟨q, ⟨hq, hqmin⟩, hg⟩
    have he : q = p := hu q p hq hqmin hp hmin
    simpa [he] using hg
  · intro hg
    exact ⟨p, ⟨hp, hmin⟩, hg⟩

theorem bounded_switch_eq (G : ArithmeticSemisentence 2)
    (hprefix : Peano ⊢ prefixCondition G) :
    Peano ⊢ sameLanguage (boundedSwitched G) (switched G) := by
  apply complete.{0} Peano _
  intro V _ _
  have hp := Theory.Proof.sound hprefix (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  simp [Semiformula.eval_substs, Rew.q_subst, Function.comp_def, Matrix.fun_eq_vec_three, Matrix.fun_eq_vec_two, Matrix.constant_eq_singleton, models_iff, prefixCondition] at hp
  simp [Semiformula.eval_substs, Rew.q_subst, Function.comp_def, Matrix.fun_eq_vec_three, Matrix.fun_eq_vec_two, Matrix.constant_eq_singleton, models_iff, sameLanguage, boundedSwitched, switched]
  intro x
  constructor
  · rintro ⟨p, _, hleast, hg⟩
    exact ⟨p, hleast, hg⟩
  · rintro ⟨p, hleast, hg⟩
    exact ⟨p, hp p x hg, hleast, hg⟩

/-- Both generic switch transport premises are now supplied by actual logic.
The solver/evaluator/family hypotheses are not filled by an abstract interface. -/
theorem baseline_certificate_transport (R : ArithmeticSemisentence 3)
    (G : ArithmeticSemisentence 2) :
    Peano ⊢ PNP.ConsistencySwitch.baselineTransport
      (certificate R (switched G)) (certificate R emptyLanguage) := by
  apply complete.{0} Peano _
  intro V _ _
  have he := Theory.Proof.sound (switched_empty G) (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  have ht := Theory.Proof.sound (certificate_transport R (switched G) emptyLanguage)
    (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  simp [models_iff, PNP.ConsistencySwitch.baselineTransport,
    Semiformula.eval_substs, Matrix.constant_eq_singleton] at he ht ⊢
  exact fun h => ht (he h)

theorem family_switch_transport (R : ArithmeticSemisentence 3)
    (G : ArithmeticSemisentence 2) :
    Peano ⊢ PNP.ConsistencySwitch.familyTransport
      (certificate R (switched G)) (familyCertificate R G) := by
  apply complete.{0} Peano _
  intro V _ _
  have he := Theory.Proof.sound (switched_family G) (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  have ht := Theory.Proof.sound (family_certificate_transport R (switched G) G)
    (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  simp [Semiformula.eval_substs, Rew.q_subst, Function.comp_def, Matrix.fun_eq_vec_three, Matrix.fun_eq_vec_two, Matrix.constant_eq_singleton, models_iff, PNP.ConsistencySwitch.familyTransport] at he ht ⊢
  intro p hp w
  exact ht p (he p hp) w

/-- The ordinary-language switch is reduced to three computational PA
contracts: baseline solvability, uniform family solvability, uniform defeat.
It no longer takes certificate transport as a caller-supplied premise. -/
theorem ordinary_switch [Entailment.Consistent Peano]
    (R : ArithmeticSemisentence 3) (G : ArithmeticSemisentence 2)
    (hbase : Peano ⊢ ∃¹ certificate R emptyLanguage)
    (hfamily : Peano ⊢ PNP.ConsistencySwitch.familySolvable (familyCertificate R G))
    (hdefeat : Peano ⊢ PNP.ConsistencySwitch.familyDefeat (familyCertificate R G)) :
    (Peano ⊢ ∃¹ certificate R (switched G)) ∧
      ∀ w : Nat, Peano ⊬ (certificate R (switched G))/[(↑w : ClosedTerm ℒₒᵣ)] :=
  PNP.ConsistencySwitch.switch_theorem _ _ _ hbase hfamily hdefeat
    (baseline_certificate_transport R G) (family_switch_transport R G)

/-- The length-bounded presentation has the same certificate once the
internal accepted-word length condition has been proved. -/
theorem bounded_certificate_equivalence (R : ArithmeticSemisentence 3)
    (G : ArithmeticSemisentence 2) (hprefix : Peano ⊢ prefixCondition G) :
    Peano ⊢ “∀ w, (!(certificate R (boundedSwitched G)) w ↔
      !(certificate R (switched G)) w)” :=
  Entailment.mdp (certificate_transport R (boundedSwitched G) (switched G))
    (bounded_switch_eq G hprefix)

theorem bounded_baseline_transport (R : ArithmeticSemisentence 3)
    (G : ArithmeticSemisentence 2) (hprefix : Peano ⊢ prefixCondition G) :
    Peano ⊢ PNP.ConsistencySwitch.baselineTransport
      (certificate R (boundedSwitched G)) (certificate R emptyLanguage) := by
  apply complete.{0} Peano _
  intro V _ _
  have hb := Theory.Proof.sound (baseline_certificate_transport R G)
    (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  have he := Theory.Proof.sound (bounded_certificate_equivalence R G hprefix)
    (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  simp [models_iff, PNP.ConsistencySwitch.baselineTransport,
    Semiformula.eval_substs, Matrix.constant_eq_singleton] at hb he ⊢
  exact fun hn w => (he w).trans (hb hn w)

theorem bounded_family_transport (R : ArithmeticSemisentence 3)
    (G : ArithmeticSemisentence 2) (hprefix : Peano ⊢ prefixCondition G) :
    Peano ⊢ PNP.ConsistencySwitch.familyTransport
      (certificate R (boundedSwitched G)) (familyCertificate R G) := by
  apply complete.{0} Peano _
  intro V _ _
  have hf := Theory.Proof.sound (family_switch_transport R G)
    (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  have he := Theory.Proof.sound (bounded_certificate_equivalence R G hprefix)
    (inferInstance : V↓[ℒₒᵣ] ⊧* Peano)
  simp [models_iff, PNP.ConsistencySwitch.familyTransport,
    Semiformula.eval_substs, Matrix.constant_eq_singleton] at hf he ⊢
  intro p hp w
  exact (he w).trans (hf p hp w)

/-- The bounded ordinary-language switch consumes the three computational
contracts and an internal prefix theorem. It assumes neither transport premise. -/
theorem bounded_ordinary_switch [Entailment.Consistent Peano]
    (R : ArithmeticSemisentence 3) (G : ArithmeticSemisentence 2)
    (hbase : Peano ⊢ ∃¹ certificate R emptyLanguage)
    (hfamily : Peano ⊢ PNP.ConsistencySwitch.familySolvable (familyCertificate R G))
    (hdefeat : Peano ⊢ PNP.ConsistencySwitch.familyDefeat (familyCertificate R G))
    (hprefix : Peano ⊢ prefixCondition G) :
    (Peano ⊢ ∃¹ certificate R (boundedSwitched G)) ∧
      ∀ w : Nat, Peano ⊬ (certificate R (boundedSwitched G))/[(↑w : ClosedTerm ℒₒᵣ)] :=
  PNP.ConsistencySwitch.switch_theorem _ _ _ hbase hfamily hdefeat
    (bounded_baseline_transport R G hprefix) (bounded_family_transport R G hprefix)

end PNP.LanguageTransport
