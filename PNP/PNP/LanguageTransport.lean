import PNP.ConsistencySwitch
import Foundation.FirstOrder.Arithmetic.HFS.Seq

/-!
# Language-Extensionality Transport for Consistency Switches

Establishes inside Peano Arithmetic (`Peano`) that ordinary-language decider
certificates depend on a language only through its extensional membership
predicate, automatically discharging the `baselineTransport` and
`familyTransport` hypotheses of `PNP.ConsistencySwitch.switch_theorem`.

## Scope and modeling boundaries
- Both the evaluator relation `R : ArithmeticSemisentence 3` and the indexed
  language family `G : ArithmeticSemisentence 2` remain explicit parameters.
- All transport lemmas are pure first-order PA formula transformations proved
  via completeness; no induction over machine traces is needed here.
- `switched G` is an unbounded logical switch; `boundedSwitched G` restricts
  the least-proof trigger `p` by the coded sequence length `lhDef n x`, and
  agrees extensionally with `switched G` once `prefixCondition G` is proved in
  `Peano`.
-/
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

/-- Arithmetic certificate that candidate `w` decides language `A` under
evaluator relation `R(w, x, b)` (meaning successful Boolean output `b` within
its supplied clock). Both `1` and `0` require explicit success; timeout is not
rejection. -/
def certificate (R : ArithmeticSemisentence 3) (A : ArithmeticSemisentence 1) :
    ArithmeticSemisentence 1 :=
  “w. ∀ x, (!A x → !R w x 1) ∧ (¬!A x → !R w x 0)”

/-- Parameterized family certificate stating that candidate `w` decides the
`p`-th member language `G(p, ·)` under evaluator relation `R`. -/
def familyCertificate (R : ArithmeticSemisentence 3) (G : ArithmeticSemisentence 2) :
    ArithmeticSemisentence 2 :=
  “p w. ∀ x, (!G p x → !R w x 1) ∧ (¬!G p x → !R w x 0)”

/-- Sentence asserting extensional equality of two arithmetic languages `A` and
`B`. -/
def sameLanguage (A B : ArithmeticSemisentence 1) : ArithmeticSentence :=
  “∀ x, (!A x ↔ !B x)”

/-- Unary formula asserting that language `A` coincides extensionally with the
`p`-th member of family `G`. -/
def sameFamilyMember (A : ArithmeticSemisentence 1) (G : ArithmeticSemisentence 2) :
    ArithmeticSemisentence 1 := “p. ∀ x, (!A x ↔ !G p x)”

/-- The empty arithmetic language (`⊥`). -/
def emptyLanguage : ArithmeticSemisentence 1 := ⊥

/-- Extensional equality of `A` and `B` inside `Peano` implies equivalence of
their decider certificates `certificate R A` and `certificate R B` without
analyzing `R`. -/
theorem certificate_transport (R : ArithmeticSemisentence 3)
    (A B : ArithmeticSemisentence 1) :
    Peano ⊢ sameLanguage A B 🡒 “∀ w, (!(certificate R A) w ↔ !(certificate R B) w)” := by
  apply complete.{0} Peano _
  intro V _ _
  simp [Semiformula.eval_substs, Rew.q_subst, Function.comp_def, Matrix.fun_eq_vec_three, Matrix.fun_eq_vec_two, Matrix.constant_eq_singleton, models_iff, sameLanguage, certificate]
  intro he w
  simp only [he]

/-- Extensional equality between `A` and member `G(p, ·)` inside `Peano`
transports certificates between `certificate R A` and `familyCertificate R G p`. -/
theorem family_certificate_transport (R : ArithmeticSemisentence 3)
    (A : ArithmeticSemisentence 1) (G : ArithmeticSemisentence 2) :
    Peano ⊢ “∀ p, !(sameFamilyMember A G) p →
      ∀ w, (!(certificate R A) w ↔ !(familyCertificate R G) p w)” := by
  apply complete.{0} Peano _
  intro V _ _
  simp [Semiformula.eval_substs, Rew.q_subst, Function.comp_def, Matrix.fun_eq_vec_three, Matrix.fun_eq_vec_two, Matrix.constant_eq_singleton, models_iff, sameFamilyMember, certificate, familyCertificate]
  intro p he w
  simp only [he]

/-- Unbounded logical switched language: coincides with `G(p, ·)` when `p` is
the least `Peano` inconsistency proof and is empty otherwise. Isolates
extensional transport without claiming a primitive-recursive presentation. -/
noncomputable def switched (G : ArithmeticSemisentence 2) : ArithmeticSemisentence 1 :=
  “x. ∃ p, !leastProof.sigma p ∧ !G p x”

/-- Length-bounded switched language over Foundation-coded sequences (`lhDef n x`),
restricting the least-proof trigger search to `p ≤ n`. -/
noncomputable def boundedSwitched (G : ArithmeticSemisentence 2) : ArithmeticSemisentence 1 :=
  “x. ∃ n, !lhDef n x ∧ ∃ p ≤ n, !leastProof.sigma p ∧ !G p x”

/-- Sufficient family condition for `boundedSwitched G` to agree with
`switched G`: every accepted input `x` of `G(p, ·)` has coded sequence length
at least `p`. -/
def prefixCondition (G : ArithmeticSemisentence 2) : ArithmeticSentence :=
  “∀ p, ∀ x, !G p x → ∃ n, !lhDef n x ∧ p ≤ n”

/-- Assuming `∼someProof` (consistency of `Peano`), `switched G` equals
`emptyLanguage`. -/
theorem switched_empty (G : ArithmeticSemisentence 2) :
    Peano ⊢ ∼someProof 🡒 sameLanguage (switched G) emptyLanguage := by
  apply complete.{0} Peano _
  intro V _ _
  simp [Semiformula.eval_substs, Rew.q_subst, Function.comp_def, Matrix.fun_eq_vec_three, Matrix.fun_eq_vec_two, Matrix.constant_eq_singleton, models_iff, someProof, Provable, sameLanguage, switched, emptyLanguage, leastProof]
  intro h x p hp _
  exact False.elim (h p hp)

/-- Whenever `p` satisfies `leastProof.sigma p`, uniqueness of the least proof
makes `switched G` extensionally equal to member `G(p, ·)`. -/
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

/-- Under `Peano ⊢ prefixCondition G`, `boundedSwitched G` and `switched G` are
provably the same language in `Peano`. -/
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

/-- Discharges `ConsistencySwitch.baselineTransport` for `switched G` directly
in `Peano`. -/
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

/-- Discharges `ConsistencySwitch.familyTransport` for `switched G` directly in
`Peano`. -/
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

/-- Ordinary-language consistency switch: reduces the unprovable-witness
existence/non-instantiation pair for `switched G` to three computational PA
contracts (`hbase`, `hfamily`, `hdefeat`), discharging both transport premises
internally. -/
theorem ordinary_switch [Entailment.Consistent Peano]
    (R : ArithmeticSemisentence 3) (G : ArithmeticSemisentence 2)
    (hbase : Peano ⊢ ∃¹ certificate R emptyLanguage)
    (hfamily : Peano ⊢ PNP.ConsistencySwitch.familySolvable (familyCertificate R G))
    (hdefeat : Peano ⊢ PNP.ConsistencySwitch.familyDefeat (familyCertificate R G)) :
    (Peano ⊢ ∃¹ certificate R (switched G)) ∧
      ∀ w : Nat, Peano ⊬ (certificate R (switched G))/[(↑w : ClosedTerm ℒₒᵣ)] :=
  PNP.ConsistencySwitch.switch_theorem _ _ _ hbase hfamily hdefeat
    (baseline_certificate_transport R G) (family_switch_transport R G)

/-- Once `prefixCondition G` is proved in `Peano`, `boundedSwitched G` and
`switched G` share the exact same certified deciders inside `Peano`. -/
theorem bounded_certificate_equivalence (R : ArithmeticSemisentence 3)
    (G : ArithmeticSemisentence 2) (hprefix : Peano ⊢ prefixCondition G) :
    Peano ⊢ “∀ w, (!(certificate R (boundedSwitched G)) w ↔
      !(certificate R (switched G)) w)” :=
  Entailment.mdp (certificate_transport R (boundedSwitched G) (switched G))
    (bounded_switch_eq G hprefix)

/-- Discharges `ConsistencySwitch.baselineTransport` for `boundedSwitched G`
under `Peano ⊢ prefixCondition G`. -/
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

/-- Discharges `ConsistencySwitch.familyTransport` for `boundedSwitched G`
under `Peano ⊢ prefixCondition G`. -/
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

/-- Length-bounded ordinary-language consistency switch: consumes the three
computational PA contracts (`hbase`, `hfamily`, `hdefeat`) together with
`hprefix`, discharging both transport premises internally. -/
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
