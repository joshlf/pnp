import PNP.ConsistencySwitch
import PNP.BoundedTranslation
import PNP.ExistentialClockErasure
import PNP.HeytingKleeneSlash
import PNP.WitnessBoundedSwitch

/-!
# Abstract Behavioral Consistency-Switch Metatheorems and Interface Isolation

This module abstracts the consistency-switched counterexample pattern away from
any particular complexity-theoretic encoding, establishing four reusable
metatheoretic layers over `𝗜𝚺₁`, `Peano`, `Heyting`, and `OpenHeyting`:

1. **Hierarchy bridges (§0):** Maps `Bounded` and `PrenexBounded` formulas into
   the `ℬ[<, ℒₒᵣ]` arithmetic hierarchy (`𝚺ᴬ₁`, `𝚷ᴬ₁`).
2. **Parametric `SpecQ1`–`SpecQ4` taxonomy (§1):** Formulates classical-to-intuitionistic
   transfer (`SpecQ1`), Heyting double-negation stability (`SpecQ2`), truth-to-named-PA
   certification (`SpecQ3`), and same-program conditional certification (`SpecQ4`)
   for any `PrenexBounded` predicate `Cert`, together with general equivalences
   linking Markov stability to conditional/unconditional `Peano` certificates and
   `Peano` refutation.
3. **Abstract behavioral switch bundles (§2):** Packages the minimal `𝗜𝚺₁`
   hypotheses (`BehavioralSwitchData` for `PrenexBounded` certificates and
   `RawBehavioralSwitchData` for raw existential-clock `rawCert M` predicates)
   needed to derive classical `𝗜𝚺₁` / `Peano` existence, intuitionistic
   double-negated existence, and—under `Consistent Peano`—simultaneous failure
   of named certification and `SpecQ1`–`SpecQ4`.
4. **Opaque-dependency safety trap vs. positive interface isolation (§3):**
   Demonstrates the extensional-vs-internal equality obstruction on a pure `𝚷ᴬ₁`
   pair `(depA, depB)` with no complexity machinery (`opaque_dependency_safety_trap`),
   and contrasts it with the positive interface-isolation principle: parametric
   verification of a client against an abstract contract `MeetsSpec` transports
   cleanly whenever `T ⊢ MeetsSpec A` (`interface_isolation_transport`,
   `interface_isolation_constructive`, `relational_interface_isolation`).

**Scope boundary.** Positive derivability results in `𝗜𝚺₁`, `Peano`, `Heyting`,
and `OpenHeyting` do not assume `Consistent Peano`; unprovability and
refutation conclusions explicitly take `Entailment.Consistent Peano`.
-/

namespace PNP.AbstractBehavioralSwitch

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.BoundedTranslation PNP.ExistentialClockErasure PNP.HeytingKleeneSlash
open PNP.StandardRoot PNP.ReadingTranslation PNP.ConsistencySwitch PNP.FiniteObstruction
open PNP.WitnessBoundedTrigger (hit_implies_proof)
open PNP.WitnessBoundedSwitch (leastHitDef leastHitDef_eval exists_leastHit)
open PNP.LJPropositional
open Entailment (mdp implyK C_id C_of_E_mp ENN_of_E iff_of_E)
open Entailment.WeakerThan (pbl)

/-! ### 0. Hierarchy Bridges & O(1) Constructive Erasure Helpers -/

/-- Every `Bounded` (`Δ₀`) arithmetic semisentence belongs to `ℬ[<, ℒₒᵣ].Hierarchy Γ s`
for any polarity `Γ` and level `s`. -/
theorem bounded_is_hierarchy {n : Nat} {S : ArithmeticSemisentence n}
    (Γ : Polarity) (s : Nat) (h0 : Bounded S) : ℬ[<, ℒₒᵣ].Hierarchy Γ s S := by
  induction h0 with
  | matrix h => exact Bounding.Hierarchy.of_open h
  | and _ _ i1 i2 => exact i1.and i2 | or _ _ i1 i2 => exact i1.or i2
  | ball _ ih => simp [Semiformula.ballLT, ih] | bex _ ih => simp [Semiformula.bexsLT, ih]

/-- Every `Bounded` arithmetic semisentence is `𝚺ᴬ₁`. -/
theorem bounded_is_sigma1 {n : Nat} {S : ArithmeticSemisentence n} (h0 : Bounded S) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 S := bounded_is_hierarchy 𝚺 1 h0

/-- Every `PrenexBounded` (`∀* Δ₀`) arithmetic semisentence is `𝚷ᴬ₁`. -/
theorem prenexBounded_is_pi1 {n : Nat} {S : ArithmeticSemisentence n} (h : PrenexBounded S) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚷 1 S := by
  induction h with | matrix h0 => exact bounded_is_hierarchy 𝚷 1 h0 | universal _ ih => exact ih.all

private theorem pa_sound_nat {φ : ArithmeticSentence} (h : Peano ⊢ φ) : φ.Evalb (M := Nat) ![] := by
  simpa [models_iff, Semiformula.Evalb] using Theory.Proof.sound h (inferInstance : Nat↓[ℒₒᵣ] ⊧* Peano)

private theorem heyting_doubleNeg_erasure (Cert : ArithmeticSemisentence 1)
    (hCert : PrenexBounded Cert) (hpa : Peano ⊢ ∃¹ Cert) : Heyting ⊢ ∼∼(∃¹ intuitionisticReading Cert) := by
  have her : PNP.OpenInduction.H ⊢ (((∃¹ Certᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) 🡘
      ((∃¹ intuitionisticReading Cert : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ)) := by
    simpa only [LogicalConnective.HomClass.map_iff] using
      OpenTheory.ofTheory (T := PNP.OpenInduction.H) (heyting_existential_erasure Cert hCert)
  exact OpenTheory.toTheory (T := PNP.OpenInduction.H) (by
    simpa only [LogicalConnective.HomClass.map_neg] using (iff_of_E (ENN_of_E (ENN_of_E her))).mp (by
      simpa only [LogicalConnective.HomClass.map_neg] using OpenTheory.ofTheory (T := PNP.OpenInduction.H)
        ((PNP.NegativeCertificates.pa_existential_iff_heyting_double_negation Cert).mp hpa)))

/-! ### 1. Parametric `SpecQ1`–`SpecQ4` Taxonomy & General Equivalences -/

/-- Parametric classical-to-intuitionistic transfer (`SpecQ1`): `Peano ⊢ ∃¹ Cert`
implies `Heyting ⊢ ∃¹ intuitionisticReading Cert`. -/
def SpecQ1 (Cert : ArithmeticSemisentence 1) : Prop :=
  (Peano ⊢ ∃¹ Cert) → (Heyting ⊢ ∃¹ intuitionisticReading Cert)
/-- Parametric Heyting double-negation stability (`SpecQ2`, Markov's principle
for `∃¹ intuitionisticReading Cert`). -/
def SpecQ2 (Cert : ArithmeticSemisentence 1) : Prop :=
  Heyting ⊢ (∼∼(∃¹ intuitionisticReading Cert) 🡒 ∃¹ intuitionisticReading Cert)
/-- Parametric truth-to-named-certificate principle (`SpecQ3`): standard-model
truth of `∃¹ Cert` yields a standard witness `w : Nat` certified in `Peano`. -/
def SpecQ3 (Cert : ArithmeticSemisentence 1) : Prop :=
  (∃¹ Cert).Evalb (M := Nat) ![] → ∃ w : Nat, Peano ⊢ Cert/[↑w]
/-- Parametric same-program optimality principle (`SpecQ4`): a single standard
`U : Nat` provably satisfies `FuncCorrect` unconditionally and `Psi`
conditionally on `∃¹ Cert`. -/
def SpecQ4 (Cert FuncCorrect Psi : ArithmeticSemisentence 1) : Prop :=
  ∃ U : Nat, (Peano ⊢ FuncCorrect/[↑U]) ∧ (Peano ⊢ ((∃¹ Cert) 🡒 Psi/[↑U]))

/-- `SpecQ1 Cert` is equivalent to its `OpenHeyting` formulation. -/
theorem specQ1_iff_openHeyting (Cert : ArithmeticSemisentence 1) :
    SpecQ1 Cert ↔ ((Peano ⊢ ∃¹ Cert) → (OpenHeyting ⊢ ∃¹ intuitionisticReading Cert)) :=
  imp_congr_right fun _ => (openHeyting_provable_iff _).symm
/-- For any `PrenexBounded` `Cert`, `SpecQ1 Cert` is equivalent to extracting a
standard `Peano`-certified witness `w : Nat` from `Peano ⊢ ∃¹ Cert`. -/
theorem specQ1_iff_pa_cert (Cert : ArithmeticSemisentence 1) (hCert : PrenexBounded Cert) :
    SpecQ1 Cert ↔ ((Peano ⊢ ∃¹ Cert) → ∃ w : Nat, Peano ⊢ Cert/[↑w]) :=
  imp_congr_right fun _ => existential_iff_pa_certificate Cert hCert
/-- When `Peano ⊢ ∃¹ Cert` is already known for a `PrenexBounded` `Cert`,
`SpecQ1 Cert` holds iff some standard `w : Nat` satisfies `Peano ⊢ Cert/[↑w]`. -/
theorem specQ1_iff_exists_pa_cert (Cert : ArithmeticSemisentence 1) (hCert : PrenexBounded Cert)
    (hpa : Peano ⊢ ∃¹ Cert) : SpecQ1 Cert ↔ ∃ w : Nat, Peano ⊢ Cert/[↑w] :=
  ⟨fun h => (existential_iff_pa_certificate Cert hCert).mp (h hpa),
   fun h _ => (existential_iff_pa_certificate Cert hCert).mpr h⟩
/-- Markov stability characterization: `SpecQ2 Cert` holds iff a single standard
`w : Nat` is provably certified in `Peano` conditionally on `∃¹ Cert`. -/
theorem specQ2_iff_conditional_pa_cert (Cert : ArithmeticSemisentence 1) (hCert : PrenexBounded Cert) :
    SpecQ2 Cert ↔ ∃ w : Nat, Peano ⊢ ((∃¹ Cert) 🡒 Cert/[↑w]) :=
  stability_iff_conditional_pa_certificate Cert hCert
/-- Under standard-model falsity `¬(∃¹ Cert).Evalb ![]`, Markov stability
`SpecQ2 Cert` is equivalent to `Peano ⊢ ∼(∃¹ Cert)`. -/
theorem specQ2_of_false_iff_pa_refutes (Cert : ArithmeticSemisentence 1) (hCert : PrenexBounded Cert)
    (hfalse : ¬(∃¹ Cert).Evalb (M := Nat) ![]) : SpecQ2 Cert ↔ (Peano ⊢ ∼(∃¹ Cert)) :=
  (stability_provability_erasure Cert hCert).symm.trans
    (PNP.NegativeCertificates.false_pi_one_stability_iff_pa_refutation Cert (prenexBounded_is_pi1 hCert) hfalse)
/-- Under `Peano ⊢ ∃¹ Cert`, Markov stability `SpecQ2 Cert` is equivalent to
existence of a standard `w : Nat` with `Peano ⊢ Cert/[↑w]`. -/
theorem specQ2_of_pa_exists_iff_pa_cert (Cert : ArithmeticSemisentence 1) (hCert : PrenexBounded Cert)
    (hpa : Peano ⊢ ∃¹ Cert) : SpecQ2 Cert ↔ ∃ w : Nat, Peano ⊢ Cert/[↑w] :=
  (stability_provability_erasure Cert hCert).symm.trans
    (PNP.NegativeCertificates.negative_existential_stability_iff_certificate Cert hpa)
/-- `SpecQ2 Cert` implies `SpecQ1 Cert` for every `PrenexBounded` `Cert`. -/
theorem specQ2_imp_specQ1 (Cert : ArithmeticSemisentence 1) (hCert : PrenexBounded Cert) :
    SpecQ2 Cert → SpecQ1 Cert :=
  fun h2 hpa => (existential_iff_pa_certificate Cert hCert).mpr ((specQ2_of_pa_exists_iff_pa_cert Cert hCert hpa).mp h2)
/-- `SpecQ3 Cert` implies `SpecQ1 Cert` for every `PrenexBounded` `Cert` (via
soundness of `Peano` in `Nat`). -/
theorem specQ3_imp_specQ1 (Cert : ArithmeticSemisentence 1) (hCert : PrenexBounded Cert) :
    SpecQ3 Cert → SpecQ1 Cert :=
  fun h3 hpa => (existential_iff_pa_certificate Cert hCert).mpr (h3 (pa_sound_nat hpa))
/-- When `∃¹ Cert` is true in `Nat`, `SpecQ3 Cert` implies `SpecQ2 Cert`. -/
theorem specQ3_of_true_imp_specQ2 (Cert : ArithmeticSemisentence 1) (hCert : PrenexBounded Cert)
    (htrue : (∃¹ Cert).Evalb (M := Nat) ![]) (h3 : SpecQ3 Cert) : SpecQ2 Cert :=
  let ⟨w, hw⟩ := h3 htrue; (specQ2_iff_conditional_pa_cert Cert hCert).mpr ⟨w, mdp implyK hw⟩
/-- Refute `SpecQ3 Cert` from any standard-model witness `w₀` when no standard
`w : Nat` is provably certified in `Peano`. -/
theorem not_specQ3_of_witness (Cert : ArithmeticSemisentence 1) {w₀ : Nat}
    (hw : Cert.Evalb (M := Nat) ![w₀]) (hno : ∀ w : Nat, Peano ⊬ Cert/[↑w]) : ¬SpecQ3 Cert := fun h3 =>
  let ⟨w, hpw⟩ := h3 (by simpa [Semiformula.Evalb] using (⟨w₀, hw⟩ : ∃ x : Nat, Cert.Evalb ![x])); hno w hpw
/-- Combine `SpecQ4` with `Peano ⊢ ∃¹ Cert` by modus ponens to obtain a standard
`U : Nat` provably satisfying both `FuncCorrect/[↑U]` and `Psi/[↑U]`. -/
theorem specQ4_and_pa_exists_imp_psi (Cert FuncCorrect Psi : ArithmeticSemisentence 1)
    (hq4 : SpecQ4 Cert FuncCorrect Psi) (hpa : Peano ⊢ ∃¹ Cert) :
    ∃ U : Nat, (Peano ⊢ FuncCorrect/[↑U]) ∧ (Peano ⊢ Psi/[↑U]) :=
  let ⟨U, hc, hcond⟩ := hq4; ⟨U, hc, mdp hcond hpa⟩
/-- Refute `SpecQ4 Cert FuncCorrect Poly` whenever `Peano ⊢ ∃¹ Cert`,
`FuncCorrect ∧ Poly` bridges to `RawPsi` in `Peano`, and no standard `U : Nat`
satisfies `Peano ⊢ RawPsi/[↑U]`. -/
theorem not_specQ4_of_no_named_bridge (Cert FuncCorrect Poly RawPsi : ArithmeticSemisentence 1)
    (hpa : Peano ⊢ ∃¹ Cert) (hbridge : ∀ U : Nat, Peano ⊢ FuncCorrect/[↑U] 🡒 Poly/[↑U] 🡒 RawPsi/[↑U])
    (hno : ∀ U : Nat, Peano ⊬ RawPsi/[↑U]) : ¬SpecQ4 Cert FuncCorrect Poly :=
  fun hq4 => let ⟨U, hc, hp⟩ := specQ4_and_pa_exists_imp_psi Cert FuncCorrect Poly hq4 hpa
    hno U (mdp (mdp (hbridge U) hc) hp)

/-! ### 2. Unified `BehavioralSwitchData` & `RawBehavioralSwitchData` Over `𝗜𝚺₁` and `Peano` -/

/-- `𝗜𝚺₁`-level existential switch theorem: using `𝚺ᴬ₁` least-number induction
to select the least contradiction proof when one exists, `𝗜𝚺₁` proves `∃¹ A`
from baseline solvability (`∃¹ B`), family solvability (`familySolvable G`),
and the two transport laws (`baselineTransport A B`, `familyTransport A G`). -/
theorem isigma1_solver_exists (A B : ArithmeticSemisentence 1) (G : ArithmeticSemisentence 2)
    (hbase : 𝗜𝚺₁ ⊢ ∃¹ B) (hfamily : 𝗜𝚺₁ ⊢ familySolvable G)
    (hno : 𝗜𝚺₁ ⊢ baselineTransport A B) (hyes : 𝗜𝚺₁ ⊢ familyTransport A G) : 𝗜𝚺₁ ⊢ ∃¹ A := by
  apply complete.{0} 𝗜𝚺₁ _; intro V _ _
  have snd {φ} (h : 𝗜𝚺₁ ⊢ φ) := Theory.Proof.sound h (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁)
  have hb := snd hbase; have hf := snd hfamily; have hn := snd hno; have hy := snd hyes
  simp only [models_iff, Semiformula.eval_ex] at hb ⊢; simp [models_iff, familySolvable] at hf
  simp [models_iff, baselineTransport, someProof_eval] at hn; simp [models_iff, familyTransport, leastProof] at hy
  by_cases h : ∃ p : V, Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : V)
  · obtain ⟨q, hq⟩ := h
    obtain ⟨p, hp, hmin⟩ := InductionOnHierarchy.least_number_sigma 𝚺 1
      (P := fun r : V => Proof Peano r (⌜(⊥ : ArithmeticSentence)⌝ : V)) (by definability) hq
    obtain ⟨e, he⟩ := hf p; exact ⟨e, (hy p hp hmin e).mpr he⟩
  · obtain ⟨e, he⟩ := hb; exact ⟨e, (hn (fun q hq => h ⟨q, hq⟩) e).mpr he⟩

/-- `𝗜𝚺₁`-level cutoff forcing: if every stage `p > e` defeats candidate `e`
(`familyDefeat G`) and `A` transports to `G` at the least proof (`familyTransport A G`),
then `𝗜𝚺₁ ⊢ A/[↑e] 🡒 firstProofAtMost e`. -/
theorem isigma1_named_forces_cutoff (A : ArithmeticSemisentence 1) (G : ArithmeticSemisentence 2) (e : Nat)
    (hdefeat : 𝗜𝚺₁ ⊢ familyDefeat G) (htransport : 𝗜𝚺₁ ⊢ familyTransport A G) :
    𝗜𝚺₁ ⊢ A/[↑e] 🡒 firstProofAtMost e := by
  apply complete.{0} 𝗜𝚺₁ _; intro V _ _
  have hd := Theory.Proof.sound hdefeat (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁)
  have ht := Theory.Proof.sound htransport (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁)
  simp [models_iff, familyDefeat] at hd; simp [models_iff, familyTransport] at ht
  simp [models_iff, firstProofAtMost, numeral_eq_natCast]
  intro ha p hp; by_contra h; exact hd p (e : V) (lt_of_not_ge h) ((ht p hp (e : V)).mp ha)

/-- Abstract `Peano`-level switch metatheorem for any `PrenexBounded` predicate
`Cert`: derives classical existence, double-negated intuitionistic existence
(across `OpenInduction.H`, `OpenHeyting`, `Heyting`), and—assuming
`Consistent Peano`—unprovability of every named instance `Cert/[↑e]` plus
simultaneous refutation of `SpecQ1`, `SpecQ2`, and `SpecQ3`. -/
theorem abstract_prenex_switch
    (Cert Base : ArithmeticSemisentence 1) (Stage : ArithmeticSemisentence 2) (hCert : PrenexBounded Cert)
    (hbase : Peano ⊢ ∃¹ Base) (hfam : Peano ⊢ familySolvable Stage) (hdef : Peano ⊢ familyDefeat Stage)
    (hno : Peano ⊢ baselineTransport Cert Base) (hyes : Peano ⊢ familyTransport Cert Stage) :
    (Peano ⊢ ∃¹ Cert) ∧
    (PNP.OpenInduction.H ⊢ ((∼∼(∃¹ intuitionisticReading Cert) : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ)) ∧
    (OpenHeyting ⊢ ∼∼(∃¹ intuitionisticReading Cert)) ∧ (Heyting ⊢ ∼∼(∃¹ intuitionisticReading Cert)) ∧
    (Entailment.Consistent Peano →
      (∀ e : Nat, Peano ⊬ Cert/[↑e]) ∧ (OpenHeyting ⊬ ∃¹ intuitionisticReading Cert) ∧
      (Heyting ⊬ (∼∼(∃¹ intuitionisticReading Cert) 🡒 ∃¹ intuitionisticReading Cert)) ∧
      ¬SpecQ1 Cert ∧ ¬SpecQ2 Cert ∧ ¬SpecQ3 Cert) := by
  have hpa := pa_solver_exists Cert Base Stage hbase hfam hno hyes
  have hnn := heyting_doubleNeg_erasure Cert hCert hpa
  refine ⟨hpa, (openTheory_provable_iff _).mpr hnn, (openHeyting_provable_iff _).mpr hnn, hnn, fun hcon => ?_⟩
  have : Entailment.Consistent Peano := hcon; have hno_named := no_named_certificate Cert Stage hdef hyes
  have hnot_hey : Heyting ⊬ ∃¹ intuitionisticReading Cert := fun hh =>
    let ⟨e, he⟩ := (existential_iff_pa_certificate Cert hCert).mp hh; hno_named e he
  have hnot_q1 : ¬SpecQ1 Cert := fun hq1 => hnot_hey (hq1 hpa)
  have hnot_q2 : ¬SpecQ2 Cert := PNP.ObjectLogic.not_stable hnn hnot_hey
  exact ⟨hno_named, mt (openHeyting_provable_iff _).mp hnot_hey,
    hnot_q2, hnot_q1, hnot_q2, mt (specQ3_imp_specQ1 Cert hCert) hnot_q1⟩

/-- Packaged `𝗜𝚺₁` consistency-switch data for a `PrenexBounded` certificate
formula `Cert` backed by a baseline formula `Base` and diagonalizing family
`Stage`. -/
structure BehavioralSwitchData where
  Cert : ArithmeticSemisentence 1
  Base : ArithmeticSemisentence 1
  Stage : ArithmeticSemisentence 2
  hCert : PrenexBounded Cert
  hbase : 𝗜𝚺₁ ⊢ ∃¹ Base
  hfam : 𝗜𝚺₁ ⊢ familySolvable Stage
  hdef : 𝗜𝚺₁ ⊢ familyDefeat Stage
  hno : 𝗜𝚺₁ ⊢ baselineTransport Cert Base
  hyes : 𝗜𝚺₁ ⊢ familyTransport Cert Stage

/-- Simultaneous classical existence (`𝗜𝚺₁`, `Peano`), double-negated
intuitionistic existence, and—under `Consistent Peano`—refutation of named
certification and `SpecQ1`–`SpecQ3` for any `BehavioralSwitchData`. -/
theorem BehavioralSwitchData.simultaneous_refutation (D : BehavioralSwitchData) :
    (𝗜𝚺₁ ⊢ ∃¹ D.Cert) ∧ (Peano ⊢ ∃¹ D.Cert) ∧
    (PNP.OpenInduction.H ⊢ ((∼∼(∃¹ intuitionisticReading D.Cert) : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ)) ∧
    (OpenHeyting ⊢ ∼∼(∃¹ intuitionisticReading D.Cert)) ∧ (Heyting ⊢ ∼∼(∃¹ intuitionisticReading D.Cert)) ∧
    (Entailment.Consistent Peano →
      (∀ e : Nat, Peano ⊬ D.Cert/[↑e]) ∧ (OpenHeyting ⊬ ∃¹ intuitionisticReading D.Cert) ∧
      (Heyting ⊬ (∼∼(∃¹ intuitionisticReading D.Cert) 🡒 ∃¹ intuitionisticReading D.Cert)) ∧
      ¬SpecQ1 D.Cert ∧ ¬SpecQ2 D.Cert ∧ ¬SpecQ3 D.Cert) :=
  ⟨isigma1_solver_exists D.Cert D.Base D.Stage D.hbase D.hfam D.hno D.hyes,
   abstract_prenex_switch D.Cert D.Base D.Stage D.hCert (pbl D.hbase) (pbl D.hfam) (pbl D.hdef) (pbl D.hno) (pbl D.hyes)⟩

/-- Packaged `𝗜𝚺₁` consistency-switch data for a raw-program existential-clock
certificate `rawCert M` (where `M : ArithmeticSemisentence 3` is `PrenexBounded`
in `(k, c, e)`). -/
structure RawBehavioralSwitchData where
  M : ArithmeticSemisentence 3
  Base : ArithmeticSemisentence 1
  Stage : ArithmeticSemisentence 2
  hM : PrenexBounded M
  hbase : 𝗜𝚺₁ ⊢ ∃¹ Base
  hfam : 𝗜𝚺₁ ⊢ familySolvable Stage
  hdef : 𝗜𝚺₁ ⊢ familyDefeat Stage
  hno : 𝗜𝚺₁ ⊢ baselineTransport (rawCert M) Base
  hyes : 𝗜𝚺₁ ⊢ familyTransport (rawCert M) Stage

/-- Shorthand for the raw-program existential-clock predicate `rawCert D.M`. -/
abbrev RawBehavioralSwitchData.Psi (D : RawBehavioralSwitchData) : ArithmeticSemisentence 1 := rawCert D.M

/-- Refutation of `SpecQ4 Cert FuncCorrect Poly` from any `RawBehavioralSwitchData`
together with a `Peano` bridge from `FuncCorrect ∧ Poly` to `D.Psi`. -/
theorem RawBehavioralSwitchData.not_specQ4 (D : RawBehavioralSwitchData) [Entailment.Consistent Peano]
    (Cert FuncCorrect Poly : ArithmeticSemisentence 1) (hpa : Peano ⊢ ∃¹ Cert)
    (hbridge : ∀ U : Nat, Peano ⊢ FuncCorrect/[↑U] 🡒 Poly/[↑U] 🡒 D.Psi/[↑U]) :
    ¬SpecQ4 Cert FuncCorrect Poly :=
  not_specQ4_of_no_named_bridge Cert FuncCorrect Poly D.Psi hpa hbridge
    (no_named_certificate D.Psi D.Stage (pbl D.hdef) (pbl D.hyes))

/-- Simultaneous classical existence (`𝗜𝚺₁`, `Peano`), double-negated
intuitionistic existence, and—under `Consistent Peano`—refutation of named
program/clock certification and `SpecQ1`–`SpecQ4` for any `RawBehavioralSwitchData`. -/
theorem RawBehavioralSwitchData.simultaneous_refutation (D : RawBehavioralSwitchData) :
    (𝗜𝚺₁ ⊢ ∃¹ D.Psi) ∧ (Peano ⊢ ∃¹ D.Psi) ∧
    (PNP.OpenInduction.H ⊢ ((∼∼(∃¹ intuitionisticReading D.Psi) : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ)) ∧
    (OpenHeyting ⊢ ∼∼(∃¹ intuitionisticReading D.Psi)) ∧ (Heyting ⊢ ∼∼(∃¹ intuitionisticReading D.Psi)) ∧
    (Entailment.Consistent Peano →
      (∀ e : Nat, Peano ⊬ D.Psi/[↑e]) ∧ (∀ e c k : Nat, Peano ⊬ D.M ⇜ ![↑k, ↑c, ↑e]) ∧
      (OpenHeyting ⊬ ∃¹ intuitionisticReading D.Psi) ∧
      (Heyting ⊬ (∼∼(∃¹ intuitionisticReading D.Psi) 🡒 ∃¹ intuitionisticReading D.Psi)) ∧
      ¬SpecQ1 D.Psi ∧ ¬SpecQ2 D.Psi ∧ ¬SpecQ3 D.Psi ∧
      (∀ FuncCorrect : ArithmeticSemisentence 1, ¬SpecQ4 D.Psi FuncCorrect D.Psi) ∧
      (∀ FuncCorrect Poly : ArithmeticSemisentence 1,
        (∀ U : Nat, Peano ⊢ FuncCorrect/[↑U] 🡒 Poly/[↑U] 🡒 D.Psi/[↑U]) → ¬SpecQ4 D.Psi FuncCorrect Poly)) := by
  have hi1 := isigma1_solver_exists D.Psi D.Base D.Stage D.hbase D.hfam D.hno D.hyes
  have hpa : Peano ⊢ ∃¹ D.Psi := pbl hi1
  have hnn := (pa_iff_heyting_doubleNeg_rawCert D.M D.hM).mp hpa
  refine ⟨hi1, hpa, (openTheory_provable_iff _).mpr hnn, (openHeyting_provable_iff _).mpr hnn, hnn, fun hcon => ?_⟩
  have : Entailment.Consistent Peano := hcon; have hno := no_named_certificate D.Psi D.Stage (pbl D.hdef) (pbl D.hyes)
  obtain ⟨_, hnot_hey, hnot_stab⟩ := rawCert_faithful_consequences D.M D.hM hpa hno
  exact ⟨hno, fun e c k hm => hnot_hey ((heyting_rawCert_exists_iff_pa_instance D.M D.hM).mpr ⟨e, c, k, hm⟩),
    mt (openHeyting_provable_iff _).mp hnot_hey, hnot_stab, fun hq1 => hnot_hey (hq1 hpa), hnot_stab,
    fun hq3 => let ⟨e, he⟩ := hq3 (pa_sound_nat hpa); hno e he,
    fun FC => D.not_specQ4 D.Psi FC D.Psi hpa fun _ => mdp implyK C_id,
    fun FC Poly => D.not_specQ4 D.Psi FC Poly hpa⟩

/-! ### 3. Compositional Transport Obstruction, `Π₁` Opaque-Dependency Trap & Interface Isolation -/

/-- Abstract extensional-vs-internal equality obstruction: whenever `Spec`
transports across `∀¹ (A 🡘 B)` in `Peano`, and `Peano` proves `(Spec B)/[↑w₀]`
but not `(Spec A)/[↑w₀]`, `Peano` cannot prove `∀¹ (A 🡘 B)` even if `A` and `B`
are extensionally equivalent in `Nat`. -/
theorem abstract_o08_transport_obstruction
    (Spec : ArithmeticSemisentence 1 → ArithmeticSemisentence 1) (A B : ArithmeticSemisentence 1) (w₀ : Nat)
    (hext : ∀ n : Nat, A.Evalb (M := Nat) ![n] ↔ B.Evalb (M := Nat) ![n])
    (htrans : Peano ⊢ ∀¹ (A 🡘 B) 🡒 ((Spec B)/[↑w₀] 🡒 (Spec A)/[↑w₀]))
    (hB : Peano ⊢ (Spec B)/[↑w₀]) (hnoA : Peano ⊬ (Spec A)/[↑w₀]) : Peano ⊬ ∀¹ (A 🡘 B) :=
  let _ := hext; fun heq => hnoA (mdp (mdp htrans heq) hB)

/-- Trivially false baseline dependency predicate `x = x ∧ ⊥`. -/
def depB : ArithmeticSemisentence 1 := “x. x = x ∧ ⊥”
/-- Opaque consistency-switched dependency predicate asserting that some
`r ≤ x` is the least `Peano` contradiction-proof trigger (`leastHitDef`). -/
noncomputable def depA : ArithmeticSemisentence 1 := “x. ∃ r <⁺ x, !leastHitDef.val r”
/-- Client safety property `∀ x, ¬dep x` parameterized by a dependency predicate. -/
def clientSafe (dep : ArithmeticSemisentence 1) : ArithmeticSentence := ∀¹ (∼dep)

/-- `depB` is syntactically `Bounded` (`Δ₀`). -/
theorem depB_bounded : Bounded depB := .matrix (by simp [depB])
/-- `depA` is syntactically `Bounded` (`Δ₀`). -/
theorem depA_bounded : Bounded depA :=
  PNP.ArithmeticCertificateNormalForm.bounded_of_closure
    (Bounding.Hierarchy.zero_iff_bounded.mp (by simp [depA] : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 depA))
/-- `clientSafe dep` is `PrenexBounded` (`Π₁`) whenever `dep` is `Bounded`. -/
theorem clientSafe_prenexBounded {dep : ArithmeticSemisentence 1} (h : Bounded dep) :
    PrenexBounded (clientSafe dep) := .universal (.matrix h.neg)

private theorem depA_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] (x : V) :
    depA.Evalb ![x] ↔ ∃ r : V, r ≤ x ∧ leastHitDef.val.Evalb ![r] := by
  simp [depA, -leastHitDef_eval, Semiformula.eval_substs]

private theorem clientSafe_depA_eval {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁] :
    (clientSafe depA).Evalb (M := V) ![] ↔ Peano.Consistent V := by
  simp only [clientSafe, Semiformula.Evalb, Semiformula.eval_all, LogicalConnective.HomClass.map_neg,
    LogicalConnective.Prop.neg_eq, Theory.Consistent, Provable]
  refine ⟨fun h ⟨p, hp⟩ => ?_, fun hcon x hx => ?_⟩
  · obtain ⟨r, hr⟩ := exists_leastHit (V := V) ⟨p, hp⟩; exact h r ((depA_eval r).mpr ⟨r, le_refl r, hr⟩)
  · obtain ⟨r, _, hr⟩ := (depA_eval x).mp hx
    obtain ⟨p, _, hp⟩ := hit_implies_proof r ((leastHitDef_eval r).mp hr).1; exact hcon ⟨p, hp⟩

/-- Pointwise extensional agreement of `depA` and `depB` in `Nat` holds iff
`Peano` is consistent. -/
theorem depA_iff_depB_nat_iff_consistent :
    (∀ n : Nat, depA.Evalb (M := Nat) ![n] ↔ depB.Evalb (M := Nat) ![n]) ↔ Entailment.Consistent Peano := by
  rw [← standard_consistent Peano, ← clientSafe_depA_eval (V := Nat)]; simp [clientSafe, depB, Semiformula.Evalb]
/-- `𝗜𝚺₁` proves `clientSafe depB`. -/
theorem isigma1_clientSafe_depB : 𝗜𝚺₁ ⊢ clientSafe depB :=
  complete.{0} 𝗜𝚺₁ _ fun V _ _ => by simp [models_iff, clientSafe, depB]
/-- `OpenHeyting` constructively proves `intuitionisticReading (clientSafe depB)`. -/
theorem openHeyting_clientSafe_depB : OpenHeyting ⊢ intuitionisticReading (clientSafe depB) :=
  (openHeyting_provable_iff _).mpr <|
    (reading_provable_iff_pa _ (clientSafe_prenexBounded depB_bounded)).mpr (pbl isigma1_clientSafe_depB)
/-- `𝗜𝚺₁` proves that `clientSafe depA` is equivalent to `Peano.consistent.val`. -/
theorem isigma1_clientSafe_depA_iff_con : 𝗜𝚺₁ ⊢ clientSafe depA 🡘 Peano.consistent.val :=
  complete.{0} 𝗜𝚺₁ _ fun V _ _ => by simpa [models_iff, Semiformula.Evalb] using clientSafe_depA_eval (V := V)

/-- Concrete `Π₁` opaque-dependency safety trap (extensional-vs-internal
equality separation with no complexity machinery): `clientSafe depB` is provable
in `𝗜𝚺₁`, `Peano`, and `OpenHeyting`, and `depA` agrees extensionally with `depB`
in `Nat` iff `Consistent Peano`, yet under `Consistent Peano` neither `Peano`
nor `OpenHeyting` can prove `clientSafe depA`, and `Peano` cannot prove
`∀¹ (depA 🡘 depB)`. -/
theorem opaque_dependency_safety_trap :
    PrenexBounded (clientSafe depB) ∧ PrenexBounded (clientSafe depA) ∧
    ((∀ n : Nat, depA.Evalb (M := Nat) ![n] ↔ depB.Evalb (M := Nat) ![n]) ↔ Entailment.Consistent Peano) ∧
    (𝗜𝚺₁ ⊢ clientSafe depB) ∧ (Peano ⊢ clientSafe depB) ∧
    (OpenHeyting ⊢ intuitionisticReading (clientSafe depB)) ∧
    (Entailment.Consistent Peano →
      (clientSafe depA).Evalb (M := Nat) ![] ∧ (Peano ⊬ clientSafe depA) ∧
      (OpenHeyting ⊬ intuitionisticReading (clientSafe depA)) ∧ (Peano ⊬ ∀¹ (depA 🡘 depB))) := by
  have hB_pa : Peano ⊢ clientSafe depB := pbl isigma1_clientSafe_depB
  have hA_pre := clientSafe_prenexBounded depA_bounded
  refine ⟨clientSafe_prenexBounded depB_bounded, hA_pre, depA_iff_depB_nat_iff_consistent,
    isigma1_clientSafe_depB, hB_pa, openHeyting_clientSafe_depB, fun hcon => ?_⟩
  have : Entailment.Consistent Peano := hcon
  have hnoA : Peano ⊬ clientSafe depA := fun hA =>
    consistent_unprovable Peano (mdp (C_of_E_mp (pbl isigma1_clientSafe_depA_iff_con)) hA)
  have hnoA_oh : OpenHeyting ⊬ intuitionisticReading (clientSafe depA) :=
    mt (fun hoh => (reading_provable_iff_pa _ hA_pre).mp ((openHeyting_provable_iff _).mp hoh)) hnoA
  have hnoeq : Peano ⊬ ∀¹ (depA 🡘 depB) := fun heq => hnoA (mdp (mdp
    (complete.{0} Peano _ fun _ _ _ => by simp [models_iff, clientSafe]; exact fun h hB x hx => hB x ((h x).mp hx)) heq) hB_pa)
  exact ⟨(clientSafe_depA_eval (V := Nat)).mpr ((standard_consistent Peano).mpr hcon), hnoA, hnoA_oh, hnoeq⟩

/-- Universal contract satisfaction sentence `∀ x, dep x → Sigma x`. -/
def meetsContract (dep Sigma : ArithmeticSemisentence 1) : ArithmeticSentence := ∀¹ (dep 🡒 Sigma)
/-- `meetsContract dep Sigma` is `PrenexBounded` (`Π₁`) whenever both `dep` and
`Sigma` are `Bounded`. -/
theorem meetsContract_prenexBounded {dep Sigma : ArithmeticSemisentence 1}
    (hd : Bounded dep) (hS : Bounded Sigma) : PrenexBounded (meetsContract dep Sigma) :=
  .universal (.matrix (.or hd.neg hS))

/-- Positive Interface Isolation Theorem: parametric client verification against `MeetsSpec`
reduces swapping dependency `B` for `A` strictly to `T ⊢ MeetsSpec A`. -/
theorem interface_isolation_transport (T : Theory ℒₒᵣ)
    (MeetsSpec ClientSafe : ArithmeticSemisentence 1 → ArithmeticSentence)
    (hclient : ∀ dep : ArithmeticSemisentence 1, T ⊢ MeetsSpec dep 🡒 ClientSafe dep)
    (A : ArithmeticSemisentence 1) : (T ⊢ MeetsSpec A) → (T ⊢ ClientSafe A) :=
  fun hA => mdp (hclient A) hA

/-- Constructive interface isolation: for a `PrenexBounded` safety property
`ClientSafe A`, a `Peano` contract proof `Peano ⊢ MeetsSpec A` automatically
yields constructive proofs of `intuitionisticReading (ClientSafe A)` in both
`Heyting` and `OpenHeyting`. -/
theorem interface_isolation_constructive
    (MeetsSpec ClientSafe : ArithmeticSemisentence 1 → ArithmeticSentence)
    (hclient : ∀ dep : ArithmeticSemisentence 1, Peano ⊢ MeetsSpec dep 🡒 ClientSafe dep)
    (A : ArithmeticSemisentence 1) (hSafe : PrenexBounded (ClientSafe A)) (hA : Peano ⊢ MeetsSpec A) :
    (Peano ⊢ ClientSafe A) ∧ (Heyting ⊢ intuitionisticReading (ClientSafe A)) ∧
    (OpenHeyting ⊢ intuitionisticReading (ClientSafe A)) :=
  have hpa := interface_isolation_transport Peano MeetsSpec ClientSafe hclient A hA
  have hhey := (reading_provable_iff_pa _ hSafe).mpr hpa
  ⟨hpa, hhey, (openHeyting_provable_iff _).mpr hhey⟩

/-- Relational contract weakening: if `T ⊢ ∀¹ (Sigma 🡒 Guard)` (over any
theory `T` containing equality), then `T` proves `meetsContract A Sigma 🡒 meetsContract A Guard`. -/
theorem relational_interface_isolation (T : Theory ℒₒᵣ) [𝗘𝗤 ℒₒᵣ ⪯ T]
    (Sigma Guard : ArithmeticSemisentence 1) (hsub : T ⊢ ∀¹ (Sigma 🡒 Guard))
    (A : ArithmeticSemisentence 1) : T ⊢ meetsContract A Sigma 🡒 meetsContract A Guard := by
  apply complete.{0} T _; intro M _ _
  have hs := Theory.Proof.sound hsub (inferInstance : M↓[ℒₒᵣ] ⊧* T)
  simp [models_iff, meetsContract] at hs ⊢; exact fun hA x hx => hs x (hA x hx)

end PNP.AbstractBehavioralSwitch
