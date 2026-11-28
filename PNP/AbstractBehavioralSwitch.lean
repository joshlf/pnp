import PNP.ConsistencySwitch
import PNP.BoundedTranslation
import PNP.ExistentialClockErasure
import PNP.HeytingKleeneSlash
import PNP.WitnessBoundedSwitch

/-! Abstract behavioral consistency-switch meta-theorems, parametric `SpecQ1`–`SpecQ4`
taxonomy (`R01`–`R03`) over `PrenexBounded` specifications, raw-program existential-clock
switches (`rawCert`), compositional `O08` transport obstructions, a concrete `Π₁`
opaque-dependency safety trap, and positive interface-isolation transport.
Positive (`𝗜𝚺₁`/`Peano`/`OpenInduction.H`/`OpenHeyting`/`Heyting`) results assume no
`[Entailment.Consistent Peano]`; propositional transport uses O(1) `FFL.Entailment` combinators. -/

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

theorem bounded_is_hierarchy {n : Nat} {S : ArithmeticSemisentence n}
    (Γ : Polarity) (s : Nat) (h0 : Bounded S) : ℬ[<, ℒₒᵣ].Hierarchy Γ s S := by
  induction h0 with
  | matrix h => exact Bounding.Hierarchy.of_open h
  | and _ _ i1 i2 => exact i1.and i2 | or _ _ i1 i2 => exact i1.or i2
  | ball _ ih => simp [Semiformula.ballLT, ih] | bex _ ih => simp [Semiformula.bexsLT, ih]

theorem bounded_is_sigma1 {n : Nat} {S : ArithmeticSemisentence n} (h0 : Bounded S) :
    ℬ[<, ℒₒᵣ].Hierarchy 𝚺 1 S := bounded_is_hierarchy 𝚺 1 h0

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

/-! ### 1. Parametric `SpecQ1`–`SpecQ4` Taxonomy & General `R01`–`R03` Equivalences -/

def SpecQ1 (Cert : ArithmeticSemisentence 1) : Prop :=
  (Peano ⊢ ∃¹ Cert) → (Heyting ⊢ ∃¹ intuitionisticReading Cert)
def SpecQ2 (Cert : ArithmeticSemisentence 1) : Prop :=
  Heyting ⊢ (∼∼(∃¹ intuitionisticReading Cert) 🡒 ∃¹ intuitionisticReading Cert)
def SpecQ3 (Cert : ArithmeticSemisentence 1) : Prop :=
  (∃¹ Cert).Evalb (M := Nat) ![] → ∃ w : Nat, Peano ⊢ Cert/[↑w]
def SpecQ4 (Cert FuncCorrect Psi : ArithmeticSemisentence 1) : Prop :=
  ∃ U : Nat, (Peano ⊢ FuncCorrect/[↑U]) ∧ (Peano ⊢ ((∃¹ Cert) 🡒 Psi/[↑U]))

theorem specQ1_iff_openHeyting (Cert : ArithmeticSemisentence 1) :
    SpecQ1 Cert ↔ ((Peano ⊢ ∃¹ Cert) → (OpenHeyting ⊢ ∃¹ intuitionisticReading Cert)) :=
  imp_congr_right fun _ => (openHeyting_provable_iff _).symm
theorem specQ1_iff_pa_cert (Cert : ArithmeticSemisentence 1) (hCert : PrenexBounded Cert) :
    SpecQ1 Cert ↔ ((Peano ⊢ ∃¹ Cert) → ∃ w : Nat, Peano ⊢ Cert/[↑w]) :=
  imp_congr_right fun _ => existential_iff_pa_certificate Cert hCert
theorem specQ1_iff_exists_pa_cert (Cert : ArithmeticSemisentence 1) (hCert : PrenexBounded Cert)
    (hpa : Peano ⊢ ∃¹ Cert) : SpecQ1 Cert ↔ ∃ w : Nat, Peano ⊢ Cert/[↑w] :=
  ⟨fun h => (existential_iff_pa_certificate Cert hCert).mp (h hpa),
   fun h _ => (existential_iff_pa_certificate Cert hCert).mpr h⟩
/-- General `R01`: Markov stability iff a single conditional `Peano` certificate. -/
theorem specQ2_iff_conditional_pa_cert (Cert : ArithmeticSemisentence 1) (hCert : PrenexBounded Cert) :
    SpecQ2 Cert ↔ ∃ w : Nat, Peano ⊢ ((∃¹ Cert) 🡒 Cert/[↑w]) :=
  stability_iff_conditional_pa_certificate Cert hCert
/-- General `R02`: under standard-model falsity, Markov stability iff `Peano` refutation. -/
theorem specQ2_of_false_iff_pa_refutes (Cert : ArithmeticSemisentence 1) (hCert : PrenexBounded Cert)
    (hfalse : ¬(∃¹ Cert).Evalb (M := Nat) ![]) : SpecQ2 Cert ↔ (Peano ⊢ ∼(∃¹ Cert)) :=
  (stability_provability_erasure Cert hCert).symm.trans
    (PNP.NegativeCertificates.false_pi_one_stability_iff_pa_refutation Cert (prenexBounded_is_pi1 hCert) hfalse)
/-- General `R03`: under `Peano ⊢ ∃¹ Cert`, Markov stability iff a standard `Peano` certificate. -/
theorem specQ2_of_pa_exists_iff_pa_cert (Cert : ArithmeticSemisentence 1) (hCert : PrenexBounded Cert)
    (hpa : Peano ⊢ ∃¹ Cert) : SpecQ2 Cert ↔ ∃ w : Nat, Peano ⊢ Cert/[↑w] :=
  (stability_provability_erasure Cert hCert).symm.trans
    (PNP.NegativeCertificates.negative_existential_stability_iff_certificate Cert hpa)
theorem specQ2_imp_specQ1 (Cert : ArithmeticSemisentence 1) (hCert : PrenexBounded Cert) :
    SpecQ2 Cert → SpecQ1 Cert :=
  fun h2 hpa => (existential_iff_pa_certificate Cert hCert).mpr ((specQ2_of_pa_exists_iff_pa_cert Cert hCert hpa).mp h2)
theorem specQ3_imp_specQ1 (Cert : ArithmeticSemisentence 1) (hCert : PrenexBounded Cert) :
    SpecQ3 Cert → SpecQ1 Cert :=
  fun h3 hpa => (existential_iff_pa_certificate Cert hCert).mpr (h3 (pa_sound_nat hpa))
theorem specQ3_of_true_imp_specQ2 (Cert : ArithmeticSemisentence 1) (hCert : PrenexBounded Cert)
    (htrue : (∃¹ Cert).Evalb (M := Nat) ![]) (h3 : SpecQ3 Cert) : SpecQ2 Cert :=
  let ⟨w, hw⟩ := h3 htrue; (specQ2_iff_conditional_pa_cert Cert hCert).mpr ⟨w, mdp implyK hw⟩
theorem not_specQ3_of_witness (Cert : ArithmeticSemisentence 1) {w₀ : Nat}
    (hw : Cert.Evalb (M := Nat) ![w₀]) (hno : ∀ w : Nat, Peano ⊬ Cert/[↑w]) : ¬SpecQ3 Cert := fun h3 =>
  let ⟨w, hpw⟩ := h3 (by simpa [Semiformula.Evalb] using (⟨w₀, hw⟩ : ∃ x : Nat, Cert.Evalb ![x])); hno w hpw
theorem specQ4_and_pa_exists_imp_psi (Cert FuncCorrect Psi : ArithmeticSemisentence 1)
    (hq4 : SpecQ4 Cert FuncCorrect Psi) (hpa : Peano ⊢ ∃¹ Cert) :
    ∃ U : Nat, (Peano ⊢ FuncCorrect/[↑U]) ∧ (Peano ⊢ Psi/[↑U]) :=
  let ⟨U, hc, hcond⟩ := hq4; ⟨U, hc, mdp hcond hpa⟩
theorem not_specQ4_of_no_named_bridge (Cert FuncCorrect Poly RawPsi : ArithmeticSemisentence 1)
    (hpa : Peano ⊢ ∃¹ Cert) (hbridge : ∀ U : Nat, Peano ⊢ FuncCorrect/[↑U] 🡒 Poly/[↑U] 🡒 RawPsi/[↑U])
    (hno : ∀ U : Nat, Peano ⊬ RawPsi/[↑U]) : ¬SpecQ4 Cert FuncCorrect Poly :=
  fun hq4 => let ⟨U, hc, hp⟩ := specQ4_and_pa_exists_imp_psi Cert FuncCorrect Poly hq4 hpa
    hno U (mdp (mdp (hbridge U) hc) hp)

/-! ### 2. Unified `BehavioralSwitchData` & `RawBehavioralSwitchData` Over `𝗜𝚺₁` and `Peano` -/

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

theorem isigma1_named_forces_cutoff (A : ArithmeticSemisentence 1) (G : ArithmeticSemisentence 2) (e : Nat)
    (hdefeat : 𝗜𝚺₁ ⊢ familyDefeat G) (htransport : 𝗜𝚺₁ ⊢ familyTransport A G) :
    𝗜𝚺₁ ⊢ A/[↑e] 🡒 firstProofAtMost e := by
  apply complete.{0} 𝗜𝚺₁ _; intro V _ _
  have hd := Theory.Proof.sound hdefeat (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁)
  have ht := Theory.Proof.sound htransport (inferInstance : V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁)
  simp [models_iff, familyDefeat] at hd; simp [models_iff, familyTransport] at ht
  simp [models_iff, firstProofAtMost, numeral_eq_natCast]
  intro ha p hp; by_contra h; exact hd p (e : V) (lt_of_not_ge h) ((ht p hp (e : V)).mp ha)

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

abbrev RawBehavioralSwitchData.Psi (D : RawBehavioralSwitchData) : ArithmeticSemisentence 1 := rawCert D.M

theorem RawBehavioralSwitchData.not_specQ4 (D : RawBehavioralSwitchData) [Entailment.Consistent Peano]
    (Cert FuncCorrect Poly : ArithmeticSemisentence 1) (hpa : Peano ⊢ ∃¹ Cert)
    (hbridge : ∀ U : Nat, Peano ⊢ FuncCorrect/[↑U] 🡒 Poly/[↑U] 🡒 D.Psi/[↑U]) :
    ¬SpecQ4 Cert FuncCorrect Poly :=
  not_specQ4_of_no_named_bridge Cert FuncCorrect Poly D.Psi hpa hbridge
    (no_named_certificate D.Psi D.Stage (pbl D.hdef) (pbl D.hyes))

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

/-! ### 3. Compositional `O08`, Concrete `Π₁` Opaque-Dependency Trap & Interface Isolation -/

theorem abstract_o08_transport_obstruction
    (Spec : ArithmeticSemisentence 1 → ArithmeticSemisentence 1) (A B : ArithmeticSemisentence 1) (w₀ : Nat)
    (hext : ∀ n : Nat, A.Evalb (M := Nat) ![n] ↔ B.Evalb (M := Nat) ![n])
    (htrans : Peano ⊢ ∀¹ (A 🡘 B) 🡒 ((Spec B)/[↑w₀] 🡒 (Spec A)/[↑w₀]))
    (hB : Peano ⊢ (Spec B)/[↑w₀]) (hnoA : Peano ⊬ (Spec A)/[↑w₀]) : Peano ⊬ ∀¹ (A 🡘 B) :=
  let _ := hext; fun heq => hnoA (mdp (mdp htrans heq) hB)

def depB : ArithmeticSemisentence 1 := “x. x = x ∧ ⊥”
noncomputable def depA : ArithmeticSemisentence 1 := “x. ∃ r <⁺ x, !leastHitDef.val r”
def clientSafe (dep : ArithmeticSemisentence 1) : ArithmeticSentence := ∀¹ (∼dep)

theorem depB_bounded : Bounded depB := .matrix (by simp [depB])
theorem depA_bounded : Bounded depA :=
  PNP.ArithmeticCertificateNormalForm.bounded_of_closure
    (Bounding.Hierarchy.zero_iff_bounded.mp (by simp [depA] : ℬ[<, ℒₒᵣ].Hierarchy 𝚺 0 depA))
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

theorem depA_iff_depB_nat_iff_consistent :
    (∀ n : Nat, depA.Evalb (M := Nat) ![n] ↔ depB.Evalb (M := Nat) ![n]) ↔ Entailment.Consistent Peano := by
  rw [← standard_consistent Peano, ← clientSafe_depA_eval (V := Nat)]; simp [clientSafe, depB, Semiformula.Evalb]
theorem isigma1_clientSafe_depB : 𝗜𝚺₁ ⊢ clientSafe depB :=
  complete.{0} 𝗜𝚺₁ _ fun V _ _ => by simp [models_iff, clientSafe, depB]
theorem openHeyting_clientSafe_depB : OpenHeyting ⊢ intuitionisticReading (clientSafe depB) :=
  (openHeyting_provable_iff _).mpr <|
    (reading_provable_iff_pa _ (clientSafe_prenexBounded depB_bounded)).mpr (pbl isigma1_clientSafe_depB)
theorem isigma1_clientSafe_depA_iff_con : 𝗜𝚺₁ ⊢ clientSafe depA 🡘 Peano.consistent.val :=
  complete.{0} 𝗜𝚺₁ _ fun V _ _ => by simpa [models_iff, Semiformula.Evalb] using clientSafe_depA_eval (V := V)

/-- Concrete `Π₁` opaque-dependency safety trap (`O08` without complexity machinery). -/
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

def meetsContract (dep Sigma : ArithmeticSemisentence 1) : ArithmeticSentence := ∀¹ (dep 🡒 Sigma)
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

theorem interface_isolation_constructive
    (MeetsSpec ClientSafe : ArithmeticSemisentence 1 → ArithmeticSentence)
    (hclient : ∀ dep : ArithmeticSemisentence 1, Peano ⊢ MeetsSpec dep 🡒 ClientSafe dep)
    (A : ArithmeticSemisentence 1) (hSafe : PrenexBounded (ClientSafe A)) (hA : Peano ⊢ MeetsSpec A) :
    (Peano ⊢ ClientSafe A) ∧ (Heyting ⊢ intuitionisticReading (ClientSafe A)) ∧
    (OpenHeyting ⊢ intuitionisticReading (ClientSafe A)) :=
  have hpa := interface_isolation_transport Peano MeetsSpec ClientSafe hclient A hA
  have hhey := (reading_provable_iff_pa _ hSafe).mpr hpa
  ⟨hpa, hhey, (openHeyting_provable_iff _).mpr hhey⟩

theorem relational_interface_isolation (T : Theory ℒₒᵣ) [𝗘𝗤 ℒₒᵣ ⪯ T]
    (Sigma Guard : ArithmeticSemisentence 1) (hsub : T ⊢ ∀¹ (Sigma 🡒 Guard))
    (A : ArithmeticSemisentence 1) : T ⊢ meetsContract A Sigma 🡒 meetsContract A Guard := by
  apply complete.{0} T _; intro M _ _
  have hs := Theory.Proof.sound hsub (inferInstance : M↓[ℒₒᵣ] ⊧* T)
  simp [models_iff, meetsContract] at hs ⊢; exact fun hA x hx => hs x (hA x hx)

end PNP.AbstractBehavioralSwitch
