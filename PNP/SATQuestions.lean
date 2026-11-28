import PNP.SATCertificate
import PNP.FiniteCover
import PNP.ArithmeticEvaluationPersistence

/-! Neutral `Prop` formalizations and metatheoretic/constructive bridges for the
four open ordinary-SAT research questions `Q1–Q4` (`#45–#48`) over `#44`'s fixed
`PrenexBounded` Π₁ certificate `satCert` (`satExists := ∃¹ satCert`).

Scope note (`PNP/AGENTS.md`): Ordinary `P = NP`, `P ≠ NP`, and `OrdinaryQ1–OrdinaryQ4`
remain open mathematical problems; none is assumed or claimed unconditionally here.
In `OrdinaryQ4` (`#48`), the **exact same** standard program code `U : Nat` occurs in
both `Peano ⊢ satCorrect/[↑U]` and `Peano ⊢ satExists 🡒 satPolytime/[↑U]`. Because
`satPolytime/[↑U]` and `satPsi/[↑U]` retain an existential polynomial clock `∃ c k`
inside `Peano`, combining `OrdinaryQ4` with `Peano ⊢ satExists` yields a named
program `U` with a `Peano`-provable existential clock (`Peano ⊢ satPsi/[↑U]` and
`StandardRoot.Heyting ⊢ ∼∼(intuitionisticReading (satPsi/[↑U]))`), which is strictly
weaker than a named `(e, c, k)` certificate `Peano ⊢ satCert/[↑w]` unless clock
extraction (`Q1` / `N01`) from `Peano ⊢ satPsi/[↑U]` also succeeds. -/

namespace PNP.SATQuestions

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.StandardRoot PNP.LJPropositional PNP.BoundedTranslation
open PNP.ExistentialClockErasure PNP.TranslationErasure PNP.ReadingTranslation
open PNP.SATCertificate PNP.FiniteCover PNP.ArithmeticCoding

/-! ### 1. Neutral Definitions (`#45–#48`) -/

def OrdinaryQ1 : Prop :=
  (Peano ⊢ satExists) → (StandardRoot.Heyting ⊢ ∃¹ intuitionisticReading satCert)

def OrdinaryQ1Neg : Prop :=
  (Peano ⊢ satExists) → (StandardRoot.Heyting ⊢ ∃¹ satCertᴺ)

def OrdinaryQ2 : Prop :=
  StandardRoot.Heyting ⊢ (∼∼(∃¹ intuitionisticReading satCert) 🡒 ∃¹ intuitionisticReading satCert)

def OrdinaryQ2Neg : Prop :=
  StandardRoot.Heyting ⊢ (∼∼(∃¹ satCertᴺ) 🡒 ∃¹ satCertᴺ)

def OrdinaryQ3 : Prop :=
  satExists.Evalb (M := Nat) ![] → ∃ w : Nat, Peano ⊢ satCert/[(↑w : ClosedTerm ℒₒᵣ)]

/-- `#48`: Exact same standard `U : Nat` in both `satCorrect/[↑U]` and `satExists 🡒 satPolytime/[↑U]`. -/
def OrdinaryQ4 : Prop :=
  ∃ U : Nat, (Peano ⊢ satCorrect/[(↑U : ClosedTerm ℒₒᵣ)]) ∧
    (Peano ⊢ (satExists 🡒 satPolytime/[(↑U : ClosedTerm ℒₒᵣ)]))

/-! ### 2. `Q1`: Certificate Equivalences & `FiniteCover` Sufficiency (`#45`) -/

theorem ordinaryQ1_iff_ordinaryQ1Neg : OrdinaryQ1 ↔ OrdinaryQ1Neg :=
  imp_congr_right fun _ => (existential_provability_erasure satCert satCert_supported).symm

theorem ordinaryQ1_iff_pa_cert_of_pa_exists :
    OrdinaryQ1 ↔ ((Peano ⊢ satExists) → ∃ w : Nat, Peano ⊢ satCert/[(↑w : ClosedTerm ℒₒᵣ)]) :=
  imp_congr_right fun _ => sat_existential_iff_pa_certificate

theorem ordinaryQ1Neg_iff_pa_cert_of_pa_exists :
    OrdinaryQ1Neg ↔ ((Peano ⊢ satExists) → ∃ w : Nat, Peano ⊢ satCert/[(↑w : ClosedTerm ℒₒᵣ)]) :=
  imp_congr_right fun _ => sat_negative_existential_iff_pa_certificate

noncomputable def satCandidateCheck (w : Nat) : ArithmeticSemisentence 1 :=
  (Rew.subst ![(↑w : ClosedTerm ℒₒᵣ)]).q ▹ satBoundedMatrix

@[simp] theorem forall_satCandidateCheck (w : Nat) :
    (∀¹ (satCandidateCheck w)) = satCert/[(↑w : ClosedTerm ℒₒᵣ)] := rfl

noncomputable def satCandidateRectangle {n : Nat} (candidates : Fin n → Nat) : ArithmeticSentence :=
  FiniteCover.rectangle fun i => satCandidateCheck (candidates i)

noncomputable def satCandidateCover {n : Nat} (candidates : Fin n → Nat) : ArithmeticSentence :=
  FiniteCover.cover fun i => satCandidateCheck (candidates i)

theorem pa_satCandidateRectangle_iff_cover {n : Nat} (candidates : Fin n → Nat) :
    Peano ⊢ satCandidateRectangle candidates 🡘
      (List.ofFn fun i => satCert/[(↑(candidates i) : ClosedTerm ℒₒᵣ)]).disj :=
  FiniteCover.pa_rectangle_iff_cover fun i => satCandidateCheck (candidates i)

theorem pa_cert_of_satCandidateRectangle {n : Nat} (candidates : Fin n → Nat) (wComb : Nat)
    (hrect : Peano ⊢ satCandidateRectangle candidates)
    (hbranches : ∀ i : Fin n,
      Peano ⊢ (satCert/[(↑(candidates i) : ClosedTerm ℒₒᵣ)] 🡒 satCert/[(↑wComb : ClosedTerm ℒₒᵣ)])) :
    (Peano ⊢ satCert/[(↑wComb : ClosedTerm ℒₒᵣ)]) ∧
      (StandardRoot.Heyting ⊢ ∃¹ intuitionisticReading satCert) := by
  have hcert : Peano ⊢ satCert/[(↑wComb : ClosedTerm ℒₒᵣ)] :=
    FiniteCover.pa_finite_candidate_conclusion (fun i => satCandidateCheck (candidates i))
      (satCert/[(↑wComb : ClosedTerm ℒₒᵣ)]) hrect hbranches
  exact ⟨hcert, sat_existential_iff_pa_certificate.mpr ⟨wComb, hcert⟩⟩

theorem ordinaryQ1_of_pa_rectangle_combiner
    (hextract : (Peano ⊢ satExists) →
      ∃ (n : Nat) (candidates : Fin n → Nat) (wComb : Nat),
        (Peano ⊢ satCandidateRectangle candidates) ∧
        ∀ i : Fin n, Peano ⊢
          (satCert/[(↑(candidates i) : ClosedTerm ℒₒᵣ)] 🡒 satCert/[(↑wComb : ClosedTerm ℒₒᵣ)])) :
    OrdinaryQ1 := fun hpa => by
  obtain ⟨_, candidates, wComb, hrect, hbranches⟩ := hextract hpa
  exact (pa_cert_of_satCandidateRectangle candidates wComb hrect hbranches).2

/-! ### 3. `Q2`: Stability Equivalences (`R01–R03`) & Implication to `Q1` (`#46`) -/

theorem ordinaryQ2_iff_ordinaryQ2Neg : OrdinaryQ2 ↔ OrdinaryQ2Neg :=
  (stability_provability_erasure satCert satCert_supported).symm

theorem ordinaryQ2_iff_conditional_pa_cert :
    OrdinaryQ2 ↔ ∃ w : Nat, Peano ⊢ (satExists 🡒 satCert/[(↑w : ClosedTerm ℒₒᵣ)]) :=
  sat_r01_stability_iff_conditional_pa

theorem ordinaryQ2Neg_iff_conditional_pa_cert :
    OrdinaryQ2Neg ↔ ∃ w : Nat, Peano ⊢ (satExists 🡒 satCert/[(↑w : ClosedTerm ℒₒᵣ)]) :=
  sat_r01_negative_stability_iff_conditional_pa

theorem ordinaryQ2_heyting_conditional_instance (h : OrdinaryQ2) :
    ∃ w : Nat, (Peano ⊢ (satExists 🡒 satCert/[(↑w : ClosedTerm ℒₒᵣ)])) ∧
      (StandardRoot.Heyting ⊢ (satExistsᴺ 🡒 intuitionisticReading (satCert/[(↑w : ClosedTerm ℒₒᵣ)]))) :=
  sat_r01_negative_premise_bridge satExists h

theorem ordinaryQ2_of_false_iff_pa_refutes
    (hfalse : ¬satExists.Evalb (M := Nat) ![]) :
    OrdinaryQ2 ↔ (Peano ⊢ ∼satExists) :=
  sat_r02_stability_iff_pa_refutation hfalse

theorem ordinaryQ2_of_not_inP_iff_pa_refutes (hfalse : ¬InP satWord) :
    OrdinaryQ2 ↔ (Peano ⊢ ∼satExists) :=
  ordinaryQ2_of_false_iff_pa_refutes fun h => hfalse (inP_satWord_iff_satExists.mpr h)

theorem ordinaryQ2_of_pa_exists_iff_pa_cert (hpa : Peano ⊢ satExists) :
    OrdinaryQ2 ↔ ∃ w : Nat, Peano ⊢ satCert/[(↑w : ClosedTerm ℒₒᵣ)] :=
  sat_r03_stability_iff_certificate hpa

theorem ordinaryQ2_imp_ordinaryQ1 : OrdinaryQ2 → OrdinaryQ1 :=
  fun h2 hpa => (sat_r03_stability_iff_heyting_exists hpa).mp h2

theorem ordinaryQ2_of_conditional_satCandidateRectangle {n : Nat}
    (candidates : Fin n → Nat) (wComb : Nat)
    (hrect : Peano ⊢ (satExists 🡒 satCandidateRectangle candidates))
    (hbranches : ∀ i : Fin n,
      Peano ⊢ (satCert/[(↑(candidates i) : ClosedTerm ℒₒᵣ)] 🡒 satCert/[(↑wComb : ClosedTerm ℒₒᵣ)])) :
    OrdinaryQ2 := by
  refine ordinaryQ2_iff_conditional_pa_cert.mpr ⟨wComb, ?_⟩
  have hcov := pa_satCandidateRectangle_iff_cover candidates
  have himp : Peano ⊢
      (List.ofFn fun i => satCert/[(↑(candidates i) : ClosedTerm ℒₒᵣ)]).disj 🡒
        satCert/[(↑wComb : ClosedTerm ℒₒᵣ)] := by
    apply PNP.ObjectLogic.classicalFiniteImplication Peano
    intro B hB
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hB
    exact hbranches i
  exact Entailment.C_trans hrect (Entailment.C_trans (Entailment.C_of_E_mp hcov) himp)

/-! ### 4. `Q3`: Standard-Model Soundness & Unconditional Bridge to `Q1` (`#47`) -/

theorem ordinaryQ3_iff_inP_cert :
    OrdinaryQ3 ↔ (InP satWord → ∃ w : Nat, Peano ⊢ satCert/[(↑w : ClosedTerm ℒₒᵣ)]) :=
  imp_congr_left inP_satWord_iff_satExists.symm

theorem ordinaryQ3_iff_inP_heyting_exists :
    OrdinaryQ3 ↔
      (InP satWord → (StandardRoot.Heyting ⊢ ∃¹ intuitionisticReading satCert)) :=
  ordinaryQ3_iff_inP_cert.trans (imp_congr_right fun _ => sat_existential_iff_pa_certificate.symm)

theorem pa_satExists_sound_nat (h : Peano ⊢ satExists) : satExists.Evalb (M := Nat) ![] := by
  simpa [models_iff, Semiformula.Evalb] using
    Theory.Proof.sound h (inferInstance : Nat↓[ℒₒᵣ] ⊧* Peano)

theorem pa_satExists_imp_inP_satWord (h : Peano ⊢ satExists) : InP satWord :=
  inP_satWord_iff_satExists.mpr (pa_satExists_sound_nat h)

theorem ordinaryQ3_imp_ordinaryQ1 : OrdinaryQ3 → OrdinaryQ1 :=
  fun h3 hpa => sat_existential_iff_pa_certificate.mpr (h3 (pa_satExists_sound_nat hpa))

theorem ordinaryQ3_of_true_imp_ordinaryQ2 (htrue : satExists.Evalb (M := Nat) ![])
    (h3 : OrdinaryQ3) : OrdinaryQ2 := by
  obtain ⟨w, hw⟩ := h3 htrue
  exact ordinaryQ2_iff_conditional_pa_cert.mpr ⟨w, Entailment.mdp Entailment.implyK hw⟩

/-! ### 5. `Q4`: Same-`U` `satPsi` Equivalence & `ExistentialClockErasure` Bridges (`#48`) -/

private theorem pa_correct_and_polytime_instance_iff_satPsi (U : Nat) :
    Peano ⊢ ((satCorrect/[(↑U : ClosedTerm ℒₒᵣ)] ⋏ satPolytime/[(↑U : ClosedTerm ℒₒᵣ)]) 🡘
      satPsi/[(↑U : ClosedTerm ℒₒᵣ)]) := by
  apply complete.{0} Peano _; intro M _ _
  have h := Theory.Proof.sound pa_correct_and_polytime_iff_satPsi (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
  simp [models_iff] at h
  simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton] using
    h (ORingStructure.numeral U)

theorem ordinaryQ4_iff_conditional_satPsi :
    OrdinaryQ4 ↔ ∃ U : Nat,
      (Peano ⊢ satCorrect/[(↑U : ClosedTerm ℒₒᵣ)]) ∧
      (Peano ⊢ (satExists 🡒 satPsi/[(↑U : ClosedTerm ℒₒᵣ)])) := by
  refine exists_congr fun U => and_congr_right fun hcorr => ?_
  have heq := pa_correct_and_polytime_instance_iff_satPsi U
  exact ⟨fun hpoly => Entailment.C_trans (Entailment.CK_of_C_of_C (Entailment.mdp Entailment.implyK hcorr) hpoly) (Entailment.C_of_E_mp heq),
    fun hpsi => Entailment.C_trans hpsi (Entailment.C_trans (Entailment.C_of_E_mpr heq) Entailment.and₂)⟩

theorem pa_satPsi_instance_iff_heyting_doubleNeg (U : Nat) :
    (Peano ⊢ satPsi/[(↑U : ClosedTerm ℒₒᵣ)]) ↔
      (StandardRoot.Heyting ⊢ ∼∼(intuitionisticReading (satPsi/[(↑U : ClosedTerm ℒₒᵣ)]))) := by
  have herase : H ⊢ (((satPsi/[(↑U : ClosedTerm ℒₒᵣ)])ᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) 🡘
      ((∼∼(intuitionisticReading (satPsi/[(↑U : ClosedTerm ℒₒᵣ)])) : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) := by
    simpa only [satPsi, LogicalConnective.HomClass.map_iff] using OpenTheory.ofTheory (T := H)
      (heyting_rawCert_instance_doubleNeg_erasure satPsiMatrix satPsiMatrix_supported U)
  have hiff := Entailment.iff_of_E herase
  constructor
  · intro hpa
    have hn : H ⊢ (((satPsi/[(↑U : ClosedTerm ℒₒᵣ)])ᴺ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) := by
      simpa only [Semiformula.rew_doubleNegation] using
        OpenTheory.ofTheory (T := H) (PNP.HANegativeTranslation.pa_to_heyting hpa)
    exact OpenTheory.toTheory (T := H) (hiff.mp hn)
  · intro hha
    have hn : StandardRoot.Heyting ⊢ (satPsi/[(↑U : ClosedTerm ℒₒᵣ)])ᴺ :=
      OpenTheory.toTheory (T := H) (hiff.mpr (OpenTheory.ofTheory (T := H) hha))
    exact (PNP.NegativeCertificates.pa_negative_provable_iff _).mp
      (PNP.HAClassicalEmbedding.heyting_to_pa hn)

theorem ordinaryQ4_and_pa_exists_imp_named_satPsi
    (hq4 : OrdinaryQ4) (hpa : Peano ⊢ satExists) :
    ∃ U : Nat, Peano ⊢ satPsi/[(↑U : ClosedTerm ℒₒᵣ)] := by
  obtain ⟨U, _, hcond⟩ := ordinaryQ4_iff_conditional_satPsi.mp hq4
  exact ⟨U, Entailment.mdp hcond hpa⟩

theorem ordinaryQ4_and_pa_exists_imp_heyting_doubleNeg_satPsi
    (hq4 : OrdinaryQ4) (hpa : Peano ⊢ satExists) :
    ∃ U : Nat, (Peano ⊢ satCorrect/[(↑U : ClosedTerm ℒₒᵣ)]) ∧
      (Peano ⊢ satPsi/[(↑U : ClosedTerm ℒₒᵣ)]) ∧
      (StandardRoot.Heyting ⊢ ∼∼(intuitionisticReading (satPsi/[(↑U : ClosedTerm ℒₒᵣ)]))) := by
  obtain ⟨U, hcorr, hcond⟩ := ordinaryQ4_iff_conditional_satPsi.mp hq4
  have hpsi : Peano ⊢ satPsi/[(↑U : ClosedTerm ℒₒᵣ)] := Entailment.mdp hcond hpa
  exact ⟨U, hcorr, hpsi, (pa_satPsi_instance_iff_heyting_doubleNeg U).mp hpsi⟩

theorem ordinaryQ1_of_ordinaryQ4_and_clock_extraction
    (hq4 : OrdinaryQ4)
    (hclock : ∀ U : Nat, (Peano ⊢ satPsi/[(↑U : ClosedTerm ℒₒᵣ)]) →
      ∃ c k : Nat, Peano ⊢ satCert/[(↑(PNP.CodedClockedFamily.index U c k) : ClosedTerm ℒₒᵣ)]) :
    OrdinaryQ1 := by
  refine ordinaryQ1_iff_pa_cert_of_pa_exists.mpr fun hpa => ?_
  obtain ⟨U, hpsi⟩ := ordinaryQ4_and_pa_exists_imp_named_satPsi hq4 hpa
  obtain ⟨c, k, hcert⟩ := hclock U hpsi
  exact ⟨PNP.CodedClockedFamily.index U c k, hcert⟩

theorem pa_satPsi_of_pa_satCert_index (U c k : Nat)
    (hw : Peano ⊢ satCert/[(↑(PNP.CodedClockedFamily.index U c k) : ClosedTerm ℒₒᵣ)]) :
    Peano ⊢ satPsi/[(↑U : ClosedTerm ℒₒᵣ)] := by
  apply complete.{0} Peano _; intro M _ hM
  have hcert := Theory.Proof.sound pa_satCert_equiv hM
  have hpsiE := Theory.Proof.sound pa_satPsi_equiv hM
  have hwM := Theory.Proof.sound hw hM
  have hpck : ((PNP.CodedClockedFamily.index U c k : Nat) : M) = pack (U : M) (c : M) (k : M) := by
    simpa [pack_nat] using
      DefinedFunction.sigmaZero_absolute_func M (pack_defined (V := Nat)) (pack_defined (V := M)) ![U, c, k]
  simp [models_iff] at hcert hpsiE
  have hw_eval : satCertRaw.Evalb (M := M) ![pack (U : M) (c : M) (k : M)] := by
    rw [← hpck, hcert]; simpa [models_iff, Semiformula.eval_substs, Semiformula.Evalb,
      Matrix.constant_eq_singleton, numeral_eq_natCast] using hwM
  have hrawU : satRawCert.Evalb (M := M) ![(U : M)] := by
    simp [satRawCert, Semiformula.eval_substs, Matrix.fun_eq_vec_four]; exact ⟨(c : M), (k : M), hw_eval⟩
  simpa [models_iff, Semiformula.eval_substs, Semiformula.Evalb,
    Matrix.constant_eq_singleton, numeral_eq_natCast] using (hpsiE (U : M)).mp hrawU

theorem pa_cert_imp_all_ordinaryQuestions {w : Nat}
    (hw : Peano ⊢ satCert/[(↑w : ClosedTerm ℒₒᵣ)]) :
    OrdinaryQ1 ∧ OrdinaryQ2 ∧ OrdinaryQ3 ∧ OrdinaryQ4 := by
  have h2 : OrdinaryQ2 := ordinaryQ2_iff_conditional_pa_cert.mpr ⟨w, Entailment.mdp Entailment.implyK hw⟩
  refine ⟨ordinaryQ2_imp_ordinaryQ1 h2, h2, fun _ => ⟨w, hw⟩, ?_⟩
  let U := w.unpair.1; let c := w.unpair.2.unpair.1; let k := w.unpair.2.unpair.2
  have hw' : Peano ⊢ satCert/[(↑(PNP.CodedClockedFamily.index U c k) : ClosedTerm ℒₒᵣ)] := by
    simpa [U, c, k, PNP.CodedClockedFamily.index] using hw
  have hand := Entailment.mdp (Entailment.C_of_E_mpr (pa_correct_and_polytime_instance_iff_satPsi U))
    (pa_satPsi_of_pa_satCert_index U c k hw')
  exact ⟨U, Entailment.mdp Entailment.and₁ hand, Entailment.mdp Entailment.implyK (Entailment.mdp Entailment.and₂ hand)⟩

end PNP.SATQuestions
