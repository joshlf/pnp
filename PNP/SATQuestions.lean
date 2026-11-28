import PNP.SATCertificate
import PNP.FiniteCover

/-!
# Ordinary-SAT Research Questions (`PNP.SATQuestions`)

This module states four open metatheoretic questions (`OrdinaryQ1`–`OrdinaryQ4`)
about polynomial-time decidability of SAT (`SATCertificate.satWord`) over
Peano Arithmetic (`Peano`) and Heyting Arithmetic (`StandardRoot.Heyting`),
and establishes the equivalences and conditional implications linking them.

All statements are formulated over the fixed `PrenexBounded` Π₁ certificate
formula `satCert` (`satExists := ∃¹ satCert`), where a code `w = ⟪e, ⟪c, k⟫⟫`
certifies that `BinaryMachine` program `e` decides `satWord` within clock
`c * (|x| + 1)^k` on every input `x`:

1. **`OrdinaryQ1` (`OrdinaryQ1Neg`)**: Classical PA provability of `satExists`
   implies intuitionistic HA provability of `∃¹ intuitionisticReading satCert`
   (equivalently, extraction of a standard PA-provable witness `w : Nat`).
2. **`OrdinaryQ2` (`OrdinaryQ2Neg`)**: Double-negation stability of the
   existential SAT certificate inside HA (`HA ⊢ ¬¬∃w satCert(w) → ∃w satCert(w)`),
   equivalent to a uniform PA-provable conditional certificate
   `∃ w, PA ⊢ satExists → satCert(w)`.
3. **`OrdinaryQ3`**: Standard-model truth of `satExists` (equivalently `InP satWord`)
   implies a standard PA-provable certificate `∃ w, PA ⊢ satCert(w)`.
4. **`OrdinaryQ4`**: Existence of a single standard program code `U : Nat` for
   which `PA ⊢ satCorrect(U)` and `PA ⊢ satExists → satPolytime(U)`.

## Scope and Modeling Boundaries

Ordinary `P = NP`, `P ≠ NP`, and `OrdinaryQ1`–`OrdinaryQ4` remain open
mathematical problems; none is assumed or proved unconditionally here. In
`OrdinaryQ4`, the exact same standard program code `U : Nat` appears in both
conjuncts. Because `satPolytime/[↑U]` and `satPsi/[↑U]` keep the polynomial
clock `∃ c k` existentially quantified inside `Peano`, combining `OrdinaryQ4`
with `Peano ⊢ satExists` yields a named program `U` with a `Peano`-provable
existential clock (`Peano ⊢ satPsi/[↑U]` and
`StandardRoot.Heyting ⊢ ∼∼(intuitionisticReading (satPsi/[↑U]))`), which is
strictly weaker than a named `(e, c, k)` certificate `Peano ⊢ satCert/[↑w]`
unless clock extraction from `Peano ⊢ satPsi/[↑U]` also succeeds.
-/

namespace PNP.SATQuestions

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.StandardRoot PNP.LJPropositional PNP.BoundedTranslation
open PNP.ExistentialClockErasure PNP.TranslationErasure PNP.ReadingTranslation
open PNP.SATCertificate PNP.FiniteCover PNP.ArithmeticCoding Entailment

/-! ### 1. Neutral Definitions (`OrdinaryQ1`–`OrdinaryQ4`) -/

/-- Question Q1: PA provability of `satExists` implies HA provability of the
faithful intuitionistic existential certificate `∃¹ intuitionisticReading satCert`. -/
def OrdinaryQ1 : Prop :=
  (Peano ⊢ satExists) → (StandardRoot.Heyting ⊢ ∃¹ intuitionisticReading satCert)

/-- Negative-translation variant of `OrdinaryQ1`, asking for HA provability of
`∃¹ Semiformula.doubleNegation satCert` from `Peano ⊢ satExists`. -/
def OrdinaryQ1Neg : Prop :=
  (Peano ⊢ satExists) → (StandardRoot.Heyting ⊢ ∃¹ Semiformula.doubleNegation satCert)

/-- Question Q2: HA proves double-negation stability for the faithful
intuitionistic existential SAT certificate `∃¹ intuitionisticReading satCert`. -/
def OrdinaryQ2 : Prop :=
  StandardRoot.Heyting ⊢ (∼∼(∃¹ intuitionisticReading satCert) 🡒 ∃¹ intuitionisticReading satCert)

/-- Negative-translation variant of `OrdinaryQ2`, stating HA double-negation
stability for `∃¹ Semiformula.doubleNegation satCert`. -/
def OrdinaryQ2Neg : Prop :=
  StandardRoot.Heyting ⊢ (∼∼(∃¹ Semiformula.doubleNegation satCert) 🡒 ∃¹ Semiformula.doubleNegation satCert)

/-- Question Q3: Standard-model truth of `satExists` implies existence of a
standard witness `w : Nat` with `Peano ⊢ satCert/[↑w]`. -/
def OrdinaryQ3 : Prop :=
  satExists.Evalb (M := Nat) ![] → ∃ w : Nat, Peano ⊢ satCert/[(↑w : ClosedTerm ℒₒᵣ)]

/-- Question Q4: There exists a single standard program code `U : Nat` such that
`Peano` unconditionally proves `satCorrect/[↑U]` and proves
`satExists → satPolytime/[↑U]`. -/
def OrdinaryQ4 : Prop :=
  ∃ U : Nat, (Peano ⊢ satCorrect/[(↑U : ClosedTerm ℒₒᵣ)]) ∧
    (Peano ⊢ (satExists 🡒 satPolytime/[(↑U : ClosedTerm ℒₒᵣ)]))

/-! ### 2. `OrdinaryQ1`: Certificate Equivalences & `FiniteCover` Sufficiency -/

/-- `OrdinaryQ1` and `OrdinaryQ1Neg` are equivalent because double-negation
translation erases on the `PrenexBounded` matrix `satCert`. -/
theorem ordinaryQ1_iff_ordinaryQ1Neg : OrdinaryQ1 ↔ OrdinaryQ1Neg :=
  imp_congr_right fun _ => (existential_provability_erasure satCert satCert_supported).symm

/-- `OrdinaryQ1` holds iff `Peano ⊢ satExists` implies extraction of a standard
PA-provable certificate `w : Nat`. -/
theorem ordinaryQ1_iff_pa_cert_of_pa_exists :
    OrdinaryQ1 ↔ ((Peano ⊢ satExists) → ∃ w : Nat, Peano ⊢ satCert/[(↑w : ClosedTerm ℒₒᵣ)]) :=
  imp_congr_right fun _ => sat_existential_iff_pa_certificate

/-- `OrdinaryQ1Neg` holds iff `Peano ⊢ satExists` implies extraction of a
standard PA-provable certificate `w : Nat`. -/
theorem ordinaryQ1Neg_iff_pa_cert_of_pa_exists :
    OrdinaryQ1Neg ↔ ((Peano ⊢ satExists) → ∃ w : Nat, Peano ⊢ satCert/[(↑w : ClosedTerm ℒₒᵣ)]) :=
  imp_congr_right fun _ => sat_negative_existential_iff_pa_certificate

/-- The unary bounded matrix `satBoundedMatrix` specialized to a fixed standard
certificate code `w : Nat`, so `∀¹ (satCandidateCheck w)` is `satCert/[↑w]`. -/
noncomputable def satCandidateCheck (w : Nat) : ArithmeticSemisentence 1 :=
  (Rew.subst ![(↑w : ClosedTerm ℒₒᵣ)]).q ▹ satBoundedMatrix

/-- Universal closure of `satCandidateCheck w` is definitionally `satCert/[↑w]`. -/
@[simp] theorem forall_satCandidateCheck (w : Nat) :
    (∀¹ (satCandidateCheck w)) = satCert/[(↑w : ClosedTerm ℒₒᵣ)] := rfl

/-- Finite-cover Herbrand rectangle `∀ x₁ ... xₙ, ⋁ᵢ satCandidateCheck (candidates i) xᵢ`
for a finite list of standard candidate codes. -/
noncomputable def satCandidateRectangle {n : Nat} (candidates : Fin n → Nat) : ArithmeticSentence :=
  FiniteCover.rectangle fun i => satCandidateCheck (candidates i)

/-- Finite disjunction `⋁ᵢ satCert/[↑(candidates i)]` over a finite tuple of
standard candidate codes. -/
noncomputable def satCandidateCover {n : Nat} (candidates : Fin n → Nat) : ArithmeticSentence :=
  FiniteCover.cover fun i => satCandidateCheck (candidates i)

/-- Over `Peano`, the finite-cover rectangle `satCandidateRectangle candidates`
is provably equivalent to the finite disjunction of the candidate certificates
`satCert/[↑(candidates i)]`. -/
theorem pa_satCandidateRectangle_iff_cover {n : Nat} (candidates : Fin n → Nat) :
    Peano ⊢ satCandidateRectangle candidates 🡘
      (List.ofFn fun i => satCert/[(↑(candidates i) : ClosedTerm ℒₒᵣ)]).disj :=
  FiniteCover.pa_rectangle_iff_cover fun i => satCandidateCheck (candidates i)

/-- A PA-provable candidate rectangle together with PA-provable branch reductions
to a single combiner code `wComb` yields both `Peano ⊢ satCert/[↑wComb]` and
`StandardRoot.Heyting ⊢ ∃¹ intuitionisticReading satCert`. -/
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

/-- Sufficient condition for `OrdinaryQ1`: if `Peano ⊢ satExists` always yields
a finite candidate rectangle in `Peano` whose branches all imply a single
combiner certificate `wComb`, then `OrdinaryQ1` holds. -/
theorem ordinaryQ1_of_pa_rectangle_combiner
    (hextract : (Peano ⊢ satExists) →
      ∃ (n : Nat) (candidates : Fin n → Nat) (wComb : Nat),
        (Peano ⊢ satCandidateRectangle candidates) ∧
        ∀ i : Fin n, Peano ⊢
          (satCert/[(↑(candidates i) : ClosedTerm ℒₒᵣ)] 🡒 satCert/[(↑wComb : ClosedTerm ℒₒᵣ)])) :
    OrdinaryQ1 := fun hpa => by
  obtain ⟨_, candidates, wComb, hrect, hbranches⟩ := hextract hpa
  exact (pa_cert_of_satCandidateRectangle candidates wComb hrect hbranches).2

/-! ### 3. `OrdinaryQ2`: Stability Equivalences & Implication to `OrdinaryQ1` -/

/-- `OrdinaryQ2` and `OrdinaryQ2Neg` are equivalent via double-negation erasure
on the `PrenexBounded` matrix `satCert`. -/
theorem ordinaryQ2_iff_ordinaryQ2Neg : OrdinaryQ2 ↔ OrdinaryQ2Neg :=
  (stability_provability_erasure satCert satCert_supported).symm

/-- `OrdinaryQ2` holds iff there is a single standard code `w : Nat` for which
`Peano ⊢ satExists → satCert/[↑w]`. -/
theorem ordinaryQ2_iff_conditional_pa_cert :
    OrdinaryQ2 ↔ ∃ w : Nat, Peano ⊢ (satExists 🡒 satCert/[(↑w : ClosedTerm ℒₒᵣ)]) :=
  sat_r01_stability_iff_conditional_pa

/-- `OrdinaryQ2Neg` holds iff there is a single standard code `w : Nat` for
which `Peano ⊢ satExists → satCert/[↑w]`. -/
theorem ordinaryQ2Neg_iff_conditional_pa_cert :
    OrdinaryQ2Neg ↔ ∃ w : Nat, Peano ⊢ (satExists 🡒 satCert/[(↑w : ClosedTerm ℒₒᵣ)]) :=
  sat_r01_negative_stability_iff_conditional_pa

/-- `OrdinaryQ2` yields a single standard witness `w : Nat` satisfying both the
classical conditional `Peano ⊢ satExists → satCert/[↑w]` and the intuitionistic
negative-premise bridge `HA ⊢ satExistsᴺ → intuitionisticReading (satCert/[↑w])`. -/
theorem ordinaryQ2_heyting_conditional_instance (h : OrdinaryQ2) :
    ∃ w : Nat, (Peano ⊢ (satExists 🡒 satCert/[(↑w : ClosedTerm ℒₒᵣ)])) ∧
      (StandardRoot.Heyting ⊢ (Semiformula.doubleNegation satExists 🡒 intuitionisticReading (satCert/[(↑w : ClosedTerm ℒₒᵣ)]))) :=
  sat_r01_negative_premise_bridge satExists h

/-- When `satExists` is false in the standard model `Nat`, `OrdinaryQ2` is
equivalent to `Peano ⊢ ∼satExists`. -/
theorem ordinaryQ2_of_false_iff_pa_refutes
    (hfalse : ¬satExists.Evalb (M := Nat) ![]) :
    OrdinaryQ2 ↔ (Peano ⊢ ∼satExists) :=
  sat_r02_stability_iff_pa_refutation hfalse

/-- When `satWord ∉ P`, `OrdinaryQ2` is equivalent to `Peano ⊢ ∼satExists`. -/
theorem ordinaryQ2_of_not_inP_iff_pa_refutes (hfalse : ¬InP satWord) :
    OrdinaryQ2 ↔ (Peano ⊢ ∼satExists) :=
  ordinaryQ2_of_false_iff_pa_refutes fun h => hfalse (inP_satWord_iff_satExists.mpr h)

/-- Under the hypothesis `Peano ⊢ satExists`, `OrdinaryQ2` is equivalent to the
existence of an unconditional PA-provable certificate `w : Nat`. -/
theorem ordinaryQ2_of_pa_exists_iff_pa_cert (hpa : Peano ⊢ satExists) :
    OrdinaryQ2 ↔ ∃ w : Nat, Peano ⊢ satCert/[(↑w : ClosedTerm ℒₒᵣ)] :=
  sat_r03_stability_iff_certificate hpa

/-- `OrdinaryQ2` implies `OrdinaryQ1`. -/
theorem ordinaryQ2_imp_ordinaryQ1 : OrdinaryQ2 → OrdinaryQ1 :=
  fun h2 hpa => (sat_r03_stability_iff_heyting_exists hpa).mp h2

/-- Sufficient condition for `OrdinaryQ2`: if `Peano` proves
`satExists → satCandidateRectangle candidates` and every candidate branch
implies a single combiner certificate `wComb`, then `OrdinaryQ2` holds. -/
theorem ordinaryQ2_of_conditional_satCandidateRectangle {n : Nat}
    (candidates : Fin n → Nat) (wComb : Nat)
    (hrect : Peano ⊢ (satExists 🡒 satCandidateRectangle candidates))
    (hbranches : ∀ i : Fin n,
      Peano ⊢ (satCert/[(↑(candidates i) : ClosedTerm ℒₒᵣ)] 🡒 satCert/[(↑wComb : ClosedTerm ℒₒᵣ)])) :
    OrdinaryQ2 := by
  refine ordinaryQ2_iff_conditional_pa_cert.mpr ⟨wComb, ?_⟩
  -- Collapse the rectangle to a finite disjunction of certificates, then eliminate each branch.
  refine C_trans hrect (C_trans (C_of_E_mp (pa_satCandidateRectangle_iff_cover candidates)) ?_)
  apply PNP.ObjectLogic.classicalFiniteImplication Peano
  intro B hB; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hB; exact hbranches i

/-! ### 4. `OrdinaryQ3`: Standard-Model Soundness & Implication to `OrdinaryQ1` -/

/-- `OrdinaryQ3` restated in terms of `InP satWord` via standard-model adequacy
of `satExists`. -/
theorem ordinaryQ3_iff_inP_cert :
    OrdinaryQ3 ↔ (InP satWord → ∃ w : Nat, Peano ⊢ satCert/[(↑w : ClosedTerm ℒₒᵣ)]) :=
  imp_congr_left inP_satWord_iff_satExists.symm

/-- `OrdinaryQ3` restated as `InP satWord` implying HA provability of the
existential certificate `∃¹ intuitionisticReading satCert`. -/
theorem ordinaryQ3_iff_inP_heyting_exists :
    OrdinaryQ3 ↔
      (InP satWord → (StandardRoot.Heyting ⊢ ∃¹ intuitionisticReading satCert)) :=
  ordinaryQ3_iff_inP_cert.trans (imp_congr_right fun _ => sat_existential_iff_pa_certificate.symm)

/-- Standard-model soundness for `satExists`: `Peano ⊢ satExists` implies
`satExists` holds in `Nat`. -/
theorem pa_satExists_sound_nat (h : Peano ⊢ satExists) : satExists.Evalb (M := Nat) ![] :=
  models_iff.mp (Theory.Proof.sound h (inferInstance : Nat↓[ℒₒᵣ] ⊧* Peano))

/-- `Peano ⊢ satExists` implies `InP satWord`. -/
theorem pa_satExists_imp_inP_satWord (h : Peano ⊢ satExists) : InP satWord :=
  inP_satWord_iff_satExists.mpr (pa_satExists_sound_nat h)

/-- `OrdinaryQ3` unconditionally implies `OrdinaryQ1` via standard-model
soundness of `Peano`. -/
theorem ordinaryQ3_imp_ordinaryQ1 : OrdinaryQ3 → OrdinaryQ1 :=
  fun h3 hpa => sat_existential_iff_pa_certificate.mpr (h3 (pa_satExists_sound_nat hpa))

/-- If `satExists` is true in `Nat`, then `OrdinaryQ3` also implies `OrdinaryQ2`
(by weakening the unconditional PA certificate `w` with `satExists`). -/
theorem ordinaryQ3_of_true_imp_ordinaryQ2 (htrue : satExists.Evalb (M := Nat) ![])
    (h3 : OrdinaryQ3) : OrdinaryQ2 :=
  (h3 htrue).elim fun w hw => ordinaryQ2_iff_conditional_pa_cert.mpr ⟨w, mdp implyK hw⟩

/-! ### 5. `OrdinaryQ4`: Same-`U` `satPsi` Equivalence & `ExistentialClockErasure` Bridges -/

-- Instantiate the universally quantified PA equivalence `(satCorrect ∧ satPolytime) ↔ satPsi` at numeral `U`.
private theorem pa_correct_and_polytime_instance_iff_satPsi (U : Nat) :
    Peano ⊢ ((satCorrect/[(↑U : ClosedTerm ℒₒᵣ)] ⋏ satPolytime/[(↑U : ClosedTerm ℒₒᵣ)]) 🡘
      satPsi/[(↑U : ClosedTerm ℒₒᵣ)]) := by
  apply complete.{0} Peano _; intro M _ _
  have h := models_iff.mp (Theory.Proof.sound pa_correct_and_polytime_iff_satPsi (inferInstance : M↓[ℒₒᵣ] ⊧* Peano))
  rw [Semiformula.eval_all] at h
  simpa [models_iff, Semiformula.eval_substs, Matrix.constant_eq_singleton] using
    h (ORingStructure.numeral U)

/-- `OrdinaryQ4` is equivalent to having a single standard program code `U : Nat`
with `Peano ⊢ satCorrect/[↑U]` and `Peano ⊢ satExists → satPsi/[↑U]`. -/
theorem ordinaryQ4_iff_conditional_satPsi :
    OrdinaryQ4 ↔ ∃ U : Nat,
      (Peano ⊢ satCorrect/[(↑U : ClosedTerm ℒₒᵣ)]) ∧
      (Peano ⊢ (satExists 🡒 satPsi/[(↑U : ClosedTerm ℒₒᵣ)])) := by
  refine exists_congr fun U => and_congr_right fun hcorr => ?_
  have heq := pa_correct_and_polytime_instance_iff_satPsi U
  exact ⟨fun hpoly => C_trans (CK_of_C_of_C (mdp implyK hcorr) hpoly) (C_of_E_mp heq),
    fun hpsi => C_trans hpsi (C_trans (C_of_E_mpr heq) and₂)⟩

/-- For any fixed standard program code `U : Nat`, `Peano ⊢ satPsi/[↑U]` is
equivalent to HA provability of `∼∼(intuitionisticReading (satPsi/[↑U]))`,
using existential-clock double-negation erasure on `satPsiMatrix`. -/
theorem pa_satPsi_instance_iff_heyting_doubleNeg (U : Nat) :
    (Peano ⊢ satPsi/[(↑U : ClosedTerm ℒₒᵣ)]) ↔
      (StandardRoot.Heyting ⊢ ∼∼(intuitionisticReading (satPsi/[(↑U : ClosedTerm ℒₒᵣ)]))) := by
  -- Erase inner double negations in `(satPsi/[↑U])ᴺ` inside the open Heyting theory `H`.
  have herase : H ⊢ ((Semiformula.doubleNegation (satPsi/[(↑U : ClosedTerm ℒₒᵣ)]) : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) 🡘
      ((∼∼(intuitionisticReading (satPsi/[(↑U : ClosedTerm ℒₒᵣ)])) : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) := by
    simpa only [satPsi, LogicalConnective.HomClass.map_iff] using OpenTheory.ofTheory (T := H)
      (heyting_rawCert_instance_doubleNeg_erasure satPsiMatrix satPsiMatrix_supported U)
  have hiff := iff_of_E herase
  constructor
  · intro hpa
    have hn : H ⊢ ((Semiformula.doubleNegation (satPsi/[(↑U : ClosedTerm ℒₒᵣ)]) : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) := by
      simpa only [Semiformula.rew_doubleNegation] using
        OpenTheory.ofTheory (T := H) (PNP.HANegativeTranslation.pa_to_heyting hpa)
    exact OpenTheory.toTheory (T := H) (hiff.mp hn)
  · intro hha
    have hn : StandardRoot.Heyting ⊢ Semiformula.doubleNegation (satPsi/[(↑U : ClosedTerm ℒₒᵣ)]) :=
      OpenTheory.toTheory (T := H) (hiff.mpr (OpenTheory.ofTheory (T := H) hha))
    exact (PNP.NegativeCertificates.pa_negative_provable_iff _).mp
      (PNP.HAClassicalEmbedding.heyting_to_pa hn)

/-- Combining `OrdinaryQ4` with `Peano ⊢ satExists` yields a named standard
program code `U : Nat` with `Peano ⊢ satPsi/[↑U]`. -/
theorem ordinaryQ4_and_pa_exists_imp_named_satPsi
    (hq4 : OrdinaryQ4) (hpa : Peano ⊢ satExists) :
    ∃ U : Nat, Peano ⊢ satPsi/[(↑U : ClosedTerm ℒₒᵣ)] :=
  (ordinaryQ4_iff_conditional_satPsi.mp hq4).elim fun U h => ⟨U, mdp h.2 hpa⟩

/-- Combining `OrdinaryQ4` with `Peano ⊢ satExists` yields a named standard
program code `U : Nat` satisfying `Peano ⊢ satCorrect/[↑U]`,
`Peano ⊢ satPsi/[↑U]`, and
`StandardRoot.Heyting ⊢ ∼∼(intuitionisticReading (satPsi/[↑U]))`. -/
theorem ordinaryQ4_and_pa_exists_imp_heyting_doubleNeg_satPsi
    (hq4 : OrdinaryQ4) (hpa : Peano ⊢ satExists) :
    ∃ U : Nat, (Peano ⊢ satCorrect/[(↑U : ClosedTerm ℒₒᵣ)]) ∧
      (Peano ⊢ satPsi/[(↑U : ClosedTerm ℒₒᵣ)]) ∧
      (StandardRoot.Heyting ⊢ ∼∼(intuitionisticReading (satPsi/[(↑U : ClosedTerm ℒₒᵣ)]))) := by
  obtain ⟨U, hcorr, hcond⟩ := ordinaryQ4_iff_conditional_satPsi.mp hq4
  have hpsi : Peano ⊢ satPsi/[(↑U : ClosedTerm ℒₒᵣ)] := mdp hcond hpa
  exact ⟨U, hcorr, hpsi, (pa_satPsi_instance_iff_heyting_doubleNeg U).mp hpsi⟩

/-- `OrdinaryQ4` together with a clock-extraction principle from
`Peano ⊢ satPsi/[↑U]` to a standard `(c, k)` certificate implies `OrdinaryQ1`. -/
theorem ordinaryQ1_of_ordinaryQ4_and_clock_extraction
    (hq4 : OrdinaryQ4)
    (hclock : ∀ U : Nat, (Peano ⊢ satPsi/[(↑U : ClosedTerm ℒₒᵣ)]) →
      ∃ c k : Nat, Peano ⊢ satCert/[(↑(PNP.CodedClockedFamily.index U c k) : ClosedTerm ℒₒᵣ)]) :
    OrdinaryQ1 := by
  refine ordinaryQ1_iff_pa_cert_of_pa_exists.mpr fun hpa => ?_
  obtain ⟨U, hpsi⟩ := ordinaryQ4_and_pa_exists_imp_named_satPsi hq4 hpa
  obtain ⟨c, k, hcert⟩ := hclock U hpsi
  exact ⟨PNP.CodedClockedFamily.index U c k, hcert⟩

/-- Dropping an explicit standard clock `(c, k)`: a PA-provable certificate at
`index U c k` implies `Peano ⊢ satPsi/[↑U]`. -/
theorem pa_satPsi_of_pa_satCert_index (U c k : Nat)
    (hw : Peano ⊢ satCert/[(↑(PNP.CodedClockedFamily.index U c k) : ClosedTerm ℒₒᵣ)]) :
    Peano ⊢ satPsi/[(↑U : ClosedTerm ℒₒᵣ)] := by
  apply complete.{0} Peano _; intro M _ hM
  have hcert := Theory.Proof.sound pa_satCert_equiv hM
  have hpsiE := Theory.Proof.sound pa_satPsi_equiv hM
  have hwM := Theory.Proof.sound hw hM
  -- Transfer the standard pairing `index U c k = pack U c k` into an arbitrary `Peano` model `M` by Δ₀ absoluteness.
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

/-- An unconditional PA-provable SAT certificate `w : Nat` discharges all four
questions `OrdinaryQ1`, `OrdinaryQ2`, `OrdinaryQ3`, and `OrdinaryQ4`. -/
theorem pa_cert_imp_all_ordinaryQuestions {w : Nat}
    (hw : Peano ⊢ satCert/[(↑w : ClosedTerm ℒₒᵣ)]) :
    OrdinaryQ1 ∧ OrdinaryQ2 ∧ OrdinaryQ3 ∧ OrdinaryQ4 := by
  have h2 : OrdinaryQ2 := ordinaryQ2_iff_conditional_pa_cert.mpr ⟨w, mdp implyK hw⟩
  refine ⟨ordinaryQ2_imp_ordinaryQ1 h2, h2, fun _ => ⟨w, hw⟩, ?_⟩
  let U := w.unpair.1; let c := w.unpair.2.unpair.1; let k := w.unpair.2.unpair.2
  have hw' : Peano ⊢ satCert/[(↑(PNP.CodedClockedFamily.index U c k) : ClosedTerm ℒₒᵣ)] := by
    rwa [PNP.CodedClockedFamily.index, Nat.pair_unpair, Nat.pair_unpair]
  have hand := mdp (C_of_E_mpr (pa_correct_and_polytime_instance_iff_satPsi U))
    (pa_satPsi_of_pa_satCert_index U c k hw')
  exact ⟨U, mdp and₁ hand, mdp implyK (mdp and₂ hand)⟩

end PNP.SATQuestions
