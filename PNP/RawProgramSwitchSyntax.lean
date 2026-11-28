import PNP.ArithmeticRawProgramSwitch
import PNP.ExistentialClockErasure
import PNP.WitnessBoundedSwitch

/-! Supported visible-`∃ c k` `PrenexBounded` syntax and faithful `Heyting` consequences for
`ArithmeticRawProgramSwitch`, plus a `Primrec` witness-stage (`leastHitDef`) raw-program switch (`#57`). -/
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RawProgramSwitchSyntax
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Arithmetic.Bootstrapping
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.ArithmeticEvaluator PNP.LanguageTransport PNP.StandardRoot
open PNP.ArithmeticRawProgramDiagonal PNP.ArithmeticRawProgramSwitch PNP.BoundedTranslation
open PNP.ExistentialClockErasure PNP.ReadingTranslation PNP.WitnessBoundedTrigger PNP.WitnessBoundedSwitch
open PNP.FiniteObstruction (leastProof someProof boundedProofLE someProof_eval boundedProofLE_eval finite_obstruction_inclusive)
open Semiformula (eval_substs)

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

def notFastDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “e n. ∃ y t, !testWordDef.val y e n ∧ !powerDef.val t n 2 ∧ !evaluateDef.val 0 e y t”
def firstPositive : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “p e n. p ≤ n ∧ !fastDef.val e n ∧ ∀ j < n, (j < p ∨ !notFastDef.val e j)”
def firstNegative : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “p e n. n < p ∨ !notFastDef.val e n ∨ ∃ j < n, p ≤ j ∧ !fastDef.val e j”
def rawFamilyPositive : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “p x. ∃ e < p, ∃ n, !firstPositive.val p e n ∧ !testWordDef.val x e n ∧ ∃ t, !powerDef.val t n 2 ∧ !evaluateDef.val 1 e x t”
def rawFamilyNegative : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “p x. ∃ m, !lhDef.val m x ∧ ∀ e < p, ∀ n < m, (!firstNegative.val p e n ∨
    (∃ y, !testWordDef.val y e n ∧ ¬ x = y) ∨ (∃ t z, !powerDef.val t n 2 ∧ !evaluateDef.val z e x t ∧ ¬ z = 1))”

@[simp] theorem notFastDef_eval (e n : V) : notFastDef.val.Evalb ![e, n] ↔ ¬Fast e n := by
  simp [notFastDef, Fast, pos_iff_ne_zero, eq_comm]
@[simp] theorem firstPositive_eval (p e n : V) : firstPositive.val.Evalb ![p, e, n] ↔ First p e n := by
  simp [firstPositive, First, or_iff_not_imp_left]; exact fun _ _ => ⟨fun h j hp hj => h j hj hp, fun h j hj hp => h j hp hj⟩
@[simp] theorem firstNegative_eval (p e n : V) : firstNegative.val.Evalb ![p, e, n] ↔ ¬First p e n := by
  simp [firstNegative, First, not_and_or, or_iff_not_imp_left, and_left_comm]
@[simp] theorem rawFamilyPositive_eval (p x : V) : rawFamilyPositive.val.Evalb ![p, x] ↔ Family p x := by
  simp [rawFamilyPositive, Family, eq_comm]
  exact ⟨by rintro ⟨e, he, n, hf, hx, hv⟩; exact ⟨e, he, n, hf, hx, hx ▸ hv⟩,
    by rintro ⟨e, he, n, hf, hx, hv⟩; exact ⟨e, he, n, hf, hx, hx.symm ▸ hv⟩⟩
@[simp] theorem rawFamilyNegative_eval (p x : V) : rawFamilyNegative.val.Evalb ![p, x] ↔ ¬Family p x := by
  simp [rawFamilyNegative, eval_substs]; constructor
  · rintro h ⟨e, he, n, hfirst, rfl, heval⟩
    rcases h e he n (by rw [testWord_length]; exact lt_of_le_of_lt le_add_self (lt_add_one _)) with hf | hne | hne
    · exact hf hfirst
    · exact hne rfl
    · exact hne heval
  · intro hn e he n _; by_cases hf : First p e n
    · by_cases hx : x = testWord e n
      · exact Or.inr (Or.inr fun hz => hn ⟨e, he, n, hf, hx, hx ▸ hz⟩)
      · exact Or.inr (Or.inl hx)
    · exact Or.inl hf

private theorem cert_eval_iff {A : ArithmeticSemisentence 1} {e c k : V} :
    (certificate relation A).Evalb ![pack e c k] ↔
      ∀ x : V, (A.Evalb ![x] → evaluate e x (c * power (WordNormalization.length x + 1) k) = 2) ∧
        (¬A.Evalb ![x] → evaluate e x (c * power (WordNormalization.length x + 1) k) = 1) := by
  simp [certificate, eval_substs, Matrix.fun_eq_vec_three, one_add_one_eq_two]

def rawCertPi (Lpos Lneg : 𝚺ᴬ₁.Semisentence 1) : 𝚷ᴬ₁.Semisentence 3 := .mkPi
  “k c e. ∀ w, ¬!packDef.val w e c k ∨ ∀ x, (¬!Lpos.val x ∨ ¬!PNP.ArithmeticCertificateNormalForm.failureDef.val w x 1) ∧
    (¬!Lneg.val x ∨ ¬!PNP.ArithmeticCertificateNormalForm.failureDef.val w x 0)”

theorem exists_prenex_rawCert (L : ArithmeticSemisentence 1) (Lpos Lneg : 𝚺ᴬ₁.Semisentence 1)
    (hL : ∀ {M : Type} [ORingStructure M] [M↓[ℒₒᵣ] ⊧* Peano] (x : M),
      (Lpos.val.Evalb ![x] ↔ L.Evalb ![x]) ∧ (Lneg.val.Evalb ![x] ↔ ¬L.Evalb ![x])) :
    ∃ B : ArithmeticSemisentence 4, Bounded B ∧ Peano ⊢ ∀¹ (rawCertificate L 🡘 rawCert (∀¹ B)) := by
  obtain ⟨A, hA⟩ := ISigma1.exists_matrix_provable_pi (rawCertPi Lpos Lneg).pi_prop
  refine ⟨A.val, PNP.ArithmeticCertificateNormalForm.bounded_of_closure A.bounded, complete.{0} Peano _ fun M _ _ => ?_⟩
  have hs := Theory.Proof.sound (Entailment.WeakerThan.pbl hA : Peano ⊢ _) (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
  simp [models_iff, rawCert, -rawCertificate_eval] at hs ⊢; intro e
  rw [rawCertificate_eval]; refine exists_congr fun c => exists_congr fun k => ?_
  rw [← show (rawCertPi Lpos Lneg).val.Evalb ![k, c, e] ↔ ∀ x : M, A.val.Evalb ![x, k, c, e] by
      simpa [Semiformula.Evalb, Matrix.fun_eq_vec_four] using hs ![k, c, e], cert_eval_iff]
  simp [rawCertPi, eval_substs, Matrix.constant_eq_singleton, Matrix.fun_eq_vec_three, Matrix.fun_eq_vec_four,
    or_iff_not_imp_left, not_not, one_add_one_eq_two, fun x => (hL x).1, fun x => (hL x).2]

private theorem transport_raw_switch {A B : ArithmeticSemisentence 1}
    (heq : Peano ⊢ ∀¹ (A 🡘 B)) (hex : Peano ⊢ ∃¹ A) (hno : ∀ e : Nat, Peano ⊬ A/[(↑e : ClosedTerm ℒₒᵣ)]) :
    (Peano ⊢ ∃¹ B) ∧ ∀ e : Nat, Peano ⊬ B/[(↑e : ClosedTerm ℒₒᵣ)] :=
  ⟨(Entailment.iff_of_E <| complete.{0} Peano _ fun M _ hM => by
      have hs := Theory.Proof.sound heq hM; simp [models_iff] at hs ⊢; exact exists_congr hs).mp hex,
   fun e hb => hno e <| (Entailment.iff_of_E <| complete.{0} Peano _ fun M _ hM => by
      have hs := Theory.Proof.sound heq hM
      simp [models_iff] at hs; simpa [models_iff, eval_substs, Matrix.constant_eq_singleton] using hs (ORingStructure.numeral e)).mpr hb⟩

/-! ### Part A: Original `ArithmeticRawProgramSwitch.matrix` -/
noncomputable def origLanguagePositive : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “x. ∃ n, !lhDef.val n x ∧ ∃ p <⁺ n, !leastProof.sigma p ∧ !rawFamilyPositive.val p x”
noncomputable def origLanguageNegative : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “x. ∃ n, !lhDef.val n x ∧ ∀ p <⁺ n, (¬!leastProof.pi p ∨ !rawFamilyNegative.val p x)”

theorem exists_orig_matrix : ∃ B : ArithmeticSemisentence 4, Bounded B ∧ Peano ⊢ ∀¹ (ArithmeticRawProgramSwitch.matrix 🡘 rawCert (∀¹ B)) :=
  exists_prenex_rawCert ArithmeticRawProgramSwitch.language origLanguagePositive origLanguageNegative fun {M} _ _ x => by
    have hpi (p : M) : leastProof.pi.val.Evalb ![p] ↔ leastProof.sigma.val.Evalb ![p] := by simp [leastProof]
    rw [show ArithmeticRawProgramSwitch.language.Evalb ![x] ↔ ∃ p ≤ lh x, leastProof.sigma.val.Evalb ![p] ∧ Family p x by
      simp [ArithmeticRawProgramSwitch.language, boundedSwitched, eval_substs, Matrix.fun_eq_vec_two]]
    exact ⟨by simp [origLanguagePositive, eval_substs, Matrix.fun_eq_vec_two],
      by simp [origLanguageNegative, eval_substs, Matrix.fun_eq_vec_two, hpi, not_exists, not_and, or_iff_not_imp_left]⟩

noncomputable def origBoundedMatrix : ArithmeticSemisentence 4 := Classical.choose exists_orig_matrix
noncomputable def M_orig : ArithmeticSemisentence 3 := ∀¹ origBoundedMatrix
theorem origBoundedMatrix_supported : Bounded origBoundedMatrix := (Classical.choose_spec exists_orig_matrix).1
theorem M_orig_supported : PrenexBounded M_orig := .universal (.matrix origBoundedMatrix_supported)
theorem pa_orig_matrix_equiv : Peano ⊢ ∀¹ (ArithmeticRawProgramSwitch.matrix 🡘 rawCert M_orig) := (Classical.choose_spec exists_orig_matrix).2
theorem orig_classical_switch [Entailment.Consistent Peano] :
    (Peano ⊢ ∃¹ (rawCert M_orig)) ∧ ∀ e : Nat, Peano ⊬ (rawCert M_orig)/[(↑e : ClosedTerm ℒₒᵣ)] :=
  transport_raw_switch pa_orig_matrix_equiv pa_solver_exists no_named_program
theorem orig_faithful_consequences [Entailment.Consistent Peano] :
    (Heyting ⊢ ∼∼(∃¹ (intuitionisticReading (rawCert M_orig)))) ∧ (Heyting ⊬ ∃¹ (intuitionisticReading (rawCert M_orig))) ∧
    (Heyting ⊬ (∼∼(∃¹ (intuitionisticReading (rawCert M_orig))) 🡒 ∃¹ (intuitionisticReading (rawCert M_orig)))) :=
  rawCert_faithful_consequences M_orig M_orig_supported orig_classical_switch.1 orig_classical_switch.2
theorem orig_negative_consequences [Entailment.Consistent Peano] :
    (Heyting ⊢ ∼∼(∃¹ (rawCert M_orig)ᴺ)) ∧ (Heyting ⊬ ∃¹ (rawCert M_orig)ᴺ) ∧ (Heyting ⊬ (∼∼(∃¹ (rawCert M_orig)ᴺ) 🡒 ∃¹ (rawCert M_orig)ᴺ)) :=
  rawCert_negative_consequences M_orig orig_classical_switch.1 orig_classical_switch.2

/-! ### Part B: Separate `Primrec` Witness-Stage (`leastHitDef`) Raw-Program Switch -/
noncomputable def witnessRawLanguage (xs : List Bool) : Bool :=
  (List.range (xs.length + 1)).any fun r => leastHit r && PNP.RawProgramDiagonal.language r xs
noncomputable def witnessRawLanguageDef : ArithmeticSemisentence 1 :=
  “x. ∃ n, !lhDef.val n x ∧ ∃ r <⁺ n, !leastHitDef.val r ∧ !familyDef r x”
noncomputable def witnessLanguagePositive : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “x. ∃ n, !lhDef.val n x ∧ ∃ r <⁺ n, !leastHitDef.val r ∧ !rawFamilyPositive.val r x”
noncomputable def witnessLanguageNegative : 𝚺ᴬ₁.Semisentence 1 := .mkSigma
  “x. ∃ n, !lhDef.val n x ∧ ∀ r <⁺ n, (¬!leastHitDef.val r ∨ !rawFamilyNegative.val r x)”
noncomputable def witnessLanguagePi : 𝚷ᴬ₁.Semisentence 1 := .mkPi “x. ¬!witnessLanguageNegative.val x”
noncomputable def witnessRawCert : ArithmeticSemisentence 1 := rawCertificate witnessRawLanguageDef

@[simp] theorem witnessRawLanguageDef_eval (x : V) : witnessRawLanguageDef.Evalb ![x] ↔ ∃ r : V, r ≤ lh x ∧ leastHitDef.val.Evalb ![r] ∧ Family r x := by
  simp [witnessRawLanguageDef, -leastHitDef_eval, eval_substs, Matrix.fun_eq_vec_two, Matrix.constant_eq_singleton]
@[simp] theorem witnessLanguagePositive_eval (x : V) : witnessLanguagePositive.val.Evalb ![x] ↔ witnessRawLanguageDef.Evalb ![x] := by
  simp [witnessLanguagePositive, -leastHitDef_eval, eval_substs, Matrix.fun_eq_vec_two]
@[simp] theorem witnessLanguageNegative_eval (x : V) : witnessLanguageNegative.val.Evalb ![x] ↔ ¬witnessRawLanguageDef.Evalb ![x] := by
  rw [witnessRawLanguageDef_eval]; simp [witnessLanguageNegative, -leastHitDef_eval, not_exists, not_and, or_iff_not_imp_left, eval_substs, Matrix.fun_eq_vec_two]
theorem witnessRawLanguage_at_least {r : V} (hr : leastHitDef.val.Evalb ![r]) (x : V) : witnessRawLanguageDef.Evalb ![x] ↔ Family r x := by
  rw [witnessRawLanguageDef_eval]
  exact ⟨by rintro ⟨s, _, hs, hx⟩; exact leastHit_unique hs hr ▸ hx,
    by rintro ⟨e, he, n, hfirst, rfl, heval⟩; exact ⟨r, by rw [testWord_length]; exact hfirst.1.trans (le_add_self.trans le_self_add), hr, e, he, n, hfirst, rfl, heval⟩⟩
theorem witnessRawLanguage_without_hit (h : ¬∃ p : V, Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : V)) (x : V) : ¬witnessRawLanguageDef.Evalb ![x] :=
  fun hx => ((witnessRawLanguageDef_eval x).mp hx).elim fun r hr => h ((exists_hit_iff_proof (V := V)).mp ⟨r, ((leastHitDef_eval r).mp hr.2.1).1⟩)

theorem pa_witnessRawLanguage_delta1 : Peano ⊢ ∀¹
    ((witnessRawLanguageDef 🡘 witnessLanguagePositive.val) ⋏ (witnessRawLanguageDef 🡘 witnessLanguagePi.val)) :=
  complete.{0} Peano _ fun _ _ _ => by simp [models_iff, witnessLanguagePi, not_not, witnessLanguagePositive_eval, witnessLanguageNegative_eval, -witnessRawLanguageDef_eval]

theorem witnessRawLanguage_primrec : Primrec witnessRawLanguage := by
  classical
  have hr : PrimrecRel (fun (xs : List Bool) (r : Nat) => leastHit r = true ∧ PNP.RawProgramDiagonal.language r xs = true) :=
    (Primrec.eq.comp (leastHit_primrec.comp Primrec.snd) (Primrec.const true)).and
      (Primrec.eq.comp (PNP.RawProgramDiagonal.language_primrec.comp Primrec.snd Primrec.fst) (Primrec.const true))
  exact (PrimrecPred.exists_lt' (Primrec.nat_add.comp Primrec.list_length (Primrec.const 1)) hr).decide.of_eq
    fun xs => Bool.eq_iff_iff.mpr (by simp [witnessRawLanguage])

theorem witnessRawLanguage_correspondence (xs : List Bool) :
    witnessRawLanguage xs = true ↔ witnessRawLanguageDef.Evalb ![encodeWord (V := Nat) xs] := by
  rw [witnessRawLanguageDef_eval]; simp [witnessRawLanguage, encodeWord_length, -leastHitDef_eval, -hitDef_eval,
    ← leastHit_iff, ← familyDef_eval, family_external, Nat.lt_succ_iff, Arithmetic.le_def, Nat.le_iff_lt_or_eq, or_comm]

theorem witnessRawLanguageDef_nat_empty [Entailment.Consistent Peano] (x : Nat) : ¬witnessRawLanguageDef.Evalb ![x] :=
  witnessRawLanguage_without_hit ((standard_consistent Peano).mpr inferInstance) x
theorem witnessRawLanguage_empty [Entailment.Consistent Peano] (xs : List Bool) : witnessRawLanguage xs = false :=
  Bool.eq_false_iff.mpr fun h => witnessRawLanguageDef_nat_empty _ ((witnessRawLanguage_correspondence xs).mp h)

theorem pa_witnessRawCert_exists : Peano ⊢ ∃¹ witnessRawCert := complete.{0} Peano _ fun M _ _ => by
  simp only [models_iff, Semiformula.eval_ex, Matrix.constant_eq_singleton, witnessRawCert]
  by_cases h : ∃ p : M, Proof Peano p (⌜(⊥ : ArithmeticSentence)⌝ : M)
  · obtain ⟨r, hr⟩ := exists_leastHit h; obtain ⟨e, he⟩ := ArithmeticRectangularSolver.raw_solver_exists (V := M) r
    exact ⟨e, (rawCertificate_eval _ _).mpr ⟨1, 1, cert_eval_iff.mpr fun x => by simpa only [witnessRawLanguage_at_least hr, power_one, one_mul] using he x⟩⟩
  · obtain ⟨e, he⟩ : ∃ e : M, (rawCertificate emptyLanguage).Evalb ![e] := by
      simpa [models_iff, baseline] using Theory.Proof.sound ArithmeticRawProgramSwitch.pa_baseline_solvable (inferInstance : M↓[ℒₒᵣ] ⊧* Peano)
    obtain ⟨c, k, hck⟩ := (rawCertificate_eval _ _).mp he
    exact ⟨e, (rawCertificate_eval _ _).mpr ⟨c, k, cert_eval_iff.mpr fun x => by simpa [emptyLanguage, witnessRawLanguage_without_hit h] using cert_eval_iff.mp hck x⟩⟩

theorem named_witnessRawCert_forces_cutoff (e : Nat) : Peano ⊢ witnessRawCert/[(↑e : ClosedTerm ℒₒᵣ)] 🡒 (someProof 🡒 boundedProofLE e) :=
  complete.{0} Peano _ fun M _ _ => by
    simp [models_iff, witnessRawCert, someProof_eval, boundedProofLE_eval, eval_substs, Matrix.constant_eq_singleton, -witnessRawLanguageDef_eval, -rawCertificate_eval]
    intro he p hp; obtain ⟨c, k, hck⟩ := (rawCertificate_eval _ (ORingStructure.numeral e)).mp he; obtain ⟨r, hr⟩ := exists_leastHit ⟨p, hp⟩
    have hbound : r ≤ ORingStructure.numeral e := by
      by_contra hn; exact defeats_all_clocks r (ORingStructure.numeral e) c k (lt_of_not_ge hn) fun x => by simpa only [witnessRawLanguage_at_least hr] using cert_eval_iff.mp hck x
    obtain ⟨q, hqr, hq⟩ := hit_implies_proof r ((leastHitDef_eval r).mp hr).1; exact ⟨q, hqr.trans hbound, hq⟩

theorem no_named_witnessRawCert [Entailment.Consistent Peano] (e : Nat) : Peano ⊬ witnessRawCert/[(↑e : ClosedTerm ℒₒᵣ)] :=
  finite_obstruction_inclusive _ e (named_witnessRawCert_forces_cutoff e)
theorem witness_raw_switch [Entailment.Consistent Peano] :
    (Peano ⊢ ∃¹ witnessRawCert) ∧ ∀ e : Nat, Peano ⊬ witnessRawCert/[(↑e : ClosedTerm ℒₒᵣ)] := ⟨pa_witnessRawCert_exists, no_named_witnessRawCert⟩

theorem exists_witness_matrix : ∃ B : ArithmeticSemisentence 4, Bounded B ∧ Peano ⊢ ∀¹ (witnessRawCert 🡘 rawCert (∀¹ B)) :=
  exists_prenex_rawCert witnessRawLanguageDef witnessLanguagePositive witnessLanguageNegative fun x => ⟨witnessLanguagePositive_eval x, witnessLanguageNegative_eval x⟩
noncomputable def witnessBoundedMatrix : ArithmeticSemisentence 4 := Classical.choose exists_witness_matrix
noncomputable def M_witness : ArithmeticSemisentence 3 := ∀¹ witnessBoundedMatrix
theorem witnessBoundedMatrix_supported : Bounded witnessBoundedMatrix := (Classical.choose_spec exists_witness_matrix).1
theorem M_witness_supported : PrenexBounded M_witness := .universal (.matrix witnessBoundedMatrix_supported)
theorem pa_witness_matrix_equiv : Peano ⊢ ∀¹ (witnessRawCert 🡘 rawCert M_witness) := (Classical.choose_spec exists_witness_matrix).2
theorem witness_classical_switch [Entailment.Consistent Peano] :
    (Peano ⊢ ∃¹ (rawCert M_witness)) ∧ ∀ e : Nat, Peano ⊬ (rawCert M_witness)/[(↑e : ClosedTerm ℒₒᵣ)] :=
  transport_raw_switch pa_witness_matrix_equiv pa_witnessRawCert_exists no_named_witnessRawCert
theorem witness_faithful_consequences [Entailment.Consistent Peano] :
    (Heyting ⊢ ∼∼(∃¹ (intuitionisticReading (rawCert M_witness)))) ∧ (Heyting ⊬ ∃¹ (intuitionisticReading (rawCert M_witness))) ∧
    (Heyting ⊬ (∼∼(∃¹ (intuitionisticReading (rawCert M_witness))) 🡒 ∃¹ (intuitionisticReading (rawCert M_witness)))) :=
  rawCert_faithful_consequences M_witness M_witness_supported witness_classical_switch.1 witness_classical_switch.2
theorem witness_negative_consequences [Entailment.Consistent Peano] :
    (Heyting ⊢ ∼∼(∃¹ (rawCert M_witness)ᴺ)) ∧ (Heyting ⊬ ∃¹ (rawCert M_witness)ᴺ) ∧ (Heyting ⊬ (∼∼(∃¹ (rawCert M_witness)ᴺ) 🡒 ∃¹ (rawCert M_witness)ᴺ)) :=
  rawCert_negative_consequences M_witness witness_classical_switch.1 witness_classical_switch.2

end PNP.RawProgramSwitchSyntax
