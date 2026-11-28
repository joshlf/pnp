import PNP.NegativeCertificates
import PNP.TranslationErasure
import Foundation.FirstOrder.Incompleteness.Speedup

/-! Effective witness search using the actual PA proof predicate and numeral
substitution on encoded arithmetic syntax. The unbounded search is partial on
arbitrary formulas, and its termination on HA-provable translated existentials
is proved using the completed witness theorem. No effective countermodels,
normalization, internal PA totality, or polynomial runtime is assumed. -/

namespace PNP.EffectiveWitnessSearch
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- Decode a search index as a numeral witness and a real PA proof code. -/
noncomputable def Candidate (formula index : Nat) : Prop :=
  Proof Peano index.unpair.2 (substNumeral formula index.unpair.1)

lemma candidate_computable : ComputablePred (fun v : Nat × Nat => Candidate v.1 v.2) := by
  classical
  have hsubst : Computable₂ (substNumeral (V := Nat)) :=
    computable₂_iff_sigma1.mpr (by definability)
  have ht := hsubst.comp Computable.fst ((Primrec.fst.comp Primrec.unpair).to_comp.comp Computable.snd)
  have hp : Computable (fun v : Nat × Nat => v.2.unpair.2) :=
    (Primrec.snd.comp Primrec.unpair).to_comp.comp Computable.snd
  exact ((computablePred_proof (T := Peano)).decide.comp (hp.pair ht)).computablePred

noncomputable def search (formula : Nat) : Part Nat :=
  Nat.rfind (fun index => Part.some (@decide (Candidate formula index) (Classical.propDecidable _)))

lemma search_partrec : Partrec search := by
  classical
  apply Partrec.rfind
  exact candidate_computable.decide

lemma search_dom (formula : Nat) : (search formula).Dom ↔ ∃ index, Candidate formula index := by
  change (∃ index, true ∈ Part.some (@decide (Candidate formula index) (Classical.propDecidable _)) ∧
    ∀ m : Nat, m < index → (Part.some (@decide (Candidate formula m) (Classical.propDecidable _))).Dom) ↔ _
  simp

lemma search_sound (formula index : Nat) (h : index ∈ search formula) :
    Candidate formula index := by
  have := Nat.rfind_spec h
  simpa [search] using this

lemma numeral_substitution_code (A : ArithmeticSemisentence 1) (n : Nat) :
    substNumeral (⌜A⌝ : Nat) n = ⌜(A/[(↑n : ClosedTerm ℒₒᵣ)] : ArithmeticSentence)⌝ := by
  simp [substNumeral, Sentence.quote_def, Semiformula.quote_def,
    Rewriting.emb_subst_eq_subst_coe₁]

/-- The checker is connected to actual PA numeral-instance derivations. -/
lemma exists_candidate_iff (A : ArithmeticSemisentence 1) :
    (∃ index, Candidate (⌜A⌝ : Nat) index) ↔
      ∃ n : Nat, Peano ⊢ A/[(↑n : ClosedTerm ℒₒᵣ)] := by
  constructor
  · rintro ⟨index, hi⟩
    refine ⟨index.unpair.1, provable_iff_provable.mp ?_⟩
    refine ⟨index.unpair.2, ?_⟩
    simpa [Candidate, numeral_substitution_code] using hi
  · rintro ⟨n, hn⟩
    obtain ⟨q, hq⟩ := provable_iff_provable.mpr hn
    refine ⟨Nat.pair n q, ?_⟩
    simpa [Candidate, numeral_substitution_code] using hq

/-- The partial search terminates exactly on the translated existential
sentences provable in the explicit Heyting theory. -/
theorem search_domain_iff_heyting (A : ArithmeticSemisentence 1) :
    (search (⌜A⌝ : Nat)).Dom ↔ PNP.StandardRoot.Heyting ⊢ ∃¹ Aᴺ := by
  rw [search_dom, exists_candidate_iff]
  exact (PNP.NegativeCertificates.negative_existential_iff_pa_certificate A).symm

/-- Any returned pair contains both a standard witness and a checked actual
PA proof code of its numeral instance. -/
theorem returned_proof (A : ArithmeticSemisentence 1) (index : Nat)
    (h : index ∈ search (⌜A⌝ : Nat)) :
    Proof Peano index.unpair.2
      ⌜(A/[(↑index.unpair.1 : ClosedTerm ℒₒᵣ)] : ArithmeticSentence)⌝ := by
  simpa [Candidate, numeral_substitution_code] using search_sound (⌜A⌝ : Nat) index h

/-- The algorithm itself has a genuine partial-recursive program code. -/
theorem search_program : ∃ program : Nat.Partrec.Code, ∀ formula,
    Nat.Partrec.Code.eval program formula = search formula := by
  obtain ⟨program, hp⟩ := Nat.Partrec.Code.exists_code.1 search_partrec
  refine ⟨program, ?_⟩
  intro formula
  have h := congrFun hp formula
  have hmap : Part.map (Encodable.encode : Nat → Nat) (search formula) = search formula := by
    apply Part.ext
    intro n
    simp
  simpa only [Encodable.decode_nat, Part.coe_some, Part.bind_some, hmap] using h

/-- The conditional target matrix used by the stability extraction rule. -/
def conditionalMatrix (A : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  “n. (∃ v, !A v) → !A n”

lemma conditional_instance (A : ArithmeticSemisentence 1) (n : Nat) :
    (Peano ⊢ (conditionalMatrix A)/[(↑n : ClosedTerm ℒₒᵣ)]) ↔
      Peano ⊢ ((∃¹ A) 🡒 A/[(↑n : ClosedTerm ℒₒᵣ)]) := by
  apply Entailment.iff_of_E
  apply complete.{0} Peano _
  intro V _ _
  simp [models_iff, conditionalMatrix, Semiformula.eval_rew, Function.comp_def,
    Matrix.constant_eq_singleton]

/-- A second fully instantiated search termination theorem: the same real PA
checker searches conditional certificates exactly when the translated HA
existential is stable. No new conditional extraction principle is assumed. -/
theorem conditional_search_domain_iff_stability (A : ArithmeticSemisentence 1) :
    (search (⌜conditionalMatrix A⌝ : Nat)).Dom ↔
      PNP.StandardRoot.Heyting ⊢ (∼∼(∃¹ Aᴺ) 🡒 ∃¹ Aᴺ) := by
  rw [search_dom, exists_candidate_iff]
  exact (exists_congr (conditional_instance A)).trans
    (PNP.NegativeCertificates.stability_iff_conditional_pa_certificate A).symm

/-- The actual PA proof-code search also characterizes the faithful,
untranslated existential for the explicit universal/quantifier-free class. -/
theorem search_domain_iff_unwrapped (A : ArithmeticSemisentence 1)
    (hA : PNP.TranslationErasure.UniversalQF A) :
    (search (⌜A⌝ : Nat)).Dom ↔
      PNP.StandardRoot.Heyting ⊢ ∃¹ PNP.StandardRoot.intuitionisticReading A :=
  (search_domain_iff_heyting A).trans
    (PNP.TranslationErasure.existential_provability_erasure A hA)

/-- Conditional-certificate search characterizes unwrapped stability for the
same supported syntactic class, without an assumed translation equivalence. -/
theorem conditional_search_domain_iff_unwrapped_stability
    (A : ArithmeticSemisentence 1) (hA : PNP.TranslationErasure.UniversalQF A) :
    (search (⌜conditionalMatrix A⌝ : Nat)).Dom ↔
      PNP.StandardRoot.Heyting ⊢
        (∼∼(∃¹ PNP.StandardRoot.intuitionisticReading A) 🡒
          ∃¹ PNP.StandardRoot.intuitionisticReading A) :=
  (conditional_search_domain_iff_stability A).trans
    (PNP.TranslationErasure.stability_provability_erasure A hA)

/-- Given a computable validator and formula decoder, whose valid inputs
really prove translated HA existentials, unbounded PA witness search can be
totalized on all input codes. This proves the search construction; a concrete
numeric HA proof validator is still an explicit implementation obligation. -/
theorem total_extractor_of_validator
    (valid : Nat → Bool) (formula : Nat → ArithmeticSemisentence 1)
    (hv : Computable valid) (hf : Computable formula)
    (hsound : ∀ d, valid d = true → PNP.StandardRoot.Heyting ⊢ ∃¹ (formula d)ᴺ) :
    ∃ extract : Nat → Nat, Computable extract ∧
      (∀ d, valid d = true → Candidate (⌜formula d⌝ : Nat) (extract d)) ∧
      (∀ d, valid d = false → extract d = 0) := by
  classical
  let P : Nat → Nat → Prop := fun d i => valid d = false ∨ Candidate (⌜formula d⌝ : Nat) i
  have hquote : Computable (fun d => (⌜formula d⌝ : Nat)) :=
    Sentence.primrec_quote_natCast.to_comp.comp hf
  have hc : ComputablePred (fun v : Nat × Nat => Candidate (⌜formula v.1⌝ : Nat) v.2) :=
    (candidate_computable.decide.comp ((hquote.comp Computable.fst).pair Computable.snd)).computablePred
  have hp : ComputablePred (fun v : Nat × Nat => P v.1 v.2) := by
    apply Computable.computablePred
    simpa [P] using Primrec.or.to_comp.comp
      (Primrec.not.to_comp.comp (hv.comp Computable.fst)) hc.decide
  have hex : ∀ d, ∃ i, P d i := by
    intro d
    cases he : valid d with
    | false => exact ⟨0, Or.inl he⟩
    | true =>
        obtain ⟨i, hi⟩ := (search_dom _).mp ((search_domain_iff_heyting _).mpr (hsound d he))
        exact ⟨i, Or.inr hi⟩
  refine ⟨fun d => Nat.find (hex d), Computable.find hp hex, ?_, ?_⟩
  · intro d hd
    have hs := Nat.find_spec (hex d)
    exact hs.resolve_left (by simp [hd])
  · intro d hd
    exact Nat.eq_zero_of_le_zero (Nat.find_min' (hex d) (Or.inl hd))

end PNP.EffectiveWitnessSearch
