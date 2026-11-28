import PNP.NegativeCertificates
import PNP.TranslationErasure
import Foundation.FirstOrder.Incompleteness.Speedup

/-!
Effective witness search using Peano Arithmetic's proof predicate and numeral
substitution on encoded arithmetic syntax.

The unbounded search `search` is partial on arbitrary formula codes; its
termination on HA-provable translated existentials (`search_domain_iff_heyting`)
and on stability instances (`conditional_search_domain_iff_stability`) is proved
from `NegativeCertificates`. No effective countermodels, normalization, internal
PA totality, or polynomial runtime bound is assumed.
-/

namespace PNP.EffectiveWitnessSearch
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

/-- Decode a search `index` via `Nat.unpair` into a numeral witness `index.unpair.1`
and a PA proof code `index.unpair.2` certifying `substNumeral formula index.unpair.1`. -/
noncomputable def Candidate (formula index : Nat) : Prop :=
  Proof Peano index.unpair.2 (substNumeral formula index.unpair.1)

/-- `Candidate` is a computable binary predicate on `(formula, index)`, because
`substNumeral` is `Σ₁`-definable (hence computable) and PA's `Proof` predicate
is computable. -/
lemma candidate_computable : ComputablePred (fun v : Nat × Nat => Candidate v.1 v.2) := by
  classical
  have hsubst : Computable₂ (substNumeral (V := Nat)) :=
    computable₂_iff_sigma1.mpr (by definability)
  have ht := hsubst.comp Computable.fst ((Primrec.fst.comp Primrec.unpair).to_comp.comp Computable.snd)
  have hp : Computable (fun v : Nat × Nat => v.2.unpair.2) :=
    (Primrec.snd.comp Primrec.unpair).to_comp.comp Computable.snd
  exact ((computablePred_proof (T := Peano)).decide.comp (hp.pair ht)).computablePred

/-- Unbounded partial search returning the least `index` satisfying
`Candidate formula index` via `Nat.rfind`. -/
noncomputable def search (formula : Nat) : Part Nat :=
  Nat.rfind (fun index => Part.some (@decide (Candidate formula index) (Classical.propDecidable _)))

/-- The partial witness search `search` is partial recursive (`Partrec`). -/
lemma search_partrec : Partrec search := by
  classical
  apply Partrec.rfind
  exact candidate_computable.decide

/-- `search formula` terminates iff some `index` satisfies `Candidate formula index`. -/
lemma search_dom (formula : Nat) : (search formula).Dom ↔ ∃ index, Candidate formula index := by
  change (∃ index, true ∈ Part.some (@decide (Candidate formula index) (Classical.propDecidable _)) ∧
    ∀ m : Nat, m < index → (Part.some (@decide (Candidate formula m) (Classical.propDecidable _))).Dom) ↔ _
  simp

/-- Any `index` returned by `search formula` satisfies `Candidate formula index`. -/
lemma search_sound (formula index : Nat) (h : index ∈ search formula) :
    Candidate formula index := by
  have := Nat.rfind_spec h
  simpa [search] using this

/-- Applying `substNumeral` to the Gödel code `⌜A⌝` produces the Gödel code of
the numeral instance `A/[↑n]`. -/
lemma numeral_substitution_code (A : ArithmeticSemisentence 1) (n : Nat) :
    substNumeral (⌜A⌝ : Nat) n = ⌜(A/[(↑n : ClosedTerm ℒₒᵣ)] : ArithmeticSentence)⌝ := by
  simp [substNumeral, Sentence.quote_def, Semiformula.quote_def,
    Rewriting.emb_subst_eq_subst_coe₁]

/-- `Candidate ⌜A⌝` has a solution iff some numeral instance `A/[↑n]` is
provable in `Peano`. -/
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

/-- The partial search terminates on `⌜A⌝` iff the negative-translated
existential `∃¹ Aᴺ` is provable in `StandardRoot.Heyting`. -/
theorem search_domain_iff_heyting (A : ArithmeticSemisentence 1) :
    (search (⌜A⌝ : Nat)).Dom ↔ PNP.StandardRoot.Heyting ⊢ ∃¹ Aᴺ := by
  rw [search_dom, exists_candidate_iff]
  exact (PNP.NegativeCertificates.negative_existential_iff_pa_certificate A).symm

/-- Any index returned by `search ⌜A⌝` unpacks into a standard numeral witness
`index.unpair.1` and a checked PA proof code `index.unpair.2` of its numeral
instance. -/
theorem returned_proof (A : ArithmeticSemisentence 1) (index : Nat)
    (h : index ∈ search (⌜A⌝ : Nat)) :
    Proof Peano index.unpair.2
      ⌜(A/[(↑index.unpair.1 : ClosedTerm ℒₒᵣ)] : ArithmeticSentence)⌝ := by
  simpa [Candidate, numeral_substitution_code] using search_sound (⌜A⌝ : Nat) index h

/-- `search` is realized by a concrete `Nat.Partrec.Code` program. -/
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

/-- Conditional target matrix `(∃ v, !A v) → !A n` used to search for
conditional PA certificates witnessing double-negation stability. -/
def conditionalMatrix (A : ArithmeticSemisentence 1) : ArithmeticSemisentence 1 :=
  “n. (∃ v, !A v) → !A n”

/-- PA provability of `(conditionalMatrix A)/[↑n]` is equivalent to PA
provability of `(∃¹ A) → A/[↑n]`. -/
lemma conditional_instance (A : ArithmeticSemisentence 1) (n : Nat) :
    (Peano ⊢ (conditionalMatrix A)/[(↑n : ClosedTerm ℒₒᵣ)]) ↔
      Peano ⊢ ((∃¹ A) 🡒 A/[(↑n : ClosedTerm ℒₒᵣ)]) := by
  apply Entailment.iff_of_E
  apply complete.{0} Peano _
  intro V _ _
  simp [models_iff, conditionalMatrix, Semiformula.eval_rew, Function.comp_def,
    Matrix.constant_eq_singleton]

/-- Running the same PA proof-code search on `⌜conditionalMatrix A⌝` terminates
iff the translated existential `∃¹ Aᴺ` is double-negation stable in Heyting
arithmetic, without assuming any separate conditional extraction principle. -/
theorem conditional_search_domain_iff_stability (A : ArithmeticSemisentence 1) :
    (search (⌜conditionalMatrix A⌝ : Nat)).Dom ↔
      PNP.StandardRoot.Heyting ⊢ (∼∼(∃¹ Aᴺ) 🡒 ∃¹ Aᴺ) := by
  rw [search_dom, exists_candidate_iff]
  exact (exists_congr (conditional_instance A)).trans
    (PNP.NegativeCertificates.stability_iff_conditional_pa_certificate A).symm

/-- For formulas `A` in the `UniversalQF` syntactic fragment, `search ⌜A⌝`
characterizes HA provability of the unwrapped existential
`∃¹ intuitionisticReading A`. -/
theorem search_domain_iff_unwrapped (A : ArithmeticSemisentence 1)
    (hA : PNP.TranslationErasure.UniversalQF A) :
    (search (⌜A⌝ : Nat)).Dom ↔
      PNP.StandardRoot.Heyting ⊢ ∃¹ PNP.StandardRoot.intuitionisticReading A :=
  (search_domain_iff_heyting A).trans
    (PNP.TranslationErasure.existential_provability_erasure A hA)

/-- For `A` in `UniversalQF`, conditional-certificate search characterizes
unwrapped double-negation stability in HA without assuming a translation
equivalence outside `UniversalQF`. -/
theorem conditional_search_domain_iff_unwrapped_stability
    (A : ArithmeticSemisentence 1) (hA : PNP.TranslationErasure.UniversalQF A) :
    (search (⌜conditionalMatrix A⌝ : Nat)).Dom ↔
      PNP.StandardRoot.Heyting ⊢
        (∼∼(∃¹ PNP.StandardRoot.intuitionisticReading A) 🡒
          ∃¹ PNP.StandardRoot.intuitionisticReading A) :=
  (conditional_search_domain_iff_stability A).trans
    (PNP.TranslationErasure.stability_provability_erasure A hA)

/-- Given a computable validator `valid` and formula decoder `formula` whose
accepted inputs provably witness `Heyting ⊢ ∃¹ (formula d)ᴺ`, unbounded PA
search can be totalized into a computable function returning a valid candidate
on accepted codes and `0` on rejected codes. Implementing a concrete numeric HA
proof validator remains an explicit obligation. -/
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
