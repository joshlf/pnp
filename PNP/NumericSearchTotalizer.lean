import PNP.NumericValidation
import PNP.NumericSearchTarget
import Mathlib.Computability.RE
import Mathlib.Computability.PartrecCode

/-! Totalization of the original guarded witness search. The result is the
original search's value on every raw input. Existence of a partial-recursive
program below is not the emission of a numerical program index, an extraction
runtime bound, or an internal PA proof of totality. -/
namespace PNP.NumericSearchTotalizer
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open NumericAnnotatedChecker AnnotatedHeytingChecker
set_option maxHeartbeats 1000000

/-- Equality for any target-code implementation agreeing with the parsed
certificate. The final computability proof instantiates this with the concrete
numerical target module, so no target interface remains a hypothesis. -/
private theorem guardedSearch_as_cond (target : Nat → Nat)
    (htarget : ∀ q c, decodeCertificate q=some c → target q=(⌜searchMatrix c⌝ : Nat))
    (q : Nat) :
    cond (NumericAnnotatedChecker.valid q)
      ((EffectiveWitnessSearch.search (target q)).map Nat.succ) (Part.some 0)=
      guardedSearch q := by
  cases hd : decodeCertificate q with
  | none => simp [NumericAnnotatedChecker.valid,guardedSearch,hd]
  | some c =>
    rw [htarget q c hd]
    simp [NumericAnnotatedChecker.valid,guardedSearch,hd,Bool.cond_eq_ite]

private theorem guardedSearch_composition (target : Nat → Nat)
    (htarget : ∀ q c, decodeCertificate q=some c → target q=(⌜searchMatrix c⌝ : Nat))
    (hv : Computable NumericAnnotatedChecker.valid) (ht : Computable target) :
    Partrec guardedSearch := by
  have hs : Partrec (fun q : Nat => (EffectiveWitnessSearch.search (target q)).map Nat.succ) :=
    (EffectiveWitnessSearch.search_partrec.comp ht).map
      ((Primrec.succ.comp Primrec.snd).to_comp.to₂)
  exact (Partrec.cond hv hs (Computable.const 0)).of_eq (guardedSearch_as_cond target htarget)

/-- The exact value of the already-total original guarded search. -/
noncomputable def extract (q : Nat) : Nat :=
  (guardedSearch q).get (guardedSearch_total q)

theorem extract_mem (q : Nat) : extract q ∈ guardedSearch q :=
  Part.get_mem (guardedSearch_total q)

theorem guardedSearch_eq_some_extract (q : Nat) :
    guardedSearch q=Part.some (extract q) := Part.eq_some_iff.mpr (extract_mem q)

theorem extract_rejected (q : Nat) (h : NumericAnnotatedChecker.valid q=false) : extract q=0 := by
  have hm := extract_mem q
  rw [rejected_search_zero q h] at hm
  exact Part.mem_some_iff.mp hm

theorem extract_malformed (q : Nat) (h : decodeCertificate q=none) : extract q=0 :=
  extract_rejected q (by simp [NumericAnnotatedChecker.valid,h])

/-- Every accepted output contains an index plus one, with the original
mode-specific matrix and a genuine PA proof predicate, not a truth surrogate. -/
theorem extract_accepted (q : Nat) (h : NumericAnnotatedChecker.valid q=true) :
    ∃ c : Certificate, ∃ i : Nat,
      decodeCertificate q=some c ∧ extract q=i+1 ∧
      EffectiveWitnessSearch.Candidate (⌜searchMatrix c⌝ : Nat) i :=
  accepted_search_result q (extract q) h (extract_mem q)

theorem extract_accepted_positive (q : Nat) (h : NumericAnnotatedChecker.valid q=true) :
    0<extract q := by
  obtain ⟨_,i,_,hi,_⟩ := extract_accepted q h
  omega

theorem extract_eq_zero_iff (q : Nat) :
    extract q=0 ↔ NumericAnnotatedChecker.valid q=false := by
  cases hv : NumericAnnotatedChecker.valid q with
  | false => simp [extract_rejected q hv]
  | true => simp [Nat.ne_of_gt (extract_accepted_positive q hv)]

/-- The pair projections are the witness numeral and its actual PA proof code. -/
theorem extract_accepted_proof (q : Nat) (h : NumericAnnotatedChecker.valid q=true) :
    ∃ c : Certificate, ∃ i : Nat,
      decodeCertificate q=some c ∧ extract q=i+1 ∧
      Proof Peano i.unpair.2
        ⌜((searchMatrix c)/[(↑i.unpair.1 : ClosedTerm ℒₒᵣ)] : ArithmeticSentence)⌝ := by
  obtain ⟨c,i,hc,hi,hp⟩ := extract_accepted q h
  refine ⟨c,i,hc,hi,?_⟩
  simpa [EffectiveWitnessSearch.Candidate,EffectiveWitnessSearch.numeral_substitution_code] using hp

private theorem guarded_program_of_partrec (h : Partrec guardedSearch) :
    ∃ program : Nat.Partrec.Code, ∀ q, Nat.Partrec.Code.eval program q=guardedSearch q := by
  obtain ⟨program,hp⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp h)
  exact ⟨program,fun q => congrFun hp q⟩

/-- The original complete guarded search is partial recursive. All validator
and target-code obligations are discharged by their concrete implementations. -/
theorem partrec_guardedSearch : Partrec guardedSearch :=
  guardedSearch_composition NumericSearchTarget.target
    (fun _ _ h => NumericSearchTarget.target_of_parsed h)
    NumericValidation.primrec_valid.to_comp NumericSearchTarget.target_computable

/-- Metatheoretic totality upgrades the exact partial algorithm to a total
computable extractor; this is not a primitive-recursive extraction bound. -/
theorem extract_computable : Computable extract :=
  partrec_guardedSearch.of_eq_tot extract_mem

/-- Existence of an actual partial-recursive program implementing the original
function on every input. This theorem does not emit its encoded numeral. -/
theorem guardedSearch_program : ∃ program : Nat.Partrec.Code, ∀ q,
    Nat.Partrec.Code.eval program q=guardedSearch q :=
  guarded_program_of_partrec partrec_guardedSearch

/-- The same program halts with exactly the total extractor's output on all
raw inputs, including malformed and valid-but-rejected certificates. -/
theorem extract_program : ∃ program : Nat.Partrec.Code, ∀ q,
    Nat.Partrec.Code.eval program q=Part.some (extract q) := by
  obtain ⟨program,hp⟩ := guardedSearch_program
  exact ⟨program,fun q => (hp q).trans (guardedSearch_eq_some_extract q)⟩

end PNP.NumericSearchTotalizer
