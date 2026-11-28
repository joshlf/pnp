import PNP.NumericValidation
import PNP.NumericSearchTarget
import Mathlib.Computability.RE
import Mathlib.Computability.PartrecCode

/-!
# Computable Totalization of Guarded Witness Extraction

This module composes the primitive recursive certificate validator
(`PNP.NumericValidation.primrec_valid`), the computable search-target encoder
(`PNP.NumericSearchTarget.target_computable`), and the partial recursive witness
search (`EffectiveWitnessSearch.search_partrec`) to prove that
`PNP.NumericAnnotatedChecker.guardedSearch` is partial recursive
(`partrec_guardedSearch`) and that its totalized value `extract : Nat → Nat` is
computable (`extract_computable`) and realized by a `Nat.Partrec.Code` program
(`extract_program`).

## Behavior of `extract`

- On any malformed or rejected certificate code (`valid q = false`),
  `extract q = 0`.
- On any accepted certificate code (`valid q = true`), `extract q = i + 1`
  where `i.unpair.1` is a witness numeral and `i.unpair.2` is a `Proof Peano`
  code for the substituted numeral instance `(searchMatrix c)/[↑i.unpair.1]`
  (`extract_accepted_proof`).

## Scope & Limits

`extract_computable` and `extract_program` are metatheoretic existence and
computability results: they do not emit a concrete program index numeral, do not
provide a primitive-recursive or polynomial extraction runtime bound, and do not
prove totality of `extract` internally inside PA.
-/
namespace PNP.NumericSearchTotalizer
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping
open FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open NumericAnnotatedChecker AnnotatedHeytingChecker
set_option maxHeartbeats 1000000

/-- Rewrites `guardedSearch q` as a conditional branching on
`NumericAnnotatedChecker.valid q` using any `target` function that agrees with
`⌜searchMatrix c⌝` on parsed certificates. -/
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

/-- Totalized value of `guardedSearch q`, extracting the guaranteed output via
metatheoretic termination `guardedSearch_total q`. -/
noncomputable def extract (q : Nat) : Nat :=
  (guardedSearch q).get (guardedSearch_total q)

/-- `extract q` is the unique value produced by `guardedSearch q`. -/
theorem extract_mem (q : Nat) : extract q ∈ guardedSearch q :=
  Part.get_mem (guardedSearch_total q)

/-- `guardedSearch q` is identically `Part.some (extract q)`. -/
theorem guardedSearch_eq_some_extract (q : Nat) :
    guardedSearch q=Part.some (extract q) := Part.eq_some_iff.mpr (extract_mem q)

/-- Every certificate rejected by `valid` produces `extract q = 0`. -/
theorem extract_rejected (q : Nat) (h : NumericAnnotatedChecker.valid q=false) : extract q=0 := by
  have hm := extract_mem q
  rw [rejected_search_zero q h] at hm
  exact Part.mem_some_iff.mp hm

/-- Every unparseable certificate code produces `extract q = 0`. -/
theorem extract_malformed (q : Nat) (h : decodeCertificate q=none) : extract q=0 :=
  extract_rejected q (by simp [NumericAnnotatedChecker.valid,h])

/-- Every accepted certificate produces `extract q = i + 1` where `i` satisfies
`EffectiveWitnessSearch.Candidate ⌜searchMatrix c⌝ i` for the decoded
certificate `c`. -/
theorem extract_accepted (q : Nat) (h : NumericAnnotatedChecker.valid q=true) :
    ∃ c : Certificate, ∃ i : Nat,
      decodeCertificate q=some c ∧ extract q=i+1 ∧
      EffectiveWitnessSearch.Candidate (⌜searchMatrix c⌝ : Nat) i :=
  accepted_search_result q (extract q) h (extract_mem q)

/-- Every accepted certificate yields a strictly positive `extract q`. -/
theorem extract_accepted_positive (q : Nat) (h : NumericAnnotatedChecker.valid q=true) :
    0<extract q := by
  obtain ⟨_,i,_,hi,_⟩ := extract_accepted q h
  omega

/-- `extract q = 0` holds if and only if `valid q = false`. -/
theorem extract_eq_zero_iff (q : Nat) :
    extract q=0 ↔ NumericAnnotatedChecker.valid q=false := by
  cases hv : NumericAnnotatedChecker.valid q with
  | false => simp [extract_rejected q hv]
  | true => simp [Nat.ne_of_gt (extract_accepted_positive q hv)]

/-- Unpacks `extract_accepted` into an explicit `Proof Peano` derivation of the
mode-specific numeral instance `(searchMatrix c)/[↑i.unpair.1]` with proof code
`i.unpair.2`. -/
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

/-- `guardedSearch` is partial recursive, discharging all validator and
target-encoding obligations via `NumericValidation` and `NumericSearchTarget`. -/
theorem partrec_guardedSearch : Partrec guardedSearch :=
  guardedSearch_composition NumericSearchTarget.target
    (fun _ _ h => NumericSearchTarget.target_of_parsed h)
    NumericValidation.primrec_valid.to_comp NumericSearchTarget.target_computable

/-- `extract` is a total computable function (derived by combining
`partrec_guardedSearch` with metatheoretic totality `guardedSearch_total`).
This does not assert a primitive-recursive runtime bound. -/
theorem extract_computable : Computable extract :=
  partrec_guardedSearch.of_eq_tot extract_mem

/-- Existence of a `Nat.Partrec.Code` program evaluating to `guardedSearch q`
on every raw input `q`. Does not emit a concrete program index numeral. -/
theorem guardedSearch_program : ∃ program : Nat.Partrec.Code, ∀ q,
    Nat.Partrec.Code.eval program q=guardedSearch q :=
  guarded_program_of_partrec partrec_guardedSearch

/-- Existence of a `Nat.Partrec.Code` program halting with `Part.some (extract q)`
on every raw input `q` (malformed, rejected, or accepted). -/
theorem extract_program : ∃ program : Nat.Partrec.Code, ∀ q,
    Nat.Partrec.Code.eval program q=Part.some (extract q) := by
  obtain ⟨program,hp⟩ := guardedSearch_program
  exact ⟨program,fun q => (hp q).trans (guardedSearch_eq_some_extract q)⟩

end PNP.NumericSearchTotalizer
