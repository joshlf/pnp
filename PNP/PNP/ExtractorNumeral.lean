import PNP.NumericValidatorCode
import PNP.ComputablePeanoProof
import PNP.NumericSearchTotalizer

/-!
# Concrete `Nat.Partrec.Code` and Gödel Numeral for the Guarded Witness Extractor (`PNP.ExtractorNumeral`)

This module reifies the guarded witness extractor `NumericSearchTotalizer.extract`
as concrete, axiom-free (`Lean.collectAxioms = #[]`) `PrimrecAST` and
`Nat.Partrec.Code` terms together with an explicit structural Gödel numeral:

1. **Mode-specific search target (`targetAST`, `targetNat`, `targetCode`)**:
   Reifies `NumericSearchTarget.target` as a pure `PrimrecAST` and compiled
   `Nat.Partrec.Code` that maps a raw numeric certificate `q` to the Gödel code
   of `AnnotatedHeytingChecker.searchMatrix c` (the existential matrix or its
   conditional stability matrix, depending on `c.mode`), or `0` when malformed.
2. **PA witness-candidate recognizer and search (`candidatePredAST`,
   `candidatePredNat`, `searchCode`)**: Recognizes pairs `(formula, index)`
   where `index.unpair.2` is a `Peano` proof code of
   `substNumeral formula index.unpair.1`, and compiles unbounded `rfind'` search
   into `searchCode : Nat.Partrec.Code` implementing `EffectiveWitnessSearch.search`.
3. **Total guarded extractor and explicit Gödel numeral (`extractorCode`,
   `encodeCodeNat`, `extractorCodeNumeral`, `extractedWitness`,
   `extractedProofCode`)**: Guards `searchCode ∘ targetCode` with
   `validRawCode` via `condZeroCode`, returning `0` on every rejected/malformed
   input and `i + 1` (with witness `i.unpair.1` and PA proof code `i.unpair.2`)
   on every accepted annotated Heyting certificate. `encodeCodeNat` computes
   `Encodable.encode` structurally without `Classical.choice`, giving the
   concrete numeral `extractorCodeNumeral : Nat`.
4. **End-to-end soundness and rejection corollaries**: Proves totality
   (`extractorCode_dom`), exact rejection (`extractorCode_eval_zero_iff`),
   mode-specific PA provability (`extractorCode_sound_existential`,
   `extractorCode_sound_stability`), and a concrete non-vacuity witness on
   `truthCertificate` (`extractorCode_truthCertificate`).
-/

namespace PNP.ExtractorNumeral

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.Arithmetic.Bootstrapping FFL.FirstOrder.Arithmetic.Bootstrapping.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ReifiedPartrec
open PNP.NumericValidatorCode (certificateOkAST evalAST_certificateOkAST
  modeRawAST evalAST_modeRawAST matrixCodeRawAST evalAST_matrixCodeRawAST
  validRawCode validRawCode_eval_valid)
open PNP.ComputablePeanoProof (conditionalCodeAST conditionalCodeNat conditionalCodeNat_eq
  substNumeralAST substNumeralNat checkProofPeanoAST evalAST_checkProofPeanoAST
  checkProofPeanoNat checkProofPeanoNat_iff checkProofPeanoNat_candidate_iff)
open Nat.Partrec (Code)
open PNP.AnnotatedHeytingChecker (Certificate)

/-! ### 1. Reified Mode-Specific Search Target (`targetAST`, `targetNat`, `targetCode`) -/

/-- Axiom-free (`Lean.collectAxioms = #[]`) `PrimrecAST` reification of
`NumericSearchTarget.target`. -/
def targetAST : PrimrecAST :=
  iteAST certificateOkAST
    (iteAST modeRawAST (.comp conditionalCodeAST matrixCodeRawAST) matrixCodeRawAST) .zero

/-- Axiom-free `Nat` evaluator `evalAST targetAST`. -/
def targetNat : Nat → Nat := evalAST targetAST

/-- Axiom-free compiled `Nat.Partrec.Code` for `targetAST`. -/
def targetCode : Code := compileAST targetAST

/-- `conditionalCodeNat` agrees with `NumericSearchTarget.conditionalCode`. -/
theorem conditionalCodeNat_eq_conditionalCode (a : Nat) :
    conditionalCodeNat a = PNP.NumericSearchTarget.conditionalCode a :=
  conditionalCodeNat_eq a

private theorem evalAST_targetAux (ok mode condC mat : PrimrecAST) (q : Nat) :
    evalAST (iteAST ok (iteAST mode (.comp condC mat) mat) .zero) q =
      if evalAST ok q = 0 then 0 else if evalAST mode q = 0 then evalAST mat q else evalAST condC (evalAST mat q) := by
  simp only [evalAST_iteAST, evalAST_comp, evalAST_zero]

/-- Explicit branch unfolding of `targetNat q` in terms of `certificateOk`,
`modeRaw`, and `matrixCodeRaw`. -/
theorem targetNat_eq_ite (q : Nat) :
    targetNat q =
      if PNP.NumericCheckerComputability.certificateOk q then
        if PNP.NumericCheckerComputability.modeRaw q = 0 then
          PNP.NumericCheckerComputability.matrixCodeRaw q
        else conditionalCodeNat (PNP.NumericCheckerComputability.matrixCodeRaw q)
      else 0 := by
  rw [targetNat, targetAST, evalAST_targetAux, evalAST_certificateOkAST, evalAST_modeRawAST, evalAST_matrixCodeRawAST]
  cases PNP.NumericCheckerComputability.certificateOk q <;> rfl

/-- `targetNat` agrees pointwise with `NumericSearchTarget.target`. -/
@[simp] theorem targetNat_eq_target (q : Nat) :
    targetNat q = PNP.NumericSearchTarget.target q := by
  rw [targetNat_eq_ite, PNP.NumericCheckerComputability.modeRaw_eq,
    PNP.NumericCheckerComputability.matrixCodeRaw_eq, conditionalCodeNat_eq_conditionalCode]
  unfold PNP.NumericSearchTarget.target; cases PNP.NumericCheckerComputability.certificateOk q <;> simp only [Bool.cond_eq_ite, decide_eq_true_eq, Bool.false_eq_true, ↓reduceIte]

/-- `targetNat` is primitive recursive. -/
theorem targetNat_primrec : Primrec targetNat := evalAST_primrec targetAST
/-- `NumericSearchTarget.target` is primitive recursive. -/
theorem primrec_target : Primrec PNP.NumericSearchTarget.target :=
  targetNat_primrec.of_eq targetNat_eq_target

/-- `targetNat q` returns `0` on unparseable codes and `⌜searchMatrix c⌝` on
every code decoding to `some c`. -/
theorem targetNat_eq (q : Nat) :
    targetNat q = match PNP.NumericAnnotatedChecker.decodeCertificate q with
      | none => 0
      | some c => (⌜PNP.AnnotatedHeytingChecker.searchMatrix c⌝ : Nat) :=
  (targetNat_eq_target q).trans (PNP.NumericSearchTarget.target_eq q)

/-- Specialization of `targetNat_eq` when `decodeCertificate q = some c`. -/
theorem targetNat_of_parsed {q : Nat} {c : Certificate}
    (h : PNP.NumericAnnotatedChecker.decodeCertificate q = some c) :
    targetNat q = (⌜PNP.AnnotatedHeytingChecker.searchMatrix c⌝ : Nat) :=
  (targetNat_eq_target q).trans (PNP.NumericSearchTarget.target_of_parsed h)

/-- `targetCode` totally implements `targetNat`. -/
theorem targetCode_sound : ImplementsTotal1 targetCode targetNat := compileAST_sound targetAST
/-- Evaluation of `targetCode` at `q` returns `Part.some (targetNat q)`. -/
@[simp] theorem targetCode_eval (q : Nat) : targetCode.eval q = Part.some (targetNat q) :=
  targetCode_sound q
/-- Evaluation of `targetCode` at `q` returns `Part.some (NumericSearchTarget.target q)`. -/
theorem targetCode_eval_target (q : Nat) : targetCode.eval q = Part.some (PNP.NumericSearchTarget.target q) := (targetCode_eval q).trans (congrArg Part.some (targetNat_eq_target q))

/-! ### 2. Reified PA Witness-Candidate Recognizer and Unbounded Search (`searchCode`) -/

/-- Axiom-free `PrimrecAST` recognizer on `Nat.pair formula index` testing whether
`index.unpair.2` proves `substNumeral formula index.unpair.1` in `Peano`. -/
def candidatePredAST : PrimrecAST :=
  .comp checkProofPeanoAST
    (.pair (.comp .right .right) (.comp substNumeralAST (.pair .left (.comp .left .right))))

/-- Axiom-free `Bool` evaluator for `candidatePredAST`. -/
def candidatePredNat (formula index : Nat) : Bool :=
  evalAST candidatePredAST (Nat.pair formula index) == 1

/-- Axiom-free unbounded `Nat.Partrec.Code` witness search over `candidatePredAST`. -/
def searchCode : Code := rfindBoolCode (compileAST candidatePredAST)

private theorem evalAST_checkProofPeanoAST_toNat (d φ : Nat) :
    evalAST checkProofPeanoAST (Nat.pair d φ) = (checkProofPeanoNat d φ).toNat := by
  open Classical in
  rw [checkProofPeanoNat, evalAST_checkProofPeanoAST]
  cases decide (Bootstrapping.Proof (V := Nat) Peano d φ) <;> rfl

private theorem evalAST_candAux (chk sub : PrimrecAST) (f i : Nat) :
    evalAST (.comp chk (.pair (.comp .right .right) (.comp sub (.pair .left (.comp .left .right))))) (Nat.pair f i) =
      evalAST chk (Nat.pair i.unpair.2 (evalAST sub (Nat.pair f i.unpair.1))) := by simp only [evalAST_comp, evalAST_pair, evalAST_left, evalAST_right, Nat.unpair_pair]

/-- Evaluating `candidatePredAST` on `Nat.pair formula index` returns the `0/1`
indicator of `checkProofPeanoNat index.unpair.2 (substNumeralNat formula index.unpair.1)`. -/
@[simp] theorem evalAST_candidatePredAST (formula index : Nat) :
    evalAST candidatePredAST (Nat.pair formula index) =
      (checkProofPeanoNat index.unpair.2 (substNumeralNat formula index.unpair.1)).toNat := by
  rw [candidatePredAST, evalAST_candAux, evalAST_checkProofPeanoAST_toNat]; rfl

/-- `candidatePredNat formula index` agrees identically with `checkProofPeanoNat`
applied to the unpacked proof code and numeral-substituted formula. -/
@[simp] theorem candidatePredNat_eq_checkProof (formula index : Nat) :
    candidatePredNat formula index =
      checkProofPeanoNat index.unpair.2 (substNumeralNat formula index.unpair.1) := by
  rw [candidatePredNat, evalAST_candidatePredAST]
  cases checkProofPeanoNat index.unpair.2 (substNumeralNat formula index.unpair.1) <;> rfl

/-- `evalAST candidatePredAST` equals `(candidatePredNat formula index).toNat`. -/
@[simp] theorem evalAST_candidatePredAST_toNat (formula index : Nat) :
    evalAST candidatePredAST (Nat.pair formula index) = (candidatePredNat formula index).toNat := by
  rw [candidatePredNat_eq_checkProof, evalAST_candidatePredAST]

/-- `candidatePredNat formula index = true` iff `EffectiveWitnessSearch.Candidate formula index`. -/
@[simp] theorem candidatePredNat_iff (formula index : Nat) :
    candidatePredNat formula index = true ↔
      PNP.EffectiveWitnessSearch.Candidate formula index := by
  rw [candidatePredNat_eq_checkProof, checkProofPeanoNat_candidate_iff]

/-- `searchCode.eval` agrees identically (including termination domain) with
`EffectiveWitnessSearch.search`. -/
theorem searchCode_eval_eq_search (formula : Nat) :
    searchCode.eval formula = PNP.EffectiveWitnessSearch.search formula := by
  have hp (a n) : (compileAST candidatePredAST).eval (Nat.pair a n) = Part.some (candidatePredNat a n).toNat := by
    rw [compileAST_sound, evalAST_candidatePredAST_toNat]
  rw [searchCode, rfindBoolCode_eval_bool hp, PNP.EffectiveWitnessSearch.search]
  congr 1; funext index; congr 1
  exact Bool.eq_iff_iff.mpr ((candidatePredNat_iff formula index).trans (@decide_eq_true_iff _ (Classical.propDecidable _)).symm)

/-- `searchCode` implements the partial search function `EffectiveWitnessSearch.search`. -/
theorem searchCode_implements_search : Implements1 searchCode PNP.EffectiveWitnessSearch.search := searchCode_eval_eq_search

/-! ### 3. Guarded Total Extractor `Code` and Explicit Gödel Numeral (`extractorCode`, `extractorCodeNumeral`) -/

/-- Axiom-free (`Lean.collectAxioms = #[]`) `Nat.Partrec.Code` implementing
`NumericSearchTotalizer.extract`: returns `0` when `validRawCode` rejects `q`,
and `searchCode (targetCode q) + 1` otherwise. -/
def extractorCode : Code := condZeroCode validRawCode (.comp .succ (.comp searchCode targetCode))

/-- Axiom-free structural Gödel encoder for `Nat.Partrec.Code` matching `Code.encodeCode`. -/
def encodeCodeNat : Code → Nat
  | .zero => 0 | .succ => 1 | .left => 2 | .right => 3
  | .pair cf cg => 2 * (2 * Nat.pair (encodeCodeNat cf) (encodeCodeNat cg)) + 4
  | .comp cf cg => 2 * (2 * Nat.pair (encodeCodeNat cf) (encodeCodeNat cg) + 1) + 4
  | .prec cf cg => (2 * (2 * Nat.pair (encodeCodeNat cf) (encodeCodeNat cg)) + 1) + 4
  | .rfind' cf => (2 * (2 * encodeCodeNat cf + 1) + 1) + 4

/-- Axiom-free concrete Gödel numeral `encodeCodeNat extractorCode`. -/
def extractorCodeNumeral : Nat := encodeCodeNat extractorCode

/-- Extracts the witness numeral `n = (v - 1).unpair.1` from a positive
extractor output `v = Nat.pair n d + 1`. -/
def extractedWitness (v : Nat) : Nat := (v - 1).unpair.1
/-- Extracts the `Peano` proof code `d = (v - 1).unpair.2` from a positive
extractor output `v = Nat.pair n d + 1`. -/
def extractedProofCode (v : Nat) : Nat := (v - 1).unpair.2

/-- `encodeCodeNat` agrees identically with Mathlib's `Nat.Partrec.Code.encodeCode`. -/
theorem encodeCodeNat_eq_encodeCode : ∀ c : Code, encodeCodeNat c = c.encodeCode :=
  Code.rec rfl rfl rfl rfl
    (fun _ _ hf hg => congrArg (fun p => 2 * (2 * p) + 4) (congrArg₂ Nat.pair hf hg))
    (fun _ _ hf hg => congrArg (fun p => 2 * (2 * p + 1) + 4) (congrArg₂ Nat.pair hf hg))
    (fun _ _ hf hg => congrArg (fun p => (2 * (2 * p) + 1) + 4) (congrArg₂ Nat.pair hf hg))
    (fun _ hf => congrArg (fun p => (2 * (2 * p + 1) + 1) + 4) hf)

/-- `encodeCodeNat` agrees identically with `Encodable.encode` on `Nat.Partrec.Code`. -/
@[simp] theorem encodeCodeNat_eq_encode (c : Code) :
    encodeCodeNat c = Encodable.encode c := by
  rw [Code.encodeCode_eq]; exact encodeCodeNat_eq_encodeCode c

/-- `Code.ofNatCode` inverts `encodeCodeNat`. -/
@[simp] theorem ofNatCode_encodeCodeNat (c : Code) :
    Code.ofNatCode (encodeCodeNat c) = c := by
  rw [← Code.ofNatCode_eq, encodeCodeNat_eq_encode]; exact Denumerable.ofNat_encode c

/-- `Encodable.decode` inverts `encodeCodeNat`. -/
@[simp] theorem decode_encodeCodeNat (c : Code) :
    (Encodable.decode (encodeCodeNat c) : Option Code) = some c := by
  rw [encodeCodeNat_eq_encode, Encodable.encodek]

/-- `extractorCodeNumeral` equals `extractorCode.encodeCode`. -/
theorem extractorCodeNumeral_eq_encodeCode : extractorCodeNumeral = extractorCode.encodeCode :=
  encodeCodeNat_eq_encodeCode extractorCode
/-- `extractorCodeNumeral` equals `Encodable.encode extractorCode`. -/
theorem extractorCodeNumeral_eq_encode : extractorCodeNumeral = Encodable.encode extractorCode :=
  encodeCodeNat_eq_encode extractorCode
/-- Decoding `extractorCodeNumeral` via `Code.ofNatCode` recovers `extractorCode`. -/
@[simp] theorem ofNatCode_extractorCodeNumeral :
    Code.ofNatCode extractorCodeNumeral = extractorCode :=
  ofNatCode_encodeCodeNat extractorCode
/-- Decoding `extractorCodeNumeral` via `Encodable.decode` yields `some extractorCode`. -/
@[simp] theorem decode_extractorCodeNumeral :
    (Encodable.decode extractorCodeNumeral : Option Code) = some extractorCode :=
  decode_encodeCodeNat extractorCode

private theorem succ_search_target_eval (q : Nat) :
    (Code.comp .succ (.comp searchCode targetCode)).eval q =
      (PNP.EffectiveWitnessSearch.search (PNP.NumericSearchTarget.target q)).map Nat.succ := by
  show ((targetCode.eval q).bind (fun x => searchCode.eval x)).bind (fun x => Part.some x.succ) = _
  rw [targetCode_eval_target, Part.bind_some, searchCode_eval_eq_search, Part.bind_some_eq_map]

/-- `extractorCode.eval` agrees identically with `NumericAnnotatedChecker.guardedSearch`. -/
theorem extractorCode_eval_eq_guardedSearch (q : Nat) :
    extractorCode.eval q = PNP.NumericAnnotatedChecker.guardedSearch q := by
  rw [extractorCode, condZeroCode_eval validRawCode_eval_valid q, succ_search_target_eval]
  cases hd : PNP.NumericAnnotatedChecker.decodeCertificate q with
  | none => simp only [PNP.NumericAnnotatedChecker.valid, PNP.NumericAnnotatedChecker.guardedSearch, hd, Bool.cond_false]
  | some c => rw [PNP.NumericSearchTarget.target_of_parsed hd]; simp only [PNP.NumericAnnotatedChecker.valid, PNP.NumericAnnotatedChecker.guardedSearch, hd, Bool.cond_eq_ite]

/-- `extractorCode.eval q` always terminates with `Part.some (NumericSearchTotalizer.extract q)`. -/
@[simp] theorem extractorCode_eval_eq_extract (q : Nat) :
    extractorCode.eval q = Part.some (PNP.NumericSearchTotalizer.extract q) :=
  (extractorCode_eval_eq_guardedSearch q).trans (PNP.NumericSearchTotalizer.guardedSearch_eq_some_extract q)

/-- `extractorCode` totally implements `NumericSearchTotalizer.extract`. -/
theorem extractorCode_implements_extract : ImplementsTotal1 extractorCode PNP.NumericSearchTotalizer.extract := extractorCode_eval_eq_extract

/-- `extractorCode` halts on every natural-number input `q`. -/
theorem extractorCode_dom (q : Nat) : (extractorCode.eval q).Dom := (extractorCode_eval_eq_extract q).symm ▸ trivial

/-- Evaluating the decoded numeral `Code.ofNatCode extractorCodeNumeral` at `q`
returns `Part.some (NumericSearchTotalizer.extract q)`. -/
@[simp] theorem ofNatCode_extractorCodeNumeral_eval (q : Nat) : (Code.ofNatCode extractorCodeNumeral).eval q = Part.some (PNP.NumericSearchTotalizer.extract q) := (congrArg (Code.eval · q) ofNatCode_extractorCodeNumeral).trans (extractorCode_eval_eq_extract q)

/-! ### 4. End-to-End All-Raw Rejection & `Peano`-Provability Soundness Corollaries -/

/-- The conjunction `validRaw q && certificateOk q` is equivalent to
`NumericAnnotatedChecker.valid q`. -/
@[simp] theorem validRaw_and_certificateOk (q : Nat) :
    (PNP.NumericValidation.validRaw q && PNP.NumericCheckerComputability.certificateOk q) =
      PNP.NumericAnnotatedChecker.valid q := by
  rw [← PNP.NumericValidation.validRaw_eq]; unfold PNP.NumericValidation.validRaw
  cases PNP.NumericCheckerComputability.certificateOk q <;> simp only [Bool.and_false, Bool.and_true, Bool.false_eq_true, ↓reduceIte]

/-- Any raw input rejected by `validRaw` evaluates to `Part.some 0`. -/
theorem extractorCode_eval_rejected {q : Nat} (h : PNP.NumericValidation.validRaw q = false) : extractorCode.eval q = Part.some 0 := (extractorCode_eval_eq_extract q).trans (congrArg Part.some (PNP.NumericSearchTotalizer.extract_rejected q ((PNP.NumericValidation.validRaw_eq q).symm.trans h)))

/-- Any unparseable input (`decodeCertificate q = none`) evaluates to `Part.some 0`. -/
theorem extractorCode_eval_malformed {q : Nat} (h : PNP.NumericAnnotatedChecker.decodeCertificate q = none) : extractorCode.eval q = Part.some 0 := (extractorCode_eval_eq_extract q).trans (congrArg Part.some (PNP.NumericSearchTotalizer.extract_malformed q h))

/-- `extractorCode` outputs `0` on `q` iff `validRaw q = false`. -/
theorem extractorCode_eval_zero_iff (q : Nat) : 0 ∈ extractorCode.eval q ↔ PNP.NumericValidation.validRaw q = false := by rw [extractorCode_eval_eq_extract, Part.mem_some_iff, eq_comm, PNP.NumericSearchTotalizer.extract_eq_zero_iff, PNP.NumericValidation.validRaw_eq]

/-- On every accepted input (`validRaw q = true`), `extractorCode` outputs
`i + 1` where `i.unpair.2` is a `Bootstrapping.Proof Peano` of
`(searchMatrix c)/[↑i.unpair.1]` for the decoded certificate `c`. -/
theorem extractorCode_accepted_proof {q : Nat} (hvalid : PNP.NumericValidation.validRaw q = true) :
    ∃ c : Certificate, ∃ i : Nat,
      PNP.NumericAnnotatedChecker.decodeCertificate q = some c ∧
      extractorCode.eval q = Part.some (i + 1) ∧
      Bootstrapping.Proof Peano i.unpair.2
        ⌜((PNP.AnnotatedHeytingChecker.searchMatrix c)/[(↑i.unpair.1 : ClosedTerm ℒₒᵣ)] : ArithmeticSentence)⌝ ∧
      Peano ⊢ (PNP.AnnotatedHeytingChecker.searchMatrix c)/[(↑i.unpair.1 : ClosedTerm ℒₒᵣ)] := by
  obtain ⟨c, i, hc, hi, hp⟩ := PNP.NumericSearchTotalizer.extract_accepted_proof q ((PNP.NumericValidation.validRaw_eq q).symm.trans hvalid)
  exact ⟨c, i, hc, (extractorCode_eval_eq_extract q).trans (congrArg Part.some hi), hp, provable_iff_provable.mp ⟨i.unpair.2, hp⟩⟩

/-- Soundness of positive outputs `v ∈ extractorCode.eval q` on accepted inputs:
`0 < v`, and `extractedProofCode v` proves `(searchMatrix c)/[↑(extractedWitness v)]` in `Peano`. -/
theorem extractorCode_sound {q v : Nat}
    (hvalid : (PNP.NumericValidation.validRaw q && PNP.NumericCheckerComputability.certificateOk q) = true)
    (heval : v ∈ extractorCode.eval q) :
    ∃ c : Certificate,
      PNP.NumericAnnotatedChecker.decodeCertificate q = some c ∧ 0 < v ∧
      Bootstrapping.Proof Peano (extractedProofCode v)
        ⌜((PNP.AnnotatedHeytingChecker.searchMatrix c)/[(↑(extractedWitness v) : ClosedTerm ℒₒᵣ)] : ArithmeticSentence)⌝ ∧
      Peano ⊢ (PNP.AnnotatedHeytingChecker.searchMatrix c)/[(↑(extractedWitness v) : ClosedTerm ℒₒᵣ)] := by
  obtain ⟨c, i, hc, hcode, hp, hprov⟩ := extractorCode_accepted_proof ((Bool.and_eq_true _ _).mp hvalid).1
  rw [hcode, Part.mem_some_iff] at heval; subst heval
  exact ⟨c, hc, Nat.succ_pos i, hp, hprov⟩

/-- Specialization of `extractorCode_sound` when `decodeCertificate q = some c`
is already known. -/
theorem extractorCode_sound_of_parsed {q v : Nat} {c : Certificate}
    (hvalid : (PNP.NumericValidation.validRaw q && PNP.NumericCheckerComputability.certificateOk q) = true)
    (hdec : PNP.NumericAnnotatedChecker.decodeCertificate q = some c)
    (heval : v ∈ extractorCode.eval q) :
    0 < v ∧
      Bootstrapping.Proof Peano (extractedProofCode v)
        ⌜((PNP.AnnotatedHeytingChecker.searchMatrix c)/[(↑(extractedWitness v) : ClosedTerm ℒₒᵣ)] : ArithmeticSentence)⌝ ∧
      Peano ⊢ (PNP.AnnotatedHeytingChecker.searchMatrix c)/[(↑(extractedWitness v) : ClosedTerm ℒₒᵣ)] := by
  obtain ⟨c', hc', hpos, hp, hprov⟩ := extractorCode_sound hvalid heval
  cases hdec.symm.trans hc'; exact ⟨hpos, hp, hprov⟩

/-- Existential-mode soundness: on an accepted `.existential` certificate `c`,
`extractorCode` yields a standard witness with `Peano ⊢ c.matrix/[↑(extractedWitness v)]`. -/
theorem extractorCode_sound_existential {q v : Nat} {c : Certificate}
    (hvalid : (PNP.NumericValidation.validRaw q && PNP.NumericCheckerComputability.certificateOk q) = true)
    (hdec : PNP.NumericAnnotatedChecker.decodeCertificate q = some c)
    (hmode : c.mode = .existential) (heval : v ∈ extractorCode.eval q) :
    Peano ⊢ c.matrix/[(↑(extractedWitness v) : ClosedTerm ℒₒᵣ)] := by
  have h := (extractorCode_sound_of_parsed hvalid hdec heval).2.2; rw [PNP.AnnotatedHeytingChecker.searchMatrix, hmode] at h; exact h

/-- Stability-mode soundness: on an accepted `.stability` certificate `c`,
`extractorCode` yields a standard witness with `Peano ⊢ (∃¹ c.matrix) → c.matrix/[↑(extractedWitness v)]`. -/
theorem extractorCode_sound_stability {q v : Nat} {c : Certificate}
    (hvalid : (PNP.NumericValidation.validRaw q && PNP.NumericCheckerComputability.certificateOk q) = true)
    (hdec : PNP.NumericAnnotatedChecker.decodeCertificate q = some c)
    (hmode : c.mode = .stability) (heval : v ∈ extractorCode.eval q) :
    Peano ⊢ ((∃¹ c.matrix) 🡒 c.matrix/[(↑(extractedWitness v) : ClosedTerm ℒₒᵣ)]) :=
  (PNP.EffectiveWitnessSearch.conditional_instance c.matrix (extractedWitness v)).mp
    (by have h := (extractorCode_sound_of_parsed hvalid hdec heval).2.2; rw [PNP.AnnotatedHeytingChecker.searchMatrix, hmode] at h; exact h)

/-- The computable proof checker `checkProofPeanoNat` accepts the extracted
proof code and numeral-substituted target formula for every accepted input. -/
theorem extractorCode_checks_peano_proof {q v : Nat}
    (hvalid : (PNP.NumericValidation.validRaw q && PNP.NumericCheckerComputability.certificateOk q) = true)
    (heval : v ∈ extractorCode.eval q) :
    checkProofPeanoNat (extractedProofCode v) (substNumeralNat (targetNat q) (extractedWitness v)) = true := by
  obtain ⟨c, hc, _, hp, _⟩ := extractorCode_sound hvalid heval
  rw [targetNat_of_parsed hc, PNP.ComputablePeanoProof.substNumeralNat_quote, checkProofPeanoNat_iff]
  exact hp

/-- Malformed input `0` is rejected with `extractorCode.eval 0 = Part.some 0`. -/
theorem extractorCode_eval_zero : extractorCode.eval 0 = Part.some 0 :=
  extractorCode_eval_rejected
    (by rw [PNP.NumericValidation.validRaw_eq]; exact PNP.NumericAnnotatedChecker.malformed_zero_rejected)

/-- Non-vacuity witness: on the encoded `truthCertificate`, `extractorCode`
returns a positive value `v` whose extracted witness proves `⊤/[↑(extractedWitness v)]` in `Peano`. -/
theorem extractorCode_truthCertificate :
    let q := PNP.NumericAnnotatedChecker.certificateCode PNP.AnnotatedHeytingChecker.truthCertificate
    ∃ v : Nat, 0 < v ∧ extractorCode.eval q = Part.some v ∧
      Peano ⊢ (⊤ : ArithmeticSemisentence 1)/[(↑(extractedWitness v) : ClosedTerm ℒₒᵣ)] := by
  intro q
  have hv := (validRaw_and_certificateOk q).trans PNP.NumericAnnotatedChecker.truth_code_accepted
  have hmem := (extractorCode_eval_eq_extract q).symm ▸ Part.mem_some (PNP.NumericSearchTotalizer.extract q)
  exact ⟨PNP.NumericSearchTotalizer.extract q, (extractorCode_sound_of_parsed hv (PNP.NumericAnnotatedChecker.decodeCertificate_code _) hmem).1, extractorCode_eval_eq_extract q,
    extractorCode_sound_existential hv (PNP.NumericAnnotatedChecker.decodeCertificate_code _) rfl hmem⟩

end PNP.ExtractorNumeral
