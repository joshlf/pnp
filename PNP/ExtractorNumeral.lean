import PNP.NumericValidatorCode
import PNP.ComputablePeanoProof
import PNP.NumericSearchTotalizer

/-! Concrete Tier-1 (`Lean.collectAxioms = #[]`) `PrimrecAST`, `Nat.Partrec.Code`, and
explicit Gödel numeral reification of `NumericSearchTarget.target` and the total guarded
witness extractor `NumericSearchTotalizer.extract` (`#58` Part 3). -/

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
open PNP.AnnotatedHeytingChecker (Certificate)

/-! ### 1. Reified Mode-Specific Search Target (`targetAST`, `targetNat`, `targetCode`) -/

/-- Pure `PrimrecAST` reification of `NumericSearchTarget.target` (`Lean.collectAxioms = #[]`). -/
def targetAST : PrimrecAST :=
  iteAST certificateOkAST
    (iteAST modeRawAST (.comp conditionalCodeAST matrixCodeRawAST) matrixCodeRawAST) .zero

/-- Pure `Nat` evaluator for `targetAST` (`Lean.collectAxioms = #[]`). -/
def targetNat : Nat → Nat := evalAST targetAST

/-- Compiled `Nat.Partrec.Code` for `targetAST` (`Lean.collectAxioms = #[]`). -/
def targetCode : Nat.Partrec.Code := compileAST targetAST

theorem conditionalCodeNat_eq_conditionalCode (a : Nat) :
    conditionalCodeNat a = PNP.NumericSearchTarget.conditionalCode a :=
  conditionalCodeNat_eq a

private theorem evalAST_targetAux (ok mode condC mat : PrimrecAST) (q : Nat) :
    evalAST (iteAST ok (iteAST mode (.comp condC mat) mat) .zero) q =
      if evalAST ok q = 0 then 0 else if evalAST mode q = 0 then evalAST mat q else evalAST condC (evalAST mat q) := by
  simp only [evalAST_iteAST, evalAST_comp, evalAST_zero]

theorem targetNat_eq_ite (q : Nat) :
    targetNat q =
      if PNP.NumericCheckerComputability.certificateOk q then
        if PNP.NumericCheckerComputability.modeRaw q = 0 then
          PNP.NumericCheckerComputability.matrixCodeRaw q
        else conditionalCodeNat (PNP.NumericCheckerComputability.matrixCodeRaw q)
      else 0 := by
  rw [targetNat, targetAST, evalAST_targetAux, evalAST_certificateOkAST, evalAST_modeRawAST, evalAST_matrixCodeRawAST]
  cases PNP.NumericCheckerComputability.certificateOk q <;> simp [conditionalCodeNat]

@[simp] theorem targetNat_eq_target (q : Nat) :
    targetNat q = PNP.NumericSearchTarget.target q := by
  rw [targetNat_eq_ite, PNP.NumericCheckerComputability.modeRaw_eq,
    PNP.NumericCheckerComputability.matrixCodeRaw_eq, conditionalCodeNat_eq_conditionalCode]
  unfold PNP.NumericSearchTarget.target
  cases PNP.NumericCheckerComputability.certificateOk q <;> simp

theorem targetNat_primrec : Primrec targetNat := evalAST_primrec targetAST
theorem primrec_target : Primrec PNP.NumericSearchTarget.target :=
  targetNat_primrec.of_eq targetNat_eq_target

theorem targetNat_eq (q : Nat) :
    targetNat q = match PNP.NumericAnnotatedChecker.decodeCertificate q with
      | none => 0
      | some c => (⌜PNP.AnnotatedHeytingChecker.searchMatrix c⌝ : Nat) :=
  (targetNat_eq_target q).trans (PNP.NumericSearchTarget.target_eq q)

theorem targetNat_of_parsed {q : Nat} {c : Certificate}
    (h : PNP.NumericAnnotatedChecker.decodeCertificate q = some c) :
    targetNat q = (⌜PNP.AnnotatedHeytingChecker.searchMatrix c⌝ : Nat) :=
  (targetNat_eq_target q).trans (PNP.NumericSearchTarget.target_of_parsed h)

theorem targetCode_sound : ImplementsTotal1 targetCode targetNat := compileAST_sound targetAST
@[simp] theorem targetCode_eval (q : Nat) : targetCode.eval q = Part.some (targetNat q) :=
  targetCode_sound q
theorem targetCode_eval_target (q : Nat) :
    targetCode.eval q = Part.some (PNP.NumericSearchTarget.target q) := by
  rw [targetCode_eval, targetNat_eq_target]

/-! ### 2. Reified PA Witness-Candidate Recognizer and Unbounded Search (`searchCode`) -/

/-- Pure `PrimrecAST` recognizer on `Nat.pair formula index` testing whether
`index.unpair.2` proves `substNumeral formula index.unpair.1` in `Peano` (`#[]`). -/
def candidatePredAST : PrimrecAST :=
  .comp checkProofPeanoAST
    (.pair (.comp .right .right) (.comp substNumeralAST (.pair .left (.comp .left .right))))

/-- Pure `Bool` evaluator for `candidatePredAST` (`Lean.collectAxioms = #[]`). -/
def candidatePredNat (formula index : Nat) : Bool :=
  evalAST candidatePredAST (Nat.pair formula index) == 1

/-- Unbounded `Nat.Partrec.Code` witness search over `candidatePredAST` (`#[]`). -/
def searchCode : Nat.Partrec.Code := rfindBoolCode (compileAST candidatePredAST)

private theorem evalAST_checkProofPeanoAST_toNat (d φ : Nat) :
    evalAST checkProofPeanoAST (Nat.pair d φ) = (checkProofPeanoNat d φ).toNat := by
  open Classical in
  rw [checkProofPeanoNat, evalAST_checkProofPeanoAST]
  cases decide (Bootstrapping.Proof (V := Nat) Peano d φ) <;> rfl

private theorem evalAST_candAux (chk sub : PrimrecAST) (f i : Nat) :
    evalAST (.comp chk (.pair (.comp .right .right) (.comp sub (.pair .left (.comp .left .right))))) (Nat.pair f i) =
      evalAST chk (Nat.pair i.unpair.2 (evalAST sub (Nat.pair f i.unpair.1))) := by simp

@[simp] theorem evalAST_candidatePredAST (formula index : Nat) :
    evalAST candidatePredAST (Nat.pair formula index) =
      (checkProofPeanoNat index.unpair.2 (substNumeralNat formula index.unpair.1)).toNat := by
  rw [candidatePredAST, evalAST_candAux, evalAST_checkProofPeanoAST_toNat]; rfl

@[simp] theorem candidatePredNat_eq_checkProof (formula index : Nat) :
    candidatePredNat formula index =
      checkProofPeanoNat index.unpair.2 (substNumeralNat formula index.unpair.1) := by
  rw [candidatePredNat, evalAST_candidatePredAST]
  cases checkProofPeanoNat index.unpair.2 (substNumeralNat formula index.unpair.1) <;> rfl

@[simp] theorem evalAST_candidatePredAST_toNat (formula index : Nat) :
    evalAST candidatePredAST (Nat.pair formula index) = (candidatePredNat formula index).toNat := by
  rw [candidatePredNat_eq_checkProof, evalAST_candidatePredAST]

@[simp] theorem candidatePredNat_iff (formula index : Nat) :
    candidatePredNat formula index = true ↔
      PNP.EffectiveWitnessSearch.Candidate formula index := by
  rw [candidatePredNat_eq_checkProof, checkProofPeanoNat_candidate_iff]

theorem searchCode_eval_eq_search (formula : Nat) :
    searchCode.eval formula = PNP.EffectiveWitnessSearch.search formula := by
  have hp : ∀ a n, (compileAST candidatePredAST).eval (Nat.pair a n) =
      Part.some (candidatePredNat a n).toNat := fun a n => by
    rw [compileAST_sound candidatePredAST (Nat.pair a n), evalAST_candidatePredAST_toNat]
  rw [searchCode, rfindBoolCode_eval_bool hp, PNP.EffectiveWitnessSearch.search]
  congr 1; funext index; congr 1
  exact Bool.eq_iff_iff.mpr ((candidatePredNat_iff formula index).trans (@decide_eq_true_iff _ (Classical.propDecidable _)).symm)

theorem searchCode_implements_search :
    Implements1 searchCode PNP.EffectiveWitnessSearch.search := searchCode_eval_eq_search

/-! ### 3. Guarded Total Extractor `Code` and Explicit Gödel Numeral (`extractorCode`, `extractorCodeNumeral`) -/

/-- Concrete Tier-1 (`Lean.collectAxioms = #[]`) `Nat.Partrec.Code` for `NumericSearchTotalizer.extract`. -/
def extractorCode : Nat.Partrec.Code :=
  condZeroCode validRawCode (.comp .succ (.comp searchCode targetCode))

/-- Pure structural Gödel encoder for `Nat.Partrec.Code` (`Lean.collectAxioms = #[]`). -/
def encodeCodeNat : Nat.Partrec.Code → Nat
  | .zero => 0 | .succ => 1 | .left => 2 | .right => 3
  | .pair cf cg => 2 * (2 * Nat.pair (encodeCodeNat cf) (encodeCodeNat cg)) + 4
  | .comp cf cg => 2 * (2 * Nat.pair (encodeCodeNat cf) (encodeCodeNat cg) + 1) + 4
  | .prec cf cg => (2 * (2 * Nat.pair (encodeCodeNat cf) (encodeCodeNat cg)) + 1) + 4
  | .rfind' cf => (2 * (2 * encodeCodeNat cf + 1) + 1) + 4

/-- Concrete Tier-1 (`Lean.collectAxioms = #[]`) Gödel numeral of `extractorCode`. -/
def extractorCodeNumeral : Nat := encodeCodeNat extractorCode

/-- Decoded witness numeral and `Peano` proof code from a positive output `v = i + 1` (`#[]`). -/
def extractedWitness (v : Nat) : Nat := (v - 1).unpair.1
def extractedProofCode (v : Nat) : Nat := (v - 1).unpair.2

theorem encodeCodeNat_eq_encodeCode : ∀ c : Nat.Partrec.Code, encodeCodeNat c = c.encodeCode
  | .zero | .succ | .left | .right => rfl
  | .pair cf cg => congrArg (fun p => 2 * (2 * p) + 4) (congrArg₂ Nat.pair (encodeCodeNat_eq_encodeCode cf) (encodeCodeNat_eq_encodeCode cg))
  | .comp cf cg => congrArg (fun p => 2 * (2 * p + 1) + 4) (congrArg₂ Nat.pair (encodeCodeNat_eq_encodeCode cf) (encodeCodeNat_eq_encodeCode cg))
  | .prec cf cg => congrArg (fun p => (2 * (2 * p) + 1) + 4) (congrArg₂ Nat.pair (encodeCodeNat_eq_encodeCode cf) (encodeCodeNat_eq_encodeCode cg))
  | .rfind' cf => congrArg (fun p => (2 * (2 * p + 1) + 1) + 4) (encodeCodeNat_eq_encodeCode cf)

@[simp] theorem encodeCodeNat_eq_encode (c : Nat.Partrec.Code) :
    encodeCodeNat c = Encodable.encode c := by
  rw [Nat.Partrec.Code.encodeCode_eq]; exact encodeCodeNat_eq_encodeCode c

@[simp] theorem ofNatCode_encodeCodeNat (c : Nat.Partrec.Code) :
    Nat.Partrec.Code.ofNatCode (encodeCodeNat c) = c := by
  rw [← Nat.Partrec.Code.ofNatCode_eq, encodeCodeNat_eq_encode]; exact Denumerable.ofNat_encode c

@[simp] theorem decode_encodeCodeNat (c : Nat.Partrec.Code) :
    (Encodable.decode (encodeCodeNat c) : Option Nat.Partrec.Code) = some c := by
  rw [encodeCodeNat_eq_encode, Encodable.encodek]

theorem extractorCodeNumeral_eq_encodeCode : extractorCodeNumeral = extractorCode.encodeCode :=
  encodeCodeNat_eq_encodeCode extractorCode
theorem extractorCodeNumeral_eq_encode : extractorCodeNumeral = Encodable.encode extractorCode :=
  encodeCodeNat_eq_encode extractorCode
@[simp] theorem ofNatCode_extractorCodeNumeral :
    Nat.Partrec.Code.ofNatCode extractorCodeNumeral = extractorCode :=
  ofNatCode_encodeCodeNat extractorCode
@[simp] theorem decode_extractorCodeNumeral :
    (Encodable.decode extractorCodeNumeral : Option Nat.Partrec.Code) = some extractorCode :=
  decode_encodeCodeNat extractorCode

private theorem succ_search_target_eval (q : Nat) :
    (Nat.Partrec.Code.comp .succ (.comp searchCode targetCode)).eval q =
      (PNP.EffectiveWitnessSearch.search (PNP.NumericSearchTarget.target q)).map Nat.succ := by
  have h1 : (targetCode.eval q).bind (fun x => searchCode.eval x) =
      PNP.EffectiveWitnessSearch.search (PNP.NumericSearchTarget.target q) := by
    rw [targetCode_eval_target, Part.bind_some, searchCode_eval_eq_search]
  change ((targetCode.eval q).bind (fun x => searchCode.eval x)).bind (fun x => Part.some x.succ) = _
  rw [h1]; apply Part.ext; intro n; simp [_root_.eq_comm]

theorem extractorCode_eval_eq_guardedSearch (q : Nat) :
    extractorCode.eval q = PNP.NumericAnnotatedChecker.guardedSearch q := by
  rw [extractorCode, condZeroCode_eval validRawCode_eval_valid q, succ_search_target_eval]
  cases hd : PNP.NumericAnnotatedChecker.decodeCertificate q with
  | none => simp [PNP.NumericAnnotatedChecker.valid, PNP.NumericAnnotatedChecker.guardedSearch, hd]
  | some c =>
    rw [PNP.NumericSearchTarget.target_of_parsed hd]
    simp [PNP.NumericAnnotatedChecker.valid, PNP.NumericAnnotatedChecker.guardedSearch, hd, Bool.cond_eq_ite]

@[simp] theorem extractorCode_eval_eq_extract (q : Nat) :
    extractorCode.eval q = Part.some (PNP.NumericSearchTotalizer.extract q) :=
  (extractorCode_eval_eq_guardedSearch q).trans (PNP.NumericSearchTotalizer.guardedSearch_eq_some_extract q)

theorem extractorCode_implements_extract :
    ImplementsTotal1 extractorCode PNP.NumericSearchTotalizer.extract := extractorCode_eval_eq_extract

theorem extractorCode_dom (q : Nat) : (extractorCode.eval q).Dom := by
  rw [extractorCode_eval_eq_extract]; trivial

@[simp] theorem ofNatCode_extractorCodeNumeral_eval (q : Nat) :
    (Nat.Partrec.Code.ofNatCode extractorCodeNumeral).eval q =
      Part.some (PNP.NumericSearchTotalizer.extract q) := by
  rw [ofNatCode_extractorCodeNumeral, extractorCode_eval_eq_extract]

/-! ### 4. End-to-End All-Raw Rejection & `Peano`-Provability Soundness Corollaries -/

@[simp] theorem validRaw_and_certificateOk (q : Nat) :
    (PNP.NumericValidation.validRaw q && PNP.NumericCheckerComputability.certificateOk q) =
      PNP.NumericAnnotatedChecker.valid q := by
  rw [← PNP.NumericValidation.validRaw_eq]; unfold PNP.NumericValidation.validRaw
  cases PNP.NumericCheckerComputability.certificateOk q <;> simp

theorem extractorCode_eval_rejected {q : Nat} (h : PNP.NumericValidation.validRaw q = false) :
    extractorCode.eval q = Part.some 0 := by
  rw [extractorCode_eval_eq_extract,
    PNP.NumericSearchTotalizer.extract_rejected q ((PNP.NumericValidation.validRaw_eq q).symm.trans h)]

theorem extractorCode_eval_malformed {q : Nat}
    (h : PNP.NumericAnnotatedChecker.decodeCertificate q = none) :
    extractorCode.eval q = Part.some 0 := by
  rw [extractorCode_eval_eq_extract, PNP.NumericSearchTotalizer.extract_malformed q h]

theorem extractorCode_eval_zero_iff (q : Nat) :
    0 ∈ extractorCode.eval q ↔ PNP.NumericValidation.validRaw q = false := by
  rw [extractorCode_eval_eq_extract, Part.mem_some_iff, eq_comm,
    PNP.NumericSearchTotalizer.extract_eq_zero_iff, PNP.NumericValidation.validRaw_eq]

theorem extractorCode_accepted_proof {q : Nat} (hvalid : PNP.NumericValidation.validRaw q = true) :
    ∃ c : Certificate, ∃ i : Nat,
      PNP.NumericAnnotatedChecker.decodeCertificate q = some c ∧
      extractorCode.eval q = Part.some (i + 1) ∧
      Bootstrapping.Proof Peano i.unpair.2
        ⌜((PNP.AnnotatedHeytingChecker.searchMatrix c)/[(↑i.unpair.1 : ClosedTerm ℒₒᵣ)] : ArithmeticSentence)⌝ ∧
      Peano ⊢ (PNP.AnnotatedHeytingChecker.searchMatrix c)/[(↑i.unpair.1 : ClosedTerm ℒₒᵣ)] := by
  have hv : PNP.NumericAnnotatedChecker.valid q = true := (PNP.NumericValidation.validRaw_eq q).symm.trans hvalid
  obtain ⟨c, i, hc, hi, hp⟩ := PNP.NumericSearchTotalizer.extract_accepted_proof q hv
  exact ⟨c, i, hc, by rw [extractorCode_eval_eq_extract, hi], hp, provable_iff_provable.mp ⟨i.unpair.2, hp⟩⟩

theorem extractorCode_sound {q v : Nat}
    (hvalid : (PNP.NumericValidation.validRaw q && PNP.NumericCheckerComputability.certificateOk q) = true)
    (heval : v ∈ extractorCode.eval q) :
    ∃ c : Certificate,
      PNP.NumericAnnotatedChecker.decodeCertificate q = some c ∧ 0 < v ∧
      Bootstrapping.Proof Peano (extractedProofCode v)
        ⌜((PNP.AnnotatedHeytingChecker.searchMatrix c)/[(↑(extractedWitness v) : ClosedTerm ℒₒᵣ)] : ArithmeticSentence)⌝ ∧
      Peano ⊢ (PNP.AnnotatedHeytingChecker.searchMatrix c)/[(↑(extractedWitness v) : ClosedTerm ℒₒᵣ)] := by
  have hvraw : PNP.NumericValidation.validRaw q = true := (Bool.and_eq_true _ _).mp hvalid |>.1
  obtain ⟨c, i, hc, hcode, hp, hprov⟩ := extractorCode_accepted_proof hvraw
  rw [hcode, Part.mem_some_iff] at heval; subst heval
  exact ⟨c, hc, Nat.succ_pos i, hp, hprov⟩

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

theorem extractorCode_sound_existential {q v : Nat} {c : Certificate}
    (hvalid : (PNP.NumericValidation.validRaw q && PNP.NumericCheckerComputability.certificateOk q) = true)
    (hdec : PNP.NumericAnnotatedChecker.decodeCertificate q = some c)
    (hmode : c.mode = .existential) (heval : v ∈ extractorCode.eval q) :
    Peano ⊢ c.matrix/[(↑(extractedWitness v) : ClosedTerm ℒₒᵣ)] := by
  simpa only [PNP.AnnotatedHeytingChecker.searchMatrix, hmode] using (extractorCode_sound_of_parsed hvalid hdec heval).2.2

theorem extractorCode_sound_stability {q v : Nat} {c : Certificate}
    (hvalid : (PNP.NumericValidation.validRaw q && PNP.NumericCheckerComputability.certificateOk q) = true)
    (hdec : PNP.NumericAnnotatedChecker.decodeCertificate q = some c)
    (hmode : c.mode = .stability) (heval : v ∈ extractorCode.eval q) :
    Peano ⊢ ((∃¹ c.matrix) 🡒 c.matrix/[(↑(extractedWitness v) : ClosedTerm ℒₒᵣ)]) :=
  (PNP.EffectiveWitnessSearch.conditional_instance c.matrix (extractedWitness v)).mp
    (by simpa only [PNP.AnnotatedHeytingChecker.searchMatrix, hmode] using (extractorCode_sound_of_parsed hvalid hdec heval).2.2)

theorem extractorCode_checks_peano_proof {q v : Nat}
    (hvalid : (PNP.NumericValidation.validRaw q && PNP.NumericCheckerComputability.certificateOk q) = true)
    (heval : v ∈ extractorCode.eval q) :
    checkProofPeanoNat (extractedProofCode v) (substNumeralNat (targetNat q) (extractedWitness v)) = true := by
  obtain ⟨c, hc, _, hp, _⟩ := extractorCode_sound hvalid heval
  rw [targetNat_of_parsed hc, PNP.ComputablePeanoProof.substNumeralNat_quote, checkProofPeanoNat_iff]
  exact hp

theorem extractorCode_eval_zero : extractorCode.eval 0 = Part.some 0 :=
  extractorCode_eval_rejected
    (by rw [PNP.NumericValidation.validRaw_eq]; exact PNP.NumericAnnotatedChecker.malformed_zero_rejected)

theorem extractorCode_truthCertificate :
    let q := PNP.NumericAnnotatedChecker.certificateCode PNP.AnnotatedHeytingChecker.truthCertificate
    ∃ v : Nat, 0 < v ∧ extractorCode.eval q = Part.some v ∧
      Peano ⊢ (⊤ : ArithmeticSemisentence 1)/[(↑(extractedWitness v) : ClosedTerm ℒₒᵣ)] := by
  intro q
  have hv := (validRaw_and_certificateOk q).trans PNP.NumericAnnotatedChecker.truth_code_accepted
  have hmem := (extractorCode_eval_eq_extract q).symm ▸ Part.mem_some (PNP.NumericSearchTotalizer.extract q)
  have hpos := (extractorCode_sound_of_parsed hv (PNP.NumericAnnotatedChecker.decodeCertificate_code _) hmem).1
  exact ⟨PNP.NumericSearchTotalizer.extract q, hpos, extractorCode_eval_eq_extract q,
    extractorCode_sound_existential hv (PNP.NumericAnnotatedChecker.decodeCertificate_code _) rfl hmem⟩

end PNP.ExtractorNumeral
