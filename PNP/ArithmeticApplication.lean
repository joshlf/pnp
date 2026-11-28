import PNP.ArithmeticCorrespondence
import PNP.ComprehensionReduction
import PNP.SquareClockedFamily

/-! Standard identification of the selected arithmetic diagonal family, and
its PA consistency switch with the remaining uniform table-solver premise
exposed. No internal square-execution theorem is assumed to have been proved. -/
namespace PNP.ArithmeticApplication
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.ArithmeticEvaluator
open PNP.ArithmeticCorrespondence PNP.LanguageTransport PNP.PatternLanguage

/-- The HFS word wrapper is faithful; the proof uses the separately checked
conversion to the existing tape-list encoding. -/
theorem encodeWord_injective : Function.Injective (encodeWord (V := Nat)) := by
  intro xs ys h
  have he := congrArg (PNP.ArithmeticInput.input (V := Nat)) h
  simp only [PNP.ArithmeticInput.input_encodeWord] at he
  have hm := Encodable.encode_injective he
  exact (List.map_inj_right (fun _ _ h => Option.some.inj h)).mp hm

/-- The selected PA diagonal bit has exactly the earlier external meaning. -/
theorem bit_external (p i : Nat) :
    (PNP.DiagonalReduction.diagonalBit relation).Evalb ![p,i] ↔
      PNP.CodedClockedFamily.run i (PNP.ClockedDiagonal.testWord i p) ≠ some true := by
  have hr := relation_run i (PNP.ClockedDiagonal.testWord i p) true
  simp only [encode_external_testWord] at hr
  simpa [PNP.DiagonalReduction.diagonalBit, Semiformula.eval_substs,
    Matrix.fun_eq_vec_two, Matrix.fun_eq_vec_three] using not_congr hr

/-- The complete arithmetic family agrees with the already verified external
clocked diagonal language on the represented binary word. -/
theorem family_external (p : Nat) (xs : List Bool) :
    (PNP.DiagonalReduction.diagonalFamily relation).Evalb ![p,encodeWord xs] ↔
      PNP.ClockedDiagonal.language PNP.CodedClockedFamily.run p xs = true := by
  have hx (i : Nat) : (encodeWord xs : Nat) = testWord i p ↔
      PNP.ClockedDiagonal.testWord i p = xs := by
    have he := encode_external_testWord (V := Nat) i p
    simp only [natCast_nat] at he
    rw [← he, encodeWord_injective.eq_iff, eq_comm]
  have ha (i : Nat) : PNP.ClockedDiagonal.boundedAnswer PNP.CodedClockedFamily.run i
      (PNP.ClockedDiagonal.testWord i p) = false ↔
      PNP.CodedClockedFamily.run i (PNP.ClockedDiagonal.testWord i p) ≠ some true := by
    cases h : PNP.CodedClockedFamily.run i (PNP.ClockedDiagonal.testWord i p) with
    | none => simp [PNP.ClockedDiagonal.boundedAnswer,h]
    | some b => cases b <;> simp [PNP.ClockedDiagonal.boundedAnswer,h]
  simp [PNP.DiagonalReduction.diagonalFamily, family,
    Semiformula.eval_substs, Matrix.fun_eq_vec_two, Matrix.fun_eq_vec_three,
    bit_external, hx, PNP.ClockedDiagonal.language_support,
    PNP.ClockedDiagonal.support_spec, ha, and_comm]

/-- The arithmetic evaluator inherits the external square compiler theorem in
Nat. This standard statement does not supply its required uniform PA version. -/
theorem square_standard (p : Nat) (v xs : List Bool) :
    evaluate (PNP.SquareCompiler.compile p v) (encodeWord xs : Nat)
      (PNP.WordNormalization.length (encodeWord xs : Nat) + 1) =
        Encodable.encode (some (PNP.SquareCompiler.language p v xs)) := by
  rw [PNP.WordNormalization.length_encodeWord, evaluate_code_encodeWord]
  simp only [natCast_nat]
  rw [PNP.SquareCompiler.compile_correct p v xs (xs.length+1) (Nat.le_refl _)]

/-- The intended machine relation discharges exclusivity; the one remaining
computational PA premise is the uniform internal vector-table solver. -/
theorem ordinary_switch [Entailment.Consistent Peano]
    (htables : Peano ⊢ PNP.ComprehensionReduction.uniformTables relation) :
    (Peano ⊢ ∃¹ certificate relation
      (boundedSwitched (PNP.DiagonalReduction.diagonalFamily relation))) ∧
      ∀ w : Nat, Peano ⊬
        (certificate relation (boundedSwitched (PNP.DiagonalReduction.diagonalFamily relation)))/[(↑w : ClosedTerm ℒₒᵣ)] :=
  PNP.ComprehensionReduction.ordinary_switch relation htables pa_exclusive

end PNP.ArithmeticApplication
