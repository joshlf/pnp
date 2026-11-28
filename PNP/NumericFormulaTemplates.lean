import PNP.NumericCheckerComputability
import PNP.NumericTermOperations

/-! Numerical faithful and negative translations of classical arithmetic
syntax, with joint source-scope parsing and exact existing target templates. -/
namespace PNP.NumericFormulaTemplates
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Encodable
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.NumericIntuitionisticSyntax PNP.StandardRoot

abbrev bottomCode : Nat := node 0 []
def negCode (a : Nat) : Nat := node 4 [a,bottomCode]
@[primrec] theorem primrec_negCode : Primrec negCode := by unfold negCode; primrec

def atom (d : Nat) : Nat := node 1 [d.unpair.2.unpair.2.unpair.1,
  (Nat.natToList d.unpair.2.unpair.2.unpair.2).getD 0 0,
  (Nat.natToList d.unpair.2.unpair.2.unpair.2).getD 1 0]
@[primrec] theorem primrec_atom : Primrec atom := by unfold atom; primrec

/-- Convert canonical classical source syntax; malformed raw source handling
is supplied by the parser wrapper. Emitted negative templates are not revisited. -/
def convert (negative : Bool) : Nat → Nat
  | 0 => 0
  | d+1 =>
    if d.unpair.1=0 then if negative then negCode (negCode (atom d)) else atom d
    else if d.unpair.1=1 then negCode (atom d)
    else if d.unpair.1=2 then negCode bottomCode
    else if d.unpair.1=3 then bottomCode
    else if d.unpair.1=4 then
      node 2 [convert negative d.unpair.2.unpair.1,convert negative d.unpair.2.unpair.2]
    else if d.unpair.1=5 then
      if negative then negCode (node 2 [negCode (convert negative d.unpair.2.unpair.1),
        negCode (convert negative d.unpair.2.unpair.2)])
      else node 3 [convert negative d.unpair.2.unpair.1,convert negative d.unpair.2.unpair.2]
    else if d.unpair.1=6 then node 5 [convert negative d.unpair.2]
    else if d.unpair.1=7 then
      if negative then negCode (node 5 [negCode (convert negative d.unpair.2)])
      else node 6 [convert negative d.unpair.2]
    else 0
termination_by e => e
decreasing_by all_goals
  first
  | exact Nat.lt_succ_of_le (le_trans (Nat.unpair_left_le _) (Nat.unpair_right_le _))
  | exact Nat.lt_succ_of_le (le_trans (Nat.unpair_right_le _) (Nat.unpair_right_le _))
  | exact Nat.lt_succ_of_le (Nat.unpair_right_le _)

def table (b : Bool) (e : Nat) : List Nat := (List.range e).map (convert b)
@[simp] theorem table_length (b : Bool) (e : Nat) : (table b e).length=e := by simp [table]
theorem table_getD (b : Bool) (e j : Nat) (hj : j<e) :
    (table b e).getD j 0=convert b j := by
  simp [table,List.getD,List.getElem?_map,List.getElem?_range hj]

def step (negative : Bool) (T : List Nat) : Nat :=
  if T.length=0 then 0 else
    let d := T.length-1
    if d.unpair.1=0 then if negative then negCode (negCode (atom d)) else atom d
    else if d.unpair.1=1 then negCode (atom d)
    else if d.unpair.1=2 then negCode bottomCode
    else if d.unpair.1=3 then bottomCode
    else if d.unpair.1=4 then node 2 [T.getD d.unpair.2.unpair.1 0,T.getD d.unpair.2.unpair.2 0]
    else if d.unpair.1=5 then
      if negative then negCode (node 2 [negCode (T.getD d.unpair.2.unpair.1 0),
        negCode (T.getD d.unpair.2.unpair.2 0)])
      else node 3 [T.getD d.unpair.2.unpair.1 0,T.getD d.unpair.2.unpair.2 0]
    else if d.unpair.1=6 then node 5 [T.getD d.unpair.2 0]
    else if d.unpair.1=7 then
      if negative then negCode (node 5 [negCode (T.getD d.unpair.2 0)])
      else node 6 [T.getD d.unpair.2 0]
    else 0

theorem step_table (b : Bool) (e : Nat) : step b (table b e)=convert b e := by
  cases e with
  | zero => simp [step,convert]
  | succ d =>
    have h1 : d.unpair.2.unpair.1<d+1 :=
      Nat.lt_succ_of_le (le_trans (Nat.unpair_left_le _) (Nat.unpair_right_le _))
    have h2 : d.unpair.2.unpair.2<d+1 :=
      Nat.lt_succ_of_le (le_trans (Nat.unpair_right_le _) (Nat.unpair_right_le _))
    have h3 : d.unpair.2<d+1 := Nat.lt_succ_of_le (Nat.unpair_right_le _)
    simp only [step,table_length,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,convert,
      table_getD b (d+1) _ h1,table_getD b (d+1) _ h2,table_getD b (d+1) _ h3]

@[primrec] theorem primrec_step : Primrec₂ step := by unfold step; primrec
@[primrec] theorem primrec_convert : Primrec₂ convert :=
  Primrec.nat_strong_rec _ (g := fun b T => some (step b T))
    (Primrec.option_some.comp primrec_step) fun b e => congrArg some (step_table b e)

/-- Both modes use the project's exact existing syntax translations. -/
def translated {ξ : Type*} {n : Nat} (b : Bool) (A : Semiformula ℒₒᵣ ξ n) :
    Semiformulaᵢ ℒₒᵣ ξ n := if b then Aᴺ else intuitionisticReading A

theorem convert_encode {ξ : Type*} [Encodable ξ] {n : Nat} (b : Bool)
    (A : Semiformula ℒₒᵣ ξ n) : convert b (encode A)=encode (translated b A) := by
  induction A using Semiformula.rec' with
  | hrel r v =>
    cases r <;> cases b <;>
      simp [translated,Semiformula.encode_eq_toNat,Semiformula.toNat,convert,atom,
        negCode,NumericIntuitionisticSyntax.toNat,Semiformulaᵢ.neg_def,intuitionisticReading,
        Matrix.vecToNat,Nat.natToList] <;> rfl
  | hnrel r v =>
    cases r <;> cases b <;>
      simp [translated,Semiformula.encode_eq_toNat,Semiformula.toNat,convert,atom,
        negCode,NumericIntuitionisticSyntax.toNat,Semiformulaᵢ.neg_def,intuitionisticReading,
        Matrix.vecToNat,Nat.natToList] <;> rfl
  | hverum => cases b <;> simp [translated,Semiformula.encode_eq_toNat,Semiformula.toNat,convert,
      negCode,NumericIntuitionisticSyntax.toNat,Semiformulaᵢ.verum_def,Semiformulaᵢ.neg_def,intuitionisticReading]
  | hfalsum => cases b <;> simp [translated,Semiformula.encode_eq_toNat,Semiformula.toNat,convert,
      NumericIntuitionisticSyntax.toNat,intuitionisticReading]
  | hand A B ihA ihB =>
    cases b <;> simp_all [translated,Semiformula.encode_eq_toNat,Semiformula.toNat,convert,
      NumericIntuitionisticSyntax.toNat,intuitionisticReading]
  | hor A B ihA ihB =>
    cases b <;> simp_all [translated,Semiformula.encode_eq_toNat,Semiformula.toNat,convert,
      negCode,NumericIntuitionisticSyntax.toNat,Semiformulaᵢ.neg_def,intuitionisticReading]
  | hall A ih =>
    cases b <;> simp_all [translated,Semiformula.encode_eq_toNat,Semiformula.toNat,convert,
      NumericIntuitionisticSyntax.toNat,intuitionisticReading]
  | hexs A ih =>
    cases b <;> simp_all [translated,Semiformula.encode_eq_toNat,Semiformula.toNat,convert,
      negCode,NumericIntuitionisticSyntax.toNat,Semiformulaᵢ.neg_def,intuitionisticReading]

variable {ζ : Type*} [Primcodable ζ]

/-- The existing scope-aware classical decoder, retaining its canonical code. -/
def classicalEntry (n e : Nat) : Nat := encode (decode e : Option (Semiformula ℒₒᵣ ζ n))
@[primrec] theorem primrec_classicalEntry : Primrec₂ (classicalEntry (ζ := ζ)) :=
  Semiformula.encode_ofNat_primrec

/-- Failure is zero; success is the exact translated code plus one. -/
def translateParsed (b : Bool) (n e : Nat) : Nat :=
  let a := classicalEntry (ζ := ζ) n e
  if a=0 then 0 else convert b (a-1)+1

theorem primrec_translateParsed : Primrec fun p : Bool × Nat × Nat =>
    translateParsed (ζ := ζ) p.1 p.2.1 p.2.2 := by
  unfold translateParsed
  primrec

theorem translateParsed_eq {n : Nat} (b : Bool) (e : Nat) :
    translateParsed (ζ := ζ) b n e =
      encode ((decode e : Option (Semiformula ℒₒᵣ ζ n)).map (translated b)) := by
  cases he : (decode e : Option (Semiformula ℒₒᵣ ζ n)) with
  | none => simp [translateParsed,classicalEntry,he]
  | some A => simp [translateParsed,classicalEntry,he,convert_encode]

@[primrec] theorem primrec_translated {n : Nat} (b : Bool) :
    Primrec (translated b : Semiformula ℒₒᵣ ζ n → _) := by
  apply Primrec.encode_iff.mp
  exact (primrec_convert.comp (Primrec.const b) Primrec.encode).of_eq (fun A => convert_encode b A)

/-- A numerical target for the original two header modes. Both malformed
matrices and unknown modes return failure, never a default successful formula. -/
def targetCode (mode a : Nat) : Nat :=
  let t := translateParsed (ζ := Empty) true 1 a
  if t=0 then 0 else
    let e := node 6 [t-1]
    if mode=0 then e+1
    else if mode=1 then node 4 [negCode (negCode e),e]+1
    else 0

@[primrec] theorem primrec_targetCode : Primrec₂ targetCode := by
  have ht : Primrec fun p : Nat × Nat => translateParsed (ζ := Empty) true 1 p.2 :=
    (primrec_translateParsed (ζ := Empty)).comp
      ((Primrec.const true).pair ((Primrec.const 1).pair Primrec.snd))
  unfold targetCode
  primrec

/-- Exact reconstruction of the existing typed checker target. This does not
assert the validity of any derivation carrying the header. -/
theorem targetCode_correct (c : PNP.AnnotatedHeytingChecker.Certificate) :
    targetCode (PNP.NumericAnnotatedChecker.modeCode c.mode) (encode c.matrix) =
      encode (some (PNP.AnnotatedHeytingChecker.conclusion c)) := by
  rcases c with ⟨mode,A,axioms,nodes,result⟩
  cases mode <;>
    simp [targetCode,translateParsed_eq,translated,PNP.NumericAnnotatedChecker.modeCode,
      PNP.AnnotatedHeytingChecker.conclusion,NumericIntuitionisticSyntax.toNat,
      Semiformulaᵢ.neg_def,negCode]

end PNP.NumericFormulaTemplates
