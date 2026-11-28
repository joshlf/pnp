import PNP.CodedClockedFamily
import PNP.SingletonAutomata

/-! Uniform arithmetic coding for the specific ordinary-language construction.
The candidate packing agrees with the external enumeration. Test words use
Foundation's finite-sequence representation and agree with an explicit HFS
encoding of external Boolean words. Translation to BinaryMachine's distinct
Encodable list representation and its arithmetic evaluator remains separate. -/
namespace PNP.ArithmeticCoding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

noncomputable def pack (e c k : V) : V := ⟪e, ⟪c,k⟫⟫
noncomputable def program (w : V) : V := π₁ w
noncomputable def coefficient (w : V) : V := π₁ (π₂ w)
noncomputable def exponent (w : V) : V := π₂ (π₂ w)

@[simp] theorem program_pack (e c k : V) : program (pack e c k) = e := by simp [program, pack]
@[simp] theorem coefficient_pack (e c k : V) : coefficient (pack e c k) = c := by simp [coefficient, pack]
@[simp] theorem exponent_pack (e c k : V) : exponent (pack e c k) = k := by simp [exponent, pack]
@[simp] theorem pack_projections (w : V) : pack (program w) (coefficient w) (exponent w) = w := by
  simp [pack, program, coefficient, exponent]

def packDef : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  “w e c k. ∃ q <⁺ w, !pairDef q c k ∧ !pairDef w e q”
def programDef : 𝚺ᴬ₀.Semisentence 2 := pi₁Def
def coefficientDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “c w. ∃ q <⁺ w, !pi₂Def q w ∧ !pi₁Def c q”
def exponentDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “k w. ∃ q <⁺ w, !pi₂Def q w ∧ !pi₂Def k q”

@[simp] theorem packDef_eval (w e c k : V) : packDef.val.Evalb ![w,e,c,k] ↔ w = pack e c k := by
  simp [packDef, pack]
  rintro rfl
  simp
@[simp] theorem programDef_eval (e w : V) : programDef.val.Evalb ![e,w] ↔ e = program w := by
  simp [programDef, program]
@[simp] theorem coefficientDef_eval (c w : V) : coefficientDef.val.Evalb ![c,w] ↔ c = coefficient w := by
  simp [coefficientDef, coefficient]
@[simp] theorem exponentDef_eval (k w : V) : exponentDef.val.Evalb ![k,w] ↔ k = exponent w := by
  simp [exponentDef, exponent]

instance pack_defined : 𝚺ᴬ₀-Function₃[V] pack via packDef := .mk fun v => by
  simp [packDef, pack]
  intro h
  simp [h]
instance program_defined : 𝚺ᴬ₀-Function₁[V] program via programDef := .mk fun v => by
  simp [programDef, program]
instance coefficient_defined : 𝚺ᴬ₀-Function₁[V] coefficient via coefficientDef := .mk fun v => by
  simp [coefficientDef, coefficient]
instance exponent_defined : 𝚺ᴬ₀-Function₁[V] exponent via exponentDef := .mk fun v => by
  simp [exponentDef, exponent]

instance pack_definable : 𝚺ᴬ₀-Function₃[V] pack := pack_defined.to_definable
instance program_definable : 𝚺ᴬ₀-Function₁[V] program := program_defined.to_definable
instance coefficient_definable : 𝚺ᴬ₀-Function₁[V] coefficient := coefficient_defined.to_definable
instance exponent_definable : 𝚺ᴬ₀-Function₁[V] exponent := exponent_defined.to_definable

/-- Uniform graph totality and the three packing/projection identities in PA,
including arbitrary nonstandard program, coefficient and exponent values. -/
theorem pa_pack : Peano ⊢ (“∀ e, ∀ c, ∀ k, ∃ w,
    !packDef.val w e c k ∧ !programDef.val e w ∧ !coefficientDef.val c w ∧ !exponentDef.val k w” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro V _ _
  simp [models_iff, packDef, programDef, coefficientDef, exponentDef]

theorem pack_nat (e c k : Nat) : pack e c k = PNP.CodedClockedFamily.index e c k := by
  simp [pack, PNP.CodedClockedFamily.index, nat_pair_eq]

lemma pi_one_nat (w : Nat) : (π₁ w : Nat) = w.unpair.1 := by
  have h : (⟪w.unpair.1, w.unpair.2⟫ : Nat) = w := by
    simp [nat_pair_eq]
  have hp := congrArg (fun z : Nat => π₁ z) h
  simpa using hp.symm
lemma pi_two_nat (w : Nat) : (π₂ w : Nat) = w.unpair.2 := by
  have h : (⟪w.unpair.1, w.unpair.2⟫ : Nat) = w := by
    simp [nat_pair_eq]
  have hp := congrArg (fun z : Nat => π₂ z) h
  simpa using hp.symm

theorem projections_nat (w : Nat) :
    (program w, coefficient w, exponent w) = PNP.CodedClockedFamily.enumerate w := by
  simp [program, coefficient, exponent, pi_one_nat, pi_two_nat,
    PNP.CodedClockedFamily.enumerate]

/-- Repeat a symbol by actual arithmetized finite-sequence recursion. -/
def repeatBlueprint : PR.Blueprint 2 where
  zero := .mkSigma “z a s. z = s”
  succ := .mkSigma “u z i a s. !seqConsDef u z a”

noncomputable def repeatConstruction : PR.Construction V repeatBlueprint where
  zero := fun v => v 1
  succ := fun v _ z => z ⁀' v 0
  zero_defined := .mk fun _ => by simp [repeatBlueprint]
  succ_defined := .mk fun _ => by simp [repeatBlueprint]

noncomputable def repeatAppend (a s n : V) : V := repeatConstruction.result ![a,s] n
@[simp] theorem repeat_zero (a s : V) : repeatAppend a s 0 = s := by simp [repeatAppend, repeatConstruction]
@[simp] theorem repeat_succ (a s n : V) : repeatAppend a s (n+1) = repeatAppend a s n ⁀' a := by
  simp [repeatAppend, repeatConstruction]

def repeatDef : 𝚺ᴬ₁.Semisentence 4 := repeatBlueprint.resultDef
instance repeat_defined : 𝚺ᴬ₁-Function₃[V] (fun n a s => repeatAppend a s n) via repeatDef := .mk
  fun v => by simp [repeatDef, repeatConstruction.result_defined_iff]; rfl
instance repeat_definable : 𝚺ᴬ₁-Function₃[V] (fun n a s => repeatAppend a s n) := repeat_defined.to_definable

def repeatOrderedDef : 𝚺ᴬ₁.Semisentence 4 := repeatDef.rew (Rew.subst ![#0,#3,#1,#2])
instance repeat_ordered_defined : 𝚺ᴬ₁-Function₃[V] repeatAppend via repeatOrderedDef := .mk
  fun _ => by simp [repeatOrderedDef]
instance repeat_ordered_definable : 𝚺ᴬ₁-Function₃[V] repeatAppend := repeat_ordered_defined.to_definable

lemma sequence_zero : Seq (0 : V) := by simpa [emptyset_def] using (seq_empty (V := V))

theorem repeat_sequence (a s n : V) (hs : Seq s) : Seq (repeatAppend a s n) := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simpa using hs
  case succ n ih => simpa using ih.seqCons a

theorem repeat_length (a s n : V) (hs : Seq s) : lh (repeatAppend a s n) = lh s + n := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ n ih => simp [repeat_sequence a s n hs, ih, add_assoc]

/-- The internal sequence 1^i 0^(p+1), at possibly nonstandard i,p. -/
noncomputable def testWord (i p : V) : V := repeatAppend 0 (repeatAppend 1 0 i) (p+1)

theorem testWord_sequence (i p : V) : Seq (testWord i p) := by
  exact repeat_sequence 0 _ _ (repeat_sequence 1 0 i sequence_zero)

theorem testWord_length (i p : V) : lh (testWord i p) = i+p+1 := by
  unfold testWord
  rw [repeat_length _ _ _ (repeat_sequence 1 0 i sequence_zero),
    repeat_length _ _ _ sequence_zero]
  simp [← emptyset_def, add_assoc]

theorem testWord_injective (p : V) : Function.Injective (fun i : V => testWord i p) := by
  intro i j hij
  have hh := congrArg lh hij
  simpa only [testWord_length, add_left_inj] using hh

/-- The actual Σ₁ arithmetic graph of the two concatenated repetitions. -/
def testWordDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “w i p. ∃ ones, !repeatDef ones i 1 0 ∧ !repeatDef w (p + 1) 0 ones”

instance testWord_defined : 𝚺ᴬ₁-Function₂[V] testWord via testWordDef := .mk
  fun _ => by simp [testWordDef, testWord]

instance testWord_definable : 𝚺ᴬ₁-Function₂[V] testWord := testWord_defined.to_definable

@[simp] theorem testWordDef_eval (w i p : V) :
    testWordDef.val.Evalb ![w,i,p] ↔ w = testWord i p := by simp

/-- Uniform PA existence of an actual sequence representing 1^i 0^(p+1),
with its exact length. The quantifiers include nonstandard i and p. -/
theorem pa_testWord_total_length : Peano ⊢ (“∀ i, ∀ p, ∃ w,
    !testWordDef.val w i p ∧ :Seq w ∧ !lhDef.val (i + p + 1) w” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro V _ _
  suffices h : ∀ i p : V, ∃ w : V, w = testWord i p ∧ Seq w ∧ lh w = i + p + 1 by
    simpa [models_iff, testWordDef, testWord, eq_comm,
      Semiformula.eval_substs, Rew.q_subst, Function.comp_def] using h
  intro i p
  exact ⟨testWord i p, rfl, testWord_sequence i p, testWord_length i p⟩

theorem pa_testWord_functional : Peano ⊢ (“∀ i, ∀ p, ∀ u, ∀ v,
    !testWordDef.val u i p → !testWordDef.val v i p → u = v” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro V _ _
  simp [models_iff, testWordDef, Semiformula.eval_substs, Rew.q_subst, Function.comp_def]

/-- Every value satisfying the graph has the stated sequence shape and
length; this form is convenient for later arithmetic execution invariants. -/
theorem pa_testWord_length : Peano ⊢ (“∀ i, ∀ p, ∀ w,
    !testWordDef.val w i p → (:Seq w ∧ !lhDef.val (i + p + 1) w)” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro V _ _
  suffices h : ∀ i p w : V, w = testWord i p → Seq w ∧ lh w = i + p + 1 by
    simpa [models_iff, testWordDef, testWord, eq_comm,
      Semiformula.eval_substs, Rew.q_subst, Function.comp_def] using h
  rintro i p w rfl
  exact ⟨testWord_sequence i p, testWord_length i p⟩

/-- PA proves injectivity along every fixed p channel, not only for numeral
instances. Equality of sequence codes implies equality of their lengths. -/
theorem pa_testWord_injective : Peano ⊢ (“∀ p, ∀ i, ∀ j, ∀ w,
    !testWordDef.val w i p → !testWordDef.val w j p → i = j” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro V _ _
  suffices h : ∀ p i j w : V, w = testWord i p → w = testWord j p → i = j by
    simpa [models_iff, testWordDef, testWord,
      Semiformula.eval_substs, Rew.q_subst, Function.comp_def] using h
  intro p i j w hi hj
  exact testWord_injective p (hi.symm.trans hj)

/-- Encode a standard finite Boolean list by successively appending its bits
to the actual HFS sequence. This is different from Encodable.encode on lists. -/
noncomputable def encodeFrom (s : V) (xs : List Bool) : V :=
  xs.foldl (fun t b => t ⁀' (if b then 1 else 0)) s

noncomputable def encodeWord (xs : List Bool) : V := encodeFrom 0 xs

@[simp] theorem encodeFrom_nil (s : V) : encodeFrom s [] = s := rfl

theorem encodeFrom_append (s : V) (xs ys : List Bool) :
    encodeFrom s (xs ++ ys) = encodeFrom (encodeFrom s xs) ys := by
  simp [encodeFrom, List.foldl_append]

theorem encodeFrom_sequence (s : V) (xs : List Bool) (hs : Seq s) : Seq (encodeFrom s xs) := by
  induction xs generalizing s with
  | nil => exact hs
  | cons b xs ih => exact ih (s ⁀' (if b then 1 else 0)) (hs.seqCons _)

theorem encodeFrom_length (s : V) (xs : List Bool) (hs : Seq s) :
    lh (encodeFrom s xs) = lh s + (xs.length : V) := by
  induction xs generalizing s with
  | nil => simp
  | cons b xs ih =>
      change lh (encodeFrom (s ⁀' (if b then 1 else 0)) xs) = _
      rw [ih _ (hs.seqCons _)]
      simp [hs, add_assoc, add_comm]

theorem encodeWord_sequence (xs : List Bool) : Seq (encodeWord (V := V) xs) :=
  encodeFrom_sequence 0 xs sequence_zero

theorem encodeWord_length (xs : List Bool) : lh (encodeWord (V := V) xs) = (xs.length : V) := by
  have hz : lh (0 : V) = 0 := by simpa [emptyset_def] using (lh_empty (V := V))
  simpa [encodeWord, hz] using encodeFrom_length (0 : V) xs sequence_zero

theorem encodeFrom_replicate (s : V) (b : Bool) (n : Nat) :
    encodeFrom s (List.replicate n b) = repeatAppend (if b then 1 else 0) s (n : V) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.replicate_succ', encodeFrom_append, ih]
      simp [encodeFrom]

/-- Standard Boolean test words have exactly the internal arithmetic code
constructed by model-level recursion, in every IΣ₁ model. -/
theorem encode_external_testWord (i p : Nat) :
    encodeWord (V := V) (PNP.ClockedDiagonal.testWord i p) = testWord (i : V) (p : V) := by
  simp [encodeWord, PNP.ClockedDiagonal.testWord, PNP.FiniteDiagonal.encode,
    encodeFrom_append, encodeFrom_replicate, testWord]

theorem testWord_natCast (i p : Nat) :
    ((testWord i p : Nat) : V) = testWord (i : V) (p : V) := by
  simpa using DefinedFunction.shigmaOne_absolute_func V
    (testWord_defined (V := Nat)) (testWord_defined (V := V)) ![i,p]

/-- Exact tags for the bounded evaluator's Option Bool results. This is an
encoding convention, not a graph representation of the evaluator itself. -/
def outputTag : Option Bool → Nat
  | none => 0
  | some false => 1
  | some true => 2

theorem outputTag_eq_encode (b : Option Bool) : outputTag b = Encodable.encode b := by
  cases b with
  | none => rfl
  | some b => cases b <;> rfl

/-- The three output tags cover exactly the finite initial
segment below 3 in every PA model. -/
theorem pa_output_tags : Peano ⊢ (“∀ u, (u < 3 ↔ u = 0 ∨ u = 1 ∨ u = 2)” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro V _ _
  suffices h : ∀ u : V, u < 3 ↔ u = 0 ∨ u = 1 ∨ u = 2 by
    simpa [models_iff] using h
  intro u
  constructor
  · intro hu
    have hu' : u < ORingStructure.numeral 3 := by simpa [numeral_eq_natCast] using hu
    obtain ⟨i, hi⟩ := lt_numeral_iff.mp hu'
    have hv : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by omega
    rcases hv with hv | hv | hv <;> simp_all
  · rintro (rfl | rfl | rfl)
    · exact_mod_cast (by decide : (0 : Nat) < 3)
    · exact_mod_cast (by decide : (1 : Nat) < 3)
    · exact_mod_cast (by decide : (2 : Nat) < 3)

end PNP.ArithmeticCoding
