import PNP.CodedClockedFamily
import PNP.SingletonAutomata

/-!
# Uniform Arithmetic Coding for Clocked Candidates and Test Words (`PNP.ArithmeticCoding`)

This module constructs the `IΣ₁`-definable (and hence PA-provable) arithmetic
coding layer shared across the arithmetized diagonalization development:

1. **Candidate packing (`pack`, `program`, `coefficient`, `exponent`)**:
   `Δ₀` (`𝚺ᴬ₀`) nested pairing `⟪e, ⟪c, k⟫⟫` matching the external
   `CodedClockedFamily.index` / `enumerate` bijection on `Nat`.
2. **Arithmetized sequence repetition and diagonal test words (`repeatAppend`,
   `testWord`)**: `Σ₁` primitive-recursive construction of the HFS sequence
   `1^i 0^(p+1)` in any `IΣ₁` model `V` (including nonstandard `i, p`), together
   with PA theorems for totality, functionality, exact length `i + p + 1`, and
   injectivity in `i` along each fixed channel `p`.
3. **Standard-word correspondence (`encodeWord`) and output tags (`outputTag`)**:
   explicit HFS encoding of standard `List Bool` words matching
   `ClockedDiagonal.testWord`, plus the `0 / 1 / 2` tag convention for
   `Option Bool` evaluator outcomes.

**Scope boundary:** `encodeWord` uses Foundation's HFS finite-sequence
representation (`Seq`, `⁀'`, `lh`), which is distinct from `BinaryMachine`'s
`Encodable` cons-list encoding. Conversion between the two representations and
the arithmetized machine evaluator itself are developed in `ArithmeticInput`,
`ArithmeticMachine`, and `ArithmeticEvaluator`.
-/
namespace PNP.ArithmeticCoding
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Packs a clocked candidate triple `(e, c, k)` (program code, clock
coefficient, clock exponent) into a single code `⟪e, ⟪c, k⟫⟫` in any `IΣ₁`
model `V`. -/
noncomputable def pack (e c k : V) : V := ⟪e, ⟪c,k⟫⟫

/-- First projection of a packed candidate code: the program code `e`. -/
noncomputable def program (w : V) : V := π₁ w

/-- Second projection of a packed candidate code: the clock coefficient `c`. -/
noncomputable def coefficient (w : V) : V := π₁ (π₂ w)

/-- Third projection of a packed candidate code: the clock exponent `k`. -/
noncomputable def exponent (w : V) : V := π₂ (π₂ w)

/-- `program` recovers the first component of `pack e c k`. -/
@[simp] theorem program_pack (e c k : V) : program (pack e c k) = e := by simp [program, pack]

/-- `coefficient` recovers the second component of `pack e c k`. -/
@[simp] theorem coefficient_pack (e c k : V) : coefficient (pack e c k) = c := by simp [coefficient, pack]

/-- `exponent` recovers the third component of `pack e c k`. -/
@[simp] theorem exponent_pack (e c k : V) : exponent (pack e c k) = k := by simp [exponent, pack]

/-- Repacking the three projections of `w` recovers `w`. -/
@[simp] theorem pack_projections (w : V) : pack (program w) (coefficient w) (exponent w) = w := by
  simp [pack, program, coefficient, exponent]

/-- `𝚺ᴬ₀` formula defining the graph `w = pack e c k`. -/
def packDef : 𝚺ᴬ₀.Semisentence 4 := .mkSigma
  “w e c k. ∃ q <⁺ w, !pairDef q c k ∧ !pairDef w e q”

/-- `𝚺ᴬ₀` formula defining the graph `e = program w`. -/
def programDef : 𝚺ᴬ₀.Semisentence 2 := pi₁Def

/-- `𝚺ᴬ₀` formula defining the graph `c = coefficient w`. -/
def coefficientDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “c w. ∃ q <⁺ w, !pi₂Def q w ∧ !pi₁Def c q”

/-- `𝚺ᴬ₀` formula defining the graph `k = exponent w`. -/
def exponentDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “k w. ∃ q <⁺ w, !pi₂Def q w ∧ !pi₂Def k q”

/-- Semantic evaluation of `packDef` in any `IΣ₁` model. -/
@[simp] theorem packDef_eval (w e c k : V) : packDef.val.Evalb ![w,e,c,k] ↔ w = pack e c k := by
  simp [packDef, pack]
  rintro rfl
  simp

/-- Semantic evaluation of `programDef` in any `IΣ₁` model. -/
@[simp] theorem programDef_eval (e w : V) : programDef.val.Evalb ![e,w] ↔ e = program w := by
  simp [programDef, program]

/-- Semantic evaluation of `coefficientDef` in any `IΣ₁` model. -/
@[simp] theorem coefficientDef_eval (c w : V) : coefficientDef.val.Evalb ![c,w] ↔ c = coefficient w := by
  simp [coefficientDef, coefficient]

/-- Semantic evaluation of `exponentDef` in any `IΣ₁` model. -/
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
holding for arbitrary (including nonstandard) program, coefficient, and exponent
values. -/
theorem pa_pack : Peano ⊢ (“∀ e, ∀ c, ∀ k, ∃ w,
    !packDef.val w e c k ∧ !programDef.val e w ∧ !coefficientDef.val c w ∧ !exponentDef.val k w” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro V _ _
  simp [models_iff, packDef, programDef, coefficientDef, exponentDef]

/-- On standard `Nat`, `pack e c k` agrees definitionally with
`CodedClockedFamily.index e c k`. -/
theorem pack_nat (e c k : Nat) : pack e c k = PNP.CodedClockedFamily.index e c k := by
  simp [pack, PNP.CodedClockedFamily.index, nat_pair_eq]

/-- On `Nat`, Foundation's first pairing projection `π₁` agrees with
`Nat.unpair.1`. -/
lemma pi_one_nat (w : Nat) : (π₁ w : Nat) = w.unpair.1 := by
  have h : (⟪w.unpair.1, w.unpair.2⟫ : Nat) = w := by
    simp [nat_pair_eq]
  have hp := congrArg (fun z : Nat => π₁ z) h
  simpa using hp.symm

/-- On `Nat`, Foundation's second pairing projection `π₂` agrees with
`Nat.unpair.2`. -/
lemma pi_two_nat (w : Nat) : (π₂ w : Nat) = w.unpair.2 := by
  have h : (⟪w.unpair.1, w.unpair.2⟫ : Nat) = w := by
    simp [nat_pair_eq]
  have hp := congrArg (fun z : Nat => π₂ z) h
  simpa using hp.symm

/-- On standard `Nat`, the three projections `(program w, coefficient w,
exponent w)` agree with `CodedClockedFamily.enumerate w`. -/
theorem projections_nat (w : Nat) :
    (program w, coefficient w, exponent w) = PNP.CodedClockedFamily.enumerate w := by
  simp [program, coefficient, exponent, pi_one_nat, pi_two_nat,
    PNP.CodedClockedFamily.enumerate]

/-- Primitive-recursive blueprint for appending a constant element `a` onto an
HFS sequence `s` repeatedly. -/
def repeatBlueprint : PR.Blueprint 2 where
  zero := .mkSigma “z a s. z = s”
  succ := .mkSigma “u z i a s. !seqConsDef u z a”

/-- Model-level primitive-recursive realization of `repeatBlueprint` in an `IΣ₁`
model `V`. -/
noncomputable def repeatConstruction : PR.Construction V repeatBlueprint where
  zero := fun v => v 1
  succ := fun v _ z => z ⁀' v 0
  zero_defined := .mk fun _ => by simp [repeatBlueprint]
  succ_defined := .mk fun _ => by simp [repeatBlueprint]

/-- Appends symbol `a` to the HFS sequence `s` exactly `n` times (in any `IΣ₁`
model `V`, including nonstandard `n`). -/
noncomputable def repeatAppend (a s n : V) : V := repeatConstruction.result ![a,s] n

/-- Appending `0` times leaves `s` unchanged. -/
@[simp] theorem repeat_zero (a s : V) : repeatAppend a s 0 = s := by simp [repeatAppend, repeatConstruction]

/-- Appending `n + 1` times appends one final copy of `a` to `repeatAppend a s n`. -/
@[simp] theorem repeat_succ (a s n : V) : repeatAppend a s (n+1) = repeatAppend a s n ⁀' a := by
  simp [repeatAppend, repeatConstruction]

/-- `𝚺ᴬ₁` graph formula for `(n, a, s) ↦ repeatAppend a s n` (with recursion
counter `n` in argument slot 1). -/
def repeatDef : 𝚺ᴬ₁.Semisentence 4 := repeatBlueprint.resultDef
instance repeat_defined : 𝚺ᴬ₁-Function₃[V] (fun n a s => repeatAppend a s n) via repeatDef := .mk
  fun v => by simp [repeatDef, repeatConstruction.result_defined_iff]; rfl
instance repeat_definable : 𝚺ᴬ₁-Function₃[V] (fun n a s => repeatAppend a s n) := repeat_defined.to_definable

/-- `𝚺ᴬ₁` graph formula for `repeatAppend` in its natural argument order
`(a, s, n)`. -/
def repeatOrderedDef : 𝚺ᴬ₁.Semisentence 4 := repeatDef.rew (Rew.subst ![#0,#3,#1,#2])
instance repeat_ordered_defined : 𝚺ᴬ₁-Function₃[V] repeatAppend via repeatOrderedDef := .mk
  fun _ => by simp [repeatOrderedDef]
instance repeat_ordered_definable : 𝚺ᴬ₁-Function₃[V] repeatAppend := repeat_ordered_defined.to_definable

/-- Zero encodes the empty HFS sequence. -/
lemma sequence_zero : Seq (0 : V) := by simpa [emptyset_def] using (seq_empty (V := V))

/-- Repeatedly appending to a valid HFS sequence yields a valid HFS sequence
(proved by `IΣ₁` induction). -/
theorem repeat_sequence (a s n : V) (hs : Seq s) : Seq (repeatAppend a s n) := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simpa using hs
  case succ n ih => simpa using ih.seqCons a

/-- Appending `a` `n` times to a valid HFS sequence `s` increases its length by
`n`. -/
theorem repeat_length (a s n : V) (hs : Seq s) : lh (repeatAppend a s n) = lh s + n := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ n ih => simp [repeat_sequence a s n hs, ih, add_assoc]

/-- The internal HFS sequence encoding the diagonal test word `1^i 0^(p+1)`,
defined uniformly at possibly nonstandard `i, p` in `V`. -/
noncomputable def testWord (i p : V) : V := repeatAppend 0 (repeatAppend 1 0 i) (p+1)

/-- Every `testWord i p` is a valid HFS sequence. -/
theorem testWord_sequence (i p : V) : Seq (testWord i p) := by
  exact repeat_sequence 0 _ _ (repeat_sequence 1 0 i sequence_zero)

/-- The HFS sequence `testWord i p` has exact length `i + p + 1`. -/
theorem testWord_length (i p : V) : lh (testWord i p) = i+p+1 := by
  unfold testWord
  rw [repeat_length _ _ _ (repeat_sequence 1 0 i sequence_zero),
    repeat_length _ _ _ sequence_zero]
  simp [← emptyset_def, add_assoc]

/-- For fixed channel `p`, `i ↦ testWord i p` is injective because the sequence
length `i + p + 1` uniquely determines `i`. -/
theorem testWord_injective (p : V) : Function.Injective (fun i : V => testWord i p) := by
  intro i j hij
  have hh := congrArg lh hij
  simpa only [testWord_length, add_left_inj] using hh

/-- `𝚺ᴬ₁` arithmetic graph formula for `w = testWord i p`, formed by
concatenating `i` ones and `p + 1` zeros. -/
def testWordDef : 𝚺ᴬ₁.Semisentence 3 := .mkSigma
  “w i p. ∃ ones, !repeatDef ones i 1 0 ∧ !repeatDef w (p + 1) 0 ones”

instance testWord_defined : 𝚺ᴬ₁-Function₂[V] testWord via testWordDef := .mk
  fun _ => by simp [testWordDef, testWord]

instance testWord_definable : 𝚺ᴬ₁-Function₂[V] testWord := testWord_defined.to_definable

/-- Semantic evaluation of `testWordDef` in any `IΣ₁` model. -/
@[simp] theorem testWordDef_eval (w i p : V) :
    testWordDef.val.Evalb ![w,i,p] ↔ w = testWord i p := by simp

/-- Uniform PA theorem: for all `i` and `p` (including nonstandard elements),
there exists an HFS sequence satisfying `testWordDef` with exact length
`i + p + 1`. -/
theorem pa_testWord_total_length : Peano ⊢ (“∀ i, ∀ p, ∃ w,
    !testWordDef.val w i p ∧ :Seq w ∧ !lhDef.val (i + p + 1) w” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro V _ _
  suffices h : ∀ i p : V, ∃ w : V, w = testWord i p ∧ Seq w ∧ lh w = i + p + 1 by
    simpa [models_iff, testWordDef, testWord, eq_comm,
      Semiformula.eval_substs, Rew.q_subst, Function.comp_def] using h
  intro i p
  exact ⟨testWord i p, rfl, testWord_sequence i p, testWord_length i p⟩

/-- PA proves that `testWordDef` is single-valued (functional) in its output
argument. -/
theorem pa_testWord_functional : Peano ⊢ (“∀ i, ∀ p, ∀ u, ∀ v,
    !testWordDef.val u i p → !testWordDef.val v i p → u = v” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro V _ _
  simp [models_iff, testWordDef, Semiformula.eval_substs, Rew.q_subst, Function.comp_def]

/-- PA proves that every value satisfying `testWordDef w i p` is an HFS sequence
of length `i + p + 1` (stated in implication form for downstream execution
invariants). -/
theorem pa_testWord_length : Peano ⊢ (“∀ i, ∀ p, ∀ w,
    !testWordDef.val w i p → (:Seq w ∧ !lhDef.val (i + p + 1) w)” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro V _ _
  suffices h : ∀ i p w : V, w = testWord i p → Seq w ∧ lh w = i + p + 1 by
    simpa [models_iff, testWordDef, testWord, eq_comm,
      Semiformula.eval_substs, Rew.q_subst, Function.comp_def] using h
  rintro i p w rfl
  exact ⟨testWord_sequence i p, testWord_length i p⟩

/-- PA proves injectivity of `testWord` along every fixed `p` channel (not only
for standard numeral instances), since equal sequence codes have equal lengths. -/
theorem pa_testWord_injective : Peano ⊢ (“∀ p, ∀ i, ∀ j, ∀ w,
    !testWordDef.val w i p → !testWordDef.val w j p → i = j” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro V _ _
  suffices h : ∀ p i j w : V, w = testWord i p → w = testWord j p → i = j by
    simpa [models_iff, testWordDef, testWord,
      Semiformula.eval_substs, Rew.q_subst, Function.comp_def] using h
  intro p i j w hi hj
  exact testWord_injective p (hi.symm.trans hj)

/-- Appends the bits of a standard finite `List Bool` (encoding `false ↦ 0`,
`true ↦ 1`) onto an existing HFS sequence `s`. This HFS sequence layout is
distinct from Mathlib's `Encodable.encode` on lists. -/
noncomputable def encodeFrom (s : V) (xs : List Bool) : V :=
  xs.foldl (fun t b => t ⁀' (if b then 1 else 0)) s

/-- Encodes a standard finite `List Bool` as an HFS sequence starting from the
empty sequence `0`. -/
noncomputable def encodeWord (xs : List Bool) : V := encodeFrom 0 xs

/-- Appending the empty bit list leaves `s` unchanged. -/
@[simp] theorem encodeFrom_nil (s : V) : encodeFrom s [] = s := rfl

/-- `encodeFrom` distributes over list concatenation `xs ++ ys`. -/
theorem encodeFrom_append (s : V) (xs ys : List Bool) :
    encodeFrom s (xs ++ ys) = encodeFrom (encodeFrom s xs) ys := by
  simp [encodeFrom, List.foldl_append]

/-- Appending a standard bit list to a valid HFS sequence yields a valid HFS
sequence. -/
theorem encodeFrom_sequence (s : V) (xs : List Bool) (hs : Seq s) : Seq (encodeFrom s xs) := by
  induction xs generalizing s with
  | nil => exact hs
  | cons b xs ih => exact ih (s ⁀' (if b then 1 else 0)) (hs.seqCons _)

/-- Appending `xs` to a valid HFS sequence `s` increases its length by
`(xs.length : V)`. -/
theorem encodeFrom_length (s : V) (xs : List Bool) (hs : Seq s) :
    lh (encodeFrom s xs) = lh s + (xs.length : V) := by
  induction xs generalizing s with
  | nil => simp
  | cons b xs ih =>
      change lh (encodeFrom (s ⁀' (if b then 1 else 0)) xs) = _
      rw [ih _ (hs.seqCons _)]
      simp [hs, add_assoc, add_comm]

/-- Every encoded standard word `encodeWord xs` is a valid HFS sequence. -/
theorem encodeWord_sequence (xs : List Bool) : Seq (encodeWord (V := V) xs) :=
  encodeFrom_sequence 0 xs sequence_zero

/-- The HFS length of `encodeWord xs` equals `(xs.length : V)`. -/
theorem encodeWord_length (xs : List Bool) : lh (encodeWord (V := V) xs) = (xs.length : V) := by
  have hz : lh (0 : V) = 0 := by simpa [emptyset_def] using (lh_empty (V := V))
  simpa [encodeWord, hz] using encodeFrom_length (0 : V) xs sequence_zero

/-- Encoding a replicated bit list `List.replicate n b` coincides with
`repeatAppend (if b then 1 else 0) s n`. -/
theorem encodeFrom_replicate (s : V) (b : Bool) (n : Nat) :
    encodeFrom s (List.replicate n b) = repeatAppend (if b then 1 else 0) s (n : V) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.replicate_succ', encodeFrom_append, ih]
      simp [encodeFrom]

/-- Standard Boolean diagonal test words `ClockedDiagonal.testWord i p` encode
to the exact internal HFS sequence `testWord (i : V) (p : V)` in every `IΣ₁`
model `V`. -/
theorem encode_external_testWord (i p : Nat) :
    encodeWord (V := V) (PNP.ClockedDiagonal.testWord i p) = testWord (i : V) (p : V) := by
  simp [encodeWord, PNP.ClockedDiagonal.testWord, PNP.FiniteDiagonal.encode,
    encodeFrom_append, encodeFrom_replicate, testWord]

/-- `Σ₁`-absoluteness of `testWord`: casting the standard `Nat` code `testWord i p`
into any `IΣ₁` model `V` equals `testWord (i : V) (p : V)`. -/
theorem testWord_natCast (i p : Nat) :
    ((testWord i p : Nat) : V) = testWord (i : V) (p : V) := by
  simpa using DefinedFunction.shigmaOne_absolute_func V
    (testWord_defined (V := Nat)) (testWord_defined (V := V)) ![i,p]

/-- Numerical tag convention for bounded evaluator outcomes (`Option Bool`):
`0` for timeout/failure (`none`), `1` for `some false`, and `2` for `some true`.
This is a tag convention only, not the graph of the evaluator itself. -/
def outputTag : Option Bool → Nat
  | none => 0
  | some false => 1
  | some true => 2

/-- `outputTag` matches `Encodable.encode` on `Option Bool`. -/
theorem outputTag_eq_encode (b : Option Bool) : outputTag b = Encodable.encode b := by
  cases b with
  | none => rfl
  | some b => cases b <;> rfl

/-- PA proves that the three output tags `0, 1, 2` exhaust the initial segment
`u < 3` in every model of PA. -/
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
