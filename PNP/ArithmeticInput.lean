import PNP.WordNormalization
import PNP.ArithmeticMachine

/-! An actual arithmetic primitive recursion converts normalized HFS binary
words to the existing cons-coded tape-symbol vector. This is representation
conversion, not a target-machine transition or a claimed runtime bound. -/
namespace PNP.ArithmeticInput
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.WordNormalization

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Scan backward through s and prepend symbol znth+1 at every iteration.
Parameters are (HFS sequence, total length). -/
def scanBlueprint : PR.Blueprint 2 where
  zero := .mkSigma “z s l. z=0”
  succ := .mkSigma “u z i s l. ∃ j, !subDef j l (i+1) ∧
    ∃ b, !znthDef b s j ∧ !adjoinDef u (b+1) z”

noncomputable def scanConstruction : PR.Construction V scanBlueprint where
  zero := fun _ => 0
  succ := fun v i z => (znth (v 0) (v 1 - (i+1)) + 1) ∷ z
  zero_defined := .mk fun _ => by simp [scanBlueprint]
  succ_defined := .mk fun _ => by simp [scanBlueprint]

noncomputable def scan (s l j : V) : V := scanConstruction.result ![s,l] j
@[simp] theorem scan_zero (s l : V) : scan s l 0 = 0 := by
  simp [scan, scanConstruction]
@[simp] theorem scan_succ (s l j : V) :
    scan s l (j+1) = (znth s (l-(j+1))+1) ∷ scan s l j := by
  simp [scan, scanConstruction]

def scanDef : 𝚺ᴬ₁.Semisentence 4 := scanBlueprint.resultDef
instance scan_defined : 𝚺ᴬ₁-Function₃[V] (fun j s l => scan s l j) via scanDef :=
  .mk fun v => by simp [scanDef, scanConstruction.result_defined_iff]; rfl
instance scan_definable : 𝚺ᴬ₁-Function₃[V] (fun j s l => scan s l j) :=
  scan_defined.to_definable

def scanOrderedDef : 𝚺ᴬ₁.Semisentence 4 := scanDef.rew (Rew.subst ![#0,#3,#1,#2])
instance scan_ordered_defined : 𝚺ᴬ₁-Function₃[V] scan via scanOrderedDef :=
  .mk fun _ => by simp [scanOrderedDef]
instance scan_ordered_definable : 𝚺ᴬ₁-Function₃[V] scan := scan_ordered_defined.to_definable

theorem scan_length (s l j : V) : len (scan s l j) = j := by
  induction j using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ j ih => simp [ih]

/-- The scan's full in-range symbol invariant is proved internally, including
nonstandard scan lengths. -/
theorem scan_nth (s l j : V) : j ≤ l → ∀ i < j,
    (scan s l j).[i] = znth s (l-j+i)+1 := by
  induction j using ISigma1.pi1_succ_induction
  · definability
  case zero => simp
  case succ j ih =>
    intro hj i hi
    rw [scan_succ]
    rcases zero_or_succ i with rfl | ⟨i, rfl⟩
    · simp
    · have hj' : j ≤ l := le_trans (by simp) hj
      simpa [sub_succ_add_succ (Arithmetic.succ_le_iff_lt.mp hj) i] using
        ih hj' i (by simpa using hi)

/-- The actual tape vector: list symbols 1/2 encode input bits 0/1. -/
noncomputable def input (x : V) : V := scan (norm x) (length x) (length x)

def inputDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “v x. ∃ y, !normDef y x ∧ ∃ l, !WordNormalization.lengthDef l x ∧ !scanDef v l y l”

@[simp] theorem inputDef_eval (v x : V) : inputDef.val.Evalb ![v,x] ↔ v = input x := by
  simp [inputDef, input]

instance input_defined : 𝚺ᴬ₁-Function₁[V] input via inputDef := .mk fun v => by
  rw [Matrix.fun_eq_vec_two v]
  exact inputDef_eval _ _
instance input_definable : 𝚺ᴬ₁-Function₁[V] input := input_defined.to_definable

@[simp] theorem input_length (x : V) : len (input x) = length x :=
  scan_length _ _ _

theorem input_nth (x i : V) (hi : i < length x) :
    (input x).[i] = znth (norm x) i + 1 := by
  simpa [input] using scan_nth (norm x) (length x) (length x) (by rfl) i hi

@[simp] theorem input_zero : input (0 : V) = 0 := by
  simp only [input, WordNormalization.length_zero, scan_zero]
theorem input_of_not_word {x : V} (h : ¬Word x) : input x = 0 := by
  simp [input, h]

theorem input_symbol (x i : V) (hi : i < length x) :
    (input x).[i] = 1 ∨ (input x).[i] = 2 := by
  rw [input_nth x i hi]
  have hb := (word_norm x).2 i hi
  rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hb) with hb | hb
  · simp [hb]
  · simp [hb, one_add_one_eq_two]

/-- PA proves the represented conversion total and single-valued for all
inputs, with the exact normalized length and in-range symbol correspondence. -/
theorem pa_input_contract : Peano ⊢ (“∀ x, ∃ v, !inputDef.val v x ∧
    (∀ u, !inputDef.val u x → u=v) ∧
    (∀ l, !WordNormalization.lengthDef.val l x → !lenDef.val l v ∧
      ∀ i < l, ∃ b, !nthDef.val b v i ∧ (b=1 ∨ b=2))” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  suffices h : ∀ x : M, ∀ i < length x,
      (input x).[i] = 1 ∨ (input x).[i] = 2 by
    simpa [models_iff, Semiformula.eval_substs, Rew.q_subst,
      Function.comp_def, Matrix.fun_eq_vec_two, Matrix.fun_eq_vec_three, eq_comm] using h
  exact input_symbol

/-- The HFS sequence encoding preserves each bit of an external word. -/
theorem znth_encodeWord (xs : List Bool) (i : Nat) (hi : i < xs.length) :
    znth (encodeWord xs : Nat) i = if xs[i] then 1 else 0 := by
  induction xs using List.reverseRecOn generalizing i with
  | nil => simp at hi
  | append_singleton xs b ih =>
      have he : (encodeWord (xs ++ [b]) : Nat) = encodeWord xs ⁀' (if b then 1 else 0) := by
        rw [encodeWord, encodeFrom_append]
        rfl
      rw [he]
      by_cases hil : i < xs.length
      · rw [znth_append_old (encodeWord_sequence xs) (by simpa only [encodeWord_length, natCast_nat] using hil),
          ih i hil]
        simp [List.getElem_append_left, hil]
      · have hi' : i = xs.length := by simp only [List.length_append, List.length_singleton] at hi; omega
        subst i
        have hz := znth_append_last (encodeWord_sequence (V := Nat) xs) (if b then 1 else 0)
        rw [encodeWord_length, natCast_nat] at hz
        rw [hz]
        simp

/-- Exact agreement with the existing Encodable list of tape symbols; there is
no recoding of the machine or program enumeration. -/
theorem input_encodeWord (xs : List Bool) :
    input (encodeWord xs : Nat) = Encodable.encode (xs.map some) := by
  apply nth_ext
  · simp [PNP.ArithmeticMachine.len_encode_list]
  · intro i hi
    have hix : i < xs.length := by simpa using hi
    rw [input_nth _ i (by simpa using hix), norm_encodeWord, znth_encodeWord xs i hix,
      PNP.ArithmeticMachine.nth_encode_list (xs.map some) i (by simpa using hix)]
    simp only [List.getElem_map]
    cases xs[i] <;> rfl

/-- The exact bit-to-symbol conversion is also stated as an actual PA proof. -/
theorem pa_input_entries : Peano ⊢ (“∀ x y v l,
    !normDef.val y x → !inputDef.val v x → !lhDef.val l y →
    ∀ i < l, ∃ b z, !znthDef.val b y i ∧ !nthDef.val z v i ∧ z=b+1” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  suffices h : ∀ x y v l : M, y = norm x → v = input x → l = lh y →
      ∀ i < l, v.[i] = znth y i + 1 by
    simpa [models_iff, Semiformula.eval_substs, Rew.q_subst,
      Function.comp_def, Matrix.fun_eq_vec_two, Matrix.fun_eq_vec_three] using h
  rintro x y v l rfl rfl rfl i hi
  exact input_nth x i hi

end PNP.ArithmeticInput
