import PNP.PatternLanguage

/-! Actual binary-word coding and total normalization inside arbitrary arithmetic
models. The graph formulas below represent every introduced function. -/
namespace PNP.WordNormalization
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.PatternLanguage PNP.LanguageTransport

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- A valid HFS sequence whose every in-range entry is a binary symbol. -/
def Word (s : V) : Prop := Seq s ∧ ∀ i < lh s, znth s i < 2

/-- The bounded graph of length and bounded entry graphs give a literal
arithmetic formula for binary-word validity. -/
def wordDef : 𝚺ᴬ₀.Semisentence 1 := .mkSigma
  “s. :Seq s ∧ ∃ l <⁺ 2*s, !lhDef l s ∧ ∀ i < l, ∃ b < 2, !znthDef b s i”

@[simp] theorem wordDef_eval (s : V) : wordDef.val.Evalb ![s] ↔ Word s := by
  simp [wordDef, Word]

instance word_defined : 𝚺ᴬ₀-Predicate[V] Word via wordDef := .mk fun v => by
  rw [Matrix.fun_eq_vec_one v]
  exact wordDef_eval _
instance word_definable : 𝚺ᴬ₀-Predicate[V] Word := word_defined.to_definable

@[simp] theorem word_zero : Word (0 : V) := by
  refine ⟨sequence_zero, ?_⟩
  have hz : lh (0 : V) = 0 := by simpa [emptyset_def] using (lh_empty (V := V))
  intro i hi
  rw [hz] at hi
  exact False.elim ((not_lt_of_ge (Arithmetic.zero_le i)) hi)

/-- Old sequence entries are preserved by appending one symbol. -/
theorem znth_append_old {s i : V} (hs : Seq s) (hi : i < lh s) (a : V) :
    znth (s ⁀' a) i = znth s i :=
  (hs.seqCons a).znth_eq_of_mem ((Seq.mem_seqCons_iff_of_lt hi).mpr (hs.znth hi))

@[simp] theorem znth_append_last {s : V} (hs : Seq s) (a : V) :
    znth (s ⁀' a) (lh s) = a := (hs.seqCons a).znth_eq_of_mem (by simp)

/-- Appending a bit preserves word validity in every model, including at
nonstandard sequence lengths. -/
theorem Word.append {s a : V} (hs : Word s) (ha : a < 2) : Word (s ⁀' a) := by
  refine ⟨hs.1.seqCons a, ?_⟩
  intro i hi
  rw [hs.1.lh_seqCons] at hi
  rcases (le_iff_lt_or_eq.mp (Arithmetic.lt_succ_iff_le.mp hi)) with hi | rfl
  · rw [znth_append_old hs.1 hi]
    exact hs.2 i hi
  · rw [znth_append_last hs.1]
    exact ha

/-- Binary-symbol repetition preserves the Boolean invariant. Its induction
predicate is genuinely Σ₁, using the registered repetition graph. -/
theorem repeat_word (a s n : V) (hs : Word s) (ha : a < 2) :
    Word (repeatAppend a s n) := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simpa using hs
  case succ n ih => simpa using ih.append ha

theorem testWord_word (i p : V) : Word (testWord i p) := by
  unfold testWord
  exact repeat_word 0 _ _ (repeat_word 1 0 i word_zero (by norm_num)) (by norm_num)

theorem testWord_length_positive (i p : V) : 0 < lh (testWord i p) := by
  rw [testWord_length]
  exact lt_of_le_of_lt (Arithmetic.zero_le (i+p)) (lt_add_one (i+p))

theorem testWord_ne_zero (i p : V) : testWord i p ≠ 0 := by
  intro h
  have hp := testWord_length_positive i p
  have hz : lh (0 : V) = 0 := by simpa [emptyset_def] using (lh_empty (V := V))
  rw [h, hz] at hp
  exact _root_.lt_irrefl 0 hp

/-- Total normalization sends every malformed code to the actual empty word. -/
noncomputable def norm (s : V) : V := by
  classical
  exact if Word s then s else 0

def normDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “y x. (!wordDef x ∧ y=x) ∨ (¬!wordDef x ∧ y=0)”

@[simp] theorem normDef_eval (y x : V) : normDef.val.Evalb ![y,x] ↔ y = norm x := by
  classical
  by_cases hx : Word x <;> simp [normDef, norm, hx]

instance norm_defined : 𝚺ᴬ₀-Function₁[V] norm via normDef := .mk fun v => by
  rw [Matrix.fun_eq_vec_two v]
  exact normDef_eval _ _
instance norm_definable : 𝚺ᴬ₀-Function₁[V] norm := norm_defined.to_definable

@[simp] theorem norm_of_word {s : V} (hs : Word s) : norm s = s := by
  simp [norm, hs]
@[simp] theorem norm_of_not_word {s : V} (hs : ¬Word s) : norm s = 0 := by
  simp [norm, hs]
@[simp] theorem word_norm (s : V) : Word (norm s) := by
  classical
  by_cases hs : Word s <;> simp [norm, hs]
@[simp] theorem norm_zero : norm (0 : V) = 0 := norm_of_word word_zero
@[simp] theorem norm_idempotent (s : V) : norm (norm s) = norm s := norm_of_word (word_norm s)
@[simp] theorem norm_testWord (i p : V) : norm (testWord i p) = testWord i p :=
  norm_of_word (testWord_word i p)

/-- The machine measures the length of the decoded normalized HFS word. -/
noncomputable def length (x : V) : V := lh (norm x)

theorem norm_le (x : V) : norm x ≤ x := by
  classical
  by_cases h : Word x
  · simp [norm_of_word h]
  · simp [norm_of_not_word h]

def lengthDef : 𝚺ᴬ₀.Semisentence 2 := .mkSigma
  “l x. ∃ y <⁺ x, !normDef y x ∧ !lhDef l y”

@[simp] theorem lengthDef_eval (l x : V) :
    lengthDef.val.Evalb ![l,x] ↔ l = length x := by
  simp [lengthDef, length, norm_le]

instance length_defined : 𝚺ᴬ₀-Function₁[V] length via lengthDef := .mk fun v => by
  rw [Matrix.fun_eq_vec_two v]
  exact lengthDef_eval _ _
instance length_definable : 𝚺ᴬ₀-Function₁[V] length := length_defined.to_definable

@[simp] theorem length_of_word {x : V} (h : Word x) : length x = lh x := by
  simp [length, h]
@[simp] theorem length_of_not_word {x : V} (h : ¬Word x) : length x = 0 := by
  simpa [length, h, emptyset_def] using (lh_empty (V := V))
@[simp] theorem length_zero : length (0 : V) = 0 := by
  simpa [length, emptyset_def] using (lh_empty (V := V))
@[simp] theorem length_testWord (i p : V) : length (testWord i p) = i + p + 1 := by
  simpa only [length, norm_testWord] using testWord_length i p

/-- Uniform PA totality, functionality, validity, identity on words and
idempotence for the actual normalization graph. -/
theorem pa_norm_contract : Peano ⊢ (“∀ x,
    (∃ y, !normDef.val y x) ∧
    (∀ y z, (!normDef.val y x ∧ !normDef.val z x) → y=z) ∧
    (∀ y, !normDef.val y x → !wordDef.val y) ∧
    (!wordDef.val x → !normDef.val x x) ∧
    (∀ y, !normDef.val y x → !normDef.val y y)” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  simp only [models_iff]
  simp
  intro x hx
  exact (norm_of_word hx).symm

/-- Both length and Boolean invariants hold for all values of the coded
arithmetic test-word graph, including nonstandard parameters. -/
theorem pa_testWord_word : Peano ⊢ (“∀ i p x, !testWordDef.val x i p →
    !wordDef.val x ∧ ∃ l, !lhDef.val l x ∧ 0<l” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  suffices h : ∀ i p x : M, x = testWord i p → Word x ∧ 0 < lh x by
    simpa [models_iff, wordDef_eval, testWordDef_eval] using h
  rintro i p x rfl
  exact ⟨testWord_word i p, testWord_length_positive i p⟩

@[simp] theorem family_eval (B : ArithmeticSemisentence 2) (p x : V) :
    (family B).Evalb ![p,x] ↔
      ∃ i < p, x = testWord i p ∧ B.Evalb ![p,i] := by
  simp [family, Semiformula.eval_substs, Matrix.fun_eq_vec_two]

theorem family_word (B : ArithmeticSemisentence 2) {p x : V}
    (h : (family B).Evalb ![p,x]) : Word x := by
  obtain ⟨i,_,rfl,_⟩ := (family_eval B p x).mp h
  exact testWord_word i p

@[simp] theorem family_empty (B : ArithmeticSemisentence 2) (p : V) :
    ¬ (family B).Evalb ![p,0] := by
  simp only [family_eval]
  rintro ⟨i,_,hi,_⟩
  exact testWord_ne_zero i p hi.symm

theorem family_norm (B : ArithmeticSemisentence 2) (p x : V) :
    (family B).Evalb ![p,norm x] ↔ (family B).Evalb ![p,x] := by
  classical
  by_cases hx : Word x
  · simp [norm_of_word hx]
  · rw [norm_of_not_word hx]
    exact iff_of_false (family_empty B p) (fun h => hx (family_word B h))

theorem pa_family_normalization (B : ArithmeticSemisentence 2) :
    Peano ⊢ (“∀ p x y, !normDef.val y x → (!(family B) p y ↔ !(family B) p x)” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  suffices h : ∀ p x y : M, y = norm x →
      ((family B).Evalb ![p,y] ↔ (family B).Evalb ![p,x]) by
    simpa [models_iff, Semiformula.eval_substs, Rew.q_subst,
      Function.comp_def, Matrix.fun_eq_vec_two] using h
  rintro p x y rfl
  exact family_norm B p x

/-- Encoding an external Boolean list really produces an internally valid word. -/
theorem encodeFrom_word (s : V) (xs : List Bool) (hs : Word s) : Word (encodeFrom s xs) := by
  induction xs generalizing s with
  | nil => exact hs
  | cons b xs ih =>
      apply ih
      apply hs.append
      cases b <;> norm_num

theorem encodeWord_word (xs : List Bool) : Word (encodeWord (V := V) xs) :=
  encodeFrom_word 0 xs word_zero

@[simp] theorem norm_encodeWord (xs : List Bool) :
    norm (encodeWord (V := V) xs) = encodeWord xs := norm_of_word (encodeWord_word xs)

@[simp] theorem length_encodeWord (xs : List Bool) :
    length (encodeWord (V := V) xs) = (xs.length : V) := by
  simpa only [length, norm_encodeWord] using encodeWord_length xs

/-- The total length graph measures precisely the normalized input; malformed
codes have zero length. This is an internal PA contract, not a preprocessing
runtime estimate. -/
theorem pa_length_contract : Peano ⊢ (“∀ x,
    (∃ l, !lengthDef.val l x) ∧
    (∀ l k, (!lengthDef.val l x ∧ !lengthDef.val k x) → l=k) ∧
    (!wordDef.val x → ∀ l, (!lengthDef.val l x ↔ !lhDef.val l x)) ∧
    (¬!wordDef.val x → !normDef.val 0 x ∧ !lengthDef.val 0 x)” : ArithmeticSentence) := by
  apply complete.{0} Peano _
  intro M _ _
  suffices h : ∀ x : M,
      (Word x → ∀ l, (l = length x ↔ l = lh x)) ∧
      (¬Word x → 0 = norm x ∧ 0 = length x) by
    simpa [models_iff] using h
  intro x
  constructor
  · intro hx l
    rw [length_of_word hx]
  · intro hx
    exact ⟨(norm_of_not_word hx).symm, (length_of_not_word hx).symm⟩

end PNP.WordNormalization
