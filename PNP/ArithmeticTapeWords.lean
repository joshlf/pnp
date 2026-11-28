import PNP.ArithmeticInput

/-!
# Cons-Coded Binary Tape Words and Test-Word Conversion (`PNP.ArithmeticTapeWords`)

This module develops model-level primitives for manipulating cons-coded binary
tape vectors in any `IΣ₁` model `V` and links them back to HFS input words:

- `repeatCons a n s` prepends `n` copies of tape symbol `a` onto cons-vector `s`
  by `IΣ₁` primitive recursion, with exact length (`repeatCons_length`) and
  indexing (`repeatCons_nth_lt`, `repeatCons_nth_add`) laws.
- `BinarySymbols s n` characterizes cons-coded vectors of length `n` whose
  entries are all non-blank Boolean tape symbols (`1` or `2`), satisfied by
  every converted input `input x` (`input_binarySymbols`).
- `input_testWord` and `input_testWord_iff` prove that `input x` equals
  `repeatCons 2 r (repeatCons 1 (p + 1) 0)` (representing `1^r 0^(p+1)` in tape
  symbols `2` and `1`) if and only if `x = testWord r p`, using injectivity of
  `input` on valid HFS binary words (`input_injective_on_words`).
-/
namespace PNP.ArithmeticTapeWords
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open PNP.ArithmeticCoding PNP.WordNormalization PNP.ArithmeticInput

variable {V : Type*} [ORingStructure V] [V↓[ℒₒᵣ] ⊧* 𝗜𝚺₁]

/-- Primitive-recursive blueprint for prepending a fixed symbol `a` onto a
cons-coded vector `s` repeatedly. -/
def repeatConsBlueprint : PR.Blueprint 2 where
  zero := .mkSigma “z a s. z=s”
  succ := .mkSigma “u z i a s. !adjoinDef u a z”

/-- Model-level primitive-recursive realization of `repeatConsBlueprint` in `V`. -/
noncomputable def repeatConsConstruction : PR.Construction V repeatConsBlueprint where
  zero := fun v => v 1
  succ := fun v _ z => v 0 ∷ z
  zero_defined := .mk fun _ => by simp [repeatConsBlueprint]
  succ_defined := .mk fun _ => by simp [repeatConsBlueprint]

/-- Prepends `n` copies of symbol `a` to the front of cons-coded vector `s`. -/
noncomputable def repeatCons (a n s : V) : V := repeatConsConstruction.result ![a,s] n

/-- Prepending `0` copies leaves `s` unchanged. -/
@[simp] theorem repeatCons_zero (a s : V) : repeatCons a 0 s = s := by
  simp [repeatCons, repeatConsConstruction]

/-- Prepending `n + 1` copies adjoins one more `a` in front of
`repeatCons a n s`. -/
@[simp] theorem repeatCons_succ (a n s : V) : repeatCons a (n+1) s = a ∷ repeatCons a n s := by
  simp [repeatCons, repeatConsConstruction]

/-- `𝚺ᴬ₁` graph formula for `(n, a, s) ↦ repeatCons a n s`. -/
def repeatConsRecDef : 𝚺ᴬ₁.Semisentence 4 := repeatConsBlueprint.resultDef
instance repeatCons_rec_defined : 𝚺ᴬ₁-Function₃[V] (fun n a s => repeatCons a n s) via repeatConsRecDef :=
  .mk fun _ => by simp [repeatConsRecDef, repeatConsConstruction.result_defined_iff]; rfl
instance repeatCons_rec_definable : 𝚺ᴬ₁-Function₃[V] (fun n a s => repeatCons a n s) :=
  repeatCons_rec_defined.to_definable

/-- `𝚺ᴬ₁` graph formula for `repeatCons` in argument order `(a, n, s)`. -/
def repeatConsDef : 𝚺ᴬ₁.Semisentence 4 := repeatConsRecDef.rew (Rew.subst ![#0,#2,#1,#3])
instance repeatCons_defined : 𝚺ᴬ₁-Function₃[V] repeatCons via repeatConsDef :=
  .mk fun _ => by simp [repeatConsDef]
instance repeatCons_definable : 𝚺ᴬ₁-Function₃[V] repeatCons := repeatCons_defined.to_definable

/-- `repeatCons a n s` has cons-vector length `n + len s`. -/
theorem repeatCons_length (a n s : V) : len (repeatCons a n s) = n + len s := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ n ih => simp [ih, add_assoc, add_comm, add_left_comm]

/-- Every index `i < n` in `repeatCons a n s` holds the prepended symbol `a`. -/
theorem repeatCons_nth_lt (a n s : V) : ∀ i < n, (repeatCons a n s).[i] = a := by
  induction n using ISigma1.pi1_succ_induction
  · definability
  case zero => simp
  case succ n ih =>
    intro i hi
    rcases zero_or_succ i with rfl | ⟨i,rfl⟩
    · simp
    · simpa using ih i (by simpa using hi)

/-- Indexing past the `n`-element prefix of `repeatCons a n s` reads `s.[i]`. -/
theorem repeatCons_nth_add (a n s i : V) : (repeatCons a n s).[n+i] = s.[i] := by
  induction n using ISigma1.sigma1_succ_induction
  · definability
  case zero => simp
  case succ n ih =>
    rw [repeatCons_succ, show n+1+i=(n+i)+1 by ac_rfl]
    simpa using ih

/-- `repeatCons a n s` is empty (`0`) iff `n = 0` and `s = 0`. -/
@[simp] theorem repeatCons_eq_zero (a n s : V) : repeatCons a n s = 0 ↔ n=0 ∧ s=0 := by
  rcases zero_or_succ n with rfl | ⟨n,rfl⟩ <;> simp

/-- Predicate asserting that cons-vector `s` has length `n` and consists
exclusively of non-blank Boolean tape symbols (`1` or `2`). -/
def BinarySymbols (s n : V) : Prop := len s = n ∧ ∀ i < n, s.[i]=1 ∨ s.[i]=2

/-- `𝚺ᴬ₁` formula defining `BinarySymbols s n`. -/
def binarySymbolsDef : 𝚺ᴬ₁.Semisentence 2 := .mkSigma
  “s n. !lenDef n s ∧ ∀ i < n, (!nthDef 1 s i ∨ !nthDef 2 s i)”
instance binarySymbols_defined : 𝚺ᴬ₁-Relation[V] BinarySymbols via binarySymbolsDef :=
  .mk fun _ => by simp [binarySymbolsDef, BinarySymbols, eq_comm]
instance binarySymbols_definable : 𝚺ᴬ₁-Relation[V] BinarySymbols := binarySymbols_defined.to_definable

/-- The unique length-`0` binary tape vector is `0`. -/
@[simp] theorem binarySymbols_zero (s : V) : BinarySymbols s 0 ↔ s=0 := by
  simp [BinarySymbols]

/-- One-step cons decomposition of `BinarySymbols s (n + 1)` into a leading
Boolean bit `b < 2` (encoded as tape symbol `b + 1`) and a tail satisfying
`BinarySymbols t n`. -/
theorem binarySymbols_succ (s n : V) : BinarySymbols s (n+1) ↔
    ∃ b < 2, ∃ t, s=(b+1) ∷ t ∧ BinarySymbols t n := by
  constructor
  · rintro ⟨hl,hb⟩
    rcases nil_or_adjoin s with rfl | ⟨a,t,rfl⟩
    · simp at hl
    have ha := hb 0 (by simp)
    have ht : BinarySymbols t n := ⟨by simpa using hl, fun i hi => by
      simpa using hb (i+1) (by simpa using hi)⟩
    simp only [nth_adjoin_zero] at ha
    rcases ha with rfl | rfl
    · exact ⟨0, by norm_num, t, by simp, ht⟩
    · exact ⟨1, by norm_num, t, by simp [one_add_one_eq_two], ht⟩
  · rintro ⟨b,hb,t,rfl,hl,ht⟩
    refine ⟨by simp [hl], ?_⟩
    intro i hi
    rcases zero_or_succ i with rfl | ⟨i,rfl⟩
    · rcases le_one_iff_eq_zero_or_one.mp (lt_two_iff_le_one.mp hb) with rfl | rfl <;>
        simp [one_add_one_eq_two]
    · simpa using ht i (by simpa using hi)

/-- Every converted input `input x` is a `BinarySymbols` vector of length
`length x`. -/
theorem input_binarySymbols (x : V) : BinarySymbols (input x) (length x) :=
  ⟨input_length x, input_symbol x⟩

/-- Appending `n` copies of `a` to a valid HFS sequence `s` preserves all
existing entries at indices `i < lh s`. -/
theorem repeatAppend_nth_old (a s n : V) (hs : Seq s) : ∀ i < lh s,
    znth (repeatAppend a s n) i = znth s i := by
  induction n using ISigma1.pi1_succ_induction
  · definability
  case zero => simp
  case succ n ih =>
    intro i hi
    rw [repeat_succ, znth_append_old (repeat_sequence a s n hs)]
    · exact ih i hi
    · rw [repeat_length a s n hs]
      exact lt_of_lt_of_le hi (by simp)

/-- Every newly appended entry of `repeatAppend a s n` at index
`lh s ≤ i < lh s + n` equals `a`. -/
theorem repeatAppend_nth_new (a s n : V) (hs : Seq s) :
    ∀ i, lh s ≤ i → i < lh s+n → znth (repeatAppend a s n) i = a := by
  induction n using ISigma1.pi1_succ_induction
  · definability
  case zero =>
    intro i hlo hhi
    exact False.elim ((not_lt_of_ge hlo) (by simpa using hhi))
  case succ n ih =>
    intro i hlo hhi
    rw [repeat_succ]
    have hs' := repeat_sequence a s n hs
    have he : lh (repeatAppend a s n) = lh s+n := repeat_length a s n hs
    have hi : i ≤ lh s+n := Arithmetic.lt_succ_iff_le.mp (by simpa [add_assoc] using hhi)
    rcases lt_or_eq_of_le hi with hi | rfl
    · rw [znth_append_old hs' (by simpa [he] using hi)]
      exact ih i hlo hi
    · simpa [he] using znth_append_last hs' a

/-- The empty HFS sequence `0` has length `0`. -/
@[simp] theorem hfs_length_zero : lh (0 : V) = 0 := by
  simpa [emptyset_def] using (lh_empty (V := V))

/-- The first `r` entries of `testWord r p` (`1^r 0^(p+1)`) are all `1`. -/
theorem testWord_nth_one (r p i : V) (hi : i<r) : znth (testWord r p) i = 1 := by
  rw [testWord, repeatAppend_nth_old 0 _ _ (repeat_sequence 1 0 r sequence_zero)]
  · apply repeatAppend_nth_new 1 0 r sequence_zero i
    · simp
    · simpa using hi
  · simpa [repeat_length 1 0 r sequence_zero] using hi

/-- The trailing `p + 1` entries (`r ≤ i < r + p + 1`) of `testWord r p` are
all `0`. -/
theorem testWord_nth_zero (r p i : V) (hlo : r≤i) (hhi : i<r+p+1) :
    znth (testWord r p) i = 0 := by
  apply repeatAppend_nth_new 0 _ _ (repeat_sequence 1 0 r sequence_zero) i
  · simpa [repeat_length 1 0 r sequence_zero] using hlo
  · simpa [repeat_length 1 0 r sequence_zero, add_assoc] using hhi

/-- Converting `testWord r p` (`1^r 0^(p+1)`) to a cons-coded tape vector
produces `r` copies of tape symbol `2` followed by `p + 1` copies of tape
symbol `1`. -/
theorem input_testWord (r p : V) : input (testWord r p) = repeatCons 2 r (repeatCons 1 (p+1) 0) := by
  apply nth_ext
  · simp [repeatCons_length, add_assoc]
  · intro i hi
    have hi' : i<r+p+1 := by simpa using hi
    rw [input_nth _ i (by simpa using hi'), norm_testWord]
    by_cases hir : i<r
    · rw [testWord_nth_one r p i hir, repeatCons_nth_lt 2 r _ i hir, one_add_one_eq_two]
    · have hri : r≤i := le_of_not_gt hir
      obtain ⟨j,rfl⟩ := le_iff_exists_add.mp hri
      rw [repeatCons_nth_add]
      rw [testWord_nth_zero r p (r+j) (by simp) hi', zero_add]
      rw [repeatCons_nth_lt 1 (p+1) 0 j]
      simpa [add_assoc] using hi'

/-- `input` is injective on valid HFS binary words (`Word x`, `Word y`), since
equal cons-coded tape vectors have equal lengths and equal shifted entries. -/
theorem input_injective_on_words {x y : V} (hx : Word x) (hy : Word y)
    (h : input x=input y) : x=y := by
  have hl : lh x=lh y := by simpa [hx,hy] using congrArg len h
  apply hx.1.lh_ext hy.1 hl
  intro i a b ha hb
  have hi : i < lh x := hx.1.lt_lh_of_mem ha
  have he := congrArg (fun s : V => s.[i]) h
  rw [input_nth x i (by simpa [hx] using hi), input_nth y i (by simpa [hy,←hl] using hi),
    norm_of_word hx, norm_of_word hy, hx.1.znth_eq_of_mem ha, hy.1.znth_eq_of_mem hb] at he
  exact add_right_cancel he

/-- Exact characterization of `testWord r p` in tape-vector form: `input x`
equals `2^r 1^(p+1)` if and only if `x = testWord r p`. Non-word codes are
excluded automatically because `repeatCons 2 r (repeatCons 1 (p+1) 0)` has
positive length `r + p + 1 > 0` whereas non-words convert to `0`. -/
theorem input_testWord_iff (x r p : V) :
    input x=repeatCons 2 r (repeatCons 1 (p+1) 0) ↔ x=testWord r p := by
  constructor
  · intro h
    have hx : Word x := by
      by_contra hn
      rw [input_of_not_word hn] at h
      have hh := congrArg len h
      simp only [len_nil, repeatCons_length, add_zero] at hh
      have hp : 0<r+(p+1) := by simp [←add_assoc]
      exact (ne_of_gt hp) hh.symm
    apply input_injective_on_words hx (testWord_word r p)
    exact h.trans (input_testWord r p).symm
  · rintro rfl
    exact input_testWord r p

end PNP.ArithmeticTapeWords
