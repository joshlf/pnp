import PNP.FiniteDiagonal
import Mathlib.Computability.DFA
import Mathlib.Data.List.Infix
import Mathlib.Data.Fintype.Option

/-!
# A concrete finite-list-to-DFA compiler

Each word has a finite suffix-state DFA with a rejecting sink. A list of words
is compiled by the product construction for union. The transition function and
finite state enumeration are executable from the word list.

Instantiating the compiler with `FiniteDiagonal.support` proves existence of
an actual finite automaton for that language. The support itself is classical;
this is not a computable procedure extracting the support from arbitrary runs,
and it does not constitute a PA-internal compiler theorem.
-/

namespace PNP.FiniteAutomata

variable {α : Type} [DecidableEq α]

/-- Advances a remaining-suffix state by one input symbol `a`, dropping to `none` on mismatch or overshoot. -/
def rawStep : Option (List α) → α → Option (List α)
  | none, _ => none
  | some [], _ => none
  | some (b :: bs), a => if a = b then some bs else none

/-- Iterates `rawStep` across an input list `input` from an initial optional suffix state. -/
def consume : Option (List α) → List α → Option (List α)
  | s, [] => s
  | s, a :: as => consume (rawStep s a) as

/-- Once in the rejecting sink `none`, consuming any further input remains in `none`. -/
@[simp] theorem consume_none (input : List α) : consume none input = none := by
  induction input with
  | nil => rfl
  | cons a as ih => exact ih

/-- Starting from `some word`, `consume` reaches the accepting state `some []` iff `input = word`. -/
theorem consume_accepts (word input : List α) :
    consume (some word) input = some [] ↔ input = word := by
  induction input generalizing word with
  | nil => simp [consume, eq_comm]
  | cons a as ih =>
      cases word with
      | nil => simp [consume, rawStep]
      | cons b bs =>
          by_cases h : a = b
          · simp [consume, rawStep, h, ih]
          · simp [consume, rawStep, h]

/-- Finite state space of the single-word DFA: either a suffix of `word` or the rejecting sink `none`. -/
abbrev WordState (word : List α) := Option {suffix : List α // suffix.IsSuffix word}

instance suffixFintype (word : List α) : Fintype {suffix : List α // suffix.IsSuffix word} :=
  Fintype.ofFinset word.tails.toFinset (by
    intro xs
    change xs ∈ word.tails.toFinset ↔ xs.IsSuffix word
    simp [List.mem_tails])

/-- Forgets the suffix proof in a `WordState`, mapping it back to `Option (List α)`. -/
def erase {word : List α} (s : WordState word) : Option (List α) := s.map Subtype.val

/-- Transition function of the single-word suffix DFA `wordDFA word`. -/
def wordStep (word : List α) : WordState word → α → WordState word
  | none, _ => none
  | some ⟨[], _⟩, _ => none
  | some ⟨b :: bs, h⟩, a =>
      if a = b then some ⟨bs, (List.tail_suffix (b :: bs)).trans h⟩ else none

/-- Explicit finite-state DFA recognizing the singleton language `{word}`. -/
def wordDFA (word : List α) : DFA α (WordState word) where
  step := wordStep word
  start := some ⟨word, List.suffix_refl word⟩
  accept := {s | erase s = some []}

/-- Erasing the suffix proof intertwines `wordStep word` with `rawStep`. -/
theorem erase_step (word : List α) (s : WordState word) (a : α) :
    erase (wordStep word s a) = rawStep (erase s) a := by
  cases s with
  | none => rfl
  | some s =>
      obtain ⟨xs, hx⟩ := s
      cases xs with
      | nil => rfl
      | cons b bs =>
          by_cases h : a = b <;> simp [wordStep, rawStep, erase, h]

/-- Erasing the suffix proof intertwines multi-step evaluation of `wordDFA word` with `consume`. -/
theorem erase_evalFrom (word : List α) (s : WordState word) (input : List α) :
    erase ((wordDFA word).evalFrom s input) = consume (erase s) input := by
  induction input generalizing s with
  | nil => rfl
  | cons a as ih =>
      rw [DFA.evalFrom_cons, ih]
      simp only [wordDFA, erase_step, consume]

/-- `wordDFA word` accepts an input list iff it equals `word`. -/
theorem wordDFA_accepts (word input : List α) :
    input ∈ (wordDFA word).accepts ↔ input = word := by
  change erase ((wordDFA word).evalFrom (wordDFA word).start input) = some [] ↔ _
  rw [erase_evalFrom]
  exact consume_accepts word input

/-- The rejecting DFA for an empty word list, and product states otherwise. -/
def ListState : List (List α) → Type
  | [] => Unit
  | word :: words => WordState word × ListState words

instance listStateFintype (words : List (List α)) : Fintype (ListState words) := by
  induction words with
  | nil => exact inferInstanceAs (Fintype Unit)
  | cons word words ih =>
      letI := ih
      exact inferInstanceAs (Fintype (WordState word × ListState words))

/-- Compiles a finite list of words into a product-union DFA recognizing their union. -/
def compile : (words : List (List α)) → DFA α (ListState words)
  | [] => ⟨fun _ _ => (), (), ∅⟩
  | word :: words => (wordDFA word).union (compile words)

/-- The compiled DFA `compile words` accepts `input` iff `input ∈ words`. -/
theorem compile_accepts (words : List (List α)) (input : List α) :
    input ∈ (compile words).accepts ↔ input ∈ words := by
  induction words with
  | nil =>
      constructor
      · exact fun h => False.elim h
      · intro h
        cases h
  | cons word words ih =>
      change input ∈ ((wordDFA word).union (compile words)).accepts ↔ _
      rw [DFA.accepts_union]
      simpa only [Language.mem_add, wordDFA_accepts, List.mem_cons] using
        or_congr (wordDFA_accepts word input) ih

/-- Executable Boolean decision procedure checking whether a product state of `compile words` is accepting. -/
def acceptState : (words : List (List α)) → ListState words → Bool
  | [], _ => false
  | _word :: words, (s, ss) => decide (erase s = some []) || acceptState words ss

/-- `acceptState words s = true` iff `s` belongs to the accepting state set of `compile words`. -/
theorem acceptState_iff (words : List (List α)) (s : ListState words) :
    acceptState words s = true ↔ s ∈ (compile words).accept := by
  induction words with
  | nil =>
      change (false = true) ↔ False
      simp
  | cons word words ih =>
      obtain ⟨s, ss⟩ := s
      change (decide (erase s = some []) || acceptState words ss) = true ↔
        erase s = some [] ∨ ss ∈ (compile words).accept
      simp only [Bool.or_eq_true, decide_eq_true_eq, ih]

/-- Executably run the compiled automaton and inspect its final state. -/
def decideWord (words : List (List α)) (input : List α) : Bool :=
  acceptState words ((compile words).eval input)

/-- Running the executable compiled DFA decider `decideWord words` accepts `input` iff `input ∈ words`. -/
theorem decideWord_iff (words : List (List α)) (input : List α) :
    decideWord words input = true ↔ input ∈ words := by
  exact (acceptState_iff words ((compile words).eval input)).trans
    (compile_accepts words input)

/-- Every explicit finite word list has a concrete compiler-produced DFA. -/
theorem list_language_regular (words : List (List α)) :
    Language.IsRegular ({input | input ∈ words} : Language α) := by
  refine ⟨ListState words, inferInstance, compile words, ?_⟩
  ext input
  exact compile_accepts words input

open PNP.FiniteDiagonal

/-- Classical DFA recognizing `FiniteDiagonal.language run p`, built by compiling its finite support list. -/
noncomputable def diagonalDFA (run : Runs) (p : Nat) :
    DFA Bool (ListState ((support run p).map encode)) :=
  compile ((support run p).map encode)

/-- `diagonalDFA run p` accepts a bitstring `input` iff `FiniteDiagonal.language run p input = true`. -/
theorem diagonalDFA_accepts (run : Runs) (p : Nat) (input : List Bool) :
    input ∈ (diagonalDFA run p).accepts ↔ language run p input = true := by
  exact (compile_accepts ((support run p).map encode) input).trans
    (language_support run p input).symm

/-- The finite diagonal language has an actual finite automaton, with no
regularity or machine-compiler premise assumed. -/
theorem diagonal_language_regular (run : Runs) (p : Nat) :
    Language.IsRegular ({input | language run p input = true} : Language Bool) := by
  refine ⟨ListState ((support run p).map encode), inferInstance, diagonalDFA run p, ?_⟩
  ext input
  exact diagonalDFA_accepts run p input

example : [true, false] ∈ (compile [[true], [true, false]]).accepts := by
  rw [compile_accepts]
  decide

example : [false] ∉ (compile [[true], [true, false]]).accepts := by
  rw [compile_accepts]
  decide

example : decideWord [[true], [true, false]] [true, false] = true := by decide
example : decideWord [[true], [true, false]] [false] = false := by decide
example : Fintype.card (ListState [[true], [true, false]]) = 12 := by decide

end PNP.FiniteAutomata
