import PNP.FiniteAutomata
import PNP.PrimitiveDiagonal
import PNP.FiniteTableMachine

/-!
# Explicit finite diagonalization against clocked candidates

Given a bounded evaluator `run : Nat → Word → Option Bool` (where `none`
denotes timeout or invalid output) and a parameter `p`, this module constructs
a finite support list `support run p` and its Boolean predicate `language run p`
diagonalizing against the first `p` candidates on disjoint test words
`testWord w p = 1^w 0^(p + 1)` (`w < p`).

The support list, DFA (`automaton`), and three-symbol `TM0` machine
(`tableMachine`) are constructed explicitly, not postulated, and the support
and language are proved primitive recursive whenever `run` is.

Scope note: no use of `Code.evaln` as a machine clock is made. The real-step
machine interpreter and its arithmetic representation are supplied externally,
and no PA-internal runtime theorem is claimed here.
-/

namespace PNP.ClockedDiagonal

/-- Binary words over `Bool`. -/
abbrev Word := List Bool
/-- Abstract clocked-candidate semantics: candidate `w` on input `x` returns
`some b` when it halts within its clock with Boolean output `b`, and `none` on
timeout or invalid output. -/
abbrev Runs := Nat → Word → Option Bool

/-- A clocked candidate triple `(programCode, coeff, exp)` representing a
program with polynomial clock `coeff * (|input| + 1)^exp`. -/
abbrev Candidate := Nat × Nat × Nat

/-- Evaluates the polynomial step budget `coeff * (|input| + 1)^exp` specified
by `candidate` on `input`. -/
def suppliedClock (candidate : Candidate) (input : Word) : Nat :=
  candidate.2.1 * (input.length + 1) ^ candidate.2.2

/-- Composes a step-counted evaluator `eval` with a candidate enumeration
`enumerate`, feeding each candidate its `suppliedClock`. The caller is
responsible for supplying an `eval` that counts actual transitions in the
intended finite-alphabet machine model. -/
def withClocks (eval : Nat → Word → Nat → Option Bool)
    (enumerate : Nat → Candidate) : Runs :=
  fun w input => eval (enumerate w).1 input (suppliedClock (enumerate w) input)

/-- Projects an `Option Bool` run outcome to `Bool` by defaulting `none`
(timeout or invalid output) to `false`. Used to build the diagonal language so
that timed-out candidates have their test words included in `support`. -/
def boundedAnswer (run : Runs) (w : Nat) (input : Word) : Bool :=
  (run w input).getD false

/-- The concrete diagonal test word `1^w 0^(p + 1)` assigned to candidate `w`
at family parameter `p`. -/
def testWord (w p : Nat) : Word := PNP.FiniteDiagonal.encode (w, p)

/-- Decoding `testWord w p` recovers the pair `(w, p)`. -/
@[simp] theorem decode_testWord (w p : Nat) :
    PNP.FiniteDiagonal.decode (testWord w p) = some (w, p) := by
  simp [testWord]

/-- For fixed `p`, distinct candidate indices `w` map to distinct test words. -/
theorem testWord_injective (p : Nat) : Function.Injective (fun w => testWord w p) := by
  intro a b h
  have he := congrArg PNP.FiniteDiagonal.decode h
  simpa using he

/-- Exact length of `testWord w p`: `w` ones followed by `p + 1` zeros. -/
@[simp] theorem testWord_length (w p : Nat) : (testWord w p).length = w + (p + 1) := by
  simp [testWord, PNP.FiniteDiagonal.encode]

/-- Explicit finite support list for parameter `p`: iterates `w ∈ [0, ..., p - 1]`
and includes `testWord w p` whenever candidate `w` rejects (`some false`) or
fails its clock (`none`). -/
def support (run : Runs) (p : Nat) : List Word :=
  (List.range p).filterMap fun w =>
    if boundedAnswer run w (testWord w p) then none else some (testWord w p)

/-- Characteristic function of the finite diagonal language at parameter `p`:
accepts `input` iff it decodes as `(w, p)` with `w < p` and candidate `w` does
not accept it (`boundedAnswer run w input = false`). -/
def language (run : Runs) (p : Nat) (input : Word) : Bool :=
  match PNP.FiniteDiagonal.decode input with
  | none => false
  | some q => decide (q.2 = p) && decide (q.1 < p) && !boundedAnswer run q.1 input

/-- Membership characterization of `support run p`: `input` is in the support
iff it equals `testWord w p` for some `w < p` with `boundedAnswer = false`. -/
theorem support_spec (run : Runs) (p : Nat) (input : Word) :
    input ∈ support run p ↔ ∃ w < p,
      boundedAnswer run w (testWord w p) = false ∧ testWord w p = input := by
  simp only [support, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨w, hw, hi⟩
    cases hb : boundedAnswer run w (testWord w p) with
    | true => simp [hb] at hi
    | false => exact ⟨w, hw, hb, by simpa [hb] using hi⟩
  · rintro ⟨w, hw, hb, rfl⟩
    exact ⟨w, hw, by simp [hb]⟩

/-- The Boolean predicate `language run p` accepts exactly the words enumerated
in `support run p`. -/
theorem language_support (run : Runs) (p : Nat) (input : Word) :
    language run p input = true ↔ input ∈ support run p := by
  rw [support_spec]
  unfold language
  cases hd : PNP.FiniteDiagonal.decode input with
  | none =>
      constructor
      · simp
      · rintro ⟨w, _, _, he⟩
        simp [← he] at hd
  | some q =>
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true']
      constructor
      · rintro ⟨⟨he, hw⟩, hb⟩
        have hi := PNP.FiniteDiagonal.encode_decode input q.1 q.2 hd
        subst he
        exact ⟨q.1, hw, by simpa [testWord, hi] using hb, hi⟩
      · rintro ⟨w, hw, hb, he⟩
        have hq : q = (w, p) := by
          have hh := hd
          rw [← he, decode_testWord] at hh
          exact (Option.some.inj hh).symm
        subst q
        exact ⟨⟨rfl, hw⟩, by simpa [← he] using hb⟩

/-- On each test word `testWord w p` with `w < p`, `language run p` flips
`boundedAnswer run w (testWord w p)`. -/
@[simp] theorem language_testWord (run : Runs) (p w : Nat) (hw : w < p) :
    language run p (testWord w p) = !boundedAnswer run w (testWord w p) := by
  simp [language, hw]

/-- `support run p` contains at most `p` words (at most one per `w < p`). -/
theorem support_length_le (run : Runs) (p : Nat) : (support run p).length ≤ p :=
  (List.length_filterMap_le _ _).trans (by simp)

/-- Prefix emptiness: because every `testWord w p` has length `w + p + 1 > p`,
`language run p` rejects every word of length `≤ p`. -/
theorem language_prefix_empty (run : Runs) (p : Nat) (input : Word)
    (hshort : input.length ≤ p) : language run p input = false := by
  cases hl : language run p input with
  | false => rfl
  | true =>
      obtain ⟨w, _, _, he⟩ := (support_spec run p input).mp ((language_support run p input).mp hl)
      have hh := testWord_length w p
      rw [he] at hh
      omega

/-- Pointwise diagonal disagreement on `testWord w p` for every `w < p`. -/
theorem immediate_disagreement (run : Runs) (p w : Nat) (hw : w < p) :
    language run p (testWord w p) ≠ boundedAnswer run w (testWord w p) := by
  rw [language_testWord run p w hw]
  cases boundedAnswer run w (testWord w p) <;> decide

/-- Semantic correctness predicate for candidate `w`: it must halt within its
clock with `some (target input)` on every input. A timeout (`none`) fails
certification regardless of how `boundedAnswer` defaults `none`. -/
def CorrectWithinClock (run : Runs) (target : Word → Bool) (w : Nat) : Prop :=
  ∀ input, run w input = some (target input)

/-- Diagonalization theorem: no candidate `w < p` is `CorrectWithinClock` for
`language run p`. -/
theorem defeats_candidate (run : Runs) (p w : Nat) (hw : w < p) :
    ¬ CorrectWithinClock run (language run p) w := by
  intro hc
  have h := hc (testWord w p)
  have hb : boundedAnswer run w (testWord w p) = language run p (testWord w p) := by
    simp [boundedAnswer, h]
  exact immediate_disagreement run p w hw hb.symm

/-- Whenever candidate `w < p` times out (`none`) on `testWord w p`, that test
word is placed into `support run p`. -/
theorem timeout_word_in_support (run : Runs) (p w : Nat) (hw : w < p)
    (ht : run w (testWord w p) = none) : testWord w p ∈ support run p := by
  apply (support_spec run p _).mpr
  exact ⟨w, hw, by simp [boundedAnswer, ht], rfl⟩

/-- Concrete DFA compiled from the finite word list `support run p`. -/
def automaton (run : Runs) (p : Nat) :
    DFA Bool (PNP.FiniteAutomata.ListState (support run p)) :=
  PNP.FiniteAutomata.compile (support run p)

/-- The compiled DFA `automaton run p` accepts `input` iff `language run p input = true`. -/
theorem automaton_accepts (run : Runs) (p : Nat) (input : Word) :
    input ∈ (automaton run p).accepts ↔ language run p input = true :=
  (PNP.FiniteAutomata.compile_accepts (support run p) input).trans
    (language_support run p input).symm

/-- Every `language run p` is regular, witnessed directly by `automaton run p`. -/
theorem language_regular (run : Runs) (p : Nat) :
    Language.IsRegular ({input | language run p input = true} : Language Bool) := by
  refine ⟨PNP.FiniteAutomata.ListState (support run p), inferInstance, automaton run p, ?_⟩
  ext input
  exact automaton_accepts run p input

/-- Executing `PNP.FiniteAutomata.decideWord (support run p)` reproduces
`language run p` on every input word. -/
theorem finite_table_solver (run : Runs) (p : Nat) (input : Word) :
    PNP.FiniteAutomata.decideWord (support run p) input = language run p input := by
  apply Bool.eq_iff_iff.mpr
  exact (PNP.FiniteAutomata.decideWord_iff (support run p) input).trans
    (language_support run p input).symm

/-- Concrete finite-control, three-symbol Mathlib `TM0` machine compiled from
`support run p` via `PNP.FiniteTableMachine.tableMachine`. -/
def tableMachine (run : Runs) (p : Nat) :=
  PNP.FiniteTableMachine.tableMachine (support run p)

/-- Exact `TM0` operational theorem: `tableMachine run p` halts in exactly
`|input| + 1` transitions in halting state `.inr (language run p input)`. This
is an external transition theorem, not an arithmetic PA proof or numeric code. -/
theorem tableMachine_correct_and_time (run : Runs) (p : Nat) (input : Word) :
    PNP.ClockedSearch.HaltsIn (Turing.TM0.step (tableMachine run p))
      (PNP.FiniteTableMachine.reading (automaton run p).start [] input) (input.length + 1) ∧
    (PNP.ClockedSearch.run (Turing.TM0.step (tableMachine run p)) (input.length + 1)
      (PNP.FiniteTableMachine.reading (automaton run p).start [] input)).1.q =
      .inr (language run p input) := by
  have h := PNP.FiniteTableMachine.table_correct_and_time (support run p) input
  have hm : decide (input ∈ support run p) = language run p input := by
    apply Bool.eq_iff_iff.mpr
    simpa using (language_support run p input).symm
  simpa only [tableMachine, automaton, hm] using h

/-- Natural-number exponentiation `(a, n) ↦ a ^ n` is primitive recursive. -/
theorem pow_primrec : Primrec₂ (fun a n : Nat => a ^ n) := by
  have hr := Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂
  exact hr.of_eq (by
    intro a n
    induction n with
    | zero => rfl
    | succ n ih => simpa only [Nat.rec_add_one, Nat.pow_succ] using congrArg (· * a) ih)

/-- The polynomial clock map `(candidate, input) ↦ suppliedClock candidate input`
is jointly primitive recursive. -/
theorem suppliedClock_primrec : Primrec₂ suppliedClock :=
  Primrec.nat_mul.comp
    (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    (pow_primrec.comp (Primrec.succ.comp (Primrec.list_length.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))

/-- Any primitive-recursive bounded evaluator `eval` composed with a
primitive-recursive candidate enumeration `enumerate` yields a jointly
primitive-recursive `Runs` map `withClocks eval enumerate`. -/
theorem withClocks_primrec (eval : Nat → Word → Nat → Option Bool)
    (enumerate : Nat → Candidate)
    (heval : Primrec (fun q : Nat × Word × Nat => eval q.1 q.2.1 q.2.2))
    (henum : Primrec enumerate) : Primrec₂ (withClocks eval enumerate) :=
  heval.comp (((Primrec.fst.comp henum).comp Primrec.fst).pair
    (Primrec.snd.pair (suppliedClock_primrec.comp (henum.comp Primrec.fst) Primrec.snd)))

/-- Constructing the constant Boolean word `List.replicate n b` is primitive
recursive in `n`. -/
theorem replicate_primrec (b : Bool) : Primrec (fun n => List.replicate n b) := by
  have hr := Primrec.nat_rec' Primrec.id (Primrec.const ([] : List Bool))
    (Primrec.list_cons.comp (Primrec.const b) (Primrec.snd.comp Primrec.snd)).to₂
  exact hr.of_eq (by
    intro n
    change Nat.rec [] (fun _ xs => b :: xs) n = List.replicate n b
    induction n with
    | zero => rfl
    | succ n ih => simpa only [Nat.rec_add_one, List.replicate_succ] using congrArg (List.cons b) ih)

/-- Test-word generation `(w, p) ↦ testWord w p` is jointly primitive recursive. -/
theorem testWord_primrec : Primrec₂ testWord :=
  Primrec.list_append.comp ((replicate_primrec true).comp Primrec.fst)
    ((replicate_primrec false).comp (Primrec.succ.comp Primrec.snd))

/-- `boundedAnswer run` is jointly primitive recursive whenever `run` is. -/
theorem boundedAnswer_primrec (run : Runs) (hr : Primrec₂ run) :
    Primrec₂ (boundedAnswer run) :=
  Primrec.option_getD.comp hr (Primrec.const false)

/-- The entire finite support list `p ↦ support run p` is primitive recursive
whenever the supplied bounded evaluator `run` is. -/
theorem support_primrec (run : Runs) (hr : Primrec₂ run) : Primrec (support run) := by
  have hw : Primrec (fun q : Nat × Nat => testWord q.2 q.1) :=
    testWord_primrec.comp Primrec.snd Primrec.fst
  have hh := (boundedAnswer_primrec run hr).comp Primrec.snd hw
  exact (Primrec.listFilterMap Primrec.list_range
    (Primrec.cond hh (Primrec.const none) (Primrec.option_some.comp hw)).to₂).of_eq
      (by intro p; simp [support, Bool.cond_eq_ite])

/-- The characteristic predicate `(p, input) ↦ language run p input` is jointly
primitive recursive whenever `run` is. -/
theorem language_primrec (run : Runs) (hr : Primrec₂ run) :
    Primrec₂ (language run) := by
  have hs : Primrec (fun a : (Nat × Word) × (Nat × Nat) =>
      decide (a.2.2 = a.1.1) && decide (a.2.1 < a.1.1) &&
        !boundedAnswer run a.2.1 a.1.2) :=
    Primrec.and.comp
      (Primrec.and.comp
        (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).decide
        (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).decide)
      (Primrec.not.comp ((boundedAnswer_primrec run hr).comp
        (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)))
  exact (Primrec.option_casesOn (PNP.PrimitiveDiagonal.decode_primrec.comp Primrec.snd)
    (Primrec.const false) hs.to₂).of_eq (by
      intro a
      cases hd : PNP.FiniteDiagonal.decode a.2 <;> simp [language, hd])

example : support (fun _ _ => none) 3 =
    [[false, false, false, false], [true, false, false, false, false],
      [true, true, false, false, false, false]] := by decide

end PNP.ClockedDiagonal
