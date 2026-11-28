import PNP.FiniteAutomata
import PNP.PrimitiveDiagonal
import PNP.FiniteTableMachine

/-!
Explicit finite diagonalization against program-and-clock candidates. `run`
must return the result of the supplied bounded run, with `none` for timeout or
invalid output. No use of `Code.evaln` as a machine clock is made. The actual
machine-step interpreter and its arithmetic representation remain external
implementation obligations; the finite language, its list and its DFA below
are constructed, not postulated. No PA-internal runtime theorem is claimed.
-/

namespace PNP.ClockedDiagonal

abbrev Word := List Bool
abbrev Runs := Nat → Word → Option Bool

/-- A candidate carries its ordinary program, coefficient and exponent. -/
abbrev Candidate := Nat × Nat × Nat

def suppliedClock (candidate : Candidate) (input : Word) : Nat :=
  candidate.2.1 * (input.length + 1) ^ candidate.2.2

/-- The evaluator argument must count actual transitions in the intended
finite-alphabet machine model. Its Lean implementation is not supplied here. -/
def withClocks (eval : Nat → Word → Nat → Option Bool)
    (enumerate : Nat → Candidate) : Runs :=
  fun w input => eval (enumerate w).1 input (suppliedClock (enumerate w) input)

def boundedAnswer (run : Runs) (w : Nat) (input : Word) : Bool :=
  (run w input).getD false

/-- The concrete test word `1^w 0^(p+1)`. -/
def testWord (w p : Nat) : Word := PNP.FiniteDiagonal.encode (w, p)

@[simp] theorem decode_testWord (w p : Nat) :
    PNP.FiniteDiagonal.decode (testWord w p) = some (w, p) := by
  simp [testWord]

theorem testWord_injective (p : Nat) : Function.Injective (fun w => testWord w p) := by
  intro a b h
  have he := congrArg PNP.FiniteDiagonal.decode h
  simpa using he

@[simp] theorem testWord_length (w p : Nat) : (testWord w p).length = w + (p + 1) := by
  simp [testWord, PNP.FiniteDiagonal.encode]

/-- An explicit bounded loop computes the full support, including a word when
its candidate rejects or fails its clock. -/
def support (run : Runs) (p : Nat) : List Word :=
  (List.range p).filterMap fun w =>
    if boundedAnswer run w (testWord w p) then none else some (testWord w p)

def language (run : Runs) (p : Nat) (input : Word) : Bool :=
  match PNP.FiniteDiagonal.decode input with
  | none => false
  | some q => decide (q.2 = p) && decide (q.1 < p) && !boundedAnswer run q.1 input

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

@[simp] theorem language_testWord (run : Runs) (p w : Nat) (hw : w < p) :
    language run p (testWord w p) = !boundedAnswer run w (testWord w p) := by
  simp [language, hw]

theorem support_length_le (run : Runs) (p : Nat) : (support run p).length ≤ p :=
  (List.length_filterMap_le _ _).trans (by simp)

/-- Strong prefix agreement: even inputs of length exactly `p` are rejected. -/
theorem language_prefix_empty (run : Runs) (p : Nat) (input : Word)
    (hshort : input.length ≤ p) : language run p input = false := by
  cases hl : language run p input with
  | false => rfl
  | true =>
      obtain ⟨w, _, _, he⟩ := (support_spec run p input).mp ((language_support run p input).mp hl)
      have hh := testWord_length w p
      rw [he] at hh
      omega

theorem immediate_disagreement (run : Runs) (p w : Nat) (hw : w < p) :
    language run p (testWord w p) ≠ boundedAnswer run w (testWord w p) := by
  rw [language_testWord run p w hw]
  cases boundedAnswer run w (testWord w p) <;> decide

/-- Successful halting with the correct Boolean answer is mandatory. A timeout
is therefore a failed certificate, regardless of the wrapper's default. -/
def CorrectWithinClock (run : Runs) (target : Word → Bool) (w : Nat) : Prop :=
  ∀ input, run w input = some (target input)

theorem defeats_candidate (run : Runs) (p w : Nat) (hw : w < p) :
    ¬ CorrectWithinClock run (language run p) w := by
  intro hc
  have h := hc (testWord w p)
  have hb : boundedAnswer run w (testWord w p) = language run p (testWord w p) := by
    simp [boundedAnswer, h]
  exact immediate_disagreement run p w hw hb.symm

theorem timeout_word_in_support (run : Runs) (p w : Nat) (hw : w < p)
    (ht : run w (testWord w p) = none) : testWord w p ∈ support run p := by
  apply (support_spec run p _).mpr
  exact ⟨w, hw, by simp [boundedAnswer, ht], rfl⟩

/-- A concrete finite-state recognizer produced from the computed support. -/
def automaton (run : Runs) (p : Nat) :
    DFA Bool (PNP.FiniteAutomata.ListState (support run p)) :=
  PNP.FiniteAutomata.compile (support run p)

theorem automaton_accepts (run : Runs) (p : Nat) (input : Word) :
    input ∈ (automaton run p).accepts ↔ language run p input = true :=
  (PNP.FiniteAutomata.compile_accepts (support run p) input).trans
    (language_support run p input).symm

theorem language_regular (run : Runs) (p : Nat) :
    Language.IsRegular ({input | language run p input = true} : Language Bool) := by
  refine ⟨PNP.FiniteAutomata.ListState (support run p), inferInstance, automaton run p, ?_⟩
  ext input
  exact automaton_accepts run p input

theorem finite_table_solver (run : Runs) (p : Nat) (input : Word) :
    PNP.FiniteAutomata.decideWord (support run p) input = language run p input := by
  apply Bool.eq_iff_iff.mpr
  exact (PNP.FiniteAutomata.decideWord_iff (support run p) input).trans
    (language_support run p input).symm

/-- The explicit support is compiled into an ordinary finite-control,
three-symbol TM0 machine. Its transitions are those of the finite-table solver. -/
def tableMachine (run : Runs) (p : Nat) :=
  PNP.FiniteTableMachine.tableMachine (support run p)

/-- Actual machine execution: the finite diagonal language has a solver taking
exactly |input|+1 TM0 transitions and returning its membership bit. This is an
external transition theorem, not yet an arithmetic PA proof or numeric code. -/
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

theorem pow_primrec : Primrec₂ (fun a n : Nat => a ^ n) := by
  have hr := Primrec.nat_rec (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) Primrec.fst).to₂
  exact hr.of_eq (by
    intro a n
    induction n with
    | zero => rfl
    | succ n ih => simpa only [Nat.rec_add_one, Nat.pow_succ] using congrArg (· * a) ih)

theorem suppliedClock_primrec : Primrec₂ suppliedClock :=
  Primrec.nat_mul.comp
    (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    (pow_primrec.comp (Primrec.succ.comp (Primrec.list_length.comp Primrec.snd))
      (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))

/-- Primitive-recursive real-step bounded evaluation, when implemented, remains
primitive recursive after inserting the explicit numerical polynomial clock. -/
theorem withClocks_primrec (eval : Nat → Word → Nat → Option Bool)
    (enumerate : Nat → Candidate)
    (heval : Primrec (fun q : Nat × Word × Nat => eval q.1 q.2.1 q.2.2))
    (henum : Primrec enumerate) : Primrec₂ (withClocks eval enumerate) :=
  heval.comp (((Primrec.fst.comp henum).comp Primrec.fst).pair
    (Primrec.snd.pair (suppliedClock_primrec.comp (henum.comp Primrec.fst) Primrec.snd)))

theorem replicate_primrec (b : Bool) : Primrec (fun n => List.replicate n b) := by
  have hr := Primrec.nat_rec' Primrec.id (Primrec.const ([] : List Bool))
    (Primrec.list_cons.comp (Primrec.const b) (Primrec.snd.comp Primrec.snd)).to₂
  exact hr.of_eq (by
    intro n
    change Nat.rec [] (fun _ xs => b :: xs) n = List.replicate n b
    induction n with
    | zero => rfl
    | succ n ih => simpa only [Nat.rec_add_one, List.replicate_succ] using congrArg (List.cons b) ih)

theorem testWord_primrec : Primrec₂ testWord :=
  Primrec.list_append.comp ((replicate_primrec true).comp Primrec.fst)
    ((replicate_primrec false).comp (Primrec.succ.comp Primrec.snd))

theorem boundedAnswer_primrec (run : Runs) (hr : Primrec₂ run) :
    Primrec₂ (boundedAnswer run) :=
  Primrec.option_getD.comp hr (Primrec.const false)

/-- The entire finite support list is jointly primitive recursive in the
family parameter, assuming only that the supplied bounded evaluator is. -/
theorem support_primrec (run : Runs) (hr : Primrec₂ run) : Primrec (support run) := by
  have hw : Primrec (fun q : Nat × Nat => testWord q.2 q.1) :=
    testWord_primrec.comp Primrec.snd Primrec.fst
  have hh := (boundedAnswer_primrec run hr).comp Primrec.snd hw
  exact (Primrec.listFilterMap Primrec.list_range
    (Primrec.cond hh (Primrec.const none) (Primrec.option_some.comp hw)).to₂).of_eq
      (by intro p; simp [support, Bool.cond_eq_ite])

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
