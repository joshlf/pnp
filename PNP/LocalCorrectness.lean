import PNP.FiniteSearch

/-!
# Local SAT equations and mandatory bounded-run halting

The equivalence here concerns the concrete Boolean formulas of `FiniteSearch`.
It does not assert PA/HA-provable equivalence of encoded arithmetic sentences.
`BoundedCandidate` retains `none` for a failed bounded run; the local test never
silently replaces a timeout by a Boolean answer.
-/

namespace PNP.LocalCorrectness

open PNP.FiniteSearch

/-- The zero-variable equation and the two restriction equations. -/
def LocalCorrect (d : Candidate) : Prop :=
  (∀ f : Formula 0, d 0 f = f.eval Fin.elim0) ∧
  (∀ n (f : Formula (n + 1)),
    d (n + 1) f = (d n (f.restrict false) || d n (f.restrict true)))

theorem localCorrect_iff_correct (d : Candidate) : LocalCorrect d ↔ Correct d := by
  constructor
  · rintro ⟨hzero, hsucc⟩ n f
    induction n with
    | zero => exact hzero f
    | succ n ih =>
        rw [hsucc, ih, ih]
        rfl
  · intro h
    constructor
    · intro f
      exact h 0 f
    · intro n f
      rw [h, h, h]
      rfl

theorem localCorrect_iff_satisfiable (d : Candidate) :
    LocalCorrect d ↔ ∀ n (f : Formula n), d n f = true ↔ Satisfiable f := by
  rw [localCorrect_iff_correct]
  constructor
  · intro h n f
    rw [h]
    exact sat_iff_satisfiable f
  · intro h n f
    cases hd : d n f <;> cases hs : sat f <;> try rfl
    · have ht := (h n f).mpr ((sat_iff_satisfiable f).mp hs)
      simp [hd] at ht
    · have ht := (sat_iff_satisfiable f).mpr ((h n f).mp hd)
      simp [hs] at ht

abbrev BoundedCandidate := (n : Nat) → Formula n → Option Bool

/-- One decidable local test. Every necessary run must return an answer.
For positive arity this inspects exactly three bounded-run results. -/
def localTest (run : BoundedCandidate) : {n : Nat} → Formula n → Bool
  | 0, f =>
      match run 0 f with
      | none => false
      | some b => b == f.eval Fin.elim0
  | n + 1, f =>
      match run (n + 1) f, run n (f.restrict false), run n (f.restrict true) with
      | some b, some b₀, some b₁ => b == (b₀ || b₁)
      | _, _, _ => false

def PassesLocalTests (run : BoundedCandidate) : Prop :=
  ∀ n (f : Formula n), localTest run f = true

def BoundedCorrect (run : BoundedCandidate) : Prop :=
  ∀ n (f : Formula n), run n f = some (sat f)

theorem localTest_zero_iff (run : BoundedCandidate) (f : Formula 0) :
    localTest run f = true ↔ run 0 f = some (f.eval Fin.elim0) := by
  cases hr : run 0 f <;> simp [localTest, hr]

theorem localTest_succ_iff (run : BoundedCandidate) (n : Nat)
    (f : Formula (n + 1)) : localTest run f = true ↔
    ∃ b₀ b₁, run n (f.restrict false) = some b₀ ∧
      run n (f.restrict true) = some b₁ ∧ run (n + 1) f = some (b₀ || b₁) := by
  cases hr : run (n + 1) f <;>
    cases h₀ : run n (f.restrict false) <;>
    cases h₁ : run n (f.restrict true) <;> simp [localTest, hr, h₀, h₁]

/-- Passing even the single test for `f` requires that the original bounded
run on `f` halt; timeout wrapping cannot manufacture a passing certificate. -/
theorem localTest_requires_halting (run : BoundedCandidate) {n : Nat}
    (f : Formula n) (h : localTest run f = true) : ∃ b, run n f = some b := by
  cases n with
  | zero => exact ⟨_, (localTest_zero_iff run f).mp h⟩
  | succ n =>
      obtain ⟨b₀, b₁, _, _, hr⟩ := (localTest_succ_iff run n f).mp h
      exact ⟨b₀ || b₁, hr⟩

theorem timeout_fails_localTest (run : BoundedCandidate) {n : Nat}
    (f : Formula n) (h : run n f = none) : localTest run f = false := by
  cases ht : localTest run f with
  | false => rfl
  | true =>
      obtain ⟨b, hb⟩ := localTest_requires_halting run f ht
      rw [h] at hb
      contradiction

/-- Global agreement with SAT follows from the local bounded-run equations,
including successful termination of all the runs being certified. -/
theorem passesLocalTests_iff_boundedCorrect (run : BoundedCandidate) :
    PassesLocalTests run ↔ BoundedCorrect run := by
  constructor
  · intro h n f
    induction n with
    | zero => exact (localTest_zero_iff run f).mp (h 0 f)
    | succ n ih =>
        obtain ⟨b₀, b₁, h₀, h₁, hr⟩ := (localTest_succ_iff run n f).mp (h (n + 1) f)
        have hb₀ : b₀ = sat (f.restrict false) := by
          have := ih (f.restrict false)
          rw [h₀] at this
          exact Option.some.inj this
        have hb₁ : b₁ = sat (f.restrict true) := by
          have := ih (f.restrict true)
          rw [h₁] at this
          exact Option.some.inj this
        simpa [sat, hb₀, hb₁] using hr
  · intro h n f
    cases n with
    | zero => exact (localTest_zero_iff run f).mpr (h 0 f)
    | succ n =>
        apply (localTest_succ_iff run n f).mpr
        exact ⟨sat (f.restrict false), sat (f.restrict true), h _ _, h _ _, h _ _⟩

def liftCandidate (d : Candidate) : BoundedCandidate := fun n f => some (d n f)

theorem liftCandidate_passes_iff (d : Candidate) :
    PassesLocalTests (liftCandidate d) ↔ LocalCorrect d := by
  rw [passesLocalTests_iff_boundedCorrect, localCorrect_iff_correct]
  simp only [BoundedCorrect, Correct, liftCandidate, Option.some.injEq]

/-- The declared-variable count is explicitly included. This is a structural
measure, not an unproved claim about a bit encoding's input length. -/
def structuralSize {n : Nat} (f : Formula n) : Nat := n + f.mass

theorem structuralSize_restrict_lt {n : Nat} (f : Formula (n + 1)) (b : Bool) :
    structuralSize (f.restrict b) < structuralSize f := by
  have := f.restrict_mass_le b
  simp only [structuralSize]
  omega

example : localTest (fun _ _ => none) (.falsum : Formula 0) = false := by decide
example : localTest (liftCandidate goodCandidate) exampleSAT = true := by decide
example : localTest (liftCandidate badCandidate) (.neg .falsum : Formula 0) = false := by decide

end PNP.LocalCorrectness
