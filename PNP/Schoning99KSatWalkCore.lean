/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Schöning's Random Walk for `k`-SAT: Walk Semantics and the Line-Walk Coupling (`Schoning99KSatWalkCore`)

This module is the first of four formalizing Uwe Schöning, *A probabilistic algorithm for
`k`-SAT and constraint satisfaction problems*, *Proceedings of the 40th Annual IEEE Symposium
on Foundations of Computer Science (FOCS 1999)*, pp. 410–414, `doi:10.1109/sffcs.1999.814612`.

Schöning's algorithm guesses a uniformly random assignment and then repeatedly repairs it: while
some clause is falsified, it takes such a clause, picks one of its `k` literal slots uniformly at
random, and flips the corresponding variable.  The analysis compares the Hamming distance from
the current assignment to a fixed satisfying assignment with a biased walk on the natural
numbers.  This module sets up everything up to and including that comparison, entirely with
finite counting (no measure theory):

1. **Section 1 — concrete Boolean `k`-CNF semantics.**  `Literal`, `KClause`, `KCNF`, `Assign`,
   `evalKCNF`, `Satisfiable`.
2. **Section 2 — Hamming distance and single-coordinate updates.**  `hammingDist`, `flipBit`,
   and the exact step lemma `hammingDist_flipBit_step`: one flip moves the distance to any
   reference assignment by exactly one, down iff the flipped coordinate disagreed.
3. **Section 3 — absorbing local-search walks on a finite choice alphabet.**  `runWalk` runs a
   repair rule along an explicit choice sequence `Fin s → ι` and freezes at the first accepting
   state; `hitCount` / `missCount` count the choice sequences that do / do not reach an accepting
   state; `hitCount_succ_of_unsat` is the exact first-step recurrence.
4. **Section 4 — the comparison walk on `ℕ`.**  `lineCount T U s j` is the number of length-`s`
   choice sequences for which the lazy biased walk on `ℕ` (one way down, `T` ways to stay, `U`
   ways up) started at `j` reaches `0` (`hitCount_lineWalk`).  The coupling theorem
   `lineCount_le_hitCount` shows that any repair walk admitting a distance function with one
   distance-decreasing choice, `T` non-increasing choices, and at most `+1` drift on all other
   choices hits at least as often as that line walk.
5. **Section 5 — exact path-count bounds for the line walk.**
   `choose_mul_pow_le_lineCount` (`(j + 2r choose r) * U ^ r ≤ lineCount 0 U (j + 2r) j`, with
   no ballot-type loss because reaching `0` early already counts), the lazy layering bound
   `lazy_layer_le_lineCount`, and the matching gambler's-ruin upper bound
   `lineCount_mul_pow_le`.
6. **Section 6 — Schöning's walk.**  `pickUnsatClause`, `schoningStep`, `schoningWalk`, the
   one-step dominance lemmas (`schoningStep_dist_decreases`, `schoningStep_dist_le`,
   `card_decreasing_choices_pos`), the exact counting measure on
   `Assign n × (Fin s → Fin k)` (`schoningSuccessCount`, `schoningSuccessProb`), and the two
   headline comparisons `lineCount_le_walkSuccCount` and `choose_mul_pow_le_walkSuccCount`.

## Scope

All statements are exact counting statements about the explicit finite sample space
`Assign n × (Fin s → Fin k)` of initial assignments and choice sequences.  Clauses have exactly
`k` literal slots (`Fin k → Literal n`); a clause with fewer distinct literals is represented by
repeating a literal, in which case the walk chooses among slots, not among distinct literals.
The numerical optimisation of the bound, the averaging over the initial assignment, and the
constraint-satisfaction generalisation are carried out in
`PNP.Schoning99BinomialModeAndCSPBoundCore`.
-/

set_option autoImplicit false

namespace PNP.Schoning99KSatWalkCore

open Finset

/-! ## Section 1: Concrete Boolean `k`-CNF semantics -/

/-- A Boolean literal over `n` variables: the variable index `var` together with the truth value
`pos` that the variable must take for the literal to be true (`pos = true` is the positive literal,
`pos = false` the negated one). -/
structure Literal (n : ℕ) where
  var : Fin n
  pos : Bool
  deriving DecidableEq, Repr

/-- A truth assignment to `n` Boolean variables. -/
abbrev Assign (n : ℕ) : Type := Fin n → Bool

/-- A clause with exactly `k` literal slots over `n` variables (slots may repeat a literal). -/
abbrev KClause (k n : ℕ) : Type := Fin k → Literal n

/-- A `k`-CNF formula over `n` variables: a finite list of `k`-slot clauses. -/
abbrev KCNF (k n : ℕ) : Type := List (KClause k n)

variable {k n : ℕ}

/-- A literal is true under `a` when its variable takes the required truth value. -/
def evalLit (a : Assign n) (l : Literal n) : Bool := a l.var == l.pos

/-- A clause is true under `a` when at least one of its `k` slots holds a true literal. -/
def evalClause (C : KClause k n) (a : Assign n) : Bool :=
  (List.finRange k).any fun i => evalLit a (C i)

/-- A formula is true under `a` when every clause is. -/
def evalKCNF (φ : KCNF k n) (a : Assign n) : Bool := φ.all fun C => evalClause C a

/-- A formula is satisfiable when some assignment makes it true. -/
def Satisfiable (φ : KCNF k n) : Prop := ∃ a : Assign n, evalKCNF φ a = true

/-- A clause is true exactly when some slot's variable takes that slot's required value. -/
theorem evalClause_eq_true_iff (C : KClause k n) (a : Assign n) :
    evalClause C a = true ↔ ∃ i : Fin k, a (C i).var = (C i).pos := by
  simp [evalClause, evalLit]

/-- A clause is false exactly when every slot's variable misses that slot's required value. -/
theorem evalClause_eq_false_iff (C : KClause k n) (a : Assign n) :
    evalClause C a = false ↔ ∀ i : Fin k, a (C i).var ≠ (C i).pos := by
  rw [← Bool.not_eq_true, evalClause_eq_true_iff]
  exact not_exists

/-- A formula is true exactly when each of its clauses is true. -/
theorem evalKCNF_eq_true_iff (φ : KCNF k n) (a : Assign n) :
    evalKCNF φ a = true ↔ ∀ C ∈ φ, evalClause C a = true := by
  simp [evalKCNF]

/-! ## Section 2: Hamming distance and single-coordinate updates -/

section Hamming

variable {β : Type} [DecidableEq β]

/-- The Hamming distance between two `n`-tuples: the number of coordinates where they differ. -/
def hammingDist (a b : Fin n → β) : ℕ := (univ.filter fun i => a i ≠ b i).card

/-- Every tuple is at Hamming distance `0` from itself. -/
theorem hammingDist_self (a : Fin n → β) : hammingDist a a = 0 := by
  simp [hammingDist]

/-- Hamming distance `0` characterises equality. -/
theorem hammingDist_eq_zero_iff (a b : Fin n → β) : hammingDist a b = 0 ↔ a = b := by
  simp [hammingDist, Finset.filter_eq_empty_iff, funext_iff]

/-- The Hamming distance between two `n`-tuples never exceeds `n`. -/
theorem hammingDist_le (a b : Fin n → β) : hammingDist a b ≤ n := by
  have h := Finset.card_filter_le (univ : Finset (Fin n)) (fun i => a i ≠ b i)
  simpa [hammingDist] using h

/-- The number of agreeing coordinates is `n` minus the Hamming distance. -/
theorem card_agree_eq (a b : Fin n → β) :
    (univ.filter fun i => a i = b i).card = n - hammingDist a b := by
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun i => a i = b i)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  have h' : (univ.filter fun i => ¬ a i = b i).card = hammingDist a b := rfl
  omega

/-- Rewriting one coordinate raises the Hamming distance to any reference tuple by at most `1`. -/
theorem hammingDist_update_le (a b : Fin n → β) (i : Fin n) (v : β) :
    hammingDist (Function.update a i v) b ≤ hammingDist a b + 1 := by
  unfold hammingDist
  calc (univ.filter fun x => Function.update a i v x ≠ b x).card
      ≤ (insert i (univ.filter fun x => a x ≠ b x)).card := by
        apply Finset.card_le_card
        intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert] at hx ⊢
        by_cases hxi : x = i
        · exact Or.inl hxi
        · right
          simpa [Function.update_apply, hxi] using hx
    _ ≤ (univ.filter fun x => a x ≠ b x).card + 1 := Finset.card_insert_le _ _

/-- Rewriting a coordinate on which `a` and `b` disagree never raises the Hamming distance. -/
theorem hammingDist_update_le_of_ne (a b : Fin n → β) (i : Fin n) (v : β) (h : a i ≠ b i) :
    hammingDist (Function.update a i v) b ≤ hammingDist a b := by
  unfold hammingDist
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  by_cases hxi : x = i
  · subst hxi
    exact h
  · simpa [Function.update_apply, hxi] using hx

/-- Correcting a disagreeing coordinate to the reference value lowers the distance by exactly `1`. -/
theorem hammingDist_update_of_ne_of_eq (a b : Fin n → β) (i : Fin n) (v : β) (h : a i ≠ b i)
    (hv : v = b i) : hammingDist (Function.update a i v) b + 1 = hammingDist a b := by
  unfold hammingDist
  have hset : (univ.filter fun x => Function.update a i v x ≠ b x) =
      (univ.filter fun x => a x ≠ b x).erase i := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hxi : x = i
    · subst hxi
      simp [hv]
    · simp [hxi]
  rw [hset, Finset.card_erase_add_one]
  simp [h]

/-- Spoiling an agreeing coordinate raises the distance by exactly `1`. -/
theorem hammingDist_update_of_eq_of_ne (a b : Fin n → β) (i : Fin n) (v : β) (h : a i = b i)
    (hv : v ≠ b i) : hammingDist (Function.update a i v) b = hammingDist a b + 1 := by
  unfold hammingDist
  have hset : (univ.filter fun x => Function.update a i v x ≠ b x) =
      insert i (univ.filter fun x => a x ≠ b x) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hxi : x = i
    · subst hxi
      simp [hv]
    · simp [hxi]
  rw [hset, Finset.card_insert_of_notMem]
  simp [h]

end Hamming

/-- Flip the single bit `i` of the assignment `a`, leaving every other coordinate unchanged. -/
def flipBit (a : Assign n) (i : Fin n) : Assign n := Function.update a i (!a i)

/-- The flipped coordinate takes the opposite truth value. -/
theorem flipBit_apply_self (a : Assign n) (i : Fin n) : flipBit a i i = !a i := by
  simp [flipBit]

/-- Coordinates other than the flipped one are unchanged. -/
theorem flipBit_apply_of_ne (a : Assign n) {i x : Fin n} (h : x ≠ i) : flipBit a i x = a x := by
  simp [flipBit, h]

/-- Flipping a bit on which `a` disagrees with `b` lowers the Hamming distance to `b` by `1`. -/
theorem hammingDist_flipBit_of_ne (a b : Assign n) (i : Fin n) (h : a i ≠ b i) :
    hammingDist (flipBit a i) b + 1 = hammingDist a b := by
  apply hammingDist_update_of_ne_of_eq a b i _ h
  cases ha : a i <;> cases hb : b i <;> simp_all

/-- Flipping a bit on which `a` agrees with `b` raises the Hamming distance to `b` by `1`. -/
theorem hammingDist_flipBit_of_eq (a b : Assign n) (i : Fin n) (h : a i = b i) :
    hammingDist (flipBit a i) b = hammingDist a b + 1 := by
  apply hammingDist_update_of_eq_of_ne a b i _ h
  rw [← h]
  cases a i <;> simp

/-- **Exact distance step lemma.**  A single flip changes the Hamming distance to any reference
assignment by exactly one: down when the flipped bit disagreed, up when it agreed. -/
theorem hammingDist_flipBit_step (a b : Assign n) (i : Fin n) :
    (a i ≠ b i ∧ hammingDist (flipBit a i) b + 1 = hammingDist a b) ∨
      (a i = b i ∧ hammingDist (flipBit a i) b = hammingDist a b + 1) := by
  by_cases h : a i = b i
  · exact Or.inr ⟨h, hammingDist_flipBit_of_eq a b i h⟩
  · exact Or.inl ⟨h, hammingDist_flipBit_of_ne a b i h⟩

/-- A flip lowers the distance to `b` by one if and only if the flipped bit disagreed with `b`. -/
theorem hammingDist_flipBit_decreases_iff (a b : Assign n) (i : Fin n) :
    hammingDist (flipBit a i) b + 1 = hammingDist a b ↔ a i ≠ b i := by
  constructor
  · intro hdec heq
    have := hammingDist_flipBit_of_eq a b i heq
    omega
  · exact hammingDist_flipBit_of_ne a b i

/-! ## Section 3: Absorbing local-search walks on a finite choice alphabet -/

section GenericWalk

variable {α ι : Type}

/-- Run a repair rule `move` for `s` steps along the explicit choice sequence `w`, starting from
`a`.  The walk is absorbing: once the current state is accepted by `sat` it never moves again, so
the final state is accepting exactly when some state visited within the `s` steps is. -/
def runWalk (sat : α → Bool) (move : α → ι → α) : (s : ℕ) → (Fin s → ι) → α → α
  | 0, _, a => a
  | s + 1, w, a => if sat a then a else runWalk sat move s (Fin.tail w) (move a (w 0))

/-- From an accepting state the walk stays put, whatever the choices. -/
theorem runWalk_of_sat (sat : α → Bool) (move : α → ι → α) (s : ℕ) (w : Fin s → ι) (a : α)
    (h : sat a = true) : runWalk sat move s w a = a := by
  cases s <;> simp [runWalk, h]

/-- From a rejecting state the walk applies the first choice and continues with the rest. -/
theorem runWalk_succ_of_unsat (sat : α → Bool) (move : α → ι → α) (s : ℕ) (w : Fin (s + 1) → ι)
    (a : α) (h : sat a = false) :
    runWalk sat move (s + 1) w a = runWalk sat move s (Fin.tail w) (move a (w 0)) := by
  simp [runWalk, h]

variable [Fintype ι]

/-- Splitting a sum over choice sequences of length `s + 1` by the first choice. -/
theorem sum_fin_succ_fun {M : Type} [AddCommMonoid M] (s : ℕ) (f : (Fin (s + 1) → ι) → M) :
    ∑ w : Fin (s + 1) → ι, f w = ∑ c : ι, ∑ w : Fin s → ι, f (Fin.cons c w) := by
  rw [← Fintype.sum_prod_type (f := fun p : ι × (Fin s → ι) => f (Fin.cons p.1 p.2))]
  exact (Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (s + 1) => ι))
    (fun p : ι × (Fin s → ι) => f (Fin.cons p.1 p.2)) f (fun _ => rfl)).symm

/-- The number of length-`s` choice sequences whose walk from `a` ends in a state passing `Q`. -/
def tallyCount (sat : α → Bool) (move : α → ι → α) (Q : α → Bool) (s : ℕ) (a : α) : ℕ :=
  (univ.filter fun w : Fin s → ι => Q (runWalk sat move s w a) = true).card

/-- From an accepting state every one of the `|ι| ^ s` choice sequences ends at that same state. -/
theorem tallyCount_of_sat (sat : α → Bool) (move : α → ι → α) (Q : α → Bool) (s : ℕ) (a : α)
    (h : sat a = true) :
    tallyCount sat move Q s a = if Q a = true then Fintype.card ι ^ s else 0 := by
  unfold tallyCount
  simp only [runWalk_of_sat sat move _ _ a h]
  by_cases hq : Q a = true <;> simp [hq]

/-- With no steps, the tally is the indicator of `Q` at the start state. -/
theorem tallyCount_zero (sat : α → Bool) (move : α → ι → α) (Q : α → Bool) (a : α) :
    tallyCount sat move Q 0 a = if Q a = true then 1 else 0 := by
  unfold tallyCount
  by_cases hq : Q a = true <;> simp [runWalk, hq]

/-- **First-step recurrence.**  From a rejecting state, the tally at horizon `s + 1` is the sum
over the first choice of the tallies at horizon `s` from the corresponding successor states. -/
theorem tallyCount_succ_of_unsat (sat : α → Bool) (move : α → ι → α) (Q : α → Bool) (s : ℕ)
    (a : α) (h : sat a = false) :
    tallyCount sat move Q (s + 1) a = ∑ c : ι, tallyCount sat move Q s (move a c) := by
  unfold tallyCount
  simp only [Finset.card_filter]
  rw [sum_fin_succ_fun]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun w _ => ?_
  rw [runWalk_succ_of_unsat sat move s _ a h, Fin.cons_zero, Fin.tail_cons]

/-- The number of length-`s` choice sequences along which the walk from `a` reaches an accepting
state within `s` steps. -/
def hitCount (sat : α → Bool) (move : α → ι → α) (s : ℕ) (a : α) : ℕ :=
  tallyCount sat move sat s a

/-- The number of length-`s` choice sequences along which the walk from `a` sees no accepting
state within `s` steps. -/
def missCount (sat : α → Bool) (move : α → ι → α) (s : ℕ) (a : α) : ℕ :=
  tallyCount sat move (fun x => !sat x) s a

/-- From an accepting state all `|ι| ^ s` choice sequences are hits. -/
theorem hitCount_of_sat (sat : α → Bool) (move : α → ι → α) (s : ℕ) (a : α) (h : sat a = true) :
    hitCount sat move s a = Fintype.card ι ^ s := by
  simp [hitCount, tallyCount_of_sat sat move sat s a h, h]

/-- With no steps, a rejecting start state has no hits. -/
theorem hitCount_zero_of_unsat (sat : α → Bool) (move : α → ι → α) (a : α) (h : sat a = false) :
    hitCount sat move 0 a = 0 := by
  simp [hitCount, tallyCount_zero, h]

/-- First-step recurrence for the hit count from a rejecting state. -/
theorem hitCount_succ_of_unsat (sat : α → Bool) (move : α → ι → α) (s : ℕ) (a : α)
    (h : sat a = false) :
    hitCount sat move (s + 1) a = ∑ c : ι, hitCount sat move s (move a c) :=
  tallyCount_succ_of_unsat sat move sat s a h

/-- From an accepting state no choice sequence is a miss. -/
theorem missCount_of_sat (sat : α → Bool) (move : α → ι → α) (s : ℕ) (a : α) (h : sat a = true) :
    missCount sat move s a = 0 := by
  simp [missCount, tallyCount_of_sat sat move _ s a h, h]

/-- With no steps, a rejecting start state is itself the unique miss. -/
theorem missCount_zero_of_unsat (sat : α → Bool) (move : α → ι → α) (a : α) (h : sat a = false) :
    missCount sat move 0 a = 1 := by
  simp [missCount, tallyCount_zero, h]

/-- First-step recurrence for the miss count from a rejecting state. -/
theorem missCount_succ_of_unsat (sat : α → Bool) (move : α → ι → α) (s : ℕ) (a : α)
    (h : sat a = false) :
    missCount sat move (s + 1) a = ∑ c : ι, missCount sat move s (move a c) :=
  tallyCount_succ_of_unsat sat move _ s a h

/-- Hits and misses partition the `|ι| ^ s` choice sequences. -/
theorem hitCount_add_missCount (sat : α → Bool) (move : α → ι → α) (s : ℕ) (a : α) :
    hitCount sat move s a + missCount sat move s a = Fintype.card ι ^ s := by
  have h := Finset.card_filter_add_card_filter_not
    (s := (univ : Finset (Fin s → ι))) (fun w => sat (runWalk sat move s w a) = true)
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at h
  rw [← h]
  simp [hitCount, missCount, tallyCount]

/-- The hit count never exceeds the number `|ι| ^ s` of choice sequences. -/
theorem hitCount_le_pow (sat : α → Bool) (move : α → ι → α) (s : ℕ) (a : α) :
    hitCount sat move s a ≤ Fintype.card ι ^ s := by
  have := hitCount_add_missCount sat move s a
  omega

/-- The miss count never exceeds the number `|ι| ^ s` of choice sequences. -/
theorem missCount_le_pow (sat : α → Bool) (move : α → ι → α) (s : ℕ) (a : α) :
    missCount sat move s a ≤ Fintype.card ι ^ s := by
  have := hitCount_add_missCount sat move s a
  omega

/-- One extra step multiplies the number of hits by at least the alphabet size: every hit of
horizon `s` extends by an arbitrary final choice to a hit of horizon `s + 1`. -/
theorem card_mul_hitCount_le_succ (sat : α → Bool) (move : α → ι → α) (s : ℕ) (a : α) :
    Fintype.card ι * hitCount sat move s a ≤ hitCount sat move (s + 1) a := by
  induction s generalizing a with
  | zero =>
    cases hsat : sat a with
    | true => simp [hitCount_of_sat sat move _ a hsat]
    | false => simp [hitCount_zero_of_unsat sat move a hsat]
  | succ s ih =>
    cases hsat : sat a with
    | true =>
      rw [hitCount_of_sat sat move _ a hsat, hitCount_of_sat sat move _ a hsat, pow_succ]
      exact le_of_eq (Nat.mul_comm _ _)
    | false =>
      rw [hitCount_succ_of_unsat sat move (s + 1) a hsat, hitCount_succ_of_unsat sat move s a hsat,
        Finset.mul_sum]
      exact Finset.sum_le_sum fun c _ => ih (move a c)

/-- **Horizon monotonicity.**  Extending the horizon by `t` steps multiplies the number of hits
by at least `|ι| ^ t`, i.e. the hitting probability of an absorbing walk never decreases. -/
theorem pow_mul_hitCount_le (sat : α → Bool) (move : α → ι → α) (s t : ℕ) (a : α) :
    Fintype.card ι ^ t * hitCount sat move s a ≤ hitCount sat move (s + t) a := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc Fintype.card ι ^ (t + 1) * hitCount sat move s a
        = Fintype.card ι * (Fintype.card ι ^ t * hitCount sat move s a) := by ring
      _ ≤ Fintype.card ι * hitCount sat move (s + t) a := Nat.mul_le_mul_left _ ih
      _ ≤ hitCount sat move (s + t + 1) a := card_mul_hitCount_le_succ sat move (s + t) a

end GenericWalk

/-! ## Section 4: The comparison walk on `ℕ` and the coupling theorem -/

/-- `lineCount T U s j` counts the length-`s` choice sequences over an alphabet of size
`1 + T + U` for which the lazy biased walk on `ℕ` started at `j` reaches `0` within `s` steps,
where at every positive position exactly one choice steps down, `T` choices stay, and `U` choices
step up (see `hitCount_lineWalk`).  It is defined by the first-step recurrence. -/
def lineCount (T U : ℕ) : ℕ → ℕ → ℕ
  | s, 0 => (1 + T + U) ^ s
  | 0, _ + 1 => 0
  | s + 1, j + 1 =>
    lineCount T U s j + T * lineCount T U s (j + 1) + U * lineCount T U s (j + 2)

/-- At position `0` the line walk has already arrived: every choice sequence counts. -/
@[simp] theorem lineCount_zero_right (T U s : ℕ) : lineCount T U s 0 = (1 + T + U) ^ s := by
  cases s <;> simp [lineCount]

/-- With no steps left, a positive position cannot reach `0`. -/
@[simp] theorem lineCount_zero_succ (T U j : ℕ) : lineCount T U 0 (j + 1) = 0 := by
  simp [lineCount]

/-- First-step recurrence of the line walk at a positive position. -/
theorem lineCount_succ_succ (T U s j : ℕ) :
    lineCount T U (s + 1) (j + 1) =
      lineCount T U s j + T * lineCount T U s (j + 1) + U * lineCount T U s (j + 2) := by
  simp [lineCount]

/-- The line-walk count never exceeds the total number `(1 + T + U) ^ s` of choice sequences. -/
theorem lineCount_le_pow (T U s j : ℕ) : lineCount T U s j ≤ (1 + T + U) ^ s := by
  induction s generalizing j with
  | zero => cases j <;> simp
  | succ s ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [lineCount_succ_succ]
      calc lineCount T U s j + T * lineCount T U s (j + 1) + U * lineCount T U s (j + 2)
          ≤ (1 + T + U) ^ s + T * (1 + T + U) ^ s + U * (1 + T + U) ^ s :=
            Nat.add_le_add (Nat.add_le_add (ih j) (Nat.mul_le_mul_left _ (ih (j + 1))))
              (Nat.mul_le_mul_left _ (ih (j + 2)))
        _ = (1 + T + U) ^ (s + 1) := by ring

/-- The move rule of the lazy biased walk on `ℕ`: choice `0` steps down, choices `1, …, T` stay,
and the remaining `U` choices step up. -/
def lineMove (T U : ℕ) (p : ℕ) (c : Fin (1 + T + U)) : ℕ :=
  if c.val = 0 then p - 1 else if c.val ≤ T then p else p + 1

/-- **`lineCount` is an exact path count.**  It equals the number of choice sequences in
`Fin s → Fin (1 + T + U)` along which the absorbing walk `lineMove T U` on `ℕ`, started at `j`,
reaches position `0` within `s` steps. -/
theorem hitCount_lineWalk (T U : ℕ) (s j : ℕ) :
    hitCount (fun p : ℕ => decide (p = 0)) (lineMove T U) s j = lineCount T U s j := by
  induction s generalizing j with
  | zero =>
    cases j with
    | zero => simp [hitCount_of_sat]
    | succ j => simp [hitCount_zero_of_unsat]
  | succ s ih =>
    cases j with
    | zero => simp [hitCount_of_sat]
    | succ j =>
      rw [hitCount_succ_of_unsat _ _ _ _ (by simp), lineCount_succ_succ]
      have hfin : ∑ c : Fin (1 + T + U), hitCount (fun p : ℕ => decide (p = 0)) (lineMove T U) s
            (lineMove T U (j + 1) c) =
          ∑ i ∈ range (1 + T + U),
            lineCount T U s (if i = 0 then j else if i ≤ T then j + 1 else j + 2) := by
        rw [← Fin.sum_univ_eq_sum_range
          (fun i => lineCount T U s (if i = 0 then j else if i ≤ T then j + 1 else j + 2))]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [ih]
        unfold lineMove
        split_ifs <;> simp
      rw [hfin, Finset.sum_range_add, Finset.sum_range_add]
      have h0 : ∑ x ∈ range 1,
          lineCount T U s (if x = 0 then j else if x ≤ T then j + 1 else j + 2) =
            lineCount T U s j := by simp
      have h1 : ∑ x ∈ range T,
          lineCount T U s (if 1 + x = 0 then j else if 1 + x ≤ T then j + 1 else j + 2) =
            T * lineCount T U s (j + 1) := by
        calc ∑ x ∈ range T,
              lineCount T U s (if 1 + x = 0 then j else if 1 + x ≤ T then j + 1 else j + 2)
            = ∑ _x ∈ range T, lineCount T U s (j + 1) := by
              refine Finset.sum_congr rfl fun x hx => ?_
              have hx' : x < T := Finset.mem_range.mp hx
              have h2 : 1 + x ≤ T := by omega
              simp [h2]
          _ = T * lineCount T U s (j + 1) := by simp
      have h2 : ∑ x ∈ range U,
          lineCount T U s (if 1 + T + x = 0 then j else if 1 + T + x ≤ T then j + 1 else j + 2) =
            U * lineCount T U s (j + 2) := by
        calc ∑ x ∈ range U,
              lineCount T U s
                (if 1 + T + x = 0 then j else if 1 + T + x ≤ T then j + 1 else j + 2)
            = ∑ _x ∈ range U, lineCount T U s (j + 2) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              have h2 : ¬ (1 + T + x ≤ T) := by omega
              simp [h2]
          _ = U * lineCount T U s (j + 2) := by simp
      rw [h0, h1, h2]

section Coupling

variable {α ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Coupling / dominance theorem.**  Let a repair walk on states `α` with choice alphabet `ι`
of size `1 + T + U` carry a distance function `dist : α → ℕ` such that distance `0` forces
acceptance and, at every rejecting state, one choice lowers the distance by at least `1`, a set
of `T` further choices does not raise it, and no choice raises it by more than `1`.  Then from
every state at distance at most `j` the walk reaches an accepting state along at least as many
length-`s` choice sequences as the lazy biased line walk started at `j` reaches `0`.

The proof is a first-step induction on the horizon: the distance stays below the line position,
so no ballot-type correction and no boundary case at the maximal distance is needed. -/
theorem lineCount_le_hitCount (sat : α → Bool) (move : α → ι → α) (dist : α → ℕ) (T U : ℕ)
    (hcard : Fintype.card ι = 1 + T + U)
    (h0 : ∀ a, dist a = 0 → sat a = true)
    (hstep : ∀ a, sat a = false → ∃ (c₀ : ι) (S : Finset ι), c₀ ∉ S ∧ S.card = T ∧
      dist (move a c₀) + 1 ≤ dist a ∧ (∀ c ∈ S, dist (move a c) ≤ dist a) ∧
      ∀ c, dist (move a c) ≤ dist a + 1) :
    ∀ (s j : ℕ) (a : α), dist a ≤ j → lineCount T U s j ≤ hitCount sat move s a := by
  intro s
  induction s with
  | zero =>
    intro j a hj
    cases hsat : sat a with
    | true =>
      rw [hitCount_of_sat sat move _ a hsat, hcard]
      exact lineCount_le_pow T U 0 j
    | false =>
      have hd : dist a ≠ 0 := fun h => by rw [h0 a h] at hsat; cases hsat
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      simp
  | succ s ih =>
    intro j a hj
    cases hsat : sat a with
    | true =>
      rw [hitCount_of_sat sat move _ a hsat, hcard]
      exact lineCount_le_pow T U (s + 1) j
    | false =>
      have hd : dist a ≠ 0 := fun h => by rw [h0 a h] at hsat; cases hsat
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      obtain ⟨c₀, S, hc₀, hS, hdown, hstay, hup⟩ := hstep a hsat
      rw [lineCount_succ_succ, hitCount_succ_of_unsat sat move s a hsat,
        ← Finset.sum_add_sum_compl (insert c₀ S), Finset.sum_insert hc₀]
      have h1 : lineCount T U s j' ≤ hitCount sat move s (move a c₀) :=
        ih j' _ (by omega)
      have h2 : T * lineCount T U s (j' + 1) ≤ ∑ c ∈ S, hitCount sat move s (move a c) := by
        calc T * lineCount T U s (j' + 1) = S.card • lineCount T U s (j' + 1) := by
              rw [hS, smul_eq_mul]
          _ ≤ ∑ c ∈ S, hitCount sat move s (move a c) :=
            Finset.card_nsmul_le_sum S _ _ fun c hc => ih (j' + 1) (move a c) (by
              have := hstay c hc
              omega)
      have h3 : U * lineCount T U s (j' + 2) ≤
          ∑ c ∈ (insert c₀ S)ᶜ, hitCount sat move s (move a c) := by
        have hcardc : ((insert c₀ S)ᶜ).card = U := by
          rw [Finset.card_compl, Finset.card_insert_of_notMem hc₀, hS, hcard]
          omega
        calc U * lineCount T U s (j' + 2) = ((insert c₀ S)ᶜ).card • lineCount T U s (j' + 2) := by
              rw [hcardc, smul_eq_mul]
          _ ≤ ∑ c ∈ (insert c₀ S)ᶜ, hitCount sat move s (move a c) :=
            Finset.card_nsmul_le_sum _ _ _ fun c _ => ih (j' + 2) (move a c) (by
              have := hup c
              omega)
      omega

end Coupling

/-! ## Section 5: Exact path-count bounds for the line walk -/

/-- A single term of the binomial expansion is at most the full power. -/
theorem choose_mul_pow_le_add_pow (x y m i : ℕ) :
    m.choose i * x ^ i * y ^ (m - i) ≤ (x + y) ^ m := by
  by_cases hi : i ≤ m
  · rw [add_pow]
    have h := Finset.single_le_sum (f := fun t => x ^ t * y ^ (m - t) * (m.choose t))
      (s := range (m + 1)) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
    calc m.choose i * x ^ i * y ^ (m - i) = x ^ i * y ^ (m - i) * m.choose i := by ring
      _ ≤ _ := h
  · simp [Nat.choose_eq_zero_of_lt (not_le.mp hi)]

/-- **Path-count lower bound (no ballot loss).**  For the non-lazy line walk with one way down
and `U` ways up, started at `j`, at least `(j + 2r choose r) * U ^ r` of the choice sequences of
length `j + 2r` reach `0`: every arrangement of `j + r` down-steps and `r` coloured up-steps
either reaches `0` early, which already counts, or ends exactly at `0`. -/
theorem choose_mul_pow_le_lineCount (U : ℕ) :
    ∀ s j r : ℕ, s = j + 2 * r → s.choose r * U ^ r ≤ lineCount 0 U s j := by
  intro s
  induction s with
  | zero =>
    intro j r h
    obtain ⟨rfl, rfl⟩ : j = 0 ∧ r = 0 := by omega
    simp
  | succ s ih =>
    intro j r h
    cases j with
    | zero =>
      have hb := choose_mul_pow_le_add_pow U 1 (s + 1) r
      simp only [one_pow, mul_one] at hb
      rw [lineCount_zero_right]
      calc (s + 1).choose r * U ^ r ≤ (U + 1) ^ (s + 1) := hb
        _ = (1 + 0 + U) ^ (s + 1) := by ring
    | succ j =>
      rw [lineCount_succ_succ]
      cases r with
      | zero =>
        have h1 := ih j 0 (by omega)
        simp only [Nat.choose_zero_right, pow_zero, mul_one] at h1 ⊢
        omega
      | succ r =>
        have h1 := ih j (r + 1) (by omega)
        have h2 := ih (j + 2) r (by omega)
        rw [Nat.choose_succ_succ]
        calc (s.choose r + s.choose (r + 1)) * U ^ (r + 1)
            = s.choose (r + 1) * U ^ (r + 1) + U * (s.choose r * U ^ r) := by ring
          _ ≤ lineCount 0 U s j + U * lineCount 0 U s (j + 2) :=
            Nat.add_le_add h1 (Nat.mul_le_mul_left _ h2)
          _ = lineCount 0 U s j + 0 * lineCount 0 U s (j + 1) + U * lineCount 0 U s (j + 2) := by
            ring

/-- **Lazy layering bound.**  Choosing which `M` of the `s` steps are genuine moves (the other
`s - M` being one of the `T` stay-choices) embeds the non-lazy walk of length `M` into the lazy
walk of length `s`. -/
theorem lazy_layer_le_lineCount (T U : ℕ) :
    ∀ s M j : ℕ, s.choose M * T ^ (s - M) * lineCount 0 U M j ≤ lineCount T U s j := by
  intro s
  induction s with
  | zero =>
    intro M j
    cases M with
    | zero => cases j <;> simp
    | succ M => simp
  | succ s ih =>
    intro M j
    cases j with
    | zero =>
      have hb := choose_mul_pow_le_add_pow (1 + U) T (s + 1) M
      rw [lineCount_zero_right, lineCount_zero_right]
      calc (s + 1).choose M * T ^ (s + 1 - M) * (1 + 0 + U) ^ M
          = (s + 1).choose M * (1 + U) ^ M * T ^ (s + 1 - M) := by ring
        _ ≤ (1 + U + T) ^ (s + 1) := hb
        _ = (1 + T + U) ^ (s + 1) := by ring
    | succ j =>
      cases M with
      | zero => simp
      | succ M =>
        rw [lineCount_succ_succ, lineCount_succ_succ, Nat.choose_succ_succ,
          Nat.add_sub_add_right]
        have hA := ih M j
        have hB := ih M (j + 2)
        have hC : s.choose (M + 1) * T ^ (s - M) *
            (lineCount 0 U M j + U * lineCount 0 U M (j + 2)) ≤
              T * lineCount T U s (j + 1) := by
          by_cases hMs : M < s
          · have hpow : T ^ (s - M) = T * T ^ (s - (M + 1)) := by
              rw [← pow_succ']
              congr 1
              omega
            have hC' := ih (M + 1) (j + 1)
            rw [lineCount_succ_succ] at hC'
            calc s.choose (M + 1) * T ^ (s - M) *
                  (lineCount 0 U M j + U * lineCount 0 U M (j + 2))
                = T * (s.choose (M + 1) * T ^ (s - (M + 1)) *
                    (lineCount 0 U M j + 0 * lineCount 0 U M (j + 1) +
                      U * lineCount 0 U M (j + 2))) := by
                  rw [hpow]
                  ring
              _ ≤ T * lineCount T U s (j + 1) := Nat.mul_le_mul_left _ hC'
          · simp [Nat.choose_eq_zero_of_lt (by omega : s < M + 1)]
        calc (s.choose M + s.choose (M + 1)) * T ^ (s - M) *
              (lineCount 0 U M j + 0 * lineCount 0 U M (j + 1) + U * lineCount 0 U M (j + 2))
            = s.choose M * T ^ (s - M) * lineCount 0 U M j +
                s.choose (M + 1) * T ^ (s - M) *
                  (lineCount 0 U M j + U * lineCount 0 U M (j + 2)) +
                U * (s.choose M * T ^ (s - M) * lineCount 0 U M (j + 2)) := by ring
          _ ≤ lineCount T U s j + T * lineCount T U s (j + 1) + U * lineCount T U s (j + 2) :=
            Nat.add_le_add (Nat.add_le_add hA hC) (Nat.mul_le_mul_left _ hB)

/-- **Gambler's-ruin upper bound.**  However long the non-lazy biased line walk runs, the
fraction of choice sequences reaching `0` from `j` is at most `(1 / U) ^ j`; in counting form,
`lineCount 0 U s j * U ^ j ≤ (1 + U) ^ s` for every horizon `s`. -/
theorem lineCount_mul_pow_le (U : ℕ) : ∀ s j : ℕ, lineCount 0 U s j * U ^ j ≤ (1 + U) ^ s := by
  intro s
  induction s with
  | zero =>
    intro j
    cases j <;> simp
  | succ s ih =>
    intro j
    cases j with
    | zero => simp
    | succ j =>
      rw [lineCount_succ_succ]
      have h1 := ih j
      have h2 := ih (j + 2)
      calc (lineCount 0 U s j + 0 * lineCount 0 U s (j + 1) + U * lineCount 0 U s (j + 2)) *
            U ^ (j + 1)
          = U * (lineCount 0 U s j * U ^ j) + lineCount 0 U s (j + 2) * U ^ (j + 2) := by ring
        _ ≤ U * (1 + U) ^ s + (1 + U) ^ s := Nat.add_le_add (Nat.mul_le_mul_left _ h1) h2
        _ = (1 + U) ^ (s + 1) := by ring

/-! ## Section 6: Schöning's walk for `k`-SAT -/

/-- The deterministic clause selector: the first clause of `φ` (in list order) falsified by `a`,
or `none` when `a` satisfies `φ`. -/
def pickUnsatClause (φ : KCNF k n) (a : Assign n) : Option (KClause k n) :=
  φ.find? fun C => !evalClause C a

/-- The selector returns `none` exactly on satisfying assignments. -/
theorem pickUnsatClause_eq_none_iff (φ : KCNF k n) (a : Assign n) :
    pickUnsatClause φ a = none ↔ evalKCNF φ a = true := by
  simp [pickUnsatClause, evalKCNF]

/-- A selected clause belongs to the formula and is falsified by the current assignment. -/
theorem pickUnsatClause_some {φ : KCNF k n} {a : Assign n} {C : KClause k n}
    (h : pickUnsatClause φ a = some C) : C ∈ φ ∧ evalClause C a = false := by
  unfold pickUnsatClause at h
  refine ⟨List.mem_of_find?_eq_some h, ?_⟩
  have := List.find?_some h
  simpa using this

/-- One step of Schöning's walk: flip the variable in slot `c` of the selected falsified clause
(and do nothing if the assignment already satisfies the formula). -/
def schoningStep (φ : KCNF k n) (a : Assign n) (c : Fin k) : Assign n :=
  match pickUnsatClause φ a with
  | none => a
  | some C => flipBit a (C c).var

/-- **Schöning's random walk on an explicit sample point.**  Starting from the initial assignment
`a₀`, perform up to `s` repair steps, where `w t : Fin k` names the literal slot of the selected
falsified clause to flip at step `t`; the walk halts as soon as the formula is satisfied. -/
def schoningWalk (φ : KCNF k n) (s : ℕ) (w : Fin s → Fin k) (a₀ : Assign n) : Assign n :=
  runWalk (evalKCNF φ) (schoningStep φ) s w a₀

/-- On a falsifying assignment the step flips a slot variable of some falsified clause of `φ`. -/
theorem schoningStep_of_unsat (φ : KCNF k n) (a : Assign n) (h : evalKCNF φ a = false) :
    ∃ C ∈ φ, evalClause C a = false ∧ ∀ c, schoningStep φ a c = flipBit a (C c).var := by
  cases hp : pickUnsatClause φ a with
  | none =>
    rw [(pickUnsatClause_eq_none_iff φ a).mp hp] at h
    cases h
  | some C =>
    obtain ⟨hmem, hfalse⟩ := pickUnsatClause_some hp
    exact ⟨C, hmem, hfalse, fun c => by simp [schoningStep, hp]⟩

/-- A clause falsified by `a` but satisfied by `aStar` has a slot whose variable separates the
two assignments. -/
theorem exists_disagreeing_slot (C : KClause k n) (a aStar : Assign n)
    (ha : evalClause C a = false) (hs : evalClause C aStar = true) :
    ∃ c : Fin k, a (C c).var ≠ aStar (C c).var := by
  obtain ⟨c, hc⟩ := (evalClause_eq_true_iff C aStar).mp hs
  exact ⟨c, fun h => (evalClause_eq_false_iff C a).mp ha c (h.trans hc)⟩

/-- **One-step dominance, decreasing choice.**  If `a` falsifies `φ` and `aStar` satisfies it,
at least one of the `k` slot choices moves `a` strictly closer to `aStar`. -/
theorem schoningStep_dist_decreases (φ : KCNF k n) (a aStar : Assign n)
    (ha : evalKCNF φ a = false) (hs : evalKCNF φ aStar = true) :
    ∃ c₀ : Fin k, hammingDist (schoningStep φ a c₀) aStar + 1 = hammingDist a aStar := by
  obtain ⟨C, hmem, hfalse, hstep⟩ := schoningStep_of_unsat φ a ha
  obtain ⟨c₀, hc₀⟩ := exists_disagreeing_slot C a aStar hfalse
    ((evalKCNF_eq_true_iff φ aStar).mp hs C hmem)
  exact ⟨c₀, by rw [hstep c₀]; exact hammingDist_flipBit_of_ne a aStar _ hc₀⟩

/-- **One-step dominance, bounded drift.**  No slot choice moves `a` more than one step away from
any reference assignment. -/
theorem schoningStep_dist_le (φ : KCNF k n) (a b : Assign n) (c : Fin k) :
    hammingDist (schoningStep φ a c) b ≤ hammingDist a b + 1 := by
  unfold schoningStep
  cases pickUnsatClause φ a with
  | none => exact Nat.le_succ _
  | some C => exact hammingDist_update_le a b _ _

/-- On a falsifying assignment every slot choice changes the distance to any reference assignment
by exactly one. -/
theorem schoningStep_dist_pm (φ : KCNF k n) (a b : Assign n) (ha : evalKCNF φ a = false)
    (c : Fin k) :
    hammingDist (schoningStep φ a c) b + 1 = hammingDist a b ∨
      hammingDist (schoningStep φ a c) b = hammingDist a b + 1 := by
  obtain ⟨C, _, _, hstep⟩ := schoningStep_of_unsat φ a ha
  rw [hstep c]
  rcases hammingDist_flipBit_step a b (C c).var with h | h
  · exact Or.inl h.2
  · exact Or.inr h.2

/-- **One-step dominance, counting form.**  Among the `k` uniform slot choices at a falsifying
assignment, at least one strictly decreases the Hamming distance to a satisfying assignment (so
at most `k - 1` increase it). -/
theorem card_decreasing_choices_pos (φ : KCNF k n) (a aStar : Assign n)
    (ha : evalKCNF φ a = false) (hs : evalKCNF φ aStar = true) :
    1 ≤ (univ.filter fun c : Fin k =>
        hammingDist (schoningStep φ a c) aStar + 1 = hammingDist a aStar).card ∧
      (univ.filter fun c : Fin k =>
        hammingDist (schoningStep φ a c) aStar = hammingDist a aStar + 1).card ≤ k - 1 := by
  obtain ⟨c₀, hc₀⟩ := schoningStep_dist_decreases φ a aStar ha hs
  have hpos : 1 ≤ (univ.filter fun c : Fin k =>
      hammingDist (schoningStep φ a c) aStar + 1 = hammingDist a aStar).card :=
    Finset.card_pos.mpr ⟨c₀, by simp [hc₀]⟩
  refine ⟨hpos, ?_⟩
  have hdisj : Disjoint
      (univ.filter fun c : Fin k =>
        hammingDist (schoningStep φ a c) aStar + 1 = hammingDist a aStar)
      (univ.filter fun c : Fin k =>
        hammingDist (schoningStep φ a c) aStar = hammingDist a aStar + 1) := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hle := Finset.card_le_univ
    ((univ.filter fun c : Fin k =>
        hammingDist (schoningStep φ a c) aStar + 1 = hammingDist a aStar) ∪
      (univ.filter fun c : Fin k =>
        hammingDist (schoningStep φ a c) aStar = hammingDist a aStar + 1))
  rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at hle
  omega

/-- The number of choice sequences `w : Fin s → Fin k` along which Schöning's walk from the
initial assignment `a` finds a satisfying assignment within `s` steps. -/
def walkSuccCount (φ : KCNF k n) (s : ℕ) (a : Assign n) : ℕ :=
  hitCount (evalKCNF φ) (schoningStep φ) s a

/-- `walkSuccCount` is literally the size of the set of successful choice sequences. -/
theorem walkSuccCount_eq_card (φ : KCNF k n) (s : ℕ) (a : Assign n) :
    walkSuccCount φ s a =
      (univ.filter fun w : Fin s → Fin k => evalKCNF φ (schoningWalk φ s w a) = true).card :=
  rfl

/-- **Exact success count.**  The number of sample points
`(a₀, w) ∈ Assign n × (Fin s → Fin k)` (initial assignment and choice sequence) for which
Schöning's walk finds a satisfying assignment within `s` steps. -/
def schoningSuccessCount (φ : KCNF k n) (s : ℕ) : ℕ :=
  (univ.filter fun p : Assign n × (Fin s → Fin k) =>
    evalKCNF φ (schoningWalk φ s p.2 p.1) = true).card

/-- The sample space of one run of the walk has exactly `2 ^ n * k ^ s` points. -/
theorem card_sample_space (k n s : ℕ) :
    Fintype.card (Assign n × (Fin s → Fin k)) = 2 ^ n * k ^ s := by
  simp

/-- **Exact success probability** of one run of Schöning's walk with horizon `s`, under the
uniform distribution on initial assignments and choice sequences. -/
def schoningSuccessProb (φ : KCNF k n) (s : ℕ) : ℚ :=
  (schoningSuccessCount φ s : ℚ) / ((2 : ℚ) ^ n * (k : ℚ) ^ s)

/-- The success count splits as a sum over the initial assignment of the per-start counts. -/
theorem schoningSuccessCount_eq_sum (φ : KCNF k n) (s : ℕ) :
    schoningSuccessCount φ s = ∑ a : Assign n, walkSuccCount φ s a := by
  unfold schoningSuccessCount walkSuccCount hitCount tallyCount schoningWalk
  simp only [Finset.card_filter]
  rw [Fintype.sum_prod_type]

/-- The success count never exceeds the size `2 ^ n * k ^ s` of the sample space. -/
theorem schoningSuccessCount_le (φ : KCNF k n) (s : ℕ) :
    schoningSuccessCount φ s ≤ 2 ^ n * k ^ s := by
  have h := Finset.card_le_univ (univ.filter fun p : Assign n × (Fin s → Fin k) =>
    evalKCNF φ (schoningWalk φ s p.2 p.1) = true)
  rw [card_sample_space] at h
  exact h

/-- The success probability is nonnegative. -/
theorem schoningSuccessProb_nonneg (φ : KCNF k n) (s : ℕ) : 0 ≤ schoningSuccessProb φ s := by
  unfold schoningSuccessProb
  positivity

/-- The success probability is at most `1`. -/
theorem schoningSuccessProb_le_one (φ : KCNF k n) (s : ℕ) : schoningSuccessProb φ s ≤ 1 := by
  unfold schoningSuccessProb
  apply div_le_one_of_le₀
  · exact_mod_cast schoningSuccessCount_le φ s
  · positivity

/-- **Coupling for Schöning's walk.**  If `aStar` satisfies `φ` and the start `a` is within
Hamming distance `j` of `aStar`, then the walk succeeds within `s` steps along at least as many
choice sequences as the biased walk on `ℕ` with one way down and `k - 1` ways up reaches `0`
from `j`. -/
theorem lineCount_le_walkSuccCount (hk : 1 ≤ k) (φ : KCNF k n) (aStar : Assign n)
    (hs : evalKCNF φ aStar = true) (s j : ℕ) (a : Assign n) (hj : hammingDist a aStar ≤ j) :
    lineCount 0 (k - 1) s j ≤ walkSuccCount φ s a := by
  refine lineCount_le_hitCount (evalKCNF φ) (schoningStep φ) (fun a => hammingDist a aStar)
    0 (k - 1) ?_ ?_ ?_ s j a hj
  · rw [Fintype.card_fin]
    omega
  · intro b hb
    rw [(hammingDist_eq_zero_iff b aStar).mp hb]
    exact hs
  · intro b hb
    obtain ⟨c₀, hc₀⟩ := schoningStep_dist_decreases φ b aStar hb hs
    exact ⟨c₀, ∅, by simp, by simp, le_of_eq hc₀, by simp,
      fun c => schoningStep_dist_le φ b aStar c⟩

/-- **Path-count lower bound for Schöning's walk.**  From a start at Hamming distance at most `j`
from a satisfying assignment, at least `(j + 2r choose r) * (k - 1) ^ r` of the `k ^ (j + 2r)`
choice sequences of length `j + 2r` lead to a satisfying assignment. -/
theorem choose_mul_pow_le_walkSuccCount (hk : 1 ≤ k) (φ : KCNF k n) (aStar : Assign n)
    (hs : evalKCNF φ aStar = true) (j r : ℕ) (a : Assign n) (hj : hammingDist a aStar ≤ j) :
    (j + 2 * r).choose r * (k - 1) ^ r ≤ walkSuccCount φ (j + 2 * r) a :=
  (choose_mul_pow_le_lineCount (k - 1) (j + 2 * r) j r rfl).trans
    (lineCount_le_walkSuccCount hk φ aStar hs (j + 2 * r) j a hj)

end PNP.Schoning99KSatWalkCore
