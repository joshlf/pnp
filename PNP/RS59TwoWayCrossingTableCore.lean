/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Fintype.BigOperators
import PNP.RS59FiniteAutomataCore

/-!
# Shepherdson–Rabin–Scott Crossing-Function Construction (1959)

Formalizes the classic reduction of two-way deterministic finite automata to one-way
deterministic finite automata via finite right-boundary crossing tables, following:

- J. C. Shepherdson, *"The Reduction of Two-Way Automata to One-Way Automata"*
  (*IBM J. Res. Dev.* 3(2):198–200, April 1959, `doi:10.1147/rd.32.0198`), and
- M. O. Rabin and D. Scott, *"Finite Automata and Their Decision Problems"*
  (*IBM J. Res. Dev.* 3(2):114–125, April 1959, `doi:10.1147/rd.32.0114`, Section 4).

## Architecture

1. **Crossing tables (`CrossingTable Q := Option Q → Option Q`):** For any `TwoWayDFA M` and
   prefix `u`, `crossingTable M u` summarizes the entire observable behavior of `⊢ u`:
   - `none ↦ some q₁` iff `M` starting at `(M.start, 0)` eventually exits `⊢ u` to the right in
     state `q₁` (and `none` if it exits left or loops inside `⊢ u`);
   - `some q ↦ some q₂` iff `M` re-entering `⊢ u` at its rightmost cell in state `q` eventually
     exits `⊢ u` to the right in state `q₂` (and `none` if it exits left or loops inside `⊢ u`).
2. **Bounded bouncing transition (`bounce`, `advanceTable`):** Appending a single tape symbol `s`
   updates any crossing table `τ` purely finitely by evaluating at most `|Q|` bounces at the new
   rightmost cell, with pigeonhole proof (`bounceIter_pigeonhole`) showing no longer bounce
   chain can exit without repeating a state.
3. **Exact inductive compositionality (`crossingTable_append_char`):**
   `crossingTable M (u ++ [a]) = advanceTable M (crossingTable M u) (.sym a)`.
4. **Shepherdson–Rabin–Scott equivalence (`shepherdson_2dfa_to_1dfa`):**
   `(shepherdsonDFA M).accepts w ↔ M.accepts w`, with exact state-space cardinality
   `Fintype.card (CrossingTable Q) = (Fintype.card Q + 1) ^ (Fintype.card Q + 1)`.
-/

namespace PNP.RS59TwoWayCrossingTableCore

open PNP.RS59FiniteAutomataCore
open PNP.RS59FiniteAutomataCore.TwoWayDFA

/-! ## Section 1: Right-Boundary Crossing Tables -/

/-- Right-boundary crossing summary `τ : Option Q → Option Q` for a finite tape prefix:
`none` tracks the initial pass from `(M.start, 0)` and `some q` tracks re-entry from the right
in state `q`. -/
abbrev CrossingTable (Q : Type) := Option Q → Option Q

/-- Exact cardinality of the crossing-table state space: `(|Q| + 1)^{|Q| + 1}`. -/
theorem crossingTable_card (Q : Type) [Fintype Q] [DecidableEq Q] :
    Fintype.card (CrossingTable Q) = (Fintype.card Q + 1) ^ (Fintype.card Q + 1) := by
  simp [CrossingTable]

/-- Right-exit state of `M` on `tape` starting from `(q, pos)` within the exact configuration
ceiling `tape.length * |Q|`, or `none` if `M` exits left or loops inside `tape`. -/
def rightExitBounded {Q α : Type} [Fintype Q]
    (M : TwoWayDFA Q α) (tape : List (TapeSym α)) (q : Q) (pos : ℕ) : Option Q :=
  match M.runTape tape (tape.length * Fintype.card Q) q pos with
  | .exitRight qf => some qf
  | _ => none

/-- `rightExitBounded M tape q pos = some qf` iff `M` eventually exits `tape` to the right in
state `qf` (assuming `pos < tape.length`). -/
theorem rightExitBounded_eq_some_iff {Q α : Type} [Fintype Q]
    (M : TwoWayDFA Q α) (tape : List (TapeSym α)) {q qf : Q} {pos : ℕ}
    (hpos : pos < tape.length) :
    rightExitBounded M tape q pos = some qf ↔
      ∃ t, M.runTape tape t q pos = .exitRight qf := by
  rw [M.runTape_exitRight_iff_ceiling tape hpos]
  unfold rightExitBounded
  cases M.runTape tape (tape.length * Fintype.card Q) q pos <;> simp

/-- Base crossing table of the empty tape `[]` (before `⊢`): the initial pass immediately enters
cell `0` in `M.start`, while moving left off cell `0` exits left (`none`). -/
def emptyCrossingTable {Q α : Type} (M : TwoWayDFA Q α) : CrossingTable Q
  | none => some M.start
  | some _ => none

/-- Semantic crossing table of any finite tape prefix `tape : List (TapeSym α)`. -/
def tapeCrossingTable {Q α : Type} [Fintype Q]
    (M : TwoWayDFA Q α) (tape : List (TapeSym α)) : CrossingTable Q :=
  if tape.length = 0 then
    emptyCrossingTable M
  else
    fun x =>
      match x with
      | none => rightExitBounded M tape M.start 0
      | some q => rightExitBounded M tape q (tape.length - 1)

/-- Semantic crossing table `τ_M(u)` for the endmarked prefix tape `⊢ u`. -/
def crossingTable {Q α : Type} [Fintype Q]
    (M : TwoWayDFA Q α) (u : List α) : CrossingTable Q :=
  tapeCrossingTable M (prefixTape u)

/-- Empty-tape crossing table equals `emptyCrossingTable M`. -/
@[simp] theorem tapeCrossingTable_nil {Q α : Type} [Fintype Q] (M : TwoWayDFA Q α) :
    tapeCrossingTable M [] = emptyCrossingTable M := by
  simp [tapeCrossingTable]

/-- Characterization of `tapeCrossingTable M tape none` for nonempty tapes. -/
theorem tapeCrossingTable_none_iff {Q α : Type} [Fintype Q]
    (M : TwoWayDFA Q α) {tape : List (TapeSym α)} (hne : 0 < tape.length) (qf : Q) :
    tapeCrossingTable M tape none = some qf ↔
      ∃ t, M.runTape tape t M.start 0 = .exitRight qf := by
  have hne0 : tape.length ≠ 0 := Nat.ne_of_gt hne
  simp only [tapeCrossingTable, hne0, ↓reduceIte]
  exact rightExitBounded_eq_some_iff M tape hne

/-- Characterization of `tapeCrossingTable M tape (some q)` for nonempty tapes. -/
theorem tapeCrossingTable_some_iff {Q α : Type} [Fintype Q]
    (M : TwoWayDFA Q α) {tape : List (TapeSym α)} (hne : 0 < tape.length) (q qf : Q) :
    tapeCrossingTable M tape (some q) = some qf ↔
      ∃ t, M.runTape tape t q (tape.length - 1) = .exitRight qf := by
  have hne0 : tape.length ≠ 0 := Nat.ne_of_gt hne
  have hpos : tape.length - 1 < tape.length := Nat.sub_lt hne Nat.zero_lt_one
  simp only [tapeCrossingTable, hne0, ↓reduceIte]
  exact rightExitBounded_eq_some_iff M tape hpos

/-- Characterization of `crossingTable M u none`: first right exit from `(M.start, 0)` on `⊢ u`. -/
theorem crossingTable_none_iff {Q α : Type} [Fintype Q]
    (M : TwoWayDFA Q α) (u : List α) (qf : Q) :
    crossingTable M u none = some qf ↔
      ∃ t, M.runTape (prefixTape u) t M.start 0 = .exitRight qf :=
  tapeCrossingTable_none_iff M (by simp) qf

/-- Characterization of `crossingTable M u (some q)`: next right exit when re-entering `⊢ u` at
its rightmost cell `|u|` in state `q`. -/
theorem crossingTable_some_iff {Q α : Type} [Fintype Q]
    (M : TwoWayDFA Q α) (u : List α) (q qf : Q) :
    crossingTable M u (some q) = some qf ↔
      ∃ t, M.runTape (prefixTape u) t q u.length = .exitRight qf := by
  simpa [crossingTable, prefixTape_length] using
    tapeCrossingTable_some_iff M (tape := prefixTape u) (by simp) q qf

/-! ## Section 2: Prefix-Containment Lemmas for `tape ++ [s]` -/

section PrefixAppend

variable {Q α : Type}

/-- Single-step correspondence between `tape` and `tape ++ [s]` at any cell `pos < tape.length`. -/
theorem stepTape_append_lt (M : TwoWayDFA Q α) (tape : List (TapeSym α)) (s : TapeSym α)
    {q : Q} {pos : ℕ} (hpos : pos < tape.length) :
    match M.stepTape tape q pos with
    | .exitLeft q' => M.stepTape (tape ++ [s]) q pos = .exitLeft q'
    | .exitRight q' => M.stepTape (tape ++ [s]) q pos = .running q' tape.length
    | .running q' pos' => M.stepTape (tape ++ [s]) q pos = .running q' pos' := by
  have hpos' : pos < (tape ++ [s]).length := by simp; omega
  have hget : (tape ++ [s])[pos]'hpos' = tape[pos]'hpos := List.getElem_append_left hpos
  unfold stepTape
  simp only [hpos, hpos', ↓reduceDIte, hget]
  cases M.step q tape[pos] with
  | mk q' d =>
      cases d with
      | L =>
          by_cases h0 : pos = 0 <;> simp [h0]
      | R =>
          by_cases hlast : pos + 1 = tape.length
          · simp [hlast]
          · simp [hlast]; omega

/-- If `M` exits `tape` to the right in state `q₁` starting from `pos < tape.length`, then on
`tape ++ [s]` it reaches the new rightmost cell `(q₁, tape.length)` in some positive number of
steps `1 ≤ t₁ ≤ t`. -/
theorem runTape_append_of_exitRight (M : TwoWayDFA Q α) (tape : List (TapeSym α)) (s : TapeSym α) :
    ∀ {t : ℕ} {q q₁ : Q} {pos : ℕ},
      pos < tape.length →
      M.runTape tape t q pos = .exitRight q₁ →
      ∃ t₁, 1 ≤ t₁ ∧ t₁ ≤ t ∧ M.runTape (tape ++ [s]) t₁ q pos = .running q₁ tape.length
  | 0, _, _, _, _, h => by cases h
  | t + 1, q, q₁, pos, hpos, h => by
      simp only [runTape] at h
      have hst_corr := stepTape_append_lt M tape s (q := q) hpos
      cases hst : M.stepTape tape q pos with
      | exitLeft q' => rw [hst] at h; cases h
      | exitRight q' =>
          rw [hst] at h hst_corr
          cases h
          exact ⟨1, le_refl 1, Nat.succ_le_succ (Nat.zero_le t), by simp [runTape, hst_corr]⟩
      | running q' pos' =>
          rw [hst] at h hst_corr
          have hpos' : pos' < tape.length := M.stepTape_running_lt tape hst
          obtain ⟨t₁, h1, hle, hrun⟩ := runTape_append_of_exitRight M tape s hpos' h
          exact ⟨t₁ + 1, Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_succ hle,
            by simp [runTape, hst_corr, hrun]⟩

/-- Splitting lemma: if `M` starts inside `tape` (`pos < tape.length`) and exits `tape ++ [s]` to
the right in `t` steps in state `qf`, then it must first exit `tape` to the right at some step
`t₁ ≥ 1` in some state `q₁`, and then exit `tape ++ [s]` to the right from `(q₁, tape.length)` in
the remaining `t₂ = t - t₁ < t` steps. -/
theorem runTape_append_exitRight_splits (M : TwoWayDFA Q α) (tape : List (TapeSym α))
    (s : TapeSym α) :
    ∀ {t : ℕ} {q qf : Q} {pos : ℕ},
      pos < tape.length →
      M.runTape (tape ++ [s]) t q pos = .exitRight qf →
      ∃ t₁ t₂ q₁, 1 ≤ t₁ ∧ t₁ + t₂ = t ∧
        M.runTape tape t₁ q pos = .exitRight q₁ ∧
        M.runTape (tape ++ [s]) t₂ q₁ tape.length = .exitRight qf
  | 0, _, _, _, _, h => by cases h
  | t + 1, q, qf, pos, hpos, h => by
      simp only [runTape] at h
      have hst_corr := stepTape_append_lt M tape s (q := q) hpos
      cases hst : M.stepTape tape q pos with
      | exitLeft q' =>
          rw [hst] at hst_corr
          rw [hst_corr] at h; cases h
      | exitRight q' =>
          rw [hst] at hst_corr
          rw [hst_corr] at h
          exact ⟨1, t, q', le_refl 1, by omega, by simp [runTape, hst], h⟩
      | running q' pos' =>
          rw [hst] at hst_corr
          rw [hst_corr] at h
          have hpos' : pos' < tape.length := M.stepTape_running_lt tape hst
          obtain ⟨t₁, t₂, q₁, h1, hsum, hpref, hsuf⟩ :=
            runTape_append_exitRight_splits M tape s hpos' h
          exact ⟨t₁ + 1, t₂, q₁, Nat.succ_le_succ (Nat.zero_le _), by omega,
            by simp [runTape, hst, hpref], hsuf⟩

end PrefixAppend

/-! ## Section 3: Computable Finite Bouncing Loop & Pigeonhole Bound -/

/-- One atomic bounce step at the rightmost cell holding symbol `s` with left-prefix summary `τ`. -/
inductive BounceStep (Q : Type) where
  -- Head stepped right off the new rightmost cell in state `q`.
  | exit (q : Q)
  -- Head stepped left into the prefix and never returned (exited left or looped inside prefix).
  | stuck
  -- Head stepped left into the prefix and returned to the rightmost cell in state `q`.
  | cont (q : Q)
  deriving DecidableEq, Repr

/-- Evaluates one bounce step at the new rightmost cell holding `s` from state `q`. -/
def bounceStep {Q α : Type} (M : TwoWayDFA Q α) (τ : CrossingTable Q) (s : TapeSym α) (q : Q) :
    BounceStep Q :=
  match M.step q s with
  | (q', .R) => .exit q'
  | (q', .L) =>
      match τ (some q') with
      | none => .stuck
      | some q'' => .cont q''

/-- Iterates `bounceStep` for at most `k` visits to the new rightmost cell. -/
def bounceIter {Q α : Type} (M : TwoWayDFA Q α) (τ : CrossingTable Q) (s : TapeSym α) :
    ℕ → Q → Option Q
  | 0, _ => none
  | k + 1, q =>
      match bounceStep M τ s q with
      | .exit q' => some q'
      | .stuck => none
      | .cont q'' => bounceIter M τ s k q''

/-- State reached after `i` consecutive `.cont` bounces from `q`, or `none` if exiting/stuck
earlier. -/
def bounceState {Q α : Type} (M : TwoWayDFA Q α) (τ : CrossingTable Q) (s : TapeSym α) :
    ℕ → Q → Option Q
  | 0, q => some q
  | i + 1, q =>
      match bounceStep M τ s q with
      | .cont q'' => bounceState M τ s i q''
      | _ => none

/-- Bounded right-exit computation at a newly appended cell holding `s`, capped at `|Q|` visits. -/
def bounce {Q α : Type} [Fintype Q]
    (M : TwoWayDFA Q α) (τ : CrossingTable Q) (s : TapeSym α) (q : Q) : Option Q :=
  bounceIter M τ s (Fintype.card Q) q

/-- Purely finite computable transition updating a crossing table `τ` upon appending symbol `s`. -/
def advanceTable {Q α : Type} [Fintype Q]
    (M : TwoWayDFA Q α) (τ : CrossingTable Q) (s : TapeSym α) : CrossingTable Q
  | none => (τ none).bind (bounce M τ s)
  | some q => bounce M τ s q

section BounceLemmas

variable {Q α : Type}

/-- Once `bounceIter` exits in `k` visits, it exits in the same state for every larger bound
`k' ≥ k`. -/
theorem bounceIter_mono (M : TwoWayDFA Q α) (τ : CrossingTable Q) (s : TapeSym α) :
    ∀ {k k' : ℕ} {q qf : Q}, k ≤ k' →
      bounceIter M τ s k q = some qf → bounceIter M τ s k' q = some qf
  | 0, _, _, _, _, h => by cases h
  | k + 1, 0, _, _, hle, _ => by omega
  | k + 1, k' + 1, q, qf, hle, h => by
      simp only [bounceIter] at h ⊢
      cases hbs : bounceStep M τ s q with
      | exit q' => rw [hbs] at h; exact h
      | stuck => rw [hbs] at h; cases h
      | cont q'' =>
          rw [hbs] at h
          exact bounceIter_mono M τ s (Nat.le_of_succ_le_succ hle) h

/-- Composing `a` continuation bounces (`bounceState`) with `r` remaining visits (`bounceIter`). -/
theorem bounceIter_of_bounceState (M : TwoWayDFA Q α) (τ : CrossingTable Q) (s : TapeSym α) :
    ∀ {a r : ℕ} {q qa qf : Q},
      bounceState M τ s a q = some qa →
      bounceIter M τ s r qa = some qf →
      bounceIter M τ s (a + r) q = some qf
  | 0, r, q, qa, qf, hst, hit => by
      cases hst; simpa using hit
  | a + 1, r, q, qa, qf, hst, hit => by
      simp only [bounceState] at hst
      rw [Nat.succ_add]
      simp only [bounceIter]
      cases hbs : bounceStep M τ s q with
      | exit _ => rw [hbs] at hst; cases hst
      | stuck => rw [hbs] at hst; cases hst
      | cont q'' =>
          rw [hbs] at hst
          exact bounceIter_of_bounceState M τ s hst hit

/-- Along any exiting bounce chain of length `k`, every prefix of `i < k` steps that has not yet
exited stays in `.cont` and reaches a state `qi` that exits in `k - i` visits. -/
private theorem bounceState_of_no_early_exit (M : TwoWayDFA Q α) (τ : CrossingTable Q)
    (s : TapeSym α) :
    ∀ {i k : ℕ} {q qf : Q}, i < k →
      bounceIter M τ s k q = some qf →
      bounceIter M τ s i q ≠ some qf →
      ∃ qi, bounceState M τ s i q = some qi ∧ bounceIter M τ s (k - i) qi = some qf
  | 0, k, q, qf, _, hk, _ => ⟨q, rfl, by simpa using hk⟩
  | i + 1, 0, _, _, hlt, _, _ => by omega
  | i + 1, k + 1, q, qf, hlt, hk, hne => by
      simp only [bounceIter] at hk hne
      cases hbs : bounceStep M τ s q with
      | exit q' =>
          rw [hbs] at hk hne
          exact absurd hk hne
      | stuck => rw [hbs] at hk; cases hk
      | cont q'' =>
          rw [hbs] at hk hne
          obtain ⟨qi, hst, hrem⟩ :=
            bounceState_of_no_early_exit M τ s (Nat.lt_of_succ_lt_succ hlt) hk hne
          refine ⟨qi, ?_, ?_⟩
          · simp [bounceState, hbs, hst]
          · simpa [Nat.succ_sub_succ] using hrem

/-- **Bounce-Loop Pigeonhole Theorem:** `bounceIter` exits for some `k : ℕ` iff it exits within
`Fintype.card Q` visits (i.e., `bounce M τ s q = some qf`). -/
theorem bounce_eq_some_iff_exists [Fintype Q]
    (M : TwoWayDFA Q α) (τ : CrossingTable Q) (s : TapeSym α) (q qf : Q) :
    bounce M τ s q = some qf ↔ ∃ k, bounceIter M τ s k q = some qf := by
  classical
  constructor
  · intro h; exact ⟨Fintype.card Q, h⟩
  · intro hex
    set k := Nat.find hex
    have hk : bounceIter M τ s k q = some qf := Nat.find_spec hex
    by_cases hle : k ≤ Fintype.card Q
    · exact bounceIter_mono M τ s hle hk
    · exfalso
      have hcard : Fintype.card Q < Fintype.card (Fin k) := by
        rw [Fintype.card_fin]; omega
      have hst : ∀ i : Fin k,
          ∃ qi, bounceState M τ s i.val q = some qi ∧ bounceIter M τ s (k - i.val) qi = some qf :=
        fun i => bounceState_of_no_early_exit M τ s i.isLt hk (Nat.find_min hex i.isLt)
      choose f hf using hst
      obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
      have hpair : ∃ (a b : Fin k), a.val < b.val ∧ f a = f b := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · exact ⟨i, j, hlt, hfeq⟩
        · exact ⟨j, i, hgt, hfeq.symm⟩
      obtain ⟨a, b, hab, hfab⟩ := hpair
      have hshort : bounceIter M τ s (a.val + (k - b.val)) q = some qf := by
        have hfb := (hf b).2
        rw [← hfab] at hfb
        exact bounceIter_of_bounceState M τ s (hf a).1 hfb
      have hlt_k : a.val + (k - b.val) < k := by
        have hb : b.val < k := b.isLt
        omega
      exact Nat.find_min hex hlt_k hshort

end BounceLemmas

/-! ## Section 4: Exact Inductive Compositionality & Shepherdson Equivalence -/

section Compositionality

variable {Q α : Type} [Fintype Q]

/-- Soundness of `bounceIter`: every computed exit corresponds to a real right-exit execution on
`tape ++ [s]` starting from the rightmost cell `tape.length`. -/
private theorem bounceIter_sound (M : TwoWayDFA Q α) (tape : List (TapeSym α)) (s : TapeSym α) :
    ∀ {k : ℕ} {q qf : Q},
      bounceIter M (tapeCrossingTable M tape) s k q = some qf →
      ∃ t, M.runTape (tape ++ [s]) t q tape.length = .exitRight qf
  | 0, _, _, h => by cases h
  | k + 1, q, qf, h => by
      simp only [bounceIter, bounceStep] at h
      have hlen : tape.length < (tape ++ [s]).length := by simp
      have hget : (tape ++ [s])[tape.length]'hlen = s := by simp
      cases hms : M.step q s with
      | mk q' d =>
          rw [hms] at h
          cases d with
          | R =>
              cases h
              refine ⟨1, ?_⟩
              simp [runTape, stepTape, hget, hms]
          | L =>
              cases htab : tapeCrossingTable M tape (some q') with
              | none => simp only [htab] at h; cases h
              | some q'' =>
                  simp only [htab] at h
                  have hne : 0 < tape.length := by
                    by_contra h0
                    have hz : tape.length = 0 := by omega
                    have hnil : tape = [] := List.eq_nil_of_length_eq_zero hz
                    subst hnil
                    simp [tapeCrossingTable, emptyCrossingTable] at htab
                  have hpos : tape.length - 1 < tape.length := Nat.sub_lt hne Nat.zero_lt_one
                  obtain ⟨t₁, ht₁⟩ := (tapeCrossingTable_some_iff M hne q' q'').mp htab
                  obtain ⟨t₁', _, _, hreach⟩ := runTape_append_of_exitRight M tape s hpos ht₁
                  obtain ⟨t₂, ht₂⟩ := bounceIter_sound M tape s h
                  have hne0 : tape.length ≠ 0 := Nat.ne_of_gt hne
                  have hstep0 : M.stepTape (tape ++ [s]) q tape.length =
                      .running q' (tape.length - 1) := by
                    unfold stepTape
                    simp [hget, hms, hne0]
                  refine ⟨1 + (t₁' + t₂), ?_⟩
                  rw [Nat.add_comm 1 (t₁' + t₂)]
                  simp only [runTape, hstep0]
                  rw [M.runTape_add (tape ++ [s]) t₁' t₂ q' (tape.length - 1), hreach]
                  exact ht₂

/-- Completeness of `bounceIter`: every real right-exit execution on `tape ++ [s]` starting from
the rightmost cell `tape.length` is captured by `bounceIter` for some visit count `k`. -/
private theorem bounceIter_complete (M : TwoWayDFA Q α) (tape : List (TapeSym α)) (s : TapeSym α) :
    ∀ (t : ℕ) (q qf : Q),
      M.runTape (tape ++ [s]) t q tape.length = .exitRight qf →
      ∃ k, bounceIter M (tapeCrossingTable M tape) s k q = some qf := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
      intro q qf hrun
      cases t with
      | zero => cases hrun
      | succ t' =>
          have hlen : tape.length < (tape ++ [s]).length := by simp
          have hget : (tape ++ [s])[tape.length]'hlen = s := by simp
          simp only [runTape] at hrun
          cases hms : M.step q s with
          | mk q' d =>
              cases d with
              | R =>
                  have hstep : M.stepTape (tape ++ [s]) q tape.length = .exitRight q' := by
                    unfold stepTape; simp [hget, hms]
                  rw [hstep] at hrun; cases hrun
                  exact ⟨1, by simp [bounceIter, bounceStep, hms]⟩
              | L =>
                  by_cases h0 : tape.length = 0
                  · have hstep : M.stepTape (tape ++ [s]) q tape.length = .exitLeft q' := by
                      unfold stepTape; simp [hms, h0]
                    rw [hstep] at hrun; cases hrun
                  · have hne : 0 < tape.length := Nat.pos_of_ne_zero h0
                    have hpos : tape.length - 1 < tape.length := Nat.sub_lt hne Nat.zero_lt_one
                    have hstep : M.stepTape (tape ++ [s]) q tape.length =
                        .running q' (tape.length - 1) := by
                      unfold stepTape; simp [hget, hms, h0]
                    rw [hstep] at hrun
                    obtain ⟨t₁, t₂, q'', h1, hsum, hpref, hsuf⟩ :=
                      runTape_append_exitRight_splits M tape s hpos hrun
                    have htab : tapeCrossingTable M tape (some q') = some q'' :=
                      (tapeCrossingTable_some_iff M hne q' q'').mpr ⟨t₁, hpref⟩
                    have ht₂_lt : t₂ < t' + 1 := by omega
                    obtain ⟨k, hk⟩ := ih t₂ ht₂_lt q'' qf hsuf
                    exact ⟨k + 1, by simp [bounceIter, bounceStep, hms, htab, hk]⟩

/-- Exact semantic specification of `bounce` on `tapeCrossingTable M tape`. -/
theorem bounce_tapeCrossingTable_iff (M : TwoWayDFA Q α) (tape : List (TapeSym α))
    (s : TapeSym α) (q qf : Q) :
    bounce M (tapeCrossingTable M tape) s q = some qf ↔
      ∃ t, M.runTape (tape ++ [s]) t q tape.length = .exitRight qf := by
  rw [bounce_eq_some_iff_exists]
  exact ⟨fun ⟨_, hk⟩ => bounceIter_sound M tape s hk,
    fun ⟨t, ht⟩ => bounceIter_complete M tape s t q qf ht⟩

/-- **Unified Crossing-Table Extension Theorem:** appending any tape symbol `s` to any tape prefix
`tape` updates `tapeCrossingTable M tape` via the purely finite function `advanceTable`. -/
theorem tapeCrossingTable_append_singleton (M : TwoWayDFA Q α)
    (tape : List (TapeSym α)) (s : TapeSym α) :
    tapeCrossingTable M (tape ++ [s]) = advanceTable M (tapeCrossingTable M tape) s := by
  funext x
  have hne' : 0 < (tape ++ [s]).length := by simp
  cases x with
  | some q =>
      apply Option.ext
      intro qf
      rw [tapeCrossingTable_some_iff M hne' q qf]
      have hlen : (tape ++ [s]).length - 1 = tape.length := by simp
      rw [hlen]
      exact (bounce_tapeCrossingTable_iff M tape s q qf).symm
  | none =>
      apply Option.ext
      intro qf
      rw [tapeCrossingTable_none_iff M hne' qf]
      simp only [advanceTable, Option.bind_eq_some_iff]
      cases tape with
      | nil =>
          simp only [tapeCrossingTable_nil, emptyCrossingTable, Option.some.injEq,
            exists_eq_left']
          simpa using (bounce_tapeCrossingTable_iff M [] s M.start qf).symm
      | cons s₀ rest =>
          have hne : 0 < (s₀ :: rest).length := by simp
          constructor
          · rintro ⟨t, ht⟩
            obtain ⟨t₁, t₂, q₁, _, _, hpref, hsuf⟩ :=
              runTape_append_exitRight_splits M (s₀ :: rest) s hne ht
            exact ⟨q₁, (tapeCrossingTable_none_iff M hne q₁).mpr ⟨t₁, hpref⟩,
              (bounce_tapeCrossingTable_iff M (s₀ :: rest) s q₁ qf).mpr ⟨t₂, hsuf⟩⟩
          · rintro ⟨q₁, htab, hb⟩
            obtain ⟨t₁, ht₁⟩ := (tapeCrossingTable_none_iff M hne q₁).mp htab
            obtain ⟨t₁', _, _, hreach⟩ := runTape_append_of_exitRight M (s₀ :: rest) s hne ht₁
            obtain ⟨t₂, ht₂⟩ := (bounce_tapeCrossingTable_iff M (s₀ :: rest) s q₁ qf).mp hb
            refine ⟨t₁' + t₂, ?_⟩
            rw [M.runTape_add ((s₀ :: rest) ++ [s]) t₁' t₂ M.start 0, hreach]
            exact ht₂

/-- Initial crossing table for the empty input word `u = []` (`⊢` alone). -/
def initCrossingTable (M : TwoWayDFA Q α) : CrossingTable Q :=
  advanceTable M (emptyCrossingTable M) .leftEnd

/-- `crossingTable M []` equals `initCrossingTable M`. -/
theorem crossingTable_nil (M : TwoWayDFA Q α) :
    crossingTable M [] = initCrossingTable M := by
  have h : prefixTape ([] : List α) = [] ++ [.leftEnd] := rfl
  unfold crossingTable initCrossingTable
  rw [h, tapeCrossingTable_append_singleton, tapeCrossingTable_nil]

/-- **Inductive Compositionality (`crossingTable_append_char`):**
`τ_M(u ++ [a])` is computed purely finitely from `τ_M(u)` and `a` via `advanceTable`. -/
theorem crossingTable_append_char (M : TwoWayDFA Q α) (u : List α) (a : α) :
    crossingTable M (u ++ [a]) = advanceTable M (crossingTable M u) (.sym a) := by
  unfold crossingTable
  rw [prefixTape_append_singleton, tapeCrossingTable_append_singleton]

/-- **Shepherdson–Rabin–Scott One-Way Equivalent DFA (`shepherdsonDFA`):**
Simulates any `TwoWayDFA Q α` in a single left-to-right pass over `w` using state space
`CrossingTable Q` of exact size `(|Q| + 1)^{|Q| + 1}`. -/
def shepherdsonDFA (M : TwoWayDFA Q α) : RS59DFA (CrossingTable Q) α where
  start := initCrossingTable M
  step := fun τ a => advanceTable M τ (.sym a)
  accept := fun τ =>
    match advanceTable M τ .rightEnd none with
    | some qf => M.accept qf
    | none => false

/-- Running `shepherdsonDFA M` from `crossingTable M u` on suffix `v` computes
`crossingTable M (u ++ v)`. -/
theorem shepherdsonDFA_evalFrom (M : TwoWayDFA Q α) (u v : List α) :
    (shepherdsonDFA M).evalFrom (crossingTable M u) v = crossingTable M (u ++ v) := by
  induction v generalizing u with
  | nil => simp
  | cons a v ih =>
      rw [RS59DFA.evalFrom_cons]
      change (shepherdsonDFA M).evalFrom (advanceTable M (crossingTable M u) (.sym a)) v = _
      rw [← crossingTable_append_char M u a, ih (u ++ [a])]
      simp [List.append_assoc]

/-- Running `shepherdsonDFA M` from start on `w` computes `crossingTable M w`. -/
theorem shepherdsonDFA_eval (M : TwoWayDFA Q α) (w : List α) :
    (shepherdsonDFA M).eval w = crossingTable M w := by
  unfold RS59DFA.eval
  change (shepherdsonDFA M).evalFrom (initCrossingTable M) w = _
  rw [← crossingTable_nil M, shepherdsonDFA_evalFrom M [] w]
  simp

/-- **Shepherdson–Rabin–Scott Two-Way-to-One-Way Equivalence (`shepherdson_2dfa_to_1dfa`):**
`shepherdsonDFA M` accepts `w` if and only if the two-way automaton `M` accepts `w`. -/
theorem shepherdson_2dfa_to_1dfa (M : TwoWayDFA Q α) (w : List α) :
    (shepherdsonDFA M).accepts w ↔ M.accepts w := by
  unfold RS59DFA.accepts TwoWayDFA.accepts
  rw [shepherdsonDFA_eval M w]
  have hfull : advanceTable M (crossingTable M w) .rightEnd = tapeCrossingTable M (fullTape w) := by
    unfold fullTape crossingTable
    exact (tapeCrossingTable_append_singleton M (prefixTape w) .rightEnd).symm
  change (match advanceTable M (crossingTable M w) .rightEnd none with
    | some qf => M.accept qf
    | none => false) = true ↔ _
  rw [hfull]
  have hne : 0 < (fullTape w).length := by simp
  constructor
  · intro h
    cases htab : tapeCrossingTable M (fullTape w) none with
    | none => rw [htab] at h; cases h
    | some qf =>
        rw [htab] at h
        obtain ⟨t, ht⟩ := (tapeCrossingTable_none_iff M hne qf).mp htab
        exact ⟨t, qf, ht, h⟩
  · rintro ⟨t, qf, ht, hacc⟩
    have htab : tapeCrossingTable M (fullTape w) none = some qf :=
      (tapeCrossingTable_none_iff M hne qf).mpr ⟨t, ht⟩
    rw [htab]
    exact hacc

/-- State-count bound of the Shepherdson–Rabin–Scott determinization:
exactly `(|Q| + 1)^{|Q| + 1}` states. -/
theorem shepherdsonDFA_card_eq [DecidableEq Q] :
    Fintype.card (CrossingTable Q) = (Fintype.card Q + 1) ^ (Fintype.card Q + 1) :=
  crossingTable_card Q

/-- Upper-bound form `Fintype.card (CrossingTable Q) ≤ (Fintype.card Q + 1) ^ (Fintype.card Q + 1)`. -/
theorem shepherdsonDFA_card_le [DecidableEq Q] :
    Fintype.card (CrossingTable Q) ≤ (Fintype.card Q + 1) ^ (Fintype.card Q + 1) :=
  le_of_eq (crossingTable_card Q)

end Compositionality

end PNP.RS59TwoWayCrossingTableCore
