/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Computability.Language
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.RS59FiniteAutomataCore
import PNP.RS59TwoWayCrossingTableCore

/-!
# Two-Way One-Counter Nets Core (`AlmagorCY25`)

Formalizes the foundational model, execution semantics, structural pumping/shortening lemmas,
two-way finite automata equivalence bridges, and concrete examples for Two-Way One-Counter Nets
(`2-OCN`, deterministic `2-DOCN`, and sweeping `2-OCN`), following:

- Shaull Almagor, Michaël Cadilhac, and Asaf Yeshurun, *"Two-Way One-Counter Nets Revisited"*,
  in *33rd EACSL Annual Conference on Computer Science Logic (CSL 2025)*, *LIPIcs* 326:19,
  pp. 19:1–19:25 (`10.4230/LIPIcs.CSL.2025.19`, `arXiv:2410.22845v2`).

## Contents

1. **Two-Way One-Counter Nets (`TwoWayOCN`):**
   - Endmarked tape `⊢ w ⊣` (`RS59FiniteAutomataCore.TwoWayDFA.fullTape`) over `TapeSym α`
     with non-negative counter semantics (`OCNCfg Q`), `IsWellFormed` endmarker direction
     invariant, `IsDeterministic` (`2-DOCN`), and `IsSweeping` (reversals only at `⊢` or `⊣`).
   - Unified acceptance upon reaching `qacc` (`accepts`), halting runs after `qacc`, upward counter
     monotonicity (`steps_shiftCounter`), and executable deterministic trace equivalence
     (`detStep`, `steps_iff_detRun`).
2. **Cycle Shortening, Positive-Cycle Pumping & `2-NFA` Bridge:**
   - Cutting non-positive `(q, p)` cycles (`steps_cut_nonpos_cycle`), extracting a strictly
     positive `(q, p)` cycle inside the first `(|w| + 2) · |Q|` steps of any minimal accepting
     run exceeding `(|w| + 2) · |Q|` (`minimal_accept_dichotomy`), shortening arbitrary `2-NFA`
     runs to `≤ (|w| + 2) · |Q|` (`twoNFASteps_short`), and pumping any positive cycle to survive
     arbitrary `2-NFA` suffixes (`accepts_of_pos_cycle_and_twoNFA`).
3. **`TwoWayDFA` / Shepherdson Crossing-Table Bridge:**
   - Embedding any `TwoWayDFA` (`RS59FiniteAutomataCore`) into a counter-free `2-DOCN`
     (`twoWayDFAToTwoWayOCN_accepts`) and linking to `RS59TwoWayCrossingTableCore.shepherdsonDFA`.
4. **Canonical Examples (`Examples 1 & 2`):**
   - `ex1_anbn_in_2DOCN`: explicit sweeping `2-DOCN` counter-reset recognizer for `{a^n b^n}`.
   - `ex2_in_2OCN`: explicit `2-OCN` guessing-and-verifying recognizer for
     `{a^{n₁} # ... # a^{nₖ} # | k ≥ 2 ∧ ∃ i > 1, n₁ = nᵢ}`.
-/

set_option autoImplicit false

namespace PNP.AlmagorCY25TwoWayOneCounterNetsCore

open PNP.RS59FiniteAutomataCore
open PNP.RS59FiniteAutomataCore.TwoWayDFA
open PNP.RS59TwoWayCrossingTableCore

/-! ## Section 1: Two-Way One-Counter Net Definitions and Endmarked Semantics -/

/-- Integer head displacement corresponding to a `Dir` move (`-1` for `L`, `+1` for `R`). -/
def dirDelta : Dir → ℤ
  | .L => -1
  | .R => 1

/-- Moves tape head position `pos` on a tape of length `len` in direction `d`, returning
`none` if stepping out of bounds (`0` going left or `≥ len` after moving). -/
def movePos (len pos : ℕ) (d : Dir) : Option ℕ :=
  match d with
  | .L => if pos = 0 then none else if pos - 1 < len then some (pos - 1) else none
  | .R => if pos + 1 < len then some (pos + 1) else none

/-- Any position produced by `movePos len pos d` is strictly less than `len`. -/
theorem movePos_lt {len pos pos' : ℕ} {d : Dir} (h : movePos len pos d = some pos') :
    pos' < len := by
  cases d with
  | L =>
      simp only [movePos] at h
      rcases eq_or_ne pos 0 with rfl | hz
      · simp at h
      · by_cases hlt : pos - 1 < len
        · simp only [hz, hlt, ↓reduceIte, Option.some.injEq] at h
          rw [← h]; exact hlt
        · simp [hz, hlt] at h
  | R =>
      simp only [movePos] at h
      by_cases hlt : pos + 1 < len
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at h
        rw [← h]; exact hlt
      · simp [hlt] at h

/-- If `0 < pos` and `pos - 1 < len`, moving left produces `some (pos - 1)`. -/
@[simp] theorem movePos_L_of_pos {len pos : ℕ} (hpos : 0 < pos) (hlt : pos - 1 < len) :
    movePos len pos .L = some (pos - 1) := by
  have hne : pos ≠ 0 := Nat.ne_of_gt hpos
  simp [movePos, hne, hlt]

/-- Moving left from `0` yields `none`. -/
@[simp] theorem movePos_L_zero (len : ℕ) : movePos len 0 .L = none := by
  simp [movePos]

/-- If `pos + 1 < len`, moving right produces `some (pos + 1)`. -/
@[simp] theorem movePos_R_of_lt {len pos : ℕ} (hlt : pos + 1 < len) :
    movePos len pos .R = some (pos + 1) := by
  simp [movePos, hlt]

/-- Shifting `pos` and `len` together by `k` commutes with `movePos` when `0 < pos`. -/
theorem movePos_add_shift {len pos k : ℕ} {d : Dir} (hk : 0 < pos) :
    movePos (len + k) (pos + k) d = (movePos len pos d).map (· + k) := by
  cases d with
  | L =>
      have hp0 : pos ≠ 0 := by omega
      have hpk0 : pos + k ≠ 0 := by omega
      by_cases hlt : pos - 1 < len
      · have hlt' : (pos + k) - 1 < len + k := by omega
        simp [movePos, hp0, hlt, hlt']
        omega
      · have hge' : ¬ (pos + k) - 1 < len + k := by omega
        simp [movePos, hp0, hlt, hge']
  | R =>
      by_cases hlt : pos + 1 < len
      · have hlt' : (pos + k) + 1 < len + k := by omega
        simp [movePos, hlt, hlt']
        omega
      · have hge' : ¬ (pos + k) + 1 < len + k := by omega
        simp [movePos, hlt, hge']

/-- Reading `.leftEnd` on `fullTape w` holds iff `pos = 0`. -/
theorem fullTape_getElem_leftEnd_iff {α : Type} (w : List α) {pos : ℕ}
    (hp : pos < (fullTape w).length) :
    (fullTape w)[pos]'hp = .leftEnd ↔ pos = 0 := by
  simp only [fullTape, prefixTape] at hp ⊢
  have hlt : pos < w.length + 2 := by simpa using hp
  cases pos with
  | zero => simp
  | succ k =>
      constructor
      · intro h
        have hk : k < w.length + 1 := by omega
        rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hkw | hkw
        · rw [List.getElem_append_left (by simp [hkw])] at h; simp at h
        · subst hkw; rw [List.getElem_append_right (by simp)] at h; simp at h
      · intro h; cases h

/-- Reading `.rightEnd` on `fullTape w` holds iff `pos + 1 = (fullTape w).length`. -/
theorem fullTape_getElem_rightEnd_iff {α : Type} (w : List α) {pos : ℕ}
    (hp : pos < (fullTape w).length) :
    (fullTape w)[pos]'hp = .rightEnd ↔ pos + 1 = (fullTape w).length := by
  simp only [fullTape, prefixTape] at hp ⊢
  have hlt : pos < w.length + 2 := by simpa using hp
  rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hlt) with hkw | hkw
  · constructor
    · intro h
      cases pos with
      | zero => simp at h
      | succ k =>
          have hk : k < w.length := by omega
          rw [List.getElem_append_left (by simp [hk])] at h
          simp at h
    · intro h
      simp only [List.length_append, List.length_cons, List.length_map, List.length_nil] at h
      omega
  · constructor
    · intro _; simp [hkw]
    · intro _
      subst hkw
      rw [List.getElem_append_right (by simp)]
      simp

/-- A Two-Way One-Counter Net (`2-OCN`) over state space `Q` and input alphabet `α`.
Transitions `(q, σ, e, d, q')` read symbol `σ ∈ TapeSym α` in state `q`, add integer effect
`e : ℤ` to the non-negative counter, move the tape head in direction `d`, and enter `q'`. -/
structure TwoWayOCN (Q α : Type) where
  -- Initial control state (entered at `⊢` with counter `0`).
  qinit : Q
  -- Accepting control state (runs halt upon entering `qacc`).
  qacc : Q
  -- Finite list of transitions `(q, σ, e, d, q')`.
  trans : List (Q × TapeSym α × ℤ × Dir × Q)

/-- An instantaneous configuration `(q, cnt, pos)` of a `2-OCN`. -/
structure OCNCfg (Q : Type) where
  -- Current control state.
  q : Q
  -- Non-negative counter value.
  cnt : ℕ
  -- Current head position on `fullTape w`.
  pos : ℕ
  deriving DecidableEq, Repr

namespace TwoWayOCN

variable {Q α : Type}

/-- Endmarker well-formedness: transitions on `⊢` (`.leftEnd`) move right (`.R`) and transitions
on `⊣` (`.rightEnd`) move left (`.L`). -/
def IsWellFormed (A : TwoWayOCN Q α) : Prop :=
  ∀ q σ e d q', (q, σ, e, d, q') ∈ A.trans →
    (σ = .leftEnd → d = .R) ∧ (σ = .rightEnd → d = .L)

/-- Determinism predicate (`2-DOCN`): for every `(q, σ)` pair, there is at most one outgoing
transition `(e, d, q')`. -/
def IsDeterministic (A : TwoWayOCN Q α) : Prop :=
  ∀ q σ e₁ d₁ q₁ e₂ d₂ q₂,
    (q, σ, e₁, d₁, q₁) ∈ A.trans → (q, σ, e₂, d₂, q₂) ∈ A.trans →
    (e₁, d₁, q₁) = (e₂, d₂, q₂)

/-- Single-step transition relation on `tape`. Runs do not continue out of `A.qacc`, and the
resulting counter value must remain non-negative (`(c₁.cnt : ℤ) + e = c₂.cnt`). -/
def Step (A : TwoWayOCN Q α) (tape : List (TapeSym α)) (c₁ c₂ : OCNCfg Q) : Prop :=
  c₁.q ≠ A.qacc ∧
    ∃ (hp : c₁.pos < tape.length) (e : ℤ) (d : Dir),
      (c₁.q, tape[c₁.pos]'hp, e, d, c₂.q) ∈ A.trans ∧
      (c₁.cnt : ℤ) + e = (c₂.cnt : ℤ) ∧
      movePos tape.length c₁.pos d = some c₂.pos

/-- Every `Step` keeps the source head position within `tape.length`. -/
theorem step_src_pos_lt {A : TwoWayOCN Q α} {tape : List (TapeSym α)} {c₁ c₂ : OCNCfg Q}
    (h : A.Step tape c₁ c₂) : c₁.pos < tape.length := by
  rcases h with ⟨_, hp, _⟩
  exact hp

/-- Every `Step` keeps the target head position within `tape.length`. -/
theorem step_pos_lt {A : TwoWayOCN Q α} {tape : List (TapeSym α)} {c₁ c₂ : OCNCfg Q}
    (h : A.Step tape c₁ c₂) : c₂.pos < tape.length := by
  rcases h with ⟨_, _, _, _, _, _, hmv⟩
  exact movePos_lt hmv

/-- Every `Step` shifts the head position by `±1`. -/
theorem step_pos_adj {A : TwoWayOCN Q α} {tape : List (TapeSym α)} {c₁ c₂ : OCNCfg Q}
    (h : A.Step tape c₁ c₂) : c₂.pos = c₁.pos + 1 ∨ c₁.pos = c₂.pos + 1 := by
  rcases h with ⟨_, _, _, d, _, _, hmv⟩
  cases d with
  | L =>
      simp only [movePos] at hmv
      rcases eq_or_ne c₁.pos 0 with hz | hz
      · simp [hz] at hmv
      · by_cases hlt : c₁.pos - 1 < tape.length
        · simp only [hz, hlt, ↓reduceIte, Option.some.injEq] at hmv
          right; omega
        · simp [hz, hlt] at hmv
  | R =>
      simp only [movePos] at hmv
      by_cases hlt : c₁.pos + 1 < tape.length
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at hmv
        left; exact hmv.symm
      · simp [hlt] at hmv

/-- Exact `n`-step run relation `Steps A tape n c₁ c₂`. -/
inductive Steps (A : TwoWayOCN Q α) (tape : List (TapeSym α)) :
    ℕ → OCNCfg Q → OCNCfg Q → Prop
  | refl (c : OCNCfg Q) : Steps A tape 0 c c
  | step {n : ℕ} {c₁ c₂ c₃ : OCNCfg Q} :
      A.Step tape c₁ c₂ → Steps A tape n c₂ c₃ → Steps A tape (n + 1) c₁ c₃

/-- Every `Steps` run from `c₁.pos < tape.length` keeps `c₂.pos < tape.length`. -/
theorem steps_pos_lt {A : TwoWayOCN Q α} {tape : List (TapeSym α)}
    {n : ℕ} {c₁ c₂ : OCNCfg Q} (hp : c₁.pos < tape.length) (h : A.Steps tape n c₁ c₂) :
    c₂.pos < tape.length := by
  induction h with
  | refl _ => exact hp
  | step hs _ ih => exact ih (step_pos_lt hs)

/-- Transitivity of `Steps`: concatenating an `m`-step and an `n`-step run yields an
`(m + n)`-step run. -/
theorem steps_trans {A : TwoWayOCN Q α} {tape : List (TapeSym α)}
    {m n : ℕ} {c₁ c₂ c₃ : OCNCfg Q}
    (h₁ : A.Steps tape m c₁ c₂) (h₂ : A.Steps tape n c₂ c₃) :
    A.Steps tape (m + n) c₁ c₃ := by
  induction h₁ with
  | refl _ => simpa using h₂
  | step hs _ ih =>
      rw [Nat.add_right_comm]
      exact Steps.step hs (ih h₂)

/-- Snoc rule for `Steps`: appending a single step at the end. -/
theorem steps_snoc {A : TwoWayOCN Q α} {tape : List (TapeSym α)}
    {n : ℕ} {c₁ c₂ c₃ : OCNCfg Q}
    (h₁ : A.Steps tape n c₁ c₂) (hs : A.Step tape c₂ c₃) :
    A.Steps tape (n + 1) c₁ c₃ :=
  steps_trans h₁ (Steps.step hs (Steps.refl c₃))

/-- Splitting an `(m + n)`-step `Steps` run at step `m`. -/
theorem steps_split {A : TwoWayOCN Q α} {tape : List (TapeSym α)} :
    ∀ {m n : ℕ} {c₁ c₃ : OCNCfg Q},
      A.Steps tape (m + n) c₁ c₃ →
      ∃ c₂, A.Steps tape m c₁ c₂ ∧ A.Steps tape n c₂ c₃
  | 0, n, c₁, c₃, h => ⟨c₁, Steps.refl c₁, by simpa using h⟩
  | m + 1, n, c₁, c₃, h => by
      rw [Nat.add_right_comm] at h
      cases h with
      | step hs hrest =>
          obtain ⟨c₂, h₁, h₂⟩ := steps_split hrest
          exact ⟨c₂, Steps.step hs h₁, h₂⟩

/-- Every step index `k ≤ n` along a `Steps` run yields a decomposition at intermediate
configuration `ck`. -/
theorem steps_mid_of_le {A : TwoWayOCN Q α} {tape : List (TapeSym α)}
    {n k : ℕ} {c₁ c₂ : OCNCfg Q} (hk : k ≤ n) (h : A.Steps tape n c₁ c₂) :
    ∃ ck, A.Steps tape k c₁ ck ∧ A.Steps tape (n - k) ck c₂ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨ck, h₁, h₂⟩ := steps_split h
  exact ⟨ck, h₁, by simpa [Nat.add_sub_cancel_left] using h₂⟩

/-- Extracts an explicit configuration sequence `seq : ℕ → OCNCfg Q` witnessing an `n`-step run. -/
theorem steps_to_seq {A : TwoWayOCN Q α} {tape : List (TapeSym α)} :
    ∀ {n : ℕ} {c₁ c₂ : OCNCfg Q}, A.Steps tape n c₁ c₂ →
      ∃ seq : ℕ → OCNCfg Q, seq 0 = c₁ ∧ seq n = c₂ ∧
        ∀ t < n, A.Step tape (seq t) (seq (t + 1))
  | 0, c₁, c₂, h => by
      cases h
      exact ⟨fun _ => c₁, rfl, rfl, fun t ht => by omega⟩
  | n + 1, c₁, c₃, .step hs hrest => by
      obtain ⟨seq', h0, hn, hstep⟩ := steps_to_seq hrest
      refine ⟨fun t => match t with | 0 => c₁ | t' + 1 => seq' t', rfl, hn, ?_⟩
      intro t ht
      cases t with
      | zero => simpa [h0] using hs
      | succ t' => exact hstep t' (Nat.lt_of_succ_lt_succ ht)

/-- Reconstructs a `Steps` run between any two indices `j ≤ k ≤ n` of a valid configuration
sequence `seq`. -/
theorem steps_of_seq {A : TwoWayOCN Q α} {tape : List (TapeSym α)}
    {n : ℕ} (seq : ℕ → OCNCfg Q) (hstep : ∀ t < n, A.Step tape (seq t) (seq (t + 1))) :
    ∀ {j k : ℕ}, j ≤ k → k ≤ n → A.Steps tape (k - j) (seq j) (seq k) := by
  intro j k hjk hkn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  clear hjk
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => exact Steps.refl (seq j)
  | succ d ih =>
      have hd : j + d ≤ n := by omega
      have hst : A.Step tape (seq (j + d)) (seq (j + d + 1)) := hstep (j + d) (by omega)
      exact steps_snoc (ih hd) hst

/-- Acceptance predicate on `⊢ w ⊣`: `A` starts at `(A.qinit, 0, 0)` and reaches `A.qacc` in
finitely many steps. -/
def accepts (A : TwoWayOCN Q α) (w : List α) : Prop :=
  ∃ n c_end, A.Steps (fullTape w) n ⟨A.qinit, 0, 0⟩ c_end ∧ c_end.q = A.qacc

/-- Language recognized by `2-OCN` `A`. -/
def language (A : TwoWayOCN Q α) : Language α :=
  {w | A.accepts w}

/-- Upward counter monotonicity for single `Step`: increasing both endpoints by `δ` preserves
`Step`. -/
theorem step_shiftCounter {A : TwoWayOCN Q α} {tape : List (TapeSym α)} {c₁ c₂ : OCNCfg Q}
    (h : A.Step tape c₁ c₂) (δ : ℕ) :
    A.Step tape ⟨c₁.q, c₁.cnt + δ, c₁.pos⟩ ⟨c₂.q, c₂.cnt + δ, c₂.pos⟩ := by
  rcases h with ⟨hacc, hp, e, d, htr, he, hmv⟩
  refine ⟨hacc, hp, e, d, htr, ?_, hmv⟩
  dsimp only
  omega

/-- Upward counter monotonicity for `Steps`: shifting all counter values by `δ : ℕ` preserves
valid runs. -/
theorem steps_shiftCounter {A : TwoWayOCN Q α} {tape : List (TapeSym α)}
    {n : ℕ} {c₁ c₂ : OCNCfg Q} (h : A.Steps tape n c₁ c₂) (δ : ℕ) :
    A.Steps tape n ⟨c₁.q, c₁.cnt + δ, c₁.pos⟩ ⟨c₂.q, c₂.cnt + δ, c₂.pos⟩ := by
  induction h with
  | refl c => exact Steps.refl ⟨c.q, c.cnt + δ, c.pos⟩
  | step hs _ ih => exact Steps.step (step_shiftCounter hs δ) ih

/-- Tape invariance of `Step` when two tapes agree at `c₁.pos` and have the same length. -/
theorem step_congr_tape {A : TwoWayOCN Q α} {t₁ t₂ : List (TapeSym α)}
    {c₁ c₂ : OCNCfg Q} (hlen : t₁.length = t₂.length)
    (hsym : ∀ hp : c₁.pos < t₁.length, t₁[c₁.pos]'hp = t₂[c₁.pos]'(hlen ▸ hp))
    (h : A.Step t₁ c₁ c₂) : A.Step t₂ c₁ c₂ := by
  rcases h with ⟨hacc, hp, e, d, htr, he, hmv⟩
  refine ⟨hacc, hlen ▸ hp, e, d, ?_, he, hlen ▸ hmv⟩
  rwa [← hsym hp]

/-- Maximal positive counter increment across all transitions of `A`. -/
def maxPosEffect (A : TwoWayOCN Q α) : ℕ :=
  A.trans.foldl (fun acc t => max acc t.2.2.1.toNat) 0

/-- Maximal negative counter decrement magnitude across all transitions of `A`. -/
def maxNegEffect (A : TwoWayOCN Q α) : ℕ :=
  A.trans.foldl (fun acc t => max acc (-t.2.2.1).toNat) 0

private theorem foldl_max_ge_init {β : Type} (l : List β) (f : β → ℕ) (init : ℕ) :
    init ≤ l.foldl (fun acc x => max acc (f x)) init := by
  induction l generalizing init with
  | nil => exact le_rfl
  | cons x xs ih =>
      exact le_trans (le_max_left init (f x)) (ih (max init (f x)))

private theorem foldl_max_mem {β : Type} {l : List β} {f : β → ℕ} {init : ℕ} {x : β}
    (hx : x ∈ l) : f x ≤ l.foldl (fun acc y => max acc (f y)) init := by
  induction l generalizing init with
  | nil => cases hx
  | cons y ys ih =>
      rcases List.mem_cons.mp hx with rfl | hys
      · exact le_trans (le_max_right init (f x)) (foldl_max_ge_init ys f (max init (f x)))
      · exact ih (init := max init (f y)) hys

/-- Every transition increment `e` is bounded above by `A.maxPosEffect`. -/
theorem effect_le_maxPosEffect {A : TwoWayOCN Q α} {q q' : Q} {σ : TapeSym α} {e : ℤ} {d : Dir}
    (ht : (q, σ, e, d, q') ∈ A.trans) : e ≤ (A.maxPosEffect : ℤ) := by
  have h1 : e.toNat ≤ A.maxPosEffect :=
    foldl_max_mem (f := fun t : Q × TapeSym α × ℤ × Dir × Q => t.2.2.1.toNat) ht
  have h2 : e ≤ (e.toNat : ℤ) := Int.self_le_toNat e
  omega

/-- Every transition decrement `-e` is bounded above by `A.maxNegEffect`. -/
theorem neg_effect_le_maxNegEffect {A : TwoWayOCN Q α} {q q' : Q} {σ : TapeSym α}
    {e : ℤ} {d : Dir} (ht : (q, σ, e, d, q') ∈ A.trans) : -e ≤ (A.maxNegEffect : ℤ) := by
  have h1 : (-e).toNat ≤ A.maxNegEffect :=
    foldl_max_mem (f := fun t : Q × TapeSym α × ℤ × Dir × Q => (-t.2.2.1).toNat) ht
  have h2 : -e ≤ ((-e).toNat : ℤ) := Int.self_le_toNat (-e)
  omega

/-- Single-step counter upper and lower bounds in terms of `maxPosEffect` and `maxNegEffect`. -/
theorem step_counter_bounds {A : TwoWayOCN Q α} {tape : List (TapeSym α)} {c₁ c₂ : OCNCfg Q}
    (h : A.Step tape c₁ c₂) :
    c₂.cnt ≤ c₁.cnt + A.maxPosEffect ∧ c₁.cnt ≤ c₂.cnt + A.maxNegEffect := by
  rcases h with ⟨_, _, e, _, htr, he, _⟩
  have hp := effect_le_maxPosEffect htr
  have hn := neg_effect_le_maxNegEffect htr
  omega

/-- Linear upper bound on counter growth over `n` steps. -/
theorem steps_counter_le {A : TwoWayOCN Q α} {tape : List (TapeSym α)}
    {n : ℕ} {c₁ c₂ : OCNCfg Q} (h : A.Steps tape n c₁ c₂) :
    c₂.cnt ≤ c₁.cnt + n * A.maxPosEffect := by
  induction h with
  | refl _ => simp
  | step hs _ ih =>
      have hb := (step_counter_bounds hs).1
      calc _ ≤ _ + _ * A.maxPosEffect := ih
        _ ≤ _ := by rw [Nat.succ_mul]; omega

/-- Linear lower bound on counter retention over `n` steps. -/
theorem steps_counter_ge {A : TwoWayOCN Q α} {tape : List (TapeSym α)}
    {n : ℕ} {c₁ c₂ : OCNCfg Q} (h : A.Steps tape n c₁ c₂) :
    c₁.cnt ≤ c₂.cnt + n * A.maxNegEffect := by
  induction h with
  | refl _ => simp
  | step hs _ ih =>
      have hb := (step_counter_bounds hs).2
      calc _ ≤ _ + A.maxNegEffect := hb
        _ ≤ _ := by rw [Nat.succ_mul]; omega

/-! ### Sweeping Semantics -/

/-- Transition-level step recording the direction `d` taken on each transition. -/
def StepDir (A : TwoWayOCN Q α) (tape : List (TapeSym α)) (c₁ : OCNCfg Q)
    (d : Dir) (c₂ : OCNCfg Q) : Prop :=
  c₁.q ≠ A.qacc ∧
    ∃ (hp : c₁.pos < tape.length) (e : ℤ),
      (c₁.q, tape[c₁.pos]'hp, e, d, c₂.q) ∈ A.trans ∧
      (c₁.cnt : ℤ) + e = (c₂.cnt : ℤ) ∧
      movePos tape.length c₁.pos d = some c₂.pos

/-- Equivalence between `Step` and `∃ d, StepDir`. -/
theorem step_iff_exists_stepDir (A : TwoWayOCN Q α) (tape : List (TapeSym α))
    (c₁ c₂ : OCNCfg Q) :
    A.Step tape c₁ c₂ ↔ ∃ d, A.StepDir tape c₁ d c₂ := by
  constructor
  · rintro ⟨hacc, hp, e, d, htr, he, hmv⟩
    exact ⟨d, hacc, hp, e, htr, he, hmv⟩
  · rintro ⟨d, hacc, hp, e, htr, he, hmv⟩
    exact ⟨hacc, hp, e, d, htr, he, hmv⟩

/-- A `2-OCN` run recorded with consecutive directions is sweeping if consecutive steps only
change direction at `⊢` (`pos = 0`) or `⊣` (`pos + 1 = len`). -/
inductive SweepingSteps (A : TwoWayOCN Q α) (tape : List (TapeSym α)) :
    Option Dir → OCNCfg Q → OCNCfg Q → Prop
  | refl (prev : Option Dir) (c : OCNCfg Q) : SweepingSteps A tape prev c c
  | step {prev : Option Dir} {d : Dir} {c₁ c₂ c₃ : OCNCfg Q} :
      A.StepDir tape c₁ d c₂ →
      (∀ d₀, prev = some d₀ → d₀ ≠ d → c₁.pos = 0 ∨ c₁.pos + 1 = tape.length) →
      SweepingSteps A tape (some d) c₂ c₃ →
      SweepingSteps A tape prev c₁ c₃

/-- A `2-OCN` is sweeping if every valid finite run starting from `(A.qinit, 0, 0)` on `⊢ w ⊣`
can be witnessed as a `SweepingSteps` run (never reverses direction at interior tape cells). -/
def IsSweeping (A : TwoWayOCN Q α) : Prop :=
  ∀ (w : List α) (n : ℕ) (c : OCNCfg Q),
    A.Steps (fullTape w) n ⟨A.qinit, 0, 0⟩ c →
    A.SweepingSteps (fullTape w) none ⟨A.qinit, 0, 0⟩ c

/-- Sufficient syntactic condition for `A.IsSweeping`: no pair of composable transitions reverses
direction on a non-endmarker symbol `.sym a`. -/
theorem isSweeping_of_no_interior_turn (A : TwoWayOCN Q α)
    (h : ∀ q₁ σ₁ e₁ d₁ q₂ σ₂ e₂ d₂ q₃,
      (q₁, σ₁, e₁, d₁, q₂) ∈ A.trans → (q₂, σ₂, e₂, d₂, q₃) ∈ A.trans →
      d₁ ≠ d₂ → σ₂ = .leftEnd ∨ σ₂ = .rightEnd) :
    A.IsSweeping := by
  intro w n c hsteps
  have aux : ∀ (m : ℕ) (c₁ c₂ : OCNCfg Q) (prev : Option Dir),
      A.Steps (fullTape w) m c₁ c₂ →
      (∀ d₀, prev = some d₀ → ∃ q₀ σ₀ e₀, (q₀, σ₀, e₀, d₀, c₁.q) ∈ A.trans) →
      A.SweepingSteps (fullTape w) prev c₁ c₂ := by
    intro m c₁ c₂ prev hs hprev
    induction hs generalizing prev with
    | refl _ => exact SweepingSteps.refl prev _
    | @step _ c₁ c₂ c₃ hst hrest ih =>
        rcases hst with ⟨hacc, hp, e, d, htr, he, hmv⟩
        refine SweepingSteps.step ⟨hacc, hp, e, htr, he, hmv⟩ ?_ ?_
        · intro d₀ hpd hne
          obtain ⟨q₀, σ₀, e₀, htr₀⟩ := hprev d₀ hpd
          have hend := h q₀ σ₀ e₀ d₀ c₁.q ((fullTape w)[c₁.pos]'hp) e d c₂.q htr₀ htr hne
          rcases hend with hL | hR
          · exact Or.inl ((fullTape_getElem_leftEnd_iff w hp).mp hL)
          · exact Or.inr ((fullTape_getElem_rightEnd_iff w hp).mp hR)
        · exact ih (some d) (fun d' hd' => by cases hd'; exact ⟨c₁.q, _, e, htr⟩)
  exact aux n ⟨A.qinit, 0, 0⟩ c none hsteps (fun _ h => by cases h)

/-! ### Executable Deterministic Step (`2-DOCN`) -/

/-- Executable deterministic single-step transition for `2-DOCN`, returning `none` if `q = qacc`,
no matching transition exists, the counter would go negative, or the head moves out of bounds. -/
def detStep [DecidableEq Q] [DecidableEq α] (A : TwoWayOCN Q α)
    (tape : List (TapeSym α)) (c : OCNCfg Q) : Option (OCNCfg Q) :=
  if c.q = A.qacc then none
  else if hp : c.pos < tape.length then
    match A.trans.find? (fun t => decide (t.1 = c.q ∧ t.2.1 = tape[c.pos]'hp)) with
    | none => none
    | some (_, _, e, d, q') =>
        let z : ℤ := (c.cnt : ℤ) + e
        if 0 ≤ z then
          match movePos tape.length c.pos d with
          | none => none
          | some pos' => some ⟨q', z.toNat, pos'⟩
        else none
  else none

/-- Iterate a deterministic step function `n` times. -/
def detRun {β : Type} (f : β → Option β) : ℕ → β → Option β
  | 0, x => some x
  | n + 1, x => (f x).bind (detRun f n)

/-- `detRun f (m + n)` composes `detRun f m` and `detRun f n`. -/
theorem detRun_add {β : Type} (f : β → Option β) (m n : ℕ) (x : β) :
    detRun f (m + n) x = (detRun f m x).bind (detRun f n) := by
  induction m generalizing x with
  | zero => simp [detRun]
  | succ m ih =>
      rw [Nat.succ_add, detRun, detRun]
      cases f x <;> simp [ih]

/-- For deterministic `A`, `A.Step tape c₁ c₂` holds iff `A.detStep tape c₁ = some c₂`. -/
theorem step_iff_detStep [DecidableEq Q] [DecidableEq α]
    {A : TwoWayOCN Q α} (hdet : A.IsDeterministic)
    (tape : List (TapeSym α)) (c₁ c₂ : OCNCfg Q) :
    A.Step tape c₁ c₂ ↔ A.detStep tape c₁ = some c₂ := by
  constructor
  · rintro ⟨hacc, hp, e, d, htr, he, hmv⟩
    unfold detStep
    simp only [hacc, ↓reduceIte, hp, ↓reduceDIte]
    have hmem : (c₁.q, tape[c₁.pos]'hp, e, d, c₂.q) ∈ A.trans := htr
    cases hfind : A.trans.find? (fun t => decide (t.1 = c₁.q ∧ t.2.1 = tape[c₁.pos]'hp)) with
    | none =>
        have hfalse := List.find?_eq_none.mp hfind _ hmem
        simp at hfalse
    | some t =>
        rcases t with ⟨q₀, σ₀, e₀, d₀, q₀'⟩
        have hpred := List.find?_some hfind
        simp only [decide_eq_true_eq] at hpred
        rcases hpred with ⟨rfl, rfl⟩
        have htmem := List.mem_of_find?_eq_some hfind
        have heq := hdet c₁.q (tape[c₁.pos]'hp) e₀ d₀ q₀' e d c₂.q htmem htr
        rcases Prod.mk.inj heq with ⟨rfl, heq2⟩
        rcases Prod.mk.inj heq2 with ⟨rfl, rfl⟩
        have hz : 0 ≤ (c₁.cnt : ℤ) + e₀ := by omega
        simp only [hz, hmv]
        refine congrArg some ?_
        have htoNat : ((c₁.cnt : ℤ) + e₀).toNat = c₂.cnt := by omega
        cases c₂
        simp only [OCNCfg.mk.injEq, true_and, and_true]
        exact htoNat
  · intro h
    unfold detStep at h
    split_ifs at h with hacc hp
    cases hfind : A.trans.find? (fun t => decide (t.1 = c₁.q ∧ t.2.1 = tape[c₁.pos]'hp)) with
    | none => rw [hfind] at h; cases h
    | some t =>
        rw [hfind] at h
        rcases t with ⟨q₀, σ₀, e₀, d₀, q₀'⟩
        have hpred := List.find?_some hfind
        simp only [decide_eq_true_eq] at hpred
        rcases hpred with ⟨rfl, rfl⟩
        have htmem := List.mem_of_find?_eq_some hfind
        dsimp only at h
        split_ifs at h with hz
        cases hmv : movePos tape.length c₁.pos d₀ with
        | none => rw [hmv] at h; cases h
        | some pos' =>
            rw [hmv] at h
            injection h with hc
            subst hc
            refine ⟨hacc, hp, e₀, d₀, htmem, ?_, hmv⟩
            dsimp only
            exact (Int.toNat_of_nonneg hz).symm

/-- Multi-step equivalence for `2-DOCN`:
`A.Steps tape n c₁ c₂ ↔ detRun (A.detStep tape) n c₁ = some c₂`. -/
theorem steps_iff_detRun [DecidableEq Q] [DecidableEq α]
    {A : TwoWayOCN Q α} (hdet : A.IsDeterministic)
    (tape : List (TapeSym α)) (n : ℕ) (c₁ c₂ : OCNCfg Q) :
    A.Steps tape n c₁ c₂ ↔ detRun (A.detStep tape) n c₁ = some c₂ := by
  induction n generalizing c₁ with
  | zero =>
      simp only [detRun, Option.some.injEq]
      constructor
      · intro h; cases h; rfl
      · intro h; subst h; exact Steps.refl c₁
  | succ n ih =>
      simp only [detRun]
      constructor
      · intro h
        cases h with
        | step hs hrest =>
            rw [(step_iff_detStep hdet tape c₁ _).mp hs, Option.bind_some]
            exact (ih _).mp hrest
      · intro h
        cases hd : A.detStep tape c₁ with
        | none => rw [hd] at h; cases h
        | some cm =>
            rw [hd, Option.bind_some] at h
            exact Steps.step ((step_iff_detStep hdet tape c₁ cm).mpr hd) ((ih cm).mpr h)

/-- Determinism implies uniqueness of the configuration reached in `n` steps. -/
theorem steps_unique_of_isDeterministic {A : TwoWayOCN Q α} (hdet : A.IsDeterministic)
    (tape : List (TapeSym α)) {n : ℕ} {c₀ c₁ c₂ : OCNCfg Q}
    (h₁ : A.Steps tape n c₀ c₁) (h₂ : A.Steps tape n c₀ c₂) : c₁ = c₂ := by
  classical
  have d₁ := (steps_iff_detRun hdet tape n c₀ c₁).mp h₁
  have d₂ := (steps_iff_detRun hdet tape n c₀ c₂).mp h₂
  exact Option.some.inj (d₁.symm.trans d₂)

end TwoWayOCN

/-! ### Language Classes -/

/-- The class of languages recognizable by `2-OCN`s over finite state spaces. -/
def In2OCN {α : Type} (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (A : TwoWayOCN Q α), A.IsWellFormed ∧ A.language = L

/-- The class of languages recognizable by deterministic `2-OCN`s (`2-DOCN`). -/
def In2DOCN {α : Type} (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (A : TwoWayOCN Q α),
    A.IsWellFormed ∧ A.IsDeterministic ∧ A.language = L

/-- The class of languages recognizable by sweeping `2-OCN`s. -/
def InSweeping2OCN {α : Type} (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (A : TwoWayOCN Q α),
    A.IsWellFormed ∧ A.IsSweeping ∧ A.language = L

/-- The class of languages recognizable by deterministic sweeping `2-OCN`s (`Sweeping 2-DOCN`). -/
def InSweeping2DOCN {α : Type} (L : Language α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (A : TwoWayOCN Q α),
    A.IsWellFormed ∧ A.IsDeterministic ∧ A.IsSweeping ∧ A.language = L

/-- Every `2-DOCN` language is a `2-OCN` language. -/
theorem In2DOCN.toIn2OCN {α : Type} {L : Language α} (h : In2DOCN L) : In2OCN L := by
  rcases h with ⟨Q, hQ, A, hwf, _, hL⟩
  exact ⟨Q, hQ, A, hwf, hL⟩

/-- Every sweeping `2-DOCN` language is a sweeping `2-OCN` language. -/
theorem InSweeping2DOCN.toInSweeping2OCN {α : Type} {L : Language α} (h : InSweeping2DOCN L) :
    InSweeping2OCN L := by
  rcases h with ⟨Q, hQ, A, hwf, _, hsw, hL⟩
  exact ⟨Q, hQ, A, hwf, hsw, hL⟩

/-- Every sweeping `2-DOCN` language is a `2-DOCN` language. -/
theorem InSweeping2DOCN.toIn2DOCN {α : Type} {L : Language α} (h : InSweeping2DOCN L) :
    In2DOCN L := by
  rcases h with ⟨Q, hQ, A, hwf, hdet, _, hL⟩
  exact ⟨Q, hQ, A, hwf, hdet, hL⟩

/-- Every sweeping `2-OCN` language is a `2-OCN` language. -/
theorem InSweeping2OCN.toIn2OCN {α : Type} {L : Language α} (h : InSweeping2OCN L) :
    In2OCN L := by
  rcases h with ⟨Q, hQ, A, hwf, _, hL⟩
  exact ⟨Q, hQ, A, hwf, hL⟩

namespace TwoWayOCN

variable {Q α : Type}

/-! ## Section 2: Cycle Shortening, Positive-Cycle Pumping, and `2-NFA` Bridge -/

/-- Counter-free `2-NFA` single-step reachability underlying a `2-OCN` `A`: ignores counter
updates while preserving control-state, symbol, head movement, and non-continuation past `qacc`. -/
def TwoNFAStep (A : TwoWayOCN Q α) (tape : List (TapeSym α)) (s₁ s₂ : Q × ℕ) : Prop :=
  s₁.1 ≠ A.qacc ∧
    ∃ (hp : s₁.2 < tape.length) (e : ℤ) (d : Dir),
      (s₁.1, tape[s₁.2]'hp, e, d, s₂.1) ∈ A.trans ∧
      movePos tape.length s₁.2 d = some s₂.2

/-- Counter-free `n`-step `2-NFA` reachability underlying `A`. -/
inductive TwoNFASteps (A : TwoWayOCN Q α) (tape : List (TapeSym α)) :
    ℕ → Q × ℕ → Q × ℕ → Prop
  | refl (s : Q × ℕ) : TwoNFASteps A tape 0 s s
  | step {n : ℕ} {s₁ s₂ s₃ : Q × ℕ} :
      A.TwoNFAStep tape s₁ s₂ → TwoNFASteps A tape n s₂ s₃ → TwoNFASteps A tape (n + 1) s₁ s₃

/-- Concatenation of `TwoNFASteps`. -/
theorem twoNFASteps_trans {A : TwoWayOCN Q α} {tape : List (TapeSym α)}
    {m n : ℕ} {s₁ s₂ s₃ : Q × ℕ}
    (h₁ : A.TwoNFASteps tape m s₁ s₂) (h₂ : A.TwoNFASteps tape n s₂ s₃) :
    A.TwoNFASteps tape (m + n) s₁ s₃ := by
  induction h₁ with
  | refl _ => simpa using h₂
  | step hs _ ih =>
      rw [Nat.add_right_comm]
      exact TwoNFASteps.step hs (ih h₂)

/-- Splitting an `(m + n)`-step `TwoNFASteps` run at step `m`. -/
theorem twoNFASteps_split {A : TwoWayOCN Q α} {tape : List (TapeSym α)} :
    ∀ {m n : ℕ} {s₁ s₃ : Q × ℕ},
      A.TwoNFASteps tape (m + n) s₁ s₃ →
      ∃ s₂, A.TwoNFASteps tape m s₁ s₂ ∧ A.TwoNFASteps tape n s₂ s₃
  | 0, n, s₁, s₃, h => ⟨s₁, TwoNFASteps.refl s₁, by simpa using h⟩
  | m + 1, n, s₁, s₃, h => by
      rw [Nat.add_right_comm] at h
      cases h with
      | step hs hrest =>
          obtain ⟨s₂, h₁, h₂⟩ := twoNFASteps_split hrest
          exact ⟨s₂, TwoNFASteps.step hs h₁, h₂⟩

/-- Every `TwoNFAStep` preserves `s.2 < tape.length`. -/
theorem twoNFAStep_pos_lt {A : TwoWayOCN Q α} {tape : List (TapeSym α)} {s₁ s₂ : Q × ℕ}
    (h : A.TwoNFAStep tape s₁ s₂) : s₂.2 < tape.length := by
  rcases h with ⟨_, _, _, _, _, hmv⟩
  exact movePos_lt hmv

/-- Every `TwoNFASteps` from `s₁.2 < tape.length` keeps `s₂.2 < tape.length`. -/
theorem twoNFASteps_pos_lt {A : TwoWayOCN Q α} {tape : List (TapeSym α)}
    {n : ℕ} {s₁ s₂ : Q × ℕ} (hp : s₁.2 < tape.length) (h : A.TwoNFASteps tape n s₁ s₂) :
    s₂.2 < tape.length := by
  induction h with
  | refl _ => exact hp
  | step hs _ ih => exact ih (twoNFAStep_pos_lt hs)

/-- Every step index `k ≤ n` along a `TwoNFASteps` run yields an intermediate pair `sk`. -/
theorem twoNFASteps_mid_of_le {A : TwoWayOCN Q α} {tape : List (TapeSym α)}
    {n k : ℕ} {s₁ s₂ : Q × ℕ} (hk : k ≤ n) (h : A.TwoNFASteps tape n s₁ s₂) :
    ∃ sk, A.TwoNFASteps tape k s₁ sk ∧ A.TwoNFASteps tape (n - k) sk s₂ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  obtain ⟨sk, h₁, h₂⟩ := twoNFASteps_split h
  exact ⟨sk, h₁, by simpa [Nat.add_sub_cancel_left] using h₂⟩

/-- Extracts a sequence of `(q, pos)` pairs from a `TwoNFASteps` run. -/
theorem twoNFASteps_to_seq {A : TwoWayOCN Q α} {tape : List (TapeSym α)} :
    ∀ {n : ℕ} {s₁ s₂ : Q × ℕ}, A.TwoNFASteps tape n s₁ s₂ →
      ∃ seq : ℕ → Q × ℕ, seq 0 = s₁ ∧ seq n = s₂ ∧
        ∀ t < n, A.TwoNFAStep tape (seq t) (seq (t + 1))
  | 0, s₁, s₂, h => by
      cases h
      exact ⟨fun _ => s₁, rfl, rfl, fun t ht => by omega⟩
  | n + 1, s₁, s₃, .step hs hrest => by
      obtain ⟨seq', h0, hn, hstep⟩ := twoNFASteps_to_seq hrest
      refine ⟨fun t => match t with | 0 => s₁ | t' + 1 => seq' t', rfl, hn, ?_⟩
      intro t ht
      cases t with
      | zero => simpa [h0] using hs
      | succ t' => exact hstep t' (Nat.lt_of_succ_lt_succ ht)

/-- Reconstructs a `TwoNFASteps` run between indices `j ≤ k ≤ n`. -/
theorem twoNFASteps_of_seq {A : TwoWayOCN Q α} {tape : List (TapeSym α)}
    {n : ℕ} (seq : ℕ → Q × ℕ) (hstep : ∀ t < n, A.TwoNFAStep tape (seq t) (seq (t + 1))) :
    ∀ {j k : ℕ}, j ≤ k → k ≤ n → A.TwoNFASteps tape (k - j) (seq j) (seq k) := by
  intro j k hjk hkn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  clear hjk
  rw [Nat.add_sub_cancel_left]
  induction d with
  | zero => exact TwoNFASteps.refl (seq j)
  | succ d ih =>
      have hd : j + d ≤ n := by omega
      have hst : A.TwoNFAStep tape (seq (j + d)) (seq (j + d + 1)) := hstep (j + d) (by omega)
      exact twoNFASteps_trans (ih hd) (TwoNFASteps.step hst (TwoNFASteps.refl _))

/-- Any `TwoNFASteps` reachability admits a short path of length `≤ tape.length * Fintype.card Q`
by cutting `(q, p)` cycles from a minimal-length witnessing sequence. -/
theorem twoNFASteps_short [Fintype Q] {A : TwoWayOCN Q α} {tape : List (TapeSym α)}
    {n : ℕ} {s₁ s₂ : Q × ℕ} (hp : s₁.2 < tape.length) (h : A.TwoNFASteps tape n s₁ s₂) :
    ∃ n' ≤ tape.length * Fintype.card Q, A.TwoNFASteps tape n' s₁ s₂ := by
  classical
  let P : ℕ → Prop := fun m => A.TwoNFASteps tape m s₁ s₂
  have hex : ∃ m, P m := ⟨n, h⟩
  let n' := Nat.find hex
  have hn' : A.TwoNFASteps tape n' s₁ s₂ := Nat.find_spec hex
  by_cases hle : n' ≤ tape.length * Fintype.card Q
  · exact ⟨n', hle, hn'⟩
  · exfalso
    set N := tape.length * Fintype.card Q
    have hgt : N < n' := Nat.lt_of_not_ge hle
    obtain ⟨seq, h0, hn_end, hstep⟩ := twoNFASteps_to_seq hn'
    have hpos_seq : ∀ i ≤ N, (seq i).2 < tape.length := fun i hi =>
      twoNFASteps_pos_lt hp (h0 ▸ twoNFASteps_of_seq seq hstep (Nat.zero_le i) (by omega))
    let f : Fin (N + 1) → Q × Fin tape.length := fun i =>
      ((seq i.val).1, ⟨(seq i.val).2, hpos_seq i.val (Nat.le_of_lt_succ i.isLt)⟩)
    have hcard : Fintype.card (Q × Fin tape.length) < Fintype.card (Fin (N + 1)) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
      exact Nat.lt_succ_self N
    obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have hpair : ∃ (a b : Fin (N + 1)), a.val < b.val ∧ f a = f b := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt'
      · exact ⟨i, j, hlt, hfeq⟩
      · exact ⟨j, i, hgt', hfeq.symm⟩
    obtain ⟨a, b, hab, hfab⟩ := hpair
    have hseq_eq : seq a.val = seq b.val :=
      Prod.ext
        (congrArg (fun x : Q × Fin tape.length => x.1) hfab)
        (congrArg (fun x : Q × Fin tape.length => x.2.val) hfab)
    have h1 := twoNFASteps_of_seq seq hstep (Nat.zero_le a.val) (by have := a.isLt; omega)
    have h2 := twoNFASteps_of_seq seq hstep (by have := b.isLt; omega : b.val ≤ n') (le_refl n')
    rw [h0] at h1
    rw [← hseq_eq, hn_end] at h2
    have hshort := twoNFASteps_trans h1 h2
    have hlt' : (a.val - 0) + (n' - b.val) < n' := by
      have hb : b.val ≤ N := Nat.le_of_lt_succ b.isLt
      omega
    exact Nat.find_min hex hlt' hshort

/-- Every valid `2-OCN` run projects to a `TwoNFASteps` run ignoring counters. -/
theorem twoNFASteps_of_steps {A : TwoWayOCN Q α} {tape : List (TapeSym α)}
    {n : ℕ} {c₁ c₂ : OCNCfg Q} (h : A.Steps tape n c₁ c₂) :
    A.TwoNFASteps tape n (c₁.q, c₁.pos) (c₂.q, c₂.pos) := by
  induction h with
  | refl _ => exact TwoNFASteps.refl _
  | step hs _ ih =>
      rcases hs with ⟨hacc, hp, e, d, htr, _, hmv⟩
      exact TwoNFASteps.step ⟨hacc, hp, e, d, htr, hmv⟩ ih

/-- Any `TwoNFASteps` run starting with sufficient counter charge (`cnt ≥ n * A.maxNegEffect`)
lifts back to a valid `2-OCN` `Steps` run. -/
theorem steps_of_twoNFASteps_large_counter {A : TwoWayOCN Q α} {tape : List (TapeSym α)} :
    ∀ {n : ℕ} {s₁ s₂ : Q × ℕ} {cnt₁ : ℕ},
      n * A.maxNegEffect ≤ cnt₁ →
      A.TwoNFASteps tape n s₁ s₂ →
      ∃ cnt₂, A.Steps tape n ⟨s₁.1, cnt₁, s₁.2⟩ ⟨s₂.1, cnt₂, s₂.2⟩
  | 0, _, _, cnt₁, _, .refl _ => ⟨cnt₁, Steps.refl _⟩
  | n + 1, _, s₃, cnt₁, hcnt, .step hs hrest => by
      rcases hs with ⟨hacc, hp, e, d, htr, hmv⟩
      have hneg := neg_effect_le_maxNegEffect htr
      have hmul : (n + 1) * A.maxNegEffect = A.maxNegEffect + n * A.maxNegEffect := by
        rw [Nat.succ_mul, Nat.add_comm]
      have hz : 0 ≤ (cnt₁ : ℤ) + e := by omega
      let cntMid : ℕ := ((cnt₁ : ℤ) + e).toNat
      have hcntMid : n * A.maxNegEffect ≤ cntMid := by
        dsimp [cntMid]; omega
      obtain ⟨cnt₂, hsteps⟩ := steps_of_twoNFASteps_large_counter hcntMid hrest
      refine ⟨cnt₂, Steps.step ⟨hacc, hp, e, d, htr, ?_, hmv⟩ hsteps⟩
      dsimp [cntMid]
      exact (Int.toNat_of_nonneg hz).symm

/-- Iterating a positive `(q, p)` cycle `B` times from `(q, c₀, p)` increases the counter by at
least `B` (`B * (c₁ - c₀)`). -/
theorem steps_iter_pos_cycle {A : TwoWayOCN Q α} {tape : List (TapeSym α)}
    {k : ℕ} {q : Q} {pos c₀ c₁ : ℕ}
    (hlt : c₀ < c₁)
    (hcyc : A.Steps tape k ⟨q, c₀, pos⟩ ⟨q, c₁, pos⟩) :
    ∀ B : ℕ, A.Steps tape (B * k) ⟨q, c₀, pos⟩ ⟨q, c₀ + B * (c₁ - c₀), pos⟩
  | 0 => by simpa using Steps.refl ⟨q, c₀, pos⟩
  | B + 1 => by
      have ih := steps_iter_pos_cycle hlt hcyc B
      have hshift := steps_shiftCounter hcyc (B * (c₁ - c₀))
      have hsum : c₀ + B * (c₁ - c₀) + (c₁ - c₀) = c₀ + (B + 1) * (c₁ - c₀) := by
        rw [Nat.succ_mul]; ring
      have hc1 : c₁ + B * (c₁ - c₀) = c₀ + (B + 1) * (c₁ - c₀) := by omega
      have hshift' : A.Steps tape k ⟨q, c₀ + B * (c₁ - c₀), pos⟩
          ⟨q, c₀ + (B + 1) * (c₁ - c₀), pos⟩ := by
        simpa [hc1] using hshift
      rw [Nat.succ_mul]
      exact steps_trans ih hshift'

/-- **Positive-Cycle + `2-NFA` Pumping Lemma:** if `A` reaches `(q, c₀, pos)` from start,
has a strictly positive cycle `(q, c₀, pos) →^+ (q, c₁, pos)` (`c₀ < c₁`), and reaches `A.qacc`
in the underlying `2-NFA` from `(q, pos)`, then `A.accepts w`. -/
theorem accepts_of_pos_cycle_and_twoNFA {A : TwoWayOCN Q α} {w : List α}
    {n₁ k n₂ : ℕ} {q : Q} {c₀ c₁ pos pos_end : ℕ}
    (hpref : A.Steps (fullTape w) n₁ ⟨A.qinit, 0, 0⟩ ⟨q, c₀, pos⟩)
    (hlt : c₀ < c₁)
    (hcyc : A.Steps (fullTape w) k ⟨q, c₀, pos⟩ ⟨q, c₁, pos⟩)
    (hnfa : A.TwoNFASteps (fullTape w) n₂ (q, pos) (A.qacc, pos_end)) :
    A.accepts w := by
  let B : ℕ := n₂ * A.maxNegEffect
  have hiter := steps_iter_pos_cycle hlt hcyc B
  have hge : n₂ * A.maxNegEffect ≤ c₀ + B * (c₁ - c₀) := by
    have h1 : 1 ≤ c₁ - c₀ := by omega
    have h2 : B ≤ B * (c₁ - c₀) := Nat.le_mul_of_pos_right B h1
    omega
  obtain ⟨c_end, hsuf⟩ := steps_of_twoNFASteps_large_counter hge hnfa
  exact ⟨n₁ + B * k + n₂, ⟨A.qacc, c_end, pos_end⟩,
    steps_trans (steps_trans hpref hiter) hsuf, rfl⟩

/-- Cutting a non-positive cycle (`cj ≤ ci`) from a valid run `c₀ →* c_end` produces a valid run
of length `n₁ + n₂` reaching the same state and head position `c_end.q`, `c_end.pos`. -/
theorem steps_cut_nonpos_cycle {A : TwoWayOCN Q α} {tape : List (TapeSym α)}
    {n₁ n₂ : ℕ} {q : Q} {ci cj pos : ℕ} {c₀ c_end : OCNCfg Q}
    (h₁ : A.Steps tape n₁ c₀ ⟨q, ci, pos⟩)
    (h₃ : A.Steps tape n₂ ⟨q, cj, pos⟩ c_end)
    (hle : cj ≤ ci) :
    A.Steps tape (n₁ + n₂) c₀ ⟨c_end.q, c_end.cnt + (ci - cj), c_end.pos⟩ := by
  have hshift := steps_shiftCounter h₃ (ci - cj)
  have hci : cj + (ci - cj) = ci := Nat.add_sub_of_le hle
  rw [hci] at hshift
  exact steps_trans h₁ hshift

/-- **Minimal Accepting Run Dichotomy (`Theorem 8` Core):**
If `A.accepts w`, let `N = (fullTape w).length * Fintype.card Q`. Then either `A` accepts `w`
within `N` steps, OR `A` reaches a strictly positive `(q, pos)` cycle `(q, c₀, pos) →^k (q, c₁, pos)`
within `i + k ≤ N` steps (`0 < k`, `c₀ < c₁`) from which `A.qacc` is `2-NFA`-reachable in
`n₂ ≤ N` steps. -/
theorem minimal_accept_dichotomy [Fintype Q] (A : TwoWayOCN Q α) (w : List α)
    (hacc : A.accepts w) :
    (∃ n ≤ (fullTape w).length * Fintype.card Q,
      ∃ c_end, A.Steps (fullTape w) n ⟨A.qinit, 0, 0⟩ c_end ∧ c_end.q = A.qacc) ∨
    (∃ (i k n₂ : ℕ) (q : Q) (c₀ c₁ pos pos_end : ℕ),
      i + k ≤ (fullTape w).length * Fintype.card Q ∧
      0 < k ∧ c₀ < c₁ ∧
      n₂ ≤ (fullTape w).length * Fintype.card Q ∧
      A.Steps (fullTape w) i ⟨A.qinit, 0, 0⟩ ⟨q, c₀, pos⟩ ∧
      A.Steps (fullTape w) k ⟨q, c₀, pos⟩ ⟨q, c₁, pos⟩ ∧
      A.TwoNFASteps (fullTape w) n₂ (q, pos) (A.qacc, pos_end)) := by
  classical
  let P : ℕ → Prop := fun m =>
    ∃ c_end, A.Steps (fullTape w) m ⟨A.qinit, 0, 0⟩ c_end ∧ c_end.q = A.qacc
  have hex : ∃ m, P m := hacc
  let T := Nat.find hex
  obtain ⟨c_end, hrun, hcend⟩ := Nat.find_spec hex
  set N := (fullTape w).length * Fintype.card Q
  by_cases hle : T ≤ N
  · exact Or.inl ⟨T, hle, c_end, hrun, hcend⟩
  · right
    have hgt : N < T := Nat.lt_of_not_ge hle
    have h0 : (0 : ℕ) < (fullTape w).length := by simp
    obtain ⟨seq, h0seq, hTseq, hstep⟩ := steps_to_seq hrun
    have hpos_seq : ∀ i ≤ N, (seq i).pos < (fullTape w).length := fun i hi =>
      steps_pos_lt h0 (h0seq ▸ steps_of_seq seq hstep (Nat.zero_le i) (by omega))
    let f : Fin (N + 1) → Q × Fin (fullTape w).length := fun i =>
      ((seq i.val).q, ⟨(seq i.val).pos, hpos_seq i.val (Nat.le_of_lt_succ i.isLt)⟩)
    have hcard : Fintype.card (Q × Fin (fullTape w).length) < Fintype.card (Fin (N + 1)) := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Nat.mul_comm]
      exact Nat.lt_succ_self N
    obtain ⟨idx₁, idx₂, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have hpair : ∃ (a b : Fin (N + 1)), a.val < b.val ∧ f a = f b := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt'
      · exact ⟨idx₁, idx₂, hlt, hfeq⟩
      · exact ⟨idx₂, idx₁, hgt', hfeq.symm⟩
    obtain ⟨a, b, hab, hfab⟩ := hpair
    have ha_le : a.val ≤ N := Nat.le_of_lt_succ a.isLt
    have hb_le : b.val ≤ N := Nat.le_of_lt_succ b.isLt
    have hq_eq : (seq a.val).q = (seq b.val).q := congrArg Prod.fst hfab
    have hp_eq : (seq a.val).pos = (seq b.val).pos :=
      congrArg Fin.val (congrArg Prod.snd hfab)
    have hpref : A.Steps (fullTape w) a.val ⟨A.qinit, 0, 0⟩ (seq a.val) := by
      simpa [h0seq] using steps_of_seq seq hstep (Nat.zero_le a.val) (by omega)
    have hcyc : A.Steps (fullTape w) (b.val - a.val) (seq a.val) (seq b.val) :=
      steps_of_seq seq hstep (Nat.le_of_lt hab) (by omega)
    have hsuf : A.Steps (fullTape w) (T - b.val) (seq b.val) c_end := by
      have h' := steps_of_seq seq hstep (by omega : b.val ≤ T) (le_refl T)
      rwa [hTseq] at h'
    have hcnt_lt : (seq a.val).cnt < (seq b.val).cnt := by
      by_contra hnot
      have hcnt_le : (seq b.val).cnt ≤ (seq a.val).cnt := Nat.le_of_not_lt hnot
      have ha_cfg : seq a.val = ⟨(seq a.val).q, (seq a.val).cnt, (seq a.val).pos⟩ := by
        cases seq a.val; rfl
      have hq_b : (seq b.val).q = (seq a.val).q := hq_eq.symm
      have hp_b : (seq b.val).pos = (seq a.val).pos := hp_eq.symm
      have hb_cfg : seq b.val = ⟨(seq a.val).q, (seq b.val).cnt, (seq a.val).pos⟩ := by
        cases hsb : seq b.val
        simp only [hsb] at hq_b hp_b
        simp [hq_b, hp_b]
      have hcut := steps_cut_nonpos_cycle (ha_cfg ▸ hpref) (hb_cfg ▸ hsuf) hcnt_le
      have hlt_T : a.val + (T - b.val) < T := by omega
      exact Nat.find_min hex hlt_T ⟨_, hcut, hcend⟩
    have hnfa_long : A.TwoNFASteps (fullTape w) (T - b.val)
        ((seq a.val).q, (seq a.val).pos) (A.qacc, c_end.pos) := by
      have hnfa' := twoNFASteps_of_steps hsuf
      simpa [hq_eq, hp_eq, hcend] using hnfa'
    obtain ⟨n₂, hn₂_le, hnfa_short⟩ :=
      twoNFASteps_short (hpos_seq a.val ha_le) hnfa_long
    have hpref' : A.Steps (fullTape w) a.val ⟨A.qinit, 0, 0⟩
        ⟨(seq a.val).q, (seq a.val).cnt, (seq a.val).pos⟩ := by
      have ha_cfg : seq a.val = ⟨(seq a.val).q, (seq a.val).cnt, (seq a.val).pos⟩ := by
        cases seq a.val; rfl
      exact ha_cfg ▸ hpref
    have hcyc' : A.Steps (fullTape w) (b.val - a.val)
        ⟨(seq a.val).q, (seq a.val).cnt, (seq a.val).pos⟩
        ⟨(seq a.val).q, (seq b.val).cnt, (seq a.val).pos⟩ := by
      have ha_cfg : seq a.val = ⟨(seq a.val).q, (seq a.val).cnt, (seq a.val).pos⟩ := by
        cases seq a.val; rfl
      have hq_b' : (seq b.val).q = (seq a.val).q := hq_eq.symm
      have hp_b' : (seq b.val).pos = (seq a.val).pos := hp_eq.symm
      have hb_cfg : seq b.val = ⟨(seq a.val).q, (seq b.val).cnt, (seq a.val).pos⟩ := by
        cases hsb : seq b.val
        simp only [hsb] at hq_b' hp_b'
        simp [hq_b', hp_b']
      exact hb_cfg ▸ (ha_cfg ▸ hcyc)
    exact ⟨a.val, b.val - a.val, n₂, (seq a.val).q, (seq a.val).cnt, (seq b.val).cnt,
      (seq a.val).pos, c_end.pos, by omega, by omega, hcnt_lt, hn₂_le, hpref', hcyc', hnfa_short⟩

end TwoWayOCN

variable {Q α : Type}

/-! ## Section 3: Embedding `TwoWayDFA` into Counter-Free `2-DOCN` (`RS59` Bridge) -/

private instance instFintypeTapeSym {α : Type} [Fintype α] : Fintype (TapeSym α) :=
  Fintype.ofEquiv (Option (Option α))
    { toFun := fun x =>
        match x with | none => .leftEnd | some none => .rightEnd | some (some a) => .sym a
      invFun := fun s =>
        match s with | .leftEnd => none | .rightEnd => some none | .sym a => some (some a)
      left_inv := fun x => by rcases x with _ | _ | _ <;> rfl
      right_inv := fun s => by rcases s with _ | _ | _ <;> rfl }

/-- Embeds any finite-state `TwoWayDFA Q α` (`RS59FiniteAutomataCore`) into a counter-free
`TwoWayOCN (Option Q) α` where `none` is the accepting state `qacc`, entered by turning `.L`
at `⊣` whenever the underlying `TwoWayDFA` would step `.R` off `⊣` in an accepting state. -/
noncomputable def twoWayDFAToTwoWayOCN [Fintype Q] [DecidableEq Q] [Fintype α] [DecidableEq α]
    (M : TwoWayDFA Q α) : TwoWayOCN (Option Q) α where
  qinit := some M.start
  qacc := none
  trans :=
    ((Finset.univ : Finset (Q × TapeSym α)).toList.filterMap fun ⟨q, σ⟩ =>
      match σ, M.step q σ with
      | .leftEnd, (_, .L) => none
      | .leftEnd, (q', .R) => some (some q, .leftEnd, 0, .R, some q')
      | .sym a, (q', d) => some (some q, .sym a, 0, d, some q')
      | .rightEnd, (q', .L) => some (some q, .rightEnd, 0, .L, some q')
      | .rightEnd, (q', .R) =>
          if M.accept q' then some (some q, .rightEnd, 0, .L, none) else none)

/-- `twoWayDFAToTwoWayOCN M` is endmarker well-formed. -/
theorem twoWayDFAToTwoWayOCN_wellFormed [Fintype Q] [DecidableEq Q] [Fintype α] [DecidableEq α]
    (M : TwoWayDFA Q α) : (twoWayDFAToTwoWayOCN M).IsWellFormed := by
  intro q σ e d q' hmem
  simp only [twoWayDFAToTwoWayOCN, List.mem_filterMap, Finset.mem_toList,
    Finset.mem_univ, true_and, Prod.exists] at hmem
  rcases hmem with ⟨q₀, σ₀, hmatch⟩
  cases σ₀ with
  | leftEnd =>
      cases hms : M.step q₀ .leftEnd with
      | mk q₁ d₁ =>
          rw [hms] at hmatch
          cases d₁ <;> simp at hmatch
          rcases hmatch with ⟨_, rfl, _, rfl, _⟩
          exact ⟨fun _ => rfl, fun h => by cases h⟩
  | sym a =>
      cases hms : M.step q₀ (.sym a) with
      | mk q₁ d₁ =>
          rw [hms] at hmatch
          simp at hmatch
          rcases hmatch with ⟨_, rfl, _, _, _⟩
          exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
  | rightEnd =>
      cases hms : M.step q₀ .rightEnd with
      | mk q₁ d₁ =>
          rw [hms] at hmatch
          cases d₁ with
          | L =>
              simp at hmatch
              rcases hmatch with ⟨_, rfl, _, rfl, _⟩
              exact ⟨(fun h => by cases h), (fun _ => rfl)⟩
          | R =>
              simp only at hmatch
              split_ifs at hmatch with ha
              simp only [Option.some.injEq, Prod.mk.injEq] at hmatch
              rcases hmatch with ⟨_, rfl, _, rfl, _⟩
              exact ⟨(fun h => by cases h), (fun _ => rfl)⟩

/-- `twoWayDFAToTwoWayOCN M` is deterministic (`2-DOCN`). -/
theorem twoWayDFAToTwoWayOCN_isDeterministic [Fintype Q] [DecidableEq Q]
    [Fintype α] [DecidableEq α] (M : TwoWayDFA Q α) :
    (twoWayDFAToTwoWayOCN M).IsDeterministic := by
  intro q σ e₁ d₁ q₁ e₂ d₂ q₂ h₁ h₂
  simp only [twoWayDFAToTwoWayOCN, List.mem_filterMap, Finset.mem_toList,
    Finset.mem_univ, true_and, Prod.exists] at h₁ h₂
  rcases h₁ with ⟨p₁, s₁, hm₁⟩
  rcases h₂ with ⟨p₂, s₂, hm₂⟩
  have extract : ∀ (p : Q) (s : TapeSym α) (t : Option Q × TapeSym α × ℤ × Dir × Option Q),
      (match s, M.step p s with
        | .leftEnd, (_, .L) => none
        | .leftEnd, (q', .R) => some (some p, .leftEnd, (0 : ℤ), .R, some q')
        | .sym a, (q', d') => some (some p, .sym a, (0 : ℤ), d', some q')
        | .rightEnd, (q', .L) => some (some p, .rightEnd, (0 : ℤ), .L, some q')
        | .rightEnd, (q', .R) =>
            if M.accept q' then some (some p, .rightEnd, (0 : ℤ), .L, none) else none) =
      some t → some p = t.1 ∧ s = t.2.1 := by
    intro p s t hm
    cases s with
    | leftEnd =>
        cases hs : M.step p .leftEnd with
        | mk q' d' =>
            rw [hs] at hm; cases d' <;> simp at hm
            rcases hm with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    | sym a =>
        cases hs : M.step p (.sym a) with
        | mk q' d' =>
            rw [hs] at hm; simp at hm
            rcases hm with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
    | rightEnd =>
        cases hs : M.step p .rightEnd with
        | mk q' d' =>
            rw [hs] at hm; cases d' with
            | L => simp at hm; rcases hm with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
            | R =>
                simp only at hm; split_ifs at hm
                simp only [Option.some.injEq] at hm
                subst hm; exact ⟨rfl, rfl⟩
  obtain ⟨hp₁, hs₁⟩ := extract p₁ s₁ (q, σ, e₁, d₁, q₁) hm₁
  obtain ⟨hp₂, hs₂⟩ := extract p₂ s₂ (q, σ, e₂, d₂, q₂) hm₂
  have hp : p₁ = p₂ := Option.some.inj (hp₁.trans hp₂.symm)
  have hs : s₁ = s₂ := hs₁.trans hs₂.symm
  subst hp; subst hs
  rw [hm₁] at hm₂
  injection hm₂ with heq
  rcases Prod.mk.inj heq with ⟨_, heq2⟩
  rcases Prod.mk.inj heq2 with ⟨_, heq3⟩
  exact heq3

private theorem twoWayDFAToTwoWayOCN_step_mem [Fintype Q] [DecidableEq Q]
    [Fintype α] [DecidableEq α] (M : TwoWayDFA Q α) (q : Q) (σ : TapeSym α)
    (e : ℤ) (d : Dir) (q' : Option Q) :
    (some q, σ, e, d, q') ∈ (twoWayDFAToTwoWayOCN M).trans →
      e = 0 ∧
      match σ, M.step q σ with
      | .leftEnd, (_, .L) => False
      | .leftEnd, (q₁, .R) => d = .R ∧ q' = some q₁
      | .sym _, (q₁, d₁) => d = d₁ ∧ q' = some q₁
      | .rightEnd, (q₁, .L) => d = .L ∧ q' = some q₁
      | .rightEnd, (q₁, .R) => M.accept q₁ = true ∧ d = .L ∧ q' = none := by
  intro hmem
  simp only [twoWayDFAToTwoWayOCN, List.mem_filterMap, Finset.mem_toList,
    Finset.mem_univ, true_and, Prod.exists] at hmem
  rcases hmem with ⟨p, s, hm⟩
  cases s with
  | leftEnd =>
      cases hs : M.step p .leftEnd with
      | mk q₁ d₁ =>
          rw [hs] at hm
          cases d₁ with
          | L => simp at hm
          | R =>
              simp at hm
              rcases hm with ⟨rfl, rfl, rfl, rfl, rfl⟩
              exact ⟨rfl, by simp [hs]⟩
  | sym a =>
      cases hs : M.step p (.sym a) with
      | mk q₁ d₁ =>
          rw [hs] at hm
          simp at hm
          rcases hm with ⟨rfl, rfl, rfl, rfl, rfl⟩
          exact ⟨rfl, by simp [hs]⟩
  | rightEnd =>
      cases hs : M.step p .rightEnd with
      | mk q₁ d₁ =>
          rw [hs] at hm
          cases d₁ with
          | L =>
              simp at hm
              rcases hm with ⟨rfl, rfl, rfl, rfl, rfl⟩
              exact ⟨rfl, by simp [hs]⟩
          | R =>
              simp only at hm
              split_ifs at hm with ha
              simp only [Option.some.injEq, Prod.mk.injEq] at hm
              rcases hm with ⟨rfl, rfl, rfl, rfl, rfl⟩
              exact ⟨rfl, by simp [hs, ha]⟩

private theorem twoWayDFAToTwoWayOCN_mem_trans [Fintype Q] [DecidableEq Q]
    [Fintype α] [DecidableEq α] (M : TwoWayDFA Q α) (q : Q) (σ : TapeSym α) :
    match σ, M.step q σ with
    | .leftEnd, (_, .L) => True
    | .leftEnd, (q₁, .R) => (some q, .leftEnd, 0, .R, some q₁) ∈ (twoWayDFAToTwoWayOCN M).trans
    | .sym a, (q₁, d₁) => (some q, .sym a, 0, d₁, some q₁) ∈ (twoWayDFAToTwoWayOCN M).trans
    | .rightEnd, (q₁, .L) => (some q, .rightEnd, 0, .L, some q₁) ∈ (twoWayDFAToTwoWayOCN M).trans
    | .rightEnd, (q₁, .R) =>
        M.accept q₁ = true → (some q, .rightEnd, 0, .L, none) ∈ (twoWayDFAToTwoWayOCN M).trans := by
  cases σ with
  | leftEnd =>
      cases hs : M.step q .leftEnd with
      | mk q₁ d₁ =>
          cases d₁
          · trivial
          · simp only [twoWayDFAToTwoWayOCN, List.mem_filterMap, Finset.mem_toList,
              Finset.mem_univ, true_and, Prod.exists]
            exact ⟨q, .leftEnd, by simp [hs]⟩
  | sym a =>
      cases hs : M.step q (.sym a) with
      | mk q₁ d₁ =>
          simp only [twoWayDFAToTwoWayOCN, List.mem_filterMap, Finset.mem_toList,
            Finset.mem_univ, true_and, Prod.exists]
          exact ⟨q, .sym a, by simp [hs]⟩
  | rightEnd =>
      cases hs : M.step q .rightEnd with
      | mk q₁ d₁ =>
          cases d₁
          · simp only [twoWayDFAToTwoWayOCN, List.mem_filterMap, Finset.mem_toList,
              Finset.mem_univ, true_and, Prod.exists]
            exact ⟨q, .rightEnd, by simp [hs]⟩
          · intro ha
            simp only [twoWayDFAToTwoWayOCN, List.mem_filterMap, Finset.mem_toList,
              Finset.mem_univ, true_and, Prod.exists]
            exact ⟨q, .rightEnd, by simp [hs, ha]⟩

private theorem twoWayDFAToTwoWayOCN_fwd [Fintype Q] [DecidableEq Q]
    [Fintype α] [DecidableEq α] (M : TwoWayDFA Q α) (w : List α) :
    ∀ (t : ℕ) (q qf : Q) (pos cnt : ℕ),
      pos < (fullTape w).length →
      M.runTape (fullTape w) t q pos = .exitRight qf →
      M.accept qf = true →
      ∃ t' c_end, (twoWayDFAToTwoWayOCN M).Steps (fullTape w) t' ⟨some q, cnt, pos⟩ c_end ∧
        c_end.q = none := by
  intro t
  induction t with
  | zero => intro _ _ _ _ _ h; cases h
  | succ t ih =>
      intro q qf pos cnt hp hrun ha
      simp only [runTape] at hrun
      unfold stepTape at hrun
      simp only [hp, ↓reduceDIte] at hrun
      cases hst : M.step q ((fullTape w)[pos]'hp) with
      | mk q₁ d₁ =>
          rw [hst] at hrun
          cases d₁ with
          | L =>
              by_cases h0 : pos = 0
              · simp [h0] at hrun
              · simp only [h0, ↓reduceIte] at hrun
                have hmem := twoWayDFAToTwoWayOCN_mem_trans M q ((fullTape w)[pos]'hp)
                have hnotL : (fullTape w)[pos]'hp ≠ .leftEnd := by
                  intro hL
                  have hz := (fullTape_getElem_leftEnd_iff w hp).mp hL
                  exact h0 hz
                have htr : (some q, (fullTape w)[pos]'hp, (0 : ℤ), Dir.L, some q₁) ∈
                    (twoWayDFAToTwoWayOCN M).trans := by
                  cases hsym : (fullTape w)[pos]'hp with
                  | leftEnd => exact absurd hsym hnotL
                  | sym a => rw [hsym] at hmem hst; simpa [hst] using hmem
                  | rightEnd => rw [hsym] at hmem hst; simpa [hst] using hmem
                have hpos' : pos - 1 < (fullTape w).length := by omega
                have hmv : movePos (fullTape w).length pos .L = some (pos - 1) :=
                  movePos_L_of_pos (Nat.pos_of_ne_zero h0) hpos'
                have hstep1 : (twoWayDFAToTwoWayOCN M).Step (fullTape w)
                    ⟨some q, cnt, pos⟩ ⟨some q₁, cnt, pos - 1⟩ :=
                  ⟨by simp [twoWayDFAToTwoWayOCN], hp, 0, .L, htr, by simp, hmv⟩
                obtain ⟨t', c_end, hrest, hqend⟩ := ih q₁ qf (pos - 1) cnt hpos' hrun ha
                exact ⟨t' + 1, c_end, TwoWayOCN.Steps.step hstep1 hrest, hqend⟩
          | R =>
              by_cases hend : pos + 1 = (fullTape w).length
              · simp only [hend, ↓reduceIte] at hrun
                cases hrun
                have hR : (fullTape w)[pos]'hp = .rightEnd :=
                  (fullTape_getElem_rightEnd_iff w hp).mpr hend
                have hmem := twoWayDFAToTwoWayOCN_mem_trans M q .rightEnd
                have htr : (some q, (fullTape w)[pos]'hp, (0 : ℤ), Dir.L, none) ∈
                    (twoWayDFAToTwoWayOCN M).trans := by
                  rw [hR] at hst ⊢
                  simp only [hst] at hmem
                  exact hmem ha
                have hpos0 : 0 < pos := by
                  have hlen : (fullTape w).length = w.length + 2 := by simp
                  omega
                have hpos' : pos - 1 < (fullTape w).length := by omega
                have hmv : movePos (fullTape w).length pos .L = some (pos - 1) :=
                  movePos_L_of_pos hpos0 hpos'
                have hstep1 : (twoWayDFAToTwoWayOCN M).Step (fullTape w)
                    ⟨some q, cnt, pos⟩ ⟨none, cnt, pos - 1⟩ :=
                  ⟨by simp [twoWayDFAToTwoWayOCN], hp, 0, .L, htr, by simp, hmv⟩
                exact ⟨1, ⟨none, cnt, pos - 1⟩,
                  TwoWayOCN.Steps.step hstep1 (TwoWayOCN.Steps.refl _), rfl⟩
              · simp only [hend, ↓reduceIte] at hrun
                have hnotR : (fullTape w)[pos]'hp ≠ .rightEnd := by
                  intro hR
                  exact hend ((fullTape_getElem_rightEnd_iff w hp).mp hR)
                have hmem := twoWayDFAToTwoWayOCN_mem_trans M q ((fullTape w)[pos]'hp)
                have htr : (some q, (fullTape w)[pos]'hp, (0 : ℤ), Dir.R, some q₁) ∈
                    (twoWayDFAToTwoWayOCN M).trans := by
                  cases hsym : (fullTape w)[pos]'hp with
                  | leftEnd => rw [hsym] at hmem hst; simpa [hst] using hmem
                  | sym a => rw [hsym] at hmem hst; simpa [hst] using hmem
                  | rightEnd => exact absurd hsym hnotR
                have hpos' : pos + 1 < (fullTape w).length := by omega
                have hmv : movePos (fullTape w).length pos .R = some (pos + 1) :=
                  movePos_R_of_lt hpos'
                have hstep1 : (twoWayDFAToTwoWayOCN M).Step (fullTape w)
                    ⟨some q, cnt, pos⟩ ⟨some q₁, cnt, pos + 1⟩ :=
                  ⟨by simp [twoWayDFAToTwoWayOCN], hp, 0, .R, htr, by simp, hmv⟩
                obtain ⟨t', c_end, hrest, hqend⟩ := ih q₁ qf (pos + 1) cnt hpos' hrun ha
                exact ⟨t' + 1, c_end, TwoWayOCN.Steps.step hstep1 hrest, hqend⟩

private theorem twoWayDFAToTwoWayOCN_bwd [Fintype Q] [DecidableEq Q]
    [Fintype α] [DecidableEq α] (M : TwoWayDFA Q α) (w : List α) :
    ∀ (t : ℕ) (q : Q) (cnt pos : ℕ) (c_end : OCNCfg (Option Q)),
      pos < (fullTape w).length →
      (twoWayDFAToTwoWayOCN M).Steps (fullTape w) t ⟨some q, cnt, pos⟩ c_end →
      c_end.q = none →
      ∃ t' qf, M.runTape (fullTape w) t' q pos = .exitRight qf ∧ M.accept qf = true := by
  intro t
  induction t with
  | zero =>
      intro q cnt pos c_end _ h hcend
      cases h; simp at hcend
  | succ t ih =>
      intro q cnt pos c_end hp h hcend
      cases h with
      | @step _ _ c₂ _ hst hrest =>
          rcases hst with ⟨_, hp', e, d, htr, _, hmv⟩
          obtain ⟨_, hmatch⟩ :=
            twoWayDFAToTwoWayOCN_step_mem M q ((fullTape w)[pos]'hp') e d c₂.q htr
          cases hsym : (fullTape w)[pos]'hp' with
          | leftEnd =>
              rw [hsym] at hmatch
              cases hms : M.step q .leftEnd with
              | mk q₁ d₁ =>
                  rw [hms] at hmatch
                  cases d₁ with
                  | L => cases hmatch
                  | R =>
                      rcases hmatch with ⟨rfl, hq₂⟩
                      have hz : pos = 0 := (fullTape_getElem_leftEnd_iff w hp').mp hsym
                      have hpos' : c₂.pos < (fullTape w).length := movePos_lt hmv
                      have hlt1 : pos + 1 < (fullTape w).length := by
                        have hlen : (fullTape w).length = w.length + 2 := by simp
                        omega
                      have hc₂pos : c₂.pos = pos + 1 := by
                        rw [movePos_R_of_lt hlt1] at hmv; injection hmv with hmv; exact hmv.symm
                      have hstepTape : M.stepTape (fullTape w) q pos = .running q₁ (pos + 1) := by
                        unfold stepTape
                        have hne : pos + 1 ≠ (fullTape w).length := by
                          have hlen : (fullTape w).length = w.length + 2 := by simp
                          omega
                        simp only [hp, ↓reduceDIte, hsym, hms, hne, ↓reduceIte]
                      cases hc₂_case : c₂ with
                      | mk cq ccnt cpos =>
                          rw [hc₂_case] at hq₂ hc₂pos hpos' hrest
                          dsimp only at hq₂ hc₂pos
                          subst hq₂; subst hc₂pos
                          obtain ⟨t', qf, hrun, ha⟩ := ih q₁ ccnt (pos + 1) c_end hpos' hrest hcend
                          exact ⟨t' + 1, qf, by simp [runTape, hstepTape, hrun], ha⟩
          | sym a =>
              rw [hsym] at hmatch
              cases hms : M.step q (.sym a) with
              | mk q₁ d₁ =>
                  rw [hms] at hmatch
                  rcases hmatch with ⟨rfl, hq₂⟩
                  have hnotL : pos ≠ 0 := fun h0 => by
                    have := (fullTape_getElem_leftEnd_iff w hp').mpr h0
                    rw [this] at hsym; cases hsym
                  have hnotR : pos + 1 ≠ (fullTape w).length := fun hR => by
                    have := (fullTape_getElem_rightEnd_iff w hp').mpr hR
                    rw [this] at hsym; cases hsym
                  have hpos' : c₂.pos < (fullTape w).length := movePos_lt hmv
                  have hstepTape : M.stepTape (fullTape w) q pos = .running q₁ c₂.pos := by
                    unfold stepTape
                    simp only [hp', ↓reduceDIte, hsym, hms]
                    cases d with
                    | L =>
                        have hlt_sub : pos - 1 < (fullTape w).length := by omega
                        have hc₂_sub : c₂.pos = pos - 1 := by
                          rw [movePos_L_of_pos (Nat.pos_of_ne_zero hnotL) hlt_sub] at hmv
                          injection hmv with hmv; exact hmv.symm
                        simp only [hnotL, ↓reduceIte, hc₂_sub]
                    | R =>
                        have hlt_add : pos + 1 < (fullTape w).length := by omega
                        have hc₂_add : c₂.pos = pos + 1 := by
                          rw [movePos_R_of_lt hlt_add] at hmv
                          injection hmv with hmv; exact hmv.symm
                        simp only [hnotR, ↓reduceIte, hc₂_add]
                  cases hc₂_case : c₂ with
                  | mk cq ccnt cpos =>
                      rw [hc₂_case] at hq₂ hpos' hstepTape hrest
                      dsimp only at hq₂
                      subst hq₂
                      obtain ⟨t', qf, hrun, ha⟩ := ih q₁ ccnt cpos c_end hpos' hrest hcend
                      exact ⟨t' + 1, qf, by simp [runTape, hstepTape, hrun], ha⟩
          | rightEnd =>
              rw [hsym] at hmatch
              cases hms : M.step q .rightEnd with
              | mk q₁ d₁ =>
                  rw [hms] at hmatch
                  cases d₁ with
                  | L =>
                      rcases hmatch with ⟨rfl, hq₂⟩
                      have hR : pos + 1 = (fullTape w).length :=
                        (fullTape_getElem_rightEnd_iff w hp').mp hsym
                      have hlen : (fullTape w).length = w.length + 2 := by simp
                      have hnot0 : pos ≠ 0 := by omega
                      have hlt_sub : pos - 1 < (fullTape w).length := by omega
                      have hc₂pos : c₂.pos = pos - 1 := by
                        rw [movePos_L_of_pos (Nat.pos_of_ne_zero hnot0) hlt_sub] at hmv
                        injection hmv with hmv; exact hmv.symm
                      have hpos' : pos - 1 < (fullTape w).length := hlt_sub
                      have hstepTape : M.stepTape (fullTape w) q pos = .running q₁ (pos - 1) := by
                        unfold stepTape
                        simp only [hp, ↓reduceDIte, hsym, hms, hnot0, ↓reduceIte]
                      cases hc₂_case : c₂ with
                      | mk cq ccnt cpos =>
                          rw [hc₂_case] at hq₂ hc₂pos hrest
                          dsimp only at hq₂ hc₂pos
                          subst hq₂; subst hc₂pos
                          obtain ⟨t', qf, hrun, ha⟩ := ih q₁ ccnt (pos - 1) c_end hpos' hrest hcend
                          exact ⟨t' + 1, qf, by simp [runTape, hstepTape, hrun], ha⟩
                  | R =>
                      rcases hmatch with ⟨ha, rfl, hq₂⟩
                      have hR : pos + 1 = (fullTape w).length :=
                        (fullTape_getElem_rightEnd_iff w hp').mp hsym
                      have hstepTape : M.stepTape (fullTape w) q pos = .exitRight q₁ := by
                        unfold stepTape
                        simp only [hp, ↓reduceDIte, hsym, hms, hR, ↓reduceIte]
                      exact ⟨1, q₁, by simp [runTape, hstepTape], ha⟩

/-- **Two-Way DFA Embedding Theorem:** `twoWayDFAToTwoWayOCN M` recognizes the exact language of
`M : TwoWayDFA Q α` (`RS59FiniteAutomataCore`). -/
theorem twoWayDFAToTwoWayOCN_accepts [Fintype Q] [DecidableEq Q]
    [Fintype α] [DecidableEq α] (M : TwoWayDFA Q α) (w : List α) :
    (twoWayDFAToTwoWayOCN M).accepts w ↔ M.accepts w := by
  have h0 : (0 : ℕ) < (fullTape w).length := by simp
  constructor
  · rintro ⟨t, c_end, hrun, hcend⟩
    obtain ⟨t', qf, ht', ha⟩ :=
      twoWayDFAToTwoWayOCN_bwd M w t M.start 0 0 c_end h0 hrun hcend
    exact ⟨t', qf, ht', ha⟩
  · rintro ⟨t, qf, ht, ha⟩
    exact twoWayDFAToTwoWayOCN_fwd M w t M.start qf 0 0 h0 ht ha

/-- **Shepherdson–Rabin–Scott Bridge:** a `2-DFA` embedded as a counter-free `2-DOCN` recognizes
the same language as the one-way crossing-table DFA `shepherdsonDFA M`. -/
theorem twoWayDFAToTwoWayOCN_iff_shepherdson [Fintype Q] [DecidableEq Q]
    [Fintype α] [DecidableEq α] (M : TwoWayDFA Q α) (w : List α) :
    (twoWayDFAToTwoWayOCN M).accepts w ↔ (shepherdsonDFA M).accepts w :=
  (twoWayDFAToTwoWayOCN_accepts M w).trans (shepherdson_2dfa_to_1dfa M w).symm

/-- Every `TwoWayDFA` language belongs to `In2DOCN`. -/
theorem twoWayDFA_in2DOCN [Fintype Q] [DecidableEq Q] [Fintype α] [DecidableEq α]
    (M : TwoWayDFA Q α) : In2DOCN {w | M.accepts w} := by
  refine ⟨Option Q, inferInstance, twoWayDFAToTwoWayOCN M,
    twoWayDFAToTwoWayOCN_wellFormed M, twoWayDFAToTwoWayOCN_isDeterministic M, ?_⟩
  ext w
  exact twoWayDFAToTwoWayOCN_accepts M w

/-! ## Section 4: Canonical Paper Examples (`Example 1` and `Example 2`) -/

/-- Binary alphabet `{a, b}` for Example 1 (`L₁ = {a^n b^n | n : ℕ}`). -/
inductive Ex1Sym where
  -- Symbol `a`.
  | a
  -- Symbol `b`.
  | b
  deriving DecidableEq, Repr

private instance : Fintype Ex1Sym :=
  Fintype.ofEquiv (Fin 2)
    { toFun := fun i => if i.1 = 0 then .a else .b
      invFun := fun s => match s with | .a => ⟨0, by decide⟩ | .b => ⟨1, by decide⟩
      left_inv := fun i => by rcases i with ⟨v, hv⟩; match v, hv with | 0, _ => rfl | 1, _ => rfl
      right_inv := fun s => by cases s <;> rfl }

/-- Control states for the sweeping `2-DOCN` recognizing `{a^n b^n | n : ℕ}` (`Fig. 1`). -/
inductive Ex1State where
  -- Forward pass checking `a^n b^m` with `n ≥ m` (reading `⊢` and `a`).
  | fwdA
  -- Forward pass checking `a^n b^m` with `n ≥ m` (reading `b`).
  | fwdB
  -- Backward reset from `⊣` resetting counter `n - m` to `0` (reading `b`).
  | bwdB
  -- Backward reset reading `a` back to `⊢`.
  | bwdA
  -- Second forward pass walking to `⊣` with counter `0`.
  | fwdSkip
  -- Second backward pass checking `m ≥ n` (reading `b`).
  | revB
  -- Second backward pass reading `a` with `-1` back to `⊢`.
  | revA
  -- Accepting state reached upon returning to `⊢`.
  | acc
  deriving DecidableEq, Repr

private def ex1StateToFin : Ex1State → Fin 8
  | .fwdA => ⟨0, by decide⟩ | .fwdB => ⟨1, by decide⟩
  | .bwdB => ⟨2, by decide⟩ | .bwdA => ⟨3, by decide⟩
  | .fwdSkip => ⟨4, by decide⟩ | .revB => ⟨5, by decide⟩
  | .revA => ⟨6, by decide⟩ | .acc => ⟨7, by decide⟩

private def finToEx1State : Fin 8 → Ex1State
  | ⟨0, _⟩ => .fwdA | ⟨1, _⟩ => .fwdB | ⟨2, _⟩ => .bwdB | ⟨3, _⟩ => .bwdA
  | ⟨4, _⟩ => .fwdSkip | ⟨5, _⟩ => .revB | ⟨6, _⟩ => .revA | ⟨7, _⟩ => .acc

private instance : Fintype Ex1State :=
  Fintype.ofEquiv (Fin 8)
    { toFun := finToEx1State
      invFun := ex1StateToFin
      left_inv := fun i => by rcases i with ⟨v, hv⟩; match v, hv with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
        | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl
      right_inv := fun s => by cases s <;> rfl }

/-- Explicit sweeping `2-DOCN` for `Example 1`: `L₁ = {a^n b^n | n : ℕ}` via counter reset. -/
def ex1OCN : TwoWayOCN Ex1State Ex1Sym where
  qinit := .fwdA
  qacc := .acc
  trans :=
    [ (.fwdA, .leftEnd, 0, .R, .fwdA)
    , (.fwdA, .sym .a, 1, .R, .fwdA)
    , (.fwdA, .sym .b, -1, .R, .fwdB)
    , (.fwdA, .rightEnd, 0, .L, .bwdB)
    , (.fwdB, .sym .b, -1, .R, .fwdB)
    , (.fwdB, .rightEnd, 0, .L, .bwdB)
    , (.bwdB, .sym .b, 1, .L, .bwdB)
    , (.bwdB, .sym .a, -1, .L, .bwdA)
    , (.bwdB, .leftEnd, 0, .R, .fwdSkip)
    , (.bwdA, .sym .a, -1, .L, .bwdA)
    , (.bwdA, .leftEnd, 0, .R, .fwdSkip)
    , (.fwdSkip, .sym .a, 0, .R, .fwdSkip)
    , (.fwdSkip, .sym .b, 0, .R, .fwdSkip)
    , (.fwdSkip, .rightEnd, 0, .L, .revB)
    , (.revB, .sym .b, 1, .L, .revB)
    , (.revB, .sym .a, -1, .L, .revA)
    , (.revB, .leftEnd, 0, .R, .acc)
    , (.revA, .sym .a, -1, .L, .revA)
    , (.revA, .leftEnd, 0, .R, .acc)
    ]

/-- `ex1OCN` is endmarker well-formed. -/
theorem ex1OCN_wellFormed : ex1OCN.IsWellFormed := by
  intro q σ e d q' hmem
  simp only [ex1OCN, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    (cases h; exact ⟨(fun h1 => by first | rfl | cases h1), (fun h1 => by first | rfl | cases h1)⟩)

/-- `ex1OCN` is deterministic (`2-DOCN`). -/
theorem ex1OCN_isDeterministic : ex1OCN.IsDeterministic := by
  intro q σ e₁ d₁ q₁ e₂ d₂ q₂ h₁ h₂
  simp only [ex1OCN, List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
  rcases h₁ with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
    rcases h₂ with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 <;>
    cases h1 <;> cases h2 <;> rfl

/-- `ex1OCN` is sweeping (`IsSweeping`): direction changes occur exclusively at `⊢` or `⊣`. -/
theorem ex1OCN_isSweeping : ex1OCN.IsSweeping := by
  apply TwoWayOCN.isSweeping_of_no_interior_turn
  intro q₁ σ₁ e₁ d₁ q₂ σ₂ e₂ d₂ q₃ h₁ h₂ hd
  simp only [ex1OCN, List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
  rcases h₁ with h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 | h1 <;>
    rcases h₂ with h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 | h2 <;>
    cases h1 <;> cases h2 <;> simp_all

private theorem fullTape_get_zero {α : Type} (w : List α) :
    (fullTape w)[0]'(by simp) = .leftEnd := by
  simp [fullTape, prefixTape]

private theorem fullTape_get_succ {α : Type} (w : List α) {i : ℕ} (hi : i < w.length) :
    (fullTape w)[i + 1]'(by simp; omega) = .sym (w[i]'hi) := by
  simp only [fullTape, prefixTape]
  rw [List.getElem_append_left (by simp [hi])]
  simp

private theorem fullTape_get_last {α : Type} (w : List α) :
    (fullTape w)[w.length + 1]'(by simp) = .rightEnd := by
  simp only [fullTape, prefixTape]
  rw [List.getElem_append_right (by simp)]
  simp

private theorem ex1_fwd_a_run (m n : ℕ) :
    ∀ (k : ℕ), k ≤ m →
      ex1OCN.Steps (fullTape (List.replicate m .a ++ List.replicate n .b)) k
        ⟨.fwdA, 0, 1⟩ ⟨.fwdA, k, k + 1⟩ := by
  intro k hk
  induction k with
  | zero => exact TwoWayOCN.Steps.refl _
  | succ k ih =>
      have hk1 : k ≤ m := Nat.le_of_succ_le hk
      have hprev := ih hk1
      have hlt : k < (List.replicate m Ex1Sym.a ++ List.replicate n Ex1Sym.b).length := by
        simp; omega
      have hsym : (fullTape (List.replicate m Ex1Sym.a ++ List.replicate n Ex1Sym.b))[k + 1]'(by
          simp; omega) = .sym .a := by
        rw [fullTape_get_succ _ hlt]
        congr 1
        rw [List.getElem_append_left (by simp; omega)]
        simp
      have hmv : movePos (fullTape (List.replicate m Ex1Sym.a ++ List.replicate n Ex1Sym.b)).length
          (k + 1) .R = some (k + 2) :=
        movePos_R_of_lt (by simp; omega)
      have hst : ex1OCN.Step (fullTape (List.replicate m .a ++ List.replicate n .b))
          ⟨.fwdA, k, k + 1⟩ ⟨.fwdA, k + 1, k + 2⟩ := by
        refine ⟨by simp [ex1OCN], by simp; omega, 1, .R, ?_, by dsimp only; omega, hmv⟩
        rw [hsym]; simp [ex1OCN]
      exact TwoWayOCN.steps_snoc hprev hst

private theorem ex1_fwd_b_run (n : ℕ) :
    ∀ (j : ℕ), j ≤ n →
      ex1OCN.Steps (fullTape (List.replicate n .a ++ List.replicate n .b)) j
        ⟨.fwdA, n, n + 1⟩ ⟨if j = 0 then .fwdA else .fwdB, n - j, n + j + 1⟩ := by
  intro j hj
  induction j with
  | zero => simp; exact TwoWayOCN.Steps.refl _
  | succ j ih =>
      have hj1 : j ≤ n := Nat.le_of_succ_le hj
      have hprev := ih hj1
      have hlt : n + j < (List.replicate n Ex1Sym.a ++ List.replicate n Ex1Sym.b).length := by
        simp; omega
      have hsym : (fullTape (List.replicate n Ex1Sym.a ++ List.replicate n Ex1Sym.b))[n + j + 1]'(by
          simp; omega) = .sym .b := by
        rw [fullTape_get_succ _ hlt]
        congr 1
        rw [List.getElem_append_right (by simp)]
        simp
      have hmv : movePos (fullTape (List.replicate n Ex1Sym.a ++ List.replicate n Ex1Sym.b)).length
          (n + j + 1) .R = some (n + j + 2) :=
        movePos_R_of_lt (by simp; omega)
      have htr : ((if j = 0 then Ex1State.fwdA else .fwdB), .sym .b, (-1 : ℤ), Dir.R, .fwdB) ∈
          ex1OCN.trans := by
        cases j <;> simp [ex1OCN]
      have hst : ex1OCN.Step (fullTape (List.replicate n .a ++ List.replicate n .b))
          ⟨if j = 0 then .fwdA else .fwdB, n - j, n + j + 1⟩
          ⟨.fwdB, n - (j + 1), n + (j + 1) + 1⟩ := by
        refine ⟨by cases j <;> simp [ex1OCN], by simp; omega, -1, .R, ?_,
          by dsimp only; omega, hmv⟩
        rwa [hsym]
      simpa using TwoWayOCN.steps_snoc hprev hst

private theorem ex1_bwd_b_run (n : ℕ) :
    ∀ (j : ℕ), j ≤ n →
      ex1OCN.Steps (fullTape (List.replicate n .a ++ List.replicate n .b)) j
        ⟨.bwdB, 0, n + n⟩ ⟨.bwdB, j, n + n - j⟩ := by
  intro j hj
  induction j with
  | zero => exact TwoWayOCN.Steps.refl _
  | succ j ih =>
      have hj1 : j ≤ n := Nat.le_of_succ_le hj
      have hprev := ih hj1
      have hidx_lt : n + (n - j - 1) < (List.replicate n Ex1Sym.a ++ List.replicate n Ex1Sym.b).length := by
        simp; omega
      have hpos_eq : n + n - j = (n + (n - j - 1)) + 1 := by omega
      have hsym : (fullTape (List.replicate n Ex1Sym.a ++ List.replicate n Ex1Sym.b))[n + n - j]'(by
          simp; omega) = .sym .b := by
        have hget := fullTape_get_succ _ hidx_lt
        simp only [← hpos_eq] at hget
        rw [hget]
        congr 1
        rw [List.getElem_append_right (by simp)]
        simp
      have hmv : movePos (fullTape (List.replicate n Ex1Sym.a ++ List.replicate n Ex1Sym.b)).length
          (n + n - j) .L = some (n + n - (j + 1)) := by
        have hpos0 : 0 < n + n - j := by omega
        have hlt' : n + n - j - 1 < (fullTape (List.replicate n Ex1Sym.a ++ List.replicate n Ex1Sym.b)).length := by
          simp; omega
        rw [movePos_L_of_pos hpos0 hlt']
        have h_eq : n + n - j - 1 = n + n - (j + 1) := by omega
        rw [h_eq]
      have hst : ex1OCN.Step (fullTape (List.replicate n .a ++ List.replicate n .b))
          ⟨.bwdB, j, n + n - j⟩ ⟨.bwdB, j + 1, n + n - (j + 1)⟩ := by
        refine ⟨by simp [ex1OCN], by simp; omega, 1, .L, ?_, by dsimp only; omega, hmv⟩
        rw [hsym]; simp [ex1OCN]
      exact TwoWayOCN.steps_snoc hprev hst

private theorem ex1_bwd_a_run (n : ℕ) :
    ∀ (j : ℕ), j ≤ n →
      ex1OCN.Steps (fullTape (List.replicate n .a ++ List.replicate n .b)) j
        ⟨.bwdB, n, n⟩ ⟨if j = 0 then .bwdB else .bwdA, n - j, n - j⟩ := by
  intro j hj
  induction j with
  | zero => simp; exact TwoWayOCN.Steps.refl _
  | succ j ih =>
      have hj1 : j ≤ n := Nat.le_of_succ_le hj
      have hprev := ih hj1
      have hidx_lt : (n - j - 1) < (List.replicate n Ex1Sym.a ++ List.replicate n Ex1Sym.b).length := by
        simp; omega
      have hpos_eq : n - j = (n - j - 1) + 1 := by omega
      have hsym : (fullTape (List.replicate n Ex1Sym.a ++ List.replicate n Ex1Sym.b))[n - j]'(by
          simp; omega) = .sym .a := by
        have hget := fullTape_get_succ _ hidx_lt
        simp only [← hpos_eq] at hget
        rw [hget]
        congr 1
        rw [List.getElem_append_left (by simp; omega)]
        simp
      have hmv : movePos (fullTape (List.replicate n Ex1Sym.a ++ List.replicate n Ex1Sym.b)).length
          (n - j) .L = some (n - (j + 1)) := by
        have hpos0 : 0 < n - j := by omega
        have hlt' : n - j - 1 < (fullTape (List.replicate n Ex1Sym.a ++ List.replicate n Ex1Sym.b)).length := by
          simp; omega
        rw [movePos_L_of_pos hpos0 hlt']
        have heq_pos : n - j - 1 = n - (j + 1) := by omega
        rw [heq_pos]
      have htr : ((if j = 0 then Ex1State.bwdB else .bwdA), .sym .a, (-1 : ℤ), Dir.L, .bwdA) ∈
          ex1OCN.trans := by
        cases j <;> simp [ex1OCN]
      have hst : ex1OCN.Step (fullTape (List.replicate n .a ++ List.replicate n .b))
          ⟨if j = 0 then .bwdB else .bwdA, n - j, n - j⟩
          ⟨.bwdA, n - (j + 1), n - (j + 1)⟩ := by
        refine ⟨by cases j <;> simp [ex1OCN], by simp; omega, -1, .L, ?_,
          by dsimp only; omega, hmv⟩
        rwa [hsym]
      simpa using TwoWayOCN.steps_snoc hprev hst

private theorem ex1_fwdSkip_run (w : List Ex1Sym) :
    ∀ (k : ℕ), k ≤ w.length →
      ex1OCN.Steps (fullTape w) k ⟨.fwdSkip, 0, 1⟩ ⟨.fwdSkip, 0, k + 1⟩ := by
  intro k hk
  induction k with
  | zero => exact TwoWayOCN.Steps.refl _
  | succ k ih =>
      have hk1 : k ≤ w.length := Nat.le_of_succ_le hk
      have hprev := ih hk1
      have hlt : k < w.length := hk
      have hsym : (fullTape w)[k + 1]'(by simp; omega) = .sym (w[k]'hlt) :=
        fullTape_get_succ w hlt
      have hmv : movePos (fullTape w).length (k + 1) .R = some (k + 2) :=
        movePos_R_of_lt (by simp; omega)
      have htr : (Ex1State.fwdSkip, .sym (w[k]'hlt), (0 : ℤ), Dir.R, .fwdSkip) ∈ ex1OCN.trans := by
        cases w[k]'hlt <;> simp [ex1OCN]
      have hst : ex1OCN.Step (fullTape w) ⟨.fwdSkip, 0, k + 1⟩ ⟨.fwdSkip, 0, k + 2⟩ :=
        ⟨by simp [ex1OCN], by simp; omega, 0, .R, hsym ▸ htr, rfl, hmv⟩
      exact TwoWayOCN.steps_snoc hprev hst

private theorem ex1_rev_b_run (n : ℕ) :
    ∀ (j : ℕ), j ≤ n →
      ex1OCN.Steps (fullTape (List.replicate n .a ++ List.replicate n .b)) j
        ⟨.revB, 0, n + n⟩ ⟨.revB, j, n + n - j⟩ := by
  intro j hj
  induction j with
  | zero => exact TwoWayOCN.Steps.refl _
  | succ j ih =>
      have hj1 : j ≤ n := Nat.le_of_succ_le hj
      have hprev := ih hj1
      have hidx_lt : n + (n - j - 1) < (List.replicate n Ex1Sym.a ++ List.replicate n Ex1Sym.b).length := by
        simp; omega
      have hpos_eq : n + n - j = (n + (n - j - 1)) + 1 := by omega
      have hsym : (fullTape (List.replicate n Ex1Sym.a ++ List.replicate n Ex1Sym.b))[n + n - j]'(by
          simp; omega) = .sym .b := by
        have hget := fullTape_get_succ _ hidx_lt
        simp only [← hpos_eq] at hget
        rw [hget]
        congr 1
        rw [List.getElem_append_right (by simp)]
        simp
      have hmv : movePos (fullTape (List.replicate n Ex1Sym.a ++ List.replicate n Ex1Sym.b)).length
          (n + n - j) .L = some (n + n - (j + 1)) := by
        have hpos0 : 0 < n + n - j := by omega
        have hlt' : n + n - j - 1 < (fullTape (List.replicate n Ex1Sym.a ++ List.replicate n Ex1Sym.b)).length := by
          simp; omega
        rw [movePos_L_of_pos hpos0 hlt']
        have heq_pos : n + n - j - 1 = n + n - (j + 1) := by omega
        rw [heq_pos]
      have hst : ex1OCN.Step (fullTape (List.replicate n .a ++ List.replicate n .b))
          ⟨.revB, j, n + n - j⟩ ⟨.revB, j + 1, n + n - (j + 1)⟩ := by
        refine ⟨by simp [ex1OCN], by simp; omega, 1, .L, ?_, by dsimp only; omega, hmv⟩
        rw [hsym]; simp [ex1OCN]
      exact TwoWayOCN.steps_snoc hprev hst

private theorem ex1_rev_a_run (n : ℕ) :
    ∀ (j : ℕ), j ≤ n →
      ex1OCN.Steps (fullTape (List.replicate n .a ++ List.replicate n .b)) j
        ⟨.revB, n, n⟩ ⟨if j = 0 then .revB else .revA, n - j, n - j⟩ := by
  intro j hj
  induction j with
  | zero => simp; exact TwoWayOCN.Steps.refl _
  | succ j ih =>
      have hj1 : j ≤ n := Nat.le_of_succ_le hj
      have hprev := ih hj1
      have hidx_lt : (n - j - 1) < (List.replicate n Ex1Sym.a ++ List.replicate n Ex1Sym.b).length := by
        simp; omega
      have hpos_eq : n - j = (n - j - 1) + 1 := by omega
      have hsym : (fullTape (List.replicate n Ex1Sym.a ++ List.replicate n Ex1Sym.b))[n - j]'(by
          simp; omega) = .sym .a := by
        have hget := fullTape_get_succ _ hidx_lt
        simp only [← hpos_eq] at hget
        rw [hget]
        congr 1
        rw [List.getElem_append_left (by simp; omega)]
        simp
      have hmv : movePos (fullTape (List.replicate n Ex1Sym.a ++ List.replicate n Ex1Sym.b)).length
          (n - j) .L = some (n - (j + 1)) := by
        have hpos0 : 0 < n - j := by omega
        have hlt' : n - j - 1 < (fullTape (List.replicate n Ex1Sym.a ++ List.replicate n Ex1Sym.b)).length := by
          simp; omega
        rw [movePos_L_of_pos hpos0 hlt']
        have heq_pos : n - j - 1 = n - (j + 1) := by omega
        rw [heq_pos]
      have htr : ((if j = 0 then Ex1State.revB else .revA), .sym .a, (-1 : ℤ), Dir.L, .revA) ∈
          ex1OCN.trans := by
        cases j <;> simp [ex1OCN]
      have hst : ex1OCN.Step (fullTape (List.replicate n .a ++ List.replicate n .b))
          ⟨if j = 0 then .revB else .revA, n - j, n - j⟩
          ⟨.revA, n - (j + 1), n - (j + 1)⟩ := by
        refine ⟨by cases j <;> simp [ex1OCN], by simp; omega, -1, .L, ?_,
          by dsimp only; omega, hmv⟩
        rwa [hsym]
      simpa using TwoWayOCN.steps_snoc hprev hst

private theorem ex1_complete (n : ℕ) :
    ex1OCN.accepts (List.replicate n .a ++ List.replicate n .b) := by
  let w := List.replicate n Ex1Sym.a ++ List.replicate n Ex1Sym.b
  have hlen : w.length = n + n := by simp [w]
  have hs0 : ex1OCN.Step (fullTape w) ⟨.fwdA, 0, 0⟩ ⟨.fwdA, 0, 1⟩ := by
    refine ⟨by simp [ex1OCN], by simp, 0, .R, ?_, rfl, movePos_R_of_lt (by simp)⟩
    rw [fullTape_get_zero]; simp [ex1OCN]
  have hfa := ex1_fwd_a_run n n n (le_refl n)
  have hfb := ex1_fwd_b_run n n (le_refl n)
  have hturn1 : ex1OCN.Step (fullTape w)
      ⟨if n = 0 then .fwdA else .fwdB, 0, n + n + 1⟩ ⟨.bwdB, 0, n + n⟩ := by
    have htr : ((if n = 0 then Ex1State.fwdA else .fwdB), .rightEnd, (0 : ℤ), Dir.L, .bwdB) ∈
        ex1OCN.trans := by
      cases n <;> simp [ex1OCN]
    have hsym : (fullTape w)[n + n + 1]'(by simp [hlen]) = .rightEnd := by
      simpa [hlen] using fullTape_get_last w
    have hmv : movePos (fullTape w).length (n + n + 1) .L = some (n + n) := by
      rw [movePos_L_of_pos (by omega) (by simp [hlen])]
      simp
    refine ⟨by cases n <;> simp [ex1OCN], by simp [hlen], 0, .L, ?_, by simp, hmv⟩
    rwa [hsym]
  have hbb := ex1_bwd_b_run n n (le_refl n)
  have hba := ex1_bwd_a_run n n (le_refl n)
  have hturn2 : ex1OCN.Step (fullTape w)
      ⟨if n = 0 then .bwdB else .bwdA, 0, 0⟩ ⟨.fwdSkip, 0, 1⟩ := by
    have htr : ((if n = 0 then Ex1State.bwdB else .bwdA), .leftEnd, (0 : ℤ), Dir.R, .fwdSkip) ∈
        ex1OCN.trans := by
      cases n <;> simp [ex1OCN]
    refine ⟨by cases n <;> simp [ex1OCN], by simp, 0, .R, ?_, by simp, movePos_R_of_lt (by simp)⟩
    rwa [fullTape_get_zero]
  have hfsk := ex1_fwdSkip_run w w.length (le_refl _)
  have hturn3 : ex1OCN.Step (fullTape w) ⟨.fwdSkip, 0, n + n + 1⟩ ⟨.revB, 0, n + n⟩ := by
    have hsym : (fullTape w)[n + n + 1]'(by simp [hlen]) = .rightEnd := by
      simpa [hlen] using fullTape_get_last w
    have hmv : movePos (fullTape w).length (n + n + 1) .L = some (n + n) := by
      rw [movePos_L_of_pos (by omega) (by simp [hlen])]
      simp
    refine ⟨by simp [ex1OCN], by simp [hlen], 0, .L, ?_, by simp, hmv⟩
    rw [hsym]; simp [ex1OCN]
  have hrb := ex1_rev_b_run n n (le_refl n)
  have hra := ex1_rev_a_run n n (le_refl n)
  have hturn4 : ex1OCN.Step (fullTape w)
      ⟨if n = 0 then .revB else .revA, 0, 0⟩ ⟨.acc, 0, 1⟩ := by
    have htr : ((if n = 0 then Ex1State.revB else .revA), .leftEnd, (0 : ℤ), Dir.R, .acc) ∈
        ex1OCN.trans := by
      cases n <;> simp [ex1OCN]
    refine ⟨by cases n <;> simp [ex1OCN], by simp, 0, .R, ?_, by simp, movePos_R_of_lt (by simp)⟩
    rwa [fullTape_get_zero]
  have h1 : ex1OCN.Steps (fullTape w) (1 + n) ⟨.fwdA, 0, 0⟩ ⟨.fwdA, n, n + 1⟩ := by
    rw [Nat.add_comm 1 n]
    exact TwoWayOCN.Steps.step hs0 hfa
  have h2 : ex1OCN.Steps (fullTape w) ((1 + n) + n) ⟨.fwdA, 0, 0⟩
      ⟨if n = 0 then .fwdA else .fwdB, 0, n + n + 1⟩ := by
    have hfb' : ex1OCN.Steps (fullTape w) n ⟨.fwdA, n, n + 1⟩
        ⟨if n = 0 then .fwdA else .fwdB, 0, n + n + 1⟩ := by
      simpa [Nat.sub_self, Nat.add_assoc] using hfb
    exact TwoWayOCN.steps_trans h1 hfb'
  have h3 : ex1OCN.Steps (fullTape w) ((1 + n) + n + 1) ⟨.fwdA, 0, 0⟩ ⟨.bwdB, 0, n + n⟩ :=
    TwoWayOCN.steps_snoc h2 hturn1
  have h4 : ex1OCN.Steps (fullTape w) (((1 + n) + n + 1) + n) ⟨.fwdA, 0, 0⟩ ⟨.bwdB, n, n⟩ := by
    have hbb' : ex1OCN.Steps (fullTape w) n ⟨.bwdB, 0, n + n⟩ ⟨.bwdB, n, n⟩ := by
      simpa [Nat.add_sub_cancel] using hbb
    exact TwoWayOCN.steps_trans h3 hbb'
  have h5 : ex1OCN.Steps (fullTape w) ((((1 + n) + n + 1) + n) + n) ⟨.fwdA, 0, 0⟩
      ⟨if n = 0 then .bwdB else .bwdA, 0, 0⟩ := by
    have hba' : ex1OCN.Steps (fullTape w) n ⟨.bwdB, n, n⟩
        ⟨if n = 0 then .bwdB else .bwdA, 0, 0⟩ := by
      simpa [Nat.sub_self] using hba
    exact TwoWayOCN.steps_trans h4 hba'
  have h6 := TwoWayOCN.steps_snoc h5 hturn2
  have h7 : ex1OCN.Steps (fullTape w) ((((((1 + n) + n + 1) + n) + n) + 1) + w.length)
      ⟨.fwdA, 0, 0⟩ ⟨.fwdSkip, 0, n + n + 1⟩ := by
    have hfsk' : ex1OCN.Steps (fullTape w) w.length ⟨.fwdSkip, 0, 1⟩
        ⟨.fwdSkip, 0, n + n + 1⟩ := by
      simpa [hlen] using hfsk
    exact TwoWayOCN.steps_trans h6 hfsk'
  have h8 := TwoWayOCN.steps_snoc h7 hturn3
  have h9 : ex1OCN.Steps (fullTape w) (((((((1 + n) + n + 1) + n) + n) + 1) + w.length + 1) + n)
      ⟨.fwdA, 0, 0⟩ ⟨.revB, n, n⟩ := by
    have hrb' : ex1OCN.Steps (fullTape w) n ⟨.revB, 0, n + n⟩ ⟨.revB, n, n⟩ := by
      simpa [Nat.add_sub_cancel] using hrb
    exact TwoWayOCN.steps_trans h8 hrb'
  have h10 : ex1OCN.Steps (fullTape w)
      ((((((((1 + n) + n + 1) + n) + n) + 1) + w.length + 1) + n) + n) ⟨.fwdA, 0, 0⟩
      ⟨if n = 0 then .revB else .revA, 0, 0⟩ := by
    have hra' : ex1OCN.Steps (fullTape w) n ⟨.revB, n, n⟩
        ⟨if n = 0 then .revB else .revA, 0, 0⟩ := by
      simpa [Nat.sub_self] using hra
    exact TwoWayOCN.steps_trans h9 hra'
  exact ⟨_, ⟨.acc, 0, 1⟩, TwoWayOCN.steps_snoc h10 hturn4, rfl⟩

-- Helper counting `a` and `b` in a prefix of `w`.
private def countEx1 (s : Ex1Sym) (w : List Ex1Sym) : ℕ :=
  w.count s

private def Ex1PhaseInv (w : List Ex1Sym) (c : OCNCfg Ex1State) : Prop :=
  c.pos < (fullTape w).length ∧
  match c.q with
  | .fwdA =>
      (c.pos = 0 ∧ c.cnt = 0) ∨
      (1 ≤ c.pos ∧ ∀ i < c.pos - 1, ∃ hi : i < w.length, w[i]'hi = .a) ∧
        c.cnt = c.pos - 1
  | .fwdB =>
      2 ≤ c.pos ∧
      ∃ m n, w.take (c.pos - 1) = List.replicate m .a ++ List.replicate n .b ∧
        c.cnt + n = m
  | .bwdB =>
      ∃ m n, w = List.replicate m .a ++ List.replicate n .b ∧ n ≤ m ∧
        m ≤ c.pos ∧ c.pos ≤ m + n ∧ c.cnt + (c.pos - m) = m
  | .bwdA =>
      ∃ m n, w = List.replicate m .a ++ List.replicate n .b ∧ n ≤ m ∧
        c.pos ≤ m ∧ c.cnt = c.pos
  | .fwdSkip =>
      ∃ m n, w = List.replicate m .a ++ List.replicate n .b ∧ n ≤ m ∧
        1 ≤ c.pos ∧ c.cnt = 0
  | .revB =>
      ∃ m n, w = List.replicate m .a ++ List.replicate n .b ∧ n ≤ m ∧
        m ≤ c.pos ∧ c.pos ≤ m + n ∧ c.cnt + c.pos = m + n
  | .revA =>
      ∃ m n, w = List.replicate m .a ++ List.replicate n .b ∧ n ≤ m ∧
        c.pos ≤ m ∧ c.cnt + m = n + c.pos
  | .acc =>
      ∃ n, w = List.replicate n .a ++ List.replicate n .b

private theorem take_append_singleton_of_lt {α : Type} :
    ∀ (w : List α) {k : ℕ} (hk : k < w.length), w.take (k + 1) = w.take k ++ [w[k]'hk]
  | [], _, hk => by cases hk
  | _ :: _, 0, _ => by simp
  | x :: xs, k + 1, hk => by
      simp only [List.take_succ_cons, List.getElem_cons_succ, List.cons_append]
      exact congrArg (x :: ·) (take_append_singleton_of_lt xs (Nat.lt_of_succ_lt_succ hk))

private theorem fullTape_get_of_pos {α : Type} (w : List α) {pos : ℕ}
    (hp : pos < (fullTape w).length) (h0 : pos ≠ 0) (hR : pos + 1 ≠ (fullTape w).length) :
    ∃ hk : pos - 1 < w.length, (fullTape w)[pos]'hp = .sym (w[pos - 1]'hk) := by
  have hlen : (fullTape w).length = w.length + 2 := by simp
  have hk : pos - 1 < w.length := by omega
  refine ⟨hk, ?_⟩
  have hget := fullTape_get_succ w hk
  have hpos : (pos - 1) + 1 = pos := by omega
  simp only [hpos] at hget
  exact hget

private theorem movePos_eq_R {len pos pos' : ℕ} (h : movePos len pos .R = some pos') :
    pos' = pos + 1 := by
  simp only [movePos] at h
  split_ifs at h
  exact (Option.some.inj h).symm

private theorem movePos_eq_L {len pos pos' : ℕ} (h : movePos len pos .L = some pos') :
    pos ≠ 0 ∧ pos' = pos - 1 := by
  simp only [movePos] at h
  split_ifs at h with h0
  exact ⟨h0, (Option.some.inj h).symm⟩

private theorem ex1_phase_inv_step (w : List Ex1Sym) {c₁ c₂ : OCNCfg Ex1State}
    (hinv : Ex1PhaseInv w c₁) (hst : ex1OCN.Step (fullTape w) c₁ c₂) :
    Ex1PhaseInv w c₂ := by
  rcases hinv with ⟨hp1, hq1⟩
  have hp2 : c₂.pos < (fullTape w).length := TwoWayOCN.step_pos_lt hst
  refine ⟨hp2, ?_⟩
  rcases hst with ⟨hacc, hp, e, d, htr, he, hmv⟩
  have hlen : (fullTape w).length = w.length + 2 := by simp
  simp only [ex1OCN, List.mem_cons, List.not_mem_nil, or_false] at htr
  rcases htr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · -- (fwdA, leftEnd, 0, R, fwdA)
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hq1_eq, hsym, rfl, rfl, hq2_eq⟩
    rw [hq1_eq] at hq1; rw [hq2_eq]; dsimp only at hq1 ⊢
    have hpos0 : c₁.pos = 0 := (fullTape_getElem_leftEnd_iff w hp).mp hsym
    have hcnt0 : c₁.cnt = 0 := by
      rcases hq1 with ⟨_, hc⟩ | ⟨h1, _⟩
      · exact hc
      · omega
    have hc₂p : c₂.pos = 1 := by have := movePos_eq_R hmv; omega
    right; refine ⟨⟨by omega, fun i hi => by omega⟩, by omega⟩
  · -- (fwdA, sym a, 1, R, fwdA)
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hq1_eq, hsym, rfl, rfl, hq2_eq⟩
    rw [hq1_eq] at hq1; rw [hq2_eq]; dsimp only at hq1 ⊢
    rcases hq1 with ⟨h0, _⟩ | ⟨⟨h1, hpref⟩, hcnt⟩
    · have hL := (fullTape_getElem_leftEnd_iff w hp).mpr h0
      rw [hL] at hsym; cases hsym
    · have hpos0 : c₁.pos ≠ 0 := by omega
      have hposR : c₁.pos + 1 ≠ (fullTape w).length := fun hR => by
        have hEq := (fullTape_getElem_rightEnd_iff w hp).mpr hR
        rw [hEq] at hsym; cases hsym
      obtain ⟨hkw, hget⟩ := fullTape_get_of_pos w hp hpos0 hposR
      have hwa : w[c₁.pos - 1]'hkw = .a :=
        TapeSym.sym.inj (hget.symm.trans hsym)
      have hc₂p : c₂.pos = c₁.pos + 1 := movePos_eq_R hmv
      right
      refine ⟨⟨by omega, fun i hi => ?_⟩, by omega⟩
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by omega : i < (c₁.pos - 1) + 1)) with hilt | rfl
      · exact hpref i hilt
      · exact ⟨hkw, hwa⟩
  · -- (fwdA, sym b, -1, R, fwdB)
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hq1_eq, hsym, rfl, rfl, hq2_eq⟩
    rw [hq1_eq] at hq1; rw [hq2_eq]; dsimp only at hq1 ⊢
    rcases hq1 with ⟨h0, _⟩ | ⟨⟨h1, hpref⟩, hcnt⟩
    · have hL := (fullTape_getElem_leftEnd_iff w hp).mpr h0
      rw [hL] at hsym; cases hsym
    · have hpos0 : c₁.pos ≠ 0 := by omega
      have hposR : c₁.pos + 1 ≠ (fullTape w).length := fun hR => by
        have hEq := (fullTape_getElem_rightEnd_iff w hp).mpr hR
        rw [hEq] at hsym; cases hsym
      obtain ⟨hkw, hget⟩ := fullTape_get_of_pos w hp hpos0 hposR
      have hwb : w[c₁.pos - 1]'hkw = .b :=
        TapeSym.sym.inj (hget.symm.trans hsym)
      have hc₂p : c₂.pos = c₁.pos + 1 := movePos_eq_R hmv
      have htake_a : w.take (c₁.pos - 1) = List.replicate (c₁.pos - 1) .a := by
        apply List.ext_getElem
        · simp [hkw.le]
        · intro i hi1 _
          obtain ⟨_, hia⟩ := hpref i (by simp at hi1; exact hi1.1)
          simp [hia]
      refine ⟨by omega, c₁.pos - 1, 1, ?_, by omega⟩
      rw [show c₂.pos - 1 = (c₁.pos - 1) + 1 by omega, take_append_singleton_of_lt w hkw,
        htake_a, hwb]
      simp
  · -- (fwdA, rightEnd, 0, L, bwdB)
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hq1_eq, hsym, rfl, rfl, hq2_eq⟩
    rw [hq1_eq] at hq1; rw [hq2_eq]; dsimp only at hq1 ⊢
    have hR := (fullTape_getElem_rightEnd_iff w hp).mp hsym
    have hpos_eq : c₁.pos = w.length + 1 := by omega
    rcases hq1 with ⟨h0, _⟩ | ⟨⟨h1, hpref⟩, hcnt⟩
    · omega
    · have hwa : w = List.replicate w.length .a := by
        apply List.ext_getElem
        · simp
        · intro i hi1 _
          obtain ⟨_, hia⟩ := hpref i (by omega)
          simp [hia]
      have ⟨_, hc₂p⟩ := movePos_eq_L hmv
      exact ⟨w.length, 0, by simpa using hwa, Nat.zero_le _, by omega, by omega, by omega⟩
  · -- (fwdB, sym b, -1, R, fwdB)
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hq1_eq, hsym, rfl, rfl, hq2_eq⟩
    rw [hq1_eq] at hq1; rw [hq2_eq]; dsimp only at hq1 ⊢
    rcases hq1 with ⟨h2, m, n, htake, hcnt⟩
    have hpos0 : c₁.pos ≠ 0 := by omega
    have hposR : c₁.pos + 1 ≠ (fullTape w).length := fun hR => by
      have hEq := (fullTape_getElem_rightEnd_iff w hp).mpr hR
      rw [hEq] at hsym; cases hsym
    obtain ⟨hkw, hget⟩ := fullTape_get_of_pos w hp hpos0 hposR
    have hwb : w[c₁.pos - 1]'hkw = .b :=
      TapeSym.sym.inj (hget.symm.trans hsym)
    have hc₂p : c₂.pos = c₁.pos + 1 := movePos_eq_R hmv
    refine ⟨by omega, m, n + 1, ?_, by omega⟩
    rw [show c₂.pos - 1 = (c₁.pos - 1) + 1 by omega, take_append_singleton_of_lt w hkw,
      htake, hwb, List.append_assoc,
      show [Ex1Sym.b] = List.replicate 1 Ex1Sym.b from rfl, ← List.replicate_add]
  · -- (fwdB, rightEnd, 0, L, bwdB)
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hq1_eq, hsym, rfl, rfl, hq2_eq⟩
    rw [hq1_eq] at hq1; rw [hq2_eq]; dsimp only at hq1 ⊢
    rcases hq1 with ⟨h2, m, n, htake, hcnt⟩
    have hR := (fullTape_getElem_rightEnd_iff w hp).mp hsym
    have hpos_eq : c₁.pos = w.length + 1 := by omega
    have hw_eq : w = List.replicate m .a ++ List.replicate n .b := by
      have htake' : w.take w.length = w := List.take_length
      rw [show c₁.pos - 1 = w.length by omega, htake'] at htake
      exact htake
    have hlen_w : w.length = m + n := by rw [hw_eq]; simp
    have ⟨_, hc₂p⟩ := movePos_eq_L hmv
    exact ⟨m, n, hw_eq, by omega, by omega, by omega, by omega⟩
  · -- (bwdB, sym b, 1, L, bwdB)
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hq1_eq, hsym, rfl, rfl, hq2_eq⟩
    rw [hq1_eq] at hq1; rw [hq2_eq]; dsimp only at hq1 ⊢
    rcases hq1 with ⟨m, n, hw, hnm, hmle, hlemn, hcnt⟩
    have hpos0 : c₁.pos ≠ 0 := fun h0 => by
      have hEq := (fullTape_getElem_leftEnd_iff w hp).mpr h0
      rw [hEq] at hsym; cases hsym
    have hposR : c₁.pos + 1 ≠ (fullTape w).length := fun hR => by
      have hEq := (fullTape_getElem_rightEnd_iff w hp).mpr hR
      rw [hEq] at hsym; cases hsym
    obtain ⟨hkw, hget⟩ := fullTape_get_of_pos w hp hpos0 hposR
    have hwb : w[c₁.pos - 1]'hkw = .b :=
      TapeSym.sym.inj (hget.symm.trans hsym)
    have hgt_m : m < c₁.pos := by
      by_contra hle_m
      have hlt_m : c₁.pos - 1 < m := by omega
      have hwa : w[c₁.pos - 1]'hkw = .a := by
        subst hw; rw [List.getElem_append_left (by simp [hlt_m])]; simp
      rw [hwa] at hwb; cases hwb
    have ⟨_, hc₂p⟩ := movePos_eq_L hmv
    exact ⟨m, n, hw, hnm, by omega, by omega, by omega⟩
  · -- (bwdB, sym a, -1, L, bwdA)
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hq1_eq, hsym, rfl, rfl, hq2_eq⟩
    rw [hq1_eq] at hq1; rw [hq2_eq]; dsimp only at hq1 ⊢
    rcases hq1 with ⟨m, n, hw, hnm, hmle, hlemn, hcnt⟩
    have hpos0 : c₁.pos ≠ 0 := fun h0 => by
      have hEq := (fullTape_getElem_leftEnd_iff w hp).mpr h0
      rw [hEq] at hsym; cases hsym
    have hposR : c₁.pos + 1 ≠ (fullTape w).length := fun hR => by
      have hEq := (fullTape_getElem_rightEnd_iff w hp).mpr hR
      rw [hEq] at hsym; cases hsym
    obtain ⟨hkw, hget⟩ := fullTape_get_of_pos w hp hpos0 hposR
    have hwa : w[c₁.pos - 1]'hkw = .a :=
      TapeSym.sym.inj (hget.symm.trans hsym)
    have hpos_le_m : c₁.pos ≤ m := by
      by_contra hgt_m
      have hm_le : m ≤ c₁.pos - 1 := by omega
      have hwb : w[c₁.pos - 1]'hkw = .b := by
        subst hw; rw [List.getElem_append_right (by simp [hm_le])]; simp
      rw [hwa] at hwb; cases hwb
    have hm_eq : c₁.pos = m := by omega
    have ⟨_, hc₂p⟩ := movePos_eq_L hmv
    exact ⟨m, n, hw, hnm, by omega, by omega⟩
  · -- (bwdB, leftEnd, 0, R, fwdSkip)
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hq1_eq, hsym, rfl, rfl, hq2_eq⟩
    rw [hq1_eq] at hq1; rw [hq2_eq]; dsimp only at hq1 ⊢
    rcases hq1 with ⟨m, n, hw, hnm, hmle, hlemn, hcnt⟩
    have h0 := (fullTape_getElem_leftEnd_iff w hp).mp hsym
    have hc₂p : c₂.pos = 1 := by have := movePos_eq_R hmv; omega
    exact ⟨m, n, hw, hnm, by omega, by omega⟩
  · -- (bwdA, sym a, -1, L, bwdA)
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hq1_eq, hsym, rfl, rfl, hq2_eq⟩
    rw [hq1_eq] at hq1; rw [hq2_eq]; dsimp only at hq1 ⊢
    rcases hq1 with ⟨m, n, hw, hnm, hlem, hcnt⟩
    have hpos0 : c₁.pos ≠ 0 := fun h0 => by
      have hEq := (fullTape_getElem_leftEnd_iff w hp).mpr h0
      rw [hEq] at hsym; cases hsym
    have ⟨_, hc₂p⟩ := movePos_eq_L hmv
    exact ⟨m, n, hw, hnm, by omega, by omega⟩
  · -- (bwdA, leftEnd, 0, R, fwdSkip)
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hq1_eq, hsym, rfl, rfl, hq2_eq⟩
    rw [hq1_eq] at hq1; rw [hq2_eq]; dsimp only at hq1 ⊢
    rcases hq1 with ⟨m, n, hw, hnm, hlem, hcnt⟩
    have h0 := (fullTape_getElem_leftEnd_iff w hp).mp hsym
    have hc₂p : c₂.pos = 1 := by have := movePos_eq_R hmv; omega
    exact ⟨m, n, hw, hnm, by omega, by omega⟩
  · -- (fwdSkip, sym a, 0, R, fwdSkip)
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hq1_eq, hsym, rfl, rfl, hq2_eq⟩
    rw [hq1_eq] at hq1; rw [hq2_eq]; dsimp only at hq1 ⊢
    rcases hq1 with ⟨m, n, hw, hnm, h1, hcnt⟩
    have hc₂p : c₂.pos = c₁.pos + 1 := movePos_eq_R hmv
    exact ⟨m, n, hw, hnm, by omega, by omega⟩
  · -- (fwdSkip, sym b, 0, R, fwdSkip)
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hq1_eq, hsym, rfl, rfl, hq2_eq⟩
    rw [hq1_eq] at hq1; rw [hq2_eq]; dsimp only at hq1 ⊢
    rcases hq1 with ⟨m, n, hw, hnm, h1, hcnt⟩
    have hc₂p : c₂.pos = c₁.pos + 1 := movePos_eq_R hmv
    exact ⟨m, n, hw, hnm, by omega, by omega⟩
  · -- (fwdSkip, rightEnd, 0, L, revB)
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hq1_eq, hsym, rfl, rfl, hq2_eq⟩
    rw [hq1_eq] at hq1; rw [hq2_eq]; dsimp only at hq1 ⊢
    rcases hq1 with ⟨m, n, hw, hnm, _, hcnt⟩
    have hR := (fullTape_getElem_rightEnd_iff w hp).mp hsym
    have hlen_w : w.length = m + n := by rw [hw]; simp
    have hpos_eq : c₁.pos = m + n + 1 := by omega
    have ⟨_, hc₂p⟩ := movePos_eq_L hmv
    exact ⟨m, n, hw, hnm, by omega, by omega, by omega⟩
  · -- (revB, sym b, 1, L, revB)
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hq1_eq, hsym, rfl, rfl, hq2_eq⟩
    rw [hq1_eq] at hq1; rw [hq2_eq]; dsimp only at hq1 ⊢
    rcases hq1 with ⟨m, n, hw, hnm, hmle, hlemn, hcnt⟩
    have hpos0 : c₁.pos ≠ 0 := fun h0 => by
      have hEq := (fullTape_getElem_leftEnd_iff w hp).mpr h0
      rw [hEq] at hsym; cases hsym
    have hposR : c₁.pos + 1 ≠ (fullTape w).length := fun hR => by
      have hEq := (fullTape_getElem_rightEnd_iff w hp).mpr hR
      rw [hEq] at hsym; cases hsym
    obtain ⟨hkw, hget⟩ := fullTape_get_of_pos w hp hpos0 hposR
    have hwb : w[c₁.pos - 1]'hkw = .b :=
      TapeSym.sym.inj (hget.symm.trans hsym)
    have hgt_m : m < c₁.pos := by
      by_contra hle_m
      have hlt_m : c₁.pos - 1 < m := by omega
      have hwa : w[c₁.pos - 1]'hkw = .a := by
        subst hw; rw [List.getElem_append_left (by simp [hlt_m])]; simp
      rw [hwa] at hwb; cases hwb
    have ⟨_, hc₂p⟩ := movePos_eq_L hmv
    exact ⟨m, n, hw, hnm, by omega, by omega, by omega⟩
  · -- (revB, sym a, -1, L, revA)
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hq1_eq, hsym, rfl, rfl, hq2_eq⟩
    rw [hq1_eq] at hq1; rw [hq2_eq]; dsimp only at hq1 ⊢
    rcases hq1 with ⟨m, n, hw, hnm, hmle, hlemn, hcnt⟩
    have hpos0 : c₁.pos ≠ 0 := fun h0 => by
      have hEq := (fullTape_getElem_leftEnd_iff w hp).mpr h0
      rw [hEq] at hsym; cases hsym
    have hposR : c₁.pos + 1 ≠ (fullTape w).length := fun hR => by
      have hEq := (fullTape_getElem_rightEnd_iff w hp).mpr hR
      rw [hEq] at hsym; cases hsym
    obtain ⟨hkw, hget⟩ := fullTape_get_of_pos w hp hpos0 hposR
    have hwa : w[c₁.pos - 1]'hkw = .a :=
      TapeSym.sym.inj (hget.symm.trans hsym)
    have hpos_le_m : c₁.pos ≤ m := by
      by_contra hgt_m
      have hm_le : m ≤ c₁.pos - 1 := by omega
      have hwb : w[c₁.pos - 1]'hkw = .b := by
        subst hw; rw [List.getElem_append_right (by simp [hm_le])]; simp
      rw [hwa] at hwb; cases hwb
    have hm_eq : c₁.pos = m := by omega
    have ⟨_, hc₂p⟩ := movePos_eq_L hmv
    exact ⟨m, n, hw, hnm, by omega, by omega⟩
  · -- (revB, leftEnd, 0, R, acc)
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hq1_eq, hsym, rfl, rfl, hq2_eq⟩
    rw [hq1_eq] at hq1; rw [hq2_eq]; dsimp only at hq1 ⊢
    rcases hq1 with ⟨m, n, hw, hnm, hmle, hlemn, hcnt⟩
    have h0 := (fullTape_getElem_leftEnd_iff w hp).mp hsym
    have hm0 : m = 0 := by omega
    have hn0 : n = 0 := by omega
    subst hm0; subst hn0
    exact ⟨0, by simpa using hw⟩
  · -- (revA, sym a, -1, L, revA)
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hq1_eq, hsym, rfl, rfl, hq2_eq⟩
    rw [hq1_eq] at hq1; rw [hq2_eq]; dsimp only at hq1 ⊢
    rcases hq1 with ⟨m, n, hw, hnm, hlem, hcnt⟩
    have hpos0 : c₁.pos ≠ 0 := fun h0 => by
      have hEq := (fullTape_getElem_leftEnd_iff w hp).mpr h0
      rw [hEq] at hsym; cases hsym
    have ⟨_, hc₂p⟩ := movePos_eq_L hmv
    exact ⟨m, n, hw, hnm, by omega, by omega⟩
  · -- (revA, leftEnd, 0, R, acc)
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hq1_eq, hsym, rfl, rfl, hq2_eq⟩
    rw [hq1_eq] at hq1; rw [hq2_eq]; dsimp only at hq1 ⊢
    rcases hq1 with ⟨m, n, hw, hnm, hlem, hcnt⟩
    have h0 := (fullTape_getElem_leftEnd_iff w hp).mp hsym
    have hmn : m = n := by omega
    subst hmn
    exact ⟨m, hw⟩

/-- **Example 1 (`ex1OCN_language`):** `ex1OCN` recognizes `{a^n b^n | n : ℕ}` in sweeping `2-DOCN`. -/
theorem ex1OCN_language :
    ex1OCN.language = {w | ∃ n : ℕ, w = List.replicate n .a ++ List.replicate n .b} := by
  ext w
  constructor
  · rintro ⟨t, c_end, hsteps, hcend⟩
    have hinit : Ex1PhaseInv w ⟨.fwdA, 0, 0⟩ := ⟨by simp, Or.inl ⟨rfl, rfl⟩⟩
    have hinv : Ex1PhaseInv w c_end := by
      have aux : ∀ {m} {c₁ c₂ : OCNCfg Ex1State},
          ex1OCN.Steps (fullTape w) m c₁ c₂ → Ex1PhaseInv w c₁ → Ex1PhaseInv w c₂ := by
        intro m c₁ c₂ hs
        induction hs with
        | refl _ => exact id
        | step hst _ ih => exact fun hi => ih (ex1_phase_inv_step w hi hst)
      exact aux hsteps hinit
    rcases hinv with ⟨_, hq⟩
    have hqacc : c_end.q = .acc := hcend
    rw [hqacc] at hq
    exact hq
  · rintro ⟨n, rfl⟩
    exact ex1_complete n

/-- **Example 1 Membership (`ex1_anbn_in_2DOCN`):** `{a^n b^n | n : ℕ}` is recognized by a
sweeping `2-DOCN`. -/
theorem ex1_anbn_in_2DOCN :
    InSweeping2DOCN {w : List Ex1Sym | ∃ n : ℕ, w = List.replicate n .a ++ List.replicate n .b} :=
  ⟨Ex1State, inferInstance, ex1OCN, ex1OCN_wellFormed, ex1OCN_isDeterministic,
    ex1OCN_isSweeping, ex1OCN_language⟩

/-- Alphabet `{a, #}` for Example 2 (`L₂`). -/
inductive Ex2Sym where
  -- Symbol `a`.
  | a
  -- Separator symbol `#`.
  | hash
  deriving DecidableEq, Repr

private instance : Fintype Ex2Sym :=
  Fintype.ofEquiv (Fin 2)
    { toFun := fun i => if i.1 = 0 then .a else .hash
      invFun := fun s => match s with | .a => ⟨0, by decide⟩ | .hash => ⟨1, by decide⟩
      left_inv := fun i => by rcases i with ⟨v, hv⟩; match v, hv with | 0, _ => rfl | 1, _ => rfl
      right_inv := fun s => by cases s <;> rfl }

/-- Control states for the nondeterministic `2-OCN` recognizing `L₂` (`Fig. 2`). -/
inductive Ex2State where
  -- Initial check start on `⊢`.
  | chkInit
  -- Format check: currently last seen symbol is not `#`.
  | chkNoHash
  -- Format check: currently last seen symbol is `#`.
  | chkHash
  -- Return left to `⊢` after verifying trailing `#`.
  | chkBack
  -- Count `n₁` (`+1` per `a` in first block).
  | sCount1
  -- Nondeterministically scan forward to pick some `# a^{nᵢ} #` (`i > 1`).
  | sScan
  -- Decrement `-1` across `a^{nᵢ}` (`n₁ ≥ nᵢ`).
  | sDecI
  -- Walk back across `a^{nᵢ}` adding `+2` (`c = n₁ + nᵢ`).
  | sAddI
  -- Walk all the way left to `⊢`.
  | sBack
  -- Walk right across `a^{n₁}` subtracting `-2` (`c = nᵢ - n₁ ≥ 0`).
  | sSub1
  -- Accepting state reached at the first `#`.
  | acc
  deriving DecidableEq, Repr

private def ex2StateToFin : Ex2State → Fin 11
  | .chkInit => ⟨0, by decide⟩ | .chkNoHash => ⟨1, by decide⟩
  | .chkHash => ⟨2, by decide⟩ | .chkBack => ⟨3, by decide⟩
  | .sCount1 => ⟨4, by decide⟩ | .sScan => ⟨5, by decide⟩
  | .sDecI => ⟨6, by decide⟩ | .sAddI => ⟨7, by decide⟩
  | .sBack => ⟨8, by decide⟩ | .sSub1 => ⟨9, by decide⟩
  | .acc => ⟨10, by decide⟩

private def finToEx2State : Fin 11 → Ex2State
  | ⟨0, _⟩ => .chkInit | ⟨1, _⟩ => .chkNoHash | ⟨2, _⟩ => .chkHash | ⟨3, _⟩ => .chkBack
  | ⟨4, _⟩ => .sCount1 | ⟨5, _⟩ => .sScan | ⟨6, _⟩ => .sDecI | ⟨7, _⟩ => .sAddI
  | ⟨8, _⟩ => .sBack | ⟨9, _⟩ => .sSub1 | ⟨10, _⟩ => .acc

private instance : Fintype Ex2State :=
  Fintype.ofEquiv (Fin 11)
    { toFun := finToEx2State
      invFun := ex2StateToFin
      left_inv := fun i => by rcases i with ⟨v, hv⟩; match v, hv with
        | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
        | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl
        | 8, _ => rfl | 9, _ => rfl | 10, _ => rfl
      right_inv := fun s => by cases s <;> rfl }

/-- Explicit `2-OCN` for `Example 2` (`Fig. 2`):
`L₂ = {a^{n₁} # ... # a^{nₖ} # | k ≥ 2 ∧ ∃ i > 1, n₁ = nᵢ}`. -/
def ex2OCN : TwoWayOCN Ex2State Ex2Sym where
  qinit := .chkInit
  qacc := .acc
  trans :=
    [ (.chkInit, .leftEnd, 0, .R, .chkNoHash)
    , (.chkNoHash, .sym .a, 0, .R, .chkNoHash)
    , (.chkNoHash, .sym .hash, 0, .R, .chkHash)
    , (.chkHash, .sym .a, 0, .R, .chkNoHash)
    , (.chkHash, .sym .hash, 0, .R, .chkHash)
    , (.chkHash, .rightEnd, 0, .L, .chkBack)
    , (.chkBack, .sym .a, 0, .L, .chkBack)
    , (.chkBack, .sym .hash, 0, .L, .chkBack)
    , (.chkBack, .leftEnd, 0, .R, .sCount1)
    , (.sCount1, .sym .a, 1, .R, .sCount1)
    , (.sCount1, .sym .hash, 0, .R, .sScan)
    , (.sCount1, .sym .hash, 0, .R, .sDecI)
    , (.sScan, .sym .a, 0, .R, .sScan)
    , (.sScan, .sym .hash, 0, .R, .sScan)
    , (.sScan, .sym .hash, 0, .R, .sDecI)
    , (.sDecI, .sym .a, -1, .R, .sDecI)
    , (.sDecI, .sym .hash, 0, .L, .sAddI)
    , (.sAddI, .sym .a, 2, .L, .sAddI)
    , (.sAddI, .sym .hash, 0, .L, .sBack)
    , (.sBack, .sym .a, 0, .L, .sBack)
    , (.sBack, .sym .hash, 0, .L, .sBack)
    , (.sBack, .leftEnd, 0, .R, .sSub1)
    , (.sSub1, .sym .a, -2, .R, .sSub1)
    , (.sSub1, .sym .hash, 0, .R, .acc)
    ]

/-- `ex2OCN` is endmarker well-formed. -/
theorem ex2OCN_wellFormed : ex2OCN.IsWellFormed := by
  intro q σ e d q' hmem
  simp only [ex2OCN, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h <;>
    (cases h; exact ⟨(fun h1 => by first | rfl | cases h1), (fun h1 => by first | rfl | cases h1)⟩)

/-- Canonical language `L₂` for Example 2: words ending in `#` whose first `a`-segment matches
the length `n₁` of some later `#`-delimited `a`-segment (`k ≥ 2`). -/
def ex2Lang : Language Ex2Sym :=
  {w | ∃ (n₁ : ℕ) (mid tail : List Ex2Sym),
    (mid = [] ∨ ∃ m', mid = m' ++ [.hash]) ∧
    (tail = [] ∨ ∃ t', tail = t' ++ [.hash]) ∧
    w = List.replicate n₁ .a ++ [.hash] ++ mid ++ List.replicate n₁ .a ++ [.hash] ++ tail}

private theorem ex2_chk_fwd (u : List Ex2Sym) :
    ∀ (k : ℕ) (hk : k ≤ u.length),
      ex2OCN.Steps (fullTape (u ++ [.hash])) k ⟨.chkNoHash, 0, 1⟩
        ⟨if k = 0 then .chkNoHash else
          if (u ++ [Ex2Sym.hash])[k - 1]'(by simp; omega) = .hash then .chkHash else .chkNoHash,
         0, k + 1⟩ := by
  intro k hk
  induction k with
  | zero => simp; exact TwoWayOCN.Steps.refl _
  | succ k ih =>
      have hk1 : k ≤ u.length := Nat.le_of_succ_le hk
      have hprev := ih hk1
      have hlt : k < (u ++ [Ex2Sym.hash]).length := by simp; omega
      have hsym : (fullTape (u ++ [.hash]))[k + 1]'(by simp; omega) =
          .sym ((u ++ [.hash])[k]'hlt) :=
        fullTape_get_succ (u ++ [.hash]) hlt
      have hmv : movePos (fullTape (u ++ [.hash])).length (k + 1) .R = some (k + 2) :=
        movePos_R_of_lt (by simp; omega)
      set qprev : Ex2State := if k = 0 then .chkNoHash else
        if (u ++ [Ex2Sym.hash])[k - 1]'(by simp; omega) = .hash then .chkHash else .chkNoHash
      set qnext : Ex2State :=
        if (u ++ [Ex2Sym.hash])[k]'hlt = .hash then .chkHash else .chkNoHash
      have htr : (qprev, .sym ((u ++ [.hash])[k]'hlt), (0 : ℤ), Dir.R, qnext) ∈
          ex2OCN.trans := by
        dsimp [qprev, qnext]
        have hch : (u ++ [Ex2Sym.hash])[k]'hlt = .a ∨ (u ++ [Ex2Sym.hash])[k]'hlt = .hash := by
          cases (u ++ [Ex2Sym.hash])[k]'hlt <;> simp
        rcases hch with hch | hch <;>
          (rw [hch]
           by_cases hk0 : k = 0
           · simp [hk0, ex2OCN]
           · by_cases hkh : (u ++ [Ex2Sym.hash])[k - 1]'(by simp; omega) = .hash <;>
               simp [hk0, hkh, ex2OCN])
      have hst : ex2OCN.Step (fullTape (u ++ [.hash])) ⟨qprev, 0, k + 1⟩ ⟨qnext, 0, k + 2⟩ := by
        have hne : qprev ≠ .acc := by dsimp [qprev]; split_ifs <;> simp
        exact ⟨hne, by simp; omega, 0, .R, hsym ▸ htr, rfl, hmv⟩
      have hres := TwoWayOCN.steps_snoc hprev hst
      simpa [qnext] using hres

private theorem ex2_walk_back (w : List Ex2Sym) (q : Ex2State) (cnt : ℕ)
    (hloop_a : (q, .sym .a, (0 : ℤ), Dir.L, q) ∈ ex2OCN.trans)
    (hloop_h : (q, .sym .hash, (0 : ℤ), Dir.L, q) ∈ ex2OCN.trans)
    (hq : q ≠ .acc) :
    ∀ (p k : ℕ), p ≤ w.length → k ≤ p →
      ex2OCN.Steps (fullTape w) k ⟨q, cnt, p⟩ ⟨q, cnt, p - k⟩ := by
  intro p k hp hk
  induction k with
  | zero => exact TwoWayOCN.Steps.refl _
  | succ k ih =>
      have hk1 : k ≤ p := Nat.le_of_succ_le hk
      have hprev := ih hk1
      have hidx_lt : (p - k - 1) < w.length := by omega
      have hpos_eq : p - k = (p - k - 1) + 1 := by omega
      have hsym : (fullTape w)[p - k]'(by simp; omega) = .sym (w[p - k - 1]'hidx_lt) := by
        have hget := fullTape_get_succ w hidx_lt
        simp only [← hpos_eq] at hget
        exact hget
      have hmv : movePos (fullTape w).length (p - k) .L = some (p - (k + 1)) := by
        rw [movePos_L_of_pos (by omega) (by simp; omega)]
        have h_eq : p - k - 1 = p - (k + 1) := by omega
        rw [h_eq]
      have htr : (q, .sym (w[p - k - 1]'hidx_lt), (0 : ℤ), Dir.L, q) ∈ ex2OCN.trans := by
        cases w[p - k - 1]'hidx_lt
        · exact hloop_a
        · exact hloop_h
      have hst : ex2OCN.Step (fullTape w) ⟨q, cnt, p - k⟩ ⟨q, cnt, p - (k + 1)⟩ :=
        ⟨hq, by simp; omega, 0, .L, hsym ▸ htr, rfl, hmv⟩
      exact TwoWayOCN.steps_snoc hprev hst

private theorem ex2_sCount1_a (w : List Ex2Sym) (n₁ : ℕ)
    (ha : ∀ i < n₁, ∃ hi : i < w.length, w[i]'hi = .a) :
    ∀ k ≤ n₁, ex2OCN.Steps (fullTape w) k ⟨.sCount1, 0, 1⟩ ⟨.sCount1, k, k + 1⟩ := by
  intro k hk
  induction k with
  | zero => exact TwoWayOCN.Steps.refl _
  | succ k ih =>
      have hprev := ih (Nat.le_of_succ_le hk)
      obtain ⟨hlt, hwa⟩ := ha k hk
      have hsym : (fullTape w)[k + 1]'(by simp; omega) = .sym .a := by
        rw [fullTape_get_succ w hlt, hwa]
      have hmv := movePos_R_of_lt (len := (fullTape w).length) (pos := k + 1) (by simp; omega)
      have hst : ex2OCN.Step (fullTape w) ⟨.sCount1, k, k + 1⟩ ⟨.sCount1, k + 1, k + 2⟩ := by
        refine ⟨by simp [ex2OCN], by simp; omega, 1, .R, ?_, by dsimp only; omega, hmv⟩
        rw [hsym]; simp [ex2OCN]
      exact TwoWayOCN.steps_snoc hprev hst

private theorem ex2_sScan_walk (w : List Ex2Sym) (cnt p₀ : ℕ) (hp₀ : 1 ≤ p₀) :
    ∀ k : ℕ, p₀ + k ≤ w.length + 1 →
      ex2OCN.Steps (fullTape w) k ⟨.sScan, cnt, p₀⟩ ⟨.sScan, cnt, p₀ + k⟩ := by
  intro k hk
  induction k with
  | zero => exact TwoWayOCN.Steps.refl _
  | succ k ih =>
      have hprev := ih (by omega)
      have hlt : p₀ + k - 1 < w.length := by omega
      have hpos_eq : p₀ + k = (p₀ + k - 1) + 1 := by omega
      have hsym : (fullTape w)[p₀ + k]'(by simp; omega) = .sym (w[p₀ + k - 1]'hlt) := by
        have hget := fullTape_get_succ w hlt
        simp only [← hpos_eq] at hget
        exact hget
      have hmv := movePos_R_of_lt (len := (fullTape w).length) (pos := p₀ + k) (by simp; omega)
      have htr : (Ex2State.sScan, .sym (w[p₀ + k - 1]'hlt), (0 : ℤ), Dir.R, .sScan) ∈ ex2OCN.trans := by
        cases w[p₀ + k - 1]'hlt <;> simp [ex2OCN]
      have hst : ex2OCN.Step (fullTape w) ⟨.sScan, cnt, p₀ + k⟩ ⟨.sScan, cnt, p₀ + k + 1⟩ :=
        ⟨by simp [ex2OCN], by simp; omega, 0, .R, hsym ▸ htr, rfl, hmv⟩
      exact TwoWayOCN.steps_snoc hprev hst

private theorem ex2_sDecI_a (w : List Ex2Sym) (n₁ startPos : ℕ)
    (hs1 : 1 ≤ startPos) (_hbound : startPos + n₁ ≤ w.length + 1)
    (ha : ∀ i < n₁, ∃ hi : startPos - 1 + i < w.length, w[startPos - 1 + i]'hi = .a) :
    ∀ k ≤ n₁, ex2OCN.Steps (fullTape w) k ⟨.sDecI, n₁, startPos⟩
      ⟨.sDecI, n₁ - k, startPos + k⟩ := by
  intro k hk
  induction k with
  | zero => exact TwoWayOCN.Steps.refl _
  | succ k ih =>
      have hprev := ih (Nat.le_of_succ_le hk)
      obtain ⟨hlt, hwa⟩ := ha k hk
      have hpos_eq : startPos + k = (startPos - 1 + k) + 1 := by omega
      have hsym : (fullTape w)[startPos + k]'(by simp; omega) = .sym .a := by
        have hget := fullTape_get_succ w hlt
        simp only [← hpos_eq] at hget
        rw [hget, hwa]
      have hmv := movePos_R_of_lt (len := (fullTape w).length) (pos := startPos + k) (by simp; omega)
      have hst : ex2OCN.Step (fullTape w) ⟨.sDecI, n₁ - k, startPos + k⟩
          ⟨.sDecI, n₁ - (k + 1), startPos + (k + 1)⟩ := by
        refine ⟨by simp [ex2OCN], by simp; omega, -1, .R, ?_, by dsimp only; omega, hmv⟩
        rw [hsym]; simp [ex2OCN]
      exact TwoWayOCN.steps_snoc hprev hst

private theorem ex2_sAddI_a (w : List Ex2Sym) (n₁ basePos : ℕ)
    (hb : 1 ≤ basePos) (_hbound : basePos + n₁ ≤ w.length + 1)
    (ha : ∀ i < n₁, ∃ hi : basePos - 1 + i < w.length, w[basePos - 1 + i]'hi = .a) :
    ∀ k ≤ n₁, ex2OCN.Steps (fullTape w) k ⟨.sAddI, 0, basePos + n₁ - 1⟩
      ⟨.sAddI, 2 * k, basePos + n₁ - 1 - k⟩ := by
  intro k hk
  induction k with
  | zero => exact TwoWayOCN.Steps.refl _
  | succ k ih =>
      have hprev := ih (Nat.le_of_succ_le hk)
      have hidx_eq : n₁ - 1 - k < n₁ := by omega
      obtain ⟨hlt, hwa⟩ := ha (n₁ - 1 - k) hidx_eq
      have hpos_eq : basePos + n₁ - 1 - k = (basePos - 1 + (n₁ - 1 - k)) + 1 := by omega
      have hpos_pos : 0 < basePos + n₁ - 1 - k := by omega
      have hsym : (fullTape w)[basePos + n₁ - 1 - k]'(by simp; omega) = .sym .a := by
        have hget := fullTape_get_succ w hlt
        simp only [← hpos_eq] at hget
        rw [hget, hwa]
      have hmv : movePos (fullTape w).length (basePos + n₁ - 1 - k) .L =
          some (basePos + n₁ - 1 - (k + 1)) := by
        rw [movePos_L_of_pos hpos_pos (by simp; omega)]
        have h_eq : basePos + n₁ - 1 - k - 1 = basePos + n₁ - 1 - (k + 1) := by omega
        rw [h_eq]
      have hst : ex2OCN.Step (fullTape w) ⟨.sAddI, 2 * k, basePos + n₁ - 1 - k⟩
          ⟨.sAddI, 2 * (k + 1), basePos + n₁ - 1 - (k + 1)⟩ := by
        refine ⟨by simp [ex2OCN], by simp; omega, 2, .L, ?_, by dsimp only; omega, hmv⟩
        rw [hsym]; simp [ex2OCN]
      exact TwoWayOCN.steps_snoc hprev hst

private theorem ex2_sSub1_a (w : List Ex2Sym) (n₁ : ℕ)
    (ha : ∀ i < n₁, ∃ hi : i < w.length, w[i]'hi = .a) :
    ∀ k ≤ n₁, ex2OCN.Steps (fullTape w) k ⟨.sSub1, 2 * n₁, 1⟩
      ⟨.sSub1, 2 * n₁ - 2 * k, k + 1⟩ := by
  intro k hk
  induction k with
  | zero => exact TwoWayOCN.Steps.refl _
  | succ k ih =>
      have hprev := ih (Nat.le_of_succ_le hk)
      obtain ⟨hlt, hwa⟩ := ha k hk
      have hsym : (fullTape w)[k + 1]'(by simp; omega) = .sym .a := by
        rw [fullTape_get_succ w hlt, hwa]
      have hmv := movePos_R_of_lt (len := (fullTape w).length) (pos := k + 1) (by simp; omega)
      have hst : ex2OCN.Step (fullTape w) ⟨.sSub1, 2 * n₁ - 2 * k, k + 1⟩
          ⟨.sSub1, 2 * n₁ - 2 * (k + 1), k + 2⟩ := by
        refine ⟨by simp [ex2OCN], by simp; omega, -2, .R, ?_, by dsimp only; omega, hmv⟩
        rw [hsym]; simp [ex2OCN]
      exact TwoWayOCN.steps_snoc hprev hst

private theorem ex2_complete (w : List Ex2Sym) (hw : w ∈ ex2Lang) : ex2OCN.accepts w := by
  rcases hw with ⟨n₁, mid, tail, hmid, htail, rfl⟩
  let w_full := List.replicate n₁ .a ++ [.hash] ++ mid ++ List.replicate n₁ .a ++ [.hash] ++ tail
  have hend_hash : ∃ u : List Ex2Sym, w_full = u ++ [.hash] := by
    rcases htail with rfl | ⟨t', ht'⟩
    · refine ⟨List.replicate n₁ .a ++ [.hash] ++ mid ++ List.replicate n₁ .a, ?_⟩
      simp [w_full, List.append_assoc]
    · refine ⟨List.replicate n₁ .a ++ [.hash] ++ mid ++ List.replicate n₁ .a ++ [.hash] ++ t', ?_⟩
      simp only [w_full]
      rw [ht']
      simp [List.append_assoc]
  rcases hend_hash with ⟨u, hu⟩
  have hlen_w : w_full.length = u.length + 1 := by rw [hu]; simp
  have hw_full_len : w_full.length = n₁ + 1 + mid.length + n₁ + 1 + tail.length := by
    simp [w_full]; omega
  have hft_len : (fullTape w_full).length = w_full.length + 2 := by simp
  have hs0 : ex2OCN.Step (fullTape w_full) ⟨.chkInit, 0, 0⟩ ⟨.chkNoHash, 0, 1⟩ := by
    refine ⟨by simp [ex2OCN], by simp, 0, .R, ?_, rfl, movePos_R_of_lt (by simp)⟩
    rw [fullTape_get_zero]; simp [ex2OCN]
  have hchk : ex2OCN.Steps (fullTape w_full) u.length ⟨.chkNoHash, 0, 1⟩
      ⟨if u.length = 0 then .chkNoHash else
        if (u ++ [Ex2Sym.hash])[u.length - 1]'(by simp; omega) = .hash then .chkHash else .chkNoHash,
       0, u.length + 1⟩ :=
    (congrArg (fun tp => ex2OCN.Steps (fullTape tp) u.length ⟨.chkNoHash, 0, 1⟩
      ⟨if u.length = 0 then .chkNoHash else
        if (u ++ [Ex2Sym.hash])[u.length - 1]'(by simp; omega) = .hash then .chkHash else .chkNoHash,
       0, u.length + 1⟩) hu).mpr (ex2_chk_fwd u u.length (le_refl u.length))
  -- Step on the last letter `u[u.length] = .hash` at `pos = u.length + 1` -> `chkHash`.
  have hchk_last : ex2OCN.Step (fullTape w_full)
      ⟨if u.length = 0 then .chkNoHash else
        if (u ++ [Ex2Sym.hash])[u.length - 1]'(by simp; omega) = .hash then .chkHash else .chkNoHash,
       0, u.length + 1⟩
      ⟨.chkHash, 0, u.length + 2⟩ := by
    have hlt : u.length < w_full.length := by rw [hu]; simp
    have hsym : (fullTape w_full)[u.length + 1]'(by simp; omega) = .sym .hash := by
      rw [fullTape_get_succ w_full hlt]
      congr 1; simp [hu]
    have hmv := movePos_R_of_lt (len := (fullTape w_full).length) (pos := u.length + 1)
      (by simp [hlen_w])
    set qprev : Ex2State := if u.length = 0 then .chkNoHash else
      if (u ++ [Ex2Sym.hash])[u.length - 1]'(by simp; omega) = .hash then .chkHash else .chkNoHash
    have hne : qprev ≠ .acc := by dsimp [qprev]; split_ifs <;> simp
    have htr : (qprev, .sym .hash, (0 : ℤ), Dir.R, .chkHash) ∈ ex2OCN.trans := by
      dsimp [qprev]; split_ifs <;> simp [ex2OCN]
    exact ⟨hne, by simp [hlen_w], 0, .R, hsym ▸ htr, rfl, hmv⟩
  have hchk_end : ex2OCN.Step (fullTape w_full)
      ⟨.chkHash, 0, u.length + 2⟩ ⟨.chkBack, 0, u.length + 1⟩ := by
    have hsym : (fullTape w_full)[u.length + 2]'(by simp [hlen_w]) = .rightEnd := by
      simpa [hlen_w, Nat.add_assoc] using fullTape_get_last w_full
    have hmv : movePos (fullTape w_full).length (u.length + 2) .L = some (u.length + 1) := by
      rw [movePos_L_of_pos (by omega) (by simp [hlen_w])]
      simp
    exact ⟨by simp [ex2OCN], by simp [hlen_w], 0, .L, by rw [hsym]; simp [ex2OCN], rfl, hmv⟩
  have hchk_back := ex2_walk_back w_full .chkBack 0
    (by simp [ex2OCN]) (by simp [ex2OCN]) (by decide)
    (u.length + 1) (u.length + 1) (by omega) (le_refl _)
  have hchk_done : ex2OCN.Step (fullTape w_full) ⟨.chkBack, 0, 0⟩ ⟨.sCount1, 0, 1⟩ := by
    refine ⟨by simp [ex2OCN], by simp, 0, .R, ?_, rfl, movePos_R_of_lt (by simp)⟩
    rw [fullTape_get_zero]; simp [ex2OCN]
  have ha1 : ∀ i < n₁, ∃ hi : i < w_full.length, w_full[i]'hi = .a := by
    intro i hi
    have hi' : i < w_full.length := by omega
    refine ⟨hi', ?_⟩
    simp only [w_full, List.append_assoc]
    rw [List.getElem_append_left (by simp; omega)]
    simp
  have hcnt1 := ex2_sCount1_a w_full n₁ ha1 n₁ (le_refl n₁)
  -- At pos = n₁ + 1 (first `#`), branch depending on `mid`:
  -- Case `mid = []`: take `(#, 0, R, sDecI)` directly; else take `(#, 0, R, sScan)` and walk `mid.length` steps.
  have hhash1_pos : n₁ < w_full.length := by omega
  have hhash1_sym : (fullTape w_full)[n₁ + 1]'(by simp; omega) = .sym .hash := by
    rw [fullTape_get_succ w_full hhash1_pos]
    congr 1
    simp only [w_full, List.append_assoc]
    rw [List.getElem_append_right (by simp)]
    simp
  have hreach_decI : ∃ t₀, ex2OCN.Steps (fullTape w_full) t₀ ⟨.sCount1, n₁, n₁ + 1⟩
      ⟨.sDecI, n₁, n₁ + 2 + mid.length⟩ := by
    rcases hmid with rfl | ⟨m', rfl⟩
    · have hmv := movePos_R_of_lt (len := (fullTape w_full).length) (pos := n₁ + 1) (by
        rw [hft_len, hw_full_len]; simp; omega)
      have hst : ex2OCN.Step (fullTape w_full) ⟨.sCount1, n₁, n₁ + 1⟩ ⟨.sDecI, n₁, n₁ + 2⟩ :=
        ⟨by simp [ex2OCN], by rw [hft_len, hw_full_len]; simp; omega, 0, .R,
          by rw [hhash1_sym]; simp [ex2OCN], rfl, hmv⟩
      exact ⟨1, TwoWayOCN.Steps.step hst (TwoWayOCN.Steps.refl _)⟩
    · have hmv0 := movePos_R_of_lt (len := (fullTape w_full).length) (pos := n₁ + 1) (by
        rw [hft_len, hw_full_len]; simp; omega)
      have hst0 : ex2OCN.Step (fullTape w_full) ⟨.sCount1, n₁, n₁ + 1⟩ ⟨.sScan, n₁, n₁ + 2⟩ :=
        ⟨by simp [ex2OCN], by rw [hft_len, hw_full_len]; simp; omega, 0, .R,
          by rw [hhash1_sym]; simp [ex2OCN], rfl, hmv0⟩
      have hwalk := ex2_sScan_walk w_full n₁ (n₁ + 2) (by omega) m'.length (by
        rw [hw_full_len]; simp; omega)
      have hlast_mid_lt : n₁ + 1 + m'.length < w_full.length := by
        rw [hw_full_len]; simp; omega
      have hlast_mid_sym : (fullTape w_full)[n₁ + 2 + m'.length]'(by simp; omega) = .sym .hash := by
        have hpos_eq : n₁ + 2 + m'.length = (n₁ + 1 + m'.length) + 1 := by omega
        have hget := fullTape_get_succ w_full hlast_mid_lt
        simp only [← hpos_eq] at hget
        rw [hget]
        congr 1
        simp only [w_full, List.append_assoc]
        rw [List.getElem_append_right (by simp; omega),
          List.getElem_append_right (by simp; omega),
          List.getElem_append_right (by simp; omega)]
        simp [List.length_replicate, show n₁ + 1 + m'.length - n₁ - 1 - m'.length = 0 by omega]
      have hmv1 := movePos_R_of_lt (len := (fullTape w_full).length)
        (pos := n₁ + 2 + m'.length) (by rw [hft_len, hw_full_len]; simp; omega)
      have hst1 : ex2OCN.Step (fullTape w_full) ⟨.sScan, n₁, n₁ + 2 + m'.length⟩
          ⟨.sDecI, n₁, n₁ + 2 + (m' ++ [Ex2Sym.hash]).length⟩ := by
        have hpos_eq : n₁ + 2 + (m' ++ [Ex2Sym.hash]).length = n₁ + 2 + m'.length + 1 := by
          simp; omega
        rw [hpos_eq]
        exact ⟨by simp [ex2OCN], by rw [hft_len, hw_full_len]; simp; omega, 0, .R,
          by rw [hlast_mid_sym]; simp [ex2OCN], rfl, hmv1⟩
      exact ⟨m'.length + 1 + 1,
        TwoWayOCN.Steps.step hst0 (TwoWayOCN.steps_snoc hwalk hst1)⟩
  rcases hreach_decI with ⟨t_scan, hscan⟩
  let basePos : ℕ := n₁ + 2 + mid.length
  have ha2 : ∀ i < n₁, ∃ hi : basePos - 1 + i < w_full.length, w_full[basePos - 1 + i]'hi = .a := by
    intro i hi
    have hi' : basePos - 1 + i < w_full.length := by dsimp [basePos]; omega
    refine ⟨hi', ?_⟩
    simp only [basePos, w_full, List.append_assoc]
    rw [List.getElem_append_right (by simp; omega),
      List.getElem_append_right (by simp; omega),
      List.getElem_append_right (by simp; omega),
      List.getElem_append_left (by simp; omega)]
    simp
  have hdec := ex2_sDecI_a w_full n₁ basePos (by omega) (by dsimp [basePos]; omega) ha2 n₁ (le_refl n₁)
  have hhash2_lt : basePos - 1 + n₁ < w_full.length := by dsimp [basePos]; omega
  have hhash2_sym : (fullTape w_full)[basePos + n₁]'(by simp; omega) = .sym .hash := by
    have hpos_eq : basePos + n₁ = (basePos - 1 + n₁) + 1 := by omega
    have hget := fullTape_get_succ w_full hhash2_lt
    simp only [← hpos_eq] at hget
    rw [hget]
    congr 1
    simp only [basePos, w_full, List.append_assoc]
    rw [List.getElem_append_right (by simp),
      List.getElem_append_right (by simp; omega),
      List.getElem_append_right (by simp),
      List.getElem_append_right (by simp),
      List.getElem_append_left (by simp)]
    simp
  have hturn_add : ex2OCN.Step (fullTape w_full)
      ⟨.sDecI, 0, basePos + n₁⟩ ⟨.sAddI, 0, basePos + n₁ - 1⟩ := by
    have hmv : movePos (fullTape w_full).length (basePos + n₁) .L = some (basePos + n₁ - 1) := by
      rw [movePos_L_of_pos (by omega) (by rw [hft_len]; dsimp [basePos]; omega)]
    exact ⟨by simp [ex2OCN], by rw [hft_len]; dsimp [basePos]; omega, 0, .L,
      by rw [hhash2_sym]; simp [ex2OCN], rfl, hmv⟩
  have hadd := ex2_sAddI_a w_full n₁ basePos (by omega) (by dsimp [basePos]; omega) ha2 n₁ (le_refl n₁)
  have hhash_pre_sym : (fullTape w_full)[basePos - 1]'(by simp; omega) = .sym .hash := by
    have hlt : basePos - 2 < w_full.length := by dsimp [basePos]; omega
    have hpos_eq : basePos - 1 = (basePos - 2) + 1 := by omega
    have hget := fullTape_get_succ w_full hlt
    simp only [← hpos_eq] at hget
    rw [hget]
    congr 1
    simp only [basePos, w_full, List.append_assoc]
    rcases hmid with rfl | ⟨m', rfl⟩
    · rw [List.getElem_append_right (by simp)]
      simp
    · rw [List.getElem_append_right (by simp; omega),
        List.getElem_append_right (by simp; omega),
        List.getElem_append_left (by simp; omega)]
      rw [List.getElem_append_right (by simp; omega)]
      simp
  have hturn_back : ex2OCN.Step (fullTape w_full)
      ⟨.sAddI, 2 * n₁, basePos - 1⟩ ⟨.sBack, 2 * n₁, basePos - 2⟩ := by
    have hmv : movePos (fullTape w_full).length (basePos - 1) .L = some (basePos - 2) := by
      rw [movePos_L_of_pos (by omega) (by rw [hft_len]; dsimp [basePos]; omega)]
      have h_eq : basePos - 1 - 1 = basePos - 2 := by omega
      rw [h_eq]
    exact ⟨by simp [ex2OCN], by rw [hft_len]; dsimp [basePos]; omega, 0, .L,
      by rw [hhash_pre_sym]; simp [ex2OCN], rfl, hmv⟩
  have hwalk_back := ex2_walk_back w_full .sBack (2 * n₁)
    (by simp [ex2OCN]) (by simp [ex2OCN]) (by decide)
    (basePos - 2) (basePos - 2) (by dsimp [basePos]; omega) (le_refl _)
  have hturn_sub : ex2OCN.Step (fullTape w_full) ⟨.sBack, 2 * n₁, 0⟩ ⟨.sSub1, 2 * n₁, 1⟩ := by
    refine ⟨by simp [ex2OCN], by simp, 0, .R, ?_, rfl, movePos_R_of_lt (by simp)⟩
    rw [fullTape_get_zero]; simp [ex2OCN]
  have hsub1 := ex2_sSub1_a w_full n₁ ha1 n₁ (le_refl n₁)
  have hacc_step : ex2OCN.Step (fullTape w_full) ⟨.sSub1, 0, n₁ + 1⟩ ⟨.acc, 0, n₁ + 2⟩ := by
    have hmv := movePos_R_of_lt (len := (fullTape w_full).length) (pos := n₁ + 1) (by
      rw [hft_len, hw_full_len]; omega)
    exact ⟨by simp [ex2OCN], by dsimp only; rw [hft_len, hw_full_len]; omega, 0, .R,
      by rw [hhash1_sym]; simp [ex2OCN], rfl, hmv⟩
  -- Chain all segments together.
  have hA := TwoWayOCN.Steps.step hs0 hchk
  have hB := TwoWayOCN.steps_snoc hA hchk_last
  have hC := TwoWayOCN.steps_snoc hB hchk_end
  have hD := TwoWayOCN.steps_trans hC (by simpa [Nat.sub_self] using hchk_back)
  have p1 := TwoWayOCN.steps_snoc hD hchk_done
  have p2 := TwoWayOCN.steps_trans p1 hcnt1
  have p3 := TwoWayOCN.steps_trans p2 hscan
  have p4 := TwoWayOCN.steps_trans p3 (by simpa [Nat.sub_self] using hdec)
  have p5 := TwoWayOCN.steps_snoc p4 hturn_add
  have p6 := TwoWayOCN.steps_trans p5 (by
    simpa [show basePos + n₁ - 1 - n₁ = basePos - 1 by omega] using hadd)
  have p7 := TwoWayOCN.steps_snoc p6 hturn_back
  have p8 := TwoWayOCN.steps_trans p7 (by simpa [Nat.sub_self] using hwalk_back)
  have p9 := TwoWayOCN.steps_snoc p8 hturn_sub
  have p10 := TwoWayOCN.steps_trans p9 (by simpa [Nat.sub_self] using hsub1)
  have p11 := TwoWayOCN.steps_snoc p10 hacc_step
  exact ⟨_, _, p11, rfl⟩

private def EndsHashOrEmpty (u : List Ex2Sym) : Prop :=
  u = [] ∨ ∃ u', u = u' ++ [.hash]

private theorem endsHashOrEmpty_take {w : List Ex2Sym} (k : ℕ) (hk : k ≤ w.length)
    (hlast : k = 0 ∨ ∃ hk1 : k - 1 < w.length, w[k - 1]'hk1 = .hash) :
    EndsHashOrEmpty (w.take k) := by
  cases k with
  | zero => exact Or.inl rfl
  | succ k' =>
      right
      rcases hlast with h0 | ⟨hk1, hhash⟩
      · cases h0
      · refine ⟨w.take k', ?_⟩
        have hk1' : k' < w.length := by omega
        rw [take_append_singleton_of_lt w hk1']
        simp only [Nat.add_sub_cancel] at hhash
        simp [hhash]

private theorem endsHashOrEmpty_drop {u : List Ex2Sym} (hu : EndsHashOrEmpty u) (k : ℕ) :
    EndsHashOrEmpty (u.drop k) := by
  by_cases hle : u.length ≤ k
  · left; exact List.drop_eq_nil_of_le hle
  · rcases hu with rfl | ⟨u', rfl⟩
    · left; simp
    · right
      have hk : k ≤ u'.length := by simp at hle; omega
      refine ⟨u'.drop k, ?_⟩
      rw [List.drop_append_of_le_length hk]

private def Ex2PhaseInv (w : List Ex2Sym) (c : OCNCfg Ex2State) : Prop :=
  c.pos < (fullTape w).length ∧
  match c.q with
  | .chkInit => c.pos = 0 ∧ c.cnt = 0
  | .chkNoHash => 1 ≤ c.pos ∧ c.cnt = 0
  | .chkHash => 2 ≤ c.pos ∧ c.cnt = 0 ∧
      ∃ h : c.pos - 2 < w.length, w[c.pos - 2]'h = .hash
  | .chkBack => (∃ u, w = u ++ [.hash]) ∧ c.cnt = 0
  | .sCount1 =>
      (∃ u, w = u ++ [.hash]) ∧ 1 ≤ c.pos ∧
      (∀ i < c.pos - 1, ∃ hi : i < w.length, w[i]'hi = .a) ∧
      c.cnt = c.pos - 1
  | .sScan =>
      ∃ n₁ rest, EndsHashOrEmpty rest ∧
        w = List.replicate n₁ .a ++ [.hash] ++ rest ∧
        c.cnt = n₁ ∧ n₁ + 2 ≤ c.pos
  | .sDecI =>
      ∃ n₁ mid r_tail, EndsHashOrEmpty mid ∧ EndsHashOrEmpty r_tail ∧
        w = List.replicate n₁ .a ++ [.hash] ++ mid ++ r_tail ∧
        ∃ j : ℕ, (∀ i < j, ∃ hi : i < r_tail.length, r_tail[i]'hi = .a) ∧
          c.pos = n₁ + 2 + mid.length + j ∧ c.cnt + j = n₁
  | .sAddI =>
      ∃ n₁ mid n_i tail, EndsHashOrEmpty mid ∧ EndsHashOrEmpty tail ∧
        w = List.replicate n₁ .a ++ [.hash] ++ mid ++ List.replicate n_i .a ++ [.hash] ++ tail ∧
        n_i ≤ n₁ ∧ ∃ j ≤ n_i, c.pos = n₁ + 1 + mid.length + j ∧ c.cnt + 2 * j = n₁ + n_i
  | .sBack =>
      ∃ n₁ mid n_i tail, EndsHashOrEmpty mid ∧ EndsHashOrEmpty tail ∧
        w = List.replicate n₁ .a ++ [.hash] ++ mid ++ List.replicate n_i .a ++ [.hash] ++ tail ∧
        n_i ≤ n₁ ∧ c.cnt = n₁ + n_i
  | .sSub1 =>
      ∃ n₁ mid n_i tail, EndsHashOrEmpty mid ∧ EndsHashOrEmpty tail ∧
        w = List.replicate n₁ .a ++ [.hash] ++ mid ++ List.replicate n_i .a ++ [.hash] ++ tail ∧
        n_i ≤ n₁ ∧ 1 ≤ c.pos ∧ c.pos ≤ n₁ + 1 ∧ c.cnt + 2 * (c.pos - 1) = n₁ + n_i
  | .acc => w ∈ ex2Lang

private theorem ex2_sym_a_not_end {w : List Ex2Sym} {pos : ℕ} (hp : pos < (fullTape w).length)
    (hsym : (fullTape w)[pos]'hp = .sym .a) :
    pos ≠ 0 ∧ pos + 1 ≠ (fullTape w).length ∧ ∃ h : pos - 1 < w.length, w[pos - 1]'h = .a := by
  have hlen : (fullTape w).length = w.length + 2 := by simp
  have h0 : pos ≠ 0 := fun h => by
    have := (fullTape_getElem_leftEnd_iff w hp).mpr h
    rw [hsym] at this; cases this
  have hR : pos + 1 ≠ (fullTape w).length := fun h => by
    have := (fullTape_getElem_rightEnd_iff w hp).mpr h
    rw [hsym] at this; cases this
  have hk : pos - 1 < w.length := by omega
  have hget := fullTape_get_succ w hk
  simp only [show (pos - 1) + 1 = pos by omega] at hget
  exact ⟨h0, hR, hk, TapeSym.sym.inj (hget.symm.trans hsym)⟩

private theorem ex2_sym_hash_not_end {w : List Ex2Sym} {pos : ℕ} (hp : pos < (fullTape w).length)
    (hsym : (fullTape w)[pos]'hp = .sym .hash) :
    pos ≠ 0 ∧ pos + 1 ≠ (fullTape w).length ∧ ∃ h : pos - 1 < w.length, w[pos - 1]'h = .hash := by
  have hlen : (fullTape w).length = w.length + 2 := by simp
  have h0 : pos ≠ 0 := fun h => by
    have := (fullTape_getElem_leftEnd_iff w hp).mpr h
    rw [hsym] at this; cases this
  have hR : pos + 1 ≠ (fullTape w).length := fun h => by
    have := (fullTape_getElem_rightEnd_iff w hp).mpr h
    rw [hsym] at this; cases this
  have hk : pos - 1 < w.length := by omega
  have hget := fullTape_get_succ w hk
  simp only [show (pos - 1) + 1 = pos by omega] at hget
  exact ⟨h0, hR, hk, TapeSym.sym.inj (hget.symm.trans hsym)⟩

private theorem ex2_split_replicate_a_hash (w : List Ex2Sym) (n₁ : ℕ)
    (ha : ∀ i < n₁, ∃ hi : i < w.length, w[i]'hi = .a)
    (hn1 : n₁ < w.length) (hhash : w[n₁]'hn1 = .hash)
    (hend : ∃ u, w = u ++ [.hash]) :
    ∃ rest, EndsHashOrEmpty rest ∧ w = List.replicate n₁ .a ++ [.hash] ++ rest := by
  refine ⟨w.drop (n₁ + 1), ?_, ?_⟩
  · by_cases hlen : w.length = n₁ + 1
    · left; exact List.drop_eq_nil_of_le (by omega)
    · right
      rcases hend with ⟨u, rfl⟩
      have hu_ge : n₁ + 1 ≤ u.length := by simp at hlen hn1 ⊢; omega
      refine ⟨u.drop (n₁ + 1), ?_⟩
      rw [List.drop_append_of_le_length hu_ge]
  · have hpref : w.take (n₁ + 1) = List.replicate n₁ .a ++ [.hash] := by
      rw [take_append_singleton_of_lt w hn1, hhash]
      congr 1
      apply List.ext_getElem
      · simp [hn1.le]
      · intro i hi1 _
        obtain ⟨_, hia⟩ := ha i (by simp at hi1; exact hi1.1)
        simp [hia]
    rw [← hpref, List.take_append_drop]

private theorem ex2_phase_inv_step (w : List Ex2Sym) {c₁ c₂ : OCNCfg Ex2State}
    (hinv : Ex2PhaseInv w c₁) (hst : ex2OCN.Step (fullTape w) c₁ c₂) :
    Ex2PhaseInv w c₂ := by
  rcases c₁ with ⟨q₁, cnt₁, pos₁⟩
  rcases c₂ with ⟨q₂, cnt₂, pos₂⟩
  rcases hinv with ⟨hp1, hq1⟩
  have hp2 : pos₂ < (fullTape w).length := TwoWayOCN.step_pos_lt hst
  refine ⟨hp2, ?_⟩
  rcases hst with ⟨hacc, hp, e, d, htr, he, hmv⟩
  dsimp only at hq1 hp hp1 hmv he hacc ⊢
  have hlen : (fullTape w).length = w.length + 2 := by simp
  simp only [ex2OCN, List.mem_cons, List.not_mem_nil, or_false] at htr
  rcases htr with h | h | h | h | h | h | h | h | h | h | h | h |
    h | h | h | h | h | h | h | h | h | h | h | h
  · -- 1. chkInit -> chkNoHash
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hq1_eq, hsym, rfl, rfl, hq2_eq⟩
    rw [hq1_eq] at hq1; rw [hq2_eq]; dsimp only at hq1 ⊢
    rcases hq1 with ⟨h0, hc0⟩
    have hc₂p : pos₂ = 1 := by
      rw [h0, movePos_R_of_lt (by omega)] at hmv; injection hmv with hmv; exact hmv.symm
    omega
  · -- 2. chkNoHash a -> chkNoHash
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hq1_eq, hsym, rfl, rfl, hq2_eq⟩
    rw [hq1_eq] at hq1; rw [hq2_eq]; dsimp only at hq1 ⊢
    have ⟨_, hR, _, _⟩ := ex2_sym_a_not_end hp (by assumption)
    have hc₂p : pos₂ = pos₁ + 1 := by
      rw [movePos_R_of_lt (by omega)] at hmv; injection hmv with hmv; exact hmv.symm
    omega
  · -- 3. chkNoHash # -> chkHash
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hq1_eq, hsym, rfl, rfl, hq2_eq⟩
    rw [hq1_eq] at hq1; rw [hq2_eq]; dsimp only at hq1 ⊢
    have ⟨_, hR, hk, hwh⟩ := ex2_sym_hash_not_end hp (by assumption)
    have hc₂p : pos₂ = pos₁ + 1 := by
      rw [movePos_R_of_lt (by omega)] at hmv; injection hmv with hmv; exact hmv.symm
    exact ⟨by omega, by omega, by omega, by simpa [show pos₂ - 2 = pos₁ - 1 by omega] using hwh⟩
  · -- 4. chkHash a -> chkNoHash
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hq1_eq, hsym, rfl, rfl, hq2_eq⟩
    rw [hq1_eq] at hq1; rw [hq2_eq]; dsimp only at hq1 ⊢
    have ⟨_, hR, _, _⟩ := ex2_sym_a_not_end hp (by assumption)
    have hc₂p : pos₂ = pos₁ + 1 := by
      rw [movePos_R_of_lt (by omega)] at hmv; injection hmv with hmv; exact hmv.symm
    omega
  · -- 5. chkHash # -> chkHash
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hq1_eq, hsym, rfl, rfl, hq2_eq⟩
    rw [hq1_eq] at hq1; rw [hq2_eq]; dsimp only at hq1 ⊢
    have ⟨_, hR, hk, hwh⟩ := ex2_sym_hash_not_end hp (by assumption)
    have hc₂p : pos₂ = pos₁ + 1 := by
      rw [movePos_R_of_lt (by omega)] at hmv; injection hmv with hmv; exact hmv.symm
    exact ⟨by omega, by omega, by omega, by simpa [show pos₂ - 2 = pos₁ - 1 by omega] using hwh⟩
  · -- 6. chkHash rightEnd -> chkBack
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hq1_eq, hsym, rfl, rfl, hq2_eq⟩
    rw [hq1_eq] at hq1; rw [hq2_eq]; dsimp only at hq1 ⊢
    rcases hq1 with ⟨h2, hc0, hk, hwh⟩
    have hR := (fullTape_getElem_rightEnd_iff w hp).mp (by assumption)
    have hpos_eq : pos₁ = w.length + 1 := by omega
    have hwm1 : w.length - 1 < w.length := by omega
    have hlast : w[w.length - 1]'hwm1 = .hash := by
      simpa [show pos₁ - 2 = w.length - 1 by omega] using hwh
    refine ⟨⟨w.take (w.length - 1), ?_⟩, by omega⟩
    conv_lhs => rw [← List.take_append_drop (w.length - 1) w]
    congr 1
    have hdrop : w.drop (w.length - 1) = [w[w.length - 1]'hwm1] := by
      apply List.ext_getElem
      · simp; omega
      · intro i hi1 hi2
        simp only [List.getElem_drop, List.getElem_singleton]
        simp only [List.length_drop] at hi1
        have hi0 : i = 0 := by omega
        subst hi0
        simp
    rw [hdrop, hlast]
  · -- 7. chkBack a -> chkBack
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hq1_eq, hsym, rfl, rfl, hq2_eq⟩
    rw [hq1_eq] at hq1; rw [hq2_eq]; dsimp only at hq1 ⊢; exact ⟨hq1.1, by omega⟩
  · -- 8. chkBack # -> chkBack
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hq1_eq, hsym, rfl, rfl, hq2_eq⟩
    rw [hq1_eq] at hq1; rw [hq2_eq]; dsimp only at hq1 ⊢; exact ⟨hq1.1, by omega⟩
  · -- 9. chkBack leftEnd -> sCount1
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hq1_eq, hsym, rfl, rfl, hq2_eq⟩
    rw [hq1_eq] at hq1; rw [hq2_eq]; dsimp only at hq1 ⊢
    rcases hq1 with ⟨hend, hc0⟩
    have h0 := (fullTape_getElem_leftEnd_iff w hp).mp (by assumption)
    have hc₂p : pos₂ = 1 := by
      rw [h0, movePos_R_of_lt (by omega)] at hmv; injection hmv with hmv; exact hmv.symm
    exact ⟨hend, by omega, fun i hi => by omega, by omega⟩
  · -- 10. sCount1 a -> sCount1
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hq1_eq, hsym, rfl, rfl, hq2_eq⟩
    rw [hq1_eq] at hq1; rw [hq2_eq]; dsimp only at hq1 ⊢
    rcases hq1 with ⟨hend, h1, hpref, hcnt⟩
    have ⟨_, hR, hk, hwa⟩ := ex2_sym_a_not_end hp (by assumption)
    have hc₂p : pos₂ = pos₁ + 1 := by
      rw [movePos_R_of_lt (by omega)] at hmv; injection hmv with hmv; exact hmv.symm
    refine ⟨hend, by omega, fun i hi => ?_, by omega⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (by omega : i < (pos₁ - 1) + 1)) with hilt | rfl
    · exact hpref i hilt
    · exact ⟨hk, hwa⟩
  · -- 11. sCount1 # -> sScan
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hq1_eq, hsym, rfl, rfl, hq2_eq⟩
    rw [hq1_eq] at hq1; rw [hq2_eq]; dsimp only at hq1 ⊢
    rcases hq1 with ⟨hend, h1, hpref, hcnt⟩
    have ⟨_, hR, hk, hwh⟩ := ex2_sym_hash_not_end hp (by assumption)
    have hc₂p : pos₂ = pos₁ + 1 := by
      rw [movePos_R_of_lt (by omega)] at hmv; injection hmv with hmv; exact hmv.symm
    obtain ⟨rest, hrest, hw⟩ := ex2_split_replicate_a_hash w (pos₁ - 1) hpref hk hwh hend
    exact ⟨pos₁ - 1, rest, hrest, hw, by omega, by omega⟩
  · -- 12. sCount1 # -> sDecI
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨hq1_eq, hsym, rfl, rfl, hq2_eq⟩
    rw [hq1_eq] at hq1; rw [hq2_eq]; dsimp only at hq1 ⊢
    rcases hq1 with ⟨hend, h1, hpref, hcnt⟩
    have ⟨_, hR, hk, hwh⟩ := ex2_sym_hash_not_end hp (by assumption)
    have hc₂p : pos₂ = pos₁ + 1 := by
      rw [movePos_R_of_lt (by omega)] at hmv; injection hmv with hmv; exact hmv.symm
    obtain ⟨rest, hrest, hw⟩ := ex2_split_replicate_a_hash w (pos₁ - 1) hpref hk hwh hend
    exact ⟨pos₁ - 1, [], rest, Or.inl rfl, hrest, by simpa using hw,
      0, fun i hi => by omega, by simp [hc₂p]; omega, by omega⟩
  · -- 13. sScan a -> sScan
    simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, hsym, rfl, rfl, rfl⟩; dsimp only at hq1 ⊢
    rcases hq1 with ⟨n₁, rest, hrest, hw, hcnt, hpos⟩
    have ⟨_, hR, _, _⟩ := ex2_sym_a_not_end hp (by assumption)
    have hc₂p : pos₂ = pos₁ + 1 := by
      rw [movePos_R_of_lt (by omega)] at hmv; injection hmv with hmv; exact hmv.symm
    exact ⟨n₁, rest, hrest, hw, by omega, by omega⟩
  · -- 14. sScan # -> sScan
    simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, hsym, rfl, rfl, rfl⟩; dsimp only at hq1 ⊢
    rcases hq1 with ⟨n₁, rest, hrest, hw, hcnt, hpos⟩
    have ⟨_, hR, _, _⟩ := ex2_sym_hash_not_end hp (by assumption)
    have hc₂p : pos₂ = pos₁ + 1 := by
      rw [movePos_R_of_lt (by omega)] at hmv; injection hmv with hmv; exact hmv.symm
    exact ⟨n₁, rest, hrest, hw, by omega, by omega⟩
  · -- 15. sScan # -> sDecI
    simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, hsym, rfl, rfl, rfl⟩; dsimp only at hq1 ⊢
    rcases hq1 with ⟨n₁, rest, hrest, hw, hcnt, hpos⟩
    have ⟨_, hR, hk, hwh⟩ := ex2_sym_hash_not_end hp (by assumption)
    have hc₂p : pos₂ = pos₁ + 1 := by
      rw [movePos_R_of_lt (by omega)] at hmv; injection hmv with hmv; exact hmv.symm
    let k : ℕ := pos₁ - (n₁ + 2)
    have hk_rest : k < rest.length := by
      have hwlen : w.length = n₁ + 1 + rest.length := by
        rw [hw]; simp [List.length_append, List.length_replicate]; omega
      omega
    have hrest_k : rest[k]'hk_rest = .hash := by
      have hidx : pos₁ - 1 = n₁ + 1 + k := by omega
      have hget : w[pos₁ - 1]'hk = rest[k]'hk_rest := by
        subst hw
        simp only [hidx, List.append_assoc]
        rw [List.getElem_append_right (by simp [List.length_replicate]; omega),
          List.getElem_append_right (by simp [List.length_replicate]; omega)]
        simp only [List.length_replicate, List.length_cons, List.length_nil,
          show n₁ + 1 + k - n₁ - 1 = k by omega]
      rwa [← hget]
    refine ⟨n₁, rest.take (k + 1), rest.drop (k + 1),
      endsHashOrEmpty_take (k + 1) hk_rest (Or.inr ⟨hk_rest, by simpa using hrest_k⟩),
      endsHashOrEmpty_drop hrest (k + 1), ?_,
      0, fun i hi => by omega, ?_, by omega⟩
    · rw [hw]
      simp only [List.append_assoc, List.take_append_drop]
    · have hmlen : (rest.take (k + 1)).length = k + 1 := List.length_take_of_le hk_rest
      rw [hmlen, hc₂p]
      omega
  · -- 16. sDecI a -> sDecI
    simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, hsym, rfl, rfl, rfl⟩; dsimp only at hq1 ⊢
    rcases hq1 with ⟨n₁, mid, r_tail, hmid, hrt, hw, j, ha, hpos, hcnt⟩
    have ⟨_, hR, hk, hwa⟩ := ex2_sym_a_not_end hp (by assumption)
    have hc₂p : pos₂ = pos₁ + 1 := by
      rw [movePos_R_of_lt (by omega)] at hmv; injection hmv with hmv; exact hmv.symm
    have hj_lt : j < r_tail.length := by
      have hwlen : w.length = n₁ + 1 + mid.length + r_tail.length := by
        rw [hw]; simp [List.length_append, List.length_replicate]; omega
      omega
    have hrta : r_tail[j]'hj_lt = .a := by
      have hidx : pos₁ - 1 = n₁ + 1 + mid.length + j := by omega
      have hget : w[pos₁ - 1]'hk = r_tail[j]'hj_lt := by
        subst hw
        simp only [hidx, List.append_assoc]
        rw [List.getElem_append_right (by simp; omega),
          List.getElem_append_right (by simp; omega),
          List.getElem_append_right (by simp; omega)]
        simp [List.length_replicate, Nat.add_assoc]
      rwa [← hget]
    refine ⟨n₁, mid, r_tail, hmid, hrt, hw, j + 1, fun i hi => ?_, by omega, by omega⟩
    rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hi) with hilt | rfl
    · exact ha i hilt
    · exact ⟨hj_lt, hrta⟩
  · -- 17. sDecI # -> sAddI
    simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, hsym, rfl, rfl, rfl⟩; dsimp only at hq1 ⊢
    rcases hq1 with ⟨n₁, mid, r_tail, hmid, hrt, hw, j, ha, hpos, hcnt⟩
    have ⟨_, hR, hk, hwh⟩ := ex2_sym_hash_not_end hp (by assumption)
    have hj_lt : j < r_tail.length := by
      have hwlen : w.length = n₁ + 1 + mid.length + r_tail.length := by
        rw [hw]; simp [List.length_append, List.length_replicate]; omega
      omega
    have hrth : r_tail[j]'hj_lt = .hash := by
      have hidx : pos₁ - 1 = n₁ + 1 + mid.length + j := by omega
      have hget : w[pos₁ - 1]'hk = r_tail[j]'hj_lt := by
        subst hw
        simp only [hidx, List.append_assoc]
        rw [List.getElem_append_right (by simp; omega),
          List.getElem_append_right (by simp; omega),
          List.getElem_append_right (by simp; omega)]
        simp [List.length_replicate, Nat.add_assoc]
      rwa [← hget]
    have hsplit_rt : r_tail = List.replicate j .a ++ [.hash] ++ r_tail.drop (j + 1) := by
      have hpref : r_tail.take (j + 1) = List.replicate j .a ++ [.hash] := by
        rw [take_append_singleton_of_lt r_tail hj_lt, hrth]
        congr 1
        apply List.ext_getElem
        · simp [hj_lt.le]
        · intro i hi1 _
          obtain ⟨_, hia⟩ := ha i (by simp at hi1; exact hi1.1)
          simp [hia]
      rw [← hpref, List.take_append_drop]
    have hc₂p : pos₂ = pos₁ - 1 := by
      rw [movePos_L_of_pos (by omega) (by omega)] at hmv; injection hmv with hmv; exact hmv.symm
    refine ⟨n₁, mid, j, r_tail.drop (j + 1), hmid, endsHashOrEmpty_drop hrt (j + 1), ?_,
      by omega, j, le_rfl, by omega, by omega⟩
    conv_lhs => rw [hw, hsplit_rt]
    simp [List.append_assoc]
  · -- 18. sAddI a -> sAddI
    simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, hsym, rfl, rfl, rfl⟩; dsimp only at hq1 ⊢
    rcases hq1 with ⟨n₁, mid, n_i, tail, hmid, htail, hw, hni, j, hj, hpos, hcnt⟩
    have ⟨h0, _, hk, hwa⟩ := ex2_sym_a_not_end hp (by assumption)
    have hj_pos : 1 ≤ j := by
      by_contra hj0
      have hjz : j = 0 := by omega
      subst hjz
      have hidx : pos₁ - 1 = n₁ + mid.length := by omega
      have hwh : w[pos₁ - 1]'hk = .hash := by
        subst hw
        rcases hmid with rfl | ⟨m', rfl⟩
        · simp only [List.append_nil] at hidx hk ⊢
          simp only [hidx, List.append_assoc]
          rw [List.getElem_append_right (by simp)]
          simp
        · simp only [hidx, List.append_assoc, List.length_append, List.length_cons, List.length_nil]
          rw [List.getElem_append_right (by simp [List.length_replicate]),
            List.getElem_append_right (by simp [List.length_replicate]),
            List.getElem_append_right (by simp [List.length_replicate]),
            List.getElem_append_left (by simp [List.length_replicate])]
          simp
      rw [hwa] at hwh; cases hwh
    have hc₂p : pos₂ = pos₁ - 1 := by
      rw [movePos_L_of_pos (by omega) (by omega)] at hmv; injection hmv with hmv; exact hmv.symm
    refine ⟨n₁, mid, n_i, tail, hmid, htail, hw, hni, j - 1, by omega, by omega, by omega⟩
  · -- 19. sAddI # -> sBack
    simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, hsym, rfl, rfl, rfl⟩; dsimp only at hq1 ⊢
    rcases hq1 with ⟨n₁, mid, n_i, tail, hmid, htail, hw, hni, j, hj, hpos, hcnt⟩
    have ⟨_, _, hk, hwh⟩ := ex2_sym_hash_not_end hp (by assumption)
    have hj0 : j = 0 := by
      by_contra hne
      have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hne
      have hidx : pos₁ - 1 = n₁ + 1 + mid.length + (j - 1) := by omega
      have hwa : w[pos₁ - 1]'hk = .a := by
        subst hw
        simp only [hidx, List.append_assoc]
        rw [List.getElem_append_right (by simp [List.length_replicate]; omega),
          List.getElem_append_right (by simp [List.length_replicate]; omega),
          List.getElem_append_right (by simp [List.length_replicate]; omega),
          List.getElem_append_left (by simp [List.length_replicate]; omega)]
        simp
      rw [hwa] at hwh; cases hwh
    subst hj0
    exact ⟨n₁, mid, n_i, tail, hmid, htail, hw, hni, by omega⟩
  · -- 20. sBack a -> sBack
    simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, hsym, rfl, rfl, rfl⟩; dsimp only at hq1 ⊢
    rcases hq1 with ⟨n₁, mid, n_i, tail, hmid, htail, hw, hni, hcnt⟩
    exact ⟨n₁, mid, n_i, tail, hmid, htail, hw, hni, by omega⟩
  · -- 21. sBack # -> sBack
    simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, hsym, rfl, rfl, rfl⟩; dsimp only at hq1 ⊢
    rcases hq1 with ⟨n₁, mid, n_i, tail, hmid, htail, hw, hni, hcnt⟩
    exact ⟨n₁, mid, n_i, tail, hmid, htail, hw, hni, by omega⟩
  · -- 22. sBack leftEnd -> sSub1
    simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, hsym, rfl, rfl, rfl⟩; dsimp only at hq1 ⊢
    rcases hq1 with ⟨n₁, mid, n_i, tail, hmid, htail, hw, hni, hcnt⟩
    have h0 := (fullTape_getElem_leftEnd_iff w hp).mp (by assumption)
    have hc₂p : pos₂ = 1 := by
      rw [h0, movePos_R_of_lt (by omega)] at hmv; injection hmv with hmv; exact hmv.symm
    exact ⟨n₁, mid, n_i, tail, hmid, htail, hw, hni, by omega, by omega, by omega⟩
  · -- 23. sSub1 a -> sSub1
    simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, hsym, rfl, rfl, rfl⟩; dsimp only at hq1 ⊢
    rcases hq1 with ⟨n₁, mid, n_i, tail, hmid, htail, hw, hni, h1, hle, hcnt⟩
    have ⟨_, hR, hk, hwa⟩ := ex2_sym_a_not_end hp (by assumption)
    have hne : pos₁ - 1 ≠ n₁ := by
      intro heq
      have hwh : w[pos₁ - 1]'hk = .hash := by
        subst hw
        simp only [heq, List.append_assoc]
        rw [List.getElem_append_right (by simp)]
        simp
      rw [hwa] at hwh; cases hwh
    have hc₂p : pos₂ = pos₁ + 1 := by
      rw [movePos_R_of_lt (by omega)] at hmv; injection hmv with hmv; exact hmv.symm
    exact ⟨n₁, mid, n_i, tail, hmid, htail, hw, hni, by omega, by omega, by omega⟩
  · -- 24. sSub1 # -> acc
    simp only [Prod.mk.injEq] at h; rcases h with ⟨rfl, hsym, rfl, rfl, rfl⟩; dsimp only at hq1 ⊢
    rcases hq1 with ⟨n₁, mid, n_i, tail, hmid, htail, hw, hni, h1, hle, hcnt⟩
    have ⟨_, _, hk, hwh⟩ := ex2_sym_hash_not_end hp (by assumption)
    have hpos_eq : pos₁ - 1 = n₁ := by
      by_contra hne
      have hlt : pos₁ - 1 < n₁ := by omega
      have hwa : w[pos₁ - 1]'hk = .a := by
        subst hw
        simp only [List.append_assoc]
        rw [List.getElem_append_left (by simp [hlt])]
        simp
      rw [hwa] at hwh; cases hwh
    have heq_n : n₁ = n_i := by omega
    subst heq_n
    exact ⟨n₁, mid, tail, hmid, htail, hw⟩

/-- **Example 2 (`ex2OCN_language`):** `ex2OCN` recognizes `ex2Lang`. -/
theorem ex2OCN_language : ex2OCN.language = ex2Lang := by
  ext w
  constructor
  · rintro ⟨t, c_end, hsteps, hcend⟩
    have hinit : Ex2PhaseInv w ⟨.chkInit, 0, 0⟩ := ⟨by simp, rfl, rfl⟩
    have hinv : Ex2PhaseInv w c_end := by
      have aux : ∀ {m} {c₁ c₂ : OCNCfg Ex2State},
          ex2OCN.Steps (fullTape w) m c₁ c₂ → Ex2PhaseInv w c₁ → Ex2PhaseInv w c₂ := by
        intro m c₁ c₂ hs
        induction hs with
        | refl _ => exact id
        | step hst _ ih => exact fun hi => ih (ex2_phase_inv_step w hi hst)
      exact aux hsteps hinit
    rcases hinv with ⟨_, hq⟩
    have hqacc : c_end.q = .acc := hcend
    rw [hqacc] at hq
    exact hq
  · exact ex2_complete w

/-- **Example 2 Membership (`ex2_in_2OCN`):** `ex2Lang` belongs to `In2OCN`. -/
theorem ex2_in_2OCN : In2OCN ex2Lang :=
  ⟨Ex2State, inferInstance, ex2OCN, ex2OCN_wellFormed, ex2OCN_language⟩

/-- Determinism forbids an accepting run of a `2-DOCN` from repeating a `(state, pos)` pair. -/
theorem no_accepting_repeat_q_pos {Q α : Type} [DecidableEq Q] [DecidableEq α]
    {A : TwoWayOCN Q α} (hdet : A.IsDeterministic) (tape : List (TapeSym α))
    {T : ℕ} {c_end : OCNCfg Q} (_hrun : A.Steps tape T ⟨A.qinit, 0, 0⟩ c_end)
    (hacc : c_end.q = A.qacc) (seq : ℕ → OCNCfg Q) (_h0 : seq 0 = ⟨A.qinit, 0, 0⟩)
    (hT : seq T = c_end) (hstep : ∀ t < T, A.Step tape (seq t) (seq (t + 1)))
    {t₁ t₂ : ℕ} (ht₁₂ : t₁ < t₂) (ht₂ : t₂ ≤ T)
    (hq : (seq t₁).q = (seq t₂).q) (hp : (seq t₁).pos = (seq t₂).pos) : False := by
  have hs₁ : A.Steps tape (T - t₁) (seq t₁) (seq T) :=
    TwoWayOCN.steps_of_seq seq hstep (by omega : t₁ ≤ T) le_rfl
  have hs₂ : A.Steps tape (T - t₂) (seq t₂) (seq T) := TwoWayOCN.steps_of_seq seq hstep ht₂ le_rfl
  by_cases hcnt : (seq t₁).cnt ≤ (seq t₂).cnt
  · let δ := (seq t₂).cnt - (seq t₁).cnt
    have hshift := TwoWayOCN.steps_shiftCounter hs₁ δ
    have hcnt' : (seq t₁).cnt + δ = (seq t₂).cnt := by dsimp [δ]; omega
    have hcfg : (⟨(seq t₁).q, (seq t₁).cnt + δ, (seq t₁).pos⟩ : OCNCfg Q) = seq t₂ := by
      have heta : seq t₂ = ⟨(seq t₂).q, (seq t₂).cnt, (seq t₂).pos⟩ := rfl; rw [heta, hq, hcnt', hp]
    rw [hcfg] at hshift; have hlt : T - t₂ < T - t₁ := by omega
    obtain ⟨cmid, hmid, hrem⟩ := TwoWayOCN.steps_mid_of_le (Nat.le_of_lt hlt) hshift
    have hcmid := TwoWayOCN.steps_unique_of_isDeterministic hdet tape hmid hs₂; subst hcmid
    let d := (T - t₁) - (T - t₂) - 1; have hsub : (T - t₁) - (T - t₂) = d + 1 := (by omega); rw [hsub] at hrem
    have hstep_bad : ∃ c', A.Step tape (seq T) c' := by
      cases hrem with
      | step hs _ => exact ⟨_, hs⟩
    exact hstep_bad.choose_spec.1 (by rw [hT]; exact hacc)
  · have hlt_c : (seq t₂).cnt ≤ (seq t₁).cnt := by omega
    let δ := (seq t₁).cnt - (seq t₂).cnt; have hshift := TwoWayOCN.steps_shiftCounter hs₂ δ
    have hcnt' : (seq t₂).cnt + δ = (seq t₁).cnt := by dsimp [δ]; omega
    have hcfg : (⟨(seq t₂).q, (seq t₂).cnt + δ, (seq t₂).pos⟩ : OCNCfg Q) = seq t₁ := by
      have heta : seq t₁ = ⟨(seq t₁).q, (seq t₁).cnt, (seq t₁).pos⟩ := rfl; rw [heta, hq.symm, hcnt', hp.symm]
    rw [hcfg] at hshift; have hlt : T - t₂ < T - t₁ := by omega
    obtain ⟨cmid, hmid, hrem⟩ := TwoWayOCN.steps_mid_of_le (Nat.le_of_lt hlt) hs₁
    have hcmid := TwoWayOCN.steps_unique_of_isDeterministic hdet tape hmid hshift; subst hcmid
    let d := (T - t₁) - (T - t₂) - 1; have hsub : (T - t₁) - (T - t₂) = d + 1 := (by omega); rw [hsub] at hrem
    have hstep_bad : ∃ c', A.Step tape ⟨(seq T).q, (seq T).cnt + δ, (seq T).pos⟩ c' := by
      cases hrem with
      | step hs _ => exact ⟨_, hs⟩
    exact hstep_bad.choose_spec.1 (by simp [hT, hacc])

/-- Single relaxed step with integer counter `ℤ` (may go negative in intermediate spliced runs). -/
def IntStep {Q α : Type} (A : TwoWayOCN Q α) (tape : List (TapeSym α)) (s₁ s₂ : Q × ℤ × ℕ) : Prop :=
  s₁.1 ≠ A.qacc ∧ ∃ (hp : s₁.2.2 < tape.length) (e : ℤ) (d : Dir),
    (s₁.1, tape[s₁.2.2]'hp, e, d, s₂.1) ∈ A.trans ∧ s₁.2.1 + e = s₂.2.1 ∧
    movePos tape.length s₁.2.2 d = some s₂.2.2

/-- Exact `n`-step relaxed reachability relation with integer counter `ℤ`. -/
inductive IntReachN {Q α : Type} (A : TwoWayOCN Q α) (tape : List (TapeSym α)) :
    ℕ → (Q × ℤ × ℕ) → (Q × ℤ × ℕ) → Prop
  | refl (s : Q × ℤ × ℕ) : IntReachN A tape 0 s s
  | snoc {n : ℕ} {s₁ s₂ s₃ : Q × ℤ × ℕ} :
      IntReachN A tape n s₁ s₂ → IntStep A tape s₂ s₃ → IntReachN A tape (n + 1) s₁ s₃

/-- Transitivity of `IntReachN`, adding step counts. -/
theorem intReachN_trans {Q α : Type} {A : TwoWayOCN Q α} {tape : List (TapeSym α)}
    {m : ℕ} {s₁ s₂ : Q × ℤ × ℕ} (h₁ : IntReachN A tape m s₁ s₂) :
    ∀ {n : ℕ} {s₃ : Q × ℤ × ℕ}, IntReachN A tape n s₂ s₃ → IntReachN A tape (m + n) s₁ s₃
  | 0, _, .refl _ => h₁
  | _ + 1, _, .snoc hprev hst => IntReachN.snoc (intReachN_trans h₁ hprev) hst

/-- Shifting the integer counter in `IntStep` preserves the step relation. -/
theorem intStep_shiftCnt {Q α : Type} {A : TwoWayOCN Q α} {tape : List (TapeSym α)}
    {s₁ s₂ : Q × ℤ × ℕ} (h : IntStep A tape s₁ s₂) (δ : ℤ) :
    IntStep A tape (s₁.1, s₁.2.1 + δ, s₁.2.2) (s₂.1, s₂.2.1 + δ, s₂.2.2) := by
  rcases h with ⟨hq, hp, e, d, htr, he, hmv⟩; exact ⟨hq, hp, e, d, htr, by dsimp only; omega, hmv⟩

/-- Shifting the integer counter in `IntReachN` preserves reachability. -/
theorem intReachN_shiftCnt {Q α : Type} {A : TwoWayOCN Q α} {tape : List (TapeSym α)}
    {n : ℕ} {s₁ s₂ : Q × ℤ × ℕ} (h : IntReachN A tape n s₁ s₂) (δ : ℤ) :
    IntReachN A tape n (s₁.1, s₁.2.1 + δ, s₁.2.2) (s₂.1, s₂.2.1 + δ, s₂.2.2) := by
  induction h with
  | refl => exact IntReachN.refl _
  | snoc _ hst ih => exact IntReachN.snoc ih (intStep_shiftCnt hst δ)

/-- Iterating a shift-invariant `IntReachN` cycle `B` times multiplies its duration and delta by `B`. -/
theorem intReachN_iterCycle {Q α : Type} {A : TwoWayOCN Q α} {tape : List (TapeSym α)}
    {m : ℕ} {q : Q} {p : ℕ} {δ : ℤ} (hc : ∀ c : ℤ, IntReachN A tape m (q, c, p) (q, c + δ, p)) :
    ∀ B : ℕ, ∀ c : ℤ, IntReachN A tape (B * m) (q, c, p) (q, c + (B : ℤ) * δ, p)
  | 0, c => by simpa using IntReachN.refl (A := A) (tape := tape) (q, c, p)
  | B + 1, c => by
      have h1 := intReachN_iterCycle hc B c; have h2 := hc (c + (B : ℤ) * δ); have htot := intReachN_trans h1 h2
      rw [Nat.succ_mul]; have hcnt : c + (B : ℤ) * δ + δ = c + ((B + 1 : ℕ) : ℤ) * δ := by push_cast; ring
      rwa [hcnt] at htot

/-- Any `IntReachN` path from `(qinit, 0, 0)` that matches an accepting deterministic run stays `≥ 0`
and agrees prefix-by-prefix with `seq`. -/
theorem intReachN_prefix_of_accepts {Q α : Type} [DecidableEq Q] [DecidableEq α]
    {A : TwoWayOCN Q α} (hdet : A.IsDeterministic) {tape : List (TapeSym α)}
    {T : ℕ} {c_acc : OCNCfg Q} (hc_acc : c_acc.q = A.qacc)
    (seq : ℕ → OCNCfg Q) (h0 : seq 0 = ⟨A.qinit, 0, 0⟩) (hT : seq T = c_acc)
    (hstep : ∀ t < T, A.Step tape (seq t) (seq (t + 1))) :
    ∀ {n : ℕ} {s : Q × ℤ × ℕ}, IntReachN A tape n (A.qinit, 0, 0) s →
      n ≤ T ∧ 0 ≤ s.2.1 ∧ seq n = ⟨s.1, s.2.1.toNat, s.2.2⟩
  | 0, s, hreach => by cases hreach; exact ⟨Nat.zero_le T, le_rfl, by simp [h0]⟩
  | n + 1, s, .snoc (s₂ := s₂) hprev hst => by
      obtain ⟨hle, hnonneg, hseq⟩ := intReachN_prefix_of_accepts hdet hc_acc seq h0 hT hstep hprev
      rcases s₂ with ⟨q₂, c₂, p₂⟩; rcases s with ⟨q₃, c₃, p₃⟩; dsimp only at hnonneg hseq ⊢
      rcases hst with ⟨hq_ne, hp₂_lt, e, d, htr, he, hmv⟩; dsimp only at hq_ne hp₂_lt htr he hmv
      have hlt : n < T := by
        by_contra hge; have heq : n = T := (by omega); subst heq; rw [hT] at hseq
        have hqeq : c_acc.q = q₂ := congrArg OCNCfg.q hseq; exact hq_ne (hc_acc ▸ hqeq.symm)
      have hst_acc : A.Step tape (seq n) (seq (n + 1)) := hstep n hlt; let k : ℕ := (-c₃).toNat
      have hk : (0 : ℤ) ≤ c₃ + (k : ℤ) := by dsimp [k]; omega
      have hstep_seq_shift : A.Step tape ⟨q₂, c₂.toNat + k, p₂⟩
            ⟨(seq (n + 1)).q, (seq (n + 1)).cnt + k, (seq (n + 1)).pos⟩ := by
        rcases hst_acc with ⟨hq', hp', e', d', htr', he', hmv'⟩
        have hq_eq' : (seq n).q = q₂ := congrArg OCNCfg.q hseq
        have hc_eq' : (seq n).cnt = c₂.toNat := congrArg OCNCfg.cnt hseq
        have hp_eq' : (seq n).pos = p₂ := congrArg OCNCfg.pos hseq
        have htr'' : (q₂, tape[p₂]'hp₂_lt, e', d', (seq (n + 1)).q) ∈ A.trans := by
          have : tape[(seq n).pos]'hp' = tape[p₂]'hp₂_lt := (by simp [hp_eq']); rw [← hq_eq', ← this]; exact htr'
        refine ⟨hq_eq' ▸ hq', hp₂_lt, e', d', htr'', ?_, hp_eq' ▸ hmv'⟩
        dsimp only at he' ⊢; omega
      have hstep_int_shift : A.Step tape ⟨q₂, c₂.toNat + k, p₂⟩ ⟨q₃, (c₃ + (k : ℤ)).toNat, p₃⟩ := by
        refine ⟨hq_ne, hp₂_lt, e, d, htr, ?_, hmv⟩; dsimp only; omega
      have hcfg_eq := TwoWayOCN.steps_unique_of_isDeterministic hdet tape
          (TwoWayOCN.Steps.step hstep_seq_shift (TwoWayOCN.Steps.refl _))
          (TwoWayOCN.Steps.step hstep_int_shift (TwoWayOCN.Steps.refl _))
      have hq_eq : (seq (n + 1)).q = q₃ := congrArg OCNCfg.q hcfg_eq
      have hcnt_eq : (seq (n + 1)).cnt + k = (c₃ + (k : ℤ)).toNat := congrArg OCNCfg.cnt hcfg_eq
      have hpos_eq : (seq (n + 1)).pos = p₃ := congrArg OCNCfg.pos hcfg_eq; have hc₃_nonneg : 0 ≤ c₃ := by omega
      have hc₃_toNat : (seq (n + 1)).cnt = c₃.toNat := (by omega); refine ⟨by omega, hc₃_nonneg, ?_⟩
      have heta : seq (n + 1) = ⟨(seq (n + 1)).q, (seq (n + 1)).cnt, (seq (n + 1)).pos⟩ := rfl
      rw [heta, hq_eq, hc₃_toNat, hpos_eq]

/-- Uniqueness of `TwoNFAStep` for deterministic `2-OCN`s (`2-DOCN`). -/
theorem twoNFAStep_unique_of_isDeterministic {Q α : Type} [DecidableEq Q] [DecidableEq α]
    {A : TwoWayOCN Q α} (hdet : A.IsDeterministic) {tape : List (TapeSym α)}
    {s s₁ s₂ : Q × ℕ} (h₁ : A.TwoNFAStep tape s s₁) (h₂ : A.TwoNFAStep tape s s₂) : s₁ = s₂ := by
  rcases h₁ with ⟨hq, hp₁, e₁, d₁, htr₁, hmv₁⟩; rcases h₂ with ⟨_, hp₂, e₂, d₂, htr₂, hmv₂⟩
  let c₀ : ℕ := max e₁.natAbs e₂.natAbs; have hc₁ : (0 : ℤ) ≤ (c₀ : ℤ) + e₁ := by dsimp [c₀]; omega
  have hc₂ : (0 : ℤ) ≤ (c₀ : ℤ) + e₂ := by dsimp [c₀]; omega
  have hst₁ : A.Step tape ⟨s.1, c₀, s.2⟩ ⟨s₁.1, ((c₀ : ℤ) + e₁).toNat, s₁.2⟩ :=
    ⟨hq, hp₁, e₁, d₁, htr₁, by dsimp only; omega, hmv₁⟩
  have hst₂ : A.Step tape ⟨s.1, c₀, s.2⟩ ⟨s₂.1, ((c₀ : ℤ) + e₂).toNat, s₂.2⟩ :=
    ⟨hq, hp₂, e₂, d₂, htr₂, by dsimp only; omega, hmv₂⟩
  have heq := TwoWayOCN.steps_unique_of_isDeterministic hdet tape
      (TwoWayOCN.Steps.step hst₁ (TwoWayOCN.Steps.refl _))
      (TwoWayOCN.Steps.step hst₂ (TwoWayOCN.Steps.refl _))
  exact Prod.ext (congrArg OCNCfg.q heq) (congrArg OCNCfg.pos heq)

end PNP.AlmagorCY25TwoWayOneCounterNetsCore

