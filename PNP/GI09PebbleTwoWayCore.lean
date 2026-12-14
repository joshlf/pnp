/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import PNP.RS59FiniteAutomataCore
import PNP.RS59DecisionAndSeparationTheorem
import PNP.Sipser80ConfigTreeCore

/-!
# Geffert–Ištoňová (2009) Pebble Two-Way Automata Core Model and Segment Encoding

This module formalizes the computational models, segment-encoding map `P`, and stationary-chain
elimination core supporting:

- Viliam Geffert and Ľubomíra Ištoňová,
  *"Translation from Classical Two-Way Automata to Pebble Two-Way Automata"*,
  *EPTCS* 3:131–140 (2009), `doi:10.4204/EPTCS.3.12`.

## Contents

1. **Tape Indexing & Head/Pebble Movement (`Section 1`):**
   Endmarked tape indexing `tapeSymAt` aligned with `PNP.RS59FiniteAutomataCore.TwoWayDFA.fullTape`,
   classical head moves `MoveDir` (`-1, 0, +1`), and pebble moves `PebbleMove`
   (`-1, 0, +1, -1•, +1•`).
2. **Classical Two-Way Finite Automata (`Section 2`):**
   `Classical2FA` (`2NFA` and `IsDet` `2DFA`) with endmarker boundary invariants, reachability,
   acceptance, state reindexing, and executable deterministic stepping `ofDet` / `runDet`.
3. **One-Pebble Two-Way Finite Automata (`Section 3`):**
   `Pebble2FA` (`pebble-2NFA` and `IsDet` `pebble-2DFA`) enforcing no pebble movement without pebble
   presence and endmarker bounds, plus executable deterministic stepping.
4. **Rabin–Scott `TwoWayDFA` Embedding (`Section 4`):**
   Exact language-preserving embedding `rs59ToClassical2FA` from
   `PNP.RS59FiniteAutomataCore.TwoWayDFA` into deterministic `Classical2FA` with `|Q| + 1` states.
5. **Segment Encoding `P(w)` & Flat-Index Bijection (`Section 5`):**
   Unambiguous stopper alphabet `SegSym` (`plain`, `boxed`, `stopL`, `stopR`), the encoding
   `segEncodeP` (`P(w)`, Eq. (1), including `P(ε) = [stopR, stopL]`), and the lockstep flat-index
   characterization `tapeSymAt_segEncodeP` connecting `(p, h)` to `p * (|w| + 2) + h`.
6. **Computable `Det2DFA` & Stationary-Chain Elimination (`Section 6`):**
   Computable finite search (`firstFin`, `nextFin`), `Det2DFA`, non-accepting subsystem extraction
   `NonAccSub` / `buildNonAccSub`, bounded stationary `d = 0` chain resolution (`resolveStay`,
   `stayRes`, `directAcc`, `stepS`) with soundness and pigeonhole fuel-completeness, lexicographic
   `PosState` configuration space (`cfgStep`), and `classicalDetToDet2DFA` / `const1State2DFA`.
-/

set_option autoImplicit false

namespace PNP.GI09PebbleTwoWayCore

open PNP.RS59FiniteAutomataCore
open PNP.RS59DecisionAndSeparationTheorem
open PNP.Sipser80ConfigTreeCore

/-! ## Section 1: Endmarked Tape Indexing and Movement Actions -/

/-- Head movement direction for a classical two-way finite automaton (`-1`, `0`, `+1`). -/
inductive MoveDir where
  -- Move one tape cell to the left (`-1`).
  | left
  -- Remain on the current tape cell (`0`).
  | stay
  -- Move one tape cell to the right (`+1`).
  | right
  deriving DecidableEq, Repr

/-- `Fintype` instance for `MoveDir`. -/
instance instFintypeMoveDir : Fintype MoveDir :=
  Fintype.ofEquiv (Fin 3)
    ⟨fun i => match i.val with | 0 => .left | 1 => .stay | _ => .right,
     fun d => match d with | .left => ⟨0, by omega⟩ | .stay => ⟨1, by omega⟩ | .right => ⟨2, by omega⟩,
     fun i => by rcases i with ⟨v, hv⟩; match v with | 0 => rfl | 1 => rfl | 2 => rfl,
     fun d => by cases d <;> rfl⟩

/-- `Fintype.card MoveDir = 3`. -/
@[simp] theorem card_moveDir : Fintype.card MoveDir = 3 := by
  decide

/-- Apply a classical head movement `d` to tape position `h : Fin n`, returning `none` only if `d`
would step outside `0 .. n - 1`. -/
def applyMove {n : ℕ} (h : Fin n) (d : MoveDir) : Option (Fin n) :=
  match d with
  | .left => if hz : h.val = 0 then none else some ⟨h.val - 1, by omega⟩
  | .stay => some h
  | .right => if hr : h.val + 1 < n then some ⟨h.val + 1, hr⟩ else none

/-- Head and pebble movement action for a one-pebble two-way finite automaton
(`-1, 0, +1, -1•, +1•`). -/
inductive PebbleMove where
  -- Move the input head left without moving the pebble (`-1`).
  | left
  -- Keep both input head and pebble stationary (`0`).
  | stay
  -- Move the input head right without moving the pebble (`+1`).
  | right
  -- Move both the input head and the pebble one cell left (`-1•`).
  | leftPeb
  -- Move both the input head and the pebble one cell right (`+1•`).
  | rightPeb
  deriving DecidableEq, Repr

/-- `Fintype` instance for `PebbleMove`. -/
instance instFintypePebbleMove : Fintype PebbleMove :=
  Fintype.ofEquiv (Fin 5)
    ⟨fun i => match i.val with
      | 0 => .left | 1 => .stay | 2 => .right | 3 => .leftPeb | _ => .rightPeb,
     fun d => match d with
      | .left => ⟨0, by omega⟩ | .stay => ⟨1, by omega⟩ | .right => ⟨2, by omega⟩
      | .leftPeb => ⟨3, by omega⟩ | .rightPeb => ⟨4, by omega⟩,
     fun i => by rcases i with ⟨v, hv⟩; match v with
      | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl,
     fun d => by cases d <;> rfl⟩

/-- `Fintype.card PebbleMove = 5`. -/
@[simp] theorem card_pebbleMove : Fintype.card PebbleMove = 5 := by
  decide

/-- Embed a head-only classical direction into `PebbleMove`. -/
def PebbleMove.ofMoveDir : MoveDir → PebbleMove
  | .left => .left
  | .stay => .stay
  | .right => .right

/-- `PebbleMove.ofMoveDir` is injective. -/
theorem PebbleMove.ofMoveDir_injective : Function.Injective PebbleMove.ofMoveDir := by
  intro d₁ d₂ h
  cases d₁ <;> cases d₂ <;> simp [PebbleMove.ofMoveDir] at h <;> rfl

/-- Apply a pebble automaton move `d` to `(head, pebble)` on a tape of length `n`. Pebble-carrying
moves require `h = p` and stay within `0 .. n - 1`. -/
def applyPebbleMove {n : ℕ} (h p : Fin n) (d : PebbleMove) : Option (Fin n × Fin n) :=
  match d with
  | .left => if hz : h.val = 0 then none else some (⟨h.val - 1, by omega⟩, p)
  | .stay => some (h, p)
  | .right => if hr : h.val + 1 < n then some (⟨h.val + 1, hr⟩, p) else none
  | .leftPeb =>
      if hpeb : h = p then
        if hz : h.val = 0 then none
        else some (⟨h.val - 1, by omega⟩, ⟨h.val - 1, by omega⟩)
      else none
  | .rightPeb =>
      if hpeb : h = p then
        if hr : h.val + 1 < n then some (⟨h.val + 1, hr⟩, ⟨h.val + 1, hr⟩)
        else none
      else none

/-- Symbol stored at cell `i : Fin (w.length + 2)` of the endmarked input tape `⊢ w ⊣`. -/
def tapeSymAt {α : Type} (w : List α) (i : Fin (w.length + 2)) : TapeSym α :=
  if h0 : i.val = 0 then .leftEnd
  else if h1 : i.val ≤ w.length then .sym (w[i.val - 1]'(by omega))
  else .rightEnd

/-- Cell `0` of `⊢ w ⊣` carries the left endmarker `.leftEnd`. -/
@[simp] theorem tapeSymAt_zero {α : Type} (w : List α) :
    tapeSymAt w ⟨0, by omega⟩ = .leftEnd := by
  simp [tapeSymAt]

/-- Cell `w.length + 1` of `⊢ w ⊣` carries the right endmarker `.rightEnd`. -/
@[simp] theorem tapeSymAt_last {α : Type} (w : List α) :
    tapeSymAt w ⟨w.length + 1, by omega⟩ = .rightEnd := by
  simp [tapeSymAt]

/-- Interior cells `1 ≤ i ≤ w.length` carry `.sym w[i - 1]`. -/
theorem tapeSymAt_interior {α : Type} (w : List α) (i : Fin (w.length + 2))
    (h0 : i.val ≠ 0) (h1 : i.val ≤ w.length) :
    tapeSymAt w i = .sym (w[i.val - 1]'(by omega)) := by
  simp [tapeSymAt, h0, h1]

/-- `tapeSymAt w i = .leftEnd` if and only if `i.val = 0`. -/
theorem tapeSymAt_eq_leftEnd_iff {α : Type} (w : List α) (i : Fin (w.length + 2)) :
    tapeSymAt w i = .leftEnd ↔ i.val = 0 := by
  unfold tapeSymAt
  split_ifs with h0 h1
  · exact ⟨fun _ => h0, fun _ => rfl⟩
  · constructor
    · intro h; cases h
    · intro h; exact (h0 h).elim
  · constructor
    · intro h; cases h
    · intro h; exact (h0 h).elim

/-- `tapeSymAt w i = .rightEnd` if and only if `i.val = w.length + 1`. -/
theorem tapeSymAt_eq_rightEnd_iff {α : Type} (w : List α) (i : Fin (w.length + 2)) :
    tapeSymAt w i = .rightEnd ↔ i.val = w.length + 1 := by
  unfold tapeSymAt
  split_ifs with h0 h1
  · constructor
    · intro h; cases h
    · intro h; omega
  · constructor
    · intro h; cases h
    · intro h; omega
  · have hi := i.isLt
    exact ⟨fun _ => by omega, fun _ => rfl⟩

/-- `tapeSymAt w i` agrees identically with indexing `RS59FiniteAutomataCore.TwoWayDFA.fullTape w`. -/
theorem tapeSymAt_eq_fullTape {α : Type} (w : List α) (i : Fin (w.length + 2)) :
    tapeSymAt w i = (TwoWayDFA.fullTape w)[i.val]'(by simp [i.isLt]) := by
  unfold TwoWayDFA.fullTape TwoWayDFA.prefixTape
  rcases i with ⟨v, hv⟩
  cases v with
  | zero => simp [tapeSymAt]
  | succ k =>
      by_cases hk : k < w.length
      · have hle : k + 1 ≤ w.length := by omega
        have hne : (⟨k + 1, hv⟩ : Fin (w.length + 2)).val ≠ 0 := by simp
        rw [tapeSymAt_interior w ⟨k + 1, hv⟩ hne hle]
        simp only [List.cons_append, List.getElem_cons_succ]
        rw [List.getElem_append_left (by simp [hk])]
        simp
      · have heq : k = w.length := by omega
        subst heq
        rw [tapeSymAt_last]
        simp only [List.cons_append, List.getElem_cons_succ]
        rw [List.getElem_append_right (by simp)]
        simp

/-! ## Section 2: Classical Two-Way Finite Automata (`Classical2FA`) -/

/-- A classical two-way nondeterministic finite automaton (`2NFA`) `A = (Q, α, δ, q_I, F)` operating
on `⊢ w ⊣` with head directions `{-1, 0, +1}` and endmarker boundary safety. -/
structure Classical2FA (Q α : Type) where
  -- Initial state `q_I`.
  start : Q
  -- Accepting state predicate `F ⊆ Q`.
  accept : Q → Bool
  -- Transition relation `δ(q, a) ∋ (q', d)`.
  delta : Q → TapeSym α → Q → MoveDir → Bool
  -- No transition moves left off the left endmarker `⊢`.
  validLeft : ∀ q q', delta q .leftEnd q' .left = false
  -- No transition moves right off the right endmarker `⊣`.
  validRight : ∀ q q', delta q .rightEnd q' .right = false

namespace Classical2FA

/-- Determinism predicate (`2DFA`): at most one outgoing transition per `(q, a)`. -/
def IsDet {Q α : Type} (A : Classical2FA Q α) : Prop :=
  ∀ q a q₁ d₁ q₂ d₂,
    A.delta q a q₁ d₁ = true → A.delta q a q₂ d₂ = true → q₁ = q₂ ∧ d₁ = d₂

/-- Single-step relation on configurations `(q, h)` over `⊢ w ⊣`. -/
def Step {Q α : Type} (A : Classical2FA Q α) (w : List α)
    (c₁ c₂ : Q × Fin (w.length + 2)) : Prop :=
  ∃ d : MoveDir,
    A.delta c₁.1 (tapeSymAt w c₁.2) c₂.1 d = true ∧ applyMove c₁.2 d = some c₂.2

/-- A valid `delta` transition always produces an in-bounds next head position. -/
theorem applyMove_of_delta {Q α : Type} (A : Classical2FA Q α) (w : List α)
    {q q' : Q} {h : Fin (w.length + 2)} {d : MoveDir}
    (hd : A.delta q (tapeSymAt w h) q' d = true) :
    ∃ h' : Fin (w.length + 2), applyMove h d = some h' := by
  cases d with
  | left =>
      have hne : h.val ≠ 0 := by
        intro hz
        have hs : tapeSymAt w h = .leftEnd := (tapeSymAt_eq_leftEnd_iff w h).mpr hz
        rw [hs, A.validLeft] at hd
        cases hd
      exact ⟨⟨h.val - 1, by omega⟩, by simp [applyMove, hne]⟩
  | stay => exact ⟨h, rfl⟩
  | right =>
      have hne : h.val ≠ w.length + 1 := by
        intro hl
        have hs : tapeSymAt w h = .rightEnd := (tapeSymAt_eq_rightEnd_iff w h).mpr hl
        rw [hs, A.validRight] at hd
        cases hd
      have hlt : h.val + 1 < w.length + 2 := by have := h.isLt; omega
      exact ⟨⟨h.val + 1, hlt⟩, by simp [applyMove, hlt]⟩

/-- Determinism implies `Step` is functional. -/
theorem step_unique_of_isDet {Q α : Type} {A : Classical2FA Q α} (hDet : A.IsDet)
    {w : List α} {c c₁ c₂ : Q × Fin (w.length + 2)}
    (h1 : A.Step w c c₁) (h2 : A.Step w c c₂) : c₁ = c₂ := by
  rcases c₁ with ⟨q₁, h₁⟩
  rcases c₂ with ⟨q₂, h₂⟩
  rcases h1 with ⟨d₁, hd₁, hm₁⟩
  rcases h2 with ⟨d₂, hd₂, hm₂⟩
  obtain ⟨hq, hd⟩ := hDet c.1 (tapeSymAt w c.2) q₁ d₁ q₂ d₂ hd₁ hd₂
  subst hd
  rw [hm₁] at hm₂
  cases hm₂
  exact Prod.ext hq rfl

/-- Multi-step reachability on `⊢ w ⊣`. -/
def Reach {Q α : Type} (A : Classical2FA Q α) (w : List α)
    (c₁ c₂ : Q × Fin (w.length + 2)) : Prop :=
  Relation.ReflTransGen (A.Step w) c₁ c₂

/-- Exact `t`-step reachability on `⊢ w ⊣`. -/
inductive ReachIn {Q α : Type} (A : Classical2FA Q α) (w : List α) :
    ℕ → Q × Fin (w.length + 2) → Q × Fin (w.length + 2) → Prop where
  -- Zero-step reflexive reachability.
  | zero (c : Q × Fin (w.length + 2)) : ReachIn A w 0 c c
  -- Prepending one `Step`.
  | step {t : ℕ} {c₁ c₂ c₃ : Q × Fin (w.length + 2)}
      (h1 : A.Step w c₁ c₂) (h2 : ReachIn A w t c₂ c₃) : ReachIn A w (t + 1) c₁ c₃

/-- `Reach` holds iff `ReachIn` holds for some step count `t`. -/
theorem reach_iff_exists_reachIn {Q α : Type} (A : Classical2FA Q α) (w : List α)
    (c₁ c₂ : Q × Fin (w.length + 2)) :
    A.Reach w c₁ c₂ ↔ ∃ t, A.ReachIn w t c₁ c₂ := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, .zero _⟩
    | tail _ hstep ih =>
        obtain ⟨t, ht⟩ := ih
        have htrans : ∀ {k} {a b c}, A.ReachIn w k a b → A.Step w b c → A.ReachIn w (k + 1) a c := by
          intro k a b c hr hs
          induction hr with
          | zero _ => exact .step hs (.zero _)
          | step h1 _ ihr => exact .step h1 (ihr hs)
        exact ⟨t + 1, htrans ht hstep⟩
  · rintro ⟨t, ht⟩
    induction ht with
    | zero _ => exact .refl
    | step h1 _ ih => exact .head h1 ih

/-- Initial configuration `(A.start, 0)` with head on `⊢`. -/
def initCfg {Q α : Type} (A : Classical2FA Q α) (w : List α) : Q × Fin (w.length + 2) :=
  (A.start, ⟨0, by omega⟩)

/-- `A` accepts `w` iff an accepting state is reachable from `(A.start, 0)` anywhere on `⊢ w ⊣`. -/
def Accepts {Q α : Type} (A : Classical2FA Q α) (w : List α) : Prop :=
  ∃ q h, A.Reach w (A.initCfg w) (q, h) ∧ A.accept q = true

/-- `A` halts on `w` iff some configuration reachable from `(A.start, 0)` has no outgoing step. -/
def Halts {Q α : Type} (A : Classical2FA Q α) (w : List α) : Prop :=
  ∃ c, A.Reach w (A.initCfg w) c ∧ ∀ c', ¬ A.Step w c c'

/-- Transport a `Classical2FA` along a state equivalence `e : Q ≃ Q'`. -/
def reindex {Q Q' α : Type} (e : Q ≃ Q') (A : Classical2FA Q α) : Classical2FA Q' α where
  start := e A.start
  accept q := A.accept (e.symm q)
  delta q a q' d := A.delta (e.symm q) a (e.symm q') d
  validLeft q q' := A.validLeft (e.symm q) (e.symm q')
  validRight q q' := A.validRight (e.symm q) (e.symm q')

/-- `reindex` preserves determinism. -/
theorem reindex_isDet {Q Q' α : Type} (e : Q ≃ Q') {A : Classical2FA Q α} (h : A.IsDet) :
    (A.reindex e).IsDet := by
  intro q a q₁ d₁ q₂ d₂ h1 h2
  obtain ⟨hq, hd⟩ := h (e.symm q) a (e.symm q₁) d₁ (e.symm q₂) d₂ h1 h2
  exact ⟨e.symm.injective hq, hd⟩

/-- `reindex` preserves `Step`. -/
theorem reindex_step_iff {Q Q' α : Type} (e : Q ≃ Q') (A : Classical2FA Q α) (w : List α)
    (c₁ c₂ : Q × Fin (w.length + 2)) :
    (A.reindex e).Step w (e c₁.1, c₁.2) (e c₂.1, c₂.2) ↔ A.Step w c₁ c₂ := by
  simp [Step, reindex]

/-- `reindex` preserves `Accepts`. -/
theorem reindex_accepts {Q Q' α : Type} (e : Q ≃ Q') (A : Classical2FA Q α) (w : List α) :
    (A.reindex e).Accepts w ↔ A.Accepts w := by
  constructor
  · rintro ⟨q, h, hr, hacc⟩
    have hmap : ∀ {c₁ c₂}, (A.reindex e).Reach w c₁ c₂ →
        A.Reach w (e.symm c₁.1, c₁.2) (e.symm c₂.1, c₂.2) := by
      intro c₁ c₂ hreach
      induction hreach with
      | refl => exact .refl
      | tail _ hst ih =>
          refine ih.tail ?_
          rcases hst with ⟨d, hd, hm⟩
          exact ⟨d, hd, hm⟩
    have hr' := hmap hr
    simp only [initCfg, reindex, Equiv.symm_apply_apply] at hr' hacc
    exact ⟨e.symm q, h, hr', hacc⟩
  · rintro ⟨q, h, hr, hacc⟩
    have hmap : ∀ {c₁ c₂}, A.Reach w c₁ c₂ →
        (A.reindex e).Reach w (e c₁.1, c₁.2) (e c₂.1, c₂.2) := by
      intro c₁ c₂ hreach
      induction hreach with
      | refl => exact .refl
      | tail _ hst ih =>
          exact ih.tail ((reindex_step_iff e A w _ _).mpr hst)
    exact ⟨e q, h, hmap hr, by simp [reindex, hacc]⟩

/-- Construct a deterministic `Classical2FA` directly from a partial step function
`step : Q → TapeSym α → Option (Q × MoveDir)`. -/
def ofDet {Q α : Type} [DecidableEq Q]
    (start : Q) (accept : Q → Bool) (step : Q → TapeSym α → Option (Q × MoveDir))
    (hLeft : ∀ q q', step q .leftEnd ≠ some (q', .left))
    (hRight : ∀ q q', step q .rightEnd ≠ some (q', .right)) : Classical2FA Q α where
  start := start
  accept := accept
  delta q a q' d := decide (step q a = some (q', d))
  validLeft q q' := by simp [hLeft q q']
  validRight q q' := by simp [hRight q q']

/-- `ofDet` is always deterministic. -/
theorem ofDet_isDet {Q α : Type} [DecidableEq Q]
    (start : Q) (accept : Q → Bool) (step : Q → TapeSym α → Option (Q × MoveDir))
    (hLeft : ∀ q q', step q .leftEnd ≠ some (q', .left))
    (hRight : ∀ q q', step q .rightEnd ≠ some (q', .right)) :
    (ofDet start accept step hLeft hRight).IsDet := by
  intro q a q₁ d₁ q₂ d₂ h1 h2
  simp only [ofDet, decide_eq_true_eq] at h1 h2
  rw [h1] at h2
  cases h2
  exact ⟨rfl, rfl⟩

/-- `Step` of `ofDet` reduces directly to `step` and `applyMove`. -/
theorem ofDet_step_iff {Q α : Type} [DecidableEq Q]
    (start : Q) (accept : Q → Bool) (step : Q → TapeSym α → Option (Q × MoveDir))
    (hLeft : ∀ q q', step q .leftEnd ≠ some (q', .left))
    (hRight : ∀ q q', step q .rightEnd ≠ some (q', .right))
    (w : List α) (c₁ c₂ : Q × Fin (w.length + 2)) :
    (ofDet start accept step hLeft hRight).Step w c₁ c₂ ↔
      ∃ d, step c₁.1 (tapeSymAt w c₁.2) = some (c₂.1, d) ∧ applyMove c₁.2 d = some c₂.2 := by
  simp [Step, ofDet]

/-- Single computable configuration step for a partial deterministic `2DFA` transition function. -/
def detCfgStep {Q α : Type} (step : Q → TapeSym α → Option (Q × MoveDir))
    (w : List α) (c : Q × Fin (w.length + 2)) : Option (Q × Fin (w.length + 2)) :=
  match step c.1 (tapeSymAt w c.2) with
  | none => none
  | some (q', d) => (applyMove c.2 d).map fun h' => (q', h')

/-- Executable bounded trace checker for a deterministic `2DFA`: returns `true` iff an accepting
state is visited within `fuel` steps. -/
def detAcceptsWithin {Q α : Type} (start : Q) (accept : Q → Bool)
    (step : Q → TapeSym α → Option (Q × MoveDir)) (w : List α) :
    ℕ → Q × Fin (w.length + 2) → Bool
  | 0, c => accept c.1
  | fuel + 1, c =>
      accept c.1 ||
      match detCfgStep step w c with
      | none => false
      | some c' => detAcceptsWithin start accept step w fuel c'

/-- If `detAcceptsWithin` returns `true`, then `ofDet` accepts `w`. -/
theorem accepts_of_detAcceptsWithin {Q α : Type} [DecidableEq Q]
    (start : Q) (accept : Q → Bool) (step : Q → TapeSym α → Option (Q × MoveDir))
    (hLeft : ∀ q q', step q .leftEnd ≠ some (q', .left))
    (hRight : ∀ q q', step q .rightEnd ≠ some (q', .right))
    (w : List α) (fuel : ℕ) :
    ∀ c, detAcceptsWithin start accept step w fuel c = true →
      ∃ q h, (ofDet start accept step hLeft hRight).Reach w c (q, h) ∧ accept q = true := by
  induction fuel with
  | zero =>
      intro c hc
      simp only [detAcceptsWithin] at hc
      exact ⟨c.1, c.2, .refl, hc⟩
  | succ fuel ih =>
      intro c hc
      simp only [detAcceptsWithin, Bool.or_eq_true] at hc
      rcases hc with hacc | hnext
      · exact ⟨c.1, c.2, .refl, hacc⟩
      · cases hst : detCfgStep step w c with
        | none => rw [hst] at hnext; cases hnext
        | some c' =>
            rw [hst] at hnext
            obtain ⟨q, h, hr, hacc⟩ := ih c' hnext
            have hstep : (ofDet start accept step hLeft hRight).Step w c c' := by
              rw [ofDet_step_iff]
              unfold detCfgStep at hst
              cases hs : step c.1 (tapeSymAt w c.2) with
              | none => rw [hs] at hst; cases hst
              | some qd =>
                  rcases qd with ⟨q₁, d₁⟩
                  rw [hs] at hst
                  dsimp only at hst
                  cases hm : applyMove c.2 d₁ with
                  | none => rw [hm] at hst; cases hst
                  | some h₁ =>
                      rw [hm] at hst
                      simp only [Option.map_some, Option.some.injEq] at hst
                      subst hst
                      exact ⟨d₁, rfl, hm⟩
            exact ⟨q, h, .head hstep hr, hacc⟩

/-- In a deterministic `Classical2FA`, if `c` reaches a halting configuration `hCfg` without
visiting any accepting state along the way, then no accepting state is reachable from `c`. -/
theorem not_accept_of_det_halt {Q α : Type} {A : Classical2FA Q α} (hDet : A.IsDet)
    (w : List α) :
    ∀ {t : ℕ} {c hCfg : Q × Fin (w.length + 2)},
      A.ReachIn w t c hCfg →
      (∀ c', ¬ A.Step w hCfg c') →
      (∀ s ≤ t, ∀ mid, A.ReachIn w s c mid → A.accept mid.1 = false) →
      ∀ q h, A.Reach w c (q, h) → A.accept q = false := by
  intro t c hCfg hR hHalt hNoAcc q h hReach
  rw [reach_iff_exists_reachIn] at hReach
  obtain ⟨k, hk⟩ := hReach
  have hgen : ∀ (k : ℕ) (c cEnd : Q × Fin (w.length + 2)) (t : ℕ),
      A.ReachIn w k c cEnd → A.ReachIn w t c hCfg →
      (∀ s ≤ t, ∀ mid, A.ReachIn w s c mid → A.accept mid.1 = false) →
      A.accept cEnd.1 = false := by
    intro k' c' cEnd' t' hk'
    induction hk' generalizing t' with
    | zero c0 => intro _ hNo; exact hNo 0 (Nat.zero_le t') c0 (.zero c0)
    | step h1 h2 ih =>
        intro hR' hNo
        cases hR' with
        | zero _ => exact (hHalt _ h1).elim
        | step h1' h2' =>
            have heq := step_unique_of_isDet hDet h1 h1'
            subst heq
            exact ih _ h2' (fun s hs mid hmid => hNo (s + 1) (Nat.succ_le_succ hs) mid (.step h1' hmid))
  exact hgen k c (q, h) t hk hR hNoAcc

end Classical2FA

/-! ## Section 3: One-Pebble Two-Way Finite Automata (`Pebble2FA`) -/

/-- A one-pebble two-way nondeterministic finite automaton (`pebble-2NFA`) `M = (Q, α, δ, q_I, F)`
operating on `⊢ w ⊣` with one movable pebble starting at `⊢`. -/
structure Pebble2FA (Q α : Type) where
  -- Initial state `q_I`.
  start : Q
  -- Accepting state predicate `F ⊆ Q`.
  accept : Q → Bool
  -- Transition relation `δ(q, a, hasPeb) ∋ (q', d)`.
  delta : Q → TapeSym α → Bool → Q → PebbleMove → Bool
  -- Pebble movement actions (`-1•`, `+1•`) are forbidden when the pebble is absent.
  validNoPeb : ∀ q a q',
    delta q a false q' .leftPeb = false ∧ delta q a false q' .rightPeb = false
  -- No transition moves left off `⊢`.
  validLeft : ∀ q b q',
    delta q .leftEnd b q' .left = false ∧ delta q .leftEnd b q' .leftPeb = false
  -- No transition moves right off `⊣`.
  validRight : ∀ q b q',
    delta q .rightEnd b q' .right = false ∧ delta q .rightEnd b q' .rightPeb = false

namespace Pebble2FA

/-- Configuration `(state, head, pebble)` of a `Pebble2FA` on `⊢ w ⊣`. -/
abbrev Cfg (Q : Type) (n : ℕ) : Type := Q × Fin n × Fin n

/-- Determinism predicate (`pebble-2DFA`): at most one outgoing transition per `(q, a, hasPeb)`. -/
def IsDet {Q α : Type} (M : Pebble2FA Q α) : Prop :=
  ∀ q a b q₁ d₁ q₂ d₂,
    M.delta q a b q₁ d₁ = true → M.delta q a b q₂ d₂ = true → q₁ = q₂ ∧ d₁ = d₂

/-- Single-step relation on configurations `(q, h, p)` over `⊢ w ⊣`. -/
def Step {Q α : Type} (M : Pebble2FA Q α) (w : List α)
    (c₁ c₂ : Cfg Q (w.length + 2)) : Prop :=
  ∃ d : PebbleMove,
    M.delta c₁.1 (tapeSymAt w c₁.2.1) (decide (c₁.2.1 = c₁.2.2)) c₂.1 d = true ∧
      applyPebbleMove c₁.2.1 c₁.2.2 d = some c₂.2

/-- Every valid `Pebble2FA` transition produces an in-bounds next `(head, pebble)`. -/
theorem applyPebbleMove_of_delta {Q α : Type} (M : Pebble2FA Q α) (w : List α)
    {q q' : Q} {h p : Fin (w.length + 2)} {d : PebbleMove}
    (hd : M.delta q (tapeSymAt w h) (decide (h = p)) q' d = true) :
    ∃ hp' : Fin (w.length + 2) × Fin (w.length + 2), applyPebbleMove h p d = some hp' := by
  cases d with
  | left =>
      have hne : h.val ≠ 0 := by
        intro hz
        have hs := (tapeSymAt_eq_leftEnd_iff w h).mpr hz
        rw [hs, (M.validLeft q _ q').1] at hd; cases hd
      exact ⟨(⟨h.val - 1, by omega⟩, p), by simp [applyPebbleMove, hne]⟩
  | stay => exact ⟨(h, p), rfl⟩
  | right =>
      have hne : h.val ≠ w.length + 1 := by
        intro hl
        have hs := (tapeSymAt_eq_rightEnd_iff w h).mpr hl
        rw [hs, (M.validRight q _ q').1] at hd; cases hd
      have hlt : h.val + 1 < w.length + 2 := by have := h.isLt; omega
      exact ⟨(⟨h.val + 1, hlt⟩, p), by simp [applyPebbleMove, hlt]⟩
  | leftPeb =>
      have hpeb : h = p := by
        by_contra hne
        have hf : decide (h = p) = false := decide_eq_false hne
        rw [hf, (M.validNoPeb q _ q').1] at hd; cases hd
      have hne : h.val ≠ 0 := by
        intro hz
        have hs := (tapeSymAt_eq_leftEnd_iff w h).mpr hz
        rw [hs, (M.validLeft q _ q').2] at hd; cases hd
      subst hpeb
      exact ⟨(⟨h.val - 1, by omega⟩, ⟨h.val - 1, by omega⟩),
        by simp [applyPebbleMove, hne]⟩
  | rightPeb =>
      have hpeb : h = p := by
        by_contra hne
        have hf : decide (h = p) = false := decide_eq_false hne
        rw [hf, (M.validNoPeb q _ q').2] at hd; cases hd
      have hne : h.val ≠ w.length + 1 := by
        intro hl
        have hs := (tapeSymAt_eq_rightEnd_iff w h).mpr hl
        rw [hs, (M.validRight q _ q').2] at hd; cases hd
      have hlt : h.val + 1 < w.length + 2 := by have := h.isLt; omega
      subst hpeb
      exact ⟨(⟨h.val + 1, hlt⟩, ⟨h.val + 1, hlt⟩),
        by simp [applyPebbleMove, hlt]⟩

/-- Determinism implies `Pebble2FA.Step` is functional. -/
theorem step_unique_of_isDet {Q α : Type} {M : Pebble2FA Q α} (hDet : M.IsDet)
    {w : List α} {c c₁ c₂ : Cfg Q (w.length + 2)}
    (h1 : M.Step w c c₁) (h2 : M.Step w c c₂) : c₁ = c₂ := by
  rcases c₁ with ⟨q₁, hp₁⟩
  rcases c₂ with ⟨q₂, hp₂⟩
  rcases h1 with ⟨d₁, hd₁, hm₁⟩
  rcases h2 with ⟨d₂, hd₂, hm₂⟩
  obtain ⟨hq, hd⟩ := hDet c.1 (tapeSymAt w c.2.1) (decide (c.2.1 = c.2.2)) q₁ d₁ q₂ d₂ hd₁ hd₂
  subst hd
  rw [hm₁] at hm₂
  cases hm₂
  exact Prod.ext hq rfl

/-- Multi-step reachability for `Pebble2FA`. -/
def Reach {Q α : Type} (M : Pebble2FA Q α) (w : List α)
    (c₁ c₂ : Cfg Q (w.length + 2)) : Prop :=
  Relation.ReflTransGen (M.Step w) c₁ c₂

/-- Exact `t`-step reachability for `Pebble2FA`. -/
inductive ReachIn {Q α : Type} (M : Pebble2FA Q α) (w : List α) :
    ℕ → Cfg Q (w.length + 2) → Cfg Q (w.length + 2) → Prop where
  -- Zero-step reflexive reachability.
  | zero (c : Cfg Q (w.length + 2)) : ReachIn M w 0 c c
  -- Prepending one `Step`.
  | step {t : ℕ} {c₁ c₂ c₃ : Cfg Q (w.length + 2)}
      (h1 : M.Step w c₁ c₂) (h2 : ReachIn M w t c₂ c₃) : ReachIn M w (t + 1) c₁ c₃

/-- `Reach` holds iff `ReachIn` holds for some step count `t`. -/
theorem reach_iff_exists_reachIn {Q α : Type} (M : Pebble2FA Q α) (w : List α)
    (c₁ c₂ : Cfg Q (w.length + 2)) :
    M.Reach w c₁ c₂ ↔ ∃ t, M.ReachIn w t c₁ c₂ := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, .zero _⟩
    | tail _ hstep ih =>
        obtain ⟨t, ht⟩ := ih
        have htrans : ∀ {k} {a b c}, M.ReachIn w k a b → M.Step w b c → M.ReachIn w (k + 1) a c := by
          intro k a b c hr hs
          induction hr with
          | zero _ => exact .step hs (.zero _)
          | step h1 _ ihr => exact .step h1 (ihr hs)
        exact ⟨t + 1, htrans ht hstep⟩
  · rintro ⟨t, ht⟩
    induction ht with
    | zero _ => exact .refl
    | step h1 _ ih => exact .head h1 ih

/-- Initial configuration `(M.start, 0, 0)` with head and pebble both on `⊢`. -/
def initCfg {Q α : Type} (M : Pebble2FA Q α) (w : List α) : Cfg Q (w.length + 2) :=
  (M.start, ⟨0, by omega⟩, ⟨0, by omega⟩)

/-- `M` accepts `w` iff an accepting state is reachable from `(M.start, 0, 0)` at any head and
pebble positions. -/
def Accepts {Q α : Type} (M : Pebble2FA Q α) (w : List α) : Prop :=
  ∃ q h p, M.Reach w (M.initCfg w) (q, h, p) ∧ M.accept q = true

/-- `M` halts on `w` iff some reachable configuration has no outgoing step. -/
def Halts {Q α : Type} (M : Pebble2FA Q α) (w : List α) : Prop :=
  ∃ c, M.Reach w (M.initCfg w) c ∧ ∀ c', ¬ M.Step w c c'

/-- Transport a `Pebble2FA` along a state equivalence `e : Q ≃ Q'`. -/
def reindex {Q Q' α : Type} (e : Q ≃ Q') (M : Pebble2FA Q α) : Pebble2FA Q' α where
  start := e M.start
  accept q := M.accept (e.symm q)
  delta q a b q' d := M.delta (e.symm q) a b (e.symm q') d
  validNoPeb q a q' := M.validNoPeb (e.symm q) a (e.symm q')
  validLeft q b q' := M.validLeft (e.symm q) b (e.symm q')
  validRight q b q' := M.validRight (e.symm q) b (e.symm q')

/-- `reindex` preserves determinism. -/
theorem reindex_isDet {Q Q' α : Type} (e : Q ≃ Q') {M : Pebble2FA Q α} (h : M.IsDet) :
    (M.reindex e).IsDet := by
  intro q a b q₁ d₁ q₂ d₂ h1 h2
  obtain ⟨hq, hd⟩ := h (e.symm q) a b (e.symm q₁) d₁ (e.symm q₂) d₂ h1 h2
  exact ⟨e.symm.injective hq, hd⟩

/-- `reindex` preserves `Accepts`. -/
theorem reindex_accepts {Q Q' α : Type} (e : Q ≃ Q') (M : Pebble2FA Q α) (w : List α) :
    (M.reindex e).Accepts w ↔ M.Accepts w := by
  constructor
  · rintro ⟨q, h, p, hr, hacc⟩
    have hmap : ∀ {c₁ c₂}, (M.reindex e).Reach w c₁ c₂ →
        M.Reach w (e.symm c₁.1, c₁.2) (e.symm c₂.1, c₂.2) := by
      intro c₁ c₂ hreach
      induction hreach with
      | refl => exact .refl
      | tail _ hst ih =>
          refine ih.tail ?_
          rcases hst with ⟨d, hd, hm⟩
          exact ⟨d, hd, hm⟩
    have hr' := hmap hr
    simp only [initCfg, reindex, Equiv.symm_apply_apply] at hr' hacc
    exact ⟨e.symm q, h, p, hr', hacc⟩
  · rintro ⟨q, h, p, hr, hacc⟩
    have hmap : ∀ {c₁ c₂}, M.Reach w c₁ c₂ →
        (M.reindex e).Reach w (e c₁.1, c₁.2) (e c₂.1, c₂.2) := by
      intro c₁ c₂ hreach
      induction hreach with
      | refl => exact .refl
      | tail _ hst ih =>
          refine ih.tail ?_
          rcases hst with ⟨d, hd, hm⟩
          exact ⟨d, by simpa [reindex] using hd, hm⟩
    exact ⟨e q, h, p, hmap hr, by simp [reindex, hacc]⟩

/-- Construct a deterministic `Pebble2FA` directly from a partial step function
`step : Q → TapeSym α → Bool → Option (Q × PebbleMove)`. -/
def ofDet {Q α : Type} [DecidableEq Q]
    (start : Q) (accept : Q → Bool) (step : Q → TapeSym α → Bool → Option (Q × PebbleMove))
    (hNoPeb : ∀ q a q', step q a false ≠ some (q', .leftPeb) ∧ step q a false ≠ some (q', .rightPeb))
    (hLeft : ∀ q b q', step q .leftEnd b ≠ some (q', .left) ∧ step q .leftEnd b ≠ some (q', .leftPeb))
    (hRight : ∀ q b q',
      step q .rightEnd b ≠ some (q', .right) ∧ step q .rightEnd b ≠ some (q', .rightPeb)) :
    Pebble2FA Q α where
  start := start
  accept := accept
  delta q a b q' d := decide (step q a b = some (q', d))
  validNoPeb q a q' := by simp [(hNoPeb q a q').1, (hNoPeb q a q').2]
  validLeft q b q' := by simp [(hLeft q b q').1, (hLeft q b q').2]
  validRight q b q' := by simp [(hRight q b q').1, (hRight q b q').2]

/-- `Pebble2FA.ofDet` is always deterministic. -/
theorem ofDet_isDet {Q α : Type} [DecidableEq Q]
    (start : Q) (accept : Q → Bool) (step : Q → TapeSym α → Bool → Option (Q × PebbleMove))
    (hNoPeb : ∀ q a q', step q a false ≠ some (q', .leftPeb) ∧ step q a false ≠ some (q', .rightPeb))
    (hLeft : ∀ q b q', step q .leftEnd b ≠ some (q', .left) ∧ step q .leftEnd b ≠ some (q', .leftPeb))
    (hRight : ∀ q b q',
      step q .rightEnd b ≠ some (q', .right) ∧ step q .rightEnd b ≠ some (q', .rightPeb)) :
    (ofDet start accept step hNoPeb hLeft hRight).IsDet := by
  intro q a b q₁ d₁ q₂ d₂ h1 h2
  simp only [ofDet, decide_eq_true_eq] at h1 h2
  rw [h1] at h2
  cases h2
  exact ⟨rfl, rfl⟩

/-- `Step` of `Pebble2FA.ofDet` reduces directly to `step` and `applyPebbleMove`. -/
theorem ofDet_step_iff {Q α : Type} [DecidableEq Q]
    (start : Q) (accept : Q → Bool) (step : Q → TapeSym α → Bool → Option (Q × PebbleMove))
    (hNoPeb : ∀ q a q', step q a false ≠ some (q', .leftPeb) ∧ step q a false ≠ some (q', .rightPeb))
    (hLeft : ∀ q b q', step q .leftEnd b ≠ some (q', .left) ∧ step q .leftEnd b ≠ some (q', .leftPeb))
    (hRight : ∀ q b q',
      step q .rightEnd b ≠ some (q', .right) ∧ step q .rightEnd b ≠ some (q', .rightPeb))
    (w : List α) (c₁ c₂ : Cfg Q (w.length + 2)) :
    (ofDet start accept step hNoPeb hLeft hRight).Step w c₁ c₂ ↔
      ∃ d, step c₁.1 (tapeSymAt w c₁.2.1) (decide (c₁.2.1 = c₁.2.2)) = some (c₂.1, d) ∧
        applyPebbleMove c₁.2.1 c₁.2.2 d = some c₂.2 := by
  simp [Step, ofDet]

/-- Single computable configuration step for a partial deterministic `pebble-2DFA`. -/
def detCfgStep {Q α : Type} (step : Q → TapeSym α → Bool → Option (Q × PebbleMove))
    (w : List α) (c : Cfg Q (w.length + 2)) : Option (Cfg Q (w.length + 2)) :=
  match step c.1 (tapeSymAt w c.2.1) (decide (c.2.1 = c.2.2)) with
  | none => none
  | some (q', d) => (applyPebbleMove c.2.1 c.2.2 d).map fun hp' => (q', hp')

/-- Executable bounded trace outcome (`accept` / `reject` / `timeout`) for a deterministic
`pebble-2DFA`, suitable for kernel-checked `decide` witnesses. -/
def detRunOutcome {Q α : Type} (accept : Q → Bool)
    (step : Q → TapeSym α → Bool → Option (Q × PebbleMove)) (w : List α) :
    ℕ → Cfg Q (w.length + 2) → Option Bool
  | 0, c => if accept c.1 then some true else none
  | fuel + 1, c =>
      if accept c.1 then some true
      else match detCfgStep step w c with
      | none => some false
      | some c' => detRunOutcome accept step w fuel c'

/-- In a deterministic `Pebble2FA`, if `c` reaches a halting configuration without visiting any
accepting state along the way, then no accepting state is reachable from `c`. -/
theorem not_accept_of_det_halt {Q α : Type} {M : Pebble2FA Q α} (hDet : M.IsDet)
    (w : List α) :
    ∀ {t : ℕ} {c hCfg : Cfg Q (w.length + 2)},
      M.ReachIn w t c hCfg →
      (∀ c', ¬ M.Step w hCfg c') →
      (∀ s ≤ t, ∀ mid, M.ReachIn w s c mid → M.accept mid.1 = false) →
      ∀ q h p, M.Reach w c (q, h, p) → M.accept q = false := by
  intro t c hCfg hR hHalt hNoAcc q h p hReach
  rw [reach_iff_exists_reachIn] at hReach
  obtain ⟨k, hk⟩ := hReach
  have hgen : ∀ (k : ℕ) (c cEnd : Cfg Q (w.length + 2)) (t : ℕ),
      M.ReachIn w k c cEnd → M.ReachIn w t c hCfg →
      (∀ s ≤ t, ∀ mid, M.ReachIn w s c mid → M.accept mid.1 = false) →
      M.accept cEnd.1 = false := by
    intro k' c' cEnd' t' hk'
    induction hk' generalizing t' with
    | zero c0 => intro _ hNo; exact hNo 0 (Nat.zero_le t') c0 (.zero c0)
    | step h1 h2 ih =>
        intro hR' hNo
        cases hR' with
        | zero _ => exact (hHalt _ h1).elim
        | step h1' h2' =>
            have heq := step_unique_of_isDet hDet h1 h1'
            subst heq
            exact ih _ h2' (fun s hs mid hmid => hNo (s + 1) (Nat.succ_le_succ hs) mid (.step h1' hmid))
  exact hgen k c (q, h, p) t hk hR hNoAcc

end Pebble2FA

/-! ## Section 4: Embedding `RS59FiniteAutomataCore.TwoWayDFA` into `Classical2FA` -/

/-- Partial deterministic transition table embedding a Rabin–Scott `TwoWayDFA Q α` into `Option Q`,
where `none` is a dedicated accepting sink entered upon exiting right off `⊣` in an accepting
state. -/
def rs59EmbedStep {Q α : Type} (M : TwoWayDFA Q α) :
    Option Q → TapeSym α → Option (Option Q × MoveDir)
  | none, _ => none
  | some q, s =>
      match M.step q s with
      | (q', .L) =>
          match s with
          | .leftEnd => none
          | _ => some (some q', .left)
      | (q', .R) =>
          match s with
          | .rightEnd => if M.accept q' then some (none, .stay) else none
          | _ => some (some q', .right)

/-- `rs59EmbedStep` never moves left off `.leftEnd`. -/
theorem rs59EmbedStep_validLeft {Q α : Type} (M : TwoWayDFA Q α) (q q' : Option Q) :
    rs59EmbedStep M q .leftEnd ≠ some (q', .left) := by
  cases q with
  | none => simp [rs59EmbedStep]
  | some q =>
      dsimp only [rs59EmbedStep]
      cases h : M.step q .leftEnd with
      | mk q₁ d => cases d <;> simp

/-- `rs59EmbedStep` never moves right off `.rightEnd`. -/
theorem rs59EmbedStep_validRight {Q α : Type} (M : TwoWayDFA Q α) (q q' : Option Q) :
    rs59EmbedStep M q .rightEnd ≠ some (q', .right) := by
  cases q with
  | none => simp [rs59EmbedStep]
  | some q =>
      dsimp only [rs59EmbedStep]
      cases h : M.step q .rightEnd with
      | mk q₁ d =>
          cases d
          · simp
          · dsimp only
            split_ifs <;> simp

/-- Deterministic `Classical2FA` on `Option Q` (`|Q| + 1` states) simulating an `RS59`
`TwoWayDFA Q α`. -/
def rs59ToClassical2FA {Q α : Type} [DecidableEq Q] (M : TwoWayDFA Q α) :
    Classical2FA (Option Q) α :=
  Classical2FA.ofDet (some M.start) Option.isNone (rs59EmbedStep M)
    (rs59EmbedStep_validLeft M) (rs59EmbedStep_validRight M)

/-- `rs59ToClassical2FA M` is deterministic. -/
theorem rs59ToClassical2FA_isDet {Q α : Type} [DecidableEq Q] (M : TwoWayDFA Q α) :
    (rs59ToClassical2FA M).IsDet :=
  Classical2FA.ofDet_isDet _ _ _ _ _

/-- Exact single-step correspondence between `TwoWayDFA.stepTape` on `fullTape w` and
`rs59ToClassical2FA M`. -/
theorem rs59ToClassical2FA_step_of_stepTape {Q α : Type} [DecidableEq Q]
    (M : TwoWayDFA Q α) (w : List α) (q : Q) (i : Fin (w.length + 2)) :
    (∀ q' pos' (hlt : pos' < w.length + 2),
      M.stepTape (TwoWayDFA.fullTape w) q i.val = .running q' pos' →
        (rs59ToClassical2FA M).Step w (some q, i) (some q', ⟨pos', hlt⟩)) ∧
    (∀ qf, M.stepTape (TwoWayDFA.fullTape w) q i.val = .exitRight qf →
      M.accept qf = true →
        (rs59ToClassical2FA M).Step w (some q, i) (none, i)) ∧
    (∀ qf, M.stepTape (TwoWayDFA.fullTape w) q i.val = .exitLeft qf →
      ∀ c', ¬ (rs59ToClassical2FA M).Step w (some q, i) c') ∧
    (∀ qf, M.stepTape (TwoWayDFA.fullTape w) q i.val = .exitRight qf →
      M.accept qf = false →
        ∀ c', ¬ (rs59ToClassical2FA M).Step w (some q, i) c') := by
  have hlen : (TwoWayDFA.fullTape w).length = w.length + 2 := TwoWayDFA.fullTape_length w
  have hi : i.val < (TwoWayDFA.fullTape w).length := by omega
  have hsym : (TwoWayDFA.fullTape w)[i.val]'hi = tapeSymAt w i := (tapeSymAt_eq_fullTape w i).symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q' pos' hlt hst
    unfold TwoWayDFA.stepTape at hst
    simp only [hi, ↓reduceDIte, hsym] at hst
    rw [rs59ToClassical2FA, Classical2FA.ofDet_step_iff]
    cases hm : M.step q (tapeSymAt w i) with
    | mk q₁ d =>
        rw [hm] at hst
        cases d with
        | L =>
            dsimp only at hst
            by_cases hz : i.val = 0
            · simp only [hz, ↓reduceIte] at hst; cases hst
            · simp only [hz, ↓reduceIte, TapeOutcome.running.injEq] at hst
              rcases hst with ⟨rfl, rfl⟩
              have hneL : tapeSymAt w i ≠ .leftEnd :=
                fun h => hz ((tapeSymAt_eq_leftEnd_iff w i).mp h)
              refine ⟨.left, ?_, by simp [applyMove, hz]⟩
              dsimp only [rs59EmbedStep]
              rw [hm]
              cases hs : tapeSymAt w i with
              | leftEnd => exact (hneL hs).elim
              | sym a => rfl
              | rightEnd => rfl
        | R =>
            dsimp only at hst
            by_cases hr : i.val + 1 = (TwoWayDFA.fullTape w).length
            · simp only [hr, ↓reduceIte] at hst; cases hst
            · simp only [hr, ↓reduceIte, TapeOutcome.running.injEq] at hst
              rcases hst with ⟨rfl, rfl⟩
              have hneR : tapeSymAt w i ≠ .rightEnd :=
                fun h => hr (by have := (tapeSymAt_eq_rightEnd_iff w i).mp h; omega)
              refine ⟨.right, ?_, by simp [applyMove, hlt]⟩
              dsimp only [rs59EmbedStep]
              rw [hm]
              cases hs : tapeSymAt w i with
              | leftEnd => rfl
              | sym a => rfl
              | rightEnd => exact (hneR hs).elim
  · intro qf hst hacc
    unfold TwoWayDFA.stepTape at hst
    simp only [hi, ↓reduceDIte, hsym] at hst
    rw [rs59ToClassical2FA, Classical2FA.ofDet_step_iff]
    cases hm : M.step q (tapeSymAt w i) with
    | mk q₁ d =>
        rw [hm] at hst
        cases d with
        | L => dsimp only at hst; by_cases hz : i.val = 0 <;> (simp only [hz, ↓reduceIte] at hst; cases hst)
        | R =>
            dsimp only at hst
            by_cases hr : i.val + 1 = (TwoWayDFA.fullTape w).length
            · simp only [hr, ↓reduceIte, TapeOutcome.exitRight.injEq] at hst
              subst hst
              have hR : tapeSymAt w i = .rightEnd := (tapeSymAt_eq_rightEnd_iff w i).mpr (by omega)
              refine ⟨.stay, ?_, rfl⟩
              dsimp only [rs59EmbedStep]
              rw [hm, hR]; simp [hacc]
            · simp only [hr, ↓reduceIte] at hst; cases hst
  · intro qf hst c' hc'
    unfold TwoWayDFA.stepTape at hst
    simp only [hi, ↓reduceDIte, hsym] at hst
    rw [rs59ToClassical2FA, Classical2FA.ofDet_step_iff] at hc'
    rcases hc' with ⟨d, hd, _⟩
    dsimp only [rs59EmbedStep] at hd
    cases hm : M.step q (tapeSymAt w i) with
    | mk q₁ d₁ =>
        rw [hm] at hst
        cases d₁ with
        | L =>
            dsimp only at hst
            by_cases hz : i.val = 0
            · have hL : tapeSymAt w i = .leftEnd := (tapeSymAt_eq_leftEnd_iff w i).mpr hz
              rw [hm, hL] at hd; simp at hd
            · simp only [hz, ↓reduceIte] at hst; cases hst
        | R =>
            dsimp only at hst
            by_cases hr : i.val + 1 = (TwoWayDFA.fullTape w).length <;>
              (simp only [hr, ↓reduceIte] at hst; cases hst)
  · intro qf hst hacc c' hc'
    unfold TwoWayDFA.stepTape at hst
    simp only [hi, ↓reduceDIte, hsym] at hst
    rw [rs59ToClassical2FA, Classical2FA.ofDet_step_iff] at hc'
    rcases hc' with ⟨d, hd, _⟩
    dsimp only [rs59EmbedStep] at hd
    cases hm : M.step q (tapeSymAt w i) with
    | mk q₁ d₁ =>
        rw [hm] at hst
        cases d₁ with
        | L => dsimp only at hst; by_cases hz : i.val = 0 <;> (simp only [hz, ↓reduceIte] at hst; cases hst)
        | R =>
            dsimp only at hst
            by_cases hr : i.val + 1 = (TwoWayDFA.fullTape w).length
            · simp only [hr, ↓reduceIte, TapeOutcome.exitRight.injEq] at hst
              subst hst
              have hR : tapeSymAt w i = .rightEnd := (tapeSymAt_eq_rightEnd_iff w i).mpr (by omega)
              rw [hm, hR] at hd; simp [hacc] at hd
            · simp only [hr, ↓reduceIte] at hst; cases hst

/-- Exact language equivalence: `(rs59ToClassical2FA M).Accepts w ↔ M.accepts w`. -/
theorem rs59ToClassical2FA_accepts {Q α : Type} [DecidableEq Q]
    (M : TwoWayDFA Q α) (w : List α) :
    (rs59ToClassical2FA M).Accepts w ↔ M.accepts w := by
  have hlen : (TwoWayDFA.fullTape w).length = w.length + 2 := TwoWayDFA.fullTape_length w
  constructor
  · rintro ⟨qEnd, hEnd, hReach, hAcc⟩
    have hNone : qEnd = none := by
      cases qEnd with
      | none => rfl
      | some _ => simp [rs59ToClassical2FA, Classical2FA.ofDet] at hAcc
    subst hNone
    rw [Classical2FA.reach_iff_exists_reachIn] at hReach
    obtain ⟨t, ht⟩ := hReach
    have haux : ∀ k (q : Q) (i : Fin (w.length + 2)),
        (rs59ToClassical2FA M).ReachIn w k (some q, i) (none, hEnd) →
        ∃ t' qf, M.runTape (TwoWayDFA.fullTape w) t' q i.val = .exitRight qf ∧ M.accept qf = true := by
      intro k
      induction k with
      | zero => intro q i hr; cases hr
      | succ k ih =>
          intro q i hr
          cases hr with
          | step hst hrest =>
              have hcorr := rs59ToClassical2FA_step_of_stepTape M w q i
              cases htp : M.stepTape (TwoWayDFA.fullTape w) q i.val with
              | exitLeft qf => exact (hcorr.2.2.1 qf htp _ hst).elim
              | exitRight qf =>
                  cases hfa : M.accept qf with
                  | false => exact (hcorr.2.2.2 qf htp hfa _ hst).elim
                  | true =>
                      exact ⟨1, qf, by simp [TwoWayDFA.runTape, htp], hfa⟩
              | running q₁ pos₁ =>
                  have hlt : pos₁ < w.length + 2 := by
                    have := M.stepTape_running_lt (TwoWayDFA.fullTape w) htp
                    omega
                  have hst' := hcorr.1 q₁ pos₁ hlt htp
                  have heq := Classical2FA.step_unique_of_isDet (rs59ToClassical2FA_isDet M) hst hst'
                  subst heq
                  obtain ⟨t', qf, hrun, hfa⟩ := ih q₁ ⟨pos₁, hlt⟩ hrest
                  exact ⟨t' + 1, qf, by simp [TwoWayDFA.runTape, htp, hrun], hfa⟩
    exact haux t M.start ⟨0, by omega⟩ ht
  · rintro ⟨t, qf, hrun, hacc⟩
    have haux : ∀ k (q : Q) (i : Fin (w.length + 2)),
        M.runTape (TwoWayDFA.fullTape w) k q i.val = .exitRight qf →
        ∃ hEnd, (rs59ToClassical2FA M).Reach w (some q, i) (none, hEnd) := by
      intro k
      induction k with
      | zero => intro q i hr; simp [TwoWayDFA.runTape] at hr
      | succ k ih =>
          intro q i hr
          simp only [TwoWayDFA.runTape] at hr
          have hcorr := rs59ToClassical2FA_step_of_stepTape M w q i
          cases htp : M.stepTape (TwoWayDFA.fullTape w) q i.val with
          | exitLeft ql => rw [htp] at hr; cases hr
          | exitRight qr =>
              rw [htp] at hr; cases hr
              exact ⟨i, .single (hcorr.2.1 qf htp hacc)⟩
          | running q₁ pos₁ =>
              rw [htp] at hr
              have hlt : pos₁ < w.length + 2 := by
                have := M.stepTape_running_lt (TwoWayDFA.fullTape w) htp
                omega
              obtain ⟨hEnd, hR⟩ := ih q₁ ⟨pos₁, hlt⟩ hr
              exact ⟨hEnd, .head (hcorr.1 q₁ pos₁ hlt htp) hR⟩
    obtain ⟨hEnd, hR⟩ := haux t M.start ⟨0, by omega⟩ hrun
    exact ⟨none, hEnd, hR, rfl⟩

/-- Every language recognized by an `RS59` one-way DFA, NFA, or `TwoWayDFA` is recognized by a
deterministic `Classical2FA`. -/
theorem recognizedBy1DFA_to_classical2FA {α : Type} {L : List α → Prop}
    (hL : RecognizedBy1DFA L) :
    ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (A : Classical2FA Q α),
      A.IsDet ∧ ∀ w, A.Accepts w ↔ L w := by
  have h2 : RecognizedBy2DFA L := (rs59_two_way_eq_one_way L).1.mpr hL
  rcases h2 with ⟨Q, hF, hD, M, hM⟩
  exact ⟨Option Q, inferInstance, inferInstance, rs59ToClassical2FA M,
    rs59ToClassical2FA_isDet M, fun w => (rs59ToClassical2FA_accepts M w).trans (hM w)⟩

/-! ## Section 5: Segment Alphabet `SegSym`, Encoding `segEncodeP` (`P(w)`), and Flat Indexing -/

/-- Extended alphabet `Σ' = Σ ∪ Σ^□ ∪ {stopL, stopR}` for the Geffert–Ištoňová segment encoding
`P` (Eq. (1)). Semantic names `stopL` / `stopR` avoid glyph inversion between left and right
stoppers: `stopL` imitates `⊢` at the left edge of segments `p = 1 .. |w| + 1`, and `stopR`
imitates `⊣` at the right edge of segments `p = 0 .. |w|`. -/
inductive SegSym (α : Type) where
  -- Unmarked input letter `a ∈ Σ`.
  | plain (a : α)
  -- Boxed pseudo-pebble letter `a^□ ∈ Σ^□`.
  | boxed (a : α)
  -- Left stopper imitating `⊢` at position `0` of segments `p ≥ 1`.
  | stopL
  -- Right stopper imitating `⊣` at position `|w| + 1` of segments `p ≤ |w|`.
  | stopR
  deriving DecidableEq, Repr

/-- `Fintype` instance for `SegSym α` of cardinality `2 * |α| + 2`. -/
instance instFintypeSegSym {α : Type} [Fintype α] : Fintype (SegSym α) :=
  Fintype.ofEquiv ((α ⊕ α) ⊕ Bool)
    ⟨fun x => match x with
      | .inl (.inl a) => .plain a
      | .inl (.inr a) => .boxed a
      | .inr false => .stopL
      | .inr true => .stopR,
     fun s => match s with
      | .plain a => .inl (.inl a)
      | .boxed a => .inl (.inr a)
      | .stopL => .inr false
      | .stopR => .inr true,
     fun x => by rcases x with (a | a) | (_ | _) <;> rfl,
     fun s => by cases s <;> rfl⟩

/-- `Fintype.card (SegSym α) = 2 * Fintype.card α + 2`. -/
theorem card_segSym {α : Type} [Fintype α] :
    Fintype.card (SegSym α) = 2 * Fintype.card α + 2 := by
  let e : SegSym α ≃ (α ⊕ α) ⊕ Bool :=
    ⟨fun s => match s with
      | .plain a => .inl (.inl a) | .boxed a => .inl (.inr a)
      | .stopL => .inr false | .stopR => .inr true,
     fun x => match x with
      | .inl (.inl a) => .plain a | .inl (.inr a) => .boxed a
      | .inr false => .stopL | .inr true => .stopR,
     fun s => by cases s <;> rfl,
     fun x => by rcases x with (a | a) | (_ | _) <;> rfl⟩
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_sum, Fintype.card_bool]
  omega

/-- Bijection mapping `(tapeSym, hasPeb)` of a pebble automaton cell to the corresponding tape
symbol on `⊢ P(w) ⊣`. -/
def encodeCell {α : Type} : TapeSym α → Bool → TapeSym (SegSym α)
  | .leftEnd, true => .leftEnd
  | .leftEnd, false => .sym .stopL
  | .rightEnd, true => .rightEnd
  | .rightEnd, false => .sym .stopR
  | .sym a, true => .sym (.boxed a)
  | .sym a, false => .sym (.plain a)

/-- Inverse of `encodeCell`, recovering `(tapeSym, hasPeb)` from a symbol of `⊢ P(w) ⊣`. -/
def decodeCell {α : Type} : TapeSym (SegSym α) → TapeSym α × Bool
  | .leftEnd => (.leftEnd, true)
  | .rightEnd => (.rightEnd, true)
  | .sym .stopL => (.leftEnd, false)
  | .sym .stopR => (.rightEnd, false)
  | .sym (.boxed a) => (.sym a, true)
  | .sym (.plain a) => (.sym a, false)

/-- `decodeCell (encodeCell s b) = (s, b)`. -/
@[simp] theorem decodeCell_encodeCell {α : Type} (s : TapeSym α) (b : Bool) :
    decodeCell (encodeCell s b) = (s, b) := by
  cases s <;> cases b <;> rfl

/-- `encodeCell (decodeCell s).1 (decodeCell s).2 = s`. -/
@[simp] theorem encodeCell_decodeCell {α : Type} (s : TapeSym (SegSym α)) :
    encodeCell (decodeCell s).1 (decodeCell s).2 = s := by
  cases s with
  | leftEnd => rfl
  | rightEnd => rfl
  | sym x => cases x <;> rfl

/-- `encodeCell` is injective as a function of `(s, b)`. -/
theorem encodeCell_injective {α : Type} {s₁ s₂ : TapeSym α} {b₁ b₂ : Bool}
    (h : encodeCell s₁ b₁ = encodeCell s₂ b₂) : s₁ = s₂ ∧ b₁ = b₂ := by
  have hd := congrArg decodeCell h
  simp only [decodeCell_encodeCell, Prod.mk.injEq] at hd
  exact hd

/-- Copy of `w` in segment `p`, marking position `p` (`1 ≤ p ≤ |w|`) with `SegSym.boxed` and all
other letters with `SegSym.plain`. -/
def segMark {α : Type} (w : List α) (p : ℕ) : List (SegSym α) :=
  w.mapIdx fun j a => if j + 1 = p then .boxed a else .plain a

/-- Length of `segMark w p` equals `w.length`. -/
@[simp] theorem segMark_length {α : Type} (w : List α) (p : ℕ) :
    (segMark w p).length = w.length := by
  simp [segMark]

/-- Element `j` of `segMark w p`. -/
theorem segMark_getElem {α : Type} (w : List α) (p j : ℕ) (hj : j < w.length) :
    (segMark w p)[j]'(by simp [hj]) = if j + 1 = p then .boxed (w[j]'hj) else .plain (w[j]'hj) := by
  simp [segMark]

/-- The Geffert–Ištoňová segment encoding `P(w)` (Eq. (1)):
`w stopR stopL w[1^□] stopR ... stopL w[k^□] stopR stopL w`, with `P(ε) = [stopR, stopL]`. -/
def segEncodeP {α : Type} (w : List α) : List (SegSym α) :=
  segMark w 0 ++ [.stopR] ++
    ((List.range w.length).flatMap fun i => .stopL :: segMark w (i + 1) ++ [.stopR]) ++
    (.stopL :: segMark w (w.length + 1))

/-- On the empty word `ε`, `P(ε) = [stopR, stopL]`. -/
@[simp] theorem segEncodeP_nil {α : Type} :
    segEncodeP ([] : List α) = [.stopR, .stopL] := by
  rfl

/-- Length of a single `p`-th segment body in `fullTape (segEncodeP w)`. -/
def segTapeChunk {α : Type} (w : List α) (p : ℕ) : List (TapeSym (SegSym α)) :=
  (List.range (w.length + 2)).map fun h =>
    if hlt : h < w.length + 2 then encodeCell (tapeSymAt w ⟨h, hlt⟩) (decide (h = p))
    else .rightEnd

/-- Each `segTapeChunk w p` has length `w.length + 2`. -/
@[simp] theorem segTapeChunk_length {α : Type} (w : List α) (p : ℕ) :
    (segTapeChunk w p).length = w.length + 2 := by
  simp [segTapeChunk]

/-- Exact formula for `segTapeChunk w p` in terms of `segMark w p` and endpoints. -/
theorem segTapeChunk_eq {α : Type} (w : List α) (p : ℕ) :
    segTapeChunk w p =
      (if p = 0 then .leftEnd else .sym .stopL) ::
        (segMark w p).map TapeSym.sym ++
        [if p = w.length + 1 then .rightEnd else .sym .stopR] := by
  apply List.ext_getElem
  · simp [segTapeChunk]
  · intro h h1 h2
    simp only [segTapeChunk_length] at h1
    simp only [segTapeChunk, List.getElem_map, List.getElem_range, h1, ↓reduceDIte]
    cases h with
    | zero =>
        simp only [tapeSymAt_zero, List.cons_append, List.getElem_cons_zero]
        by_cases hp : p = 0
        · subst hp; rfl
        · have hne : (0 : ℕ) ≠ p := Ne.symm hp
          simp [hp, hne, encodeCell]
    | succ j =>
        simp only [List.cons_append, List.getElem_cons_succ]
        by_cases hj : j < w.length
        · rw [List.getElem_append_left (by simp [hj])]
          have hne0 : (⟨j + 1, h1⟩ : Fin (w.length + 2)).val ≠ 0 := by simp
          have hle : (⟨j + 1, h1⟩ : Fin (w.length + 2)).val ≤ w.length := by dsimp; omega
          rw [tapeSymAt_interior w ⟨j + 1, h1⟩ hne0 hle]
          simp only [List.getElem_map, segMark_getElem w p j hj]
          by_cases hjp : j + 1 = p
          · subst hjp
            simp [encodeCell]
          · simp [hjp, encodeCell]
        · have heq : j = w.length := by omega
          subst heq
          rw [List.getElem_append_right (by simp)]
          simp only [List.length_map, segMark_length, Nat.sub_self, List.getElem_cons_zero,
            tapeSymAt_last]
          by_cases hp : p = w.length + 1
          · subst hp; simp [encodeCell]
          · have hne : w.length + 1 ≠ p := Ne.symm hp
            simp [hp, hne, encodeCell]

/-- `TwoWayDFA.fullTape (segEncodeP w)` decomposes into the `w.length + 2` uniform chunks
`segTapeChunk w p` for `p = 0, ..., w.length + 1`. -/
theorem fullTape_segEncodeP_eq_flatMap {α : Type} (w : List α) :
    TwoWayDFA.fullTape (segEncodeP w) =
      (List.range (w.length + 2)).flatMap (segTapeChunk w) := by
  have hrange : List.range (w.length + 2) =
      0 :: ((List.range w.length).map (· + 1) ++ [w.length + 1]) := by
    rw [List.range_succ, ← List.cons_append]
    congr 1
    rw [List.range_succ_eq_map]
  rw [hrange, List.flatMap_cons, List.flatMap_append, List.flatMap_singleton, List.flatMap_map]
  have h0 : segTapeChunk w 0 = .leftEnd :: (segMark w 0).map TapeSym.sym ++ [.sym .stopR] := by
    rw [segTapeChunk_eq]; simp
  have hlast : segTapeChunk w (w.length + 1) =
      .sym .stopL :: (segMark w (w.length + 1)).map TapeSym.sym ++ [.rightEnd] := by
    rw [segTapeChunk_eq]; simp
  have hmid : ∀ i ∈ List.range w.length,
      segTapeChunk w (i + 1) =
        .sym .stopL :: (segMark w (i + 1)).map TapeSym.sym ++ [.sym .stopR] := by
    intro i hi
    rw [List.mem_range] at hi
    rw [segTapeChunk_eq]
    have hne : i ≠ w.length := by omega
    simp [hne]
  rw [h0, hlast, List.flatMap_congr hmid]
  unfold TwoWayDFA.fullTape TwoWayDFA.prefixTape segEncodeP
  simp only [List.map_append, List.map_cons, List.map_nil, List.map_flatMap,
    List.cons_append, List.append_assoc]

/-- Helper: length of a `flatMap` of uniform-length `c` lists. -/
theorem length_flatMap_const {α β : Type} (l : List α) (f : α → List β) (c : ℕ)
    (hc : ∀ x ∈ l, (f x).length = c) :
    (l.flatMap f).length = l.length * c := by
  induction l with
  | nil => simp
  | cons a t ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      rw [hc a (by simp), ih (fun x hx => hc x (by simp [hx])), Nat.add_mul, Nat.one_mul,
        Nat.add_comm]

/-- Helper: `p * c + h < m * c` whenever `p < m` and `h < c`. -/
theorem mul_add_lt_mul {p m c h : ℕ} (hp : p < m) (hh : h < c) : p * c + h < m * c := by
  have hle : (p + 1) * c ≤ m * c := Nat.mul_le_mul_right c hp
  rw [Nat.add_mul, Nat.one_mul] at hle
  omega

/-- Helper: element `p * c + h` of `(List.range m).flatMap f` when each `f i` has length `c`. -/
theorem getElem_flatMap_range_const {β : Type} (m c : ℕ) (f : ℕ → List β)
    (hc : ∀ i < m, (f i).length = c) (p h : ℕ) (hp : p < m) (hh : h < c) :
    ((List.range m).flatMap f)[p * c + h]'(by
      rw [length_flatMap_const _ _ c (fun x hx => hc x (List.mem_range.mp hx)), List.length_range]
      exact mul_add_lt_mul hp hh) = (f p)[h]'(by rw [hc p hp]; exact hh) := by
  induction m generalizing p with
  | zero => omega
  | succ m ih =>
      have heq_list : (List.range (m + 1)).flatMap f = (List.range m).flatMap f ++ f m := by
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hlen : ((List.range m).flatMap f).length = m * c := by
        rw [length_flatMap_const _ _ c (fun x hx => hc x (by have := List.mem_range.mp hx; omega)),
          List.length_range]
      have hget : ((List.range (m + 1)).flatMap f)[p * c + h]'(by
          rw [length_flatMap_const _ _ c (fun x hx => hc x (List.mem_range.mp hx)), List.length_range]
          exact mul_add_lt_mul hp hh) =
          ((List.range m).flatMap f ++ f m)[p * c + h]'(by
            rw [← heq_list, length_flatMap_const _ _ c (fun x hx => hc x (List.mem_range.mp hx)),
              List.length_range]
            exact mul_add_lt_mul hp hh) := by
        congr 1
      rw [hget]
      by_cases hpm : p < m
      · have hlt : p * c + h < ((List.range m).flatMap f).length := by
          rw [hlen]; exact mul_add_lt_mul hpm hh
        rw [List.getElem_append_left hlt]
        exact ih (fun i hi => hc i (by omega)) p hpm
      · have hpeq : p = m := by omega
        subst hpeq
        have hge : ((List.range p).flatMap f).length ≤ p * c + h := by omega
        rw [List.getElem_append_right hge]
        simp only [hlen, Nat.add_sub_cancel_left]

/-- Exact tape length of `⊢ P(w) ⊣`: `(segEncodeP w).length + 2 = (w.length + 2) * (w.length + 2)`. -/
theorem segEncodeP_tape_length {α : Type} (w : List α) :
    (segEncodeP w).length + 2 = (w.length + 2) * (w.length + 2) := by
  have h1 := congrArg List.length (fullTape_segEncodeP_eq_flatMap w)
  rw [TwoWayDFA.fullTape_length,
    length_flatMap_const _ _ (w.length + 2) (fun x _ => segTapeChunk_length w x),
    List.length_range] at h1
  exact h1

/-- Flat tape index `p * (|w| + 2) + h` corresponding to pebble position `p` and head position `h`
inside `⊢ P(w) ⊣`. -/
def flatIdx {α : Type} (w : List α) (p h : Fin (w.length + 2)) :
    Fin ((segEncodeP w).length + 2) :=
  ⟨p.val * (w.length + 2) + h.val, by
    rw [segEncodeP_tape_length w]
    exact mul_add_lt_mul p.isLt h.isLt⟩

/-- Value of `flatIdx w p h`. -/
@[simp] theorem flatIdx_val {α : Type} (w : List α) (p h : Fin (w.length + 2)) :
    (flatIdx w p h).val = p.val * (w.length + 2) + h.val := rfl

/-- Segment coordinate `p = idx / (|w| + 2)` recovered from a flat index on `⊢ P(w) ⊣`. -/
def unflatP {α : Type} (w : List α) (idx : Fin ((segEncodeP w).length + 2)) :
    Fin (w.length + 2) :=
  ⟨idx.val / (w.length + 2), by
    have hlt : idx.val < (w.length + 2) * (w.length + 2) :=
      lt_of_lt_of_eq idx.isLt (segEncodeP_tape_length w)
    exact Nat.div_lt_of_lt_mul hlt⟩

/-- Head coordinate `h = idx % (|w| + 2)` recovered from a flat index on `⊢ P(w) ⊣`. -/
def unflatH {α : Type} (w : List α) (idx : Fin ((segEncodeP w).length + 2)) :
    Fin (w.length + 2) :=
  ⟨idx.val % (w.length + 2), Nat.mod_lt _ (by omega)⟩

/-- `flatIdx` and `(unflatP, unflatH)` are mutual inverses. -/
theorem flatIdx_unflat {α : Type} (w : List α) (idx : Fin ((segEncodeP w).length + 2)) :
    flatIdx w (unflatP w idx) (unflatH w idx) = idx := by
  apply Fin.ext
  simp only [flatIdx_val, unflatP, unflatH]
  rw [Nat.mul_comm]
  exact Nat.div_add_mod idx.val (w.length + 2)

/-- `unflatP w (flatIdx w p h) = p`. -/
@[simp] theorem unflatP_flatIdx {α : Type} (w : List α) (p h : Fin (w.length + 2)) :
    unflatP w (flatIdx w p h) = p := by
  apply Fin.ext
  simp only [unflatP, flatIdx_val]
  rw [Nat.mul_comm p.val (w.length + 2), Nat.mul_add_div (by omega),
    Nat.div_eq_of_lt h.isLt, Nat.add_zero]

/-- `unflatH w (flatIdx w p h) = h`. -/
@[simp] theorem unflatH_flatIdx {α : Type} (w : List α) (p h : Fin (w.length + 2)) :
    unflatH w (flatIdx w p h) = h := by
  apply Fin.ext
  simp only [unflatH, flatIdx_val]
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h.isLt]

/-- `flatIdx w` is injective in `(p, h)`. -/
theorem flatIdx_injective {α : Type} (w : List α) {p₁ h₁ p₂ h₂ : Fin (w.length + 2)}
    (heq : flatIdx w p₁ h₁ = flatIdx w p₂ h₂) : p₁ = p₂ ∧ h₁ = h₂ := by
  constructor
  · have := congrArg (unflatP w) heq; simpa using this
  · have := congrArg (unflatH w) heq; simpa using this

/-- **Master Lockstep Symbol Characterization (`tapeSymAt_segEncodeP`):**
At flat index `(p, h)` on `⊢ P(w) ⊣`, the scanned symbol is identically
`encodeCell (tapeSymAt w h) (decide (h = p))`. -/
theorem tapeSymAt_segEncodeP {α : Type} (w : List α) (p h : Fin (w.length + 2)) :
    tapeSymAt (segEncodeP w) (flatIdx w p h) = encodeCell (tapeSymAt w h) (decide (h = p)) := by
  rw [tapeSymAt_eq_fullTape]
  have heq := fullTape_segEncodeP_eq_flatMap w
  have hlt : p.val * (w.length + 2) + h.val < (TwoWayDFA.fullTape (segEncodeP w)).length := by
    rw [TwoWayDFA.fullTape_length]; exact (flatIdx w p h).isLt
  have hget : (TwoWayDFA.fullTape (segEncodeP w))[(flatIdx w p h).val]'(by
      rw [TwoWayDFA.fullTape_length]; exact (flatIdx w p h).isLt) =
      ((List.range (w.length + 2)).flatMap (segTapeChunk w))[p.val * (w.length + 2) + h.val]'(by
        rw [← heq]; exact hlt) := by
    simp only [flatIdx_val]
    congr 1
  rw [hget, getElem_flatMap_range_const (w.length + 2) (w.length + 2) (segTapeChunk w)
    (fun i _ => segTapeChunk_length w i) p.val h.val p.isLt h.isLt]
  simp only [segTapeChunk, List.getElem_map, List.getElem_range, h.isLt, ↓reduceDIte]
  have hdec : decide (h.val = p.val) = decide (h = p) := by
    by_cases hhp : h = p
    · subst hhp; simp
    · have hne : h.val ≠ p.val := fun hv => hhp (Fin.ext hv)
      simp [hhp, hne]
  rw [hdec]

/-- `flatIdx w 0 0 = 0`. -/
@[simp] theorem flatIdx_zero_zero {α : Type} (w : List α) :
    flatIdx w ⟨0, by omega⟩ ⟨0, by omega⟩ = ⟨0, by omega⟩ := by
  apply Fin.ext; simp

/-- Every strictly intermediate flat index between `(p, p)` and `(p + 1, p + 1)` has
`(decodeCell (tapeSymAt (segEncodeP w) idx)).2 = false` (no pseudo-pebble mark). -/
theorem no_peb_between_right {α : Type} (w : List α) (p : Fin (w.length + 2))
    (hp : p.val + 1 < w.length + 2) (idx : Fin ((segEncodeP w).length + 2))
    (hlo : (flatIdx w p p).val < idx.val)
    (hhi : idx.val < (flatIdx w ⟨p.val + 1, hp⟩ ⟨p.val + 1, hp⟩).val) :
    (decodeCell (tapeSymAt (segEncodeP w) idx)).2 = false := by
  rw [← flatIdx_unflat w idx, tapeSymAt_segEncodeP, decodeCell_encodeCell]
  simp only [decide_eq_false_iff_not]
  intro heq
  have hval : idx.val = (unflatP w idx).val * (w.length + 2) + (unflatH w idx).val := by
    have := congrArg Fin.val (flatIdx_unflat w idx)
    simpa [flatIdx_val] using this.symm
  rw [heq] at hval
  simp only [flatIdx_val] at hlo hhi
  set q := (unflatP w idx).val
  have hq1 : p.val < q ∨ q = p.val ∨ q < p.val := by omega
  rcases hq1 with hgt | heqp | hlt
  · have hge : (p.val + 1) * (w.length + 2) ≤ q * (w.length + 2) :=
      Nat.mul_le_mul_right (w.length + 2) hgt
    omega
  · rw [heqp] at hval; omega
  · have hle : q * (w.length + 2) ≤ p.val * (w.length + 2) :=
      Nat.mul_le_mul_right (w.length + 2) (Nat.le_of_lt hlt)
    omega

/-- Symmetric version: every strictly intermediate flat index between `(p - 1, p - 1)` and `(p, p)`
has no pseudo-pebble mark. -/
theorem no_peb_between_left {α : Type} (w : List α) (p : Fin (w.length + 2))
    (hp : 0 < p.val) (idx : Fin ((segEncodeP w).length + 2))
    (hlo : (flatIdx w ⟨p.val - 1, by omega⟩ ⟨p.val - 1, by omega⟩).val < idx.val)
    (hhi : idx.val < (flatIdx w p p).val) :
    (decodeCell (tapeSymAt (segEncodeP w) idx)).2 = false := by
  have hp' : (p.val - 1) + 1 < w.length + 2 := by have := p.isLt; omega
  have hhi' : idx.val < (flatIdx w ⟨(p.val - 1) + 1, hp'⟩ ⟨(p.val - 1) + 1, hp'⟩).val := by
    simpa [Nat.sub_add_cancel hp] using hhi
  exact no_peb_between_right w ⟨p.val - 1, by omega⟩ hp' idx hlo hhi'

/-- Crossing right off `stopR` at `(p, |w| + 1)` (`p < |w| + 1`) lands at `(p + 1, 0)`. -/
theorem applyMove_flatIdx_crossRight {α : Type} (w : List α) (p : Fin (w.length + 2))
    (hp : p.val + 1 < w.length + 2) :
    applyMove (flatIdx w p ⟨w.length + 1, by omega⟩) .right =
      some (flatIdx w ⟨p.val + 1, hp⟩ ⟨0, by omega⟩) := by
  have hlt : (flatIdx w p ⟨w.length + 1, by omega⟩).val + 1 < (segEncodeP w).length + 2 := by
    simp only [flatIdx_val]
    rw [segEncodeP_tape_length w]
    have hmul : (p.val + 1) * (w.length + 2) < (w.length + 2) * (w.length + 2) :=
      Nat.mul_lt_mul_of_pos_right hp (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    omega
  simp only [applyMove, hlt, ↓reduceDIte, Option.some.injEq]
  apply Fin.ext
  simp only [flatIdx_val, Nat.add_mul, Nat.one_mul]
  omega

/-- Crossing left off `stopL` at `(p, 0)` (`p > 0`) lands at `(p - 1, |w| + 1)`. -/
theorem applyMove_flatIdx_crossLeft {α : Type} (w : List α) (p : Fin (w.length + 2))
    (hp : 0 < p.val) :
    applyMove (flatIdx w p ⟨0, by omega⟩) .left =
      some (flatIdx w ⟨p.val - 1, by omega⟩ ⟨w.length + 1, by omega⟩) := by
  have hne : (flatIdx w p ⟨0, by omega⟩).val ≠ 0 := by
    simp only [flatIdx_val, Nat.add_zero]
    exact Nat.ne_of_gt (Nat.mul_pos hp (by omega))
  simp only [applyMove, hne, ↓reduceDIte, Option.some.injEq]
  apply Fin.ext
  simp only [flatIdx_val]
  have hsub : p.val = (p.val - 1) + 1 := by omega
  conv_lhs => rw [hsub, Nat.add_mul, Nat.one_mul]
  omega

/-- Within-segment movement `applyMove h d = some h'` commutes with `flatIdx w p`. -/
theorem applyMove_flatIdx_within {α : Type} (w : List α) (p h h' : Fin (w.length + 2))
    (d : MoveDir) (hm : applyMove h d = some h') :
    applyMove (flatIdx w p h) d = some (flatIdx w p h') := by
  cases d with
  | left =>
      simp only [applyMove] at hm ⊢
      by_cases hz : h.val = 0
      · simp [hz] at hm
      · simp only [hz, ↓reduceDIte, Option.some.injEq] at hm
        subst hm
        have hne : (flatIdx w p h).val ≠ 0 := by simp only [flatIdx_val]; omega
        simp only [hne, ↓reduceDIte, Option.some.injEq]
        apply Fin.ext; simp only [flatIdx_val]; omega
  | stay =>
      simp only [applyMove, Option.some.injEq] at hm ⊢
      subst hm; rfl
  | right =>
      simp only [applyMove] at hm ⊢
      by_cases hr : h.val + 1 < w.length + 2
      · simp only [hr, ↓reduceDIte, Option.some.injEq] at hm
        subst hm
        have hlt : (flatIdx w p h).val + 1 < (segEncodeP w).length + 2 := by
          simp only [flatIdx_val]
          rw [segEncodeP_tape_length w]
          have := mul_add_lt_mul p.isLt hr
          omega
        simp only [hlt, ↓reduceDIte, Option.some.injEq]
        apply Fin.ext; simp only [flatIdx_val]; omega
      · simp [hr] at hm

/-! ## Section 6: Computable `Det2DFA` and Stationary-Chain Elimination Core -/

/-- Computable search for the least `i : Fin n` satisfying `P i = true`. -/
def firstFin (n : ℕ) (P : Fin n → Bool) : Option (Fin n) :=
  (List.finRange n).find? P

/-- Helper: `List.find?` on `List.finRange n` returns the least element satisfying `P`. -/
theorem firstFin_eq_some_iff (n : ℕ) (P : Fin n → Bool) (i : Fin n) :
    firstFin n P = some i ↔ P i = true ∧ ∀ j : Fin n, P j = true → i ≤ j := by
  unfold firstFin
  rw [List.find?_eq_some_iff_getElem]
  constructor
  · rintro ⟨hPi, idx, hidx, hget, hbefore⟩
    have hidx_eq : idx = i.val := by
      have := congrArg Fin.val hget
      simpa using this
    refine ⟨hPi, fun j hPj => ?_⟩
    by_contra hlt
    have hjlt : j.val < idx := by omega
    have hfalse := hbefore j.val hjlt
    simp [hPj] at hfalse
  · rintro ⟨hPi, hmin⟩
    refine ⟨hPi, i.val, by simp, by simp, fun j hj => ?_⟩
    simp only [List.getElem_finRange]
    cases hPj : P ⟨j, by omega⟩ with
    | false => simp [hPj]
    | true =>
        have hle := hmin ⟨j, by omega⟩ hPj
        have : i.val ≤ j := hle
        omega

/-- `firstFin n P = none` iff no `j : Fin n` satisfies `P j = true`. -/
theorem firstFin_eq_none_iff (n : ℕ) (P : Fin n → Bool) :
    firstFin n P = none ↔ ∀ j : Fin n, P j = false := by
  unfold firstFin
  rw [List.find?_eq_none]
  constructor
  · intro h j
    cases hPj : P j with
    | false => rfl
    | true => exact (h j (List.mem_finRange j) hPj).elim
  · intro h j _
    simp [h j]

/-- Computable search for the least `j > i` satisfying `P j = true`. -/
def nextFin {n : ℕ} (i : Fin n) (P : Fin n → Bool) : Option (Fin n) :=
  firstFin n (fun j => decide (i < j) && P j)

/-- Exact specification of `nextFin i P = some j`. -/
theorem nextFin_eq_some_iff {n : ℕ} (i j : Fin n) (P : Fin n → Bool) :
    nextFin i P = some j ↔ i < j ∧ P j = true ∧ ∀ k : Fin n, i < k → P k = true → j ≤ k := by
  unfold nextFin
  rw [firstFin_eq_some_iff]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hij, hPj⟩, hmin⟩
    exact ⟨hij, hPj, fun k hik hPk => hmin k ⟨hik, hPk⟩⟩
  · rintro ⟨hij, hPj, hmin⟩
    exact ⟨⟨hij, hPj⟩, fun k ⟨hik, hPk⟩ => hmin k hik hPk⟩

/-- Exact specification of `nextFin i P = none`. -/
theorem nextFin_eq_none_iff {n : ℕ} (i : Fin n) (P : Fin n → Bool) :
    nextFin i P = none ↔ ∀ k : Fin n, i < k → P k = false := by
  unfold nextFin
  rw [firstFin_eq_none_iff]
  constructor
  · intro h k hik
    have := h k
    simp [hik] at this
    exact this
  · intro h k
    by_cases hik : i < k
    · simp [hik, h k hik]
    · simp [hik]

/-- Computable deterministic `2DFA` on `Fin n` (used for both executable witnesses and the
general `(4n - 2)`-state backward-DFS complementation construction). -/
structure Det2DFA (n : ℕ) (α : Type) where
  -- Initial state.
  start : Fin n
  -- Accepting state predicate.
  accept : Fin n → Bool
  -- Deterministic partial transition function.
  step : Fin n → TapeSym α → Option (Fin n × MoveDir)
  -- Boundary safety at `⊢`.
  validLeft : ∀ q q', step q .leftEnd ≠ some (q', .left)
  -- Boundary safety at `⊣`.
  validRight : ∀ q q', step q .rightEnd ≠ some (q', .right)

/-- Convert a `Det2DFA n α` to a deterministic `Classical2FA (Fin n) α`. -/
def Det2DFA.toClassical2FA {n : ℕ} {α : Type} (D : Det2DFA n α) : Classical2FA (Fin n) α :=
  Classical2FA.ofDet D.start D.accept D.step D.validLeft D.validRight

/-- Outcome of eliminating maximal stationary `d = 0` chains within the non-accepting state space
`Fin n₀`. -/
inductive StayOutcome (n₀ : ℕ) where
  -- Reaches an accepting state (`accept = true`) at the end of a `d = 0` chain (via any move).
  | directAcc
  -- Exits the `d = 0` chain via a strictly moving step (`.L` or `.R`) into a non-accepting state.
  | move (q' : Fin n₀) (d : RS59FiniteAutomataCore.Dir)
  -- Halts in a non-accepting state or cycles forever via stationary `d = 0` moves.
  | haltOrLoop
  deriving DecidableEq, Repr

/-- Reduced non-accepting state subsystem `(toOrig, ofOrig)` for a `Det2DFA n α` with
`D.accept D.start = false` and `∃ qF, D.accept qF = true`. -/
structure NonAccSub (n : ℕ) (α : Type) (D : Det2DFA n α) where
  -- Number of non-accepting states `n₀ ≤ n - 1`.
  n₀ : ℕ
  -- At least one non-accepting state (`start`).
  hn₀_pos : 0 < n₀
  -- Strictly fewer than `n` states (`n₀ + 1 ≤ n`).
  hn₀_lt : n₀ + 1 ≤ n
  -- Embedding `Fin n₀ → Fin n`.
  toOrig : Fin n₀ → Fin n
  -- Partial inverse `Fin n → Option (Fin n₀)`.
  ofOrig : Fin n → Option (Fin n₀)
  -- `toOrig` lands strictly in non-accepting states.
  toOrig_nonAcc : ∀ q, D.accept (toOrig q) = false
  -- `ofOrig (toOrig q) = some q`.
  ofOrig_toOrig : ∀ q, ofOrig (toOrig q) = some q
  -- `ofOrig r = some q` iff `r = toOrig q`.
  ofOrig_some : ∀ r q, ofOrig r = some q ↔ toOrig q = r
  -- Every non-accepting state lies in the image of `toOrig`.
  ofOrig_of_nonAcc : ∀ r, D.accept r = false → ∃ q, ofOrig r = some q
  -- Index of `D.start` inside `Fin n₀`.
  startS : Fin n₀
  -- `toOrig startS = D.start`.
  toOrig_startS : toOrig startS = D.start

/-- Construct a computable `NonAccSub` from `D.accept D.start = false` and
`∃ qF, D.accept qF = true`. -/
def buildNonAccSub {n : ℕ} {α : Type} (D : Det2DFA n α)
    (hStart : D.accept D.start = false) (hAcc : ∃ qF, D.accept qF = true) :
    NonAccSub n α D :=
  let nonAccList : List (Fin n) := (List.finRange n).filter (fun q => !D.accept q)
  have hNodup : nonAccList.Nodup := (List.nodup_finRange n).filter _
  have hMem : ∀ r : Fin n, r ∈ nonAccList ↔ D.accept r = false := by
    intro r; simp [nonAccList]
  have hStartMem : D.start ∈ nonAccList := (hMem D.start).mpr hStart
  have hPos : 0 < nonAccList.length := List.length_pos_of_mem hStartMem
  have hLt : nonAccList.length + 1 ≤ n := by
    rcases hAcc with ⟨qF, hqF⟩
    have hnot : qF ∉ nonAccList := fun hm => by
      have := (hMem qF).mp hm; rw [hqF] at this; cases this
    have hcard : (nonAccList.toFinset).card = nonAccList.length := List.toFinset_card_of_nodup hNodup
    have hssub : nonAccList.toFinset ⊂ Finset.univ := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.subset_univ _, fun heq => hnot ?_⟩
      have : qF ∈ nonAccList.toFinset := by rw [heq]; exact Finset.mem_univ qF
      exact List.mem_toFinset.mp this
    have hlt' := Finset.card_lt_card hssub
    rw [hcard, Finset.card_univ, Fintype.card_fin] at hlt'
    omega
  let toOrig : Fin nonAccList.length → Fin n := fun i => nonAccList[i.val]'i.isLt
  have hInj : Function.Injective toOrig := by
    intro i j hij
    exact Fin.ext ((List.Nodup.getElem_inj_iff hNodup).mp hij)
  let ofOrig : Fin n → Option (Fin nonAccList.length) :=
    fun r => firstFin nonAccList.length (fun i => decide (toOrig i = r))
  have hOfTo : ∀ q, ofOrig (toOrig q) = some q := by
    intro q
    rw [show ofOrig (toOrig q) = firstFin _ _ from rfl, firstFin_eq_some_iff]
    refine ⟨by simp, fun j hj => ?_⟩
    simp only [decide_eq_true_eq] at hj
    rw [hInj hj]
  have hOfSome : ∀ r q, ofOrig r = some q ↔ toOrig q = r := by
    intro r q
    constructor
    · intro h
      rw [show ofOrig r = firstFin _ _ from rfl, firstFin_eq_some_iff] at h
      exact of_decide_eq_true h.1
    · intro h; subst h; exact hOfTo q
  have hOfNonAcc : ∀ r, D.accept r = false → ∃ q, ofOrig r = some q := by
    intro r hr
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.mp ((hMem r).mpr hr)
    exact ⟨⟨idx, hidx⟩, hOfTo ⟨idx, hidx⟩⟩
  let startS : Fin nonAccList.length :=
    (firstFin nonAccList.length (fun i => decide (toOrig i = D.start))).get (by
      obtain ⟨q, hq⟩ := hOfNonAcc D.start hStart
      simp [ofOrig] at hq
      simp [hq])
  have hStartEq : toOrig startS = D.start := by
    obtain ⟨q, hq⟩ := hOfNonAcc D.start hStart
    have hget : startS = q := by
      dsimp only [startS]
      have hq' : firstFin nonAccList.length (fun i => decide (toOrig i = D.start)) = some q := hq
      simp [hq']
    rw [hget]
    exact (hOfSome D.start q).mp hq
  { n₀ := nonAccList.length
    hn₀_pos := hPos
    hn₀_lt := hLt
    toOrig := toOrig
    ofOrig := ofOrig
    toOrig_nonAcc := fun q => (hMem (toOrig q)).mp (List.getElem_mem q.isLt)
    ofOrig_toOrig := hOfTo
    ofOrig_some := hOfSome
    ofOrig_of_nonAcc := hOfNonAcc
    startS := startS
    toOrig_startS := hStartEq }

/-- Bounded stationary-chain resolver on `Fin sub.n₀`. -/
def resolveStay {n : ℕ} {α : Type} {D : Det2DFA n α} (sub : NonAccSub n α D) :
    ℕ → Fin sub.n₀ → TapeSym α → StayOutcome sub.n₀
  | 0, _, _ => .haltOrLoop
  | fuel + 1, q, s =>
      match D.step (sub.toOrig q) s with
      | none => .haltOrLoop
      | some (r, d) =>
          if D.accept r then .directAcc
          else match sub.ofOrig r with
          | none => .haltOrLoop
          | some q' =>
              match d with
              | .stay => resolveStay sub fuel q' s
              | .left => .move q' .L
              | .right => .move q' .R

/-- Full stationary-chain resolution at fuel `sub.n₀`. -/
def stayRes {n : ℕ} {α : Type} {D : Det2DFA n α} (sub : NonAccSub n α D)
    (q : Fin sub.n₀) (s : TapeSym α) : StayOutcome sub.n₀ :=
  resolveStay sub sub.n₀ q s

/-- Direct-acceptor predicate `directAcc sub q s = true` iff `(q, s)` reaches `F` after `≥ 0`
stationary steps within `S` and `1` final step into `F`. -/
def directAcc {n : ℕ} {α : Type} {D : Det2DFA n α} (sub : NonAccSub n α D)
    (q : Fin sub.n₀) (s : TapeSym α) : Bool :=
  decide (stayRes sub q s = .directAcc)

/-- Moving step function `stepS sub q s = some (q', dir)` after eliminating stationary chains. -/
def stepS {n : ℕ} {α : Type} {D : Det2DFA n α} (sub : NonAccSub n α D)
    (q : Fin sub.n₀) (s : TapeSym α) : Option (Fin sub.n₀ × RS59FiniteAutomataCore.Dir) :=
  match stayRes sub q s with
  | .move q' dir => some (q', dir)
  | _ => none

/-- `resolveStay` never moves `.L` off `.leftEnd` and never moves `.R` off `.rightEnd`. -/
theorem resolveStay_boundary {n : ℕ} {α : Type} {D : Det2DFA n α} (sub : NonAccSub n α D) :
    ∀ fuel q q',
      resolveStay sub fuel q .leftEnd ≠ .move q' .L ∧
      resolveStay sub fuel q .rightEnd ≠ .move q' .R
  | 0, _, _ => ⟨by simp [resolveStay], by simp [resolveStay]⟩
  | fuel + 1, q, q' => by
      constructor
      · unfold resolveStay
        cases hs : D.step (sub.toOrig q) .leftEnd with
        | none => simp
        | some rd =>
            rcases rd with ⟨r, d⟩
            dsimp only
            split_ifs with ha
            · simp
            · cases sub.ofOrig r with
              | none => simp
              | some q₁ =>
                  cases d with
                  | stay => exact (resolveStay_boundary sub fuel q₁ q').1
                  | left => exact (D.validLeft (sub.toOrig q) r hs).elim
                  | right => simp
      · unfold resolveStay
        cases hs : D.step (sub.toOrig q) .rightEnd with
        | none => simp
        | some rd =>
            rcases rd with ⟨r, d⟩
            dsimp only
            split_ifs with ha
            · simp
            · cases sub.ofOrig r with
              | none => simp
              | some q₁ =>
                  cases d with
                  | stay => exact (resolveStay_boundary sub fuel q₁ q').2
                  | left => simp
                  | right => exact (D.validRight (sub.toOrig q) r hs).elim

/-- Lexicographically ordered `(pos, state)` configuration space for Sipser's backward DFS. -/
structure PosState (len n₀ : ℕ) where
  -- Tape head position `0 .. len - 1`.
  pos : Fin len
  -- Non-accepting state index `0 .. n₀ - 1`.
  st : Fin n₀
  deriving DecidableEq, Repr

/-- Flat lexicographic rank `pos * n₀ + st`. -/
def PosState.rank {len n₀ : ℕ} (c : PosState len n₀) : ℕ :=
  c.pos.val * n₀ + c.st.val

/-- `PosState.rank` is injective. -/
theorem PosState.rank_injective {len n₀ : ℕ} : Function.Injective (@PosState.rank len n₀) := by
  intro c₁ c₂ h
  rcases c₁ with ⟨p₁, s₁⟩
  rcases c₂ with ⟨p₂, s₂⟩
  have hn₀ : 0 < n₀ := Nat.lt_of_le_of_lt (Nat.zero_le _) s₁.isLt
  have hq : p₁.val = p₂.val := by
    have h1 := congrArg (· / n₀) h
    simp only [PosState.rank] at h1
    rw [Nat.mul_comm p₁.val n₀, Nat.mul_comm p₂.val n₀,
      Nat.mul_add_div hn₀, Nat.mul_add_div hn₀,
      Nat.div_eq_of_lt s₁.isLt, Nat.div_eq_of_lt s₂.isLt, Nat.add_zero, Nat.add_zero] at h1
    exact h1
  have hr : s₁.val = s₂.val := by
    simp only [PosState.rank, hq] at h
    omega
  rw [Fin.ext hq, Fin.ext hr]

/-- `LinearOrder` on `PosState len n₀` induced by lexicographic `PosState.rank`. -/
instance instLinearOrderPosState (len n₀ : ℕ) : LinearOrder (PosState len n₀) :=
  LinearOrder.lift' PosState.rank PosState.rank_injective

/-- `DecidableRel (· < ·)` on `PosState len n₀`. -/
instance instDecidableLTPosState (len n₀ : ℕ) :
    DecidableRel (α := PosState len n₀) (· < ·) :=
  fun a b => inferInstanceAs (Decidable (a.rank < b.rank))

/-- `Fintype` instance for `PosState len n₀`. -/
instance instFintypePosState (len n₀ : ℕ) : Fintype (PosState len n₀) :=
  Fintype.ofEquiv (Fin len × Fin n₀)
    ⟨fun p => ⟨p.1, p.2⟩, fun c => (c.pos, c.st), fun _ => rfl, fun _ => rfl⟩

/-- Characterization of `<` on `PosState len n₀`: lexicographic in `(pos, st)`. -/
theorem posState_lt_iff {len n₀ : ℕ} (c₁ c₂ : PosState len n₀) :
    c₁ < c₂ ↔ c₁.pos < c₂.pos ∨ (c₁.pos = c₂.pos ∧ c₁.st < c₂.st) := by
  change c₁.rank < c₂.rank ↔ _
  simp only [PosState.rank, Fin.lt_def, Fin.ext_iff]
  constructor
  · intro h
    by_cases hp : c₁.pos.val < c₂.pos.val
    · exact Or.inl hp
    · by_cases heq : c₁.pos.val = c₂.pos.val
      · exact Or.inr ⟨heq, by rw [heq] at h; omega⟩
      · have hgt : c₂.pos.val + 1 ≤ c₁.pos.val := by omega
        have hle : (c₂.pos.val + 1) * n₀ ≤ c₁.pos.val * n₀ := Nat.mul_le_mul_right n₀ hgt
        rw [Nat.add_mul, Nat.one_mul] at hle
        have := c₂.st.isLt
        omega
  · rintro (hp | ⟨heq, hs⟩)
    · have hp' : c₁.pos.val + 1 ≤ c₂.pos.val := by omega
      have hle : (c₁.pos.val + 1) * n₀ ≤ c₂.pos.val * n₀ := Nat.mul_le_mul_right n₀ hp'
      rw [Nat.add_mul, Nat.one_mul] at hle
      have := c₁.st.isLt
      omega
    · rw [heq]; omega

/-- Stationary-eliminated deterministic step on `PosState (w.length + 2) sub.n₀`. -/
def cfgStep {n : ℕ} {α : Type} {D : Det2DFA n α} (sub : NonAccSub n α D) (w : List α)
    (c : PosState (w.length + 2) sub.n₀) : Option (PosState (w.length + 2) sub.n₀) :=
  match stepS sub c.st (tapeSymAt w c.pos) with
  | none => none
  | some (q', .L) => if hz : c.pos.val = 0 then none else some ⟨⟨c.pos.val - 1, by omega⟩, q'⟩
  | some (q', .R) =>
      if hr : c.pos.val + 1 < w.length + 2 then some ⟨⟨c.pos.val + 1, hr⟩, q'⟩ else none

/-- Whenever `directAcc sub c.st (tapeSymAt w c.pos) = true`, `cfgStep sub w c = none`. -/
theorem cfgStep_eq_none_of_directAcc {n : ℕ} {α : Type} {D : Det2DFA n α}
    (sub : NonAccSub n α D) (w : List α) (c : PosState (w.length + 2) sub.n₀)
    (hd : directAcc sub c.st (tapeSymAt w c.pos) = true) :
    cfgStep sub w c = none := by
  simp only [directAcc, decide_eq_true_eq] at hd
  simp [cfgStep, stepS, hd]

/-- Soundness of `resolveStay`: `.directAcc` yields a path in `D.toClassical2FA` to an accepting
state, and `.move q' dir` yields a path to `(toOrig q', nextPos)`. -/
theorem resolveStay_sound {n : ℕ} {α : Type} {D : Det2DFA n α} (sub : NonAccSub n α D)
    (w : List α) (pos : Fin (w.length + 2)) :
    ∀ fuel (q : Fin sub.n₀),
      (resolveStay sub fuel q (tapeSymAt w pos) = .directAcc →
        ∃ r h', D.toClassical2FA.Reach w (sub.toOrig q, pos) (r, h') ∧ D.accept r = true) ∧
      (∀ q', resolveStay sub fuel q (tapeSymAt w pos) = .move q' .L →
        pos.val ≠ 0 ∧
        D.toClassical2FA.Reach w (sub.toOrig q, pos) (sub.toOrig q', ⟨pos.val - 1, by omega⟩)) ∧
      (∀ q', resolveStay sub fuel q (tapeSymAt w pos) = .move q' .R →
        ∃ hlt : pos.val + 1 < w.length + 2,
          D.toClassical2FA.Reach w (sub.toOrig q, pos) (sub.toOrig q', ⟨pos.val + 1, hlt⟩))
  | 0, q => ⟨by simp [resolveStay], fun _ h => by simp [resolveStay] at h,
      fun _ h => by simp [resolveStay] at h⟩
  | fuel + 1, q => by
      have ih := resolveStay_sound sub w pos fuel
      cases hst : D.step (sub.toOrig q) (tapeSymAt w pos) with
      | none =>
          refine ⟨by simp [resolveStay, hst], fun _ h => by simp [resolveStay, hst] at h,
            fun _ h => by simp [resolveStay, hst] at h⟩
      | some rd =>
          rcases rd with ⟨r, d⟩
          by_cases hacc : D.accept r = true
          · refine ⟨fun _ => ?_, fun _ h => by simp [resolveStay, hst, hacc] at h,
              fun _ h => by simp [resolveStay, hst, hacc] at h⟩
            have hdelta : D.toClassical2FA.delta (sub.toOrig q) (tapeSymAt w pos) r d = true := by
              simp [Det2DFA.toClassical2FA, Classical2FA.ofDet, hst]
            obtain ⟨h', hm⟩ := D.toClassical2FA.applyMove_of_delta w hdelta
            exact ⟨r, h', .single ⟨d, hdelta, hm⟩, hacc⟩
          · have haccF : D.accept r = false := Bool.eq_false_iff.mpr hacc
            obtain ⟨q₁, hq₁⟩ := sub.ofOrig_of_nonAcc r haccF
            have hr_eq : sub.toOrig q₁ = r := (sub.ofOrig_some r q₁).mp hq₁
            have hdelta : D.toClassical2FA.delta (sub.toOrig q) (tapeSymAt w pos) r d = true := by
              simp [Det2DFA.toClassical2FA, Classical2FA.ofDet, hst]
            cases d with
            | stay =>
                have hstep0 : D.toClassical2FA.Step w (sub.toOrig q, pos) (sub.toOrig q₁, pos) := by
                  rw [hr_eq]; exact ⟨.stay, hdelta, rfl⟩
                refine ⟨fun h => ?_, fun q' h => ?_, fun q' h => ?_⟩
                · simp only [resolveStay, hst, haccF, hq₁, Bool.false_eq_true, ↓reduceIte] at h
                  obtain ⟨rf, hf, hR, ha⟩ := (ih q₁).1 h
                  exact ⟨rf, hf, .head hstep0 hR, ha⟩
                · simp only [resolveStay, hst, haccF, hq₁, Bool.false_eq_true, ↓reduceIte] at h
                  obtain ⟨hne, hR⟩ := (ih q₁).2.1 q' h
                  exact ⟨hne, .head hstep0 hR⟩
                · simp only [resolveStay, hst, haccF, hq₁, Bool.false_eq_true, ↓reduceIte] at h
                  obtain ⟨hlt, hR⟩ := (ih q₁).2.2 q' h
                  exact ⟨hlt, .head hstep0 hR⟩
            | left =>
                refine ⟨by simp [resolveStay, hst, haccF, hq₁], fun q' h => ?_,
                  fun _ h => by simp [resolveStay, hst, haccF, hq₁] at h⟩
                simp only [resolveStay, hst, haccF, hq₁, Bool.false_eq_true, ↓reduceIte,
                  StayOutcome.move.injEq, and_true] at h
                subst h
                have hne : pos.val ≠ 0 := by
                  intro hz
                  have hs : tapeSymAt w pos = .leftEnd := (tapeSymAt_eq_leftEnd_iff w pos).mpr hz
                  rw [hs] at hst
                  exact D.validLeft _ _ hst
                refine ⟨hne, .single ⟨.left, by rw [hr_eq]; exact hdelta, by simp [applyMove, hne]⟩⟩
            | right =>
                refine ⟨by simp [resolveStay, hst, haccF, hq₁],
                  fun _ h => by simp [resolveStay, hst, haccF, hq₁] at h, fun q' h => ?_⟩
                simp only [resolveStay, hst, haccF, hq₁, Bool.false_eq_true, ↓reduceIte,
                  StayOutcome.move.injEq, and_true] at h
                subst h
                have hne : pos.val ≠ w.length + 1 := by
                  intro hl
                  have hs : tapeSymAt w pos = .rightEnd := (tapeSymAt_eq_rightEnd_iff w pos).mpr hl
                  rw [hs] at hst
                  exact D.validRight _ _ hst
                have hlt : pos.val + 1 < w.length + 2 := by have := pos.isLt; omega
                refine ⟨hlt, .single ⟨.right, by rw [hr_eq]; exact hdelta,
                  by simp [applyMove, hlt]⟩⟩

/-- Completeness of `resolveStay`: if `resolveStay` returns a non-`haltOrLoop` outcome at ANY
fuel `k`, it returns the exact same outcome at fuel `sub.n₀` (by pigeonhole on `Fin sub.n₀`). -/
theorem resolveStay_fuel_complete {n : ℕ} {α : Type} {D : Det2DFA n α} (sub : NonAccSub n α D)
    (s : TapeSym α) :
    ∀ (k : ℕ) (q : Fin sub.n₀) (out : StayOutcome sub.n₀),
      out ≠ .haltOrLoop →
      resolveStay sub k q s = out →
      resolveStay sub sub.n₀ q s = out := by
  have hmono : ∀ (a b : ℕ), a ≤ b → ∀ q out, out ≠ .haltOrLoop →
      resolveStay sub a q s = out → resolveStay sub b q s = out := by
    intro a
    induction a with
    | zero => intro b _ q out hout h; simp [resolveStay] at h; exact (hout h.symm).elim
    | succ a ih =>
        intro b hab q out hout h
        cases b with
        | zero => omega
        | succ b =>
            unfold resolveStay at h ⊢
            cases hst : D.step (sub.toOrig q) s with
            | none => rw [hst] at h; exact (hout h.symm).elim
            | some rd =>
                rcases rd with ⟨r, d⟩
                rw [hst] at h
                dsimp only at h ⊢
                split_ifs at h ⊢ with ha
                · exact h
                · cases hof : sub.ofOrig r with
                  | none => rw [hof] at h; exact (hout h.symm).elim
                  | some q₁ =>
                      rw [hof] at h
                      cases d with
                      | stay => exact ih b (by omega) q₁ out hout h
                      | left => exact h
                      | right => exact h
  intro k q out hout h
  by_cases hle : k ≤ sub.n₀
  · exact hmono k sub.n₀ hle q out hout h
  · let stayNext : Fin sub.n₀ → Fin sub.n₀ := fun x =>
      match D.step (sub.toOrig x) s with
      | some (r, .stay) => if D.accept r then x else (sub.ofOrig r).getD x
      | _ => x
    classical
    have hex : ∃ m, resolveStay sub m q s = out := ⟨k, h⟩
    let m₀ := Nat.find hex
    have hm₀ : resolveStay sub m₀ q s = out := Nat.find_spec hex
    by_cases hm_le : m₀ ≤ sub.n₀
    · exact hmono m₀ sub.n₀ hm_le q out hout hm₀
    · have hiter : ∀ j ≤ sub.n₀,
          resolveStay sub (m₀ - j) (stayNext^[j] q) s = out ∧
          ∀ t < m₀ - j, resolveStay sub t (stayNext^[j] q) s ≠ out := by
        intro j
        induction j with
        | zero =>
            intro _
            exact ⟨by simpa using hm₀, fun t ht => Nat.find_min hex ht⟩
        | succ j ihj =>
            intro hj
            obtain ⟨hcur, hmin⟩ := ihj (by omega)
            have heq_sub : m₀ - j = (m₀ - (j + 1)) + 1 := by omega
            rw [heq_sub] at hcur
            have hne_prev : resolveStay sub (m₀ - (j + 1)) (stayNext^[j] q) s ≠ out :=
              hmin (m₀ - (j + 1)) (by omega)
            set x := stayNext^[j] q
            have hcur' := hcur
            unfold resolveStay at hcur'
            cases hst : D.step (sub.toOrig x) s with
            | none => rw [hst] at hcur'; exact (hout hcur'.symm).elim
            | some rd =>
                rcases rd with ⟨r, d⟩
                rw [hst] at hcur'
                dsimp only at hcur'
                by_cases ha : D.accept r = true
                · simp only [ha, ↓reduceIte] at hcur'
                  have : resolveStay sub (m₀ - (j + 1)) x s = out := by
                    cases hsub : m₀ - (j + 1) with
                    | zero => omega
                    | succ r' => simp only [resolveStay, hst, ha, ↓reduceIte]; exact hcur'
                  exact (hne_prev this).elim
                · have haF : D.accept r = false := Bool.eq_false_iff.mpr ha
                  simp only [haF, Bool.false_eq_true, ↓reduceIte] at hcur'
                  cases hof : sub.ofOrig r with
                  | none => rw [hof] at hcur'; exact (hout hcur'.symm).elim
                  | some q₁ =>
                      rw [hof] at hcur'
                      cases d with
                      | stay =>
                          have hsn : stayNext x = q₁ := by simp [stayNext, hst, haF, hof]
                          have hiter_eq : stayNext^[j + 1] q = q₁ := by
                            rw [Function.iterate_succ_apply', ← hsn]
                          rw [hiter_eq]
                          refine ⟨hcur', fun t ht heqt => ?_⟩
                          have : resolveStay sub (t + 1) x s = out := by
                            simp [resolveStay, hst, haF, hof, heqt]
                          exact hmin (t + 1) (by omega) this
                      | left =>
                          have : resolveStay sub (m₀ - (j + 1)) x s = out := by
                            cases hsub : m₀ - (j + 1) with
                            | zero => omega
                            | succ r' =>
                                simp only [resolveStay, hst, haF, Bool.false_eq_true, ↓reduceIte, hof]
                                exact hcur'
                          exact (hne_prev this).elim
                      | right =>
                          have : resolveStay sub (m₀ - (j + 1)) x s = out := by
                            cases hsub : m₀ - (j + 1) with
                            | zero => omega
                            | succ r' =>
                                simp only [resolveStay, hst, haF, Bool.false_eq_true, ↓reduceIte, hof]
                                exact hcur'
                          exact (hne_prev this).elim
      have hlt_card : Fintype.card (Fin sub.n₀) < Fintype.card (Fin (sub.n₀ + 1)) := by
        simp
      obtain ⟨a, b, hne, hab⟩ :=
        Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (sub.n₀ + 1) => stayNext^[i.val] q)
          hlt_card
      wlog hlt : a.val < b.val generalizing a b
      · exact this b a hne.symm hab.symm (by
          have : a.val ≠ b.val := fun hv => hne (Fin.ext hv)
          omega)
      have ha_spec := hiter a.val (by have := a.isLt; omega)
      have hb_spec := hiter b.val (by have := b.isLt; omega)
      rw [← hab] at hb_spec
      exact (ha_spec.2 (m₀ - b.val) (by omega) hb_spec.1).elim

/-- Exact equivalence between `D.toClassical2FA.Accepts w` and reaching a `directAcc` root under
`cfgStep sub w`. -/
theorem accepts_iff_exists_directAcc_reaches {n : ℕ} {α : Type} {D : Det2DFA n α}
    (sub : NonAccSub n α D) (w : List α) :
    D.toClassical2FA.Accepts w ↔
      ∃ root : PosState (w.length + 2) sub.n₀,
        directAcc sub root.st (tapeSymAt w root.pos) = true ∧
        Reaches (cfgStep sub w) ⟨⟨0, by omega⟩, sub.startS⟩ root := by
  constructor
  · rintro ⟨qEnd, hEnd, hReach, hAcc⟩
    rw [Classical2FA.reach_iff_exists_reachIn] at hReach
    obtain ⟨T, hRin⟩ := hReach
    have haux : ∀ k (q : Fin sub.n₀) (pos : Fin (w.length + 2)),
        D.toClassical2FA.ReachIn w k (sub.toOrig q, pos) (qEnd, hEnd) →
        ∃ root : PosState (w.length + 2) sub.n₀,
          directAcc sub root.st (tapeSymAt w root.pos) = true ∧
          Reaches (cfgStep sub w) ⟨pos, q⟩ root := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
          intro q pos hr
          cases hr with
          | zero _ =>
              have := sub.toOrig_nonAcc q
              change D.accept (sub.toOrig q) = true at hAcc
              rw [this] at hAcc; cases hAcc
          | step hst hrest =>
              rename_i k₀ c₂
              rcases c₂ with ⟨r, pos₂⟩
              have hchain : ∀ m (q₁ : Fin sub.n₀),
                  D.toClassical2FA.ReachIn w m (sub.toOrig q₁, pos) (qEnd, hEnd) →
                  (resolveStay sub m q₁ (tapeSymAt w pos) = .directAcc) ∨
                  (∃ q' dir pos' m', m' < m ∧
                    resolveStay sub m q₁ (tapeSymAt w pos) = .move q' dir ∧
                    cfgStep sub w ⟨pos, q₁⟩ = some ⟨pos', q'⟩ ∧
                    D.toClassical2FA.ReachIn w m' (sub.toOrig q', pos') (qEnd, hEnd)) := by
                intro m
                induction m with
                | zero =>
                    intro q₁ hr'
                    cases hr'
                    have := sub.toOrig_nonAcc q₁
                    change D.accept (sub.toOrig q₁) = true at hAcc
                    rw [this] at hAcc; cases hAcc
                | succ m ihm =>
                    intro q₁ hr'
                    cases hr' with
                    | step hs1 hr1 =>
                        rename_i c3
                        rcases c3 with ⟨r1, pos1⟩
                        rw [Det2DFA.toClassical2FA, Classical2FA.ofDet_step_iff] at hs1
                        rcases hs1 with ⟨d1, hd1, hm1⟩
                        dsimp only at hd1 hm1
                        by_cases ha1 : D.accept r1 = true
                        · left
                          simp [resolveStay, hd1, ha1]
                        · have ha1F : D.accept r1 = false := Bool.eq_false_iff.mpr ha1
                          obtain ⟨q₂, hq₂⟩ := sub.ofOrig_of_nonAcc r1 ha1F
                          have hr1_eq : sub.toOrig q₂ = r1 := (sub.ofOrig_some r1 q₂).mp hq₂
                          cases d1 with
                          | stay =>
                              simp only [applyMove, Option.some.injEq] at hm1
                              subst hm1
                              rw [← hr1_eq] at hr1
                              rcases ihm q₂ hr1 with hda | ⟨q', dir, pos', m', hm', hres, hcfg, hrem⟩
                              · left; simp [resolveStay, hd1, ha1F, hq₂, hda]
                              · right
                                have hres' : resolveStay sub (m + 1) q₁ (tapeSymAt w pos) = .move q' dir := by
                                  simp [resolveStay, hd1, ha1F, hq₂, hres]
                                have hstay := resolveStay_fuel_complete sub (tapeSymAt w pos) (m + 1) q₁
                                  (.move q' dir) (by simp) hres'
                                have hstay2 := resolveStay_fuel_complete sub (tapeSymAt w pos) m q₂
                                  (.move q' dir) (by simp) hres
                                have hcfg' : cfgStep sub w ⟨pos, q₁⟩ = some ⟨pos', q'⟩ := by
                                  unfold cfgStep stepS stayRes at hcfg ⊢
                                  rw [hstay]
                                  rw [hstay2] at hcfg
                                  exact hcfg
                                exact ⟨q', dir, pos', m', by omega, hres', hcfg', hrem⟩
                          | left =>
                              right
                              have hne : pos.val ≠ 0 := by
                                simp only [applyMove] at hm1
                                by_cases hz : pos.val = 0
                                · simp [hz] at hm1
                                · exact hz
                              have hpos1 : pos1 = ⟨pos.val - 1, by omega⟩ := by
                                simp only [applyMove, hne, ↓reduceDIte, Option.some.injEq] at hm1
                                exact hm1.symm
                              subst hpos1
                              have hres' : resolveStay sub (m + 1) q₁ (tapeSymAt w pos) = .move q₂ .L := by
                                simp [resolveStay, hd1, ha1F, hq₂]
                              have hstay := resolveStay_fuel_complete sub (tapeSymAt w pos) (m + 1) q₁
                                (.move q₂ .L) (by simp) hres'
                              refine ⟨q₂, .L, ⟨pos.val - 1, by omega⟩, m, Nat.lt_succ_self m, hres', ?_, ?_⟩
                              · simp [cfgStep, stepS, stayRes, hstay, hne]
                              · rw [hr1_eq]; exact hr1
                          | right =>
                              right
                              have hlt : pos.val + 1 < w.length + 2 := by
                                simp only [applyMove] at hm1
                                by_cases hr_ok : pos.val + 1 < w.length + 2
                                · exact hr_ok
                                · simp [hr_ok] at hm1
                              have hpos1 : pos1 = ⟨pos.val + 1, hlt⟩ := by
                                simp only [applyMove, hlt, ↓reduceDIte, Option.some.injEq] at hm1
                                exact hm1.symm
                              subst hpos1
                              have hres' : resolveStay sub (m + 1) q₁ (tapeSymAt w pos) = .move q₂ .R := by
                                simp [resolveStay, hd1, ha1F, hq₂]
                              have hstay := resolveStay_fuel_complete sub (tapeSymAt w pos) (m + 1) q₁
                                (.move q₂ .R) (by simp) hres'
                              refine ⟨q₂, .R, ⟨pos.val + 1, hlt⟩, m, Nat.lt_succ_self m, hres', ?_, ?_⟩
                              · simp [cfgStep, stepS, stayRes, hstay, hlt]
                              · rw [hr1_eq]; exact hr1
              rcases hchain (k₀ + 1) q (.step hst hrest) with hda | ⟨q', dir, pos', m', hm', _, hcfg, hrem⟩
              · have hstay := resolveStay_fuel_complete sub (tapeSymAt w pos) (k₀ + 1) q .directAcc
                  (by simp) hda
                exact ⟨⟨pos, q⟩, by simp [directAcc, stayRes, hstay], ⟨0, .refl _⟩⟩
              · obtain ⟨root, hroot, hR⟩ := ih m' hm' q' pos' hrem
                rcases hR with ⟨lenR, hRinR⟩
                exact ⟨root, hroot, ⟨lenR + 1, .step hcfg hRinR⟩⟩
    exact haux T sub.startS ⟨0, by omega⟩ (by simpa [Classical2FA.initCfg, Det2DFA.toClassical2FA,
      Classical2FA.ofDet, sub.toOrig_startS] using hRin)
  · rintro ⟨root, hda, ⟨k, hk⟩⟩
    have hwalk : ∀ {m} {c₁ c₂ : PosState (w.length + 2) sub.n₀},
        ReachesIn (cfgStep sub w) m c₁ c₂ →
        D.toClassical2FA.Reach w (sub.toOrig c₁.st, c₁.pos) (sub.toOrig c₂.st, c₂.pos) := by
      intro m c₁ c₂ hrin
      induction hrin with
      | refl => exact .refl
      | @step _ ca cb cc h1 _ ih =>
          unfold cfgStep at h1
          cases hs : stepS sub ca.st (tapeSymAt w ca.pos) with
          | none => rw [hs] at h1; cases h1
          | some qd =>
              rcases qd with ⟨q', dir⟩
              rw [hs] at h1
              have hstay : stayRes sub ca.st (tapeSymAt w ca.pos) = .move q' dir := by
                unfold stepS at hs
                cases hr : stayRes sub ca.st (tapeSymAt w ca.pos) with
                | directAcc => rw [hr] at hs; cases hs
                | haltOrLoop => rw [hr] at hs; cases hs
                | move q₁ d₁ => rw [hr] at hs; cases hs; rfl
              cases dir with
              | L =>
                  simp only at h1
                  by_cases hz : ca.pos.val = 0
                  · simp [hz] at h1
                  · simp only [hz, ↓reduceDIte, Option.some.injEq] at h1
                    subst h1
                    have hseg := ((resolveStay_sound sub w ca.pos sub.n₀ ca.st).2.1 q' hstay).2
                    exact hseg.trans ih
              | R =>
                  simp only at h1
                  by_cases hr_ok : ca.pos.val + 1 < w.length + 2
                  · simp only [hr_ok, ↓reduceDIte, Option.some.injEq] at h1
                    subst h1
                    obtain ⟨_, hseg⟩ := (resolveStay_sound sub w ca.pos sub.n₀ ca.st).2.2 q' hstay
                    exact hseg.trans ih
                  · simp [hr_ok] at h1
    have h1 := hwalk hk
    simp only [directAcc, decide_eq_true_eq] at hda
    obtain ⟨r, h', h2, hacc⟩ := (resolveStay_sound sub w root.pos sub.n₀ root.st).1 hda
    have hR : D.toClassical2FA.Reach w (D.toClassical2FA.initCfg w) (r, h') := by
      change D.toClassical2FA.Reach w (D.start, ⟨0, by omega⟩) (r, h')
      rw [← sub.toOrig_startS]
      exact h1.trans h2
    exact ⟨r, h', hR, hacc⟩

/-- First left predecessor (`pos - 1`, moving `.R` into `p`) at symbol `sPrev`. -/
def firstLeftPred {n : ℕ} {α : Type} {D : Det2DFA n α} (sub : NonAccSub n α D)
    (p : Fin sub.n₀) (sPrev : TapeSym α) : Option (Fin sub.n₀) :=
  firstFin sub.n₀ (fun q => decide (stepS sub q sPrev = some (p, .R)))

/-- Next left sibling `p' > p` at symbol `s` moving `.R` into `par`. -/
def nextLeftSib {n : ℕ} {α : Type} {D : Det2DFA n α} (sub : NonAccSub n α D)
    (p par : Fin sub.n₀) (s : TapeSym α) : Option (Fin sub.n₀) :=
  nextFin p (fun q => decide (stepS sub q s = some (par, .R)))

/-- First right predecessor (`pos + 1`, moving `.L` into `p`) at symbol `sNext`. -/
def firstRightPred {n : ℕ} {α : Type} {D : Det2DFA n α} (sub : NonAccSub n α D)
    (p : Fin sub.n₀) (sNext : TapeSym α) : Option (Fin sub.n₀) :=
  firstFin sub.n₀ (fun q => decide (stepS sub q sNext = some (p, .L)))

/-- Next right sibling `p' > p` at symbol `s` moving `.L` into `par`. -/
def nextRightSib {n : ℕ} {α : Type} {D : Det2DFA n α} (sub : NonAccSub n α D)
    (p par : Fin sub.n₀) (s : TapeSym α) : Option (Fin sub.n₀) :=
  nextFin p (fun q => decide (stepS sub q s = some (par, .L)))

/-- First direct-acceptor root at symbol `s`. -/
def firstRootAt {n : ℕ} {α : Type} {D : Det2DFA n α} (sub : NonAccSub n α D)
    (s : TapeSym α) : Option (Fin sub.n₀) :=
  firstFin sub.n₀ (fun q => directAcc sub q s)

/-- Next direct-acceptor root `p' > p` at symbol `s`. -/
def nextRootAt {n : ℕ} {α : Type} {D : Det2DFA n α} (sub : NonAccSub n α D)
    (p : Fin sub.n₀) (s : TapeSym α) : Option (Fin sub.n₀) :=
  nextFin p (fun q => directAcc sub q s)

/-- Exact characterization of `cfgStep sub w c = some target`. -/
theorem cfgStep_eq_some_iff {n : ℕ} {α : Type} {D : Det2DFA n α} (sub : NonAccSub n α D)
    (w : List α) (c target : PosState (w.length + 2) sub.n₀) :
    cfgStep sub w c = some target ↔
      (c.pos.val + 1 = target.pos.val ∧ stepS sub c.st (tapeSymAt w c.pos) = some (target.st, .R)) ∨
      (target.pos.val + 1 = c.pos.val ∧ stepS sub c.st (tapeSymAt w c.pos) = some (target.st, .L)) := by
  unfold cfgStep
  cases hs : stepS sub c.st (tapeSymAt w c.pos) with
  | none => simp
  | some qd =>
      rcases qd with ⟨q', dir⟩
      cases dir with
      | L =>
          dsimp only
          by_cases hz : c.pos.val = 0
          · simp only [hz, ↓reduceDIte]
            constructor
            · intro h; cases h
            · rintro (⟨_, h⟩ | ⟨hpos, _⟩)
              · cases h
              · omega
          · simp only [hz, ↓reduceDIte]
            constructor
            · intro h
              cases h
              exact Or.inr ⟨by dsimp; omega, rfl⟩
            · rintro (⟨_, h⟩ | ⟨hpos, hq⟩)
              · cases h
              · cases hq
                congr 1
                rcases target with ⟨tp, ts⟩
                congr 1
                exact Fin.ext (by dsimp at hpos ⊢; omega)
      | R =>
          dsimp only
          by_cases hr : c.pos.val + 1 < w.length + 2
          · simp only [hr, ↓reduceDIte]
            constructor
            · intro h
              cases h
              exact Or.inl ⟨rfl, rfl⟩
            · rintro (⟨hpos, hq⟩ | ⟨_, h⟩)
              · cases hq
                congr 1
                rcases target with ⟨tp, ts⟩
                congr 1
                exact Fin.ext (by dsimp at hpos ⊢; omega)
              · cases h
          · simp only [hr, ↓reduceDIte]
            constructor
            · intro h; cases h
            · rintro (⟨hpos, _⟩ | ⟨_, h⟩)
              · have := target.pos.isLt; omega
              · cases h

/-- Convert any deterministic `Classical2FA (Fin n) α` into a computable `Det2DFA n α` with the
exact same transition behavior. -/
def classicalDetToDet2DFA {n : ℕ} {α : Type} (A : Classical2FA (Fin n) α) (_hDet : A.IsDet) :
    Det2DFA n α where
  start := A.start
  accept := A.accept
  step q s :=
    match firstFin n (fun q' => A.delta q s q' .left) with
    | some q' => some (q', .left)
    | none =>
        match firstFin n (fun q' => A.delta q s q' .stay) with
        | some q' => some (q', .stay)
        | none =>
            (firstFin n (fun q' => A.delta q s q' .right)).map fun q' => (q', .right)
  validLeft q q' := by
    have hL : firstFin n (fun q'' => A.delta q .leftEnd q'' .left) = none := by
      rw [firstFin_eq_none_iff]; intro q''; exact A.validLeft q q''
    rw [hL]
    cases firstFin n (fun q'' => A.delta q .leftEnd q'' .stay) with
    | some _ => simp
    | none => cases firstFin n (fun q'' => A.delta q .leftEnd q'' .right) <;> simp
  validRight q q' := by
    have hR : firstFin n (fun q'' => A.delta q .rightEnd q'' .right) = none := by
      rw [firstFin_eq_none_iff]; intro q''; exact A.validRight q q''
    cases firstFin n (fun q'' => A.delta q .rightEnd q'' .left) with
    | some _ => simp
    | none =>
        cases firstFin n (fun q'' => A.delta q .rightEnd q'' .stay) with
        | some _ => simp
        | none => simp [hR]

/-- `classicalDetToDet2DFA A hDet` has the exact same `delta` relation as `A`. -/
theorem classicalDetToDet2DFA_delta {n : ℕ} {α : Type} (A : Classical2FA (Fin n) α)
    (hDet : A.IsDet) (q : Fin n) (s : TapeSym α) (q' : Fin n) (d : MoveDir) :
    (classicalDetToDet2DFA A hDet).toClassical2FA.delta q s q' d = A.delta q s q' d := by
  apply Bool.eq_iff_iff.mpr
  simp only [Det2DFA.toClassical2FA, Classical2FA.ofDet, decide_eq_true_eq]
  dsimp only [classicalDetToDet2DFA]
  constructor
  · intro h
    cases hL : firstFin n (fun r => A.delta q s r .left) with
    | some r =>
        rw [hL] at h; cases h
        exact ((firstFin_eq_some_iff n _ q').mp hL).1
    | none =>
        rw [hL] at h
        cases hS : firstFin n (fun r => A.delta q s r .stay) with
        | some r =>
            rw [hS] at h; cases h
            exact ((firstFin_eq_some_iff n _ q').mp hS).1
        | none =>
            rw [hS] at h
            cases hR : firstFin n (fun r => A.delta q s r .right) with
            | some r =>
                rw [hR] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                exact ((firstFin_eq_some_iff n _ r).mp hR).1
            | none => rw [hR] at h; cases h
  · intro hd
    cases d with
    | left =>
        have hL : firstFin n (fun r => A.delta q s r .left) = some q' := by
          rw [firstFin_eq_some_iff]
          exact ⟨hd, fun r hr => by rw [(hDet q s q' .left r .left hd hr).1]⟩
        simp [hL]
    | stay =>
        have hL : firstFin n (fun r => A.delta q s r .left) = none := by
          rw [firstFin_eq_none_iff]; intro r
          cases hr : A.delta q s r .left with
          | false => rfl
          | true => exact absurd (hDet q s q' .stay r .left hd hr).2 (by simp)
        have hS : firstFin n (fun r => A.delta q s r .stay) = some q' := by
          rw [firstFin_eq_some_iff]
          exact ⟨hd, fun r hr => by rw [(hDet q s q' .stay r .stay hd hr).1]⟩
        simp [hL, hS]
    | right =>
        have hL : firstFin n (fun r => A.delta q s r .left) = none := by
          rw [firstFin_eq_none_iff]; intro r
          cases hr : A.delta q s r .left with
          | false => rfl
          | true => exact absurd (hDet q s q' .right r .left hd hr).2 (by simp)
        have hS : firstFin n (fun r => A.delta q s r .stay) = none := by
          rw [firstFin_eq_none_iff]; intro r
          cases hr : A.delta q s r .stay with
          | false => rfl
          | true => exact absurd (hDet q s q' .right r .stay hd hr).2 (by simp)
        have hR : firstFin n (fun r => A.delta q s r .right) = some q' := by
          rw [firstFin_eq_some_iff]
          exact ⟨hd, fun r hr => by rw [(hDet q s q' .right r .right hd hr).1]⟩
        simp [hL, hS, hR]

/-- `classicalDetToDet2DFA A hDet` accepts the exact same language as `A`. -/
theorem classicalDetToDet2DFA_accepts {n : ℕ} {α : Type} (A : Classical2FA (Fin n) α)
    (hDet : A.IsDet) (w : List α) :
    (classicalDetToDet2DFA A hDet).toClassical2FA.Accepts w ↔ A.Accepts w := by
  have hStep : ∀ c₁ c₂, (classicalDetToDet2DFA A hDet).toClassical2FA.Step w c₁ c₂ ↔ A.Step w c₁ c₂ := by
    intro c₁ c₂
    unfold Classical2FA.Step
    simp only [classicalDetToDet2DFA_delta]
  have hReach : ∀ c₁ c₂, (classicalDetToDet2DFA A hDet).toClassical2FA.Reach w c₁ c₂ ↔ A.Reach w c₁ c₂ := by
    intro c₁ c₂
    constructor
    · intro h
      induction h with
      | refl => exact .refl
      | tail _ hs ih => exact ih.tail ((hStep _ _).mp hs)
    · intro h
      induction h with
      | refl => exact .refl
      | tail _ hs ih => exact ih.tail ((hStep _ _).mpr hs)
  unfold Classical2FA.Accepts
  constructor
  · rintro ⟨q, h, hR, hAcc⟩
    exact ⟨q, h, (hReach _ _).mp hR, hAcc⟩
  · rintro ⟨q, h, hR, hAcc⟩
    exact ⟨q, h, (hReach _ _).mpr hR, hAcc⟩

/-- Constant `1`-state halting deterministic `2DFA` accepting either all words (`b = true`) or
no words (`b = false`). -/
def const1State2DFA (α : Type) (b : Bool) : Classical2FA (Fin 1) α :=
  Classical2FA.ofDet ⟨0, by omega⟩ (fun _ => b) (fun _ _ => none)
    (fun _ _ => by simp) (fun _ _ => by simp)

/-- `const1State2DFA` is deterministic, halts on every `w`, and accepts iff `b = true`. -/
theorem const1State2DFA_spec (α : Type) (b : Bool) (w : List α) :
    (const1State2DFA α b).IsDet ∧ (const1State2DFA α b).Halts w ∧
    ((const1State2DFA α b).Accepts w ↔ b = true) := by
  have hDet : (const1State2DFA α b).IsDet := Classical2FA.ofDet_isDet _ _ _ _ _
  have hNoStep : ∀ c c', ¬ (const1State2DFA α b).Step w c c' := by
    intro c c' hc'
    rw [const1State2DFA, Classical2FA.ofDet_step_iff] at hc'
    rcases hc' with ⟨d, hd, _⟩; cases hd
  refine ⟨hDet, ⟨(const1State2DFA α b).initCfg w, .refl, hNoStep _⟩, ?_⟩
  constructor
  · rintro ⟨q, h, hR, hAcc⟩
    exact hAcc
  · intro hb
    exact ⟨⟨0, by omega⟩, ⟨0, by omega⟩, .refl, hb⟩

end PNP.GI09PebbleTwoWayCore
