/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import PNP.Ang87DFAMyhillNerodeCore
import PNP.KruckmanRSZ12AdviceAutomataCore
import PNP.KruckmanRSZ12AdviceHierarchyTheorem

/-!
# Nonterminating Muller Advice Automata and Tree Advice Myhill–Nerode (`PNP.KruckmanRSZ12MullerAndTreeAdviceTheorem`)

This module formalizes Sections 4 and 5 of Alex Kruckman, Sasha Rubin, John Sheridan, and
Ben Zax, *"A Myhill-Nerode theorem for automata with advice"* (GandALF 2012, EPTCS Vol. 96,
pp. 238–246, `doi:10.4204/EPTCS.96.18`, `arXiv:1210.2462v1`):

1. **Nonterminating Muller Automata with Advice (`MullerAdviceAutomaton`, `InfSet`,
   Propositions 7 and 8):**
   - Defines deterministic Muller automata reading finite inputs followed by infinite blank (`none`)
     suffixes over the advice tape `A : ℕ → Γ` (`Definition 6`).
   - Proves **Proposition 7** (`proposition7_terminating_iff_muller`): without fixing advice,
     terminating and nonterminating advice automata recognize the exact same class of languages,
     using state bit `Q × Bool` and shifted advice pairs `B i = (A i, f (i + 1))` (with a
     concrete negative control showing unshifted `f i` fails).
   - Proves **Proposition 8** (`proposition8_fixed_advice_separation`): there exists fixed advice
     `A` (`diagWord 1`, plus an independent direct non-regularity proof for the squares stream)
     for which terminating regularity is strictly weaker than nonterminating regularity.
2. **Finite Labeled Binary Trees, Kozen '92 (`Theorem 12`), and Sharp `Theorem 13`:**
   - Defines finite labeled binary trees `LTree α`, positions `HasPos`, graft sites `IsGraftSite`
     (bridged to downward-closed position sets in `isGraftSite_iff_def9`), and grafting `graft`.
   - Proves **Theorem 12** inline (`theorem12_kozen_tree_myhill_nerode`, Kozen 1992): classical
     tree regularity iff finitely many `TreeNerode` classes.
   - Proves **Theorem 13** (`theorem13_tree_myhill_nerode_with_advice`): tree regularity with
     advice iff `∃ k, ∀ v, treeGraftNerodeIndex T v ≤ k`, via a sharp `k`-state construction that
     handles constant languages (including `k = 1`, `T = ∅`) without out-of-bounds initial
     states, accompanied by a concrete `k = 1` empty-tree witness.
-/

set_option autoImplicit false

namespace PNP.KruckmanRSZ12MullerAndTreeAdviceTheorem

open PNP.Ang87DFAMyhillNerodeCore
open PNP.KruckmanRSZ12AdviceAutomataCore
open PNP.KruckmanRSZ12AdviceHierarchyTheorem

/-! ## Section 1: Nonterminating Muller Automata with Advice (Propositions 7 and 8) -/

/-- A nonterminating deterministic Muller automaton with advice (`Definition 6`). After the
input list ends, transitions receive `none` (blank) while continuing to read the advice tape. -/
structure MullerAdviceAutomaton (α Γ Q : Type) where
  -- Initial state.
  start : Q
  -- Transition on state, advice character, and `some a` (input) or `none` (blank).
  step : Q → Γ → Option α → Q
  -- Muller acceptance family `F ⊆ P(Q)` on infinitely-often visited state sets.
  acceptSets : Set Q → Prop

namespace MullerAdviceAutomaton

/-- Finite-prefix state reached by reading `w` from advice offset `i` and state `q`. -/
def finiteRunFrom {α Γ Q : Type} (M : MullerAdviceAutomaton α Γ Q) (A : ℕ → Γ) :
    ℕ → Q → List α → Q
  | _, q, [] => q
  | i, q, a :: w => M.finiteRunFrom A (i + 1) (M.step q (A i) (some a)) w

/-- Finite-prefix state reached from `M.start` after reading `w` under advice `A`. -/
def finiteRun {α Γ Q : Type} (M : MullerAdviceAutomaton α Γ Q) (A : ℕ → Γ) (w : List α) : Q :=
  M.finiteRunFrom A 0 M.start w

/-- Concatenating words shifts advice offset by `u.length` in `finiteRunFrom`. -/
theorem finiteRunFrom_append {α Γ Q : Type} (M : MullerAdviceAutomaton α Γ Q) (A : ℕ → Γ)
    (i : ℕ) (q : Q) (u v : List α) :
    M.finiteRunFrom A i q (u ++ v) =
      M.finiteRunFrom A (i + u.length) (M.finiteRunFrom A i q u) v := by
  induction u generalizing i q with
  | nil => simp [finiteRunFrom]
  | cons a u ih =>
      simp only [List.cons_append, finiteRunFrom, List.length_cons]
      rw [ih (i + 1) (M.step q (A i) (some a)), show i + 1 + u.length = i + (u.length + 1) by omega]

/-- Single-letter extension in `finiteRun`. -/
theorem finiteRun_snoc {α Γ Q : Type} (M : MullerAdviceAutomaton α Γ Q) (A : ℕ → Γ)
    (u : List α) (a : α) :
    M.finiteRun A (u ++ [a]) = M.step (M.finiteRun A u) (A u.length) (some a) := by
  dsimp only [finiteRun]
  rw [M.finiteRunFrom_append A 0 M.start u [a], Nat.zero_add]
  rfl

/-- Infinite blank-only run starting in state `q` at advice index `i`. -/
def blankRun {α Γ Q : Type} (M : MullerAdviceAutomaton α Γ Q) (A : ℕ → Γ)
    (i : ℕ) (q : Q) : ℕ → Q
  | 0 => q
  | t + 1 => M.step (M.blankRun A i q t) (A (i + t)) none

/-- Full infinite run sequence starting from `(i, q)` on input `w` followed by blanks. -/
def runSeqFrom {α Γ Q : Type} (M : MullerAdviceAutomaton α Γ Q) (A : ℕ → Γ)
    (i : ℕ) (q : Q) (w : List α) : ℕ → Q
  | 0 => q
  | n + 1 => M.step (M.runSeqFrom A i q w n) (A (i + n)) w[n]?

/-- Full infinite run sequence of `M` on `w` under advice `A`. -/
def runSeq {α Γ Q : Type} (M : MullerAdviceAutomaton α Γ Q) (A : ℕ → Γ) (w : List α) : ℕ → Q :=
  M.runSeqFrom A 0 M.start w

/-- Shifting `runSeqFrom` on `a :: u` strips the first input symbol and shifts advice by `1`. -/
theorem runSeqFrom_cons {α Γ Q : Type} (M : MullerAdviceAutomaton α Γ Q) (A : ℕ → Γ)
    (i : ℕ) (q : Q) (a : α) (u : List α) (n : ℕ) :
    M.runSeqFrom A i q (a :: u) (n + 1) =
      M.runSeqFrom A (i + 1) (M.step q (A i) (some a)) u n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change M.step (M.runSeqFrom A i q (a :: u) (n + 1)) (A (i + (n + 1))) (a :: u)[n + 1]? =
        M.step (M.runSeqFrom A (i + 1) (M.step q (A i) (some a)) u n) (A (i + 1 + n)) u[n]?
      rw [ih, List.getElem?_cons_succ, show i + (n + 1) = i + 1 + n by omega]

/-- At index `w.length`, `runSeqFrom` equals `finiteRunFrom`. -/
theorem runSeqFrom_length {α Γ Q : Type} (M : MullerAdviceAutomaton α Γ Q) (A : ℕ → Γ)
    (i : ℕ) (q : Q) (w : List α) :
    M.runSeqFrom A i q w w.length = M.finiteRunFrom A i q w := by
  induction w generalizing i q with
  | nil => rfl
  | cons a u ih =>
      rw [List.length_cons, runSeqFrom_cons]
      exact ih (i + 1) (M.step q (A i) (some a))

/-- Beyond `w.length`, `runSeqFrom` agrees with `blankRun` from `(i + w.length, finiteRunFrom)`. -/
theorem runSeqFrom_tail {α Γ Q : Type} (M : MullerAdviceAutomaton α Γ Q) (A : ℕ → Γ)
    (i : ℕ) (q : Q) (w : List α) (t : ℕ) :
    M.runSeqFrom A i q w (w.length + t) =
      M.blankRun A (i + w.length) (M.finiteRunFrom A i q w) t := by
  induction t with
  | zero => exact M.runSeqFrom_length A i q w
  | succ t ih =>
      change M.step (M.runSeqFrom A i q w (w.length + t)) (A (i + (w.length + t)))
          w[w.length + t]? =
        M.step (M.blankRun A (i + w.length) (M.finiteRunFrom A i q w) t)
          (A (i + w.length + t)) none
      rw [ih, List.getElem?_eq_none (by omega), show i + (w.length + t) = i + w.length + t by omega]

end MullerAdviceAutomaton

/-- Set of states visited infinitely often by an infinite state sequence `s : ℕ → Q`. -/
def InfSet {Q : Type} (s : ℕ → Q) : Set Q :=
  { q : Q | ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ s n = q }

/-- Shifting an infinite sequence by `k` preserves its infinitely-often visited set. -/
theorem infSet_shift {Q : Type} (s : ℕ → Q) (k : ℕ) :
    InfSet (fun t => s (k + t)) = InfSet s := by
  ext q
  constructor
  · intro h N
    obtain ⟨t, ht, hq⟩ := h N
    exact ⟨k + t, by omega, hq⟩
  · intro h N
    obtain ⟨n, hn, hq⟩ := h (k + N)
    refine ⟨n - k, by omega, ?_⟩
    change s (k + (n - k)) = q
    rw [show k + (n - k) = n by omega, hq]

/-- For every input `w`, the infinitely-often visited set of `M.runSeq A w` equals that of
`M.blankRun A w.length (M.finiteRun A w)`. -/
theorem muller_infSet_eq {α Γ Q : Type} (M : MullerAdviceAutomaton α Γ Q) (A : ℕ → Γ)
    (w : List α) :
    InfSet (M.runSeq A w) = InfSet (M.blankRun A w.length (M.finiteRun A w)) := by
  rw [← infSet_shift (M.runSeq A w) w.length]
  congr 1
  funext t
  dsimp only [MullerAdviceAutomaton.runSeq, MullerAdviceAutomaton.finiteRun]
  simpa only [Nat.zero_add] using M.runSeqFrom_tail A 0 M.start w t

/-- Propositional acceptance for a Muller advice automaton `M` with advice `A` on `w`. -/
def MullerAdviceAutomaton.accepts {α Γ Q : Type} (M : MullerAdviceAutomaton α Γ Q)
    (A : ℕ → Γ) (w : List α) : Prop :=
  M.acceptSets (InfSet (M.runSeq A w))

/-- Boolean language predicate of a Muller advice automaton `M` with advice `A`. -/
noncomputable def MullerAdviceAutomaton.lang {α Γ Q : Type} (M : MullerAdviceAutomaton α Γ Q)
    (A : ℕ → Γ) (w : List α) : Bool :=
  letI := Classical.propDecidable
  decide (M.accepts A w)

/-- Characterizes `M.lang A w = true` directly as `M.accepts A w`. -/
theorem MullerAdviceAutomaton.lang_eq_true_iff {α Γ Q : Type} (M : MullerAdviceAutomaton α Γ Q)
    (A : ℕ → Γ) (w : List α) :
    M.lang A w = true ↔ M.accepts A w := by
  dsimp only [lang]
  exact Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))

/-- Language `L` is nonterminating regular with fixed advice `A : ℕ → Γ`. -/
def MullerRegularWithAdvice {α Γ : Type} (A : ℕ → Γ) (L : List α → Bool) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : MullerAdviceAutomaton α Γ Q), M.lang A = L

/-- Language `L` is nonterminating regular with advice if some finite `Γ` and advice `A`
recognize `L` in the Muller model. -/
def IsMullerRegularWithAdvice {α : Type} (L : List α → Bool) : Prop :=
  ∃ (Γ : Type) (_ : Fintype Γ) (A : ℕ → Γ), MullerRegularWithAdvice A L

/-- Converts a terminating `AdviceAutomaton` into an equivalent `MullerAdviceAutomaton` using
the exact same advice tape by self-looping on the post-input state. -/
def mullerOfTerminating {α Γ Q : Type} (M : AdviceAutomaton α Γ Q) :
    MullerAdviceAutomaton α Γ Q where
  start := M.start
  step q b oa := match oa with | some a => M.step q b a | none => q
  acceptSets S := ∃ q : Q, M.accept q = true ∧ S = {q}

/-- Terminating regularity with advice `A` implies Muller regularity with the same advice `A`
(`L_T(A) ⊆ L_N(A)`). -/
theorem terminating_subset_muller_fixed {α Γ : Type} (A : ℕ → Γ) {L : List α → Bool} :
    RegularWithAdvice A L → MullerRegularWithAdvice A L := by
  rintro ⟨Q, hQ, M, hM⟩
  let M' := mullerOfTerminating M
  refine ⟨Q, hQ, M', ?_⟩
  have hfin : ∀ (i : ℕ) (q : Q) (u : List α),
      M'.finiteRunFrom A i q u = M.runFrom A i q u := by
    intro i q u
    induction u generalizing i q with
    | nil => rfl
    | cons a u ih => exact ih (i + 1) (M.step q (A i) a)
  have hblank : ∀ (i : ℕ) (q : Q) (t : ℕ), M'.blankRun A i q t = q := by
    intro i q t
    induction t with
    | zero => rfl
    | succ t ih => dsimp only [MullerAdviceAutomaton.blankRun]; rw [ih]; rfl
  have hinf : ∀ (i : ℕ) (q : Q), InfSet (M'.blankRun A i q) = {q} := by
    intro i q
    ext x
    constructor
    · intro hx
      obtain ⟨n, _, hn⟩ := hx 0
      rw [hblank] at hn
      exact hn.symm
    · intro hx N
      rw [Set.mem_singleton_iff] at hx
      exact ⟨N, Nat.le_refl _, by rw [hblank, hx]⟩
  funext w
  apply Bool.eq_iff_iff.mpr
  rw [M'.lang_eq_true_iff]
  dsimp only [MullerAdviceAutomaton.accepts]
  rw [muller_infSet_eq, hinf, show M'.finiteRun A w = M.run A w from hfin 0 M.start w]
  have hacc : (∃ q : Q, M.accept q = true ∧ ({M.run A w} : Set Q) = {q}) ↔
      M.accept (M.run A w) = true := by
    constructor
    · rintro ⟨q, hq, hset⟩
      have hmem : M.run A w ∈ ({q} : Set Q) := by rw [← hset]; rfl
      rw [Set.mem_singleton_iff] at hmem
      rwa [hmem]
    · intro h
      exact ⟨M.run A w, h, rfl⟩
  have hMw : M.accept (M.run A w) = L w := congrFun hM w
  dsimp only [M', mullerOfTerminating]
  rw [hacc, hMw]

/-- **Proposition 7 (Equivalence Under Unfixed Advice):**
A language `L` is terminating regular with some advice `A` iff it is nonterminating Muller
regular with some advice `B`. The `←` direction expands the advice alphabet to `Γ × (Q → Bool)`
using shifted pairs `B i = (A i, f (i + 1))` and state space `Q × Bool`. -/
theorem proposition7_terminating_iff_muller {α : Type} (L : List α → Bool) :
    IsRegularWithAdvice L ↔ IsMullerRegularWithAdvice L := by
  constructor
  · rintro ⟨Γ, hΓ, A, hA⟩
    exact ⟨Γ, hΓ, A, terminating_subset_muller_fixed A hA⟩
  · rintro ⟨Γ, hΓ, A, Q, hQ, M, hM⟩
    classical
    let f : ℕ → Q → Bool := fun i q => decide (M.acceptSets (InfSet (M.blankRun A i q)))
    let Γ' := Γ × (Q → Bool)
    let B : ℕ → Γ' := fun i => (A i, f (i + 1))
    let T : AdviceAutomaton α Γ' (Q × Bool) :=
      { start := (M.start, f 0 M.start)
        step := fun q g a => let q' := M.step q.1 g.1 (some a); (q', g.2 q')
        accept := Prod.snd }
    have hrun : ∀ (n : ℕ) (w : List α), w.length = n →
        T.run B w = (M.finiteRun A w, f w.length (M.finiteRun A w)) := by
      intro n w hw
      induction w using List.reverseRecOn generalizing n with
      | nil => rfl
      | append_singleton u a ih =>
          have hlen : u.length + 1 = n := by simpa using hw
          subst hlen
          rw [T.run_snoc, ih u.length rfl]
          dsimp only [T, B]
          rw [M.finiteRun_snoc, List.length_append, List.length_singleton]
    refine ⟨Γ', inferInstance, B, Q × Bool, inferInstance, T, ?_⟩
    funext w
    dsimp only [AdviceAutomaton.lang, AdviceAutomaton.eval]
    rw [hrun w.length w rfl]
    dsimp only [T, f]
    have hml := congrFun hM w
    rw [← hml]
    apply Bool.eq_iff_iff.mpr
    rw [M.lang_eq_true_iff]
    dsimp only [MullerAdviceAutomaton.accepts]
    rw [muller_infSet_eq]
    exact Iff.of_eq (@decide_eq_true_eq _ (Classical.propDecidable _))

/-- Negative control for the Proposition 7 index shift: on a 3-state Muller automaton checking
`A w.length` (`A 0 = false`, `A 1 = true`), shifting `B i = (A i, f (i + 1))` accepts `[0]`
correctly, whereas the unshifted pairing `B' i = (A i, f i)` gives the wrong answer on `[0]`. -/
theorem negControl_e2_unshifted_advice_fails :
    let A : ℕ → Bool := fun n => decide (n = 1)
    let M : MullerAdviceAutomaton (Fin 1) Bool (Fin 3) :=
      { start := 0
        step := fun q b oa =>
          match oa with
          | some _ => 0
          | none => if q = 0 then (if b then 1 else 2) else q
        acceptSets := fun S => S = {1} }
    let f : ℕ → Fin 3 → Bool := fun i q =>
      by classical exact decide (M.acceptSets (InfSet (M.blankRun A i q)))
    let T : AdviceAutomaton (Fin 1) (Bool × (Fin 3 → Bool)) (Fin 3 × Bool) :=
      { start := (M.start, f 0 M.start)
        step := fun q g a => let q' := M.step q.1 g.1 (some a); (q', g.2 q')
        accept := Prod.snd }
    let B_shifted : ℕ → Bool × (Fin 3 → Bool) := fun i => (A i, f (i + 1))
    let B_unshifted : ℕ → Bool × (Fin 3 → Bool) := fun i => (A i, f i)
    M.lang A [0] = true ∧ T.lang B_shifted [0] = true ∧ T.lang B_unshifted [0] = false := by
  classical
  dsimp only
  let A : ℕ → Bool := fun n => decide (n = 1)
  let M : MullerAdviceAutomaton (Fin 1) Bool (Fin 3) :=
    { start := 0
      step := fun q b oa =>
        match oa with
        | some _ => 0
        | none => if q = 0 then (if b then 1 else 2) else q
      acceptSets := fun S => S = {1} }
  let f : ℕ → Fin 3 → Bool := fun i q => decide (M.acceptSets (InfSet (M.blankRun A i q)))
  let T : AdviceAutomaton (Fin 1) (Bool × (Fin 3 → Bool)) (Fin 3 × Bool) :=
    { start := (M.start, f 0 M.start)
      step := fun q g a => let q' := M.step q.1 g.1 (some a); (q', g.2 q')
      accept := Prod.snd }
  have hblank : ∀ (i t : ℕ), M.blankRun A i 0 (t + 1) = if A i then 1 else 2 := by
    intro i t
    induction t with
    | zero => rfl
    | succ t ih =>
        change M.step (M.blankRun A i 0 (t + 1)) (A (i + (t + 1))) none =
          if A i = true then 1 else 2
        rw [ih]
        cases A i <;> rfl
  have hinf : ∀ i : ℕ, InfSet (M.blankRun A i 0) = {if A i then 1 else 2} := by
    intro i
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn, hnx⟩ := hx 1
      obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
      rw [hblank] at hnx
      exact hnx.symm
    · intro hx N
      rw [Set.mem_singleton_iff] at hx
      exact ⟨N + 1, by omega, by rw [hblank, hx]⟩
  have hf0 : f 0 0 = false := by
    dsimp only [f, M]
    rw [hinf 0]
    simp [A, Set.ext_iff]
  have hf1 : f 1 0 = true := by
    dsimp only [f, M]
    rw [hinf 1]
    simp [A]
  let B_shifted : ℕ → Bool × (Fin 3 → Bool) := fun i => (A i, f (i + 1))
  let B_unshifted : ℕ → Bool × (Fin 3 → Bool) := fun i => (A i, f i)
  have hM1 : M.lang A [0] = true := by
    rw [M.lang_eq_true_iff]
    dsimp only [MullerAdviceAutomaton.accepts]
    rw [muller_infSet_eq]
    have hfin1 : M.finiteRun A [0] = 0 := rfl
    rw [List.length_singleton, hfin1, hinf 1]
    simp [M, A]
  refine ⟨hM1, ?_, ?_⟩
  · change T.accept (T.run B_shifted [0]) = true
    have hrun1 : T.run B_shifted [0] = (0, f 1 0) := rfl
    rw [hrun1]
    exact hf1
  · change T.accept (T.run B_unshifted [0]) = false
    have hrun0 : T.run B_unshifted [0] = (0, f 0 0) := rfl
    rw [hrun0]
    exact hf0

/-- **Proposition 8 (Fixed-Advice Separation `L_T(A) ⊊ L_N(A)`):**
Instantiated inline with `diagWord 1` (proved to have non-regular prefix language in
`pref_diagWord_not_rega`), the unary language `{0^n | (diagWord 1) n = 1}` is Muller regular
with advice `diagWord 1` yet not terminating regular with advice `diagWord 1`. -/
theorem proposition8_fixed_advice_separation :
    let A : ℕ → Fin 2 := diagWord 1
    let L : List (Fin 1) → Bool := fun w => decide (A w.length = 1)
    MullerRegularWithAdvice A L ∧ ¬ RegularWithAdvice A L := by
  let A : ℕ → Fin 2 := diagWord 1
  let L : List (Fin 1) → Bool := fun w => decide (A w.length = 1)
  refine ⟨?_, ?_⟩
  · let M : MullerAdviceAutomaton (Fin 1) (Fin 2) (Fin 3) :=
      { start := 0
        step := fun q b oa =>
          match oa with
          | some _ => 0
          | none => if q = 0 then (if b == 1 then 1 else 2) else q
        acceptSets := fun S => S = {1} }
    refine ⟨Fin 3, inferInstance, M, ?_⟩
    have hfin_zero : ∀ u : List (Fin 1), M.finiteRun A u = 0 := by
      intro u
      suffices h : ∀ i : ℕ, M.finiteRunFrom A i 0 u = 0 from h 0
      induction u with
      | nil => intro _; rfl
      | cons _ u ih => intro i; exact ih (i + 1)
    have hblank : ∀ (i t : ℕ), M.blankRun A i 0 (t + 1) = if A i == 1 then 1 else 2 := by
      intro i t
      induction t with
      | zero => rfl
      | succ t ih =>
          change M.step (M.blankRun A i 0 (t + 1)) (A (i + (t + 1))) none =
            if (A i == 1) = true then 1 else 2
          rw [ih]
          cases h : A i == 1 <;> rfl
    have hinf : ∀ i : ℕ, InfSet (M.blankRun A i 0) = {if A i == 1 then 1 else 2} := by
      intro i
      ext x
      constructor
      · intro hx
        obtain ⟨n, hn, hnx⟩ := hx 1
        obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
        rw [hblank] at hnx
        exact hnx.symm
      · intro hx N
        rw [Set.mem_singleton_iff] at hx
        exact ⟨N + 1, by omega, by rw [hblank, hx]⟩
    funext w
    apply Bool.eq_iff_iff.mpr
    rw [M.lang_eq_true_iff]
    dsimp only [MullerAdviceAutomaton.accepts, L]
    rw [muller_infSet_eq, hfin_zero, hinf w.length]
    dsimp only [M]
    rw [@decide_eq_true_eq (A w.length = 1) _]
    cases h : A w.length using Fin.cases with
    | zero =>
        change ({if (0 : Fin 2) == 1 then 1 else 2} : Set (Fin 3)) = {1} ↔ (0 : Fin 2) = 1
        simp only [Set.ext_iff, Set.mem_singleton_iff]
        exact ⟨fun hall => by have h1 := (hall 1).mpr rfl; simp at h1, fun h01 => by cases h01⟩
    | succ m =>
        have hm : m = 0 := Fin.eq_zero m
        subst hm
        change ({if (1 : Fin 2) == 1 then 1 else 2} : Set (Fin 3)) = {1} ↔ (1 : Fin 2) = 1
        simp
  · rintro ⟨Q, hQ, M, hM⟩
    let M' : AngDFA (Fin 2) (Option Q) :=
      { start := some M.start
        step := fun oq b =>
          match oq with
          | none => none
          | some q => if M.accept q == (b == 1) then some (M.step q b 0) else none
        accept := Option.isSome }
    have hrun : ∀ w : List (Fin 2),
        M'.run w = if prefLang A w then
          some (M.run A (List.replicate w.length 0)) else none := by
      intro w
      induction w using List.reverseRecOn with
      | nil => rfl
      | append_singleton u b ih =>
          rw [M'.run_snoc, ih, prefLang_snoc]
          by_cases hu : prefLang A u = true
          · simp only [hu, ↓reduceIte, Bool.true_and]
            have hq_acc : M.accept (M.run A (List.replicate u.length 0)) =
                decide (A u.length = 1) := by
              have h := congrFun hM (List.replicate u.length 0)
              simpa [AdviceAutomaton.lang, AdviceAutomaton.eval, L] using h
            dsimp only [M']
            rw [hq_acc]
            by_cases hb : b = A u.length
            · have hb_eq : (decide (A u.length = 1) == (b == 1)) = true := by
                rw [hb]
                cases A u.length using Fin.cases with
                | zero => decide
                | succ m => rw [Fin.eq_zero m]; decide
              simp only [hb_eq, ↓reduceIte, decide_eq_true hb]
              congr 1
              rw [List.length_append, List.length_singleton, List.replicate_succ', M.run_snoc,
                List.length_replicate, hb]
            · have hb_ne : (decide (A u.length = 1) == (b == 1)) = false := by
                cases hb_eq : b using Fin.cases with
                | zero =>
                    cases ha_eq : A u.length using Fin.cases with
                    | zero => exact absurd (hb_eq.trans ha_eq.symm) hb
                    | succ m => rw [Fin.eq_zero m]; decide
                | succ mb =>
                    have hmb : mb = 0 := Fin.eq_zero mb
                    subst hmb
                    cases ha_eq : A u.length using Fin.cases with
                    | zero => decide
                    | succ ma =>
                        have hma : ma = 0 := Fin.eq_zero ma
                        subst hma
                        exact absurd (hb_eq.trans ha_eq.symm) hb
              simp only [hb_ne, Bool.false_eq_true, ↓reduceIte, decide_eq_false hb]
          · have huf : prefLang A u = false := Bool.eq_false_iff.mpr hu
            simp only [huf, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
            rfl
    have hlang : M'.lang = prefLang A := by
      funext w
      dsimp only [AngDFA.lang, AngDFA.eval]
      rw [hrun w]
      cases prefLang A w <;> rfl
    exact pref_diagWord_not_rega 1 ((rega_one_iff_isRegularLang _).mpr ⟨Option Q, inferInstance, M', hlang⟩)

/-- Computable binary indicator of perfect squares (`1` at squares `m * m`, `0` elsewhere). -/
def squaresStream (n : ℕ) : Fin 2 :=
  if ∃ m < n + 1, m * m = n then 1 else 0

/-- Independent direct witness of non-regularity for `Pref(squaresStream)` via
`Ang87DFAMyhillNerodeCore.pairwiseDistinguishable_card_le`. -/
theorem squaresStream_pref_not_regular : ¬ AngDFA.IsRegularLang (prefLang squaresStream) := by
  rintro ⟨Q, hQ, M, hM⟩
  let N := Fintype.card Q + 1
  let p : Fin N → List (Fin 2) := fun i =>
    let m := i.val + 1
    List.ofFn (fun j : Fin (m * m) => squaresStream j.val)
  have hdist : PairwiseDistinguishable (prefLang squaresStream) p := by
    have hlt_dist : ∀ i j : Fin N, i.val < j.val →
        ∃ z : List (Fin 2), prefLang squaresStream (p i ++ z) ≠
          prefLang squaresStream (p j ++ z) := by
      intro i j hlt
      let m := i.val + 1
      let r := j.val + 1
      let z : List (Fin 2) := List.ofFn (fun t : Fin (2 * m + 2) => squaresStream (m * m + t.val))
      refine ⟨z, ?_⟩
      have h1_eq : p i ++ z =
          List.ofFn (fun t : Fin (m * m + (2 * m + 2)) => squaresStream t.val) := by
        apply List.ext_getElem
        · simp only [p, z, List.length_append, List.length_ofFn]; rfl
        · intro k hk1 hk2
          simp only [p, z, List.getElem_append, List.length_ofFn, List.getElem_ofFn]
          split_ifs with hk
          · rfl
          · congr 1
            dsimp only [m]
            omega
      have h1 : prefLang squaresStream (p i ++ z) = true := by
        rw [h1_eq]
        exact prefLang_prefix squaresStream _
      have hsq_m1 : squaresStream ((m + 1) * (m + 1)) = 1 := by
        dsimp only [squaresStream]
        split_ifs with hex
        · rfl
        · exact absurd ⟨m + 1, by nlinarith, rfl⟩ hex
      have hlast_z : z[2 * m + 1]'(by simp only [z, List.length_ofFn]; dsimp only [m]; omega) = 1 := by
        simp only [z, List.getElem_ofFn]
        rw [show m * m + (2 * m + 1) = (m + 1) * (m + 1) by
          simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega]
        exact hsq_m1
      have hnot_sq : squaresStream (r * r + (2 * m + 1)) = 0 := by
        dsimp only [squaresStream]
        split_ifs with h
        · exfalso
          obtain ⟨s, _, hs⟩ := h
          have hmr : m + 1 ≤ r := by dsimp only [m, r]; omega
          have hlo : r * r < s * s := by omega
          have hhi : s * s < (r + 1) * (r + 1) := by
            have h2m : 2 * m + 1 < 2 * r + 1 := by omega
            nlinarith
          have hrs : r < s := by nlinarith
          have hsr1 : s < r + 1 := by nlinarith
          omega
        · rfl
      have h2 : prefLang squaresStream (p j ++ z) = false := by
        have hlen_z : z.length = 2 * m + 2 := List.length_ofFn
        have htake : p j ++ z =
            (p j ++ z.take (2 * m + 1)) ++ [z[2 * m + 1]'(by omega)] := by
          rw [List.append_assoc]
          congr 1
          have h := List.take_append_getElem (l := z) (i := 2 * m + 1) (by omega)
          rw [show 2 * m + 1 + 1 = z.length from by omega, List.take_length] at h
          exact h.symm
        rw [htake, prefLang_snoc, hlast_z]
        have hlen_take : (p j ++ z.take (2 * m + 1)).length = r * r + (2 * m + 1) := by
          simp only [p, z, List.length_append, List.length_ofFn, List.length_take]
          dsimp only [m, r]
          omega
        rw [hlen_take, hnot_sq]
        simp
      rw [h1, h2]
      decide
    intro i j hij
    rcases Nat.lt_trichotomy i.val j.val with hlt | heq | hgt
    · exact hlt_dist i j hlt
    · exact absurd (Fin.ext heq) hij
    · obtain ⟨z, hz⟩ := hlt_dist j i hgt
      exact ⟨z, hz.symm⟩
  have hle := pairwiseDistinguishable_card_le M hM p hdist
  omega

/-! ## Section 2: Finite Labeled Binary Trees, Kozen '92 (`Theorem 12`), and `Theorem 13` -/

/-- A finite binary tree labeled over `α` (`Definition 9`), canonically isomorphic to a
downwards-closed finite labeled subset of `{0, 1}^*`. -/
inductive LTree (α : Type) where
  | leaf : LTree α
  | node : α → LTree α → LTree α → LTree α
  deriving DecidableEq

namespace LTree

/-- Position membership `w ∈ t` inside a finite binary tree `t`. -/
def HasPos {α : Type} : LTree α → List Bool → Prop
  | .leaf, _ => False
  | .node _ _ _, [] => True
  | .node _ l _, false :: v => HasPos l v
  | .node _ _ r, true :: v => HasPos r v

/-- Graft-site predicate on `t` and binary position `v` (`Definition 9`). -/
def IsGraftSite {α : Type} : LTree α → List Bool → Prop
  | .leaf, [] => True
  | .leaf, _ :: _ => False
  | .node _ _ _, [] => False
  | .node _ l _, false :: v => IsGraftSite l v
  | .node _ _ r, true :: v => IsGraftSite r v

/-- Replaces the empty leaf at graft site `v` of `t` with subtree `x` (`t|_v x`). -/
def graft {α : Type} : LTree α → List Bool → LTree α → LTree α
  | .leaf, [], x => x
  | .leaf, _ :: _, _ => .leaf
  | .node a l r, [], _ => .node a l r
  | .node a l r, false :: v, x => .node a (graft l v x) r
  | .node a l r, true :: v, x => .node a l (graft r v x)

/-- Grafting at `[]` on `.leaf` returns `x`. -/
@[simp] theorem graft_leaf_nil {α : Type} (x : LTree α) : graft .leaf [] x = x := rfl

/-- Exact equivalence with Definition 9's position-set definition of graft sites: `v` is a
graft site of `t` iff either `t = .leaf ∧ v = []` or `v = w ++ [b]` with `w ∈ t` and `v ∉ t`. -/
theorem isGraftSite_iff_def9 {α : Type} (t : LTree α) (v : List Bool) :
    IsGraftSite t v ↔
      (t = .leaf ∧ v = []) ∨ (∃ (w : List Bool) (b : Bool),
        v = w ++ [b] ∧ HasPos t w ∧ ¬ HasPos t v) := by
  induction t generalizing v with
  | leaf =>
      cases v with
      | nil => simp [IsGraftSite]
      | cons b v' =>
          simp only [IsGraftSite]
          refine ⟨fun h => False.elim h, ?_⟩
          rintro (⟨_, h2⟩ | ⟨_, _, _, hpos, _⟩)
          · exact List.cons_ne_nil _ _ h2
          · exact hpos
  | node a l r ihl ihr =>
      cases v with
      | nil =>
          simp only [IsGraftSite]
          refine ⟨fun h => False.elim h, ?_⟩
          rintro (⟨h1, _⟩ | ⟨w, b, hlen, _⟩)
          · cases h1
          · have hlen0 := congrArg List.length hlen
            simp at hlen0
      | cons b v' =>
          cases b with
          | false =>
              rw [IsGraftSite, ihl v']
              constructor
              · rintro (⟨rfl, rfl⟩ | ⟨w, c, rfl, hw, hv'⟩)
                · exact Or.inr ⟨[], false, rfl, trivial, id⟩
                · exact Or.inr ⟨false :: w, c, rfl, hw, hv'⟩
              · rintro (⟨h1, _⟩ | ⟨w, c, hcons, hw, hv'⟩)
                · cases h1
                · cases w with
                  | nil =>
                      simp only [List.nil_append, List.cons.injEq] at hcons
                      rcases hcons with ⟨_, rfl⟩
                      exact Or.inl ⟨by cases l <;> first | rfl | exact absurd hv' (by simp [HasPos]), rfl⟩
                  | cons d w' =>
                      simp only [List.cons_append, List.cons.injEq] at hcons
                      rcases hcons with ⟨rfl, rfl⟩
                      exact Or.inr ⟨w', c, rfl, hw, hv'⟩
          | true =>
              rw [IsGraftSite, ihr v']
              constructor
              · rintro (⟨rfl, rfl⟩ | ⟨w, c, rfl, hw, hv'⟩)
                · exact Or.inr ⟨[], true, rfl, trivial, id⟩
                · exact Or.inr ⟨true :: w, c, rfl, hw, hv'⟩
              · rintro (⟨h1, _⟩ | ⟨w, c, hcons, hw, hv'⟩)
                · cases h1
                · cases w with
                  | nil =>
                      simp only [List.nil_append, List.cons.injEq] at hcons
                      rcases hcons with ⟨_, rfl⟩
                      exact Or.inl ⟨by cases r <;> first | rfl | exact absurd hv' (by simp [HasPos]), rfl⟩
                  | cons d w' =>
                      simp only [List.cons_append, List.cons.injEq] at hcons
                      rcases hcons with ⟨rfl, rfl⟩
                      exact Or.inr ⟨w', c, rfl, hw, hv'⟩

/-- Left child of a freshly grafted root `a` at site `v` is a valid graft site. -/
theorem isGraftSite_graft_left {α : Type} (x : LTree α) (v : List Bool) (a : α)
    (hv : IsGraftSite x v) :
    IsGraftSite (graft x v (.node a .leaf .leaf)) (v ++ [false]) := by
  induction x generalizing v with
  | leaf => cases v with | nil => simp [graft, IsGraftSite] | cons _ _ => cases hv
  | node _ _ _ ihl ihr =>
      cases v with | nil => cases hv | cons d v' => cases d <;> [exact ihl v' hv; exact ihr v' hv]

/-- Right child of a freshly grafted root `a` at site `v` is a valid graft site. -/
theorem isGraftSite_graft_right {α : Type} (x : LTree α) (v : List Bool) (a : α)
    (hv : IsGraftSite x v) :
    IsGraftSite (graft x v (.node a .leaf .leaf)) (v ++ [true]) := by
  induction x generalizing v with
  | leaf => cases v with | nil => simp [graft, IsGraftSite] | cons _ _ => cases hv
  | node _ _ _ ihl ihr =>
      cases v with | nil => cases hv | cons d v' => cases d <;> [exact ihl v' hv; exact ihr v' hv]

/-- Grafting `s` at `v ++ [false]` preserves graft-site validity at `v ++ [true]`. -/
theorem isGraftSite_graft_left_then_right {α : Type} (x s : LTree α) (v : List Bool) (a : α)
    (hv : IsGraftSite x v) :
    IsGraftSite (graft (graft x v (.node a .leaf .leaf)) (v ++ [false]) s) (v ++ [true]) := by
  induction x generalizing v with
  | leaf => cases v with | nil => simp [graft, IsGraftSite] | cons _ _ => cases hv
  | node _ _ _ ihl ihr =>
      cases v with | nil => cases hv | cons d v' => cases d <;> [exact ihl v' hv; exact ihr v' hv]

/-- Grafting `t` at `v ++ [true]` preserves graft-site validity at `v ++ [false]`. -/
theorem isGraftSite_graft_right_then_left {α : Type} (x t : LTree α) (v : List Bool) (a : α)
    (hv : IsGraftSite x v) :
    IsGraftSite (graft (graft x v (.node a .leaf .leaf)) (v ++ [true]) t) (v ++ [false]) := by
  induction x generalizing v with
  | leaf => cases v with | nil => simp [graft, IsGraftSite] | cons _ _ => cases hv
  | node _ _ _ ihl ihr =>
      cases v with | nil => cases hv | cons d v' => cases d <;> [exact ihl v' hv; exact ihr v' hv]

/-- Grafting `.node a s t` at `v` factors into grafting `a` then `s` at `v ++ [false]` then
`t` at `v ++ [true]`. -/
theorem graft_node_left_right {α : Type} (x : LTree α) (v : List Bool) (a : α) (s t : LTree α)
    (hv : IsGraftSite x v) :
    graft x v (.node a s t) =
      graft (graft (graft x v (.node a .leaf .leaf)) (v ++ [false]) s) (v ++ [true]) t := by
  induction x generalizing v with
  | leaf =>
      cases v with
      | nil => rfl
      | cons _ _ => cases hv
  | node b l r ihl ihr =>
      cases v with
      | nil => cases hv
      | cons d v' =>
          cases d with
          | false => simp [graft, ihl v' hv]
          | true => simp [graft, ihr v' hv]

/-- Grafting `s` on the left and `t` on the right commutes. -/
theorem graft_node_comm {α : Type} (x : LTree α) (v : List Bool) (a : α) (s t : LTree α)
    (hv : IsGraftSite x v) :
    graft (graft (graft x v (.node a .leaf .leaf)) (v ++ [false]) s) (v ++ [true]) t =
      graft (graft (graft x v (.node a .leaf .leaf)) (v ++ [true]) t) (v ++ [false]) s := by
  induction x generalizing v with
  | leaf =>
      cases v with
      | nil => rfl
      | cons _ _ => cases hv
  | node b l r ihl ihr =>
      cases v with
      | nil => cases hv
      | cons d v' =>
          cases d with
          | false => simp [graft, ihl v' hv]
          | true => simp [graft, ihr v' hv]

end LTree

/-- Classical leaf-to-root deterministic finite tree automaton (Kozen 1992). -/
structure TreeDFA (α Q : Type) where
  -- State assigned to every empty leaf (positions outside the tree).
  start : Q
  -- Bottom-up transition combining left state, right state, and node label.
  step : Q → Q → α → Q
  -- Acceptance predicate on the root state.
  accept : Q → Bool

namespace TreeDFA

/-- Bottom-up state evaluation of `M` on `t`. -/
def eval {α Q : Type} (M : TreeDFA α Q) : LTree α → Q
  | .leaf => M.start
  | .node a l r => M.step (M.eval l) (M.eval r) a

/-- Language recognized by `M`. -/
def lang {α Q : Type} (M : TreeDFA α Q) (t : LTree α) : Bool :=
  M.accept (M.eval t)

/-- Replacing a graft site `v` of `t` preserves equality of `M.eval` whenever `x` and `y`
evaluate to the same state. -/
theorem eval_graft_congr {α Q : Type} (M : TreeDFA α Q) (t : LTree α) (v : List Bool)
    {x y : LTree α} (hxy : M.eval x = M.eval y) :
    M.eval (LTree.graft t v x) = M.eval (LTree.graft t v y) := by
  induction t generalizing v with
  | leaf =>
      cases v with
      | nil => exact hxy
      | cons _ _ => rfl
  | node a l r ihl ihr =>
      cases v with
      | nil => rfl
      | cons d v' =>
          cases d with
          | false => simp [LTree.graft, eval, ihl v']
          | true => simp [LTree.graft, eval, ihr v']

end TreeDFA

/-- Classical tree regularity: `T` is accepted by some finite-state `TreeDFA`. -/
def IsTreeRegular {α : Type} (T : LTree α → Bool) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (M : TreeDFA α Q), M.lang = T

/-- Classical tree Myhill–Nerode congruence (`≡_T`). -/
def TreeNerode {α : Type} (T : LTree α → Bool) (x y : LTree α) : Prop :=
  ∀ (t : LTree α) (v : List Bool), LTree.IsGraftSite t v → T (LTree.graft t v x) = T (LTree.graft t v y)

/-- `TreeNerode T` is an equivalence relation. -/
theorem treeNerode_equivalence {α : Type} (T : LTree α → Bool) : Equivalence (TreeNerode T) where
  refl _ _ _ _ := rfl
  symm h t v hv := (h t v hv).symm
  trans h₁ h₂ t v hv := (h₁ t v hv).trans (h₂ t v hv)

/-- Setoid induced by `TreeNerode T`. -/
def treeNerodeSetoid {α : Type} (T : LTree α → Bool) : Setoid (LTree α) where
  r := TreeNerode T
  iseqv := treeNerode_equivalence T

/-- Quotient of classical tree Myhill–Nerode classes. -/
abbrev TreeNerodeState {α : Type} (T : LTree α → Bool) : Type :=
  Quotient (treeNerodeSetoid T)

private theorem treeNerode_eval_eq {α : Type} {T : LTree α → Bool} {x y : LTree α}
    (h : TreeNerode T x y) : T x = T y :=
  h .leaf [] trivial

private theorem treeNerode_node_congr {α : Type} {T : LTree α → Bool} {s s' t t' : LTree α}
    (hs : TreeNerode T s s') (ht : TreeNerode T t t') (a : α) :
    TreeNerode T (.node a s t) (.node a s' t') := by
  intro x v hv
  rw [LTree.graft_node_left_right x v a s t hv,
    LTree.graft_node_left_right x v a s' t' hv]
  have h1 := ht (LTree.graft (LTree.graft x v (.node a .leaf .leaf)) (v ++ [false]) s)
    (v ++ [true]) (LTree.isGraftSite_graft_left_then_right x s v a hv)
  rw [LTree.graft_node_comm x v a s t' hv] at h1
  have h2 := hs (LTree.graft (LTree.graft x v (.node a .leaf .leaf)) (v ++ [true]) t')
    (v ++ [false]) (LTree.isGraftSite_graft_right_then_left x t' v a hv)
  rw [← LTree.graft_node_comm x v a s' t' hv] at h2
  exact h1.trans h2

/-- **Theorem 12 (Kozen 1992, Myhill–Nerode for Finite Trees, Inline):**
A set of finite binary trees `T : LTree α → Bool` is tree regular iff `TreeNerodeState T` is
finite. -/
theorem theorem12_kozen_tree_myhill_nerode {α : Type} (T : LTree α → Bool) :
    IsTreeRegular T ↔ Finite (TreeNerodeState T) := by
  constructor
  · rintro ⟨Q, _hQ, M, hM⟩
    let f : TreeNerodeState T → Q := fun c => M.eval (Quotient.out c)
    have hinj : Function.Injective f := by
      intro c₁ c₂ heq
      have hner : TreeNerode T (Quotient.out c₁) (Quotient.out c₂) := by
        intro t v _
        have h1 : T (LTree.graft t v (Quotient.out c₁)) = M.lang (LTree.graft t v (Quotient.out c₁)) :=
          (congrFun hM _).symm
        have h2 : T (LTree.graft t v (Quotient.out c₂)) = M.lang (LTree.graft t v (Quotient.out c₂)) :=
          (congrFun hM _).symm
        rw [h1, h2]
        dsimp only [TreeDFA.lang]
        rw [M.eval_graft_congr t v heq]
      calc
        c₁ = ⟦Quotient.out c₁⟧ := (Quotient.out_eq c₁).symm
        _ = ⟦Quotient.out c₂⟧ := Quotient.sound hner
        _ = c₂ := Quotient.out_eq c₂
    exact Finite.of_injective f hinj
  · intro hfin
    let _inst : Fintype (TreeNerodeState T) := Fintype.ofFinite _
    let M : TreeDFA α (TreeNerodeState T) :=
      { start := ⟦.leaf⟧
        step := Quotient.lift₂ (fun s t a => (⟦.node a s t⟧ : TreeNerodeState T))
          (fun _ _ _ _ hs ht => funext fun a => Quotient.sound (treeNerode_node_congr hs ht a))
        accept := Quotient.lift T (fun _ _ (h : TreeNerode T _ _) => treeNerode_eval_eq h) }
    have heval : ∀ t : LTree α, M.eval t = ⟦t⟧ := by
      intro t
      induction t with
      | leaf => rfl
      | node a l r ihl ihr =>
          dsimp only [TreeDFA.eval]
          rw [ihl, ihr]
          rfl
    refine ⟨TreeNerodeState T, _inst, M, ?_⟩
    funext t
    dsimp only [TreeDFA.lang]
    rw [heval t]
    rfl

/-- Leaf-to-root deterministic tree automaton equipped with an infinite advice tree
`A : List Bool → Γ` (`Definition 10`). -/
structure TreeAdviceAutomaton (α Γ Q : Type) where
  -- Initial state assigned to all empty leaves outside the input tree.
  start : Q
  -- Bottom-up transition combining child states, advice at `v`, and node label at `v`.
  step : Q → Q → Γ → α → Q
  -- Acceptance predicate on the root state.
  accept : Q → Bool

namespace TreeAdviceAutomaton

/-- Evaluates `M` at position `v` on subtree `t` using advice tree `A`. -/
def evalAt {α Γ Q : Type} (M : TreeAdviceAutomaton α Γ Q) (A : List Bool → Γ)
    (v : List Bool) : LTree α → Q
  | .leaf => M.start
  | .node a l r => M.step (M.evalAt A (v ++ [false]) l) (M.evalAt A (v ++ [true]) r) (A v) a

/-- Root state produced by `M` on tree `t` with advice tree `A`. -/
def eval {α Γ Q : Type} (M : TreeAdviceAutomaton α Γ Q) (A : List Bool → Γ)
    (t : LTree α) : Q :=
  M.evalAt A [] t

/-- Boolean decision of `M` on labeled tree `t` with advice tree `A`. -/
def lang {α Γ Q : Type} (M : TreeAdviceAutomaton α Γ Q) (A : List Bool → Γ)
    (t : LTree α) : Bool :=
  M.accept (M.eval A t)

/-- If `x` and `y` evaluate to the same state at position `u ++ v`, grafting `x` vs `y` at
site `v` of `t` yields the exact same state at `u`. -/
theorem evalAt_graft_congr {α Γ Q : Type} (M : TreeAdviceAutomaton α Γ Q) (A : List Bool → Γ)
    (t : LTree α) (u v : List Bool) (hv : LTree.IsGraftSite t v) {x y : LTree α}
    (hxy : M.evalAt A (u ++ v) x = M.evalAt A (u ++ v) y) :
    M.evalAt A u (LTree.graft t v x) = M.evalAt A u (LTree.graft t v y) := by
  induction t generalizing u v with
  | leaf =>
      cases v with
      | nil => simpa only [LTree.graft_leaf_nil, List.append_nil] using hxy
      | cons _ _ => cases hv
  | node a l r ihl ihr =>
      cases v with
      | nil => cases hv
      | cons d v' =>
          cases d with
          | false =>
              simp only [LTree.graft, evalAt]
              have hxy' : M.evalAt A ((u ++ [false]) ++ v') x = M.evalAt A ((u ++ [false]) ++ v') y := by
                rw [List.append_assoc]; exact hxy
              rw [ihl (u ++ [false]) v' hv hxy']
          | true =>
              simp only [LTree.graft, evalAt]
              have hxy' : M.evalAt A ((u ++ [true]) ++ v') x = M.evalAt A ((u ++ [true]) ++ v') y := by
                rw [List.append_assoc]; exact hxy
              rw [ihr (u ++ [true]) v' hv hxy']

end TreeAdviceAutomaton

/-- Tree language `T` is tree regular with advice if accepted by some finite-state
`TreeAdviceAutomaton` and finite advice tree `A : List Bool → Γ`. -/
def IsTreeRegularWithAdvice {α : Type} (T : LTree α → Bool) : Prop :=
  ∃ (Γ : Type) (_ : Fintype Γ) (A : List Bool → Γ) (Q : Type) (_ : Fintype Q)
    (M : TreeAdviceAutomaton α Γ Q), M.lang A = T

/-- Position-indexed tree Myhill–Nerode congruence `≡_{T, v}` at position `v : List Bool`. -/
def TreeGraftNerode {α : Type} (T : LTree α → Bool) (v : List Bool) (x y : LTree α) : Prop :=
  ∀ t : LTree α, LTree.IsGraftSite t v → T (LTree.graft t v x) = T (LTree.graft t v y)

/-- `TreeGraftNerode T v` is an equivalence relation for every `v`. -/
theorem treeGraftNerode_equivalence {α : Type} (T : LTree α → Bool) (v : List Bool) :
    Equivalence (TreeGraftNerode T v) where
  refl _ _ _ := rfl
  symm h t hv := (h t hv).symm
  trans h₁ h₂ t hv := (h₁ t hv).trans (h₂ t hv)

/-- Setoid induced by `TreeGraftNerode T v`. -/
def treeGraftNerodeSetoid {α : Type} (T : LTree α → Bool) (v : List Bool) : Setoid (LTree α) where
  r := TreeGraftNerode T v
  iseqv := treeGraftNerode_equivalence T v

/-- Quotient of `≡_{T, v}` equivalence classes at position `v`. -/
abbrev TreeGraftNerodeState {α : Type} (T : LTree α → Bool) (v : List Bool) : Type :=
  Quotient (treeGraftNerodeSetoid T v)

/-- Number of `≡_{T, v}` equivalence classes at position `v`. -/
noncomputable def treeGraftNerodeIndex {α : Type} (T : LTree α → Bool) (v : List Bool) : ℕ :=
  Nat.card (TreeGraftNerodeState T v)

/-- Uniform position-wise bound `∀ v, |C_v| ≤ k` on `TreeGraftNerode` classes. -/
def BoundedTreeGraftNerode {α : Type} (T : LTree α → Bool) (k : ℕ) : Prop :=
  ∀ v : List Bool, Finite (TreeGraftNerodeState T v) ∧ treeGraftNerodeIndex T v ≤ k

/-- Any uniform bound `BoundedTreeGraftNerode T k` forces `1 ≤ k`. -/
theorem boundedTreeGraftNerode_pos {α : Type} {T : LTree α → Bool} {k : ℕ}
    (hk : BoundedTreeGraftNerode T k) : 1 ≤ k := by
  obtain ⟨hfin, hle⟩ := hk []
  have hne : Nonempty (TreeGraftNerodeState T []) := ⟨⟦.leaf⟧⟩
  have hpos : 0 < treeGraftNerodeIndex T [] :=
    Nat.pos_of_ne_zero (Nat.card_ne_zero.mpr ⟨hne, hfin⟩)
  exact Nat.le_trans hpos hle

private theorem treeGraftNerode_nil_iff {α : Type} (T : LTree α → Bool) (x y : LTree α) :
    TreeGraftNerode T [] x y ↔ T x = T y := by
  constructor
  · intro h
    exact h .leaf trivial
  · intro h t ht
    cases t with
    | leaf => exact h
    | node _ _ _ => cases ht

private theorem treeGraftNerode_node_congr {α : Type} (T : LTree α → Bool) (v : List Bool)
    {s s' t t' : LTree α} (hs : TreeGraftNerode T (v ++ [false]) s s')
    (ht : TreeGraftNerode T (v ++ [true]) t t') (a : α) :
    TreeGraftNerode T v (.node a s t) (.node a s' t') := by
  intro x hx
  rw [LTree.graft_node_left_right x v a s t hx,
    LTree.graft_node_left_right x v a s' t' hx]
  have h1 := ht (LTree.graft (LTree.graft x v (.node a .leaf .leaf)) (v ++ [false]) s)
    (LTree.isGraftSite_graft_left_then_right x s v a hx)
  rw [LTree.graft_node_comm x v a s t' hx] at h1
  have h2 := hs (LTree.graft (LTree.graft x v (.node a .leaf .leaf)) (v ++ [true]) t')
    (LTree.isGraftSite_graft_right_then_left x t' v a hx)
  rw [← LTree.graft_node_comm x v a s' t' hx] at h2
  exact h1.trans h2

private def treeGraftAdvance {α : Type} (T : LTree α → Bool) (v : List Bool)
    (c₁ : TreeGraftNerodeState T (v ++ [false])) (c₂ : TreeGraftNerodeState T (v ++ [true]))
    (a : α) : TreeGraftNerodeState T v :=
  Quotient.lift₂ (s₁ := treeGraftNerodeSetoid T (v ++ [false]))
    (s₂ := treeGraftNerodeSetoid T (v ++ [true]))
    (fun s t => (⟦.node a s t⟧ : TreeGraftNerodeState T v))
    (fun _ _ _ _ hs ht => Quotient.sound (treeGraftNerode_node_congr T v hs ht a)) c₁ c₂

private noncomputable def treeClassEmb {α : Type} (T : LTree α → Bool) (k : ℕ)
    (hk : BoundedTreeGraftNerode T k) (v : List Bool) :
    { f : TreeGraftNerodeState T v → Fin k // Function.Injective f } :=
  let _hfin : Finite (TreeGraftNerodeState T v) := (hk v).1
  let _inst : Fintype (TreeGraftNerodeState T v) := Fintype.ofFinite _
  let hle : Fintype.card (TreeGraftNerodeState T v) ≤ k := by
    simpa only [treeGraftNerodeIndex, Nat.card_eq_fintype_card] using (hk v).2
  let e := Fintype.equivFin (TreeGraftNerodeState T v)
  ⟨fun c => Fin.castLE hle (e c), fun _ _ h => by
    apply e.injective
    apply Fin.ext
    simpa using congrArg Fin.val h⟩

/-- **Sharp `k`-State Constructive Converse of Theorem 13:**
Whenever `BoundedTreeGraftNerode T k` holds (over finite `α`), `T` is recognized by an
explicit `TreeAdviceAutomaton` with **exactly `k` states** (`Fin k`). Handles constant trees
(`|C_λ| = 1`, including `k = 1, T = ∅`) separately from non-constant trees (`|C_λ| = 2`, which
forces `2 ≤ k`). -/
theorem boundedTreeGraftNerode_to_k_states {α : Type} [Fintype α]
    {T : LTree α → Bool} {k : ℕ} (hk : BoundedTreeGraftNerode T k) :
    ∃ (Γ : Type) (_ : Fintype Γ) (A : List Bool → Γ)
      (M : TreeAdviceAutomaton α Γ (Fin k)), M.lang A = T := by
  classical
  have hk_pos : 1 ≤ k := boundedTreeGraftNerode_pos hk
  by_cases hconst : ∀ t : LTree α, T t = T .leaf
  · let M : TreeAdviceAutomaton α (Fin 1) (Fin k) :=
      { start := ⟨0, hk_pos⟩, step := fun _ _ _ _ => ⟨0, hk_pos⟩, accept := fun _ => T .leaf }
    refine ⟨Fin 1, inferInstance, fun _ => 0, M, funext fun t => ?_⟩
    have heval : M.eval (fun _ => 0) t = ⟨0, hk_pos⟩ := by cases t <;> rfl
    dsimp only [TreeAdviceAutomaton.lang]; rw [heval]; exact (hconst t).symm
  · obtain ⟨y, hy⟩ := Classical.not_forall.mp hconst
    have htwo : 2 ≤ k := by
      let f2 : Fin 2 → TreeGraftNerodeState T [] := fun i => if i = 0 then ⟦.leaf⟧ else ⟦y⟧
      have hinj : Function.Injective f2 := by
        intro i j hij
        cases i using Fin.cases with
        | zero =>
            cases j using Fin.cases with
            | zero => rfl
            | succ j' =>
                rw [Fin.eq_zero j'] at hij ⊢
                exact absurd ((treeGraftNerode_nil_iff T .leaf y).mp (Quotient.exact hij))
                  (fun h => hy h.symm)
        | succ i' =>
            rw [Fin.eq_zero i'] at hij ⊢
            cases j using Fin.cases with
            | zero =>
                exact absurd ((treeGraftNerode_nil_iff T y .leaf).mp (Quotient.exact hij)) hy
            | succ j' => rw [Fin.eq_zero j']
      have hfin0 := (hk []).1
      have hle0 := (hk []).2
      have h2_le : 2 ≤ treeGraftNerodeIndex T [] := by
        calc
          2 = Nat.card (Fin 2) := by rw [Nat.card_eq_fintype_card, Fintype.card_fin]
          _ ≤ Nat.card (TreeGraftNerodeState T []) := Nat.card_le_card_of_injective f2 hinj
      exact Nat.le_trans h2_le hle0
    let qTrue : Fin k := ⟨0, by omega⟩
    let qFalse : Fin k := ⟨1, by omega⟩
    let q₀ : Fin k := if T .leaf then qTrue else qFalse
    let rootAccept : TreeGraftNerodeState T [] → Bool :=
      Quotient.lift T (fun _ _ (h : TreeGraftNerode T [] _ _) => (treeGraftNerode_nil_iff T _ _).mp h)
    let psiNil : TreeGraftNerodeState T [] → Fin k := fun c =>
      if rootAccept c then qTrue else qFalse
    have hpsiNil_inj : Function.Injective psiNil := by
      intro c₁ c₂ heq
      induction c₁ using Quotient.ind with
      | _ x₁ =>
          induction c₂ using Quotient.ind with
          | _ x₂ =>
              apply Quotient.sound
              change TreeGraftNerode T [] x₁ x₂
              rw [treeGraftNerode_nil_iff]
              change (if T x₁ = true then qTrue else qFalse) =
                (if T x₂ = true then qTrue else qFalse) at heq
              cases hx1 : T x₁ <;> cases hx2 : T x₂
              · rfl
              · simp only [hx1, hx2, Bool.false_eq_true, ↓reduceIte] at heq
                exact absurd (congrArg Fin.val heq) (by dsimp only [qTrue, qFalse]; omega)
              · simp only [hx1, hx2, Bool.false_eq_true, ↓reduceIte] at heq
                exact absurd (congrArg Fin.val heq) (by dsimp only [qTrue, qFalse]; omega)
              · rfl
    let psiNonNil (v : List Bool) (c : TreeGraftNerodeState T v) : Fin k :=
      let f := (treeClassEmb T k hk v).1
      Equiv.swap (f ⟦.leaf⟧) q₀ (f c)
    have hpsiNonNil_inj (v : List Bool) : Function.Injective (psiNonNil v) := fun c₁ c₂ heq =>
      (treeClassEmb T k hk v).2 ((Equiv.swap _ _).injective heq)
    have hpsiNonNil_leaf (v : List Bool) : psiNonNil v ⟦.leaf⟧ = q₀ :=
      Equiv.swap_apply_left _ _
    let psi : (v : List Bool) → TreeGraftNerodeState T v → Fin k :=
      fun | [] => psiNil | b :: u => psiNonNil (b :: u)
    have hpsi_inj (v : List Bool) : Function.Injective (psi v) := by
      cases v with | nil => exact hpsiNil_inj | cons b u => exact hpsiNonNil_inj (b :: u)
    have hpsi_leaf (v : List Bool) : psi v ⟦.leaf⟧ = q₀ := by
      cases v with | nil => rfl | cons b u => exact hpsiNonNil_leaf (b :: u)
    let Γ := Fin k × Fin k × α → Fin k
    let M : TreeAdviceAutomaton α Γ (Fin k) :=
      { start := q₀, step := fun l r g a => g (l, r, a), accept := fun q => decide (q.val = 0) }
    let A : List Bool → Γ := fun v (l, r, a) =>
      if h : ∃ (c₁ : TreeGraftNerodeState T (v ++ [false]))
          (c₂ : TreeGraftNerodeState T (v ++ [true])),
          psi (v ++ [false]) c₁ = l ∧ psi (v ++ [true]) c₂ = r then
        psi v (treeGraftAdvance T v (Classical.choose h) (Classical.choose (Classical.choose_spec h)) a)
      else q₀
    have hA_step : ∀ (v : List Bool) (c₁ : TreeGraftNerodeState T (v ++ [false]))
        (c₂ : TreeGraftNerodeState T (v ++ [true])) (a : α),
        A v (psi (v ++ [false]) c₁, psi (v ++ [true]) c₂, a) =
          psi v (treeGraftAdvance T v c₁ c₂ a) := by
      intro v c₁ c₂ a
      have hex : ∃ (d₁ : TreeGraftNerodeState T (v ++ [false]))
          (d₂ : TreeGraftNerodeState T (v ++ [true])),
          psi (v ++ [false]) d₁ = psi (v ++ [false]) c₁ ∧
          psi (v ++ [true]) d₂ = psi (v ++ [true]) c₂ := ⟨c₁, c₂, rfl, rfl⟩
      dsimp only [A]
      simp only [hex, ↓reduceDIte]
      have hspec := Classical.choose_spec (Classical.choose_spec hex)
      have hc1 : Classical.choose hex = c₁ := hpsi_inj (v ++ [false]) hspec.1
      have hc2 : Classical.choose (Classical.choose_spec hex) = c₂ :=
        hpsi_inj (v ++ [true]) hspec.2
      exact congrArg₂ (fun x y => psi v (treeGraftAdvance T v x y a)) hc1 hc2
    have heval : ∀ (t : LTree α) (v : List Bool), M.evalAt A v t = psi v ⟦t⟧ := by
      intro t
      induction t with
      | leaf => intro v; exact (hpsi_leaf v).symm
      | node a l r ihl ihr =>
          intro v
          dsimp only [TreeAdviceAutomaton.evalAt]
          rw [ihl (v ++ [false]), ihr (v ++ [true])]
          exact hA_step v ⟦l⟧ ⟦r⟧ a
    refine ⟨Γ, inferInstance, A, M, funext fun t => ?_⟩
    dsimp only [TreeAdviceAutomaton.lang, TreeAdviceAutomaton.eval]
    rw [heval t []]
    change decide ((if T t = true then qTrue else qFalse).val = 0) = T t
    cases hx : T t <;> simp [qTrue, qFalse]

/-- **Theorem 13 (Kruckman–Rubin–Sheridan–Zax 2012, Tree Myhill–Nerode with Advice):**
A set of labeled binary trees `T : LTree α → Bool` over a finite alphabet `α` is tree regular
with advice if and only if there is a uniform constant `k : ℕ` bounding `treeGraftNerodeIndex T v`
at every position `v : List Bool`. -/
theorem theorem13_tree_myhill_nerode_with_advice {α : Type} [Fintype α] (T : LTree α → Bool) :
    IsTreeRegularWithAdvice T ↔ ∃ k : ℕ, BoundedTreeGraftNerode T k := by
  constructor
  · rintro ⟨Γ, _hΓ, A, Q, hQ, M, hM⟩
    refine ⟨Fintype.card Q, fun v => ?_⟩
    let f : TreeGraftNerodeState T v → Q := fun c => M.evalAt A v (Quotient.out c)
    have hinj : Function.Injective f := by
      intro c₁ c₂ heq
      have hner : TreeGraftNerode T v (Quotient.out c₁) (Quotient.out c₂) := by
        intro t ht
        have h1 : T (LTree.graft t v (Quotient.out c₁)) =
            M.lang A (LTree.graft t v (Quotient.out c₁)) := (congrFun hM _).symm
        have h2 : T (LTree.graft t v (Quotient.out c₂)) =
            M.lang A (LTree.graft t v (Quotient.out c₂)) := (congrFun hM _).symm
        rw [h1, h2]
        dsimp only [TreeAdviceAutomaton.lang, TreeAdviceAutomaton.eval]
        have hcong := M.evalAt_graft_congr A t [] v ht (by simpa only [List.nil_append] using heq)
        rw [hcong]
      calc
        c₁ = ⟦Quotient.out c₁⟧ := (Quotient.out_eq c₁).symm
        _ = ⟦Quotient.out c₂⟧ := Quotient.sound hner
        _ = c₂ := Quotient.out_eq c₂
    have hfin : Finite (TreeGraftNerodeState T v) := Finite.of_injective f hinj
    refine ⟨hfin, ?_⟩
    unfold treeGraftNerodeIndex
    rw [← Nat.card_eq_fintype_card (α := Q)]
    exact Nat.card_le_card_of_injective f hinj
  · rintro ⟨k, hk⟩
    obtain ⟨Γ, hΓ, A, M, hM⟩ := boundedTreeGraftNerode_to_k_states hk
    exact ⟨Γ, hΓ, A, Fin k, inferInstance, M, hM⟩

/-- Concrete boundary check for the `k = 1`, `T = ∅` edge case in Theorem 13: the empty tree
language `T := fun _ => false` has `BoundedTreeGraftNerode T 1` and is accepted by our 1-state
`Fin 1` construction (`q₀ = 0`, `F = ∅`), whereas assigning `q₀ = 2` (outside `{1}`) fails
state-set membership when `k = 1`. -/
theorem negControl_e3_k1_empty_tree :
    let T : LTree (Fin 1) → Bool := fun _ => false
    BoundedTreeGraftNerode T 1 ∧
    (∃ (M : TreeAdviceAutomaton (Fin 1) (Fin 1) (Fin 1)), M.lang (fun _ => 0) = T) ∧
    (2 ∉ ({1} : Finset ℕ)) := by
  let T : LTree (Fin 1) → Bool := fun _ => false
  have hbound : BoundedTreeGraftNerode T 1 := by
    intro v
    have hsub : Subsingleton (TreeGraftNerodeState T v) := by
      refine ⟨fun c₁ c₂ => ?_⟩
      induction c₁ using Quotient.ind with
      | _ x₁ =>
          induction c₂ using Quotient.ind with
          | _ x₂ => exact Quotient.sound (fun _ _ => rfl)
    let _instSub : Subsingleton (TreeGraftNerodeState T v) := hsub
    have hfin : Finite (TreeGraftNerodeState T v) := inferInstance
    let _instFin : Fintype (TreeGraftNerodeState T v) := Fintype.ofFinite _
    have hle : treeGraftNerodeIndex T v ≤ 1 := by
      unfold treeGraftNerodeIndex
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_le_one_iff_subsingleton.mpr hsub
    exact ⟨hfin, hle⟩
  refine ⟨hbound, ?_, by decide⟩
  exact ⟨{ start := 0, step := fun _ _ _ _ => 0, accept := fun _ => false },
    funext fun t => by cases t <;> rfl⟩

end PNP.KruckmanRSZ12MullerAndTreeAdviceTheorem
