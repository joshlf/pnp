/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.AlmagorDS25JumpingAutomataCore
import PNP.RS59FiniteAutomataCore
import PNP.RS59DecisionAndSeparationTheorem

/-!
# Repaired Quantitative JFA-to-NFA Compilers and `Univ-k-Bnd` PSPACE Reductions

This module formalizes the four quantitative jumping-automaton-to-NFA compilation theorems
from Almagor, Dafni, and Salgado (*Quantitative Semantics for Jumping Automata*, *LMCS*
21(4:31), 2025), along with the corrected constructions, disproofs of raw literal flaws,
decidable `Univ-k-Bnd` / `Univ-Param-Bnd` procedures via Rabin–Scott determinization, and
polynomial-time `PSPACE`-hardness reductions from NFA universality:

1. **Repaired `absWindowNFA` (Lemma 4.5, Theorem 4.6):**
   Sliding-window NFA (`k = 0` specialized to `A`, `k ≥ 1` on `2k + 1` slots over
   `Option α × Bool`) plus formal disproofs of raw literal `Q'_0` emptiness and update clashes.
2. **Repaired `revTurnNFA` (Lemma 5.4, Theorem 5.9):**
   Clamps odd reversal budgets `k` to `2 * (k / 2)` (`|Q|^(2(k/2)+1)` states) and refutes
   the literal odd-`k` construction on `k = 1` and `k = 3`.
3. **Repaired `hamParikhNFA` (Lemma 6.3):**
   Nondeterministic `A.step q τ q' = true` transitions with bounded symbol-balance vectors
   (`|Q| · (k + 1) · (2k + 1)^|α|` states).
4. **Repaired `maxFrontierNFA` (Lemmas 7.3, 7.4, 7.21):**
   Crossing bound `#×(a, m) ≤ 2k + 1`, refutations of `Obs 7.23` (`t ≤ k - 1`) and raw
   `Def 7.19`, and cut-frontier NFA compilation (`poly(|Q|)` for fixed `k`).
5. **Decidability and `PSPACE` Reductions (Lemma 4.8, Theorems 5.5 and 6.5):**
   Executable `Univ-k-Bnd` decision procedures via `RS59NFA.subsetDFA` + `decideDFAEquiv`,
   and exact `NFA` universality reductions over `Option α`, `Bool ⊕ α`, and `k = 0`.
-/

set_option autoImplicit false

namespace PNP.AlmagorDS25NFACompilationCore

open Classical
open PNP.RS59FiniteAutomataCore
open PNP.RS59DecisionAndSeparationTheorem
open PNP.AlmagorDS25JumpingAutomataCore

/-! ## Section 1: Indexed NFA Run Equivalence and Canonical Automata Helpers -/

/-- An indexed run `qs : Fin (v.length + 1) → Q` witnessing `A.accepts v`. -/
def IsNFARun {Q α : Type} (A : RS59NFA Q α) (v : List α) (qs : Fin (v.length + 1) → Q) : Prop :=
  A.start (qs 0) = true ∧
  (∀ i : Fin v.length, A.step (qs i.castSucc) v[i.val] (qs i.succ) = true) ∧
  A.accept (qs ⟨v.length, Nat.lt_succ_self v.length⟩) = true

/-- Indexed reachability characterization of `RS59NFA.reaches`. -/
theorem nfa_reaches_iff_path {Q α : Type} (A : RS59NFA Q α) (q q' : Q) (v : List α) :
    A.reaches q v q' ↔
      ∃ qs : Fin (v.length + 1) → Q,
        qs 0 = q ∧ qs ⟨v.length, Nat.lt_succ_self v.length⟩ = q' ∧
        (∀ i : Fin v.length, A.step (qs i.castSucc) v[i.val] (qs i.succ) = true) := by
  induction v generalizing q with
  | nil =>
      simp only [RS59NFA.reaches_nil, List.length_nil]
      constructor
      · intro h
        subst h
        exact ⟨fun _ => q, rfl, rfl, fun i => Fin.elim0 i⟩
      · rintro ⟨qs, h0, h1, _⟩
        exact h0.symm.trans h1
  | cons x xs ih =>
      simp only [RS59NFA.reaches_cons, List.length_cons]
      constructor
      · rintro ⟨q₁, hstep, hreach⟩
        obtain ⟨qs, hqs0, hqsl, hqsStep⟩ := (ih q₁).mp hreach
        refine ⟨Fin.cases q qs, rfl, by simpa using hqsl, ?_⟩
        intro i
        cases i using Fin.cases with
        | zero =>
            simp only [Fin.cases_succ, ← hqs0] at hstep ⊢
            exact hstep
        | succ j => simpa using hqsStep j
      · rintro ⟨qs, h0, hl, hstep⟩
        refine ⟨qs ⟨1, by omega⟩, ?_, ?_⟩
        · simpa [h0] using hstep ⟨0, Nat.zero_lt_succ _⟩
        · refine (ih _).mpr ⟨fun j => qs j.succ, rfl, by simpa using hl, ?_⟩
          intro j
          simpa using hstep j.succ

/-- Exact equivalence between `A.accepts v` and existence of an `IsNFARun A v qs`. -/
theorem nfa_accepts_iff_isNFARun {Q α : Type} (A : RS59NFA Q α) (v : List α) :
    A.accepts v ↔ ∃ qs : Fin (v.length + 1) → Q, IsNFARun A v qs := by
  unfold RS59NFA.accepts IsNFARun
  constructor
  · rintro ⟨q₀, q₁, hst, hreach, hacc⟩
    obtain ⟨qs, h0, hl, hstep⟩ := (nfa_reaches_iff_path A q₀ q₁ v).mp hreach
    refine ⟨qs, ?_, hstep, ?_⟩
    · rwa [h0]
    · rwa [hl]
  · rintro ⟨qs, hst, hstep, hacc⟩
    refine ⟨qs 0, qs ⟨v.length, Nat.lt_succ_self v.length⟩, hst, ?_, hacc⟩
    exact (nfa_reaches_iff_path A _ _ v).mpr ⟨qs, rfl, rfl, hstep⟩

/-- Canonical one-state universal `RS59DFA` over alphabet `α`. -/
def univDFA (α : Type) : RS59DFA Unit α where
  start := ()
  step := fun _ _ => ()
  accept := fun _ => true

/-- `univDFA α` accepts every word `w : List α`. -/
@[simp] theorem univDFA_accepts (α : Type) (w : List α) : (univDFA α).accepts w := by
  unfold RS59DFA.accepts RS59DFA.eval
  have hev : ∀ u : List α, (univDFA α).evalFrom () u = () := by
    intro u
    induction u with
    | nil => rfl
    | cons _ _ ih => simp [univDFA, ih]
  simp [univDFA]

/-- Canonical empty-language `RS59NFA` over state type `Q` and alphabet `α`. -/
def emptyNFA (Q α : Type) : RS59NFA Q α where
  start := fun _ => false
  step := fun _ _ _ => false
  accept := fun _ => false

/-- `emptyNFA Q α` rejects every word `w : List α`. -/
@[simp] theorem emptyNFA_not_accepts (Q α : Type) (w : List α) : ¬ (emptyNFA Q α).accepts w := by
  rintro ⟨q₀, _, hst, _, _⟩
  simp [emptyNFA] at hst

/-- A fixed three-state NFA over `Bool` accepting `{[false]}` used to refute odd-`k` reversal
constructions (`false` represents `a`, `true` represents `b`). -/
def oddKTrapNFA : RS59NFA (Fin 3) Bool where
  start := fun q => decide (q = 0)
  step := fun q c q' => (decide (q = 0) && decide (c = false) && decide (q' = 2)) ||
    (decide (q = 2) && decide (c = true) && decide (q' = 1))
  accept := fun q => decide (q = 2)

/-- `oddKTrapNFA` accepts `w` iff `w = [false]`. -/
theorem oddKTrapNFA_accepts_iff (w : List Bool) :
    oddKTrapNFA.accepts w ↔ w = [false] := by
  constructor
  · rintro ⟨q₀, q₁, hst, hreach, hacc⟩
    have hq0 : q₀ = 0 := by simpa [oddKTrapNFA] using hst
    have hq1 : q₁ = 2 := by simpa [oddKTrapNFA] using hacc
    subst hq0; subst hq1
    cases w with
    | nil => simp [RS59NFA.reaches_nil] at hreach
    | cons c cs =>
        simp only [RS59NFA.reaches_cons] at hreach
        obtain ⟨qmid, hstep, hrest⟩ := hreach
        have hc : c = false ∧ qmid = 2 := by
          rcases qmid with ⟨val, hlt⟩
          match val with
          | 0 | 1 => cases c <;> simp [oddKTrapNFA] at hstep
          | 2 => cases c <;> simp [oddKTrapNFA] at hstep ⊢
          | _ + 3 => omega
        rcases hc with ⟨rfl, rfl⟩
        cases cs with
        | nil => rfl
        | cons d ds =>
            simp only [RS59NFA.reaches_cons] at hrest
            obtain ⟨qmid2, hstep2, hrest2⟩ := hrest
            have hd : d = true ∧ qmid2 = 1 := by
              rcases qmid2 with ⟨val2, hlt2⟩
              match val2 with
              | 0 | 2 => cases d <;> simp [oddKTrapNFA] at hstep2
              | 1 => cases d <;> simp [oddKTrapNFA] at hstep2 ⊢
              | _ + 3 => omega
            rcases hd with ⟨rfl, rfl⟩
            cases ds with
            | nil => simp [RS59NFA.reaches_nil] at hrest2
            | cons e es =>
                simp only [RS59NFA.reaches_cons] at hrest2
                obtain ⟨q3, hstep3, _⟩ := hrest2
                rcases q3 with ⟨val3, hlt3⟩
                match val3 with
                | 0 | 1 | 2 => cases e <;> simp [oddKTrapNFA] at hstep3
                | _ + 3 => omega
  · rintro rfl
    refine ⟨0, 2, by simp [oddKTrapNFA], ?_, by simp [oddKTrapNFA]⟩
    simp [RS59NFA.reaches_cons, RS59NFA.reaches_nil, oddKTrapNFA]

/-! ## Section 2: Repaired `ABS` Sliding-Window NFA (`Lemma 4.5`, `Theorem 4.6`) -/

/-- State space of the repaired `abs` sliding-window NFA at budget `k`:
* `k = 0`: `Q` directly;
* `k ≥ 1` (`k = k' + 1`): current state `q`, accumulated jump cost `c ≤ k`, previous jumping-head
  relative offset `lastOff ∈ {0, ..., 2k}`, and `(2k + 1)`-cell window `(Option α × Bool)`. -/
def AbsState (Q α : Type) : ℕ → Type
  | 0 => Q
  | k' + 1 => Q × Fin (k' + 2) × Fin (2 * k' + 3) × (Fin (2 * k' + 3) → Option α × Bool)

-- Finite-type instance for `AbsState Q α k`.
noncomputable instance instFintypeAbsState {Q α : Type} [Fintype Q] [Fintype α] [DecidableEq α] (k : ℕ) :
    Fintype (AbsState Q α k) := by
  cases k with
  | zero => exact inferInstanceAs (Fintype Q)
  | succ k' =>
      exact inferInstanceAs
        (Fintype (Q × Fin (k' + 2) × Fin (2 * k' + 3) × (Fin (2 * k' + 3) → Option α × Bool)))

-- Decidable equality instance for `AbsState Q α k`.
noncomputable instance instDecidableEqAbsState {Q α : Type} [DecidableEq Q] [DecidableEq α] (k : ℕ) :
    DecidableEq (AbsState Q α k) := by
  cases k with
  | zero => exact inferInstanceAs (DecidableEq Q)
  | succ k' =>
      exact inferInstanceAs
        (DecidableEq (Q × Fin (k' + 2) × Fin (2 * k' + 3) × (Fin (2 * k' + 3) → Option α × Bool)))

/-- Window update for the `k' + 1` branch of `absWindowNFA`, given relative jump slot `j`,
guessed/verified symbol `τ`, current sequential symbol `σ`, and existing window `win`. -/
def absStepWindow {α : Type} {k' : ℕ}
    (win : Fin (2 * k' + 3) → Option α × Bool) (j : Fin (2 * k' + 3)) (σ τ : α) :
    Fin (2 * k' + 3) → Option α × Bool :=
  let k := k' + 1
  fun r =>
    if hr : r.val = 2 * k then (none, false)
    else
      let src : Fin (2 * k' + 3) := ⟨r.val + 1, by omega⟩
      if src = j then (some τ, true)
      else if src.val = k then (some σ, (win src).2)
      else win src

/-- Single-step transition relation for `absWindowNFA` (`k = k' + 1`) along `(j, τ)`. -/
def absStepPred {Q α : Type} {k' : ℕ} (A : RS59NFA Q α)
    (s : AbsState Q α (k' + 1)) (σ : α) (s' : AbsState Q α (k' + 1))
    (j : Fin (2 * k' + 3)) (τ : α) : Prop :=
  let k := k' + 1
  let (q, c, lastOff, win) := s
  let (q', c', lastOff', win') := s'
  (win j).2 = false ∧
  (if j.val < k then (win j).1 = some τ
   else if j.val = k then τ = σ
   else (win j).1 = none) ∧
  (j.val = k ∨
    match (win ⟨k, by omega⟩).1 with
    | none => (win ⟨k, by omega⟩).2 = false
    | some g => (win ⟨k, by omega⟩).2 = true ∧ g = σ) ∧
  A.step q τ q' = true ∧
  j.val + 1 ≠ lastOff.val ∧
  let sc := Int.natAbs ((j.val : ℤ) + 1 - (lastOff.val : ℤ)) - 1
  c'.val = c.val + sc ∧
  lastOff'.val = j.val ∧
  (if (⟨0, Nat.zero_lt_succ _⟩ : Fin (2 * k' + 3)) = j then True else (win 0).2 = true) ∧
  win' = absStepWindow win j σ τ

/-- Decidable transition function for `absWindowNFA` (`k = k' + 1`). -/
noncomputable def absStepBool {Q α : Type} {k' : ℕ} (A : RS59NFA Q α)
    (s : AbsState Q α (k' + 1)) (σ : α) (s' : AbsState Q α (k' + 1)) : Bool :=
  decide (∃ (j : Fin (2 * k' + 3)) (τ : α), absStepPred A s σ s' j τ)

/-- Repaired `abs` sliding-window `RS59NFA` (`Lemma 4.5` / `Theorem 4.6`). -/
noncomputable def absWindowNFA {Q α : Type} (A : RS59NFA Q α) :
    (k : ℕ) → RS59NFA (AbsState Q α k) α
  | 0 => A
  | k' + 1 =>
      let k := k' + 1
      { start := fun s =>
          decide (A.start s.1 = true ∧ s.2.1.val = 0 ∧ s.2.2.1.val = k ∧
            ∀ r : Fin (2 * k' + 3),
              s.2.2.2 r = if r.val < k then (none, true) else (none, false))
        step := absStepBool A
        accept := fun s =>
          decide (A.accept s.1 = true ∧
            s.2.1.val + (Int.natAbs ((k : ℤ) + 1 - (s.2.2.1.val : ℤ)) - 1) ≤ k ∧
            (∀ r : Fin (2 * k' + 3),
              if r.val < k then (s.2.2.2 r).2 = true else s.2.2.2 r = (none, false))) }

/-- Exact state-count formula for `absWindowNFA`. -/
theorem absWindowNFA_card {Q α : Type} [Fintype Q] [Fintype α] [DecidableEq α] (k : ℕ) :
    Fintype.card (AbsState Q α k) =
      match k with
      | 0 => Fintype.card Q
      | k' + 1 =>
          Fintype.card Q * (k' + 2) * (2 * k' + 3) *
            ((Fintype.card α + 1) * 2) ^ (2 * k' + 3) := by
  cases k with
  | zero => rfl
  | succ k' =>
      have hcard : Fintype.card (AbsState Q α (k' + 1)) =
          Fintype.card (Q × Fin (k' + 2) × Fin (2 * k' + 3) ×
            (Fin (2 * k' + 3) → Option α × Bool)) :=
        Fintype.card_congr (Equiv.refl _)
      rw [hcard]
      simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_option, Fintype.card_bool]
      ac_rfl

private def absWindowAt {α : Type} (w : List α) (a : JumpSeq w.length) (k' : ℕ) (i : ℕ)
    (r : Fin (2 * k' + 3)) : Option α × Bool :=
  let k := k' + 1
  let p : ℤ := (i : ℤ) + (r.val : ℤ) - (k : ℤ)
  if p < 0 then (none, true)
  else
    let pn := p.toNat
    if hp : pn < w.length then
      let vis := decide (∃ t : Fin w.length, t.val < i ∧ (a.pos t).val = pn)
      if pn < i then (some w[pn], vis)
      else if vis then (some w[pn], true) else (none, false)
    else (none, false)

private theorem absWindowAt_zero {α : Type} (w : List α) (a : JumpSeq w.length) (k' : ℕ)
    (r : Fin (2 * k' + 3)) :
    absWindowAt w a k' 0 r = if r.val < k' + 1 then (none, true) else (none, false) := by
  unfold absWindowAt
  by_cases hr : r.val < k' + 1
  · have hp : ((0 : ℕ) : ℤ) + (r.val : ℤ) - ((k' + 1 : ℕ) : ℤ) < 0 := by omega
    simp only [hr, hp, ↓reduceIte]
  · have hp : ¬ ((0 : ℕ) : ℤ) + (r.val : ℤ) - ((k' + 1 : ℕ) : ℤ) < 0 := by omega
    simp only [hr, hp, ↓reduceIte]
    by_cases hlen : (((0 : ℕ) : ℤ) + (r.val : ℤ) - ((k' + 1 : ℕ) : ℤ)).toNat < w.length
    · have hpn0 : ¬ (((0 : ℕ) : ℤ) + (r.val : ℤ) - ((k' + 1 : ℕ) : ℤ)).toNat < 0 :=
        Nat.not_lt_zero _
      have hvis : ¬ ∃ t : Fin w.length, t.val < 0 ∧
          (a.pos t).val = (((0 : ℕ) : ℤ) + (r.val : ℤ) - ((k' + 1 : ℕ) : ℤ)).toNat := by
        simp
      simp only [hlen, ↓reduceDIte, hpn0, ↓reduceIte]
      rw [decide_eq_false hvis]
      rfl
    · simp only [hlen, ↓reduceDIte]

private theorem absWindowAt_length {α : Type} (w : List α) (a : JumpSeq w.length) (k' : ℕ)
    (r : Fin (2 * k' + 3)) :
    if r.val < k' + 1 then (absWindowAt w a k' w.length r).2 = true
    else absWindowAt w a k' w.length r = (none, false) := by
  unfold absWindowAt
  by_cases hr : r.val < k' + 1
  · simp only [hr, ↓reduceIte]
    by_cases hp : ((w.length : ℕ) : ℤ) + (r.val : ℤ) - ((k' + 1 : ℕ) : ℤ) < 0
    · simp only [hp, ↓reduceIte]
    · have hpn_lt : (((w.length : ℕ) : ℤ) + (r.val : ℤ) - ((k' + 1 : ℕ) : ℤ)).toNat < w.length := by
        omega
      simp only [hp, ↓reduceIte, hpn_lt, ↓reduceDIte]
      obtain ⟨t, ht⟩ := a.surj ⟨_, hpn_lt⟩
      exact decide_eq_true ⟨t, t.isLt, congrArg Fin.val ht⟩
  · simp only [hr, ↓reduceIte]
    have hp : ¬ ((w.length : ℕ) : ℤ) + (r.val : ℤ) - ((k' + 1 : ℕ) : ℤ) < 0 := by omega
    have hpn_ge : ¬ (((w.length : ℕ) : ℤ) + (r.val : ℤ) - ((k' + 1 : ℕ) : ℤ)).toNat < w.length := by
      omega
    simp only [hp, ↓reduceIte, hpn_ge, ↓reduceDIte]

private theorem absWindowAt_succ {α : Type} (w : List α) (a : JumpSeq w.length)
    {k' : ℕ} (hcost : jumpCostABS a ≤ k' + 1) (i : Fin w.length) :
    let k := k' + 1
    let jval : ℕ := (((a.pos i).val : ℤ) - (i.val : ℤ) + (k : ℤ)).toNat
    ∀ (hj : jval < 2 * k' + 3),
    absWindowAt w a k' (i.val + 1) =
      absStepWindow (absWindowAt w a k' i.val) ⟨jval, hj⟩ w[i.val] w[(a.pos i).val] := by
  intro k jval hj
  have hlag := lemma4_3_head_lag a i
  have hlag_k : Int.natAbs (((a.pos i).val : ℤ) - (i.val : ℤ)) ≤ k' + 1 := le_trans hlag hcost
  have hj_z : (jval : ℤ) = ((a.pos i).val : ℤ) - (i.val : ℤ) + ((k' + 1 : ℕ) : ℤ) := by
    dsimp only [jval, k]; omega
  funext r
  unfold absStepWindow absWindowAt
  dsimp only [k]
  by_cases hlast : r.val = 2 * (k' + 1)
  · simp only [hlast, ↓reduceDIte]
    have hp_nn :
        ¬ ((i.val + 1 : ℕ) : ℤ) + ((2 * (k' + 1) : ℕ) : ℤ) - ((k' + 1 : ℕ) : ℤ) < 0 := by omega
    have hpn_eq :
        (((i.val + 1 : ℕ) : ℤ) + ((2 * (k' + 1) : ℕ) : ℤ) - ((k' + 1 : ℕ) : ℤ)).toNat =
          i.val + 1 + (k' + 1) := by omega
    simp only [hp_nn, ↓reduceIte, hpn_eq]
    by_cases hlen : i.val + 1 + (k' + 1) < w.length
    · have hge_i : ¬ i.val + 1 + (k' + 1) < i.val + 1 := by omega
      have hvis : ¬ ∃ t : Fin w.length, t.val < i.val + 1 ∧ (a.pos t).val = i.val + 1 + (k' + 1) := by
        rintro ⟨t, hti, htp⟩
        have hlt := le_trans (lemma4_3_head_lag a t) hcost
        omega
      simp [hlen, hge_i, hvis]
    · simp only [hlen, ↓reduceDIte]
  · have hr_lt : r.val < 2 * (k' + 1) := by omega
    simp only [hlast, ↓reduceDIte]
    by_cases hsrc_j : (⟨r.val + 1, by omega⟩ : Fin (2 * k' + 3)) = ⟨jval, hj⟩
    · have hval : r.val + 1 = jval := congrArg Fin.val hsrc_j
      have hp_eq : ((i.val + 1 : ℕ) : ℤ) + (r.val : ℤ) - ((k' + 1 : ℕ) : ℤ) =
          ((a.pos i).val : ℤ) := by omega
      have hnn : ¬ ((a.pos i).val : ℤ) < 0 := by omega
      have hto : (((a.pos i).val : ℤ)).toNat = (a.pos i).val := Int.toNat_natCast _
      have hex : ∃ t : Fin w.length, t.val < i.val + 1 ∧ (a.pos t).val = (a.pos i).val :=
        ⟨i, Nat.lt_succ_self _, rfl⟩
      simp only [hsrc_j, ↓reduceIte]
      rw [hp_eq]
      simp only [hnn, ↓reduceIte, hto, (a.pos i).isLt, ↓reduceDIte, decide_eq_true hex]
      by_cases hpi : (a.pos i).val < i.val + 1 <;> simp only [hpi, ↓reduceIte]
    · simp only [hsrc_j, ↓reduceIte]
      by_cases hsrc_k : r.val + 1 = k' + 1
      · have hp_eq1 : ((i.val + 1 : ℕ) : ℤ) + (r.val : ℤ) - ((k' + 1 : ℕ) : ℤ) = (i.val : ℤ) := by
          omega
        have hp_eq2 : ((i.val : ℕ) : ℤ) + ((k' + 1 : ℕ) : ℤ) - ((k' + 1 : ℕ) : ℤ) = (i.val : ℤ) := by
          omega
        have hnn : ¬ (i.val : ℤ) < 0 := by omega
        have hto : ((i.val : ℤ)).toNat = i.val := Int.toNat_natCast _
        have hne_j : r.val + 1 ≠ jval := fun h => hsrc_j (Fin.ext (by dsimp only; exact h))
        have hvis_eq :
            (∃ t : Fin w.length, t.val < i.val + 1 ∧ (a.pos t).val = i.val) ↔
            (∃ t : Fin w.length, t.val < i.val ∧ (a.pos t).val = i.val) := by
          constructor
          · rintro ⟨t, ht, htp⟩
            have hne_i : t ≠ i := by rintro rfl; exact hne_j (by omega)
            exact ⟨t, by have := Fin.val_ne_of_ne hne_i; omega, htp⟩
          · rintro ⟨t, ht, htp⟩
            exact ⟨t, Nat.lt_trans ht (Nat.lt_succ_self _), htp⟩
        simp only [hsrc_k, ↓reduceIte]
        simp only [hp_eq1, hp_eq2, hnn, ↓reduceIte, hto, i.isLt, ↓reduceDIte, Nat.lt_succ_self,
          Nat.lt_irrefl]
        by_cases hvis : ∃ t : Fin w.length, t.val < i.val ∧ (a.pos t).val = i.val
        · have hvis1 : ∃ t : Fin w.length, t.val < i.val + 1 ∧ (a.pos t).val = i.val :=
            hvis_eq.mpr hvis
          simp only [decide_eq_true hvis, decide_eq_true hvis1, ↓reduceIte]
        · have hvis1 : ¬ ∃ t : Fin w.length, t.val < i.val + 1 ∧ (a.pos t).val = i.val :=
            fun h => hvis (hvis_eq.mp h)
          simp only [decide_eq_false hvis, decide_eq_false hvis1, Bool.false_eq_true, ↓reduceIte]
      · simp only [hsrc_k, ↓reduceIte]
        have hpos_eq :
            ((i.val + 1 : ℕ) : ℤ) + (r.val : ℤ) - ((k' + 1 : ℕ) : ℤ) =
            ((i.val : ℕ) : ℤ) + ((r.val + 1 : ℕ) : ℤ) - ((k' + 1 : ℕ) : ℤ) := by omega
        rw [hpos_eq]
        by_cases hp_nn : ((i.val : ℕ) : ℤ) + ((r.val + 1 : ℕ) : ℤ) - ((k' + 1 : ℕ) : ℤ) < 0
        · simp only [hp_nn, ↓reduceIte]
        · simp only [hp_nn, ↓reduceIte]
          have hpn_ne_a :
              (((i.val : ℕ) : ℤ) + ((r.val + 1 : ℕ) : ℤ) - ((k' + 1 : ℕ) : ℤ)).toNat ≠ (a.pos i).val := by
            intro heq
            apply hsrc_j
            apply Fin.ext
            dsimp only
            omega
          have hpn_ne_i :
              (((i.val : ℕ) : ℤ) + ((r.val + 1 : ℕ) : ℤ) - ((k' + 1 : ℕ) : ℤ)).toNat ≠ i.val := by
            omega
          have hvis_eq :
              (∃ t : Fin w.length, t.val < i.val + 1 ∧
                (a.pos t).val = (((i.val : ℕ) : ℤ) + ((r.val + 1 : ℕ) : ℤ) - ((k' + 1 : ℕ) : ℤ)).toNat) ↔
              (∃ t : Fin w.length, t.val < i.val ∧
                (a.pos t).val = (((i.val : ℕ) : ℤ) + ((r.val + 1 : ℕ) : ℤ) - ((k' + 1 : ℕ) : ℤ)).toNat) := by
            constructor
            · rintro ⟨t, ht, htp⟩
              have hne_i : t ≠ i := by rintro rfl; exact hpn_ne_a htp.symm
              exact ⟨t, by have := Fin.val_ne_of_ne hne_i; omega, htp⟩
            · rintro ⟨t, ht, htp⟩
              exact ⟨t, Nat.lt_trans ht (Nat.lt_succ_self _), htp⟩
          by_cases hlen : (((i.val : ℕ) : ℤ) + ((r.val + 1 : ℕ) : ℤ) - ((k' + 1 : ℕ) : ℤ)).toNat < w.length
          · simp only [hlen, ↓reduceDIte]
            by_cases hlt :
                (((i.val : ℕ) : ℤ) + ((r.val + 1 : ℕ) : ℤ) - ((k' + 1 : ℕ) : ℤ)).toNat < i.val
            · have hlt1 :
                  (((i.val : ℕ) : ℤ) + ((r.val + 1 : ℕ) : ℤ) - ((k' + 1 : ℕ) : ℤ)).toNat < i.val + 1 := by
                omega
              simp only [hlt, hlt1, ↓reduceIte, decide_eq_decide.mpr hvis_eq]
            · have hlt1 :
                  ¬ (((i.val : ℕ) : ℤ) + ((r.val + 1 : ℕ) : ℤ) - ((k' + 1 : ℕ) : ℤ)).toNat < i.val + 1 :=
                Nat.not_lt_of_ge (Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hpn_ne_i.symm))
              simp only [hlt, hlt1, ↓reduceIte, decide_eq_decide.mpr hvis_eq]
          · simp only [hlen, ↓reduceDIte]

private theorem absWindowNFA_complete {Q α : Type} (A : RS59NFA Q α)
    (k' : ℕ) (w : List α) (hacc : jfaAcceptsABS A (k' + 1) w) :
    (absWindowNFA A (k' + 1)).accepts w := by
  rcases hacc with ⟨a, hAw, hcost⟩
  obtain ⟨qs, hqs0, hqsStep, hqsAcc⟩ := (nfa_accepts_iff_isNFARun A (permWord w a)).mp hAw
  let costAt : ℕ → ℕ := fun i => natRangeSum (fun t => stepJumpCost (a.idx t) (a.idx (t + 1))) i
  have hcost_le : ∀ i ≤ w.length, costAt i ≤ k' + 1 := by
    intro i hi
    have hm : i ≤ w.length + 1 := by omega
    have hsplit : natRangeSum (fun t => stepJumpCost (a.idx t) (a.idx (t + 1))) (w.length + 1) =
        costAt i + natIcoSum i (w.length + 1) (fun t => stepJumpCost (a.idx t) (a.idx (t + 1))) := by
      calc
        natRangeSum (fun t => stepJumpCost (a.idx t) (a.idx (t + 1))) (w.length + 1)
            = natIcoSum 0 (w.length + 1) _ := (natIcoSum_zero _ _).symm
        _ = natIcoSum 0 i _ + natIcoSum i (w.length + 1) _ :=
              natIcoSum_split (Nat.zero_le i) hm _
        _ = costAt i + natIcoSum i (w.length + 1) _ := by rw [natIcoSum_zero]
    unfold jumpCostABS at hcost
    omega
  have hlast_bound : ∀ i : Fin (w.length + 1),
      Int.natAbs ((a.idx i.val : ℤ) - (i.val : ℤ)) ≤ k' + 1 := by
    intro i
    cases hi : i.val with
    | zero => simp [JumpSeq.idx_zero]
    | succ i' =>
        have hi'_lt : i' < w.length := by have := i.isLt; omega
        have hlag := lemma4_3_head_lag a ⟨i', hi'_lt⟩
        have hsucc : a.idx (i' + 1) = (a.pos ⟨i', hi'_lt⟩).val + 1 := a.idx_succ_fin ⟨i', hi'_lt⟩
        rw [hsucc]
        have hsub : (((a.pos ⟨i', hi'_lt⟩).val + 1 : ℕ) : ℤ) - ((i' + 1 : ℕ) : ℤ) =
            ((a.pos ⟨i', hi'_lt⟩).val : ℤ) - (i' : ℤ) := by omega
        rw [hsub]
        exact le_trans hlag hcost
  let lastOffAt : Fin (w.length + 1) → Fin (2 * k' + 3) := fun i =>
    ⟨((a.idx i.val : ℤ) - (i.val : ℤ) + ((k' + 1 : ℕ) : ℤ)).toNat, by
      have hb := hlast_bound i
      omega⟩
  let st : Fin (w.length + 1) → AbsState Q α (k' + 1) := fun i =>
    (qs ⟨i.val, by rw [permWord_length]; exact i.isLt⟩,
     ⟨costAt i.val, by have := hcost_le i.val (by omega); omega⟩,
     lastOffAt i,
     absWindowAt w a k' i.val)
  refine (nfa_accepts_iff_isNFARun (absWindowNFA A (k' + 1)) w).mpr ⟨st, ?_, ?_, ?_⟩
  · simp only [absWindowNFA, decide_eq_true_eq]
    refine ⟨hqs0, rfl, ?_, fun r => absWindowAt_zero w a k' r⟩
    simp only [st, lastOffAt, Fin.val_zero, JumpSeq.idx_zero]
    omega
  · intro i
    simp only [absWindowNFA, absStepBool, decide_eq_true_eq]
    have hlag := lemma4_3_head_lag a i
    have hlag_k : Int.natAbs (((a.pos i).val : ℤ) - (i.val : ℤ)) ≤ k' + 1 := le_trans hlag hcost
    let jval : ℕ := (((a.pos i).val : ℤ) - (i.val : ℤ) + ((k' + 1 : ℕ) : ℤ)).toNat
    have hj : jval < 2 * k' + 3 := by omega
    refine ⟨⟨jval, hj⟩, w[(a.pos i).val], ?_⟩
    dsimp only [absStepPred, st]
    simp only [Fin.val_castSucc, Fin.val_succ]
    have hj_z : (jval : ℤ) = ((a.pos i).val : ℤ) - (i.val : ℤ) + ((k' + 1 : ℕ) : ℤ) := by omega
    have hlo_z : ((lastOffAt i.castSucc).val : ℤ) =
        (a.idx i.val : ℤ) - (i.val : ℤ) + ((k' + 1 : ℕ) : ℤ) := by
      have hb := hlast_bound i.castSucc
      dsimp only [lastOffAt, Fin.val_castSucc] at hb ⊢
      omega
    have hno : ¬ ∃ t : Fin w.length, t.val < i.val ∧ (a.pos t).val = (a.pos i).val := by
      rintro ⟨t, ht, htp⟩
      have heq := a.inj (Fin.ext htp)
      subst heq
      omega
    have hnot_vis : (absWindowAt w a k' i.val ⟨jval, hj⟩).2 = false := by
      unfold absWindowAt; dsimp only
      have hp_eq : ((i.val : ℕ) : ℤ) + (jval : ℤ) - ((k' + 1 : ℕ) : ℤ) = ((a.pos i).val : ℤ) := by
        omega
      have hnn : ¬ ((a.pos i).val : ℤ) < 0 := by omega
      have hto : (((a.pos i).val : ℤ)).toNat = (a.pos i).val := Int.toNat_natCast _
      simp only [hp_eq, hnn, ↓reduceIte, hto, (a.pos i).isLt, ↓reduceDIte, decide_eq_false hno,
        Bool.false_eq_true]
      by_cases hpi : (a.pos i).val < i.val <;> simp only [hpi, ↓reduceIte]
    refine ⟨hnot_vis, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold absWindowAt; dsimp only
      have hp_eq : ((i.val : ℕ) : ℤ) + (jval : ℤ) - ((k' + 1 : ℕ) : ℤ) = ((a.pos i).val : ℤ) := by
        omega
      have hnn : ¬ ((a.pos i).val : ℤ) < 0 := by omega
      have hto : (((a.pos i).val : ℤ)).toNat = (a.pos i).val := Int.toNat_natCast _
      have hjval_lt : jval < k' + 1 ↔ (a.pos i).val < i.val := by omega
      simp only [hp_eq, hnn, ↓reduceIte, hto, (a.pos i).isLt, ↓reduceDIte, decide_eq_false hno,
        Bool.false_eq_true]
      by_cases hjlt : jval < k' + 1
      · have halt : (a.pos i).val < i.val := hjval_lt.mp hjlt
        simp only [hjlt, halt, ↓reduceIte]
      · have hal_ge : ¬ (a.pos i).val < i.val := mt hjval_lt.mpr hjlt
        simp only [hjlt, hal_ge, ↓reduceIte]
        by_cases hjeq : jval = k' + 1
        · have hpos_i : (a.pos i).val = i.val := by omega
          simp only [hjeq, ↓reduceIte, hpos_i]
        · simp only [hjeq, ↓reduceIte]
    · by_cases hjk : jval = k' + 1
      · exact Or.inl hjk
      · apply Or.inr
        unfold absWindowAt; dsimp only
        have hp_eq :
            ((i.val : ℕ) : ℤ) + ((⟨k' + 1, by omega⟩ : Fin (2 * k' + 3)).val : ℤ) -
              ((k' + 1 : ℕ) : ℤ) = (i.val : ℤ) := by
          dsimp only; omega
        have hnn : ¬ (i.val : ℤ) < 0 := by omega
        have hto : ((i.val : ℤ)).toNat = i.val := Int.toNat_natCast _
        simp only [hp_eq, hnn, ↓reduceIte, hto, i.isLt, ↓reduceDIte, Nat.lt_irrefl]
        by_cases hvis : ∃ t : Fin w.length, t.val < i.val ∧ (a.pos t).val = i.val
        · simp only [decide_eq_true hvis, ↓reduceIte]
          exact ⟨trivial, trivial⟩
        · simp only [decide_eq_false hvis, Bool.false_eq_true, ↓reduceIte]
    · have hst := hqsStep ⟨i.val, by rw [permWord_length]; exact i.isLt⟩
      rwa [permWord_getElem] at hst
    · have hne := a.idx_ne_of_lt (Nat.lt_succ_self i.val) (by omega)
      have hidx1 : a.idx (i.val + 1) = (a.pos i).val + 1 := a.idx_succ_fin i
      have hsucc : i.val.succ = i.val + 1 := rfl
      rw [hsucc, hidx1] at hne
      omega
    · have hsum : costAt (i.val + 1) = costAt i.val + stepJumpCost (a.idx i.val) (a.idx (i.val + 1)) :=
        rfl
      have hidx1 : a.idx (i.val + 1) = (a.pos i).val + 1 := a.idx_succ_fin i
      have hstep_eq : stepJumpCost (a.idx i.val) (a.idx (i.val + 1)) =
          Int.natAbs ((jval : ℤ) + 1 - ((lastOffAt i.castSucc).val : ℤ)) - 1 := by
        rw [stepJumpCost_symm, stepJumpCost_eq_natAbs, hidx1]
        congr 1; congr 1; omega
      simp only [hsum, hstep_eq]
    · have hlo_next : ((lastOffAt i.succ).val : ℤ) =
          (a.idx (i.val + 1) : ℤ) - ((i.val + 1 : ℕ) : ℤ) + ((k' + 1 : ℕ) : ℤ) := by
        have hb := hlast_bound i.succ
        dsimp only [lastOffAt, Fin.val_succ] at hb ⊢
        omega
      have hidx1 : a.idx (i.val + 1) = (a.pos i).val + 1 := a.idx_succ_fin i
      omega
    · by_cases h0j : (⟨0, Nat.zero_lt_succ _⟩ : Fin (2 * k' + 3)) = ⟨jval, hj⟩
      · simp only [h0j, ↓reduceIte]
      · simp only [h0j, ↓reduceIte]
        unfold absWindowAt
        have h0val : ((0 : Fin (2 * k' + 3)).val : ℤ) = 0 := rfl
        by_cases hp_neg : ((i.val : ℕ) : ℤ) + ((0 : Fin (2 * k' + 3)).val : ℤ) - ((k' + 1 : ℕ) : ℤ) < 0
        · simp only [hp_neg, ↓reduceIte]
        · have hpn_lt :
              (((i.val : ℕ) : ℤ) + ((0 : Fin (2 * k' + 3)).val : ℤ) - ((k' + 1 : ℕ) : ℤ)).toNat <
                w.length := by
            rw [h0val] at *; omega
          have hpn_lt_i :
              (((i.val : ℕ) : ℤ) + ((0 : Fin (2 * k' + 3)).val : ℤ) - ((k' + 1 : ℕ) : ℤ)).toNat <
                i.val := by
            rw [h0val] at *; omega
          simp only [hp_neg, ↓reduceIte, hpn_lt, ↓reduceDIte, hpn_lt_i]
          let target : ℕ :=
            (((i.val : ℕ) : ℤ) + ((0 : Fin (2 * k' + 3)).val : ℤ) - ((k' + 1 : ℕ) : ℤ)).toNat
          have htarget : target + (k' + 1) = i.val := by
            dsimp only [target]; rw [h0val] at *; omega
          obtain ⟨t, ht⟩ := a.surj ⟨target, hpn_lt⟩
          have hlag_t := lemma4_3_head_lag a t
          have hlag_tk : Int.natAbs (((a.pos t).val : ℤ) - (t.val : ℤ)) ≤ k' + 1 := le_trans hlag_t hcost
          have hpos_t : (a.pos t).val = target := congrArg Fin.val ht
          have hne_ti : t.val ≠ i.val := by
            intro hti
            apply h0j
            apply Fin.ext
            have hti_f : t = i := Fin.ext hti
            rw [hti_f] at hpos_t
            dsimp only
            omega
          have hti_lt : t.val < i.val := by omega
          exact decide_eq_true ⟨t, hti_lt, hpos_t⟩
    · exact absWindowAt_succ w a hcost i hj
  · simp only [absWindowNFA, decide_eq_true_eq, st]
    refine ⟨by simpa using hqsAcc, ?_, fun r => absWindowAt_length w a k' r⟩
    have hsplit : natRangeSum (fun t => stepJumpCost (a.idx t) (a.idx (t + 1))) (w.length + 1) =
        costAt w.length + stepJumpCost (a.idx w.length) (a.idx (w.length + 1)) := rfl
    have hlast_z : ((lastOffAt ⟨w.length, Nat.lt_succ_self w.length⟩).val : ℤ) =
        (a.idx w.length : ℤ) - (w.length : ℤ) + ((k' + 1 : ℕ) : ℤ) := by
      have hb := hlast_bound ⟨w.length, Nat.lt_succ_self w.length⟩
      dsimp only [lastOffAt] at hb ⊢
      omega
    have hstep_end : stepJumpCost (a.idx w.length) (a.idx (w.length + 1)) =
        Int.natAbs (((k' + 1 : ℕ) : ℤ) + 1 -
          ((lastOffAt ⟨w.length, Nat.lt_succ_self w.length⟩).val : ℤ)) - 1 := by
      rw [JumpSeq.idx_succ_n, stepJumpCost_symm, stepJumpCost_eq_natAbs]
      congr 1; congr 1; omega
    unfold jumpCostABS at hcost
    omega

private theorem absWindowNFA_sound {Q α : Type} (A : RS59NFA Q α)
    (k' : ℕ) (w : List α) (hacc : (absWindowNFA A (k' + 1)).accepts w) :
    jfaAcceptsABS A (k' + 1) w := by
  obtain ⟨st, hst0, hstStep, hstAcc⟩ :=
    (nfa_accepts_iff_isNFARun (absWindowNFA A (k' + 1)) w).mp hacc
  have hstepEx : ∀ i : Fin w.length,
      ∃ jτ : Fin (2 * k' + 3) × α,
        absStepPred A (st i.castSucc) w[i.val] (st i.succ) jτ.1 jτ.2 := by
    intro i
    have hs := hstStep i
    simp only [absWindowNFA, absStepBool, decide_eq_true_eq] at hs
    obtain ⟨j, τ, hpred⟩ := hs
    exact ⟨(j, τ), hpred⟩
  let jseq : Fin w.length → Fin (2 * k' + 3) := fun i => (Classical.choose (hstepEx i)).1
  let τseq : Fin w.length → α := fun i => (Classical.choose (hstepEx i)).2
  have hspec : ∀ i : Fin w.length,
      absStepPred A (st i.castSucc) w[i.val] (st i.succ) (jseq i) (τseq i) :=
    fun i => Classical.choose_spec (hstepEx i)
  let pInt : ℕ → ℤ := fun t =>
    if h : t < w.length then (t : ℤ) + ((jseq ⟨t, h⟩).val : ℤ) - ((k' + 1 : ℕ) : ℤ) else 0
  let inv : ℕ → Prop := fun m =>
    ∀ (hm : m ≤ w.length) (r : Fin (2 * k' + 3)),
      let p : ℤ := (m : ℤ) + (r.val : ℤ) - ((k' + 1 : ℕ) : ℤ)
      let cell := (st ⟨m, by omega⟩).2.2.2 r
      (p < 0 → cell.2 = true) ∧
      (∀ hp : 0 ≤ p ∧ p < (m : ℤ),
        cell.1 = some (w[p.toNat]'(by omega)) ∧
        (cell.2 = true ↔ ∃ t : ℕ, ∃ ht : t < m, pInt t = p)) ∧
      ((m : ℤ) ≤ p →
        (cell.2 = true ↔ ∃ t : ℕ, ∃ ht : t < m, pInt t = p) ∧
        (∀ (t : ℕ) (ht : t < m), pInt t = p → cell = (some (τseq ⟨t, by omega⟩), true)))
  have hinv_all : ∀ (m : ℕ) (hm : m ≤ w.length),
      (∀ t < m, 0 ≤ pInt t) ∧
      (∀ t₁ t₂, t₁ < t₂ → t₂ < m → pInt t₁ ≠ pInt t₂) ∧
      (∀ t < m, ∀ ht : t < w.length, ∀ hplt : 0 ≤ pInt t ∧ pInt t < (m : ℤ),
        τseq ⟨t, ht⟩ = w[(pInt t).toNat]'(by omega)) ∧
      inv m := by
    intro m hm
    induction m with
    | zero =>
        simp only [absWindowNFA, decide_eq_true_eq] at hst0
        rcases hst0 with ⟨_, _, _, hwin0⟩
        refine ⟨fun _ ht => by omega, fun _ _ _ ht => by omega, fun _ ht => by omega, ?_⟩
        intro _ r p cell
        have hcell : cell = if r.val < k' + 1 then (none, true) else (none, false) := hwin0 r
        refine ⟨?_, ?_, ?_⟩
        · intro hp
          have hr : r.val < k' + 1 := by dsimp only [p] at hp; omega
          simp [hcell, hr]
        · intro hp; exfalso; omega
        · intro hp
          have hr : ¬ r.val < k' + 1 := by dsimp only [p] at hp; omega
          simp only [hcell, hr, ↓reduceIte]
          exact ⟨by simp, fun t ht _ => by omega⟩
    | succ m ih =>
        obtain ⟨ih_nn, ih_inj, ih_sym, ihm⟩ := ih (by omega)
        let im : Fin w.length := ⟨m, hm⟩
        have hsp := hspec im
        change absStepPred A (st ⟨m, by omega⟩) w[m] (st ⟨m + 1, by omega⟩) (jseq im) (τseq im) at hsp
        dsimp only [absStepPred] at hsp
        rcases hsp with ⟨hj_false, hj_sym, hk_chk, _, _, _, _, hdrop0, hwin_eq⟩
        have hm_lt : m < w.length := hm
        have hp_im : pInt m = (m : ℤ) + ((jseq im).val : ℤ) - ((k' + 1 : ℕ) : ℤ) := by
          simp only [pInt, hm_lt, ↓reduceDIte, im]
        have hpm_nn : 0 ≤ pInt m := by
          rw [hp_im]
          by_contra hneg
          have hp0 := (ihm (by omega) (jseq im)).1 (by omega)
          rw [hp0] at hj_false
          cases hj_false
        have hpm_fresh : ∀ t < m, pInt t ≠ pInt m := by
          intro t htm heq
          have hp_ge : (m : ℤ) ≤ pInt t ∨ (0 ≤ pInt t ∧ pInt t < (m : ℤ)) := by
            have := ih_nn t htm; omega
          rw [hp_im] at heq
          rcases hp_ge with hge | hlt
          · have hprev := (ihm (by omega) (jseq im)).2.2 (by omega)
            have ht_true := hprev.1.mpr ⟨t, htm, heq⟩
            rw [ht_true] at hj_false
            cases hj_false
          · have hprev := (ihm (by omega) (jseq im)).2.1 (by omega)
            have ht_true := hprev.2.mpr ⟨t, htm, heq⟩
            rw [ht_true] at hj_false
            cases hj_false
        have hτm : ∀ hplt : 0 ≤ pInt m ∧ pInt m < ((m + 1 : ℕ) : ℤ),
            τseq im = w[(pInt m).toNat]'(by omega) := by
          intro hplt
          have hj_le_k : (jseq im).val ≤ k' + 1 := by omega
          by_cases hjk : (jseq im).val = k' + 1
          · simp only [hjk, Nat.lt_irrefl, ↓reduceIte] at hj_sym
            have hpn_m : (pInt m).toNat = m := by omega
            simp only [hpn_m, im, hj_sym]
          · have hj_lt_k : (jseq im).val < k' + 1 := by omega
            simp only [hj_lt_k, ↓reduceIte] at hj_sym
            have hpre := (ihm (by omega) (jseq im)).2.1 (by omega)
            have h1_eq := hpre.1
            rw [hj_sym] at h1_eq
            have hpn_eq : (pInt m).toNat = ((m : ℤ) + ((jseq im).val : ℤ) - ((k' + 1 : ℕ) : ℤ)).toNat := by
              rw [hp_im]
            simpa [hpn_eq] using (Option.some.inj h1_eq)
        have hm_sym : ∀ t < m, ∀ ht : t < w.length,
            ∀ hplt : 0 ≤ pInt t ∧ pInt t < ((m + 1 : ℕ) : ℤ),
            τseq ⟨t, ht⟩ = w[(pInt t).toNat]'(by omega) := by
          intro t htm ht hplt
          by_cases hlt_m : pInt t < (m : ℤ)
          · exact ih_sym t htm ht ⟨hplt.1, hlt_m⟩
          · have hpeq_m : pInt t = (m : ℤ) := by omega
            have hjm_ne : (jseq im).val ≠ k' + 1 := by
              intro hjk
              apply hpm_fresh t htm
              omega
            rcases hk_chk with heq | hmat
            · exfalso; exact hjm_ne heq
            · have hkm_ge : (m : ℤ) ≤ (m : ℤ) + ((⟨k' + 1, by omega⟩ : Fin (2 * k' + 3)).val : ℤ) -
                  ((k' + 1 : ℕ) : ℤ) := by dsimp only; omega
              have hk_ge := (ihm (by omega) ⟨k' + 1, by omega⟩).2.2 hkm_ge
              have hcell_k : (st ⟨m, by omega⟩).2.2.2 ⟨k' + 1, by omega⟩ =
                  (some (τseq ⟨t, ht⟩), true) :=
                hk_ge.2 t htm (by dsimp only; omega)
              rw [hcell_k] at hmat
              have hpn_m : (pInt t).toNat = m := by omega
              simp only [hpn_m]
              exact hmat.2
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro t ht
          by_cases htm : t < m
          · exact ih_nn t htm
          · have htm_eq : t = m := by omega
            rw [htm_eq]; exact hpm_nn
        · intro t₁ t₂ h12 ht₂
          by_cases ht2m : t₂ < m
          · exact ih_inj t₁ t₂ h12 ht2m
          · have htm_eq : t₂ = m := by omega
            rw [htm_eq]
            exact hpm_fresh t₁ (by omega)
        · intro t ht htl hplt
          by_cases htm : t < m
          · exact hm_sym t htm htl hplt
          · have htm_eq : t = m := by omega
            have hf : (⟨t, htl⟩ : Fin w.length) = im := Fin.ext htm_eq
            rw [hf]
            simp only [htm_eq]
            exact hτm (by simpa [htm_eq] using hplt)
        · intro hm1 r p cell
          have hcell_eq : cell = absStepWindow (st ⟨m, by omega⟩).2.2.2 (jseq im) w[m] (τseq im) r := by
            change (st ⟨m + 1, by omega⟩).2.2.2 r = _
            rw [hwin_eq]
          by_cases hr_last : r.val = 2 * (k' + 1)
          · have hp_ge : ((m + 1 : ℕ) : ℤ) ≤ p := by dsimp only [p]; omega
            have hcell_nf : cell = (none, false) := by
              rw [hcell_eq]; unfold absStepWindow
              simp only [hr_last, ↓reduceDIte]
            have hno : ¬ ∃ t : ℕ, ∃ _ : t < m + 1, pInt t = p := by
              rintro ⟨t, ht, htp⟩
              by_cases htm : t < m
              · have h_le : pInt t < ((m : ℤ) + ((k' + 1 : ℕ) : ℤ)) := by
                  by_cases htl : t < w.length
                  · simp only [pInt, htl, ↓reduceDIte]; omega
                  · simp only [pInt, htl, ↓reduceDIte]; omega
                dsimp only [p] at htp
                omega
              · have htm_eq : t = m := by omega
                rw [htm_eq] at htp
                have hpt_le : pInt m ≤ (m : ℤ) + ((k' + 1 : ℕ) : ℤ) := by
                  rw [hp_im]; omega
                dsimp only [p] at htp
                omega
            refine ⟨fun h => by exfalso; omega, fun h => by exfalso; omega, ?_⟩
            intro _
            refine ⟨?_, fun t ht htp => by exfalso; exact hno ⟨t, ht, htp⟩⟩
            rw [hcell_nf]
            simp only [hno, iff_false]
            decide
          · have hr_lt : r.val < 2 * (k' + 1) := by omega
            let src : Fin (2 * k' + 3) := ⟨r.val + 1, by omega⟩
            have hp_src : p = (m : ℤ) + (src.val : ℤ) - ((k' + 1 : ℕ) : ℤ) := by
              dsimp only [p, src]; omega
            have hprev := ihm (by omega) src
            dsimp only at hprev
            simp only [← hp_src] at hprev
            have hcell_src :
                cell =
                  (if src = jseq im then (some (τseq im), true)
                   else if src.val = k' + 1 then (some w[m], ((st ⟨m, by omega⟩).2.2.2 src).2)
                   else (st ⟨m, by omega⟩).2.2.2 src) := by
              rw [hcell_eq]
              unfold absStepWindow
              simp only [hr_last, ↓reduceDIte, src]
            by_cases hsrc_j : src = jseq im
            · have hp_eq_pm : p = pInt m := by
                rw [hp_im, hp_src, congrArg Fin.val hsrc_j]
              have hp_nn : 0 ≤ p := hp_eq_pm ▸ hpm_nn
              simp only [hcell_src, hsrc_j, ↓reduceIte]
              refine ⟨fun h => by exfalso; omega, ?_, ?_⟩
              · intro ⟨_, hpm_lt⟩
                have hτ := hτm ⟨hpm_nn, by omega⟩
                refine ⟨?_, ?_⟩
                · have heq_idx : p.toNat = (pInt m).toNat := by omega
                  simp only [heq_idx, hτ]
                · constructor
                  · intro _; exact ⟨m, Nat.lt_succ_self m, hp_eq_pm.symm⟩
                  · intro _; trivial
              · intro hm_le
                refine ⟨⟨fun _ => ⟨m, Nat.lt_succ_self m, hp_eq_pm.symm⟩, fun _ => trivial⟩, ?_⟩
                intro t ht htp
                have hteq : t = m := by
                  by_contra hne
                  have htm : t < m := by omega
                  exact hpm_fresh t htm (htp.trans hp_eq_pm)
                congr 1; congr 1; congr 1
                exact Fin.ext hteq.symm
            · have hp_ne_pm : p ≠ pInt m := by
                intro heq
                apply hsrc_j
                apply Fin.ext
                rw [hp_im] at heq
                dsimp only [src]
                omega
              have hex_iff :
                  (∃ t : ℕ, ∃ _ : t < m + 1, pInt t = p) ↔
                  (∃ t : ℕ, ∃ _ : t < m, pInt t = p) := by
                constructor
                · rintro ⟨t, ht, htp⟩
                  have hne : t ≠ m := by rintro rfl; exact hp_ne_pm htp.symm
                  exact ⟨t, by omega, htp⟩
                · rintro ⟨t, ht, htp⟩
                  exact ⟨t, Nat.lt_trans ht (Nat.lt_succ_self m), htp⟩
              by_cases hsrc_k : src.val = k' + 1
              · have hp_eq_m : p = (m : ℤ) := by rw [hp_src, hsrc_k]; omega
                simp only [hcell_src, hsrc_j, ↓reduceIte, hsrc_k]
                refine ⟨fun h => by exfalso; omega, ?_, fun h => by exfalso; omega⟩
                intro _
                have hp_ge_m := hprev.2.2 (by omega)
                refine ⟨?_, ?_⟩
                · have hpn_m : p.toNat = m := by omega
                  simp only [hpn_m]
                · rw [hex_iff]; exact hp_ge_m.1
              · have hp_ne_m : p ≠ (m : ℤ) := by rw [hp_src]; omega
                have hcell_keep : cell = (st ⟨m, by omega⟩).2.2.2 src := by
                  simp only [hcell_src, hsrc_j, ↓reduceIte, hsrc_k]
                rw [hcell_keep]
                refine ⟨fun hp0 => hprev.1 (by omega), ?_, ?_⟩
                · intro h0p
                  have hpm_lt : p < (m : ℤ) := by omega
                  have hpre := hprev.2.1 ⟨by omega, by omega⟩
                  exact ⟨hpre.1, hpre.2.trans hex_iff.symm⟩
                · intro hmp
                  have hm_le : (m : ℤ) ≤ p := by omega
                  have hpre := hprev.2.2 (by omega)
                  refine ⟨hpre.1.trans hex_iff.symm, ?_⟩
                  intro t ht htp
                  have htm : t < m := by
                    by_contra hge
                    have htm_eq : t = m := by omega
                    rw [htm_eq] at htp
                    exact hp_ne_pm htp.symm
                  exact hpre.2 t htm htp
  obtain ⟨h_nn, h_inj, h_sym, hinv_n⟩ := hinv_all w.length (le_refl w.length)
  simp only [absWindowNFA, decide_eq_true_eq] at hst0 hstAcc
  rcases hstAcc with ⟨hAcc_q, hAcc_cost, hAcc_win⟩
  have h_lt_n : ∀ t < w.length, pInt t < (w.length : ℤ) := by
    intro t ht
    by_contra hge
    have hpt_le : pInt t ≤ (w.length : ℤ) + ((k' + 1 : ℕ) : ℤ) - 1 := by
      simp only [pInt, ht, ↓reduceDIte]; omega
    let rval : ℕ := (pInt t - (w.length : ℤ) + ((k' + 1 : ℕ) : ℤ)).toNat
    have hr_lt : rval < 2 * k' + 3 := by omega
    have hr_ge_k : ¬ rval < k' + 1 := by omega
    have hge_r :
        (w.length : ℤ) ≤ (w.length : ℤ) + ((⟨rval, hr_lt⟩ : Fin (2 * k' + 3)).val : ℤ) -
          ((k' + 1 : ℕ) : ℤ) := by
      dsimp only [rval]; omega
    have hpeq_r :
        pInt t = (w.length : ℤ) + ((⟨rval, hr_lt⟩ : Fin (2 * k' + 3)).val : ℤ) -
          ((k' + 1 : ℕ) : ℤ) := by
      dsimp only [rval]; omega
    have hr_inv := (hinv_n (le_refl w.length) ⟨rval, hr_lt⟩).2.2 hge_r
    have ht_true : ((st ⟨w.length, Nat.lt_succ_self w.length⟩).2.2.2 ⟨rval, hr_lt⟩).2 = true :=
      hr_inv.1.mpr ⟨t, ht, hpeq_r⟩
    have hnf := hAcc_win ⟨rval, hr_lt⟩
    simp only [hr_ge_k, ↓reduceIte] at hnf
    rw [hnf] at ht_true
    cases ht_true
  let fpos : Fin w.length → Fin w.length := fun i =>
    ⟨(pInt i.val).toNat, by have := h_nn i.val i.isLt; have := h_lt_n i.val i.isLt; omega⟩
  have hfpos_inj : Function.Injective fpos := by
    intro i₁ i₂ heq
    have hval := congrArg Fin.val heq
    have h1 := h_nn i₁.val i₁.isLt
    have h2 := h_nn i₂.val i₂.isLt
    have heqz : pInt i₁.val = pInt i₂.val := by dsimp only [fpos] at hval; omega
    by_contra hne
    have hvne := Fin.val_ne_of_ne hne
    rcases Nat.lt_trichotomy i₁.val i₂.val with hlt | h_eq | hgt
    · exact h_inj i₁.val i₂.val hlt i₂.isLt heqz
    · exact hvne h_eq
    · exact h_inj i₂.val i₁.val hgt i₁.isLt heqz.symm
  let a : JumpSeq w.length := ⟨fpos, hfpos_inj⟩
  refine ⟨a, ?_, ?_⟩
  · refine (nfa_accepts_iff_isNFARun A (permWord w a)).mpr
      ⟨fun i => (st ⟨i.val, by simpa using i.isLt⟩).1, ?_, ?_, ?_⟩
    · exact hst0.1
    · intro i
      have hi : i.val < w.length := by simpa [permWord_length] using i.isLt
      let i' : Fin w.length := ⟨i.val, hi⟩
      have hτ := h_sym i'.val i'.isLt i'.isLt ⟨h_nn i'.val i'.isLt, h_lt_n i'.val i'.isLt⟩
      have hsp := hspec i'
      dsimp only [absStepPred] at hsp
      have hstepA := hsp.2.2.2.1
      have hpi : (a.pos i').val = (pInt i'.val).toNat := rfl
      rw [permWord_getElem]
      convert hstepA using 2 <;> first | exact rfl | exact hτ.symm
    · simpa using hAcc_q
  · have h_idx_eq : ∀ (i : ℕ) (hi : i ≤ w.length),
        ((st ⟨i, by omega⟩).2.2.1.val : ℤ) = (a.idx i : ℤ) - (i : ℤ) + ((k' + 1 : ℕ) : ℤ) := by
      intro i hi
      cases i with
      | zero => simp [hst0.2.2.1, JumpSeq.idx_zero]
      | succ i' =>
          have hsp := hspec ⟨i', by omega⟩
          dsimp only [absStepPred] at hsp
          have hlo : (st ⟨i' + 1, by omega⟩).2.2.1.val = (jseq ⟨i', by omega⟩).val :=
            hsp.2.2.2.2.2.2.1
          have hidx1 : a.idx (i' + 1) = (a.pos ⟨i', by omega⟩).val + 1 :=
            a.idx_succ_fin ⟨i', by omega⟩
          have hpos_val : (a.pos ⟨i', by omega⟩).val =
              (pInt i').toNat := rfl
          have h1 := h_nn i' (by omega)
          have hp_eq :
              pInt i' = (i' : ℤ) + ((jseq ⟨i', by omega⟩).val : ℤ) - ((k' + 1 : ℕ) : ℤ) := by
            simp only [pInt, show i' < w.length by omega, ↓reduceDIte]
          rw [hlo, hidx1, hpos_val]
          omega
    have h_cost_eq : ∀ (i : ℕ) (hi : i ≤ w.length),
        (st ⟨i, by omega⟩).2.1.val =
          natRangeSum (fun t => stepJumpCost (a.idx t) (a.idx (t + 1))) i := by
      intro i hi
      induction i with
      | zero => exact hst0.2.1
      | succ i' ih =>
          have hih := ih (by omega)
          have hsp := hspec ⟨i', by omega⟩
          dsimp only [absStepPred] at hsp
          have hce : (st ⟨i' + 1, by omega⟩).2.1.val = (st ⟨i', by omega⟩).2.1.val +
              (Int.natAbs (((jseq ⟨i', by omega⟩).val : ℤ) + 1 -
                ((st ⟨i', by omega⟩).2.2.1.val : ℤ)) - 1) :=
            hsp.2.2.2.2.2.1
          have hlo := h_idx_eq i' (by omega)
          have hidx1 : a.idx (i' + 1) = (a.pos ⟨i', by omega⟩).val + 1 :=
            a.idx_succ_fin ⟨i', by omega⟩
          have h1 := h_nn i' (by omega)
          have hp_eq :
              pInt i' = (i' : ℤ) + ((jseq ⟨i', by omega⟩).val : ℤ) - ((k' + 1 : ℕ) : ℤ) := by
            simp only [pInt, show i' < w.length by omega, ↓reduceDIte]
          have hpos_val : (a.pos ⟨i', by omega⟩).val = (pInt i').toNat := rfl
          have hstep_eq : stepJumpCost (a.idx i') (a.idx (i' + 1)) =
              Int.natAbs (((jseq ⟨i', by omega⟩).val : ℤ) + 1 -
                ((st ⟨i', by omega⟩).2.2.1.val : ℤ)) - 1 := by
            rw [stepJumpCost_symm, stepJumpCost_eq_natAbs, hidx1, hpos_val]
            congr 1; congr 1; omega
          change (st ⟨i' + 1, by omega⟩).2.1.val = _
          rw [hce, hih, natRangeSum, hstep_eq]
    have hfin_cost := h_cost_eq w.length (le_refl w.length)
    have hfin_off := h_idx_eq w.length (le_refl w.length)
    have hstep_end : stepJumpCost (a.idx w.length) (a.idx (w.length + 1)) =
        Int.natAbs (((k' + 1 : ℕ) : ℤ) + 1 -
          ((st ⟨w.length, Nat.lt_succ_self w.length⟩).2.2.1.val : ℤ)) - 1 := by
      rw [JumpSeq.idx_succ_n, stepJumpCost_symm, stepJumpCost_eq_natAbs]
      congr 1; congr 1; omega
    unfold jumpCostABS
    rw [natRangeSum, ← hfin_cost, hstep_end]
    exact hAcc_cost

/-- **Repaired Lemma 4.5 / Theorem 4.6 (`abs` NFA Compilation):**
For every `RS59NFA` `A`, budget `k : ℕ`, and word `w : List α`,
`(absWindowNFA A k).accepts w ↔ jfaAcceptsABS A k w`. -/
theorem absWindowNFA_accepts_iff {Q α : Type} (A : RS59NFA Q α) (k : ℕ) (w : List α) :
    (absWindowNFA A k).accepts w ↔ jfaAcceptsABS A k w := by
  cases k with
  | zero =>
      exact (jfaAccepts_zero_iff A w).1.symm
  | succ k' =>
      exact ⟨absWindowNFA_sound A k' w, absWindowNFA_complete A k' w⟩

/-- Formal disproof of raw literal Lemma 4.5 `Q'_0` (`j > 0 ∧ j = 0`): no integer `j` can satisfy
both strict positivity and equality to `0`, so the literal initial-state predicate is empty at every
`k` (in particular at `k = 0`). -/
def absRawPaperStartCond (k : ℕ) : Prop :=
  ∃ j : ℤ, -(k : ℤ) ≤ j ∧ j ≤ k ∧ 0 < j ∧ j = 0

/-- Literal Lemma 4.5 initial-state predicate is uninhabited for all `k`. -/
theorem absRawPaperStart_empty (k : ℕ) : ¬ absRawPaperStartCond k := by
  rintro ⟨j, _, _, hgt, heq⟩
  omega

/-- Formal disproof of raw literal Lemma 4.5 bullets 3 and 6 at `k = 2` (`j = 1`, `i = 0`):
setting `f'(j - 1) = (_, true)` conflicts with shifting `f'(i) = f(i + 1)` whenever `f(1).2 = false`. -/
theorem absRawPaperUpdateContradiction {α : Type} (f : Fin 5 → Option α × Bool)
    (h1 : (f ⟨3, by omega⟩).2 = false) :
    ¬ ∃ f' : Fin 5 → Option α × Bool,
        (f' ⟨2, by omega⟩).2 = true ∧ f' ⟨2, by omega⟩ = f ⟨3, by omega⟩ := by
  rintro ⟨f', ht, heq⟩
  rw [heq] at ht
  rw [h1] at ht
  cases ht

/-! ## Section 3: Repaired `REV` Reversal-Turn NFA (`Lemma 5.4`, `Theorem 5.9`) -/

/-- State space of the repaired `rev` turn-bounded NFA (`2 * (k / 2) + 1` coordinates). -/
abbrev RevState (Q : Type) (k : ℕ) : Type := Fin (2 * (k / 2) + 1) → Q

/-- Decidable single-step transition for `revTurnNFA`. -/
noncomputable def revStepBool {Q α : Type} (A : RS59NFA Q α) (k : ℕ)
    (s : RevState Q k) (σ : α) (s' : RevState Q k) : Bool :=
  decide (∃ j : Fin (2 * (k / 2) + 1),
    (∀ r : Fin (2 * (k / 2) + 1), r ≠ j → s' r = s r) ∧
    if j.val % 2 = 0 then A.step (s j) σ (s' j) = true else A.step (s' j) σ (s j) = true)

/-- Repaired `rev` reversal-turn `RS59NFA` (`Lemma 5.4` / `Theorem 5.9`): clamps odd `k` to
`2 * (k / 2)` by Remark 5.2 and tracks `2 * (k / 2) + 1` alternating forward/backward sweeps. -/
noncomputable def revTurnNFA {Q α : Type} (A : RS59NFA Q α) (k : ℕ) : RS59NFA (RevState Q k) α where
  start := fun s =>
    decide (A.start (s ⟨0, Nat.zero_lt_succ _⟩) = true ∧
      ∀ r : Fin (k / 2),
        s ⟨2 * r.val + 1, by omega⟩ = s ⟨2 * r.val + 2, by omega⟩)
  step := revStepBool A k
  accept := fun s =>
    decide ((∀ r : Fin (k / 2),
        s ⟨2 * r.val, by omega⟩ = s ⟨2 * r.val + 1, by omega⟩) ∧
      A.accept (s ⟨2 * (k / 2), by omega⟩) = true)

/-- Exact state-count formula `|Q| ^ (2 * (k / 2) + 1)` for `revTurnNFA`. -/
theorem revTurnNFA_card {Q : Type} [Fintype Q] (k : ℕ) :
    Fintype.card (RevState Q k) = (Fintype.card Q) ^ (2 * (k / 2) + 1) := by
  simp [RevState]

/-- Even/odd bucket list collecting tape positions assigned to sweep `b`. -/
def bucketList (n : ℕ) {B : ℕ} (j : Fin n → Fin B) (b : ℕ) : List (Fin n) :=
  let xs := (List.finRange n).filter (fun p => decide ((j p).val = b))
  if b % 2 = 0 then xs else xs.reverse

/-- Concatenation of all sweep buckets `0 .. B - 1` into a single permutation of `Fin n`. -/
def bucketOrder (n B : ℕ) (j : Fin n → Fin B) : List (Fin n) :=
  (List.range B).flatMap (bucketList n j)

/-- Helper proving `(List.range B).flatMap (fun b => L.filter (fun x => decide (key x = b)))`
is a permutation of `L` whenever `key x < B` for all `x ∈ L`. -/
private theorem flatMap_filter_perm {γ : Type} (L : List γ) (key : γ → ℕ) (B : ℕ)
    (hk : ∀ x ∈ L, key x < B) :
    ((List.range B).flatMap (fun b => L.filter (fun x => decide (key x = b)))).Perm L := by
  induction B generalizing L with
  | zero => cases L with | nil => simp | cons x _ => exact False.elim (Nat.not_lt_zero _ (hk x (by simp)))
  | succ B ih =>
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      let Llt := L.filter (fun x => decide (key x < B))
      let Leq := L.filter (fun x => decide (key x = B))
      have hsplit : (Llt ++ Leq).Perm L := by
        dsimp only [Llt, Leq]; induction L with
        | nil => simp
        | cons y ys ih_l =>
            have ih' := ih_l (fun x hx => hk x (by simp [hx])); have hy := hk y (by simp)
            by_cases hyb : key y = B
            · have hy_lt : ¬ key y < B := by omega
              simp only [List.filter_cons, decide_eq_true hyb, decide_eq_false hy_lt]
              exact List.perm_middle.trans (List.Perm.cons y ih')
            · have hy_lt : key y < B := by omega
              simp only [List.filter_cons, decide_eq_true hy_lt, decide_eq_false hyb]
              exact List.Perm.cons y ih'
      have hcongr : (List.range B).flatMap (fun b => L.filter (fun x => decide (key x = b))) =
          (List.range B).flatMap (fun b => Llt.filter (fun x => decide (key x = b))) := by
        refine List.flatMap_congr fun b hb => ?_
        rw [List.mem_range] at hb; rw [List.filter_filter]; refine List.filter_congr fun x _ => ?_
        by_cases h1 : key x = b <;> simp [h1, hb]
      rw [hcongr]
      have ih_perm := ih Llt (fun x hx => (by simp only [Llt, List.mem_filter, decide_eq_true_eq] at hx; exact hx.2))
      exact (ih_perm.append (List.Perm.refl Leq)).trans hsplit

/-- `(bucketOrder n B j)` is a permutation of `List.finRange n`. -/
theorem bucketOrder_perm (n B : ℕ) (j : Fin n → Fin B) :
    (bucketOrder n B j).Perm (List.finRange n) := by
  have h1 : (bucketOrder n B j).Perm
      ((List.range B).flatMap (fun b => (List.finRange n).filter (fun p => decide ((j p).val = b)))) := by
    unfold bucketOrder bucketList; induction List.range B with
    | nil => simp
    | cons b bs ih =>
        simp only [List.flatMap_cons]; refine List.Perm.append ?_ ih
        split_ifs <;> [exact List.Perm.refl _; exact List.reverse_perm _]
  exact h1.trans (flatMap_filter_perm (List.finRange n) (fun p => (j p).val) B (fun p _ => (j p).isLt))

/-- Length of `bucketOrder n B j` is `n`. -/
theorem bucketOrder_length (n B : ℕ) (j : Fin n → Fin B) : (bucketOrder n B j).length = n := by
  rw [(bucketOrder_perm n B j).length_eq, List.length_finRange]

/-- Explicit `JumpSeq n` built from `bucketOrder n B j`. -/
def bucketOrderJumpSeq (n B : ℕ) (j : Fin n → Fin B) : JumpSeq n where
  pos := fun i => (bucketOrder n B j)[i.val]'(by rw [bucketOrder_length]; exact i.isLt)
  inj := fun i₁ i₂ heq => Fin.ext ((List.Nodup.getElem_inj_iff
    ((bucketOrder_perm n B j).nodup_iff.mpr (List.nodup_finRange n))).mp heq)

/-- Within a single `bucketList`, consecutive elements satisfy exact directional order:
increasing when `b` is even, decreasing when `b` is odd. -/
private theorem bucketList_sorted_dir (n : ℕ) {B : ℕ} (j : Fin n → Fin B) (b : ℕ) :
    (bucketList n j b).Pairwise (fun x y => if b % 2 = 0 then x.val < y.val else y.val < x.val) := by
  have hmono : ((List.finRange n).filter (fun p => decide ((j p).val = b))).Pairwise (fun x y => x.val < y.val) := by
    refine List.Pairwise.filter _ ?_; rw [List.pairwise_iff_getElem]; intro i₁ i₂ h1 h2 hlt; simp [hlt]
  unfold bucketList; split_ifs with hev
  · simpa [hev] using hmono
  · rw [List.pairwise_reverse]; exact hmono.imp (fun {x y} h => h)

/-- Bucket index monotone along `bucketOrder n B j`. -/
private theorem bucketOrder_same_key_dir (n B : ℕ) (j : Fin n → Fin B) :
    (bucketOrder n B j).Pairwise (fun x y => (j x).val < (j y).val ∨
      ((j x).val = (j y).val ∧ if (j x).val % 2 = 0 then x.val < y.val else y.val < x.val)) := by
  have hmem : ∀ (b : ℕ) (x : Fin n), x ∈ bucketList n j b → (j x).val = b := fun b x hx => by
    unfold bucketList at hx; split_ifs at hx <;>
      · simp only [List.mem_reverse, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hx; exact hx
  have hr : (List.range B).Pairwise (· < ·) := List.pairwise_lt_range
  unfold bucketOrder
  have hgen : ∀ (R : List ℕ), R.Pairwise (· < ·) → (R.flatMap (bucketList n j)).Pairwise (fun x y =>
      (j x).val < (j y).val ∨
      ((j x).val = (j y).val ∧ if (j x).val % 2 = 0 then x.val < y.val else y.val < x.val)) := by
    intro R hR; induction R with
    | nil => simp
    | cons b bs ih =>
        rw [List.flatMap_cons, List.pairwise_append]; refine ⟨?_, ih hR.tail, ?_⟩
        · have hb := bucketList_sorted_dir n j b; rw [List.pairwise_iff_getElem] at hb ⊢
          intro i₁ i₂ h1 h2 hlt
          have hx := hmem b _ (List.getElem_mem h1); have hy := hmem b _ (List.getElem_mem h2)
          exact Or.inr ⟨hx.trans hy.symm, by simpa [hx] using hb i₁ i₂ h1 h2 hlt⟩
        · intro x hx y hy; rw [List.mem_flatMap] at hy; obtain ⟨b', hb'_mem, hy'⟩ := hy
          have hbx := hmem b x hx; have hby := hmem b' y hy'
          have hlt := (List.pairwise_cons.mp hR).1 b' hb'_mem; exact Or.inl (by omega)
  exact hgen (List.range B) hr

/-- Potential helper bounding reversal flips for monotone bucket assignments in `{0 .. 2*m}`. -/
private def revPot (b : ℕ) (d : Bool) : ℕ := if decide (b % 2 = 0) = d then b else b - 1

private theorem revPot_step {b₁ b₂ : ℕ} {d₁ d₂ : Bool} (hle : b₁ ≤ b₂) (hb0 : b₁ = 0 → d₁ = true)
    (hsame : b₁ = b₂ → d₂ = decide (b₂ % 2 = 0)) :
    (if d₁ ≠ d₂ then 1 else 0) + revPot b₁ d₁ ≤ revPot b₂ d₂ := by
  unfold revPot; by_cases h1 : b₁ = 0
  · subst h1; have hd1 := hb0 rfl; by_cases h12 : (0 : ℕ) = b₂
    · subst h12; have hd2 := hsame rfl; simp [hd1, hd2]
    · rcases Nat.mod_two_eq_zero_or_one b₂ with hm2 | hm2 <;> cases d₂ <;> simp [hd1, hm2] <;> omega
  · by_cases h12 : b₁ = b₂
    · subst h12; have hd2 := hsame rfl
      rcases Nat.mod_two_eq_zero_or_one b₁ with hm1 | hm1 <;> cases d₁ <;> simp [hd2, hm1] <;> omega
    · by_cases hdiff : b₂ = b₁ + 1
      · subst hdiff; rcases Nat.mod_two_eq_zero_or_one b₁ with hmod | hmod
        · have h1m : (b₁ + 1) % 2 = 1 := by omega
          cases d₁ <;> cases d₂ <;> simp [hmod, h1m] <;> omega
        · have h1m : (b₁ + 1) % 2 = 0 := by omega
          cases d₁ <;> cases d₂ <;> simp [hmod, h1m] <;> omega
      · rcases Nat.mod_two_eq_zero_or_one b₁ with hm1 | hm1 <;>
          rcases Nat.mod_two_eq_zero_or_one b₂ with hm2 | hm2 <;> cases d₁ <;> cases d₂ <;> simp [hm1, hm2] <;> omega

/-- Every bucket-concatenated `JumpSeq n` into `2 * m + 1` sweeps uses at most `2 * m` turns. -/
theorem bucketOrderJumpSeq_rev_le (n m : ℕ) (j : Fin n → Fin (2 * m + 1)) :
    jumpCostREV (bucketOrderJumpSeq n (2 * m + 1) j) ≤ 2 * m := by
  cases n with
  | zero => simp [jumpCostREV]
  | succ n' =>
      let a := bucketOrderJumpSeq (n' + 1) (2 * m + 1) j
      let b : ℕ → ℕ := fun t => if ht : t < n' + 1 then (j (a.pos ⟨t, ht⟩)).val else 2 * m
      let dir : ℕ → Bool := fun t => decide (a.idx t < a.idx (t + 1))
      have h0 : dir 0 = true := by
        simp only [dir, decide_eq_true_eq, JumpSeq.idx_zero]; exact (a.idx_mem_range (t := 1) (by omega) (by omega)).1
      have hfin : dir (n' + 1) = true := by
        simp only [dir, decide_eq_true_eq, JumpSeq.idx_succ_n]
        have := (a.idx_mem_range (t := n' + 1) (by omega) (by omega)).2
        have hpos : a.idx (n' + 2) = n' + 2 := by simp [JumpSeq.idx]
        omega
      have hrev_eq : jumpCostREV a =
          (Finset.univ.filter (fun i : Fin (n' + 1) => dir i.val ≠ dir (i.val + 1))).card := by
        unfold jumpCostREV; congr 1; ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, isTurnIdx, dir, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq, ne_eq]
        have hne1 := a.idx_ne_of_lt (Nat.lt_succ_self i.val) (by omega)
        have hne2 := a.idx_ne_of_lt (Nat.lt_succ_self (i.val + 1)) (by omega)
        have hsucc1 : i.val.succ = i.val + 1 := rfl; have hsucc : (i.val + 1).succ = i.val + 2 := rfl
        have hadd : i.val + 1 + 1 = i.val + 2 := rfl
        rw [hsucc1] at hne1; rw [hsucc] at hne2; rw [hadd]
        exact turn_iff_dir_ne (a.idx i.val) (a.idx (i.val + 1)) (a.idx (i.val + 2)) hne1 hne2
      have hpair := bucketOrder_same_key_dir (n' + 1) (2 * m + 1) j; rw [List.pairwise_iff_getElem] at hpair
      have hrel : ∀ (t₁ t₂ : ℕ) (h1 : t₁ < n' + 1) (h2 : t₂ < n' + 1), t₁ < t₂ → b t₁ < b t₂ ∨ (b t₁ = b t₂ ∧
          if b t₁ % 2 = 0 then (a.pos ⟨t₁, h1⟩).val < (a.pos ⟨t₂, h2⟩).val
          else (a.pos ⟨t₂, h2⟩).val < (a.pos ⟨t₁, h1⟩).val) := fun t₁ t₂ h1 h2 hlt => by
        simpa [a, b, h1, h2, bucketOrderJumpSeq] using
          hpair t₁ t₂ (by rw [bucketOrder_length]; exact h1) (by rw [bucketOrder_length]; exact h2) hlt
      let flips : ℕ → ℕ := fun t => (Finset.univ.filter (fun i : Fin t => dir i.val ≠ dir (i.val + 1))).card
      have hinv : ∀ t : ℕ, t < n' + 1 → flips t ≤ revPot (b t) (dir t) ∧ (b t = 0 → dir t = true) := by
        intro t ht; induction t with
        | zero => refine ⟨by simp [flips], fun _ => h0⟩
        | succ t ih =>
            obtain ⟨ih_f, ih_b0⟩ := ih (by omega)
            have hr := hrel t (t + 1) (by omega) ht (Nat.lt_succ_self t)
            have hle : b t ≤ b (t + 1) := by rcases hr with hlt | ⟨heq, _⟩ <;> omega
            have hsame : b t = b (t + 1) → dir (t + 1) = decide (b (t + 1) % 2 = 0) := fun heq => by
              rcases hr with hlt | ⟨_, hdir⟩; · omega
              · have h1 := a.idx_succ_fin ⟨t, by omega⟩; have h2 := a.idx_succ_fin ⟨t + 1, ht⟩
                dsimp only [dir]; have hadd : t + 1 + 1 = t + 2 := rfl; rw [hadd, h1, h2, ← heq]
                split_ifs at hdir with hev; · simp [hev, hdir]
                · have : ¬ (a.pos ⟨t, by omega⟩).val + 1 < (a.pos ⟨t + 1, ht⟩).val + 1 := by omega
                  simp [hev, this]
            have hstep_f : flips (t + 1) = flips t + if dir t ≠ dir (t + 1) then 1 else 0 := by
              dsimp only [flips]; rw [card_filter_fin_eq_natRangeSum (fun i => dir i ≠ dir (i + 1)) (t + 1),
                natRangeSum, ← card_filter_fin_eq_natRangeSum (fun i => dir i ≠ dir (i + 1)) t]
            have hpot := revPot_step hle ih_b0 hsame
            refine ⟨by omega, fun hb1 => ?_⟩
            have hb0 : b t = 0 := by omega
            have hev0 : b (t + 1) % 2 = 0 := by simp [hb1]
            simpa [hev0] using hsame (hb0.trans hb1.symm)
      obtain ⟨hfin_f, hb_z⟩ := hinv n' (Nat.lt_succ_self n')
      have hsplit_fin : flips (n' + 1) = flips n' + if dir n' ≠ dir (n' + 1) then 1 else 0 := by
        dsimp only [flips]; rw [card_filter_fin_eq_natRangeSum (fun i => dir i ≠ dir (i + 1)) (n' + 1),
          natRangeSum, ← card_filter_fin_eq_natRangeSum (fun i => dir i ≠ dir (i + 1)) n']
      have hbn : b n' ≤ 2 * m := by
        simp only [b, Nat.lt_succ_self, ↓reduceDIte]; have := (j (a.pos ⟨n', Nat.lt_succ_self n'⟩)).isLt; omega
      rw [hrev_eq]; change flips (n' + 1) ≤ 2 * m; rw [hsplit_fin, hfin]; unfold revPot at hfin_f
      by_cases hbz : b n' = 0
      · have hd_t : dir n' = true := hb_z hbz; simp [hbz, hd_t] at hfin_f ⊢
        omega
      · by_cases hb_eq : b n' = 2 * m
        · have hev : (2 * m) % 2 = 0 := Nat.mul_mod_right 2 m
          cases hd : dir n' <;> simp [hb_eq, hd, hev] at hfin_f ⊢ <;> omega
        · cases hd : dir n' <;>
            rcases Nat.mod_two_eq_zero_or_one (b n') with hm_b | hm_b <;>
            simp [hd, hm_b] at hfin_f ⊢ <;> omega

private theorem finRange_succ_append (t : ℕ) :
    List.finRange (t + 1) = (List.finRange t).map Fin.castSucc ++ [⟨t, Nat.lt_succ_self t⟩] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    by_cases hi : i < t
    · simp [List.getElem_append_left, hi]
    · have : i = t := by simp at h1; omega
      subst this
      simp [List.getElem_append_right]

private theorem bucket_reach_forward {Q α : Type} {n : ℕ} (A : RS59NFA Q α) (k : ℕ)
    (st : Fin (n + 1) → RevState Q k) (w : List α) (hlen : w.length = n)
    (j : Fin n → Fin (2 * (k / 2) + 1))
    (hstep : ∀ i : Fin n, (∀ r : Fin (2 * (k / 2) + 1), r ≠ j i →
        st i.succ r = st i.castSucc r) ∧
      if (j i).val % 2 = 0 then A.step (st i.castSucc (j i)) (w[i.val]'(by omega)) (st i.succ (j i)) = true
      else A.step (st i.succ (j i)) (w[i.val]'(by omega)) (st i.castSucc (j i)) = true)
    (b : Fin (2 * (k / 2) + 1)) :
    let xs : List (Fin n) := (List.finRange n).filter (fun p => decide (j p = b))
    let wb : List α := (if b.val % 2 = 0 then xs else xs.reverse).map (fun p => w[p.val]'(by omega))
    if b.val % 2 = 0 then A.reaches (st 0 b) wb (st ⟨n, Nat.lt_succ_self n⟩ b)
    else A.reaches (st ⟨n, Nat.lt_succ_self n⟩ b) wb (st 0 b) := by
  have hprefix : ∀ t : ℕ, ∀ ht : t ≤ n,
      let xs := (List.finRange t).filter (fun p : Fin t => decide (j ⟨p.val, by omega⟩ = b))
      let wb : List α := (if b.val % 2 = 0 then xs else xs.reverse).map
        (fun p => w[p.val]'(by omega))
      if b.val % 2 = 0 then A.reaches (st 0 b) wb (st ⟨t, by omega⟩ b)
      else A.reaches (st ⟨t, by omega⟩ b) wb (st 0 b) := by
    intro t ht
    induction t with
    | zero =>
        split_ifs <;> simp [RS59NFA.reaches_nil]
    | succ t ih =>
        have ih' := ih (by omega)
        have hfin_eq := finRange_succ_append t
        have hfilt : (List.finRange (t + 1)).filter (fun p : Fin (t + 1) => decide (j ⟨p.val, by omega⟩ = b)) =
            ((List.finRange t).filter (fun p : Fin t => decide (j ⟨p.val, by omega⟩ = b))).map Fin.castSucc ++
              (if j ⟨t, ht⟩ = b then [⟨t, Nat.lt_succ_self t⟩] else []) := by
          rw [hfin_eq, List.filter_append, List.filter_map]
          congr 1
          split_ifs with hjb
          · simp [hjb]
          · simp [hjb]
        obtain ⟨hkeep, hmove⟩ := hstep ⟨t, ht⟩
        by_cases hjb : j ⟨t, ht⟩ = b
        · have heq_st : st ⟨t + 1, by omega⟩ b = st (Fin.succ ⟨t, ht⟩) (j ⟨t, ht⟩) := by
            rw [hjb]; rfl
          have heq_pre : st ⟨t, by omega⟩ b = st (Fin.castSucc ⟨t, ht⟩) (j ⟨t, ht⟩) := by
            rw [hjb]; rfl
          by_cases hev : b.val % 2 = 0
          · have hmv : A.step (st ⟨t, by omega⟩ b) (w[t]'(by omega)) (st ⟨t + 1, by omega⟩ b) = true := by
              rw [heq_pre, heq_st]
              have hev' : (j ⟨t, ht⟩).val % 2 = 0 := by rw [hjb]; exact hev
              simpa [hev'] using hmove
            simp only [hev, ↓reduceIte] at ih' ⊢
            rw [hfilt]
            simp only [hjb, ↓reduceIte, List.map_append, List.map_map,
              List.map_cons, List.map_nil]
            exact (RS59NFA.reaches_snoc A (st 0 b) _ (w[t]'(by omega)) _).mpr
              ⟨_, by simpa [Function.comp_def] using ih', hmv⟩
          · have hmv : A.step (st ⟨t + 1, by omega⟩ b) (w[t]'(by omega)) (st ⟨t, by omega⟩ b) = true := by
              rw [heq_pre, heq_st]
              have hev' : (j ⟨t, ht⟩).val % 2 ≠ 0 := by rw [hjb]; exact hev
              simpa [hev'] using hmove
            simp only [hev, ↓reduceIte] at ih' ⊢
            rw [hfilt]
            simp only [hjb, ↓reduceIte, List.reverse_append, List.reverse_singleton, List.singleton_append,
              List.map_cons, List.map_reverse, List.map_map]
            rw [RS59NFA.reaches_cons]
            refine ⟨st ⟨t, by omega⟩ b, hmv, ?_⟩
            simpa [Function.comp_def, List.map_reverse] using ih'
        · have hst_eq : st ⟨t + 1, by omega⟩ b = st ⟨t, by omega⟩ b :=
            hkeep b (Ne.symm hjb)
          by_cases hev : b.val % 2 = 0 <;>
            simp only [hev, ↓reduceIte] at ih' ⊢ <;>
            rw [hfilt, hst_eq] <;>
            simp only [hjb, ↓reduceIte, List.append_nil, List.map_map] at ih' ⊢ <;>
            simpa [Function.comp_def, List.map_reverse] using ih'
  have hfin := hprefix n (le_refl n)
  simpa using hfin

private theorem sweepCount_even_iff_dir {n : ℕ} (a : JumpSeq n) (t : ℕ) (ht : t < n) :
    let dir : ℕ → Bool := fun i => decide (a.idx i < a.idx (i + 1))
    let sw := (Finset.univ.filter (fun i : Fin t => dir i.val ≠ dir (i.val + 1))).card
    (sw % 2 = 0 ↔ dir t = true) := by
  intro dir sw
  have h0 : dir 0 = true := by
    simp only [dir, decide_eq_true_eq, JumpSeq.idx_zero]
    exact (a.idx_mem_range (t := 1) (by omega) (by omega)).1
  have hgen : ∀ k : ℕ,
      (Finset.univ.filter (fun i : Fin k => dir i.val ≠ dir (i.val + 1))).card % 2 =
        if dir k = true then 0 else 1 := by
    intro k
    induction k with
    | zero => simp [h0]
    | succ k ih =>
        rw [card_filter_fin_eq_natRangeSum (fun i => dir i ≠ dir (i + 1)) (k + 1), natRangeSum,
            ← card_filter_fin_eq_natRangeSum (fun i => dir i ≠ dir (i + 1)) k]
        cases hdk : dir k <;> cases hdk1 : dir (k + 1) <;>
          simp_all <;> omega
  have hk := hgen t
  cases hdt : dir t <;> simp [sw, hdt] at hk ⊢ <;> omega

/-- Exact soundness and completeness of `revTurnNFA`:
`(revTurnNFA A k).accepts w ↔ jfaAcceptsREV A k w`. -/
theorem revTurnNFA_accepts_iff {Q α : Type} (A : RS59NFA Q α) (k : ℕ) (w : List α) :
    (revTurnNFA A k).accepts w ↔ jfaAcceptsREV A k w := by
  let m := k / 2
  constructor
  · intro hacc
    obtain ⟨st, hst0, hstStep, hstAcc⟩ := (nfa_accepts_iff_isNFARun (revTurnNFA A k) w).mp hacc
    simp only [revTurnNFA, decide_eq_true_eq] at hst0 hstAcc
    have hstepEx : ∀ i : Fin w.length, ∃ j : Fin (2 * m + 1),
        (∀ r : Fin (2 * m + 1), r ≠ j → st i.succ r = st i.castSucc r) ∧
        if j.val % 2 = 0 then A.step (st i.castSucc j) w[i.val] (st i.succ j) = true
        else A.step (st i.succ j) w[i.val] (st i.castSucc j) = true := by
      intro i
      have hs := hstStep i
      simpa [revTurnNFA, revStepBool, decide_eq_true_eq, m] using hs
    let j : Fin w.length → Fin (2 * m + 1) := fun i => Classical.choose (hstepEx i)
    have hj_spec : ∀ i : Fin w.length,
        (∀ r : Fin (2 * m + 1), r ≠ j i → st i.succ r = st i.castSucc r) ∧
        if (j i).val % 2 = 0 then A.step (st i.castSucc (j i)) w[i.val] (st i.succ (j i)) = true
        else A.step (st i.succ (j i)) w[i.val] (st i.castSucc (j i)) = true :=
      fun i => Classical.choose_spec (hstepEx i)
    let a := bucketOrderJumpSeq w.length (2 * m + 1) j
    refine ⟨a, ?_, ?_⟩
    · have hpermW : permWord w a =
          ((List.range (2 * m + 1)).flatMap (fun b =>
            (bucketList w.length j b).map (fun p => w[p.val])) ) := by
        dsimp only [permWord]
        have hmap_ord :
            List.ofFn (fun t : Fin w.length => w[a.pos t]) =
            (bucketOrder w.length (2 * m + 1) j).map (fun p => w[p.val]) := by
          apply List.ext_getElem
          · simp [bucketOrder_length]
          · intro i h1 h2
            simp [a, bucketOrderJumpSeq]
        rw [hmap_ord, bucketOrder, List.map_flatMap]
      let qStart : ℕ → Q := fun b =>
        if hb : b < 2 * m + 1 then
          if b % 2 = 0 then st 0 ⟨b, hb⟩ else st ⟨w.length, Nat.lt_succ_self w.length⟩ ⟨b, hb⟩
        else st 0 ⟨0, Nat.zero_lt_succ _⟩
      let qEnd : ℕ → Q := fun b =>
        if hb : b < 2 * m + 1 then
          if b % 2 = 0 then st ⟨w.length, Nat.lt_succ_self w.length⟩ ⟨b, hb⟩ else st 0 ⟨b, hb⟩
        else st 0 ⟨0, Nat.zero_lt_succ _⟩
      have hseg : ∀ b < 2 * m + 1,
          A.reaches (qStart b) ((bucketList w.length j b).map (fun p => w[p.val])) (qEnd b) := by
        intro b hb
        have hr := bucket_reach_forward A k st w rfl j hj_spec ⟨b, hb⟩
        dsimp only at hr
        unfold bucketList qStart qEnd
        simp only [hb, ↓reduceDIte]
        have hxs : ((List.finRange w.length).filter (fun p => decide (j p = ⟨b, hb⟩))) =
            ((List.finRange w.length).filter (fun p => decide ((j p).val = b))) := by
          apply List.filter_congr
          intro p _
          simp [Fin.ext_iff]
        rw [← hxs]
        split_ifs with hev
        · simpa [hev] using hr
        · simpa [hev] using hr
      have hglue : ∀ r ≤ 2 * m + 1,
          A.reaches (qStart 0) (((List.range r).flatMap (fun b =>
            (bucketList w.length j b).map (fun p => w[p.val]))))
            (if r = 0 then qStart 0 else qEnd (r - 1)) := by
        intro r hr
        induction r with
        | zero => simp [RS59NFA.reaches_nil]
        | succ r ih =>
            have ih' := ih (by omega)
            rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
              List.append_nil]
            have hsr := hseg r (by omega)
            cases r with
            | zero =>
                simpa [List.range_zero, List.flatMap_nil] using hsr
            | succ r' =>
                have hconnect : qEnd r' = qStart (r' + 1) := by
                  have hlt1 : r' < 2 * m + 1 := by omega
                  have hlt2 : r' + 1 < 2 * m + 1 := by omega
                  dsimp only [qEnd, qStart]
                  simp only [hlt1, hlt2, ↓reduceDIte]
                  by_cases hev : r' % 2 = 0
                  · have r_even : r' = 2 * (r' / 2) := by omega
                    have r1_odd : (r' + 1) % 2 ≠ 0 := by omega
                    have hacc_r := hstAcc.1 ⟨r' / 2, by omega⟩
                    simp only [hev, r1_odd, ↓reduceIte]
                    have hf1 : (⟨r', hlt1⟩ : Fin (2 * m + 1)) =
                        ⟨2 * (⟨r' / 2, by omega⟩ : Fin (k / 2)).val, by omega⟩ :=
                      Fin.ext (by dsimp only; omega)
                    have hf2 : (⟨r' + 1, hlt2⟩ : Fin (2 * m + 1)) =
                        ⟨2 * (⟨r' / 2, by omega⟩ : Fin (k / 2)).val + 1, by omega⟩ :=
                      Fin.ext (by dsimp only; omega)
                    rw [hf1, hf2]
                    exact hacc_r
                  · have r_odd : r' = 2 * (r' / 2) + 1 := by omega
                    have r1_even : (r' + 1) % 2 = 0 := by omega
                    have hst_r := hst0.2 ⟨r' / 2, by omega⟩
                    simp only [hev, r1_even, ↓reduceIte]
                    have hf1 : (⟨r', hlt1⟩ : Fin (2 * m + 1)) =
                        ⟨2 * (⟨r' / 2, by omega⟩ : Fin (k / 2)).val + 1, by omega⟩ :=
                      Fin.ext (by dsimp only; omega)
                    have hf2 : (⟨r' + 1, hlt2⟩ : Fin (2 * m + 1)) =
                        ⟨2 * (⟨r' / 2, by omega⟩ : Fin (k / 2)).val + 2, by omega⟩ :=
                      Fin.ext (by dsimp only; omega)
                    rw [hf1, hf2]
                    exact hst_r
                simp only [Nat.succ_ne_zero, ↓reduceIte] at ih'
                change A.reaches (qStart 0) _ (qEnd r') at ih'
                rw [← hconnect] at hsr
                exact (RS59NFA.reaches_append A _ _ _ _).mpr ⟨_, ih', hsr⟩
      have htot := hglue (2 * m + 1) (le_refl _)
      simp only [Nat.succ_ne_zero, ↓reduceIte] at htot
      refine ⟨qStart 0, qEnd (2 * m), ?_, ?_, ?_⟩
      · have h0lt : 0 < 2 * m + 1 := Nat.zero_lt_succ _
        simp only [qStart, h0lt, ↓reduceDIte, Nat.zero_mod, ↓reduceIte]
        exact hst0.1
      · rwa [hpermW]
      · have hmlt : 2 * m < 2 * m + 1 := Nat.lt_succ_self _
        have hev : (2 * m) % 2 = 0 := Nat.mul_mod_right 2 m
        simp only [qEnd, hmlt, ↓reduceDIte, hev, ↓reduceIte]
        dsimp only [m]
        exact hstAcc.2
    · have hle : jumpCostREV a ≤ 2 * m := bucketOrderJumpSeq_rev_le w.length m j
      exact le_trans hle (by omega)
  · rintro ⟨a, hAw, hrev⟩
    obtain ⟨b_turns, hb_even⟩ := remark5_2_jumpCostREV_even a
    have hrev_even : jumpCostREV a ≤ 2 * m := by omega
    cases hn : w.length with
    | zero =>
        rw [List.length_eq_zero_iff] at hn
        subst hn
        obtain ⟨q₀, q₁, hst, hreach, hacc⟩ := hAw
        have hnil : permWord ([] : List α) a = [] :=
          List.length_eq_zero_iff.mp (permWord_length [] a)
        rw [hnil, RS59NFA.reaches_nil] at hreach
        subst hreach
        refine (nfa_accepts_iff_isNFARun (revTurnNFA A k) []).mpr
          ⟨fun _ _ => q₀, ?_, fun i => Fin.elim0 i, ?_⟩
        · simp [revTurnNFA, hst]
        · simp [revTurnNFA, hacc]
    | succ n' =>
        obtain ⟨qs, hqs0, hqsStep, hqsAcc⟩ := (nfa_accepts_iff_isNFARun A (permWord w a)).mp hAw
        let dir : ℕ → Bool := fun i => decide (a.idx i < a.idx (i + 1))
        let swAt : ℕ → ℕ := fun t =>
          (Finset.univ.filter (fun i : Fin t => dir i.val ≠ dir (i.val + 1))).card
        have hsw_le : ∀ t ≤ w.length, swAt t ≤ 2 * m := by
          intro t ht
          have hsub : swAt t ≤ jumpCostREV a := by
            have hrev_eq_dir : jumpCostREV a =
                (Finset.univ.filter (fun i : Fin w.length => dir i.val ≠ dir (i.val + 1))).card := by
              unfold jumpCostREV
              congr 1; ext i
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, isTurnIdx, dir,
                Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ne_eq]
              have hne1 := a.idx_ne_of_lt (Nat.lt_succ_self i.val) (by omega)
              have hne2 := a.idx_ne_of_lt (Nat.lt_succ_self (i.val + 1)) (by omega)
              have hsucc1 : i.val.succ = i.val + 1 := rfl
              have hsucc2 : (i.val + 1).succ = i.val + 2 := rfl
              have hadd : i.val + 1 + 1 = i.val + 2 := rfl
              rw [hsucc1] at hne1; rw [hsucc2] at hne2; rw [hadd]
              exact turn_iff_dir_ne (a.idx i.val) (a.idx (i.val + 1)) (a.idx (i.val + 2)) hne1 hne2
            unfold swAt
            rw [hrev_eq_dir,
                card_filter_fin_eq_natRangeSum (fun i => dir i ≠ dir (i + 1)) t,
                card_filter_fin_eq_natRangeSum (fun i => dir i ≠ dir (i + 1)) w.length]
            have hle_sum : natRangeSum (fun i => if dir i ≠ dir (i + 1) then 1 else 0) t ≤
                natRangeSum (fun i => if dir i ≠ dir (i + 1) then 1 else 0) w.length := by
              have hsplit := natIcoSum_split (Nat.zero_le t) ht
                (fun i => if dir i ≠ dir (i + 1) then 1 else 0)
              rw [natIcoSum_zero, natIcoSum_zero] at hsplit
              omega
            exact hle_sum
          exact le_trans hsub hrev_even
        have fin_ivl_card : ∀ (lo hi n : ℕ), lo ≤ hi → hi ≤ n →
            (Finset.univ.filter (fun t : Fin n => lo ≤ t.val ∧ t.val < hi)).card = hi - lo := by
          intro lo hi n hlo hhi; rw [card_filter_fin_eq_natRangeSum (fun t => lo ≤ t ∧ t < hi) n]
          have h1 : natRangeSum (fun t => if lo ≤ t ∧ t < hi then 1 else 0) lo = 0 := by
            apply natRangeSum_zero_of; intro u hu; simp [show ¬ (lo ≤ u) by omega]
          have hsp0 := natIcoSum_split (Nat.zero_le lo) (le_trans hlo hhi) (fun t => if lo ≤ t ∧ t < hi then 1 else 0)
          have hsp2 := natIcoSum_split hlo hhi (fun t => if lo ≤ t ∧ t < hi then 1 else 0)
          rw [natIcoSum_zero, natIcoSum_zero] at hsp0
          have hmid : natIcoSum lo hi (fun t => if lo ≤ t ∧ t < hi then 1 else 0) = hi - lo := by
            unfold natIcoSum
            have hc : natRangeSum (fun u => if lo ≤ lo + u ∧ lo + u < hi then 1 else 0) (hi - lo) =
                natRangeSum (fun _ => 1) (hi - lo) := le_antisymm
              (natRangeSum_le (fun u _ => by split_ifs <;> omega))
              (natRangeSum_le (fun u hu => by simp [show lo ≤ lo + u ∧ lo + u < hi by omega]))
            rw [hc, natRangeSum_const, Nat.mul_one]
          have htail : natIcoSum hi n (fun t => if lo ≤ t ∧ t < hi then 1 else 0) = 0 := by
            unfold natIcoSum; apply natRangeSum_zero_of; intro u hu
            simp [show ¬ (lo ≤ hi + u ∧ hi + u < hi) by omega]
          omega
        have hsw_mono : ∀ t₁ t₂, t₁ ≤ t₂ → swAt t₁ ≤ swAt t₂ := fun t₁ t₂ h12 => by
          unfold swAt; rw [card_filter_fin_eq_natRangeSum (fun i => dir i ≠ dir (i + 1)) t₁,
            card_filter_fin_eq_natRangeSum (fun i => dir i ≠ dir (i + 1)) t₂]
          have hsp := natIcoSum_split (Nat.zero_le t₁) h12 (fun i => if dir i ≠ dir (i + 1) then 1 else 0)
          rw [natIcoSum_zero, natIcoSum_zero] at hsp; omega
        let tStart : ℕ → ℕ := fun b => (Finset.univ.filter (fun t : Fin w.length => swAt t.val < b)).card
        have htStart_zero : tStart 0 = 0 := by simp [tStart]
        have htStart_top : tStart (2 * m + 1) = w.length := by
          dsimp only [tStart]
          rw [Finset.filter_true_of_mem (fun x _ => by have := hsw_le x.val (Nat.le_of_lt x.isLt); omega)]
          exact Fintype.card_fin w.length
        have htStart_mono : ∀ b₁ b₂, b₁ ≤ b₂ → tStart b₁ ≤ tStart b₂ := fun b₁ b₂ h12 =>
          Finset.card_le_card fun x hx => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢; omega
        have htStart_lt : ∀ b (t : ℕ) (ht : t < w.length), t < tStart b ↔ swAt t < b := by
          intro b t ht; constructor
          · intro hlt; by_contra hnot
            have hle : tStart b ≤ t := calc
              tStart b ≤ (Finset.univ.filter (fun x : Fin w.length => 0 ≤ x.val ∧ x.val < t)).card :=
                Finset.card_le_card fun x hx => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                  refine ⟨Nat.zero_le _, ?_⟩; by_contra hge; have := hsw_mono t x.val (by omega); omega
              _ = t - 0 := fin_ivl_card 0 t w.length (Nat.zero_le t) (Nat.le_of_lt ht)
              _ = t := Nat.sub_zero t
            omega
          · intro hlt
            have hle : t + 1 ≤ tStart b := calc
              t + 1 = (t + 1) - 0 := (Nat.sub_zero _).symm
              _ = (Finset.univ.filter (fun x : Fin w.length => 0 ≤ x.val ∧ x.val < t + 1)).card :=
                (fin_ivl_card 0 (t + 1) w.length (Nat.zero_le _) ht).symm
              _ ≤ tStart b := Finset.card_le_card fun x hx => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
                have := hsw_mono x.val t (by omega); omega
            omega
        have h_mono_dir : ∀ t₁ t₂ (h1 : t₁ < w.length) (h2 : t₂ < w.length), swAt t₁ = swAt t₂ → t₁ < t₂ →
            if (swAt t₁) % 2 = 0 then (a.pos ⟨t₁, h1⟩).val < (a.pos ⟨t₂, h2⟩).val
            else (a.pos ⟨t₂, h2⟩).val < (a.pos ⟨t₁, h1⟩).val := by
          intro t₁ t₂ h1 h2 hsw hlt
          have hs_step : ∀ u (hu : u + 1 < w.length), swAt u = swAt (u + 1) →
              if (swAt u) % 2 = 0 then (a.pos ⟨u, by omega⟩).val < (a.pos ⟨u + 1, hu⟩).val
              else (a.pos ⟨u + 1, hu⟩).val < (a.pos ⟨u, by omega⟩).val := fun u hu hsu => by
            have hdir_eq : dir u = dir (u + 1) := by
              by_contra hne; have hcard_lt : swAt u < swAt (u + 1) := by
                dsimp only [swAt]; rw [card_filter_fin_eq_natRangeSum (fun i => dir i ≠ dir (i + 1)) (u + 1),
                  natRangeSum, ← card_filter_fin_eq_natRangeSum (fun i => dir i ≠ dir (i + 1)) u]; simp [hne]
              omega
            have hodd : swAt u % 2 = 0 ↔ dir u = true := sweepCount_even_iff_dir a u (by omega)
            have hi1 : a.idx (u + 1) = (a.pos ⟨u, by omega⟩).val + 1 := a.idx_succ_fin ⟨u, by omega⟩
            have hi2 : a.idx (u + 2) = (a.pos ⟨u + 1, hu⟩).val + 1 := a.idx_succ_fin ⟨u + 1, hu⟩
            have hne_u := a.idx_ne_of_lt (Nat.lt_succ_self (u + 1)) (by omega)
            have hsucc : (u + 1).succ = u + 2 := rfl; rw [hsucc] at hne_u
            by_cases hpar : swAt u % 2 = 0
            · have hdu1 : dir (u + 1) = true := hdir_eq.symm.trans (hodd.mp hpar)
              have hlt_idx : a.idx (u + 1) < a.idx (u + 2) := by simpa [dir] using hdu1
              simp only [hpar, ↓reduceIte]; omega
            · have hdu : dir u ≠ true := fun ht => hpar (hodd.mpr ht)
              have hdu1 : dir (u + 1) = false := by cases hv : dir (u + 1) <;> simp_all
              have hnot_lt : ¬ a.idx (u + 1) < a.idx (u + 2) := by simpa [dir] using hdu1
              simp only [hpar, ↓reduceIte]; omega
          have hind : ∀ (d : ℕ) (hd : t₁ + d < w.length), swAt t₁ = swAt (t₁ + d) → 0 < d →
              if (swAt t₁) % 2 = 0 then (a.pos ⟨t₁, h1⟩).val < (a.pos ⟨t₁ + d, hd⟩).val
              else (a.pos ⟨t₁ + d, hd⟩).val < (a.pos ⟨t₁, h1⟩).val := fun d hd hsw_d hpos => by
            induction d with
            | zero => omega
            | succ d ih =>
                have hsw_mid : swAt t₁ = swAt (t₁ + d) := by
                  have h1m := hsw_mono t₁ (t₁ + d) (by omega)
                  have h2m := hsw_mono (t₁ + d) (t₁ + d.succ) (by omega)
                  have hsw_d' : swAt t₁ = swAt (t₁ + d.succ) := hsw_d; omega
                have hstep_d := hs_step (t₁ + d) (by omega) (hsw_mid.symm.trans hsw_d)
                cases d with
                | zero => simpa using hstep_d
                | succ d' =>
                    have ih' := ih (by omega) hsw_mid (Nat.zero_lt_succ _); rw [← hsw_mid] at hstep_d
                    have heq_f : (⟨t₁ + (d' + 1), by omega⟩ : Fin w.length) = ⟨t₁ + d' + 1, by omega⟩ :=
                      Fin.ext (by dsimp only; omega)
                    have heq_f2 : (⟨t₁ + (d' + 1 + 1), hd⟩ : Fin w.length) = ⟨t₁ + (d' + 1) + 1, hd⟩ :=
                      Fin.ext (by dsimp only; omega)
                    by_cases hev_sw : (swAt t₁) % 2 = 0 <;>
                      · simp only [hev_sw, ↓reduceIte] at ih' hstep_d ⊢; rw [heq_f] at ih'; rw [heq_f2]
                        first | exact lt_trans ih' hstep_d | exact lt_trans hstep_d ih'
          have hd_eq : t₁ + (t₂ - t₁) = t₂ := by omega
          simpa [hd_eq] using hind (t₂ - t₁) (by omega) (by simpa [hd_eq] using hsw) (by omega)
        let j : Fin w.length → Fin (2 * m + 1) := fun p =>
          ⟨swAt (a.invPos p).val, by have := hsw_le (a.invPos p).val (Nat.le_of_lt (a.invPos p).isLt); omega⟩
        let xsBefore : ℕ → ℕ → ℕ := fun b c =>
          (Finset.univ.filter (fun p : Fin w.length => swAt (a.invPos p).val = b ∧ p.val < c)).card
        have hxs_mono : ∀ b c₁ c₂, c₁ ≤ c₂ → xsBefore b c₁ ≤ xsBefore b c₂ := fun b c₁ c₂ h12 =>
          Finset.card_le_card fun p hp => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact ⟨hp.1, by omega⟩
        have hxs_zero : ∀ b, xsBefore b 0 = 0 := fun b => by simp [xsBefore]
        have hxs_succ : ∀ b (c : Fin w.length),
            xsBefore b (c.val + 1) = xsBefore b c.val + if swAt (a.invPos c).val = b then 1 else 0 := fun b c => by
          dsimp only [xsBefore]; by_cases hcb : swAt (a.invPos c).val = b
          · have hsplit : Finset.univ.filter (fun p : Fin w.length => swAt (a.invPos p).val = b ∧ p.val < c.val + 1) =
                insert c (Finset.univ.filter (fun p : Fin w.length => swAt (a.invPos p).val = b ∧ p.val < c.val)) := by
              ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]; constructor
              · rintro ⟨hpb, hplt⟩; by_cases hpc : p = c
                · exact Or.inl hpc
                · exact Or.inr ⟨hpb, by have := Fin.val_ne_of_ne hpc; omega⟩
              · rintro (rfl | ⟨hpb, hplt⟩); · exact ⟨hcb, Nat.lt_succ_self _⟩
                · exact ⟨hpb, Nat.lt_trans hplt (Nat.lt_succ_self _)⟩
            rw [hsplit, Finset.card_insert_of_notMem (by simp)]; simp only [hcb, ↓reduceIte]
          · have hsame : Finset.univ.filter (fun p : Fin w.length => swAt (a.invPos p).val = b ∧ p.val < c.val + 1) =
                Finset.univ.filter (fun p : Fin w.length => swAt (a.invPos p).val = b ∧ p.val < c.val) := by
              ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; constructor
              · rintro ⟨hpb, hplt⟩; refine ⟨hpb, ?_⟩; by_contra hge
                have hpc : p = c := Fin.ext (by omega); subst hpc; exact hcb hpb
              · rintro ⟨hpb, hplt⟩; exact ⟨hpb, Nat.lt_trans hplt (Nat.lt_succ_self _)⟩
            rw [hsame]; simp only [hcb, ↓reduceIte, Nat.add_zero]
        have hxs_tpos_even : ∀ (b : ℕ) (c : Fin w.length),
            swAt (a.invPos c).val = b → b % 2 = 0 →
            tStart b + xsBefore b c.val = (a.invPos c).val := by
          intro b c hcb hev
          let t₀ := (a.invPos c).val
          have hcb0 : swAt t₀ = b := hcb
          have h_pos_c : (a.pos (a.invPos c)).val = c.val := congrArg Fin.val (a.pos_invPos c)
          have hmap : xsBefore b c.val =
              (Finset.univ.filter (fun t : Fin w.length => tStart b ≤ t.val ∧ t.val < t₀)).card := by
            refine Finset.card_bij (fun p _ => a.invPos p) ?_ ?_ ?_
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
              have ht1 : tStart b ≤ (a.invPos p).val := by
                have := htStart_lt b (a.invPos p).val (a.invPos p).isLt
                omega
              have ht2 : (a.invPos p).val < t₀ := by
                by_contra hge
                by_cases heqt : (a.invPos p).val = t₀
                · have heq := a.invPos_inj (Fin.ext heqt)
                  subst heq; omega
                · have hgt : t₀ < (a.invPos p).val := by omega
                  have hm := h_mono_dir t₀ (a.invPos p).val (a.invPos c).isLt (a.invPos p).isLt
                    (hcb0.trans hp.1.symm) hgt
                  simp only [hcb0, hev, ↓reduceIte] at hm
                  have ht0_f : (⟨t₀, (a.invPos c).isLt⟩ : Fin w.length) = a.invPos c := rfl
                  rw [ht0_f, a.pos_invPos, a.pos_invPos] at hm
                  omega
              exact ⟨ht1, ht2⟩
            · intro p₁ _ p₂ _ heq
              exact a.invPos_inj heq
            · intro t ht
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
              refine ⟨a.pos t, ?_, a.invPos_pos t⟩
              have hsw_t : swAt t.val = b := by
                have h1 := htStart_lt b t.val t.isLt
                have h3 : swAt t.val ≤ swAt t₀ := hsw_mono t.val t₀ (by omega)
                omega
              have hm := h_mono_dir t.val t₀ t.isLt (a.invPos c).isLt (hsw_t.trans hcb0.symm) ht.2
              simp only [hsw_t, hev, ↓reduceIte] at hm
              have ht0_f : (⟨t₀, (a.invPos c).isLt⟩ : Fin w.length) = a.invPos c := rfl
              have ht_f : (⟨t.val, t.isLt⟩ : Fin w.length) = t := rfl
              rw [ht0_f, h_pos_c, ht_f] at hm
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, a.invPos_pos t]
              exact ⟨hsw_t, Fin.lt_def.mpr hm⟩
          have ht0_ge : tStart b ≤ t₀ := by
            have := htStart_lt b t₀ (a.invPos c).isLt
            omega
          have hcard_ivl : (Finset.univ.filter (fun t : Fin w.length =>
              tStart b ≤ t.val ∧ t.val < t₀)).card = t₀ - tStart b :=
            fin_ivl_card (tStart b) t₀ w.length ht0_ge (Nat.le_of_lt (a.invPos c).isLt)
          omega
        have hxs_tpos_odd : ∀ (b : ℕ) (hb : b < 2 * m + 1) (c : Fin w.length),
            swAt (a.invPos c).val = b → b % 2 ≠ 0 →
            (a.invPos c).val + 1 + xsBefore b c.val = tStart (b + 1) := by
          intro b hb c hcb hodd
          let t₀ := (a.invPos c).val
          have hcb0 : swAt t₀ = b := hcb
          have h_pos_c : (a.pos (a.invPos c)).val = c.val := congrArg Fin.val (a.pos_invPos c)
          have hmap : xsBefore b c.val =
              (Finset.univ.filter (fun t : Fin w.length => t₀ + 1 ≤ t.val ∧ t.val < tStart (b + 1))).card := by
            refine Finset.card_bij (fun p _ => a.invPos p) ?_ ?_ ?_
            · intro p hp
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
              have ht2 : (a.invPos p).val < tStart (b + 1) := by
                have := htStart_lt (b + 1) (a.invPos p).val (a.invPos p).isLt
                omega
              have ht1 : t₀ + 1 ≤ (a.invPos p).val := by
                by_contra hle
                by_cases heqt : (a.invPos p).val = t₀
                · have heq := a.invPos_inj (Fin.ext heqt)
                  subst heq; omega
                · have hlt : (a.invPos p).val < t₀ := by omega
                  have hm :=
                    h_mono_dir (a.invPos p).val t₀ (a.invPos p).isLt (a.invPos c).isLt
                      (hp.1.trans hcb0.symm) hlt
                  simp only [hp.1, hodd, ↓reduceIte] at hm
                  have ht0_f : (⟨t₀, (a.invPos c).isLt⟩ : Fin w.length) = a.invPos c := rfl
                  have hp_f : (⟨(a.invPos p).val, (a.invPos p).isLt⟩ : Fin w.length) = a.invPos p := rfl
                  rw [ht0_f, h_pos_c, hp_f, a.pos_invPos] at hm
                  omega
              exact ⟨ht1, ht2⟩
            · intro p₁ _ p₂ _ heq; exact a.invPos_inj heq
            · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
              refine ⟨a.pos t, ?_, a.invPos_pos t⟩
              have hsw_t : swAt t.val = b := by
                have h1 := htStart_lt (b + 1) t.val t.isLt; have h2 := hsw_mono t₀ t.val (by omega); omega
              have hm := h_mono_dir t₀ t.val (a.invPos c).isLt t.isLt (hcb0.trans hsw_t.symm) (by omega)
              simp only [hcb0, hodd, ↓reduceIte] at hm
              have ht0_f : (⟨t₀, (a.invPos c).isLt⟩ : Fin w.length) = a.invPos c := rfl
              have ht_f : (⟨t.val, t.isLt⟩ : Fin w.length) = t := rfl
              rw [ht0_f, h_pos_c, ht_f] at hm
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, a.invPos_pos t]
              exact ⟨hsw_t, Fin.lt_def.mpr hm⟩
          have ht0_lt_end : t₀ < tStart (b + 1) := by have := htStart_lt (b + 1) t₀ (a.invPos c).isLt; omega
          have htop : tStart (b + 1) ≤ w.length := by rw [← htStart_top]; exact htStart_mono _ _ (by omega)
          have hcard_ivl : (Finset.univ.filter (fun t : Fin w.length =>
              t₀ + 1 ≤ t.val ∧ t.val < tStart (b + 1))).card = tStart (b + 1) - (t₀ + 1) :=
            fin_ivl_card (t₀ + 1) (tStart (b + 1)) w.length (by omega) htop
          change t₀ + 1 + xsBefore b c.val = tStart (b + 1); omega
        have hxs_total : ∀ (b : ℕ) (hb : b < 2 * m + 1), xsBefore b w.length = tStart (b + 1) - tStart b := by
          intro b hb
          have hmap : xsBefore b w.length =
              (Finset.univ.filter (fun t : Fin w.length => tStart b ≤ t.val ∧ t.val < tStart (b + 1))).card := by
            refine Finset.card_bij (fun p _ => a.invPos p) ?_ (fun _ _ _ _ h => a.invPos_inj h) ?_
            · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
              have h1 := htStart_lt b (a.invPos p).val (a.invPos p).isLt
              have h2 := htStart_lt (b + 1) (a.invPos p).val (a.invPos p).isLt; omega
            · intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
              have h1 := htStart_lt b t.val t.isLt; have h2 := htStart_lt (b + 1) t.val t.isLt
              refine ⟨a.pos t, ?_, a.invPos_pos t⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, a.invPos_pos t]
              exact ⟨by omega, (a.pos t).isLt⟩
          rw [hmap]
          have htop : tStart (b + 1) ≤ w.length := by rw [← htStart_top]; exact htStart_mono _ _ (by omega)
          exact fin_ivl_card (tStart b) (tStart (b + 1)) w.length (htStart_mono _ _ (Nat.le_succ b)) htop
        have hxs_le : ∀ (b : ℕ) (hb : b < 2 * m + 1) (c : ℕ), c ≤ w.length →
            xsBefore b c ≤ tStart (b + 1) - tStart b := fun b hb c hc => by
          rw [← hxs_total b hb]; exact hxs_mono b c w.length hc
        let st : Fin (w.length + 1) → RevState Q k := fun c b =>
          if b.val % 2 = 0 then
            qs ⟨tStart b.val + xsBefore b.val c.val, by
              have hb1 : tStart (b.val + 1) ≤ w.length := by rw [← htStart_top]; exact htStart_mono _ _ (by omega)
              have hx := hxs_le b.val b.isLt c.val (by omega)
              have hle := htStart_mono b.val (b.val + 1) (Nat.le_succ _)
              simpa [permWord_length] using show tStart b.val + xsBefore b.val c.val < w.length + 1 by omega⟩
          else
            qs ⟨tStart (b.val + 1) - xsBefore b.val c.val, by
              have hb1 : tStart (b.val + 1) ≤ w.length := by rw [← htStart_top]; exact htStart_mono _ _ (by omega)
              simpa [permWord_length] using show tStart (b.val + 1) - xsBefore b.val c.val < w.length + 1 by omega⟩
        refine (nfa_accepts_iff_isNFARun (revTurnNFA A k) w).mpr ⟨st, ?_, ?_, ?_⟩
        · simp only [revTurnNFA, decide_eq_true_eq]; refine ⟨?_, fun r => ?_⟩
          · dsimp only [st]; simp [htStart_zero, hxs_zero, hqs0]
          · dsimp only [st]; have he : (2 * r.val + 2) % 2 = 0 := by omega
            have hadd : 2 * r.val + 1 + 1 = 2 * r.val + 2 := rfl; simp [he, hxs_zero, hadd]
        · intro c; simp only [revTurnNFA, revStepBool, decide_eq_true_eq]; refine ⟨j c, fun r hr => ?_, ?_⟩
          · have hne_val : swAt (a.invPos c).val ≠ r.val := fun heq => hr (Fin.ext heq.symm)
            dsimp only [st, Fin.val_succ, Fin.val_castSucc]; by_cases hev : r.val % 2 = 0
            · simp only [hev, ↓reduceIte]; congr 1; apply Fin.ext; dsimp only
              rw [hxs_succ r.val c]; simp only [hne_val, ↓reduceIte, Nat.add_zero]
            · simp only [hev, ↓reduceIte]; congr 1; apply Fin.ext; dsimp only
              rw [hxs_succ r.val c]; simp only [hne_val, ↓reduceIte, Nat.add_zero]
          · have hcb : swAt (a.invPos c).val = (j c).val := rfl
            have hinv_lt : (a.invPos c).val < (permWord w a).length := by
              rw [permWord_length]; exact (a.invPos c).isLt
            have hqs_c := hqsStep ⟨(a.invPos c).val, hinv_lt⟩
            have hw_c : (permWord w a)[(a.invPos c).val]'hinv_lt = w[c.val] := by
              rw [permWord_getElem]; congr 1; exact congrArg Fin.val (a.pos_invPos c)
            rw [hw_c] at hqs_c; by_cases hev : (j c).val % 2 = 0
            · have he := hxs_tpos_even (j c).val c hcb hev
              have hs_succ : tStart (j c).val + xsBefore (j c).val (c.val + 1) = (a.invPos c).val + 1 := by
                rw [hxs_succ (j c).val c]; simp only [hcb, ↓reduceIte]; omega
              have hq1 : st c.castSucc (j c) = qs (Fin.castSucc ⟨(a.invPos c).val, hinv_lt⟩) := by
                dsimp only [st]; simp only [hev, ↓reduceIte, Fin.val_castSucc]; exact congrArg qs (Fin.ext he)
              have hq2 : st c.succ (j c) = qs (Fin.succ ⟨(a.invPos c).val, hinv_lt⟩) := by
                dsimp only [st]; simp only [hev, ↓reduceIte, Fin.val_succ]; exact congrArg qs (Fin.ext hs_succ)
              simp only [hev, ↓reduceIte]; rw [hq1, hq2]; exact hqs_c
            · have he := hxs_tpos_odd (j c).val (j c).isLt c hcb hev
              have hx_lt : xsBefore (j c).val c.val < tStart ((j c).val + 1) - tStart (j c).val := by
                have hnot_lt : ¬ (a.invPos c).val < tStart (j c).val :=
                  mt (htStart_lt (j c).val (a.invPos c).val (a.invPos c).isLt).mp (by omega)
                omega
              have h_pre : tStart ((j c).val + 1) - xsBefore (j c).val c.val = (a.invPos c).val + 1 := by omega
              have h_succ : tStart ((j c).val + 1) - xsBefore (j c).val (c.val + 1) = (a.invPos c).val := by
                rw [hxs_succ (j c).val c]; simp only [hcb, ↓reduceIte]; omega
              have hq1 : st c.succ (j c) = qs (Fin.castSucc ⟨(a.invPos c).val, hinv_lt⟩) := by
                dsimp only [st]; simp only [hev, ↓reduceIte, Fin.val_succ]; exact congrArg qs (Fin.ext h_succ)
              have hq2 : st c.castSucc (j c) = qs (Fin.succ ⟨(a.invPos c).val, hinv_lt⟩) := by
                dsimp only [st]; simp only [hev, ↓reduceIte, Fin.val_castSucc]; exact congrArg qs (Fin.ext h_pre)
              simp only [hev, ↓reduceIte]; rw [hq1, hq2]; exact hqs_c
        · simp only [revTurnNFA, decide_eq_true_eq]; refine ⟨fun r => ?_, ?_⟩
          · dsimp only [st]; have he : (2 * r.val) % 2 = 0 := Nat.mul_mod_right 2 r.val
            have ho : (2 * r.val + 1) % 2 ≠ 0 := by omega
            have hle1 : tStart (2 * r.val) ≤ tStart (2 * r.val + 1) := htStart_mono _ _ (Nat.le_succ (2 * r.val))
            have hle2 : tStart (2 * r.val + 1) ≤ tStart (2 * r.val + 2) :=
              htStart_mono _ _ (Nat.le_succ (2 * r.val + 1))
            have ht1 := hxs_total (2 * r.val) (by omega); have ht2 := hxs_total (2 * r.val + 1) (by omega)
            simp only [he, ho, ↓reduceIte]; congr 1
            exact Fin.ext (by dsimp only; rw [show 2 * r.val + 2 = 2 * r.val + 1 + 1 by omega] at hle2 ⊢; omega)
          · dsimp only [st, m]; have he : (2 * (k / 2)) % 2 = 0 := Nat.mul_mod_right 2 (k / 2)
            have hle : tStart (2 * m) ≤ tStart (2 * m + 1) := htStart_mono _ _ (Nat.le_succ (2 * m))
            have ht_m := hxs_total (2 * m) (by omega)
            simp only [he, ↓reduceIte]
            have h_len_eq : tStart (2 * m) + xsBefore (2 * m) w.length = (permWord w a).length := by
              rw [ht_m, permWord_length, ← htStart_top]; omega
            have hqs_eq : qs ⟨tStart (2 * (k / 2)) + xsBefore (2 * (k / 2)) w.length, by
                have hb1 : tStart (2 * (k / 2) + 1) ≤ w.length := by rw [htStart_top]
                have hx := hxs_le (2 * (k / 2)) (by omega) w.length (le_refl w.length)
                have hle' := htStart_mono (2 * (k / 2)) (2 * (k / 2) + 1) (Nat.le_succ _)
                rw [permWord_length]; omega⟩ =
                qs ⟨(permWord w a).length, Nat.lt_succ_self (permWord w a).length⟩ :=
              congrArg qs (Fin.ext (by dsimp only [m] at *; rw [permWord_length] at *; exact h_len_eq))
            rw [hqs_eq]; exact hqsAcc

/-- Raw literal paper Lemma 5.4 without clamping odd `k` to `2 * (k / 2)`:
for odd `k = 2 * m + 1`, uses `k + 1` sweeps and checks `A.accept (s ⟨k, _⟩)` instead of
`A.accept (cur ⟨k, _⟩)` on the final reversed segment. -/
noncomputable def revRawPaperNFA {Q α : Type} (A : RS59NFA Q α) (k : ℕ) :
    RS59NFA ((Fin (k + 1) → Q) × (Fin (k + 1) → Q)) α where
  start := fun (s, cur) =>
    decide (cur = s ∧ A.start (s ⟨0, Nat.zero_lt_succ k⟩) = true)
  step := fun (s, cur) σ (s', cur') =>
    decide (s' = s ∧ ∃ j : Fin (k + 1),
      (∀ r : Fin (k + 1), r ≠ j → cur' r = cur r) ∧
      A.step (cur j) σ (cur' j) = true)
  accept := fun (s, cur) =>
    decide ((∀ i : Fin k, cur ⟨i.val, by omega⟩ = s ⟨i.val + 1, by omega⟩) ∧
      A.accept (s ⟨k, Nat.lt_succ_self k⟩) = true)

/-- Formal refutation of literal Lemma 5.4 at `k = 1` on `oddKTrapNFA` (`[false, true]`). -/
theorem rev_raw_paper_false_k1 :
    (revRawPaperNFA oddKTrapNFA 1).accepts [false, true] ∧
    (revRawPaperNFA oddKTrapNFA 1).accepts [true, false] ∧
    ¬ jfaAcceptsREV oddKTrapNFA 1 [false, true] ∧
    ¬ jfaAcceptsREV oddKTrapNFA 1 [true, false] := by
  have hstep : ∀ {f g : Fin 2 → Fin 3} {j : Fin 2} {σ : Bool},
      (∀ r : Fin 2, r ≠ j → g r = f r) → oddKTrapNFA.step (f j) σ (g j) = true →
      (revRawPaperNFA oddKTrapNFA 1).step (fun r => if r.val = 0 then 0 else 2, f) σ
        (fun r => if r.val = 0 then 0 else 2, g) = true := by
    intro f g j σ hr hs; simp only [revRawPaperNFA, decide_eq_true_eq]; exact ⟨trivial, j, hr, hs⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨(fun r => if r.val = 0 then 0 else 2, fun r => if r.val = 0 then 0 else 2),
      (fun r => if r.val = 0 then 0 else 2, fun r => if r.val = 0 then 2 else 1),
      by simp [revRawPaperNFA, oddKTrapNFA], ?_, ?_⟩
    · simp only [RS59NFA.reaches_cons, RS59NFA.reaches_nil]
      refine ⟨(fun r => if r.val = 0 then 0 else 2, fun _ => 2),
        hstep (j := 0) (fun r hr => by
          rcases r with ⟨rv, _⟩; rcases (by omega : rv = 0 ∨ rv = 1) with rfl | rfl <;> simp_all)
          (by simp [oddKTrapNFA]),
        _, hstep (j := 1) (fun r hr => by
          rcases r with ⟨rv, _⟩; rcases (by omega : rv = 0 ∨ rv = 1) with rfl | rfl <;> simp_all)
          (by simp [oddKTrapNFA]), rfl⟩
    · simp only [revRawPaperNFA, decide_eq_true_eq]
      exact ⟨fun i => by rcases i with ⟨iv, _⟩; rcases (by omega : iv = 0) with rfl; simp, by simp [oddKTrapNFA]⟩
  · refine ⟨(fun r => if r.val = 0 then 0 else 2, fun r => if r.val = 0 then 0 else 2),
      (fun r => if r.val = 0 then 0 else 2, fun r => if r.val = 0 then 2 else 1),
      by simp [revRawPaperNFA, oddKTrapNFA], ?_, ?_⟩
    · simp only [RS59NFA.reaches_cons, RS59NFA.reaches_nil]
      refine ⟨(fun r => if r.val = 0 then 0 else 2, fun r => if r.val = 0 then 0 else 1),
        hstep (j := 1) (fun r hr => by
          rcases r with ⟨rv, _⟩; rcases (by omega : rv = 0 ∨ rv = 1) with rfl | rfl <;> simp_all)
          (by simp [oddKTrapNFA]),
        _, hstep (j := 0) (fun r hr => by
          rcases r with ⟨rv, _⟩; rcases (by omega : rv = 0 ∨ rv = 1) with rfl | rfl <;> simp_all)
          (by simp [oddKTrapNFA]), rfl⟩
    · simp only [revRawPaperNFA, decide_eq_true_eq]
      exact ⟨fun i => by rcases i with ⟨iv, _⟩; rcases (by omega : iv = 0) with rfl; simp, by simp [oddKTrapNFA]⟩
  · rintro ⟨a, ha, _⟩; rw [oddKTrapNFA_accepts_iff] at ha; have hlen := permWord_length [false, true] a
    rw [ha] at hlen; simp at hlen
  · rintro ⟨a, ha, _⟩; rw [oddKTrapNFA_accepts_iff] at ha; have hlen := permWord_length [true, false] a
    rw [ha] at hlen; simp at hlen

/-- Formal refutation of literal Lemma 5.4 at `k = 3` (`oddKTrapNFA` on `[false, true]`). -/
theorem rev_raw_paper_false_k3 :
    (revRawPaperNFA oddKTrapNFA 3).accepts [false, true] ∧
    ¬ jfaAcceptsREV oddKTrapNFA 3 [false, true] := by
  refine ⟨?_, ?_⟩
  · refine ⟨(fun r => if r.val = 0 then 0 else 2, fun r => if r.val = 0 then 0 else 2),
      (fun r => if r.val = 0 then 0 else 2, fun r => if r.val = 3 then 1 else 2),
      by simp [revRawPaperNFA, oddKTrapNFA], ?_, ?_⟩
    · simp only [RS59NFA.reaches_cons, RS59NFA.reaches_nil]
      refine ⟨(fun r => if r.val = 0 then 0 else 2, fun _ => 2), ?_, _, ?_, rfl⟩
      · simp only [revRawPaperNFA, decide_eq_true_eq]
        refine ⟨trivial, 0, fun r hr => ?_, by simp [oddKTrapNFA]⟩
        rcases r with ⟨rv, _⟩
        rcases (by omega : rv = 0 ∨ rv = 1 ∨ rv = 2 ∨ rv = 3) with rfl | rfl | rfl | rfl <;> simp_all
      · simp only [revRawPaperNFA, decide_eq_true_eq]
        refine ⟨trivial, 3, fun r hr => ?_, by simp [oddKTrapNFA]⟩
        rcases r with ⟨rv, _⟩
        rcases (by omega : rv = 0 ∨ rv = 1 ∨ rv = 2 ∨ rv = 3) with rfl | rfl | rfl | rfl <;> simp_all
    · simp only [revRawPaperNFA, decide_eq_true_eq]
      refine ⟨fun i => ?_, by simp [oddKTrapNFA]⟩
      rcases i with ⟨iv, _⟩; rcases (by omega : iv = 0 ∨ iv = 1 ∨ iv = 2) with rfl | rfl | rfl <;> simp
  · rintro ⟨a, ha, _⟩; rw [oddKTrapNFA_accepts_iff] at ha; have hlen := permWord_length [false, true] a
    rw [ha] at hlen; simp at hlen

/-! ## Section 4: Repaired `HAM` Hamming-Parikh NFA (`Lemma 6.3`) -/

/-- State space of the repaired `ham` Parikh-balance NFA:
current NFA state `q`, bounded per-letter count difference `bal : α → Fin (2 * k + 1)`
centered at `k`, and cumulative Hamming edit budget `c : Fin (k + 1)`. -/
abbrev HamState (Q α : Type) (k : ℕ) : Type :=
  Q × (α → Fin (2 * k + 1)) × Fin (k + 1)

/-- Single-step predicate for `hamParikhNFA` guessing symbol `τ` with nondeterministic
`A.step q τ q' = true`. -/
def hamStepPred {Q α : Type} [DecidableEq α] {k : ℕ} (A : RS59NFA Q α)
    (s : HamState Q α k) (σ : α) (s' : HamState Q α k) (τ : α) : Prop :=
  let (q, bal, c) := s
  let (q', bal', c') := s'
  A.step q τ q' = true ∧
  if τ = σ then bal' = bal ∧ c' = c
  else
    c.val + 1 ≤ k ∧
    c'.val = c.val + 1 ∧
    (bal τ).val + 1 ≤ 2 * k ∧
    1 ≤ (bal σ).val ∧
    ∀ x : α, (bal' x).val =
      if x = τ then (bal τ).val + 1
      else if x = σ then (bal σ).val - 1
      else (bal x).val

/-- Repaired `ham` Hamming-Parikh `RS59NFA` (`Lemma 6.3`). -/
noncomputable def hamParikhNFA {Q α : Type} [DecidableEq α] (A : RS59NFA Q α) (k : ℕ) :
    RS59NFA (HamState Q α k) α where
  start := fun (q, bal, c) =>
    decide (A.start q = true ∧ c.val = 0 ∧ ∀ x : α, (bal x).val = k)
  step := fun s σ s' => decide (∃ τ : α, hamStepPred A s σ s' τ)
  accept := fun (q, bal, _) =>
    decide (A.accept q = true ∧ ∀ x : α, (bal x).val = k)

/-- Exact state-count formula `|Q| · (2k + 1)^|α| · (k + 1)` for `hamParikhNFA`. -/
theorem hamParikhNFA_card {Q α : Type} [Fintype Q] [Fintype α] (k : ℕ) :
    Fintype.card (HamState Q α k) =
      Fintype.card Q * (2 * k + 1) ^ (Fintype.card α) * (k + 1) := by
  simp only [HamState, Fintype.card_prod, Fintype.card_pi, Fintype.card_fin,
    Finset.prod_const, Finset.card_univ, Nat.mul_assoc]

private theorem count_take_diff_le_hamming {α : Type} [DecidableEq α] (u v : List α)
    (hlen : u.length = v.length) (x : α) (m : ℕ) :
    Int.natAbs (((u.take m).count x : ℤ) - ((v.take m).count x : ℤ)) ≤ hammingDist u v := by
  unfold hammingDist
  induction m generalizing u v with
  | zero => simp
  | succ m ih =>
      cases u with
      | nil => cases v <;> simp_all
      | cons a as =>
          cases v with
          | nil => simp at hlen
          | cons b bs =>
              simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
              have hsub := ih as bs hlen
              have hc1 : (List.take (m + 1) (a :: as)).count x =
                  (as.take m).count x + if a = x then 1 else 0 := by
                rw [List.take_succ_cons, List.count_cons]
                by_cases h : a = x
                · subst h; simp
                · simp [h]
              have hc2 : (List.take (m + 1) (b :: bs)).count x =
                  (bs.take m).count x + if b = x then 1 else 0 := by
                rw [List.take_succ_cons, List.count_cons]
                by_cases h : b = x
                · subst h; simp
                · simp [h]
              have hp : ((a :: as).zip (b :: bs)).countP (fun p => decide (p.1 ≠ p.2)) =
                  (as.zip bs).countP (fun p => decide (p.1 ≠ p.2)) +
                    if a = b then 0 else 1 := by
                rw [List.zip_cons_cons, List.countP_cons]
                by_cases hab : a = b <;> simp [hab]
              rw [hc1, hc2, hp]
              split_ifs <;> first | omega | (exfalso; simp_all)

/-- Exact soundness and completeness of `hamParikhNFA` (`Lemma 6.3`):
`(hamParikhNFA A k).accepts w ↔ jfaAcceptsHAM A k w`. -/
theorem hamParikhNFA_accepts_iff {Q α : Type} [DecidableEq α] (A : RS59NFA Q α)
    (k : ℕ) (w : List α) :
    (hamParikhNFA A k).accepts w ↔ jfaAcceptsHAM A k w := by
  constructor
  · intro hacc
    obtain ⟨st, hst0, hstStep, hstAcc⟩ := (nfa_accepts_iff_isNFARun (hamParikhNFA A k) w).mp hacc
    have hτ : ∀ i : Fin w.length, ∃ τ : α, hamStepPred A (st i.castSucc) w[i.val] (st i.succ) τ := by
      intro i
      have hs := hstStep i
      simpa [hamParikhNFA, decide_eq_true_eq] using hs
    let v : List α := List.ofFn (fun i : Fin w.length => Classical.choose (hτ i))
    have hv_len : v.length = w.length := List.length_ofFn
    have hτ_spec : ∀ i : Fin w.length,
        hamStepPred A (st i.castSucc) w[i.val] (st i.succ) (v[i.val]'(by omega)) := by
      intro i
      have hv_i : v[i.val]'(by omega) = Classical.choose (hτ i) := by simp [v]
      rw [hv_i]
      exact Classical.choose_spec (hτ i)
    simp only [hamParikhNFA, decide_eq_true_eq] at hst0 hstAcc
    let cVal : ℕ → ℕ := fun m =>
      if h : m ≤ w.length then (st ⟨m, Nat.lt_succ_of_le h⟩).2.2.val else 0
    let balVal : ℕ → α → ℕ := fun m x =>
      if h : m ≤ w.length then ((st ⟨m, Nat.lt_succ_of_le h⟩).2.1 x).val else 0
    have hinv : ∀ m ≤ w.length,
        cVal m = hammingDist (v.take m) (w.take m) ∧
        ∀ x : α, balVal m x + (w.take m).count x = k + (v.take m).count x := by
      intro m hm
      induction m with
      | zero =>
          simp [cVal, balVal, hst0.2.1, hst0.2.2, hammingDist]
      | succ m ih =>
          have hm0 : m ≤ w.length := Nat.le_of_lt hm
          obtain ⟨ih_c, ih_bal⟩ := ih hm0
          have hsp := hτ_spec ⟨m, hm⟩
          change hamStepPred A (st ⟨m, Nat.lt_succ_of_le hm0⟩) w[m]
            (st ⟨m + 1, Nat.lt_succ_of_le hm⟩) (v[m]'(by omega)) at hsp
          dsimp only [hamStepPred] at hsp
          rcases hsp with ⟨_, hbr⟩
          have hcVal_m : cVal m = (st ⟨m, Nat.lt_succ_of_le hm0⟩).2.2.val := by
            simp only [cVal, hm0, ↓reduceDIte]
          have hcVal_s : cVal (m + 1) = (st ⟨m + 1, Nat.lt_succ_of_le hm⟩).2.2.val := by
            simp only [cVal, hm, ↓reduceDIte]
          have hbal_m : ∀ y : α, balVal m y = ((st ⟨m, Nat.lt_succ_of_le hm0⟩).2.1 y).val :=
            fun y => by simp only [balVal, hm0, ↓reduceDIte]
          have hbal_s : ∀ y : α, balVal (m + 1) y = ((st ⟨m + 1, Nat.lt_succ_of_le hm⟩).2.1 y).val :=
            fun y => by simp only [balVal, hm, ↓reduceDIte]
          have hv_m : v.take (m + 1) = v.take m ++ [v[m]'(by omega)] :=
            List.take_succ_eq_append_getElem (by omega)
          have hw_m : w.take (m + 1) = w.take m ++ [w[m]] :=
            List.take_succ_eq_append_getElem hm
          have hzip_m : ((v.take m ++ [v[m]'(by omega)]).zip (w.take m ++ [w[m]])) =
              (v.take m).zip (w.take m) ++ [(v[m]'(by omega), w[m])] := by
            rw [List.zip_append (by simp [hv_len])]
            rfl
          have hcs : ∀ (a b : α), ([a] : List α).count b = if b = a then 1 else 0 := by
            intro a b
            by_cases h : b = a
            · rw [h]; simp
            · rw [List.count_singleton, beq_false_of_ne (Ne.symm h)]; simp [h]
          by_cases hveq : v[m]'(by omega) = w[m]
          · simp only [hveq, ↓reduceIte] at hbr
            rcases hbr with ⟨hbe, hce⟩
            refine ⟨?_, ?_⟩
            · unfold hammingDist
              rw [hcVal_s, hce, ← hcVal_m, ih_c, hv_m, hw_m, hzip_m, List.countP_append]
              simp [hammingDist, hveq]
            · intro x
              rw [hbal_s x, hbe, ← hbal_m x, hv_m, hw_m, List.count_append, List.count_append,
                hcs, hcs, hveq]
              have hx := ih_bal x
              omega
          · simp only [hveq, ↓reduceIte] at hbr
            rcases hbr with ⟨_, hce, _, h_w_pos, hbe⟩
            rw [← hbal_m w[m]] at h_w_pos
            refine ⟨?_, ?_⟩
            · unfold hammingDist
              rw [hcVal_s, hce, ← hcVal_m, ih_c, hv_m, hw_m, hzip_m, List.countP_append]
              simp [hammingDist, hveq]
            · intro x
              by_cases hxv : x = v[m]'(by omega)
              · have hx := ih_bal (v[m]'(by omega))
                rw [hxv, hbal_s _, hbe _, hv_m, hw_m, List.count_append, List.count_append,
                  hcs, hcs, ← hbal_m _]
                simp only [↓reduceIte, hveq]
                omega
              · by_cases hxw : x = w[m]
                · have hx := ih_bal w[m]
                  have hbx := hbe w[m]
                  simp only [← hbal_m, Ne.symm hveq, ↓reduceIte] at hbx
                  rw [hxw, hbal_s _, hbx, hv_m, hw_m, List.count_append, List.count_append, hcs, hcs]
                  simp only [Ne.symm hveq, ↓reduceIte]
                  omega
                · have hx := ih_bal x
                  rw [hbal_s x, hbe x, hv_m, hw_m, List.count_append, List.count_append, hcs, hcs]
                  simp only [hxv, ↓reduceIte]
                  simp only [hxw, ↓reduceIte, ← hbal_m x]
                  omega
    obtain ⟨hc_fin, hbal_fin⟩ := hinv w.length (le_refl w.length)
    have hcount_eq : ∀ x : α, v.count x = w.count x := by
      intro x
      have hx := hbal_fin x
      have hbf : balVal w.length x = k := by
        simp only [balVal, le_refl w.length, ↓reduceDIte]
        exact hstAcc.2 x
      have hv_t : v.take w.length = v := List.take_of_length_le (by omega)
      have hw_t : w.take w.length = w := List.take_of_length_le (le_refl w.length)
      rw [hbf, hv_t, hw_t] at hx
      omega
    have hperm : v.Perm w := List.perm_iff_count.mpr hcount_eq
    obtain ⟨a, ha_eq⟩ := exists_jumpSeq_of_perm hperm
    refine ⟨a, ?_, ?_⟩
    · rw [ha_eq]
      refine (nfa_accepts_iff_isNFARun A v).mpr
        ⟨fun i => (st ⟨i.val, by simpa [hv_len] using i.isLt⟩).1, hst0.1, ?_, ?_⟩
      · intro i
        have hsp := hτ_spec ⟨i.val, by omega⟩
        dsimp only [hamStepPred] at hsp
        exact hsp.1
      · have ha_end : (st ⟨v.length, by simp [hv_len]⟩).1 =
            (st ⟨w.length, Nat.lt_succ_self w.length⟩).1 :=
          congrArg (fun idx => (st idx).1) (Fin.ext hv_len)
        dsimp only
        rw [ha_end]
        exact hstAcc.1
    · unfold jumpCostHAM
      have hv_t : v.take w.length = v := List.take_of_length_le (by omega)
      have hw_t : w.take w.length = w := List.take_of_length_le (le_refl w.length)
      have hhd : hammingDist v w = hammingDist (v.take w.length) (w.take w.length) := by
        rw [hv_t, hw_t]
      have hcf : cVal w.length = (st ⟨w.length, Nat.lt_succ_of_le (le_refl w.length)⟩).2.2.val := by
        simp only [cVal, le_refl w.length, ↓reduceDIte]
      rw [ha_eq, hhd, ← hc_fin, hcf]
      exact Nat.le_of_lt_succ ((st ⟨w.length, Nat.lt_succ_of_le (le_refl w.length)⟩).2.2.isLt)
  · rintro ⟨a, hAw, hham⟩
    let v := permWord w a
    have hv_len : v.length = w.length := permWord_length w a
    obtain ⟨qs, hqs0, hqsStep, hqsAcc⟩ := (nfa_accepts_iff_isNFARun A v).mp hAw
    have htake_zip : ∀ (u₁ u₂ : List α) (m : ℕ),
        (u₁.take m).zip (u₂.take m) = (u₁.zip u₂).take m := by
      intro u₁ u₂ m
      induction m generalizing u₁ u₂ with
      | zero => simp
      | succ m ih =>
          cases u₁ <;> cases u₂ <;> simp [List.take_succ_cons, List.zip_cons_cons, ih]
    have htake_le : ∀ m : ℕ, hammingDist (v.take m) (w.take m) ≤ k := by
      intro m
      unfold jumpCostHAM at hham
      have hv_eq : v = permWord w a := rfl
      rw [← hv_eq] at hham
      unfold hammingDist at hham ⊢
      rw [htake_zip]
      have hsplit : (v.zip w).countP (fun p => decide (p.1 ≠ p.2)) =
          ((v.zip w).take m).countP (fun p => decide (p.1 ≠ p.2)) +
          ((v.zip w).drop m).countP (fun p => decide (p.1 ≠ p.2)) := by
        conv_lhs => rw [← List.take_append_drop m (v.zip w)]
        exact List.countP_append
      omega
    let cAt : ℕ → Fin (k + 1) := fun m => ⟨hammingDist (v.take m) (w.take m), by
      have := htake_le m; omega⟩
    let balAt : ℕ → α → Fin (2 * k + 1) := fun m x =>
      ⟨((k : ℤ) + ((v.take m).count x : ℤ) - ((w.take m).count x : ℤ)).toNat, by
        have hdiff := count_take_diff_le_hamming v w hv_len x m
        have hkm : hammingDist v w ≤ k := hham
        omega⟩
    let st : Fin (w.length + 1) → HamState Q α k := fun i =>
      (qs ⟨i.val, by simp [hv_len]⟩, balAt i.val, cAt i.val)
    refine (nfa_accepts_iff_isNFARun (hamParikhNFA A k) w).mpr ⟨st, ?_, ?_, ?_⟩
    · simp only [hamParikhNFA, decide_eq_true_eq, st]
      refine ⟨hqs0, by simp [cAt, hammingDist], fun x => by simp [balAt]⟩
    · intro i
      simp only [hamParikhNFA, decide_eq_true_eq]
      let τ : α := v[i.val]'(by omega)
      refine ⟨τ, ?_⟩
      dsimp only [hamStepPred, st]
      have hv_m : v.take (i.val + 1) = v.take i.val ++ [τ] :=
        List.take_succ_eq_append_getElem (by omega)
      have hw_m : w.take (i.val + 1) = w.take i.val ++ [w[i.val]] :=
        List.take_succ_eq_append_getElem i.isLt
      have hcs : ∀ (a b : α), ([a] : List α).count b = if b = a then 1 else 0 := by
        intro a b
        by_cases h : b = a
        · rw [h]; simp
        · rw [List.count_singleton, beq_false_of_ne (Ne.symm h)]; simp [h]
      have hbal_z : ∀ m (x : α), ((balAt m x).val : ℤ) =
          (k : ℤ) + ((v.take m).count x : ℤ) - ((w.take m).count x : ℤ) := by
        intro m x
        have hdiff := count_take_diff_le_hamming v w hv_len x m
        have hkm : hammingDist v w ≤ k := hham
        dsimp only [balAt]
        omega
      have hc_next := htake_le (i.val + 1)
      have hzip_m : (v.take i.val ++ [τ]).zip (w.take i.val ++ [w[i.val]]) =
          (v.take i.val).zip (w.take i.val) ++ [(τ, w[i.val])] := by
        rw [List.zip_append (by simp [hv_len])]
        rfl
      have hc_eq : (cAt (i.val + 1)).val = (cAt i.val).val + if τ = w[i.val] then 0 else 1 := by
        dsimp only [cAt, hammingDist]
        rw [hv_m, hw_m, hzip_m, List.countP_append, List.countP_cons, List.countP_nil]
        by_cases heq : τ = w[i.val] <;> simp [heq]
      refine ⟨?_, ?_⟩
      · have hst1 : (qs ⟨i.castSucc.val, by have := i.castSucc.isLt; omega⟩) =
            qs (Fin.castSucc ⟨i.val, by omega⟩) := congrArg qs (Fin.ext rfl)
        have hst2 : (qs ⟨i.succ.val, by have := i.succ.isLt; omega⟩) =
            qs (Fin.succ ⟨i.val, by omega⟩) := congrArg qs (Fin.ext rfl)
        rw [hst1, hst2]
        exact hqsStep ⟨i.val, by omega⟩
      · by_cases hτw : τ = w[i.val]
        · simp only [hτw, ↓reduceIte]
          refine ⟨?_, ?_⟩
          · funext x
            apply Fin.ext
            have h1 := hbal_z (i.val + 1) x
            have h0 := hbal_z i.val x
            simp only [Fin.val_succ, Fin.val_castSucc]
            rw [hv_m, hw_m, List.count_append, List.count_append, hcs, hcs, hτw] at h1
            omega
          · apply Fin.ext
            simp only [Fin.val_succ, Fin.val_castSucc, hc_eq, hτw, ↓reduceIte, Nat.add_zero]
        · simp only [hτw, ↓reduceIte]
          have hc1 : (cAt i.val).val + 1 ≤ k := by
            have hcn : (cAt (i.val + 1)).val ≤ k := by dsimp only [cAt]; exact hc_next
            rw [hc_eq] at hcn
            simp only [hτw, ↓reduceIte] at hcn
            omega
          have h1τ := hbal_z (i.val + 1) τ
          have h0τ := hbal_z i.val τ
          have h1w := hbal_z (i.val + 1) w[i.val]
          have h0w := hbal_z i.val w[i.val]
          rw [hv_m, hw_m, List.count_append, List.count_append, hcs, hcs] at h1τ h1w
          have hb_τ : (balAt i.val τ).val + 1 = (balAt (i.val + 1) τ).val := by
            simp only [↓reduceIte, show τ ≠ w[i.val] from hτw] at h1τ
            omega
          have hb_w : (balAt (i.val + 1) w[i.val]).val + 1 = (balAt i.val w[i.val]).val := by
            simp only [↓reduceIte, show w[i.val] ≠ τ from Ne.symm hτw] at h1w
            omega
          have hc_step : (cAt (i.val + 1)).val = (cAt i.val).val + 1 := by
            simp [hc_eq, hτw]
          refine ⟨by simpa using hc1, by simpa using hc_step,
            by have := (balAt (i.val + 1) τ).isLt; simpa using show (balAt i.val τ).val + 1 ≤ 2 * k by omega,
            by simp; omega, fun x => ?_⟩
          have hx1 := hbal_z (i.val + 1) x
          have hx0 := hbal_z i.val x
          rw [hv_m, hw_m, List.count_append, List.count_append, hcs, hcs] at hx1
          simp only [Fin.val_succ, Fin.val_castSucc] at hx1 ⊢
          by_cases hxτ : x = τ <;> by_cases hxw : x = w[i.val]
          · exfalso; exact hτw (hxτ.symm.trans hxw)
          · rw [hxτ] at hx1 ⊢
            simp only [↓reduceIte, hτw] at hx1 ⊢
            omega
          · rw [hxw] at hx1 ⊢
            simp only [Ne.symm hτw, ↓reduceIte] at hx1 ⊢
            omega
          · simp only [hxτ, ↓reduceIte] at hx1 ⊢
            simp only [hxw, ↓reduceIte] at hx1 ⊢
            omega
    · simp only [hamParikhNFA, decide_eq_true_eq, st]
      refine ⟨?_, ?_⟩
      · have hqs_end : qs ⟨w.length, by have := hv_len; omega⟩ =
            qs ⟨v.length, Nat.lt_succ_self v.length⟩ :=
          congrArg qs (Fin.ext hv_len.symm)
        rw [hqs_end]
        exact hqsAcc
      · intro x
        have hperm : v.Perm w := permWord_perm w a
        have hceq : v.count x = w.count x := hperm.count_eq x
        dsimp only [balAt]
        have hv_t : v.take w.length = v := List.take_of_length_le (by omega)
        have hw_t : w.take w.length = w := List.take_of_length_le (le_refl w.length)
        rw [hv_t, hw_t, hceq]
        simp

/-! ## Section 5: `MAX` Crossing Lemma, `[ADS25-E3]`, and Frontier NFA (`Section 7`) -/

/-- Left-to-right crossings of cut `m` (`a.idx i ≤ m < a.idx (i + 1)`) for jump sequence `a`. -/
def lrCrossings {n : ℕ} (a : JumpSeq n) (m : ℕ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun i : Fin (n + 1) => a.idx i.val ≤ m ∧ m < a.idx (i.val + 1))

/-- Right-to-left crossings of cut `m` (`a.idx (i + 1) ≤ m < a.idx i`) for jump sequence `a`. -/
def rlCrossings {n : ℕ} (a : JumpSeq n) (m : ℕ) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun i : Fin (n + 1) => a.idx (i.val + 1) ≤ m ∧ m < a.idx i.val)

/-- Count of predicate `p` over `0..u-1` via `List.countP`. -/
private def countRangeP (p : ℕ → Bool) (u : ℕ) : ℕ :=
  (List.range u).countP p

/-- Prefix conservation law: LR crossings up to `u` equal RL crossings up to `u` plus `[a.idx u > m]`. -/
private theorem lrCount_eq_rlCount_add {n : ℕ} (a : JumpSeq n) (m u : ℕ) :
    countRangeP (fun t => decide (a.idx t ≤ m ∧ m < a.idx (t + 1))) u =
      countRangeP (fun t => decide (a.idx (t + 1) ≤ m ∧ m < a.idx t)) u +
        if a.idx u ≤ m then 0 else 1 := by
  induction u with
  | zero => simp [countRangeP]
  | succ u ih =>
      simp only [countRangeP, List.range_succ, List.countP_append, List.countP_cons, List.countP_nil] at ih ⊢
      rw [ih]; simp only [decide_eq_true_eq]; split_ifs <;> omega

/-- `countP` / `filter` length on `List.range (n + 1)` equals filtered `Fin (n + 1)` cardinality. -/
private theorem fin_card_filter_eq_range_length (n : ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (Finset.univ.filter (fun i : Fin (n + 1) => p i.val)).card =
      ((List.range (n + 1)).filter (fun t => decide (p t))).length := by
  rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
  refine Finset.card_bij (fun i _ => i.val)
    (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
                    simp [List.mem_toFinset, hi, i.isLt])
    (fun _ _ _ _ h => Fin.ext h)
    (fun x hx => by simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq] at hx
                    exact ⟨⟨x, hx.1⟩, by simp [hx.2], rfl⟩)

/-- At any cut `m ≤ n`, `lrCrossings.card = rlCrossings.card + 1`. -/
theorem lr_card_eq_rl_card_add_one {n : ℕ} (a : JumpSeq n) {m : ℕ} (hm : m ≤ n) :
    (lrCrossings a m).card = (rlCrossings a m).card + 1 := by
  have h1 := fin_card_filter_eq_range_length n (fun t => a.idx t ≤ m ∧ m < a.idx (t + 1))
  have h2 := fin_card_filter_eq_range_length n (fun t => a.idx (t + 1) ≤ m ∧ m < a.idx t)
  simp only [← List.countP_eq_length_filter] at h1 h2
  have hlast : ¬ a.idx (n + 1) ≤ m := fun h => by rw [JumpSeq.idx_succ_n] at h; omega
  have hite : (if a.idx (n + 1) ≤ m then 0 else 1) = 1 := by
    simp only [ite_eq_right_iff]; exact fun h => False.elim (hlast h)
  have hrel := lrCount_eq_rlCount_add a m (n + 1); change countRangeP _ (n + 1) = countRangeP _ (n + 1) + _ at hrel
  rw [show (lrCrossings a m).card = countRangeP _ (n + 1) from h1,
    show (rlCrossings a m).card = countRangeP _ (n + 1) from h2, hrel, hite]

/-- **Lemma 7.3 (`MAX` Crossing Bound):**
If `jumpCostMAX a ≤ k` and `m ≤ n`, then `lrCrossings ≤ k + 1`, `rlCrossings ≤ k`,
and total crossings `≤ 2 * k + 1`. -/
theorem lemma7_3_crossings_le_2k_add_1 {n k : ℕ} (a : JumpSeq n) (hk : jumpCostMAX a ≤ k)
    {m : ℕ} (hm : m ≤ n) :
    (lrCrossings a m).card ≤ k + 1 ∧ (rlCrossings a m).card ≤ k ∧
      (lrCrossings a m).card + (rlCrossings a m).card ≤ 2 * k + 1 := by
  have hstep := (jumpCostMAX_le_iff a k).mp hk
  have hlr : (lrCrossings a m).card ≤ k + 1 := by
    let f : Fin (n + 1) → Fin (k + 1) := fun i =>
      if h : a.idx i.val ≤ m ∧ m < a.idx (i.val + 1) then
        ⟨a.idx (i.val + 1) - (m + 1), by
          have hi := hstep i; unfold stepJumpCost at hi; split_ifs at hi <;> omega⟩
      else ⟨0, Nat.zero_lt_succ k⟩
    have hinj : (lrCrossings a m).card ≤ (Finset.univ : Finset (Fin (k + 1))).card :=
      Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) fun i hi j hj heq => by
        have hhi := (Finset.mem_filter.mp hi).2; have hhj := (Finset.mem_filter.mp hj).2
        have hvi : (f i).val = a.idx (i.val + 1) - (m + 1) := by dsimp [f]; simp [hhi]
        have hvj : (f j).val = a.idx (j.val + 1) - (m + 1) := by dsimp [f]; simp [hhj]
        have hv : a.idx (i.val + 1) - (m + 1) = a.idx (j.val + 1) - (m + 1) := by
          rw [← hvi, ← hvj]; exact congrArg Fin.val heq
        exact Fin.ext (by have := a.idx_inj (by omega) (by omega) (by omega :
          a.idx (i.val + 1) = a.idx (j.val + 1)); omega)
    simpa [Fintype.card_fin] using hinj
  have hrel := lr_card_eq_rl_card_add_one a hm; omega

/-- **`[ADS25-E3]` Refutation 1 (Observation 7.23 `k - 1` Lag Bound):**
Even when `jumpCostMAX a ≤ k`, an LR crossing at cut `m` can have lag `m - a.idx t = k > k - 1`,
falsifying Observation 7.23's `k - 1` bound at both `k = 0` and `k = 1`. -/
theorem obs7_23_false_at_k0_and_k1 :
    (∃ a : JumpSeq 1, jumpCostMAX a ≤ 0 ∧ ∃ (i : Fin 2) (m : ℕ),
      a.idx i.val ≤ m ∧ m < a.idx (i.val + 1) ∧
      (m : ℤ) - (a.idx i.val : ℤ) > (0 : ℤ) - 1) ∧
    (∃ a : JumpSeq 2, jumpCostMAX a ≤ 1 ∧ ∃ (i : Fin 3) (m : ℕ),
      a.idx i.val ≤ m ∧ m < a.idx (i.val + 1) ∧
      (m : ℤ) - (a.idx i.val : ℤ) > (1 : ℤ) - 1) := by
  refine ⟨⟨JumpSeq.id 1, by simp, ⟨1, by omega⟩, 1, ?_⟩,
      ⟨JumpSeq.swapZeroOne 0, by decide, ⟨2, by omega⟩, 2, by decide⟩⟩
  dsimp only; rw [JumpSeq.idx_id, JumpSeq.idx_id]; omega

/-- Literal `Definition 7.19` deactivation on component sets WITHOUT removing `{jL, jR}` from
the surviving component (`S(k)` stays attached to `{jL, jR}` after `deactivate (jL, jR)`). -/
def rawDef719NoRemove (jL jR : Fin 4) (S : Fin 4 → Finset (Fin 4)) : Fin 4 → Finset (Fin 4) :=
  let u := S jL ∪ S jR
  fun x => if x = jL ∨ x = jR then {x} else if x ∈ u then u else S x

/-- **`[ADS25-E3]` Refutation 2 (Definition 7.19 Component Deactivation):**
Activating `(2, 3)` then calling `rawDef719NoRemove 1 2` leaves `3`'s component as `{1, 2, 3}`
instead of `{3}`, falsely retaining already-deactivated indices `1` and `2`. -/
theorem rawDef719NoRemove_false :
    let init : Fin 4 → Finset (Fin 4) := fun x => {x}
    let afterAct : Fin 4 → Finset (Fin 4) := fun x => if x = 2 ∨ x = 3 then {2, 3} else init x
    let afterDeact := rawDef719NoRemove 1 2 afterAct
    afterDeact 3 = {1, 2, 3} ∧ afterDeact 3 ≠ {3} := by
  decide

/-- State space of the repaired `max` frontier NFA (`Section 7` / `[ADS25-E3]`):
for `k = 0`, `Q`; for `k = k' + 1`, active `RL`-count `r ≤ k' + 1` and `(2k + 1)` crossing slots
storing `(state, lag)` with `lag ∈ {0, ..., k' + 1}`. -/
abbrev MaxState (Q : Type) : ℕ → Type
  | 0 => Q
  | k' + 1 => Fin (k' + 2) × (Fin (2 * k' + 3) → Option (Q × Fin (k' + 2)))

-- Finite-type instance for `MaxState Q k`.
noncomputable instance instFintypeMaxState {Q : Type} [Fintype Q] (k : ℕ) : Fintype (MaxState Q k) := by
  cases k with
  | zero => exact inferInstanceAs (Fintype Q)
  | succ k' => exact inferInstanceAs (Fintype (Fin (k' + 2) × (Fin (2 * k' + 3) → Option (Q × Fin (k' + 2)))))

-- Decidable equality instance for `MaxState Q k`.
noncomputable instance instDecidableEqMaxState {Q : Type} [DecidableEq Q] (k : ℕ) :
    DecidableEq (MaxState Q k) := by
  cases k with
  | zero => exact inferInstanceAs (DecidableEq Q)
  | succ k' => exact inferInstanceAs (DecidableEq (Fin (k' + 2) × (Fin (2 * k' + 3) → Option (Q × Fin (k' + 2)))))

/-- Exact state-space cardinality of `MaxState Q (k' + 1)`. -/
theorem maxFrontierNFA_card {Q : Type} [Fintype Q] (k' : ℕ) :
    Fintype.card (MaxState Q (k' + 1)) =
      (k' + 2) * (Fintype.card Q * (k' + 2) + 1) ^ (2 * k' + 3) := by
  simp [Fintype.card_prod, Fintype.card_option, Fintype.card_fin]

/-- Active-slot invariant for `MaxState Q (k' + 1)`: slots `< 2 * s.1 + 1` hold `some`, else `none`. -/
def maxValidSlots {Q : Type} {k' : ℕ}
    (s : Fin (k' + 2) × (Fin (2 * k' + 3) → Option (Q × Fin (k' + 2)))) : Prop :=
  ∀ j : Fin (2 * k' + 3), (s.2 j).isSome ↔ j.val < 2 * s.1.val + 1

/-- Advances a surviving crossing's lag by `1`, failing (`none`) on lag overflow past `k' + 1`. -/
def maxIncCell {Q : Type} {k' : ℕ} :
    Option (Q × Fin (k' + 2)) → Option (Q × Fin (k' + 2))
  | none => none
  | some (q, l) => if h : l.val + 1 < k' + 2 then some (q, ⟨l.val + 1, h⟩) else none

/-- Single-step transition predicate (`passLR`, `passRL`, `merge`, `split`) for `maxFrontierNFA` at
budget `k' + 1`. -/
def maxStepRel {Q α : Type} (A : RS59NFA Q α) (k' : ℕ)
    (s : Fin (k' + 2) × (Fin (2 * k' + 3) → Option (Q × Fin (k' + 2)))) (σ : α)
    (s' : Fin (k' + 2) × (Fin (2 * k' + 3) → Option (Q × Fin (k' + 2)))) : Prop :=
  maxValidSlots s ∧ maxValidSlots s' ∧
    ((∃ r : Fin (k' + 2), r.val ≤ s.1.val ∧ s'.1 = s.1 ∧
        ∃ q q' : Q, ∃ l : Fin (k' + 2),
          s.2 ⟨2 * r.val, by have := r.isLt; omega⟩ = some (q, l) ∧
          A.step q σ q' = true ∧
          s'.2 ⟨2 * r.val, by have := r.isLt; omega⟩ = some (q', ⟨0, Nat.zero_lt_succ _⟩) ∧
          ∀ j : Fin (2 * k' + 3), j.val ≠ 2 * r.val → s'.2 j = maxIncCell (s.2 j)) ∨
     (∃ r : Fin (k' + 1), r.val < s.1.val ∧ s'.1 = s.1 ∧
        ∃ q q' : Q, ∃ l : Fin (k' + 2),
          s.2 ⟨2 * r.val + 1, by have := r.isLt; omega⟩ = some (q, l) ∧
          A.step q' σ q = true ∧
          s'.2 ⟨2 * r.val + 1, by have := r.isLt; omega⟩ = some (q', ⟨0, Nat.zero_lt_succ _⟩) ∧
          ∀ j : Fin (2 * k' + 3), j.val ≠ 2 * r.val + 1 → s'.2 j = maxIncCell (s.2 j)) ∨
     (∃ r : Fin (k' + 1), r.val < s.1.val ∧ s'.1.val + 1 = s.1.val ∧
        ∃ q1 q2 : Q, ∃ l1 l2 : Fin (k' + 2),
          s.2 ⟨2 * r.val, by have := r.isLt; omega⟩ = some (q1, l1) ∧
          s.2 ⟨2 * r.val + 1, by have := r.isLt; omega⟩ = some (q2, l2) ∧
          A.step q1 σ q2 = true ∧
          ∀ j : Fin (2 * k' + 3),
            s'.2 j =
              if j.val < 2 * r.val then maxIncCell (s.2 j)
              else if hbd : j.val + 2 < 2 * k' + 3 then maxIncCell (s.2 ⟨j.val + 2, hbd⟩)
              else none) ∨
     (∃ r : Fin (k' + 1), r.val ≤ s.1.val ∧ s.1.val < k' + 1 ∧ s'.1.val = s.1.val + 1 ∧
        ∃ qIn qOut : Q,
          A.step qIn σ qOut = true ∧
          s'.2 ⟨2 * r.val + 1, by have := r.isLt; omega⟩ = some (qIn, ⟨0, Nat.zero_lt_succ _⟩) ∧
          s'.2 ⟨2 * r.val + 2, by have := r.isLt; omega⟩ = some (qOut, ⟨0, Nat.zero_lt_succ _⟩) ∧
          ∀ j : Fin (2 * k' + 3), j.val ≠ 2 * r.val + 1 → j.val ≠ 2 * r.val + 2 →
            s'.2 j =
              if j.val ≤ 2 * r.val then maxIncCell (s.2 j)
              else maxIncCell (s.2 ⟨j.val - 2, by have := j.isLt; omega⟩)))

/-- Repaired `max` frontier `RS59NFA` (`Theorem 7.24` / `[ADS25-E3]`): uses `MaxState Q k`
with repaired lag bound `≤ k` and component deactivation equivalence. -/
noncomputable def maxFrontierNFA {Q α : Type} (A : RS59NFA Q α) :
    (k : ℕ) → RS59NFA (MaxState Q k) α
  | 0 => A
  | k' + 1 =>
      { start := fun s =>
          @decide (maxValidSlots s ∧ s.1.val = 0 ∧
            match s.2 ⟨0, Nat.zero_lt_succ _⟩ with
            | some (q0, l0) => A.start q0 = true ∧ l0.val = 0
            | none => false) (Classical.propDecidable _)
        step := fun s σ s' => @decide (maxStepRel A k' s σ s') (Classical.propDecidable _)
        accept := fun s =>
          @decide (maxValidSlots s ∧ s.1.val = 0 ∧
            match s.2 ⟨0, Nat.zero_lt_succ _⟩ with
            | some (qf, _) => A.accept qf = true
            | none => false) (Classical.propDecidable _) }

/-- Consecutive jump-cost validity inside a fragment's `Fin n` index list. -/
private def maxChainOK {n : ℕ} (k : ℕ) : List (Fin n) → Prop
  | [] => True | [_] => True
  | x :: y :: rest => stepJumpCost (x.val + 1) (y.val + 1) ≤ k ∧ maxChainOK k (y :: rest)

/-- Head jump-cost validity from boundary `0` into the first element (for fragment `0`). -/
private def maxHeadCostOK {n : ℕ} (k : ℕ) : List (Fin n) → Prop | [] => True | x :: _ => x.val ≤ k

/-- Concatenation closure for `maxChainOK`. -/
private theorem maxChainOK_append {n : ℕ} (k : ℕ) (xs ys : List (Fin n))
    (hx : maxChainOK k xs) (hy : maxChainOK k ys)
    (hb : ∀ x y : Fin n, xs.getLast? = some x → ys.head? = some y →
      stepJumpCost (x.val + 1) (y.val + 1) ≤ k) :
    maxChainOK k (xs ++ ys) := by
  induction xs with
  | nil => simpa using hy
  | cons a rest ih =>
      cases rest with
      | nil =>
          cases ys with
          | nil => exact trivial
          | cons y ys' => exact ⟨hb a y rfl rfl, hy⟩
      | cons b rest' =>
          simp only [List.cons_append, maxChainOK] at hx ⊢
          exact ⟨hx.1, ih hx.2 (fun x y h1 h2 => hb x y (by simpa using h1) h2)⟩

/-- Indexing lemma for `maxChainOK`. -/
private theorem maxChainOK_getElem {n : ℕ} (k : ℕ) (xs : List (Fin n)) (hok : maxChainOK k xs)
    (j : ℕ) (hj : j + 1 < xs.length) :
    stepJumpCost (xs[j].val + 1) (xs[j + 1].val + 1) ≤ k := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons a rest ih =>
      cases rest with
      | nil => simp at hj
      | cons b rest' =>
          simp only [maxChainOK] at hok
          cases j with | zero => exact hok.1 | succ j' => exact ih hok.2 j' (by simpa using hj)

/-- Contiguous frontier fragment tracking visited tape positions `elems ⊆ {0..m-1}`. -/
private structure MaxFrag {Q α : Type} (A : RS59NFA Q α) (k' : ℕ) (w : List α) where
  elems : List (Fin w.length)
  qIn : Q
  qOut : Q
  reach : A.reaches qIn (elems.map fun x => w[x.val]'x.isLt) qOut
  chainOK : maxChainOK (k' + 1) elems

/-- Left-1-based tape index (`0` if empty) / Right-1-based tape index (`0` if empty). -/
private def MaxFrag.firstIdx1 {Q α : Type} {A : RS59NFA Q α} {k' : ℕ} {w : List α}
    (f : MaxFrag A k' w) : ℕ := match f.elems with | [] => 0 | x :: _ => x.val + 1
/-- Right-1-based tape index of a fragment's exit (`0` if empty). -/
private def MaxFrag.lastIdx1 {Q α : Type} {A : RS59NFA Q α} {k' : ℕ} {w : List α}
    (f : MaxFrag A k' w) : ℕ := match f.elems.getLast? with | none => 0 | some x => x.val + 1

/-- Soundness invariant linking active slots at cut `m` to fragment list `frags`. -/
private def MaxCutInv {Q α : Type} (A : RS59NFA Q α) (k' : ℕ) (w : List α) (m : ℕ)
    (s : Fin (k' + 2) × (Fin (2 * k' + 3) → Option (Q × Fin (k' + 2))))
    (frags : List (MaxFrag A k' w)) : Prop :=
  maxValidSlots s ∧ frags.length = s.1.val + 1 ∧
  (frags.flatMap (fun f => f.elems.map Fin.val)).Perm (List.range m) ∧
  (∀ f : MaxFrag A k' w, f ∈ frags → ∀ x ∈ f.elems, x.val < m) ∧
  (∀ _ : 0 < frags.length, A.start frags[0].qIn = true ∧ maxHeadCostOK (k' + 1) frags[0].elems) ∧
  (∀ i : ℕ, (hi : i < frags.length) → ∀ h2 : 2 * i < 2 * k' + 3,
    ∃ lR : Fin (k' + 2), s.2 ⟨2 * i, h2⟩ = some (frags[i].qOut, lR) ∧
      lR.val + frags[i].lastIdx1 = m) ∧
  (∀ i : ℕ, (hi : i + 1 < frags.length) → ∀ h1 : 2 * i + 1 < 2 * k' + 3,
    frags[i + 1].elems ≠ [] ∧ ∃ lL : Fin (k' + 2),
      s.2 ⟨2 * i + 1, h1⟩ = some (frags[i + 1].qIn, lL) ∧ lL.val + frags[i + 1].firstIdx1 = m)

/-- Single shared helper advancing any unchanged or shifted slot via `maxIncCell`. -/
private theorem maxIncSlot_step {Q : Type} {k' : ℕ}
    {s s' : Fin (k' + 2) × (Fin (2 * k' + 3) → Option (Q × Fin (k' + 2)))}
    {j j' : Fin (2 * k' + 3)} {q q' : Q} {idx idx' m : ℕ}
    (hval : maxValidSlots s') (hj'_lt : j'.val < 2 * s'.1.val + 1)
    (hcell : s'.2 j' = maxIncCell (s.2 j))
    (hprev : ∃ l : Fin (k' + 2), s.2 j = some (q, l) ∧ l.val + idx = m)
    (hq : q' = q) (hidx : idx' = idx) :
    ∃ l' : Fin (k' + 2), s'.2 j' = some (q', l') ∧ l'.val + idx' = m + 1 := by
  subst hq hidx; rcases hprev with ⟨l, hsj, hsum⟩; rw [hsj] at hcell
  have his : (s'.2 j').isSome = true := (hval j').mpr hj'_lt
  dsimp only [maxIncCell] at hcell
  split_ifs at hcell with hinc
  · exact ⟨⟨l.val + 1, hinc⟩, hcell, by dsimp only; omega⟩
  · rw [hcell] at his; simp at his

/-- Bridge from `lastIdx1`/`firstIdx1` + lag to `stepJumpCost`. -/
private theorem max_step_of_lag {n : ℕ} (k' : ℕ) (xs : List (Fin n)) (m : ℕ) (hlt : ∀ x ∈ xs, x.val < m) :
    (m - xs.getLast?.elim 0 (fun x => x.val + 1) ≤ k' + 1 →
      (xs = [] → m ≤ k' + 1) ∧ (∀ x : Fin n, xs.getLast? = some x → stepJumpCost (x.val + 1) (m + 1) ≤ k' + 1)) ∧
    (m - xs.head?.elim 0 (fun x => x.val + 1) ≤ k' + 1 →
      ∀ x : Fin n, xs.head? = some x → stepJumpCost (m + 1) (x.val + 1) ≤ k' + 1) := by
  refine ⟨fun hlag => ⟨fun h => by rw [h] at hlag; simpa using hlag, fun x hx => ?_⟩, fun hlag x hx => ?_⟩
  · have := hlt x (List.mem_of_getLast? hx); simp only [hx, Option.elim_some] at hlag
    unfold stepJumpCost; split_ifs <;> omega
  · cases xs with | nil => simp at hx | cons a _ =>
      simp only [List.head?_cons, Option.some.injEq] at hx; subst hx
      have := hlt a (by simp); simp only [List.head?_cons, Option.elim_some] at hlag
      unfold stepJumpCost; split_ifs <;> omega

/-- Universal splice permutation helper covering `set`, `merge`, and `split` around element `m`. -/
private theorem perm_flatMap_splice {α : Type} (l mid L R : List α) (f : α → List ℕ) (m : ℕ)
    (y : α) (hy : (f y).Perm (m :: mid.flatMap f)) (hl : l = L ++ mid ++ R)
    (hP : (l.flatMap f).Perm (List.range m)) :
    ((L ++ y :: R).flatMap f).Perm (List.range (m + 1)) := by
  rw [List.range_succ]; refine List.Perm.trans ?_ (hP.append_right [m]); rw [List.perm_iff_count]; intro z
  have h1 : l.flatMap f = L.flatMap f ++ mid.flatMap f ++ R.flatMap f := by
    conv_lhs => rw [hl]; rw [List.flatMap_append, List.flatMap_append]
  have h2 : (L ++ y :: R).flatMap f = L.flatMap f ++ f y ++ R.flatMap f := by
    rw [List.flatMap_append, List.flatMap_cons, List.append_assoc]
  rw [h2, h1]; simp only [List.count_append, hy.count_eq z, List.count_cons, List.count_nil]; omega

/-- One-element list splice identity. -/
private theorem list_splice_one {α : Type} (l : List α) {r : ℕ} (hr : r < l.length) :
    l = l.take r ++ [l[r]] ++ l.drop (r + 1) := by
  have h := List.take_append_drop r l; rw [List.drop_eq_getElem_cons hr] at h
  rw [List.append_assoc]; simp only [List.cons_append, List.nil_append]; exact h.symm

/-- Two-element list splice identity. -/
private theorem list_splice_two {α : Type} (l : List α) {r : ℕ} (hr1 : r + 1 < l.length) :
    l = l.take r ++ [l[r], l[r + 1]] ++ l.drop (r + 2) := by
  have h := List.take_append_drop r l
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hr1] at h
  rw [List.append_assoc]; simp only [List.cons_append, List.nil_append]; exact h.symm

/-- Combined length and lookup lemmas for `l.take p ++ x :: l.drop q`. -/
private theorem list_getElem_take_drop {α : Type} (l : List α) {p q : ℕ} (hp : p ≤ l.length) (x : α) :
    (l.take p ++ x :: l.drop q).length = p + 1 + (l.length - q) ∧
    (∀ (i : ℕ) (hi1 : i < p) (hi2 : i < (l.take p ++ x :: l.drop q).length),
      (l.take p ++ x :: l.drop q)[i]'hi2 = l[i]'(by omega)) ∧
    (∀ (hi : p < (l.take p ++ x :: l.drop q).length), (l.take p ++ x :: l.drop q)[p]'hi = x) ∧
    (∀ (i : ℕ) (_hgt : p < i) (hi1 : i < (l.take p ++ x :: l.drop q).length)
      (hi2 : q + (i - (p + 1)) < l.length),
      (l.take p ++ x :: l.drop q)[i]'hi1 = l[q + (i - (p + 1))]'hi2) := by
  have htk : (l.take p).length = p := List.length_take_of_le hp
  refine ⟨by simp [htk, List.length_drop]; omega, fun i hi1 hi2 => ?_, fun hi => ?_, fun i _ hi1 hi2 => ?_⟩
  · rw [List.getElem_append_left (by omega), List.getElem_take]
  · rw [List.getElem_append_right (by omega)]; simp only [htk, Nat.sub_self, List.getElem_cons_zero]
  · rw [List.getElem_append_right (by omega)]
    simp only [htk, show i - p = (i - (p + 1)) + 1 by omega, List.getElem_cons_succ, List.getElem_drop]

/-- Preserves `x.val < m + 1` across spliced `frags.take a ++ newF :: frags.drop b`. -/
private theorem max_eltLt_splice {Q α : Type} {A : RS59NFA Q α} {k' : ℕ} {w : List α}
    (frags : List (MaxFrag A k' w)) (m a b : ℕ) (newF : MaxFrag A k' w)
    (hEltLt : ∀ f ∈ frags, ∀ x ∈ f.elems, x.val < m) (hnew : ∀ x ∈ newF.elems, x.val < m + 1) :
    ∀ f ∈ frags.take a ++ newF :: frags.drop b, ∀ x ∈ f.elems, x.val < m + 1 := by
  intro f hf x hx; simp only [List.mem_append, List.mem_cons] at hf; rcases hf with h1 | rfl | h2
  · exact Nat.lt_succ_of_lt (hEltLt f (List.mem_of_mem_take h1) x hx)
  · exact hnew x hx
  · exact Nat.lt_succ_of_lt (hEltLt f (List.mem_of_mem_drop h2) x hx)

/-- Shared right-slot step across `frags'[i] = frags[j]`. -/
private theorem maxIncSlot_R {Q α : Type} {A : RS59NFA Q α} {k' : ℕ} {w : List α}
    {s s' : Fin (k' + 2) × (Fin (2 * k' + 3) → Option (Q × Fin (k' + 2)))}
    {frags frags' : List (MaxFrag A k' w)} {i j m : ℕ}
    (hval : maxValidSlots s') (hi : i < frags'.length) (h2 : 2 * i < 2 * k' + 3)
    (hlen : frags'.length = s'.1.val + 1) (hj : 2 * j < 2 * k' + 3) (hj_len : j < frags.length)
    (hcell : s'.2 ⟨2 * i, h2⟩ = maxIncCell (s.2 ⟨2 * j, hj⟩))
    (hR : ∀ u, (hu_len : u < frags.length) → ∀ hu : 2 * u < 2 * k' + 3,
      ∃ lR : Fin (k' + 2), s.2 ⟨2 * u, hu⟩ = some (frags[u].qOut, lR) ∧ lR.val + frags[u].lastIdx1 = m)
    (heq : frags'[i]'hi = frags[j]'hj_len) :
    ∃ lR : Fin (k' + 2), s'.2 ⟨2 * i, h2⟩ = some ((frags'[i]'hi).qOut, lR) ∧
      lR.val + (frags'[i]'hi).lastIdx1 = m + 1 :=
  maxIncSlot_step hval (by dsimp only; omega) hcell (hR j hj_len hj)
    (congrArg MaxFrag.qOut heq) (congrArg MaxFrag.lastIdx1 heq)

/-- Shared left-slot step across `frags'[i + 1] = frags[j + 1]`. -/
private theorem maxIncSlot_L {Q α : Type} {A : RS59NFA Q α} {k' : ℕ} {w : List α}
    {s s' : Fin (k' + 2) × (Fin (2 * k' + 3) → Option (Q × Fin (k' + 2)))}
    {frags frags' : List (MaxFrag A k' w)} {i j m : ℕ}
    (hval : maxValidSlots s') (hi : i + 1 < frags'.length) (h1 : 2 * i + 1 < 2 * k' + 3)
    (hlen : frags'.length = s'.1.val + 1) (hj : 2 * j + 1 < 2 * k' + 3) (hj_len : j + 1 < frags.length)
    (hcell : s'.2 ⟨2 * i + 1, h1⟩ = maxIncCell (s.2 ⟨2 * j + 1, hj⟩))
    (hL : ∀ u, (hu_len : u + 1 < frags.length) → ∀ hu : 2 * u + 1 < 2 * k' + 3,
      frags[u + 1].elems ≠ [] ∧ ∃ lL : Fin (k' + 2),
        s.2 ⟨2 * u + 1, hu⟩ = some (frags[u + 1].qIn, lL) ∧ lL.val + frags[u + 1].firstIdx1 = m)
    (heq : frags'[i + 1]'hi = frags[j + 1]'hj_len) :
    (frags'[i + 1]'hi).elems ≠ [] ∧ ∃ lL : Fin (k' + 2),
      s'.2 ⟨2 * i + 1, h1⟩ = some ((frags'[i + 1]'hi).qIn, lL) ∧ lL.val + (frags'[i + 1]'hi).firstIdx1 = m + 1 :=
  ⟨by rw [heq]; exact (hL j hj_len hj).1, maxIncSlot_step hval (by dsimp only; omega) hcell
    (hL j hj_len hj).2 (congrArg MaxFrag.qIn heq) (congrArg MaxFrag.firstIdx1 heq)⟩

/-- Soundness of `maxFrontierNFA`: an accepting run yields a valid `JumpSeq` with `jumpCostMAX ≤ k' + 1`. -/
private theorem maxFrontierNFA_sound {Q α : Type} (A : RS59NFA Q α) (k' : ℕ) (w : List α) :
    (maxFrontierNFA A (k' + 1)).accepts w → jfaAcceptsMAX A (k' + 1) w := by
  intro hacc; rw [nfa_accepts_iff_isNFARun] at hacc; obtain ⟨st, hStart, hStep, hAcc⟩ := hacc
  dsimp only [maxFrontierNFA] at hStart hStep hAcc
  simp only [@decide_eq_true_iff _ (Classical.propDecidable _)] at hStart hStep hAcc
  have hInv : ∀ (m : ℕ) (hm : m ≤ w.length),
      ∃ frags : List (MaxFrag A k' w), MaxCutInv A k' w m (st ⟨m, Nat.lt_succ_of_le hm⟩) frags := by
    intro m hm; induction m with
    | zero =>
        obtain ⟨hVal, hs1, hslot⟩ := hStart
        cases h0 : (st ⟨0, Nat.lt_succ_of_le (Nat.zero_le _)⟩).2 ⟨0, Nat.zero_lt_succ _⟩ with
        | none => change (st 0).2 ⟨0, Nat.zero_lt_succ _⟩ = none at h0; rw [h0] at hslot; simp at hslot
        | some ql =>
            rcases ql with ⟨q0, l0⟩
            change (st 0).2 ⟨0, Nat.zero_lt_succ _⟩ = some (q0, l0) at h0; rw [h0] at hslot
            refine ⟨[⟨[], q0, q0, (RS59NFA.reaches_nil A q0 q0).mpr rfl, trivial⟩], hVal,
              by simp [hs1], by simp, by simp, fun _ => ⟨hslot.1, trivial⟩, ?_, fun _ hi => by simp at hi⟩
            intro i hi _; have hi0 : i = 0 := by simp at hi; exact hi
            subst hi0; exact ⟨l0, h0, by simp [MaxFrag.lastIdx1, hslot.2]⟩
    | succ m ih =>
        obtain ⟨frags, hVal, hLen, hPerm, hEltLt, hHead, hR, hL⟩ := ih (by omega)
        have hstep_m : maxStepRel A k' (st ⟨m, Nat.lt_succ_of_le (by omega)⟩) w[m]
            (st ⟨m + 1, Nat.lt_succ_of_le hm⟩) := hStep ⟨m, hm⟩
        rcases hstep_m with ⟨_, hVal', hCases⟩; let pFin : Fin w.length := ⟨m, hm⟩
        rcases hCases with hPassLR | hPassRL | hMerge | hSplit
        · rcases hPassLR with ⟨r, hr, hs1eq, q, q', l, hq, hAstep, hq', hRest⟩
          have hs1v := congrArg Fin.val hs1eq; have hr_lt : r.val < frags.length := by omega
          rcases hR r.val hr_lt (by have := r.isLt; omega) with ⟨lR, hlR_eq, hlag_eq⟩
          rw [hq] at hlR_eq; rcases Prod.mk.inj (Option.some.inj hlR_eq) with ⟨hq'_eq, hl_eq⟩
          have hstep_add := (max_step_of_lag k' frags[r.val].elems m (hEltLt _ (List.getElem_mem hr_lt))).1 (by
            have := lR.isLt; dsimp only [MaxFrag.lastIdx1] at hlag_eq
            cases hgl : frags[r.val].elems.getLast? <;> simp_all <;> omega)
          let newFrag : MaxFrag A k' w :=
            { elems := frags[r.val].elems ++ [pFin], qIn := frags[r.val].qIn, qOut := q',
              reach := by
                rw [List.map_append]; exact (RS59NFA.reaches_snoc A _ _ _ _).mpr
                  ⟨frags[r.val].qOut, frags[r.val].reach, by rw [← hq'_eq]; exact hAstep⟩
              chainOK := maxChainOK_append (k' + 1) frags[r.val].elems [pFin] frags[r.val].chainOK
                trivial (fun x y h1 h2 => by simp at h2; subst h2; exact hstep_add.2 x h1) }
          have hset_eq := List.set_eq_take_cons_drop newFrag hr_lt
          have hlen' : (frags.set r.val newFrag).length =
              (st ⟨m + 1, Nat.lt_succ_of_le hm⟩).1.val + 1 := by simp [hLen, hs1v]
          refine ⟨frags.set r.val newFrag, hVal', hlen', ?_, ?_, ?_, ?_, ?_⟩
          · rw [hset_eq]; exact perm_flatMap_splice frags [frags[r.val]] (frags.take r.val)
              (frags.drop (r.val + 1)) (fun f => f.elems.map Fin.val) m newFrag
              (by simp [newFrag, pFin])
              (list_splice_one frags hr_lt) hPerm
          · rw [hset_eq]; refine max_eltLt_splice frags m r.val (r.val + 1) newFrag hEltLt fun x hx => ?_
            simp only [newFrag, List.mem_append, List.mem_singleton] at hx
            rcases hx with hx' | rfl; · exact Nat.lt_succ_of_lt (hEltLt _ (List.getElem_mem hr_lt) x hx')
            · simp [pFin]
          · intro _; by_cases hr0 : r.val = 0
            · have hg0 : (frags.set r.val newFrag)[0]'(by simp; omega) = newFrag := by
                simp [hr0, List.getElem_set_self]
              rw [hg0]; refine ⟨by simp [newFrag, hr0]; exact (hHead (by omega)).1, ?_⟩
              cases hfe : frags[0].elems with
              | nil => simpa [newFrag, hr0, hfe, maxHeadCostOK] using hstep_add.1 (by simp only [hr0, hfe])
              | cons _ _ => have := (hHead (by omega)).2; simpa [newFrag, hr0, hfe, maxHeadCostOK] using this
            · simp only [List.getElem_set_ne (by omega : r.val ≠ 0)]; exact hHead (by omega)
          · intro i hi h2; by_cases hir : i = r.val
            · simp only [hir, List.getElem_set_self, newFrag, pFin]
              exact ⟨⟨0, Nat.zero_lt_succ _⟩, hq', by simp [MaxFrag.lastIdx1]⟩
            · exact maxIncSlot_R hVal' hi h2 hlen' h2 (by simp only [List.length_set] at hi; omega)
                (hRest ⟨2 * i, h2⟩ (by dsimp only; omega)) hR (List.getElem_set_ne (by omega) _)
          · intro i hi h1; simp only [List.length_set] at hi; have hne := (hL i hi h1).1
            by_cases hir : i + 1 = r.val
            · have hg : (frags.set r.val newFrag)[i + 1] = newFrag := by simp [hir, List.getElem_set_self]
              have hfirst : newFrag.firstIdx1 = frags[i + 1].firstIdx1 := by
                cases he : frags[i + 1].elems with
                | nil => exact False.elim (hne he) | cons _ _ => simp [MaxFrag.firstIdx1, newFrag, ← hir, he]
              rw [hg]; exact ⟨by simp [newFrag], maxIncSlot_step hVal' (by dsimp only; omega)
                (hRest ⟨2 * i + 1, h1⟩ (by dsimp only; omega)) (hL i hi h1).2 (by simp [newFrag, hir]) hfirst⟩
            · exact maxIncSlot_L hVal' (by simp; exact hi) h1 hlen' h1 hi
                (hRest ⟨2 * i + 1, h1⟩ (by dsimp only; omega)) hL (List.getElem_set_ne (by omega) _)
        · rcases hPassRL with ⟨r, hr, hs1eq, q, q', l, hq, hAstep, hq', hRest⟩
          have hs1v := congrArg Fin.val hs1eq; have hr1_lt : r.val + 1 < frags.length := by omega
          obtain ⟨hne, lL, hlL_eq, hlag_eq⟩ := hL r.val hr1_lt (by have := r.isLt; omega)
          rw [hq] at hlL_eq; rcases Prod.mk.inj (Option.some.inj hlL_eq) with ⟨hq_eq, hl_eq⟩
          have hstep_add := (max_step_of_lag k' frags[r.val + 1].elems m (hEltLt _ (List.getElem_mem hr1_lt))).2 (by
            have := lL.isLt; dsimp only [MaxFrag.firstIdx1] at hlag_eq
            (cases hfe : frags[r.val + 1].elems <;> simp_all); omega)
          let newFrag : MaxFrag A k' w :=
            { elems := pFin :: frags[r.val + 1].elems, qIn := q', qOut := frags[r.val + 1].qOut,
              reach := by rw [List.map_cons, RS59NFA.reaches_cons]
                          exact ⟨frags[r.val + 1].qIn, by rw [← hq_eq]; exact hAstep, frags[r.val + 1].reach⟩
              chainOK := maxChainOK_append (k' + 1) [pFin] frags[r.val + 1].elems trivial
                frags[r.val + 1].chainOK (fun x y h1 h2 => by simp at h1; subst h1; exact hstep_add y h2) }
          have hset_eq := List.set_eq_take_cons_drop newFrag hr1_lt
          have hlen' : (frags.set (r.val + 1) newFrag).length =
              (st ⟨m + 1, Nat.lt_succ_of_le hm⟩).1.val + 1 := by simp [hLen, hs1v]
          refine ⟨frags.set (r.val + 1) newFrag, hVal', hlen', ?_, ?_, ?_, ?_, ?_⟩
          · rw [hset_eq]; exact perm_flatMap_splice frags [frags[r.val + 1]] (frags.take (r.val + 1))
              (frags.drop (r.val + 2)) (fun f => f.elems.map Fin.val) m newFrag
              (by simp [newFrag, pFin]) (list_splice_one frags hr1_lt) hPerm
          · rw [hset_eq]; refine max_eltLt_splice frags m (r.val + 1) (r.val + 2) newFrag hEltLt fun x hx => ?_
            simp only [newFrag, List.mem_cons] at hx; rcases hx with rfl | hx'; · simp [pFin]
            · exact Nat.lt_succ_of_lt (hEltLt _ (List.getElem_mem hr1_lt) x hx')
          · intro _; rw [List.getElem_set_ne (by omega : r.val + 1 ≠ 0) _]; exact hHead (by omega)
          · intro i hi h2; simp only [List.length_set] at hi
            by_cases hir : i = r.val + 1
            · have hg : (frags.set (r.val + 1) newFrag)[i] = newFrag := by simp [hir, List.getElem_set_self]
              have hlast : newFrag.lastIdx1 = frags[i].lastIdx1 := by
                cases he : frags[i].elems with
                | nil => exact False.elim (hne (by simp only [← hir, he]))
                | cons _ _ => simp [MaxFrag.lastIdx1, newFrag, ← hir, he, List.getLast?_cons_cons]
              rw [hg]; exact maxIncSlot_step hVal' (by dsimp only; omega)
                (hRest ⟨2 * i, h2⟩ (by dsimp only; omega)) (hR i hi h2) (by simp [newFrag, hir]) hlast
            · exact maxIncSlot_R hVal' (by simp; exact hi) h2 hlen' h2 hi
                (hRest ⟨2 * i, h2⟩ (by dsimp only; omega)) hR (List.getElem_set_ne (by omega) _)
          · intro i hi h1; by_cases hir : i = r.val
            · simp only [hir, List.getElem_set_self, newFrag, pFin]
              exact ⟨by simp, ⟨0, Nat.zero_lt_succ _⟩, hq', by simp [MaxFrag.firstIdx1]⟩
            · exact maxIncSlot_L hVal' hi h1 hlen' h1 (by simp only [List.length_set] at hi; omega)
                (hRest ⟨2 * i + 1, h1⟩ (by dsimp only; omega)) hL (List.getElem_set_ne (by omega) _)
        · rcases hMerge with ⟨r, hr, hs1eq, q1, q2, l1, l2, hq1, hq2, hAstep, hRest⟩
          have hr1_lt : r.val + 1 < frags.length := by omega
          obtain ⟨lR, hlR_eq, hlag1_eq⟩ := hR r.val (by omega) (by have := r.isLt; omega)
          obtain ⟨hne2, lL, hlL_eq, hlag2_eq⟩ := hL r.val hr1_lt (by have := r.isLt; omega)
          rw [hq1] at hlR_eq; rcases Prod.mk.inj (Option.some.inj hlR_eq) with ⟨hq1_eq, hl1_eq⟩
          rw [hq2] at hlL_eq; rcases Prod.mk.inj (Option.some.inj hlL_eq) with ⟨hq2_eq, hl2_eq⟩
          have hstep1 := (max_step_of_lag k' frags[r.val].elems m (hEltLt _ (List.getElem_mem _))).1 (by
            have := lR.isLt; dsimp only [MaxFrag.lastIdx1] at hlag1_eq
            cases hgl : frags[r.val].elems.getLast? <;> simp_all <;> omega)
          have hstep2 := (max_step_of_lag k' frags[r.val + 1].elems m (hEltLt _ (List.getElem_mem hr1_lt))).2 (by
            have := lL.isLt; dsimp only [MaxFrag.firstIdx1] at hlag2_eq
            (cases hfe : frags[r.val + 1].elems <;> simp_all); omega)
          let mFrag : MaxFrag A k' w :=
            { elems := frags[r.val].elems ++ pFin :: frags[r.val + 1].elems,
              qIn := frags[r.val].qIn, qOut := frags[r.val + 1].qOut,
              reach := by
                rw [List.map_append, List.map_cons]; exact (RS59NFA.reaches_append A _ _ _ _).mpr
                  ⟨frags[r.val].qOut, frags[r.val].reach, (RS59NFA.reaches_cons A _ _ _ _).mpr
                    ⟨frags[r.val + 1].qIn, by rw [← hq1_eq, ← hq2_eq]; exact hAstep, frags[r.val + 1].reach⟩⟩
              chainOK := maxChainOK_append (k' + 1) frags[r.val].elems (pFin :: frags[r.val + 1].elems)
                frags[r.val].chainOK (maxChainOK_append (k' + 1) [pFin] frags[r.val + 1].elems
                  trivial frags[r.val + 1].chainOK (fun x y h1 h2 => by simp at h1; subst h1; exact hstep2 y h2))
                (fun x y h1 h2 => by simp at h2; subst h2; exact hstep1.2 x h1) }
          let newFrags := frags.take r.val ++ mFrag :: frags.drop (r.val + 2)
          obtain ⟨hlen_raw, hget_lt, hget_eq, hget_gt⟩ :=
            list_getElem_take_drop frags (p := r.val) (q := r.val + 2) (by omega) mFrag
          have hlen_new : newFrags.length = frags.length - 1 := by dsimp [newFrags]; omega
          have hlen' : newFrags.length = (st ⟨m + 1, Nat.lt_succ_of_le hm⟩).1.val + 1 := by omega
          refine ⟨newFrags, hVal', hlen', ?_, ?_, ?_, ?_, ?_⟩
          · refine perm_flatMap_splice frags [frags[r.val], frags[r.val + 1]] (frags.take r.val)
              (frags.drop (r.val + 2)) (fun f => f.elems.map Fin.val) m mFrag (by
                simp only [mFrag, List.map_append, List.map_cons, List.flatMap_cons, List.flatMap_nil,
                  List.append_nil, pFin]; exact List.perm_middle) (list_splice_two frags hr1_lt) hPerm
          · refine max_eltLt_splice frags m r.val (r.val + 2) mFrag hEltLt fun x hx => ?_
            simp only [mFrag, List.mem_append, List.mem_cons] at hx; rcases hx with hx1 | rfl | hx2
            · exact Nat.lt_succ_of_lt (hEltLt _ (List.getElem_mem _) x hx1)
            · simp [pFin]
            · exact Nat.lt_succ_of_lt (hEltLt _ (List.getElem_mem hr1_lt) x hx2)
          · intro h0; by_cases hr0 : r.val = 0
            · have hg0 : newFrags[0]'h0 = mFrag := by
                have h := hget_eq (by rw [hlen_raw]; omega); dsimp [newFrags]; simp only [hr0] at h ⊢; exact h
              rw [hg0]; refine ⟨by simp [mFrag, hr0]; exact (hHead (by omega)).1, ?_⟩
              cases he1 : frags[0].elems with
              | nil => simpa [mFrag, hr0, he1, maxHeadCostOK] using hstep1.1 (by simp only [hr0, he1])
              | cons _ _ => have := (hHead (by omega)).2; simpa [mFrag, hr0, he1, maxHeadCostOK] using this
            · rw [show newFrags[0]'h0 = frags[0]'(by omega) from hget_lt 0 (by omega) _]; exact hHead (by omega)
          · intro i hi h2; by_cases hlt : i < r.val
            · have hcell := hRest ⟨2 * i, h2⟩; simp only [show 2 * i < 2 * r.val by omega, ↓reduceIte] at hcell
              exact maxIncSlot_R hVal' hi h2 hlen' h2 (by omega) hcell hR (hget_lt i hlt hi)
            · have hbd : 2 * i + 2 < 2 * k' + 3 := by omega
              have hcell := hRest ⟨2 * i, h2⟩
              simp only [show ¬ 2 * i < 2 * r.val by omega, hbd, ↓reduceIte, ↓reduceDIte] at hcell
              rcases lt_or_eq_of_le (show r.val ≤ i by omega) with hgt | heq
              · have heq' : newFrags[i]'hi = frags[i + 1]'(by omega) := by
                  have := hget_gt i hgt hi (by omega)
                  simp only [show r.val + 2 + (i - (r.val + 1)) = i + 1 by omega] at this; exact this
                exact maxIncSlot_R hVal' hi h2 hlen' hbd (by omega) hcell hR heq'
              · have hg : newFrags[i] = mFrag := by simp only [← heq]; exact hget_eq _
                have hpair : newFrags[i].qOut = frags[i + 1].qOut ∧
                    newFrags[i].lastIdx1 = frags[i + 1].lastIdx1 := by
                  rw [hg]; simp only [mFrag, MaxFrag.lastIdx1, ← heq]
                  rw [List.getLast?_append_of_ne_nil _ (by simp)]
                  cases he2 : frags[r.val + 1].elems with
                  | nil => exact False.elim (hne2 he2)
                  | cons _ _ => simp
                exact maxIncSlot_step hVal' (by dsimp only; omega) hcell (hR (i + 1) (by omega) hbd) hpair.1 hpair.2
          · intro i hi h1; by_cases hlt : i < r.val
            · have hcell := hRest ⟨2 * i + 1, h1⟩; simp only [show 2 * i + 1 < 2 * r.val by omega, ↓reduceIte] at hcell
              have hne_i := (hL i (by omega) h1).1
              rcases lt_or_eq_of_le (show i + 1 ≤ r.val by omega) with hlt' | heq
              · exact maxIncSlot_L hVal' hi h1 hlen' h1 (by omega) hcell hL (hget_lt (i + 1) hlt' hi)
              · have hg : newFrags[i + 1] = mFrag := by simp only [heq]; exact hget_eq _
                rw [hg]; refine ⟨by
                  simp only [mFrag]
                  cases he0 : frags[r.val].elems with
                  | nil => exact False.elim (hne_i (by simp only [heq, he0]))
                  | cons _ _ => simp, ?_⟩
                have hfirst : mFrag.firstIdx1 = frags[i + 1].firstIdx1 := by
                  simp only [MaxFrag.firstIdx1, mFrag, ← heq]
                  cases he1 : frags[i + 1].elems with
                  | nil => exact False.elim (hne_i he1)
                  | cons _ _ => simp
                exact maxIncSlot_step hVal' (by dsimp only; omega) hcell (hL i (by omega) h1).2
                  (by simp [mFrag, heq]) hfirst
            · have hbd : (2 * i + 1) + 2 < 2 * k' + 3 := by omega
              have hcell := hRest ⟨2 * i + 1, h1⟩
              simp only [show ¬ 2 * i + 1 < 2 * r.val by omega, hbd, ↓reduceIte, ↓reduceDIte] at hcell
              have hget : newFrags[i + 1]'hi = frags[i + 2]'(by omega) := by
                have := hget_gt (i + 1) (by omega) hi (by omega)
                simp only [show r.val + 2 + (i + 1 - (r.val + 1)) = i + 2 by omega] at this; exact this
              exact maxIncSlot_L hVal' hi h1 hlen' hbd (by omega) hcell hL hget
        · rcases hSplit with ⟨r, hr, hltK, hs1eq, qIn, qOut, hAstep, hqIn, hqOut, hRest⟩
          have hr_lt : r.val < frags.length := by omega
          let sFrag : MaxFrag A k' w :=
            { elems := [pFin], qIn := qIn, qOut := qOut,
              reach := by rw [List.map_singleton, RS59NFA.reaches_cons]; exact ⟨qOut, hAstep, rfl⟩
              chainOK := trivial }
          let newFrags := frags.take (r.val + 1) ++ sFrag :: frags.drop (r.val + 1)
          obtain ⟨hlen_raw, hget_le, hget_eq, hget_gt⟩ :=
            list_getElem_take_drop frags (p := r.val + 1) (q := r.val + 1) (by omega) sFrag
          have hlen_new : newFrags.length = frags.length + 1 := by dsimp [newFrags]; omega
          have hlen' : newFrags.length = (st ⟨m + 1, Nat.lt_succ_of_le hm⟩).1.val + 1 := by omega
          refine ⟨newFrags, hVal', hlen', ?_, ?_, ?_, ?_, ?_⟩
          · refine perm_flatMap_splice frags [] (frags.take (r.val + 1)) (frags.drop (r.val + 1))
              (fun f => f.elems.map Fin.val) m sFrag (by simp [sFrag, pFin])
              (by simp only [List.append_nil]; exact (List.take_append_drop (r.val + 1) frags).symm) hPerm
          · refine max_eltLt_splice frags m (r.val + 1) (r.val + 1) sFrag hEltLt fun x hx => ?_
            simp only [sFrag, List.mem_singleton] at hx; subst hx; simp [pFin]
          · intro h0; rw [show newFrags[0]'h0 = frags[0]'(by omega) from hget_le 0 (Nat.zero_lt_succ _) _]
            exact hHead (by omega)
          · intro i hi h2; by_cases hle : i ≤ r.val
            · have hcell := hRest ⟨2 * i, h2⟩ (by dsimp; omega) (by dsimp; omega)
              simp only [show 2 * i ≤ 2 * r.val by omega, ↓reduceIte] at hcell
              exact maxIncSlot_R hVal' hi h2 hlen' h2 (by omega) hcell hR (hget_le i (by omega) hi)
            · by_cases heq : i = r.val + 1
              · have hg : newFrags[i]'hi = sFrag := by simp only [heq]; exact hget_eq _
                rw [hg]; refine ⟨⟨0, Nat.zero_lt_succ _⟩, ?_, by simp [MaxFrag.lastIdx1, sFrag, pFin]⟩
                have hidx : (⟨2 * i, h2⟩ : Fin (2 * k' + 3)) =
                    ⟨2 * r.val + 2, by have := r.isLt; omega⟩ := Fin.ext (by dsimp; omega)
                rw [hidx]; exact hqOut
              · have hget : newFrags[i]'hi = frags[i - 1]'(by omega) := by
                  have := hget_gt i (by omega) hi (by rw [hlen_new] at hi; omega)
                  simp only [show r.val + 1 + (i - (r.val + 1 + 1)) = i - 1 by omega] at this; exact this
                have hcell := hRest ⟨2 * i, h2⟩ (by dsimp; omega) (by dsimp; omega)
                simp only [show ¬ 2 * i ≤ 2 * r.val by omega, ↓reduceIte] at hcell
                have hR' := hR (i - 1) (by rw [hlen_new] at hi; omega) (by omega)
                simp only [show 2 * (i - 1) = 2 * i - 2 by omega] at hR'
                exact maxIncSlot_step hVal' (by dsimp only; omega) hcell hR' (congrArg MaxFrag.qOut hget)
                  (congrArg MaxFrag.lastIdx1 hget)
          · intro i hi h1; by_cases hlt : i < r.val
            · have hcell := hRest ⟨2 * i + 1, h1⟩ (by dsimp; omega) (by dsimp; omega)
              simp only [show 2 * i + 1 ≤ 2 * r.val by omega, ↓reduceIte] at hcell
              exact maxIncSlot_L hVal' hi h1 hlen' h1 (by omega) hcell hL (hget_le (i + 1) (by omega) hi)
            · by_cases heq : i = r.val
              · have hg : newFrags[i + 1]'hi = sFrag := by simp only [heq]; exact hget_eq _
                rw [hg]; refine ⟨by simp [sFrag], ⟨0, Nat.zero_lt_succ _⟩, ?_,
                  by simp [MaxFrag.firstIdx1, sFrag, pFin]⟩
                have hidx : (⟨2 * i + 1, h1⟩ : Fin (2 * k' + 3)) =
                    ⟨2 * r.val + 1, by have := r.isLt; omega⟩ := Fin.ext (by dsimp; omega)
                rw [hidx]; exact hqIn
              · have hget : newFrags[i + 1]'hi = frags[i]'(by rw [hlen_new] at hi; omega) := by
                  have := hget_gt (i + 1) (by omega) hi (by rw [hlen_new] at hi; omega)
                  simp only [show r.val + 1 + (i + 1 - (r.val + 1 + 1)) = i by omega] at this; exact this
                have hcell := hRest ⟨2 * i + 1, h1⟩ (by dsimp; omega) (by dsimp; omega)
                simp only [show ¬ 2 * i + 1 ≤ 2 * r.val by omega, ↓reduceIte] at hcell
                have hL' := hL (i - 1) (by rw [hlen_new] at hi; omega) (by omega)
                simp only [show (i - 1) + 1 = i by omega, show 2 * (i - 1) + 1 = 2 * i + 1 - 2 by omega] at hL'
                exact ⟨by rw [hget]; exact hL'.1, maxIncSlot_step hVal' (by dsimp only; omega) hcell hL'.2
                  (congrArg MaxFrag.qIn hget) (congrArg MaxFrag.firstIdx1 hget)⟩
  obtain ⟨frags, _, hLen, hPerm, _, hHead, hR, _⟩ := hInv w.length (le_refl _)
  obtain ⟨_, hs1acc, hslot_acc⟩ := hAcc; have hflen1 : frags.length = 1 := by omega
  cases frags with
  | nil => simp at hflen1
  | cons F rest =>
      have hrest : rest = [] := List.eq_nil_of_length_eq_zero (Nat.succ.inj (by simpa using hflen1)); subst hrest
      have hF_perm : (F.elems.map Fin.val).Perm (List.range w.length) := by simpa using hPerm
      have hF_len : F.elems.length = w.length := by simpa using hF_perm.length_eq
      have hF_nodup : F.elems.Nodup := List.Nodup.of_map Fin.val (hF_perm.nodup_iff.mpr List.nodup_range)
      let a : JumpSeq w.length :=
        { pos := fun i => F.elems[i.val]'(by omega)
          inj := fun i j hij => Fin.ext (by
            have hinj := List.nodup_iff_injective_getElem.mp hF_nodup
            simpa using congrArg Fin.val (@hinj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij)) }
      have hperm_eq : permWord w a = F.elems.map (fun x => w[x.val]'x.isLt) := by
        apply List.ext_getElem; simp [hF_len]; intro i _ _; simp [permWord, a]
      obtain ⟨lR, hlR_eq, hlR_sum⟩ := hR 0 (by simp) (Nat.zero_lt_succ _)
      cases hacc0 : (st ⟨w.length, Nat.lt_succ_self _⟩).2 ⟨0, Nat.zero_lt_succ _⟩ with
      | none => rw [hacc0] at hslot_acc; simp at hslot_acc
      | some ql =>
          rcases ql with ⟨qf, lf⟩; rw [hacc0] at hslot_acc hlR_eq
          have hqout_eq : F.qOut = qf := (congrArg Prod.fst (Option.some.inj hlR_eq)).symm
          refine ⟨a, ⟨F.qIn, F.qOut, (hHead (by simp)).1, by rw [hperm_eq]; exact F.reach,
            by rw [hqout_eq]; exact hslot_acc⟩, ?_⟩
          rw [jumpCostMAX_le_iff]; intro i; by_cases hi0 : i.val = 0
          · rw [hi0]; cases hfe : F.elems with
            | nil => have hw0 : w.length = 0 := by rw [← hF_len, hfe]; rfl
                     have ha1 : a.idx 1 = 1 := by
                       rw [show (1 : ℕ) = w.length + 1 by omega, a.idx_succ_n, hw0]
                     rw [JumpSeq.idx_zero, ha1]; simp [stepJumpCost]
            | cons x rest =>
                have hhc := (hHead (by simp)).2; simp only [List.getElem_cons_zero, hfe, maxHeadCostOK] at hhc
                have hwp : 1 ≤ w.length := by rw [← hF_len, hfe]; simp
                have ha1 : a.idx 1 = x.val + 1 := by simp [JumpSeq.idx, hwp, a, hfe]
                rw [JumpSeq.idx_zero, ha1]; unfold stepJumpCost; split_ifs <;> omega
          · by_cases hil : i.val = w.length
            · rw [hil]; cases hfe : F.elems with
              | nil => have hw0 : w.length = 0 := by rw [← hF_len, hfe]; rfl
                       omega
              | cons x rest =>
                  let n' := w.length - 1
                  have hwn : w.length = n' + 1 := by dsimp only [n']; rw [← hF_len, hfe]; simp
                  have hn'_lt : n' < F.elems.length := by omega
                  let xn := (F.elems[n']'hn'_lt).val
                  have ha_last : a.idx (n' + 1) = xn + 1 := by simpa [a, xn] using a.idx_succ_fin ⟨n', by omega⟩
                  have hlast_eq : F.lastIdx1 = xn + 1 := by
                    have hne : F.elems ≠ [] := by simp [hfe]
                    rw [MaxFrag.lastIdx1, List.getLast?_eq_some_getLast hne]
                    simp [List.getLast_eq_getElem, hF_len, hwn, xn]
                  have ha_w : a.idx w.length = xn + 1 := (congrArg a.idx hwn).trans ha_last
                  have hxn_lt : xn < n' + 1 := by have := (F.elems[n']'hn'_lt).isLt; dsimp only [xn]; omega
                  simp only [List.getElem_cons_zero, hlast_eq] at hlR_sum
                  have hlag_le : w.length - (xn + 1) ≤ k' + 1 ∧ xn + 1 ≤ w.length := by have := lR.isLt; omega
                  rw [ha_w, JumpSeq.idx_succ_n]; unfold stepJumpCost
                  split_ifs <;> omega
            · have hi_mid : 1 ≤ i.val ∧ i.val < w.length := by omega
              have hc := maxChainOK_getElem (k' + 1) F.elems F.chainOK (i.val - 1) (by omega)
              have ha1 : a.idx i.val = (F.elems[i.val - 1]'(by omega)).val + 1 := by
                have := a.idx_succ_fin ⟨i.val - 1, by omega⟩; rwa [show (i.val - 1) + 1 = i.val by omega] at this
              have ha2 : a.idx (i.val + 1) = (F.elems[i.val]'(by omega)).val + 1 := a.idx_succ_fin ⟨i.val, by omega⟩
              rw [ha1, ha2]; simpa [Nat.sub_add_cancel hi_mid.1] using hc

/-- Prefix parity of `crossTimes m`: even iff `a.idx u ≤ m`. -/
private theorem crossTimes_prefix_parity {n : ℕ} (a : JumpSeq n) (m u : ℕ) :
    ((List.range u).filter (fun t => decide (a.idx t ≤ m) != decide (a.idx (t + 1) ≤ m))).length % 2 =
      if a.idx u ≤ m then 0 else 1 := by
  induction u with
  | zero => simp
  | succ u ih =>
      rw [List.range_succ, List.filter_append, List.length_append, Nat.add_mod, ih]
      by_cases h1 : a.idx u ≤ m <;> by_cases h2 : a.idx (u + 1) ≤ m <;> simp [h1, h2]

/-- Splitting `List.range (n + 1)` cleanly around `t1` (`t1 < n`). -/
private theorem list_range_split_two (n t1 : ℕ) (ht1 : t1 < n) :
    List.range (n + 1) =
      List.range t1 ++ [t1, t1 + 1] ++ (List.range (n - t1 - 1)).map (fun z => z + (t1 + 2)) := by
  apply List.ext_getElem
  · simp only [List.length_append, List.length_cons, List.length_nil, List.length_range, List.length_map]; omega
  · intro i hi1 hi2; simp only [List.length_range] at hi1; simp only [List.getElem_range]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_range, List.length_map] at hi2
    by_cases h_lt : i < t1
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]; simp
    · by_cases h_mid : i < t1 + 2
      · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
        simp only [List.length_range]
        rcases (by omega : i - t1 = 0 ∨ i - t1 = 1) with h0 | h1 <;> [simp [h0]; simp [h1]] <;> omega
      · rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_range,
          List.getElem_map, List.getElem_range]; omega

/-- Unified slot-increment helper across any prefix/suffix splice `P ++ M1 ++ S` vs `P ++ M0 ++ S`. -/
private theorem max_splice_slot_inc {Q : Type} {k' : ℕ} (P M0 M1 S : List ℕ)
    (mkSlot : ℕ → ℕ → Option (Q × Fin (k' + 2))) (m : ℕ)
    (hinc : ∀ t, t ∈ P ∨ t ∈ S → mkSlot (m + 1) t = maxIncCell (mkSlot m t)) :
    (∀ j < P.length,
      (match (P ++ M1 ++ S)[j]? with | some t => mkSlot (m + 1) t | none => none) =
        maxIncCell (match (P ++ M0 ++ S)[j]? with | some t => mkSlot m t | none => none)) ∧
    (∀ j, P.length + M1.length ≤ j →
      (match (P ++ M1 ++ S)[j]? with | some t => mkSlot (m + 1) t | none => none) =
        maxIncCell (match (P ++ M0 ++ S)[j - M1.length + M0.length]? with
          | some t => mkSlot m t | none => none)) := by
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · rw [List.append_assoc, List.getElem?_append_left hj, List.append_assoc, List.getElem?_append_left hj]
    cases hx : P[j]? with | none => rfl | some t => exact hinc t (Or.inl (List.mem_of_getElem? hx))
  · rw [List.append_assoc, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      List.append_assoc, List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      show j - M1.length + M0.length - P.length - M0.length = j - P.length - M1.length by omega]
    cases hx : S[j - P.length - M1.length]? with
    | none => rfl | some t => exact hinc t (Or.inr (List.mem_of_getElem? hx))

/-- Completeness of `maxFrontierNFA`: `jfaAcceptsMAX A (k' + 1) w` yields an accepting NFA run. -/
private theorem maxFrontierNFA_complete {Q α : Type} (A : RS59NFA Q α) (k' : ℕ) (w : List α) :
    jfaAcceptsMAX A (k' + 1) w → (maxFrontierNFA A (k' + 1)).accepts w := by
  rintro ⟨a, hacc, hk⟩; rw [nfa_accepts_iff_isNFARun] at hacc ⊢; obtain ⟨qs, hStart, hStep, hAcc⟩ := hacc
  let n := w.length; let K := k' + 1; have hpw : (permWord w a).length = n := permWord_length w a
  let isCross (m t : ℕ) : Bool := decide (a.idx t ≤ m) != decide (a.idx (t + 1) ≤ m)
  let crossTimes (m : ℕ) : List ℕ := (List.range (n + 1)).filter (isCross m)
  have hCross_len_odd : ∀ m ≤ n, (crossTimes m).length % 2 = 1 := fun m hm => by
    rw [crossTimes_prefix_parity a m (n + 1)]
    simp [show ¬ a.idx (n + 1) ≤ m from fun h => by rw [JumpSeq.idx_succ_n] at h; omega]
  have hCross_lt : ∀ m t, t ∈ crossTimes m → t ≤ n := fun m t ht =>
    Nat.lt_succ_iff.mp (List.mem_range.mp (List.mem_filter.mp ht).1)
  have hCross_card : ∀ m ≤ n, (crossTimes m).length ≤ 2 * K + 1 := fun m hm => by
    have hbd := (lemma7_3_crossings_le_2k_add_1 a hk hm).2.2
    have hl := fin_card_filter_eq_range_length n (fun t => isCross m t = true)
    have hpart : (Finset.univ.filter (fun i : Fin (n + 1) => isCross m i.val = true)) =
        lrCrossings a m ∪ rlCrossings a m := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        lrCrossings, rlCrossings, isCross]
      by_cases h1 : a.idx i.val ≤ m <;> by_cases h2 : a.idx (i.val + 1) ≤ m <;> simp [h1, h2] <;> omega
    have hdisj : Disjoint (lrCrossings a m) (rlCrossings a m) := by
      rw [Finset.disjoint_left]; intro i h1 h2
      simp only [lrCrossings, rlCrossings, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
    have hl' : (Finset.univ.filter (fun i : Fin (n + 1) => isCross m i.val = true)).card =
        (crossTimes m).length := by simpa [crossTimes] using hl
    rw [← hl', hpart, Finset.card_union_of_disjoint hdisj]; exact hbd
  have hLag_le : ∀ m t, t ∈ crossTimes m → m - min (a.idx t) (a.idx (t + 1)) ≤ K := fun m t ht => by
    have htn := hCross_lt m t ht; have hc := (List.mem_filter.mp ht).2
    have hstep := (jumpCostMAX_le_iff a K).mp hk ⟨t, by omega⟩
    dsimp only at hstep; dsimp only [isCross] at hc; unfold stepJumpCost at hstep
    by_cases h1 : a.idx t ≤ m <;> by_cases h2 : a.idx (t + 1) ≤ m <;>
      simp [h1, h2] at hc <;> split_ifs at hstep <;> omega
  let mkSlot (m t : ℕ) : Option (Q × Fin (k' + 2)) :=
    if h : t ≤ n ∧ m - min (a.idx t) (a.idx (t + 1)) < k' + 2 then
      some (qs ⟨t, by rw [hpw]; exact Nat.lt_succ_of_le h.1⟩, ⟨m - min (a.idx t) (a.idx (t + 1)), h.2⟩) else none
  let mkSt (m : ℕ) (hm : m ≤ n) : MaxState Q (k' + 1) :=
    (⟨(crossTimes m).length / 2, by have := hCross_card m hm; omega⟩,
     fun j : Fin (2 * k' + 3) => match (crossTimes m)[j.val]? with | some t => mkSlot m t | none => none)
  have hmkSlot_some : ∀ m t, t ∈ crossTimes m →
      (mkSlot m t).isSome = true ∧ min (a.idx t) (a.idx (t + 1)) ≤ m := fun m t ht => by
    have htn := hCross_lt m t ht
    have hlt : m - min (a.idx t) (a.idx (t + 1)) < k' + 2 := by have := hLag_le m t ht; omega
    have hmin : min (a.idx t) (a.idx (t + 1)) ≤ m := by
      have hc := (List.mem_filter.mp ht).2; dsimp only [isCross] at hc
      by_cases h1 : a.idx t ≤ m <;> by_cases h2 : a.idx (t + 1) ≤ m <;> simp [h1, h2] at hc <;> omega
    exact ⟨by simp [mkSlot, htn, hlt], hmin⟩
  have hmk_valid : ∀ (m : ℕ) (hm : m ≤ n), maxValidSlots (mkSt m hm) := fun m hm j => by
    dsimp only [mkSt]
    have hlen_eq : 2 * ((crossTimes m).length / 2) + 1 = (crossTimes m).length := by
      have := hCross_len_odd m hm; omega
    rw [hlen_eq]; cases hget : (crossTimes m)[j.val]? with
    | none => rw [List.getElem?_eq_none_iff] at hget; simp; omega
    | some t => simp [(hmkSlot_some m t (List.mem_of_getElem? hget)).1, (List.getElem?_eq_some_iff.mp hget).1]
  have hmk_inc : ∀ m t, t ∈ crossTimes m → min (a.idx t) (a.idx (t + 1)) ≤ m →
      t ∈ crossTimes (m + 1) → mkSlot (m + 1) t = maxIncCell (mkSlot m t) := fun m t ho _ hn => by
    have htn := hCross_lt m t ho
    have hlo : m - min (a.idx t) (a.idx (t + 1)) < k' + 2 := by have := hLag_le m t ho; omega
    have hln : m + 1 - min (a.idx t) (a.idx (t + 1)) < k' + 2 := by have := hLag_le (m + 1) t hn; omega
    simp only [mkSlot, htn, hlo, hln, and_self, ↓reduceDIte, maxIncCell]; split_ifs with hinc
    · exact congrArg (fun x => some (qs _, x)) (Fin.ext (by simp; omega))
    · exfalso; exact hinc (by simp; omega)
  refine ⟨fun i => mkSt i.val (Nat.le_of_lt_succ i.isLt), ?_, ?_, ?_⟩
  · dsimp only [maxFrontierNFA]; rw [@decide_eq_true_iff _ (Classical.propDecidable _)]
    have h1pos : 1 ≤ a.idx 1 := by
      cases hn0 : n with
      | zero => rw [show a.idx 1 = a.idx (n + 1) by rw [hn0], a.idx_succ_n]; omega
      | succ n' => exact (a.idx_mem_range (by omega) (by omega)).1
    have hct0 : crossTimes 0 = [0] := by
      dsimp only [crossTimes]; rw [List.range_succ_eq_map, List.filter_cons]
      have h0 : isCross 0 0 = true := by
        dsimp only [isCross]; rw [JumpSeq.idx_zero]; simp [show ¬ a.idx 1 ≤ 0 by omega]
      have htail : ((List.range n).map Nat.succ).filter (isCross 0) = [] := by
        rw [List.filter_eq_nil_iff]; intro t ht; rw [List.mem_map] at ht
        obtain ⟨u, hu, rfl⟩ := ht; have hu_lt := List.mem_range.mp hu; dsimp only [isCross]
        have hpos : ∀ s, 1 ≤ s → s ≤ n + 1 → 1 ≤ a.idx s := fun s hs1 hs2 => by
          rcases le_or_gt s n with hsn | _
          · exact (a.idx_mem_range hs1 hsn).1
          · rw [show s = n + 1 by omega, a.idx_succ_n]; omega
        simp [show ¬ a.idx (u + 1) ≤ 0 by have := hpos (u + 1) (by omega) (by omega); omega,
          show ¬ a.idx (u + 2) ≤ 0 by have := hpos (u + 2) (by omega) (by omega); omega]
      simp [h0, htail]
    refine ⟨hmk_valid 0 (Nat.zero_le n), by dsimp only [Fin.val_zero, mkSt]; simp [hct0], ?_⟩
    dsimp only [Fin.val_zero, mkSt]; simp only [hct0, List.getElem?_cons_zero]
    have hmin0 : min (a.idx 0) (a.idx 1) = 0 := by rw [JumpSeq.idx_zero]; simp
    dsimp only [mkSlot]; split_ifs with hc; · exact ⟨hStart, rfl⟩
    · exfalso; exact hc ⟨Nat.zero_le n, by rw [hmin0]; simp⟩
  · intro i; dsimp only [maxFrontierNFA]; rw [@decide_eq_true_iff _ (Classical.propDecidable _)]
    have hm : i.val < n := i.isLt; let m := i.val; let pPos : Fin n := ⟨m, hm⟩
    change maxStepRel A k' (mkSt m (by omega)) w[m] (mkSt (m + 1) hm)
    let t1 := (a.invPos pPos).val; have ht1_lt : t1 < n := (a.invPos pPos).isLt
    have ha_tstar : a.idx (t1 + 1) = m + 1 := by rw [a.idx_succ_fin (a.invPos pPos), a.pos_invPos pPos]
    have hcross_eq : ∀ (xs : List ℕ), (∀ t ∈ xs, a.idx t ≠ m + 1 ∧ a.idx (t + 1) ≠ m + 1) →
        xs.filter (isCross (m + 1)) = xs.filter (isCross m) := fun xs hxs => List.filter_congr fun t ht => by
      have hne := hxs t ht; dsimp only [isCross]
      by_cases h1 : a.idx t ≤ m <;> by_cases h2 : a.idx (t + 1) ≤ m <;> simp [h1, h2,
        show a.idx t ≤ m + 1 ↔ a.idx t ≤ m by omega, show a.idx (t + 1) ≤ m + 1 ↔ a.idx (t + 1) ≤ m by omega]
    let P := (List.range t1).filter (isCross m)
    let S := ((List.range (n - t1 - 1)).map (fun z => z + (t1 + 2))).filter (isCross m)
    have hct_old : crossTimes m = P ++ [t1, t1 + 1].filter (isCross m) ++ S := by
      simp only [crossTimes, list_range_split_two n t1 ht1_lt, List.filter_append, P, S]
    have hct_new : crossTimes (m + 1) = P ++ [t1, t1 + 1].filter (isCross (m + 1)) ++ S := by
      simp only [crossTimes, list_range_split_two n t1 ht1_lt, List.filter_append, P, S]
      rw [hcross_eq (List.range t1) (fun t ht => have := List.mem_range.mp ht
            ⟨fun h => by have := a.idx_inj (by omega) (by omega) (h.trans ha_tstar.symm); omega,
             fun h => by have := a.idx_inj (by omega) (by omega) (h.trans ha_tstar.symm); omega⟩),
          hcross_eq ((List.range (n - t1 - 1)).map (fun z => z + (t1 + 2))) (fun t ht => by
            rw [List.mem_map] at ht; obtain ⟨z, hz, rfl⟩ := ht; have := List.mem_range.mp hz
            exact ⟨fun h => by have := a.idx_inj (by omega) (by omega) (h.trans ha_tstar.symm); omega,
                   fun h => by have := a.idx_inj (by omega) (by omega) (h.trans ha_tstar.symm); omega⟩)]
    have hne1 : a.idx t1 ≠ m + 1 := fun h => by
      have := a.idx_inj (by omega) (by omega) (h.trans ha_tstar.symm); omega
    have hne2 : a.idx (t1 + 2) ≠ m + 1 := fun h => by
      have := a.idx_inj (by omega) (by omega) (h.trans ha_tstar.symm); omega
    have hpos_t1 : a.pos ⟨t1, ht1_lt⟩ = pPos := by
      have := a.pos_invPos pPos; rwa [show (⟨t1, ht1_lt⟩ : Fin n) = a.invPos pPos from rfl]
    have hget : (permWord w a)[t1]'(by rw [hpw]; exact ht1_lt) = w[m] := by simp [permWord, hpos_t1, pPos]
    have hA_step : A.step (qs ⟨t1, by rw [hpw]; omega⟩) w[m] (qs ⟨t1 + 1, by rw [hpw]; omega⟩) = true := by
      have h' := hStep ⟨t1, by rw [hpw]; exact ht1_lt⟩
      simp only [Fin.castSucc_mk, Fin.succ_mk, hget] at h'; exact h'
    have hParP := crossTimes_prefix_parity a m t1
    have hSlot_m1 : ∀ t, t ∈ P ∨ t ∈ S → mkSlot (m + 1) t = maxIncCell (mkSlot m t) := fun t hmem => by
      have ho : t ∈ crossTimes m := by
        rw [hct_old]; simp only [List.mem_append]; exact hmem.elim (fun h => Or.inl (Or.inl h)) Or.inr
      have hn : t ∈ crossTimes (m + 1) := by
        rw [hct_new]; simp only [List.mem_append]; exact hmem.elim (fun h => Or.inl (Or.inl h)) Or.inr
      exact hmk_inc m t ho (hmkSlot_some m t ho).2 hn
    refine ⟨hmk_valid m (by omega), hmk_valid (m + 1) hm, ?_⟩
    by_cases hL : a.idx t1 ≤ m <;> by_cases hR : a.idx (t1 + 2) ≤ m
    · right; right; left
      have hP_len : P.length = 2 * (P.length / 2) := by dsimp only [P, isCross] at *; simp [hL] at hParP; omega
      have hct_old' : crossTimes m = P ++ [t1, t1 + 1] ++ S := by rw [hct_old]; simp [isCross, hL, hR, ha_tstar]
      have hct_new' : crossTimes (m + 1) = P ++ S := by
        rw [hct_new]; simp [isCross, show a.idx t1 ≤ m + 1 by omega, show a.idx (t1 + 2) ≤ m + 1 by omega, ha_tstar]
      let r : Fin (k' + 1) := ⟨P.length / 2, by
        have := hCross_card m (by omega); rw [hct_old'] at this; simp at this; dsimp only [K] at this; omega⟩
      have hlag1 : m - min (a.idx t1) (a.idx (t1 + 1)) < k' + 2 := by
        have := hLag_le m t1 (by rw [hct_old']; simp); dsimp only [K] at this; omega
      have hlag2 : m - min (a.idx (t1 + 1)) (a.idx (t1 + 2)) < k' + 2 := by
        have h := hLag_le m (t1 + 1) (by rw [hct_old']; simp)
        rw [show t1 + 1 + 1 = t1 + 2 by omega] at h; dsimp only [K] at h; omega
      refine ⟨r, by dsimp [mkSt, r]; rw [hct_old']; simp; omega,
        by dsimp [mkSt, r]; rw [hct_old', hct_new']; simp; omega, qs ⟨t1, by rw [hpw]; omega⟩,
        qs ⟨t1 + 1, by rw [hpw]; omega⟩, ⟨m - min (a.idx t1) (a.idx (t1 + 1)), hlag1⟩,
        ⟨m - min (a.idx (t1 + 1)) (a.idx (t1 + 2)), hlag2⟩,
        by dsimp only [mkSt]; rw [hct_old', List.append_assoc,
             List.getElem?_append_right (by dsimp only [r]; omega), hP_len]
           simp [r, mkSlot, show t1 ≤ n by omega, hlag1],
        by dsimp only [mkSt]; rw [hct_old', List.append_assoc,
             List.getElem?_append_right (by dsimp only [r]; omega), hP_len]
           simp [r, mkSlot, show t1 + 1 ≤ n by omega, hlag2],
        hA_step, fun j => by
          dsimp only [mkSt]; rw [hct_new', hct_old']
          have hsp := max_splice_slot_inc P [t1, t1 + 1] [] S mkSlot m hSlot_m1; rw [List.append_nil] at hsp
          by_cases hj : j.val < 2 * r.val
          · simp only [hj, ↓reduceIte]; exact hsp.1 j.val (by dsimp only [r] at hj; omega)
          · simp only [hj, ↓reduceIte]; by_cases hbd : j.val + 2 < 2 * k' + 3
            · simp only [hbd, ↓reduceDIte]; simpa using hsp.2 j.val (by dsimp only [r] at hj; simp; omega)
            · simp only [hbd, ↓reduceDIte]
              have hcm := hCross_card m (by omega); rw [hct_old'] at hcm; simp at hcm; dsimp only [K] at hcm
              rw [List.getElem?_eq_none_iff.mpr (by simp; omega)]⟩
    · left
      have hP_len : P.length = 2 * (P.length / 2) := by dsimp only [P, isCross] at *; simp [hL] at hParP; omega
      have hct_old' : crossTimes m = P ++ [t1] ++ S := by rw [hct_old]; simp [isCross, hL, hR, ha_tstar]
      have hct_new' : crossTimes (m + 1) = P ++ [t1 + 1] ++ S := by
        rw [hct_new]; simp [isCross, show a.idx t1 ≤ m + 1 by omega, show ¬ a.idx (t1 + 2) ≤ m + 1 by omega, ha_tstar]
      let r : Fin (k' + 2) := ⟨P.length / 2, by
        have := hCross_card m (by omega); rw [hct_old'] at this; simp at this; dsimp only [K] at this; omega⟩
      have hlag1 : m - min (a.idx t1) (a.idx (t1 + 1)) < k' + 2 := by
        have := hLag_le m t1 (by rw [hct_old']; simp); dsimp only [K] at this; omega
      refine ⟨r, by dsimp [mkSt, r]; rw [hct_old']; simp; omega,
        Fin.ext (by dsimp [mkSt]; rw [hct_old', hct_new']; simp), qs ⟨t1, by rw [hpw]; omega⟩,
        qs ⟨t1 + 1, by rw [hpw]; omega⟩, ⟨m - min (a.idx t1) (a.idx (t1 + 1)), hlag1⟩,
        by dsimp only [mkSt]; rw [hct_old', List.append_assoc,
             List.getElem?_append_right (by dsimp only [r]; omega), hP_len]
           simp [r, mkSlot, show t1 ≤ n by omega, hlag1],
        hA_step,
        by dsimp only [mkSt]; rw [hct_new', List.append_assoc,
             List.getElem?_append_right (by dsimp only [r]; omega), hP_len]
           have hmin_new : min (a.idx (t1 + 1)) (a.idx (t1 + 2)) = m + 1 := by omega
           simp [r, mkSlot, show t1 + 1 ≤ n by omega, hmin_new],
        fun j hj_ne => by
          dsimp only [mkSt]; rw [hct_new', hct_old']
          have hsp := max_splice_slot_inc P [t1] [t1 + 1] S mkSlot m hSlot_m1
          rcases lt_or_gt_of_ne (by dsimp only [r] at hj_ne; omega : j.val ≠ P.length) with hlt | hgt
          · exact hsp.1 j.val hlt
          · simpa [Nat.sub_add_cancel (by omega : 1 ≤ j.val)] using hsp.2 j.val (by simp; omega)⟩
    · right; left
      have hP_len : P.length = 2 * (P.length / 2) + 1 := by dsimp only [P, isCross] at *; simp [hL] at hParP; omega
      have hct_old' : crossTimes m = P ++ [t1 + 1] ++ S := by rw [hct_old]; simp [isCross, hL, hR, ha_tstar]
      have hct_new' : crossTimes (m + 1) = P ++ [t1] ++ S := by
        rw [hct_new]; simp [isCross, show ¬ a.idx t1 ≤ m + 1 by omega, show a.idx (t1 + 2) ≤ m + 1 by omega, ha_tstar]
      have hodd_m := hCross_len_odd m (by omega)
      let r : Fin (k' + 1) := ⟨P.length / 2, by
        have := hCross_card m (by omega); rw [hct_old'] at this hodd_m
        simp at this hodd_m; dsimp only [K] at this; omega⟩
      have hlag2 : m - min (a.idx (t1 + 1)) (a.idx (t1 + 2)) < k' + 2 := by
        have h := hLag_le m (t1 + 1) (by rw [hct_old']; simp)
        rw [show t1 + 1 + 1 = t1 + 2 by omega] at h; dsimp only [K] at h; omega
      refine ⟨r, by dsimp [mkSt, r]; rw [hct_old'] at hodd_m ⊢; simp at hodd_m ⊢; omega,
        Fin.ext (by dsimp [mkSt]; rw [hct_old', hct_new']; simp), qs ⟨t1 + 1, by rw [hpw]; omega⟩,
        qs ⟨t1, by rw [hpw]; omega⟩, ⟨m - min (a.idx (t1 + 1)) (a.idx (t1 + 2)), hlag2⟩,
        by dsimp only [mkSt]; rw [hct_old', List.append_assoc,
             List.getElem?_append_right (by dsimp only [r]; omega), hP_len]
           simp [r, mkSlot, show t1 + 1 ≤ n by omega, hlag2],
        hA_step,
        by dsimp only [mkSt]; rw [hct_new', List.append_assoc,
             List.getElem?_append_right (by dsimp only [r]; omega), hP_len]
           have hmin_new : min (a.idx t1) (a.idx (t1 + 1)) = m + 1 := by omega
           simp [r, mkSlot, show t1 ≤ n by omega, hmin_new],
        fun j hj_ne => by
          dsimp only [mkSt]; rw [hct_new', hct_old']
          have hsp := max_splice_slot_inc P [t1 + 1] [t1] S mkSlot m hSlot_m1
          rcases lt_or_gt_of_ne (by dsimp only [r] at hj_ne; omega : j.val ≠ P.length) with hlt | hgt
          · exact hsp.1 j.val hlt
          · simpa [Nat.sub_add_cancel (by omega : 1 ≤ j.val)] using hsp.2 j.val (by simp; omega)⟩
    · right; right; right
      have hP_len : P.length = 2 * (P.length / 2) + 1 := by dsimp only [P, isCross] at *; simp [hL] at hParP; omega
      have hct_old' : crossTimes m = P ++ S := by rw [hct_old]; simp [isCross, hL, hR, ha_tstar]
      have hct_new' : crossTimes (m + 1) = P ++ [t1, t1 + 1] ++ S := by
        rw [hct_new]; simp [isCross, show ¬ a.idx t1 ≤ m + 1 by omega, show ¬ a.idx (t1 + 2) ≤ m + 1 by omega, ha_tstar]
      have hcard_new := hCross_card (m + 1) hm; dsimp only [K] at hcard_new
      have hs1_lt : (mkSt m (by omega)).1.val < k' + 1 := by
        dsimp [mkSt]; rw [hct_old']; rw [hct_new'] at hcard_new; simp at hcard_new ⊢; omega
      let r : Fin (k' + 1) := ⟨P.length / 2, by
        dsimp [mkSt] at hs1_lt; rw [hct_old'] at hs1_lt; simp at hs1_lt; omega⟩
      refine ⟨r, by dsimp [mkSt, r]; rw [hct_old']; simp; omega, hs1_lt,
        by dsimp [mkSt]; rw [hct_old', hct_new']; simp; omega, qs ⟨t1, by rw [hpw]; omega⟩,
        qs ⟨t1 + 1, by rw [hpw]; omega⟩, hA_step,
        by dsimp only [mkSt]; rw [hct_new', List.append_assoc,
             List.getElem?_append_right (by dsimp only [r]; omega), hP_len]
           have hmin_new : min (a.idx t1) (a.idx (t1 + 1)) = m + 1 := by omega
           simp [r, mkSlot, show t1 ≤ n by omega, hmin_new],
        by dsimp only [mkSt]; rw [hct_new', List.append_assoc,
             List.getElem?_append_right (by dsimp only [r]; omega), hP_len]
           have hmin_new : min (a.idx (t1 + 1)) (a.idx (t1 + 2)) = m + 1 := by omega
           simp [r, mkSlot, show t1 + 1 ≤ n by omega, hmin_new],
        fun j hj1 hj2 => by
          dsimp only [mkSt]; rw [hct_new', hct_old']
          have hsp := max_splice_slot_inc P [] [t1, t1 + 1] S mkSlot m hSlot_m1; rw [List.append_nil] at hsp
          by_cases hj : j.val ≤ 2 * r.val
          · simp only [hj, ↓reduceIte]; exact hsp.1 j.val (by dsimp only [r] at hj; omega)
          · simp only [hj, ↓reduceIte]; simpa using hsp.2 j.val (by dsimp only [r] at hj hj1 hj2; simp; omega)⟩
  · dsimp only [maxFrontierNFA]; rw [@decide_eq_true_iff _ (Classical.propDecidable _)]
    change maxValidSlots (mkSt n (le_refl n)) ∧ (mkSt n (le_refl n)).1.val = 0 ∧
      match (mkSt n (le_refl n)).2 ⟨0, Nat.zero_lt_succ _⟩ with
      | some (qf, _) => A.accept qf = true | none => false = true
    have hle_n : ∀ t ≤ n, a.idx t ≤ n := fun t ht => by
      cases t with | zero => simp | succ _ => exact (a.idx_mem_range (by omega) ht).2
    have hct_n : crossTimes n = [n] := by
      dsimp only [crossTimes]; rw [List.range_succ, List.filter_append]
      have hhead : (List.range n).filter (isCross n) = [] := by
        rw [List.filter_eq_nil_iff]; intro t ht; have ht_lt := List.mem_range.mp ht
        dsimp only [isCross]; simp [hle_n t (by omega), hle_n (t + 1) (by omega)]
      have hn : isCross n n = true := by
        dsimp only [isCross, n]; rw [a.idx_succ_n]; have h1 := hle_n w.length (le_refl _)
        dsimp only [n] at h1; simp [h1]
      simp [hhead, hn]
    refine ⟨hmk_valid n (le_refl n), by dsimp only [mkSt]; rw [hct_n]; simp, ?_⟩
    dsimp only [mkSt]; rw [hct_n]; simp only [List.getElem?_cons_zero]
    have hlag_n : n - min (a.idx n) (a.idx (n + 1)) < k' + 2 := by
      have := hLag_le n n (by rw [hct_n]; simp); dsimp only [K] at this; omega
    dsimp only [mkSlot]; split_ifs with hc; · simpa [hpw] using hAcc
    · exfalso; exact hc ⟨le_refl n, hlag_n⟩

/-- **Theorem 7.24 (`max` NFA Compilation):**
For every `RS59NFA` `A`, budget `k : ℕ`, and word `w : List α`,
`(maxFrontierNFA A k).accepts w ↔ jfaAcceptsMAX A k w`. -/
theorem maxFrontierNFA_accepts_iff {Q α : Type} (A : RS59NFA Q α) (k : ℕ) (w : List α) :
    (maxFrontierNFA A k).accepts w ↔ jfaAcceptsMAX A k w := by
  cases k with
  | zero => exact (jfaAccepts_zero_iff A w).2.2.2.symm
  | succ k' => exact ⟨maxFrontierNFA_sound A k' w, maxFrontierNFA_complete A k' w⟩

end PNP.AlmagorDS25NFACompilationCore
