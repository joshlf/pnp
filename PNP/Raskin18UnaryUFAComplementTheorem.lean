/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.RS59FiniteAutomataCore
import PNP.PetrovOkhotin2NFAtoUFACore
import PNP.Raskin18TournamentAndChebyshevCore
import PNP.Raskin18ModularRemainderCore

/-!
# Raskin (2018) Theorem: Unary 1UFA Complementation and Sweeping 2DFA-to-1NFA Lower Bounds

Main automata constructions and superpolynomial lower bounds for Mikhail Raskin,
*"A Superpolynomial Lower Bound for the Size of Non-Deterministic Complement of an Unambiguous
Automaton"* (*ICALP 2018*, LIPIcs Vol. 107, Art. 138, pp. 138:1-138:11,
`https://doi.org/10.4230/LIPIcs.ICALP.2018.138`; `https://arxiv.org/abs/1711.03993`),
anchored on `PNP.RS59FiniteAutomataCore` and `PNP.PetrovOkhotin2NFAtoUFACore`:

1. **Unary Unambiguous Automata (`Section 1`):**
   - `raskinUFA p`: simple Chrobak normal form `RS59NFA (CycleState p) Unit` with exact state
     count `sum_i m_i` (`ICALP Section 3`, `Lemma 5`, `Lemma 6`).
   - `raskinSingleStartUFA p`: single-start `RS59NFA (Option (CycleState p)) Unit` with exact
     state count `1 + sum_i m_i` (`arXiv Section 3`).
   - Both recognize `{ a^t | exists i, AcceptableRem p i t }` and satisfy `IsUnambiguousNFA`.
2. **Sweeping Two-Way Deterministic Automata (`Section 2`):**
   - `IsSweepingTwoWayDFA` formalizes fixed per-state interior direction with zero interior
     head reversals.
   - `raskinSwDFA p` and `raskinSwDFACompl p` recognize `L(raskinUFA p)` and `L(raskinUFA p)^c`
     respectively, halt on every unary word, and use `1 + sum_i m_i <= 2 + sum_i m_i` states via
     a single `acceptSweep` (`none`) state (`ICALP Lemma 14`).
3. **Unary NFA Cycle Pumping and `ICALP Lemma 11` (`Section 3`):**
   - `unary_nfa_cycle_pumping`: pigeonhole on the first `|Q| + 1` positions of an accepting run
     extracts a cycle `1 <= x <= |Q|` with `x + y = |w|` pumpable for all `s : Nat`.
   - `lemma11_complement_nfa_pow_bound`: proves `M ^ (3 * b ^ n) < |Q_B| ^ 5` for every unary
     `RS59NFA` `B` recognizing `L(raskinUFA p)^c`.
4. **Superpolynomial Lower Bounds for ALL `d >= 1` (`Section 4`):**
   - `theorem1_raskin18_unary_ufa_complement_lb` (`ICALP Theorem 1` / `arXiv Theorems 4 & 10`):
     for every `d >= 1`, constructs `A_d` with `|A_d| ^ d < |B|` for every `1NFA` `B` recognizing
     `L(A_d)^c`, with no `d >= d_0` fallback needed.
   - `theorem15_raskin18_swdfa_to_nfa_superpolynomial` (`ICALP Theorem 15`): for every `d >= 1`,
     constructs a halting unary `swDFA` `S_d` with `|S_d| ^ d < |B|` for every equivalent `1NFA` `B`.
-/

set_option autoImplicit false

namespace PNP.Raskin18UnaryUFAComplementTheorem

open PNP.RS59FiniteAutomataCore
open PNP.PetrovOkhotin2NFAtoUFACore
open PNP.Raskin18TournamentAndChebyshevCore
open PNP.Raskin18ModularRemainderCore

/-! ## Section 1: Unary Words and Unambiguous Modular Automata (`raskinUFA`) -/

/-- Every word over the unary alphabet `Unit` equals `List.replicate w.length ()`. -/
theorem list_unit_eq_replicate : ∀ w : List Unit, w = List.replicate w.length ()
  | [] => rfl
  | () :: v => by
      simp only [List.length_cons, List.replicate_succ]
      exact congrArg (List.cons ()) (list_unit_eq_replicate v)

/-- State space of the simple Chrobak normal form automaton: disjoint union of `n` cycles of
lengths `p.modulus i`. -/
abbrev CycleState (p : RaskinParams) : Type :=
  Σ i : Fin p.n, Fin (p.modulus i)

/-- Zero residue state `0 : Fin (p.modulus i)` inside cycle `i`. -/
def zeroMod (p : RaskinParams) (i : Fin p.n) : Fin (p.modulus i) :=
  ⟨0, p.modulus_pos i⟩

/-- Successor residue `(r + 1) mod m_i` inside cycle `i`. -/
def nextMod (p : RaskinParams) (i : Fin p.n) (r : Fin (p.modulus i)) : Fin (p.modulus i) :=
  ⟨(r.val + 1) % p.modulus i, Nat.mod_lt _ (p.modulus_pos i)⟩

/-- Residue `t mod m_i` inside cycle `i`. -/
def modState (p : RaskinParams) (i : Fin p.n) (t : ℕ) : Fin (p.modulus i) :=
  ⟨t % p.modulus i, Nat.mod_lt _ (p.modulus_pos i)⟩

/-- Helper modular arithmetic identity `((a + 1) % m + k) % m = (a + (k + 1)) % m`. -/
private theorem mod_add_one_add (a k m : ℕ) :
    ((a + 1) % m + k) % m = (a + (k + 1)) % m := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc, add_comm 1 k]

/-- Simple Chrobak normal form unary `1UFA` (`ICALP Section 3`): `n` disjoint cycles of lengths
`m_0, ..., m_{n-1}`, initial states `(i, 0)`, and accepting states `(i, r)` with
`AcceptableRem p i r`. -/
def raskinUFA (p : RaskinParams) : RS59NFA (CycleState p) Unit where
  start q := decide (q.2.val = 0)
  step q _ q' := decide (q'.1 = q.1 ∧ q'.2.val = (q.2.val + 1) % p.modulus q.1)
  accept q := decide (p.AcceptableRem q.1 q.2.val)

/-- Exact state count of `raskinUFA p`: `|CycleState p| = sum_i m_i`. -/
theorem raskinUFA_card (p : RaskinParams) :
    Fintype.card (CycleState p) = ∑ i : Fin p.n, p.modulus i := by
  simp [CycleState]

/-- Exact reachability characterization for `raskinUFA p`: a word `w` advances a state `(i, r)`
deterministically within cycle `i` to `(i, (r + w.length) % m_i)`. -/
theorem raskinUFA_reaches (p : RaskinParams) :
    ∀ (w : List Unit) (q q' : CycleState p),
      (raskinUFA p).reaches q w q' ↔
        q'.1 = q.1 ∧ q'.2.val = (q.2.val + w.length) % p.modulus q.1
  | [], q, q' => by
      simp only [RS59NFA.reaches_nil, List.length_nil, add_zero, Nat.mod_eq_of_lt q.2.isLt]
      constructor
      · intro h; subst h; exact ⟨rfl, rfl⟩
      · rintro ⟨h1, h2⟩
        rcases q with ⟨i, r⟩; rcases q' with ⟨i', r'⟩
        dsimp at h1 h2; subst h1
        exact congrArg (Sigma.mk i') (Fin.ext h2.symm)
  | _ :: v, q, q' => by
      rw [RS59NFA.reaches_cons]
      constructor
      · rintro ⟨q₁, hstep, hrest⟩
        simp only [raskinUFA, decide_eq_true_eq] at hstep
        obtain ⟨h1, h2⟩ := (raskinUFA_reaches p v q₁ q').mp hrest
        rcases q with ⟨i, r⟩; rcases q₁ with ⟨i₁, r₁⟩
        dsimp at hstep h1 h2
        rcases hstep with ⟨rfl, hr₁⟩
        refine ⟨h1, ?_⟩
        rw [h2, hr₁, List.length_cons, mod_add_one_add]
      · rintro ⟨h1, h2⟩
        let q₁ : CycleState p := ⟨q.1, nextMod p q.1 q.2⟩
        refine ⟨q₁, by simp [raskinUFA, q₁, nextMod], (raskinUFA_reaches p v q₁ q').mpr ⟨h1, ?_⟩⟩
        dsimp [q₁, nextMod]
        rw [h2, List.length_cons, mod_add_one_add]

/-- Language of `raskinUFA p`: accepts `w` iff `w.length` is an acceptable remainder for some
cycle `i : Fin p.n`. -/
theorem raskinUFA_accepts (p : RaskinParams) (w : List Unit) :
    (raskinUFA p).accepts w ↔ ∃ i : Fin p.n, p.AcceptableRem i w.length := by
  unfold RS59NFA.accepts
  constructor
  · rintro ⟨⟨i₀, r₀⟩, ⟨i₁, r₁⟩, hstart, hreach, hacc⟩
    simp only [raskinUFA, decide_eq_true_eq] at hstart hacc
    obtain ⟨hi, hval⟩ := (raskinUFA_reaches p w ⟨i₀, r₀⟩ ⟨i₁, r₁⟩).mp hreach
    dsimp at hi hval; subst hi
    rw [hstart, zero_add] at hval
    rw [hval] at hacc
    exact ⟨i₁, (p.acceptableRem_mod_iff i₁ w.length).mp hacc⟩
  · rintro ⟨i, hi⟩
    refine ⟨⟨i, zeroMod p i⟩, ⟨i, modState p i w.length⟩, by simp [raskinUFA, zeroMod], ?_, ?_⟩
    · exact (raskinUFA_reaches p w _ _).mpr ⟨rfl, by simp [zeroMod, modState]⟩
    · simp only [raskinUFA, modState, decide_eq_true_eq]
      exact (p.acceptableRem_mod_iff i w.length).mpr hi

/-- Exact state sequence of any accepting run of `raskinUFA p`. -/
private theorem raskinUFA_run_state (p : RaskinParams) (w : List Unit)
    (r : AcceptingRun (raskinUFA p) w) :
    ∀ (t : ℕ) (ht : t < w.length + 1),
      r.state ⟨t, ht⟩ = ⟨(r.state 0).1, modState p (r.state 0).1 t⟩
  | 0, ht => by
      have h0 := r.start_mem
      simp only [raskinUFA, decide_eq_true_eq] at h0
      have hfin : (⟨0, ht⟩ : Fin (w.length + 1)) = 0 := rfl
      rw [hfin]
      cases hst : r.state 0 with
      | mk i s =>
          rw [hst] at h0
          dsimp at h0
          refine congrArg (Sigma.mk i) (Fin.ext ?_)
          exact h0
  | t + 1, ht => by
      have ht0 : t < w.length := by omega
      have ih := raskinUFA_run_state p w r t (Nat.lt_succ_of_lt ht0)
      have hstep := r.step_mem ⟨t, ht0⟩
      simp only [raskinUFA, decide_eq_true_eq] at hstep
      have hprev : r.state (⟨t, ht0⟩ : Fin w.length).castSucc =
          ⟨(r.state 0).1, modState p (r.state 0).1 t⟩ := ih
      have hsucc_eq : (⟨t, ht0⟩ : Fin w.length).succ = ⟨t + 1, ht⟩ := rfl
      rw [hprev, hsucc_eq] at hstep
      cases hst : r.state ⟨t + 1, ht⟩ with
      | mk i' s' =>
          rw [hst] at hstep
          dsimp [modState] at hstep
          rcases hstep with ⟨hi', hs'⟩
          subst hi'
          refine congrArg (Sigma.mk (r.state 0).1) (Fin.ext ?_)
          dsimp [modState]
          rw [hs', Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- **ICALP Lemma 5:** `raskinUFA p` is an unambiguous finite automaton (`IsUnambiguousNFA`). -/
theorem raskinUFA_isUnambiguous (p : RaskinParams) : IsUnambiguousNFA (raskinUFA p) := by
  intro w
  refine ⟨fun r₁ r₂ => ?_⟩
  have h1_last := raskinUFA_run_state p w r₁ w.length (Nat.lt_succ_self w.length)
  have h2_last := raskinUFA_run_state p w r₂ w.length (Nat.lt_succ_self w.length)
  have hacc1 := r₁.accept_mem
  have hacc2 := r₂.accept_mem
  have hlast_fin : Fin.last w.length = ⟨w.length, Nat.lt_succ_self w.length⟩ := rfl
  rw [hlast_fin, h1_last] at hacc1
  rw [hlast_fin, h2_last] at hacc2
  simp only [raskinUFA, modState, decide_eq_true_eq] at hacc1 hacc2
  have hi_eq : (r₁.state 0).1 = (r₂.state 0).1 :=
    p.acceptableRem_unique ((p.acceptableRem_mod_iff _ _).mp hacc1)
      ((p.acceptableRem_mod_iff _ _).mp hacc2)
  apply AcceptingRun.ext
  funext t
  rw [raskinUFA_run_state p w r₁ t.val t.isLt, raskinUFA_run_state p w r₂ t.val t.isLt, hi_eq]

/-- Single-start unary `1UFA` (`arXiv Section 3`): `1 + sum_i m_i` states, starting at `none`
and nondeterministically entering cycle `i` at state `(i, 1 % m_i)` on the first symbol. -/
def raskinSingleStartUFA (p : RaskinParams) : RS59NFA (Option (CycleState p)) Unit where
  start q := q.isNone
  step q _ q' :=
    match q, q' with
    | none, some ⟨i, r⟩ => decide (r.val = 1 % p.modulus i)
    | some q₁, some q₂ => (raskinUFA p).step q₁ () q₂
    | _, none => false
  accept q :=
    match q with
    | none => false
    | some q₁ => (raskinUFA p).accept q₁

/-- Exact state count of `raskinSingleStartUFA p`: `1 + sum_i m_i`. -/
theorem raskinSingleStartUFA_card (p : RaskinParams) :
    Fintype.card (Option (CycleState p)) = 1 + ∑ i : Fin p.n, p.modulus i := by
  rw [Fintype.card_option, raskinUFA_card, add_comm]

/-- Reachability from `some q` in `raskinSingleStartUFA p` coincides with `raskinUFA p`. -/
private theorem raskinSingleStartUFA_reaches_some (p : RaskinParams) :
    ∀ (w : List Unit) (q : CycleState p) (q' : Option (CycleState p)),
      (raskinSingleStartUFA p).reaches (some q) w q' ↔
        ∃ q₂ : CycleState p, q' = some q₂ ∧ (raskinUFA p).reaches q w q₂
  | [], q, q' => by
      simp only [RS59NFA.reaches_nil]
      exact ⟨fun h => ⟨q, h.symm, rfl⟩, fun ⟨_, h1, h2⟩ => (congrArg some h2).trans h1.symm⟩
  | _ :: v, q, q' => by
      rw [RS59NFA.reaches_cons]
      constructor
      · rintro ⟨q₁, hstep, hrest⟩
        cases q₁ with
        | none => simp [raskinSingleStartUFA] at hstep
        | some q₁s =>
            obtain ⟨q₂, rfl, hreach⟩ := (raskinSingleStartUFA_reaches_some p v q₁s q').mp hrest
            exact ⟨q₂, rfl, q₁s, hstep, hreach⟩
      · rintro ⟨q₂, rfl, q₁s, hstep, hreach⟩
        exact ⟨some q₁s, hstep, (raskinSingleStartUFA_reaches_some p v q₁s (some q₂)).mpr
          ⟨q₂, rfl, hreach⟩⟩

/-- `raskinSingleStartUFA p` recognizes the exact same language as `raskinUFA p`. -/
theorem raskinSingleStartUFA_accepts (p : RaskinParams) (w : List Unit) :
    (raskinSingleStartUFA p).accepts w ↔ (raskinUFA p).accepts w := by
  rw [raskinUFA_accepts]
  cases w with
  | nil =>
      constructor
      · rintro ⟨q₀, q₁, h0, hreach, hacc⟩
        have hq0 : q₀ = none := Option.isNone_iff_eq_none.mp h0
        rw [RS59NFA.reaches_nil] at hreach
        subst hq0; subst hreach
        simp [raskinSingleStartUFA] at hacc
      · rintro ⟨i, hi⟩
        exact absurd hi (p.not_acceptableRem_zero i)
  | cons a v =>
      constructor
      · rintro ⟨q₀, q₁, h0, hreach, hacc⟩
        have hq0 : q₀ = none := Option.isNone_iff_eq_none.mp h0
        subst hq0
        rw [RS59NFA.reaches_cons] at hreach
        obtain ⟨qmid, hstep0, hrest⟩ := hreach
        cases qmid with
        | none => simp [raskinSingleStartUFA] at hstep0
        | some qm =>
            obtain ⟨q₂, rfl, hreach₂⟩ := (raskinSingleStartUFA_reaches_some p v qm q₁).mp hrest
            rcases qm with ⟨im, rm⟩; rcases q₂ with ⟨i₂, r₂⟩
            simp only [raskinSingleStartUFA, decide_eq_true_eq] at hstep0
            obtain ⟨hi, hval⟩ := (raskinUFA_reaches p v ⟨im, rm⟩ ⟨i₂, r₂⟩).mp hreach₂
            dsimp at hi hval; subst hi
            simp only [raskinSingleStartUFA, raskinUFA, decide_eq_true_eq] at hacc
            rw [hval, hstep0] at hacc
            have hmod : (1 % p.modulus i₂ + v.length) % p.modulus i₂ =
                (v.length + 1) % p.modulus i₂ := by
              have h := mod_add_one_add 0 v.length (p.modulus i₂)
              simpa [zero_add] using h
            rw [hmod] at hacc
            exact ⟨i₂, (p.acceptableRem_mod_iff i₂ (v.length + 1)).mp hacc⟩
      · rintro ⟨i, hi⟩
        let qm : CycleState p := ⟨i, modState p i 1⟩
        let qf : CycleState p := ⟨i, modState p i (v.length + 1)⟩
        refine ⟨none, some qf, rfl, ?_, ?_⟩
        · rw [RS59NFA.reaches_cons]
          refine ⟨some qm, by simp [raskinSingleStartUFA, qm, modState], ?_⟩
          refine (raskinSingleStartUFA_reaches_some p v qm (some qf)).mpr ⟨qf, rfl, ?_⟩
          refine (raskinUFA_reaches p v qm qf).mpr ⟨rfl, ?_⟩
          dsimp [qm, qf, modState]
          have h := mod_add_one_add 0 v.length (p.modulus i)
          simpa [zero_add] using h.symm
        · simp only [raskinSingleStartUFA, raskinUFA, qf, modState, decide_eq_true_eq]
          exact (p.acceptableRem_mod_iff i (v.length + 1)).mpr hi

/-- `raskinSingleStartUFA p` is unambiguous (`IsUnambiguousNFA`). -/
theorem raskinSingleStartUFA_isUnambiguous (p : RaskinParams) :
    IsUnambiguousNFA (raskinSingleStartUFA p) := by
  intro w
  refine ⟨fun r₁ r₂ => ?_⟩
  cases w with
  | nil =>
      have h0 : r₁.state 0 = none := Option.isNone_iff_eq_none.mp r₁.start_mem
      have hacc : (raskinSingleStartUFA p).accept (r₁.state 0) = true := r₁.accept_mem
      rw [h0] at hacc
      simp [raskinSingleStartUFA] at hacc
  | cons a v =>
      have toBase : ∀ r : AcceptingRun (raskinSingleStartUFA p) (a :: v),
          ∃ i : Fin p.n, ∀ (t : ℕ) (ht : t < v.length + 1),
            r.state ⟨t + 1, by simp; omega⟩ = some ⟨i, modState p i (t + 1)⟩ := by
        intro r
        have hst0 := r.step_mem ⟨0, by simp⟩
        rw [show (⟨0, by simp⟩ : Fin (a :: v).length).castSucc = 0 from rfl,
          Option.isNone_iff_eq_none.mp r.start_mem] at hst0
        cases h1 : r.state (⟨0, by simp⟩ : Fin (a :: v).length).succ with
        | none => rw [h1] at hst0; simp [raskinSingleStartUFA] at hst0
        | some q1 =>
            rw [h1] at hst0; simp only [raskinSingleStartUFA, decide_eq_true_eq] at hst0
            refine ⟨q1.1, fun t ht => ?_⟩
            induction t with
            | zero =>
                rw [show (⟨1, by simp⟩ : Fin ((a :: v).length + 1)) =
                  (⟨0, by simp⟩ : Fin (a :: v).length).succ from rfl, h1]
                exact congrArg some (Sigma.ext rfl (heq_of_eq (Fin.ext hst0)))
            | succ t ih =>
                have hlt_len : t + 1 < (a :: v).length := by simp; omega
                have hst := r.step_mem ⟨t + 1, hlt_len⟩
                rw [show (⟨t + 1, hlt_len⟩ : Fin (a :: v).length).castSucc =
                  ⟨t + 1, by simp; omega⟩ from rfl, ih (by omega)] at hst
                cases hnx : r.state (⟨t + 1, hlt_len⟩ : Fin (a :: v).length).succ with
                | none => rw [hnx] at hst; simp [raskinSingleStartUFA] at hst
                | some qn =>
                    rw [hnx] at hst
                    simp only [raskinSingleStartUFA, raskinUFA, decide_eq_true_eq] at hst
                    rcases qn with ⟨in', rn'⟩; dsimp [modState] at hst
                    rcases hst with ⟨hi, hval⟩; subst hi
                    rw [show (⟨t + 2, by simp; omega⟩ : Fin ((a :: v).length + 1)) =
                      (⟨t + 1, hlt_len⟩ : Fin (a :: v).length).succ from rfl, hnx]
                    exact congrArg some (congrArg (Sigma.mk q1.1) (Fin.ext (by
                      dsimp [modState]; rw [hval, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod])))
      obtain ⟨i₁, h₁⟩ := toBase r₁; obtain ⟨i₂, h₂⟩ := toBase r₂
      have hacc1 := r₁.accept_mem; have hacc2 := r₂.accept_mem
      have hlast : Fin.last (a :: v).length = ⟨v.length + 1, by simp⟩ := by ext; simp
      rw [hlast, h₁ v.length (Nat.lt_succ_self _)] at hacc1
      rw [hlast, h₂ v.length (Nat.lt_succ_self _)] at hacc2
      simp only [raskinSingleStartUFA, raskinUFA, modState, decide_eq_true_eq] at hacc1 hacc2
      have hi_eq : i₁ = i₂ :=
        p.acceptableRem_unique ((p.acceptableRem_mod_iff _ _).mp hacc1)
          ((p.acceptableRem_mod_iff _ _).mp hacc2)
      apply AcceptingRun.ext; funext k
      cases hk : k.val with
      | zero =>
          rw [show k = 0 from Fin.ext hk, Option.isNone_iff_eq_none.mp r₁.start_mem,
            Option.isNone_iff_eq_none.mp r₂.start_mem]
      | succ t =>
          have ht : t < v.length + 1 := by
            have := k.isLt; simp only [List.length_cons] at this; omega
          rw [show k = ⟨t + 1, by simp; omega⟩ from Fin.ext hk, h₁ t ht, h₂ t ht, hi_eq]

/-! ## Section 2: Sweeping Two-Way Deterministic Automata (ICALP Lemma 14) -/

/-- A `TwoWayDFA` is sweeping iff every state has a fixed movement direction on all interior
input symbols and interior transitions never reverse head direction (reversals happen strictly
at the endmarkers). -/
def IsSweepingTwoWayDFA {Q α : Type} (M : TwoWayDFA Q α) : Prop :=
  (∀ q a₁ a₂, (M.step q (.sym a₁)).2 = (M.step q (.sym a₂)).2) ∧
  (∀ q a, (M.step (M.step q (.sym a)).1 (.sym a)).2 = (M.step q (.sym a)).2)

/-- Parameterized sweeping two-way DFA with state space `Option (CycleState p)` (`1 + sum_i m_i`
states, where `none` is the single `+1` `acceptSweep` state). When `compl = false` it recognizes
`L(raskinUFA p)`; when `compl = true` it recognizes the complement `L(raskinUFA p)^c`. -/
def raskinSwDFAGen (p : RaskinParams) (compl : Bool) : TwoWayDFA (Option (CycleState p)) Unit where
  start := some ⟨⟨0, p.hn⟩, zeroMod p ⟨0, p.hn⟩⟩
  accept q := q.isNone
  step q s :=
    match q with
    | none => (none, .R)
    | some ⟨i, r⟩ =>
        if i.val % 2 = 0 then
          match s with
          | .leftEnd => (some ⟨i, r⟩, .R)
          | .sym _ => (some ⟨i, nextMod p i r⟩, .R)
          | .rightEnd =>
              if decide (p.AcceptableRem i r.val) then
                if compl then (some ⟨i, r⟩, .R) else (none, .R)
              else if h : i.val + 1 < p.n then
                (some ⟨⟨i.val + 1, h⟩, zeroMod p ⟨i.val + 1, h⟩⟩, .L)
              else
                if compl then (none, .R) else (some ⟨i, r⟩, .R)
        else
          match s with
          | .rightEnd => (some ⟨i, r⟩, .L)
          | .sym _ => (some ⟨i, nextMod p i r⟩, .L)
          | .leftEnd =>
              if decide (p.AcceptableRem i r.val) then
                if compl then (some ⟨i, r⟩, .L) else (none, .R)
              else if h : i.val + 1 < p.n then
                (some ⟨⟨i.val + 1, h⟩, zeroMod p ⟨i.val + 1, h⟩⟩, .R)
              else
                if compl then (none, .R) else (some ⟨i, r⟩, .L)

/-- Sweeping `TwoWayDFA` recognizing `L(raskinUFA p)` with `1 + sum_i m_i` states. -/
def raskinSwDFA (p : RaskinParams) : TwoWayDFA (Option (CycleState p)) Unit :=
  raskinSwDFAGen p false

/-- Sweeping `TwoWayDFA` recognizing `L(raskinUFA p)^c` with `1 + sum_i m_i` states. -/
def raskinSwDFACompl (p : RaskinParams) : TwoWayDFA (Option (CycleState p)) Unit :=
  raskinSwDFAGen p true

/-- `raskinSwDFAGen p compl` is a genuine sweeping two-way DFA. -/
theorem raskinSwDFAGen_isSweeping (p : RaskinParams) (compl : Bool) :
    IsSweepingTwoWayDFA (raskinSwDFAGen p compl) := by
  constructor
  · intro q a₁ a₂; cases a₁; cases a₂; rfl
  · intro q a
    cases q with
    | none => rfl
    | some qr =>
        rcases qr with ⟨i, r⟩
        dsimp [raskinSwDFAGen]
        split_ifs with h <;> simp [h]

/-- One-step `runTape` equals `stepTape`. -/
private theorem runTape_one {Q α : Type} (M : TwoWayDFA Q α) (tape : List (TapeSym α))
    (q : Q) (pos : ℕ) : M.runTape tape 1 q pos = M.stepTape tape q pos := by
  simp only [TwoWayDFA.runTape]
  cases M.stepTape tape q pos <;> rfl

/-- Right-moving interior `stepTape` evaluation. -/
private theorem stepTape_R_run {Q α : Type} (M : TwoWayDFA Q α) (tape : List (TapeSym α))
    (q q' : Q) (pos : ℕ) (hlt : pos < tape.length) {s : TapeSym α} (hs : tape[pos]'hlt = s)
    (hstep : M.step q s = (q', .R)) (hne : pos + 1 ≠ tape.length) :
    M.stepTape tape q pos = .running q' (pos + 1) := by
  unfold TwoWayDFA.stepTape; simp only [hlt, ↓reduceDIte, hs, hstep, hne, ↓reduceIte]

/-- Right-exiting `stepTape` evaluation at the last cell. -/
private theorem stepTape_R_exit {Q α : Type} (M : TwoWayDFA Q α) (tape : List (TapeSym α))
    (q q' : Q) (pos : ℕ) (hlt : pos < tape.length) {s : TapeSym α} (hs : tape[pos]'hlt = s)
    (hstep : M.step q s = (q', .R)) (heq : pos + 1 = tape.length) :
    M.stepTape tape q pos = .exitRight q' := by
  unfold TwoWayDFA.stepTape; simp only [hlt, ↓reduceDIte, hs, hstep, heq, ↓reduceIte]

/-- Left-moving interior `stepTape` evaluation. -/
private theorem stepTape_L_run {Q α : Type} (M : TwoWayDFA Q α) (tape : List (TapeSym α))
    (q q' : Q) (pos : ℕ) (hlt : pos < tape.length) {s : TapeSym α} (hs : tape[pos]'hlt = s)
    (hstep : M.step q s = (q', .L)) (hne : pos ≠ 0) :
    M.stepTape tape q pos = .running q' (pos - 1) := by
  unfold TwoWayDFA.stepTape; simp only [hlt, ↓reduceDIte, hs, hstep, hne, ↓reduceIte]

/-- Left-exiting `stepTape` evaluation at cell `0`. -/
private theorem stepTape_L_exit {Q α : Type} (M : TwoWayDFA Q α) (tape : List (TapeSym α))
    (q q' : Q) (hlt : 0 < tape.length) {s : TapeSym α} (hs : tape[0]'hlt = s)
    (hstep : M.step q s = (q', .L)) :
    M.stepTape tape q 0 = .exitLeft q' := by
  unfold TwoWayDFA.stepTape; simp only [hlt, ↓reduceDIte, hs, hstep, ↓reduceIte]

/-- Tape lookup helpers on `fullTape w` at cells `0`, `1..w.length`, and `w.length + 1`. -/
private theorem fullTape_get_zero (w : List Unit) :
    (TwoWayDFA.fullTape w)[0]'(by simp) = .leftEnd := rfl

private theorem fullTape_get_interior (w : List Unit) {pos : ℕ}
    (h1 : 1 ≤ pos) (h2 : pos ≤ w.length) :
    (TwoWayDFA.fullTape w)[pos]'(by simp; omega) = .sym () := by
  simp only [TwoWayDFA.fullTape, TwoWayDFA.prefixTape, List.cons_append]
  cases pos with
  | zero => omega
  | succ k => simp only [List.getElem_cons_succ]; rw [List.getElem_append_left (by simp; omega), List.getElem_map]

private theorem fullTape_get_last (w : List Unit) :
    (TwoWayDFA.fullTape w)[w.length + 1]'(by simp) = .rightEnd := by
  simp [TwoWayDFA.fullTape, TwoWayDFA.prefixTape]

/-- From the `acceptSweep` state `none` at any cell `pos` with `pos + d + 1 = w.length + 2`,
`d + 1` steps sweep right and exit right in `none` (accepting). -/
private theorem acceptSweep_exitsRight (p : RaskinParams) (compl : Bool) (w : List Unit) :
    ∀ (d pos : ℕ), pos + (d + 1) = w.length + 2 →
      (raskinSwDFAGen p compl).runTape (TwoWayDFA.fullTape w) (d + 1) none pos = .exitRight none
  | 0, pos, hd => by
      have hlen := TwoWayDFA.fullTape_length w
      rw [runTape_one]
      exact stepTape_R_exit _ _ none none pos (by omega) rfl rfl (by omega)
  | d + 1, pos, hd => by
      have hlen := TwoWayDFA.fullTape_length w
      have hstep := stepTape_R_run (raskinSwDFAGen p compl) (TwoWayDFA.fullTape w)
        none none pos (by omega) rfl rfl (by omega)
      simp only [TwoWayDFA.runTape, hstep]
      exact acceptSweep_exitsRight p compl w d (pos + 1) (by omega)

/-- Even-pass left-to-right interior sweep. -/
private theorem evenPass_sweep (p : RaskinParams) (compl : Bool) (w : List Unit)
    (i : Fin p.n) (heven : i.val % 2 = 0) :
    ∀ (k : ℕ) (_hk : k ≤ w.length) (r : Fin (p.modulus i)),
      (raskinSwDFAGen p compl).runTape (TwoWayDFA.fullTape w) k (some ⟨i, r⟩) (w.length + 1 - k) =
        .running (some ⟨i, modState p i (r.val + k)⟩) (w.length + 1)
  | 0, _, r => by
      simp only [TwoWayDFA.runTape_zero, Nat.sub_zero, add_zero]
      exact congrArg (fun x : Fin (p.modulus i) =>
          TapeOutcome.running (some (⟨i, x⟩ : CycleState p)) (w.length + 1))
        (Fin.ext (Nat.mod_eq_of_lt r.isLt).symm)
  | k + 1, hk, r => by
      have hlen := TwoWayDFA.fullTape_length w
      have hstep := stepTape_R_run (raskinSwDFAGen p compl) (TwoWayDFA.fullTape w)
        (some ⟨i, r⟩) (some ⟨i, nextMod p i r⟩) (w.length + 1 - (k + 1)) (by omega)
        (fullTape_get_interior w (pos := w.length + 1 - (k + 1)) (by omega) (by omega))
        (by simp [raskinSwDFAGen, heven]) (by omega)
      have hpos : w.length + 1 - (k + 1) + 1 = w.length + 1 - k := by omega
      rw [hpos] at hstep
      simp only [TwoWayDFA.runTape, hstep]
      rw [evenPass_sweep p compl w i heven k (by omega) (nextMod p i r)]
      exact congrArg (fun x : Fin (p.modulus i) =>
          TapeOutcome.running (some (⟨i, x⟩ : CycleState p)) (w.length + 1))
        (Fin.ext (mod_add_one_add r.val k (p.modulus i)))

/-- Odd-pass right-to-left interior sweep. -/
private theorem oddPass_sweep (p : RaskinParams) (compl : Bool) (w : List Unit)
    (i : Fin p.n) (hodd : i.val % 2 ≠ 0) :
    ∀ (k : ℕ) (_hk : k ≤ w.length) (r : Fin (p.modulus i)),
      (raskinSwDFAGen p compl).runTape (TwoWayDFA.fullTape w) k (some ⟨i, r⟩) k =
        .running (some ⟨i, modState p i (r.val + k)⟩) 0
  | 0, _, r => by
      simp only [TwoWayDFA.runTape_zero, add_zero]
      exact congrArg (fun x : Fin (p.modulus i) =>
          TapeOutcome.running (some (⟨i, x⟩ : CycleState p)) 0)
        (Fin.ext (Nat.mod_eq_of_lt r.isLt).symm)
  | k + 1, hk, r => by
      have hlen := TwoWayDFA.fullTape_length w
      have hstep := stepTape_L_run (raskinSwDFAGen p compl) (TwoWayDFA.fullTape w)
        (some ⟨i, r⟩) (some ⟨i, nextMod p i r⟩) (k + 1) (by omega)
        (fullTape_get_interior w (pos := k + 1) (by omega) hk)
        (by simp [raskinSwDFAGen, hodd]) (by omega)
      simp only [Nat.add_sub_cancel] at hstep
      simp only [TwoWayDFA.runTape, hstep]
      rw [oddPass_sweep p compl w i hodd k (by omega) (nextMod p i r)]
      exact congrArg (fun x : Fin (p.modulus i) =>
          TapeOutcome.running (some (⟨i, x⟩ : CycleState p)) 0)
        (Fin.ext (mod_add_one_add r.val k (p.modulus i)))

/-- Rejecting exit predicate from `(q, pos)` on `fullTape w`. -/
private def ExitsReject {Q : Type} (M : TwoWayDFA Q Unit) (w : List Unit) (q : Q) (pos : ℕ) : Prop :=
  ∃ steps,
    (∃ qf, M.runTape (TwoWayDFA.fullTape w) steps q pos = .exitLeft qf) ∨
    (∃ qf, M.runTape (TwoWayDFA.fullTape w) steps q pos = .exitRight qf ∧ M.accept qf = false)

/-- Accepting exit predicate from `(q, pos)` on `fullTape w` (exiting right in `none`). -/
private def ExitsAccept (p : RaskinParams) (compl : Bool) (w : List Unit)
    (q : Option (CycleState p)) (pos : ℕ) : Prop :=
  ∃ steps, (raskinSwDFAGen p compl).runTape (TwoWayDFA.fullTape w) steps q pos = .exitRight none

/-- Prepending `k` running steps preserves `ExitsAccept` and `ExitsReject`. -/
private theorem exits_of_run_prefix (p : RaskinParams) (compl : Bool) (w : List Unit)
    {k : ℕ} {q₁ q₂ : Option (CycleState p)} {p₁ p₂ : ℕ}
    (hrun : (raskinSwDFAGen p compl).runTape (TwoWayDFA.fullTape w) k q₁ p₁ = .running q₂ p₂) :
    (ExitsAccept p compl w q₂ p₂ → ExitsAccept p compl w q₁ p₁) ∧
    (ExitsReject (raskinSwDFAGen p compl) w q₂ p₂ → ExitsReject (raskinSwDFAGen p compl) w q₁ p₁) :=
  ⟨fun ⟨s, hs⟩ => ⟨k + s, by rw [TwoWayDFA.runTape_add, hrun]; exact hs⟩,
   fun ⟨s, hs⟩ => match hs with
     | Or.inl ⟨qf, hqf⟩ => ⟨k + s, Or.inl ⟨qf, by rw [TwoWayDFA.runTape_add, hrun]; exact hqf⟩⟩
     | Or.inr ⟨qf, hqf, hrf⟩ => ⟨k + s, Or.inr ⟨qf, by rw [TwoWayDFA.runTape_add, hrun]; exact hqf, hrf⟩⟩⟩

/-- Helper for `raskinSwDFAGen`: if `i` is not acceptable and `i + 1 < n`, then finding an
acceptable remainder from `i` onward is equivalent to finding one from `i + 1` onward. -/
private theorem found_from_succ_iff (p : RaskinParams) (t : ℕ) {i : Fin p.n}
    (hnot : ¬ p.AcceptableRem i t) (hnext : i.val + 1 < p.n) :
    (∃ j : Fin p.n, i.val ≤ j.val ∧ p.AcceptableRem j t) ↔
      (∃ j : Fin p.n, (⟨i.val + 1, hnext⟩ : Fin p.n).val ≤ j.val ∧ p.AcceptableRem j t) :=
  ⟨fun ⟨j, hle, hj⟩ => ⟨j, by
    have hne : j.val ≠ i.val := fun heq => hnot ((Fin.ext heq) ▸ hj)
    dsimp; omega, hj⟩,
   fun ⟨j, hle, hj⟩ => ⟨j, by dsimp at hle; omega, hj⟩⟩

/-- Helper for `raskinSwDFAGen`: if `i` is the last cycle and not acceptable, no `j >= i` is. -/
private theorem not_found_last (p : RaskinParams) (t : ℕ) {i : Fin p.n}
    (hnot : ¬ p.AcceptableRem i t) (hlast : ¬ i.val + 1 < p.n) :
    ¬ ∃ j : Fin p.n, i.val ≤ j.val ∧ p.AcceptableRem j t := by
  rintro ⟨j, hle, hj⟩
  exact hnot ((Fin.ext (by have := j.isLt; omega) : j = i) ▸ hj)

/-- Downward pass induction for `raskinSwDFAGen p compl`. -/
private theorem raskinSwDFAGen_from_checkpoint (p : RaskinParams) (compl : Bool) (w : List Unit) :
    ∀ (rem : ℕ) (i : Fin p.n), p.n - i.val = rem →
      let pos := if i.val % 2 = 0 then w.length + 1 else 0
      let cond := ((∃ j : Fin p.n, i.val ≤ j.val ∧ p.AcceptableRem j w.length) ∧ compl = false) ∨
                  (¬ (∃ j : Fin p.n, i.val ≤ j.val ∧ p.AcceptableRem j w.length) ∧ compl = true)
      (cond → ExitsAccept p compl w (some ⟨i, modState p i w.length⟩) pos) ∧
      (¬ cond → ExitsReject (raskinSwDFAGen p compl) w (some ⟨i, modState p i w.length⟩) pos)
  | 0, i, hrem => by exfalso; have := i.isLt; omega
  | rem + 1, i, hrem => by
      dsimp only
      have hlen := TwoWayDFA.fullTape_length w
      have hacc_mod : p.AcceptableRem i (modState p i w.length).val ↔ p.AcceptableRem i w.length :=
        p.acceptableRem_mod_iff i w.length
      let cur : Option (CycleState p) := some ⟨i, modState p i w.length⟩
      by_cases heven : i.val % 2 = 0
      · simp only [heven, ↓reduceIte]
        by_cases hi_acc : p.AcceptableRem i w.length
        · have hdec : decide (p.AcceptableRem i (modState p i w.length).val) = true :=
            decide_eq_true (hacc_mod.mpr hi_acc)
          have hfound : ∃ j : Fin p.n, i.val ≤ j.val ∧ p.AcceptableRem j w.length := ⟨i, le_rfl, hi_acc⟩
          cases compl with
          | false =>
              exact ⟨fun _ => ⟨1, by
                rw [runTape_one]; exact stepTape_R_exit _ _ cur none (w.length + 1) (by omega)
                  (fullTape_get_last w)
                  (by simp only [raskinSwDFAGen, cur, heven, hdec, Bool.false_eq_true, ↓reduceIte])
                  (by omega)⟩,
                fun h => absurd (Or.inl ⟨hfound, rfl⟩) h⟩
          | true =>
              exact ⟨fun hc => hc.elim (fun h => by cases h.2) (fun h => absurd hfound h.1),
                fun _ => ⟨1, Or.inr ⟨cur, by
                  rw [runTape_one]; exact stepTape_R_exit _ _ cur cur (w.length + 1) (by omega)
                    (fullTape_get_last w)
                    (by simp only [raskinSwDFAGen, cur, heven, hdec, ↓reduceIte]) (by omega), rfl⟩⟩⟩
        · have hdec : decide (p.AcceptableRem i (modState p i w.length).val) = false :=
            decide_eq_false (fun h => hi_acc (hacc_mod.mp h))
          by_cases hnext : i.val + 1 < p.n
          · have hrem' : p.n - (i.val + 1) = rem := by omega
            let i' : Fin p.n := ⟨i.val + 1, hnext⟩
            have hodd' : i'.val % 2 ≠ 0 := by dsimp [i']; omega
            have hfound_iff := found_from_succ_iff p w.length hi_acc hnext
            have hstep1 : (raskinSwDFAGen p compl).runTape (TwoWayDFA.fullTape w) 1
                cur (w.length + 1) = .running (some ⟨i', zeroMod p i'⟩) w.length := by
              rw [runTape_one]
              simpa [Nat.add_sub_cancel] using stepTape_L_run (raskinSwDFAGen p compl)
                (TwoWayDFA.fullTape w) cur (some ⟨i', zeroMod p i'⟩) (w.length + 1)
                (by omega) (fullTape_get_last w)
                (by simp only [raskinSwDFAGen, cur, heven, hdec, Bool.false_eq_true,
                  hnext, ↓reduceIte, ↓reduceDIte, i']) (by omega)
            have htot : (raskinSwDFAGen p compl).runTape (TwoWayDFA.fullTape w) (1 + w.length)
                cur (w.length + 1) = .running (some ⟨i', modState p i' w.length⟩) 0 := by
              rw [TwoWayDFA.runTape_add, hstep1]
              simpa [zeroMod] using oddPass_sweep p compl w i' hodd' w.length le_rfl (zeroMod p i')
            have ih := raskinSwDFAGen_from_checkpoint p compl w rem i' hrem'
            simp only [hodd', ↓reduceIte] at ih
            have hpre := exits_of_run_prefix p compl w htot
            exact ⟨fun hc => hpre.1 (ih.1 (by rwa [← hfound_iff])),
              fun hnc => hpre.2 (ih.2 (by rwa [← hfound_iff]))⟩
          · have hnotfound := not_found_last p w.length hi_acc hnext
            cases compl with
            | false =>
                exact ⟨fun hc => hc.elim (fun h => absurd h.1 hnotfound) (fun h => by cases h.2),
                  fun _ => ⟨1, Or.inr ⟨cur, by
                    rw [runTape_one]; exact stepTape_R_exit _ _ cur cur (w.length + 1) (by omega)
                      (fullTape_get_last w) (by simp only [raskinSwDFAGen, cur, heven, hdec,
                        Bool.false_eq_true, hnext, ↓reduceIte, ↓reduceDIte]) (by omega), rfl⟩⟩⟩
            | true =>
                exact ⟨fun _ => ⟨1, by
                  rw [runTape_one]; exact stepTape_R_exit _ _ cur none (w.length + 1) (by omega)
                    (fullTape_get_last w) (by simp only [raskinSwDFAGen, cur, heven, hdec,
                      Bool.false_eq_true, hnext, ↓reduceIte, ↓reduceDIte]) (by omega)⟩,
                  fun h => absurd (Or.inr ⟨hnotfound, rfl⟩) h⟩
      · simp only [heven, ↓reduceIte]
        by_cases hi_acc : p.AcceptableRem i w.length
        · have hdec : decide (p.AcceptableRem i (modState p i w.length).val) = true :=
            decide_eq_true (hacc_mod.mpr hi_acc)
          have hfound : ∃ j : Fin p.n, i.val ≤ j.val ∧ p.AcceptableRem j w.length := ⟨i, le_rfl, hi_acc⟩
          cases compl with
          | false =>
              have hstep1 : (raskinSwDFAGen p false).runTape (TwoWayDFA.fullTape w) 1 cur 0 =
                  .running none 1 := by
                rw [runTape_one]; exact stepTape_R_run _ _ cur none 0 (by omega) (fullTape_get_zero w)
                  (by simp only [raskinSwDFAGen, cur, heven, hdec, Bool.false_eq_true, ↓reduceIte])
                  (by omega)
              exact ⟨fun _ => (exits_of_run_prefix p false w hstep1).1
                ⟨w.length + 1, acceptSweep_exitsRight p false w w.length 1 (by omega)⟩,
                fun h => absurd (Or.inl ⟨hfound, rfl⟩) h⟩
          | true =>
              exact ⟨fun hc => hc.elim (fun h => by cases h.2) (fun h => absurd hfound h.1),
                fun _ => ⟨1, Or.inl ⟨cur, by
                  rw [runTape_one]; exact stepTape_L_exit _ _ cur cur (by omega) (fullTape_get_zero w)
                    (by simp only [raskinSwDFAGen, cur, heven, hdec, ↓reduceIte])⟩⟩⟩
        · have hdec : decide (p.AcceptableRem i (modState p i w.length).val) = false :=
            decide_eq_false (fun h => hi_acc (hacc_mod.mp h))
          by_cases hnext : i.val + 1 < p.n
          · have hrem' : p.n - (i.val + 1) = rem := by omega
            let i' : Fin p.n := ⟨i.val + 1, hnext⟩
            have heven' : i'.val % 2 = 0 := by dsimp [i']; omega
            have hfound_iff := found_from_succ_iff p w.length hi_acc hnext
            have hstep1 : (raskinSwDFAGen p compl).runTape (TwoWayDFA.fullTape w) 1 cur 0 =
                .running (some ⟨i', zeroMod p i'⟩) 1 := by
              rw [runTape_one]
              exact stepTape_R_run _ _ cur (some ⟨i', zeroMod p i'⟩) 0 (by omega)
                (fullTape_get_zero w) (by simp only [raskinSwDFAGen, cur, heven, hdec,
                  Bool.false_eq_true, hnext, ↓reduceIte, ↓reduceDIte, i']) (by omega)
            have htot : (raskinSwDFAGen p compl).runTape (TwoWayDFA.fullTape w) (1 + w.length)
                cur 0 = .running (some ⟨i', modState p i' w.length⟩) (w.length + 1) := by
              rw [TwoWayDFA.runTape_add, hstep1]
              have hsub1 : w.length + 1 - w.length = 1 := by omega
              simpa [zeroMod, hsub1] using
                evenPass_sweep p compl w i' heven' w.length le_rfl (zeroMod p i')
            have ih := raskinSwDFAGen_from_checkpoint p compl w rem i' hrem'
            simp only [heven', ↓reduceIte] at ih
            have hpre := exits_of_run_prefix p compl w htot
            exact ⟨fun hc => hpre.1 (ih.1 (by rwa [← hfound_iff])),
              fun hnc => hpre.2 (ih.2 (by rwa [← hfound_iff]))⟩
          · have hnotfound := not_found_last p w.length hi_acc hnext
            cases compl with
            | false =>
                exact ⟨fun hc => hc.elim (fun h => absurd h.1 hnotfound) (fun h => by cases h.2),
                  fun _ => ⟨1, Or.inl ⟨cur, by
                    rw [runTape_one]; exact stepTape_L_exit _ _ cur cur (by omega)
                      (fullTape_get_zero w) (by simp only [raskinSwDFAGen, cur, heven, hdec,
                        Bool.false_eq_true, hnext, ↓reduceIte, ↓reduceDIte])⟩⟩⟩
            | true =>
                have hstep1 : (raskinSwDFAGen p true).runTape (TwoWayDFA.fullTape w) 1 cur 0 =
                    .running none 1 := by
                  rw [runTape_one]; exact stepTape_R_run _ _ cur none 0 (by omega)
                    (fullTape_get_zero w) (by simp only [raskinSwDFAGen, cur, heven, hdec,
                      Bool.false_eq_true, hnext, ↓reduceIte, ↓reduceDIte]) (by omega)
                exact ⟨fun _ => (exits_of_run_prefix p true w hstep1).1
                  ⟨w.length + 1, acceptSweep_exitsRight p true w w.length 1 (by omega)⟩,
                  fun h => absurd (Or.inr ⟨hnotfound, rfl⟩) h⟩

/-- Correctness and halting of `raskinSwDFAGen p compl`: it halts on every unary word `w`,
accepting iff `(raskinUFA p).accepts w` when `compl = false` and iff `not (raskinUFA p).accepts w`
when `compl = true`. -/
theorem raskinSwDFAGen_spec (p : RaskinParams) (compl : Bool) (w : List Unit) :
    (raskinSwDFAGen p compl).halts w ∧
      ((raskinSwDFAGen p compl).accepts w ↔
        if compl then ¬ (raskinUFA p).accepts w else (raskinUFA p).accepts w) := by
  let i0 : Fin p.n := ⟨0, p.hn⟩
  let q0 : Option (CycleState p) := some ⟨i0, zeroMod p i0⟩
  have hlen := TwoWayDFA.fullTape_length w
  have hstep0 : (raskinSwDFAGen p compl).runTape (TwoWayDFA.fullTape w) 1
      (raskinSwDFAGen p compl).start 0 = .running q0 1 := by
    rw [runTape_one]
    exact stepTape_R_run _ _ (raskinSwDFAGen p compl).start q0 0 (by omega) (fullTape_get_zero w)
      (by simp [raskinSwDFAGen, q0, i0]) (by omega)
  have htot0 : (raskinSwDFAGen p compl).runTape (TwoWayDFA.fullTape w) (1 + w.length)
      (raskinSwDFAGen p compl).start 0 =
      .running (some ⟨i0, modState p i0 w.length⟩) (w.length + 1) := by
    rw [TwoWayDFA.runTape_add, hstep0]
    have hsub1 : w.length + 1 - w.length = 1 := by omega
    simpa [q0, zeroMod, hsub1] using evenPass_sweep p compl w i0 rfl w.length le_rfl (zeroMod p i0)
  have hcp := raskinSwDFAGen_from_checkpoint p compl w p.n i0 (by simp [i0])
  simp only [i0, Nat.zero_mod, ↓reduceIte, Nat.zero_le, true_and] at hcp
  have hpre0 := exits_of_run_prefix p compl w htot0
  have htri := (raskinSwDFAGen p compl).outcome_trichotomy w
  have hiff_ufa : (∃ j : Fin p.n, p.AcceptableRem j w.length) ↔ (raskinUFA p).accepts w :=
    (raskinUFA_accepts p w).symm
  by_cases hcond : ((∃ j : Fin p.n, p.AcceptableRem j w.length) ∧ compl = false) ∨
      (¬ (∃ j : Fin p.n, p.AcceptableRem j w.length) ∧ compl = true)
  · obtain ⟨s, hs⟩ := hpre0.1 (hcp.1 hcond)
    have hacc : (raskinSwDFAGen p compl).accepts w := ⟨s, none, hs, rfl⟩
    have hhalts : (raskinSwDFAGen p compl).halts w := ⟨s, by rw [hs]; trivial⟩
    refine ⟨hhalts, ⟨fun _ => ?_, fun _ => hacc⟩⟩
    cases compl <;> simp only [Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, and_false,
      and_true, or_false, false_or] at hcond ⊢
    · exact hiff_ufa.mp hcond
    · exact fun h => hcond (hiff_ufa.mpr h)
  · obtain ⟨s, hs⟩ := hpre0.2 (hcp.2 hcond)
    have hrej : (raskinSwDFAGen p compl).rejects w := by
      rcases hs with ⟨qf, hqf⟩ | ⟨qf, hqf, hrf⟩
      · exact Or.inl ⟨s, qf, hqf⟩
      · exact Or.inr ⟨s, qf, hqf, hrf⟩
    have hhalts : (raskinSwDFAGen p compl).halts w := by
      rcases hs with ⟨_, hqf⟩ | ⟨_, hqf, _⟩ <;> exact ⟨s, by rw [hqf]; trivial⟩
    refine ⟨hhalts, ⟨fun ha => absurd ⟨ha, hrej⟩ htri.2.1, fun hrhs => False.elim (hcond ?_)⟩⟩
    cases compl <;> simp only [Bool.false_eq_true, ↓reduceIte] at hrhs
    · exact Or.inl ⟨hiff_ufa.mpr hrhs, rfl⟩
    · exact Or.inr ⟨fun h => hrhs (hiff_ufa.mp h), rfl⟩

/-- **ICALP Lemma 14:** Both `L(raskinUFA p)` and `L(raskinUFA p)^c` are recognized by halting
sweeping two-way DFAs with exact state count `1 + sum_i m_i <= 2 + sum_i m_i`. -/
theorem lemma14_swdfa_languages_and_size (p : RaskinParams) :
    IsSweepingTwoWayDFA (raskinSwDFA p) ∧
    IsSweepingTwoWayDFA (raskinSwDFACompl p) ∧
    Fintype.card (Option (CycleState p)) = 1 + ∑ i : Fin p.n, p.modulus i ∧
    Fintype.card (Option (CycleState p)) ≤ 2 + ∑ i : Fin p.n, p.modulus i ∧
    (∀ w, (raskinSwDFA p).halts w ∧ ((raskinSwDFA p).accepts w ↔ (raskinUFA p).accepts w)) ∧
    (∀ w, (raskinSwDFACompl p).halts w ∧
      ((raskinSwDFACompl p).accepts w ↔ ¬ (raskinUFA p).accepts w)) := by
  refine ⟨raskinSwDFAGen_isSweeping p false, raskinSwDFAGen_isSweeping p true,
    raskinSingleStartUFA_card p, by rw [raskinSingleStartUFA_card]; omega,
    fun w => by simpa [raskinSwDFA] using raskinSwDFAGen_spec p false w,
    fun w => by simpa [raskinSwDFACompl] using raskinSwDFAGen_spec p true w⟩

/-! ## Section 3: Unary NFA Cycle Pumping and ICALP Lemma 11 -/

/-- Extracts a segment reachability witness from a valid `AcceptingRun` of a unary `RS59NFA`. -/
private theorem acceptingRun_reaches_segment {Q : Type} (B : RS59NFA Q Unit)
    (w : List Unit) (r : AcceptingRun B w) :
    ∀ (d a : ℕ) (h : a + d ≤ w.length),
      B.reaches (r.state ⟨a, by omega⟩) (List.replicate d ()) (r.state ⟨a + d, by omega⟩)
  | 0, a, _ => rfl
  | d + 1, a, h => by
      rw [List.replicate_succ, RS59NFA.reaches_cons]
      have ha : a < w.length := by omega
      refine ⟨r.state ⟨a + 1, by omega⟩, ?_, ?_⟩
      · have hst := r.step_mem ⟨a, ha⟩
        have hunit : w[a]'ha = () := rfl
        rw [hunit] at hst
        exact hst
      · have ih := acceptingRun_reaches_segment B w r d (a + 1) (by omega)
        simpa [Nat.add_assoc, Nat.add_comm 1 d] using ih

/-- Iterating a unary cycle `s` times from state `q` returns to `q` on `() ^ (x * s)`. -/
private theorem reaches_cycle_iter {Q : Type} (B : RS59NFA Q Unit) {q : Q} {x : ℕ}
    (hcyc : B.reaches q (List.replicate x ()) q) :
    ∀ s : ℕ, B.reaches q (List.replicate (x * s) ()) q
  | 0 => by simp
  | s + 1 => by
      rw [Nat.mul_succ, List.replicate_add, RS59NFA.reaches_append]
      exact ⟨q, reaches_cycle_iter B hcyc s, hcyc⟩

/-- **Unary NFA Cycle Pumping:** Any accepting run of a finite unary `RS59NFA` `B` on a word `w`
with `|Q| <= w.length` contains a pumpable cycle of length `1 <= x <= |Q|` with `x + y = w.length`
such that `B` accepts `() ^ (x * s + y)` for every `s : Nat`. -/
theorem unary_nfa_cycle_pumping {Q : Type} [Fintype Q] (B : RS59NFA Q Unit)
    (w : List Unit) (hlen : Fintype.card Q ≤ w.length) (hacc : B.accepts w) :
    ∃ x y : ℕ, 1 ≤ x ∧ x ≤ Fintype.card Q ∧ x + y = w.length ∧
      ∀ s : ℕ, B.accepts (List.replicate (x * s + y) ()) := by
  obtain ⟨r⟩ := (accepts_iff_nonempty_acceptingRun B w).mp hacc
  let f : Fin (Fintype.card Q + 1) → Q := fun i => r.state ⟨i.val, by omega⟩
  have hcard : Fintype.card Q < Fintype.card (Fin (Fintype.card Q + 1)) := by
    rw [Fintype.card_fin]; omega
  obtain ⟨a, b, hab, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have ha_lt := a.isLt
  have hb_lt := b.isLt
  have hpair : ∃ (u v : ℕ) (hu : u < w.length + 1) (hv : v < w.length + 1),
      u < v ∧ v ≤ Fintype.card Q ∧ r.state ⟨u, hu⟩ = r.state ⟨v, hv⟩ := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt | hgt
    · exact ⟨a.val, b.val, by omega, by omega, hlt, by omega, hfeq⟩
    · exact ⟨b.val, a.val, by omega, by omega, hgt, by omega, hfeq.symm⟩
  obtain ⟨u, v, hu_lt, hv_lt, huv, hv_le, hst_eq⟩ := hpair
  let x := v - u
  let y := w.length - x
  have hpref : B.reaches (r.state 0) (List.replicate u ()) (r.state ⟨u, by omega⟩) := by
    simpa using acceptingRun_reaches_segment B w r u 0 (by omega)
  have hcyc : B.reaches (r.state ⟨u, by omega⟩) (List.replicate x ()) (r.state ⟨u, by omega⟩) := by
    have h := acceptingRun_reaches_segment B w r x u (by omega)
    have huv_eq : u + x = v := Nat.add_sub_of_le (le_of_lt huv)
    simpa [huv_eq, hst_eq] using h
  have hsuff : B.reaches (r.state ⟨u, by omega⟩) (List.replicate (w.length - v) ())
      (r.state (Fin.last w.length)) := by
    have h := acceptingRun_reaches_segment B w r (w.length - v) v (by omega)
    have hsum : v + (w.length - v) = w.length := Nat.add_sub_of_le (by omega)
    have hlast : (⟨v + (w.length - v), by omega⟩ : Fin (w.length + 1)) = Fin.last w.length :=
      Fin.ext hsum
    rw [hlast, ← hst_eq] at h
    exact h
  refine ⟨x, y, by omega, by omega, by omega, fun s => ?_⟩
  refine ⟨r.state 0, r.state (Fin.last w.length), r.start_mem, ?_, r.accept_mem⟩
  have hlen_eq : x * s + y = u + x * s + (w.length - v) := by omega
  rw [hlen_eq, List.replicate_add, List.replicate_add, RS59NFA.reaches_append]
  refine ⟨r.state ⟨u, by omega⟩, ?_, hsuff⟩
  rw [RS59NFA.reaches_append]
  exact ⟨r.state ⟨u, by omega⟩, hpref, reaches_cycle_iter B hcyc s⟩

/-- **ICALP Lemma 11 (Pure-Nat 3/5 Form):**
For any `p : RaskinParams` whose tournament has no inbound-covering set of size `<= 2 * b ^ 2`
and whose primes satisfy `forall v, M <= p.P v` (`2 <= M`), every finite unary `RS59NFA` `B`
recognizing the complement of `raskinUFA p` satisfies `M ^ (3 * b ^ n) < |Q_B| ^ 5`. -/
theorem lemma11_complement_nfa_pow_bound (p : RaskinParams) {M : ℕ}
    (hM2 : 2 ≤ M) (hM : ∀ v, M ≤ p.P v)
    (hno : p.T.NoSmallInboundCovering (2 * p.b ^ 2))
    {Q : Type} [Fintype Q] (B : RS59NFA Q Unit)
    (hcomp : ∀ w : List Unit, B.accepts w ↔ ¬ (raskinUFA p).accepts w) :
    M ^ (3 * p.b ^ p.n) < (Fintype.card Q) ^ 5 := by
  have hnil : B.accepts [] := by
    rw [hcomp, raskinUFA_accepts]; rintro ⟨i, hi⟩; exact p.not_acceptableRem_zero i hi
  have hQ_pos : 1 ≤ Fintype.card Q := by
    obtain ⟨q₀, _, _, _, _⟩ := hnil; exact Fintype.card_pos_iff.mpr ⟨q₀⟩
  let L := Fintype.card Q * p.allPrimesProd
  have hB_L : B.accepts (List.replicate L ()) := by
    rw [hcomp, raskinUFA_accepts]; rintro ⟨i, hi⟩
    simp only [List.length_replicate] at hi
    exact p.not_acceptableRem_of_allPrimesProd_dvd i (dvd_mul_left _ _) hi
  obtain ⟨x, y, hx1, hx_le, hxy_eq, hpump⟩ := unary_nfa_cycle_pumping B (List.replicate L ())
    (by simpa using Nat.le_mul_of_pos_right (Fintype.card Q) p.allPrimesProd_pos) hB_L
  simp only [List.length_replicate] at hxy_eq
  have hnone : ∀ (s : ℕ) (i : Fin p.n), ¬ p.AcceptableRem i (x * s + y) := fun s i hi =>
    ((hcomp _).mp (hpump s)) ((raskinUFA_accepts p _).mpr ⟨i, by simpa using hi⟩)
  exact lt_of_lt_of_le (p.lemma12_pow_lower_bound hM2 hM (by omega) hno
    (hxy_eq ▸ dvd_mul_left _ _) hnone) (Nat.pow_le_pow_left hx_le 5)

/-! ## Section 4: Superpolynomial Lower Bounds for All `d >= 1` (ICALP Theorems 1 & 15) -/

/-- Exact pure-`Nat` exponent-comparison inequality proving `((n + 1) * (8 * M) ^ b^(n - 1)) ^ (10 * d)
< M ^ (6 * N)` for ALL `d >= 1` (`b = 2 * d`, `h = 2 * b ^ 2`, `n = 3 * h ^ 2 * 2 ^ h`,
`N = b ^ n`, `M = max (2 ^ 16) (N ^ 2)`). -/
theorem raskin18_final_exp_ineq {d : ℕ} (hd : 1 ≤ d) :
    let b := 2 * d
    let h := 2 * b ^ 2
    let n := 3 * h ^ 2 * 2 ^ h
    let N := b ^ n
    let M := max (2 ^ 16) (N ^ 2)
    ((n + 1) * (8 * M) ^ (b ^ (n - 1))) ^ (10 * d) < M ^ (6 * N) := by
  intro b h n N M
  have hb2 : 2 ≤ b := by dsimp [b]; omega
  have hh8 : 8 ≤ h := by dsimp [h, b]; nlinarith
  have h2h : 256 ≤ 2 ^ h := by
    have : 2 ^ 8 ≤ 2 ^ h := Nat.pow_le_pow_right (by omega) hh8; omega
  have hn_ge : 49152 ≤ n := by dsimp [n]; nlinarith
  have h10d_le_n : 10 * d ≤ n := by
    have h1 : 8 * d ≤ h := by dsimp [h, b]; nlinarith
    have h2 : 1 ≤ h * 2 ^ h := by nlinarith
    dsimp [n]; nlinarith
  have hn1_lt_N : n + 1 < N := by
    have hstep : ∀ m : ℕ, 4 ≤ m → 2 * m < 2 ^ m := fun m hm => by
      induction m, hm using Nat.le_induction with
      | base => decide
      | succ m hm ih => rw [pow_succ']; omega
    exact lt_of_lt_of_le (lt_of_le_of_lt (by omega) (hstep n (by omega)))
      (Nat.pow_le_pow_left hb2 n)
  have h10d_le_N : 10 * d ≤ N :=
    le_trans h10d_le_n (le_of_lt (lt_of_le_of_lt (Nat.le_succ n) hn1_lt_N))
  have hN_gt_2_15 : 2 ^ 15 < N :=
    lt_of_lt_of_le (Nat.pow_lt_pow_right (by omega) (by omega)) (Nat.pow_le_pow_left hb2 n)
  have hM_pos : 0 < M := lt_of_lt_of_le (by decide) (le_max_left (2 ^ 16) (N ^ 2))
  have hfactor1 : (n + 1) ^ (10 * d) < N ^ N :=
    lt_of_lt_of_le (Nat.pow_lt_pow_left hn1_lt_N (by omega))
      (Nat.pow_le_pow_right (by omega) h10d_le_N)
  have hfactor2 : 2 ^ (15 * N) < N ^ N := by
    rw [pow_mul]; exact Nat.pow_lt_pow_left hN_gt_2_15 (by omega)
  have hprod_lt : (n + 1) ^ (10 * d) * 2 ^ (15 * N) < M ^ N :=
    calc
      (n + 1) ^ (10 * d) * 2 ^ (15 * N)
          < N ^ N * N ^ N := Nat.mul_lt_mul'' hfactor1 hfactor2
      _ = (N ^ 2) ^ N := by rw [sq, mul_pow]
      _ ≤ M ^ N := Nat.pow_le_pow_left (le_max_right (2 ^ 16) (N ^ 2)) N
  have hexp_5N : b ^ (n - 1) * (10 * d) = 5 * N := by
    have hbn : b * b ^ (n - 1) = N := by
      dsimp [N]; rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
    calc b ^ (n - 1) * (10 * d) = 5 * (b * b ^ (n - 1)) := by dsimp [b]; ring
      _ = 5 * N := by rw [hbn]
  calc
    ((n + 1) * (8 * M) ^ (b ^ (n - 1))) ^ (10 * d)
        = (n + 1) ^ (10 * d) * (8 * M) ^ (b ^ (n - 1) * (10 * d)) := by rw [mul_pow, ← pow_mul]
    _ = (n + 1) ^ (10 * d) * (8 ^ (5 * N) * M ^ (5 * N)) := by rw [hexp_5N, mul_pow]
    _ = ((n + 1) ^ (10 * d) * 2 ^ (15 * N)) * M ^ (5 * N) := by
          rw [show (8 : ℕ) ^ (5 * N) = 2 ^ (15 * N) by
            rw [show (8 : ℕ) = 2 ^ 3 by decide, ← pow_mul]; ring_nf]; ring
    _ < M ^ N * M ^ (5 * N) := Nat.mul_lt_mul_of_pos_right hprod_lt (pow_pos hM_pos _)
    _ = M ^ (6 * N) := by rw [← pow_add]; ring_nf

/-- **ICALP Theorem 1 / arXiv Theorems 4 & 10 (Unconditional for All `d >= 1`):**
For every `d >= 1`, there exists `p : RaskinParams` such that:
- `raskinUFA p` (simple Chrobak, `sum_i m_i` states) and `raskinSingleStartUFA p` (single-start,
  `1 + sum_i m_i` states) are unambiguous unary `1UFA`s accepting the exact same language;
- `raskinSwDFA p` and `raskinSwDFACompl p` are halting sweeping two-way DFAs with `1 + sum_i m_i`
  (`<= 2 + sum_i m_i`) states recognizing `L(raskinUFA p)` and `L(raskinUFA p)^c`;
- `|raskinUFA p|` satisfies the ICALP `Lemma 6` two-sided size bounds; and
- EVERY unary `1NFA` `B` recognizing `L(raskinUFA p)^c` strictly exceeds BOTH
  `|raskinUFA p| ^ d` AND `|raskinSwDFACompl p| ^ d` states. -/
theorem theorem1_raskin18_unary_ufa_complement_lb {d : ℕ} (hd : 1 ≤ d) :
    let b := 2 * d
    let h := 2 * b ^ 2
    let n := 3 * h ^ 2 * 2 ^ h
    let N := b ^ n
    let M := max (2 ^ 16) (N ^ 2)
    ∃ p : RaskinParams,
      p.n = n ∧ p.b = b ∧
      IsUnambiguousNFA (raskinUFA p) ∧
      IsUnambiguousNFA (raskinSingleStartUFA p) ∧
      (∀ w, (raskinSingleStartUFA p).accepts w ↔ (raskinUFA p).accepts w) ∧
      IsSweepingTwoWayDFA (raskinSwDFA p) ∧
      IsSweepingTwoWayDFA (raskinSwDFACompl p) ∧
      (∀ w, (raskinSwDFA p).halts w ∧ ((raskinSwDFA p).accepts w ↔ (raskinUFA p).accepts w)) ∧
      (∀ w, (raskinSwDFACompl p).halts w ∧
        ((raskinSwDFACompl p).accepts w ↔ ¬ (raskinUFA p).accepts w)) ∧
      (n * M ^ (b ^ (n - 1)) ≤ Fintype.card (CycleState p) ∧
        Fintype.card (CycleState p) ≤ n * (8 * M) ^ (b ^ (n - 1))) ∧
      (∀ (Q : Type) [Fintype Q] (B : RS59NFA Q Unit),
        (∀ w, B.accepts w ↔ ¬ (raskinUFA p).accepts w) →
          (Fintype.card (CycleState p)) ^ d < Fintype.card Q ∧
          (Fintype.card (Option (CycleState p))) ^ d < Fintype.card Q) := by
  intro b h n N M
  have hb2 : 2 ≤ b := by dsimp [b]; omega
  have hh3 : 3 ≤ h := by dsimp [h, b]; nlinarith
  have hn1 : 1 ≤ n := by
    have : 1 ≤ 2 ^ h := Nat.one_le_pow h 2 (by omega)
    dsimp [n]; nlinarith
  obtain ⟨T, hT⟩ := Tournament.exists_tournament_noSmallInboundCovering_exact hh3
  obtain ⟨p, hpn, hpb, hpT, hpP⟩ := RaskinParams.exists_of_chebyshev hn1 hb2 T
  have hno_p : p.T.NoSmallInboundCovering (2 * p.b ^ 2) := by
    cases p with
    | mk _ _ _ _ pT _ _ _ _ =>
        dsimp at hpn hpb hpT; subst hpn; subst hpb
        exact (eq_of_heq hpT).symm ▸ hT
  have hM2 : 2 ≤ M := le_trans (by decide) (le_max_left (2 ^ 16) (N ^ 2))
  have hM_le_P : ∀ v, M ≤ p.P v := fun v => by simpa [M, N] using (hpP v).1
  have hP_le_8M : ∀ v, p.P v ≤ 8 * M := fun v => by simpa [M, N] using (hpP v).2
  have hsz_lb : n * M ^ (b ^ (n - 1)) ≤ Fintype.card (CycleState p) := by
    rw [raskinUFA_card]
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin p.n)))
      fun i _ => p.pow_le_modulus hM_le_P i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    exact (show p.n * M ^ (p.b ^ (p.n - 1)) = n * M ^ (b ^ (n - 1)) by rw [hpn, hpb]) ▸ hsum
  have hsz_ub : Fintype.card (CycleState p) ≤ n * (8 * M) ^ (b ^ (n - 1)) := by
    rw [raskinUFA_card]
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin p.n)))
      fun i _ => p.modulus_le_pow hP_le_8M i
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
    exact (show p.n * (8 * M) ^ (p.b ^ (p.n - 1)) = n * (8 * M) ^ (b ^ (n - 1)) by rw [hpn, hpb]) ▸
      hsum
  have hsw := lemma14_swdfa_languages_and_size p
  refine ⟨p, hpn, hpb, raskinUFA_isUnambiguous p, raskinSingleStartUFA_isUnambiguous p,
    raskinSingleStartUFA_accepts p, hsw.1, hsw.2.1, hsw.2.2.2.2.1, hsw.2.2.2.2.2,
    ⟨hsz_lb, hsz_ub⟩, ?_⟩
  intro Q _ B hcomp
  have hlb_pow : M ^ (3 * N) < (Fintype.card Q) ^ 5 := by
    have h1 := lemma11_complement_nfa_pow_bound p hM2 hM_le_P hno_p B hcomp
    rwa [hpn, hpb] at h1
  have hopt_le : Fintype.card (Option (CycleState p)) ≤ (n + 1) * (8 * M) ^ (b ^ (n - 1)) := by
    rw [Fintype.card_option]
    have : 1 ≤ (8 * M) ^ (b ^ (n - 1)) := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hpow10_lt : (Fintype.card (Option (CycleState p)) ^ d) ^ 10 < (Fintype.card Q) ^ 10 := by
    have hsq : M ^ (6 * N) < (Fintype.card Q) ^ 10 := by
      have h1 := Nat.pow_lt_pow_left hlb_pow (by omega : 2 ≠ 0)
      rw [← pow_mul, ← pow_mul, show 3 * N * 2 = 6 * N by ring, show 5 * 2 = 10 by decide] at h1
      exact h1
    calc
      (Fintype.card (Option (CycleState p)) ^ d) ^ 10
          = (Fintype.card (Option (CycleState p))) ^ (10 * d) := by rw [← pow_mul, mul_comm]
      _ ≤ ((n + 1) * (8 * M) ^ (b ^ (n - 1))) ^ (10 * d) := Nat.pow_le_pow_left hopt_le _
      _ < M ^ (6 * N) := raskin18_final_exp_ineq hd
      _ < (Fintype.card Q) ^ 10 := hsq
  have hopt_lt : (Fintype.card (Option (CycleState p))) ^ d < Fintype.card Q := by
    by_contra hge
    exact not_lt_of_ge (Nat.pow_le_pow_left (by omega : Fintype.card Q ≤ _) 10) hpow10_lt
  have hbase_le : (Fintype.card (CycleState p)) ^ d ≤ (Fintype.card (Option (CycleState p))) ^ d := by
    rw [Fintype.card_option]; exact Nat.pow_le_pow_left (Nat.le_succ _) d
  exact ⟨lt_of_le_of_lt hbase_le hopt_lt, hopt_lt⟩

/-- **ICALP Theorem 15 (Unary `swDFA -> 1NFA` Superpolynomial Separation):**
For every `d >= 1`, there exists a finite halting unary sweeping two-way DFA `S` such that every
equivalent one-way `RS59NFA` `B` has strictly more than `|S| ^ d` states. -/
theorem theorem15_raskin18_swdfa_to_nfa_superpolynomial {d : ℕ} (hd : 1 ≤ d) :
    ∃ (Q_S : Type) (_ : Fintype Q_S) (S : TwoWayDFA Q_S Unit),
      IsSweepingTwoWayDFA S ∧ (∀ w, S.halts w) ∧
      ∀ (Q_B : Type) [Fintype Q_B] (B : RS59NFA Q_B Unit),
        (∀ w, B.accepts w ↔ S.accepts w) → (Fintype.card Q_S) ^ d < Fintype.card Q_B := by
  obtain ⟨p, _, _, _, _, _, _, hswC, _, hswC_spec, _, hlb⟩ :=
    theorem1_raskin18_unary_ufa_complement_lb hd
  refine ⟨Option (CycleState p), inferInstance, raskinSwDFACompl p, hswC,
    fun w => (hswC_spec w).1, fun Q_B _ B hB => ?_⟩
  exact (hlb Q_B B (fun w => (hB w).trans (hswC_spec w).2)).2

end PNP.Raskin18UnaryUFAComplementTheorem
