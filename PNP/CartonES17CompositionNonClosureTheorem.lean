/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import PNP.RS59TwoWayCrossingTableCore
import PNP.CartonES17TwoWayTwoTapeCore

/-!
# Composition Non-Closure for Two-Way Two-Tape Automata (`CartonES17`, `Theorem 5`)

Formalizes `Lemma 6`, `Lemma 7`, `Lemma 8`, and `Theorem 5` of Olivier Carton, Léo Exibard, and
Olivier Serre, *"Two-way Two-tape Automata"* (`arXiv:1710.00213v1` / *DLT 2017*,
`doi:10.1007/978-3-319-62809-7_10`), together with formal receipts for errata `[CES17-E3]` and
`[CES17-E4]`:

1. **`Lemma 6` for `2D2TA` via `stayClosure` + `shepherdsonDFA` (Section 1):**
   Fixes tape 1 to `u` (`m = (|u| + 2) · |Q|`), collapses `.Stay` transitions on tape 2 via bounded
   `stayClosure` (checking acceptance *before* cycle rejection, witnessed by the explicit
   `stayLoopAccepting_witness` negative control), embeds into `RS59FiniteAutomataCore.TwoWayDFA`,
   and applies `RS59TwoWayCrossingTableCore.shepherdsonDFA` to prove the unique-output bound
   `|v| < (m + 3)^{m + 3}`.
2. **`Lemma 6` for `2A2TA` and `2N2TA` (`0`-BB Prefix-Game Crossing Profile, Section 2):**
   Replaces the manuscript's external Kapoutsis citation with a self-contained finite prefix-game
   congruence (`LeftAccepts` / `prefixProfile`), proving `|v| < 2^{(m + 1) · 2^m}` for `2A2TA` and
   `|v| < 2^{(m + 1)^2}` for `2N2TA` (`0` black boxes).
3. **`Lemmas 7–8` — Synchronous Relations & Binary Counter `E` (Section 3):**
   Constructs a unified lockstep block-chain checker `syncChainDFA M` and block-format checker
   `blockFormatDFA`, proving `syncRel M ∈ 2D2TA` (`Lemma 8`) and `counterRel ∈ 2D2TA` (`Lemma 7`)
   with formal `[CES17-E4]` binary-increment overflow receipt (`0 ≤ i ≤ 2^n - 2`).
4. **`Theorem 5` & `[CES17-E3]` Erratum (Section 4):**
   Proves `E ∘ E ∉ 2D2TA` and `E ∘ E ∉ 2N2TA`; formally proves `[CES17-E3]` showing that
   `|(E ∘ E)(w)| < 2^{2^{2|w|}} ≤ 2^{2^{k|w|}} < 2^{(m + 1) · 2^m}` for all `k ≥ 2`, `|w| ≥ 4` (so
   `E ∘ E` cannot beat the `2A2TA` bound); and proves the repaired triple composition
   `E ∘ E ∘ E ∉ 2A2TA`, establishing non-closure under composition for all three classes.
-/

set_option autoImplicit false

namespace PNP.CartonES17CompositionNonClosureTheorem

open PNP.RS59FiniteAutomataCore
open PNP.RS59TwoWayCrossingTableCore
open PNP.CartonES17TwoWayTwoTapeCore

/-! ## Section 1: `Lemma 6` for `2D2TA` via `stayClosure` and `shepherdsonDFA` -/

/-- Pumping bound for unique-word languages of one-way DFAs (`RS59DFA`): if `A` accepts `w` and
accepts no other word, then `w.length < |P|`. -/
theorem rs59DFA_unique_word_length_lt {P α : Type} [Fintype P] (A : RS59DFA P α)
    (w : List α) (hacc : A.accepts w) (huniq : ∀ w', A.accepts w' → w' = w) :
    w.length < Fintype.card P := by
  by_contra hge
  have hle : Fintype.card P ≤ w.length := Nat.le_of_not_lt hge
  let f : Fin (w.length + 1) → P := fun k => A.eval (w.take k.val)
  have hcard : Fintype.card P < Fintype.card (Fin (w.length + 1)) := by
    rw [Fintype.card_fin]; omega
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hpair : ∃ a b : Fin (w.length + 1), a.val < b.val ∧ f a = f b := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact ⟨i, j, hlt, hfeq⟩
    · exact ⟨j, i, hgt, hfeq.symm⟩
  obtain ⟨a, b, hab, hfab⟩ := hpair
  let w' := w.take a.val ++ w.drop b.val
  have heval : A.eval w' = A.eval w := by
    change A.eval (w.take a.val ++ w.drop b.val) = A.eval w
    rw [RS59DFA.eval_append, show A.eval (w.take a.val) = A.eval (w.take b.val) from hfab,
      ← RS59DFA.eval_append, List.take_append_drop]
  have hacc' : A.accepts w' := by unfold RS59DFA.accepts at hacc ⊢; rw [heval]; exact hacc
  have hweq := huniq w' hacc'
  have hlen := congrArg List.length hweq
  simp only [w', List.length_append, List.length_take, List.length_drop] at hlen
  have ha_le : a.val ≤ w.length := by have := b.isLt; omega
  have hb_le : b.val ≤ w.length := Nat.le_of_lt_succ b.isLt
  omega

/-- Exact agreement between `TwoWayDFA.fullTape v` indexing and `tapeAt v`. -/
theorem fullTape_getElem_eq_tapeAt {α : Type} (v : List α) (j : ℕ)
    (hj : j < (TwoWayDFA.fullTape v).length) :
    (TwoWayDFA.fullTape v)[j]'hj = tapeAt v ⟨j, by simpa using hj⟩ := by
  have hlt : j < v.length + 2 := by simpa using hj
  by_cases h0 : j = 0
  · subst h0; simp [TwoWayDFA.fullTape, TwoWayDFA.prefixTape, tapeAt]
  · by_cases hle : j ≤ v.length
    · rw [tapeAt_interior v (by dsimp only; omega) (by dsimp only; exact hle)]
      simp only [TwoWayDFA.fullTape, TwoWayDFA.prefixTape]
      rw [List.getElem_append_left (by simp; omega)]
      cases j with
      | zero => omega
      | succ k => simp
    · have hlast : j = v.length + 1 := by omega
      rw [(tapeAt_eq_rightEnd_iff v _).mpr hlast]
      simp only [TwoWayDFA.fullTape, TwoWayDFA.prefixTape]
      rw [List.getElem_append_right (by simp; omega)]
      simp [hlast]

/-- Outcome of collapsing consecutive tape-2 `.Stay` steps on fixed tape 1 `u` and tape-2 symbol
`a₂`: accept immediately (checked *before* cycle detection), reject (halt/loop without accepting),
or move tape-2 head strictly `.L` or `.R` to a new combined state `(q', i')`. -/
inductive StayOutcome (S : Type) where
  -- Reached an accepting state within `≤ |S|` `.Stay` steps on tape 2.
  | accept
  -- Blocked or trapped in a non-accepting `.Stay` cycle on tape 2.
  | reject
  -- Exited the `.Stay` segment by moving head 2 strictly left or right into state `s'`.
  | move (s' : S) (d : Dir)
  deriving DecidableEq, Repr

/-- Converts a strict `Dir` (`.L` / `.R`) into `Move3`. -/
def dirToMove3 : Dir → Move3
  | .L => .L
  | .R => .R

/-- Bounded `.Stay`-closure evaluator on fixed tape 1 `u` and fixed tape-2 symbol `a₂`.
Checks `D.accept s.1` at every visited state *before* testing fuel exhaustion so `.Stay`-loops
passing through `F` accept. -/
def stayClosureAux {Q α : Type} (D : TwoWayTwoTapeDFA Q α) (u : List α)
    (a₂ : TapeSym α) : ℕ → Q × Fin (u.length + 2) → StayOutcome (Q × Fin (u.length + 2))
  | 0, s => if D.accept s.1 then .accept else .reject
  | k + 1, s =>
      if D.accept s.1 then .accept
      else match D.step s.1 (tapeAt u s.2) a₂ with
        | none => .reject
        | some (q', d₁, d₂) =>
            match Move3.stepPos u.length s.2 d₁ with
            | none => .reject
            | some i' =>
                match d₂ with
                | .Stay => stayClosureAux D u a₂ k (q', i')
                | .L => .move (q', i') .L
                | .R => .move (q', i') .R

/-- Full `.Stay`-closure using exact configuration-space fuel `|Q × Fin (|u| + 2)|`. -/
def stayClosure {Q α : Type} [Fintype Q] (D : TwoWayTwoTapeDFA Q α) (u : List α)
    (s : Q × Fin (u.length + 2)) (a₂ : TapeSym α) : StayOutcome (Q × Fin (u.length + 2)) :=
  stayClosureAux D u a₂ (Fintype.card (Q × Fin (u.length + 2))) s

/-- Two-state `2D2TA` that loops forever in `.Stay` while toggling between non-accepting (`false`)
and accepting (`true`) states — negative control showing accept-before-cycle-check is mandatory. -/
def stayLoopDFA : TwoWayTwoTapeDFA Bool Bool where
  start := false
  accept := fun b => b
  step := fun b _ _ => some (!b, .Stay, .Stay)
  boundary_safe := fun _ a₁ a₂ _ _ _ h => by
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl, rfl⟩
    cases a₁ <;> cases a₂ <;> simp [Move3.validFor]

/-- **Negative-control witness (`stayLoopAccepting_witness`):** `stayLoopDFA` enters a `.Stay`-loop
that passes through `F` (`true`), so `stayLoopDFA.Accepts [] []` holds and `stayClosure` returns
`.accept` (rather than `.reject`). -/
theorem stayLoopAccepting_witness :
    stayLoopDFA.Accepts [] [] ∧
    stayClosure stayLoopDFA [] (false, ⟨0, by decide⟩) .leftEnd = .accept :=
  ⟨⟨1, ⟨true, ⟨0, by decide⟩, ⟨0, by decide⟩⟩, rfl, rfl⟩, by decide⟩

/-- Soundness of `stayClosureAux` returning `.accept`: `D` reaches an accepting configuration within
`k` `.Stay` steps without moving head 2. -/
private theorem stayClosureAux_accept_sound {Q α : Type} (D : TwoWayTwoTapeDFA Q α)
    (u v : List α) (j : Fin (v.length + 2)) :
    ∀ (k : ℕ) (s : Q × Fin (u.length + 2)),
      stayClosureAux D u (tapeAt v j) k s = .accept →
      ∃ r c', D.runFrom u v r ⟨s.1, s.2, j⟩ = some c' ∧ D.accept c'.q = true
  | 0, s, h => by
      simp only [stayClosureAux] at h
      split at h
      · rename_i hacc; exact ⟨0, ⟨s.1, s.2, j⟩, rfl, hacc⟩
      · cases h
  | k + 1, s, h => by
      simp only [stayClosureAux] at h
      split at h
      · rename_i hacc; exact ⟨0, ⟨s.1, s.2, j⟩, rfl, hacc⟩
      · cases hst : D.step s.1 (tapeAt u s.2) (tapeAt v j) with
        | none => rw [hst] at h; cases h
        | some tr =>
            rcases tr with ⟨q', d₁, d₂⟩; rw [hst] at h; dsimp only at h
            cases hi : Move3.stepPos u.length s.2 d₁ with
            | none => rw [hi] at h; cases h
            | some i' =>
                rw [hi] at h; dsimp only at h
                cases d₂ with
                | L | R => cases h
                | Stay =>
                    obtain ⟨r, c', hrun, hacc⟩ := stayClosureAux_accept_sound D u v j k (q', i') h
                    have hstep : D.stepCfg u v ⟨s.1, s.2, j⟩ = some ⟨q', i', j⟩ :=
                      (D.stepCfg_eq_some_iff u v _ _).mpr ⟨d₁, .Stay, hst, hi, rfl⟩
                    exact ⟨r + 1, c', by simp [TwoWayTwoTapeDFA.runFrom, hstep, hrun], hacc⟩

/-- Soundness of `stayClosureAux` returning `.move s' d`: `D` executes `r ≥ 1` steps ending in a
valid strict move `d` to `⟨s'.1, s'.2, j'⟩`, and every strictly earlier configuration `< r` is
non-accepting. -/
private theorem stayClosureAux_move_sound {Q α : Type} (D : TwoWayTwoTapeDFA Q α)
    (u v : List α) (j : Fin (v.length + 2)) :
    ∀ (k : ℕ) (s s' : Q × Fin (u.length + 2)) (d : Dir),
      stayClosureAux D u (tapeAt v j) k s = .move s' d →
      ∃ (r : ℕ) (j' : Fin (v.length + 2)),
        1 ≤ r ∧
        Move3.stepPos v.length j (dirToMove3 d) = some j' ∧
        D.runFrom u v r ⟨s.1, s.2, j⟩ = some ⟨s'.1, s'.2, j'⟩ ∧
        ∀ t < r, ∀ c, D.runFrom u v t ⟨s.1, s.2, j⟩ = some c → D.accept c.q = false
  | 0, s, s', d, h => by simp only [stayClosureAux] at h; split at h <;> cases h
  | k + 1, s, s', d, h => by
      simp only [stayClosureAux] at h
      by_cases hacc : D.accept s.1 = true
      · simp [hacc] at h
      · have hna : D.accept s.1 = false := Bool.eq_false_iff.mpr hacc
        simp only [hna, Bool.false_eq_true, ↓reduceIte] at h
        cases hst : D.step s.1 (tapeAt u s.2) (tapeAt v j) with
        | none => rw [hst] at h; cases h
        | some tr =>
            rcases tr with ⟨q₁, d₁, d₂⟩; rw [hst] at h; dsimp only at h
            cases hi : Move3.stepPos u.length s.2 d₁ with
            | none => rw [hi] at h; cases h
            | some i₁ =>
                rw [hi] at h; dsimp only at h
                have hb2 := (D.boundary_safe s.1 (tapeAt u s.2) (tapeAt v j) q₁ d₁ d₂ hst).2
                cases d₂ with
                | Stay =>
                    obtain ⟨r, j', hr1, hj', hrun, hpre⟩ :=
                      stayClosureAux_move_sound D u v j k (q₁, i₁) s' d h
                    have hstep : D.stepCfg u v ⟨s.1, s.2, j⟩ = some ⟨q₁, i₁, j⟩ :=
                      (D.stepCfg_eq_some_iff u v _ _).mpr ⟨d₁, .Stay, hst, hi, rfl⟩
                    refine ⟨r + 1, j', by omega, hj',
                      by simp [TwoWayTwoTapeDFA.runFrom, hstep, hrun], fun t ht c hc => ?_⟩
                    cases t with
                    | zero => cases hc; exact hna
                    | succ t' =>
                        simp only [TwoWayTwoTapeDFA.runFrom, hstep, Option.bind_some] at hc
                        exact hpre t' (by omega) c hc
                | L =>
                    cases h
                    have hpos : 0 < j.val := by
                      by_contra h0; rw [(tapeAt_eq_leftEnd_iff v j).mpr (by omega)] at hb2; cases hb2
                    have hj' : Move3.stepPos v.length j .L = some ⟨j.val - 1, by omega⟩ := by
                      simp [Move3.stepPos, hpos]
                    have hstep : D.stepCfg u v ⟨s.1, s.2, j⟩ = some ⟨q₁, i₁, ⟨j.val - 1, by omega⟩⟩ :=
                      (D.stepCfg_eq_some_iff u v _ _).mpr ⟨d₁, .L, hst, hi, hj'⟩
                    refine ⟨1, ⟨j.val - 1, by omega⟩, le_rfl, hj',
                      by simp [TwoWayTwoTapeDFA.runFrom, hstep], fun t ht c hc => ?_⟩
                    cases t with
                    | zero => cases hc; exact hna
                    | succ _ => omega
                | R =>
                    cases h
                    have hlt : j.val + 1 < v.length + 2 := by
                      by_contra h0; have := j.isLt
                      rw [(tapeAt_eq_rightEnd_iff v j).mpr (by omega)] at hb2; cases hb2
                    have hj' : Move3.stepPos v.length j .R = some ⟨j.val + 1, hlt⟩ := by
                      simp [Move3.stepPos, hlt]
                    have hstep : D.stepCfg u v ⟨s.1, s.2, j⟩ = some ⟨q₁, i₁, ⟨j.val + 1, hlt⟩⟩ :=
                      (D.stepCfg_eq_some_iff u v _ _).mpr ⟨d₁, .R, hst, hi, hj'⟩
                    refine ⟨1, ⟨j.val + 1, hlt⟩, le_rfl, hj',
                      by simp [TwoWayTwoTapeDFA.runFrom, hstep], fun t ht c hc => ?_⟩
                    cases t with
                    | zero => cases hc; exact hna
                    | succ _ => omega

/-- Prefix trace characterization of `stayClosureAux` returning `.reject`: either `D` halts without
accepting in `< k` `.Stay` steps, or `D` takes `k` consecutive non-accepting `.Stay` steps at `j`. -/
private theorem stayClosureAux_reject_cases {Q α : Type} (D : TwoWayTwoTapeDFA Q α)
    (u v : List α) (j : Fin (v.length + 2)) :
    ∀ (k : ℕ) (s : Q × Fin (u.length + 2)),
      stayClosureAux D u (tapeAt v j) k s = .reject →
      (∀ t c, D.runFrom u v t ⟨s.1, s.2, j⟩ = some c → D.accept c.q = false) ∨
      (∀ t ≤ k, ∃ sₜ : Q × Fin (u.length + 2),
        D.runFrom u v t ⟨s.1, s.2, j⟩ = some ⟨sₜ.1, sₜ.2, j⟩ ∧ D.accept sₜ.1 = false)
  | 0, s, h => by
      simp only [stayClosureAux] at h
      by_cases hacc : D.accept s.1 = true
      · simp [hacc] at h
      · right; intro t ht; rcases show t = 0 by omega with rfl
        exact ⟨s, rfl, Bool.eq_false_iff.mpr hacc⟩
  | k + 1, s, h => by
      simp only [stayClosureAux] at h
      by_cases hacc : D.accept s.1 = true
      · simp [hacc] at h
      · have hna : D.accept s.1 = false := Bool.eq_false_iff.mpr hacc
        simp only [hna, Bool.false_eq_true, ↓reduceIte] at h
        cases hst : D.step s.1 (tapeAt u s.2) (tapeAt v j) with
        | none =>
            left; intro t c hc
            cases t with
            | zero => cases hc; exact hna
            | succ t' =>
                have hn : D.stepCfg u v ⟨s.1, s.2, j⟩ = none :=
                  (D.stepCfg_eq_none_iff u v _).mpr hst
                simp [TwoWayTwoTapeDFA.runFrom, hn] at hc
        | some tr =>
            rcases tr with ⟨q₁, d₁, d₂⟩; rw [hst] at h; dsimp only at h
            cases hi : Move3.stepPos u.length s.2 d₁ with
            | none =>
                have hb1 := (D.boundary_safe s.1 (tapeAt u s.2) (tapeAt v j) q₁ d₁ d₂ hst).1
                exfalso
                cases d₁ with
                | Stay => cases hi
                | L =>
                    by_cases h0 : 0 < s.2.val
                    · simp [Move3.stepPos, h0] at hi
                    · rw [(tapeAt_eq_leftEnd_iff u s.2).mpr (by omega)] at hb1; cases hb1
                | R =>
                    by_cases hlt : s.2.val + 1 < u.length + 2
                    · simp [Move3.stepPos, hlt] at hi
                    · have := s.2.isLt
                      rw [(tapeAt_eq_rightEnd_iff u s.2).mpr (by omega)] at hb1; cases hb1
            | some i₁ =>
                rw [hi] at h; dsimp only at h
                cases d₂ with
                | L | R => cases h
                | Stay =>
                    have hstep : D.stepCfg u v ⟨s.1, s.2, j⟩ = some ⟨q₁, i₁, j⟩ :=
                      (D.stepCfg_eq_some_iff u v _ _).mpr ⟨d₁, .Stay, hst, hi, rfl⟩
                    rcases stayClosureAux_reject_cases D u v j k (q₁, i₁) h with hno | hstay
                    · left; intro t c hc
                      cases t with
                      | zero => cases hc; exact hna
                      | succ t' =>
                          simp only [TwoWayTwoTapeDFA.runFrom, hstep, Option.bind_some] at hc
                          exact hno t' c hc
                    · right; intro t ht
                      cases t with
                      | zero => exact ⟨s, rfl, hna⟩
                      | succ t' =>
                          obtain ⟨sₜ, hr, hnaₜ⟩ := hstay t' (by omega)
                          exact ⟨sₜ, by simp [TwoWayTwoTapeDFA.runFrom, hstep, hr], hnaₜ⟩

/-- Soundness of full `stayClosure` returning `.reject`: by pigeonhole on `Q × Fin (|u| + 2)`,
`D` can never reach an accepting state from `⟨s.1, s.2, j⟩`. -/
private theorem stayClosure_reject_sound {Q α : Type} [Fintype Q] (D : TwoWayTwoTapeDFA Q α)
    (u v : List α) (j : Fin (v.length + 2)) (s : Q × Fin (u.length + 2))
    (h : stayClosure D u s (tapeAt v j) = .reject) :
    ∀ t c, D.runFrom u v t ⟨s.1, s.2, j⟩ = some c → D.accept c.q = false := by
  rcases stayClosureAux_reject_cases D u v j (Fintype.card (Q × Fin (u.length + 2))) s h with
    hno | hstay
  · exact hno
  · set N := Fintype.card (Q × Fin (u.length + 2))
    have hstep : ∀ i : Fin (N + 1), ∃ sᵢ : Q × Fin (u.length + 2),
        D.runFrom u v i.val ⟨s.1, s.2, j⟩ = some ⟨sᵢ.1, sᵢ.2, j⟩ ∧ D.accept sᵢ.1 = false :=
      fun i => hstay i.val (Nat.le_of_lt_succ i.isLt)
    choose f hf using hstep
    have hcard : Fintype.card (Q × Fin (u.length + 2)) < Fintype.card (Fin (N + 1)) := by
      rw [Fintype.card_fin]; exact Nat.lt_succ_self N
    obtain ⟨i, k, hik, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have hpair : ∃ a b : Fin (N + 1), a.val < b.val ∧ f a = f b := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hik) with hlt | hgt
      · exact ⟨i, k, hlt, hfeq⟩
      · exact ⟨k, i, hgt, hfeq.symm⟩
    obtain ⟨a, b, hab, hfab⟩ := hpair
    set p := b.val - a.val
    have hp_pos : 0 < p := Nat.sub_pos_of_lt hab
    have hcyc : D.runFrom u v p ⟨(f a).1, (f a).2, j⟩ = some ⟨(f a).1, (f a).2, j⟩ := by
      have hb := (hf b).1
      rw [show b.val = a.val + p by omega, D.runFrom_add u v a.val p, (hf a).1, Option.bind_some] at hb
      simpa [hfab] using hb
    have hiter : ∀ m, D.runFrom u v (m * p) ⟨(f a).1, (f a).2, j⟩ = some ⟨(f a).1, (f a).2, j⟩ := by
      intro m; induction m with
      | zero => simp [TwoWayTwoTapeDFA.runFrom]
      | succ m ih =>
          rw [Nat.succ_mul, D.runFrom_add u v (m * p) p, ih, Option.bind_some]; exact hcyc
    intro t c hc
    by_cases ht : t ≤ N
    · obtain ⟨sₜ, hrt, hnaₜ⟩ := hstay t ht
      rw [hrt, Option.some.injEq] at hc; subst hc; exact hnaₜ
    · set d := t - a.val
      have hd_eq : t = a.val + (d / p) * p + d % p := by
        have := Nat.div_add_mod d p; rw [Nat.mul_comm] at this; omega
      have hrem_lt : a.val + d % p < b.val := by
        have := Nat.mod_lt d hp_pos; omega
      have h1 : D.runFrom u v t ⟨s.1, s.2, j⟩ =
          D.runFrom u v (a.val + d % p) ⟨s.1, s.2, j⟩ := by
        rw [hd_eq, D.runFrom_add u v (a.val + (d / p) * p) (d % p),
          D.runFrom_add u v a.val ((d / p) * p), (hf a).1, Option.bind_some, hiter (d / p),
          Option.bind_some, D.runFrom_add u v a.val (d % p), (hf a).1, Option.bind_some]
      rw [h1] at hc
      obtain ⟨sₜ, hrt, hnaₜ⟩ := hstay (a.val + d % p) (by have := b.isLt; omega)
      rw [hrt, Option.some.injEq] at hc; subst hc; exact hnaₜ

/-- Embedding a `2D2TA` `D` with fixed tape 1 `u` into a single-tape `TwoWayDFA` over state space
`(Q × Fin (|u| + 2)) ⊕ Bool`: `.inl s` simulates `D` via `stayClosure`, `.inr true` sweeps right
to accept, and `.inr false` sweeps left to reject. -/
def toTwoWayDFA {Q α : Type} [Fintype Q] (D : TwoWayTwoTapeDFA Q α) (u : List α) :
    TwoWayDFA ((Q × Fin (u.length + 2)) ⊕ Bool) α where
  start := .inl (D.start, ⟨0, by omega⟩)
  accept := fun x => match x with | .inr true => true | _ => false
  step := fun x a₂ => match x with
    | .inr true => (.inr true, .R)
    | .inr false => (.inr false, .L)
    | .inl s => match stayClosure D u s a₂ with
        | .accept => (.inr true, .R)
        | .reject => (.inr false, .L)
        | .move s' d => (.inl s', d)

/-- Exact equivalence between `toTwoWayDFA D u` and `D` on tape 2. -/
theorem toTwoWayDFA_accepts_iff {Q α : Type} [Fintype Q] (D : TwoWayTwoTapeDFA Q α)
    (u v : List α) :
    (toTwoWayDFA D u).accepts v ↔ D.Accepts u v := by
  let M := toTwoWayDFA D u
  let tape := TwoWayDFA.fullTape v
  have hlen : tape.length = v.length + 2 := TwoWayDFA.fullTape_length v
  have hstepF : ∀ pos, M.stepTape tape (.inr false) pos =
      if pos < tape.length then
        if pos = 0 then .exitLeft (.inr false) else .running (.inr false) (pos - 1)
      else .exitLeft (.inr false) := fun pos => by
    unfold TwoWayDFA.stepTape; split <;> simp [M, toTwoWayDFA]
  have hstepT : ∀ pos, pos < tape.length → M.stepTape tape (.inr true) pos =
      if pos + 1 = tape.length then .exitRight (.inr true) else .running (.inr true) (pos + 1) := fun pos hlt => by
    unfold TwoWayDFA.stepTape; simp only [hlt, ↓reduceDIte]; rfl
  have hfalse : ∀ t pos qf, M.runTape tape t (.inr false) pos ≠ .exitRight qf := by
    intro t; induction t with
    | zero => intro _ _ h; cases h
    | succ t ih =>
        intro pos qf h; simp only [TwoWayDFA.runTape, hstepF] at h
        by_cases hlt : pos < tape.length
        · simp only [hlt, ↓reduceIte] at h
          by_cases h0 : pos = 0
          · simp only [h0, ↓reduceIte] at h; cases h
          · simp only [h0, ↓reduceIte] at h; exact ih (pos - 1) qf h
        · simp only [hlt, ↓reduceIte] at h; cases h
  have htrue_ex : ∀ rem pos, tape.length - pos = rem → pos < tape.length →
      ∃ T, M.runTape tape T (.inr true) pos = .exitRight (.inr true) := by
    intro rem; induction rem with
    | zero => intro _ _ _; omega
    | succ rem ih =>
        intro pos hrem hlt
        by_cases hlast : pos + 1 = tape.length
        · exact ⟨1, by simp [TwoWayDFA.runTape, hstepT pos hlt, hlast]⟩
        · obtain ⟨T, hT⟩ := ih (pos + 1) (by omega) (by omega)
          exact ⟨T + 1, by simp [TwoWayDFA.runTape, hstepT pos hlt, hlast, hT]⟩
  have hstepL : ∀ (s : Q × Fin (u.length + 2)) (j : Fin (v.length + 2)),
      M.stepTape tape (.inl s) j.val =
        match stayClosure D u s (tapeAt v j) with
        | .accept => if j.val + 1 = tape.length then .exitRight (.inr true) else .running (.inr true) (j.val + 1)
        | .reject => if j.val = 0 then .exitLeft (.inr false) else .running (.inr false) (j.val - 1)
        | .move s' .L => if j.val = 0 then .exitLeft (.inl s') else .running (.inl s') (j.val - 1)
        | .move s' .R => if j.val + 1 = tape.length then .exitRight (.inl s') else .running (.inl s') (j.val + 1) := by
    intro s j; have hjlt : j.val < tape.length := by rw [hlen]; exact j.isLt
    unfold TwoWayDFA.stepTape; simp only [hjlt, ↓reduceDIte]
    have hget : tape[j.val]'hjlt = tapeAt v j := fullTape_getElem_eq_tapeAt v j.val hjlt
    rw [hget]; dsimp only [M, toTwoWayDFA]
    cases stayClosure D u s (tapeAt v j) with
    | accept => rfl
    | reject => rfl
    | move s' d => cases d <;> rfl
  have hsound : ∀ t (s : Q × Fin (u.length + 2)) (j : Fin (v.length + 2)) qf,
      M.runTape tape t (.inl s) j.val = .exitRight qf → M.accept qf = true →
      ∃ r c', D.runFrom u v r ⟨s.1, s.2, j⟩ = some c' ∧ D.accept c'.q = true := by
    intro t; induction t with
    | zero => intro _ _ _ h; cases h
    | succ t ih =>
        intro s j qf h hacc
        simp only [TwoWayDFA.runTape, hstepL s j] at h
        cases hsc : stayClosure D u s (tapeAt v j) with
        | accept => exact stayClosureAux_accept_sound D u v j _ s hsc
        | reject =>
            rw [hsc] at h
            by_cases h0 : j.val = 0
            · simp only [h0, ↓reduceIte] at h; cases h
            · simp only [h0, ↓reduceIte] at h; exact absurd h (hfalse t (j.val - 1) qf)
        | move s' d =>
            rw [hsc] at h
            obtain ⟨r, j', _, hj', hrun, _⟩ := stayClosureAux_move_sound D u v j _ s s' d hsc
            cases d with
            | L =>
                have hpos : 0 < j.val := by
                  by_contra h0; simp [dirToMove3, Move3.stepPos, show ¬ (0 < j.val) by omega] at hj'
                have hj'v : j'.val = j.val - 1 := by
                  simp only [dirToMove3, Move3.stepPos, hpos, ↓reduceDIte, Option.some.injEq] at hj'
                  rw [← hj']
                simp only [show j.val ≠ 0 by omega, ↓reduceIte] at h
                rw [← hj'v] at h
                obtain ⟨r₂, c', hr₂, ha₂⟩ := ih s' j' qf h hacc
                exact ⟨r + r₂, c', by rw [D.runFrom_add u v r r₂, hrun, Option.bind_some]; exact hr₂, ha₂⟩
            | R =>
                have hlt : j.val + 1 < v.length + 2 := by
                  by_contra h0; simp [dirToMove3, Move3.stepPos, h0] at hj'
                have hj'v : j'.val = j.val + 1 := by
                  simp only [dirToMove3, Move3.stepPos, hlt, ↓reduceDIte, Option.some.injEq] at hj'
                  rw [← hj']
                simp only [show j.val + 1 ≠ tape.length by omega, ↓reduceIte] at h
                rw [← hj'v] at h
                obtain ⟨r₂, c', hr₂, ha₂⟩ := ih s' j' qf h hacc
                exact ⟨r + r₂, c', by rw [D.runFrom_add u v r r₂, hrun, Option.bind_some]; exact hr₂, ha₂⟩
  have hcomp : ∀ t (s : Q × Fin (u.length + 2)) (j : Fin (v.length + 2)) c',
      D.runFrom u v t ⟨s.1, s.2, j⟩ = some c' → D.accept c'.q = true →
      ∃ T, M.runTape tape T (.inl s) j.val = .exitRight (.inr true) := by
    intro t; induction t using Nat.strong_induction_on with
    | h t ih =>
        intro s j c' hrun hacc
        have hjlt : j.val < tape.length := by rw [hlen]; exact j.isLt
        cases hsc : stayClosure D u s (tapeAt v j) with
        | accept =>
            by_cases hlast : j.val + 1 = tape.length
            · exact ⟨1, by simp [TwoWayDFA.runTape, hstepL s j, hsc, hlast]⟩
            · obtain ⟨T, hT⟩ := htrue_ex (tape.length - (j.val + 1)) (j.val + 1) rfl (by omega)
              exact ⟨T + 1, by simp [TwoWayDFA.runTape, hstepL s j, hsc, hlast, hT]⟩
        | reject =>
            have hno := stayClosure_reject_sound D u v j s hsc t c' hrun
            rw [hno] at hacc; cases hacc
        | move s' d =>
            obtain ⟨r, j', hr1, hj', hrunr, hpre⟩ := stayClosureAux_move_sound D u v j _ s s' d hsc
            have hle : r ≤ t := by
              by_contra hlt; have := hpre t (by omega) c' hrun; rw [this] at hacc; cases hacc
            have hrem : D.runFrom u v (t - r) ⟨s'.1, s'.2, j'⟩ = some c' := by
              have h1 := hrun
              rw [show t = r + (t - r) by omega, D.runFrom_add u v r (t - r), hrunr,
                Option.bind_some] at h1
              exact h1
            obtain ⟨T, hT⟩ := ih (t - r) (by omega) s' j' c' hrem hacc
            refine ⟨T + 1, ?_⟩
            simp only [TwoWayDFA.runTape, hstepL s j, hsc]
            cases d with
            | L =>
                have hpos : 0 < j.val := by
                  by_contra h0; simp [dirToMove3, Move3.stepPos, show ¬ (0 < j.val) by omega] at hj'
                have hj'v : j'.val = j.val - 1 := by
                  simp only [dirToMove3, Move3.stepPos, hpos, ↓reduceDIte, Option.some.injEq] at hj'
                  rw [← hj']
                simp only [show j.val ≠ 0 by omega, ↓reduceIte, ← hj'v]; exact hT
            | R =>
                have hlt : j.val + 1 < v.length + 2 := by
                  by_contra h0; simp [dirToMove3, Move3.stepPos, h0] at hj'
                have hj'v : j'.val = j.val + 1 := by
                  simp only [dirToMove3, Move3.stepPos, hlt, ↓reduceDIte, Option.some.injEq] at hj'
                  rw [← hj']
                simp only [show j.val + 1 ≠ tape.length by omega, ↓reduceIte]; rw [← hj'v]; exact hT
  constructor
  · rintro ⟨t, qf, ht, hacc⟩
    exact hsound t (D.start, ⟨0, by omega⟩) ⟨0, by omega⟩ qf ht hacc
  · rintro ⟨t, c', ht, hacc⟩
    obtain ⟨T, hT⟩ := hcomp t (D.start, ⟨0, by omega⟩) ⟨0, by omega⟩ c' ht hacc
    exact ⟨T, .inr true, hT, rfl⟩

/-- **`Lemma 6` for `2D2TA` (Carton–Exibard–Serre 2017, Section 5.2):**
If a `2D2TA` `D` with `|Q|` states accepts `(u, v)` and accepts `(u, v')` for no `v' ≠ v`, then
`v.length < ((u.length + 2) * |Q| + 3) ^ ((u.length + 2) * |Q| + 3)`. -/
theorem lemma6_2D2TA_growth_bound {Q α : Type} [Fintype Q] [DecidableEq Q]
    (D : TwoWayTwoTapeDFA Q α) (u v : List α)
    (hacc : D.Accepts u v) (huniq : ∀ v', D.Accepts u v' → v' = v) :
    v.length < ((u.length + 2) * Fintype.card Q + 3) ^ ((u.length + 2) * Fintype.card Q + 3) := by
  let M := toTwoWayDFA D u
  let S := shepherdsonDFA M
  have hS_acc : S.accepts v := (shepherdson_2dfa_to_1dfa M v).mpr ((toTwoWayDFA_accepts_iff D u v).mpr hacc)
  have hS_uniq : ∀ v', S.accepts v' → v' = v := fun v' hv' =>
    huniq v' ((toTwoWayDFA_accepts_iff D u v').mp ((shepherdson_2dfa_to_1dfa M v').mp hv'))
  have hlt := rs59DFA_unique_word_length_lt S v hS_acc hS_uniq
  rw [shepherdsonDFA_card_eq] at hlt
  have hcard : Fintype.card ((Q × Fin (u.length + 2)) ⊕ Bool) + 1 =
      (u.length + 2) * Fintype.card Q + 3 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
    rw [Nat.mul_comm]
  rwa [hcard] at hlt

/-! ## Section 2: `Lemma 6` for `2A2TA` and `2N2TA` (`0`-BB Prefix-Game Crossing Profile) -/

/-- Symbol at cell `j : Fin (x.length + 1)` of the prefix tape `⊢ x`. -/
def prefixSym {α : Type} (x : List α) (j : Fin (x.length + 1)) : TapeSym α :=
  if h : j.val = 0 then .leftEnd else .sym (x[j.val - 1]'(by omega))

/-- For any suffix `y`, cell `j ≤ x.length` of `⊢ (x ++ y) ⊣` reads `prefixSym x j`. -/
private theorem tapeAt_append_prefix {α : Type} (x y : List α) (j : Fin (x.length + 1)) :
    tapeAt (x ++ y) ⟨j.val, by simp; omega⟩ = prefixSym x j := by
  unfold prefixSym; split
  · rename_i h0; exact (tapeAt_eq_leftEnd_iff (x ++ y) _).mpr h0
  · rename_i hne
    rw [tapeAt_interior (x ++ y) (by dsimp only; omega) (by dsimp only; simp; omega)]
    congr 1; exact List.getElem_append_left (by dsimp only; omega)

/-- For any prefixes `x₁, x₂` and shared suffix `y`, cells `xᵢ.length + 1 + off` read identically. -/
private theorem tapeAt_append_suffix {α : Type} (x₁ x₂ y : List α) (off : ℕ)
    (hoff : off ≤ y.length) :
    tapeAt (x₁ ++ y) ⟨x₁.length + 1 + off, by simp; omega⟩ =
    tapeAt (x₂ ++ y) ⟨x₂.length + 1 + off, by simp; omega⟩ := by
  by_cases hlast : off = y.length
  · rw [(tapeAt_eq_rightEnd_iff (x₁ ++ y) _).mpr (by simp; omega),
      (tapeAt_eq_rightEnd_iff (x₂ ++ y) _).mpr (by simp; omega)]
  · rw [tapeAt_interior (x₁ ++ y) (by dsimp only; omega) (by dsimp only; simp; omega),
      tapeAt_interior (x₂ ++ y) (by dsimp only; omega) (by dsimp only; simp; omega)]
    congr 1
    rw [List.getElem_append_right (by dsimp only; omega),
      List.getElem_append_right (by dsimp only; omega)]
    congr 1; dsimp only; omega

/-- Local successors from `(s, j)` inside the prefix tape `⊢ x`: either `.inl (s', j')` staying
inside `0 .. x.length`, or `.inr s'` exiting right across the boundary into cell `x.length + 1`. -/
def prefixSuccs {Q α : Type} (A : TwoWayTwoTapeAFA Q α) (u x : List α)
    (s : Q × Fin (u.length + 2)) (j : Fin (x.length + 1)) :
    List (((Q × Fin (u.length + 2)) × Fin (x.length + 1)) ⊕ (Q × Fin (u.length + 2))) :=
  (A.step s.1 (tapeAt u s.2) (prefixSym x j)).filterMap fun (q', d₁, d₂) =>
    match Move3.stepPos u.length s.2 d₁ with
    | none => none
    | some i' =>
        match d₂ with
        | .Stay => some (.inl ((q', i'), j))
        | .L => if h : 0 < j.val then some (.inl ((q', i'), ⟨j.val - 1, by omega⟩)) else none
        | .R => if h : j.val + 1 < x.length + 1 then
                  some (.inl ((q', i'), ⟨j.val + 1, h⟩))
                else some (.inr (q', i'))

/-- Embedding a prefix-tape successor into `Cfg Q u.length (x ++ y).length`. -/
private def embedPrefixSucc {Q α : Type} {u x y : List α} :
    (((Q × Fin (u.length + 2)) × Fin (x.length + 1)) ⊕ (Q × Fin (u.length + 2))) →
    Cfg Q u.length (x ++ y).length
  | .inl (s', j') => ⟨s'.1, s'.2, ⟨j'.val, by simp; omega⟩⟩
  | .inr s' => ⟨s'.1, s'.2, ⟨x.length + 1, by simp; omega⟩⟩

/-- Exact successor correspondence: `A.succs u (x ++ y)` at any prefix cell `j ≤ x.length` is
`prefixSuccs A u x` mapped through `embedPrefixSucc`. -/
private theorem succs_prefix_eq_map {Q α : Type} (A : TwoWayTwoTapeAFA Q α)
    (u x y : List α) (s : Q × Fin (u.length + 2)) (j : Fin (x.length + 1)) :
    A.succs u (x ++ y) ⟨s.1, s.2, ⟨j.val, by simp; omega⟩⟩ =
      (prefixSuccs A u x s j).map (embedPrefixSucc (u := u) (x := x) (y := y)) := by
  unfold TwoWayTwoTapeAFA.succs prefixSuccs
  rw [tapeAt_append_prefix x y j, List.map_filterMap]
  congr 1; funext tr; rcases tr with ⟨q', d₁, d₂⟩; dsimp only
  cases hi : Move3.stepPos u.length s.2 d₁ with
  | none => rfl
  | some i' =>
      cases d₂ with
      | Stay => rfl
      | L =>
          by_cases h0 : 0 < j.val
          · simp [Move3.stepPos, h0, embedPrefixSucc]
          · simp [Move3.stepPos, h0]
      | R =>
          have hltY : j.val + 1 < (x ++ y).length + 2 := by simp; omega
          by_cases hltX : j.val + 1 < x.length + 1
          · simp only [Move3.stepPos, hltY, ↓reduceDIte, hltX, Option.map_some, embedPrefixSucc]
          · have heq : j.val + 1 = x.length + 1 := by have := j.isLt; omega
            simp only [Move3.stepPos, hltY, ↓reduceDIte, hltX, Option.map_some, embedPrefixSucc]
            congr 1; exact congrArg (Cfg.mk q' i') (Fin.ext heq)

/-- Inductive winning-region predicate for the `2A2TA` prefix game on `⊢ x` with right-boundary
oracle `W : Q × Fin (|u| + 2) → Bool`: exiting right into `(s', x.length + 1)` wins iff `W s'`. -/
inductive LeftAccepts {Q α : Type} (A : TwoWayTwoTapeAFA Q α) (u x : List α)
    (W : Q × Fin (u.length + 2) → Bool) :
    Q × Fin (u.length + 2) → Fin (x.length + 1) → Prop where
  -- Immediate acceptance at an accepting control state.
  | acc {s j} : A.accept s.1 = true → LeftAccepts A u x W s j
  -- Existential move staying inside `⊢ x`.
  | exist_in {s j s' j'} : A.kind s.1 = .exist →
      Sum.inl (s', j') ∈ prefixSuccs A u x s j →
      LeftAccepts A u x W s' j' → LeftAccepts A u x W s j
  -- Existential move exiting right across `x` into oracle-accepted state `s'`.
  | exist_out {s j s'} : A.kind s.1 = .exist →
      Sum.inr s' ∈ prefixSuccs A u x s j →
      W s' = true → LeftAccepts A u x W s j
  -- Universal state: every interior successor wins and every right-exit successor satisfies `W`.
  | univ {s j} : A.kind s.1 = .univ →
      (∀ s' j', Sum.inl (s', j') ∈ prefixSuccs A u x s j → LeftAccepts A u x W s' j') →
      (∀ s', Sum.inr s' ∈ prefixSuccs A u x s j → W s' = true) →
      LeftAccepts A u x W s j

/-- Monotonicity of `LeftAccepts` in the boundary oracle `W`. -/
private theorem leftAccepts_mono {Q α : Type} {A : TwoWayTwoTapeAFA Q α} {u x : List α}
    {W₁ W₂ : Q × Fin (u.length + 2) → Bool} (hmono : ∀ s, W₁ s = true → W₂ s = true)
    {s : Q × Fin (u.length + 2)} {j : Fin (x.length + 1)}
    (h : LeftAccepts A u x W₁ s j) : LeftAccepts A u x W₂ s j := by
  induction h with
  | acc ha => exact .acc ha
  | exist_in hk hm _ ih => exact .exist_in hk hm ih
  | exist_out hk hm hw => exact .exist_out hk hm (hmono _ hw)
  | univ hk _ hu ih => exact .univ hk ih (fun s' hm => hmono s' (hu s' hm))

/-- Any winning strategy for the prefix game on `⊢ x` whose boundary oracle `W` is sound for `x ++ y`
lifts directly to an accepting run tree `A.AcceptsFrom u (x ++ y)`. -/
private theorem leftAccepts_to_acceptsFrom {Q α : Type} {A : TwoWayTwoTapeAFA Q α} {u x y : List α}
    {W : Q × Fin (u.length + 2) → Bool}
    (hW : ∀ s, W s = true → A.AcceptsFrom u (x ++ y) ⟨s.1, s.2, ⟨x.length + 1, by simp; omega⟩⟩)
    {s : Q × Fin (u.length + 2)} {j : Fin (x.length + 1)}
    (h : LeftAccepts A u x W s j) :
    A.AcceptsFrom u (x ++ y) ⟨s.1, s.2, ⟨j.val, by simp; omega⟩⟩ := by
  induction h with
  | acc ha => exact .acc ha
  | @exist_in s j s' j' hk hm _ ih =>
      refine .exist hk ?_ ih
      rw [succs_prefix_eq_map]; exact List.mem_map.mpr ⟨.inl (s', j'), hm, rfl⟩
  | @exist_out s j s' hk hm hw =>
      refine .exist hk ?_ (hW s' hw)
      rw [succs_prefix_eq_map]; exact List.mem_map.mpr ⟨.inr s', hm, rfl⟩
  | @univ s j hk _ hu ih =>
      refine .univ hk fun c' hc' => ?_
      rw [succs_prefix_eq_map, List.mem_map] at hc'
      obtain ⟨p, hp, rfl⟩ := hc'
      cases p with
      | inl sj => exact ih sj.1 sj.2 hp
      | inr s' => exact hW s' (hu s' hp)

-- Classical truth-value projection `Prop → Bool` without overriding local `Decidable` instances.
private noncomputable def propBool (P : Prop) : Bool :=
  @decide P (Classical.propDecidable P)

private theorem propBool_eq_true (P : Prop) : propBool P = true ↔ P :=
  @decide_eq_true_iff P (Classical.propDecidable P)

private theorem propBool_eq_propBool {P Q : Prop} : propBool P = propBool Q ↔ (P ↔ Q) :=
  @decide_eq_decide P Q (Classical.propDecidable P) (Classical.propDecidable Q)

/-- Finite prefix-profile state space for `2A2TA` on fixed tape-1 length `n`. -/
abbrev PrefixProfileType (Q : Type) (n : ℕ) :=
  (((Q × Fin (n + 2)) → Bool) → Bool) ×
  (((Q × Fin (n + 2)) → Bool) → (Q × Fin (n + 2)) → Bool)

/-- Finite prefix-game crossing profile of `A` on fixed tape 1 `u` and tape-2 prefix `x`:
tracks for every right-boundary oracle `W : S → Bool` (1) whether `A` can win from an initial
configuration `(q, 0, 0)`, and (2) for every re-entry state `s : S`, whether `A` wins from
`(s, |x|)`. -/
noncomputable def prefixProfile {Q α : Type} (A : TwoWayTwoTapeAFA Q α) (u x : List α) :
    PrefixProfileType Q u.length :=
  (fun W => propBool (∃ q, A.init q = true ∧ LeftAccepts A u x W (q, ⟨0, by omega⟩) ⟨0, by omega⟩),
   fun W s => propBool (LeftAccepts A u x W s ⟨x.length, Nat.lt_succ_self _⟩))

/-- Exact cardinality of the `2A2TA` prefix-profile type: `2 ^ ((m + 1) * 2 ^ m)` where
`m = (|u| + 2) * |Q|`. -/
theorem card_prefixProfile (Q : Type) [Fintype Q] [DecidableEq Q] (n : ℕ) :
    Fintype.card (PrefixProfileType Q n) =
    2 ^ (((n + 2) * Fintype.card Q + 1) * 2 ^ ((n + 2) * Fintype.card Q)) := by
  set m := (n + 2) * Fintype.card Q
  have hS : Fintype.card (Q × Fin (n + 2)) = m := by
    rw [Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]
  simp only [PrefixProfileType, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, hS]
  rw [← Nat.pow_mul, ← Nat.pow_add]
  congr 1; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm m (2 ^ m)]; omega

/-- **Prefix-Game Right Congruence (`prefixProfile_congruence`):**
Two tape-2 prefixes `x₁, x₂` with identical `prefixProfile A u` are indistinguishable under every
shared suffix `y`. -/
theorem prefixProfile_congruence {Q α : Type} (A : TwoWayTwoTapeAFA Q α) (u x₁ x₂ y : List α)
    (heq : prefixProfile A u x₁ = prefixProfile A u x₂) :
    A.Accepts u (x₁ ++ y) ↔ A.Accepts u (x₂ ++ y) := by
  have hdir : ∀ (p₁ p₂ : List α), prefixProfile A u p₁ = prefixProfile A u p₂ →
      A.Accepts u (p₁ ++ y) → A.Accepts u (p₂ ++ y) := by
    intro p₁ p₂ hpeq hacc
    let W₂ : (Q × Fin (u.length + 2)) → Bool := fun s =>
      propBool (A.AcceptsFrom u (p₂ ++ y) ⟨s.1, s.2, ⟨p₂.length + 1, by simp; omega⟩⟩)
    have hW₂_iff : ∀ s, W₂ s = true ↔
        A.AcceptsFrom u (p₂ ++ y) ⟨s.1, s.2, ⟨p₂.length + 1, by simp; omega⟩⟩ := fun s =>
      propBool_eq_true _
    have hinit_eq : (∃ q, A.init q = true ∧ LeftAccepts A u p₁ W₂ (q, ⟨0, by omega⟩) ⟨0, by omega⟩) ↔
        (∃ q, A.init q = true ∧ LeftAccepts A u p₂ W₂ (q, ⟨0, by omega⟩) ⟨0, by omega⟩) := by
      have h1 := congrArg (fun pr => pr.1 W₂) hpeq
      simpa only [prefixProfile, propBool_eq_propBool] using h1
    have hre_eq : ∀ s, LeftAccepts A u p₁ W₂ s ⟨p₁.length, Nat.lt_succ_self _⟩ ↔
        LeftAccepts A u p₂ W₂ s ⟨p₂.length, Nat.lt_succ_self _⟩ := fun s => by
      have h2 := congrArg (fun pr => pr.2 W₂ s) hpeq
      simpa only [prefixProfile, propBool_eq_propBool] using h2
    -- Structural induction transferring `AcceptsFrom u (p₁ ++ y)` to `(LeftAccepts p₁ W₂ / AcceptsFrom p₂)`.
    have hstep_suf : ∀ (c c' : Cfg Q u.length (p₁ ++ y).length) (hc : p₁.length < c.j.val),
        c' ∈ A.succs u (p₁ ++ y) c →
        ∃ j₂' : Fin ((p₂ ++ y).length + 2),
          ⟨c'.q, c'.i, j₂'⟩ ∈ A.succs u (p₂ ++ y)
            ⟨c.q, c.i, ⟨p₂.length + 1 + (c.j.val - (p₁.length + 1)), by have := c.j.isLt; simp at this ⊢; omega⟩⟩ ∧
          (if c'.j.val ≤ p₁.length then c'.j.val = p₁.length ∧ j₂'.val = p₂.length
           else j₂'.val = p₂.length + 1 + (c'.j.val - (p₁.length + 1))) := by
      intro c c' hc hm
      obtain ⟨d₁, d₂, hst, hi, hj⟩ := (A.mem_succs_iff u (p₁ ++ y) c c').mp hm
      set off := c.j.val - (p₁.length + 1)
      have hoff : off ≤ y.length := by have := c.j.isLt; simp at this; omega
      have hts : tapeAt (p₁ ++ y) c.j = tapeAt (p₂ ++ y) ⟨p₂.length + 1 + off, by simp; omega⟩ := by
        convert tapeAt_append_suffix p₁ p₂ y off hoff using 2; exact Fin.ext (by dsimp only [off]; omega)
      cases d₂ with
      | Stay =>
          have hjeq : c'.j = c.j := (Option.some.inj hj).symm
          refine ⟨⟨p₂.length + 1 + off, by simp; omega⟩, (A.mem_succs_iff u (p₂ ++ y) _ _).mpr
            ⟨d₁, .Stay, by rw [← hts]; exact hst, hi, rfl⟩,
            by simp [hjeq, show ¬ (c.j.val ≤ p₁.length) by omega, off]⟩
      | R =>
          have hlt1 : c.j.val + 1 < (p₁ ++ y).length + 2 := by
            by_contra h0; simp only [Move3.stepPos, h0, ↓reduceDIte] at hj; cases hj
          have hjv : c'.j.val = c.j.val + 1 := by
            simp only [Move3.stepPos, hlt1, ↓reduceDIte, Option.some.injEq] at hj
            exact (congrArg Fin.val hj).symm
          have hlt2 : p₂.length + 1 + off + 1 < (p₂ ++ y).length + 2 := by simp at hlt1 ⊢; omega
          refine ⟨⟨p₂.length + 1 + off + 1, hlt2⟩, (A.mem_succs_iff u (p₂ ++ y) _ _).mpr
            ⟨d₁, .R, by rw [← hts]; exact hst, hi, by
              simp only [Move3.stepPos, show p₂.length + 1 + (c.j.val - (p₁.length + 1)) + 1 < (p₂ ++ y).length + 2 by
                dsimp only [off] at hlt2; exact hlt2, ↓reduceDIte, Option.some.injEq]; rfl⟩,
            by simp only [show ¬ (c'.j.val ≤ p₁.length) by omega, ↓reduceIte]; omega⟩
      | L =>
          have hpos1 : 0 < c.j.val := by omega
          have hjv : c'.j.val = c.j.val - 1 := by
            simp only [Move3.stepPos, hpos1, ↓reduceDIte, Option.some.injEq] at hj
            exact (congrArg Fin.val hj).symm
          have hpos2 : 0 < p₂.length + 1 + off := by omega
          refine ⟨⟨p₂.length + 1 + off - 1, by simp; omega⟩, (A.mem_succs_iff u (p₂ ++ y) _ _).mpr
            ⟨d₁, .L, by rw [← hts]; exact hst, hi, by
              simp only [Move3.stepPos, show 0 < p₂.length + 1 + (c.j.val - (p₁.length + 1)) by omega,
                ↓reduceDIte, Option.some.injEq]; rfl⟩, ?_⟩
          by_cases hbd : c'.j.val ≤ p₁.length
          · simp only [hbd, ↓reduceIte]; omega
          · simp only [hbd, ↓reduceIte]; omega
    have hstep_suf_rev : ∀ (c : Cfg Q u.length (p₁ ++ y).length) (hc : p₁.length < c.j.val)
        (c₂' : Cfg Q u.length (p₂ ++ y).length),
        c₂' ∈ A.succs u (p₂ ++ y)
          ⟨c.q, c.i, ⟨p₂.length + 1 + (c.j.val - (p₁.length + 1)), by have := c.j.isLt; simp at this ⊢; omega⟩⟩ →
        ∃ j₁' : Fin ((p₁ ++ y).length + 2),
          ⟨c₂'.q, c₂'.i, j₁'⟩ ∈ A.succs u (p₁ ++ y) c ∧
          (if j₁'.val ≤ p₁.length then j₁'.val = p₁.length ∧ c₂'.j.val = p₂.length
           else c₂'.j.val = p₂.length + 1 + (j₁'.val - (p₁.length + 1))) := by
      intro c hc c₂' hm
      obtain ⟨d₁, d₂, hst, hi, hj⟩ := (A.mem_succs_iff u (p₂ ++ y) _ c₂').mp hm
      set off := c.j.val - (p₁.length + 1)
      have hoff : off ≤ y.length := by have := c.j.isLt; simp at this; omega
      have hts : tapeAt (p₁ ++ y) c.j = tapeAt (p₂ ++ y) ⟨p₂.length + 1 + off, by simp; omega⟩ := by
        convert tapeAt_append_suffix p₁ p₂ y off hoff using 2; exact Fin.ext (by dsimp only [off]; omega)
      cases d₂ with
      | Stay =>
          have hjeq : c₂'.j.val = p₂.length + 1 + off := (congrArg Fin.val (Option.some.inj hj)).symm
          refine ⟨c.j, (A.mem_succs_iff u (p₁ ++ y) c _).mpr ⟨d₁, .Stay, by rw [hts]; exact hst, hi, rfl⟩,
            by simp [show ¬ (c.j.val ≤ p₁.length) by omega, hjeq, off]⟩
      | R =>
          have hlt2 : p₂.length + 1 + off + 1 < (p₂ ++ y).length + 2 := by
            by_contra h0; dsimp only [Move3.stepPos] at hj
            have h0' : ¬ (p₂.length + 1 + (c.j.val - (p₁.length + 1)) + 1 < (p₂ ++ y).length + 2) := h0
            simp only [h0', ↓reduceDIte] at hj; cases hj
          have hjv : c₂'.j.val = p₂.length + 1 + off + 1 := by
            dsimp only [Move3.stepPos] at hj
            have hlt2' : p₂.length + 1 + (c.j.val - (p₁.length + 1)) + 1 < (p₂ ++ y).length + 2 := hlt2
            simp only [hlt2', ↓reduceDIte] at hj
            exact (congrArg Fin.val (Option.some.inj hj)).symm
          have hlt1 : c.j.val + 1 < (p₁ ++ y).length + 2 := by simp at hlt2 ⊢; omega
          refine ⟨⟨c.j.val + 1, hlt1⟩, (A.mem_succs_iff u (p₁ ++ y) c _).mpr
            ⟨d₁, .R, by rw [hts]; exact hst, hi, by simp only [Move3.stepPos, hlt1, ↓reduceDIte]⟩,
            by simp only [show ¬ (c.j.val + 1 ≤ p₁.length) by omega, ↓reduceIte]; omega⟩
      | L =>
          have hpos2 : 0 < p₂.length + 1 + off := by omega
          have hjv : c₂'.j.val = p₂.length + 1 + off - 1 := by
            dsimp only [Move3.stepPos] at hj
            have hpos2' : 0 < p₂.length + 1 + (c.j.val - (p₁.length + 1)) := hpos2
            simp only [hpos2', ↓reduceDIte] at hj
            exact (congrArg Fin.val (Option.some.inj hj)).symm
          have hpos1 : 0 < c.j.val := by omega
          refine ⟨⟨c.j.val - 1, by simp; omega⟩, (A.mem_succs_iff u (p₁ ++ y) c _).mpr
            ⟨d₁, .L, by rw [hts]; exact hst, hi, by simp only [Move3.stepPos, hpos1, ↓reduceDIte]⟩, ?_⟩
          by_cases hbd : c.j.val - 1 ≤ p₁.length
          · simp only [hbd, ↓reduceIte]; omega
          · simp only [hbd, ↓reduceIte]; omega
    have htrans : ∀ {c : Cfg Q u.length (p₁ ++ y).length}, A.AcceptsFrom u (p₁ ++ y) c →
        (∀ hle : c.j.val ≤ p₁.length, LeftAccepts A u p₁ W₂ (c.q, c.i) ⟨c.j.val, by omega⟩) ∧
        (∀ hgt : p₁.length < c.j.val,
          A.AcceptsFrom u (p₂ ++ y)
            ⟨c.q, c.i, ⟨p₂.length + 1 + (c.j.val - (p₁.length + 1)), by have := c.j.isLt; simp at this ⊢; omega⟩⟩) := by
      intro c ha; induction ha with
      | acc hacc => exact ⟨fun _ => .acc hacc, fun _ => .acc hacc⟩
      | @exist c c' hk hm _ ih =>
          constructor
          · intro hle
            have hm' : c' ∈ (prefixSuccs A u p₁ (c.q, c.i) ⟨c.j.val, by omega⟩).map
                (embedPrefixSucc (u := u) (x := p₁) (y := y)) := by
              rw [← succs_prefix_eq_map]; exact hm
            rw [List.mem_map] at hm'; obtain ⟨p, hp, rfl⟩ := hm'
            cases p with
            | inl sj => exact .exist_in hk hp (ih.1 (Nat.le_of_lt_succ sj.2.isLt))
            | inr s' =>
                refine .exist_out hk hp ((hW₂_iff s').mpr ?_)
                simpa [embedPrefixSucc] using ih.2 (by dsimp [embedPrefixSucc]; omega)
          · intro hgt
            obtain ⟨j₂', hm₂, hcase⟩ := hstep_suf c c' hgt hm
            refine .exist hk hm₂ ?_
            by_cases hbd : c'.j.val ≤ p₁.length
            · simp only [hbd, ↓reduceIte] at hcase
              have hl1 : LeftAccepts A u p₁ W₂ (c'.q, c'.i) ⟨p₁.length, Nat.lt_succ_self _⟩ := by
                have htmp := ih.1 hbd
                rwa [show (⟨c'.j.val, by omega⟩ : Fin (p₁.length + 1)) = ⟨p₁.length, Nat.lt_succ_self _⟩ from
                  Fin.ext hcase.1] at htmp
              have hl2 := (hre_eq (c'.q, c'.i)).mp hl1
              have hres := leftAccepts_to_acceptsFrom (fun s hs => (hW₂_iff s).mp hs) hl2
              rwa [show (⟨p₂.length, by simp; omega⟩ : Fin ((p₂ ++ y).length + 2)) = j₂' from
                Fin.ext hcase.2.symm] at hres
            · simp only [hbd, ↓reduceIte] at hcase
              have hres := ih.2 (by omega)
              rwa [show (⟨p₂.length + 1 + (c'.j.val - (p₁.length + 1)), by have := c'.j.isLt; simp at this ⊢; omega⟩ :
                Fin ((p₂ ++ y).length + 2)) = j₂' from Fin.ext hcase.symm] at hres
      | @univ c hk _ ih =>
          constructor
          · intro hle
            refine .univ hk (fun s' j' hp => ?_) (fun s' hp => ?_)
            · have hm : embedPrefixSucc (u := u) (x := p₁) (y := y) (.inl (s', j')) ∈ A.succs u (p₁ ++ y) c := by
                have hc_eq : c = ⟨(c.q, c.i).1, (c.q, c.i).2,
                    ⟨(⟨c.j.val, by omega⟩ : Fin (p₁.length + 1)).val, by simp; omega⟩⟩ := rfl
                rw [hc_eq, succs_prefix_eq_map]
                exact List.mem_map.mpr ⟨.inl (s', j'), hp, rfl⟩
              exact (ih _ hm).1 (Nat.le_of_lt_succ j'.isLt)
            · have hm : embedPrefixSucc (u := u) (x := p₁) (y := y) (.inr s') ∈ A.succs u (p₁ ++ y) c := by
                have hc_eq : c = ⟨(c.q, c.i).1, (c.q, c.i).2,
                    ⟨(⟨c.j.val, by omega⟩ : Fin (p₁.length + 1)).val, by simp; omega⟩⟩ := rfl
                rw [hc_eq, succs_prefix_eq_map]
                exact List.mem_map.mpr ⟨.inr s', hp, rfl⟩
              exact (hW₂_iff s').mpr (by simpa [embedPrefixSucc] using (ih _ hm).2 (by dsimp [embedPrefixSucc]; omega))
          · intro hgt
            refine .univ hk fun c₂' hm₂ => ?_
            obtain ⟨j₁', hm₁, hcase⟩ := hstep_suf_rev c hgt c₂' hm₂
            by_cases hbd : j₁'.val ≤ p₁.length
            · simp only [hbd, ↓reduceIte] at hcase
              have hl1 : LeftAccepts A u p₁ W₂ (c₂'.q, c₂'.i) ⟨p₁.length, Nat.lt_succ_self _⟩ := by
                have htmp := (ih _ hm₁).1 hbd
                rwa [show (⟨j₁'.val, by omega⟩ : Fin (p₁.length + 1)) = ⟨p₁.length, Nat.lt_succ_self _⟩ from
                  Fin.ext hcase.1] at htmp
              have hl2 := (hre_eq (c₂'.q, c₂'.i)).mp hl1
              have hres := leftAccepts_to_acceptsFrom (fun s hs => (hW₂_iff s).mp hs) hl2
              cases c₂'; dsimp only at hcase hres ⊢
              rwa [show (⟨p₂.length, by simp; omega⟩ : Fin ((p₂ ++ y).length + 2)) = _ from
                Fin.ext hcase.2.symm] at hres
            · simp only [hbd, ↓reduceIte] at hcase
              have hres := (ih _ hm₁).2 (Nat.lt_of_not_le hbd)
              cases c₂'; dsimp only at hcase hres ⊢
              have hjlt := j₁'.isLt
              rwa [show (⟨p₂.length + 1 + (j₁'.val - (p₁.length + 1)), by simp at hjlt ⊢; omega⟩ :
                Fin ((p₂ ++ y).length + 2)) = _ from Fin.ext hcase.symm] at hres
    obtain ⟨q, hq, hrun⟩ := hacc
    have hl1 : LeftAccepts A u p₁ W₂ (q, ⟨0, by omega⟩) ⟨0, by omega⟩ := (htrans hrun).1 (Nat.zero_le _)
    obtain ⟨q', hq', hl2⟩ := hinit_eq.mp ⟨q, hq, hl1⟩
    exact ⟨q', hq', leftAccepts_to_acceptsFrom (fun s hs => (hW₂_iff s).mp hs) hl2⟩
  exact ⟨hdir x₁ x₂ heq, hdir x₂ x₁ heq.symm⟩

/-- **`Lemma 6` for `2A2TA` (Carton–Exibard–Serre 2017, Section 5.2, `0`-BB):**
If a `2A2TA` `A` with `|Q|` states accepts `(u, v)` and accepts `(u, v')` for no `v' ≠ v`, then
`v.length < 2 ^ ((m + 1) * 2 ^ m)` where `m = (u.length + 2) * |Q|`. -/
theorem lemma6_2A2TA_growth_bound {Q α : Type} [Fintype Q] [DecidableEq Q]
    (A : TwoWayTwoTapeAFA Q α) (u v : List α)
    (hacc : A.Accepts u v) (huniq : ∀ v', A.Accepts u v' → v' = v) :
    v.length < 2 ^ (((u.length + 2) * Fintype.card Q + 1) * 2 ^ ((u.length + 2) * Fintype.card Q)) := by
  by_contra hge
  have hle : 2 ^ (((u.length + 2) * Fintype.card Q + 1) * 2 ^ ((u.length + 2) * Fintype.card Q)) ≤ v.length :=
    Nat.le_of_not_lt hge
  let f : Fin (v.length + 1) → PrefixProfileType Q u.length := fun k => prefixProfile A u (v.take k.val)
  have hcard : Fintype.card (PrefixProfileType Q u.length) < Fintype.card (Fin (v.length + 1)) := by
    rw [card_prefixProfile Q u.length, Fintype.card_fin]; omega
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hpair : ∃ a b : Fin (v.length + 1), a.val < b.val ∧ f a = f b := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact ⟨i, j, hlt, hfeq⟩
    · exact ⟨j, i, hgt, hfeq.symm⟩
  obtain ⟨a, b, hab, hfab⟩ := hpair
  let v' := v.take a.val ++ v.drop b.val
  have hacc' : A.Accepts u v' := by
    rw [prefixProfile_congruence A u (v.take a.val) (v.take b.val) (v.drop b.val) hfab,
      List.take_append_drop]
    exact hacc
  have hlen := congrArg List.length (huniq v' hacc')
  simp only [v', List.length_append, List.length_take, List.length_drop] at hlen
  have hb_le : b.val ≤ v.length := Nat.le_of_lt_succ b.isLt
  omega

/-- Linearization of `LeftAccepts` for purely existential (`2N2TA`) automata: winning with oracle `W`
decomposes into winning without exiting (`W ≡ false`) or exiting through a single state `t` with
`W t = true`. -/
private theorem leftAccepts_nfa_iff {Q α : Type} [DecidableEq Q] (N : TwoWayTwoTapeNFA Q α)
    (u x : List α) (W : Q × Fin (u.length + 2) → Bool)
    (s : Q × Fin (u.length + 2)) (j : Fin (x.length + 1)) :
    LeftAccepts N.toAFA u x W s j ↔
      LeftAccepts N.toAFA u x (fun _ => false) s j ∨
        ∃ t, W t = true ∧ LeftAccepts N.toAFA u x (fun r => r == t) s j := by
  constructor
  · intro h; induction h with
    | acc ha => exact Or.inl (.acc ha)
    | exist_in hk hm _ ih =>
        exact ih.elim (fun h => Or.inl (.exist_in hk hm h))
          (fun ⟨t, ht, h⟩ => Or.inr ⟨t, ht, .exist_in hk hm h⟩)
    | @exist_out s j s' hk hm hw =>
        exact Or.inr ⟨s', hw, .exist_out hk hm (by simp)⟩
    | univ hk => cases hk
  · rintro (h0 | ⟨t, ht, h1⟩)
    · exact leftAccepts_mono (fun _ h => by cases h) h0
    · exact leftAccepts_mono (fun r hr => by rw [beq_iff_eq] at hr; subst hr; exact ht) h1

/-- Quadratic crossing-relation profile state space for `2N2TA` on fixed tape-1 length `n`. -/
abbrev NfaPrefixProfileType (Q : Type) (n : ℕ) :=
  Option (Q × Fin (n + 2)) → Option (Q × Fin (n + 2)) → Bool

/-- Quadratic crossing-relation profile for `2N2TA`: `Option S → Option S → Bool`, encoding all
reachability pairs between `{start, re-enter s}` and `{accept inside, exit right at t}`. -/
noncomputable def nfaPrefixProfile {Q α : Type} [DecidableEq Q] (N : TwoWayTwoTapeNFA Q α)
    (u x : List α) : NfaPrefixProfileType Q u.length :=
  fun src dst =>
    let W : Q × Fin (u.length + 2) → Bool := match dst with
      | none => fun _ => false
      | some t => fun r => r == t
    match src with
    | none => propBool (∃ q, N.init q = true ∧ LeftAccepts N.toAFA u x W (q, ⟨0, by omega⟩) ⟨0, by omega⟩)
    | some s => propBool (LeftAccepts N.toAFA u x W s ⟨x.length, Nat.lt_succ_self _⟩)

/-- Exact cardinality of the `2N2TA` crossing-relation profile: `2 ^ ((m + 1) ^ 2)`. -/
theorem card_nfaPrefixProfile (Q : Type) [Fintype Q] [DecidableEq Q] (n : ℕ) :
    Fintype.card (NfaPrefixProfileType Q n) =
      2 ^ (((n + 2) * Fintype.card Q + 1) ^ 2) := by
  set m := (n + 2) * Fintype.card Q
  have hS : Fintype.card (Option (Q × Fin (n + 2))) = m + 1 := by
    rw [Fintype.card_option, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]
  simp only [NfaPrefixProfileType, Fintype.card_fun, Fintype.card_bool, hS]
  rw [← Nat.pow_mul, Nat.pow_two]

/-- Equal `nfaPrefixProfile` implies equal full `prefixProfile` for `N.toAFA`. -/
private theorem nfaPrefixProfile_implies_prefixProfile {Q α : Type} [DecidableEq Q]
    (N : TwoWayTwoTapeNFA Q α) (u x₁ x₂ : List α)
    (heq : nfaPrefixProfile N u x₁ = nfaPrefixProfile N u x₂) :
    prefixProfile N.toAFA u x₁ = prefixProfile N.toAFA u x₂ := by
  have hnone0 : (∃ q, N.init q = true ∧ LeftAccepts N.toAFA u x₁ (fun _ => false) (q, ⟨0, by omega⟩) ⟨0, by omega⟩) ↔
      (∃ q, N.init q = true ∧ LeftAccepts N.toAFA u x₂ (fun _ => false) (q, ⟨0, by omega⟩) ⟨0, by omega⟩) := by
    have h := congrFun (congrFun heq none) none
    simpa only [nfaPrefixProfile, propBool_eq_propBool] using h
  have hnoneS : ∀ t,
      (∃ q, N.init q = true ∧
        LeftAccepts N.toAFA u x₁ (fun r => r == t) (q, ⟨0, by omega⟩) ⟨0, by omega⟩) ↔
      (∃ q, N.init q = true ∧
        LeftAccepts N.toAFA u x₂ (fun r => r == t) (q, ⟨0, by omega⟩) ⟨0, by omega⟩) := fun t => by
    have h := congrFun (congrFun heq none) (some t)
    simpa only [nfaPrefixProfile, propBool_eq_propBool] using h
  have hsome0 : ∀ s,
      LeftAccepts N.toAFA u x₁ (fun _ => false) s ⟨x₁.length, Nat.lt_succ_self _⟩ ↔
      LeftAccepts N.toAFA u x₂ (fun _ => false) s ⟨x₂.length, Nat.lt_succ_self _⟩ := fun s => by
    have h := congrFun (congrFun heq (some s)) none
    simpa only [nfaPrefixProfile, propBool_eq_propBool] using h
  have hsomeS : ∀ s t,
      LeftAccepts N.toAFA u x₁ (fun r => r == t) s ⟨x₁.length, Nat.lt_succ_self _⟩ ↔
      LeftAccepts N.toAFA u x₂ (fun r => r == t) s ⟨x₂.length, Nat.lt_succ_self _⟩ := fun s t => by
    have h := congrFun (congrFun heq (some s)) (some t)
    simpa only [nfaPrefixProfile, propBool_eq_propBool] using h
  apply Prod.ext
  · funext W; simp only [prefixProfile, propBool_eq_propBool]
    constructor
    · rintro ⟨q, hq, hl⟩
      rcases (leftAccepts_nfa_iff N u x₁ W _ _).mp hl with h0 | ⟨t, ht, h1⟩
      · obtain ⟨q', hq', h0'⟩ := hnone0.mp ⟨q, hq, h0⟩
        exact ⟨q', hq', (leftAccepts_nfa_iff N u x₂ W _ _).mpr (Or.inl h0')⟩
      · obtain ⟨q', hq', h1'⟩ := (hnoneS t).mp ⟨q, hq, h1⟩
        exact ⟨q', hq', (leftAccepts_nfa_iff N u x₂ W _ _).mpr (Or.inr ⟨t, ht, h1'⟩)⟩
    · rintro ⟨q, hq, hl⟩
      rcases (leftAccepts_nfa_iff N u x₂ W _ _).mp hl with h0 | ⟨t, ht, h1⟩
      · obtain ⟨q', hq', h0'⟩ := hnone0.mpr ⟨q, hq, h0⟩
        exact ⟨q', hq', (leftAccepts_nfa_iff N u x₁ W _ _).mpr (Or.inl h0')⟩
      · obtain ⟨q', hq', h1'⟩ := (hnoneS t).mpr ⟨q, hq, h1⟩
        exact ⟨q', hq', (leftAccepts_nfa_iff N u x₁ W _ _).mpr (Or.inr ⟨t, ht, h1'⟩)⟩
  · funext W s; simp only [prefixProfile, propBool_eq_propBool]
    rw [leftAccepts_nfa_iff N u x₁ W, leftAccepts_nfa_iff N u x₂ W]
    exact ⟨fun h => h.elim (fun h0 => Or.inl ((hsome0 s).mp h0))
        (fun ⟨t, ht, h1⟩ => Or.inr ⟨t, ht, (hsomeS s t).mp h1⟩),
      fun h => h.elim (fun h0 => Or.inl ((hsome0 s).mpr h0))
        (fun ⟨t, ht, h1⟩ => Or.inr ⟨t, ht, (hsomeS s t).mpr h1⟩)⟩

/-- **`Lemma 6` for `2N2TA` (Carton–Exibard–Serre 2017, Section 5.2):**
If a `2N2TA` `N` with `|Q|` states accepts `(u, v)` and accepts `(u, v')` for no `v' ≠ v`, then
`v.length < 2 ^ (((u.length + 2) * |Q| + 1) ^ 2)`. -/
theorem lemma6_2N2TA_growth_bound {Q α : Type} [Fintype Q] [DecidableEq Q]
    (N : TwoWayTwoTapeNFA Q α) (u v : List α)
    (hacc : N.Accepts u v) (huniq : ∀ v', N.Accepts u v' → v' = v) :
    v.length < 2 ^ (((u.length + 2) * Fintype.card Q + 1) ^ 2) := by
  by_contra hge
  have hle : 2 ^ (((u.length + 2) * Fintype.card Q + 1) ^ 2) ≤ v.length := Nat.le_of_not_lt hge
  let f : Fin (v.length + 1) → NfaPrefixProfileType Q u.length := fun k => nfaPrefixProfile N u (v.take k.val)
  have hcard : Fintype.card (NfaPrefixProfileType Q u.length) < Fintype.card (Fin (v.length + 1)) := by
    rw [card_nfaPrefixProfile Q u.length, Fintype.card_fin]; omega
  obtain ⟨i, j, hij, hfeq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  have hpair : ∃ a b : Fin (v.length + 1), a.val < b.val ∧ f a = f b := by
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact ⟨i, j, hlt, hfeq⟩
    · exact ⟨j, i, hgt, hfeq.symm⟩
  obtain ⟨a, b, hab, hfab⟩ := hpair
  let v' := v.take a.val ++ v.drop b.val
  have hacc' : N.Accepts u v' := by
    rw [TwoWayTwoTapeNFA.accepts_iff_toAFA,
      prefixProfile_congruence N.toAFA u (v.take a.val) (v.take b.val) (v.drop b.val)
        (nfaPrefixProfile_implies_prefixProfile N u _ _ hfab),
      List.take_append_drop, ← TwoWayTwoTapeNFA.accepts_iff_toAFA]
    exact hacc
  have hlen := congrArg List.length (huniq v' hacc')
  simp only [v', List.length_append, List.length_take, List.length_drop] at hlen
  have hb_le : b.val ≤ v.length := Nat.le_of_lt_succ b.isLt
  omega

/-! ## Section 3: `Lemmas 7–8` — Synchronous Relations and the Binary-Counter Relation `E` -/

/-- Three-letter alphabet `{0, 1, #}` for synchronous bit-block chains and the binary counter `E`. -/
inductive CounterSym where
  -- Binary digit `0`.
  | b0
  -- Binary digit `1`.
  | b1
  -- Block delimiter `#`.
  | hash
  deriving DecidableEq, Repr

/-- `Fintype` instance for `CounterSym` (cardinality `3`). -/
instance instFintypeCounterSym : Fintype CounterSym :=
  Fintype.ofEquiv (Fin 3)
    ⟨fun i => match i.val with | 0 => .b0 | 1 => .b1 | _ => .hash,
     fun c => match c with | .b0 => ⟨0, by decide⟩ | .b1 => ⟨1, by decide⟩ | .hash => ⟨2, by decide⟩,
     fun i => by rcases i with ⟨v, hv⟩; rcases v with _ | _ | _ | k <;> first | rfl | omega,
     fun c => by cases c <;> rfl⟩

/-- Encodes a Boolean bit into `{b0, b1} ⊆ CounterSym`. -/
def boolToCounter (b : Bool) : CounterSym := if b then .b1 else .b0

/-- Encodes a list of Boolean blocks `bs = [b_0, ..., b_{k-1}]` as `# b_0 # b_1 # ... # b_{k-1} #`. -/
def encodeBlocks (bs : List (List Bool)) : List CounterSym :=
  .hash :: bs.flatMap fun b => b.map boolToCounter ++ [.hash]

/-- Recursive unfolding of `encodeBlocks (b :: rest)`. -/
theorem encodeBlocks_cons (b : List Bool) (rest : List (List Bool)) :
    encodeBlocks (b :: rest) = (.hash :: b.map boolToCounter) ++ encodeBlocks rest := by
  simp [encodeBlocks, List.flatMap_cons, List.append_assoc]

/-- Exact length of `encodeBlocks bs` when all blocks have uniform length `n`:
`1 + bs.length * (n + 1)`. -/
theorem encodeBlocks_length_uniform (n : ℕ) :
    ∀ (bs : List (List Bool)), (∀ b ∈ bs, b.length = n) →
      (encodeBlocks bs).length = 1 + bs.length * (n + 1)
  | [], _ => by simp [encodeBlocks]
  | b :: rest, h => by
      have hb := h b (List.mem_cons_self ..)
      have ih := encodeBlocks_length_uniform n rest fun x hx => h x (List.mem_cons_of_mem _ hx)
      rw [encodeBlocks_cons, List.length_append, List.length_cons, List.length_map, hb, ih,
        List.length_cons, Nat.add_mul, Nat.one_mul]; omega

/-- Delimiter lookup in `encodeBlocks bs`: position `r * (n + 1)` (`0 ≤ r ≤ bs.length`) holds `#`. -/
theorem encodeBlocks_getElem_hash (n : ℕ) :
    ∀ (bs : List (List Bool)), (∀ b ∈ bs, b.length = n) → ∀ (r : ℕ), r ≤ bs.length →
      ∀ (hidx : r * (n + 1) < (encodeBlocks bs).length),
      (encodeBlocks bs)[r * (n + 1)]'hidx = .hash
  | [], _, r, hr, _ => by rcases show r = 0 by simp at hr; omega with rfl; simp [encodeBlocks]
  | b :: rest, h, r, hr, hidx => by
      have hb := h b (List.mem_cons_self ..)
      cases r with
      | zero => simp [encodeBlocks]
      | succ r' =>
          have hshift : (r' + 1) * (n + 1) = (CounterSym.hash :: b.map boolToCounter).length + r' * (n + 1) := by
            rw [List.length_cons, List.length_map, hb, Nat.add_mul, Nat.one_mul]; omega
          have hidx' : r' * (n + 1) < (encodeBlocks rest).length := by
            rw [encodeBlocks_length_uniform n rest (fun x hx => h x (List.mem_cons_of_mem _ hx))]
            simp at hr; have := Nat.mul_le_mul_right (n + 1) (show r' ≤ rest.length by omega); omega
          rw [List.getElem_of_eq (encodeBlocks_cons b rest), List.getElem_append_right (by omega)]
          convert encodeBlocks_getElem_hash n rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
            r' (by simp at hr; omega) hidx' using 2; omega

/-- Bit lookup in `encodeBlocks bs`: position `r * (n + 1) + 1 + c` (`r < bs.length`, `c < n`)
holds `boolToCounter (bs[r][c])`. -/
theorem encodeBlocks_getElem_bit (n : ℕ) :
    ∀ (bs : List (List Bool)) (h : ∀ b ∈ bs, b.length = n) (r : ℕ) (hr : r < bs.length)
      (c : ℕ) (hc : c < n) (hidx : r * (n + 1) + 1 + c < (encodeBlocks bs).length),
      (encodeBlocks bs)[r * (n + 1) + 1 + c]'hidx =
        boolToCounter ((bs[r]'hr)[c]'(by rw [h _ (List.getElem_mem hr)]; exact hc))
  | [], _, _, hr, _, _, _ => by cases hr
  | b :: rest, h, r, hr, c, hc, hidx => by
      have hb := h b (List.mem_cons_self ..)
      cases r with
      | zero =>
          rw [List.getElem_of_eq (encodeBlocks_cons b rest),
            List.getElem_append_left (by simp [hb]; omega)]
          have h0 : 0 * (n + 1) + 1 + c = c + 1 := by omega
          simp only [h0, List.getElem_cons_succ, List.getElem_map, List.getElem_cons_zero]
      | succ r' =>
          have hlen1 : (CounterSym.hash :: b.map boolToCounter).length = n + 1 := by simp [hb]
          have hshift : (r' + 1) * (n + 1) + 1 + c = (n + 1) + (r' * (n + 1) + 1 + c) := by
            rw [Nat.add_mul, Nat.one_mul]; omega
          have hidx' : r' * (n + 1) + 1 + c < (encodeBlocks rest).length := by
            rw [encodeBlocks_cons, List.length_append, hlen1] at hidx; omega
          rw [List.getElem_of_eq (encodeBlocks_cons b rest),
            List.getElem_append_right (by rw [hlen1]; omega)]
          simp only [List.getElem_cons_succ]
          have heq := encodeBlocks_getElem_bit n rest (fun x hx => h x (List.mem_cons_of_mem _ hx))
            r' (by simp at hr; omega) c hc hidx'
          convert heq using 2; rw [hlen1]; omega

/-- Synchronous length-matched binary relation `syncRel M` (`Lemma 8`):
`(u, # a # b #)` where `|a| = |b| = |u|` and the one-way synchronous DFA `M` accepts `a.zip b`. -/
def syncRel {Q : Type} (M : RS59DFA Q (Bool × Bool)) (u v : List CounterSym) : Prop :=
  ∃ a b : List Bool, a.length = u.length ∧ b.length = u.length ∧
    M.accepts (a.zip b) ∧ v = encodeBlocks [a, b]

/-- Control states for the deterministic lockstep block-chain checker `syncChainDFA M`. -/
inductive SyncChainQ (Q : Type) where
  -- Initial state at `(0, 0)`: step `(Stay, R)` onto the leading `#` of block `0`.
  | init
  -- At `(0, start_r)` (`#` before block `r`): step `(Stay, R)` into `peekBits`.
  | atHash
  -- Scan right across block `r` bits to the `#` after block `r`.
  | peekBits
  -- One cell right of the `#` after block `r`: accept on `⊣`, else rewind to compare `(r, r + 1)`.
  | peekAfter
  -- Step left across the `#` after block `r`.
  | rewindHash
  -- Scan left across block `r` bits back to `#` before block `r`, then enter `readA M.start`.
  | rewindBits
  -- At `(0, a[c])` (or `#` when `c = n`): dispatch bit `a[c]` or finish pair `(a, b)` checking `M.accept q`.
  | readA (q : Q)
  -- Walk `(R, R)` from `a[c]` to `#`, measuring `n - c` onto tape 1.
  | seekHash (q : Q) (x : Bool)
  -- Walk `(R, R)` from `#` until head 1 hits `⊣`, landing on `b[c]`, then step `M`.
  | seekB (q : Q) (x : Bool)
  -- Walk `(L, L)` from `b[c]` back to `#`, restoring `n - c` on tape 1.
  | backHash (q : Q)
  -- Walk `(L, L)` from `#` until head 1 hits `⊢`, returning to `a[c]`, then advance to `a[c + 1]`.
  | backA (q : Q)
  -- Accepting state.
  | acc
  deriving DecidableEq, Repr

/-- `Fintype` instance for `SyncChainQ Q`. -/
instance instFintypeSyncChainQ (Q : Type) [Fintype Q] : Fintype (SyncChainQ Q) :=
  Fintype.ofEquiv (Fin 7 ⊕ (Q × Fin 3) ⊕ (Q × Bool × Bool))
    ⟨fun x => match x with
        | .inl ⟨0, _⟩ => .init | .inl ⟨1, _⟩ => .atHash | .inl ⟨2, _⟩ => .peekBits
        | .inl ⟨3, _⟩ => .peekAfter | .inl ⟨4, _⟩ => .rewindHash | .inl ⟨5, _⟩ => .rewindBits
        | .inl _ => .acc
        | .inr (.inl (q, ⟨0, _⟩)) => .readA q | .inr (.inl (q, ⟨1, _⟩)) => .backHash q
        | .inr (.inl (q, _)) => .backA q
        | .inr (.inr (q, x, false)) => .seekHash q x | .inr (.inr (q, x, true)) => .seekB q x,
     fun s => match s with
        | .init => .inl ⟨0, by decide⟩ | .atHash => .inl ⟨1, by decide⟩
        | .peekBits => .inl ⟨2, by decide⟩ | .peekAfter => .inl ⟨3, by decide⟩
        | .rewindHash => .inl ⟨4, by decide⟩ | .rewindBits => .inl ⟨5, by decide⟩
        | .acc => .inl ⟨6, by decide⟩
        | .readA q => .inr (.inl (q, ⟨0, by decide⟩))
        | .backHash q => .inr (.inl (q, ⟨1, by decide⟩))
        | .backA q => .inr (.inl (q, ⟨2, by decide⟩))
        | .seekHash q x => .inr (.inr (q, x, false))
        | .seekB q x => .inr (.inr (q, x, true)),
     fun x => by
       rcases x with ⟨v, hv⟩ | ⟨q, ⟨v, hv⟩⟩ | ⟨q, b, c⟩
       · rcases v with _ | _ | _ | _ | _ | _ | _ | k <;> first | rfl | omega
       · rcases v with _ | _ | _ | k <;> first | rfl | omega
       · cases c <;> rfl,
     fun s => by cases s <;> rfl⟩

/-- Deterministic two-way two-tape automaton checking that every consecutive pair `(b_r, b_{r+1})`
of length-`|u|` blocks (`|u| ≥ 1`) in `v = encodeBlocks bs` is accepted by the synchronous DFA `M`. -/
def syncChainDFA {Q : Type} (M : RS59DFA Q (Bool × Bool)) :
    TwoWayTwoTapeDFA (SyncChainQ Q) CounterSym where
  start := .init
  accept := fun s => match s with | .acc => true | _ => false
  step := fun s a₁ a₂ => match s with
    | .init => match a₂ with | .rightEnd => none | _ => some (.atHash, .Stay, .R)
    | .atHash => match a₂ with | .sym .hash => some (.peekBits, .Stay, .R) | _ => none
    | .peekBits => match a₂ with
        | .sym .b0 | .sym .b1 => some (.peekBits, .Stay, .R)
        | .sym .hash => some (.peekAfter, .Stay, .R)
        | _ => none
    | .peekAfter => match a₂ with
        | .rightEnd => some (.acc, .Stay, .Stay)
        | .sym .b0 | .sym .b1 => some (.rewindHash, .Stay, .L)
        | _ => none
    | .rewindHash => match a₂ with | .sym .hash => some (.rewindBits, .Stay, .L) | _ => none
    | .rewindBits => match a₂ with
        | .sym .b0 | .sym .b1 => some (.rewindBits, .Stay, .L)
        | .sym .hash => some (.readA M.start, .Stay, .R)
        | _ => none
    | .readA q => match a₂ with
        | .sym .b0 => some (.seekHash q false, .Stay, .Stay)
        | .sym .b1 => some (.seekHash q true, .Stay, .Stay)
        | .sym .hash => if M.accept q then some (.atHash, .Stay, .Stay) else none
        | _ => none
    | .seekHash q x => match a₂ with
        | .sym .b0 | .sym .b1 => match a₁ with | .rightEnd => none | _ => some (.seekHash q x, .R, .R)
        | .sym .hash => some (.seekB q x, .Stay, .Stay)
        | _ => none
    | .seekB q x => match a₁ with
        | .rightEnd => match a₂ with
            | .sym .b0 => some (.backHash (M.step q (x, false)), .Stay, .Stay)
            | .sym .b1 => some (.backHash (M.step q (x, true)), .Stay, .Stay)
            | _ => none
        | _ => match a₂ with | .rightEnd => none | _ => some (.seekB q x, .R, .R)
    | .backHash q => match a₂ with
        | .sym .b0 | .sym .b1 => match a₁ with | .leftEnd => none | _ => some (.backHash q, .L, .L)
        | .sym .hash => some (.backA q, .Stay, .Stay)
        | _ => none
    | .backA q => match a₁ with
        | .leftEnd => match a₂ with | .rightEnd => none | _ => some (.readA q, .Stay, .R)
        | _ => match a₂ with | .leftEnd => none | _ => some (.backA q, .L, .L)
    | .acc => none
  boundary_safe := fun s a₁ a₂ q' d₁ d₂ h => by
    cases s with
    | init => cases a₂ <;> simp at h <;> (rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> simp [Move3.validFor])
    | atHash | rewindHash =>
        cases a₂ with
        | sym b => cases b <;> simp at h; rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> simp [Move3.validFor]
        | _ => simp at h
    | peekBits | rewindBits =>
        cases a₂ with
        | sym b => cases b <;> simp at h <;> (rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> simp [Move3.validFor])
        | _ => simp at h
    | peekAfter =>
        cases a₂ with
        | leftEnd => simp at h
        | rightEnd => simp at h; rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> simp [Move3.validFor]
        | sym b => cases b <;> simp at h <;> (rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> simp [Move3.validFor])
    | readA q =>
        cases a₂ with
        | sym b =>
            cases b with
            | b0 | b1 => simp at h; rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> simp [Move3.validFor]
            | hash =>
                dsimp only at h; split at h
                · simp at h; rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> simp [Move3.validFor]
                · cases h
        | _ => simp at h
    | seekHash q x =>
        cases a₂ with
        | sym b =>
            cases b with
            | hash => simp at h; rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> simp [Move3.validFor]
            | b0 | b1 => cases a₁ <;> simp at h <;> (rcases h with ⟨_, rfl, rfl⟩; simp [Move3.validFor])
        | _ => simp at h
    | seekB q x =>
        cases a₁ with
        | rightEnd =>
            cases a₂ with
            | sym b => cases b <;> simp at h <;> (rcases h with ⟨_, rfl, rfl⟩; simp [Move3.validFor])
            | _ => simp at h
        | leftEnd | sym _ =>
            cases a₂ <;> simp at h <;> (rcases h with ⟨_, rfl, rfl⟩; simp [Move3.validFor])
    | backHash q =>
        cases a₂ with
        | sym b =>
            cases b with
            | hash => simp at h; rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> simp [Move3.validFor]
            | b0 | b1 => cases a₁ <;> simp at h <;> (rcases h with ⟨_, rfl, rfl⟩; simp [Move3.validFor])
        | _ => simp at h
    | backA q =>
        cases a₁ with
        | leftEnd => cases a₂ <;> simp at h <;> (rcases h with ⟨_, rfl, rfl⟩; simp [Move3.validFor])
        | rightEnd | sym _ => cases a₂ <;> simp at h <;> (rcases h with ⟨_, rfl, rfl⟩; simp [Move3.validFor])
    | acc => simp at h

private theorem stepPos_R {m : ℕ} (p q : Fin (m + 2)) (h : p.val + 1 = q.val) :
    Move3.stepPos m p .R = some q := by
  have hlt : p.val + 1 < m + 2 := h ▸ q.isLt
  simp only [Move3.stepPos, hlt, ↓reduceDIte, Option.some.injEq]
  exact Fin.ext h

private theorem stepPos_L {m : ℕ} (p q : Fin (m + 2)) (h : 0 < p.val) (heq : p.val - 1 = q.val) :
    Move3.stepPos m p .L = some q := by
  simp only [Move3.stepPos, h, ↓reduceDIte, Option.some.injEq]
  exact Fin.ext heq

private theorem stepPos_Stay {m : ℕ} (p q : Fin (m + 2)) (h : p.val = q.val) :
    Move3.stepPos m p .Stay = some q := by
  simp only [Move3.stepPos, Option.some.injEq]
  exact Fin.ext h

/-- Exact specification of `syncChainDFA M` on formatted uniform-block inputs `(u, encodeBlocks bs)`
with `u.length ≥ 1` and `bs ≠ []`. -/
theorem syncChainDFA_accepts_iff {Q : Type} (M : RS59DFA Q (Bool × Bool))
    (u : List CounterSym) (hu : 1 ≤ u.length) (bs : List (List Bool)) (hne : bs ≠ [])
    (hblen : ∀ b ∈ bs, b.length = u.length) :
    (syncChainDFA M).Accepts u (encodeBlocks bs) ↔
      ∀ r, (hr : r + 1 < bs.length) → M.accepts ((bs[r]'(by omega)).zip (bs[r + 1]'hr)) := by
  let v := encodeBlocks bs; let D := syncChainDFA M
  let acc (c : Cfg (SyncChainQ Q) u.length v.length) : Prop :=
    ∃ t c', D.runFrom u v t c = some c' ∧ D.accept c'.q = true
  have hst : ∀ c c', D.accept c.q = false → D.stepCfg u v c = some c' → (acc c ↔ acc c') :=
    fun _ _ => dfa_accepts_step_iff D u v
  have hvlen : v.length = 1 + bs.length * (u.length + 1) :=
    encodeBlocks_length_uniform u.length bs hblen
  have hpos_le : ∀ r ≤ bs.length, 1 + r * (u.length + 1) < v.length + 2 := fun r hr => by
    have := Nat.mul_le_mul_right (u.length + 1) hr; omega
  have hhash : ∀ (r : ℕ) (hr : r ≤ bs.length),
      tapeAt v ⟨1 + r * (u.length + 1), hpos_le r hr⟩ = .sym .hash := fun r hr => by
    have hidx : r * (u.length + 1) < v.length := by
      have := Nat.mul_le_mul_right (u.length + 1) hr; rw [hvlen]; omega
    rw [tapeAt_interior v (by dsimp only; omega) (by dsimp only; omega)]
    congr 1; convert encodeBlocks_getElem_hash u.length bs hblen r hr hidx using 2
    dsimp only; omega
  have hbit : ∀ (r : ℕ) (hr : r < bs.length) (c : ℕ) (hc : c < u.length),
      tapeAt v ⟨1 + r * (u.length + 1) + 1 + c, by
        have := Nat.mul_le_mul_right (u.length + 1) (show r + 1 ≤ bs.length by omega)
        rw [Nat.add_mul, Nat.one_mul] at this; omega⟩ =
      .sym (boolToCounter
        ((bs[r]'hr)[c]'(by rw [hblen _ (List.getElem_mem hr)]; exact hc))) := by
    intro r hr c hc
    have hmul : (r + 1) * (u.length + 1) ≤ bs.length * (u.length + 1) :=
      Nat.mul_le_mul_right (u.length + 1) (by omega)
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have hidx : r * (u.length + 1) + 1 + c < v.length := by rw [hvlen]; omega
    rw [tapeAt_interior v (by dsimp only; omega) (by dsimp only; omega)]
    congr 1; convert encodeBlocks_getElem_bit u.length bs hblen r hr c hc hidx using 2
    dsimp only; omega
  have hnext : ∀ r, 1 + r * (u.length + 1) + 1 + u.length = 1 + (r + 1) * (u.length + 1) :=
    fun r => by rw [Nat.add_mul, Nat.one_mul]; omega
  -- 1. `peekBits` scans forward across block `r`.
  have hpeek : ∀ (r : ℕ) (hr : r < bs.length) (rem c : ℕ), u.length - c = rem →
      (hc : c ≤ u.length) →
      (acc ⟨.peekBits, ⟨0, by omega⟩, ⟨1 + r * (u.length + 1) + 1 + c, by
          have := Nat.mul_le_mul_right (u.length + 1) (show r + 1 ≤ bs.length by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega⟩⟩ ↔
        acc ⟨.peekAfter, ⟨0, by omega⟩, ⟨1 + (r + 1) * (u.length + 1) + 1, by
          have := Nat.mul_le_mul_right (u.length + 1) (show r + 1 ≤ bs.length by omega)
          omega⟩⟩) := by
    intro r hr rem; induction rem with
    | zero =>
        intro c hrem hc; rcases show c = u.length by omega with rfl
        have hmul := Nat.mul_le_mul_right (u.length + 1) (show r + 1 ≤ bs.length by omega)
        have hmul' : r * (u.length + 1) + (u.length + 1) ≤ bs.length * (u.length + 1) := by
          rw [Nat.add_mul, Nat.one_mul] at hmul; exact hmul
        have hth : tapeAt v ⟨1 + r * (u.length + 1) + 1 + u.length, by omega⟩ = .sym .hash := by
          convert hhash (r + 1) (by omega) using 2; exact Fin.ext (hnext r)
        have hs : D.stepCfg u v ⟨.peekBits, ⟨0, by omega⟩,
              ⟨1 + r * (u.length + 1) + 1 + u.length, by omega⟩⟩ =
            some ⟨.peekAfter, ⟨0, by omega⟩,
              ⟨1 + (r + 1) * (u.length + 1) + 1, by omega⟩⟩ :=
          (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.Stay, .R, by simp [D, syncChainDFA, hth], rfl,
            stepPos_R _ _ (by dsimp only; rw [hnext r])⟩
        exact hst _ _ rfl hs
    | succ rem ih =>
        intro c hrem hc
        have hmul := Nat.mul_le_mul_right (u.length + 1) (show r + 1 ≤ bs.length by omega)
        rw [Nat.add_mul, Nat.one_mul] at hmul
        have htb := hbit r hr c (by omega)
        have hclt : c < (bs[r]'hr).length := by rw [hblen _ (List.getElem_mem hr)]; omega
        have hs : D.stepCfg u v ⟨.peekBits, ⟨0, by omega⟩,
              ⟨1 + r * (u.length + 1) + 1 + c, by omega⟩⟩ =
            some ⟨.peekBits, ⟨0, by omega⟩,
              ⟨1 + r * (u.length + 1) + 1 + (c + 1), by omega⟩⟩ :=
          (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.Stay, .R,
            by dsimp only [D, syncChainDFA]; rw [htb]; cases (bs[r]'hr)[c]'hclt <;> rfl,
            rfl, stepPos_R _ _ (by dsimp only; omega)⟩
        rw [hst _ _ rfl hs]; exact ih (c + 1) (by omega) (by omega)
  -- 2. `rewindBits` scans backward across block `r` to `readA M.start` at `a[0]`.
  have hrew : ∀ (r : ℕ) (hr : r < bs.length) (k : ℕ) (hk : k ≤ u.length),
      (acc ⟨.rewindBits, ⟨0, by omega⟩, ⟨1 + r * (u.length + 1) + k, by
          have := Nat.mul_le_mul_right (u.length + 1) (show r + 1 ≤ bs.length by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega⟩⟩ ↔
        acc ⟨.readA M.start, ⟨0, by omega⟩, ⟨1 + r * (u.length + 1) + 1, by
          have := Nat.mul_le_mul_right (u.length + 1) (show r + 1 ≤ bs.length by omega)
          rw [Nat.add_mul, Nat.one_mul] at this; omega⟩⟩) := by
    intro r hr k; induction k with
    | zero =>
        intro _
        have hmul := Nat.mul_le_mul_right (u.length + 1) (show r + 1 ≤ bs.length by omega)
        rw [Nat.add_mul, Nat.one_mul] at hmul
        have hth : tapeAt v ⟨1 + r * (u.length + 1) + 0, by omega⟩ = .sym .hash := by
          convert hhash r (by omega) using 2
        have hs : D.stepCfg u v ⟨.rewindBits, ⟨0, by omega⟩,
              ⟨1 + r * (u.length + 1) + 0, by omega⟩⟩ =
            some ⟨.readA M.start, ⟨0, by omega⟩,
              ⟨1 + r * (u.length + 1) + 1, by omega⟩⟩ :=
          (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.Stay, .R,
            by dsimp only [D, syncChainDFA]; rw [hth], rfl,
            stepPos_R _ _ rfl⟩
        exact hst _ _ rfl hs
    | succ k ih =>
        intro hk
        have hmul := Nat.mul_le_mul_right (u.length + 1) (show r + 1 ≤ bs.length by omega)
        rw [Nat.add_mul, Nat.one_mul] at hmul
        have hklt : k < (bs[r]'hr).length := by rw [hblen _ (List.getElem_mem hr)]; omega
        have htb : tapeAt v ⟨1 + r * (u.length + 1) + (k + 1), by omega⟩ =
            .sym (boolToCounter ((bs[r]'hr)[k]'hklt)) := by
          convert hbit r hr k (by omega) using 2; exact Fin.ext (by dsimp only; omega)
        have hs : D.stepCfg u v ⟨.rewindBits, ⟨0, by omega⟩,
              ⟨1 + r * (u.length + 1) + (k + 1), by omega⟩⟩ =
            some ⟨.rewindBits, ⟨0, by omega⟩,
              ⟨1 + r * (u.length + 1) + k, by omega⟩⟩ :=
          (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.Stay, .L,
            by dsimp only [D, syncChainDFA]; rw [htb]; cases (bs[r]'hr)[k]'hklt <;> rfl,
            rfl, stepPos_L _ _ (by dsimp only; omega) (by dsimp only; omega)⟩
        rw [hst _ _ rfl hs]; exact ih (by omega)
  -- 3. Single column comparison `(a[c], b[c])`: `readA q -> readA (M.step q (a[c], b[c]))`.
  have hcol : ∀ (r : ℕ) (hr : r + 1 < bs.length) (c : ℕ) (hc : c < u.length) (q : Q),
      let b1 := (bs[r]'(by omega))[c]'(by rw [hblen _ (List.getElem_mem (by omega))]; exact hc)
      let b2 := (bs[r + 1]'hr)[c]'(by rw [hblen _ (List.getElem_mem hr)]; exact hc)
      (acc ⟨.readA q, ⟨0, by omega⟩, ⟨1 + r * (u.length + 1) + 1 + c, by
          have := Nat.mul_le_mul_right (u.length + 1) (show r + 2 ≤ bs.length by omega)
          rw [Nat.add_mul, show 2 * (u.length + 1) = (u.length + 1) + (u.length + 1) by omega] at this
          omega⟩⟩ ↔
        acc ⟨.readA (M.step q (b1, b2)), ⟨0, by omega⟩,
          ⟨1 + r * (u.length + 1) + 1 + (c + 1), by
            have := Nat.mul_le_mul_right (u.length + 1) (show r + 2 ≤ bs.length by omega)
            rw [Nat.add_mul, show 2 * (u.length + 1) = (u.length + 1) + (u.length + 1) by omega] at this
            omega⟩⟩) := by
    intro r hr c hc q b1 b2
    have hmul2 : (r + 2) * (u.length + 1) ≤ bs.length * (u.length + 1) :=
      Nat.mul_le_mul_right (u.length + 1) (by omega)
    have hmul1 : (r + 1) * (u.length + 1) + (u.length + 1) ≤ bs.length * (u.length + 1) := by
      calc (r + 1) * (u.length + 1) + (u.length + 1)
          = (r + 2) * (u.length + 1) := by rw [← Nat.succ_mul]
        _ ≤ bs.length * (u.length + 1) := hmul2
    have hmul0 : r * (u.length + 1) + (u.length + 1) + (u.length + 1) ≤
        bs.length * (u.length + 1) := by
      rw [Nat.add_mul, Nat.one_mul] at hmul1; exact hmul1
    have hta : tapeAt v ⟨1 + r * (u.length + 1) + 1 + c, by omega⟩ =
        .sym (boolToCounter b1) := hbit r (by omega) c hc
    have hs1 : D.stepCfg u v ⟨.readA q, ⟨0, by omega⟩,
          ⟨1 + r * (u.length + 1) + 1 + c, by omega⟩⟩ =
        some ⟨.seekHash q b1, ⟨0, by omega⟩,
          ⟨1 + r * (u.length + 1) + 1 + c, by omega⟩⟩ :=
      (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.Stay, .Stay,
        by dsimp only [D, syncChainDFA]; rw [hta]; cases b1 <;> rfl, rfl, rfl⟩
    -- 3a. `seekHash`: `(0, a[c]) -> (u.length - c, #)`.
    have hseekH : ∀ rem k, u.length - c - k = rem → (hk : k ≤ u.length - c) →
        (acc ⟨.seekHash q b1, ⟨k, by omega⟩,
            ⟨1 + r * (u.length + 1) + 1 + c + k, by omega⟩⟩ ↔
          acc ⟨.seekB q b1, ⟨u.length - c, by omega⟩,
            ⟨1 + (r + 1) * (u.length + 1), by omega⟩⟩) := by
      intro rem; induction rem with
      | zero =>
          intro k hrem hk; rcases show k = u.length - c by omega with rfl
          have hth : tapeAt v ⟨1 + r * (u.length + 1) + 1 + c + (u.length - c), by omega⟩ =
              .sym .hash := by
            convert hhash (r + 1) (by omega) using 2
            exact Fin.ext (by dsimp only; rw [← hnext r]; omega)
          have hs : D.stepCfg u v ⟨.seekHash q b1, ⟨u.length - c, by omega⟩,
                ⟨1 + r * (u.length + 1) + 1 + c + (u.length - c), by omega⟩⟩ =
              some ⟨.seekB q b1, ⟨u.length - c, by omega⟩,
                ⟨1 + (r + 1) * (u.length + 1), by omega⟩⟩ :=
            (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.Stay, .Stay, by simp [D, syncChainDFA, hth],
              rfl, stepPos_Stay _ _ (by dsimp only; rw [← hnext r]; omega)⟩
          exact hst _ _ rfl hs
      | succ rem ih =>
          intro k hrem hk
          have hneR : tapeAt u ⟨k, by omega⟩ ≠ .rightEnd := fun h => by
            have := (tapeAt_eq_rightEnd_iff u _).mp h; dsimp only at this; omega
          have hck : c + k < (bs[r]'(by omega)).length := by
            rw [hblen _ (List.getElem_mem (by omega))]; omega
          have htb : tapeAt v ⟨1 + r * (u.length + 1) + 1 + c + k, by omega⟩ =
              .sym (boolToCounter ((bs[r]'(by omega))[c + k]'hck)) := by
            convert hbit r (by omega) (c + k) (by omega) using 2
            exact Fin.ext (by dsimp only; omega)
          have hs : D.stepCfg u v ⟨.seekHash q b1, ⟨k, by omega⟩,
                ⟨1 + r * (u.length + 1) + 1 + c + k, by omega⟩⟩ =
              some ⟨.seekHash q b1, ⟨k + 1, by omega⟩,
                ⟨1 + r * (u.length + 1) + 1 + c + (k + 1), by omega⟩⟩ :=
            (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.R, .R,
              by dsimp only [D, syncChainDFA]; rw [htb]
                 cases (bs[r]'(by omega))[c + k]'hck <;>
                   (cases hu1 : tapeAt u ⟨k, by omega⟩ with
                    | rightEnd => exact absurd hu1 hneR | _ => rfl),
              stepPos_R _ _ rfl,
              stepPos_R _ _ (by dsimp only; omega)⟩
          rw [hst _ _ rfl hs]; exact ih (k + 1) (by omega) (by omega)
    -- 3b. `seekB`: `(u.length - c, #) -> (u.length + 1, b[c]) -> backHash q'`.
    have hseekB : ∀ rem k, c + 1 - k = rem → (hk : k ≤ c + 1) →
        (acc ⟨.seekB q b1, ⟨u.length - c + k, by omega⟩,
            ⟨1 + (r + 1) * (u.length + 1) + k, by omega⟩⟩ ↔
          acc ⟨.backHash (M.step q (b1, b2)), ⟨u.length + 1, by omega⟩,
            ⟨1 + (r + 1) * (u.length + 1) + 1 + c, by omega⟩⟩) := by
      intro rem; induction rem with
      | zero =>
          intro k hrem hk; rcases show k = c + 1 by omega with rfl
          have htR : tapeAt u ⟨u.length - c + (c + 1), by omega⟩ = .rightEnd :=
            (tapeAt_eq_rightEnd_iff u _).mpr (by dsimp only; omega)
          have htb : tapeAt v ⟨1 + (r + 1) * (u.length + 1) + (c + 1), by omega⟩ =
              .sym (boolToCounter b2) := by
            convert hbit (r + 1) hr c hc using 2; exact Fin.ext (by dsimp only; omega)
          have hs : D.stepCfg u v ⟨.seekB q b1, ⟨u.length - c + (c + 1), by omega⟩,
                ⟨1 + (r + 1) * (u.length + 1) + (c + 1), by omega⟩⟩ =
              some ⟨.backHash (M.step q (b1, b2)), ⟨u.length + 1, by omega⟩,
                ⟨1 + (r + 1) * (u.length + 1) + 1 + c, by omega⟩⟩ :=
            (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.Stay, .Stay,
              by dsimp only [D, syncChainDFA]; rw [htR, htb]; cases b2 <;> rfl,
              stepPos_Stay _ _ (by dsimp only; omega),
              stepPos_Stay _ _ (by dsimp only; omega)⟩
          exact hst _ _ rfl hs
      | succ rem ih =>
          intro k hrem hk
          have hneR1 : tapeAt u ⟨u.length - c + k, by omega⟩ ≠ .rightEnd := fun h => by
            have := (tapeAt_eq_rightEnd_iff u _).mp h; dsimp only at this; omega
          have hneR2 : tapeAt v ⟨1 + (r + 1) * (u.length + 1) + k, by omega⟩ ≠ .rightEnd :=
            fun h => by
              have := (tapeAt_eq_rightEnd_iff v _).mp h; dsimp only at this; omega
          have hs : D.stepCfg u v ⟨.seekB q b1, ⟨u.length - c + k, by omega⟩,
                ⟨1 + (r + 1) * (u.length + 1) + k, by omega⟩⟩ =
              some ⟨.seekB q b1, ⟨u.length - c + (k + 1), by omega⟩,
                ⟨1 + (r + 1) * (u.length + 1) + (k + 1), by omega⟩⟩ :=
            (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.R, .R,
              by dsimp only [D, syncChainDFA]
                 cases hu1 : tapeAt u ⟨u.length - c + k, by omega⟩ with
                 | rightEnd => exact absurd hu1 hneR1
                 | _ => cases hv1 : tapeAt v ⟨1 + (r + 1) * (u.length + 1) + k, by omega⟩ with
                   | rightEnd => exact absurd hv1 hneR2 | _ => rfl,
              stepPos_R _ _ rfl,
              stepPos_R _ _ (by dsimp only; omega)⟩
          rw [hst _ _ rfl hs]; exact ih (k + 1) (by omega) (by omega)
    -- 3c. `backHash`: `(u.length + 1, b[c]) -> (u.length - c, #) -> backA q'`.
    have hbackH : ∀ k, (hk : k ≤ c + 1) →
        (acc ⟨.backHash (M.step q (b1, b2)), ⟨u.length - c + k, by omega⟩,
            ⟨1 + (r + 1) * (u.length + 1) + k, by omega⟩⟩ ↔
          acc ⟨.backA (M.step q (b1, b2)), ⟨u.length - c, by omega⟩,
            ⟨1 + (r + 1) * (u.length + 1), by omega⟩⟩) := by
      intro k; induction k with
      | zero =>
          intro _
          have hth : tapeAt v ⟨1 + (r + 1) * (u.length + 1) + 0, by omega⟩ = .sym .hash :=
            hhash (r + 1) (by omega)
          have hs : D.stepCfg u v ⟨.backHash (M.step q (b1, b2)), ⟨u.length - c + 0, by omega⟩,
                ⟨1 + (r + 1) * (u.length + 1) + 0, by omega⟩⟩ =
              some ⟨.backA (M.step q (b1, b2)), ⟨u.length - c, by omega⟩,
                ⟨1 + (r + 1) * (u.length + 1), by omega⟩⟩ :=
            (D.stepCfg_eq_some_iff u v _ _).mpr
              ⟨.Stay, .Stay, by dsimp only [D, syncChainDFA]; rw [hth], rfl, rfl⟩
          exact hst _ _ rfl hs
      | succ k ih =>
          intro hk
          have hneL : tapeAt u ⟨u.length - c + (k + 1), by omega⟩ ≠ .leftEnd := fun h => by
            have := (tapeAt_eq_leftEnd_iff u _).mp h; dsimp only at this; omega
          have hklt : k < (bs[r + 1]'hr).length := by rw [hblen _ (List.getElem_mem hr)]; omega
          have htb : tapeAt v ⟨1 + (r + 1) * (u.length + 1) + (k + 1), by omega⟩ =
              .sym (boolToCounter ((bs[r + 1]'hr)[k]'hklt)) := by
            convert hbit (r + 1) hr k (by omega) using 2; exact Fin.ext (by dsimp only; omega)
          have hs : D.stepCfg u v ⟨.backHash (M.step q (b1, b2)),
                ⟨u.length - c + (k + 1), by omega⟩,
                ⟨1 + (r + 1) * (u.length + 1) + (k + 1), by omega⟩⟩ =
              some ⟨.backHash (M.step q (b1, b2)), ⟨u.length - c + k, by omega⟩,
                ⟨1 + (r + 1) * (u.length + 1) + k, by omega⟩⟩ :=
            (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.L, .L,
              by dsimp only [D, syncChainDFA]; rw [htb]
                 cases (bs[r + 1]'hr)[k]'hklt <;>
                   (cases hu1 : tapeAt u ⟨u.length - c + (k + 1), by omega⟩ with
                    | leftEnd => exact absurd hu1 hneL | _ => rfl),
              stepPos_L _ _ (by dsimp only; omega) (by dsimp only; omega),
              stepPos_L _ _ (by dsimp only; omega) (by dsimp only; omega)⟩
          rw [hst _ _ rfl hs]; exact ih (by omega)
    -- 3d. `backA`: `(u.length - c, #) -> (0, a[c]) -> readA q'` at `(0, a[c + 1])`.
    have hbackA : ∀ k, (hk : k ≤ u.length - c) →
        (acc ⟨.backA (M.step q (b1, b2)), ⟨k, by omega⟩,
            ⟨1 + r * (u.length + 1) + 1 + c + k, by omega⟩⟩ ↔
          acc ⟨.readA (M.step q (b1, b2)), ⟨0, by omega⟩,
            ⟨1 + r * (u.length + 1) + 1 + (c + 1), by omega⟩⟩) := by
      intro k; induction k with
      | zero =>
          intro _
          have hneR : tapeAt v ⟨1 + r * (u.length + 1) + 1 + c + 0, by omega⟩ ≠ .rightEnd :=
            fun h => by
              have := (tapeAt_eq_rightEnd_iff v _).mp h; dsimp only at this; omega
          have hs : D.stepCfg u v ⟨.backA (M.step q (b1, b2)), ⟨0, by omega⟩,
                ⟨1 + r * (u.length + 1) + 1 + c + 0, by omega⟩⟩ =
              some ⟨.readA (M.step q (b1, b2)), ⟨0, by omega⟩,
                ⟨1 + r * (u.length + 1) + 1 + (c + 1), by omega⟩⟩ :=
            (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.Stay, .R,
              by dsimp only [D, syncChainDFA]; rw [tapeAt_zero]
                 cases hv1 : tapeAt v ⟨1 + r * (u.length + 1) + 1 + c + 0, by omega⟩ with
                 | rightEnd => exact absurd hv1 hneR | _ => rfl,
              rfl, stepPos_R _ _ (by dsimp only; omega)⟩
          exact hst _ _ rfl hs
      | succ k ih =>
          intro hk
          have hneL1 : tapeAt u ⟨k + 1, by omega⟩ ≠ .leftEnd := fun h => by
            have := (tapeAt_eq_leftEnd_iff u _).mp h; dsimp only at this; omega
          have hneL2 : tapeAt v ⟨1 + r * (u.length + 1) + 1 + c + (k + 1), by omega⟩ ≠ .leftEnd :=
            fun h => by
              have := (tapeAt_eq_leftEnd_iff v _).mp h; dsimp only at this; omega
          have hs : D.stepCfg u v ⟨.backA (M.step q (b1, b2)), ⟨k + 1, by omega⟩,
                ⟨1 + r * (u.length + 1) + 1 + c + (k + 1), by omega⟩⟩ =
              some ⟨.backA (M.step q (b1, b2)), ⟨k, by omega⟩,
                ⟨1 + r * (u.length + 1) + 1 + c + k, by omega⟩⟩ :=
            (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.L, .L,
              by dsimp only [D, syncChainDFA]
                 cases hu1 : tapeAt u ⟨k + 1, by omega⟩ with
                 | leftEnd => exact absurd hu1 hneL1
                 | _ =>
                   cases hv1 : tapeAt v ⟨1 + r * (u.length + 1) + 1 + c + (k + 1), by omega⟩ with
                   | leftEnd => exact absurd hv1 hneL2 | _ => rfl,
              stepPos_L _ _ (by dsimp only; omega) (by dsimp only; omega),
              stepPos_L _ _ (by dsimp only; omega) (by dsimp only; omega)⟩
          rw [hst _ _ rfl hs]; exact ih (by omega)
    rw [hst _ _ rfl hs1]
    have h1 := hseekH (u.length - c) 0 (Nat.sub_zero _) (Nat.zero_le _)
    have h2 := hseekB (c + 1) 0 (Nat.sub_zero _) (Nat.zero_le _)
    have h3 := hbackH (c + 1) le_rfl
    have h4 := hbackA (u.length - c) le_rfl
    have heq3 : (⟨.backHash (M.step q (b1, b2)), ⟨u.length + 1, by omega⟩,
        ⟨1 + (r + 1) * (u.length + 1) + 1 + c, by omega⟩⟩ :
        Cfg (SyncChainQ Q) u.length v.length) =
        ⟨.backHash (M.step q (b1, b2)), ⟨u.length - c + (c + 1), by omega⟩,
          ⟨1 + (r + 1) * (u.length + 1) + (c + 1), by omega⟩⟩ := by
      congr 1 <;> exact Fin.ext (by dsimp only; omega)
    have heq4 : (⟨.backA (M.step q (b1, b2)), ⟨u.length - c, by omega⟩,
        ⟨1 + (r + 1) * (u.length + 1), by omega⟩⟩ :
        Cfg (SyncChainQ Q) u.length v.length) =
        ⟨.backA (M.step q (b1, b2)), ⟨u.length - c, by omega⟩,
          ⟨1 + r * (u.length + 1) + 1 + c + (u.length - c), by omega⟩⟩ := by
      congr 1; exact Fin.ext (by dsimp only; rw [← hnext r]; omega)
    simp only [Nat.add_zero] at h1 h2
    rw [h1, h2, heq3, h3, heq4, h4]
  -- 4. Full pair evaluation across all `u.length` columns.
  have hpair : ∀ (r : ℕ) (hr : r + 1 < bs.length) (rem c : ℕ) (q : Q),
      u.length - c = rem → (hc : c ≤ u.length) →
      (acc ⟨.readA q, ⟨0, by omega⟩, ⟨1 + r * (u.length + 1) + 1 + c, by
          have := Nat.mul_le_mul_right (u.length + 1) (show r + 2 ≤ bs.length by omega)
          rw [Nat.add_mul, show 2 * (u.length + 1) = (u.length + 1) + (u.length + 1) by omega] at this
          omega⟩⟩ ↔
        M.accept (M.evalFrom q (((bs[r]'(by omega)).drop c).zip ((bs[r + 1]'hr).drop c))) = true ∧
        acc ⟨.atHash, ⟨0, by omega⟩,
          ⟨1 + (r + 1) * (u.length + 1), hpos_le (r + 1) (by omega)⟩⟩) := by
    intro r hr rem; induction rem with
    | zero =>
        intro c q hrem hc; rcases show c = u.length by omega with rfl
        have hmul2 := Nat.mul_le_mul_right (u.length + 1) (show r + 2 ≤ bs.length by omega)
        rw [Nat.add_mul, show 2 * (u.length + 1) = (u.length + 1) + (u.length + 1) by omega] at hmul2
        have hd1 : (bs[r]'(by omega)).drop u.length = [] :=
          List.drop_eq_nil_iff.mpr (by rw [hblen _ (List.getElem_mem (by omega))])
        have hd2 : (bs[r + 1]'hr).drop u.length = [] :=
          List.drop_eq_nil_iff.mpr (by rw [hblen _ (List.getElem_mem hr)])
        rw [hd1, hd2, List.zip_nil_left, RS59DFA.evalFrom_nil]
        have hth : tapeAt v ⟨1 + r * (u.length + 1) + 1 + u.length, by omega⟩ = .sym .hash := by
          convert hhash (r + 1) (by omega) using 2; exact Fin.ext (hnext r)
        by_cases ha : M.accept q = true
        · have hs : D.stepCfg u v ⟨.readA q, ⟨0, by omega⟩,
                ⟨1 + r * (u.length + 1) + 1 + u.length, by omega⟩⟩ =
              some ⟨.atHash, ⟨0, by omega⟩,
                ⟨1 + (r + 1) * (u.length + 1), hpos_le (r + 1) (by omega)⟩⟩ :=
            (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.Stay, .Stay, by simp [D, syncChainDFA, hth, ha],
              rfl, stepPos_Stay _ _ (hnext r)⟩
          rw [hst _ _ rfl hs]; simp [ha]
        · have hn : D.stepCfg u v ⟨.readA q, ⟨0, by omega⟩,
                ⟨1 + r * (u.length + 1) + 1 + u.length, by omega⟩⟩ = none :=
            (D.stepCfg_eq_none_iff u v _).mpr (by simp [D, syncChainDFA, hth, ha])
          exact ⟨fun h => absurd h (dfa_not_accepts_of_none D u v rfl hn),
            fun ⟨h, _⟩ => absurd h ha⟩
    | succ rem ih =>
        intro c q hrem hc
        have hc' : c < u.length := by omega
        have hl1 : c < (bs[r]'(by omega)).length := by
          rw [hblen _ (List.getElem_mem (by omega))]; exact hc'
        have hl2 : c < (bs[r + 1]'hr).length := by
          rw [hblen _ (List.getElem_mem hr)]; exact hc'
        have hcol' := hcol r hr c hc' q; dsimp only at hcol'
        rw [List.drop_eq_getElem_cons hl1, List.drop_eq_getElem_cons hl2, List.zip_cons_cons,
          RS59DFA.evalFrom_cons, hcol']
        exact ih (c + 1) _ (by omega) (by omega)
  -- 5. Outer loop over blocks `r = 0 .. bs.length - 1`.
  have hloop : ∀ rem r, bs.length - 1 - r = rem → (hr : r < bs.length) →
      (acc ⟨.atHash, ⟨0, by omega⟩, ⟨1 + r * (u.length + 1), hpos_le r (by omega)⟩⟩ ↔
        ∀ k, r ≤ k → (hk : k + 1 < bs.length) →
          M.accepts ((bs[k]'(by omega)).zip (bs[k + 1]'hk))) := by
    intro rem; induction rem with
    | zero =>
        intro r hrem hr
        have hlast : r + 1 = bs.length := by omega
        have hmul := Nat.mul_le_mul_right (u.length + 1) (show r + 1 ≤ bs.length by omega)
        have hmul0 : r * (u.length + 1) + (u.length + 1) ≤ bs.length * (u.length + 1) := by
          rw [Nat.add_mul, Nat.one_mul] at hmul; exact hmul
        have hs0 : D.stepCfg u v ⟨.atHash, ⟨0, by omega⟩,
              ⟨1 + r * (u.length + 1), hpos_le r (by omega)⟩⟩ =
            some ⟨.peekBits, ⟨0, by omega⟩, ⟨1 + r * (u.length + 1) + 1 + 0, by omega⟩⟩ :=
          (D.stepCfg_eq_some_iff u v _ _).mpr
            ⟨.Stay, .R, by simp [D, syncChainDFA, hhash r (by omega)], rfl,
              stepPos_R _ _ rfl⟩
        have hpk := hpeek r hr u.length 0 (Nat.sub_zero u.length) (Nat.zero_le u.length)
        have htr : tapeAt v ⟨1 + (r + 1) * (u.length + 1) + 1, by omega⟩ = .rightEnd :=
          (tapeAt_eq_rightEnd_iff v _).mpr (by dsimp only; rw [hvlen, hlast])
        have hsa : D.stepCfg u v ⟨.peekAfter, ⟨0, by omega⟩,
              ⟨1 + (r + 1) * (u.length + 1) + 1, by omega⟩⟩ =
            some ⟨.acc, ⟨0, by omega⟩, ⟨1 + (r + 1) * (u.length + 1) + 1, by omega⟩⟩ :=
          (D.stepCfg_eq_some_iff u v _ _).mpr
            ⟨.Stay, .Stay, by simp [D, syncChainDFA, htr], rfl, rfl⟩
        rw [hst _ _ rfl hs0, hpk, hst _ _ rfl hsa]
        exact ⟨fun _ k _ hk => by omega, fun _ => ⟨0, _, rfl, rfl⟩⟩
    | succ rem ih =>
        intro r hrem hr
        have hr1 : r + 1 < bs.length := by omega
        have hmul2 := Nat.mul_le_mul_right (u.length + 1) (show r + 2 ≤ bs.length by omega)
        have hmul1 : (r + 1) * (u.length + 1) + (u.length + 1) ≤ bs.length * (u.length + 1) := by
          calc (r + 1) * (u.length + 1) + (u.length + 1)
              = (r + 2) * (u.length + 1) := by rw [← Nat.succ_mul]
            _ ≤ bs.length * (u.length + 1) := hmul2
        have hmul0 : r * (u.length + 1) + (u.length + 1) + (u.length + 1) ≤
            bs.length * (u.length + 1) := by
          rw [Nat.add_mul, Nat.one_mul] at hmul1; exact hmul1
        have hs0 : D.stepCfg u v ⟨.atHash, ⟨0, by omega⟩,
              ⟨1 + r * (u.length + 1), hpos_le r (by omega)⟩⟩ =
            some ⟨.peekBits, ⟨0, by omega⟩, ⟨1 + r * (u.length + 1) + 1 + 0, by omega⟩⟩ :=
          (D.stepCfg_eq_some_iff u v _ _).mpr
            ⟨.Stay, .R, by simp [D, syncChainDFA, hhash r (by omega)], rfl,
              stepPos_R _ _ rfl⟩
        have hpk := hpeek r hr u.length 0 (Nat.sub_zero u.length) (Nat.zero_le u.length)
        have h0lt : 0 < (bs[r + 1]'hr1).length := by rw [hblen _ (List.getElem_mem hr1)]; omega
        have htb0 : tapeAt v ⟨1 + (r + 1) * (u.length + 1) + 1, by omega⟩ =
            .sym (boolToCounter ((bs[r + 1]'hr1)[0]'h0lt)) := by
          convert hbit (r + 1) hr1 0 (by omega) using 2
        have hs1 : D.stepCfg u v ⟨.peekAfter, ⟨0, by omega⟩,
              ⟨1 + (r + 1) * (u.length + 1) + 1, by omega⟩⟩ =
            some ⟨.rewindHash, ⟨0, by omega⟩,
              ⟨1 + (r + 1) * (u.length + 1), hpos_le (r + 1) (by omega)⟩⟩ :=
          (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.Stay, .L,
            by dsimp only [D, syncChainDFA]; rw [htb0]; cases (bs[r + 1]'hr1)[0]'h0lt <;> rfl,
            rfl, stepPos_L _ _ (by dsimp only; omega) (by dsimp only; omega)⟩
        have hs2 : D.stepCfg u v ⟨.rewindHash, ⟨0, by omega⟩,
              ⟨1 + (r + 1) * (u.length + 1), hpos_le (r + 1) (by omega)⟩⟩ =
            some ⟨.rewindBits, ⟨0, by omega⟩, ⟨1 + r * (u.length + 1) + u.length, by omega⟩⟩ :=
          (D.stepCfg_eq_some_iff u v _ _).mpr
            ⟨.Stay, .L, by simp [D, syncChainDFA, hhash (r + 1) (by omega)], rfl,
              stepPos_L _ _ (by dsimp only; omega) (by dsimp only; rw [← hnext r]; omega)⟩
        have hrw := hrew r hr u.length le_rfl
        have hpr := hpair r hr1 u.length 0 M.start (Nat.sub_zero u.length) (Nat.zero_le u.length)
        simp only [Nat.add_zero, List.drop_zero] at hpr
        rw [hst _ _ rfl hs0, hpk, hst _ _ rfl hs1, hst _ _ rfl hs2, hrw, hpr,
          ih (r + 1) (by omega) hr1]
        exact ⟨fun ⟨hcur, hrest⟩ k hkr hk =>
            if heq : k = r then heq ▸ hcur else hrest k (by omega) hk,
          fun hall => ⟨hall r le_rfl hr1, fun k hkr hk => hall k (by omega) hk⟩⟩
  have hpos_bs : 0 < bs.length := List.length_pos_iff.mpr hne
  have hs_init : D.stepCfg u v (initCfg u.length v.length .init) =
      some ⟨.atHash, ⟨0, by omega⟩, ⟨1 + 0 * (u.length + 1), hpos_le 0 (Nat.zero_le _)⟩⟩ :=
    (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.Stay, .R, rfl, rfl,
      stepPos_R _ _ (by dsimp only [initCfg]; omega)⟩
  change acc (initCfg u.length v.length .init) ↔ _
  rw [hst _ _ rfl hs_init, hloop (bs.length - 1) 0 (by omega) hpos_bs]
  exact ⟨fun h r hr => h r (Nat.zero_le r) hr, fun h r _ hr => h r hr⟩

/-- Control states for the 8-state deterministic block-chain format checker
`blockFormatDFA checkEnds requireTwo`. -/
inductive BlockFormatQ where
  -- Initial state at `(0, 0)`: step `(R, R)`.
  | init
  -- At `(1, 1)`: require `u.length ≥ 1` and leading `#`, then step `(Stay, R)` into first block.
  | checkStart
  -- Scanning a block in lockstep with tape 1; tracks whether this is block `0` and all bits so far are `1`.
  | scanBlock (isFirst : Bool) (allOnes : Bool)
  -- Immediately after a block's closing `#`: accept on `⊣` (subject to flags) or start next block.
  | afterHash (isFirst : Bool) (allOnes : Bool)
  -- Rewind head 1 to `⊢`, then step `(R, Stay)` into `scanBlock false true`.
  | rewindU
  -- Accepting state.
  | acc
  deriving DecidableEq, Repr

/-- `Fintype` instance for `BlockFormatQ` (cardinality `12`). -/
instance instFintypeBlockFormatQ : Fintype BlockFormatQ :=
  Fintype.ofEquiv (Fin 4 ⊕ (Bool × Bool × Bool))
    ⟨fun x => match x with
        | .inl ⟨0, _⟩ => .init | .inl ⟨1, _⟩ => .checkStart | .inl ⟨2, _⟩ => .rewindU | .inl _ => .acc
        | .inr (false, f, o) => .scanBlock f o | .inr (true, f, o) => .afterHash f o,
     fun s => match s with
        | .init => .inl ⟨0, by decide⟩ | .checkStart => .inl ⟨1, by decide⟩
        | .rewindU => .inl ⟨2, by decide⟩ | .acc => .inl ⟨3, by decide⟩
        | .scanBlock f o => .inr (false, f, o) | .afterHash f o => .inr (true, f, o),
     fun x => by
       rcases x with ⟨v, hv⟩ | ⟨b, f, o⟩
       · rcases v with _ | _ | _ | _ | k <;> first | rfl | omega
       · cases b <;> rfl,
     fun s => by cases s <;> rfl⟩

/-- Parameterized deterministic `2D2TA` checking `u.length ≥ 1` and `v = encodeBlocks bs` with all
blocks of length `u.length`:
- `requireTwo = true, checkEnds = false`: enforces `bs.length = 2` (for `Lemma 8`);
- `requireTwo = false, checkEnds = true`: enforces `bs ≠ []`, `bs[0] = 0^n`, `bs.getLast = 1^n`
  (for `Lemma 7`). -/
def blockFormatDFA (checkEnds requireTwo : Bool) : TwoWayTwoTapeDFA BlockFormatQ CounterSym where
  start := .init
  accept := fun s => s == .acc
  step := fun s a₁ a₂ => match s with
    | .init => match a₁, a₂ with | .leftEnd, .leftEnd => some (.checkStart, .R, .R) | _, _ => none
    | .checkStart => match a₁, a₂ with
        | .sym _, .sym .hash => some (.scanBlock true true, .Stay, .R)
        | _, _ => none
    | .scanBlock isFirst allOnes => match a₁ with
        | .sym _ => match a₂ with
            | .sym .b0 => some (.scanBlock isFirst false, .R, .R)
            | .sym .b1 =>
                if isFirst && checkEnds then none else some (.scanBlock isFirst allOnes, .R, .R)
            | _ => none
        | .rightEnd => match a₂ with
            | .sym .hash => some (.afterHash isFirst allOnes, .Stay, .R)
            | _ => none
        | .leftEnd => none
    | .afterHash isFirst allOnes => match a₂ with
        | .rightEnd =>
            if (!requireTwo || !isFirst) && (!checkEnds || allOnes) then
              some (.acc, .Stay, .Stay)
            else none
        | .sym .b0 | .sym .b1 =>
            if requireTwo && !isFirst then none
            else match a₁ with | .leftEnd => none | _ => some (.rewindU, .L, .Stay)
        | _ => none
    | .rewindU => match a₁ with
        | .leftEnd => some (.scanBlock false true, .R, .Stay)
        | _ => some (.rewindU, .L, .Stay)
    | .acc => none
  boundary_safe := fun s a₁ a₂ q' d₁ d₂ h => by
    cases s with
    | init => cases a₁ <;> cases a₂ <;> simp at h; rcases h with ⟨_, rfl, rfl⟩; simp [Move3.validFor]
    | checkStart =>
        cases a₁ with
        | sym _ =>
            cases a₂ with
            | sym b => cases b <;> simp at h; rcases h with ⟨_, rfl, rfl⟩; simp [Move3.validFor]
            | _ => simp at h
        | _ => simp at h
    | scanBlock isFirst allOnes =>
        cases a₁ with
        | leftEnd => simp at h
        | rightEnd =>
            cases a₂ with
            | sym b => cases b <;> simp at h; rcases h with ⟨_, rfl, rfl⟩; simp [Move3.validFor]
            | _ => simp at h
        | sym _ =>
            cases a₂ with
            | sym b =>
                cases b with
                | hash => simp at h
                | b0 => simp at h; rcases h with ⟨_, rfl, rfl⟩; simp [Move3.validFor]
                | b1 =>
                    dsimp only at h; split at h
                    · cases h
                    · simp at h; rcases h with ⟨_, rfl, rfl⟩; simp [Move3.validFor]
            | _ => simp at h
    | afterHash isFirst allOnes =>
        cases a₂ with
        | leftEnd => simp at h
        | rightEnd =>
            dsimp only at h; split at h
            · simp at h; rcases h with ⟨_, rfl, rfl⟩; cases a₁ <;> simp [Move3.validFor]
            · cases h
        | sym b =>
            cases b with
            | hash => simp at h
            | b0 | b1 =>
                dsimp only at h; split at h
                · cases h
                · cases a₁ <;> simp at h <;> (rcases h with ⟨_, rfl, rfl⟩; simp [Move3.validFor])
    | rewindU => cases a₁ <;> simp at h <;> (rcases h with ⟨_, rfl, rfl⟩; cases a₂ <;> simp [Move3.validFor])
    | acc => simp at h

/-- Exact specification of `blockFormatDFA checkEnds requireTwo`. -/
theorem blockFormatDFA_accepts_iff (checkEnds requireTwo : Bool) (u v : List CounterSym) :
    (blockFormatDFA checkEnds requireTwo).Accepts u v ↔
      1 ≤ u.length ∧
      ∃ bs : List (List Bool), bs ≠ [] ∧ (∀ b ∈ bs, b.length = u.length) ∧
        v = encodeBlocks bs ∧
        (requireTwo = true → bs.length = 2) ∧
        (checkEnds = true →
          bs.head? = some (List.replicate u.length false) ∧
          bs.getLast? = some (List.replicate u.length true)) := by
  let D := blockFormatDFA checkEnds requireTwo
  let acc (c : Cfg BlockFormatQ u.length v.length) : Prop :=
    ∃ t c', D.runFrom u v t c = some c' ∧ D.accept c'.q = true
  have hst : ∀ c c', D.accept c.q = false → D.stepCfg u v c = some c' → (acc c ↔ acc c') :=
    fun _ _ => dfa_accepts_step_iff D u v
  -- 1. `rewindU`: walks head 1 back to `1` leaving head 2 fixed.
  have hrew : ∀ (i : ℕ) (hi : i < u.length + 2) (j : Fin (v.length + 2)), 1 ≤ u.length →
      (acc ⟨.rewindU, ⟨i, hi⟩, j⟩ ↔ acc ⟨.scanBlock false true, ⟨1, by omega⟩, j⟩) := by
    intro i; induction i with
    | zero =>
        intro hi j hn
        have hs : D.stepCfg u v ⟨.rewindU, ⟨0, hi⟩, j⟩ =
            some ⟨.scanBlock false true, ⟨1, by omega⟩, j⟩ :=
          (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.R, .Stay,
            rfl, stepPos_R _ _ rfl, rfl⟩
        exact hst _ _ rfl hs
    | succ i ih =>
        intro hi j hn
        have hneL : tapeAt u ⟨i + 1, hi⟩ ≠ .leftEnd := fun h => by
          have := (tapeAt_eq_leftEnd_iff u _).mp h; dsimp only at this; omega
        have hs : D.stepCfg u v ⟨.rewindU, ⟨i + 1, hi⟩, j⟩ =
            some ⟨.rewindU, ⟨i, by omega⟩, j⟩ :=
          (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.L, .Stay,
            by dsimp only [D, blockFormatDFA]
               cases ht : tapeAt u ⟨i + 1, hi⟩ with
               | leftEnd => exact absurd ht hneL | _ => rfl,
            stepPos_L _ _ (by dsimp only; omega) (by dsimp only; omega), rfl⟩
        rw [hst _ _ rfl hs]; exact ih (by omega) j hn
  -- 2. `scanBlock`: scans `rem = u.length + 1 - i` bits from `(i, j)`.
  have hscan : ∀ (rem i j : ℕ) (isFirst allOnes : Bool),
      u.length + 1 - i = rem → 1 ≤ i → (hi : i ≤ u.length + 1) →
      1 ≤ j → (hj : j ≤ v.length + 1) →
      (acc ⟨.scanBlock isFirst allOnes, ⟨i, by omega⟩, ⟨j, by omega⟩⟩ ↔
        ∃ (b : List Bool) (hlt : j - 1 + rem < v.length), b.length = rem ∧
          (v.drop (j - 1)).take rem = b.map boolToCounter ∧
          v[j - 1 + rem]'hlt = .hash ∧
          (isFirst = true → checkEnds = true → ∀ x ∈ b, x = false) ∧
          acc ⟨.afterHash isFirst (allOnes && b.all id),
            ⟨u.length + 1, by omega⟩, ⟨j + rem + 1, by omega⟩⟩) := by
    intro rem; induction rem with
    | zero =>
        intro i j isFirst allOnes hrem hi1 hi2 hj1 hj2
        have hin : i = u.length + 1 := by omega
        have ht1 : tapeAt u ⟨i, by omega⟩ = .rightEnd := (tapeAt_eq_rightEnd_iff u _).mpr hin
        by_cases hjlt : j ≤ v.length
        · have ht2 : tapeAt v ⟨j, by omega⟩ = .sym (v[j - 1]'(by omega)) :=
            tapeAt_interior v (by dsimp only; omega) (by dsimp only; exact hjlt)
          cases hch : v[j - 1]'(by omega) with
          | hash =>
              have hs : D.stepCfg u v ⟨.scanBlock isFirst allOnes, ⟨i, by omega⟩, ⟨j, by omega⟩⟩ =
                  some ⟨.afterHash isFirst allOnes, ⟨u.length + 1, by omega⟩,
                    ⟨j + 1, by omega⟩⟩ :=
                (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.Stay, .R,
                  by simp [D, blockFormatDFA, ht1, ht2, hch],
                  stepPos_Stay _ _ hin,
                  stepPos_R _ _ rfl⟩
              rw [hst _ _ rfl hs]
              exact ⟨fun h => ⟨[], by omega, rfl, by simp, by simpa using hch,
                  fun _ _ _ hm => False.elim (List.not_mem_nil hm), by simpa using h⟩,
                fun ⟨b, _, hbl, _, _, _, ha⟩ => by
                  rcases List.eq_nil_of_length_eq_zero hbl with rfl; simpa using ha⟩
          | b0 | b1 =>
              have hn : D.stepCfg u v
                  ⟨.scanBlock isFirst allOnes, ⟨i, by omega⟩, ⟨j, by omega⟩⟩ = none :=
                (D.stepCfg_eq_none_iff u v _).mpr (by simp [D, blockFormatDFA, ht1, ht2, hch])
              exact ⟨fun h => absurd h (dfa_not_accepts_of_none D u v rfl hn),
                fun ⟨_, _, _, _, hhh, _, _⟩ => by simp [hch] at hhh⟩
        · have ht2 : tapeAt v ⟨j, by omega⟩ = .rightEnd :=
            (tapeAt_eq_rightEnd_iff v _).mpr (by dsimp only; omega)
          have hn : D.stepCfg u v
              ⟨.scanBlock isFirst allOnes, ⟨i, by omega⟩, ⟨j, by omega⟩⟩ = none :=
            (D.stepCfg_eq_none_iff u v _).mpr (by simp [D, blockFormatDFA, ht1, ht2])
          exact ⟨fun h => absurd h (dfa_not_accepts_of_none D u v rfl hn),
            fun ⟨_, hlt, _, _, _, _, _⟩ => by omega⟩
    | succ rem ih =>
        intro i j isFirst allOnes hrem hi1 hi2 hj1 hj2
        have ht1 : tapeAt u ⟨i, by omega⟩ = .sym (u[i - 1]'(by omega)) :=
          tapeAt_interior u (by dsimp only; omega) (by dsimp only; omega)
        by_cases hjlt : j ≤ v.length
        · have ht2 : tapeAt v ⟨j, by omega⟩ = .sym (v[j - 1]'(by omega)) :=
            tapeAt_interior v (by dsimp only; omega) (by dsimp only; exact hjlt)
          cases hch : v[j - 1]'(by omega) with
          | hash =>
              have hn : D.stepCfg u v
                  ⟨.scanBlock isFirst allOnes, ⟨i, by omega⟩, ⟨j, by omega⟩⟩ = none :=
                (D.stepCfg_eq_none_iff u v _).mpr (by simp [D, blockFormatDFA, ht1, ht2, hch])
              refine ⟨fun h => absurd h (dfa_not_accepts_of_none D u v rfl hn),
                fun ⟨b, _, hbl, htk, _, _, _⟩ => ?_⟩
              rcases b with _ | ⟨x, xs⟩
              · cases hbl
              · rw [List.drop_eq_getElem_cons (by omega), hch] at htk; simp at htk
                cases x <;> simp [boolToCounter] at htk
          | b0 =>
              have hs : D.stepCfg u v ⟨.scanBlock isFirst allOnes, ⟨i, by omega⟩, ⟨j, by omega⟩⟩ =
                  some ⟨.scanBlock isFirst false, ⟨i + 1, by omega⟩, ⟨j + 1, by omega⟩⟩ :=
                (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.R, .R,
                  by simp [D, blockFormatDFA, ht1, ht2, hch],
                  stepPos_R _ _ rfl,
                  stepPos_R _ _ rfl⟩
              rw [hst _ _ rfl hs,
                ih (i + 1) (j + 1) isFirst false (by omega) (by omega) (by omega) (by omega)
                  (by omega)]
              constructor
              · rintro ⟨bs', hlt, hbl, htk, hhh, h0s, ha⟩
                refine ⟨false :: bs', by omega, by simp [hbl], ?_,
                  by convert hhh using 2; omega,
                  fun hf hc x hx => (List.mem_cons.mp hx).elim id (h0s hf hc x), ?_⟩
                · rw [List.drop_eq_getElem_cons (by omega), hch, List.take_succ_cons,
                    List.map_cons]
                  congr 1; simpa [show j - 1 + 1 = j by omega] using htk
                · convert ha using 2
                  · simp
                  · exact Fin.ext (by dsimp only; omega)
              · rintro ⟨b, hlt, hbl, htk, hhh, h0s, ha⟩
                rcases b with _ | ⟨x, xs⟩
                · cases hbl
                · rw [List.drop_eq_getElem_cons (by omega), hch, List.take_succ_cons,
                    List.map_cons, List.cons.injEq] at htk
                  have hxf : x = false := by cases x <;> simp [boolToCounter] at htk; rfl
                  subst hxf
                  refine ⟨xs, by omega, by simp at hbl; exact hbl,
                    by simpa [show j - 1 + 1 = j by omega] using htk.2,
                    by convert hhh using 2; omega,
                    fun hf hc y hy => h0s hf hc y (List.mem_cons_of_mem _ hy), ?_⟩
                  convert ha using 2
                  · simp
                  · exact Fin.ext (by dsimp only; omega)
          | b1 =>
              by_cases hforb : (isFirst && checkEnds) = true
              · have hn : D.stepCfg u v
                    ⟨.scanBlock isFirst allOnes, ⟨i, by omega⟩, ⟨j, by omega⟩⟩ = none :=
                  (D.stepCfg_eq_none_iff u v _).mpr
                    (by dsimp only [D, blockFormatDFA]; rw [ht1, ht2, hch]; simp [hforb])
                refine ⟨fun h => absurd h (dfa_not_accepts_of_none D u v rfl hn),
                  fun ⟨b, _, hbl, htk, _, h0s, _⟩ => ?_⟩
                rcases b with _ | ⟨x, xs⟩
                · cases hbl
                · rw [List.drop_eq_getElem_cons (by omega), hch, List.take_succ_cons,
                    List.map_cons, List.cons.injEq] at htk
                  have hxt : x = true := by cases x <;> simp [boolToCounter] at htk; rfl
                  subst hxt; simp only [Bool.and_eq_true] at hforb
                  have := h0s hforb.1 hforb.2 true (List.mem_cons_self ..); cases this
              · have hs : D.stepCfg u v
                    ⟨.scanBlock isFirst allOnes, ⟨i, by omega⟩, ⟨j, by omega⟩⟩ =
                    some ⟨.scanBlock isFirst allOnes, ⟨i + 1, by omega⟩, ⟨j + 1, by omega⟩⟩ :=
                  (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.R, .R,
                    by dsimp only [D, blockFormatDFA]; rw [ht1, ht2, hch]
                       simp [Bool.eq_false_iff.mpr hforb],
                    stepPos_R _ _ rfl,
                    stepPos_R _ _ rfl⟩
                rw [hst _ _ rfl hs,
                  ih (i + 1) (j + 1) isFirst allOnes (by omega) (by omega) (by omega) (by omega)
                    (by omega)]
                constructor
                · rintro ⟨bs', hlt, hbl, htk, hhh, h0s, ha⟩
                  refine ⟨true :: bs', by omega, by simp [hbl], ?_,
                    by convert hhh using 2; omega,
                    fun hf hc => by simp [hf, hc] at hforb, ?_⟩
                  · rw [List.drop_eq_getElem_cons (by omega), hch, List.take_succ_cons,
                      List.map_cons]
                    congr 1; simpa [show j - 1 + 1 = j by omega] using htk
                  · convert ha using 2
                    · simp
                    · exact Fin.ext (by dsimp only; omega)
                · rintro ⟨b, hlt, hbl, htk, hhh, h0s, ha⟩
                  rcases b with _ | ⟨x, xs⟩
                  · cases hbl
                  · rw [List.drop_eq_getElem_cons (by omega), hch, List.take_succ_cons,
                      List.map_cons, List.cons.injEq] at htk
                    have hxt : x = true := by cases x <;> simp [boolToCounter] at htk; rfl
                    subst hxt
                    refine ⟨xs, by omega, by simp at hbl; exact hbl,
                      by simpa [show j - 1 + 1 = j by omega] using htk.2,
                      by convert hhh using 2; omega,
                      fun hf hc y hy => h0s hf hc y (List.mem_cons_of_mem _ hy), ?_⟩
                    convert ha using 2
                    · simp
                    · exact Fin.ext (by dsimp only; omega)
        · have ht2 : tapeAt v ⟨j, by omega⟩ = .rightEnd :=
            (tapeAt_eq_rightEnd_iff v _).mpr (by dsimp only; omega)
          have hn : D.stepCfg u v
              ⟨.scanBlock isFirst allOnes, ⟨i, by omega⟩, ⟨j, by omega⟩⟩ = none :=
            (D.stepCfg_eq_none_iff u v _).mpr (by simp [D, blockFormatDFA, ht1, ht2])
          exact ⟨fun h => absurd h (dfa_not_accepts_of_none D u v rfl hn),
            fun ⟨_, hlt, _, _, _, _, _⟩ => by omega⟩
  -- 3. Strong induction over remaining tape-2 length for `scanBlock isFirst true` at `(1, j)`.
  have hblocks : ∀ (rem j : ℕ) (isFirst : Bool), v.length + 1 - j = rem → 1 ≤ u.length →
      2 ≤ j → (hj : j ≤ v.length + 1) →
      (acc ⟨.scanBlock isFirst true, ⟨1, by omega⟩, ⟨j, by omega⟩⟩ ↔
        ∃ bs : List (List Bool), bs ≠ [] ∧ (∀ b ∈ bs, b.length = u.length) ∧
          .hash :: v.drop (j - 1) = encodeBlocks bs ∧
          (requireTwo = true → bs.length = if isFirst then 2 else 1) ∧
          (checkEnds = true →
            (isFirst = true → bs.head? = some (List.replicate u.length false)) ∧
            bs.getLast? = some (List.replicate u.length true))) := by
    intro rem; induction rem using Nat.strong_induction_on with
    | h rem ih =>
        intro j isFirst hrem hn hj2 hjle
        rw [hscan u.length 1 j isFirst true (by omega) le_rfl (by omega) (by omega) hjle]
        have hstep_after : ∀ (b : List Bool) (hlt : j - 1 + u.length < v.length)
            (hbl : b.length = u.length)
            (htk : (v.drop (j - 1)).take u.length = b.map boolToCounter)
            (hhh : v[j - 1 + u.length]'hlt = .hash),
            (acc ⟨.afterHash isFirst (true && b.all id),
                ⟨u.length + 1, by omega⟩, ⟨j + u.length + 1, by omega⟩⟩ ↔
              (j - 1 + u.length + 1 = v.length ∧
                (requireTwo = true → isFirst = false) ∧
                (checkEnds = true → b = List.replicate u.length true)) ∨
              (j - 1 + u.length + 1 < v.length ∧ ¬ (requireTwo = true ∧ isFirst = false) ∧
                ∃ bs' : List (List Bool), bs' ≠ [] ∧ (∀ b' ∈ bs', b'.length = u.length) ∧
                  .hash :: v.drop (j + u.length) = encodeBlocks bs' ∧
                  (requireTwo = true → bs'.length = 1) ∧
                  (checkEnds = true → bs'.getLast? = some (List.replicate u.length true)))) := by
          intro b hlt hbl htk hhh
          let cfgA : Cfg BlockFormatQ u.length v.length :=
            ⟨.afterHash isFirst (true && b.all id),
              ⟨u.length + 1, by omega⟩, ⟨j + u.length + 1, by omega⟩⟩
          have hall_iff : b.all id = true ↔ b = List.replicate u.length true := by
            rw [List.all_eq_true]
            exact ⟨fun h => List.ext_getElem (by simp [hbl])
                fun k hk _ => by simpa using h _ (List.getElem_mem hk),
              fun h x hx => by rw [h, List.mem_replicate] at hx; exact hx.2⟩
          by_cases hend : j - 1 + u.length + 1 = v.length
          · have ht2 : tapeAt v ⟨j + u.length + 1, by omega⟩ = .rightEnd :=
              (tapeAt_eq_rightEnd_iff v _).mpr (by dsimp only; omega)
            have hok_iff : ((!requireTwo || !isFirst) && (!checkEnds || b.all id)) = true ↔
                ((requireTwo = true → isFirst = false) ∧
                  (checkEnds = true → b = List.replicate u.length true)) := by
              cases requireTwo <;> cases isFirst <;> cases checkEnds <;> simp [hall_iff]
            by_cases hok : ((!requireTwo || !isFirst) && (!checkEnds || b.all id)) = true
            · have hs : D.stepCfg u v cfgA =
                  some ⟨.acc, ⟨u.length + 1, by omega⟩, ⟨j + u.length + 1, by omega⟩⟩ :=
                (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.Stay, .Stay,
                  by dsimp only [D, blockFormatDFA, cfgA]; rw [ht2]
                     simp only [Bool.true_and, hok, ↓reduceIte],
                  rfl, rfl⟩
              rw [hst _ _ rfl hs]
              exact ⟨fun _ => Or.inl ⟨hend, hok_iff.mp hok⟩, fun _ => ⟨0, _, rfl, rfl⟩⟩
            · have hn0 : D.stepCfg u v cfgA = none :=
                (D.stepCfg_eq_none_iff u v _).mpr
                  (by dsimp only [D, blockFormatDFA, cfgA]; rw [ht2]
                      simp only [Bool.true_and, Bool.eq_false_iff.mpr hok,
                        Bool.false_eq_true, ↓reduceIte])
              exact ⟨fun h => absurd h (dfa_not_accepts_of_none D u v rfl hn0),
                fun h => h.elim (fun ⟨_, h2, h3⟩ => absurd (hok_iff.mpr ⟨h2, h3⟩) hok)
                  (fun ⟨hlt2, _⟩ => by omega)⟩
          · have hlt2 : j - 1 + u.length + 1 < v.length := by omega
            have ht2 : tapeAt v ⟨j + u.length + 1, by omega⟩ = .sym (v[j + u.length]'(by omega)) := by
              rw [tapeAt_interior v (by dsimp only; omega) (by dsimp only; omega)]; congr 1
            cases hch2 : v[j + u.length]'(by omega) with
            | hash =>
                have hn0 : D.stepCfg u v cfgA = none :=
                  (D.stepCfg_eq_none_iff u v _).mpr (by simp [D, blockFormatDFA, cfgA, ht2, hch2])
                refine ⟨fun h => absurd h (dfa_not_accepts_of_none D u v rfl hn0), fun h => ?_⟩
                rcases h with ⟨heq, _⟩ | ⟨_, _, bs', hne', hbl', hdrop', _, _⟩
                · omega
                · rcases bs' with _ | ⟨b', rest'⟩
                  · exact absurd rfl hne'
                  · have hbl0 : b'.length = u.length := hbl' b' (List.mem_cons_self ..)
                    rcases b' with _ | ⟨x', xs'⟩
                    · simp at hbl0; omega
                    · rw [List.drop_eq_getElem_cons (by omega), hch2, encodeBlocks_cons] at hdrop'
                      simp only [List.cons_append, List.cons.injEq] at hdrop'
                      cases x' <;> simp [boolToCounter] at hdrop'
            | b0 | b1 =>
                by_cases hforb : (requireTwo && !isFirst) = true
                · have hn0 : D.stepCfg u v cfgA = none :=
                    (D.stepCfg_eq_none_iff u v _).mpr
                      (by dsimp only [D, blockFormatDFA, cfgA]; rw [ht2, hch2]; simp [hforb])
                  exact ⟨fun h => absurd h (dfa_not_accepts_of_none D u v rfl hn0),
                    fun h => h.elim (fun ⟨he, _⟩ => by omega) (fun ⟨_, hnf, _⟩ => by
                      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hforb
                      exact False.elim (hnf hforb))⟩
                · have ht1 : tapeAt u ⟨u.length + 1, by omega⟩ = .rightEnd :=
                    (tapeAt_eq_rightEnd_iff u _).mpr rfl
                  have hs : D.stepCfg u v cfgA =
                      some ⟨.rewindU, ⟨u.length, by omega⟩, ⟨j + u.length + 1, by omega⟩⟩ :=
                    (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.L, .Stay,
                      by dsimp only [D, blockFormatDFA, cfgA]; rw [ht1, ht2, hch2]
                         simp only [Bool.eq_false_iff.mpr hforb, Bool.false_eq_true, ↓reduceIte],
                      stepPos_L _ _ (by dsimp only [cfgA]; omega) (by dsimp only [cfgA]; omega),
                      rfl⟩
                  rw [hst _ _ rfl hs, hrew u.length (by omega) _ hn,
                    ih (v.length + 1 - (j + u.length + 1)) (by omega) (j + u.length + 1) false
                      rfl hn (by omega) (by omega)]
                  have hnf : ¬ (requireTwo = true ∧ isFirst = false) := fun ⟨hr, hf⟩ =>
                    hforb (by simp [hr, hf])
                  exact ⟨fun ⟨bs', hne', hbl', hdrop', hreq', hce'⟩ =>
                      Or.inr ⟨hlt2, hnf, bs', hne', hbl', by simpa using hdrop',
                        fun hr => by simpa using hreq' hr, fun hc => (hce' hc).2⟩,
                    fun h => h.elim (fun ⟨he, _⟩ => by omega)
                      (fun ⟨_, _, bs', hne', hbl', hdrop', hreq', hce'⟩ =>
                        ⟨bs', hne', hbl', by simpa using hdrop',
                          fun hr => by simpa using hreq' hr,
                          fun hc => ⟨(fun hf => by cases hf), hce' hc⟩⟩)⟩
        constructor
        · rintro ⟨b, hlt, hbl, htk, hhh, h0s, ha⟩
          have h0eq : isFirst = true → checkEnds = true → b = List.replicate u.length false :=
            fun hf hc => List.ext_getElem (by simp [hbl])
              fun k hk _ => by simp [h0s hf hc _ (List.getElem_mem hk)]
          have hsp : v.drop (j - 1) = b.map boolToCounter ++ [.hash] ++ v.drop (j + u.length) := by
            conv_lhs => rw [← List.take_append_drop u.length (v.drop (j - 1))]
            rw [htk, List.drop_drop, List.drop_eq_getElem_cons (by omega)]
            simp only [hhh, show j - 1 + u.length + 1 = j + u.length by omega,
              List.append_assoc, List.singleton_append]
          rcases (hstep_after b hlt hbl htk hhh).mp ha with
            ⟨hend, hreq, hce⟩ | ⟨_, hnf, bs', hne', hbl', hdrop', hreq', hce'⟩
          · have hdn : v.drop (j + u.length) = [] := List.drop_eq_nil_iff.mpr (by omega)
            refine ⟨[b], List.cons_ne_nil _ _, fun x hx => by simp at hx; rw [hx, hbl],
              by rw [hsp, hdn, encodeBlocks_cons]; simp [encodeBlocks],
              fun hr => by simp [hreq hr],
              fun hc => ⟨fun hf => by simp [h0eq hf hc], by simp [hce hc]⟩⟩
          · refine ⟨b :: bs', List.cons_ne_nil _ _,
              fun x hx => (List.mem_cons.mp hx).elim (fun h => h ▸ hbl) (hbl' x),
              by rw [encodeBlocks_cons, hsp, ← hdrop']; simp [List.append_assoc],
              fun hr => by
                cases isFirst with
                | false => exact absurd ⟨hr, rfl⟩ hnf
                | true => simp [hreq' hr],
              fun hc => ⟨fun hf => by simp [h0eq hf hc],
                by cases bs' with
                   | nil => exact absurd rfl hne'
                   | cons _ _ => exact hce' hc⟩⟩
        · rintro ⟨bs, hne, hbl, hdrop, hreq, hce⟩
          rcases bs with _ | ⟨b, rest⟩
          · exact absurd rfl hne
          · have hbl0 : b.length = u.length := hbl b (List.mem_cons_self ..)
            have hdrop' : v.drop (j - 1) = b.map boolToCounter ++ encodeBlocks rest := by
              rw [encodeBlocks_cons] at hdrop; exact (List.cons.inj hdrop).2
            have hlt : j - 1 + u.length < v.length := by
              have hdl := congrArg List.length hdrop'
              rw [List.length_drop, List.length_append, List.length_map, hbl0] at hdl
              have : 1 ≤ (encodeBlocks rest).length := by simp [encodeBlocks]
              omega
            have htk : (v.drop (j - 1)).take u.length = b.map boolToCounter := by
              rw [hdrop', List.take_left' (by simp [hbl0])]
            have hhh : v[j - 1 + u.length]'hlt = .hash := by
              have h1 : (v.drop (j - 1))[u.length]'(by rw [List.length_drop]; omega) =
                  v[j - 1 + u.length]'hlt := List.getElem_drop
              rw [← h1, List.getElem_of_eq hdrop', List.getElem_append_right (by simp [hbl0])]
              simp [hbl0, encodeBlocks]
            have h0s : isFirst = true → checkEnds = true → ∀ x ∈ b, x = false :=
              fun hf hc x hx => by
                have h0 := (hce hc).1 hf
                simp only [List.head?_cons, Option.some.injEq] at h0
                rw [h0, List.mem_replicate] at hx; exact hx.2
            refine ⟨b, hlt, hbl0, htk, hhh, h0s, (hstep_after b hlt hbl0 htk hhh).mpr ?_⟩
            cases rest with
            | nil =>
                left
                have hlen : v.length - (j - 1) = u.length + 1 := by
                  have hdl := congrArg List.length hdrop'
                  rw [List.length_drop, List.length_append, List.length_map, hbl0] at hdl
                  simpa [encodeBlocks] using hdl
                refine ⟨by omega, fun hr => by have := hreq hr; cases isFirst <;> simp at this ⊢,
                  fun hc => by simpa using (hce hc).2⟩
            | cons b' rest' =>
                right
                have hbl_r : ∀ x ∈ b' :: rest', x.length = u.length := fun x hx =>
                  hbl x (List.mem_cons_of_mem _ hx)
                have hdrop_rest : .hash :: v.drop (j + u.length) = encodeBlocks (b' :: rest') := by
                  have h1 : (v.drop (j - 1)).drop u.length = encodeBlocks (b' :: rest') := by
                    rw [hdrop', List.drop_left' (by simp [hbl0])]
                  rw [List.drop_drop, List.drop_eq_getElem_cons (by omega)] at h1
                  simpa [hhh, show j - 1 + u.length + 1 = j + u.length by omega] using h1
                have hlt2 : j - 1 + u.length + 1 < v.length := by
                  have hdl := congrArg List.length hdrop'
                  rw [List.length_drop, List.length_append, List.length_map, hbl0,
                    encodeBlocks_length_uniform u.length _ hbl_r] at hdl
                  simp only [List.length_cons] at hdl
                  have : u.length + 1 ≤ (rest'.length + 1) * (u.length + 1) :=
                    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
                  omega
                refine ⟨hlt2, fun ⟨hr, hf⟩ => by have := hreq hr; simp [hf] at this,
                  b' :: rest', List.cons_ne_nil _ _, hbl_r, hdrop_rest,
                  fun hr => by
                    have := hreq hr
                    cases isFirst with | true => simp at this ⊢; omega | false => simp at this,
                  fun hc => (hce hc).2⟩
  -- 4. Startup: `init -> checkStart -> scanBlock true true` at `(1, 2)`.
  have hs0 : D.stepCfg u v (initCfg u.length v.length .init) =
      some ⟨.checkStart, ⟨1, by omega⟩, ⟨1, by omega⟩⟩ :=
    (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.R, .R, rfl,
      by simp [initCfg, Move3.stepPos], by simp [initCfg, Move3.stepPos]⟩
  change acc (initCfg u.length v.length .init) ↔ _
  rw [hst _ _ rfl hs0]
  by_cases hn1 : 1 ≤ u.length
  · have ht1 : tapeAt u ⟨1, by omega⟩ = .sym (u[0]'(by omega)) :=
      tapeAt_interior u (by dsimp only; omega) (by dsimp only; omega)
    by_cases hv1 : 1 ≤ v.length
    · have ht2 : tapeAt v ⟨1, by omega⟩ = .sym (v[0]'(by omega)) :=
        tapeAt_interior v (by dsimp only; omega) (by dsimp only; omega)
      cases hch : v[0]'(by omega) with
      | hash =>
          have hs1 : D.stepCfg u v ⟨.checkStart, ⟨1, by omega⟩, ⟨1, by omega⟩⟩ =
              some ⟨.scanBlock true true, ⟨1, by omega⟩, ⟨2, by omega⟩⟩ :=
            (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.Stay, .R,
              by dsimp only [D, blockFormatDFA]; rw [ht1, ht2, hch], rfl,
              stepPos_R _ _ rfl⟩
          rw [hst _ _ rfl hs1,
            hblocks (v.length - 1) 2 true (by omega) hn1 le_rfl (by omega)]
          have hv_eq : CounterSym.hash :: v.drop 1 = v := by
            rw [← hch]; exact List.getElem_cons_drop (by omega)
          simp only [hn1, true_and, show (2 : ℕ) - 1 = 1 from rfl, hv_eq, ↓reduceIte]
          exact ⟨fun ⟨bs, hne, hbl, hv, hreq, hce⟩ =>
              ⟨bs, hne, hbl, hv, hreq, fun hc => ⟨(hce hc).1 trivial, (hce hc).2⟩⟩,
            fun ⟨bs, hne, hbl, hv, hreq, hce⟩ =>
              ⟨bs, hne, hbl, hv, hreq, fun hc => ⟨fun _ => (hce hc).1, (hce hc).2⟩⟩⟩
      | b0 | b1 =>
          have hn0 : D.stepCfg u v ⟨.checkStart, ⟨1, by omega⟩, ⟨1, by omega⟩⟩ = none :=
            (D.stepCfg_eq_none_iff u v _).mpr
              (by dsimp only [D, blockFormatDFA]; rw [ht1, ht2, hch])
          refine ⟨fun h => absurd h (dfa_not_accepts_of_none D u v rfl hn0),
            fun ⟨_, bs, _, _, hv, _, _⟩ => ?_⟩
          have h0 : (encodeBlocks bs)[0]'(by simp [encodeBlocks]) = v[0]'(by omega) :=
            List.getElem_of_eq hv.symm (by simp [encodeBlocks])
          rw [hch] at h0; simp [encodeBlocks] at h0
    · have ht2 : tapeAt v ⟨1, by omega⟩ = .rightEnd :=
        (tapeAt_eq_rightEnd_iff v _).mpr (by dsimp only; omega)
      have hn0 : D.stepCfg u v ⟨.checkStart, ⟨1, by omega⟩, ⟨1, by omega⟩⟩ = none :=
        (D.stepCfg_eq_none_iff u v _).mpr
          (by dsimp only [D, blockFormatDFA]; rw [ht1, ht2])
      exact ⟨fun h => absurd h (dfa_not_accepts_of_none D u v rfl hn0),
        fun ⟨_, bs, _, _, hv, _, _⟩ => by
          have := congrArg List.length hv; simp [encodeBlocks] at this; omega⟩
  · have ht1 : tapeAt u ⟨1, by omega⟩ = .rightEnd :=
      (tapeAt_eq_rightEnd_iff u _).mpr (by dsimp only; omega)
    have hn0 : D.stepCfg u v ⟨.checkStart, ⟨1, by omega⟩, ⟨1, by omega⟩⟩ = none :=
      (D.stepCfg_eq_none_iff u v _).mpr (by dsimp only [D, blockFormatDFA]; rw [ht1])
    exact ⟨fun h => absurd h (dfa_not_accepts_of_none D u v rfl hn0), fun ⟨h1, _⟩ => absurd h1 hn1⟩

/-- Small `2D2TA` accepting exactly `{(ε, List.replicate k .hash)}` (used for the `u = []` base
cases of `Lemmas 7` and `8`). -/
def zeroHashesDFA (k : ℕ) : TwoWayTwoTapeDFA (Fin (k + 3)) CounterSym where
  start := ⟨0, by omega⟩
  accept := fun s => s.val == k + 2
  step := fun s a₁ a₂ =>
    if h0 : s.val = 0 then
      match a₁, a₂ with | .leftEnd, .leftEnd => some (⟨1, by omega⟩, .R, .R) | _, _ => none
    else if hlt : s.val ≤ k then
      match a₁, a₂ with
      | .rightEnd, .sym .hash => some (⟨s.val + 1, by omega⟩, .Stay, .R)
      | _, _ => none
    else if heq : s.val = k + 1 then
      match a₁, a₂ with | .rightEnd, .rightEnd => some (⟨k + 2, by omega⟩, .Stay, .Stay) | _, _ => none
    else none
  boundary_safe := fun s a₁ a₂ q' d₁ d₂ h => by
    split at h
    · cases a₁ <;> cases a₂ <;> simp at h; rcases h with ⟨_, rfl, rfl⟩; simp [Move3.validFor]
    · split at h
      · cases a₁ with
        | rightEnd => cases a₂ with
          | sym b => cases b <;> simp at h; rcases h with ⟨_, rfl, rfl⟩; simp [Move3.validFor]
          | _ => simp at h
        | _ => simp at h
      · split at h
        · cases a₁ <;> cases a₂ <;> simp at h; rcases h with ⟨_, rfl, rfl⟩; simp [Move3.validFor]
        · cases h

/-- Exact specification of `zeroHashesDFA k`: accepts `(u, v)` iff `u = [] ∧ v = List.replicate k .hash`. -/
theorem zeroHashesDFA_accepts_iff (k : ℕ) (u v : List CounterSym) :
    (zeroHashesDFA k).Accepts u v ↔ u = [] ∧ v = List.replicate k .hash := by
  let D := zeroHashesDFA k
  let acc (c : Cfg (Fin (k + 3)) u.length v.length) : Prop :=
    ∃ t c', D.runFrom u v t c = some c' ∧ D.accept c'.q = true
  have hst : ∀ c c', D.accept c.q = false → D.stepCfg u v c = some c' → (acc c ↔ acc c') :=
    fun _ _ => dfa_accepts_step_iff D u v
  have hs0 : D.stepCfg u v (initCfg u.length v.length ⟨0, by omega⟩) =
      some ⟨⟨1, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩⟩ :=
    (D.stepCfg_eq_some_iff u v _ _).mpr ⟨.R, .R, rfl,
      by simp [initCfg, Move3.stepPos], by simp [initCfg, Move3.stepPos]⟩
  change acc (initCfg u.length v.length ⟨0, by omega⟩) ↔ _
  rw [hst _ _ (by simp [D, zeroHashesDFA, initCfg]) hs0]
  by_cases hu : u = []
  · subst hu
    have ht1 : tapeAt ([] : List CounterSym) ⟨1, by decide⟩ = .rightEnd := rfl
    have hloop : ∀ rem j, k + 1 - j = rem → 1 ≤ j → (hj : j ≤ k + 1) → (hjv : j ≤ v.length + 1) →
        (acc ⟨⟨j, by omega⟩, ⟨1, by decide⟩, ⟨j, by omega⟩⟩ ↔
          v.drop (j - 1) = List.replicate rem .hash) := by
      intro rem; induction rem with
      | zero =>
          intro j hrem hj1 hj2 hjv
          have hjk : j = k + 1 := by omega
          by_cases hlast : j = v.length + 1
          · have ht2 : tapeAt v ⟨j, by omega⟩ = .rightEnd := (tapeAt_eq_rightEnd_iff v _).mpr hlast
            have hs : D.stepCfg [] v ⟨⟨j, by omega⟩, ⟨1, by decide⟩, ⟨j, by omega⟩⟩ =
                some ⟨⟨k + 2, by omega⟩, ⟨1, by decide⟩, ⟨j, by omega⟩⟩ :=
              (D.stepCfg_eq_some_iff [] v _ _).mpr ⟨.Stay, .Stay,
                by dsimp only [D, zeroHashesDFA]; rw [ht1, ht2]; simp [hjk], rfl, rfl⟩
            rw [hst _ _ (by simp [D, zeroHashesDFA]; omega) hs]
            exact ⟨fun _ => List.drop_eq_nil_iff.mpr (by omega), fun _ => ⟨0, _, rfl, by simp [D, zeroHashesDFA]⟩⟩
          · have ht2 : tapeAt v ⟨j, by omega⟩ = .sym (v[j - 1]'(by omega)) :=
              tapeAt_interior v (by dsimp only; omega) (by dsimp only; omega)
            have hn : D.stepCfg [] v ⟨⟨j, by omega⟩, ⟨1, by decide⟩, ⟨j, by omega⟩⟩ = none :=
              (D.stepCfg_eq_none_iff [] v _).mpr
                (by dsimp only [D, zeroHashesDFA]; rw [ht1, ht2]; simp [hjk])
            exact ⟨fun h => absurd h (dfa_not_accepts_of_none D [] v (by simp [D, zeroHashesDFA]; omega) hn),
              fun hd => by have := congrArg List.length hd; simp at this; omega⟩
      | succ rem ih =>
          intro j hrem hj1 hj2 hjv
          by_cases hjlt : j ≤ v.length
          · have ht2 : tapeAt v ⟨j, by omega⟩ = .sym (v[j - 1]'(by omega)) :=
              tapeAt_interior v (by dsimp only; omega) (by dsimp only; exact hjlt)
            cases hch : v[j - 1]'(by omega) with
            | hash =>
                have hs : D.stepCfg [] v ⟨⟨j, by omega⟩, ⟨1, by decide⟩, ⟨j, by omega⟩⟩ =
                    some ⟨⟨j + 1, by omega⟩, ⟨1, by decide⟩, ⟨j + 1, by omega⟩⟩ :=
                  (D.stepCfg_eq_some_iff [] v _ _).mpr ⟨.Stay, .R,
                    by dsimp only [D, zeroHashesDFA]; rw [ht1, ht2, hch]
                       simp [show j ≠ 0 by omega, show j ≤ k by omega], rfl,
                    by simp only [Move3.stepPos, show j + 1 < v.length + 2 by omega, ↓reduceDIte]⟩
                rw [hst _ _ (by simp [D, zeroHashesDFA]; omega) hs,
                  ih (j + 1) (by omega) (by omega) (by omega) (by omega),
                  List.drop_eq_getElem_cons (show j - 1 < v.length by omega), hch, List.replicate_succ]
                simp [show j - 1 + 1 = j by omega]
            | b0 | b1 =>
                have hn : D.stepCfg [] v ⟨⟨j, by omega⟩, ⟨1, by decide⟩, ⟨j, by omega⟩⟩ = none :=
                  (D.stepCfg_eq_none_iff [] v _).mpr
                    (by dsimp only [D, zeroHashesDFA]; rw [ht1, ht2, hch]
                        simp [show j ≠ 0 by omega, show j ≤ k by omega])
                refine ⟨fun h => absurd h (dfa_not_accepts_of_none D [] v (by simp [D, zeroHashesDFA]; omega) hn),
                  fun hd => ?_⟩
                rw [List.drop_eq_getElem_cons (by omega), hch, List.replicate_succ] at hd; cases hd
          · have ht2 : tapeAt v ⟨j, by omega⟩ = .rightEnd := (tapeAt_eq_rightEnd_iff v _).mpr (by dsimp only; omega)
            have hn : D.stepCfg [] v ⟨⟨j, by omega⟩, ⟨1, by decide⟩, ⟨j, by omega⟩⟩ = none :=
              (D.stepCfg_eq_none_iff [] v _).mpr
                (by dsimp only [D, zeroHashesDFA]; rw [ht1, ht2]; simp [show j ≠ 0 by omega, show j ≤ k by omega])
            exact ⟨fun h => absurd h (dfa_not_accepts_of_none D [] v (by simp [D, zeroHashesDFA]; omega) hn),
              fun hd => by have := congrArg List.length hd; simp at this; omega⟩
    have h0 := hloop k 1 (by omega) le_rfl (by omega) (by omega)
    simpa using h0
  · have hu1 : 1 ≤ u.length := List.length_pos_iff.mpr hu
    have ht1 : tapeAt u ⟨1, by omega⟩ = .sym (u[0]'(by omega)) :=
      tapeAt_interior u (by dsimp only; omega) (by dsimp only; exact hu1)
    have hn : D.stepCfg u v ⟨⟨1, by omega⟩, ⟨1, by omega⟩, ⟨1, by omega⟩⟩ = none :=
      (D.stepCfg_eq_none_iff u v _).mpr (by dsimp only [D, zeroHashesDFA]; rw [ht1]; by_cases hk : 1 ≤ k <;> simp [hk])
    exact ⟨fun h => absurd h (dfa_not_accepts_of_none D u v (by simp [D, zeroHashesDFA]) hn),
      fun ⟨h, _⟩ => absurd h hu⟩

/-- **`Lemma 8` (Carton–Exibard–Serre 2017, Section 5.2):**
Every synchronous binary relation `syncRel M` defined by a one-way DFA `M` over `Bool × Bool`
belongs to `2D2TA`. -/
theorem lemma8_sync_in_2D2TA {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : RS59DFA Q (Bool × Bool)) : In2D2TA (syncRel M) := by
  have hfmt : In2D2TA (fun u v => (blockFormatDFA false true).Accepts u v) :=
    ⟨BlockFormatQ, inferInstance, inferInstance, blockFormatDFA false true, fun _ _ => Iff.rfl⟩
  have hch : In2D2TA (fun u v => (syncChainDFA M).Accepts u v) :=
    ⟨SyncChainQ Q, inferInstance, inferInstance, syncChainDFA M, fun _ _ => Iff.rfl⟩
  have hpos : In2D2TA (fun u v => 1 ≤ u.length ∧ syncRel M u v) := by
    obtain ⟨P, _, _, D, hD⟩ := in2D2TA_inter hfmt hch
    refine ⟨P, inferInstance, inferInstance, D, fun u v => ?_⟩
    rw [hD u v]; dsimp only; rw [blockFormatDFA_accepts_iff]
    constructor
    · rintro ⟨⟨hu, bs, hne, hbl, rfl, hlen2, _⟩, hsc⟩
      rw [syncChainDFA_accepts_iff M u hu bs hne hbl] at hsc
      have h2 := hlen2 rfl
      rcases bs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
      · cases h2
      · cases h2
      · exact ⟨hu, a, b, hbl a (List.mem_cons_self ..),
          hbl b (List.mem_cons_of_mem _ (List.mem_cons_self ..)), hsc 0 (by simp), rfl⟩
      · simp at h2
    · rintro ⟨hu, a, b, ha, hb, hacc, rfl⟩
      have hbl : ∀ x ∈ [a, b], x.length = u.length := fun x hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> assumption
      refine ⟨⟨hu, [a, b], List.cons_ne_nil _ _, hbl, rfl, fun _ => rfl, fun h => by cases h⟩,
        (syncChainDFA_accepts_iff M u hu [a, b] (List.cons_ne_nil _ _) hbl).mpr fun r hr => ?_⟩
      simp only [List.length_cons, List.length_nil] at hr
      rcases show r = 0 by omega with rfl; exact hacc
  by_cases h0 : M.accept M.start = true
  · have hz : In2D2TA (fun u v => u = [] ∧ v = List.replicate 3 CounterSym.hash) :=
      ⟨Fin 6, inferInstance, inferInstance, zeroHashesDFA 3, zeroHashesDFA_accepts_iff 3⟩
    obtain ⟨P, _, _, D, hD⟩ := in2D2TA_union hz hpos
    refine ⟨P, inferInstance, inferInstance, D, fun u v => ?_⟩
    rw [hD u v]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨_, hs⟩)
      · exact ⟨[], [], rfl, rfl, h0, rfl⟩
      · exact hs
    · intro hs
      by_cases hu : u = []
      · subst hu; obtain ⟨a, b, ha, hb, _, hv⟩ := hs
        rcases List.eq_nil_of_length_eq_zero ha with rfl
        rcases List.eq_nil_of_length_eq_zero hb with rfl
        exact Or.inl ⟨rfl, hv⟩
      · exact Or.inr ⟨List.length_pos_iff.mpr hu, hs⟩
  · obtain ⟨P, _, _, D, hD⟩ := hpos
    refine ⟨P, inferInstance, inferInstance, D, fun u v => ?_⟩
    rw [hD u v]
    refine ⟨fun h => h.2, fun hs => ⟨?_, hs⟩⟩
    by_contra hu0; have hu : u = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hu; obtain ⟨a, b, ha, hb, hacc, _⟩ := hs
    rcases List.eq_nil_of_length_eq_zero ha with rfl
    rcases List.eq_nil_of_length_eq_zero hb with rfl
    exact h0 hacc

/-- Least-significant-bit `n`-bit binary representation of `i : ℕ`. -/
def bitsLSB : ℕ → ℕ → List Bool
  | 0, _ => []
  | n + 1, i => (i % 2 == 1) :: bitsLSB n (i / 2)

/-- `bitsLSB n i` has exact length `n`. -/
@[simp] theorem bitsLSB_length (n i : ℕ) : (bitsLSB n i).length = n := by
  induction n generalizing i with | zero => rfl | succ n ih => simp [bitsLSB, ih]

/-- Natural value decoded from a least-significant-bit list of Booleans. -/
def valLSB : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * valLSB bs

/-- `valLSB b < 2 ^ b.length`. -/
theorem valLSB_lt_pow (b : List Bool) : valLSB b < 2 ^ b.length := by
  induction b with
  | nil => decide
  | cons x xs ih =>
      simp only [valLSB, List.length_cons, Nat.pow_succ]; cases x <;> simp <;> omega

/-- Round-trip: `bitsLSB b.length (valLSB b) = b`. -/
theorem bitsLSB_valLSB (b : List Bool) : bitsLSB b.length (valLSB b) = b := by
  induction b with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.length_cons, valLSB, bitsLSB]
      cases x with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mul_mod_right,
            show (0 == 1) = false from rfl, show 2 * valLSB xs / 2 = valLSB xs by omega, ih]
      | true =>
          simp only [↓reduceIte, show (1 + 2 * valLSB xs) % 2 = 1 by omega, beq_self_eq_true,
            show (1 + 2 * valLSB xs) / 2 = valLSB xs by omega, ih]

/-- `valLSB (bitsLSB n i) = i` whenever `i < 2 ^ n`. -/
theorem valLSB_bitsLSB (n i : ℕ) (hi : i < 2 ^ n) : valLSB (bitsLSB n i) = i := by
  induction n generalizing i with
  | zero => simp at hi; simp [hi, bitsLSB, valLSB]
  | succ n ih =>
      simp only [bitsLSB, valLSB]
      have hih := ih (i / 2) (by rw [Nat.pow_succ] at hi; omega)
      rw [hih]; by_cases h : i % 2 = 1 <;> simp [h] <;> omega

/-- `valLSB b = 0 ↔ b = List.replicate b.length false`. -/
theorem valLSB_eq_zero_iff (b : List Bool) : valLSB b = 0 ↔ b = List.replicate b.length false := by
  induction b with
  | nil => simp [valLSB]
  | cons x xs ih =>
      simp only [valLSB, List.length_cons, List.replicate_succ, List.cons.injEq]
      cases x with
      | true => simp
      | false => simp [ih]

/-- `valLSB b = 2 ^ b.length - 1 ↔ b = List.replicate b.length true`. -/
theorem valLSB_eq_max_iff (b : List Bool) :
    valLSB b = 2 ^ b.length - 1 ↔ b = List.replicate b.length true := by
  induction b with
  | nil => simp [valLSB]
  | cons x xs ih =>
      have hlt := valLSB_lt_pow xs
      have hpos : 1 ≤ 2 ^ xs.length := Nat.one_le_two_pow
      simp only [valLSB, List.length_cons, List.replicate_succ, List.cons.injEq, Nat.pow_succ]
      cases x with
      | false => simp; omega
      | true =>
          simp only [↓reduceIte, true_and, ← ih]; omega

/-- Three-state synchronous one-way DFA checking exact LSB binary increment `y = x + 1` with no
overflow (`Option Bool`: `some c` tracks incoming carry `c`, `none` is dead sink; start `some true`,
accept `some false`). -/
def incSyncDFA : RS59DFA (Option Bool) (Bool × Bool) where
  start := some true
  accept := fun s => s == some false
  step := fun s p => match s with
    | none => none
    | some c => if p.2 == xor p.1 c then some (p.1 && c) else none

/-- Dead sink `none` is absorbing for `incSyncDFA`. -/
private theorem incSyncDFA_evalFrom_none (l : List (Bool × Bool)) :
    incSyncDFA.evalFrom none l = none := by
  induction l with | nil => rfl | cons _ _ ih => exact ih

/-- Exact arithmetic specification of `incSyncDFA.evalFrom (some c)` on `n`-bit LSB words. -/
theorem incSyncDFA_evalFrom_bitsLSB (n : ℕ) :
    ∀ (i j : ℕ) (c : Bool), i < 2 ^ n → j < 2 ^ n →
      (incSyncDFA.evalFrom (some c) ((bitsLSB n i).zip (bitsLSB n j)) = some false ↔
        j = i + if c then 1 else 0) := by
  induction n with
  | zero =>
      intro i j c hi hj; simp at hi hj; subst hi; subst hj
      cases c <;> simp [bitsLSB]
  | succ n ih =>
      intro i j c hi hj
      simp only [bitsLSB, List.zip_cons_cons, RS59DFA.evalFrom_cons]
      have hi' : i / 2 < 2 ^ n := by rw [Nat.pow_succ] at hi; omega
      have hj' : j / 2 < 2 ^ n := by rw [Nat.pow_succ] at hj; omega
      have hstep : incSyncDFA.step (some c) (i % 2 == 1, j % 2 == 1) =
          if ((j % 2 == 1) == xor (i % 2 == 1) c) then some ((i % 2 == 1) && c) else none := rfl
      rw [hstep]
      by_cases hbit : ((j % 2 == 1) == xor (i % 2 == 1) c) = true
      · simp only [hbit, ↓reduceIte]
        rw [ih (i / 2) (j / 2) ((i % 2 == 1) && c) hi' hj']
        rcases Nat.mod_two_eq_zero_or_one i with hi2 | hi2 <;>
          rcases Nat.mod_two_eq_zero_or_one j with hj2 | hj2 <;>
          cases c <;> simp [hi2, hj2] at hbit ⊢ <;> omega
      · simp only [hbit, Bool.false_eq_true, ↓reduceIte, incSyncDFA_evalFrom_none]
        simp only [reduceCtorEq, false_iff]
        rcases Nat.mod_two_eq_zero_or_one i with hi2 | hi2 <;>
          rcases Nat.mod_two_eq_zero_or_one j with hj2 | hj2 <;>
          cases c <;> simp [hi2, hj2] at hbit ⊢ <;> omega

/-- Exact increment characterization for `incSyncDFA` on `n`-bit LSB words (`i, j < 2 ^ n`). -/
theorem incSyncDFA_accepts_bitsLSB (n i j : ℕ) (hi : i < 2 ^ n) (hj : j < 2 ^ n) :
    incSyncDFA.accepts ((bitsLSB n i).zip (bitsLSB n j)) ↔ j = i + 1 := by
  unfold RS59DFA.accepts RS59DFA.eval
  have := incSyncDFA_evalFrom_bitsLSB n i j true hi hj
  simpa [incSyncDFA] using this

/-- **Formal `[CES17-E4]` receipt:** `incSyncDFA` rejects wraparound `(2^n - 1, 0)` (and has a
valid successor `j < 2^n` iff `i ≤ 2^n - 2`, matching `0 ≤ i ≤ 2^{|w|} - 2` rather than `2^{|w|} - 1`). -/
theorem erratum_E4_inc_overflow_at_pow2_sub_1 (n : ℕ) (hn : 1 ≤ n) :
    ¬ incSyncDFA.accepts ((bitsLSB n (2 ^ n - 1)).zip (bitsLSB n 0)) ∧
    ∀ i < 2 ^ n, (∃ j < 2 ^ n, incSyncDFA.accepts ((bitsLSB n i).zip (bitsLSB n j))) ↔
      i ≤ 2 ^ n - 2 := by
  have h2 : 2 ≤ 2 ^ n := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) hn
  refine ⟨fun h => ?_, fun i hi => ?_⟩
  · have := (incSyncDFA_accepts_bitsLSB n (2 ^ n - 1) 0 (by omega) (by omega)).mp h; omega
  · constructor
    · rintro ⟨j, hj, hacc⟩
      have := (incSyncDFA_accepts_bitsLSB n i j hi hj).mp hacc; omega
    · intro hle
      exact ⟨i + 1, by omega, (incSyncDFA_accepts_bitsLSB n i (i + 1) hi (by omega)).mpr rfl⟩

/-- Binary-counter output word `# w_0 # w_1 # ... # w_{2^n - 1} #` of length `(n + 1) * 2^n + 1`. -/
def counterWord (n : ℕ) : List CounterSym :=
  encodeBlocks ((List.range (2 ^ n)).map (bitsLSB n))

/-- Exact length of `counterWord n`: `(n + 1) * 2 ^ n + 1`. -/
theorem counterWord_length (n : ℕ) : (counterWord n).length = (n + 1) * 2 ^ n + 1 := by
  unfold counterWord
  rw [encodeBlocks_length_uniform n _ (fun b hb => by rw [List.mem_map] at hb; obtain ⟨_, _, rfl⟩ := hb; simp)]
  simp [Nat.mul_comm, Nat.add_comm]

/-- Carton–Exibard–Serre's binary-counter relation `E = {(u, counterWord |u|)}`. -/
def counterRel (u v : List CounterSym) : Prop :=
  v = counterWord u.length

/-- **`Lemma 7` (Carton–Exibard–Serre 2017, Section 5.2):**
The binary-counter relation `counterRel` (`E`) belongs to `2D2TA`. -/
theorem lemma7_counterRel_in_2D2TA : In2D2TA counterRel := by
  have hz : In2D2TA (fun u v => u = [] ∧ v = List.replicate 2 CounterSym.hash) :=
    ⟨Fin 5, inferInstance, inferInstance, zeroHashesDFA 2, zeroHashesDFA_accepts_iff 2⟩
  have hfmt : In2D2TA (fun u v => (blockFormatDFA true false).Accepts u v) :=
    ⟨BlockFormatQ, inferInstance, inferInstance, blockFormatDFA true false, fun _ _ => Iff.rfl⟩
  have hch : In2D2TA (fun u v => (syncChainDFA incSyncDFA).Accepts u v) :=
    ⟨SyncChainQ (Option Bool), inferInstance, inferInstance, syncChainDFA incSyncDFA, fun _ _ => Iff.rfl⟩
  have hpos : In2D2TA (fun u v => 1 ≤ u.length ∧ counterRel u v) := by
    obtain ⟨P, _, _, D, hD⟩ := in2D2TA_inter hfmt hch
    refine ⟨P, inferInstance, inferInstance, D, fun u v => ?_⟩
    rw [hD u v]; dsimp only; rw [blockFormatDFA_accepts_iff]
    constructor
    · rintro ⟨⟨hu, bs, hne, hbl, rfl, _, hce⟩, hsc⟩
      rw [syncChainDFA_accepts_iff incSyncDFA u hu bs hne hbl] at hsc
      obtain ⟨hfirst, hlast⟩ := hce rfl
      have hval : ∀ r (hr : r < bs.length), valLSB (bs[r]'hr) = r := by
        intro r; induction r with
        | zero =>
            intro hr
            have h0 : bs[0]'hr = List.replicate u.length false := by
              rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hr, Option.some.injEq] at hfirst
              exact hfirst
            rw [h0, valLSB_eq_zero_iff]; simp
        | succ r ih =>
            intro hr
            have hprev := ih (by omega)
            have hinc := hsc r hr
            have hb1 : bs[r]'(by omega) = bitsLSB u.length r := by
              calc bs[r]'(by omega)
                  = bitsLSB (bs[r]'(by omega)).length (valLSB (bs[r]'(by omega))) :=
                    (bitsLSB_valLSB _).symm
                _ = bitsLSB u.length r := by
                    rw [hbl _ (List.getElem_mem (by omega)), hprev]
            have hb2 : bs[r + 1]'hr = bitsLSB u.length (valLSB (bs[r + 1]'hr)) := by
              rw [← hbl _ (List.getElem_mem hr)]; exact (bitsLSB_valLSB _).symm
            have hrlt : r < 2 ^ u.length := by
              have hlen_r := hbl _ (List.getElem_mem (show r < bs.length by omega))
              have hlt := valLSB_lt_pow (bs[r]'(by omega))
              rw [hprev, hlen_r] at hlt; exact hlt
            have h2lt : valLSB (bs[r + 1]'hr) < 2 ^ u.length := by
              rw [← hbl _ (List.getElem_mem hr)]; exact valLSB_lt_pow _
            rw [hb1, hb2] at hinc
            exact (incSyncDFA_accepts_bitsLSB u.length r _ hrlt h2lt).mp hinc
      have hlen_pos : 0 < bs.length := List.length_pos_iff.mpr hne
      have hlast_val : valLSB (bs[bs.length - 1]'(by omega)) = 2 ^ u.length - 1 := by
        have hgl : bs[bs.length - 1]'(by omega) = List.replicate u.length true := by
          rw [List.getLast?_eq_some_getLast hne, Option.some.injEq,
            List.getLast_eq_getElem hne] at hlast
          exact hlast
        rw [hgl]
        have hm := (valLSB_eq_max_iff (List.replicate u.length true)).mpr (by simp)
        simpa using hm
      have hblen : bs.length = 2 ^ u.length := by
        have h1 := hval (bs.length - 1) (by omega); rw [hlast_val] at h1
        have : 1 ≤ 2 ^ u.length := Nat.one_le_two_pow; omega
      have hbseq : bs = (List.range (2 ^ u.length)).map (bitsLSB u.length) := by
        refine List.ext_getElem (by simp [hblen]) fun r hr1 hr2 => ?_
        rw [List.getElem_map, List.getElem_range]
        calc bs[r]'hr1
            = bitsLSB (bs[r]'hr1).length (valLSB (bs[r]'hr1)) := (bitsLSB_valLSB _).symm
          _ = bitsLSB u.length r := by rw [hbl _ (List.getElem_mem hr1), hval r hr1]
      exact ⟨hu, by unfold counterRel counterWord; rw [hbseq]⟩
    · rintro ⟨hu, rfl⟩
      let bs := (List.range (2 ^ u.length)).map (bitsLSB u.length)
      have h2pos : 1 ≤ 2 ^ u.length := Nat.one_le_two_pow
      have hne : bs ≠ [] := by simp [bs, List.ne_nil_iff_length_pos]
      have hbl : ∀ b ∈ bs, b.length = u.length := fun b hb => by
        rw [List.mem_map] at hb; obtain ⟨_, _, rfl⟩ := hb; simp
      refine ⟨⟨hu, bs, hne, hbl, rfl, (fun h => by cases h), fun _ => ⟨?_, ?_⟩⟩,
        (syncChainDFA_accepts_iff incSyncDFA u hu bs hne hbl).mpr fun r hr => ?_⟩
      · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp [bs]),
          Option.some.injEq]
        simp only [bs, List.getElem_map, List.getElem_range]
        have h0 := (valLSB_eq_zero_iff (bitsLSB u.length 0)).mp
          (valLSB_bitsLSB u.length 0 (by omega))
        simpa using h0
      · rw [List.getLast?_eq_some_getLast hne, Option.some.injEq, List.getLast_eq_getElem hne]
        simp only [bs, List.length_map, List.length_range, List.getElem_map, List.getElem_range]
        have hm := (valLSB_eq_max_iff (bitsLSB u.length (2 ^ u.length - 1))).mp
          (by rw [valLSB_bitsLSB u.length _ (by omega), bitsLSB_length])
        simpa using hm
      · simp only [bs, List.length_map, List.length_range] at hr
        simp only [bs, List.getElem_map, List.getElem_range]
        exact (incSyncDFA_accepts_bitsLSB u.length r (r + 1) (by omega) hr).mpr rfl
  obtain ⟨P, _, _, D, hD⟩ := in2D2TA_union hz hpos
  refine ⟨P, inferInstance, inferInstance, D, fun u v => ?_⟩
  rw [hD u v]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨_, h⟩)
    · rfl
    · exact h
  · intro hv
    by_cases hu : u = []
    · subst hu; exact Or.inl ⟨rfl, hv⟩
    · exact Or.inr ⟨List.length_pos_iff.mpr hu, hv⟩

/-! ## Section 4: `Theorem 5` & `[CES17-E3]` Composition Non-Closure -/

/-- Relational composition `(R₁ ∘ R₂)(u, w) ↔ ∃ v, R₁ u v ∧ R₂ v w`. -/
def relComp {α : Type} (R₁ R₂ : List α → List α → Prop) (u w : List α) : Prop :=
  ∃ v, R₁ u v ∧ R₂ v w

/-- Strict exponential lower bound `2 ^ n < (counterWord n).length`. -/
theorem counterWord_length_gt_pow (n : ℕ) : 2 ^ n < (counterWord n).length := by
  rw [counterWord_length]
  have : 2 ^ n ≤ (n + 1) * 2 ^ n := Nat.le_mul_of_pos_left (2 ^ n) (Nat.succ_pos n)
  omega

/-- Pure-`ℕ` inequality: `m + 1 ≤ 2 ^ m` for every `m : ℕ`. -/
private theorem succ_le_two_pow (m : ℕ) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => decide
  | succ m ih => rw [Nat.pow_succ]; have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega

/-- Pure-`ℕ` dominance: for every `k : ℕ`, `n = 4 * (k + 8)` satisfies `((n + 2) * k + 3) ^ 2 < 2 ^ n`. -/
private theorem pow_gt_quad (k : ℕ) :
    let n := 4 * (k + 8)
    ((n + 2) * k + 3) ^ 2 < 2 ^ n := by
  intro n
  have hlin : ∀ x : ℕ, 4 * x + 22 ≤ 2 ^ (x + 5) := fun x => by
    induction x with
    | zero => decide
    | succ x ih => rw [show x + 1 + 5 = (x + 5) + 1 by omega, Nat.pow_succ]; omega
  set B := k + 3
  have hn_eq : n = 4 * (B + 5) := by omega
  have h1 : n + 2 ≤ 2 ^ (B + 5) := by have := hlin B; omega
  have h2 : B ≤ 2 ^ B := Nat.le_of_lt Nat.lt_two_pow_self
  have hbase : (n + 2) * k + 3 ≤ 2 ^ (2 * B + 5) := by
    calc (n + 2) * k + 3 ≤ (n + 2) * k + (n + 2) * 3 := by omega
      _ = (n + 2) * B := by rw [← Nat.mul_add]
      _ ≤ 2 ^ (B + 5) * 2 ^ B := Nat.mul_le_mul h1 h2
      _ = 2 ^ (2 * B + 5) := by rw [← Nat.pow_add]; congr 1; omega
  calc ((n + 2) * k + 3) ^ 2 ≤ (2 ^ (2 * B + 5)) ^ 2 := Nat.pow_le_pow_left hbase 2
    _ = 2 ^ (4 * B + 10) := by rw [← Nat.pow_mul]; congr 1; omega
    _ < 2 ^ n := Nat.pow_lt_pow_right (by decide) (by omega)

/-- **Formal `[CES17-E3]` erratum receipt:** For every state count `k ≥ 2` and every input length
`n ≥ 4`, the output length of the two-fold composition `E ∘ E` on a length-`n` input is strictly
smaller than BOTH `2 ^ (2 ^ (k * n))` (the manuscript's cited Kapoutsis bound) AND
`2 ^ ((m + 1) * 2 ^ m)` (`m = (n + 2) * k`, our `0`-BB `2A2TA` bound), proving that `E ∘ E` cannot
separate `2A2TA` via `Lemma 6`. -/
theorem erratum_E3_EE_fails_2A2TA {k n : ℕ} (hk : 2 ≤ k) (hn : 4 ≤ n) :
    let m := (n + 2) * k
    (counterWord (counterWord n).length).length < 2 ^ (2 ^ (k * n)) ∧
    2 ^ (2 ^ (k * n)) < 2 ^ ((m + 1) * 2 ^ m) := by
  intro m
  have hlin : ∀ t : ℕ, 4 ≤ t → t + 2 ≤ 2 ^ (t - 1) := fun t ht => by
    induction t with
    | zero => omega
    | succ t ih =>
        by_cases h4 : 4 ≤ t
        · have := ih h4
          rw [show t + 1 - 1 = (t - 1) + 1 by omega, Nat.pow_succ]; omega
        · have ht3 : t = 3 := by omega
          subst ht3; decide
  have hn_le : n + 2 ≤ 2 ^ (n - 1) := hlin n hn
  have hE1 : (counterWord n).length + 1 ≤ 2 ^ (2 * n - 1) := by
    rw [counterWord_length]
    have hpow : 2 ^ n ≥ 1 := Nat.one_le_two_pow
    calc (n + 1) * 2 ^ n + 1 + 1 ≤ (n + 1) * 2 ^ n + 2 ^ n := by
          have : 2 ≤ 2 ^ n := calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
          omega
      _ = (n + 2) * 2 ^ n := by rw [← Nat.succ_mul]
      _ ≤ 2 ^ (n - 1) * 2 ^ n := Nat.mul_le_mul_right _ hn_le
      _ = 2 ^ (2 * n - 1) := by rw [← Nat.pow_add]; congr 1; omega
  have hE2 : (counterWord (counterWord n).length).length < 2 ^ (2 ^ (2 * n)) := by
    rw [counterWord_length]
    have hpos : 1 ≤ 2 ^ (counterWord n).length := Nat.one_le_two_pow
    have hlt1 : ((counterWord n).length + 1) * 2 ^ (counterWord n).length + 1 <
        2 ^ (2 * n - 1 + 1) * 2 ^ (counterWord n).length := by
      have hmul := Nat.mul_le_mul_right (2 ^ (counterWord n).length) hE1
      rw [Nat.pow_succ]
      have : 2 ^ (2 * n - 1) * 2 * 2 ^ (counterWord n).length =
          2 ^ (2 * n - 1) * 2 ^ (counterWord n).length + 2 ^ (2 * n - 1) * 2 ^ (counterWord n).length := by
        rw [Nat.mul_two, Nat.add_mul]
      have hpos2 : 2 ≤ 2 ^ (2 * n - 1) * 2 ^ (counterWord n).length := by
        have h1 : 2 ≤ 2 ^ (2 * n - 1) := calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ (2 * n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        calc 2 ≤ 2 ^ (2 * n - 1) := h1
          _ = 2 ^ (2 * n - 1) * 1 := (Nat.mul_one _).symm
          _ ≤ 2 ^ (2 * n - 1) * 2 ^ (counterWord n).length := Nat.mul_le_mul_left _ hpos
      omega
    have hexp : 2 * n - 1 + 1 + (counterWord n).length ≤ 2 ^ (2 * n) := by
      have h2n_le : 2 * n + 1 ≤ 2 ^ (2 * n - 1) := by
        have h1 := hlin (2 * n - 1) (by omega)
        have h2 : 2 * n - 1 - 1 < 2 * n - 1 := by omega
        have h3 : 2 ^ (2 * n - 1 - 1) ≤ 2 ^ (2 * n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hpow2 : 2 ^ (2 * n) = 2 ^ (2 * n - 1) + 2 ^ (2 * n - 1) := by
        conv_lhs => rw [show 2 * n = (2 * n - 1) + 1 by omega]
        rw [Nat.pow_succ, Nat.mul_two]
      omega
    calc ((counterWord n).length + 1) * 2 ^ (counterWord n).length + 1
        < 2 ^ (2 * n - 1 + 1) * 2 ^ (counterWord n).length := hlt1
      _ = 2 ^ (2 * n - 1 + 1 + (counterWord n).length) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ (2 ^ (2 * n)) := Nat.pow_le_pow_right (by decide) hexp
  have hkn : 2 * n ≤ k * n := Nat.mul_le_mul_right n hk
  have hm_gt : k * n < m := by
    dsimp only [m]; rw [Nat.add_mul, Nat.mul_comm n k]; omega
  constructor
  · exact lt_of_lt_of_le hE2 (Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) hkn))
  · apply Nat.pow_lt_pow_right (by decide)
    calc 2 ^ (k * n) < 2 ^ m := Nat.pow_lt_pow_right (by decide) hm_gt
      _ ≤ (m + 1) * 2 ^ m := Nat.le_mul_of_pos_left _ (Nat.succ_pos m)

/-- **`Theorem 5` (`2D2TA`):** `E ∘ E ∉ 2D2TA`, so `2D2TA` is not closed under composition. -/
theorem theorem5_2D2TA_not_closed_comp :
    In2D2TA counterRel ∧ ¬ In2D2TA (relComp counterRel counterRel) := by
  refine ⟨lemma7_counterRel_in_2D2TA, ?_⟩
  rintro ⟨Q, _, _, D, hD⟩
  let k := Fintype.card Q
  let n := 4 * (k + 8)
  let u := List.replicate n CounterSym.b0
  let w := counterWord (counterWord n).length
  have hu : u.length = n := by simp [u]
  have hrel : ∀ w', relComp counterRel counterRel u w' ↔ w' = w := fun w' => by
    unfold relComp counterRel; simp [hu, w]
  have hacc : D.Accepts u w := (hD u w).mpr ((hrel w).mpr rfl)
  have huniq : ∀ w', D.Accepts u w' → w' = w := fun w' hw' => (hrel w').mp ((hD u w').mp hw')
  have hlt := lemma6_2D2TA_growth_bound D u w hacc huniq
  rw [hu] at hlt
  have hbound : ((n + 2) * k + 3) ^ ((n + 2) * k + 3) < w.length := by
    set x := (n + 2) * k + 3
    calc x ^ x ≤ (2 ^ x) ^ x := Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) x
      _ = 2 ^ (x ^ 2) := by rw [← Nat.pow_mul, Nat.pow_two]
      _ < 2 ^ (2 ^ n) := Nat.pow_lt_pow_right (by decide) (pow_gt_quad k)
      _ < 2 ^ (counterWord n).length := Nat.pow_lt_pow_right (by decide) (counterWord_length_gt_pow n)
      _ < w.length := counterWord_length_gt_pow (counterWord n).length
  exact lt_asymm hlt hbound

/-- **`Theorem 5` (`2N2TA`):** `E ∘ E ∉ 2N2TA`, so `2N2TA` is not closed under composition. -/
theorem theorem5_2N2TA_not_closed_comp :
    In2N2TA counterRel ∧ ¬ In2N2TA (relComp counterRel counterRel) := by
  refine ⟨in2D2TA_subset_in2N2TA lemma7_counterRel_in_2D2TA, ?_⟩
  rintro ⟨Q, _, _, N, hN⟩
  let k := Fintype.card Q
  let n := 4 * (k + 8)
  let u := List.replicate n CounterSym.b0
  let w := counterWord (counterWord n).length
  have hu : u.length = n := by simp [u]
  have hrel : ∀ w', relComp counterRel counterRel u w' ↔ w' = w := fun w' => by
    unfold relComp counterRel; simp [hu, w]
  have hacc : N.Accepts u w := (hN u w).mpr ((hrel w).mpr rfl)
  have huniq : ∀ w', N.Accepts u w' → w' = w := fun w' hw' => (hrel w').mp ((hN u w').mp hw')
  have hlt := lemma6_2N2TA_growth_bound N u w hacc huniq
  rw [hu] at hlt
  have hbound : 2 ^ (((n + 2) * k + 1) ^ 2) < w.length := by
    have hle : ((n + 2) * k + 1) ^ 2 ≤ ((n + 2) * k + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc 2 ^ (((n + 2) * k + 1) ^ 2) ≤ 2 ^ (((n + 2) * k + 3) ^ 2) := Nat.pow_le_pow_right (by decide) hle
      _ < 2 ^ (2 ^ n) := Nat.pow_lt_pow_right (by decide) (pow_gt_quad k)
      _ < 2 ^ (counterWord n).length := Nat.pow_lt_pow_right (by decide) (counterWord_length_gt_pow n)
      _ < w.length := counterWord_length_gt_pow (counterWord n).length
  exact lt_asymm hlt hbound

/-- **`Theorem 5` (`2A2TA`, repaired via triple composition `[CES17-E3]`):**
`E ∘ E ∘ E ∉ 2A2TA`, so `2A2TA` is not closed under composition (since `E ∈ 2D2TA ⊆ 2A2TA`, if
`2A2TA` were closed under binary composition then `E ∘ (E ∘ E)` would belong to `2A2TA`). -/
theorem theorem5_2A2TA_not_closed_comp :
    In2A2TA counterRel ∧
    ¬ In2A2TA (relComp counterRel (relComp counterRel counterRel)) ∧
    ¬ (∀ R₁ R₂ : List CounterSym → List CounterSym → Prop,
        In2A2TA R₁ → In2A2TA R₂ → In2A2TA (relComp R₁ R₂)) := by
  have hE : In2A2TA counterRel := in2D2TA_subset_in2A2TA lemma7_counterRel_in_2D2TA
  have hnot3 : ¬ In2A2TA (relComp counterRel (relComp counterRel counterRel)) := by
    rintro ⟨Q, _, _, A, hA⟩
    let k := Fintype.card Q
    let n := 4 * (k + 8)
    let m := (n + 2) * k
    let u := List.replicate n CounterSym.b0
    let w := counterWord (counterWord (counterWord n).length).length
    have hu : u.length = n := by simp [u]
    have hrel : ∀ w', relComp counterRel (relComp counterRel counterRel) u w' ↔ w' = w := fun w' => by
      unfold relComp counterRel; simp [hu, w]
    have hacc : A.Accepts u w := (hA u w).mpr ((hrel w).mpr rfl)
    have huniq : ∀ w', A.Accepts u w' → w' = w := fun w' hw' => (hrel w').mp ((hA u w').mp hw')
    have hlt := lemma6_2A2TA_growth_bound A u w hacc huniq
    rw [hu] at hlt
    have h2m : 2 * m < (m + 3) ^ 2 := by
      rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
    have hinner : (m + 1) * 2 ^ m < (counterWord (counterWord n).length).length := by
      calc (m + 1) * 2 ^ m ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul_right _ (succ_le_two_pow m)
        _ = 2 ^ (2 * m) := by rw [← Nat.pow_add, Nat.two_mul]
        _ < 2 ^ ((m + 3) ^ 2) := Nat.pow_lt_pow_right (by decide) h2m
        _ < 2 ^ (2 ^ n) := Nat.pow_lt_pow_right (by decide) (pow_gt_quad k)
        _ < 2 ^ (counterWord n).length := Nat.pow_lt_pow_right (by decide) (counterWord_length_gt_pow n)
        _ < (counterWord (counterWord n).length).length := counterWord_length_gt_pow (counterWord n).length
    have hbound : 2 ^ ((m + 1) * 2 ^ m) < w.length :=
      lt_trans (Nat.pow_lt_pow_right (by decide) hinner) (counterWord_length_gt_pow _)
    exact lt_asymm hlt hbound
  exact ⟨hE, hnot3, fun hcl => hnot3 (hcl counterRel _ hE (hcl counterRel counterRel hE hE))⟩

/-- **Bundled `Theorem 5` (Carton–Exibard–Serre 2017, Section 5.2):**
None of the three classes `2D2TA`, `2N2TA`, or `2A2TA` is closed under relational composition. -/
theorem theorem5_not_closed_composition :
    (¬ ∀ R₁ R₂ : List CounterSym → List CounterSym → Prop,
        In2D2TA R₁ → In2D2TA R₂ → In2D2TA (relComp R₁ R₂)) ∧
    (¬ ∀ R₁ R₂ : List CounterSym → List CounterSym → Prop,
        In2N2TA R₁ → In2N2TA R₂ → In2N2TA (relComp R₁ R₂)) ∧
    (¬ ∀ R₁ R₂ : List CounterSym → List CounterSym → Prop,
        In2A2TA R₁ → In2A2TA R₂ → In2A2TA (relComp R₁ R₂)) :=
  ⟨fun hcl => theorem5_2D2TA_not_closed_comp.2
      (hcl counterRel counterRel theorem5_2D2TA_not_closed_comp.1 theorem5_2D2TA_not_closed_comp.1),
   fun hcl => theorem5_2N2TA_not_closed_comp.2
      (hcl counterRel counterRel theorem5_2N2TA_not_closed_comp.1 theorem5_2N2TA_not_closed_comp.1),
   theorem5_2A2TA_not_closed_comp.2.2⟩

end PNP.CartonES17CompositionNonClosureTheorem
