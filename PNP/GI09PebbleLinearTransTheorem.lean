/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import PNP.GI09PebbleTwoWayCore
import PNP.Sipser80ConfigTreeCore
import PNP.Sipser80BackwardDFSCore

/-!
# Geffert–Ištoňová (2009) Linear Translations, Upward Collapses, and `60m` Complementation

This module proves Theorems 2–5 and Corollary 6 of Viliam Geffert and Ľubomíra Ištoňová,
*"Translation from Classical Two-Way Automata to Pebble Two-Way Automata"*,
*EPTCS* 3:131–140 (2009), `doi:10.4204/EPTCS.3.12`, with zero black boxes:

1. **Theorem 2 (`3m`-State `pebble-2FA → 2FA`, `Section 1`):**
   Every `m`-state `pebble-2NFA` (resp. `pebble-2DFA`) `M` over `α` translates to a `3m`-state
   classical `2NFA` (resp. `2DFA`) `pebbleToClassical M` over `SegSym α` satisfying
   `Accepts (segEncodeP w) ↔ M.Accepts w`.
2. **Theorem 3 (`5n`-State `2FA → pebble-2FA`, `Section 2`):**
   Every `n`-state classical `2NFA` (resp. `2DFA`) `N` over `SegSym α` translates to a `5n`-state
   `pebble-2NFA` (resp. `pebble-2DFA`) `classicalToPebble N` over `α` satisfying
   `Accepts w ↔ N.Accepts (segEncodeP w)`, covering all boundary pebble migrations including
   `⊢• ↔ ⊣•` on `w = ε`.
3. **Theorems 4 & 5 (Upward Collapses, `Section 3`):**
   Any `f(n)` determinization or complementation bound for classical `2NFA`s lifts directly to
   `5 * f(3 * m)` for `pebble-2NFA`s, preserving polynomial degree.
4. **Inline `(4n - 2)`-State Halting `2DFA` Complementation & Corollary 6 (`Section 4`):**
   Pre-eliminates stationary `d = 0` chains within `S = Q \ F` (`|S| = n₀ ≤ n - 1`), instantiates
   `PNP.Sipser80BackwardDFSCore.TreeLocalOps` over lexicographically ordered `(pos, p)`
   configurations, runs a computable `(4n₀ + 2) ≤ max 1 (4n - 2)`-state halting `2DFA` backward
   DFS verified lockstep against `PNP.Sipser80BackwardDFSCore.sipserDFS_visits_exact`, and
   composes with Theorems 2(b) & 3(b) to obtain alphabet-independent `≤ 60m`-state `pebble-2DFA`
   complementation (`Corollary 6`).
-/

set_option autoImplicit false

namespace PNP.GI09PebbleLinearTransTheorem

open PNP.RS59FiniteAutomataCore
open PNP.GI09PebbleTwoWayCore
open PNP.Sipser80ConfigTreeCore
open PNP.Sipser80BackwardDFSCore

/-! ## Section 1: Theorem 2 (`3m`-State `pebble-2FA → 2FA`) -/

/-- State space `Q ∪ Q_{+1} ∪ Q_{-1}` of cardinality `3 * |Q|` for Theorem 2. -/
inductive Trans2State (Q : Type) where
  -- Active simulation copy of `q ∈ Q`.
  | sim (q : Q)
  -- Passing-through state `q_{+1}` scanning right for the next segment's pseudo-pebble.
  | passR (q : Q)
  -- Passing-through state `q_{-1}` scanning left for the previous segment's pseudo-pebble.
  | passL (q : Q)
  deriving DecidableEq, Repr

/-- `Fintype` instance for `Trans2State Q`. -/
instance instFintypeTrans2State {Q : Type} [Fintype Q] : Fintype (Trans2State Q) :=
  Fintype.ofEquiv (Q × Fin 3)
    ⟨fun p => match p.2.val with | 0 => .sim p.1 | 1 => .passR p.1 | _ => .passL p.1,
     fun s => match s with
      | .sim q => (q, ⟨0, by omega⟩)
      | .passR q => (q, ⟨1, by omega⟩)
      | .passL q => (q, ⟨2, by omega⟩),
     fun p => by
       rcases p with ⟨q, ⟨v, hv⟩⟩
       match v with | 0 => rfl | 1 => rfl | 2 => rfl,
     fun s => by cases s <;> rfl⟩

/-- Exact state count `Fintype.card (Trans2State Q) = 3 * Fintype.card Q`. -/
theorem card_trans2State {Q : Type} [Fintype Q] :
    Fintype.card (Trans2State Q) = 3 * Fintype.card Q := by
  let e : Trans2State Q ≃ Q × Fin 3 :=
    ⟨fun s => match s with
      | .sim q => (q, ⟨0, by omega⟩)
      | .passR q => (q, ⟨1, by omega⟩)
      | .passL q => (q, ⟨2, by omega⟩),
     fun p => match p.2.val with | 0 => .sim p.1 | 1 => .passR p.1 | _ => .passL p.1,
     fun s => by cases s <;> rfl,
     fun p => by
       rcases p with ⟨q, ⟨v, hv⟩⟩
       match v with | 0 => rfl | 1 => rfl | 2 => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]

/-- Transition predicate of the `3m`-state classical `2FA` simulating a `Pebble2FA` `M` on
`⊢ P(w) ⊣` (Geffert–Ištoňová Theorem 2, items 1–8 and symmetric left rules). -/
def pebbleToClassicalDelta {Q α : Type} [DecidableEq Q] (M : Pebble2FA Q α) :
    Trans2State Q → TapeSym (SegSym α) → Trans2State Q → MoveDir → Bool
  | .sim q, s, .sim q', d =>
      let cell := decodeCell s
      M.delta q cell.1 cell.2 q' (PebbleMove.ofMoveDir d)
  | .sim q, s, .passR q', .right =>
      let cell := decodeCell s
      M.delta q cell.1 cell.2 q' .rightPeb
  | .sim q, s, .passL q', .left =>
      let cell := decodeCell s
      M.delta q cell.1 cell.2 q' .leftPeb
  | .passR q, s, .passR q', .right =>
      decide (q' = q) && !(decodeCell s).2
  | .passR q, s, .sim q', .stay =>
      decide (q' = q) &&
        match s with
        | .sym (.boxed _) => true
        | .rightEnd => true
        | _ => false
  | .passL q, s, .passL q', .left =>
      decide (q' = q) && !(decodeCell s).2
  | .passL q, s, .sim q', .stay =>
      decide (q' = q) &&
        match s with
        | .sym (.boxed _) => true
        | .leftEnd => true
        | _ => false
  | _, _, _, _ => false

/-- The `3m`-state classical `2FA` simulating `M : Pebble2FA Q α` on `P(w)`. -/
def pebbleToClassical {Q α : Type} [DecidableEq Q] (M : Pebble2FA Q α) :
    Classical2FA (Trans2State Q) (SegSym α) where
  start := .sim M.start
  accept := fun s => match s with | .sim q => M.accept q | _ => false
  delta := pebbleToClassicalDelta M
  validLeft q q' := by
    cases q <;> cases q' <;>
      simp [pebbleToClassicalDelta, decodeCell, PebbleMove.ofMoveDir,
        (M.validLeft _ _ _).1, (M.validLeft _ _ _).2]
  validRight q q' := by
    cases q <;> cases q' <;>
      simp [pebbleToClassicalDelta, decodeCell, PebbleMove.ofMoveDir,
        (M.validRight _ _ _).1, (M.validRight _ _ _).2]

/-- **Theorem 2(b):** `pebbleToClassical` preserves determinism. -/
theorem pebbleToClassical_isDet {Q α : Type} [DecidableEq Q] {M : Pebble2FA Q α}
    (hDet : M.IsDet) : (pebbleToClassical M).IsDet := by
  intro q s q₁ d₁ q₂ d₂ h1 h2
  cases q with
  | sim q0 =>
      have hLift : ∀ s' d, pebbleToClassicalDelta M (.sim q0) s s' d = true →
          ∃ q' dM, M.delta q0 (decodeCell s).1 (decodeCell s).2 q' dM = true ∧
            ((s' = .sim q' ∧ dM = PebbleMove.ofMoveDir d) ∨
             (s' = .passR q' ∧ d = .right ∧ dM = .rightPeb) ∨
             (s' = .passL q' ∧ d = .left ∧ dM = .leftPeb)) := by
        intro s' d hs'
        cases s' <;> cases d <;> simp only [pebbleToClassicalDelta] at hs'
        all_goals try exact False.elim (Bool.false_ne_true hs')
        · exact ⟨_, .left, hs', Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨_, .stay, hs', Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨_, .right, hs', Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨_, .rightPeb, hs', Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
        · exact ⟨_, .leftPeb, hs', Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)⟩
      obtain ⟨r₁, dm₁, hm₁, hc₁⟩ := hLift q₁ d₁ h1
      obtain ⟨r₂, dm₂, hm₂, hc₂⟩ := hLift q₂ d₂ h2
      obtain ⟨hr, hdm⟩ := hDet q0 (decodeCell s).1 (decodeCell s).2 r₁ dm₁ r₂ dm₂ hm₁ hm₂
      subst hr; subst hdm
      rcases hc₁ with ⟨rfl, he1⟩ | ⟨rfl, rfl, he1⟩ | ⟨rfl, rfl, he1⟩ <;>
      rcases hc₂ with ⟨rfl, he2⟩ | ⟨rfl, rfl, he2⟩ | ⟨rfl, rfl, he2⟩
      · cases d₁ <;> cases d₂ <;> simp [PebbleMove.ofMoveDir] at he1 he2 <;>
          first | exact ⟨rfl, rfl⟩ | (rw [he1] at he2; cases he2)
      · cases d₁ <;> rw [he1] at he2 <;> cases he2
      · cases d₁ <;> rw [he1] at he2 <;> cases he2
      · cases d₂ <;> rw [he1] at he2 <;> cases he2
      · exact ⟨rfl, rfl⟩
      · rw [he1] at he2; cases he2
      · cases d₂ <;> rw [he1] at he2 <;> cases he2
      · rw [he1] at he2; cases he2
      · exact ⟨rfl, rfl⟩
  | passR q0 =>
      cases q₁ <;> cases d₁ <;> simp only [pebbleToClassical, pebbleToClassicalDelta] at h1
      all_goals try exact False.elim (Bool.false_ne_true h1)
      · cases q₂ <;> cases d₂ <;> simp only [pebbleToClassical, pebbleToClassicalDelta] at h2
        all_goals try exact False.elim (Bool.false_ne_true h2)
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
          exact ⟨by rw [h1.1, h2.1], rfl⟩
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
          cases s with
          | leftEnd => simp at h1
          | rightEnd => simp [decodeCell] at h2
          | sym x => cases x <;> simp [decodeCell] at h1 h2
      · cases q₂ <;> cases d₂ <;> simp only [pebbleToClassical, pebbleToClassicalDelta] at h2
        all_goals try exact False.elim (Bool.false_ne_true h2)
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
          cases s with
          | leftEnd => simp at h2
          | rightEnd => simp [decodeCell] at h1
          | sym x => cases x <;> simp [decodeCell] at h1 h2
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
          exact ⟨by rw [h1.1, h2.1], rfl⟩
  | passL q0 =>
      cases q₁ <;> cases d₁ <;> simp only [pebbleToClassical, pebbleToClassicalDelta] at h1
      all_goals try exact False.elim (Bool.false_ne_true h1)
      · cases q₂ <;> cases d₂ <;> simp only [pebbleToClassical, pebbleToClassicalDelta] at h2
        all_goals try exact False.elim (Bool.false_ne_true h2)
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
          exact ⟨by rw [h1.1, h2.1], rfl⟩
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
          cases s with
          | leftEnd => simp [decodeCell] at h2
          | rightEnd => simp at h1
          | sym x => cases x <;> simp [decodeCell] at h1 h2
      · cases q₂ <;> cases d₂ <;> simp only [pebbleToClassical, pebbleToClassicalDelta] at h2
        all_goals try exact False.elim (Bool.false_ne_true h2)
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
          cases s with
          | leftEnd => simp [decodeCell] at h1
          | rightEnd => simp at h2
          | sym x => cases x <;> simp [decodeCell] at h1 h2
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at h1 h2
          exact ⟨by rw [h1.1, h2.1], rfl⟩

/-- Forward passing-through run for `passR q`: starting at any flat index in
`(flatIdx w p p, flatIdx w (p + 1) (p + 1)]`, `passR q` scans right to
`(.sim q, flatIdx w (p + 1) (p + 1))`. -/
theorem passR_reach {Q α : Type} [DecidableEq Q] (M : Pebble2FA Q α) (w : List α)
    (q : Q) (p : Fin (w.length + 2)) (hp : p.val + 1 < w.length + 2) :
    ∀ (d : ℕ) (idx : Fin ((segEncodeP w).length + 2)),
      (flatIdx w p p).val < idx.val →
      idx.val + d = (flatIdx w ⟨p.val + 1, hp⟩ ⟨p.val + 1, hp⟩).val →
      (pebbleToClassical M).Reach (segEncodeP w) (.passR q, idx)
        (.sim q, flatIdx w ⟨p.val + 1, hp⟩ ⟨p.val + 1, hp⟩) := by
  intro d
  induction d with
  | zero =>
      intro idx _ heq
      have hidx : idx = flatIdx w ⟨p.val + 1, hp⟩ ⟨p.val + 1, hp⟩ := Fin.ext (by omega)
      subst hidx
      refine .single ⟨.stay, ?_, rfl⟩
      dsimp only [pebbleToClassical, pebbleToClassicalDelta]
      rw [tapeSymAt_segEncodeP, decide_eq_true rfl]
      simp only [Bool.true_and]
      have hne0 : (⟨p.val + 1, hp⟩ : Fin (w.length + 2)).val ≠ 0 := by simp
      unfold tapeSymAt
      simp only [hne0, ↓reduceDIte]
      split_ifs <;> rfl
  | succ d ih =>
      intro idx hlo heq
      have hlt : idx.val < (flatIdx w ⟨p.val + 1, hp⟩ ⟨p.val + 1, hp⟩).val := by omega
      have hnp : (decodeCell (tapeSymAt (segEncodeP w) idx)).2 = false :=
        no_peb_between_right w p hp idx hlo hlt
      have hnxt_lt : idx.val + 1 < (segEncodeP w).length + 2 := by
        have := (flatIdx w ⟨p.val + 1, hp⟩ ⟨p.val + 1, hp⟩).isLt; omega
      have hstep : (pebbleToClassical M).Step (segEncodeP w) (.passR q, idx)
          (.passR q, ⟨idx.val + 1, hnxt_lt⟩) := by
        refine ⟨.right, ?_, by simp [applyMove, hnxt_lt]⟩
        dsimp only [pebbleToClassical, pebbleToClassicalDelta]
        simp [hnp]
      exact .head hstep (ih ⟨idx.val + 1, hnxt_lt⟩ (by dsimp only; omega) (by dsimp only; omega))

/-- Forward passing-through run for `passL q`: starting at any flat index in
`[flatIdx w (p - 1) (p - 1), flatIdx w p p)`, `passL q` scans left to
`(.sim q, flatIdx w (p - 1) (p - 1))`. -/
theorem passL_reach {Q α : Type} [DecidableEq Q] (M : Pebble2FA Q α) (w : List α)
    (q : Q) (p : Fin (w.length + 2)) (hp : 0 < p.val) :
    ∀ (d : ℕ) (idx : Fin ((segEncodeP w).length + 2)),
      idx.val < (flatIdx w p p).val →
      (flatIdx w ⟨p.val - 1, by omega⟩ ⟨p.val - 1, by omega⟩).val + d = idx.val →
      (pebbleToClassical M).Reach (segEncodeP w) (.passL q, idx)
        (.sim q, flatIdx w ⟨p.val - 1, by omega⟩ ⟨p.val - 1, by omega⟩) := by
  intro d
  induction d with
  | zero =>
      intro idx _ heq
      have hidx : idx = flatIdx w ⟨p.val - 1, by omega⟩ ⟨p.val - 1, by omega⟩ :=
        Fin.ext (by omega)
      rw [hidx]
      refine .single ⟨.stay, ?_, rfl⟩
      dsimp only [pebbleToClassical, pebbleToClassicalDelta]
      rw [tapeSymAt_segEncodeP, decide_eq_true rfl]
      simp only [Bool.true_and]
      have hlt_last : p.val - 1 ≤ w.length := by
        have := p.isLt; omega
      unfold tapeSymAt
      by_cases hz : p.val - 1 = 0
      · simp only [hz, ↓reduceDIte]; rfl
      · simp only [hz, hlt_last, ↓reduceDIte]; rfl
  | succ d ih =>
      intro idx hhi heq
      have hlo : (flatIdx w ⟨p.val - 1, by omega⟩ ⟨p.val - 1, by omega⟩).val < idx.val := by omega
      have hnp : (decodeCell (tapeSymAt (segEncodeP w) idx)).2 = false :=
        no_peb_between_left w p hp idx hlo hhi
      have hne0 : idx.val ≠ 0 := by omega
      have hstep : (pebbleToClassical M).Step (segEncodeP w) (.passL q, idx)
          (.passL q, ⟨idx.val - 1, by omega⟩) := by
        refine ⟨.left, ?_, by simp [applyMove, hne0]⟩
        dsimp only [pebbleToClassical, pebbleToClassicalDelta]
        simp [hnp]
      exact .head hstep (ih ⟨idx.val - 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega))

/-- Forced-trajectory lemma for `passR q`: any `k`-step path from `(.passR q, idx)` (strictly
after `(p, p)` and `≤ (p + 1, p + 1)`) to a `.sim` configuration must pass through
`(.sim q, flatIdx w (p + 1) (p + 1))` with strictly fewer remaining steps. -/
theorem passR_forced {Q α : Type} [DecidableEq Q] (M : Pebble2FA Q α) (w : List α)
    (q qEnd : Q) (p : Fin (w.length + 2)) (hp : p.val + 1 < w.length + 2)
    (idxEnd : Fin ((segEncodeP w).length + 2)) :
    ∀ (k : ℕ) (idx : Fin ((segEncodeP w).length + 2)),
      (flatIdx w p p).val < idx.val →
      idx.val ≤ (flatIdx w ⟨p.val + 1, hp⟩ ⟨p.val + 1, hp⟩).val →
      (pebbleToClassical M).ReachIn (segEncodeP w) k (.passR q, idx) (.sim qEnd, idxEnd) →
      ∃ k' < k, (pebbleToClassical M).ReachIn (segEncodeP w) k'
        (.sim q, flatIdx w ⟨p.val + 1, hp⟩ ⟨p.val + 1, hp⟩) (.sim qEnd, idxEnd) := by
  intro k
  induction k with
  | zero => intro idx _ _ hr; cases hr
  | succ k ih =>
      intro idx hlo hhi hr
      cases hr with
      | step hst hrest =>
          rename_i c₂
          rcases c₂ with ⟨s₂, idx₂⟩
          rcases hst with ⟨d, hd, hm⟩
          dsimp only [pebbleToClassical] at hd
          by_cases heq : idx.val = (flatIdx w ⟨p.val + 1, hp⟩ ⟨p.val + 1, hp⟩).val
          · have hidx : idx = flatIdx w ⟨p.val + 1, hp⟩ ⟨p.val + 1, hp⟩ := Fin.ext heq
            rw [hidx] at hd hm
            have hpeb : (decodeCell (tapeSymAt (segEncodeP w)
                (flatIdx w ⟨p.val + 1, hp⟩ ⟨p.val + 1, hp⟩))).2 = true := by
              rw [tapeSymAt_segEncodeP, decodeCell_encodeCell, decide_eq_true rfl]
            cases s₂ <;> cases d <;> simp only [pebbleToClassicalDelta] at hd
            all_goals try exact False.elim (Bool.false_ne_true hd)
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
              cases hm
              rw [hd.1] at hrest
              exact ⟨k, Nat.lt_succ_self k, hrest⟩
            · simp [hpeb] at hd
          · have hlt : idx.val < (flatIdx w ⟨p.val + 1, hp⟩ ⟨p.val + 1, hp⟩).val := by omega
            have hnp : (decodeCell (tapeSymAt (segEncodeP w) idx)).2 = false :=
              no_peb_between_right w p hp idx hlo hlt
            cases s₂ <;> cases d <;> simp only [pebbleToClassicalDelta] at hd
            all_goals try exact False.elim (Bool.false_ne_true hd)
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
              cases hsym : tapeSymAt (segEncodeP w) idx with
              | leftEnd => rw [hsym] at hd; simp at hd
              | rightEnd => rw [hsym] at hnp; simp [decodeCell] at hnp
              | sym x =>
                  cases x <;> rw [hsym] at hd hnp
                  all_goals simp [decodeCell] at hd hnp
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
              simp only [applyMove] at hm
              by_cases hlt' : idx.val + 1 < (segEncodeP w).length + 2
              · simp only [hlt', ↓reduceDIte, Option.some.injEq] at hm
                subst hm
                rw [hd.1] at hrest
                obtain ⟨k', hk', hr'⟩ := ih ⟨idx.val + 1, hlt'⟩ (by dsimp only; omega)
                  (by dsimp only; omega) hrest
                exact ⟨k', by omega, hr'⟩
              · simp [hlt'] at hm

/-- Symmetric forced-trajectory lemma for `passL q`. -/
theorem passL_forced {Q α : Type} [DecidableEq Q] (M : Pebble2FA Q α) (w : List α)
    (q qEnd : Q) (p : Fin (w.length + 2)) (hp : 0 < p.val)
    (idxEnd : Fin ((segEncodeP w).length + 2)) :
    ∀ (k : ℕ) (idx : Fin ((segEncodeP w).length + 2)),
      (flatIdx w ⟨p.val - 1, by omega⟩ ⟨p.val - 1, by omega⟩).val ≤ idx.val →
      idx.val < (flatIdx w p p).val →
      (pebbleToClassical M).ReachIn (segEncodeP w) k (.passL q, idx) (.sim qEnd, idxEnd) →
      ∃ k' < k, (pebbleToClassical M).ReachIn (segEncodeP w) k'
        (.sim q, flatIdx w ⟨p.val - 1, by omega⟩ ⟨p.val - 1, by omega⟩) (.sim qEnd, idxEnd) := by
  intro k
  induction k with
  | zero => intro idx _ _ hr; cases hr
  | succ k ih =>
      intro idx hlo hhi hr
      cases hr with
      | step hst hrest =>
          rename_i c₂
          rcases c₂ with ⟨s₂, idx₂⟩
          rcases hst with ⟨d, hd, hm⟩
          dsimp only [pebbleToClassical] at hd
          by_cases heq : idx.val = (flatIdx w ⟨p.val - 1, by omega⟩ ⟨p.val - 1, by omega⟩).val
          · have hidx : idx = flatIdx w ⟨p.val - 1, by omega⟩ ⟨p.val - 1, by omega⟩ := Fin.ext heq
            rw [hidx] at hd hm
            have hpeb : (decodeCell (tapeSymAt (segEncodeP w)
                (flatIdx w ⟨p.val - 1, by omega⟩ ⟨p.val - 1, by omega⟩))).2 = true := by
              rw [tapeSymAt_segEncodeP, decodeCell_encodeCell, decide_eq_true rfl]
            cases s₂ <;> cases d <;> simp only [pebbleToClassicalDelta] at hd
            all_goals try exact False.elim (Bool.false_ne_true hd)
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
              cases hm
              rw [hd.1] at hrest
              exact ⟨k, Nat.lt_succ_self k, hrest⟩
            · simp [hpeb] at hd
          · have hgt : (flatIdx w ⟨p.val - 1, by omega⟩ ⟨p.val - 1, by omega⟩).val < idx.val := by
              omega
            have hnp : (decodeCell (tapeSymAt (segEncodeP w) idx)).2 = false :=
              no_peb_between_left w p hp idx hgt hhi
            cases s₂ <;> cases d <;> simp only [pebbleToClassicalDelta] at hd
            all_goals try exact False.elim (Bool.false_ne_true hd)
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
              cases hsym : tapeSymAt (segEncodeP w) idx with
              | leftEnd => rw [hsym] at hnp; simp [decodeCell] at hnp
              | rightEnd => rw [hsym] at hd; simp at hd
              | sym x =>
                  cases x <;> rw [hsym] at hd hnp
                  all_goals simp [decodeCell] at hd hnp
            · simp only [Bool.and_eq_true, decide_eq_true_eq] at hd
              simp only [applyMove] at hm
              by_cases hz : idx.val = 0
              · simp [hz] at hm
              · simp only [hz, ↓reduceDIte, Option.some.injEq] at hm
                subst hm
                rw [hd.1] at hrest
                obtain ⟨k', hk', hr'⟩ := ih ⟨idx.val - 1, by omega⟩ (by dsimp only; omega)
                  (by dsimp only; omega) hrest
                exact ⟨k', by omega, hr'⟩

/-- Main simulation claim of Theorem 2: `M` reaches `(q, h, p)` from `(q₀, h₀, p₀)` on `w` iff
`pebbleToClassical M` reaches `(.sim q, flatIdx w p h)` from `(.sim q₀, flatIdx w p₀ h₀)` on
`P(w)`. -/
theorem pebbleToClassical_reach_iff {Q α : Type} [DecidableEq Q] (M : Pebble2FA Q α) (w : List α)
    (q₀ q : Q) (h₀ p₀ h p : Fin (w.length + 2)) :
    (pebbleToClassical M).Reach (segEncodeP w) (.sim q₀, flatIdx w p₀ h₀) (.sim q, flatIdx w p h) ↔
      M.Reach w (q₀, h₀, p₀) (q, h, p) := by
  constructor
  · intro hR
    rw [Classical2FA.reach_iff_exists_reachIn] at hR
    obtain ⟨k, hk⟩ := hR
    have hstrong : ∀ k (q₁ : Q) (h₁ p₁ : Fin (w.length + 2)) (cEnd : Trans2State Q × Fin ((segEncodeP w).length + 2)),
        cEnd = (.sim q, flatIdx w p h) →
        (pebbleToClassical M).ReachIn (segEncodeP w) k
          (.sim q₁, flatIdx w p₁ h₁) cEnd →
        M.Reach w (q₁, h₁, p₁) (q, h, p) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
          intro q₁ h₁ p₁ cEnd hcEnd hr
          cases hr with
          | zero _ =>
              have hqeq : q₁ = q := by
                have := congrArg Prod.fst hcEnd; cases this; rfl
              have hidx : flatIdx w p₁ h₁ = flatIdx w p h := congrArg Prod.snd hcEnd
              have hp_eq : p₁ = p := by
                have := congrArg (unflatP w) hidx
                simpa [unflatP_flatIdx] using this
              have hh_eq : h₁ = h := by
                have := congrArg (unflatH w) hidx
                simpa [unflatH_flatIdx] using this
              subst hqeq; subst hp_eq; subst hh_eq; exact .refl
          | step hst hrest =>
              rename_i k₀ c₂
              subst hcEnd
              rcases c₂ with ⟨s₂, idx₂⟩
              rcases hst with ⟨d, hd, hm⟩
              dsimp only [pebbleToClassical] at hd
              rw [tapeSymAt_segEncodeP] at hd
              cases s₂ with
              | sim q₂ =>
                  dsimp only [pebbleToClassicalDelta] at hd
                  rw [decodeCell_encodeCell] at hd
                  obtain ⟨h₂, hh₂⟩ : ∃ h₂ : Fin (w.length + 2),
                      applyMove h₁ d = some h₂ ∧ idx₂ = flatIdx w p₁ h₂ := by
                    obtain ⟨hp', hpm⟩ := M.applyPebbleMove_of_delta w hd
                    cases d <;> simp only [PebbleMove.ofMoveDir, applyPebbleMove] at hpm
                    · by_cases hz : h₁.val = 0
                      · simp [hz] at hpm
                      · have hm1 : applyMove h₁ .left = some ⟨h₁.val - 1, by omega⟩ := by
                          simp [applyMove, hz]
                        have hm2 := applyMove_flatIdx_within w p₁ h₁ _ .left hm1
                        rw [hm] at hm2; cases hm2
                        exact ⟨⟨h₁.val - 1, by omega⟩, hm1, rfl⟩
                    · simp [applyMove] at hm; exact ⟨h₁, rfl, hm.symm⟩
                    · by_cases hr' : h₁.val + 1 < w.length + 2
                      · have hm1 : applyMove h₁ .right = some ⟨h₁.val + 1, hr'⟩ := by
                          simp [applyMove, hr']
                        have hm2 := applyMove_flatIdx_within w p₁ h₁ _ .right hm1
                        rw [hm] at hm2; cases hm2
                        exact ⟨⟨h₁.val + 1, hr'⟩, hm1, rfl⟩
                      · simp [hr'] at hpm
                  rcases hh₂ with ⟨hm1, rfl⟩
                  have hMstep : M.Step w (q₁, h₁, p₁) (q₂, h₂, p₁) := by
                    refine ⟨PebbleMove.ofMoveDir d, hd, ?_⟩
                    cases d <;> simp only [applyMove, PebbleMove.ofMoveDir, applyPebbleMove] at hm1 ⊢
                    · by_cases hz : h₁.val = 0
                      · simp [hz] at hm1
                      · simp only [hz, ↓reduceDIte, Option.some.injEq] at hm1 ⊢
                        exact Prod.ext hm1 rfl
                    · simp only [Option.some.injEq] at hm1 ⊢
                      exact Prod.ext hm1 rfl
                    · by_cases hr' : h₁.val + 1 < w.length + 2
                      · simp only [hr', ↓reduceDIte, Option.some.injEq] at hm1 ⊢
                        exact Prod.ext hm1 rfl
                      · simp [hr'] at hm1
                  exact .head hMstep (ih k₀ (Nat.lt_succ_self k₀) q₂ h₂ p₁ _ rfl hrest)
              | passR q₂ =>
                  cases d <;> simp only [pebbleToClassicalDelta] at hd
                  all_goals try exact False.elim (Bool.false_ne_true hd)
                  rw [decodeCell_encodeCell] at hd
                  obtain ⟨hp', hpm⟩ := M.applyPebbleMove_of_delta w hd
                  simp only [applyPebbleMove] at hpm
                  by_cases hpeb : h₁ = p₁
                  · subst hpeb
                    simp only [↓reduceDIte] at hpm
                    by_cases hlt : h₁.val + 1 < w.length + 2
                    · have hMstep : M.Step w (q₁, h₁, h₁)
                          (q₂, ⟨h₁.val + 1, hlt⟩, ⟨h₁.val + 1, hlt⟩) :=
                        ⟨.rightPeb, hd, by simp [applyPebbleMove, hlt]⟩
                      have hidx2_val : idx₂.val = (flatIdx w h₁ h₁).val + 1 := by
                        simp only [applyMove, flatIdx_val] at hm
                        by_cases hlt2 : h₁.val * (w.length + 2) + h₁.val + 1 < (segEncodeP w).length + 2
                        · simp only [hlt2, ↓reduceDIte, Option.some.injEq] at hm
                          subst hm; rfl
                        · simp [hlt2] at hm
                      have hlo : (flatIdx w h₁ h₁).val < idx₂.val := by omega
                      have hhi : idx₂.val ≤
                          (flatIdx w ⟨h₁.val + 1, hlt⟩ ⟨h₁.val + 1, hlt⟩).val := by
                        rw [hidx2_val]
                        simp only [flatIdx_val, Nat.add_mul, Nat.one_mul]
                        omega
                      obtain ⟨k', hk', hr'⟩ := passR_forced M w q₂ q h₁ hlt (flatIdx w p h)
                        k₀ idx₂ hlo hhi hrest
                      exact .head hMstep
                        (ih k' (by omega) q₂ ⟨h₁.val + 1, hlt⟩ ⟨h₁.val + 1, hlt⟩ _ rfl hr')
                    · simp [hlt] at hpm
                  · simp [hpeb] at hpm
              | passL q₂ =>
                  cases d <;> simp only [pebbleToClassicalDelta] at hd
                  all_goals try exact False.elim (Bool.false_ne_true hd)
                  rw [decodeCell_encodeCell] at hd
                  obtain ⟨hp', hpm⟩ := M.applyPebbleMove_of_delta w hd
                  simp only [applyPebbleMove] at hpm
                  by_cases hpeb : h₁ = p₁
                  · subst hpeb
                    simp only [↓reduceDIte] at hpm
                    by_cases hz : h₁.val = 0
                    · simp [hz] at hpm
                    · have hpos : 0 < h₁.val := by omega
                      have hMstep : M.Step w (q₁, h₁, h₁)
                          (q₂, ⟨h₁.val - 1, by omega⟩, ⟨h₁.val - 1, by omega⟩) :=
                        ⟨.leftPeb, hd, by simp [applyPebbleMove, hz]⟩
                      have hidx2_val : idx₂.val = (flatIdx w h₁ h₁).val - 1 := by
                        simp only [applyMove, flatIdx_val] at hm
                        by_cases hz2 : h₁.val * (w.length + 2) + h₁.val = 0
                        · simp [hz2] at hm
                        · simp only [hz2, ↓reduceDIte, Option.some.injEq] at hm
                          subst hm; rfl
                      have hhi : idx₂.val < (flatIdx w h₁ h₁).val := by
                        have hgt0 : 0 < (flatIdx w h₁ h₁).val := by
                          simp only [flatIdx_val]; omega
                        omega
                      have hlo : (flatIdx w ⟨h₁.val - 1, by omega⟩ ⟨h₁.val - 1, by omega⟩).val ≤
                          idx₂.val := by
                        rw [hidx2_val]
                        simp only [flatIdx_val]
                        have hsub : h₁.val = (h₁.val - 1) + 1 := by omega
                        conv_rhs => rw [hsub, Nat.add_mul, Nat.one_mul]
                        omega
                      obtain ⟨k', hk', hr'⟩ := passL_forced M w q₂ q h₁ hpos (flatIdx w p h)
                        k₀ idx₂ hlo hhi hrest
                      exact .head hMstep (ih k' (by omega) q₂ ⟨h₁.val - 1, by omega⟩
                        ⟨h₁.val - 1, by omega⟩ _ rfl hr')
                  · simp [hpeb] at hpm
    exact hstrong k q₀ h₀ p₀ _ rfl hk
  · intro hR
    have haux : ∀ {c₁ c₂ : Pebble2FA.Cfg Q (w.length + 2)},
        M.Reach w c₁ c₂ →
        (pebbleToClassical M).Reach (segEncodeP w)
          (.sim c₁.1, flatIdx w c₁.2.2 c₁.2.1) (.sim c₂.1, flatIdx w c₂.2.2 c₂.2.1) := by
      intro c₁ c₂ hreach
      induction hreach with
      | refl => exact .refl
      | @tail ca cb _ hst ih =>
          rcases ca with ⟨qa, ha, pa⟩
          rcases cb with ⟨qb, hb, pb⟩
          rcases hst with ⟨d, hd, hm⟩
          dsimp only at hd hm
          refine ih.trans ?_
          cases d with
          | left =>
              simp only [applyPebbleMove] at hm
              by_cases hz : ha.val = 0
              · simp [hz] at hm
              · simp only [hz, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hm
                rcases hm with ⟨rfl, rfl⟩
                have hm' := applyMove_flatIdx_within w pa ha ⟨ha.val - 1, by omega⟩ .left
                  (by simp [applyMove, hz])
                exact .single ⟨.left, by
                  dsimp only [pebbleToClassical, pebbleToClassicalDelta]
                  rw [tapeSymAt_segEncodeP, decodeCell_encodeCell]; exact hd, hm'⟩
          | stay =>
              simp only [applyPebbleMove, Option.some.injEq, Prod.mk.injEq] at hm
              rcases hm with ⟨rfl, rfl⟩
              exact .single ⟨.stay, by
                dsimp only [pebbleToClassical, pebbleToClassicalDelta]
                rw [tapeSymAt_segEncodeP, decodeCell_encodeCell]; exact hd, rfl⟩
          | right =>
              simp only [applyPebbleMove] at hm
              by_cases hr' : ha.val + 1 < w.length + 2
              · simp only [hr', ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hm
                rcases hm with ⟨rfl, rfl⟩
                have hm' := applyMove_flatIdx_within w pa ha ⟨ha.val + 1, hr'⟩ .right
                  (by simp [applyMove, hr'])
                exact .single ⟨.right, by
                  dsimp only [pebbleToClassical, pebbleToClassicalDelta]
                  rw [tapeSymAt_segEncodeP, decodeCell_encodeCell]; exact hd, hm'⟩
              · simp [hr'] at hm
          | rightPeb =>
              simp only [applyPebbleMove] at hm
              by_cases hpeb : ha = pa
              · subst hpeb
                simp only [↓reduceDIte] at hm
                by_cases hlt : ha.val + 1 < w.length + 2
                · simp only [hlt, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hm
                  rcases hm with ⟨rfl, rfl⟩
                  have hlt1 : (flatIdx w ha ha).val + 1 < (segEncodeP w).length + 2 := by
                    have hlt2 := (flatIdx w ⟨ha.val + 1, hlt⟩ ⟨ha.val + 1, hlt⟩).isLt
                    simp only [flatIdx_val, Nat.add_mul, Nat.one_mul] at hlt2 ⊢
                    omega
                  have hstep1 : (pebbleToClassical M).Step (segEncodeP w)
                      (.sim qa, flatIdx w ha ha) (.passR qb, ⟨(flatIdx w ha ha).val + 1, hlt1⟩) := by
                    refine ⟨.right, ?_, ?_⟩
                    · dsimp only [pebbleToClassical, pebbleToClassicalDelta]
                      rw [tapeSymAt_segEncodeP, decodeCell_encodeCell]; exact hd
                    · simp only [applyMove, flatIdx_val] at hlt1 ⊢
                      simp only [hlt1, ↓reduceDIte]
                  have hdiff : (flatIdx w ha ha).val + 1 + (w.length + 2) =
                      (flatIdx w ⟨ha.val + 1, hlt⟩ ⟨ha.val + 1, hlt⟩).val := by
                    simp only [flatIdx_val, Nat.add_mul, Nat.one_mul]; omega
                  exact .head hstep1 (passR_reach M w qb ha hlt (w.length + 2)
                    ⟨(flatIdx w ha ha).val + 1, hlt1⟩ (by dsimp only; omega) hdiff)
                · simp [hlt] at hm
              · simp [hpeb] at hm
          | leftPeb =>
              simp only [applyPebbleMove] at hm
              by_cases hpeb : ha = pa
              · subst hpeb
                simp only [↓reduceDIte] at hm
                by_cases hz : ha.val = 0
                · simp [hz] at hm
                · simp only [hz, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hm
                  rcases hm with ⟨rfl, rfl⟩
                  have hpos : 0 < ha.val := by omega
                  have hne0 : (flatIdx w ha ha).val ≠ 0 := by simp only [flatIdx_val]; omega
                  have hstep1 : (pebbleToClassical M).Step (segEncodeP w)
                      (.sim qa, flatIdx w ha ha) (.passL qb, ⟨(flatIdx w ha ha).val - 1, by omega⟩) := by
                    refine ⟨.left, ?_, ?_⟩
                    · dsimp only [pebbleToClassical, pebbleToClassicalDelta]
                      rw [tapeSymAt_segEncodeP, decodeCell_encodeCell]; exact hd
                    · simp only [applyMove, flatIdx_val] at hne0 ⊢
                      simp only [hne0, ↓reduceDIte]
                  have hdiff : (flatIdx w ⟨ha.val - 1, by omega⟩ ⟨ha.val - 1, by omega⟩).val +
                      (w.length + 2) = (flatIdx w ha ha).val - 1 := by
                    simp only [flatIdx_val]
                    have hsub : ha.val = (ha.val - 1) + 1 := by omega
                    conv_rhs => rw [hsub, Nat.add_mul, Nat.one_mul]
                    omega
                  exact .head hstep1 (passL_reach M w qb ha hpos (w.length + 2)
                    ⟨(flatIdx w ha ha).val - 1, by omega⟩ (by dsimp only; omega) hdiff)
              · simp [hpeb] at hm
    exact haux hR

/-- **Geffert–Ištoňová (2009) Theorem 2 (`pebble-2FA → 2FA`, `3m` states):**
`pebbleToClassical M` has `3 * |Q|` states, preserves determinism, and accepts `P(w)` iff `M`
accepts `w`. -/
theorem theorem2_pebble_to_classical {Q α : Type} [Fintype Q] [DecidableEq Q]
    (M : Pebble2FA Q α) :
    Fintype.card (Trans2State Q) = 3 * Fintype.card Q ∧
    (M.IsDet → (pebbleToClassical M).IsDet) ∧
    ∀ w, (pebbleToClassical M).Accepts (segEncodeP w) ↔ M.Accepts w := by
  refine ⟨card_trans2State, pebbleToClassical_isDet, fun w => ?_⟩
  constructor
  · rintro ⟨s, idx, hR, hAcc⟩
    cases s with
    | sim q =>
        rw [← flatIdx_unflat w idx] at hR
        have hinit : (pebbleToClassical M).initCfg (segEncodeP w) =
            (.sim M.start, flatIdx w ⟨0, by omega⟩ ⟨0, by omega⟩) := by
          apply Prod.ext; · rfl
          · apply Fin.ext; simp [Classical2FA.initCfg, flatIdx_val]
        rw [hinit] at hR
        have hM := (pebbleToClassical_reach_iff M w M.start q ⟨0, by omega⟩ ⟨0, by omega⟩
          (unflatH w idx) (unflatP w idx)).mp hR
        exact ⟨q, unflatH w idx, unflatP w idx, hM, hAcc⟩
    | passR _ => cases hAcc
    | passL _ => cases hAcc
  · rintro ⟨q, h, p, hR, hAcc⟩
    have hC := (pebbleToClassical_reach_iff M w M.start q ⟨0, by omega⟩ ⟨0, by omega⟩ h p).mpr hR
    have hinit : (pebbleToClassical M).initCfg (segEncodeP w) =
        (.sim M.start, flatIdx w ⟨0, by omega⟩ ⟨0, by omega⟩) := by
      apply Prod.ext; · rfl
      · apply Fin.ext; simp [Classical2FA.initCfg, flatIdx_val]
    rw [← hinit] at hC
    exact ⟨.sim q, flatIdx w p h, hC, hAcc⟩

/-! ## Section 2: Theorem 3 (`5n`-State `2FA → pebble-2FA`) -/

/-- State space `Q ∪ Q_{-1} ∪ Q_{-2} ∪ Q_{+1} ∪ Q_{+2}` of cardinality `5 * |Q|` for Theorem 3. -/
inductive Trans3State (Q : Type) where
  -- Active simulation copy of `q ∈ Q`.
  | sim (q : Q)
  -- `q_{-1}`: scanning left from `⊣` to locate the pebble and shift it `+1•`.
  | findL (q : Q)
  -- `q_{-2}`: after shifting pebble `+1•`, scanning left to `⊢`.
  | goL (q : Q)
  -- `q_{+1}`: scanning right from `⊢` to locate the pebble and shift it `-1•`.
  | findR (q : Q)
  -- `q_{+2}`: after shifting pebble `-1•`, scanning right to `⊣`.
  | goR (q : Q)
  deriving DecidableEq, Repr

/-- `Fintype` instance for `Trans3State Q`. -/
instance instFintypeTrans3State {Q : Type} [Fintype Q] : Fintype (Trans3State Q) :=
  Fintype.ofEquiv (Q × Fin 5)
    ⟨fun p => match p.2.val with
      | 0 => .sim p.1 | 1 => .findL p.1 | 2 => .goL p.1 | 3 => .findR p.1 | _ => .goR p.1,
     fun s => match s with
      | .sim q => (q, ⟨0, by omega⟩)
      | .findL q => (q, ⟨1, by omega⟩)
      | .goL q => (q, ⟨2, by omega⟩)
      | .findR q => (q, ⟨3, by omega⟩)
      | .goR q => (q, ⟨4, by omega⟩),
     fun p => by
       rcases p with ⟨q, ⟨v, hv⟩⟩
       match v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl,
     fun s => by cases s <;> rfl⟩

/-- Exact state count `Fintype.card (Trans3State Q) = 5 * Fintype.card Q`. -/
theorem card_trans3State {Q : Type} [Fintype Q] :
    Fintype.card (Trans3State Q) = 5 * Fintype.card Q := by
  let e : Trans3State Q ≃ Q × Fin 5 :=
    ⟨fun s => match s with
      | .sim q => (q, ⟨0, by omega⟩) | .findL q => (q, ⟨1, by omega⟩)
      | .goL q => (q, ⟨2, by omega⟩) | .findR q => (q, ⟨3, by omega⟩)
      | .goR q => (q, ⟨4, by omega⟩),
     fun p => match p.2.val with
      | 0 => .sim p.1 | 1 => .findL p.1 | 2 => .goL p.1 | 3 => .findR p.1 | _ => .goR p.1,
     fun s => by cases s <;> rfl,
     fun p => by
       rcases p with ⟨q, ⟨v, hv⟩⟩
       match v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl | 4 => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]

/-- Transition predicate of the `5n`-state `pebble-2FA` simulating a classical `2FA` `N` over
`SegSym α` on `P(w)` (Geffert–Ištoňová Theorem 3, items 1–7 and symmetric rules). -/
def classicalToPebbleDelta {Q α : Type} [DecidableEq Q] (N : Classical2FA Q (SegSym α)) :
    Trans3State Q → TapeSym α → Bool → Trans3State Q → PebbleMove → Bool
  | .sim q, sym, b, .sim q', .left =>
      match sym, b with
      | .leftEnd, _ => false
      | _, _ => N.delta q (encodeCell sym b) q' .left
  | .sim q, sym, b, .sim q', .stay =>
      N.delta q (encodeCell sym b) q' .stay
  | .sim q, sym, b, .sim q', .right =>
      match sym, b with
      | .rightEnd, _ => false
      | _, _ => N.delta q (encodeCell sym b) q' .right
  | .sim q, .rightEnd, false, .findL q', .left =>
      N.delta q (.sym .stopR) q' .right
  | .sim q, .leftEnd, false, .findR q', .right =>
      N.delta q (.sym .stopL) q' .left
  | .findL q, .sym _, false, .findL q', .left => decide (q' = q)
  | .findL q, .sym _, true, .goL q', .rightPeb => decide (q' = q)
  | .findL q, .leftEnd, true, .goL q', .rightPeb => decide (q' = q)
  | .goL q, .sym _, _, .goL q', .left => decide (q' = q)
  | .goL q, .rightEnd, true, .goL q', .left => decide (q' = q)
  | .goL q, .leftEnd, false, .sim q', .stay => decide (q' = q)
  | .findR q, .sym _, false, .findR q', .right => decide (q' = q)
  | .findR q, .sym _, true, .goR q', .leftPeb => decide (q' = q)
  | .findR q, .rightEnd, true, .goR q', .leftPeb => decide (q' = q)
  | .goR q, .sym _, _, .goR q', .right => decide (q' = q)
  | .goR q, .leftEnd, true, .goR q', .right => decide (q' = q)
  | .goR q, .rightEnd, false, .sim q', .stay => decide (q' = q)
  | _, _, _, _, _ => false

/-- The `5n`-state `pebble-2FA` simulating `N : Classical2FA Q (SegSym α)` on `P(w)`. -/
def classicalToPebble {Q α : Type} [DecidableEq Q] (N : Classical2FA Q (SegSym α)) :
    Pebble2FA (Trans3State Q) α where
  start := .sim N.start
  accept := fun s => match s with | .sim q => N.accept q | _ => false
  delta := classicalToPebbleDelta N
  validNoPeb q sym q' := by
    cases q <;> cases sym <;> cases q' <;> simp [classicalToPebbleDelta]
  validLeft q b q' := by
    cases q <;> cases b <;> cases q' <;> simp [classicalToPebbleDelta]
  validRight q b q' := by
    cases q <;> cases b <;> cases q' <;> simp [classicalToPebbleDelta]

/-- **Theorem 3(b):** `classicalToPebble` preserves determinism. -/
theorem classicalToPebble_isDet {Q α : Type} [DecidableEq Q] {N : Classical2FA Q (SegSym α)}
    (hDet : N.IsDet) : (classicalToPebble N).IsDet := by
  intro q sym b q₁ d₁ q₂ d₂ h1 h2
  cases q with
  | sim q0 =>
      have hLift : ∀ s' d, classicalToPebbleDelta N (.sim q0) sym b s' d = true →
          ∃ q' dN, N.delta q0 (encodeCell sym b) q' dN = true ∧
            ((s' = .sim q' ∧ d = .left ∧ dN = .left ∧ sym ≠ .leftEnd) ∨
             (s' = .sim q' ∧ d = .stay ∧ dN = .stay) ∨
             (s' = .sim q' ∧ d = .right ∧ dN = .right ∧ sym ≠ .rightEnd) ∨
             (s' = .findL q' ∧ d = .left ∧ dN = .right ∧ sym = .rightEnd ∧ b = false) ∨
             (s' = .findR q' ∧ d = .right ∧ dN = .left ∧ sym = .leftEnd ∧ b = false)) := by
        intro s' d hs'
        cases s' <;> cases d <;> simp only [classicalToPebbleDelta] at hs'
        all_goals try exact False.elim (Bool.false_ne_true hs')
        · cases sym with
          | leftEnd => cases hs'
          | sym a => exact ⟨_, .left, hs', Or.inl ⟨rfl, rfl, rfl, by simp⟩⟩
          | rightEnd => exact ⟨_, .left, hs', Or.inl ⟨rfl, rfl, rfl, by simp⟩⟩
        · exact ⟨_, .stay, hs', Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
        · cases sym with
          | leftEnd => exact ⟨_, .right, hs', Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by simp⟩))⟩
          | sym a => exact ⟨_, .right, hs', Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, by simp⟩))⟩
          | rightEnd => cases hs'
        · cases sym <;> cases b <;> simp only at hs'
          all_goals try exact False.elim (Bool.false_ne_true hs')
          exact ⟨_, .right, hs', Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, rfl, rfl⟩)))⟩
        · cases sym <;> cases b <;> simp only at hs'
          all_goals try exact False.elim (Bool.false_ne_true hs')
          exact ⟨_, .left, hs', Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl⟩)))⟩
      obtain ⟨r₁, dn₁, hn₁, hc₁⟩ := hLift q₁ d₁ h1
      obtain ⟨r₂, dn₂, hn₂, hc₂⟩ := hLift q₂ d₂ h2
      obtain ⟨hr, hdn⟩ := hDet q0 (encodeCell sym b) r₁ dn₁ r₂ dn₂ hn₁ hn₂
      subst hr; subst hdn
      rcases hc₁ with ⟨rfl, rfl, h1d, hne1⟩ | ⟨rfl, rfl, h1d⟩ | ⟨rfl, rfl, h1d, hne1⟩ |
        ⟨rfl, rfl, h1d, hs1, _⟩ | ⟨rfl, rfl, h1d, hs1, _⟩ <;>
      rcases hc₂ with ⟨rfl, rfl, h2d, hne2⟩ | ⟨rfl, rfl, h2d⟩ | ⟨rfl, rfl, h2d, hne2⟩ |
        ⟨rfl, rfl, h2d, hs2, _⟩ | ⟨rfl, rfl, h2d, hs2, _⟩
      all_goals try exact ⟨rfl, rfl⟩
      all_goals try (rw [h1d] at h2d; cases h2d)
      all_goals try exact (hne1 hs2).elim
      all_goals try exact (hne2 hs1).elim
  | findL q0 =>
      cases sym <;> cases b <;> cases q₁ <;> cases d₁ <;>
        simp only [classicalToPebble, classicalToPebbleDelta] at h1
      all_goals try exact False.elim (Bool.false_ne_true h1)
      all_goals cases q₂ <;> cases d₂ <;> simp only [classicalToPebble, classicalToPebbleDelta] at h2
      all_goals try exact False.elim (Bool.false_ne_true h2)
      all_goals simp only [decide_eq_true_eq] at h1 h2; exact ⟨by rw [h1, h2], rfl⟩
  | goL q0 =>
      cases sym <;> cases b <;> cases q₁ <;> cases d₁ <;>
        simp only [classicalToPebble, classicalToPebbleDelta] at h1
      all_goals try exact False.elim (Bool.false_ne_true h1)
      all_goals cases q₂ <;> cases d₂ <;> simp only [classicalToPebble, classicalToPebbleDelta] at h2
      all_goals try exact False.elim (Bool.false_ne_true h2)
      all_goals simp only [decide_eq_true_eq] at h1 h2; exact ⟨by rw [h1, h2], rfl⟩
  | findR q0 =>
      cases sym <;> cases b <;> cases q₁ <;> cases d₁ <;>
        simp only [classicalToPebble, classicalToPebbleDelta] at h1
      all_goals try exact False.elim (Bool.false_ne_true h1)
      all_goals cases q₂ <;> cases d₂ <;> simp only [classicalToPebble, classicalToPebbleDelta] at h2
      all_goals try exact False.elim (Bool.false_ne_true h2)
      all_goals simp only [decide_eq_true_eq] at h1 h2; exact ⟨by rw [h1, h2], rfl⟩
  | goR q0 =>
      cases sym <;> cases b <;> cases q₁ <;> cases d₁ <;>
        simp only [classicalToPebble, classicalToPebbleDelta] at h1
      all_goals try exact False.elim (Bool.false_ne_true h1)
      all_goals cases q₂ <;> cases d₂ <;> simp only [classicalToPebble, classicalToPebbleDelta] at h2
      all_goals try exact False.elim (Bool.false_ne_true h2)
      all_goals simp only [decide_eq_true_eq] at h1 h2; exact ⟨by rw [h1, h2], rfl⟩

/-- Forward `goL` sweep: from `(.goL q, h, p')` (`h ≤ p'`, `1 ≤ p'`) to `(.sim q, 0, p')`. -/
theorem goL_reach {Q α : Type} [DecidableEq Q] (N : Classical2FA Q (SegSym α)) (w : List α)
    (q : Q) (p' : Fin (w.length + 2)) (hp' : 1 ≤ p'.val) :
    ∀ (h : ℕ) (hh : h ≤ p'.val),
      (classicalToPebble N).Reach w (.goL q, ⟨h, by have := p'.isLt; omega⟩, p')
        (.sim q, ⟨0, by omega⟩, p') := by
  intro h
  induction h with
  | zero =>
      intro _
      have hne : (⟨0, by omega⟩ : Fin (w.length + 2)) ≠ p' := by
        intro heq; have := congrArg Fin.val heq; simp at this; omega
      exact .single ⟨.stay, by
        dsimp only [classicalToPebble, classicalToPebbleDelta]
        rw [tapeSymAt_zero, decide_eq_false hne]
        simp, rfl⟩
  | succ h ih =>
      intro hh
      have hlt : h + 1 < w.length + 2 := by have := p'.isLt; omega
      have hstep : (classicalToPebble N).Step w
          (.goL q, ⟨h + 1, hlt⟩, p') (.goL q, ⟨h, by omega⟩, p') := by
        refine ⟨.left, ?_, by simp [applyPebbleMove]⟩
        dsimp only [classicalToPebble]
        by_cases hle : h + 1 ≤ w.length
        · rw [tapeSymAt_interior w ⟨h + 1, hlt⟩ (by simp) hle]
          simp [classicalToPebbleDelta]
        · have heq1 : h + 1 = w.length + 1 := by omega
          have heqp : (⟨h + 1, hlt⟩ : Fin (w.length + 2)) = p' := Fin.ext (by
            dsimp only; have := p'.isLt; omega)
          have hsym : tapeSymAt w ⟨h + 1, hlt⟩ = .rightEnd :=
            (tapeSymAt_eq_rightEnd_iff w _).mpr heq1
          rw [hsym, decide_eq_true heqp]
          simp [classicalToPebbleDelta]
      exact .head hstep (ih (by omega))

/-- Forward `findL` sweep: from `(.findL q, h, p)` (`p ≤ h ≤ w.length`) to
`(.sim q, 0, p + 1)` via `goL`. -/
theorem findL_reach {Q α : Type} [DecidableEq Q] (N : Classical2FA Q (SegSym α)) (w : List α)
    (q : Q) (p : Fin (w.length + 2)) (hp : p.val + 1 < w.length + 2) :
    ∀ (d : ℕ) (hd : p.val + d ≤ w.length),
      (classicalToPebble N).Reach w
        (.findL q, ⟨p.val + d, by omega⟩, p)
        (.sim q, ⟨0, by omega⟩, ⟨p.val + 1, hp⟩) := by
  intro d
  induction d with
  | zero =>
      intro hd
      have hstep : (classicalToPebble N).Step w
          (.findL q, p, p)
          (.goL q, ⟨p.val + 1, hp⟩, ⟨p.val + 1, hp⟩) := by
        refine ⟨.rightPeb, ?_, by simp [applyPebbleMove, hp]⟩
        dsimp only [classicalToPebble]
        rw [decide_eq_true rfl]
        by_cases hz : p.val = 0
        · have hsym : tapeSymAt w p = .leftEnd := (tapeSymAt_eq_leftEnd_iff w p).mpr hz
          rw [hsym]; simp [classicalToPebbleDelta]
        · rw [tapeSymAt_interior w p hz (by omega)]
          simp [classicalToPebbleDelta]
      have hgo := goL_reach N w q ⟨p.val + 1, hp⟩ (by dsimp only; omega) (p.val + 1) le_rfl
      have hfin : (⟨p.val + 0, by omega⟩ : Fin (w.length + 2)) = p := Fin.ext (by simp)
      rw [hfin]
      exact Relation.ReflTransGen.head hstep hgo
  | succ d ih =>
      intro hd
      have hne : (⟨p.val + (d + 1), by omega⟩ : Fin (w.length + 2)) ≠ p := by
        intro heq; have := congrArg Fin.val heq; simp at this
      have hstep : (classicalToPebble N).Step w
          (.findL q, ⟨p.val + (d + 1), by omega⟩, p)
          (.findL q, ⟨p.val + d, by omega⟩, p) := by
        refine ⟨.left, ?_, by simp [applyPebbleMove]⟩
        dsimp only [classicalToPebble]
        rw [tapeSymAt_interior w _ (by dsimp only; omega) (by dsimp only; omega), decide_eq_false hne]
        simp [classicalToPebbleDelta]
      exact .head hstep (ih (by omega))

/-- Forward `goR` sweep: from `(.goR q, h, p')` (`p' ≤ h`, `p' < w.length + 1`) to
`(.sim q, w.length + 1, p')`. -/
theorem goR_reach {Q α : Type} [DecidableEq Q] (N : Classical2FA Q (SegSym α)) (w : List α)
    (q : Q) (p' : Fin (w.length + 2)) (hp' : p'.val < w.length + 1) :
    ∀ (d : ℕ) (hd : p'.val + d ≤ w.length + 1),
      (classicalToPebble N).Reach w
        (.goR q, ⟨w.length + 1 - d, by omega⟩, p')
        (.sim q, ⟨w.length + 1, by omega⟩, p') := by
  intro d
  induction d with
  | zero =>
      intro _
      have hne : (⟨w.length + 1, by omega⟩ : Fin (w.length + 2)) ≠ p' := by
        intro heq; have := congrArg Fin.val heq; simp at this; omega
      have hfin : (⟨w.length + 1 - 0, by omega⟩ : Fin (w.length + 2)) = ⟨w.length + 1, by omega⟩ :=
        Fin.ext (by simp)
      rw [hfin]
      exact Relation.ReflTransGen.single (⟨.stay, by
        dsimp only [classicalToPebble]
        rw [tapeSymAt_last, decide_eq_false hne]
        simp [classicalToPebbleDelta], rfl⟩ :
        (classicalToPebble N).Step w (.goR q, ⟨w.length + 1, by omega⟩, p')
          (.sim q, ⟨w.length + 1, by omega⟩, p'))
  | succ d ih =>
      intro hd
      have hpos : w.length + 1 - (d + 1) < w.length + 1 := by omega
      have hnxt : w.length + 1 - (d + 1) + 1 = w.length + 1 - d := by omega
      have hstep : (classicalToPebble N).Step w
          (.goR q, ⟨w.length + 1 - (d + 1), by omega⟩, p')
          (.goR q, ⟨w.length + 1 - d, by omega⟩, p') := by
        refine ⟨.right, ?_, ?_⟩
        · dsimp only [classicalToPebble]
          by_cases hz : w.length + 1 - (d + 1) = 0
          · have hsym : tapeSymAt w ⟨w.length + 1 - (d + 1), by omega⟩ = .leftEnd :=
              (tapeSymAt_eq_leftEnd_iff w _).mpr hz
            have heqp : (⟨w.length + 1 - (d + 1), by omega⟩ : Fin (w.length + 2)) = p' :=
              Fin.ext (by dsimp only; omega)
            rw [hsym, decide_eq_true heqp]
            simp [classicalToPebbleDelta]
          · rw [tapeSymAt_interior w _ hz (by dsimp only; omega)]
            simp [classicalToPebbleDelta]
        · simp only [applyPebbleMove, show w.length + 1 - (d + 1) + 1 < w.length + 2 by omega,
            ↓reduceDIte, Option.some.injEq, Prod.mk.injEq, and_true]
          exact Fin.ext hnxt
      exact .head hstep (ih (by omega))

/-- Forward `findR` sweep: from `(.findR q, h, p)` (`1 ≤ h ≤ p`, `0 < p`) to
`(.sim q, w.length + 1, p - 1)` via `goR`. -/
theorem findR_reach {Q α : Type} [DecidableEq Q] (N : Classical2FA Q (SegSym α)) (w : List α)
    (q : Q) (p : Fin (w.length + 2)) (hp : 0 < p.val) :
    ∀ (d : ℕ) (hd : d < p.val),
      (classicalToPebble N).Reach w
        (.findR q, ⟨p.val - d, by have := p.isLt; omega⟩, p)
        (.sim q, ⟨w.length + 1, by omega⟩, ⟨p.val - 1, by have := p.isLt; omega⟩) := by
  intro d
  induction d with
  | zero =>
      intro _
      have hne0 : p.val ≠ 0 := by omega
      have hstep : (classicalToPebble N).Step w
          (.findR q, p, p)
          (.goR q, ⟨p.val - 1, by have := p.isLt; omega⟩, ⟨p.val - 1, by have := p.isLt; omega⟩) := by
        refine ⟨.leftPeb, ?_, by simp [applyPebbleMove, hne0]⟩
        dsimp only [classicalToPebble]
        rw [decide_eq_true rfl]
        by_cases hle : p.val ≤ w.length
        · rw [tapeSymAt_interior w p hne0 hle]
          simp [classicalToPebbleDelta]
        · have hlast : p.val = w.length + 1 := by have := p.isLt; omega
          have hsym : tapeSymAt w p = .rightEnd := (tapeSymAt_eq_rightEnd_iff w p).mpr hlast
          rw [hsym]; simp [classicalToPebbleDelta]
      have hp' : (⟨p.val - 1, by have := p.isLt; omega⟩ : Fin (w.length + 2)).val < w.length + 1 := by
        have := p.isLt; dsimp only; omega
      have hgo := goR_reach N w q ⟨p.val - 1, by have := p.isLt; omega⟩ hp'
        (w.length + 1 - (p.val - 1)) (by have := p.isLt; dsimp only; omega)
      have hfin1 : (⟨w.length + 1 - (w.length + 1 - (p.val - 1)), by omega⟩ : Fin (w.length + 2)) =
          ⟨p.val - 1, by have := p.isLt; omega⟩ := Fin.ext (by have := p.isLt; dsimp only; omega)
      rw [hfin1] at hgo
      have hfin0 : (⟨p.val - 0, by have := p.isLt; omega⟩ : Fin (w.length + 2)) = p :=
        Fin.ext (by simp)
      rw [hfin0]
      exact Relation.ReflTransGen.head hstep hgo
  | succ d ih =>
      intro hd
      have hne : (⟨p.val - (d + 1), by have := p.isLt; omega⟩ : Fin (w.length + 2)) ≠ p := by
        intro heq; have := congrArg Fin.val heq; simp at this; omega
      have hnxt : p.val - (d + 1) + 1 = p.val - d := by omega
      have hstep : (classicalToPebble N).Step w
          (.findR q, ⟨p.val - (d + 1), by have := p.isLt; omega⟩, p)
          (.findR q, ⟨p.val - d, by have := p.isLt; omega⟩, p) := by
        refine ⟨.right, ?_, ?_⟩
        · dsimp only [classicalToPebble]
          rw [tapeSymAt_interior w _ (by dsimp only; omega) (by have := p.isLt; dsimp only; omega),
            decide_eq_false hne]
          simp [classicalToPebbleDelta]
        · simp only [applyPebbleMove,
            show p.val - (d + 1) + 1 < w.length + 2 by have := p.isLt; omega,
            ↓reduceDIte, Option.some.injEq, Prod.mk.injEq, and_true]
          exact Fin.ext hnxt
      exact .head hstep (ih (by omega))

/-- Forced-trajectory lemma for `goL q`: any `k`-step path from `(.goL q, h, p')` (`h ≤ p'`,
`1 ≤ p'`) to a `.sim` configuration passes through `(.sim q, 0, p')` in strictly fewer steps. -/
theorem goL_forced {Q α : Type} [DecidableEq Q] (N : Classical2FA Q (SegSym α)) (w : List α)
    (q qEnd : Q) (p' hEnd pEnd : Fin (w.length + 2)) (hp' : 1 ≤ p'.val) :
    ∀ (k : ℕ) (h : Fin (w.length + 2)), h.val ≤ p'.val →
      (classicalToPebble N).ReachIn w k (.goL q, h, p') (.sim qEnd, hEnd, pEnd) →
      ∃ k' < k, (classicalToPebble N).ReachIn w k'
        (.sim q, ⟨0, by omega⟩, p') (.sim qEnd, hEnd, pEnd) := by
  intro k
  induction k with
  | zero => intro h _ hr; cases hr
  | succ k ih =>
      intro h hh hr
      cases hr with
      | step hst hrest =>
          rename_i c₂
          rcases c₂ with ⟨s₂, h₂, p₂⟩
          rcases hst with ⟨d, hd, hm⟩
          dsimp only [classicalToPebble] at hd
          by_cases hz : h.val = 0
          · have h0 : h = ⟨0, by omega⟩ := Fin.ext hz
            rw [h0] at hd hm
            have hne : (⟨0, by omega⟩ : Fin (w.length + 2)) ≠ p' := by
              intro heq; have := congrArg Fin.val heq; simp at this; omega
            rw [tapeSymAt_zero, decide_eq_false hne] at hd
            cases s₂ <;> cases d <;> simp only [classicalToPebbleDelta] at hd
            all_goals try exact False.elim (Bool.false_ne_true hd)
            simp only [decide_eq_true_eq] at hd
            cases hm; rw [hd] at hrest
            exact ⟨k, Nat.lt_succ_self k, hrest⟩
          · cases hsym : tapeSymAt w h with
            | leftEnd => exact (hz ((tapeSymAt_eq_leftEnd_iff w h).mp hsym)).elim
            | sym a =>
                rw [hsym] at hd
                cases s₂ <;> cases d <;> simp only [classicalToPebbleDelta] at hd
                all_goals try exact False.elim (Bool.false_ne_true hd)
                simp only [decide_eq_true_eq] at hd
                simp only [applyPebbleMove, hz, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hm
                rcases hm with ⟨rfl, rfl⟩
                rw [hd] at hrest
                obtain ⟨k', hk', hr'⟩ := ih ⟨h.val - 1, by omega⟩ (by dsimp only; omega) hrest
                exact ⟨k', by omega, hr'⟩
            | rightEnd =>
                rw [hsym] at hd
                cases hb : decide (h = p') with
                | false =>
                    rw [hb] at hd
                    cases s₂ <;> cases d <;> simp [classicalToPebbleDelta] at hd
                | true =>
                    rw [hb] at hd
                    cases s₂ <;> cases d <;> simp only [classicalToPebbleDelta] at hd
                    all_goals try exact False.elim (Bool.false_ne_true hd)
                    simp only [decide_eq_true_eq] at hd
                    simp only [applyPebbleMove, hz, ↓reduceDIte, Option.some.injEq,
                      Prod.mk.injEq] at hm
                    rcases hm with ⟨rfl, rfl⟩
                    rw [hd] at hrest
                    obtain ⟨k', hk', hr'⟩ := ih ⟨h.val - 1, by omega⟩ (by dsimp only; omega) hrest
                    exact ⟨k', by omega, hr'⟩

/-- Forced-trajectory lemma for `findL q`. -/
theorem findL_forced {Q α : Type} [DecidableEq Q] (N : Classical2FA Q (SegSym α)) (w : List α)
    (q qEnd : Q) (p hEnd pEnd : Fin (w.length + 2)) (hp : p.val + 1 < w.length + 2) :
    ∀ (k : ℕ) (h : Fin (w.length + 2)), p.val ≤ h.val → h.val ≤ w.length →
      (classicalToPebble N).ReachIn w k (.findL q, h, p) (.sim qEnd, hEnd, pEnd) →
      ∃ k' < k, (classicalToPebble N).ReachIn w k'
        (.sim q, ⟨0, by omega⟩, ⟨p.val + 1, hp⟩) (.sim qEnd, hEnd, pEnd) := by
  intro k
  induction k with
  | zero => intro h _ _ hr; cases hr
  | succ k ih =>
      intro h hlo hhi hr
      cases hr with
      | step hst hrest =>
          rename_i c₂
          rcases c₂ with ⟨s₂, h₂, p₂⟩
          rcases hst with ⟨d, hd, hm⟩
          dsimp only [classicalToPebble] at hd
          by_cases heq : h = p
          · subst heq
            rw [decide_eq_true rfl] at hd
            cases hsym : tapeSymAt w h with
            | rightEnd =>
                have := (tapeSymAt_eq_rightEnd_iff w h).mp hsym; omega
            | leftEnd =>
                rw [hsym] at hd
                cases s₂ <;> cases d <;> simp only [classicalToPebbleDelta] at hd
                all_goals try exact False.elim (Bool.false_ne_true hd)
                simp only [decide_eq_true_eq] at hd
                simp only [applyPebbleMove, ↓reduceDIte, hp, Option.some.injEq, Prod.mk.injEq] at hm
                rcases hm with ⟨rfl, rfl⟩
                rw [hd] at hrest
                obtain ⟨k', hk', hr'⟩ := goL_forced N w q qEnd ⟨h.val + 1, hp⟩ hEnd pEnd
                  (by dsimp only; omega) k ⟨h.val + 1, hp⟩ le_rfl hrest
                exact ⟨k', by omega, hr'⟩
            | sym a =>
                rw [hsym] at hd
                cases s₂ <;> cases d <;> simp only [classicalToPebbleDelta] at hd
                all_goals try exact False.elim (Bool.false_ne_true hd)
                simp only [decide_eq_true_eq] at hd
                simp only [applyPebbleMove, ↓reduceDIte, hp, Option.some.injEq, Prod.mk.injEq] at hm
                rcases hm with ⟨rfl, rfl⟩
                rw [hd] at hrest
                obtain ⟨k', hk', hr'⟩ := goL_forced N w q qEnd ⟨h.val + 1, hp⟩ hEnd pEnd
                  (by dsimp only; omega) k ⟨h.val + 1, hp⟩ le_rfl hrest
                exact ⟨k', by omega, hr'⟩
          · have hgt : p.val < h.val := by
              have hne : h.val ≠ p.val := fun hv => heq (Fin.ext hv)
              omega
            rw [tapeSymAt_interior w h (by omega) hhi, decide_eq_false heq] at hd
            cases s₂ <;> cases d <;> simp only [classicalToPebbleDelta] at hd
            all_goals try exact False.elim (Bool.false_ne_true hd)
            simp only [decide_eq_true_eq] at hd
            have hne0 : h.val ≠ 0 := by omega
            simp only [applyPebbleMove, hne0, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hm
            rcases hm with ⟨rfl, rfl⟩
            rw [hd] at hrest
            obtain ⟨k', hk', hr'⟩ := ih ⟨h.val - 1, by omega⟩ (by dsimp only; omega)
              (by dsimp only; omega) hrest
            exact ⟨k', by omega, hr'⟩

/-- Forced-trajectory lemma for `goR q`. -/
theorem goR_forced {Q α : Type} [DecidableEq Q] (N : Classical2FA Q (SegSym α)) (w : List α)
    (q qEnd : Q) (p' hEnd pEnd : Fin (w.length + 2)) (hp' : p'.val < w.length + 1) :
    ∀ (k : ℕ) (h : Fin (w.length + 2)), p'.val ≤ h.val →
      (classicalToPebble N).ReachIn w k (.goR q, h, p') (.sim qEnd, hEnd, pEnd) →
      ∃ k' < k, (classicalToPebble N).ReachIn w k'
        (.sim q, ⟨w.length + 1, by omega⟩, p') (.sim qEnd, hEnd, pEnd) := by
  intro k
  induction k with
  | zero => intro h _ hr; cases hr
  | succ k ih =>
      intro h hh hr
      cases hr with
      | step hst hrest =>
          rename_i c₂
          rcases c₂ with ⟨s₂, h₂, p₂⟩
          rcases hst with ⟨d, hd, hm⟩
          dsimp only [classicalToPebble] at hd
          by_cases hlast : h.val = w.length + 1
          · have hl : h = ⟨w.length + 1, by omega⟩ := Fin.ext hlast
            rw [hl] at hd hm
            have hne : (⟨w.length + 1, by omega⟩ : Fin (w.length + 2)) ≠ p' := by
              intro heq; have := congrArg Fin.val heq; simp at this; omega
            rw [tapeSymAt_last, decide_eq_false hne] at hd
            cases s₂ <;> cases d <;> simp only [classicalToPebbleDelta] at hd
            all_goals try exact False.elim (Bool.false_ne_true hd)
            simp only [decide_eq_true_eq] at hd
            cases hm; rw [hd] at hrest
            exact ⟨k, Nat.lt_succ_self k, hrest⟩
          · have hlt : h.val + 1 < w.length + 2 := by have := h.isLt; omega
            cases hsym : tapeSymAt w h with
            | rightEnd => exact (hlast ((tapeSymAt_eq_rightEnd_iff w h).mp hsym)).elim
            | sym a =>
                rw [hsym] at hd
                cases s₂ <;> cases d <;> simp only [classicalToPebbleDelta] at hd
                all_goals try exact False.elim (Bool.false_ne_true hd)
                simp only [decide_eq_true_eq] at hd
                simp only [applyPebbleMove, hlt, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hm
                rcases hm with ⟨rfl, rfl⟩
                rw [hd] at hrest
                obtain ⟨k', hk', hr'⟩ := ih ⟨h.val + 1, hlt⟩ (by dsimp only; omega) hrest
                exact ⟨k', by omega, hr'⟩
            | leftEnd =>
                rw [hsym] at hd
                cases hb : decide (h = p') with
                | false =>
                    rw [hb] at hd
                    cases s₂ <;> cases d <;> simp [classicalToPebbleDelta] at hd
                | true =>
                    rw [hb] at hd
                    cases s₂ <;> cases d <;> simp only [classicalToPebbleDelta] at hd
                    all_goals try exact False.elim (Bool.false_ne_true hd)
                    simp only [decide_eq_true_eq] at hd
                    simp only [applyPebbleMove, hlt, ↓reduceDIte, Option.some.injEq,
                      Prod.mk.injEq] at hm
                    rcases hm with ⟨rfl, rfl⟩
                    rw [hd] at hrest
                    obtain ⟨k', hk', hr'⟩ := ih ⟨h.val + 1, hlt⟩ (by dsimp only; omega) hrest
                    exact ⟨k', by omega, hr'⟩

/-- Forced-trajectory lemma for `findR q`. -/
theorem findR_forced {Q α : Type} [DecidableEq Q] (N : Classical2FA Q (SegSym α)) (w : List α)
    (q qEnd : Q) (p hEnd pEnd : Fin (w.length + 2)) (hp : 0 < p.val) :
    ∀ (k : ℕ) (h : Fin (w.length + 2)), 1 ≤ h.val → h.val ≤ p.val →
      (classicalToPebble N).ReachIn w k (.findR q, h, p) (.sim qEnd, hEnd, pEnd) →
      ∃ k' < k, (classicalToPebble N).ReachIn w k'
        (.sim q, ⟨w.length + 1, by omega⟩, ⟨p.val - 1, by have := p.isLt; omega⟩)
        (.sim qEnd, hEnd, pEnd) := by
  intro k
  induction k with
  | zero => intro h _ _ hr; cases hr
  | succ k ih =>
      intro h hlo hhi hr
      cases hr with
      | step hst hrest =>
          rename_i c₂
          rcases c₂ with ⟨s₂, h₂, p₂⟩
          rcases hst with ⟨d, hd, hm⟩
          dsimp only [classicalToPebble] at hd
          by_cases heq : h = p
          · subst heq
            rw [decide_eq_true rfl] at hd
            have hne0 : h.val ≠ 0 := by omega
            cases hsym : tapeSymAt w h with
            | leftEnd =>
                have := (tapeSymAt_eq_leftEnd_iff w h).mp hsym; omega
            | rightEnd =>
                rw [hsym] at hd
                cases s₂ <;> cases d <;> simp only [classicalToPebbleDelta] at hd
                all_goals try exact False.elim (Bool.false_ne_true hd)
                simp only [decide_eq_true_eq] at hd
                simp only [applyPebbleMove, ↓reduceDIte, hne0, Option.some.injEq, Prod.mk.injEq] at hm
                rcases hm with ⟨rfl, rfl⟩
                rw [hd] at hrest
                obtain ⟨k', hk', hr'⟩ := goR_forced N w q qEnd ⟨h.val - 1, by omega⟩ hEnd pEnd
                  (by have := h.isLt; dsimp only; omega) k ⟨h.val - 1, by omega⟩ le_rfl hrest
                exact ⟨k', by omega, hr'⟩
            | sym a =>
                rw [hsym] at hd
                cases s₂ <;> cases d <;> simp only [classicalToPebbleDelta] at hd
                all_goals try exact False.elim (Bool.false_ne_true hd)
                simp only [decide_eq_true_eq] at hd
                simp only [applyPebbleMove, ↓reduceDIte, hne0, Option.some.injEq, Prod.mk.injEq] at hm
                rcases hm with ⟨rfl, rfl⟩
                rw [hd] at hrest
                obtain ⟨k', hk', hr'⟩ := goR_forced N w q qEnd ⟨h.val - 1, by omega⟩ hEnd pEnd
                  (by have := h.isLt; dsimp only; omega) k ⟨h.val - 1, by omega⟩ le_rfl hrest
                exact ⟨k', by omega, hr'⟩
          · have hlt_p : h.val < p.val := by
              have hne : h.val ≠ p.val := fun hv => heq (Fin.ext hv)
              omega
            have hle_w : h.val ≤ w.length := by have := p.isLt; omega
            rw [tapeSymAt_interior w h (by omega) hle_w, decide_eq_false heq] at hd
            cases s₂ <;> cases d <;> simp only [classicalToPebbleDelta] at hd
            all_goals try exact False.elim (Bool.false_ne_true hd)
            simp only [decide_eq_true_eq] at hd
            have hlt2 : h.val + 1 < w.length + 2 := by omega
            simp only [applyPebbleMove, hlt2, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hm
            rcases hm with ⟨rfl, rfl⟩
            rw [hd] at hrest
            obtain ⟨k', hk', hr'⟩ := ih ⟨h.val + 1, hlt2⟩ (by dsimp only; omega)
              (by dsimp only; omega) hrest
            exact ⟨k', by omega, hr'⟩

/-- Main simulation claim of Theorem 3: `classicalToPebble N` reaches `(.sim q, h, p)` on `w` iff
`N` reaches `(q, flatIdx w p h)` on `P(w)`. -/
theorem classicalToPebble_reach_iff {Q α : Type} [DecidableEq Q]
    (N : Classical2FA Q (SegSym α)) (w : List α)
    (q₀ q : Q) (h₀ p₀ h p : Fin (w.length + 2)) :
    (classicalToPebble N).Reach w (.sim q₀, h₀, p₀) (.sim q, h, p) ↔
      N.Reach (segEncodeP w) (q₀, flatIdx w p₀ h₀) (q, flatIdx w p h) := by
  constructor
  · intro hR
    rw [Pebble2FA.reach_iff_exists_reachIn] at hR
    obtain ⟨k, hk⟩ := hR
    have hstrong : ∀ k (q₁ : Q) (h₁ p₁ : Fin (w.length + 2))
        (cEnd : Pebble2FA.Cfg (Trans3State Q) (w.length + 2)),
        cEnd = (.sim q, h, p) →
        (classicalToPebble N).ReachIn w k (.sim q₁, h₁, p₁) cEnd →
        N.Reach (segEncodeP w) (q₁, flatIdx w p₁ h₁) (q, flatIdx w p h) := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
          intro q₁ h₁ p₁ cEnd hcEnd hr
          cases hr with
          | zero _ =>
              have hqeq : q₁ = q := by
                have := congrArg Prod.fst hcEnd; cases this; rfl
              have hheq : h₁ = h := congrArg (fun c => c.2.1) hcEnd
              have hpeq : p₁ = p := congrArg (fun c => c.2.2) hcEnd
              subst hqeq; subst hheq; subst hpeq; exact .refl
          | step hst hrest =>
              rename_i k₀ c₂
              subst hcEnd
              rcases c₂ with ⟨s₂, h₂, p₂⟩
              rcases hst with ⟨d, hd, hm⟩
              dsimp only [classicalToPebble] at hd
              cases s₂ with
              | sim q₂ =>
                  cases d with
                  | leftPeb => simp [classicalToPebbleDelta] at hd
                  | rightPeb => simp [classicalToPebbleDelta] at hd
                  | left =>
                      simp only [applyPebbleMove] at hm
                      by_cases hz : h₁.val = 0
                      · simp [hz] at hm
                      · simp only [hz, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hm
                        rcases hm with ⟨rfl, rfl⟩
                        have hneL : tapeSymAt w h₁ ≠ .leftEnd := fun h =>
                          hz ((tapeSymAt_eq_leftEnd_iff w h₁).mp h)
                        have hdN : N.delta q₁ (tapeSymAt (segEncodeP w) (flatIdx w p₁ h₁)) q₂ .left = true := by
                          rw [tapeSymAt_segEncodeP]
                          cases hsym : tapeSymAt w h₁ with
                          | leftEnd => exact (hneL hsym).elim
                          | sym a => rw [hsym] at hd; exact hd
                          | rightEnd => rw [hsym] at hd; exact hd
                        have hmN := applyMove_flatIdx_within w p₁ h₁ ⟨h₁.val - 1, by omega⟩ .left
                          (by simp [applyMove, hz])
                        exact .head ⟨.left, hdN, hmN⟩ (ih k₀ (Nat.lt_succ_self k₀) q₂ _ p₁ _ rfl hrest)
                  | stay =>
                      simp only [applyPebbleMove, Option.some.injEq, Prod.mk.injEq] at hm
                      rcases hm with ⟨rfl, rfl⟩
                      have hdN : N.delta q₁ (tapeSymAt (segEncodeP w) (flatIdx w p₁ h₁)) q₂ .stay = true := by
                        rw [tapeSymAt_segEncodeP]; exact hd
                      have hstepN : N.Step (segEncodeP w)
                          (q₁, flatIdx w p₁ h₁) (q₂, flatIdx w p₁ h₁) := ⟨.stay, hdN, rfl⟩
                      exact .head hstepN (ih k₀ (Nat.lt_succ_self k₀) q₂ h₁ p₁ _ rfl hrest)
                  | right =>
                      simp only [applyPebbleMove] at hm
                      by_cases hlt : h₁.val + 1 < w.length + 2
                      · simp only [hlt, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hm
                        rcases hm with ⟨rfl, rfl⟩
                        have hneR : tapeSymAt w h₁ ≠ .rightEnd := fun h => by
                          have := (tapeSymAt_eq_rightEnd_iff w h₁).mp h; omega
                        have hdN : N.delta q₁ (tapeSymAt (segEncodeP w) (flatIdx w p₁ h₁)) q₂ .right = true := by
                          rw [tapeSymAt_segEncodeP]
                          cases hsym : tapeSymAt w h₁ with
                          | leftEnd => rw [hsym] at hd; exact hd
                          | sym a => rw [hsym] at hd; exact hd
                          | rightEnd => exact (hneR hsym).elim
                        have hmN := applyMove_flatIdx_within w p₁ h₁ ⟨h₁.val + 1, hlt⟩ .right
                          (by simp [applyMove, hlt])
                        exact .head ⟨.right, hdN, hmN⟩ (ih k₀ (Nat.lt_succ_self k₀) q₂ _ p₁ _ rfl hrest)
                      · simp [hlt] at hm
              | findL q₂ =>
                  cases hsym : tapeSymAt w h₁ <;> cases hb : decide (h₁ = p₁) <;> cases d <;>
                    rw [hsym, hb] at hd <;> simp only [classicalToPebbleDelta] at hd
                  all_goals try exact False.elim (Bool.false_ne_true hd)
                  have hlast : h₁ = ⟨w.length + 1, by omega⟩ :=
                    Fin.ext ((tapeSymAt_eq_rightEnd_iff w h₁).mp hsym)
                  subst hlast
                  have hne : (⟨w.length + 1, by omega⟩ : Fin (w.length + 2)) ≠ p₁ :=
                    of_decide_eq_false hb
                  have hp_lt : p₁.val + 1 < w.length + 2 := by
                    have hne_val : p₁.val ≠ w.length + 1 := fun hv => hne (Fin.ext hv.symm)
                    have := p₁.isLt; omega
                  simp only [applyPebbleMove, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                    ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hm
                  rcases hm with ⟨rfl, rfl⟩
                  have hdN : N.delta q₁ (tapeSymAt (segEncodeP w) (flatIdx w p₁ ⟨w.length + 1, by omega⟩))
                      q₂ .right = true := by
                    rw [tapeSymAt_segEncodeP, tapeSymAt_last, hb]; exact hd
                  have hmN := applyMove_flatIdx_crossRight w p₁ hp_lt
                  obtain ⟨k', hk', hr'⟩ := findL_forced N w q₂ q p₁ h p hp_lt k₀
                    ⟨w.length, by omega⟩ (by dsimp only; omega) le_rfl (by simpa using hrest)
                  exact .head ⟨.right, hdN, hmN⟩
                    (ih k' (by omega) q₂ ⟨0, by omega⟩ ⟨p₁.val + 1, hp_lt⟩ _ rfl hr')
              | goL _ =>
                  cases hsym : tapeSymAt w h₁ <;> cases hb : decide (h₁ = p₁) <;> cases d <;>
                    rw [hsym, hb] at hd <;> simp [classicalToPebbleDelta] at hd
              | findR q₂ =>
                  cases hsym : tapeSymAt w h₁ <;> cases hb : decide (h₁ = p₁) <;> cases d <;>
                    rw [hsym, hb] at hd <;> simp only [classicalToPebbleDelta] at hd
                  all_goals try exact False.elim (Bool.false_ne_true hd)
                  have hz : h₁ = ⟨0, by omega⟩ :=
                    Fin.ext ((tapeSymAt_eq_leftEnd_iff w h₁).mp hsym)
                  subst hz
                  have hne : (⟨0, by omega⟩ : Fin (w.length + 2)) ≠ p₁ :=
                    of_decide_eq_false hb
                  have hp_pos : 0 < p₁.val := by
                    have hne_val : p₁.val ≠ 0 := fun hv => hne (Fin.ext hv.symm)
                    omega
                  simp only [applyPebbleMove, show (0 : ℕ) + 1 < w.length + 2 by omega,
                    ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hm
                  rcases hm with ⟨rfl, rfl⟩
                  have hdN : N.delta q₁ (tapeSymAt (segEncodeP w) (flatIdx w p₁ ⟨0, by omega⟩))
                      q₂ .left = true := by
                    rw [tapeSymAt_segEncodeP, tapeSymAt_zero, hb]; exact hd
                  have hmN := applyMove_flatIdx_crossLeft w p₁ hp_pos
                  obtain ⟨k', hk', hr'⟩ := findR_forced N w q₂ q p₁ h p hp_pos k₀
                    ⟨1, by omega⟩ le_rfl (by dsimp only; omega) (by simpa using hrest)
                  exact .head ⟨.left, hdN, hmN⟩
                    (ih k' (by omega) q₂ ⟨w.length + 1, by omega⟩ ⟨p₁.val - 1, by omega⟩ _ rfl hr')
              | goR _ =>
                  cases hsym : tapeSymAt w h₁ <;> cases hb : decide (h₁ = p₁) <;> cases d <;>
                    rw [hsym, hb] at hd <;> simp [classicalToPebbleDelta] at hd
    exact hstrong k q₀ h₀ p₀ _ rfl hk
  · intro hR
    have haux : ∀ {c₁ c₂ : Q × Fin ((segEncodeP w).length + 2)},
        N.Reach (segEncodeP w) c₁ c₂ →
        (classicalToPebble N).Reach w
          (.sim c₁.1, unflatH w c₁.2, unflatP w c₁.2)
          (.sim c₂.1, unflatH w c₂.2, unflatP w c₂.2) := by
      intro c₁ c₂ hreach
      induction hreach with
      | refl => exact .refl
      | @tail ca cb _ hst ih =>
          rcases ca with ⟨qa, idxa⟩
          rcases cb with ⟨qb, idxb⟩
          rcases hst with ⟨d, hd, hm⟩
          dsimp only at hd hm
          set ha := unflatH w idxa
          set pa := unflatP w idxa
          have hidxa : idxa = flatIdx w pa ha := (flatIdx_unflat w idxa).symm
          rw [hidxa, tapeSymAt_segEncodeP] at hd
          refine ih.trans ?_
          cases d with
          | stay =>
              simp only [applyMove, Option.some.injEq] at hm
              subst hm
              exact .single ⟨.stay, by simpa [classicalToPebble, classicalToPebbleDelta] using hd, rfl⟩
          | right =>
              by_cases hlast : ha.val = w.length + 1
              · have hha : ha = ⟨w.length + 1, by omega⟩ := Fin.ext hlast
                have hne : ha ≠ pa := by
                  intro heq
                  have hsym : tapeSymAt w ha = .rightEnd :=
                    (tapeSymAt_eq_rightEnd_iff w ha).mpr hlast
                  rw [hsym, decide_eq_true heq, encodeCell, N.validRight] at hd
                  cases hd
                have hp_lt : pa.val + 1 < w.length + 2 := by
                  have := pa.isLt
                  have hnv : pa.val ≠ w.length + 1 := fun hv => hne (Fin.ext (by omega))
                  omega
                have hm2 : idxb = flatIdx w ⟨pa.val + 1, hp_lt⟩ ⟨0, by omega⟩ := by
                  rw [hidxa, hha, applyMove_flatIdx_crossRight w pa hp_lt] at hm
                  cases hm; rfl
                rw [hm2, unflatH_flatIdx, unflatP_flatIdx]
                have hstep1 : (classicalToPebble N).Step w
                    (.sim qa, ha, pa) (.findL qb, ⟨w.length, by omega⟩, pa) := by
                  refine ⟨.left, ?_, ?_⟩
                  · dsimp only [classicalToPebble]
                    have hsym : tapeSymAt w ha = .rightEnd :=
                      (tapeSymAt_eq_rightEnd_iff w ha).mpr hlast
                    rw [hsym, decide_eq_false hne] at hd ⊢
                    exact hd
                  · simp only [applyPebbleMove, hlast, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                      ↓reduceDIte, Nat.add_sub_cancel]
                have hfind := findL_reach N w qb pa hp_lt (w.length - pa.val) (by omega)
                have hfinW : (⟨pa.val + (w.length - pa.val), by omega⟩ : Fin (w.length + 2)) =
                    ⟨w.length, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [hfinW] at hfind
                exact Relation.ReflTransGen.head hstep1 hfind
              · have hlt : ha.val + 1 < w.length + 2 := by have := ha.isLt; omega
                have hm2 : idxb = flatIdx w pa ⟨ha.val + 1, hlt⟩ := by
                  rw [hidxa, applyMove_flatIdx_within w pa ha ⟨ha.val + 1, hlt⟩ .right
                    (by simp [applyMove, hlt])] at hm
                  cases hm; rfl
                rw [hm2, unflatH_flatIdx, unflatP_flatIdx]
                refine .single ⟨.right, ?_, by simp [applyPebbleMove, hlt]⟩
                dsimp only [classicalToPebble]
                cases hsym : tapeSymAt w ha with
                | rightEnd => exact (hlast ((tapeSymAt_eq_rightEnd_iff w ha).mp hsym)).elim
                | leftEnd => rw [hsym] at hd; exact hd
                | sym a => rw [hsym] at hd; exact hd
          | left =>
              by_cases hz : ha.val = 0
              · have hha : ha = ⟨0, by omega⟩ := Fin.ext hz
                have hne : ha ≠ pa := by
                  intro heq
                  have hsym : tapeSymAt w ha = .leftEnd :=
                    (tapeSymAt_eq_leftEnd_iff w ha).mpr hz
                  rw [hsym, decide_eq_true heq, encodeCell, N.validLeft] at hd
                  cases hd
                have hp_pos : 0 < pa.val := by
                  have hnv : pa.val ≠ 0 := fun hv => hne (Fin.ext (by omega))
                  omega
                have hm2 : idxb = flatIdx w ⟨pa.val - 1, by omega⟩ ⟨w.length + 1, by omega⟩ := by
                  rw [hidxa, hha, applyMove_flatIdx_crossLeft w pa hp_pos] at hm
                  cases hm; rfl
                rw [hm2, unflatH_flatIdx, unflatP_flatIdx]
                have hstep1 : (classicalToPebble N).Step w
                    (.sim qa, ha, pa) (.findR qb, ⟨1, by omega⟩, pa) := by
                  refine ⟨.right, ?_, ?_⟩
                  · dsimp only [classicalToPebble]
                    have hsym : tapeSymAt w ha = .leftEnd :=
                      (tapeSymAt_eq_leftEnd_iff w ha).mpr hz
                    rw [hsym, decide_eq_false hne] at hd ⊢
                    exact hd
                  · simp only [applyPebbleMove, hz, Nat.zero_add,
                      show (1 : ℕ) < w.length + 2 by omega, ↓reduceDIte]
                have hfind := findR_reach N w qb pa hp_pos (pa.val - 1) (by omega)
                have hfin1 : (⟨pa.val - (pa.val - 1), by have := pa.isLt; omega⟩ : Fin (w.length + 2)) =
                    ⟨1, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [hfin1] at hfind
                exact Relation.ReflTransGen.head hstep1 hfind
              · have hm2 : idxb = flatIdx w pa ⟨ha.val - 1, by omega⟩ := by
                  rw [hidxa, applyMove_flatIdx_within w pa ha ⟨ha.val - 1, by omega⟩ .left
                    (by simp [applyMove, hz])] at hm
                  cases hm; rfl
                rw [hm2, unflatH_flatIdx, unflatP_flatIdx]
                refine .single ⟨.left, ?_, by simp [applyPebbleMove, hz]⟩
                dsimp only [classicalToPebble]
                cases hsym : tapeSymAt w ha with
                | leftEnd => exact (hz ((tapeSymAt_eq_leftEnd_iff w ha).mp hsym)).elim
                | rightEnd => rw [hsym] at hd; exact hd
                | sym a => rw [hsym] at hd; exact hd
    have hres := haux hR
    rw [unflatH_flatIdx, unflatP_flatIdx, unflatH_flatIdx, unflatP_flatIdx] at hres
    exact hres

/-- **Geffert–Ištoňová (2009) Theorem 3 (`2FA → pebble-2FA`, `5n` states):**
`classicalToPebble N` has `5 * |Q|` states, preserves determinism, and accepts `w` iff `N` accepts
`P(w)`. -/
theorem theorem3_classical_to_pebble {Q α : Type} [Fintype Q] [DecidableEq Q]
    (N : Classical2FA Q (SegSym α)) :
    Fintype.card (Trans3State Q) = 5 * Fintype.card Q ∧
    (N.IsDet → (classicalToPebble N).IsDet) ∧
    ∀ w, (classicalToPebble N).Accepts w ↔ N.Accepts (segEncodeP w) := by
  refine ⟨card_trans3State, classicalToPebble_isDet, fun w => ?_⟩
  have hinit : N.initCfg (segEncodeP w) =
      (N.start, flatIdx w ⟨0, by omega⟩ ⟨0, by omega⟩) := by
    apply Prod.ext; · rfl
    · apply Fin.ext; simp [Classical2FA.initCfg, flatIdx_val]
  constructor
  · rintro ⟨s, h, p, hR, hAcc⟩
    cases s with
    | sim q =>
        have hN := (classicalToPebble_reach_iff N w N.start q ⟨0, by omega⟩ ⟨0, by omega⟩ h p).mp hR
        rw [← hinit] at hN
        exact ⟨q, flatIdx w p h, hN, hAcc⟩
    | findL _ => cases hAcc
    | goL _ => cases hAcc
    | findR _ => cases hAcc
    | goR _ => cases hAcc
  · rintro ⟨q, idx, hR, hAcc⟩
    rw [hinit, ← flatIdx_unflat w idx] at hR
    have hP := (classicalToPebble_reach_iff N w N.start q ⟨0, by omega⟩ ⟨0, by omega⟩
      (unflatH w idx) (unflatP w idx)).mpr hR
    exact ⟨.sim q, unflatH w idx, unflatP w idx, hP, hAcc⟩

/-! ## Section 3: Theorems 4 & 5 (Upward Determinization & Complementation Collapses) -/

/-- **Geffert–Ištoňová (2009) Theorem 4 (Sakoda–Sipser Upward Determinization Collapse):**
If every `n`-state classical `2NFA` has an equivalent `2DFA` with at most `f n` states, then every
`m`-state `pebble-2NFA` has an equivalent `pebble-2DFA` with at most `5 * f (3 * m)` states. -/
theorem theorem4_sakoda_sipser_upward_collapse (f : ℕ → ℕ)
    (hClass : ∀ (β : Type) (n : ℕ) (A : Classical2FA (Fin n) β),
      ∃ (k : ℕ) (B : Classical2FA (Fin k) β),
        k ≤ f n ∧ B.IsDet ∧ ∀ v, B.Accepts v ↔ A.Accepts v) :
    ∀ (α : Type) (Q : Type) [Fintype Q] [DecidableEq Q] (M : Pebble2FA Q α),
      ∃ (k : ℕ) (M' : Pebble2FA (Fin k) α),
        k ≤ 5 * f (3 * Fintype.card Q) ∧ M'.IsDet ∧ ∀ w, M'.Accepts w ↔ M.Accepts w := by
  intro α Q _ _ M
  let A0 := pebbleToClassical M
  have hT2 := theorem2_pebble_to_classical M
  let e1 : Trans2State Q ≃ Fin (3 * Fintype.card Q) :=
    Fintype.equivFinOfCardEq hT2.1
  let A1 := A0.reindex e1
  obtain ⟨k0, B0, hk0, hB0_det, hB0_acc⟩ := hClass (SegSym α) (3 * Fintype.card Q) A1
  let P0 := classicalToPebble B0
  have hT3 := theorem3_classical_to_pebble B0
  let e2 : Trans3State (Fin k0) ≃ Fin (5 * k0) :=
    Fintype.equivFinOfCardEq (by rw [hT3.1, Fintype.card_fin])
  refine ⟨5 * k0, P0.reindex e2, Nat.mul_le_mul_left 5 hk0,
    Pebble2FA.reindex_isDet e2 (hT3.2.1 hB0_det), fun w => ?_⟩
  rw [Pebble2FA.reindex_accepts, hT3.2.2, hB0_acc, Classical2FA.reindex_accepts, hT2.2.2]

/-- Polynomial-degree preservation corollary of Theorem 4: if `f n ≤ c * n^d`, then
`5 * f (3 * m) ≤ (5 * c * 3^d) * m^d`. -/
theorem theorem4_poly_degree_preserved {f : ℕ → ℕ} {c d m : ℕ}
    (hf : ∀ n, f n ≤ c * n ^ d) :
    5 * f (3 * m) ≤ (5 * c * 3 ^ d) * m ^ d := by
  have h1 := Nat.mul_le_mul_left 5 (hf (3 * m))
  rw [Nat.mul_pow] at h1
  calc
    5 * f (3 * m) ≤ 5 * (c * (3 ^ d * m ^ d)) := h1
    _ = (5 * c * 3 ^ d) * m ^ d := by
      rw [Nat.mul_assoc, Nat.mul_assoc]

/-- **Geffert–Ištoňová (2009) Theorem 5 (Upward Complementation Collapse):**
If every `n`-state classical `2NFA` has a complement `2NFA` with at most `f n` states, then every
`m`-state `pebble-2NFA` has a complement `pebble-2NFA` with at most `5 * f (3 * m)` states. -/
theorem theorem5_complementation_upward_collapse (f : ℕ → ℕ)
    (hClass : ∀ (β : Type) (n : ℕ) (A : Classical2FA (Fin n) β),
      ∃ (k : ℕ) (B : Classical2FA (Fin k) β),
        k ≤ f n ∧ ∀ v, B.Accepts v ↔ ¬ A.Accepts v) :
    ∀ (α : Type) (Q : Type) [Fintype Q] [DecidableEq Q] (M : Pebble2FA Q α),
      ∃ (k : ℕ) (M' : Pebble2FA (Fin k) α),
        k ≤ 5 * f (3 * Fintype.card Q) ∧ ∀ w, M'.Accepts w ↔ ¬ M.Accepts w := by
  intro α Q _ _ M
  let A0 := pebbleToClassical M
  have hT2 := theorem2_pebble_to_classical M
  let e1 : Trans2State Q ≃ Fin (3 * Fintype.card Q) :=
    Fintype.equivFinOfCardEq hT2.1
  let A1 := A0.reindex e1
  obtain ⟨k0, B0, hk0, hB0_acc⟩ := hClass (SegSym α) (3 * Fintype.card Q) A1
  let P0 := classicalToPebble B0
  have hT3 := theorem3_classical_to_pebble B0
  let e2 : Trans3State (Fin k0) ≃ Fin (5 * k0) :=
    Fintype.equivFinOfCardEq (by rw [hT3.1, Fintype.card_fin])
  refine ⟨5 * k0, P0.reindex e2, Nat.mul_le_mul_left 5 hk0, fun w => ?_⟩
  rw [Pebble2FA.reindex_accepts, hT3.2.2, hB0_acc, Classical2FA.reindex_accepts, hT2.2.2]

/-! ## Section 4: Inline `(4n - 2)`-State Halting `2DFA` Complementation & Corollary 6 (`60m`) -/

/-- Computable `firstPred` on `PosState (w.length + 2) sub.n₀`: checks left predecessors at
`pos - 1` before right predecessors at `pos + 1`. -/
def cfgFirstPred {n : ℕ} {α : Type} {D : Det2DFA n α} (sub : NonAccSub n α D) (w : List α)
    (c : PosState (w.length + 2) sub.n₀) : Option (PosState (w.length + 2) sub.n₀) :=
  let leftOpt : Option (PosState (w.length + 2) sub.n₀) :=
    if hz : c.pos.val = 0 then none
    else
      let prevPos : Fin (w.length + 2) := ⟨c.pos.val - 1, by omega⟩
      (firstLeftPred sub c.st (tapeSymAt w prevPos)).map fun q => ⟨prevPos, q⟩
  match leftOpt with
  | some p => some p
  | none =>
      if hr : c.pos.val + 1 < w.length + 2 then
        let nextPos : Fin (w.length + 2) := ⟨c.pos.val + 1, hr⟩
        (firstRightPred sub c.st (tapeSymAt w nextPos)).map fun q => ⟨nextPos, q⟩
      else none

/-- Computable `nextSibling` on `PosState (w.length + 2) sub.n₀`. -/
def cfgNextSibling {n : ℕ} {α : Type} {D : Det2DFA n α} (sub : NonAccSub n α D) (w : List α)
    (c : PosState (w.length + 2) sub.n₀) : Option (PosState (w.length + 2) sub.n₀) :=
  match stepS sub c.st (tapeSymAt w c.pos) with
  | none => none
  | some (par, .R) =>
      if _hr : c.pos.val + 1 < w.length + 2 then
        match nextLeftSib sub c.st par (tapeSymAt w c.pos) with
        | some q' => some ⟨c.pos, q'⟩
        | none =>
            if hr2 : c.pos.val + 2 < w.length + 2 then
              let rPos : Fin (w.length + 2) := ⟨c.pos.val + 2, hr2⟩
              (firstRightPred sub par (tapeSymAt w rPos)).map fun q => ⟨rPos, q⟩
            else none
      else none
  | some (par, .L) =>
      if _hz : c.pos.val = 0 then none
      else (nextRightSib sub c.st par (tapeSymAt w c.pos)).map fun q' => ⟨c.pos, q'⟩

/-- Instantiation of `PNP.Sipser80BackwardDFSCore.TreeLocalOps` for `cfgStep sub w` over
`PosState (w.length + 2) sub.n₀`. -/
def cfgTreeLocalOps {n : ℕ} {α : Type} {D : Det2DFA n α} (sub : NonAccSub n α D) (w : List α) :
    TreeLocalOps (PosState (w.length + 2) sub.n₀) where
  step := cfgStep sub w
  firstPred := cfgFirstPred sub w
  nextSibling := cfgNextSibling sub w
  firstPred_some c p := by
    unfold cfgFirstPred
    dsimp only
    constructor
    · intro h
      by_cases hz : c.pos.val = 0
      · have hr1 : (0 : ℕ) + 1 < w.length + 2 := by omega
        have hpos1 : (⟨0 + 1, hr1⟩ : Fin (w.length + 2)) = ⟨c.pos.val + 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        simp only [hz, ↓reduceDIte, hr1] at h
        cases hR : firstRightPred sub c.st (tapeSymAt w ⟨0 + 1, hr1⟩) with
        | none => rw [hR] at h; cases h
        | some q =>
            rw [hR] at h; simp only [Option.map_some, Option.some.injEq] at h
            subst h
            rw [firstRightPred, firstFin_eq_some_iff] at hR
            simp only [decide_eq_true_eq] at hR
            refine ⟨(cfgStep_eq_some_iff sub w _ c).mpr (Or.inr ⟨by dsimp only; omega, hR.1⟩),
              fun x hx => ?_⟩
            rw [cfgStep_eq_some_iff] at hx
            rcases hx with ⟨hpos, _⟩ | ⟨hpos, hstep⟩
            · omega
            · have hpx : x.pos = ⟨0 + 1, hr1⟩ := Fin.ext (by dsimp only; omega)
              rw [hpx] at hstep
              have hqle := hR.2 x.st hstep
              by_cases hlt : q < x.st
              · exact le_of_lt ((posState_lt_iff _ x).mpr (Or.inr ⟨hpx.symm, hlt⟩))
              · have heq : q = x.st := le_antisymm hqle (le_of_not_gt hlt)
                rcases x with ⟨xp, xs⟩; dsimp only at hpx heq; rw [hpx, heq]
      · simp only [hz, ↓reduceDIte] at h
        cases hL : firstLeftPred sub c.st (tapeSymAt w ⟨c.pos.val - 1, by omega⟩) with
        | some q =>
            rw [hL] at h; simp only [Option.map_some, Option.some.injEq] at h
            subst h
            rw [firstLeftPred, firstFin_eq_some_iff] at hL
            simp only [decide_eq_true_eq] at hL
            refine ⟨(cfgStep_eq_some_iff sub w _ c).mpr (Or.inl ⟨by dsimp only; omega, hL.1⟩),
              fun x hx => ?_⟩
            rw [cfgStep_eq_some_iff] at hx
            rcases hx with ⟨hpos, hstep⟩ | ⟨hpos, _⟩
            · have hpx : x.pos = ⟨c.pos.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
              rw [hpx] at hstep
              have hqle := hL.2 x.st hstep
              by_cases hlt : q < x.st
              · exact le_of_lt ((posState_lt_iff _ x).mpr (Or.inr ⟨hpx.symm, hlt⟩))
              · have heq : q = x.st := le_antisymm hqle (le_of_not_gt hlt)
                rcases x with ⟨xp, xs⟩; dsimp only at hpx heq; rw [hpx, heq]
            · exact le_of_lt ((posState_lt_iff _ x).mpr (Or.inl (by
                change c.pos.val - 1 < x.pos.val; omega)))
        | none =>
            rw [hL] at h; simp only [Option.map_none] at h
            rw [firstLeftPred, firstFin_eq_none_iff] at hL
            by_cases hr : c.pos.val + 1 < w.length + 2
            · simp only [hr, ↓reduceDIte] at h
              cases hR : firstRightPred sub c.st (tapeSymAt w ⟨c.pos.val + 1, hr⟩) with
              | none => rw [hR] at h; cases h
              | some q =>
                  rw [hR] at h; simp only [Option.map_some, Option.some.injEq] at h
                  subst h
                  rw [firstRightPred, firstFin_eq_some_iff] at hR
                  simp only [decide_eq_true_eq] at hR
                  refine ⟨(cfgStep_eq_some_iff sub w _ c).mpr (Or.inr ⟨rfl, hR.1⟩),
                    fun x hx => ?_⟩
                  rw [cfgStep_eq_some_iff] at hx
                  rcases hx with ⟨hpos, hstep⟩ | ⟨hpos, hstep⟩
                  · have hpx : x.pos = ⟨c.pos.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
                    rw [hpx] at hstep
                    have := hL x.st
                    simp [hstep] at this
                  · have hpx : x.pos = ⟨c.pos.val + 1, hr⟩ := Fin.ext (by dsimp only; omega)
                    rw [hpx] at hstep
                    have hqle := hR.2 x.st hstep
                    by_cases hlt : q < x.st
                    · exact le_of_lt ((posState_lt_iff _ x).mpr (Or.inr ⟨hpx.symm, hlt⟩))
                    · have heq : q = x.st := le_antisymm hqle (le_of_not_gt hlt)
                      rcases x with ⟨xp, xs⟩; dsimp only at hpx heq; rw [hpx, heq]
            · simp [hr] at h
    · rintro ⟨hpstep, hpmin⟩
      rw [cfgStep_eq_some_iff] at hpstep
      rcases hpstep with ⟨hpos, hstep⟩ | ⟨hpos, hstep⟩
      · have hz : c.pos.val ≠ 0 := by omega
        have hpp : p.pos = ⟨c.pos.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
        simp only [hz, ↓reduceDIte]
        have hL : firstLeftPred sub c.st (tapeSymAt w ⟨c.pos.val - 1, by omega⟩) = some p.st := by
          rw [firstLeftPred, firstFin_eq_some_iff]
          simp only [decide_eq_true_eq]
          refine ⟨by rw [← hpp]; exact hstep, fun j hj => ?_⟩
          have hle := hpmin ⟨⟨c.pos.val - 1, by omega⟩, j⟩
            ((cfgStep_eq_some_iff sub w _ c).mpr (Or.inl ⟨by dsimp only; omega, hj⟩))
          by_contra hlt
          have hjlt : j < p.st := lt_of_not_ge hlt
          have := (posState_lt_iff ⟨⟨c.pos.val - 1, by omega⟩, j⟩ p).mpr (Or.inr ⟨hpp.symm, hjlt⟩)
          exact not_lt_of_ge hle this
        rw [hL]; simp only [Option.map_some, Option.some.injEq]
        rcases p with ⟨pp, ps⟩; dsimp only at hpp ⊢; rw [hpp]
      · have hr : c.pos.val + 1 < w.length + 2 := by have := p.pos.isLt; omega
        have hpp : p.pos = ⟨c.pos.val + 1, hr⟩ := Fin.ext (by dsimp only; omega)
        have hR : firstRightPred sub c.st (tapeSymAt w ⟨c.pos.val + 1, hr⟩) = some p.st := by
          rw [firstRightPred, firstFin_eq_some_iff]
          simp only [decide_eq_true_eq]
          refine ⟨by rw [← hpp]; exact hstep, fun j hj => ?_⟩
          have hle := hpmin ⟨⟨c.pos.val + 1, hr⟩, j⟩
            ((cfgStep_eq_some_iff sub w _ c).mpr (Or.inr ⟨rfl, hj⟩))
          by_contra hlt
          have hjlt : j < p.st := lt_of_not_ge hlt
          have := (posState_lt_iff ⟨⟨c.pos.val + 1, hr⟩, j⟩ p).mpr (Or.inr ⟨hpp.symm, hjlt⟩)
          exact not_lt_of_ge hle this
        by_cases hz : c.pos.val = 0
        · have hr1 : (0 : ℕ) + 1 < w.length + 2 := by omega
          have hposEq : (⟨0 + 1, hr1⟩ : Fin (w.length + 2)) = ⟨c.pos.val + 1, hr⟩ :=
            Fin.ext (by dsimp only; omega)
          simp only [hz, ↓reduceDIte, hr1]
          rw [hposEq, hR]
          simp only [Option.map_some, Option.some.injEq]
          rcases p with ⟨pp, ps⟩; dsimp only at hpp ⊢; rw [hpp]
        · have hLnone : firstLeftPred sub c.st (tapeSymAt w ⟨c.pos.val - 1, by omega⟩) = none := by
            rw [firstLeftPred, firstFin_eq_none_iff]
            intro j
            simp only [decide_eq_false_iff_not]
            intro hj
            have hle := hpmin ⟨⟨c.pos.val - 1, by omega⟩, j⟩
              ((cfgStep_eq_some_iff sub w _ c).mpr (Or.inl ⟨by dsimp only; omega, hj⟩))
            have hlt := (posState_lt_iff ⟨⟨c.pos.val - 1, by omega⟩, j⟩ p).mpr
              (Or.inl (by change c.pos.val - 1 < p.pos.val; omega))
            exact not_lt_of_ge hle hlt
          simp only [hz, ↓reduceDIte, hLnone, Option.map_none, hr, hR, Option.map_some,
            Option.some.injEq]
          rcases p with ⟨pp, ps⟩; dsimp only at hpp ⊢; rw [hpp]
  firstPred_none c := by
    unfold cfgFirstPred
    dsimp only
    constructor
    · intro h x hx
      rw [cfgStep_eq_some_iff] at hx
      rcases hx with ⟨hpos, hstep⟩ | ⟨hpos, hstep⟩
      · have hz : c.pos.val ≠ 0 := by omega
        simp only [hz, ↓reduceDIte] at h
        cases hL : firstLeftPred sub c.st (tapeSymAt w ⟨c.pos.val - 1, by omega⟩) with
        | some q => rw [hL] at h; simp at h
        | none =>
            rw [firstLeftPred, firstFin_eq_none_iff] at hL
            have hpx : x.pos = ⟨c.pos.val - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
            rw [hpx] at hstep
            have := hL x.st; simp [hstep] at this
      · have hr : c.pos.val + 1 < w.length + 2 := by have := x.pos.isLt; omega
        have hpx : x.pos = ⟨c.pos.val + 1, hr⟩ := Fin.ext (by dsimp only; omega)
        rw [hpx] at hstep
        have hRnone : firstRightPred sub c.st (tapeSymAt w ⟨c.pos.val + 1, hr⟩) = none := by
          by_cases hz : c.pos.val = 0
          · have hr1 : (0 : ℕ) + 1 < w.length + 2 := by omega
            have hposEq : (⟨0 + 1, hr1⟩ : Fin (w.length + 2)) = ⟨c.pos.val + 1, hr⟩ :=
              Fin.ext (by dsimp only; omega)
            simp only [hz, ↓reduceDIte, hr1, Option.map_eq_none_iff] at h
            rwa [hposEq] at h
          · simp only [hz, ↓reduceDIte] at h
            cases hL : firstLeftPred sub c.st (tapeSymAt w ⟨c.pos.val - 1, by omega⟩) with
            | some q => rw [hL] at h; simp at h
            | none => rw [hL] at h; simp only [Option.map_none, hr, ↓reduceDIte,
                Option.map_eq_none_iff] at h; exact h
        rw [firstRightPred, firstFin_eq_none_iff] at hRnone
        have := hRnone x.st; simp [hstep] at this
    · intro hnone
      have hRnone : ∀ (hr : c.pos.val + 1 < w.length + 2),
          firstRightPred sub c.st (tapeSymAt w ⟨c.pos.val + 1, hr⟩) = none := by
        intro hr
        rw [firstRightPred, firstFin_eq_none_iff]
        intro j; simp only [decide_eq_false_iff_not]; intro hj
        exact hnone ⟨⟨c.pos.val + 1, hr⟩, j⟩
          ((cfgStep_eq_some_iff sub w _ c).mpr (Or.inr ⟨rfl, hj⟩))
      by_cases hz : c.pos.val = 0
      · have hr1 : (0 : ℕ) + 1 < w.length + 2 := by omega
        have hposEq : (⟨0 + 1, hr1⟩ : Fin (w.length + 2)) = ⟨c.pos.val + 1, by omega⟩ :=
          Fin.ext (by dsimp only; omega)
        simp only [hz, ↓reduceDIte, hr1]
        rw [hposEq, hRnone (by omega)]; rfl
      · have hLnone : firstLeftPred sub c.st (tapeSymAt w ⟨c.pos.val - 1, by omega⟩) = none := by
          rw [firstLeftPred, firstFin_eq_none_iff]
          intro j; simp only [decide_eq_false_iff_not]; intro hj
          exact hnone ⟨⟨c.pos.val - 1, by omega⟩, j⟩
            ((cfgStep_eq_some_iff sub w _ c).mpr (Or.inl ⟨by dsimp only; omega, hj⟩))
        simp only [hz, ↓reduceDIte, hLnone, Option.map_none]
        split_ifs with hr
        · simp [hRnone hr]
        · rfl
  nextSibling_some c sib := by
    unfold cfgNextSibling
    cases hs : stepS sub c.st (tapeSymAt w c.pos) with
    | none =>
        constructor
        · intro h; cases h
        · rintro ⟨par, hpar, _⟩
          simp [cfgStep, hs] at hpar
    | some pd =>
        rcases pd with ⟨par, dir⟩
        cases dir with
        | R =>
            dsimp only
            constructor
            · intro h
              by_cases hr : c.pos.val + 1 < w.length + 2
              · simp only [hr, ↓reduceDIte] at h
                cases hL : nextLeftSib sub c.st par (tapeSymAt w c.pos) with
                | some q' =>
                    rw [hL] at h; cases h
                    rw [nextLeftSib, nextFin_eq_some_iff] at hL
                    simp only [decide_eq_true_eq] at hL
                    refine ⟨⟨⟨c.pos.val + 1, hr⟩, par⟩,
                      (cfgStep_eq_some_iff sub w _ _).mpr (Or.inl ⟨rfl, hs⟩),
                      (cfgStep_eq_some_iff sub w _ _).mpr (Or.inl ⟨rfl, hL.2.1⟩),
                      (posState_lt_iff _ _).mpr (Or.inr ⟨rfl, hL.1⟩), fun x hx hcx => ?_⟩
                    rw [cfgStep_eq_some_iff] at hx
                    rcases hx with ⟨hpos, hstep⟩ | ⟨hpos, _⟩
                    · have hpx : x.pos = c.pos := Fin.ext (by dsimp only at hpos; omega)
                      rw [hpx] at hstep
                      have hcst : c.st < x.st := by
                        rcases (posState_lt_iff c x).mp hcx with hp | ⟨_, hst⟩
                        · rw [hpx] at hp; exact (lt_irrefl _ hp).elim
                        · exact hst
                      have hle := hL.2.2 x.st hcst hstep
                      by_cases hlt : q' < x.st
                      · exact le_of_lt ((posState_lt_iff _ x).mpr (Or.inr ⟨hpx.symm, hlt⟩))
                      · have heq : q' = x.st := le_antisymm hle (le_of_not_gt hlt)
                        rcases x with ⟨xp, xs⟩; dsimp only at hpx heq; subst hpx; subst heq; exact le_rfl
                    · exact le_of_lt ((posState_lt_iff _ x).mpr (Or.inl (by
                        change c.pos.val < x.pos.val; dsimp only at hpos; omega)))
                | none =>
                    rw [hL] at h
                    rw [nextLeftSib, nextFin_eq_none_iff] at hL
                    by_cases hr2 : c.pos.val + 2 < w.length + 2
                    · simp only [hr2, ↓reduceDIte] at h
                      cases hR : firstRightPred sub par (tapeSymAt w ⟨c.pos.val + 2, hr2⟩) with
                      | none => rw [hR] at h; cases h
                      | some q =>
                          rw [hR] at h; simp only [Option.map_some, Option.some.injEq] at h
                          subst h
                          rw [firstRightPred, firstFin_eq_some_iff] at hR
                          simp only [decide_eq_true_eq] at hR
                          refine ⟨⟨⟨c.pos.val + 1, hr⟩, par⟩,
                            (cfgStep_eq_some_iff sub w _ _).mpr (Or.inl ⟨rfl, hs⟩),
                            (cfgStep_eq_some_iff sub w _ _).mpr (Or.inr ⟨rfl, hR.1⟩),
                            (posState_lt_iff _ _).mpr (Or.inl (by
                              change c.pos.val < c.pos.val + 2; omega)),
                            fun x hx hcx => ?_⟩
                          rw [cfgStep_eq_some_iff] at hx
                          rcases hx with ⟨hpos, hstep⟩ | ⟨hpos, hstep⟩
                          · have hpx : x.pos = c.pos := Fin.ext (by dsimp only at hpos; omega)
                            rw [hpx] at hstep
                            have hcst : c.st < x.st := by
                              rcases (posState_lt_iff c x).mp hcx with hp | ⟨_, hst⟩
                              · rw [hpx] at hp; exact (lt_irrefl _ hp).elim
                              · exact hst
                            have := hL x.st hcst; simp [hstep] at this
                          · have hpx : x.pos = ⟨c.pos.val + 2, hr2⟩ :=
                              Fin.ext (by dsimp only at hpos ⊢; omega)
                            rw [hpx] at hstep
                            have hle := hR.2 x.st hstep
                            by_cases hlt : q < x.st
                            · exact le_of_lt ((posState_lt_iff _ x).mpr (Or.inr ⟨hpx.symm, hlt⟩))
                            · have heq : q = x.st := le_antisymm hle (le_of_not_gt hlt)
                              rcases x with ⟨xp, xs⟩; dsimp only at hpx heq
                              subst hpx; subst heq; exact le_rfl
                    · simp [hr2] at h
              · simp [hr] at h
            · rintro ⟨parCfg, hcpar, hsibpar, hlt, hmin⟩
              have hcp : cfgStep sub w c = some parCfg := hcpar
              simp only [cfgStep, hs] at hcp
              by_cases hr : c.pos.val + 1 < w.length + 2
              · simp only [hr, ↓reduceDIte, Option.some.injEq] at hcp
                subst hcp
                simp only [hr, ↓reduceDIte]
                rw [cfgStep_eq_some_iff] at hsibpar
                rcases hsibpar with ⟨hpos, hstep⟩ | ⟨hpos, hstep⟩
                · have hspos : sib.pos = c.pos := Fin.ext (by dsimp at hpos; omega)
                  have hcst : c.st < sib.st := by
                    rcases (posState_lt_iff c sib).mp hlt with hp | ⟨_, hst⟩
                    · rw [hspos] at hp; exact (lt_irrefl _ hp).elim
                    · exact hst
                  have hL : nextLeftSib sub c.st par (tapeSymAt w c.pos) = some sib.st := by
                    rw [nextLeftSib, nextFin_eq_some_iff]
                    simp only [decide_eq_true_eq]
                    refine ⟨hcst, by rw [← hspos]; exact hstep, fun j hj hstepj => ?_⟩
                    have hle := hmin ⟨c.pos, j⟩
                      ((cfgStep_eq_some_iff sub w _ _).mpr (Or.inl ⟨rfl, hstepj⟩))
                      ((posState_lt_iff c ⟨c.pos, j⟩).mpr (Or.inr ⟨rfl, hj⟩))
                    by_contra hltj
                    have hjlt : j < sib.st := lt_of_not_ge hltj
                    exact not_lt_of_ge hle
                      ((posState_lt_iff ⟨c.pos, j⟩ sib).mpr (Or.inr ⟨hspos.symm, hjlt⟩))
                  rw [hL]; rcases sib with ⟨sp, ss⟩; dsimp only at hspos; subst hspos; rfl
                · have hr2 : c.pos.val + 2 < w.length + 2 := by
                    have := sib.pos.isLt; dsimp at hpos; omega
                  have hspos : sib.pos = ⟨c.pos.val + 2, hr2⟩ := Fin.ext (by dsimp at hpos ⊢; omega)
                  have hLnone : nextLeftSib sub c.st par (tapeSymAt w c.pos) = none := by
                    rw [nextLeftSib, nextFin_eq_none_iff]
                    intro j hj; simp only [decide_eq_false_iff_not]; intro hstepj
                    have hle := hmin ⟨c.pos, j⟩
                      ((cfgStep_eq_some_iff sub w _ _).mpr (Or.inl ⟨rfl, hstepj⟩))
                      ((posState_lt_iff c ⟨c.pos, j⟩).mpr (Or.inr ⟨rfl, hj⟩))
                    have hltj := (posState_lt_iff ⟨c.pos, j⟩ sib).mpr
                      (Or.inl (by change c.pos.val < sib.pos.val; rw [hspos]; dsimp; omega))
                    exact not_lt_of_ge hle hltj
                  have hR : firstRightPred sub par (tapeSymAt w ⟨c.pos.val + 2, hr2⟩) = some sib.st := by
                    rw [firstRightPred, firstFin_eq_some_iff]
                    simp only [decide_eq_true_eq]
                    refine ⟨by rw [← hspos]; exact hstep, fun j hstepj => ?_⟩
                    have hle := hmin ⟨⟨c.pos.val + 2, hr2⟩, j⟩
                      ((cfgStep_eq_some_iff sub w _ _).mpr (Or.inr ⟨rfl, hstepj⟩))
                      ((posState_lt_iff c _).mpr (Or.inl (by
                        change c.pos.val < c.pos.val + 2; omega)))
                    by_contra hltj
                    have hjlt : j < sib.st := lt_of_not_ge hltj
                    exact not_lt_of_ge hle ((posState_lt_iff _ sib).mpr (Or.inr ⟨hspos.symm, hjlt⟩))
                  rw [hLnone]
                  simp only [hr2, ↓reduceDIte, hR]
                  simp only [Option.map_some, Option.some.injEq]
                  rcases sib with ⟨sp, ss⟩; dsimp only at hspos; subst hspos; rfl
              · simp [hr] at hcp
        | L =>
            dsimp only
            constructor
            · intro h
              by_cases hz : c.pos.val = 0
              · simp [hz] at h
              · simp only [hz, ↓reduceDIte] at h
                cases hR : nextRightSib sub c.st par (tapeSymAt w c.pos) with
                | none => rw [hR] at h; cases h
                | some q' =>
                    rw [hR] at h; simp only [Option.map_some, Option.some.injEq] at h
                    subst h
                    rw [nextRightSib, nextFin_eq_some_iff] at hR
                    simp only [decide_eq_true_eq] at hR
                    refine ⟨⟨⟨c.pos.val - 1, by omega⟩, par⟩,
                      (cfgStep_eq_some_iff sub w _ _).mpr (Or.inr ⟨by dsimp only; omega, hs⟩),
                      (cfgStep_eq_some_iff sub w _ _).mpr (Or.inr ⟨by dsimp only; omega, hR.2.1⟩),
                      (posState_lt_iff _ _).mpr (Or.inr ⟨rfl, hR.1⟩), fun x hx hcx => ?_⟩
                    rw [cfgStep_eq_some_iff] at hx
                    rcases hx with ⟨hpos, _⟩ | ⟨hpos, hstep⟩
                    · have : x.pos.val < c.pos.val := by dsimp only at hpos; omega
                      rcases (posState_lt_iff c x).mp hcx with hp | ⟨heq, _⟩
                      · change c.pos.val < x.pos.val at hp; omega
                      · rw [heq] at this; exact (lt_irrefl _ this).elim
                    · have hpx : x.pos = c.pos := Fin.ext (by dsimp only at hpos; omega)
                      rw [hpx] at hstep
                      have hcst : c.st < x.st := by
                        rcases (posState_lt_iff c x).mp hcx with hp | ⟨_, hst⟩
                        · rw [hpx] at hp; exact (lt_irrefl _ hp).elim
                        · exact hst
                      have hle := hR.2.2 x.st hcst hstep
                      by_cases hlt : q' < x.st
                      · exact le_of_lt ((posState_lt_iff _ x).mpr (Or.inr ⟨hpx.symm, hlt⟩))
                      · have heq : q' = x.st := le_antisymm hle (le_of_not_gt hlt)
                        rcases x with ⟨xp, xs⟩; dsimp only at hpx heq; subst hpx; subst heq; exact le_rfl
            · rintro ⟨parCfg, hcpar, hsibpar, hlt, hmin⟩
              have hcp : cfgStep sub w c = some parCfg := hcpar
              simp only [cfgStep, hs] at hcp
              by_cases hz : c.pos.val = 0
              · simp [hz] at hcp
              · simp only [hz, ↓reduceDIte, Option.some.injEq] at hcp
                subst hcp
                simp only [hz, ↓reduceDIte]
                rw [cfgStep_eq_some_iff] at hsibpar
                rcases hsibpar with ⟨hpos, _⟩ | ⟨hpos, hstep⟩
                · have : sib.pos.val < c.pos.val := by dsimp at hpos; omega
                  rcases (posState_lt_iff c sib).mp hlt with hp | ⟨heq, _⟩
                  · change c.pos.val < sib.pos.val at hp; omega
                  · rw [heq] at this; exact (lt_irrefl _ this).elim
                · have hspos : sib.pos = c.pos := Fin.ext (by dsimp at hpos; omega)
                  have hcst : c.st < sib.st := by
                    rcases (posState_lt_iff c sib).mp hlt with hp | ⟨_, hst⟩
                    · rw [hspos] at hp; exact (lt_irrefl _ hp).elim
                    · exact hst
                  have hR : nextRightSib sub c.st par (tapeSymAt w c.pos) = some sib.st := by
                    rw [nextRightSib, nextFin_eq_some_iff]
                    simp only [decide_eq_true_eq]
                    refine ⟨hcst, by rw [← hspos]; exact hstep, fun j hj hstepj => ?_⟩
                    have hle := hmin ⟨c.pos, j⟩
                      ((cfgStep_eq_some_iff sub w _ _).mpr (Or.inr ⟨by dsimp; omega, hstepj⟩))
                      ((posState_lt_iff c ⟨c.pos, j⟩).mpr (Or.inr ⟨rfl, hj⟩))
                    by_contra hltj
                    have hjlt : j < sib.st := lt_of_not_ge hltj
                    exact not_lt_of_ge hle
                      ((posState_lt_iff ⟨c.pos, j⟩ sib).mpr (Or.inr ⟨hspos.symm, hjlt⟩))
                  rw [hR]; simp only [Option.map_some, Option.some.injEq]
                  rcases sib with ⟨sp, ss⟩; dsimp only at hspos; subst hspos; rfl
  nextSibling_none c := by
    unfold cfgNextSibling
    cases hs : stepS sub c.st (tapeSymAt w c.pos) with
    | none => exact ⟨fun _ => Or.inl (by simp [cfgStep, hs]), fun _ => rfl⟩
    | some pd =>
        rcases pd with ⟨par, dir⟩
        cases dir with
        | R =>
            dsimp only
            by_cases hr : c.pos.val + 1 < w.length + 2
            · simp only [hr, ↓reduceDIte]
              have hstepc : cfgStep sub w c = some ⟨⟨c.pos.val + 1, hr⟩, par⟩ := by
                simp [cfgStep, hs, hr]
              constructor
              · intro h
                right
                refine ⟨⟨⟨c.pos.val + 1, hr⟩, par⟩, hstepc, fun x hcx hx => ?_⟩
                rw [cfgStep_eq_some_iff] at hx
                rcases hx with ⟨hpos, hstep⟩ | ⟨hpos, hstep⟩
                · cases hL : nextLeftSib sub c.st par (tapeSymAt w c.pos) with
                  | some q' => rw [hL] at h; cases h
                  | none =>
                      rw [nextLeftSib, nextFin_eq_none_iff] at hL
                      have hpx : x.pos = c.pos := Fin.ext (by dsimp at hpos; omega)
                      rw [hpx] at hstep
                      have hcst : c.st < x.st := by
                        rcases (posState_lt_iff c x).mp hcx with hp | ⟨_, hst⟩
                        · rw [hpx] at hp; exact (lt_irrefl _ hp).elim
                        · exact hst
                      have := hL x.st hcst; simp [hstep] at this
                · have hr2 : c.pos.val + 2 < w.length + 2 := by
                    have := x.pos.isLt; dsimp at hpos; omega
                  cases hL : nextLeftSib sub c.st par (tapeSymAt w c.pos) with
                  | some q' => rw [hL] at h; cases h
                  | none =>
                      rw [hL] at h
                      simp only [hr2, ↓reduceDIte, Option.map_eq_none_iff] at h
                      rw [firstRightPred, firstFin_eq_none_iff] at h
                      have hpx : x.pos = ⟨c.pos.val + 2, hr2⟩ :=
                        Fin.ext (by dsimp at hpos ⊢; omega)
                      rw [hpx] at hstep
                      have := h x.st; simp [hstep] at this
              · rintro (hnone | ⟨parCfg, hcpar, hno⟩)
                · rw [hstepc] at hnone; cases hnone
                · rw [hstepc] at hcpar; cases hcpar
                  have hLnone : nextLeftSib sub c.st par (tapeSymAt w c.pos) = none := by
                    rw [nextLeftSib, nextFin_eq_none_iff]
                    intro j hj; simp only [decide_eq_false_iff_not]; intro hstepj
                    exact hno ⟨c.pos, j⟩ ((posState_lt_iff c _).mpr (Or.inr ⟨rfl, hj⟩))
                      ((cfgStep_eq_some_iff sub w _ _).mpr (Or.inl ⟨rfl, hstepj⟩))
                  rw [hLnone]
                  split_ifs with hr2
                  · simp only [Option.map_eq_none_iff]
                    rw [firstRightPred, firstFin_eq_none_iff]
                    intro j; simp only [decide_eq_false_iff_not]; intro hstepj
                    exact hno ⟨⟨c.pos.val + 2, hr2⟩, j⟩
                      ((posState_lt_iff c _).mpr (Or.inl (by change c.pos.val < c.pos.val + 2; omega)))
                      ((cfgStep_eq_some_iff sub w _ _).mpr (Or.inr ⟨rfl, hstepj⟩))
                  · rfl
            · exact ⟨fun _ => Or.inl (by simp [cfgStep, hs, hr]), fun _ => by simp [hr]⟩
        | L =>
            dsimp only
            by_cases hz : c.pos.val = 0
            · exact ⟨fun _ => Or.inl (by simp [cfgStep, hs, hz]), fun _ => by simp [hz]⟩
            · simp only [hz, ↓reduceDIte, Option.map_eq_none_iff]
              have hstepc : cfgStep sub w c = some ⟨⟨c.pos.val - 1, by omega⟩, par⟩ := by
                simp [cfgStep, hs, hz]
              constructor
              · intro h
                right
                refine ⟨⟨⟨c.pos.val - 1, by omega⟩, par⟩, hstepc, fun x hcx hx => ?_⟩
                rw [nextRightSib, nextFin_eq_none_iff] at h
                rw [cfgStep_eq_some_iff] at hx
                rcases hx with ⟨hpos, _⟩ | ⟨hpos, hstep⟩
                · have : x.pos.val < c.pos.val := by dsimp at hpos; omega
                  rcases (posState_lt_iff c x).mp hcx with hp | ⟨heq, _⟩
                  · change c.pos.val < x.pos.val at hp; omega
                  · rw [heq] at this; exact (lt_irrefl _ this).elim
                · have hpx : x.pos = c.pos := Fin.ext (by dsimp at hpos; omega)
                  rw [hpx] at hstep
                  have hcst : c.st < x.st := by
                    rcases (posState_lt_iff c x).mp hcx with hp | ⟨_, hst⟩
                    · rw [hpx] at hp; exact (lt_irrefl _ hp).elim
                    · exact hst
                  have := h x.st hcst; simp [hstep] at this
              · rintro (hnone | ⟨parCfg, hcpar, hno⟩)
                · rw [hstepc] at hnone; cases hnone
                · rw [hstepc] at hcpar; cases hcpar
                  rw [nextRightSib, nextFin_eq_none_iff]
                  intro j hj; simp only [decide_eq_false_iff_not]; intro hstepj
                  exact hno ⟨c.pos, j⟩ ((posState_lt_iff c _).mpr (Or.inr ⟨rfl, hj⟩))
                    ((cfgStep_eq_some_iff sub w _ _).mpr (Or.inr ⟨by dsimp; omega, hstepj⟩))

/-- State space of size `4 * n₀ + 2 ≤ 4 * n - 2` for the inline halting `2DFA` complementation. -/
inductive ComplState (n₀ : ℕ) where
  -- Outer left-to-right scanner finding the next direct-acceptor root.
  | scan
  -- Accepting sink entered after exhausting all roots without visiting `(0, startS)`.
  | acc
  -- Checking left predecessors of `p` (at cell `pos - 1`).
  | dfsL (p : Fin n₀)
  -- Mid-transition at cell `pos` before checking right predecessors of `p` (at cell `pos + 1`).
  | dfsM (p : Fin n₀)
  -- Checking right predecessors of `p` (at cell `pos + 1`).
  | dfsR (p : Fin n₀)
  -- Ascending from `(p, pos)` (`DFSFlag.up`), halting rejecting on `(startS, 0)`.
  | dfsU (p : Fin n₀)
  deriving DecidableEq, Repr

/-- `Fintype` instance for `ComplState n₀`. -/
instance instFintypeComplState (n₀ : ℕ) : Fintype (ComplState n₀) :=
  Fintype.ofEquiv (Bool ⊕ (Fin n₀ × Fin 4))
    ⟨fun x => match x with
      | .inl false => .scan
      | .inl true => .acc
      | .inr (p, i) => match i.val with
        | 0 => .dfsL p | 1 => .dfsM p | 2 => .dfsR p | _ => .dfsU p,
     fun s => match s with
      | .scan => .inl false
      | .acc => .inl true
      | .dfsL p => .inr (p, ⟨0, by omega⟩)
      | .dfsM p => .inr (p, ⟨1, by omega⟩)
      | .dfsR p => .inr (p, ⟨2, by omega⟩)
      | .dfsU p => .inr (p, ⟨3, by omega⟩),
     fun x => by
       rcases x with (_ | _) | ⟨p, ⟨v, hv⟩⟩
       · rfl
       · rfl
       · match v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl,
     fun s => by cases s <;> rfl⟩

/-- Exact cardinality `Fintype.card (ComplState n₀) = 4 * n₀ + 2`. -/
theorem card_complState (n₀ : ℕ) :
    Fintype.card (ComplState n₀) = 4 * n₀ + 2 := by
  let e : ComplState n₀ ≃ Bool ⊕ (Fin n₀ × Fin 4) :=
    ⟨fun s => match s with
      | .scan => .inl false | .acc => .inl true
      | .dfsL p => .inr (p, ⟨0, by omega⟩) | .dfsM p => .inr (p, ⟨1, by omega⟩)
      | .dfsR p => .inr (p, ⟨2, by omega⟩) | .dfsU p => .inr (p, ⟨3, by omega⟩),
     fun x => match x with
      | .inl false => .scan | .inl true => .acc
      | .inr (p, i) => match i.val with
        | 0 => .dfsL p | 1 => .dfsM p | 2 => .dfsR p | _ => .dfsU p,
     fun s => by cases s <;> rfl,
     fun x => by
       rcases x with (_ | _) | ⟨p, ⟨v, hv⟩⟩
       · rfl
       · rfl
       · match v with | 0 => rfl | 1 => rfl | 2 => rfl | 3 => rfl⟩
  rw [Fintype.card_congr e, Fintype.card_sum, Fintype.card_bool, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin]
  omega

/-- Helper predicate testing `.leftEnd` without requiring `DecidableEq α`. -/
def isLeftEndSym {α : Type} : TapeSym α → Bool
  | .leftEnd => true
  | _ => false

/-- Helper dispatching the start of `DFSFlag.down` for state `p` from a cell reading `s`:
if `s = .leftEnd`, move right into `dfsR p`; otherwise move left into `dfsL p`. -/
def enterDownMove {n₀ : ℕ} {α : Type} (p : Fin n₀) (s : TapeSym α) :
    Option (ComplState n₀ × MoveDir) :=
  match s with
  | .leftEnd => some (.dfsR p, .right)
  | _ => some (.dfsL p, .left)

/-- Deterministic partial transition table of the `(4n₀ + 2)`-state halting backward-DFS
complementation `2DFA`. -/
def complStep {n : ℕ} {α : Type} {D : Det2DFA n α} (sub : NonAccSub n α D) :
    ComplState sub.n₀ → TapeSym α → Option (ComplState sub.n₀ × MoveDir)
  | .acc, _ => none
  | .scan, s =>
      match firstRootAt sub s with
      | some p => enterDownMove p s
      | none =>
          match s with
          | .rightEnd => some (.acc, .stay)
          | _ => some (.scan, .right)
  | .dfsL p, s =>
      match firstLeftPred sub p s with
      | some q => enterDownMove q s
      | none =>
          match s with
          | .rightEnd => none
          | _ => some (.dfsM p, .right)
  | .dfsM p, s =>
      match s with
      | .rightEnd => some (.dfsU p, .stay)
      | _ => some (.dfsR p, .right)
  | .dfsR p, s =>
      match s with
      | .leftEnd => none
      | _ =>
          match firstRightPred sub p s with
          | some q => some (.dfsL q, .left)
          | none => some (.dfsU p, .left)
  | .dfsU p, s =>
      if isLeftEndSym s && decide (p = sub.startS) then none
      else
        match stepS sub p s with
        | some (par, .R) =>
            match nextLeftSib sub p par s with
            | some p' => enterDownMove p' s
            | none =>
                match s with
                | .rightEnd => none
                | _ => some (.dfsM par, .right)
        | some (par, .L) =>
            match s with
            | .leftEnd => none
            | _ =>
                match nextRightSib sub p par s with
                | some p' => some (.dfsL p', .left)
                | none => some (.dfsU par, .left)
        | none =>
            match nextRootAt sub p s with
            | some p' => enterDownMove p' s
            | none =>
                match s with
                | .rightEnd => some (.acc, .stay)
                | _ => some (.scan, .right)

/-- `complStep` never moves left off `.leftEnd`. -/
theorem complStep_validLeft {n : ℕ} {α : Type} {D : Det2DFA n α} (sub : NonAccSub n α D)
    (q q' : ComplState sub.n₀) : complStep sub q .leftEnd ≠ some (q', .left) := by
  cases q with
  | acc => simp [complStep]
  | scan =>
      unfold complStep
      cases h : firstRootAt sub .leftEnd <;> simp [h, enterDownMove]
  | dfsL p =>
      unfold complStep
      cases h : firstLeftPred sub p .leftEnd <;> simp [h, enterDownMove]
  | dfsM p => simp [complStep]
  | dfsR p => simp [complStep]
  | dfsU p =>
      unfold complStep
      by_cases hcond : (isLeftEndSym (α := α) .leftEnd && decide (p = sub.startS)) = true
      · simp [hcond]
      · have hcondF : (isLeftEndSym (α := α) .leftEnd && decide (p = sub.startS)) = false :=
          Bool.eq_false_iff.mpr hcond
        simp only [hcondF, Bool.false_eq_true, ↓reduceIte]
        cases hst : stepS sub p .leftEnd with
        | none => cases hnr : nextRootAt sub p .leftEnd <;> simp [enterDownMove]
        | some pd =>
            rcases pd with ⟨par, dir⟩
            cases dir with
            | L => simp
            | R => cases hnl : nextLeftSib sub p par .leftEnd <;> simp [hnl, enterDownMove]

/-- `complStep` never moves right off `.rightEnd`. -/
theorem complStep_validRight {n : ℕ} {α : Type} {D : Det2DFA n α} (sub : NonAccSub n α D)
    (q q' : ComplState sub.n₀) : complStep sub q .rightEnd ≠ some (q', .right) := by
  cases q with
  | acc => simp [complStep]
  | scan =>
      unfold complStep
      cases h : firstRootAt sub .rightEnd <;> simp [h, enterDownMove]
  | dfsL p =>
      unfold complStep
      cases h : firstLeftPred sub p .rightEnd <;> simp [h, enterDownMove]
  | dfsM p => simp [complStep]
  | dfsR p =>
      unfold complStep
      cases h : firstRightPred sub p .rightEnd <;> simp [h]
  | dfsU p =>
      unfold complStep
      simp only [isLeftEndSym, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      cases hst : stepS sub p .rightEnd with
      | none => cases hnr : nextRootAt sub p .rightEnd <;> simp [enterDownMove]
      | some pd =>
          rcases pd with ⟨par, dir⟩
          cases dir with
          | L => cases hnr : nextRightSib sub p par .rightEnd <;> simp [hnr]
          | R => cases hnl : nextLeftSib sub p par .rightEnd <;> simp [hnl, enterDownMove]

/-- The computable `(4n₀ + 2)`-state halting deterministic `2DFA` complementing `D`. -/
def compl2DFA {n : ℕ} {α : Type} {D : Det2DFA n α} (sub : NonAccSub n α D) :
    Classical2FA (ComplState sub.n₀) α :=
  Classical2FA.ofDet .scan (fun s => match s with | .acc => true | _ => false)
    (complStep sub) (complStep_validLeft sub) (complStep_validRight sub)

/-- `compl2DFA sub` is deterministic. -/
theorem compl2DFA_isDet {n : ℕ} {α : Type} {D : Det2DFA n α} (sub : NonAccSub n α D) :
    (compl2DFA sub).IsDet :=
  Classical2FA.ofDet_isDet _ _ _ _ _

/-- Auxiliary non-accepting reachability for `Classical2FA`. -/
def CReachNoAcc {Q α : Type} (A : Classical2FA Q α) (w : List α) :
    ℕ → Q × Fin (w.length + 2) → Q × Fin (w.length + 2) → Prop
  | 0, c₁, c₂ => c₁ = c₂ ∧ A.accept c₁.1 = false
  | t + 1, c₁, c₃ =>
      A.accept c₁.1 = false ∧ ∃ c₂, A.Step w c₁ c₂ ∧ CReachNoAcc A w t c₂ c₃

/-- Transitivity of `CReachNoAcc`. -/
theorem cReachNoAcc_trans {Q α : Type} {A : Classical2FA Q α} {w : List α} :
    ∀ {t₁ t₂ c₁ c₂ c₃}, CReachNoAcc A w t₁ c₁ c₂ → CReachNoAcc A w t₂ c₂ c₃ →
      CReachNoAcc A w (t₁ + t₂) c₁ c₃
  | 0, _, _, _, _, ⟨rfl, _⟩, h2 => by simpa using h2
  | _ + 1, _, _, _, _, ⟨ha, cm, hs, h1⟩, h2 => by
      rw [Nat.succ_add]; exact ⟨ha, cm, hs, cReachNoAcc_trans h1 h2⟩

/-- `CReachNoAcc` yields both `ReachIn` and `accept = false` along every prefix step. -/
theorem cReachNoAcc_spec {Q α : Type} {A : Classical2FA Q α} (hDet : A.IsDet) (w : List α) :
    ∀ {t c₁ c₂}, CReachNoAcc A w t c₁ c₂ →
      A.ReachIn w t c₁ c₂ ∧
        ∀ s ≤ t, ∀ mid, A.ReachIn w s c₁ mid → A.accept mid.1 = false
  | 0, _, _, ⟨rfl, ha⟩ => ⟨.zero _, fun s hs _ hm => by
      have : s = 0 := by omega
      subst this; cases hm; exact ha⟩
  | _ + 1, _, _, ⟨ha, _, hs, hr⟩ => by
      obtain ⟨hR, hNo⟩ := cReachNoAcc_spec hDet w hr
      refine ⟨.step hs hR, fun s hs' mid hm => ?_⟩
      cases hm with
      | zero _ => exact ha
      | step h1 h2 =>
          have heq := Classical2FA.step_unique_of_isDet hDet h1 hs
          subst heq
          exact hNo _ (Nat.le_of_succ_le_succ hs') mid h2

/-- Canonical encoding of a Sipser `DFSState` into a configuration of `compl2DFA sub`. -/
def encodeDFSState {n : ℕ} {α : Type} {D : Det2DFA n α} (sub : NonAccSub n α D) (w : List α)
    (st : DFSState (PosState (w.length + 2) sub.n₀)) :
    ComplState sub.n₀ × Fin (w.length + 2) :=
  match st.flag with
  | .down =>
      if hz : st.cfg.pos.val = 0 then (.dfsR st.cfg.st, ⟨1, by omega⟩)
      else (.dfsL st.cfg.st, ⟨st.cfg.pos.val - 1, by omega⟩)
  | .up => (.dfsU st.cfg.st, st.cfg.pos)

/-- Helper: entering `enterDownMove p (tapeSymAt w pos)` from `pos` lands in
`encodeDFSState sub w ⟨⟨pos, p⟩, .down⟩`. -/
theorem enterDownMove_lands {n : ℕ} {α : Type} {D : Det2DFA n α} (sub : NonAccSub n α D)
    (w : List α) (q : ComplState sub.n₀) (pos : Fin (w.length + 2)) (p : Fin sub.n₀)
    (hstep : complStep sub q (tapeSymAt w pos) = enterDownMove p (tapeSymAt w pos)) :
    (compl2DFA sub).Step w (q, pos) (encodeDFSState sub w ⟨⟨pos, p⟩, .down⟩) := by
  rw [compl2DFA, Classical2FA.ofDet_step_iff]
  unfold encodeDFSState
  dsimp only
  by_cases hz : pos.val = 0
  · have hL : tapeSymAt w pos = .leftEnd := (tapeSymAt_eq_leftEnd_iff w pos).mpr hz
    rw [hL] at hstep
    simp only [hz, ↓reduceDIte, enterDownMove] at hstep ⊢
    refine ⟨.right, by rw [hL]; exact hstep, ?_⟩
    simp [applyMove, hz, show (1 : ℕ) < w.length + 2 by omega]
  · have hneL : tapeSymAt w pos ≠ .leftEnd := fun h =>
      hz ((tapeSymAt_eq_leftEnd_iff w pos).mp h)
    simp only [hz, ↓reduceDIte]
    have hed : enterDownMove p (tapeSymAt w pos) = some (.dfsL p, .left) := by
      cases hs : tapeSymAt w pos with
      | leftEnd => exact (hneL hs).elim
      | sym a => rfl
      | rightEnd => rfl
    rw [hed] at hstep
    exact ⟨.left, hstep, by simp [applyMove, hz]⟩

/-- **Lockstep Simulation of `sipserStep` (`1–3` micro-steps):**
Whenever `sipserStep (cfgTreeLocalOps sub w) st = some st'` and `st ≠ ⟨⟨0, startS⟩, .up⟩`,
`compl2DFA sub` moves from `encodeDFSState st` to `encodeDFSState st'` without ever visiting
`.acc`. -/
theorem compl2DFA_simulates_sipserStep {n : ℕ} {α : Type} {D : Det2DFA n α}
    (sub : NonAccSub n α D) (w : List α)
    (st st' : DFSState (PosState (w.length + 2) sub.n₀))
    (hneStart : st ≠ ⟨⟨⟨0, by omega⟩, sub.startS⟩, .up⟩)
    (hstep : sipserStep (cfgTreeLocalOps sub w) st = some st') :
    ∃ t, 1 ≤ t ∧
      CReachNoAcc (compl2DFA sub) w t (encodeDFSState sub w st) (encodeDFSState sub w st') := by
  rcases st with ⟨⟨pos, p⟩, flag⟩
  cases flag with
  | down =>
      unfold sipserStep at hstep
      dsimp only [cfgTreeLocalOps, cfgFirstPred] at hstep
      by_cases hz : pos.val = 0
      · have hpos0 : pos = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext hz
        clear hz
        subst hpos0
        have hr1 : (0 : ℕ) + 1 < w.length + 2 := by omega
        simp only [↓reduceDIte, hr1] at hstep
        have henc : encodeDFSState sub w ⟨⟨⟨0, by omega⟩, p⟩, .down⟩ =
            (.dfsR p, ⟨1, by omega⟩) := by simp [encodeDFSState]
        have hneL1 : tapeSymAt w ⟨1, by omega⟩ ≠ .leftEnd := fun h => by
          have := (tapeSymAt_eq_leftEnd_iff w ⟨1, by omega⟩).mp h; simp at this
        rw [henc]
        cases hR : firstRightPred sub p (tapeSymAt w ⟨1, by omega⟩) with
        | some q =>
            rw [hR] at hstep; simp only [Option.map_some, Option.some.injEq] at hstep
            subst hstep
            have hs1 : (compl2DFA sub).Step w (.dfsR p, ⟨1, by omega⟩)
                (encodeDFSState sub w ⟨⟨⟨1, by omega⟩, q⟩, .down⟩) := by
              rw [compl2DFA, Classical2FA.ofDet_step_iff]
              refine ⟨.left, ?_, by simp [encodeDFSState, applyMove]⟩
              dsimp only [complStep]
              cases hs : tapeSymAt w ⟨1, by omega⟩ with
              | leftEnd => exact (hneL1 hs).elim
              | sym a => rw [hs] at hR; simp [encodeDFSState, hR]
              | rightEnd => rw [hs] at hR; simp [encodeDFSState, hR]
            exact ⟨1, le_rfl, rfl, _, hs1, rfl, by simp [encodeDFSState, compl2DFA, Classical2FA.ofDet]⟩
        | none =>
            rw [hR] at hstep; simp only [Option.map_none, Option.some.injEq] at hstep
            subst hstep
            have hs1 : (compl2DFA sub).Step w (.dfsR p, ⟨1, by omega⟩)
                (encodeDFSState sub w ⟨⟨⟨0, by omega⟩, p⟩, .up⟩) := by
              rw [compl2DFA, Classical2FA.ofDet_step_iff]
              refine ⟨.left, ?_, by simp [encodeDFSState, applyMove]⟩
              dsimp only [complStep]
              cases hs : tapeSymAt w ⟨1, by omega⟩ with
              | leftEnd => exact (hneL1 hs).elim
              | sym a => rw [hs] at hR; simp [encodeDFSState, hR]
              | rightEnd => rw [hs] at hR; simp [encodeDFSState, hR]
            exact ⟨1, le_rfl, rfl, _, hs1, rfl, rfl⟩
      · simp only [hz, ↓reduceDIte] at hstep
        have henc : encodeDFSState sub w ⟨⟨pos, p⟩, .down⟩ =
            (.dfsL p, ⟨pos.val - 1, by omega⟩) := by simp [encodeDFSState, hz]
        rw [henc]
        cases hL : firstLeftPred sub p (tapeSymAt w ⟨pos.val - 1, by omega⟩) with
        | some q =>
            rw [hL] at hstep; simp only [Option.map_some, Option.some.injEq] at hstep
            subst hstep
            have hs1 := enterDownMove_lands sub w (.dfsL p) ⟨pos.val - 1, by omega⟩ q
              (by simp [complStep, hL])
            exact ⟨1, le_rfl, rfl, _, hs1, rfl, by
              unfold encodeDFSState; split_ifs <;> rfl⟩
        | none =>
            rw [hL] at hstep; simp only [Option.map_none] at hstep
            have hneR : tapeSymAt w ⟨pos.val - 1, by omega⟩ ≠ .rightEnd := fun h => by
              have h1 := (tapeSymAt_eq_rightEnd_iff w ⟨pos.val - 1, by omega⟩).mp h
              have h2 := pos.isLt
              dsimp only at h1; omega
            have hstepM : (compl2DFA sub).Step w
                (.dfsL p, ⟨pos.val - 1, by omega⟩) (.dfsM p, pos) := by
              rw [compl2DFA, Classical2FA.ofDet_step_iff]
              refine ⟨.right, ?_, ?_⟩
              · dsimp only [complStep]; rw [hL]
                cases hs : tapeSymAt w ⟨pos.val - 1, by omega⟩ with
                | rightEnd => exact (hneR hs).elim
                | leftEnd => rfl
                | sym a => rfl
              · simp only [applyMove, show pos.val - 1 + 1 < w.length + 2 by have := pos.isLt; omega,
                  ↓reduceDIte, Option.some.injEq]
                exact Fin.ext (by dsimp only; omega)
            by_cases hr : pos.val + 1 < w.length + 2
            · simp only [hr, ↓reduceDIte] at hstep
              have hneR2 : tapeSymAt w pos ≠ .rightEnd := fun h => by
                have := (tapeSymAt_eq_rightEnd_iff w pos).mp h; omega
              have hstepR : (compl2DFA sub).Step w
                  (.dfsM p, pos) (.dfsR p, ⟨pos.val + 1, hr⟩) := by
                rw [compl2DFA, Classical2FA.ofDet_step_iff]
                refine ⟨.right, ?_, by simp [applyMove, hr]⟩
                dsimp only [complStep]
                cases hs : tapeSymAt w pos with
                | rightEnd => exact (hneR2 hs).elim
                | leftEnd => rfl
                | sym a => rfl
              have hneL2 : tapeSymAt w ⟨pos.val + 1, hr⟩ ≠ .leftEnd := fun h => by
                have := (tapeSymAt_eq_leftEnd_iff w ⟨pos.val + 1, hr⟩).mp h; simp at this
              cases hR : firstRightPred sub p (tapeSymAt w ⟨pos.val + 1, hr⟩) with
              | some q =>
                  rw [hR] at hstep; simp only [Option.map_some, Option.some.injEq] at hstep
                  subst hstep
                  have hstep3 : (compl2DFA sub).Step w
                      (.dfsR p, ⟨pos.val + 1, hr⟩)
                      (encodeDFSState sub w ⟨⟨⟨pos.val + 1, hr⟩, q⟩, .down⟩) := by
                    rw [compl2DFA, Classical2FA.ofDet_step_iff]
                    refine ⟨.left, ?_, by simp [encodeDFSState, applyMove]⟩
                    dsimp only [complStep]
                    cases hs : tapeSymAt w ⟨pos.val + 1, hr⟩ with
                    | leftEnd => exact (hneL2 hs).elim
                    | sym a => rw [hs] at hR; simp [encodeDFSState, hR]
                    | rightEnd => rw [hs] at hR; simp [encodeDFSState, hR]
                  exact ⟨3, by omega, rfl, _, hstepM, rfl, _, hstepR, rfl, _, hstep3, rfl, by
                    simp [encodeDFSState, compl2DFA, Classical2FA.ofDet]⟩
              | none =>
                  rw [hR] at hstep; simp only [Option.map_none, Option.some.injEq] at hstep
                  subst hstep
                  have hstep3 : (compl2DFA sub).Step w
                      (.dfsR p, ⟨pos.val + 1, hr⟩) (.dfsU p, pos) := by
                    rw [compl2DFA, Classical2FA.ofDet_step_iff]
                    refine ⟨.left, ?_, by simp [applyMove]⟩
                    dsimp only [complStep]
                    cases hs : tapeSymAt w ⟨pos.val + 1, hr⟩ with
                    | leftEnd => exact (hneL2 hs).elim
                    | sym a => rw [hs] at hR; simp [hR]
                    | rightEnd => rw [hs] at hR; simp [hR]
                  exact ⟨3, by omega, rfl, _, hstepM, rfl, _, hstepR, rfl, _, hstep3, rfl, rfl⟩
            · simp only [hr, ↓reduceDIte, Option.some.injEq] at hstep
              subst hstep
              have hRpos : tapeSymAt w pos = .rightEnd :=
                (tapeSymAt_eq_rightEnd_iff w pos).mpr (by have := pos.isLt; omega)
              have hstep2 : (compl2DFA sub).Step w (.dfsM p, pos) (.dfsU p, pos) := by
                rw [compl2DFA, Classical2FA.ofDet_step_iff]
                exact ⟨.stay, by simp [complStep, hRpos], rfl⟩
              exact ⟨2, by omega, rfl, _, hstepM, rfl, _, hstep2, rfl, rfl⟩
  | up =>
      have hnotS : (isLeftEndSym (tapeSymAt w pos) && decide (p = sub.startS)) = false := by
        cases hs : tapeSymAt w pos with
        | sym a => rfl
        | rightEnd => rfl
        | leftEnd =>
            simp only [isLeftEndSym, Bool.true_and, decide_eq_false_iff_not]
            intro hpeq
            apply hneStart
            have hpos0 : pos = ⟨0, by omega⟩ := Fin.ext ((tapeSymAt_eq_leftEnd_iff w pos).mp hs)
            rw [hpos0, hpeq]
      unfold sipserStep at hstep
      dsimp only [cfgTreeLocalOps, cfgNextSibling, cfgStep] at hstep
      cases hs : stepS sub p (tapeSymAt w pos) with
      | none => rw [hs] at hstep; cases hstep
      | some pd =>
          rcases pd with ⟨par, dir⟩
          rw [hs] at hstep
          cases dir with
          | R =>
              dsimp only at hstep
              by_cases hr : pos.val + 1 < w.length + 2
              · simp only [hr, ↓reduceDIte] at hstep
                cases hL : nextLeftSib sub p par (tapeSymAt w pos) with
                | some p' =>
                    rw [hL] at hstep; cases hstep
                    have hs1 := enterDownMove_lands sub w (.dfsU p) pos p'
                      (by simp [complStep, hnotS, hs, hL])
                    exact ⟨1, le_rfl, rfl, _, hs1, rfl, by
                      unfold encodeDFSState; split_ifs <;> rfl⟩
                | none =>
                    rw [hL] at hstep
                    have hneR : tapeSymAt w pos ≠ .rightEnd := fun h => by
                      have := (tapeSymAt_eq_rightEnd_iff w pos).mp h; omega
                    have hstepM : (compl2DFA sub).Step w
                        (.dfsU p, pos) (.dfsM par, ⟨pos.val + 1, hr⟩) := by
                      rw [compl2DFA, Classical2FA.ofDet_step_iff]
                      refine ⟨.right, ?_, by simp [applyMove, hr]⟩
                      dsimp only [complStep]
                      simp only [hnotS, Bool.false_eq_true, ↓reduceIte, hs, hL]
                    by_cases hr2 : pos.val + 2 < w.length + 2
                    · simp only [hr2, ↓reduceDIte] at hstep
                      have hneR2 : tapeSymAt w ⟨pos.val + 1, hr⟩ ≠ .rightEnd := fun h => by
                        have := (tapeSymAt_eq_rightEnd_iff w ⟨pos.val + 1, hr⟩).mp h
                        dsimp only at this; omega
                      have hstepR : (compl2DFA sub).Step w
                          (.dfsM par, ⟨pos.val + 1, hr⟩) (.dfsR par, ⟨pos.val + 2, hr2⟩) := by
                        rw [compl2DFA, Classical2FA.ofDet_step_iff]
                        refine ⟨.right, ?_, by simp [applyMove, hr2]⟩
                        dsimp only [complStep]
                        cases hsym : tapeSymAt w ⟨pos.val + 1, hr⟩ with
                        | rightEnd => exact (hneR2 hsym).elim
                        | leftEnd => rfl
                        | sym a => rfl
                      have hneL2 : tapeSymAt w ⟨pos.val + 2, hr2⟩ ≠ .leftEnd := fun h => by
                        have := (tapeSymAt_eq_leftEnd_iff w ⟨pos.val + 2, hr2⟩).mp h; simp at this
                      cases hR : firstRightPred sub par (tapeSymAt w ⟨pos.val + 2, hr2⟩) with
                      | some q =>
                          rw [hR] at hstep; simp only [Option.map_some, Option.some.injEq] at hstep
                          subst hstep
                          have hstep3 : (compl2DFA sub).Step w
                              (.dfsR par, ⟨pos.val + 2, hr2⟩)
                              (encodeDFSState sub w ⟨⟨⟨pos.val + 2, hr2⟩, q⟩, .down⟩) := by
                            rw [compl2DFA, Classical2FA.ofDet_step_iff]
                            refine ⟨.left, ?_, by simp [encodeDFSState, applyMove]⟩
                            dsimp only [complStep]
                            cases hsym : tapeSymAt w ⟨pos.val + 2, hr2⟩ with
                            | leftEnd => exact (hneL2 hsym).elim
                            | sym a => rw [hsym] at hR; simp [encodeDFSState, hR]
                            | rightEnd => rw [hsym] at hR; simp [encodeDFSState, hR]
                          exact ⟨3, by omega, rfl, _, hstepM, rfl, _, hstepR, rfl, _, hstep3, rfl,
                            by simp [encodeDFSState, compl2DFA, Classical2FA.ofDet]⟩
                      | none =>
                          rw [hR] at hstep
                          simp only [Option.map_none, Option.map_some, Option.some.injEq] at hstep
                          subst hstep
                          have hstep3 : (compl2DFA sub).Step w
                              (.dfsR par, ⟨pos.val + 2, hr2⟩)
                              (.dfsU par, ⟨pos.val + 1, hr⟩) := by
                            rw [compl2DFA, Classical2FA.ofDet_step_iff]
                            refine ⟨.left, ?_, by simp [applyMove]⟩
                            dsimp only [complStep]
                            cases hsym : tapeSymAt w ⟨pos.val + 2, hr2⟩ with
                            | leftEnd => exact (hneL2 hsym).elim
                            | sym a => rw [hsym] at hR; simp [hR]
                            | rightEnd => rw [hsym] at hR; simp [hR]
                          exact ⟨3, by omega, rfl, _, hstepM, rfl, _, hstepR, rfl, _, hstep3, rfl, rfl⟩
                    · simp only [hr2, ↓reduceDIte, Option.map_some, Option.some.injEq] at hstep
                      subst hstep
                      have hRpos : tapeSymAt w ⟨pos.val + 1, hr⟩ = .rightEnd :=
                        (tapeSymAt_eq_rightEnd_iff w _).mpr (by dsimp only; omega)
                      have hstep2 : (compl2DFA sub).Step w
                          (.dfsM par, ⟨pos.val + 1, hr⟩) (.dfsU par, ⟨pos.val + 1, hr⟩) := by
                        rw [compl2DFA, Classical2FA.ofDet_step_iff]
                        exact ⟨.stay, by simp [complStep, hRpos], rfl⟩
                      exact ⟨2, by omega, rfl, _, hstepM, rfl, _, hstep2, rfl, rfl⟩
              · simp [hr] at hstep
          | L =>
              dsimp only at hstep
              by_cases hz : pos.val = 0
              · simp [hz] at hstep
              · simp only [hz, ↓reduceDIte] at hstep
                have hneL : tapeSymAt w pos ≠ .leftEnd := fun h =>
                  hz ((tapeSymAt_eq_leftEnd_iff w pos).mp h)
                cases hR : nextRightSib sub p par (tapeSymAt w pos) with
                | some p' =>
                    rw [hR] at hstep; simp only [Option.map_some, Option.some.injEq] at hstep
                    subst hstep
                    have hs1 : (compl2DFA sub).Step w (.dfsU p, pos)
                        (encodeDFSState sub w ⟨⟨pos, p'⟩, .down⟩) := by
                      rw [compl2DFA, Classical2FA.ofDet_step_iff]
                      refine ⟨.left, ?_, by simp [encodeDFSState, hz, applyMove]⟩
                      dsimp only [complStep]
                      simp only [hnotS, Bool.false_eq_true, ↓reduceIte, hs]
                      cases hsym : tapeSymAt w pos with
                      | leftEnd => exact (hneL hsym).elim
                      | sym a => rw [hsym] at hR; simp [encodeDFSState, hz, hR]
                      | rightEnd => rw [hsym] at hR; simp [encodeDFSState, hz, hR]
                    exact ⟨1, le_rfl, rfl, _, hs1, rfl, by
                      simp [encodeDFSState, hz, compl2DFA, Classical2FA.ofDet]⟩
                | none =>
                    rw [hR] at hstep
                    simp only [Option.map_none, Option.map_some, Option.some.injEq] at hstep
                    subst hstep
                    have hs1 : (compl2DFA sub).Step w (.dfsU p, pos)
                        (.dfsU par, ⟨pos.val - 1, by omega⟩) := by
                      rw [compl2DFA, Classical2FA.ofDet_step_iff]
                      refine ⟨.left, ?_, by simp [applyMove, hz]⟩
                      dsimp only [complStep]
                      simp only [hnotS, Bool.false_eq_true, ↓reduceIte, hs]
                      cases hsym : tapeSymAt w pos with
                      | leftEnd => exact (hneL hsym).elim
                      | sym a => rw [hsym] at hR; simp [hR]
                      | rightEnd => rw [hsym] at hR; simp [hR]
                    exact ⟨1, le_rfl, rfl, _, hs1, rfl, rfl⟩

/-- Every `target ∈ ReachTree ops.step root` is visited specifically with flag `.up` during the
`2 * |ReachTree|`-step Sipser Euler tour (lifting `Sipser80BackwardDFSCore.sipserRunFrom_exact`
and `sipserDFS_visits_exact`). -/
theorem sipserDFS_visits_up_iff {C : Type} [Fintype C] [DecidableEq C] [LinearOrder C]
    [DecidableRel (α := C) (· < ·)]
    (ops : TreeLocalOps C) (root : C) (hroot : ops.step root = none) (target : C) :
    (∃ k < 2 * (ReachTree ops.step root).card,
      sipserRunFrom ops ⟨root, .down⟩ k = some ⟨target, .up⟩) ↔
      target ∈ ReachTree ops.step root := by
  constructor
  · rintro ⟨k, hk, hrun⟩
    exact (sipserDFS_visits_exact ops root hroot target).mp ⟨k, hk, .up, hrun⟩
  · intro hmem
    let T := ReachTree ops.step root
    let N := 2 * T.card
    let allStates : Finset (DFSState C) :=
      (T ×ˢ (Finset.univ : Finset DFSFlag)).image fun p => ⟨p.1, p.2⟩
    have hcard_all : allStates.card = N := by
      have hinj : Function.Injective (fun p : C × DFSFlag => (⟨p.1, p.2⟩ : DFSState C)) := by
        rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; cases h; rfl
      rw [Finset.card_image_of_injective _ hinj, Finset.card_product,
        Finset.card_univ, card_dfsFlag, Nat.mul_comm]
    let visitFn : Fin N → DFSState C := fun i =>
      (sipserRunFrom ops ⟨root, .down⟩ i.val).getD ⟨root, .down⟩
    have hvisit_spec : ∀ i : Fin N,
        sipserRunFrom ops ⟨root, .down⟩ i.val = some (visitFn i) ∧
        (visitFn i).cfg ∈ T ∧
        eulerPot ops root hroot (visitFn i) = N - 1 - i.val := by
      intro i
      obtain ⟨st, hst, hmem', hpot⟩ := sipserRunFrom_exact ops root hroot i.val i.isLt
      have hv : visitFn i = st := by dsimp [visitFn]; rw [hst]; rfl
      rw [hv]
      exact ⟨hst, hmem', hpot⟩
    have hinj : Function.Injective visitFn := by
      intro i j hij
      have hi := (hvisit_spec i).2.2
      have hj := (hvisit_spec j).2.2
      rw [hij] at hi
      apply Fin.ext
      have := i.isLt; have := j.isLt; omega
    have himg_sub : Finset.univ.image visitFn ⊆ allStates := by
      intro st hst
      rw [Finset.mem_image] at hst
      obtain ⟨i, _, rfl⟩ := hst
      rw [Finset.mem_image]
      exact ⟨((visitFn i).cfg, (visitFn i).flag),
        Finset.mem_product.mpr ⟨(hvisit_spec i).2.1, Finset.mem_univ _⟩, by cases visitFn i; rfl⟩
    have himg_eq : Finset.univ.image visitFn = allStates := by
      apply Finset.eq_of_subset_of_card_le himg_sub
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hcard_all]
    have ht_in : (⟨target, .up⟩ : DFSState C) ∈ allStates := by
      rw [Finset.mem_image]
      exact ⟨(target, .up), Finset.mem_product.mpr ⟨hmem, Finset.mem_univ _⟩, rfl⟩
    rw [← himg_eq, Finset.mem_image] at ht_in
    obtain ⟨i, _, hi⟩ := ht_in
    refine ⟨i.val, i.isLt, ?_⟩
    have hs := (hvisit_spec i).1
    rw [hi] at hs
    exact hs

/-- Multi-step lockstep simulation of `sipserRunFrom` up to step `k` when `⟨(0, startS), .up⟩` is
not visited at any strictly earlier step `j < k`. -/
theorem compl2DFA_simulates_sipserRun {n : ℕ} {α : Type} {D : Det2DFA n α}
    (sub : NonAccSub n α D) (w : List α) (root : PosState (w.length + 2) sub.n₀) :
    ∀ (k : ℕ) (st : DFSState (PosState (w.length + 2) sub.n₀)),
      sipserRunFrom (cfgTreeLocalOps sub w) ⟨root, .down⟩ k = some st →
      (∀ j < k, sipserRunFrom (cfgTreeLocalOps sub w) ⟨root, .down⟩ j ≠
        some ⟨⟨⟨0, by omega⟩, sub.startS⟩, .up⟩) →
      ∃ t, CReachNoAcc (compl2DFA sub) w t
        (encodeDFSState sub w ⟨root, .down⟩) (encodeDFSState sub w st) := by
  intro k
  induction k with
  | zero =>
      intro st hrun _
      simp only [sipserRunFrom, Option.some.injEq] at hrun
      subst hrun
      exact ⟨0, rfl, by unfold encodeDFSState; split_ifs <;> rfl⟩
  | succ k ih =>
      intro st hrun hno
      simp only [sipserRunFrom] at hrun
      cases hprev : sipserRunFrom (cfgTreeLocalOps sub w) ⟨root, .down⟩ k with
      | none => rw [hprev] at hrun; cases hrun
      | some stPrev =>
          rw [hprev, Option.bind_some] at hrun
          obtain ⟨t₁, ht₁⟩ := ih stPrev hprev (fun j hj => hno j (Nat.lt_succ_of_lt hj))
          have hne : stPrev ≠ ⟨⟨⟨0, by omega⟩, sub.startS⟩, .up⟩ := by
            intro heq
            exact hno k (Nat.lt_succ_self k) (by rw [hprev, heq])
          obtain ⟨t₂, _, ht₂⟩ := compl2DFA_simulates_sipserStep sub w stPrev st hne hrun
          exact ⟨t₁ + t₂, cReachNoAcc_trans ht₁ ht₂⟩

/-- Per-root behavior of `compl2DFA sub`:
- If `(0, startS)` reaches `root`, then from `encodeDFSState ⟨root, .down⟩`, `compl2DFA sub`
  reaches `(.dfsU sub.startS, 0)` without visiting `.acc`, and halts rejecting there.
- Otherwise, `compl2DFA sub` reaches `(.dfsU root.st, root.pos)` without visiting `.acc`. -/
theorem compl2DFA_root_behaviour {n : ℕ} {α : Type} {D : Det2DFA n α}
    (sub : NonAccSub n α D) (w : List α) (root : PosState (w.length + 2) sub.n₀)
    (hda : directAcc sub root.st (tapeSymAt w root.pos) = true) :
    (Reaches (cfgStep sub w) ⟨⟨0, by omega⟩, sub.startS⟩ root →
      ∃ t, CReachNoAcc (compl2DFA sub) w t
        (encodeDFSState sub w ⟨root, .down⟩) (.dfsU sub.startS, ⟨0, by omega⟩) ∧
        ∀ c', ¬ (compl2DFA sub).Step w (.dfsU sub.startS, ⟨0, by omega⟩) c') ∧
    (¬ Reaches (cfgStep sub w) ⟨⟨0, by omega⟩, sub.startS⟩ root →
      ∃ t, CReachNoAcc (compl2DFA sub) w t
        (encodeDFSState sub w ⟨root, .down⟩) (.dfsU root.st, root.pos)) := by
  let ops := cfgTreeLocalOps sub w
  have hroot : ops.step root = none := cfgStep_eq_none_of_directAcc sub w root hda
  have hhaltStart : ∀ c', ¬ (compl2DFA sub).Step w (.dfsU sub.startS, ⟨0, by omega⟩) c' := by
    intro c' hc'
    rw [compl2DFA, Classical2FA.ofDet_step_iff] at hc'
    rcases hc' with ⟨d, hd, _⟩
    dsimp only at hd
    rw [tapeSymAt_zero] at hd
    simp [complStep, isLeftEndSym] at hd
  constructor
  · intro hreach
    have hmem : (⟨⟨0, by omega⟩, sub.startS⟩ : PosState (w.length + 2) sub.n₀) ∈
        ReachTree ops.step root := mem_reachTree_iff.mpr hreach
    have hex := (sipserDFS_visits_up_iff ops root hroot ⟨⟨0, by omega⟩, sub.startS⟩).mpr hmem
    classical
    let k₀ := Nat.find hex
    have hk₀ := Nat.find_spec hex
    have hmin : ∀ j < k₀, sipserRunFrom ops ⟨root, .down⟩ j ≠
        some ⟨⟨⟨0, by omega⟩, sub.startS⟩, .up⟩ := by
      intro j hj heq
      exact Nat.find_min hex hj ⟨lt_trans hj hk₀.1, heq⟩
    obtain ⟨t, ht⟩ := compl2DFA_simulates_sipserRun sub w root k₀
      ⟨⟨⟨0, by omega⟩, sub.startS⟩, .up⟩ hk₀.2 hmin
    exact ⟨t, ht, hhaltStart⟩
  · intro hnreach
    have hnotmem : (⟨⟨0, by omega⟩, sub.startS⟩ : PosState (w.length + 2) sub.n₀) ∉
        ReachTree ops.step root := fun hm => hnreach (mem_reachTree_iff.mp hm)
    have hrunEnd := (sipserRunFrom_none_at_2card ops root hroot).1
    have hpos : 1 ≤ (ReachTree ops.step root).card :=
      Finset.card_pos.mpr ⟨root, root_mem_reachTree ops.step root⟩
    have hno : ∀ j < 2 * (ReachTree ops.step root).card - 1,
        sipserRunFrom ops ⟨root, .down⟩ j ≠ some ⟨⟨⟨0, by omega⟩, sub.startS⟩, .up⟩ := by
      intro j hj heq
      exact hnotmem ((sipserDFS_visits_up_iff ops root hroot _).mp ⟨j, by omega, heq⟩)
    obtain ⟨t, ht⟩ := compl2DFA_simulates_sipserRun sub w root
      (2 * (ReachTree ops.step root).card - 1) ⟨root, .up⟩ hrunEnd hno
    exact ⟨t, ht⟩

/-- Sweep through all roots at cell `pos` starting from `(.dfsU p, pos)` (where `p` is a root at
`pos` whose DFS has just finished without finding `(0, startS)`): either halts rejecting if some
later root `p' > p` at `pos` reaches from `(0, startS)`, or reaches the end-of-cell exit
(`(.scan, pos + 1)` if `pos + 1 < w.length + 2`, or a single-step pre-`.acc` configuration at
`pos = w.length + 1`). -/
theorem compl2DFA_cell_tail {n : ℕ} {α : Type} {D : Det2DFA n α} (sub : NonAccSub n α D)
    (w : List α) (pos : Fin (w.length + 2)) :
    ∀ (rem : ℕ), ∀ (p : Fin sub.n₀),
      p.val + rem = sub.n₀ →
      directAcc sub p (tapeSymAt w pos) = true →
      (⟨pos, p⟩ : PosState (w.length + 2) sub.n₀) ≠ ⟨⟨0, by omega⟩, sub.startS⟩ →
      ((∃ p' : Fin sub.n₀, p < p' ∧ directAcc sub p' (tapeSymAt w pos) = true ∧
          Reaches (cfgStep sub w) ⟨⟨0, by omega⟩, sub.startS⟩ ⟨pos, p'⟩) →
        ∃ t, CReachNoAcc (compl2DFA sub) w t (.dfsU p, pos) (.dfsU sub.startS, ⟨0, by omega⟩) ∧
          ∀ c', ¬ (compl2DFA sub).Step w (.dfsU sub.startS, ⟨0, by omega⟩) c') ∧
      ((∀ p' : Fin sub.n₀, p < p' → directAcc sub p' (tapeSymAt w pos) = true →
          ¬ Reaches (cfgStep sub w) ⟨⟨0, by omega⟩, sub.startS⟩ ⟨pos, p'⟩) →
        if hr : pos.val + 1 < w.length + 2 then
          ∃ t, CReachNoAcc (compl2DFA sub) w t (.dfsU p, pos) (.scan, ⟨pos.val + 1, hr⟩)
        else
          ∃ t pLast, CReachNoAcc (compl2DFA sub) w t (.dfsU p, pos) (.dfsU pLast, pos) ∧
            (compl2DFA sub).Step w (.dfsU pLast, pos) (.acc, pos)) := by
  intro rem
  induction rem using Nat.strong_induction_on with
  | _ rem ih =>
      intro p hrem hda hneS
      have hnotS : (isLeftEndSym (tapeSymAt w pos) && decide (p = sub.startS)) = false := by
        cases hs : tapeSymAt w pos with
        | sym a => rfl
        | rightEnd => rfl
        | leftEnd =>
            simp only [isLeftEndSym, Bool.true_and, decide_eq_false_iff_not]
            intro hpeq
            apply hneS
            have hpos0 : pos = ⟨0, by omega⟩ := Fin.ext ((tapeSymAt_eq_leftEnd_iff w pos).mp hs)
            rw [hpos0, hpeq]
      have hstepNone : stepS sub p (tapeSymAt w pos) = none := by
        simp only [directAcc, decide_eq_true_eq] at hda
        simp [stepS, hda]
      cases hnxt : nextRootAt sub p (tapeSymAt w pos) with
      | none =>
          rw [nextRootAt, nextFin_eq_none_iff] at hnxt
          constructor
          · rintro ⟨p', hlt, hda', _⟩
            have := hnxt p' hlt; rw [hda'] at this; cases this
          · intro _
            by_cases hr : pos.val + 1 < w.length + 2
            · simp only [hr, ↓reduceDIte]
              have hneR : tapeSymAt w pos ≠ .rightEnd := fun h => by
                have := (tapeSymAt_eq_rightEnd_iff w pos).mp h; omega
              have hs1 : (compl2DFA sub).Step w (.dfsU p, pos) (.scan, ⟨pos.val + 1, hr⟩) := by
                rw [compl2DFA, Classical2FA.ofDet_step_iff]
                refine ⟨.right, ?_, by simp [applyMove, hr]⟩
                dsimp only [complStep]
                simp only [hnotS, Bool.false_eq_true, ↓reduceIte, hstepNone]
                have hnxt' : nextRootAt sub p (tapeSymAt w pos) = none := by
                  rw [nextRootAt, nextFin_eq_none_iff]; exact hnxt
                rw [hnxt']
              exact ⟨1, rfl, _, hs1, rfl, rfl⟩
            · simp only [hr, ↓reduceDIte]
              have hR : tapeSymAt w pos = .rightEnd :=
                (tapeSymAt_eq_rightEnd_iff w pos).mpr (by have := pos.isLt; omega)
              have hsAcc : (compl2DFA sub).Step w (.dfsU p, pos) (.acc, pos) := by
                rw [compl2DFA, Classical2FA.ofDet_step_iff]
                refine ⟨.stay, ?_, rfl⟩
                dsimp only [complStep]
                simp only [hnotS, Bool.false_eq_true, ↓reduceIte, hstepNone]
                have hnxt' : nextRootAt sub p (tapeSymAt w pos) = none := by
                  rw [nextRootAt, nextFin_eq_none_iff]; exact hnxt
                rw [hnxt', hR]
              exact ⟨0, p, ⟨rfl, rfl⟩, hsAcc⟩
      | some p₁ =>
          have hnxt_spec := (nextFin_eq_some_iff p p₁ (fun q => directAcc sub q (tapeSymAt w pos))).mp hnxt
          have hpp1 : p < p₁ := hnxt_spec.1
          have hda1 : directAcc sub p₁ (tapeSymAt w pos) = true := hnxt_spec.2.1
          have hmin1 := hnxt_spec.2.2
          have hstep1 : (compl2DFA sub).Step w (.dfsU p, pos)
              (encodeDFSState sub w ⟨⟨pos, p₁⟩, .down⟩) :=
            enterDownMove_lands sub w (.dfsU p) pos p₁
              (by simp [complStep, hnotS, hstepNone, hnxt])
          have hreach1 : CReachNoAcc (compl2DFA sub) w 1 (.dfsU p, pos)
              (encodeDFSState sub w ⟨⟨pos, p₁⟩, .down⟩) :=
            ⟨rfl, _, hstep1, rfl, by unfold encodeDFSState; split_ifs <;> rfl⟩
          have hbeh := compl2DFA_root_behaviour sub w ⟨pos, p₁⟩ hda1
          by_cases hR1 : Reaches (cfgStep sub w) ⟨⟨0, by omega⟩, sub.startS⟩ ⟨pos, p₁⟩
          · obtain ⟨t₁, ht₁, hhalt⟩ := hbeh.1 hR1
            constructor
            · intro _
              exact ⟨1 + t₁, cReachNoAcc_trans hreach1 ht₁, hhalt⟩
            · intro hall
              exact (hall p₁ hpp1 hda1 hR1).elim
          · obtain ⟨t₁, ht₁⟩ := hbeh.2 hR1
            have hneS1 : (⟨pos, p₁⟩ : PosState (w.length + 2) sub.n₀) ≠
                ⟨⟨0, by omega⟩, sub.startS⟩ := by
              intro heq; exact hR1 (by rw [heq]; exact ⟨0, .refl _⟩)
            have hrem1_lt : sub.n₀ - p₁.val < rem := by
              have : p.val < p₁.val := hpp1; omega
            have htail := ih (sub.n₀ - p₁.val) hrem1_lt p₁ (by have := p₁.isLt; omega) hda1 hneS1
            have hpre := cReachNoAcc_trans hreach1 ht₁
            constructor
            · rintro ⟨p', hlt, hda', hRp'⟩
              have hle1 : p₁ ≤ p' := hmin1 p' hlt hda'
              have hgt1 : p₁ < p' := by
                by_contra hng
                have heq : p₁ = p' := le_antisymm hle1 (le_of_not_gt hng)
                rw [← heq] at hRp'; exact hR1 hRp'
              obtain ⟨t₂, ht₂, hhalt⟩ := htail.1 ⟨p', hgt1, hda', hRp'⟩
              exact ⟨_, cReachNoAcc_trans hpre ht₂, hhalt⟩
            · intro hall
              have hall1 : ∀ p' : Fin sub.n₀, p₁ < p' → directAcc sub p' (tapeSymAt w pos) = true →
                  ¬ Reaches (cfgStep sub w) ⟨⟨0, by omega⟩, sub.startS⟩ ⟨pos, p'⟩ :=
                fun p' hgt => hall p' (lt_trans hpp1 hgt)
              have ht2 := htail.2 hall1
              by_cases hr : pos.val + 1 < w.length + 2
              · simp only [hr, ↓reduceDIte] at ht2 ⊢
                obtain ⟨t₂, ht₂⟩ := ht2
                exact ⟨_, cReachNoAcc_trans hpre ht₂⟩
              · simp only [hr, ↓reduceDIte] at ht2 ⊢
                obtain ⟨t₂, pLast, ht₂, hsAcc⟩ := ht2
                exact ⟨_, pLast, cReachNoAcc_trans hpre ht₂, hsAcc⟩

/-- Outer cell-by-cell scan invariant starting at `(.scan, pos)`:
- If any root at position `pos' ≥ pos` is reachable from `(0, startS)`, `compl2DFA sub` reaches
  `(.dfsU sub.startS, 0)` without visiting `.acc` and halts rejecting there.
- Otherwise, `compl2DFA sub` reaches a pre-accepting configuration without visiting `.acc` and
  steps into `(.acc, w.length + 1)`. -/
theorem compl2DFA_scan_from {n : ℕ} {α : Type} {D : Det2DFA n α} (sub : NonAccSub n α D)
    (w : List α) :
    ∀ (rem : ℕ) (pos : Fin (w.length + 2)),
      pos.val + rem = w.length + 2 →
      ((∃ (pos' : Fin (w.length + 2)) (p' : Fin sub.n₀),
          pos.val ≤ pos'.val ∧ directAcc sub p' (tapeSymAt w pos') = true ∧
          Reaches (cfgStep sub w) ⟨⟨0, by omega⟩, sub.startS⟩ ⟨pos', p'⟩) →
        ∃ t, CReachNoAcc (compl2DFA sub) w t (.scan, pos) (.dfsU sub.startS, ⟨0, by omega⟩) ∧
          ∀ c', ¬ (compl2DFA sub).Step w (.dfsU sub.startS, ⟨0, by omega⟩) c') ∧
      ((∀ (pos' : Fin (w.length + 2)) (p' : Fin sub.n₀),
          pos.val ≤ pos'.val → directAcc sub p' (tapeSymAt w pos') = true →
          ¬ Reaches (cfgStep sub w) ⟨⟨0, by omega⟩, sub.startS⟩ ⟨pos', p'⟩) →
        ∃ t cPre, CReachNoAcc (compl2DFA sub) w t (.scan, pos) cPre ∧
          (compl2DFA sub).Step w cPre (.acc, ⟨w.length + 1, by omega⟩)) := by
  intro rem
  induction rem with
  | zero => intro pos hrem; have := pos.isLt; omega
  | succ rem ih =>
      intro pos hrem
      cases hf : firstRootAt sub (tapeSymAt w pos) with
      | none =>
          rw [firstRootAt, firstFin_eq_none_iff] at hf
          by_cases hr : pos.val + 1 < w.length + 2
          · have hneR : tapeSymAt w pos ≠ .rightEnd := fun h => by
              have := (tapeSymAt_eq_rightEnd_iff w pos).mp h; omega
            have hs1 : (compl2DFA sub).Step w (.scan, pos) (.scan, ⟨pos.val + 1, hr⟩) := by
              rw [compl2DFA, Classical2FA.ofDet_step_iff]
              refine ⟨.right, ?_, by simp [applyMove, hr]⟩
              dsimp only [complStep]
              have hf' : firstRootAt sub (tapeSymAt w pos) = none := by
                rw [firstRootAt, firstFin_eq_none_iff]; exact hf
              rw [hf']
              cases hs : tapeSymAt w pos with
              | rightEnd => exact (hneR hs).elim
              | leftEnd => rfl
              | sym a => rfl
            have hpre : CReachNoAcc (compl2DFA sub) w 1 (.scan, pos) (.scan, ⟨pos.val + 1, hr⟩) :=
              ⟨rfl, _, hs1, rfl, rfl⟩
            have hnext := ih ⟨pos.val + 1, hr⟩ (by dsimp; omega)
            constructor
            · rintro ⟨pos', p', hle, hda', hR'⟩
              have hgt : pos.val + 1 ≤ pos'.val := by
                by_contra hlt
                have heq : pos = pos' := Fin.ext (by omega)
                rw [← heq] at hda'
                have := hf p'; rw [hda'] at this; cases this
              obtain ⟨t, ht, hhalt⟩ := hnext.1 ⟨pos', p', hgt, hda', hR'⟩
              exact ⟨_, cReachNoAcc_trans hpre ht, hhalt⟩
            · intro hall
              obtain ⟨t, cPre, ht, hsAcc⟩ := hnext.2 (fun pos' p' hle => hall pos' p' (by dsimp at hle; omega))
              exact ⟨_, cPre, cReachNoAcc_trans hpre ht, hsAcc⟩
          · have hlast : pos = ⟨w.length + 1, by omega⟩ := Fin.ext (by dsimp only; have := pos.isLt; omega)
            have hR : tapeSymAt w pos = .rightEnd := by rw [hlast, tapeSymAt_last]
            constructor
            · rintro ⟨pos', p', hle, hda', _⟩
              have heq : pos = pos' := Fin.ext (by have := pos'.isLt; have := pos.isLt; omega)
              rw [← heq] at hda'
              have := hf p'; rw [hda'] at this; cases this
            · intro _
              have hsAcc : (compl2DFA sub).Step w (.scan, pos) (.acc, ⟨w.length + 1, by omega⟩) := by
                rw [← hlast, compl2DFA, Classical2FA.ofDet_step_iff]
                refine ⟨.stay, ?_, rfl⟩
                dsimp only [complStep]
                have hf' : firstRootAt sub (tapeSymAt w pos) = none := by
                  rw [firstRootAt, firstFin_eq_none_iff]; exact hf
                rw [hf', hR]
              exact ⟨0, (.scan, pos), ⟨rfl, rfl⟩, hsAcc⟩
      | some p₀ =>
          have hf_spec := (firstFin_eq_some_iff sub.n₀ (fun q => directAcc sub q (tapeSymAt w pos)) p₀).mp hf
          have hda0 : directAcc sub p₀ (tapeSymAt w pos) = true := hf_spec.1
          have hmin0 := hf_spec.2
          have hstep0 : (compl2DFA sub).Step w (.scan, pos)
              (encodeDFSState sub w ⟨⟨pos, p₀⟩, .down⟩) :=
            enterDownMove_lands sub w .scan pos p₀ (by simp [complStep, hf])
          have hreach0 : CReachNoAcc (compl2DFA sub) w 1 (.scan, pos)
              (encodeDFSState sub w ⟨⟨pos, p₀⟩, .down⟩) :=
            ⟨rfl, _, hstep0, rfl, by unfold encodeDFSState; split_ifs <;> rfl⟩
          have hbeh := compl2DFA_root_behaviour sub w ⟨pos, p₀⟩ hda0
          by_cases hR0 : Reaches (cfgStep sub w) ⟨⟨0, by omega⟩, sub.startS⟩ ⟨pos, p₀⟩
          · obtain ⟨t₀, ht₀, hhalt⟩ := hbeh.1 hR0
            constructor
            · intro _; exact ⟨_, cReachNoAcc_trans hreach0 ht₀, hhalt⟩
            · intro hall; exact (hall pos p₀ le_rfl hda0 hR0).elim
          · obtain ⟨t₀, ht₀⟩ := hbeh.2 hR0
            have hneS0 : (⟨pos, p₀⟩ : PosState (w.length + 2) sub.n₀) ≠
                ⟨⟨0, by omega⟩, sub.startS⟩ := by
              intro heq; exact hR0 (by rw [heq]; exact ⟨0, .refl _⟩)
            have hpre0 := cReachNoAcc_trans hreach0 ht₀
            have htail := compl2DFA_cell_tail sub w pos (sub.n₀ - p₀.val) p₀
              (by have := p₀.isLt; omega) hda0 hneS0
            by_cases hcell : ∃ p' : Fin sub.n₀, p₀ < p' ∧ directAcc sub p' (tapeSymAt w pos) = true ∧
                Reaches (cfgStep sub w) ⟨⟨0, by omega⟩, sub.startS⟩ ⟨pos, p'⟩
            · obtain ⟨t₁, ht₁, hhalt⟩ := htail.1 hcell
              constructor
              · intro _; exact ⟨_, cReachNoAcc_trans hpre0 ht₁, hhalt⟩
              · intro hall
                rcases hcell with ⟨p', _, hda', hR'⟩
                exact (hall pos p' le_rfl hda' hR').elim
            · have hnocell : ∀ p' : Fin sub.n₀, p₀ < p' → directAcc sub p' (tapeSymAt w pos) = true →
                  ¬ Reaches (cfgStep sub w) ⟨⟨0, by omega⟩, sub.startS⟩ ⟨pos, p'⟩ := by
                intro p' hlt hda' hR'
                exact hcell ⟨p', hlt, hda', hR'⟩
              have ht1 := htail.2 hnocell
              by_cases hr : pos.val + 1 < w.length + 2
              · simp only [hr, ↓reduceDIte] at ht1
                obtain ⟨t₁, ht₁⟩ := ht1
                have hpre1 := cReachNoAcc_trans hpre0 ht₁
                have hnext := ih ⟨pos.val + 1, hr⟩ (by dsimp; omega)
                constructor
                · rintro ⟨pos', p', hle, hda', hR'⟩
                  have hgt : pos.val + 1 ≤ pos'.val := by
                    by_contra hlt
                    have heq : pos = pos' := Fin.ext (by omega)
                    subst heq
                    have hle0 : p₀ ≤ p' := hmin0 p' hda'
                    by_cases hlt0 : p₀ < p'
                    · exact hnocell p' hlt0 hda' hR'
                    · have heqp : p₀ = p' := le_antisymm hle0 (le_of_not_gt hlt0)
                      rw [← heqp] at hR'; exact hR0 hR'
                  obtain ⟨t₂, ht₂, hhalt⟩ := hnext.1 ⟨pos', p', hgt, hda', hR'⟩
                  exact ⟨_, cReachNoAcc_trans hpre1 ht₂, hhalt⟩
                · intro hall
                  obtain ⟨t₂, cPre, ht₂, hsAcc⟩ := hnext.2
                    (fun pos' p' hle => hall pos' p' (by dsimp at hle; omega))
                  exact ⟨_, cPre, cReachNoAcc_trans hpre1 ht₂, hsAcc⟩
              · simp only [hr, ↓reduceDIte] at ht1
                obtain ⟨t₁, pLast, ht₁, hsAcc⟩ := ht1
                have hlast : pos = ⟨w.length + 1, by omega⟩ := Fin.ext (by dsimp only; have := pos.isLt; omega)
                constructor
                · rintro ⟨pos', p', hle, hda', hR'⟩
                  have heq : pos = pos' := Fin.ext (by have := pos'.isLt; have := pos.isLt; omega)
                  subst heq
                  have hle0 : p₀ ≤ p' := hmin0 p' hda'
                  by_cases hlt0 : p₀ < p'
                  · exact (hnocell p' hlt0 hda' hR').elim
                  · have heqp : p₀ = p' := le_antisymm hle0 (le_of_not_gt hlt0)
                    rw [← heqp] at hR'; exact (hR0 hR').elim
                · intro _
                  exact ⟨_, (.dfsU pLast, pos), cReachNoAcc_trans hpre0 ht₁, by rwa [← hlast]⟩

/-- Main halting and complementation theorem for `compl2DFA sub` (`4 * n₀ + 2 ≤ 4 * n - 2` states):
on EVERY input `w`, `compl2DFA sub` halts and accepts `w` iff `¬ D.toClassical2FA.Accepts w`. -/
theorem compl2DFA_correct {n : ℕ} {α : Type} {D : Det2DFA n α} (sub : NonAccSub n α D)
    (w : List α) :
    (compl2DFA sub).Halts w ∧
    ((compl2DFA sub).Accepts w ↔ ¬ D.toClassical2FA.Accepts w) := by
  have hscan := compl2DFA_scan_from sub w (w.length + 2) ⟨0, by omega⟩ (by simp)
  by_cases hacc : D.toClassical2FA.Accepts w
  · rw [accepts_iff_exists_directAcc_reaches sub w] at hacc
    rcases hacc with ⟨root, hda, hR⟩
    obtain ⟨t, ht, hhalt⟩ := hscan.1 ⟨root.pos, root.st, Nat.zero_le _, hda, hR⟩
    obtain ⟨hRin, hNo⟩ := cReachNoAcc_spec (compl2DFA_isDet sub) w ht
    have hReach : (compl2DFA sub).Reach w ((compl2DFA sub).initCfg w) (.dfsU sub.startS, ⟨0, by omega⟩) :=
      (Classical2FA.reach_iff_exists_reachIn _ _ _ _).mpr ⟨t, hRin⟩
    refine ⟨⟨(.dfsU sub.startS, ⟨0, by omega⟩), hReach, hhalt⟩, ?_⟩
    constructor
    · rintro ⟨q, h, hRq, hqAcc⟩
      have hfalse := Classical2FA.not_accept_of_det_halt (compl2DFA_isDet sub) w
        hRin hhalt hNo q h hRq
      rw [hfalse] at hqAcc; cases hqAcc
    · intro hnot
      exact (hnot ((accepts_iff_exists_directAcc_reaches sub w).mpr ⟨root, hda, hR⟩)).elim
  · have hno : ∀ (pos' : Fin (w.length + 2)) (p' : Fin sub.n₀),
        (0 : ℕ) ≤ pos'.val → directAcc sub p' (tapeSymAt w pos') = true →
        ¬ Reaches (cfgStep sub w) ⟨⟨0, by omega⟩, sub.startS⟩ ⟨pos', p'⟩ := by
      intro pos' p' _ hda hR
      exact hacc ((accepts_iff_exists_directAcc_reaches sub w).mpr ⟨⟨pos', p'⟩, hda, hR⟩)
    obtain ⟨t, cPre, ht, hsAcc⟩ := hscan.2 hno
    obtain ⟨hRin, _⟩ := cReachNoAcc_spec (compl2DFA_isDet sub) w ht
    have hReachPre : (compl2DFA sub).Reach w ((compl2DFA sub).initCfg w) cPre :=
      (Classical2FA.reach_iff_exists_reachIn _ _ _ _).mpr ⟨t, hRin⟩
    have hReachAcc : (compl2DFA sub).Reach w ((compl2DFA sub).initCfg w)
        (.acc, ⟨w.length + 1, by omega⟩) := hReachPre.tail hsAcc
    have hhaltAcc : ∀ c', ¬ (compl2DFA sub).Step w (.acc, ⟨w.length + 1, by omega⟩) c' := by
      intro c' hc'
      rw [compl2DFA, Classical2FA.ofDet_step_iff] at hc'
      rcases hc' with ⟨d, hd, _⟩
      simp [complStep] at hd
    refine ⟨⟨(.acc, ⟨w.length + 1, by omega⟩), hReachAcc, hhaltAcc⟩, ?_⟩
    exact ⟨fun _ => hacc, fun _ => ⟨.acc, ⟨w.length + 1, by omega⟩, hReachAcc, rfl⟩⟩

/-- **Inline `0`-BB Halting `2DFA` Complementation (`≤ max 1 (4n - 2) ≤ 4n` states):**
Every deterministic `n`-state `Classical2FA Q α` has a halting deterministic complement `2DFA` on
`Fin k` with `k ≤ max 1 (4 * n - 2)` and `k ≤ 4 * n`, completely independent of `α`. -/
theorem classical2DFA_complement_4n {Q α : Type} [Fintype Q] [DecidableEq Q]
    (A : Classical2FA Q α) (hDet : A.IsDet) :
    ∃ (k : ℕ) (A_compl : Classical2FA (Fin k) α),
      k ≤ max 1 (4 * Fintype.card Q - 2) ∧
      k ≤ 4 * Fintype.card Q ∧
      A_compl.IsDet ∧
      (∀ w, A_compl.Halts w) ∧
      (∀ w, A_compl.Accepts w ↔ ¬ A.Accepts w) := by
  set n := Fintype.card Q
  have hn1 : 1 ≤ n := Fintype.card_pos_iff.mpr ⟨A.start⟩
  let e : Q ≃ Fin n := Fintype.equivFin Q
  let A1 := A.reindex e
  have hA1_det : A1.IsDet := Classical2FA.reindex_isDet e hDet
  let D := classicalDetToDet2DFA A1 hA1_det
  have hD_acc : ∀ w, D.toClassical2FA.Accepts w ↔ A.Accepts w := fun w =>
    (classicalDetToDet2DFA_accepts A1 hA1_det w).trans (Classical2FA.reindex_accepts e A w)
  by_cases hStart : D.accept D.start = true
  · refine ⟨1, const1State2DFA α false, le_max_left _ _, by omega,
      (const1State2DFA_spec α false []).1, fun w => (const1State2DFA_spec α false w).2.1, fun w => ?_⟩
    rw [(const1State2DFA_spec α false w).2.2, ← hD_acc w]
    have hAlways : D.toClassical2FA.Accepts w := ⟨D.start, ⟨0, by omega⟩, .refl, hStart⟩
    simp [hAlways]
  · have hStartF : D.accept D.start = false := Bool.eq_false_iff.mpr hStart
    by_cases hEx : ∃ qF : Fin n, D.accept qF = true
    · let sub := buildNonAccSub D hStartF hEx
      let C0 := compl2DFA sub
      let eC : ComplState sub.n₀ ≃ Fin (4 * sub.n₀ + 2) :=
        Fintype.equivFinOfCardEq (card_complState sub.n₀)
      let C1 := C0.reindex eC
      have hcard_le : 4 * sub.n₀ + 2 ≤ 4 * n - 2 := by
        have := sub.hn₀_lt; omega
      refine ⟨4 * sub.n₀ + 2, C1, le_trans hcard_le (le_max_right _ _), by omega,
        Classical2FA.reindex_isDet eC (compl2DFA_isDet sub), fun w => ?_, fun w => ?_⟩
      · obtain ⟨c, hcR, hcHalt⟩ := (compl2DFA_correct sub w).1
        have hmap : ∀ {c₁ c₂}, C0.Reach w c₁ c₂ → C1.Reach w (eC c₁.1, c₁.2) (eC c₂.1, c₂.2) := by
          intro c₁ c₂ hr
          induction hr with
          | refl => exact .refl
          | tail _ hst ih => exact ih.tail ((Classical2FA.reindex_step_iff eC C0 w _ _).mpr hst)
        refine ⟨(eC c.1, c.2), hmap hcR, fun c' hc' => ?_⟩
        have hc'' : C0.Step w c (eC.symm c'.1, c'.2) :=
          (Classical2FA.reindex_step_iff eC C0 w c (eC.symm c'.1, c'.2)).mp (by simpa using hc')
        exact hcHalt _ hc''
      · rw [Classical2FA.reindex_accepts, (compl2DFA_correct sub w).2, hD_acc w]
    · push Not at hEx
      refine ⟨1, const1State2DFA α true, le_max_left _ _, by omega,
        (const1State2DFA_spec α true []).1, fun w => (const1State2DFA_spec α true w).2.1, fun w => ?_⟩
      rw [(const1State2DFA_spec α true w).2.2, ← hD_acc w]
      have hNever : ¬ D.toClassical2FA.Accepts w := by
        rintro ⟨q, _, _, hq⟩
        exact hEx q hq
      simp [hNever]

/-- **Geffert–Ištoňová (2009) Corollary 6 (`≤ 60m`-State Alphabet-Independent `pebble-2DFA`
Complementation, `0` black boxes):**
For every deterministic `m`-state `pebble-2DFA` `M` over ANY alphabet `α`, there exists a
deterministic `pebble-2DFA` `Mᶜ` with at most `60 * m` states recognizing the complement language
`¬ M.Accepts w`, completely independent of `|α|`. -/
theorem corollary6_pebble_2dfa_complement_60m {Q α : Type} [Fintype Q] [DecidableEq Q]
    (M : Pebble2FA Q α) (hDet : M.IsDet) :
    ∃ (k : ℕ) (M_compl : Pebble2FA (Fin k) α),
      k ≤ 60 * Fintype.card Q ∧
      M_compl.IsDet ∧
      ∀ w, M_compl.Accepts w ↔ ¬ M.Accepts w := by
  have hT2 := theorem2_pebble_to_classical M
  let A := pebbleToClassical M
  have hA_det : A.IsDet := hT2.2.1 hDet
  obtain ⟨k0, B, _, hk0_le, hB_det, _, hB_acc⟩ := classical2DFA_complement_4n A hA_det
  have hk0_12 : k0 ≤ 12 * Fintype.card Q := by
    rw [hT2.1] at hk0_le; omega
  have hT3 := theorem3_classical_to_pebble B
  let P0 := classicalToPebble B
  let eP : Trans3State (Fin k0) ≃ Fin (5 * k0) :=
    Fintype.equivFinOfCardEq (by rw [hT3.1, Fintype.card_fin])
  refine ⟨5 * k0, P0.reindex eP, by omega,
    Pebble2FA.reindex_isDet eP (hT3.2.1 hB_det), fun w => ?_⟩
  rw [Pebble2FA.reindex_accepts, hT3.2.2, hB_acc, hT2.2.2]

end PNP.GI09PebbleLinearTransTheorem
