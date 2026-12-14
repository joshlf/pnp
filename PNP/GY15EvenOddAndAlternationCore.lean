/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.GY15PromiseAutomataModelCore

/-!
# Unary `EvenOdd(k)` Promise Problem: `2NFA` Lower Bound and `1AFA` Upper Bound (Geffert–Yakaryılmaz 2015)

Formalizes Section 4 of Viliam Geffert and Abuzer Yakaryılmaz,
*"Classical Automata on Promise Problems"* (*DMTCS* 17(2):157–180, 2015,
`https://doi.org/10.46298/dmtcs.2138`; `https://doi.org/10.48550/arXiv.1405.6671`;
*DCFS 2014*, LNCS 8614, pp. 126–137, `https://doi.org/10.1007/978-3-319-09704-6_12`):

1. **Universal unary `2NFA` pumping engine (`Section 1`):** `IsUnaryRun`, discrete
   first-visit intermediate value lemmas (`firstVisitLR`, `firstVisitRL`), left/right/interior
   shift lemmas, endmarker-free traversal pumping (`pump_LR_segment`, `pump_RL_segment`), and
   `unary_2nfa_pump` parameterized by `bound ≤ m + 1` (covering both `|Q| < m` for `Theorem 4.1`
   and `|Q| ≤ m` for `Theorem 6.1`, including the explicit `r = 0` U-turn-only branch).
2. **`EvenOdd(k)` and exact `2^{k+1}` `2NFA` lower bound (`Section 2`):** `evenOddPromise`,
   matching `2^{k+1}`-state `evenOddDFA`, elementary 2-adic `lcm` decomposition (`twoAdicDecomp`,
   `pow_two_dvd_lcm_iff`), and `thm41_evenOdd_2nfa_lower_bound` (guarding `k ≥ 1`, explicit
   `r = 0` U-turn-only acceptance of `a^{3 · 2^k}`, and interior first-visit pigeonhole strictly
   on positions `1 .. 2^{k+1}`).
3. **Realtime `(7k + 2)`-state `rtAFA` (`Section 3`):** explicit binary down-counter
   `rtEvenOddAFA` proving `Lemma 4.2` for every `k ≥ 1`.
4. **One-way `ε`-free `(11k - 14)`-state `1AFA` and tight exponential gap (`Section 4`):**
   explicit `4`-step delay-synchronized `oneWayEvenOddAFA` proving `Theorem 4.3` for every
   `k ≥ 3`, matching `k + 1` `1AFA` lower bound, and `Corollary 4.5`.
-/

set_option autoImplicit false

namespace PNP.GY15EvenOddAndAlternationCore

open PNP.RS59FiniteAutomataCore
open PNP.GY15PromiseAutomataModelCore

/-! ## Section 1: Universal Unary `TwoWayNFA` Pumping Engine -/

/-- The full endmarked tape `⊢ a^m ⊣` for a unary word of length `m`. -/
def uTape (m : ℕ) : List (TapeSym Unit) :=
  TwoWayDFA.fullTape (List.replicate m ())

/-- Length of `uTape m` is `m + 2`. -/
@[simp] theorem uTape_length (m : ℕ) : (uTape m).length = m + 2 := by
  simp [uTape]

/-- Cell `0` of `uTape m` holds the left endmarker `.leftEnd`. -/
theorem uTape_zero (m : ℕ) (h : 0 < (uTape m).length) : (uTape m)[0]'h = .leftEnd := by
  simp [uTape, TwoWayDFA.fullTape, TwoWayDFA.prefixTape]

/-- Interior cells `1 ≤ pos ≤ m` of `uTape m` hold `.sym ()`. -/
theorem uTape_interior (m pos : ℕ) (h1 : 1 ≤ pos) (hm : pos ≤ m) (h : pos < (uTape m).length) :
    (uTape m)[pos]'h = .sym () := by
  have hlt : pos < (TwoWayDFA.prefixTape (List.replicate m ())).length := by simp; omega
  have h1' : (uTape m)[pos]'h = (TwoWayDFA.prefixTape (List.replicate m ()))[pos]'hlt :=
    List.getElem_append_left hlt
  rw [h1']
  cases pos with
  | zero => omega
  | succ p => simp [TwoWayDFA.prefixTape]

/-- Cell `m + 1` of `uTape m` holds the right endmarker `.rightEnd`. -/
theorem uTape_rightEnd (m : ℕ) (h : m + 1 < (uTape m).length) :
    (uTape m)[m + 1]'h = .rightEnd := by
  simp only [uTape, TwoWayDFA.fullTape]
  rw [List.getElem_append_right (by simp)]
  simp

/-- A `k`-step run of `M` on `uTape m` represented as a finite sequence of `k + 1` configurations. -/
def IsUnaryRun {Q : Type} (M : TwoWayNFA Q Unit) (m k : ℕ) (π : Fin (k + 1) → Q × ℕ) : Prop :=
  ∀ i : Fin k, M.Step (uTape m) (π i.castSucc) (π i.succ)

/-- Every `M.Reaches (uTape m) c₁ c₂` is witnessed by a finite run `π : Fin (k + 1) → Q × ℕ`. -/
theorem exists_isUnaryRun_of_reaches {Q : Type} (M : TwoWayNFA Q Unit) (m : ℕ)
    {c₁ c₂ : Q × ℕ} (hr : M.Reaches (uTape m) c₁ c₂) :
    ∃ (k : ℕ) (π : Fin (k + 1) → Q × ℕ),
      IsUnaryRun M m k π ∧ π 0 = c₁ ∧ π (Fin.last k) = c₂ := by
  induction hr using Relation.ReflTransGen.head_induction_on with
  | refl =>
      exact ⟨0, fun _ => c₂, fun i => Fin.elim0 i, rfl, rfl⟩
  | @head a b hst _ ih =>
      obtain ⟨k, π, hrun, h0, hlast⟩ := ih
      refine ⟨k + 1, Fin.cons a π, ?_, rfl, by simpa using hlast⟩
      intro i
      refine Fin.cases ?_ ?_ i
      · simpa [h0] using hst
      · intro j
        simpa using hrun j

/-- Every single step on `uTape m` changes position by at most `1` and stays within `[0, m + 1]`. -/
theorem step_pos_bounds {Q : Type} {M : TwoWayNFA Q Unit} {m : ℕ} {c₁ c₂ : Q × ℕ}
    (hst : M.Step (uTape m) c₁ c₂) :
    c₁.2 ≤ m + 1 ∧ c₂.2 ≤ m + 1 ∧
      (c₂.2 + 1 = c₁.2 ∨ c₂.2 = c₁.2 ∨ c₁.2 + 1 = c₂.2) := by
  obtain ⟨hpos, d, _, hm⟩ := hst
  have h1 : c₁.2 ≤ m + 1 := by simp only [uTape_length] at hpos; omega
  have h2lt := movePos_inside_lt hpos hm
  have h2 : c₂.2 ≤ m + 1 := by simp only [uTape_length] at h2lt; omega
  refine ⟨h1, h2, ?_⟩
  cases d with
  | L =>
      by_cases h0 : c₁.2 = 0
      · simp [movePos, h0] at hm
      · simp only [movePos, h0, ↓reduceIte, MoveResult.inside.injEq] at hm
        left; omega
  | S =>
      simp only [movePos, MoveResult.inside.injEq] at hm
      right; left; exact hm.symm
  | R =>
      by_cases hlt : c₁.2 + 1 < (uTape m).length
      · simp only [movePos, hlt, ↓reduceIte, MoveResult.inside.injEq] at hm
        right; right; exact hm
      · simp only [movePos, hlt, ↓reduceIte] at hm; cases hm

/-- Left-side step lift: a step on `uTape m` staying inside `[0, m]` lifts verbatim to `uTape (m + Δ)`. -/
theorem step_lift_left {Q : Type} {M : TwoWayNFA Q Unit} {m Δ : ℕ} {q q' : Q} {p p' : ℕ}
    (hst : M.Step (uTape m) (q, p) (q', p')) (hp : p ≤ m) (_hp' : p' ≤ m) :
    M.Step (uTape (m + Δ)) (q, p) (q', p') := by
  obtain ⟨hpos, d, hstep, hm⟩ := hst
  have hpos' : p < (uTape (m + Δ)).length := by simp; omega
  have hsym : (uTape (m + Δ))[p]'hpos' = (uTape m)[p]'hpos := by
    by_cases h0 : p = 0
    · subst h0; rw [uTape_zero, uTape_zero]
    · rw [uTape_interior (m + Δ) p (by omega) (by omega) hpos',
          uTape_interior m p (by omega) hp hpos]
  refine ⟨hpos', d, by rw [hsym]; exact hstep, ?_⟩
  cases d with
  | L => simpa [movePos] using hm
  | S => simpa [movePos] using hm
  | R =>
      have hlt : p + 1 < (uTape m).length := by simp; omega
      have hlt' : p + 1 < (uTape (m + Δ)).length := by simp; omega
      simp only [movePos, hlt, ↓reduceIte, MoveResult.inside.injEq] at hm
      simp only [movePos, hlt', ↓reduceIte]
      rw [hm]

/-- Right-side step lift: a step on `uTape m` staying inside `[1, m + 1]` shifts by `+Δ` to
`uTape (m + Δ)`. -/
theorem step_lift_right {Q : Type} {M : TwoWayNFA Q Unit} {m Δ : ℕ} {q q' : Q} {p p' : ℕ}
    (hst : M.Step (uTape m) (q, p) (q', p')) (hp : 1 ≤ p) (_hp' : 1 ≤ p') :
    M.Step (uTape (m + Δ)) (q, p + Δ) (q', p' + Δ) := by
  obtain ⟨hpos, d, hstep, hm⟩ := hst
  have hple : p ≤ m + 1 := by simp only [uTape_length] at hpos; omega
  have hpos' : p + Δ < (uTape (m + Δ)).length := by simp; omega
  have hsym : (uTape (m + Δ))[p + Δ]'hpos' = (uTape m)[p]'hpos := by
    by_cases hend : p = m + 1
    · subst hend
      have h1 : m + 1 + Δ = (m + Δ) + 1 := by omega
      have h2 : (uTape (m + Δ))[m + 1 + Δ]'hpos' = (uTape (m + Δ))[(m + Δ) + 1]'(by simp) := by
        congr 1
      rw [h2, uTape_rightEnd, uTape_rightEnd]
    · rw [uTape_interior (m + Δ) (p + Δ) (by omega) (by omega) hpos',
          uTape_interior m p hp (by omega) hpos]
  refine ⟨hpos', d, by rw [hsym]; exact hstep, ?_⟩
  cases d with
  | L =>
      have hne0 : p ≠ 0 := by omega
      have hne0' : p + Δ ≠ 0 := by omega
      simp only [movePos, hne0, ↓reduceIte, MoveResult.inside.injEq] at hm
      simp only [movePos, hne0', ↓reduceIte]
      congr 1; omega
  | S =>
      simp only [movePos, MoveResult.inside.injEq] at hm
      simp only [movePos]; congr 1; rw [hm]
  | R =>
      by_cases hlt : p + 1 < (uTape m).length
      · simp only [movePos, hlt, ↓reduceIte, MoveResult.inside.injEq] at hm
        have hlt' : p + Δ + 1 < (uTape (m + Δ)).length := by
          simp only [uTape_length] at hlt ⊢; omega
        simp only [movePos, hlt', ↓reduceIte]
        congr 1; omega
      · simp only [movePos, hlt, ↓reduceIte] at hm; cases hm

/-- Interior step lift: a step on `uTape m` starting at an interior position `1 ≤ p ≤ m` shifts
by ANY `shift ≤ Δ` to a valid step on `uTape (m + Δ)` (even if the destination `p'` is `0` or
`m + 1`!). -/
theorem step_lift_interior {Q : Type} {M : TwoWayNFA Q Unit} {m Δ shift : ℕ} {q q' : Q}
    {p p' : ℕ} (hst : M.Step (uTape m) (q, p) (q', p'))
    (h1 : 1 ≤ p) (hm_le : p ≤ m) (hsh : shift ≤ Δ) :
    M.Step (uTape (m + Δ)) (q, p + shift) (q', p' + shift) := by
  obtain ⟨hpos, d, hstep, hm⟩ := hst
  have hpos' : p + shift < (uTape (m + Δ)).length := by simp; omega
  have hsym : (uTape (m + Δ))[p + shift]'hpos' = (uTape m)[p]'hpos := by
    rw [uTape_interior (m + Δ) (p + shift) (by omega) (by omega) hpos',
        uTape_interior m p h1 hm_le hpos]
  refine ⟨hpos', d, by rw [hsym]; exact hstep, ?_⟩
  cases d with
  | L =>
      have hne0 : p ≠ 0 := by omega
      have hne0' : p + shift ≠ 0 := by omega
      simp only [movePos, hne0, ↓reduceIte, MoveResult.inside.injEq] at hm
      simp only [movePos, hne0', ↓reduceIte]
      congr 1; omega
  | S =>
      simp only [movePos, MoveResult.inside.injEq] at hm
      simp only [movePos]; congr 1; rw [hm]
  | R =>
      have hlt : p + 1 < (uTape m).length := by simp; omega
      have hlt' : p + shift + 1 < (uTape (m + Δ)).length := by simp; omega
      simp only [movePos, hlt, ↓reduceIte, MoveResult.inside.injEq] at hm
      simp only [movePos, hlt', ↓reduceIte]
      congr 1; omega

/-- Lifting a sub-run `[a .. b]` staying inside `[0, m]` verbatim to `uTape (m + Δ)`. -/
theorem subrun_lift_left {Q : Type} {M : TwoWayNFA Q Unit} {m Δ k : ℕ}
    {π : Fin (k + 1) → Q × ℕ} (hrun : IsUnaryRun M m k π) :
    ∀ {a b : ℕ} (ha : a ≤ b) (hb : b ≤ k),
      (∀ t (_ : a ≤ t) (_ : t ≤ b), (π ⟨t, by omega⟩).2 ≤ m) →
      M.Reaches (uTape (m + Δ)) (π ⟨a, by omega⟩) (π ⟨b, by omega⟩) := by
  intro a b ha hb hstay
  induction b with
  | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; exact Relation.ReflTransGen.refl
  | succ b ih =>
      by_cases hab : a = b + 1
      · subst hab; exact Relation.ReflTransGen.refl
      · have hprev := ih (by omega) (by omega) (fun t ht1 ht2 => hstay t ht1 (by omega))
        have hst := hrun ⟨b, by omega⟩
        have hlift := step_lift_left (Δ := Δ) hst
          (hstay b (by omega) (by omega)) (hstay (b + 1) (by omega) (le_refl _))
        exact hprev.trans (Relation.ReflTransGen.single hlift)

/-- Lifting a sub-run `[a .. b]` staying inside `[1, m + 1]` by `+Δ` to `uTape (m + Δ)`. -/
theorem subrun_lift_right {Q : Type} {M : TwoWayNFA Q Unit} {m Δ k : ℕ}
    {π : Fin (k + 1) → Q × ℕ} (hrun : IsUnaryRun M m k π) :
    ∀ {a b : ℕ} (ha : a ≤ b) (hb : b ≤ k),
      (∀ t (_ : a ≤ t) (_ : t ≤ b), 1 ≤ (π ⟨t, by omega⟩).2) →
      M.Reaches (uTape (m + Δ))
        ((π ⟨a, by omega⟩).1, (π ⟨a, by omega⟩).2 + Δ)
        ((π ⟨b, by omega⟩).1, (π ⟨b, by omega⟩).2 + Δ) := by
  intro a b ha hb hstay
  induction b with
  | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; exact Relation.ReflTransGen.refl
  | succ b ih =>
      by_cases hab : a = b + 1
      · subst hab; exact Relation.ReflTransGen.refl
      · have hprev := ih (by omega) (by omega) (fun t ht1 ht2 => hstay t ht1 (by omega))
        have hst := hrun ⟨b, by omega⟩
        have hlift := step_lift_right (Δ := Δ) hst
          (hstay b (by omega) (by omega)) (hstay (b + 1) (by omega) (le_refl _))
        exact hprev.trans (Relation.ReflTransGen.single hlift)

/-- Lifting an interior-sourced sub-run `[a .. b]` (`∀ t ∈ [a, b), 1 ≤ pos(t) ≤ m`) by `shift ≤ Δ`. -/
theorem subrun_lift_interior {Q : Type} {M : TwoWayNFA Q Unit} {m Δ shift k : ℕ}
    {π : Fin (k + 1) → Q × ℕ} (hrun : IsUnaryRun M m k π) (hsh : shift ≤ Δ) :
    ∀ {a b : ℕ} (ha : a ≤ b) (hb : b ≤ k),
      (∀ t (_ : a ≤ t) (_ : t < b), 1 ≤ (π ⟨t, by omega⟩).2 ∧ (π ⟨t, by omega⟩).2 ≤ m) →
      M.Reaches (uTape (m + Δ))
        ((π ⟨a, by omega⟩).1, (π ⟨a, by omega⟩).2 + shift)
        ((π ⟨b, by omega⟩).1, (π ⟨b, by omega⟩).2 + shift) := by
  intro a b ha hb hint
  induction b with
  | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; exact Relation.ReflTransGen.refl
  | succ b ih =>
      by_cases hab : a = b + 1
      · subst hab; exact Relation.ReflTransGen.refl
      · have hprev := ih (by omega) (by omega) (fun t ht1 ht2 => hint t ht1 (by omega))
        have hst := hrun ⟨b, by omega⟩
        have hbd := hint b (by omega) (Nat.lt_succ_self b)
        have hlift := step_lift_interior (Δ := Δ) hst hbd.1 hbd.2 hsh
        exact hprev.trans (Relation.ReflTransGen.single hlift)

/-- Discrete Intermediate Value Theorem (increasing): along a unary run from `a` to `b` with
`pos(a) ≤ x ≤ pos(b)`, there exists a first time `t ∈ [a, b]` with `pos(t) = x`. -/
theorem exists_first_visit_le {Q : Type} {M : TwoWayNFA Q Unit} {m k : ℕ}
    {π : Fin (k + 1) → Q × ℕ} (hrun : IsUnaryRun M m k π) :
    ∀ {a b : ℕ} (ha : a ≤ b) (hb : b ≤ k) {x : ℕ},
      (π ⟨a, by omega⟩).2 ≤ x → x ≤ (π ⟨b, by omega⟩).2 →
      ∃ t : Fin (k + 1), a ≤ t.val ∧ t.val ≤ b ∧ (π t).2 = x ∧
        ∀ s (_ : a ≤ s) (_ : s < t.val), (π ⟨s, by omega⟩).2 < x := by
  intro a b ha hb x hax hxb
  have hex : ∃ d, ∃ (_ : a + d ≤ b), x ≤ (π ⟨a + d, by omega⟩).2 :=
    ⟨b - a, by omega, by simpa [Nat.add_sub_of_le ha] using hxb⟩
  classical
  have hspec := Nat.find_spec hex
  set d₀ := Nat.find hex
  obtain ⟨hd₀_le, hd₀_val⟩ := hspec
  have hmin : ∀ d < d₀, ¬ ∃ (_ : a + d ≤ b), x ≤ (π ⟨a + d, by omega⟩).2 :=
    fun d hd => Nat.find_min hex hd
  refine ⟨⟨a + d₀, by omega⟩, show a ≤ a + d₀ by omega, hd₀_le, ?_, ?_⟩
  · by_cases hd0 : d₀ = 0
    · have hEq : (⟨a + d₀, by omega⟩ : Fin (k + 1)) = ⟨a, by omega⟩ :=
        Fin.ext (show a + d₀ = a by omega)
      rw [hEq] at hd₀_val ⊢
      omega
    · set d' := d₀ - 1
      have hprev_lt : (π ⟨a + d', by omega⟩).2 < x := by
        by_contra hle
        exact hmin d' (by omega) ⟨by omega, by omega⟩
      have hstep := step_pos_bounds (hrun ⟨a + d', by omega⟩)
      have hEq : (⟨a + d' + 1, by omega⟩ : Fin (k + 1)) = ⟨a + d₀, by omega⟩ :=
        Fin.ext (show a + d' + 1 = a + d₀ by omega)
      have hstep' : (π ⟨a + d' + 1, by omega⟩).2 ≤ (π ⟨a + d', by omega⟩).2 + 1 := by
        rcases hstep.2.2 with h | h | h <;> simp only [Fin.castSucc_mk, Fin.succ_mk] at h <;> omega
      rw [hEq] at hstep'
      omega
  · intro s hs1 hs2
    change s < a + d₀ at hs2
    have hnot := hmin (s - a) (by omega)
    have hle : a + (s - a) ≤ b := by omega
    have hge : ¬ x ≤ (π ⟨a + (s - a), by omega⟩).2 := fun h => hnot ⟨hle, h⟩
    have hEq : (⟨a + (s - a), by omega⟩ : Fin (k + 1)) = ⟨s, by omega⟩ :=
      Fin.ext (show a + (s - a) = s by omega)
    rw [hEq] at hge
    omega

/-- Discrete Intermediate Value Theorem (decreasing): along a unary run from `a` to `b` with
`pos(b) ≤ x ≤ pos(a)`, there exists a first time `t ∈ [a, b]` with `pos(t) = x`. -/
theorem exists_first_visit_ge {Q : Type} {M : TwoWayNFA Q Unit} {m k : ℕ}
    {π : Fin (k + 1) → Q × ℕ} (hrun : IsUnaryRun M m k π) :
    ∀ {a b : ℕ} (ha : a ≤ b) (hb : b ≤ k) {x : ℕ},
      (π ⟨b, by omega⟩).2 ≤ x → x ≤ (π ⟨a, by omega⟩).2 →
      ∃ t : Fin (k + 1), a ≤ t.val ∧ t.val ≤ b ∧ (π t).2 = x ∧
        ∀ s (_ : a ≤ s) (_ : s < t.val), x < (π ⟨s, by omega⟩).2 := by
  intro a b ha hb x hbx hxa
  have hex : ∃ d, ∃ (_ : a + d ≤ b), (π ⟨a + d, by omega⟩).2 ≤ x :=
    ⟨b - a, by omega, by simpa [Nat.add_sub_of_le ha] using hbx⟩
  classical
  have hspec := Nat.find_spec hex
  set d₀ := Nat.find hex
  obtain ⟨hd₀_le, hd₀_val⟩ := hspec
  have hmin : ∀ d < d₀, ¬ ∃ (_ : a + d ≤ b), (π ⟨a + d, by omega⟩).2 ≤ x :=
    fun d hd => Nat.find_min hex hd
  refine ⟨⟨a + d₀, by omega⟩, show a ≤ a + d₀ by omega, hd₀_le, ?_, ?_⟩
  · by_cases hd0 : d₀ = 0
    · have hEq : (⟨a + d₀, by omega⟩ : Fin (k + 1)) = ⟨a, by omega⟩ :=
        Fin.ext (show a + d₀ = a by omega)
      rw [hEq] at hd₀_val ⊢
      omega
    · set d' := d₀ - 1
      have hprev_gt : x < (π ⟨a + d', by omega⟩).2 := by
        by_contra hle
        exact hmin d' (by omega) ⟨by omega, by omega⟩
      have hstep := step_pos_bounds (hrun ⟨a + d', by omega⟩)
      have hEq : (⟨a + d' + 1, by omega⟩ : Fin (k + 1)) = ⟨a + d₀, by omega⟩ :=
        Fin.ext (show a + d' + 1 = a + d₀ by omega)
      have hstep' : (π ⟨a + d', by omega⟩).2 ≤ (π ⟨a + d' + 1, by omega⟩).2 + 1 := by
        rcases hstep.2.2 with h | h | h <;> simp only [Fin.castSucc_mk, Fin.succ_mk] at h <;> omega
      rw [hEq] at hstep'
      omega
  · intro s hs1 hs2
    change s < a + d₀ at hs2
    have hnot := hmin (s - a) (by omega)
    have hle : a + (s - a) ≤ b := by omega
    have hle' : ¬ (π ⟨a + (s - a), by omega⟩).2 ≤ x := fun h => hnot ⟨hle, h⟩
    have hEq : (⟨a + (s - a), by omega⟩ : Fin (k + 1)) = ⟨s, by omega⟩ :=
      Fin.ext (show a + (s - a) = s by omega)
    rw [hEq] at hle'
    omega

/-- Pumping a single left-to-right endmarker-free traversal `[a .. b]` (`0 → m + 1`) when
`Fintype.card Q < bound` and `bound ≤ m + 1`: finds a loop length `1 ≤ ℓ < bound` such that
for every multiple `Δ` of `ℓ`, `((π a).1, 0)` reaches `((π b).1, m + 1 + Δ)` on `uTape (m + Δ)`. -/
theorem pump_LR_segment {Q : Type} [Fintype Q] {M : TwoWayNFA Q Unit} {m bound k a b : ℕ}
    {π : Fin (k + 1) → Q × ℕ} (hrun : IsUnaryRun M m k π)
    (hcard : Fintype.card Q < bound) (hbd : bound ≤ m + 1)
    (hab : a < b) (hb : b ≤ k)
    (hstart : (π ⟨a, by omega⟩).2 = 0) (hend : (π ⟨b, by omega⟩).2 = m + 1)
    (hmid : ∀ s (_ : a < s) (_ : s < b), 1 ≤ (π ⟨s, by omega⟩).2 ∧ (π ⟨s, by omega⟩).2 ≤ m) :
    ∃ ℓ, 1 ≤ ℓ ∧ ℓ < bound ∧
      ∀ Δ, ℓ ∣ Δ →
        M.Reaches (uTape (m + Δ)) ((π ⟨a, by omega⟩).1, 0) ((π ⟨b, by omega⟩).1, m + 1 + Δ) := by
  classical
  have hfv : ∀ i : Fin bound, ∃ t : Fin (k + 1), a ≤ t.val ∧ t.val ≤ b ∧ (π t).2 = i.val + 1 ∧
      ∀ s (_ : a ≤ s) (_ : s < t.val), (π ⟨s, by omega⟩).2 < i.val + 1 := fun i =>
    exists_first_visit_le hrun (by omega) hb (by omega) (by omega)
  let fv : Fin bound → Fin (k + 1) := fun i => Classical.choose (hfv i)
  have hfv_spec : ∀ i : Fin bound, a ≤ (fv i).val ∧ (fv i).val ≤ b ∧ (π (fv i)).2 = i.val + 1 ∧
      ∀ s (_ : a ≤ s) (_ : s < (fv i).val), (π ⟨s, by omega⟩).2 < i.val + 1 := fun i =>
    Classical.choose_spec (hfv i)
  have hlt_card : Fintype.card Q < Fintype.card (Fin bound) := by simpa using hcard
  obtain ⟨i₁, i₂, hne, hst_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin bound => (π (fv i)).1) hlt_card
  have hord : ∃ x y : Fin bound, x.val < y.val ∧ (π (fv x)).1 = (π (fv y)).1 := by
    by_cases hlt : i₁.val < i₂.val
    · exact ⟨i₁, i₂, hlt, hst_eq⟩
    · have hgt : i₂.val < i₁.val := by
        have : i₁.val ≠ i₂.val := fun h => hne (Fin.ext h)
        omega
      exact ⟨i₂, i₁, hgt, hst_eq.symm⟩
  obtain ⟨x, y, hxy, hr_eq⟩ := hord
  set ta : Fin (k + 1) := fv x
  set tb : Fin (k + 1) := fv y
  have hta : a ≤ ta.val ∧ ta.val ≤ b ∧ (π ta).2 = x.val + 1 ∧
      ∀ s (_ : a ≤ s) (_ : s < ta.val), (π ⟨s, by omega⟩).2 < x.val + 1 := hfv_spec x
  have htb : a ≤ tb.val ∧ tb.val ≤ b ∧ (π tb).2 = y.val + 1 ∧
      ∀ s (_ : a ≤ s) (_ : s < tb.val), (π ⟨s, by omega⟩).2 < y.val + 1 := hfv_spec y
  have hta_gt : a < ta.val := by
    by_contra hle
    have hta1 := hta.1
    have hEq : ta = ⟨a, by omega⟩ := Fin.ext (show ta.val = a by omega)
    have : (π ta).2 = 0 := by simpa [hEq] using hstart
    omega
  have htatb' : ta.val < tb.val := by
    by_cases hEq : ta.val = tb.val
    · exfalso
      have h1 : (π ta).2 = (π tb).2 := congrArg (fun z => (π z).2) (Fin.ext hEq)
      omega
    · by_contra hnot
      have hlt_ab : tb.val < ta.val := by omega
      have hlt_x := hta.2.2.2 tb.val htb.1 hlt_ab
      have hmk : (⟨tb.val, by omega⟩ : Fin (k + 1)) = tb := rfl
      rw [hmk] at hlt_x
      omega
  refine ⟨y.val - x.val, by omega, by omega, fun Δ hdvd => ?_⟩
  obtain ⟨K, hΔ⟩ := hdvd
  set ℓ := y.val - x.val
  let r := (π ta).1
  have hr_tb : (π tb).1 = r := hr_eq.symm
  -- 1. Prefix [a .. ta] lifted left
  have hpref : M.Reaches (uTape (m + Δ)) ((π ⟨a, by omega⟩).1, 0) (r, x.val + 1) := by
    have h1 := subrun_lift_left (Δ := Δ) hrun hta.1 (by omega) (fun t ht1 ht2 => by
      by_cases hta_eq : t = a
      · simp [hta_eq, hstart]
      · exact (hmid t (by omega) (by omega)).2)
    have ha_eq : π ⟨a, by omega⟩ = ((π ⟨a, by omega⟩).1, 0) := Prod.ext rfl hstart
    have hta_eq : π ⟨ta.val, by omega⟩ = (r, x.val + 1) := Prod.ext rfl hta.2.2.1
    rw [← ha_eq, ← hta_eq]; exact h1
  -- 2. Loop [ta .. tb] repeated K + 1 times: (r, x + 1) ~> (r, x + 1 + (K + 1) * ℓ)
  have hloop : ∀ c ≤ K + 1,
      M.Reaches (uTape (m + Δ)) (r, x.val + 1) (r, x.val + 1 + c * ℓ) := by
    intro c
    induction c with
    | zero =>
        intro _
        simp only [zero_mul, add_zero]
        exact Relation.ReflTransGen.refl
    | succ c ih =>
        intro hc
        have hprev := ih (by omega)
        have hsh : c * ℓ ≤ Δ := by
          rw [hΔ, Nat.mul_comm ℓ K]; exact Nat.mul_le_mul_right ℓ (by omega)
        have h1 := subrun_lift_interior (Δ := Δ) (shift := c * ℓ) hrun hsh
          (Nat.le_of_lt htatb') (by omega) (fun t ht1 ht2 => hmid t (by omega) (by omega))
        have hstart_eq : ((π ⟨ta.val, by omega⟩).1, (π ⟨ta.val, by omega⟩).2 + c * ℓ) =
            (r, x.val + 1 + c * ℓ) := Prod.ext rfl (by exact congrArg (· + c * ℓ) hta.2.2.1)
        have hend_eq : ((π ⟨tb.val, by omega⟩).1, (π ⟨tb.val, by omega⟩).2 + c * ℓ) =
            (r, x.val + 1 + (c + 1) * ℓ) := Prod.ext hr_tb (by
              have htb_pos : (π tb).2 = y.val + 1 := htb.2.2.1
              have hadd : (c + 1) * ℓ = c * ℓ + ℓ := by ring
              change (π tb).2 + c * ℓ = x.val + 1 + (c + 1) * ℓ
              omega)
        rw [hstart_eq, hend_eq] at h1
        exact hprev.trans h1
  have hloop_all : M.Reaches (uTape (m + Δ)) (r, x.val + 1) (r, y.val + 1 + Δ) := by
    have h1 := hloop (K + 1) (le_refl _)
    have heq : x.val + 1 + (K + 1) * ℓ = y.val + 1 + Δ := by
      have hmul : (K + 1) * ℓ = ℓ * K + ℓ := by ring
      omega
    rwa [heq] at h1
  -- 3. Suffix [tb .. b] lifted by +Δ
  have hsuff : M.Reaches (uTape (m + Δ)) (r, y.val + 1 + Δ) ((π ⟨b, by omega⟩).1, m + 1 + Δ) := by
    have h1 := subrun_lift_interior (Δ := Δ) (shift := Δ) hrun (le_refl Δ)
      htb.2.1 hb (fun t ht1 ht2 => hmid t (by omega) (by omega))
    have hstart_eq : ((π ⟨tb.val, by omega⟩).1, (π ⟨tb.val, by omega⟩).2 + Δ) =
        (r, y.val + 1 + Δ) := Prod.ext hr_tb (by exact congrArg (· + Δ) htb.2.2.1)
    have hend_eq : ((π ⟨b, by omega⟩).1, (π ⟨b, by omega⟩).2 + Δ) =
        ((π ⟨b, by omega⟩).1, m + 1 + Δ) := Prod.ext rfl (by rw [hend])
    rw [hstart_eq, hend_eq] at h1
    exact h1
  exact hpref.trans (hloop_all.trans hsuff)

/-- Pumping a single right-to-left endmarker-free traversal `[a .. b]` (`m + 1 → 0`) when
`Fintype.card Q < bound` and `bound ≤ m + 1`: finds `1 ≤ ℓ < bound` such that for every
multiple `Δ` of `ℓ`, `((π a).1, m + 1 + Δ)` reaches `((π b).1, 0)` on `uTape (m + Δ)`. -/
theorem pump_RL_segment {Q : Type} [Fintype Q] {M : TwoWayNFA Q Unit} {m bound k a b : ℕ}
    {π : Fin (k + 1) → Q × ℕ} (hrun : IsUnaryRun M m k π)
    (hcard : Fintype.card Q < bound) (hbd : bound ≤ m + 1)
    (hab : a < b) (hb : b ≤ k)
    (hstart : (π ⟨a, by omega⟩).2 = m + 1) (hend : (π ⟨b, by omega⟩).2 = 0)
    (hmid : ∀ s (_ : a < s) (_ : s < b), 1 ≤ (π ⟨s, by omega⟩).2 ∧ (π ⟨s, by omega⟩).2 ≤ m) :
    ∃ ℓ, 1 ≤ ℓ ∧ ℓ < bound ∧
      ∀ Δ, ℓ ∣ Δ →
        M.Reaches (uTape (m + Δ)) ((π ⟨a, by omega⟩).1, m + 1 + Δ) ((π ⟨b, by omega⟩).1, 0) := by
  classical
  have hfv : ∀ i : Fin bound, ∃ t : Fin (k + 1), a ≤ t.val ∧ t.val ≤ b ∧ (π t).2 = m - i.val ∧
      ∀ s (_ : a ≤ s) (_ : s < t.val), m - i.val < (π ⟨s, by omega⟩).2 := fun i =>
    exists_first_visit_ge hrun (by omega) hb (by omega) (by omega)
  let fv : Fin bound → Fin (k + 1) := fun i => Classical.choose (hfv i)
  have hfv_spec : ∀ i : Fin bound, a ≤ (fv i).val ∧ (fv i).val ≤ b ∧ (π (fv i)).2 = m - i.val ∧
      ∀ s (_ : a ≤ s) (_ : s < (fv i).val), m - i.val < (π ⟨s, by omega⟩).2 := fun i =>
    Classical.choose_spec (hfv i)
  have hlt_card : Fintype.card Q < Fintype.card (Fin bound) := by simpa using hcard
  obtain ⟨i₁, i₂, hne, hst_eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin bound => (π (fv i)).1) hlt_card
  have hord : ∃ x y : Fin bound, x.val < y.val ∧ (π (fv x)).1 = (π (fv y)).1 := by
    by_cases hlt : i₁.val < i₂.val
    · exact ⟨i₁, i₂, hlt, hst_eq⟩
    · have hgt : i₂.val < i₁.val := by
        have : i₁.val ≠ i₂.val := fun h => hne (Fin.ext h)
        omega
      exact ⟨i₂, i₁, hgt, hst_eq.symm⟩
  obtain ⟨x, y, hxy, hr_eq⟩ := hord
  set ta : Fin (k + 1) := fv x
  set tb : Fin (k + 1) := fv y
  have hta : a ≤ ta.val ∧ ta.val ≤ b ∧ (π ta).2 = m - x.val ∧
      ∀ s (_ : a ≤ s) (_ : s < ta.val), m - x.val < (π ⟨s, by omega⟩).2 := hfv_spec x
  have htb : a ≤ tb.val ∧ tb.val ≤ b ∧ (π tb).2 = m - y.val ∧
      ∀ s (_ : a ≤ s) (_ : s < tb.val), m - y.val < (π ⟨s, by omega⟩).2 := hfv_spec y
  have hta_gt : a < ta.val := by
    by_contra hle
    have hta1 := hta.1
    have hEq : ta = ⟨a, by omega⟩ := Fin.ext (show ta.val = a by omega)
    have : (π ta).2 = m + 1 := by simpa [hEq] using hstart
    omega
  have htatb : ta.val < tb.val := by
    by_cases hEq : ta.val = tb.val
    · exfalso
      have h1 : (π ta).2 = (π tb).2 := congrArg (fun z => (π z).2) (Fin.ext hEq)
      omega
    · by_contra hnot
      have hlt_ab : tb.val < ta.val := by omega
      have hgt_x := hta.2.2.2 tb.val htb.1 hlt_ab
      have hmk : (⟨tb.val, by omega⟩ : Fin (k + 1)) = tb := rfl
      rw [hmk] at hgt_x
      omega
  refine ⟨y.val - x.val, by omega, by omega, fun Δ hdvd => ?_⟩
  obtain ⟨K, hΔ⟩ := hdvd
  set ℓ := y.val - x.val
  let r := (π ta).1
  have hr_tb : (π tb).1 = r := hr_eq.symm
  -- 1. Prefix [a .. ta] shifted right by +Δ
  have hpref : M.Reaches (uTape (m + Δ)) ((π ⟨a, by omega⟩).1, m + 1 + Δ) (r, m - x.val + Δ) := by
    have h1 := subrun_lift_right (Δ := Δ) hrun hta.1 (by omega) (fun t ht1 ht2 => by
      by_cases hEq : t = a
      · simp [hEq, hstart]
      · exact (hmid t (by omega) (by omega)).1)
    have ha_eq : ((π ⟨a, by omega⟩).1, (π ⟨a, by omega⟩).2 + Δ) =
        ((π ⟨a, by omega⟩).1, m + 1 + Δ) := Prod.ext rfl (by rw [hstart])
    have hta_eq : ((π ⟨ta.val, by omega⟩).1, (π ⟨ta.val, by omega⟩).2 + Δ) =
        (r, m - x.val + Δ) := Prod.ext rfl (by exact congrArg (· + Δ) hta.2.2.1)
    rw [ha_eq, hta_eq] at h1
    exact h1
  -- 2. Loop [ta .. tb] repeated K + 1 times moving leftward by ℓ each time
  have hloop : ∀ c ≤ K + 1,
      M.Reaches (uTape (m + Δ)) (r, m - x.val + Δ) (r, m - x.val + Δ - c * ℓ) := by
    intro c
    induction c with
    | zero =>
        intro _
        simp only [zero_mul, Nat.sub_zero]
        exact Relation.ReflTransGen.refl
    | succ c ih =>
        intro hc
        have hprev := ih (by omega)
        have hsh : (K - c) * ℓ ≤ Δ := by
          rw [hΔ, Nat.mul_comm ℓ K]; exact Nat.mul_le_mul_right ℓ (by omega)
        have h1 := subrun_lift_interior (Δ := Δ) (shift := (K - c) * ℓ) hrun hsh
          (Nat.le_of_lt htatb) (by omega) (fun t ht1 ht2 => hmid t (by omega) (by omega))
        have hstart_eq : ((π ⟨ta.val, by omega⟩).1, (π ⟨ta.val, by omega⟩).2 + (K - c) * ℓ) =
            (r, m - x.val + Δ - c * ℓ) := Prod.ext rfl (by
              have hta_pos : (π ta).2 = m - x.val := hta.2.2.1
              have hmul : (K - c) * ℓ + c * ℓ = ℓ * K := by
                rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), Nat.mul_comm]
              change (π ta).2 + (K - c) * ℓ = m - x.val + Δ - c * ℓ
              omega)
        have hend_eq : ((π ⟨tb.val, by omega⟩).1, (π ⟨tb.val, by omega⟩).2 + (K - c) * ℓ) =
            (r, m - x.val + Δ - (c + 1) * ℓ) := Prod.ext hr_tb (by
              have htb_pos : (π tb).2 = m - y.val := htb.2.2.1
              have hmul : (K - c) * ℓ + c * ℓ = ℓ * K := by
                rw [← Nat.add_mul, Nat.sub_add_cancel (by omega), Nat.mul_comm]
              have hmul2 : (c + 1) * ℓ = c * ℓ + ℓ := by ring
              change (π tb).2 + (K - c) * ℓ = m - x.val + Δ - (c + 1) * ℓ
              omega)
        rw [hstart_eq, hend_eq] at h1
        exact hprev.trans h1
  have hloop_all : M.Reaches (uTape (m + Δ)) (r, m - x.val + Δ) (r, m - y.val) := by
    have h1 := hloop (K + 1) (le_refl _)
    have heq : m - x.val + Δ - (K + 1) * ℓ = m - y.val := by
      have hmul : (K + 1) * ℓ = ℓ * K + ℓ := by ring
      omega
    rwa [heq] at h1
  -- 3. Suffix [tb .. b] lifted with shift = 0
  have hsuff : M.Reaches (uTape (m + Δ)) (r, m - y.val) ((π ⟨b, by omega⟩).1, 0) := by
    have h1 := subrun_lift_interior (Δ := Δ) (shift := 0) hrun (Nat.zero_le Δ)
      htb.2.1 hb (fun t ht1 ht2 => hmid t (by omega) (by omega))
    have hstart_eq : ((π ⟨tb.val, by omega⟩).1, (π ⟨tb.val, by omega⟩).2 + 0) =
        (r, m - y.val) := Prod.ext hr_tb (by
          have htb_pos : (π tb).2 = m - y.val := htb.2.2.1
          change (π tb).2 + 0 = m - y.val; omega)
    have hend_eq : ((π ⟨b, by omega⟩).1, (π ⟨b, by omega⟩).2 + 0) =
        ((π ⟨b, by omega⟩).1, 0) := Prod.ext rfl (by rw [hend])
    rw [hstart_eq, hend_eq] at h1
    exact h1
  exact hpref.trans (hloop_all.trans hsuff)

/-- **Universal Unary `2NFA` Pumping Lemma (`unary_2nfa_pump`):**
Let `M : TwoWayNFA Q Unit` accept `a^m`, and let `bound` satisfy `Fintype.card Q < bound` and
`bound ≤ m + 1`. Then there exists a finite list of positive traversal loop lengths `L : List ℕ`
(empty when the run uses only U-turns, `r = 0`) with `∀ ℓ ∈ L, 1 ≤ ℓ ∧ ℓ < bound` such that
`M` accepts `a^{m + Δ}` for EVERY `Δ : ℕ` divisible by all `ℓ ∈ L`. -/
theorem unary_2nfa_pump {Q : Type} [Fintype Q] (M : TwoWayNFA Q Unit) {m bound : ℕ}
    (hcard : Fintype.card Q < bound) (hbd : bound ≤ m + 1)
    (hacc : M.accepts (List.replicate m ())) :
    ∃ L : List ℕ, (∀ ℓ ∈ L, 1 ≤ ℓ ∧ ℓ < bound) ∧
      ∀ Δ : ℕ, (∀ ℓ ∈ L, ℓ ∣ Δ) → M.accepts (List.replicate (m + Δ) ()) := by
  obtain ⟨q_acc, pos_acc, hpos_acc, hreach, hMacc⟩ := hacc
  change pos_acc < (uTape m).length at hpos_acc
  change M.Reaches (uTape m) (M.start, 0) (q_acc, pos_acc) at hreach
  change M.accept q_acc ((uTape m)[pos_acc]'hpos_acc) = true at hMacc
  obtain ⟨k, π, hrun, h0, hlast⟩ := exists_isUnaryRun_of_reaches M m hreach
  have hmain : ∀ d t (ht : t ≤ k), k - t = d →
      ((π ⟨t, by omega⟩).2 = 0 ∨ (π ⟨t, by omega⟩).2 = m + 1) →
      ∃ L : List ℕ, (∀ ℓ ∈ L, 1 ≤ ℓ ∧ ℓ < bound) ∧
        ∀ Δ : ℕ, (∀ ℓ ∈ L, ℓ ∣ Δ) →
          ∃ qf pf, ∃ (hpf : pf < (uTape (m + Δ)).length),
            M.Reaches (uTape (m + Δ))
              ((π ⟨t, by omega⟩).1, if (π ⟨t, by omega⟩).2 = 0 then 0 else m + 1 + Δ) (qf, pf) ∧
            M.accept qf ((uTape (m + Δ))[pf]'hpf) = true := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
        intro t ht hd hend_t
        by_cases hex : ∃ s, ∃ (_ : t < s) (_ : s ≤ k),
            ((π ⟨s, by omega⟩).2 = 0 ∨ (π ⟨s, by omega⟩).2 = m + 1)
        · classical
          have hspec := Nat.find_spec hex
          set s := Nat.find hex
          obtain ⟨hs1, hs2, hs_end⟩ := hspec
          have hmin : ∀ r < s, ¬ ∃ (_ : t < r) (_ : r ≤ k),
              ((π ⟨r, by omega⟩).2 = 0 ∨ (π ⟨r, by omega⟩).2 = m + 1) :=
            fun r hr => Nat.find_min hex hr
          have hmid : ∀ r (_ : t < r) (_ : r < s),
              1 ≤ (π ⟨r, by omega⟩).2 ∧ (π ⟨r, by omega⟩).2 ≤ m := by
            intro r hr1 hr2
            have hnot := hmin r hr2
            have hbd_r : (π ⟨r, by omega⟩).2 ≤ m + 1 := by
              have hst := (step_pos_bounds (hrun ⟨r, by omega⟩)).1
              simpa only [Fin.castSucc_mk] using hst
            have hnot_end : ¬ ((π ⟨r, by omega⟩).2 = 0 ∨ (π ⟨r, by omega⟩).2 = m + 1) :=
              fun h => hnot ⟨hr1, by omega, h⟩
            omega
          obtain ⟨L_tail, hL_tail, htail_ok⟩ := ih (k - s) (by omega) s hs2 rfl hs_end
          rcases hend_t with ht0 | htm <;> rcases hs_end with hs0 | hsm
          · -- Left U-turn (0 -> 0)
            refine ⟨L_tail, hL_tail, fun Δ hΔ => ?_⟩
            obtain ⟨qf, pf, hpf, hrun_tail, ha_tail⟩ := htail_ok Δ hΔ
            have huturn := subrun_lift_left (Δ := Δ) hrun (Nat.le_of_lt hs1) hs2 (fun r hr1 hr2 => by
              by_cases hrt : r = t
              · subst hrt; omega
              · by_cases hrs : r = s
                · subst hrs; omega
                · exact (hmid r (by omega) (by omega)).2)
            simp only [ht0, ↓reduceIte]
            simp only [hs0, ↓reduceIte] at hrun_tail
            have h1 : π ⟨t, by omega⟩ = ((π ⟨t, by omega⟩).1, 0) := Prod.ext rfl ht0
            have h2 : π ⟨s, by omega⟩ = ((π ⟨s, by omega⟩).1, 0) := Prod.ext rfl hs0
            rw [h1, h2] at huturn
            exact ⟨qf, pf, hpf, huturn.trans hrun_tail, ha_tail⟩
          · -- Left-to-right traversal (0 -> m + 1)
            obtain ⟨ℓ, hℓ1, hℓb, hpump⟩ := pump_LR_segment hrun hcard hbd hs1 hs2 ht0 hsm hmid
            refine ⟨ℓ :: L_tail, fun x hx => ?_, fun Δ hΔ => ?_⟩
            · simp only [List.mem_cons] at hx
              rcases hx with rfl | hx'
              · exact ⟨hℓ1, hℓb⟩
              · exact hL_tail x hx'
            · obtain ⟨qf, pf, hpf, hrun_tail, ha_tail⟩ :=
                htail_ok Δ (fun x hx => hΔ x (List.mem_cons_of_mem ℓ hx))
              have hseg := hpump Δ (hΔ ℓ (List.mem_cons_self ..))
              have hne0 : m + 1 ≠ 0 := by omega
              simp only [ht0, ↓reduceIte]
              simp only [hsm, hne0, ↓reduceIte] at hrun_tail
              exact ⟨qf, pf, hpf, hseg.trans hrun_tail, ha_tail⟩
          · -- Right-to-left traversal (m + 1 -> 0)
            obtain ⟨ℓ, hℓ1, hℓb, hpump⟩ := pump_RL_segment hrun hcard hbd hs1 hs2 htm hs0 hmid
            refine ⟨ℓ :: L_tail, fun x hx => ?_, fun Δ hΔ => ?_⟩
            · simp only [List.mem_cons] at hx
              rcases hx with rfl | hx'
              · exact ⟨hℓ1, hℓb⟩
              · exact hL_tail x hx'
            · obtain ⟨qf, pf, hpf, hrun_tail, ha_tail⟩ :=
                htail_ok Δ (fun x hx => hΔ x (List.mem_cons_of_mem ℓ hx))
              have hseg := hpump Δ (hΔ ℓ (List.mem_cons_self ..))
              have hne0 : m + 1 ≠ 0 := by omega
              simp only [htm, hne0, ↓reduceIte]
              simp only [hs0, ↓reduceIte] at hrun_tail
              exact ⟨qf, pf, hpf, hseg.trans hrun_tail, ha_tail⟩
          · -- Right U-turn (m + 1 -> m + 1)
            refine ⟨L_tail, hL_tail, fun Δ hΔ => ?_⟩
            obtain ⟨qf, pf, hpf, hrun_tail, ha_tail⟩ := htail_ok Δ hΔ
            have huturn := subrun_lift_right (Δ := Δ) hrun (Nat.le_of_lt hs1) hs2 (fun r hr1 hr2 => by
              by_cases hrt : r = t
              · subst hrt; omega
              · by_cases hrs : r = s
                · subst hrs; omega
                · exact (hmid r (by omega) (by omega)).1)
            have hne0 : m + 1 ≠ 0 := by omega
            simp only [htm, hne0, ↓reduceIte]
            simp only [hsm, hne0, ↓reduceIte] at hrun_tail
            have h1 : ((π ⟨t, by omega⟩).1, (π ⟨t, by omega⟩).2 + Δ) =
                ((π ⟨t, by omega⟩).1, m + 1 + Δ) := Prod.ext rfl (by rw [htm])
            have h2 : ((π ⟨s, by omega⟩).1, (π ⟨s, by omega⟩).2 + Δ) =
                ((π ⟨s, by omega⟩).1, m + 1 + Δ) := Prod.ext rfl (by rw [hsm])
            rw [h1, h2] at huturn
            exact ⟨qf, pf, hpf, huturn.trans hrun_tail, ha_tail⟩
        · -- Final tail after last endmarker visit (no later endmarker visit!)
          refine ⟨[], by simp, fun Δ _ => ?_⟩
          rcases hend_t with ht0 | htm
          · -- Tail starting at left endmarker 0: never visits m + 1!
            have hstay : ∀ r (_ : t ≤ r) (_ : r ≤ k), (π ⟨r, by omega⟩).2 ≤ m := by
              intro r hr1 hr2
              by_cases hrt : r = t
              · simp [hrt, ht0]
              · have hnot : ¬ ((π ⟨r, by omega⟩).2 = 0 ∨ (π ⟨r, by omega⟩).2 = m + 1) :=
                  fun h => hex ⟨r, by omega, hr2, h⟩
                have hbd_r : (π ⟨r, by omega⟩).2 ≤ m + 1 := by
                  by_cases hrk : r = k
                  · have hEq : π ⟨r, by omega⟩ = (q_acc, pos_acc) := by
                      have : (⟨r, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext hrk
                      rw [this, hlast]
                    simp only [hEq]; simp only [uTape_length] at hpos_acc; omega
                  · exact (step_pos_bounds (hrun ⟨r, by omega⟩)).1
                omega
            have htail := subrun_lift_left (Δ := Δ) hrun ht (le_refl k) hstay
            have h1 : π ⟨t, by omega⟩ = ((π ⟨t, by omega⟩).1, 0) := Prod.ext rfl ht0
            have h2 : π ⟨k, by omega⟩ = (q_acc, pos_acc) := hlast
            rw [h1, h2] at htail
            have hpa_le : pos_acc ≤ m := by
              have := hstay k ht (le_refl k)
              simpa [h2] using this
            have hpf : pos_acc < (uTape (m + Δ)).length := by simp; omega
            have hsym : (uTape (m + Δ))[pos_acc]'hpf = (uTape m)[pos_acc]'hpos_acc := by
              by_cases h0p : pos_acc = 0
              · subst h0p; rw [uTape_zero, uTape_zero]
              · rw [uTape_interior (m + Δ) pos_acc (by omega) (by omega) hpf,
                    uTape_interior m pos_acc (by omega) hpa_le hpos_acc]
            simp only [ht0, ↓reduceIte]
            exact ⟨q_acc, pos_acc, hpf, htail, by rw [hsym]; exact hMacc⟩
          · -- Tail starting at right endmarker m + 1: never visits 0!
            have hstay : ∀ r (_ : t ≤ r) (_ : r ≤ k), 1 ≤ (π ⟨r, by omega⟩).2 := by
              intro r hr1 hr2
              by_cases hrt : r = t
              · simp [hrt, htm]
              · have hnot : ¬ ((π ⟨r, by omega⟩).2 = 0 ∨ (π ⟨r, by omega⟩).2 = m + 1) :=
                  fun h => hex ⟨r, by omega, hr2, h⟩
                omega
            have htail := subrun_lift_right (Δ := Δ) hrun ht (le_refl k) hstay
            have h1 : ((π ⟨t, by omega⟩).1, (π ⟨t, by omega⟩).2 + Δ) =
                ((π ⟨t, by omega⟩).1, m + 1 + Δ) := Prod.ext rfl (by rw [htm])
            have h2 : π ⟨k, by omega⟩ = (q_acc, pos_acc) := hlast
            rw [h1, h2] at htail
            have hpa_ge : 1 ≤ pos_acc := by
              have := hstay k ht (le_refl k)
              simpa [h2] using this
            have hpa_le : pos_acc ≤ m + 1 := by simp only [uTape_length] at hpos_acc; omega
            have hpf : pos_acc + Δ < (uTape (m + Δ)).length := by simp; omega
            have hsym : (uTape (m + Δ))[pos_acc + Δ]'hpf = (uTape m)[pos_acc]'hpos_acc := by
              by_cases hmp : pos_acc = m + 1
              · subst hmp
                have hEq : (uTape (m + Δ))[m + 1 + Δ]'hpf = (uTape (m + Δ))[(m + Δ) + 1]'(by simp) := by
                  congr 1; omega
                rw [hEq, uTape_rightEnd, uTape_rightEnd]
              · rw [uTape_interior (m + Δ) (pos_acc + Δ) (by omega) (by omega) hpf,
                    uTape_interior m pos_acc hpa_ge (by omega) hpos_acc]
            have hne0 : m + 1 ≠ 0 := by omega
            simp only [htm, hne0, ↓reduceIte]
            exact ⟨q_acc, pos_acc + Δ, hpf, htail, by rw [hsym]; exact hMacc⟩
  have h0pos : (π ⟨0, by omega⟩).2 = 0 := by
    have : (⟨0, by omega⟩ : Fin (k + 1)) = 0 := rfl
    rw [this, h0]
  have h0st : (π ⟨0, by omega⟩).1 = M.start := by
    have : (⟨0, by omega⟩ : Fin (k + 1)) = 0 := rfl
    rw [this, h0]
  obtain ⟨L, hL, hok⟩ := hmain k 0 (Nat.zero_le k) (by omega) (Or.inl h0pos)
  refine ⟨L, hL, fun Δ hΔ => ?_⟩
  obtain ⟨qf, pf, hpf, hrunΔ, haΔ⟩ := hok Δ hΔ
  simp only [h0pos, h0st, ↓reduceIte] at hrunΔ
  exact ⟨qf, pf, hpf, hrunΔ, haΔ⟩

/-! ## Section 2: `EvenOdd(k)` Promise Problem and Theorem 4.1 (`2NFA ≥ 2^{k+1}`) -/

/-- The unary promise problem `EvenOdd(k)` (`Ambainis–Yakaryılmaz 2012`; `GY15 Section 4`):
yes-instances have length `m · 2^k` with `m` even, no-instances have length `m · 2^k` with
`m` odd. -/
def evenOddPromise (k : ℕ) : PromiseProblem Unit where
  yes := { w | ∃ m : ℕ, Even m ∧ w.length = m * 2 ^ k }
  no := { w | ∃ m : ℕ, Odd m ∧ w.length = m * 2 ^ k }
  disjoint := by
    rintro w ⟨m₁, hev, h1⟩ ⟨m₂, hodd, h2⟩
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    have hm : m₁ = m₂ := Nat.eq_of_mul_eq_mul_right hpos (h1.symm.trans h2)
    subst hm
    exact (Nat.not_odd_iff_even.mpr hev) hodd

/-- Membership in `(evenOddPromise k).yes` is equivalent to `2 ^ (k + 1) ∣ w.length`. -/
theorem mem_evenOdd_yes_iff (k : ℕ) (w : List Unit) :
    w ∈ (evenOddPromise k).yes ↔ 2 ^ (k + 1) ∣ w.length := by
  constructor
  · rintro ⟨m, ⟨r, rfl⟩, hlen⟩
    refine ⟨r, ?_⟩
    rw [hlen, pow_succ]; ring
  · rintro ⟨r, hr⟩
    refine ⟨2 * r, ⟨r, by ring⟩, ?_⟩
    rw [hr, pow_succ]; ring

/-- Exact `2^{k+1}`-state `1DFA` recognizing `(evenOddPromise k).yes` (hence solving
`evenOddPromise k`). -/
def evenOddDFA (k : ℕ) : RS59DFA (Fin (2 ^ (k + 1))) Unit where
  start := ⟨0, Nat.two_pow_pos (k + 1)⟩
  step q _ := ⟨(q.val + 1) % 2 ^ (k + 1), Nat.mod_lt _ (Nat.two_pow_pos (k + 1))⟩
  accept q := decide (q.val = 0)

/-- State-evolution invariant of `evenOddDFA k`. -/
theorem evenOddDFA_evalFrom (k : ℕ) (q : Fin (2 ^ (k + 1))) (w : List Unit) :
    ((evenOddDFA k).evalFrom q w).val = (q.val + w.length) % 2 ^ (k + 1) := by
  induction w generalizing q with
  | nil => simp [Nat.mod_eq_of_lt q.isLt]
  | cons _ w ih =>
      rw [RS59DFA.evalFrom_cons, ih]
      simp only [evenOddDFA, List.length_cons, Nat.mod_add_mod]
      congr 1; omega

/-- `evenOddDFA k` recognizes `(evenOddPromise k).yes` and solves `evenOddPromise k` in exact
state count `2^{k+1}`. -/
theorem evenOddDFA_solves (k : ℕ) :
    (∀ w, (evenOddDFA k).accepts w ↔ 2 ^ (k + 1) ∣ w.length) ∧
      SolvesPromise (evenOddDFA k).accepts (evenOddPromise k) ∧
      Fintype.card (Fin (2 ^ (k + 1))) = 2 ^ (k + 1) := by
  have hiff : ∀ w, (evenOddDFA k).accepts w ↔ 2 ^ (k + 1) ∣ w.length := by
    intro w
    dsimp only [RS59DFA.accepts, RS59DFA.eval]
    change decide (((evenOddDFA k).evalFrom (evenOddDFA k).start w).val = 0) = true ↔ _
    rw [evenOddDFA_evalFrom]
    simp only [evenOddDFA, zero_add, decide_eq_true_eq, Nat.dvd_iff_mod_eq_zero]
  refine ⟨hiff, ⟨fun w hw => (hiff w).mpr ((mem_evenOdd_yes_iff k w).mp hw), ?_⟩, Fintype.card_fin _⟩
  rintro w hw hacc
  exact (evenOddPromise k).disjoint w ((mem_evenOdd_yes_iff k w).mpr ((hiff w).mp hacc)) hw

/-- Elementary 2-adic decomposition: every positive natural `n` equals `γ * 2 ^ α` with `Odd γ`. -/
theorem twoAdicDecomp : ∀ n : ℕ, 0 < n → ∃ γ α : ℕ, Odd γ ∧ n = γ * 2 ^ α := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn
      by_cases hpar : n % 2 = 1
      · exact ⟨n, 0, Nat.odd_iff.mpr hpar, by simp⟩
      · have hdiv_pos : 0 < n / 2 := by omega
        have hdiv_lt : n / 2 < n := by omega
        obtain ⟨γ, α, hodd, hEq⟩ := ih (n / 2) hdiv_lt hdiv_pos
        refine ⟨γ, α + 1, hodd, ?_⟩
        have h2 : n = 2 * (n / 2) := by omega
        rw [h2, hEq, pow_succ]; ring

/-- If `2^r` divides `Nat.lcm a b` (with `a, b > 0`), then `2^r` divides `a` or `2^r` divides `b`. -/
theorem pow_two_dvd_lcm_iff {r a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    2 ^ r ∣ Nat.lcm a b → 2 ^ r ∣ a ∨ 2 ^ r ∣ b := by
  intro hdvd
  obtain ⟨γ₁, α₁, hodd₁, haEq⟩ := twoAdicDecomp a ha
  obtain ⟨γ₂, α₂, hodd₂, hbEq⟩ := twoAdicDecomp b hb
  have hd1 : a ∣ (γ₁ * γ₂) * 2 ^ max α₁ α₂ := by
    rw [haEq]
    have hpow : 2 ^ α₁ ∣ 2 ^ max α₁ α₂ := Nat.pow_dvd_pow 2 (le_max_left α₁ α₂)
    obtain ⟨t, ht⟩ := hpow
    refine ⟨γ₂ * t, ?_⟩
    rw [ht]; ring
  have hd2 : b ∣ (γ₁ * γ₂) * 2 ^ max α₁ α₂ := by
    rw [hbEq]
    have hpow : 2 ^ α₂ ∣ 2 ^ max α₁ α₂ := Nat.pow_dvd_pow 2 (le_max_right α₁ α₂)
    obtain ⟨t, ht⟩ := hpow
    refine ⟨γ₁ * t, ?_⟩
    rw [ht]; ring
  have hlcm : Nat.lcm a b ∣ (γ₁ * γ₂) * 2 ^ max α₁ α₂ := Nat.lcm_dvd hd1 hd2
  have h2r : 2 ^ r ∣ (γ₁ * γ₂) * 2 ^ max α₁ α₂ := dvd_trans hdvd hlcm
  have hcop : Nat.Coprime (2 ^ r) (γ₁ * γ₂) := by
    refine Nat.Coprime.pow_left r ?_
    obtain ⟨t, ht⟩ := Odd.mul hodd₁ hodd₂
    rw [Nat.coprime_iff_gcd_eq_one]
    have hd1 : Nat.gcd 2 (γ₁ * γ₂) ∣ 2 := Nat.gcd_dvd_left _ _
    have hd2 : Nat.gcd 2 (γ₁ * γ₂) ∣ γ₁ * γ₂ := Nat.gcd_dvd_right _ _
    have hle : Nat.gcd 2 (γ₁ * γ₂) ≤ 2 := Nat.le_of_dvd (by omega) hd1
    have hpos : 0 < Nat.gcd 2 (γ₁ * γ₂) := Nat.gcd_pos_of_pos_left _ (by omega)
    by_cases h2 : Nat.gcd 2 (γ₁ * γ₂) = 2
    · rw [h2] at hd2; obtain ⟨u, hu⟩ := hd2; omega
    · omega
  have hpow_dvd : 2 ^ r ∣ 2 ^ max α₁ α₂ := hcop.dvd_of_dvd_mul_left h2r
  have hr_le : r ≤ max α₁ α₂ := (Nat.pow_dvd_pow_iff_le_right (by omega : 1 < 2)).mp hpow_dvd
  rcases le_max_iff.mp hr_le with hle1 | hle2
  · left
    rw [haEq]
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hle1) γ₁
  · right
    rw [hbEq]
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 hle2) γ₂

/-- Folding `Nat.lcm` over a list of positive integers strictly smaller than `2 ^ (k + 1)` yields
a positive multiple divisible by every list element, yet NOT divisible by `2 ^ (k + 1)`. -/
theorem list_lcm_props (k : ℕ) :
    ∀ L : List ℕ, (∀ ℓ ∈ L, 1 ≤ ℓ ∧ ℓ < 2 ^ (k + 1)) →
      let g := L.foldr Nat.lcm 1
      0 < g ∧ (∀ ℓ ∈ L, ℓ ∣ g) ∧ ¬ (2 ^ (k + 1) ∣ g)
  | [], _ => by
      refine ⟨Nat.one_pos, by simp, ?_⟩
      intro hd
      have hle : 2 ^ (k + 1) ≤ 1 := Nat.le_of_dvd Nat.one_pos hd
      have hge : 2 ≤ 2 ^ (k + 1) := by
        calc 2 = 2 ^ 1 := by simp
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
  | ℓ :: L, hL => by
      have hℓ := hL ℓ (List.mem_cons_self ..)
      have htail := list_lcm_props k L (fun x hx => hL x (List.mem_cons_of_mem ℓ hx))
      dsimp only [List.foldr_cons]
      set g := L.foldr Nat.lcm 1
      refine ⟨Nat.lcm_pos (by omega) htail.1, ?_, ?_⟩
      · intro x hx
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hx'
        · exact Nat.dvd_lcm_left x g
        · exact dvd_trans (htail.2.1 x hx') (Nat.dvd_lcm_right ℓ g)
      · intro hdvd
        rcases pow_two_dvd_lcm_iff (by omega) htail.1 hdvd with h1 | h2
        · have hle := Nat.le_of_dvd (by omega) h1
          omega
        · exact htail.2.2 h2

/-- **Theorem 4.1 (`EvenOdd(k)` `2NFA` Lower Bound):** for every `k ≥ 1`, any `2NFA` solving
`EvenOdd(k)` requires at least `2 ^ (k + 1)` states. Explicitly handles both the `r = 0`
U-turn-only branch (accepting `a^{3 · 2^k}`) and the traversal `lcm` pumping branch. -/
theorem thm41_evenOdd_2nfa_lower_bound {Q : Type} [Fintype Q]
    (M : TwoWayNFA Q Unit) {k : ℕ} (hk : 1 ≤ k)
    (hsol : SolvesPromise M.accepts (evenOddPromise k)) :
    2 ^ (k + 1) ≤ Fintype.card Q := by
  have _ : 0 < k := hk
  by_contra hlt
  have hcard : Fintype.card Q < 2 ^ (k + 1) := by omega
  have hyes : List.replicate (2 ^ (k + 1)) () ∈ (evenOddPromise k).yes := by
    rw [mem_evenOdd_yes_iff]; simp
  have hacc := hsol.1 _ hyes
  obtain ⟨L, hL, hpump⟩ :=
    unary_2nfa_pump M (m := 2 ^ (k + 1)) (bound := 2 ^ (k + 1)) hcard (by omega) hacc
  cases L with
  | nil =>
      -- Explicit `r = 0` U-turn-only branch: directly pump by Δ = 2^k to accept a^{3 · 2^k}.
      have hacc3 := hpump (2 ^ k) (by simp)
      have hno3 : List.replicate (2 ^ (k + 1) + 2 ^ k) () ∈ (evenOddPromise k).no := by
        refine ⟨3, ⟨1, by ring⟩, ?_⟩
        rw [List.length_replicate, pow_succ]; ring
      exact hsol.2 _ hno3 hacc3
  | cons ℓ₀ L' =>
      let L := ℓ₀ :: L'
      have hprops := list_lcm_props k L hL
      set g := L.foldr Nat.lcm 1
      obtain ⟨γ, α, hodd, hgEq⟩ := twoAdicDecomp g hprops.1
      have hα_le : α ≤ k := by
        by_contra hgt
        have hdvd : 2 ^ (k + 1) ∣ g := by
          rw [hgEq]
          exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 (by omega)) γ
        exact hprops.2.2 hdvd
      let Δ := g * 2 ^ (k - α)
      have hΔ_dvd : ∀ ℓ ∈ L, ℓ ∣ Δ := fun ℓ hℓ => dvd_mul_of_dvd_left (hprops.2.1 ℓ hℓ) _
      have haccΔ := hpump Δ hΔ_dvd
      have hΔ_eq : Δ = γ * 2 ^ k := by
        dsimp only [Δ]
        rw [hgEq, mul_assoc, ← pow_add, Nat.add_sub_of_le hα_le]
      have hnoΔ : List.replicate (2 ^ (k + 1) + Δ) () ∈ (evenOddPromise k).no := by
        refine ⟨2 + γ, ?_, ?_⟩
        · obtain ⟨r, hr⟩ := hodd
          exact ⟨r + 1, by omega⟩
        · rw [List.length_replicate, hΔ_eq, pow_succ]; ring
      exact hsol.2 _ hnoΔ haccΔ

/-! ## Section 3: Lemma 4.2 — Realtime `(7k + 2)`-State `rtAFA` for `EvenOdd(k)` (`k ≥ 1`) -/

/-- Pure-`ℕ` binary carry characterization of `(n + 1).testBit i = x`. -/
theorem testBit_succ_iff :
    ∀ (i n : ℕ) (x : Bool),
      (n + 1).testBit i = x ↔
        ((n.testBit i = x ∧ ∃ j < i, n.testBit j = false) ∨
         (n.testBit i = !x ∧ ∀ j < i, n.testBit j = true))
  | 0, n, x => by
      simp only [Nat.not_lt_zero, false_and, exists_false, IsEmpty.forall_iff]
      by_cases h : n % 2 = 1
      · have h' : (n + 1) % 2 = 0 := by omega
        cases x <;> simp [Nat.testBit_zero, h, h']
      · have h0 : n % 2 = 0 := by omega
        have h' : (n + 1) % 2 = 1 := by omega
        cases x <;> simp [Nat.testBit_zero, h0, h']
  | i + 1, n, x => by
      rw [Nat.testBit_succ, Nat.testBit_succ]
      by_cases hodd : n % 2 = 1
      · have h0 : n.testBit 0 = true := by simp [Nat.testBit_zero, hodd]
        have hdiv' : (n + 1) / 2 = n / 2 + 1 := by omega
        rw [hdiv', testBit_succ_iff i (n / 2) x]
        constructor
        · rintro (⟨hbit, j, hj, hj0⟩ | ⟨hbit, hall⟩)
          · left
            refine ⟨hbit, j + 1, Nat.succ_lt_succ hj, ?_⟩
            rwa [Nat.testBit_succ]
          · right
            refine ⟨hbit, fun j hj => ?_⟩
            cases j with
            | zero => exact h0
            | succ j' => rw [Nat.testBit_succ]; exact hall j' (Nat.lt_of_succ_lt_succ hj)
        · rintro (⟨hbit, j, hj, hj0⟩ | ⟨hbit, hall⟩)
          · left
            cases j with
            | zero => rw [h0] at hj0; cases hj0
            | succ j' =>
                rw [Nat.testBit_succ] at hj0
                exact ⟨hbit, j', Nat.lt_of_succ_lt_succ hj, hj0⟩
          · right
            exact ⟨hbit, fun j hj => by
              have := hall (j + 1) (Nat.succ_lt_succ hj)
              rwa [Nat.testBit_succ] at this⟩
      · have h0 : n.testBit 0 = false := by
          have : n % 2 = 0 := by omega
          simp [Nat.testBit_zero, this]
        have hdiv' : (n + 1) / 2 = n / 2 := by omega
        rw [hdiv']
        constructor
        · intro hbit
          left
          exact ⟨hbit, 0, Nat.succ_pos i, h0⟩
        · rintro (⟨hbit, _⟩ | ⟨_, hall⟩)
          · exact hbit
          · have := hall 0 (Nat.succ_pos i); rw [h0] at this; cases this

/-- Divisibility by `2^m` is equivalent to all lowest `m` bits being `false`. -/
theorem dvd_pow_two_iff_testBit :
    ∀ (m n : ℕ), 2 ^ m ∣ n ↔ ∀ i < m, n.testBit i = false
  | 0, n => by simp
  | m + 1, n => by
      constructor
      · intro hdvd i hi
        have h2 : 2 ∣ n := dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero m)) hdvd
        have hmod : n % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2
        have hdiv_dvd : 2 ^ m ∣ n / 2 := by
          obtain ⟨q, hq⟩ := hdvd
          refine ⟨q, ?_⟩
          rw [hq, pow_succ', mul_assoc, Nat.mul_div_cancel_left _ (by omega)]
        cases i with
        | zero => simp [Nat.testBit_zero, hmod]
        | succ i' =>
            rw [Nat.testBit_succ]
            exact (dvd_pow_two_iff_testBit m (n / 2)).mp hdiv_dvd i' (Nat.lt_of_succ_lt_succ hi)
      · intro hall
        have h0 : n.testBit 0 = false := hall 0 (Nat.succ_pos m)
        have hmod : n % 2 = 0 := by
          simp only [Nat.testBit_zero, decide_eq_false_iff_not] at h0; omega
        have hdiv : 2 ^ m ∣ n / 2 :=
          (dvd_pow_two_iff_testBit m (n / 2)).mpr fun i hi => by
            have := hall (i + 1) (Nat.succ_lt_succ hi)
            rwa [Nat.testBit_succ] at this
        obtain ⟨q, hq⟩ := hdiv
        refine ⟨q, ?_⟩
        have hn : n = 2 * (n / 2) := by omega
        rw [hn, hq, pow_succ]; ring

/-- `2^m ∣ (n + 1)` holds iff all lowest `m` bits of `n` are `true`. -/
theorem dvd_pow_two_succ_iff_testBit (m n : ℕ) :
    2 ^ m ∣ n + 1 ↔ ∀ i < m, n.testBit i = true := by
  rw [dvd_pow_two_iff_testBit]
  constructor
  · intro hall
    have hind : ∀ j ≤ m, ∀ i < j, n.testBit i = true := by
      intro j
      induction j with
      | zero => intro _ _ hi; omega
      | succ j ih =>
          intro hj i hi
          by_cases hij : i < j
          · exact ih (by omega) i hij
          · have hEq : i = j := by omega
            subst hEq
            have h0 := hall i (by omega)
            have hprev := ih (by omega)
            rcases (testBit_succ_iff i n false).mp h0 with ⟨_, r, hr, hr0⟩ | ⟨hbit, _⟩
            · have := hprev r hr; rw [hr0] at this; cases this
            · simpa using hbit
    exact hind m (le_refl m)
  · intro hall i hi
    exact (testBit_succ_iff i n false).mpr (Or.inr ⟨by simp [hall i hi], fun j hj => hall j (by omega)⟩)

/-- Explicit `(7k + 2)`-state type for the realtime `rtAFA` solving `EvenOdd(k)` (`Lemma 4.2`). -/
inductive RtEvenOddState (k : ℕ) where
  -- Bit-tracking existential state `i_x` (`i ∈ 0..k`, `x ∈ {false, true}`).
  | bit (i : Fin (k + 1)) (x : Bool)
  -- Auxiliary universal state `(i+1)_{x, ∀1}` (`i ∈ 0..k-1`, `x ∈ {false, true}`).
  | allOnes (i : Fin k) (x : Bool)
  -- Auxiliary universal state `(i+1)_{x, ∃0}` (`i ∈ 0..k-1`, `x ∈ {false, true}`).
  | existsZero (i : Fin k) (x : Bool)
  -- Auxiliary existential state `(i+2)_{∃0}` (`i ∈ 0..k-2`).
  | anyZero (i : Fin (k - 1))
  -- Initial universal accepting state `s_I`.
  | init
  deriving DecidableEq

/-- Explicit equivalence witnessing finiteness and exact cardinality `7k + 2` (`k ≥ 1`) of
`RtEvenOddState k`. -/
def rtEvenOddStateEquiv (k : ℕ) :
    RtEvenOddState k ≃
      (Fin (k + 1) × Bool) ⊕ (Fin k × Bool) ⊕ (Fin k × Bool) ⊕ Fin (k - 1) ⊕ Unit where
  toFun
    | .bit i x => Sum.inl (i, x)
    | .allOnes i x => Sum.inr (Sum.inl (i, x))
    | .existsZero i x => Sum.inr (Sum.inr (Sum.inl (i, x)))
    | .anyZero i => Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))
    | .init => Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))
  invFun
    | Sum.inl (i, x) => .bit i x
    | Sum.inr (Sum.inl (i, x)) => .allOnes i x
    | Sum.inr (Sum.inr (Sum.inl (i, x))) => .existsZero i x
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => .anyZero i
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))) => .init
  left_inv s := by cases s <;> rfl
  right_inv s := by
    rcases s with ⟨i, x⟩ | ⟨i, x⟩ | ⟨i, x⟩ | i | ⟨⟩ <;> rfl

/-- `Fintype` instance on `RtEvenOddState k`. -/
instance (k : ℕ) : Fintype (RtEvenOddState k) :=
  Fintype.ofEquiv _ (rtEvenOddStateEquiv k).symm

/-- Exact state count of `RtEvenOddState k`: `7 * k + 2` for every `k ≥ 1`. -/
theorem rtEvenOddState_card {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (RtEvenOddState k) = 7 * k + 2 := by
  rw [Fintype.card_congr (rtEvenOddStateEquiv k)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    Fintype.card_unit]
  omega

/-- Explicit `(7k + 2)`-state realtime alternating finite automaton recognizing
`EvenOdd_yes(k)` (`Lemma 4.2`, `k ≥ 1`, at most `2` consecutive `ε`-steps). -/
def rtEvenOddAFA (k : ℕ) (hk : 1 ≤ k) : RtAFA (RtEvenOddState k) Unit where
  start := .init
  isUniv
    | .bit _ _ => false
    | .anyZero _ => false
    | .allOnes _ _ => true
    | .existsZero _ _ => true
    | .init => true
  stepSym s _ s' := match s with
    | .init => decide (s' = .allOnes ⟨k - 1, by omega⟩ true)
    | .bit ⟨0, _⟩ x => decide (s' = .bit ⟨0, by omega⟩ (!x))
    | .bit ⟨i + 1, hi⟩ x =>
        decide (s' = .existsZero ⟨i, by omega⟩ x ∨ s' = .allOnes ⟨i, by omega⟩ (!x))
    | _ => false
  stepEps s s' := match s with
    | .allOnes i x =>
        match s' with
        | .bit j y =>
            decide ((j.val = i.val + 1 ∧ y = x) ∨ (j.val ≤ i.val ∧ y = true))
        | _ => false
    | .existsZero ⟨0, _⟩ x =>
        decide (s' = .bit ⟨1, by omega⟩ x ∨ s' = .bit ⟨0, by omega⟩ false)
    | .existsZero ⟨i + 1, hi⟩ x =>
        decide (s' = .bit ⟨i + 2, by omega⟩ x ∨ s' = .anyZero ⟨i, by omega⟩)
    | .anyZero i =>
        match s' with
        | .bit j y => decide (j.val ≤ i.val + 1 ∧ y = false)
        | _ => false
    | _ => false
  accept
    | .init => true
    | .bit _ false => true
    | _ => false
  epsBound := 2
  epsRank
    | .bit _ _ => 0
    | .init => 0
    | .anyZero _ => 1
    | .allOnes _ _ => 2
    | .existsZero _ _ => 2
  epsRank_le s := by cases s <;> dsimp <;> omega
  epsRank_lt s s' h := by
    cases s with
    | bit _ _ => simp at h
    | init => simp at h
    | allOnes i x =>
        cases s' <;> simp at h ⊢
    | existsZero i x =>
        cases i with
        | mk iv hi =>
            cases iv with
            | zero =>
                simp only [decide_eq_true_eq] at h
                rcases h with rfl | rfl <;> dsimp <;> omega
            | succ iv' =>
                simp only [decide_eq_true_eq] at h
                rcases h with rfl | rfl <;> dsimp <;> omega
    | anyZero i =>
        cases s' <;> simp at h ⊢
  eps_iff_rank_pos s := by
    cases s with
    | bit _ _ => simp
    | init => simp
    | allOnes i x =>
        refine ⟨fun _ => by dsimp; omega, fun _ => ⟨.bit ⟨i.val + 1, by omega⟩ x, by simp⟩⟩
    | existsZero i x =>
        cases i with
        | mk iv hi =>
            cases iv with
            | zero => refine ⟨fun _ => by dsimp; omega, fun _ => ⟨.bit ⟨0, by omega⟩ false, by simp⟩⟩
            | succ iv' => refine ⟨fun _ => by dsimp; omega, fun _ => ⟨.anyZero ⟨iv', by omega⟩, by simp⟩⟩
    | anyZero i =>
        refine ⟨fun _ => by dsimp; omega, fun _ => ⟨.bit ⟨0, by omega⟩ false, by simp⟩⟩

/-- Key Claim of `Lemma 4.2`: starting from `bit i x` on `a^ℓ`, `rtEvenOddAFA k hk` wins iff
the `i`-th bit of `ℓ` equals `x`. -/
theorem rtEvenOddAFA_bit_claim (k : ℕ) (hk : 1 ≤ k) :
    ∀ (ℓ : ℕ) (i : Fin (k + 1)) (x : Bool),
      (rtEvenOddAFA k hk).winsFrom (.bit i x) (List.replicate ℓ ()) ↔ ℓ.testBit i.val = x
  | 0, i, x => by
      rw [List.replicate_zero, RtAFA.winsFrom_rank0_nil _ rfl]
      cases x <;> simp [rtEvenOddAFA]
  | ℓ + 1, ⟨0, h0⟩, x => by
      rw [List.replicate_succ, RtAFA.winsFrom_rank0_exist_cons _ rfl rfl]
      have hst : ∀ s', (rtEvenOddAFA k hk).stepSym (.bit ⟨0, h0⟩ x) () s' = true ↔
          s' = .bit ⟨0, h0⟩ (!x) := fun s' => by
        dsimp only [rtEvenOddAFA]
        exact decide_eq_true_iff
      simp only [hst, exists_eq_left]
      rw [rtEvenOddAFA_bit_claim k hk ℓ ⟨0, h0⟩ (!x), testBit_succ_iff 0 ℓ x]
      simp
  | ℓ + 1, ⟨i + 1, hi⟩, x => by
      have hstep_allOnes : ∀ (x' : Bool),
          (rtEvenOddAFA k hk).winsFrom (.allOnes ⟨i, by omega⟩ x') (List.replicate ℓ ()) ↔
            (ℓ.testBit (i + 1) = x' ∧ ∀ j < i + 1, ℓ.testBit j = true) := by
        intro x'
        rw [RtAFA.winsFrom_eps_univ _ (by dsimp [rtEvenOddAFA]; omega) rfl]
        constructor
        · intro hall
          refine ⟨?_, fun j hj => ?_⟩
          · have h1 := hall (.bit ⟨i + 1, hi⟩ x') (by simp [rtEvenOddAFA])
            exact (rtEvenOddAFA_bit_claim k hk ℓ ⟨i + 1, hi⟩ x').mp h1
          · have h1 := hall (.bit ⟨j, by omega⟩ true) (by simp [rtEvenOddAFA]; omega)
            exact (rtEvenOddAFA_bit_claim k hk ℓ ⟨j, by omega⟩ true).mp h1
        · rintro ⟨hbit, hall⟩ s' hs'
          cases s' with
          | bit j y =>
              simp only [rtEvenOddAFA, decide_eq_true_eq] at hs'
              rw [rtEvenOddAFA_bit_claim k hk ℓ j y]
              rcases hs' with ⟨hj, rfl⟩ | ⟨hj, rfl⟩
              · rw [hj]; exact hbit
              · exact hall j.val (by omega)
          | allOnes _ _ => simp [rtEvenOddAFA] at hs'
          | existsZero _ _ => simp [rtEvenOddAFA] at hs'
          | anyZero _ => simp [rtEvenOddAFA] at hs'
          | init => simp [rtEvenOddAFA] at hs'
      have hstep_existsZero :
          (rtEvenOddAFA k hk).winsFrom (.existsZero ⟨i, by omega⟩ x) (List.replicate ℓ ()) ↔
            (ℓ.testBit (i + 1) = x ∧ ∃ j < i + 1, ℓ.testBit j = false) := by
        rw [RtAFA.winsFrom_eps_univ _ (by dsimp [rtEvenOddAFA]; omega) rfl]
        cases i with
        | zero =>
            constructor
            · intro hall
              have h1 := (rtEvenOddAFA_bit_claim k hk ℓ ⟨1, hi⟩ x).mp
                (hall (.bit ⟨1, hi⟩ x) (by simp [rtEvenOddAFA]))
              have h0 := (rtEvenOddAFA_bit_claim k hk ℓ ⟨0, by omega⟩ false).mp
                (hall (.bit ⟨0, by omega⟩ false) (by simp [rtEvenOddAFA]))
              exact ⟨h1, 0, Nat.zero_lt_one, h0⟩
            · rintro ⟨h1, j, hj, hj0⟩ s' hs'
              simp only [rtEvenOddAFA, decide_eq_true_eq] at hs'
              rcases hs' with rfl | rfl
              · exact (rtEvenOddAFA_bit_claim k hk ℓ ⟨1, hi⟩ x).mpr h1
              · have hj' : j = 0 := by omega
                subst hj'
                exact (rtEvenOddAFA_bit_claim k hk ℓ ⟨0, by omega⟩ false).mpr hj0
        | succ i' =>
            have hany :
                (rtEvenOddAFA k hk).winsFrom (.anyZero ⟨i', by omega⟩) (List.replicate ℓ ()) ↔
                  ∃ j < i' + 2, ℓ.testBit j = false := by
              rw [RtAFA.winsFrom_eps_exist _ (by dsimp [rtEvenOddAFA]; omega) rfl]
              constructor
              · rintro ⟨s', hs', hw⟩
                cases s' with
                | bit j y =>
                    simp only [rtEvenOddAFA, decide_eq_true_eq] at hs'
                    obtain ⟨hj, rfl⟩ := hs'
                    exact ⟨j.val, by omega, (rtEvenOddAFA_bit_claim k hk ℓ j false).mp hw⟩
                | allOnes _ _ => simp [rtEvenOddAFA] at hs'
                | existsZero _ _ => simp [rtEvenOddAFA] at hs'
                | anyZero _ => simp [rtEvenOddAFA] at hs'
                | init => simp [rtEvenOddAFA] at hs'
              · rintro ⟨j, hj, hj0⟩
                refine ⟨.bit ⟨j, by omega⟩ false, by simp [rtEvenOddAFA]; omega, ?_⟩
                exact (rtEvenOddAFA_bit_claim k hk ℓ ⟨j, by omega⟩ false).mpr hj0
            constructor
            · intro hall
              have h1 := (rtEvenOddAFA_bit_claim k hk ℓ ⟨i' + 2, hi⟩ x).mp
                (hall (.bit ⟨i' + 2, hi⟩ x) (by simp [rtEvenOddAFA]))
              have h2 := hany.mp (hall (.anyZero ⟨i', by omega⟩) (by simp [rtEvenOddAFA]))
              exact ⟨h1, h2⟩
            · rintro ⟨h1, h2⟩ s' hs'
              simp only [rtEvenOddAFA, decide_eq_true_eq] at hs'
              rcases hs' with rfl | rfl
              · exact (rtEvenOddAFA_bit_claim k hk ℓ ⟨i' + 2, hi⟩ x).mpr h1
              · exact hany.mpr h2
      rw [List.replicate_succ, RtAFA.winsFrom_rank0_exist_cons _ rfl rfl]
      simp only [rtEvenOddAFA, decide_eq_true_eq]
      constructor
      · rintro ⟨s', rfl | rfl, hw⟩
        · exact (testBit_succ_iff (i + 1) ℓ x).mpr (Or.inl (hstep_existsZero.mp hw))
        · exact (testBit_succ_iff (i + 1) ℓ x).mpr (Or.inr ((hstep_allOnes (!x)).mp hw))
      · intro hbit
        rcases (testBit_succ_iff (i + 1) ℓ x).mp hbit with h1 | h2
        · exact ⟨.existsZero ⟨i, by omega⟩ x, Or.inl rfl, hstep_existsZero.mpr h1⟩
        · exact ⟨.allOnes ⟨i, by omega⟩ (!x), Or.inr rfl, (hstep_allOnes (!x)).mpr h2⟩

/-- **Lemma 4.2 (`(7k + 2)`-State `rtAFA` for `EvenOdd(k)`):** for every `k ≥ 1`,
`rtEvenOddAFA k hk` has `7 * k + 2` states, recognizes `(evenOddPromise k).yes`, and solves
`evenOddPromise k`. -/
theorem lem42_rtEvenOdd_solves {k : ℕ} (hk : 1 ≤ k) :
    (∀ w, (rtEvenOddAFA k hk).accepts w ↔ 2 ^ (k + 1) ∣ w.length) ∧
      SolvesPromise (rtEvenOddAFA k hk).accepts (evenOddPromise k) ∧
      Fintype.card (RtEvenOddState k) = 7 * k + 2 := by
  have hiff : ∀ w, (rtEvenOddAFA k hk).accepts w ↔ 2 ^ (k + 1) ∣ w.length := by
    intro w
    have hw_rep : w = List.replicate w.length () := by
      induction w with
      | nil => rfl
      | cons u ws ih => cases u; simp only [List.length_cons, List.replicate_succ]; exact congrArg _ ih
    rw [hw_rep]
    cases hn : w.length with
    | zero =>
        unfold RtAFA.accepts
        dsimp only [rtEvenOddAFA]
        rw [List.replicate_zero, RtAFA.winsFrom_rank0_nil _ rfl]
        simp
    | succ ℓ =>
        unfold RtAFA.accepts
        rw [List.replicate_succ, RtAFA.winsFrom_rank0_univ_cons _ rfl rfl]
        have hstep : ∀ s', (rtEvenOddAFA k hk).stepSym (rtEvenOddAFA k hk).start () s' = true ↔
            s' = .allOnes ⟨k - 1, by omega⟩ true := fun s' => by simp [rtEvenOddAFA]
        simp only [hstep, exists_eq, true_and, forall_eq]
        rw [RtAFA.winsFrom_eps_univ _ (by dsimp [rtEvenOddAFA]; omega) rfl]
        simp only [List.length_cons, List.length_replicate]
        rw [dvd_pow_two_succ_iff_testBit]
        constructor
        · intro hall i hi
          have h1 := hall (.bit ⟨i, hi⟩ true) (by
            simp only [rtEvenOddAFA, decide_eq_true_eq]
            by_cases hik : i = k
            · left; exact ⟨by omega, trivial⟩
            · right; exact ⟨by omega, trivial⟩)
          exact (rtEvenOddAFA_bit_claim k hk ℓ ⟨i, hi⟩ true).mp h1
        · intro hall s' hs'
          cases s' with
          | bit j y =>
              simp only [rtEvenOddAFA, decide_eq_true_eq] at hs'
              rw [rtEvenOddAFA_bit_claim k hk ℓ j y]
              rcases hs' with ⟨hj, rfl⟩ | ⟨hj, rfl⟩
              · exact hall j.val j.isLt
              · exact hall j.val j.isLt
          | allOnes _ _ => simp [rtEvenOddAFA] at hs'
          | existsZero _ _ => simp [rtEvenOddAFA] at hs'
          | anyZero _ => simp [rtEvenOddAFA] at hs'
          | init => simp [rtEvenOddAFA] at hs'
  refine ⟨hiff, ⟨fun w hw => (hiff w).mpr ((mem_evenOdd_yes_iff k w).mp hw), ?_⟩,
    rtEvenOddState_card hk⟩
  rintro w hw hacc
  exact (evenOddPromise k).disjoint w ((mem_evenOdd_yes_iff k w).mpr ((hiff w).mp hacc)) hw

/-! ## Section 4: Theorem 4.3 (`(11k - 14)`-State `1AFA`) and Corollary 4.5 -/

/-- Explicit `(11k + 8)`-state type for the `ε`-free `1AFA` recognizing `EvenOdd_yes(k + 2)`
(`Theorem 4.3`: setting `k' = k + 2 ≥ 3` yields `11k' - 14` states). -/
inductive OneWayEvenOddState (k : ℕ) where
  -- Original `rtAFA` states (`7k + 2`).
  | orig (s : RtEvenOddState k)
  -- 1-step delay states `i'_x` (`2(k + 1)`).
  | delay1 (i : Fin (k + 1)) (x : Bool)
  -- 2-step delay states `i''_x` (`2(k + 1)`).
  | delay2 (i : Fin (k + 1)) (x : Bool)
  -- 3-step delay states `0'''_x` (`2`).
  | delay3Zero (x : Bool)
  deriving DecidableEq

/-- Equivalence computing the exact cardinality `11k + 8` of `OneWayEvenOddState k`. -/
def oneWayEvenOddStateEquiv (k : ℕ) :
    OneWayEvenOddState k ≃
      RtEvenOddState k ⊕ (Fin (k + 1) × Bool) ⊕ (Fin (k + 1) × Bool) ⊕ Bool where
  toFun
    | .orig s => Sum.inl s
    | .delay1 i x => Sum.inr (Sum.inl (i, x))
    | .delay2 i x => Sum.inr (Sum.inr (Sum.inl (i, x)))
    | .delay3Zero x => Sum.inr (Sum.inr (Sum.inr x))
  invFun
    | Sum.inl s => .orig s
    | Sum.inr (Sum.inl (i, x)) => .delay1 i x
    | Sum.inr (Sum.inr (Sum.inl (i, x))) => .delay2 i x
    | Sum.inr (Sum.inr (Sum.inr x)) => .delay3Zero x
  left_inv s := by cases s <;> rfl
  right_inv s := by rcases s with s | ⟨i, x⟩ | ⟨i, x⟩ | x <;> rfl

/-- `Fintype` instance on `OneWayEvenOddState k`. -/
instance (k : ℕ) : Fintype (OneWayEvenOddState k) :=
  Fintype.ofEquiv _ (oneWayEvenOddStateEquiv k).symm

/-- Exact state count of `OneWayEvenOddState k`: `11 * k + 8` for `k ≥ 1`. -/
theorem oneWayEvenOddState_card {k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (OneWayEvenOddState k) = 11 * k + 8 := by
  rw [Fintype.card_congr (oneWayEvenOddStateEquiv k)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    rtEvenOddState_card hk]
  omega

/-- Explicit `ε`-free `1AFA` (`A''` in `Theorem 4.3`) recognizing `EvenOdd_yes(k + 2)` in
`11k + 8 = 11(k + 2) - 14` states (`k ≥ 1`). Every transition path from `orig (.init)` or
`orig (.bit _ _)` back to `orig (.bit _ _)` consumes exactly `4` symbols `a`. -/
def oneWayEvenOddAFA (k : ℕ) (hk : 1 ≤ k) : OneWayAFA (OneWayEvenOddState k) Unit where
  start := .orig .init
  isUniv
    | .orig s => (rtEvenOddAFA k hk).isUniv s
    | .delay1 _ _ => false
    | .delay2 _ _ => false
    | .delay3Zero _ => false
  step s _ s' := match s with
    | .orig .init => decide (s' = .orig (.allOnes ⟨k - 1, by omega⟩ true))
    | .orig (.bit ⟨0, _⟩ x) => decide (s' = .delay3Zero (!x))
    | .orig (.bit ⟨i + 1, hi⟩ x) =>
        decide (s' = .orig (.existsZero ⟨i, by omega⟩ x) ∨ s' = .orig (.allOnes ⟨i, by omega⟩ (!x)))
    | .orig (.allOnes i x) =>
        match s' with
        | .delay2 j y => decide ((j.val = i.val + 1 ∧ y = x) ∨ (j.val ≤ i.val ∧ y = true))
        | _ => false
    | .orig (.existsZero ⟨0, _⟩ x) =>
        decide (s' = .delay2 ⟨1, by omega⟩ x ∨ s' = .delay2 ⟨0, by omega⟩ false)
    | .orig (.existsZero ⟨i + 1, hi⟩ x) =>
        decide (s' = .delay2 ⟨i + 2, by omega⟩ x ∨ s' = .orig (.anyZero ⟨i, by omega⟩))
    | .orig (.anyZero i) =>
        match s' with
        | .delay1 j y => decide (j.val ≤ i.val + 1 ∧ y = false)
        | _ => false
    | .delay3Zero x => decide (s' = .delay2 ⟨0, by omega⟩ x)
    | .delay2 i x => decide (s' = .delay1 i x)
    | .delay1 i x => decide (s' = .orig (.bit i x))
  accept
    | .orig .init => true
    | .orig (.bit _ false) => true
    | _ => false

/-- Existential step unfolding for `OneWayAFA.winsFrom` that preserves the automaton name. -/
private theorem oneWay_wins_exist {Q α : Type} (M : OneWayAFA Q α) {q : Q}
    (h : M.isUniv q = false) (a : α) (w : List α) :
    M.winsFrom q (a :: w) ↔ ∃ q', M.step q a q' = true ∧ M.winsFrom q' w := by
  simp [OneWayAFA.winsFrom, h]

/-- Universal step unfolding for `OneWayAFA.winsFrom` that preserves the automaton name. -/
private theorem oneWay_wins_univ {Q α : Type} (M : OneWayAFA Q α) {q : Q}
    (h : M.isUniv q = true) (a : α) (w : List α) :
    M.winsFrom q (a :: w) ↔
      (∃ q', M.step q a q' = true) ∧ ∀ q', M.step q a q' = true → M.winsFrom q' w := by
  simp [OneWayAFA.winsFrom, h]

/-- Delay-chain helper: `delay1 i x` wins on `a^(n + 1)` iff `orig (bit i x)` wins on `a^n`
(and never wins on `[]`). -/
theorem oneWayEvenOddAFA_delay1 (k : ℕ) (hk : 1 ≤ k) (i : Fin (k + 1)) (x : Bool) (n : ℕ) :
    (oneWayEvenOddAFA k hk).winsFrom (.delay1 i x) (List.replicate (n + 1) ()) ↔
      (oneWayEvenOddAFA k hk).winsFrom (.orig (.bit i x)) (List.replicate n ()) := by
  rw [List.replicate_succ, oneWay_wins_exist _ rfl]
  simp [oneWayEvenOddAFA]

/-- Delay-chain helper: `delay2 i x` wins on `a^(n + 2)` iff `orig (bit i x)` wins on `a^n`. -/
theorem oneWayEvenOddAFA_delay2 (k : ℕ) (hk : 1 ≤ k) (i : Fin (k + 1)) (x : Bool) (n : ℕ) :
    (oneWayEvenOddAFA k hk).winsFrom (.delay2 i x) (List.replicate (n + 2) ()) ↔
      (oneWayEvenOddAFA k hk).winsFrom (.orig (.bit i x)) (List.replicate n ()) := by
  rw [List.replicate_succ, oneWay_wins_exist _ rfl]
  simp only [oneWayEvenOddAFA, decide_eq_true_eq, exists_eq_left]
  exact oneWayEvenOddAFA_delay1 k hk i x n

/-- Step unfolding helper for bit `0` in `oneWayEvenOddAFA` (avoids `Fin` zero normalization). -/
private theorem oneWay_step_bit0 (k : ℕ) (hk : 1 ≤ k) (h0 : 0 < k + 1) (x : Bool)
    (s' : OneWayEvenOddState k) :
    (oneWayEvenOddAFA k hk).step (.orig (.bit ⟨0, h0⟩ x)) () s' = true ↔
      s' = .delay3Zero (!x) := by
  dsimp only [oneWayEvenOddAFA]
  exact decide_eq_true_iff

/-- Main 4-step invariant for `oneWayEvenOddAFA k hk`: `orig (.bit i x)` wins on `a^n` iff
`4 ∣ n` and `(n / 4).testBit i.val = x`. -/
theorem oneWayEvenOddAFA_bit_claim (k : ℕ) (hk : 1 ≤ k) :
    ∀ (n : ℕ) (i : Fin (k + 1)) (x : Bool),
      (oneWayEvenOddAFA k hk).winsFrom (.orig (.bit i x)) (List.replicate n ()) ↔
        (n % 4 = 0 ∧ (n / 4).testBit i.val = x) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro i x
      match n with
      | 0 =>
          cases x <;> simp [oneWayEvenOddAFA]
      | 1 =>
          simp only [show (1 : ℕ) % 4 ≠ 0 by decide, false_and, iff_false]
          cases i with
          | mk iv hi =>
              cases iv with
              | zero =>
                  rw [List.replicate_succ, oneWay_wins_exist _ rfl]
                  simp only [oneWay_step_bit0, exists_eq_left]
                  simp [oneWayEvenOddAFA]
              | succ iv' =>
                  rw [List.replicate_succ, oneWay_wins_exist _ rfl]
                  simp [oneWayEvenOddAFA]
      | 2 =>
          simp only [show (2 : ℕ) % 4 ≠ 0 by decide, false_and, iff_false]
          cases i with
          | mk iv hi =>
              cases iv with
              | zero =>
                  rw [List.replicate_succ, oneWay_wins_exist _ rfl]
                  simp only [oneWay_step_bit0, exists_eq_left]
                  rw [List.replicate_succ, oneWay_wins_exist _ rfl]
                  have h3 : ∀ s', (oneWayEvenOddAFA k hk).step (.delay3Zero (!x)) () s' = true ↔
                      s' = .delay2 ⟨0, by omega⟩ (!x) := fun s' => by
                    dsimp only [oneWayEvenOddAFA]; exact decide_eq_true_iff
                  simp only [h3, exists_eq_left]
                  simp [oneWayEvenOddAFA]
              | succ iv' =>
                  rw [List.replicate_succ, oneWay_wins_exist _ rfl]
                  rintro ⟨s', hs', hw⟩
                  simp only [oneWayEvenOddAFA, decide_eq_true_eq] at hs'
                  rcases hs' with rfl | rfl
                  · rw [List.replicate_succ, oneWay_wins_univ _ rfl] at hw
                    cases iv' with
                    | zero =>
                        have hbad := hw.2 (.delay2 ⟨0, by omega⟩ false) (by simp [oneWayEvenOddAFA])
                        simp [oneWayEvenOddAFA] at hbad
                    | succ iv'' =>
                        have hbad := hw.2 (.delay2 ⟨iv'' + 2, hi⟩ x) (by simp [oneWayEvenOddAFA])
                        simp [oneWayEvenOddAFA] at hbad
                  · rw [List.replicate_succ, oneWay_wins_univ _ rfl] at hw
                    have hbad := hw.2 (.delay2 ⟨iv' + 1, hi⟩ (!x)) (by simp [oneWayEvenOddAFA])
                    simp [oneWayEvenOddAFA] at hbad
      | 3 =>
          simp only [show (3 : ℕ) % 4 ≠ 0 by decide, false_and, iff_false]
          cases i with
          | mk iv hi =>
              cases iv with
              | zero =>
                  rw [List.replicate_succ, oneWay_wins_exist _ rfl]
                  simp only [oneWay_step_bit0, exists_eq_left]
                  rw [List.replicate_succ, oneWay_wins_exist _ rfl]
                  have h3 : ∀ s', (oneWayEvenOddAFA k hk).step (.delay3Zero (!x)) () s' = true ↔
                      s' = .delay2 ⟨0, by omega⟩ (!x) := fun s' => by
                    dsimp only [oneWayEvenOddAFA]; exact decide_eq_true_iff
                  simp only [h3, exists_eq_left]
                  rw [List.replicate_succ, oneWay_wins_exist _ rfl]
                  simp [oneWayEvenOddAFA]
              | succ iv' =>
                  rw [List.replicate_succ, oneWay_wins_exist _ rfl]
                  rintro ⟨s', hs', hw⟩
                  simp only [oneWayEvenOddAFA, decide_eq_true_eq] at hs'
                  rcases hs' with rfl | rfl
                  · rw [List.replicate_succ, oneWay_wins_univ _ rfl] at hw
                    cases iv' with
                    | zero =>
                        have hbad := hw.2 (.delay2 ⟨0, by omega⟩ false) (by simp [oneWayEvenOddAFA])
                        rw [List.replicate_succ, oneWay_wins_exist _ rfl] at hbad
                        simp [oneWayEvenOddAFA] at hbad
                    | succ iv'' =>
                        have hbad := hw.2 (.delay2 ⟨iv'' + 2, hi⟩ x) (by simp [oneWayEvenOddAFA])
                        rw [List.replicate_succ, oneWay_wins_exist _ rfl] at hbad
                        simp [oneWayEvenOddAFA] at hbad
                  · rw [List.replicate_succ, oneWay_wins_univ _ rfl] at hw
                    have hbad := hw.2 (.delay2 ⟨iv' + 1, hi⟩ (!x)) (by simp [oneWayEvenOddAFA])
                    rw [List.replicate_succ, oneWay_wins_exist _ rfl] at hbad
                    simp [oneWayEvenOddAFA] at hbad
      | n' + 4 =>
          have hmod : (n' + 4) % 4 = n' % 4 := by omega
          have hdiv : (n' + 4) / 4 = n' / 4 + 1 := by omega
          rw [hmod, hdiv]
          cases i with
          | mk iv hi =>
              cases iv with
              | zero =>
                  have h4 : (oneWayEvenOddAFA k hk).winsFrom (.orig (.bit ⟨0, hi⟩ x))
                      (List.replicate (n' + 4) ()) ↔
                      (oneWayEvenOddAFA k hk).winsFrom (.orig (.bit ⟨0, hi⟩ (!x)))
                        (List.replicate n' ()) := by
                    rw [List.replicate_succ, oneWay_wins_exist _ rfl]
                    simp only [oneWay_step_bit0, exists_eq_left]
                    rw [List.replicate_succ, oneWay_wins_exist _ rfl]
                    have h3 : ∀ s', (oneWayEvenOddAFA k hk).step (.delay3Zero (!x)) () s' = true ↔
                        s' = .delay2 ⟨0, by omega⟩ (!x) := fun s' => by
                      dsimp only [oneWayEvenOddAFA]; exact decide_eq_true_iff
                    simp only [h3, exists_eq_left]
                    exact oneWayEvenOddAFA_delay2 k hk ⟨0, hi⟩ (!x) n'
                  rw [h4, ih n' (by omega) ⟨0, hi⟩ (!x), testBit_succ_iff 0 (n' / 4) x]
                  simp
              | succ iv' =>
                  have hallOnes_iff : ∀ (x' : Bool),
                      (oneWayEvenOddAFA k hk).winsFrom (.orig (.allOnes ⟨iv', by omega⟩ x'))
                        (List.replicate (n' + 3) ()) ↔
                        (n' % 4 = 0 ∧ (n' / 4).testBit (iv' + 1) = x' ∧
                          ∀ j < iv' + 1, (n' / 4).testBit j = true) := by
                    intro x'
                    rw [List.replicate_succ, oneWay_wins_univ _ rfl]
                    constructor
                    · rintro ⟨_, hall⟩
                      have hmain_b := (ih n' (by omega) ⟨iv' + 1, hi⟩ x').mp
                        ((oneWayEvenOddAFA_delay2 k hk ⟨iv' + 1, hi⟩ x' n').mp
                          (hall (.delay2 ⟨iv' + 1, hi⟩ x') (by simp [oneWayEvenOddAFA])))
                      refine ⟨hmain_b.1, hmain_b.2, fun j hj => ?_⟩
                      have hjb := (ih n' (by omega) ⟨j, by omega⟩ true).mp
                        ((oneWayEvenOddAFA_delay2 k hk ⟨j, by omega⟩ true n').mp
                          (hall (.delay2 ⟨j, by omega⟩ true) (by simp [oneWayEvenOddAFA]; omega)))
                      exact hjb.2
                    · rintro ⟨hm0, hbit, hall⟩
                      refine ⟨⟨.delay2 ⟨iv' + 1, hi⟩ x', by simp [oneWayEvenOddAFA]⟩, fun s' hs' => ?_⟩
                      cases s' with
                      | delay2 j y =>
                          simp only [oneWayEvenOddAFA, decide_eq_true_eq] at hs'
                          rw [oneWayEvenOddAFA_delay2 k hk j y n', ih n' (by omega) j y]
                          rcases hs' with ⟨hj, rfl⟩ | ⟨hj, rfl⟩
                          · exact ⟨hm0, by rw [hj]; exact hbit⟩
                          · exact ⟨hm0, hall j.val (by omega)⟩
                      | orig _ => simp [oneWayEvenOddAFA] at hs'
                      | delay1 _ _ => simp [oneWayEvenOddAFA] at hs'
                      | delay3Zero _ => simp [oneWayEvenOddAFA] at hs'
                  have hexistsZero_iff :
                      (oneWayEvenOddAFA k hk).winsFrom (.orig (.existsZero ⟨iv', by omega⟩ x))
                        (List.replicate (n' + 3) ()) ↔
                        (n' % 4 = 0 ∧ (n' / 4).testBit (iv' + 1) = x ∧
                          ∃ j < iv' + 1, (n' / 4).testBit j = false) := by
                    rw [List.replicate_succ, oneWay_wins_univ _ rfl]
                    cases iv' with
                    | zero =>
                        constructor
                        · rintro ⟨_, hall⟩
                          have h1 := (ih n' (by omega) ⟨1, hi⟩ x).mp
                            ((oneWayEvenOddAFA_delay2 k hk ⟨1, hi⟩ x n').mp
                              (hall (.delay2 ⟨1, hi⟩ x) (by simp [oneWayEvenOddAFA])))
                          have h0 := (ih n' (by omega) ⟨0, by omega⟩ false).mp
                            ((oneWayEvenOddAFA_delay2 k hk ⟨0, by omega⟩ false n').mp
                              (hall (.delay2 ⟨0, by omega⟩ false) (by simp [oneWayEvenOddAFA])))
                          exact ⟨h1.1, h1.2, 0, Nat.zero_lt_one, h0.2⟩
                        · rintro ⟨hm0, h1, j, hj, hj0⟩
                          refine ⟨⟨.delay2 ⟨0, by omega⟩ false, by simp [oneWayEvenOddAFA]⟩,
                            fun s' hs' => ?_⟩
                          simp only [oneWayEvenOddAFA, decide_eq_true_eq] at hs'
                          rcases hs' with rfl | rfl
                          · exact (oneWayEvenOddAFA_delay2 k hk ⟨1, hi⟩ x n').mpr
                              ((ih n' (by omega) ⟨1, hi⟩ x).mpr ⟨hm0, h1⟩)
                          · have hj' : j = 0 := by omega
                            subst hj'
                            exact (oneWayEvenOddAFA_delay2 k hk ⟨0, by omega⟩ false n').mpr
                              ((ih n' (by omega) ⟨0, by omega⟩ false).mpr ⟨hm0, hj0⟩)
                    | succ iv'' =>
                        have hany_iff :
                            (oneWayEvenOddAFA k hk).winsFrom (.orig (.anyZero ⟨iv'', by omega⟩))
                              (List.replicate (n' + 2) ()) ↔
                              (n' % 4 = 0 ∧ ∃ j < iv'' + 2, (n' / 4).testBit j = false) := by
                          rw [List.replicate_succ, oneWay_wins_exist _ rfl]
                          constructor
                          · rintro ⟨s', hs', hw⟩
                            cases s' with
                            | delay1 j y =>
                                simp only [oneWayEvenOddAFA, decide_eq_true_eq] at hs'
                                obtain ⟨hj, rfl⟩ := hs'
                                have h1 := (ih n' (by omega) j false).mp
                                  ((oneWayEvenOddAFA_delay1 k hk j false n').mp hw)
                                exact ⟨h1.1, j.val, by omega, h1.2⟩
                            | orig _ => simp [oneWayEvenOddAFA] at hs'
                            | delay2 _ _ => simp [oneWayEvenOddAFA] at hs'
                            | delay3Zero _ => simp [oneWayEvenOddAFA] at hs'
                          · rintro ⟨hm0, j, hj, hj0⟩
                            refine ⟨.delay1 ⟨j, by omega⟩ false,
                              by simp [oneWayEvenOddAFA]; omega, ?_⟩
                            exact (oneWayEvenOddAFA_delay1 k hk ⟨j, by omega⟩ false n').mpr
                              ((ih n' (by omega) ⟨j, by omega⟩ false).mpr ⟨hm0, hj0⟩)
                        constructor
                        · rintro ⟨_, hall⟩
                          have h1 := (ih n' (by omega) ⟨iv'' + 2, hi⟩ x).mp
                            ((oneWayEvenOddAFA_delay2 k hk ⟨iv'' + 2, hi⟩ x n').mp
                              (hall (.delay2 ⟨iv'' + 2, hi⟩ x) (by simp [oneWayEvenOddAFA])))
                          have h2 := hany_iff.mp
                            (hall (.orig (.anyZero ⟨iv'', by omega⟩)) (by simp [oneWayEvenOddAFA]))
                          exact ⟨h1.1, h1.2, h2.2⟩
                        · rintro ⟨hm0, h1, h2⟩
                          refine ⟨⟨.orig (.anyZero ⟨iv'', by omega⟩), by simp [oneWayEvenOddAFA]⟩,
                            fun s' hs' => ?_⟩
                          simp only [oneWayEvenOddAFA, decide_eq_true_eq] at hs'
                          rcases hs' with rfl | rfl
                          · exact (oneWayEvenOddAFA_delay2 k hk ⟨iv'' + 2, hi⟩ x n').mpr
                              ((ih n' (by omega) ⟨iv'' + 2, hi⟩ x).mpr ⟨hm0, h1⟩)
                          · exact hany_iff.mpr ⟨hm0, h2⟩
                  rw [List.replicate_succ, oneWay_wins_exist _ rfl]
                  constructor
                  · rintro ⟨s', hs', hw⟩
                    simp only [oneWayEvenOddAFA, decide_eq_true_eq] at hs'
                    rcases hs' with rfl | rfl
                    · obtain ⟨hm0, hbit, hex⟩ := hexistsZero_iff.mp hw
                      exact ⟨hm0, (testBit_succ_iff (iv' + 1) (n' / 4) x).mpr (Or.inl ⟨hbit, hex⟩)⟩
                    · obtain ⟨hm0, hbit, hall⟩ := (hallOnes_iff (!x)).mp hw
                      exact ⟨hm0, (testBit_succ_iff (iv' + 1) (n' / 4) x).mpr (Or.inr ⟨hbit, hall⟩)⟩
                  · rintro ⟨hm0, hbit⟩
                    rcases (testBit_succ_iff (iv' + 1) (n' / 4) x).mp hbit with h1 | h2
                    · exact ⟨.orig (.existsZero ⟨iv', by omega⟩ x), by simp [oneWayEvenOddAFA],
                        hexistsZero_iff.mpr ⟨hm0, h1⟩⟩
                    · exact ⟨.orig (.allOnes ⟨iv', by omega⟩ (!x)), by simp [oneWayEvenOddAFA],
                        (hallOnes_iff (!x)).mpr ⟨hm0, h2⟩⟩

/-- **Theorem 4.3 (`(11k' - 14)`-State `ε`-Free `1AFA` for `EvenOdd(k')`):** for every `k' ≥ 3`,
setting `k = k' - 2 ≥ 1`, `oneWayEvenOddAFA k hk` has `11 * k' - 14` states, recognizes
`(evenOddPromise k').yes`, and solves `evenOddPromise k'`. -/
theorem thm43_oneWayEvenOdd_solves {k' : ℕ} (hk' : 3 ≤ k') :
    let k := k' - 2
    have hk : 1 ≤ k := by omega
    (∀ w, (oneWayEvenOddAFA k hk).accepts w ↔ 2 ^ (k' + 1) ∣ w.length) ∧
      SolvesPromise (oneWayEvenOddAFA k hk).accepts (evenOddPromise k') ∧
      Fintype.card (OneWayEvenOddState k) = 11 * k' - 14 := by
  intro k hk
  have hiff : ∀ w, (oneWayEvenOddAFA k hk).accepts w ↔ 2 ^ (k' + 1) ∣ w.length := by
    intro w
    have hw_rep : w = List.replicate w.length () := by
      induction w with
      | nil => rfl
      | cons u ws ih => cases u; simp only [List.length_cons, List.replicate_succ]; exact congrArg _ ih
    rw [hw_rep]
    have hpow : 2 ^ (k' + 1) = 4 * 2 ^ (k + 1) := by
      have : k' + 1 = (k + 1) + 2 := by omega
      rw [this, pow_add]; ring
    simp only [List.length_replicate]
    match hn : w.length with
    | 0 => simp [OneWayAFA.accepts, oneWayEvenOddAFA]
    | 1 =>
        simp only [hpow, show ¬ 4 * 2 ^ (k + 1) ∣ 1 by
          intro h; have := Nat.le_of_dvd Nat.one_pos h
          have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow; omega, iff_false]
        unfold OneWayAFA.accepts
        rw [List.replicate_succ, oneWay_wins_univ _ rfl]
        rintro ⟨_, hall⟩
        have hbad := hall (.orig (.allOnes ⟨k - 1, by omega⟩ true)) (by simp [oneWayEvenOddAFA])
        simp [oneWayEvenOddAFA] at hbad
    | 2 =>
        simp only [hpow, show ¬ 4 * 2 ^ (k + 1) ∣ 2 by
          intro h; have := Nat.le_of_dvd (by omega) h
          have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow; omega, iff_false]
        unfold OneWayAFA.accepts
        rw [List.replicate_succ, oneWay_wins_univ _ rfl]
        rintro ⟨_, hall⟩
        have h1 := hall (.orig (.allOnes ⟨k - 1, by omega⟩ true)) (by simp [oneWayEvenOddAFA])
        rw [List.replicate_succ, oneWay_wins_univ _ rfl] at h1
        have hbad := h1.2 (.delay2 ⟨0, by omega⟩ true) (by simp [oneWayEvenOddAFA])
        simp [oneWayEvenOddAFA] at hbad
    | 3 =>
        simp only [hpow, show ¬ 4 * 2 ^ (k + 1) ∣ 3 by
          intro h; have := Nat.le_of_dvd (by omega) h
          have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_two_pow; omega, iff_false]
        unfold OneWayAFA.accepts
        rw [List.replicate_succ, oneWay_wins_univ _ rfl]
        rintro ⟨_, hall⟩
        have h1 := hall (.orig (.allOnes ⟨k - 1, by omega⟩ true)) (by simp [oneWayEvenOddAFA])
        rw [List.replicate_succ, oneWay_wins_univ _ rfl] at h1
        have hbad := h1.2 (.delay2 ⟨0, by omega⟩ true) (by simp [oneWayEvenOddAFA])
        rw [List.replicate_succ, oneWay_wins_exist _ rfl] at hbad
        simp [oneWayEvenOddAFA] at hbad
    | n' + 4 =>
        rw [hpow]
        have hstep_init :
            (oneWayEvenOddAFA k hk).accepts (List.replicate (n' + 4) ()) ↔
              ∀ j : Fin (k + 1),
                (oneWayEvenOddAFA k hk).winsFrom (.orig (.bit j true)) (List.replicate n' ()) := by
          unfold OneWayAFA.accepts
          rw [List.replicate_succ, oneWay_wins_univ _ rfl]
          have hs0 : ∀ s', (oneWayEvenOddAFA k hk).step (oneWayEvenOddAFA k hk).start () s' = true ↔
              s' = .orig (.allOnes ⟨k - 1, by omega⟩ true) := fun s' => by simp [oneWayEvenOddAFA]
          simp only [hs0, exists_eq, true_and, forall_eq]
          rw [List.replicate_succ, oneWay_wins_univ _ rfl]
          constructor
          · rintro ⟨_, hall⟩ j
            have hj := hall (.delay2 j true) (by
              simp only [oneWayEvenOddAFA, decide_eq_true_eq]
              by_cases hjk : j.val = k
              · left; exact ⟨by omega, trivial⟩
              · right; exact ⟨by omega, trivial⟩)
            exact (oneWayEvenOddAFA_delay2 k hk j true n').mp hj
          · intro hall
            refine ⟨⟨.delay2 ⟨0, by omega⟩ true, by simp [oneWayEvenOddAFA]⟩, fun s' hs' => ?_⟩
            cases s' with
            | delay2 j y =>
                simp only [oneWayEvenOddAFA, decide_eq_true_eq] at hs'
                rcases hs' with ⟨_, rfl⟩ | ⟨_, rfl⟩
                · exact (oneWayEvenOddAFA_delay2 k hk j true n').mpr (hall j)
                · exact (oneWayEvenOddAFA_delay2 k hk j true n').mpr (hall j)
            | orig _ => simp [oneWayEvenOddAFA] at hs'
            | delay1 _ _ => simp [oneWayEvenOddAFA] at hs'
            | delay3Zero _ => simp [oneWayEvenOddAFA] at hs'
        rw [hstep_init]
        simp_rw [oneWayEvenOddAFA_bit_claim k hk n']
        constructor
        · intro hall
          have hm0 : n' % 4 = 0 := (hall ⟨0, by omega⟩).1
          have hbits : ∀ i < k + 1, (n' / 4).testBit i = true := fun i hi => (hall ⟨i, hi⟩).2
          have hdvd := (dvd_pow_two_succ_iff_testBit (k + 1) (n' / 4)).mpr hbits
          obtain ⟨q, hq⟩ := hdvd
          refine ⟨q, ?_⟩
          have hn' : n' = 4 * (n' / 4) := by omega
          calc n' + 4 = 4 * (n' / 4 + 1) := by omega
            _ = 4 * (2 ^ (k + 1) * q) := by rw [hq]
            _ = 4 * 2 ^ (k + 1) * q := by ring
        · rintro ⟨q, hq⟩ j
          have hmul : n' + 4 = 4 * (2 ^ (k + 1) * q) := by rw [hq]; ring
          have hm0 : n' % 4 = 0 := by omega
          have hdiv : n' / 4 + 1 = 2 ^ (k + 1) * q := by omega
          have hbits := (dvd_pow_two_succ_iff_testBit (k + 1) (n' / 4)).mp ⟨q, hdiv⟩
          exact ⟨hm0, hbits j.val j.isLt⟩
  refine ⟨hiff, ⟨fun w hw => (hiff w).mpr ((mem_evenOdd_yes_iff k' w).mp hw), ?_⟩, ?_⟩
  · rintro w hw hacc
    exact (evenOddPromise k').disjoint w ((mem_evenOdd_yes_iff k' w).mpr ((hiff w).mp hacc)) hw
  · rw [oneWayEvenOddState_card hk]; omega

/-- Matching `k + 1` lower bound for any `1AFA` solving `EvenOdd(k)` (`k ≥ 1`), combining
`Lemma 4.4` (`1AFA -> 1DFA` in `2^n` states) and `Theorem 4.1` (`2NFA ≥ 2^{k+1}`). -/
theorem evenOdd_1afa_lower_bound {Q : Type} [Fintype Q] [DecidableEq Q]
    (M : OneWayAFA Q Unit) {k : ℕ} (hk : 1 ≤ k)
    (hsol : SolvesPromise M.accepts (evenOddPromise k)) :
    k + 1 ≤ Fintype.card Q := by
  obtain ⟨hdfa, hcard⟩ := OneWayAFA.unary_to_1dfa_solves M hsol
  have h2nfa : SolvesPromise (TwoWayNFA.ofRS59DFA M.revDFA).accepts (evenOddPromise k) :=
    solvesPromise_of_iff hdfa (TwoWayNFA.ofRS59DFA_accepts M.revDFA)
  have hlb := thm41_evenOdd_2nfa_lower_bound (TwoWayNFA.ofRS59DFA M.revDFA) hk h2nfa
  rw [hcard] at hlb
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < 2)).mp hlb

/-- **Corollary 4.5 (Tight Exponential Unary `2NFA` vs `1AFA` Gap on Promise Problems):**
For every `k ≥ 3`, `EvenOdd(k)` is solved by an `ε`-free `1AFA` of `11k - 14` states (and needs
at least `k + 1` `1AFA` states), while every `2NFA` needs at least `2^{k+1}` states (matched by
a `2^{k+1}`-state `1DFA`), and every `n`-state unary `1AFA` determinizes to `2^n` `1DFA` states. -/
theorem cor45_tight_unary_2nfa_vs_1afa_gap {k : ℕ} (hk : 3 ≤ k) :
    (∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (A : OneWayAFA Q Unit),
        SolvesPromise A.accepts (evenOddPromise k) ∧ Fintype.card Q = 11 * k - 14) ∧
    (∀ (Q : Type) [Fintype Q] [DecidableEq Q] (A : OneWayAFA Q Unit),
        SolvesPromise A.accepts (evenOddPromise k) → k + 1 ≤ Fintype.card Q) ∧
    (∀ (Q : Type) [Fintype Q] (N : TwoWayNFA Q Unit),
        SolvesPromise N.accepts (evenOddPromise k) → 2 ^ (k + 1) ≤ Fintype.card Q) ∧
    (∃ (Q : Type) (_ : Fintype Q) (D : RS59DFA Q Unit),
        SolvesPromise D.accepts (evenOddPromise k) ∧ Fintype.card Q = 2 ^ (k + 1)) := by
  have hk1 : 1 ≤ k := by omega
  have h43 := thm43_oneWayEvenOdd_solves hk
  have hdfa := evenOddDFA_solves k
  exact ⟨⟨OneWayEvenOddState (k - 2), inferInstance, inferInstance,
      oneWayEvenOddAFA (k - 2) (by omega), h43.2.1, h43.2.2⟩,
    fun Q _ _ A hA => evenOdd_1afa_lower_bound A hk1 hA,
    fun Q _ N hN => thm41_evenOdd_2nfa_lower_bound N hk1 hN,
    ⟨Fin (2 ^ (k + 1)), inferInstance, evenOddDFA k, hdfa.2.1, hdfa.2.2⟩⟩

end PNP.GY15EvenOddAndAlternationCore
