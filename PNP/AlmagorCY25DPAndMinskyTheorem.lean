/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import PNP.Minsky61CounterMachineCore
import PNP.AlmagorCY25TwoWayOneCounterNetsCore

/-!
# `2-OCN` Polynomial-Time Membership (`Theorem 8`), `Fig. 4`, and `2-DOCN` Emptiness (`Theorem 3`)

Formalizes two central algorithmic and undecidability results from:

- Shaull Almagor, Michaël Cadilhac, and Asaf Yeshurun, *"Two-Way One-Counter Nets Revisited"*,
  in *33rd EACSL Annual Conference on Computer Science Logic (CSL 2025)*, *LIPIcs* 326:19,
  pp. 19:1–19:25 (`10.4230/LIPIcs.CSL.2025.19`, `arXiv:2410.22845v2`).

## Contents

1. **Polynomial-Time `2-OCN` Membership (`Theorem 8`) & Exponential Shortest Run (`Fig. 4`):**
   - Computable dynamic-programming membership decision procedure `dpDecide2OCNList` (and its
     `Fintype`-indexed wrapper `dpDecide2OCN`) with explicit `i = 0` initialization,
     `N = (|w| + 2) · |Q|` step horizon, maximal-counter tables `dpRun`, positive-cycle
     detection, and `2-NFA` accepting-state reachability (`nfaReachesAcc`).
   - Full soundness and completeness equivalence `thm8_dp_membership_iff`, explicit polynomial
     operations bound `thm8_dp_polytime_bound`, and linear counter magnitude bound `dpRun_counter_le`.
   - Explicit `3`-state `2-OCN` `fig4Net k` (`Fig. 4`) accepting `[.a, .b]` with exact shortest run
     length `2^k + 3` for `k ≥ 1` (`3` for `k = 0`) and `2^k + 1` prefix charging steps.
2. **Undecidability of `2-DOCN` Emptiness (`Theorem 3` via `Minsky61`):**
   - Deterministic endmarked `2-DOCN` `minskyTo2DOCN M` simulating any `M : Minsky2CM` on valid
     halting traces formatted as `# # (x^* y^* #)^*` (enforcing zero initial registers `(0, 0)`).
   - Equivalence `minskyTo2DOCN_accepts_iff` and emptiness reduction `thm3_minsky2CM_halts_iff_nonempty`.
-/

set_option autoImplicit false

namespace PNP.AlmagorCY25DPAndMinskyTheorem

open PNP.RS59FiniteAutomataCore
open PNP.RS59FiniteAutomataCore.TwoWayDFA
open PNP.AlmagorCY25TwoWayOneCounterNetsCore
open PNP.AlmagorCY25TwoWayOneCounterNetsCore.TwoWayOCN
open PNP.Minsky61

/-! ## Section 1: Polynomial-Time `2-OCN` Membership (`Theorem 8`) and `Fig. 4` -/

section DPMembership

variable {Q α : Type}

/-- Pointwise maximum over `Option ℕ`, treating `none` as `-∞`. -/
def optMax : Option ℕ → Option ℕ → Option ℕ
  | none, b => b
  | a, none => a
  | some a, some b => some (max a b)

private theorem optMax_eq_or (a b : Option ℕ) : optMax a b = a ∨ optMax a b = b := by
  cases a with
  | none => exact Or.inr rfl
  | some x =>
      cases b with
      | none => exact Or.inl rfl
      | some y =>
          rcases max_choice x y with h | h <;> simp [optMax, h]

private theorem optMax_le_left {a b : Option ℕ} {v : ℕ} (ha : a = some v) :
    ∃ w, v ≤ w ∧ optMax a b = some w := by
  subst ha
  cases b with
  | none => exact ⟨v, le_rfl, rfl⟩
  | some y => exact ⟨max v y, le_max_left v y, rfl⟩

private theorem optMax_le_right {a b : Option ℕ} {v : ℕ} (hb : b = some v) :
    ∃ w, v ≤ w ∧ optMax a b = some w := by
  subst hb
  cases a with
  | none => exact ⟨v, le_rfl, rfl⟩
  | some x => exact ⟨max x v, le_max_right x v, rfl⟩

private theorem foldl_optMax_eq_or {β : Type} (xs : List β) (g : β → Option ℕ)
    (init : Option ℕ) :
    xs.foldl (fun acc x => optMax acc (g x)) init = init ∨
    ∃ x ∈ xs, xs.foldl (fun acc y => optMax acc (g y)) init = g x := by
  induction xs generalizing init with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
      simp only [List.foldl_cons]
      rcases ih (optMax init (g x)) with h1 | ⟨y, hy, h2⟩
      · rcases optMax_eq_or init (g x) with hL | hR
        · left; exact h1.trans hL
        · right; exact ⟨x, List.mem_cons_self, h1.trans hR⟩
      · right; exact ⟨y, List.mem_cons_of_mem x hy, h2⟩

private theorem foldl_optMax_ge_init {β : Type} (xs : List β) (g : β → Option ℕ)
    {init : Option ℕ} {v : ℕ} (hinit : init = some v) :
    ∃ w, v ≤ w ∧ xs.foldl (fun acc x => optMax acc (g x)) init = some w := by
  induction xs generalizing init v with
  | nil => exact ⟨v, le_rfl, hinit⟩
  | cons x xs ih =>
      simp only [List.foldl_cons]
      obtain ⟨v', hv', hstep⟩ := optMax_le_left (b := g x) hinit
      obtain ⟨w, hw, hres⟩ := ih hstep
      exact ⟨w, le_trans hv' hw, hres⟩

private theorem foldl_optMax_mem_le {β : Type} {xs : List β} {g : β → Option ℕ}
    (init : Option ℕ) {x : β} (hx : x ∈ xs) {v : ℕ} (hg : g x = some v) :
    ∃ w, v ≤ w ∧ xs.foldl (fun acc y => optMax acc (g y)) init = some w := by
  induction xs generalizing init with
  | nil => cases hx
  | cons y ys ih =>
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hx with rfl | hys
      · obtain ⟨v', hv', hstep⟩ := optMax_le_right (a := init) hg
        obtain ⟨w, hw, hres⟩ := foldl_optMax_ge_init ys g hstep
        exact ⟨w, le_trans hv' hw, hres⟩
      · exact ih (optMax init (g y)) hys

/-- Computable enumeration of state-position pairs `(q, p)` for `q ∈ qs` and `p : Fin len`. -/
def qpList (qs : List Q) (len : ℕ) : List (Q × Fin len) :=
  qs.flatMap (fun q => (List.finRange len).map (q, ·))

private theorem mem_qpList {qs : List Q} (hq : ∀ q : Q, q ∈ qs) {len : ℕ}
    (qp : Q × Fin len) : qp ∈ qpList qs len := by
  unfold qpList
  rw [List.mem_flatMap]
  refine ⟨qp.1, hq qp.1, List.mem_map.mpr ⟨qp.2, List.mem_finRange qp.2, Prod.ext rfl rfl⟩⟩

/-- Computable enumeration of `(source-state, source-position, transition)` candidates on `tape`. -/
def dpCandidates (qs : List Q) (A : TwoWayOCN Q α) (tape : List (TapeSym α)) :
    List ((Q × Fin tape.length) × (Q × TapeSym α × ℤ × Dir × Q)) :=
  (qpList qs tape.length).flatMap (fun qp => A.trans.map (qp, ·))

private theorem dpCandidates_length (qs : List Q) (A : TwoWayOCN Q α) (tape : List (TapeSym α)) :
    (dpCandidates qs A tape).length = qs.length * tape.length * A.trans.length := by
  have hqp : (qpList qs tape.length).length = qs.length * tape.length := by
    unfold qpList
    rw [List.length_flatMap]
    have hmap : qs.map (fun q => ((List.finRange tape.length).map (q, ·)).length) =
        List.replicate qs.length tape.length := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp
    rw [hmap, List.sum_replicate, smul_eq_mul]
  unfold dpCandidates
  rw [List.length_flatMap]
  have hmap :
      (qpList qs tape.length).map (fun qp => (A.trans.map (qp, ·)).length) =
      List.replicate (qpList qs tape.length).length A.trans.length := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp
  rw [hmap, List.sum_replicate, smul_eq_mul, hqp]

/-- Single-source, single-transition counter update contributing to the DP maximum at `s'`. -/
def dpTransStep [DecidableEq Q] [DecidableEq α] (A : TwoWayOCN Q α)
    (tape : List (TapeSym α)) (prev : Q × ℕ → Option ℕ) (s' : Q × ℕ)
    (qp : Q × Fin tape.length) (t : Q × TapeSym α × ℤ × Dir × Q) : Option ℕ :=
  match prev (qp.1, qp.2.val) with
  | none => none
  | some c =>
      if t.1 = qp.1 ∧ qp.1 ≠ A.qacc ∧ t.2.1 = tape[qp.2.val]'qp.2.isLt ∧
         (0 : ℤ) ≤ (c : ℤ) + t.2.2.1 ∧
         movePos tape.length qp.2.val t.2.2.2.1 = some s'.2 ∧ t.2.2.2.2 = s'.1
      then some ((c : ℤ) + t.2.2.1).toNat
      else none

/-- One dynamic-programming step computing the maximum reachable counter at each `(q', p')` from
`prev`. -/
def dpNext [DecidableEq Q] [DecidableEq α] (qs : List Q) (A : TwoWayOCN Q α)
    (tape : List (TapeSym α)) (prev : Q × ℕ → Option ℕ) (s' : Q × ℕ) : Option ℕ :=
  (dpCandidates qs A tape).foldl
    (fun acc cand => optMax acc (dpTransStep A tape prev s' cand.1 cand.2)) none

/-- Dynamic-programming table after `i` steps starting from `(s₀, c₀)` (`i = 0` initialized to
`some c₀` at `s₀`). -/
def dpRun [DecidableEq Q] [DecidableEq α] (qs : List Q) (A : TwoWayOCN Q α)
    (tape : List (TapeSym α)) (s₀ : Q × ℕ) (c₀ : ℕ) : ℕ → Q × ℕ → Option ℕ
  | 0, s => if s = s₀ then some c₀ else none
  | i + 1, s => dpNext qs A tape (dpRun qs A tape s₀ c₀ i) s

private theorem dpNext_sound [DecidableEq Q] [DecidableEq α] {qs : List Q}
    (A : TwoWayOCN Q α) (tape : List (TapeSym α)) (prev : Q × ℕ → Option ℕ)
    {s' : Q × ℕ} {c' : ℕ} (h : dpNext qs A tape prev s' = some c') :
    ∃ (qp : Q × Fin tape.length) (c : ℕ),
      prev (qp.1, qp.2.val) = some c ∧ A.Step tape ⟨qp.1, c, qp.2.val⟩ ⟨s'.1, c', s'.2⟩ := by
  unfold dpNext at h
  rcases foldl_optMax_eq_or (dpCandidates qs A tape)
    (fun cand => dpTransStep A tape prev s' cand.1 cand.2) none with h0 | ⟨⟨qp, t⟩, hmem, hhit⟩
  · rw [h0] at h; cases h
  · rw [hhit] at h
    unfold dpCandidates at hmem
    rw [List.mem_flatMap] at hmem
    rcases hmem with ⟨qp', _, ht_mem⟩
    rw [List.mem_map] at ht_mem
    rcases ht_mem with ⟨⟨q₁, σ, e, d, q₂⟩, ht₀, hpair⟩
    have hqp_eq : qp' = qp := congrArg Prod.fst hpair
    have ht_eq : (q₁, σ, e, d, q₂) = t := congrArg Prod.snd hpair
    subst hqp_eq
    subst ht_eq
    unfold dpTransStep at h
    cases hprev : prev (qp'.1, qp'.2.val) with
    | none => rw [hprev] at h; cases h
    | some c =>
        dsimp only at h
        rw [hprev] at h
        dsimp only at h
        split_ifs at h with hcond
        rcases hcond with ⟨hq1, hacc, hsym, hnonneg, hmv, hq2⟩
        have hc' : ((c : ℤ) + e).toNat = c' := Option.some.inj h
        have hc_eq : (c' : ℤ) = (c : ℤ) + e := by
          rw [← hc']
          exact Int.toNat_of_nonneg hnonneg
        refine ⟨qp', c, hprev, hacc, qp'.2.isLt, e, d, ?_, ?_, ?_⟩
        · simpa [hq1, hq2, hsym] using ht₀
        · simpa using hc_eq.symm
        · simp [hmv]

private theorem dpNext_pos_lt [DecidableEq Q] [DecidableEq α] {qs : List Q}
    (A : TwoWayOCN Q α) (tape : List (TapeSym α)) (prev : Q × ℕ → Option ℕ)
    {s' : Q × ℕ} {c' : ℕ} (h : dpNext qs A tape prev s' = some c') :
    s'.2 < tape.length := by
  obtain ⟨_, _, _, hstep⟩ := dpNext_sound A tape prev h
  exact A.step_pos_lt hstep

private theorem dpNext_complete [DecidableEq Q] [DecidableEq α] {qs : List Q}
    (hq : ∀ q : Q, q ∈ qs) (A : TwoWayOCN Q α) (tape : List (TapeSym α))
    (prev : Q × ℕ → Option ℕ) {c₁ c₂ : OCNCfg Q} (hprev : prev (c₁.q, c₁.pos) = some c₁.cnt)
    (hstep : A.Step tape c₁ c₂) :
    ∃ c', c₂.cnt ≤ c' ∧ dpNext qs A tape prev (c₂.q, c₂.pos) = some c' := by
  rcases hstep with ⟨hacc, hp, e, d, htr, hc, hmv⟩
  let qp : Q × Fin tape.length := (c₁.q, ⟨c₁.pos, hp⟩)
  let t : Q × TapeSym α × ℤ × Dir × Q := (c₁.q, tape[c₁.pos]'hp, e, d, c₂.q)
  have hmem : (qp, t) ∈ dpCandidates qs A tape := by
    unfold dpCandidates
    rw [List.mem_flatMap]
    refine ⟨qp, mem_qpList hq qp, List.mem_map.mpr ⟨t, htr, rfl⟩⟩
  have hnonneg : (0 : ℤ) ≤ (c₁.cnt : ℤ) + e := by omega
  have hval : dpTransStep A tape prev (c₂.q, c₂.pos) qp t = some c₂.cnt := by
    unfold dpTransStep
    dsimp only
    rw [hprev]
    dsimp only
    split_ifs with hcond
    · congr 1; dsimp only [t]; omega
    · exfalso; exact hcond ⟨rfl, hacc, rfl, hnonneg, hmv, rfl⟩
  exact foldl_optMax_mem_le none hmem hval

private theorem dpRun_sound [DecidableEq Q] [DecidableEq α] {qs : List Q}
    (A : TwoWayOCN Q α) (tape : List (TapeSym α)) (s₀ : Q × ℕ) (c₀ : ℕ) :
    ∀ {i : ℕ} {s : Q × ℕ} {c : ℕ},
      dpRun qs A tape s₀ c₀ i s = some c → A.Steps tape i ⟨s₀.1, c₀, s₀.2⟩ ⟨s.1, c, s.2⟩
  | 0, s, c, h => by
      simp only [dpRun] at h
      split_ifs at h with hs
      · cases hs
        cases h
        exact Steps.refl _
  | i + 1, s, c, h => by
      simp only [dpRun] at h
      obtain ⟨qp, c_mid, hprev, hstep⟩ := dpNext_sound A tape (dpRun qs A tape s₀ c₀ i) h
      have ih := dpRun_sound A tape s₀ c₀ hprev
      exact steps_snoc ih hstep

private theorem dpRun_complete [DecidableEq Q] [DecidableEq α] {qs : List Q}
    (hq : ∀ q : Q, q ∈ qs) (A : TwoWayOCN Q α) (tape : List (TapeSym α))
    (s₀ : Q × ℕ) (c₀ : ℕ) :
    ∀ {i : ℕ} {c_end : OCNCfg Q},
      A.Steps tape i ⟨s₀.1, c₀, s₀.2⟩ c_end →
      ∃ c', c_end.cnt ≤ c' ∧ dpRun qs A tape s₀ c₀ i (c_end.q, c_end.pos) = some c'
  | 0, c_end, h => by
      cases h
      exact ⟨c₀, le_rfl, by simp [dpRun]⟩
  | i + 1, c_end, h => by
      have hsplit := steps_split h
      rcases hsplit with ⟨c_mid, h1, h2⟩
      cases h2 with
      | step hlast htail =>
          cases htail
          obtain ⟨c_mid', hle_mid, hdp_mid⟩ := dpRun_complete hq A tape s₀ c₀ h1
          let c_mid_dp : OCNCfg Q := ⟨c_mid.q, c_mid', c_mid.pos⟩
          let c_end_dp : OCNCfg Q := ⟨c_end.q, c_end.cnt + (c_mid' - c_mid.cnt), c_end.pos⟩
          have hlast' : A.Step tape c_mid_dp c_end_dp := by
            have hs := A.step_shiftCounter hlast (c_mid' - c_mid.cnt)
            have hsum : c_mid.cnt + (c_mid' - c_mid.cnt) = c_mid' := Nat.add_sub_of_le hle_mid
            simpa [c_mid_dp, c_end_dp, hsum] using hs
          obtain ⟨c', hc', hdp_next⟩ :=
            dpNext_complete hq A tape (dpRun qs A tape s₀ c₀ i) hdp_mid hlast'
          refine ⟨c', ?_, hdp_next⟩
          dsimp [c_end_dp] at hc'
          omega

/-- **Theorem 8 Counter Magnitude Bound:** every counter stored at step `i` in `dpRun` is bounded
linearly by `c₀ + i * A.maxPosEffect`. -/
theorem dpRun_counter_le [DecidableEq Q] [DecidableEq α] (qs : List Q)
    (A : TwoWayOCN Q α) (tape : List (TapeSym α)) (s₀ : Q × ℕ) (c₀ : ℕ)
    {i : ℕ} {s : Q × ℕ} {c : ℕ} (h : dpRun qs A tape s₀ c₀ i s = some c) :
    c ≤ c₀ + i * A.maxPosEffect :=
  A.steps_counter_le (dpRun_sound A tape s₀ c₀ h)

/-- Tabulate a function `Q × ℕ → β` computably over `qpList qs len`. -/
def tableTabulate (qs : List Q) (len : ℕ) {β : Type} (f : Q × ℕ → β) :
    List ((Q × Fin len) × β) :=
  (qpList qs len).map (fun qp => (qp, f (qp.1, qp.2.val)))

/-- Lookup `(q, pos)` in a tabulated association list, returning `base` if `pos ≥ len`. -/
def tableLookup [DecidableEq Q] {len : ℕ} {β : Type} (base : β)
    (tbl : List ((Q × Fin len) × β)) (s : Q × ℕ) : β :=
  if h : s.2 < len then
    match tbl.find? (fun e => decide (e.1 = (s.1, ⟨s.2, h⟩))) with
    | some e => e.2
    | none => base
  else base

private theorem tableLookup_tableTabulate [DecidableEq Q] {qs : List Q}
    (hq : ∀ q : Q, q ∈ qs) {len : ℕ} {β : Type} (base : β) (f : Q × ℕ → β)
    {s : Q × ℕ} (hs : s.2 < len) :
    tableLookup base (tableTabulate qs len f) s = f s := by
  unfold tableLookup tableTabulate
  split_ifs
  let qp₀ : Q × Fin len := (s.1, ⟨s.2, hs⟩)
  have hmem_map :
      (qp₀, f (qp₀.1, qp₀.2.val)) ∈
        (qpList qs len).map (fun qp => (qp, f (qp.1, qp.2.val))) :=
    List.mem_map.mpr ⟨qp₀, mem_qpList hq qp₀, rfl⟩
  cases hfind :
      ((qpList qs len).map (fun qp => (qp, f (qp.1, qp.2.val)))).find?
        (fun x => decide (x.1 = qp₀)) with
  | none =>
      exfalso
      have hnone := List.find?_eq_none.mp hfind _ hmem_map
      simp at hnone
  | some e =>
      dsimp only
      have he_mem : e ∈
          (qpList qs len).map (fun qp => (qp, f (qp.1, qp.2.val))) :=
        List.mem_of_find?_eq_some hfind
      have he_pred : decide (e.1 = qp₀) = true :=
        List.find?_some (p := fun x : (Q × Fin len) × β => decide (x.1 = qp₀)) hfind
      have he1 : e.1 = qp₀ := of_decide_eq_true he_pred
      rcases List.mem_map.mp he_mem with ⟨qp', _, hqp'⟩
      have he2 : e.2 = f (qp'.1, qp'.2.val) := by rw [← hqp']
      have he1' : qp' = qp₀ := by
        calc
          qp' = e.1 := by rw [← hqp']
          _ = qp₀ := he1
      rw [he2, he1']

/-- One memoized DP table step. -/
def dpTableNext [DecidableEq Q] [DecidableEq α] (qs : List Q)
    (A : TwoWayOCN Q α) (tape : List (TapeSym α))
    (tbl : List ((Q × Fin tape.length) × Option ℕ)) :
    List ((Q × Fin tape.length) × Option ℕ) :=
  tableTabulate qs tape.length (dpNext qs A tape (tableLookup none tbl))

/-- Initial memoized DP table for `(s₀, c₀)`. -/
def dpTableInit [DecidableEq Q] (qs : List Q) (len : ℕ) (s₀ : Q × ℕ) (c₀ : ℕ) :
    List ((Q × Fin len) × Option ℕ) :=
  tableTabulate qs len (fun s => if s = s₀ then some c₀ else none)

/-- Iterated memoized DP table after `i` steps from `(s₀, c₀)`. -/
def dpTableRun [DecidableEq Q] [DecidableEq α] (qs : List Q)
    (A : TwoWayOCN Q α) (tape : List (TapeSym α)) (s₀ : Q × ℕ) (c₀ : ℕ) :
    ℕ → List ((Q × Fin tape.length) × Option ℕ)
  | 0 => dpTableInit qs tape.length s₀ c₀
  | i + 1 => dpTableNext qs A tape (dpTableRun qs A tape s₀ c₀ i)

private theorem dpTableLookup_eq_dpRun [DecidableEq Q] [DecidableEq α] {qs : List Q}
    (hq : ∀ q : Q, q ∈ qs) (A : TwoWayOCN Q α) (tape : List (TapeSym α))
    (s₀ : Q × ℕ) (c₀ : ℕ) (hs₀ : s₀.2 < tape.length) :
    ∀ (i : ℕ) (s : Q × ℕ),
      tableLookup none (dpTableRun qs A tape s₀ c₀ i) s = dpRun qs A tape s₀ c₀ i s
  | 0, s => by
      by_cases hs : s.2 < tape.length
      · simp only [dpTableRun, dpTableInit, dpRun, tableLookup_tableTabulate hq none _ hs]
      · have hneq : s ≠ s₀ := fun h => hs (h ▸ hs₀)
        simp [tableLookup, hs, dpRun, hneq]
  | i + 1, s => by
      have ih : tableLookup none (dpTableRun qs A tape s₀ c₀ i) = dpRun qs A tape s₀ c₀ i :=
        funext (dpTableLookup_eq_dpRun hq A tape s₀ c₀ hs₀ i)
      by_cases hs : s.2 < tape.length
      · simp only [dpTableRun, dpTableNext, dpRun, tableLookup_tableTabulate hq none _ hs, ih]
      · have hl : tableLookup none (dpTableRun qs A tape s₀ c₀ (i + 1)) s = none := by
          simp [tableLookup, hs]
        rw [hl]
        symm
        cases hdp : dpRun qs A tape s₀ c₀ (i + 1) s with
        | none => rfl
        | some c => exact absurd (dpNext_pos_lt A tape _ hdp) hs

/-- Single-source, single-transition step in the underlying `2-NFA`. -/
def nfaTransStep [DecidableEq Q] [DecidableEq α] (A : TwoWayOCN Q α)
    (tape : List (TapeSym α)) (prev : Q × ℕ → Bool) (s' : Q × ℕ)
    (qp : Q × Fin tape.length) (t : Q × TapeSym α × ℤ × Dir × Q) : Bool :=
  prev (qp.1, qp.2.val) &&
    decide (t.1 = qp.1 ∧ qp.1 ≠ A.qacc ∧ t.2.1 = tape[qp.2.val]'qp.2.isLt ∧
      movePos tape.length qp.2.val t.2.2.2.1 = some s'.2 ∧ t.2.2.2.2 = s'.1)

/-- Monotone `≤ 1`-step reachability update for the underlying `2-NFA`. -/
def nfaAccumNext [DecidableEq Q] [DecidableEq α] (qs : List Q) (A : TwoWayOCN Q α)
    (tape : List (TapeSym α)) (prev : Q × ℕ → Bool) (s' : Q × ℕ) : Bool :=
  prev s' || (dpCandidates qs A tape).any (fun cand => nfaTransStep A tape prev s' cand.1 cand.2)

/-- Boolean table indicating `≤ n`-step `2-NFA` reachability from `s₀`. -/
def nfaReachRun [DecidableEq Q] [DecidableEq α] (qs : List Q) (A : TwoWayOCN Q α)
    (tape : List (TapeSym α)) (s₀ : Q × ℕ) : ℕ → Q × ℕ → Bool
  | 0, s => decide (s = s₀)
  | n + 1, s => nfaAccumNext qs A tape (nfaReachRun qs A tape s₀ n) s

private theorem nfaAccumNext_iff [DecidableEq Q] [DecidableEq α] {qs : List Q}
    (hq : ∀ q : Q, q ∈ qs) (A : TwoWayOCN Q α) (tape : List (TapeSym α))
    (prev : Q × ℕ → Bool) (s' : Q × ℕ) :
    nfaAccumNext qs A tape prev s' = true ↔
    prev s' = true ∨ ∃ s, prev s = true ∧ A.TwoNFAStep tape s s' := by
  unfold nfaAccumNext
  rw [Bool.or_eq_true, List.any_eq_true]
  constructor
  · rintro (h | ⟨⟨qp, t⟩, hmem, hstep⟩)
    · exact Or.inl h
    · right
      unfold dpCandidates at hmem
      rw [List.mem_flatMap] at hmem
      rcases hmem with ⟨qp', _, ht_mem⟩
      rw [List.mem_map] at ht_mem
      rcases ht_mem with ⟨⟨q₁, σ, e, d, q₂⟩, ht₀, hpair⟩
      have hqp_eq : qp' = qp := congrArg Prod.fst hpair
      have ht_eq : (q₁, σ, e, d, q₂) = t := congrArg Prod.snd hpair
      subst hqp_eq
      subst ht_eq
      unfold nfaTransStep at hstep
      dsimp only at hstep
      rw [Bool.and_eq_true, decide_eq_true_eq] at hstep
      rcases hstep with ⟨hprev, hq1, hacc, hsym, hmv, hq2⟩
      refine ⟨(qp'.1, qp'.2.val), hprev, hacc, qp'.2.isLt, e, d, ?_, ?_⟩
      · rw [hq1, hq2, hsym] at ht₀; exact ht₀
      · simp [hmv]
  · rintro (h | ⟨s, hprev, ⟨hacc, hp, e, d, htr, hmv⟩⟩)
    · exact Or.inl h
    · right
      let qp : Q × Fin tape.length := (s.1, ⟨s.2, hp⟩)
      let t : Q × TapeSym α × ℤ × Dir × Q := (s.1, tape[s.2]'hp, e, d, s'.1)
      refine ⟨(qp, t), ?_, ?_⟩
      · unfold dpCandidates
        rw [List.mem_flatMap]
        refine ⟨qp, mem_qpList hq qp, List.mem_map.mpr ⟨t, htr, rfl⟩⟩
      · unfold nfaTransStep
        rw [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hprev, rfl, hacc, rfl, hmv, rfl⟩

private theorem nfaReachRun_iff [DecidableEq Q] [DecidableEq α] {qs : List Q}
    (hq : ∀ q : Q, q ∈ qs) (A : TwoWayOCN Q α) (tape : List (TapeSym α)) (s₀ : Q × ℕ) :
    ∀ (n : ℕ) (s : Q × ℕ),
      nfaReachRun qs A tape s₀ n s = true ↔ ∃ m ≤ n, A.TwoNFASteps tape m s₀ s
  | 0, s => by
      simp only [nfaReachRun, decide_eq_true_eq, Nat.le_zero]
      constructor
      · intro rfl; exact ⟨0, rfl, TwoNFASteps.refl _⟩
      · rintro ⟨m, rfl, h⟩; cases h; rfl
  | n + 1, s => by
      have ih := nfaReachRun_iff hq A tape s₀ n
      simp only [nfaReachRun, nfaAccumNext_iff hq]
      constructor
      · rintro (h | ⟨mid, hmid, hstep⟩)
        · obtain ⟨m, hm, hsteps⟩ := (ih s).mp h
          exact ⟨m, Nat.le_succ_of_le hm, hsteps⟩
        · obtain ⟨m, hm, hsteps⟩ := (ih mid).mp hmid
          refine ⟨m + 1, Nat.succ_le_succ hm, ?_⟩
          have h1 : A.TwoNFASteps tape 1 mid s := TwoNFASteps.step hstep (TwoNFASteps.refl _)
          exact twoNFASteps_trans hsteps h1
      · rintro ⟨m, hm, hsteps⟩
        rcases Nat.eq_or_lt_of_le hm with rfl | hlt
        · right
          have hsplit := twoNFASteps_split hsteps
          rcases hsplit with ⟨mid, hm1, hm2⟩
          cases hm2 with
          | step hst htl =>
              cases htl
              exact ⟨mid, (ih mid).mpr ⟨n, le_rfl, hm1⟩, hst⟩
        · left
          exact (ih s).mpr ⟨m, Nat.lt_succ_iff.mp hlt, hsteps⟩

/-- Memoized table for `nfaReachRun qs A tape s₀ n`. -/
def nfaTable [DecidableEq Q] [DecidableEq α] (qs : List Q) (A : TwoWayOCN Q α)
    (tape : List (TapeSym α)) (s₀ : Q × ℕ) :
    ℕ → List ((Q × Fin tape.length) × Bool)
  | 0 => tableTabulate qs tape.length (fun s => decide (s = s₀))
  | n + 1 => tableTabulate qs tape.length
      (nfaAccumNext qs A tape (tableLookup false (nfaTable qs A tape s₀ n)))

private theorem nfaTableLookup_eq_nfaReachRun [DecidableEq Q] [DecidableEq α] {qs : List Q}
    (hq : ∀ q : Q, q ∈ qs) (A : TwoWayOCN Q α) (tape : List (TapeSym α))
    (s₀ : Q × ℕ) (hs₀ : s₀.2 < tape.length) :
    ∀ (n : ℕ) (s : Q × ℕ),
      tableLookup false (nfaTable qs A tape s₀ n) s = nfaReachRun qs A tape s₀ n s
  | 0, s => by
      by_cases hs : s.2 < tape.length
      · simp only [nfaTable, nfaReachRun, tableLookup_tableTabulate hq false _ hs]
      · have hneq : s ≠ s₀ := fun h => hs (h ▸ hs₀)
        simp [tableLookup, hs, nfaReachRun, hneq]
  | n + 1, s => by
      have ih : tableLookup false (nfaTable qs A tape s₀ n) = nfaReachRun qs A tape s₀ n :=
        funext (nfaTableLookup_eq_nfaReachRun hq A tape s₀ hs₀ n)
      by_cases hs : s.2 < tape.length
      · simp only [nfaTable, nfaReachRun, tableLookup_tableTabulate hq false _ hs, ih]
      · have hl : tableLookup false (nfaTable qs A tape s₀ (n + 1)) s = false := by
          simp [tableLookup, hs]
        rw [hl]
        symm
        cases hcur : nfaReachRun qs A tape s₀ (n + 1) s with
        | false => rfl
        | true =>
            exfalso
            have hstep := (nfaReachRun_iff hq A tape s₀ (n + 1) s).mp hcur
            rcases hstep with ⟨_, _, htr⟩
            exact hs (twoNFASteps_pos_lt hs₀ htr)

private theorem card_le_length_of_mem [Fintype Q] [DecidableEq Q] {qs : List Q}
    (hq : ∀ q : Q, q ∈ qs) : Fintype.card Q ≤ qs.length := by
  have hsub : (Finset.univ : Finset Q) ⊆ qs.toFinset := by
    intro q _
    exact List.mem_toFinset.mpr (hq q)
  exact le_trans (Finset.card_le_card hsub) (List.toFinset_card_le qs)

/-- Computable check deciding whether `A.qacc` is `2-NFA`-reachable from `s₀` on `tape`. -/
def nfaReachesAccList [DecidableEq Q] [DecidableEq α] (qs : List Q)
    (A : TwoWayOCN Q α) (tape : List (TapeSym α)) (s₀ : Q × ℕ) : Bool :=
  let tbl := nfaTable qs A tape s₀ (tape.length * qs.length)
  (List.finRange tape.length).any (fun p => tableLookup false tbl (A.qacc, p.val))

private theorem nfaReachesAccList_iff [Fintype Q] [DecidableEq Q] [DecidableEq α] {qs : List Q}
    (hq : ∀ q : Q, q ∈ qs) (A : TwoWayOCN Q α) (tape : List (TapeSym α))
    {s₀ : Q × ℕ} (hs₀ : s₀.2 < tape.length) :
    nfaReachesAccList qs A tape s₀ = true ↔
    ∃ n₂ pos_end, A.TwoNFASteps tape n₂ s₀ (A.qacc, pos_end) := by
  unfold nfaReachesAccList
  rw [List.any_eq_true]
  constructor
  · rintro ⟨p, _, hp⟩
    rw [nfaTableLookup_eq_nfaReachRun hq A tape s₀ hs₀] at hp
    obtain ⟨n₂, _, hsteps⟩ := (nfaReachRun_iff hq A tape s₀ _ _).mp hp
    exact ⟨n₂, p.val, hsteps⟩
  · rintro ⟨n₂, pos_end, hsteps⟩
    obtain ⟨n', hn', hshort⟩ := twoNFASteps_short hs₀ hsteps
    have hcard : Fintype.card Q ≤ qs.length := card_le_length_of_mem hq
    have hn_qs : n' ≤ tape.length * qs.length :=
      le_trans hn' (Nat.mul_le_mul_left tape.length hcard)
    have hpos : pos_end < tape.length := twoNFASteps_pos_lt hs₀ hshort
    refine ⟨⟨pos_end, hpos⟩, List.mem_finRange _, ?_⟩
    rw [nfaTableLookup_eq_nfaReachRun hq A tape s₀ hs₀]
    exact (nfaReachRun_iff hq A tape s₀ (tape.length * qs.length) (A.qacc, pos_end)).mpr
      ⟨n', hn_qs, hshort⟩

private def hasAccEntry [DecidableEq Q] (A : TwoWayOCN Q α) (len : ℕ)
    (tbl : List ((Q × Fin len) × Option ℕ)) : Bool :=
  (List.finRange len).any (fun p => (tableLookup none tbl (A.qacc, p.val)).isSome)

private def dpDirectLoop [DecidableEq Q] [DecidableEq α] (qs : List Q)
    (A : TwoWayOCN Q α) (tape : List (TapeSym α)) :
    List ((Q × Fin tape.length) × Option ℕ) → ℕ → Bool
  | tbl, 0 => hasAccEntry A tape.length tbl
  | tbl, rem + 1 =>
      hasAccEntry A tape.length tbl ||
        dpDirectLoop qs A tape (dpTableNext qs A tape tbl) rem

private theorem dpDirectLoop_iff [DecidableEq Q] [DecidableEq α] {qs : List Q}
    (hq : ∀ q : Q, q ∈ qs) (A : TwoWayOCN Q α) (tape : List (TapeSym α))
    (s₀ : Q × ℕ) (c₀ : ℕ) (hs₀ : s₀.2 < tape.length) :
    ∀ (rem offset : ℕ),
      dpDirectLoop qs A tape (dpTableRun qs A tape s₀ c₀ offset) rem = true ↔
      ∃ n, offset ≤ n ∧ n ≤ offset + rem ∧
        ∃ p c_end, dpRun qs A tape s₀ c₀ n (A.qacc, p) = some c_end
  | 0, offset => by
      simp only [dpDirectLoop, hasAccEntry, List.any_eq_true]
      constructor
      · rintro ⟨p, _, hp⟩
        rw [dpTableLookup_eq_dpRun hq A tape s₀ c₀ hs₀] at hp
        rcases Option.isSome_iff_exists.mp hp with ⟨c_end, hc⟩
        exact ⟨offset, le_rfl, le_rfl, p.val, c_end, hc⟩
      · rintro ⟨n, hn1, hn2, p, c_end, hc⟩
        have hne : n = offset := Nat.le_antisymm hn2 hn1
        subst hne
        have hp_lt : p < tape.length :=
          A.steps_pos_lt hs₀ (dpRun_sound A tape s₀ c₀ hc)
        refine ⟨⟨p, hp_lt⟩, List.mem_finRange _, ?_⟩
        rw [dpTableLookup_eq_dpRun hq A tape s₀ c₀ hs₀, hc]
        rfl
  | rem + 1, offset => by
      have ih := dpDirectLoop_iff hq A tape s₀ c₀ hs₀ rem (offset + 1)
      have hnxt : dpTableNext qs A tape (dpTableRun qs A tape s₀ c₀ offset) =
          dpTableRun qs A tape s₀ c₀ (offset + 1) := rfl
      simp only [dpDirectLoop, hnxt, Bool.or_eq_true]
      rw [ih]
      constructor
      · rintro (h0 | ⟨n, hn1, hn2, p, c_end, hc⟩)
        · have hbase := (dpDirectLoop_iff hq A tape s₀ c₀ hs₀ 0 offset).mp h0
          rcases hbase with ⟨n, hn1, hn2, p, c_end, hc⟩
          exact ⟨n, hn1, Nat.le_trans hn2 (Nat.le_add_right _ _), p, c_end, hc⟩
        · exact ⟨n, Nat.le_of_succ_le hn1, by omega, p, c_end, hc⟩
      · rintro ⟨n, hn1, hn2, p, c_end, hc⟩
        rcases Nat.eq_or_lt_of_le hn1 with rfl | hlt
        · left
          exact (dpDirectLoop_iff hq A tape s₀ c₀ hs₀ 0 offset).mpr
            ⟨offset, le_rfl, le_rfl, p, c_end, hc⟩
        · right
          exact ⟨n, Nat.succ_le_of_lt hlt, by omega, p, c_end, hc⟩

private def dpCycleAux [DecidableEq Q] [DecidableEq α] (qs : List Q)
    (A : TwoWayOCN Q α) (tape : List (TapeSym α)) (qp : Q × ℕ) (c₀ : ℕ) :
    List ((Q × Fin tape.length) × Option ℕ) → ℕ → Bool
  | _, 0 => false
  | tbl, rem + 1 =>
      let tbl' := dpTableNext qs A tape tbl
      (match tableLookup none tbl' qp with
       | some c₁ => decide (c₀ < c₁)
       | none => false) || dpCycleAux qs A tape qp c₀ tbl' rem

private theorem dpCycleAux_iff [DecidableEq Q] [DecidableEq α] {qs : List Q}
    (hq : ∀ q : Q, q ∈ qs) (A : TwoWayOCN Q α) (tape : List (TapeSym α))
    (qp : Q × ℕ) (c₀ : ℕ) (hqp : qp.2 < tape.length) :
    ∀ (rem offset : ℕ),
      dpCycleAux qs A tape qp c₀ (dpTableRun qs A tape qp c₀ offset) rem = true ↔
      ∃ k, offset < k ∧ k ≤ offset + rem ∧
        ∃ c₁, c₀ < c₁ ∧ dpRun qs A tape qp c₀ k qp = some c₁
  | 0, offset => by
      simp only [dpCycleAux, Bool.false_eq_true, false_iff]
      rintro ⟨k, hk1, hk2, _⟩; omega
  | rem + 1, offset => by
      have ih := dpCycleAux_iff hq A tape qp c₀ hqp rem (offset + 1)
      have hnxt : dpTableNext qs A tape (dpTableRun qs A tape qp c₀ offset) =
          dpTableRun qs A tape qp c₀ (offset + 1) := rfl
      simp only [dpCycleAux, hnxt, Bool.or_eq_true]
      rw [ih, dpTableLookup_eq_dpRun hq A tape qp c₀ hqp]
      constructor
      · rintro (hcur | ⟨k, hk1, hk2, c₁, hc₁, hdp⟩)
        · cases hrun : dpRun qs A tape qp c₀ (offset + 1) qp with
          | none => rw [hrun] at hcur; cases hcur
          | some c₁ =>
              rw [hrun] at hcur
              exact ⟨offset + 1, Nat.lt_succ_self _, by omega, c₁,
                of_decide_eq_true hcur, hrun⟩
        · exact ⟨k, Nat.lt_trans (Nat.lt_succ_self _) hk1, by omega, c₁, hc₁, hdp⟩
      · rintro ⟨k, hk1, hk2, c₁, hc₁, hdp⟩
        rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hk1) with rfl | hlt
        · left; rw [hdp]; exact decide_eq_true hc₁
        · right; exact ⟨k, hlt, by omega, c₁, hc₁, hdp⟩

private def dpCycleTableCheck [DecidableEq Q] [DecidableEq α] (qs : List Q)
    (A : TwoWayOCN Q α) (tape : List (TapeSym α))
    (tbl : List ((Q × Fin tape.length) × Option ℕ)) : Bool :=
  let N := tape.length * qs.length
  (qpList qs tape.length).any fun qp =>
    match tableLookup none tbl (qp.1, qp.2.val) with
    | none => false
    | some c₀ =>
        nfaReachesAccList qs A tape (qp.1, qp.2.val) &&
          dpCycleAux qs A tape (qp.1, qp.2.val) c₀ (dpTableInit qs tape.length (qp.1, qp.2.val) c₀) N

private def dpPosCycleLoop [DecidableEq Q] [DecidableEq α] (qs : List Q)
    (A : TwoWayOCN Q α) (tape : List (TapeSym α)) :
    List ((Q × Fin tape.length) × Option ℕ) → ℕ → Bool
  | tbl, 0 => dpCycleTableCheck qs A tape tbl
  | tbl, rem + 1 =>
      dpCycleTableCheck qs A tape tbl ||
        dpPosCycleLoop qs A tape (dpTableNext qs A tape tbl) rem

private theorem dpCycleTableCheck_iff [Fintype Q] [DecidableEq Q] [DecidableEq α] {qs : List Q}
    (hq : ∀ q : Q, q ∈ qs) (A : TwoWayOCN Q α) (tape : List (TapeSym α))
    (s₀ : Q × ℕ) (c_init : ℕ) (hs₀ : s₀.2 < tape.length) (i : ℕ) :
    dpCycleTableCheck qs A tape (dpTableRun qs A tape s₀ c_init i) = true ↔
    ∃ (q : Q) (pos c₀ k c₁ n₂ pos_end : ℕ),
      0 < k ∧ k ≤ tape.length * qs.length ∧ c₀ < c₁ ∧
      dpRun qs A tape s₀ c_init i (q, pos) = some c₀ ∧
      dpRun qs A tape (q, pos) c₀ k (q, pos) = some c₁ ∧
      A.TwoNFASteps tape n₂ (q, pos) (A.qacc, pos_end) := by
  unfold dpCycleTableCheck
  rw [List.any_eq_true]
  constructor
  · rintro ⟨qp, _, hqp⟩
    rw [dpTableLookup_eq_dpRun hq A tape s₀ c_init hs₀] at hqp
    cases hdp : dpRun qs A tape s₀ c_init i (qp.1, qp.2.val) with
    | none => rw [hdp] at hqp; cases hqp
    | some c₀ =>
        rw [hdp] at hqp
        rw [Bool.and_eq_true] at hqp
        obtain ⟨n₂, pos_end, hnfa⟩ := (nfaReachesAccList_iff hq A tape qp.2.isLt).mp hqp.1
        have hcyc0 :
            dpCycleAux qs A tape (qp.1, qp.2.val) c₀
              (dpTableRun qs A tape (qp.1, qp.2.val) c₀ 0)
              (tape.length * qs.length) = true := hqp.2
        obtain ⟨k, hk0, hkN, c₁, hc₁, hdpc⟩ :=
          (dpCycleAux_iff hq A tape (qp.1, qp.2.val) c₀ qp.2.isLt _ 0).mp hcyc0
        exact ⟨qp.1, qp.2.val, c₀, k, c₁, n₂, pos_end, hk0, by simpa using hkN, hc₁, hdp, hdpc,
          hnfa⟩
  · rintro ⟨q, pos, c₀, k, c₁, n₂, pos_end, hk0, hkN, hc₁, hdp, hdpc, hnfa⟩
    have hpos : pos < tape.length :=
      A.steps_pos_lt hs₀ (dpRun_sound A tape s₀ c_init hdp)
    refine ⟨(q, ⟨pos, hpos⟩), mem_qpList hq (q, ⟨pos, hpos⟩), ?_⟩
    rw [dpTableLookup_eq_dpRun hq A tape s₀ c_init hs₀, hdp]
    rw [Bool.and_eq_true]
    constructor
    · exact (nfaReachesAccList_iff hq A tape hpos).mpr ⟨n₂, pos_end, hnfa⟩
    · exact (dpCycleAux_iff hq A tape (q, pos) c₀ hpos _ 0).mpr
        ⟨k, hk0, by simpa using hkN, c₁, hc₁, hdpc⟩

private theorem dpPosCycleLoop_iff [Fintype Q] [DecidableEq Q] [DecidableEq α] {qs : List Q}
    (hq : ∀ q : Q, q ∈ qs) (A : TwoWayOCN Q α) (tape : List (TapeSym α))
    (s₀ : Q × ℕ) (c_init : ℕ) (hs₀ : s₀.2 < tape.length) :
    ∀ (rem offset : ℕ),
      dpPosCycleLoop qs A tape (dpTableRun qs A tape s₀ c_init offset) rem = true ↔
      ∃ (i : ℕ), offset ≤ i ∧ i ≤ offset + rem ∧
        ∃ (q : Q) (pos c₀ k c₁ n₂ pos_end : ℕ),
          0 < k ∧ k ≤ tape.length * qs.length ∧ c₀ < c₁ ∧
          dpRun qs A tape s₀ c_init i (q, pos) = some c₀ ∧
          dpRun qs A tape (q, pos) c₀ k (q, pos) = some c₁ ∧
          A.TwoNFASteps tape n₂ (q, pos) (A.qacc, pos_end)
  | 0, offset => by
      simp only [dpPosCycleLoop, dpCycleTableCheck_iff hq A tape s₀ c_init hs₀]
      constructor
      · intro h; exact ⟨offset, le_rfl, le_rfl, h⟩
      · rintro ⟨i, hi1, hi2, h⟩
        have hieq : i = offset := Nat.le_antisymm hi2 hi1
        subst hieq; exact h
  | rem + 1, offset => by
      have ih := dpPosCycleLoop_iff hq A tape s₀ c_init hs₀ rem (offset + 1)
      have hnxt : dpTableNext qs A tape (dpTableRun qs A tape s₀ c_init offset) =
          dpTableRun qs A tape s₀ c_init (offset + 1) := rfl
      simp only [dpPosCycleLoop, hnxt, Bool.or_eq_true,
        dpCycleTableCheck_iff hq A tape s₀ c_init hs₀]
      rw [ih]
      constructor
      · rintro (h0 | ⟨i, hi1, hi2, hrest⟩)
        · exact ⟨offset, le_rfl, Nat.le_add_right _ _, h0⟩
        · exact ⟨i, Nat.le_of_succ_le hi1, by omega, hrest⟩
      · rintro ⟨i, hi1, hi2, hrest⟩
        rcases Nat.eq_or_lt_of_le hi1 with rfl | hlt
        · left; exact hrest
        · right; exact ⟨i, Nat.succ_le_of_lt hlt, by omega, hrest⟩

/-- **`Theorem 8` Computable DP Membership Decision Procedure (`dpDecide2OCNList`):**
takes an explicit complete state enumeration `qs : List Q` and decides whether `A.accepts w`
within `N = (w.length + 2) * qs.length` steps. -/
def dpDecide2OCNList [DecidableEq Q] [DecidableEq α] (qs : List Q)
    (A : TwoWayOCN Q α) (w : List α) : Bool :=
  let tape := fullTape w
  let N := tape.length * qs.length
  let initTbl := dpTableInit qs tape.length (A.qinit, 0) 0
  dpDirectLoop qs A tape initTbl N || dpPosCycleLoop qs A tape initTbl N

/-- **`Theorem 8` `Fintype`-Indexed Membership Decision Procedure (`dpDecide2OCN`):**
instantiates `dpDecide2OCNList` on `(Finset.univ : Finset Q).toList`. -/
noncomputable def dpDecide2OCN [Fintype Q] [DecidableEq Q] [DecidableEq α]
    (A : TwoWayOCN Q α) (w : List α) : Bool :=
  dpDecide2OCNList (Finset.univ : Finset Q).toList A w

/-- **`Theorem 8` Soundness and Completeness for `dpDecide2OCNList`:**
for any complete enumeration `qs` (`∀ q, q ∈ qs`), `dpDecide2OCNList qs A w = true ↔ A.accepts w`. -/
theorem dpDecide2OCNList_iff [Fintype Q] [DecidableEq Q] [DecidableEq α] {qs : List Q}
    (hq : ∀ q : Q, q ∈ qs) (A : TwoWayOCN Q α) (w : List α) :
    dpDecide2OCNList qs A w = true ↔ A.accepts w := by
  let tape := fullTape w
  have hs0 : ((A.qinit, 0) : Q × ℕ).2 < tape.length := by simp [tape]
  have hcard : Fintype.card Q ≤ qs.length := card_le_length_of_mem hq
  unfold dpDecide2OCNList
  dsimp only
  have hinit : dpTableInit qs tape.length (A.qinit, 0) 0 =
      dpTableRun qs A tape (A.qinit, 0) 0 0 := rfl
  rw [hinit, Bool.or_eq_true,
    dpDirectLoop_iff hq A tape (A.qinit, 0) 0 hs0 _ 0,
    dpPosCycleLoop_iff hq A tape (A.qinit, 0) 0 hs0 _ 0]
  constructor
  · rintro (⟨n, _, _, p, c_end, hdp⟩ | ⟨i, _, _, q, pos, c₀, k, c₁, n₂, pos_end,
        _, _, hlt, hpref, hcyc, hnfa⟩)
    · exact ⟨n, ⟨A.qacc, c_end, p⟩, dpRun_sound A tape (A.qinit, 0) 0 hdp, rfl⟩
    · exact accepts_of_pos_cycle_and_twoNFA
        (dpRun_sound A tape (A.qinit, 0) 0 hpref)
        hlt
        (dpRun_sound A tape (q, pos) c₀ hcyc)
        hnfa
  · intro hacc
    rcases minimal_accept_dichotomy A w hacc with
      ⟨n, hn, c_end, hsteps, hq_acc⟩ |
      ⟨i, k, n₂, q, c₀, c₁, pos, pos_end, hik, hk, hlt, _, hpref, hcyc, hnfa⟩
    · left
      obtain ⟨c', _, hdp⟩ := dpRun_complete hq A tape (A.qinit, 0) 0 hsteps
      rw [hq_acc] at hdp
      have hn' : n ≤ (fullTape w).length * qs.length :=
        le_trans hn (Nat.mul_le_mul_left _ hcard)
      exact ⟨n, Nat.zero_le n, by simpa [tape] using hn', c_end.pos, c', hdp⟩
    · right
      obtain ⟨c₀', hc₀', hdp₀⟩ := dpRun_complete hq A tape (A.qinit, 0) 0 hpref
      have hshift : A.Steps (fullTape w) k ⟨q, c₀', pos⟩ ⟨q, c₁ + (c₀' - c₀), pos⟩ := by
        have hs := A.steps_shiftCounter hcyc (c₀' - c₀)
        have hsum : c₀ + (c₀' - c₀) = c₀' := Nat.add_sub_of_le hc₀'
        simpa [hsum] using hs
      obtain ⟨c₁', hc₁', hdp₁⟩ := dpRun_complete hq A tape (q, pos) c₀' hshift
      dsimp only at hc₀' hc₁'
      have hc_lt : c₀' < c₁' := by omega
      have hN : (fullTape w).length * Fintype.card Q ≤ (fullTape w).length * qs.length :=
        Nat.mul_le_mul_left _ hcard
      have hik' : i + k ≤ (fullTape w).length * qs.length := le_trans hik hN
      exact ⟨i, Nat.zero_le i, by simpa using le_trans (Nat.le_add_right i k) hik',
        q, pos, c₀', k, c₁', n₂, pos_end, hk, le_trans (Nat.le_add_left k i) hik',
        hc_lt, hdp₀, hdp₁, hnfa⟩

/-- **`Theorem 8` Exact Soundness and Completeness (`dpDecide2OCN`):**
for any `2-OCN` `A` over finite `Q` and input `w`, `dpDecide2OCN A w = true ↔ A.accepts w`. -/
theorem thm8_dp_membership_iff [Fintype Q] [DecidableEq Q] [DecidableEq α]
    (A : TwoWayOCN Q α) (w : List α) :
    dpDecide2OCN A w = true ↔ A.accepts w :=
  dpDecide2OCNList_iff (fun q => Finset.mem_toList.mpr (Finset.mem_univ q)) A w

/-- Exact transition-evaluation work bound executed by `dpDecide2OCN A w`. -/
def dpDecideWorkOps [Fintype Q] (A : TwoWayOCN Q α) (w : List α) : ℕ :=
  let len := (fullTape w).length
  let N := len * Fintype.card Q
  let M := A.trans.length
  let stepCost := N * (N * M + 1)
  let nfaCost := N * stepCost + len
  let cycleCost := N * stepCost
  (N + 1) * (stepCost + len) + (N + 1) * (stepCost + N * (nfaCost + cycleCost))

/-- **`Theorem 8` Explicit Polynomial-Time Work Bound:**
the operation count `dpDecideWorkOps A w` is bounded by an explicit degree-5 polynomial in
`w.length + 2`, `Fintype.card Q + 1`, and `A.trans.length + 1`. -/
theorem thm8_dp_polytime_bound [Fintype Q] (A : TwoWayOCN Q α) (w : List α) :
    dpDecideWorkOps A w ≤
      16 * (w.length + 2) ^ 5 * (Fintype.card Q + 1) ^ 5 * (A.trans.length + 1) := by
  let L := w.length + 2
  let Q₀ := Fintype.card Q + 1
  let M₀ := A.trans.length + 1
  have hlen : (fullTape w).length = L := by simp [L]
  have hL1 : 1 ≤ L := by omega
  have hQ1 : 1 ≤ Q₀ := by omega
  have hM1 : 1 ≤ M₀ := by omega
  let N := L * Fintype.card Q
  have hNQ : N ≤ L * Q₀ := Nat.mul_le_mul_left L (Nat.le_succ _)
  have h1LQ : 1 ≤ L * Q₀ := by nlinarith
  have hN1 : N + 1 ≤ 2 * (L * Q₀) := by omega
  have hStep : N * (N * A.trans.length + 1) ≤ (L * Q₀) ^ 2 * M₀ := by
    have h1 : N * A.trans.length + 1 ≤ L * Q₀ * M₀ := by
      have hm : N * A.trans.length ≤ (L * Q₀) * A.trans.length :=
        Nat.mul_le_mul_right _ hNQ
      calc
        N * A.trans.length + 1 ≤ (L * Q₀) * A.trans.length + L * Q₀ := Nat.add_le_add hm h1LQ
        _ = L * Q₀ * M₀ := by simp [M₀, Nat.mul_add]
    calc
      N * (N * A.trans.length + 1) ≤ (L * Q₀) * (L * Q₀ * M₀) := Nat.mul_le_mul hNQ h1
      _ = (L * Q₀) ^ 2 * M₀ := by ring
  have hL_pow : L ≤ (L * Q₀) ^ 2 * M₀ := by
    have hLQ : L ≤ L * Q₀ := Nat.le_mul_of_pos_right L hQ1
    have hLQ2 : L * Q₀ ≤ (L * Q₀) ^ 2 := by nlinarith
    have hLQ2M : (L * Q₀) ^ 2 ≤ (L * Q₀) ^ 2 * M₀ := Nat.le_mul_of_pos_right _ hM1
    exact le_trans hLQ (le_trans hLQ2 hLQ2M)
  have hCyc : N * (N * (N * A.trans.length + 1)) ≤ (L * Q₀) ^ 3 * M₀ := by
    calc
      N * (N * (N * A.trans.length + 1)) ≤ (L * Q₀) * ((L * Q₀) ^ 2 * M₀) :=
        Nat.mul_le_mul hNQ hStep
      _ = (L * Q₀) ^ 3 * M₀ := by ring
  have hNfa : N * (N * (N * A.trans.length + 1)) + L ≤ 2 * ((L * Q₀) ^ 3 * M₀) := by
    have h2 : L ≤ (L * Q₀) ^ 3 * M₀ := by
      have hsq : (L * Q₀) ^ 2 * M₀ ≤ (L * Q₀) ^ 3 * M₀ := by nlinarith
      exact le_trans hL_pow hsq
    calc
      N * (N * (N * A.trans.length + 1)) + L
          ≤ (L * Q₀) ^ 3 * M₀ + (L * Q₀) ^ 3 * M₀ := Nat.add_le_add hCyc h2
      _ = 2 * ((L * Q₀) ^ 3 * M₀) := by ring
  have hsq4 : (L * Q₀) ^ 2 * M₀ ≤ (L * Q₀) ^ 4 * M₀ := by
    have hpow : (L * Q₀) ^ 2 ≤ (L * Q₀) ^ 4 := by
      calc
        (L * Q₀) ^ 2 = (L * Q₀) ^ 2 * 1 := by ring
        _ ≤ (L * Q₀) ^ 2 * (L * Q₀) ^ 2 := Nat.mul_le_mul_left _ (by nlinarith)
        _ = (L * Q₀) ^ 4 := by ring
    exact Nat.mul_le_mul_right M₀ hpow
  have hMid :
      N * (N * A.trans.length + 1) +
          N * ((N * (N * (N * A.trans.length + 1)) + L) + N * (N * (N * A.trans.length + 1))) ≤
        4 * ((L * Q₀) ^ 4 * M₀) := by
    have hSum : (N * (N * (N * A.trans.length + 1)) + L) + N * (N * (N * A.trans.length + 1)) ≤
        3 * ((L * Q₀) ^ 3 * M₀) := by
      calc
        _ ≤ 2 * ((L * Q₀) ^ 3 * M₀) + (L * Q₀) ^ 3 * M₀ := Nat.add_le_add hNfa hCyc
        _ = 3 * ((L * Q₀) ^ 3 * M₀) := by ring
    have hMul : N * ((N * (N * (N * A.trans.length + 1)) + L) + N * (N * (N * A.trans.length + 1))) ≤
        3 * ((L * Q₀) ^ 4 * M₀) := by
      calc
        N * _ ≤ (L * Q₀) * (3 * ((L * Q₀) ^ 3 * M₀)) := Nat.mul_le_mul hNQ hSum
        _ = 3 * ((L * Q₀) ^ 4 * M₀) := by ring
    have hStep4 : N * (N * A.trans.length + 1) ≤ (L * Q₀) ^ 4 * M₀ := le_trans hStep hsq4
    calc
      _ ≤ (L * Q₀) ^ 4 * M₀ + 3 * ((L * Q₀) ^ 4 * M₀) := Nat.add_le_add hStep4 hMul
      _ = 4 * ((L * Q₀) ^ 4 * M₀) := by ring
  have hPart1 : (N + 1) * (N * (N * A.trans.length + 1) + L) ≤ 4 * ((L * Q₀) ^ 5 * M₀) := by
    have hS1 : N * (N * A.trans.length + 1) + L ≤ 2 * ((L * Q₀) ^ 4 * M₀) := by
      have h1 : N * (N * A.trans.length + 1) ≤ (L * Q₀) ^ 4 * M₀ := le_trans hStep hsq4
      have h2 : L ≤ (L * Q₀) ^ 4 * M₀ := le_trans hL_pow hsq4
      calc
        _ ≤ (L * Q₀) ^ 4 * M₀ + (L * Q₀) ^ 4 * M₀ := Nat.add_le_add h1 h2
        _ = 2 * ((L * Q₀) ^ 4 * M₀) := by ring
    calc
      (N + 1) * (N * (N * A.trans.length + 1) + L)
          ≤ (2 * (L * Q₀)) * (2 * ((L * Q₀) ^ 4 * M₀)) := Nat.mul_le_mul hN1 hS1
      _ = 4 * ((L * Q₀) ^ 5 * M₀) := by ring
  have hPart2 :
      (N + 1) * (N * (N * A.trans.length + 1) +
        N * ((N * (N * (N * A.trans.length + 1)) + L) + N * (N * (N * A.trans.length + 1)))) ≤
        8 * ((L * Q₀) ^ 5 * M₀) := by
    calc
      (N + 1) * _ ≤ (2 * (L * Q₀)) * (4 * ((L * Q₀) ^ 4 * M₀)) := Nat.mul_le_mul hN1 hMid
      _ = 8 * ((L * Q₀) ^ 5 * M₀) := by ring
  unfold dpDecideWorkOps
  dsimp only
  rw [hlen]
  calc
    (N + 1) * (N * (N * A.trans.length + 1) + L) +
        (N + 1) * (N * (N * A.trans.length + 1) +
          N * ((N * (N * (N * A.trans.length + 1)) + L) + N * (N * (N * A.trans.length + 1))))
        ≤ 4 * ((L * Q₀) ^ 5 * M₀) + 8 * ((L * Q₀) ^ 5 * M₀) := Nat.add_le_add hPart1 hPart2
    _ ≤ 16 * L ^ 5 * Q₀ ^ 5 * M₀ := by
        have hEq : 4 * ((L * Q₀) ^ 5 * M₀) + 8 * ((L * Q₀) ^ 5 * M₀) =
            12 * L ^ 5 * Q₀ ^ 5 * M₀ := by ring
        rw [hEq]
        nlinarith

/-- Input alphabet `{a, b}` for `Fig. 4`. -/
inductive Fig4Sym where
  | a
  | b
  deriving DecidableEq, Repr

/-- Explicit `3`-state `2-OCN` `A_k` from `Fig. 4` whose shortest accepting run on `[.a, .b]` has
length `2^k + 3` for `k ≥ 1` (`3` for `k = 0`). -/
def fig4Net (k : ℕ) : TwoWayOCN (Fin 3) Fig4Sym where
  qinit := 0
  qacc := 2
  trans :=
    [ (0, .leftEnd, 1, .R, 0)
    , (0, .sym .a, 1, .L, 0)
    , (0, .sym .a, 0, .R, 1)
    , (1, .sym .b, -((2 ^ k : ℕ) : ℤ), .R, 2)
    ]

/-- `fig4Net k` is endmarker well-formed. -/
theorem fig4Net_wellFormed (k : ℕ) : (fig4Net k).IsWellFormed := by
  intro q σ e d q' hmem
  simp only [fig4Net, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h
  · simp only [Prod.mk.injEq] at h
    rcases h with ⟨_, hσ, _, hd, _⟩
    subst hσ; subst hd
    refine ⟨fun _ => rfl, fun hR => ?_⟩; cases hR
  · simp only [Prod.mk.injEq] at h
    rcases h with ⟨_, hσ, _, _, _⟩
    subst hσ
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> cases h
  · simp only [Prod.mk.injEq] at h
    rcases h with ⟨_, hσ, _, _, _⟩
    subst hσ
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> cases h
  · simp only [Prod.mk.injEq] at h
    rcases h with ⟨_, hσ, _, _, _⟩
    subst hσ
    refine ⟨fun h => ?_, fun h => ?_⟩ <;> cases h

private theorem fig4_charge_run (k : ℕ) :
    ∀ m : ℕ, (fig4Net k).Steps (fullTape [.a, .b]) (2 * m + 1) ⟨0, 0, 0⟩ ⟨0, 2 * m + 1, 1⟩
  | 0 => by
      refine Steps.step ⟨by simp [fig4Net], by simp, 1, .R, ?_, rfl, rfl⟩ (Steps.refl _)
      have hsym0 : (fullTape [Fig4Sym.a, Fig4Sym.b])[0] = TapeSym.leftEnd := rfl
      simp [fig4Net, hsym0]
  | m + 1 => by
      have ih := fig4_charge_run k m
      have hbounceL :
          (fig4Net k).Step (fullTape [Fig4Sym.a, Fig4Sym.b]) ⟨0, 2 * m + 1, 1⟩ ⟨0, 2 * m + 2, 0⟩ := by
        refine ⟨by simp [fig4Net], by simp, 1, .L, ?_, by dsimp only; omega, rfl⟩
        have hsym1 : (fullTape [Fig4Sym.a, Fig4Sym.b])[1] = TapeSym.sym Fig4Sym.a := rfl
        simp [fig4Net, hsym1]
      have hbounceR :
          (fig4Net k).Step (fullTape [Fig4Sym.a, Fig4Sym.b]) ⟨0, 2 * m + 2, 0⟩ ⟨0, 2 * m + 3, 1⟩ := by
        refine ⟨by simp [fig4Net], by simp, 1, .R, ?_, by dsimp only; omega, rfl⟩
        have hsym0 : (fullTape [Fig4Sym.a, Fig4Sym.b])[0] = TapeSym.leftEnd := rfl
        simp [fig4Net, hsym0]
      have h2 : (fig4Net k).Steps (fullTape [.a, .b]) 2 ⟨0, 2 * m + 1, 1⟩ ⟨0, 2 * (m + 1) + 1, 1⟩ := by
        simpa [Nat.mul_add] using Steps.step hbounceL (Steps.step hbounceR (Steps.refl _))
      have hres := steps_trans ih h2
      simpa [Nat.mul_add, Nat.add_assoc] using hres

private def Fig4Inv (k n : ℕ) (c : OCNCfg (Fin 3)) : Prop :=
  match c.q.val with
  | 0 => c.pos ≤ 1 ∧ c.cnt ≤ n ∧ (c.pos + c.cnt) % 2 = 0
  | 1 => c.pos = 2 ∧ 2 ≤ n ∧ c.cnt + 1 ≤ n ∧ c.cnt % 2 = 1
  | _ => (k = 0 ∧ 3 ≤ n) ∨ (1 ≤ k ∧ 2 ^ k + 3 ≤ n)

private theorem fig4_inv_step (k n : ℕ) {c₁ c₂ : OCNCfg (Fin 3)}
    (hinv : Fig4Inv k n c₁) (hst : (fig4Net k).Step (fullTape [.a, .b]) c₁ c₂) :
    Fig4Inv k (n + 1) c₂ := by
  rcases hst with ⟨_, _, e, d, htr, hcnt, hmv⟩
  simp only [fig4Net, List.mem_cons, List.not_mem_nil, or_false] at htr
  rcases htr with h | h | h | h
  · simp only [Prod.mk.injEq] at h
    rcases h with ⟨hq1, hsym, he, hd, hq2⟩
    have hq0 : c₁.q.val = 0 := by rw [hq1]; rfl
    simp only [Fig4Inv, hq0] at hinv
    have hpos0 : c₁.pos = 0 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hinv.1 with h0 | h1
      · exact h0
      · exfalso
        have hsym1 : (fullTape [Fig4Sym.a, Fig4Sym.b])[1] = TapeSym.sym Fig4Sym.a := rfl
        simp only [h1] at hsym
        rw [hsym1] at hsym
        cases hsym
    have hmv' : c₂.pos = 1 := by
      simp only [hpos0, hd, movePos, fullTape] at hmv
      exact (Option.some.inj hmv).symm
    have hcnt' : c₂.cnt = c₁.cnt + 1 := by omega
    have hq2' : c₂.q.val = 0 := by rw [hq2]; rfl
    simp only [Fig4Inv, hq2', hmv', hcnt']
    omega
  · simp only [Prod.mk.injEq] at h
    rcases h with ⟨hq1, hsym, he, hd, hq2⟩
    have hq0 : c₁.q.val = 0 := by rw [hq1]; rfl
    simp only [Fig4Inv, hq0] at hinv
    have hpos1 : c₁.pos = 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hinv.1 with h0 | h1
      · exfalso
        have hsym0 : (fullTape [Fig4Sym.a, Fig4Sym.b])[0] = TapeSym.leftEnd := rfl
        simp only [h0] at hsym
        rw [hsym0] at hsym
        cases hsym
      · exact h1
    have hmv' : c₂.pos = 0 := by
      simp only [hpos1, hd, movePos] at hmv
      exact (Option.some.inj hmv).symm
    have hcnt' : c₂.cnt = c₁.cnt + 1 := by omega
    have hq2' : c₂.q.val = 0 := by rw [hq2]; rfl
    simp only [Fig4Inv, hq2', hmv', hcnt']
    omega
  · simp only [Prod.mk.injEq] at h
    rcases h with ⟨hq1, hsym, he, hd, hq2⟩
    have hq0 : c₁.q.val = 0 := by rw [hq1]; rfl
    simp only [Fig4Inv, hq0] at hinv
    have hpos1 : c₁.pos = 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hinv.1 with h0 | h1
      · exfalso
        have hsym0 : (fullTape [Fig4Sym.a, Fig4Sym.b])[0] = TapeSym.leftEnd := rfl
        simp only [h0] at hsym
        rw [hsym0] at hsym
        cases hsym
      · exact h1
    have hmv' : c₂.pos = 2 := by
      simp only [hpos1, hd, movePos, fullTape] at hmv
      exact (Option.some.inj hmv).symm
    have hcnt' : c₂.cnt = c₁.cnt := by omega
    have hq2' : c₂.q.val = 1 := by rw [hq2]; rfl
    have hpos_mod : (1 + c₁.cnt) % 2 = 0 := by simpa [hpos1] using hinv.2.2
    have hmod : c₁.cnt % 2 = 1 := by omega
    have hc_pos : 1 ≤ c₁.cnt := by omega
    have hn_pos : 1 ≤ n := le_trans hc_pos hinv.2.1
    simp only [Fig4Inv, hq2']
    exact ⟨hmv', by omega, by rw [hcnt']; omega, by rw [hcnt']; exact hmod⟩
  · simp only [Prod.mk.injEq] at h
    rcases h with ⟨hq1, _, he, _, hq2⟩
    have hq1' : c₁.q.val = 1 := by rw [hq1]; rfl
    simp only [Fig4Inv, hq1'] at hinv
    have hge : 2 ^ k ≤ c₁.cnt := by omega
    have hq2' : c₂.q.val = 2 := by rw [hq2]; rfl
    simp only [Fig4Inv, hq2']
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · left; omega
    · right
      have heven : 2 ^ k % 2 = 0 := by
        obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
        simp [Nat.pow_succ]
      omega

private theorem fig4_inv_preserved (k : ℕ) :
    ∀ (n : ℕ) (c : OCNCfg (Fin 3)),
      (fig4Net k).Steps (fullTape [.a, .b]) n ⟨0, 0, 0⟩ c → Fig4Inv k n c
  | 0, c, h => by cases h; simp [Fig4Inv]
  | n + 1, c, h => by
      obtain ⟨c_mid, h1, h2⟩ := steps_split h
      cases h2 with
      | step hlast htail =>
          cases htail
          exact fig4_inv_step k n (fig4_inv_preserved k n c_mid h1) hlast

/-- **`Fig. 4` Charging Lower Bound & Shortest Accepting Run Length:**
1. `fig4Net k` accepts `[.a, .b]`.
2. For `k = 0`, its shortest accepting run has length `3`.
3. For `k ≥ 1`, reaching the exit state-position `(0, 1)` with counter `≥ 2^k` requires at least
   `2^k + 1` prefix steps (achieved cleanly at `2^k + 1`), and its shortest accepting run has
   exact length `2^k + 3`. -/
theorem fig4Net_shortest_accept (k : ℕ) :
    (fig4Net k).accepts [.a, .b] ∧
    (k = 0 →
      (∃ c_end, (fig4Net k).Steps (fullTape [.a, .b]) 3 ⟨0, 0, 0⟩ c_end ∧ c_end.q = 2) ∧
      ∀ n c_end, (fig4Net k).Steps (fullTape [.a, .b]) n ⟨0, 0, 0⟩ c_end →
        c_end.q = 2 → 3 ≤ n) ∧
    (1 ≤ k →
      (∃ c_mid, (fig4Net k).Steps (fullTape [.a, .b]) (2 ^ k + 1) ⟨0, 0, 0⟩ c_mid ∧
        c_mid.q = 0 ∧ c_mid.pos = 1 ∧ 2 ^ k ≤ c_mid.cnt) ∧
      (∀ n c_mid, (fig4Net k).Steps (fullTape [.a, .b]) n ⟨0, 0, 0⟩ c_mid →
        c_mid.q = 0 → c_mid.pos = 1 → 2 ^ k ≤ c_mid.cnt → 2 ^ k + 1 ≤ n) ∧
      (∃ c_end, (fig4Net k).Steps (fullTape [.a, .b]) (2 ^ k + 3) ⟨0, 0, 0⟩ c_end ∧
        c_end.q = 2) ∧
      ∀ n c_end, (fig4Net k).Steps (fullTape [.a, .b]) n ⟨0, 0, 0⟩ c_end →
        c_end.q = 2 → 2 ^ k + 3 ≤ n) := by
  have hmk : ∀ m, 2 ^ k ≤ 2 * m + 1 →
      ∃ c_end, (fig4Net k).Steps (fullTape [.a, .b]) (2 * m + 3) ⟨0, 0, 0⟩ c_end ∧
        c_end.q = 2 := by
    intro m hm
    have h1 := fig4_charge_run k m
    have hs1 : (fig4Net k).Step (fullTape [Fig4Sym.a, Fig4Sym.b])
        ⟨0, 2 * m + 1, 1⟩ ⟨1, 2 * m + 1, 2⟩ := by
      refine ⟨by simp [fig4Net], by simp, 0, .R, ?_, by simp, rfl⟩
      have hsym : (fullTape [Fig4Sym.a, Fig4Sym.b])[1] = TapeSym.sym Fig4Sym.a := rfl
      simp [fig4Net, hsym]
    have hs2 : (fig4Net k).Step (fullTape [Fig4Sym.a, Fig4Sym.b]) ⟨1, 2 * m + 1, 2⟩
        ⟨2, 2 * m + 1 - 2 ^ k, 3⟩ := by
      refine ⟨by simp [fig4Net], by simp, -((2 ^ k : ℕ) : ℤ), .R, ?_, ?_, rfl⟩
      · have hsym : (fullTape [Fig4Sym.a, Fig4Sym.b])[2] = TapeSym.sym Fig4Sym.b := rfl
        simp [fig4Net, hsym]
      · dsimp only
        rw [Int.ofNat_sub hm]
        ring
    refine ⟨⟨2, 2 * m + 1 - 2 ^ k, 3⟩, ?_, rfl⟩
    simpa [Nat.add_assoc] using steps_trans h1 (Steps.step hs1 (Steps.step hs2 (Steps.refl _)))
  have hacc : (fig4Net k).accepts [.a, .b] := by
    obtain ⟨c_end, hst, hq⟩ := hmk (2 ^ k) (by omega)
    exact ⟨2 * 2 ^ k + 3, c_end, hst, hq⟩
  refine ⟨hacc, ?_, ?_⟩
  · rintro rfl
    refine ⟨?_, ?_⟩
    · simpa using hmk 0 (by simp)
    · intro n c_end hst hq
      have hinv := fig4_inv_preserved 0 n c_end hst
      have hqv : c_end.q.val = 2 := by rw [hq]; rfl
      simp only [Fig4Inv, hqv] at hinv
      rcases hinv with ⟨_, hn⟩ | ⟨h1, _⟩
      · exact hn
      · omega
  · intro hk
    obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hpow : 2 ^ (k' + 1) = 2 * 2 ^ k' := by simp [Nat.pow_succ, Nat.mul_comm]
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine ⟨⟨0, 2 * 2 ^ k' + 1, 1⟩, ?_, rfl, rfl, by rw [hpow]; exact Nat.le_succ _⟩
      simpa [hpow] using fig4_charge_run (k' + 1) (2 ^ k')
    · intro n c_mid hst hq hpos hcnt
      have hinv := fig4_inv_preserved (k' + 1) n c_mid hst
      have hqv : c_mid.q.val = 0 := by rw [hq]; rfl
      simp only [Fig4Inv, hqv, hpos] at hinv
      omega
    · simpa [hpow] using hmk (2 ^ k') (by omega)
    · intro n c_end hst hq
      have hinv := fig4_inv_preserved (k' + 1) n c_end hst
      have hqv : c_end.q.val = 2 := by rw [hq]; rfl
      simp only [Fig4Inv, hqv] at hinv
      rcases hinv with ⟨hk0, _⟩ | ⟨_, hn⟩
      · omega
      · exact hn

end DPMembership

/-! ## Section 2: Undecidability of `2-DOCN` Emptiness (`Theorem 3`) -/

section MinskyReduction

/-- Tape alphabet `{#, x, y}` used by `minskyTo2DOCN` for encoding two-counter machine runs. -/
inductive MinskySym where
  | hash
  | x
  | y
  deriving DecidableEq, Repr

/-- Register update tag between consecutive configurations in a Minsky trace. -/
inductive RegDelta where | same | inc | dec deriving DecidableEq, Repr

private def regDeltaEquivFin3 : RegDelta ≃ Fin 3 where
  toFun | .same => 0 | .inc => 1 | .dec => 2
  invFun i := match i.val with | 0 => .same | 1 => .inc | _ => .dec
  left_inv d := by cases d <;> rfl
  right_inv i := by rcases i with ⟨v, hv⟩; match v, hv with | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl

private instance : Fintype RegDelta := Fintype.ofEquiv (Fin 3) regDeltaEquivFin3.symm

/-- Micro-stages of the three-pass linear equality comparator checking `A + b_L = B + b_R`. -/
inductive CheckStage where
  | toLeftInit | toLeftHash | toLeftScan | p1Seg1 | p1Seg2 | p2Seg2
  | p2Seg1 | p3Skip1 | p3Skip2 | p3Seg2 | p3Seg1 | retToMid
  deriving DecidableEq, Repr

private def checkStageEquivFin12 : CheckStage ≃ Fin 12 where
  toFun
    | .toLeftInit => 0 | .toLeftHash => 1 | .toLeftScan => 2 | .p1Seg1 => 3
    | .p1Seg2 => 4 | .p2Seg2 => 5 | .p2Seg1 => 6 | .p3Skip1 => 7
    | .p3Skip2 => 8 | .p3Seg2 => 9 | .p3Seg1 => 10 | .retToMid => 11
  invFun i :=
    match i.val with
    | 0 => .toLeftInit | 1 => .toLeftHash | 2 => .toLeftScan | 3 => .p1Seg1
    | 4 => .p1Seg2 | 5 => .p2Seg2 | 6 => .p2Seg1 | 7 => .p3Skip1
    | 8 => .p3Skip2 | 9 => .p3Seg2 | 10 => .p3Seg1 | _ => .retToMid
  left_inv st := by cases st <;> rfl
  right_inv i := by
    rcases i with ⟨v, hv⟩
    match v, hv with
    | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl
    | 4, _ => rfl | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl
    | 8, _ => rfl | 9, _ => rfl | 10, _ => rfl | 11, _ => rfl

private instance : Fintype CheckStage := Fintype.ofEquiv (Fin 12) checkStageEquivFin12.symm

/-- Control states of `minskyTo2DOCN M` parameterized by program length `n = M.prog.length`. -/
inductive MinskyPhase (n : ℕ) where
  | syntaxInit
  | syntaxHash1
  | syntaxHash2
  | syntaxSegStart
  | syntaxInX
  | syntaxInY
  | syntaxRewind
  | syntaxStart1
  | syntaxStart2
  | acc
  | dispatch (pc : Fin (n + 1))
  | probeHash (r : Fin 2) (z s : Fin (n + 1))
  | probeScan (r : Fin 2) (seen : Bool) (z s : Fin (n + 1))
  | probeRet (dx dy : RegDelta) (nextPC : Fin (n + 1))
  | checkX (st : CheckStage) (dx dy : RegDelta) (nextPC : Fin (n + 1))
  | checkY (st : CheckStage) (dy : RegDelta) (nextPC : Fin (n + 1))
  | advance (nextPC : Fin (n + 1))
  deriving DecidableEq, Repr

private abbrev MinskyPhaseRep (n : ℕ) :=
  Fin 10 ⊕ Fin (n + 1) ⊕ (Fin 2 × Fin (n + 1) × Fin (n + 1)) ⊕
    (Fin 2 × Bool × Fin (n + 1) × Fin (n + 1)) ⊕ (RegDelta × RegDelta × Fin (n + 1)) ⊕
    (CheckStage × RegDelta × RegDelta × Fin (n + 1)) ⊕
    (CheckStage × RegDelta × Fin (n + 1)) ⊕ Fin (n + 1)

private def minskyPhaseEquivRep (n : ℕ) : MinskyPhase n ≃ MinskyPhaseRep n where
  toFun
    | .syntaxInit => Sum.inl 0
    | .syntaxHash1 => Sum.inl 1
    | .syntaxHash2 => Sum.inl 2
    | .syntaxSegStart => Sum.inl 3
    | .syntaxInX => Sum.inl 4
    | .syntaxInY => Sum.inl 5
    | .syntaxRewind => Sum.inl 6
    | .syntaxStart1 => Sum.inl 7
    | .syntaxStart2 => Sum.inl 8
    | .acc => Sum.inl 9
    | .dispatch pc => Sum.inr (Sum.inl pc)
    | .probeHash r z s => Sum.inr (Sum.inr (Sum.inl (r, z, s)))
    | .probeScan r b z s => Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, b, z, s))))
    | .probeRet dx dy pc => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (dx, dy, pc)))))
    | .checkX st dx dy pc =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (st, dx, dy, pc))))))
    | .checkY st dy pc =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (st, dy, pc)))))))
    | .advance pc =>
        Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr pc))))))
  invFun
    | Sum.inl i =>
        match i.val with
        | 0 => .syntaxInit | 1 => .syntaxHash1 | 2 => .syntaxHash2
        | 3 => .syntaxSegStart | 4 => .syntaxInX | 5 => .syntaxInY
        | 6 => .syntaxRewind | 7 => .syntaxStart1 | 8 => .syntaxStart2
        | _ => .acc
    | Sum.inr (Sum.inl pc) => .dispatch pc
    | Sum.inr (Sum.inr (Sum.inl (r, z, s))) => .probeHash r z s
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, b, z, s)))) => .probeScan r b z s
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (dx, dy, pc))))) => .probeRet dx dy pc
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (st, dx, dy, pc)))))) =>
        .checkX st dx dy pc
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (st, dy, pc))))))) =>
        .checkY st dy pc
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr pc)))))) => .advance pc
  left_inv q := by cases q <;> rfl
  right_inv x := by
    rcases x with i | pc | ⟨r, z, s⟩ | ⟨r, b, z, s⟩ | ⟨dx, dy, pc⟩ | ⟨st, dx, dy, pc⟩ |
      ⟨st, dy, pc⟩ | pc
    · rcases i with ⟨v, hv⟩
      match v, hv with
      | 0, _ => rfl | 1, _ => rfl | 2, _ => rfl | 3, _ => rfl | 4, _ => rfl
      | 5, _ => rfl | 6, _ => rfl | 7, _ => rfl | 8, _ => rfl | 9, _ => rfl
    all_goals rfl

private instance (n : ℕ) : Fintype (MinskyPhase n) :=
  Fintype.ofEquiv (MinskyPhaseRep n) (minskyPhaseEquivRep n).symm

/-- Clamped finite program-counter index in `Fin (M.prog.length + 1)`. -/
def toFinPC (M : Minsky2CM) (p : ℕ) : Fin (M.prog.length + 1) :=
  ⟨min p M.prog.length, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩

private theorem prog_getElem?_toFinPC (M : Minsky2CM) (p : ℕ) :
    M.prog[(toFinPC M p).val]? = M.prog[p]? := by
  unfold toFinPC; dsimp only
  by_cases hp : p < M.prog.length
  · rw [Nat.min_eq_left (Nat.le_of_lt hp)]
  · have hge : M.prog.length ≤ p := Nat.le_of_not_lt hp
    rw [Nat.min_eq_right hge, List.getElem?_eq_none (le_refl _), List.getElem?_eq_none hge]

/-- Unary configuration segment `x^a y^b #` representing `(x, y)` in a Minsky trace. -/
def segPair (xy : ℕ × ℕ) : List MinskySym := List.replicate xy.1 .x ++ List.replicate xy.2 .y ++ [.hash]

private def regSym (r : Fin 2) : MinskySym := if r = 0 then .x else .y

private def deltaP1 : RegDelta → ℤ | .same => 0 | .inc => 1 | .dec => -1

private def deltaP2 : RegDelta → ℤ | .same => 0 | .inc => -1 | .dec => 1

private def checkStageStep (r : Fin 2) (δ : RegDelta) :
    CheckStage → TapeSym MinskySym → Option (ℤ × Dir × Option CheckStage)
  | .toLeftInit, .sym _ => some (0, .L, some .toLeftHash)
  | .toLeftHash, .sym .hash => some (0, .L, some .toLeftScan)
  | .toLeftScan, .sym .x => some (0, .L, some .toLeftScan)
  | .toLeftScan, .sym .y => some (0, .L, some .toLeftScan)
  | .toLeftScan, .sym .hash => some (0, .R, some .p1Seg1)
  | .p1Seg1, .sym s =>
      if s = .hash then some (deltaP1 δ, .R, some .p1Seg2)
      else some (if s = regSym r then 1 else 0, .R, some .p1Seg1)
  | .p1Seg2, .sym s =>
      if s = .hash then some (0, .L, some .p2Seg2)
      else some (if s = regSym r then -1 else 0, .R, some .p1Seg2)
  | .p2Seg2, .sym s =>
      if s = .hash then some (deltaP2 δ, .L, some .p2Seg1)
      else some (if s = regSym r then 1 else 0, .L, some .p2Seg2)
  | .p2Seg1, .sym s =>
      if s = .hash then some (0, .R, some .p3Skip1)
      else some (if s = regSym r then -1 else 0, .L, some .p2Seg1)
  | .p3Skip1, .sym .x => some (0, .R, some .p3Skip1)
  | .p3Skip1, .sym .y => some (0, .R, some .p3Skip1)
  | .p3Skip1, .sym .hash => some (0, .R, some .p3Skip2)
  | .p3Skip2, .sym .x => some (0, .R, some .p3Skip2)
  | .p3Skip2, .sym .y => some (0, .R, some .p3Skip2)
  | .p3Skip2, .sym .hash => some (0, .L, some .p3Seg2)
  | .p3Seg2, .sym s =>
      if s = .hash then some (deltaP2 δ, .L, some .p3Seg1)
      else some (if s = regSym r then 1 else 0, .L, some .p3Seg2)
  | .p3Seg1, .sym s =>
      if s = .hash then some (0, .R, some .retToMid)
      else some (if s = regSym r then -1 else 0, .L, some .p3Seg1)
  | .retToMid, .sym .x => some (0, .R, some .retToMid)
  | .retToMid, .sym .y => some (0, .R, some .retToMid)
  | .retToMid, .sym .hash => some (0, .R, none)
  | _, _ => none

/-- Deterministic transition function of `minskyTo2DOCN M`. -/
def minskyStepFn (M : Minsky2CM) (q : MinskyPhase M.prog.length)
    (σ : TapeSym MinskySym) : Option (ℤ × Dir × MinskyPhase M.prog.length) :=
  match q, σ with
  | .syntaxInit, .leftEnd => some (0, .R, .syntaxHash1)
  | .syntaxHash1, .sym .hash => some (0, .R, .syntaxHash2)
  | .syntaxHash2, .sym .hash => some (0, .R, .syntaxSegStart)
  | .syntaxSegStart, .rightEnd => some (0, .L, .syntaxRewind)
  | .syntaxSegStart, .sym .x => some (0, .R, .syntaxInX)
  | .syntaxSegStart, .sym .y => some (0, .R, .syntaxInY)
  | .syntaxSegStart, .sym .hash => some (0, .R, .syntaxSegStart)
  | .syntaxInX, .sym .x => some (0, .R, .syntaxInX)
  | .syntaxInX, .sym .y => some (0, .R, .syntaxInY)
  | .syntaxInX, .sym .hash => some (0, .R, .syntaxSegStart)
  | .syntaxInY, .sym .y => some (0, .R, .syntaxInY)
  | .syntaxInY, .sym .hash => some (0, .R, .syntaxSegStart)
  | .syntaxRewind, .sym _ => some (0, .L, .syntaxRewind)
  | .syntaxRewind, .leftEnd => some (0, .R, .syntaxStart1)
  | .syntaxStart1, .sym .hash => some (0, .R, .syntaxStart2)
  | .syntaxStart2, .sym .hash => some (0, .R, .dispatch (toFinPC M 0))
  | .acc, _ => none
  | .dispatch pc, σ =>
      match M.prog[pc.val]? with
      | none => if σ = .rightEnd then some (0, .L, .acc) else none
      | some .halt => if σ = .rightEnd then some (0, .L, .acc) else none
      | some (.inc r next) =>
          match σ with
          | .sym _ =>
              let dx := if r = 0 then RegDelta.inc else RegDelta.same
              let dy := if r = 1 then RegDelta.inc else RegDelta.same
              some (0, .L, .checkX .toLeftHash dx dy (toFinPC M next))
          | _ => none
      | some (.decJump r z s) =>
          match σ with
          | .sym _ => some (0, .L, .probeHash r (toFinPC M z) (toFinPC M s))
          | _ => none
  | .probeHash r z s, .sym .hash => some (0, .L, .probeScan r false z s)
  | .probeScan r seen z s, .sym .x =>
      some (0, .L, .probeScan r (seen || decide (r = 0)) z s)
  | .probeScan r seen z s, .sym .y =>
      some (0, .L, .probeScan r (seen || decide (r = 1)) z s)
  | .probeScan r seen z s, .sym .hash =>
      if seen then
        let dx := if r = 0 then RegDelta.dec else RegDelta.same
        let dy := if r = 1 then RegDelta.dec else RegDelta.same
        some (0, .R, .probeRet dx dy s)
      else some (0, .R, .probeRet .same .same z)
  | .probeRet dx dy nextPC, .sym .x => some (0, .R, .probeRet dx dy nextPC)
  | .probeRet dx dy nextPC, .sym .y => some (0, .R, .probeRet dx dy nextPC)
  | .probeRet dx dy nextPC, .sym .hash => some (0, .R, .checkX .toLeftInit dx dy nextPC)
  | .checkX st dx dy nextPC, σ =>
      (checkStageStep 0 dx st σ).map fun (e, d, st') =>
        match st' with
        | some stNext => (e, d, .checkX stNext dx dy nextPC)
        | none => (e, d, .checkY .toLeftInit dy nextPC)
  | .checkY st dy nextPC, σ =>
      (checkStageStep 1 dy st σ).map fun (e, d, st') =>
        match st' with
        | some stNext => (e, d, .checkY stNext dy nextPC)
        | none => (e, d, .advance nextPC)
  | .advance nextPC, .sym .x => some (0, .R, .advance nextPC)
  | .advance nextPC, .sym .y => some (0, .R, .advance nextPC)
  | .advance nextPC, .sym .hash => some (0, .R, .dispatch nextPC)
  | _, _ => none

private def allTapeSyms : List (TapeSym MinskySym) := [.leftEnd, .rightEnd, .sym .hash, .sym .x, .sym .y]

private theorem mem_allTapeSyms (σ : TapeSym MinskySym) : σ ∈ allTapeSyms := by
  cases σ with | leftEnd | rightEnd => simp [allTapeSyms] | sym s => cases s <;> simp [allTapeSyms]

private def allRegDeltas : List RegDelta := [.same, .inc, .dec]

private theorem mem_allRegDeltas (d : RegDelta) : d ∈ allRegDeltas := by cases d <;> simp [allRegDeltas]

private def allCheckStages : List CheckStage :=
  [ .toLeftInit, .toLeftHash, .toLeftScan, .p1Seg1, .p1Seg2, .p2Seg2
  , .p2Seg1, .p3Skip1, .p3Skip2, .p3Seg2, .p3Seg1, .retToMid
  ]

private theorem mem_allCheckStages (st : CheckStage) : st ∈ allCheckStages := by
  cases st <;> simp [allCheckStages]

private def allMinskyPhases (n : ℕ) : List (MinskyPhase n) :=
  let pcs := List.finRange (n + 1)
  let r2 := List.finRange 2
  let bools := [false, true]
  [ .syntaxInit, .syntaxHash1, .syntaxHash2, .syntaxSegStart, .syntaxInX
  , .syntaxInY, .syntaxRewind, .syntaxStart1, .syntaxStart2, .acc
  ] ++
  pcs.map MinskyPhase.dispatch ++
  (r2.flatMap fun r => pcs.flatMap fun z => pcs.map fun s => MinskyPhase.probeHash r z s) ++
  (r2.flatMap fun r => bools.flatMap fun b => pcs.flatMap fun z => pcs.map fun s =>
    MinskyPhase.probeScan r b z s) ++
  (allRegDeltas.flatMap fun dx => allRegDeltas.flatMap fun dy => pcs.map fun pc =>
    MinskyPhase.probeRet dx dy pc) ++
  (allCheckStages.flatMap fun st => allRegDeltas.flatMap fun dx => allRegDeltas.flatMap fun dy =>
    pcs.map fun pc => MinskyPhase.checkX st dx dy pc) ++
  (allCheckStages.flatMap fun st => allRegDeltas.flatMap fun dy => pcs.map fun pc =>
    MinskyPhase.checkY st dy pc) ++
  pcs.map MinskyPhase.advance

private theorem mem_allMinskyPhases {n : ℕ} (q : MinskyPhase n) : q ∈ allMinskyPhases n := by
  cases q with
  | syntaxInit | syntaxHash1 | syntaxHash2 | syntaxSegStart | syntaxInX
  | syntaxInY | syntaxRewind | syntaxStart1 | syntaxStart2 | acc => simp [allMinskyPhases]
  | dispatch pc =>
      simp only [allMinskyPhases, List.mem_append, List.mem_map]
      left; left; left; left; left; left; right; exact ⟨pc, List.mem_finRange pc, rfl⟩
  | probeHash r z s =>
      simp only [allMinskyPhases, List.mem_append, List.mem_flatMap, List.mem_map]
      left; left; left; left; left; right
      exact ⟨r, List.mem_finRange r, z, List.mem_finRange z, s, List.mem_finRange s, rfl⟩
  | probeScan r b z s =>
      simp only [allMinskyPhases, List.mem_append, List.mem_flatMap, List.mem_map]
      left; left; left; left; right
      exact ⟨r, List.mem_finRange r, b, by cases b <;> simp,
        z, List.mem_finRange z, s, List.mem_finRange s, rfl⟩
  | probeRet dx dy pc =>
      simp only [allMinskyPhases, List.mem_append, List.mem_flatMap, List.mem_map]
      left; left; left; right
      exact ⟨dx, mem_allRegDeltas dx, dy, mem_allRegDeltas dy, pc, List.mem_finRange pc, rfl⟩
  | checkX st dx dy pc =>
      simp only [allMinskyPhases, List.mem_append, List.mem_flatMap, List.mem_map]
      left; left; right
      exact ⟨st, mem_allCheckStages st, dx, mem_allRegDeltas dx, dy, mem_allRegDeltas dy,
        pc, List.mem_finRange pc, rfl⟩
  | checkY st dy pc =>
      simp only [allMinskyPhases, List.mem_append, List.mem_flatMap, List.mem_map]
      left; right
      exact ⟨st, mem_allCheckStages st, dy, mem_allRegDeltas dy, pc, List.mem_finRange pc, rfl⟩
  | advance pc =>
      simp only [allMinskyPhases, List.mem_append, List.mem_map]
      right; exact ⟨pc, List.mem_finRange pc, rfl⟩

/-- **`Theorem 3` Reduction (`Minsky2CM` -> `2-DOCN`):**
deterministic endmarked `2-DOCN` accepting precisely valid halting trace words of `M` formatted
as `# # (x^* y^* #)^*`. -/
def minskyTo2DOCN (M : Minsky2CM) : TwoWayOCN (MinskyPhase M.prog.length) MinskySym where
  qinit := .syntaxInit
  qacc := .acc
  trans :=
    (allMinskyPhases M.prog.length).flatMap fun q =>
      allTapeSyms.filterMap fun σ =>
        (minskyStepFn M q σ).map fun edq' => (q, σ, edq'.1, edq'.2.1, edq'.2.2)

private theorem mem_minskyTo2DOCN_trans_iff (M : Minsky2CM)
    (q : MinskyPhase M.prog.length) (σ : TapeSym MinskySym)
    (e : ℤ) (d : Dir) (q' : MinskyPhase M.prog.length) :
    (q, σ, e, d, q') ∈ (minskyTo2DOCN M).trans ↔ minskyStepFn M q σ = some (e, d, q') := by
  unfold minskyTo2DOCN
  dsimp only
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨q₀, _, hfm⟩
    rw [List.mem_filterMap] at hfm
    rcases hfm with ⟨σ₀, _, hmap⟩
    cases hfn : minskyStepFn M q₀ σ₀ with
    | none => simp [hfn] at hmap
    | some v =>
        simp only [hfn, Option.map_some, Option.some.injEq] at hmap
        rcases Prod.mk.inj hmap with ⟨rfl, hrest⟩
        rcases Prod.mk.inj hrest with ⟨rfl, hrest2⟩
        rcases Prod.mk.inj hrest2 with ⟨rfl, hrest3⟩
        rcases Prod.mk.inj hrest3 with ⟨rfl, rfl⟩
        exact hfn
  · intro hfn
    refine ⟨q, mem_allMinskyPhases q, ?_⟩
    rw [List.mem_filterMap]
    exact ⟨σ, mem_allTapeSyms σ, by simp [hfn]⟩

/-- `minskyTo2DOCN M` is endmarker well-formed. -/
theorem minskyTo2DOCN_wellFormed (M : Minsky2CM) : (minskyTo2DOCN M).IsWellFormed := by
  intro q σ e d q' hmem
  rw [mem_minskyTo2DOCN_trans_iff] at hmem
  constructor
  · rintro rfl
    cases q with
    | syntaxInit => simp [minskyStepFn] at hmem; exact hmem.2.1.symm
    | syntaxRewind => simp [minskyStepFn] at hmem; exact hmem.2.1.symm
    | dispatch pc =>
        simp only [minskyStepFn] at hmem
        cases hprog : M.prog[pc.val]? with
        | none => simp [hprog] at hmem
        | some insn => cases insn <;> simp [hprog] at hmem
    | checkX st _ _ _ => cases st <;> simp [minskyStepFn, checkStageStep] at hmem
    | checkY st _ _ => cases st <;> simp [minskyStepFn, checkStageStep] at hmem
    | _ => simp [minskyStepFn] at hmem
  · rintro rfl
    cases q with
    | syntaxSegStart => simp [minskyStepFn] at hmem; exact hmem.2.1.symm
    | dispatch pc =>
        simp only [minskyStepFn] at hmem
        cases hprog : M.prog[pc.val]? with
        | none => simp [hprog] at hmem; exact hmem.2.1.symm
        | some insn =>
            cases insn with
            | halt => simp [hprog] at hmem; exact hmem.2.1.symm
            | inc _ _ => simp [hprog] at hmem
            | decJump _ _ _ => simp [hprog] at hmem
    | checkX st _ _ _ => cases st <;> simp [minskyStepFn, checkStageStep] at hmem
    | checkY st _ _ => cases st <;> simp [minskyStepFn, checkStageStep] at hmem
    | _ => simp [minskyStepFn] at hmem

/-- `minskyTo2DOCN M` is deterministic (`2-DOCN`). -/
theorem minskyTo2DOCN_isDeterministic (M : Minsky2CM) : (minskyTo2DOCN M).IsDeterministic := by
  intro q σ e₁ d₁ q₁ e₂ d₂ q₂ h1 h2
  rw [mem_minskyTo2DOCN_trans_iff] at h1 h2
  have h := h1.symm.trans h2
  exact Option.some.inj h

private def DetPathNoAcc {Q α : Type} [DecidableEq Q] [DecidableEq α]
    (A : TwoWayOCN Q α) (tape : List (TapeSym α)) (n : ℕ) (c₁ c₂ : OCNCfg Q) : Prop :=
  detRun (A.detStep tape) n c₁ = some c₂ ∧
    ∀ m < n, ∃ c, detRun (A.detStep tape) m c₁ = some c ∧ c.q ≠ A.qacc

private def DetStuckNoAcc {Q α : Type} [DecidableEq Q] [DecidableEq α]
    (A : TwoWayOCN Q α) (tape : List (TapeSym α)) (c₁ : OCNCfg Q) : Prop :=
  ∃ n, detRun (A.detStep tape) n c₁ = none ∧
    ∀ m < n, ∃ c, detRun (A.detStep tape) m c₁ = some c ∧ c.q ≠ A.qacc

private theorem detPath_refl {Q α : Type} [DecidableEq Q] [DecidableEq α]
    (A : TwoWayOCN Q α) (tape : List (TapeSym α)) (c : OCNCfg Q) :
    DetPathNoAcc A tape 0 c c :=
  ⟨rfl, fun _ hm => by omega⟩

private theorem detPath_step {Q α : Type} [DecidableEq Q] [DecidableEq α]
    {A : TwoWayOCN Q α} {tape : List (TapeSym α)} {c₁ c₂ : OCNCfg Q}
    (hne : c₁.q ≠ A.qacc) (hstep : A.detStep tape c₁ = some c₂) :
    DetPathNoAcc A tape 1 c₁ c₂ := by
  refine ⟨by simp [detRun, hstep], fun m hm => ?_⟩
  have hm0 : m = 0 := by omega
  subst hm0
  exact ⟨c₁, rfl, hne⟩

private theorem detPath_trans {Q α : Type} [DecidableEq Q] [DecidableEq α]
    {A : TwoWayOCN Q α} {tape : List (TapeSym α)} {n₁ n₂ : ℕ} {c₁ c₂ c₃ : OCNCfg Q}
    (h1 : DetPathNoAcc A tape n₁ c₁ c₂) (h2 : DetPathNoAcc A tape n₂ c₂ c₃) :
    DetPathNoAcc A tape (n₁ + n₂) c₁ c₃ := by
  refine ⟨?_, ?_⟩
  · rw [detRun_add, h1.1]; exact h2.1
  · intro m hm
    by_cases hlt : m < n₁
    · exact h1.2 m hlt
    · have hge : n₁ ≤ m := Nat.le_of_not_lt hlt
      have hm_sub : m - n₁ < n₂ := by omega
      have heq : m = n₁ + (m - n₁) := by omega
      rw [heq, detRun_add, h1.1]
      exact h2.2 (m - n₁) hm_sub

private theorem detPath_trans_stuck {Q α : Type} [DecidableEq Q] [DecidableEq α]
    {A : TwoWayOCN Q α} {tape : List (TapeSym α)} {n₁ : ℕ} {c₁ c₂ : OCNCfg Q}
    (h1 : DetPathNoAcc A tape n₁ c₁ c₂) (h2 : DetStuckNoAcc A tape c₂) :
    DetStuckNoAcc A tape c₁ := by
  rcases h2 with ⟨n₂, hnone, hlt⟩
  refine ⟨n₁ + n₂, ?_, ?_⟩
  · rw [detRun_add, h1.1]; exact hnone
  · intro m hm
    by_cases hlt₁ : m < n₁
    · exact h1.2 m hlt₁
    · have hge : n₁ ≤ m := Nat.le_of_not_lt hlt₁
      have hm_sub : m - n₁ < n₂ := by omega
      have heq : m = n₁ + (m - n₁) := by omega
      rw [heq, detRun_add, h1.1]
      exact hlt (m - n₁) hm_sub

private theorem detStuck_zero {Q α : Type} [DecidableEq Q] [DecidableEq α]
    {A : TwoWayOCN Q α} {tape : List (TapeSym α)} {c₁ : OCNCfg Q}
    (hne : c₁.q ≠ A.qacc) (hnone : A.detStep tape c₁ = none) :
    DetStuckNoAcc A tape c₁ :=
  ⟨1, by simp [detRun, hnone], fun m hm => by
    have : m = 0 := by omega
    subst this
    exact ⟨c₁, rfl, hne⟩⟩

private theorem detStuck_not_reaches_acc {Q α : Type} [DecidableEq Q] [DecidableEq α]
    {A : TwoWayOCN Q α} (hdet : A.IsDeterministic) {tape : List (TapeSym α)}
    {c₁ : OCNCfg Q} (hstuck : DetStuckNoAcc A tape c₁) :
    ∀ {n : ℕ} {c_end : OCNCfg Q}, A.Steps tape n c₁ c_end → c_end.q ≠ A.qacc := by
  intro n c_end hsteps
  have hrun := (A.steps_iff_detRun hdet tape n c₁ c_end).mp hsteps
  rcases hstuck with ⟨k, hnone, hnoacc⟩
  by_cases hlt : n < k
  · obtain ⟨c, hc, hne⟩ := hnoacc n hlt
    rw [hc] at hrun
    cases Option.some.inj hrun
    exact hne
  · have hge : k ≤ n := Nat.le_of_not_lt hlt
    have heq : n = k + (n - k) := by omega
    rw [heq, detRun_add, hnone] at hrun
    simp only [Option.bind_none] at hrun
    cases hrun

private theorem detPath_strip_prefix {Q α : Type} [DecidableEq Q] [DecidableEq α]
    {A : TwoWayOCN Q α} (hdet : A.IsDeterministic) {tape : List (TapeSym α)}
    {n₁ T : ℕ} {c₀ c_mid c_end : OCNCfg Q}
    (hpref : DetPathNoAcc A tape n₁ c₀ c_mid)
    (hsteps : A.Steps tape T c₀ c_end)
    (hacc : c_end.q = A.qacc) :
    n₁ ≤ T ∧ A.Steps tape (T - n₁) c_mid c_end := by
  have hrun := (A.steps_iff_detRun hdet tape T c₀ c_end).mp hsteps
  by_cases hlt : T < n₁
  · exfalso
    obtain ⟨c, hc, hne⟩ := hpref.2 T hlt
    rw [hc] at hrun
    cases Option.some.inj hrun
    exact hne hacc
  · have hge : n₁ ≤ T := Nat.le_of_not_lt hlt
    refine ⟨hge, ?_⟩
    have heq : T = n₁ + (T - n₁) := by omega
    rw [heq, detRun_add, hpref.1] at hrun
    exact (A.steps_iff_detRun hdet tape (T - n₁) c_mid c_end).mpr hrun

private theorem minsky_detStep_cfg (M : Minsky2CM) (tape : List (TapeSym MinskySym))
    (q q' : MinskyPhase M.prog.length) (c c' pos pos' : ℕ) (hq : q ≠ .acc)
    (hp : pos < tape.length) {e : ℤ} {d : Dir}
    (hfn : minskyStepFn M q (tape[pos]'hp) = some (e, d, q'))
    (hc : (c : ℤ) + e = (c' : ℤ)) (hmv : movePos tape.length pos d = some pos') :
    (minskyTo2DOCN M).detStep tape ⟨q, c, pos⟩ = some ⟨q', c', pos'⟩ :=
  ((minskyTo2DOCN M).step_iff_detStep (minskyTo2DOCN_isDeterministic M) tape ⟨q, c, pos⟩
    ⟨q', c', pos'⟩).mp ⟨hq, hp, e, d,
    (mem_minskyTo2DOCN_trans_iff M q (tape[pos]'hp) e d q').mpr hfn, hc, hmv⟩

private theorem minsky_step_one (M : Minsky2CM) (tape : List (TapeSym MinskySym))
    (q q' : MinskyPhase M.prog.length) (c c' pos pos' : ℕ) (hq : q ≠ .acc)
    (hp : pos < tape.length) {e : ℤ} {d : Dir}
    (hfn : minskyStepFn M q (tape[pos]'hp) = some (e, d, q'))
    (hc : (c : ℤ) + e = (c' : ℤ)) (hmv : movePos tape.length pos d = some pos') :
    DetPathNoAcc (minskyTo2DOCN M) tape 1 ⟨q, c, pos⟩ ⟨q', c', pos'⟩ :=
  detPath_step (by simpa [minskyTo2DOCN] using hq)
    (minsky_detStep_cfg M tape q q' c c' pos pos' hq hp hfn hc hmv)

private theorem minsky_detStep_none_of_neg (M : Minsky2CM) (tape : List (TapeSym MinskySym))
    {c : OCNCfg (MinskyPhase M.prog.length)} (_hacc : c.q ≠ .acc)
    {hp : c.pos < tape.length} {e : ℤ} {d : Dir} {q' : MinskyPhase M.prog.length}
    (hfn : minskyStepFn M c.q (tape[c.pos]'hp) = some (e, d, q'))
    (hneg : (c.cnt : ℤ) + e < 0) :
    (minskyTo2DOCN M).detStep tape c = none := by
  cases hdet : (minskyTo2DOCN M).detStep tape c with
  | none => rfl
  | some c' =>
      exfalso
      obtain ⟨_, hp', e', d', htr', hc', _⟩ :=
        ((minskyTo2DOCN M).step_iff_detStep (minskyTo2DOCN_isDeterministic M) tape c c').mpr hdet
      rw [mem_minskyTo2DOCN_trans_iff] at htr'
      have heq := htr'.symm.trans hfn
      cases Option.some.inj heq
      omega

private theorem minsky_detStep_none_of_none (M : Minsky2CM) (tape : List (TapeSym MinskySym))
    {c : OCNCfg (MinskyPhase M.prog.length)} (_hacc : c.q ≠ .acc)
    {hp : c.pos < tape.length}
    (hfn : minskyStepFn M c.q (tape[c.pos]'hp) = none) :
    (minskyTo2DOCN M).detStep tape c = none := by
  cases hdet : (minskyTo2DOCN M).detStep tape c with
  | none => rfl
  | some c' =>
      exfalso
      obtain ⟨_, hp', e', d', htr', _, _⟩ :=
        ((minskyTo2DOCN M).step_iff_detStep (minskyTo2DOCN_isDeterministic M) tape c c').mpr hdet
      rw [mem_minskyTo2DOCN_trans_iff, hfn] at htr'
      cases htr'

private theorem detPath_iterate_step {Q α : Type} [DecidableEq Q] [DecidableEq α]
    (A : TwoWayOCN Q α) (tape : List (TapeSym α)) (cfg : ℕ → OCNCfg Q) :
    ∀ m : ℕ,
      (∀ i < m, (cfg i).q ≠ A.qacc) →
      (∀ i < m, A.detStep tape (cfg i) = some (cfg (i + 1))) →
      DetPathNoAcc A tape m (cfg 0) (cfg m)
  | 0, _, _ => detPath_refl A tape (cfg 0)
  | m + 1, hne, hst =>
      detPath_trans
        (detPath_iterate_step A tape cfg m
          (fun i hi => hne i (Nat.lt_succ_of_lt hi))
          (fun i hi => hst i (Nat.lt_succ_of_lt hi)))
        (detPath_step (hne m (Nat.lt_succ_self m)) (hst m (Nat.lt_succ_self m)))

private theorem detPath_iterate_stuck {Q α : Type} [DecidableEq Q] [DecidableEq α]
    (A : TwoWayOCN Q α) (tape : List (TapeSym α)) (cfg : ℕ → OCNCfg Q) (k : ℕ)
    (hne : ∀ i ≤ k, (cfg i).q ≠ A.qacc)
    (hstep : ∀ i < k, A.detStep tape (cfg i) = some (cfg (i + 1)))
    (hnone : A.detStep tape (cfg k) = none) :
    DetStuckNoAcc A tape (cfg 0) :=
  detPath_trans_stuck
    (detPath_iterate_step A tape cfg k
      (fun i hi => hne i (Nat.le_of_lt hi)) hstep)
    (detStuck_zero (hne k le_rfl) hnone)

private theorem fullTape_getElem_slice {α : Type} (pfx mid sfx : List α) (i : ℕ)
    (hi : i < mid.length) :
    have hp : 1 + pfx.length + i < (fullTape (pfx ++ mid ++ sfx)).length := by
      simp [List.length_append]; omega
    (fullTape (pfx ++ mid ++ sfx))[1 + pfx.length + i]'hp = TapeSym.sym (mid[i]'hi) := by
  intro hp
  have h1 : pfx.length + i < (pfx ++ mid ++ sfx).length := by simp; omega
  have hget : (fullTape (pfx ++ mid ++ sfx))[1 + pfx.length + i]'hp =
      TapeSym.sym ((pfx ++ mid ++ sfx)[pfx.length + i]'h1) := by
    have heq : 1 + pfx.length + i = (pfx.length + i) + 1 := by omega
    simp only [heq, fullTape, prefixTape]
    rw [List.getElem_append_left (by simp; omega)]
    rw [List.getElem_cons_succ, List.getElem_map]
  rw [hget]
  congr 1
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by omega)]
  simp

private theorem fullTape_getElem_single {α : Type} (pfx : List α) (sym : α) (sfx : List α) :
    have hp : 1 + pfx.length < (fullTape (pfx ++ [sym] ++ sfx)).length := by
      simp [List.length_append]; omega
    (fullTape (pfx ++ [sym] ++ sfx))[1 + pfx.length]'hp = TapeSym.sym sym := by
  intro hp
  simpa using fullTape_getElem_slice pfx [sym] sfx 0 (by simp)

private theorem movePos_L_eq {len pos pos' : ℕ} (hpos : 0 < pos) (hlt : pos < len)
    (heq : pos - 1 = pos') : movePos len pos .L = some pos' := by
  subst heq; exact movePos_L_of_pos hpos (by omega)

private theorem fullTape_getElem_of_slice {α : Type} {w pfx mid sfx : List α}
    (hw : w = pfx ++ mid ++ sfx) {pos i : ℕ} (hi : i < mid.length) (hpos : pos = 1 + pfx.length + i)
    (hp : pos < (fullTape w).length) :
    (fullTape w)[pos]'hp = TapeSym.sym (mid[i]'hi) := by
  subst hw hpos; exact fullTape_getElem_slice pfx mid sfx i hi

private theorem fullTape_getElem_of_single {α : Type} {w pfx sfx : List α} (s : α)
    (hw : w = pfx ++ [s] ++ sfx) {pos : ℕ} (hpos : pos = 1 + pfx.length)
    (hp : pos < (fullTape w).length) :
    (fullTape w)[pos]'hp = TapeSym.sym s :=
  fullTape_getElem_of_slice (i := 0) hw (by simp) (by simpa using hpos) hp

private theorem fullTape_getElem_eq {α : Type} {w₁ w₂ : List α} (hw : w₁ = w₂)
    {i₁ i₂ : ℕ} (hi : i₁ = i₂)
    {h₁ : i₁ < (fullTape w₁).length} {h₂ : i₂ < (fullTape w₂).length} :
    (fullTape w₁)[i₁]'h₁ = (fullTape w₂)[i₂]'h₂ := by
  subst hw hi; rfl

/-- Canonical input encoding of a sequence of register pairs `cs` with initial zero prefix `# #`. -/
def tracesWord (cs : List (ℕ × ℕ)) : List MinskySym :=
  [.hash, .hash] ++ cs.flatMap segPair

private theorem tracesWord_slice (csL : List (ℕ × ℕ)) (xy : ℕ × ℕ) (csR : List (ℕ × ℕ)) :
    tracesWord (csL ++ xy :: csR) =
      ([.hash, .hash] ++ csL.flatMap segPair) ++ segPair xy ++ csR.flatMap segPair := by
  simp [tracesWord, List.flatMap_append, List.flatMap_cons, List.append_assoc]

private theorem syntax_step1 {M : Minsky2CM} (pfx : List MinskySym) (s : MinskySym)
    (sfx : List MinskySym) {q q' : MinskyPhase M.prog.length} (hq : q ≠ .acc)
    (hfn : minskyStepFn M q (.sym s) = some (0, .R, q')) :
    DetPathNoAcc (minskyTo2DOCN M) (fullTape (pfx ++ [s] ++ sfx)) 1
      ⟨q, 0, 1 + pfx.length⟩ ⟨q', 0, 1 + pfx.length + 1⟩ := by
  have hs := fullTape_getElem_single pfx s sfx
  have hlt : 1 + pfx.length + 1 < (fullTape (pfx ++ [s] ++ sfx)).length := by
    simp [fullTape, prefixTape]; omega
  have hfn' : minskyStepFn M q ((fullTape (pfx ++ [s] ++ sfx))[1 + pfx.length]'(by omega)) =
      some (0, .R, q') := by
    rw [show (fullTape (pfx ++ [s] ++ sfx))[1 + pfx.length]'_ = .sym s from hs]
    exact hfn
  exact minsky_step_one M (fullTape (pfx ++ [s] ++ sfx)) q q' 0 0 (1 + pfx.length)
    (1 + pfx.length + 1) hq (by omega) hfn' rfl (movePos_R_of_lt hlt)

private theorem syntax_scan_rep_x {M : Minsky2CM} (pfx sfx : List MinskySym) (a : ℕ) :
    DetPathNoAcc (minskyTo2DOCN M) (fullTape (pfx ++ List.replicate a .x ++ sfx)) a
      ⟨.syntaxInX, 0, 1 + pfx.length⟩ ⟨.syntaxInX, 0, 1 + pfx.length + a⟩ := by
  let w := pfx ++ List.replicate a .x ++ sfx
  refine detPath_iterate_step (minskyTo2DOCN M) (fullTape w)
    (fun i => ⟨.syntaxInX, 0, 1 + pfx.length + i⟩) a (fun _ _ => by simp [minskyTo2DOCN]) (fun i hi => by
      have hi' : i < (List.replicate a MinskySym.x).length := by simpa using hi
      have hsym := fullTape_getElem_slice pfx (List.replicate a .x) sfx i hi'
      simp only [List.getElem_replicate] at hsym
      have hlt : 1 + pfx.length + i + 1 < (fullTape w).length := by
        dsimp only [w]; simp [fullTape, prefixTape]; omega
      have hfn' : minskyStepFn M .syntaxInX ((fullTape w)[1 + pfx.length + i]'(by omega)) =
          some (0, .R, .syntaxInX) := by rw [show (fullTape w)[1 + pfx.length + i]'_ = .sym .x from hsym]; rfl
      exact minsky_detStep_cfg M (fullTape w) .syntaxInX .syntaxInX 0 0 (1 + pfx.length + i)
        (1 + pfx.length + (i + 1)) (by simp) (by omega) hfn' rfl (movePos_R_of_lt hlt))

private theorem syntax_scan_rep_y {M : Minsky2CM} (pfx sfx : List MinskySym) (b : ℕ) :
    DetPathNoAcc (minskyTo2DOCN M) (fullTape (pfx ++ List.replicate b .y ++ sfx)) b
      ⟨.syntaxInY, 0, 1 + pfx.length⟩ ⟨.syntaxInY, 0, 1 + pfx.length + b⟩ := by
  let w := pfx ++ List.replicate b .y ++ sfx
  refine detPath_iterate_step (minskyTo2DOCN M) (fullTape w)
    (fun i => ⟨.syntaxInY, 0, 1 + pfx.length + i⟩) b (fun _ _ => by simp [minskyTo2DOCN]) (fun i hi => by
      have hi' : i < (List.replicate b MinskySym.y).length := by simpa using hi
      have hsym := fullTape_getElem_slice pfx (List.replicate b .y) sfx i hi'
      simp only [List.getElem_replicate] at hsym
      have hlt : 1 + pfx.length + i + 1 < (fullTape w).length := by
        dsimp only [w]; simp [fullTape, prefixTape]; omega
      have hfn' : minskyStepFn M .syntaxInY ((fullTape w)[1 + pfx.length + i]'(by omega)) =
          some (0, .R, .syntaxInY) := by rw [show (fullTape w)[1 + pfx.length + i]'_ = .sym .y from hsym]; rfl
      exact minsky_detStep_cfg M (fullTape w) .syntaxInY .syntaxInY 0 0 (1 + pfx.length + i)
        (1 + pfx.length + (i + 1)) (by simp) (by omega) hfn' rfl (movePos_R_of_lt hlt))

private theorem syntax_scan_segPair (M : Minsky2CM) (pfx sfx : List MinskySym) (xy : ℕ × ℕ) :
    DetPathNoAcc (minskyTo2DOCN M) (fullTape (pfx ++ segPair xy ++ sfx)) (segPair xy).length
      ⟨.syntaxSegStart, 0, 1 + pfx.length⟩
      ⟨.syntaxSegStart, 0, 1 + pfx.length + (segPair xy).length⟩ := by
  rcases xy with ⟨a, b⟩
  rw [show (segPair (a, b)).length = a + b + 1 by simp [segPair]; omega]
  have stepYs (pfx' : List MinskySym) (q : MinskyPhase M.prog.length)
      (hq : q = .syntaxSegStart ∨ q = .syntaxInX) :
      DetPathNoAcc (minskyTo2DOCN M) (fullTape (pfx' ++ List.replicate b .y ++ ([.hash] ++ sfx))) b
        ⟨q, 0, 1 + pfx'.length⟩ ⟨if b = 0 then q else .syntaxInY, 0, 1 + pfx'.length + b⟩ := by
    cases b with
    | zero => exact detPath_refl _ _ _
    | succ b' =>
        have hq' : q ≠ .acc := by rcases hq with rfl | rfl <;> simp
        have hfn : minskyStepFn M q (.sym .y) = some (0, .R, .syntaxInY) := by
          rcases hq with rfl | rfl <;> rfl
        have h1 : DetPathNoAcc (minskyTo2DOCN M)
            (fullTape (pfx' ++ List.replicate (b' + 1) .y ++ ([.hash] ++ sfx))) 1
            ⟨q, 0, 1 + pfx'.length⟩ ⟨.syntaxInY, 0, 1 + pfx'.length + 1⟩ := by
          rw [show pfx' ++ List.replicate (b' + 1) .y ++ ([.hash] ++ sfx) =
              pfx' ++ [.y] ++ (List.replicate b' .y ++ [.hash] ++ sfx) by
            simp [List.replicate_succ, List.append_assoc]]
          exact syntax_step1 pfx' .y _ hq' hfn
        have h2 : DetPathNoAcc (minskyTo2DOCN M)
            (fullTape (pfx' ++ List.replicate (b' + 1) .y ++ ([.hash] ++ sfx))) b'
            ⟨.syntaxInY, 0, 1 + pfx'.length + 1⟩ ⟨.syntaxInY, 0, 1 + pfx'.length + 1 + b'⟩ := by
          rw [show pfx' ++ List.replicate (b' + 1) .y ++ ([.hash] ++ sfx) =
              (pfx' ++ [.y]) ++ List.replicate b' .y ++ ([.hash] ++ sfx) by
            simp [List.replicate_succ, List.append_assoc]]
          have hlen' : 1 + (pfx' ++ [MinskySym.y]).length = 1 + pfx'.length + 1 := by simp; omega
          have hsub := syntax_scan_rep_y (M := M) (pfx' ++ [MinskySym.y]) ([MinskySym.hash] ++ sfx) b'
          rw [hlen', Nat.add_assoc] at hsub
          exact hsub
        have ht := detPath_trans h1 h2
        rw [show 1 + b' = b' + 1 by omega, show 1 + pfx'.length + 1 + b' = 1 + pfx'.length + (b' + 1) by omega] at ht
        exact ht
  have stepXs : DetPathNoAcc (minskyTo2DOCN M) (fullTape (pfx ++ segPair (a, b) ++ sfx)) (a + b)
      ⟨.syntaxSegStart, 0, 1 + pfx.length⟩
      ⟨if a = 0 ∧ b = 0 then .syntaxSegStart else if b = 0 then .syntaxInX else .syntaxInY, 0,
        1 + pfx.length + a + b⟩ := by
    cases a with
    | zero =>
        have hw : pfx ++ segPair (0, b) ++ sfx = pfx ++ List.replicate b .y ++ ([.hash] ++ sfx) := by
          simp [segPair, List.append_assoc]
        rw [hw]
        have hs := stepYs pfx .syntaxSegStart (Or.inl rfl)
        rw [Nat.zero_add] at *
        by_cases hb : b = 0 <;> simp [hb] at hs ⊢ <;> exact hs
    | succ a' =>
        have h1 : DetPathNoAcc (minskyTo2DOCN M) (fullTape (pfx ++ segPair (a' + 1, b) ++ sfx)) 1
            ⟨.syntaxSegStart, 0, 1 + pfx.length⟩ ⟨.syntaxInX, 0, 1 + pfx.length + 1⟩ := by
          rw [show pfx ++ segPair (a' + 1, b) ++ sfx =
              pfx ++ [.x] ++ (List.replicate a' .x ++ List.replicate b .y ++ [.hash] ++ sfx) by
            simp [segPair, List.replicate_succ, List.append_assoc]]
          exact syntax_step1 pfx .x _ (by simp) rfl
        have h2 : DetPathNoAcc (minskyTo2DOCN M) (fullTape (pfx ++ segPair (a' + 1, b) ++ sfx)) a'
            ⟨.syntaxInX, 0, 1 + pfx.length + 1⟩ ⟨.syntaxInX, 0, 1 + pfx.length + 1 + a'⟩ := by
          rw [show pfx ++ segPair (a' + 1, b) ++ sfx =
              (pfx ++ [.x]) ++ List.replicate a' .x ++ (List.replicate b .y ++ [.hash] ++ sfx) by
            simp [segPair, List.replicate_succ, List.append_assoc]]
          have hlen1 : 1 + (pfx ++ [MinskySym.x]).length = 1 + pfx.length + 1 := by simp; omega
          have hsub := syntax_scan_rep_x (M := M) (pfx ++ [MinskySym.x])
            (List.replicate b MinskySym.y ++ [MinskySym.hash] ++ sfx) a'
          rw [hlen1] at hsub
          exact hsub
        have h3 : DetPathNoAcc (minskyTo2DOCN M) (fullTape (pfx ++ segPair (a' + 1, b) ++ sfx)) b
            ⟨.syntaxInX, 0, 1 + pfx.length + 1 + a'⟩
            ⟨if b = 0 then .syntaxInX else .syntaxInY, 0, 1 + pfx.length + 1 + a' + b⟩ := by
          rw [show pfx ++ segPair (a' + 1, b) ++ sfx =
              (pfx ++ List.replicate (a' + 1) .x) ++ List.replicate b .y ++ ([.hash] ++ sfx) by
            simp [segPair, List.append_assoc]]
          have hlen2 : 1 + (pfx ++ List.replicate (a' + 1) MinskySym.x).length =
              1 + pfx.length + 1 + a' := by
            simp [List.length_append]; omega
          have hsub := stepYs (pfx ++ List.replicate (a' + 1) MinskySym.x) .syntaxInX (Or.inr rfl)
          rw [hlen2] at hsub
          exact hsub
        have ht := detPath_trans (detPath_trans h1 h2) h3
        rw [show 1 + a' + b = a' + 1 + b by omega,
          show 1 + pfx.length + 1 + a' + b = 1 + pfx.length + (a' + 1) + b by omega] at ht
        simpa using ht
  have stepH : DetPathNoAcc (minskyTo2DOCN M) (fullTape (pfx ++ segPair (a, b) ++ sfx)) 1
      ⟨if a = 0 ∧ b = 0 then .syntaxSegStart else if b = 0 then .syntaxInX else .syntaxInY, 0,
        1 + pfx.length + a + b⟩
      ⟨.syntaxSegStart, 0, 1 + pfx.length + (a + b + 1)⟩ := by
    rw [show pfx ++ segPair (a, b) ++ sfx =
        (pfx ++ List.replicate a .x ++ List.replicate b .y) ++ [.hash] ++ sfx by
      simp [segPair, List.append_assoc]]
    have hpos : 1 + (pfx ++ List.replicate a MinskySym.x ++ List.replicate b MinskySym.y).length =
        1 + pfx.length + a + b := by simp [List.length_append]; omega
    have hq' : (if a = 0 ∧ b = 0 then MinskyPhase.syntaxSegStart
        else if b = 0 then MinskyPhase.syntaxInX else MinskyPhase.syntaxInY :
          MinskyPhase M.prog.length) ≠ .acc := by split_ifs <;> simp
    have hfn : minskyStepFn M
        (if a = 0 ∧ b = 0 then MinskyPhase.syntaxSegStart
          else if b = 0 then MinskyPhase.syntaxInX else MinskyPhase.syntaxInY :
            MinskyPhase M.prog.length)
        (.sym .hash) = some (0, .R, .syntaxSegStart) := by split_ifs <;> rfl
    have hst := syntax_step1 (pfx ++ List.replicate a MinskySym.x ++ List.replicate b MinskySym.y)
      .hash sfx hq' hfn
    rw [hpos, show 1 + pfx.length + a + b + 1 = 1 + pfx.length + (a + b + 1) by omega] at hst
    exact hst
  have htot := detPath_trans stepXs stepH
  rw [Nat.add_assoc] at htot
  exact htot

private theorem syntax_scan_segList (M : Minsky2CM) (pfx : List MinskySym) :
    ∀ cs : List (ℕ × ℕ),
      DetPathNoAcc (minskyTo2DOCN M) (fullTape (pfx ++ cs.flatMap segPair))
        (cs.flatMap segPair).length
        ⟨.syntaxSegStart, 0, 1 + pfx.length⟩
        ⟨.syntaxSegStart, 0, 1 + pfx.length + (cs.flatMap segPair).length⟩
  | [] => detPath_refl _ _ _
  | xy :: rest => by
      rw [show pfx ++ (xy :: rest).flatMap segPair = pfx ++ segPair xy ++ rest.flatMap segPair by
        simp [List.flatMap_cons, List.append_assoc]]
      have h1 := syntax_scan_segPair M pfx (rest.flatMap segPair) xy
      have h2 := syntax_scan_segList M (pfx ++ segPair xy) rest
      have hlen' : 1 + (pfx ++ segPair xy).length = 1 + pfx.length + (segPair xy).length := by
        simp [List.length_append]; omega
      rw [hlen'] at h2
      have ht := detPath_trans h1 h2
      rw [show (segPair xy).length + (rest.flatMap segPair).length =
          ((xy :: rest).flatMap segPair).length by simp [List.flatMap_cons],
        show 1 + pfx.length + (segPair xy).length + (rest.flatMap segPair).length =
          1 + pfx.length + ((xy :: rest).flatMap segPair).length by
            simp [List.flatMap_cons]; omega] at ht
      exact ht

private theorem syntax_forward (M : Minsky2CM) (cs : List (ℕ × ℕ)) :
    ∃ n, DetPathNoAcc (minskyTo2DOCN M) (fullTape (tracesWord cs)) n
      ⟨.syntaxInit, 0, 0⟩ ⟨.dispatch (toFinPC M 0), 0, 3⟩ := by
  let w := tracesWord cs
  have hw0 : (fullTape w)[0]'(by simp) = .leftEnd := rfl
  have hw1 : (fullTape w)[1]'(by simp [w, tracesWord]) = .sym .hash := by
    have hs := fullTape_getElem_single [] MinskySym.hash ([MinskySym.hash] ++ cs.flatMap segPair)
    simpa [w, tracesWord] using hs
  have hw2 : (fullTape w)[2]'(by simp [w, tracesWord]) = .sym .hash := by
    have hs := fullTape_getElem_single [MinskySym.hash] MinskySym.hash (cs.flatMap segPair)
    simpa [w, tracesWord] using hs
  have hlt1 : 1 < (fullTape w).length := by simp [w, tracesWord]
  have hlt2 : 2 < (fullTape w).length := by simp [w, tracesWord]
  have hlt3 : 3 < (fullTape w).length := by simp [w, tracesWord]
  have stepAt {pos : ℕ} (hpos : pos + 1 < (fullTape w).length) {q q' : MinskyPhase M.prog.length}
      (hq : q ≠ .acc) {σ : TapeSym MinskySym} (hsym : (fullTape w)[pos]'(by omega) = σ)
      (hfn : minskyStepFn M q σ = some (0, .R, q')) :
      DetPathNoAcc (minskyTo2DOCN M) (fullTape w) 1 ⟨q, 0, pos⟩ ⟨q', 0, pos + 1⟩ := by
    have hfn' : minskyStepFn M q ((fullTape w)[pos]'(by omega)) = some (0, .R, q') := by
      rw [hsym]; exact hfn
    exact minsky_step_one M (fullTape w) q q' 0 0 pos (pos + 1) hq (by omega) hfn' rfl
      (movePos_R_of_lt hpos)
  have hp_segs : DetPathNoAcc (minskyTo2DOCN M) (fullTape w) (cs.flatMap segPair).length
      ⟨.syntaxSegStart, 0, 3⟩ ⟨.syntaxSegStart, 0, 1 + w.length⟩ := by
    have hs := syntax_scan_segList M [MinskySym.hash, MinskySym.hash] cs
    have hw_eq : [MinskySym.hash, MinskySym.hash] ++ cs.flatMap segPair = w := rfl
    have hpos3 : 1 + ([MinskySym.hash, MinskySym.hash] : List MinskySym).length = 3 := rfl
    have hposE : 3 + (cs.flatMap segPair).length = 1 + w.length := by
      simp [w, tracesWord]; omega
    rw [hw_eq, hpos3, hposE] at hs
    exact hs
  have hposE_lt : 1 + w.length < (fullTape w).length := by simp [fullTape, prefixTape]; omega
  have hrend : (fullTape w)[1 + w.length]'hposE_lt = .rightEnd :=
    (fullTape_getElem_rightEnd_iff w hposE_lt).mpr (by simp [fullTape, prefixTape]; omega)
  have hp_turn : DetPathNoAcc (minskyTo2DOCN M) (fullTape w) 1
      ⟨.syntaxSegStart, 0, 1 + w.length⟩ ⟨.syntaxRewind, 0, w.length⟩ := by
    have hfn' : minskyStepFn M .syntaxSegStart ((fullTape w)[1 + w.length]'hposE_lt) =
        some (0, .L, .syntaxRewind) := by rw [hrend]; rfl
    exact minsky_step_one M (fullTape w) .syntaxSegStart .syntaxRewind 0 0 (1 + w.length) w.length
      (by simp) hposE_lt hfn' rfl (movePos_L_eq (by omega) hposE_lt (by omega))
  have hp_rew : DetPathNoAcc (minskyTo2DOCN M) (fullTape w) w.length
      ⟨.syntaxRewind, 0, w.length⟩ ⟨.syntaxRewind, 0, 0⟩ := by
    let cfg : ℕ → OCNCfg (MinskyPhase M.prog.length) := fun i => ⟨.syntaxRewind, 0, w.length - i⟩
    have hrun := detPath_iterate_step (minskyTo2DOCN M) (fullTape w) cfg w.length
      (fun _ _ => by simp [minskyTo2DOCN]) (fun i hi => by
        have hlt_w : w.length - i - 1 < w.length := by omega
        have hpos_lt : w.length - i < (fullTape w).length := by simp [fullTape, prefixTape]; omega
        have hget : (fullTape w)[w.length - i]'hpos_lt = .sym (w[w.length - i - 1]'hlt_w) :=
          fullTape_getElem_of_slice (pfx := []) (mid := w) (sfx := []) (by simp) hlt_w
            (by simp; omega) hpos_lt
        have hfn' : minskyStepFn M .syntaxRewind ((fullTape w)[w.length - i]'hpos_lt) =
            some (0, .L, .syntaxRewind) := by rw [hget]; rfl
        exact minsky_detStep_cfg M (fullTape w) .syntaxRewind .syntaxRewind 0 0 (w.length - i)
          (w.length - (i + 1)) (by simp) hpos_lt hfn' rfl
          (movePos_L_eq (by omega) hpos_lt (by omega)))
    simpa [cfg] using hrun
  refine ⟨_, detPath_trans (detPath_trans (detPath_trans (stepAt hlt1 (by simp) hw0 rfl)
      (stepAt hlt2 (by simp) hw1 rfl)) (stepAt hlt3 (by simp) hw2 rfl))
    (detPath_trans hp_segs (detPath_trans hp_turn (detPath_trans hp_rew
      (detPath_trans (stepAt hlt1 (by simp) hw0 rfl)
        (detPath_trans (stepAt hlt2 (by simp) hw1 rfl) (stepAt hlt3 (by simp) hw2 rfl))))))⟩

private theorem syntax_reject_tail_aux (M : Minsky2CM) (tail : List MinskySym)
    (hbad : ∀ cs : List (ℕ × ℕ), tail ≠ cs.flatMap segPair) :
    ∀ (rem pfx : List MinskySym) (done : List (ℕ × ℕ)) (x y : ℕ)
      (q : MinskyPhase M.prog.length),
      pfx ++ rem = tail →
      ((q = .syntaxSegStart ∧ pfx = done.flatMap segPair) ∨
       (q = .syntaxInX ∧ pfx = done.flatMap segPair ++ List.replicate (x + 1) .x) ∨
       (q = .syntaxInY ∧ pfx = done.flatMap segPair ++ List.replicate x .x ++
         List.replicate (y + 1) .y)) →
      DetStuckNoAcc (minskyTo2DOCN M) (fullTape ([.hash, .hash] ++ tail)) ⟨q, 0, 3 + pfx.length⟩
  | [], pfx, done, _, _, q, heq, hinv => by
      have hpfx : pfx = tail := by simpa using heq
      rcases hpfx with rfl
      have hpos_lt : 3 + pfx.length < (fullTape ([MinskySym.hash, MinskySym.hash] ++ pfx)).length := by
        simp [fullTape, prefixTape]; omega
      have hrend : (fullTape ([MinskySym.hash, MinskySym.hash] ++ pfx))[3 + pfx.length]'hpos_lt =
          .rightEnd :=
        (fullTape_getElem_rightEnd_iff ([MinskySym.hash, MinskySym.hash] ++ pfx) hpos_lt).mpr
          (by simp; omega)
      rcases hinv with ⟨rfl, hd⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact absurd hd (hbad done)
      · exact detStuck_zero (by simp [minskyTo2DOCN])
          (minsky_detStep_none_of_none M _ (by simp) (by rw [hrend]; rfl))
      · exact detStuck_zero (by simp [minskyTo2DOCN])
          (minsky_detStep_none_of_none M _ (by simp) (by rw [hrend]; rfl))
  | sym :: rest, pfx, done, x, y, q, heq, hinv => by
      have hpos_lt : 3 + pfx.length < (fullTape ([MinskySym.hash, MinskySym.hash] ++ tail)).length := by
        simp [← heq, fullTape, prefixTape]; omega
      have hsym : (fullTape ([.hash, .hash] ++ tail))[3 + pfx.length]'hpos_lt = .sym sym :=
        fullTape_getElem_of_single sym (pfx := [.hash, .hash] ++ pfx) (sfx := rest)
          (by simp [← heq, List.append_assoc]) (by simp; omega) hpos_lt
      have hlt_mv : 3 + pfx.length + 1 < (fullTape ([.hash, .hash] ++ tail)).length := by
        simp [← heq, fullTape, prefixTape]; omega
      have hne_acc : q ≠ .acc := by rcases hinv with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      let stepR (q' : MinskyPhase M.prog.length)
          (hfn : minskyStepFn M q (.sym sym) = some (0, .R, q')) :
          DetPathNoAcc (minskyTo2DOCN M) (fullTape ([.hash, .hash] ++ tail)) 1
            ⟨q, 0, 3 + pfx.length⟩ ⟨q', 0, 3 + (pfx ++ [sym]).length⟩ := by
        have hfn' : minskyStepFn M q
            ((fullTape ([MinskySym.hash, MinskySym.hash] ++ tail))[3 + pfx.length]'(by omega)) =
            some (0, .R, q') := by rw [hsym]; exact hfn
        rw [show 3 + (pfx ++ [sym]).length = 3 + pfx.length + 1 by simp; omega]
        exact minsky_step_one M _ q q' 0 0 (3 + pfx.length) (3 + pfx.length + 1) hne_acc
          (by omega) hfn' rfl (movePos_R_of_lt hlt_mv)
      cases sym with
      | x =>
          rcases hinv with ⟨rfl, hd⟩ | ⟨rfl, hx⟩ | ⟨rfl, _⟩
          · exact detPath_trans_stuck (stepR .syntaxInX rfl) (syntax_reject_tail_aux M tail hbad
              rest (pfx ++ [.x]) done 0 0 .syntaxInX (by simpa [List.append_assoc] using heq)
              (Or.inr (Or.inl ⟨rfl, by simp [hd]⟩)))
          · exact detPath_trans_stuck (stepR .syntaxInX rfl) (syntax_reject_tail_aux M tail hbad
              rest (pfx ++ [.x]) done (x + 1) 0 .syntaxInX (by simpa [List.append_assoc] using heq)
              (Or.inr (Or.inl ⟨rfl, by simp [hx, List.replicate_succ', List.append_assoc]⟩)))
          · exact detStuck_zero (by simp [minskyTo2DOCN])
              (minsky_detStep_none_of_none M _ (by simp) (by rw [hsym]; rfl))
      | y =>
          rcases hinv with ⟨rfl, hd⟩ | ⟨rfl, hx⟩ | ⟨rfl, hy⟩
          · exact detPath_trans_stuck (stepR .syntaxInY rfl) (syntax_reject_tail_aux M tail hbad
              rest (pfx ++ [.y]) done 0 0 .syntaxInY (by simpa [List.append_assoc] using heq)
              (Or.inr (Or.inr ⟨rfl, by simp [hd]⟩)))
          · exact detPath_trans_stuck (stepR .syntaxInY rfl) (syntax_reject_tail_aux M tail hbad
              rest (pfx ++ [.y]) done (x + 1) 0 .syntaxInY (by simpa [List.append_assoc] using heq)
              (Or.inr (Or.inr ⟨rfl, by simp [hx, List.append_assoc]⟩)))
          · exact detPath_trans_stuck (stepR .syntaxInY rfl) (syntax_reject_tail_aux M tail hbad
              rest (pfx ++ [.y]) done x (y + 1) .syntaxInY (by simpa [List.append_assoc] using heq)
              (Or.inr (Or.inr ⟨rfl, by simp [hy, List.replicate_succ', List.append_assoc]⟩)))
      | hash =>
          rcases hinv with ⟨rfl, hd⟩ | ⟨rfl, hx⟩ | ⟨rfl, hy⟩
          · exact detPath_trans_stuck (stepR .syntaxSegStart rfl) (syntax_reject_tail_aux M tail hbad
              rest (pfx ++ [.hash]) (done ++ [(0, 0)]) 0 0 .syntaxSegStart
              (by simpa [List.append_assoc] using heq)
              (Or.inl ⟨rfl, by simp [hd, segPair, List.flatMap_append]⟩))
          · exact detPath_trans_stuck (stepR .syntaxSegStart rfl) (syntax_reject_tail_aux M tail hbad
              rest (pfx ++ [.hash]) (done ++ [(x + 1, 0)]) 0 0 .syntaxSegStart
              (by simpa [List.append_assoc] using heq)
              (Or.inl ⟨rfl, by simp [hx, segPair, List.flatMap_append, List.append_assoc]⟩))
          · exact detPath_trans_stuck (stepR .syntaxSegStart rfl) (syntax_reject_tail_aux M tail hbad
              rest (pfx ++ [.hash]) (done ++ [(x, y + 1)]) 0 0 .syntaxSegStart
              (by simpa [List.append_assoc] using heq)
              (Or.inl ⟨rfl, by simp [hy, segPair, List.flatMap_append, List.append_assoc]⟩))

private theorem syntax_reject_malformed (M : Minsky2CM) (w : List MinskySym)
    (hbad : ¬ ∃ cs : List (ℕ × ℕ), w = tracesWord cs) :
    DetStuckNoAcc (minskyTo2DOCN M) (fullTape w) ⟨.syntaxInit, 0, 0⟩ := by
  let stepInit (u : List MinskySym) (hlt : 1 < (fullTape u).length) :
      DetPathNoAcc (minskyTo2DOCN M) (fullTape u) 1 ⟨.syntaxInit, 0, 0⟩ ⟨.syntaxHash1, 0, 1⟩ :=
    minsky_step_one M (fullTape u) .syntaxInit .syntaxHash1 0 0 0 1 (by simp)
      (by simp [fullTape, prefixTape]) rfl rfl (movePos_R_of_lt hlt)
  cases w with
  | nil =>
      exact detPath_trans_stuck (stepInit [] (by simp [fullTape, prefixTape]))
        (detStuck_zero (by simp [minskyTo2DOCN])
          (minsky_detStep_none_of_none M _ (by simp)
            (by rw [show (fullTape ([] : List MinskySym))[1]'(by
                simp [fullTape, prefixTape]) = .rightEnd from rfl]; rfl)))
  | cons a rest =>
      have hsym1 : (fullTape (a :: rest))[1]'(by simp [fullTape, prefixTape]) = .sym a := rfl
      have hp0 := stepInit (a :: rest) (by simp [fullTape, prefixTape])
      cases a with
      | x => exact detPath_trans_stuck hp0 (detStuck_zero (by simp [minskyTo2DOCN])
          (minsky_detStep_none_of_none M _ (by simp) (by rw [hsym1]; rfl)))
      | y => exact detPath_trans_stuck hp0 (detStuck_zero (by simp [minskyTo2DOCN])
          (minsky_detStep_none_of_none M _ (by simp) (by rw [hsym1]; rfl)))
      | hash =>
          have hfn1 : minskyStepFn M .syntaxHash1
              ((fullTape (MinskySym.hash :: rest))[1]'(by simp [fullTape, prefixTape])) =
              some (0, .R, .syntaxHash2) := by rw [hsym1]; rfl
          have hp1 : DetPathNoAcc (minskyTo2DOCN M) (fullTape (.hash :: rest)) 1
              ⟨.syntaxHash1, 0, 1⟩ ⟨.syntaxHash2, 0, 2⟩ :=
            minsky_step_one M _ .syntaxHash1 .syntaxHash2 0 0 1 2 (by simp)
              (by simp [fullTape, prefixTape]) hfn1 rfl
              (movePos_R_of_lt (by simp [fullTape, prefixTape]))
          cases rest with
          | nil =>
              exact detPath_trans_stuck (detPath_trans hp0 hp1)
                (detStuck_zero (by simp [minskyTo2DOCN])
                  (minsky_detStep_none_of_none M _ (by simp)
                    (by rw [show (fullTape [MinskySym.hash])[2]'(by
                        simp [fullTape, prefixTape]) = .rightEnd from rfl]; rfl)))
          | cons b tail =>
              have hsym2 : (fullTape (MinskySym.hash :: b :: tail))[2]'(by
                  simp [fullTape, prefixTape]) = .sym b := rfl
              cases b with
              | x =>
                  exact detPath_trans_stuck (detPath_trans hp0 hp1)
                    (detStuck_zero (by simp [minskyTo2DOCN])
                      (minsky_detStep_none_of_none M _ (by simp) (by rw [hsym2]; rfl)))
              | y =>
                  exact detPath_trans_stuck (detPath_trans hp0 hp1)
                    (detStuck_zero (by simp [minskyTo2DOCN])
                      (minsky_detStep_none_of_none M _ (by simp) (by rw [hsym2]; rfl)))
              | hash =>
                  have hfn2 : minskyStepFn M .syntaxHash2
                      ((fullTape (MinskySym.hash :: .hash :: tail))[2]'(by
                        simp [fullTape, prefixTape])) =
                      some (0, .R, .syntaxSegStart) := by rw [hsym2]; rfl
                  have hp2 : DetPathNoAcc (minskyTo2DOCN M)
                      (fullTape (MinskySym.hash :: .hash :: tail)) 1
                      ⟨.syntaxHash2, 0, 2⟩ ⟨.syntaxSegStart, 0, 3⟩ :=
                    minsky_step_one M _ .syntaxHash2 .syntaxSegStart 0 0 2 3 (by simp)
                      (by simp [fullTape, prefixTape]) hfn2 rfl
                      (movePos_R_of_lt (by simp [fullTape, prefixTape]))
                  exact detPath_trans_stuck (detPath_trans (detPath_trans hp0 hp1) hp2)
                    (syntax_reject_tail_aux M tail (fun cs hcs => hbad ⟨cs, by simp [tracesWord, hcs]⟩)
                      tail [] [] 0 0 .syntaxSegStart rfl (Or.inl ⟨rfl, rfl⟩))

private structure TraceWindow where
  pfx : List MinskySym
  x₁ : ℕ
  y₁ : ℕ
  x₂ : ℕ
  y₂ : ℕ
  sfx : List MinskySym

private def TraceWindow.word (W : TraceWindow) : List MinskySym :=
  W.pfx ++ [.hash] ++ List.replicate W.x₁ .x ++ List.replicate W.y₁ .y ++ [.hash] ++
    List.replicate W.x₂ .x ++ List.replicate W.y₂ .y ++ [.hash] ++ W.sfx

private def TraceWindow.posL (W : TraceWindow) : ℕ := 1 + W.pfx.length

private def TraceWindow.posM (W : TraceWindow) : ℕ := 1 + W.pfx.length + W.x₁ + W.y₁ + 1

private def TraceWindow.posR (W : TraceWindow) : ℕ :=
  1 + W.pfx.length + W.x₁ + W.y₁ + 1 + W.x₂ + W.y₂ + 1

private theorem TraceWindow.posR_add_one_lt (W : TraceWindow) :
    W.posR + 1 < (fullTape W.word).length := by
  simp [TraceWindow.posR, TraceWindow.word, List.length_append]
  omega

private theorem TraceWindow.sym_posL (W : TraceWindow) :
    have hp : W.posL < (fullTape W.word).length := by
      have := W.posR_add_one_lt; simp [TraceWindow.posL, TraceWindow.posR] at *; omega
    (fullTape W.word)[W.posL]'hp = .sym .hash := by
  intro hp
  exact fullTape_getElem_of_single .hash (pfx := W.pfx)
    (sfx := List.replicate W.x₁ .x ++ List.replicate W.y₁ .y ++ [.hash] ++
      List.replicate W.x₂ .x ++ List.replicate W.y₂ .y ++ [.hash] ++ W.sfx)
    (by simp [TraceWindow.word, List.append_assoc]) (by simp [TraceWindow.posL]) hp

private theorem TraceWindow.sym_posM (W : TraceWindow) :
    have hp : W.posM < (fullTape W.word).length := by
      have := W.posR_add_one_lt; simp [TraceWindow.posM, TraceWindow.posR] at *; omega
    (fullTape W.word)[W.posM]'hp = .sym .hash := by
  intro hp
  exact fullTape_getElem_of_single .hash
    (pfx := W.pfx ++ [.hash] ++ List.replicate W.x₁ .x ++ List.replicate W.y₁ .y)
    (sfx := List.replicate W.x₂ .x ++ List.replicate W.y₂ .y ++ [.hash] ++ W.sfx)
    (by simp [TraceWindow.word, List.append_assoc])
    (by simp [TraceWindow.posM, List.length_append]; omega) hp

private theorem TraceWindow.sym_posR (W : TraceWindow) :
    have hp : W.posR < (fullTape W.word).length := by
      have := W.posR_add_one_lt; omega
    (fullTape W.word)[W.posR]'hp = .sym .hash := by
  intro hp
  exact fullTape_getElem_of_single .hash
    (pfx := W.pfx ++ [.hash] ++ List.replicate W.x₁ .x ++ List.replicate W.y₁ .y ++ [.hash] ++
      List.replicate W.x₂ .x ++ List.replicate W.y₂ .y) (sfx := W.sfx)
    (by simp [TraceWindow.word, List.append_assoc])
    (by simp [TraceWindow.posR, List.length_append]; omega) hp

private theorem TraceWindow.sym_seg1_x (W : TraceWindow) {i : ℕ} (hi : i < W.x₁) :
    have hp : W.posL + 1 + i < (fullTape W.word).length := by
      have := W.posR_add_one_lt; simp [TraceWindow.posL, TraceWindow.posR] at *; omega
    (fullTape W.word)[W.posL + 1 + i]'hp = .sym .x := by
  intro hp
  have hs := fullTape_getElem_of_slice (pfx := W.pfx ++ [.hash]) (mid := List.replicate W.x₁ .x)
    (sfx := List.replicate W.y₁ .y ++ [.hash] ++ List.replicate W.x₂ .x ++
      List.replicate W.y₂ .y ++ [.hash] ++ W.sfx)
    (by simp [TraceWindow.word, List.append_assoc]) (by simpa using hi)
    (by simp [TraceWindow.posL]; omega) hp
  simpa only [List.getElem_replicate] using hs

private theorem TraceWindow.sym_seg1_y (W : TraceWindow) {i : ℕ} (hi : i < W.y₁) :
    have hp : W.posL + 1 + W.x₁ + i < (fullTape W.word).length := by
      have := W.posR_add_one_lt; simp [TraceWindow.posL, TraceWindow.posR] at *; omega
    (fullTape W.word)[W.posL + 1 + W.x₁ + i]'hp = .sym .y := by
  intro hp
  have hs := fullTape_getElem_of_slice
    (pfx := W.pfx ++ [.hash] ++ List.replicate W.x₁ .x) (mid := List.replicate W.y₁ .y)
    (sfx := [.hash] ++ List.replicate W.x₂ .x ++ List.replicate W.y₂ .y ++ [.hash] ++ W.sfx)
    (by simp [TraceWindow.word, List.append_assoc]) (by simpa using hi)
    (by simp [TraceWindow.posL, List.length_append]; omega) hp
  simpa only [List.getElem_replicate] using hs

private theorem TraceWindow.sym_seg2_x (W : TraceWindow) {i : ℕ} (hi : i < W.x₂) :
    have hp : W.posM + 1 + i < (fullTape W.word).length := by
      have := W.posR_add_one_lt; simp [TraceWindow.posM, TraceWindow.posR] at *; omega
    (fullTape W.word)[W.posM + 1 + i]'hp = .sym .x := by
  intro hp
  have hs := fullTape_getElem_of_slice
    (pfx := W.pfx ++ [.hash] ++ List.replicate W.x₁ .x ++ List.replicate W.y₁ .y ++ [.hash])
    (mid := List.replicate W.x₂ .x) (sfx := List.replicate W.y₂ .y ++ [.hash] ++ W.sfx)
    (by simp [TraceWindow.word, List.append_assoc]) (by simpa using hi)
    (by simp [TraceWindow.posM, List.length_append]; omega) hp
  simpa only [List.getElem_replicate] using hs

private theorem TraceWindow.sym_seg2_y (W : TraceWindow) {i : ℕ} (hi : i < W.y₂) :
    have hp : W.posM + 1 + W.x₂ + i < (fullTape W.word).length := by
      have := W.posR_add_one_lt; simp [TraceWindow.posM, TraceWindow.posR] at *; omega
    (fullTape W.word)[W.posM + 1 + W.x₂ + i]'hp = .sym .y := by
  intro hp
  have hs := fullTape_getElem_of_slice
    (pfx := W.pfx ++ [.hash] ++ List.replicate W.x₁ .x ++ List.replicate W.y₁ .y ++
      [.hash] ++ List.replicate W.x₂ .x)
    (mid := List.replicate W.y₂ .y) (sfx := [.hash] ++ W.sfx)
    (by simp [TraceWindow.word, List.append_assoc]) (by simpa using hi)
    (by simp [TraceWindow.posM, List.length_append]; omega) hp
  simpa only [List.getElem_replicate] using hs

private theorem TraceWindow.sym_posM_add_one (W : TraceWindow) :
    ∃ s, ∃ hp : W.posM + 1 < (fullTape W.word).length,
      (fullTape W.word)[W.posM + 1]'hp = TapeSym.sym s := by
  by_cases hx : 0 < W.x₂
  · refine ⟨.x, by have := W.posR_add_one_lt; simp [TraceWindow.posM, TraceWindow.posR] at *; omega, ?_⟩
    simpa using W.sym_seg2_x hx
  · by_cases hy : 0 < W.y₂
    · refine ⟨.y, by have := W.posR_add_one_lt; simp [TraceWindow.posM, TraceWindow.posR] at *; omega, ?_⟩
      have hx0 : W.x₂ = 0 := by omega
      simpa [hx0] using W.sym_seg2_y hy
    · have hx0 : W.x₂ = 0 := by omega
      have hy0 : W.y₂ = 0 := by omega
      have hpos : W.posM + 1 = W.posR := by simp [TraceWindow.posM, TraceWindow.posR, hx0, hy0]
      refine ⟨.hash, by have := W.posR_add_one_lt; omega, ?_⟩
      simpa [hpos] using W.sym_posR

private def deltaSpec : RegDelta → ℕ → ℕ → Prop
  | .same, a, b => b = a
  | .inc, a, b => b = a + 1
  | .dec, a, b => b + 1 = a

private def regVal (r : Fin 2) (x y : ℕ) : ℕ := if r = 0 then x else y

private theorem fin2_eq_zero_or_one (r : Fin 2) : r = 0 ∨ r = 1 := by
  rcases r with ⟨_ | _ | k, hk⟩
  · exact Or.inl rfl
  · exact Or.inr rfl
  · omega

private def CheckWrapSpec (M : Minsky2CM) (r : Fin 2) (δ : RegDelta)
    (wrap : CheckStage → MinskyPhase M.prog.length)
    (after : MinskyPhase M.prog.length) : Prop :=
  (∀ st, wrap st ≠ .acc) ∧
  (∀ st σ e d st', checkStageStep r δ st σ = some (e, d, some st') →
    minskyStepFn M (wrap st) σ = some (e, d, wrap st')) ∧
  (∀ st σ e d, checkStageStep r δ st σ = some (e, d, none) →
    minskyStepFn M (wrap st) σ = some (e, d, after)) ∧
  (∀ st σ, checkStageStep r δ st σ = none → minskyStepFn M (wrap st) σ = none)

private theorem checkX_wrapSpec (M : Minsky2CM) (dx dy : RegDelta)
    (nextPC : Fin (M.prog.length + 1)) :
    CheckWrapSpec M 0 dx (fun st => .checkX st dx dy nextPC) (.checkY .toLeftInit dy nextPC) :=
  ⟨fun _ => by simp, fun _ _ _ _ _ h => by simp [minskyStepFn, h],
    fun _ _ _ _ h => by simp [minskyStepFn, h], fun _ _ h => by simp [minskyStepFn, h]⟩

private theorem checkY_wrapSpec (M : Minsky2CM) (dy : RegDelta)
    (nextPC : Fin (M.prog.length + 1)) :
    CheckWrapSpec M 1 dy (fun st => .checkY st dy nextPC) (.advance nextPC) :=
  ⟨fun _ => by simp, fun _ _ _ _ _ h => by simp [minskyStepFn, h],
    fun _ _ _ _ h => by simp [minskyStepFn, h], fun _ _ h => by simp [minskyStepFn, h]⟩

private theorem seg_scan_right_nonneg (M : Minsky2CM) (tape : List (TapeSym MinskySym))
    (base nx ny : ℕ) (hlen : base + nx + ny < tape.length)
    (hx : ∀ i, (hi : i < nx) → ∃ hp, tape[base + i]'hp = .sym .x)
    (hy : ∀ i, (hi : i < ny) → ∃ hp, tape[base + nx + i]'hp = .sym .y)
    (q : MinskyPhase M.prog.length) (hq : q ≠ .acc) (ex ey : ℕ)
    (hstepX : 0 < nx → minskyStepFn M q (.sym .x) = some ((ex : ℤ), .R, q))
    (hstepY : 0 < ny → minskyStepFn M q (.sym .y) = some ((ey : ℤ), .R, q)) (c₀ : ℕ) :
    DetPathNoAcc (minskyTo2DOCN M) tape (nx + ny)
      ⟨q, c₀, base⟩ ⟨q, c₀ + nx * ex + ny * ey, base + nx + ny⟩ := by
  have hX : DetPathNoAcc (minskyTo2DOCN M) tape nx
      ⟨q, c₀, base⟩ ⟨q, c₀ + nx * ex, base + nx⟩ := by
    let cfg : ℕ → OCNCfg (MinskyPhase M.prog.length) := fun i => ⟨q, c₀ + i * ex, base + i⟩
    have hrun := detPath_iterate_step (minskyTo2DOCN M) tape cfg nx (fun _ _ => hq) (fun i hi => by
      obtain ⟨hp, hsym⟩ := hx i hi
      have hfn' : minskyStepFn M q (tape[base + i]'hp) = some ((ex : ℤ), .R, q) := by
        rw [hsym]; exact hstepX (by omega)
      have hsum : ((c₀ + i * ex : ℕ) : ℤ) + (ex : ℤ) = ((c₀ + (i + 1) * ex : ℕ) : ℤ) := by
        push_cast; ring
      exact minsky_detStep_cfg M tape q q (c₀ + i * ex) (c₀ + (i + 1) * ex) (base + i) (base + i + 1)
        hq hp hfn' hsum (movePos_R_of_lt (by omega)))
    simpa [cfg] using hrun
  have hY : DetPathNoAcc (minskyTo2DOCN M) tape ny
      ⟨q, c₀ + nx * ex, base + nx⟩ ⟨q, c₀ + nx * ex + ny * ey, base + nx + ny⟩ := by
    let cfg : ℕ → OCNCfg (MinskyPhase M.prog.length) :=
      fun i => ⟨q, c₀ + nx * ex + i * ey, base + nx + i⟩
    have hrun := detPath_iterate_step (minskyTo2DOCN M) tape cfg ny (fun _ _ => hq) (fun i hi => by
      obtain ⟨hp, hsym⟩ := hy i hi
      have hfn' : minskyStepFn M q (tape[base + nx + i]'hp) = some ((ey : ℤ), .R, q) := by
        rw [hsym]; exact hstepY (by omega)
      have hsum : ((c₀ + nx * ex + i * ey : ℕ) : ℤ) + (ey : ℤ) =
          ((c₀ + nx * ex + (i + 1) * ey : ℕ) : ℤ) := by
        push_cast; ring
      exact minsky_detStep_cfg M tape q q (c₀ + nx * ex + i * ey)
        (c₀ + nx * ex + (i + 1) * ey) (base + nx + i) (base + nx + i + 1) hq hp hfn' hsum
        (movePos_R_of_lt (by omega)))
    simpa [cfg, Nat.add_assoc] using hrun
  exact detPath_trans hX hY

private theorem seg_scan_right_dec (M : Minsky2CM) (tape : List (TapeSym MinskySym))
    (base nx ny : ℕ) (hlen : base + nx + ny < tape.length)
    (hx : ∀ i, (hi : i < nx) → ∃ hp, tape[base + i]'hp = .sym .x)
    (hy : ∀ i, (hi : i < ny) → ∃ hp, tape[base + nx + i]'hp = .sym .y)
    (r : Fin 2) (q : MinskyPhase M.prog.length) (hq : q ≠ .acc)
    (hstepX : minskyStepFn M q (.sym .x) = some (if r = 0 then -1 else 0, .R, q))
    (hstepY : minskyStepFn M q (.sym .y) = some (if r = 1 then -1 else 0, .R, q))
    (c₀ : ℕ) :
    (regVal r nx ny ≤ c₀ →
      DetPathNoAcc (minskyTo2DOCN M) tape (nx + ny)
        ⟨q, c₀, base⟩ ⟨q, c₀ - regVal r nx ny, base + nx + ny⟩) ∧
    (c₀ < regVal r nx ny → DetStuckNoAcc (minskyTo2DOCN M) tape ⟨q, c₀, base⟩) := by
  by_cases hr : r = 0
  · subst hr
    simp only [regVal, ↓reduceIte] at hstepX hstepY ⊢
    have h0neg : (0 : Fin 2) ≠ 1 := by decide
    simp only [h0neg, ↓reduceIte] at hstepY
    constructor
    · intro hle
      have hX : DetPathNoAcc (minskyTo2DOCN M) tape nx ⟨q, c₀, base⟩ ⟨q, c₀ - nx, base + nx⟩ := by
        let cfg : ℕ → OCNCfg (MinskyPhase M.prog.length) := fun i => ⟨q, c₀ - i, base + i⟩
        have hrun := detPath_iterate_step (minskyTo2DOCN M) tape cfg nx (fun _ _ => hq) (fun i hi => by
          obtain ⟨hp, hsym⟩ := hx i hi
          exact minsky_detStep_cfg M tape q q (c₀ - i) (c₀ - (i + 1)) (base + i) (base + i + 1)
            hq hp (by rw [hsym]; exact hstepX) (by omega) (movePos_R_of_lt (by omega)))
        simpa [cfg] using hrun
      have hY : DetPathNoAcc (minskyTo2DOCN M) tape ny
          ⟨q, c₀ - nx, base + nx⟩ ⟨q, c₀ - nx, base + nx + ny⟩ := by
        have hy' := seg_scan_right_nonneg M tape (base + nx) 0 ny (by omega)
          (fun _ hi => absurd hi (Nat.not_lt_zero _))
          (fun i hi => by simpa [Nat.add_zero] using hy i hi) q hq 0 0
          (fun h => absurd h (Nat.not_lt_zero _)) (fun _ => hstepY) (c₀ - nx)
        simpa [Nat.zero_add] using hy'
      simpa [Nat.zero_add] using detPath_trans hX hY
    · intro hlt
      let cfg : ℕ → OCNCfg (MinskyPhase M.prog.length) := fun i => ⟨q, c₀ - i, base + i⟩
      refine detPath_iterate_stuck (minskyTo2DOCN M) tape cfg c₀ (fun _ _ => hq) (fun i hi => by
        obtain ⟨hp, hsym⟩ := hx i (by omega)
        exact minsky_detStep_cfg M tape q q (c₀ - i) (c₀ - (i + 1)) (base + i) (base + i + 1)
          hq hp (by rw [hsym]; exact hstepX) (by omega) (movePos_R_of_lt (by omega))) ?_
      obtain ⟨hp, hsym⟩ := hx c₀ hlt
      exact minsky_detStep_none_of_neg M tape hq (by rw [hsym]; exact hstepX) (by dsimp [cfg]; omega)
  · have hr1 : r = 1 := Fin.ext (by omega)
    subst hr1
    have h1ne0 : (1 : Fin 2) ≠ 0 := by decide
    simp only [regVal, h1ne0, ↓reduceIte] at hstepX hstepY ⊢
    have hX := seg_scan_right_nonneg M tape base nx 0 (by omega) hx
      (fun _ hi => absurd hi (Nat.not_lt_zero _)) q hq 0 0
      (fun _ => hstepX) (fun h => absurd h (Nat.not_lt_zero _)) c₀
    simp only [Nat.add_zero, Nat.mul_zero] at hX
    constructor
    · intro hle
      have hY : DetPathNoAcc (minskyTo2DOCN M) tape ny
          ⟨q, c₀, base + nx⟩ ⟨q, c₀ - ny, base + nx + ny⟩ := by
        let cfg : ℕ → OCNCfg (MinskyPhase M.prog.length) := fun i => ⟨q, c₀ - i, base + nx + i⟩
        have hrun := detPath_iterate_step (minskyTo2DOCN M) tape cfg ny (fun _ _ => hq) (fun i hi => by
          obtain ⟨hp, hsym⟩ := hy i hi
          exact minsky_detStep_cfg M tape q q (c₀ - i) (c₀ - (i + 1)) (base + nx + i)
            (base + nx + i + 1) hq hp (by rw [hsym]; exact hstepY) (by omega)
            (movePos_R_of_lt (by omega)))
        simpa [cfg, Nat.add_assoc] using hrun
      exact detPath_trans hX hY
    · intro hlt
      let cfg : ℕ → OCNCfg (MinskyPhase M.prog.length) := fun i => ⟨q, c₀ - i, base + nx + i⟩
      refine detPath_trans_stuck hX (detPath_iterate_stuck (minskyTo2DOCN M) tape cfg c₀
        (fun _ _ => hq) (fun i hi => by
          obtain ⟨hp, hsym⟩ := hy i (by omega)
          exact minsky_detStep_cfg M tape q q (c₀ - i) (c₀ - (i + 1)) (base + nx + i)
            (base + nx + i + 1) hq hp (by rw [hsym]; exact hstepY) (by omega)
            (movePos_R_of_lt (by omega))) ?_)
      obtain ⟨hp, hsym⟩ := hy c₀ hlt
      exact minsky_detStep_none_of_neg M tape hq (by rw [hsym]; exact hstepY) (by dsimp [cfg]; omega)

private theorem seg_scan_left_nonneg (M : Minsky2CM) (tape : List (TapeSym MinskySym))
    (base nx ny : ℕ) (hpos : 1 ≤ base) (_hlen : base + nx + ny < tape.length)
    (hx : ∀ i, (hi : i < nx) → ∃ hp, tape[base + i]'hp = .sym .x)
    (hy : ∀ i, (hi : i < ny) → ∃ hp, tape[base + nx + i]'hp = .sym .y)
    (q : MinskyPhase M.prog.length) (hq : q ≠ .acc) (ex ey : ℕ)
    (hstepX : 0 < nx → minskyStepFn M q (.sym .x) = some ((ex : ℤ), .L, q))
    (hstepY : 0 < ny → minskyStepFn M q (.sym .y) = some ((ey : ℤ), .L, q)) (c₀ : ℕ) :
    DetPathNoAcc (minskyTo2DOCN M) tape (nx + ny)
      ⟨q, c₀, base + nx + ny - 1⟩ ⟨q, c₀ + nx * ex + ny * ey, base - 1⟩ := by
  have hY : DetPathNoAcc (minskyTo2DOCN M) tape ny
      ⟨q, c₀, base + nx + ny - 1⟩ ⟨q, c₀ + ny * ey, base + nx - 1⟩ := by
    let cfg : ℕ → OCNCfg (MinskyPhase M.prog.length) :=
      fun i => ⟨q, c₀ + i * ey, base + nx + ny - 1 - i⟩
    have hrun := detPath_iterate_step (minskyTo2DOCN M) tape cfg ny (fun _ _ => hq) (fun i hi => by
      have idx_eq : base + nx + ny - 1 - i = base + nx + (ny - 1 - i) := by omega
      obtain ⟨hp, hsym⟩ := hy (ny - 1 - i) (by omega)
      have hp' : base + nx + ny - 1 - i < tape.length := by rw [idx_eq]; exact hp
      have hfn' : minskyStepFn M q (tape[base + nx + ny - 1 - i]'hp') = some ((ey : ℤ), .L, q) := by
        rw [show tape[base + nx + ny - 1 - i]'hp' = .sym .y by simp only [idx_eq]; exact hsym]
        exact hstepY (by omega)
      have hsum : ((c₀ + i * ey : ℕ) : ℤ) + (ey : ℤ) = ((c₀ + (i + 1) * ey : ℕ) : ℤ) := by
        push_cast; ring
      exact minsky_detStep_cfg M tape q q (c₀ + i * ey) (c₀ + (i + 1) * ey)
        (base + nx + ny - 1 - i) (base + nx + ny - 1 - (i + 1)) hq hp' hfn' hsum
        (movePos_L_eq (by omega) hp' (by omega)))
    simpa [cfg, show base + nx + ny - 1 - ny = base + nx - 1 by omega] using hrun
  have hX : DetPathNoAcc (minskyTo2DOCN M) tape nx
      ⟨q, c₀ + ny * ey, base + nx - 1⟩ ⟨q, c₀ + ny * ey + nx * ex, base - 1⟩ := by
    let cfg : ℕ → OCNCfg (MinskyPhase M.prog.length) :=
      fun i => ⟨q, c₀ + ny * ey + i * ex, base + nx - 1 - i⟩
    have hrun := detPath_iterate_step (minskyTo2DOCN M) tape cfg nx (fun _ _ => hq) (fun i hi => by
      have idx_eq : base + nx - 1 - i = base + (nx - 1 - i) := by omega
      obtain ⟨hp, hsym⟩ := hx (nx - 1 - i) (by omega)
      have hp' : base + nx - 1 - i < tape.length := by rw [idx_eq]; exact hp
      have hfn' : minskyStepFn M q (tape[base + nx - 1 - i]'hp') = some ((ex : ℤ), .L, q) := by
        rw [show tape[base + nx - 1 - i]'hp' = .sym .x by simp only [idx_eq]; exact hsym]
        exact hstepX (by omega)
      have hsum : ((c₀ + ny * ey + i * ex : ℕ) : ℤ) + (ex : ℤ) =
          ((c₀ + ny * ey + (i + 1) * ex : ℕ) : ℤ) := by
        push_cast; ring
      exact minsky_detStep_cfg M tape q q (c₀ + ny * ey + i * ex) (c₀ + ny * ey + (i + 1) * ex)
        (base + nx - 1 - i) (base + nx - 1 - (i + 1)) hq hp' hfn' hsum
        (movePos_L_eq (by omega) hp' (by omega)))
    simpa [cfg, show base + nx - 1 - nx = base - 1 by omega] using hrun
  have hcomp := detPath_trans hY hX
  simpa [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using hcomp

private theorem seg_scan_left_dec (M : Minsky2CM) (tape : List (TapeSym MinskySym))
    (base nx ny : ℕ) (hpos : 1 ≤ base) (hlen : base + nx + ny < tape.length)
    (hx : ∀ i, (hi : i < nx) → ∃ hp, tape[base + i]'hp = .sym .x)
    (hy : ∀ i, (hi : i < ny) → ∃ hp, tape[base + nx + i]'hp = .sym .y)
    (r : Fin 2) (q : MinskyPhase M.prog.length) (hq : q ≠ .acc)
    (hstepX : minskyStepFn M q (.sym .x) = some (if r = 0 then -1 else 0, .L, q))
    (hstepY : minskyStepFn M q (.sym .y) = some (if r = 1 then -1 else 0, .L, q))
    (c₀ : ℕ) :
    (regVal r nx ny ≤ c₀ →
      DetPathNoAcc (minskyTo2DOCN M) tape (nx + ny)
        ⟨q, c₀, base + nx + ny - 1⟩ ⟨q, c₀ - regVal r nx ny, base - 1⟩) ∧
    (c₀ < regVal r nx ny → DetStuckNoAcc (minskyTo2DOCN M) tape ⟨q, c₀, base + nx + ny - 1⟩) := by
  by_cases hr : r = 0
  · subst hr
    simp only [regVal, ↓reduceIte] at hstepX hstepY ⊢
    have h0ne1 : (0 : Fin 2) ≠ 1 := by decide
    simp only [h0ne1, ↓reduceIte] at hstepY
    have hY : DetPathNoAcc (minskyTo2DOCN M) tape ny
        ⟨q, c₀, base + nx + ny - 1⟩ ⟨q, c₀, base + nx - 1⟩ := by
      have hy' := seg_scan_left_nonneg M tape (base + nx) 0 ny (by omega) (by omega)
        (fun _ hi => absurd hi (Nat.not_lt_zero _))
        (fun i hi => by simpa [Nat.add_zero] using hy i hi) q hq 0 0
        (fun h => absurd h (Nat.not_lt_zero _)) (fun _ => hstepY) c₀
      simpa [show base + nx + 0 + ny - 1 = base + nx + ny - 1 by omega] using hy'
    constructor
    · intro hle
      have hX : DetPathNoAcc (minskyTo2DOCN M) tape nx
          ⟨q, c₀, base + nx - 1⟩ ⟨q, c₀ - nx, base - 1⟩ := by
        let cfg : ℕ → OCNCfg (MinskyPhase M.prog.length) := fun i => ⟨q, c₀ - i, base + nx - 1 - i⟩
        have hrun := detPath_iterate_step (minskyTo2DOCN M) tape cfg nx (fun _ _ => hq) (fun i hi => by
          have idx_eq : base + nx - 1 - i = base + (nx - 1 - i) := by omega
          obtain ⟨hp, hsym⟩ := hx (nx - 1 - i) (by omega)
          have hp' : base + nx - 1 - i < tape.length := by rw [idx_eq]; exact hp
          have hfn' : minskyStepFn M q (tape[base + nx - 1 - i]'hp') = some (-1, .L, q) := by
            rw [show tape[base + nx - 1 - i]'hp' = .sym .x by simp only [idx_eq]; exact hsym]
            exact hstepX
          exact minsky_detStep_cfg M tape q q (c₀ - i) (c₀ - (i + 1)) (base + nx - 1 - i)
            (base + nx - 1 - (i + 1)) hq hp' hfn' (by omega) (movePos_L_eq (by omega) hp' (by omega)))
        simpa [cfg, show base + nx - 1 - nx = base - 1 by omega] using hrun
      simpa [Nat.add_comm] using detPath_trans hY hX
    · intro hlt
      let cfg : ℕ → OCNCfg (MinskyPhase M.prog.length) := fun i => ⟨q, c₀ - i, base + nx - 1 - i⟩
      refine detPath_trans_stuck hY (detPath_iterate_stuck (minskyTo2DOCN M) tape cfg c₀
        (fun _ _ => hq) (fun i hi => by
          have idx_eq : base + nx - 1 - i = base + (nx - 1 - i) := by omega
          obtain ⟨hp, hsym⟩ := hx (nx - 1 - i) (by omega)
          have hp' : base + nx - 1 - i < tape.length := by rw [idx_eq]; exact hp
          have hfn' : minskyStepFn M q (tape[base + nx - 1 - i]'hp') = some (-1, .L, q) := by
            rw [show tape[base + nx - 1 - i]'hp' = .sym .x by simp only [idx_eq]; exact hsym]
            exact hstepX
          exact minsky_detStep_cfg M tape q q (c₀ - i) (c₀ - (i + 1)) (base + nx - 1 - i)
            (base + nx - 1 - (i + 1)) hq hp' hfn' (by omega) (movePos_L_eq (by omega) hp' (by omega))) ?_)
      have idx_eq : base + nx - 1 - c₀ = base + (nx - 1 - c₀) := by omega
      obtain ⟨hp, hsym⟩ := hx (nx - 1 - c₀) (by omega)
      have hp' : base + nx - 1 - c₀ < tape.length := by rw [idx_eq]; exact hp
      exact minsky_detStep_none_of_neg M tape hq (hp := hp')
        (by rw [show tape[base + nx - 1 - c₀]'hp' = .sym .x by simp only [idx_eq]; exact hsym]; exact hstepX)
        (by dsimp [cfg]; omega)
  · have hr1 : r = 1 := Fin.ext (by omega)
    subst hr1
    have h1ne0 : (1 : Fin 2) ≠ 0 := by decide
    simp only [regVal, h1ne0, ↓reduceIte] at hstepX hstepY ⊢
    constructor
    · intro hle
      have hY : DetPathNoAcc (minskyTo2DOCN M) tape ny
          ⟨q, c₀, base + nx + ny - 1⟩ ⟨q, c₀ - ny, base + nx - 1⟩ := by
        let cfg : ℕ → OCNCfg (MinskyPhase M.prog.length) :=
          fun i => ⟨q, c₀ - i, base + nx + ny - 1 - i⟩
        have hrun := detPath_iterate_step (minskyTo2DOCN M) tape cfg ny (fun _ _ => hq) (fun i hi => by
          have idx_eq : base + nx + ny - 1 - i = base + nx + (ny - 1 - i) := by omega
          obtain ⟨hp, hsym⟩ := hy (ny - 1 - i) (by omega)
          have hp' : base + nx + ny - 1 - i < tape.length := by rw [idx_eq]; exact hp
          have hfn' : minskyStepFn M q (tape[base + nx + ny - 1 - i]'hp') = some (-1, .L, q) := by
            rw [show tape[base + nx + ny - 1 - i]'hp' = .sym .y by simp only [idx_eq]; exact hsym]
            exact hstepY
          exact minsky_detStep_cfg M tape q q (c₀ - i) (c₀ - (i + 1)) (base + nx + ny - 1 - i)
            (base + nx + ny - 1 - (i + 1)) hq hp' hfn' (by omega) (movePos_L_eq (by omega) hp' (by omega)))
        simpa [cfg, show base + nx + ny - 1 - ny = base + nx - 1 by omega] using hrun
      have hX : DetPathNoAcc (minskyTo2DOCN M) tape nx
          ⟨q, c₀ - ny, base + nx - 1⟩ ⟨q, c₀ - ny, base - 1⟩ := by
        have hx' := seg_scan_left_nonneg M tape base nx 0 hpos (by omega) hx
          (fun _ hi => absurd hi (Nat.not_lt_zero _)) q hq 0 0
          (fun _ => hstepX) (fun h => absurd h (Nat.not_lt_zero _)) (c₀ - ny)
        simpa using hx'
      simpa [Nat.add_comm] using detPath_trans hY hX
    · intro hlt
      let cfg : ℕ → OCNCfg (MinskyPhase M.prog.length) :=
        fun i => ⟨q, c₀ - i, base + nx + ny - 1 - i⟩
      refine detPath_iterate_stuck (minskyTo2DOCN M) tape cfg c₀ (fun _ _ => hq) (fun i hi => by
        have idx_eq : base + nx + ny - 1 - i = base + nx + (ny - 1 - i) := by omega
        obtain ⟨hp, hsym⟩ := hy (ny - 1 - i) (by omega)
        have hp' : base + nx + ny - 1 - i < tape.length := by rw [idx_eq]; exact hp
        have hfn' : minskyStepFn M q (tape[base + nx + ny - 1 - i]'hp') = some (-1, .L, q) := by
          rw [show tape[base + nx + ny - 1 - i]'hp' = .sym .y by simp only [idx_eq]; exact hsym]
          exact hstepY
        exact minsky_detStep_cfg M tape q q (c₀ - i) (c₀ - (i + 1)) (base + nx + ny - 1 - i)
          (base + nx + ny - 1 - (i + 1)) hq hp' hfn' (by omega) (movePos_L_eq (by omega) hp' (by omega))) ?_
      have idx_eq : base + nx + ny - 1 - c₀ = base + nx + (ny - 1 - c₀) := by omega
      obtain ⟨hp, hsym⟩ := hy (ny - 1 - c₀) (by omega)
      have hp' : base + nx + ny - 1 - c₀ < tape.length := by rw [idx_eq]; exact hp
      exact minsky_detStep_none_of_neg M tape hq (hp := hp')
        (by rw [show tape[base + nx + ny - 1 - c₀]'hp' = .sym .y by simp only [idx_eq]; exact hsym]; exact hstepY)
        (by dsimp [cfg]; omega)

private theorem run_check_cycle (M : Minsky2CM) (W : TraceWindow) (r : Fin 2) (δ : RegDelta)
    (wrap : CheckStage → MinskyPhase M.prog.length) (after : MinskyPhase M.prog.length)
    (hwrap : CheckWrapSpec M r δ wrap after) :
    (deltaSpec δ (regVal r W.x₁ W.y₁) (regVal r W.x₂ W.y₂) →
      ∃ n, DetPathNoAcc (minskyTo2DOCN M) (fullTape W.word) n
        ⟨wrap .toLeftHash, 0, W.posM⟩ ⟨after, 0, W.posM + 1⟩) ∧
    (¬ deltaSpec δ (regVal r W.x₁ W.y₁) (regVal r W.x₂ W.y₂) →
      DetStuckNoAcc (minskyTo2DOCN M) (fullTape W.word) ⟨wrap .toLeftHash, 0, W.posM⟩) := by
  let A := regVal r W.x₁ W.y₁
  let B := regVal r W.x₂ W.y₂
  have hw_len := W.posR_add_one_lt
  have hposL : 1 ≤ W.posL := by simp [TraceWindow.posL]
  have hposM_eq : W.posM = W.posL + W.x₁ + W.y₁ + 1 := by
    simp [TraceWindow.posL, TraceWindow.posM]
  have hposR_eq : W.posR = W.posM + W.x₂ + W.y₂ + 1 := by
    simp [TraceWindow.posM, TraceWindow.posR]
  have hx1 : ∀ i, (hi : i < W.x₁) → ∃ hp, (fullTape W.word)[(W.posL + 1) + i]'hp = .sym .x :=
    fun i hi => ⟨_, W.sym_seg1_x hi⟩
  have hy1 : ∀ i, (hi : i < W.y₁) → ∃ hp, (fullTape W.word)[(W.posL + 1) + W.x₁ + i]'hp = .sym .y :=
    fun i hi => ⟨_, W.sym_seg1_y hi⟩
  have hx2 : ∀ i, (hi : i < W.x₂) → ∃ hp, (fullTape W.word)[(W.posM + 1) + i]'hp = .sym .x :=
    fun i hi => ⟨_, W.sym_seg2_x hi⟩
  have hy2 : ∀ i, (hi : i < W.y₂) → ∃ hp, (fullTape W.word)[(W.posM + 1) + W.x₂ + i]'hp = .sym .y :=
    fun i hi => ⟨_, W.sym_seg2_y hi⟩
  have hStepHash : DetPathNoAcc (minskyTo2DOCN M) (fullTape W.word) 1
      ⟨wrap .toLeftHash, 0, W.posM⟩ ⟨wrap .toLeftScan, 0, W.posM - 1⟩ :=
    minsky_step_one M (fullTape W.word) (wrap .toLeftHash) (wrap .toLeftScan) 0 0 W.posM
      (W.posM - 1) (hwrap.1 .toLeftHash) (by omega)
      (by rw [W.sym_posM]; exact hwrap.2.1 .toLeftHash (.sym .hash) 0 .L .toLeftScan rfl) rfl
      (movePos_L_eq (by omega) (by omega) rfl)
  have hScanL : DetPathNoAcc (minskyTo2DOCN M) (fullTape W.word) (W.x₁ + W.y₁)
      ⟨wrap .toLeftScan, 0, W.posM - 1⟩ ⟨wrap .toLeftScan, 0, W.posL⟩ := by
    have h := seg_scan_left_nonneg M (fullTape W.word) (W.posL + 1) W.x₁ W.y₁ (by omega)
      (by omega) hx1 hy1 (wrap .toLeftScan) (hwrap.1 .toLeftScan) 0 0
      (fun _ => hwrap.2.1 .toLeftScan (.sym .x) 0 .L .toLeftScan rfl)
      (fun _ => hwrap.2.1 .toLeftScan (.sym .y) 0 .L .toLeftScan rfl) 0
    rw [show W.posL + 1 + W.x₁ + W.y₁ - 1 = W.posM - 1 by omega, Nat.add_zero, Nat.mul_zero,
      Nat.add_zero, show W.posL + 1 - 1 = W.posL by omega] at h
    exact h
  have hTurnL1 : DetPathNoAcc (minskyTo2DOCN M) (fullTape W.word) 1
      ⟨wrap .toLeftScan, 0, W.posL⟩ ⟨wrap .p1Seg1, 0, W.posL + 1⟩ :=
    minsky_step_one M (fullTape W.word) (wrap .toLeftScan) (wrap .p1Seg1) 0 0 W.posL
      (W.posL + 1) (hwrap.1 .toLeftScan) (by omega)
      (by rw [W.sym_posL]; exact hwrap.2.1 .toLeftScan (.sym .hash) 0 .R .p1Seg1 rfl) rfl
      (movePos_R_of_lt (by omega))
  have hrX01 (st : CheckStage) (d : Dir) (c₀ c₁ : ℤ)
      (h : checkStageStep r δ st (.sym .x) = some (if .x = regSym r then c₀ else c₁, d, some st)) :
      minskyStepFn M (wrap st) (.sym .x) = some (if r = 0 then c₀ else c₁, d, wrap st) := by
    rcases fin2_eq_zero_or_one r with rfl | rfl
    · exact hwrap.2.1 st (.sym .x) c₀ d st (by simpa [regSym] using h)
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      simpa [h10] using hwrap.2.1 st (.sym .x) c₁ d st (by simpa [regSym] using h)
  have hrY01 (st : CheckStage) (d : Dir) (c₀ c₁ : ℤ)
      (h : checkStageStep r δ st (.sym .y) = some (if .y = regSym r then c₀ else c₁, d, some st)) :
      minskyStepFn M (wrap st) (.sym .y) = some (if r = 1 then c₀ else c₁, d, wrap st) := by
    rcases fin2_eq_zero_or_one r with rfl | rfl
    · have h01 : (0 : Fin 2) ≠ 1 := by decide
      simpa [h01] using hwrap.2.1 st (.sym .y) c₁ d st (by simpa [regSym] using h)
    · exact hwrap.2.1 st (.sym .y) c₀ d st (by simpa [regSym] using h)
  have hrX_nat (st : CheckStage) (d : Dir) (n₀ n₁ : ℕ)
      (h : checkStageStep r δ st (.sym .x) =
        some (if .x = regSym r then (n₀ : ℤ) else (n₁ : ℤ), d, some st)) :
      minskyStepFn M (wrap st) (.sym .x) =
        some (((if r = 0 then n₀ else n₁ : ℕ) : ℤ), d, wrap st) := by
    rcases fin2_eq_zero_or_one r with rfl | rfl
    · exact hwrap.2.1 st (.sym .x) n₀ d st (by simpa [regSym] using h)
    · have h10 : (1 : Fin 2) ≠ 0 := by decide
      simpa [h10] using hwrap.2.1 st (.sym .x) n₁ d st (by simpa [regSym] using h)
  have hrY_nat (st : CheckStage) (d : Dir) (n₀ n₁ : ℕ)
      (h : checkStageStep r δ st (.sym .y) =
        some (if .y = regSym r then (n₀ : ℤ) else (n₁ : ℤ), d, some st)) :
      minskyStepFn M (wrap st) (.sym .y) =
        some (((if r = 1 then n₀ else n₁ : ℕ) : ℤ), d, wrap st) := by
    rcases fin2_eq_zero_or_one r with rfl | rfl
    · have h01 : (0 : Fin 2) ≠ 1 := by decide
      simpa [h01] using hwrap.2.1 st (.sym .y) n₁ d st (by simpa [regSym] using h)
    · exact hwrap.2.1 st (.sym .y) n₀ d st (by simpa [regSym] using h)
  have hP1Seg1 : DetPathNoAcc (minskyTo2DOCN M) (fullTape W.word) (W.x₁ + W.y₁)
      ⟨wrap .p1Seg1, 0, W.posL + 1⟩ ⟨wrap .p1Seg1, A, W.posM⟩ := by
    have h := seg_scan_right_nonneg M (fullTape W.word) (W.posL + 1) W.x₁ W.y₁ (by omega)
      hx1 hy1 (wrap .p1Seg1) (hwrap.1 .p1Seg1)
      (if r = 0 then 1 else 0) (if r = 1 then 1 else 0)
      (fun _ => hrX_nat .p1Seg1 .R 1 0 (by simp [checkStageStep]))
      (fun _ => hrY_nat .p1Seg1 .R 1 0 (by simp [checkStageStep])) 0
    have hA : 0 + W.x₁ * (if r = 0 then 1 else 0) + W.y₁ * (if r = 1 then 1 else 0) = A := by
      rcases fin2_eq_zero_or_one r with rfl | rfl <;> simp [A, regVal]
    rw [hA, show W.posL + 1 + W.x₁ + W.y₁ = W.posM by omega] at h
    exact h
  have hPreP1 := detPath_trans (detPath_trans (detPath_trans hStepHash hScanL) hTurnL1) hP1Seg1
  have hfnP1Hash : minskyStepFn M (wrap .p1Seg1) (.sym .hash) = some (deltaP1 δ, .R, wrap .p1Seg2) :=
    hwrap.2.1 .p1Seg1 (.sym .hash) (deltaP1 δ) .R .p1Seg2 (by simp [checkStageStep])
  have hfnP1Seg2X := hrX01 .p1Seg2 .R (-1) 0 (by simp [checkStageStep])
  have hfnP1Seg2Y := hrY01 .p1Seg2 .R (-1) 0 (by simp [checkStageStep])
  have hfnP2Seg2X := hrX_nat .p2Seg2 .L 1 0 (by simp [checkStageStep])
  have hfnP2Seg2Y := hrY_nat .p2Seg2 .L 1 0 (by simp [checkStageStep])
  have hfnP2Seg1X := hrX01 .p2Seg1 .L (-1) 0 (by simp [checkStageStep])
  have hfnP2Seg1Y := hrY01 .p2Seg1 .L (-1) 0 (by simp [checkStageStep])
  have hfnP3Seg2X := hrX_nat .p3Seg2 .L 1 0 (by simp [checkStageStep])
  have hfnP3Seg2Y := hrY_nat .p3Seg2 .L 1 0 (by simp [checkStageStep])
  have hfnP3Seg1X := hrX01 .p3Seg1 .L (-1) 0 (by simp [checkStageStep])
  have hfnP3Seg1Y := hrY01 .p3Seg1 .L (-1) 0 (by simp [checkStageStep])
  let afterP2 :
      DetPathNoAcc (minskyTo2DOCN M) (fullTape W.word) (W.x₁ + W.y₁ + 1 + W.x₂ + W.y₂ + 1 + W.x₂ + W.y₂)
        ⟨wrap .p3Skip1, 0, W.posL + 1⟩ ⟨wrap .p3Seg2, B, W.posM⟩ := by
    have hs1 := seg_scan_right_nonneg M (fullTape W.word) (W.posL + 1) W.x₁ W.y₁ (by omega)
      hx1 hy1 (wrap .p3Skip1) (hwrap.1 .p3Skip1) 0 0
      (fun _ => hwrap.2.1 .p3Skip1 (.sym .x) 0 .R .p3Skip1 rfl)
      (fun _ => hwrap.2.1 .p3Skip1 (.sym .y) 0 .R .p3Skip1 rfl) 0
    have hs1h : DetPathNoAcc (minskyTo2DOCN M) (fullTape W.word) 1
        ⟨wrap .p3Skip1, 0, W.posM⟩ ⟨wrap .p3Skip2, 0, W.posM + 1⟩ :=
      minsky_step_one M (fullTape W.word) (wrap .p3Skip1) (wrap .p3Skip2) 0 0 W.posM
        (W.posM + 1) (hwrap.1 .p3Skip1) (by omega)
        (by rw [W.sym_posM]; exact hwrap.2.1 .p3Skip1 (.sym .hash) 0 .R .p3Skip2 rfl) rfl
        (movePos_R_of_lt (by omega))
    have hs2 := seg_scan_right_nonneg M (fullTape W.word) (W.posM + 1) W.x₂ W.y₂ (by omega)
      hx2 hy2 (wrap .p3Skip2) (hwrap.1 .p3Skip2) 0 0
      (fun _ => hwrap.2.1 .p3Skip2 (.sym .x) 0 .R .p3Skip2 rfl)
      (fun _ => hwrap.2.1 .p3Skip2 (.sym .y) 0 .R .p3Skip2 rfl) 0
    have hs2h : DetPathNoAcc (minskyTo2DOCN M) (fullTape W.word) 1
        ⟨wrap .p3Skip2, 0, W.posR⟩ ⟨wrap .p3Seg2, 0, W.posR - 1⟩ :=
      minsky_step_one M (fullTape W.word) (wrap .p3Skip2) (wrap .p3Seg2) 0 0 W.posR
        (W.posR - 1) (hwrap.1 .p3Skip2) (by omega)
        (by rw [W.sym_posR]; exact hwrap.2.1 .p3Skip2 (.sym .hash) 0 .L .p3Seg2 rfl) rfl
        (movePos_L_eq (by omega) (by omega) rfl)
    have hs3 := seg_scan_left_nonneg M (fullTape W.word) (W.posM + 1) W.x₂ W.y₂ (by omega)
      (by omega) hx2 hy2 (wrap .p3Seg2) (hwrap.1 .p3Seg2)
      (if r = 0 then 1 else 0) (if r = 1 then 1 else 0) (fun _ => hfnP3Seg2X) (fun _ => hfnP3Seg2Y) 0
    have hB : 0 + W.x₂ * (if r = 0 then 1 else 0) + W.y₂ * (if r = 1 then 1 else 0) = B := by
      rcases fin2_eq_zero_or_one r with rfl | rfl <;> simp [B, regVal]
    rw [show W.posL + 1 + W.x₁ + W.y₁ = W.posM by omega, Nat.add_zero, Nat.mul_zero, Nat.add_zero] at hs1
    rw [show W.posM + 1 + W.x₂ + W.y₂ = W.posR by omega, Nat.add_zero, Nat.mul_zero, Nat.add_zero] at hs2
    rw [show W.posM + 1 + W.x₂ + W.y₂ - 1 = W.posR - 1 by omega, hB,
      show W.posM + 1 - 1 = W.posM by omega] at hs3
    have hall := detPath_trans (detPath_trans (detPath_trans (detPath_trans hs1 hs1h) hs2) hs2h) hs3
    simpa [Nat.add_assoc] using hall
  have retTail : DetPathNoAcc (minskyTo2DOCN M) (fullTape W.word) (W.x₁ + W.y₁ + 1)
      ⟨wrap .retToMid, 0, W.posL + 1⟩ ⟨after, 0, W.posM + 1⟩ := by
    have hr1 := seg_scan_right_nonneg M (fullTape W.word) (W.posL + 1) W.x₁ W.y₁ (by omega)
      hx1 hy1 (wrap .retToMid) (hwrap.1 .retToMid) 0 0
      (fun _ => hwrap.2.1 .retToMid (.sym .x) 0 .R .retToMid rfl)
      (fun _ => hwrap.2.1 .retToMid (.sym .y) 0 .R .retToMid rfl) 0
    rw [show W.posL + 1 + W.x₁ + W.y₁ = W.posM by omega, Nat.add_zero, Nat.mul_zero, Nat.add_zero] at hr1
    have hr2 : DetPathNoAcc (minskyTo2DOCN M) (fullTape W.word) 1
        ⟨wrap .retToMid, 0, W.posM⟩ ⟨after, 0, W.posM + 1⟩ :=
      minsky_step_one M (fullTape W.word) (wrap .retToMid) after 0 0 W.posM (W.posM + 1)
        (hwrap.1 .retToMid) (by omega)
        (by rw [W.sym_posM]; exact hwrap.2.2.1 .retToMid (.sym .hash) 0 .R (by simp [checkStageStep]))
        rfl (movePos_R_of_lt (by omega))
    exact detPath_trans hr1 hr2
  -- Now evaluate both directions uniformly by checking `0 ≤ (A : ℤ) + deltaP1 δ` (`A'`) and `B ≤ A'`.
  by_cases hA : (A : ℤ) + deltaP1 δ < 0
  · have hnd : ¬ deltaSpec δ A B := by
      cases δ <;> simp [deltaP1, deltaSpec] at hA ⊢ <;> omega
    have hstuck : DetStuckNoAcc (minskyTo2DOCN M) (fullTape W.word) ⟨wrap .toLeftHash, 0, W.posM⟩ :=
      detPath_trans_stuck hPreP1 (detStuck_zero (hwrap.1 .p1Seg1)
        (minsky_detStep_none_of_neg M (fullTape W.word) (hwrap.1 .p1Seg1)
          (by rw [W.sym_posM]; exact hfnP1Hash) hA))
    exact ⟨fun hd => absurd hd hnd, fun _ => hstuck⟩
  · have hA_nonneg : 0 ≤ (A : ℤ) + deltaP1 δ := by omega
    let A' : ℕ := ((A : ℤ) + deltaP1 δ).toNat
    have hA'_eq : (A' : ℤ) = (A : ℤ) + deltaP1 δ := Int.toNat_of_nonneg hA_nonneg
    have hStepMid1 : DetPathNoAcc (minskyTo2DOCN M) (fullTape W.word) 1
        ⟨wrap .p1Seg1, A, W.posM⟩ ⟨wrap .p1Seg2, A', W.posM + 1⟩ :=
      minsky_step_one M (fullTape W.word) (wrap .p1Seg1) (wrap .p1Seg2) A A' W.posM (W.posM + 1)
        (hwrap.1 .p1Seg1) (by omega) (by rw [W.sym_posM]; exact hfnP1Hash) hA'_eq.symm
        (movePos_R_of_lt (by omega))
    have hP1Seg2 := seg_scan_right_dec M (fullTape W.word) (W.posM + 1) W.x₂ W.y₂ (by omega)
      hx2 hy2 r (wrap .p1Seg2) (hwrap.1 .p1Seg2) hfnP1Seg2X hfnP1Seg2Y A'
    by_cases hBA' : A' < B
    · have hnd : ¬ deltaSpec δ A B := by
        cases δ <;> simp [deltaP1, deltaSpec, A'] at hA_nonneg hA'_eq hBA' ⊢ <;> omega
      have hstuck := detPath_trans_stuck (detPath_trans hPreP1 hStepMid1) (hP1Seg2.2 hBA')
      exact ⟨fun hd => absurd hd hnd, fun _ => hstuck⟩
    · have hBA'_le : B ≤ A' := Nat.le_of_not_lt hBA'
      have hP1Seg2_ok := hP1Seg2.1 hBA'_le
      rw [show W.posM + 1 + W.x₂ + W.y₂ = W.posR by omega] at hP1Seg2_ok
      have hTurnR1 : DetPathNoAcc (minskyTo2DOCN M) (fullTape W.word) 1
          ⟨wrap .p1Seg2, A' - B, W.posR⟩ ⟨wrap .p2Seg2, A' - B, W.posR - 1⟩ :=
        minsky_step_one M (fullTape W.word) (wrap .p1Seg2) (wrap .p2Seg2) (A' - B) (A' - B) W.posR
          (W.posR - 1) (hwrap.1 .p1Seg2) (by omega)
          (by rw [W.sym_posR]; exact hwrap.2.1 .p1Seg2 (.sym .hash) 0 .L .p2Seg2 rfl) rfl
          (movePos_L_eq (by omega) (by omega) rfl)
      have hP2Seg2 : DetPathNoAcc (minskyTo2DOCN M) (fullTape W.word) (W.x₂ + W.y₂)
          ⟨wrap .p2Seg2, A' - B, W.posR - 1⟩ ⟨wrap .p2Seg2, A', W.posM⟩ := by
        have h := seg_scan_left_nonneg M (fullTape W.word) (W.posM + 1) W.x₂ W.y₂ (by omega)
          (by omega) hx2 hy2 (wrap .p2Seg2) (hwrap.1 .p2Seg2)
          (if r = 0 then 1 else 0) (if r = 1 then 1 else 0)
          (fun _ => hfnP2Seg2X) (fun _ => hfnP2Seg2Y) (A' - B)
        have hsum : (A' - B) + W.x₂ * (if r = 0 then 1 else 0) + W.y₂ * (if r = 1 then 1 else 0) =
            A' := by
          have : W.x₂ * (if r = 0 then 1 else 0) + W.y₂ * (if r = 1 then 1 else 0) = B := by
            rcases fin2_eq_zero_or_one r with rfl | rfl <;> simp [B, regVal]
          omega
        rw [show W.posM + 1 + W.x₂ + W.y₂ - 1 = W.posR - 1 by omega, hsum,
          show W.posM + 1 - 1 = W.posM by omega] at h
        exact h
      have hStepMid2 : DetPathNoAcc (minskyTo2DOCN M) (fullTape W.word) 1
          ⟨wrap .p2Seg2, A', W.posM⟩ ⟨wrap .p2Seg1, A, W.posM - 1⟩ := by
        have hp2_val : (A' : ℤ) + deltaP2 δ = (A : ℤ) := by
          cases δ <;> (simp [deltaP1, deltaP2, A'] at hA'_eq ⊢; try omega)
        exact minsky_step_one M (fullTape W.word) (wrap .p2Seg2) (wrap .p2Seg1) A' A W.posM
          (W.posM - 1) (hwrap.1 .p2Seg2) (by omega)
          (by
            rw [W.sym_posM]
            exact hwrap.2.1 .p2Seg2 (.sym .hash) (deltaP2 δ) .L .p2Seg1 (by simp [checkStageStep]))
          hp2_val (movePos_L_eq (by omega) (by omega) rfl)
      have hP2Seg1 := seg_scan_left_dec M (fullTape W.word) (W.posL + 1) W.x₁ W.y₁ (by omega)
        (by omega) hx1 hy1 r (wrap .p2Seg1) (hwrap.1 .p2Seg1) hfnP2Seg1X hfnP2Seg1Y A
      have hP2Seg1_ok := hP2Seg1.1 le_rfl
      rw [show W.posL + 1 + W.x₁ + W.y₁ - 1 = W.posM - 1 by omega, Nat.sub_self,
        show W.posL + 1 - 1 = W.posL by omega] at hP2Seg1_ok
      have hTurnL2 : DetPathNoAcc (minskyTo2DOCN M) (fullTape W.word) 1
          ⟨wrap .p2Seg1, 0, W.posL⟩ ⟨wrap .p3Skip1, 0, W.posL + 1⟩ :=
        minsky_step_one M (fullTape W.word) (wrap .p2Seg1) (wrap .p3Skip1) 0 0 W.posL
          (W.posL + 1) (hwrap.1 .p2Seg1) (by omega)
          (by rw [W.sym_posL]; exact hwrap.2.1 .p2Seg1 (.sym .hash) 0 .R .p3Skip1 rfl) rfl
          (movePos_R_of_lt (by omega))
      have hThroughP3Seg2 := detPath_trans
        (detPath_trans (detPath_trans (detPath_trans (detPath_trans (detPath_trans
          (detPath_trans hPreP1 hStepMid1) hP1Seg2_ok) hTurnR1) hP2Seg2) hStepMid2) hP2Seg1_ok)
        (detPath_trans hTurnL2 afterP2)
      have hfnP3Hash : minskyStepFn M (wrap .p3Seg2) (.sym .hash) =
          some (deltaP2 δ, .L, wrap .p3Seg1) :=
        hwrap.2.1 .p3Seg2 (.sym .hash) (deltaP2 δ) .L .p3Seg1 (by simp [checkStageStep])
      by_cases hB : (B : ℤ) + deltaP2 δ < 0
      · have hnd : ¬ deltaSpec δ A B := by
          cases δ <;> simp [deltaP2, deltaSpec] at hB ⊢ <;> omega
        have hstuck := detPath_trans_stuck hThroughP3Seg2 (detStuck_zero (hwrap.1 .p3Seg2)
          (minsky_detStep_none_of_neg M (fullTape W.word) (hwrap.1 .p3Seg2)
            (by rw [W.sym_posM]; exact hfnP3Hash) hB))
        exact ⟨fun hd => absurd hd hnd, fun _ => hstuck⟩
      · have hB_nonneg : 0 ≤ (B : ℤ) + deltaP2 δ := by omega
        let B' : ℕ := ((B : ℤ) + deltaP2 δ).toNat
        have hB'_eq : (B' : ℤ) = (B : ℤ) + deltaP2 δ := Int.toNat_of_nonneg hB_nonneg
        have hStepMid3 : DetPathNoAcc (minskyTo2DOCN M) (fullTape W.word) 1
            ⟨wrap .p3Seg2, B, W.posM⟩ ⟨wrap .p3Seg1, B', W.posM - 1⟩ :=
          minsky_step_one M (fullTape W.word) (wrap .p3Seg2) (wrap .p3Seg1) B B' W.posM
            (W.posM - 1) (hwrap.1 .p3Seg2) (by omega)
            (by rw [W.sym_posM]; exact hfnP3Hash) hB'_eq.symm
            (movePos_L_eq (by omega) (by omega) rfl)
        have hP3Seg1 := seg_scan_left_dec M (fullTape W.word) (W.posL + 1) W.x₁ W.y₁ (by omega)
          (by omega) hx1 hy1 r (wrap .p3Seg1) (hwrap.1 .p3Seg1) hfnP3Seg1X hfnP3Seg1Y B'
        have hrel : (deltaSpec δ A B ↔ A ≤ B') ∧ (A ≤ B' → B' - A = 0) := by
          cases δ <;> (simp [deltaP1, deltaP2, deltaSpec] at hA'_eq hB'_eq ⊢; omega)
        by_cases hAB' : B' < A
        · have hnd : ¬ deltaSpec δ A B := fun hd => by have := hrel.1.mp hd; omega
          have hstuck := detPath_trans_stuck (detPath_trans hThroughP3Seg2 hStepMid3)
            (by simpa [show W.posL + 1 + W.x₁ + W.y₁ - 1 = W.posM - 1 by omega] using hP3Seg1.2 hAB')
          exact ⟨fun hd => absurd hd hnd, fun _ => hstuck⟩
        · have hAB'_le : A ≤ B' := Nat.le_of_not_lt hAB'
          have hd_ok : deltaSpec δ A B := hrel.1.mpr hAB'_le
          have hBA_zero : B' - A = 0 := hrel.2 hAB'_le
          have hP3Seg1_ok := hP3Seg1.1 hAB'_le
          rw [show W.posL + 1 + W.x₁ + W.y₁ - 1 = W.posM - 1 by omega, hBA_zero,
            show W.posL + 1 - 1 = W.posL by omega] at hP3Seg1_ok
          have hTurnL3 : DetPathNoAcc (minskyTo2DOCN M) (fullTape W.word) 1
              ⟨wrap .p3Seg1, 0, W.posL⟩ ⟨wrap .retToMid, 0, W.posL + 1⟩ :=
            minsky_step_one M (fullTape W.word) (wrap .p3Seg1) (wrap .retToMid) 0 0 W.posL
              (W.posL + 1) (hwrap.1 .p3Seg1) (by omega)
              (by rw [W.sym_posL]; exact hwrap.2.1 .p3Seg1 (.sym .hash) 0 .R .retToMid rfl) rfl
              (movePos_R_of_lt (by omega))
          have hfull := detPath_trans
            (detPath_trans (detPath_trans hThroughP3Seg2 hStepMid3) hP3Seg1_ok)
            (detPath_trans hTurnL3 retTail)
          exact ⟨fun _ => ⟨_, hfull⟩, fun hnot => absurd hd_ok hnot⟩

private theorem run_probe (M : Minsky2CM) (W : TraceWindow) (r : Fin 2)
    (z s : Fin (M.prog.length + 1)) :
    let dx := if 0 < regVal r W.x₁ W.y₁ then (if r = 0 then RegDelta.dec else .same) else .same
    let dy := if 0 < regVal r W.x₁ W.y₁ then (if r = 1 then RegDelta.dec else .same) else .same
    let nextPC := if 0 < regVal r W.x₁ W.y₁ then s else z
    ∃ n, DetPathNoAcc (minskyTo2DOCN M) (fullTape W.word) n
      ⟨.probeHash r z s, 0, W.posM⟩ ⟨.checkX .toLeftInit dx dy nextPC, 0, W.posM + 1⟩ := by
  intro dx dy nextPC
  have hw_len := W.posR_add_one_lt
  have hposL : 1 ≤ W.posL := by simp [TraceWindow.posL]
  have hposM_eq : W.posM = W.posL + W.x₁ + W.y₁ + 1 := by
    simp [TraceWindow.posL, TraceWindow.posM]
  have hposR_eq : W.posR = W.posM + W.x₂ + W.y₂ + 1 := by
    simp [TraceWindow.posM, TraceWindow.posR]
  have hp1 : DetPathNoAcc (minskyTo2DOCN M) (fullTape W.word) 1
      ⟨.probeHash r z s, 0, W.posM⟩ ⟨.probeScan r false z s, 0, W.posM - 1⟩ :=
    minsky_step_one M (fullTape W.word) (.probeHash r z s) (.probeScan r false z s) 0 0 W.posM
      (W.posM - 1) (by simp) (by omega) (by rw [W.sym_posM]; rfl) rfl
      (movePos_L_eq (by omega) (by omega) rfl)
  have hScanY : DetPathNoAcc (minskyTo2DOCN M) (fullTape W.word) W.y₁
      ⟨.probeScan r false z s, 0, W.posM - 1⟩
      ⟨.probeScan r (decide (0 < W.y₁ ∧ r = 1)) z s, 0, W.posL + W.x₁⟩ := by
    let cfg : ℕ → OCNCfg (MinskyPhase M.prog.length) := fun i =>
      ⟨.probeScan r (decide (0 < i ∧ r = 1)) z s, 0, W.posM - 1 - i⟩
    have hrun := detPath_iterate_step (minskyTo2DOCN M) (fullTape W.word) cfg W.y₁
      (fun _ _ => by simp [minskyTo2DOCN]) (fun i hi => by
        have idx_eq : W.posM - 1 - i = W.posL + 1 + W.x₁ + (W.y₁ - 1 - i) := by omega
        have hsym := W.sym_seg1_y (by omega : W.y₁ - 1 - i < W.y₁)
        have hbool : (decide (0 < i ∧ r = 1) || decide (r = 1)) = decide (0 < i + 1 ∧ r = 1) := by
          cases i <;> simp
        have hfn' : minskyStepFn M (.probeScan r (decide (0 < i ∧ r = 1)) z s)
            ((fullTape W.word)[W.posM - 1 - i]'(by omega)) =
            some (0, .L, .probeScan r (decide (0 < i + 1 ∧ r = 1)) z s) := by
          rw [show (fullTape W.word)[W.posM - 1 - i]'(by omega) = .sym .y from by
            simp only [idx_eq]; exact hsym]
          dsimp only [minskyStepFn]; rw [hbool]
        exact minsky_detStep_cfg M (fullTape W.word) (.probeScan r (decide (0 < i ∧ r = 1)) z s)
          (.probeScan r (decide (0 < i + 1 ∧ r = 1)) z s) 0 0 (W.posM - 1 - i)
          (W.posM - 1 - (i + 1)) (by simp) (by omega) hfn' rfl
          (movePos_L_eq (by omega) (by omega) (by omega)))
    simpa [cfg, show W.posM - 1 - W.y₁ = W.posL + W.x₁ by omega] using hrun
  have hScanX : DetPathNoAcc (minskyTo2DOCN M) (fullTape W.word) W.x₁
      ⟨.probeScan r (decide (0 < W.y₁ ∧ r = 1)) z s, 0, W.posL + W.x₁⟩
      ⟨.probeScan r (decide ((0 < W.y₁ ∧ r = 1) ∨ (0 < W.x₁ ∧ r = 0))) z s, 0, W.posL⟩ := by
    let cfg : ℕ → OCNCfg (MinskyPhase M.prog.length) := fun i =>
      ⟨.probeScan r (decide ((0 < W.y₁ ∧ r = 1) ∨ (0 < i ∧ r = 0))) z s, 0, W.posL + W.x₁ - i⟩
    have hrun := detPath_iterate_step (minskyTo2DOCN M) (fullTape W.word) cfg W.x₁
      (fun _ _ => by simp [minskyTo2DOCN]) (fun i hi => by
        have idx_eq : W.posL + W.x₁ - i = W.posL + 1 + (W.x₁ - 1 - i) := by omega
        have hsym := W.sym_seg1_x (by omega : W.x₁ - 1 - i < W.x₁)
        have hbool : (decide ((0 < W.y₁ ∧ r = 1) ∨ (0 < i ∧ r = 0)) || decide (r = 0)) =
            decide ((0 < W.y₁ ∧ r = 1) ∨ (0 < i + 1 ∧ r = 0)) := by
          cases i <;> simp
        have hfn' : minskyStepFn M
            (.probeScan r (decide ((0 < W.y₁ ∧ r = 1) ∨ (0 < i ∧ r = 0))) z s)
            ((fullTape W.word)[W.posL + W.x₁ - i]'(by omega)) =
            some (0, .L, .probeScan r (decide ((0 < W.y₁ ∧ r = 1) ∨ (0 < i + 1 ∧ r = 0))) z s) := by
          rw [show (fullTape W.word)[W.posL + W.x₁ - i]'(by omega) = .sym .x from by
            simp only [idx_eq]; exact hsym]
          dsimp only [minskyStepFn]; rw [hbool]
        exact minsky_detStep_cfg M (fullTape W.word)
          (.probeScan r (decide ((0 < W.y₁ ∧ r = 1) ∨ (0 < i ∧ r = 0))) z s)
          (.probeScan r (decide ((0 < W.y₁ ∧ r = 1) ∨ (0 < i + 1 ∧ r = 0))) z s)
          0 0 (W.posL + W.x₁ - i) (W.posL + W.x₁ - (i + 1)) (by simp) (by omega) hfn' rfl
          (movePos_L_eq (by omega) (by omega) (by omega)))
    simpa [cfg, show W.posL + W.x₁ - W.x₁ = W.posL by omega] using hrun
  have hseen_eq : decide ((0 < W.y₁ ∧ r = 1) ∨ (0 < W.x₁ ∧ r = 0)) =
      decide (0 < regVal r W.x₁ W.y₁) := by
    rcases fin2_eq_zero_or_one r with rfl | rfl <;> simp [regVal]
  have hpTurn : DetPathNoAcc (minskyTo2DOCN M) (fullTape W.word) 1
      ⟨.probeScan r (decide ((0 < W.y₁ ∧ r = 1) ∨ (0 < W.x₁ ∧ r = 0))) z s, 0, W.posL⟩
      ⟨.probeRet dx dy nextPC, 0, W.posL + 1⟩ := by
    rw [hseen_eq]
    have hfn' : minskyStepFn M (.probeScan r (decide (0 < regVal r W.x₁ W.y₁)) z s)
        ((fullTape W.word)[W.posL]'(by omega)) = some (0, .R, .probeRet dx dy nextPC) := by
      rw [W.sym_posL]
      by_cases hpos_val : 0 < regVal r W.x₁ W.y₁ <;> simp [minskyStepFn, dx, dy, nextPC, hpos_val]
    exact minsky_step_one M (fullTape W.word) (.probeScan r (decide (0 < regVal r W.x₁ W.y₁)) z s)
      (.probeRet dx dy nextPC) 0 0 W.posL (W.posL + 1) (by simp) (by omega) hfn' rfl
      (movePos_R_of_lt (by omega))
  have hRetScan : DetPathNoAcc (minskyTo2DOCN M) (fullTape W.word) (W.x₁ + W.y₁)
      ⟨.probeRet dx dy nextPC, 0, W.posL + 1⟩ ⟨.probeRet dx dy nextPC, 0, W.posM⟩ := by
    have h := seg_scan_right_nonneg M (fullTape W.word) (W.posL + 1) W.x₁ W.y₁ (by omega)
      (fun i hi => ⟨_, W.sym_seg1_x hi⟩) (fun i hi => ⟨_, W.sym_seg1_y hi⟩)
      (.probeRet dx dy nextPC) (by simp) 0 0 (fun _ => rfl) (fun _ => rfl) 0
    rw [show W.posL + 1 + W.x₁ + W.y₁ = W.posM by omega, Nat.add_zero, Nat.mul_zero, Nat.add_zero] at h
    exact h
  have hpRetEnd : DetPathNoAcc (minskyTo2DOCN M) (fullTape W.word) 1
      ⟨.probeRet dx dy nextPC, 0, W.posM⟩
      ⟨.checkX .toLeftInit dx dy nextPC, 0, W.posM + 1⟩ :=
    minsky_step_one M (fullTape W.word) (.probeRet dx dy nextPC)
      (.checkX .toLeftInit dx dy nextPC) 0 0 W.posM (W.posM + 1) (by simp) (by omega)
      (by rw [W.sym_posM]; rfl) rfl (movePos_R_of_lt (by omega))
  exact ⟨_, detPath_trans (detPath_trans (detPath_trans hp1 hScanY) hScanX)
    (detPath_trans (detPath_trans hpTurn hRetScan) hpRetEnd)⟩

private def nextStepData (M : Minsky2CM) (pc x y : ℕ) :
    Option (ℕ × RegDelta × RegDelta × ℕ × ℕ) :=
  match M.prog[pc]? with
  | none => none
  | some .halt => none
  | some (.inc r next) =>
      if r = 0 then some (next, .inc, .same, x + 1, y)
      else some (next, .same, .inc, x, y + 1)
  | some (.decJump r z s) =>
      if r = 0 then
        if x = 0 then some (z, .same, .same, 0, y)
        else some (s, .dec, .same, x - 1, y)
      else
        if y = 0 then some (z, .same, .same, x, 0)
        else some (s, .same, .dec, x, y - 1)

private def minskyCfgPair (pc x y : ℕ) : MinskyConfig 2 := ⟨pc, fun r => if r = 0 then x else y⟩

private theorem fin2_funext (f g : Fin 2 → ℕ) (h0 : f 0 = g 0) (h1 : f 1 = g 1) : f = g := by
  funext r
  rcases fin2_eq_zero_or_one r with rfl | rfl <;> assumption

private theorem minskyStep_eq_nextStepData (M : Minsky2CM) (pc x y : ℕ) :
    minskyStep M (minskyCfgPair pc x y) =
      (nextStepData M pc x y).map fun v => minskyCfgPair v.1 v.2.2.2.1 v.2.2.2.2 := by
  unfold minskyStep nextStepData minskyCfgPair; dsimp only
  cases hprog : M.prog[pc]? with
  | none => rfl
  | some insn =>
      cases insn with
      | halt => rfl
      | inc r next =>
          rcases fin2_eq_zero_or_one r with rfl | rfl
          · simp only [↓reduceIte, Option.map_some, Option.some.injEq, MinskyConfig.mk.injEq,
              true_and]
            exact fin2_funext _ _ (by simp) (by simp)
          · have h10 : (1 : Fin 2) ≠ 0 := by decide
            simp only [h10, ↓reduceIte, Option.map_some, Option.some.injEq,
              MinskyConfig.mk.injEq, true_and]
            exact fin2_funext _ _ (by simp) (by simp)
      | decJump r z s =>
          rcases fin2_eq_zero_or_one r with rfl | rfl
          · simp only [↓reduceIte]
            cases x with
            | zero => rfl
            | succ x' =>
                simp only [Nat.succ_ne_zero, ↓reduceIte, Option.map_some, Option.some.injEq,
                  MinskyConfig.mk.injEq, true_and]
                exact fin2_funext _ _ (by simp) (by simp)
          · have h10 : (1 : Fin 2) ≠ 0 := by decide
            simp only [h10, ↓reduceIte]
            cases y with
            | zero => rfl
            | succ y' =>
                simp only [Nat.succ_ne_zero, ↓reduceIte, Option.map_some, Option.some.injEq,
                  MinskyConfig.mk.injEq, true_and]
                exact fin2_funext _ _ (by simp) (by simp)

private theorem dispatch_step_window (M : Minsky2CM) (pc : ℕ) (W : TraceWindow)
    {pc' x_exp y_exp : ℕ} {dx dy : RegDelta}
    (hnext : nextStepData M pc W.x₁ W.y₁ = some (pc', dx, dy, x_exp, y_exp)) :
    (W.x₂ = x_exp ∧ W.y₂ = y_exp →
      ∃ n, DetPathNoAcc (minskyTo2DOCN M) (fullTape W.word) n
        ⟨.dispatch (toFinPC M pc), 0, W.posM + 1⟩
        ⟨.dispatch (toFinPC M pc'), 0, W.posR + 1⟩) ∧
    (¬ (W.x₂ = x_exp ∧ W.y₂ = y_exp) →
      DetStuckNoAcc (minskyTo2DOCN M) (fullTape W.word)
        ⟨.dispatch (toFinPC M pc), 0, W.posM + 1⟩) := by
  have hw_len := W.posR_add_one_lt
  have hposM_eq : W.posM = W.posL + W.x₁ + W.y₁ + 1 := by
    simp [TraceWindow.posL, TraceWindow.posM]
  have hposR_eq : W.posR = W.posM + W.x₂ + W.y₂ + 1 := by
    simp [TraceWindow.posM, TraceWindow.posR]
  obtain ⟨symM1, hpM1, hsymM1⟩ := W.sym_posM_add_one
  have htoX : ∃ n, DetPathNoAcc (minskyTo2DOCN M) (fullTape W.word) n
      ⟨.dispatch (toFinPC M pc), 0, W.posM + 1⟩
      ⟨.checkX .toLeftHash dx dy (toFinPC M pc'), 0, W.posM⟩ := by
    unfold nextStepData at hnext
    cases hprog : M.prog[pc]? with
    | none => simp [hprog] at hnext
    | some insn =>
        rw [hprog] at hnext
        cases insn with
        | halt => simp at hnext
        | inc r next =>
            dsimp only at hnext
            have hdq : minskyStepFn M (.dispatch (toFinPC M pc)) (.sym symM1) =
                some (0, .L, .checkX .toLeftHash dx dy (toFinPC M pc')) := by
              simp only [minskyStepFn, prog_getElem?_toFinPC, hprog]
              rcases fin2_eq_zero_or_one r with rfl | rfl
              · simp only [↓reduceIte] at hnext; cases hnext; simp
              · have h10 : (1 : Fin 2) ≠ 0 := by decide
                simp only [h10, ↓reduceIte] at hnext; cases hnext; simp [h10]
            refine ⟨1, minsky_step_one M _ (.dispatch (toFinPC M pc))
              (.checkX .toLeftHash dx dy (toFinPC M pc')) 0 0 (W.posM + 1) W.posM (by simp) hpM1
              (by rw [hsymM1]; exact hdq) rfl (movePos_L_eq (Nat.succ_pos _) hpM1 rfl)⟩
        | decJump r z s =>
            dsimp only at hnext
            have hfn_p : minskyStepFn M (.dispatch (toFinPC M pc))
                ((fullTape W.word)[W.posM + 1]'hpM1) =
                some (0, .L, .probeHash r (toFinPC M z) (toFinPC M s)) := by
              rw [hsymM1]; simp [minskyStepFn, prog_getElem?_toFinPC, hprog]
            have hstep0 : DetPathNoAcc (minskyTo2DOCN M) (fullTape W.word) 1
                ⟨.dispatch (toFinPC M pc), 0, W.posM + 1⟩
                ⟨.probeHash r (toFinPC M z) (toFinPC M s), 0, W.posM⟩ :=
              minsky_step_one M _ (.dispatch (toFinPC M pc))
                (.probeHash r (toFinPC M z) (toFinPC M s)) 0 0 (W.posM + 1) W.posM (by simp) hpM1
                hfn_p rfl (movePos_L_eq (Nat.succ_pos _) hpM1 rfl)
            obtain ⟨np, hprobe⟩ := run_probe M W r (toFinPC M z) (toFinPC M s)
            have hprobe' : DetPathNoAcc (minskyTo2DOCN M) (fullTape W.word) np
                ⟨.probeHash r (toFinPC M z) (toFinPC M s), 0, W.posM⟩
                ⟨.checkX .toLeftInit dx dy (toFinPC M pc'), 0, W.posM + 1⟩ := by
              by_cases hr : r = 0
              · subst hr
                simp only [↓reduceIte] at hnext
                cases hx1 : W.x₁ with
                | zero =>
                    simp only [hx1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hnext
                    rcases hnext with ⟨rfl, rfl, rfl, _⟩; simpa [regVal, hx1] using hprobe
                | succ x' =>
                    simp only [hx1, Nat.succ_ne_zero, ↓reduceIte, Option.some.injEq,
                      Prod.mk.injEq] at hnext
                    rcases hnext with ⟨rfl, rfl, rfl, _⟩; simpa [regVal, hx1] using hprobe
              · have hr1 : r = 1 := Fin.ext (by omega)
                subst hr1
                have h10 : (1 : Fin 2) ≠ 0 := by decide
                simp only [h10, ↓reduceIte] at hnext
                cases hy1 : W.y₁ with
                | zero =>
                    simp only [hy1, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hnext
                    rcases hnext with ⟨rfl, rfl, rfl, _⟩; simpa [regVal, hy1] using hprobe
                | succ y' =>
                    simp only [hy1, Nat.succ_ne_zero, ↓reduceIte, Option.some.injEq,
                      Prod.mk.injEq] at hnext
                    rcases hnext with ⟨rfl, rfl, rfl, _⟩; simpa [regVal, hy1] using hprobe
            have hinit : DetPathNoAcc (minskyTo2DOCN M) (fullTape W.word) 1
                ⟨.checkX .toLeftInit dx dy (toFinPC M pc'), 0, W.posM + 1⟩
                ⟨.checkX .toLeftHash dx dy (toFinPC M pc'), 0, W.posM⟩ :=
              minsky_step_one M _ (.checkX .toLeftInit dx dy (toFinPC M pc'))
                (.checkX .toLeftHash dx dy (toFinPC M pc')) 0 0 (W.posM + 1) W.posM (by simp) hpM1
                (by rw [hsymM1]; rfl) rfl (movePos_L_eq (Nat.succ_pos _) hpM1 rfl)
            exact ⟨_, detPath_trans (detPath_trans hstep0 hprobe') hinit⟩
  obtain ⟨n_toX, hToX⟩ := htoX
  have hreg_iff : (deltaSpec dx W.x₁ W.x₂ ↔ W.x₂ = x_exp) ∧ (deltaSpec dy W.y₁ W.y₂ ↔ W.y₂ = y_exp) := by
    unfold nextStepData at hnext
    cases hprog : M.prog[pc]? with
    | none => simp [hprog] at hnext
    | some insn =>
        rw [hprog] at hnext
        cases insn with
        | halt => simp at hnext
        | inc r next =>
            dsimp only at hnext
            split_ifs at hnext <;> · cases hnext; simp [deltaSpec]
        | decJump r z s =>
            dsimp only at hnext
            split_ifs at hnext <;> · cases hnext; simp [deltaSpec]; try omega
  have hdx_iff := hreg_iff.1
  have hdy_iff := hreg_iff.2
  have hchkX := run_check_cycle M W 0 dx
    (fun st => .checkX st dx dy (toFinPC M pc')) (.checkY .toLeftInit dy (toFinPC M pc'))
    (checkX_wrapSpec M dx dy (toFinPC M pc'))
  have hchkY := run_check_cycle M W 1 dy
    (fun st => .checkY st dy (toFinPC M pc')) (.advance (toFinPC M pc'))
    (checkY_wrapSpec M dy (toFinPC M pc'))
  simp only [regVal, ↓reduceIte] at hchkX
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [regVal, h10, ↓reduceIte] at hchkY
  have hinitY : DetPathNoAcc (minskyTo2DOCN M) (fullTape W.word) 1
      ⟨.checkY .toLeftInit dy (toFinPC M pc'), 0, W.posM + 1⟩
      ⟨.checkY .toLeftHash dy (toFinPC M pc'), 0, W.posM⟩ :=
    minsky_step_one M _ (.checkY .toLeftInit dy (toFinPC M pc'))
      (.checkY .toLeftHash dy (toFinPC M pc')) 0 0 (W.posM + 1) W.posM (by simp) hpM1
      (by rw [hsymM1]; rfl) rfl (movePos_L_eq (Nat.succ_pos _) hpM1 rfl)
  constructor
  · rintro ⟨hx_eq, hy_eq⟩
    obtain ⟨nx, hpx⟩ := hchkX.1 (hdx_iff.mpr hx_eq)
    obtain ⟨ny, hpy⟩ := hchkY.1 (hdy_iff.mpr hy_eq)
    have hadv1 := seg_scan_right_nonneg M (fullTape W.word) (W.posM + 1) W.x₂ W.y₂ (by omega)
      (fun i hi => ⟨_, W.sym_seg2_x hi⟩) (fun i hi => ⟨_, W.sym_seg2_y hi⟩)
      (.advance (toFinPC M pc')) (by simp) 0 0 (fun _ => rfl) (fun _ => rfl) 0
    rw [show W.posM + 1 + W.x₂ + W.y₂ = W.posR by omega, Nat.add_zero, Nat.mul_zero, Nat.add_zero] at hadv1
    have hadv2 : DetPathNoAcc (minskyTo2DOCN M) (fullTape W.word) 1
        ⟨.advance (toFinPC M pc'), 0, W.posR⟩ ⟨.dispatch (toFinPC M pc'), 0, W.posR + 1⟩ :=
      minsky_step_one M _ (.advance (toFinPC M pc')) (.dispatch (toFinPC M pc')) 0 0 W.posR
        (W.posR + 1) (by simp) (by omega) (by rw [W.sym_posR]; rfl) rfl (movePos_R_of_lt hw_len)
    exact ⟨_, detPath_trans (detPath_trans (detPath_trans (detPath_trans hToX hpx) hinitY) hpy)
      (detPath_trans hadv1 hadv2)⟩
  · intro hnot
    by_cases hx_eq : W.x₂ = x_exp
    · have hy_ne : W.y₂ ≠ y_exp := fun hy => hnot ⟨hx_eq, hy⟩
      obtain ⟨nx, hpx⟩ := hchkX.1 (hdx_iff.mpr hx_eq)
      exact detPath_trans_stuck (detPath_trans (detPath_trans hToX hpx) hinitY)
        (hchkY.2 (fun h => hy_ne (hdy_iff.mp h)))
    · exact detPath_trans_stuck hToX (hchkX.2 (fun h => hx_eq (hdx_iff.mp h)))

private theorem simulate_cs_sound (M : Minsky2CM) :
    ∀ (cs : List (ℕ × ℕ)) (pfx : List MinskySym) (x₁ y₁ pc : ℕ),
      let w := pfx ++ [.hash] ++ List.replicate x₁ .x ++ List.replicate y₁ .y ++ [.hash] ++
        cs.flatMap segPair
      let posM := 1 + pfx.length + x₁ + y₁ + 1
      ∀ {n : ℕ} {c_end : OCNCfg (MinskyPhase M.prog.length)},
        (minskyTo2DOCN M).Steps (fullTape w) n ⟨.dispatch (toFinPC M pc), 0, posM + 1⟩ c_end →
        c_end.q = .acc →
        MinskyHaltsFrom M (minskyCfgPair pc x₁ y₁)
  | [], pfx, x₁, y₁, pc, n, c_end, hsteps, hc_acc => by
      let w := pfx ++ [.hash] ++ List.replicate x₁ .x ++ List.replicate y₁ .y ++ [.hash] ++
        ([] : List (ℕ × ℕ)).flatMap segPair
      let posM := 1 + pfx.length + x₁ + y₁ + 1
      have hpos_end : posM + 1 = 1 + w.length := by simp [w, posM]; omega
      have hpos_lt : posM + 1 < (fullTape w).length := by
        simp [hpos_end, fullTape, prefixTape]; omega
      have hrend : (fullTape w)[posM + 1]'hpos_lt = .rightEnd :=
        (fullTape_getElem_rightEnd_iff w hpos_lt).mpr (by simp [hpos_end, fullTape, prefixTape]; omega)
      cases hnext : nextStepData M pc x₁ y₁ with
      | none =>
          have hnone : minskyStep M (minskyCfgPair pc x₁ y₁) = none := by
            rw [minskyStep_eq_nextStepData, hnext]; rfl
          exact ⟨0, minskyCfgPair pc x₁ y₁, rfl, hnone⟩
      | some v =>
          exfalso
          have hfn : minskyStepFn M (.dispatch (toFinPC M pc)) .rightEnd = none := by
            unfold nextStepData at hnext
            cases hprog : M.prog[pc]? with
            | none => simp [hprog] at hnext
            | some insn =>
                rw [hprog] at hnext
                cases insn with
                | halt => simp at hnext
                | inc _ _ => simp [minskyStepFn, prog_getElem?_toFinPC, hprog]
                | decJump _ _ _ => simp [minskyStepFn, prog_getElem?_toFinPC, hprog]
          have hstuck := detStuck_zero (by simp [minskyTo2DOCN])
            (minsky_detStep_none_of_none M (fullTape w)
              (c := ⟨.dispatch (toFinPC M pc), 0, posM + 1⟩) (by simp) (by rw [hrend]; exact hfn))
          exact detStuck_not_reaches_acc (minskyTo2DOCN_isDeterministic M) hstuck hsteps hc_acc
  | (x₂, y₂) :: rest, pfx, x₁, y₁, pc, n, c_end, hsteps, hc_acc => by
      let W : TraceWindow := ⟨pfx, x₁, y₁, x₂, y₂, rest.flatMap segPair⟩
      have hw : pfx ++ [.hash] ++ List.replicate x₁ .x ++ List.replicate y₁ .y ++ [.hash] ++
          ((x₂, y₂) :: rest).flatMap segPair = W.word := by
        simp [W, TraceWindow.word, segPair, List.flatMap_cons, List.append_assoc]
      have hposM : 1 + pfx.length + x₁ + y₁ + 1 = W.posM := rfl
      rw [hw, hposM] at hsteps
      cases hnext : nextStepData M pc x₁ y₁ with
      | none =>
          exfalso
          obtain ⟨sym, hp, hsym⟩ := W.sym_posM_add_one
          have hfn : minskyStepFn M (.dispatch (toFinPC M pc)) (.sym sym) = none := by
            unfold nextStepData at hnext
            cases hprog : M.prog[pc]? with
            | none => simp [minskyStepFn, prog_getElem?_toFinPC, hprog]
            | some insn =>
                rw [hprog] at hnext
                cases insn with
                | halt => simp [minskyStepFn, prog_getElem?_toFinPC, hprog]
                | inc r _ => rcases fin2_eq_zero_or_one r with rfl | rfl <;> simp at hnext
                | decJump r _ _ =>
                    rcases fin2_eq_zero_or_one r with rfl | rfl
                    · by_cases hx : x₁ = 0 <;> simp [hx] at hnext
                    · by_cases hy : y₁ = 0 <;> simp [hy] at hnext
          have hstuck := detStuck_zero (by simp [minskyTo2DOCN])
            (minsky_detStep_none_of_none M (fullTape W.word)
              (c := ⟨.dispatch (toFinPC M pc), 0, W.posM + 1⟩) (by simp) (by rw [hsym]; exact hfn))
          exact detStuck_not_reaches_acc (minskyTo2DOCN_isDeterministic M) hstuck hsteps hc_acc
      | some v =>
          rcases v with ⟨pc', dx, dy, x_exp, y_exp⟩
          have hwin := dispatch_step_window M pc W hnext
          by_cases heq : x₂ = x_exp ∧ y₂ = y_exp
          · obtain ⟨Δ, hpath⟩ := hwin.1 heq
            have hstrip := detPath_strip_prefix (minskyTo2DOCN_isDeterministic M) hpath hsteps hc_acc
            let pfx' := pfx ++ [.hash] ++ List.replicate x₁ .x ++ List.replicate y₁ .y
            have hw' : W.word = pfx' ++ [.hash] ++ List.replicate x₂ .x ++ List.replicate y₂ .y ++
                [.hash] ++ rest.flatMap segPair := by
              simp [W, TraceWindow.word, pfx', List.append_assoc]
            have hpos' : W.posR = 1 + pfx'.length + x₂ + y₂ + 1 := by
              simp [W, TraceWindow.posR, pfx', List.length_append]; omega
            rw [hw', hpos'] at hstrip
            obtain ⟨t_rem, c_fin, hhalt_rem⟩ :=
              simulate_cs_sound M rest pfx' x₂ y₂ pc' hstrip.2 hc_acc
            have hstepM : minskyStep M (minskyCfgPair pc x₁ y₁) =
                some (minskyCfgPair pc' x₂ y₂) := by
              rw [minskyStep_eq_nextStepData, hnext]
              simp [heq.1, heq.2]
            exact ⟨t_rem + 1, c_fin, by
              rw [Minsky61.detStepN_succ, hstepM, Option.bind_some]; exact hhalt_rem.1, hhalt_rem.2⟩
          · exfalso
            exact detStuck_not_reaches_acc (minskyTo2DOCN_isDeterministic M)
              (hwin.2 heq) hsteps hc_acc

private theorem simulate_cs_complete (M : Minsky2CM) :
    ∀ (t : ℕ) (pfx : List MinskySym) (x₁ y₁ pc : ℕ) (c_end : MinskyConfig 2),
      MinskyHaltsIn M t (minskyCfgPair pc x₁ y₁) c_end →
      ∃ cs : List (ℕ × ℕ),
        let w := pfx ++ [.hash] ++ List.replicate x₁ .x ++ List.replicate y₁ .y ++ [.hash] ++
          cs.flatMap segPair
        let posM := 1 + pfx.length + x₁ + y₁ + 1
        ∃ n c_acc,
          (minskyTo2DOCN M).Steps (fullTape w) n ⟨.dispatch (toFinPC M pc), 0, posM + 1⟩ c_acc ∧
          c_acc.q = .acc
  | 0, pfx, x₁, y₁, pc, c_end, hhalt => by
      rcases hhalt with ⟨hstep0, hnone⟩
      cases hstep0
      let w := pfx ++ [.hash] ++ List.replicate x₁ .x ++ List.replicate y₁ .y ++ [.hash] ++
        ([] : List (ℕ × ℕ)).flatMap segPair
      let posM := 1 + pfx.length + x₁ + y₁ + 1
      have hpos_end : posM + 1 = 1 + w.length := by simp [w, posM]; omega
      have hpos_lt : posM + 1 < (fullTape w).length := by
        simp [hpos_end, fullTape, prefixTape]; omega
      have hrend : (fullTape w)[posM + 1]'hpos_lt = .rightEnd :=
        (fullTape_getElem_rightEnd_iff w hpos_lt).mpr (by simp [hpos_end, fullTape, prefixTape]; omega)
      have hnext_none : nextStepData M pc x₁ y₁ = none := by
        rw [minskyStep_eq_nextStepData] at hnone
        cases h : nextStepData M pc x₁ y₁ <;> simp [h] at hnone ⊢
      have hfn : minskyStepFn M (.dispatch (toFinPC M pc)) .rightEnd = some (0, .L, .acc) := by
        unfold nextStepData at hnext_none
        cases hprog : M.prog[pc]? with
        | none => simp [minskyStepFn, prog_getElem?_toFinPC, hprog]
        | some insn =>
            rw [hprog] at hnext_none
            cases insn with
            | halt => simp [minskyStepFn, prog_getElem?_toFinPC, hprog]
            | inc r _ => rcases fin2_eq_zero_or_one r with rfl | rfl <;> simp at hnext_none
            | decJump r _ _ =>
                rcases fin2_eq_zero_or_one r with rfl | rfl
                · by_cases hx : x₁ = 0 <;> simp [hx] at hnext_none
                · by_cases hy : y₁ = 0 <;> simp [hy] at hnext_none
      have hfn' : minskyStepFn M (.dispatch (toFinPC M pc))
          ((fullTape w)[posM + 1]'hpos_lt) = some (0, .L, .acc) := by
        rw [hrend]; exact hfn
      have hp := minsky_step_one M (fullTape w) (.dispatch (toFinPC M pc)) .acc 0 0 (posM + 1) posM
        (by simp) hpos_lt hfn' rfl (movePos_L_eq (Nat.succ_pos _) hpos_lt rfl)
      exact ⟨[], 1, ⟨.acc, 0, posM⟩,
        (steps_iff_detRun (minskyTo2DOCN_isDeterministic M) _ _ _ _).mpr hp.1, rfl⟩
  | t + 1, pfx, x₁, y₁, pc, c_end, hhalt => by
      have hsucc : ∃ c_next, minskyStep M (minskyCfgPair pc x₁ y₁) = some c_next ∧
          MinskyHaltsIn M t c_next c_end := by
        rcases hhalt with ⟨hdet, hnone⟩
        rw [Minsky61.detStepN_succ] at hdet
        cases hst : minskyStep M (minskyCfgPair pc x₁ y₁) with
        | none => simp [hst] at hdet
        | some c_next => exact ⟨c_next, rfl, by simpa [hst] using hdet, hnone⟩
      obtain ⟨c_next, hstepM, hrest⟩ := hsucc
      have hnext_some : ∃ pc' dx dy, nextStepData M pc x₁ y₁ =
          some (pc', dx, dy, c_next.regs 0, c_next.regs 1) := by
        rw [minskyStep_eq_nextStepData] at hstepM
        cases h : nextStepData M pc x₁ y₁ with
        | none => simp [h] at hstepM
        | some v =>
            simp only [h, Option.map_some, Option.some.injEq] at hstepM
            refine ⟨v.1, v.2.1, v.2.2.1, ?_⟩
            have hc' : minskyCfgPair v.1 v.2.2.2.1 v.2.2.2.2 = c_next := hstepM
            have h0 : v.2.2.2.1 = c_next.regs 0 := by rw [← hc']; rfl
            have h1 : v.2.2.2.2 = c_next.regs 1 := by rw [← hc']; rfl
            rw [← h0, ← h1]
      rcases hnext_some with ⟨pc', dx, dy, hnext⟩
      let x₂ := c_next.regs 0
      let y₂ := c_next.regs 1
      have hrest' : MinskyHaltsIn M t (minskyCfgPair pc' x₂ y₂) c_end := by
        rw [minskyStep_eq_nextStepData, hnext] at hstepM
        have hc' : minskyCfgPair pc' x₂ y₂ = c_next := Option.some.inj hstepM
        rw [hc']; exact hrest
      let pfx' := pfx ++ [.hash] ++ List.replicate x₁ .x ++ List.replicate y₁ .y
      obtain ⟨cs_rest, n_rest, c_acc, hsteps_rest, hq_acc⟩ :=
        simulate_cs_complete M t pfx' x₂ y₂ pc' c_end hrest'
      let W : TraceWindow := ⟨pfx, x₁, y₁, x₂, y₂, cs_rest.flatMap segPair⟩
      have hw : pfx ++ [.hash] ++ List.replicate x₁ .x ++ List.replicate y₁ .y ++ [.hash] ++
          ((x₂, y₂) :: cs_rest).flatMap segPair = W.word := by
        simp [W, TraceWindow.word, segPair, List.flatMap_cons, List.append_assoc]
      have hw' : W.word = pfx' ++ [.hash] ++ List.replicate x₂ .x ++ List.replicate y₂ .y ++
          [.hash] ++ cs_rest.flatMap segPair := by
        simp [W, TraceWindow.word, pfx', List.append_assoc]
      have hpos' : W.posR = 1 + pfx'.length + x₂ + y₂ + 1 := by
        simp [W, TraceWindow.posR, pfx', List.length_append]; omega
      obtain ⟨Δ, hpath⟩ := (dispatch_step_window M pc W hnext).1 ⟨rfl, rfl⟩
      have hsteps1 : (minskyTo2DOCN M).Steps (fullTape W.word) Δ
          ⟨.dispatch (toFinPC M pc), 0, W.posM + 1⟩
          ⟨.dispatch (toFinPC M pc'), 0, W.posR + 1⟩ :=
        (steps_iff_detRun (minskyTo2DOCN_isDeterministic M) _ _ _ _).mpr hpath.1
      rw [← hw', ← hpos'] at hsteps_rest
      refine ⟨(x₂, y₂) :: cs_rest, Δ + n_rest, c_acc, ?_, hq_acc⟩
      have htot := steps_trans hsteps1 hsteps_rest
      rw [TraceWindow.word, TraceWindow.posM] at htot
      simpa [segPair, List.flatMap_cons, List.append_assoc] using htot

/-- **`Theorem 3` Trace-Acceptance Soundness:**
if `minskyTo2DOCN M` accepts `w`, then `M` halts from `zeroConfig 2`. -/
theorem minskyTo2DOCN_accepts_iff (M : Minsky2CM) (w : List MinskySym) :
    (minskyTo2DOCN M).accepts w → MinskyHaltsFrom M (zeroConfig 2) := by
  rintro ⟨T, c_end, hsteps, hq_acc⟩
  by_cases hform : ∃ cs : List (ℕ × ℕ), w = tracesWord cs
  · rcases hform with ⟨cs, rfl⟩
    obtain ⟨n₀, hpref⟩ := syntax_forward M cs
    obtain ⟨_, hsuf⟩ := detPath_strip_prefix (minskyTo2DOCN_isDeterministic M) hpref hsteps hq_acc
    have hz : zeroConfig 2 = minskyCfgPair 0 0 0 := by
      simp only [zeroConfig, minskyCfgPair, MinskyConfig.mk.injEq, true_and]
      exact fin2_funext _ _ rfl rfl
    rw [hz]
    have hw0 : tracesWord cs = [] ++ [.hash] ++ List.replicate 0 .x ++ List.replicate 0 .y ++
        [.hash] ++ cs.flatMap segPair := by
      simp [tracesWord]
    rw [hw0] at hsuf
    exact simulate_cs_sound M cs [] 0 0 0 hsuf hq_acc
  · exfalso
    exact detStuck_not_reaches_acc (minskyTo2DOCN_isDeterministic M)
      (syntax_reject_malformed M w hform) hsteps hq_acc

/-- **`Theorem 3` (`2-DOCN` Emptiness Undecidability via `Minsky2CM` Halting):**
any two-counter machine `M` halts from `zeroConfig 2` if and only if `(minskyTo2DOCN M).language` is
non-empty (with `minskyTo2DOCN M` deterministic and endmarker well-formed). -/
theorem thm3_minsky2CM_halts_iff_nonempty (M : Minsky2CM) :
    MinskyHaltsFrom M (zeroConfig 2) ↔ ∃ w : List MinskySym, (minskyTo2DOCN M).accepts w := by
  constructor
  · rintro ⟨t, c_end, hhalt⟩
    have hz : zeroConfig 2 = minskyCfgPair 0 0 0 := by
      simp only [zeroConfig, minskyCfgPair, MinskyConfig.mk.injEq, true_and]
      exact fin2_funext _ _ rfl rfl
    rw [hz] at hhalt
    obtain ⟨cs, n_sim, c_acc, hsteps_sim, hq_acc⟩ :=
      simulate_cs_complete M t [] 0 0 0 c_end hhalt
    have hw0 : [] ++ [.hash] ++ List.replicate 0 .x ++ List.replicate 0 .y ++ [.hash] ++
        cs.flatMap segPair = tracesWord cs := by
      simp [tracesWord]
    rw [hw0] at hsteps_sim
    obtain ⟨n₀, hpref⟩ := syntax_forward M cs
    have hsteps0 : (minskyTo2DOCN M).Steps (fullTape (tracesWord cs)) n₀
        ⟨.syntaxInit, 0, 0⟩ ⟨.dispatch (toFinPC M 0), 0, 3⟩ :=
      (steps_iff_detRun (minskyTo2DOCN_isDeterministic M) _ _ _ _).mpr hpref.1
    exact ⟨tracesWord cs, n₀ + n_sim, c_acc, steps_trans hsteps0 hsteps_sim, hq_acc⟩
  · rintro ⟨w, hacc⟩
    exact minskyTo2DOCN_accepts_iff M w hacc

end MinskyReduction

end PNP.AlmagorCY25DPAndMinskyTheorem
