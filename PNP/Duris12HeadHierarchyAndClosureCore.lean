/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Sort
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.Duris12PartiallyBlindModelCore

/-!
# Partially Blind Automata: Head Hierarchy and Closure Properties (Ďuriš 2012)

Sections 3.1 and 3.2 of Pavol Ďuriš, *"On Computational Power of Partially Blind Automata"*
(ECCC TR11-107; *J. Appl. Math. Stat. Inform.* 8(1), 2012, `doi:10.2478/v10294-012-0003-5`).

* **Theorem 1** (`J_inDPBFA`, `J_not_inNPBFA`): the language
  `J_k = { a₁^{l₁} … a_{k+1}^{l_{k+1}} # a₁^{m₁} … a_{k+1}^{m_{k+1}} | 2k(lᵢ + mᵢ) = |w| - 1, i ≤ k }`
  is accepted by a deterministic partially blind automaton with `k + 1` heads but by no
  nondeterministic one with `k` heads. The upper bound uses a weighted-length automaton with an
  explicit overflow guard (a blind head already scanning `$` must not be asked to move); the lower
  bound is the crossing lemma on the slice `|w| = 2kM + 1`. Both hold for every `k ≥ 1`.
* **Theorem 2** (`duris_theorem2`): the head hierarchies are strict for every head count.
* **Theorems 3 and 4** (`duris_theorem3`, `duris_theorem4`): Boolean closure properties of the
  multihead families (Ibarra and Ravikumar), with a self-contained proof: the nondeterministic
  family is not closed under complement, witnessed by the non-palindromes.
* **Theorems 5 and 6** (`duris_theorem5`, `duris_theorem6`): for a fixed head count `k ≥ 2`,
  neither class is closed under intersection, and the deterministic class is not closed under
  union.
* **Theorem 7** (`duris_theorem7`): `{aˡ bˡ}` is accepted with two heads, but its Kleene star is
  accepted by no nondeterministic partially blind automaton.
-/

namespace PNP.Duris12HeadHierarchyAndClosureCore

open PNP.Duris12PartiallyBlindModelCore

/-! ## Section 1: Weighted-Length Automata -/

section WeightedLength

variable {α σ : Type}

/-- Weighted length of a word: the sum of the weights of its symbols. -/
def wsum {C : ℕ} (ω : α → Fin (C + 1)) (w : List α) : ℕ := (w.map fun x => (ω x).val).sum

/-- Weighted length is additive over concatenation. -/
theorem wsum_append {C : ℕ} (ω : α → Fin (C + 1)) (u v : List α) :
    wsum ω (u ++ v) = wsum ω u + wsum ω v := by
  simp [wsum]

/-- Weighted length of a one-symbol word. -/
theorem wsum_singleton {C : ℕ} (ω : α → Fin (C + 1)) (a : α) : wsum ω [a] = (ω a).val := by
  simp [wsum]

/-- Prefixes have smaller weighted length. -/
theorem wsum_take_le {C : ℕ} (ω : α → Fin (C + 1)) (w : List α) (p : ℕ) :
    wsum ω (w.take p) ≤ wsum ω w := by
  have h := congrArg (wsum ω) (List.take_append_drop p w)
  rw [wsum_append] at h
  omega

variable (δ : σ → α → σ) (s₀ : σ) (F : Set σ) (C : ℕ) (ω : α → Fin (C + 1)) (d : Fin (C + 1))

/-- **Weighted-length automaton** (two heads). The finite control runs the DFA `(δ, s₀, F)` on
the input; the single blind head first makes `d` moves and then `ω x` moves for every input symbol
`x`, one cell per step while the read head waits. A blind head that already scans the endmarker
and is asked to move makes the automaton halt and reject (overflow guard). The automaton accepts
`w` iff the DFA accepts and `d + Σ ω(wᵢ) = |w|`. -/
def wlMachine : DPBFA (σ × Fin (C + 1)) Unit α where
  start := (s₀, d)
  accept := {q | q.1 ∈ F ∧ q.2.val = 0}
  step := fun q s f =>
    if 0 < q.2.val then
      if f () = true then none
      else some ((q.1, ⟨q.2.val - 1, by have := q.2.isLt; omega⟩), false, fun _ => true)
    else
      match s with
      | none => none
      | some x => some ((δ q.1 x, ω x), true, fun _ => false)

/-- Transition with pending blind moves and the blind head left of the endmarker. -/
theorem wl_step_pos (q : σ × Fin (C + 1)) (s : Option α) (f : Unit → Bool) (h : 0 < q.2.val)
    (hf : f () = false) :
    (wlMachine δ s₀ F C ω d).step q s f =
      some ((q.1, ⟨q.2.val - 1, by have := q.2.isLt; omega⟩), false, fun _ => true) := by
  show (if 0 < q.2.val then (if f () = true then none else _) else _) = _
  rw [ite_eq_left h, hf]
  rfl

/-- Overflow guard: pending blind moves with the blind head on the endmarker halt. -/
theorem wl_step_pos_end (q : σ × Fin (C + 1)) (s : Option α) (f : Unit → Bool) (h : 0 < q.2.val)
    (hf : f () = true) : (wlMachine δ s₀ F C ω d).step q s f = none := by
  show (if 0 < q.2.val then (if f () = true then none else _) else _) = _
  rw [ite_eq_left h, hf]
  rfl

/-- Transition reading an input symbol when no blind moves are pending. -/
theorem wl_step_zero_some (q : σ × Fin (C + 1)) (x : α) (f : Unit → Bool) (h : q.2.val = 0) :
    (wlMachine δ s₀ F C ω d).step q (some x) f = some ((δ q.1 x, ω x), true, fun _ => false) := by
  show (if 0 < q.2.val then _ else _) = _
  rw [ite_eq_right (by omega)]

/-- No transition on the endmarker when no blind moves are pending. -/
theorem wl_step_zero_none (q : σ × Fin (C + 1)) (f : Unit → Bool) (h : q.2.val = 0) :
    (wlMachine δ s₀ F C ω d).step q none f = none := by
  show (if 0 < q.2.val then _ else _) = _
  rw [ite_eq_right (by omega)]

/-- Invariant of the weighted-length automaton: the control tracks the DFA state of the prefix
read so far, and blind position plus pending moves equals `d` plus the weighted length of that
prefix (exactly, thanks to the overflow guard). -/
def WLInv (w : List α) (c : Cfg (σ × Fin (C + 1)) Unit) : Prop :=
  c.read ≤ w.length ∧ c.blind () ≤ w.length ∧ c.state.1 = (w.take c.read).foldl δ s₀ ∧
    c.blind () + c.state.2.val = d.val + wsum ω (w.take c.read)

/-- The invariant is preserved by every step. -/
theorem wl_inv_step {w : List α} {c c' : Cfg (σ × Fin (C + 1)) Unit}
    (hc : WLInv δ s₀ C ω d w c) (hs : (wlMachine δ s₀ F C ω d).toNPBFA.Step w c c') :
    WLInv δ s₀ C ω d w c' := by
  obtain ⟨x, hx, rfl⟩ := (wlMachine δ s₀ F C ω d).step_iff.mp hs
  obtain ⟨⟨s, r⟩, p, bl⟩ := c
  have hc' : p ≤ w.length ∧ bl () ≤ w.length ∧ s = (w.take p).foldl δ s₀ ∧
      bl () + r.val = d.val + wsum ω (w.take p) := hc
  obtain ⟨h1, h2, h3, h4⟩ := hc'
  have hx' : (wlMachine δ s₀ F C ω d).step (s, r) w[p]? (fun i => decide (w.length ≤ bl i)) =
      some x := hx
  by_cases hr : 0 < r.val
  · by_cases hf : decide (w.length ≤ bl ()) = true
    · rw [wl_step_pos_end δ s₀ F C ω d (s, r) _ _ hr hf] at hx'
      exact absurd hx' (by simp)
    · have hf' : decide (w.length ≤ bl ()) = false := Bool.eq_false_of_ne_true hf
      rw [wl_step_pos δ s₀ F C ω d (s, r) _ _ hr hf'] at hx'
      have hxe := Option.some.inj hx'
      subst hxe
      have hlt : bl () < w.length := Nat.lt_of_not_le (of_decide_eq_false hf')
      refine ⟨?_, ?_, ?_, ?_⟩
      · show advance w.length p false ≤ w.length
        rw [advance_false]
        exact h1
      · show advance w.length (bl ()) true ≤ w.length
        exact advance_le h2 _
      · show s = (w.take (advance w.length p false)).foldl δ s₀
        rw [advance_false]
        exact h3
      · show advance w.length (bl ()) true + (r.val - 1) =
          d.val + wsum ω (w.take (advance w.length p false))
        rw [advance_false, advance_true_lt hlt]
        omega
  · have hr0 : r.val = 0 := by omega
    cases hw : w[p]? with
    | none =>
      rw [hw, wl_step_zero_none δ s₀ F C ω d (s, r) _ hr0] at hx'
      exact absurd hx' (by simp)
    | some a =>
      rw [hw, wl_step_zero_some δ s₀ F C ω d (s, r) a _ hr0] at hx'
      have hxe := Option.some.inj hx'
      subst hxe
      have hp : p < w.length := (List.getElem?_eq_some_iff.mp hw).1
      have ht : w.take (p + 1) = w.take p ++ [a] := by
        rw [List.take_add_one, hw]
        rfl
      refine ⟨?_, ?_, ?_, ?_⟩
      · show advance w.length p true ≤ w.length
        rw [advance_true_lt hp]
        omega
      · show advance w.length (bl ()) false ≤ w.length
        rw [advance_false]
        exact h2
      · show δ s a = (w.take (advance w.length p true)).foldl δ s₀
        rw [advance_true_lt hp, ht, List.foldl_append, ← h3]
        rfl
      · show advance w.length (bl ()) false + (ω a).val =
          d.val + wsum ω (w.take (advance w.length p true))
        rw [advance_false, advance_true_lt hp, ht, wsum_append, wsum_singleton]
        omega

/-- **Exact language of the weighted-length automaton.** -/
theorem wl_accepts_iff (w : List α) :
    (wlMachine δ s₀ F C ω d).toNPBFA.Accepts w ↔
      w.foldl δ s₀ ∈ F ∧ d.val + wsum ω w = w.length := by
  have h0 : WLInv δ s₀ C ω d w (wlMachine δ s₀ F C ω d).toNPBFA.init := by
    refine ⟨Nat.zero_le _, Nat.zero_le _, rfl, ?_⟩
    show 0 + d.val = d.val + wsum ω (w.take 0)
    simp [wsum]
  constructor
  · intro hacc
    refine NPBFA.Accepts.of_invariant (WLInv δ s₀ C ω d w) h0
      (fun c c' hc hs => wl_inv_step δ s₀ F C ω d hc hs) ?_ hacc
    rintro ⟨⟨s, r⟩, p, bl⟩ hc hf
    have hc' : p ≤ w.length ∧ bl () ≤ w.length ∧ s = (w.take p).foldl δ s₀ ∧
        bl () + r.val = d.val + wsum ω (w.take p) := hc
    obtain ⟨h1, h2, h3, h4⟩ := hc'
    have hf' : (s ∈ F ∧ r.val = 0) ∧ w.length ≤ p ∧ ∀ i : Unit, w.length ≤ bl i := hf
    obtain ⟨⟨hF, hr⟩, hp, hb⟩ := hf'
    have hpn : p = w.length := le_antisymm h1 hp
    subst hpn
    rw [List.take_length] at h3 h4
    have hb' := hb ()
    refine ⟨?_, by omega⟩
    rw [← h3]
    exact hF
  · rintro ⟨hF, hsum⟩
    refine NPBFA.accepts_of_progress _ w (WLInv δ s₀ C ω d w)
      (fun c => (w.length - c.read) * (C + 1) + c.state.2.val) h0 ?_
    rintro ⟨⟨s, r⟩, p, bl⟩ hc
    have hc' : p ≤ w.length ∧ bl () ≤ w.length ∧ s = (w.take p).foldl δ s₀ ∧
        bl () + r.val = d.val + wsum ω (w.take p) := hc
    obtain ⟨h1, h2, h3, h4⟩ := hc'
    by_cases hr : 0 < r.val
    · right
      have hle := wsum_take_le ω w p
      have hlt : bl () < w.length := by omega
      have hf' : decide (w.length ≤ bl ()) = false := decide_eq_false (Nat.not_le.mpr hlt)
      have hstep := (wlMachine δ s₀ F C ω d).step_of_eq (c := ⟨(s, r), p, bl⟩) (w := w)
        (wl_step_pos δ s₀ F C ω d (s, r) _ _ hr hf')
      refine ⟨_, hstep, wl_inv_step δ s₀ F C ω d hc hstep, ?_⟩
      show (w.length - advance w.length p false) * (C + 1) + (r.val - 1) <
        (w.length - p) * (C + 1) + r.val
      rw [advance_false]
      omega
    · have hr0 : r.val = 0 := by omega
      by_cases hp : p < w.length
      · right
        have hw : w[p]? = some w[p] := List.getElem?_eq_getElem hp
        have hstep := (wlMachine δ s₀ F C ω d).step_of_eq (c := ⟨(s, r), p, bl⟩) (w := w)
          (x := ((δ s w[p], ω w[p]), true, fun _ => false)) (by
            show (wlMachine δ s₀ F C ω d).step (s, r) w[p]? _ = _
            rw [hw]
            exact wl_step_zero_some δ s₀ F C ω d (s, r) _ _ hr0)
        refine ⟨_, hstep, wl_inv_step δ s₀ F C ω d hc hstep, ?_⟩
        show (w.length - advance w.length p true) * (C + 1) + (ω w[p]).val <
          (w.length - p) * (C + 1) + r.val
        rw [advance_true_lt hp]
        have hω := (ω w[p]).isLt
        have hmul : (w.length - p) * (C + 1) = (w.length - (p + 1)) * (C + 1) + (C + 1) := by
          rw [← Nat.succ_mul]
          congr 1
          omega
        omega
      · left
        have hpn : p = w.length := by omega
        subst hpn
        rw [List.take_length] at h3 h4
        refine ⟨⟨?_, hr0⟩, le_rfl, fun i => ?_⟩
        · show s ∈ F
          rw [h3]
          exact hF
        · show w.length ≤ bl ()
          omega

end WeightedLength

/-! ## Section 2: The Languages `J_k` and `P_{j,k}` -/

section JLanguages

variable {k : ℕ}

/-- The alphabet of `J_k`: the letters `a₁, …, a_{k+1}` (as `some i`, `i : Fin (k + 1)`) and the
separator `#` (as `none`). -/
abbrev JSym (k : ℕ) : Type := Option (Fin (k + 1))

/-- The letter word `a₁^{l₁} a₂^{l₂} … a_{k+1}^{l_{k+1}}` over `Fin (k + 1)`. -/
def blocksFin (l : Fin (k + 1) → ℕ) : List (Fin (k + 1)) :=
  (List.ofFn fun i => List.replicate (l i) i).flatten

/-- The word `a₁^{l₁} a₂^{l₂} … a_{k+1}^{l_{k+1}}` over `JSym k`. -/
def blocks (l : Fin (k + 1) → ℕ) : List (JSym k) := (blocksFin l).map some

/-- Letter `j` occurs exactly `l j` times in `blocksFin l`. -/
theorem count_blocksFin (l : Fin (k + 1) → ℕ) (j : Fin (k + 1)) :
    (blocksFin l).count j = l j := by
  rw [blocksFin, List.count_flatten, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, List.count_replicate, beq_iff_eq]
  rw [Finset.sum_ite_eq' Finset.univ j]
  simp

/-- The length of `blocksFin l` is the sum of the exponents. -/
theorem length_blocksFin (l : Fin (k + 1) → ℕ) : (blocksFin l).length = ∑ i, l i := by
  rw [blocksFin, List.length_flatten, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply, List.length_replicate]

/-- Letter `a_j` occurs exactly `l j` times in `blocks l`. -/
theorem count_some_blocks (l : Fin (k + 1) → ℕ) (j : Fin (k + 1)) :
    (blocks l).count (some j) = l j := by
  rw [blocks, List.count_map_of_injective _ _ (Option.some_injective _), count_blocksFin]

/-- The length of `blocks l` is the sum of the exponents. -/
theorem length_blocks (l : Fin (k + 1) → ℕ) : (blocks l).length = ∑ i, l i := by
  simp [blocks, length_blocksFin]

/-- Block words are sorted. -/
theorem pairwise_blocksFin (l : Fin (k + 1) → ℕ) : (blocksFin l).Pairwise (· ≤ ·) := by
  rw [blocksFin, List.pairwise_flatten]
  refine ⟨?_, ?_⟩
  · intro u hu
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).mp hu
    exact List.pairwise_replicate.mpr (Or.inr le_rfl)
  · rw [List.pairwise_ofFn]
    intro i j hij x hx y hy
    rw [List.eq_of_mem_replicate hx, List.eq_of_mem_replicate hy]
    exact hij.le

/-- Every sorted letter word is a block word. -/
theorem eq_blocksFin_of_pairwise {u : List (Fin (k + 1))} (h : u.Pairwise (· ≤ ·)) :
    u = blocksFin fun i => u.count i := by
  refine List.Perm.eq_of_pairwise' h (pairwise_blocksFin _) (List.perm_iff_count.mpr fun a => ?_)
  rw [count_blocksFin]

/-- Transition function of the format DFA: the state `some (side, lo)` records whether `#` has
been read (`side`) and the last letter read on the current side (`lo`, initially `a₁`); `none`
is the rejecting sink. -/
def fmtStep : Option (Bool × Fin (k + 1)) → JSym k → Option (Bool × Fin (k + 1))
  | none, _ => none
  | some (sd, lo), some i => if lo ≤ i then some (sd, i) else none
  | some (false, _), none => some (true, 0)
  | some (true, _), none => none

/-- Accepting states of the format DFA: exactly one `#` has been read. -/
def fmtAccept (k : ℕ) : Set (Option (Bool × Fin (k + 1))) := {s | ∃ lo, s = some (true, lo)}

/-- The sink of the format DFA is absorbing. -/
theorem foldl_fmtStep_none (w : List (JSym k)) :
    w.foldl fmtStep (none : Option (Bool × Fin (k + 1))) = none := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

/-- After `#`, the format DFA accepts exactly the sorted letter words. -/
theorem fmt_true_iff (lo : Fin (k + 1)) (w : List (JSym k)) :
    w.foldl fmtStep (some (true, lo)) ∈ fmtAccept k ↔
      ∃ v : List (Fin (k + 1)), w = v.map some ∧ (lo :: v).IsChain (· ≤ ·) := by
  induction w generalizing lo with
  | nil => exact ⟨fun _ => ⟨[], rfl, List.isChain_singleton _⟩, fun _ => ⟨lo, rfl⟩⟩
  | cons a w ih =>
    cases a with
    | none =>
      have h : (none :: w).foldl fmtStep (some (true, lo)) = none := foldl_fmtStep_none w
      rw [h]
      constructor
      · rintro ⟨lo', h'⟩
        exact absurd h' (by simp)
      · rintro ⟨v, hv, -⟩
        cases v with
        | nil => exact absurd hv (by simp)
        | cons b v => exact absurd hv (by simp)
    | some i =>
      by_cases hle : lo ≤ i
      · have h : (some i :: w).foldl fmtStep (some (true, lo)) =
            w.foldl fmtStep (some (true, i)) := by
          show w.foldl fmtStep (fmtStep (some (true, lo)) (some i)) = _
          simp [fmtStep, hle]
        rw [h, ih i]
        constructor
        · rintro ⟨v, rfl, hv⟩
          exact ⟨i :: v, rfl, List.isChain_cons_cons.mpr ⟨hle, hv⟩⟩
        · rintro ⟨v, hv, hc⟩
          cases v with
          | nil => exact absurd hv (by simp)
          | cons b v =>
            simp only [List.map_cons, List.cons.injEq, Option.some.injEq] at hv
            obtain ⟨rfl, rfl⟩ := hv
            exact ⟨v, rfl, (List.isChain_cons_cons.mp hc).2⟩
      · have h : (some i :: w).foldl fmtStep (some (true, lo)) = none := by
          show w.foldl fmtStep (fmtStep (some (true, lo)) (some i)) = _
          simp [fmtStep, hle, foldl_fmtStep_none]
        rw [h]
        constructor
        · rintro ⟨lo', h'⟩
          exact absurd h' (by simp)
        · rintro ⟨v, hv, hc⟩
          cases v with
          | nil => exact absurd hv (by simp)
          | cons b v =>
            simp only [List.map_cons, List.cons.injEq, Option.some.injEq] at hv
            obtain ⟨rfl, rfl⟩ := hv
            exact absurd (List.isChain_cons_cons.mp hc).1 hle

/-- Before `#`, the format DFA accepts exactly `u # v` with `u`, `v` sorted letter words. -/
theorem fmt_false_iff (lo : Fin (k + 1)) (w : List (JSym k)) :
    w.foldl fmtStep (some (false, lo)) ∈ fmtAccept k ↔
      ∃ u v : List (Fin (k + 1)), w = u.map some ++ none :: v.map some ∧
        (lo :: u).IsChain (· ≤ ·) ∧ ((0 : Fin (k + 1)) :: v).IsChain (· ≤ ·) := by
  induction w generalizing lo with
  | nil =>
    constructor
    · rintro ⟨lo', h'⟩
      have h'' : some (false, lo) = some (true, lo') := h'
      exact absurd h'' (by simp)
    · rintro ⟨u, v, huv, -⟩
      cases u with
      | nil => exact absurd huv (by simp)
      | cons b u => exact absurd huv (by simp)
  | cons a w ih =>
    cases a with
    | none =>
      have h : (none :: w).foldl fmtStep (some (false, lo)) =
          w.foldl fmtStep (some (true, 0)) := rfl
      rw [h, fmt_true_iff]
      constructor
      · rintro ⟨v, rfl, hv⟩
        exact ⟨[], v, rfl, List.isChain_singleton _, hv⟩
      · rintro ⟨u, v, huv, -, hv⟩
        cases u with
        | nil =>
          simp only [List.map_nil, List.nil_append, List.cons.injEq, true_and] at huv
          exact ⟨v, huv, hv⟩
        | cons b u => exact absurd huv (by simp)
    | some i =>
      by_cases hle : lo ≤ i
      · have h : (some i :: w).foldl fmtStep (some (false, lo)) =
            w.foldl fmtStep (some (false, i)) := by
          show w.foldl fmtStep (fmtStep (some (false, lo)) (some i)) = _
          simp [fmtStep, hle]
        rw [h, ih i]
        constructor
        · rintro ⟨u, v, rfl, hu, hv⟩
          exact ⟨i :: u, v, rfl, List.isChain_cons_cons.mpr ⟨hle, hu⟩, hv⟩
        · rintro ⟨u, v, huv, hu, hv⟩
          cases u with
          | nil => exact absurd huv (by simp)
          | cons b u =>
            simp only [List.map_cons, List.cons_append, List.cons.injEq, Option.some.injEq] at huv
            obtain ⟨rfl, rfl⟩ := huv
            exact ⟨u, v, rfl, (List.isChain_cons_cons.mp hu).2, hv⟩
      · have h : (some i :: w).foldl fmtStep (some (false, lo)) = none := by
          show w.foldl fmtStep (fmtStep (some (false, lo)) (some i)) = _
          simp [fmtStep, hle, foldl_fmtStep_none]
        rw [h]
        constructor
        · rintro ⟨lo', h'⟩
          exact absurd h' (by simp)
        · rintro ⟨u, v, huv, hu, -⟩
          cases u with
          | nil => exact absurd huv (by simp)
          | cons b u =>
            simp only [List.map_cons, List.cons_append, List.cons.injEq, Option.some.injEq] at huv
            obtain ⟨rfl, rfl⟩ := huv
            exact absurd (List.isChain_cons_cons.mp hu).1 hle

/-- The format language `a₁* a₂* … a_{k+1}* # a₁* a₂* … a_{k+1}*`. -/
def JFormat (k : ℕ) : Language (JSym k) :=
  {w | ∃ l m : Fin (k + 1) → ℕ, w = blocks l ++ none :: blocks m}

/-- A chain starting at the least letter is a sorted word. -/
theorem isChain_zero_cons_iff (v : List (Fin (k + 1))) :
    ((0 : Fin (k + 1)) :: v).IsChain (· ≤ ·) ↔ v.Pairwise (· ≤ ·) := by
  rw [List.isChain_iff_pairwise, List.pairwise_cons]
  exact ⟨fun h => h.2, fun h => ⟨fun a _ => Fin.zero_le a, h⟩⟩

/-- The format DFA accepts exactly the format language. -/
theorem fmt_accept_iff (w : List (JSym k)) :
    w.foldl fmtStep (some (false, 0)) ∈ fmtAccept k ↔ w ∈ JFormat k := by
  rw [fmt_false_iff]
  constructor
  · rintro ⟨u, v, rfl, hu, hv⟩
    rw [isChain_zero_cons_iff] at hu hv
    refine ⟨fun i => u.count i, fun i => v.count i, ?_⟩
    rw [blocks, blocks, ← eq_blocksFin_of_pairwise hu, ← eq_blocksFin_of_pairwise hv]
  · rintro ⟨l, m, rfl⟩
    exact ⟨blocksFin l, blocksFin m, rfl, (isChain_zero_cons_iff _).mpr (pairwise_blocksFin l),
      (isChain_zero_cons_iff _).mpr (pairwise_blocksFin m)⟩

/-- Symbol weights for `P_{j,k}`: the letter `a_j` weighs `2k`, every other symbol `0`. -/
def jWeight (k : ℕ) (j : Fin (k + 1)) : JSym k → Fin (2 * k + 1) :=
  fun x => if x = some j then ⟨2 * k, Nat.lt_succ_self _⟩ else 0

/-- The weighted length for `jWeight` counts the occurrences of `a_j`, times `2k`. -/
theorem wsum_jWeight (j : Fin (k + 1)) (w : List (JSym k)) :
    wsum (jWeight k j) w = 2 * k * w.count (some j) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h : wsum (jWeight k j) (a :: w) = (jWeight k j a).val + wsum (jWeight k j) w := by
      simp [wsum]
    rw [h, ih, List.count_cons]
    by_cases ha : a = some j
    · simp [jWeight, ha]
      ring
    · simp [jWeight, ha]

/-- The language `P_{j,k} = { a₁^{l₁} … a_{k+1}^{l_{k+1}} # a₁^{m₁} … a_{k+1}^{m_{k+1}} |
2k (l_j + m_j) = |w| - 1 }` from the proof of Theorem 5, stated with letter counts. -/
def P (k : ℕ) (j : Fin (k + 1)) : Language (JSym k) :=
  {w | w ∈ JFormat k ∧ 2 * k * w.count (some j) + 1 = w.length}

/-- `P_{j,k}` is accepted by a deterministic partially blind automaton with two heads. -/
theorem P_inDPBFA (k : ℕ) (hk : 1 ≤ k) (j : Fin (k + 1)) : InDPBFA 1 (P k j) := by
  have h := (wlMachine (fmtStep (k := k)) (some (false, 0)) (fmtAccept k) (2 * k) (jWeight k j)
    ⟨1, by omega⟩).inDPBFA
  have hL : (wlMachine (fmtStep (k := k)) (some (false, 0)) (fmtAccept k) (2 * k) (jWeight k j)
      ⟨1, by omega⟩).toNPBFA.language = P k j := by
    ext w
    rw [NPBFA.mem_language, wl_accepts_iff, fmt_accept_iff, wsum_jWeight]
    constructor
    · rintro ⟨h1, h2⟩
      have h2' : 1 + 2 * k * w.count (some j) = w.length := h2
      exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      show 1 + 2 * k * w.count (some j) = w.length
      omega
  rw [hL, Fintype.card_unit] at h
  exact h

/-- The language `J_k` of Theorem 1: words `a₁^{l₁} … a_{k+1}^{l_{k+1}} # a₁^{m₁} … a_{k+1}^{m_{k+1}}`
with `2k (lᵢ + mᵢ) = |w| - 1` for the first `k` letters (the letter `a_{k+1}` is unconstrained). -/
def J (k : ℕ) : Language (JSym k) :=
  {w | ∃ l m : Fin (k + 1) → ℕ, w = blocks l ++ none :: blocks m ∧
    ∀ i : Fin (k + 1), i.val < k → 2 * k * (l i + m i) + 1 = w.length}

/-- Letter counts of a word in the format. -/
theorem count_some_word (l m : Fin (k + 1) → ℕ) (j : Fin (k + 1)) :
    (blocks l ++ none :: blocks m).count (some j) = l j + m j := by
  rw [List.count_append, List.count_cons, count_some_blocks, count_some_blocks]
  simp

/-- `J_k` in terms of letter counts. -/
theorem mem_J_iff (k : ℕ) (w : List (JSym k)) :
    w ∈ J k ↔ w ∈ JFormat k ∧
      ∀ i : Fin (k + 1), i.val < k → 2 * k * w.count (some i) + 1 = w.length := by
  constructor
  · rintro ⟨l, m, rfl, h⟩
    refine ⟨⟨l, m, rfl⟩, fun i hi => ?_⟩
    rw [count_some_word]
    exact h i hi
  · rintro ⟨⟨l, m, rfl⟩, h⟩
    refine ⟨l, m, rfl, fun i hi => ?_⟩
    have h' := h i hi
    rwa [count_some_word] at h'

/-- Partial intersections `P_{1,k} ∩ … ∩ P_{m,k}`. -/
def JPart (k m : ℕ) : Language (JSym k) :=
  {w | w ∈ JFormat k ∧ ∀ i : Fin (k + 1), i.val < m → 2 * k * w.count (some i) + 1 = w.length}

/-- `J_k = P_{1,k} ∩ … ∩ P_{k,k}`. -/
theorem JPart_self (k : ℕ) : JPart k k = J k := by
  ext w
  exact (mem_J_iff k w).symm

/-- The first partial intersection is `P_{1,k}`. -/
theorem JPart_one (k : ℕ) : JPart k 1 = P k 0 := by
  ext w
  constructor
  · rintro ⟨hf, h⟩
    exact ⟨hf, h 0 Nat.zero_lt_one⟩
  · rintro ⟨hf, h⟩
    refine ⟨hf, fun i hi => ?_⟩
    have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.mp hi)
    rw [hi0]
    exact h

/-- Each partial intersection adds one more `P_{j,k}`. -/
theorem JPart_succ (k m : ℕ) (hm : m < k + 1) :
    JPart k (m + 1) = JPart k m ⊓ P k ⟨m, hm⟩ := by
  ext w
  constructor
  · rintro ⟨hf, h⟩
    exact ⟨⟨hf, fun i hi => h i (Nat.lt_succ_of_lt hi)⟩, hf, h ⟨m, hm⟩ (Nat.lt_succ_self m)⟩
  · rintro ⟨⟨hf, h⟩, -, hm'⟩
    refine ⟨hf, fun i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · exact h i hlt
    · have hi' : i = ⟨m, hm⟩ := Fin.ext heq
      rw [hi']
      exact hm'

/-- The partial intersections are accepted with one blind head per intersected language. -/
theorem JPart_inDPBFA (k : ℕ) (hk : 1 ≤ k) :
    ∀ m, 1 ≤ m → m ≤ k → InDPBFA m (JPart k m) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro _
    rw [JPart_one]
    exact P_inDPBFA k hk 0
  | succ m hm ih =>
    intro hmk
    rw [JPart_succ k m (by omega)]
    exact (ih (by omega)).inter (P_inDPBFA k hk _)

/-- **Theorem 1, upper bound.** `J_k` is accepted by a deterministic partially blind automaton
with `k + 1` heads (`k` blind heads), for every `k ≥ 1`. -/
theorem J_inDPBFA (k : ℕ) (hk : 1 ≤ k) : InDPBFA k (J k) := by
  rw [← JPart_self]
  exact JPart_inDPBFA k hk k hk le_rfl

/-- Left exponents of the fooling words: `lᵢ` for `i ≤ k` and `kM - Σ lᵢ` for `a_{k+1}`. -/
def leftCounts (k M : ℕ) (l : Fin k → Fin (M + 1)) : Fin (k + 1) → ℕ :=
  fun i => if h : i.val < k then (l ⟨i.val, h⟩).val else k * M - ∑ j, (l j).val

/-- Right exponents of the fooling words: `M - lᵢ` for `i ≤ k` and `Σ lᵢ` for `a_{k+1}`. -/
def rightCounts (k M : ℕ) (l : Fin k → Fin (M + 1)) : Fin (k + 1) → ℕ :=
  fun i => if h : i.val < k then M - (l ⟨i.val, h⟩).val else ∑ j, (l j).val

/-- The exponents `lᵢ ≤ M` sum to at most `kM`. -/
theorem sum_le_mul (k M : ℕ) (l : Fin k → Fin (M + 1)) : ∑ j, (l j).val ≤ k * M := by
  calc ∑ j, (l j).val ≤ ∑ _j : Fin k, M :=
        Finset.sum_le_sum fun j _ => Nat.lt_succ_iff.mp (l j).isLt
    _ = k * M := by simp

/-- The left half of every fooling word has length `kM`. -/
theorem sum_leftCounts (k M : ℕ) (l : Fin k → Fin (M + 1)) :
    ∑ i, leftCounts k M l i = k * M := by
  rw [Fin.sum_univ_castSucc]
  have h := sum_le_mul k M l
  simp [leftCounts]
  omega

/-- The right half of every fooling word has length `kM + 1` (including `#`). -/
theorem sum_rightCounts (k M : ℕ) (l : Fin k → Fin (M + 1)) :
    ∑ i, rightCounts k M l i = k * M := by
  rw [Fin.sum_univ_castSucc]
  simp only [rightCounts, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte, Fin.eta, Fin.val_last,
    lt_self_iff_false]
  rw [← Finset.sum_add_distrib]
  calc ∑ x : Fin k, (M - (l x).val + (l x).val) = ∑ _x : Fin k, M :=
        Finset.sum_congr rfl fun x _ => Nat.sub_add_cancel (Nat.lt_succ_iff.mp (l x).isLt)
    _ = k * M := by simp

/-- Left halves of the fooling words for Theorem 1. -/
def jx (k M : ℕ) (l : Fin k → Fin (M + 1)) : List (JSym k) := blocks (leftCounts k M l)

/-- Right halves (starting with `#`) of the fooling words for Theorem 1. -/
def jy (k M : ℕ) (l : Fin k → Fin (M + 1)) : List (JSym k) := none :: blocks (rightCounts k M l)

/-- Left halves have length `kM`. -/
theorem length_jx (k M : ℕ) (l : Fin k → Fin (M + 1)) : (jx k M l).length = k * M := by
  rw [jx, length_blocks, sum_leftCounts]

/-- Right halves have length `kM + 1`. -/
theorem length_jy (k M : ℕ) (l : Fin k → Fin (M + 1)) : (jy k M l).length = k * M + 1 := by
  rw [jy, List.length_cons, length_blocks, sum_rightCounts]

/-- Every fooling word lies in `J_k`. -/
theorem jword_mem (k M : ℕ) (l : Fin k → Fin (M + 1)) : jx k M l ++ jy k M l ∈ J k := by
  refine ⟨leftCounts k M l, rightCounts k M l, rfl, fun i hi => ?_⟩
  have hlen : (jx k M l ++ jy k M l).length = k * M + (k * M + 1) := by
    rw [List.length_append, length_jx, length_jy]
  show 2 * k * (leftCounts k M l i + rightCounts k M l i) + 1 = (jx k M l ++ jy k M l).length
  have hl : (l ⟨i.val, hi⟩).val ≤ M := Nat.lt_succ_iff.mp (l ⟨i.val, hi⟩).isLt
  have hsum : leftCounts k M l i + rightCounts k M l i = M := by
    simp only [leftCounts, rightCounts, hi, ↓reduceDIte]
    omega
  rw [hlen, hsum]
  ring

/-- A mixed word `x_l y_{l'}` lies in `J_k` only if `l = l'`. -/
theorem jword_mixed (k M : ℕ) (hk : 1 ≤ k) (l l' : Fin k → Fin (M + 1))
    (h : jx k M l ++ jy k M l' ∈ J k) : l = l' := by
  obtain ⟨-, hcount⟩ := (mem_J_iff k _).mp h
  funext i
  have hlen : (jx k M l ++ jy k M l').length = 2 * k * M + 1 := by
    rw [List.length_append, length_jx, length_jy]
    ring
  have hc := hcount ⟨i.val, by omega⟩ i.isLt
  rw [hlen] at hc
  have hcnt : (jx k M l ++ jy k M l').count (some (⟨i.val, by omega⟩ : Fin (k + 1))) =
      (l i).val + (M - (l' i).val) := by
    rw [jx, jy, count_some_word]
    simp [leftCounts, rightCounts]
  rw [hcnt] at hc
  have hl' : (l' i).val ≤ M := Nat.lt_succ_iff.mp (l' i).isLt
  have hmul : 2 * k * ((l i).val + (M - (l' i).val)) = 2 * k * M := by omega
  have heq := Nat.eq_of_mul_eq_mul_left (by omega : 0 < 2 * k) hmul
  exact Fin.ext (by omega)

/-- **Theorem 1, lower bound.** `J_k` is accepted by no nondeterministic partially blind
automaton with `k` heads (`k - 1` blind heads), for every `k ≥ 1`. -/
theorem J_not_inNPBFA (k : ℕ) (hk : 1 ≤ k) : ¬ InNPBFA (k - 1) (J k) := by
  rintro ⟨Q, ι, _, _, B, hι, hL⟩
  let M := Fintype.card Q * (2 * k) ^ (k - 1)
  have hacc : ∀ l : Fin k → Fin (M + 1), B.Accepts (jx k M l ++ jy k M l) := fun l => by
    rw [← NPBFA.mem_language, hL]
    exact jword_mem k M l
  have hcard : Fintype.card Q * (2 * k * M + 1 + 1) ^ Fintype.card ι <
      Fintype.card (Fin k → Fin (M + 1)) := by
    rw [hι]
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    have h1 : 2 * k * M + 1 + 1 ≤ 2 * k * (M + 1) := by nlinarith
    calc Fintype.card Q * (2 * k * M + 1 + 1) ^ (k - 1)
        ≤ Fintype.card Q * (2 * k * (M + 1)) ^ (k - 1) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
      _ = M * (M + 1) ^ (k - 1) := by rw [Nat.mul_pow, ← Nat.mul_assoc]
      _ < (M + 1) * (M + 1) ^ (k - 1) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self M) (Nat.pos_of_ne_zero (by positivity))
      _ = (M + 1) ^ k := by
          rw [← pow_succ']
          congr 1
          omega
  obtain ⟨l, l', hne, hmix⟩ := B.crossing_fooling (jx k M) (jy k M) (k * M) (2 * k * M + 1)
    (length_jx k M) (fun l => by rw [length_jy]; ring) hacc hcard
  have hmem : jx k M l ++ jy k M l' ∈ J k := by
    rw [← hL]
    exact hmix
  exact hne (jword_mixed k M hk l l' hmem)

end JLanguages

/-! ## Section 3: Theorems 2, 5 and 6 -/

/-- **Theorem 1 (Ďuriš).** For every `k ≥ 1`, `J_k` is accepted by a deterministic partially
blind automaton with `k + 1` heads but by no nondeterministic one with `k` heads. -/
theorem duris_theorem1 (k : ℕ) (hk : 1 ≤ k) : InDPBFA k (J k) ∧ ¬ InNPBFA (k - 1) (J k) :=
  ⟨J_inDPBFA k hk, J_not_inNPBFA k hk⟩

/-- **Theorem 2 (Ďuriš).** For every number `b` of blind heads (`k = b + 1` heads),
`L(k-DPBFA) ⊊ L((k+1)-DPBFA)` and `L(k-NPBFA) ⊊ L((k+1)-NPBFA)`, the separation being witnessed
by `J_k` (including the base case `k = 1` of finite automata). -/
theorem duris_theorem2 (b : ℕ) :
    (∀ {α : Type} (L : Language α), InDPBFA b L → InDPBFA (b + 1) L) ∧
    (∀ {α : Type} (L : Language α), InNPBFA b L → InNPBFA (b + 1) L) ∧
    (InDPBFA (b + 1) (J (b + 1)) ∧ ¬ InDPBFA b (J (b + 1))) ∧
    (InNPBFA (b + 1) (J (b + 1)) ∧ ¬ InNPBFA b (J (b + 1))) := by
  have hJ := J_inDPBFA (b + 1) (Nat.succ_pos b)
  have hnJ : ¬ InNPBFA b (J (b + 1)) := J_not_inNPBFA (b + 1) (Nat.succ_pos b)
  exact ⟨fun L h => h.mono 1, fun L h => h.mono 1, ⟨hJ, fun h => hnJ h.inNPBFA⟩,
    ⟨hJ.inNPBFA, hnJ⟩⟩

/-- **Theorem 5 (Ďuriš).** For `k ≥ 2` heads (`b ≥ 1` blind heads), neither `L(k-NPBFA)` nor
`L(k-DPBFA)` is closed under intersection: all `P_{j,k}` lie in both classes, but their
intersection `J_k` lies in neither. -/
theorem duris_theorem5 (b : ℕ) (hb : 1 ≤ b) :
    ¬ (∀ L₁ L₂ : Language (JSym (b + 1)), InNPBFA b L₁ → InNPBFA b L₂ → InNPBFA b (L₁ ⊓ L₂)) ∧
    ¬ (∀ L₁ L₂ : Language (JSym (b + 1)), InDPBFA b L₁ → InDPBFA b L₂ → InDPBFA b (L₁ ⊓ L₂)) := by
  have hnJ : ¬ InNPBFA b (J (b + 1)) := J_not_inNPBFA (b + 1) (Nat.succ_pos b)
  have hP : ∀ j, InDPBFA b (P (b + 1) j) := fun j =>
    (P_inDPBFA (b + 1) (Nat.succ_pos b) j).mono_le hb
  constructor
  · intro hcl
    have hall : ∀ m, 1 ≤ m → m ≤ b + 1 → InNPBFA b (JPart (b + 1) m) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        intro _
        rw [JPart_one]
        exact (hP 0).inNPBFA
      | succ m hm ih =>
        intro hmk
        rw [JPart_succ (b + 1) m (by omega)]
        exact hcl _ _ (ih (by omega)) (hP _).inNPBFA
    exact hnJ (JPart_self (b + 1) ▸ hall (b + 1) (Nat.succ_pos b) le_rfl)
  · intro hcl
    have hall : ∀ m, 1 ≤ m → m ≤ b + 1 → InDPBFA b (JPart (b + 1) m) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base =>
        intro _
        rw [JPart_one]
        exact hP 0
      | succ m hm ih =>
        intro hmk
        rw [JPart_succ (b + 1) m (by omega)]
        exact hcl _ _ (ih (by omega)) (hP _)
    exact hnJ (JPart_self (b + 1) ▸ hall (b + 1) (Nat.succ_pos b) le_rfl).inNPBFA

/-- **Theorem 6 (Ďuriš).** For `k ≥ 2` heads, `L(k-DPBFA)` is not closed under union: it is
closed under complementation, so closure under union would give closure under intersection. -/
theorem duris_theorem6 (b : ℕ) (hb : 1 ≤ b) :
    ¬ (∀ L₁ L₂ : Language (JSym (b + 1)), InDPBFA b L₁ → InDPBFA b L₂ → InDPBFA b (L₁ ⊔ L₂)) := by
  intro hcl
  refine (duris_theorem5 b hb).2 fun L₁ L₂ h₁ h₂ => ?_
  have h := (hcl _ _ h₁.compl h₂.compl).compl
  rwa [compl_sup, compl_compl, compl_compl] at h

/-! ## Section 4: Theorems 3 and 4 (Boolean Closure of the Multihead Families) -/

/-- `L` is accepted by some nondeterministic partially blind multihead automaton. -/
def InNPBFAFamily {α : Type} (L : Language α) : Prop := ∃ b, InNPBFA b L

/-- `L` is accepted by some deterministic partially blind multihead automaton. -/
def InDPBFAFamily {α : Type} (L : Language α) : Prop := ∃ b, InDPBFA b L

/-- The non-palindromes over a binary alphabet. -/
def nonPal : Language Bool := {w | w ≠ w.reverse}

/-- Control states of the two-head nondeterministic automaton for the non-palindromes. -/
inductive NonPalState where
  -- Blind head at twice the read position; ready to advance or to guess the mismatch position.
  | fast
  -- Blind head one cell ahead of `fast`; the read head still has to advance.
  | half
  -- Mismatch position guessed with symbol `a`; both heads move in lockstep.
  | sync (a : Bool)
  -- Mismatch verified; the read head sweeps to the endmarker.
  | done
  deriving DecidableEq, Fintype

/-- A nondeterministic partially blind two-head automaton for the non-palindromes: the blind head
runs at double speed until the read head guesses a position `i`, remembering `wᵢ`; then both
heads move in lockstep, so the read head scans the mirror position `|w| - 1 - i` exactly when the
blind head reaches the endmarker, where the two symbols are compared. -/
def nonPalNFA : NPBFA NonPalState Unit Bool where
  start := .fast
  accept := {.done}
  step := fun q s f =>
    match q, s with
    | .fast, some a => {x | f () = false ∧
        (x = (.half, false, fun _ => true) ∨ x = (.sync a, false, fun _ => true))}
    | .half, some _ => {x | f () = false ∧ x = (.fast, true, fun _ => true)}
    | .sync a, some a' => {x | (f () = false ∧ x = (.sync a, true, fun _ => true)) ∨
        (f () = true ∧ a' ≠ a ∧ x = (.done, true, fun _ => false))}
    | .done, some _ => {x | x = (.done, true, fun _ => false)}
    | _, none => ∅

/-- Soundness invariant of `nonPalNFA`. -/
def NonPalInv (w : List Bool) (c : Cfg NonPalState Unit) : Prop :=
  c.Within w.length ∧
  match c.state with
  | .fast => c.blind () = 2 * c.read
  | .half => c.blind () = 2 * c.read + 1
  | .sync a => ∃ i, w[i]? = some a ∧ c.blind () = c.read + i + 1
  | .done => ∃ i a a', w[i]? = some a ∧ w[w.length - 1 - i]? = some a' ∧ a' ≠ a

/-- The soundness invariant is preserved by every step. -/
theorem nonPal_inv_step {w : List Bool} {c c' : Cfg NonPalState Unit} (hc : NonPalInv w c)
    (hs : nonPalNFA.Step w c c') : NonPalInv w c' := by
  refine ⟨hs.within hc.1, ?_⟩
  obtain ⟨q, p, bl⟩ := c
  obtain ⟨hwi, hq⟩ := hc
  have hbl : bl () ≤ w.length := hwi.2 ()
  obtain ⟨x, hx, rfl⟩ := NPBFA.step_elim hs
  cases hw : w[p]? with
  | none =>
    rw [hw] at hx
    cases q <;> exact False.elim hx
  | some a =>
    rw [hw] at hx
    have hpn : p < w.length := (List.getElem?_eq_some_iff.mp hw).1
    cases q with
    | fast =>
      have hq' : bl () = 2 * p := hq
      obtain ⟨hf, rfl | rfl⟩ := hx
      · have hlt : bl () < w.length := Nat.lt_of_not_le (of_decide_eq_false hf)
        show advance w.length (bl ()) true = 2 * advance w.length p false + 1
        rw [advance_true_lt hlt, advance_false]
        omega
      · have hlt : bl () < w.length := Nat.lt_of_not_le (of_decide_eq_false hf)
        show ∃ i, w[i]? = some a ∧
          advance w.length (bl ()) true = advance w.length p false + i + 1
        refine ⟨p, hw, ?_⟩
        rw [advance_true_lt hlt, advance_false]
        omega
    | half =>
      have hq' : bl () = 2 * p + 1 := hq
      obtain ⟨hf, rfl⟩ := hx
      have hlt : bl () < w.length := Nat.lt_of_not_le (of_decide_eq_false hf)
      show advance w.length (bl ()) true = 2 * advance w.length p true
      rw [advance_true_lt hlt, advance_true_lt hpn]
      omega
    | sync a₀ =>
      obtain ⟨i, hi, hq'⟩ : ∃ i, w[i]? = some a₀ ∧ bl () = p + i + 1 := hq
      rcases hx with ⟨hf, rfl⟩ | ⟨hf, hne, rfl⟩
      · have hlt : bl () < w.length := Nat.lt_of_not_le (of_decide_eq_false hf)
        show ∃ i, w[i]? = some a₀ ∧
          advance w.length (bl ()) true = advance w.length p true + i + 1
        refine ⟨i, hi, ?_⟩
        rw [advance_true_lt hlt, advance_true_lt hpn]
        omega
      · have hge : w.length ≤ bl () := of_decide_eq_true hf
        show ∃ i a a', w[i]? = some a ∧ w[w.length - 1 - i]? = some a' ∧ a' ≠ a
        refine ⟨i, a₀, a, hi, ?_, hne⟩
        have hpi : w.length - 1 - i = p := by omega
        rw [hpi]
        exact hw
    | done =>
      have hx' : x = (NonPalState.done, true, fun _ => false) := hx
      subst hx'
      exact hq

/-- Soundness: `nonPalNFA` only accepts non-palindromes. -/
theorem nonPal_sound {w : List Bool} (h : nonPalNFA.Accepts w) : w ∈ nonPal := by
  have h0 : NonPalInv w nonPalNFA.init := ⟨nonPalNFA.init_within _, rfl⟩
  refine NPBFA.Accepts.of_invariant (NonPalInv w) h0 (fun c c' => nonPal_inv_step) ?_ h
  rintro ⟨q, p, bl⟩ ⟨-, hq⟩ hf
  have hd : q = NonPalState.done := hf.1
  subst hd
  obtain ⟨i, a, a', h1, h2, hne⟩ :
      ∃ i a a', w[i]? = some a ∧ w[w.length - 1 - i]? = some a' ∧ a' ≠ a := hq
  intro heq
  have hi : i < w.length := (List.getElem?_eq_some_iff.mp h1).1
  have hrev : w.reverse[i]? = w[w.length - 1 - i]? := List.getElem?_reverse hi
  rw [← heq, h1, h2] at hrev
  exact hne (Option.some.inj hrev).symm

/-- A non-palindrome has a mismatching mirror pair `wᵢ ≠ w_{|w|-1-i}` in its left half. -/
theorem exists_mismatch {w : List Bool} (h : w ≠ w.reverse) :
    ∃ i a a', 2 * i + 1 < w.length ∧ w[i]? = some a ∧ w[w.length - 1 - i]? = some a' ∧
      a' ≠ a := by
  have h1 : ∃ i : ℕ, w[i]? ≠ w.reverse[i]? := by
    by_contra hcon
    have hall : ∀ i : ℕ, w[i]? = w.reverse[i]? := fun i => not_not.mp fun hi => hcon ⟨i, hi⟩
    exact h (List.ext_getElem? hall)
  obtain ⟨i, hi⟩ := h1
  have hlt : i < w.length := by
    by_contra hge
    have hge' : w.length ≤ i := Nat.le_of_not_lt hge
    have hge'' : w.reverse.length ≤ i := by rw [List.length_reverse]; exact hge'
    rw [List.getElem?_eq_none_iff.mpr hge', List.getElem?_eq_none_iff.mpr hge''] at hi
    exact hi rfl
  rw [List.getElem?_reverse hlt] at hi
  have hlt' : w.length - 1 - i < w.length := by omega
  obtain ⟨a, ha⟩ : ∃ a, w[i]? = some a := ⟨w[i], List.getElem?_eq_getElem hlt⟩
  obtain ⟨a', ha'⟩ : ∃ a', w[w.length - 1 - i]? = some a' :=
    ⟨w[w.length - 1 - i], List.getElem?_eq_getElem hlt'⟩
  have hne : a ≠ a' := by
    intro e
    rw [ha, ha', e] at hi
    exact hi rfl
  rcases Nat.lt_trichotomy i (w.length - 1 - i) with hlt2 | heq | hgt
  · exact ⟨i, a, a', by omega, ha, ha', fun e => hne e.symm⟩
  · rw [← heq, ha] at ha'
    exact absurd (Option.some.inj ha') hne
  · refine ⟨w.length - 1 - i, a', a, by omega, ha', ?_, hne⟩
    rw [show w.length - 1 - (w.length - 1 - i) = i by omega]
    exact ha

/-- Progress invariant of `nonPalNFA` along the accepting computation that guesses position `i`
(with `wᵢ = a`). -/
def NonPalRun (w : List Bool) (i : ℕ) (a : Bool) (c : Cfg NonPalState Unit) : Prop :=
  match c.state with
  | .fast => c.read ≤ i ∧ c.blind () = 2 * c.read
  | .half => c.read < i ∧ c.blind () = 2 * c.read + 1
  | .sync a₀ => a₀ = a ∧ i ≤ c.read ∧ c.read + i + 1 ≤ w.length ∧ c.blind () = c.read + i + 1
  | .done => w.length ≤ c.read + i ∧ c.read ≤ w.length ∧ c.blind () = w.length

/-- Progress measure of `nonPalNFA`. -/
def nonPalMeasure (w : List Bool) (c : Cfg NonPalState Unit) : ℕ :=
  3 * (w.length - c.read) +
    match c.state with
    | .fast => 2
    | .half => 1
    | .sync _ => 1
    | .done => 0

/-- Completeness: `nonPalNFA` accepts every non-palindrome. -/
theorem nonPal_complete {w : List Bool} (h : w ∈ nonPal) : nonPalNFA.Accepts w := by
  obtain ⟨i, a, a', hi, ha, ha', hne⟩ := exists_mismatch h
  have h0 : NonPalRun w i a nonPalNFA.init := ⟨Nat.zero_le _, rfl⟩
  refine NPBFA.accepts_of_progress _ w (NonPalRun w i a) (nonPalMeasure w) h0 ?_
  rintro ⟨q, p, bl⟩ hc
  cases q with
  | fast =>
    obtain ⟨hpi, hb⟩ : p ≤ i ∧ bl () = 2 * p := hc
    right
    have hpn : p < w.length := by omega
    have hbn : bl () < w.length := by omega
    have hf : decide (w.length ≤ bl ()) = false := decide_eq_false (Nat.not_le.mpr hbn)
    rcases Nat.lt_or_eq_of_le hpi with hlt | rfl
    · refine ⟨_, NPBFA.step_mk (List.getElem?_eq_getElem hpn)
        (x := (NonPalState.half, false, fun _ => true)) ⟨hf, Or.inl rfl⟩, ?_, ?_⟩
      · show advance w.length p false < i ∧
          advance w.length (bl ()) true = 2 * advance w.length p false + 1
        rw [advance_false, advance_true_lt hbn]
        omega
      · show 3 * (w.length - advance w.length p false) + 1 < 3 * (w.length - p) + 2
        rw [advance_false]
        omega
    · refine ⟨_, NPBFA.step_mk ha (x := (NonPalState.sync a, false, fun _ => true))
        ⟨hf, Or.inr rfl⟩, ?_, ?_⟩
      · show a = a ∧ p ≤ advance w.length p false ∧
          advance w.length p false + p + 1 ≤ w.length ∧
          advance w.length (bl ()) true = advance w.length p false + p + 1
        rw [advance_false, advance_true_lt hbn]
        exact ⟨rfl, le_rfl, by omega, by omega⟩
      · show 3 * (w.length - advance w.length p false) + 1 < 3 * (w.length - p) + 2
        rw [advance_false]
        omega
  | half =>
    obtain ⟨hpi, hb⟩ : p < i ∧ bl () = 2 * p + 1 := hc
    right
    have hpn : p < w.length := by omega
    have hbn : bl () < w.length := by omega
    have hf : decide (w.length ≤ bl ()) = false := decide_eq_false (Nat.not_le.mpr hbn)
    refine ⟨_, NPBFA.step_mk (List.getElem?_eq_getElem hpn)
      (x := (NonPalState.fast, true, fun _ => true)) ⟨hf, rfl⟩, ?_, ?_⟩
    · show advance w.length p true ≤ i ∧
        advance w.length (bl ()) true = 2 * advance w.length p true
      rw [advance_true_lt hpn, advance_true_lt hbn]
      omega
    · show 3 * (w.length - advance w.length p true) + 2 < 3 * (w.length - p) + 1
      rw [advance_true_lt hpn]
      omega
  | sync a₀ =>
    obtain ⟨rfl, hip, hpn', hb⟩ :
        a₀ = a ∧ i ≤ p ∧ p + i + 1 ≤ w.length ∧ bl () = p + i + 1 := hc
    right
    have hpn : p < w.length := by omega
    by_cases hbn : bl () < w.length
    · have hf : decide (w.length ≤ bl ()) = false := decide_eq_false (Nat.not_le.mpr hbn)
      refine ⟨_, NPBFA.step_mk (List.getElem?_eq_getElem hpn)
        (x := (NonPalState.sync a₀, true, fun _ => true)) (Or.inl ⟨hf, rfl⟩), ?_, ?_⟩
      · show a₀ = a₀ ∧ i ≤ advance w.length p true ∧
          advance w.length p true + i + 1 ≤ w.length ∧
          advance w.length (bl ()) true = advance w.length p true + i + 1
        rw [advance_true_lt hpn, advance_true_lt hbn]
        exact ⟨rfl, by omega, by omega, by omega⟩
      · show 3 * (w.length - advance w.length p true) + 1 < 3 * (w.length - p) + 1
        rw [advance_true_lt hpn]
        omega
    · have hf : decide (w.length ≤ bl ()) = true := decide_eq_true (Nat.le_of_not_lt hbn)
      have hpe : w.length - 1 - i = p := by omega
      rw [hpe] at ha'
      refine ⟨_, NPBFA.step_mk ha' (x := (NonPalState.done, true, fun _ => false))
        (Or.inr ⟨hf, hne, rfl⟩), ?_, ?_⟩
      · show w.length ≤ advance w.length p true + i ∧ advance w.length p true ≤ w.length ∧
          advance w.length (bl ()) false = w.length
        rw [advance_true_lt hpn, advance_false]
        omega
      · show 3 * (w.length - advance w.length p true) + 0 < 3 * (w.length - p) + 1
        rw [advance_true_lt hpn]
        omega
  | done =>
    obtain ⟨hpi, hpn', hb⟩ : w.length ≤ p + i ∧ p ≤ w.length ∧ bl () = w.length := hc
    by_cases hpn : p < w.length
    · right
      refine ⟨_, NPBFA.step_mk (List.getElem?_eq_getElem hpn)
        (x := (NonPalState.done, true, fun _ => false)) rfl, ?_, ?_⟩
      · show w.length ≤ advance w.length p true + i ∧ advance w.length p true ≤ w.length ∧
          advance w.length (bl ()) false = w.length
        rw [advance_true_lt hpn, advance_false]
        omega
      · show 3 * (w.length - advance w.length p true) + 0 < 3 * (w.length - p) + 0
        rw [advance_true_lt hpn]
        omega
    · left
      exact ⟨rfl, Nat.le_of_not_lt hpn, fun _ => le_of_eq hb.symm⟩

/-- The non-palindromes are accepted by a nondeterministic partially blind two-head automaton. -/
theorem nonPal_inNPBFA : InNPBFA 1 nonPal := by
  refine ⟨NonPalState, Unit, inferInstance, inferInstance, nonPalNFA, Fintype.card_unit, ?_⟩
  ext w
  exact ⟨nonPal_sound, nonPal_complete⟩

/-- The palindromes are accepted by no nondeterministic partially blind multihead automaton
(crossing lemma on the words `v vᴿ`). -/
theorem pal_not_inNPBFA (b : ℕ) : ¬ InNPBFA b (nonPalᶜ : Language Bool) := by
  rintro ⟨Q, ι, _, _, B, hι, hL⟩
  obtain ⟨m, hm⟩ := exists_mul_pow_lt_two_pow (Fintype.card Q) 2 b
  have hacc : ∀ v : Fin m → Bool, B.Accepts (List.ofFn v ++ (List.ofFn v).reverse) := fun v => by
    rw [← NPBFA.mem_language, hL]
    intro hne
    exact hne (by rw [List.reverse_append, List.reverse_reverse])
  have hcard : Fintype.card Q * (2 * m + 1) ^ Fintype.card ι <
      Fintype.card (Fin m → Bool) := by
    rw [hι]
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    exact lt_of_le_of_lt
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega : 2 * m + 1 ≤ 2 * (m + 1)) _)) hm
  obtain ⟨v, v', hne, hmix⟩ := B.crossing_fooling (fun v : Fin m → Bool => List.ofFn v)
    (fun v => (List.ofFn v).reverse) m (2 * m) (fun v => by simp) (fun v => by simp; omega)
    hacc hcard
  have hmem : List.ofFn v ++ (List.ofFn v').reverse ∈ (nonPalᶜ : Language Bool) := by
    rw [← hL]
    exact hmix
  have hpal : List.ofFn v ++ (List.ofFn v').reverse =
      (List.ofFn v ++ (List.ofFn v').reverse).reverse := by
    by_contra hcon
    exact hmem hcon
  rw [List.reverse_append, List.reverse_reverse] at hpal
  have hvv : List.ofFn v = List.ofFn v' := List.append_inj_left hpal (by simp)
  exact hne (List.ofFn_injective hvv)

/-- **Theorem 3 (Ibarra–Ravikumar, as cited by Ďuriš).** The family of languages accepted by
nondeterministic partially blind multihead automata is closed under union and intersection but
not under complementation: the non-palindromes are accepted with two heads, the palindromes with
no number of heads. -/
theorem duris_theorem3 :
    (∀ {α : Type} (L₁ L₂ : Language α),
      InNPBFAFamily L₁ → InNPBFAFamily L₂ → InNPBFAFamily (L₁ ⊔ L₂)) ∧
    (∀ {α : Type} (L₁ L₂ : Language α),
      InNPBFAFamily L₁ → InNPBFAFamily L₂ → InNPBFAFamily (L₁ ⊓ L₂)) ∧
    (InNPBFAFamily nonPal ∧ ¬ InNPBFAFamily (nonPalᶜ : Language Bool)) := by
  refine ⟨?_, ?_, ⟨1, nonPal_inNPBFA⟩, ?_⟩
  · rintro α L₁ L₂ ⟨b₁, h₁⟩ ⟨b₂, h₂⟩
    exact ⟨b₁ + b₂, h₁.union h₂⟩
  · rintro α L₁ L₂ ⟨b₁, h₁⟩ ⟨b₂, h₂⟩
    exact ⟨b₁ + b₂, h₁.inter h₂⟩
  · rintro ⟨b, hb⟩
    exact pal_not_inNPBFA b hb

/-- **Theorem 4 (Ibarra–Ravikumar, as cited by Ďuriš).** The family of languages accepted by
deterministic partially blind multihead automata is closed under union, intersection and
complementation. -/
theorem duris_theorem4 :
    (∀ {α : Type} (L₁ L₂ : Language α),
      InDPBFAFamily L₁ → InDPBFAFamily L₂ → InDPBFAFamily (L₁ ⊔ L₂)) ∧
    (∀ {α : Type} (L₁ L₂ : Language α),
      InDPBFAFamily L₁ → InDPBFAFamily L₂ → InDPBFAFamily (L₁ ⊓ L₂)) ∧
    (∀ {α : Type} (L : Language α), InDPBFAFamily L → InDPBFAFamily Lᶜ) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro α L₁ L₂ ⟨b₁, h₁⟩ ⟨b₂, h₂⟩
    exact ⟨b₁ + b₂, h₁.union h₂⟩
  · rintro α L₁ L₂ ⟨b₁, h₁⟩ ⟨b₂, h₂⟩
    exact ⟨b₁ + b₂, h₁.inter h₂⟩
  · rintro α L ⟨b, h⟩
    exact ⟨b, h.compl⟩

/-! ## Section 5: Theorem 7 (Non-Closure under Kleene Star) -/

/-- The language `{aˡ bˡ | l ≥ 0}` with `a = false` and `b = true`. -/
def anbn : Language Bool := {w | ∃ l : ℕ, w = List.replicate l false ++ List.replicate l true}

/-- Transition function of the DFA for `a* b*`: `some x` records the last symbol read (initially
`a`), `none` is the rejecting sink. -/
def abStep : Option Bool → Bool → Option Bool
  | some false, x => some x
  | some true, true => some true
  | some true, false => none
  | none, _ => none

/-- The sink of the `a* b*` DFA is absorbing. -/
theorem foldl_abStep_none (w : List Bool) : w.foldl abStep none = none := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

/-- From the state "reading `b`s" the DFA survives exactly on `b*`. -/
theorem ab_true_iff (w : List Bool) :
    w.foldl abStep (some true) ≠ none ↔ ∃ j, w = List.replicate j true := by
  induction w with
  | nil => exact ⟨fun _ => ⟨0, rfl⟩, fun _ h => absurd h (by simp)⟩
  | cons a w ih =>
    cases a with
    | false =>
      have h : (false :: w).foldl abStep (some true) = none := foldl_abStep_none w
      rw [h]
      constructor
      · intro hne
        exact absurd rfl hne
      · rintro ⟨j, hj⟩
        cases j with
        | zero => exact absurd hj (by simp)
        | succ j => exact absurd (List.cons.inj hj).1 (by simp)
    | true =>
      have h : (true :: w).foldl abStep (some true) = w.foldl abStep (some true) := rfl
      rw [h, ih]
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨j + 1, rfl⟩
      · rintro ⟨j, hj⟩
        cases j with
        | zero => exact absurd hj (by simp)
        | succ j => exact ⟨j, (List.cons.inj hj).2⟩

/-- From the start state the DFA survives exactly on `a* b*`. -/
theorem ab_false_iff (w : List Bool) :
    w.foldl abStep (some false) ≠ none ↔
      ∃ i j, w = List.replicate i false ++ List.replicate j true := by
  induction w with
  | nil => exact ⟨fun _ => ⟨0, 0, rfl⟩, fun _ h => absurd h (by simp)⟩
  | cons a w ih =>
    cases a with
    | false =>
      have h : (false :: w).foldl abStep (some false) = w.foldl abStep (some false) := rfl
      rw [h, ih]
      constructor
      · rintro ⟨i, j, rfl⟩
        exact ⟨i + 1, j, rfl⟩
      · rintro ⟨i, j, hij⟩
        cases i with
        | zero =>
          cases j with
          | zero => exact absurd hij (by simp)
          | succ j => exact absurd (List.cons.inj hij).1 (by simp)
        | succ i => exact ⟨i, j, (List.cons.inj hij).2⟩
    | true =>
      have h : (true :: w).foldl abStep (some false) = w.foldl abStep (some true) := rfl
      rw [h, ab_true_iff]
      constructor
      · rintro ⟨j, rfl⟩
        exact ⟨0, j + 1, rfl⟩
      · rintro ⟨i, j, hij⟩
        cases i with
        | zero =>
          cases j with
          | zero => exact absurd hij (by simp)
          | succ j => exact ⟨j, (List.cons.inj hij).2⟩
        | succ i => exact absurd (List.cons.inj hij).1 (by simp)

/-- Symbol weights for `{aˡ bˡ}`: `a` weighs `2`, `b` weighs `0`. -/
def abWeight : Bool → Fin 3 := fun x => if x = false then 2 else 0

/-- The weighted length for `abWeight` is twice the number of `a`s. -/
theorem wsum_abWeight (w : List Bool) : wsum abWeight w = 2 * w.count false := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    have h : wsum abWeight (a :: w) = (abWeight a).val + wsum abWeight w := by
      simp [wsum]
    rw [h, ih, List.count_cons]
    cases a with
    | false =>
      show 2 + 2 * List.count false w = 2 * (List.count false w + 1)
      omega
    | true =>
      show 0 + 2 * List.count false w = 2 * (List.count false w + 0)
      omega

/-- `{aˡ bˡ}` is accepted by a deterministic partially blind two-head automaton: the blind head
moves two cells for every `a` and must reach the endmarker exactly. -/
theorem anbn_inDPBFA : InDPBFA 1 anbn := by
  have h := (wlMachine abStep (some false) {s | s ≠ none} 2 abWeight 0).inDPBFA
  have hL : (wlMachine abStep (some false) {s | s ≠ none} 2 abWeight 0).toNPBFA.language =
      anbn := by
    ext w
    rw [NPBFA.mem_language, wl_accepts_iff, wsum_abWeight]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨i, j, rfl⟩ := (ab_false_iff w).mp h1
      have h2' : 0 + 2 * (List.replicate i false ++ List.replicate j true).count false =
          (List.replicate i false ++ List.replicate j true).length := h2
      simp only [List.count_append, List.count_replicate, List.length_append,
        List.length_replicate] at h2'
      have hij : j = i := by
        have e1 : (if (false == false) = true then i else 0) = i := rfl
        have e2 : (if (true == false) = true then j else 0) = 0 := rfl
        rw [e1, e2] at h2'
        omega
      exact ⟨i, by rw [hij]⟩
    · rintro ⟨l, rfl⟩
      refine ⟨(ab_false_iff _).mpr ⟨l, l, rfl⟩, ?_⟩
      show 0 + 2 * (List.replicate l false ++ List.replicate l true).count false =
        (List.replicate l false ++ List.replicate l true).length
      simp only [List.count_append, List.count_replicate, List.length_append,
        List.length_replicate]
      have e1 : (if (false == false) = true then l else 0) = l := rfl
      have e2 : (if (true == false) = true then l else 0) = 0 := rfl
      rw [e1, e2]
      omega
  rw [hL, Fintype.card_unit] at h
  exact h

/-! ### Moving a block inside a word -/

/-- Left of the moved block, `X Y A A Z` and `X A Y A Z` agree. -/
theorem getElem?_move_left {α : Type} (X Y A Z : List α) {x : ℕ} (hx : x < X.length) :
    (X ++ Y ++ A ++ A ++ Z)[x]? = (X ++ A ++ Y ++ A ++ Z)[x]? := by
  simp only [List.append_assoc]
  rw [List.getElem?_append_left hx, List.getElem?_append_left hx]

/-- Between the two positions of the moved block, `X Y A A Z` is `X A Y A Z` shifted by `|A|`. -/
theorem getElem?_move_mid {α : Type} (X Y A Z : List α) {x : ℕ} (h1 : X.length ≤ x)
    (h2 : x < X.length + Y.length + A.length) :
    (X ++ Y ++ A ++ A ++ Z)[x]? = (X ++ A ++ Y ++ A ++ Z)[x + A.length]? := by
  have e1 : X ++ Y ++ A ++ A ++ Z = X ++ ((Y ++ A) ++ (A ++ Z)) := by
    simp only [List.append_assoc]
  have e2 : X ++ A ++ Y ++ A ++ Z = (X ++ A) ++ ((Y ++ A) ++ Z) := by
    simp only [List.append_assoc]
  have hl : (X ++ ((Y ++ A) ++ (A ++ Z)))[x]? = (Y ++ A)[x - X.length]? := by
    rw [List.getElem?_append_right h1, List.getElem?_append_left (by
      rw [List.length_append]
      omega)]
  have hr : ((X ++ A) ++ ((Y ++ A) ++ Z))[x + A.length]? = (Y ++ A)[x - X.length]? := by
    have h3 : (X ++ A).length ≤ x + A.length := by
      rw [List.length_append]
      omega
    have h4 : x + A.length - (X ++ A).length = x - X.length := by
      rw [List.length_append]
      omega
    rw [List.getElem?_append_right h3, h4, List.getElem?_append_left (by
      rw [List.length_append]
      omega)]
  rw [e1, e2, hl, hr]

/-- Right of the moved block, `X Y A A Z` and `X A Y A Z` agree. -/
theorem getElem?_move_right {α : Type} (X Y A Z : List α) {x : ℕ}
    (h : X.length + Y.length + A.length ≤ x) :
    (X ++ Y ++ A ++ A ++ Z)[x]? = (X ++ A ++ Y ++ A ++ Z)[x]? := by
  have e1 : X ++ Y ++ A ++ A ++ Z = (X ++ Y ++ A) ++ (A ++ Z) := by
    simp only [List.append_assoc]
  have e2 : X ++ A ++ Y ++ A ++ Z = (X ++ A ++ Y) ++ (A ++ Z) := by
    simp only [List.append_assoc]
  have h3 : (X ++ Y ++ A).length ≤ x := by
    simp only [List.length_append]
    omega
  have h4 : (X ++ A ++ Y).length ≤ x := by
    simp only [List.length_append]
    omega
  have h5 : x - (X ++ Y ++ A).length = x - (X ++ A ++ Y).length := by
    simp only [List.length_append]
    omega
  rw [e1, e2, List.getElem?_append_right h3, List.getElem?_append_right h4, h5]

/-! ### Shifted replay of computation segments -/

/-- The configuration `c` with the read head shifted left by `e` cells and blind head `i`
shifted left by `δ i` cells. -/
def shiftCfg {Q ι : Type} (e : ℕ) (δ : ι → ℕ) (c : Cfg Q ι) : Cfg Q ι :=
  ⟨c.state, c.read - e, fun i => c.blind i - δ i⟩

/-- Shifting by nothing changes nothing. -/
theorem shiftCfg_zero {Q ι : Type} (c : Cfg Q ι) : shiftCfg 0 (fun _ => 0) c = c := rfl

/-- **Shifted step.** A step on `w` can be replayed on an equally long `w'` with all heads
shifted left, provided the read head sees the same symbol and every blind head with a nonzero
shift is not scanning the endmarker. -/
theorem step_shift {Q ι α : Type} {M : NPBFA Q ι α} {w w' : List α}
    (hlen : w'.length = w.length) {c d : Cfg Q ι} (h : M.Step w c d) (e : ℕ) (δ : ι → ℕ)
    (hr : e ≤ c.read) (hb : ∀ i, δ i ≤ c.blind i) (hsym : w'[c.read - e]? = w[c.read]?)
    (hflag : ∀ i, δ i = 0 ∨ c.blind i < w.length) :
    M.Step w' (shiftCfg e δ c) (shiftCfg e δ d) := by
  obtain ⟨x, hx, rfl⟩ := h
  have hfl : (shiftCfg e δ c).atEnd w'.length = c.atEnd w.length := by
    funext i
    show decide (w'.length ≤ c.blind i - δ i) = decide (w.length ≤ c.blind i)
    rw [hlen]
    rcases hflag i with h0 | hlt
    · rw [h0, Nat.sub_zero]
    · rw [decide_eq_false (by omega), decide_eq_false (by omega)]
  refine ⟨x, ?_, ?_⟩
  · show x ∈ M.step c.state w'[c.read - e]? ((shiftCfg e δ c).atEnd w'.length)
    rw [hsym, hfl]
    exact hx
  · rw [hlen]
    refine Cfg.ext rfl ?_ (funext fun i => ?_)
    · show advance w.length c.read x.2.1 - e = advance w.length (c.read - e) x.2.1
      cases x.2.1 with
      | false => rw [advance_false, advance_false]
      | true =>
        by_cases hlt : c.read < w.length
        · rw [advance_true_lt hlt, advance_true_lt (by omega)]
          omega
        · have hnone : w[c.read]? = none :=
            List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hlt)
          rw [hnone] at hsym
          have hge : w'.length ≤ c.read - e := List.getElem?_eq_none_iff.mp hsym
          rw [advance_of_le (Nat.le_of_not_lt hlt), advance_of_le (hlen ▸ hge)]
    · show advance w.length (c.blind i) (x.2.2 i) - δ i =
        advance w.length (c.blind i - δ i) (x.2.2 i)
      cases x.2.2 i with
      | false => rw [advance_false, advance_false]
      | true =>
        rcases hflag i with h0 | hlt
        · rw [h0, Nat.sub_zero, Nat.sub_zero]
        · have hbi := hb i
          rw [advance_true_lt hlt, advance_true_lt (by omega)]
          omega

/-- A sequence of consecutive steps is a computation. -/
theorem seq_reaches {Q ι α : Type} {M : NPBFA Q ι α} {w : List α} (c : ℕ → Cfg Q ι) (s t : ℕ)
    (hst : s ≤ t) (hstep : ∀ u, s ≤ u → u < t → M.Step w (c u) (c (u + 1))) :
    M.Reaches w (c s) (c t) := by
  induction t, hst using Nat.le_induction with
  | base => exact .refl
  | succ t hst ih =>
    exact Relation.ReflTransGen.tail (ih fun u h1 h2 => hstep u h1 (Nat.lt_succ_of_lt h2))
      (hstep t hst (Nat.lt_succ_self t))

/-- **Shifted segment.** A segment `c s, …, c t` of a computation on `w` can be replayed on `w'`
with all heads shifted left, under the hypotheses of `step_shift` at every time of the segment. -/
theorem reaches_shift_segment {Q ι α : Type} {M : NPBFA Q ι α} {w w' : List α}
    (hlen : w'.length = w.length) (c : ℕ → Cfg Q ι) (e : ℕ) (δ : ι → ℕ) (s t : ℕ) (hst : s ≤ t)
    (hstep : ∀ u, s ≤ u → u < t → M.Step w (c u) (c (u + 1)))
    (hr : e ≤ (c s).read) (hb : ∀ i, δ i ≤ (c s).blind i)
    (hsym : ∀ u, s ≤ u → u < t → w'[(c u).read - e]? = w[(c u).read]?)
    (hflag : ∀ u, s ≤ u → u < t → ∀ i, δ i = 0 ∨ (c u).blind i < w.length) :
    M.Reaches w' (shiftCfg e δ (c s)) (shiftCfg e δ (c t)) := by
  induction t, hst using Nat.le_induction with
  | base => exact .refl
  | succ t hst ih =>
    have ih' := ih (fun u h1 h2 => hstep u h1 (Nat.lt_succ_of_lt h2))
      (fun u h1 h2 => hsym u h1 (Nat.lt_succ_of_lt h2))
      (fun u h1 h2 => hflag u h1 (Nat.lt_succ_of_lt h2))
    have hmono : M.Reaches w (c s) (c t) :=
      seq_reaches c s t hst fun u h1 h2 => hstep u h1 (Nat.lt_succ_of_lt h2)
    exact Relation.ReflTransGen.tail ih' (step_shift hlen (hstep t hst (Nat.lt_succ_self t)) e δ
      (hr.trans hmono.read_le) (fun i => (hb i).trans (hmono.blind_le i))
      (hsym t hst (Nat.lt_succ_self t)) (hflag t hst (Nat.lt_succ_self t)))

/-- **Loop swap.** Let an accepting computation `c 0, …, c T` on `X A Y A Z` have two loops: the
read head enters `A` (first copy) at time `t₁` and leaves it at `t₂` in the same state, and it
enters the second copy at `t₃` and leaves it at `t₄` in the same state, both loops moving every
blind head by the same amount `δ i`, where every blind head with `δ i ≠ 0` stays off the endmarker
between `t₂` and `t₄`. Then deleting the first loop and repeating the second one yields an
accepting computation on `X Y A A Z`. -/
theorem accepts_loop_swap {Q ι α : Type} (M : NPBFA Q ι α) (X Y A Z : List α)
    (c : ℕ → Cfg Q ι) (T t₁ t₂ t₃ t₄ : ℕ) (h0 : c 0 = M.init)
    (hstep : ∀ u < T, M.Step (X ++ A ++ Y ++ A ++ Z) (c u) (c (u + 1)))
    (hfin : M.Final (X ++ A ++ Y ++ A ++ Z) (c T))
    (h12 : t₁ ≤ t₂) (h23 : t₂ ≤ t₃) (h34 : t₃ ≤ t₄) (h4T : t₄ ≤ T)
    (hr1 : (c t₁).read = X.length) (hfirst1 : ∀ u < t₁, (c u).read < X.length)
    (hr2 : (c t₂).read = X.length + A.length) (hs12 : (c t₂).state = (c t₁).state)
    (hr3 : (c t₃).read = X.length + A.length + Y.length)
    (hr4 : (c t₄).read = X.length + A.length + Y.length + A.length)
    (hfirst4 : ∀ u < t₄, (c u).read < X.length + A.length + Y.length + A.length)
    (hs34 : (c t₄).state = (c t₃).state) (δ : ι → ℕ)
    (hδ12 : ∀ i, (c t₂).blind i = (c t₁).blind i + δ i)
    (hδ34 : ∀ i, (c t₄).blind i = (c t₃).blind i + δ i)
    (hflag : ∀ i, δ i = 0 ∨
      ∀ u, t₂ ≤ u → u < t₄ → (c u).blind i < (X ++ A ++ Y ++ A ++ Z).length) :
    M.Accepts (X ++ Y ++ A ++ A ++ Z) := by
  have hlen : (X ++ Y ++ A ++ A ++ Z).length = (X ++ A ++ Y ++ A ++ Z).length := by
    simp only [List.length_append]
    omega
  have hmono : ∀ s t, s ≤ t → t ≤ T → M.Reaches (X ++ A ++ Y ++ A ++ Z) (c s) (c t) :=
    fun s t hst htT => seq_reaches c s t hst fun u _ hu => hstep u (by omega)
  -- segment 1: the original computation up to `t₁`
  have seg1 : M.Reaches (X ++ Y ++ A ++ A ++ Z) (c 0) (c t₁) := by
    have h := reaches_shift_segment hlen c 0 (fun _ => 0) 0 t₁ (Nat.zero_le _)
      (fun u _ hu => hstep u (by omega)) (Nat.zero_le _) (fun _ => Nat.zero_le _)
      (fun u _ hu => getElem?_move_left X Y A Z (hfirst1 u hu)) (fun u _ _ i => Or.inl rfl)
    rwa [shiftCfg_zero, shiftCfg_zero] at h
  -- segment 2: the computation from `t₂` to `t₄`, shifted left by the first loop
  have seg2 : M.Reaches (X ++ Y ++ A ++ A ++ Z) (shiftCfg A.length δ (c t₂))
      (shiftCfg A.length δ (c t₄)) := by
    refine reaches_shift_segment hlen c A.length δ t₂ t₄ (h23.trans h34)
      (fun u _ hu => hstep u (by omega)) (by omega) (fun i => by have := hδ12 i; omega) ?_ ?_
    · intro u hu1 hu2
      have hlo := (hmono t₂ u hu1 (by omega)).read_le
      have hhi := hfirst4 u hu2
      have hmid := getElem?_move_mid X Y A Z (x := (c u).read - A.length) (by omega) (by omega)
      rw [hmid]
      congr 1
      omega
    · intro u hu1 hu2 i
      rcases hflag i with h0 | hlt
      · exact Or.inl h0
      · exact Or.inr (hlt u hu1 hu2)
  have e2 : shiftCfg A.length δ (c t₂) = c t₁ := by
    refine Cfg.ext hs12 ?_ (funext fun i => ?_)
    · show (c t₂).read - A.length = (c t₁).read
      omega
    · show (c t₂).blind i - δ i = (c t₁).blind i
      have := hδ12 i
      omega
  have e4 : shiftCfg A.length δ (c t₄) = c t₃ := by
    refine Cfg.ext hs34 ?_ (funext fun i => ?_)
    · show (c t₄).read - A.length = (c t₃).read
      omega
    · show (c t₄).blind i - δ i = (c t₃).blind i
      have := hδ34 i
      omega
  rw [e2, e4] at seg2
  -- segment 3: the original computation from `t₃` on
  have seg3 : M.Reaches (X ++ Y ++ A ++ A ++ Z) (c t₃) (c T) := by
    have h := reaches_shift_segment hlen c 0 (fun _ => 0) t₃ T (h34.trans h4T)
      (fun u _ hu => hstep u hu) (Nat.zero_le _) (fun _ => Nat.zero_le _)
      (fun u hu1 hu2 => getElem?_move_right X Y A Z (by
        have := (hmono t₃ u hu1 (by omega)).read_le
        show X.length + Y.length + A.length ≤ (c u).read - 0
        omega)) (fun u _ _ i => Or.inl rfl)
    rwa [shiftCfg_zero, shiftCfg_zero] at h
  refine ⟨c T, ?_, hfin.congr hlen⟩
  rw [← h0]
  exact Relation.ReflTransGen.trans seg1 (Relation.ReflTransGen.trans seg2 seg3)

/-! ### Words `(aᵐ bᵐ)ᴺ` and membership in `{aˡ bˡ}*` -/

/-- **Balance criterion.** If `w ∈ {aˡ bˡ}*` is cut as `w = X Y` where `X` is empty or ends with
`b` and `Y` is empty or starts with `a`, then `X` contains as many `a`s as `b`s. -/
theorem kstar_anbn_balanced {w : List Bool} (hw : w ∈ KStar.kstar anbn) :
    ∀ X Y : List Bool, w = X ++ Y → (∀ z, X.getLast? = some z → z = true) →
      (∀ z, Y.head? = some z → z = false) → X.count false = X.count true := by
  obtain ⟨S, rfl, hS⟩ := Language.mem_kstar.mp hw
  clear hw
  induction S with
  | nil =>
    intro X Y hXY _ _
    have hX : X = [] := (List.append_eq_nil_iff.mp hXY.symm).1
    rw [hX]
    rfl
  | cons s S ih =>
    intro X Y hXY hX hY
    obtain ⟨l, rfl⟩ := hS s List.mem_cons_self
    have ih' := ih fun y hy => hS y (List.mem_cons_of_mem _ hy)
    have hcount : (List.replicate l false ++ List.replicate l true).count false =
        (List.replicate l false ++ List.replicate l true).count true := by
      simp only [List.count_append, List.count_replicate]
      have e1 : (if (false == false) = true then l else 0) = l := rfl
      have e2 : (if (true == false) = true then l else 0) = 0 := rfl
      have e3 : (if (false == true) = true then l else 0) = 0 := rfl
      have e4 : (if (true == true) = true then l else 0) = l := rfl
      rw [e1, e2, e3, e4]
      omega
    rw [List.flatten_cons] at hXY
    rcases List.append_eq_append_iff.mp hXY with ⟨a', hXa, hSa⟩ | ⟨c', hsc, hYc⟩
    · -- `X` extends beyond the first factor
      have hbal := ih' a' Y hSa (fun z hz => hX z (by
        rw [hXa, List.getLast?_append, hz]
        rfl)) hY
      have e1 : (List.replicate l false ++ List.replicate l true ++ a').count false =
          (List.replicate l false ++ List.replicate l true).count false + a'.count false :=
        List.count_append
      have e2 : (List.replicate l false ++ List.replicate l true ++ a').count true =
          (List.replicate l false ++ List.replicate l true).count true + a'.count true :=
        List.count_append
      rw [hXa, e1, e2, hcount, hbal]
    · -- `X` is a prefix of the first factor `aˡ bˡ`
      rcases List.append_eq_append_iff.mp hsc with ⟨a'', hXa, hTa⟩ | ⟨c'', hFc, hc'⟩
      · -- `X` contains all the `a`s
        cases c' with
        | nil =>
          rw [List.append_nil] at hTa
          rw [hXa, ← hTa]
          exact hcount
        | cons z c' =>
          have hz : z ∈ List.replicate l true := by
            rw [hTa]
            exact List.mem_append_right _ List.mem_cons_self
          have hzt : z = true := List.eq_of_mem_replicate hz
          have hzf : z = false := hY z (by rw [hYc]; rfl)
          rw [hzt] at hzf
          exact absurd hzf (by simp)
      · -- `X` consists of `a`s only
        cases hlast : X.getLast? with
        | none =>
          rw [List.getLast?_eq_none_iff.mp hlast]
          rfl
        | some z =>
          have hzX : z ∈ X := List.mem_of_getLast? hlast
          have hz : z ∈ List.replicate l false := by
            rw [hFc]
            exact List.mem_append_left _ hzX
          have hzf : z = false := List.eq_of_mem_replicate hz
          have hzt : z = true := hX z hlast
          rw [hzf] at hzt
          exact absurd hzt (by simp)

/-- The unit word `aᵐ bᵐ`. -/
def abUnit (m : ℕ) : List Bool := List.replicate m false ++ List.replicate m true

/-- The word `(aᵐ bᵐ)ᴺ`. -/
def abPow (m N : ℕ) : List Bool := (List.replicate N (abUnit m)).flatten

/-- `(aᵐ bᵐ)⁰` is empty. -/
theorem abPow_zero (m : ℕ) : abPow m 0 = [] := rfl

/-- `(aᵐ bᵐ)ᴺ⁺¹ = aᵐ bᵐ (aᵐ bᵐ)ᴺ`. -/
theorem abPow_succ (m N : ℕ) : abPow m (N + 1) = abUnit m ++ abPow m N := rfl

/-- Powers add. -/
theorem abPow_add (m N N' : ℕ) : abPow m (N + N') = abPow m N ++ abPow m N' := by
  induction N with
  | zero => rw [Nat.zero_add, abPow_zero, List.nil_append]
  | succ N ih => rw [Nat.succ_add, abPow_succ, abPow_succ, ih, List.append_assoc]

/-- `(aᵐ bᵐ)¹ = aᵐ bᵐ`. -/
theorem abPow_one (m : ℕ) : abPow m 1 = abUnit m := by
  rw [abPow_succ, abPow_zero, List.append_nil]

/-- The word `(aᵐ bᵐ)ᴺ` has length `2mN`. -/
theorem length_abPow (m N : ℕ) : (abPow m N).length = 2 * m * N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [abPow_succ, List.length_append, ih, abUnit, List.length_append, List.length_replicate,
      List.length_replicate]
    ring

/-- Each letter occurs `mN` times in `(aᵐ bᵐ)ᴺ`. -/
theorem count_abPow (m N : ℕ) (x : Bool) : (abPow m N).count x = m * N := by
  induction N with
  | zero => rfl
  | succ N ih =>
    rw [abPow_succ, List.count_append, ih, abUnit, List.count_append, List.count_replicate,
      List.count_replicate]
    cases x with
    | false =>
      show m + 0 + m * N = m * (N + 1)
      ring
    | true =>
      show 0 + m + m * N = m * (N + 1)
      ring

/-- `(aᵐ bᵐ)ᴺ` lies in `{aˡ bˡ}*`. -/
theorem abPow_mem_kstar (m N : ℕ) : abPow m N ∈ KStar.kstar anbn :=
  Language.mem_kstar.mpr ⟨List.replicate N (abUnit m), rfl, fun y hy => by
    rw [List.eq_of_mem_replicate hy]
    exact ⟨m, rfl⟩⟩

/-- Splitting a constant block into three parts. -/
theorem replicate_split {r e m : ℕ} (δ : ℕ) (h : r + δ + e = m) (x : Bool) :
    List.replicate m x = List.replicate r x ++ List.replicate δ x ++ List.replicate e x := by
  subst h
  rw [List.replicate_add, List.replicate_add]

/-- **Decomposition of `(aᵐ bᵐ)ᴺ` around two `a`-blocks of length `δ`** located at offsets `r₁`
and `r₃` inside the `a`-runs of the units number `N₁` and `N₁ + 1 + N₂`. -/
theorem abPow_decomp (m N₁ N₂ N₃ r₁ r₃ δ e₁ e₃ : ℕ) (h1 : r₁ + δ + e₁ = m)
    (h3 : r₃ + δ + e₃ = m) :
    abPow m (N₁ + 1 + N₂ + 1 + N₃) =
      (abPow m N₁ ++ List.replicate r₁ false) ++ List.replicate δ false ++
        (List.replicate e₁ false ++ List.replicate m true ++ abPow m N₂ ++
          List.replicate r₃ false) ++ List.replicate δ false ++
        (List.replicate e₃ false ++ List.replicate m true ++ abPow m N₃) := by
  have key : ∀ U₁ U₃ : List Bool,
      U₁ = List.replicate r₁ false ++ List.replicate δ false ++ List.replicate e₁ false ++
        List.replicate m true →
      U₃ = List.replicate r₃ false ++ List.replicate δ false ++ List.replicate e₃ false ++
        List.replicate m true →
      abPow m N₁ ++ U₁ ++ abPow m N₂ ++ U₃ ++ abPow m N₃ =
        (abPow m N₁ ++ List.replicate r₁ false) ++ List.replicate δ false ++
          (List.replicate e₁ false ++ List.replicate m true ++ abPow m N₂ ++
            List.replicate r₃ false) ++ List.replicate δ false ++
          (List.replicate e₃ false ++ List.replicate m true ++ abPow m N₃) := by
    rintro _ _ rfl rfl
    simp only [List.append_assoc]
  rw [abPow_add, abPow_add, abPow_add, abPow_add, abPow_one]
  exact key _ _ (by rw [abUnit, replicate_split δ h1 false])
    (by rw [abUnit, replicate_split δ h3 false])

/-- A nonempty constant block at the end determines the last symbol. -/
theorem getLast?_append_replicate {m : ℕ} (hm : 0 < m) (l : List Bool) (x : Bool) :
    (l ++ List.replicate m x).getLast? = some x := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [List.replicate_succ', ← List.append_assoc, List.getLast?_concat]

/-- A nonempty constant block at the start determines the first symbol. -/
theorem head?_replicate_append {m : ℕ} (hm : 0 < m) (l : List Bool) (x : Bool) :
    (List.replicate m x ++ l).head? = some x := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rfl

/-- **The swapped word is not in `{aˡ bˡ}*`.** Moving `δ ≥ 1` letters `a` from one `a`-run of
`(aᵐ bᵐ)ᴺ` to a later one unbalances the first affected block `a^{m-δ} bᵐ`. -/
theorem abSwap_not_mem (m N₁ N₂ N₃ r₁ r₃ δ e₁ e₃ : ℕ) (hm : 0 < m) (hδ : 0 < δ)
    (h1 : r₁ + δ + e₁ = m) :
    (abPow m N₁ ++ List.replicate r₁ false) ++
        (List.replicate e₁ false ++ List.replicate m true ++ abPow m N₂ ++
          List.replicate r₃ false) ++ List.replicate δ false ++ List.replicate δ false ++
        (List.replicate e₃ false ++ List.replicate m true ++ abPow m N₃) ∉
      KStar.kstar anbn := by
  intro hmem
  have hsplit : (abPow m N₁ ++ List.replicate r₁ false) ++
        (List.replicate e₁ false ++ List.replicate m true ++ abPow m N₂ ++
          List.replicate r₃ false) ++ List.replicate δ false ++ List.replicate δ false ++
        (List.replicate e₃ false ++ List.replicate m true ++ abPow m N₃) =
      (abPow m N₁ ++ List.replicate r₁ false ++ List.replicate e₁ false ++
        List.replicate m true) ++
      (abPow m N₂ ++ (List.replicate r₃ false ++ List.replicate δ false ++
        (List.replicate δ false ++ (List.replicate e₃ false ++ List.replicate m true ++
          abPow m N₃)))) := by
    simp only [List.append_assoc]
  have hbal := kstar_anbn_balanced hmem _ _ hsplit
    (fun z hz => by
      rw [getLast?_append_replicate hm] at hz
      exact (Option.some.inj hz).symm)
    (fun z hz => by
      cases N₂ with
      | zero =>
        rw [abPow_zero, List.nil_append] at hz
        cases r₃ with
        | zero =>
          rw [List.replicate_zero, List.nil_append, head?_replicate_append hδ] at hz
          exact (Option.some.inj hz).symm
        | succ r₃ =>
          rw [List.append_assoc, head?_replicate_append (Nat.succ_pos r₃)] at hz
          exact (Option.some.inj hz).symm
      | succ N₂ =>
        rw [abPow_succ, abUnit, List.append_assoc, List.append_assoc,
          head?_replicate_append hm] at hz
        exact (Option.some.inj hz).symm)
  simp only [List.count_append, count_abPow, List.count_replicate] at hbal
  have e1 : ∀ n : ℕ, (if (false == false) = true then n else 0) = n := fun _ => rfl
  have e2 : ∀ n : ℕ, (if (true == false) = true then n else 0) = 0 := fun _ => rfl
  have e3 : ∀ n : ℕ, (if (false == true) = true then n else 0) = 0 := fun _ => rfl
  have e4 : ∀ n : ℕ, (if (true == true) = true then n else 0) = n := fun _ => rfl
  simp only [e1, e2, e3, e4] at hbal
  omega

/-! ### Analysis of an accepting computation -/

/-- Every computation is a finite sequence of consecutive steps. -/
theorem exists_seq_of_reaches {Q ι α : Type} {M : NPBFA Q ι α} {w : List α} {a b : Cfg Q ι}
    (h : M.Reaches w a b) :
    ∃ (T : ℕ) (c : ℕ → Cfg Q ι), c 0 = a ∧ c T = b ∧ ∀ u < T, M.Step w (c u) (c (u + 1)) := by
  induction h with
  | refl => exact ⟨0, fun _ => a, rfl, rfl, fun u hu => absurd hu (Nat.not_lt_zero u)⟩
  | @tail b' b _ hs ih =>
    obtain ⟨T, c, h0, hT, hstep⟩ := ih
    refine ⟨T + 1, fun u => if u ≤ T then c u else b, ?_, ?_, ?_⟩
    · show (if 0 ≤ T then c 0 else b) = a
      rw [ite_eq_left (Nat.zero_le T), h0]
    · show (if T + 1 ≤ T then c (T + 1) else b) = b
      rw [ite_eq_right (by omega)]
    · intro u hu
      show M.Step w (if u ≤ T then c u else b) (if u + 1 ≤ T then c (u + 1) else b)
      by_cases huT : u < T
      · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
        exact hstep u huT
      · have huT' : u = T := by omega
        subst huT'
        rw [ite_eq_left (Nat.le_refl u), ite_eq_right (by omega), hT]
        exact hs

/-- **Entering times.** In a sequence of steps whose read head travels from the left end to the
endmarker there is a monotone family of times `E x ≤ T` such that, for every position
`x ≤ |w|`, `E x` is the first time the read head scans position `x`. -/
theorem exists_entering {Q ι α : Type} {M : NPBFA Q ι α} {w : List α} (c : ℕ → Cfg Q ι)
    (T : ℕ) (h0 : (c 0).read = 0) (hstep : ∀ u < T, M.Step w (c u) (c (u + 1)))
    (hT : w.length ≤ (c T).read) :
    ∃ E : ℕ → ℕ, (∀ x, E x ≤ T) ∧ (∀ x x', x ≤ x' → E x ≤ E x') ∧
      ∀ x ≤ w.length, (c (E x)).read = x ∧ ∀ u < E x, (c u).read < x := by
  classical
  have hpt : ∀ y, y ≤ w.length → ∃ t ≤ T, (c t).read = y ∧ ∀ u < t, (c u).read < y := by
    intro y hy
    have hex : ∃ t, y ≤ (c t).read := ⟨T, hy.trans hT⟩
    have hle : Nat.find hex ≤ T := Nat.find_min' hex (hy.trans hT)
    refine ⟨Nat.find hex, hle, ?_, fun u hu => Nat.lt_of_not_le (Nat.find_min hex hu)⟩
    have hge := Nat.find_spec hex
    rcases Nat.eq_zero_or_pos (Nat.find hex) with hz | hpos
    · rw [hz] at hge ⊢
      omega
    · have hprev := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
      have hs := (hstep (Nat.find hex - 1) (by omega)).read_le_succ
      rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega] at hs
      omega
  choose E hE1 hE2 hE3 using fun x => hpt (min x w.length) (Nat.min_le_right _ _)
  refine ⟨E, hE1, ?_, ?_⟩
  · intro x x' hxx'
    by_contra hlt
    have h1 := hE3 x (E x') (Nat.lt_of_not_le hlt)
    rw [hE2 x'] at h1
    omega
  · intro x hx
    have h2 := hE2 x
    have h3 := hE3 x
    rw [Nat.min_eq_left hx] at h2 h3
    exact ⟨h2, h3⟩

/-- **Quiet block.** With `b` monotone events (one per blind head: "has reached the endmarker")
and `b + 1` consecutive time blocks, some block contains no event change: each event either holds
throughout the block or fails throughout the block. -/
theorem exists_quiet_block {ι : Type} [Fintype ι] (b : ℕ) (hb : Fintype.card ι = b)
    (P : ι → ℕ → Prop) (T : ℕ) (hmono : ∀ i u u', u ≤ u' → u' ≤ T → P i u → P i u')
    (e : ℕ → ℕ) (he : ∀ j j', j ≤ j' → e j ≤ e j') (heT : e (b + 1) ≤ T) :
    ∃ j < b + 1, ∀ i, (∀ u, e j ≤ u → u < e (j + 1) → P i u) ∨
      (∀ u, e j ≤ u → u < e (j + 1) → ¬ P i u) := by
  by_contra hcon
  have hbad : ∀ j : Fin (b + 1), ∃ i, ∃ u u', e j.val ≤ u ∧ u < u' ∧ u' < e (j.val + 1) ∧
      ¬ P i u ∧ P i u' := by
    intro j
    by_contra hj
    refine hcon ⟨j.val, j.isLt, fun i => ?_⟩
    by_contra hi
    have hi1 : ∃ u, e j.val ≤ u ∧ u < e (j.val + 1) ∧ ¬ P i u := by
      by_contra h1
      exact hi (Or.inl fun u hu1 hu2 => not_not.mp fun hP => h1 ⟨u, hu1, hu2, hP⟩)
    have hi2 : ∃ u, e j.val ≤ u ∧ u < e (j.val + 1) ∧ P i u := by
      by_contra h2
      exact hi (Or.inr fun u hu1 hu2 hP => h2 ⟨u, hu1, hu2, hP⟩)
    obtain ⟨u, hu1, hu2, hPu⟩ := hi1
    obtain ⟨u', hu1', hu2', hPu'⟩ := hi2
    have hT' : e (j.val + 1) ≤ T := (he _ _ (by have := j.isLt; omega)).trans heT
    have hlt : u < u' := by
      by_contra hge
      exact hPu (hmono i u' u (Nat.le_of_not_lt hge) (by omega) hPu')
    exact hj ⟨i, u, u', hu1, hlt, hu2', hPu, hPu'⟩
  choose f u u' h1 h2 h3 h4 h5 using hbad
  have hinj : Function.Injective f := by
    intro j j' hjj'
    by_contra hne
    have key : ∀ a c : Fin (b + 1), a.val < c.val → f a = f c → False := by
      intro a c hac hfac
      have hT' : e (c.val + 1) ≤ T := (he _ _ (by have := c.isLt; omega)).trans heT
      have hle : e (a.val + 1) ≤ e c.val := he _ _ hac
      have hP : P (f c) (u c) := by
        rw [← hfac]
        exact hmono (f a) (u' a) (u c) (by have := h3 a; have := h1 c; omega)
          (by have := h2 c; have := h3 c; omega) (h5 a)
      exact h4 c hP
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact key j j' hlt hjj'
    · exact key j' j hgt hjj'.symm
  have hcard := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin, hb] at hcard
  omega

/-- Telescoping bound: the total increase of a monotone function over disjoint consecutive
intervals `[lo s, hi s]` is at most its value at the end. -/
theorem sum_gaps_le (g lo hi : ℕ → ℕ) (hg : ∀ x y, x ≤ y → g x ≤ g y) (h1 : ∀ s, lo s ≤ hi s)
    (h2 : ∀ s, hi s ≤ lo (s + 1)) (d : ℕ) :
    ∑ s ∈ Finset.range d, (g (hi s) - g (lo s)) + g (lo 0) ≤ g (lo d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ]
    have ha := hg _ _ (h1 d)
    have hb := hg _ _ (h2 d)
    omega

/-- Markov-type union bound: if every row of `f` sums to at most `n` over `s < d`, then at most
`|ι| n / (B + 1)` indices `s` have some entry `f i s > B`. -/
theorem card_bad_mul_le {ι : Type} [Fintype ι] (f : ι → ℕ → ℕ) (d n B : ℕ)
    (hsum : ∀ i, ∑ s ∈ Finset.range d, f i s ≤ n) :
    ((Finset.range d).filter fun s => ∃ i, B < f i s).card * (B + 1) ≤ Fintype.card ι * n := by
  classical
  have hsub : ((Finset.range d).filter fun s => ∃ i, B < f i s) ⊆
      Finset.univ.biUnion fun i => (Finset.range d).filter fun s => B < f i s := by
    intro s hs
    obtain ⟨hs1, i, hi⟩ := Finset.mem_filter.mp hs
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨hs1, hi⟩⟩
  have hrow : ∀ i, ((Finset.range d).filter fun s => B < f i s).card * (B + 1) ≤ n := by
    intro i
    calc ((Finset.range d).filter fun s => B < f i s).card * (B + 1)
        = ∑ _s ∈ (Finset.range d).filter (fun s => B < f i s), (B + 1) := by
          rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ s ∈ (Finset.range d).filter (fun s => B < f i s), f i s :=
          Finset.sum_le_sum fun s hs => (Finset.mem_filter.mp hs).2
      _ ≤ ∑ s ∈ Finset.range d, f i s :=
          Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
      _ ≤ n := hsum i
  calc ((Finset.range d).filter fun s => ∃ i, B < f i s).card * (B + 1)
      ≤ (Finset.univ.biUnion fun i => (Finset.range d).filter fun s => B < f i s).card *
          (B + 1) := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (∑ i : ι, ((Finset.range d).filter fun s => B < f i s).card) * (B + 1) :=
        Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = ∑ i : ι, ((Finset.range d).filter fun s => B < f i s).card * (B + 1) :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ _i : ι, n := Finset.sum_le_sum fun i _ => hrow i
    _ = Fintype.card ι * n := by simp

/-- **Theorem 7, lower bound (core).** No nondeterministic partially blind multihead automaton
accepts `{aˡ bˡ}*`. With `m = |Q| + 1`, `B = 2 (k - 1) (2 k m + 1)` and `d = 2 m (B + 1)^(k - 1)`
the input `((aᵐ bᵐ)^d)^k` is accepted; one of its `k` blocks is traversed while no blind head
enters the endmarker; at least half of the `d` units of that block move every blind head by at
most `B` cells; two of those contain state-repeating loops inside their `a`-runs with identical
head displacements; swapping the loops (`accepts_loop_swap`) produces an accepted word outside
`{aˡ bˡ}*`. -/
theorem kstar_anbn_not_accepted {Q ι : Type} [Fintype Q] [Fintype ι] (B : NPBFA Q ι Bool)
    (hL : B.language = KStar.kstar anbn) : False := by
  classical
  obtain ⟨b, hb⟩ : ∃ b, b = Fintype.card ι := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = Fintype.card Q + 1 := ⟨_, rfl⟩
  obtain ⟨Bd, hBd⟩ : ∃ Bd, Bd = 2 * b * (2 * (b + 1) * m + 1) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = 2 * m * (Bd + 1) ^ b := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = d * (b + 1) := ⟨_, rfl⟩
  obtain ⟨W, hW⟩ : ∃ W, W = abPow m N := ⟨_, rfl⟩
  have hmpos : 0 < m := by omega
  have hWlen : W.length = 2 * m * N := by rw [hW, length_abPow]
  have hacc : B.Accepts W := by
    rw [← NPBFA.mem_language, hL, hW]
    exact abPow_mem_kstar m N
  obtain ⟨cT, hreach, hfinal⟩ := hacc
  obtain ⟨T, c, hc0, hcT, hstep⟩ := exists_seq_of_reaches hreach
  subst hcT
  have hmono : ∀ s t, s ≤ t → t ≤ T → B.Reaches W (c s) (c t) := fun s t hst htT =>
    seq_reaches c s t hst fun u _ hu => hstep u (by omega)
  have hwithin : ∀ u ≤ T, (c u).Within W.length := by
    intro u hu
    have hr := hmono 0 u (Nat.zero_le u) hu
    rw [hc0] at hr
    exact hr.within (B.init_within _)
  obtain ⟨E, hET, hEmono, hE⟩ := exists_entering c T (by rw [hc0]; rfl) hstep hfinal.2.1
  have hbl : ∀ i p p', p ≤ p' → (c (E p)).blind i ≤ (c (E p')).blind i := fun i p p' h =>
    (hmono _ _ (hEmono _ _ h) (hET _)).blind_le i
  have hElt : ∀ p p', p < p' → p' ≤ W.length → E p < E p' := by
    intro p p' hpp' hp'
    by_contra hge
    have h1 := (hmono (E p') (E p) (Nat.le_of_not_lt hge) (hET p)).read_le
    rw [(hE p' hp').1, (hE p (by omega)).1] at h1
    omega
  -- a block of `d` units during which no blind head enters the endmarker
  obtain ⟨j, hj, hquiet⟩ := exists_quiet_block b hb.symm
    (fun i u => W.length ≤ (c u).blind i) T
    (fun i u u' huu' hu'T hP => hP.trans ((hmono u u' huu' hu'T).blind_le i))
    (fun j => E (2 * m * (j * d)))
    (fun j j' hjj' => hEmono _ _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hjj'))) (hET _)
  -- a state-repeating loop inside the `a`-run of every unit
  have hloop : ∀ A : ℕ, ∃ r₁ r₂, r₁ < r₂ ∧ r₂ < m ∧
      (c (E (2 * m * A + r₂))).state = (c (E (2 * m * A + r₁))).state := by
    intro A
    obtain ⟨r, r', hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
      (fun r : Fin m => (c (E (2 * m * A + r.val))).state) (by rw [Fintype.card_fin]; omega)
    rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact ⟨r.val, r'.val, hlt, r'.isLt, heq.symm⟩
    · exact ⟨r'.val, r.val, hgt, r.isLt, heq⟩
  choose r₁ r₂ hr12 hr2m hrst using hloop
  -- unit `s` of block `j` lies inside block `j`, which lies inside the word
  have hunit : ∀ s, s < d → 2 * m * (j * d + s) + 2 * m ≤ 2 * m * (j * d + d) ∧
      2 * m * (j * d + d) ≤ W.length := by
    intro s hs
    have h1 := Nat.mul_le_mul_left (2 * m) (show j * d + s + 1 ≤ j * d + d by omega)
    rw [Nat.mul_add, Nat.mul_one] at h1
    have h2 : j * d + d ≤ N := by
      rw [hN]
      calc j * d + d = d * (j + 1) := by ring
        _ ≤ d * (b + 1) := Nat.mul_le_mul_left d (by omega)
    refine ⟨h1, ?_⟩
    rw [hWlen]
    exact Nat.mul_le_mul_left (2 * m) h2
  have hinblk : ∀ s p, s < d → 2 * m * (j * d + s) ≤ p → p < 2 * m * (j * d + s) + 2 * m →
      E (2 * m * (j * d)) ≤ E p ∧ E p < E (2 * m * ((j + 1) * d)) := by
    intro s p hs hp1 hp2
    obtain ⟨h1, h2⟩ := hunit s hs
    refine ⟨hEmono _ _ ((Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans hp1),
      hElt _ _ ?_ ?_⟩
    · rw [Nat.add_mul, Nat.one_mul]
      omega
    · rw [Nat.add_mul, Nat.one_mul]
      exact h2
  -- blind-head travel over the `a`-run of unit `s`
  obtain ⟨trav, htrav⟩ : ∃ trav : ι → ℕ → ℕ, trav = fun i s =>
      (c (E (2 * m * (j * d + s) + m))).blind i - (c (E (2 * m * (j * d + s)))).blind i :=
    ⟨_, rfl⟩
  have hsum : ∀ i, ∑ s ∈ Finset.range d, trav i s ≤ W.length := by
    intro i
    rw [htrav]
    have h := sum_gaps_le (fun x => (c (E x)).blind i) (fun s => 2 * m * (j * d + s))
      (fun s => 2 * m * (j * d + s) + m) (fun x y hxy => hbl i x y hxy)
      (fun s => Nat.le_add_right _ _) (fun s => by
        have h3 : 2 * m * (j * d + (s + 1)) = 2 * m * (j * d + s) + 2 * m := by ring
        omega) d
    exact (Nat.le_of_add_right_le h).trans ((hwithin _ (hET _)).2 i)
  have hbad := card_bad_mul_le trav d W.length Bd hsum
  have hsplit : ((Finset.range d).filter fun s => ∃ i, Bd < trav i s).card +
      ((Finset.range d).filter fun s => ¬ ∃ i, Bd < trav i s).card = d := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.range d)
      (fun s => ∃ i, Bd < trav i s)
    rw [Finset.card_range] at h
    exact h
  -- at most half of the units are bad
  have hhalf : 2 * ((Finset.range d).filter fun s => ∃ i, Bd < trav i s).card ≤ d := by
    obtain ⟨bad, hbadeq⟩ :
        ∃ bad, bad = ((Finset.range d).filter fun s => ∃ i, Bd < trav i s).card := ⟨_, rfl⟩
    rw [← hbadeq] at hbad ⊢
    rw [← hb, hWlen, hN] at hbad
    obtain ⟨K, hK⟩ : ∃ K, K = b * (b + 1) * m := ⟨_, rfl⟩
    have h1 : Bd + 1 = 4 * K + 2 * b + 1 := by
      rw [hBd, hK]
      ring
    have h2 : b * (2 * m * (d * (b + 1))) = 2 * K * d := by
      rw [hK]
      ring
    rw [h1, h2] at hbad
    by_contra hcon
    have hcon' : d + 1 ≤ 2 * bad := by omega
    have h3 := Nat.mul_le_mul_left (2 * K) hcon'
    nlinarith [Nat.zero_le (bad * b), Nat.zero_le K]
  have hGcard : (m - 1) * (Bd + 1) ^ b <
      ((Finset.range d).filter fun s => ¬ ∃ i, Bd < trav i s).card := by
    have hpow : 0 < (Bd + 1) ^ b := pow_pos (Nat.succ_pos Bd) b
    have h1 : d = 2 * (m * (Bd + 1) ^ b) := by
      rw [hd]
      ring
    have h2 : (m - 1) * (Bd + 1) ^ b + (Bd + 1) ^ b = m * (Bd + 1) ^ b := by
      rw [← Nat.succ_mul]
      congr 1
      omega
    omega
  -- the final contradiction for an ordered pair of units with equal loop displacements
  have key : ∀ s s', s < s' → s' < d →
      r₂ (j * d + s) - r₁ (j * d + s) = r₂ (j * d + s') - r₁ (j * d + s') →
      (∀ i, (c (E (2 * m * (j * d + s) + r₂ (j * d + s)))).blind i -
          (c (E (2 * m * (j * d + s) + r₁ (j * d + s)))).blind i =
        (c (E (2 * m * (j * d + s') + r₂ (j * d + s')))).blind i -
          (c (E (2 * m * (j * d + s') + r₁ (j * d + s')))).blind i) → False := by
    intro s s' hss' hs'd hδ0 hδb
    have hsd : s < d := by omega
    have hu1 := hunit s hsd
    have hu2 := hunit s' hs'd
    have hin1 := fun r (hr : r < 2 * m) =>
      hinblk s (2 * m * (j * d + s) + r) hsd (Nat.le_add_right _ _) (by omega)
    have hin2 := fun r (hr : r < 2 * m) =>
      hinblk s' (2 * m * (j * d + s') + r) hs'd (Nat.le_add_right _ _) (by omega)
    have hAA : 2 * m * (j * d + s') =
        2 * m * (j * d + s) + 2 * m + 2 * m * (s' - s - 1) := by
      rw [show j * d + s' = (j * d + s) + 1 + (s' - s - 1) by omega]
      ring
    have hAN : j * d + s' + 1 ≤ N := by
      rw [hN]
      calc j * d + s' + 1 ≤ d * (j + 1) := by
            have : d * (j + 1) = j * d + d := by ring
            omega
        _ ≤ d * (b + 1) := Nat.mul_le_mul_left d (by omega)
    obtain ⟨A₁, hA₁⟩ : ∃ A₁, A₁ = j * d + s := ⟨_, rfl⟩
    obtain ⟨A₂, hA₂⟩ : ∃ A₂, A₂ = j * d + s' := ⟨_, rfl⟩
    rw [← hA₁, ← hA₂] at hδ0 hδb hAA
    rw [← hA₂] at hAN
    rw [← hA₁] at hu1 hin1
    rw [← hA₂] at hu2 hin2
    have h12 := hr12 A₁
    have h2m := hr2m A₁
    have h12' := hr12 A₂
    have h2m' := hr2m A₂
    obtain ⟨δ, hδ⟩ : ∃ δ, δ = r₂ A₁ - r₁ A₁ := ⟨_, rfl⟩
    have hδpos : 0 < δ := by omega
    have hdecomp := abPow_decomp m A₁ (s' - s - 1) (N - A₂ - 1) (r₁ A₁) (r₁ A₂) δ
      (m - r₂ A₁) (m - r₂ A₂) (by omega) (by omega)
    rw [show A₁ + 1 + (s' - s - 1) + 1 + (N - A₂ - 1) = N by omega] at hdecomp
    have hWd := hW.trans hdecomp
    subst hWd
    have hXlen : (abPow m A₁ ++ List.replicate (r₁ A₁) false).length = 2 * m * A₁ + r₁ A₁ := by
      rw [List.length_append, length_abPow, List.length_replicate]
    have hYlen : (List.replicate (m - r₂ A₁) false ++ List.replicate m true ++
        abPow m (s' - s - 1) ++ List.replicate (r₁ A₂) false).length =
        (m - r₂ A₁) + m + 2 * m * (s' - s - 1) + r₁ A₂ := by
      simp only [List.length_append, List.length_replicate, length_abPow]
    have hAlen : (List.replicate δ false).length = δ := List.length_replicate
    have hE1 := hE (2 * m * A₁ + r₁ A₁) (by omega)
    have hE2 := hE (2 * m * A₁ + r₂ A₁) (by omega)
    have hE3 := hE (2 * m * A₂ + r₁ A₂) (by omega)
    have hE4 := hE (2 * m * A₂ + r₂ A₂) (by omega)
    have hacc' := accepts_loop_swap B (abPow m A₁ ++ List.replicate (r₁ A₁) false)
      (List.replicate (m - r₂ A₁) false ++ List.replicate m true ++ abPow m (s' - s - 1) ++
        List.replicate (r₁ A₂) false)
      (List.replicate δ false)
      (List.replicate (m - r₂ A₂) false ++ List.replicate m true ++ abPow m (N - A₂ - 1))
      c T (E (2 * m * A₁ + r₁ A₁)) (E (2 * m * A₁ + r₂ A₁)) (E (2 * m * A₂ + r₁ A₂))
      (E (2 * m * A₂ + r₂ A₂)) hc0 hstep hfinal
      (hEmono _ _ (by omega)) (hEmono _ _ (by omega)) (hEmono _ _ (by omega)) (hET _)
      (by rw [hE1.1, hXlen]) (fun u hu => by rw [hXlen]; exact hE1.2 u hu)
      (by rw [hE2.1, hXlen, hAlen]; omega) (hrst A₁)
      (by rw [hE3.1, hXlen, hAlen, hYlen]; omega)
      (by rw [hE4.1, hXlen, hAlen, hYlen]; omega)
      (fun u hu => by
        rw [hXlen, hAlen, hYlen]
        have := hE4.2 u hu
        omega)
      (hrst A₂)
      (fun i => (c (E (2 * m * A₁ + r₂ A₁))).blind i - (c (E (2 * m * A₁ + r₁ A₁))).blind i)
      (fun i => by
        have := hbl i (2 * m * A₁ + r₁ A₁) (2 * m * A₁ + r₂ A₁) (by omega)
        omega)
      (fun i => by
        have := hbl i (2 * m * A₂ + r₁ A₂) (2 * m * A₂ + r₂ A₂) (by omega)
        have := hδb i
        omega)
      (fun i => by
        rcases hquiet i with hall | hnone
        · left
          have ha1 := hall _ (hin1 (r₁ A₁) (by omega)).1 (hin1 (r₁ A₁) (by omega)).2
          have ha2 := hall _ (hin1 (r₂ A₁) (by omega)).1 (hin1 (r₂ A₁) (by omega)).2
          have hb1 := (hwithin _ (hET (2 * m * A₁ + r₁ A₁))).2 i
          have hb2 := (hwithin _ (hET (2 * m * A₁ + r₂ A₁))).2 i
          omega
        · right
          intro u hu1 hu2
          exact Nat.lt_of_not_le (hnone u ((hin1 (r₂ A₁) (by omega)).1.trans hu1)
            (hu2.trans (hin2 (r₂ A₂) (by omega)).2)))
    have hmem := (NPBFA.mem_language (M := B)).mpr hacc'
    rw [hL] at hmem
    exact abSwap_not_mem m A₁ (s' - s - 1) (N - A₂ - 1) (r₁ A₁) (r₁ A₂) δ (m - r₂ A₁)
      (m - r₂ A₂) hmpos hδpos (by omega) hmem
  -- pigeonhole on the good units
  obtain ⟨s, hs, s', hs', hne, hFeq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := (Finset.range d).filter fun s => ¬ ∃ i, Bd < trav i s)
    (t := (Finset.range (m - 1)) ×ˢ (Fintype.piFinset fun _ : ι => Finset.range (Bd + 1)))
    (f := fun s => (r₂ (j * d + s) - r₁ (j * d + s) - 1,
      fun i => (c (E (2 * m * (j * d + s) + r₂ (j * d + s)))).blind i -
        (c (E (2 * m * (j * d + s) + r₁ (j * d + s)))).blind i))
    (by
      rw [Finset.card_product, Fintype.card_piFinset]
      simp only [Finset.card_range, Finset.prod_const, Finset.card_univ]
      rw [← hb]
      exact hGcard)
    (by
      intro s hs
      obtain ⟨hs1, hs2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hs)
      refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨Finset.mem_range.mpr ?_,
        Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr ?_⟩)
      · have h1 := hr12 (j * d + s)
        have h2 := hr2m (j * d + s)
        show r₂ (j * d + s) - r₁ (j * d + s) - 1 < m - 1
        omega
      · have htr : trav i s ≤ Bd := Nat.le_of_not_lt fun h => hs2 ⟨i, h⟩
        rw [htrav] at htr
        have htr' : (c (E (2 * m * (j * d + s) + m))).blind i -
            (c (E (2 * m * (j * d + s)))).blind i ≤ Bd := htr
        have h1 := hbl i (2 * m * (j * d + s)) (2 * m * (j * d + s) + r₁ (j * d + s))
          (Nat.le_add_right _ _)
        have h2 := hbl i (2 * m * (j * d + s) + r₂ (j * d + s)) (2 * m * (j * d + s) + m)
          (by have := hr2m (j * d + s); omega)
        show (c (E (2 * m * (j * d + s) + r₂ (j * d + s)))).blind i -
          (c (E (2 * m * (j * d + s) + r₁ (j * d + s)))).blind i < Bd + 1
        omega)
  have hsd : s < d := Finset.mem_range.mp (Finset.mem_filter.mp hs).1
  have hs'd : s' < d := Finset.mem_range.mp (Finset.mem_filter.mp hs').1
  have hF1 : r₂ (j * d + s) - r₁ (j * d + s) - 1 = r₂ (j * d + s') - r₁ (j * d + s') - 1 :=
    congrArg Prod.fst hFeq
  have hF2 := congrArg Prod.snd hFeq
  have hδ0 : r₂ (j * d + s) - r₁ (j * d + s) = r₂ (j * d + s') - r₁ (j * d + s') := by
    have h1 := hr12 (j * d + s)
    have h2 := hr12 (j * d + s')
    omega
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact key s s' hlt hs'd hδ0 (fun i => congrFun hF2 i)
  · exact key s' s hgt hsd hδ0.symm (fun i => (congrFun hF2 i).symm)

/-- **Theorem 7, lower bound.** `{aˡ bˡ}*` is accepted by no nondeterministic partially blind
multihead automaton, whatever the number of heads. -/
theorem kstar_anbn_not_inNPBFA (b : ℕ) : ¬ InNPBFA b (KStar.kstar anbn) := by
  rintro ⟨Q, ι, _, _, B, -, hL⟩
  exact kstar_anbn_not_accepted B hL

/-- **Theorem 7 (Ďuriš).** For `k ≥ 2` heads (`b ≥ 1` blind heads), `L(k-NPBFA)` is not closed
under iteration (Kleene star): `{aˡ bˡ}` is accepted (even deterministically), its star is not. -/
theorem duris_theorem7 (b : ℕ) (hb : 1 ≤ b) :
    InDPBFA b anbn ∧ ¬ InNPBFA b (KStar.kstar anbn) ∧
      ¬ (∀ L : Language Bool, InNPBFA b L → InNPBFA b (KStar.kstar L)) :=
  ⟨anbn_inDPBFA.mono_le hb, kstar_anbn_not_inNPBFA b, fun h =>
    kstar_anbn_not_inNPBFA b (h anbn (anbn_inDPBFA.mono_le hb).inNPBFA)⟩

end PNP.Duris12HeadHierarchyAndClosureCore
