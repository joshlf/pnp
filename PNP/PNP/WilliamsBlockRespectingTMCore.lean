/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Block-Respecting Multi-Tape Turing Machines and Computation Graphs

This module sets up the combinatorial core of R. Ryan Williams's simulation of time `t` in
space `O(√(t log t))` (*Simulating Time with Square-Root Space*, STOC 2025, pp. 13–23; journal
version *J. ACM* 73(3), 2026). The organizing idea, going back to Hopcroft, Paul, and Valiant
(1977), is to cut a `T`-step run of a `k`-tape machine into `B` time phases of `b` steps each
and to cut every tape into spatial blocks of `b` cells. The configuration at the end of a phase
then depends only on a bounded number of earlier phases, which yields a computation graph of
bounded in-degree.

The module is organized as follows.

1. **Machines (Section 1).** `MultiTapeTM k Q Γ` is a deterministic machine with `k`
   bi-infinite tapes indexed by `ℤ`. We prove the elementary facts that drive everything
   else: heads move at most one cell per step (`head_run_close`), cells that a head never
   visits keep their contents (`tape_run_frame`), and two configurations that agree on a cell
   window keep agreeing as long as the heads stay inside it (`agreeOn_run`).
2. **Two adjacent blocks per phase (Section 2).** In any window of `b` steps a head moves at
   most `b` cells, so it touches at most two adjacent spatial blocks
   (`block_respecting_two_adj`). This holds for every machine with no time overhead, so no
   block-respecting normal form is needed. We pick, for every phase and tape, a *base block*
   `m` such that the head stays inside the window of blocks `m` and `m + 1`
   (`phaseOK_trueBase`).
3. **Computation graph (Section 3).** A *base table* `m : ℕ → Fin k → ℤ` determines the
   computation graph: phase `j` depends on phase `j - 1` and, for each tape and each of its two
   blocks, on the most recent earlier phase whose window contained that block (`prevTouch`).
   Every vertex has in-degree at most `2k + 1` (`compGraph_indeg_le`), and a candidate table
   for `B` phases fits in `O(k · B · log B)` bits (`card_candTable_le`, `compGraphBits_le`).
4. **Phase summaries and local determinism (Section 4).** A phase summary stores a validity
   bit, the control state, the head offsets inside the window, and the `2b` window cells of
   every tape. The phase transition `gate` rebuilds a local configuration from the
   predecessor summaries, runs the machine for `b` steps, and checks that every head stayed
   inside its claimed window. The main result, `phase_summary_eq_local_step`, shows that
   when the predecessor summaries describe the true run, the output of `gate` describes the
   true configuration at the end of the phase, and the validity check passes exactly when the
   claimed windows are correct.
-/

namespace PNP.WilliamsBlockRespectingTMCore

/-! ## Section 1: Multi-Tape Turing Machines -/

/-- A head movement of a multi-tape machine: one cell left, no movement, or one cell right. -/
inductive Move where
  -- Move the head one cell towards `-∞`.
  | left
  -- Keep the head in place.
  | stay
  -- Move the head one cell towards `+∞`.
  | right
  deriving DecidableEq

/-- The displacement of a head movement, in `{-1, 0, 1}`. -/
def Move.delta : Move → ℤ
  | .left => -1
  | .stay => 0
  | .right => 1

/-- Every head movement changes the head position by at most one cell. -/
theorem Move.delta_bounds (mv : Move) : -1 ≤ mv.delta ∧ mv.delta ≤ 1 := by
  cases mv <;> decide

/-- A deterministic `k`-tape Turing machine with control states `Q` and tape alphabet `Γ`.
The transition function reads the `k` symbols under the heads and returns the next state, the
`k` symbols to write, and the `k` head movements. -/
structure MultiTapeTM (k : ℕ) (Q Γ : Type) where
  -- Initial control state.
  start : Q
  -- Blank tape symbol.
  blank : Γ
  -- Transition function.
  δ : Q → (Fin k → Γ) → Q × (Fin k → Γ) × (Fin k → Move)

/-- A configuration of a `k`-tape machine: a control state, a head position on every tape, and
the contents of every bi-infinite tape. -/
structure Config (k : ℕ) (Q Γ : Type) where
  -- Current control state.
  state : Q
  -- Head position on each tape.
  head : Fin k → ℤ
  -- Contents of each tape.
  tape : Fin k → ℤ → Γ

variable {k : ℕ} {Q Γ : Type}

namespace MultiTapeTM

variable (M : MultiTapeTM k Q Γ)

/-- The output of the transition function on configuration `c`. -/
def stepOut (c : Config k Q Γ) : Q × (Fin k → Γ) × (Fin k → Move) :=
  M.δ c.state (fun r => c.tape r (c.head r))

/-- One step of the machine: write under every head, move every head, and update the state. -/
def step (c : Config k Q Γ) : Config k Q Γ where
  state := (M.stepOut c).1
  head r := c.head r + ((M.stepOut c).2.2 r).delta
  tape r p := if p = c.head r then (M.stepOut c).2.1 r else c.tape r p

/-- The configuration reached after `n` steps from `c`. -/
def run (c : Config k Q Γ) (n : ℕ) : Config k Q Γ := M.step^[n] c

/-- The standard initial configuration on input `x`: input on tape `0` starting at cell `0`,
all other cells blank, all heads at cell `0`, and the initial state. -/
def initConfig (x : List Γ) : Config k Q Γ where
  state := M.start
  head _ := 0
  tape r p := if r.val = 0 ∧ 0 ≤ p then x.getD p.toNat M.blank else M.blank

/-- Running for zero steps does nothing. -/
theorem run_zero (c : Config k Q Γ) : M.run c 0 = c := rfl

/-- Running for `n + 1` steps is running for `n` steps and then taking one more step. -/
theorem run_succ (c : Config k Q Γ) (n : ℕ) : M.run c (n + 1) = M.step (M.run c n) :=
  Function.iterate_succ_apply' _ _ _

/-- Running for `n + 1` steps is taking one step and then running for `n` steps. -/
theorem run_succ' (c : Config k Q Γ) (n : ℕ) : M.run c (n + 1) = M.run (M.step c) n :=
  Function.iterate_succ_apply _ _ _

/-- Runs compose: running for `a + n` steps is running for `a` steps and then `n` more. -/
theorem run_add (c : Config k Q Γ) (a n : ℕ) : M.run c (a + n) = M.run (M.run c a) n := by
  unfold run
  rw [Nat.add_comm, Function.iterate_add_apply]

/-- A single step moves each head by at most one cell. -/
theorem head_step_close (c : Config k Q Γ) (r : Fin k) :
    c.head r - 1 ≤ (M.step c).head r ∧ (M.step c).head r ≤ c.head r + 1 := by
  have h := Move.delta_bounds ((M.stepOut c).2.2 r)
  simp only [step]
  omega

/-- After `n` steps each head is within `n` cells of where it started. -/
theorem head_run_close (c : Config k Q Γ) (r : Fin k) :
    ∀ n : ℕ, c.head r - n ≤ (M.run c n).head r ∧ (M.run c n).head r ≤ c.head r + n
  | 0 => by simp [run_zero]
  | n + 1 => by
      have ih := head_run_close c r n
      have hs := M.head_step_close (M.run c n) r
      rw [run_succ]
      push_cast
      omega

/-- Between times `s ≤ t`, each head moves by at most `t - s` cells. -/
theorem head_run_close' (c : Config k Q Γ) (r : Fin k) {s t : ℕ} (hst : s ≤ t) :
    (M.run c s).head r - (t - s : ℕ) ≤ (M.run c t).head r ∧
      (M.run c t).head r ≤ (M.run c s).head r + (t - s : ℕ) := by
  have h := M.head_run_close (M.run c s) r (t - s)
  rwa [← run_add, Nat.add_sub_cancel' hst] at h

/-- A step does not change a cell that is not under the corresponding head. -/
theorem tape_step_of_ne (c : Config k Q Γ) (r : Fin k) {p : ℤ} (h : p ≠ c.head r) :
    (M.step c).tape r p = c.tape r p := by
  simp [step, h]

/-- **Frame property:** a cell that no head visits during the first `n` steps keeps its
initial contents. -/
theorem tape_run_frame (c : Config k Q Γ) (r : Fin k) (p : ℤ) :
    ∀ n : ℕ, (∀ s < n, (M.run c s).head r ≠ p) → (M.run c n).tape r p = c.tape r p
  | 0, _ => rfl
  | n + 1, h => by
      rw [run_succ, M.tape_step_of_ne _ r (fun hp => h n (Nat.lt_succ_self n) hp.symm)]
      exact tape_run_frame c r p n fun s hs => h s (Nat.lt_succ_of_lt hs)

/-- Two configurations *agree on* a family of cell sets `W` when they have the same state, the
same head positions, and the same contents on every cell of `W`. -/
def AgreeOn (W : Fin k → ℤ → Prop) (c c' : Config k Q Γ) : Prop :=
  c.state = c'.state ∧ c.head = c'.head ∧ ∀ r p, W r p → c.tape r p = c'.tape r p

/-- Agreement on `W` is symmetric. -/
theorem AgreeOn.symm {W : Fin k → ℤ → Prop} {c c' : Config k Q Γ} (h : AgreeOn W c c') :
    AgreeOn W c' c :=
  ⟨h.1.symm, h.2.1.symm, fun r p hp => (h.2.2 r p hp).symm⟩

/-- If two configurations agree on `W` and every head is inside `W`, then they still agree on
`W` after one step. -/
theorem agreeOn_step {W : Fin k → ℤ → Prop} {c c' : Config k Q Γ} (h : AgreeOn W c c')
    (hin : ∀ r, W r (c.head r)) : AgreeOn W (M.step c) (M.step c') := by
  obtain ⟨hs, hh, ht⟩ := h
  have hread : (fun r => c.tape r (c.head r)) = (fun r => c'.tape r (c'.head r)) := by
    funext r
    rw [← hh]
    exact ht r _ (hin r)
  have hout : M.stepOut c = M.stepOut c' := by
    unfold stepOut
    rw [hs, hread]
  refine ⟨?_, ?_, ?_⟩
  · simp only [step, hout]
  · funext r
    simp only [step, hout, hh]
  · intro r p hp
    simp only [step, hout, hh]
    split_ifs
    · rfl
    · exact ht r p hp

/-- **Locality of simulation:** two configurations that agree on `W` keep agreeing on `W` for
`n` steps, provided that the heads of the first run stay inside `W` before time `n`. -/
theorem agreeOn_run {W : Fin k → ℤ → Prop} :
    ∀ (n : ℕ) {c c' : Config k Q Γ}, AgreeOn W c c' →
      (∀ s < n, ∀ r, W r ((M.run c s).head r)) → AgreeOn W (M.run c n) (M.run c' n)
  | 0, _, _, h, _ => h
  | n + 1, c, c', h, hin => by
      rw [run_succ, run_succ]
      exact M.agreeOn_step (agreeOn_run n h fun s hs => hin s (Nat.lt_succ_of_lt hs))
        (hin n (Nat.lt_succ_self n))

/-- A configuration is *halted* when one more step leaves it unchanged. -/
def Halted (c : Config k Q Γ) : Prop := M.step c = c

/-- Once a run reaches a halted configuration it stays there. -/
theorem run_of_halted {c : Config k Q Γ} (h : M.Halted c) : ∀ n, M.run c n = c
  | 0 => rfl
  | n + 1 => by rw [run_succ, run_of_halted h n, h]

/-- If the run is halted at time `T`, then the configuration at any later time `T'` equals the
configuration at time `T`. -/
theorem run_eq_of_halted (c : Config k Q Γ) {T T' : ℕ} (hT : T ≤ T') (h : M.Halted (M.run c T)) :
    M.run c T' = M.run c T := by
  rw [← Nat.add_sub_cancel' hT, run_add, M.run_of_halted h]

end MultiTapeTM

/-! ## Section 2: Spatial Blocks and the Two-Adjacent-Block Property -/

/-- The index of the length-`b` spatial block containing cell `p`. -/
def blockIdx (b : ℕ) (p : ℤ) : ℤ := p / (b : ℤ)

/-- Cell `p` lies in the *window* with base block `m`, that is, in block `m` or block `m + 1`. -/
def InWin (b : ℕ) (m p : ℤ) : Prop := m * b ≤ p ∧ p < m * b + 2 * b

/-- Window membership is decidable. -/
instance (b : ℕ) (m p : ℤ) : Decidable (InWin b m p) := by
  unfold InWin
  infer_instance

/-- A cell lies in the window with base block `m` exactly when its block index is `m` or
`m + 1`. -/
theorem inWin_iff_blockIdx {b : ℕ} (hb : 0 < b) (m p : ℤ) :
    InWin b m p ↔ m ≤ blockIdx b p ∧ blockIdx b p ≤ m + 1 := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  unfold InWin blockIdx
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(Int.le_ediv_iff_mul_le hb').mpr h1, ?_⟩
    have : p / b < m + 2 := (Int.ediv_lt_iff_lt_mul hb').mpr (by linarith)
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨(Int.le_ediv_iff_mul_le hb').mp h1, ?_⟩
    have h3 : p / b < m + 2 := by omega
    have := (Int.ediv_lt_iff_lt_mul hb').mp h3
    linarith

/-- Cells that are at most `b` apart have block indices that differ by at most one. -/
theorem blockIdx_le_add_one {b : ℕ} (hb : 0 < b) {p q : ℤ} (h : p ≤ q + b) :
    blockIdx b p ≤ blockIdx b q + 1 := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  unfold blockIdx
  have h1 := Int.ediv_mul_le p (ne_of_gt hb')
  have h2 := Int.lt_ediv_add_one_mul_self q hb'
  have h3 : p / b * b < (q / b + 2) * b := by linarith
  have h4 := lt_of_mul_lt_mul_right h3 (le_of_lt hb')
  omega

/-- The block index of `m * b + σ * b` is `m + σ`. -/
theorem blockIdx_base {b : ℕ} (hb : 0 < b) (m : ℤ) (σ : ℕ) :
    blockIdx b (m * b + σ * b) = m + σ := by
  have hb' : (b : ℤ) ≠ 0 := by exact_mod_cast (Nat.pos_iff_ne_zero.mp hb)
  unfold blockIdx
  rw [← add_mul, Int.mul_ediv_cancel _ hb']

variable (M : MultiTapeTM k Q Γ)

/-- **Zero-slowdown two-adjacent-block property:** during any phase `[j b, j b + b]` of any run
of any multi-tape machine, the block indices visited by a head differ pairwise by at most one,
so every head touches at most two adjacent spatial blocks per phase. -/
theorem block_respecting_two_adj (c : Config k Q Γ) {b : ℕ} (hb : 0 < b) (j : ℕ) (r : Fin k)
    {s s' : ℕ} (hs : s ≤ b) (hs' : s' ≤ b) :
    blockIdx b ((M.run c (j * b + s)).head r) ≤ blockIdx b ((M.run c (j * b + s')).head r) + 1 := by
  apply blockIdx_le_add_one hb
  rcases le_total s s' with h | h
  · have := M.head_run_close' c r (Nat.add_le_add_left h (j * b))
    have e : ((j * b + s' - (j * b + s) : ℕ) : ℤ) ≤ b := by omega
    omega
  · have := M.head_run_close' c r (Nat.add_le_add_left h (j * b))
    have e : ((j * b + s - (j * b + s') : ℕ) : ℤ) ≤ b := by omega
    omega

/-- The minimum head position on tape `r` over the first `n + 1` configurations of the run
from `c`. -/
def minHead (c : Config k Q Γ) (r : Fin k) : ℕ → ℤ
  | 0 => c.head r
  | n + 1 => min (c.head r) (minHead (M.step c) r n)

/-- `minHead` is a lower bound for the head positions at times `0, …, n`. -/
theorem minHead_le (r : Fin k) :
    ∀ (n : ℕ) (c : Config k Q Γ) (s : ℕ), s ≤ n → minHead M c r n ≤ (M.run c s).head r
  | 0, c, s, hs => by
      obtain rfl : s = 0 := by omega
      exact le_refl _
  | n + 1, c, s, hs => by
      rcases s with _ | s
      · exact min_le_left _ _
      · rw [M.run_succ']
        exact le_trans (min_le_right _ _) (minHead_le r n (M.step c) s (by omega))

/-- `minHead` is attained at some time `0, …, n`. -/
theorem minHead_attained (r : Fin k) :
    ∀ (n : ℕ) (c : Config k Q Γ), ∃ s ≤ n, (M.run c s).head r = minHead M c r n
  | 0, c => ⟨0, le_refl 0, rfl⟩
  | n + 1, c => by
      obtain ⟨s, hs, he⟩ := minHead_attained r n (M.step c)
      by_cases hmin : c.head r ≤ minHead M (M.step c) r n
      · exact ⟨0, Nat.zero_le _, by simp [minHead, min_eq_left hmin, M.run_zero]⟩
      · refine ⟨s + 1, by omega, ?_⟩
        rw [M.run_succ', he]
        simp only [minHead]
        rw [min_eq_right (le_of_lt (lt_of_not_ge hmin))]

/-- The *true base block* of phase `j` on tape `r`: the block containing the leftmost head
position of that tape during phase `j`. -/
def trueBase (c₀ : Config k Q Γ) (b : ℕ) (j : ℕ) (r : Fin k) : ℤ :=
  minHead M (M.run c₀ (j * b)) r b / (b : ℤ)

/-- Phase `j` of the run from `c₀` *respects* the base table `m` when every head stays inside
its claimed window during the `b + 1` configurations of the phase. -/
def PhaseOK (c₀ : Config k Q Γ) (b : ℕ) (m : ℕ → Fin k → ℤ) (j : ℕ) : Prop :=
  ∀ s ≤ b, ∀ r, InWin b (m j r) ((M.run c₀ (j * b + s)).head r)

/-- Whether phase `j` respects a base table depends only on row `j` of the table. -/
theorem phaseOK_congr (c₀ : Config k Q Γ) (b : ℕ) {m m' : ℕ → Fin k → ℤ} {j : ℕ}
    (h : m j = m' j) : PhaseOK M c₀ b m j ↔ PhaseOK M c₀ b m' j := by
  unfold PhaseOK
  rw [h]

/-- **Every run respects its true base table:** for every phase, every head stays inside the
window formed by the true base block and the block after it. -/
theorem phaseOK_trueBase (c₀ : Config k Q Γ) {b : ℕ} (hb : 0 < b) (j : ℕ) :
    PhaseOK M c₀ b (trueBase M c₀ b) j := by
  intro s hs r
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  set c := M.run c₀ (j * b) with hc
  obtain ⟨s0, hs0, he⟩ := minHead_attained M r b c
  have hlo := minHead_le M r b c s hs
  have hclose : (M.run c s).head r ≤ (M.run c s0).head r + b := by
    rcases le_total s s0 with h | h
    · have := M.head_run_close' c r h
      have e : ((s0 - s : ℕ) : ℤ) ≤ b := by omega
      omega
    · have := M.head_run_close' c r h
      have e : ((s - s0 : ℕ) : ℤ) ≤ b := by omega
      omega
  have h1 := Int.ediv_mul_le (minHead M c r b) (ne_of_gt hb')
  have h2 := Int.lt_ediv_add_one_mul_self (minHead M c r b) hb'
  rw [M.run_add]
  unfold InWin trueBase
  rw [← hc]
  constructor <;> nlinarith

/-- If every head starts at cell `0`, then every true base block of the first `B` phases lies
in `[-B, B]`. -/
theorem trueBase_bounds (c₀ : Config k Q Γ) (hc₀ : ∀ r, c₀.head r = 0) {b : ℕ} (hb : 0 < b)
    {B j : ℕ} (hj : j < B) (r : Fin k) :
    -(B : ℤ) ≤ trueBase M c₀ b j r ∧ trueBase M c₀ b j r ≤ B := by
  have hb' : (0 : ℤ) < b := by exact_mod_cast hb
  obtain ⟨s, hs, he⟩ := minHead_attained M r b (M.run c₀ (j * b))
  have hpos := M.head_run_close c₀ r (j * b + s)
  rw [M.run_add, he, hc₀] at hpos
  have hjb : ((j * b + s : ℕ) : ℤ) ≤ B * b := by
    have : (j + 1) * b ≤ B * b := Nat.mul_le_mul_right b hj
    push_cast
    nlinarith
  unfold trueBase
  constructor
  · rw [Int.le_ediv_iff_mul_le hb']
    linarith
  · rw [← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul hb']
    nlinarith

/-! ## Section 3: The Computation Graph of a Base Table -/

/-- The most recent phase before `j` whose window on tape `r` contains cell `p`, or `none` if
no earlier phase touched `p`. -/
def prevTouch (b : ℕ) (m : ℕ → Fin k → ℤ) (r : Fin k) (p : ℤ) : ℕ → Option ℕ
  | 0 => none
  | j + 1 => if InWin b (m j r) p then some j else prevTouch b m r p j

/-- If `prevTouch` returns `j'`, then `j' < j`, the window of phase `j'` contains `p`, and no
phase strictly between `j'` and `j` has a window containing `p`. -/
theorem prevTouch_some (b : ℕ) (m : ℕ → Fin k → ℤ) (r : Fin k) (p : ℤ) :
    ∀ {j j' : ℕ}, prevTouch b m r p j = some j' →
      j' < j ∧ InWin b (m j' r) p ∧ ∀ i, j' < i → i < j → ¬ InWin b (m i r) p
  | 0, _, h => by simp [prevTouch] at h
  | j + 1, j', h => by
      simp only [prevTouch] at h
      split_ifs at h with hw
      · cases h
        exact ⟨Nat.lt_succ_self _, hw, fun i h1 h2 => absurd h2 (by omega)⟩
      · obtain ⟨h1, h2, h3⟩ := prevTouch_some b m r p h
        refine ⟨Nat.lt_succ_of_lt h1, h2, fun i hi1 hi2 => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi2 with hi | hi
        · exact h3 i hi1 hi
        · exact hi ▸ hw

/-- If `prevTouch` returns `none`, then no phase before `j` has a window containing `p`. -/
theorem prevTouch_none (b : ℕ) (m : ℕ → Fin k → ℤ) (r : Fin k) (p : ℤ) :
    ∀ {j : ℕ}, prevTouch b m r p j = none → ∀ i < j, ¬ InWin b (m i r) p
  | 0, _ => fun i hi => absurd hi (Nat.not_lt_zero i)
  | j + 1, h => by
      simp only [prevTouch] at h
      split_ifs at h with hw
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
      · exact prevTouch_none b m r p h i hi
      · exact hi ▸ hw

/-- `prevTouch` depends on the cell only through its block index. -/
theorem prevTouch_congr {b : ℕ} (hb : 0 < b) (m : ℕ → Fin k → ℤ) (r : Fin k) {p q : ℤ}
    (h : blockIdx b p = blockIdx b q) : ∀ j, prevTouch b m r p j = prevTouch b m r q j
  | 0 => rfl
  | j + 1 => by
      simp only [prevTouch, inWin_iff_blockIdx hb, h]
      rw [prevTouch_congr hb m r h j]

/-- Predecessor slot `1 + 2r + σ` of a vertex: block `σ ∈ {0, 1}` of the window on tape `r`.
Slot `0` is reserved for the previous phase. -/
def slotIdx (r : Fin k) (σ : Fin 2) : Fin (2 * k + 1) :=
  ⟨2 * r.val + σ.val + 1, by omega⟩

/-- The predecessor slot of the previous phase. -/
def slot0 : Fin (2 * k + 1) := ⟨0, Nat.succ_pos _⟩

/-- The tape addressed by a nonzero predecessor slot. -/
def slotTape (i : Fin (2 * k + 1)) (hi : i.val ≠ 0) : Fin k :=
  ⟨(i.val - 1) / 2, by omega⟩

/-- Which block of the window (`0` or `1`) cell `p` lies in, relative to base block `m j r`. -/
def side (b : ℕ) (m : ℕ → Fin k → ℤ) (j : ℕ) (r : Fin k) (p : ℤ) : Fin 2 :=
  if blockIdx b p = m j r then 0 else 1

/-- The first cell of block `σ` of the window of phase `j` on tape `r`. -/
def slotPos (b : ℕ) (m : ℕ → Fin k → ℤ) (j : ℕ) (r : Fin k) (σ : ℕ) : ℤ :=
  m j r * b + (σ : ℤ) * b

/-- The predecessor of vertex `j` in slot `i`: slot `0` is phase `j - 1` (absent for `j = 0`),
and slot `1 + 2r + σ` is the most recent earlier phase whose window contained block `σ` of
the window of phase `j` on tape `r` (absent if that block was never touched). -/
def predIndex (b : ℕ) (m : ℕ → Fin k → ℤ) (j : ℕ) (i : Fin (2 * k + 1)) : Option ℕ :=
  if hi : i.val = 0 then (if j = 0 then none else some (j - 1))
  else prevTouch b m (slotTape i hi) (slotPos b m j (slotTape i hi) ((i.val - 1) % 2)) j

/-- Every predecessor of vertex `j` is an earlier phase, so the computation graph is acyclic. -/
theorem predIndex_lt {b : ℕ} {m : ℕ → Fin k → ℤ} {j : ℕ} {i : Fin (2 * k + 1)} {j' : ℕ}
    (h : predIndex b m j i = some j') : j' < j := by
  unfold predIndex at h
  split_ifs at h with hi hj
  · cases h
    omega
  · exact (prevTouch_some b m _ _ h).1

/-- The previous-phase slot of vertex `j`. -/
theorem predIndex_slot0 (b : ℕ) (m : ℕ → Fin k → ℤ) (j : ℕ) :
    predIndex b m j slot0 = if j = 0 then none else some (j - 1) := by
  simp [predIndex, slot0]

/-- The block slot `slotIdx r σ` of vertex `j` is `prevTouch` of the first cell of block `σ`. -/
theorem predIndex_slotIdx (b : ℕ) (m : ℕ → Fin k → ℤ) (j : ℕ) (r : Fin k) (σ : Fin 2) :
    predIndex b m j (slotIdx r σ) = prevTouch b m r (slotPos b m j r σ.val) j := by
  have hne : (slotIdx r σ).val ≠ 0 := by simp [slotIdx]
  have ht : slotTape (slotIdx r σ) hne = r := by
    ext
    simp only [slotTape, slotIdx]
    omega
  have hs : ((slotIdx r σ).val - 1) % 2 = σ.val := by
    simp only [slotIdx]
    omega
  simp only [predIndex, hne, ↓reduceDIte]
  rw [ht, hs]

/-- **Every cell of a window has one of the two block slots as its predecessor:** for a cell
`p` in the window of phase `j` on tape `r`, the most recent earlier phase touching `p` is the
predecessor stored in slot `slotIdx r (side b m j r p)`. -/
theorem prevTouch_eq_slot {b : ℕ} (hb : 0 < b) (m : ℕ → Fin k → ℤ) (j : ℕ) (r : Fin k) {p : ℤ}
    (hp : InWin b (m j r) p) :
    prevTouch b m r p j = predIndex b m j (slotIdx r (side b m j r p)) := by
  rw [predIndex_slotIdx]
  apply prevTouch_congr hb
  rw [slotPos, blockIdx_base hb]
  have := (inWin_iff_blockIdx hb _ _).mp hp
  unfold side
  split_ifs with h
  · simp [h]
  · simp only [Fin.isValue, Fin.val_one, Nat.cast_one]
    omega

/-- The set of predecessors of vertex `j` in the computation graph of base table `m`. -/
def compGraphPreds (b : ℕ) (m : ℕ → Fin k → ℤ) (j : ℕ) : Finset ℕ :=
  (Finset.univ : Finset (Fin (2 * k + 1))).biUnion fun i => (predIndex b m j i).toFinset

/-- **Bounded in-degree:** every vertex of the computation graph has at most `2k + 1`
predecessors. -/
theorem compGraph_indeg_le (b : ℕ) (m : ℕ → Fin k → ℤ) (j : ℕ) :
    (compGraphPreds b m j).card ≤ 2 * k + 1 := by
  unfold compGraphPreds
  refine le_trans Finset.card_biUnion_le ?_
  calc ∑ i : Fin (2 * k + 1), (predIndex b m j i).toFinset.card
      ≤ ∑ _i : Fin (2 * k + 1), 1 := Finset.sum_le_sum fun i _ => by
        cases predIndex b m j i <;> simp
    _ = 2 * k + 1 := by simp

/-- **Acyclicity:** every edge of the computation graph points from an earlier phase to a later
phase. -/
theorem compGraph_acyclic (b : ℕ) (m : ℕ → Fin k → ℤ) {j j' : ℕ}
    (h : j' ∈ compGraphPreds b m j) : j' < j := by
  simp only [compGraphPreds, Finset.mem_biUnion, Finset.mem_univ, true_and,
    Option.mem_toFinset, Option.mem_def] at h
  obtain ⟨i, hi⟩ := h
  exact predIndex_lt hi

/-- Bits needed to write one base-table entry in `[-B, B]`. -/
def baseEntryBits (B : ℕ) : ℕ := Nat.log 2 (2 * B + 1) + 1

/-- Bits needed to write a candidate base table (equivalently, a candidate computation graph)
for `B` phases and `k` tapes. -/
def compGraphBits (k B : ℕ) : ℕ := B * k * baseEntryBits B

/-- A candidate base table for `B` phases: every entry `e ∈ Fin (2B + 1)` encodes the base
block `e - B ∈ [-B, B]`. -/
abbrev CandTable (k B : ℕ) := Fin B → Fin k → Fin (2 * B + 1)

/-- Decoding a candidate table into a base table (rows at index `≥ B` are set to `0`). -/
def toBase {B : ℕ} (G : CandTable k B) : ℕ → Fin k → ℤ :=
  fun j r => if h : j < B then ((G ⟨j, h⟩ r : ℕ) : ℤ) - B else 0

/-- There are exactly `(2B + 1) ^ (B k)` candidate tables. -/
theorem card_candTable (k B : ℕ) : Fintype.card (CandTable k B) = (2 * B + 1) ^ (B * k) := by
  simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul, Nat.mul_comm]

/-- **Compact graph description:** candidate tables are counted by `2 ^ compGraphBits k B`,
so a candidate computation graph can be written in `compGraphBits k B` bits. -/
theorem card_candTable_le (k B : ℕ) : Fintype.card (CandTable k B) ≤ 2 ^ compGraphBits k B := by
  rw [card_candTable, compGraphBits, Nat.mul_comm (B * k), pow_mul (2 : ℕ)]
  exact Nat.pow_le_pow_left (le_of_lt (Nat.lt_pow_succ_log_self (b := 2) (by norm_num) _)) _

/-- **`O(B log B)` graph bits:** `compGraphBits k B ≤ 2k · B · (log₂(B + 2) + 1)`. -/
theorem compGraphBits_le (k B : ℕ) :
    compGraphBits k B ≤ 2 * k * B * (Nat.log 2 (B + 2) + 1) := by
  have h1 : Nat.log 2 (2 * B + 1) ≤ Nat.log 2 (B + 2) + 1 := by
    rw [← Nat.log_mul_base (by norm_num) (by omega)]
    exact Nat.log_mono_right (by omega)
  have h2 : baseEntryBits B ≤ 2 * (Nat.log 2 (B + 2) + 1) := by
    unfold baseEntryBits
    omega
  unfold compGraphBits
  calc B * k * baseEntryBits B ≤ B * k * (2 * (Nat.log 2 (B + 2) + 1)) :=
        Nat.mul_le_mul_left _ h2
    _ = 2 * k * B * (Nat.log 2 (B + 2) + 1) := by ring

/-- If every row below `B` of a base table has entries in `[-B, B]`, then some candidate
table decodes to that base table on every row below `B`. -/
theorem exists_candTable {B : ℕ} (m : ℕ → Fin k → ℤ)
    (hm : ∀ j < B, ∀ r, -(B : ℤ) ≤ m j r ∧ m j r ≤ B) :
    ∃ G : CandTable k B, ∀ j < B, toBase G j = m j := by
  refine ⟨fun j r => ⟨(m j r + B).toNat, ?_⟩, fun j hj => ?_⟩
  · have := hm j.val j.isLt r
    omega
  · funext r
    have := hm j hj r
    simp only [toBase, hj, ↓reduceDIte]
    omega

/-- **Compact graph bit-size:** a candidate computation graph for `B` phases and `k` tapes,
given by its base table, is one of at most `2 ^ compGraphBits k B` candidates, and
`compGraphBits k B ≤ 2k · B · (log₂(B + 2) + 1) = O(B log B)`. -/
theorem compGraph_bits_le (k B : ℕ) :
    Fintype.card (CandTable k B) ≤ 2 ^ compGraphBits k B ∧
      compGraphBits k B ≤ 2 * k * B * (Nat.log 2 (B + 2) + 1) :=
  ⟨card_candTable_le k B, compGraphBits_le k B⟩

/-! ## Section 4: Phase Summaries and Exact Local Phase Determinism -/

/-- The summary of one phase: a validity bit, the control state, and, for every tape, the
head offset inside the window and the contents of the `2b` window cells. -/
structure Summary (k b : ℕ) (Q Γ : Type) where
  -- Whether this phase and all phases it depends on passed their window checks.
  valid : Bool
  -- Control state at the end of the phase.
  state : Q
  -- Head offset on each tape, relative to the first cell of the window.
  off : Fin k → Fin (2 * b)
  -- Contents of the `2b` window cells of each tape.
  cells : Fin k → Fin (2 * b) → Γ

/-- Summaries are equivalent to plain tuples. -/
def Summary.equivProd (k b : ℕ) (Q Γ : Type) :
    Summary k b Q Γ ≃ Bool × Q × (Fin k → Fin (2 * b)) × (Fin k → Fin (2 * b) → Γ) where
  toFun s := (s.valid, s.state, s.off, s.cells)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Summaries over finite state and tape alphabets form a finite type. -/
instance [Fintype Q] [Fintype Γ] (b : ℕ) : Fintype (Summary k b Q Γ) :=
  Fintype.ofEquiv _ (Summary.equivProd k b Q Γ).symm

/-- The number of summaries: `2 · |Q| · (2b)^k · (|Γ|^(2b))^k`. -/
theorem card_summary [Fintype Q] [Fintype Γ] (b : ℕ) :
    Fintype.card (Summary k b Q Γ) =
      2 * Fintype.card Q * (2 * b) ^ k * (Fintype.card Γ ^ (2 * b)) ^ k := by
  rw [Fintype.card_congr (Summary.equivProd k b Q Γ)]
  simp [Fintype.card_prod, Nat.mul_assoc]

/-- The absolute head position on tape `r` described by summary `s` for window base row `mr`. -/
def headPos {b : ℕ} (s : Summary k b Q Γ) (mr : Fin k → ℤ) (r : Fin k) : ℤ :=
  mr r * b + ((s.off r : ℕ) : ℤ)

/-- The contents of cell `p` of tape `r` described by summary `s` for window base row `mr`
(`blank` outside the window). -/
def cellAt {b : ℕ} (blank : Γ) (s : Summary k b Q Γ) (mr : Fin k → ℤ) (r : Fin k) (p : ℤ) : Γ :=
  if h : InWin b (mr r) p then
    s.cells r ⟨(p - mr r * b).toNat, by unfold InWin at h; omega⟩
  else blank

/-- Summary `s` *represents* configuration `c` for window base row `mr` when it has the same
state, the same head positions, and the same contents on every window cell. -/
def Represents {b : ℕ} (blank : Γ) (s : Summary k b Q Γ) (mr : Fin k → ℤ)
    (c : Config k Q Γ) : Prop :=
  s.state = c.state ∧ (∀ r, headPos s mr r = c.head r) ∧
    ∀ r p, InWin b (mr r) p → cellAt blank s mr r p = c.tape r p

/-- Representation transfers along agreement on the window cells. -/
theorem represents_of_agreeOn {b : ℕ} {blank : Γ} {s : Summary k b Q Γ} {mr : Fin k → ℤ}
    {c c' : Config k Q Γ} (hs : Represents blank s mr c)
    (h : MultiTapeTM.AgreeOn (fun r p => InWin b (mr r) p) c c') : Represents blank s mr c' := by
  obtain ⟨h1, h2, h3⟩ := hs
  obtain ⟨g1, g2, g3⟩ := h
  refine ⟨h1.trans g1, fun r => (h2 r).trans (congrFun g2 r), fun r p hp => ?_⟩
  rw [h3 r p hp, g3 r p hp]

/-- Package a configuration into a summary for window base row `mr` with validity bit `v`. -/
def mkSummary {b : ℕ} (hb : 0 < b) (v : Bool) (mr : Fin k → ℤ) (c : Config k Q Γ) :
    Summary k b Q Γ where
  valid := v
  state := c.state
  off r :=
    if h : InWin b (mr r) (c.head r) then
      ⟨(c.head r - mr r * b).toNat, by unfold InWin at h; omega⟩
    else ⟨0, by omega⟩
  cells r i := c.tape r (mr r * b + ((i : ℕ) : ℤ))

/-- A packaged configuration represents that configuration whenever every head lies inside its
window. -/
theorem represents_mkSummary {b : ℕ} (hb : 0 < b) (v : Bool) (mr : Fin k → ℤ)
    (c : Config k Q Γ) (hin : ∀ r, InWin b (mr r) (c.head r)) :
    Represents M.blank (mkSummary hb v mr c) mr c := by
  refine ⟨rfl, fun r => ?_, fun r p hp => ?_⟩
  · have h := hin r
    simp only [headPos, mkSummary, h, ↓reduceDIte]
    unfold InWin at h
    omega
  · simp only [cellAt, mkSummary, hp, ↓reduceDIte]
    congr 1
    unfold InWin at hp
    omega

variable (c₀ : Config k Q Γ) (b : ℕ) (m : ℕ → Fin k → ℤ)

/-- The local configuration rebuilt by vertex `j` from its predecessor summaries `pred`:
state and heads come from slot `0` (or from `c₀` for `j = 0`); every window cell comes from the
summary of the most recent earlier phase that touched it (or from `c₀` if no earlier phase
did); cells outside the window are blank. -/
def localConfig (j : ℕ) (pred : Fin (2 * k + 1) → Summary k b Q Γ) : Config k Q Γ where
  state := if j = 0 then c₀.state else (pred slot0).state
  head r := if j = 0 then c₀.head r else headPos (pred slot0) (m (j - 1)) r
  tape r p :=
    if InWin b (m j r) p then
      match prevTouch b m r p j with
      | some j' => cellAt M.blank (pred (slotIdx r (side b m j r p))) (m j') r p
      | none => c₀.tape r p
    else M.blank

/-- The window check of vertex `j`: running `b` steps from `c`, every head stays inside the
window of phase `j`. -/
def phaseCheck (j : ℕ) (c : Config k Q Γ) : Prop :=
  ∀ s ≤ b, ∀ r, InWin b (m j r) ((M.run c s).head r)

/-- The window check is decidable. -/
instance (j : ℕ) (c : Config k Q Γ) : Decidable (phaseCheck M b m j c) := by
  unfold phaseCheck
  infer_instance

/-- **Phase transition of vertex `j`:** rebuild the local configuration, run `b` steps, check
the windows, and summarize. The output is valid exactly when all predecessor summaries are
valid and the window check passes. -/
def gate (hb : 0 < b) (j : ℕ) (pred : Fin (2 * k + 1) → Summary k b Q Γ) : Summary k b Q Γ :=
  mkSummary hb
    (decide ((∀ i, (pred i).valid = true) ∧ phaseCheck M b m j (localConfig M c₀ b m j pred)))
    (m j) (M.run (localConfig M c₀ b m j pred) b)

/-- The validity bit of the phase transition. -/
theorem gate_valid (hb : 0 < b) (j : ℕ) (pred : Fin (2 * k + 1) → Summary k b Q Γ) :
    (gate M c₀ b m hb j pred).valid = true ↔
      (∀ i, (pred i).valid = true) ∧ phaseCheck M b m j (localConfig M c₀ b m j pred) := by
  simp [gate, mkSummary]

/-- If every phase in `[lo, j)` respects the base table and none of their windows on tape `r`
contains `p`, then no head on tape `r` visits `p` between times `lo · b` and `j · b`. -/
theorem not_visited {b : ℕ} (hb : 0 < b) {m : ℕ → Fin k → ℤ} {j lo : ℕ} {r : Fin k} {p : ℤ}
    (hok : ∀ i < j, PhaseOK M c₀ b m i) (hnot : ∀ i, lo ≤ i → i < j → ¬ InWin b (m i r) p) :
    ∀ t, lo * b ≤ t → t < j * b → (M.run c₀ t).head r ≠ p := by
  intro t ht1 ht2 hp
  have hi1 : lo ≤ t / b := (Nat.le_div_iff_mul_le hb).mpr ht1
  have hi2 : t / b < j := (Nat.div_lt_iff_lt_mul hb).mpr ht2
  have hdm := Nat.div_add_mod t b
  have hmod := Nat.mod_lt t hb
  have hw := hok (t / b) hi2 (t % b) (le_of_lt hmod) r
  rw [Nat.mul_comm (t / b) b, hdm, hp] at hw
  exact hnot _ hi1 hi2 hw

/-- If no head on tape `r` visits `p` between times `lo · b` and `j · b`, then cell `p` has the
same contents at both times. -/
theorem tape_eq_of_not_visited {b : ℕ} {j lo : ℕ} (hle : lo ≤ j) {r : Fin k} {p : ℤ}
    (h : ∀ t, lo * b ≤ t → t < j * b → (M.run c₀ t).head r ≠ p) :
    (M.run c₀ (j * b)).tape r p = (M.run c₀ (lo * b)).tape r p := by
  have e : lo * b + (j - lo) * b = j * b := by
    rw [← Nat.add_mul, Nat.add_sub_cancel' hle]
  rw [← e, M.run_add]
  apply M.tape_run_frame
  intro s hs
  rw [← M.run_add]
  apply h
  · omega
  · omega

/-- **The local configuration agrees with the true run on the window:** if the predecessor in
slot `0` represents the true configuration at time `j b`, every block predecessor `j'`
represents the true configuration at time `(j' + 1) b`, and all earlier phases respect the
base table, then the local configuration of vertex `j` agrees with the true configuration at
time `j b` on state, heads, and every cell of the window of phase `j`. -/
theorem localConfig_agree {b : ℕ} (hb : 0 < b) {m : ℕ → Fin k → ℤ} (j : ℕ)
    (pred : Fin (2 * k + 1) → Summary k b Q Γ)
    (hstart : j ≠ 0 → Represents M.blank (pred slot0) (m (j - 1)) (M.run c₀ (j * b)))
    (hslot : ∀ r σ j', predIndex b m j (slotIdx r σ) = some j' →
      Represents M.blank (pred (slotIdx r σ)) (m j') (M.run c₀ ((j' + 1) * b)))
    (hok : ∀ i < j, PhaseOK M c₀ b m i) :
    MultiTapeTM.AgreeOn (fun r p => InWin b (m j r) p) (localConfig M c₀ b m j pred)
      (M.run c₀ (j * b)) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [localConfig]
    split_ifs with hj
    · subst hj
      simp [MultiTapeTM.run_zero]
    · exact (hstart hj).1
  · funext r
    simp only [localConfig]
    split_ifs with hj
    · subst hj
      simp [MultiTapeTM.run_zero]
    · exact (hstart hj).2.1 r
  · intro r p hp
    simp only [localConfig, hp, ↓reduceIte]
    split
    · rename_i j' hj'
      have hsome := prevTouch_some b m r p hj'
      have hslot' := hslot r (side b m j r p) j' (by rw [← prevTouch_eq_slot hb m j r hp, hj'])
      rw [hslot'.2.2 r p hsome.2.1]
      symm
      apply tape_eq_of_not_visited M c₀ hsome.1
      exact not_visited M c₀ hb hok fun i h1 h2 => hsome.2.2 i h1 h2
    · rename_i hnone
      have hn := prevTouch_none b m r p hnone
      symm
      have := tape_eq_of_not_visited M c₀ (b := b) (lo := 0) (Nat.zero_le j)
        (not_visited M c₀ hb hok fun i _ h2 => hn i h2)
      simpa [MultiTapeTM.run_zero] using this

/-- **Exact local phase determinism.** Suppose the local configuration of vertex `j` agrees with
the true configuration at time `j b` on the window of phase `j`. Then:

1. the window check of vertex `j` passes exactly when phase `j` of the true run respects the
   base table, and
2. in that case the phase transition `gate` outputs a summary that represents the true
   configuration at time `(j + 1) b`.

Combined with `localConfig_agree`, the summary of phase `j` is a deterministic function of
the summaries of its at most `2k + 1` predecessors in the computation graph. -/
theorem phase_summary_eq_local_step {b : ℕ} (hb : 0 < b) {m : ℕ → Fin k → ℤ} (j : ℕ)
    (pred : Fin (2 * k + 1) → Summary k b Q Γ)
    (hagree : MultiTapeTM.AgreeOn (fun r p => InWin b (m j r) p) (localConfig M c₀ b m j pred)
      (M.run c₀ (j * b))) :
    (phaseCheck M b m j (localConfig M c₀ b m j pred) ↔ PhaseOK M c₀ b m j) ∧
      (PhaseOK M c₀ b m j →
        Represents M.blank (gate M c₀ b m hb j pred) (m j) (M.run c₀ ((j + 1) * b))) := by
  set c := localConfig M c₀ b m j pred
  have hrun : ∀ s, M.run c₀ (j * b + s) = M.run (M.run c₀ (j * b)) s := fun s => M.run_add _ _ _
  have hcheck_iff : phaseCheck M b m j c ↔ PhaseOK M c₀ b m j := by
    constructor
    · intro hc s hs r
      have hag := M.agreeOn_run s hagree fun s' hs' => hc s' (by omega)
      rw [hrun, ← congrFun hag.2.1 r]
      exact hc s hs r
    · intro hok s hs r
      have hag := M.agreeOn_run s hagree.symm fun s' hs' r' => by
        rw [← hrun]
        exact hok s' (by omega) r'
      rw [← congrFun hag.2.1 r, ← hrun]
      exact hok s hs r
  refine ⟨hcheck_iff, fun hok => ?_⟩
  have hc := hcheck_iff.mpr hok
  have hag := M.agreeOn_run b hagree fun s' hs' => hc s' (le_of_lt hs')
  have hrep := represents_mkSummary M hb
    (decide ((∀ i, (pred i).valid = true) ∧ phaseCheck M b m j c)) (m j) (M.run c b)
    (hc b (le_refl b))
  have e : (j + 1) * b = j * b + b := Nat.succ_mul j b
  rw [e, hrun]
  exact represents_of_agreeOn hrep hag

end PNP.WilliamsBlockRespectingTMCore
