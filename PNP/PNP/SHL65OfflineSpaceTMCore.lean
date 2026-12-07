/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.TakeDrop

/-!
# Off-Line Space-Bounded Turing Machines, Linear Compression, and Crossing Sequences

This module builds the concrete machine semantics and crossing-sequence foundation for the
sublogarithmic space theorems of R. E. Stearns, J. Hartmanis, and P. M. Lewis II,
*Hierarchies of memory limited computations*, 6th Annual Symposium on Switching Circuit Theory
and Logical Design (SWCT / FOCS 1965), pp. 179–190, `doi:10.1109/focs.1965.11`.

General space-bounded machine models and crossing-sequence arguments also appear in prior
mechanizations across this repository (for example `PNP.CKSAPTimeEqPSPACETheorem` and
`PNP.Sipser80HaltingSpaceTheorem`) and external libraries such as `cslib-frontier`. This module
introduces a self-contained off-line two-way input / single read-write work-tape model tailored to
sublogarithmic space bounds (`o(log log n)` and `O(log log n)`):

1. **Off-line Turing machines (`OfflineSpaceTM`, `Cfg`, `stepCfg`, `runCfg`):**
   A read-only two-way input tape flanked by left/right endmarkers (`leftEnd`, `rightEnd`) and a
   semi-infinite read-write work tape `ℕ → Γ`. Distinct visited work-tape cells form a contiguous
   prefix `Finset.range (maxWorkPos + 1)` defining exact space usage `workSpace M w`.
2. **Linear Space Compression (`compressTM`, `shl65_linear_space_compression`):**
   For every block factor `c ≥ 1`, grouping `c` adjacent work-tape cells into a single cell over
   `CompTapeSym Γ c` simulates `M` with identical acceptance/halting behavior while using at most
   `⌈S(n) / c⌉ + 2` work-tape cells.
3. **Surface Configurations & Crossing Sequences (`SurfaceCfg`, `crossingSeqUpTo`):**
   For space bound `s`, `SurfaceCfg M s` has exact cardinality `|Q| · (s + 2) · |Γ|^s`.
   Crossings at any input boundary `i` strictly alternate between Left-to-Right and Right-to-Left.
4. **Fundamental Gluing & Cut-and-Paste Lemmas (`shl65_crossing_glue`,
   `shl65_crossing_cut_and_paste`, `shl65_crossing_repeat`):**
   Matching crossing sequences across two boundaries `(w₁, i)` and `(w₂, j)` permit splicing the
   left segment of `w₁` with the right segment of `w₂` while preserving every visited Left/Right
   surface configuration, halting outcome, and space bound.
-/

set_option autoImplicit false

namespace PNP.SHL65OfflineSpaceTMCore

/-! ## Section 1: Tape Alphabets, Head Motion, and Off-Line Machine Semantics -/

/-- Tape head movement direction on either the read-only input tape or the work tape. -/
inductive Dir : Type
  | left
  | stay
  | right
  deriving DecidableEq, Repr

/-- Symbol read from the read-only input tape, including left (`⊢`) and right (`⊣`) endmarkers. -/
inductive InputSym (α : Type) : Type
  | leftEnd
  | sym (a : α)
  | rightEnd
  deriving DecidableEq, Repr

/-- Reads the symbol at position `p` on the input tape for word `w` (`0` is `⊢`, `1..|w|` hold
`w`, and `|w| + 1` is `⊣`). -/
def inputSymAt {α : Type} (w : List α) (p : ℕ) : InputSym α :=
  if p = 0 then .leftEnd
  else if h : p - 1 < w.length then .sym w[p - 1]
  else .rightEnd

/-- Advances an input head position within `[0, len + 1]`, clamping at both endmarkers. -/
def moveInput (len p : ℕ) : Dir → ℕ
  | .left => p - 1
  | .stay => p
  | .right => min (len + 1) (p + 1)

/-- Advances a semi-infinite work-tape head position in `ℕ`, clamping at cell `0`. -/
def moveWork (p : ℕ) : Dir → ℕ
  | .left => p - 1
  | .stay => p
  | .right => p + 1

/-- Two words sharing a prefix `u` agree on all input tape positions `p ≤ u.length`. -/
theorem inputSymAt_append_left {α : Type} (u x z : List α) {p : ℕ} (hp : p ≤ u.length) :
    inputSymAt (u ++ x) p = inputSymAt (u ++ z) p := by
  unfold inputSymAt
  by_cases h0 : p = 0
  · simp [h0]
  · have hlt : p - 1 < u.length := by omega
    have h1 : p - 1 < (u ++ x).length := by simp [List.length_append]; omega
    have h2 : p - 1 < (u ++ z).length := by simp [List.length_append]; omega
    simp only [h0, h1, h2, ↓reduceIte, ↓reduceDIte]
    rw [List.getElem_append_left hlt, List.getElem_append_left hlt]

/-- Two words sharing a suffix `z` agree on corresponding right-region positions
`u.length + 1 + r` and `y.length + 1 + r`. -/
theorem inputSymAt_append_right {α : Type} (u y z : List α) (r : ℕ) :
    inputSymAt (u ++ z) (u.length + 1 + r) = inputSymAt (y ++ z) (y.length + 1 + r) := by
  unfold inputSymAt
  have h0a : u.length + 1 + r ≠ 0 := by omega
  have h0b : y.length + 1 + r ≠ 0 := by omega
  simp only [h0a, h0b, ↓reduceIte]
  have hsub1 : u.length + 1 + r - 1 = u.length + r := by omega
  have hsub2 : y.length + 1 + r - 1 = y.length + r := by omega
  by_cases hr : r < z.length
  · have h1 : u.length + 1 + r - 1 < (u ++ z).length := by simp [List.length_append]; omega
    have h2 : y.length + 1 + r - 1 < (y ++ z).length := by simp [List.length_append]; omega
    simp only [h1, h2, ↓reduceDIte]
    congr 1
    calc (u ++ z)[u.length + 1 + r - 1]
        = (u ++ z)[u.length + r] := by simp [hsub1]
      _ = z[r] := by rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp
      _ = (y ++ z)[y.length + r] := by rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp
      _ = (y ++ z)[y.length + 1 + r - 1] := by simp [hsub2]
  · have h1 : ¬ (u.length + 1 + r - 1 < (u ++ z).length) := by simp [List.length_append]; omega
    have h2 : ¬ (y.length + 1 + r - 1 < (y ++ z).length) := by simp [List.length_append]; omega
    simp only [h1, h2, ↓reduceDIte]

/-- `moveInput` never leaves `[0, len + 1]` when started inside `[0, len + 1]`. -/
theorem moveInput_le (len p : ℕ) (d : Dir) (hp : p ≤ len + 1) : moveInput len p d ≤ len + 1 := by
  cases d <;> simp [moveInput] <;> omega

/-- `moveInput` changes the input head position by at most `1` upward. -/
theorem moveInput_le_succ (len p : ℕ) (d : Dir) : moveInput len p d ≤ p + 1 := by
  cases d
  · simp [moveInput]; omega
  · simp [moveInput]
  · simp [moveInput]

/-- `moveInput` changes the input head position by at most `1` downward when `p ≤ len + 1`. -/
theorem le_moveInput_succ (len p : ℕ) (d : Dir) (hp : p ≤ len + 1) : p ≤ moveInput len p d + 1 := by
  cases d <;> simp [moveInput] <;> omega

/-- `moveWork` changes the work head position by at most `1` upward. -/
theorem moveWork_le_succ (p : ℕ) (d : Dir) : moveWork p d ≤ p + 1 := by
  cases d
  · simp [moveWork]; omega
  · simp [moveWork]
  · simp [moveWork]

/-- `moveWork` changes the work head position by at most `1` downward. -/
theorem le_moveWork_succ (p : ℕ) (d : Dir) : p ≤ moveWork p d + 1 := by
  cases d <;> simp [moveWork] <;> omega

/-- Deterministic off-line Turing machine with read-only two-way input tape over `α` and a single
semi-infinite read-write work tape over `Γ`. -/
structure OfflineSpaceTM (α Q Γ : Type) where
  -- Initial control state.
  start : Q
  -- Accepting halting state.
  accept : Q
  -- Rejecting halting state.
  reject : Q
  -- Initial blank symbol filling all work-tape cells.
  blank : Γ
  -- Deterministic transition function `(state, inputSym, workSym) ↦ (nextState, dIn, writeSym, dWork)`.
  step : Q → InputSym α → Γ → Q × Dir × Γ × Dir
  -- Accepting and rejecting states are distinct.
  accept_ne_reject : accept ≠ reject

/-- Predicate asserting that control state `q` is halting (`accept` or `reject`). -/
def OfflineSpaceTM.isHalting {α Q Γ : Type} (M : OfflineSpaceTM α Q Γ) (q : Q) : Prop :=
  q = M.accept ∨ q = M.reject

instance instDecidableIsHalting {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ) (q : Q) :
    Decidable (M.isHalting q) :=
  inferInstanceAs (Decidable (q = M.accept ∨ q = M.reject))

/-- Complete instantaneous configuration of an `OfflineSpaceTM`. -/
structure Cfg {α Q Γ : Type} (M : OfflineSpaceTM α Q Γ) where
  -- Current control state.
  state : Q
  -- Current input head position in `[0, |w| + 1]`.
  inPos : ℕ
  -- Current work-tape head position in `ℕ`.
  workPos : ℕ
  -- Current work-tape contents `ℕ → Γ`.
  tape : ℕ → Γ

/-- Initial configuration at step `0`: `M.start`, input head at `⊢` (`0`), work head at `0`,
all work cells blank. -/
def initCfg {α Q Γ : Type} (M : OfflineSpaceTM α Q Γ) : Cfg M where
  state := M.start
  inPos := 0
  workPos := 0
  tape := fun _ => M.blank

/-- One deterministic transition step of `M` on input `w`; halting configurations are absorbing. -/
def stepCfg {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ) (w : List α)
    (cfg : Cfg M) : Cfg M :=
  if M.isHalting cfg.state then cfg
  else
    let res := M.step cfg.state (inputSymAt w cfg.inPos) (cfg.tape cfg.workPos)
    { state := res.1
      inPos := moveInput w.length cfg.inPos res.2.1
      workPos := moveWork cfg.workPos res.2.2.2
      tape := Function.update cfg.tape cfg.workPos res.2.2.1 }

/-- Configuration of `M` on input `w` after `t` deterministic steps. -/
def runCfg {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ) (w : List α) : ℕ → Cfg M
  | 0 => initCfg M
  | t + 1 => stepCfg M w (runCfg M w t)

/-- `runCfg` satisfies the step recurrence `runCfg M w (t + 1) = stepCfg M w (runCfg M w t)`. -/
@[simp] theorem runCfg_succ {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (w : List α) (t : ℕ) : runCfg M w (t + 1) = stepCfg M w (runCfg M w t) := rfl

/-- `runCfg` at step `0` is `initCfg M`. -/
@[simp] theorem runCfg_zero {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (w : List α) : runCfg M w 0 = initCfg M := rfl

/-- Iterated `stepCfg` advances `runCfg` additively. -/
theorem stepCfg_iterate_runCfg {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (w : List α) (t k : ℕ) : (stepCfg M w)^[k] (runCfg M w t) = runCfg M w (t + k) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, show stepCfg M w (runCfg M w t) = runCfg M w (t + 1) from rfl,
      ih, show t + 1 + k = t + (k + 1) by omega]

/-- Halting configurations are fixed points of `stepCfg`. -/
theorem stepCfg_of_isHalting {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (w : List α) {cfg : Cfg M} (h : M.isHalting cfg.state) : stepCfg M w cfg = cfg := by
  simp [stepCfg, h]

/-- Once `M` enters a halting state at step `t`, every subsequent configuration is identical. -/
theorem runCfg_eq_of_isHalting {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (w : List α) {t t' : ℕ} (h : M.isHalting (runCfg M w t).state) (hle : t ≤ t') :
    runCfg M w t' = runCfg M w t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, runCfg_succ, ih]
    exact stepCfg_of_isHalting M w h

/-- The input head always stays within `[0, w.length + 1]`. -/
theorem runCfg_inPos_le {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (w : List α) (t : ℕ) : (runCfg M w t).inPos ≤ w.length + 1 := by
  induction t with
  | zero => simp [initCfg]
  | succ t ih =>
    simp only [runCfg_succ, stepCfg]
    split_ifs
    · exact ih
    · exact moveInput_le w.length _ _ ih

/-- The input head moves by at most `1` upward per step. -/
theorem runCfg_inPos_succ_le {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (w : List α) (t : ℕ) : (runCfg M w (t + 1)).inPos ≤ (runCfg M w t).inPos + 1 := by
  simp only [runCfg_succ, stepCfg]
  split_ifs
  · omega
  · exact moveInput_le_succ _ _ _

/-- The input head moves by at most `1` downward per step. -/
theorem runCfg_inPos_le_succ {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (w : List α) (t : ℕ) : (runCfg M w t).inPos ≤ (runCfg M w (t + 1)).inPos + 1 := by
  have hle := runCfg_inPos_le M w t
  simp only [runCfg_succ, stepCfg]
  split_ifs
  · omega
  · exact le_moveInput_succ _ _ _ hle

/-- The work head moves by at most `1` upward per step. -/
theorem runCfg_workPos_succ_le {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (w : List α) (t : ℕ) : (runCfg M w (t + 1)).workPos ≤ (runCfg M w t).workPos + 1 := by
  simp only [runCfg_succ, stepCfg]
  split_ifs
  · omega
  · exact moveWork_le_succ _ _

/-- The work head moves by at most `1` downward per step. -/
theorem runCfg_workPos_le_succ {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (w : List α) (t : ℕ) : (runCfg M w t).workPos ≤ (runCfg M w (t + 1)).workPos + 1 := by
  simp only [runCfg_succ, stepCfg]
  split_ifs
  · omega
  · exact le_moveWork_succ _ _

/-- Any work-tape cell `k ≥ s` remains `M.blank` at step `t` whenever all earlier steps kept the
work head strictly below `s`. -/
theorem runCfg_tape_blank_of_lt {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (w : List α) {s t : ℕ} (h : ∀ t' < t, (runCfg M w t').workPos < s) {k : ℕ} (hk : s ≤ k) :
    (runCfg M w t).tape k = M.blank := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hprev : ∀ t' < t, (runCfg M w t').workPos < s := fun t' ht' => h t' (by omega)
    have hlt : (runCfg M w t).workPos < s := h t (Nat.lt_succ_self t)
    simp only [runCfg_succ, stepCfg]
    split_ifs
    · exact ih hprev
    · have hne : k ≠ (runCfg M w t).workPos := by omega
      simp [Function.update, hne, ih hprev]

/-! ## Section 2: Halting, Acceptance, Exact Visited Cells, and Space Complexity Classes -/

/-- `M` halts on input `w` (reaches either `accept` or `reject`). -/
def Halts {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ) (w : List α) : Prop :=
  ∃ t : ℕ, M.isHalting (runCfg M w t).state

/-- `M` accepts input `w` (reaches `M.accept`). -/
def Accepts {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ) (w : List α) : Prop :=
  ∃ t : ℕ, (runCfg M w t).state = M.accept

/-- `M` rejects input `w` (reaches `M.reject`). -/
def Rejects {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ) (w : List α) : Prop :=
  ∃ t : ℕ, (runCfg M w t).state = M.reject

/-- `M` cannot both accept and reject the same input `w`. -/
theorem not_accepts_and_rejects {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (w : List α) : ¬ (Accepts M w ∧ Rejects M w) := by
  rintro ⟨⟨t₁, h₁⟩, ⟨t₂, h₂⟩⟩
  rcases le_total t₁ t₂ with hle | hle
  · have heq := runCfg_eq_of_isHalting M w (Or.inl h₁) hle
    exact M.accept_ne_reject (h₁.symm.trans (congrArg Cfg.state heq.symm |>.trans h₂))
  · have heq := runCfg_eq_of_isHalting M w (Or.inr h₂) hle
    exact M.accept_ne_reject (h₁.symm.trans (congrArg Cfg.state heq |>.trans h₂))

/-- Acceptance implies halting. -/
theorem halts_of_accepts {α Q Γ : Type} [DecidableEq Q] {M : OfflineSpaceTM α Q Γ} {w : List α}
    (h : Accepts M w) : Halts M w :=
  let ⟨t, ht⟩ := h; ⟨t, Or.inl ht⟩

/-- Rejection implies halting. -/
theorem halts_of_rejects {α Q Γ : Type} [DecidableEq Q] {M : OfflineSpaceTM α Q Γ} {w : List α}
    (h : Rejects M w) : Halts M w :=
  let ⟨t, ht⟩ := h; ⟨t, Or.inr ht⟩

/-- Set of distinct work-tape cell indices visited during steps `0, 1, ..., T`. -/
def visitedCells {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ) (w : List α)
    (T : ℕ) : Finset ℕ :=
  (Finset.range (T + 1)).image (fun t => (runCfg M w t).workPos)

/-- Maximum work-tape cell index visited during steps `0, 1, ..., T`. -/
def maxWorkPos {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ) (w : List α) : ℕ → ℕ
  | 0 => 0
  | T + 1 => max (maxWorkPos M w T) (runCfg M w (T + 1)).workPos

/-- Every step `t ≤ T` has `(runCfg M w t).workPos ≤ maxWorkPos M w T`. -/
theorem workPos_le_maxWorkPos {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (w : List α) {t T : ℕ} (ht : t ≤ T) : (runCfg M w t).workPos ≤ maxWorkPos M w T := by
  induction T with
  | zero =>
    have : t = 0 := by omega
    subst this; simp [maxWorkPos, initCfg]
  | succ T ih =>
    rcases Nat.eq_or_lt_of_le ht with rfl | hlt
    · exact le_max_right _ _
    · exact le_trans (ih (by omega)) (le_max_left _ _)

/-- Some step `t ≤ T` attains `maxWorkPos M w T`. -/
theorem exists_eq_maxWorkPos {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (w : List α) (T : ℕ) : ∃ t ≤ T, (runCfg M w t).workPos = maxWorkPos M w T := by
  induction T with
  | zero => exact ⟨0, le_refl 0, by simp [maxWorkPos, initCfg]⟩
  | succ T ih =>
    rcases le_total (maxWorkPos M w T) (runCfg M w (T + 1)).workPos with hle | hle
    · exact ⟨T + 1, le_refl _, by rw [maxWorkPos, max_eq_right hle]⟩
    · obtain ⟨t, ht, heq⟩ := ih
      exact ⟨t, by omega, by rw [maxWorkPos, max_eq_left hle, heq]⟩

/-- Discrete intermediate-value lemma: if `workPos` reaches at least `k` at step `t`, then it hits
`k` exactly at some step `t' ≤ t`. -/
theorem exists_workPos_eq_of_le {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (w : List α) {t k : ℕ} (hk : k ≤ (runCfg M w t).workPos) :
    ∃ t' ≤ t, (runCfg M w t').workPos = k := by
  induction t with
  | zero =>
    have hk0 : k = 0 := by simpa [initCfg] using hk
    exact ⟨0, le_refl 0, by simp [initCfg, hk0]⟩
  | succ t ih =>
    rcases Nat.eq_or_lt_of_le hk with heq | hlt
    · exact ⟨t + 1, le_refl _, heq.symm⟩
    · have hstep := runCfg_workPos_succ_le M w t
      have hle : k ≤ (runCfg M w t).workPos := by omega
      obtain ⟨t', ht', heq⟩ := ih hle
      exact ⟨t', by omega, heq⟩

/-- Because the work head starts at `0` and moves by at most `1` per step, the set of distinct
visited work-tape cells up to step `T` is exactly `Finset.range (maxWorkPos M w T + 1)`. -/
theorem visitedCells_eq_range {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (w : List α) (T : ℕ) : visitedCells M w T = Finset.range (maxWorkPos M w T + 1) := by
  ext k
  simp only [visitedCells, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact Nat.lt_succ_of_le (workPos_le_maxWorkPos M w (by omega))
  · intro hk
    obtain ⟨t, ht, heq⟩ := exists_eq_maxWorkPos M w T
    have hle : k ≤ (runCfg M w t).workPos := by omega
    obtain ⟨t', ht', heq'⟩ := exists_workPos_eq_of_le M w hle
    exact ⟨t', by omega, heq'⟩

/-- Exact cardinality of the distinct work-tape cells visited during steps `0..T`. -/
theorem visitedCells_card {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (w : List α) (T : ℕ) : (visitedCells M w T).card = maxWorkPos M w T + 1 := by
  rw [visitedCells_eq_range, Finset.card_range]

/-- Predicate asserting that `M` on input `w` uses at most `s` distinct work-tape cells
(equivalently, every visited work-tape cell index is strictly below `s`). -/
def UsesAtMostSpace {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (w : List α) (s : ℕ) : Prop :=
  ∀ t : ℕ, (runCfg M w t).workPos < s

/-- Predicate asserting that `M` on input `w` visits work-tape cell `k` at some step. -/
def ReachesCell {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (w : List α) (k : ℕ) : Prop :=
  ∃ t : ℕ, (runCfg M w t).workPos = k

/-- Failing `UsesAtMostSpace M w s` implies reaching work-tape cell `s` exactly. -/
theorem reachesCell_of_not_usesAtMostSpace {α Q Γ : Type} [DecidableEq Q]
    {M : OfflineSpaceTM α Q Γ} {w : List α} {s : ℕ} (h : ¬ UsesAtMostSpace M w s) :
    ReachesCell M w s := by
  unfold UsesAtMostSpace at h
  push Not at h
  obtain ⟨t, ht⟩ := h
  obtain ⟨t', _, heq⟩ := exists_workPos_eq_of_le M w ht
  exact ⟨t', heq⟩

/-- Reaching cell `s` contradicts `UsesAtMostSpace M w s`. -/
theorem not_usesAtMostSpace_of_reachesCell {α Q Γ : Type} [DecidableEq Q]
    {M : OfflineSpaceTM α Q Γ} {w : List α} {s : ℕ} (h : ReachesCell M w s) :
    ¬ UsesAtMostSpace M w s := by
  intro hu
  obtain ⟨t, ht⟩ := h
  have := hu t
  omega

/-- `UsesAtMostSpace M w s` is equivalent to `(visitedCells M w T).card ≤ s` for all `T`. -/
theorem usesAtMostSpace_iff_visitedCells {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (w : List α) (s : ℕ) : UsesAtMostSpace M w s ↔ ∀ T, (visitedCells M w T).card ≤ s := by
  constructor
  · intro h T
    rw [visitedCells_card]
    obtain ⟨t, _, heq⟩ := exists_eq_maxWorkPos M w T
    have := h t
    omega
  · intro h t
    have hc := h t
    rw [visitedCells_card] at hc
    have hle := workPos_le_maxWorkPos M w (le_refl t)
    omega

/-- Monotonicity of `UsesAtMostSpace` in the space bound `s`. -/
theorem usesAtMostSpace_mono {α Q Γ : Type} [DecidableEq Q] {M : OfflineSpaceTM α Q Γ}
    {w : List α} {s₁ s₂ : ℕ} (h : UsesAtMostSpace M w s₁) (hle : s₁ ≤ s₂) :
    UsesAtMostSpace M w s₂ :=
  fun t => lt_of_lt_of_le (h t) hle

/-- Exact number of distinct work-tape cells visited by `M` on `w` when the run is space-bounded
(defaulting to `0` if space is unbounded). -/
noncomputable def workSpace {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (w : List α) : ℕ := by
  classical
  exact if h : ∃ s, UsesAtMostSpace M w s then Nat.find h else 0

/-- Every halting computation is space-bounded. -/
theorem halts_implies_space_bounded {α Q Γ : Type} [DecidableEq Q] {M : OfflineSpaceTM α Q Γ}
    {w : List α} (h : Halts M w) : ∃ s, UsesAtMostSpace M w s := by
  obtain ⟨T, hT⟩ := h
  refine ⟨maxWorkPos M w T + 1, fun t => ?_⟩
  rcases le_total t T with hle | hle
  · exact Nat.lt_succ_of_le (workPos_le_maxWorkPos M w hle)
  · rw [runCfg_eq_of_isHalting M w hT hle]
    exact Nat.lt_succ_of_le (workPos_le_maxWorkPos M w (le_refl T))

/-- For any space-bounded run (in particular any halting run), `UsesAtMostSpace M w s` holds iff
`workSpace M w ≤ s`. -/
theorem usesAtMostSpace_iff_workSpace_le {α Q Γ : Type} [DecidableEq Q] {M : OfflineSpaceTM α Q Γ}
    {w : List α} (hb : ∃ s, UsesAtMostSpace M w s) (s : ℕ) :
    UsesAtMostSpace M w s ↔ workSpace M w ≤ s := by
  classical
  simp only [workSpace, hb, ↓reduceDIte]
  constructor
  · exact fun hs => Nat.find_min' hb hs
  · exact fun hle => usesAtMostSpace_mono (Nat.find_spec hb) hle

/-- For any space-bounded run, `workSpace M w ≥ 1` because cell `0` is always visited at step `0`. -/
theorem one_le_workSpace {α Q Γ : Type} [DecidableEq Q] {M : OfflineSpaceTM α Q Γ} {w : List α}
    (hb : ∃ s, UsesAtMostSpace M w s) : 1 ≤ workSpace M w := by
  have hs := (usesAtMostSpace_iff_workSpace_le hb (workSpace M w)).2 (le_refl _)
  have h0 := hs 0
  simp [initCfg] at h0
  omega

/-- `M` accepts `w` within space bound `S |w|` (`workSpace M w ≤ S |w|`). -/
def AcceptsInSpace {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (S : ℕ → ℕ) (w : List α) : Prop :=
  Accepts M w ∧ UsesAtMostSpace M w (S w.length)

/-- `AcceptsInSpace M S w` implies `workSpace M w ≤ S w.length`. -/
theorem workSpace_le_of_acceptsInSpace {α Q Γ : Type} [DecidableEq Q] {M : OfflineSpaceTM α Q Γ}
    {S : ℕ → ℕ} {w : List α} (h : AcceptsInSpace M S w) : workSpace M w ≤ S w.length :=
  (usesAtMostSpace_iff_workSpace_le ⟨S w.length, h.2⟩ (S w.length)).1 h.2

/-- Strong (every-input halting) space bound: `M` halts and uses at most `S |w|` work-tape cells
on every input `w`. -/
def RunsInSpace {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ) (S : ℕ → ℕ) : Prop :=
  ∀ w : List α, Halts M w ∧ UsesAtMostSpace M w (S w.length)

/-- Deterministic off-line space class `DSPACE(S)` under the strong halting space convention. -/
def InDSPACE {α : Type} (S : ℕ → ℕ) (L : List α → Prop) : Prop :=
  ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
    (M : OfflineSpaceTM α Q Γ), RunsInSpace M S ∧ ∀ w, Accepts M w ↔ L w

/-! ## Section 3: Linear Space Compression Theorem -/

/-- Control state of the `c`-cell block-compressed simulator `compressTM M c hc`. -/
inductive CompState (Q : Type) (c : ℕ) : Type
  | init
  | run (q : Q) (off : Fin c)
  | checkLeft (q : Q)
  | acc
  | rej
  deriving DecidableEq

/-- Work-tape symbol of the `c`-cell block-compressed simulator: untouched blank, left-edge
sentinel at cell `0`, or a packed `c`-tuple of cells from `M`. -/
inductive CompTapeSym (Γ : Type) (c : ℕ) : Type
  | blank
  | leftMarker
  | block (f : Fin c → Γ)

/-- Equivalence packaging `CompState Q c` as a sum type for `Fintype`. -/
def compStateEquiv (Q : Type) (c : ℕ) : CompState Q c ≃ Unit ⊕ (Q × Fin c) ⊕ Q ⊕ Bool where
  toFun
    | .init => .inl ()
    | .run q off => .inr (.inl (q, off))
    | .checkLeft q => .inr (.inr (.inl q))
    | .acc => .inr (.inr (.inr true))
    | .rej => .inr (.inr (.inr false))
  invFun
    | .inl () => .init
    | .inr (.inl (q, off)) => .run q off
    | .inr (.inr (.inl q)) => .checkLeft q
    | .inr (.inr (.inr true)) => .acc
    | .inr (.inr (.inr false)) => .rej
  left_inv s := by cases s <;> rfl
  right_inv s := by
    rcases s with u | (⟨q, off⟩ | (q | b))
    · cases u; rfl
    · rfl
    · rfl
    · cases b <;> rfl

instance instFintypeCompState (Q : Type) (c : ℕ) [Fintype Q] : Fintype (CompState Q c) :=
  Fintype.ofEquiv _ (compStateEquiv Q c).symm

/-- Equivalence packaging `CompTapeSym Γ c` as a sum type for `Fintype`. -/
def compTapeSymEquiv (Γ : Type) (c : ℕ) : CompTapeSym Γ c ≃ Bool ⊕ (Fin c → Γ) where
  toFun
    | .blank => .inl false
    | .leftMarker => .inl true
    | .block f => .inr f
  invFun
    | .inl false => .blank
    | .inl true => .leftMarker
    | .inr f => .block f
  left_inv s := by cases s <;> rfl
  right_inv s := by
    rcases s with b | f
    · cases b <;> rfl
    · rfl

instance instFintypeCompTapeSym (Γ : Type) (c : ℕ) [Fintype Γ] : Fintype (CompTapeSym Γ c) :=
  Fintype.ofEquiv _ (compTapeSymEquiv Γ c).symm

instance instDecidableEqCompTapeSym (Γ : Type) (c : ℕ) [DecidableEq Γ] :
    DecidableEq (CompTapeSym Γ c) :=
  (compTapeSymEquiv Γ c).decidableEq

/-- Lifts a state `q` of `M` and block offset `off` into `CompState Q c`, routing halting states
directly to `.acc` and `.rej`. -/
def liftCompQ {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ) (c : ℕ)
    (q : Q) (off : Fin c) : CompState Q c :=
  if q = M.accept then .acc
  else if q = M.reject then .rej
  else .run q off

/-- Unpacks a `CompTapeSym Γ c` into a `c`-tuple of `M`-symbols (with `blank` and `leftMarker`
defaulting to the all-blank block). -/
def readCompBlock {α Q Γ : Type} (M : OfflineSpaceTM α Q Γ) (c : ℕ) :
    CompTapeSym Γ c → (Fin c → Γ)
  | .block f => f
  | .blank => fun _ => M.blank
  | .leftMarker => fun _ => M.blank

/-- Transition function of the `c`-tuple block-compressed machine `compressTM M c hc`. -/
def compressStep {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ) (c : ℕ) (hc : 0 < c) :
    CompState Q c → InputSym α → CompTapeSym Γ c →
      CompState Q c × Dir × CompTapeSym Γ c × Dir
  | .init, _, _ =>
      (liftCompQ M c M.start ⟨0, hc⟩, .stay, .leftMarker, .right)
  | .acc, _, g => (.acc, .stay, g, .stay)
  | .rej, _, g => (.rej, .stay, g, .stay)
  | .checkLeft q, _, .leftMarker =>
      (liftCompQ M c q ⟨0, hc⟩, .stay, .leftMarker, .right)
  | .checkLeft q, _, g =>
      (liftCompQ M c q ⟨c - 1, Nat.sub_lt hc Nat.one_pos⟩, .stay, g, .stay)
  | .run q off, a, g =>
      let blk := readCompBlock M c g
      let res := M.step q a (blk off)
      let q' := res.1
      let dIn := res.2.1
      let g' := res.2.2.1
      let dWork := res.2.2.2
      let blk' := Function.update blk off g'
      match dWork with
      | .stay => (liftCompQ M c q' off, dIn, .block blk', .stay)
      | .right =>
          if hlt : off.1 + 1 < c then
            (liftCompQ M c q' ⟨off.1 + 1, hlt⟩, dIn, .block blk', .stay)
          else
            (liftCompQ M c q' ⟨0, hc⟩, dIn, .block blk', .right)
      | .left =>
          if hpos : 0 < off.1 then
            (liftCompQ M c q' ⟨off.1 - 1, by omega⟩, dIn, .block blk', .stay)
          else
            (.checkLeft q', dIn, .block blk', .left)

/-- The `c`-tuple block-compressed simulator of `M` (`c ≥ 1`). -/
def compressTM {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ) (c : ℕ) (hc : 0 < c) :
    OfflineSpaceTM α (CompState Q c) (CompTapeSym Γ c) where
  start := .init
  accept := .acc
  reject := .rej
  blank := .blank
  step := compressStep M c hc
  accept_ne_reject := fun h => by cases h

/-- Simulation invariant linking a configuration `cfg` of `M` to its packed configuration `cfg'`
in `compressTM M c hc`. -/
def CompressInv {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ) (c : ℕ) (hc : 0 < c)
    (cfg : Cfg M) (cfg' : Cfg (compressTM M c hc)) : Prop :=
  cfg'.inPos = cfg.inPos ∧
  cfg'.workPos = cfg.workPos / c + 1 ∧
  cfg'.state = liftCompQ M c cfg.state ⟨cfg.workPos % c, Nat.mod_lt _ hc⟩ ∧
  cfg'.tape 0 = .leftMarker ∧
  (∀ k : ℕ, cfg'.tape (k + 1) ≠ .leftMarker) ∧
  (∀ k : ℕ, readCompBlock M c (cfg'.tape (k + 1)) = fun j : Fin c => cfg.tape (c * k + j.1))

private lemma liftCompQ_eq_acc {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ) (c : ℕ)
    (q : Q) (off : Fin c) : liftCompQ M c q off = .acc ↔ q = M.accept := by
  unfold liftCompQ
  split_ifs with h1 h2
  · simp [h1]
  · exact ⟨(fun h => nomatch h), fun h => absurd h h1⟩
  · exact ⟨(fun h => nomatch h), fun h => absurd h h1⟩

private lemma liftCompQ_eq_rej {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ) (c : ℕ)
    (q : Q) (off : Fin c) : liftCompQ M c q off = .rej ↔ q = M.reject := by
  unfold liftCompQ
  split_ifs with h1 h2
  · exact ⟨(fun h => nomatch h), fun h => absurd (h1.symm.trans h) M.accept_ne_reject⟩
  · simp [h2]
  · exact ⟨(fun h => nomatch h), fun h => absurd h h2⟩

private lemma liftCompQ_isHalting {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (c : ℕ) (hc : 0 < c) (q : Q) (off : Fin c) :
    (compressTM M c hc).isHalting (liftCompQ M c q off) ↔ M.isHalting q := by
  simp only [OfflineSpaceTM.isHalting, compressTM, liftCompQ_eq_acc, liftCompQ_eq_rej]

private lemma compressInv_step1 {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (c : ℕ) (hc : 0 < c) (w : List α) :
    CompressInv M c hc (runCfg M w 0) (runCfg (compressTM M c hc) w 1) := by
  have h1 : runCfg (compressTM M c hc) w 1 =
      { state := liftCompQ M c M.start ⟨0, hc⟩
        inPos := 0
        workPos := 1
        tape := Function.update (fun _ => .blank) 0 .leftMarker } := by
    simp [runCfg, stepCfg, initCfg, OfflineSpaceTM.isHalting, compressTM, compressStep,
      moveInput, moveWork]
  rw [h1]
  refine ⟨rfl, by simp [initCfg], by simp [initCfg], by simp [Function.update_self], ?_, ?_⟩
  · intro k; dsimp only; rw [Function.update_of_ne (Nat.succ_ne_zero k)]; intro h; cases h
  · intro k; funext j; dsimp only; rw [Function.update_of_ne (Nat.succ_ne_zero k)]; rfl

private lemma compress_tape_update {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (c : ℕ) (hc : 0 < c) {cfg : Cfg M} {cfg' : Cfg (compressTM M c hc)}
    (hinv : CompressInv M c hc cfg cfg') (g' : Γ) :
    let off : Fin c := ⟨cfg.workPos % c, Nat.mod_lt _ hc⟩
    let blk := readCompBlock M c (cfg'.tape (cfg.workPos / c + 1))
    let tape' := Function.update cfg'.tape (cfg.workPos / c + 1)
      (.block (Function.update blk off g'))
    tape' 0 = .leftMarker ∧
    (∀ k : ℕ, tape' (k + 1) ≠ .leftMarker) ∧
    (∀ k : ℕ, readCompBlock M c (tape' (k + 1)) =
      fun j : Fin c => Function.update cfg.tape cfg.workPos g' (c * k + j.1)) := by
  obtain ⟨_, _, _, h0, hne, hblk⟩ := hinv
  refine ⟨?_, ?_, ?_⟩
  · rw [Function.update_of_ne (Nat.succ_ne_zero _).symm]; exact h0
  · intro k
    by_cases hk : k = cfg.workPos / c
    · subst hk; rw [Function.update_self]; intro h; cases h
    · have hk1 : k + 1 ≠ cfg.workPos / c + 1 := by omega
      rw [Function.update_of_ne hk1]; exact hne k
  · intro k
    funext j
    by_cases hk : k = cfg.workPos / c
    · subst hk
      rw [Function.update_self]
      dsimp only [readCompBlock]
      by_cases hj : j.1 = cfg.workPos % c
      · have hjeq : j = ⟨cfg.workPos % c, Nat.mod_lt _ hc⟩ := Fin.ext hj
        have hpos : c * (cfg.workPos / c) + j.1 = cfg.workPos := by
          rw [hj]; exact Nat.div_add_mod cfg.workPos c
        rw [hpos, hjeq, Function.update_self, Function.update_self]
      · have hjne : j ≠ ⟨cfg.workPos % c, Nat.mod_lt _ hc⟩ := fun h => hj (congrArg Fin.val h)
        have hpos : c * (cfg.workPos / c) + j.1 ≠ cfg.workPos := by
          intro heq
          have := congrArg (· % c) heq
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt j.2] at this
          exact hj this
        rw [Function.update_of_ne hjne, Function.update_of_ne hpos]
        exact congrFun (hblk (cfg.workPos / c)) j
    · have hk1 : k + 1 ≠ cfg.workPos / c + 1 := by omega
      have hpos : c * k + j.1 ≠ cfg.workPos := by
        intro heq
        have := congrArg (· / c) heq
        rw [Nat.mul_add_div hc, Nat.div_eq_of_lt j.2, Nat.add_zero] at this
        exact hk this
      rw [Function.update_of_ne hk1, Function.update_of_ne hpos]
      exact congrFun (hblk k) j

private lemma div_mod_add_one_lt {p c : ℕ} (h : p % c + 1 < c) :
    (p + 1) / c = p / c ∧ (p + 1) % c = p % c + 1 := by
  have hc : 0 < c := by omega
  have h1 : p + 1 = c * (p / c) + (p % c + 1) := by
    have := Nat.div_add_mod p c; omega
  constructor
  · calc (p + 1) / c = (c * (p / c) + (p % c + 1)) / c := by rw [h1]
      _ = p / c + (p % c + 1) / c := Nat.mul_add_div hc _ _
      _ = p / c := by rw [Nat.div_eq_of_lt h, Nat.add_zero]
  · calc (p + 1) % c = (c * (p / c) + (p % c + 1)) % c := by rw [h1]
      _ = (p % c + 1) % c := Nat.mul_add_mod _ _ _
      _ = p % c + 1 := Nat.mod_eq_of_lt h

private lemma div_mod_add_one_eq {p c : ℕ} (hc : 0 < c) (h : ¬ p % c + 1 < c) :
    (p + 1) / c = p / c + 1 ∧ (p + 1) % c = 0 := by
  have hlt := Nat.mod_lt p hc
  have hmod : p % c + 1 = c := by omega
  have h1 : p + 1 = c * (p / c + 1) := by
    have := Nat.div_add_mod p c
    calc p + 1 = c * (p / c) + (p % c + 1) := by omega
      _ = c * (p / c) + c := by rw [hmod]
      _ = c * (p / c + 1) := by rw [Nat.mul_succ]
  constructor
  · rw [h1, Nat.mul_div_cancel_left _ hc]
  · rw [h1, Nat.mul_mod_right]

private lemma div_mod_sub_one_pos {p c : ℕ} (hc : 0 < c) (h : 0 < p % c) :
    (p - 1) / c = p / c ∧ (p - 1) % c = p % c - 1 := by
  have hlt := Nat.mod_lt p hc
  have hlt1 : p % c - 1 < c := by omega
  have h1 : p - 1 = c * (p / c) + (p % c - 1) := by
    have := Nat.div_add_mod p c; omega
  constructor
  · calc (p - 1) / c = (c * (p / c) + (p % c - 1)) / c := by rw [h1]
      _ = p / c + (p % c - 1) / c := Nat.mul_add_div hc _ _
      _ = p / c := by rw [Nat.div_eq_of_lt hlt1, Nat.add_zero]
  · calc (p - 1) % c = (c * (p / c) + (p % c - 1)) % c := by rw [h1]
      _ = (p % c - 1) % c := Nat.mul_add_mod _ _ _
      _ = p % c - 1 := Nat.mod_eq_of_lt hlt1

private lemma div_mod_sub_one_zero {p c : ℕ} (hc : 0 < c) (h0 : p % c = 0) (hp : 0 < p / c) :
    (p - 1) / c = p / c - 1 ∧ (p - 1) % c = c - 1 := by
  have hlt1 : c - 1 < c := by omega
  have h1 : p - 1 = c * (p / c - 1) + (c - 1) := by
    have := Nat.div_add_mod p c
    have hmul : c * (p / c) = c * (p / c - 1) + c := by
      conv_lhs => rw [show p / c = (p / c - 1) + 1 by omega, Nat.mul_succ]
    omega
  constructor
  · calc (p - 1) / c = (c * (p / c - 1) + (c - 1)) / c := by rw [h1]
      _ = (p / c - 1) + (c - 1) / c := Nat.mul_add_div hc _ _
      _ = p / c - 1 := by rw [Nat.div_eq_of_lt hlt1, Nat.add_zero]
  · calc (p - 1) % c = (c * (p / c - 1) + (c - 1)) % c := by rw [h1]
      _ = (c - 1) % c := Nat.mul_add_mod _ _ _
      _ = c - 1 := Nat.mod_eq_of_lt hlt1

private lemma compressInv_step {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (c : ℕ) (hc : 0 < c) (w : List α) {cfg : Cfg M} {cfg' : Cfg (compressTM M c hc)}
    (hinv : CompressInv M c hc cfg cfg') :
    (CompressInv M c hc (stepCfg M w cfg) (stepCfg (compressTM M c hc) w cfg') ∧
      (stepCfg (compressTM M c hc) w cfg').workPos ≤ (stepCfg M w cfg).workPos / c + 1) ∨
    (¬ (compressTM M c hc).isHalting (stepCfg (compressTM M c hc) w cfg').state ∧
      (stepCfg (compressTM M c hc) w cfg').workPos ≤ cfg.workPos / c + 1 ∧
      CompressInv M c hc (stepCfg M w cfg)
        (stepCfg (compressTM M c hc) w (stepCfg (compressTM M c hc) w cfg'))) := by
  by_cases hh : M.isHalting cfg.state
  · left
    have hh' : (compressTM M c hc).isHalting cfg'.state := by
      rw [hinv.2.2.1]; exact (liftCompQ_isHalting M c hc _ _).2 hh
    rw [stepCfg_of_isHalting M w hh, stepCfg_of_isHalting (compressTM M c hc) w hh']
    exact ⟨hinv, by rw [hinv.2.1]⟩
  · have hh' : ¬ (compressTM M c hc).isHalting cfg'.state := by
      rw [hinv.2.2.1]; exact mt (liftCompQ_isHalting M c hc _ _).1 hh
    have hq1 : cfg.state ≠ M.accept := fun h => hh (Or.inl h)
    have hq2 : cfg.state ≠ M.reject := fun h => hh (Or.inr h)
    have hst : cfg'.state = .run cfg.state ⟨cfg.workPos % c, Nat.mod_lt _ hc⟩ := by
      rw [hinv.2.2.1]; simp [liftCompQ, hq1, hq2]
    have hsym' : readCompBlock M c (cfg'.tape (cfg.workPos / c + 1))
        ⟨cfg.workPos % c, Nat.mod_lt _ hc⟩ = cfg.tape cfg.workPos := by
      rw [hinv.2.2.2.2.2 (cfg.workPos / c)]
      dsimp only
      rw [Nat.div_add_mod]
    set res := M.step cfg.state (inputSymAt w cfg.inPos) (cfg.tape cfg.workPos) with hres_def
    have htape := compress_tape_update M c hc hinv res.2.2.1
    have hstepM : stepCfg M w cfg =
        { state := res.1
          inPos := moveInput w.length cfg.inPos res.2.1
          workPos := moveWork cfg.workPos res.2.2.2
          tape := Function.update cfg.tape cfg.workPos res.2.2.1 } := by
      simp only [stepCfg, hh, ↓reduceIte, hres_def]
    set blk' := Function.update (readCompBlock M c (cfg'.tape (cfg.workPos / c + 1)))
      ⟨cfg.workPos % c, Nat.mod_lt _ hc⟩ res.2.2.1 with hblk'_def
    have hstepC_gen : stepCfg (compressTM M c hc) w cfg' =
        let res' := compressStep M c hc (.run cfg.state ⟨cfg.workPos % c, Nat.mod_lt _ hc⟩)
          (inputSymAt w cfg.inPos) (cfg'.tape (cfg.workPos / c + 1))
        { state := res'.1
          inPos := moveInput w.length cfg.inPos res'.2.1
          workPos := moveWork (cfg.workPos / c + 1) res'.2.2.2
          tape := Function.update cfg'.tape (cfg.workPos / c + 1) res'.2.2.1 } := by
      simp only [stepCfg, hh', ↓reduceIte]
      simp only [hst, hinv.1, hinv.2.1, compressTM]
    rw [hstepM, hstepC_gen]
    cases hd : res.2.2.2 with
    | stay =>
      left
      have hcs : compressStep M c hc (.run cfg.state ⟨cfg.workPos % c, Nat.mod_lt _ hc⟩)
          (inputSymAt w cfg.inPos) (cfg'.tape (cfg.workPos / c + 1)) =
          (liftCompQ M c res.1 ⟨cfg.workPos % c, Nat.mod_lt _ hc⟩, res.2.1, .block blk', .stay) := by
        simp only [compressStep, hsym', ← hres_def, hd, hblk'_def]
      rw [hcs]
      refine ⟨⟨rfl, rfl, rfl, htape.1, htape.2.1, htape.2.2⟩, le_refl _⟩
    | right =>
      left
      by_cases hlt : cfg.workPos % c + 1 < c
      · obtain ⟨hdiv, hmod⟩ := div_mod_add_one_lt hlt
        have hcs : compressStep M c hc (.run cfg.state ⟨cfg.workPos % c, Nat.mod_lt _ hc⟩)
            (inputSymAt w cfg.inPos) (cfg'.tape (cfg.workPos / c + 1)) =
            (liftCompQ M c res.1 ⟨cfg.workPos % c + 1, hlt⟩, res.2.1, .block blk', .stay) := by
          simp only [compressStep, hsym', ← hres_def, hd, hlt, ↓reduceDIte, hblk'_def]
        rw [hcs]
        refine ⟨⟨rfl, by simp [moveWork, hdiv], ?_, htape.1, htape.2.1, htape.2.2⟩,
          by simp [moveWork, hdiv]⟩
        dsimp only [moveWork]; congr 1; exact Fin.ext hmod.symm
      · obtain ⟨hdiv, hmod⟩ := div_mod_add_one_eq hc hlt
        have hcs : compressStep M c hc (.run cfg.state ⟨cfg.workPos % c, Nat.mod_lt _ hc⟩)
            (inputSymAt w cfg.inPos) (cfg'.tape (cfg.workPos / c + 1)) =
            (liftCompQ M c res.1 ⟨0, hc⟩, res.2.1, .block blk', .right) := by
          simp only [compressStep, hsym', ← hres_def, hd, hlt, ↓reduceDIte, hblk'_def]
        rw [hcs]
        refine ⟨⟨rfl, by simp [moveWork, hdiv], ?_, htape.1, htape.2.1, htape.2.2⟩,
          by simp [moveWork, hdiv]⟩
        dsimp only [moveWork]; congr 1; exact Fin.ext hmod.symm
    | left =>
      by_cases hpos : 0 < cfg.workPos % c
      · left
        obtain ⟨hdiv, hmod⟩ := div_mod_sub_one_pos hc hpos
        have hsub_lt : cfg.workPos % c - 1 < c := by have := Nat.mod_lt cfg.workPos hc; omega
        have hcs : compressStep M c hc (.run cfg.state ⟨cfg.workPos % c, Nat.mod_lt _ hc⟩)
            (inputSymAt w cfg.inPos) (cfg'.tape (cfg.workPos / c + 1)) =
            (liftCompQ M c res.1 ⟨cfg.workPos % c - 1, hsub_lt⟩, res.2.1, .block blk', .stay) := by
          simp only [compressStep, hsym', ← hres_def, hd, hpos, ↓reduceDIte, hblk'_def]
        rw [hcs]
        refine ⟨⟨rfl, by simp [moveWork, hdiv], ?_, htape.1, htape.2.1, htape.2.2⟩,
          by simp [moveWork, hdiv]⟩
        dsimp only [moveWork]; congr 1; exact Fin.ext hmod.symm
      · right
        have hmod0 : cfg.workPos % c = 0 := by omega
        have hcs1 : compressStep M c hc (.run cfg.state ⟨cfg.workPos % c, Nat.mod_lt _ hc⟩)
            (inputSymAt w cfg.inPos) (cfg'.tape (cfg.workPos / c + 1)) =
            (.checkLeft res.1, res.2.1, .block blk', .left) := by
          simp only [compressStep, hsym', ← hres_def, hd, hpos, ↓reduceDIte, hblk'_def]
        rw [hcs1]
        dsimp only [moveWork]
        set tape' := Function.update cfg'.tape (cfg.workPos / c + 1) (.block blk') with htape'_def
        have hmid_nh : ¬ (compressTM M c hc).isHalting (.checkLeft res.1) := by
          simp [OfflineSpaceTM.isHalting, compressTM]
        refine ⟨hmid_nh, Nat.sub_le _ _, ?_⟩
        simp only [stepCfg, hmid_nh, ↓reduceIte]
        simp only [compressTM, Nat.add_sub_cancel]
        by_cases hdiv0 : cfg.workPos / c = 0
        · have hwp0 : cfg.workPos = 0 := by
            have := Nat.div_add_mod cfg.workPos c
            rw [hdiv0, hmod0] at this; omega
          have hcell0 : tape' (cfg.workPos / c) = .leftMarker := by
            rw [hdiv0]; exact htape.1
          have hupd : Function.update tape' (cfg.workPos / c) .leftMarker = tape' := by
            funext k; by_cases hk : k = cfg.workPos / c
            · subst hk; rw [Function.update_self, hcell0]
            · rw [Function.update_of_ne hk]
          rw [hcell0]
          simp only [compressStep, moveInput, moveWork, hupd]
          refine ⟨rfl, ?_, ?_, htape.1, htape.2.1, htape.2.2⟩
          · dsimp only; simp [hwp0]
          · dsimp only; simp [hwp0]
        · have hdivpos : 0 < cfg.workPos / c := Nat.pos_of_ne_zero hdiv0
          obtain ⟨hdiv, hmod⟩ := div_mod_sub_one_zero hc hmod0 hdivpos
          have hnotm : tape' (cfg.workPos / c) ≠ .leftMarker := by
            rw [show cfg.workPos / c = (cfg.workPos / c - 1) + 1 by omega]
            exact htape.2.1 (cfg.workPos / c - 1)
          have hupd : Function.update tape' (cfg.workPos / c) (tape' (cfg.workPos / c)) = tape' := by
            funext k; by_cases hk : k = cfg.workPos / c
            · subst hk; rw [Function.update_self]
            · rw [Function.update_of_ne hk]
          have hcs2 : compressStep M c hc (.checkLeft res.1)
              (inputSymAt w (moveInput w.length cfg.inPos res.2.1)) (tape' (cfg.workPos / c)) =
              (liftCompQ M c res.1 ⟨c - 1, Nat.sub_lt hc Nat.one_pos⟩, .stay,
                tape' (cfg.workPos / c), .stay) := by
            cases htm : tape' (cfg.workPos / c) with
            | leftMarker => exact absurd htm hnotm
            | blank => rfl
            | block _ => rfl
          rw [hcs2]
          simp only [moveInput, moveWork, hupd]
          refine ⟨rfl, ?_, ?_, htape.1, htape.2.1, htape.2.2⟩
          · dsimp only; rw [hdiv]; exact (Nat.sub_add_cancel hdivpos).symm
          · dsimp only; congr 1; exact Fin.ext hmod.symm

/-- Multi-step lockstep correspondence between `M` and `compressTM M c hc`. -/
private lemma compress_schedule {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (c : ℕ) (hc : 0 < c) (w : List α) :
    ∃ f : ℕ → ℕ,
      f 0 = 1 ∧
      (∀ t, f t < f (t + 1)) ∧
      (∀ t, CompressInv M c hc (runCfg M w t) (runCfg (compressTM M c hc) w (f t))) ∧
      (∀ t s', f t < s' → s' < f (t + 1) →
        ¬ (compressTM M c hc).isHalting (runCfg (compressTM M c hc) w s').state ∧
        (runCfg (compressTM M c hc) w s').workPos ≤ (runCfg M w t).workPos / c + 1) := by
  have hstep : ∀ t (n : ℕ), CompressInv M c hc (runCfg M w t) (runCfg (compressTM M c hc) w n) →
      ∃ n', n < n' ∧
        CompressInv M c hc (runCfg M w (t + 1)) (runCfg (compressTM M c hc) w n') ∧
        (∀ s', n < s' → s' < n' →
          ¬ (compressTM M c hc).isHalting (runCfg (compressTM M c hc) w s').state ∧
          (runCfg (compressTM M c hc) w s').workPos ≤ (runCfg M w t).workPos / c + 1) := by
    intro t n hinv
    rcases compressInv_step M c hc w hinv with ⟨h1, _⟩ | ⟨hnh, hwp, h2⟩
    · exact ⟨n + 1, Nat.lt_succ_self n, h1, fun s' hlt1 hlt2 => by omega⟩
    · refine ⟨n + 2, by omega, h2, fun s' hlt1 hlt2 => ?_⟩
      have hs' : s' = n + 1 := by omega
      subst hs'
      exact ⟨hnh, hwp⟩
  let nextPair : ∀ t : ℕ, { n : ℕ // CompressInv M c hc (runCfg M w t)
      (runCfg (compressTM M c hc) w n) } := fun t =>
    Nat.rec ⟨1, compressInv_step1 M c hc w⟩
      (fun k ih =>
        let h := hstep k ih.1 ih.2
        ⟨Classical.choose h, (Classical.choose_spec h).2.1⟩) t
  refine ⟨fun t => (nextPair t).1, rfl, ?_, fun t => (nextPair t).2, ?_⟩
  · intro t
    exact (Classical.choose_spec (hstep t (nextPair t).1 (nextPair t).2)).1
  · intro t s' h1 h2
    exact (Classical.choose_spec (hstep t (nextPair t).1 (nextPair t).2)).2.2 s' h1 h2

/-- `compressTM M c hc` accepts `w` iff `M` accepts `w`. -/
theorem compressTM_accepts_iff {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (c : ℕ) (hc : 0 < c) (w : List α) :
    Accepts (compressTM M c hc) w ↔ Accepts M w := by
  obtain ⟨f, hf0, hfinc, hinv, hmid⟩ := compress_schedule M c hc w
  constructor
  · rintro ⟨s', hs'⟩
    have hpos : 0 < s' := by
      by_contra h0
      have hs0 : s' = 0 := by omega
      subst hs0
      simp [runCfg, initCfg, compressTM] at hs'
    have hge : f 0 ≤ s' := by omega
    -- Find largest `t` with `f t ≤ s'`
    have hbound : ∀ t, t ≤ f t := by
      intro t; induction t with
      | zero => omega
      | succ t ih => have := hfinc t; omega
    have hex : ∃ t, s' < f t := ⟨s' + 1, by have := hbound (s' + 1); omega⟩
    let k := Nat.find hex
    have hk_gt : s' < f k := Nat.find_spec hex
    have hk_pos : 0 < k := by
      by_contra hk0
      have hk_eq : k = 0 := by omega
      rw [hk_eq, hf0] at hk_gt; omega
    let t := k - 1
    have ht_succ : t + 1 = k := by omega
    have hft_le : f t ≤ s' := by
      by_contra hlt
      push Not at hlt
      have := Nat.find_min hex (show t < k by omega)
      exact this hlt
    rcases Nat.eq_or_lt_of_le hft_le with heq | hlt
    · rw [← heq] at hs'
      exact ⟨t, (liftCompQ_eq_acc M c _ _).1 ((hinv t).2.2.1.symm.trans hs')⟩
    · exfalso
      have hnh := (hmid t s' hlt (by rwa [ht_succ])).1
      exact hnh (Or.inl hs')
  · rintro ⟨t, ht⟩
    refine ⟨f t, ?_⟩
    exact (hinv t).2.2.1.trans ((liftCompQ_eq_acc M c _ _).2 ht)

/-- `compressTM M c hc` halts on `w` iff `M` halts on `w`. -/
theorem compressTM_halts_iff {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (c : ℕ) (hc : 0 < c) (w : List α) :
    Halts (compressTM M c hc) w ↔ Halts M w := by
  obtain ⟨f, hf0, hfinc, hinv, hmid⟩ := compress_schedule M c hc w
  constructor
  · rintro ⟨s', hs'⟩
    have hpos : 0 < s' := by
      by_contra h0
      have hs0 : s' = 0 := by omega
      subst hs0
      simp [runCfg, initCfg, OfflineSpaceTM.isHalting, compressTM] at hs'
    have hbound : ∀ t, t ≤ f t := by
      intro t; induction t with
      | zero => omega
      | succ t ih => have := hfinc t; omega
    have hex : ∃ t, s' < f t := ⟨s' + 1, by have := hbound (s' + 1); omega⟩
    let k := Nat.find hex
    have hk_gt : s' < f k := Nat.find_spec hex
    have hk_pos : 0 < k := by
      by_contra hk0
      have hk_eq : k = 0 := by omega
      rw [hk_eq, hf0] at hk_gt; omega
    let t := k - 1
    have ht_succ : t + 1 = k := by omega
    have hft_le : f t ≤ s' := by
      by_contra hlt; push Not at hlt
      exact Nat.find_min hex (show t < k by omega) hlt
    rcases Nat.eq_or_lt_of_le hft_le with heq | hlt
    · rw [← heq] at hs'
      refine ⟨t, (liftCompQ_isHalting M c hc (runCfg M w t).state
        ⟨(runCfg M w t).workPos % c, Nat.mod_lt _ hc⟩).1 ?_⟩
      rwa [← (hinv t).2.2.1]
    · exact absurd hs' (hmid t s' hlt (by rwa [ht_succ])).1
  · rintro ⟨t, ht⟩
    refine ⟨f t, ?_⟩
    rw [(hinv t).2.2.1]
    exact (liftCompQ_isHalting M c hc _ _).2 ht

/-- Space compression bound: if `M` uses at most `s` cells on `w`, then `compressTM M c hc` uses
at most `(s + c - 1) / c + 2` cells (`⌈s / c⌉ + 2`). -/
theorem compressTM_usesAtMostSpace {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (c : ℕ) (hc : 0 < c) (w : List α) {s : ℕ} (hs : UsesAtMostSpace M w s) :
    UsesAtMostSpace (compressTM M c hc) w ((s + c - 1) / c + 2) := by
  obtain ⟨f, hf0, hfinc, hinv, hmid⟩ := compress_schedule M c hc w
  have hs1 : 1 ≤ s := by have := hs 0; simp [initCfg] at this; omega
  have hdiv_bound : ∀ t, (runCfg M w t).workPos / c + 1 < (s + c - 1) / c + 2 := by
    intro t
    have hlt : (runCfg M w t).workPos ≤ s - 1 := by have := hs t; omega
    have hle : (runCfg M w t).workPos / c ≤ (s - 1) / c := Nat.div_le_div_right hlt
    have hle2 : (s - 1) / c ≤ (s + c - 1) / c := Nat.div_le_div_right (by omega)
    omega
  intro s'
  by_cases hs0 : s' = 0
  · subst hs0; simp [runCfg, initCfg]
  · have hbound : ∀ t, t ≤ f t := by
      intro t; induction t with
      | zero => omega
      | succ t ih => have := hfinc t; omega
    have hex : ∃ t, s' < f t := ⟨s' + 1, by have := hbound (s' + 1); omega⟩
    let k := Nat.find hex
    have hk_gt : s' < f k := Nat.find_spec hex
    have hk_pos : 0 < k := by
      by_contra hk0
      have hk_eq : k = 0 := by omega
      rw [hk_eq, hf0] at hk_gt; omega
    let t := k - 1
    have ht_succ : t + 1 = k := by omega
    have hft_le : f t ≤ s' := by
      by_contra hlt; push Not at hlt
      exact Nat.find_min hex (show t < k by omega) hlt
    rcases Nat.eq_or_lt_of_le hft_le with heq | hlt
    · rw [← heq, (hinv t).2.1]
      exact hdiv_bound t
    · have hwp := (hmid t s' hlt (by rwa [ht_succ])).2
      exact lt_of_le_of_lt hwp (hdiv_bound t)

/-- **Stearns–Hartmanis–Lewis Linear Space Compression Theorem (1965):**
For every block factor `c ≥ 1`, any `OfflineSpaceTM` running in space `S(n)` can be simulated by
an equivalent finite-state `OfflineSpaceTM` running in space `⌈S(n) / c⌉ + 2` (and preserving
exact halting and acceptance on every input). -/
theorem shl65_linear_space_compression {α Q Γ : Type} [Fintype Q] [DecidableEq Q]
    [Fintype Γ] [DecidableEq Γ] (M : OfflineSpaceTM α Q Γ) (S : ℕ → ℕ)
    (hRun : RunsInSpace M S) (c : ℕ) (hc : 0 < c) :
    ∃ (Q' Γ' : Type) (_ : Fintype Q') (_ : DecidableEq Q') (_ : Fintype Γ') (_ : DecidableEq Γ')
      (M' : OfflineSpaceTM α Q' Γ'),
      (∀ w, Accepts M' w ↔ Accepts M w) ∧
      (∀ w, Halts M' w ↔ Halts M w) ∧
      RunsInSpace M' (fun n => (S n + c - 1) / c + 2) ∧
      (∀ w, workSpace M' w ≤ (workSpace M w + c - 1) / c + 2) := by
  refine ⟨CompState Q c, CompTapeSym Γ c, inferInstance, inferInstance, inferInstance,
    inferInstance, compressTM M c hc,
    compressTM_accepts_iff M c hc,
    compressTM_halts_iff M c hc,
    fun w => ⟨(compressTM_halts_iff M c hc w).2 (hRun w).1,
      compressTM_usesAtMostSpace M c hc w (hRun w).2⟩,
    fun w => ?_⟩
  have hb : ∃ s, UsesAtMostSpace M w s := ⟨S w.length, (hRun w).2⟩
  have hws : UsesAtMostSpace M w (workSpace M w) :=
    (usesAtMostSpace_iff_workSpace_le hb (workSpace M w)).2 (le_refl _)
  have hcomp := compressTM_usesAtMostSpace M c hc w hws
  exact (usesAtMostSpace_iff_workSpace_le ⟨_, hcomp⟩ _).1 hcomp

/-! ## Section 4: Surface Configurations, Crossing Sequences, and Cut-and-Paste -/

/-- Surface configuration of `M` at work-tape space bound `s`: control state, work head position
in `Fin (s + 2)`, and the `s`-cell work-tape window `Fin s → Γ`. -/
structure SurfaceCfg {α Q Γ : Type} (M : OfflineSpaceTM α Q Γ) (s : ℕ) where
  -- Current control state.
  state : Q
  -- Current work-tape head position in `[0, s + 1]`.
  workPos : Fin (s + 2)
  -- Work-tape contents on cells `0, ..., s - 1`.
  tape : Fin s → Γ

/-- Equivalence packaging `SurfaceCfg M s` as `Q × Fin (s + 2) × (Fin s → Γ)`. -/
def surfaceCfgEquiv {α Q Γ : Type} (M : OfflineSpaceTM α Q Γ) (s : ℕ) :
    SurfaceCfg M s ≃ Q × Fin (s + 2) × (Fin s → Γ) where
  toFun sc := (sc.state, sc.workPos, sc.tape)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeSurfaceCfg {α Q Γ : Type} (M : OfflineSpaceTM α Q Γ) (s : ℕ)
    [Fintype Q] [Fintype Γ] : Fintype (SurfaceCfg M s) :=
  Fintype.ofEquiv _ (surfaceCfgEquiv M s).symm

instance instDecidableEqSurfaceCfg {α Q Γ : Type} (M : OfflineSpaceTM α Q Γ) (s : ℕ)
    [DecidableEq Q] [DecidableEq Γ] : DecidableEq (SurfaceCfg M s) :=
  (surfaceCfgEquiv M s).decidableEq

/-- Exact cardinality of `SurfaceCfg M s`: `|Q| · (s + 2) · |Γ|^s`. -/
theorem card_surfaceCfg {α Q Γ : Type} (M : OfflineSpaceTM α Q Γ) (s : ℕ)
    [Fintype Q] [Fintype Γ] :
    Fintype.card (SurfaceCfg M s) = Fintype.card Q * (s + 2) * (Fintype.card Γ) ^ s := by
  rw [Fintype.card_congr (surfaceCfgEquiv M s)]
  simp [Fintype.card_prod, Fintype.card_fin, Nat.mul_assoc]

/-- Projects a full configuration `cfg` to `SurfaceCfg M s` (clamping `workPos` if `≥ s + 2`). -/
def toSurfaceCfg {α Q Γ : Type} (M : OfflineSpaceTM α Q Γ) (s : ℕ) (cfg : Cfg M) :
    SurfaceCfg M s where
  state := cfg.state
  workPos := if h : cfg.workPos < s + 2 then ⟨cfg.workPos, h⟩ else ⟨s + 1, by omega⟩
  tape := fun k => cfg.tape k.1

/-- Reconstructs a full configuration from an input head position `inPos` and a `SurfaceCfg M s`,
filling cells `≥ s` with `M.blank`. -/
def ofSurfaceCfg {α Q Γ : Type} (M : OfflineSpaceTM α Q Γ) (s : ℕ) (inPos : ℕ)
    (sc : SurfaceCfg M s) : Cfg M where
  state := sc.state
  inPos := inPos
  workPos := sc.workPos.1
  tape := fun k => if h : k < s then sc.tape ⟨k, h⟩ else M.blank

/-- Round-trip reconstruction: if `cfg.workPos < s + 2` and all cells `≥ s` are blank, then
`ofSurfaceCfg` recovers `cfg` exactly from `toSurfaceCfg`. -/
theorem ofSurfaceCfg_toSurfaceCfg {α Q Γ : Type} (M : OfflineSpaceTM α Q Γ) (s : ℕ)
    {cfg : Cfg M} (hwp : cfg.workPos < s + 2) (hblank : ∀ k ≥ s, cfg.tape k = M.blank) :
    ofSurfaceCfg M s cfg.inPos (toSurfaceCfg M s cfg) = cfg := by
  cases cfg with
  | mk st ip wp tp =>
    dsimp only at hwp hblank
    simp only [ofSurfaceCfg, toSurfaceCfg, hwp, ↓reduceDIte]
    congr 1
    funext k
    by_cases hk : k < s
    · simp [hk]
    · simp [hk, hblank k (by omega)]

/-- Two configurations with `workPos < s + 2` and blank cells `≥ s` that have equal
`toSurfaceCfg` share identical `(state, workPos, tape)`. -/
theorem surface_eq_fields {α Q Γ : Type} (M : OfflineSpaceTM α Q Γ) (s : ℕ)
    {c₁ c₂ : Cfg M} (hw₁ : c₁.workPos < s + 2) (hb₁ : ∀ k ≥ s, c₁.tape k = M.blank)
    (hw₂ : c₂.workPos < s + 2) (hb₂ : ∀ k ≥ s, c₂.tape k = M.blank)
    (h : toSurfaceCfg M s c₁ = toSurfaceCfg M s c₂) :
    c₁.state = c₂.state ∧ c₁.workPos = c₂.workPos ∧ c₁.tape = c₂.tape := by
  have h1 := ofSurfaceCfg_toSurfaceCfg M s hw₁ hb₁
  have h2 := ofSurfaceCfg_toSurfaceCfg M s hw₂ hb₂
  rw [← h1, ← h2, h]
  exact ⟨rfl, rfl, rfl⟩

/-- Boolean predicate indicating whether step `t → t + 1` of `M` on `w` crosses boundary `i`
(between input tape cell `i` and cell `i + 1`). -/
def isCrossing {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ) (w : List α)
    (i t : ℕ) : Bool :=
  let p0 := (runCfg M w t).inPos
  let p1 := (runCfg M w (t + 1)).inPos
  (p0 == i && p1 == i + 1) || (p0 == i + 1 && p1 == i)

/-- Ordered list of step indices `t < T` at which `M` on `w` crosses boundary `i`. -/
def crossingTimesUpTo {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ) (w : List α)
    (i T : ℕ) : List ℕ :=
  (List.range T).filter (fun t => isCrossing M w i t)

/-- Crossing sequence at boundary `i` during steps `0..T`: the list of surface configurations
immediately after each crossing `t → t + 1` (`t < T`). -/
def crossingSeqUpTo {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ) (s : ℕ)
    (w : List α) (i T : ℕ) : List (SurfaceCfg M s) :=
  (crossingTimesUpTo M w i T).map (fun t => toSurfaceCfg M s (runCfg M w (t + 1)))

/-- Helper relating `crossingTimesUpTo` at `T + 1` to `T`. -/
theorem crossingTimesUpTo_succ {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (w : List α) (i T : ℕ) :
    crossingTimesUpTo M w i (T + 1) =
      if isCrossing M w i T then crossingTimesUpTo M w i T ++ [T]
      else crossingTimesUpTo M w i T := by
  unfold crossingTimesUpTo
  rw [List.range_succ, List.filter_append]
  cases hc : isCrossing M w i T <;> simp [hc]

/-- Every time `t` in `crossingTimesUpTo M w i T` satisfies `t < T` and `isCrossing M w i t = true`. -/
theorem mem_crossingTimesUpTo {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (w : List α) (i T t : ℕ) :
    t ∈ crossingTimesUpTo M w i T ↔ t < T ∧ isCrossing M w i t = true := by
  simp [crossingTimesUpTo]

/-- `crossingTimesUpTo` is strictly increasing. -/
theorem crossingTimesUpTo_pairwise_lt {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (w : List α) (i T : ℕ) : (crossingTimesUpTo M w i T).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

/-- Alternating-side and region invariant for boundary `i` during steps `0..T`:
1. `(runCfg M w T).inPos ≤ i` iff `(crossingTimesUpTo M w i T).length % 2 = 0`.
2. Even-indexed crossings step `i → i + 1`; odd-indexed crossings step `i + 1 → i`.
3. Every step `t ≤ T` before crossing `0` lies in `≤ i`; every step strictly between
   crossing `m` and crossing `m + 1` (or `T`) stays on the side entered at `m`. -/
theorem crossingTimesUpTo_spec {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (w : List α) (i T : ℕ) :
    let ts := crossingTimesUpTo M w i T
    ((runCfg M w T).inPos ≤ i ↔ ts.length % 2 = 0) ∧
    (∀ (m : ℕ) (hm : m < ts.length),
      (m % 2 = 0 → (runCfg M w ts[m]).inPos = i ∧ (runCfg M w (ts[m] + 1)).inPos = i + 1) ∧
      (m % 2 = 1 → (runCfg M w ts[m]).inPos = i + 1 ∧ (runCfg M w (ts[m] + 1)).inPos = i)) ∧
    (∀ t ≤ T, (∀ m (hm : m < ts.length), t ≤ ts[m]) → (runCfg M w t).inPos ≤ i) ∧
    (∀ (m : ℕ) (hm : m < ts.length) (t : ℕ), ts[m] + 1 ≤ t → t ≤ T →
      (∀ (hm' : m + 1 < ts.length), t ≤ ts[m + 1]) →
      (m % 2 = 0 → i + 1 ≤ (runCfg M w t).inPos) ∧
      (m % 2 = 1 → (runCfg M w t).inPos ≤ i)) := by
  induction T with
  | zero =>
    refine ⟨by simp [crossingTimesUpTo, initCfg], fun m hm => by simp [crossingTimesUpTo] at hm,
      fun t ht _ => by have ht0 : t = 0 := Nat.eq_zero_of_le_zero ht; subst ht0; simp [initCfg],
      fun m hm => by simp [crossingTimesUpTo] at hm⟩
  | succ T ih =>
    rcases ih with ⟨ih_side, ih_cross, ih_init, ih_between⟩
    set ts := crossingTimesUpTo M w i T with hts_def
    have hup := runCfg_inPos_succ_le M w T
    have hdn := runCfg_inPos_le_succ M w T
    have hlt_ts : ∀ m (hm : m < ts.length), ts[m] < T := fun m hm =>
      ((mem_crossingTimesUpTo M w i T ts[m]).1 (List.getElem_mem hm)).1
    by_cases hcr : isCrossing M w i T = true
    · have hts1 : crossingTimesUpTo M w i (T + 1) = ts ++ [T] := by
        rw [crossingTimesUpTo_succ, hcr]; rfl
      have hcr_cases :
          ((runCfg M w T).inPos = i ∧ (runCfg M w (T + 1)).inPos = i + 1) ∨
          ((runCfg M w T).inPos = i + 1 ∧ (runCfg M w (T + 1)).inPos = i) := by
        simp [isCrossing] at hcr; exact hcr
      dsimp only
      rw [hts1]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [List.length_append, List.length_singleton]
        rcases hcr_cases with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · have hev : ts.length % 2 = 0 := ih_side.1 (by omega)
          constructor <;> intro h <;> omega
        · have hodd : ts.length % 2 = 1 := by
            have := mt ih_side.2 (show ¬ (runCfg M w T).inPos ≤ i by omega); omega
          constructor <;> intro h <;> omega
      · intro m hm
        simp only [List.length_append, List.length_singleton] at hm
        by_cases hmlt : m < ts.length
        · simp only [List.getElem_append_left hmlt]
          exact ih_cross m hmlt
        · have hmeq : m = ts.length := by omega
          subst hmeq
          simp only [List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
          rcases hcr_cases with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · have hev : ts.length % 2 = 0 := ih_side.1 (by omega)
            exact ⟨fun _ => ⟨h0, h1⟩, fun h => by omega⟩
          · have hodd : ts.length % 2 = 1 := by
              have := mt ih_side.2 (show ¬ (runCfg M w T).inPos ≤ i by omega); omega
            exact ⟨fun h => by omega, fun _ => ⟨h0, h1⟩⟩
      · intro t ht hall
        have htT : t ≤ T := by
          have := hall ts.length (by simp)
          simpa using this
        exact ih_init t htT (fun m hm => by
          have := hall m (by simp; omega)
          simpa [List.getElem_append_left hm] using this)
      · intro m hm t hlo hhi hnext
        simp only [List.length_append, List.length_singleton] at hm
        by_cases hmlt : m < ts.length
        · simp only [List.getElem_append_left hmlt] at hlo
          have htT : t ≤ T := by
            by_cases hm1 : m + 1 < ts.length
            · have := hnext (by simp; omega)
              simp only [List.getElem_append_left hm1] at this
              exact le_trans this (le_of_lt (hlt_ts (m + 1) hm1))
            · have hmeq : m + 1 = ts.length := by omega
              have := hnext (by simp; omega)
              simpa [hmeq] using this
          exact ih_between m hmlt t hlo htT (fun hm1 => by
            have := hnext (by simp; omega)
            simpa [List.getElem_append_left hm1] using this)
        · have hmeq : m = ts.length := by omega
          subst hmeq
          simp only [List.getElem_append_right (le_refl _), Nat.sub_self,
            List.getElem_singleton] at hlo
          have ht_eq : t = T + 1 := by omega
          subst ht_eq
          rcases hcr_cases with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · have hev : ts.length % 2 = 0 := ih_side.1 (by omega)
            exact ⟨fun _ => by omega, fun h => by omega⟩
          · have hodd : ts.length % 2 = 1 := by
              have := mt ih_side.2 (show ¬ (runCfg M w T).inPos ≤ i by omega); omega
            exact ⟨fun h => by omega, fun _ => by omega⟩
    · have hcrF : isCrossing M w i T = false := Bool.eq_false_iff.2 hcr
      have hts1 : crossingTimesUpTo M w i (T + 1) = ts := by
        rw [crossingTimesUpTo_succ, hcrF]; rfl
      have hsame_side : (runCfg M w (T + 1)).inPos ≤ i ↔ (runCfg M w T).inPos ≤ i := by
        have hnc : ¬ (((runCfg M w T).inPos = i ∧ (runCfg M w (T + 1)).inPos = i + 1) ∨
            ((runCfg M w T).inPos = i + 1 ∧ (runCfg M w (T + 1)).inPos = i)) := by
          intro h
          have : isCrossing M w i T = true := by
            unfold isCrossing
            rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;> rw [h0, h1] <;> simp
          exact hcr this
        constructor <;> intro h <;> omega
      dsimp only
      rw [hts1]
      refine ⟨hsame_side.trans ih_side, ih_cross, ?_, ?_⟩
      · intro t ht hall
        rcases Nat.eq_or_lt_of_le ht with rfl | hlt
        · rw [hsame_side]
          exact ih_init T (le_refl T) (fun m hm => by
            have := hall m hm; have := hlt_ts m hm; omega)
        · exact ih_init t (by omega) hall
      · intro m hm t hlo hhi hnext
        rcases Nat.eq_or_lt_of_le hhi with rfl | hlt
        · have hm_last : ¬ (m + 1 < ts.length) := by
            intro hm1
            have := hnext hm1
            have := hlt_ts (m + 1) hm1
            omega
          have hT := ih_between m hm T (by have := hlt_ts m hm; omega) (le_refl T)
            (fun hm1 => absurd hm1 hm_last)
          constructor
          · intro hev
            have hT' := hT.1 hev
            have := mt hsame_side.1 (show ¬ (runCfg M w T).inPos ≤ i by omega)
            omega
          · intro hodd
            exact hsame_side.2 (hT.2 hodd)
        · exact ih_between m hm t hlo (by omega) hnext

/-- Left-region single-step lockstep: when `cfg.inPos ≤ u.length`, `u ++ x` and `u ++ z` induce
the exact same `stepCfg` (including on a Left-to-Right crossing `u.length → u.length + 1`). -/
theorem stepCfg_append_left {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (u x z : List α) {cfg : Cfg M} (hp : cfg.inPos ≤ u.length) :
    stepCfg M (u ++ z) cfg = stepCfg M (u ++ x) cfg := by
  unfold stepCfg
  split_ifs with hh
  · rfl
  · rw [inputSymAt_append_left u z x hp]
    set res := M.step cfg.state (inputSymAt (u ++ x) cfg.inPos) (cfg.tape cfg.workPos)
    have hmove : moveInput (u ++ z).length cfg.inPos res.2.1 =
        moveInput (u ++ x).length cfg.inPos res.2.1 := by
      cases res.2.1
      · rfl
      · rfl
      · simp [moveInput, List.length_append]; omega
    dsimp only
    rw [hmove]

/-- Left-region multi-step lockstep. -/
theorem iterate_stepCfg_append_left {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (u x z : List α) (cfg : Cfg M) (d : ℕ)
    (h : ∀ r < d, ((stepCfg M (u ++ x))^[r] cfg).inPos ≤ u.length) :
    (stepCfg M (u ++ z))^[d] cfg = (stepCfg M (u ++ x))^[d] cfg := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [ih (fun r hr => h r (by omega))]
    exact stepCfg_append_left M u x z (h d (Nat.lt_succ_self d))

/-- Relation matching two configurations whose `(state, workPos, tape)` are identical and whose
input head positions differ by `Δ₂ - Δ₁` (`cfg₁.inPos + Δ₂ = cfg₂.inPos + Δ₁`). -/
def ShiftInPos {α Q Γ : Type} {M : OfflineSpaceTM α Q Γ} (Δ₁ Δ₂ : ℕ)
    (cfg₁ cfg₂ : Cfg M) : Prop :=
  cfg₁.state = cfg₂.state ∧
  cfg₁.workPos = cfg₂.workPos ∧
  cfg₁.tape = cfg₂.tape ∧
  cfg₁.inPos + Δ₂ = cfg₂.inPos + Δ₁

/-- Right-region single-step lockstep: when `cfg₂.inPos ≥ y.length + 1` and `ShiftInPos u.length
y.length cfg₁ cfg₂`, stepping `u ++ z` and `y ++ z` preserves `ShiftInPos` (including on a
Right-to-Left crossing `y.length + 1 → y.length`). -/
theorem stepCfg_append_right {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (u y z : List α) {cfg₁ cfg₂ : Cfg M}
    (hsh : ShiftInPos u.length y.length cfg₁ cfg₂) (hp : y.length + 1 ≤ cfg₂.inPos) :
    ShiftInPos u.length y.length (stepCfg M (u ++ z) cfg₁) (stepCfg M (y ++ z) cfg₂) := by
  obtain ⟨hst, hwp, htp, hip⟩ := hsh
  let r := cfg₂.inPos - (y.length + 1)
  have hip2 : cfg₂.inPos = y.length + 1 + r := by omega
  have hip1 : cfg₁.inPos = u.length + 1 + r := by omega
  have hsym : inputSymAt (u ++ z) cfg₁.inPos = inputSymAt (y ++ z) cfg₂.inPos := by
    rw [hip1, hip2]; exact inputSymAt_append_right u y z r
  unfold stepCfg
  by_cases hh : M.isHalting cfg₂.state
  · have hh1 : M.isHalting cfg₁.state := by rwa [hst]
    simp only [hh, hh1, ↓reduceIte]
    exact ⟨hst, hwp, htp, hip⟩
  · have hh1 : ¬ M.isHalting cfg₁.state := by rwa [hst]
    simp only [hh, hh1, ↓reduceIte]
    dsimp only [ShiftInPos]
    rw [hst, hwp, htp, hsym]
    refine ⟨rfl, rfl, rfl, ?_⟩
    set d := (M.step cfg₂.state (inputSymAt (y ++ z) cfg₂.inPos) (cfg₂.tape cfg₂.workPos)).2.1
    cases d <;> simp [moveInput, List.length_append, hip1, hip2] <;> omega

/-- Right-region multi-step lockstep. -/
theorem iterate_stepCfg_append_right {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (u y z : List α) (cfg₁ cfg₂ : Cfg M) (d : ℕ)
    (hsh : ShiftInPos u.length y.length cfg₁ cfg₂)
    (h : ∀ r < d, y.length + 1 ≤ ((stepCfg M (y ++ z))^[r] cfg₂).inPos) :
    ShiftInPos u.length y.length ((stepCfg M (u ++ z))^[d] cfg₁)
      ((stepCfg M (y ++ z))^[d] cfg₂) := by
  induction d with
  | zero => exact hsh
  | succ d ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact stepCfg_append_right M u y z (ih (fun r hr => h r (by omega))) (h d (Nat.lt_succ_self d))

/-- **General Two-Word Crossing-Sequence Gluing Theorem (`shl65_crossing_glue`):**
Suppose `M` runs on `w₁ = u ++ x` for `T₁` steps and on `w₂ = y ++ z` for `T₂` steps, staying
strictly below work cell `s` at all steps `< T₁` (resp. `< T₂`), and producing identical crossing
sequences at boundaries `u.length` and `y.length`. Then on the spliced word `w' = u ++ z` there
exists a step count `T'` such that:
1. Every step `t' < T'` on `w'` stays strictly below work cell `s` (and matches the
   `(state, workPos, tape)` of some step `< T₁` of `w₁` or `< T₂` of `w₂`).
2. Every Left-region step `t₁ ≤ T₁` of `w₁` (`inPos ≤ u.length`) is visited identically on `w'`,
   and every Right-region step `t₂ ≤ T₂` of `w₂` (`inPos ≥ y.length + 1`) is visited on `w'`
   with the same `(state, workPos, tape)` (and shifted `inPos`).
3. At `T'`, if the crossing sequence length `k` is even then `runCfg M w' T' = runCfg M w₁ T₁`;
   if `k` is odd then `ShiftInPos u.length y.length (runCfg M w' T') (runCfg M w₂ T₂)`. -/
theorem shl65_crossing_glue {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ) (s : ℕ)
    (u x y z : List α) (T₁ T₂ : ℕ)
    (hsp₁ : ∀ t < T₁, (runCfg M (u ++ x) t).workPos < s)
    (hsp₂ : ∀ t < T₂, (runCfg M (y ++ z) t).workPos < s)
    (hcs : crossingSeqUpTo M s (u ++ x) u.length T₁ =
           crossingSeqUpTo M s (y ++ z) y.length T₂) :
    let k := (crossingTimesUpTo M (u ++ x) u.length T₁).length
    ∃ T' : ℕ,
      (∀ t' < T', (runCfg M (u ++ z) t').workPos < s) ∧
      (∀ t₁ ≤ T₁, (runCfg M (u ++ x) t₁).inPos ≤ u.length →
        ∃ t' ≤ T', runCfg M (u ++ z) t' = runCfg M (u ++ x) t₁) ∧
      (∀ t₂ ≤ T₂, y.length + 1 ≤ (runCfg M (y ++ z) t₂).inPos →
        ∃ t' ≤ T', ShiftInPos u.length y.length (runCfg M (u ++ z) t') (runCfg M (y ++ z) t₂)) ∧
      (k % 2 = 0 → runCfg M (u ++ z) T' = runCfg M (u ++ x) T₁) ∧
      (k % 2 = 1 → ShiftInPos u.length y.length (runCfg M (u ++ z) T') (runCfg M (y ++ z) T₂)) := by
  set ts₁ := crossingTimesUpTo M (u ++ x) u.length T₁ with hts₁_def
  set ts₂ := crossingTimesUpTo M (y ++ z) y.length T₂ with hts₂_def
  have hlen : ts₁.length = ts₂.length := by
    have := congrArg List.length hcs
    simpa [crossingSeqUpTo, hts₁_def, hts₂_def] using this
  have hspec₁ := crossingTimesUpTo_spec M (u ++ x) u.length T₁
  have hspec₂ := crossingTimesUpTo_spec M (y ++ z) y.length T₂
  dsimp only at hspec₁ hspec₂
  rw [← hts₁_def] at hspec₁
  rw [← hts₂_def] at hspec₂
  have hts₁_lt : ∀ m (hm : m < ts₁.length), ts₁[m] < T₁ := fun m hm =>
    ((mem_crossingTimesUpTo M (u ++ x) u.length T₁ ts₁[m]).1 (List.getElem_mem hm)).1
  have hts₂_lt : ∀ m (hm : m < ts₂.length), ts₂[m] < T₂ := fun m hm =>
    ((mem_crossingTimesUpTo M (y ++ z) y.length T₂ ts₂[m]).1 (List.getElem_mem hm)).1
  have hts₁_mono : ∀ m₁ m₂ (h1 : m₁ < ts₁.length) (h2 : m₂ < ts₁.length),
      m₁ < m₂ → ts₁[m₁] < ts₁[m₂] := by
    intro m₁ m₂ h1 h2 hlt
    exact List.pairwise_iff_getElem.1 (crossingTimesUpTo_pairwise_lt M (u ++ x) u.length T₁)
      m₁ m₂ h1 h2 hlt
  have hts₂_mono : ∀ m₁ m₂ (h1 : m₁ < ts₂.length) (h2 : m₂ < ts₂.length),
      m₁ < m₂ → ts₂[m₁] < ts₂[m₂] := by
    intro m₁ m₂ h1 h2 hlt
    exact List.pairwise_iff_getElem.1 (crossingTimesUpTo_pairwise_lt M (y ++ z) y.length T₂)
      m₁ m₂ h1 h2 hlt
  have hwp₁_le : ∀ t ≤ T₁, (runCfg M (u ++ x) t).workPos < s + 2 := by
    intro t ht
    rcases Nat.eq_or_lt_of_le ht with rfl | hlt
    · cases t with
      | zero => simp [initCfg]
      | succ T =>
        have hstep := runCfg_workPos_succ_le M (u ++ x) T
        have hprev := hsp₁ T (Nat.lt_succ_self T)
        omega
    · have := hsp₁ t hlt; omega
  have hwp₂_le : ∀ t ≤ T₂, (runCfg M (y ++ z) t).workPos < s + 2 := by
    intro t ht
    rcases Nat.eq_or_lt_of_le ht with rfl | hlt
    · cases t with
      | zero => simp [initCfg]
      | succ T =>
        have hstep := runCfg_workPos_succ_le M (y ++ z) T
        have hprev := hsp₂ T (Nat.lt_succ_self T)
        omega
    · have := hsp₂ t hlt; omega
  have hsurf_eq : ∀ (m : ℕ) (hm₁ : m < ts₁.length) (hm₂ : m < ts₂.length),
      (runCfg M (u ++ x) (ts₁[m] + 1)).state = (runCfg M (y ++ z) (ts₂[m] + 1)).state ∧
      (runCfg M (u ++ x) (ts₁[m] + 1)).workPos = (runCfg M (y ++ z) (ts₂[m] + 1)).workPos ∧
      (runCfg M (u ++ x) (ts₁[m] + 1)).tape = (runCfg M (y ++ z) (ts₂[m] + 1)).tape := by
    intro m hm₁ hm₂
    have hget : (crossingSeqUpTo M s (u ++ x) u.length T₁)[m]'(by simpa [crossingSeqUpTo] using hm₁) =
        (crossingSeqUpTo M s (y ++ z) y.length T₂)[m]'(by simpa [crossingSeqUpTo] using hm₂) := by
      simp [hcs]
    simp only [crossingSeqUpTo, List.getElem_map] at hget
    have hlt1 := hts₁_lt m hm₁
    have hlt2 := hts₂_lt m hm₂
    exact surface_eq_fields M s
      (hwp₁_le (ts₁[m] + 1) (by omega))
      (fun k hk => runCfg_tape_blank_of_lt M (u ++ x) (fun t' ht' => hsp₁ t' (by omega)) hk)
      (hwp₂_le (ts₂[m] + 1) (by omega))
      (fun k hk => runCfg_tape_blank_of_lt M (y ++ z) (fun t' ht' => hsp₂ t' (by omega)) hk)
      hget
  -- Induct on completed crossings `m ≤ ts₁.length`
  have hphase : ∀ (m : ℕ) (hm_le : m ≤ ts₁.length),
      ∃ t' : ℕ,
        (∀ r < t', (runCfg M (u ++ z) r).workPos < s) ∧
        (∀ t₁, (∀ (hpos : 0 < m), t₁ ≤ ts₁[m - 1]'(by omega)) →
          (m = 0 → False) →
          (runCfg M (u ++ x) t₁).inPos ≤ u.length →
          ∃ r ≤ t', runCfg M (u ++ z) r = runCfg M (u ++ x) t₁) ∧
        (∀ t₂, (∀ (hpos : 0 < m), t₂ ≤ ts₂[m - 1]'(by omega)) →
          (m = 0 → False) →
          y.length + 1 ≤ (runCfg M (y ++ z) t₂).inPos →
          ∃ r ≤ t', ShiftInPos u.length y.length (runCfg M (u ++ z) r) (runCfg M (y ++ z) t₂)) ∧
        (m = 0 → runCfg M (u ++ z) t' = runCfg M (u ++ x) 0) ∧
        (∀ (hpos : 0 < m), m % 2 = 0 →
          runCfg M (u ++ z) t' = runCfg M (u ++ x) (ts₁[m - 1]'(by omega) + 1)) ∧
        (∀ (hpos : 0 < m), m % 2 = 1 →
          ShiftInPos u.length y.length (runCfg M (u ++ z) t')
            (runCfg M (y ++ z) (ts₂[m - 1]'(by omega) + 1))) := by
    intro m hm_le
    induction m with
    | zero =>
      refine ⟨0, fun r hr => by omega,
        fun _ _ h0 _ => absurd rfl h0,
        fun _ _ h0 _ => absurd rfl h0,
        fun _ => rfl,
        fun hpos => by omega,
        fun hpos => by omega⟩
    | succ m ih =>
      obtain ⟨t'₀, hsp₀, hL₀, hR₀, hzero₀, heven₀, hodd₀⟩ := ih (by omega)
      have hm₁ : m < ts₁.length := by omega
      have hm₂ : m < ts₂.length := by omega
      by_cases hmev : m % 2 = 0
      · -- Phase `m` is a Left phase in `u ++ x` ending with crossing `ts₁[m] → ts₁[m] + 1`
        let start₁ : ℕ := if hpos : 0 < m then ts₁[m - 1]'(by omega) + 1 else 0
        have hstart_eq : runCfg M (u ++ z) t'₀ = runCfg M (u ++ x) start₁ := by
          by_cases hpos : 0 < m
          · simp only [start₁, hpos, ↓reduceDIte]
            exact heven₀ hpos hmev
          · have hm0 : m = 0 := by omega
            subst hm0; exact hzero₀ rfl
        have hstart_le : start₁ ≤ ts₁[m] := by
          by_cases hpos : 0 < m
          · simp only [start₁, hpos, ↓reduceDIte]
            have := hts₁_mono (m - 1) m (by omega) hm₁ (by omega)
            omega
          · simp [start₁, hpos]
        let dur := ts₁[m] + 1 - start₁
        have hdur_pos : 0 < dur := by omega
        have hleft_all : ∀ d < dur, (runCfg M (u ++ x) (start₁ + d)).inPos ≤ u.length := by
          intro d hd
          by_cases hpos : 0 < m
          · simp only [start₁, hpos, ↓reduceDIte]
            have hd' : ts₁[m - 1] + 1 + d ≤ ts₁[m] := by
              simp only [dur, start₁, hpos, ↓reduceDIte] at hd; omega
            have hprev_odd : (m - 1) % 2 = 1 := by omega
            have hstep := (hspec₁.2.2.2 (m - 1) (by omega) (ts₁[m - 1] + 1 + d) (by omega)
              (by have := hts₁_lt m hm₁; omega)
              (fun hm' => by
                have hidx : m - 1 + 1 = m := by omega
                simp only [hidx]
                omega)).2 hprev_odd
            exact hstep
          · have hm0 : m = 0 := by omega
            subst hm0
            simp only [start₁, Nat.lt_irrefl, ↓reduceDIte, Nat.zero_add]
            exact hspec₁.2.2.1 d (by have := hts₁_lt 0 hm₁; omega) (fun k hk => by
              cases k with
              | zero => omega
              | succ k => exact le_trans (by omega) (le_of_lt (hts₁_mono 0 (k + 1) hm₁ hk (by omega))))
        have hlock : ∀ d ≤ dur, runCfg M (u ++ z) (t'₀ + d) = runCfg M (u ++ x) (start₁ + d) := by
          intro d hd
          rw [← stepCfg_iterate_runCfg, hstart_eq, ← stepCfg_iterate_runCfg]
          exact iterate_stepCfg_append_left M u x z (runCfg M (u ++ x) start₁) d (fun r hr => by
            rw [stepCfg_iterate_runCfg]; exact hleft_all r (by omega))
        refine ⟨t'₀ + dur, ?_, ?_, ?_, fun h => by omega, fun _ h => by omega, ?_⟩
        · intro r hr
          rcases lt_or_ge r t'₀ with hlt | hge
          · exact hsp₀ r hlt
          · have hr' : r = t'₀ + (r - t'₀) := by omega
            rw [hr', hlock (r - t'₀) (by omega)]
            have hlt₁ : start₁ + (r - t'₀) < T₁ := by have := hts₁_lt m hm₁; omega
            exact hsp₁ _ hlt₁
        · intro t₁ hle _ hin
          have ht₁_le : t₁ ≤ ts₁[m] := by simpa using hle (Nat.succ_pos m)
          rcases lt_or_ge t₁ start₁ with hlt | hge
          · have hpos : 0 < m := by
              by_contra hp; simp [start₁, hp] at hlt
            obtain ⟨r, hr, heq⟩ := hL₀ t₁ (fun _ => by
              simp only [start₁, hpos, ↓reduceDIte] at hlt; omega) (by omega) hin
            exact ⟨r, by omega, heq⟩
          · refine ⟨t'₀ + (t₁ - start₁), by omega, ?_⟩
            rw [hlock (t₁ - start₁) (by omega), show start₁ + (t₁ - start₁) = t₁ by omega]
        · intro t₂ hle _ hin
          have ht₂_le : t₂ ≤ ts₂[m] := by simpa using hle (Nat.succ_pos m)
          by_cases hpos : 0 < m
          · have ht₂_prev : t₂ ≤ ts₂[m - 1]'(by omega) := by
              by_contra hgt
              push Not at hgt
              have hprev_odd : (m - 1) % 2 = 1 := by omega
              have hle_in := (hspec₂.2.2.2 (m - 1) (by omega) t₂ (by omega)
                (by have := hts₂_lt m hm₂; omega)
                (fun hm' => by
                  have hidx : m - 1 + 1 = m := by omega
                  simp only [hidx]; exact ht₂_le)).2 hprev_odd
              omega
            obtain ⟨r, hr, hsh⟩ := hR₀ t₂ (fun _ => ht₂_prev) (by omega) hin
            exact ⟨r, by omega, hsh⟩
          · exfalso
            have hm0 : m = 0 := by omega
            subst hm0
            have hle_in := hspec₂.2.2.1 t₂ (by have := hts₂_lt 0 hm₂; omega) (fun k hk => by
              cases k with
              | zero => exact ht₂_le
              | succ k => exact le_trans ht₂_le (le_of_lt (hts₂_mono 0 (k + 1) hm₂ hk (by omega))))
            omega
        · intro _ _
          have hend : runCfg M (u ++ z) (t'₀ + dur) = runCfg M (u ++ x) (ts₁[m] + 1) := by
            rw [hlock dur (le_refl dur), show start₁ + dur = ts₁[m] + 1 by omega]
          rw [hend]
          obtain ⟨hst, hwp, htp⟩ := hsurf_eq m hm₁ hm₂
          have hip₁ := ((hspec₁.2.1 m hm₁).1 hmev).2
          have hip₂ := ((hspec₂.2.1 m hm₂).1 hmev).2
          exact ⟨hst, hwp, htp, by simp only [Nat.add_sub_cancel]; omega⟩
      · -- Phase `m` is a Right phase in `y ++ z` ending with crossing `ts₂[m] → ts₂[m] + 1`
        have hmodd : m % 2 = 1 := by omega
        have hpos : 0 < m := by omega
        let start₂ := ts₂[m - 1]'(by omega) + 1
        have hstart_sh : ShiftInPos u.length y.length (runCfg M (u ++ z) t'₀)
            (runCfg M (y ++ z) start₂) := hodd₀ hpos hmodd
        have hstart_le : start₂ ≤ ts₂[m] := by
          have := hts₂_mono (m - 1) m (by omega) hm₂ (by omega); omega
        let dur := ts₂[m] + 1 - start₂
        have hright_all : ∀ d < dur, y.length + 1 ≤ (runCfg M (y ++ z) (start₂ + d)).inPos := by
          intro d hd
          have hprev_ev : (m - 1) % 2 = 0 := by omega
          exact (hspec₂.2.2.2 (m - 1) (by omega) (start₂ + d) (by omega)
            (by have := hts₂_lt m hm₂; omega)
            (fun hm' => by
              have hidx : m - 1 + 1 = m := by omega
              simp only [hidx]; omega)).1 hprev_ev
        have hlock : ∀ d ≤ dur,
            ShiftInPos u.length y.length (runCfg M (u ++ z) (t'₀ + d))
              (runCfg M (y ++ z) (start₂ + d)) := by
          intro d hd
          rw [← stepCfg_iterate_runCfg, ← stepCfg_iterate_runCfg]
          exact iterate_stepCfg_append_right M u y z (runCfg M (u ++ z) t'₀)
            (runCfg M (y ++ z) start₂) d hstart_sh (fun r hr => by
              rw [stepCfg_iterate_runCfg]; exact hright_all r (by omega))
        refine ⟨t'₀ + dur, ?_, ?_, ?_, fun h => by omega, ?_, fun _ h => by omega⟩
        · intro r hr
          rcases lt_or_ge r t'₀ with hlt | hge
          · exact hsp₀ r hlt
          · have hr' : r = t'₀ + (r - t'₀) := by omega
            have hsh := hlock (r - t'₀) (by omega)
            rw [hr', hsh.2.1]
            have hlt₂ : start₂ + (r - t'₀) < T₂ := by have := hts₂_lt m hm₂; omega
            exact hsp₂ _ hlt₂
        · intro t₁ hle _ hin
          have ht₁_le : t₁ ≤ ts₁[m] := by simpa using hle (Nat.succ_pos m)
          have ht₁_prev : t₁ ≤ ts₁[m - 1]'(by omega) := by
            by_contra hgt; push Not at hgt
            have hprev_ev : (m - 1) % 2 = 0 := by omega
            have hge_in := (hspec₁.2.2.2 (m - 1) (by omega) t₁ (by omega)
              (by have := hts₁_lt m hm₁; omega)
              (fun hm' => by
                have hidx : m - 1 + 1 = m := by omega
                simp only [hidx]; exact ht₁_le)).1 hprev_ev
            omega
          obtain ⟨r, hr, heq⟩ := hL₀ t₁ (fun _ => ht₁_prev) (by omega) hin
          exact ⟨r, by omega, heq⟩
        · intro t₂ hle _ hin
          have ht₂_le : t₂ ≤ ts₂[m] := by simpa using hle (Nat.succ_pos m)
          rcases lt_or_ge t₂ start₂ with hlt | hge
          · obtain ⟨r, hr, hsh⟩ := hR₀ t₂ (fun _ => by omega) (by omega) hin
            exact ⟨r, by omega, hsh⟩
          · refine ⟨t'₀ + (t₂ - start₂), by omega, ?_⟩
            have hsh := hlock (t₂ - start₂) (by omega)
            rwa [show start₂ + (t₂ - start₂) = t₂ by omega] at hsh
        · intro _ _
          have hend := hlock dur (le_refl dur)
          rw [show start₂ + dur = ts₂[m] + 1 by omega] at hend
          obtain ⟨hst, hwp, htp⟩ := hsurf_eq m hm₁ hm₂
          have hip₁ := ((hspec₁.2.1 m hm₁).2 hmodd).2
          have hip₂ := ((hspec₂.2.1 m hm₂).2 hmodd).2
          cases hcfg1 : runCfg M (u ++ z) (t'₀ + dur) with
          | mk st1 ip1 wp1 tp1 =>
            cases hcfg2 : runCfg M (u ++ x) (ts₁[m] + 1) with
            | mk st2 ip2 wp2 tp2 =>
              rw [hcfg1] at hend
              rw [hcfg2] at hst hwp htp hip₁
              dsimp only [ShiftInPos] at hend
              dsimp only at hst hwp htp hip₁ hip₂
              simp only [Nat.add_sub_cancel]
              rw [hcfg2]
              congr 1
              · exact hend.1.trans hst.symm
              · omega
              · exact hend.2.1.trans hwp.symm
              · exact hend.2.2.1.trans htp.symm
  -- Finish the final tail segment after all `k = ts₁.length` crossings
  obtain ⟨t'k, hspk, hLk, hRk, hzerok, hevenk, hoddk⟩ := hphase ts₁.length (le_refl _)
  by_cases hkev : ts₁.length % 2 = 0
  · -- Tail runs in the Left region of `u ++ x` up to `T₁`
    let start₁ : ℕ := if hpos : 0 < ts₁.length then ts₁[ts₁.length - 1]'(by omega) + 1 else 0
    have hstart_eq : runCfg M (u ++ z) t'k = runCfg M (u ++ x) start₁ := by
      by_cases hpos : 0 < ts₁.length
      · simp only [start₁, hpos, ↓reduceDIte]
        exact hevenk hpos hkev
      · have hk0 : ts₁.length = 0 := by omega
        simp only [start₁, hpos, ↓reduceDIte]
        exact hzerok hk0
    have hstart_le : start₁ ≤ T₁ := by
      by_cases hpos : 0 < ts₁.length
      · simp only [start₁, hpos, ↓reduceDIte]
        have := hts₁_lt (ts₁.length - 1) (by omega); omega
      · simp [start₁, hpos]
    let dur := T₁ - start₁
    have hleft_all : ∀ d < dur, (runCfg M (u ++ x) (start₁ + d)).inPos ≤ u.length := by
      intro d hd
      by_cases hpos : 0 < ts₁.length
      · simp only [start₁, hpos, ↓reduceDIte]
        have hd' : ts₁[ts₁.length - 1] + 1 + d ≤ T₁ := by
          simp only [dur, start₁, hpos, ↓reduceDIte] at hd; omega
        have hprev_odd : (ts₁.length - 1) % 2 = 1 := by omega
        exact (hspec₁.2.2.2 (ts₁.length - 1) (by omega) _ (by omega) (by omega)
          (fun hm' => by omega)).2 hprev_odd
      · have hk0 : ts₁.length = 0 := by omega
        simp only [start₁, hpos, ↓reduceDIte, Nat.zero_add]
        exact hspec₁.2.2.1 d (by omega) (fun m hm => by omega)
    have hlock : ∀ d ≤ dur, runCfg M (u ++ z) (t'k + d) = runCfg M (u ++ x) (start₁ + d) := by
      intro d hd
      rw [← stepCfg_iterate_runCfg, hstart_eq, ← stepCfg_iterate_runCfg]
      exact iterate_stepCfg_append_left M u x z (runCfg M (u ++ x) start₁) d (fun r hr => by
        rw [stepCfg_iterate_runCfg]; exact hleft_all r (by omega))
    refine ⟨t'k + dur, ?_, ?_, ?_, ?_, fun h => by omega⟩
    · intro r hr
      rcases lt_or_ge r t'k with hlt | hge
      · exact hspk r hlt
      · rw [show r = t'k + (r - t'k) by omega, hlock (r - t'k) (by omega)]
        exact hsp₁ _ (by omega)
    · intro t₁ ht₁ hin
      rcases lt_or_ge t₁ start₁ with hlt | hge
      · have hpos : 0 < ts₁.length := by
          by_contra hp; simp [start₁, hp] at hlt
        obtain ⟨r, hr, heq⟩ := hLk t₁ (fun _ => by
          simp only [start₁, hpos, ↓reduceDIte] at hlt; omega) (by omega) hin
        exact ⟨r, by omega, heq⟩
      · refine ⟨t'k + (t₁ - start₁), by omega, ?_⟩
        rw [hlock (t₁ - start₁) (by omega), show start₁ + (t₁ - start₁) = t₁ by omega]
    · intro t₂ ht₂ hin
      by_cases hpos : 0 < ts₁.length
      · have ht₂_prev : t₂ ≤ ts₂[ts₁.length - 1]'(by omega) := by
          by_contra hgt; push Not at hgt
          have hprev_odd : (ts₁.length - 1) % 2 = 1 := by omega
          have hle_in := (hspec₂.2.2.2 (ts₁.length - 1) (by omega) t₂ (by omega) ht₂
            (fun hm' => by omega)).2 hprev_odd
          omega
        obtain ⟨r, hr, hsh⟩ := hRk t₂ (fun _ => ht₂_prev) (by omega) hin
        exact ⟨r, by omega, hsh⟩
      · exfalso
        have hk0 : ts₂.length = 0 := by omega
        have hle_in := hspec₂.2.2.1 t₂ ht₂ (fun m hm => by omega)
        omega
    · intro _
      rw [hlock dur (le_refl dur), show start₁ + dur = T₁ by omega]
  · -- Tail runs in the Right region of `y ++ z` up to `T₂`
    have hkodd : ts₁.length % 2 = 1 := by omega
    have hpos : 0 < ts₁.length := by omega
    let start₂ := ts₂[ts₁.length - 1]'(by omega) + 1
    have hstart_sh : ShiftInPos u.length y.length (runCfg M (u ++ z) t'k)
        (runCfg M (y ++ z) start₂) := hoddk hpos hkodd
    have hstart_le : start₂ ≤ T₂ := by
      have := hts₂_lt (ts₁.length - 1) (by omega); omega
    let dur := T₂ - start₂
    have hright_all : ∀ d < dur, y.length + 1 ≤ (runCfg M (y ++ z) (start₂ + d)).inPos := by
      intro d hd
      have hprev_ev : (ts₁.length - 1) % 2 = 0 := by omega
      exact (hspec₂.2.2.2 (ts₁.length - 1) (by omega) _ (by omega) (by omega)
        (fun hm' => by omega)).1 hprev_ev
    have hlock : ∀ d ≤ dur,
        ShiftInPos u.length y.length (runCfg M (u ++ z) (t'k + d))
          (runCfg M (y ++ z) (start₂ + d)) := by
      intro d hd
      rw [← stepCfg_iterate_runCfg, ← stepCfg_iterate_runCfg]
      exact iterate_stepCfg_append_right M u y z (runCfg M (u ++ z) t'k)
        (runCfg M (y ++ z) start₂) d hstart_sh (fun r hr => by
          rw [stepCfg_iterate_runCfg]; exact hright_all r (by omega))
    refine ⟨t'k + dur, ?_, ?_, ?_, fun h => by omega, ?_⟩
    · intro r hr
      rcases lt_or_ge r t'k with hlt | hge
      · exact hspk r hlt
      · have hsh := hlock (r - t'k) (by omega)
        rw [show r = t'k + (r - t'k) by omega, hsh.2.1]
        exact hsp₂ _ (by omega)
    · intro t₁ ht₁ hin
      have ht₁_prev : t₁ ≤ ts₁[ts₁.length - 1]'(by omega) := by
        by_contra hgt; push Not at hgt
        have hprev_ev : (ts₁.length - 1) % 2 = 0 := by omega
        have hge_in := (hspec₁.2.2.2 (ts₁.length - 1) (by omega) t₁ (by omega) ht₁
          (fun hm' => by omega)).1 hprev_ev
        omega
      obtain ⟨r, hr, heq⟩ := hLk t₁ (fun _ => ht₁_prev) (by omega) hin
      exact ⟨r, by omega, heq⟩
    · intro t₂ ht₂ hin
      rcases lt_or_ge t₂ start₂ with hlt | hge
      · obtain ⟨r, hr, hsh⟩ := hRk t₂ (fun _ => by omega) (by omega) hin
        exact ⟨r, by omega, hsh⟩
      · refine ⟨t'k + (t₂ - start₂), by omega, ?_⟩
        have hsh := hlock (t₂ - start₂) (by omega)
        rwa [show start₂ + (t₂ - start₂) = t₂ by omega] at hsh
    · intro _
      have hsh := hlock dur (le_refl dur)
      rwa [show start₂ + dur = T₂ by omega] at hsh

/-- **Fundamental Crossing-Sequence Cut-and-Paste Lemma (`shl65_crossing_cut_and_paste`):**
If `w = u ++ v ++ z` has an accepting computation in `T` steps within space `s` whose crossing
sequences at boundaries `|u|` and `|u ++ v|` coincide, then excising the middle subword `v` to
form `w' = u ++ z` preserves acceptance and never exceeds space `s`. -/
theorem shl65_crossing_cut_and_paste {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (s : ℕ) (u v z : List α) (T : ℕ)
    (hacc : (runCfg M (u ++ v ++ z) T).state = M.accept)
    (hsp : UsesAtMostSpace M (u ++ v ++ z) s)
    (hcs : crossingSeqUpTo M s (u ++ v ++ z) u.length T =
           crossingSeqUpTo M s (u ++ v ++ z) (u ++ v).length T) :
    Accepts M (u ++ z) ∧ UsesAtMostSpace M (u ++ z) s := by
  have hw_eq : u ++ v ++ z = u ++ (v ++ z) := List.append_assoc u v z
  have hsp1 : ∀ t < T, (runCfg M (u ++ (v ++ z)) t).workPos < s := fun t _ => by
    rw [← hw_eq]; exact hsp t
  have hsp2 : ∀ t < T, (runCfg M ((u ++ v) ++ z) t).workPos < s := fun t _ => hsp t
  have hcs' : crossingSeqUpTo M s (u ++ (v ++ z)) u.length T =
      crossingSeqUpTo M s ((u ++ v) ++ z) (u ++ v).length T := by
    rwa [← hw_eq]
  obtain ⟨T', hsp', _, _, hev, hodd⟩ :=
    shl65_crossing_glue M s u (v ++ z) (u ++ v) z T T hsp1 hsp2 hcs'
  have hacc' : (runCfg M (u ++ z) T').state = M.accept := by
    rcases Nat.mod_two_eq_zero_or_one
        (crossingTimesUpTo M (u ++ (v ++ z)) u.length T).length with h | h
    · rw [hev h, ← hw_eq]; exact hacc
    · rw [(hodd h).1]; exact hacc
  have hwpT' : (runCfg M (u ++ z) T').workPos < s := by
    rcases Nat.mod_two_eq_zero_or_one
        (crossingTimesUpTo M (u ++ (v ++ z)) u.length T).length with h | h
    · rw [hev h, ← hw_eq]; exact hsp T
    · rw [(hodd h).2.1]; exact hsp T
  refine ⟨⟨T', hacc'⟩, fun t => ?_⟩
  rcases lt_or_ge t T' with hlt | hge
  · exact hsp' t hlt
  · rw [runCfg_eq_of_isHalting M (u ++ z) (Or.inl hacc') hge]
    exact hwpT'

/-- **Crossing-Sequence Pumping (Repetition) Lemma (`shl65_crossing_repeat`):**
Under the same matching crossing-sequence hypothesis at boundaries `|u|` and `|u ++ v|` of
`w = u ++ v ++ z`, repeating the middle subword `v` to form `u ++ v ++ v ++ z` also preserves
acceptance and never exceeds space `s`. -/
theorem shl65_crossing_repeat {α Q Γ : Type} [DecidableEq Q] (M : OfflineSpaceTM α Q Γ)
    (s : ℕ) (u v z : List α) (T : ℕ)
    (hacc : (runCfg M (u ++ v ++ z) T).state = M.accept)
    (hsp : UsesAtMostSpace M (u ++ v ++ z) s)
    (hcs : crossingSeqUpTo M s (u ++ v ++ z) u.length T =
           crossingSeqUpTo M s (u ++ v ++ z) (u ++ v).length T) :
    Accepts M (u ++ v ++ v ++ z) ∧ UsesAtMostSpace M (u ++ v ++ v ++ z) s := by
  have hw_eq : u ++ v ++ z = u ++ (v ++ z) := List.append_assoc u v z
  have hsp1 : ∀ t < T, (runCfg M ((u ++ v) ++ z) t).workPos < s := fun t _ => hsp t
  have hsp2 : ∀ t < T, (runCfg M (u ++ (v ++ z)) t).workPos < s := fun t _ => by
    rw [← hw_eq]; exact hsp t
  have hcs' : crossingSeqUpTo M s ((u ++ v) ++ z) (u ++ v).length T =
      crossingSeqUpTo M s (u ++ (v ++ z)) u.length T := by
    rw [← hw_eq]; exact hcs.symm
  obtain ⟨T', hsp', _, _, hev, hodd⟩ :=
    shl65_crossing_glue M s (u ++ v) z u (v ++ z) T T hsp1 hsp2 hcs'
  have hword : (u ++ v) ++ (v ++ z) = u ++ v ++ v ++ z := by
    simp [List.append_assoc]
  rw [hword] at hsp' hev hodd
  have hacc' : (runCfg M (u ++ v ++ v ++ z) T').state = M.accept := by
    rcases Nat.mod_two_eq_zero_or_one
        (crossingTimesUpTo M ((u ++ v) ++ z) (u ++ v).length T).length with h | h
    · rw [hev h]; exact hacc
    · rw [(hodd h).1, ← hw_eq]; exact hacc
  have hwpT' : (runCfg M (u ++ v ++ v ++ z) T').workPos < s := by
    rcases Nat.mod_two_eq_zero_or_one
        (crossingTimesUpTo M ((u ++ v) ++ z) (u ++ v).length T).length with h | h
    · rw [hev h]; exact hsp T
    · rw [(hodd h).2.1, ← hw_eq]; exact hsp T
  refine ⟨⟨T', hacc'⟩, fun t => ?_⟩
  rcases lt_or_ge t T' with hlt | hge
  · exact hsp' t hlt
  · rw [runCfg_eq_of_isHalting M (u ++ v ++ v ++ z) (Or.inl hacc') hge]
    exact hwpT'

end PNP.SHL65OfflineSpaceTMCore
