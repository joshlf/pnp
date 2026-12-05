/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Computability.DFA
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Range

/-!
# Deterministic Muller Automata and `ω`-Automaton Foundations (McNaughton 1966)

This module establishes the foundational definitions and structural theorems for finite automata
reading infinite `ω`-words `ℕ → α`, following Robert McNaughton's landmark 1966 paper
(*Testing and generating infinite sequences by a finite automaton*, Information and Control
9(5):521–530, `doi:10.1016/s0019-9958(66)80013-x`).

## Main Definitions and Results

1. **Infinite words and infinity sets (`OmegaWord`, `slice`, `dropWord`, `omegaConcat`,
   `omegaPower`, `omegaCatLang`, `infSet`):**
   - Exact characterization `mem_infSet : q ∈ infSet r ↔ ∀ N, ∃ k ≥ N, r k = q`.
   - Nonemptiness (`infSet_nonempty`) and finite stabilization time
     (`infSet_stabilizes : ∃ N, ∀ k ≥ N, r k ∈ infSet r`).
   - Shift invariance (`infSet_shift`) and functoriality under state maps (`infSet_map`).
2. **Concrete `ω`-automaton models:**
   - Deterministic Muller (`DMA`), Deterministic Büchi (`DBW`), Deterministic Co-Büchi (`DCA`),
     Deterministic Parity (`DPA`, min-priority even convention), Deterministic Rabin (`DRA`),
     Deterministic Streett (`DSA`), and Nondeterministic Büchi (`NBW`) automata, together with
     their existential language classes `IsDMARecognizable`, `IsDBWRecognizable`,
     `IsDCARecognizable`, `IsDPARecognizable`, `IsDRARecognizable`, `IsDSARecognizable`, and
     `IsNBWRecognizable`.
3. **Boolean algebra closure of `DMA`:**
   - `dmaCompl` (table complement), `dmaUnion`, `dmaInter`, `dmaSymmDiff`, `dmaEmpty`, `dmaUniv`,
     and finite unions `isDMARecognizable_biUnion`.
4. **Exact constructive embeddings into `DMA`:**
   - `dbwToDMA`, `dcaToDMA`, `dpaToDMA`, `draToDMA`, and `dsaToDMA`.
5. **Exact `DMA → NBW` simulation (`dmaToNBW`):**
   - Nondeterministically guesses a stabilization time and an accepting table entry `F ∈ A.table`,
     confines the subsequent deterministic run to `F`, and sweeps through every state in `F`
     infinitely often.
-/

namespace PNP
namespace McN66DeterministicMullerCore

/-- An infinite `ω`-word over alphabet `α`. -/
abbrev OmegaWord (α : Type) := ℕ → α

/-- A language of infinite `ω`-words over alphabet `α`. -/
abbrev OmegaLang (α : Type) := Set (OmegaWord α)

/-- Finite contiguous factor `w[i .. j)` of an `ω`-word `w`. -/
def slice {α : Type} (w : OmegaWord α) (i j : ℕ) : List α :=
  (List.range (j - i)).map (fun k => w (i + k))

/-- Length of `slice w i j` is `j - i`. -/
@[simp] theorem slice_length {α : Type} (w : OmegaWord α) (i j : ℕ) :
    (slice w i j).length = j - i := by
  simp [slice]

/-- A degenerate slice `slice w i i` is empty. -/
@[simp] theorem slice_self {α : Type} (w : OmegaWord α) (i : ℕ) :
    slice w i i = [] := by
  simp [slice]

/-- Extending a slice by one symbol appends `w j` at the end. -/
theorem slice_succ {α : Type} (w : OmegaWord α) {i j : ℕ} (h : i ≤ j) :
    slice w i (j + 1) = slice w i j ++ [w j] := by
  have hsub : j + 1 - i = (j - i) + 1 := by omega
  simp only [slice, hsub, List.range_succ, List.map_append, List.map_singleton]
  have hadd : i + (j - i) = j := by omega
  rw [hadd]

/-- Adjacent slices concatenate cleanly when `i ≤ j ≤ k`. -/
theorem slice_append {α : Type} (w : OmegaWord α) {i j k : ℕ} (hij : i ≤ j) (hjk : j ≤ k) :
    slice w i j ++ slice w j k = slice w i k := by
  induction k with
  | zero =>
      have hi : i = 0 := by omega
      have hj : j = 0 := by omega
      subst hi; subst hj; simp
  | succ k ih =>
      by_cases hjk' : j ≤ k
      · rw [slice_succ w hjk', ← List.append_assoc, ih hjk', slice_succ w (by omega)]
      · have hjeq : j = k + 1 := by omega
        subst hjeq; simp

/-- Suffix of an `ω`-word obtained by dropping the first `n` symbols. -/
def dropWord {α : Type} (w : OmegaWord α) (n : ℕ) : OmegaWord α :=
  fun k => w (n + k)

/-- Slicing a dropped word shifts both endpoints by `n`. -/
theorem slice_dropWord {α : Type} (w : OmegaWord α) (n i j : ℕ) :
    slice (dropWord w n) i j = slice w (n + i) (n + j) := by
  have hsub : n + j - (n + i) = j - i := by omega
  simp only [slice, dropWord, hsub]
  refine List.map_congr_left ?_
  intro k _
  congr 1
  omega

/-- Prepending a finite word `u` to an `ω`-word `w`. -/
def omegaConcat {α : Type} (u : List α) (w : OmegaWord α) : OmegaWord α :=
  fun k => if h : k < u.length then u[k] else w (k - u.length)

/-- Slicing the prefix of `omegaConcat u w` of length `u.length` recovers `u`. -/
theorem slice_omegaConcat_prefix {α : Type} (u : List α) (w : OmegaWord α) :
    slice (omegaConcat u w) 0 u.length = u := by
  refine List.ext_getElem ?_ ?_
  · simp
  · intro i h1 h2
    simp only [slice, List.getElem_map, List.getElem_range, Nat.zero_add, omegaConcat]
    simp [h2]

/-- Dropping `u.length` symbols from `omegaConcat u w` recovers `w`. -/
theorem dropWord_omegaConcat {α : Type} (u : List α) (w : OmegaWord α) :
    dropWord (omegaConcat u w) u.length = w := by
  funext k
  simp only [dropWord, omegaConcat]
  have hnot : ¬ (u.length + k < u.length) := by omega
  simp [hnot]

/-- A periodic `ω`-word repeating a nonempty finite word `c`. -/
def periodicWord {α : Type} (c : List α) (hc : 0 < c.length) : OmegaWord α :=
  fun k => c[k % c.length]'(Nat.mod_lt k hc)

/-- Concatenation of a finite-word language `U` with an `ω`-language `L`. -/
def omegaCatLang {α : Type} (U : Set (List α)) (L : OmegaLang α) : OmegaLang α :=
  {w | ∃ n : ℕ, slice w 0 n ∈ U ∧ dropWord w n ∈ L}

/-- Infinite `ω`-power `V^ω` of a finite-word language `V` via strictly increasing cutpoints. -/
def omegaPower {α : Type} (V : Set (List α)) : OmegaLang α :=
  {w | ∃ f : ℕ → ℕ, f 0 = 0 ∧ StrictMono f ∧ ∀ k, slice w (f k) (f (k + 1)) ∈ V}

/-! ### Infinity Sets of Infinite Runs -/

/-- Predicate stating that state `q` occurs infinitely often along run `r`. -/
def occursInfOften {Q : Type} (r : ℕ → Q) (q : Q) : Prop :=
  ∀ N : ℕ, ∃ k ≥ N, r k = q

/-- The finite set of states occurring infinitely often along an infinite run `r`. -/
noncomputable def infSet {Q : Type} [Fintype Q] (r : ℕ → Q) : Finset Q := by
  classical
  exact Finset.univ.filter (occursInfOften r)

/-- Exact membership characterization of `infSet r`. -/
theorem mem_infSet {Q : Type} [Fintype Q] {r : ℕ → Q} {q : Q} :
    q ∈ infSet r ↔ ∀ N : ℕ, ∃ k ≥ N, r k = q := by
  classical
  simp [infSet, occursInfOften]

/-- Every infinite run in a finite state space eventually remains inside `infSet r`. -/
theorem infSet_stabilizes {Q : Type} [Fintype Q] (r : ℕ → Q) :
    ∃ N : ℕ, ∀ k ≥ N, r k ∈ infSet r := by
  classical
  let out : Finset Q := Finset.univ.filter (fun q => q ∉ infSet r)
  have hbound : ∀ q : Q, ∃ N : ℕ, q ∉ infSet r → ∀ k ≥ N, r k ≠ q := by
    intro q
    by_cases hq : q ∈ infSet r
    · exact ⟨0, fun h => False.elim (h hq)⟩
    · rw [mem_infSet] at hq
      push Not at hq
      obtain ⟨N, hN⟩ := hq
      exact ⟨N, fun _ => hN⟩
  choose f hf using hbound
  refine ⟨out.sup f, fun k hk => ?_⟩
  by_contra hnot
  have hmem : r k ∈ out := by simp [out, hnot]
  have hle : f (r k) ≤ out.sup f := Finset.le_sup (f := f) hmem
  exact hf (r k) hnot k (le_trans hle hk) rfl

/-- Any infinite run in a nonempty finite state space has a nonempty infinity set. -/
theorem infSet_nonempty {Q : Type} [Fintype Q] [Nonempty Q] (r : ℕ → Q) :
    (infSet r).Nonempty := by
  obtain ⟨N, hN⟩ := infSet_stabilizes r
  exact ⟨r N, hN N (le_refl N)⟩

/-- Shifting a run by a finite offset `m` leaves its infinity set unchanged. -/
theorem infSet_shift {Q : Type} [Fintype Q] (r : ℕ → Q) (m : ℕ) :
    infSet (fun k => r (m + k)) = infSet r := by
  ext q
  simp only [mem_infSet]
  constructor
  · intro h N
    obtain ⟨k, hk, hq⟩ := h N
    exact ⟨m + k, by omega, hq⟩
  · intro h N
    obtain ⟨k, hk, hq⟩ := h (m + N)
    refine ⟨k - m, by omega, ?_⟩
    have heq : m + (k - m) = k := by omega
    rw [heq, hq]

/-- Two runs that agree from some index `N` onward have the same infinity set. -/
theorem infSet_congr_eventually {Q : Type} [Fintype Q] {r₁ r₂ : ℕ → Q} {N : ℕ}
    (h : ∀ k ≥ N, r₁ k = r₂ k) :
    infSet r₁ = infSet r₂ := by
  ext q
  simp only [mem_infSet]
  constructor
  · intro h1 M
    obtain ⟨k, hk, hq⟩ := h1 (max M N)
    exact ⟨k, le_trans (le_max_left M N) hk, (h k (le_trans (le_max_right M N) hk)).symm.trans hq⟩
  · intro h2 M
    obtain ⟨k, hk, hq⟩ := h2 (max M N)
    exact ⟨k, le_trans (le_max_left M N) hk, (h k (le_trans (le_max_right M N) hk)).trans hq⟩

/-- Infinity sets commute with any state map `f : Q₁ → Q₂`. -/
theorem infSet_map {Q₁ Q₂ : Type} [Fintype Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (f : Q₁ → Q₂) (r : ℕ → Q₁) :
    infSet (fun k => f (r k)) = (infSet r).image f := by
  ext y
  simp only [mem_infSet, Finset.mem_image]
  constructor
  · intro hy
    obtain ⟨N, hN⟩ := infSet_stabilizes r
    obtain ⟨k, hk, hfk⟩ := hy N
    exact ⟨r k, mem_infSet.mp (hN k hk), hfk⟩
  · rintro ⟨x, hx, rfl⟩ N
    obtain ⟨k, hk, hxk⟩ := hx N
    exact ⟨k, hk, congrArg f hxk⟩

/-! ### Deterministic Run Execution -/

/-- Deterministic run starting at `s` under transition function `δ` on infinite word `w`. -/
def detRun {α Q : Type} (s : Q) (δ : Q → α → Q) (w : OmegaWord α) : ℕ → Q
  | 0 => s
  | n + 1 => δ (detRun s δ w n) (w n)

/-- Finite-word evaluation of a deterministic transition function `δ` starting from `s`. -/
def detEval {α Q : Type} (δ : Q → α → Q) (s : Q) : List α → Q
  | [] => s
  | a :: as => detEval δ (δ s a) as

/-- Appending two words composes `detEval`. -/
theorem detEval_append {α Q : Type} (δ : Q → α → Q) (s : Q) (u v : List α) :
    detEval δ s (u ++ v) = detEval δ (detEval δ s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons a as ih => exact ih (δ s a)

/-- `detRun` at index `n` equals `detEval` on `slice w 0 n`. -/
theorem detRun_eq_detEval {α Q : Type} (s : Q) (δ : Q → α → Q) (w : OmegaWord α) (n : ℕ) :
    detRun s δ w n = detEval δ s (slice w 0 n) := by
  induction n with
  | zero => simp [detRun, detEval]
  | succ n ih =>
      rw [slice_succ w (Nat.zero_le n), detEval_append, ← ih]
      rfl

/-- Stepping from `detRun s δ w n` along `slice w n m` reaches `detRun s δ w m`. -/
theorem detRun_add_eq_detEval {α Q : Type} (s : Q) (δ : Q → α → Q) (w : OmegaWord α)
    {n m : ℕ} (hnm : n ≤ m) :
    detRun s δ w m = detEval δ (detRun s δ w n) (slice w n m) := by
  rw [detRun_eq_detEval, detRun_eq_detEval, ← detEval_append, slice_append w (Nat.zero_le n) hnm]

/-- Shifting a deterministic run by `n` restarts from `detRun s δ w n` on `dropWord w n`. -/
theorem detRun_dropWord {α Q : Type} (s : Q) (δ : Q → α → Q) (w : OmegaWord α) (n k : ℕ) :
    detRun (detRun s δ w n) δ (dropWord w n) k = detRun s δ w (n + k) := by
  induction k with
  | zero => simp [detRun]
  | succ k ih =>
      simp only [detRun, dropWord, ih]
      rfl

/-- Product transition function runs both coordinates independently. -/
theorem detRun_prod {α Q₁ Q₂ : Type} (s₁ : Q₁) (δ₁ : Q₁ → α → Q₁)
    (s₂ : Q₂) (δ₂ : Q₂ → α → Q₂) (w : OmegaWord α) (n : ℕ) :
    detRun (s₁, s₂) (fun p a => (δ₁ p.1 a, δ₂ p.2 a)) w n =
      (detRun s₁ δ₁ w n, detRun s₂ δ₂ w n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [detRun, ih]

/-! ### Concrete `ω`-Automaton Models -/

/-- A Deterministic Muller Automaton (`DMA`) over alphabet `α` and state space `Q`. -/
structure DMA (α Q : Type) where
  -- Initial state.
  start : Q
  -- Deterministic transition function.
  step : Q → α → Q
  -- Muller acceptance table: finite collection of accepting infinity sets.
  table : Finset (Finset Q)

/-- Run of a `DMA` on an `ω`-word `w`. -/
def DMA.run {α Q : Type} (A : DMA α Q) (w : OmegaWord α) : ℕ → Q :=
  detRun A.start A.step w

/-- Acceptance of an `ω`-word `w` by a `DMA`: `infSet (A.run w) ∈ A.table`. -/
def DMA.Accepts {α Q : Type} [Fintype Q] (A : DMA α Q) (w : OmegaWord α) : Prop :=
  infSet (A.run w) ∈ A.table

/-- The `ω`-language recognized by a `DMA`. -/
def DMA.accepts {α Q : Type} [Fintype Q] (A : DMA α Q) : OmegaLang α :=
  {w | A.Accepts w}

/-- Predicate stating that `L` is recognized by some finite-state `DMA`. -/
def IsDMARecognizable {α : Type} (L : OmegaLang α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (A : DMA α Q), A.accepts = L

/-- A Deterministic Büchi Automaton (`DBW`) over alphabet `α` and state space `Q`. -/
structure DBW (α Q : Type) where
  -- Initial state.
  start : Q
  -- Deterministic transition function.
  step : Q → α → Q
  -- Accepting state set (must be visited infinitely often).
  accept : Finset Q

/-- Run of a `DBW` on an `ω`-word `w`. -/
def DBW.run {α Q : Type} (A : DBW α Q) (w : OmegaWord α) : ℕ → Q :=
  detRun A.start A.step w

/-- Acceptance of `w` by a `DBW`: some accepting state is visited infinitely often. -/
def DBW.Accepts {α Q : Type} (A : DBW α Q) (w : OmegaWord α) : Prop :=
  ∀ N : ℕ, ∃ k ≥ N, A.run w k ∈ A.accept

/-- The `ω`-language recognized by a `DBW`. -/
def DBW.accepts {α Q : Type} (A : DBW α Q) : OmegaLang α :=
  {w | A.Accepts w}

/-- Predicate stating that `L` is recognized by some finite-state `DBW`. -/
def IsDBWRecognizable {α : Type} (L : OmegaLang α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (A : DBW α Q), A.accepts = L

/-- A `DBW` accepts `w` iff `infSet (A.run w)` intersects `A.accept`. -/
theorem DBW.accepts_iff_infSet {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : DBW α Q) (w : OmegaWord α) :
    A.Accepts w ↔ (infSet (A.run w) ∩ A.accept).Nonempty := by
  constructor
  · intro h
    obtain ⟨N, hN⟩ := infSet_stabilizes (A.run w)
    obtain ⟨k, hk, hacc⟩ := h N
    exact ⟨A.run w k, Finset.mem_inter.mpr ⟨hN k hk, hacc⟩⟩
  · rintro ⟨q, hq⟩ N
    rw [Finset.mem_inter, mem_infSet] at hq
    obtain ⟨k, hk, hqk⟩ := hq.1 N
    exact ⟨k, hk, hqk ▸ hq.2⟩

/-- A Deterministic Co-Büchi Automaton (`DCA`) over alphabet `α` and state space `Q`. -/
structure DCA (α Q : Type) where
  -- Initial state.
  start : Q
  -- Deterministic transition function.
  step : Q → α → Q
  -- Safe state set (the run must eventually stay inside `accept`).
  accept : Finset Q

/-- Run of a `DCA` on an `ω`-word `w`. -/
def DCA.run {α Q : Type} (A : DCA α Q) (w : OmegaWord α) : ℕ → Q :=
  detRun A.start A.step w

/-- Acceptance of `w` by a `DCA`: the run eventually stays inside `A.accept`. -/
def DCA.Accepts {α Q : Type} (A : DCA α Q) (w : OmegaWord α) : Prop :=
  ∃ N : ℕ, ∀ k ≥ N, A.run w k ∈ A.accept

/-- The `ω`-language recognized by a `DCA`. -/
def DCA.accepts {α Q : Type} (A : DCA α Q) : OmegaLang α :=
  {w | A.Accepts w}

/-- Predicate stating that `L` is recognized by some finite-state `DCA`. -/
def IsDCARecognizable {α : Type} (L : OmegaLang α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (A : DCA α Q), A.accepts = L

/-- A `DCA` accepts `w` iff `infSet (A.run w) ⊆ A.accept`. -/
theorem DCA.accepts_iff_infSet {α Q : Type} [Fintype Q]
    (A : DCA α Q) (w : OmegaWord α) :
    A.Accepts w ↔ infSet (A.run w) ⊆ A.accept := by
  constructor
  · rintro ⟨N, hN⟩ q hq
    rw [mem_infSet] at hq
    obtain ⟨k, hk, rfl⟩ := hq N
    exact hN k hk
  · intro hsub
    obtain ⟨N, hN⟩ := infSet_stabilizes (A.run w)
    exact ⟨N, fun k hk => hsub (hN k hk)⟩

/-- A Deterministic Parity Automaton (`DPA`) using the min-priority even convention. -/
structure DPA (α Q : Type) where
  -- Initial state.
  start : Q
  -- Deterministic transition function.
  step : Q → α → Q
  -- Priority coloring of states (smallest infinitely recurring priority even accepts).
  priority : Q → ℕ

/-- Run of a `DPA` on an `ω`-word `w`. -/
def DPA.run {α Q : Type} (A : DPA α Q) (w : OmegaWord α) : ℕ → Q :=
  detRun A.start A.step w

/-- Minimum priority occurring in a nonempty finite set of states `S`. -/
def DPA.minPriority {α Q : Type} (A : DPA α Q) (S : Finset Q) (hS : S.Nonempty) : ℕ :=
  (S.image A.priority).min' (hS.image A.priority)

/-- Acceptance of `w` by a `DPA`: the minimum priority occurring infinitely often is even. -/
def DPA.Accepts {α Q : Type} [Fintype Q] (A : DPA α Q) (w : OmegaWord α) : Prop :=
  letI : Nonempty Q := ⟨A.start⟩
  A.minPriority (infSet (A.run w)) (infSet_nonempty (A.run w)) % 2 = 0

/-- The `ω`-language recognized by a `DPA`. -/
def DPA.accepts {α Q : Type} [Fintype Q] (A : DPA α Q) : OmegaLang α :=
  {w | A.Accepts w}

/-- Predicate stating that `L` is recognized by some finite-state `DPA`. -/
def IsDPARecognizable {α : Type} (L : OmegaLang α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (A : DPA α Q), A.accepts = L

/-- Existence characterization of `DPA.minPriority`. -/
theorem DPA.minPriority_spec {α Q : Type} (A : DPA α Q) (S : Finset Q) (hS : S.Nonempty) :
    (∃ q ∈ S, A.priority q = A.minPriority S hS) ∧
    (∀ q ∈ S, A.minPriority S hS ≤ A.priority q) := by
  constructor
  · have hmem := Finset.min'_mem (S.image A.priority) (hS.image A.priority)
    rw [Finset.mem_image] at hmem
    exact hmem
  · intro q hq
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem A.priority hq)

/-- Uniqueness characterization of `DPA.minPriority`. -/
theorem DPA.minPriority_eq {α Q : Type} (A : DPA α Q) (S : Finset Q) (hS : S.Nonempty)
    {p : ℕ} (hex : ∃ q ∈ S, A.priority q = p) (hle : ∀ q ∈ S, p ≤ A.priority q) :
    A.minPriority S hS = p := by
  have hspec := A.minPriority_spec S hS
  obtain ⟨q₁, hq₁, hp₁⟩ := hex
  obtain ⟨q₂, hq₂, hp₂⟩ := hspec.1
  have h1 : A.minPriority S hS ≤ p := hp₁ ▸ hspec.2 q₁ hq₁
  have h2 : p ≤ A.minPriority S hS := hp₂ ▸ hle q₂ hq₂
  omega

/-- A Deterministic Rabin Automaton (`DRA`) with finite collection of pairs `(E, F)`. -/
structure DRA (α Q : Type) where
  -- Initial state.
  start : Q
  -- Deterministic transition function.
  step : Q → α → Q
  -- Rabin pairs `(E, F)`: accept if some pair has `infSet ∩ E = ∅` and `infSet ∩ F ≠ ∅`.
  pairs : Finset (Finset Q × Finset Q)

/-- Run of a `DRA` on an `ω`-word `w`. -/
def DRA.run {α Q : Type} (A : DRA α Q) (w : OmegaWord α) : ℕ → Q :=
  detRun A.start A.step w

/-- Acceptance of `w` by a `DRA`. -/
def DRA.Accepts {α Q : Type} [Fintype Q] [DecidableEq Q] (A : DRA α Q) (w : OmegaWord α) : Prop :=
  ∃ p ∈ A.pairs, Disjoint (infSet (A.run w)) p.1 ∧ (infSet (A.run w) ∩ p.2).Nonempty

/-- The `ω`-language recognized by a `DRA`. -/
def DRA.accepts {α Q : Type} [Fintype Q] [DecidableEq Q] (A : DRA α Q) : OmegaLang α :=
  {w | A.Accepts w}

/-- Predicate stating that `L` is recognized by some finite-state `DRA`. -/
def IsDRARecognizable {α : Type} (L : OmegaLang α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (A : DRA α Q), A.accepts = L

/-- A Deterministic Streett Automaton (`DSA`) with finite collection of pairs `(L, U)`. -/
structure DSA (α Q : Type) where
  -- Initial state.
  start : Q
  -- Deterministic transition function.
  step : Q → α → Q
  -- Streett pairs `(L, U)`: for each pair, visiting `L` i.o. implies visiting `U` i.o.
  pairs : Finset (Finset Q × Finset Q)

/-- Run of a `DSA` on an `ω`-word `w`. -/
def DSA.run {α Q : Type} (A : DSA α Q) (w : OmegaWord α) : ℕ → Q :=
  detRun A.start A.step w

/-- Acceptance of `w` by a `DSA`. -/
def DSA.Accepts {α Q : Type} [Fintype Q] [DecidableEq Q] (A : DSA α Q) (w : OmegaWord α) : Prop :=
  ∀ p ∈ A.pairs, (infSet (A.run w) ∩ p.1).Nonempty → (infSet (A.run w) ∩ p.2).Nonempty

/-- The `ω`-language recognized by a `DSA`. -/
def DSA.accepts {α Q : Type} [Fintype Q] [DecidableEq Q] (A : DSA α Q) : OmegaLang α :=
  {w | A.Accepts w}

/-- Predicate stating that `L` is recognized by some finite-state `DSA`. -/
def IsDSARecognizable {α : Type} (L : OmegaLang α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (A : DSA α Q), A.accepts = L

/-- A Nondeterministic Büchi Automaton (`NBW`) over alphabet `α` and state space `Q`. -/
structure NBW (α Q : Type) where
  -- Finite set of initial states.
  starts : Finset Q
  -- Nondeterministic transition relation returning a finite set of successor states.
  step : Q → α → Finset Q
  -- Finite set of accepting states (some accepting state must be visited infinitely often).
  accept : Finset Q

/-- Predicate stating that `r` is a valid infinite run of `NBW` `A` on `w`. -/
def NBW.IsRun {α Q : Type} (A : NBW α Q) (w : OmegaWord α) (r : ℕ → Q) : Prop :=
  r 0 ∈ A.starts ∧ ∀ n : ℕ, r (n + 1) ∈ A.step (r n) (w n)

/-- Acceptance of `w` by an `NBW`: existence of a valid run visiting `A.accept` i.o. -/
def NBW.Accepts {α Q : Type} (A : NBW α Q) (w : OmegaWord α) : Prop :=
  ∃ r : ℕ → Q, A.IsRun w r ∧ ∀ N : ℕ, ∃ k ≥ N, r k ∈ A.accept

/-- The `ω`-language recognized by an `NBW`. -/
def NBW.accepts {α Q : Type} (A : NBW α Q) : OmegaLang α :=
  {w | A.Accepts w}

/-- Predicate stating that `L` is recognized by some finite-state `NBW`. -/
def IsNBWRecognizable {α : Type} (L : OmegaLang α) : Prop :=
  ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (A : NBW α Q), A.accepts = L

/-! ### Deterministic Boolean Algebra Closure of `DMA` -/

/-- One-state `DMA` accepting the empty `ω`-language. -/
def dmaEmpty (α : Type) : DMA α Unit where
  start := ()
  step := fun _ _ => ()
  table := ∅

/-- `dmaEmpty α` recognizes the empty `ω`-language. -/
theorem dmaEmpty_accepts (α : Type) : (dmaEmpty α).accepts = ∅ := by
  ext w
  simp [DMA.accepts, DMA.Accepts, dmaEmpty]

/-- One-state `DMA` accepting the universal `ω`-language. -/
def dmaUniv (α : Type) : DMA α Unit where
  start := ()
  step := fun _ _ => ()
  table := Finset.univ

/-- `dmaUniv α` recognizes the universal `ω`-language. -/
theorem dmaUniv_accepts (α : Type) : (dmaUniv α).accepts = Set.univ := by
  ext w
  simp [DMA.accepts, DMA.Accepts, dmaUniv]

/-- Exact complement of a `DMA` obtained by complementing its Muller table. -/
def dmaCompl {α Q : Type} [Fintype Q] [DecidableEq Q] (A : DMA α Q) : DMA α Q where
  start := A.start
  step := A.step
  table := Finset.univ \ A.table

/-- `dmaCompl A` recognizes the exact complement `(A.accepts)ᶜ`. -/
theorem dmaCompl_accepts {α Q : Type} [Fintype Q] [DecidableEq Q] (A : DMA α Q) :
    (dmaCompl A).accepts = (A.accepts)ᶜ := by
  ext w
  simp [DMA.accepts, DMA.Accepts, DMA.run, dmaCompl]

/-- Product `DMA` combining `A₁` and `A₂` via a Boolean combiner `op` on table membership. -/
def dmaProduct {α Q₁ Q₂ : Type} [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (op : Bool → Bool → Bool) (A₁ : DMA α Q₁) (A₂ : DMA α Q₂) : DMA α (Q₁ × Q₂) where
  start := (A₁.start, A₂.start)
  step := fun p a => (A₁.step p.1 a, A₂.step p.2 a)
  table := Finset.univ.filter (fun S : Finset (Q₁ × Q₂) =>
    op (decide (S.image Prod.fst ∈ A₁.table)) (decide (S.image Prod.snd ∈ A₂.table)) = true)

/-- Acceptance characterization of `dmaProduct`. -/
theorem dmaProduct_accepts {α Q₁ Q₂ : Type} [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂] (op : Bool → Bool → Bool) (A₁ : DMA α Q₁) (A₂ : DMA α Q₂)
    (w : OmegaWord α) :
    (dmaProduct op A₁ A₂).Accepts w ↔
      op (decide (infSet (A₁.run w) ∈ A₁.table)) (decide (infSet (A₂.run w) ∈ A₂.table)) = true := by
  have hrun : (dmaProduct op A₁ A₂).run w = fun n => (A₁.run w n, A₂.run w n) := by
    funext n
    exact detRun_prod A₁.start A₁.step A₂.start A₂.step w n
  have hfst : (infSet ((dmaProduct op A₁ A₂).run w)).image Prod.fst = infSet (A₁.run w) := by
    rw [← infSet_map Prod.fst, hrun]
  have hsnd : (infSet ((dmaProduct op A₁ A₂).run w)).image Prod.snd = infSet (A₂.run w) := by
    rw [← infSet_map Prod.snd, hrun]
  change infSet ((dmaProduct op A₁ A₂).run w) ∈
    Finset.univ.filter (fun S : Finset (Q₁ × Q₂) =>
      op (decide (S.image Prod.fst ∈ A₁.table)) (decide (S.image Prod.snd ∈ A₂.table)) = true) ↔ _
  rw [Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, hfst, hsnd]

/-- Deterministic union of two `DMA`s via product construction. -/
def dmaUnion {α Q₁ Q₂ : Type} [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (A₁ : DMA α Q₁) (A₂ : DMA α Q₂) : DMA α (Q₁ × Q₂) :=
  dmaProduct (· || ·) A₁ A₂

/-- `dmaUnion A₁ A₂` recognizes `A₁.accepts ∪ A₂.accepts`. -/
theorem dmaUnion_accepts {α Q₁ Q₂ : Type} [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂] (A₁ : DMA α Q₁) (A₂ : DMA α Q₂) :
    (dmaUnion A₁ A₂).accepts = A₁.accepts ∪ A₂.accepts := by
  ext w
  change (dmaProduct (· || ·) A₁ A₂).Accepts w ↔ A₁.Accepts w ∨ A₂.Accepts w
  rw [dmaProduct_accepts]
  simp [DMA.Accepts]

/-- Deterministic intersection of two `DMA`s via product construction. -/
def dmaInter {α Q₁ Q₂ : Type} [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (A₁ : DMA α Q₁) (A₂ : DMA α Q₂) : DMA α (Q₁ × Q₂) :=
  dmaProduct (· && ·) A₁ A₂

/-- `dmaInter A₁ A₂` recognizes `A₁.accepts ∩ A₂.accepts`. -/
theorem dmaInter_accepts {α Q₁ Q₂ : Type} [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂] (A₁ : DMA α Q₁) (A₂ : DMA α Q₂) :
    (dmaInter A₁ A₂).accepts = A₁.accepts ∩ A₂.accepts := by
  ext w
  change (dmaProduct (· && ·) A₁ A₂).Accepts w ↔ A₁.Accepts w ∧ A₂.Accepts w
  rw [dmaProduct_accepts]
  simp [DMA.Accepts]

/-- Deterministic symmetric difference of two `DMA`s (used for equivalence checking). -/
def dmaSymmDiff {α Q₁ Q₂ : Type} [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (A₁ : DMA α Q₁) (A₂ : DMA α Q₂) : DMA α (Q₁ × Q₂) :=
  dmaProduct xor A₁ A₂

/-- `dmaSymmDiff A₁ A₂` accepts `w` iff `A₁` and `A₂` disagree on `w`. -/
theorem dmaSymmDiff_accepts {α Q₁ Q₂ : Type} [Fintype Q₁] [DecidableEq Q₁]
    [Fintype Q₂] [DecidableEq Q₂] (A₁ : DMA α Q₁) (A₂ : DMA α Q₂) (w : OmegaWord α) :
    (dmaSymmDiff A₁ A₂).Accepts w ↔ (A₁.Accepts w ↔ ¬ A₂.Accepts w) := by
  change (dmaProduct xor A₁ A₂).Accepts w ↔ _
  rw [dmaProduct_accepts]
  by_cases h1 : infSet (A₁.run w) ∈ A₁.table <;>
    by_cases h2 : infSet (A₂.run w) ∈ A₂.table <;>
    simp [DMA.Accepts, h1, h2]

/-- The empty `ω`-language is `DMA`-recognizable. -/
theorem isDMARecognizable_empty (α : Type) : IsDMARecognizable (∅ : OmegaLang α) :=
  ⟨Unit, inferInstance, inferInstance, dmaEmpty α, dmaEmpty_accepts α⟩

/-- The universal `ω`-language is `DMA`-recognizable. -/
theorem isDMARecognizable_univ (α : Type) : IsDMARecognizable (Set.univ : OmegaLang α) :=
  ⟨Unit, inferInstance, inferInstance, dmaUniv α, dmaUniv_accepts α⟩

/-- `DMA`-recognizable `ω`-languages are closed under complement. -/
theorem isDMARecognizable_compl {α : Type} {L : OmegaLang α} (h : IsDMARecognizable L) :
    IsDMARecognizable Lᶜ := by
  rcases h with ⟨Q, hF, hD, A, rfl⟩
  exact ⟨Q, hF, hD, dmaCompl A, dmaCompl_accepts A⟩

/-- `DMA`-recognizable `ω`-languages are closed under binary union. -/
theorem isDMARecognizable_union {α : Type} {L₁ L₂ : OmegaLang α}
    (h₁ : IsDMARecognizable L₁) (h₂ : IsDMARecognizable L₂) :
    IsDMARecognizable (L₁ ∪ L₂) := by
  rcases h₁ with ⟨Q₁, hF₁, hD₁, A₁, rfl⟩
  rcases h₂ with ⟨Q₂, hF₂, hD₂, A₂, rfl⟩
  exact ⟨Q₁ × Q₂, inferInstance, inferInstance, dmaUnion A₁ A₂, dmaUnion_accepts A₁ A₂⟩

/-- `DMA`-recognizable `ω`-languages are closed under binary intersection. -/
theorem isDMARecognizable_inter {α : Type} {L₁ L₂ : OmegaLang α}
    (h₁ : IsDMARecognizable L₁) (h₂ : IsDMARecognizable L₂) :
    IsDMARecognizable (L₁ ∩ L₂) := by
  rcases h₁ with ⟨Q₁, hF₁, hD₁, A₁, rfl⟩
  rcases h₂ with ⟨Q₂, hF₂, hD₂, A₂, rfl⟩
  exact ⟨Q₁ × Q₂, inferInstance, inferInstance, dmaInter A₁ A₂, dmaInter_accepts A₁ A₂⟩

/-- `DMA`-recognizable `ω`-languages are closed under finite unions indexed by any `Finset`. -/
theorem isDMARecognizable_biUnion {α ι : Type} [DecidableEq ι] (s : Finset ι)
    (F : ι → OmegaLang α) (hF : ∀ i ∈ s, IsDMARecognizable (F i)) :
    IsDMARecognizable (⋃ i ∈ s, F i) := by
  induction s using Finset.induction_on with
  | empty =>
      simpa using isDMARecognizable_empty α
  | insert a s ha ih =>
      have h1 : IsDMARecognizable (F a) := hF a (Finset.mem_insert_self a s)
      have h2 : IsDMARecognizable (⋃ i ∈ s, F i) :=
        ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))
      have heq : (⋃ i ∈ insert a s, F i) = F a ∪ ⋃ i ∈ s, F i := by
        ext w; simp
      rw [heq]
      exact isDMARecognizable_union h1 h2

/-! ### Exact Embeddings of `DBW`, `DCA`, `DPA`, `DRA`, `DSA` into `DMA` -/

/-- Exact embedding of a `DBW` into a `DMA` with identical state space and transitions. -/
def dbwToDMA {α Q : Type} [Fintype Q] [DecidableEq Q] (A : DBW α Q) : DMA α Q where
  start := A.start
  step := A.step
  table := Finset.univ.filter (fun S : Finset Q => (S ∩ A.accept).Nonempty)

/-- `dbwToDMA A` recognizes the exact same `ω`-language as `A`. -/
theorem dbwToDMA_accepts {α Q : Type} [Fintype Q] [DecidableEq Q] (A : DBW α Q) :
    (dbwToDMA A).accepts = A.accepts := by
  ext w
  change infSet (A.run w) ∈ (dbwToDMA A).table ↔ A.Accepts w
  rw [A.accepts_iff_infSet]
  simp [dbwToDMA]

/-- Every `DBW`-recognizable language is `DMA`-recognizable. -/
theorem isDBWRecognizable_to_dma {α : Type} {L : OmegaLang α} (h : IsDBWRecognizable L) :
    IsDMARecognizable L := by
  rcases h with ⟨Q, hF, hD, A, rfl⟩
  exact ⟨Q, hF, hD, dbwToDMA A, dbwToDMA_accepts A⟩

/-- Exact embedding of a `DCA` into a `DMA` with identical state space and transitions. -/
def dcaToDMA {α Q : Type} [Fintype Q] [DecidableEq Q] (A : DCA α Q) : DMA α Q where
  start := A.start
  step := A.step
  table := Finset.univ.filter (fun S : Finset Q => S ⊆ A.accept)

/-- `dcaToDMA A` recognizes the exact same `ω`-language as `A`. -/
theorem dcaToDMA_accepts {α Q : Type} [Fintype Q] [DecidableEq Q] (A : DCA α Q) :
    (dcaToDMA A).accepts = A.accepts := by
  ext w
  change infSet (A.run w) ∈ (dcaToDMA A).table ↔ A.Accepts w
  rw [A.accepts_iff_infSet]
  simp [dcaToDMA]

/-- Every `DCA`-recognizable language is `DMA`-recognizable. -/
theorem isDCARecognizable_to_dma {α : Type} {L : OmegaLang α} (h : IsDCARecognizable L) :
    IsDMARecognizable L := by
  rcases h with ⟨Q, hF, hD, A, rfl⟩
  exact ⟨Q, hF, hD, dcaToDMA A, dcaToDMA_accepts A⟩

/-- Exact embedding of a `DPA` into a `DMA` with identical state space and transitions. -/
def dpaToDMA {α Q : Type} [Fintype Q] [DecidableEq Q] (A : DPA α Q) : DMA α Q where
  start := A.start
  step := A.step
  table := Finset.univ.filter (fun S : Finset Q =>
    if hS : S.Nonempty then A.minPriority S hS % 2 = 0 else False)

/-- `dpaToDMA A` recognizes the exact same `ω`-language as `A`. -/
theorem dpaToDMA_accepts {α Q : Type} [Fintype Q] [DecidableEq Q] (A : DPA α Q) :
    (dpaToDMA A).accepts = A.accepts := by
  ext w
  have : Nonempty Q := ⟨A.start⟩
  have hne : (infSet (A.run w)).Nonempty := infSet_nonempty (A.run w)
  change infSet (A.run w) ∈ (dpaToDMA A).table ↔ A.Accepts w
  simp [dpaToDMA, DPA.Accepts, hne]

/-- Every `DPA`-recognizable language is `DMA`-recognizable. -/
theorem isDPARecognizable_to_dma {α : Type} {L : OmegaLang α} (h : IsDPARecognizable L) :
    IsDMARecognizable L := by
  rcases h with ⟨Q, hF, hD, A, rfl⟩
  exact ⟨Q, hF, hD, dpaToDMA A, dpaToDMA_accepts A⟩

/-- Exact embedding of a `DRA` into a `DMA` with identical state space and transitions. -/
def draToDMA {α Q : Type} [Fintype Q] [DecidableEq Q] (A : DRA α Q) : DMA α Q where
  start := A.start
  step := A.step
  table := Finset.univ.filter (fun S : Finset Q =>
    ∃ p ∈ A.pairs, Disjoint S p.1 ∧ (S ∩ p.2).Nonempty)

/-- `draToDMA A` recognizes the exact same `ω`-language as `A`. -/
theorem draToDMA_accepts {α Q : Type} [Fintype Q] [DecidableEq Q] (A : DRA α Q) :
    (draToDMA A).accepts = A.accepts := by
  ext w
  change infSet (A.run w) ∈ (draToDMA A).table ↔ A.Accepts w
  simp [draToDMA, DRA.Accepts]

/-- Every `DRA`-recognizable language is `DMA`-recognizable. -/
theorem isDRARecognizable_to_dma {α : Type} {L : OmegaLang α} (h : IsDRARecognizable L) :
    IsDMARecognizable L := by
  rcases h with ⟨Q, hF, hD, A, rfl⟩
  exact ⟨Q, hF, hD, draToDMA A, draToDMA_accepts A⟩

/-- Exact embedding of a `DSA` into a `DMA` with identical state space and transitions. -/
def dsaToDMA {α Q : Type} [Fintype Q] [DecidableEq Q] (A : DSA α Q) : DMA α Q where
  start := A.start
  step := A.step
  table := Finset.univ.filter (fun S : Finset Q =>
    ∀ p ∈ A.pairs, (S ∩ p.1).Nonempty → (S ∩ p.2).Nonempty)

/-- `dsaToDMA A` recognizes the exact same `ω`-language as `A`. -/
theorem dsaToDMA_accepts {α Q : Type} [Fintype Q] [DecidableEq Q] (A : DSA α Q) :
    (dsaToDMA A).accepts = A.accepts := by
  ext w
  change infSet (A.run w) ∈ (dsaToDMA A).table ↔ A.Accepts w
  simp [dsaToDMA, DSA.Accepts]

/-- Every `DSA`-recognizable language is `DMA`-recognizable. -/
theorem isDSARecognizable_to_dma {α : Type} {L : OmegaLang α} (h : IsDSARecognizable L) :
    IsDMARecognizable L := by
  rcases h with ⟨Q, hF, hD, A, rfl⟩
  exact ⟨Q, hF, hD, dsaToDMA A, dsaToDMA_accepts A⟩

/-! ### Exact `DMA → NBW` Simulation (`dmaToNBW`) -/

/-- State space of the `NBW` simulating a `DMA`: either searching (`inl q`) before
stabilization or verifying (`inr (F, q, seen)`) that the run stays in `F ∈ A.table`
and sweeps through all states of `F` infinitely often. -/
abbrev DMAToNBWState (Q : Type) := Q ⊕ (Finset Q × Q × Finset Q)

/-- Projects a `DMAToNBWState` back to the underlying `DMA` state. -/
def dmaToNBWProj {Q : Type} : DMAToNBWState Q → Q
  | Sum.inl q => q
  | Sum.inr (_, q, _) => q

/-- Transition function of `dmaToNBW A`: from `.inl q`, continue searching or jump to
verification of any `F ∈ A.table` containing `q'`; from `.inr (F, q, seen)`, advance
deterministically inside `F`, resetting `seen` after completing a full sweep `seen = F`. -/
def dmaToNBWStep {α Q : Type} [DecidableEq Q] (A : DMA α Q) :
    DMAToNBWState Q → α → Finset (DMAToNBWState Q)
  | Sum.inl q, a =>
      let q' := A.step q a
      insert (Sum.inl q')
        ((A.table.filter (fun F => q' ∈ F)).image (fun F => Sum.inr (F, q', {q'})))
  | Sum.inr (F, q, seen), a =>
      let q' := A.step q a
      if q' ∈ F then
        let seen' := if seen = F then {q'} else insert q' seen
        {Sum.inr (F, q', seen')}
      else
        ∅

/-- Boolean acceptance predicate for `DMAToNBWState`. -/
def dmaToNBWAcceptBool {α Q : Type} [DecidableEq Q] (A : DMA α Q) : DMAToNBWState Q → Bool
  | Sum.inl _ => false
  | Sum.inr (F, _, seen) => decide (F ∈ A.table) && decide (seen = F)

/-- Constructive compilation of any `DMA` into an equivalent `NBW`. -/
def dmaToNBW {α Q : Type} [Fintype Q] [DecidableEq Q] (A : DMA α Q) :
    NBW α (DMAToNBWState Q) where
  starts := {Sum.inl A.start}
  step := dmaToNBWStep A
  accept := Finset.univ.filter (fun s => dmaToNBWAcceptBool A s = true)

/-- Membership characterization for `(dmaToNBW A).accept`. -/
theorem mem_dmaToNBW_accept {α Q : Type} [Fintype Q] [DecidableEq Q] (A : DMA α Q)
    (s : DMAToNBWState Q) :
    s ∈ (dmaToNBW A).accept ↔ dmaToNBWAcceptBool A s = true := by
  simp [dmaToNBW]

/-- Every valid run of `dmaToNBW A` projects pointwise to `A.run w`. -/
theorem dmaToNBW_proj_run {α Q : Type} [Fintype Q] [DecidableEq Q] (A : DMA α Q)
    (w : OmegaWord α) (r : ℕ → DMAToNBWState Q) (hr : (dmaToNBW A).IsRun w r) (n : ℕ) :
    dmaToNBWProj (r n) = A.run w n := by
  induction n with
  | zero =>
      have h0 := hr.1
      simp only [dmaToNBW, Finset.mem_singleton] at h0
      rw [h0]
      rfl
  | succ n ih =>
      have hstep := hr.2 n
      cases hrn : r n with
      | inl q =>
          have hq : q = A.run w n := by rw [← ih, hrn]; rfl
          simp only [dmaToNBW, dmaToNBWStep, hrn, Finset.mem_insert, Finset.mem_image,
            Finset.mem_filter] at hstep
          rcases hstep with h1 | ⟨F, _, h2⟩
          · rw [h1]; change A.step q (w n) = A.step (A.run w n) (w n); rw [hq]
          · rw [← h2]; change A.step q (w n) = A.step (A.run w n) (w n); rw [hq]
      | inr t =>
          rcases t with ⟨F, q, seen⟩
          have hq : q = A.run w n := by rw [← ih, hrn]; rfl
          simp only [dmaToNBW, dmaToNBWStep, hrn] at hstep
          by_cases hq' : A.step q (w n) ∈ F
          · simp only [hq', ↓reduceIte, Finset.mem_singleton] at hstep
            rw [hstep]
            change A.step q (w n) = A.step (A.run w n) (w n)
            rw [hq]
          · simp only [hq', ↓reduceIte] at hstep
            exact False.elim (Finset.notMem_empty _ hstep)

/-- Once a run of `dmaToNBW A` enters verification mode for `F`, it stays in `F` forever
and tracks the sweep set `seen` according to the reset rule. -/
theorem dmaToNBW_verify_step {α Q : Type} [Fintype Q] [DecidableEq Q] (A : DMA α Q)
    (w : OmegaWord α) (r : ℕ → DMAToNBWState Q) (hr : (dmaToNBW A).IsRun w r)
    {n : ℕ} {F : Finset Q} {q : Q} {seen : Finset Q} (hn : r n = Sum.inr (F, q, seen)) :
    A.run w (n + 1) ∈ F ∧
      r (n + 1) = Sum.inr (F, A.run w (n + 1),
        if seen = F then {A.run w (n + 1)} else insert (A.run w (n + 1)) seen) := by
  have hproj := dmaToNBW_proj_run A w r hr n
  rw [hn] at hproj
  change q = A.run w n at hproj
  have hstep := hr.2 n
  simp only [dmaToNBW, dmaToNBWStep, hn] at hstep
  have hqnext : A.step q (w n) = A.run w (n + 1) := by
    rw [hproj]; rfl
  rw [hqnext] at hstep
  by_cases hmem : A.run w (n + 1) ∈ F
  · simp only [hmem, ↓reduceIte, Finset.mem_singleton] at hstep
    exact ⟨hmem, hstep⟩
  · simp only [hmem, ↓reduceIte] at hstep
    exact False.elim (Finset.notMem_empty _ hstep)

/-- Once in verification mode at `n₀`, the run stays in verification mode for `F` at all `k ≥ n₀`. -/
theorem dmaToNBW_verify_persist {α Q : Type} [Fintype Q] [DecidableEq Q] (A : DMA α Q)
    (w : OmegaWord α) (r : ℕ → DMAToNBWState Q) (hr : (dmaToNBW A).IsRun w r)
    {n₀ : ℕ} {F : Finset Q} {q₀ : Q} {seen₀ : Finset Q}
    (hn₀ : r n₀ = Sum.inr (F, q₀, seen₀)) :
    ∀ d : ℕ, ∃ seen : Finset Q, r (n₀ + d) = Sum.inr (F, A.run w (n₀ + d), seen) ∧
      (d > 0 → A.run w (n₀ + d) ∈ F) := by
  intro d
  induction d with
  | zero =>
      have hproj := dmaToNBW_proj_run A w r hr n₀
      rw [hn₀] at hproj
      change q₀ = A.run w n₀ at hproj
      exact ⟨seen₀, by simp [hn₀, hproj], fun h => False.elim (Nat.lt_irrefl 0 h)⟩
  | succ d ih =>
      obtain ⟨seen, hseen, _⟩ := ih
      have hst := dmaToNBW_verify_step A w r hr hseen
      have heq : n₀ + (d + 1) = (n₀ + d) + 1 := by omega
      rw [heq]
      exact ⟨_, hst.2, fun _ => hst.1⟩

/-- Soundness of `dmaToNBW`: any accepting run of `dmaToNBW A` witnesses `A.Accepts w`. -/
theorem dmaToNBW_sound {α Q : Type} [Fintype Q] [DecidableEq Q] (A : DMA α Q)
    (w : OmegaWord α) (h : (dmaToNBW A).Accepts w) : A.Accepts w := by
  obtain ⟨r, hr, hacc⟩ := h
  obtain ⟨n₀, _, hn₀acc⟩ := hacc 0
  rw [mem_dmaToNBW_accept] at hn₀acc
  cases hr0 : r n₀ with
  | inl q =>
      rw [hr0] at hn₀acc
      simp [dmaToNBWAcceptBool] at hn₀acc
  | inr t =>
      rcases t with ⟨F, q₀, seen₀⟩
      rw [hr0] at hn₀acc
      simp only [dmaToNBWAcceptBool, Bool.and_eq_true, decide_eq_true_eq] at hn₀acc
      obtain ⟨hFtable, _⟩ := hn₀acc
      have hpersist := dmaToNBW_verify_persist A w r hr hr0
      have hsub : infSet (A.run w) ⊆ F := by
        intro q hq
        rw [mem_infSet] at hq
        obtain ⟨k, hk, rfl⟩ := hq (n₀ + 1)
        have hpos : k - n₀ > 0 := by omega
        obtain ⟨_, _, hmem⟩ := hpersist (k - n₀)
        have heq : n₀ + (k - n₀) = k := by omega
        rw [heq] at hmem
        exact hmem hpos
      have hsup : F ⊆ infSet (A.run w) := by
        intro q hq
        rw [mem_infSet]
        intro N
        obtain ⟨k₁, hk₁, hk₁acc⟩ := hacc (max N n₀)
        have hk₁ge : n₀ ≤ k₁ := le_trans (le_max_right N n₀) hk₁
        obtain ⟨seen₁, hseen₁, _⟩ := hpersist (k₁ - n₀)
        have heq₁ : n₀ + (k₁ - n₀) = k₁ := by omega
        rw [heq₁] at hseen₁
        rw [mem_dmaToNBW_accept, hseen₁] at hk₁acc
        simp only [dmaToNBWAcceptBool, Bool.and_eq_true, decide_eq_true_eq] at hk₁acc
        obtain ⟨_, hseen₁eq⟩ := hk₁acc
        obtain ⟨k₂, hk₂, hk₂acc⟩ := hacc (k₁ + 1)
        have hreach : ∀ d : ℕ, ∃ seen : Finset Q,
            r (k₁ + 1 + d) = Sum.inr (F, A.run w (k₁ + 1 + d), seen) ∧
            ∀ x ∈ seen, ∃ m, k₁ + 1 ≤ m ∧ m ≤ k₁ + 1 + d ∧ A.run w m = x := by
          intro d
          induction d with
          | zero =>
              have hst := dmaToNBW_verify_step A w r hr hseen₁
              simp only [hseen₁eq, ↓reduceIte] at hst
              refine ⟨{A.run w (k₁ + 1)}, hst.2, fun x hx => ?_⟩
              simp only [Finset.mem_singleton] at hx
              exact ⟨k₁ + 1, le_refl _, le_refl _, hx.symm⟩
          | succ d ih =>
              obtain ⟨seen, hseen, hmem⟩ := ih
              have hst := dmaToNBW_verify_step A w r hr hseen
              have heqd : k₁ + 1 + (d + 1) = (k₁ + 1 + d) + 1 := by omega
              rw [heqd]
              refine ⟨_, hst.2, fun x hx => ?_⟩
              split_ifs at hx with hfull
              · simp only [Finset.mem_singleton] at hx
                exact ⟨(k₁ + 1 + d) + 1, by omega, le_refl _, hx.symm⟩
              · simp only [Finset.mem_insert] at hx
                rcases hx with rfl | hxold
                · exact ⟨(k₁ + 1 + d) + 1, by omega, le_refl _, rfl⟩
                · obtain ⟨m, hm1, hm2, hmx⟩ := hmem x hxold
                  exact ⟨m, hm1, by omega, hmx⟩
        obtain ⟨seen₂, hseen₂, hmem₂⟩ := hreach (k₂ - (k₁ + 1))
        have heq₂ : k₁ + 1 + (k₂ - (k₁ + 1)) = k₂ := by omega
        rw [heq₂] at hseen₂ hmem₂
        rw [mem_dmaToNBW_accept, hseen₂] at hk₂acc
        simp only [dmaToNBWAcceptBool, Bool.and_eq_true, decide_eq_true_eq] at hk₂acc
        obtain ⟨_, hseen₂eq⟩ := hk₂acc
        obtain ⟨m, hm1, _, hmq⟩ := hmem₂ q (hseen₂eq.symm ▸ hq)
        exact ⟨m, by omega, hmq⟩
      have heqF : infSet (A.run w) = F := Finset.Subset.antisymm hsub hsup
      change infSet (A.run w) ∈ A.table
      rw [heqF]
      exact hFtable

/-- Deterministic sweep-set evolution starting at stabilization time `N + 1`. -/
def sweepSeen {Q : Type} [DecidableEq Q] (F : Finset Q) (r : ℕ → Q) (N : ℕ) : ℕ → Finset Q
  | 0 => {r (N + 1)}
  | d + 1 =>
      let s := sweepSeen F r N d
      if s = F then {r (N + 1 + (d + 1))} else insert (r (N + 1 + (d + 1))) s

/-- `sweepSeen` always remains a subset of `F` when `r` stays inside `F` after `N`. -/
theorem sweepSeen_subset {Q : Type} [DecidableEq Q] (F : Finset Q) (r : ℕ → Q) (N : ℕ)
    (hstay : ∀ k ≥ N + 1, r k ∈ F) (d : ℕ) :
    sweepSeen F r N d ⊆ F := by
  induction d with
  | zero =>
      simp only [sweepSeen, Finset.singleton_subset_iff]
      exact hstay (N + 1) (le_refl _)
  | succ d ih =>
      simp only [sweepSeen]
      split_ifs
      · simp only [Finset.singleton_subset_iff]
        exact hstay _ (by omega)
      · exact Finset.insert_subset (hstay _ (by omega)) ih

/-- Completeness of `dmaToNBW`: every word accepted by `A` has an accepting run in `dmaToNBW A`. -/
theorem dmaToNBW_complete {α Q : Type} [Fintype Q] [DecidableEq Q] (A : DMA α Q)
    (w : OmegaWord α) (h : A.Accepts w) : (dmaToNBW A).Accepts w := by
  let F := infSet (A.run w)
  have hFtable : F ∈ A.table := h
  obtain ⟨N, hN⟩ := infSet_stabilizes (A.run w)
  have hstay : ∀ k ≥ N + 1, A.run w k ∈ F := fun k hk => hN k (by omega)
  let r : ℕ → DMAToNBWState Q := fun k =>
    if k ≤ N then Sum.inl (A.run w k)
    else Sum.inr (F, A.run w k, sweepSeen F (A.run w) N (k - (N + 1)))
  refine ⟨r, ⟨?_, ?_⟩, ?_⟩
  · simp [r, dmaToNBW, DMA.run, detRun]
  · intro k
    by_cases hk : k < N
    · have hk1 : k ≤ N := by omega
      have hk2 : k + 1 ≤ N := by omega
      simp [r, hk1, hk2, dmaToNBW, dmaToNBWStep, DMA.run, detRun]
    · by_cases hkeq : k = N
      · subst hkeq
        have hk2 : ¬ (k + 1 ≤ k) := by omega
        simp only [r, le_refl, ↓reduceIte, hk2, Nat.sub_self, sweepSeen, dmaToNBW, dmaToNBWStep]
        refine Finset.mem_insert_of_mem ?_
        rw [Finset.mem_image]
        refine ⟨F, Finset.mem_filter.mpr ⟨hFtable, ?_⟩, ?_⟩
        · exact hstay (k + 1) (le_refl _)
        · rfl
      · have hk1 : ¬ (k ≤ N) := by omega
        have hk2 : ¬ (k + 1 ≤ N) := by omega
        have hsub : k + 1 - (N + 1) = (k - (N + 1)) + 1 := by omega
        have hadd : N + 1 + ((k - (N + 1)) + 1) = k + 1 := by omega
        simp only [r, hk1, hk2, ↓reduceIte, hsub, dmaToNBW, dmaToNBWStep]
        have hmem : A.step (A.run w k) (w k) ∈ F := hstay (k + 1) (by omega)
        simp only [hmem, ↓reduceIte, Finset.mem_singleton]
        change Sum.inr (F, A.run w (k + 1), sweepSeen F (A.run w) N ((k - (N + 1)) + 1)) =
          Sum.inr (F, A.run w (k + 1),
            if sweepSeen F (A.run w) N (k - (N + 1)) = F then {A.run w (k + 1)}
            else insert (A.run w (k + 1)) (sweepSeen F (A.run w) N (k - (N + 1))))
        simp only [sweepSeen, hadd]
  · intro M
    by_contra hno
    push Not at hno
    let M₀ := max M (N + 1)
    have hneq : ∀ d : ℕ, sweepSeen F (A.run w) N (M₀ - (N + 1) + d) ≠ F := by
      intro d heq
      have hkge : M₀ + d ≥ M := by omega
      have hkgt : ¬ (M₀ + d ≤ N) := by omega
      have hsub : M₀ + d - (N + 1) = M₀ - (N + 1) + d := by omega
      have hacc : r (M₀ + d) ∈ (dmaToNBW A).accept := by
        rw [mem_dmaToNBW_accept]
        simp only [r, hkgt, ↓reduceIte, hsub, dmaToNBWAcceptBool, Bool.and_eq_true,
          decide_eq_true_eq]
        exact ⟨hFtable, heq⟩
      exact hno (M₀ + d) hkge hacc
    have hgrow : ∀ d j : ℕ, j ≤ d →
        A.run w (M₀ + j) ∈ sweepSeen F (A.run w) N (M₀ - (N + 1) + d) := by
      intro d
      induction d with
      | zero =>
          intro j hj
          have hj0 : j = 0 := by omega
          subst hj0
          have hstep_in : ∀ t : ℕ, A.run w (N + 1 + t) ∈ sweepSeen F (A.run w) N t := by
            intro t
            cases t with
            | zero => simp [sweepSeen]
            | succ t =>
                simp only [sweepSeen]
                split_ifs
                · simp
                · exact Finset.mem_insert_self _ _
          have heq : N + 1 + (M₀ - (N + 1)) = M₀ := by omega
          simpa [heq] using hstep_in (M₀ - (N + 1))
      | succ d ih =>
          intro j hj
          have hnot := hneq d
          have heqidx : M₀ - (N + 1) + (d + 1) = (M₀ - (N + 1) + d) + 1 := by omega
          have hadd : N + 1 + ((M₀ - (N + 1) + d) + 1) = M₀ + (d + 1) := by omega
          rw [heqidx]
          simp only [sweepSeen, hnot, ↓reduceIte, hadd]
          by_cases hjeq : j = d + 1
          · subst hjeq; exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (ih j (by omega))
    have hhit : ∀ q : Q, ∃ d : ℕ, q ∈ F → A.run w (M₀ + d) = q := by
      intro q
      by_cases hq : q ∈ F
      · rw [mem_infSet] at hq
        obtain ⟨k, hk, hqk⟩ := hq M₀
        exact ⟨k - M₀, fun _ => by
          have heq : M₀ + (k - M₀) = k := by omega
          rw [heq, hqk]⟩
      · exact ⟨0, fun h => False.elim (hq h)⟩
    choose g hg using hhit
    let D := F.sup g
    have hfull : F ⊆ sweepSeen F (A.run w) N (M₀ - (N + 1) + D) := by
      intro q hq
      have hle : g q ≤ D := Finset.le_sup (f := g) hq
      rw [← hg q hq]
      exact hgrow D (g q) hle
    have hsub := sweepSeen_subset F (A.run w) N hstay (M₀ - (N + 1) + D)
    exact hneq D (Finset.Subset.antisymm hsub hfull)

/-- Exact language equivalence of `dmaToNBW A` with `A`. -/
theorem dmaToNBW_accepts {α Q : Type} [Fintype Q] [DecidableEq Q] (A : DMA α Q) :
    (dmaToNBW A).accepts = A.accepts := by
  ext w
  exact ⟨dmaToNBW_sound A w, dmaToNBW_complete A w⟩

/-- Every `DMA`-recognizable `ω`-language is `NBW`-recognizable. -/
theorem isDMARecognizable_to_nbw {α : Type} {L : OmegaLang α} (h : IsDMARecognizable L) :
    IsNBWRecognizable L := by
  rcases h with ⟨Q, hF, hD, A, rfl⟩
  exact ⟨DMAToNBWState Q, inferInstance, inferInstance, dmaToNBW A, dmaToNBW_accepts A⟩

end McN66DeterministicMullerCore
end PNP
