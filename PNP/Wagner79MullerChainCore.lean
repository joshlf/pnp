/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.OfFn
import Mathlib.Data.Set.Basic

/-!
# Wagner (`1979`) Deterministic Muller Automata, Loop Chains, and Parity Index Core

This module establishes the core automata-theoretic foundations for Klaus Wagner's classification
of `ω`-regular languages, *"On `ω`-regular sets"* (*Information and Control* 43(2):123–177, 1979,
`doi:10.1016/s0019-9958(79)90653-3`), together with Mostowski's parity-index characterization
(A. W. Mostowski, *Regular expressions for infinite trees and a standard form of automata*, 1984)
and Carton–Maceiras's structural loop-chain decomposition (1999).

## Main Contents

1. **Infinite Words and Infinitely-Often Visited States:**
   - `OmegaWord α := ℕ → α`, `OmegaLang α := Set (OmegaWord α)`, prefix/suffix operations
     (`takeOmega`, `dropOmega`, `appendOmega`, `omegaPow`), `InfOften`, and `infFinset`.
   - Finite-state pigeonhole lemmas (`infFinset_nonempty`, `exists_tail_mem_infFinset`,
     `infFinset_shift`).
2. **Deterministic Muller (`WDMA`) and Parity (`WDPA`) Automata:**
   - Concrete deterministic Muller automata (`WDMA α Q`) accepting `w` when `A.accept (infFinset
     (A.run w)) = true`, and deterministic max-parity automata (`WDPA α Q`) of index `(m, s)`
     (priorities in `[s, s + m)` with `s ∈ {0, 1}`, accepting iff the maximal infinitely-often
     visited priority is even).
   - Embedding `WDPA.toWDMA` preserving the recognized `ω`-language (`WDPA.toWDMA_lang`).
3. **SCC Loops and Wagner Alternating Chains:**
   - Reachable strongly connected loops (`IsLoop`, `LoopSet`), characterized exactly as the sets
     `infFinset (A.run w)` realized by infinite runs (`isLoop_iff_exists_infFinset`).
   - Alternating strict inclusion chains of loops `L₀ ⊊ L₁ ⊊ ... ⊊ L_{k-1}` (`IsAltChain`),
     defining the positive chain index `posChainIdx A` (`d⁺(A)`, starting accepting), negative
     chain index `negChainIdx A` (`d⁻(A)`, starting rejecting), and alternation index
     `wagnerIndex A`.
4. **Language Invariance and Mostowski–Wagner Parity Index Equivalence:**
   - Bottom-SCC lifting showing that language-equivalent `WDMA`s have identical alternating chain
     indices (`chainIdx_eq_of_lang_eq`).
   - Constructive round-robin loop-chain memory compilation proving **Flagship Lemma 1**
     (`wagner_chain_iff_parity_index`): a `WDMA` `A` admits an equivalent `WDPA` of index
     `(m, 0)` iff `d⁻(A) < m` (equivalently `d⁺(A) ≤ m ∧ d⁻(A) < m`), and index `(m, 1)` iff
     `d⁺(A) < m` (equivalently `d⁻(A) ≤ m ∧ d⁺(A) < m`).
-/

namespace PNP.Wagner79MullerChainCore

/-! ## Section 1: Infinite Words, Slices, and Infinitely-Often Visited States -/

/-- An infinite `ω`-word over an alphabet `α`. -/
abbrev OmegaWord (α : Type) := ℕ → α

/-- A language of infinite `ω`-words over an alphabet `α`. -/
abbrev OmegaLang (α : Type) := Set (OmegaWord α)

/-- Drops the first `k` symbols of an `ω`-word `w`. -/
def dropOmega {α : Type} (k : ℕ) (w : OmegaWord α) : OmegaWord α :=
  fun i => w (k + i)

/-- Extracts the length-`k` finite prefix of an `ω`-word `w`. -/
def takeOmega {α : Type} (k : ℕ) (w : OmegaWord α) : List α :=
  List.ofFn (fun i : Fin k => w i.val)

/-- Concatenates a finite word `u` with an infinite `ω`-word `w`. -/
def appendOmega {α : Type} (u : List α) (w : OmegaWord α) : OmegaWord α :=
  fun i => if h : i < u.length then u[i] else w (i - u.length)

-- Infix notation `u ++ω w` for finite-by-infinite word concatenation.
scoped infixr:65 " ++ω " => appendOmega

/-- The periodic `ω`-word `u^ω` obtained by repeating a nonempty finite word `u`. -/
def omegaPow {α : Type} (u : List α) (hu : u ≠ []) : OmegaWord α :=
  fun i => u[i % u.length]'(Nat.mod_lt _ (List.length_pos_of_ne_nil hu))

/-- States that `x` occurs infinitely often in the infinite sequence `r`. -/
def InfOften {α : Type} (r : ℕ → α) (x : α) : Prop :=
  ∀ n : ℕ, ∃ k ≥ n, r k = x

/-- The finite set of states visited infinitely often by a sequence `r : ℕ → Q` in a finite type. -/
noncomputable def infFinset {Q : Type} [Fintype Q] (r : ℕ → Q) : Finset Q := by
  classical
  exact Finset.univ.filter (InfOften r)

/-- Length of `takeOmega k w` is `k`. -/
@[simp] theorem takeOmega_length {α : Type} (k : ℕ) (w : OmegaWord α) :
    (takeOmega k w).length = k := by
  simp [takeOmega]

/-- `takeOmega 0 w` is the empty list. -/
@[simp] theorem takeOmega_zero {α : Type} (w : OmegaWord α) : takeOmega 0 w = [] := by
  simp [takeOmega]

/-- `takeOmega (k + 1) w` extends `takeOmega k w` by `w k`. -/
theorem takeOmega_succ {α : Type} (k : ℕ) (w : OmegaWord α) :
    takeOmega (k + 1) w = takeOmega k w ++ [w k] := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [takeOmega, List.getElem_ofFn, List.getElem_append, List.length_ofFn,
      List.getElem_singleton]
    split_ifs with hlt
    · rfl
    · have hik : i = k := by
        simp only [takeOmega_length] at h1
        omega
      subst hik
      rfl

/-- Indexing `takeOmega k w` at `i < k` recovers `w i`. -/
@[simp] theorem takeOmega_getElem {α : Type} (k : ℕ) (w : OmegaWord α) (i : ℕ)
    (hi : i < (takeOmega k w).length) :
    (takeOmega k w)[i] = w i := by
  simp [takeOmega]

/-- `takeOmega` of a shorter prefix equals `List.take` of a longer prefix. -/
theorem takeOmega_eq_take {α : Type} {j k : ℕ} (hjk : j ≤ k) (w : OmegaWord α) :
    takeOmega j w = (takeOmega k w).take j := by
  apply List.ext_getElem
  · simp [hjk]
  · intro i h1 h2
    simp

/-- Indexing `u ++ω w` inside `u` returns `u[i]`. -/
@[simp] theorem appendOmega_left {α : Type} (u : List α) (w : OmegaWord α) {i : ℕ}
    (hi : i < u.length) :
    (u ++ω w) i = u[i] := by
  simp [appendOmega, hi]

/-- Indexing `u ++ω w` past `u` shifts into `w`. -/
@[simp] theorem appendOmega_right {α : Type} (u : List α) (w : OmegaWord α) (j : ℕ) :
    (u ++ω w) (u.length + j) = w j := by
  simp [appendOmega]

/-- Associativity of finite-list concatenation with `++ω`. -/
theorem appendOmega_assoc {α : Type} (u v : List α) (w : OmegaWord α) :
    (u ++ v) ++ω w = u ++ω (v ++ω w) := by
  funext i
  by_cases h1 : i < u.length
  · have h2 : i < (u ++ v).length := by simp; omega
    simp only [appendOmega, h1, h2, ↓reduceDIte, List.getElem_append_left h1]
  · by_cases h2 : i < u.length + v.length
    · have h3 : i < (u ++ v).length := by simp; omega
      have h4 : i - u.length < v.length := by omega
      simp only [appendOmega, h1, h3, h4, ↓reduceDIte,
        List.getElem_append_right (Nat.le_of_not_lt h1)]
    · have h3 : ¬ i < (u ++ v).length := by rw [List.length_append]; omega
      have h4 : ¬ i - u.length < v.length := by omega
      simp only [appendOmega, h1, h3, h4, ↓reduceDIte]
      congr 1
      rw [List.length_append]
      omega

/-- Prefix of `u ++ω w` of length `u.length` is `u`. -/
@[simp] theorem takeOmega_appendOmega_left {α : Type} (u : List α) (w : OmegaWord α) :
    takeOmega u.length (u ++ω w) = u := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp [appendOmega_left u w h2]

/-- Prefix of `u ++ω w` of length `u.length + k` is `u ++ takeOmega k w`. -/
theorem takeOmega_appendOmega_add {α : Type} (u : List α) (w : OmegaWord α) (k : ℕ) :
    takeOmega (u.length + k) (u ++ω w) = u ++ takeOmega k w := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    by_cases hi : i < u.length
    · simp [List.getElem_append_left hi, appendOmega_left u w hi]
    · have hge : u.length ≤ i := Nat.le_of_not_lt hi
      have hsub : i - u.length < k := by
        simp only [takeOmega_length] at h1
        omega
      rw [takeOmega_getElem, List.getElem_append_right hge, takeOmega_getElem]
      have heq : i = u.length + (i - u.length) := by omega
      conv_lhs => rw [heq]
      rw [appendOmega_right]

/-- `dropOmega u.length (u ++ω w)` recovers `w`. -/
@[simp] theorem dropOmega_appendOmega {α : Type} (u : List α) (w : OmegaWord α) :
    dropOmega u.length (u ++ω w) = w := by
  funext i
  simp [dropOmega]

/-- Reconstructing an `ω`-word from its `k`-prefix and `k`-suffix. -/
theorem takeOmega_append_dropOmega {α : Type} (k : ℕ) (w : OmegaWord α) :
    takeOmega k w ++ω dropOmega k w = w := by
  funext i
  by_cases hi : i < k
  · have hlen : i < (takeOmega k w).length := by simp [hi]
    rw [appendOmega_left _ _ hlen, takeOmega_getElem]
  · have hge : k ≤ i := Nat.le_of_not_lt hi
    have heq : i = (takeOmega k w).length + (i - k) := by simp; omega
    conv_lhs => rw [heq]
    rw [appendOmega_right, dropOmega]
    congr 1
    omega

/-- Membership in `infFinset r` is equivalent to `InfOften r`. -/
@[simp] theorem mem_infFinset {Q : Type} [Fintype Q] {r : ℕ → Q} {q : Q} :
    q ∈ infFinset r ↔ InfOften r q := by
  classical
  simp [infFinset]

/-- Shifting a sequence by a constant offset preserves `InfOften`. -/
theorem infOften_shift {α : Type} (r : ℕ → α) (k : ℕ) (x : α) :
    InfOften (fun t => r (k + t)) x ↔ InfOften r x := by
  constructor
  · intro h n
    obtain ⟨t, ht, hrt⟩ := h n
    exact ⟨k + t, by omega, hrt⟩
  · intro h n
    obtain ⟨m, hm, hrm⟩ := h (k + n)
    refine ⟨m - k, by omega, ?_⟩
    dsimp only
    have : k + (m - k) = m := by omega
    rw [this, hrm]

/-- Shifting a sequence by a constant offset preserves `infFinset`. -/
theorem infFinset_shift {Q : Type} [Fintype Q] (r : ℕ → Q) (k : ℕ) :
    infFinset (fun t => r (k + t)) = infFinset r := by
  ext q
  simp [infOften_shift]

/-- Every sequence in a finite type visits at least one state infinitely often. -/
theorem infFinset_nonempty {Q : Type} [Fintype Q] (r : ℕ → Q) :
    (infFinset r).Nonempty := by
  classical
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hnot : ∀ q : Q, ∃ N : ℕ, ∀ k ≥ N, r k ≠ q := by
    intro q
    have hq : q ∉ infFinset r := by simp [hemp]
    rw [mem_infFinset] at hq
    unfold InfOften at hq
    push Not at hq
    exact hq
  choose bound hbound using hnot
  let M : ℕ := Finset.univ.sup bound
  have hle : bound (r M) ≤ M := Finset.le_sup (f := bound) (Finset.mem_univ (r M))
  exact hbound (r M) M hle rfl

/-- Every sequence in a finite type eventually remains inside `infFinset r`. -/
theorem exists_tail_mem_infFinset {Q : Type} [Fintype Q] (r : ℕ → Q) :
    ∃ N : ℕ, ∀ n ≥ N, r n ∈ infFinset r := by
  classical
  have hnot : ∀ q : Q, q ∉ infFinset r → ∃ N : ℕ, ∀ k ≥ N, r k ≠ q := by
    intro q hq
    rw [mem_infFinset] at hq
    unfold InfOften at hq
    push Not at hq
    exact hq
  let bound : Q → ℕ := fun q => if h : q ∉ infFinset r then (hnot q h).choose else 0
  refine ⟨Finset.univ.sup bound, ?_⟩
  intro n hn
  by_contra hnotin
  have hle : bound (r n) ≤ Finset.univ.sup bound :=
    Finset.le_sup (f := bound) (Finset.mem_univ (r n))
  have hspec := (hnot (r n) hnotin).choose_spec
  have hbn : bound (r n) = (hnot (r n) hnotin).choose := by
    dsimp only [bound]
    split_ifs
    rfl
  exact hspec n (by omega) rfl

/-- If a sequence eventually stays inside `S`, then `infFinset r ⊆ S`. -/
theorem infFinset_subset_of_tail {Q : Type} [Fintype Q] {r : ℕ → Q} {S : Finset Q} {N : ℕ}
    (h : ∀ n ≥ N, r n ∈ S) :
    infFinset r ⊆ S := by
  intro q hq
  rw [mem_infFinset] at hq
  obtain ⟨k, hk, hrk⟩ := hq N
  rw [← hrk]
  exact h k hk

/-- Image of `infFinset r` under a function `f` equals `infFinset (f ∘ r)`. -/
theorem infFinset_comp {Q R : Type} [Fintype Q] [Fintype R] [DecidableEq R]
    (f : Q → R) (r : ℕ → Q) :
    infFinset (fun t => f (r t)) = (infFinset r).image f := by
  ext y
  simp only [mem_infFinset, Finset.mem_image]
  constructor
  · intro hy
    obtain ⟨N, hN⟩ := exists_tail_mem_infFinset r
    by_contra hno
    push Not at hno
    obtain ⟨k, hk, hfk⟩ := hy N
    exact hno (r k) (mem_infFinset.mp (hN k hk)) hfk
  · rintro ⟨q, hq, rfl⟩ n
    obtain ⟨k, hk, hrk⟩ := hq n
    exact ⟨k, hk, congrArg f hrk⟩

/-! ## Section 2: Deterministic Muller (`WDMA`) and Parity (`WDPA`) Automata -/

/-- A concrete deterministic Muller automaton (`WDMA`) with transition function `step`, start
state `start`, and Boolean Muller acceptance predicate `accept : Finset Q → Bool` on the set
of infinitely-often visited states. -/
structure WDMA (α Q : Type) where
  -- Initial state of the automaton.
  start : Q
  -- Deterministic transition function.
  step : Q → α → Q
  -- Muller acceptance table evaluated on the `Finset` of infinitely-often visited states.
  accept : Finset Q → Bool

/-- A concrete deterministic max-parity automaton (`WDPA`) with priority assignment `prio : Q → ℕ`,
accepting an `ω`-word iff the maximum priority visited infinitely often is even. -/
structure WDPA (α Q : Type) where
  -- Initial state of the automaton.
  start : Q
  -- Deterministic transition function.
  step : Q → α → Q
  -- Natural-number priority assigned to each state.
  prio : Q → ℕ

/-- Iterates a deterministic transition function over a finite word starting from `q`. -/
def evalStep {α Q : Type} (step : Q → α → Q) (q : Q) (u : List α) : Q :=
  u.foldl step q

/-- Evaluates a `WDMA` from state `q` along a finite word `u`. -/
def WDMA.evalFrom {α Q : Type} (A : WDMA α Q) (q : Q) (u : List α) : Q :=
  evalStep A.step q u

/-- Evaluates a `WDMA` from its start state along a finite word `u`. -/
def WDMA.eval {α Q : Type} (A : WDMA α Q) (u : List α) : Q :=
  A.evalFrom A.start u

/-- The infinite run of a `WDMA` starting at state `q` on an `ω`-word `w`. -/
def WDMA.runFrom {α Q : Type} (A : WDMA α Q) (q : Q) (w : OmegaWord α) : ℕ → Q
  | 0 => q
  | t + 1 => A.step (A.runFrom q w t) (w t)

/-- The infinite run of a `WDMA` from its start state on an `ω`-word `w`. -/
def WDMA.run {α Q : Type} (A : WDMA α Q) (w : OmegaWord α) : ℕ → Q :=
  A.runFrom A.start w

/-- Acceptance predicate of a `WDMA` on an `ω`-word `w`. -/
def WDMA.Accepts {α Q : Type} [Fintype Q] (A : WDMA α Q) (w : OmegaWord α) : Prop :=
  A.accept (infFinset (A.run w)) = true

/-- The `ω`-language recognized by a `WDMA`. -/
def WDMA.lang {α Q : Type} [Fintype Q] (A : WDMA α Q) : OmegaLang α :=
  { w | A.Accepts w }

/-- Evaluates a `WDPA` from state `q` along a finite word `u`. -/
def WDPA.evalFrom {α Q : Type} (P : WDPA α Q) (q : Q) (u : List α) : Q :=
  evalStep P.step q u

/-- Evaluates a `WDPA` from its start state along a finite word `u`. -/
def WDPA.eval {α Q : Type} (P : WDPA α Q) (u : List α) : Q :=
  P.evalFrom P.start u

/-- The infinite run of a `WDPA` starting at state `q` on an `ω`-word `w`. -/
def WDPA.runFrom {α Q : Type} (P : WDPA α Q) (q : Q) (w : OmegaWord α) : ℕ → Q
  | 0 => q
  | t + 1 => P.step (P.runFrom q w t) (w t)

/-- The infinite run of a `WDPA` from its start state on an `ω`-word `w`. -/
def WDPA.run {α Q : Type} (P : WDPA α Q) (w : OmegaWord α) : ℕ → Q :=
  P.runFrom P.start w

/-- Maximum priority attained on a finite set of states `S` (defaulting to `0` on `∅`). -/
def WDPA.maxPrio {α Q : Type} (P : WDPA α Q) (S : Finset Q) : ℕ :=
  S.sup P.prio

/-- Max-parity acceptance predicate of a `WDPA`: the largest infinitely-often visited priority
is even. -/
def WDPA.Accepts {α Q : Type} [Fintype Q] (P : WDPA α Q) (w : OmegaWord α) : Prop :=
  P.maxPrio (infFinset (P.run w)) % 2 = 0

/-- The `ω`-language recognized by a `WDPA`. -/
def WDPA.lang {α Q : Type} [Fintype Q] (P : WDPA α Q) : OmegaLang α :=
  { w | P.Accepts w }

/-- A `WDPA` has parity index `(m, s)` (with `s : Fin 2`) when every state priority lies in the
half-open interval `[s.val, s.val + m)`. -/
def WDPA.HasIndex {α Q : Type} (P : WDPA α Q) (m : ℕ) (s : Fin 2) : Prop :=
  ∀ q : Q, s.val ≤ P.prio q ∧ P.prio q < s.val + m

/-- Converts a `WDPA` to an equivalent `WDMA` on the same state space. -/
def WDPA.toWDMA {α Q : Type} (P : WDPA α Q) : WDMA α Q where
  start := P.start
  step := P.step
  accept := fun S => decide (S.Nonempty ∧ P.maxPrio S % 2 = 0)

/-- The run of `P.toWDMA` is definitionally identical to the run of `P`. -/
theorem WDPA.toWDMA_run {α Q : Type} (P : WDPA α Q) (w : OmegaWord α) :
    P.toWDMA.run w = P.run w := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp [WDPA.toWDMA, WDMA.run, WDMA.runFrom, WDPA.run, WDPA.runFrom] at ih ⊢; rw [ih]

/-- `P.toWDMA` recognizes the exact same `ω`-language as `P`. -/
theorem WDPA.toWDMA_lang {α Q : Type} [Fintype Q] (P : WDPA α Q) :
    P.toWDMA.lang = P.lang := by
  ext w
  change P.toWDMA.accept (infFinset (P.toWDMA.run w)) = true ↔ P.maxPrio (infFinset (P.run w)) % 2 = 0
  rw [WDPA.toWDMA_run]
  simp only [WDPA.toWDMA, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun h => ⟨infFinset_nonempty _, h⟩⟩

/-- `evalStep` on the empty word returns the starting state. -/
@[simp] theorem evalStep_nil {α Q : Type} (step : Q → α → Q) (q : Q) :
    evalStep step q [] = q := rfl

/-- `evalStep` on a cons word advances one step and recurses. -/
@[simp] theorem evalStep_cons {α Q : Type} (step : Q → α → Q) (q : Q) (a : α) (u : List α) :
    evalStep step q (a :: u) = evalStep step (step q a) u := rfl

/-- `evalStep` distributes over list concatenation. -/
theorem evalStep_append {α Q : Type} (step : Q → α → Q) (q : Q) (u v : List α) :
    evalStep step q (u ++ v) = evalStep step (evalStep step q u) v := by
  simp [evalStep, List.foldl_append]

/-- `WDMA.evalFrom` distributes over list concatenation. -/
theorem WDMA.evalFrom_append {α Q : Type} (A : WDMA α Q) (q : Q) (u v : List α) :
    A.evalFrom q (u ++ v) = A.evalFrom (A.evalFrom q u) v :=
  evalStep_append A.step q u v

/-- `WDMA.runFrom` at time `t` equals `evalFrom` along `takeOmega t w`. -/
theorem WDMA.runFrom_eq_evalFrom_takeOmega {α Q : Type} (A : WDMA α Q) (q : Q)
    (w : OmegaWord α) (t : ℕ) :
    A.runFrom q w t = A.evalFrom q (takeOmega t w) := by
  induction t with
  | zero => simp [WDMA.runFrom, WDMA.evalFrom]
  | succ t ih =>
    rw [WDMA.runFrom, ih, takeOmega_succ, WDMA.evalFrom_append]
    rfl

/-- `WDMA.run` at time `t` equals `A.eval (takeOmega t w)`. -/
theorem WDMA.run_eq_eval_takeOmega {α Q : Type} (A : WDMA α Q) (w : OmegaWord α) (t : ℕ) :
    A.run w t = A.eval (takeOmega t w) :=
  A.runFrom_eq_evalFrom_takeOmega A.start w t

/-- Shifting a `WDMA` run by `k` steps restarts from `A.runFrom q w k` on `dropOmega k w`. -/
theorem WDMA.runFrom_add {α Q : Type} (A : WDMA α Q) (q : Q) (w : OmegaWord α) (k t : ℕ) :
    A.runFrom q w (k + t) = A.runFrom (A.runFrom q w k) (dropOmega k w) t := by
  induction t with
  | zero => simp [WDMA.runFrom]
  | succ t ih =>
    rw [← Nat.add_assoc, WDMA.runFrom, ih, WDMA.runFrom, dropOmega]

/-- Evaluating a `WDMA` run on `u ++ω w` past `u` starts from `A.evalFrom q u` on `w`. -/
theorem WDMA.runFrom_appendOmega_add {α Q : Type} (A : WDMA α Q) (q : Q)
    (u : List α) (w : OmegaWord α) (t : ℕ) :
    A.runFrom q (u ++ω w) (u.length + t) = A.runFrom (A.evalFrom q u) w t := by
  rw [A.runFrom_add, A.runFrom_eq_evalFrom_takeOmega q (u ++ω w) u.length,
    takeOmega_appendOmega_left, dropOmega_appendOmega]

/-- The finite set of states visited along the finite path from `q` reading word `u`
(inclusive of start and end states). -/
def pathStates {α Q : Type} [DecidableEq Q] (step : Q → α → Q) : Q → List α → Finset Q
  | q, [] => {q}
  | q, a :: u => insert q (pathStates step (step q a) u)

/-- The starting state `q` always lies in `pathStates step q u`. -/
theorem self_mem_pathStates {α Q : Type} [DecidableEq Q] (step : Q → α → Q) (q : Q) (u : List α) :
    q ∈ pathStates step q u := by
  cases u <;> simp [pathStates]

/-- The ending state `evalStep step q u` always lies in `pathStates step q u`. -/
theorem evalStep_mem_pathStates {α Q : Type} [DecidableEq Q] (step : Q → α → Q) (q : Q)
    (u : List α) :
    evalStep step q u ∈ pathStates step q u := by
  induction u generalizing q with
  | nil => simp [pathStates]
  | cons a u ih =>
    simp only [evalStep_cons, pathStates, Finset.mem_insert]
    exact Or.inr (ih (step q a))

/-- `pathStates` distributes as a union over list concatenation. -/
theorem pathStates_append {α Q : Type} [DecidableEq Q] (step : Q → α → Q) (q : Q)
    (u v : List α) :
    pathStates step q (u ++ v) = pathStates step q u ∪ pathStates step (evalStep step q u) v := by
  induction u generalizing q with
  | nil =>
    simp only [List.nil_append, evalStep_nil, pathStates, Finset.singleton_union]
    exact (Finset.insert_eq_of_mem (self_mem_pathStates step q v)).symm
  | cons a u ih =>
    simp only [List.cons_append, pathStates, evalStep_cons, ih, Finset.insert_union]

/-- Exact prefix characterization of `pathStates`: `x ∈ pathStates step q u` iff `x` is reached
after some prefix `u.take k` (`k ≤ u.length`). -/
theorem mem_pathStates_iff {α Q : Type} [DecidableEq Q] (step : Q → α → Q) (q : Q) (u : List α)
    (x : Q) :
    x ∈ pathStates step q u ↔ ∃ k ≤ u.length, evalStep step q (u.take k) = x := by
  induction u generalizing q with
  | nil =>
    simp only [pathStates, Finset.mem_singleton, List.length_nil, Nat.le_zero, exists_eq_left,
      List.take_zero, evalStep_nil, eq_comm]
  | cons a u ih =>
    simp only [pathStates, Finset.mem_insert, ih, List.length_cons]
    constructor
    · rintro (rfl | ⟨k, hk, hxk⟩)
      · exact ⟨0, Nat.zero_le _, rfl⟩
      · exact ⟨k + 1, Nat.succ_le_succ hk, hxk⟩
    · rintro ⟨k, hk, hxk⟩
      cases k with
      | zero => exact Or.inl hxk.symm
      | succ k => exact Or.inr ⟨k, Nat.le_of_succ_le_succ hk, hxk⟩

/-- Repeating a nonempty cycle `u` at `q` visits `pathStates A.step q u` infinitely often and
never leaves it. -/
theorem WDMA.infFinset_runFrom_omegaPow {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) (q : Q) (u : List α) (hu : u ≠ []) (hcyc : A.evalFrom q u = q) :
    infFinset (A.runFrom q (omegaPow u hu)) = pathStates A.step q u := by
  have hlen : 0 < u.length := List.length_pos_of_ne_nil hu
  have hper : ∀ k j : ℕ, j ≤ u.length →
      A.runFrom q (omegaPow u hu) (k * u.length + j) = A.evalFrom q (u.take j) := by
    intro k
    induction k with
    | zero =>
      intro j hj
      simp only [Nat.zero_mul, Nat.zero_add]
      rw [A.runFrom_eq_evalFrom_takeOmega]
      congr 1
      apply List.ext_getElem
      · simp [hj]
      · intro i h1 h2
        simp only [takeOmega_getElem, List.getElem_take, omegaPow]
        have hi : i < u.length := by simp only [takeOmega_length] at h1; omega
        simp [Nat.mod_eq_of_lt hi]
    | succ k ih =>
      intro j hj
      have hbase : A.runFrom q (omegaPow u hu) ((k + 1) * u.length) = q := by
        have heq : (k + 1) * u.length = k * u.length + u.length := by
          rw [Nat.add_mul, Nat.one_mul]
        rw [heq, ih u.length le_rfl, List.take_length, hcyc]
      have hdrop : dropOmega ((k + 1) * u.length) (omegaPow u hu) = omegaPow u hu := by
        funext i
        simp only [dropOmega, omegaPow]
        congr 1
        rw [Nat.mul_add_mod_self_right]
      rw [A.runFrom_add, hbase, hdrop]
      have h0 := ih 0 (Nat.zero_le _)
      -- Reduce to the `k = 0` case directly
      rw [A.runFrom_eq_evalFrom_takeOmega]
      congr 1
      apply List.ext_getElem
      · simp [hj]
      · intro i h1 h2
        simp only [takeOmega_getElem, List.getElem_take, omegaPow]
        have hi : i < u.length := by simp only [takeOmega_length] at h1; omega
        simp [Nat.mod_eq_of_lt hi]
  ext x
  rw [mem_infFinset, mem_pathStates_iff]
  constructor
  · intro hx
    obtain ⟨t, -, rfl⟩ := hx 0
    have hdiv : t = (t / u.length) * u.length + t % u.length := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod t u.length).symm
    have hmod : t % u.length ≤ u.length := Nat.le_of_lt (Nat.mod_lt t hlen)
    refine ⟨t % u.length, hmod, ?_⟩
    conv_rhs => rw [hdiv]
    exact (hper (t / u.length) (t % u.length) hmod).symm
  · rintro ⟨j, hj, rfl⟩ n
    refine ⟨n * u.length + j, ?_, ?_⟩
    · have : n ≤ n * u.length := Nat.le_mul_of_pos_right n hlen
      omega
    · exact hper n j hj

/-- Running `A` on `u₀ ++ω u^ω` (where `A.eval u₀ = q` and `u` cycles at `q`) has `infFinset`
equal to `pathStates A.step q u`. -/
theorem WDMA.infFinset_appendOmega_omegaPow {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) (u₀ u : List α) (hu : u ≠ []) (hcyc : A.evalFrom (A.eval u₀) u = A.eval u₀) :
    infFinset (A.run (u₀ ++ω omegaPow u hu)) = pathStates A.step (A.eval u₀) u := by
  rw [← infFinset_shift _ u₀.length]
  have hfun : (fun t => A.run (u₀ ++ω omegaPow u hu) (u₀.length + t)) =
      A.runFrom (A.eval u₀) (omegaPow u hu) := by
    funext t
    exact A.runFrom_appendOmega_add A.start u₀ (omegaPow u hu) t
  rw [hfun]
  exact A.infFinset_runFrom_omegaPow (A.eval u₀) u hu hcyc

/-! ## Section 3: Reachable Loops and Wagner Alternating Chains -/

/-- State `q` is reachable from `p` in `A` via some finite word. -/
def Reachable {α Q : Type} (A : WDMA α Q) (p q : Q) : Prop :=
  ∃ u : List α, A.evalFrom p u = q

/-- State `q` is reachable from `p` in `A` via a nonempty finite word whose visited states all
lie inside `L`. -/
def ReachableInPos {α Q : Type} [DecidableEq Q] (A : WDMA α Q) (L : Finset Q) (p q : Q) : Prop :=
  ∃ u : List α, u ≠ [] ∧ A.evalFrom p u = q ∧ pathStates A.step p u ⊆ L

/-- A finite state subset `L` is a **loop** (reachable strongly connected cycle) of `A` if `L` is
nonempty, reachable from `A.start`, and strongly connected within `L` via nonempty paths. -/
def IsLoop {α Q : Type} [DecidableEq Q] (A : WDMA α Q) (L : Finset Q) : Prop :=
  L.Nonempty ∧
  (∃ q ∈ L, Reachable A A.start q) ∧
  (∀ p ∈ L, ∀ q ∈ L, ReachableInPos A L p q)

/-- The set of all loops of a deterministic Muller automaton `A`. -/
def LoopSet {α Q : Type} [DecidableEq Q] (A : WDMA α Q) : Set (Finset Q) :=
  { L | IsLoop A L }

/-- Reachability is transitive. -/
theorem Reachable.trans {α Q : Type} {A : WDMA α Q} {p q r : Q}
    (h1 : Reachable A p q) (h2 : Reachable A q r) : Reachable A p r := by
  obtain ⟨u, rfl⟩ := h1
  obtain ⟨v, rfl⟩ := h2
  exact ⟨u ++ v, A.evalFrom_append p u v⟩

/-- Every state in a loop `L` is reachable from `A.start`. -/
theorem IsLoop.reachable_mem {α Q : Type} [DecidableEq Q] {A : WDMA α Q} {L : Finset Q}
    (hL : IsLoop A L) {q : Q} (hq : q ∈ L) : Reachable A A.start q := by
  obtain ⟨-, ⟨p, hp, hpReach⟩, hsc⟩ := hL
  obtain ⟨u, -, hu, -⟩ := hsc p hp q hq
  exact hpReach.trans ⟨u, hu⟩

/-- Any loop `L` admits a nonempty cycle word starting and ending at any `q ∈ L` whose exact set
of visited states is `L`. -/
theorem IsLoop.exists_cycle {α Q : Type} [DecidableEq Q] {A : WDMA α Q} {L : Finset Q}
    (hL : IsLoop A L) {q : Q} (hq : q ∈ L) :
    ∃ v : List α, v ≠ [] ∧ A.evalFrom q v = q ∧ pathStates A.step q v = L := by
  obtain ⟨-, -, hsc⟩ := hL
  have hwalk : ∀ (xs : List Q), (∀ x ∈ xs, x ∈ L) →
      ∃ u : List α, A.evalFrom q u = q ∧ pathStates A.step q u ⊆ L ∧
        ∀ x ∈ xs, x ∈ pathStates A.step q u := by
    intro xs
    induction xs with
    | nil =>
      intro _
      refine ⟨[], rfl, ?_, by simp⟩
      simp [pathStates, hq]
    | cons y ys ih =>
      intro hmem
      have hy : y ∈ L := hmem y List.mem_cons_self
      obtain ⟨u, huEq, huSub, huCov⟩ := ih (fun x hx => hmem x (List.mem_cons_of_mem y hx))
      obtain ⟨v1, -, hv1Eq, hv1Sub⟩ := hsc q hq y hy
      obtain ⟨v2, -, hv2Eq, hv2Sub⟩ := hsc y hy q hq
      refine ⟨u ++ v1 ++ v2, ?_, ?_, ?_⟩
      · rw [WDMA.evalFrom_append, WDMA.evalFrom_append, huEq, hv1Eq, hv2Eq]
      · rw [pathStates_append, pathStates_append]
        change pathStates A.step q u ∪ pathStates A.step (A.evalFrom q u) v1 ∪
          pathStates A.step (A.evalFrom q (u ++ v1)) v2 ⊆ L
        rw [WDMA.evalFrom_append, huEq, hv1Eq]
        exact Finset.union_subset (Finset.union_subset huSub hv1Sub) hv2Sub
      · intro x hx
        rw [pathStates_append, pathStates_append]
        change x ∈ pathStates A.step q u ∪ pathStates A.step (A.evalFrom q u) v1 ∪
          pathStates A.step (A.evalFrom q (u ++ v1)) v2
        rw [WDMA.evalFrom_append, huEq, hv1Eq]
        rcases List.mem_cons.mp hx with rfl | hxs
        · exact Finset.mem_union_right _ (self_mem_pathStates A.step x v2)
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (huCov x hxs))
  obtain ⟨u, huEq, huSub, huCov⟩ := hwalk L.toList (fun x hx => Finset.mem_toList.mp hx)
  obtain ⟨v0, hv0Ne, hv0Eq, hv0Sub⟩ := hsc q hq q hq
  refine ⟨v0 ++ u, List.append_ne_nil_of_left_ne_nil hv0Ne u, ?_, ?_⟩
  · rw [WDMA.evalFrom_append, hv0Eq, huEq]
  · apply Finset.Subset.antisymm
    · rw [pathStates_append]
      change pathStates A.step q v0 ∪ pathStates A.step (A.evalFrom q v0) u ⊆ L
      rw [hv0Eq]
      exact Finset.union_subset hv0Sub huSub
    · intro x hx
      rw [pathStates_append]
      change x ∈ pathStates A.step q v0 ∪ pathStates A.step (A.evalFrom q v0) u
      rw [hv0Eq]
      exact Finset.mem_union_right _ (huCov x (Finset.mem_toList.mpr hx))

/-- The set of infinitely-often visited states of any run of a finite `WDMA` is a loop. -/
theorem WDMA.isLoop_infFinset_run {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) (w : OmegaWord α) :
    IsLoop A (infFinset (A.run w)) := by
  refine ⟨infFinset_nonempty _, ?_, ?_⟩
  · obtain ⟨q, hq⟩ := infFinset_nonempty (A.run w)
    obtain ⟨k, -, hk⟩ := (mem_infFinset.mp hq) 0
    refine ⟨q, hq, takeOmega k w, ?_⟩
    change A.eval (takeOmega k w) = q
    rw [← A.run_eq_eval_takeOmega, hk]
  · intro p hp q hq
    obtain ⟨N, hN⟩ := exists_tail_mem_infFinset (A.run w)
    obtain ⟨t1, ht1, hrt1⟩ := (mem_infFinset.mp hp) N
    obtain ⟨t2, ht2, hrt2⟩ := (mem_infFinset.mp hq) (t1 + 1)
    let u := takeOmega (t2 - t1) (dropOmega t1 w)
    refine ⟨u, ?_, ?_, ?_⟩
    · intro hu
      have hlen : u.length = t2 - t1 := takeOmega_length _ _
      rw [hu] at hlen
      simp only [List.length_nil] at hlen
      omega
    · have hrun := A.runFrom_add A.start w t1 (t2 - t1)
      have hadd : t1 + (t2 - t1) = t2 := by omega
      rw [hadd] at hrun
      change A.run w t2 = A.runFrom (A.run w t1) (dropOmega t1 w) (t2 - t1) at hrun
      rw [hrt1, hrt2, A.runFrom_eq_evalFrom_takeOmega] at hrun
      exact hrun.symm
    · intro x hx
      rw [mem_pathStates_iff] at hx
      obtain ⟨k, hk, rfl⟩ := hx
      have hku : k ≤ t2 - t1 := by simpa [u] using hk
      have htake : u.take k = takeOmega k (dropOmega t1 w) := (takeOmega_eq_take hku _).symm
      change A.evalFrom p (u.take k) ∈ infFinset (A.run w)
      rw [htake, ← A.runFrom_eq_evalFrom_takeOmega, ← hrt1]
      have hrun := A.runFrom_add A.start w t1 k
      change A.run w (t1 + k) = A.runFrom (A.run w t1) (dropOmega t1 w) k at hrun
      rw [← hrun]
      exact hN (t1 + k) (by omega)

/-- Exact characterization of loops: `L` is a loop of `A` iff `L = infFinset (A.run w)` for some
infinite word `w`. -/
theorem isLoop_iff_exists_infFinset {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) (L : Finset Q) :
    IsLoop A L ↔ ∃ w : OmegaWord α, infFinset (A.run w) = L := by
  constructor
  · intro hL
    obtain ⟨q, hq⟩ := hL.1
    obtain ⟨u₀, hu₀⟩ := hL.reachable_mem hq
    change A.eval u₀ = q at hu₀
    obtain ⟨v, hvNe, hvEq, hvStates⟩ := hL.exists_cycle hq
    refine ⟨u₀ ++ω omegaPow v hvNe, ?_⟩
    rw [A.infFinset_appendOmega_omegaPow u₀ v hvNe]
    · rw [hu₀, hvStates]
    · rw [hu₀, hvEq]
  · rintro ⟨w, rfl⟩
    exact A.isLoop_infFinset_run w

/-- An alternating strict inclusion chain of loops of `A`, starting with acceptance polarity `b`
(`true` for accepting, `false` for rejecting). -/
def IsAltChain {α Q : Type} [DecidableEq Q] (A : WDMA α Q) (b : Bool)
    (c : List (Finset Q)) : Prop :=
  (∀ L ∈ c, IsLoop A L) ∧
  c.Pairwise (· ⊂ ·) ∧
  (∀ (i : ℕ) (hi : i < c.length), A.accept c[i] = if i % 2 = 0 then b else !b)

/-- The empty list is trivially an alternating chain of either starting polarity. -/
theorem isAltChain_nil {α Q : Type} [DecidableEq Q] (A : WDMA α Q) (b : Bool) :
    IsAltChain A b [] := by
  refine ⟨by simp, List.Pairwise.nil, ?_⟩
  intro i hi
  simp at hi

/-- Any prefix `c.take k` of an alternating chain is again an alternating chain of the same
starting polarity. -/
theorem IsAltChain.take {α Q : Type} [DecidableEq Q] {A : WDMA α Q} {b : Bool}
    {c : List (Finset Q)} (hc : IsAltChain A b c) (k : ℕ) :
    IsAltChain A b (c.take k) := by
  rcases hc with ⟨hloop, hpair, halt⟩
  refine ⟨fun L hL => hloop L (List.mem_of_mem_take hL), hpair.take, ?_⟩
  intro i hi
  have hle : (c.take k).length ≤ c.length := List.length_take_le' k c
  have hilt : i < c.length := Nat.lt_of_lt_of_le hi hle
  rw [List.getElem_take]
  exact halt i hilt

/-- The tail `c.tail` of an alternating chain is an alternating chain of the opposite starting
polarity. -/
theorem IsAltChain.tail {α Q : Type} [DecidableEq Q] {A : WDMA α Q} {b : Bool}
    {c : List (Finset Q)} (hc : IsAltChain A b c) :
    IsAltChain A (!b) c.tail := by
  cases c with
  | nil => exact isAltChain_nil A (!b)
  | cons L cs =>
    rcases hc with ⟨hloop, hpair, halt⟩
    refine ⟨fun M hM => hloop M (List.mem_cons_of_mem L hM), (List.pairwise_cons.mp hpair).2, ?_⟩
    intro i hi
    simp only [List.tail_cons] at hi ⊢
    have h1 := halt (i + 1) (Nat.succ_lt_succ hi)
    simp only [List.getElem_cons_succ] at h1
    rw [h1]
    by_cases hev : i % 2 = 0
    · have hodd : (i + 1) % 2 ≠ 0 := by omega
      simp [hev, hodd]
    · have hne : (i + 1) % 2 = 0 := by omega
      simp [hev, hne]

/-- Every element in a strictly ascending chain of nonempty subsets has cardinality at least
`i + 1`. -/
theorem IsAltChain.card_ge {α Q : Type} [DecidableEq Q] {A : WDMA α Q} {b : Bool}
    {c : List (Finset Q)} (hc : IsAltChain A b c) :
    ∀ (i : ℕ) (hi : i < c.length), i + 1 ≤ c[i].card := by
  intro i
  induction i with
  | zero =>
    intro hi
    exact Finset.card_pos.mpr (hc.1 c[0] (List.getElem_mem hi)).1
  | succ i ih =>
    intro hi
    have hlt : i < c.length := Nat.lt_of_succ_lt hi
    have hsub : c[i] ⊂ c[i + 1] :=
      List.pairwise_iff_getElem.mp hc.2.1 i (i + 1) hlt hi (Nat.lt_succ_self i)
    have hcard : c[i].card < c[i + 1].card := Finset.card_lt_card hsub
    have hprev := ih hlt
    omega

/-- The length of any alternating chain of loops in a finite `WDMA` is bounded by `Fintype.card Q`. -/
theorem IsAltChain.length_le_card {α Q : Type} [Fintype Q] [DecidableEq Q]
    {A : WDMA α Q} {b : Bool} {c : List (Finset Q)} (hc : IsAltChain A b c) :
    c.length ≤ Fintype.card Q := by
  cases hlen : c.length with
  | zero => exact Nat.zero_le _
  | succ k =>
    have hk : k < c.length := by omega
    have h1 := hc.card_ge k hk
    have h2 : c[k].card ≤ Fintype.card Q := Finset.card_le_univ c[k]
    omega

/-- Maximum length of an alternating chain of loops in `A` starting with polarity `b`
(`true` = positive index `d⁺(A)`, `false` = negative index `d⁻(A)`). -/
noncomputable def chainIdx {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) (b : Bool) : ℕ := by
  classical
  exact ((Finset.range (Fintype.card Q + 1)).filter
    (fun k => ∃ c : List (Finset Q), c.length = k ∧ IsAltChain A b c)).sup id

/-- The positive Wagner chain index `d⁺(A)`: maximum length of an alternating loop chain starting
with an accepting loop. -/
noncomputable abbrev posChainIdx {α Q : Type} [Fintype Q] [DecidableEq Q] (A : WDMA α Q) : ℕ :=
  chainIdx A true

/-- The negative Wagner chain index `d⁻(A)`: maximum length of an alternating loop chain starting
with a rejecting loop. -/
noncomputable abbrev negChainIdx {α Q : Type} [Fintype Q] [DecidableEq Q] (A : WDMA α Q) : ℕ :=
  chainIdx A false

/-- The Wagner alternation index `max (d⁺(A)) (d⁻(A))` of a `WDMA`. -/
noncomputable def wagnerIndex {α Q : Type} [Fintype Q] [DecidableEq Q] (A : WDMA α Q) : ℕ :=
  max (posChainIdx A) (negChainIdx A)

/-- Existence of an alternating chain of length `k` implies `k ≤ chainIdx A b`. -/
theorem length_le_chainIdx {α Q : Type} [Fintype Q] [DecidableEq Q]
    {A : WDMA α Q} {b : Bool} {c : List (Finset Q)} (hc : IsAltChain A b c) :
    c.length ≤ chainIdx A b := by
  classical
  have hmem : c.length ∈ (Finset.range (Fintype.card Q + 1)).filter
      (fun k => ∃ c' : List (Finset Q), c'.length = k ∧ IsAltChain A b c') := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le hc.length_le_card, c, rfl, hc⟩
  exact Finset.le_sup (f := id) hmem

/-- `chainIdx A b` is itself achieved by an alternating chain of exact length `chainIdx A b`. -/
theorem exists_altChain_eq_chainIdx {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) (b : Bool) :
    ∃ c : List (Finset Q), c.length = chainIdx A b ∧ IsAltChain A b c := by
  classical
  let S := (Finset.range (Fintype.card Q + 1)).filter
    (fun k => ∃ c : List (Finset Q), c.length = k ∧ IsAltChain A b c)
  have hne : S.Nonempty := by
    refine ⟨0, ?_⟩
    simp only [S, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.succ_pos _, [], rfl, isAltChain_nil A b⟩
  obtain ⟨k, hkMem, hkSup⟩ := Finset.exists_mem_eq_sup S hne id
  have hspec := (Finset.mem_filter.mp hkMem).2
  change chainIdx A b = k at hkSup
  rwa [hkSup]

/-- Characterization: `k ≤ chainIdx A b` iff there exists an alternating chain of length `k`. -/
theorem le_chainIdx_iff {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) (b : Bool) (k : ℕ) :
    k ≤ chainIdx A b ↔ ∃ c : List (Finset Q), c.length = k ∧ IsAltChain A b c := by
  constructor
  · intro hk
    obtain ⟨c, hclen, hc⟩ := exists_altChain_eq_chainIdx A b
    refine ⟨c.take k, ?_, hc.take k⟩
    rw [List.length_take, hclen, Nat.min_eq_left hk]
  · rintro ⟨c, rfl, hc⟩
    exact length_le_chainIdx hc

/-- Characterization: `chainIdx A b < m` iff every alternating chain of polarity `b` has length
strictly less than `m`. -/
theorem chainIdx_lt_iff {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) (b : Bool) (m : ℕ) :
    chainIdx A b < m ↔ ∀ c : List (Finset Q), IsAltChain A b c → c.length < m := by
  constructor
  · intro h c hc
    exact Nat.lt_of_le_of_lt (length_le_chainIdx hc) h
  · intro h
    obtain ⟨c, hclen, hc⟩ := exists_altChain_eq_chainIdx A b
    rw [← hclen]
    exact h c hc

/-- Characterization: `chainIdx A b ≤ m` iff every alternating chain of polarity `b` has length
at most `m`. -/
theorem chainIdx_le_iff {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) (b : Bool) (m : ℕ) :
    chainIdx A b ≤ m ↔ ∀ c : List (Finset Q), IsAltChain A b c → c.length ≤ m := by
  constructor
  · intro h c hc
    exact Nat.le_trans (length_le_chainIdx hc) h
  · intro h
    obtain ⟨c, hclen, hc⟩ := exists_altChain_eq_chainIdx A b
    rw [← hclen]
    exact h c hc

/-- Dropping the first element of a chain shows `chainIdx A b ≤ chainIdx A (!b) + 1`. -/
theorem chainIdx_le_not_succ {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) (b : Bool) :
    chainIdx A b ≤ chainIdx A (!b) + 1 := by
  obtain ⟨c, hclen, hc⟩ := exists_altChain_eq_chainIdx A b
  rw [← hclen]
  cases c with
  | nil => simp
  | cons L cs =>
    have htail : IsAltChain A (!b) cs := hc.tail
    have hle := length_le_chainIdx htail
    simp only [List.length_cons]
    omega

/-- `d⁺(A) ≤ d⁻(A) + 1`. -/
theorem posChainIdx_le_neg_succ {α Q : Type} [Fintype Q] [DecidableEq Q] (A : WDMA α Q) :
    posChainIdx A ≤ negChainIdx A + 1 :=
  chainIdx_le_not_succ A true

/-- `d⁻(A) ≤ d⁺(A) + 1`. -/
theorem negChainIdx_le_pos_succ {α Q : Type} [Fintype Q] [DecidableEq Q] (A : WDMA α Q) :
    negChainIdx A ≤ posChainIdx A + 1 :=
  chainIdx_le_not_succ A false

/-- For any `WDPA` `P` of index `(m, s)`, `P.toWDMA` satisfies `chainIdx P.toWDMA (decide (s = 1)) < m`. -/
theorem WDPA.chainIdx_lt_of_hasIndex {α Q : Type} [Fintype Q] [DecidableEq Q]
    (P : WDPA α Q) {m : ℕ} {s : Fin 2} (hidx : P.HasIndex m s) :
    chainIdx P.toWDMA (decide (s = 1)) < m := by
  rw [chainIdx_lt_iff]
  intro c hc
  by_cases hlen : c.length = 0
  · rcases hc with ⟨-, -, -⟩
    by_contra hm0
    have hm : m = 0 := by omega
    -- Wait: if m = 0, then `c.length < 0` is impossible; need `m ≥ 1` or nonempty Q.
    -- Actually, if `c.length = 0`, `m` could be `0` if `Q` is empty; handle `Q` nonempty via `P.start`!
    have hst := hidx P.start
    omega
  · have hmono : ∀ i (hi : i < c.length), s.val + i + 1 ≤ P.maxPrio c[i] := by
      intro i
      induction i with
      | zero =>
        intro hi
        have hne : c[0].Nonempty := (hc.1 c[0] (List.getElem_mem hi)).1
        obtain ⟨q, hqMem, hqMax⟩ := Finset.exists_mem_eq_sup c[0] hne P.prio
        have hge : s.val ≤ P.maxPrio c[0] := by
          rw [WDPA.maxPrio, hqMax]
          exact (hidx q).1
        have hacc := hc.2.2 0 hi
        simp only [Nat.zero_mod, ↓reduceIte, WDPA.toWDMA] at hacc
        rcases s with ⟨_ | _ | sv, hsv⟩
        · have hdec : decide ((⟨0, hsv⟩ : Fin 2) = 1) = false := rfl
          rw [hdec] at hacc
          have hfalse : ¬ (c[0].Nonempty ∧ P.maxPrio c[0] % 2 = 0) :=
            decide_eq_false_iff_not.mp hacc
          have hodd : P.maxPrio c[0] % 2 ≠ 0 := fun h2 => hfalse ⟨hne, h2⟩
          dsimp only at hge ⊢
          omega
        · have hdec : decide ((⟨1, hsv⟩ : Fin 2) = 1) = true := rfl
          rw [hdec] at hacc
          have htrue : c[0].Nonempty ∧ P.maxPrio c[0] % 2 = 0 :=
            decide_eq_true_eq.mp hacc
          dsimp only at hge ⊢
          omega
        · omega
      | succ i ih =>
        intro hi
        have hilt : i < c.length := Nat.lt_of_succ_lt hi
        have hsub : c[i] ⊂ c[i + 1] :=
          List.pairwise_iff_getElem.mp hc.2.1 i (i + 1) hilt hi (Nat.lt_succ_self i)
        have hle : P.maxPrio c[i] ≤ P.maxPrio c[i + 1] := Finset.sup_mono hsub.subset
        have hne : P.maxPrio c[i] ≠ P.maxPrio c[i + 1] := by
          intro heq
          have h1 := hc.2.2 i hilt
          have h2 := hc.2.2 (i + 1) hi
          have hne1 : c[i].Nonempty := (hc.1 c[i] (List.getElem_mem hilt)).1
          have hne2 : c[i + 1].Nonempty := (hc.1 c[i + 1] (List.getElem_mem hi)).1
          simp only [WDPA.toWDMA, hne1, hne2, true_and, heq] at h1 h2
          have hdiff : (if i % 2 = 0 then decide (s = 1) else !decide (s = 1)) ≠
              (if (i + 1) % 2 = 0 then decide (s = 1) else !decide (s = 1)) := by
            by_cases hev : i % 2 = 0
            · have hodd : (i + 1) % 2 ≠ 0 := by omega
              simp [hev, hodd]
            · have hev' : (i + 1) % 2 = 0 := by omega
              simp [hev, hev']
          exact hdiff (h1.symm.trans h2)
        have hprev := ih hilt
        omega
    have hlast : c.length - 1 < c.length := by omega
    have hlb := hmono (c.length - 1) hlast
    have hne : c[c.length - 1].Nonempty := (hc.1 _ (List.getElem_mem hlast)).1
    obtain ⟨q, -, hqMax⟩ := Finset.exists_mem_eq_sup c[c.length - 1] hne P.prio
    have hub : P.maxPrio c[c.length - 1] < s.val + m := by
      rw [WDPA.maxPrio, hqMax]
      exact (hidx q).2
    omega

/-! ## Section 4: Bottom-SCC Lifting and Language Invariance of `chainIdx` -/

/-- Words built by concatenating elements of a given list of generator words `vs`. -/
inductive WordConcat {α : Type} (vs : List (List α)) : List α → Prop where
  | nil : WordConcat vs []
  | cons {v w : List α} : v ∈ vs → WordConcat vs w → WordConcat vs (v ++ w)

/-- `WordConcat` is closed under list concatenation. -/
theorem WordConcat.append {α : Type} {vs : List (List α)} {u w : List α}
    (hu : WordConcat vs u) (hw : WordConcat vs w) : WordConcat vs (u ++ w) := by
  induction hu with
  | nil => exact hw
  | cons hv _ ih =>
    rw [List.append_assoc]
    exact WordConcat.cons hv ih

/-- Enlarging the generator list preserves `WordConcat`. -/
theorem WordConcat.mono {α : Type} {vs₁ vs₂ : List (List α)}
    (hsub : ∀ v ∈ vs₁, v ∈ vs₂) {u : List α} (hu : WordConcat vs₁ u) :
    WordConcat vs₂ u := by
  induction hu with
  | nil => exact WordConcat.nil
  | cons hv _ ih => exact WordConcat.cons (hsub _ hv) ih

/-- A single generator word belongs to `WordConcat vs`. -/
theorem WordConcat.single {α : Type} {vs : List (List α)} {v : List α} (hv : v ∈ vs) :
    WordConcat vs v := by
  simpa using WordConcat.cons hv WordConcat.nil

/-- If every generator word in `vs` cycles at `q` while staying inside `L`, then every word in
`WordConcat vs` cycles at `q` while staying inside `L`. -/
theorem WordConcat.eval_and_states {α Q : Type} [DecidableEq Q]
    {A : WDMA α Q} {q : Q} {L : Finset Q} (hq : q ∈ L) {vs : List (List α)}
    (hgen : ∀ v ∈ vs, A.evalFrom q v = q ∧ pathStates A.step q v ⊆ L)
    {u : List α} (hu : WordConcat vs u) :
    A.evalFrom q u = q ∧ pathStates A.step q u ⊆ L := by
  induction hu with
  | nil =>
    exact ⟨rfl, by simp [pathStates, hq]⟩
  | @cons v w hv _ ih =>
    obtain ⟨hvEq, hvSub⟩ := hgen v hv
    obtain ⟨hwEq, hwSub⟩ := ih
    refine ⟨?_, ?_⟩
    · rw [WDMA.evalFrom_append, hvEq, hwEq]
    · rw [pathStates_append]
      change pathStates A.step q v ∪ pathStates A.step (A.evalFrom q v) w ⊆ L
      rw [hvEq]
      exact Finset.union_subset hvSub hwSub

/-- Bottom-SCC lemma: in any finite automaton `B` under transitions generated by `vs`, from any
state `p₀` there is a reachable state `p*` whose reachable set is minimal (hence every state
reachable from `p*` can return to `p*`). -/
theorem exists_bottom_scc_state {α Q : Type} [Fintype Q] [DecidableEq Q]
    (B : WDMA α Q) (vs : List (List α)) (p₀ : Q) :
    ∃ pStar : Q,
      (∃ u : List α, WordConcat vs u ∧ B.evalFrom p₀ u = pStar) ∧
      (∀ x : Q, (∃ u : List α, WordConcat vs u ∧ B.evalFrom pStar u = x) →
        ∃ w : List α, WordConcat vs w ∧ B.evalFrom x w = pStar) := by
  classical
  let reach : Q → Finset Q := fun p =>
    Finset.univ.filter (fun x => ∃ u : List α, WordConcat vs u ∧ B.evalFrom p u = x)
  have hmem_self : ∀ p, p ∈ reach p := fun p => by
    simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨[], WordConcat.nil, rfl⟩
  have hne : (reach p₀).Nonempty := ⟨p₀, hmem_self p₀⟩
  obtain ⟨pStar, hpMem, hpMin⟩ := Finset.exists_min_image (reach p₀) (fun p => (reach p).card) hne
  have hpReach : ∃ u : List α, WordConcat vs u ∧ B.evalFrom p₀ u = pStar :=
    (Finset.mem_filter.mp hpMem).2
  refine ⟨pStar, hpReach, ?_⟩
  intro x hx
  have hsub : reach x ⊆ reach pStar := by
    intro y hy
    simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    obtain ⟨u₁, hu₁, rfl⟩ := hx
    obtain ⟨u₂, hu₂, rfl⟩ := hy
    exact ⟨u₁ ++ u₂, hu₁.append hu₂, B.evalFrom_append pStar u₁ u₂⟩
  have hxInP0 : x ∈ reach p₀ := by
    simp only [reach, Finset.mem_filter, Finset.mem_univ, true_and]
    obtain ⟨u₀, hu₀, rfl⟩ := hpReach
    obtain ⟨u₁, hu₁, rfl⟩ := hx
    exact ⟨u₀ ++ u₁, hu₀.append hu₁, B.evalFrom_append p₀ u₀ u₁⟩
  have hcard : (reach pStar).card ≤ (reach x).card := hpMin x hxInP0
  have heq : reach x = reach pStar := Finset.eq_of_subset_of_card_le hsub hcard
  have hmem : pStar ∈ reach x := by rw [heq]; exact hmem_self pStar
  exact (Finset.mem_filter.mp hmem).2

/-- Lifting a nested family of cycle generators into a single state `p*` of `B` that lies in a
bottom SCC for every prefix `{v_0, ..., v_i}` simultaneously. -/
theorem exists_nested_bottom_scc {α Q : Type} [Fintype Q] [DecidableEq Q]
    (B : WDMA α Q) (vs : List (List α)) (p₀ : Q) :
    ∃ pStar : Q,
      (∃ u : List α, WordConcat vs u ∧ B.evalFrom p₀ u = pStar) ∧
      (∀ (i : ℕ) (_ : i < vs.length) (x : Q),
        (∃ u : List α, WordConcat (vs.take (i + 1)) u ∧ B.evalFrom pStar u = x) →
        ∃ w : List α, WordConcat (vs.take (i + 1)) w ∧ B.evalFrom x w = pStar) := by
  induction vs using List.reverseRecOn generalizing p₀ with
  | nil =>
    refine ⟨p₀, ⟨[], WordConcat.nil, rfl⟩, ?_⟩
    intro i hi
    simp at hi
  | append_singleton vs v ih =>
    obtain ⟨pTop, ⟨uTop, huTopW, huTopEq⟩, hpTop⟩ :=
      exists_bottom_scc_state B (vs ++ [v]) p₀
    obtain ⟨pStar, ⟨uLow, huLowW, huLowEq⟩, hpLow⟩ := ih pTop
    have hLowInTop : WordConcat (vs ++ [v]) uLow :=
      huLowW.mono (fun x hx => List.mem_append_left [v] hx)
    refine ⟨pStar, ⟨uTop ++ uLow, huTopW.append hLowInTop, by
        rw [B.evalFrom_append, huTopEq, huLowEq]⟩, ?_⟩
    intro i hi x hx
    rw [List.length_append, List.length_singleton] at hi
    by_cases hlt : i < vs.length
    · have htake : (vs ++ [v]).take (i + 1) = vs.take (i + 1) := by
        rw [List.take_append_of_le_length (by omega)]
      rw [htake] at hx ⊢
      exact hpLow i hlt x hx
    · have hieq : i = vs.length := by omega
      subst hieq
      have htake : (vs ++ [v]).take (vs.length + 1) = vs ++ [v] := by
        rw [List.take_of_length_le (by simp)]
      rw [htake] at hx ⊢
      obtain ⟨ux, huxW, huxEq⟩ := hx
      have hxFromTop : ∃ u, WordConcat (vs ++ [v]) u ∧ B.evalFrom pTop u = x :=
        ⟨uLow ++ ux, hLowInTop.append huxW, by rw [B.evalFrom_append, huLowEq, huxEq]⟩
      obtain ⟨wBack, hwBackW, hwBackEq⟩ := hpTop x hxFromTop
      exact ⟨wBack ++ uLow, hwBackW.append hLowInTop, by
        rw [B.evalFrom_append, hwBackEq, huLowEq]⟩

/-- Concatenates `f 0 ++ f 1 ++ ... ++ f i` for a family of finite words `f : ℕ → List α`. -/
def prefixConcat {α : Type} (f : ℕ → List α) : ℕ → List α
  | 0 => f 0
  | i + 1 => prefixConcat f i ++ f (i + 1)

/-- Any alternating loop chain in `A` transfers to an alternating loop chain of the exact same
length and starting polarity in any language-equivalent `WDMA` `B`. -/
theorem exists_altChain_of_lang_eq {α Q₁ Q₂ : Type}
    [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (A : WDMA α Q₁) (B : WDMA α Q₂) (hlang : A.lang = B.lang)
    {b : Bool} {c : List (Finset Q₁)} (hc : IsAltChain A b c) :
    ∃ c' : List (Finset Q₂), c'.length = c.length ∧ IsAltChain B b c' := by
  cases c with
  | nil => exact ⟨[], rfl, isAltChain_nil B b⟩
  | cons L₀ cs =>
    let chain := L₀ :: cs
    have hL₀ : IsLoop A L₀ := hc.1 L₀ List.mem_cons_self
    obtain ⟨q₀, hq₀⟩ := hL₀.1
    obtain ⟨u₀, hu₀⟩ := hL₀.reachable_mem hq₀
    have hq_mem : ∀ (i : ℕ) (hi : i < chain.length), q₀ ∈ chain[i] := by
      intro i hi
      cases i with
      | zero => exact hq₀
      | succ j =>
        have hsub : chain[0] ⊂ chain[j + 1] :=
          List.pairwise_iff_getElem.mp hc.2.1 0 (j + 1) (Nat.zero_lt_succ _) hi (Nat.zero_lt_succ j)
        exact hsub.subset hq₀
    have hcyc_ex : ∀ i : Fin chain.length,
        ∃ v : List α, v ≠ [] ∧ A.evalFrom q₀ v = q₀ ∧ pathStates A.step q₀ v = chain[i.val] := by
      intro i
      exact (hc.1 chain[i.val] (List.getElem_mem i.isLt)).exists_cycle (hq_mem i.val i.isLt)
    choose vGen hvNe hvEq hvStates using hcyc_ex
    let vs : List (List α) := List.ofFn vGen
    have hvsLen : vs.length = chain.length := List.length_ofFn
    let p₀ : Q₂ := B.eval u₀
    obtain ⟨pStar, ⟨uReach, huReachW, huReachEq⟩, hpStar⟩ := exists_nested_bottom_scc B vs p₀
    -- Helper: every generator in `vs.take (i + 1)` cycles at `q₀` inside `chain[i]`.
    have hgen_sub : ∀ (i : ℕ) (hi : i < chain.length) (v : List α),
        v ∈ vs.take (i + 1) → A.evalFrom q₀ v = q₀ ∧ pathStates A.step q₀ v ⊆ chain[i] := by
      intro i hi v hv
      obtain ⟨k, hkLen, hkEq⟩ := List.mem_iff_getElem.mp hv
      have hkLt : k < i + 1 := by
        have h1 : (vs.take (i + 1)).length ≤ i + 1 := List.length_take_le (i + 1) vs
        omega
      have hkChain : k < chain.length := by omega
      have hkVs : k < vs.length := by rw [hvsLen]; exact hkChain
      simp only [List.getElem_take] at hkEq
      have hv_eq : v = vGen ⟨k, hkChain⟩ := by
        rw [← hkEq]
        simp only [vs, List.getElem_ofFn]
      rw [hv_eq]
      refine ⟨hvEq ⟨k, hkChain⟩, ?_⟩
      rw [hvStates ⟨k, hkChain⟩]
      by_cases hki : k = i
      · subst hki; exact Finset.Subset.refl _
      · exact (List.pairwise_iff_getElem.mp hc.2.1 k i hkChain hi (by omega)).subset
    -- For each `i < chain.length`, build a cycle `cWord i` at `pStar` starting with `vGen i`.
    have hcWord_ex : ∀ i : Fin chain.length,
        ∃ w : List α, w ≠ [] ∧ WordConcat (vs.take (i.val + 1)) w ∧
          B.evalFrom pStar w = pStar ∧
          A.evalFrom q₀ w = q₀ ∧ pathStates A.step q₀ w = chain[i.val] := by
      intro i
      have hvMem : vGen i ∈ vs.take (i.val + 1) := by
        rw [List.mem_iff_getElem]
        have hlenTake : (vs.take (i.val + 1)).length = i.val + 1 := by
          rw [List.length_take, hvsLen, Nat.min_eq_left (Nat.succ_le_of_lt i.isLt)]
        refine ⟨i.val, by omega, ?_⟩
        simp only [List.getElem_take, vs, List.getElem_ofFn]
      have hx : ∃ u, WordConcat (vs.take (i.val + 1)) u ∧
          B.evalFrom pStar u = B.evalFrom pStar (vGen i) :=
        ⟨vGen i, WordConcat.single hvMem, rfl⟩
      obtain ⟨e, heW, heEq⟩ := hpStar i.val (by rw [hvsLen]; exact i.isLt) _ hx
      refine ⟨vGen i ++ e, List.append_ne_nil_of_left_ne_nil (hvNe i) e,
        WordConcat.cons hvMem heW, ?_, ?_, ?_⟩
      · rw [B.evalFrom_append, heEq]
      · obtain ⟨heA, -⟩ := WordConcat.eval_and_states (hq_mem i.val i.isLt)
          (hgen_sub i.val i.isLt) heW
        rw [A.evalFrom_append, hvEq i, heA]
      · obtain ⟨-, heSub⟩ := WordConcat.eval_and_states (hq_mem i.val i.isLt)
          (hgen_sub i.val i.isLt) heW
        rw [pathStates_append]
        change pathStates A.step q₀ (vGen i) ∪ pathStates A.step (A.evalFrom q₀ (vGen i)) e =
          chain[i.val]
        rw [hvEq i, hvStates i]
        exact Finset.union_eq_left.mpr heSub
    choose cWord hcWordNe hcWordW hcWordB hcWordA hcWordStates using hcWord_ex
    -- Build cumulative words `dWord i = cWord 0 ++ cWord 1 ++ ... ++ cWord i`.
    let cPad : ℕ → List α := fun i => if h : i < chain.length then cWord ⟨i, h⟩ else []
    let dWord : ℕ → List α := prefixConcat cPad
    have hcPad_eq : ∀ (i : ℕ) (hi : i < chain.length), cPad i = cWord ⟨i, hi⟩ := by
      intro i hi
      simp [cPad, hi]
    have hdWord_props : ∀ (i : ℕ) (hi : i < chain.length),
        dWord i ≠ [] ∧
        B.evalFrom pStar (dWord i) = pStar ∧
        A.evalFrom q₀ (dWord i) = q₀ ∧
        pathStates A.step q₀ (dWord i) = chain[i] ∧
        (∀ (j : ℕ), j ≤ i →
          pathStates B.step pStar (dWord j) ⊆ pathStates B.step pStar (dWord i)) := by
      intro i
      induction i with
      | zero =>
        intro hi
        have h0 : dWord 0 = cWord ⟨0, hi⟩ := hcPad_eq 0 hi
        rw [h0]
        refine ⟨hcWordNe ⟨0, hi⟩, hcWordB ⟨0, hi⟩, hcWordA ⟨0, hi⟩, hcWordStates ⟨0, hi⟩, ?_⟩
        intro j hj
        have hj0 : j = 0 := by omega
        subst hj0
        rw [h0]
      | succ i ih =>
        intro hi
        have hilt : i < chain.length := Nat.lt_of_succ_lt hi
        obtain ⟨hNe, hB, hA, hSt, hMono⟩ := ih hilt
        have hstep : dWord (i + 1) = dWord i ++ cWord ⟨i + 1, hi⟩ := by
          change dWord i ++ cPad (i + 1) = _
          rw [hcPad_eq (i + 1) hi]
        rw [hstep]
        refine ⟨List.append_ne_nil_of_left_ne_nil hNe _, ?_, ?_, ?_, ?_⟩
        · rw [B.evalFrom_append, hB, hcWordB ⟨i + 1, hi⟩]
        · rw [A.evalFrom_append, hA, hcWordA ⟨i + 1, hi⟩]
        · rw [pathStates_append]
          change pathStates A.step q₀ (dWord i) ∪
            pathStates A.step (A.evalFrom q₀ (dWord i)) (cWord ⟨i + 1, hi⟩) = chain[i + 1]
          rw [hA, hSt, hcWordStates ⟨i + 1, hi⟩]
          have hsub : chain[i] ⊆ chain[i + 1] :=
            (List.pairwise_iff_getElem.mp hc.2.1 i (i + 1) hilt hi (Nat.lt_succ_self i)).subset
          exact Finset.union_eq_right.mpr hsub
        · intro j hj
          by_cases hji : j = i + 1
          · subst hji; rw [hstep]
          · have hle : j ≤ i := by omega
            have hsub := hMono j hle
            rw [pathStates_append]
            exact Finset.Subset.trans hsub Finset.subset_union_left
    -- `A.eval (u₀ ++ uReach) = q₀` and `B.eval (u₀ ++ uReach) = pStar`.
    have hAReach : A.eval (u₀ ++ uReach) = q₀ := by
      have hlast : chain.length - 1 < chain.length := Nat.sub_lt (Nat.succ_pos _) Nat.zero_lt_one
      have htakeAll : vs.take (chain.length - 1 + 1) = vs := by
        rw [List.take_of_length_le (by rw [hvsLen]; omega)]
      have huW' : WordConcat (vs.take (chain.length - 1 + 1)) uReach := by
        rw [htakeAll]; exact huReachW
      obtain ⟨hEq, -⟩ := WordConcat.eval_and_states (hq_mem (chain.length - 1) hlast)
        (hgen_sub (chain.length - 1) hlast) huW'
      simp only [WDMA.eval, WDMA.evalFrom_append]
      rw [hu₀, hEq]
    have hBReach : B.eval (u₀ ++ uReach) = pStar := by
      simp only [WDMA.eval, WDMA.evalFrom_append]
      exact huReachEq
    -- Define the lifted chain `c'` in `B`.
    let c' : List (Finset Q₂) :=
      List.ofFn (fun i : Fin chain.length => pathStates B.step pStar (dWord i.val))
    have hc'Len : c'.length = chain.length := List.length_ofFn
    have hc'Acc : ∀ (i : ℕ) (hi : i < chain.length),
        B.accept (pathStates B.step pStar (dWord i)) = A.accept chain[i] ∧
        IsLoop B (pathStates B.step pStar (dWord i)) := by
      intro i hi
      obtain ⟨hNe, hB, hA, hSt, -⟩ := hdWord_props i hi
      let w := (u₀ ++ uReach) ++ω omegaPow (dWord i) hNe
      have hInfA : infFinset (A.run w) = chain[i] := by
        rw [A.infFinset_appendOmega_omegaPow (u₀ ++ uReach) (dWord i) hNe]
        · rw [hAReach, hSt]
        · rw [hAReach, hA]
      have hInfB : infFinset (B.run w) = pathStates B.step pStar (dWord i) := by
        rw [B.infFinset_appendOmega_omegaPow (u₀ ++ uReach) (dWord i) hNe]
        · rw [hBReach]
        · rw [hBReach, hB]
      have hiff : A.Accepts w ↔ B.Accepts w := by
        change w ∈ A.lang ↔ w ∈ B.lang
        rw [hlang]
      simp only [WDMA.Accepts, hInfA, hInfB] at hiff
      refine ⟨Bool.eq_iff_iff.mpr hiff.symm, ?_⟩
      rw [isLoop_iff_exists_infFinset]
      exact ⟨w, hInfB⟩
    refine ⟨c', hc'Len, ?_, ?_, ?_⟩
    · intro M hM
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hM
      have hi' : i < chain.length := by rwa [hc'Len] at hi
      simp only [c', List.getElem_ofFn]
      exact (hc'Acc i hi').2
    · rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      have hi' : i < chain.length := by rwa [hc'Len] at hi
      have hj' : j < chain.length := by rwa [hc'Len] at hj
      simp only [c', List.getElem_ofFn]
      -- Use immediate step `i < i + 1 ≤ j` to show strict inclusion.
      have hi1 : i + 1 < chain.length := by omega
      have hsub1 : pathStates B.step pStar (dWord i) ⊆
          pathStates B.step pStar (dWord (i + 1)) :=
        (hdWord_props (i + 1) hi1).2.2.2.2 i (Nat.le_succ i)
      have hsub2 : pathStates B.step pStar (dWord (i + 1)) ⊆
          pathStates B.step pStar (dWord j) :=
        (hdWord_props j hj').2.2.2.2 (i + 1) (Nat.succ_le_of_lt hij)
      have hneq1 : pathStates B.step pStar (dWord i) ≠
          pathStates B.step pStar (dWord (i + 1)) := by
        intro heq
        have ha1 := (hc'Acc i hi').1
        have ha2 := (hc'Acc (i + 1) hi1).1
        rw [heq] at ha1
        have heqA : A.accept chain[i] = A.accept chain[i + 1] := ha1.symm.trans ha2
        rw [hc.2.2 i hi', hc.2.2 (i + 1) hi1] at heqA
        by_cases hev : i % 2 = 0
        · have hodd : (i + 1) % 2 ≠ 0 := by omega
          simp [hev, hodd] at heqA
        · have hev' : (i + 1) % 2 = 0 := by omega
          simp [hev, hev'] at heqA
      exact Finset.ssubset_of_ssubset_of_subset (Finset.ssubset_iff_subset_ne.mpr ⟨hsub1, hneq1⟩)
        hsub2
    · intro i hi
      have hi' : i < chain.length := by rwa [hc'Len] at hi
      simp only [c', List.getElem_ofFn]
      rw [(hc'Acc i hi').1]
      exact hc.2.2 i hi'

/-- Language-equivalent `WDMA`s have identical alternating chain indices `chainIdx A b = chainIdx B b`. -/
theorem chainIdx_eq_of_lang_eq {α Q₁ Q₂ : Type}
    [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
    (A : WDMA α Q₁) (B : WDMA α Q₂) (hlang : A.lang = B.lang) (b : Bool) :
    chainIdx A b = chainIdx B b := by
  apply Nat.le_antisymm
  · obtain ⟨c, hlen, hc⟩ := exists_altChain_eq_chainIdx A b
    obtain ⟨c', hlen', hc'⟩ := exists_altChain_of_lang_eq A B hlang hc
    rw [← hlen, ← hlen']
    exact length_le_chainIdx hc'
  · obtain ⟨c, hlen, hc⟩ := exists_altChain_eq_chainIdx B b
    obtain ⟨c', hlen', hc'⟩ := exists_altChain_of_lang_eq B A hlang.symm hc
    rw [← hlen, ← hlen']
    exact length_le_chainIdx hc'

/-! ## Section 5: Constructive Mostowski–Wagner Parity Index Equivalence -/

/-- Chain bound restricted to loops inside a subset `U ⊆ Q`: every alternating chain of loops in
`U` has length `≤ m`, and any chain of exact length `m` ends with polarity `bTop`. -/
def BoundIn {α Q : Type} [DecidableEq Q] (A : WDMA α Q) (U : Finset Q) (m : ℕ)
    (bTop : Bool) : Prop :=
  (∀ b c, (∀ L ∈ c, L ⊆ U) → IsAltChain A b c → c.length ≤ m) ∧
  (∀ b c, (∀ L ∈ c, L ⊆ U) → IsAltChain A b c → c.length = m →
    ∀ h : c ≠ [], A.accept (c.getLast h) = bTop)

/-- Equivalence between `BoundIn` on `Finset.univ` and the strict chain-index bound
`chainIdx A (decide (s = 1)) < m`. -/
theorem boundIn_univ_iff_chainIdx_lt {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) {m : ℕ} (hm : 1 ≤ m) (s : Fin 2) :
    BoundIn A Finset.univ m (decide ((s.val + m - 1) % 2 = 0)) ↔
    chainIdx A (decide (s = 1)) < m := by
  have hpol : ∀ b : Bool,
      (if (m - 1) % 2 = 0 then b else !b) = decide ((s.val + m - 1) % 2 = 0) ↔
      b = !decide (s = 1) := by
    intro b
    rcases s with ⟨_ | _ | sv, hsv⟩
    · have hdec : decide ((⟨0, hsv⟩ : Fin 2) = 1) = false := rfl
      rw [hdec]
      cases b <;> by_cases h : (m - 1) % 2 = 0 <;> simp [h]
    · have hdec : decide ((⟨1, hsv⟩ : Fin 2) = 1) = true := rfl
      rw [hdec]
      cases b <;> by_cases h : (m - 1) % 2 = 0 <;> simp [h] <;> omega
    · omega
  constructor
  · intro hB
    rw [chainIdx_lt_iff]
    intro c hc
    have hle : c.length ≤ m := hB.1 _ c (fun _ _ => Finset.subset_univ _) hc
    by_contra hnot
    have heq : c.length = m := by omega
    have hne : c ≠ [] := by intro h; rw [h] at heq; simp at heq; omega
    have hlast := hB.2 _ c (fun _ _ => Finset.subset_univ _) hc heq hne
    rw [List.getLast_eq_getElem] at hlast
    have hacc := hc.2.2 (c.length - 1) (by omega)
    have hmod : (c.length - 1) % 2 = (m - 1) % 2 := by rw [heq]
    rw [hmod] at hacc
    rw [hacc] at hlast
    have hcontra := (hpol (decide (s = 1))).mp hlast
    cases h : decide (s = 1) <;> simp [h] at hcontra
  · intro hlt
    rw [chainIdx_lt_iff] at hlt
    refine ⟨?_, ?_⟩
    · intro b c _ hc
      by_cases hb : b = decide (s = 1)
      · subst hb
        exact Nat.le_of_lt (hlt c hc)
      · cases c with
        | nil => exact Nat.zero_le _
        | cons L cs =>
          have hb' : (!b) = decide (s = 1) := by
            cases b <;> cases h : decide (s = 1) <;> simp_all
          have htail : IsAltChain A (!b) cs := hc.tail
          rw [hb'] at htail
          have hcs := hlt cs htail
          simp only [List.length_cons]
          omega
    · intro b c _ hc heq hne
      have hbne : b ≠ decide (s = 1) := by
        intro hb
        subst hb
        have := hlt c hc
        omega
      have hb : b = !decide (s = 1) := by
        cases b <;> cases h : decide (s = 1) <;> simp_all
      rw [List.getLast_eq_getElem]
      have hacc := hc.2.2 (c.length - 1) (by omega)
      rw [hacc, heq]
      exact (hpol b).mpr hb

/-- Stepping down into any `!bTop`-loop `L ⊆ U` strictly decreases the chain bound by 1 and
flips the top polarity. -/
theorem boundIn_step_down {α Q : Type} [DecidableEq Q]
    {A : WDMA α Q} {U L : Finset Q} {m : ℕ} {bTop : Bool}
    (hB : BoundIn A U (m + 1) bTop) (hLSub : L ⊆ U) (hLLoop : IsLoop A L)
    (hLAcc : A.accept L = !bTop) :
    BoundIn A L m (!bTop) := by
  have happend_ne : ∀ b c, (hNe : c ≠ []) → (∀ K ∈ c, K ⊆ L) → IsAltChain A b c →
      A.accept (c.getLast hNe) = bTop → IsAltChain A b (c ++ [L]) := by
    intro b c hcNe hcSub hc hlast
    rcases hc with ⟨hloop, hpair, halt⟩
    refine ⟨?_, ?_, ?_⟩
    · intro K hK
      rcases List.mem_append.mp hK with h1 | h2
      · exact hloop K h1
      · simp only [List.mem_singleton] at h2; subst h2; exact hLLoop
    · rw [List.pairwise_append]
      refine ⟨hpair, List.pairwise_singleton _ _, ?_⟩
      intro K hK M hM
      have hML : M = L := List.mem_singleton.mp hM
      rw [hML]
      have hKL : K ⊆ L := hcSub K hK
      have hne : K ≠ L := by
        intro heq; subst heq
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hK
        by_cases hil : i = c.length - 1
        · rw [List.getLast_eq_getElem] at hlast
          have : c[i] = c[c.length - 1]'(by omega) := by congr 1
          rw [← this] at hlast
          rw [hlast] at hLAcc
          cases bTop <;> simp at hLAcc
        · have hss : c[i] ⊂ c[c.length - 1]'(by omega) :=
            List.pairwise_iff_getElem.mp hpair i (c.length - 1) hi (by omega) (by omega)
          have hsubL : c[c.length - 1]'(by omega) ⊆ c[i] := hcSub _ (List.getElem_mem _)
          exact hss.2 hsubL
      exact Finset.ssubset_iff_subset_ne.mpr ⟨hKL, hne⟩
    · intro i hi
      rw [List.length_append, List.length_singleton] at hi
      by_cases hilt : i < c.length
      · rw [List.getElem_append_left hilt]
        exact halt i hilt
      · have hieq : i = c.length := by omega
        subst hieq
        rw [List.getElem_append_right le_rfl]
        simp only [Nat.sub_self, List.getElem_singleton, hLAcc]
        have hlenPos : 0 < c.length := List.length_pos_of_ne_nil hcNe
        rw [List.getLast_eq_getElem] at hlast
        have hprev := halt (c.length - 1) (by omega)
        rw [hlast] at hprev
        by_cases hev : c.length % 2 = 0
        · have hodd : (c.length - 1) % 2 ≠ 0 := by omega
          simp only [hodd, ↓reduceIte] at hprev
          simp only [hev, ↓reduceIte]
          cases b <;> cases bTop <;> first | rfl | exact absurd hprev (by decide)
        · have hev' : (c.length - 1) % 2 = 0 := by omega
          simp only [hev', ↓reduceIte] at hprev
          simp only [hev, ↓reduceIte]
          cases b <;> cases bTop <;> first | rfl | exact absurd hprev (by decide)
  refine ⟨?_, ?_⟩
  · intro b c hcSub hc
    have hcU : ∀ K ∈ c, K ⊆ U := fun K hK => Finset.Subset.trans (hcSub K hK) hLSub
    have hle : c.length ≤ m + 1 := hB.1 b c hcU hc
    by_cases heq : c.length = m + 1
    · exfalso
      have hcNe : c ≠ [] := List.ne_nil_of_length_pos (by omega)
      have hlast : A.accept (c.getLast hcNe) = bTop := hB.2 b c hcU hc heq hcNe
      have hc' := happend_ne b c hcNe hcSub hc hlast
      have hc'U : ∀ K ∈ c ++ [L], K ⊆ U := by
        intro K hK
        rcases List.mem_append.mp hK with h1 | h2
        · exact hcU K h1
        · simp only [List.mem_singleton] at h2; subst h2; exact hLSub
      have hbound := hB.1 b (c ++ [L]) hc'U hc'
      simp only [List.length_append, List.length_singleton, heq] at hbound
      omega
    · omega
  · intro b c hcSub hc heq hcNe
    by_contra hne
    have hlast : A.accept (c.getLast hcNe) = bTop := by
      cases h : A.accept (c.getLast hcNe) <;> cases bTop <;> simp_all
    have hc' := happend_ne b c hcNe hcSub hc hlast
    have hc'U : ∀ K ∈ c ++ [L], K ⊆ U := by
      intro K hK
      rcases List.mem_append.mp hK with h1 | h2
      · exact Finset.Subset.trans (hcSub K h1) hLSub
      · simp only [List.mem_singleton] at h2; subst h2; exact hLSub
    have hlast' := hB.2 b (c ++ [L]) hc'U hc' (by simp [heq]) (List.append_ne_nil_of_right_ne_nil _ (by simp))
    simp only [List.getLast_append_singleton, hLAcc] at hlast'
    cases bTop <;> simp at hlast'

/-- Maximum priority emitted infinitely often by a natural-number sequence bounded above. -/
noncomputable def maxInfNat (f : ℕ → ℕ) (B : ℕ) : ℕ := by
  classical
  exact ((Finset.range B).filter (InfOften f)).sup id

/-- Shifting a bounded sequence preserves `maxInfNat`. -/
theorem maxInfNat_shift (f : ℕ → ℕ) (B k : ℕ) :
    maxInfNat (fun t => f (k + t)) B = maxInfNat f B := by
  classical
  simp only [maxInfNat]
  congr 1
  ext x
  simp [infOften_shift]

/-- If `f` is bounded strictly below `B` and takes value `v < B` infinitely often while never
exceeding `v` from some point onward, then `maxInfNat f B = v`. -/
theorem maxInfNat_eq_of_infOften_and_le {f : ℕ → ℕ} {B v : ℕ} (hvB : v < B)
    (hinf : InfOften f v) (hle : ∃ T, ∀ t ≥ T, f t ≤ v) :
    maxInfNat f B = v := by
  classical
  apply Nat.le_antisymm
  · simp only [maxInfNat]
    apply Finset.sup_le
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_range] at hx
    obtain ⟨T, hT⟩ := hle
    obtain ⟨t, ht, hft⟩ := hx.2 T
    rw [← hft]
    exact hT t ht
  · have hmem : v ∈ (Finset.range B).filter (InfOften f) := by
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨hvB, hinf⟩
    exact Finset.le_sup (f := id) hmem

/-- Increasing the strict upper bound `B` leaves `maxInfNat f` unchanged when `∀ t, f t < B`. -/
theorem maxInfNat_eq_of_lt {f : ℕ → ℕ} {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) (hbound : ∀ t, f t < B₁) :
    maxInfNat f B₂ = maxInfNat f B₁ := by
  classical
  simp only [maxInfNat]
  congr 1
  ext x
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨-, hinf⟩
    obtain ⟨t, -, rfl⟩ := hinf 0
    exact ⟨hbound t, hinf⟩
  · rintro ⟨hx, hinf⟩
    exact ⟨Nat.lt_of_lt_of_le hx hB, hinf⟩

/-- State run of a parity memory `stepM` driven by an underlying run `r` of `A` and word `w`. -/
def runMem {α Q Mem : Type} (stepM : Q → Mem → α → Mem) (st₀ : Mem)
    (r : ℕ → Q) (w : OmegaWord α) : ℕ → Mem
  | 0 => st₀
  | t + 1 => stepM (r t) (runMem stepM st₀ r w t) (w t)

/-- Shifting `runMem` by `k` steps equals starting `runMem` from `runMem ... k` on the shifted
run and word. -/
theorem runMem_add {α Q Mem : Type} (stepM : Q → Mem → α → Mem) (st₀ : Mem)
    (r : ℕ → Q) (w : OmegaWord α) (k t : ℕ) :
    runMem stepM st₀ r w (k + t) =
      runMem stepM (runMem stepM st₀ r w k) (fun i => r (k + i)) (fun i => w (k + i)) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [← Nat.add_assoc, runMem, ih, runMem]

/-- Constructive round-robin parity memory synthesis from `BoundIn A U m bTop`: produces a finite
memory with transition priorities in `[s, s + m)` whose `maxInfNat` parity matches `A.accept
(infFinset r)` for every run `r` of `A` eventually staying inside `U`. -/
theorem exists_parity_memory_of_boundIn {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) :
    ∀ (m s : ℕ) (U : Finset Q), 1 ≤ m →
      BoundIn A U m (decide ((s + m - 1) % 2 = 0)) →
      ∃ (Mem : Type) (_ : Fintype Mem) (_ : DecidableEq Mem) (_ : Inhabited Mem)
        (stepM : Q → Mem → α → Mem) (prioM : Q → Mem → α → ℕ),
        (∀ q st a, s ≤ prioM q st a ∧ prioM q st a < s + m) ∧
        (∀ (r : ℕ → Q) (w : OmegaWord α) (st₀ : Mem) (T : ℕ),
          (∀ t, r (t + 1) = A.step (r t) (w t)) →
          IsLoop A (infFinset r) →
          (∀ t ≥ T, r t ∈ U) →
          decide (maxInfNat (fun t => prioM (r t) (runMem stepM st₀ r w t) (w t)) (s + m) % 2 = 0) =
            A.accept (infFinset r)) := by
  classical
  intro m
  induction m with
  | zero =>
    intro _ _ hm; omega
  | succ m ih =>
    intro s U _ hB
    let pTop : ℕ := s + m
    let bTop : Bool := decide (pTop % 2 = 0)
    have hB' : BoundIn A U (m + 1) bTop := by simpa [pTop, bTop] using hB
    -- Case `m = 0` or no `!bTop`-loop in `U`: constant priority `pTop` with `Unit` memory.
    let negLoops : Finset (Finset Q) :=
      Finset.univ.powerset.filter (fun L => L ⊆ U ∧ IsLoop A L ∧ A.accept L = !bTop)
    by_cases hEmpty : negLoops = ∅
    · refine ⟨Unit, inferInstance, inferInstance, inferInstance,
        fun _ _ _ => (), fun _ _ _ => pTop, ?_, ?_⟩
      · intro _ _ _; exact ⟨Nat.le_add_right s m, Nat.lt_succ_self (s + m)⟩
      · intro r w st₀ T _ hLoop hStay
        have hSubU : infFinset r ⊆ U := infFinset_subset_of_tail hStay
        have hAcc : A.accept (infFinset r) = bTop := by
          by_contra hne
          have hneg : A.accept (infFinset r) = !bTop := by
            cases h1 : A.accept (infFinset r) <;> cases h2 : bTop <;> simp [h1, h2] at hne ⊢
          have hmem : infFinset r ∈ negLoops := by
            simp only [negLoops, Finset.mem_filter, Finset.mem_powerset]
            exact ⟨Finset.subset_univ _, hSubU, hLoop, hneg⟩
          rw [hEmpty] at hmem
          exact Finset.notMem_empty _ hmem
        have hmax : maxInfNat (fun _ => pTop) (s + (m + 1)) = pTop := by
          apply maxInfNat_eq_of_infOften_and_le (by omega)
          · intro n; exact ⟨n, le_rfl, rfl⟩
          · exact ⟨0, fun _ _ => le_rfl⟩
        rw [hmax, hAcc]
    · -- Nonempty `negLoops` forces `m ≥ 1` (since `m = 0` forbids any `!bTop`-loop in `U`).
      have hmPos : 1 ≤ m := by
        by_contra hm0
        have hmz : m = 0 := by omega
        subst hmz
        obtain ⟨L, hLmem⟩ := Finset.nonempty_iff_ne_empty.mpr hEmpty
        simp only [negLoops, Finset.mem_filter] at hLmem
        obtain ⟨-, hLSub, hLLoop, hLAcc⟩ := hLmem
        have hchain : IsAltChain A (!bTop) [L] := by
          refine ⟨by simp [hLLoop], List.pairwise_singleton _ _, ?_⟩
          intro i hi
          simp only [List.length_singleton, Nat.lt_one_iff] at hi
          subst hi
          simp [hLAcc]
        have hlast := hB'.2 (!bTop) [L] (by simp [hLSub]) hchain rfl (by simp)
        simp only [List.getLast_singleton, hLAcc] at hlast
        cases bTop <;> simp at hlast
      -- Collect all maximal `!bTop`-loops contained in `U`.
      let maxNeg : Finset (Finset Q) :=
        negLoops.filter (fun L => ∀ L' ∈ negLoops, L ⊆ L' → L' = L)
      have hmaxNegNe : maxNeg.Nonempty := by
        obtain ⟨L, hLmem, hLmax⟩ := Finset.exists_max_image negLoops Finset.card
          (Finset.nonempty_iff_ne_empty.mpr hEmpty)
        refine ⟨L, Finset.mem_filter.mpr ⟨hLmem, ?_⟩⟩
        intro L' hL'mem hSub
        exact (Finset.eq_of_subset_of_card_le hSub (hLmax L' hL'mem)).symm
      have hEveryInMax : ∀ S ∈ negLoops, ∃ L ∈ maxNeg, S ⊆ L := by
        intro S hS
        let above := negLoops.filter (fun L => S ⊆ L)
        have hneAbove : above.Nonempty := ⟨S, Finset.mem_filter.mpr ⟨hS, Finset.Subset.refl S⟩⟩
        obtain ⟨L, hLmem, hLmax⟩ := Finset.exists_max_image above Finset.card hneAbove
        have hLfilt := Finset.mem_filter.mp hLmem
        refine ⟨L, Finset.mem_filter.mpr ⟨hLfilt.1, ?_⟩, hLfilt.2⟩
        intro L' hL' hSub
        have hL'above : L' ∈ above :=
          Finset.mem_filter.mpr ⟨hL', Finset.Subset.trans hLfilt.2 hSub⟩
        exact (Finset.eq_of_subset_of_card_le hSub (hLmax L' hL'above)).symm
      let d : ℕ := maxNeg.card
      have hdPos : 0 < d := Finset.card_pos.mpr hmaxNegNe
      let eIdx : Fin d ≃ { L // L ∈ maxNeg } := (Fintype.equivFinOfCardEq (Fintype.card_coe maxNeg)).symm
      let Lfam : Fin d → Finset Q := fun i => (eIdx i).1
      have hLfamMem : ∀ i : Fin d, Lfam i ∈ maxNeg := fun i => (eIdx i).2
      have hLfamSurj : ∀ L ∈ maxNeg, ∃ i : Fin d, Lfam i = L := by
        intro L hL
        exact ⟨eIdx.symm ⟨L, hL⟩, by simp [Lfam]⟩
      -- Apply the induction hypothesis to each maximal `!bTop`-loop `Lfam i`.
      have hsub_ex : ∀ i : Fin d,
          ∃ (Mem_i : Type) (_ : Fintype Mem_i) (_ : DecidableEq Mem_i) (_ : Inhabited Mem_i)
            (step_i : Q → Mem_i → α → Mem_i) (prio_i : Q → Mem_i → α → ℕ),
            (∀ q st a, s ≤ prio_i q st a ∧ prio_i q st a < s + m) ∧
            (∀ (r : ℕ → Q) (w : OmegaWord α) (st₀ : Mem_i) (T : ℕ),
              (∀ t, r (t + 1) = A.step (r t) (w t)) →
              IsLoop A (infFinset r) →
              (∀ t ≥ T, r t ∈ Lfam i) →
              decide (maxInfNat (fun t => prio_i (r t) (runMem step_i st₀ r w t) (w t))
                (s + m) % 2 = 0) = A.accept (infFinset r)) := by
        intro i
        have hLi := Finset.mem_filter.mp (Finset.mem_filter.mp (hLfamMem i)).1
        obtain ⟨-, hSub, hLoop, hAcc⟩ := hLi
        have hBoundLi : BoundIn A (Lfam i) m (!bTop) := boundIn_step_down hB' hSub hLoop hAcc
        have hbFlip : (!bTop) = decide ((s + m - 1) % 2 = 0) := by
          by_cases h : (s + m - 1) % 2 = 0
          · have h1 : (s + m) % 2 = 1 := by omega
            simp only [bTop, pTop, h, h1, decide_true]
            rfl
          · have h1 : (s + m) % 2 = 0 := by omega
            simp only [bTop, pTop, h, h1, decide_false, decide_true]
            rfl
        rw [hbFlip] at hBoundLi
        exact ih s (Lfam i) hmPos hBoundLi
      choose MemF instFin instDec instInh stepF prioF hRangeF hCorrF using hsub_ex
      let _ : ∀ i : Fin d, Fintype (MemF i) := instFin
      let _ : ∀ i : Fin d, DecidableEq (MemF i) := instDec
      let _ : ∀ i : Fin d, Inhabited (MemF i) := instInh
      let Mem := Σ i : Fin d, MemF i
      let idx0 : Fin d := ⟨0, hdPos⟩
      let _ : Inhabited Mem := ⟨⟨idx0, default⟩⟩
      let nextIdx : Fin d → Fin d := fun i => ⟨(i.val + 1) % d, Nat.mod_lt _ hdPos⟩
      let stepM : Q → Mem → α → Mem := fun q st a =>
        if A.step q a ∈ Lfam st.1 then
          ⟨st.1, stepF st.1 q st.2 a⟩
        else
          ⟨nextIdx st.1, default⟩
      let prioM : Q → Mem → α → ℕ := fun q st a =>
        if A.step q a ∈ Lfam st.1 then
          prioF st.1 q st.2 a
        else
          pTop
      refine ⟨Mem, inferInstance, inferInstance, inferInstance, stepM, prioM, ?_, ?_⟩
      · intro q st a
        dsimp only [prioM]
        split_ifs
        · have hr := hRangeF st.1 q st.2 a
          omega
        · exact ⟨Nat.le_add_right s m, Nat.lt_succ_self (s + m)⟩
      · intro r w st₀ T hStep hLoop hStay
        let S := infFinset r
        have hSubU : S ⊆ U := infFinset_subset_of_tail hStay
        obtain ⟨T₁, hT₁⟩ := exists_tail_mem_infFinset r
        let T₀ := max T T₁
        have hInS : ∀ t ≥ T₀, r t ∈ S := fun t ht => hT₁ t (le_trans (le_max_right _ _) ht)
        let stSeq := runMem stepM st₀ r w
        let pSeq := fun t => prioM (r t) (stSeq t) (w t)
        have hpLe : ∀ t, pSeq t ≤ pTop := by
          intro t
          dsimp only [pSeq, prioM]
          split_ifs
          · exact Nat.le_of_lt (hRangeF (stSeq t).1 (r t) (stSeq t).2 (w t)).2
          · exact le_rfl
        have hstep1 : ∀ q st a,
            (stepM q st a).1 = if A.step q a ∈ Lfam st.1 then st.1 else nextIdx st.1 := by
          intro q st a
          dsimp only [stepM]
          split_ifs <;> rfl
        have hprio1 : ∀ q st a, A.step q a ∉ Lfam st.1 → prioM q st a = pTop := by
          intro q st a hnot
          dsimp only [prioM]
          simp only [hnot, ↓reduceIte]
        by_cases hCov : ∃ i : Fin d, S ⊆ Lfam i
        · -- Case 2: `S ⊆ Lfam i` for some `i`; round-robin locks onto a valid `j*` in ≤ `d` exits.
          obtain ⟨iGood, hiGood⟩ := hCov
          have hLock : ∃ T₂ ≥ T₀, S ⊆ Lfam (stSeq T₂).1 ∧ ∀ k ≥ T₂, (stSeq k).1 = (stSeq T₂).1 := by
            have hstepLock : ∀ (rem : ℕ) (t : ℕ), t ≥ T₀ →
                (iGood.val + d - (stSeq t).1.val) % d ≤ rem →
                ∃ T₂ ≥ t, S ⊆ Lfam (stSeq T₂).1 ∧ ∀ k ≥ T₂, (stSeq k).1 = (stSeq T₂).1 := by
              intro rem
              induction rem with
              | zero =>
                intro t ht hrem
                have hmod0 : (iGood.val + d - (stSeq t).1.val) % d = 0 := Nat.eq_zero_of_le_zero hrem
                have heqIdx : (stSeq t).1 = iGood := by
                  ext
                  have h1 := iGood.isLt
                  have h2 := (stSeq t).1.isLt
                  obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod0
                  have hq1 : q = 1 := by
                    rcases q with _ | _ | q
                    · simp only [Nat.mul_zero] at hq; omega
                    · rfl
                    · have hge2 : d + d ≤ d * (q + 1 + 1) := by
                        rw [← Nat.mul_two]
                        exact Nat.mul_le_mul_left d (by omega)
                      omega
                  rw [hq1, Nat.mul_one] at hq
                  omega
                have hsub : S ⊆ Lfam (stSeq t).1 := by rw [heqIdx]; exact hiGood
                refine ⟨t, le_rfl, hsub, ?_⟩
                intro k hk
                obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le hk
                clear hk
                induction δ with
                | zero => simp
                | succ δ ihδ =>
                  rw [← Nat.add_assoc]
                  have hnextR : A.step (r (t + δ)) (w (t + δ)) = r (t + δ + 1) := (hStep (t + δ)).symm
                  have hin : A.step (r (t + δ)) (w (t + δ)) ∈ Lfam (stSeq (t + δ)).1 := by
                    rw [hnextR, ihδ]
                    exact hsub (hInS (t + δ + 1) (by omega))
                  change (stepM (r (t + δ)) (stSeq (t + δ)) (w (t + δ))).1 = (stSeq t).1
                  rw [hstep1]
                  simp only [hin, ↓reduceIte]
                  exact ihδ
              | succ rem ihrem =>
                intro t ht hrem
                by_cases hsub : S ⊆ Lfam (stSeq t).1
                · refine ⟨t, le_rfl, hsub, ?_⟩
                  intro k hk
                  obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le hk
                  clear hk
                  induction δ with
                  | zero => simp
                  | succ δ ihδ =>
                    rw [← Nat.add_assoc]
                    have hnextR : A.step (r (t + δ)) (w (t + δ)) = r (t + δ + 1) := (hStep (t + δ)).symm
                    have hin : A.step (r (t + δ)) (w (t + δ)) ∈ Lfam (stSeq (t + δ)).1 := by
                      rw [hnextR, ihδ]
                      exact hsub (hInS (t + δ + 1) (by omega))
                    change (stepM (r (t + δ)) (stSeq (t + δ)) (w (t + δ))).1 = (stSeq t).1
                    rw [hstep1]
                    simp only [hin, ↓reduceIte]
                    exact ihδ
                · have hneIdx : (stSeq t).1 ≠ iGood := fun h => hsub (by rw [h]; exact hiGood)
                  rw [Finset.not_subset] at hsub
                  obtain ⟨qBad, hqBadS, hqBadNot⟩ := hsub
                  have hex : ∃ δ : ℕ, r (t + δ + 1) ∉ Lfam (stSeq t).1 := by
                    obtain ⟨k, hk, hrk⟩ := (mem_infFinset.mp hqBadS) (t + 1)
                    refine ⟨k - (t + 1), ?_⟩
                    have heq : t + (k - (t + 1)) + 1 = k := by omega
                    rw [heq, hrk]
                    exact hqBadNot
                  let δ₀ := Nat.find hex
                  have hδ₀ : r (t + δ₀ + 1) ∉ Lfam (stSeq t).1 := Nat.find_spec hex
                  have hBefore : ∀ δ ≤ δ₀, (stSeq (t + δ)).1 = (stSeq t).1 := by
                    intro δ hδ
                    induction δ with
                    | zero => simp
                    | succ δ ihδ =>
                      have hlt : δ < δ₀ := Nat.lt_of_succ_le hδ
                      have hin : r (t + δ + 1) ∈ Lfam (stSeq t).1 := by
                        by_contra hno
                        exact Nat.find_min hex hlt hno
                      have hprev := ihδ (Nat.le_of_lt hlt)
                      rw [← Nat.add_assoc]
                      change (stepM (r (t + δ)) (stSeq (t + δ)) (w (t + δ))).1 = (stSeq t).1
                      rw [hstep1, (hStep (t + δ)).symm, hprev]
                      simp only [hin, ↓reduceIte]
                  have hnext : (stSeq (t + δ₀ + 1)).1 = nextIdx (stSeq t).1 := by
                    have hidxEq := hBefore δ₀ le_rfl
                    change (stepM (r (t + δ₀)) (stSeq (t + δ₀)) (w (t + δ₀))).1 = nextIdx (stSeq t).1
                    rw [hstep1, (hStep (t + δ₀)).symm, hidxEq]
                    simp only [hδ₀, ↓reduceIte]
                  have hrem' : (iGood.val + d - (stSeq (t + δ₀ + 1)).1.val) % d ≤ rem := by
                    rw [hnext]
                    have h1 := iGood.isLt
                    have h2 := (stSeq t).1.isLt
                    have hneVal : (stSeq t).1.val ≠ iGood.val := fun h => hneIdx (Fin.ext h)
                    dsimp only [nextIdx]
                    by_cases hwrap : (stSeq t).1.val + 1 < d
                    · rw [Nat.mod_eq_of_lt hwrap]
                      by_cases hle : (stSeq t).1.val < iGood.val
                      · have ha : (iGood.val + d - (stSeq t).1.val) % d = iGood.val - (stSeq t).1.val := by
                          have : iGood.val + d - (stSeq t).1.val = (iGood.val - (stSeq t).1.val) + d := by omega
                          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                        have hb : (iGood.val + d - ((stSeq t).1.val + 1)) % d =
                            iGood.val - ((stSeq t).1.val + 1) := by
                          have : iGood.val + d - ((stSeq t).1.val + 1) =
                            (iGood.val - ((stSeq t).1.val + 1)) + d := by omega
                          rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
                        omega
                      · have ha : (iGood.val + d - (stSeq t).1.val) % d = iGood.val + d - (stSeq t).1.val :=
                          Nat.mod_eq_of_lt (by omega)
                        have hb : (iGood.val + d - ((stSeq t).1.val + 1)) % d =
                            iGood.val + d - ((stSeq t).1.val + 1) :=
                          Nat.mod_eq_of_lt (by omega)
                        omega
                    · have hlast : (stSeq t).1.val + 1 = d := by omega
                      rw [hlast, Nat.mod_self]
                      have ha : (iGood.val + d - (stSeq t).1.val) % d = iGood.val + 1 := by
                        have : iGood.val + d - (stSeq t).1.val = iGood.val + 1 := by omega
                        rw [this, Nat.mod_eq_of_lt (by omega)]
                      have hb : (iGood.val + d - 0) % d = iGood.val := by
                        simp [Nat.mod_eq_of_lt h1]
                      omega
                  obtain ⟨T₂, hT₂ge, hT₂sub, hT₂fix⟩ := ihrem (t + δ₀ + 1) (by omega) hrem'
                  exact ⟨T₂, by omega, hT₂sub, hT₂fix⟩
            exact hstepLock d T₀ le_rfl (Nat.le_of_lt (Nat.mod_lt _ hdPos))
          obtain ⟨T₂, hT₂ge, hT₂sub, hT₂fix⟩ := hLock
          let jStar : Fin d := (stSeq T₂).1
          let r' : ℕ → Q := fun t => r (T₂ + t)
          let w' : OmegaWord α := fun t => w (T₂ + t)
          let stInit : MemF jStar := (stSeq T₂).2
          have hRunEq : ∀ t, stSeq (T₂ + t) = ⟨jStar, runMem (stepF jStar) stInit r' w' t⟩ := by
            intro t
            induction t with
            | zero => simp [jStar, stInit, runMem]
            | succ t iht =>
              rw [← Nat.add_assoc]
              have hin : A.step (r (T₂ + t)) (w (T₂ + t)) ∈ Lfam jStar := by
                rw [← hStep (T₂ + t)]
                exact hT₂sub (hInS (T₂ + t + 1) (by omega))
              change stepM (r (T₂ + t)) (stSeq (T₂ + t)) (w (T₂ + t)) =
                ⟨jStar, stepF jStar (r' t) (runMem (stepF jStar) stInit r' w' t) (w' t)⟩
              rw [iht]
              dsimp only [stepM]
              simp only [hin, ↓reduceIte]
              rfl
          have hPrioEq : ∀ t, pSeq (T₂ + t) =
              prioF jStar (r' t) (runMem (stepF jStar) stInit r' w' t) (w' t) := by
            intro t
            dsimp only [pSeq, prioM]
            rw [hRunEq t]
            have hin : A.step (r (T₂ + t)) (w (T₂ + t)) ∈ Lfam jStar := by
              rw [← hStep (T₂ + t)]
              exact hT₂sub (hInS (T₂ + t + 1) (by omega))
            simp only [hin, ↓reduceIte]
            rfl
          have hInfEq : infFinset r' = S := infFinset_shift r T₂
          have hCorr := hCorrF jStar r' w' stInit 0
            (fun t => by simpa [r', w', Nat.add_assoc] using hStep (T₂ + t))
            (by rw [hInfEq]; exact hLoop)
            (fun t _ => hT₂sub (hInS (T₂ + t) (by omega)))
          rw [hInfEq] at hCorr
          rw [← maxInfNat_shift pSeq (s + (m + 1)) T₂]
          have hfun : (fun t => pSeq (T₂ + t)) =
              fun t => prioF jStar (r' t) (runMem (stepF jStar) stInit r' w' t) (w' t) :=
            funext hPrioEq
          rw [hfun]
          have hBoundSub : ∀ t, prioF jStar (r' t) (runMem (stepF jStar) stInit r' w' t) (w' t) < s + m :=
            fun t => (hRangeF jStar _ _ _).2
          have haddEq : s + (m + 1) = (s + m) + 1 := by omega
          rw [haddEq, maxInfNat_eq_of_lt (Nat.le_succ (s + m)) hBoundSub]
          exact hCorr
        · -- Case 1: `S ⊈ Lfam i` for every `i : Fin d`, so `pTop` is emitted infinitely often and `A.accept S = bTop`.
          push Not at hCov
          have hAcc : A.accept S = bTop := by
            by_contra hne
            have hneg : A.accept S = !bTop := by
              cases h1 : A.accept S <;> cases h2 : bTop <;> simp [h1, h2] at hne ⊢
            have hSmem : S ∈ negLoops := by
              simp only [negLoops, Finset.mem_filter, Finset.mem_powerset]
              exact ⟨Finset.subset_univ _, hSubU, hLoop, hneg⟩
            obtain ⟨L, hLmax, hSL⟩ := hEveryInMax S hSmem
            obtain ⟨i, rfl⟩ := hLfamSurj L hLmax
            exact hCov i hSL
          have hInfTop : InfOften pSeq pTop := by
            intro n
            let t₀ := max n T₀
            have hnotSub : ¬ S ⊆ Lfam (stSeq t₀).1 := hCov (stSeq t₀).1
            rw [Finset.not_subset] at hnotSub
            obtain ⟨qBad, hqBadS, hqBadNot⟩ := hnotSub
            have hex : ∃ δ : ℕ, r (t₀ + δ + 1) ∉ Lfam (stSeq t₀).1 := by
              obtain ⟨k, hk, hrk⟩ := (mem_infFinset.mp hqBadS) (t₀ + 1)
              refine ⟨k - (t₀ + 1), ?_⟩
              have heq : t₀ + (k - (t₀ + 1)) + 1 = k := by omega
              rw [heq, hrk]
              exact hqBadNot
            let δ₀ := Nat.find hex
            have hδ₀ : r (t₀ + δ₀ + 1) ∉ Lfam (stSeq t₀).1 := Nat.find_spec hex
            have hBefore : ∀ δ ≤ δ₀, (stSeq (t₀ + δ)).1 = (stSeq t₀).1 := by
              intro δ hδ
              induction δ with
              | zero => simp
              | succ δ ihδ =>
                have hlt : δ < δ₀ := Nat.lt_of_succ_le hδ
                have hin : r (t₀ + δ + 1) ∈ Lfam (stSeq t₀).1 := by
                  by_contra hno
                  exact Nat.find_min hex hlt hno
                have hprev := ihδ (Nat.le_of_lt hlt)
                rw [← Nat.add_assoc]
                change (stepM (r (t₀ + δ)) (stSeq (t₀ + δ)) (w (t₀ + δ))).1 = (stSeq t₀).1
                rw [hstep1, (hStep (t₀ + δ)).symm, hprev]
                simp only [hin, ↓reduceIte]
            refine ⟨t₀ + δ₀, by omega, ?_⟩
            apply hprio1
            rw [(hStep (t₀ + δ₀)).symm, hBefore δ₀ le_rfl]
            exact hδ₀
          have hmax : maxInfNat pSeq (s + (m + 1)) = pTop :=
            maxInfNat_eq_of_infOften_and_le (by omega) hInfTop ⟨0, fun t _ => hpLe t⟩
          rw [hmax, hAcc]

/-- Compiles any `WDMA` satisfying `chainIdx A (decide (s = 1)) < m` (`m ≥ 1`) into a
language-equivalent `WDPA` of exact parity index `(m, s)`. -/
theorem exists_wdpa_of_chainIdx_lt {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) {m : ℕ} (hm : 1 ≤ m) (s : Fin 2)
    (hlt : chainIdx A (decide (s = 1)) < m) :
    ∃ (Q' : Type) (_ : Fintype Q') (_ : DecidableEq Q') (P : WDPA α Q'),
      P.HasIndex m s ∧ P.lang = A.lang := by
  have hB : BoundIn A Finset.univ m (decide ((s.val + m - 1) % 2 = 0)) :=
    (boundIn_univ_iff_chainIdx_lt A hm s).mpr hlt
  obtain ⟨Mem, instFin, instDec, instInh, stepM, prioM, hRange, hCorr⟩ :=
    exists_parity_memory_of_boundIn A m s.val Finset.univ hm hB
  let _ : Fintype Mem := instFin
  let _ : DecidableEq Mem := instDec
  let _ : Inhabited Mem := instInh
  let Q' := Q × Mem × Fin m
  let mkPrio : Q → Mem → α → Fin m := fun q st a =>
    ⟨prioM q st a - s.val, by have := hRange q st a; omega⟩
  let P : WDPA α Q' := {
    start := (A.start, default, ⟨0, by omega⟩)
    step := fun x a => (A.step x.1 a, stepM x.1 x.2.1 a, mkPrio x.1 x.2.1 a)
    prio := fun x => s.val + x.2.2.val
  }
  refine ⟨Q', inferInstance, inferInstance, P, ?_, ?_⟩
  · intro x
    exact ⟨Nat.le_add_right s.val x.2.2.val, Nat.add_lt_add_left x.2.2.isLt s.val⟩
  · ext w
    simp only [WDPA.lang, WDPA.Accepts, WDMA.lang, WDMA.Accepts, Set.mem_ofPred_eq]
    have hRunCoord : ∀ t, (P.run w t).1 = A.run w t ∧
        (P.run w t).2.1 = runMem stepM default (A.run w) w t := by
      intro t
      induction t with
      | zero => exact ⟨rfl, rfl⟩
      | succ t iht =>
        obtain ⟨h1, h2⟩ := iht
        refine ⟨?_, ?_⟩
        · change A.step (P.run w t).1 (w t) = A.step (A.run w t) (w t)
          rw [h1]
        · change stepM (P.run w t).1 (P.run w t).2.1 (w t) =
            stepM (A.run w t) (runMem stepM default (A.run w) w t) (w t)
          rw [h1, h2]
    have hPrioShift : ∀ t, P.prio (P.run w (t + 1)) =
        prioM (A.run w t) (runMem stepM default (A.run w) w t) (w t) := by
      intro t
      have h1 := (hRunCoord t).1
      have h2 := (hRunCoord t).2
      change s.val + (prioM (P.run w t).1 (P.run w t).2.1 (w t) - s.val) = _
      rw [h1, h2]
      have hge := (hRange (A.run w t) (runMem stepM default (A.run w) w t) (w t)).1
      omega
    have hMaxEq : P.maxPrio (infFinset (P.run w)) =
        maxInfNat (fun t => prioM (A.run w t) (runMem stepM default (A.run w) w t) (w t))
          (s.val + m) := by
      classical
      have hShiftInf : infFinset (fun t => P.run w (t + 1)) = infFinset (P.run w) := by
        simpa [Nat.add_comm] using infFinset_shift (P.run w) 1
      have hMaxInf : P.maxPrio (infFinset (P.run w)) =
          maxInfNat (fun t => P.prio (P.run w (t + 1))) (s.val + m) := by
        apply Nat.le_antisymm
        · simp only [WDPA.maxPrio]
          apply Finset.sup_le
          intro x hx
          have hmem : P.prio x ∈ (Finset.range (s.val + m)).filter
              (InfOften (fun t => P.prio (P.run w (t + 1)))) := by
            simp only [Finset.mem_filter, Finset.mem_range]
            refine ⟨Nat.add_lt_add_left x.2.2.isLt s.val, ?_⟩
            rw [← hShiftInf, mem_infFinset] at hx
            intro n
            obtain ⟨k, hk, hrk⟩ := hx n
            exact ⟨k, hk, congrArg P.prio hrk⟩
          exact Finset.le_sup (f := id) hmem
        · simp only [maxInfNat]
          apply Finset.sup_le
          intro v hv
          simp only [Finset.mem_filter, Finset.mem_range] at hv
          obtain ⟨N, hN⟩ := exists_tail_mem_infFinset (P.run w)
          obtain ⟨k, hk, hvk⟩ := hv.2 N
          have hx : P.run w (k + 1) ∈ infFinset (P.run w) := hN (k + 1) (by omega)
          rw [← hvk]
          exact Finset.le_sup (f := P.prio) hx
      rw [hMaxInf]
      congr 1
      exact funext hPrioShift
    rw [hMaxEq]
    have hSpec := hCorr (A.run w) w default 0 (fun _ => rfl) (A.isLoop_infFinset_run w)
      (fun _ _ => Finset.mem_univ _)
    rw [← hSpec]
    simp

/-- **Flagship Lemma 1 (Mostowski–Wagner Parity Index Equivalence):**
For every finite deterministic Muller automaton `A`, every `m ≥ 1`, and starting parity `s ∈ {0, 1}`,
`A` admits a language-equivalent deterministic max-parity automaton of index `(m, s)` (priorities
in `[s, s + m)`) if and only if `chainIdx A (decide (s = 1)) < m`. -/
theorem wagner_chain_iff_parity_index {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) (m : ℕ) (hm : 1 ≤ m) (s : Fin 2) :
    (∃ (Q' : Type) (_ : Fintype Q') (_ : DecidableEq Q') (P : WDPA α Q'),
      P.HasIndex m s ∧ P.lang = A.lang) ↔
    chainIdx A (decide (s = 1)) < m := by
  constructor
  · rintro ⟨Q', instFin, instDec, P, hidx, hlang⟩
    let _ : Fintype Q' := instFin
    let _ : DecidableEq Q' := instDec
    have heq : chainIdx A (decide (s = 1)) = chainIdx P.toWDMA (decide (s = 1)) :=
      chainIdx_eq_of_lang_eq A P.toWDMA (by rw [P.toWDMA_lang, hlang]) _
    rw [heq]
    exact P.chainIdx_lt_of_hasIndex hidx
  · exact exists_wdpa_of_chainIdx_lt A hm s

/-- Even-minimum specialization of Mostowski–Wagner (`s = 0`, priorities `[0, m)`):
equivalent to `d⁻(A) < m ∧ d⁺(A) ≤ m`. -/
theorem wagner_chain_iff_parity_index_even {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) (m : ℕ) (hm : 1 ≤ m) :
    (∃ (Q' : Type) (_ : Fintype Q') (_ : DecidableEq Q') (P : WDPA α Q'),
      P.HasIndex m 0 ∧ P.lang = A.lang) ↔
    negChainIdx A < m ∧ posChainIdx A ≤ m := by
  rw [wagner_chain_iff_parity_index A m hm 0]
  have hdec : decide ((0 : Fin 2) = 1) = false := rfl
  rw [hdec]
  constructor
  · intro h
    change negChainIdx A < m at h
    have hpos := posChainIdx_le_neg_succ A
    exact ⟨h, by omega⟩
  · exact And.left

/-- Odd-minimum specialization of Mostowski–Wagner (`s = 1`, priorities `[1, m + 1)`):
equivalent to `d⁺(A) < m ∧ d⁻(A) ≤ m`. -/
theorem wagner_chain_iff_parity_index_odd {α Q : Type} [Fintype Q] [DecidableEq Q]
    (A : WDMA α Q) (m : ℕ) (hm : 1 ≤ m) :
    (∃ (Q' : Type) (_ : Fintype Q') (_ : DecidableEq Q') (P : WDPA α Q'),
      P.HasIndex m 1 ∧ P.lang = A.lang) ↔
    posChainIdx A < m ∧ negChainIdx A ≤ m := by
  rw [wagner_chain_iff_parity_index A m hm 1]
  have hdec : decide ((1 : Fin 2) = 1) = true := rfl
  rw [hdec]
  constructor
  · intro h
    change posChainIdx A < m at h
    have hneg := negChainIdx_le_pos_succ A
    exact ⟨h, by omega⟩
  · exact And.left

end PNP.Wagner79MullerChainCore
