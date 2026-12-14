/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Computability.Language
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Partially Blind Multihead Finite Automata: Model Core (Ďuriš 2012)

Machine model and generic constructions for Pavol Ďuriš, *"On Computational Power of Partially
Blind Automata"* (ECCC TR11-107; *J. Appl. Math. Stat. Inform.* 8(1), 2012,
`doi:10.2478/v10294-012-0003-5`), following the model of Ibarra and Ravikumar.

A *partially blind `k`-head finite automaton* is a one-way `k`-head finite automaton over an input
`w$` in which only one head (the *read head*) sees input symbols; the remaining `k - 1` *blind
heads* can only tell whether they scan the endmarker `$`. Acceptance is by accepting state with all
heads scanning `$`.

This module provides:

1. **The model** (`NPBFA`, `DPBFA`, `Cfg`, `NPBFA.Step`, `NPBFA.Accepts`, `NPBFA.language`) with
   blind heads indexed by an arbitrary finite type `ι`, so a `k`-head automaton has `|ι| = k - 1`,
   and the language classes `InNPBFA b` / `InDPBFA b` (`b` blind heads, `k = b + 1` heads).
2. **Proof principles** for concrete automata: invariants (`NPBFA.Reaches.invariant`) and
   progress measures (`NPBFA.accepts_of_progress`).
3. **The crossing (fooling-set) lemma** (`NPBFA.crossing_fooling`, `NPBFA.crossing_fooling_det`):
   among more than `|Q| (n + 1)^(k - 1)` accepted words of length `n` cut at a common position,
   two share the configuration in which the read head enters the cut, so their halves can be
   exchanged. This is the counting engine behind Theorems 1 and 9 and Lemma 2 of the paper.
4. **Closure constructions**: synchronized product (`NPBFA.prod`, intersection with
   `b₁ + b₂` blind heads, preserving determinism), halting complementation of deterministic
   automata in exactly `|Q|² + 2` states (`DPBFA.compl`), nondeterministic union (`NPBFA.union`),
   and head padding (`InNPBFA.mono`, `InDPBFA.mono`).
-/

namespace PNP.Duris12PartiallyBlindModelCore

/-! ## Section 1: Saturating Head Movement and Configurations -/

/-- Saturating one-cell head advance on a tape `w$` with `n = |w|`: a head at position `p < n`
commanded to move (`d = true`) goes to `p + 1`; a head already scanning the endmarker (`n ≤ p`)
stays put. -/
def advance (n p : ℕ) (d : Bool) : ℕ :=
  if d = true ∧ p < n then p + 1 else p

/-- A head that is not commanded to move stays put. -/
theorem advance_false (n p : ℕ) : advance n p false = p := by
  simp [advance]

/-- A head strictly left of the endmarker that is commanded to move advances by one cell. -/
theorem advance_true_lt {n p : ℕ} (h : p < n) : advance n p true = p + 1 := by
  simp [advance, h]

/-- A head scanning the endmarker never moves. -/
theorem advance_of_le {n p : ℕ} (h : n ≤ p) (d : Bool) : advance n p d = p := by
  simp [advance, Nat.not_lt.mpr h]

/-- Heads never move left. -/
theorem le_advance (n p : ℕ) (d : Bool) : p ≤ advance n p d := by
  unfold advance
  split <;> omega

/-- Heads move at most one cell per step. -/
theorem advance_le_succ (n p : ℕ) (d : Bool) : advance n p d ≤ p + 1 := by
  unfold advance
  split <;> omega

/-- Heads never move past the endmarker cell. -/
theorem advance_le {n p : ℕ} (h : p ≤ n) (d : Bool) : advance n p d ≤ n := by
  unfold advance
  split <;> omega

/-- A configuration `(q, p₀, (pᵢ)ᵢ)` of a partially blind automaton: control state, read-head
position, and the positions of the blind heads (indexed by `ι`), all `0`-based. -/
@[ext] structure Cfg (Q ι : Type) where
  -- Current control state.
  state : Q
  -- Position of the read head.
  read : ℕ
  -- Positions of the blind heads.
  blind : ι → ℕ

namespace Cfg

variable {Q ι : Type}

/-- Endmarker feedback of the blind heads: `atEnd n c i` holds iff blind head `i` scans `$`. -/
def atEnd (n : ℕ) (c : Cfg Q ι) : ι → Bool := fun i => decide (n ≤ c.blind i)

/-- Applies a transition `(q', d, mv)` (new state, read-head move, blind-head moves) to `c`. -/
def move (n : ℕ) (c : Cfg Q ι) (x : Q × Bool × (ι → Bool)) : Cfg Q ι :=
  ⟨x.1, advance n c.read x.2.1, fun i => advance n (c.blind i) (x.2.2 i)⟩

/-- All heads are on the tape `w$` (positions `0, …, n`). -/
def Within (n : ℕ) (c : Cfg Q ι) : Prop := c.read ≤ n ∧ ∀ i, c.blind i ≤ n

/-- Total remaining travel distance of all heads to the endmarker. -/
def potential [Fintype ι] (n : ℕ) (c : Cfg Q ι) : ℕ := (n - c.read) + ∑ i, (n - c.blind i)

end Cfg

/-! ## Section 2: Nondeterministic and Deterministic Partially Blind Automata -/

/-- A nondeterministic partially blind multihead finite automaton with state set `Q`, blind heads
indexed by `ι` (so `|ι| + 1` heads in total), and input alphabet `α`. The transition relation sees
the control state, the symbol under the read head (`none` for the endmarker `$`), and for each
blind head only whether it scans `$`; it returns a new state and a `0/1` move for every head. -/
@[ext] structure NPBFA (Q ι α : Type) where
  -- Initial control state.
  start : Q
  -- Accepting control states.
  accept : Set Q
  -- Transition relation.
  step : Q → Option α → (ι → Bool) → Set (Q × Bool × (ι → Bool))

namespace NPBFA

variable {Q ι α : Type}

/-- The initial configuration: start state with all heads on the leftmost cell. -/
def init (M : NPBFA Q ι α) : Cfg Q ι := ⟨M.start, 0, fun _ => 0⟩

/-- One computation step of `M` on input `w`. -/
def Step (M : NPBFA Q ι α) (w : List α) (c c' : Cfg Q ι) : Prop :=
  ∃ x ∈ M.step c.state w[c.read]? (c.atEnd w.length), c' = c.move w.length x

/-- Accepting configurations: accepting state with all heads scanning the endmarker. -/
def Final (M : NPBFA Q ι α) (w : List α) (c : Cfg Q ι) : Prop :=
  c.state ∈ M.accept ∧ w.length ≤ c.read ∧ ∀ i, w.length ≤ c.blind i

/-- Multi-step reachability of configurations on input `w`. -/
def Reaches (M : NPBFA Q ι α) (w : List α) : Cfg Q ι → Cfg Q ι → Prop :=
  Relation.ReflTransGen (M.Step w)

/-- `M` accepts `w` iff some computation from the initial configuration reaches an accepting
configuration. -/
def Accepts (M : NPBFA Q ι α) (w : List α) : Prop :=
  ∃ c, M.Reaches w M.init c ∧ M.Final w c

/-- The language accepted by `M`. -/
def language (M : NPBFA Q ι α) : Language α := {w | M.Accepts w}

/-- Membership in `M.language` is acceptance by `M`. -/
theorem mem_language {M : NPBFA Q ι α} {w : List α} : w ∈ M.language ↔ M.Accepts w := Iff.rfl

/-- `M` is deterministic: every transition set has at most one element. -/
def IsDet (M : NPBFA Q ι α) : Prop := ∀ q s f, (M.step q s f).Subsingleton

/-- The read head never moves left in a step. -/
theorem Step.read_le {M : NPBFA Q ι α} {w : List α} {c c' : Cfg Q ι} (h : M.Step w c c') :
    c.read ≤ c'.read := by
  obtain ⟨x, -, rfl⟩ := h
  exact le_advance _ _ _

/-- The read head moves at most one cell in a step. -/
theorem Step.read_le_succ {M : NPBFA Q ι α} {w : List α} {c c' : Cfg Q ι} (h : M.Step w c c') :
    c'.read ≤ c.read + 1 := by
  obtain ⟨x, -, rfl⟩ := h
  exact advance_le_succ _ _ _

/-- Blind heads never move left in a step. -/
theorem Step.blind_le {M : NPBFA Q ι α} {w : List α} {c c' : Cfg Q ι} (h : M.Step w c c')
    (i : ι) : c.blind i ≤ c'.blind i := by
  obtain ⟨x, -, rfl⟩ := h
  exact le_advance _ _ _

/-- Steps keep all heads on the tape. -/
theorem Step.within {M : NPBFA Q ι α} {w : List α} {c c' : Cfg Q ι} (h : M.Step w c c')
    (hc : c.Within w.length) : c'.Within w.length := by
  obtain ⟨x, -, rfl⟩ := h
  exact ⟨advance_le hc.1 _, fun i => advance_le (hc.2 i) _⟩

/-- The read head never moves left along a computation. -/
theorem Reaches.read_le {M : NPBFA Q ι α} {w : List α} {c c' : Cfg Q ι} (h : M.Reaches w c c') :
    c.read ≤ c'.read := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact ih.trans hs.read_le

/-- Blind heads never move left along a computation. -/
theorem Reaches.blind_le {M : NPBFA Q ι α} {w : List α} {c c' : Cfg Q ι} (h : M.Reaches w c c')
    (i : ι) : c.blind i ≤ c'.blind i := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact ih.trans (hs.blind_le i)

/-- Computations keep all heads on the tape. -/
theorem Reaches.within {M : NPBFA Q ι α} {w : List α} {c c' : Cfg Q ι} (h : M.Reaches w c c')
    (hc : c.Within w.length) : c'.Within w.length := by
  induction h with
  | refl => exact hc
  | tail _ hs ih => exact hs.within ih

/-- The initial configuration has all heads on the tape. -/
theorem init_within (M : NPBFA Q ι α) (n : ℕ) : M.init.Within n :=
  ⟨Nat.zero_le _, fun _ => Nat.zero_le _⟩

/-- **Invariant principle.** A step-preserved property of the starting configuration holds for
every reachable configuration. -/
theorem Reaches.invariant {M : NPBFA Q ι α} {w : List α} (Inv : Cfg Q ι → Prop)
    (hstep : ∀ c c', Inv c → M.Step w c c' → Inv c') {c c' : Cfg Q ι}
    (h : M.Reaches w c c') (hc : Inv c) : Inv c' := by
  induction h with
  | refl => exact hc
  | tail _ hs ih => exact hstep _ _ ih hs

/-- **Soundness principle.** If a step-preserved invariant of the initial configuration forces
`P` at every accepting configuration, then acceptance implies `P`. -/
theorem Accepts.of_invariant {M : NPBFA Q ι α} {w : List α} {P : Prop} (Inv : Cfg Q ι → Prop)
    (h0 : Inv M.init) (hstep : ∀ c c', Inv c → M.Step w c c' → Inv c')
    (hfin : ∀ c, Inv c → M.Final w c → P) (hacc : M.Accepts w) : P := by
  obtain ⟨c, hr, hf⟩ := hacc
  exact hfin c (hr.invariant Inv hstep h0) hf

/-- **Progress principle.** If an invariant of the initial configuration guarantees that every
non-accepting configuration has a successor satisfying the invariant with strictly smaller measure,
then `M` accepts `w`. -/
theorem accepts_of_progress (M : NPBFA Q ι α) (w : List α) (Inv : Cfg Q ι → Prop)
    (μ : Cfg Q ι → ℕ) (h0 : Inv M.init)
    (hstep : ∀ c, Inv c → M.Final w c ∨ ∃ c', M.Step w c c' ∧ Inv c' ∧ μ c' < μ c) :
    M.Accepts w := by
  have key : ∀ m c, μ c ≤ m → Inv c → ∃ c', M.Reaches w c c' ∧ M.Final w c' := by
    intro m
    induction m with
    | zero =>
      intro c hm hc
      rcases hstep c hc with hf | ⟨c', -, -, hlt⟩
      · exact ⟨c, Relation.ReflTransGen.refl, hf⟩
      · omega
    | succ m ih =>
      intro c hm hc
      rcases hstep c hc with hf | ⟨c', hs, hc', hlt⟩
      · exact ⟨c, Relation.ReflTransGen.refl, hf⟩
      · obtain ⟨c'', hr, hf⟩ := ih c' (by omega) hc'
        exact ⟨c'', Relation.ReflTransGen.head hs hr, hf⟩
  exact key _ _ le_rfl h0

/-- Deterministic automata have unique successor configurations. -/
theorem IsDet.step_unique {M : NPBFA Q ι α} (hdet : M.IsDet) {w : List α} {c c₁ c₂ : Cfg Q ι}
    (h₁ : M.Step w c c₁) (h₂ : M.Step w c c₂) : c₁ = c₂ := by
  obtain ⟨x, hx, rfl⟩ := h₁
  obtain ⟨y, hy, rfl⟩ := h₂
  rw [hdet _ _ _ hx hy]

/-- A step on `w` is also a step on any equally long `w'` showing the same symbol to the read
head. -/
theorem Step.congr {M : NPBFA Q ι α} {w w' : List α} {c c' : Cfg Q ι} (h : M.Step w c c')
    (hlen : w'.length = w.length) (hsym : w'[c.read]? = w[c.read]?) : M.Step w' c c' := by
  obtain ⟨x, hx, rfl⟩ := h
  refine ⟨x, ?_, ?_⟩
  · rw [hsym, hlen]
    exact hx
  · rw [hlen]

/-- Accepting configurations only depend on the input length. -/
theorem Final.congr {M : NPBFA Q ι α} {w w' : List α} {c : Cfg Q ι} (h : M.Final w c)
    (hlen : w'.length = w.length) : M.Final w' c := by
  unfold Final at h ⊢
  rw [hlen]
  exact h

/-- Introduction rule for a step from an explicitly given configuration. -/
theorem step_mk {M : NPBFA Q ι α} {w : List α} {q : Q} {p : ℕ} {bl : ι → ℕ} {s : Option α}
    (hw : w[p]? = s) {x : Q × Bool × (ι → Bool)}
    (hx : x ∈ M.step q s (fun i => decide (w.length ≤ bl i))) :
    M.Step w ⟨q, p, bl⟩ (Cfg.move w.length ⟨q, p, bl⟩ x) := by
  subst hw
  exact ⟨x, hx, rfl⟩

/-- Elimination rule for a step from an explicitly given configuration. -/
theorem step_elim {M : NPBFA Q ι α} {w : List α} {q : Q} {p : ℕ} {bl : ι → ℕ} {c' : Cfg Q ι}
    (h : M.Step w ⟨q, p, bl⟩ c') :
    ∃ x ∈ M.step q w[p]? (fun i => decide (w.length ≤ bl i)),
      c' = Cfg.move w.length ⟨q, p, bl⟩ x := h

end NPBFA

/-- A deterministic partially blind multihead finite automaton, presented by a partial transition
function (`none` means the automaton halts). -/
structure DPBFA (Q ι α : Type) where
  -- Initial control state.
  start : Q
  -- Accepting control states.
  accept : Set Q
  -- Partial transition function.
  step : Q → Option α → (ι → Bool) → Option (Q × Bool × (ι → Bool))

namespace DPBFA

variable {Q ι α : Type}

/-- The nondeterministic automaton underlying a deterministic one. -/
def toNPBFA (D : DPBFA Q ι α) : NPBFA Q ι α :=
  ⟨D.start, D.accept, fun q s f => {x | D.step q s f = some x}⟩

/-- Automata presented by a transition function are deterministic. -/
theorem isDet (D : DPBFA Q ι α) : D.toNPBFA.IsDet := by
  intro q s f x hx y hy
  have hx' : D.step q s f = some x := hx
  have hy' : D.step q s f = some y := hy
  exact Option.some.inj (hx'.symm.trans hy')

/-- Unfolding of a step of a deterministic automaton. -/
theorem step_iff (D : DPBFA Q ι α) {w : List α} {c c' : Cfg Q ι} :
    D.toNPBFA.Step w c c' ↔
      ∃ x, D.step c.state w[c.read]? (c.atEnd w.length) = some x ∧ c' = c.move w.length x := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩

/-- Constructs a step of a deterministic automaton from a transition-function value. -/
theorem step_of_eq (D : DPBFA Q ι α) {w : List α} {c : Cfg Q ι} {x : Q × Bool × (ι → Bool)}
    (h : D.step c.state w[c.read]? (c.atEnd w.length) = some x) :
    D.toNPBFA.Step w c (c.move w.length x) :=
  D.step_iff.mpr ⟨x, h, rfl⟩

/-- Introduction rule for a deterministic step from an explicitly given configuration. -/
theorem step_mk (D : DPBFA Q ι α) {w : List α} {q : Q} {p : ℕ} {bl : ι → ℕ} {s : Option α}
    (hw : w[p]? = s) {x : Q × Bool × (ι → Bool)}
    (hx : D.step q s (fun i => decide (w.length ≤ bl i)) = some x) :
    D.toNPBFA.Step w ⟨q, p, bl⟩ (Cfg.move w.length ⟨q, p, bl⟩ x) := by
  subst hw
  exact D.step_iff.mpr ⟨x, hx, rfl⟩

/-- Elimination rule for a deterministic step from an explicitly given configuration. -/
theorem step_elim (D : DPBFA Q ι α) {w : List α} {q : Q} {p : ℕ} {bl : ι → ℕ} {c' : Cfg Q ι}
    (h : D.toNPBFA.Step w ⟨q, p, bl⟩ c') :
    ∃ x, D.step q w[p]? (fun i => decide (w.length ≤ bl i)) = some x ∧
      c' = Cfg.move w.length ⟨q, p, bl⟩ x :=
  D.step_iff.mp h

end DPBFA

/-- Every deterministic `NPBFA` is presented by a transition function. -/
theorem NPBFA.exists_dpbfa_of_isDet {Q ι α : Type} (M : NPBFA Q ι α) (h : M.IsDet) :
    ∃ D : DPBFA Q ι α, D.toNPBFA = M := by
  classical
  refine ⟨⟨M.start, M.accept,
    fun q s f => if hne : (M.step q s f).Nonempty then some hne.some else none⟩, ?_⟩
  apply NPBFA.ext
  · rfl
  · rfl
  · funext q s f
    ext x
    change (if hne : (M.step q s f).Nonempty then some hne.some else none) = some x ↔
      x ∈ M.step q s f
    constructor
    · intro hx
      split at hx
      · rename_i hne
        rw [← Option.some.inj hx]
        exact hne.some_mem
      · exact absurd hx (by simp)
    · intro hx
      split
      · rename_i hne
        exact congrArg some (h q s f hne.some_mem hx)
      · rename_i hne
        exact absurd ⟨x, hx⟩ hne

/-! ## Section 3: Language Classes -/

/-- `InNPBFA b L`: the language `L` is accepted by a nondeterministic partially blind automaton
with `b` blind heads, i.e. by a `(b + 1)`-NPBFA in the notation of the paper. -/
def InNPBFA {α : Type} (b : ℕ) (L : Language α) : Prop :=
  ∃ (Q ι : Type) (_ : Fintype Q) (_ : Fintype ι) (M : NPBFA Q ι α),
    Fintype.card ι = b ∧ M.language = L

/-- `InDPBFA b L`: the language `L` is accepted by a deterministic partially blind automaton
with `b` blind heads, i.e. by a `(b + 1)`-DPBFA in the notation of the paper. -/
def InDPBFA {α : Type} (b : ℕ) (L : Language α) : Prop :=
  ∃ (Q ι : Type) (_ : Fintype Q) (_ : Fintype ι) (M : NPBFA Q ι α),
    Fintype.card ι = b ∧ M.IsDet ∧ M.language = L

/-- Deterministic automata are nondeterministic automata: `L(k-DPBFA) ⊆ L(k-NPBFA)`. -/
theorem InDPBFA.inNPBFA {α : Type} {b : ℕ} {L : Language α} (h : InDPBFA b L) : InNPBFA b L := by
  obtain ⟨Q, ι, hQ, hι, M, hb, -, hL⟩ := h
  exact ⟨Q, ι, hQ, hι, M, hb, hL⟩

/-- Introduction rule for `InDPBFA` from an automaton presented by a transition function. -/
theorem DPBFA.inDPBFA {Q ι α : Type} [Fintype Q] [Fintype ι] (D : DPBFA Q ι α) :
    InDPBFA (Fintype.card ι) D.toNPBFA.language :=
  ⟨Q, ι, inferInstance, inferInstance, D.toNPBFA, rfl, D.isDet, rfl⟩

/-! ## Section 4: The Crossing (Fooling-Set) Lemma -/

namespace NPBFA

variable {Q ι α : Type}

/-- Steps taken while the read head is strictly left of the cut position `k`. -/
def StepBefore (M : NPBFA Q ι α) (w : List α) (k : ℕ) (c c' : Cfg Q ι) : Prop :=
  M.Step w c c' ∧ c.read < k

/-- Computations before the cut are computations. -/
theorem reaches_of_stepBefore {M : NPBFA Q ι α} {w : List α} {k : ℕ} {a b : Cfg Q ι}
    (h : Relation.ReflTransGen (M.StepBefore w k) a b) : M.Reaches w a b := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact Relation.ReflTransGen.tail ih hs.1

/-- Every computation whose read head passes position `k` splits at the configuration in which
the read head first enters `k`. -/
theorem exists_cut {M : NPBFA Q ι α} {w : List α} {k : ℕ} {a b : Cfg Q ι}
    (h : M.Reaches w a b) (ha : a.read ≤ k) (hb : k ≤ b.read) :
    ∃ K, Relation.ReflTransGen (M.StepBefore w k) a K ∧ K.read = k ∧ M.Reaches w K b := by
  revert ha
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun ha => ⟨b, .refl, le_antisymm ha hb, .refl⟩
  | @head a c hs hr ih =>
    intro ha
    by_cases hlt : a.read < k
    · obtain ⟨K, hK, hKr, hKb⟩ := ih (by have := hs.read_le_succ; omega)
      exact ⟨K, .head ⟨hs, hlt⟩ hK, hKr, hKb⟩
    · exact ⟨a, .refl, by omega, .head hs hr⟩

/-- The computation before the cut only depends on the input prefix and the input length. -/
theorem stepBefore_congr {M : NPBFA Q ι α} {w w' : List α} {k : ℕ}
    (hlen : w'.length = w.length) (hpre : ∀ i < k, w'[i]? = w[i]?) {a K : Cfg Q ι}
    (h : Relation.ReflTransGen (M.StepBefore w k) a K) :
    Relation.ReflTransGen (M.StepBefore w' k) a K := by
  induction h with
  | refl => exact .refl
  | tail _ hs ih => exact ih.tail ⟨hs.1.congr hlen (hpre _ hs.2), hs.2⟩

/-- The computation after the cut only depends on the input suffix and the input length. -/
theorem Reaches.congr_suffix {M : NPBFA Q ι α} {w w' : List α} {k : ℕ}
    (hlen : w'.length = w.length) (hsuf : ∀ i, k ≤ i → w'[i]? = w[i]?) {a b : Cfg Q ι}
    (h : M.Reaches w a b) (ha : k ≤ a.read) : M.Reaches w' a b := by
  induction h with
  | refl => exact .refl
  | @tail c d hac hs ih =>
    have hc : a.read ≤ c.read := Reaches.read_le hac
    exact Relation.ReflTransGen.tail ih (hs.congr hlen (hsuf _ (ha.trans hc)))

/-- In a deterministic automaton the configuration entering the cut is unique. -/
theorem cut_unique {M : NPBFA Q ι α} (hdet : M.IsDet) {w : List α} {k : ℕ} {a K K' : Cfg Q ι}
    (h : Relation.ReflTransGen (M.StepBefore w k) a K)
    (h' : Relation.ReflTransGen (M.StepBefore w k) a K')
    (hK : K.read = k) (hK' : K'.read = k) : K = K' := by
  revert h'
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro h'
    rcases h'.cases_head with rfl | ⟨c, hc, -⟩
    · rfl
    · exact absurd hc.2 (by omega)
  | @head a c hs _ ih =>
    intro h'
    rcases h'.cases_head with rfl | ⟨c', hc', hr'⟩
    · exact absurd hs.2 (by omega)
    · rw [hdet.step_unique hc'.1 hs.1] at hr'
      exact ih hr'

/-- An accepting computation on `w`, cut at any position `k ≤ |w|`. -/
theorem Accepts.exists_cut_cfg {M : NPBFA Q ι α} {w : List α} (hacc : M.Accepts w) {k : ℕ}
    (hk : k ≤ w.length) :
    ∃ K, Relation.ReflTransGen (M.StepBefore w k) M.init K ∧ K.read = k ∧ K.Within w.length ∧
      ∃ c, M.Reaches w K c ∧ M.Final w c := by
  obtain ⟨c, hr, hf⟩ := hacc
  obtain ⟨K, h1, h2, h3⟩ := exists_cut hr (Nat.zero_le k) (hk.trans hf.2.1)
  have h1' : M.Reaches w M.init K := reaches_of_stepBefore h1
  exact ⟨K, h1, h2, h1'.within (M.init_within _), c, h3, hf⟩

/-- **Splicing.** A prefix computation on `x ++ y` entering the cut in configuration `K` and an
accepting suffix computation on `x' ++ y'` leaving `K` combine into an accepting computation on
`x ++ y'` (all words of equal length, cut at `|x| = |x'|`). -/
theorem accepts_splice {M : NPBFA Q ι α} {x x' y y' : List α} (hx : x.length = x'.length)
    (hy : y.length = y'.length) {K : Cfg Q ι}
    (hpre : Relation.ReflTransGen (M.StepBefore (x ++ y) x.length) M.init K)
    (hKr : K.read = x.length)
    (hsuf : ∃ c, M.Reaches (x' ++ y') K c ∧ M.Final (x' ++ y') c) : M.Accepts (x ++ y') := by
  obtain ⟨c, hr, hf⟩ := hsuf
  have hlen1 : (x ++ y').length = (x ++ y).length := by simp [hy]
  have hlen2 : (x ++ y').length = (x' ++ y').length := by simp [hx]
  have h1 : Relation.ReflTransGen (M.StepBefore (x ++ y') x.length) M.init K := by
    refine stepBefore_congr hlen1 (fun i hi => ?_) hpre
    rw [List.getElem?_append_left hi, List.getElem?_append_left hi]
  have h2 : M.Reaches (x ++ y') K c := by
    refine Reaches.congr_suffix (k := x.length) hlen2 (fun i hi => ?_) hr (le_of_eq hKr.symm)
    rw [List.getElem?_append_right hi, List.getElem?_append_right (hx ▸ hi), hx]
  exact ⟨c, Relation.ReflTransGen.trans (reaches_of_stepBefore h1) h2, hf.congr hlen2⟩

/-- Shared pigeonhole step of the crossing lemmas: more accepted words `x j ++ y j` (length `n`,
cut at `k`) than `|Q| (n + 1)^|ι|` force two distinct indices whose computations enter the cut in
the same configuration. -/
theorem exists_common_cut [Fintype Q] [Fintype ι] (M : NPBFA Q ι α) {J : Type} [Fintype J]
    (x y : J → List α) (k n : ℕ) (hx : ∀ j, (x j).length = k) (hy : ∀ j, (y j).length + k = n)
    (hacc : ∀ j, M.Accepts (x j ++ y j))
    (hcard : Fintype.card Q * (n + 1) ^ Fintype.card ι < Fintype.card J) :
    ∃ (K : J → Cfg Q ι) (i j : J), i ≠ j ∧ K i = K j ∧ ∀ j,
      Relation.ReflTransGen (M.StepBefore (x j ++ y j) (x j).length) M.init (K j) ∧
      (K j).read = (x j).length ∧ ∃ c, M.Reaches (x j ++ y j) (K j) c ∧ M.Final (x j ++ y j) c := by
  classical
  have hlen : ∀ j, (x j ++ y j).length = n := fun j => by
    rw [List.length_append, hx, ← hy j, Nat.add_comm]
  have hcut : ∀ j, ∃ K, Relation.ReflTransGen (M.StepBefore (x j ++ y j) (x j).length) M.init K ∧
      K.read = (x j).length ∧ K.Within n ∧
      ∃ c, M.Reaches (x j ++ y j) K c ∧ M.Final (x j ++ y j) c := by
    intro j
    have h := (hacc j).exists_cut_cfg (k := (x j).length) (by simp)
    rw [hlen j] at h
    exact h
  choose K hK1 hK2 hK3 hK4 using hcut
  let f : J → Q × (ι → Fin (n + 1)) := fun j =>
    ((K j).state, fun i => ⟨(K j).blind i, Nat.lt_succ_of_le ((hK3 j).2 i)⟩)
  obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simpa [Fintype.card_prod, Fintype.card_pi] using hcard)
  have hKK : K i = K j := by
    have h1 : (K i).state = (K j).state := congrArg Prod.fst hf
    have h2 := congrArg Prod.snd hf
    apply Cfg.ext h1
    · rw [hK2, hK2, hx, hx]
    · funext t
      exact Fin.mk.inj (congrFun h2 t)
  exact ⟨K, i, j, hij, hKK, fun j => ⟨hK1 j, hK2 j, hK4 j⟩⟩

/-- **Crossing (fooling-set) lemma.** Let `M` have state set `Q` and blind heads indexed by `ι`.
If `M` accepts all words `x j ++ y j` (`j : J`), where every `x j` has length `k` and every word
has length `n`, and `|Q| (n + 1)^|ι| < |J|`, then `M` also accepts a mixed word `x i ++ y j` with
`i ≠ j`. -/
theorem crossing_fooling [Fintype Q] [Fintype ι] (M : NPBFA Q ι α) {J : Type} [Fintype J]
    (x y : J → List α) (k n : ℕ) (hx : ∀ j, (x j).length = k) (hy : ∀ j, (y j).length + k = n)
    (hacc : ∀ j, M.Accepts (x j ++ y j))
    (hcard : Fintype.card Q * (n + 1) ^ Fintype.card ι < Fintype.card J) :
    ∃ i j, i ≠ j ∧ M.Accepts (x i ++ y j) := by
  obtain ⟨K, i, j, hij, hKK, hK⟩ := M.exists_common_cut x y k n hx hy hacc hcard
  refine ⟨i, j, hij, ?_⟩
  have hyy : (y i).length = (y j).length := by have := hy i; have := hy j; omega
  refine accepts_splice ((hx i).trans (hx j).symm) hyy (hK i).1 (hK i).2.1 ?_
  rw [hKK]
  exact (hK j).2.2

/-- **Deterministic crossing lemma.** For a deterministic `M` under the hypotheses of
`crossing_fooling`, two distinct prefixes `x i`, `x j` are indistinguishable by every suffix `z`
of the complementary length. -/
theorem crossing_fooling_det [Fintype Q] [Fintype ι] (M : NPBFA Q ι α) (hdet : M.IsDet)
    {J : Type} [Fintype J]
    (x y : J → List α) (k n : ℕ) (hx : ∀ j, (x j).length = k) (hy : ∀ j, (y j).length + k = n)
    (hacc : ∀ j, M.Accepts (x j ++ y j))
    (hcard : Fintype.card Q * (n + 1) ^ Fintype.card ι < Fintype.card J) :
    ∃ i j, i ≠ j ∧ ∀ z : List α, z.length + k = n →
      (M.Accepts (x i ++ z) ↔ M.Accepts (x j ++ z)) := by
  obtain ⟨K, i, j, hij, hKK, hK⟩ := M.exists_common_cut x y k n hx hy hacc hcard
  have key : ∀ a b : J, K a = K b → ∀ z : List α, z.length + k = n →
      M.Accepts (x a ++ z) → M.Accepts (x b ++ z) := by
    intro a b hab z hz haz
    have hya : (y a).length = z.length := by have := hy a; omega
    have hyb : (y b).length = z.length := by have := hy b; omega
    obtain ⟨K', h1, h2, -, h4⟩ := haz.exists_cut_cfg (k := (x a).length) (by simp)
    have h1' : Relation.ReflTransGen (M.StepBefore (x a ++ z) (x a).length) M.init (K a) := by
      refine stepBefore_congr (by simp [hya]) (fun t ht => ?_) (hK a).1
      rw [List.getElem?_append_left ht, List.getElem?_append_left ht]
    have hKa : K' = K a := cut_unique hdet h1 h1' h2 (hK a).2.1
    refine accepts_splice ((hx b).trans (hx a).symm) hyb (hK b).1 (hK b).2.1 ?_
    rw [← hab, ← hKa]
    exact h4
  exact ⟨i, j, hij, fun z hz => ⟨key i j hKK z hz, key j i hKK.symm z hz⟩⟩

end NPBFA

/-! ## Section 5: Synchronized Product (Intersection) -/

namespace Cfg

variable {Q₁ Q₂ ι₁ ι₂ : Type}

/-- First component of a product configuration. -/
def fst (c : Cfg (Q₁ × Q₂) (ι₁ ⊕ ι₂)) : Cfg Q₁ ι₁ :=
  ⟨c.state.1, c.read, fun i => c.blind (Sum.inl i)⟩

/-- Second component of a product configuration. -/
def snd (c : Cfg (Q₁ × Q₂) (ι₁ ⊕ ι₂)) : Cfg Q₂ ι₂ :=
  ⟨c.state.2, c.read, fun i => c.blind (Sum.inr i)⟩

/-- Pairs two component configurations (sharing the read-head position of the first). -/
def pair (c₁ : Cfg Q₁ ι₁) (c₂ : Cfg Q₂ ι₂) : Cfg (Q₁ × Q₂) (ι₁ ⊕ ι₂) :=
  ⟨(c₁.state, c₂.state), c₁.read, Sum.elim c₁.blind c₂.blind⟩

/-- A transition that keeps the state and moves no head leaves the configuration unchanged. -/
theorem move_pause {Q ι : Type} (n : ℕ) (c : Cfg Q ι) :
    c.move n (c.state, false, fun _ => false) = c :=
  Cfg.ext rfl (advance_false n c.read) (funext fun i => advance_false n (c.blind i))

/-- Transitions with the same effect on the read head yield the same configuration. -/
theorem move_congr_read {Q ι : Type} {n : ℕ} (c : Cfg Q ι) (q : Q) {d d' : Bool} (m : ι → Bool)
    (h : advance n c.read d = advance n c.read d') : c.move n (q, d, m) = c.move n (q, d', m) :=
  Cfg.ext rfl h rfl

/-- A product transition moving only the second factor. -/
theorem pair_move_snd (n : ℕ) (c₁ : Cfg Q₁ ι₁) (c₂ : Cfg Q₂ ι₂) (z1 : Q₂) (zm : ι₂ → Bool) :
    (pair c₁ c₂).move n ((c₁.state, z1), false, Sum.elim (fun _ => false) zm) =
      pair c₁ (c₂.move n (z1, false, zm)) := by
  refine Cfg.ext rfl (advance_false n c₁.read) (funext fun i => ?_)
  cases i with
  | inl i => exact advance_false n (c₁.blind i)
  | inr i => rfl

/-- A product transition moving only the first factor. -/
theorem pair_move_fst (n : ℕ) (c₁ : Cfg Q₁ ι₁) (c₂ : Cfg Q₂ ι₂) (y1 : Q₁) (ym : ι₁ → Bool) :
    (pair c₁ c₂).move n ((y1, c₂.state), false, Sum.elim ym (fun _ => false)) =
      pair (c₁.move n (y1, false, ym)) c₂ := by
  refine Cfg.ext rfl rfl (funext fun i => ?_)
  cases i with
  | inl i => rfl
  | inr i => exact advance_false n (c₂.blind i)

/-- A product transition advancing the shared read head in both factors. -/
theorem pair_move_both (n : ℕ) (c₁ : Cfg Q₁ ι₁) (c₂ : Cfg Q₂ ι₂) (y1 : Q₁) (z1 : Q₂)
    (ym : ι₁ → Bool) (zm : ι₂ → Bool) :
    (pair c₁ c₂).move n ((y1, z1), true, Sum.elim ym zm) =
      pair (c₁.move n (y1, true, ym)) (c₂.move n (z1, true, zm)) := by
  refine Cfg.ext rfl rfl (funext fun i => ?_)
  cases i with
  | inl i => rfl
  | inr i => rfl

end Cfg

namespace NPBFA

variable {Q₁ Q₂ ι₁ ι₂ α : Type}

/-- Synchronized product of two partially blind automata sharing one read head. The first
automaton is frozen as soon as it is in an accepting configuration; otherwise it has priority while
its read head stays, and read-head advances are performed jointly. The product has
`|ι₁| + |ι₂|` blind heads and is deterministic whenever both factors are. -/
def prod (M₁ : NPBFA Q₁ ι₁ α) (M₂ : NPBFA Q₂ ι₂ α) : NPBFA (Q₁ × Q₂) (ι₁ ⊕ ι₂) α where
  start := (M₁.start, M₂.start)
  accept := {q | q.1 ∈ M₁.accept ∧ q.2 ∈ M₂.accept}
  step := fun q s f =>
    {r | ((q.1 ∈ M₁.accept ∧ s = none ∧ ∀ i, f (Sum.inl i) = true) ∧
            ∃ z ∈ M₂.step q.2 s (fun i => f (Sum.inr i)),
              r = ((q.1, z.1), false, Sum.elim (fun _ => false) z.2.2)) ∨
         (¬(q.1 ∈ M₁.accept ∧ s = none ∧ ∀ i, f (Sum.inl i) = true) ∧
            ∃ y ∈ M₁.step q.1 s (fun i => f (Sum.inl i)),
              ((y.2.1 = false ∨ s = none) ∧
                r = ((y.1, q.2), false, Sum.elim y.2.2 (fun _ => false))) ∨
              (y.2.1 = true ∧ s ≠ none ∧ ∃ z ∈ M₂.step q.2 s (fun i => f (Sum.inr i)),
                (z.2.1 = false ∧ r = ((q.1, z.1), false, Sum.elim (fun _ => false) z.2.2)) ∨
                (z.2.1 = true ∧ r = ((y.1, z.1), true, Sum.elim y.2.2 z.2.2))))}

/-- The product of deterministic automata is deterministic. -/
theorem prod_isDet {M₁ : NPBFA Q₁ ι₁ α} {M₂ : NPBFA Q₂ ι₂ α} (h₁ : M₁.IsDet) (h₂ : M₂.IsDet) :
    (M₁.prod M₂).IsDet := by
  intro q s f r hr r' hr'
  rcases hr with ⟨hd, z, hz, rfl⟩ | ⟨hd, y, hy, hr⟩
  · rcases hr' with ⟨-, z', hz', rfl⟩ | ⟨hd', -⟩
    · rw [h₂ _ _ _ hz hz']
    · exact absurd hd hd'
  · rcases hr' with ⟨hd', -⟩ | ⟨-, y', hy', hr'⟩
    · exact absurd hd' hd
    · obtain rfl := h₁ _ _ _ hy hy'
      rcases hr with ⟨hy1, rfl⟩ | ⟨hy1, hs, z, hz, hr⟩
      · rcases hr' with ⟨-, rfl⟩ | ⟨hy1', hs', -⟩
        · rfl
        · rcases hy1 with hy1 | hy1
          · rw [hy1] at hy1'
            exact absurd hy1' (by simp)
          · exact absurd hy1 hs'
      · rcases hr' with ⟨hy1', -⟩ | ⟨-, -, z', hz', hr'⟩
        · rcases hy1' with hy1' | hy1'
          · rw [hy1'] at hy1
            exact absurd hy1 (by simp)
          · exact absurd hy1' hs
        · obtain rfl := h₂ _ _ _ hz hz'
          rcases hr with ⟨hz1, rfl⟩ | ⟨hz1, rfl⟩
          · rcases hr' with ⟨-, rfl⟩ | ⟨hz1', -⟩
            · rfl
            · rw [hz1] at hz1'
              exact absurd hz1' (by simp)
          · rcases hr' with ⟨hz1', -⟩ | ⟨-, rfl⟩
            · rw [hz1] at hz1'
              exact absurd hz1' (by simp)
            · rfl

/-- Each product step is a step or a pause of the first factor, and of the second factor. -/
theorem prod_step_proj {M₁ : NPBFA Q₁ ι₁ α} {M₂ : NPBFA Q₂ ι₂ α} {w : List α}
    {c c' : Cfg (Q₁ × Q₂) (ι₁ ⊕ ι₂)} (h : (M₁.prod M₂).Step w c c') :
    (M₁.Step w c.fst c'.fst ∨ c'.fst = c.fst) ∧ (M₂.Step w c.snd c'.snd ∨ c'.snd = c.snd) := by
  obtain ⟨r, hr, rfl⟩ := h
  rcases hr with ⟨hd, ⟨z1, zd, zm⟩, hz, rfl⟩ | ⟨-, ⟨y1, yd, ym⟩, hy, hr⟩
  · have hend : w.length ≤ c.snd.read := List.getElem?_eq_none_iff.mp hd.2.1
    have e1 : (c.move w.length ((c.state.1, z1), false, Sum.elim (fun _ => false) zm)).fst =
        c.fst.move w.length (c.fst.state, false, fun _ => false) := rfl
    have e2 : (c.move w.length ((c.state.1, z1), false, Sum.elim (fun _ => false) zm)).snd =
        c.snd.move w.length (z1, false, zm) := rfl
    exact ⟨Or.inr (e1.trans (Cfg.move_pause _ _)), Or.inl ⟨(z1, zd, zm), hz, e2.trans
      (Cfg.move_congr_read _ _ _ ((advance_of_le hend false).trans (advance_of_le hend zd).symm))⟩⟩
  · rcases hr with ⟨hy1, rfl⟩ | ⟨hy1, -, ⟨z1, zd, zm⟩, hz, hr⟩
    · have e1 : (c.move w.length ((y1, c.state.2), false, Sum.elim ym (fun _ => false))).fst =
          c.fst.move w.length (y1, false, ym) := rfl
      have e2 : (c.move w.length ((y1, c.state.2), false, Sum.elim ym (fun _ => false))).snd =
          c.snd.move w.length (c.snd.state, false, fun _ => false) := rfl
      have hread : advance w.length c.fst.read false = advance w.length c.fst.read yd := by
        rcases hy1 with hy1 | hy1
        · have hy1' : yd = false := hy1
          rw [hy1']
        · have hend : w.length ≤ c.fst.read := List.getElem?_eq_none_iff.mp hy1
          exact (advance_of_le hend false).trans (advance_of_le hend yd).symm
      exact ⟨Or.inl ⟨(y1, yd, ym), hy, e1.trans (Cfg.move_congr_read _ _ _ hread)⟩,
        Or.inr (e2.trans (Cfg.move_pause _ _))⟩
    · have hy1' : yd = true := hy1
      subst hy1'
      rcases hr with ⟨hz1, rfl⟩ | ⟨hz1, rfl⟩
      · have hz1' : zd = false := hz1
        subst hz1'
        have e1 : (c.move w.length ((c.state.1, z1), false, Sum.elim (fun _ => false) zm)).fst =
            c.fst.move w.length (c.fst.state, false, fun _ => false) := rfl
        exact ⟨Or.inr (e1.trans (Cfg.move_pause _ _)), Or.inl ⟨(z1, false, zm), hz, rfl⟩⟩
      · have hz1' : zd = true := hz1
        subst hz1'
        exact ⟨Or.inl ⟨(y1, true, ym), hy, rfl⟩, Or.inl ⟨(z1, true, zm), hz, rfl⟩⟩

/-- Every accepting computation can be truncated at its first accepting configuration. -/
theorem exists_first_final {Q ι : Type} {M : NPBFA Q ι α} {w : List α} {a b : Cfg Q ι}
    (h : M.Reaches w a b) (hf : M.Final w b) :
    ∃ b', Relation.ReflTransGen (fun x y => M.Step w x y ∧ ¬ M.Final w x) a b' ∧ M.Final w b' := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨b, .refl, hf⟩
  | @head a c hs _ ih =>
    by_cases hfa : M.Final w a
    · exact ⟨a, .refl, hfa⟩
    · obtain ⟨b', hb', hfb'⟩ := ih
      exact ⟨b', .head ⟨hs, hfa⟩ hb', hfb'⟩

/-- Once the first factor is accepting, the product replays any computation of the second. -/
theorem prod_reaches_snd {M₁ : NPBFA Q₁ ι₁ α} {M₂ : NPBFA Q₂ ι₂ α} {w : List α}
    {c₁ : Cfg Q₁ ι₁} (hf : M₁.Final w c₁) {c₂ e₂ : Cfg Q₂ ι₂} (h : M₂.Reaches w c₂ e₂)
    (hr : c₂.read = c₁.read) :
    (M₁.prod M₂).Reaches w (Cfg.pair c₁ c₂) (Cfg.pair c₁ e₂) ∧ e₂.read = c₁.read := by
  induction h with
  | refl => exact ⟨.refl, hr⟩
  | @tail d e _ hs ih =>
    obtain ⟨ih1, ih2⟩ := ih
    obtain ⟨⟨z1, zd, zm⟩, hz, rfl⟩ := hs
    have hend : w.length ≤ d.read := ih2 ▸ hf.2.1
    have hmv : d.move w.length (z1, zd, zm) = d.move w.length (z1, false, zm) :=
      Cfg.move_congr_read _ _ _ ((advance_of_le hend zd).trans (advance_of_le hend false).symm)
    have hz' : (z1, zd, zm) ∈ M₂.step d.state w[c₁.read]? (d.atEnd w.length) := ih2 ▸ hz
    rw [hmv]
    refine ⟨Relation.ReflTransGen.tail ih1 ⟨((c₁.state, z1), false, Sum.elim (fun _ => false) zm),
      Or.inl ⟨⟨hf.1, List.getElem?_eq_none_iff.mpr hf.2.1, fun i => decide_eq_true (hf.2.2 i)⟩,
        (z1, zd, zm), hz', rfl⟩, (Cfg.pair_move_snd _ _ _ _ _).symm⟩, ?_⟩
    show advance w.length d.read false = c₁.read
    rw [advance_false]
    exact ih2

/-- While the first factor wants to advance the shared read head, the product lets the second
factor catch up until it advances too, and then performs the joint advance. -/
theorem prod_catchup {M₁ : NPBFA Q₁ ι₁ α} {M₂ : NPBFA Q₂ ι₂ α} {w : List α}
    {c₁ : Cfg Q₁ ι₁} {y1 : Q₁} {ym : ι₁ → Bool}
    (hy : (y1, true, ym) ∈ M₁.step c₁.state w[c₁.read]? (c₁.atEnd w.length))
    (hs : w[c₁.read]? ≠ none) {c₂ e₂ : Cfg Q₂ ι₂} (h : M₂.Reaches w c₂ e₂)
    (hf₂ : M₂.Final w e₂) (hr : c₂.read = c₁.read) :
    ∃ d, (M₁.prod M₂).Reaches w (Cfg.pair c₁ c₂) (Cfg.pair (c₁.move w.length (y1, true, ym)) d) ∧
      d.read = (c₁.move w.length (y1, true, ym)).read ∧ M₂.Reaches w d e₂ := by
  revert hr
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro hr
    exact absurd (List.getElem?_eq_none_iff.mpr (hr ▸ hf₂.2.1)) hs
  | @head c₂ c₂' hstep hrest ih =>
    intro hr
    have hnd : ¬(c₁.state ∈ M₁.accept ∧ w[c₁.read]? = none ∧
        ∀ i, (Cfg.pair c₁ c₂).atEnd w.length (Sum.inl i) = true) := fun h => hs h.2.1
    obtain ⟨⟨z1, zd, zm⟩, hz, rfl⟩ := hstep
    have hz' : (z1, zd, zm) ∈ M₂.step c₂.state w[c₁.read]? (c₂.atEnd w.length) := hr ▸ hz
    cases zd with
    | false =>
      have hstep' : (M₁.prod M₂).Step w (Cfg.pair c₁ c₂)
          (Cfg.pair c₁ (c₂.move w.length (z1, false, zm))) :=
        ⟨((c₁.state, z1), false, Sum.elim (fun _ => false) zm),
          Or.inr ⟨hnd, (y1, true, ym), hy, Or.inr ⟨rfl, hs, (z1, false, zm), hz',
            Or.inl ⟨rfl, rfl⟩⟩⟩, (Cfg.pair_move_snd _ _ _ _ _).symm⟩
      have hr' : (c₂.move w.length (z1, false, zm)).read = c₁.read := by
        show advance w.length c₂.read false = c₁.read
        rw [advance_false]
        exact hr
      obtain ⟨d, hd1, hd2, hd3⟩ := ih hr'
      exact ⟨d, Relation.ReflTransGen.head hstep' hd1, hd2, hd3⟩
    | true =>
      refine ⟨c₂.move w.length (z1, true, zm), Relation.ReflTransGen.single
        ⟨((y1, z1), true, Sum.elim ym zm),
          Or.inr ⟨hnd, (y1, true, ym), hy, Or.inr ⟨rfl, hs, (z1, true, zm), hz',
            Or.inr ⟨rfl, rfl⟩⟩⟩, (Cfg.pair_move_both _ _ _ _ _ _ _).symm⟩, ?_, hrest⟩
      show advance w.length c₂.read true = advance w.length c₁.read true
      rw [hr]

/-- Completeness of the product: a first-accepting computation of the first factor and an
accepting computation of the second factor, started with synchronized read heads, combine into a
product computation. -/
theorem prod_reaches_pair {M₁ : NPBFA Q₁ ι₁ α} {M₂ : NPBFA Q₂ ι₂ α} {w : List α}
    {c₁ e₁ : Cfg Q₁ ι₁}
    (h₁ : Relation.ReflTransGen (fun x y => M₁.Step w x y ∧ ¬ M₁.Final w x) c₁ e₁)
    (hf₁ : M₁.Final w e₁) {e₂ : Cfg Q₂ ι₂} (hf₂ : M₂.Final w e₂) :
    ∀ c₂ : Cfg Q₂ ι₂, M₂.Reaches w c₂ e₂ → c₂.read = c₁.read →
      (M₁.prod M₂).Reaches w (Cfg.pair c₁ c₂) (Cfg.pair e₁ e₂) := by
  induction h₁ using Relation.ReflTransGen.head_induction_on with
  | refl => exact fun c₂ h₂ hr => (prod_reaches_snd hf₁ h₂ hr).1
  | @head c₁ c₁' hstep _ ih =>
    intro c₂ h₂ hr
    obtain ⟨⟨⟨y1, yd, ym⟩, hy, rfl⟩, hnf⟩ := hstep
    by_cases hstay : yd = false ∨ w[c₁.read]? = none
    · have hread : advance w.length c₁.read yd = advance w.length c₁.read false := by
        rcases hstay with rfl | hnone
        · rfl
        · have hend : w.length ≤ c₁.read := List.getElem?_eq_none_iff.mp hnone
          exact (advance_of_le hend yd).trans (advance_of_le hend false).symm
      have hmv : c₁.move w.length (y1, yd, ym) = c₁.move w.length (y1, false, ym) :=
        Cfg.move_congr_read _ _ _ hread
      rw [hmv] at ih
      have hnd : ¬(c₁.state ∈ M₁.accept ∧ w[c₁.read]? = none ∧
          ∀ i, (Cfg.pair c₁ c₂).atEnd w.length (Sum.inl i) = true) := fun h =>
        hnf ⟨h.1, List.getElem?_eq_none_iff.mp h.2.1, fun i => of_decide_eq_true (h.2.2 i)⟩
      have hstep' : (M₁.prod M₂).Step w (Cfg.pair c₁ c₂)
          (Cfg.pair (c₁.move w.length (y1, false, ym)) c₂) :=
        ⟨((y1, c₂.state), false, Sum.elim ym (fun _ => false)),
          Or.inr ⟨hnd, (y1, yd, ym), hy, Or.inl ⟨hstay, rfl⟩⟩, (Cfg.pair_move_fst _ _ _ _ _).symm⟩
      have hr' : c₂.read = (c₁.move w.length (y1, false, ym)).read := by
        show c₂.read = advance w.length c₁.read false
        rw [advance_false]
        exact hr
      exact Relation.ReflTransGen.head hstep' (ih c₂ h₂ hr')
    · have hyd : yd = true := by
        cases yd with
        | false => exact absurd (Or.inl rfl) hstay
        | true => rfl
      subst hyd
      have hs : w[c₁.read]? ≠ none := fun h => hstay (Or.inr h)
      obtain ⟨d, hd1, hd2, hd3⟩ := prod_catchup hy hs h₂ hf₂ hr
      exact Relation.ReflTransGen.trans hd1 (ih d hd3 hd2)

/-- **Product theorem.** The synchronized product accepts exactly the intersection. -/
theorem prod_language (M₁ : NPBFA Q₁ ι₁ α) (M₂ : NPBFA Q₂ ι₂ α) :
    (M₁.prod M₂).language = M₁.language ⊓ M₂.language := by
  ext w
  constructor
  · rintro ⟨c, hr, hf⟩
    have hinv : M₁.Reaches w M₁.init c.fst ∧ M₂.Reaches w M₂.init c.snd := by
      refine Reaches.invariant
        (fun c => M₁.Reaches w M₁.init c.fst ∧ M₂.Reaches w M₂.init c.snd) ?_ hr ⟨.refl, .refl⟩
      intro c c' hc hs
      obtain ⟨h1, h2⟩ := prod_step_proj hs
      refine ⟨?_, ?_⟩
      · rcases h1 with h1 | h1
        · exact Relation.ReflTransGen.tail hc.1 h1
        · rw [h1]
          exact hc.1
      · rcases h2 with h2 | h2
        · exact Relation.ReflTransGen.tail hc.2 h2
        · rw [h2]
          exact hc.2
    exact ⟨⟨c.fst, hinv.1, hf.1.1, hf.2.1, fun i => hf.2.2 (Sum.inl i)⟩,
      ⟨c.snd, hinv.2, hf.1.2, hf.2.1, fun i => hf.2.2 (Sum.inr i)⟩⟩
  · rintro ⟨⟨e₁, hr₁, hf₁⟩, ⟨e₂, hr₂, hf₂⟩⟩
    obtain ⟨e₁', hr₁', hf₁'⟩ := exists_first_final hr₁ hf₁
    have hinit : (M₁.prod M₂).init = Cfg.pair M₁.init M₂.init := by
      refine Cfg.ext rfl rfl (funext fun i => ?_)
      cases i with
      | inl i => rfl
      | inr i => rfl
    refine ⟨Cfg.pair e₁' e₂, ?_, ⟨hf₁'.1, hf₂.1⟩, hf₁'.2.1, fun i => ?_⟩
    · rw [hinit]
      exact prod_reaches_pair hr₁' hf₁' hf₂ M₂.init hr₂ rfl
    · cases i with
      | inl i => exact hf₁'.2.2 i
      | inr i => exact hf₂.2.2 i

end NPBFA

/-! ## Section 6: Head Padding and Intersection Closure -/

/-- The one-state deterministic automaton that drives all heads to the endmarker and accepts
every input. -/
def acceptAll (ι α : Type) : DPBFA Unit ι α :=
  ⟨(), Set.univ, fun _ _ _ => some ((), true, fun _ => true)⟩

/-- A transition strictly decreases the potential as soon as one head effectively moves. -/
theorem Cfg.potential_move_lt {Q ι : Type} [Fintype ι] (n : ℕ) (c : Cfg Q ι)
    (x : Q × Bool × (ι → Bool))
    (h : (x.2.1 = true ∧ c.read < n) ∨ ∃ i, x.2.2 i = true ∧ c.blind i < n) :
    (c.move n x).potential n < c.potential n := by
  have hr : n - advance n c.read x.2.1 ≤ n - c.read := by
    have := le_advance n c.read x.2.1
    omega
  have hb : ∀ i ∈ Finset.univ, n - advance n (c.blind i) (x.2.2 i) ≤ n - c.blind i := by
    intro i _
    have := le_advance n (c.blind i) (x.2.2 i)
    omega
  unfold Cfg.potential Cfg.move
  rcases h with ⟨hd, hlt⟩ | ⟨i, hd, hlt⟩
  · have hr' : n - advance n c.read x.2.1 < n - c.read := by
      rw [hd, advance_true_lt hlt]
      omega
    exact Nat.add_lt_add_of_lt_of_le hr' (Finset.sum_le_sum hb)
  · have hb' : n - advance n (c.blind i) (x.2.2 i) < n - c.blind i := by
      rw [hd, advance_true_lt hlt]
      omega
    exact Nat.add_lt_add_of_le_of_lt hr (Finset.sum_lt_sum hb ⟨i, Finset.mem_univ _, hb'⟩)

/-- `acceptAll` accepts every word. -/
theorem acceptAll_accepts {ι α : Type} [Fintype ι] (w : List α) :
    (acceptAll ι α).toNPBFA.Accepts w := by
  refine NPBFA.accepts_of_progress _ w (fun _ => True) (fun c => c.potential w.length) trivial ?_
  intro c _
  by_cases hfin : w.length ≤ c.read ∧ ∀ i, w.length ≤ c.blind i
  · exact Or.inl ⟨Set.mem_univ _, hfin.1, hfin.2⟩
  · refine Or.inr ⟨c.move w.length ((), true, fun _ => true),
      (acceptAll ι α).step_of_eq rfl, trivial, Cfg.potential_move_lt _ _ _ ?_⟩
    by_cases hr : c.read < w.length
    · exact Or.inl ⟨rfl, hr⟩
    · refine Or.inr ?_
      by_contra hne
      exact hfin ⟨Nat.le_of_not_lt hr, fun i => Nat.le_of_not_lt fun hi => hne ⟨i, rfl, hi⟩⟩

/-- The language of `acceptAll` is the full language. -/
theorem acceptAll_language {ι α : Type} [Fintype ι] :
    (acceptAll ι α).toNPBFA.language = ⊤ := by
  ext w
  exact ⟨fun _ => trivial, fun _ => acceptAll_accepts w⟩

/-- **Intersection closure (nondeterministic).** Languages of automata with `b₁` and `b₂` blind
heads intersect to a language of an automaton with `b₁ + b₂` blind heads. -/
theorem InNPBFA.inter {α : Type} {b₁ b₂ : ℕ} {L₁ L₂ : Language α} (h₁ : InNPBFA b₁ L₁)
    (h₂ : InNPBFA b₂ L₂) : InNPBFA (b₁ + b₂) (L₁ ⊓ L₂) := by
  obtain ⟨Q₁, ι₁, _, _, M₁, rfl, rfl⟩ := h₁
  obtain ⟨Q₂, ι₂, _, _, M₂, rfl, rfl⟩ := h₂
  exact ⟨Q₁ × Q₂, ι₁ ⊕ ι₂, inferInstance, inferInstance, M₁.prod M₂, Fintype.card_sum,
    M₁.prod_language M₂⟩

/-- **Intersection closure (deterministic).** -/
theorem InDPBFA.inter {α : Type} {b₁ b₂ : ℕ} {L₁ L₂ : Language α} (h₁ : InDPBFA b₁ L₁)
    (h₂ : InDPBFA b₂ L₂) : InDPBFA (b₁ + b₂) (L₁ ⊓ L₂) := by
  obtain ⟨Q₁, ι₁, _, _, M₁, rfl, hd₁, rfl⟩ := h₁
  obtain ⟨Q₂, ι₂, _, _, M₂, rfl, hd₂, rfl⟩ := h₂
  exact ⟨Q₁ × Q₂, ι₁ ⊕ ι₂, inferInstance, inferInstance, M₁.prod M₂, Fintype.card_sum,
    NPBFA.prod_isDet hd₁ hd₂, M₁.prod_language M₂⟩

/-- **Head padding (nondeterministic):** `L(k-NPBFA) ⊆ L((k + c)-NPBFA)`. -/
theorem InNPBFA.mono {α : Type} {b : ℕ} {L : Language α} (h : InNPBFA b L) (c : ℕ) :
    InNPBFA (b + c) L := by
  have hall : InNPBFA c (⊤ : Language α) :=
    ⟨Unit, Fin c, inferInstance, inferInstance, (acceptAll (Fin c) α).toNPBFA, Fintype.card_fin c,
      acceptAll_language⟩
  have := h.inter hall
  rwa [inf_top_eq] at this

/-- **Head padding (deterministic):** `L(k-DPBFA) ⊆ L((k + c)-DPBFA)`. -/
theorem InDPBFA.mono {α : Type} {b : ℕ} {L : Language α} (h : InDPBFA b L) (c : ℕ) :
    InDPBFA (b + c) L := by
  have hall : InDPBFA c (⊤ : Language α) :=
    ⟨Unit, Fin c, inferInstance, inferInstance, (acceptAll (Fin c) α).toNPBFA, Fintype.card_fin c,
      (acceptAll (Fin c) α).isDet, acceptAll_language⟩
  have := h.inter hall
  rwa [inf_top_eq] at this

/-- Monotonicity of the nondeterministic classes in the number of blind heads. -/
theorem InNPBFA.mono_le {α : Type} {b b' : ℕ} {L : Language α} (h : InNPBFA b L) (hb : b ≤ b') :
    InNPBFA b' L := by
  have := h.mono (b' - b)
  rwa [Nat.add_sub_cancel' hb] at this

/-- Monotonicity of the deterministic classes in the number of blind heads. -/
theorem InDPBFA.mono_le {α : Type} {b b' : ℕ} {L : Language α} (h : InDPBFA b L) (hb : b ≤ b') :
    InDPBFA b' L := by
  have := h.mono (b' - b)
  rwa [Nat.add_sub_cancel' hb] at this

/-! ## Section 7: Halting Complementation of Deterministic Automata -/

namespace DPBFA

variable {Q ι α : Type}

/-- The successor configuration of a deterministic automaton, if any. -/
def next (D : DPBFA Q ι α) (w : List α) (c : Cfg Q ι) : Option (Cfg Q ι) :=
  (D.step c.state w[c.read]? (c.atEnd w.length)).map (c.move w.length)

/-- The unique computation of a deterministic automaton: `run w t` is the configuration after
`t` steps, or `none` once the automaton has halted. -/
def run (D : DPBFA Q ι α) (w : List α) : ℕ → Option (Cfg Q ι)
  | 0 => some D.toNPBFA.init
  | t + 1 => (D.run w t).bind (D.next w)

/-- Steps of a deterministic automaton are given by `next`. -/
theorem step_iff_next (D : DPBFA Q ι α) {w : List α} {c c' : Cfg Q ι} :
    D.toNPBFA.Step w c c' ↔ D.next w c = some c' := by
  rw [D.step_iff]
  unfold next
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [hx]
    rfl
  · intro h
    cases hx : D.step c.state w[c.read]? (c.atEnd w.length) with
    | none =>
      rw [hx] at h
      exact absurd h (by simp)
    | some x =>
      rw [hx] at h
      exact ⟨x, rfl, (Option.some.inj h).symm⟩

/-- Reachable configurations are exactly the configurations of the run. -/
theorem reaches_iff_run (D : DPBFA Q ι α) {w : List α} {c : Cfg Q ι} :
    D.toNPBFA.Reaches w D.toNPBFA.init c ↔ ∃ t, D.run w t = some c := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hs ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨t + 1, ?_⟩
      show (D.run w t).bind (D.next w) = some _
      rw [ht, Option.bind_some]
      exact D.step_iff_next.mp hs
  · rintro ⟨t, ht⟩
    induction t generalizing c with
    | zero =>
      have h : some D.toNPBFA.init = some c := ht
      rw [← Option.some.inj h]
      exact .refl
    | succ t ih =>
      have h : (D.run w t).bind (D.next w) = some c := ht
      cases hr : D.run w t with
      | none =>
        rw [hr] at h
        exact absurd h (by simp)
      | some c0 =>
        rw [hr, Option.bind_some] at h
        exact Relation.ReflTransGen.tail (ih hr) (D.step_iff_next.mpr h)

/-- Acceptance of a deterministic automaton in terms of its run. -/
theorem accepts_iff_run (D : DPBFA Q ι α) {w : List α} :
    D.toNPBFA.Accepts w ↔ ∃ t c, D.run w t = some c ∧ D.toNPBFA.Final w c := by
  constructor
  · rintro ⟨c, hr, hf⟩
    obtain ⟨t, ht⟩ := D.reaches_iff_run.mp hr
    exact ⟨t, c, ht, hf⟩
  · rintro ⟨t, c, ht, hf⟩
    exact ⟨c, D.reaches_iff_run.mpr ⟨t, ht⟩, hf⟩

/-- Runs that agree at two times agree at all equally shifted later times. -/
theorem run_add_of_eq (D : DPBFA Q ι α) {w : List α} {a b : ℕ} (h : D.run w a = D.run w b)
    (j : ℕ) : D.run w (a + j) = D.run w (b + j) := by
  induction j with
  | zero => exact h
  | succ j ih =>
    show (D.run w (a + j)).bind (D.next w) = (D.run w (b + j)).bind (D.next w)
    rw [ih]

/-- A halted run stays halted. -/
theorem run_none_add (D : DPBFA Q ι α) {w : List α} {t : ℕ} (h : D.run w t = none) (j : ℕ) :
    D.run w (t + j) = none := by
  induction j with
  | zero => exact h
  | succ j ih =>
    show (D.run w (t + j)).bind (D.next w) = none
    rw [ih]
    rfl

/-- A run that repeats a configuration at times `a < b` only ever visits, from time `a` on,
configurations already seen in the window `[a, b)`. -/
theorem run_periodic (D : DPBFA Q ι α) {w : List α} {a b : ℕ} (hab : a < b)
    (h : D.run w a = D.run w b) :
    ∀ s, a ≤ s → ∃ s', a ≤ s' ∧ s' < b ∧ D.run w s = D.run w s' := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro hs
    by_cases hsb : s < b
    · exact ⟨s, hs, hsb, rfl⟩
    · obtain ⟨s', h1, h2, h3⟩ := ih (a + (s - b)) (by omega) (by omega)
      have e : b + (s - b) = s := by omega
      have h4 := D.run_add_of_eq h (s - b)
      rw [e] at h4
      exact ⟨s', h1, h2, h4.symm.trans h3⟩

/-- Control states of the complement automaton: `none` is the unique accepting state,
`some none` is the sweep state that drives all heads to the endmarker, and `some (some (q, k))`
simulates state `q` with stall counter `k < |Q|` (the number of consecutive simulated steps
without effective head movement). There are exactly `|Q|² + 2` such states. -/
abbrev ComplState (Q : Type) [Fintype Q] : Type := Option (Option (Q × Fin (Fintype.card Q)))

/-- The complement automaton has exactly `|Q|² + 2` control states. -/
theorem card_complState (Q : Type) [Fintype Q] :
    Fintype.card (ComplState Q) = Fintype.card Q ^ 2 + 2 := by
  simp [ComplState, Fintype.card_option, Fintype.card_prod, Fintype.card_fin, pow_two]

open Classical in
/-- **Halting complement automaton.** Simulates `D` while counting consecutive steps without
*effective* head movement (a head commanded to move while not scanning the endmarker). It halts
and rejects as soon as `D` is in an accepting configuration; when `D` halts, or stalls for `|Q|`
consecutive steps (and hence loops forever), it sweeps all heads to the endmarker and accepts. -/
noncomputable def compl [Fintype Q] [Fintype ι] (D : DPBFA Q ι α) : DPBFA (ComplState Q) ι α where
  start := some (some (D.start, ⟨0, Fintype.card_pos_iff.mpr ⟨D.start⟩⟩))
  accept := {none}
  step := fun r s f =>
    match r with
    | none => none
    | some none =>
        if s = none ∧ ∀ i, f i = true then some (none, false, fun _ => false)
        else some (some none, true, fun _ => true)
    | some (some (q, k)) =>
        if q ∈ D.accept ∧ s = none ∧ ∀ i, f i = true then none
        else
          match D.step q s f with
          | none => some (some none, false, fun _ => false)
          | some x =>
              if (x.2.1 = true ∧ s ≠ none) ∨ ∃ i, x.2.2 i = true ∧ f i = false then
                some (some (some (x.1, ⟨0, Fintype.card_pos_iff.mpr ⟨D.start⟩⟩)), x.2.1, x.2.2)
              else if h : k.val + 1 < Fintype.card Q then
                some (some (some (x.1, ⟨k.val + 1, h⟩)), x.2.1, x.2.2)
              else some (some none, false, fun _ => false)

/-- Progress measure of the complement automaton. -/
def complMeasure [Fintype Q] [Fintype ι] (w : List α) (c : Cfg (ComplState Q) ι) : ℕ :=
  match c.state with
  | none => 0
  | some none => c.potential w.length + 1
  | some (some (_, k)) =>
      c.potential w.length * (Fintype.card Q + 1) + (Fintype.card Q - k.val) + 2

/-- Invariant of the complement automaton: a simulating configuration `(q, k)` sits on the run
of `D` at some time `t`, no earlier configuration of the run is accepting, and the last `k + 1`
configurations of the run share the current head positions; the sweep and accepting states are
only entered once `D` is known not to accept. -/
def ComplInv [Fintype Q] (D : DPBFA Q ι α) (w : List α) (c : Cfg (ComplState Q) ι) : Prop :=
  match c.state with
  | none => ¬ D.toNPBFA.Accepts w ∧ w.length ≤ c.read ∧ ∀ i, w.length ≤ c.blind i
  | some none => ¬ D.toNPBFA.Accepts w
  | some (some (q, k)) =>
      ∃ t, D.run w t = some ⟨q, c.read, c.blind⟩ ∧
        (∀ t' < t, ∀ c', D.run w t' = some c' → ¬ D.toNPBFA.Final w c') ∧
        k.val ≤ t ∧ ∀ j ≤ k.val, ∃ qj, D.run w (t - j) = some ⟨qj, c.read, c.blind⟩

/-- **Step specification of the complement automaton.** Under the invariant, either `D` is in an
accepting configuration, or the complement automaton is in an accepting configuration, or it
makes a step that preserves the invariant and strictly decreases the progress measure. -/
theorem compl_spec [Fintype Q] [Fintype ι] (D : DPBFA Q ι α) (w : List α)
    (c : Cfg (ComplState Q) ι) (hc : D.ComplInv w c) :
    (∃ q k, c.state = some (some (q, k)) ∧ D.toNPBFA.Final w ⟨q, c.read, c.blind⟩) ∨
    D.compl.toNPBFA.Final w c ∨
    ∃ c', D.compl.toNPBFA.Step w c c' ∧ D.ComplInv w c' ∧
      complMeasure w c' < complMeasure w c := by
  classical
  obtain ⟨st, p, bl⟩ := c
  match st, hc with
  | none, hc =>
    have hc' : ¬ D.toNPBFA.Accepts w ∧ w.length ≤ p ∧ ∀ i, w.length ≤ bl i := hc
    exact Or.inr (Or.inl ⟨rfl, hc'.2.1, hc'.2.2⟩)
  | some none, hc =>
    have hc' : ¬ D.toNPBFA.Accepts w := hc
    refine Or.inr (Or.inr ?_)
    by_cases hall : w[p]? = none ∧ ∀ i, decide (w.length ≤ bl i) = true
    · have hstep : D.compl.step (some none) w[p]? (fun i => decide (w.length ≤ bl i)) =
          some (none, false, fun _ => false) := by
        simp only [compl]
        exact ite_eq_left hall
      refine ⟨_, D.compl.step_of_eq (c := ⟨some none, p, bl⟩) hstep, ?_, ?_⟩
      · refine ⟨hc', ?_, fun i => ?_⟩
        · show w.length ≤ advance w.length p false
          rw [advance_false]
          exact List.getElem?_eq_none_iff.mp hall.1
        · show w.length ≤ advance w.length (bl i) false
          rw [advance_false]
          exact of_decide_eq_true (hall.2 i)
      · show 0 < Cfg.potential w.length (⟨some none, p, bl⟩ : Cfg (ComplState Q) ι) + 1
        omega
    · have hstep : D.compl.step (some none) w[p]? (fun i => decide (w.length ≤ bl i)) =
          some (some none, true, fun _ => true) := by
        simp only [compl]
        exact ite_eq_right hall
      refine ⟨_, D.compl.step_of_eq (c := ⟨some none, p, bl⟩) hstep, hc', ?_⟩
      have hlt := Cfg.potential_move_lt w.length (⟨some none, p, bl⟩ : Cfg (ComplState Q) ι)
        (some none, true, fun _ => true) (by
          by_cases hp : p < w.length
          · exact Or.inl ⟨rfl, hp⟩
          · refine Or.inr ?_
            by_contra hne
            refine hall ⟨List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hp), fun i => ?_⟩
            exact decide_eq_true (Nat.le_of_not_lt fun hi => hne ⟨i, rfl, hi⟩))
      show Cfg.potential w.length ((⟨some none, p, bl⟩ : Cfg (ComplState Q) ι).move w.length
        (some none, true, fun _ => true)) + 1 <
        Cfg.potential w.length (⟨some none, p, bl⟩ : Cfg (ComplState Q) ι) + 1
      omega
  | some (some (q, k)), hc =>
    obtain ⟨t, hrun, hprev, hkt, hwin⟩ :
        ∃ t, D.run w t = some ⟨q, p, bl⟩ ∧
          (∀ t' < t, ∀ c', D.run w t' = some c' → ¬ D.toNPBFA.Final w c') ∧
          k.val ≤ t ∧ ∀ j ≤ k.val, ∃ qj, D.run w (t - j) = some ⟨qj, p, bl⟩ := hc
    by_cases hfin : D.toNPBFA.Final w ⟨q, p, bl⟩
    · exact Or.inl ⟨q, k, rfl, hfin⟩
    refine Or.inr (Or.inr ?_)
    have hcond : ¬(q ∈ D.accept ∧ w[p]? = none ∧ ∀ i, decide (w.length ≤ bl i) = true) :=
      fun h => hfin ⟨h.1, List.getElem?_eq_none_iff.mp h.2.1, fun i => of_decide_eq_true (h.2.2 i)⟩
    have hnf : ∀ s ≤ t, ∀ c', D.run w s = some c' → ¬ D.toNPBFA.Final w c' := by
      intro s hs c' hc'
      rcases Nat.lt_or_eq_of_le hs with hlt | rfl
      · exact hprev s hlt c' hc'
      · rw [hrun] at hc'
        rw [← Option.some.inj hc']
        exact hfin
    have hΦ : Cfg.potential w.length (⟨some (some (q, k)), p, bl⟩ : Cfg (ComplState Q) ι) ≤
        Cfg.potential w.length (⟨some (some (q, k)), p, bl⟩ : Cfg (ComplState Q) ι) *
          (Fintype.card Q + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    have hrun1 : D.run w (t + 1) = D.next w ⟨q, p, bl⟩ := by
      show (D.run w t).bind (D.next w) = _
      rw [hrun, Option.bind_some]
    cases hD : D.step q w[p]? (fun i => decide (w.length ≤ bl i)) with
    | none =>
      have hstep : D.compl.step (some (some (q, k))) w[p]? (fun i => decide (w.length ≤ bl i)) =
          some (some none, false, fun _ => false) := by
        simp only [compl]
        rw [ite_eq_right hcond, hD]
      refine ⟨_, D.compl.step_of_eq (c := ⟨some (some (q, k)), p, bl⟩) hstep, ?_, ?_⟩
      · show ¬ D.toNPBFA.Accepts w
        rw [D.accepts_iff_run]
        rintro ⟨s, c', hs, hf⟩
        rcases Nat.lt_or_ge t s with hlt | hle
        · have hnone : D.run w (t + 1) = none := by
            rw [hrun1]
            show Option.map _ (D.step q w[p]? (fun i => decide (w.length ≤ bl i))) = none
            rw [hD]
            rfl
          have := D.run_none_add hnone (s - (t + 1))
          rw [show t + 1 + (s - (t + 1)) = s by omega, hs] at this
          exact absurd this (by simp)
        · exact hnf s hle c' hs hf
      · have hpot : Cfg.potential w.length ((⟨some (some (q, k)), p, bl⟩ :
            Cfg (ComplState Q) ι).move w.length (some none, false, fun _ => false)) =
            Cfg.potential w.length (⟨some (some (q, k)), p, bl⟩ : Cfg (ComplState Q) ι) := by
          simp [Cfg.potential, Cfg.move, advance_false]
        show Cfg.potential w.length ((⟨some (some (q, k)), p, bl⟩ :
            Cfg (ComplState Q) ι).move w.length (some none, false, fun _ => false)) + 1 <
          Cfg.potential w.length (⟨some (some (q, k)), p, bl⟩ : Cfg (ComplState Q) ι) *
            (Fintype.card Q + 1) + (Fintype.card Q - k.val) + 2
        rw [hpot]
        omega
    | some x =>
      obtain ⟨x1, xd, xm⟩ := x
      have hnext : D.run w (t + 1) = some ((⟨q, p, bl⟩ : Cfg Q ι).move w.length (x1, xd, xm)) := by
        rw [hrun1]
        show Option.map _ (D.step q w[p]? (fun i => decide (w.length ≤ bl i))) = _
        rw [hD]
        rfl
      by_cases heff : (xd = true ∧ w[p]? ≠ none) ∨
          ∃ i, xm i = true ∧ decide (w.length ≤ bl i) = false
      · -- effective movement: reset the stall counter
        have hstep : D.compl.step (some (some (q, k))) w[p]?
            (fun i => decide (w.length ≤ bl i)) =
            some (some (some (x1, ⟨0, Fintype.card_pos_iff.mpr ⟨D.start⟩⟩)), xd, xm) := by
          simp only [compl]
          rw [ite_eq_right hcond, hD]
          exact ite_eq_left heff
        refine ⟨_, D.compl.step_of_eq (c := ⟨some (some (q, k)), p, bl⟩) hstep, ?_, ?_⟩
        · refine ⟨t + 1, hnext, fun t' ht' c' hc' => hnf t' (by omega) c' hc', Nat.zero_le _, ?_⟩
          intro j hj
          have hj0 : j = 0 := Nat.le_zero.mp hj
          subst hj0
          exact ⟨x1, hnext⟩
        · have hlt := Cfg.potential_move_lt w.length
            (⟨some (some (q, k)), p, bl⟩ : Cfg (ComplState Q) ι)
            (some (some (x1, ⟨0, Fintype.card_pos_iff.mpr ⟨D.start⟩⟩)), xd, xm) (by
              rcases heff with ⟨h1, h2⟩ | ⟨i, h1, h2⟩
              · refine Or.inl ⟨h1, ?_⟩
                by_contra hp
                exact h2 (List.getElem?_eq_none_iff.mpr (Nat.le_of_not_lt hp))
              · exact Or.inr ⟨i, h1, Nat.lt_of_not_le (of_decide_eq_false h2)⟩)
          have hmul := Nat.mul_le_mul_right (Fintype.card Q + 1) (Nat.succ_le_of_lt hlt)
          rw [Nat.succ_mul] at hmul
          show Cfg.potential w.length ((⟨some (some (q, k)), p, bl⟩ :
              Cfg (ComplState Q) ι).move w.length
              (some (some (x1, ⟨0, Fintype.card_pos_iff.mpr ⟨D.start⟩⟩)), xd, xm)) *
              (Fintype.card Q + 1) + (Fintype.card Q - 0) + 2 <
            Cfg.potential w.length (⟨some (some (q, k)), p, bl⟩ : Cfg (ComplState Q) ι) *
              (Fintype.card Q + 1) + (Fintype.card Q - k.val) + 2
          omega
      · -- no effective movement: all head positions are unchanged
        have hpd : advance w.length p xd = p := by
          by_cases hp : p < w.length
          · have hxd : xd = false := by
              cases xd with
              | false => rfl
              | true =>
                exact absurd (Or.inl ⟨rfl, fun h =>
                  absurd (List.getElem?_eq_none_iff.mp h) (Nat.not_le.mpr hp)⟩) heff
            rw [hxd, advance_false]
          · exact advance_of_le (Nat.le_of_not_lt hp) _
        have hbd : ∀ i, advance w.length (bl i) (xm i) = bl i := by
          intro i
          by_cases hi : bl i < w.length
          · have hxm : xm i = false := by
              cases hm : xm i with
              | false => rfl
              | true =>
                exact absurd (Or.inr ⟨i, hm, decide_eq_false (Nat.not_le.mpr hi)⟩) heff
            rw [hxm, advance_false]
          · exact advance_of_le (Nat.le_of_not_lt hi) _
        have hmove : ∀ r : ComplState Q, (⟨some (some (q, k)), p, bl⟩ :
            Cfg (ComplState Q) ι).move w.length (r, xd, xm) = ⟨r, p, bl⟩ :=
          fun r => Cfg.ext rfl hpd (funext hbd)
        have hnext' : D.run w (t + 1) = some ⟨x1, p, bl⟩ := by
          rw [hnext]
          exact congrArg some (Cfg.ext rfl hpd (funext hbd))
        by_cases hk : k.val + 1 < Fintype.card Q
        · have hstep : D.compl.step (some (some (q, k))) w[p]?
              (fun i => decide (w.length ≤ bl i)) =
              some (some (some (x1, ⟨k.val + 1, hk⟩)), xd, xm) := by
            simp only [compl]
            rw [ite_eq_right hcond, hD]
            show (if _ then _ else if h : k.val + 1 < Fintype.card Q then _ else _) = _
            rw [ite_eq_right heff, dite_eq_left hk]
          refine ⟨_, D.compl.step_of_eq (c := ⟨some (some (q, k)), p, bl⟩) hstep, ?_, ?_⟩
          · rw [hmove]
            refine ⟨t + 1, hnext', fun t' ht' c' hc' => hnf t' (by omega) c' hc',
              Nat.succ_le_succ hkt, ?_⟩
            intro j hj
            rcases Nat.eq_zero_or_pos j with rfl | hjpos
            · exact ⟨x1, hnext'⟩
            · obtain ⟨qj, hqj⟩ := hwin (j - 1) (by
                have : j ≤ k.val + 1 := hj
                omega)
              refine ⟨qj, ?_⟩
              rw [show t + 1 - j = t - (j - 1) by omega]
              exact hqj
          · rw [hmove]
            show Cfg.potential w.length (⟨some (some (x1, ⟨k.val + 1, hk⟩)), p, bl⟩ :
                Cfg (ComplState Q) ι) * (Fintype.card Q + 1) +
                (Fintype.card Q - (k.val + 1)) + 2 <
              Cfg.potential w.length (⟨some (some (q, k)), p, bl⟩ : Cfg (ComplState Q) ι) *
                (Fintype.card Q + 1) + (Fintype.card Q - k.val) + 2
            have : Cfg.potential w.length (⟨some (some (x1, ⟨k.val + 1, hk⟩)), p, bl⟩ :
                Cfg (ComplState Q) ι) =
                Cfg.potential w.length (⟨some (some (q, k)), p, bl⟩ : Cfg (ComplState Q) ι) := rfl
            rw [this]
            omega
        · -- `|Q|` consecutive stalled steps: `D` loops forever without accepting
          have hstep : D.compl.step (some (some (q, k))) w[p]?
              (fun i => decide (w.length ≤ bl i)) =
              some (some none, false, fun _ => false) := by
            simp only [compl]
            rw [ite_eq_right hcond, hD]
            show (if _ then _ else if h : k.val + 1 < Fintype.card Q then _ else _) = _
            rw [ite_eq_right heff, dite_eq_right hk]
          refine ⟨_, D.compl.step_of_eq (c := ⟨some (some (q, k)), p, bl⟩) hstep, ?_, ?_⟩
          · show ¬ D.toNPBFA.Accepts w
            have hall : ∀ j, j ≤ k.val + 1 → ∃ qj, D.run w (t + 1 - j) = some ⟨qj, p, bl⟩ := by
              intro j hj
              rcases Nat.eq_zero_or_pos j with rfl | hjpos
              · exact ⟨x1, hnext'⟩
              · obtain ⟨qj, hqj⟩ := hwin (j - 1) (by omega)
                refine ⟨qj, ?_⟩
                rw [show t + 1 - j = t - (j - 1) by omega]
                exact hqj
            choose g hg using hall
            have hkQ : k.val + 1 = Fintype.card Q := by
              have := k.isLt
              omega
            obtain ⟨j₁, j₂, hne, hgeq⟩ := Fintype.exists_ne_map_eq_of_card_lt
              (fun j : Fin (Fintype.card Q + 1) => g j.val (by have := j.isLt; omega))
              (by simp)
            have hrep : ∀ a b : Fin (Fintype.card Q + 1), a.val < b.val →
                g a.val (by have := a.isLt; omega) = g b.val (by have := b.isLt; omega) →
                ¬ D.toNPBFA.Accepts w := by
              intro a b hab hgab
              have ha := hg a.val (by have := a.isLt; omega)
              have hb := hg b.val (by have := b.isLt; omega)
              rw [hgab] at ha
              have hper := D.run_periodic (a := t + 1 - b.val) (b := t + 1 - a.val)
                (by have := b.isLt; omega) (hb.trans ha.symm)
              rw [D.accepts_iff_run]
              rintro ⟨s, c', hs, hf⟩
              rcases Nat.lt_or_ge s (t + 1 - b.val) with hlt | hge
              · exact hnf s (by omega) c' hs hf
              · obtain ⟨s', -, hs2, hs3⟩ := hper s hge
                exact hnf s' (by omega) c' (hs3 ▸ hs) hf
            rcases Nat.lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
            · exact hrep j₁ j₂ hlt hgeq
            · exact hrep j₂ j₁ hgt hgeq.symm
          · have hpot : Cfg.potential w.length ((⟨some (some (q, k)), p, bl⟩ :
                Cfg (ComplState Q) ι).move w.length (some none, false, fun _ => false)) =
                Cfg.potential w.length (⟨some (some (q, k)), p, bl⟩ : Cfg (ComplState Q) ι) := by
              simp [Cfg.potential, Cfg.move, advance_false]
            show Cfg.potential w.length ((⟨some (some (q, k)), p, bl⟩ :
                Cfg (ComplState Q) ι).move w.length (some none, false, fun _ => false)) + 1 <
              Cfg.potential w.length (⟨some (some (q, k)), p, bl⟩ : Cfg (ComplState Q) ι) *
                (Fintype.card Q + 1) + (Fintype.card Q - k.val) + 2
            rw [hpot]
            omega

/-- The initial configuration of the complement automaton satisfies the invariant. -/
theorem complInv_init [Fintype Q] [Fintype ι] (D : DPBFA Q ι α) (w : List α) :
    D.ComplInv w D.compl.toNPBFA.init :=
  ⟨0, rfl, fun _ h => absurd h (Nat.not_lt_zero _), Nat.le_refl _, fun j hj => by
    have hj0 : j = 0 := Nat.le_zero.mp hj
    subst hj0
    exact ⟨D.start, rfl⟩⟩

/-- **Complementation theorem.** The complement automaton accepts exactly the words rejected by
`D`; in particular it halts-and-decides on every input. -/
theorem compl_language [Fintype Q] [Fintype ι] (D : DPBFA Q ι α) :
    D.compl.toNPBFA.language = D.toNPBFA.languageᶜ := by
  ext w
  constructor
  · intro hacc hD
    refine NPBFA.Accepts.of_invariant (P := False) (D.ComplInv w) (D.complInv_init w) ?_ ?_ hacc
    · intro c c' hc hs
      rcases D.compl_spec w c hc with ⟨q, k, hst, hfin⟩ | hf | ⟨c'', hs'', hc'', -⟩
      · -- `D` is accepting, so the complement automaton has no step
        exfalso
        obtain ⟨st, p, bl⟩ := c
        obtain ⟨x, hx, -⟩ := D.compl.step_iff.mp hs
        have hst' : st = some (some (q, k)) := hst
        subst hst'
        have hcond : q ∈ D.accept ∧ w[p]? = none ∧ ∀ i, decide (w.length ≤ bl i) = true :=
          ⟨hfin.1, List.getElem?_eq_none_iff.mpr hfin.2.1, fun i => decide_eq_true (hfin.2.2 i)⟩
        have hnone : D.compl.step (some (some (q, k))) w[p]?
            (fun i => decide (w.length ≤ bl i)) = none := by
          simp only [compl]
          exact ite_eq_left hcond
        have hx' : D.compl.step (some (some (q, k))) w[p]?
            (fun i => decide (w.length ≤ bl i)) = some x := hx
        rw [hnone] at hx'
        exact absurd hx' (by simp)
      · exfalso
        obtain ⟨st, p, bl⟩ := c
        obtain ⟨x, hx, -⟩ := D.compl.step_iff.mp hs
        have hst : st = none := hf.1
        subst hst
        exact absurd hx (by simp [compl])
      · rw [D.compl.isDet.step_unique hs hs'']
        exact hc''
    · intro c hc hf
      obtain ⟨st, p, bl⟩ := c
      have hst : st = none := hf.1
      subst hst
      have hc' : ¬ D.toNPBFA.Accepts w ∧ w.length ≤ p ∧ ∀ i, w.length ≤ bl i := hc
      exact hc'.1 hD
  · intro hD
    refine NPBFA.accepts_of_progress _ w (D.ComplInv w) (complMeasure w) (D.complInv_init w) ?_
    intro c hc
    rcases D.compl_spec w c hc with ⟨q, k, hst, hfin⟩ | hf | hstep
    · exfalso
      obtain ⟨st, p, bl⟩ := c
      have hst' : st = some (some (q, k)) := hst
      subst hst'
      obtain ⟨t, hrun, -⟩ :
          ∃ t, D.run w t = some ⟨q, p, bl⟩ ∧
            (∀ t' < t, ∀ c', D.run w t' = some c' → ¬ D.toNPBFA.Final w c') ∧
            k.val ≤ t ∧ ∀ j ≤ k.val, ∃ qj, D.run w (t - j) = some ⟨qj, p, bl⟩ := hc
      exact hD (D.accepts_iff_run.mpr ⟨t, _, hrun, hfin⟩)
    · exact Or.inl hf
    · exact Or.inr hstep

end DPBFA

/-- **Complement closure (Theorem 4 of the paper, per head count).** `L(k-DPBFA)` is closed
under complementation. -/
theorem InDPBFA.compl {α : Type} {b : ℕ} {L : Language α} (h : InDPBFA b L) : InDPBFA b Lᶜ := by
  obtain ⟨Q, ι, _, _, M, rfl, hdet, rfl⟩ := h
  obtain ⟨D, rfl⟩ := M.exists_dpbfa_of_isDet hdet
  exact ⟨DPBFA.ComplState Q, ι, inferInstance, inferInstance, D.compl.toNPBFA, rfl,
    D.compl.isDet, D.compl_language⟩

/-- **Union closure (deterministic)** by De Morgan's laws. -/
theorem InDPBFA.union {α : Type} {b₁ b₂ : ℕ} {L₁ L₂ : Language α} (h₁ : InDPBFA b₁ L₁)
    (h₂ : InDPBFA b₂ L₂) : InDPBFA (b₁ + b₂) (L₁ ⊔ L₂) := by
  have h := (h₁.compl.inter h₂.compl).compl
  rwa [compl_inf, compl_compl, compl_compl] at h

/-! ## Section 8: Nondeterministic Union -/

namespace NPBFA

variable {Q₁ Q₂ ι α : Type}

/-- Union automaton: a fresh start state nondeterministically imitates the first step of either
automaton. -/
def union (M₁ : NPBFA Q₁ ι α) (M₂ : NPBFA Q₂ ι α) : NPBFA (Option (Q₁ ⊕ Q₂)) ι α where
  start := none
  accept := {r | match r with
    | none => M₁.start ∈ M₁.accept ∨ M₂.start ∈ M₂.accept
    | some (Sum.inl q) => q ∈ M₁.accept
    | some (Sum.inr q) => q ∈ M₂.accept}
  step := fun r s f =>
    match r with
    | none => {x | (∃ y ∈ M₁.step M₁.start s f, x = (some (Sum.inl y.1), y.2)) ∨
        ∃ y ∈ M₂.step M₂.start s f, x = (some (Sum.inr y.1), y.2)}
    | some (Sum.inl q) => {x | ∃ y ∈ M₁.step q s f, x = (some (Sum.inl y.1), y.2)}
    | some (Sum.inr q) => {x | ∃ y ∈ M₂.step q s f, x = (some (Sum.inr y.1), y.2)}

/-- Invariant of the union automaton: every reachable configuration is either initial or a
reachable configuration of one of the two automata. -/
def UnionInv (M₁ : NPBFA Q₁ ι α) (M₂ : NPBFA Q₂ ι α) (w : List α)
    (c : Cfg (Option (Q₁ ⊕ Q₂)) ι) : Prop :=
  match c.state with
  | none => c.read = 0 ∧ c.blind = fun _ => 0
  | some (Sum.inl q) => M₁.Reaches w M₁.init ⟨q, c.read, c.blind⟩
  | some (Sum.inr q) => M₂.Reaches w M₂.init ⟨q, c.read, c.blind⟩

/-- The union automaton accepts exactly the union of the two languages. -/
theorem union_language (M₁ : NPBFA Q₁ ι α) (M₂ : NPBFA Q₂ ι α) :
    (M₁.union M₂).language = M₁.language ⊔ M₂.language := by
  ext w
  constructor
  · intro hacc
    have h0 : UnionInv M₁ M₂ w (M₁.union M₂).init := ⟨rfl, rfl⟩
    refine Accepts.of_invariant (UnionInv M₁ M₂ w) h0 ?_ ?_ hacc
    · rintro ⟨st, p, bl⟩ c' hc ⟨x, hx, rfl⟩
      match st, hc, hx with
      | none, hc, hx =>
        have hc' : p = 0 ∧ bl = fun _ => 0 := hc
        obtain ⟨rfl, rfl⟩ := hc'
        rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
        · exact Relation.ReflTransGen.single ⟨y, hy, rfl⟩
        · exact Relation.ReflTransGen.single ⟨y, hy, rfl⟩
      | some (Sum.inl q), hc, hx =>
        obtain ⟨y, hy, rfl⟩ := hx
        exact Relation.ReflTransGen.tail hc ⟨y, hy, rfl⟩
      | some (Sum.inr q), hc, hx =>
        obtain ⟨y, hy, rfl⟩ := hx
        exact Relation.ReflTransGen.tail hc ⟨y, hy, rfl⟩
    · rintro ⟨st, p, bl⟩ hc hf
      match st, hc, hf with
      | none, hc, hf =>
        have hc' : p = 0 ∧ bl = fun _ => 0 := hc
        obtain ⟨rfl, rfl⟩ := hc'
        rcases hf.1 with h | h
        · exact Or.inl ⟨M₁.init, .refl, h, hf.2.1, hf.2.2⟩
        · exact Or.inr ⟨M₂.init, .refl, h, hf.2.1, hf.2.2⟩
      | some (Sum.inl q), hc, hf => exact Or.inl ⟨_, hc, hf.1, hf.2.1, hf.2.2⟩
      | some (Sum.inr q), hc, hf => exact Or.inr ⟨_, hc, hf.1, hf.2.1, hf.2.2⟩
  · have lift₁ : ∀ d : Cfg Q₁ ι, M₁.Reaches w M₁.init d → ∀ c, M₁.Step w d c →
        (M₁.union M₂).Reaches w (M₁.union M₂).init ⟨some (Sum.inl c.state), c.read, c.blind⟩ := by
      intro d hd
      induction hd with
      | refl =>
        rintro c ⟨y, hy, rfl⟩
        exact Relation.ReflTransGen.single ⟨(some (Sum.inl y.1), y.2), Or.inl ⟨y, hy, rfl⟩, rfl⟩
      | @tail d' d _ hs ih =>
        rintro c ⟨y, hy, rfl⟩
        exact Relation.ReflTransGen.tail (ih d hs) ⟨(some (Sum.inl y.1), y.2), ⟨y, hy, rfl⟩, rfl⟩
    have lift₂ : ∀ d : Cfg Q₂ ι, M₂.Reaches w M₂.init d → ∀ c, M₂.Step w d c →
        (M₁.union M₂).Reaches w (M₁.union M₂).init ⟨some (Sum.inr c.state), c.read, c.blind⟩ := by
      intro d hd
      induction hd with
      | refl =>
        rintro c ⟨y, hy, rfl⟩
        exact Relation.ReflTransGen.single ⟨(some (Sum.inr y.1), y.2), Or.inr ⟨y, hy, rfl⟩, rfl⟩
      | @tail d' d _ hs ih =>
        rintro c ⟨y, hy, rfl⟩
        exact Relation.ReflTransGen.tail (ih d hs) ⟨(some (Sum.inr y.1), y.2), ⟨y, hy, rfl⟩, rfl⟩
    rintro (⟨c, hr, hf⟩ | ⟨c, hr, hf⟩)
    · rcases Relation.ReflTransGen.cases_tail hr with rfl | ⟨d, hd, hs⟩
      · exact ⟨(M₁.union M₂).init, .refl, Or.inl hf.1, hf.2.1, hf.2.2⟩
      · exact ⟨_, lift₁ d hd c hs, hf.1, hf.2.1, hf.2.2⟩
    · rcases Relation.ReflTransGen.cases_tail hr with rfl | ⟨d, hd, hs⟩
      · exact ⟨(M₁.union M₂).init, .refl, Or.inr hf.1, hf.2.1, hf.2.2⟩
      · exact ⟨_, lift₂ d hd c hs, hf.1, hf.2.1, hf.2.2⟩

end NPBFA

/-- **Union closure (nondeterministic).** Languages of automata with `b₁` and `b₂` blind heads
unite to a language of an automaton with `b₁ + b₂` blind heads. -/
theorem InNPBFA.union {α : Type} {b₁ b₂ : ℕ} {L₁ L₂ : Language α} (h₁ : InNPBFA b₁ L₁)
    (h₂ : InNPBFA b₂ L₂) : InNPBFA (b₁ + b₂) (L₁ ⊔ L₂) := by
  obtain ⟨Q₁, ι₁, _, _, M₁, rfl, rfl⟩ := h₁
  obtain ⟨Q₂, ι₂, _, _, M₂, rfl, rfl⟩ := h₂
  have e₁ : (M₁.prod (acceptAll ι₂ α).toNPBFA).language = M₁.language := by
    rw [NPBFA.prod_language, acceptAll_language, inf_top_eq]
  have e₂ : ((acceptAll ι₁ α).toNPBFA.prod M₂).language = M₂.language := by
    rw [NPBFA.prod_language, acceptAll_language, top_inf_eq]
  refine ⟨_, ι₁ ⊕ ι₂, inferInstance, inferInstance,
    (M₁.prod (acceptAll ι₂ α).toNPBFA).union ((acceptAll ι₁ α).toNPBFA.prod M₂),
    Fintype.card_sum, ?_⟩
  rw [NPBFA.union_language, e₁, e₂]

/-! ## Section 9: Exponential-versus-Polynomial Counting -/

/-- Exponentials beat polynomials: for all `q`, `c`, `b` there is an `m` with
`q (c (m + 1))^b < 2^m`. This supplies the "choose `m` large enough" steps of the counting
arguments (inequalities (3), (5) and (6) of the paper). -/
theorem exists_mul_pow_lt_two_pow (q c b : ℕ) : ∃ m, q * (c * (m + 1)) ^ b < 2 ^ m := by
  have hlin : ∀ a : ℕ, a * (2 * a + 1) ≤ 2 ^ (2 * a) := by
    intro a
    have h1 : a + 1 ≤ 2 ^ a := Nat.lt_two_pow_self
    have h2 : 2 * a ≤ 2 ^ a := by
      cases a with
      | zero => simp
      | succ a' =>
        have h3 : a' < 2 ^ a' := Nat.lt_two_pow_self
        rw [pow_succ]
        omega
    have h4 : 2 ^ (2 * a) = 2 ^ a * 2 ^ a := by rw [two_mul, pow_add]
    rw [h4]
    calc a * (2 * a + 1) ≤ (2 * a) * (a + 1) := by nlinarith
      _ ≤ 2 ^ a * 2 ^ a := Nat.mul_le_mul h2 h1
  let A := q * c ^ b
  let a := b + A + 1
  let s := 2 * a
  have hs : A + s * b + 1 ≤ 2 ^ s := by
    have h := hlin a
    have h5 : A + s * b + 1 ≤ a * (2 * a + 1) := by
      show A + 2 * (b + A + 1) * b + 1 ≤ (b + A + 1) * (2 * (b + A + 1) + 1)
      nlinarith [Nat.zero_le (A * A), Nat.zero_le (A * b), Nat.zero_le (b * b)]
    exact h5.trans h
  refine ⟨2 ^ s - 1, ?_⟩
  have hm : 2 ^ s - 1 + 1 = 2 ^ s := Nat.sub_add_cancel Nat.one_le_two_pow
  rw [hm, Nat.mul_pow, ← pow_mul, ← Nat.mul_assoc]
  have hA : A < 2 ^ A := Nat.lt_two_pow_self
  calc q * c ^ b * 2 ^ (s * b) < 2 ^ A * 2 ^ (s * b) :=
        Nat.mul_lt_mul_of_pos_right hA (Nat.pos_of_ne_zero (by positivity))
    _ = 2 ^ (A + s * b) := (pow_add 2 A (s * b)).symm
    _ ≤ 2 ^ (2 ^ s - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)

end PNP.Duris12PartiallyBlindModelCore
