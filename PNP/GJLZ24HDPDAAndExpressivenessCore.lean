/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import PNP.CS63DyckAndCFGCore
import PNP.Ogden68ParseTreeBranchCore
import PNP.Ogden68OgdensLemmaCore
import PNP.RS59FiniteAutomataCore

/-!
# History-Deterministic Pushdown Automata and the Expressiveness Hierarchy (GJLZ24)

This module formalizes Sections 2, 3.1, and 4.1 of Shibashis Guha, Ismaël Jecker, Karoliina
Lehtinen, and Martin Zimmermann, *"A Bit of Nondeterminism Makes Pushdown Automata Expressive and
Succinct"* (*Logical Methods in Computer Science*, Vol. 20, Issue 1, Art. 3, pp. 3:1–3:39, 2024,
`https://doi.org/10.46298/lmcs-20(1:3)2024`; preliminary version in *MFCS 2021*, LIPIcs Vol. 202,
Art. 53, `https://doi.org/10.4230/LIPIcs.MFCS.2021.53`; `https://arxiv.org/abs/2105.02611`):

1. **Pushdown Automata, Determinism, and History-Determinism (Sections 2 & 3.1):**
   - Concrete stack-update model (`StackOp`, `PDATransition`, `PDA`) with implicit protected
     bottom-of-stack marker (`none` in `Option Γ`) and stack-update length at most `2`.
   - Determinism (`PDA.IsDeterministic`), no-trailing-`ε` runs (`NoTrailingEps`), nondeterminism
     resolvers (`Resolver`, `IsResolver`), history-determinism (`PDA.IsHD`), and prefix coherence
     of resolver-induced runs (`followsResolver_prefix`).
   - Stack-splicing lemmas (`isRunFrom_stack_lift`, `isRunFrom_step_splice`) underlying both
     `ε`-loop elimination and the step-splicing lower bound (Remark 5.7).
2. **`Lemma 3.1` (`DCFL ⊆ HD-CFL ⊆ CFL`):**
   - Constructive DPDA-to-HD-PDA conversion (`dpdaToHDPDA`) with a fresh initial state for
     `ε ∈ L(P)` and early dummy-letter firing on accepting states so non-reading final states and
     `ε`-loops on non-accepting prefixes are handled without trailing `ε`-transitions.
3. **Self-Contained `ε`-Loop-Safe DPDA Complementation (`3(|Q| + 2)` states):**
   - Classifies diverging modes `(q, X) ∈ Q × Γ_⊥` via the minimum-stack-height lemma, redirects
     them to two sink states (`q_loop_acc`, `q_loop_rej`), completes reading modes, and applies
     3-flag complementation (`dpdaComplement`, yielding `3 * (|Q| + 2)` states and unchanged `Γ`).
4. **Empty-Stack PDA-to-CFG (`Q ∪ {f}`) and CFG-to-PDA Equivalence:**
   - Explicit PDA-to-`OgdenCFG` construction (`pdaToOgdenCFG`) quantifying intermediate states over
     `Q ∪ {f}` with RHS length at most `3`, plus full language-class equivalence between
     `IsPDA_CFL`, `Ogden68.IsCFL`, and `CS63DyckAndCFGCore.IsCFL`.
5. **Expressiveness Hierarchy `DCFL ⊊ HD-CFL ⊊ CFL` (`Theorem 4.1`, `Lemmas 4.2–4.4`):**
   - `Lemma 4.2`: `B₂ = {a^i $ a^j $ b^k $ | k ≤ max(i, j)} ∈ HD-CFL` via an explicit 5-state HD-PDA.
   - `Lemma 4.3`: `B₂ᶜ ∉ CFL` via regular intersection and Bar-Hillel pumping, hence `B₂ ∉ DCFL`.
   - `Lemma 4.4`: `{a^n b^n | n ≥ 0} ∪ {a^n b^{2n} | n ≥ 0} ∉ HD-CFL` via final-state copy
     reduction to `{a^n b^n c^n | n ≥ 0}` and Bar-Hillel pumping.
-/

set_option autoImplicit false

namespace PNP.GJLZ24

open PNP.Ogden68
open PNP.CS63DyckAndCFGCore
open PNP.RS59FiniteAutomataCore

/-! ## Section 1: Pushdown Automata, Determinism, and History-Determinism -/

/-- Atomic stack update allowed by a pushdown transition (Section 2.1): the bottom marker `⊥`
(`none`) can never be deleted or written above itself, and a non-bottom symbol `X` (`some X`)
is replaced by `0`, `1`, or `2` symbols in `Γ`. -/
inductive StackOp (Γ : Type) where
  -- Leave the empty stack `⊥` unchanged (`⊥ ↦ ⊥`).
  | keepBot : StackOp Γ
  -- Push a single symbol `Z` onto the empty stack `⊥` (`⊥ ↦ ⊥Z`).
  | pushBot (Z : Γ) : StackOp Γ
  -- Pop the top stack symbol `X ∈ Γ` (`X ↦ ε`).
  | pop : StackOp Γ
  -- Replace the top stack symbol `X ∈ Γ` with `Y ∈ Γ` (`X ↦ Y`).
  | rep (Y : Γ) : StackOp Γ
  -- Replace the top stack symbol `X ∈ Γ` with `Y` below and `Z` on top (`X ↦ YZ`).
  | push (Z Y : Γ) : StackOp Γ
deriving DecidableEq, Repr

/-- Equivalence of `StackOp Γ` with a finite sum type, supplying `Fintype (StackOp Γ)`. -/
def StackOp.equivSum (Γ : Type) :
    StackOp Γ ≃ Unit ⊕ Γ ⊕ Unit ⊕ Γ ⊕ (Γ × Γ) where
  toFun
    | .keepBot => Sum.inl ()
    | .pushBot Z => Sum.inr (Sum.inl Z)
    | .pop => Sum.inr (Sum.inr (Sum.inl ()))
    | .rep Y => Sum.inr (Sum.inr (Sum.inr (Sum.inl Y)))
    | .push Z Y => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Z, Y))))
  invFun
    | Sum.inl () => .keepBot
    | Sum.inr (Sum.inl Z) => .pushBot Z
    | Sum.inr (Sum.inr (Sum.inl ())) => .pop
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl Y))) => .rep Y
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Z, Y)))) => .push Z Y
  left_inv op := by cases op <;> rfl
  right_inv x := by
    rcases x with ⟨⟩ | Z | ⟨⟩ | Y | ⟨Z, Y⟩ <;> rfl

instance StackOp.instFintype {Γ : Type} [Fintype Γ] : Fintype (StackOp Γ) :=
  Fintype.ofEquiv _ (StackOp.equivSum Γ).symm

/-- Compatibility predicate ensuring bottom-marker operations are paired with `none` (`⊥`) and
non-bottom operations are paired with `some X` (`X ∈ Γ`). -/
def StackOp.compat {Γ : Type} : Option Γ → StackOp Γ → Prop
  | none, .keepBot => True
  | none, .pushBot _ => True
  | some _, .pop => True
  | some _, .rep _ => True
  | some _, .push _ _ => True
  | _, _ => False

instance StackOp.decidableCompat {Γ : Type} (top : Option Γ) (op : StackOp Γ) :
    Decidable (StackOp.compat top op) := by
  cases top <;> cases op <;> unfold StackOp.compat <;> infer_instance

/-- Symbols pushed onto `stack.tail` (with head as new stack top) when applying `op`. -/
def StackOp.toPush {Γ : Type} : StackOp Γ → List Γ
  | .keepBot => []
  | .pushBot Z => [Z]
  | .pop => []
  | .rep Y => [Y]
  | .push Z Y => [Z, Y]

/-- No-op stack update leaving `top` unchanged (`⊥ ↦ ⊥`, `X ↦ X`). -/
def StackOp.stay {Γ : Type} : Option Γ → StackOp Γ
  | none => .keepBot
  | some X => .rep X

/-- Push symbol `Y` on top of `top` (`⊥ ↦ ⊥Y`, `X ↦ XY`). -/
def StackOp.pushOn {Γ : Type} (top : Option Γ) (Y : Γ) : StackOp Γ :=
  match top with
  | none => .pushBot Y
  | some X => .push Y X

/-- Pop `top` if non-bottom, leaving `⊥` unchanged (`⊥ ↦ ⊥`, `X ↦ ε`). -/
def StackOp.popTop {Γ : Type} : Option Γ → StackOp Γ
  | none => .keepBot
  | some _ => .pop

/-- `StackOp.stay` is always compatible with its `top` symbol. -/
@[simp] theorem StackOp.compat_stay {Γ : Type} (top : Option Γ) :
    StackOp.compat top (StackOp.stay top) := by
  cases top <;> trivial

/-- `StackOp.pushOn` is always compatible with its `top` symbol. -/
@[simp] theorem StackOp.compat_pushOn {Γ : Type} (top : Option Γ) (Y : Γ) :
    StackOp.compat top (StackOp.pushOn top Y) := by
  cases top <;> trivial

/-- `StackOp.popTop` is always compatible with its `top` symbol. -/
@[simp] theorem StackOp.compat_popTop {Γ : Type} (top : Option Γ) :
    StackOp.compat top (StackOp.popTop top) := by
  cases top <;> trivial

/-- Applying `StackOp.stay s.head?` leaves any stack `s` unchanged. -/
@[simp] theorem StackOp.toPush_stay_append_tail {Γ : Type} (s : List Γ) :
    (StackOp.stay s.head?).toPush ++ s.tail = s := by
  cases s <;> rfl

/-- Applying `StackOp.pushOn s.head? Y` pushes `Y` onto `s`. -/
@[simp] theorem StackOp.toPush_pushOn_append_tail {Γ : Type} (s : List Γ) (Y : Γ) :
    (StackOp.pushOn s.head? Y).toPush ++ s.tail = Y :: s := by
  cases s <;> rfl

/-- Applying `StackOp.popTop s.head?` removes the head of `s` (leaving `[]` unchanged). -/
@[simp] theorem StackOp.toPush_popTop_append_tail {Γ : Type} (s : List Γ) :
    (StackOp.popTop s.head?).toPush ++ s.tail = s.tail := by
  cases s <;> rfl

/-- A single transition `(src, top, lbl, dst, op)` of a pushdown automaton. -/
structure PDATransition (Q α Γ : Type) where
  -- Source control state.
  src : Q
  -- Top stack symbol matched (`none` for `⊥`, `some X` for `X ∈ Γ`).
  top : Option Γ
  -- Input label (`none` for `ε`, `some a` for `a ∈ Σ`).
  lbl : Option α
  -- Target control state.
  dst : Q
  -- Stack update performed.
  op : StackOp Γ
deriving DecidableEq, Repr

/-- Equivalence of `PDATransition Q Σ Γ` with a 5-tuple, supplying `Fintype`. -/
def PDATransition.equivProd (Q α Γ : Type) :
    PDATransition Q α Γ ≃ Q × Option Γ × Option α × Q × StackOp Γ where
  toFun τ := (τ.src, τ.top, τ.lbl, τ.dst, τ.op)
  invFun x := ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1, x.2.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance PDATransition.instFintype {Q α Γ : Type} [Fintype Q] [Fintype α] [Fintype Γ] :
    Fintype (PDATransition Q α Γ) :=
  Fintype.ofEquiv _ (PDATransition.equivProd Q α Γ).symm

/-- A configuration `(q, s)` of a PDA, where `s : List Γ` stores stack symbols above `⊥`
with the topmost symbol at the head of `s`. -/
abbrev Config (Q Γ : Type) := Q × List Γ

/-- The mode `(q, top)` of a configuration `(q, s)`. -/
def Config.mode {Q Γ : Type} (c : Config Q Γ) : Q × Option Γ :=
  (c.1, c.2.head?)

/-- Stack height `sh(q, s) = |s|` (number of non-bottom symbols on the stack). -/
def Config.stackHeight {Q Γ : Type} (c : Config Q Γ) : ℕ :=
  c.2.length

/-- A pushdown automaton (Section 2.1) with state set `Q`, input alphabet `Σ`, stack alphabet `Γ`,
initial state `qI`, transition relation `trans`, bottom-symbol well-formedness `wf`, and final
states `final`. -/
structure PDA (Q α Γ : Type) where
  -- Initial control state.
  qI : Q
  -- Transition relation.
  trans : PDATransition Q α Γ → Prop
  -- Bottom-marker preservation invariant on every transition.
  wf : ∀ τ, trans τ → StackOp.compat τ.top τ.op
  -- Accepting (final) states.
  final : Q → Prop

/-- Size `|Q| + |Γ|` of a finite pushdown automaton (Section 2.1). -/
def PDA.size {Q α Γ : Type} [Fintype Q] [Fintype Γ] (_ : PDA Q α Γ) : ℕ :=
  Fintype.card Q + Fintype.card Γ

/-- Initial configuration `(qI, [])` (representing `(qI, ⊥)`). -/
def PDA.initConfig {Q α Γ : Type} (P : PDA Q α Γ) : Config Q Γ :=
  (P.qI, [])

/-- Single-step configuration transition induced by `τ` in `P`. -/
def PDA.step {Q α Γ : Type} (P : PDA Q α Γ) (c : Config Q Γ)
    (τ : PDATransition Q α Γ) (c' : Config Q Γ) : Prop :=
  P.trans τ ∧ τ.src = c.1 ∧ τ.top = c.2.head? ∧ c' = (τ.dst, τ.op.toPush ++ c.2.tail)

/-- The input word `ℓ(ρ) ∈ Σ*` processed by a sequence of transitions `ρ`. -/
def runLabel {Q α Γ : Type} (ρ : List (PDATransition Q α Γ)) : List α :=
  ρ.filterMap PDATransition.lbl

/-- `runLabel` of the empty sequence is `[]`. -/
@[simp] theorem runLabel_nil {Q α Γ : Type} :
    runLabel ([] : List (PDATransition Q α Γ)) = [] := rfl

/-- `runLabel` on a cons with an `ε`-transition leaves the word unchanged. -/
@[simp] theorem runLabel_cons_none {Q α Γ : Type} (τ : PDATransition Q α Γ)
    (ρ : List (PDATransition Q α Γ)) (h : τ.lbl = none) :
    runLabel (τ :: ρ) = runLabel ρ := by
  simp [runLabel, h]

/-- `runLabel` on a cons with a `Σ`-transition prepends the letter. -/
@[simp] theorem runLabel_cons_some {Q α Γ : Type} (τ : PDATransition Q α Γ)
    (ρ : List (PDATransition Q α Γ)) (a : α) (h : τ.lbl = some a) :
    runLabel (τ :: ρ) = a :: runLabel ρ := by
  simp [runLabel, h]

/-- `runLabel` distributes over list concatenation. -/
@[simp] theorem runLabel_append {Q α Γ : Type} (ρ₁ ρ₂ : List (PDATransition Q α Γ)) :
    runLabel (ρ₁ ++ ρ₂) = runLabel ρ₁ ++ runLabel ρ₂ := by
  simp [runLabel, List.filterMap_append]

/-- Multi-step run relation: `P.IsRunFrom c ρ c'` holds iff `ρ` induces a valid sequence of
transitions in `P` starting from configuration `c` and ending in `c'`. -/
def PDA.IsRunFrom {Q α Γ : Type} (P : PDA Q α Γ) :
    Config Q Γ → List (PDATransition Q α Γ) → Config Q Γ → Prop
  | c, [], c' => c = c'
  | c, τ :: ρ, c'' => ∃ c', P.step c τ c' ∧ P.IsRunFrom c' ρ c''

/-- A valid run of `P` starting from `P.initConfig` and ending at `c_end`. -/
def PDA.IsRun {Q α Γ : Type} (P : PDA Q α Γ) (ρ : List (PDATransition Q α Γ))
    (c_end : Config Q Γ) : Prop :=
  P.IsRunFrom P.initConfig ρ c_end

/-- `P.Accepts w` holds iff `P` has an accepting run on word `w`. -/
def PDA.Accepts {Q α Γ : Type} (P : PDA Q α Γ) (w : List α) : Prop :=
  ∃ ρ c_end, P.IsRun ρ c_end ∧ runLabel ρ = w ∧ P.final c_end.1

/-- The language `L(P)` recognized by `P`. -/
def PDA.lang {Q α Γ : Type} (P : PDA Q α Γ) : List α → Prop :=
  P.Accepts

/-- Empty run relation reduces to configuration equality. -/
@[simp] theorem PDA.isRunFrom_nil {Q α Γ : Type} (P : PDA Q α Γ) (c c' : Config Q Γ) :
    P.IsRunFrom c [] c' ↔ c = c' := Iff.rfl

/-- Single-step run equivalence. -/
@[simp] theorem PDA.isRunFrom_singleton {Q α Γ : Type} (P : PDA Q α Γ)
    (c : Config Q Γ) (τ : PDATransition Q α Γ) (c' : Config Q Γ) :
    P.IsRunFrom c [τ] c' ↔ P.step c τ c' := by
  simp [PDA.IsRunFrom]

/-- Concatenation and splitting of multi-step runs. -/
theorem PDA.isRunFrom_append {Q α Γ : Type} (P : PDA Q α Γ)
    (c : Config Q Γ) (ρ₁ ρ₂ : List (PDATransition Q α Γ)) (c'' : Config Q Γ) :
    P.IsRunFrom c (ρ₁ ++ ρ₂) c'' ↔
      ∃ c', P.IsRunFrom c ρ₁ c' ∧ P.IsRunFrom c' ρ₂ c'' := by
  induction ρ₁ generalizing c with
  | nil =>
      constructor
      · intro h; exact ⟨c, rfl, h⟩
      · rintro ⟨c', rfl, h⟩; exact h
  | cons τ ρ₁ ih =>
      constructor
      · rintro ⟨c₁, hstep, hrest⟩
        rcases (ih c₁).mp hrest with ⟨cm, h1, h2⟩
        exact ⟨cm, ⟨c₁, hstep, h1⟩, h2⟩
      · rintro ⟨cm, ⟨c₁, hstep, h1⟩, h2⟩
        exact ⟨c₁, hstep, (ih c₁).mpr ⟨cm, h1, h2⟩⟩

/-- Remark 2.1: given the starting configuration `c` and transition sequence `ρ`, the ending
configuration `c'` of `P.IsRunFrom c ρ c'` is unique. -/
theorem PDA.isRunFrom_unique_end {Q α Γ : Type} (P : PDA Q α Γ)
    {c c₁ c₂ : Config Q Γ} {ρ : List (PDATransition Q α Γ)}
    (h₁ : P.IsRunFrom c ρ c₁) (h₂ : P.IsRunFrom c ρ c₂) : c₁ = c₂ := by
  induction ρ generalizing c with
  | nil =>
      simp only [PDA.isRunFrom_nil] at h₁ h₂
      exact h₁.symm.trans h₂
  | cons τ ρ ih =>
      rcases h₁ with ⟨c₁', hs₁, hr₁⟩
      rcases h₂ with ⟨c₂', hs₂, hr₂⟩
      have heq : c₁' = c₂' := hs₁.2.2.2.trans hs₂.2.2.2.symm
      subst heq
      exact ih hr₁ hr₂

/-- Prefix restriction of a valid run yields a valid run to a unique intermediate configuration. -/
theorem PDA.isRunFrom_take {Q α Γ : Type} (P : PDA Q α Γ)
    {c c_end : Config Q Γ} {ρ : List (PDATransition Q α Γ)}
    (h : P.IsRunFrom c ρ c_end) (k : ℕ) :
    ∃ c_k, P.IsRunFrom c (ρ.take k) c_k ∧ P.IsRunFrom c_k (ρ.drop k) c_end := by
  have hsplit : ρ.take k ++ ρ.drop k = ρ := List.take_append_drop k ρ
  rw [← hsplit, PDA.isRunFrom_append] at h
  exact h

/-- Stack-lifting invariance: a run starting from `(q, u)` that never empties the stack above `u`'s
bottom (every intermediate stack is nonempty) remains valid with any suffix `base` appended
underneath the stack. -/
theorem PDA.isRunFrom_stack_lift {Q α Γ : Type} (P : PDA Q α Γ)
    {q q' : Q} {u u' : List Γ} {ρ : List (PDATransition Q α Γ)}
    (hrun : P.IsRunFrom (q, u) ρ (q', u'))
    (hne : ∀ k, k ≤ ρ.length → ∀ c_k, P.IsRunFrom (q, u) (ρ.take k) c_k → c_k.2 ≠ [])
    (base : List Γ) :
    P.IsRunFrom (q, u ++ base) ρ (q', u' ++ base) := by
  induction ρ generalizing q u with
  | nil =>
      simp only [PDA.isRunFrom_nil, Prod.mk.injEq] at hrun ⊢
      exact ⟨hrun.1, by rw [hrun.2]⟩
  | cons τ ρ ih =>
      rcases hrun with ⟨⟨q₁, u₁⟩, hstep, hrest⟩
      have hu_ne : u ≠ [] := hne 0 (Nat.zero_le _) (q, u) rfl
      cases hu : u with
      | nil => exact absurd hu hu_ne
      | cons X rest =>
          subst hu
          rcases hstep with ⟨htr, hsrc, htop, hc1⟩
          simp only [List.head?_cons, List.tail_cons, Prod.mk.injEq] at htop hc1
          rcases hc1 with ⟨hq1, hu1⟩
          have hstep' : P.step (q, (X :: rest) ++ base) τ (q₁, u₁ ++ base) := by
            refine ⟨htr, hsrc, by simpa using htop, ?_⟩
            simp [hq1, hu1, List.append_assoc]
          refine ⟨(q₁, u₁ ++ base), hstep', ih hrest ?_⟩
          intro k hk c_k hck
          have hck' : P.IsRunFrom (q, X :: rest) ((τ :: ρ).take (k + 1)) c_k := by
            refine ⟨(q₁, u₁), ⟨htr, hsrc, by simpa using htop, ?_⟩, hck⟩
            simp [hq1, hu1]
          exact hne (k + 1) (Nat.succ_le_succ hk) c_k hck'

/-- Stack-stripping invariance: a run starting from `(q, u ++ base)` whose stack height never drops
below `base.length + 1` never accesses `base`, so removing `base` yields a valid run from `(q, u)`
with every intermediate stack nonempty, and replacing `base` with `base'` yields a valid run from
`(q, u ++ base')` (Remark 5.7). -/
theorem PDA.isRunFrom_stack_strip {Q α Γ : Type} (P : PDA Q α Γ)
    {q q' : Q} {u base s' : List Γ} {ρ : List (PDATransition Q α Γ)}
    (hrun : P.IsRunFrom (q, u ++ base) ρ (q', s'))
    (hmin : ∀ k, k ≤ ρ.length → ∀ c_k,
      P.IsRunFrom (q, u ++ base) (ρ.take k) c_k → base.length + 1 ≤ c_k.2.length) :
    ∃ u' : List Γ, s' = u' ++ base ∧
      P.IsRunFrom (q, u) ρ (q', u') ∧
      (∀ k, k ≤ ρ.length → ∀ d_k, P.IsRunFrom (q, u) (ρ.take k) d_k → d_k.2 ≠ []) := by
  induction ρ generalizing q u with
  | nil =>
      simp only [PDA.isRunFrom_nil, Prod.mk.injEq] at hrun
      have hu_len : base.length + 1 ≤ (u ++ base).length :=
        hmin 0 (le_refl 0) (q, u ++ base) rfl
      have hu_ne : u ≠ [] := by
        intro hnil; rw [hnil, List.nil_append] at hu_len; omega
      refine ⟨u, hrun.2.symm, by simp [hrun.1], ?_⟩
      intro k hk d_k hd
      have hk0 : k = 0 := by simpa using hk
      subst hk0
      simp only [List.take_zero, PDA.isRunFrom_nil] at hd
      rw [← hd]; exact hu_ne
  | cons τ ρ ih =>
      rcases hrun with ⟨⟨q₁, s₁⟩, hstep, hrest⟩
      have hu_len : base.length + 1 ≤ (u ++ base).length :=
        hmin 0 (Nat.zero_le _) (q, u ++ base) rfl
      cases hu : u with
      | nil =>
          rw [hu, List.nil_append] at hu_len
          omega
      | cons X rest =>
          subst hu
          rcases hstep with ⟨htr, hsrc, htop, hs1⟩
          simp only [List.cons_append, List.head?_cons, List.tail_cons, Prod.mk.injEq] at htop hs1
          rcases hs1 with ⟨hq1, hs1_eq⟩
          let u₁ := τ.op.toPush ++ rest
          have hs1_split : s₁ = u₁ ++ base := by
            rw [hs1_eq, List.append_assoc]
          rw [hs1_split] at hrest
          have hmin' : ∀ k, k ≤ ρ.length → ∀ c_k,
              P.IsRunFrom (q₁, u₁ ++ base) (ρ.take k) c_k → base.length + 1 ≤ c_k.2.length := by
            intro k hk c_k hck
            have hck' : P.IsRunFrom (q, (X :: rest) ++ base) ((τ :: ρ).take (k + 1)) c_k := by
              refine ⟨(q₁, u₁ ++ base), ⟨htr, hsrc, by simpa using htop, ?_⟩, hck⟩
              simp [hq1, u₁, List.append_assoc]
            exact hmin (k + 1) (Nat.succ_le_succ hk) c_k hck'
          rcases ih hrest hmin' with ⟨u', hs'_eq, hrun_u, hne_u⟩
          have hstep_u : P.step (q, X :: rest) τ (q₁, u₁) := by
            exact ⟨htr, hsrc, by simpa using htop, by simp [hq1, u₁]⟩
          refine ⟨u', hs'_eq, ⟨(q₁, u₁), hstep_u, hrun_u⟩, ?_⟩
          intro k hk d_k hd
          cases k with
          | zero =>
              simp only [List.take_zero, PDA.isRunFrom_nil] at hd
              rw [← hd]; simp
          | succ k' =>
              rcases hd with ⟨d₁, hsd1, hrd1⟩
              have hd1_eq : d₁ = (q₁, u₁) := by
                have := P.isRunFrom_unique_end (PDA.isRunFrom_singleton P _ _ _ |>.mpr hsd1)
                  (PDA.isRunFrom_singleton P _ _ _ |>.mpr hstep_u)
                exact this
              subst hd1_eq
              exact hne_u k' (Nat.le_of_succ_le_succ hk) d_k hrd1

/-- **Remark 5.7 (Step Splicing):** If a run suffix `ρ` starting from `(q, s₁)` never drops below
height `s₁.length`, and `(q, s₀)` has the same mode (`s₀.head? = s₁.head?`), then `ρ` is also a
valid run starting from `(q, s₀)` ending in the exact same control state `q'`. -/
theorem PDA.isRunFrom_step_splice {Q α Γ : Type} (P : PDA Q α Γ)
    {q q' : Q} {s₀ s₁ s' : List Γ} {ρ : List (PDATransition Q α Γ)}
    (hmode : s₀.head? = s₁.head?)
    (hrun : P.IsRunFrom (q, s₁) ρ (q', s'))
    (hstep : ∀ k, k ≤ ρ.length → ∀ c_k,
      P.IsRunFrom (q, s₁) (ρ.take k) c_k → s₁.length ≤ c_k.2.length) :
    ∃ s₀', P.IsRunFrom (q, s₀) ρ (q', s₀') := by
  cases hs1 : s₁ with
  | nil =>
      cases hs0 : s₀ with
      | nil => exact ⟨s', by simpa [hs1] using hrun⟩
      | cons X rest => simp [hs0, hs1] at hmode
  | cons X₁ rest₁ =>
      cases hs0 : s₀ with
      | nil => simp [hs0, hs1] at hmode
      | cons X₀ rest₀ =>
          simp only [hs0, hs1, List.head?_cons, Option.some.injEq] at hmode
          subst hmode
          have hrun' : P.IsRunFrom (q, [X₀] ++ rest₁) ρ (q', s') := by
            simpa [hs1] using hrun
          have hmin' : ∀ k, k ≤ ρ.length → ∀ c_k,
              P.IsRunFrom (q, [X₀] ++ rest₁) (ρ.take k) c_k → rest₁.length + 1 ≤ c_k.2.length := by
            intro k hk c_k hck
            have := hstep k hk c_k (by simpa [hs1] using hck)
            simpa [hs1] using this
          rcases P.isRunFrom_stack_strip hrun' hmin' with ⟨u', _, hrun_u, hne_u⟩
          exact ⟨u' ++ rest₀, by simpa using P.isRunFrom_stack_lift hrun_u hne_u rest₀⟩

/-- A PDA is deterministic (`DPDA`, Section 2.1) if every mode enables at most one transition per
label in `Σ ∪ {ε}`, and no mode enables both an `ε`-transition and a `Σ`-transition. -/
def PDA.IsDeterministic {Q α Γ : Type} (P : PDA Q α Γ) : Prop :=
  (∀ τ₁ τ₂, P.trans τ₁ → P.trans τ₂ →
      τ₁.src = τ₂.src → τ₁.top = τ₂.top → τ₁.lbl = τ₂.lbl → τ₁ = τ₂) ∧
  (∀ τ₁ τ₂, P.trans τ₁ → P.trans τ₂ →
      τ₁.src = τ₂.src → τ₁.top = τ₂.top → τ₁.lbl = none → τ₂.lbl = none)

/-- A mode `(q, top)` of `P` is a reading mode if it enables no `ε`-transition. -/
def PDA.IsReadingMode {Q α Γ : Type} (P : PDA Q α Γ) (q : Q) (top : Option Γ) : Prop :=
  ∀ τ, P.trans τ → τ.src = q → τ.top = top → τ.lbl ≠ none

/-- No-trailing-`ε` property (Section 3): a transition sequence `ρ` either is empty or ends with a
`Σ`-transition (equivalently, `ρ = []` if `ℓ(ρ) = ε`, and `ℓ(ρ.dropLast)` is a strict prefix of
`ℓ(ρ)` otherwise). -/
def NoTrailingEps {Q α Γ : Type} (ρ : List (PDATransition Q α Γ)) : Prop :=
  ∀ τ, ρ.getLast? = some τ → τ.lbl.isSome = true

/-- The empty run has no trailing `ε`-transitions. -/
@[simp] theorem noTrailingEps_nil {Q α Γ : Type} :
    NoTrailingEps ([] : List (PDATransition Q α Γ)) := by
  intro τ h; simp at h

/-- Appending a `Σ`-transition always produces a run with no trailing `ε`-transitions. -/
theorem noTrailingEps_append_some {Q α Γ : Type} (ρ : List (PDATransition Q α Γ))
    (τ : PDATransition Q α Γ) (a : α) (h : τ.lbl = some a) :
    NoTrailingEps (ρ ++ [τ]) := by
  intro τ' hlast
  rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
  simp only [List.getLast?_singleton, Option.some.injEq] at hlast
  subst hlast
  simp [h]

/-- If `ρ` has no trailing `ε`-transitions, then every proper prefix `ρ.take k` (`k < ρ.length`)
has strictly shorter label than `ρ`. -/
theorem runLabel_take_lt_of_noTrailingEps {Q α Γ : Type}
    {ρ : List (PDATransition Q α Γ)} (hnte : NoTrailingEps ρ)
    {k : ℕ} (hk : k < ρ.length) :
    (runLabel (ρ.take k)).length < (runLabel ρ).length := by
  have hsplit : ρ.take k ++ ρ.drop k = ρ := List.take_append_drop k ρ
  have hdrop_ne : ρ.drop k ≠ [] := by
    intro hnil
    have := congrArg List.length hnil
    simp at this
    omega
  have hlast_eq : (ρ.drop k).getLast? = ρ.getLast? := by
    have h1 := List.getLast?_append_of_ne_nil (l₁ := ρ.take k) hdrop_ne
    rw [hsplit] at h1
    exact h1.symm
  let τ := (ρ.drop k).getLast hdrop_ne
  have hτ : (ρ.drop k).getLast? = some τ := List.getLast?_eq_some_getLast hdrop_ne
  have hsome : τ.lbl.isSome = true := hnte τ (hlast_eq ▸ hτ)
  rcases Option.isSome_iff_exists.mp hsome with ⟨a, ha⟩
  have hmem : τ ∈ ρ.drop k := List.mem_of_getLast? hτ
  have ha_mem : a ∈ runLabel (ρ.drop k) := List.mem_filterMap.mpr ⟨τ, hmem, ha⟩
  have hpos : 0 < (runLabel (ρ.drop k)).length := List.length_pos_of_mem ha_mem
  have hlen : (runLabel ρ).length = (runLabel (ρ.take k)).length + (runLabel (ρ.drop k)).length := by
    conv_lhs => rw [← hsplit]
    rw [runLabel_append, List.length_append]
  omega

/-- If `NoTrailingEps ρ` and `runLabel ρ = []`, then `ρ = []`. -/
theorem eq_nil_of_noTrailingEps_of_runLabel_nil {Q α Γ : Type}
    {ρ : List (PDATransition Q α Γ)} (hnte : NoTrailingEps ρ) (hl : runLabel ρ = []) :
    ρ = [] := by
  cases h : ρ with
  | nil => rfl
  | cons τ rest =>
      have h0 : 0 < (τ :: rest).length := by simp
      have hlt := runLabel_take_lt_of_noTrailingEps (h ▸ hnte) h0
      rw [← h, hl] at hlt
      simp at hlt

/-- A nondeterminism resolver for a PDA (Section 3): maps the transition prefix constructed so far
and the next input letter to the next transition to execute. -/
abbrev Resolver (Q α Γ : Type) := List (PDATransition Q α Γ) → α → PDATransition Q α Γ

/-- Predicate asserting that transition sequence `ρ` on word `w` has no trailing `ε`-transitions
and obeys resolver `r` at every step. -/
def FollowsResolver {Q α Γ : Type} (r : Resolver Q α Γ) (w : List α)
    (ρ : List (PDATransition Q α Γ)) : Prop :=
  NoTrailingEps ρ ∧ runLabel ρ = w ∧
    ∀ (k : ℕ) (hk : k < ρ.length) (a : α),
      w[(runLabel (ρ.take k)).length]? = some a → ρ[k]'hk = r (ρ.take k) a

/-- The empty run follows any resolver on the empty word. -/
theorem followsResolver_nil {Q α Γ : Type} (r : Resolver Q α Γ) :
    FollowsResolver r [] [] :=
  ⟨noTrailingEps_nil, rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩

/-- **HD Prefix Coherence:** If `u` is a prefix of `w`, `ρ_u` follows resolver `r` on `u`, and
`ρ_w` follows `r` on `w`, then `ρ_u` is a prefix of `ρ_w`. -/
theorem followsResolver_prefix {Q α Γ : Type} {r : Resolver Q α Γ}
    {u v : List α} {ρ_u ρ_w : List (PDATransition Q α Γ)}
    (hu : FollowsResolver r u ρ_u) (hw : FollowsResolver r (u ++ v) ρ_w) :
    ρ_u <+: ρ_w := by
  have htake : ∀ k, k ≤ ρ_u.length → k ≤ ρ_w.length ∧ ρ_u.take k = ρ_w.take k := by
    intro k
    induction k with
    | zero => intro _; exact ⟨Nat.zero_le _, rfl⟩
    | succ k ih =>
        intro hk_le
        have hk_lt : k < ρ_u.length := Nat.lt_of_succ_le hk_le
        obtain ⟨hkw_le, htake_eq⟩ := ih (Nat.le_of_lt hk_lt)
        have hlbl_lt : (runLabel (ρ_u.take k)).length < u.length := by
          rw [← hu.2.1]
          exact runLabel_take_lt_of_noTrailingEps hu.1 hk_lt
        have hkw_lt : k < ρ_w.length := by
          by_contra hge
          have hkeq : k = ρ_w.length := by omega
          have hfull : ρ_w.take k = ρ_w := by rw [hkeq, List.take_length]
          have h1 : runLabel (ρ_u.take k) = u ++ v := by
            rw [htake_eq, hfull, hw.2.1]
          have hlen := congrArg List.length h1
          rw [List.length_append] at hlen
          omega
        let a : α := u[(runLabel (ρ_u.take k)).length]'hlbl_lt
        have hau : u[(runLabel (ρ_u.take k)).length]? = some a :=
          List.getElem?_eq_getElem hlbl_lt
        have haw : (u ++ v)[(runLabel (ρ_w.take k)).length]? = some a := by
          rw [← htake_eq, List.getElem?_append_left hlbl_lt, hau]
        have hru : ρ_u[k]'hk_lt = r (ρ_u.take k) a := hu.2.2 k hk_lt a hau
        have hrw : ρ_w[k]'hkw_lt = r (ρ_w.take k) a := hw.2.2 k hkw_lt a haw
        have helem : ρ_u[k]'hk_lt = ρ_w[k]'hkw_lt := by
          rw [hru, hrw, htake_eq]
        refine ⟨Nat.succ_le_of_lt hkw_lt, ?_⟩
        rw [List.take_succ_eq_append_getElem hk_lt, List.take_succ_eq_append_getElem hkw_lt,
          htake_eq, helem]
  obtain ⟨_, heq⟩ := htake ρ_u.length (le_refl _)
  have h1 : ρ_u = ρ_w.take ρ_u.length := by simpa using heq
  refine ⟨ρ_w.drop ρ_u.length, ?_⟩
  calc ρ_u ++ ρ_w.drop ρ_u.length
      = ρ_w.take ρ_u.length ++ ρ_w.drop ρ_u.length := congrArg (· ++ ρ_w.drop ρ_u.length) h1
    _ = ρ_w := List.take_append_drop _ _

/-- Uniqueness of the run induced by a resolver on any given word `w`. -/
theorem followsResolver_unique {Q α Γ : Type} {r : Resolver Q α Γ}
    {w : List α} {ρ₁ ρ₂ : List (PDATransition Q α Γ)}
    (h₁ : FollowsResolver r w ρ₁) (h₂ : FollowsResolver r w ρ₂) :
    ρ₁ = ρ₂ := by
  have hp1 : ρ₁ <+: ρ₂ := followsResolver_prefix h₁ (v := []) (by simpa using h₂)
  have hp2 : ρ₂ <+: ρ₁ := followsResolver_prefix h₂ (v := []) (by simpa using h₁)
  rcases hp1 with ⟨t₁, ht₁⟩
  rcases hp2 with ⟨t₂, ht₂⟩
  have hlen1 := congrArg List.length ht₁
  have hlen2 := congrArg List.length ht₂
  simp only [List.length_append] at hlen1 hlen2
  have ht1_nil : t₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
  simpa [ht1_nil] using ht₁

/-- Composing two resolver-following segments when the first has no trailing `ε`-transitions. -/
theorem followsResolver_append {Q α Γ : Type} {r : Resolver Q α Γ}
    {ρ_pre ρ₁ ρ₂ : List (PDATransition Q α Γ)} {w₁ w₂ : List α}
    (hnte₁ : NoTrailingEps ρ₁) (hlab₁ : runLabel ρ₁ = w₁)
    (hres₁ : ∀ (k : ℕ) (hk : k < ρ₁.length) (a : α),
      w₁[(runLabel (ρ₁.take k)).length]? = some a → ρ₁[k]'hk = r (ρ_pre ++ ρ₁.take k) a)
    (hres₂ : ∀ (k : ℕ) (hk : k < ρ₂.length) (a : α),
      w₂[(runLabel (ρ₂.take k)).length]? = some a → ρ₂[k]'hk = r (ρ_pre ++ ρ₁ ++ ρ₂.take k) a) :
    ∀ (k : ℕ) (hk : k < (ρ₁ ++ ρ₂).length) (a : α),
      (w₁ ++ w₂)[(runLabel ((ρ₁ ++ ρ₂).take k)).length]? = some a →
      (ρ₁ ++ ρ₂)[k]'hk = r (ρ_pre ++ (ρ₁ ++ ρ₂).take k) a := by
  intro k hk a ha
  by_cases h1 : k < ρ₁.length
  · have htk : (ρ₁ ++ ρ₂).take k = ρ₁.take k := List.take_append_of_le_length (le_of_lt h1)
    have hlt : (runLabel (ρ₁.take k)).length < w₁.length := by
      rw [← hlab₁]; exact runLabel_take_lt_of_noTrailingEps hnte₁ h1
    rw [htk, List.getElem?_append_left hlt] at ha
    rw [List.getElem_append_left h1, htk]
    exact hres₁ k h1 a ha
  · have hge : ρ₁.length ≤ k := Nat.le_of_not_lt h1
    let k₂ := k - ρ₁.length
    have hk₂ : k₂ < ρ₂.length := by simp at hk; omega
    have htk : (ρ₁ ++ ρ₂).take k = ρ₁ ++ ρ₂.take k₂ := by
      rw [List.take_append, List.take_of_length_le hge]
    rw [htk, runLabel_append, List.length_append, hlab₁,
      List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left] at ha
    rw [List.getElem_append_right hge, htk, ← List.append_assoc]
    exact hres₂ k₂ hk₂ a ha

/-- A single reading transition `[τ]` trivially has no trailing `ε`-transitions. -/
theorem noTrailingEps_singleton_some {Q α Γ : Type} {τ : PDATransition Q α Γ} {a : α}
    (hl : τ.lbl = some a) : NoTrailingEps [τ] := by
  intro τ' h; simp at h; subst h; simp [hl]

/-- `NoTrailingEps` is preserved when appending a nonempty segment with `NoTrailingEps`. -/
theorem noTrailingEps_append_of_ne_nil {Q α Γ : Type} {ρ₁ ρ₂ : List (PDATransition Q α Γ)}
    (hne : ρ₂ ≠ []) (h₂ : NoTrailingEps ρ₂) : NoTrailingEps (ρ₁ ++ ρ₂) := by
  intro τ h; rw [List.getLast?_append_of_ne_nil ρ₁ hne] at h; exact h₂ τ h

/-- `NoTrailingEps` holds whenever every transition is reading (length of label equals length of run). -/
theorem noTrailingEps_of_runLabel_length {Q α Γ : Type} {ρ : List (PDATransition Q α Γ)}
    (h : (runLabel ρ).length = ρ.length) : NoTrailingEps ρ := by
  intro τ hlast
  cases hρ : ρ with
  | nil => rw [hρ] at hlast; simp at hlast
  | cons _ _ =>
      have hne : ρ ≠ [] := by simp [hρ]
      have hsp := List.dropLast_append_getLast hne
      have hτ : ρ.getLast hne = τ := by
        rw [List.getLast?_eq_some_getLast hne] at hlast; exact Option.some.inj hlast
      have hlen := congrArg (fun l => (runLabel l).length) hsp
      rw [h, runLabel_append, List.length_append, hτ] at hlen
      have hle : (runLabel ρ.dropLast).length ≤ ρ.dropLast.length := by
        clear h hlen hsp hlast hτ hρ hne
        induction ρ.dropLast with
        | nil => simp
        | cons t ts ih => cases ht : t.lbl <;> simp [runLabel_cons_none, runLabel_cons_some, ht] <;> omega
      have hdl : ρ.dropLast.length + 1 = ρ.length := by
        have := congrArg List.length hsp; simp only [List.length_append, List.length_singleton] at this; exact this
      cases hlbl : τ.lbl with
      | none => simp [runLabel_cons_none _ _ hlbl] at hlen; omega
      | some a => simp

/-- `r` is a valid resolver for `P` if every word `w ∈ L(P)` has an accepting run of `P`
following `r` (with no trailing `ε`-transitions). -/
def IsResolver {Q α Γ : Type} (P : PDA Q α Γ) (r : Resolver Q α Γ) : Prop :=
  ∀ w, P.Accepts w → ∃ ρ c_end, P.IsRun ρ c_end ∧ P.final c_end.1 ∧ FollowsResolver r w ρ

/-- A PDA `P` is history-deterministic (`HD-PDA`, Section 3) if it admits a resolver. -/
def PDA.IsHD {Q α Γ : Type} (P : PDA Q α Γ) : Prop :=
  ∃ r, IsResolver P r

/-- Class `CFL` (PDA-recognized languages over finite state and stack alphabets). -/
def IsPDA_CFL {α : Type} (L : List α → Prop) : Prop :=
  ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
    (P : PDA Q α Γ), ∀ w, P.Accepts w ↔ L w

/-- Class `HD-CFL` (languages recognized by finite history-deterministic PDAs). -/
def IsHDCFL {α : Type} (L : List α → Prop) : Prop :=
  ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
    (P : PDA Q α Γ), P.IsHD ∧ ∀ w, P.Accepts w ↔ L w

/-- Class `DCFL` (languages recognized by finite deterministic PDAs). -/
def IsDCFL {α : Type} (L : List α → Prop) : Prop :=
  ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
    (P : PDA Q α Γ), P.IsDeterministic ∧ ∀ w, P.Accepts w ↔ L w

/-- Immediate inclusion `HD-CFL ⊆ CFL` (second half of Lemma 3.1). -/
theorem gjlz24_lemma_3_1_hdcfl_subset_cfl {α : Type} {L : List α → Prop}
    (h : IsHDCFL L) : IsPDA_CFL L := by
  rcases h with ⟨Q, Γ, hFQ, hDQ, hFG, hDG, P, _, hL⟩
  exact ⟨Q, Γ, hFQ, hDQ, hFG, hDG, P, hL⟩

/-! ## Section 2: `Lemma 3.1` (`DCFL ⊆ HD-CFL`) -/

/-- State space for converting a DPDA `P` into an equivalent HD-PDA without trailing
`ε`-transitions: `none` is a fresh initial state (accepting iff `ε ∈ L(P)`), `some (Sum.inl q)`
simulates `P` before guessing the next letter, and `some (Sum.inr (q, a))` simulates `P`'s
`ε`-closure after guessing and consuming letter `a` prior to firing the dummy `a`-transition. -/
abbrev DPDAToHDState (Q α : Type) := Option (Q ⊕ (Q × α))

/-- Transition predicate for the DPDA-to-HD-PDA construction (`dpdaToHDPDA`). -/
def dpdaToHDTrans {Q α Γ : Type} (P : PDA Q α Γ)
    (τ : PDATransition (DPDAToHDState Q α) α Γ) : Prop :=
  (τ = ⟨none, none, none, some (Sum.inl P.qI), .keepBot⟩) ∨
  (∃ τ₀ : PDATransition Q α Γ, P.trans τ₀ ∧ τ₀.lbl = none ∧
      τ = ⟨some (Sum.inl τ₀.src), τ₀.top, none, some (Sum.inl τ₀.dst), τ₀.op⟩) ∨
  (∃ (τ₀ : PDATransition Q α Γ) (a : α), P.trans τ₀ ∧ τ₀.lbl = some a ∧
      τ = ⟨some (Sum.inl τ₀.src), τ₀.top, none, some (Sum.inr (τ₀.dst, a)), τ₀.op⟩) ∨
  (∃ (τ₀ : PDATransition Q α Γ) (a : α), P.trans τ₀ ∧ τ₀.lbl = none ∧
      τ = ⟨some (Sum.inr (τ₀.src, a)), τ₀.top, none, some (Sum.inr (τ₀.dst, a)), τ₀.op⟩) ∨
  (∃ (q : Q) (top : Option Γ) (a : α),
      τ = ⟨some (Sum.inr (q, a)), top, some a, some (Sum.inl q), StackOp.stay top⟩)

/-- Constructive conversion of any DPDA `P` into an equivalent HD-PDA `dpdaToHDPDA P` with no
trailing `ε`-transitions (repaired Lemma 3.1 handling `ε ∈ L(P)` via a fresh initial state and
handling non-reading final states via unrestricted dummy-letter firing). -/
def dpdaToHDPDA {Q α Γ : Type} (P : PDA Q α Γ) :
    PDA (DPDAToHDState Q α) α Γ where
  qI := none
  trans := dpdaToHDTrans P
  wf := by
    intro τ hτ
    rcases hτ with rfl | ⟨τ₀, ht, _, rfl⟩ | ⟨τ₀, _, ht, _, rfl⟩ |
      ⟨τ₀, _, ht, _, rfl⟩ | ⟨_, top, _, rfl⟩
    · trivial
    · exact P.wf τ₀ ht
    · exact P.wf τ₀ ht
    · exact P.wf τ₀ ht
    · exact StackOp.compat_stay top
  final
    | none => P.Accepts []
    | some (Sum.inl q) => P.final q
    | some (Sum.inr _) => False

/-- Helper: invariant relating configurations of `dpdaToHDPDA P` (after leaving `none`) to runs
of `P` on the corresponding word (plus any buffered guessed letter). -/
private theorem dpdaToHDPDA_sound_aux {Q α Γ : Type} (P : PDA Q α Γ)
    {st : Q ⊕ (Q × α)} {s : List Γ} {ρ : List (PDATransition (DPDAToHDState Q α) α Γ)}
    {c_end : Config (DPDAToHDState Q α) Γ} {w_pre : List α}
    (hpre : match st with
      | Sum.inl q => ∃ ρ₀, P.IsRun ρ₀ (q, s) ∧ runLabel ρ₀ = w_pre
      | Sum.inr (q, a) => ∃ ρ₀, P.IsRun ρ₀ (q, s) ∧ runLabel ρ₀ = w_pre ++ [a])
    (hrun : (dpdaToHDPDA P).IsRunFrom (some st, s) ρ c_end) :
    ∃ st' : Q ⊕ (Q × α), c_end.1 = some st' ∧
      match st' with
      | Sum.inl q' => ∃ ρ', P.IsRun ρ' (q', c_end.2) ∧ runLabel ρ' = w_pre ++ runLabel ρ
      | Sum.inr (q', a') =>
          ∃ ρ', P.IsRun ρ' (q', c_end.2) ∧ runLabel ρ' = w_pre ++ runLabel ρ ++ [a'] := by
  induction ρ generalizing st s w_pre with
  | nil =>
      simp only [PDA.isRunFrom_nil] at hrun
      subst hrun
      refine ⟨st, rfl, ?_⟩
      cases st with
      | inl q => simpa using hpre
      | inr qa => simpa using hpre
  | cons τ ρ ih =>
      rcases hrun with ⟨⟨st₁, s₁⟩, ⟨htr, hsrc, htop, hc1⟩, hrest⟩
      simp only [Prod.mk.injEq] at hc1
      rcases hc1 with ⟨hst1, hs1⟩
      rcases htr with h0 | ⟨τ₀, ht₀, hlbl₀, rfl⟩ | ⟨τ₀, a, ht₀, hlbl₀, rfl⟩ |
        ⟨τ₀, a, ht₀, hlbl₀, rfl⟩ | ⟨q, top, a, rfl⟩
      · subst h0; simp at hsrc
      · simp only [Option.some.injEq] at hsrc
        subst hsrc
        rcases hpre with ⟨ρ₀, hrun₀, hlab₀⟩
        have hstep₀ : P.step (τ₀.src, s) τ₀ (τ₀.dst, τ₀.op.toPush ++ s.tail) :=
          ⟨ht₀, rfl, htop, rfl⟩
        have hnext : ∃ ρ', P.IsRun ρ' (τ₀.dst, s₁) ∧ runLabel ρ' = w_pre := by
          refine ⟨ρ₀ ++ [τ₀], ?_, by simp [hlab₀, hlbl₀]⟩
          rw [PDA.IsRun, PDA.isRunFrom_append]
          exact ⟨(τ₀.src, s), hrun₀, by simp [hs1, hstep₀]⟩
        have hih := ih (st := Sum.inl τ₀.dst) (s := s₁) (w_pre := w_pre) hnext
          (by simpa [hst1] using hrest)
        simpa [runLabel] using hih
      · simp only [Option.some.injEq] at hsrc
        subst hsrc
        rcases hpre with ⟨ρ₀, hrun₀, hlab₀⟩
        have hstep₀ : P.step (τ₀.src, s) τ₀ (τ₀.dst, τ₀.op.toPush ++ s.tail) :=
          ⟨ht₀, rfl, htop, rfl⟩
        have hnext : ∃ ρ', P.IsRun ρ' (τ₀.dst, s₁) ∧ runLabel ρ' = w_pre ++ [a] := by
          refine ⟨ρ₀ ++ [τ₀], ?_, by simp [hlab₀, hlbl₀]⟩
          rw [PDA.IsRun, PDA.isRunFrom_append]
          exact ⟨(τ₀.src, s), hrun₀, by simp [hs1, hstep₀]⟩
        have hih := ih (st := Sum.inr (τ₀.dst, a)) (s := s₁) (w_pre := w_pre) hnext
          (by simpa [hst1] using hrest)
        simpa [runLabel] using hih
      · simp only [Option.some.injEq] at hsrc
        subst hsrc
        rcases hpre with ⟨ρ₀, hrun₀, hlab₀⟩
        have hstep₀ : P.step (τ₀.src, s) τ₀ (τ₀.dst, τ₀.op.toPush ++ s.tail) :=
          ⟨ht₀, rfl, htop, rfl⟩
        have hnext : ∃ ρ', P.IsRun ρ' (τ₀.dst, s₁) ∧ runLabel ρ' = w_pre ++ [a] := by
          refine ⟨ρ₀ ++ [τ₀], ?_, by simp [hlab₀, hlbl₀]⟩
          rw [PDA.IsRun, PDA.isRunFrom_append]
          exact ⟨(τ₀.src, s), hrun₀, by simp [hs1, hstep₀]⟩
        have hih := ih (st := Sum.inr (τ₀.dst, a)) (s := s₁) (w_pre := w_pre) hnext
          (by simpa [hst1] using hrest)
        simpa [runLabel] using hih
      · dsimp only at hsrc htop hs1
        simp only [Option.some.injEq] at hsrc
        subst hsrc
        rcases hpre with ⟨ρ₀, hrun₀, hlab₀⟩
        have hs1_eq : s₁ = s := by
          rw [hs1, htop, StackOp.toPush_stay_append_tail]
        have hnext : ∃ ρ', P.IsRun ρ' (q, s₁) ∧ runLabel ρ' = w_pre ++ [a] :=
          ⟨ρ₀, hs1_eq ▸ hrun₀, hlab₀⟩
        have hih := ih (st := Sum.inl q) (s := s₁) (w_pre := w_pre ++ [a]) hnext
          (by simpa [hst1] using hrest)
        simpa [runLabel, List.append_assoc] using hih

/-- Soundness of `dpdaToHDPDA`: every word accepted by `dpdaToHDPDA P` is accepted by `P`. -/
theorem dpdaToHDPDA_accepts_imp {Q α Γ : Type} (P : PDA Q α Γ) (w : List α)
    (h : (dpdaToHDPDA P).Accepts w) : P.Accepts w := by
  rcases h with ⟨ρ, c_end, hrun, hlbl, hfin⟩
  cases ρ with
  | nil =>
      simp only [PDA.IsRun, PDA.initConfig, PDA.isRunFrom_nil] at hrun
      subst hrun
      simpa [dpdaToHDPDA, ← hlbl] using hfin
  | cons τ ρ' =>
      rcases hrun with ⟨c₁, ⟨htr, hsrc, htop, hc1⟩, hrest⟩
      rcases htr with rfl | ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, rfl⟩ |
        ⟨_, _, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · have hc1_eq : c₁ = (some (Sum.inl P.qI), []) := by
          simpa [PDA.initConfig, StackOp.toPush] using hc1
        subst hc1_eq
        have hpre : ∃ ρ₀, P.IsRun ρ₀ (P.qI, []) ∧ runLabel ρ₀ = [] :=
          ⟨[], rfl, rfl⟩
        rcases dpdaToHDPDA_sound_aux P (st := Sum.inl P.qI) (s := []) (w_pre := []) hpre hrest
          with ⟨st', hst', hmatch⟩
        rw [hst'] at hfin
        cases st' with
        | inl q' =>
            rcases hmatch with ⟨ρ₀, hrun₀, hlab₀⟩
            refine ⟨ρ₀, (q', c_end.2), hrun₀, ?_, hfin⟩
            simpa [runLabel, ← hlbl] using hlab₀
        | inr qa => exact False.elim hfin
      · simp [dpdaToHDPDA, PDA.initConfig] at hsrc
      · simp [dpdaToHDPDA, PDA.initConfig] at hsrc
      · simp [dpdaToHDPDA, PDA.initConfig] at hsrc
      · simp [dpdaToHDPDA, PDA.initConfig] at hsrc

/-- Helper: in a DPDA, a purely `ε`-run prefix is unique at each step: if two transitions from the
same configuration both occur in `P` and one is an `ε`-transition, they are equal. -/
theorem PDA.IsDeterministic.eps_eq_of_step {Q α Γ : Type} {P : PDA Q α Γ}
    (hdet : P.IsDeterministic) {c c₁ c₂ : Config Q Γ} {τ₁ τ₂ : PDATransition Q α Γ}
    (h₁ : P.step c τ₁ c₁) (h₂ : P.step c τ₂ c₂) (heps : τ₁.lbl = none) :
    τ₁ = τ₂ ∧ c₁ = c₂ := by
  have hlbl2 : τ₂.lbl = none :=
    hdet.2 τ₁ τ₂ h₁.1 h₂.1 (h₁.2.1.trans h₂.2.1.symm) (h₁.2.2.1.trans h₂.2.2.1.symm) heps
  have hτ : τ₁ = τ₂ :=
    hdet.1 τ₁ τ₂ h₁.1 h₂.1 (h₁.2.1.trans h₂.2.1.symm) (h₁.2.2.1.trans h₂.2.2.1.symm)
      (heps.trans hlbl2.symm)
  subst hτ
  exact ⟨rfl, h₁.2.2.2.trans h₂.2.2.2.symm⟩

/-- Helper: in a DPDA, two steps from the same configuration with the same label are equal. -/
theorem PDA.IsDeterministic.step_eq_of_lbl {Q α Γ : Type} {P : PDA Q α Γ}
    (hdet : P.IsDeterministic) {c c₁ c₂ : Config Q Γ} {τ₁ τ₂ : PDATransition Q α Γ}
    (h₁ : P.step c τ₁ c₁) (h₂ : P.step c τ₂ c₂) (hlbl : τ₁.lbl = τ₂.lbl) :
    τ₁ = τ₂ ∧ c₁ = c₂ := by
  have hτ : τ₁ = τ₂ :=
    hdet.1 τ₁ τ₂ h₁.1 h₂.1 (h₁.2.1.trans h₂.2.1.symm) (h₁.2.2.1.trans h₂.2.2.1.symm) hlbl
  subst hτ
  exact ⟨rfl, h₁.2.2.2.trans h₂.2.2.2.symm⟩

/-- Predicate: from configuration `c`, `P` can reach some final state via a sequence of `0` or more
`ε`-transitions. -/
def PDA.CanEpsReachFinal {Q α Γ : Type} (P : PDA Q α Γ) (c : Config Q Γ) : Prop :=
  ∃ ρ c', P.IsRunFrom c ρ c' ∧ runLabel ρ = [] ∧ P.final c'.1

/-- Evaluates the unique ending configuration of a valid transition sequence `ρ` starting from `c`
in any PDA (returns `c` if `ρ` is empty). -/
def evalRunConfig {Q α Γ : Type} (c : Config Q Γ) :
    List (PDATransition Q α Γ) → Config Q Γ
  | [] => c
  | τ :: ρ => evalRunConfig (τ.dst, τ.op.toPush ++ c.2.tail) ρ

/-- `evalRunConfig` computes the exact ending configuration of any valid `P.IsRunFrom c ρ c'`. -/
theorem evalRunConfig_eq_of_isRunFrom {Q α Γ : Type} {P : PDA Q α Γ}
    {c c' : Config Q Γ} {ρ : List (PDATransition Q α Γ)}
    (h : P.IsRunFrom c ρ c') : evalRunConfig c ρ = c' := by
  induction ρ generalizing c with
  | nil => exact h
  | cons τ ρ ih =>
      rcases h with ⟨c₁, hstep, hrest⟩
      rw [evalRunConfig, ← hstep.2.2.2]
      exact ih hrest

/-- `evalRunConfig` distributes over list append. -/
theorem evalRunConfig_append {Q α Γ : Type} (c : Config Q Γ)
    (ρ₁ ρ₂ : List (PDATransition Q α Γ)) :
    evalRunConfig c (ρ₁ ++ ρ₂) = evalRunConfig (evalRunConfig c ρ₁) ρ₂ := by
  induction ρ₁ generalizing c with
  | nil => rfl
  | cons τ ρ₁ ih => exact ih _

/-- Default fallback transition for total resolver definitions. -/
def defaultPDATrans {Q α Γ : Type} (q : Q) : PDATransition Q α Γ :=
  ⟨q, none, none, q, .keepBot⟩

/-- Explicit resolver for `dpdaToHDPDA P`: depends purely on the current configuration (determined
by `evalRunConfig`) and the next input letter `a`, advancing `ε`-transitions in `inl` to the
reading mode for `a` and firing the dummy `a`-transition in `inr` at the first reachable final
state (or immediately if no final state is `ε`-reachable). -/
noncomputable def dpdaToHDResolver {Q α Γ : Type} (P : PDA Q α Γ) :
    Resolver (DPDAToHDState Q α) α Γ := by
  classical
  intro ρ a
  let c := evalRunConfig (dpdaToHDPDA P).initConfig ρ
  match c.1 with
  | none => exact ⟨none, none, none, some (Sum.inl P.qI), .keepBot⟩
  | some (Sum.inl q) =>
      if hread : ∃ τ, P.trans τ ∧ τ.src = q ∧ τ.top = c.2.head? ∧ τ.lbl = some a then
        let τ := Classical.choose hread
        exact ⟨some (Sum.inl q), c.2.head?, none, some (Sum.inr (τ.dst, a)), τ.op⟩
      else if heps : ∃ τ, P.trans τ ∧ τ.src = q ∧ τ.top = c.2.head? ∧ τ.lbl = none then
        let τ := Classical.choose heps
        exact ⟨some (Sum.inl q), c.2.head?, none, some (Sum.inl τ.dst), τ.op⟩
      else
        exact defaultPDATrans none
  | some (Sum.inr (q, b)) =>
      if P.final q then
        exact ⟨some (Sum.inr (q, b)), c.2.head?, some b, some (Sum.inl q), StackOp.stay c.2.head?⟩
      else if hcan : P.CanEpsReachFinal (q, c.2) then
        if heps : ∃ τ, P.trans τ ∧ τ.src = q ∧ τ.top = c.2.head? ∧ τ.lbl = none then
          let τ := Classical.choose heps
          exact ⟨some (Sum.inr (q, b)), c.2.head?, none, some (Sum.inr (τ.dst, b)), τ.op⟩
        else
          exact defaultPDATrans none
      else
        exact ⟨some (Sum.inr (q, b)), c.2.head?, some b, some (Sum.inl q), StackOp.stay c.2.head?⟩

/-- Helper: lifting a purely `ε`-run prefix in `P` to `inl`-transitions in `dpdaToHDPDA P`,
following `dpdaToHDResolver P` when the next letter is `a`. -/
private theorem dpdaToHD_lift_inl_eps {Q α Γ : Type} {P : PDA Q α Γ}
    (hdet : P.IsDeterministic) {c_start c_end : Config Q Γ} {ρ_eps : List (PDATransition Q α Γ)}
    (hrun : P.IsRunFrom c_start ρ_eps c_end) (hlbl : runLabel ρ_eps = [])
    (ρ_pre : List (PDATransition (DPDAToHDState Q α) α Γ))
    (hpre : evalRunConfig (dpdaToHDPDA P).initConfig ρ_pre = (some (Sum.inl c_start.1), c_start.2))
    (a : α) :
    ∃ ρ_lift : List (PDATransition (DPDAToHDState Q α) α Γ),
      (dpdaToHDPDA P).IsRunFrom (some (Sum.inl c_start.1), c_start.2) ρ_lift
        (some (Sum.inl c_end.1), c_end.2) ∧
      runLabel ρ_lift = [] ∧
      ∀ (k : ℕ) (hk : k < ρ_lift.length),
        ρ_lift[k]'hk = dpdaToHDResolver P (ρ_pre ++ ρ_lift.take k) a := by
  induction ρ_eps generalizing c_start ρ_pre with
  | nil =>
      simp only [PDA.isRunFrom_nil] at hrun
      subst hrun
      exact ⟨[], rfl, rfl, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | cons τ ρ_eps ih =>
      rcases hrun with ⟨c₁, hstep, hrest⟩
      have hτ_lbl : τ.lbl = none := by
        cases h : τ.lbl with
        | none => rfl
        | some b => simp [runLabel_cons_some _ _ b h] at hlbl
      have hrest_lbl : runLabel ρ_eps = [] := by
        simpa [runLabel_cons_none _ _ hτ_lbl] using hlbl
      let τ' : PDATransition (DPDAToHDState Q α) α Γ :=
        ⟨some (Sum.inl τ.src), τ.top, none, some (Sum.inl τ.dst), τ.op⟩
      have hstep' : (dpdaToHDPDA P).step (some (Sum.inl c_start.1), c_start.2) τ'
          (some (Sum.inl c₁.1), c₁.2) := by
        refine ⟨Or.inr (Or.inl ⟨τ, hstep.1, hτ_lbl, rfl⟩), by simp [τ', hstep.2.1],
          hstep.2.2.1, ?_⟩
        simp [τ', hstep.2.2.2]
      have hres0 : τ' = dpdaToHDResolver P ρ_pre a := by
        unfold dpdaToHDResolver
        dsimp only
        rw [hpre]
        dsimp only
        have hnoread : ¬ ∃ τ₁, P.trans τ₁ ∧ τ₁.src = c_start.1 ∧ τ₁.top = c_start.2.head? ∧
            τ₁.lbl = some a := by
          rintro ⟨τ₁, ht₁, hs₁, htop₁, hl₁⟩
          have hnone := hdet.2 τ τ₁ hstep.1 ht₁ (hstep.2.1.trans hs₁.symm)
            (hstep.2.2.1.trans htop₁.symm) hτ_lbl
          rw [hl₁] at hnone; cases hnone
        have heps : ∃ τ₁, P.trans τ₁ ∧ τ₁.src = c_start.1 ∧ τ₁.top = c_start.2.head? ∧
            τ₁.lbl = none := ⟨τ, hstep.1, hstep.2.1, hstep.2.2.1, hτ_lbl⟩
        simp only [hnoread, ↓reduceDIte, heps]
        have hch := Classical.choose_spec heps
        have hEq : Classical.choose heps = τ :=
          hdet.1 _ _ hch.1 hstep.1 (hch.2.1.trans hstep.2.1.symm)
            (hch.2.2.1.trans hstep.2.2.1.symm) (hch.2.2.2.trans hτ_lbl.symm)
        simp [τ', hEq, hstep.2.1, hstep.2.2.1]
      have hpre₁ : evalRunConfig (dpdaToHDPDA P).initConfig (ρ_pre ++ [τ']) =
          (some (Sum.inl c₁.1), c₁.2) := by
        rw [evalRunConfig_append, hpre, evalRunConfig, evalRunConfig]
        have := hstep'.2.2.2
        simpa using this.symm
      rcases ih hrest hrest_lbl (ρ_pre ++ [τ']) hpre₁ with ⟨ρ_lift, hrun', hlbl', hres'⟩
      refine ⟨τ' :: ρ_lift, ⟨(some (Sum.inl c₁.1), c₁.2), hstep', hrun'⟩,
        by simp [τ', hlbl'], ?_⟩
      intro k hk
      cases k with
      | zero => simpa using hres0
      | succ k' =>
          have h1 := hres' k' (Nat.lt_of_succ_lt_succ hk)
          simpa [List.append_assoc] using h1

/-- Helper: in a DPDA, if `P.CanEpsReachFinal c`, then there is a shortest `ε`-run from `c` to a
final state `c_f` visiting no final state strictly before `c_f`, and this run lifts to
`inr (·, a)`-transitions followed by the dummy `a`-transition, all following `dpdaToHDResolver P`. -/
private theorem dpdaToHD_inr_to_final {Q α Γ : Type} {P : PDA Q α Γ}
    (hdet : P.IsDeterministic) {c : Config Q Γ} (hcan : P.CanEpsReachFinal c)
    (a : α) (ρ_pre : List (PDATransition (DPDAToHDState Q α) α Γ))
    (hpre : evalRunConfig (dpdaToHDPDA P).initConfig ρ_pre = (some (Sum.inr (c.1, a)), c.2)) :
    ∃ (ρ_e : List (PDATransition Q α Γ)) (c_f : Config Q Γ)
      (ρ_lift : List (PDATransition (DPDAToHDState Q α) α Γ)),
      P.IsRunFrom c ρ_e c_f ∧ runLabel ρ_e = [] ∧ P.final c_f.1 ∧
      (dpdaToHDPDA P).IsRunFrom (some (Sum.inr (c.1, a)), c.2) ρ_lift
        (some (Sum.inl c_f.1), c_f.2) ∧
      NoTrailingEps ρ_lift ∧ runLabel ρ_lift = [a] ∧
      ∀ (k : ℕ) (hk : k < ρ_lift.length),
        ρ_lift[k]'hk = dpdaToHDResolver P (ρ_pre ++ ρ_lift.take k) a := by
  classical
  have hex : ∃ n, ∃ ρ_e c_f, ρ_e.length = n ∧ P.IsRunFrom c ρ_e c_f ∧
      runLabel ρ_e = [] ∧ P.final c_f.1 := by
    rcases hcan with ⟨ρ_e, c_f, hr, hl, hf⟩
    exact ⟨ρ_e.length, ρ_e, c_f, rfl, hr, hl, hf⟩
  let n := Nat.find hex
  have hn_spec := Nat.find_spec hex
  have haux : ∀ m, ∀ (c₀ : Config Q Γ) (ρ_p : List (PDATransition (DPDAToHDState Q α) α Γ)),
      evalRunConfig (dpdaToHDPDA P).initConfig ρ_p = (some (Sum.inr (c₀.1, a)), c₀.2) →
      (∃ ρ_e c_f, ρ_e.length = m ∧ P.IsRunFrom c₀ ρ_e c_f ∧ runLabel ρ_e = [] ∧ P.final c_f.1) →
      ∃ (ρ_e : List (PDATransition Q α Γ)) (c_f : Config Q Γ)
        (ρ_lift : List (PDATransition (DPDAToHDState Q α) α Γ)),
        P.IsRunFrom c₀ ρ_e c_f ∧ runLabel ρ_e = [] ∧ P.final c_f.1 ∧
        (dpdaToHDPDA P).IsRunFrom (some (Sum.inr (c₀.1, a)), c₀.2) ρ_lift
          (some (Sum.inl c_f.1), c_f.2) ∧
        NoTrailingEps ρ_lift ∧ runLabel ρ_lift = [a] ∧
        ∀ (k : ℕ) (hk : k < ρ_lift.length),
          ρ_lift[k]'hk = dpdaToHDResolver P (ρ_p ++ ρ_lift.take k) a := by
    intro m
    induction m with
    | zero =>
        intro c₀ ρ_p hp ⟨ρ_e, c_f, hlen, hrun, _, hfin⟩
        have hnil : ρ_e = [] := List.eq_nil_of_length_eq_zero hlen
        subst hnil
        simp only [PDA.isRunFrom_nil] at hrun
        subst hrun
        let τ_d : PDATransition (DPDAToHDState Q α) α Γ :=
          ⟨some (Sum.inr (c₀.1, a)), c₀.2.head?, some a, some (Sum.inl c₀.1),
            StackOp.stay c₀.2.head?⟩
        have hstep_d : (dpdaToHDPDA P).step (some (Sum.inr (c₀.1, a)), c₀.2) τ_d
            (some (Sum.inl c₀.1), c₀.2) := by
          refine ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨c₀.1, c₀.2.head?, a, rfl⟩))),
            rfl, rfl, ?_⟩
          simp [τ_d]
        have hres0 : τ_d = dpdaToHDResolver P ρ_p a := by
          unfold dpdaToHDResolver
          dsimp only
          rw [hp]
          simp [hfin, τ_d]
        refine ⟨[], c₀, [τ_d], rfl, rfl, hfin,
          (PDA.isRunFrom_singleton _ _ _ _).mpr hstep_d,
          by simpa using noTrailingEps_append_some [] τ_d a rfl,
          by simp [τ_d], ?_⟩
        intro k hk
        have hk0 : k = 0 := by simpa using hk
        subst hk0
        simpa using hres0
    | succ m ih =>
        intro c₀ ρ_p hp ⟨ρ_e, c_f, hlen, hrun, hlbl, hfin⟩
        by_cases hf0 : P.final c₀.1
        · let τ_d : PDATransition (DPDAToHDState Q α) α Γ :=
            ⟨some (Sum.inr (c₀.1, a)), c₀.2.head?, some a, some (Sum.inl c₀.1),
              StackOp.stay c₀.2.head?⟩
          have hstep_d : (dpdaToHDPDA P).step (some (Sum.inr (c₀.1, a)), c₀.2) τ_d
              (some (Sum.inl c₀.1), c₀.2) := by
            refine ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨c₀.1, c₀.2.head?, a, rfl⟩))),
              rfl, rfl, ?_⟩
            simp [τ_d]
          have hres0 : τ_d = dpdaToHDResolver P ρ_p a := by
            unfold dpdaToHDResolver; dsimp only; rw [hp]; simp [hf0, τ_d]
          refine ⟨[], c₀, [τ_d], rfl, rfl, hf0,
            (PDA.isRunFrom_singleton _ _ _ _).mpr hstep_d,
            by simpa using noTrailingEps_append_some [] τ_d a rfl,
            by simp [τ_d], ?_⟩
          intro k hk
          have hk0 : k = 0 := by simpa using hk
          subst hk0; simpa using hres0
        · cases ρ_e with
          | nil => simp at hlen
          | cons τ ρ_e' =>
              rcases hrun with ⟨c₁, hstep, hrest⟩
              have hτ_lbl : τ.lbl = none := by
                cases h : τ.lbl with
                | none => rfl
                | some b => simp [runLabel_cons_some _ _ b h] at hlbl
              have hrest_lbl : runLabel ρ_e' = [] := by
                simpa [runLabel_cons_none _ _ hτ_lbl] using hlbl
              let τ' : PDATransition (DPDAToHDState Q α) α Γ :=
                ⟨some (Sum.inr (τ.src, a)), τ.top, none, some (Sum.inr (τ.dst, a)), τ.op⟩
              have hstep' : (dpdaToHDPDA P).step (some (Sum.inr (c₀.1, a)), c₀.2) τ'
                  (some (Sum.inr (c₁.1, a)), c₁.2) := by
                refine ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨τ, a, hstep.1, hτ_lbl, rfl⟩))),
                  by simp [τ', hstep.2.1], hstep.2.2.1, ?_⟩
                simp [τ', hstep.2.2.2]
              have hres0 : τ' = dpdaToHDResolver P ρ_p a := by
                unfold dpdaToHDResolver; dsimp only; rw [hp]; dsimp only
                have hcan0 : P.CanEpsReachFinal c₀ :=
                  ⟨τ :: ρ_e', c_f, ⟨c₁, hstep, hrest⟩, hlbl, hfin⟩
                have heps0 : ∃ τ₁, P.trans τ₁ ∧ τ₁.src = c₀.1 ∧ τ₁.top = c₀.2.head? ∧
                    τ₁.lbl = none := ⟨τ, hstep.1, hstep.2.1, hstep.2.2.1, hτ_lbl⟩
                simp only [hf0, hcan0, ↓reduceDIte, heps0]
                have hch := Classical.choose_spec heps0
                have hEq : Classical.choose heps0 = τ :=
                  hdet.1 _ _ hch.1 hstep.1 (hch.2.1.trans hstep.2.1.symm)
                    (hch.2.2.1.trans hstep.2.2.1.symm) (hch.2.2.2.trans hτ_lbl.symm)
                simp [τ', hEq, hstep.2.1, hstep.2.2.1]
              have hp₁ : evalRunConfig (dpdaToHDPDA P).initConfig (ρ_p ++ [τ']) =
                  (some (Sum.inr (c₁.1, a)), c₁.2) := by
                rw [evalRunConfig_append, hp, evalRunConfig, evalRunConfig]
                simpa using hstep'.2.2.2.symm
              rcases ih c₁ (ρ_p ++ [τ']) hp₁
                ⟨ρ_e', c_f, by simpa using hlen, hrest, hrest_lbl, hfin⟩ with
                ⟨ρ_e₁, c_f₁, ρ_lift, hre₁, hle₁, hfe₁, hrl₁, hnte₁, hll₁, hres₁⟩
              have hlift_ne : ρ_lift ≠ [] := by
                intro hnil; rw [hnil] at hll₁; simp at hll₁
              have hnte' : NoTrailingEps (τ' :: ρ_lift) := by
                intro τ_last hlast
                cases hrl : ρ_lift with
                | nil => exact absurd hrl hlift_ne
                | cons _ _ =>
                    rw [hrl, List.getLast?_cons_cons] at hlast
                    exact hnte₁ τ_last (hrl ▸ hlast)
              refine ⟨τ :: ρ_e₁, c_f₁, τ' :: ρ_lift,
                ⟨c₁, hstep, hre₁⟩, by simp [hτ_lbl, hle₁], hfe₁,
                ⟨(some (Sum.inr (c₁.1, a)), c₁.2), hstep', hrl₁⟩,
                hnte', by simp [τ', hll₁], ?_⟩
              intro k hk
              cases k with
              | zero => simpa using hres0
              | succ k' =>
                  have h1 := hres₁ k' (Nat.lt_of_succ_lt_succ hk)
                  simpa [List.append_assoc] using h1
  exact haux n c ρ_pre hpre hn_spec

/-- Helper: in a DPDA, if `P` has a purely `ε`-run `ρ₁` from `c` to `c₁` and ANY run `ρ₂` from `c`
to `c₂` processing a nonempty word `w ≠ []`, then `ρ₁` is a prefix of `ρ₂` (because `c₂` is only
reached after leaving the `ε`-chain at a reading mode, which terminates the deterministic
`ε`-chain). -/
private theorem dpda_eps_prefix_of_nonempty_run {Q α Γ : Type} {P : PDA Q α Γ}
    (hdet : P.IsDeterministic) {c c₁ c₂ : Config Q Γ} {ρ₁ ρ₂ : List (PDATransition Q α Γ)}
    (h₁ : P.IsRunFrom c ρ₁ c₁) (hl₁ : runLabel ρ₁ = [])
    (h₂ : P.IsRunFrom c ρ₂ c₂) (hl₂ : runLabel ρ₂ ≠ []) :
    ∃ ρ_rem, ρ₂ = ρ₁ ++ ρ_rem ∧ P.IsRunFrom c₁ ρ_rem c₂ ∧ runLabel ρ_rem = runLabel ρ₂ := by
  induction ρ₁ generalizing c ρ₂ with
  | nil =>
      simp only [PDA.isRunFrom_nil] at h₁
      subst h₁
      exact ⟨ρ₂, rfl, h₂, rfl⟩
  | cons τ₁ ρ₁ ih =>
      rcases h₁ with ⟨c₁', hs₁, hr₁⟩
      have hτ₁ : τ₁.lbl = none := by
        cases h : τ₁.lbl with
        | none => rfl
        | some b => simp [runLabel_cons_some _ _ b h] at hl₁
      have hl₁' : runLabel ρ₁ = [] := by simpa [runLabel_cons_none _ _ hτ₁] using hl₁
      cases ρ₂ with
      | nil => simp at hl₂
      | cons τ₂ ρ₂' =>
          rcases h₂ with ⟨c₂', hs₂, hr₂⟩
          rcases hdet.eps_eq_of_step hs₁ hs₂ hτ₁ with ⟨rfl, rfl⟩
          have hl₂' : runLabel ρ₂' ≠ [] := by simpa [runLabel_cons_none _ _ hτ₁] using hl₂
          rcases ih hr₁ hl₁' hr₂ hl₂' with ⟨ρ_rem, hrem_eq, hrem_run, hrem_lbl⟩
          refine ⟨ρ_rem, by simp [hrem_eq], hrem_run, ?_⟩
          simpa [runLabel_cons_none _ _ hτ₁] using hrem_lbl

/-- Decomposes a run of `P` on `a :: w` into an `ε`-prefix, a single `a`-transition, and
the remaining run on `w`. -/
theorem pda_split_first_letter {Q α Γ : Type} {P : PDA Q α Γ}
    {c c_end : Config Q Γ} {ρ : List (PDATransition Q α Γ)} {a : α} {w : List α}
    (hrun : P.IsRunFrom c ρ c_end) (hlbl : runLabel ρ = a :: w) :
    ∃ ρ_e τ_a ρ_rest c_r c_d,
      ρ = ρ_e ++ τ_a :: ρ_rest ∧
      P.IsRunFrom c ρ_e c_r ∧ runLabel ρ_e = [] ∧
      P.step c_r τ_a c_d ∧ τ_a.lbl = some a ∧
      P.IsRunFrom c_d ρ_rest c_end ∧ runLabel ρ_rest = w := by
  induction ρ generalizing c with
  | nil => simp at hlbl
  | cons τ ρ ih =>
      rcases hrun with ⟨c₁, hstep, hrest⟩
      cases hτ : τ.lbl with
      | none =>
          have hlbl' : runLabel ρ = a :: w := by simpa [runLabel_cons_none _ _ hτ] using hlbl
          rcases ih hrest hlbl' with ⟨ρ_e, τ_a, ρ_rest, c_r, c_d, hρ, hre, hle, hsa, hla, hrr, hlr⟩
          exact ⟨τ :: ρ_e, τ_a, ρ_rest, c_r, c_d, by simp [hρ], ⟨c₁, hstep, hre⟩,
            by simp [hτ, hle], hsa, hla, hrr, hlr⟩
      | some b =>
          rw [runLabel_cons_some _ _ b hτ] at hlbl
          injection hlbl with hba hw
          subst hba
          exact ⟨[], τ, ρ, c, c₁, rfl, rfl, rfl, hstep, hτ, hrest, hw⟩

/-- Helper: inductive step lifting a nonempty accepting run of a DPDA `P` on `w` into a valid
resolver-following run of `dpdaToHDPDA P` with no trailing `ε`-transitions. -/
private theorem dpdaToHD_complete_nonempty {Q α Γ : Type} {P : PDA Q α Γ}
    (hdet : P.IsDeterministic) :
    ∀ (w : List α), w ≠ [] →
      ∀ (c_cur c_fin : Config Q Γ) (ρ_rem : List (PDATransition Q α Γ))
        (w_pre : List α) (ρ_pre : List (PDATransition (DPDAToHDState Q α) α Γ)),
      P.IsRunFrom c_cur ρ_rem c_fin → runLabel ρ_rem = w → P.final c_fin.1 →
      (dpdaToHDPDA P).IsRun ρ_pre (some (Sum.inl c_cur.1), c_cur.2) →
      runLabel ρ_pre = w_pre →
      (∀ (k : ℕ) (hk : k < ρ_pre.length) (b : α),
        (w_pre ++ w)[(runLabel (ρ_pre.take k)).length]? = some b →
        ρ_pre[k]'hk = dpdaToHDResolver P (ρ_pre.take k) b) →
      ∃ ρ_full c_end,
        (dpdaToHDPDA P).IsRun ρ_full c_end ∧
        (dpdaToHDPDA P).final c_end.1 ∧
        FollowsResolver (dpdaToHDResolver P) (w_pre ++ w) ρ_full := by
  intro w
  induction w with
  | nil => intro hne; exact absurd rfl hne
  | cons a rest ih =>
      intro _ c_cur c_fin ρ_rem w_pre ρ_pre hrem hlbl hfin hpre_run hpre_lbl hpre_res
      rcases pda_split_first_letter hrem hlbl with
        ⟨ρ_e, τ_a, ρ_tail, c_r, c_d, _, hre, hle, hsa, hla, hrt, hlt⟩
      have hpre_eval : evalRunConfig (dpdaToHDPDA P).initConfig ρ_pre =
          (some (Sum.inl c_cur.1), c_cur.2) := evalRunConfig_eq_of_isRunFrom hpre_run
      -- Step 1: lift `ρ_e` via `inl` `ε`-transitions
      rcases dpdaToHD_lift_inl_eps hdet hre hle ρ_pre hpre_eval a with
        ⟨ρ_lift_e, hrun_le, hlbl_le, hres_le⟩
      -- Step 2: guess-and-store `a` via `τ_g`
      let τ_g : PDATransition (DPDAToHDState Q α) α Γ :=
        ⟨some (Sum.inl τ_a.src), τ_a.top, none, some (Sum.inr (τ_a.dst, a)), τ_a.op⟩
      have hstep_g : (dpdaToHDPDA P).step (some (Sum.inl c_r.1), c_r.2) τ_g
          (some (Sum.inr (c_d.1, a)), c_d.2) := by
        refine ⟨Or.inr (Or.inr (Or.inl ⟨τ_a, a, hsa.1, hla, rfl⟩)),
          by simp [τ_g, hsa.2.1], hsa.2.2.1, ?_⟩
        simp [τ_g, hsa.2.2.2]
      have hrun_mid : (dpdaToHDPDA P).IsRun (ρ_pre ++ ρ_lift_e) (some (Sum.inl c_r.1), c_r.2) := by
        rw [PDA.IsRun, PDA.isRunFrom_append]
        exact ⟨_, hpre_run, hrun_le⟩
      have heval_mid : evalRunConfig (dpdaToHDPDA P).initConfig (ρ_pre ++ ρ_lift_e) =
          (some (Sum.inl c_r.1), c_r.2) := evalRunConfig_eq_of_isRunFrom hrun_mid
      have hres_g : τ_g = dpdaToHDResolver P (ρ_pre ++ ρ_lift_e) a := by
        unfold dpdaToHDResolver; dsimp only; rw [heval_mid]; dsimp only
        have hread : ∃ τ₁, P.trans τ₁ ∧ τ₁.src = c_r.1 ∧ τ₁.top = c_r.2.head? ∧
            τ₁.lbl = some a := ⟨τ_a, hsa.1, hsa.2.1, hsa.2.2.1, hla⟩
        simp only [hread, ↓reduceDIte]
        have hch := Classical.choose_spec hread
        have hEq : Classical.choose hread = τ_a :=
          hdet.1 _ _ hch.1 hsa.1 (hch.2.1.trans hsa.2.1.symm)
            (hch.2.2.1.trans hsa.2.2.1.symm) (hch.2.2.2.trans hla.symm)
        simp [τ_g, hEq, hsa.2.1, hsa.2.2.1]
      let ρ_before_inr := ρ_pre ++ ρ_lift_e ++ [τ_g]
      have hrun_before_inr : (dpdaToHDPDA P).IsRun ρ_before_inr
          (some (Sum.inr (c_d.1, a)), c_d.2) := by
        rw [PDA.IsRun, PDA.isRunFrom_append]
        exact ⟨_, hrun_mid, (PDA.isRunFrom_singleton _ _ _ _).mpr hstep_g⟩
      have hlbl_before_inr : runLabel ρ_before_inr = w_pre := by
        simp [ρ_before_inr, hpre_lbl, hlbl_le, τ_g]
      have heval_before_inr : evalRunConfig (dpdaToHDPDA P).initConfig ρ_before_inr =
          (some (Sum.inr (c_d.1, a)), c_d.2) := evalRunConfig_eq_of_isRunFrom hrun_before_inr
      have hres_before_inr : ∀ (k : ℕ) (hk : k < ρ_before_inr.length) (b : α),
          (w_pre ++ a :: rest)[(runLabel (ρ_before_inr.take k)).length]? = some b →
          ρ_before_inr[k]'hk = dpdaToHDResolver P (ρ_before_inr.take k) b := by
        intro k hk b hb
        by_cases h1 : k < ρ_pre.length
        · have htk : ρ_before_inr.take k = ρ_pre.take k := by
            simp only [ρ_before_inr, List.append_assoc, List.take_append_of_le_length (le_of_lt h1)]
          have hget : ρ_before_inr[k]'hk = ρ_pre[k]'h1 := by
            simp only [ρ_before_inr, List.append_assoc, List.getElem_append_left h1]
          rw [hget, htk]
          exact hpre_res k h1 b (htk ▸ hb)
        · by_cases h2 : k < (ρ_pre ++ ρ_lift_e).length
          · let k' := k - ρ_pre.length
            have hk' : k' < ρ_lift_e.length := by simp at h2; omega
            have htk : ρ_before_inr.take k = ρ_pre ++ ρ_lift_e.take k' := by
              have hle : k ≤ (ρ_pre ++ ρ_lift_e).length := le_of_lt h2
              rw [show ρ_before_inr.take k = (ρ_pre ++ ρ_lift_e).take k from
                List.take_append_of_le_length hle]
              rw [List.take_append, List.take_of_length_le (by omega)]
            have hlen_lbl : (runLabel (ρ_before_inr.take k)).length = w_pre.length := by
              rw [htk, runLabel_append, hpre_lbl]
              have hsub : runLabel (ρ_lift_e.take k') = [] := by
                have hsp := List.take_append_drop k' ρ_lift_e
                have := congrArg runLabel hsp
                rw [runLabel_append, hlbl_le] at this
                exact (List.append_eq_nil_iff.mp this).1
              simp [hsub]
            have hba : b = a := by
              rw [hlen_lbl] at hb
              have hget_a : (w_pre ++ a :: rest)[w_pre.length]? = some a := by simp
              rw [hget_a] at hb
              exact (Option.some.inj hb).symm
            subst hba
            have hget : ρ_before_inr[k]'hk = ρ_lift_e[k']'hk' := by
              have h1' : ρ_before_inr[k]'hk = (ρ_pre ++ ρ_lift_e)[k]'h2 :=
                List.getElem_append_left h2
              rw [h1', List.getElem_append_right (by omega)]
            rw [hget, htk]
            exact hres_le k' hk'
          · have hk_eq : k = (ρ_pre ++ ρ_lift_e).length := by
              simp only [ρ_before_inr, List.length_append, List.length_singleton] at hk h2 ⊢
              omega
            have htk : ρ_before_inr.take k = ρ_pre ++ ρ_lift_e := by
              rw [hk_eq]; exact List.take_left
            have hlen_lbl : (runLabel (ρ_before_inr.take k)).length = w_pre.length := by
              simp [htk, hpre_lbl, hlbl_le]
            have hba : b = a := by
              rw [hlen_lbl] at hb
              have hget_a : (w_pre ++ a :: rest)[w_pre.length]? = some a := by simp
              rw [hget_a] at hb
              exact (Option.some.inj hb).symm
            subst hba
            have hget : ρ_before_inr[k]'hk = τ_g := by
              simp [ρ_before_inr, hk_eq]
            rw [hget, htk]
            exact hres_g
      -- Step 3: branch on whether `rest` is empty or nonempty
      cases rest with
      | nil =>
          -- `a` is the final letter: `c_d` can `ε`-reach `c_fin` (final!)
          have hcan : P.CanEpsReachFinal c_d := ⟨ρ_tail, c_fin, hrt, hlt, hfin⟩
          rcases dpdaToHD_inr_to_final hdet hcan a ρ_before_inr heval_before_inr with
            ⟨_, c_f, ρ_inr, _, _, hff, hrun_inr, hnte_inr, hlbl_inr, hres_inr⟩
          let ρ_full := ρ_before_inr ++ ρ_inr
          have hrun_full : (dpdaToHDPDA P).IsRun ρ_full (some (Sum.inl c_f.1), c_f.2) := by
            rw [PDA.IsRun, PDA.isRunFrom_append]
            exact ⟨_, hrun_before_inr, hrun_inr⟩
          have hne_inr : ρ_inr ≠ [] := by
            intro hnil; rw [hnil] at hlbl_inr; simp at hlbl_inr
          have hnte_full : NoTrailingEps ρ_full := by
            intro τ_l hlast
            rw [List.getLast?_append_of_ne_nil _ hne_inr] at hlast
            exact hnte_inr τ_l hlast
          have hlbl_full : runLabel ρ_full = w_pre ++ [a] := by
            simp [ρ_full, hlbl_before_inr, hlbl_inr]
          refine ⟨ρ_full, (some (Sum.inl c_f.1), c_f.2), hrun_full, hff,
            hnte_full, hlbl_full, ?_⟩
          intro k hk b hb
          by_cases h1 : k < ρ_before_inr.length
          · have htk : ρ_full.take k = ρ_before_inr.take k :=
              List.take_append_of_le_length (le_of_lt h1)
            have hget : ρ_full[k]'hk = ρ_before_inr[k]'h1 := List.getElem_append_left h1
            rw [hget, htk]
            exact hres_before_inr k h1 b (htk ▸ hb)
          · let k' := k - ρ_before_inr.length
            have hk' : k' < ρ_inr.length := by
              simp only [ρ_full, List.length_append] at hk; omega
            have htk : ρ_full.take k = ρ_before_inr ++ ρ_inr.take k' := by
              rw [List.take_append, List.take_of_length_le (by omega)]
            have hlt_lbl : (runLabel (ρ_inr.take k')).length < [a].length := by
              rw [← hlbl_inr]
              exact runLabel_take_lt_of_noTrailingEps hnte_inr hk'
            have hzero : (runLabel (ρ_inr.take k')).length = 0 := by
              simp only [List.length_singleton] at hlt_lbl; omega
            have hlen_lbl : (runLabel (ρ_full.take k)).length = w_pre.length := by
              simp [htk, hlbl_before_inr, hzero]
            have hba : b = a := by
              rw [hlen_lbl] at hb
              have hget_a : (w_pre ++ [a])[w_pre.length]? = some a := by simp
              rw [hget_a] at hb
              exact (Option.some.inj hb).symm
            subst hba
            have hget : ρ_full[k]'hk = ρ_inr[k']'hk' :=
              List.getElem_append_right (by omega)
            rw [hget, htk]
            exact hres_inr k' hk'
      | cons a₂ rest₂ =>
          -- `rest = a₂ :: rest₂` is nonempty! Split on whether `c_d` can `ε`-reach a final state.
          by_cases hcan : P.CanEpsReachFinal c_d
          · rcases dpdaToHD_inr_to_final hdet hcan a ρ_before_inr heval_before_inr with
              ⟨ρ_e_fin, c_f, ρ_inr, hre_fin, hle_fin, _, hrun_inr, hnte_inr, hlbl_inr, hres_inr⟩
            -- Since `ρ_tail` processes `a₂ :: rest₂ ≠ []`, `ρ_e_fin` is a prefix of `ρ_tail`!
            have hne_tail : runLabel ρ_tail ≠ [] := by rw [hlt]; simp
            rcases dpda_eps_prefix_of_nonempty_run hdet hre_fin hle_fin hrt hne_tail with
              ⟨ρ_next, _, hrun_next, hlbl_next⟩
            let ρ_next_pre := ρ_before_inr ++ ρ_inr
            have hrun_next_pre : (dpdaToHDPDA P).IsRun ρ_next_pre
                (some (Sum.inl c_f.1), c_f.2) := by
              rw [PDA.IsRun, PDA.isRunFrom_append]
              exact ⟨_, hrun_before_inr, hrun_inr⟩
            have hlbl_next_pre : runLabel ρ_next_pre = w_pre ++ [a] := by
              simp [ρ_next_pre, hlbl_before_inr, hlbl_inr]
            have hres_next_pre : ∀ (k : ℕ) (hk : k < ρ_next_pre.length) (b : α),
                ((w_pre ++ [a]) ++ a₂ :: rest₂)[(runLabel (ρ_next_pre.take k)).length]? = some b →
                ρ_next_pre[k]'hk = dpdaToHDResolver P (ρ_next_pre.take k) b := by
              intro k hk b hb
              have hwa : (w_pre ++ [a]) ++ a₂ :: rest₂ = w_pre ++ a :: a₂ :: rest₂ := by
                simp [List.append_assoc]
              rw [hwa] at hb
              by_cases h1 : k < ρ_before_inr.length
              · have htk : ρ_next_pre.take k = ρ_before_inr.take k :=
                  List.take_append_of_le_length (le_of_lt h1)
                have hget : ρ_next_pre[k]'hk = ρ_before_inr[k]'h1 :=
                  List.getElem_append_left h1
                rw [hget, htk]
                exact hres_before_inr k h1 b (htk ▸ hb)
              · let k' := k - ρ_before_inr.length
                have hk' : k' < ρ_inr.length := by
                  simp only [ρ_next_pre, List.length_append] at hk; omega
                have htk : ρ_next_pre.take k = ρ_before_inr ++ ρ_inr.take k' := by
                  rw [List.take_append, List.take_of_length_le (by omega)]
                have hlt_lbl : (runLabel (ρ_inr.take k')).length < [a].length := by
                  rw [← hlbl_inr]
                  exact runLabel_take_lt_of_noTrailingEps hnte_inr hk'
                have hzero : (runLabel (ρ_inr.take k')).length = 0 := by
                  simp only [List.length_singleton] at hlt_lbl; omega
                have hlen_lbl : (runLabel (ρ_next_pre.take k)).length = w_pre.length := by
                  simp [htk, hlbl_before_inr, hzero]
                have hba : b = a := by
                  rw [hlen_lbl] at hb
                  have hget_a : (w_pre ++ a :: a₂ :: rest₂)[w_pre.length]? = some a := by simp
                  rw [hget_a] at hb
                  exact (Option.some.inj hb).symm
                subst hba
                have hget : ρ_next_pre[k]'hk = ρ_inr[k']'hk' :=
                  List.getElem_append_right (by omega)
                rw [hget, htk]
                exact hres_inr k' hk'
            have hih := ih (List.cons_ne_nil a₂ rest₂) c_f c_fin ρ_next (w_pre ++ [a])
              ρ_next_pre hrun_next (by rw [hlbl_next, hlt]) hfin hrun_next_pre hlbl_next_pre
              hres_next_pre
            simpa [List.append_assoc] using hih
          · -- `¬ P.CanEpsReachFinal c_d`: fire dummy `a`-transition immediately!
            have hnf : ¬ P.final c_d.1 := fun hf => hcan ⟨[], c_d, rfl, rfl, hf⟩
            let τ_d : PDATransition (DPDAToHDState Q α) α Γ :=
              ⟨some (Sum.inr (c_d.1, a)), c_d.2.head?, some a, some (Sum.inl c_d.1),
                StackOp.stay c_d.2.head?⟩
            have hstep_d : (dpdaToHDPDA P).step (some (Sum.inr (c_d.1, a)), c_d.2) τ_d
                (some (Sum.inl c_d.1), c_d.2) := by
              refine ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨c_d.1, c_d.2.head?, a, rfl⟩))),
                rfl, rfl, ?_⟩
              simp [τ_d]
            have hres_d : τ_d = dpdaToHDResolver P ρ_before_inr a := by
              unfold dpdaToHDResolver; dsimp only; rw [heval_before_inr]; dsimp only
              simp only [hnf, hcan, ↓reduceDIte, τ_d]
            let ρ_next_pre := ρ_before_inr ++ [τ_d]
            have hrun_next_pre : (dpdaToHDPDA P).IsRun ρ_next_pre
                (some (Sum.inl c_d.1), c_d.2) := by
              rw [PDA.IsRun, PDA.isRunFrom_append]
              exact ⟨_, hrun_before_inr, (PDA.isRunFrom_singleton _ _ _ _).mpr hstep_d⟩
            have hlbl_next_pre : runLabel ρ_next_pre = w_pre ++ [a] := by
              simp [ρ_next_pre, hlbl_before_inr, τ_d]
            have hres_next_pre : ∀ (k : ℕ) (hk : k < ρ_next_pre.length) (b : α),
                ((w_pre ++ [a]) ++ a₂ :: rest₂)[(runLabel (ρ_next_pre.take k)).length]? = some b →
                ρ_next_pre[k]'hk = dpdaToHDResolver P (ρ_next_pre.take k) b := by
              intro k hk b hb
              have hwa : (w_pre ++ [a]) ++ a₂ :: rest₂ = w_pre ++ a :: a₂ :: rest₂ := by
                simp [List.append_assoc]
              rw [hwa] at hb
              by_cases h1 : k < ρ_before_inr.length
              · have htk : ρ_next_pre.take k = ρ_before_inr.take k :=
                  List.take_append_of_le_length (le_of_lt h1)
                have hget : ρ_next_pre[k]'hk = ρ_before_inr[k]'h1 :=
                  List.getElem_append_left h1
                rw [hget, htk]
                exact hres_before_inr k h1 b (htk ▸ hb)
              · have hk_eq : k = ρ_before_inr.length := by simp [ρ_next_pre] at hk; omega
                have htk : ρ_next_pre.take k = ρ_before_inr := by simp [ρ_next_pre, hk_eq]
                have hlen_lbl : (runLabel (ρ_next_pre.take k)).length = w_pre.length := by
                  simp [htk, hlbl_before_inr]
                have hba : b = a := by
                  rw [hlen_lbl] at hb
                  have hget_a : (w_pre ++ a :: a₂ :: rest₂)[w_pre.length]? = some a := by simp
                  rw [hget_a] at hb
                  exact (Option.some.inj hb).symm
                subst hba
                have hget : ρ_next_pre[k]'hk = τ_d := by simp [ρ_next_pre, hk_eq]
                rw [hget, htk]
                exact hres_d
            have hih := ih (List.cons_ne_nil a₂ rest₂) c_d c_fin ρ_tail (w_pre ++ [a])
              ρ_next_pre hrt hlt hfin hrun_next_pre hlbl_next_pre hres_next_pre
            simpa [List.append_assoc] using hih

/-- `dpdaToHDPDA P` is history-deterministic and recognizes the exact same language as `P`
whenever `P` is a DPDA. -/
theorem dpdaToHDPDA_spec {Q α Γ : Type} {P : PDA Q α Γ} (hdet : P.IsDeterministic) :
    (dpdaToHDPDA P).IsHD ∧ ∀ w, (dpdaToHDPDA P).Accepts w ↔ P.Accepts w := by
  have hcomplete : ∀ w, P.Accepts w →
      ∃ ρ c_end, (dpdaToHDPDA P).IsRun ρ c_end ∧ (dpdaToHDPDA P).final c_end.1 ∧
        FollowsResolver (dpdaToHDResolver P) w ρ := by
    intro w hw
    cases w with
    | nil =>
        exact ⟨[], (none, []), rfl, hw, followsResolver_nil _⟩
    | cons a rest =>
        rcases hw with ⟨ρ, c_fin, hrun, hlbl, hfin⟩
        let τ₀ : PDATransition (DPDAToHDState Q α) α Γ :=
          ⟨none, none, none, some (Sum.inl P.qI), .keepBot⟩
        have hstep₀ : (dpdaToHDPDA P).step (dpdaToHDPDA P).initConfig τ₀
            (some (Sum.inl P.qI), []) :=
          ⟨Or.inl rfl, rfl, rfl, rfl⟩
        have hres₀ : ∀ b : α, τ₀ = dpdaToHDResolver P [] b := by
          intro b; unfold dpdaToHDResolver; rfl
        have hpre_res : ∀ (k : ℕ) (hk : k < ([τ₀]).length) (b : α),
            ([] ++ a :: rest)[(runLabel ([τ₀].take k)).length]? = some b →
            ([τ₀])[k]'hk = dpdaToHDResolver P ([τ₀].take k) b := by
          intro k hk b _
          have hk0 : k = 0 := by simpa using hk
          subst hk0
          simpa using hres₀ b
        have := dpdaToHD_complete_nonempty hdet (a :: rest) (List.cons_ne_nil a rest)
          P.initConfig c_fin ρ [] [τ₀] hrun hlbl hfin
          ((PDA.isRunFrom_singleton _ _ _ _).mpr hstep₀) (by simp [τ₀]) hpre_res
        simpa using this
  have hiff : ∀ w, (dpdaToHDPDA P).Accepts w ↔ P.Accepts w := by
    intro w
    constructor
    · exact dpdaToHDPDA_accepts_imp P w
    · intro hw
      rcases hcomplete w hw with ⟨ρ, c_end, hrun, hfin, hfol⟩
      exact ⟨ρ, c_end, hrun, hfol.2.1, hfin⟩
  refine ⟨⟨dpdaToHDResolver P, ?_⟩, hiff⟩
  intro w hw
  exact hcomplete w ((hiff w).mp hw)

/-- **`Lemma 3.1` (`DCFL ⊆ HD-CFL`, GJLZ24):** Every deterministic context-free language is
recognized by a finite history-deterministic pushdown automaton. -/
theorem gjlz24_lemma_3_1_dcfl_subset_hdcfl {α : Type} [Fintype α] [DecidableEq α]
    {L : List α → Prop} (h : IsDCFL L) : IsHDCFL L := by
  rcases h with ⟨Q, Γ, hFQ, hDQ, hFG, hDG, P, hdet, hL⟩
  obtain ⟨hhd, hiff⟩ := dpdaToHDPDA_spec hdet
  exact ⟨DPDAToHDState Q α, Γ, inferInstance, inferInstance, hFG, hDG,
    dpdaToHDPDA P, hhd, fun w => (hiff w).trans (hL w)⟩


/-- Converts an optional input symbol to a 0- or 1-element terminal list. -/
def optToList {α : Type} : Option α → List α
  | none => []
  | some a => [a]

/-- Unfolding `runLabel (τ :: ρ)` uniformly across `ε`- and `Σ`-transitions. -/
theorem runLabel_cons_eq {Q α Γ : Type} (τ : PDATransition Q α Γ)
    (ρ : List (PDATransition Q α Γ)) :
    runLabel (τ :: ρ) = optToList τ.lbl ++ runLabel ρ := by
  cases h : τ.lbl <;> simp [runLabel, optToList, h]

/-! ## Section 3: Empty-Stack PDA-to-CFG (`Q ∪ {f}`, `[GJLZ24-E1]`) and CFG Bridges -/

/-- Nonterminal triple `(p, X, q)` with `p, q ∈ Option Q` (`none` = fresh empty-stack final state
`f`, `some q` = state `q ∈ Q`) and `X ∈ Option Γ` (`none` = `⊥`, `some Y` = `Y ∈ Γ`). -/
abbrev PDACFGVar (Q Γ : Type) := Option Q × Option Γ × Option Q

/-- Cardinality of `PDACFGVar Q Γ` is `(|Q| + 1)² · (|Γ| + 1)`. -/
theorem card_pdaCFGVar (Q Γ : Type) [Fintype Q] [Fintype Γ] :
    Fintype.card (PDACFGVar Q Γ) = (Fintype.card Q + 1) ^ 2 * (Fintype.card Γ + 1) := by
  simp only [PDACFGVar, Fintype.card_prod, Fintype.card_option, sq]
  rw [Nat.mul_left_comm, Nat.mul_comm (Fintype.card Γ + 1), Nat.mul_assoc]

/-- Optional terminal prefix list `[.tm a]` for `some a` and `[]` for `none`. -/
def optTmSym {N α : Type} : Option α → List (Ogden68.Sym N α)
  | none => []
  | some a => [.tm a]

/-- Production rules generated by a single PDA transition `τ`, quantifying intermediate states
over ALL `q₁, q₂ ∈ Q ∪ {f}` (`Option Q`, repairing `[GJLZ24-E1]`). Every rule has RHS length
at most `3`. -/
noncomputable def pdaTransToRules {Q α Γ : Type} [Fintype Q] (τ : PDATransition Q α Γ) :
    List (PDACFGVar Q Γ × List (Ogden68.Sym (PDACFGVar Q Γ) α)) :=
  let pre := optTmSym (N := PDACFGVar Q Γ) τ.lbl
  let allQ : List (Option Q) := (Finset.univ : Finset (Option Q)).toList
  match τ.op with
  | .pop => [((some τ.src, τ.top, some τ.dst), pre)]
  | .keepBot => allQ.map (fun q₁ => ((some τ.src, none, q₁), pre ++ [Sym.nt (some τ.dst, none, q₁)]))
  | .rep Y => allQ.map (fun q₁ => ((some τ.src, τ.top, q₁), pre ++ [Sym.nt (some τ.dst, some Y, q₁)]))
  | .pushBot Z =>
      allQ.flatMap (fun q₁ => allQ.map (fun q₂ =>
        ((some τ.src, none, q₂),
          pre ++ [Sym.nt (some τ.dst, some Z, q₁), Sym.nt (q₁, none, q₂)])))
  | .push Z Y =>
      allQ.flatMap (fun q₁ => allQ.map (fun q₂ =>
        ((some τ.src, τ.top, q₂),
          pre ++ [Sym.nt (some τ.dst, some Z, q₁), Sym.nt (q₁, some Y, q₂)])))

/-- Empty-stack PDA-to-`OgdenCFG` construction (`Claim 5.4` & `CFL` bridge) with start variable
`(some P.qI, none, none)` and RHS length at most `3`. -/
noncomputable def pdaToOgdenCFG {Q α Γ : Type}
    [Fintype Q] [Fintype α] [Fintype Γ] (P : PDA Q α Γ) :
    OgdenCFG (PDACFGVar Q Γ) α := by
  classical
  let transRules : List (PDACFGVar Q Γ × List (Sym (PDACFGVar Q Γ) α)) :=
    (Finset.univ : Finset (PDATransition Q α Γ)).toList.flatMap
      (fun τ => if P.trans τ then pdaTransToRules τ else [])
  let enterRules : List (PDACFGVar Q Γ × List (Sym (PDACFGVar Q Γ) α)) :=
    (Finset.univ : Finset (Q × Option Γ)).toList.flatMap
      (fun p => if P.final p.1 then [((some p.1, p.2, none), [Sym.nt (none, p.2, none)])] else [])
  let popFRules : List (PDACFGVar Q Γ × List (Sym (PDACFGVar Q Γ) α)) :=
    (Finset.univ : Finset (Option Γ)).toList.map
      (fun X => ((none, X, none), ([] : List (Sym (PDACFGVar Q Γ) α))))
  exact ⟨(some P.qI, none, none), transRules ++ enterRules ++ popFRules⟩

/-- Every production rule of `pdaToOgdenCFG P` has right-hand-side length at most `3`. -/
theorem pdaToOgdenCFG_rhs_len_le_three {Q α Γ : Type} [Fintype Q] [Fintype α] [Fintype Γ]
    (P : PDA Q α Γ) {A : PDACFGVar Q Γ} {rhs : List (Ogden68.Sym (PDACFGVar Q Γ) α)}
    (hr : (A, rhs) ∈ (pdaToOgdenCFG P).rules) : rhs.length ≤ 3 := by
  classical
  unfold pdaToOgdenCFG at hr
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, Finset.mem_toList,
    Finset.mem_univ, true_and] at hr
  rcases hr with (⟨τ, hτ⟩ | ⟨p, hp⟩) | ⟨X, hX⟩
  · split_ifs at hτ with htr
    · unfold pdaTransToRules at hτ
      cases hop : τ.op with
      | pop =>
          simp only [hop, List.mem_singleton, Prod.mk.injEq] at hτ
          rw [hτ.2]; cases τ.lbl <;> simp [optTmSym]
      | keepBot =>
          simp only [hop, List.mem_map, Prod.mk.injEq] at hτ
          rcases hτ with ⟨_, _, _, h2⟩
          rw [← h2]; cases τ.lbl <;> simp [optTmSym]
      | rep Y =>
          simp only [hop, List.mem_map, Prod.mk.injEq] at hτ
          rcases hτ with ⟨_, _, _, h2⟩
          rw [← h2]; cases τ.lbl <;> simp [optTmSym]
      | pushBot Z =>
          simp only [hop, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hτ
          rcases hτ with ⟨_, _, _, _, _, h2⟩
          rw [← h2]; cases τ.lbl <;> simp [optTmSym]
      | push Z Y =>
          simp only [hop, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hτ
          rcases hτ with ⟨_, _, _, _, _, h2⟩
          rw [← h2]; cases τ.lbl <;> simp [optTmSym]
    · cases hτ
  · split_ifs at hp with hf
    · simp only [List.mem_singleton, Prod.mk.injEq] at hp; rw [hp.2]; simp
    · cases hp
  · injection hX with _ h2; rw [← h2]; simp

/-- Helper predicate for `pdaToOgdenCFG` soundness: exact PDA operational semantics of triple
`(p, X, q)` yielding word `w`. -/
private def TripleSem {Q α Γ : Type} (P : PDA Q α Γ) :
    PDACFGVar Q Γ → List α → Prop
  | (none, _, q), w => q = none ∧ w = []
  | (some p, some X, some q), w =>
      ∃ ρ, P.IsRunFrom (p, [X]) ρ (q, []) ∧ runLabel ρ = w ∧
        ∀ k, k < ρ.length → ∀ c_k, P.IsRunFrom (p, [X]) (ρ.take k) c_k → c_k.2 ≠ []
  | (some _, none, some _), _ => False
  | (some p, some X, none), w =>
      ∃ ρ q_f s_f, P.IsRunFrom (p, [X]) ρ (q_f, s_f) ∧ runLabel ρ = w ∧ P.final q_f ∧
        ∀ k, k ≤ ρ.length → ∀ c_k, P.IsRunFrom (p, [X]) (ρ.take k) c_k → c_k.2 ≠ []
  | (some p, none, none), w =>
      ∃ ρ q_f s_f, P.IsRunFrom (p, []) ρ (q_f, s_f) ∧ runLabel ρ = w ∧ P.final q_f

/-- Lifting a strict-pop run `(p, [X]) → (q, [])` over any base stack `base`. -/
private theorem popRun_lift {Q α Γ : Type} {P : PDA Q α Γ} {p q : Q} {X : Γ}
    {ρ : List (PDATransition Q α Γ)}
    (hrun : P.IsRunFrom (p, [X]) ρ (q, []))
    (hne : ∀ k, k < ρ.length → ∀ c_k, P.IsRunFrom (p, [X]) (ρ.take k) c_k → c_k.2 ≠ [])
    (base : List Γ) :
    P.IsRunFrom (p, X :: base) ρ (q, base) ∧
      (base ≠ [] → ∀ k, k ≤ ρ.length → ∀ c_k,
        P.IsRunFrom (p, X :: base) (ρ.take k) c_k → c_k.2 ≠ []) := by
  have hne_cons : ρ ≠ [] := by
    intro hnil; subst hnil; simp at hrun
  let ρ_init := ρ.dropLast
  let τ := ρ.getLast hne_cons
  have hsp : ρ_init ++ [τ] = ρ := List.dropLast_append_getLast hne_cons
  have hrun_sp : P.IsRunFrom (p, [X]) (ρ_init ++ [τ]) (q, []) := hsp ▸ hrun
  rw [PDA.isRunFrom_append] at hrun_sp
  rcases hrun_sp with ⟨c_last, hri, hrl⟩
  have hst := (PDA.isRunFrom_singleton _ _ _ _).mp hrl
  have hne_i : ∀ k, k ≤ ρ_init.length → ∀ c_k,
      P.IsRunFrom (p, [X]) (ρ_init.take k) c_k → c_k.2 ≠ [] := by
    intro k hk c_k hck
    have hlt : k < ρ.length := by
      have := congrArg List.length hsp; simp at this; omega
    have htk : ρ.take k = ρ_init.take k := by
      rw [← hsp, List.take_append_of_le_length hk]
    exact hne k hlt c_k (htk.symm ▸ hck)
  have hcl_ne : c_last.2 ≠ [] := hne_i ρ_init.length (le_refl _) c_last (by simpa using hri)
  have hri_lift := P.isRunFrom_stack_lift hri hne_i base
  cases hcl : c_last.2 with
  | nil => exact absurd hcl hcl_ne
  | cons Y rest =>
      have hst_eq : τ.op.toPush ++ rest = [] := by
        have := congrArg Prod.snd hst.2.2.2; simpa [hcl] using this
      have hpush_nil : τ.op.toPush = [] := (List.append_eq_nil_iff.mp hst_eq).1
      have hrest_nil : rest = [] := (List.append_eq_nil_iff.mp hst_eq).2
      subst hrest_nil
      have hst_lift : P.step (c_last.1, [Y] ++ base) τ (q, base) := by
        refine ⟨hst.1, hst.2.1, by simpa [hcl] using hst.2.2.1, ?_⟩
        have hqeq : q = τ.dst := by
          have := congrArg Prod.fst hst.2.2.2; exact this
        simp [hqeq, hpush_nil]
      have hfull : P.IsRunFrom (p, X :: base) ρ (q, base) := by
        rw [← hsp, PDA.isRunFrom_append]
        exact ⟨(c_last.1, [Y] ++ base), by simpa [hcl] using hri_lift,
          (PDA.isRunFrom_singleton _ _ _ _).mpr hst_lift⟩
      refine ⟨hfull, fun hbase k hk c_k hck => ?_⟩
      rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · have hkle : k ≤ ρ_init.length := by
          have := congrArg List.length hsp; simp at this; omega
        have htk : ρ.take k = ρ_init.take k := by
          rw [← hsp, List.take_append_of_le_length hkle]
        rw [htk] at hck
        rcases P.isRunFrom_take hri k with ⟨d_k, hdk, _⟩
        have hdk_lift := P.isRunFrom_stack_lift hdk (fun j hj e he => by
          have hjk : j ≤ k := by rw [List.length_take_of_le hkle] at hj; exact hj
          have htk2 : (ρ_init.take k).take j = ρ_init.take j := by
            rw [List.take_take, Nat.min_eq_left hjk]
          exact hne_i j (le_trans hjk hkle) e (htk2 ▸ he)) base
        have heq := P.isRunFrom_unique_end hck (by simpa using hdk_lift)
        rw [heq]; simp [hbase]
      · have heq := P.isRunFrom_unique_end (by simpa using hck) hfull
        rw [heq]; exact hbase

/-- Soundness of `pdaToOgdenCFG`: every valid parse tree rooted at a nonterminal `(p, X, q)`
satisfies `TripleSem P (p, X, q) t.yield`. -/
private theorem pdaToOgdenCFG_sound {Q α Γ : Type} [Fintype Q] [Fintype α] [Fintype Γ]
    (P : PDA Q α Γ) :
    ∀ t : RawTree (PDACFGVar Q Γ) α, t.Valid (pdaToOgdenCFG P) →
      ∀ v, t.rootSym = .nt v → TripleSem P v t.yield := by
  classical
  refine RawTree.ind
    (P := fun t => t.Valid (pdaToOgdenCFG P) → ∀ v, t.rootSym = .nt v → TripleSem P v t.yield)
    (fun a _ v hv => by cases hv) ?_
  intro A cs ih hval v hv
  simp only [RawTree.rootSym, Sym.nt.injEq] at hv; subst hv
  simp only [RawTree.Valid] at hval
  rcases hval with ⟨hrule, hcs⟩
  have hchild : ∀ c ∈ cs, ∀ w, c.rootSym = .nt w → TripleSem P w c.yield :=
    fun c hc => ih c hc (hcs c hc)
  have hpre_split : ∀ (lbl : Option α) (rest : List (Sym (PDACFGVar Q Γ) α)),
      cs.map RawTree.rootSym = optTmSym lbl ++ rest →
      ∃ cs_r : List (RawTree (PDACFGVar Q Γ) α),
        cs.map RawTree.rootSym = optTmSym lbl ++ cs_r.map RawTree.rootSym ∧
        cs_r.map RawTree.rootSym = rest ∧
        (∀ c ∈ cs_r, c ∈ cs) ∧
        (RawTree.node A cs).yield = optToList lbl ++ (cs_r.map RawTree.yield).flatten := by
    intro lbl rest hmap
    cases lbl with
    | none => exact ⟨cs, by simp [optTmSym], by simpa [optTmSym] using hmap,
        fun _ hc => hc, by simp [RawTree.yield, optToList]⟩
    | some a =>
        cases cs with
        | nil => simp [optTmSym] at hmap
        | cons c0 ct =>
            simp only [optTmSym, List.singleton_append, List.map_cons, List.cons.injEq] at hmap
            cases c0 with
            | node _ _ => simp [RawTree.rootSym] at hmap
            | leaf b =>
                simp only [RawTree.rootSym, Sym.tm.injEq] at hmap
                rcases hmap with ⟨hb, hm2⟩; subst hb
                exact ⟨ct, by simp [optTmSym, RawTree.rootSym, hm2], hm2,
                  fun _ hc => List.mem_cons_of_mem _ hc, by simp [RawTree.yield, optToList]⟩
  unfold pdaToOgdenCFG at hrule
  simp only [List.mem_append, List.mem_flatMap, List.mem_map, Finset.mem_toList,
    Finset.mem_univ, true_and] at hrule
  rcases hrule with (⟨τ, hτ⟩ | ⟨p, hp⟩) | ⟨X, hX⟩
  · split_ifs at hτ with htr
    · have hwf := P.wf τ htr
      unfold pdaTransToRules at hτ
      cases hop : τ.op with
      | pop =>
          simp only [hop, List.mem_singleton, Prod.mk.injEq] at hτ
          rcases hτ with ⟨hA, hmap⟩; subst hA
          cases htop : τ.top with
          | none => rw [htop, hop] at hwf; exact False.elim hwf
          | some X =>
              rcases hpre_split τ.lbl [] (by simpa using hmap) with
                ⟨cs_r, _, hrmap, _, hy⟩
              have hnil : cs_r = [] := List.eq_nil_of_map_eq_nil hrmap
              subst hnil
              have hst : P.step (τ.src, [X]) τ (τ.dst, []) :=
                ⟨htr, rfl, by simp [htop], by simp [hop, StackOp.toPush]⟩
              refine ⟨[τ], (PDA.isRunFrom_singleton _ _ _ _).mpr hst, ?_, ?_⟩
              · rw [← htop, hy, runLabel_cons_eq]; simp
              · intro k hk c_k hck
                have hk0 : k = 0 := by simpa using hk
                subst hk0; simp only [List.take_zero, PDA.isRunFrom_nil] at hck
                rw [← hck]; simp
      | keepBot =>
          simp only [hop, List.mem_map, Prod.mk.injEq] at hτ
          rcases hτ with ⟨q₁, _, hA, hmap⟩; subst hA
          cases htop : τ.top with
          | some _ => rw [htop, hop] at hwf; exact False.elim hwf
          | none =>
              rcases hpre_split τ.lbl [.nt (some τ.dst, none, q₁)] (by simpa using hmap.symm) with
                ⟨cs_r, _, hrmap, hmem, hy⟩
              cases cs_r with
              | nil => simp at hrmap
              | cons c1 ct =>
                  simp only [List.map_cons, List.cons.injEq] at hrmap
                  have hct : ct = [] := List.eq_nil_of_map_eq_nil hrmap.2
                  subst hct
                  have hc1 := hchild c1 (hmem c1 List.mem_cons_self) _ hrmap.1
                  have hst : P.step (τ.src, []) τ (τ.dst, []) :=
                    ⟨htr, rfl, by simp [htop], by simp [hop, StackOp.toPush]⟩
                  cases q₁ with
                  | some q₁' => exact False.elim hc1
                  | none =>
                      rcases hc1 with ⟨ρ₁, q_f, s_f, hr₁, hl₁, hf₁⟩
                      refine ⟨τ :: ρ₁, q_f, s_f, ⟨(τ.dst, []), hst, hr₁⟩, ?_, hf₁⟩
                      rw [hy, runLabel_cons_eq]; simp [hl₁]
      | rep Y =>
          simp only [hop, List.mem_map, Prod.mk.injEq] at hτ
          rcases hτ with ⟨q₁, _, hA, hmap⟩; subst hA
          cases htop : τ.top with
          | none => rw [htop, hop] at hwf; exact False.elim hwf
          | some X =>
              rcases hpre_split τ.lbl [.nt (some τ.dst, some Y, q₁)] (by simpa using hmap.symm) with
                ⟨cs_r, _, hrmap, hmem, hy⟩
              cases cs_r with
              | nil => simp at hrmap
              | cons c1 ct =>
                  simp only [List.map_cons, List.cons.injEq] at hrmap
                  have hct : ct = [] := List.eq_nil_of_map_eq_nil hrmap.2
                  subst hct
                  have hc1 := hchild c1 (hmem c1 List.mem_cons_self) _ hrmap.1
                  have hst : P.step (τ.src, [X]) τ (τ.dst, [Y]) :=
                    ⟨htr, rfl, by simp [htop], by simp [hop, StackOp.toPush]⟩
                  cases q₁ with
                  | some q₁' =>
                      rcases hc1 with ⟨ρ₁, hr₁, hl₁, hne₁⟩
                      refine ⟨τ :: ρ₁, ⟨(τ.dst, [Y]), hst, hr₁⟩, ?_, ?_⟩
                      · rw [← htop, hy, runLabel_cons_eq]; simp [hl₁]
                      · intro k hk c_k hck
                        cases k with
                        | zero => simp only [List.take_zero, PDA.isRunFrom_nil] at hck; rw [← hck]; simp
                        | succ k' =>
                            rcases hck with ⟨c₁, hst₁, hr₁'⟩
                            have heq := P.isRunFrom_unique_end ((PDA.isRunFrom_singleton _ _ _ _).mpr hst₁)
                              ((PDA.isRunFrom_singleton _ _ _ _).mpr hst)
                            subst heq
                            exact hne₁ k' (Nat.lt_of_succ_lt_succ hk) c_k hr₁'
                  | none =>
                      rcases hc1 with ⟨ρ₁, q_f, s_f, hr₁, hl₁, hf₁, hne₁⟩
                      refine ⟨τ :: ρ₁, q_f, s_f, ⟨(τ.dst, [Y]), hst, hr₁⟩, ?_, hf₁, ?_⟩
                      · rw [← htop, hy, runLabel_cons_eq]; simp [hl₁]
                      · intro k hk c_k hck
                        cases k with
                        | zero => simp only [List.take_zero, PDA.isRunFrom_nil] at hck; rw [← hck]; simp
                        | succ k' =>
                            rcases hck with ⟨c₁, hst₁, hr₁'⟩
                            have heq := P.isRunFrom_unique_end ((PDA.isRunFrom_singleton _ _ _ _).mpr hst₁)
                              ((PDA.isRunFrom_singleton _ _ _ _).mpr hst)
                            subst heq
                            exact hne₁ k' (Nat.le_of_succ_le_succ hk) c_k hr₁'
      | pushBot Z =>
          simp only [hop, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hτ
          rcases hτ with ⟨q₁, _, q₂, _, hA, hmap⟩; subst hA
          cases htop : τ.top with
          | some _ => rw [htop, hop] at hwf; exact False.elim hwf
          | none =>
              rcases hpre_split τ.lbl [.nt (some τ.dst, some Z, q₁), .nt (q₁, none, q₂)]
                (by simpa using hmap.symm) with ⟨cs_r, _, hrmap, hmem, hy⟩
              rcases cs_r with _ | ⟨c1, _ | ⟨c2, ct⟩⟩
              · simp at hrmap
              · simp at hrmap
              · simp only [List.map_cons, List.cons.injEq] at hrmap
                have hct : ct = [] := List.eq_nil_of_map_eq_nil hrmap.2.2
                subst hct
                have hc1 := hchild c1 (hmem c1 List.mem_cons_self) _ hrmap.1
                have hc2 := hchild c2 (hmem c2 (List.mem_cons_of_mem _ List.mem_cons_self)) _ hrmap.2.1
                have hst : P.step (τ.src, []) τ (τ.dst, [Z]) :=
                  ⟨htr, rfl, by simp [htop], by simp [hop, StackOp.toPush]⟩
                cases q₁ with
                | none =>
                    rcases hc2 with ⟨rfl, hc2nil⟩
                    rcases hc1 with ⟨ρ₁, q_f, s_f, hr₁, hl₁, hf₁, _⟩
                    refine ⟨τ :: ρ₁, q_f, s_f, ⟨(τ.dst, [Z]), hst, hr₁⟩, ?_, hf₁⟩
                    rw [hy, runLabel_cons_eq]; simp [hc2nil, hl₁]
                | some r =>
                    cases q₂ with
                    | some q₂' => exact False.elim hc2
                    | none =>
                        rcases hc1 with ⟨ρ₁, hr₁, hl₁, _⟩
                        rcases hc2 with ⟨ρ₂, q_f, s_f, hr₂, hl₂, hf₂⟩
                        refine ⟨τ :: (ρ₁ ++ ρ₂), q_f, s_f,
                          ⟨(τ.dst, [Z]), hst, (PDA.isRunFrom_append _ _ _ _ _).mpr ⟨(r, []), hr₁, hr₂⟩⟩,
                          ?_, hf₂⟩
                        rw [hy, runLabel_cons_eq]; simp [hl₁, hl₂]
      | push Z Y =>
          simp only [hop, List.mem_flatMap, List.mem_map, Prod.mk.injEq] at hτ
          rcases hτ with ⟨q₁, _, q₂, _, hA, hmap⟩; subst hA
          cases htop : τ.top with
          | none => rw [htop, hop] at hwf; exact False.elim hwf
          | some X =>
              rcases hpre_split τ.lbl [.nt (some τ.dst, some Z, q₁), .nt (q₁, some Y, q₂)]
                (by simpa using hmap.symm) with ⟨cs_r, _, hrmap, hmem, hy⟩
              rcases cs_r with _ | ⟨c1, _ | ⟨c2, ct⟩⟩
              · simp at hrmap
              · simp at hrmap
              · simp only [List.map_cons, List.cons.injEq] at hrmap
                have hct : ct = [] := List.eq_nil_of_map_eq_nil hrmap.2.2
                subst hct
                have hc1 := hchild c1 (hmem c1 List.mem_cons_self) _ hrmap.1
                have hc2 := hchild c2 (hmem c2 (List.mem_cons_of_mem _ List.mem_cons_self)) _ hrmap.2.1
                have hst : P.step (τ.src, [X]) τ (τ.dst, [Z, Y]) :=
                  ⟨htr, rfl, by simp [htop], by simp [hop, StackOp.toPush]⟩
                cases q₁ with
                | none =>
                    rcases hc2 with ⟨rfl, hc2nil⟩
                    rcases hc1 with ⟨ρ₁, q_f, s_f, hr₁, hl₁, hf₁, hne₁⟩
                    have hr₁_lift := P.isRunFrom_stack_lift hr₁ hne₁ [Y]
                    refine ⟨τ :: ρ₁, q_f, s_f ++ [Y], ⟨(τ.dst, [Z, Y]), hst, hr₁_lift⟩, ?_, hf₁, ?_⟩
                    · rw [← htop, hy, runLabel_cons_eq]; simp [hc2nil, hl₁]
                    · intro k hk c_k hck
                      cases k with
                      | zero => simp only [List.take_zero, PDA.isRunFrom_nil] at hck; rw [← hck]; simp
                      | succ k' =>
                          rcases hck with ⟨c₁, hst₁, hr₁'⟩
                          have heq := P.isRunFrom_unique_end ((PDA.isRunFrom_singleton _ _ _ _).mpr hst₁)
                            ((PDA.isRunFrom_singleton _ _ _ _).mpr hst)
                          subst heq
                          have hk'le : k' ≤ ρ₁.length := Nat.le_of_succ_le_succ hk
                          rcases P.isRunFrom_take hr₁ k' with ⟨d_k, hdk, _⟩
                          have hdk_lift := P.isRunFrom_stack_lift hdk (fun j hj e he => by
                            have hjk : j ≤ k' := by rw [List.length_take_of_le hk'le] at hj; exact hj
                            have htk : (ρ₁.take k').take j = ρ₁.take j := by
                              rw [List.take_take, Nat.min_eq_left hjk]
                            exact hne₁ j (le_trans hjk hk'le) e (htk ▸ he)) [Y]
                          have heq2 := P.isRunFrom_unique_end hr₁' hdk_lift
                          rw [heq2]; simp
                | some r =>
                    rcases hc1 with ⟨ρ₁, hr₁, hl₁, hne₁⟩
                    rcases popRun_lift hr₁ hne₁ [Y] with ⟨hr₁_lift, hne₁_lift⟩
                    cases q₂ with
                    | some q₂' =>
                        rcases hc2 with ⟨ρ₂, hr₂, hl₂, hne₂⟩
                        refine ⟨τ :: (ρ₁ ++ ρ₂),
                          ⟨(τ.dst, [Z, Y]), hst, (PDA.isRunFrom_append _ _ _ _ _).mpr ⟨(r, [Y]), hr₁_lift, hr₂⟩⟩,
                          ?_, ?_⟩
                        · rw [← htop, hy, runLabel_cons_eq]; simp [hl₁, hl₂]
                        · intro k hk c_k hck
                          cases k with
                          | zero => simp only [List.take_zero, PDA.isRunFrom_nil] at hck; rw [← hck]; simp
                          | succ k' =>
                              rcases hck with ⟨c₁, hst₁, hr'⟩
                              have heq := P.isRunFrom_unique_end ((PDA.isRunFrom_singleton _ _ _ _).mpr hst₁)
                                ((PDA.isRunFrom_singleton _ _ _ _).mpr hst)
                              subst heq
                              by_cases hk1 : k' ≤ ρ₁.length
                              · rw [List.take_append_of_le_length hk1] at hr'
                                exact hne₁_lift (List.cons_ne_nil Y []) k' hk1 c_k hr'
                              · rw [List.take_append, List.take_of_length_le (by omega),
                                  PDA.isRunFrom_append] at hr'
                                rcases hr' with ⟨cm, hcm, hr2'⟩
                                have heqm := P.isRunFrom_unique_end hcm hr₁_lift
                                subst heqm
                                have hlt2 : k' - ρ₁.length < ρ₂.length := by simp at hk; omega
                                exact hne₂ (k' - ρ₁.length) hlt2 c_k hr2'
                    | none =>
                        rcases hc2 with ⟨ρ₂, q_f, s_f, hr₂, hl₂, hf₂, hne₂⟩
                        refine ⟨τ :: (ρ₁ ++ ρ₂), q_f, s_f,
                          ⟨(τ.dst, [Z, Y]), hst, (PDA.isRunFrom_append _ _ _ _ _).mpr ⟨(r, [Y]), hr₁_lift, hr₂⟩⟩,
                          ?_, hf₂, ?_⟩
                        · rw [← htop, hy, runLabel_cons_eq]; simp [hl₁, hl₂]
                        · intro k hk c_k hck
                          cases k with
                          | zero => simp only [List.take_zero, PDA.isRunFrom_nil] at hck; rw [← hck]; simp
                          | succ k' =>
                              rcases hck with ⟨c₁, hst₁, hr'⟩
                              have heq := P.isRunFrom_unique_end ((PDA.isRunFrom_singleton _ _ _ _).mpr hst₁)
                                ((PDA.isRunFrom_singleton _ _ _ _).mpr hst)
                              subst heq
                              by_cases hk1 : k' ≤ ρ₁.length
                              · rw [List.take_append_of_le_length hk1] at hr'
                                exact hne₁_lift (List.cons_ne_nil Y []) k' hk1 c_k hr'
                              · rw [List.take_append, List.take_of_length_le (by omega),
                                  PDA.isRunFrom_append] at hr'
                                rcases hr' with ⟨cm, hcm, hr2'⟩
                                have heqm := P.isRunFrom_unique_end hcm hr₁_lift
                                subst heqm
                                have hle2 : k' - ρ₁.length ≤ ρ₂.length := by simp at hk; omega
                                exact hne₂ (k' - ρ₁.length) hle2 c_k hr2'
    · cases hτ
  · split_ifs at hp with hf
    · simp only [List.mem_singleton, Prod.mk.injEq] at hp
      rcases hp with ⟨hA, hmap⟩; subst hA
      cases cs with
      | nil => simp at hmap
      | cons c1 ct =>
          simp only [List.map_cons, List.cons.injEq] at hmap
          have hct : ct = [] := List.eq_nil_of_map_eq_nil hmap.2
          subst hct
          have hc1 := hchild c1 List.mem_cons_self _ hmap.1
          rcases hc1 with ⟨_, hc1nil⟩
          have hy : (RawTree.node (some p.1, p.2, none) [c1]).yield = [] := by
            simp [RawTree.yield, hc1nil]
          cases hp2 : p.2 with
          | none => exact ⟨[], p.1, [], rfl, by simp [← hp2, hy], hf⟩
          | some X =>
              refine ⟨[], p.1, [X], rfl, by simp [← hp2, hy], hf, ?_⟩
              intro k hk c_k hck
              have hk0 := Nat.eq_zero_of_le_zero hk; subst hk0
              simp only [List.take_zero, PDA.isRunFrom_nil] at hck; rw [← hck]; simp
    · cases hp
  · injection hX with hA hmap; subst hA
    have hnil : cs = [] := List.eq_nil_of_map_eq_nil hmap.symm
    subst hnil
    exact ⟨rfl, by simp [RawTree.yield]⟩

/-- Helper: build the optional terminal leaf list matching `optTmSym lbl`. -/
private def optTmTrees {N α : Type} : Option α → List (RawTree N α)
  | none => []
  | some a => [.leaf a]

/-- Helper: constructing a valid `pdaToOgdenCFG` tree for a transition rule. -/
private theorem pdaToOgdenCFG_mk_node {Q α Γ : Type} [Fintype Q] [Fintype α] [Fintype Γ]
    (P : PDA Q α Γ) {A : PDACFGVar Q Γ} {lbl : Option α} {kids : List (RawTree (PDACFGVar Q Γ) α)}
    (hr : (A, optTmSym lbl ++ kids.map RawTree.rootSym) ∈ (pdaToOgdenCFG P).rules)
    (hvalid : ∀ c ∈ kids, c.Valid (pdaToOgdenCFG P)) :
    ∃ t : RawTree (PDACFGVar Q Γ) α, t.Valid (pdaToOgdenCFG P) ∧ t.rootSym = .nt A ∧
      t.yield = optToList lbl ++ (kids.map RawTree.yield).flatten := by
  refine ⟨.node A (optTmTrees lbl ++ kids), ?_, rfl, ?_⟩
  · simp only [RawTree.Valid]
    constructor
    · have hmap : (optTmTrees (N := PDACFGVar Q Γ) lbl ++ kids).map RawTree.rootSym =
          optTmSym lbl ++ kids.map RawTree.rootSym := by
        cases lbl <;> simp [optTmTrees, optTmSym, RawTree.rootSym]
      rwa [hmap]
    · intro c hc
      rcases List.mem_append.mp hc with h1 | h2
      · cases lbl with
        | none => cases h1
        | some a =>
            simp only [optTmTrees, List.mem_singleton] at h1; subst h1; simp [RawTree.Valid]
      · exact hvalid c h2
  · cases lbl <;> simp [optTmTrees, optToList, RawTree.yield]

/-- Completeness of `pdaToOgdenCFG`: every valid `PopRun`, `AcceptAbove`, and `AcceptFromBot`
witnesses a valid parse tree of `pdaToOgdenCFG P` with the exact same yield. -/
private theorem pdaToOgdenCFG_complete {Q α Γ : Type} [Fintype Q] [Fintype α] [Fintype Γ]
    (P : PDA Q α Γ) :
    ∀ n : ℕ,
      (∀ p q X (ρ : List (PDATransition Q α Γ)), ρ.length ≤ n →
        P.IsRunFrom (p, [X]) ρ (q, []) →
        (∀ k, k < ρ.length → ∀ c_k, P.IsRunFrom (p, [X]) (ρ.take k) c_k → c_k.2 ≠ []) →
        ∃ t : RawTree (PDACFGVar Q Γ) α, t.Valid (pdaToOgdenCFG P) ∧
          t.rootSym = .nt (some p, some X, some q) ∧ t.yield = runLabel ρ) ∧
      (∀ p q_f X s_f (ρ : List (PDATransition Q α Γ)), ρ.length ≤ n →
        P.IsRunFrom (p, [X]) ρ (q_f, s_f) → P.final q_f →
        (∀ k, k ≤ ρ.length → ∀ c_k, P.IsRunFrom (p, [X]) (ρ.take k) c_k → c_k.2 ≠ []) →
        ∃ t : RawTree (PDACFGVar Q Γ) α, t.Valid (pdaToOgdenCFG P) ∧
          t.rootSym = .nt (some p, some X, none) ∧ t.yield = runLabel ρ) ∧
      (∀ p q_f s_f (ρ : List (PDATransition Q α Γ)), ρ.length ≤ n →
        P.IsRunFrom (p, []) ρ (q_f, s_f) → P.final q_f →
        ∃ t : RawTree (PDACFGVar Q Γ) α, t.Valid (pdaToOgdenCFG P) ∧
          t.rootSym = .nt (some p, none, none) ∧ t.yield = runLabel ρ) := by
  classical
  have hpopF : ∀ X : Option Γ, ∃ t : RawTree (PDACFGVar Q Γ) α,
      t.Valid (pdaToOgdenCFG P) ∧ t.rootSym = .nt (none, X, none) ∧ t.yield = [] := by
    intro X
    refine ⟨.node (none, X, none) [], ?_, rfl, by simp [RawTree.yield]⟩
    simp only [RawTree.Valid]
    refine ⟨?_, fun _ h => by cases h⟩
    unfold pdaToOgdenCFG; simp
  have henterF : ∀ (p : Q) (X : Option Γ), P.final p → ∃ t : RawTree (PDACFGVar Q Γ) α,
      t.Valid (pdaToOgdenCFG P) ∧ t.rootSym = .nt (some p, X, none) ∧ t.yield = [] := by
    intro p X hf
    rcases hpopF X with ⟨tf, hvf, hrf, hyf⟩
    refine ⟨.node (some p, X, none) [tf], ?_, rfl, by simp [RawTree.yield, hyf]⟩
    simp only [RawTree.Valid]
    refine ⟨?_, fun c hc => by simp only [List.mem_singleton] at hc; rwa [hc]⟩
    unfold pdaToOgdenCFG
    simp only [List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and]
    left; right; refine ⟨(p, X), ?_⟩; simp [hf, hrf]
  have htr_mem : ∀ τ, P.trans τ → ∀ r ∈ pdaTransToRules τ, r ∈ (pdaToOgdenCFG P).rules := by
    intro τ htr r hr
    unfold pdaToOgdenCFG
    simp only [List.mem_append, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and]
    left; left; exact ⟨τ, by simpa [htr] using hr⟩
  intro n
  induction n with
  | zero =>
      refine ⟨?_, ?_, ?_⟩
      · intro p q X ρ hlen hrun _
        have hnil := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
        subst hnil; simp at hrun
      · intro p q_f X s_f ρ hlen hrun hf _
        have hnil := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
        subst hnil; simp only [PDA.isRunFrom_nil, Prod.mk.injEq] at hrun
        rw [← hrun.1] at hf; exact henterF p (some X) hf
      · intro p q_f s_f ρ hlen hrun hf
        have hnil := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
        subst hnil; simp only [PDA.isRunFrom_nil, Prod.mk.injEq] at hrun
        rw [← hrun.1] at hf; exact henterF p none hf
  | succ n ih =>
      rcases ih with ⟨ihPop, ihAbv, ihBot⟩
      -- Helper: first index where stack length drops below `k_min`
      have hsplit_hit : ∀ {q₁ q₂ : Q} {Z : Γ} {base s₂ : List Γ} {ρ' : List (PDATransition Q α Γ)},
          P.IsRunFrom (q₁, Z :: base) ρ' (q₂, s₂) →
          (∀ k, k ≤ ρ'.length → ∀ c_k, P.IsRunFrom (q₁, Z :: base) (ρ'.take k) c_k →
            base.length + 1 ≤ c_k.2.length) ∨
          (∃ k r, k ≤ ρ'.length ∧
            P.IsRunFrom (q₁, [Z]) (ρ'.take k) (r, []) ∧
            (∀ j, j < k → ∀ d_j, P.IsRunFrom (q₁, [Z]) ((ρ'.take k).take j) d_j → d_j.2 ≠ []) ∧
            P.IsRunFrom (r, base) (ρ'.drop k) (q₂, s₂)) := by
        intro q₁ q₂ Z base s₂ ρ' hrun'
        by_cases hall : ∀ k, k ≤ ρ'.length → ∀ c_k,
            P.IsRunFrom (q₁, Z :: base) (ρ'.take k) c_k → base.length + 1 ≤ c_k.2.length
        · exact Or.inl hall
        · right
          push Not at hall
          have hex : ∃ k, k ≤ ρ'.length ∧ ∃ c_k,
              P.IsRunFrom (q₁, Z :: base) (ρ'.take k) c_k ∧ c_k.2.length ≤ base.length := by
            rcases hall with ⟨k, hk, c_k, hck, hlt⟩
            exact ⟨k, hk, c_k, hck, Nat.le_of_lt_succ hlt⟩
          let k := Nat.find hex
          rcases Nat.find_spec hex with ⟨hk_le, c_k, hck, hck_len⟩
          have hmin_lt : ∀ j, j < k → ∀ c_j,
              P.IsRunFrom (q₁, Z :: base) (ρ'.take j) c_j → base.length + 1 ≤ c_j.2.length := by
            intro j hj c_j hcj
            by_contra hlt
            exact Nat.find_min hex hj ⟨le_trans (le_of_lt hj) hk_le, c_j, hcj, by omega⟩
          have hk_pos : 0 < k := by
            by_contra h0
            have hk0 : k = 0 := by omega
            dsimp only [k] at hk0
            rw [hk0] at hck; simp only [List.take_zero, PDA.isRunFrom_nil] at hck
            rw [← hck] at hck_len; simp at hck_len
          let k₁ := k - 1
          have hk_eq : k = k₁ + 1 := by omega
          let τ_k := ρ'[k₁]'(by omega)
          have htk_sp : ρ'.take k = ρ'.take k₁ ++ [τ_k] := by
            rw [hk_eq, List.take_succ_eq_append_getElem (by omega)]
          rw [htk_sp, PDA.isRunFrom_append] at hck
          rcases hck with ⟨c_prev, hprev, hlast⟩
          have hst_last := (PDA.isRunFrom_singleton _ _ _ _).mp hlast
          have hmin_prev : ∀ j, j ≤ (ρ'.take k₁).length → ∀ c_j,
              P.IsRunFrom (q₁, [Z] ++ base) ((ρ'.take k₁).take j) c_j →
              base.length + 1 ≤ c_j.2.length := by
            intro j hj c_j hcj
            have htk2 : (ρ'.take k₁).take j = ρ'.take j := by
              rw [List.take_take, Nat.min_eq_left]; simp at hj; omega
            exact hmin_lt j (by simp at hj; omega) c_j (by simpa [htk2] using hcj)
          rcases P.isRunFrom_stack_strip (by simpa using hprev) hmin_prev with
            ⟨u_p, hcp_eq, hrun_u, hne_u⟩
          have hup_ne : u_p ≠ [] := by
            have htk_eq : (ρ'.take k₁).take (ρ'.take k₁).length = ρ'.take k₁ := List.take_length
            exact hne_u (ρ'.take k₁).length (le_refl _) (c_prev.1, u_p) (htk_eq.symm ▸ hrun_u)
          cases hu : u_p with
          | nil => exact absurd hu hup_ne
          | cons Y rest_u =>
              subst hu
              have hlen_next : c_k.2.length = τ_k.op.toPush.length + rest_u.length + base.length := by
                have := congrArg (fun c => c.2.length) hst_last.2.2.2
                simp [hcp_eq] at this; omega
              have hpush0 : τ_k.op.toPush = [] := List.eq_nil_of_length_eq_zero (by omega)
              have hrest0 : rest_u = [] := List.eq_nil_of_length_eq_zero (by omega)
              subst hrest0
              have hck_eq : c_k = (c_k.1, base) := by
                have := congrArg Prod.snd hst_last.2.2.2
                simp [hcp_eq, hpush0] at this; exact Prod.ext rfl this
              have hfst_eq : c_k.1 = τ_k.dst := congrArg Prod.fst hst_last.2.2.2
              have hst_u : P.step (c_prev.1, [Y]) τ_k (c_k.1, []) :=
                ⟨hst_last.1, hst_last.2.1, by simpa [hcp_eq] using hst_last.2.2.1,
                  Prod.ext hfst_eq (by simp [hpush0])⟩
              have hrun_pop : P.IsRunFrom (q₁, [Z]) (ρ'.take k) (c_k.1, []) := by
                rw [htk_sp, PDA.isRunFrom_append]
                exact ⟨(c_prev.1, [Y]), hrun_u, (PDA.isRunFrom_singleton _ _ _ _).mpr hst_u⟩
              rcases P.isRunFrom_take hrun' k with ⟨c_k', hck', hdrop'⟩
              have hck_uniq := P.isRunFrom_unique_end hck' (by
                rw [htk_sp, PDA.isRunFrom_append]; exact ⟨c_prev, hprev, hlast⟩)
              rw [hck_uniq, hck_eq] at hdrop'
              refine ⟨k, c_k.1, hk_le, hrun_pop, ?_, hdrop'⟩
              intro j hj d_j hdj
              have htk3 : (ρ'.take k).take j = (ρ'.take k₁).take j := by
                rw [List.take_take, List.take_take, Nat.min_eq_left (by omega),
                  Nat.min_eq_left (by omega)]
              rw [htk3] at hdj
              exact hne_u j (by rw [List.length_take_of_le (by omega)]; omega) d_j hdj
      refine ⟨?_, ?_, ?_⟩
      · -- 1. PopRun
        intro p q X ρ hlen hrun hne
        cases ρ with
        | nil => simp at hrun
        | cons τ ρ' =>
            rcases hrun with ⟨c₁, hst, hrest⟩
            have hsrc : τ.src = p := hst.2.1
            have htop : τ.top = some X := hst.2.2.1
            have hwf := P.wf τ hst.1
            have hlen' : ρ'.length ≤ n := by simp at hlen; omega
            have hne' : ∀ k, k < ρ'.length → ∀ c_k, P.IsRunFrom c₁ (ρ'.take k) c_k → c_k.2 ≠ [] := by
              intro k hk c_k hck
              exact hne (k + 1) (Nat.succ_lt_succ hk) c_k ⟨c₁, hst, hck⟩
            cases hop : τ.op with
            | keepBot => rw [htop, hop] at hwf; exact False.elim hwf
            | pushBot _ => rw [htop, hop] at hwf; exact False.elim hwf
            | pop =>
                have hc1 : c₁ = (τ.dst, []) := by simpa [hop, StackOp.toPush] using hst.2.2.2
                have hnil : ρ' = [] := by
                  cases hρ' : ρ' with
                  | nil => rfl
                  | cons _ _ =>
                      have h0 := hne' 0 (by simp [hρ']) c₁ rfl
                      rw [hc1] at h0; exact absurd rfl h0
                subst hnil
                simp only [PDA.isRunFrom_nil] at hrest
                have hq : q = τ.dst := (Prod.mk.inj (hrest.symm.trans hc1)).1
                subst hq
                have hr : ((some p, some X, some τ.dst), optTmSym τ.lbl ++ []) ∈ (pdaToOgdenCFG P).rules := by
                  apply htr_mem τ hst.1
                  simp [pdaTransToRules, hop, hsrc, htop]
                rcases pdaToOgdenCFG_mk_node P (kids := []) hr (fun _ h => by cases h) with ⟨t, hv, hrt, hyt⟩
                exact ⟨t, hv, hrt, by rw [hyt, runLabel_cons_eq]; simp⟩
            | rep Y =>
                have hc1 : c₁ = (τ.dst, [Y]) := by simpa [hop, StackOp.toPush] using hst.2.2.2
                subst hc1
                rcases ihPop τ.dst q Y ρ' hlen' hrest hne' with ⟨t1, hv1, hr1, hy1⟩
                have hr : ((some p, some X, some q), optTmSym τ.lbl ++ [t1].map RawTree.rootSym) ∈
                    (pdaToOgdenCFG P).rules := by
                  apply htr_mem τ hst.1
                  simp [pdaTransToRules, hop, hsrc, htop, hr1]
                rcases pdaToOgdenCFG_mk_node P (kids := [t1]) hr
                  (fun c hc => by simp only [List.mem_singleton] at hc; rwa [hc]) with ⟨t, hv, hrt, hyt⟩
                exact ⟨t, hv, hrt, by rw [hyt, runLabel_cons_eq]; simp [hy1]⟩
            | push Z Y =>
                have hc1 : c₁ = (τ.dst, [Z, Y]) := by simpa [hop, StackOp.toPush] using hst.2.2.2
                subst hc1
                rcases hsplit_hit (Z := Z) (base := [Y]) hrest with hall | ⟨k, r, hk_le, hpop1, hne1, hdrop2⟩
                · have hlen_end := hall ρ'.length (le_refl _) (q, []) (by simpa using hrest)
                  simp at hlen_end
                · have hk_len1 : (ρ'.take k).length ≤ n := by rw [List.length_take_of_le hk_le]; omega
                  have hk_len2 : (ρ'.drop k).length ≤ n := by rw [List.length_drop]; omega
                  have hne1' : ∀ j, j < (ρ'.take k).length → ∀ d_j,
                      P.IsRunFrom (τ.dst, [Z]) ((ρ'.take k).take j) d_j → d_j.2 ≠ [] := by
                    rw [List.length_take_of_le hk_le]; exact hne1
                  rcases ihPop τ.dst r Z (ρ'.take k) hk_len1 hpop1 hne1' with ⟨t1, hv1, hr1, hy1⟩
                  have hne2 : ∀ j, j < (ρ'.drop k).length → ∀ d_j,
                      P.IsRunFrom (r, [Y]) ((ρ'.drop k).take j) d_j → d_j.2 ≠ [] := by
                    intro j hj d_j hdj
                    have htk : ρ'.take (k + j) = ρ'.take k ++ (ρ'.drop k).take j := by
                      rw [List.take_add]
                    rcases popRun_lift hpop1 hne1' [Y] with ⟨hlift, _⟩
                    have hrun_kj : P.IsRunFrom (τ.dst, [Z, Y]) (ρ'.take (k + j)) d_j := by
                      rw [htk, PDA.isRunFrom_append]; exact ⟨(r, [Y]), hlift, hdj⟩
                    exact hne' (k + j) (by rw [List.length_drop] at hj; omega) d_j hrun_kj
                  rcases ihPop r q Y (ρ'.drop k) hk_len2 hdrop2 hne2 with ⟨t2, hv2, hr2, hy2⟩
                  have hr : ((some p, some X, some q), optTmSym τ.lbl ++ [t1, t2].map RawTree.rootSym) ∈
                      (pdaToOgdenCFG P).rules := by
                    apply htr_mem τ hst.1
                    simp only [pdaTransToRules, hop, hsrc, htop, List.mem_flatMap, List.mem_map,
                      Finset.mem_toList, Finset.mem_univ, true_and, List.map_cons, List.map_nil,
                      hr1, hr2]
                    exact ⟨some r, some q, rfl⟩
                  rcases pdaToOgdenCFG_mk_node P (kids := [t1, t2]) hr (fun c hc => by
                    rcases List.mem_cons.mp hc with rfl | hc'
                    · exact hv1
                    · simp only [List.mem_singleton] at hc'; rwa [hc']) with ⟨t, hv, hrt, hyt⟩
                  refine ⟨t, hv, hrt, ?_⟩
                  have hlab : runLabel (ρ'.take k) ++ runLabel (ρ'.drop k) = runLabel ρ' := by
                    rw [← runLabel_append, List.take_append_drop]
                  rw [hyt, runLabel_cons_eq]; simp [hy1, hy2, hlab]
      · -- 2. AcceptAbove
        intro p q_f X s_f ρ hlen hrun hf hne
        cases ρ with
        | nil =>
            simp only [PDA.isRunFrom_nil, Prod.mk.injEq] at hrun
            rw [← hrun.1] at hf; exact henterF p (some X) hf
        | cons τ ρ' =>
            rcases hrun with ⟨c₁, hst, hrest⟩
            have hsrc : τ.src = p := hst.2.1
            have htop : τ.top = some X := hst.2.2.1
            have hwf := P.wf τ hst.1
            have hlen' : ρ'.length ≤ n := by simp at hlen; omega
            have hne' : ∀ k, k ≤ ρ'.length → ∀ c_k, P.IsRunFrom c₁ (ρ'.take k) c_k → c_k.2 ≠ [] := by
              intro k hk c_k hck
              exact hne (k + 1) (Nat.succ_le_succ hk) c_k ⟨c₁, hst, hck⟩
            cases hop : τ.op with
            | keepBot => rw [htop, hop] at hwf; exact False.elim hwf
            | pushBot _ => rw [htop, hop] at hwf; exact False.elim hwf
            | pop =>
                have hc1 : c₁ = (τ.dst, []) := by simpa [hop, StackOp.toPush] using hst.2.2.2
                have h0 := hne' 0 (Nat.zero_le _) c₁ rfl
                rw [hc1] at h0; exact absurd rfl h0
            | rep Y =>
                have hc1 : c₁ = (τ.dst, [Y]) := by simpa [hop, StackOp.toPush] using hst.2.2.2
                subst hc1
                rcases ihAbv τ.dst q_f Y s_f ρ' hlen' hrest hf hne' with ⟨t1, hv1, hr1, hy1⟩
                have hr : ((some p, some X, none), optTmSym τ.lbl ++ [t1].map RawTree.rootSym) ∈
                    (pdaToOgdenCFG P).rules := by
                  apply htr_mem τ hst.1
                  simp [pdaTransToRules, hop, hsrc, htop, hr1]
                rcases pdaToOgdenCFG_mk_node P (kids := [t1]) hr
                  (fun c hc => by simp only [List.mem_singleton] at hc; rwa [hc]) with ⟨t, hv, hrt, hyt⟩
                exact ⟨t, hv, hrt, by rw [hyt, runLabel_cons_eq]; simp [hy1]⟩
            | push Z Y =>
                have hc1 : c₁ = (τ.dst, [Z, Y]) := by simpa [hop, StackOp.toPush] using hst.2.2.2
                subst hc1
                rcases hsplit_hit (Z := Z) (base := [Y]) hrest with hall | ⟨k, r, hk_le, hpop1, hne1, hdrop2⟩
                · rcases P.isRunFrom_stack_strip (u := [Z]) (base := [Y]) hrest hall with
                    ⟨u', _, hrun_u, hne_u⟩
                  rcases ihAbv τ.dst q_f Z u' ρ' hlen' hrun_u hf hne_u with ⟨t1, hv1, hr1, hy1⟩
                  rcases hpopF (some Y) with ⟨t2, hv2, hr2, hy2⟩
                  have hr : ((some p, some X, none), optTmSym τ.lbl ++ [t1, t2].map RawTree.rootSym) ∈
                      (pdaToOgdenCFG P).rules := by
                    apply htr_mem τ hst.1
                    simp only [pdaTransToRules, hop, hsrc, htop, List.mem_flatMap, List.mem_map,
                      Finset.mem_toList, Finset.mem_univ, true_and, List.map_cons, List.map_nil,
                      hr1, hr2]
                    exact ⟨none, none, rfl⟩
                  rcases pdaToOgdenCFG_mk_node P (kids := [t1, t2]) hr (fun c hc => by
                    rcases List.mem_cons.mp hc with rfl | hc'
                    · exact hv1
                    · simp only [List.mem_singleton] at hc'; rwa [hc']) with ⟨t, hv, hrt, hyt⟩
                  exact ⟨t, hv, hrt, by rw [hyt, runLabel_cons_eq]; simp [hy1, hy2]⟩
                · have hk_len1 : (ρ'.take k).length ≤ n := by rw [List.length_take_of_le hk_le]; omega
                  have hk_len2 : (ρ'.drop k).length ≤ n := by rw [List.length_drop]; omega
                  have hne1' : ∀ j, j < (ρ'.take k).length → ∀ d_j,
                      P.IsRunFrom (τ.dst, [Z]) ((ρ'.take k).take j) d_j → d_j.2 ≠ [] := by
                    rw [List.length_take_of_le hk_le]; exact hne1
                  rcases ihPop τ.dst r Z (ρ'.take k) hk_len1 hpop1 hne1' with ⟨t1, hv1, hr1, hy1⟩
                  have hne2 : ∀ j, j ≤ (ρ'.drop k).length → ∀ d_j,
                      P.IsRunFrom (r, [Y]) ((ρ'.drop k).take j) d_j → d_j.2 ≠ [] := by
                    intro j hj d_j hdj
                    have htk : ρ'.take (k + j) = ρ'.take k ++ (ρ'.drop k).take j := by rw [List.take_add]
                    rcases popRun_lift hpop1 hne1' [Y] with ⟨hlift, _⟩
                    exact hne' (k + j) (by rw [List.length_drop] at hj; omega) d_j
                      (by rw [htk, PDA.isRunFrom_append]; exact ⟨(r, [Y]), hlift, hdj⟩)
                  rcases ihAbv r q_f Y s_f (ρ'.drop k) hk_len2 hdrop2 hf hne2 with ⟨t2, hv2, hr2, hy2⟩
                  have hr : ((some p, some X, none), optTmSym τ.lbl ++ [t1, t2].map RawTree.rootSym) ∈
                      (pdaToOgdenCFG P).rules := by
                    apply htr_mem τ hst.1
                    simp only [pdaTransToRules, hop, hsrc, htop, List.mem_flatMap, List.mem_map,
                      Finset.mem_toList, Finset.mem_univ, true_and, List.map_cons, List.map_nil,
                      hr1, hr2]
                    exact ⟨some r, none, rfl⟩
                  rcases pdaToOgdenCFG_mk_node P (kids := [t1, t2]) hr (fun c hc => by
                    rcases List.mem_cons.mp hc with rfl | hc'
                    · exact hv1
                    · simp only [List.mem_singleton] at hc'; rwa [hc']) with ⟨t, hv, hrt, hyt⟩
                  have hlab : runLabel (ρ'.take k) ++ runLabel (ρ'.drop k) = runLabel ρ' := by
                    rw [← runLabel_append, List.take_append_drop]
                  refine ⟨t, hv, hrt, ?_⟩
                  rw [hyt, runLabel_cons_eq]; simp [hy1, hy2, hlab]
      · -- 3. AcceptFromBot
        intro p q_f s_f ρ hlen hrun hf
        cases ρ with
        | nil =>
            simp only [PDA.isRunFrom_nil, Prod.mk.injEq] at hrun
            rw [← hrun.1] at hf; exact henterF p none hf
        | cons τ ρ' =>
            rcases hrun with ⟨c₁, hst, hrest⟩
            have hsrc : τ.src = p := hst.2.1
            have htop : τ.top = none := hst.2.2.1
            have hwf := P.wf τ hst.1
            have hlen' : ρ'.length ≤ n := by simp at hlen; omega
            cases hop : τ.op with
            | pop => rw [htop, hop] at hwf; exact False.elim hwf
            | rep _ => rw [htop, hop] at hwf; exact False.elim hwf
            | push _ _ => rw [htop, hop] at hwf; exact False.elim hwf
            | keepBot =>
                have hc1 : c₁ = (τ.dst, []) := by simpa [hop, StackOp.toPush] using hst.2.2.2
                subst hc1
                rcases ihBot τ.dst q_f s_f ρ' hlen' hrest hf with ⟨t1, hv1, hr1, hy1⟩
                have hr : ((some p, none, none), optTmSym τ.lbl ++ [t1].map RawTree.rootSym) ∈
                    (pdaToOgdenCFG P).rules := by
                  apply htr_mem τ hst.1
                  simp [pdaTransToRules, hop, hsrc, hr1]
                rcases pdaToOgdenCFG_mk_node P (kids := [t1]) hr
                  (fun c hc => by simp only [List.mem_singleton] at hc; rwa [hc]) with ⟨t, hv, hrt, hyt⟩
                exact ⟨t, hv, hrt, by rw [hyt, runLabel_cons_eq]; simp [hy1]⟩
            | pushBot Z =>
                have hc1 : c₁ = (τ.dst, [Z]) := by simpa [hop, StackOp.toPush] using hst.2.2.2
                subst hc1
                rcases hsplit_hit (Z := Z) (base := []) hrest with hall | ⟨k, r, hk_le, hpop1, hne1, hdrop2⟩
                · have hne_u : ∀ k, k ≤ ρ'.length → ∀ c_k,
                      P.IsRunFrom (τ.dst, [Z]) (ρ'.take k) c_k → c_k.2 ≠ [] := by
                    intro k hk c_k hck hnil
                    have := hall k hk c_k hck; rw [hnil] at this; simp at this
                  rcases ihAbv τ.dst q_f Z s_f ρ' hlen' hrest hf hne_u with ⟨t1, hv1, hr1, hy1⟩
                  rcases hpopF none with ⟨t2, hv2, hr2, hy2⟩
                  have hr : ((some p, none, none), optTmSym τ.lbl ++ [t1, t2].map RawTree.rootSym) ∈
                      (pdaToOgdenCFG P).rules := by
                    apply htr_mem τ hst.1
                    simp only [pdaTransToRules, hop, hsrc, List.mem_flatMap, List.mem_map,
                      Finset.mem_toList, Finset.mem_univ, true_and, List.map_cons, List.map_nil,
                      hr1, hr2]
                    exact ⟨none, none, rfl⟩
                  rcases pdaToOgdenCFG_mk_node P (kids := [t1, t2]) hr (fun c hc => by
                    rcases List.mem_cons.mp hc with rfl | hc'
                    · exact hv1
                    · simp only [List.mem_singleton] at hc'; rwa [hc']) with ⟨t, hv, hrt, hyt⟩
                  exact ⟨t, hv, hrt, by rw [hyt, runLabel_cons_eq]; simp [hy1, hy2]⟩
                · have hk_len1 : (ρ'.take k).length ≤ n := by rw [List.length_take_of_le hk_le]; omega
                  have hk_len2 : (ρ'.drop k).length ≤ n := by rw [List.length_drop]; omega
                  have hne1' : ∀ j, j < (ρ'.take k).length → ∀ d_j,
                      P.IsRunFrom (τ.dst, [Z]) ((ρ'.take k).take j) d_j → d_j.2 ≠ [] := by
                    rw [List.length_take_of_le hk_le]; exact hne1
                  rcases ihPop τ.dst r Z (ρ'.take k) hk_len1 hpop1 hne1' with ⟨t1, hv1, hr1, hy1⟩
                  rcases ihBot r q_f s_f (ρ'.drop k) hk_len2 hdrop2 hf with ⟨t2, hv2, hr2, hy2⟩
                  have hr : ((some p, none, none), optTmSym τ.lbl ++ [t1, t2].map RawTree.rootSym) ∈
                      (pdaToOgdenCFG P).rules := by
                    apply htr_mem τ hst.1
                    simp only [pdaTransToRules, hop, hsrc, List.mem_flatMap, List.mem_map,
                      Finset.mem_toList, Finset.mem_univ, true_and, List.map_cons, List.map_nil,
                      hr1, hr2]
                    exact ⟨some r, none, rfl⟩
                  rcases pdaToOgdenCFG_mk_node P (kids := [t1, t2]) hr (fun c hc => by
                    rcases List.mem_cons.mp hc with rfl | hc'
                    · exact hv1
                    · simp only [List.mem_singleton] at hc'; rwa [hc']) with ⟨t, hv, hrt, hyt⟩
                  have hlab : runLabel (ρ'.take k) ++ runLabel (ρ'.drop k) = runLabel ρ' := by
                    rw [← runLabel_append, List.take_append_drop]
                  refine ⟨t, hv, hrt, ?_⟩
                  rw [hyt, runLabel_cons_eq]; simp [hy1, hy2, hlab]

/-- **Exact Language Equivalence of `pdaToOgdenCFG` (`[GJLZ24-E1]`):**
`Ogden68.Lang (pdaToOgdenCFG P) w ↔ P.Accepts w`. -/
theorem pdaToOgdenCFG_lang {Q α Γ : Type} [Fintype Q] [Fintype α] [Fintype Γ]
    (P : PDA Q α Γ) (w : List α) :
    Ogden68.Lang (pdaToOgdenCFG P) w ↔ P.Accepts w := by
  constructor
  · rintro ⟨t, rfl⟩
    rcases pdaToOgdenCFG_sound P t.tree t.valid (some P.qI, none, none) t.root_eq with
      ⟨ρ, q_f, s_f, hr, hl, hf⟩
    exact ⟨ρ, (q_f, s_f), hr, hl, hf⟩
  · rintro ⟨ρ, ⟨q_f, s_f⟩, hr, rfl, hf⟩
    rcases (pdaToOgdenCFG_complete P ρ.length).2.2 P.qI q_f s_f ρ (le_refl _) hr hf with
      ⟨t, hv, hrt, hyt⟩
    exact ⟨⟨t, hrt, hv⟩, hyt⟩

/-- Every PDA-recognized language over a finite alphabet is a context-free language in `Ogden68`. -/
theorem isPDA_CFL_imp_ogden_isCFL {α : Type} [Fintype α] {L : List α → Prop}
    (h : IsPDA_CFL L) : Ogden68.IsCFL L := by
  rcases h with ⟨Q, Γ, hFQ, hDQ, hFG, hDG, P, hL⟩
  exact ⟨PDACFGVar Q Γ, inferInstance, inferInstance, pdaToOgdenCFG P,
    fun w => (pdaToOgdenCFG_lang P w).trans (hL w)⟩

/-- Translates an `Ogden68.Sym N α` to a `CS63DyckAndCFGCore.Symbol α N`. -/
def ogdenSymToCS63 {N α : Type} : Ogden68.Sym N α → CS63DyckAndCFGCore.Symbol α N
  | .nt A => Sum.inr A
  | .tm a => Sum.inl a

/-- Translates a `CS63DyckAndCFGCore.Symbol α N` to an `Ogden68.Sym N α`. -/
def cs63SymToOgden {N α : Type} : CS63DyckAndCFGCore.Symbol α N → Ogden68.Sym N α
  | Sum.inl a => .tm a
  | Sum.inr A => .nt A

/-- Converts an `OgdenCFG N α` into a language-equivalent `CS63CFG α N`. -/
def ogdenCFGToCS63CFG {N α : Type} (G : OgdenCFG N α) : CS63CFG α N where
  start := G.start
  rules := G.rules.map (fun r => (r.1, r.2.map ogdenSymToCS63))

/-- Converts a `CS63CFG α N` into a language-equivalent `OgdenCFG N α`. -/
def cs63CFGToOgdenCFG {N α : Type} (G : CS63CFG α N) : OgdenCFG N α where
  start := G.start
  rules := G.rules.map (fun r => (r.1, r.2.map cs63SymToOgden))

/-- Language equivalence between `OgdenCFG` and `ogdenCFGToCS63CFG`. -/
theorem ogdenCFGToCS63CFG_lang {N α : Type} (G : OgdenCFG N α) (w : List α) :
    w ∈ (ogdenCFGToCS63CFG G).lang ↔ Ogden68.Lang G w := by
  rw [CS63DyckAndCFGCore.mem_lang_iff_generates]
  have hfwd : ∀ αs u, CS63DyckAndCFGCore.Gen (ogdenCFGToCS63CFG G) αs u →
      ∃ ts : List (RawTree N α), ts.map (ogdenSymToCS63 ∘ RawTree.rootSym) = αs ∧
        (∀ t ∈ ts, t.Valid G) ∧ (ts.map RawTree.yield).flatten = u := by
    intro αs u hgen
    induction hgen with
    | nil => exact ⟨[], rfl, fun _ h => (by cases h), rfl⟩
    | @cons_term a αs' u' _ ih =>
        rcases ih with ⟨ts, hm, hv, hy⟩
        exact ⟨.leaf a :: ts, by simpa [ogdenSymToCS63, RawTree.rootSym] using hm,
          fun t ht => by
            rcases List.mem_cons.mp ht with rfl | h2
            · simp [RawTree.Valid]
            · exact hv t h2,
          by simp [RawTree.yield, hy]⟩
    | @cons_nonterm A rhs αs' w₁ w₂ hr _ _ ih1 ih2 =>
        simp only [ogdenCFGToCS63CFG, List.mem_map, Prod.mk.injEq] at hr
        rcases hr with ⟨⟨A', rhs'⟩, hrG, hA', hrhs⟩; dsimp only at hA' hrhs; subst A' hrhs
        rcases ih1 with ⟨ts1, hm1, hv1, hy1⟩
        rcases ih2 with ⟨ts2, hm2, hv2, hy2⟩
        have hmap1 : ts1.map RawTree.rootSym = rhs' := by
          have hinj : Function.Injective (@ogdenSymToCS63 N α) := by
            intro s₁ s₂ h; cases s₁ <;> cases s₂ <;> simp [ogdenSymToCS63] at h <;> rw [h]
          exact List.map_injective_iff.mpr hinj (by simpa [List.map_map] using hm1)
        exact ⟨.node A ts1 :: ts2, by simpa [ogdenSymToCS63, RawTree.rootSym] using hm2,
          fun t ht => by
            rcases List.mem_cons.mp ht with rfl | h2
            · simp only [RawTree.Valid]; exact ⟨hmap1.symm ▸ hrG, hv1⟩
            · exact hv2 t h2,
          by simp [RawTree.yield, hy1, hy2]⟩
  have hbwd : ∀ t : RawTree N α, t.Valid G →
      CS63DyckAndCFGCore.Gen (ogdenCFGToCS63CFG G) [ogdenSymToCS63 t.rootSym] t.yield := by
    refine RawTree.ind (P := fun t => t.Valid G →
      CS63DyckAndCFGCore.Gen (ogdenCFGToCS63CFG G) [ogdenSymToCS63 t.rootSym] t.yield)
      (fun a _ => by
        simp only [RawTree.rootSym, RawTree.yield, ogdenSymToCS63]
        exact Gen.cons_term Gen.nil) ?_
    intro A cs ih hval
    simp only [RawTree.Valid] at hval
    rcases hval with ⟨hrG, hcs⟩
    have hrC : (A, (cs.map RawTree.rootSym).map ogdenSymToCS63) ∈ (ogdenCFGToCS63CFG G).rules :=
      List.mem_map.mpr ⟨(A, cs.map RawTree.rootSym), hrG, rfl⟩
    have hkids : ∀ l : List (RawTree N α),
        (∀ c ∈ l, Gen (ogdenCFGToCS63CFG G) [ogdenSymToCS63 c.rootSym] c.yield) →
        Gen (ogdenCFGToCS63CFG G) ((l.map RawTree.rootSym).map ogdenSymToCS63)
          (l.map RawTree.yield).flatten := by
      intro l hl
      induction l with
      | nil => exact Gen.nil
      | cons c rest ihr =>
          have h1 := hl c List.mem_cons_self
          have h2 := ihr (fun x hx => hl x (List.mem_cons_of_mem _ hx))
          simpa using CS63DyckAndCFGCore.gen_append h1 h2
    exact Gen.cons_nonterm hrC (hkids cs (fun c hc => ih c hc (hcs c hc))) Gen.nil |>
      (by simpa [RawTree.yield, RawTree.rootSym, ogdenSymToCS63] using ·)
  constructor
  · intro hg
    rcases hfwd [Sum.inr G.start] w hg with ⟨ts, hm, hv, hy⟩
    cases ts with
    | nil => simp at hm
    | cons t rest =>
        simp only [List.map_cons, Function.comp_apply, List.cons.injEq] at hm
        have hrest : rest = [] := List.eq_nil_of_map_eq_nil hm.2
        subst hrest
        have hroot : t.rootSym = .nt G.start := by
          cases h : t.rootSym with
          | tm a => rw [h] at hm; cases hm.1
          | nt A => rw [h] at hm; simp [ogdenSymToCS63] at hm; rw [hm]
        exact ⟨⟨t, hroot, hv t List.mem_cons_self⟩, by simpa [ParseTree.yield] using hy⟩
  · rintro ⟨t, rfl⟩
    simpa [CS63DyckAndCFGCore.Generates, ParseTree.yield, ogdenCFGToCS63CFG,
      t.root_eq, ogdenSymToCS63] using hbwd t.tree t.valid

/-- Equivalence of `Ogden68.IsCFL` and `CS63DyckAndCFGCore.IsCFL`. -/
theorem ogden_isCFL_iff_cs63_isCFL {α : Type} (L : List α → Prop) :
    Ogden68.IsCFL L ↔ CS63DyckAndCFGCore.IsCFL L := by
  constructor
  · rintro ⟨N, hF, hD, G, hGL⟩
    refine ⟨N, hF, hD, ogdenCFGToCS63CFG G, ?_⟩
    ext w; exact (ogdenCFGToCS63CFG_lang G w).trans (hGL w)
  · rintro ⟨N, hF, hD, G, hGL⟩
    refine ⟨N, hF, hD, cs63CFGToOgdenCFG G, fun w => ?_⟩
    have hback : ogdenCFGToCS63CFG (cs63CFGToOgdenCFG G) = G := by
      cases G with | mk st rs =>
        simp only [ogdenCFGToCS63CFG, cs63CFGToOgdenCFG, List.map_map]
        congr 1
        refine List.map_id'' (fun r => ?_) rs
        rcases r with ⟨A, rhs⟩
        simp only [Function.comp_apply, List.map_map, Prod.mk.injEq, true_and]
        exact List.map_id'' (fun s => by cases s <;> rfl) rhs
    have h1 := (ogdenCFGToCS63CFG_lang (cs63CFGToOgdenCFG G) w).symm
    rw [hback, hGL] at h1
    exact h1

/-- Converts a `RS59DFA` into a Mathlib `DFA` recognizing the exact same language. -/
def rs59DFAToMathlibDFA {Q α : Type} (A : RS59DFA Q α) : DFA α Q where
  step := A.step
  start := A.start
  accept := { q | A.accept q = true }

/-- Language equivalence between `rs59DFAToMathlibDFA A` and `A`. -/
theorem rs59DFAToMathlibDFA_accepts {Q α : Type} (A : RS59DFA Q α) (w : List α) :
    w ∈ (rs59DFAToMathlibDFA A).accepts ↔ A.accepts w := by
  have heval : ∀ q u, (rs59DFAToMathlibDFA A).evalFrom q u = A.evalFrom q u := by
    intro q u; induction u generalizing q with
    | nil => rfl
    | cons a u ih => exact ih (A.step q a)
  change (rs59DFAToMathlibDFA A).evalFrom A.start w ∈ { q | A.accept q = true } ↔ A.accepts w
  rw [heval]
  rfl

/-- Regular intersection closure for `Ogden68.IsCFL` with any finite `RS59DFA` (via
`CS63DyckAndCFGCore.cs63_cfl_inter_reg`). -/
theorem ogden_isCFL_inter_rs59DFA {Q α : Type} [Fintype Q] {L : List α → Prop}
    (hL : Ogden68.IsCFL L) (A : RS59DFA Q α) :
    Ogden68.IsCFL (fun w => L w ∧ A.accepts w) := by
  rw [ogden_isCFL_iff_cs63_isCFL] at hL ⊢
  have hreg : (rs59DFAToMathlibDFA A).accepts.IsRegular := ⟨Q, inferInstance, rs59DFAToMathlibDFA A, rfl⟩
  have hinter := CS63DyckAndCFGCore.cs63_cfl_inter_reg hL hreg
  have heq : (L ⊓ (rs59DFAToMathlibDFA A).accepts : Language α) = (fun w => L w ∧ A.accepts w) := by
    ext w; exact and_congr_right (fun _ => rs59DFAToMathlibDFA_accepts A w)
  exact heq ▸ hinter

/-! ## Section 4: Expressiveness Separations (`Lemmas 4.2, 4.3`) -/

/-- Three-letter alphabet `{a, b, $}` for the separating language `B₂` (Section 4). -/
inductive AlphaB2 where
  -- Letter `a`.
  | a : AlphaB2
  -- Letter `b`.
  | b : AlphaB2
  -- Delimiter `$`.
  | dollar : AlphaB2
deriving DecidableEq, Repr

/-- Equivalence `AlphaB2 ≃ Fin 3`, supplying `Fintype AlphaB2`. -/
def AlphaB2.equivFin3 : AlphaB2 ≃ Fin 3 where
  toFun | .a => 0 | .b => 1 | .dollar => 2
  invFun | ⟨0, _⟩ => .a | ⟨1, _⟩ => .b | ⟨2, _⟩ => .dollar
  left_inv x := by cases x <;> rfl
  right_inv | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl

instance AlphaB2.instFintype : Fintype AlphaB2 := Fintype.ofEquiv _ AlphaB2.equivFin3.symm

/-- The separating language `B₂ = {a^i $ a^j $ b^k $ | k ≤ max(i, j)}` (Lemma 4.2). -/
def langB2 (w : List AlphaB2) : Prop :=
  ∃ i j k : ℕ, k ≤ max i j ∧
    w = List.replicate i .a ++ [.dollar] ++ List.replicate j .a ++ [.dollar] ++
      List.replicate k .b ++ [.dollar]

/-- Control states of the 5-state HD-PDA `pdaB2` recognizing `B₂` (Figure 2). -/
inductive B2State where
  -- Reading first `a`-block.
  | q1 : B2State
  -- Reading second `a`-block.
  | q2 : B2State
  -- Erasing second `a`-block to expose first `a`-block.
  | p1 : B2State
  -- Matching `b`-block against exposed `a`-block.
  | p2 : B2State
  -- Final accepting state after reading third `$`.
  | acc : B2State
deriving DecidableEq, Repr

/-- Equivalence `B2State ≃ Fin 5`, supplying `Fintype B2State`. -/
def B2State.equivFin5 : B2State ≃ Fin 5 where
  toFun | .q1 => 0 | .q2 => 1 | .p1 => 2 | .p2 => 3 | .acc => 4
  invFun | ⟨0, _⟩ => .q1 | ⟨1, _⟩ => .q2 | ⟨2, _⟩ => .p1 | ⟨3, _⟩ => .p2 | ⟨4, _⟩ => .acc
  left_inv x := by cases x <;> rfl
  right_inv | ⟨0, _⟩ => rfl | ⟨1, _⟩ => rfl | ⟨2, _⟩ => rfl | ⟨3, _⟩ => rfl | ⟨4, _⟩ => rfl

instance B2State.instFintype : Fintype B2State := Fintype.ofEquiv _ B2State.equivFin5.symm

/-- Stack symbols `{sa, sd}` for `pdaB2`. -/
inductive B2Stack where
  -- Stack marker for an `a`.
  | sa : B2Stack
  -- Stack marker separating the two `a`-blocks.
  | sd : B2Stack
deriving DecidableEq, Repr

/-- Equivalence `B2Stack ≃ Bool`, supplying `Fintype B2Stack`. -/
def B2Stack.equivBool : B2Stack ≃ Bool where
  toFun | .sa => false | .sd => true
  invFun | false => .sa | true => .sd
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl

instance B2Stack.instFintype : Fintype B2Stack := Fintype.ofEquiv _ B2Stack.equivBool.symm

/-- Transition relation of `pdaB2` (Figure 2 of GJLZ24). -/
def pdaB2Trans (τ : PDATransition B2State AlphaB2 B2Stack) : Prop :=
  (∃ top, τ = ⟨.q1, top, some .a, .q1, StackOp.pushOn top .sa⟩) ∨
  (∃ top, τ = ⟨.q1, top, some .dollar, .q2, StackOp.pushOn top .sd⟩) ∨
  (∃ top, τ = ⟨.q2, top, some .a, .q2, StackOp.pushOn top .sa⟩) ∨
  (∃ top, τ = ⟨.q2, top, some .dollar, .p1, StackOp.stay top⟩) ∨
  (∃ top, τ = ⟨.q2, top, some .dollar, .p2, StackOp.stay top⟩) ∨
  (τ = ⟨.p1, some .sa, none, .p1, .pop⟩) ∨
  (τ = ⟨.p1, some .sd, none, .p2, .pop⟩) ∨
  (τ = ⟨.p2, some .sa, some .b, .p2, .pop⟩) ∨
  (∃ top, τ = ⟨.p2, top, some .dollar, .acc, StackOp.stay top⟩)

/-- Explicit 5-state HD-PDA recognizing `B₂` (Figure 2, Lemma 4.2). -/
def pdaB2 : PDA B2State AlphaB2 B2Stack where
  qI := .q1
  trans := pdaB2Trans
  wf := by
    intro τ hτ
    rcases hτ with ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | ⟨t, rfl⟩ | rfl | rfl | rfl | ⟨t, rfl⟩
    · exact StackOp.compat_pushOn t .sa
    · exact StackOp.compat_pushOn t .sd
    · exact StackOp.compat_pushOn t .sa
    · exact StackOp.compat_stay t
    · exact StackOp.compat_stay t
    · trivial
    · trivial
    · trivial
    · exact StackOp.compat_stay t
  final := (· = .acc)

/-- Positional resolver for `pdaB2`: at `q2` reading the second `$`, compares the two `a`-block
counts stored on the stack (`j < i` chooses `p1`, otherwise `p2`). -/
def pdaB2Resolver : Resolver B2State AlphaB2 B2Stack := fun ρ next =>
  let c := evalRunConfig pdaB2.initConfig ρ
  match c.1, next with
  | .q1, .a => ⟨.q1, c.2.head?, some .a, .q1, StackOp.pushOn c.2.head? .sa⟩
  | .q1, .dollar => ⟨.q1, c.2.head?, some .dollar, .q2, StackOp.pushOn c.2.head? .sd⟩
  | .q2, .a => ⟨.q2, c.2.head?, some .a, .q2, StackOp.pushOn c.2.head? .sa⟩
  | .q2, .dollar =>
      let j := (c.2.takeWhile (· == .sa)).length
      let i := ((c.2.dropWhile (· == .sa)).tail).length
      if j < i then ⟨.q2, c.2.head?, some .dollar, .p1, StackOp.stay c.2.head?⟩
      else ⟨.q2, c.2.head?, some .dollar, .p2, StackOp.stay c.2.head?⟩
  | .p1, _ =>
      match c.2.head? with
      | some .sa => ⟨.p1, some .sa, none, .p1, .pop⟩
      | _ => ⟨.p1, some .sd, none, .p2, .pop⟩
  | .p2, .b => ⟨.p2, some .sa, some .b, .p2, .pop⟩
  | .p2, .dollar => ⟨.p2, c.2.head?, some .dollar, .acc, StackOp.stay c.2.head?⟩
  | _, _ => defaultPDATrans .q1

/-- Helper: soundness invariants for runs of `pdaB2` starting from each control phase. -/
private theorem pdaB2_sound_p2 : ∀ (ρ : List (PDATransition B2State AlphaB2 B2Stack))
    (m : ℕ) (rest : List B2Stack) (c_end : Config B2State B2Stack),
    (rest = [] ∨ rest.head? = some .sd) →
    pdaB2.IsRunFrom (.p2, List.replicate m .sa ++ rest) ρ c_end →
    c_end.1 = .acc → ∃ k ≤ m, runLabel ρ = List.replicate k .b ++ [.dollar] := by
  intro ρ; induction ρ with
  | nil => intro m rest c_end _ hrun hfin; simp only [PDA.isRunFrom_nil] at hrun; rw [← hrun] at hfin; cases hfin
  | cons τ ρ ih =>
      intro m rest c_end hrest ⟨c₁, hst, htl⟩ hfin
      rcases hst.1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl | rfl | ⟨top, rfl⟩
      all_goals try (have h := hst.2.1; cases h)
      · cases m with
        | zero =>
            have ht := hst.2.2.1; rcases hrest with rfl | hsd
            · simp at ht
            · simp [hsd] at ht
        | succ m' =>
            have hc1 : c₁ = (.p2, List.replicate m' .sa ++ rest) := by
              simpa [List.replicate_succ, StackOp.toPush] using hst.2.2.2
            rcases ih m' rest c_end hrest (hc1 ▸ htl) hfin with ⟨k, hkm, hlab⟩
            exact ⟨k + 1, Nat.succ_le_succ hkm, by simp [List.replicate_succ, hlab]⟩
      · cases ρ with
        | nil => exact ⟨0, Nat.zero_le m, by simp [runLabel]⟩
        | cons τ' _ =>
            rcases htl with ⟨_, hst', _⟩; have hs' : τ'.src = .acc := by rw [hst'.2.1, hst.2.2.2]
            rcases hst'.1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
              rfl | rfl | rfl | ⟨_, rfl⟩ <;> cases hs'

private theorem pdaB2_sound_p1 : ∀ (ρ : List (PDATransition B2State AlphaB2 B2Stack))
    (j i : ℕ) (c_end : Config B2State B2Stack),
    pdaB2.IsRunFrom (.p1, List.replicate j .sa ++ .sd :: List.replicate i .sa) ρ c_end →
    c_end.1 = .acc → ∃ k ≤ i, runLabel ρ = List.replicate k .b ++ [.dollar] := by
  intro ρ; induction ρ with
  | nil => intro j i c_end hrun hfin; simp only [PDA.isRunFrom_nil] at hrun; rw [← hrun] at hfin; cases hfin
  | cons τ ρ ih =>
      intro j i c_end ⟨c₁, hst, htl⟩ hfin
      rcases hst.1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl | rfl | ⟨_, rfl⟩
      all_goals try (have h := hst.2.1; cases h)
      · cases j with
        | zero => have h := hst.2.2.1; simp at h
        | succ j' =>
            have hc1 : c₁ = (.p1, List.replicate j' .sa ++ .sd :: List.replicate i .sa) := by
              simpa [List.replicate_succ, StackOp.toPush] using hst.2.2.2
            rcases ih j' i c_end (hc1 ▸ htl) hfin with ⟨k, hki, hlab⟩
            exact ⟨k, hki, by simpa [runLabel] using hlab⟩
      · cases j with
        | succ j' => have h := hst.2.2.1; simp [List.replicate_succ] at h
        | zero =>
            have hc1 : c₁ = (.p2, List.replicate i .sa ++ []) := by simpa [StackOp.toPush] using hst.2.2.2
            rcases pdaB2_sound_p2 ρ i [] c_end (Or.inl rfl) (hc1 ▸ htl) hfin with ⟨k, hki, hlab⟩
            exact ⟨k, hki, by simpa [runLabel] using hlab⟩

private theorem pdaB2_sound_q2 : ∀ (ρ : List (PDATransition B2State AlphaB2 B2Stack))
    (j i : ℕ) (c_end : Config B2State B2Stack),
    pdaB2.IsRunFrom (.q2, List.replicate j .sa ++ .sd :: List.replicate i .sa) ρ c_end →
    c_end.1 = .acc → ∃ j' k, k ≤ max i (j + j') ∧
      runLabel ρ = List.replicate j' .a ++ [.dollar] ++ List.replicate k .b ++ [.dollar] := by
  intro ρ; induction ρ with
  | nil => intro j i c_end hrun hfin; simp only [PDA.isRunFrom_nil] at hrun; rw [← hrun] at hfin; cases hfin
  | cons τ ρ ih =>
      intro j i c_end ⟨c₁, hst, htl⟩ hfin
      rcases hst.1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨top, rfl⟩ | ⟨top, rfl⟩ | ⟨top, rfl⟩ | rfl | rfl | rfl | ⟨_, rfl⟩
      all_goals try (have h := hst.2.1; cases h)
      · have htop : top = (List.replicate j B2Stack.sa ++ B2Stack.sd :: List.replicate i B2Stack.sa).head? := hst.2.2.1
        subst htop
        have hc1 : c₁ = (.q2, List.replicate (j + 1) .sa ++ .sd :: List.replicate i .sa) := by
          have h := hst.2.2.2; simp only [StackOp.toPush_pushOn_append_tail] at h; simpa [List.replicate_succ] using h
        rcases ih (j + 1) i c_end (hc1 ▸ htl) hfin with ⟨j', k, hk, hlab⟩
        exact ⟨j' + 1, k, by omega, by simp [List.replicate_succ, hlab, List.append_assoc]⟩
      · have htop : top = (List.replicate j B2Stack.sa ++ B2Stack.sd :: List.replicate i B2Stack.sa).head? := hst.2.2.1
        subst htop
        have hc1 : c₁ = (.p1, List.replicate j .sa ++ .sd :: List.replicate i .sa) := by
          have h := hst.2.2.2; simp only [StackOp.toPush_stay_append_tail] at h; exact h
        rcases pdaB2_sound_p1 ρ j i c_end (hc1 ▸ htl) hfin with ⟨k, hki, hlab⟩
        exact ⟨0, k, le_trans hki (le_max_left _ _), by simp [hlab]⟩
      · have htop : top = (List.replicate j B2Stack.sa ++ B2Stack.sd :: List.replicate i B2Stack.sa).head? := hst.2.2.1
        subst htop
        have hc1 : c₁ = (.p2, List.replicate j .sa ++ (.sd :: List.replicate i .sa)) := by
          have h := hst.2.2.2; simp only [StackOp.toPush_stay_append_tail] at h; exact h
        rcases pdaB2_sound_p2 ρ j (.sd :: List.replicate i .sa) c_end (Or.inr rfl)
          (hc1 ▸ htl) hfin with ⟨k, hkj, hlab⟩
        exact ⟨0, k, le_trans hkj (by omega), by simp [hlab]⟩

private theorem pdaB2_sound_q1 : ∀ (ρ : List (PDATransition B2State AlphaB2 B2Stack))
    (i : ℕ) (c_end : Config B2State B2Stack),
    pdaB2.IsRunFrom (.q1, List.replicate i .sa) ρ c_end →
    c_end.1 = .acc → ∃ i' j k, k ≤ max (i + i') j ∧
      runLabel ρ = List.replicate i' .a ++ [.dollar] ++ List.replicate j .a ++ [.dollar] ++
        List.replicate k .b ++ [.dollar] := by
  intro ρ; induction ρ with
  | nil => intro i c_end hrun hfin; simp only [PDA.isRunFrom_nil] at hrun; rw [← hrun] at hfin; cases hfin
  | cons τ ρ ih =>
      intro i c_end ⟨c₁, hst, htl⟩ hfin
      rcases hst.1 with ⟨top, rfl⟩ | ⟨top, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl | rfl | rfl | ⟨_, rfl⟩
      all_goals try (have h := hst.2.1; cases h)
      · have htop : top = (List.replicate i B2Stack.sa).head? := hst.2.2.1; subst htop
        have hc1 : c₁ = (.q1, List.replicate (i + 1) .sa) := by
          have h := hst.2.2.2; simp only [StackOp.toPush_pushOn_append_tail] at h; simpa [List.replicate_succ] using h
        rcases ih (i + 1) c_end (hc1 ▸ htl) hfin with ⟨i', j, k, hk, hlab⟩
        exact ⟨i' + 1, j, k, by omega, by simp [List.replicate_succ, hlab, List.append_assoc]⟩
      · have htop : top = (List.replicate i B2Stack.sa).head? := hst.2.2.1; subst htop
        have hc1 : c₁ = (.q2, List.replicate 0 .sa ++ .sd :: List.replicate i .sa) := by
          have h := hst.2.2.2; simp only [StackOp.toPush_pushOn_append_tail] at h; exact h
        rcases pdaB2_sound_q2 ρ 0 i c_end (hc1 ▸ htl) hfin with ⟨j, k, hk, hlab⟩
        exact ⟨0, j, k, by simpa using hk, by simp [hlab]⟩

/-- Helper: builds a deterministic/resolver-following run of `pdaB2` from `p2` reading `b^k $`. -/
private theorem pdaB2_run_p2 (k m : ℕ) (hkm : k ≤ m) (rest : List B2Stack)
    (ρ_pre : List (PDATransition B2State AlphaB2 B2Stack))
    (hpre : evalRunConfig pdaB2.initConfig ρ_pre = (.p2, List.replicate m .sa ++ rest)) :
    ∃ ρ_suf c_end,
      pdaB2.IsRunFrom (.p2, List.replicate m .sa ++ rest) ρ_suf c_end ∧
      c_end.1 = .acc ∧ NoTrailingEps ρ_suf ∧
      runLabel ρ_suf = List.replicate k .b ++ [.dollar] ∧
      ∀ (idx : ℕ) (hidx : idx < ρ_suf.length) (ch : AlphaB2),
        (List.replicate k .b ++ [.dollar])[(runLabel (ρ_suf.take idx)).length]? = some ch →
        ρ_suf[idx]'hidx = pdaB2Resolver (ρ_pre ++ ρ_suf.take idx) ch := by
  induction k generalizing m ρ_pre with
  | zero =>
      let top : Option B2Stack := (List.replicate m B2Stack.sa ++ rest).head?
      let τ : PDATransition B2State AlphaB2 B2Stack :=
        ⟨.p2, top, some .dollar, .acc, StackOp.stay top⟩
      have hst : pdaB2.step (.p2, List.replicate m .sa ++ rest) τ
          (.acc, List.replicate m .sa ++ rest) :=
        ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨top, rfl⟩))))))),
          rfl, rfl, by simp only [τ, top, StackOp.toPush_stay_append_tail]⟩
      refine ⟨[τ], (.acc, List.replicate m .sa ++ rest),
        (PDA.isRunFrom_singleton _ _ _ _).mpr hst, rfl,
        noTrailingEps_singleton_some rfl, by simp [τ], ?_⟩
      intro idx hidx ch hch
      have h0 : idx = 0 := by simpa using hidx
      subst h0; simp at hch; subst hch
      simp [pdaB2Resolver, hpre, τ, top]
  | succ k ih =>
      cases m with
      | zero => omega
      | succ m' =>
          let τ : PDATransition B2State AlphaB2 B2Stack := ⟨.p2, some .sa, some .b, .p2, .pop⟩
          have hst : pdaB2.step (.p2, List.replicate (m' + 1) .sa ++ rest) τ
              (.p2, List.replicate m' .sa ++ rest) :=
            ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))),
              rfl, by simp [τ, List.replicate_succ], by simp [τ, List.replicate_succ, StackOp.toPush]⟩
          have hpre' : evalRunConfig pdaB2.initConfig (ρ_pre ++ [τ]) =
              (.p2, List.replicate m' .sa ++ rest) := by
            rw [evalRunConfig_append, hpre, evalRunConfig, evalRunConfig]
            simp [τ, List.replicate_succ, StackOp.toPush]
          rcases ih m' (Nat.le_of_succ_le_succ hkm) (ρ_pre ++ [τ]) hpre' with
            ⟨ρ_suf, c_end, hrun, hacc, hnte, hlab, hres⟩
          have hne : ρ_suf ≠ [] := by intro h; rw [h] at hlab; simp at hlab
          refine ⟨τ :: ρ_suf, c_end, ⟨_, hst, hrun⟩, hacc,
            noTrailingEps_append_of_ne_nil (ρ₁ := [τ]) hne hnte,
            by simp [τ, List.replicate_succ, hlab], ?_⟩
          intro idx hidx ch hch
          cases idx with
          | zero =>
              simp [List.replicate_succ] at hch; subst hch
              simp [pdaB2Resolver, hpre, τ]
          | succ idx' =>
              have hch' : (List.replicate k .b ++ [.dollar])[(runLabel (ρ_suf.take idx')).length]? =
                  some ch := by simpa [τ, List.replicate_succ] using hch
              simpa [List.append_assoc] using hres idx' (Nat.lt_of_succ_lt_succ hidx) ch hch'

/-- Helper: builds the `p1` erase-then-`p2` run of `pdaB2` when `j < i`. -/
private theorem pdaB2_run_p1 (j i k : ℕ) (hki : k ≤ i)
    (ρ_pre : List (PDATransition B2State AlphaB2 B2Stack))
    (hpre : evalRunConfig pdaB2.initConfig ρ_pre =
      (.p1, List.replicate j .sa ++ .sd :: List.replicate i .sa)) :
    ∃ ρ_suf c_end,
      pdaB2.IsRunFrom (.p1, List.replicate j .sa ++ .sd :: List.replicate i .sa) ρ_suf c_end ∧
      c_end.1 = .acc ∧ NoTrailingEps ρ_suf ∧
      runLabel ρ_suf = List.replicate k .b ++ [.dollar] ∧
      ∀ (idx : ℕ) (hidx : idx < ρ_suf.length) (ch : AlphaB2),
        (List.replicate k .b ++ [.dollar])[(runLabel (ρ_suf.take idx)).length]? = some ch →
        ρ_suf[idx]'hidx = pdaB2Resolver (ρ_pre ++ ρ_suf.take idx) ch := by
  induction j generalizing ρ_pre with
  | zero =>
      let τ : PDATransition B2State AlphaB2 B2Stack := ⟨.p1, some .sd, none, .p2, .pop⟩
      have hst : pdaB2.step (.p1, .sd :: List.replicate i .sa) τ
          (.p2, List.replicate i .sa ++ []) :=
        ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))),
          rfl, rfl, by simp [τ, StackOp.toPush]⟩
      have hpre' : evalRunConfig pdaB2.initConfig (ρ_pre ++ [τ]) =
          (.p2, List.replicate i .sa ++ []) := by
        rw [evalRunConfig_append, hpre, evalRunConfig, evalRunConfig]; simp [τ, StackOp.toPush]
      rcases pdaB2_run_p2 k i hki [] (ρ_pre ++ [τ]) hpre' with
        ⟨ρ_suf, c_end, hrun, hacc, hnte, hlab, hres⟩
      have hne : ρ_suf ≠ [] := by intro h; rw [h] at hlab; simp at hlab
      refine ⟨τ :: ρ_suf, c_end, ⟨_, by simpa using hst, hrun⟩, hacc,
        noTrailingEps_append_of_ne_nil (ρ₁ := [τ]) hne hnte, by simpa [τ] using hlab, ?_⟩
      intro idx hidx ch hch
      cases idx with
      | zero => simp [pdaB2Resolver, hpre, τ]
      | succ idx' =>
          have hch' : (List.replicate k .b ++ [.dollar])[(runLabel (ρ_suf.take idx')).length]? =
              some ch := by simpa [τ] using hch
          simpa [List.append_assoc] using hres idx' (Nat.lt_of_succ_lt_succ hidx) ch hch'
  | succ j ih =>
      let τ : PDATransition B2State AlphaB2 B2Stack := ⟨.p1, some .sa, none, .p1, .pop⟩
      have hst : pdaB2.step (.p1, List.replicate (j + 1) .sa ++ .sd :: List.replicate i .sa) τ
          (.p1, List.replicate j .sa ++ .sd :: List.replicate i .sa) :=
        ⟨Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))),
          rfl, by simp [τ, List.replicate_succ], by simp [τ, List.replicate_succ, StackOp.toPush]⟩
      have hpre' : evalRunConfig pdaB2.initConfig (ρ_pre ++ [τ]) =
          (.p1, List.replicate j .sa ++ .sd :: List.replicate i .sa) := by
        rw [evalRunConfig_append, hpre, evalRunConfig, evalRunConfig]
        simp [τ, List.replicate_succ, StackOp.toPush]
      rcases ih (ρ_pre ++ [τ]) hpre' with ⟨ρ_suf, c_end, hrun, hacc, hnte, hlab, hres⟩
      have hne : ρ_suf ≠ [] := by intro h; rw [h] at hlab; simp at hlab
      refine ⟨τ :: ρ_suf, c_end, ⟨_, hst, hrun⟩, hacc,
        noTrailingEps_append_of_ne_nil (ρ₁ := [τ]) hne hnte, by simpa [τ] using hlab, ?_⟩
      intro idx hidx ch hch
      cases idx with
      | zero => simp [pdaB2Resolver, hpre, List.replicate_succ, τ]
      | succ idx' =>
          have hch' : (List.replicate k .b ++ [.dollar])[(runLabel (ρ_suf.take idx')).length]? =
              some ch := by simpa [τ] using hch
          simpa [List.append_assoc] using hres idx' (Nat.lt_of_succ_lt_succ hidx) ch hch'

/-- Helper: builds a resolver-following prefix run pushing `a^n` in state `q1` or `q2`. -/
private theorem pdaB2_push_as (st : B2State) (hst : st = .q1 ∨ st = .q2) (n : ℕ)
    (base : List B2Stack) (ρ_pre : List (PDATransition B2State AlphaB2 B2Stack))
    (hpre : evalRunConfig pdaB2.initConfig ρ_pre = (st, base)) :
    ∃ ρ_a, ρ_a.length = n ∧
      pdaB2.IsRunFrom (st, base) ρ_a (st, List.replicate n .sa ++ base) ∧
      (∀ idx, idx ≤ n → runLabel (ρ_a.take idx) = List.replicate idx .a) ∧
      ∀ (idx : ℕ) (hidx : idx < ρ_a.length),
        ρ_a[idx]'hidx = pdaB2Resolver (ρ_pre ++ ρ_a.take idx) .a := by
  induction n generalizing base ρ_pre with
  | zero =>
      exact ⟨[], rfl, rfl, fun idx h => by simp [Nat.eq_zero_of_le_zero h],
        fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
      let τ : PDATransition B2State AlphaB2 B2Stack :=
        ⟨st, base.head?, some .a, st, StackOp.pushOn base.head? .sa⟩
      have htr : pdaB2.trans τ := by
        rcases hst with rfl | rfl
        · exact Or.inl ⟨base.head?, rfl⟩
        · exact Or.inr (Or.inr (Or.inl ⟨base.head?, rfl⟩))
      have hstep : pdaB2.step (st, base) τ (st, .sa :: base) :=
        ⟨htr, rfl, rfl, by simp [τ]⟩
      have hres0 : τ = pdaB2Resolver ρ_pre .a := by
        rcases hst with rfl | rfl <;> simp [pdaB2Resolver, hpre, τ]
      have hpre' : evalRunConfig pdaB2.initConfig (ρ_pre ++ [τ]) = (st, .sa :: base) := by
        rw [evalRunConfig_append, hpre, evalRunConfig, evalRunConfig]; simp [τ]
      rcases ih (.sa :: base) (ρ_pre ++ [τ]) hpre' with ⟨ρ_a, hlen, hrun, htk, hres⟩
      have hrep : List.replicate n .sa ++ .sa :: base = List.replicate (n + 1) .sa ++ base := by
        rw [List.replicate_succ']; simp [List.append_assoc]
      refine ⟨τ :: ρ_a, by simp [hlen], ⟨(st, .sa :: base), hstep, hrep ▸ hrun⟩, ?_, ?_⟩
      · intro idx hidx
        cases idx with
        | zero => rfl
        | succ idx' => simp [τ, List.replicate_succ, htk idx' (Nat.le_of_succ_le_succ hidx)]
      · intro idx hidx
        cases idx with
        | zero => simpa using hres0
        | succ idx' => simpa [List.append_assoc] using hres idx' (Nat.lt_of_succ_lt_succ hidx)

/-- Helper: exact `takeWhile`/`dropWhile` stack counts on `replicate j .sa ++ .sd :: replicate i .sa`. -/
private theorem b2Stack_counts (j i : ℕ) :
    ((List.replicate j B2Stack.sa ++ B2Stack.sd :: List.replicate i B2Stack.sa).takeWhile
      (· == B2Stack.sa)).length = j ∧
    (((List.replicate j B2Stack.sa ++ B2Stack.sd :: List.replicate i B2Stack.sa).dropWhile
      (· == B2Stack.sa)).tail).length = i := by
  induction j with
  | zero => simp
  | succ j ih => simp [List.replicate_succ]

/-- **`Lemma 4.2` (`B₂ ∈ HD-CFL`, GJLZ24):** The language `B₂ = {a^i $ a^j $ b^k $ | k ≤ max(i, j)}`
is recognized by the 5-state history-deterministic pushdown automaton `pdaB2`. -/
theorem gjlz24_lemma_4_2 : IsHDCFL langB2 := by
  have hcomplete : ∀ w, langB2 w →
      ∃ ρ c_end, pdaB2.IsRun ρ c_end ∧ pdaB2.final c_end.1 ∧ FollowsResolver pdaB2Resolver w ρ := by
    rintro w ⟨i, j, k, hkm, rfl⟩
    rcases pdaB2_push_as .q1 (Or.inl rfl) i [] [] rfl with ⟨ρ1, hlen1, hr1, htk1, hres1⟩
    have hl1 : runLabel ρ1 = List.replicate i .a := by
      have h := htk1 i (le_refl i); rw [← hlen1, List.take_length, hlen1] at h; exact h
    let s1 : List B2Stack := List.replicate i .sa
    have he1 : evalRunConfig pdaB2.initConfig ρ1 = (.q1, s1) := by
      simpa [PDA.initConfig, pdaB2, s1] using evalRunConfig_eq_of_isRunFrom hr1
    let τd1 : PDATransition B2State AlphaB2 B2Stack :=
      ⟨.q1, s1.head?, some .dollar, .q2, StackOp.pushOn s1.head? .sd⟩
    have hsd1 : pdaB2.step (.q1, s1) τd1 (.q2, .sd :: s1) :=
      ⟨Or.inr (Or.inl ⟨s1.head?, rfl⟩), rfl, rfl, by simp [τd1]⟩
    have hr1d : pdaB2.IsRun (ρ1 ++ [τd1]) (.q2, .sd :: s1) :=
      (PDA.isRunFrom_append _ _ _ _ _).mpr ⟨_, by simpa [PDA.initConfig, pdaB2, s1] using hr1,
        (PDA.isRunFrom_singleton _ _ _ _).mpr hsd1⟩
    have he1d : evalRunConfig pdaB2.initConfig (ρ1 ++ [τd1]) = (.q2, .sd :: s1) :=
      evalRunConfig_eq_of_isRunFrom hr1d
    rcases pdaB2_push_as .q2 (Or.inr rfl) j (.sd :: s1) (ρ1 ++ [τd1]) he1d with
      ⟨ρ2, hlen2, hr2, htk2, hres2⟩
    have hl2 : runLabel ρ2 = List.replicate j .a := by
      have h := htk2 j (le_refl j); rw [← hlen2, List.take_length, hlen2] at h; exact h
    let s2 : List B2Stack := List.replicate j .sa ++ .sd :: s1
    have hr12 : pdaB2.IsRun (ρ1 ++ [τd1] ++ ρ2) (.q2, s2) :=
      (PDA.isRunFrom_append _ _ _ _ _).mpr ⟨_, hr1d, hr2⟩
    have he12 : evalRunConfig pdaB2.initConfig (ρ1 ++ [τd1] ++ ρ2) = (.q2, s2) :=
      evalRunConfig_eq_of_isRunFrom hr12
    let nextSt : B2State := if j < i then .p1 else .p2
    let τd2 : PDATransition B2State AlphaB2 B2Stack :=
      ⟨.q2, s2.head?, some .dollar, nextSt, StackOp.stay s2.head?⟩
    have hsd2 : pdaB2.step (.q2, s2) τd2 (nextSt, s2) := by
      refine ⟨?_, rfl, rfl, by simp [τd2]⟩
      by_cases hji : j < i
      · simp only [τd2, nextSt, hji, ↓reduceIte]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s2.head?, rfl⟩)))
      · simp only [τd2, nextSt, hji, ↓reduceIte]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s2.head?, rfl⟩))))
    let ρ_pre := ρ1 ++ [τd1] ++ ρ2 ++ [τd2]
    have hr_pre : pdaB2.IsRun ρ_pre (nextSt, s2) :=
      (PDA.isRunFrom_append _ _ _ _ _).mpr ⟨_, hr12, (PDA.isRunFrom_singleton _ _ _ _).mpr hsd2⟩
    have he_pre : evalRunConfig pdaB2.initConfig ρ_pre = (nextSt, s2) :=
      evalRunConfig_eq_of_isRunFrom hr_pre
    have hl_pre : runLabel ρ_pre =
        List.replicate i .a ++ [.dollar] ++ List.replicate j .a ++ [.dollar] := by
      simp [ρ_pre, hl1, hl2, τd1, τd2, List.append_assoc]
    have hsuf_ex : ∃ ρ_suf c_end, pdaB2.IsRunFrom (nextSt, s2) ρ_suf c_end ∧
        c_end.1 = .acc ∧ NoTrailingEps ρ_suf ∧
        runLabel ρ_suf = List.replicate k .b ++ [.dollar] ∧
        ∀ (idx : ℕ) (hidx : idx < ρ_suf.length) (ch : AlphaB2),
          (List.replicate k .b ++ [.dollar])[(runLabel (ρ_suf.take idx)).length]? = some ch →
          ρ_suf[idx]'hidx = pdaB2Resolver (ρ_pre ++ ρ_suf.take idx) ch := by
      by_cases hji : j < i
      · have hns : nextSt = .p1 := by simp [nextSt, hji]
        rw [hns] at he_pre ⊢; exact pdaB2_run_p1 j i k (by omega) ρ_pre he_pre
      · have hns : nextSt = .p2 := by simp [nextSt, hji]
        rw [hns] at he_pre ⊢; exact pdaB2_run_p2 k j (by omega) (.sd :: s1) ρ_pre he_pre
    rcases hsuf_ex with ⟨ρ_suf, c_end, hr_suf, hacc, hnte_suf, hl_suf, hres_suf⟩
    let ρ_full := ρ_pre ++ ρ_suf
    have hne_suf : ρ_suf ≠ [] := by intro h; rw [h] at hl_suf; simp at hl_suf
    have hnte1 : NoTrailingEps ρ1 := noTrailingEps_of_runLabel_length (by rw [hl1, hlen1]; simp)
    have hnte2 : NoTrailingEps ρ2 := noTrailingEps_of_runLabel_length (by rw [hl2, hlen2]; simp)
    have hnte_d1 : NoTrailingEps [τd1] := noTrailingEps_singleton_some rfl
    have hnte_d2 : NoTrailingEps [τd2] := noTrailingEps_singleton_some rfl
    have hres_a1 : ∀ (idx : ℕ) (hidx : idx < ρ1.length) (ch : AlphaB2),
        (List.replicate i .a)[(runLabel (ρ1.take idx)).length]? = some ch →
        ρ1[idx]'hidx = pdaB2Resolver ([] ++ ρ1.take idx) ch := by
      intro idx hidx ch hch
      rw [htk1 idx (by omega), List.length_replicate] at hch
      simp [show idx < i by omega] at hch; subst hch
      simpa using hres1 idx hidx
    have hres_d1 : ∀ (idx : ℕ) (hidx : idx < [τd1].length) (ch : AlphaB2),
        ([AlphaB2.dollar])[(runLabel ([τd1].take idx)).length]? = some ch →
        [τd1][idx]'hidx = pdaB2Resolver ([] ++ ρ1 ++ [τd1].take idx) ch := by
      intro idx hidx ch hch
      have h0 : idx = 0 := by simpa using hidx
      subst h0; simp at hch; subst hch; simp [pdaB2Resolver, he1, τd1]
    have hres_1d := followsResolver_append hnte1 hl1 hres_a1 hres_d1
    have hres_a2 : ∀ (idx : ℕ) (hidx : idx < ρ2.length) (ch : AlphaB2),
        (List.replicate j .a)[(runLabel (ρ2.take idx)).length]? = some ch →
        ρ2[idx]'hidx = pdaB2Resolver ([] ++ (ρ1 ++ [τd1]) ++ ρ2.take idx) ch := by
      intro idx hidx ch hch
      rw [htk2 idx (by omega), List.length_replicate] at hch
      simp [show idx < j by omega] at hch; subst hch
      simpa using hres2 idx hidx
    have hres_12 := followsResolver_append (noTrailingEps_append_of_ne_nil (by simp) hnte_d1)
      (by simp [hl1, τd1]) hres_1d hres_a2
    have hres_d2 : ∀ (idx : ℕ) (hidx : idx < [τd2].length) (ch : AlphaB2),
        ([AlphaB2.dollar])[(runLabel ([τd2].take idx)).length]? = some ch →
        [τd2][idx]'hidx = pdaB2Resolver ([] ++ (ρ1 ++ [τd1] ++ ρ2) ++ [τd2].take idx) ch := by
      intro idx hidx ch hch
      have h0 : idx = 0 := by simpa using hidx
      subst h0; simp at hch; subst hch
      simp only [List.nil_append, List.take_zero, List.append_nil, List.getElem_cons_zero]
      unfold pdaB2Resolver; dsimp only; rw [he12]; dsimp only
      rcases b2Stack_counts j i with ⟨hcj, hci⟩
      simp only [s2, s1] at hcj hci ⊢; rw [hcj, hci]
      by_cases hji : j < i <;> simp [τd2, nextSt, hji, s2]
    have hnte_12 : NoTrailingEps (ρ1 ++ [τd1] ++ ρ2) := by
      cases h2 : ρ2 with
      | nil => simpa [h2] using noTrailingEps_append_of_ne_nil (ρ₁ := ρ1) (by simp) hnte_d1
      | cons _ _ => exact noTrailingEps_append_of_ne_nil (ρ₁ := ρ1 ++ [τd1]) (by simp) (h2 ▸ hnte2)
    have hres_pre := followsResolver_append hnte_12 (by simp [hl1, hl2, τd1, List.append_assoc])
      hres_12 hres_d2
    have hres_all := followsResolver_append (noTrailingEps_append_of_ne_nil (by simp) hnte_d2)
      hl_pre hres_pre (by simpa [ρ_pre] using hres_suf)
    refine ⟨ρ_full, c_end, (PDA.isRunFrom_append _ _ _ _ _).mpr ⟨_, hr_pre, hr_suf⟩, hacc,
      noTrailingEps_append_of_ne_nil hne_suf hnte_suf,
      by simp [ρ_full, hl_pre, hl_suf, List.append_assoc], ?_⟩
    intro idx hidx ch hch
    simpa [ρ_full, ρ_pre, List.append_assoc] using
      hres_all idx hidx ch (by simpa [ρ_full, ρ_pre, List.append_assoc] using hch)
  have hiff : ∀ w, pdaB2.Accepts w ↔ langB2 w := by
    intro w
    constructor
    · rintro ⟨ρ, c_end, hr, rfl, hf⟩
      rcases pdaB2_sound_q1 ρ 0 c_end hr hf with ⟨i, j, k, hk, hlab⟩
      exact ⟨i, j, k, by simpa using hk, hlab⟩
    · intro hw
      rcases hcomplete w hw with ⟨ρ, c_end, hr, hf, hfol⟩
      exact ⟨ρ, c_end, hr, hfol.2.1, hf⟩
  exact ⟨B2State, B2Stack, inferInstance, inferInstance, inferInstance, inferInstance, pdaB2,
    ⟨pdaB2Resolver, fun w hw => hcomplete w ((hiff w).mp hw)⟩, hiff⟩

/-- 5-state `RS59DFA` recognizing the regular filter `A = a* $ a* $ b* $` (Lemma 4.3). -/
def filterDFAB2 : RS59DFA (Fin 5) AlphaB2 where
  start := 0
  step
    | ⟨0, _⟩, .a => 0 | ⟨0, _⟩, .dollar => 1 | ⟨0, _⟩, .b => 4
    | ⟨1, _⟩, .a => 1 | ⟨1, _⟩, .dollar => 2 | ⟨1, _⟩, .b => 4
    | ⟨2, _⟩, .b => 2 | ⟨2, _⟩, .dollar => 3 | ⟨2, _⟩, .a => 4
    | ⟨3, _⟩, _ => 4
    | ⟨4, _⟩, _ => 4
  accept q := q == 3

/-- Exact characterization of `filterDFAB2.accepts`: `w ∈ a* $ a* $ b* $`. -/
theorem filterDFAB2_accepts_iff (w : List AlphaB2) :
    filterDFAB2.accepts w ↔
      ∃ i j k : ℕ, w = List.replicate i .a ++ [.dollar] ++ List.replicate j .a ++ [.dollar] ++
        List.replicate k .b ++ [.dollar] := by
  have hdead : ∀ u, filterDFAB2.evalFrom 4 u = 4 := by
    intro u; induction u with | nil => rfl | cons _ _ ih => exact ih
  have h3 : ∀ u, filterDFAB2.evalFrom 3 u = 3 ↔ u = [] := by
    intro u; cases u with
    | nil => simp
    | cons _ xs =>
        change filterDFAB2.evalFrom 4 xs = 3 ↔ _
        rw [hdead]; exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  have h2 : ∀ u, filterDFAB2.evalFrom 2 u = 3 ↔ ∃ k, u = List.replicate k .b ++ [.dollar] := by
    intro u; induction u with
    | nil => exact ⟨fun h => (by cases h), fun ⟨k, hk⟩ => by cases k <;> simp at hk⟩
    | cons x xs ih =>
        cases x with
        | a => change filterDFAB2.evalFrom 4 xs = 3 ↔ _; rw [hdead]
               exact ⟨fun h => (by cases h), fun ⟨k, hk⟩ => by cases k <;> simp [List.replicate_succ] at hk⟩
        | b => change filterDFAB2.evalFrom 2 xs = 3 ↔ _; rw [ih]
               exact ⟨fun ⟨k, hk⟩ => ⟨k + 1, by simp [List.replicate_succ, hk]⟩,
                 fun ⟨k, hk⟩ => by
                   cases k with
                   | zero => simp at hk
                   | succ k' => simp [List.replicate_succ] at hk; exact ⟨k', hk⟩⟩
        | dollar => change filterDFAB2.evalFrom 3 xs = 3 ↔ _; rw [h3]
                    exact ⟨fun h => ⟨0, by simp [h]⟩, fun ⟨k, hk⟩ => by
                      cases k with | zero => simpa using hk | succ k' => simp [List.replicate_succ] at hk⟩
  have h1 : ∀ u, filterDFAB2.evalFrom 1 u = 3 ↔
      ∃ j k, u = List.replicate j .a ++ [.dollar] ++ List.replicate k .b ++ [.dollar] := by
    intro u; induction u with
    | nil => exact ⟨fun h => (by cases h), fun ⟨j, _, hk⟩ => by cases j <;> simp at hk⟩
    | cons x xs ih =>
        cases x with
        | b => change filterDFAB2.evalFrom 4 xs = 3 ↔ _; rw [hdead]
               exact ⟨fun h => (by cases h), fun ⟨j, _, hk⟩ => by cases j <;> simp [List.replicate_succ] at hk⟩
        | a => change filterDFAB2.evalFrom 1 xs = 3 ↔ _; rw [ih]
               exact ⟨fun ⟨j, k, hk⟩ => ⟨j + 1, k, by simp [List.replicate_succ, hk, List.append_assoc]⟩,
                 fun ⟨j, k, hk⟩ => by
                   cases j with
                   | zero => simp at hk
                   | succ j' =>
                     simp [List.replicate_succ, List.append_assoc] at hk
                     exact ⟨j', k, by simpa [List.append_assoc] using hk⟩⟩
        | dollar => change filterDFAB2.evalFrom 2 xs = 3 ↔ _; rw [h2]
                    exact ⟨fun ⟨k, hk⟩ => ⟨0, k, by simp [hk]⟩, fun ⟨j, k, hk⟩ => by
                      cases j with | zero => exact ⟨k, by simpa using hk⟩ | succ j' => simp [List.replicate_succ] at hk⟩
  have h0 : ∀ u, filterDFAB2.evalFrom 0 u = 3 ↔
      ∃ i j k, u = List.replicate i .a ++ [.dollar] ++ List.replicate j .a ++ [.dollar] ++
        List.replicate k .b ++ [.dollar] := by
    intro u; induction u with
    | nil => exact ⟨fun h => (by cases h), fun ⟨i, _, _, hk⟩ => by cases i <;> simp at hk⟩
    | cons x xs ih =>
        cases x with
        | b => change filterDFAB2.evalFrom 4 xs = 3 ↔ _; rw [hdead]
               exact ⟨fun h => (by cases h), fun ⟨i, _, _, hk⟩ => by cases i <;> simp [List.replicate_succ] at hk⟩
        | a => change filterDFAB2.evalFrom 0 xs = 3 ↔ _; rw [ih]
               exact ⟨fun ⟨i, j, k, hk⟩ => ⟨i + 1, j, k, by simp [List.replicate_succ, hk, List.append_assoc]⟩,
                 fun ⟨i, j, k, hk⟩ => by
                   cases i with
                   | zero => simp at hk
                   | succ i' =>
                     simp [List.replicate_succ, List.append_assoc] at hk
                     exact ⟨i', j, k, by simpa [List.append_assoc] using hk⟩⟩
        | dollar => change filterDFAB2.evalFrom 1 xs = 3 ↔ _; rw [h1]
                    exact ⟨fun ⟨j, k, hk⟩ => ⟨0, j, k, by simp [hk, List.append_assoc]⟩, fun ⟨i, j, k, hk⟩ => by
                      cases i with
                      | zero => exact ⟨j, k, by simpa [List.append_assoc] using hk⟩
                      | succ i' => simp [List.replicate_succ] at hk⟩
  unfold RS59DFA.accepts RS59DFA.eval; simpa [filterDFAB2] using h0 w

/-- **`Lemma 4.3` (`B₂ᶜ ∉ CFL`, GJLZ24):** The complement of `B₂` is not a context-free language. -/
theorem gjlz24_lemma_4_3 : ¬ IsPDA_CFL (fun w => ¬ langB2 w) := by
  intro hcfl
  have hinter : Ogden68.IsCFL (fun w => ¬ langB2 w ∧ filterDFAB2.accepts w) :=
    ogden_isCFL_inter_rs59DFA (isPDA_CFL_imp_ogden_isCFL hcfl) filterDFAB2
  rcases Ogden68.isCFL_satisfiesBarHillel hinter with ⟨p, hp1, hpump⟩
  let z : List AlphaB2 := List.replicate p .a ++ [.dollar] ++ List.replicate p .a ++ [.dollar] ++
    List.replicate (p + 1) .b ++ [.dollar]
  have htake_a_rep : ∀ n (r : List AlphaB2),
      ((List.replicate n AlphaB2.a ++ AlphaB2.dollar :: r).takeWhile (· == AlphaB2.a)).length = n := by
    intro n r; induction n with | zero => simp | succ n ih => simp [List.replicate_succ]
  have hz_not : ¬ langB2 z := by
    rintro ⟨i, j, k, hkm, heq⟩
    have hi : p = i := by
      have htw := congrArg (fun l => (l.takeWhile (· == .a)).length) heq
      simpa [z, List.append_assoc, htake_a_rep] using htw
    subst hi
    have hdrop : List.replicate p AlphaB2.a ++ [AlphaB2.dollar] ++ List.replicate (p + 1) AlphaB2.b ++
          [AlphaB2.dollar] =
        List.replicate j AlphaB2.a ++ [AlphaB2.dollar] ++ List.replicate k AlphaB2.b ++
          [AlphaB2.dollar] := by
      have h1 : (List.replicate p AlphaB2.a ++ [AlphaB2.dollar]) ++
          (List.replicate p AlphaB2.a ++ [AlphaB2.dollar] ++
            List.replicate (p + 1) AlphaB2.b ++ [AlphaB2.dollar]) =
        (List.replicate p AlphaB2.a ++ [AlphaB2.dollar]) ++
          (List.replicate j AlphaB2.a ++ [AlphaB2.dollar] ++
            List.replicate k AlphaB2.b ++ [AlphaB2.dollar]) := by
        simpa [z, List.append_assoc] using heq
      exact List.append_cancel_left h1
    have ha2 := congrArg (List.count AlphaB2.a) hdrop
    have hb2 := congrArg (List.count AlphaB2.b) hdrop
    simp [List.count_replicate] at ha2 hb2; omega
  have hz_mem : ¬ langB2 z ∧ filterDFAB2.accepts z :=
    ⟨hz_not, (filterDFAB2_accepts_iff z).mpr ⟨p, p, p + 1, rfl⟩⟩
  rcases hpump z hz_mem (by simp [z]) with ⟨u, v, w, x, y, hzEq, hvx, _, _, hiter⟩
  have h2 := hiter 2
  have h0 := hiter 0
  rcases (filterDFAB2_accepts_iff _).mp h2.2 with ⟨i2, j2, k2, heq2⟩
  rcases (filterDFAB2_accepts_iff _).mp h0.2 with ⟨i0, j0, k0, heq0⟩
  have hcnt_z : z.count .a = 2 * p ∧ z.count .b = p + 1 ∧ z.count .dollar = 3 := by
    simp [z, List.count_replicate]; omega
  have hcnt_parts : ∀ s : AlphaB2,
      z.count s = u.count s + v.count s + w.count s + x.count s + y.count s := by
    intro s; rw [← hzEq]; simp [List.count_append]; omega
  have hdol2 := congrArg (List.count .dollar) heq2
  simp [repeatList, List.count_append, List.count_replicate] at hdol2
  have hdol_z := hcnt_parts .dollar
  have hvd : v.count .dollar = 0 := by omega
  have hxd : x.count .dollar = 0 := by omega
  by_cases hvb : v.count .b = 0 ∧ x.count .b = 0
  · have hlen_a : ∀ l : List AlphaB2, l.count .b = 0 → l.count .dollar = 0 → l.count .a = l.length := by
      intro l hb hd; induction l with
      | nil => rfl
      | cons c cs ih =>
          cases c with
          | a => simp [ih (by simpa using hb) (by simpa using hd)]
          | b => simp at hb
          | dollar => simp at hd
    have hva := hlen_a v hvb.1 hvd
    have hxa := hlen_a x hvb.2 hxd
    have ha2 := congrArg (List.count .a) heq2
    have hb2 := congrArg (List.count .b) heq2
    simp [repeatList, List.count_append, List.count_replicate] at ha2 hb2
    have hza := hcnt_parts .a; have hzb := hcnt_parts .b
    exact h2.1 ⟨i2, j2, k2, by omega, heq2⟩
  · have hb0 := congrArg (List.count .b) heq0
    simp [repeatList, List.count_append, List.count_replicate] at hb0
    have hzb := hcnt_parts .b
    have hk0 : k0 ≤ p := by omega
    let P_pref : List AlphaB2 := List.replicate p .a ++ [.dollar] ++ List.replicate p .a ++ [.dollar]
    let S_suf : List AlphaB2 := List.replicate (p + 1) .b ++ [.dollar]
    have hzPS : z = P_pref ++ S_suf := by simp [z, P_pref, S_suf, List.append_assoc]
    have hPlen : P_pref.length = 2 * p + 2 := by simp [P_pref]; omega
    have htake_eq : ∀ {a₁ a₂ b₁ b₂ : List AlphaB2} (k : ℕ),
        a₁ ++ a₂ = b₁ ++ b₂ → k ≤ a₁.length → k ≤ b₁.length → a₁.take k = b₁.take k := by
      intro a₁ a₂ b₁ b₂ k h ha hb
      have := congrArg (List.take k) h
      rwa [List.take_append_of_le_length ha, List.take_append_of_le_length hb] at this
    have hdrop_eq : ∀ {a₁ a₂ b₁ b₂ : List AlphaB2},
        a₁ ++ a₂ = b₁ ++ b₂ → b₁.length ≤ a₁.length → a₂ = b₂.drop (a₁.length - b₁.length) := by
      intro a₁ a₂ b₁ b₂ h hle
      have h1 := congrArg (List.drop a₁.length) h
      rw [List.drop_left, List.drop_append] at h1; simpa [List.drop_eq_nil_of_le hle] using h1
    have hb_past_P : ∀ l₁ m l₂ : List AlphaB2, l₁ ++ m ++ l₂ = z →
        m.count .dollar = 0 → 0 < m.count .b →
        2 * p + 2 ≤ l₁.length ∧ m.count .a = 0 ∧ l₂.count .a = 0 := by
      intro l₁ m l₂ hsp hmd hmb
      have hlm_gt : 2 * p + 2 < (l₁ ++ m).length := by
        by_contra hle
        have hsub : l₁ ++ m = P_pref.take (l₁ ++ m).length := by
          have h1 := htake_eq (l₁ ++ m).length (hsp.trans hzPS) (le_refl _) (by rw [hPlen]; omega)
          rwa [List.take_length] at h1
        have hnb : (l₁ ++ m).count .b = 0 := List.count_eq_zero.mpr (fun hm => by
          rw [hsub] at hm; have := List.mem_of_mem_take hm; simp [P_pref] at this)
        rw [List.count_append] at hnb; omega
      have hlm_d : 2 ≤ (l₁ ++ m).count .dollar := by
        have htk : (l₁ ++ m).take (2 * p + 2) = P_pref := by
          have h1 := htake_eq (2 * p + 2) (hsp.trans hzPS) (by omega) (by rw [hPlen])
          rw [← hPlen] at h1; rw [List.take_length] at h1; rwa [hPlen] at h1
        have h1 := congrArg (List.count .dollar) (List.take_append_drop (2 * p + 2) (l₁ ++ m))
        rw [htk, List.count_append] at h1
        have hPd : P_pref.count .dollar = 2 := by simp [P_pref, List.count_replicate]
        rw [hPd] at h1; omega
      have hl1_d : 2 ≤ l₁.count .dollar := by rw [List.count_append, hmd] at hlm_d; omega
      have hl1_ge : 2 * p + 2 ≤ l₁.length := by
        by_contra hlt
        let P0 : List AlphaB2 := List.replicate p .a ++ [.dollar] ++ List.replicate p .a
        have hP0len : P0.length = 2 * p + 1 := by simp [P0]; omega
        have h1 : l₁ = P_pref.take l₁.length := by
          have h2 := htake_eq l₁.length (show l₁ ++ (m ++ l₂) = P_pref ++ S_suf by
            simpa [List.append_assoc] using hsp.trans hzPS) (le_refl _) (by rw [hPlen]; omega)
          rwa [List.take_length] at h2
        have hsub : l₁ = P0.take l₁.length := by
          conv_lhs => rw [h1, show P_pref = P0 ++ [.dollar] from rfl,
            List.take_append_of_le_length (by rw [hP0len]; omega)]
        have h2 := congrArg (List.count .dollar) (List.take_append_drop l₁.length P0)
        rw [← hsub, List.count_append] at h2
        have hP0d : P0.count .dollar = 1 := by simp [P0, List.count_replicate]
        rw [hP0d] at h2; omega
      have hsuf : m ++ l₂ = S_suf.drop (l₁.length - (2 * p + 2)) := by
        have h1 := hdrop_eq (show l₁ ++ (m ++ l₂) = P_pref ++ S_suf by
          simpa [List.append_assoc] using hsp.trans hzPS) (by rw [hPlen]; omega)
        rwa [hPlen] at h1
      have hna : (m ++ l₂).count .a = 0 := List.count_eq_zero.mpr (fun hm => by
        rw [hsuf] at hm; have := List.mem_of_mem_drop hm; simp [S_suf] at this)
      rw [List.count_append] at hna; exact ⟨hl1_ge, by omega, by omega⟩
    have hmax : p ≤ max i0 j0 := by
      by_cases hvb0 : 0 < v.count .b
      · obtain ⟨_, hva0, hwxy_a⟩ := hb_past_P u v (w ++ x ++ y)
          (by simpa [List.append_assoc] using hzEq) hvd hvb0
        have hxa0 : x.count .a = 0 := by simp [List.count_append] at hwxy_a; omega
        have ha0 := congrArg (List.count .a) heq0
        simp [repeatList, List.count_append, List.count_replicate] at ha0
        have hza := hcnt_parts .a; omega
      · have hxb0 : 0 < x.count .b := by omega
        obtain ⟨huvw_ge, hxa0, _⟩ := hb_past_P (u ++ v ++ w) x y
          (by simpa [List.append_assoc] using hzEq) hxd hxb0
        let A1 : List AlphaB2 := List.replicate p .a ++ [.dollar]
        let R1 : List AlphaB2 :=
          List.replicate p .a ++ [.dollar] ++ List.replicate (p + 1) .b ++ [.dollar]
        have hzA1 : z = A1 ++ R1 := by simp [z, A1, R1, List.append_assoc]
        have hA1len : A1.length = p + 1 := by simp [A1]
        by_cases hu_le : u.length ≤ p
        · have huv_le : (u ++ v).length ≤ p := by
            by_contra hgt
            have hu_d : u.count .dollar = 0 := by
              have hsub : u = (List.replicate p AlphaB2.a).take u.length := by
                have h1 := htake_eq u.length (show u ++ (v ++ w ++ x ++ y) =
                    List.replicate p .a ++ (.dollar :: R1) by
                  simpa [A1, List.append_assoc] using hzEq.trans hzA1) (le_refl _) (by simp; omega)
                rwa [List.take_length] at h1
              exact List.count_eq_zero.mpr (fun hm => by
                rw [hsub] at hm; have := List.mem_of_mem_take hm; simp at this)
            have htk : (u ++ v).take (p + 1) = A1 := by
              have h1 := htake_eq (p + 1) (show (u ++ v) ++ (w ++ x ++ y) = A1 ++ R1 by
                simpa [List.append_assoc] using hzEq.trans hzA1) (by omega) (by rw [hA1len])
              rw [← hA1len] at h1; rw [List.take_length] at h1; rwa [hA1len] at h1
            have h1 := congrArg (List.count .dollar) (List.take_append_drop (p + 1) (u ++ v))
            rw [htk] at h1
            have h1' : A1.count .dollar + ((u ++ v).drop (p + 1)).count .dollar =
                u.count .dollar + v.count .dollar := by simpa [List.count_append] using h1
            simp [A1, hu_d, hvd, List.count_replicate] at h1'
          have huv_rep : u ++ v = List.replicate (u ++ v).length .a := by
            have h1 := htake_eq (u ++ v).length (show (u ++ v) ++ (w ++ x ++ y) =
                List.replicate p .a ++ (.dollar :: R1) by
              simpa [A1, List.append_assoc] using hzEq.trans hzA1) (le_refl _)
              (by rw [List.length_replicate]; exact huv_le)
            rw [List.take_length, List.take_replicate, Nat.min_eq_left huv_le] at h1; exact h1
          have hu_rep : u = List.replicate u.length .a := by
            have h1 := congrArg (List.take u.length) huv_rep
            rwa [List.take_left, List.take_replicate, Nat.min_eq_left (by simp)] at h1
          have hv_rep : v = List.replicate v.length .a := by
            have h1 := congrArg (List.drop u.length) huv_rep
            rw [List.drop_left, List.drop_replicate] at h1; simpa [Nat.add_sub_cancel_left] using h1
          have hw_pref : w.take (p + 1 - (u ++ v).length) =
              List.replicate (p - (u ++ v).length) .a ++ [.dollar] := by
            have h1 := congrArg (List.drop (u ++ v).length)
              (show (u ++ v) ++ (w ++ (x ++ y)) = List.replicate p .a ++ (.dollar :: R1) by
                simpa [A1, List.append_assoc] using hzEq.trans hzA1)
            rw [List.drop_left, List.drop_append, List.drop_replicate] at h1
            have hsub0 : (u ++ v).length - (List.replicate p AlphaB2.a).length = 0 := by
              rw [List.length_replicate]; omega
            rw [hsub0, List.drop_zero] at h1
            let B1 : List AlphaB2 := List.replicate (p - (u ++ v).length) .a ++ [.dollar]
            have hB1len : B1.length = p + 1 - (u ++ v).length := by simp [B1] at huv_le ⊢; omega
            have hle_w : p + 1 - (u ++ v).length ≤ w.length := by simp at huvw_ge huv_le ⊢; omega
            have h2 := htake_eq (p + 1 - (u ++ v).length) (show w ++ (x ++ y) = B1 ++ R1 by
              simpa [B1, List.append_assoc] using h1) hle_w (by rw [hB1len])
            rw [← hB1len] at h2; rw [List.take_length] at h2; rw [hB1len] at h2; exact h2
          have huwy_pref : ∃ r, u ++ w ++ y = List.replicate (p - v.length) .a ++ .dollar :: r := by
            refine ⟨w.drop (p + 1 - (u ++ v).length) ++ y, ?_⟩
            have hsum : u.length + (p - (u ++ v).length) = p - v.length := by simp at huv_le ⊢; omega
            calc u ++ w ++ y
                = List.replicate u.length .a ++
                    ((List.replicate (p - (u ++ v).length) .a ++ [.dollar]) ++
                      w.drop (p + 1 - (u ++ v).length)) ++ y := by
                    conv_lhs => rw [hu_rep, ← List.take_append_drop (p + 1 - (u ++ v).length) w, hw_pref]
              _ = (List.replicate u.length .a ++ List.replicate (p - (u ++ v).length) .a) ++
                    .dollar :: (w.drop (p + 1 - (u ++ v).length) ++ y) := by
                    simp only [List.append_assoc, List.cons_append, List.nil_append]
              _ = List.replicate (p - v.length) .a ++ .dollar :: (w.drop (p + 1 - (u ++ v).length) ++ y) := by
                    rw [← List.replicate_add, hsum]
          rcases huwy_pref with ⟨r, hr⟩
          have hi0_eq : i0 = p - v.length := by
            have h1 := congrArg (fun l => (l.takeWhile (· == .a)).length)
              (hr.symm.trans (by simpa [repeatList] using heq0))
            simpa [List.append_assoc, htake_a_rep] using h1.symm
          have hva : v.count .a = v.length := by rw [hv_rep]; simp
          have ha0 := congrArg (List.count .a) heq0
          simp [repeatList, List.count_append, List.count_replicate] at ha0
          have hza := hcnt_parts .a; omega
        · have hu_pref : u.take (p + 1) = A1 := by
            have h1 := htake_eq (p + 1) (show u ++ (v ++ w ++ x ++ y) = A1 ++ R1 by
              simpa [List.append_assoc] using hzEq.trans hzA1) (by omega) (by rw [hA1len])
            rw [← hA1len] at h1; rw [List.take_length] at h1; rwa [hA1len] at h1
          have hi0_eq : i0 = p := by
            have huwy_eq : u ++ w ++ y = List.replicate p .a ++ .dollar :: (u.drop (p + 1) ++ w ++ y) := by
              conv_lhs => rw [← List.take_append_drop (p + 1) u, hu_pref]
              simp only [A1, List.append_assoc, List.cons_append, List.nil_append]
            have h1 := congrArg (fun l => (l.takeWhile (· == .a)).length)
              (huwy_eq.symm.trans (by simpa [repeatList] using heq0))
            simpa [List.append_assoc, htake_a_rep] using h1.symm
          omega
    exact h0.1 ⟨i0, j0, k0, le_trans hk0 hmax, heq0⟩

end PNP.GJLZ24
