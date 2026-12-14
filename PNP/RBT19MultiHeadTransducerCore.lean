/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import PNP.EM65FiniteTransducerCore
import PNP.RS59FiniteAutomataCore

/-!
# Multi-Head One-Way Deterministic Finite-State Transducers Core (Raszyk–Basin–Traytel 2019)

Foundational transducer definitions, halting and determinism semantics, Elgot–Mezei (1965) bridge,
and concrete running examples following Martin Raszyk, David Basin, and Dmitriy Traytel,
*"From Nondeterministic to Multi-Head Deterministic Finite-State Transducers"* (*ICALP 2019*,
*LIPIcs* Vol. 132, Art. 127, pp. 127:1–127:14, 2019, `doi:10.4230/LIPIcs.ICALP.2019.127`):

1. **One-way finite-state transducers (`OneWayNFT`, `Functional1NFT`, `OneWayDFT`):**
   computable edge-list transitions `δ ⊆ Q × α × Q × β*`, multi-step run semantics, underlying
   `RS59NFA` projection from arbitrary start states, and deterministic embedding into `f-1NFT`.
2. **Elgot–Mezei (1965) rational-transducer bridge (`OneWayNFT.toEM65FST`):**
   exact relation-preserving embedding into `PNP.EM65FiniteTransducerCore.FST`, yielding rationality
   (`IsRationalRel`) and regular domain projection (`fstDomain_isRegular`).
3. **Multi-head one-way deterministic finite-state transducers (`MH1DFT`, Definition 2):**
   `κ` asynchronous one-way reading heads over `Option α` (`none` = right endmarker `⊣`, `some a`
   = input symbol `a`), enforcing both Definition 2 axioms (no head advances past `⊣`; a zero-move
   transition must enter an accepting state), with a universal `≤ κ · |w| + 1` halting bound,
   unique maximal computation determinism, functionality, and totality for total transition maps.
4. **Running Examples 1 and 3 (Figure 2):**
   the 5-state functional `1NFT` `ex1Functional1NFT` and the 6-state 2-head `mh-1DFT` `ex3MH1DFT`
   both computing the non-empty binary last-symbol replication function `w ↦ (last w)^|w|`.
-/

set_option autoImplicit false

namespace PNP.RBT19MultiHeadTransducerCore

open PNP.EM65FiniteTransducerCore
open PNP.RS59FiniteAutomataCore

/-! ## Section 1: One-Way Nondeterministic, Functional, and Deterministic Transducers -/

/-- A one-way nondeterministic finite-state transducer (`1NFT`, Section 1) with state type `Q`,
input alphabet `α`, output alphabet `β`, initial state `start`, decidable acceptance predicate
`accept`, and finite outgoing edge list `edges q a ⊆ Q × β*`. -/
structure OneWayNFT (Q α β : Type) where
  -- Initial control state `q_s`.
  start : Q
  -- Decidable accepting-state predicate `Q_F`.
  accept : Q → Bool
  -- Finite list of outgoing transitions `(q', o)` available from state `q` on input symbol `a`.
  edges : Q → α → List (Q × List β)

namespace OneWayNFT

variable {Q α β : Type}

/-- Inductive multi-step run relation `T.Run q₁ w q₂ o`: starting in state `q₁`, the `1NFT` `T`
consumes input word `w` letter-by-letter, ends in state `q₂`, and emits output word `o`. -/
inductive Run (T : OneWayNFT Q α β) : Q → List α → Q → List β → Prop where
  -- Zero-step empty run remaining at state `q` with empty output.
  | nil (q : Q) : T.Run q [] q []
  -- Single-symbol transition `(q₁, o₁) ∈ T.edges q a` prepended to a run on `w`.
  | step {q q₁ q₂ : Q} {a : α} {w : List α} {o₁ o₂ : List β}
      (he : (q₁, o₁) ∈ T.edges q a) (hr : T.Run q₁ w q₂ o₂) :
      T.Run q (a :: w) q₂ (o₁ ++ o₂)

/-- Inversion lemma for empty-word runs of a `OneWayNFT`. -/
theorem Run.nil_iff {T : OneWayNFT Q α β} {q₁ q₂ : Q} {o : List β} :
    T.Run q₁ [] q₂ o ↔ q₁ = q₂ ∧ o = [] := by
  constructor
  · intro h
    cases h
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact Run.nil q₁

/-- Inversion lemma for nonempty-word runs of a `OneWayNFT`. -/
theorem Run.cons_iff {T : OneWayNFT Q α β} {q₁ q₂ : Q} {a : α} {w : List α} {o : List β} :
    T.Run q₁ (a :: w) q₂ o ↔
      ∃ qm o₁ o₂, o = o₁ ++ o₂ ∧ (qm, o₁) ∈ T.edges q₁ a ∧ T.Run qm w q₂ o₂ := by
  constructor
  · intro h
    cases h with
    | step he hr => exact ⟨_, _, _, rfl, he, hr⟩
  · rintro ⟨qm, o₁, o₂, rfl, he, hr⟩
    exact Run.step he hr

/-- Concatenation of two consecutive `OneWayNFT` runs. -/
theorem Run.append {T : OneWayNFT Q α β} {q₁ q₂ q₃ : Q} {u v : List α} {o₁ o₂ : List β}
    (h₁ : T.Run q₁ u q₂ o₁) (h₂ : T.Run q₂ v q₃ o₂) :
    T.Run q₁ (u ++ v) q₃ (o₁ ++ o₂) := by
  induction h₁ with
  | nil _ => simpa using h₂
  | step he _ ih =>
      rw [List.cons_append, List.append_assoc]
      exact Run.step he (ih h₂)

/-- Appending a single transition to the right end of a `OneWayNFT` run. -/
theorem Run.snoc {T : OneWayNFT Q α β} {q₁ q₂ q₃ : Q} {u : List α} {a : α} {o₁ o₂ : List β}
    (h₁ : T.Run q₁ u q₂ o₁) (he : (q₃, o₂) ∈ T.edges q₂ a) :
    T.Run q₁ (u ++ [a]) q₃ (o₁ ++ o₂) :=
  h₁.append (by simpa using Run.step he (Run.nil q₃))

/-- Factoring a `OneWayNFT` run on `u ++ v` at the boundary between `u` and `v`. -/
theorem Run.split {T : OneWayNFT Q α β} {q₁ q₃ : Q} {u v : List α} {o : List β}
    (h : T.Run q₁ (u ++ v) q₃ o) :
    ∃ q₂ o₁ o₂, o = o₁ ++ o₂ ∧ T.Run q₁ u q₂ o₁ ∧ T.Run q₂ v q₃ o₂ := by
  induction u generalizing q₁ o with
  | nil =>
      exact ⟨q₁, [], o, rfl, Run.nil q₁, h⟩
  | cons a u ih =>
      rw [List.cons_append, Run.cons_iff] at h
      rcases h with ⟨qm, oa, orest, rfl, he, hrest⟩
      obtain ⟨q₂, ou, ov, rfl, hu, hv⟩ := ih hrest
      exact ⟨q₂, oa ++ ou, ov, (List.append_assoc oa ou ov).symm, Run.step he hu, hv⟩

/-- The word relation (transduction) `L(T) ⊆ α* × β*` accepted by `T`. -/
def rel (T : OneWayNFT Q α β) : Set (List α × List β) :=
  {p | ∃ qf, T.accept qf = true ∧ T.Run T.start p.1 qf p.2}

/-- Acceptance predicate: `T.accepts w o` holds iff `(w, o) ∈ T.rel`. -/
def accepts (T : OneWayNFT Q α β) (w : List α) (o : List β) : Prop :=
  (w, o) ∈ T.rel

/-- Characterization of `OneWayNFT.accepts`. -/
theorem accepts_iff (T : OneWayNFT Q α β) (w : List α) (o : List β) :
    T.accepts w o ↔ ∃ qf, T.accept qf = true ∧ T.Run T.start w qf o := Iff.rfl

/-- Functionality predicate: `T` is functional (`f-1NFT`) iff each input word has at most one
accepted output word. -/
def IsFunctional (T : OneWayNFT Q α β) : Prop :=
  ∀ w o₁ o₂, T.accepts w o₁ → T.accepts w o₂ → o₁ = o₂

/-- Underlying `RS59NFA` obtained from `T` by dropping transition outputs and setting the initial
state to `q₀` (Section 4.2, automaton `A_i`). -/
def underlyingNFA [DecidableEq Q] (T : OneWayNFT Q α β) (q₀ : Q) : RS59NFA Q α where
  start := fun q => decide (q = q₀)
  step := fun q a q' => (T.edges q a).any (fun p => decide (p.1 = q'))
  accept := T.accept

/-- Reachability in `T.underlyingNFA q₀` coincides with existence of an output-bearing `OneWayNFT`
run. -/
theorem underlyingNFA_reaches_iff [DecidableEq Q] (T : OneWayNFT Q α β)
    (q₀ q₁ : Q) (w : List α) (q₂ : Q) :
    (T.underlyingNFA q₀).reaches q₁ w q₂ ↔ ∃ o, T.Run q₁ w q₂ o := by
  induction w generalizing q₁ with
  | nil =>
      simp only [RS59NFA.reaches_nil, Run.nil_iff]
      constructor
      · intro h; exact ⟨[], h, rfl⟩
      · rintro ⟨_, h, _⟩; exact h
  | cons a w ih =>
      simp only [RS59NFA.reaches_cons, underlyingNFA, List.any_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨qm, ⟨⟨q', o₁⟩, hmem, hq'⟩, hreach⟩
        dsimp only at hq'
        subst hq'
        obtain ⟨o₂, hr⟩ := (ih q').mp hreach
        exact ⟨o₁ ++ o₂, Run.step hmem hr⟩
      · rintro ⟨o, hr⟩
        rw [Run.cons_iff] at hr
        rcases hr with ⟨qm, o₁, o₂, rfl, he, hrest⟩
        exact ⟨qm, ⟨(qm, o₁), he, rfl⟩, (ih qm).mpr ⟨o₂, hrest⟩⟩

/-- `T.underlyingNFA q₀` accepts `w` iff `T` has an accepting run on `w` starting from `q₀`. -/
theorem underlyingNFA_accepts_iff [DecidableEq Q] (T : OneWayNFT Q α β) (q₀ : Q) (w : List α) :
    (T.underlyingNFA q₀).accepts w ↔ ∃ qf o, T.accept qf = true ∧ T.Run q₀ w qf o := by
  unfold RS59NFA.accepts
  constructor
  · rintro ⟨qs, qf, hqs, hreach, hacc⟩
    have hq : qs = q₀ := by simpa [underlyingNFA] using hqs
    rw [hq] at hreach
    obtain ⟨o, hr⟩ := (T.underlyingNFA_reaches_iff q₀ q₀ w qf).mp hreach
    exact ⟨qf, o, hacc, hr⟩
  · rintro ⟨qf, o, hacc, hr⟩
    exact ⟨q₀, qf, by simp [underlyingNFA], (T.underlyingNFA_reaches_iff q₀ q₀ w qf).mpr ⟨o, hr⟩,
      hacc⟩

end OneWayNFT

/-- A functional one-way nondeterministic finite-state transducer (`f-1NFT`). -/
structure Functional1NFT (Q α β : Type) extends OneWayNFT Q α β where
  -- Proof that the accepted transduction is a partial function.
  functional : toOneWayNFT.IsFunctional

/-- A one-way deterministic finite-state transducer (`1DFT`) with partial deterministic transition
function `step : Q → α → Option (Q × List β)` and accepting states `accept`. -/
structure OneWayDFT (Q α β : Type) where
  -- Initial control state.
  start : Q
  -- Partial deterministic transition function emitting an output block per input symbol.
  step : Q → α → Option (Q × List β)
  -- Decidable accepting-state predicate.
  accept : Q → Bool

namespace OneWayDFT

variable {Q α β : Type}

/-- Runs a `OneWayDFT` from state `q` on input `w`, returning the final state and emitted output
if all transitions are defined. -/
def evalFrom (D : OneWayDFT Q α β) : Q → List α → Option (Q × List β)
  | q, [] => some (q, [])
  | q, a :: w =>
      match D.step q a with
      | none => none
      | some (q₁, o₁) =>
          match D.evalFrom q₁ w with
          | none => none
          | some (q₂, o₂) => some (q₂, o₁ ++ o₂)

/-- Evaluates a `OneWayDFT` on `w`, returning `some o` iff the run completes in an accepting
state. -/
def eval (D : OneWayDFT Q α β) (w : List α) : Option (List β) :=
  match D.evalFrom D.start w with
  | none => none
  | some (qf, o) => if D.accept qf then some o else none

/-- Embeds any `OneWayDFT` into a `OneWayNFT` with the exact same state space. -/
def toOneWayNFT (D : OneWayDFT Q α β) : OneWayNFT Q α β where
  start := D.start
  accept := D.accept
  edges := fun q a =>
    match D.step q a with
    | none => []
    | some p => [p]

/-- Runs of `D.toOneWayNFT` correspond exactly to `D.evalFrom`. -/
theorem toOneWayNFT_run_iff (D : OneWayDFT Q α β) (q₁ : Q) (w : List α) (q₂ : Q) (o : List β) :
    D.toOneWayNFT.Run q₁ w q₂ o ↔ D.evalFrom q₁ w = some (q₂, o) := by
  induction w generalizing q₁ o with
  | nil =>
      rw [OneWayNFT.Run.nil_iff]
      simp [evalFrom, eq_comm]
  | cons a w ih =>
      rw [OneWayNFT.Run.cons_iff]
      simp only [toOneWayNFT, evalFrom]
      cases hst : D.step q₁ a with
      | none =>
          simp
      | some p =>
          rcases p with ⟨qm, o₁⟩
          simp only [List.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨qm', o₁', o₂, rfl, ⟨hqm, ho₁⟩, hr⟩
            subst hqm; subst ho₁
            rw [(ih qm' o₂).mp hr]
          · intro h
            cases hev : D.evalFrom qm w with
            | none => rw [hev] at h; cases h
            | some res =>
                rcases res with ⟨q₂', o₂⟩
                rw [hev] at h
                simp only [Option.some.injEq, Prod.mk.injEq] at h
                rcases h with ⟨rfl, rfl⟩
                exact ⟨qm, o₁, o₂, rfl, ⟨rfl, rfl⟩, (ih qm o₂).mpr hev⟩

/-- Acceptance of `D.toOneWayNFT` coincides with `D.eval w = some o`. -/
theorem toOneWayNFT_accepts_iff (D : OneWayDFT Q α β) (w : List α) (o : List β) :
    D.toOneWayNFT.accepts w o ↔ D.eval w = some o := by
  rw [OneWayNFT.accepts_iff]
  unfold eval
  constructor
  · rintro ⟨qf, hacc, hr⟩
    rw [D.toOneWayNFT_run_iff] at hr
    change D.evalFrom D.start w = some (qf, o) at hr
    change D.accept qf = true at hacc
    rw [hr]
    simp [hacc]
  · intro h
    cases hev : D.evalFrom D.start w with
    | none => rw [hev] at h; cases h
    | some res =>
        rcases res with ⟨qf, o'⟩
        rw [hev] at h
        by_cases hacc : D.accept qf = true
        · simp only [hacc, ↓reduceIte, Option.some.injEq] at h
          subst h
          exact ⟨qf, hacc, (D.toOneWayNFT_run_iff D.start w qf o').mpr hev⟩
        · simp [hacc] at h

/-- Every `OneWayDFT` defines a functional `OneWayNFT`. -/
theorem toOneWayNFT_isFunctional (D : OneWayDFT Q α β) : D.toOneWayNFT.IsFunctional := by
  intro w o₁ o₂ h₁ h₂
  rw [D.toOneWayNFT_accepts_iff] at h₁ h₂
  rw [h₁] at h₂
  exact Option.some.inj h₂

/-- Views any `OneWayDFT` as a `Functional1NFT`. -/
def toFunctional1NFT (D : OneWayDFT Q α β) : Functional1NFT Q α β where
  toOneWayNFT := D.toOneWayNFT
  functional := D.toOneWayNFT_isFunctional

end OneWayDFT

/-! ## Section 2: Bridge to Elgot–Mezei (1965) Generalized Finite-State Transducers -/

namespace OneWayNFT

variable {Q α β : Type}

/-- Embeds any `OneWayNFT` over finite state and input types into an Elgot–Mezei (1965)
generalized finite-state transducer `EM65FiniteTransducerCore.FST`. -/
noncomputable def toEM65FST [Fintype Q] [Fintype α] (T : OneWayNFT Q α β) : FST Q α β where
  init := [T.start]
  accept := (Finset.univ.filter (fun q => T.accept q = true)).toList
  trans :=
    Finset.univ.toList.flatMap fun q =>
      Finset.univ.toList.flatMap fun a =>
        (T.edges q a).map fun p => ⟨q, [a], p.2, p.1⟩

/-- Transition membership characterization for `T.toEM65FST`. -/
theorem mem_toEM65FST_trans [Fintype Q] [Fintype α] (T : OneWayNFT Q α β) (tr : Trans Q α β) :
    tr ∈ T.toEM65FST.trans ↔
      ∃ a : α, tr.inp = [a] ∧ (tr.dst, tr.out) ∈ T.edges tr.src a := by
  simp only [toEM65FST, List.mem_flatMap, Finset.mem_toList, Finset.mem_univ, true_and,
    List.mem_map]
  constructor
  · rintro ⟨q, a, ⟨q', o⟩, hmem, rfl⟩
    exact ⟨a, rfl, hmem⟩
  · rintro ⟨a, hinp, hmem⟩
    rcases tr with ⟨src, inp, out, dst⟩
    dsimp only at hinp hmem
    subst hinp
    exact ⟨src, a, (dst, out), hmem, rfl⟩

/-- Multi-step runs of `T.toEM65FST` coincide identically with runs of `T`. -/
theorem toEM65FST_run_iff [Fintype Q] [Fintype α] (T : OneWayNFT Q α β)
    (q₁ q₂ : Q) (w : List α) (o : List β) :
    T.toEM65FST.Run q₁ q₂ w o ↔ T.Run q₁ w q₂ o := by
  constructor
  · intro h
    induction h with
    | nil q => exact Run.nil q
    | step ht _ ih =>
        rw [mem_toEM65FST_trans] at ht
        rcases ht with ⟨a, rfl, he⟩
        exact Run.step he ih
  · intro h
    induction h with
    | nil q => exact FST.Run.nil q
    | @step q q₁' _ a _ o₁ _ he _ ih =>
        have ht : (⟨q, [a], o₁, q₁'⟩ : Trans Q α β) ∈ T.toEM65FST.trans :=
          (mem_toEM65FST_trans T _).mpr ⟨a, rfl, he⟩
        simpa using FST.Run.step ht ih

/-- `T.toEM65FST` accepts the exact same word relation as `T`. -/
theorem toEM65FST_rel [Fintype Q] [Fintype α] (T : OneWayNFT Q α β) :
    T.toEM65FST.rel = T.rel := by
  ext ⟨w, o⟩
  simp only [FST.mem_rel_iff, toEM65FST, List.mem_singleton, Finset.mem_toList,
    Finset.mem_filter, Finset.mem_univ, true_and, rel, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q₀, rfl, qf, hacc, hr⟩
    exact ⟨qf, hacc, (T.toEM65FST_run_iff T.start qf w o).mp hr⟩
  · rintro ⟨qf, hacc, hr⟩
    exact ⟨T.start, rfl, qf, hacc, (T.toEM65FST_run_iff T.start qf w o).mpr hr⟩

/-- Every `OneWayNFT` over finite `Q` and `α` defines an Elgot–Mezei rational word relation. -/
theorem isRationalRel [Fintype Q] [Fintype α] (T : OneWayNFT Q α β) :
    IsRationalRel T.rel :=
  ⟨Q, inferInstance, T.toEM65FST, T.toEM65FST_rel⟩

/-- The domain of every `OneWayNFT` over finite `Q` and `α` is a regular language (via Elgot–Mezei
`fstDomain_isRegular`). -/
theorem domain_isRegular [Fintype Q] [Fintype α] (T : OneWayNFT Q α β) :
    (relDomain T.rel).IsRegular :=
  fstDomain_isRegular T.isRationalRel

end OneWayNFT

/-! ## Section 3: Multi-Head One-Way Deterministic Finite-State Transducers (Definition 2) -/

/-- A multi-head one-way deterministic finite-state transducer (`mh-1DFT`, Definition 2) with `κ`
asynchronous reading heads over input tape `w ⊣` represented via `Option α` (`none` = right
endmarker `⊣`, `some a` = symbol `a ∈ α`), enforcing both Definition 2 axioms globally:
1. No head moves past `⊣` (`endmarker_no_adv`);
2. A zero-move transition must enter an accepting state (`no_adv_implies_accept`);
and accepting states take no further transitions (`accept_no_step`). -/
structure MH1DFT (Q α β : Type) (κ : ℕ) where
  -- Initial control state `q_s`.
  start : Q
  -- Decidable accepting-state predicate `Q_F`.
  accept : Q → Bool
  -- Partial transition function `δ : (Q \ Q_F) × (α ∪ {⊣})^κ ⇀ Q × β* × {0, 1}^κ`.
  step : Q → (Fin κ → Option α) → Option (Q × List β × (Fin κ → Bool))
  -- Accepting states take no further transitions (domain `Q \ Q_F`).
  accept_no_step : ∀ q es, accept q = true → step q es = none
  -- Definition 2, condition 1: if head `i` reads `⊣` (`none`), it does not advance.
  endmarker_no_adv : ∀ q es q' o ms, step q es = some (q', o, ms) →
    ∀ i : Fin κ, es i = none → ms i = false
  -- Definition 2, condition 2: if no head advances (`ms = ~0`), the next state is accepting.
  no_adv_implies_accept : ∀ q es q' o ms, step q es = some (q', o, ms) →
    (∀ i : Fin κ, ms i = false) → accept q' = true

namespace MH1DFT

variable {Q α β : Type} {κ : ℕ}

/-- A configuration `(o, q, ps)` of a `κ`-head `mh-1DFT` on an implicit input word `w`, storing
accumulated output `o`, control state `q`, and `0`-indexed head positions `ps : Fin κ → ℕ` in
`[0, |w|]`. -/
structure Config (Q β : Type) (κ : ℕ) where
  -- Output word emitted so far.
  out : List β
  -- Current control state.
  state : Q
  -- `0`-indexed positions of the `κ` reading heads (`|w|` denotes the right endmarker `⊣`).
  pos : Fin κ → ℕ

/-- Reads the `κ`-tuple of tape symbols under the reading heads `pos` on input word `w`
(`w[p]? = none` denotes `⊣`). -/
def tapeVec (w : List α) (pos : Fin κ → ℕ) : Fin κ → Option α :=
  fun i => w[pos i]?

/-- Advances each head `i` by `1` iff `ms i = true`. -/
def advPos (pos : Fin κ → ℕ) (ms : Fin κ → Bool) : Fin κ → ℕ :=
  fun i => if ms i then pos i + 1 else pos i

/-- Initial configuration `(ε, q_s, ~0)` of `M`. -/
def initCfg (M : MH1DFT Q α β κ) : Config Q β κ :=
  ⟨[], M.start, fun _ => 0⟩

/-- Single deterministic configuration transition `s_A` of `M` on input `w`. -/
def stepCfg (M : MH1DFT Q α β κ) (w : List α) (c : Config Q β κ) : Option (Config Q β κ) :=
  match M.step c.state (tapeVec w c.pos) with
  | none => none
  | some (q', o', ms) => some ⟨c.out ++ o', q', advPos c.pos ms⟩

/-- Every head position lies in the tape range `0 ≤ pos i ≤ |w|`. -/
def ValidPos (w : List α) (c : Config Q β κ) : Prop :=
  ∀ i : Fin κ, c.pos i ≤ w.length

/-- Sum of all `κ` head positions. -/
def posSum (pos : Fin κ → ℕ) : ℕ :=
  ∑ i : Fin κ, pos i

/-- Strict termination potential: `0` in an accepting state, and `(κ · |w| - ∑ pos) + 1` in a
non-accepting state. -/
def remBudget (M : MH1DFT Q α β κ) (w : List α) (c : Config Q β κ) : ℕ :=
  if M.accept c.state then 0 else (κ * w.length - posSum c.pos) + 1

/-- The initial configuration has valid head positions `0 ≤ |w|`. -/
theorem initCfg_validPos (M : MH1DFT Q α β κ) (w : List α) :
    ValidPos w M.initCfg :=
  fun _ => Nat.zero_le _

/-- Sum of valid head positions is bounded by `κ · |w|`. -/
theorem posSum_le_of_validPos {w : List α} {c : Config Q β κ} (hv : ValidPos w c) :
    posSum c.pos ≤ κ * w.length := by
  unfold posSum
  calc
    ∑ i : Fin κ, c.pos i ≤ ∑ _i : Fin κ, w.length := Finset.sum_le_sum (fun i _ => hv i)
    _ = κ * w.length := by simp

/-- Initial remaining budget is at most `κ · |w| + 1`. -/
theorem remBudget_initCfg_le (M : MH1DFT Q α β κ) (w : List α) :
    M.remBudget w M.initCfg ≤ κ * w.length + 1 := by
  unfold remBudget posSum initCfg
  split_ifs <;> simp

/-- Every `stepCfg` preserves valid head positions `pos i ≤ |w|` by Definition 2 condition 1. -/
theorem stepCfg_validPos (M : MH1DFT Q α β κ) (w : List α) {c c' : Config Q β κ}
    (hv : ValidPos w c) (hstep : M.stepCfg w c = some c') :
    ValidPos w c' := by
  unfold stepCfg at hstep
  cases hs : M.step c.state (tapeVec w c.pos) with
  | none => rw [hs] at hstep; cases hstep
  | some res =>
      rcases res with ⟨q', o', ms⟩
      rw [hs] at hstep
      cases hstep
      intro i
      unfold advPos
      by_cases hms : ms i = true
      · simp only [hms, ↓reduceIte]
        have hlt : c.pos i < w.length := by
          have hle := hv i
          by_contra hge
          have heq : c.pos i = w.length := by omega
          have hnone : tapeVec w c.pos i = none := by
            unfold tapeVec
            rw [heq]
            exact List.getElem?_eq_none (le_refl _)
          have hf := M.endmarker_no_adv _ _ _ _ _ hs i hnone
          rw [hms] at hf
          cases hf
        omega
      · simp only [hms, Bool.false_eq_true, ↓reduceIte]
        exact hv i

/-- Every `stepCfg` strictly increases `posSum` whenever some head advances. -/
theorem posSum_lt_advPos {pos : Fin κ → ℕ} {ms : Fin κ → Bool} {i₀ : Fin κ}
    (hi : ms i₀ = true) :
    posSum pos < posSum (advPos pos ms) := by
  unfold posSum
  apply Finset.sum_lt_sum
  · intro i _
    unfold advPos
    split_ifs <;> omega
  · exact ⟨i₀, Finset.mem_univ i₀, by simp [advPos, hi]⟩

/-- Every `stepCfg` strictly decreases `remBudget` (by Definition 2 conditions 1 and 2). -/
theorem stepCfg_remBudget_lt (M : MH1DFT Q α β κ) (w : List α) {c c' : Config Q β κ}
    (hv : ValidPos w c) (hstep : M.stepCfg w c = some c') :
    M.remBudget w c' < M.remBudget w c := by
  have hv' : ValidPos w c' := M.stepCfg_validPos w hv hstep
  unfold stepCfg at hstep
  cases hs : M.step c.state (tapeVec w c.pos) with
  | none => rw [hs] at hstep; cases hstep
  | some res =>
      rcases res with ⟨q', o', ms⟩
      rw [hs] at hstep
      cases hstep
      have hnotacc : M.accept c.state = false := by
        cases ha : M.accept c.state
        · rfl
        · have hnone := M.accept_no_step c.state (tapeVec w c.pos) ha
          rw [hs] at hnone
          cases hnone
      by_cases hmove : ∃ i : Fin κ, ms i = true
      · rcases hmove with ⟨i₀, hi₀⟩
        have hlt : posSum c.pos < posSum (advPos c.pos ms) := posSum_lt_advPos hi₀
        have hle' : posSum (advPos c.pos ms) ≤ κ * w.length := posSum_le_of_validPos hv'
        unfold remBudget
        simp only [hnotacc, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> omega
      · push Not at hmove
        have hall : ∀ i : Fin κ, ms i = false := fun i => Bool.eq_false_iff.mpr (hmove i)
        have hacc' : M.accept q' = true := M.no_adv_implies_accept _ _ _ _ _ hs hall
        unfold remBudget
        simp only [hnotacc, Bool.false_eq_true, ↓reduceIte, hacc']
        omega

/-- Bounded-fuel deterministic execution of `M` on `w` for up to `n` steps. -/
def runFuel (M : MH1DFT Q α β κ) (w : List α) : ℕ → Config Q β κ → Config Q β κ
  | 0, c => c
  | n + 1, c =>
      match M.stepCfg w c with
      | none => c
      | some c' => M.runFuel w n c'

/-- Once halted (`stepCfg w c = none`), any additional fuel leaves `c` unchanged. -/
theorem runFuel_of_halted (M : MH1DFT Q α β κ) (w : List α) {c : Config Q β κ}
    (hh : M.stepCfg w c = none) :
    ∀ n : ℕ, M.runFuel w n c = c
  | 0 => rfl
  | n + 1 => by simp [runFuel, hh]

/-- Semigroup composition law for `runFuel`. -/
theorem runFuel_add (M : MH1DFT Q α β κ) (w : List α) :
    ∀ (n₁ n₂ : ℕ) (c : Config Q β κ),
      M.runFuel w (n₁ + n₂) c = M.runFuel w n₂ (M.runFuel w n₁ c)
  | 0, n₂, c => by simp [runFuel]
  | n₁ + 1, n₂, c => by
      rw [Nat.succ_add]
      simp only [runFuel]
      cases hst : M.stepCfg w c with
      | none => exact (M.runFuel_of_halted w hst n₂).symm
      | some c' => exact M.runFuel_add w n₁ n₂ c'

/-- `runFuel` preserves valid head positions. -/
theorem runFuel_validPos (M : MH1DFT Q α β κ) (w : List α) :
    ∀ (n : ℕ) {c : Config Q β κ}, ValidPos w c → ValidPos w (M.runFuel w n c)
  | 0, _, hv => hv
  | n + 1, c, hv => by
      simp only [runFuel]
      cases hst : M.stepCfg w c with
      | none => exact hv
      | some c' => exact M.runFuel_validPos w n (M.stepCfg_validPos w hv hst)

/-- **Universal Halting Lemma:** any valid configuration halts within `remBudget w c` steps. -/
theorem runFuel_halted_of_ge_budget (M : MH1DFT Q α β κ) (w : List α) :
    ∀ (n : ℕ) (c : Config Q β κ),
      ValidPos w c → M.remBudget w c ≤ n → M.stepCfg w (M.runFuel w n c) = none
  | 0, c, _, hle => by
      have h0 : M.remBudget w c = 0 := Nat.eq_zero_of_le_zero hle
      unfold remBudget at h0
      by_cases hacc : M.accept c.state = true
      · simp only [runFuel, stepCfg]
        rw [M.accept_no_step c.state (tapeVec w c.pos) hacc]
      · simp [hacc] at h0
  | n + 1, c, hv, hle => by
      simp only [runFuel]
      cases hst : M.stepCfg w c with
      | none => exact hst
      | some c' =>
          have hlt := M.stepCfg_remBudget_lt w hv hst
          exact M.runFuel_halted_of_ge_budget w n c' (M.stepCfg_validPos w hv hst) (by omega)

/-- Canonical halting configuration of `M` on input `w`, executed with exact fuel `κ · |w| + 1`. -/
def run (M : MH1DFT Q α β κ) (w : List α) : Config Q β κ :=
  M.runFuel w (κ * w.length + 1) M.initCfg

/-- **Universal `≤ κ · |w| + 1` Halting Theorem:** every `mh-1DFT` halts on every input `w` in
at most `κ · |w| + 1` steps. -/
theorem run_halted (M : MH1DFT Q α β κ) (w : List α) :
    M.stepCfg w (M.run w) = none :=
  M.runFuel_halted_of_ge_budget w (κ * w.length + 1) M.initCfg
    (M.initCfg_validPos w) (M.remBudget_initCfg_le w)

/-- Every fuel `n ≥ κ · |w| + 1` produces the exact same final configuration `M.run w`. -/
theorem runFuel_eq_run_of_ge (M : MH1DFT Q α β κ) (w : List α) {n : ℕ}
    (hn : κ * w.length + 1 ≤ n) :
    M.runFuel w n M.initCfg = M.run w := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [M.runFuel_add]
  exact M.runFuel_of_halted w (M.run_halted w) d

/-- Inductive multi-step reachability relation (reflexive-transitive closure of `stepCfg w`). -/
inductive Reaches (M : MH1DFT Q α β κ) (w : List α) :
    Config Q β κ → Config Q β κ → Prop where
  -- Zero-step reflexivity.
  | refl (c : Config Q β κ) : M.Reaches w c c
  -- One step followed by a multi-step reachability derivation.
  | step {c₁ c₂ c₃ : Config Q β κ}
      (hs : M.stepCfg w c₁ = some c₂) (hr : M.Reaches w c₂ c₃) :
      M.Reaches w c₁ c₃

/-- Transitivity of `MH1DFT.Reaches`. -/
theorem Reaches.trans {M : MH1DFT Q α β κ} {w : List α} {c₁ c₂ c₃ : Config Q β κ}
    (h₁ : M.Reaches w c₁ c₂) (h₂ : M.Reaches w c₂ c₃) :
    M.Reaches w c₁ c₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hs _ ih => exact Reaches.step hs (ih h₂)

/-- Every `runFuel` execution is reachable in `M.Reaches`. -/
theorem reaches_runFuel (M : MH1DFT Q α β κ) (w : List α) :
    ∀ (n : ℕ) (c : Config Q β κ), M.Reaches w c (M.runFuel w n c)
  | 0, c => Reaches.refl c
  | n + 1, c => by
      simp only [runFuel]
      cases hst : M.stepCfg w c with
      | none => exact Reaches.refl c
      | some c' => exact Reaches.step hst (M.reaches_runFuel w n c')

/-- Every `Reaches` derivation coincides with `runFuel` for some finite step count `n`. -/
theorem reaches_iff_exists_runFuel (M : MH1DFT Q α β κ) (w : List α) (c₁ c₂ : Config Q β κ) :
    M.Reaches w c₁ c₂ ↔ ∃ n, M.runFuel w n c₁ = c₂ := by
  constructor
  · intro h
    induction h with
    | refl c => exact ⟨0, rfl⟩
    | step hs _ ih =>
        rcases ih with ⟨n, hn⟩
        exact ⟨n + 1, by simp [runFuel, hs, hn]⟩
  · rintro ⟨n, rfl⟩
    exact M.reaches_runFuel w n c₁

/-- **Determinism of Maximal Computations:** `M.run w` is the unique halted configuration
reachable from `M.initCfg`. -/
theorem reaches_unique_halted (M : MH1DFT Q α β κ) (w : List α) {c : Config Q β κ}
    (hr : M.Reaches w M.initCfg c) (hh : M.stepCfg w c = none) :
    c = M.run w := by
  obtain ⟨n, rfl⟩ := (M.reaches_iff_exists_runFuel w M.initCfg c).mp hr
  by_cases hn : κ * w.length + 1 ≤ n
  · exact M.runFuel_eq_run_of_ge w hn
  · have hle : n ≤ κ * w.length + 1 := by omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    unfold run
    rw [hd, M.runFuel_add, M.runFuel_of_halted w hh d]

/-- Computable partial function computed by `M`: returns `some o` iff the unique maximal
computation on `w` terminates in an accepting state with output `o`. -/
def eval (M : MH1DFT Q α β κ) (w : List α) : Option (List β) :=
  let c := M.run w
  if M.accept c.state then some c.out else none

/-- Relational acceptance predicate matching Section 2: `M.accepts w o` holds iff there is a
reachable halted accepting configuration `(o, q_f, ps)` from `M.initCfg`. -/
def accepts (M : MH1DFT Q α β κ) (w : List α) (o : List β) : Prop :=
  ∃ c : Config Q β κ,
    M.Reaches w M.initCfg c ∧ M.stepCfg w c = none ∧ M.accept c.state = true ∧ c.out = o

/-- The word relation `L(M) ⊆ α* × β*` accepted by `M`. -/
def rel (M : MH1DFT Q α β κ) : Set (List α × List β) :=
  {p | M.accepts p.1 p.2}

/-- Relational acceptance coincides with computable `M.eval w = some o`. -/
theorem accepts_iff_eval (M : MH1DFT Q α β κ) (w : List α) (o : List β) :
    M.accepts w o ↔ M.eval w = some o := by
  unfold accepts eval
  constructor
  · rintro ⟨c, hr, hh, hacc, rfl⟩
    have hEq := M.reaches_unique_halted w hr hh
    subst hEq
    simp [hacc]
  · intro h
    by_cases hacc : M.accept (M.run w).state = true
    · simp only [hacc, ↓reduceIte, Option.some.injEq] at h
      exact ⟨M.run w, M.reaches_runFuel w _ _, M.run_halted w, hacc, h⟩
    · simp [hacc] at h

/-- Every `mh-1DFT` defines a functional transduction. -/
theorem functional (M : MH1DFT Q α β κ) (w : List α) (o₁ o₂ : List β)
    (h₁ : M.accepts w o₁) (h₂ : M.accepts w o₂) : o₁ = o₂ := by
  rw [M.accepts_iff_eval] at h₁ h₂
  rw [h₁] at h₂
  exact Option.some.inj h₂

/-- A `mh-1DFT` is total if its transition function is defined on every non-accepting state and
every input symbol tuple. -/
def IsTotal (M : MH1DFT Q α β κ) : Prop :=
  ∀ q es, M.accept q = false → (M.step q es).isSome

/-- Every total `mh-1DFT` accepts every input word `w` (Section 2). -/
theorem accept_of_isTotal (M : MH1DFT Q α β κ) (htot : M.IsTotal) (w : List α) :
    M.accept (M.run w).state = true := by
  cases ha : M.accept (M.run w).state with
  | true => rfl
  | false =>
      have hh := M.run_halted w
      unfold stepCfg at hh
      have hsome := htot (M.run w).state (tapeVec w (M.run w).pos) ha
      cases hs : M.step (M.run w).state (tapeVec w (M.run w).pos) with
      | none => simp [hs] at hsome
      | some res => rw [hs] at hh; cases hh

/-- Invariant induction principle for `runFuel`: if `P` holds initially and is preserved by every
valid `stepCfg` transition, then `P` holds at every `runFuel` step and in particular at `M.run w`. -/
theorem runFuel_invariant (M : MH1DFT Q α β κ) (w : List α) (P : Config Q β κ → Prop)
    (hstep : ∀ c c', ValidPos w c → P c → M.stepCfg w c = some c' → P c') :
    ∀ (n : ℕ) {c : Config Q β κ}, ValidPos w c → P c → P (M.runFuel w n c)
  | 0, _, _, hp => hp
  | n + 1, c, hv, hp => by
      simp only [runFuel]
      cases hs : M.stepCfg w c with
      | none => exact hp
      | some c' =>
          exact M.runFuel_invariant w P hstep n (M.stepCfg_validPos w hv hs) (hstep c c' hv hp hs)

/-- Invariant preservation to the final configuration `M.run w`. -/
theorem run_invariant (M : MH1DFT Q α β κ) (w : List α) (P : Config Q β κ → Prop)
    (hinit : P M.initCfg)
    (hstep : ∀ c c', ValidPos w c → P c → M.stepCfg w c = some c' → P c') :
    P (M.run w) :=
  M.runFuel_invariant w P hstep (κ * w.length + 1) (M.initCfg_validPos w) hinit

/-- Outputs grow monotonically by right-concatenation along `stepCfg`. -/
theorem stepCfg_out_prefix (M : MH1DFT Q α β κ) (w : List α) {c c' : Config Q β κ}
    (hs : M.stepCfg w c = some c') :
    ∃ δo, c'.out = c.out ++ δo := by
  unfold stepCfg at hs
  cases h : M.step c.state (tapeVec w c.pos) with
  | none => rw [h] at hs; cases hs
  | some res =>
      rcases res with ⟨q', o', ms⟩
      rw [h] at hs
      cases hs
      exact ⟨o', rfl⟩

/-- Outputs grow monotonically by right-concatenation along `runFuel`. -/
theorem runFuel_out_prefix (M : MH1DFT Q α β κ) (w : List α) :
    ∀ (n : ℕ) (c : Config Q β κ), ∃ δo, (M.runFuel w n c).out = c.out ++ δo
  | 0, _ => ⟨[], by simp [runFuel]⟩
  | n + 1, c => by
      simp only [runFuel]
      cases hs : M.stepCfg w c with
      | none => exact ⟨[], by simp⟩
      | some c' =>
          obtain ⟨δ₁, h₁⟩ := M.stepCfg_out_prefix w hs
          obtain ⟨δ₂, h₂⟩ := M.runFuel_out_prefix w n c'
          exact ⟨δ₁ ++ δ₂, by rw [h₂, h₁, List.append_assoc]⟩

end MH1DFT

/-- Embeds any `OneWayDFT` into a `1`-head `MH1DFT` with state space `Option Q` (`none` =
dedicated accepting state, `some q` = active state `q`). -/
def OneWayDFT.toMH1DFT {Q α β : Type} (D : OneWayDFT Q α β) : MH1DFT (Option Q) α β 1 where
  start := some D.start
  accept := fun s => s.isNone
  step := fun s es =>
    match s with
    | none => none
    | some q =>
        match es ⟨0, Nat.zero_lt_one⟩ with
        | none => if D.accept q then some (none, [], fun _ => false) else none
        | some a =>
            match D.step q a with
            | none => none
            | some (q', o) => some (some q', o, fun _ => true)
  accept_no_step := by
    intro s es hs
    cases s with
    | none => rfl
    | some _ => cases hs
  endmarker_no_adv := by
    intro s es q' o ms hst i hi
    have hi0 : i = ⟨0, Nat.zero_lt_one⟩ :=
      Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt))
    subst hi0
    cases s with
    | none => cases hst
    | some q =>
        simp only [hi] at hst
        split_ifs at hst with hacc
        · cases hst; rfl
  no_adv_implies_accept := by
    intro s es q' o ms hst hall
    cases s with
    | none => cases hst
    | some q =>
        cases he : es ⟨0, Nat.zero_lt_one⟩ with
        | none =>
            simp only [he] at hst
            split_ifs at hst with hacc
            · cases hst; rfl
        | some a =>
            simp only [he] at hst
            cases hds : D.step q a with
            | none => rw [hds] at hst; cases hst
            | some p =>
                rw [hds] at hst
                cases hst
                have hf := hall ⟨0, Nat.zero_lt_one⟩
                cases hf

/-- Auxiliary simulation lemma for `OneWayDFT.toMH1DFT` when `D.evalFrom q v = some (qf, ov)`. -/
theorem OneWayDFT.toMH1DFT_evalFrom_some {Q α β : Type} (D : OneWayDFT Q α β)
    (u v : List α) (q qf : Q) (o ov : List β) (hev : D.evalFrom q v = some (qf, ov)) :
    D.toMH1DFT.runFuel (u ++ v) (v.length + 1) ⟨o, some q, fun _ => u.length⟩ =
      if D.accept qf then ⟨o ++ ov, none, fun _ => (u ++ v).length⟩
      else ⟨o ++ ov, some qf, fun _ => (u ++ v).length⟩ := by
  induction v generalizing u q o ov with
  | nil =>
      simp only [OneWayDFT.evalFrom, Option.some.injEq, Prod.mk.injEq] at hev
      rcases hev with ⟨rfl, rfl⟩
      have hstep_if :
          D.toMH1DFT.stepCfg (u ++ []) ⟨o, some q, fun _ => u.length⟩ =
            if D.accept q then some ⟨o, none, fun _ => u.length⟩ else none := by
        unfold MH1DFT.stepCfg MH1DFT.tapeVec
        simp only [OneWayDFT.toMH1DFT, List.append_nil, List.getElem?_eq_none (le_refl _)]
        split_ifs with hacc
        · simp only [Option.some.injEq, MH1DFT.Config.mk.injEq, List.append_nil, true_and]
          funext i
          rfl
        · rfl
      rw [List.length_nil, MH1DFT.runFuel, hstep_if]
      split_ifs <;> simp [MH1DFT.runFuel]
  | cons a v ih =>
      simp only [OneWayDFT.evalFrom] at hev
      cases hst : D.step q a with
      | none => rw [hst] at hev; cases hev
      | some p =>
          rcases p with ⟨q₁, o₁⟩
          rw [hst] at hev
          dsimp only at hev
          cases hev₁ : D.evalFrom q₁ v with
          | none => rw [hev₁] at hev; cases hev
          | some res =>
              rcases res with ⟨qf', o₂⟩
              rw [hev₁] at hev
              simp only [Option.some.injEq, Prod.mk.injEq] at hev
              rcases hev with ⟨rfl, rfl⟩
              have hget : (u ++ a :: v)[u.length]? = some a := by
                rw [List.getElem?_append_right (le_refl _)]
                simp
              have hstep :
                  D.toMH1DFT.stepCfg (u ++ a :: v) ⟨o, some q, fun _ => u.length⟩ =
                    some ⟨o ++ o₁, some q₁, fun _ => u.length + 1⟩ := by
                unfold MH1DFT.stepCfg MH1DFT.tapeVec
                simp only [OneWayDFT.toMH1DFT, hget, hst]
                congr 1
              rw [show (a :: v).length + 1 = (v.length + 1) + 1 from rfl, MH1DFT.runFuel, hstep]
              have hih := ih (u ++ [a]) q₁ (o ++ o₁) o₂ hev₁
              have hcat : (u ++ [a]) ++ v = u ++ a :: v := by simp
              have hlen : (u ++ [a]).length = u.length + 1 := by simp
              rw [hcat, hlen] at hih
              simpa [List.append_assoc] using hih

/-- When `D.evalFrom q v = none`, `D.toMH1DFT` never reaches an accepting state. -/
theorem OneWayDFT.toMH1DFT_reject_of_none {Q α β : Type} (D : OneWayDFT Q α β)
    (u v : List α) (q : Q) (o : List β) (hnone : D.evalFrom q v = none) :
    (D.toMH1DFT.runFuel (u ++ v) (v.length + 1) ⟨o, some q, fun _ => u.length⟩).state.isNone =
      false := by
  induction v generalizing u q o with
  | nil => simp [OneWayDFT.evalFrom] at hnone
  | cons a v ih =>
      simp only [OneWayDFT.evalFrom] at hnone
      cases hst : D.step q a with
      | none =>
          have hstop :
              D.toMH1DFT.stepCfg (u ++ a :: v) ⟨o, some q, fun _ => u.length⟩ = none := by
            unfold MH1DFT.stepCfg MH1DFT.tapeVec
            simp [OneWayDFT.toMH1DFT, hst]
          simp [MH1DFT.runFuel, hstop]
      | some p =>
          rcases p with ⟨q₁, o₁⟩
          rw [hst] at hnone
          dsimp only at hnone
          have hev : D.evalFrom q₁ v = none := by
            cases h : D.evalFrom q₁ v with
            | none => rfl
            | some _ => simp [h] at hnone
          have hget : (u ++ a :: v)[u.length]? = some a := by
            rw [List.getElem?_append_right (le_refl _)]
            simp
          have hstep :
              D.toMH1DFT.stepCfg (u ++ a :: v) ⟨o, some q, fun _ => u.length⟩ =
                some ⟨o ++ o₁, some q₁, fun _ => u.length + 1⟩ := by
            unfold MH1DFT.stepCfg MH1DFT.tapeVec
            simp only [OneWayDFT.toMH1DFT, hget, hst]
            congr 1
          rw [show (a :: v).length + 1 = (v.length + 1) + 1 from rfl, MH1DFT.runFuel, hstep]
          have hih := ih (u ++ [a]) q₁ (o ++ o₁) hev
          have hcat : (u ++ [a]) ++ v = u ++ a :: v := by simp
          have hlen : (u ++ [a]).length = u.length + 1 := by simp
          rw [hcat, hlen] at hih
          exact hih

/-- `D.toMH1DFT` computes the exact same partial function as `D`. -/
theorem OneWayDFT.toMH1DFT_eval {Q α β : Type} (D : OneWayDFT Q α β) (w : List α) :
    D.toMH1DFT.eval w = D.eval w := by
  unfold MH1DFT.eval MH1DFT.run OneWayDFT.eval
  simp only [Nat.one_mul, MH1DFT.initCfg]
  cases hev : D.evalFrom D.start w with
  | none =>
      have hrej := D.toMH1DFT_reject_of_none [] w D.start [] hev
      simp only [List.nil_append, List.length_nil] at hrej
      change (if (D.toMH1DFT.runFuel w (w.length + 1)
          ⟨[], some D.start, fun _ => 0⟩).state.isNone = true then _ else none) = none
      rw [hrej]
      rfl
  | some res =>
      rcases res with ⟨qf, ov⟩
      have hsome := D.toMH1DFT_evalFrom_some [] w D.start qf [] ov hev
      simp only [List.nil_append, List.length_nil] at hsome
      change (if (D.toMH1DFT.runFuel w (w.length + 1)
          ⟨[], some D.start, fun _ => 0⟩).state.isNone = true then
        some (D.toMH1DFT.runFuel w (w.length + 1) ⟨[], some D.start, fun _ => 0⟩).out else none) =
        if D.accept qf = true then some ov else none
      rw [hsome]
      by_cases hacc : D.accept qf = true
      · simp [hacc]
      · simp [hacc]

/-- Relation preservation for `OneWayDFT.toMH1DFT`. -/
theorem OneWayDFT.toMH1DFT_rel {Q α β : Type} (D : OneWayDFT Q α β) :
    D.toMH1DFT.rel = D.toOneWayNFT.rel := by
  ext ⟨w, o⟩
  change D.toMH1DFT.accepts w o ↔ D.toOneWayNFT.accepts w o
  rw [MH1DFT.accepts_iff_eval, D.toMH1DFT_eval, D.toOneWayNFT_accepts_iff]

/-! ## Section 4: Concrete Running Examples 1 and 3 (Figure 2) -/

/-- Target partial function of Examples 1 and 3: maps every nonempty binary word `w` to
`(last w)^|w|` (`false = 0`, `true = 1`), and is undefined on `[]`. -/
def ex1Target : List Bool → Option (List Bool)
  | [] => none
  | a :: w => some (List.replicate (w.length + 1) ((a :: w).getLast (List.cons_ne_nil a w)))

/-- Helper characterization of `ex1Target` on words of length at least 2. -/
theorem ex1Target_cons_cons (a b : Bool) (w : List Bool) :
    ex1Target (a :: b :: w) =
      (ex1Target (b :: w)).map (fun rest => (b :: w).getLast (List.cons_ne_nil b w) :: rest) := by
  simp [ex1Target, List.replicate_succ]

/-- States of the 5-state functional `1NFT` from Example 1 (Figure 2a):
`qs` (initial), and `q_{guess, cur}` for `guess, cur ∈ {0, 1}`. -/
inductive Ex1State where
  -- Initial state before guessing the last input symbol.
  | qs
  -- Guessed last symbol is `0`, most recently read symbol is `0` (accepting).
  | q00
  -- Guessed last symbol is `0`, most recently read symbol is `1`.
  | q01
  -- Guessed last symbol is `1`, most recently read symbol is `0`.
  | q10
  -- Guessed last symbol is `1`, most recently read symbol is `1` (accepting).
  | q11
  deriving DecidableEq, Repr

instance : Fintype Ex1State where
  elems := {.qs, .q00, .q01, .q10, .q11}
  complete := fun s => by cases s <;> simp

/-- State helper `ex1GuessState g cur` selecting state `q_{g, cur}` in Figure 2a. -/
def ex1GuessState (g cur : Bool) : Ex1State :=
  match g, cur with
  | false, false => .q00
  | false, true => .q01
  | true, false => .q10
  | true, true => .q11

/-- The 5-state `1NFT` from Example 1 (Figure 2a). -/
def ex1NFT : OneWayNFT Ex1State Bool Bool where
  start := .qs
  accept := fun s =>
    match s with
    | .q00 | .q11 => true
    | _ => false
  edges := fun s a =>
    match s with
    | .qs => [(ex1GuessState false a, [false]), (ex1GuessState true a, [true])]
    | .q00 | .q01 => [(ex1GuessState false a, [false])]
    | .q10 | .q11 => [(ex1GuessState true a, [true])]

/-- Runs of `ex1NFT` starting from `ex1GuessState g cur` are deterministic and replicate `g`. -/
theorem ex1NFT_run_guess_iff (g cur : Bool) (w : List Bool) (qf : Ex1State) (o : List Bool) :
    ex1NFT.Run (ex1GuessState g cur) w qf o ↔
      qf = ex1GuessState g ((cur :: w).getLast (List.cons_ne_nil cur w)) ∧
        o = List.replicate w.length g := by
  induction w generalizing cur o with
  | nil =>
      rw [OneWayNFT.Run.nil_iff]
      simp [eq_comm]
  | cons a w ih =>
      rw [OneWayNFT.Run.cons_iff]
      have hedges : ex1NFT.edges (ex1GuessState g cur) a = [(ex1GuessState g a, [g])] := by
        cases g <;> cases cur <;> rfl
      rw [hedges]
      simp only [List.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨qm, o₁, o₂, rfl, ⟨rfl, rfl⟩, hr⟩
        obtain ⟨hqf, ho₂⟩ := (ih a o₂).mp hr
        refine ⟨?_, ?_⟩
        · simpa [List.getLast_cons] using hqf
        · simp [ho₂, List.replicate_succ]
      · rintro ⟨hqf, ho⟩
        refine ⟨ex1GuessState g a, [g], List.replicate w.length g, ?_, ⟨rfl, rfl⟩, ?_⟩
        · simpa [List.replicate_succ] using ho
        · exact (ih a (List.replicate w.length g)).mpr
            ⟨by simpa [List.getLast_cons] using hqf, rfl⟩

/-- Acceptance predicate of `ex1NFT` on `ex1GuessState g cur` holds iff `g = cur`. -/
theorem ex1NFT_accept_guess (g cur : Bool) :
    ex1NFT.accept (ex1GuessState g cur) = true ↔ g = cur := by
  cases g <;> cases cur <;> simp [ex1NFT, ex1GuessState]

/-- **Example 1 Exact Characterization:** `ex1NFT` accepts `(w, o)` iff `ex1Target w = some o`. -/
theorem ex1NFT_accepts_iff (w o : List Bool) :
    ex1NFT.accepts w o ↔ ex1Target w = some o := by
  rw [OneWayNFT.accepts_iff]
  cases w with
  | nil =>
      simp only [ex1Target, OneWayNFT.Run.nil_iff]
      constructor
      · rintro ⟨qf, hacc, rfl, _⟩
        simp [ex1NFT] at hacc
      · intro h; cases h
  | cons a w =>
      simp only [OneWayNFT.Run.cons_iff, ex1Target, Option.some.injEq]
      constructor
      · rintro ⟨qf, hacc, qm, o₁, o₂, rfl, he, hr⟩
        simp only [ex1NFT, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
        rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · obtain ⟨rfl, rfl⟩ := (ex1NFT_run_guess_iff false a w qf o₂).mp hr
          have hg := (ex1NFT_accept_guess false _).mp hacc
          simp [← hg, List.replicate_succ]
        · obtain ⟨rfl, rfl⟩ := (ex1NFT_run_guess_iff true a w qf o₂).mp hr
          have hg := (ex1NFT_accept_guess true _).mp hacc
          simp [← hg, List.replicate_succ]
      · intro ho
        set last := (a :: w).getLast (List.cons_ne_nil a w)
        refine ⟨ex1GuessState last last, (ex1NFT_accept_guess last last).mpr rfl,
          ex1GuessState last a, [last], List.replicate w.length last, ?_, ?_, ?_⟩
        · simpa [List.replicate_succ, eq_comm] using ho
        · cases last <;> simp [ex1NFT]
        · exact (ex1NFT_run_guess_iff last a w _ _).mpr ⟨rfl, rfl⟩

/-- `ex1NFT` is functional (`f-1NFT`). -/
theorem ex1NFT_isFunctional : ex1NFT.IsFunctional := by
  intro w o₁ o₂ h₁ h₂
  rw [ex1NFT_accepts_iff] at h₁ h₂
  rw [h₁] at h₂
  exact Option.some.inj h₂

/-- The 5-state functional `1NFT` of Example 1 bundled as a `Functional1NFT`. -/
def ex1Functional1NFT : Functional1NFT Ex1State Bool Bool where
  toOneWayNFT := ex1NFT
  functional := ex1NFT_isFunctional

/-- States of the 6-state 2-head `mh-1DFT` from Example 3 (Figure 2b). -/
inductive Ex3State where
  -- Initial state before head 0 reads the first symbol.
  | qs
  -- Head 0 scanning right; most recently seen symbol is `0`.
  | q0
  -- Head 0 scanning right; most recently seen symbol is `1`.
  | q1
  -- Head 0 at `⊣` having seen final `0`; head 1 emitting `0`s.
  | q0'
  -- Head 0 at `⊣` having seen final `1`; head 1 emitting `1`s.
  | q1'
  -- Designated accepting state `q_f`.
  | qf
  deriving DecidableEq, Repr

instance : Fintype Ex3State where
  elems := {.qs, .q0, .q1, .q0', .q1', .qf}
  complete := fun s => by cases s <;> simp

/-- Position vector for a 2-head `mh-1DFT` from a pair of natural numbers `(p₀, p₁)`. -/
def pos2 (p₀ p₁ : ℕ) : Fin 2 → ℕ
  | ⟨0, _⟩ => p₀
  | ⟨1, _⟩ => p₁

/-- Advance vector for a 2-head `mh-1DFT` from a pair of Booleans `(m₀, m₁)`. -/
def move2 (m₀ m₁ : Bool) : Fin 2 → Bool
  | ⟨0, _⟩ => m₀
  | ⟨1, _⟩ => m₁

/-- Explicit transition function of the 6-state 2-head `mh-1DFT` from Example 3 (Figure 2b). -/
def ex3Step (s : Ex3State) (e0 e1 : Option Bool) :
    Option (Ex3State × List Bool × (Fin 2 → Bool)) :=
  match s, e0, e1 with
  | .qs, some false, some _ => some (.q0, [], move2 true false)
  | .qs, some true, some _ => some (.q1, [], move2 true false)
  | .q0, some false, some _ => some (.q0, [], move2 true false)
  | .q0, some true, some _ => some (.q1, [], move2 true false)
  | .q0, none, some _ => some (.q0', [false], move2 false true)
  | .q1, some false, some _ => some (.q0, [], move2 true false)
  | .q1, some true, some _ => some (.q1, [], move2 true false)
  | .q1, none, some _ => some (.q1', [true], move2 false true)
  | .q0', none, some _ => some (.q0', [false], move2 false true)
  | .q0', none, none => some (.qf, [], move2 false false)
  | .q1', none, some _ => some (.q1', [true], move2 false true)
  | .q1', none, none => some (.qf, [], move2 false false)
  | _, _, _ => none

/-- The 6-state 2-head `mh-1DFT` from Example 3 (Figure 2b) computing `ex1Target`. -/
def ex3MH1DFT : MH1DFT Ex3State Bool Bool 2 where
  start := .qs
  accept := fun s => decide (s = .qf)
  step := fun s es => ex3Step s (es ⟨0, by decide⟩) (es ⟨1, by decide⟩)
  accept_no_step := by
    intro q es hq
    simp only [decide_eq_true_eq] at hq
    subst hq
    rfl
  endmarker_no_adv := by
    intro q es q' o ms hst i hi
    generalize he0 : es ⟨0, by decide⟩ = e0 at hst
    generalize he1 : es ⟨1, by decide⟩ = e1 at hst
    fin_cases i
    · rw [he0] at hi
      subst hi
      cases q <;> cases e1 <;> simp [ex3Step] at hst <;> (rcases hst with ⟨rfl, rfl, rfl⟩; rfl)
    · rw [he1] at hi
      subst hi
      cases q <;> cases e0 with
      | none =>
          simp [ex3Step] at hst <;> (rcases hst with ⟨rfl, rfl, rfl⟩; rfl)
      | some b => cases b <;> simp [ex3Step] at hst
  no_adv_implies_accept := by
    intro q es q' o ms hst hall
    have h0 := hall ⟨0, by decide⟩
    have h1 := hall ⟨1, by decide⟩
    generalize he0 : es ⟨0, by decide⟩ = e0 at hst
    generalize he1 : es ⟨1, by decide⟩ = e1 at hst
    cases q <;> cases e0 with
    | none =>
        cases e1 <;> simp [ex3Step] at hst <;>
          (rcases hst with ⟨rfl, rfl, rfl⟩; first | rfl | simp [move2] at h0 h1)
    | some b0 =>
        cases b0 <;> cases e1 <;> simp [ex3Step] at hst <;>
          (rcases hst with ⟨rfl, rfl, rfl⟩; simp [move2] at h0 h1)

/-- Helper mapping a Boolean symbol `b` to scanning state `q0`/`q1`. -/
def ex3ScanState : Bool → Ex3State
  | false => .q0
  | true => .q1

/-- Helper mapping a Boolean symbol `b` to emitting state `q0'`/`q1'`. -/
def ex3EmitState : Bool → Ex3State
  | false => .q0'
  | true => .q1'

/-- Emitting phase of `ex3MH1DFT`: once head 0 reaches `|w|` in state `ex3EmitState b`, head 1
scans from `k` to `|w|` emitting `b` at each remaining symbol and then accepts. -/
theorem ex3MH1DFT_emit_phase (w : List Bool) (b : Bool) :
    ∀ (d k : ℕ) (o : List Bool),
      w.length - k = d → k ≤ w.length →
      ex3MH1DFT.runFuel w (d + 1) ⟨o, ex3EmitState b, pos2 w.length k⟩ =
        ⟨o ++ List.replicate d b, .qf, pos2 w.length w.length⟩
  | 0, k, o, hd, hk => by
      have hkeq : k = w.length := by omega
      subst hkeq
      have hnone : w[w.length]? = none := List.getElem?_eq_none (le_refl _)
      have hst :
          ex3MH1DFT.stepCfg w ⟨o, ex3EmitState b, pos2 w.length w.length⟩ =
            some ⟨o, .qf, pos2 w.length w.length⟩ := by
        cases b <;>
          (unfold MH1DFT.stepCfg MH1DFT.tapeVec;
           simp only [ex3EmitState, ex3MH1DFT, ex3Step, pos2, hnone, List.append_nil];
           congr 1; simp only [MH1DFT.Config.mk.injEq, true_and];
           funext i; fin_cases i <;> rfl)
      rw [Nat.zero_add, MH1DFT.runFuel, hst]
      simp [MH1DFT.runFuel]
  | d + 1, k, o, hd, hk => by
      have hklt : k < w.length := by omega
      have hnone : w[w.length]? = none := List.getElem?_eq_none (le_refl _)
      have hsome : w[k]? = some (w[k]'hklt) := List.getElem?_eq_getElem hklt
      have hst :
          ex3MH1DFT.stepCfg w ⟨o, ex3EmitState b, pos2 w.length k⟩ =
            some ⟨o ++ [b], ex3EmitState b, pos2 w.length (k + 1)⟩ := by
        cases b <;>
          (unfold MH1DFT.stepCfg MH1DFT.tapeVec;
           simp only [ex3EmitState, ex3MH1DFT, ex3Step, pos2, hnone, hsome];
           congr 1; simp only [MH1DFT.Config.mk.injEq, true_and];
           funext i; fin_cases i <;> rfl)
      rw [show d + 1 + 1 = (d + 1) + 1 from rfl, MH1DFT.runFuel, hst]
      dsimp only
      rw [ex3MH1DFT_emit_phase w b d (k + 1) (o ++ [b]) (by omega) (by omega)]
      simp [List.replicate_succ, List.append_assoc]

/-- Scanning phase of `ex3MH1DFT`: from `ex3ScanState b` with head 0 at `k ≥ 1` and head 1 at `0`
on a nonempty word `w`, head 0 reads to `|w|` tracking the last symbol, then enters `ex3EmitState`
and outputs `(last w)^|w|`. -/
theorem ex3MH1DFT_scan_phase (a : Bool) (rest : List Bool) :
    ∀ (d k : ℕ) (b : Bool),
      (a :: rest).length - k = d → (hk1 : 1 ≤ k) → (hkle : k ≤ (a :: rest).length) →
      (a :: rest)[k - 1]'(by omega) = b →
      ex3MH1DFT.runFuel (a :: rest) (d + (a :: rest).length + 1)
          ⟨[], ex3ScanState b, pos2 k 0⟩ =
        ⟨List.replicate (a :: rest).length ((a :: rest).getLast (List.cons_ne_nil a rest)),
          .qf, pos2 (a :: rest).length (a :: rest).length⟩
  | 0, k, b, hd, hk1, hkle, hprev => by
      have hkeq : k = (a :: rest).length := by omega
      subst hkeq
      have hlast : (a :: rest).getLast (List.cons_ne_nil a rest) = b := by
        rw [List.getLast_eq_getElem]
        exact hprev
      have hnone : (a :: rest)[(a :: rest).length]? = none := List.getElem?_eq_none (le_refl _)
      have h0 : (a :: rest)[0]? = some a := rfl
      have hst :
          ex3MH1DFT.stepCfg (a :: rest) ⟨[], ex3ScanState b, pos2 (a :: rest).length 0⟩ =
            some ⟨[b], ex3EmitState b, pos2 (a :: rest).length 1⟩ := by
        cases b <;>
          (unfold MH1DFT.stepCfg MH1DFT.tapeVec;
           simp only [ex3ScanState, ex3EmitState, ex3MH1DFT, ex3Step, pos2, hnone, h0,
             List.nil_append];
           congr 1; simp only [MH1DFT.Config.mk.injEq, true_and];
           funext i; fin_cases i <;> rfl)
      rw [Nat.zero_add, MH1DFT.runFuel, hst]
      have hem := ex3MH1DFT_emit_phase (a :: rest) b rest.length 1 [b] (by simp) (by simp)
      change ex3MH1DFT.runFuel (a :: rest) (rest.length + 1)
        ⟨[b], ex3EmitState b, pos2 (a :: rest).length 1⟩ = _
      rw [hem, hlast]
      simp [List.replicate_succ]
  | d + 1, k, b, hd, hk1, hkle, _ => by
      have hklt : k < (a :: rest).length := by omega
      have h0 : (a :: rest)[0]? = some a := rfl
      set c := (a :: rest)[k]'hklt
      have hsome : (a :: rest)[k]? = some c := List.getElem?_eq_getElem hklt
      have hst :
          ex3MH1DFT.stepCfg (a :: rest) ⟨[], ex3ScanState b, pos2 k 0⟩ =
            some ⟨[], ex3ScanState c, pos2 (k + 1) 0⟩ := by
        cases b <;> cases hc : c <;>
          (unfold MH1DFT.stepCfg MH1DFT.tapeVec;
           simp only [ex3ScanState, ex3MH1DFT, ex3Step, pos2, hsome, hc, h0, List.nil_append];
           congr 1; simp only [MH1DFT.Config.mk.injEq, true_and];
           funext i; fin_cases i <;> rfl)
      have hadd : d + 1 + (a :: rest).length + 1 = (d + (a :: rest).length + 1) + 1 := by omega
      rw [hadd, MH1DFT.runFuel, hst]
      exact ex3MH1DFT_scan_phase a rest d (k + 1) c (by omega) (by omega) (by omega) rfl

/-- **Example 3 Exact Characterization:** `ex3MH1DFT` computes `ex1Target w` for every binary
word `w`. -/
theorem ex3MH1DFT_eval (w : List Bool) :
    ex3MH1DFT.eval w = ex1Target w := by
  cases w with
  | nil =>
      decide
  | cons a rest =>
      unfold MH1DFT.eval MH1DFT.run
      have h0 : (a :: rest)[0]? = some a := rfl
      have hst :
          ex3MH1DFT.stepCfg (a :: rest) ex3MH1DFT.initCfg =
            some ⟨[], ex3ScanState a, pos2 1 0⟩ := by
        cases a <;>
          (unfold MH1DFT.stepCfg MH1DFT.tapeVec MH1DFT.initCfg;
           simp only [ex3ScanState, ex3MH1DFT, ex3Step, h0, List.nil_append];
           congr 1; simp only [MH1DFT.Config.mk.injEq, true_and];
           funext i; fin_cases i <;> rfl)
      have hfuel : 2 * (a :: rest).length + 1 = (rest.length + (a :: rest).length + 1) + 1 := by
        simp; omega
      have hrun :
          ex3MH1DFT.runFuel (a :: rest) (2 * (a :: rest).length + 1) ex3MH1DFT.initCfg =
            ⟨List.replicate (a :: rest).length ((a :: rest).getLast (List.cons_ne_nil a rest)),
              .qf, pos2 (a :: rest).length (a :: rest).length⟩ := by
        rw [hfuel, MH1DFT.runFuel, hst]
        exact ex3MH1DFT_scan_phase a rest rest.length 1 a (by simp) (le_refl 1) (by simp) rfl
      rw [hrun]
      simp [ex3MH1DFT, ex1Target]

/-- **Examples 1 and 3 Equivalence:** the 2-head `mh-1DFT` `ex3MH1DFT` accepts the exact same
transduction as the 5-state `f-1NFT` `ex1Functional1NFT`. -/
theorem ex3MH1DFT_rel_eq_ex1 : ex3MH1DFT.rel = ex1Functional1NFT.toOneWayNFT.rel := by
  ext ⟨w, o⟩
  change ex3MH1DFT.accepts w o ↔ ex1NFT.accepts w o
  rw [MH1DFT.accepts_iff_eval, ex3MH1DFT_eval, ex1NFT_accepts_iff]

end PNP.RBT19MultiHeadTransducerCore
