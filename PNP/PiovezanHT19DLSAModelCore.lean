/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Logic.Function.Basic
import Mathlib.Tactic.Linarith
import PNP.Ovens23SwapModelCore

/-!
# Deterministic Linearizable Set Agreement Core Model (Piovezan–Hadzilacos–Toueg 2019)

Core shared-memory specifications, sequential and concurrent linearizable semantics (including
incomplete-operation completion/discard linearizations), inline object-initialization reductions,
and inline two-process read/write register bivalence impossibility for:
- Felipe de Azevedo Piovezan, Vassos Hadzilacos, and Sam Toueg,
  *"On Deterministic Linearizable Set Agreement Objects"*,
  *23rd International Conference on Principles of Distributed Systems (OPODIS 2019)*,
  LIPIcs Vol. 153, Article No. 16, pp. 16:1–16:15,
  `doi:10.4230/LIPIcs.OPODIS.2019.16`.

## Contents

1. **Ported `(n, k)`-SA and `(n, k)`-DLSA Specifications (`Definitions 1–7, 9`, `Observations 10, 23`):**
   - `PortedSpec`: `n`-ported deterministic sequential specification packaged with
     `PNP.Ovens23SwapModelCore.ObjSpec` via `Op := Fin n × V` and `Resp := V`.
   - `validSeq`, `SeqValidity`, `SeqKAgreement`, `DLSASpec`, `IsOblivious`, `observation23`,
     and `observation10`, plus a concrete counterexample separating full sequence obliviousness from
     last-operation-only port invariance.
2. **Concurrent Histories and Incomplete-Op Linearizability (`Definition 6` & Footnote 2):**
   - `ObjEvent`, `WellFormedEnd`, `Footnote2LinWitness`, `TwoProcObjProto`, and
     `Solves2ConsensusObj` using polymorphic `Option V` shared registers (`none` initial sentinel).
3. **Prefix/Shift Linearizability Machinery (`Section 3`):**
   - `seqHist`, `shiftHist`, `peelSeqHist`, `unshiftLinWitness`, `shiftLinWitness_up`, and
     `TwoProcObjProto.reachableSolo_reachableAdm`, providing the sequential-prefix peeling and
     ID-shifting primitives used by `PNP.PiovezanHT19InitAndTaskImpossCore`. -/

set_option autoImplicit false

namespace PNP.PiovezanHT19DLSAModelCore

open PNP.Ovens23SwapModelCore

/-! ## Section 1: Ported `(n, k)`-SA and `(n, k)`-DLSA Specifications -/

section SequentialSpecs

/-- A sequential operation triple `(port, prop, resp)` representing `ProposeSA(prop)` invoked on
`port` and returning `resp`. -/
abbrev SeqStep (n : ℕ) (V : Type) : Type := Fin n × V × V

/-- A finite sequential execution on an `n`-ported object over value domain `V`. -/
abbrev SeqExec (n : ℕ) (V : Type) : Type := List (SeqStep n V)

/-- Strip port indices from a sequential execution, retaining `(prop, resp)` pairs. -/
def stripPorts {n : ℕ} {V : Type} (S : SeqExec n V) : List (V × V) :=
  S.map (fun t => (t.2.1, t.2.2))

/-- Deterministic `n`-ported sequential object specification with domain `Dom`, initial state
`init`, and sequential transition `spec : Dom → (Fin n × V) → Dom × V`. -/
structure PortedSpec (n : ℕ) (V : Type) where
  -- Internal state domain of the sequential object.
  Dom : Type
  -- Initial internal state before any operation executes.
  init : Dom
  -- Deterministic sequential transition returning `(nextState, response)`.
  spec : Dom → Fin n × V → Dom × V

/-- Package a `PortedSpec n V` as an `Ovens23SwapModelCore.ObjSpec` with `Op := Fin n × V`
and `Resp := V`. -/
def PortedSpec.toObjSpec {n : ℕ} {V : Type} (O : PortedSpec n V) : ObjSpec where
  Dom := O.Dom
  init := O.init
  Op := Fin n × V
  Resp := V
  spec := O.spec

/-- Check that `PortedSpec.toObjSpec` embeds the port index inside `Op := Fin n × V`. -/
theorem PortedSpec.toObjSpec_op {n : ℕ} {V : Type} (O : PortedSpec n V) :
    O.toObjSpec.Op = (Fin n × V) := rfl

/-- Advance the internal state of `O` along sequential execution `S` starting from `s`. -/
def afterSeq {n : ℕ} {V : Type} (O : PortedSpec n V) : O.Dom → SeqExec n V → O.Dom
  | s, [] => s
  | s, (p, v, _) :: rest => afterSeq O (O.spec s (p, v)).1 rest

/-- Predicate holding iff every step `(p, v, u)` in `S` matches the deterministic response of `O`
starting from state `s`. -/
def validSeqFrom {n : ℕ} {V : Type} (O : PortedSpec n V) : O.Dom → SeqExec n V → Prop
  | _, [] => True
  | s, (p, v, u) :: rest => (O.spec s (p, v)).2 = u ∧ validSeqFrom O (O.spec s (p, v)).1 rest

/-- Predicate holding iff `S` is a valid finite sequential execution of `O` from `O.init`. -/
def validSeq {n : ℕ} {V : Type} (O : PortedSpec n V) (S : SeqExec n V) : Prop :=
  validSeqFrom O O.init S

/-- `afterSeq` composes across list concatenation. -/
theorem afterSeq_append {n : ℕ} {V : Type} (O : PortedSpec n V) (s : O.Dom)
    (S₁ S₂ : SeqExec n V) :
    afterSeq O s (S₁ ++ S₂) = afterSeq O (afterSeq O s S₁) S₂ := by
  induction S₁ generalizing s with
  | nil => rfl
  | cons t rest ih => exact ih (O.spec s (t.1, t.2.1)).1

/-- `validSeqFrom` decomposes across list concatenation. -/
theorem validSeqFrom_append {n : ℕ} {V : Type} (O : PortedSpec n V) (s : O.Dom)
    (S₁ S₂ : SeqExec n V) :
    validSeqFrom O s (S₁ ++ S₂) ↔
      validSeqFrom O s S₁ ∧ validSeqFrom O (afterSeq O s S₁) S₂ := by
  induction S₁ generalizing s with
  | nil => simp [validSeqFrom, afterSeq]
  | cons t rest ih =>
    rcases t with ⟨p, v, u⟩
    simp only [List.cons_append, validSeqFrom, afterSeq, ih]
    tauto

/-- `validSeq` decomposes across list concatenation. -/
theorem validSeq_append {n : ℕ} {V : Type} (O : PortedSpec n V) (S₁ S₂ : SeqExec n V) :
    validSeq O (S₁ ++ S₂) ↔
      validSeq O S₁ ∧ validSeqFrom O (afterSeq O O.init S₁) S₂ :=
  validSeqFrom_append O O.init S₁ S₂

/-- Prefix closure of `validSeq`: any prefix of a valid sequential execution is valid. -/
theorem validSeq_prefix {n : ℕ} {V : Type} (O : PortedSpec n V) {S₁ S₂ : SeqExec n V}
    (h : validSeq O (S₁ ++ S₂)) : validSeq O S₁ :=
  ((validSeq_append O S₁ S₂).1 h).1

/-- Sequential determinism (`Definition 5`): extending a valid execution `S` on port `p` with
proposal `v` uniquely determines the response `u`. -/
theorem seq_deterministic {n : ℕ} {V : Type} (O : PortedSpec n V) {S : SeqExec n V}
    {p : Fin n} {v u u' : V}
    (h₁ : validSeq O (S ++ [(p, v, u)])) (h₂ : validSeq O (S ++ [(p, v, u')])) :
    u = u' := by
  rw [validSeq_append] at h₁ h₂
  rcases h₁ with ⟨_, h₁r⟩
  rcases h₂ with ⟨_, h₂r⟩
  simp only [validSeqFrom] at h₁r h₂r
  exact h₁r.1.symm.trans h₂r.1

/-- Sequential totality: every valid sequential execution `S` can be extended on any port `p`
with any proposal `v`. -/
theorem seq_total {n : ℕ} {V : Type} (O : PortedSpec n V) {S : SeqExec n V}
    (hS : validSeq O S) (p : Fin n) (v : V) :
    ∃ u : V, validSeq O (S ++ [(p, v, u)]) := by
  refine ⟨(O.spec (afterSeq O O.init S) (p, v)).2, ?_⟩
  rw [validSeq_append]
  exact ⟨hS, rfl, trivial⟩

/-- Abstract sequential behavior predicate on `SeqExec n V` satisfying `Definition 5`
determinism. -/
def IsDeterministicBehavior {n : ℕ} {V : Type} (B : SeqExec n V → Prop) : Prop :=
  ∀ S p v u u', B (S ++ [(p, v, u)]) → B (S ++ [(p, v, u')]) → u = u'

/-- Every `PortedSpec` induces a deterministic sequential behavior predicate. -/
theorem portedSpec_isDeterministic {n : ℕ} {V : Type} (O : PortedSpec n V) :
    IsDeterministicBehavior (validSeq O) :=
  fun _ _ _ _ _ h₁ h₂ => seq_deterministic O h₁ h₂

/-- Sequential validity invariant (`Definition 1(a)`): given the list `seen` of previously
proposed values, every response equals either its own proposal or a value in `seen`. -/
def SeqValidityFrom {n : ℕ} {V : Type} (seen : List V) : SeqExec n V → Prop
  | [] => True
  | (_, v, u) :: rest => (u = v ∨ u ∈ seen) ∧ SeqValidityFrom (v :: seen) rest

/-- Sequential validity (`Definition 1(a)`): every response in `S` was proposed by itself or an
earlier operation in `S`. -/
def SeqValidity {n : ℕ} {V : Type} (S : SeqExec n V) : Prop :=
  SeqValidityFrom [] S

/-- `SeqValidityFrom` is monotone when `seen₁ ⊆ seen₂`. -/
theorem seqValidityFrom_mono {n : ℕ} {V : Type} {seen₁ seen₂ : List V}
    (hsub : ∀ x, x ∈ seen₁ → x ∈ seen₂) {S : SeqExec n V}
    (h : SeqValidityFrom seen₁ S) : SeqValidityFrom seen₂ S := by
  induction S generalizing seen₁ seen₂ with
  | nil => trivial
  | cons t rest ih =>
    rcases t with ⟨p, v, u⟩
    rcases h with ⟨hu, hrest⟩
    refine ⟨?_, ih ?_ hrest⟩
    · rcases hu with rfl | hu
      · exact Or.inl rfl
      · exact Or.inr (hsub u hu)
    · intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem v (hsub x hx)

/-- `SeqValidityFrom` splits over list concatenation. -/
theorem seqValidityFrom_append {n : ℕ} {V : Type} (seen : List V) (S₁ S₂ : SeqExec n V) :
    SeqValidityFrom seen (S₁ ++ S₂) ↔
      SeqValidityFrom seen S₁ ∧
      SeqValidityFrom ((S₁.map (fun t => t.2.1)).reverse ++ seen) S₂ := by
  induction S₁ generalizing seen with
  | nil => simp [SeqValidityFrom]
  | cons t rest ih =>
    rcases t with ⟨p, v, u⟩
    simp only [List.cons_append, SeqValidityFrom, List.map_cons, List.reverse_cons,
      List.append_assoc, List.cons_append, ih (v :: seen)]
    tauto

/-- Sequential `k`-agreement (`Definition 1(b)`): at most `k` distinct response values appear in
`S`. -/
def SeqKAgreement {n : ℕ} {V : Type} [DecidableEq V] (k : ℕ) (S : SeqExec n V) : Prop :=
  (S.map (fun t => t.2.2)).toFinset.card ≤ k

/-- Prefix closure of `SeqKAgreement`. -/
theorem seqKAgreement_prefix {n : ℕ} {V : Type} [DecidableEq V] {k : ℕ}
    {S₁ S₂ : SeqExec n V} (h : SeqKAgreement k (S₁ ++ S₂)) : SeqKAgreement k S₁ := by
  refine le_trans (Finset.card_le_card ?_) h
  intro x hx
  simp only [List.mem_toFinset, List.mem_map] at hx ⊢
  rcases hx with ⟨t, ht, rfl⟩
  exact ⟨t, List.mem_append_left S₂ ht, rfl⟩

/-- A deterministic linearizable `(n, k)`-set agreement specification (`(n, k)`-DLSA,
`Definitions 1–7`): a `PortedSpec` whose sequential executions satisfy validity and `k`-agreement
(with `1 ≤ n` and `1 ≤ k`). -/
structure DLSASpec (n k : ℕ) (V : Type) [DecidableEq V] extends PortedSpec n V where
  -- At least one port exists.
  hn : 1 ≤ n
  -- Set-agreement bound is at least one.
  hk : 1 ≤ k
  -- Every valid sequential execution satisfies validity.
  seq_validity : ∀ S, validSeq toPortedSpec S → SeqValidity S
  -- Every valid sequential execution satisfies `k`-agreement.
  seq_agreement : ∀ S, validSeq toPortedSpec S → SeqKAgreement k S

/-- Obliviousness (`Definition 9` and port-omission equivalence): valid sequential executions
depend only on the sequence of `(prop, resp)` pairs and never on the ports invoked. -/
def IsOblivious {n : ℕ} {V : Type} (O : PortedSpec n V) : Prop :=
  ∀ S₁ S₂ : SeqExec n V, stripPorts S₁ = stripPorts S₂ → (validSeq O S₁ ↔ validSeq O S₂)

/-- Last-step port independence (without prefix port invariance): changing only the final port
of an execution preserves membership. -/
def LastStepPortInvariant {n : ℕ} {V : Type} (O : PortedSpec n V) : Prop :=
  ∀ S : SeqExec n V, ∀ p₁ p₂ : Fin n, ∀ u v : V,
    validSeq O (S ++ [(p₁, u, v)]) → validSeq O (S ++ [(p₂, u, v)])

/-- `IsOblivious` strictly implies `LastStepPortInvariant`. -/
theorem isOblivious_implies_lastStepPortInvariant {n : ℕ} {V : Type} (O : PortedSpec n V)
    (hobl : IsOblivious O) : LastStepPortInvariant O := by
  intro S p₁ p₂ u v h
  refine (hobl (S ++ [(p₁, u, v)]) (S ++ [(p₂, u, v)]) ?_).1 h
  simp [stripPorts]

/-- State of `portHistoryDependentSpec`: records the first `(port, prop)` pair and, from the
second operation onward, the stabilized response value. -/
structure PortHistDom where
  -- First operation's `(port, proposal)`, if any.
  first : Option (Fin 4 × Fin 4)
  -- Stabilized response from the second operation onward.
  second : Option (Fin 4)
  deriving DecidableEq

/-- Underlying `PortedSpec` of `portHistoryDependentSpec`. -/
def portHistPorted : PortedSpec 4 (Fin 4) where
  Dom := PortHistDom
  init := { first := none, second := none }
  spec s pv :=
    match s.first, s.second with
    | none, _ => ({ first := some pv, second := none }, pv.2)
    | some (p₁, v₁), none =>
      let r := if p₁.val = 0 then v₁ else pv.2
      ({ first := some (p₁, v₁), second := some r }, r)
    | some (p₁, v₁), some r => ({ first := some (p₁, v₁), second := some r }, r)

private theorem portHist_after_second (p₁ v₁ r : Fin 4) (S : SeqExec 4 (Fin 4))
    (h : validSeqFrom portHistPorted { first := some (p₁, v₁), second := some r } S) :
    ∀ t ∈ S, t.2.2 = r := by
  induction S with
  | nil => intro _ hm; simp at hm
  | cons t rest ih =>
    rcases t with ⟨p, v, u⟩
    simp only [validSeqFrom, portHistPorted] at h
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h.1.symm
    · exact ih h.2 x hx

private theorem portHist_validity (S : SeqExec 4 (Fin 4)) (st : PortHistDom) (seen : List (Fin 4))
    (h1 : ∀ p₁ v₁, st.first = some (p₁, v₁) → v₁ ∈ seen)
    (h2 : ∀ r, st.second = some r → r ∈ seen)
    (hval : validSeqFrom portHistPorted st S) :
    SeqValidityFrom seen S := by
  induction S generalizing st seen with
  | nil => trivial
  | cons t rest ih =>
    rcases t with ⟨p, v, u⟩
    simp only [validSeqFrom, portHistPorted] at hval
    rcases hval with ⟨hu, hrest⟩
    cases hf : st.first with
    | none =>
      simp only [hf] at hu hrest
      subst hu
      refine ⟨Or.inl rfl, ih { first := some (p, v), second := none } (v :: seen) ?_ ?_ hrest⟩
      · intro p₁ v₁ heq; injection heq with hp; injection hp with _ hv; subst hv
        exact List.mem_cons_self
      · intro r heq; cases heq
    | some p₁v₁ =>
      rcases p₁v₁ with ⟨p₁, v₁⟩
      cases hs : st.second with
      | none =>
        simp only [hf, hs] at hu hrest
        have hv₁ := h1 p₁ v₁ hf
        have hmem : u = v ∨ u ∈ seen := by
          by_cases hz : p₁.val = 0
          · simp only [hz, ↓reduceIte] at hu; exact Or.inr (hu ▸ hv₁)
          · simp only [hz, ↓reduceIte] at hu; exact Or.inl hu.symm
        refine ⟨hmem, ih { first := some (p₁, v₁), second := some (if p₁.val = 0 then v₁ else v) }
          (v :: seen) ?_ ?_ hrest⟩
        · intro q₁ w₁ heq; injection heq with hp; injection hp with _ hw; subst hw
          exact List.mem_cons_of_mem v hv₁
        · intro r heq; injection heq with hr; subst hr
          by_cases hz : p₁.val = 0
          · simp [hz, List.mem_cons_of_mem v hv₁]
          · simp [hz]
      | some r =>
        simp only [hf, hs] at hu hrest
        subst hu
        refine ⟨Or.inr (h2 r hs), ih { first := some (p₁, v₁), second := some r } (v :: seen)
          ?_ ?_ hrest⟩
        · intro q₁ w₁ heq; injection heq with hp; injection hp with _ hw; subst hw
          exact List.mem_cons_of_mem v (h1 p₁ v₁ hf)
        · intro r' heq; injection heq with hr; subst hr
          exact List.mem_cons_of_mem v (h2 r hs)

/-- Concrete `(4, 2)`-DLSA specification whose response never depends on the final operation's
port (`LastStepPortInvariant`), yet whose second-step response depends on the *first* operation's
port (`¬ IsOblivious`). -/
def portHistoryDependentSpec : DLSASpec 4 2 (Fin 4) where
  toPortedSpec := portHistPorted
  hn := by decide
  hk := by decide
  seq_validity S hS :=
    portHist_validity S { first := none, second := none } []
      (fun _ _ h => by cases h) (fun _ h => by cases h) hS
  seq_agreement S hS := by
    cases S with
    | nil => simp [SeqKAgreement]
    | cons t₁ rest₁ =>
      cases rest₁ with
      | nil => simp [SeqKAgreement]
      | cons t₂ rest₂ =>
        rcases t₁ with ⟨p₁, v₁, u₁⟩
        rcases t₂ with ⟨p₂, v₂, u₂⟩
        simp only [validSeq, validSeqFrom, portHistPorted] at hS
        rcases hS with ⟨hu₁, hu₂, hrest⟩
        subst hu₁
        have hconst := portHist_after_second p₁ v₁
          (if p₁.val = 0 then v₁ else v₂) rest₂ (hu₂ ▸ hrest)
        have hsub : (((p₁, v₁, v₁) :: (p₂, v₂, u₂) :: rest₂).map (·.2.2)).toFinset ⊆
            {v₁, u₂} := by
          intro x hx
          simp only [List.mem_toFinset, List.mem_map] at hx
          rcases hx with ⟨t, ht, rfl⟩
          rcases List.mem_cons.1 ht with rfl | ht
          · simp
          · rcases List.mem_cons.1 ht with rfl | ht
            · simp
            · rw [hconst t ht, hu₂]; simp
        exact le_trans (Finset.card_le_card hsub) Finset.card_le_two

/-- `portHistoryDependentSpec` satisfies `LastStepPortInvariant` yet is NOT `IsOblivious`. -/
theorem lastStepPortInvariant_not_isOblivious :
    LastStepPortInvariant portHistoryDependentSpec.toPortedSpec ∧
    ¬ IsOblivious portHistoryDependentSpec.toPortedSpec := by
  have hport : portHistoryDependentSpec.toPortedSpec = portHistPorted := rfl
  rw [hport]
  refine ⟨?_, ?_⟩
  · intro S p₁ p₂ u v h
    rw [validSeq_append] at h ⊢
    rcases h with ⟨hS, hstep⟩
    refine ⟨hS, ?_⟩
    simp only [validSeqFrom] at hstep ⊢
    have hind : ∀ s : PortHistDom,
        (portHistPorted.spec s (p₁, u)).2 = (portHistPorted.spec s (p₂, u)).2 := by
      intro s
      cases hf : s.first <;> cases hs : s.second <;> simp [portHistPorted, hf, hs]
    rw [← hind (afterSeq portHistPorted portHistPorted.init S)]
    exact hstep
  · intro hobl
    let S₁ : SeqExec 4 (Fin 4) := [(0, 0, 0), (0, 1, 0)]
    let S₂ : SeqExec 4 (Fin 4) := [(1, 0, 0), (0, 1, 0)]
    have hstrip : stripPorts S₁ = stripPorts S₂ := rfl
    have h1 : validSeq portHistPorted S₁ := by
      simp [S₁, validSeq, validSeqFrom, portHistPorted]
    have h2 : validSeq portHistPorted S₂ :=
      (hobl S₁ S₂ hstrip).1 h1
    simp [S₂, validSeq, validSeqFrom, portHistPorted] at h2

/-- `Observation 23` (`p. 10`): for any `(n, k)`-DLSA object `O`, any two ports `p₁, p₂`, and
any `validSeq O [(p₁, a, a'), (p₂, b, b')]`, we have `a' = a` and `b' ∈ {a, b}`. -/
theorem observation23 {n k : ℕ} {V : Type} [DecidableEq V] (O : DLSASpec n k V)
    {p₁ p₂ : Fin n} {a a' b b' : V}
    (h : validSeq O.toPortedSpec [(p₁, a, a'), (p₂, b, b')]) :
    a' = a ∧ (b' = a ∨ b' = b) := by
  have hv := O.seq_validity [(p₁, a, a'), (p₂, b, b')] h
  simp only [SeqValidity, SeqValidityFrom, List.mem_nil_iff, or_false,
    List.mem_singleton] at hv
  rcases hv with ⟨ha, hb, _⟩
  exact ⟨ha, hb.symm⟩

/-- `Observation 10` (`p. 4`): for any oblivious `(n, k)`-DLSA object `O`, if `(p₁, a, a')(p₂, b, b')`
is a valid sequential execution, then `a' = a` and `b' ∈ {a, b}`. -/
theorem observation10 {n k : ℕ} {V : Type} [DecidableEq V] (O : DLSASpec n k V)
    (_hobl : IsOblivious O.toPortedSpec) {p₁ p₂ : Fin n} {a a' b b' : V}
    (h : validSeq O.toPortedSpec [(p₁, a, a'), (p₂, b, b')]) :
    a' = a ∧ (b' = a ∨ b' = b) :=
  observation23 O h

end SequentialSpecs

/-! ## Section 2: Concurrent Histories, Footnote-2 Linearizability, and 2-Process Protocols -/

section ConcurrentLinearizability

/-- Concurrent invocation or response event on an `n`-ported object over domain `V`. -/
inductive ObjEvent (n : ℕ) (V : Type) where
  | inv (id : ℕ) (port : Fin n) (val : V)
  | resp (id : ℕ) (port : Fin n) (val : V)
  deriving DecidableEq

/-- Real-time precedence `Precedes H id₁ id₂`: operation `id₁` responds in `H` strictly before
operation `id₂` is invoked in `H`. -/
def Precedes {n : ℕ} {V : Type} : List (ObjEvent n V) → ℕ → ℕ → Prop
  | [], _, _ => False
  | .resp id₁ _ _ :: rest, a, b =>
      (id₁ = a ∧ (∃ p v, .inv b p v ∈ rest)) ∨ Precedes rest a b
  | _ :: rest, a, b => Precedes rest a b

/-- List ordering predicate: `a` precedes `b` in list `xs`. -/
def ListBefore {α : Type} : List α → α → α → Prop
  | [], _, _ => False
  | x :: xs, a, b => (x = a ∧ b ∈ xs) ∨ ListBefore xs a b

/-- `ListBefore` is preserved under right-appending elements. -/
theorem listBefore_append_right {α : Type} {xs ys : List α} {a b : α}
    (h : ListBefore xs a b) : ListBefore (xs ++ ys) a b := by
  induction xs with
  | nil => exact False.elim h
  | cons x xs ih =>
    rcases h with ⟨rfl, hb⟩ | h
    · exact Or.inl ⟨rfl, List.mem_append_left ys hb⟩
    · exact Or.inr (ih h)

/-- Any element already in `xs` precedes a newly appended tail element `b`. -/
theorem listBefore_append_last {α : Type} {xs : List α} {a b : α}
    (ha : a ∈ xs) : ListBefore (xs ++ [b]) a b := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.1 ha with rfl | ha'
    · exact Or.inl ⟨rfl, List.mem_append_right xs (List.mem_singleton_self b)⟩
    · exact Or.inr (ih ha')

/-- `Precedes` is preserved under right-appending events. -/
theorem precedes_append_right {n : ℕ} {V : Type} {H H' : List (ObjEvent n V)} {a b : ℕ}
    (h : Precedes H a b) : Precedes (H ++ H') a b := by
  induction H with
  | nil => exact False.elim h
  | cons e rest ih =>
    cases e with
    | inv id p v => exact ih h
    | resp id p u =>
      rcases h with ⟨rfl, p', v', hmem⟩ | h
      · exact Or.inl ⟨rfl, p', v', List.mem_append_left H' hmem⟩
      · exact Or.inr (ih h)

/-- Appending a `.resp` event at the end of `H` creates no new real-time precedences. -/
theorem precedes_append_resp_iff {n : ℕ} {V : Type} {H : List (ObjEvent n V)}
    {id : ℕ} {p : Fin n} {u : V} {a b : ℕ} :
    Precedes (H ++ [.resp id p u]) a b ↔ Precedes H a b := by
  induction H with
  | nil => simp [Precedes]
  | cons e rest ih =>
    cases e with
    | inv i q v => exact ih
    | resp i q w =>
      simp only [List.cons_append, Precedes, ih]
      constructor
      · rintro (⟨rfl, p', v', hmem⟩ | h)
        · rcases List.mem_append.1 hmem with hmem | hmem
          · exact Or.inl ⟨rfl, p', v', hmem⟩
          · simp at hmem
        · exact Or.inr h
      · rintro (⟨rfl, p', v', hmem⟩ | h)
        · exact Or.inl ⟨rfl, p', v', List.mem_append_left [.resp id p u] hmem⟩
        · exact Or.inr h

/-- Appending `.inv b q v` adds a real-time precedence from every already-responded `a`. -/
theorem precedes_append_inv_of_resp {n : ℕ} {V : Type} {H : List (ObjEvent n V)}
    {a b : ℕ} {p q : Fin n} {u v : V} (hresp : .resp a p u ∈ H) :
    Precedes (H ++ [.inv b q v]) a b := by
  induction H with
  | nil => simp at hresp
  | cons e rest ih =>
    rcases List.mem_cons.1 hresp with rfl | hrest
    · exact Or.inl ⟨rfl, q, v, List.mem_append_right rest (List.mem_singleton_self _)⟩
    · cases e with
      | inv _ _ _ => exact ih hrest
      | resp _ _ _ => exact Or.inr (ih hrest)

/-- No operation `a` can precede another if `resp a` has not yet occurred in `H`. -/
theorem not_precedes_of_not_resp {n : ℕ} {V : Type} {H : List (ObjEvent n V)} {a b : ℕ}
    (hno : ∀ p u, .resp a p u ∉ H) : ¬ Precedes H a b := by
  induction H with
  | nil => exact False.elim
  | cons e rest ih =>
    have hno' : ∀ p u, .resp a p u ∉ rest :=
      fun p u hm => hno p u (List.mem_cons_of_mem e hm)
    cases e with
    | inv _ _ _ => exact ih hno'
    | resp id p u =>
      rintro (⟨rfl, _⟩ | h)
      · exact hno p u List.mem_cons_self
      · exact ih hno' h

/-- Inductive well-formedness judgement for a concurrent object history `H` ending with next
invocation ID `nextId` and pending port map `active : Fin n → Option ℕ` (`Section 2`). -/
inductive WellFormedEnd {n : ℕ} {V : Type} :
    List (ObjEvent n V) → ℕ → (Fin n → Option ℕ) → Prop where
  | nil : WellFormedEnd [] 0 (fun _ => none)
  | inv {H : List (ObjEvent n V)} {nextId : ℕ} {active : Fin n → Option ℕ}
      {p : Fin n} {v : V} :
      WellFormedEnd H nextId active → active p = none →
      WellFormedEnd (H ++ [.inv nextId p v]) (nextId + 1)
        (Function.update active p (some nextId))
  | resp {H : List (ObjEvent n V)} {nextId : ℕ} {active : Fin n → Option ℕ}
      {id : ℕ} {p : Fin n} {u : V} :
      WellFormedEnd H nextId active → active p = some id →
      WellFormedEnd (H ++ [.resp id p u]) nextId (Function.update active p none)

/-- A concurrent object history `H` is well-formed (`Section 2`). -/
def WellFormedObjHist {n : ℕ} {V : Type} (H : List (ObjEvent n V)) : Prop :=
  ∃ nextId active, WellFormedEnd H nextId active

/-- Structural bounds implied by `WellFormedEnd`: every event ID in `H` or `active` is `< nextId`,
invocations uniquely determine `(port, val)`, active operations have not yet responded, and
invocations have unique ports and payloads. -/
theorem wellFormedEnd_props {n : ℕ} {V : Type} {H : List (ObjEvent n V)} {nextId : ℕ}
    {active : Fin n → Option ℕ} (hwf : WellFormedEnd H nextId active) :
    (∀ id p v, .inv id p v ∈ H → id < nextId) ∧
    (∀ id p u, .resp id p u ∈ H → id < nextId) ∧
    (∀ p id, active p = some id →
      id < nextId ∧ (∃ v, .inv id p v ∈ H) ∧ (∀ p' u', .resp id p' u' ∉ H)) ∧
    (∀ id p₁ p₂ v₁ v₂, .inv id p₁ v₁ ∈ H → .inv id p₂ v₂ ∈ H → p₁ = p₂ ∧ v₁ = v₂) := by
  induction hwf with
  | nil =>
    refine ⟨fun _ _ _ h => by simp at h, fun _ _ _ h => by simp at h,
      fun _ _ h => by simp at h, fun _ _ _ _ _ h => by simp at h⟩
  | @inv H nid active p v hprev hnone ih =>
    rcases ih with ⟨hinv, hresp, hact, huniq⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro id q w hm
      rcases List.mem_append.1 hm with hm | hm
      · exact Nat.lt_succ_of_lt (hinv id q w hm)
      · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm
        omega
    · intro id q u hm
      rcases List.mem_append.1 hm with hm | hm
      · exact Nat.lt_succ_of_lt (hresp id q u hm)
      · simp at hm
    · intro q id hq
      by_cases hqp : q = p
      · subst hqp
        simp only [Function.update_self, Option.some.injEq] at hq
        subst hq
        refine ⟨Nat.lt_succ_self _, ⟨v, List.mem_append_right _ (List.mem_singleton_self _)⟩,
          fun p' u' hm => ?_⟩
        rcases List.mem_append.1 hm with hm | hm
        · have := hresp nid p' u' hm
          omega
        · simp at hm
      · simp only [Function.update_of_ne hqp] at hq
        obtain ⟨hlt, ⟨w, hmw⟩, hno⟩ := hact q id hq
        refine ⟨Nat.lt_succ_of_lt hlt, ⟨w, List.mem_append_left _ hmw⟩, fun p' u' hm => ?_⟩
        rcases List.mem_append.1 hm with hm | hm
        · exact hno p' u' hm
        · simp at hm
    · intro id p₁ p₂ v₁ v₂ hm₁ hm₂
      rcases List.mem_append.1 hm₁ with hm₁ | hm₁ <;>
        rcases List.mem_append.1 hm₂ with hm₂ | hm₂
      · exact huniq id p₁ p₂ v₁ v₂ hm₁ hm₂
      · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm₂
        have := hinv id p₁ v₁ hm₁
        omega
      · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm₁
        have := hinv id p₂ v₂ hm₂
        omega
      · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hm₁ hm₂
        exact ⟨hm₁.2.1.trans hm₂.2.1.symm, hm₁.2.2.trans hm₂.2.2.symm⟩
  | @resp H nid active id p u hprev hsome ih =>
    rcases ih with ⟨hinv, hresp, hact, huniq⟩
    obtain ⟨hidLt, ⟨v₀, hinv₀⟩, hnoResp⟩ := hact p id hsome
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro j q w hm
      rcases List.mem_append.1 hm with hm | hm
      · exact hinv j q w hm
      · simp at hm
    · intro j q w hm
      rcases List.mem_append.1 hm with hm | hm
      · exact hresp j q w hm
      · simp only [List.mem_singleton, ObjEvent.resp.injEq] at hm
        omega
    · intro q j hq
      by_cases hqp : q = p
      · subst hqp; simp at hq
      · simp only [Function.update_of_ne hqp] at hq
        obtain ⟨hlt, ⟨w, hmw⟩, hno⟩ := hact q j hq
        refine ⟨hlt, ⟨w, List.mem_append_left _ hmw⟩, fun p' u' hm => ?_⟩
        rcases List.mem_append.1 hm with hm | hm
        · exact hno p' u' hm
        · simp only [List.mem_singleton, ObjEvent.resp.injEq] at hm
          rcases hm with ⟨hidEq, _, _⟩
          subst hidEq
          exact hqp (huniq j q p w v₀ hmw hinv₀).1
    · intro j p₁ p₂ v₁ v₂ hm₁ hm₂
      rcases List.mem_append.1 hm₁ with hm₁ | hm₁ <;>
        rcases List.mem_append.1 hm₂ with hm₂ | hm₂
      · exact huniq j p₁ p₂ v₁ v₂ hm₁ hm₂
      · simp at hm₂
      · simp at hm₁
      · simp at hm₁

/-- Footnote-2 linearizability witness (`Definition 6` and Footnote 2) for a concurrent history
`H` relative to deterministic object `O` and initialization prefix `S₀`: selects a duplicate-free
sequence of operations (`linSteps`) retaining every complete operation in `H` (while optionally
completing or discarding incomplete operations), matches `O` sequentially after `S₀`, and respects
real-time precedence `Precedes H`. -/
structure Footnote2LinWitness {n : ℕ} {V : Type}
    (O : PortedSpec n V) (S₀ : SeqExec n V) (H : List (ObjEvent n V)) where
  -- Linearized sequence of `(opId, port, prop, resp)` tuples after `S₀`.
  linSteps : List (ℕ × Fin n × V × V)
  -- No operation ID is linearized twice.
  nodup_ids : (linSteps.map Prod.fst).Nodup
  -- Every linearized operation corresponds to an invocation in `H`.
  inv_mem : ∀ e ∈ linSteps, ObjEvent.inv e.1 e.2.1 e.2.2.1 ∈ H
  -- Every completed operation in `H` is linearized with its exact observed response.
  resp_mem : ∀ id p u, ObjEvent.resp id p u ∈ H → ∃ v, (id, p, v, u) ∈ linSteps
  -- The resulting sequence `S₀ ++ linSteps` is a valid sequential execution of `O`.
  seq_valid : validSeq O (S₀ ++ linSteps.map Prod.snd)
  -- Real-time precedence in `H` is preserved in `linSteps`.
  real_time : ∀ e₁ ∈ linSteps, ∀ e₂ ∈ linSteps,
    Precedes H e₁.1 e₂.1 → ListBefore (linSteps.map Prod.fst) e₁.1 e₂.1

/-- Empty history `[]` is trivially Footnote-2 linearizable for any valid `S₀`. -/
def Footnote2LinWitness.empty {n : ℕ} {V : Type} (O : PortedSpec n V)
    {S₀ : SeqExec n V} (hS₀ : validSeq O S₀) : Footnote2LinWitness O S₀ [] where
  linSteps := []
  nodup_ids := List.nodup_nil
  inv_mem _ h := False.elim (List.not_mem_nil h)
  resp_mem _ _ _ h := False.elim (List.not_mem_nil h)
  seq_valid := by simpa using hS₀
  real_time _ h := False.elim (List.not_mem_nil h)

/-- Adding an invocation `inv id p v` preserves any existing Footnote-2 linearization witness
when `id` has not yet appeared in `W.linSteps`. -/
def Footnote2LinWitness.appendInv {n : ℕ} {V : Type} {O : PortedSpec n V} {S₀ : SeqExec n V}
    {H : List (ObjEvent n V)} (W : Footnote2LinWitness O S₀ H) (id : ℕ) (p : Fin n) (v : V)
    (hnotin : id ∉ W.linSteps.map Prod.fst) :
    Footnote2LinWitness O S₀ (H ++ [.inv id p v]) where
  linSteps := W.linSteps
  nodup_ids := W.nodup_ids
  inv_mem e he := List.mem_append_left [.inv id p v] (W.inv_mem e he)
  resp_mem id' p' u' hm := by
    rcases List.mem_append.1 hm with hm | hm
    · exact W.resp_mem id' p' u' hm
    · simp at hm
  seq_valid := W.seq_valid
  real_time e₁ he₁ e₂ he₂ hprec := by
    apply W.real_time e₁ he₁ e₂ he₂
    have he₂ne : e₂.1 ≠ id := fun heq => hnotin (heq ▸ List.mem_map_of_mem he₂)
    clear W he₁ he₂ hnotin
    induction H with
    | nil => simp [Precedes] at hprec
    | cons ev rest ih =>
      cases ev with
      | inv _ _ _ => exact ih hprec
      | resp rid rp ru =>
        rcases hprec with ⟨rfl, q, w, hmem⟩ | hprec
        · rcases List.mem_append.1 hmem with hmem | hmem
          · exact Or.inl ⟨rfl, q, w, hmem⟩
          · simp only [List.mem_singleton, ObjEvent.inv.injEq] at hmem
            exact False.elim (he₂ne hmem.1)
        · exact Or.inr (ih hprec)

/-- Completing a pending operation `(id, p, v)` in `H` always admits a valid Footnote-2
linearizable response `u`: either `id` was already linearized early inside `W`, or `id` is
appended at the end of `W.linSteps`. -/
theorem exists_footnote2_completion {n : ℕ} {V : Type} {O : PortedSpec n V} {S₀ : SeqExec n V}
    {H : List (ObjEvent n V)} (W : Footnote2LinWitness O S₀ H)
    {id : ℕ} {p : Fin n} {v : V} (hinv : .inv id p v ∈ H)
    (hnoresp : ∀ p' u', .resp id p' u' ∉ H)
    (hinvUnique : ∀ p' v', .inv id p' v' ∈ H → p' = p ∧ v' = v) :
    ∃ u : V, Nonempty (Footnote2LinWitness O S₀ (H ++ [.resp id p u])) := by
  by_cases hmem : ∃ e ∈ W.linSteps, e.1 = id
  · rcases hmem with ⟨⟨id', p', v', u'⟩, heMem, rfl⟩
    obtain ⟨rfl, rfl⟩ := hinvUnique p' v' (W.inv_mem _ heMem)
    refine ⟨u', ⟨{
      linSteps := W.linSteps
      nodup_ids := W.nodup_ids
      inv_mem := fun e he => List.mem_append_left [.resp id' p' u'] (W.inv_mem e he)
      resp_mem := fun j q w hm => by
        rcases List.mem_append.1 hm with hm | hm
        · exact W.resp_mem j q w hm
        · simp only [List.mem_singleton, ObjEvent.resp.injEq] at hm
          rcases hm with ⟨rfl, rfl, rfl⟩
          exact ⟨v', heMem⟩
      seq_valid := W.seq_valid
      real_time := fun e₁ he₁ e₂ he₂ hp =>
        W.real_time e₁ he₁ e₂ he₂ (precedes_append_resp_iff.1 hp)
    }⟩⟩
  · let sEnd := afterSeq O O.init (S₀ ++ W.linSteps.map Prod.snd)
    let u := (O.spec sEnd (p, v)).2
    have hnotin : id ∉ W.linSteps.map Prod.fst := fun hm =>
      let ⟨e, he, hid⟩ := List.mem_map.1 hm; hmem ⟨e, he, hid⟩
    refine ⟨u, ⟨{
      linSteps := W.linSteps ++ [(id, p, v, u)]
      nodup_ids := by
        rw [List.map_append, List.map_singleton, List.nodup_append]
        refine ⟨W.nodup_ids, List.nodup_singleton id, ?_⟩
        intro a ha b hb hne
        subst hne
        rw [List.mem_singleton.1 hb] at ha
        exact hnotin ha
      inv_mem := fun e he => by
        rcases List.mem_append.1 he with he | he
        · exact List.mem_append_left [.resp id p u] (W.inv_mem e he)
        · simp only [List.mem_singleton] at he; subst he
          exact List.mem_append_left [.resp id p u] hinv
      resp_mem := fun j q w hm => by
        rcases List.mem_append.1 hm with hm | hm
        · rcases W.resp_mem j q w hm with ⟨v', hv'⟩
          exact ⟨v', List.mem_append_left _ hv'⟩
        · simp only [List.mem_singleton, ObjEvent.resp.injEq] at hm
          rcases hm with ⟨rfl, rfl, rfl⟩
          exact ⟨v, List.mem_append_right _ (List.mem_singleton_self _)⟩
      seq_valid := by
        have hSeq : S₀ ++ (W.linSteps ++ [(id, p, v, u)]).map Prod.snd =
            (S₀ ++ W.linSteps.map Prod.snd) ++ [(p, v, u)] := by simp [List.append_assoc]
        rw [hSeq, validSeq_append]
        exact ⟨W.seq_valid, rfl, trivial⟩
      real_time := fun e₁ he₁ e₂ he₂ hp => by
        rw [precedes_append_resp_iff] at hp
        rw [List.map_append, List.map_singleton]
        rcases List.mem_append.1 he₁ with he₁ | he₁ <;>
          rcases List.mem_append.1 he₂ with he₂ | he₂
        · exact listBefore_append_right (W.real_time e₁ he₁ e₂ he₂ hp)
        · simp only [List.mem_singleton] at he₂; subst he₂
          exact listBefore_append_last (List.mem_map_of_mem he₁)
        · simp only [List.mem_singleton] at he₁; subst he₁
          exact False.elim (not_precedes_of_not_resp hnoresp hp)
        · simp only [List.mem_singleton] at he₁ he₂; subst he₁; subst he₂
          exact False.elim (not_precedes_of_not_resp hnoresp hp)
    }⟩⟩

/-- Actions available to a process in a 2-process asynchronous protocol accessing atomic shared
read/write registers (`RegIdx → RegVal`) and one `n`-ported object (`PortedSpec n V`). -/
inductive TwoProcObjAct (n : ℕ) (V RegIdx RegVal : Type) where
  | writeReg (r : RegIdx) (val : RegVal)
  | readReg (r : RegIdx)
  | invObj (port : Fin n) (val : V)
  | waitResp
  | decide (val : V)
  | halted

/-- Two-process asynchronous protocol using shared read/write registers and one `n`-ported
object. -/
structure TwoProcObjProto (n : ℕ) (V RegIdx RegVal : Type) where
  -- Per-process local state type.
  State : Type
  -- Initial register values (e.g., `none : Option V`).
  initReg : RegIdx → RegVal
  -- Initial local state given process ID and input proposal.
  initState : Fin 2 → V → State
  -- Write-once local decision value (`none` if undecided).
  decided : State → Option V
  -- Next action poised by process `pid` in local state `s`.
  nextAct : Fin 2 → State → TwoProcObjAct n V RegIdx RegVal
  -- Local state update (`none` for simple actions, `some (inl rv)` for `readReg`,
  -- `some (inr u)` for `waitResp`).
  stepFn : Fin 2 → State → Option (Sum RegVal V) → State
  -- Decision monotonicity across `stepFn`.
  stepFn_decided_mono : ∀ pid s res v, decided s = some v → decided (stepFn pid s res) = some v

/-- Global configuration of a `TwoProcObjProto`. -/
@[ext]
structure TwoProcObjConfig {n : ℕ} {V RegIdx RegVal : Type}
    (P : TwoProcObjProto n V RegIdx RegVal) where
  -- Shared atomic registers.
  regs : RegIdx → RegVal
  -- Per-process local state.
  procState : Fin 2 → P.State
  -- Pending object operation `(opId, port, prop)` per process, if any.
  pending : Fin 2 → Option (ℕ × Fin n × V)
  -- Next fresh invocation ID.
  nextId : ℕ
  -- Accumulated object event history in chronological order.
  hist : List (ObjEvent n V)

/-- Initial global configuration on inputs `inp : Fin 2 → V`. -/
def TwoProcObjProto.initConfig {n : ℕ} {V RegIdx RegVal : Type}
    (P : TwoProcObjProto n V RegIdx RegVal) (inp : Fin 2 → V) : TwoProcObjConfig P where
  regs := P.initReg
  procState := fun pid => P.initState pid (inp pid)
  pending := fun _ => none
  nextId := 0
  hist := []

/-- Execute one atomic step `(pid, respOpt)` from configuration `C`. -/
def TwoProcObjProto.step {n : ℕ} {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    (P : TwoProcObjProto n V RegIdx RegVal)
    (C : TwoProcObjConfig P) (e : Fin 2 × Option V) : TwoProcObjConfig P :=
  let pid := e.1
  let s := C.procState pid
  match P.decided s with
  | some _ => C
  | none =>
    match P.nextAct pid s with
    | .writeReg r val =>
      { C with
        regs := Function.update C.regs r val
        procState := Function.update C.procState pid (P.stepFn pid s none) }
    | .readReg r =>
      { C with
        procState := Function.update C.procState pid (P.stepFn pid s (some (Sum.inl (C.regs r)))) }
    | .invObj port val =>
      { C with
        procState := Function.update C.procState pid (P.stepFn pid s none)
        pending := Function.update C.pending pid (some (C.nextId, port, val))
        nextId := C.nextId + 1
        hist := C.hist ++ [.inv C.nextId port val] }
    | .waitResp =>
      match C.pending pid, e.2 with
      | some (id, port, _), some u =>
        { C with
          procState := Function.update C.procState pid (P.stepFn pid s (some (Sum.inr u)))
          pending := Function.update C.pending pid none
          hist := C.hist ++ [.resp id port u] }
      | _, _ => C
    | .decide _ =>
      { C with procState := Function.update C.procState pid (P.stepFn pid s none) }
    | .halted => C

/-- Step admissibility condition: `waitResp` supplies `some u` matching `pending pid` and
preserving Footnote-2 linearizability, `invObj` uses a free port when `pid` is idle, and all
other actions pass `none`. -/
def TwoProcObjProto.StepEnabled {n : ℕ} {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    (P : TwoProcObjProto n V RegIdx RegVal)
    (O : PortedSpec n V) (S₀ : SeqExec n V)
    (C : TwoProcObjConfig P) (e : Fin 2 × Option V) : Prop :=
  let pid := e.1
  let s := C.procState pid
  match P.decided s with
  | some _ => e.2 = none
  | none =>
    match P.nextAct pid s with
    | .invObj port _ =>
      e.2 = none ∧ C.pending pid = none ∧
      (∀ q op, C.pending q = some op → op.2.1 ≠ port)
    | .waitResp =>
      (∃ id port v u, C.pending pid = some (id, port, v) ∧ e.2 = some u) ∧
      Nonempty (Footnote2LinWitness O S₀ (P.step C e).hist)
    | _ => e.2 = none

/-- Reachable admissible configuration after finitely many enabled steps from `initConfig P inp`. -/
inductive TwoProcObjProto.ReachableAdm {n : ℕ} {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    (P : TwoProcObjProto n V RegIdx RegVal) (O : PortedSpec n V) (S₀ : SeqExec n V)
    (inp : Fin 2 → V) : TwoProcObjConfig P → Prop where
  | init : ReachableAdm P O S₀ inp (P.initConfig inp)
  | step {C : TwoProcObjConfig P} (e : Fin 2 × Option V) :
      ReachableAdm P O S₀ inp C → P.StepEnabled O S₀ C e →
      ReachableAdm P O S₀ inp (P.step C e)

/-- Reachable admissible two-process executions preserve the object invariant. -/
theorem TwoProcObjProto.reachableAdm_invariants {n : ℕ} {V RegIdx RegVal : Type}
    [DecidableEq RegIdx] (P : TwoProcObjProto n V RegIdx RegVal) (O : PortedSpec n V)
    {S₀ : SeqExec n V}
    (hS₀ : validSeq O S₀) (inp : Fin 2 → V) {C : TwoProcObjConfig P}
    (hC : P.ReachableAdm O S₀ inp C) :
    Nonempty (Footnote2LinWitness O S₀ C.hist) ∧
    (∃ active : Fin n → Option ℕ, WellFormedEnd C.hist C.nextId active ∧
      ∀ port id, active port = some id ↔ ∃ q v, C.pending q = some (id, port, v)) ∧
    (∀ q id p v, C.pending q = some (id, p, v) →
      id < C.nextId ∧ .inv id p v ∈ C.hist ∧ (∀ p' u', .resp id p' u' ∉ C.hist)) ∧
    (∀ q₁ q₂ op₁ op₂, q₁ ≠ q₂ → C.pending q₁ = some op₁ → C.pending q₂ = some op₂ →
      op₁.1 ≠ op₂.1 ∧ op₁.2.1 ≠ op₂.2.1) := by
  induction hC with
  | init =>
    refine ⟨⟨Footnote2LinWitness.empty O hS₀⟩, ⟨fun _ => none, WellFormedEnd.nil, ?_⟩, ?_, ?_⟩
    · intro port id; simp [TwoProcObjProto.initConfig]
    · intro q id p v h; simp [TwoProcObjProto.initConfig] at h
    · intro q₁ q₂ op₁ op₂ _ h; simp [TwoProcObjProto.initConfig] at h
  | @step C e _ hen ih =>
    rcases ih with ⟨⟨W⟩, ⟨active, hwf, hact⟩, hpend, hdisj⟩
    rcases e with ⟨pid, respOpt⟩
    have hwfP := wellFormedEnd_props hwf
    simp only [TwoProcObjProto.step, TwoProcObjProto.StepEnabled] at hen ⊢
    cases hdec : P.decided (C.procState pid) with
    | some v => exact ⟨⟨W⟩, ⟨active, hwf, hact⟩, hpend, hdisj⟩
    | none =>
      cases hactKind : P.nextAct pid (C.procState pid) with
      | writeReg _ _ | readReg _ | decide _ | halted =>
        exact ⟨⟨W⟩, ⟨active, hwf, hact⟩, hpend, hdisj⟩
      | invObj port val =>
        simp only [hdec, hactKind] at hen ⊢
        rcases hen with ⟨rfl, hpnone, hfree⟩
        have hnotin : C.nextId ∉ W.linSteps.map Prod.fst := by
          intro hm; rcases List.mem_map.1 hm with ⟨e, he, hid⟩
          have := hwfP.1 e.1 e.2.1 e.2.2.1 (W.inv_mem e he); omega
        have hnone : active port = none := by
          cases hap : active port with
          | none => rfl
          | some id =>
            obtain ⟨q, v, hq⟩ := (hact port id).1 hap
            exact False.elim (hfree q (id, port, v) hq rfl)
        refine ⟨⟨W.appendInv C.nextId port val hnotin⟩,
          ⟨Function.update active port (some C.nextId), WellFormedEnd.inv hwf hnone, ?_⟩, ?_, ?_⟩
        · intro pt id
          by_cases hpt : pt = port
          · subst hpt; simp only [Function.update_self, Option.some.injEq]
            constructor
            · rintro rfl; exact ⟨pid, val, Function.update_self _ _ _⟩
            · rintro ⟨q, v, hq⟩
              by_cases hqp : q = pid
              · subst hqp; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hq
                exact hq.1
              · simp only [Function.update_of_ne hqp] at hq
                exact False.elim (hfree q (id, pt, v) hq rfl)
          · simp only [Function.update_of_ne hpt, hact pt id]
            constructor <;> rintro ⟨q, v, hq⟩
            · have hqp : q ≠ pid := fun heq => by subst heq; simp [hpnone] at hq
              exact ⟨q, v, by simpa [Function.update_of_ne hqp] using hq⟩
            · by_cases hqp : q = pid
              · subst hqp; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hq
                exact False.elim (hpt hq.2.1.symm)
              · exact ⟨q, v, by simpa [Function.update_of_ne hqp] using hq⟩
        · intro q id p v hq
          by_cases hqp : q = pid
          · subst hqp; simp only [Function.update_self, Option.some.injEq, Prod.mk.injEq] at hq
            rcases hq with ⟨rfl, rfl, rfl⟩
            refine ⟨Nat.lt_succ_self _, List.mem_append_right _ (List.mem_singleton_self _),
              fun p' u' hm => ?_⟩
            rcases List.mem_append.1 hm with hm | hm
            · have := hwfP.2.1 C.nextId p' u' hm; omega
            · simp at hm
          · simp only [Function.update_of_ne hqp] at hq
            obtain ⟨hlt, hinv, hno⟩ := hpend q id p v hq
            refine ⟨Nat.lt_succ_of_lt hlt, List.mem_append_left _ hinv, fun p' u' hm => ?_⟩
            rcases List.mem_append.1 hm with hm | hm
            · exact hno p' u' hm
            · simp at hm
        · intro q₁ q₂ op₁ op₂ hne hq₁ hq₂
          by_cases h1 : q₁ = pid <;> by_cases h2 : q₂ = pid
          · subst h1; subst h2; exact False.elim (hne rfl)
          · subst h1; simp only [Function.update_self, Option.some.injEq] at hq₁; subst hq₁
            simp only [Function.update_of_ne h2] at hq₂
            exact ⟨Nat.ne_of_gt (hpend q₂ _ _ _ hq₂).1, (hfree q₂ op₂ hq₂).symm⟩
          · subst h2; simp only [Function.update_self, Option.some.injEq] at hq₂; subst hq₂
            simp only [Function.update_of_ne h1] at hq₁
            exact ⟨Nat.ne_of_lt (hpend q₁ _ _ _ hq₁).1, hfree q₁ op₁ hq₁⟩
          · simp only [Function.update_of_ne h1] at hq₁; simp only [Function.update_of_ne h2] at hq₂
            exact hdisj q₁ q₂ op₁ op₂ hne hq₁ hq₂
      | waitResp =>
        simp only [hdec, hactKind] at hen ⊢
        rcases hen with ⟨⟨id, port, v, u, hp, rfl⟩, hW'⟩
        simp only [hp] at hW' ⊢
        have hsome : active port = some id := (hact port id).2 ⟨pid, v, hp⟩
        refine ⟨hW', ⟨Function.update active port none, WellFormedEnd.resp hwf hsome, ?_⟩, ?_, ?_⟩
        · intro pt id'
          by_cases hpt : pt = port
          · subst hpt; simp only [Function.update_self]
            constructor
            · intro h; cases h
            · rintro ⟨q, w, hq⟩
              by_cases hqp : q = pid
              · subst hqp; simp at hq
              · simp only [Function.update_of_ne hqp] at hq
                exact False.elim ((hdisj q pid _ _ hqp hq hp).2 rfl)
          · simp only [Function.update_of_ne hpt, hact pt id']
            constructor <;> rintro ⟨q, w, hq⟩
            · have hqp : q ≠ pid := fun heq => by
                subst heq; rw [hp] at hq; injection hq with heq'; exact hpt (congrArg (·.2.1) heq').symm
              exact ⟨q, w, by simpa [Function.update_of_ne hqp] using hq⟩
            · by_cases hqp : q = pid
              · subst hqp; simp at hq
              · exact ⟨q, w, by simpa [Function.update_of_ne hqp] using hq⟩
        · intro q id' p' v' hq
          by_cases hqp : q = pid
          · subst hqp; simp at hq
          · simp only [Function.update_of_ne hqp] at hq
            obtain ⟨hlt, hinv, hno⟩ := hpend q id' p' v' hq
            refine ⟨hlt, List.mem_append_left _ hinv, fun p'' u'' hm => ?_⟩
            rcases List.mem_append.1 hm with hm | hm
            · exact hno p'' u'' hm
            · simp only [List.mem_singleton, ObjEvent.resp.injEq] at hm
              rcases hm with ⟨rfl, rfl, _⟩
              exact (hdisj q pid _ _ hqp hq hp).1 rfl
        · intro q₁ q₂ op₁ op₂ hne hq₁ hq₂
          by_cases h1 : q₁ = pid
          · subst h1; simp at hq₁
          · by_cases h2 : q₂ = pid
            · subst h2; simp at hq₂
            · simp only [Function.update_of_ne h1] at hq₁; simp only [Function.update_of_ne h2] at hq₂
              exact hdisj q₁ q₂ op₁ op₂ hne hq₁ hq₂

/-- A single step by `e.1 ≠ q` never changes `C.procState q`. -/
theorem TwoProcObjProto.step_procState_ne {n : ℕ} {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    (P : TwoProcObjProto n V RegIdx RegVal) (C : TwoProcObjConfig P) (e : Fin 2 × Option V)
    {q : Fin 2} (hne : q ≠ e.1) : (P.step C e).procState q = C.procState q := by
  simp only [TwoProcObjProto.step]
  cases P.decided (C.procState e.1) with
  | some _ => rfl
  | none =>
    cases P.nextAct e.1 (C.procState e.1) with
    | writeReg _ _ | readReg _ | invObj _ _ | decide _ => simp [Function.update_of_ne hne]
    | halted => rfl
    | waitResp =>
      cases C.pending e.1 with
      | none => rfl
      | some _ => cases e.2 <;> simp [Function.update_of_ne hne]

/-- Write-once decision monotonicity across a single step of `TwoProcObjProto`. -/
theorem TwoProcObjProto.step_decided_mono {n : ℕ} {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    (P : TwoProcObjProto n V RegIdx RegVal) (C : TwoProcObjConfig P) (e : Fin 2 × Option V)
    {q : Fin 2} {v : V} (hdec : P.decided (C.procState q) = some v) :
    P.decided ((P.step C e).procState q) = some v := by
  by_cases hqp : q = e.1
  · subst hqp; simp [TwoProcObjProto.step, hdec]
  · rw [P.step_procState_ne C e hqp]; exact hdec

/-- Wait-freedom (`Section 2`): in every infinite admissible execution where process `p` takes
infinitely many steps, `p` eventually decides. -/
def TwoProcObjProto.WaitFree {n : ℕ} {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    (P : TwoProcObjProto n V RegIdx RegVal) (O : PortedSpec n V) (S₀ : SeqExec n V) : Prop :=
  ∀ (inp : Fin 2 → V) (run : ℕ → Fin 2 × Option V) (Cseq : ℕ → TwoProcObjConfig P),
    Cseq 0 = P.initConfig inp →
    (∀ t, P.StepEnabled O S₀ (Cseq t) (run t) ∧ Cseq (t + 1) = P.step (Cseq t) (run t)) →
    ∀ p : Fin 2, (∀ k, ∃ t ≥ k, (run t).1 = p) →
      ∃ t, (P.decided ((Cseq t).procState p)).isSome

/-- Full 2-consensus specification (`Definition 8`) for a `TwoProcObjProto` over `(O, S₀)`. -/
structure TwoProcObjProto.Solves2Consensus {n : ℕ} {V RegIdx RegVal : Type}
    [DecidableEq RegIdx] (P : TwoProcObjProto n V RegIdx RegVal) (O : PortedSpec n V)
    (S₀ : SeqExec n V) : Prop where
  -- Agreement: no two processes decide distinct values.
  agreement : ∀ inp C p q u v, P.ReachableAdm O S₀ inp C →
    P.decided (C.procState p) = some u → P.decided (C.procState q) = some v → u = v
  -- Validity: every decided value equals an input value.
  validity : ∀ inp C p v, P.ReachableAdm O S₀ inp C →
    P.decided (C.procState p) = some v → v = inp 0 ∨ v = inp 1
  -- Wait-freedom: every infinitely active process eventually decides.
  waitFree : P.WaitFree O S₀

/-- Strictly decreasing local rank implies `WaitFree`. -/
theorem stepRank_implies_waitFree {n : ℕ} {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    (P : TwoProcObjProto n V RegIdx RegVal) (O : PortedSpec n V) (S₀ : SeqExec n V)
    (rank : Fin 2 → P.State → ℕ)
    (hdecRank : ∀ inp C p respOpt, P.ReachableAdm O S₀ inp C →
      P.decided (C.procState p) = none → P.StepEnabled O S₀ C (p, respOpt) →
      rank p ((P.step C (p, respOpt)).procState p) < rank p (C.procState p)) :
    P.WaitFree O S₀ := by
  intro inp run Cseq h0 hstep p hinf
  have hReach : ∀ t, P.ReachableAdm O S₀ inp (Cseq t) := fun t => by
    induction t with
    | zero => rw [h0]; exact .init
    | succ t ih => rw [(hstep t).2]; exact .step (run t) ih (hstep t).1
  suffices hgen : ∀ r t, rank p ((Cseq t).procState p) ≤ r →
      ∃ t' ≥ t, (P.decided ((Cseq t').procState p)).isSome from
    let ⟨t', _, hdec⟩ := hgen (rank p ((Cseq 0).procState p)) 0 le_rfl; ⟨t', hdec⟩
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro t hr
    by_cases hd : (P.decided ((Cseq t).procState p)).isSome
    · exact ⟨t, le_rfl, hd⟩
    · have hdNone : P.decided ((Cseq t).procState p) = none := by
        cases h : P.decided ((Cseq t).procState p) <;> simp_all
      obtain ⟨t₁, ht₁ge, hpid⟩ := hinf t
      have hfirst : ∃ m ≥ t, (run m).1 = p ∧ ∀ j, t ≤ j → j < m → (run j).1 ≠ p := by
        classical
        let S : Finset ℕ := (Finset.Icc t t₁).filter (fun m => (run m).1 = p)
        have hne : S.Nonempty := ⟨t₁, Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨ht₁ge, le_rfl⟩, hpid⟩⟩
        let m := S.min' hne
        have hm := Finset.mem_filter.1 (S.min'_mem hne)
        have hmIcc := Finset.mem_Icc.1 hm.1
        exact ⟨m, hmIcc.1, hm.2, fun j hj1 hj2 hjp => Nat.not_lt_of_ge
          (Finset.min'_le S j (Finset.mem_filter.2
            ⟨Finset.mem_Icc.2 ⟨hj1, le_trans (le_of_lt hj2) hmIcc.2⟩, hjp⟩)) hj2⟩
      rcases hfirst with ⟨m, hmge, hmp, hprev⟩
      have hst : (Cseq m).procState p = (Cseq t).procState p := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmge
        have hstay : ∀ l, (∀ j, t ≤ j → j < t + l → (run j).1 ≠ p) →
            (Cseq (t + l)).procState p = (Cseq t).procState p := by
          intro l hl
          induction l with
          | zero => rfl
          | succ l ihl =>
            have hno : (Cseq (t + l + 1)).procState p = (Cseq (t + l)).procState p := by
              rw [(hstep (t + l)).2]
              exact P.step_procState_ne _ _ (hl (t + l) (by omega) (by omega)).symm
            exact hno.trans (ihl (fun j hj1 hj2 => hl j hj1 (by omega)))
        exact hstay k hprev
      have hdrop : rank p ((Cseq (m + 1)).procState p) < rank p ((Cseq m).procState p) := by
        rw [(hstep m).2]
        have he := (hstep m).1
        have hrun : run m = (p, (run m).2) := Prod.ext hmp rfl
        rw [hrun] at he ⊢
        exact hdecRank inp (Cseq m) p (run m).2 (hReach m) (by rw [hst]; exact hdNone) he
      obtain ⟨t', ht'ge, ht'dec⟩ := ih _ (by rw [hst] at hdrop; omega) (m + 1) le_rfl
      exact ⟨t', by omega, ht'dec⟩

/-- Solo reachable execution: only process `p` has taken steps from `initConfig`. -/
inductive TwoProcObjProto.ReachableSolo {n : ℕ} {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    (P : TwoProcObjProto n V RegIdx RegVal) (O : PortedSpec n V) (S₀ : SeqExec n V)
    (inp : Fin 2 → V) (p : Fin 2) : TwoProcObjConfig P → Prop where
  | init : ReachableSolo P O S₀ inp p (P.initConfig inp)
  | step {C : TwoProcObjConfig P} (respOpt : Option V) :
      ReachableSolo P O S₀ inp p C → P.StepEnabled O S₀ C (p, respOpt) →
      ReachableSolo P O S₀ inp p (P.step C (p, respOpt))

/-- In any solo execution of `p`, the non-stepping peer `q ≠ p` has no effect, so `C` is
identical to a solo execution starting on uniform input `fun _ => inp p`. -/
theorem TwoProcObjProto.reachableSolo_eq_uniform {n : ℕ} {V RegIdx RegVal : Type}
    [DecidableEq RegIdx] (P : TwoProcObjProto n V RegIdx RegVal) (O : PortedSpec n V)
    (S₀ : SeqExec n V)
    (inp : Fin 2 → V) (p : Fin 2) {C : TwoProcObjConfig P}
    (hsolo : P.ReachableSolo O S₀ inp p C) :
    ∃ C' : TwoProcObjConfig P, P.ReachableAdm O S₀ (fun _ => inp p) C' ∧
      C'.regs = C.regs ∧ C'.procState p = C.procState p ∧
      C'.pending = C.pending ∧ C'.nextId = C.nextId ∧ C'.hist = C.hist := by
  induction hsolo with
  | init =>
    exact ⟨P.initConfig (fun _ => inp p), .init, rfl, rfl, rfl, rfl, rfl⟩
  | @step C respOpt _ hen ih =>
    rcases ih with ⟨C', hC', hregs, hstate, hpend, hnid, hhist⟩
    have hen' : P.StepEnabled O S₀ C' (p, respOpt) := by
      simp only [TwoProcObjProto.StepEnabled] at hen ⊢
      rw [hstate, hpend]
      cases hdec : P.decided (C.procState p) with
      | some _ => rw [hdec] at hen; exact hen
      | none =>
        rw [hdec] at hen
        cases hact : P.nextAct p (C.procState p) with
        | writeReg _ _ | readReg _ | decide _ | halted => rw [hact] at hen; exact hen
        | invObj _ _ => rw [hact] at hen; exact hen
        | waitResp =>
          rw [hact] at hen
          rcases hen with ⟨hp, hw⟩
          refine ⟨hp, ?_⟩
          simp only [TwoProcObjProto.step, hdec, hact, hstate, hpend, hhist] at hw ⊢
          rcases hp with ⟨id, port, v, u, hpEq, rfl⟩
          simpa [hpEq] using hw
    refine ⟨P.step C' (p, respOpt), .step (p, respOpt) hC' hen', ?_⟩
    cases hdec : P.decided (C.procState p) with
    | some _ =>
      simp [TwoProcObjProto.step, hstate, hregs, hpend, hnid, hhist, hdec]
    | none =>
      cases hact : P.nextAct p (C.procState p) with
      | writeReg _ _ | readReg _ | invObj _ _ | decide _ | halted =>
        simp [TwoProcObjProto.step, hstate, hregs, hpend, hnid, hhist, hdec, hact,
          Function.update_self]
      | waitResp =>
        cases hp : C.pending p <;> cases respOpt <;>
          simp [TwoProcObjProto.step, hstate, hregs, hpend, hnid, hhist, hdec, hact, hp,
            Function.update_self]

/-- Any decision reached by `p` in a solo execution must equal `inp p` when `P` satisfies
validity. -/
theorem TwoProcObjProto.solo_validity {n : ℕ} {V RegIdx RegVal : Type} [DecidableEq RegIdx]
    (P : TwoProcObjProto n V RegIdx RegVal) (O : PortedSpec n V) (S₀ : SeqExec n V)
    (hval : ∀ inp C p v, P.ReachableAdm O S₀ inp C →
      P.decided (C.procState p) = some v → v = inp 0 ∨ v = inp 1)
    {inp : Fin 2 → V} {p : Fin 2} {C : TwoProcObjConfig P}
    (hsolo : P.ReachableSolo O S₀ inp p C) {v : V}
    (hdec : P.decided (C.procState p) = some v) : v = inp p := by
  obtain ⟨C', hC', _, hstate, _, _, _⟩ := P.reachableSolo_eq_uniform O S₀ inp p hsolo
  rcases hval (fun _ => inp p) C' p v hC' (by rw [hstate]; exact hdec) with rfl | rfl <;> rfl

end ConcurrentLinearizability

/-! ## Section 3: Inline Object-Initialization Reduction (Section 6, BGA94) -/

section InitializationReduction

/-- Antisymmetry of `ListBefore` on duplicate-free lists. -/
theorem listBefore_asymm {α : Type} {xs : List α} (hnodup : xs.Nodup) {a b : α}
    (hab : ListBefore xs a b) (hba : ListBefore xs b a) : False := by
  have mem_of : ∀ {ys : List α} {x y : α}, ListBefore ys x y → y ∈ ys := by
    intro ys x y h
    induction ys with
    | nil => exact False.elim h
    | cons z zs ih =>
      rcases h with ⟨_, hy⟩ | h
      · exact List.mem_cons_of_mem z hy
      · exact List.mem_cons_of_mem z (ih h)
  induction xs with
  | nil => exact False.elim hab
  | cons x xs ih =>
    rw [List.nodup_cons] at hnodup
    rcases hab with ⟨rfl, hb⟩ | hab <;> rcases hba with ⟨hxb, ha⟩ | hba
    · exact hnodup.1 (hxb ▸ hb)
    · exact hnodup.1 (mem_of hba)
    · subst hxb; exact hnodup.1 (mem_of hab)
    · exact ih hnodup.2 hab hba

/-- Chronological sequential history of `S` assigned consecutive IDs starting from `base`. -/
def seqHist {n : ℕ} {V : Type} (base : ℕ) : SeqExec n V → List (ObjEvent n V)
  | [] => []
  | (p, v, u) :: rest => .inv base p v :: .resp base p u :: seqHist (base + 1) rest

/-- Chronological linearization steps of `S` assigned consecutive IDs starting from `base`. -/
def seqLinSteps {n : ℕ} {V : Type} (base : ℕ) : SeqExec n V → List (ℕ × Fin n × V × V)
  | [] => []
  | (p, v, u) :: rest => (base, p, v, u) :: seqLinSteps (base + 1) rest

/-- Shift one object event ID by `+ k`. -/
def shiftEvent {n : ℕ} {V : Type} (k : ℕ) : ObjEvent n V → ObjEvent n V
  | .inv id p v => .inv (k + id) p v
  | .resp id p u => .resp (k + id) p u

/-- Shift all object event IDs in a history by `+ k`. -/
def shiftHist {n : ℕ} {V : Type} (k : ℕ) (H : List (ObjEvent n V)) : List (ObjEvent n V) :=
  H.map (shiftEvent k)

/-- Lower bound on all operation IDs appearing in `H`. -/
def HasMinId {n : ℕ} {V : Type} (m : ℕ) (H : List (ObjEvent n V)) : Prop :=
  (∀ id p v, .inv id p v ∈ H → m ≤ id) ∧ (∀ id p u, .resp id p u ∈ H → m ≤ id)

/-- `HasMinId` is antitone in the lower bound. -/
theorem hasMinId_mono {n : ℕ} {V : Type} {m₁ m₂ : ℕ} {H : List (ObjEvent n V)}
    (hle : m₁ ≤ m₂) (h : HasMinId m₂ H) : HasMinId m₁ H :=
  ⟨fun id p v hm => le_trans hle (h.1 id p v hm),
   fun id p u hm => le_trans hle (h.2 id p u hm)⟩

/-- `seqHist base S` satisfies `HasMinId base`. -/
theorem seqHist_hasMinId {n : ℕ} {V : Type} (base : ℕ) (S : SeqExec n V) :
    HasMinId base (seqHist base S) := by
  induction S generalizing base with
  | nil => exact ⟨fun _ _ _ h => by simp [seqHist] at h,
      fun _ _ _ h => by simp [seqHist] at h⟩
  | cons t rest ih =>
    rcases t with ⟨p, v, u⟩
    have ih' := hasMinId_mono (Nat.le_succ base) (ih (base + 1))
    refine ⟨fun id q w hm => ?_, fun id q w hm => ?_⟩
    · rcases List.mem_cons.1 hm with h0 | h1
      · injection h0 with heq; omega
      · rcases List.mem_cons.1 h1 with h2 | h3
        · cases h2
        · exact ih'.1 id q w h3
    · rcases List.mem_cons.1 hm with h0 | h1
      · cases h0
      · rcases List.mem_cons.1 h1 with h2 | h3
        · injection h2 with heq; omega
        · exact ih'.2 id q w h3

/-- `HasMinId` across `H₁ ++ H₂`. -/
theorem hasMinId_append {n : ℕ} {V : Type} {m : ℕ} {H₁ H₂ : List (ObjEvent n V)}
    (h1 : HasMinId m H₁) (h2 : HasMinId m H₂) : HasMinId m (H₁ ++ H₂) :=
  ⟨fun id p v hm => (List.mem_append.1 hm).elim (h1.1 id p v) (h2.1 id p v),
   fun id p u hm => (List.mem_append.1 hm).elim (h1.2 id p u) (h2.2 id p u)⟩

/-- `shiftHist k H` satisfies `HasMinId k`. -/
theorem shiftHist_hasMinId {n : ℕ} {V : Type} (k : ℕ) (H : List (ObjEvent n V)) :
    HasMinId k (shiftHist k H) := by
  refine ⟨fun id p v hm => ?_, fun id p u hm => ?_⟩
  · rcases List.mem_map.1 hm with ⟨e, _, he⟩
    cases e <;> (simp [shiftEvent] at he; try omega)
  · rcases List.mem_map.1 hm with ⟨e, _, he⟩
    cases e <;> (simp [shiftEvent] at he; try omega)

/-- Peeling a sequential prefix `seqHist base S` off a Footnote-2 linearization witness. -/
theorem peelSeqHist {n : ℕ} {V : Type} {O : PortedSpec n V} :
    ∀ (S : SeqExec n V) (base : ℕ) (pref : SeqExec n V) (H_tail : List (ObjEvent n V)),
      validSeq O (pref ++ S) →
      HasMinId (base + S.length) H_tail →
      Footnote2LinWitness O pref (seqHist base S ++ H_tail) →
      Nonempty (Footnote2LinWitness O (pref ++ S) H_tail)
  | [], base, pref, H_tail, _, _, W => ⟨by simpa [seqHist] using W⟩
  | (p, v, u) :: rest, base, pref, H_tail, hval, hmin, W => by
    let H_rest := seqHist (base + 1) rest ++ H_tail
    have hminRest : HasMinId (base + 1) H_rest :=
      hasMinId_append (seqHist_hasMinId (base + 1) rest)
        (hasMinId_mono (by simp only [List.length_cons]; omega) hmin)
    have hH : seqHist base ((p, v, u) :: rest) ++ H_tail =
        .inv base p v :: .resp base p u :: H_rest := rfl
    have hrespMem : .resp base p u ∈ seqHist base ((p, v, u) :: rest) ++ H_tail := by
      rw [hH]; exact List.mem_cons_of_mem _ List.mem_cons_self
    obtain ⟨v₀, hv₀⟩ := W.resp_mem base p u hrespMem
    cases hlin : W.linSteps with
    | nil => rw [hlin] at hv₀; simp at hv₀
    | cons hd tl =>
      have hhd_mem : hd ∈ W.linSteps := hlin ▸ List.mem_cons_self
      have hhd_inv := W.inv_mem hd hhd_mem
      rw [hH] at hhd_inv
      have hhd_ge : base ≤ hd.1 := by
        rcases List.mem_cons.1 hhd_inv with h0 | h1
        · injection h0 with heq; omega
        · rcases List.mem_cons.1 h1 with h2 | h3
          · cases h2
          · exact Nat.le_of_succ_le (hminRest.1 hd.1 hd.2.1 hd.2.2.1 h3)
      have hhd_id : hd.1 = base := by
        by_contra hne
        have hhd_in_rest : .inv hd.1 hd.2.1 hd.2.2.1 ∈ H_rest := by
          rcases List.mem_cons.1 hhd_inv with h0 | h1
          · injection h0 with heq; exact False.elim (hne heq)
          · rcases List.mem_cons.1 h1 with h2 | h3
            · cases h2
            · exact h3
        have hprec : Precedes (seqHist base ((p, v, u) :: rest) ++ H_tail) base hd.1 := by
          rw [hH]; simp only [Precedes]; exact Or.inl ⟨trivial, hd.2.1, hd.2.2.1, hhd_in_rest⟩
        have hbm_tl : (base, p, v₀, u) ∈ tl := by
          rw [hlin] at hv₀
          rcases List.mem_cons.1 hv₀ with heq | hmem
          · exact False.elim (hne (congrArg Prod.fst heq).symm)
          · exact hmem
        have hbef1 : ListBefore (W.linSteps.map Prod.fst) hd.1 base := by
          rw [hlin, List.map_cons]; exact Or.inl ⟨rfl, List.mem_map_of_mem hbm_tl⟩
        have hbef2 : ListBefore (W.linSteps.map Prod.fst) base hd.1 :=
          W.real_time (base, p, v₀, u) hv₀ hd hhd_mem hprec
        exact listBefore_asymm W.nodup_ids hbef2 hbef1
      have hhd_pv : hd.2.1 = p ∧ hd.2.2.1 = v := by
        rcases List.mem_cons.1 hhd_inv with h0 | h1
        · injection h0 with _ hp hv; exact ⟨hp, hv⟩
        · rcases List.mem_cons.1 h1 with h2 | h3
          · cases h2
          · have := hminRest.1 hd.1 hd.2.1 hd.2.2.1 h3; omega
      have hhd_u : hd.2.2.2 = u := by
        have hv1 : validSeq O (pref ++ [(p, v, hd.2.2.2)]) := by
          have hsq := W.seq_valid
          rw [hlin, List.map_cons] at hsq
          have hsq' : validSeq O ((pref ++ [(p, v, hd.2.2.2)]) ++ tl.map Prod.snd) := by
            have heqStep : hd.2 = (p, v, hd.2.2.2) := by
              rcases hd with ⟨_, _, _, _⟩; exact Prod.ext hhd_pv.1 (Prod.ext hhd_pv.2 rfl)
            rw [← heqStep]; simpa [List.append_assoc] using hsq
          exact validSeq_prefix O hsq'
        have hv2 : validSeq O (pref ++ [(p, v, u)]) :=
          validSeq_prefix O (by simpa [List.append_assoc] using hval)
        exact seq_deterministic O hv1 hv2
      have hhd_eq : hd = (base, p, v, u) := by
        rcases hd with ⟨i, pt, pr, ur⟩
        simp only at hhd_id hhd_pv hhd_u
        subst hhd_id; subst hhd_u; rcases hhd_pv with ⟨rfl, rfl⟩; rfl
      have hnodup_tl : (tl.map Prod.fst).Nodup := by
        have hnd := W.nodup_ids; rw [hlin, List.map_cons, List.nodup_cons] at hnd; exact hnd.2
      have hbase_notin_tl : ∀ e ∈ tl, e.1 ≠ base := fun e he heq => by
        have hnd := W.nodup_ids; rw [hlin, List.map_cons, List.nodup_cons, hhd_id] at hnd
        exact hnd.1 (heq ▸ List.mem_map_of_mem he)
      let W_rest : Footnote2LinWitness O (pref ++ [(p, v, u)]) H_rest := {
        linSteps := tl
        nodup_ids := hnodup_tl
        inv_mem := fun e he => by
          have hmem := W.inv_mem e (hlin ▸ List.mem_cons_of_mem hd he)
          rw [hH] at hmem
          rcases List.mem_cons.1 hmem with h0 | h1
          · injection h0 with heq; exact False.elim (hbase_notin_tl e he heq)
          · rcases List.mem_cons.1 h1 with h2 | h3
            · cases h2
            · exact h3
        resp_mem := fun id q w hm => by
          have hne : id ≠ base := by have := hminRest.2 id q w hm; omega
          have hmem : .resp id q w ∈ seqHist base ((p, v, u) :: rest) ++ H_tail := by
            rw [hH]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
          obtain ⟨v', hv'⟩ := W.resp_mem id q w hmem
          rw [hlin] at hv'
          rcases List.mem_cons.1 hv' with heq | hmemtl
          · exact False.elim (hne ((congrArg Prod.fst heq).trans hhd_id))
          · exact ⟨v', hmemtl⟩
        seq_valid := by
          have hsq := W.seq_valid; rw [hlin, List.map_cons, hhd_eq] at hsq
          simpa [List.append_assoc] using hsq
        real_time := fun e₁ he₁ e₂ he₂ hprec => by
          have hprec' : Precedes (seqHist base ((p, v, u) :: rest) ++ H_tail) e₁.1 e₂.1 := by
            rw [hH]; simp only [Precedes]; exact Or.inr hprec
          have hbef := W.real_time e₁ (hlin ▸ List.mem_cons_of_mem hd he₁)
            e₂ (hlin ▸ List.mem_cons_of_mem hd he₂) hprec'
          rw [hlin, List.map_cons] at hbef
          rcases hbef with ⟨hhd, _⟩ | hbef'
          · exact False.elim (hbase_notin_tl e₁ he₁ (hhd_id ▸ hhd.symm))
          · exact hbef'
      }
      have hvalRest : validSeq O ((pref ++ [(p, v, u)]) ++ rest) := by
        simpa [List.append_assoc] using hval
      have hminRest' : HasMinId (base + 1 + rest.length) H_tail := by
        simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length] using hmin
      simpa [List.append_assoc] using peelSeqHist rest (base + 1) (pref ++ [(p, v, u)]) H_tail
        hvalRest hminRest' W_rest

/-- Helper: unshift `Precedes` across `shiftHist k`. -/
theorem precedes_shiftHist {n : ℕ} {V : Type} {k : ℕ} {H : List (ObjEvent n V)} {a b : ℕ}
    (h : Precedes H a b) : Precedes (shiftHist k H) (k + a) (k + b) := by
  induction H with
  | nil => exact False.elim h
  | cons e rest ih =>
    cases e with
    | inv _ _ _ => exact ih h
    | resp id p u =>
      rcases h with ⟨rfl, q, v, hm⟩ | h
      · exact Or.inl ⟨rfl, q, v, List.mem_map_of_mem hm⟩
      · exact Or.inr (ih h)

/-- Helper: unshift `ListBefore` across `map (· - k)`. -/
theorem listBefore_map_sub {k : ℕ} {xs : List ℕ} (hge : ∀ x ∈ xs, k ≤ x) {a b : ℕ}
    (h : ListBefore xs a b) : ListBefore (xs.map (· - k)) (a - k) (b - k) := by
  induction xs with
  | nil => exact False.elim h
  | cons x xs ih =>
    rcases h with ⟨rfl, hmem⟩ | h
    · exact Or.inl ⟨rfl, List.mem_map_of_mem hmem⟩
    · exact Or.inr (ih (fun y hy => hge y (List.mem_cons_of_mem x hy)) h)

/-- Unshifting a Footnote-2 linearization witness across `shiftHist k H'`. -/
theorem unshiftLinWitness {n : ℕ} {V : Type} {O : PortedSpec n V} {S₀ : SeqExec n V}
    {k : ℕ} {H' : List (ObjEvent n V)}
    (W : Footnote2LinWitness O S₀ (shiftHist k H')) :
    Nonempty (Footnote2LinWitness O S₀ H') := by
  have hge : ∀ e ∈ W.linSteps, k ≤ e.1 := fun e he => by
    obtain ⟨ev, _, hev⟩ := List.mem_map.1 (W.inv_mem e he)
    cases ev <;> (simp [shiftEvent] at hev; try omega)
  have hndSub : ∀ (l : List (ℕ × Fin n × V × V)),
      (l.map Prod.fst).Nodup → (∀ e ∈ l, k ≤ e.1) →
      ((l.map Prod.fst).map (· - k)).Nodup := by
    intro l hnd hlge
    induction l with
    | nil => simp
    | cons e rest ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd ⊢
      refine ⟨fun hm => ?_, ih hnd.2 (fun x hx => hlge x (List.mem_cons_of_mem e hx))⟩
      rcases List.mem_map.1 hm with ⟨y, hy, hyEq⟩
      rcases List.mem_map.1 hy with ⟨e', he', rfl⟩
      have he1 := hlge e List.mem_cons_self
      have he2 := hlge e' (List.mem_cons_of_mem e he')
      exact hnd.1 ((show e'.1 = e.1 by omega) ▸ List.mem_map_of_mem he')
  refine ⟨{
    linSteps := W.linSteps.map (fun e => (e.1 - k, e.2))
    nodup_ids := by
      have hmap : (W.linSteps.map (fun e => (e.1 - k, e.2))).map Prod.fst =
          (W.linSteps.map Prod.fst).map (· - k) := by simp [List.map_map]
      rw [hmap]; exact hndSub W.linSteps W.nodup_ids hge
    inv_mem := fun e he => by
      rcases List.mem_map.1 he with ⟨e₀, he₀, rfl⟩
      obtain ⟨ev, hevM, hevEq⟩ := List.mem_map.1 (W.inv_mem e₀ he₀)
      cases ev with
      | inv id p v =>
        simp only [shiftEvent, ObjEvent.inv.injEq] at hevEq
        rcases hevEq with ⟨hid, rfl, rfl⟩
        simpa [show e₀.1 - k = id by omega] using hevM
      | resp _ _ _ => simp [shiftEvent] at hevEq
    resp_mem := fun id p u hm => by
      obtain ⟨v, hv⟩ := W.resp_mem (k + id) p u (List.mem_map_of_mem hm)
      exact ⟨v, List.mem_map.2 ⟨(k + id, p, v, u), hv, by simp⟩⟩
    seq_valid := by
      have : (W.linSteps.map (fun e => (e.1 - k, e.2))).map Prod.snd =
          W.linSteps.map Prod.snd := by simp [List.map_map]
      rw [this]; exact W.seq_valid
    real_time := fun e₁ he₁ e₂ he₂ hprec => by
      rcases List.mem_map.1 he₁ with ⟨a, ha, rfl⟩
      rcases List.mem_map.1 he₂ with ⟨b, hb, rfl⟩
      have hprec' := precedes_shiftHist (k := k) hprec
      have haGe := hge a ha; have hbGe := hge b hb
      rw [show k + (a.1 - k) = a.1 by omega, show k + (b.1 - k) = b.1 by omega] at hprec'
      have hmap : (W.linSteps.map (fun e => (e.1 - k, e.2))).map Prod.fst =
          (W.linSteps.map Prod.fst).map (· - k) := by simp [List.map_map]
      rw [hmap]
      exact listBefore_map_sub (fun x hx => by
        rcases List.mem_map.1 hx with ⟨e, he, rfl⟩; exact hge e he)
        (W.real_time a ha b hb hprec')
  }⟩

/-- Combined structural properties of `seqLinSteps` and `seqHist`. -/
theorem seqLinSteps_props {n : ℕ} {V : Type} (base : ℕ) (S : SeqExec n V) :
    ((seqLinSteps base S).map Prod.fst).Nodup ∧
    (seqLinSteps base S).map Prod.snd = S ∧
    (∀ e ∈ seqLinSteps base S, base ≤ e.1 ∧ e.1 < base + S.length ∧
      .inv e.1 e.2.1 e.2.2.1 ∈ seqHist base S) ∧
    (∀ id p u, .resp id p u ∈ seqHist base S → ∃ v, (id, p, v, u) ∈ seqLinSteps base S) ∧
    (∀ e₁ ∈ seqLinSteps base S, ∀ e₂ ∈ seqLinSteps base S,
      e₁.1 < e₂.1 → ListBefore ((seqLinSteps base S).map Prod.fst) e₁.1 e₂.1) := by
  induction S generalizing base with
  | nil => simp [seqLinSteps, seqHist]
  | cons t rest ih =>
    rcases t with ⟨p, v, u⟩
    obtain ⟨hnd, hmap, hbd, hresp, hord⟩ := ih (base + 1)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp only [seqLinSteps, List.map_cons, List.nodup_cons]
      refine ⟨fun hm => ?_, hnd⟩
      rcases List.mem_map.1 hm with ⟨e, he, heq⟩
      have := (hbd e he).1; omega
    · simp [seqLinSteps, hmap]
    · intro e he
      rcases List.mem_cons.1 he with rfl | he
      · exact ⟨le_rfl, by simp, List.mem_cons_self⟩
      · obtain ⟨h1, h2, h3⟩ := hbd e he
        exact ⟨by omega, by simp; omega, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h3)⟩
    · intro id q w hm
      rcases List.mem_cons.1 hm with h0 | h1
      · cases h0
      · rcases List.mem_cons.1 h1 with h2 | h3
        · injection h2 with hid hp hu; subst hid; subst hp; subst hu
          exact ⟨v, List.mem_cons_self⟩
        · obtain ⟨v', hv'⟩ := hresp id q w h3
          exact ⟨v', List.mem_cons_of_mem _ hv'⟩
    · intro e₁ he₁ e₂ he₂ hlt
      rcases List.mem_cons.1 he₁ with rfl | he₁ <;>
        rcases List.mem_cons.1 he₂ with rfl | he₂
      · omega
      · exact Or.inl ⟨rfl, List.mem_map_of_mem he₂⟩
      · have := (hbd e₁ he₁).1; omega
      · exact Or.inr (hord e₁ he₁ e₂ he₂ hlt)

/-- `ListBefore` preserved when prepending a prefix list. -/
theorem listBefore_append_left {α : Type} {l₁ l₂ : List α} {a b : α}
    (h : ListBefore l₂ a b) : ListBefore (l₁ ++ l₂) a b := by
  induction l₁ with
  | nil => exact h
  | cons _ _ ih => exact Or.inr ih

/-- Elements in `l₁` precede elements in `l₂` inside `l₁ ++ l₂`. -/
theorem listBefore_append_cross {α : Type} {l₁ l₂ : List α} {a b : α}
    (ha : a ∈ l₁) (hb : b ∈ l₂) : ListBefore (l₁ ++ l₂) a b := by
  induction l₁ with
  | nil => simp at ha
  | cons x xs ih =>
    rcases List.mem_cons.1 ha with rfl | ha'
    · exact Or.inl ⟨rfl, List.mem_append_right xs hb⟩
    · exact Or.inr (ih ha')

/-- `ListBefore` is preserved under mapping. -/
theorem listBefore_map {α β : Type} (f : α → β) {l : List α} {a b : α}
    (h : ListBefore l a b) : ListBefore (l.map f) (f a) (f b) := by
  induction l with
  | nil => exact False.elim h
  | cons x xs ih =>
    rcases h with ⟨rfl, hb⟩ | h
    · exact Or.inl ⟨rfl, List.mem_map_of_mem hb⟩
    · exact Or.inr (ih h)

/-- Decompose `Precedes` across `seqHist base S ++ H'` when `H'` has `HasMinId (base + S.length)`. -/
theorem precedes_seqHist_append {n : ℕ} {V : Type} :
    ∀ (base : ℕ) (S : SeqExec n V) (H' : List (ObjEvent n V)) (a b : ℕ),
      HasMinId (base + S.length) H' →
      Precedes (seqHist base S ++ H') a b →
      (b < base + S.length → a < b) ∧ (base + S.length ≤ a → Precedes H' a b)
  | base, [], H', a, b, hmin, hp => by
    simp only [seqHist, List.nil_append, List.length_nil, Nat.add_zero] at hp ⊢
    refine ⟨fun hlt => ?_, fun _ => hp⟩
    exfalso
    have : False := by
      induction H' with
      | nil => exact False.elim hp
      | cons ev rest ih =>
        have hmin' : HasMinId base rest :=
          ⟨fun i p v hm => hmin.1 i p v (List.mem_cons_of_mem ev hm),
           fun i p u hm => hmin.2 i p u (List.mem_cons_of_mem ev hm)⟩
        cases ev with
        | inv _ _ _ => exact ih hmin' hp
        | resp id p u =>
          rcases hp with ⟨rfl, q, w, hmw⟩ | hp'
          · have := hmin'.1 b q w hmw; omega
          · exact ih hmin' hp'
    exact this
  | base, (p, v, u) :: rest, H', a, b, hmin, hp => by
    have hminRest : HasMinId ((base + 1) + rest.length) H' := by
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 rest.length] using hmin
    have hminAll : HasMinId (base + 1) (seqHist (base + 1) rest ++ H') :=
      hasMinId_append (seqHist_hasMinId (base + 1) rest) (hasMinId_mono (by omega) hminRest)
    simp only [seqHist, List.cons_append, Precedes] at hp
    rcases hp with ⟨rfl, q, w, hmw⟩ | hp'
    · have hlt : base + 1 ≤ b := hminAll.1 b q w hmw
      exact ⟨fun _ => by omega, fun hge => by simp only [List.length_cons] at hge; omega⟩
    · obtain ⟨ih1, ih2⟩ := precedes_seqHist_append (base + 1) rest H' a b hminRest hp'
      simp only [List.length_cons] at ih1 ih2 ⊢
      exact ⟨fun hlt => ih1 (by omega), fun hge => ih2 (by omega)⟩

/-- Shifting a Footnote-2 linearization witness up after `seqHist 0 S₀`. -/
theorem shiftLinWitness_up {n : ℕ} {V : Type} {O : PortedSpec n V} {S₀ : SeqExec n V}
    {H' : List (ObjEvent n V)} (W : Footnote2LinWitness O S₀ H') :
    Nonempty (Footnote2LinWitness O [] (seqHist 0 S₀ ++ shiftHist S₀.length H')) := by
  let k := S₀.length
  obtain ⟨hndS, hmapS, hbdS, hrespS, hordS⟩ := seqLinSteps_props 0 S₀
  let shifted := W.linSteps.map (fun e => (k + e.1, e.2))
  have hshMap : shifted.map Prod.fst = (W.linSteps.map Prod.fst).map (k + ·) := by
    simp [shifted, List.map_map]
  refine ⟨{
    linSteps := seqLinSteps 0 S₀ ++ shifted
    nodup_ids := by
      rw [List.map_append, List.nodup_append]
      refine ⟨hndS, ?_, fun a ha b hb heq => ?_⟩
      · rw [hshMap]
        have hnd := W.nodup_ids
        generalize W.linSteps.map Prod.fst = xs at hnd ⊢
        induction xs with
        | nil => simp
        | cons x rest ih =>
          simp only [List.map_cons, List.nodup_cons] at hnd ⊢
          refine ⟨fun hm => ?_, ih hnd.2⟩
          rcases List.mem_map.1 hm with ⟨y, hy, hyEq⟩
          exact hnd.1 ((show y = x by omega) ▸ hy)
      · rcases List.mem_map.1 ha with ⟨ea, hea, rfl⟩
        rw [hshMap] at hb
        rcases List.mem_map.1 hb with ⟨eb, _, rfl⟩
        have := (hbdS ea hea).2.1
        omega
    inv_mem := fun e he => by
      rcases List.mem_append.1 he with he | he
      · exact List.mem_append_left _ (hbdS e he).2.2
      · rcases List.mem_map.1 he with ⟨e₀, he₀, rfl⟩
        exact List.mem_append_right _ (List.mem_map_of_mem (W.inv_mem e₀ he₀))
    resp_mem := fun id p u hm => by
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨v, hv⟩ := hrespS id p u hm
        exact ⟨v, List.mem_append_left _ hv⟩
      · rcases List.mem_map.1 hm with ⟨ev, hev, hevEq⟩
        cases ev with
        | inv _ _ _ => simp [shiftEvent] at hevEq
        | resp bid bp bu =>
          simp only [shiftEvent, ObjEvent.resp.injEq] at hevEq
          rcases hevEq with ⟨rfl, rfl, rfl⟩
          obtain ⟨v, hv⟩ := W.resp_mem bid bp bu hev
          exact ⟨v, List.mem_append_right _ (List.mem_map.2 ⟨(bid, bp, v, bu), hv, rfl⟩)⟩
    seq_valid := by
      have h1 : (seqLinSteps 0 S₀ ++ shifted).map Prod.snd = S₀ ++ W.linSteps.map Prod.snd := by
        simp [shifted, List.map_append, List.map_map, hmapS]
      simpa [h1] using W.seq_valid
    real_time := fun e₁ he₁ e₂ he₂ hprec => by
      have hmin : HasMinId (0 + S₀.length) (shiftHist k H') := by
        simpa [k] using shiftHist_hasMinId k H'
      obtain ⟨hp1, hp2⟩ := precedes_seqHist_append 0 S₀ (shiftHist k H') e₁.1 e₂.1 hmin hprec
      rw [List.map_append]
      rcases List.mem_append.1 he₁ with he₁ | he₁ <;>
        rcases List.mem_append.1 he₂ with he₂ | he₂
      · exact listBefore_append_right (hordS e₁ he₁ e₂ he₂ (hp1 (hbdS e₂ he₂).2.1))
      · exact listBefore_append_cross (List.mem_map_of_mem he₁) (List.mem_map_of_mem he₂)
      · rcases List.mem_map.1 he₁ with ⟨a, _, rfl⟩
        have hlt := (hbdS e₂ he₂).2.1
        have := hp1 (by omega)
        omega
      · rcases List.mem_map.1 he₁ with ⟨a, ha, rfl⟩
        rcases List.mem_map.1 he₂ with ⟨b, hb, rfl⟩
        have hpShift : Precedes (shiftHist k H') (k + a.1) (k + b.1) := hp2 (by simp [k])
        have hprecH : Precedes H' a.1 b.1 := by
          generalize H' = H₀ at hpShift ⊢
          induction H₀ with
          | nil => simp [shiftHist, Precedes] at hpShift
          | cons ev rest ih =>
            cases ev with
            | inv _ _ _ => exact ih hpShift
            | resp id p u =>
              rcases hpShift with ⟨hid, q, w, hm⟩ | hpS
              · rcases List.mem_map.1 hm with ⟨ev', hev', hevEq⟩
                cases ev' with
                | inv bid bq bw =>
                  simp only [shiftEvent, ObjEvent.inv.injEq] at hevEq
                  have : id = a.1 := by omega
                  have : b.1 = bid := by omega
                  subst_vars
                  exact Or.inl ⟨rfl, bq, bw, hev'⟩
                | resp _ _ _ => simp [shiftEvent] at hevEq
              · exact Or.inr (ih hpS)
        refine listBefore_append_left ?_
        rw [hshMap]
        exact listBefore_map (k + ·) (W.real_time a ha b hb hprecH)
  }⟩

/-- Every solo reachable execution of `P` is an admissible reachable execution of `P`. -/
theorem TwoProcObjProto.reachableSolo_reachableAdm {n : ℕ} {V RegIdx RegVal : Type}
    [DecidableEq RegIdx] (P : TwoProcObjProto n V RegIdx RegVal) (O : PortedSpec n V)
    (S₀ : SeqExec n V) (inp : Fin 2 → V) (p : Fin 2) {C : TwoProcObjConfig P}
    (h : P.ReachableSolo O S₀ inp p C) : P.ReachableAdm O S₀ inp C := by
  induction h with
  | init => exact .init
  | step respOpt _ hen ih => exact .step (p, respOpt) ih hen

end InitializationReduction

end PNP.PiovezanHT19DLSAModelCore
