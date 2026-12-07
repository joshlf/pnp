/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Linarith

/-!
# Hopcroft (`1971`) Partition-Refinement Core (`Hop71PartitionRefinementCore`)

This module establishes the finite deterministic automaton, reachability-trimming, Nerode
behavioral equivalence, finite partition-refinement, and Myhill–Nerode coarsest-stable-partition
foundations underlying John Hopcroft, *An `n log n` Algorithm for Minimizing States in a Finite
Automaton*, in *Theory of Machines and Computations* (Z. Kohavi & A. Paz, eds.), Academic Press,
pp. 189–196 (1971), `doi:10.1016/b978-0-12-417750-5.50022-1`.

## Main Components

1. **Concrete Finite Deterministic Automata (`HopDFA`):**
   - `HopDFA Q Σ` packages a start state, total transition function `step : Q → Σ → Q`, and
     Boolean acceptance predicate `accept : Q → Bool`, together with homomorphisms (`DFAHom`) and
     isomorphisms (`DFAIso`).
2. **Computable Reachability Trimming (`reachableStates`, `HopDFA.trim`):**
   - Computes the exact finite set of reachable states via `|Q|` iterations of one-step closure
     and proves `q ∈ A.reachableStates ↔ A.Reachable q` via a finite pigeonhole fixed-point
     argument, yielding the language-preserving trim subautomaton `A.trim`.
3. **Finite Partitions & Stability (`FinPartition`, `Refines`, `StableWrt`, `IsStable`):**
   - Represents finite partitions of `Q` as pairwise-disjoint coverings of nonempty `Finset Q`
     blocks, with a computable block lookup `FinPartition.blockOf` and refinement partial order
     `Refines`.
   - Proves `IsStable P A` (every block `Y ∈ P` satisfies `Y ⊆ δ_a⁻¹(B)` or `Y ∩ δ_a⁻¹(B) = ∅`
     for all `B ∈ P` and `a : Σ`) iff `P.Equiv` is a right congruence.
4. **Myhill–Nerode Coarsest-Stable-Partition & Unique Minimal DFA:**
   - Proves `nerodePartition A` is the unique coarsest stable partition refining
     `acceptPartition A` (`myhill_nerode_coarsest_stable_partition`).
   - Builds the computable quotient automaton `quotientDFA` and proves that `minimalDFA A`
     preserves `A.lang`, achieves minimum state count across all finite DFAs accepting `A.lang`,
     and is unique up to `DFAIso` (`minimal_dfa_existence_and_uniqueness`).
-/

namespace PNP.Hop71PartitionRefinementCore

section Automata

variable {Q Q₁ Q₂ Q₃ α : Type*}

/-- A concrete deterministic finite automaton over state space `Q` and input alphabet `Σ`. -/
structure HopDFA (Q α : Type*) where
  -- Initial state of the automaton.
  start : Q
  -- Deterministic transition function `δ : Q × Σ → Q`.
  step : Q → α → Q
  -- Decidable acceptance predicate on states.
  accept : Q → Bool

/-- Evaluates a `HopDFA` starting from state `q` over an input word `w`. -/
def HopDFA.evalFrom (A : HopDFA Q α) : Q → List α → Q
  | q, [] => q
  | q, a :: w => A.evalFrom (A.step q a) w

/-- Evaluates a `HopDFA` starting from its initial state `A.start`. -/
def HopDFA.eval (A : HopDFA Q α) (w : List α) : Q :=
  A.evalFrom A.start w

/-- State `q` accepts word `w` when evaluating `w` from `q` lands in an accepting state. -/
def HopDFA.acceptsFrom (A : HopDFA Q α) (q : Q) (w : List α) : Prop :=
  A.accept (A.evalFrom q w) = true

/-- Automaton `A` accepts word `w` when `A.start` accepts `w`. -/
def HopDFA.accepts (A : HopDFA Q α) (w : List α) : Prop :=
  A.acceptsFrom A.start w

/-- The language recognized by `A`, as a set of words `List Σ`. -/
def HopDFA.lang (A : HopDFA Q α) : Set (List α) :=
  {w | A.accepts w}

/-- Evaluating the empty word from `q` stays at `q`. -/
@[simp] theorem HopDFA.evalFrom_nil (A : HopDFA Q α) (q : Q) :
    A.evalFrom q [] = q := rfl

/-- Evaluating `a :: w` from `q` steps by `a` then evaluates `w`. -/
@[simp] theorem HopDFA.evalFrom_cons (A : HopDFA Q α) (q : Q) (a : α) (w : List α) :
    A.evalFrom q (a :: w) = A.evalFrom (A.step q a) w := rfl

/-- Evaluating a concatenated word `u ++ v` composes `evalFrom`. -/
theorem HopDFA.evalFrom_append (A : HopDFA Q α) (q : Q) (u v : List α) :
    A.evalFrom q (u ++ v) = A.evalFrom (A.evalFrom q u) v := by
  induction u generalizing q with
  | nil => rfl
  | cons a u ih => exact ih (A.step q a)

/-- Evaluating the empty word from `A.start` yields `A.start`. -/
@[simp] theorem HopDFA.eval_nil (A : HopDFA Q α) :
    A.eval [] = A.start := rfl

/-- Evaluating `u ++ v` from `A.start` continues with `v` from `A.eval u`. -/
theorem HopDFA.eval_append (A : HopDFA Q α) (u v : List α) :
    A.eval (u ++ v) = A.evalFrom (A.eval u) v :=
  A.evalFrom_append A.start u v

/-- Evaluating a single-letter word `[a]` equals one transition step. -/
@[simp] theorem HopDFA.evalFrom_singleton (A : HopDFA Q α) (q : Q) (a : α) :
    A.evalFrom q [a] = A.step q a := rfl

/-- State `q` accepts `[]` iff `A.accept q = true`. -/
@[simp] theorem HopDFA.acceptsFrom_nil (A : HopDFA Q α) (q : Q) :
    A.acceptsFrom q [] ↔ A.accept q = true := Iff.rfl

/-- State `q` accepts `a :: w` iff `A.step q a` accepts `w`. -/
@[simp] theorem HopDFA.acceptsFrom_cons (A : HopDFA Q α) (q : Q) (a : α) (w : List α) :
    A.acceptsFrom q (a :: w) ↔ A.acceptsFrom (A.step q a) w := Iff.rfl

/-- State `q` accepts `u ++ v` iff `A.evalFrom q u` accepts `v`. -/
theorem HopDFA.acceptsFrom_append (A : HopDFA Q α) (q : Q) (u v : List α) :
    A.acceptsFrom q (u ++ v) ↔ A.acceptsFrom (A.evalFrom q u) v := by
  unfold HopDFA.acceptsFrom
  rw [A.evalFrom_append]

/-- Automaton acceptance is `acceptsFrom` at `A.start`. -/
theorem HopDFA.accepts_iff_acceptsFrom (A : HopDFA Q α) (w : List α) :
    A.accepts w ↔ A.acceptsFrom A.start w := Iff.rfl

/-- Membership in `A.lang` is equivalent to `A.accepts`. -/
@[simp] theorem HopDFA.mem_lang_iff (A : HopDFA Q α) (w : List α) :
    w ∈ A.lang ↔ A.accepts w := Iff.rfl

instance HopDFA.decidableAcceptsFrom (A : HopDFA Q α) (q : Q) (w : List α) :
    Decidable (A.acceptsFrom q w) :=
  inferInstanceAs (Decidable (A.accept (A.evalFrom q w) = true))

instance HopDFA.decidableAccepts (A : HopDFA Q α) (w : List α) :
    Decidable (A.accepts w) :=
  A.decidableAcceptsFrom A.start w

/-- A structure-preserving homomorphism between two `HopDFA`s over the same alphabet `Σ`. -/
structure DFAHom (A : HopDFA Q₁ α) (B : HopDFA Q₂ α) where
  -- Underlying state map.
  toFun : Q₁ → Q₂
  -- Preservation of the initial state.
  map_start : toFun A.start = B.start
  -- Equivariance with respect to the transition function.
  map_step : ∀ (q : Q₁) (a : α), toFun (A.step q a) = B.step (toFun q) a
  -- Preservation of state acceptance.
  map_accept : ∀ q : Q₁, B.accept (toFun q) = A.accept q

/-- Homomorphisms commute with multi-step evaluation `evalFrom`. -/
theorem DFAHom.map_evalFrom {A : HopDFA Q₁ α} {B : HopDFA Q₂ α} (f : DFAHom A B)
    (q : Q₁) (w : List α) :
    f.toFun (A.evalFrom q w) = B.evalFrom (f.toFun q) w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih =>
      simp only [HopDFA.evalFrom_cons, ih, f.map_step]

/-- Homomorphisms commute with `eval` from the start state. -/
theorem DFAHom.map_eval {A : HopDFA Q₁ α} {B : HopDFA Q₂ α} (f : DFAHom A B) (w : List α) :
    f.toFun (A.eval w) = B.eval w := by
  unfold HopDFA.eval
  rw [f.map_evalFrom, f.map_start]

/-- Homomorphisms preserve state-level acceptance `acceptsFrom`. -/
theorem DFAHom.acceptsFrom_iff {A : HopDFA Q₁ α} {B : HopDFA Q₂ α} (f : DFAHom A B)
    (q : Q₁) (w : List α) :
    B.acceptsFrom (f.toFun q) w ↔ A.acceptsFrom q w := by
  unfold HopDFA.acceptsFrom
  rw [← f.map_evalFrom, f.map_accept]

/-- Homomorphisms preserve automaton-level acceptance `accepts`. -/
theorem DFAHom.accepts_iff {A : HopDFA Q₁ α} {B : HopDFA Q₂ α} (f : DFAHom A B) (w : List α) :
    B.accepts w ↔ A.accepts w := by
  unfold HopDFA.accepts
  rw [← f.map_start]
  exact f.acceptsFrom_iff A.start w

/-- Any DFA homomorphism forces exact equality of recognized languages. -/
theorem DFAHom.lang_eq {A : HopDFA Q₁ α} {B : HopDFA Q₂ α} (f : DFAHom A B) :
    B.lang = A.lang := by
  ext w
  exact f.accepts_iff w

/-- An isomorphism between two `HopDFA`s over the same alphabet `Σ`. -/
structure DFAIso (A : HopDFA Q₁ α) (B : HopDFA Q₂ α) where
  -- Bijection between state spaces.
  toEquiv : Q₁ ≃ Q₂
  -- Preservation of the initial state.
  map_start : toEquiv A.start = B.start
  -- Equivariance with respect to the transition function.
  map_step : ∀ (q : Q₁) (a : α), toEquiv (A.step q a) = B.step (toEquiv q) a
  -- Preservation of state acceptance.
  map_accept : ∀ q : Q₁, B.accept (toEquiv q) = A.accept q

/-- Forgets bijectivity of a `DFAIso` to obtain a `DFAHom`. -/
def DFAIso.toHom {A : HopDFA Q₁ α} {B : HopDFA Q₂ α} (e : DFAIso A B) : DFAHom A B where
  toFun := e.toEquiv
  map_start := e.map_start
  map_step := e.map_step
  map_accept := e.map_accept

/-- Reflexivity of DFA isomorphism. -/
def DFAIso.refl (A : HopDFA Q₁ α) : DFAIso A A where
  toEquiv := Equiv.refl Q₁
  map_start := rfl
  map_step _ _ := rfl
  map_accept _ := rfl

/-- Symmetry (inverse) of DFA isomorphism. -/
def DFAIso.symm {A : HopDFA Q₁ α} {B : HopDFA Q₂ α} (e : DFAIso A B) : DFAIso B A where
  toEquiv := e.toEquiv.symm
  map_start := by
    rw [← e.map_start, Equiv.symm_apply_apply]
  map_step q a := by
    apply e.toEquiv.injective
    rw [Equiv.apply_symm_apply, e.map_step, Equiv.apply_symm_apply]
  map_accept q := by
    have h := e.map_accept (e.toEquiv.symm q)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm

/-- Transitivity (composition) of DFA isomorphisms. -/
def DFAIso.trans {A : HopDFA Q₁ α} {B : HopDFA Q₂ α} {C : HopDFA Q₃ α}
    (e₁ : DFAIso A B) (e₂ : DFAIso B C) : DFAIso A C where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_start := by
    simp only [Equiv.trans_apply, e₁.map_start, e₂.map_start]
  map_step q a := by
    simp only [Equiv.trans_apply, e₁.map_step, e₂.map_step]
  map_accept q := by
    simp only [Equiv.trans_apply, e₂.map_accept, e₁.map_accept]

/-- Isomorphic DFAs recognize the exact same language. -/
theorem DFAIso.lang_eq {A : HopDFA Q₁ α} {B : HopDFA Q₂ α} (e : DFAIso A B) :
    B.lang = A.lang :=
  e.toHom.lang_eq

/-- Isomorphic finite DFAs have equal state counts. -/
theorem DFAIso.card_eq [Fintype Q₁] [Fintype Q₂] {A : HopDFA Q₁ α} {B : HopDFA Q₂ α}
    (e : DFAIso A B) : Fintype.card Q₁ = Fintype.card Q₂ :=
  Fintype.card_congr e.toEquiv

end Automata

section Reachability

variable {Q α : Type*}

/-- State `q` is reachable in `A` if some input word drives `A.start` to `q`. -/
def HopDFA.Reachable (A : HopDFA Q α) (q : Q) : Prop :=
  ∃ w : List α, A.eval w = q

/-- An automaton is trim (accessible) when every state is reachable from `A.start`. -/
def HopDFA.IsTrim (A : HopDFA Q α) : Prop :=
  ∀ q : Q, A.Reachable q

/-- The start state is always reachable via the empty word. -/
theorem HopDFA.reachable_start (A : HopDFA Q α) : A.Reachable A.start :=
  ⟨[], rfl⟩

/-- Reachability is closed under single-letter transitions. -/
theorem HopDFA.reachable_step {A : HopDFA Q α} {q : Q} (hq : A.Reachable q) (a : α) :
    A.Reachable (A.step q a) := by
  obtain ⟨w, rfl⟩ := hq
  exact ⟨w ++ [a], by rw [A.eval_append, HopDFA.evalFrom_singleton]⟩

/-- One step of breadth-first reachability closure over a finite alphabet. -/
def HopDFA.reachStep [DecidableEq Q] [Fintype α] (A : HopDFA Q α) (S : Finset Q) : Finset Q :=
  S ∪ S.biUnion (fun q => Finset.univ.image (A.step q))

/-- Iterates one-step reachability closure `k` times from `{A.start}`. -/
def HopDFA.reachIter [DecidableEq Q] [Fintype α] (A : HopDFA Q α) : ℕ → Finset Q
  | 0 => {A.start}
  | k + 1 => A.reachStep (A.reachIter k)

/-- Computable finite set of all states reachable in `A`, obtained after `|Q|` closure steps. -/
def HopDFA.reachableStates [Fintype Q] [DecidableEq Q] [Fintype α] (A : HopDFA Q α) : Finset Q :=
  A.reachIter (Fintype.card Q)

/-- `reachStep` is inflationary (`S ⊆ A.reachStep S`). -/
theorem HopDFA.subset_reachStep [DecidableEq Q] [Fintype α] (A : HopDFA Q α) (S : Finset Q) :
    S ⊆ A.reachStep S :=
  Finset.subset_union_left

/-- `reachIter` is monotone in the iteration count. -/
theorem HopDFA.reachIter_mono [DecidableEq Q] [Fintype α] (A : HopDFA Q α) {m n : ℕ}
    (h : m ≤ n) : A.reachIter m ⊆ A.reachIter n := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (A.subset_reachStep _)

/-- Every state in `reachIter A k` is reachable from `A.start`. -/
theorem HopDFA.reachable_of_mem_reachIter [DecidableEq Q] [Fintype α] (A : HopDFA Q α) :
    ∀ (k : ℕ) {q : Q}, q ∈ A.reachIter k → A.Reachable q
  | 0, q, hq => by
      rw [HopDFA.reachIter, Finset.mem_singleton] at hq
      exact hq ▸ A.reachable_start
  | k + 1, q, hq => by
      simp only [HopDFA.reachIter, HopDFA.reachStep, Finset.mem_union,
        Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and] at hq
      rcases hq with hq | ⟨p, hp, a, rfl⟩
      · exact A.reachable_of_mem_reachIter k hq
      · exact A.reachable_step (A.reachable_of_mem_reachIter k hp) a

/-- If `reachIter` stabilizes at step `k`, then `reachIter A k` is closed under all transitions. -/
theorem HopDFA.step_mem_of_reachIter_eq [DecidableEq Q] [Fintype α] (A : HopDFA Q α) {k : ℕ}
    (hfix : A.reachIter (k + 1) = A.reachIter k) {q : Q} (hq : q ∈ A.reachIter k) (a : α) :
    A.step q a ∈ A.reachIter k := by
  rw [← hfix]
  simp only [HopDFA.reachIter, HopDFA.reachStep, Finset.mem_union,
    Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ, true_and]
  exact Or.inr ⟨q, hq, a, rfl⟩

/-- Once `reachIter` stabilizes at step `k`, it contains every reachable state. -/
theorem HopDFA.eval_mem_of_reachIter_eq [DecidableEq Q] [Fintype α] (A : HopDFA Q α) {k : ℕ}
    (hfix : A.reachIter (k + 1) = A.reachIter k) (w : List α) :
    A.eval w ∈ A.reachIter k := by
  suffices ∀ (u : List α) (q : Q), q ∈ A.reachIter k → A.evalFrom q u ∈ A.reachIter k by
    exact this w A.start (A.reachIter_mono (Nat.zero_le k) (Finset.mem_singleton_self A.start))
  intro u
  induction u with
  | nil => intro q hq; exact hq
  | cons a u ih =>
      intro q hq
      exact ih (A.step q a) (A.step_mem_of_reachIter_eq hfix hq a)

/-- Because `{A.start}` starts with cardinality `1` and stays inside `Finset.univ` of size `|Q|`,
`reachIter` must stabilize at some `k < |Q|`. -/
theorem HopDFA.reachIter_stabilizes [Fintype Q] [DecidableEq Q] [Fintype α] (A : HopDFA Q α) :
    ∃ k < Fintype.card Q, A.reachIter (k + 1) = A.reachIter k := by
  by_contra hno
  push Not at hno
  have hcard : ∀ k ≤ Fintype.card Q, k + 1 ≤ (A.reachIter k).card := by
    intro k hk
    induction k with
    | zero => simp [HopDFA.reachIter]
    | succ k ih =>
        have hklt : k < Fintype.card Q := by omega
        have hsub : A.reachIter k ⊆ A.reachIter (k + 1) := A.subset_reachStep _
        have hssub : A.reachIter k ⊂ A.reachIter (k + 1) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq => hno k hklt heq.symm⟩
        have hlt : (A.reachIter k).card < (A.reachIter (k + 1)).card := Finset.card_lt_card hssub
        have ihk := ih (Nat.le_of_lt hklt)
        omega
  have hle : (A.reachIter (Fintype.card Q)).card ≤ Fintype.card Q :=
    Finset.card_le_univ _
  have hge := hcard (Fintype.card Q) le_rfl
  omega

/-- Exact characterization: `q ∈ A.reachableStates` iff `q` is reachable from `A.start`. -/
theorem HopDFA.mem_reachableStates_iff [Fintype Q] [DecidableEq Q] [Fintype α]
    (A : HopDFA Q α) (q : Q) :
    q ∈ A.reachableStates ↔ A.Reachable q := by
  constructor
  · exact A.reachable_of_mem_reachIter (Fintype.card Q)
  · rintro ⟨w, rfl⟩
    obtain ⟨k, hklt, hfix⟩ := A.reachIter_stabilizes
    exact A.reachIter_mono (Nat.le_of_lt hklt) (A.eval_mem_of_reachIter_eq hfix w)

/-- The start state always belongs to `A.reachableStates`. -/
theorem HopDFA.start_mem_reachableStates [Fintype Q] [DecidableEq Q] [Fintype α]
    (A : HopDFA Q α) : A.start ∈ A.reachableStates :=
  (A.mem_reachableStates_iff A.start).mpr A.reachable_start

/-- `A.reachableStates` is closed under transitions. -/
theorem HopDFA.step_mem_reachableStates [Fintype Q] [DecidableEq Q] [Fintype α]
    (A : HopDFA Q α) {q : Q} (hq : q ∈ A.reachableStates) (a : α) :
    A.step q a ∈ A.reachableStates :=
  (A.mem_reachableStates_iff _).mpr (A.reachable_step ((A.mem_reachableStates_iff q).mp hq) a)

/-- The trimmed subautomaton restricting `A` to its reachable state set `A.reachableStates`. -/
def HopDFA.trim [Fintype Q] [DecidableEq Q] [Fintype α] (A : HopDFA Q α) :
    HopDFA {q : Q // q ∈ A.reachableStates} α where
  start := ⟨A.start, A.start_mem_reachableStates⟩
  step q a := ⟨A.step q.1 a, A.step_mem_reachableStates q.2 a⟩
  accept q := A.accept q.1

/-- Canonical inclusion homomorphism from `A.trim` into `A`. -/
def HopDFA.trimHom [Fintype Q] [DecidableEq Q] [Fintype α] (A : HopDFA Q α) :
    DFAHom A.trim A where
  toFun := Subtype.val
  map_start := rfl
  map_step _ _ := rfl
  map_accept _ := rfl

/-- Evaluating in `A.trim` agrees with evaluating in `A` on the underlying state. -/
theorem HopDFA.trim_eval [Fintype Q] [DecidableEq Q] [Fintype α] (A : HopDFA Q α) (w : List α) :
    (A.trim.eval w).1 = A.eval w :=
  A.trimHom.map_eval w

/-- Trimming preserves the recognized language exactly. -/
theorem HopDFA.trim_lang [Fintype Q] [DecidableEq Q] [Fintype α] (A : HopDFA Q α) :
    A.trim.lang = A.lang :=
  A.trimHom.lang_eq.symm

/-- Every trimmed automaton is trim (`IsTrim`). -/
theorem HopDFA.trim_isTrim [Fintype Q] [DecidableEq Q] [Fintype α] (A : HopDFA Q α) :
    A.trim.IsTrim := by
  intro ⟨q, hq⟩
  obtain ⟨w, hw⟩ := (A.mem_reachableStates_iff q).mp hq
  refine ⟨w, Subtype.ext ?_⟩
  rw [A.trim_eval, hw]

/-- Trimming never increases the number of states. -/
theorem HopDFA.trim_card_le [Fintype Q] [DecidableEq Q] [Fintype α] (A : HopDFA Q α) :
    Fintype.card {q : Q // q ∈ A.reachableStates} ≤ Fintype.card Q := by
  rw [Fintype.card_coe]
  exact Finset.card_le_univ _

/-- If `A` is already trim, `A.trim` is isomorphic to `A`. -/
def HopDFA.trimIsoOfIsTrim [Fintype Q] [DecidableEq Q] [Fintype α] (A : HopDFA Q α)
    (htrim : A.IsTrim) : DFAIso A.trim A where
  toEquiv :=
    { toFun := Subtype.val
      invFun := fun q => ⟨q, (A.mem_reachableStates_iff q).mpr (htrim q)⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  map_start := rfl
  map_step _ _ := rfl
  map_accept _ := rfl

end Reachability

section NerodeEquivalence

variable {Q α : Type*}

/-- Nerode behavioral equivalence: two states are equivalent iff they accept the same suffixes. -/
def nerodeEquiv (A : HopDFA Q α) (q₁ q₂ : Q) : Prop :=
  ∀ w : List α, A.acceptsFrom q₁ w ↔ A.acceptsFrom q₂ w

/-- Reflexivity of `nerodeEquiv`. -/
theorem nerodeEquiv_refl (A : HopDFA Q α) (q : Q) : nerodeEquiv A q q :=
  fun _ => Iff.rfl

/-- Symmetry of `nerodeEquiv`. -/
theorem nerodeEquiv_symm {A : HopDFA Q α} {q₁ q₂ : Q} (h : nerodeEquiv A q₁ q₂) :
    nerodeEquiv A q₂ q₁ :=
  fun w => (h w).symm

/-- Transitivity of `nerodeEquiv`. -/
theorem nerodeEquiv_trans {A : HopDFA Q α} {q₁ q₂ q₃ : Q}
    (h₁₂ : nerodeEquiv A q₁ q₂) (h₂₃ : nerodeEquiv A q₂ q₃) : nerodeEquiv A q₁ q₃ :=
  fun w => (h₁₂ w).trans (h₂₃ w)

/-- `nerodeEquiv A` is an equivalence relation on `Q`. -/
theorem nerodeEquiv_equivalence (A : HopDFA Q α) : Equivalence (nerodeEquiv A) where
  refl := nerodeEquiv_refl A
  symm := nerodeEquiv_symm
  trans := nerodeEquiv_trans

/-- Nerode-equivalent states have identical Boolean acceptance values. -/
theorem nerodeEquiv_accept {A : HopDFA Q α} {q₁ q₂ : Q} (h : nerodeEquiv A q₁ q₂) :
    A.accept q₁ = A.accept q₂ :=
  Bool.eq_iff_iff.mpr (h [])

/-- Nerode equivalence is a right congruence with respect to transitions. -/
theorem nerodeEquiv_step {A : HopDFA Q α} {q₁ q₂ : Q} (h : nerodeEquiv A q₁ q₂) (a : α) :
    nerodeEquiv A (A.step q₁ a) (A.step q₂ a) :=
  fun w => h (a :: w)

/-- Nerode equivalence is preserved under multi-step evaluation. -/
theorem nerodeEquiv_evalFrom {A : HopDFA Q α} {q₁ q₂ : Q} (h : nerodeEquiv A q₁ q₂)
    (u : List α) : nerodeEquiv A (A.evalFrom q₁ u) (A.evalFrom q₂ u) :=
  fun v => by simpa only [HopDFA.acceptsFrom_append] using h (u ++ v)

/-- Coinductive/one-step characterization of `nerodeEquiv`. -/
theorem nerodeEquiv_iff_accept_and_step (A : HopDFA Q α) (q₁ q₂ : Q) :
    nerodeEquiv A q₁ q₂ ↔
      A.accept q₁ = A.accept q₂ ∧ ∀ a : α, nerodeEquiv A (A.step q₁ a) (A.step q₂ a) := by
  constructor
  · intro h
    exact ⟨nerodeEquiv_accept h, nerodeEquiv_step h⟩
  · rintro ⟨hacc, hstep⟩ w
    cases w with
    | nil => exact Bool.eq_iff_iff.mp hacc
    | cons a w => exact hstep a w

/-- Every acceptance-respecting right congruence is contained in `nerodeEquiv A`. -/
theorem nerodeEquiv_of_congruence (A : HopDFA Q α) (R : Q → Q → Prop)
    (hacc : ∀ q₁ q₂, R q₁ q₂ → A.accept q₁ = A.accept q₂)
    (hstep : ∀ q₁ q₂ a, R q₁ q₂ → R (A.step q₁ a) (A.step q₂ a))
    {q₁ q₂ : Q} (hr : R q₁ q₂) : nerodeEquiv A q₁ q₂ := by
  intro w
  induction w generalizing q₁ q₂ with
  | nil => exact Bool.eq_iff_iff.mp (hacc q₁ q₂ hr)
  | cons a w ih => exact ih (hstep q₁ q₂ a hr)

end NerodeEquivalence

section FinPartitions

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- A finite partition of a finite state space `Q` into nonempty pairwise-disjoint blocks. -/
structure FinPartition (Q : Type*) [Fintype Q] [DecidableEq Q] where
  -- The finite set of blocks comprising the partition.
  blocks : Finset (Finset Q)
  -- Every block in the partition is nonempty.
  nonempty : ∀ B ∈ blocks, B.Nonempty
  -- Distinct blocks in the partition are pairwise disjoint.
  pairwiseDisjoint : (blocks : Set (Finset Q)).PairwiseDisjoint id
  -- Every state in `Q` belongs to some block of the partition.
  covers : ∀ q : Q, ∃ B ∈ blocks, q ∈ B

/-- Two finite partitions are equal iff they have the same set of blocks. -/
@[ext] theorem FinPartition.ext {P₁ P₂ : FinPartition Q} (h : P₁.blocks = P₂.blocks) :
    P₁ = P₂ := by
  cases P₁; cases P₂; simp only [mk.injEq]; exact h

/-- Two blocks of the same partition sharing an element must be equal. -/
theorem FinPartition.eq_of_mem_of_mem (P : FinPartition Q) {B₁ B₂ : Finset Q}
    (hB₁ : B₁ ∈ P.blocks) (hB₂ : B₂ ∈ P.blocks) {q : Q} (hq₁ : q ∈ B₁) (hq₂ : q ∈ B₂) :
    B₁ = B₂ := by
  by_contra hne
  have hdisj := P.pairwiseDisjoint hB₁ hB₂ hne
  exact Finset.disjoint_left.mp hdisj hq₁ hq₂

/-- Filtering `P.blocks` to blocks containing `q` produces a singleton `{B}`. -/
theorem FinPartition.filter_mem_eq_singleton (P : FinPartition Q) {B : Finset Q}
    (hB : B ∈ P.blocks) {q : Q} (hq : q ∈ B) :
    P.blocks.filter (fun B' => q ∈ B') = {B} := by
  ext B'
  simp only [Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨hB', hq'⟩
    exact P.eq_of_mem_of_mem hB' hB hq' hq
  · rintro rfl
    exact ⟨hB, hq⟩

/-- Computable lookup returning the unique block of `P` containing state `q`. -/
def FinPartition.blockOf (P : FinPartition Q) (q : Q) : Finset Q :=
  (P.blocks.filter (fun B => q ∈ B)).biUnion id

/-- If `B ∈ P.blocks` contains `q`, then `P.blockOf q = B`. -/
theorem FinPartition.blockOf_eq_of_mem (P : FinPartition Q) {B : Finset Q}
    (hB : B ∈ P.blocks) {q : Q} (hq : q ∈ B) : P.blockOf q = B := by
  unfold FinPartition.blockOf
  rw [P.filter_mem_eq_singleton hB hq, Finset.singleton_biUnion]
  rfl

/-- `P.blockOf q` is always a block of `P`. -/
theorem FinPartition.blockOf_mem (P : FinPartition Q) (q : Q) : P.blockOf q ∈ P.blocks := by
  obtain ⟨B, hB, hq⟩ := P.covers q
  rw [P.blockOf_eq_of_mem hB hq]
  exact hB

/-- Every state `q` belongs to its own block `P.blockOf q`. -/
theorem FinPartition.mem_blockOf_self (P : FinPartition Q) (q : Q) : q ∈ P.blockOf q := by
  obtain ⟨B, hB, hq⟩ := P.covers q
  rw [P.blockOf_eq_of_mem hB hq]
  exact hq

/-- `P.blockOf q` is always nonempty. -/
theorem FinPartition.blockOf_nonempty (P : FinPartition Q) (q : Q) : (P.blockOf q).Nonempty :=
  ⟨q, P.mem_blockOf_self q⟩

/-- State `q₂` lies in `P.blockOf q₁` iff `P.blockOf q₁ = P.blockOf q₂`. -/
theorem FinPartition.mem_blockOf_iff (P : FinPartition Q) (q₁ q₂ : Q) :
    q₂ ∈ P.blockOf q₁ ↔ P.blockOf q₁ = P.blockOf q₂ := by
  constructor
  · intro h
    exact (P.blockOf_eq_of_mem (P.blockOf_mem q₁) h).symm
  · intro h
    rw [h]
    exact P.mem_blockOf_self q₂

/-- The computable equivalence relation induced by a finite partition `P`. -/
def FinPartition.Equiv (P : FinPartition Q) (q₁ q₂ : Q) : Prop :=
  P.blockOf q₁ = P.blockOf q₂

instance FinPartition.decidableEquiv (P : FinPartition Q) (q₁ q₂ : Q) :
    Decidable (P.Equiv q₁ q₂) :=
  inferInstanceAs (Decidable (P.blockOf q₁ = P.blockOf q₂))

/-- Reflexivity of `P.Equiv`. -/
theorem FinPartition.equiv_refl (P : FinPartition Q) (q : Q) : P.Equiv q q := rfl

/-- Symmetry of `P.Equiv`. -/
theorem FinPartition.equiv_symm {P : FinPartition Q} {q₁ q₂ : Q} (h : P.Equiv q₁ q₂) :
    P.Equiv q₂ q₁ := h.symm

/-- Transitivity of `P.Equiv`. -/
theorem FinPartition.equiv_trans {P : FinPartition Q} {q₁ q₂ q₃ : Q}
    (h₁₂ : P.Equiv q₁ q₂) (h₂₃ : P.Equiv q₂ q₃) : P.Equiv q₁ q₃ := h₁₂.trans h₂₃

/-- Two states are `P.Equiv` iff some block of `P` contains both. -/
theorem FinPartition.equiv_iff_exists_block (P : FinPartition Q) (q₁ q₂ : Q) :
    P.Equiv q₁ q₂ ↔ ∃ B ∈ P.blocks, q₁ ∈ B ∧ q₂ ∈ B := by
  constructor
  · intro h
    refine ⟨P.blockOf q₁, P.blockOf_mem q₁, P.mem_blockOf_self q₁, ?_⟩
    rw [h]
    exact P.mem_blockOf_self q₂
  · rintro ⟨B, hB, hq₁, hq₂⟩
    rw [FinPartition.Equiv, P.blockOf_eq_of_mem hB hq₁, P.blockOf_eq_of_mem hB hq₂]

/-- The union of all blocks of `P` equals `Finset.univ`. -/
theorem FinPartition.biUnion_blocks_eq_univ (P : FinPartition Q) :
    P.blocks.biUnion id = Finset.univ := by
  ext q
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact P.covers q

/-- The block cardinalities of `P` sum to `Fintype.card Q`. -/
theorem FinPartition.sum_card_blocks (P : FinPartition Q) :
    ∑ B ∈ P.blocks, B.card = Fintype.card Q := by
  have h := Finset.card_biUnion (s := P.blocks) (t := id) (by
    intro B₁ hB₁ B₂ hB₂ hne
    exact P.pairwiseDisjoint hB₁ hB₂ hne)
  rw [P.biUnion_blocks_eq_univ, Finset.card_univ] at h
  exact h.symm

/-- Every finite partition of `Q` has at most `|Q|` blocks. -/
theorem FinPartition.card_blocks_le (P : FinPartition Q) :
    P.blocks.card ≤ Fintype.card Q := by
  calc P.blocks.card
      = ∑ _B ∈ P.blocks, 1 := by simp
    _ ≤ ∑ B ∈ P.blocks, B.card := by
        apply Finset.sum_le_sum
        intro B hB
        exact Finset.card_pos.mpr (P.nonempty B hB)
    _ = Fintype.card Q := P.sum_card_blocks

/-- Partition `P₁` refines `P₂` when every block of `P₁` is contained in some block of `P₂`. -/
def Refines (P₁ P₂ : FinPartition Q) : Prop :=
  ∀ B₁ ∈ P₁.blocks, ∃ B₂ ∈ P₂.blocks, B₁ ⊆ B₂

/-- Refinement is equivalent to pointwise inclusion of `blockOf`. -/
theorem refines_iff_blockOf_subset (P₁ P₂ : FinPartition Q) :
    Refines P₁ P₂ ↔ ∀ q : Q, P₁.blockOf q ⊆ P₂.blockOf q := by
  constructor
  · intro href q
    obtain ⟨B₂, hB₂, hsub⟩ := href (P₁.blockOf q) (P₁.blockOf_mem q)
    have hq₂ : q ∈ B₂ := hsub (P₁.mem_blockOf_self q)
    rw [P₂.blockOf_eq_of_mem hB₂ hq₂]
    exact hsub
  · intro hsub B₁ hB₁
    obtain ⟨q, hq⟩ := P₁.nonempty B₁ hB₁
    refine ⟨P₂.blockOf q, P₂.blockOf_mem q, ?_⟩
    rw [← P₁.blockOf_eq_of_mem hB₁ hq]
    exact hsub q

/-- Refinement is equivalent to implication between the induced equivalence relations. -/
theorem refines_iff_equiv (P₁ P₂ : FinPartition Q) :
    Refines P₁ P₂ ↔ ∀ q₁ q₂ : Q, P₁.Equiv q₁ q₂ → P₂.Equiv q₁ q₂ := by
  rw [refines_iff_blockOf_subset]
  constructor
  · intro hsub q₁ q₂ heq
    have hq₂ : q₂ ∈ P₁.blockOf q₁ := (P₁.mem_blockOf_iff q₁ q₂).mpr heq
    exact (P₂.mem_blockOf_iff q₁ q₂).mp (hsub q₁ hq₂)
  · intro himp q₁ q₂ hq₂
    have heq : P₁.Equiv q₁ q₂ := (P₁.mem_blockOf_iff q₁ q₂).mp hq₂
    exact (P₂.mem_blockOf_iff q₁ q₂).mpr (himp q₁ q₂ heq)

/-- Reflexivity of `Refines`. -/
theorem Refines.refl (P : FinPartition Q) : Refines P P :=
  fun B hB => ⟨B, hB, Finset.Subset.refl B⟩

/-- Transitivity of `Refines`. -/
theorem Refines.trans {P₁ P₂ P₃ : FinPartition Q}
    (h₁₂ : Refines P₁ P₂) (h₂₃ : Refines P₂ P₃) : Refines P₁ P₃ := by
  intro B₁ hB₁
  obtain ⟨B₂, hB₂, hsub₁⟩ := h₁₂ B₁ hB₁
  obtain ⟨B₃, hB₃, hsub₂⟩ := h₂₃ B₂ hB₂
  exact ⟨B₃, hB₃, hsub₁.trans hsub₂⟩

/-- Antisymmetry of `Refines`: mutual refinement forces identical partitions. -/
theorem Refines.antisymm {P₁ P₂ : FinPartition Q}
    (h₁₂ : Refines P₁ P₂) (h₂₁ : Refines P₂ P₁) : P₁ = P₂ := by
  ext B
  constructor
  · intro hB
    obtain ⟨q, hq⟩ := P₁.nonempty B hB
    have h1 := (refines_iff_blockOf_subset P₁ P₂).mp h₁₂ q
    have h2 := (refines_iff_blockOf_subset P₂ P₁).mp h₂₁ q
    have heq : P₁.blockOf q = P₂.blockOf q := Finset.Subset.antisymm h1 h2
    rw [← P₁.blockOf_eq_of_mem hB hq, heq]
    exact P₂.blockOf_mem q
  · intro hB
    obtain ⟨q, hq⟩ := P₂.nonempty B hB
    have h1 := (refines_iff_blockOf_subset P₁ P₂).mp h₁₂ q
    have h2 := (refines_iff_blockOf_subset P₂ P₁).mp h₂₁ q
    have heq : P₁.blockOf q = P₂.blockOf q := Finset.Subset.antisymm h1 h2
    rw [← P₂.blockOf_eq_of_mem hB hq, ← heq]
    exact P₁.blockOf_mem q

/-- Refining a partition never decreases the number of blocks. -/
theorem Refines.card_le {P₁ P₂ : FinPartition Q} (h : Refines P₁ P₂) :
    P₂.blocks.card ≤ P₁.blocks.card := by
  have hsurj : ∀ B₂ ∈ P₂.blocks, ∃ B₁ ∈ P₁.blocks,
      (P₂.blocks.filter (fun B => B₁ ⊆ B)).biUnion id = B₂ := by
    intro B₂ hB₂
    obtain ⟨q, hq⟩ := P₂.nonempty B₂ hB₂
    refine ⟨P₁.blockOf q, P₁.blockOf_mem q, ?_⟩
    have hsub : P₁.blockOf q ⊆ B₂ := by
      rw [← P₂.blockOf_eq_of_mem hB₂ hq]
      exact (refines_iff_blockOf_subset P₁ P₂).mp h q
    have hfilt : P₂.blocks.filter (fun B => P₁.blockOf q ⊆ B) = {B₂} := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hB, hqsub⟩
        exact P₂.eq_of_mem_of_mem hB hB₂ (hqsub (P₁.mem_blockOf_self q)) hq
      · rintro rfl
        exact ⟨hB₂, hsub⟩
    rw [hfilt, Finset.singleton_biUnion]
    rfl
  let f : Finset Q → Finset Q := fun B₁ => (P₂.blocks.filter (fun B => B₁ ⊆ B)).biUnion id
  have himg : P₂.blocks ⊆ P₁.blocks.image f := by
    intro B₂ hB₂
    obtain ⟨B₁, hB₁, hEq⟩ := hsurj B₂ hB₂
    exact Finset.mem_image.mpr ⟨B₁, hB₁, hEq⟩
  exact (Finset.card_le_card himg).trans Finset.card_image_le

/-- Strict refinement strictly increases the number of blocks. -/
theorem Refines.card_lt_of_ne {P₁ P₂ : FinPartition Q} (h : Refines P₁ P₂) (hne : P₁ ≠ P₂) :
    P₂.blocks.card < P₁.blocks.card := by
  have hle := h.card_le
  by_contra hnot
  have heq_card : P₂.blocks.card = P₁.blocks.card := by omega
  apply hne
  apply h.antisymm
  intro B₂ hB₂
  -- Every block of `P₁` maps uniquely to the block of `P₂` containing it; equal cards force bij.
  let f : Finset Q → Finset Q := fun B₁ => (P₂.blocks.filter (fun B => B₁ ⊆ B)).biUnion id
  have hf_mem : ∀ B₁ ∈ P₁.blocks, B₁ ⊆ f B₁ ∧ f B₁ ∈ P₂.blocks := by
    intro B₁ hB₁
    obtain ⟨q, hq⟩ := P₁.nonempty B₁ hB₁
    obtain ⟨B', hB', hsub⟩ := h B₁ hB₁
    have hfilt : P₂.blocks.filter (fun B => B₁ ⊆ B) = {B'} := by
      ext B
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hB, hBsub⟩
        exact P₂.eq_of_mem_of_mem hB hB' (hBsub hq) (hsub hq)
      · rintro rfl
        exact ⟨hB', hsub⟩
    have hfB : f B₁ = B' := by
      change (P₂.blocks.filter (fun B => B₁ ⊆ B)).biUnion id = B'
      rw [hfilt, Finset.singleton_biUnion]
      rfl
    rw [hfB]
    exact ⟨hsub, hB'⟩
  have hsurj : P₂.blocks ⊆ P₁.blocks.image f := by
    intro B' hB'
    obtain ⟨q, hq⟩ := P₂.nonempty B' hB'
    refine Finset.mem_image.mpr ⟨P₁.blockOf q, P₁.blockOf_mem q, ?_⟩
    have hsub := (hf_mem (P₁.blockOf q) (P₁.blockOf_mem q))
    exact P₂.eq_of_mem_of_mem hsub.2 hB' (hsub.1 (P₁.mem_blockOf_self q)) hq
  have himg_eq : P₁.blocks.image f = P₂.blocks :=
    Finset.eq_of_subset_of_card_le
      (fun B hB => by
        obtain ⟨B₁, hB₁, rfl⟩ := Finset.mem_image.mp hB
        exact (hf_mem B₁ hB₁).2)
      (Finset.card_le_card hsurj)
  have hinj : Set.InjOn f (P₁.blocks : Set (Finset Q)) := by
    apply Finset.injOn_of_card_image_eq
    rw [himg_eq, heq_card]
  obtain ⟨B₁, hB₁, hfB₁⟩ := Finset.mem_image.mp (hsurj hB₂)
  refine ⟨B₁, hB₁, ?_⟩
  intro q hq
  have hsub_q := hf_mem (P₁.blockOf q) (P₁.blockOf_mem q)
  have hf_q : f (P₁.blockOf q) = B₂ :=
    P₂.eq_of_mem_of_mem hsub_q.2 hB₂ (hsub_q.1 (P₁.mem_blockOf_self q)) hq
  have hblk_eq : P₁.blockOf q = B₁ := hinj (P₁.blockOf_mem q) hB₁ (hf_q.trans hfB₁.symm)
  rw [← hblk_eq]
  exact P₁.mem_blockOf_self q

/-- The one-letter inverse image `δ_a⁻¹(C) = {q ∈ Q | A.step q a ∈ C}`. -/
def preimage (A : HopDFA Q α) (a : α) (C : Finset Q) : Finset Q :=
  Finset.univ.filter (fun q => A.step q a ∈ C)

/-- Membership in `preimage A a C` is `A.step q a ∈ C`. -/
@[simp] theorem mem_preimage (A : HopDFA Q α) (a : α) (C : Finset Q) (q : Q) :
    q ∈ preimage A a C ↔ A.step q a ∈ C := by
  simp [preimage]

/-- Preimage of the empty set is empty. -/
@[simp] theorem preimage_empty (A : HopDFA Q α) (a : α) :
    preimage A a ∅ = ∅ := by
  ext q; simp

/-- Preimage commutes with finite union. -/
theorem preimage_union (A : HopDFA Q α) (a : α) (C₁ C₂ : Finset Q) :
    preimage A a (C₁ ∪ C₂) = preimage A a C₁ ∪ preimage A a C₂ := by
  ext q; simp

/-- Preimage commutes with finite intersection. -/
theorem preimage_inter (A : HopDFA Q α) (a : α) (C₁ C₂ : Finset Q) :
    preimage A a (C₁ ∩ C₂) = preimage A a C₁ ∩ preimage A a C₂ := by
  ext q; simp

/-- Preimage commutes with set difference. -/
theorem preimage_sdiff (A : HopDFA Q α) (a : α) (C₁ C₂ : Finset Q) :
    preimage A a (C₁ \ C₂) = preimage A a C₁ \ preimage A a C₂ := by
  ext q; simp

/-- Preimage is monotone with respect to subset inclusion. -/
theorem preimage_mono (A : HopDFA Q α) (a : α) {C₁ C₂ : Finset Q} (h : C₁ ⊆ C₂) :
    preimage A a C₁ ⊆ preimage A a C₂ := by
  intro q hq
  rw [mem_preimage] at hq ⊢
  exact h hq

/-- Preimages of disjoint sets are disjoint. -/
theorem disjoint_preimage (A : HopDFA Q α) (a : α) {C₁ C₂ : Finset Q} (h : Disjoint C₁ C₂) :
    Disjoint (preimage A a C₁) (preimage A a C₂) := by
  rw [Finset.disjoint_left] at h ⊢
  intro q hq₁ hq₂
  exact h ((mem_preimage A a C₁ q).mp hq₁) ((mem_preimage A a C₂ q).mp hq₂)

/-- Partition `P` is stable with respect to splitter `(C, a)` when every block `Y ∈ P` lies
wholly inside `δ_a⁻¹(C)` or is disjoint from `δ_a⁻¹(C)`. -/
def StableWrt (P : FinPartition Q) (A : HopDFA Q α) (C : Finset Q) (a : α) : Prop :=
  ∀ Y ∈ P.blocks, Y ⊆ preimage A a C ∨ Disjoint Y (preimage A a C)

/-- Equivalent intersection-empty formulation of `StableWrt`. -/
theorem stableWrt_iff_inter_empty (P : FinPartition Q) (A : HopDFA Q α) (C : Finset Q) (a : α) :
    StableWrt P A C a ↔ ∀ Y ∈ P.blocks, Y ⊆ preimage A a C ∨ Y ∩ preimage A a C = ∅ := by
  unfold StableWrt
  constructor <;> intro h Y hY <;> rcases h Y hY with hsub | hdisj
  · exact Or.inl hsub
  · exact Or.inr (Finset.disjoint_iff_inter_eq_empty.mp hdisj)
  · exact Or.inl hsub
  · exact Or.inr (Finset.disjoint_iff_inter_eq_empty.mpr hdisj)

/-- Equivalence-relation characterization of `StableWrt`. -/
theorem stableWrt_iff_equiv (P : FinPartition Q) (A : HopDFA Q α) (C : Finset Q) (a : α) :
    StableWrt P A C a ↔ ∀ q₁ q₂ : Q, P.Equiv q₁ q₂ → (A.step q₁ a ∈ C ↔ A.step q₂ a ∈ C) := by
  constructor
  · intro hstab q₁ q₂ heq
    rcases hstab (P.blockOf q₁) (P.blockOf_mem q₁) with hsub | hdisj
    · have h1 : q₁ ∈ preimage A a C := hsub (P.mem_blockOf_self q₁)
      have h2 : q₂ ∈ preimage A a C := hsub ((P.mem_blockOf_iff q₁ q₂).mpr heq)
      simp only [mem_preimage] at h1 h2
      exact iff_of_true h1 h2
    · have h1 : q₁ ∉ preimage A a C := Finset.disjoint_left.mp hdisj (P.mem_blockOf_self q₁)
      have h2 : q₂ ∉ preimage A a C :=
        Finset.disjoint_left.mp hdisj ((P.mem_blockOf_iff q₁ q₂).mpr heq)
      simp only [mem_preimage] at h1 h2
      exact iff_of_false h1 h2
  · intro heq Y hY
    by_cases hex : ∃ q ∈ Y, q ∈ preimage A a C
    · left
      obtain ⟨q₁, hq₁, hq₁pre⟩ := hex
      intro q₂ hq₂
      have hpeq : P.Equiv q₁ q₂ := (P.equiv_iff_exists_block q₁ q₂).mpr ⟨Y, hY, hq₁, hq₂⟩
      exact (mem_preimage A a C q₂).mpr
        ((heq q₁ q₂ hpeq).mp ((mem_preimage A a C q₁).mp hq₁pre))
    · right
      push Not at hex
      exact Finset.disjoint_left.mpr hex

/-- Partition `P` is stable with respect to `A` when it is stable with respect to every block and
every alphabet symbol. -/
def IsStable (P : FinPartition Q) (A : HopDFA Q α) : Prop :=
  ∀ B ∈ P.blocks, ∀ a : α, StableWrt P A B a

/-- Stability of a partition `P` is equivalent to `P.Equiv` being a right congruence for `A`. -/
theorem isStable_iff_congruence (P : FinPartition Q) (A : HopDFA Q α) :
    IsStable P A ↔ ∀ q₁ q₂ : Q, ∀ a : α, P.Equiv q₁ q₂ → P.Equiv (A.step q₁ a) (A.step q₂ a) := by
  constructor
  · intro hstab q₁ q₂ a heq
    have h := (stableWrt_iff_equiv P A (P.blockOf (A.step q₁ a)) a).mp
      (hstab (P.blockOf (A.step q₁ a)) (P.blockOf_mem _) a) q₁ q₂ heq
    have hmem : A.step q₂ a ∈ P.blockOf (A.step q₁ a) := h.mp (P.mem_blockOf_self _)
    exact (P.mem_blockOf_iff _ _).mp hmem
  · intro hcong B hB a
    rw [stableWrt_iff_equiv]
    intro q₁ q₂ heq
    have hstep : P.Equiv (A.step q₁ a) (A.step q₂ a) := hcong q₁ q₂ a heq
    constructor
    · intro h1
      have hblk : P.blockOf (A.step q₁ a) = B := P.blockOf_eq_of_mem hB h1
      rw [← hblk, hstep]
      exact P.mem_blockOf_self _
    · intro h2
      have hblk : P.blockOf (A.step q₂ a) = B := P.blockOf_eq_of_mem hB h2
      rw [← hblk, ← hstep]
      exact P.mem_blockOf_self _

/-- The finite set of accepting states of `A`. -/
def acceptFinset (A : HopDFA Q α) : Finset Q :=
  Finset.univ.filter (fun q => A.accept q = true)

/-- The finite set of rejecting states of `A`. -/
def rejectFinset (A : HopDFA Q α) : Finset Q :=
  Finset.univ.filter (fun q => A.accept q = false)

omit [DecidableEq Q] in
/-- Membership in `acceptFinset A`. -/
@[simp] theorem mem_acceptFinset (A : HopDFA Q α) (q : Q) :
    q ∈ acceptFinset A ↔ A.accept q = true := by
  simp [acceptFinset]

omit [DecidableEq Q] in
/-- Membership in `rejectFinset A`. -/
@[simp] theorem mem_rejectFinset (A : HopDFA Q α) (q : Q) :
    q ∈ rejectFinset A ↔ A.accept q = false := by
  simp [rejectFinset]

omit [DecidableEq Q] in
/-- `acceptFinset A` and `rejectFinset A` are disjoint. -/
theorem disjoint_accept_reject (A : HopDFA Q α) :
    Disjoint (acceptFinset A) (rejectFinset A) := by
  rw [Finset.disjoint_left]
  intro q h1 h2
  simp only [mem_acceptFinset, mem_rejectFinset] at h1 h2
  rw [h1] at h2
  cases h2

/-- The initial two-block acceptance partition `{F, Q \ F}` (filtered to nonempty blocks). -/
def acceptPartition (A : HopDFA Q α) : FinPartition Q where
  blocks := ({acceptFinset A, rejectFinset A} : Finset (Finset Q)).filter Finset.Nonempty
  nonempty := fun _ hB => (Finset.mem_filter.mp hB).2
  pairwiseDisjoint := by
    intro B₁ hB₁ B₂ hB₂ hne
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hB₁ hB₂
    rcases hB₁.1 with rfl | rfl <;> rcases hB₂.1 with rfl | rfl
    · exact absurd rfl hne
    · exact disjoint_accept_reject A
    · exact (disjoint_accept_reject A).symm
    · exact absurd rfl hne
  covers := by
    intro q
    cases hq : A.accept q with
    | true =>
        refine ⟨acceptFinset A, Finset.mem_filter.mpr ⟨?_, ⟨q, ?_⟩⟩, ?_⟩
        · simp
        · simp [hq]
        · simp [hq]
    | false =>
        refine ⟨rejectFinset A, Finset.mem_filter.mpr ⟨?_, ⟨q, ?_⟩⟩, ?_⟩
        · simp
        · simp [hq]
        · simp [hq]

/-- Two states are equivalent in `acceptPartition A` iff they share the same acceptance bit. -/
theorem acceptPartition_equiv_iff (A : HopDFA Q α) (q₁ q₂ : Q) :
    (acceptPartition A).Equiv q₁ q₂ ↔ A.accept q₁ = A.accept q₂ := by
  rw [FinPartition.equiv_iff_exists_block]
  constructor
  · rintro ⟨B, hB, hq₁, hq₂⟩
    simp only [acceptPartition, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB.1 with rfl | rfl
    · simp only [mem_acceptFinset] at hq₁ hq₂
      rw [hq₁, hq₂]
    · simp only [mem_rejectFinset] at hq₁ hq₂
      rw [hq₁, hq₂]
  · intro heq
    cases h1 : A.accept q₁ with
    | true =>
        have h2 : A.accept q₂ = true := heq.symm.trans h1
        refine ⟨acceptFinset A, Finset.mem_filter.mpr ⟨by simp, ⟨q₁, by simp [h1]⟩⟩,
          by simp [h1], by simp [h2]⟩
    | false =>
        have h2 : A.accept q₂ = false := heq.symm.trans h1
        refine ⟨rejectFinset A, Finset.mem_filter.mpr ⟨by simp, ⟨q₁, by simp [h1]⟩⟩,
          by simp [h1], by simp [h2]⟩

/-- Partition `P` refines `acceptPartition A` iff `P`-equivalent states have equal acceptance. -/
theorem refines_acceptPartition_iff (P : FinPartition Q) (A : HopDFA Q α) :
    Refines P (acceptPartition A) ↔ ∀ q₁ q₂ : Q, P.Equiv q₁ q₂ → A.accept q₁ = A.accept q₂ := by
  rw [refines_iff_equiv]
  constructor
  · intro h q₁ q₂ heq
    exact (acceptPartition_equiv_iff A q₁ q₂).mp (h q₁ q₂ heq)
  · intro h q₁ q₂ heq
    exact (acceptPartition_equiv_iff A q₁ q₂).mpr (h q₁ q₂ heq)

/-- Constructs the finite partition of equivalence classes for any decidable equivalence `R`. -/
def FinPartition.ofEquiv (R : Q → Q → Prop) (hEquiv : Equivalence R) [DecidableRel R] :
    FinPartition Q where
  blocks := Finset.univ.image (fun q => Finset.univ.filter (fun q' => R q q'))
  nonempty := by
    intro B hB
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hB
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_univ q, hEquiv.refl q⟩⟩
  pairwiseDisjoint := by
    intro B₁ hB₁ B₂ hB₂ hne
    obtain ⟨q₁, _, rfl⟩ := Finset.mem_image.mp hB₁
    obtain ⟨q₂, _, rfl⟩ := Finset.mem_image.mp hB₂
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    apply hne
    have hr₁ : R q₁ q := (Finset.mem_filter.mp hq₁).2
    have hr₂ : R q₂ q := (Finset.mem_filter.mp hq₂).2
    have hr₁₂ : R q₁ q₂ := hEquiv.trans hr₁ (hEquiv.symm hr₂)
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx => hEquiv.trans (hEquiv.symm hr₁₂) hx, fun hx => hEquiv.trans hr₁₂ hx⟩
  covers := by
    intro q
    refine ⟨Finset.univ.filter (fun q' => R q q'),
      Finset.mem_image.mpr ⟨q, Finset.mem_univ q, rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ q, hEquiv.refl q⟩⟩

/-- The equivalence relation of `FinPartition.ofEquiv R` agrees with `R`. -/
theorem FinPartition.ofEquiv_equiv_iff (R : Q → Q → Prop) (hEquiv : Equivalence R)
    [DecidableRel R] (q₁ q₂ : Q) :
    (FinPartition.ofEquiv R hEquiv).Equiv q₁ q₂ ↔ R q₁ q₂ := by
  have hblk : (FinPartition.ofEquiv R hEquiv).blockOf q₁ =
      Finset.univ.filter (fun q' => R q₁ q') := by
    apply FinPartition.blockOf_eq_of_mem
    · exact Finset.mem_image.mpr ⟨q₁, Finset.mem_univ q₁, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ q₁, hEquiv.refl q₁⟩
  rw [FinPartition.Equiv, ← FinPartition.mem_blockOf_iff, hblk, Finset.mem_filter]
  simp

/-- The Nerode equivalence partition of `A`, defined as the quotient partition of `nerodeEquiv A`. -/
noncomputable def nerodePartition (A : HopDFA Q α) : FinPartition Q :=
  letI : DecidableRel (nerodeEquiv A) := Classical.decRel _
  FinPartition.ofEquiv (nerodeEquiv A) (nerodeEquiv_equivalence A)

/-- Two states are equivalent in `nerodePartition A` iff they are `nerodeEquiv A`. -/
theorem nerodePartition_equiv_iff (A : HopDFA Q α) (q₁ q₂ : Q) :
    (nerodePartition A).Equiv q₁ q₂ ↔ nerodeEquiv A q₁ q₂ := by
  classical
  unfold nerodePartition
  exact FinPartition.ofEquiv_equiv_iff (nerodeEquiv A) (nerodeEquiv_equivalence A) q₁ q₂

/-- `nerodePartition A` refines `acceptPartition A`. -/
theorem nerodePartition_refines_accept (A : HopDFA Q α) :
    Refines (nerodePartition A) (acceptPartition A) := by
  rw [refines_acceptPartition_iff]
  intro q₁ q₂ heq
  exact nerodeEquiv_accept ((nerodePartition_equiv_iff A q₁ q₂).mp heq)

/-- `nerodePartition A` is stable with respect to `A`. -/
theorem nerodePartition_isStable (A : HopDFA Q α) :
    IsStable (nerodePartition A) A := by
  rw [isStable_iff_congruence]
  intro q₁ q₂ a heq
  rw [nerodePartition_equiv_iff] at heq ⊢
  exact nerodeEquiv_step heq a

/-- Every stable partition refining `acceptPartition A` refines `nerodePartition A`. -/
theorem refines_nerodePartition_of_stable (A : HopDFA Q α) (P : FinPartition Q)
    (hAcc : Refines P (acceptPartition A)) (hStab : IsStable P A) :
    Refines P (nerodePartition A) := by
  rw [refines_iff_equiv]
  intro q₁ q₂ heq
  rw [nerodePartition_equiv_iff]
  exact nerodeEquiv_of_congruence A P.Equiv
    ((refines_acceptPartition_iff P A).mp hAcc)
    ((isStable_iff_congruence P A).mp hStab)
    heq

/-- **Myhill–Nerode Coarsest-Stable-Partition Theorem:**
A partition `P` equals `nerodePartition A` iff it refines `acceptPartition A`, is stable with
respect to `A`, and is coarsest among all such stable refinements. -/
theorem myhill_nerode_coarsest_stable_partition (A : HopDFA Q α) (P : FinPartition Q) :
    P = nerodePartition A ↔
      Refines P (acceptPartition A) ∧ IsStable P A ∧
      ∀ P' : FinPartition Q, Refines P' (acceptPartition A) → IsStable P' A → Refines P' P := by
  constructor
  · rintro rfl
    exact ⟨nerodePartition_refines_accept A, nerodePartition_isStable A,
      fun P' hAcc hStab => refines_nerodePartition_of_stable A P' hAcc hStab⟩
  · rintro ⟨hAcc, hStab, hCoarse⟩
    exact (refines_nerodePartition_of_stable A P hAcc hStab).antisymm
      (hCoarse (nerodePartition A) (nerodePartition_refines_accept A)
        (nerodePartition_isStable A))

/-- Sandwiched uniqueness: any stable refinement of `acceptPartition A` that is coarsened by
`nerodePartition A` must equal `nerodePartition A` exactly. -/
theorem eq_nerodePartition_of_sandwiched (A : HopDFA Q α) (P : FinPartition Q)
    (hNer : Refines (nerodePartition A) P)
    (hAcc : Refines P (acceptPartition A))
    (hStab : IsStable P A) : P = nerodePartition A :=
  (refines_nerodePartition_of_stable A P hAcc hStab).antisymm hNer

end FinPartitions

section QuotientAndMinimalDFA

variable {Q α : Type*} [Fintype Q] [DecidableEq Q]

/-- Computable transition target on blocks `{B // B ∈ P.blocks}` for a stable partition `P`. -/
def quotientStep (A : HopDFA Q α) (P : FinPartition Q) (hStab : IsStable P A)
    (B : {B : Finset Q // B ∈ P.blocks}) (a : α) : {B' : Finset Q // B' ∈ P.blocks} :=
  ⟨(P.blocks.filter (fun B' => ∃ q ∈ B.1, A.step q a ∈ B')).biUnion id, by
    obtain ⟨q₀, hq₀⟩ := P.nonempty B.1 B.2
    have hfilt : P.blocks.filter (fun B' => ∃ q ∈ B.1, A.step q a ∈ B') =
        {P.blockOf (A.step q₀ a)} := by
      ext B'
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hB', q, hq, hstep⟩
        have heq : P.Equiv q₀ q := (P.equiv_iff_exists_block q₀ q).mpr ⟨B.1, B.2, hq₀, hq⟩
        have hcong : P.Equiv (A.step q₀ a) (A.step q a) :=
          (isStable_iff_congruence P A).mp hStab q₀ q a heq
        have hblk : P.blockOf (A.step q a) = B' := P.blockOf_eq_of_mem hB' hstep
        exact (hcong.trans hblk).symm
      · rintro rfl
        exact ⟨P.blockOf_mem _, q₀, hq₀, P.mem_blockOf_self _⟩
    rw [hfilt, Finset.singleton_biUnion]
    exact P.blockOf_mem _⟩

/-- `quotientStep` maps `⟨P.blockOf q, _⟩` to `⟨P.blockOf (A.step q a), _⟩`. -/
theorem quotientStep_blockOf (A : HopDFA Q α) (P : FinPartition Q) (hStab : IsStable P A)
    (q : Q) (a : α) :
    quotientStep A P hStab ⟨P.blockOf q, P.blockOf_mem q⟩ a =
      ⟨P.blockOf (A.step q a), P.blockOf_mem (A.step q a)⟩ := by
  apply Subtype.ext
  change (P.blocks.filter (fun B' => ∃ q' ∈ P.blockOf q, A.step q' a ∈ B')).biUnion id =
    P.blockOf (A.step q a)
  have hfilt : P.blocks.filter (fun B' => ∃ q' ∈ P.blockOf q, A.step q' a ∈ B') =
      {P.blockOf (A.step q a)} := by
    ext B'
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hB', q', hq', hstep⟩
      have heq : P.Equiv q q' := (P.mem_blockOf_iff q q').mp hq'
      have hcong : P.Equiv (A.step q a) (A.step q' a) :=
        (isStable_iff_congruence P A).mp hStab q q' a heq
      have hblk : P.blockOf (A.step q' a) = B' := P.blockOf_eq_of_mem hB' hstep
      exact (hcong.trans hblk).symm
    · rintro rfl
      exact ⟨P.blockOf_mem _, q, P.mem_blockOf_self q, P.mem_blockOf_self _⟩
  rw [hfilt, Finset.singleton_biUnion]
  rfl

/-- Computable Boolean acceptance predicate on blocks `{B // B ∈ P.blocks}`. -/
def quotientAccept (A : HopDFA Q α) (P : FinPartition Q)
    (B : {B : Finset Q // B ∈ P.blocks}) : Bool :=
  decide (∃ q ∈ B.1, A.accept q = true)

/-- On any partition refining `acceptPartition A`, `quotientAccept` agrees with `A.accept`. -/
theorem quotientAccept_blockOf (A : HopDFA Q α) (P : FinPartition Q)
    (hAcc : Refines P (acceptPartition A)) (q : Q) :
    quotientAccept A P ⟨P.blockOf q, P.blockOf_mem q⟩ = A.accept q := by
  unfold quotientAccept
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨q', hq', hacc'⟩
    have heq : P.Equiv q q' := (P.mem_blockOf_iff q q').mp hq'
    rw [(refines_acceptPartition_iff P A).mp hAcc q q' heq]
    exact hacc'
  · intro hacc
    exact ⟨q, P.mem_blockOf_self q, hacc⟩

/-- The computable quotient DFA `A / P` for any stable refinement `P` of `acceptPartition A`. -/
def quotientDFA (A : HopDFA Q α) (P : FinPartition Q)
    (_hAcc : Refines P (acceptPartition A)) (hStab : IsStable P A) :
    HopDFA {B : Finset Q // B ∈ P.blocks} α where
  start := ⟨P.blockOf A.start, P.blockOf_mem A.start⟩
  step := quotientStep A P hStab
  accept := quotientAccept A P

/-- Canonical surjective projection homomorphism from `A` onto `quotientDFA A P hAcc hStab`. -/
def quotientHom (A : HopDFA Q α) (P : FinPartition Q)
    (hAcc : Refines P (acceptPartition A)) (hStab : IsStable P A) :
    DFAHom A (quotientDFA A P hAcc hStab) where
  toFun q := ⟨P.blockOf q, P.blockOf_mem q⟩
  map_start := rfl
  map_step q a := (quotientStep_blockOf A P hStab q a).symm
  map_accept q := quotientAccept_blockOf A P hAcc q

/-- `quotientHom` is surjective onto the blocks of `P`. -/
theorem quotientHom_surjective (A : HopDFA Q α) (P : FinPartition Q)
    (hAcc : Refines P (acceptPartition A)) (hStab : IsStable P A) :
    Function.Surjective (quotientHom A P hAcc hStab).toFun := by
  intro ⟨B, hB⟩
  obtain ⟨q, hq⟩ := P.nonempty B hB
  refine ⟨q, Subtype.ext ?_⟩
  exact P.blockOf_eq_of_mem hB hq

/-- Quotienting by a stable refinement of `acceptPartition A` preserves the language exactly. -/
theorem quotientDFA_lang (A : HopDFA Q α) (P : FinPartition Q)
    (hAcc : Refines P (acceptPartition A)) (hStab : IsStable P A) :
    (quotientDFA A P hAcc hStab).lang = A.lang :=
  (quotientHom A P hAcc hStab).lang_eq

/-- Quotienting preserves trimness (`IsTrim`). -/
theorem quotientDFA_isTrim (A : HopDFA Q α) (P : FinPartition Q)
    (hAcc : Refines P (acceptPartition A)) (hStab : IsStable P A) (htrim : A.IsTrim) :
    (quotientDFA A P hAcc hStab).IsTrim := by
  intro b
  obtain ⟨q, rfl⟩ := quotientHom_surjective A P hAcc hStab b
  obtain ⟨w, hw⟩ := htrim q
  refine ⟨w, ?_⟩
  rw [← (quotientHom A P hAcc hStab).map_eval, hw]

/-- The state count of `quotientDFA A P` equals `P.blocks.card`. -/
theorem quotientDFA_card (A : HopDFA Q α) (P : FinPartition Q)
    (_hAcc : Refines P (acceptPartition A)) (_hStab : IsStable P A) :
    Fintype.card {B : Finset Q // B ∈ P.blocks} = P.blocks.card :=
  Fintype.card_coe P.blocks

/-- Quotienting by `nerodePartition A` leaves no two distinct Nerode-equivalent states. -/
theorem quotientDFA_nerode_eq_of_equiv (A : HopDFA Q α)
    {b₁ b₂ : {B : Finset Q // B ∈ (nerodePartition A).blocks}}
    (heq : nerodeEquiv
      (quotientDFA A (nerodePartition A) (nerodePartition_refines_accept A)
        (nerodePartition_isStable A)) b₁ b₂) :
    b₁ = b₂ := by
  let hAcc := nerodePartition_refines_accept A
  let hStab := nerodePartition_isStable A
  obtain ⟨q₁, rfl⟩ := quotientHom_surjective A (nerodePartition A) hAcc hStab b₁
  obtain ⟨q₂, rfl⟩ := quotientHom_surjective A (nerodePartition A) hAcc hStab b₂
  have hner : nerodeEquiv A q₁ q₂ := by
    intro w
    have h1 := (quotientHom A (nerodePartition A) hAcc hStab).acceptsFrom_iff q₁ w
    have h2 := (quotientHom A (nerodePartition A) hAcc hStab).acceptsFrom_iff q₂ w
    exact h1.symm.trans ((heq w).trans h2)
  exact Subtype.ext ((nerodePartition_equiv_iff A q₁ q₂).mpr hner)

/-- State type of the canonical minimal DFA obtained by trimming `A` and quotienting by
`nerodePartition A.trim`. -/
noncomputable abbrev MinimalState [Fintype α] (A : HopDFA Q α) : Type _ :=
  {B : Finset {q : Q // q ∈ A.reachableStates} // B ∈ (nerodePartition A.trim).blocks}

/-- The canonical minimal DFA of `A`: first trim to reachable states, then quotient by
`nerodePartition A.trim`. -/
noncomputable def minimalDFA [Fintype α] (A : HopDFA Q α) : HopDFA (MinimalState A) α :=
  quotientDFA A.trim (nerodePartition A.trim)
    (nerodePartition_refines_accept A.trim) (nerodePartition_isStable A.trim)

/-- `minimalDFA A` recognizes the exact same language as `A`. -/
theorem minimalDFA_lang [Fintype α] (A : HopDFA Q α) :
    (minimalDFA A).lang = A.lang := by
  unfold minimalDFA
  rw [quotientDFA_lang, A.trim_lang]

/-- `minimalDFA A` is trim. -/
theorem minimalDFA_isTrim [Fintype α] (A : HopDFA Q α) :
    (minimalDFA A).IsTrim :=
  quotientDFA_isTrim A.trim (nerodePartition A.trim)
    (nerodePartition_refines_accept A.trim) (nerodePartition_isStable A.trim) A.trim_isTrim

/-- Distinct states of `minimalDFA A` are never Nerode-equivalent. -/
theorem minimalDFA_no_distinct_nerode [Fintype α] (A : HopDFA Q α)
    {x y : MinimalState A} (h : nerodeEquiv (minimalDFA A) x y) : x = y :=
  quotientDFA_nerode_eq_of_equiv A.trim h

/-- A trim DFA with no distinct Nerode-equivalent states embeds injectively into any DFA
recognizing the same language. -/
theorem trim_reduced_card_le {Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    (M : HopDFA Q₁ α) (B : HopDFA Q₂ α)
    (htrim : M.IsTrim)
    (hred : ∀ x y : Q₁, nerodeEquiv M x y → x = y)
    (hlang : B.lang = M.lang) :
    Fintype.card Q₁ ≤ Fintype.card Q₂ := by
  classical
  let reachWord : Q₁ → List α := fun x => Classical.choose (htrim x)
  have hreach : ∀ x : Q₁, M.eval (reachWord x) = x :=
    fun x => Classical.choose_spec (htrim x)
  let f : Q₁ → Q₂ := fun x => B.eval (reachWord x)
  have hinj : Function.Injective f := by
    intro x y hxy
    apply hred
    intro u
    have h1 : M.acceptsFrom x u ↔ M.accepts (reachWord x ++ u) := by
      rw [HopDFA.accepts, HopDFA.acceptsFrom_append, ← HopDFA.eval, hreach x]
    have h2 : M.acceptsFrom y u ↔ M.accepts (reachWord y ++ u) := by
      rw [HopDFA.accepts, HopDFA.acceptsFrom_append, ← HopDFA.eval, hreach y]
    have hB1 : B.accepts (reachWord x ++ u) ↔ M.accepts (reachWord x ++ u) := by
      have := Set.ext_iff.mp hlang (reachWord x ++ u)
      simpa only [HopDFA.mem_lang_iff] using this
    have hB2 : B.accepts (reachWord y ++ u) ↔ M.accepts (reachWord y ++ u) := by
      have := Set.ext_iff.mp hlang (reachWord y ++ u)
      simpa only [HopDFA.mem_lang_iff] using this
    have hBeq : B.accepts (reachWord x ++ u) ↔ B.accepts (reachWord y ++ u) := by
      unfold HopDFA.accepts
      rw [HopDFA.acceptsFrom_append, HopDFA.acceptsFrom_append]
      change B.acceptsFrom (f x) u ↔ B.acceptsFrom (f y) u
      rw [hxy]
    exact h1.trans (hB1.symm.trans (hBeq.trans (hB2.trans h2.symm)))
  exact Fintype.card_le_of_injective f hinj

/-- Any two trim reduced DFAs recognizing the same language are isomorphic (`DFAIso`). -/
theorem trim_reduced_unique_iso {Q₁ Q₂ : Type*} [Fintype Q₁] [Fintype Q₂]
    (M : HopDFA Q₁ α) (B : HopDFA Q₂ α)
    (htrimM : M.IsTrim)
    (hredM : ∀ x y : Q₁, nerodeEquiv M x y → x = y)
    (hlang : B.lang = M.lang)
    (hcard : Fintype.card Q₂ ≤ Fintype.card Q₁) :
    Nonempty (DFAIso M B) := by
  classical
  let reachWord : Q₁ → List α := fun x => Classical.choose (htrimM x)
  have hreach : ∀ x : Q₁, M.eval (reachWord x) = x :=
    fun x => Classical.choose_spec (htrimM x)
  let f : Q₁ → Q₂ := fun x => B.eval (reachWord x)
  have hacc_agree : ∀ (x : Q₁) (u : List α), B.acceptsFrom (f x) u ↔ M.acceptsFrom x u := by
    intro x u
    have hB : B.accepts (reachWord x ++ u) ↔ M.accepts (reachWord x ++ u) := by
      have := Set.ext_iff.mp hlang (reachWord x ++ u)
      simpa only [HopDFA.mem_lang_iff] using this
    have h1 : B.acceptsFrom (f x) u ↔ B.accepts (reachWord x ++ u) := by
      unfold HopDFA.accepts
      rw [HopDFA.acceptsFrom_append]
      rfl
    have h2 : M.acceptsFrom x u ↔ M.accepts (reachWord x ++ u) := by
      unfold HopDFA.accepts
      rw [HopDFA.acceptsFrom_append]
      change M.acceptsFrom x u ↔ M.acceptsFrom (M.eval (reachWord x)) u
      rw [hreach x]
    exact h1.trans (hB.trans h2.symm)
  have hinj : Function.Injective f := by
    intro x y hxy
    apply hredM
    intro u
    exact (hacc_agree x u).symm.trans (by rw [hxy]; exact hacc_agree y u)
  have hcard_eq : Fintype.card Q₁ = Fintype.card Q₂ :=
    le_antisymm (Fintype.card_le_of_injective f hinj) hcard
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, hcard_eq⟩
  have hredB : ∀ p q : Q₂, nerodeEquiv B p q → p = q := by
    intro p q hpq
    obtain ⟨x, rfl⟩ := hbij.2 p
    obtain ⟨y, rfl⟩ := hbij.2 q
    have hxy : x = y := hredM x y (fun u =>
      (hacc_agree x u).symm.trans ((hpq u).trans (hacc_agree y u)))
    rw [hxy]
  refine ⟨{
    toEquiv := Equiv.ofBijective f hbij
    map_start := by
      apply hredB
      intro u
      have h1 := hacc_agree M.start u
      have hB : B.accepts u ↔ M.accepts u := by
        have := Set.ext_iff.mp hlang u
        simpa only [HopDFA.mem_lang_iff] using this
      exact h1.trans hB.symm
    map_step := fun x a => by
      apply hredB
      intro u
      have h1 := hacc_agree (M.step x a) u
      have h2 := hacc_agree x (a :: u)
      simpa only [Equiv.ofBijective_apply, HopDFA.acceptsFrom_cons] using h1.trans h2.symm
    map_accept := fun x => Bool.eq_iff_iff.mpr (hacc_agree x [])
  }⟩

/-- **Minimality of `minimalDFA A`:** every finite DFA recognizing `A.lang` has at least as many
states as `minimalDFA A`. -/
theorem minimalDFA_card_le [Fintype α] {Q' : Type*} [Fintype Q']
    (A : HopDFA Q α) (B : HopDFA Q' α) (hlang : B.lang = A.lang) :
    Fintype.card (MinimalState A) ≤ Fintype.card Q' :=
  trim_reduced_card_le (minimalDFA A) B (minimalDFA_isTrim A)
    (fun _ _ h => minimalDFA_no_distinct_nerode A h) (hlang.trans (minimalDFA_lang A).symm)

/-- **Uniqueness up to Isomorphism:** every finite DFA recognizing `A.lang` with state count
`≤ |MinimalState A|` is isomorphic to `minimalDFA A`. -/
theorem minimalDFA_unique_iso [Fintype α] {Q' : Type*} [Fintype Q']
    (A : HopDFA Q α) (B : HopDFA Q' α)
    (hlang : B.lang = A.lang)
    (hcard : Fintype.card Q' ≤ Fintype.card (MinimalState A)) :
    Nonempty (DFAIso (minimalDFA A) B) :=
  trim_reduced_unique_iso (minimalDFA A) B (minimalDFA_isTrim A)
    (fun _ _ h => minimalDFA_no_distinct_nerode A h)
    (hlang.trans (minimalDFA_lang A).symm) hcard

/-- **Myhill–Nerode Minimal DFA Existence & Uniqueness Capstone:**
For every finite DFA `A`, `minimalDFA A` recognizes `A.lang`, is trim, has no more states than
`A`, has the minimum state count among all finite DFAs recognizing `A.lang`, and is unique up to
DFA isomorphism. -/
theorem minimal_dfa_existence_and_uniqueness [Fintype α] (A : HopDFA Q α) :
    (minimalDFA A).lang = A.lang ∧
    (minimalDFA A).IsTrim ∧
    Fintype.card (MinimalState A) ≤ Fintype.card Q ∧
    (∀ (Q' : Type) [Fintype Q'] (B : HopDFA Q' α),
      B.lang = A.lang → Fintype.card (MinimalState A) ≤ Fintype.card Q') ∧
    (∀ (Q' : Type) [Fintype Q'] (B : HopDFA Q' α),
      B.lang = A.lang → Fintype.card Q' ≤ Fintype.card (MinimalState A) →
      Nonempty (DFAIso (minimalDFA A) B)) := by
  refine ⟨minimalDFA_lang A, minimalDFA_isTrim A, ?_, ?_, ?_⟩
  · calc Fintype.card (MinimalState A)
        = (nerodePartition A.trim).blocks.card := Fintype.card_coe _
      _ ≤ Fintype.card {q : Q // q ∈ A.reachableStates} := (nerodePartition A.trim).card_blocks_le
      _ ≤ Fintype.card Q := A.trim_card_le
  · intro Q' _ B hlang
    exact minimalDFA_card_le A B hlang
  · intro Q' _ B hlang hcard
    exact minimalDFA_unique_iso A B hlang hcard

end QuotientAndMinimalDFA

end PNP.Hop71PartitionRefinementCore
