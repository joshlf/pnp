/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SchmitzZ19PRVASSModelCore
import Mathlib.Data.Nat.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Weakly Approximated Strictly Monotone Relations, Gödel Encoding, and Figure 1 Gadgets

This module formalizes the relational core and Figure 1 gadget specifications of Sylvain Schmitz
and Georg Zetzsche, *"Coverability Is Undecidable in One-Dimensional Pushdown Vector Addition
Systems with Resets"* (*13th RP 2019*, LNCS 11674, pp. 193–201,
`doi:10.1007/978-3-030-30806-3_15`, full version `arXiv:1906.07069v1`, Sections 3.1–3.2 and
Appendix A).

## Main Components

1. **Binary Relations on `ℕ`, Composition, and Weak Closures (`NatRel`, `relCompList`,
   `weakFwd`, `weakBwd`):**
   Forward weak closure `R^→ = { (m, n) | ∃ n' ≥ n, (m, n') ∈ R }` and backward weak closure
   `R^← = { (m, n) | ∃ m' ≥ m, (m', n) ∈ R }`, together with list composition and inclusion
   properties (including the empty-sequence `ℓ = 0` boundary case).
2. **Strict Monotonicity, Lemma 3, and Proposition 2 (`StrictlyMonotone`,
   `lemma3_weak_comparison`, `proposition2_weak_sandwich`):**
   Complete pure-`ℕ` proofs of Appendix A Lemma 3 and Proposition 2 showing that for any
   finite sequence `R₁, ..., R_ℓ ⊆ ℕ × ℕ` of strictly monotone relations,
   `R₁ ⋯ R_ℓ = R₁^→ ⋯ R_ℓ^→ ∩ R₁^← ⋯ R_ℓ^←`, plus an explicit counterexample proving that weak
   (non-strict) monotonicity is insufficient.
3. **Encoded Arithmetic Operations (`relMul`, `relDiv`, `relTest`, `DeltaOp`, `relOfOp`):**
   Strict monotonicity of multiplication by `f ≥ 1`, division by `f ≥ 1`, and non-divisibility
   tests modulo `f`, exact weak-relation characterizations matching the Figure 1 gadgets,
   non-divisibility remainder decomposition for `f ≥ 2`, and non-monotonicity of `f = 0`.
4. **Gödel Encoding of Two Counters (`godel2`, `drainWord`):**
   Pure-`ℕ` encoding `(c0, c1) ↦ 2^c0 * 3^c1`, divisibility characterizations modulo `2` and
   `3`, exact correspondence with `relOfOp` for all six operations in `Δ`, and the exact
   counter-draining word reducing `2^c0 * 3^c1` to `1`.
5. **Stack Encoding and All Six Figure 1 Gadgets (`mkStack`, `fwdGadgetSys_eq1`,
   `bwdGadgetSys_eq2`, `reset_necessity_counterexample`):**
   Nine-symbol stack alphabet `Γ = {⊥, #, a} ∪ Δ`, exact characterizations of all six
   Figure 1 gadgets `M_f, M̄_f, D_f, D̄_f, T_f, T̄_f` (`f ∈ {2, 3}`) proving Equations `(1)` and
   `(2)` under the `k = 0` counter invariant, plus a concrete counter-leak witness showing that
   the final `reset` instruction cannot be omitted.
-/

set_option autoImplicit false

namespace PNP.SchmitzZ19WeakMonotoneRelationsCore

open PNP.SchmitzZ19PRVASSModelCore

/-! ## Section 1: Binary Relations on `ℕ`, Composition, and Weak Closures -/

/-- A binary relation on natural numbers `R ⊆ ℕ × ℕ`. -/
abbrev NatRel : Type := ℕ → ℕ → Prop

/-- The identity relation on `ℕ`. -/
def relId : NatRel := fun m n => m = n

/-- Sequential composition `R ∘ S` of two relations on `ℕ`: `(m, n) ∈ R S` iff there exists
an intermediate value `k` with `R m k` and `S k n`. -/
def relComp (R S : NatRel) : NatRel := fun m n => ∃ k, R m k ∧ S k n

/-- Sequential composition of a finite list of relations `R₁, ..., R_ℓ`, with the empty list
evaluating to `relId`. -/
def relCompList : List NatRel → NatRel
  | [] => relId
  | R :: Rs => relComp R (relCompList Rs)

/-- Empty composition is equality (`relId`). -/
@[simp] theorem relCompList_nil (m n : ℕ) : relCompList [] m n ↔ m = n := Iff.rfl

/-- Unfolding `relCompList` on a cons list. -/
@[simp] theorem relCompList_cons (R : NatRel) (Rs : List NatRel) (m n : ℕ) :
    relCompList (R :: Rs) m n ↔ ∃ k, R m k ∧ relCompList Rs k n := Iff.rfl

/-- Composition of a singleton list `[R]` is equivalent to `R`. -/
@[simp] theorem relCompList_singleton (R : NatRel) (m n : ℕ) :
    relCompList [R] m n ↔ R m n := by
  constructor
  · rintro ⟨k, hRk, rfl⟩
    exact hRk
  · intro hR
    exact ⟨n, hR, rfl⟩

/-- List relation composition is associative with respect to list append. -/
theorem relCompList_append (Rs Ss : List NatRel) (m n : ℕ) :
    relCompList (Rs ++ Ss) m n ↔ ∃ k, relCompList Rs m k ∧ relCompList Ss k n := by
  induction Rs generalizing m with
  | nil =>
    simp only [List.nil_append, relCompList_nil]
    constructor
    · intro h
      exact ⟨m, rfl, h⟩
    · rintro ⟨_, rfl, h⟩
      exact h
  | cons R Rs ih =>
    simp only [List.cons_append, relCompList_cons]
    constructor
    · rintro ⟨j, hRj, hrest⟩
      obtain ⟨k, hRs, hSs⟩ := (ih j).mp hrest
      exact ⟨k, ⟨j, hRj, hRs⟩, hSs⟩
    · rintro ⟨k, ⟨j, hRj, hRs⟩, hSs⟩
      exact ⟨j, hRj, (ih j).mpr ⟨k, hRs, hSs⟩⟩

/-- Appending a single relation on the right decomposes via an intermediate value. -/
theorem relCompList_concat (Rs : List NatRel) (S : NatRel) (m n : ℕ) :
    relCompList (Rs ++ [S]) m n ↔ ∃ k, relCompList Rs m k ∧ S k n := by
  rw [relCompList_append]
  simp only [relCompList_singleton]

/-- Weak forward closure `R^→`: `(m, n) ∈ R^→` iff there exists `n' ≥ n` with `(m, n') ∈ R`. -/
def weakFwd (R : NatRel) : NatRel := fun m n => ∃ n', n ≤ n' ∧ R m n'

/-- Weak backward closure `R^←`: `(m, n) ∈ R^←` iff there exists `m' ≥ m` with `(m', n) ∈ R`. -/
def weakBwd (R : NatRel) : NatRel := fun m n => ∃ m', m ≤ m' ∧ R m' n

/-- Every relation is contained in its weak forward closure (`R ⊆ R^→`). -/
theorem subset_weakFwd {R : NatRel} {m n : ℕ} (h : R m n) : weakFwd R m n :=
  ⟨n, le_refl n, h⟩

/-- Every relation is contained in its weak backward closure (`R ⊆ R^←`). -/
theorem subset_weakBwd {R : NatRel} {m n : ℕ} (h : R m n) : weakBwd R m n :=
  ⟨m, le_refl m, h⟩

/-- `weakFwd R` is downward-closed in its right argument. -/
theorem weakFwd_anti_right {R : NatRel} {m n n' : ℕ} (h : weakFwd R m n) (hle : n' ≤ n) :
    weakFwd R m n' := by
  obtain ⟨k, hnk, hR⟩ := h
  exact ⟨k, le_trans hle hnk, hR⟩

/-- `weakBwd R` is downward-closed in its left argument. -/
theorem weakBwd_anti_left {R : NatRel} {m m' n : ℕ} (h : weakBwd R m n) (hle : m' ≤ m) :
    weakBwd R m' n := by
  obtain ⟨k, hmk, hR⟩ := h
  exact ⟨k, le_trans hle hmk, hR⟩

/-- Exact composition is included in the composition of weak forward closures. -/
theorem relCompList_subset_weakFwd {Rs : List NatRel} {m n : ℕ}
    (h : relCompList Rs m n) : relCompList (Rs.map weakFwd) m n := by
  induction Rs generalizing m with
  | nil => exact h
  | cons R Rs ih =>
    obtain ⟨k, hRk, hrest⟩ := h
    exact ⟨k, subset_weakFwd hRk, ih hrest⟩

/-- Exact composition is included in the composition of weak backward closures. -/
theorem relCompList_subset_weakBwd {Rs : List NatRel} {m n : ℕ}
    (h : relCompList Rs m n) : relCompList (Rs.map weakBwd) m n := by
  induction Rs generalizing m with
  | nil => exact h
  | cons R Rs ih =>
    obtain ⟨k, hRk, hrest⟩ := h
    exact ⟨k, subset_weakBwd hRk, ih hrest⟩

/-! ## Section 2: Strict Monotonicity, Lemma 3, and Proposition 2 -/

/-- A relation `R ⊆ ℕ × ℕ` is strictly monotone if whenever `(m, n) ∈ R` and `(m', n') ∈ R`,
we have `m < m' ↔ n < n'` (Section 3.1 of Schmitz and Zetzsche, 2019). -/
def StrictlyMonotone (R : NatRel) : Prop :=
  ∀ m n m' n', R m n → R m' n' → (m < m' ↔ n < n')

/-- Every strictly monotone relation is right-unique (a partial function). -/
theorem strictlyMonotone_functional {R : NatRel} (hR : StrictlyMonotone R)
    {m n n' : ℕ} (h₁ : R m n) (h₂ : R m n') : n = n' := by
  rcases lt_trichotomy n n' with hlt | heq | hgt
  · have : m < m := (hR m n m n' h₁ h₂).mpr hlt
    omega
  · exact heq
  · have : m < m := (hR m n' m n h₂ h₁).mpr hgt
    omega

/-- Every strictly monotone relation is left-unique (injective). -/
theorem strictlyMonotone_injective {R : NatRel} (hR : StrictlyMonotone R)
    {m m' n : ℕ} (h₁ : R m n) (h₂ : R m' n) : m = m' := by
  rcases lt_trichotomy m m' with hlt | heq | hgt
  · have : n < n := (hR m n m' n h₁ h₂).mp hlt
    omega
  · exact heq
  · have : n < n := (hR m' n m n h₂ h₁).mp hgt
    omega

/-- Non-strict order preservation for strictly monotone relations: `m ≤ m' ↔ n ≤ n'`. -/
theorem strictlyMonotone_le_iff {R : NatRel} (hR : StrictlyMonotone R)
    {m n m' n' : ℕ} (h₁ : R m n) (h₂ : R m' n') : m ≤ m' ↔ n ≤ n' := by
  constructor
  · intro hle
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · rw [strictlyMonotone_functional hR h₁ h₂]
    · exact le_of_lt ((hR m n m' n' h₁ h₂).mp hlt)
  · intro hle
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · rw [strictlyMonotone_injective hR h₁ h₂]
    · exact le_of_lt ((hR m n m' n' h₁ h₂).mpr hlt)

/-- The identity relation `relId` is strictly monotone. -/
theorem strictlyMonotone_relId : StrictlyMonotone relId := by
  intro m n m' n' h₁ h₂
  subst h₁
  subst h₂
  exact Iff.rfl

/-- Composition of two strictly monotone relations is strictly monotone. -/
theorem strictlyMonotone_relComp {R S : NatRel}
    (hR : StrictlyMonotone R) (hS : StrictlyMonotone S) :
    StrictlyMonotone (relComp R S) := by
  intro m n m' n' ⟨k, hRk, hSk⟩ ⟨k', hRk', hSk'⟩
  exact (hR m k m' k' hRk hRk').trans (hS k n k' n' hSk hSk')

/-- Composition of any finite list of strictly monotone relations is strictly monotone. -/
theorem strictlyMonotone_relCompList {Rs : List NatRel}
    (hRs : ∀ R ∈ Rs, StrictlyMonotone R) : StrictlyMonotone (relCompList Rs) := by
  induction Rs with
  | nil => exact strictlyMonotone_relId
  | cons R Rs ih =>
    exact strictlyMonotone_relComp
      (hRs R (List.mem_cons_self ..))
      (ih (fun S hS => hRs S (List.mem_cons_of_mem _ hS)))

/-- **Lemma 3 (base case `ℓ = 1`, strict inequality):** for strictly monotone `R`, if
`(m, n) ∈ R^→`, `(m', n') ∈ R^←`, and `n' < n`, then `m' < m`. -/
theorem lemma3_single_lt {R : NatRel} (hR : StrictlyMonotone R)
    {m n m' n' : ℕ} (hfwd : weakFwd R m n) (hbwd : weakBwd R m' n') (hlt : n' < n) :
    m' < m := by
  obtain ⟨nt, hnt, hR1⟩ := hfwd
  obtain ⟨mt, hmt, hR2⟩ := hbwd
  have hnt_lt : n' < nt := lt_of_lt_of_le hlt hnt
  have hmt_lt : mt < m := (hR mt n' m nt hR2 hR1).mpr hnt_lt
  exact lt_of_le_of_lt hmt hmt_lt

/-- **Lemma 3 (base case `ℓ = 1`, non-strict inequality):** for strictly monotone `R`, if
`(m, n) ∈ R^→`, `(m', n') ∈ R^←`, and `n' ≤ n`, then `m' ≤ m`. -/
theorem lemma3_single_le {R : NatRel} (hR : StrictlyMonotone R)
    {m n m' n' : ℕ} (hfwd : weakFwd R m n) (hbwd : weakBwd R m' n') (hle : n' ≤ n) :
    m' ≤ m := by
  obtain ⟨nt, hnt, hR1⟩ := hfwd
  obtain ⟨mt, hmt, hR2⟩ := hbwd
  have hnt_le : n' ≤ nt := le_trans hle hnt
  have hmt_le : mt ≤ m := (strictlyMonotone_le_iff hR hR2 hR1).mpr hnt_le
  exact le_trans hmt hmt_le

/-- **Lemma 3 (Appendix A of Schmitz and Zetzsche, 2019):** if `R₁, ..., R_ℓ ⊆ ℕ × ℕ` are
strictly monotone (including `ℓ = 0`), `(m, n) ∈ R₁^→ ⋯ R_ℓ^→`, and
`(m', n') ∈ R₁^← ⋯ R_ℓ^←`, then `n' ≤ n → m' ≤ m` and `n' < n → m' < m`. -/
theorem lemma3_weak_comparison {Rs : List NatRel}
    (hRs : ∀ R ∈ Rs, StrictlyMonotone R)
    {m n m' n' : ℕ}
    (hfwd : relCompList (Rs.map weakFwd) m n)
    (hbwd : relCompList (Rs.map weakBwd) m' n') :
    (n' ≤ n → m' ≤ m) ∧ (n' < n → m' < m) := by
  induction Rs generalizing m m' with
  | nil =>
    simp only [List.map_nil, relCompList_nil] at hfwd hbwd
    subst hfwd
    subst hbwd
    exact ⟨id, id⟩
  | cons R Rs ih =>
    have hR : StrictlyMonotone R := hRs R (List.mem_cons_self ..)
    have htail : ∀ S ∈ Rs, StrictlyMonotone S :=
      fun S hS => hRs S (List.mem_cons_of_mem _ hS)
    simp only [List.map_cons, relCompList_cons] at hfwd hbwd
    obtain ⟨k, hRk, hfwd_tail⟩ := hfwd
    obtain ⟨k', hRk', hbwd_tail⟩ := hbwd
    obtain ⟨ih_le, ih_lt⟩ := ih htail hfwd_tail hbwd_tail
    exact ⟨fun hle => lemma3_single_le hR hRk hRk' (ih_le hle),
      fun hlt => lemma3_single_lt hR hRk hRk' (ih_lt hlt)⟩

/-- Non-strict projection of Lemma 3. -/
theorem lemma3_le {Rs : List NatRel} (hRs : ∀ R ∈ Rs, StrictlyMonotone R)
    {m n m' n' : ℕ}
    (hfwd : relCompList (Rs.map weakFwd) m n)
    (hbwd : relCompList (Rs.map weakBwd) m' n')
    (hle : n' ≤ n) : m' ≤ m :=
  (lemma3_weak_comparison hRs hfwd hbwd).1 hle

/-- Strict projection of Lemma 3. -/
theorem lemma3_lt {Rs : List NatRel} (hRs : ∀ R ∈ Rs, StrictlyMonotone R)
    {m n m' n' : ℕ}
    (hfwd : relCompList (Rs.map weakFwd) m n)
    (hbwd : relCompList (Rs.map weakBwd) m' n')
    (hlt : n' < n) : m' < m :=
  (lemma3_weak_comparison hRs hfwd hbwd).2 hlt

/-- **Proposition 2 (Section 3.1 and Appendix A of Schmitz and Zetzsche, 2019):**
for any finite list `R₁, ..., R_ℓ ⊆ ℕ × ℕ` of strictly monotone relations (including the
empty list `ℓ = 0`), the exact composition equals the intersection of the weak forward and
weak backward compositions:
`R₁ ⋯ R_ℓ = (R₁^→ ⋯ R_ℓ^→) ∩ (R₁^← ⋯ R_ℓ^←)`. -/
theorem proposition2_weak_sandwich {Rs : List NatRel}
    (hRs : ∀ R ∈ Rs, StrictlyMonotone R) (m n : ℕ) :
    relCompList Rs m n ↔
      relCompList (Rs.map weakFwd) m n ∧ relCompList (Rs.map weakBwd) m n := by
  constructor
  · intro h
    exact ⟨relCompList_subset_weakFwd h, relCompList_subset_weakBwd h⟩
  · rintro ⟨hfwd, hbwd⟩
    induction Rs generalizing m with
    | nil =>
      exact hfwd
    | cons R Rs ih =>
      have hR : StrictlyMonotone R := hRs R (List.mem_cons_self ..)
      have htail : ∀ S ∈ Rs, StrictlyMonotone S :=
        fun S hS => hRs S (List.mem_cons_of_mem _ hS)
      simp only [List.map_cons, relCompList_cons] at hfwd hbwd
      obtain ⟨p, hpR, hpfwd⟩ := hfwd
      obtain ⟨q, hqR, hqbwd⟩ := hbwd
      obtain ⟨pt, hple, hRmp⟩ := hpR
      have hqp : q ≤ p := lemma3_le htail hpfwd hqbwd (le_refl n)
      have hptq : pt ≤ q := by
        by_contra hnot
        have hlt : q < pt := Nat.lt_of_not_ge hnot
        have hcontra : m < m := lemma3_single_lt hR (subset_weakFwd hRmp) hqR hlt
        omega
      have hp_eq_pt : p = pt := by omega
      have hq_eq_p : q = p := by omega
      subst hp_eq_pt
      subst hq_eq_p
      exact ⟨q, hRmp, ih htail q hpfwd hqbwd⟩

/-- Set-theoretic formulation of Proposition 2. -/
theorem proposition2_weak_sandwich_set {Rs : List NatRel}
    (hRs : ∀ R ∈ Rs, StrictlyMonotone R) :
    ({ p : ℕ × ℕ | relCompList Rs p.1 p.2 } : Set (ℕ × ℕ)) =
      { p : ℕ × ℕ | relCompList (Rs.map weakFwd) p.1 p.2 } ∩
      { p : ℕ × ℕ | relCompList (Rs.map weakBwd) p.1 p.2 } := by
  ext ⟨m, n⟩
  exact proposition2_weak_sandwich hRs m n

/-- Explicit `ℓ = 0` empty-sequence specialization of Proposition 2. -/
theorem proposition2_empty (m n : ℕ) :
    relCompList [] m n ↔
      relCompList (([] : List NatRel).map weakFwd) m n ∧
      relCompList (([] : List NatRel).map weakBwd) m n :=
  proposition2_weak_sandwich (fun _ h => by cases h) m n

/-- Weak (non-strict) monotonicity of a relation `R ⊆ ℕ × ℕ`. -/
def WeaklyMonotone (R : NatRel) : Prop :=
  ∀ m n m' n', R m n → R m' n' → m ≤ m' → n ≤ n'

/-- First counterexample relation `R_A = {(0, 1), (1, 1), (2, 2)}` (weakly but not strictly
monotone). -/
def counterexRelA : NatRel :=
  fun m n => (m = 0 ∧ n = 1) ∨ (m = 1 ∧ n = 1) ∨ (m = 2 ∧ n = 2)

/-- Second counterexample relation `R_B = {(0, 0), (2, 0)}` (weakly but not strictly
monotone). -/
def counterexRelB : NatRel :=
  fun m n => (m = 0 ∧ n = 0) ∨ (m = 2 ∧ n = 0)

/-- `counterexRelA` is weakly monotone. -/
theorem weaklyMonotone_counterexRelA : WeaklyMonotone counterexRelA := by
  intro m n m' n' h₁ h₂ hle
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- `counterexRelB` is weakly monotone. -/
theorem weaklyMonotone_counterexRelB : WeaklyMonotone counterexRelB := by
  intro m n m' n' h₁ h₂ _
  rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega

/-- `counterexRelA` fails strict monotonicity because `(0, 1)` and `(1, 1)` both belong to it. -/
theorem not_strictlyMonotone_counterexRelA : ¬ StrictlyMonotone counterexRelA := by
  intro h
  have hlt : (1 : ℕ) < 1 :=
    (h 0 1 1 1 (Or.inl ⟨rfl, rfl⟩) (Or.inr (Or.inl ⟨rfl, rfl⟩))).mp (by omega)
  omega

/-- Strict monotonicity is necessary for Proposition 2: `(0, 0)` lies in
`(R_A^→ R_B^→) ∩ (R_A^← R_B^←)` yet `(0, 0) ∉ R_A R_B`. -/
theorem counterexample_weak_monotone_breaks_proposition2 :
    WeaklyMonotone counterexRelA ∧ WeaklyMonotone counterexRelB ∧
      relCompList ([counterexRelA, counterexRelB].map weakFwd) 0 0 ∧
      relCompList ([counterexRelA, counterexRelB].map weakBwd) 0 0 ∧
      ¬ relCompList [counterexRelA, counterexRelB] 0 0 := by
  refine ⟨weaklyMonotone_counterexRelA, weaklyMonotone_counterexRelB, ?_, ?_, ?_⟩
  · refine ⟨0, ⟨1, by omega, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
    exact (relCompList_singleton _ _ _).mpr ⟨0, le_refl 0, Or.inl ⟨rfl, rfl⟩⟩
  · refine ⟨2, ⟨2, by omega, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩, ?_⟩
    exact (relCompList_singleton _ _ _).mpr ⟨2, le_refl 2, Or.inr ⟨rfl, rfl⟩⟩
  · rintro ⟨k, hA, hB⟩
    rw [relCompList_singleton] at hB
    rcases hA with ⟨_, rfl⟩ | ⟨h01, _⟩ | ⟨h02, _⟩
    · rcases hB with ⟨h10, _⟩ | ⟨h12, _⟩ <;> omega
    · omega
    · omega

/-! ## Section 3: Encoded Arithmetic Relations `R_{m_f}`, `R_{d_f}`, `R_{t_f}` -/

/-- Graph of multiplication by `f`: `R_{m_f} = { (n, f * n) | n ∈ ℕ }`. -/
def relMul (f : ℕ) : NatRel := fun m n => n = f * m

/-- Graph of exact division by `f`: `R_{d_f} = { (f * n, n) | n ∈ ℕ }`. -/
def relDiv (f : ℕ) : NatRel := fun m n => m = f * n

/-- Graph of the non-divisibility test modulo `f`:
`R_{t_f} = { (n, n) | n % f ≠ 0 }`. -/
def relTest (f : ℕ) : NatRel := fun m n => m = n ∧ m % f ≠ 0

/-- For every `f ≥ 1`, `relMul f` is strictly monotone. -/
theorem strictlyMonotone_relMul {f : ℕ} (hf : 1 ≤ f) : StrictlyMonotone (relMul f) := by
  intro m n m' n' h₁ h₂
  unfold relMul at h₁ h₂
  subst h₁
  subst h₂
  constructor
  · intro hlt
    exact Nat.mul_lt_mul_of_pos_left hlt (by omega)
  · intro hlt
    exact Nat.lt_of_mul_lt_mul_left hlt

/-- For every `f ≥ 1`, `relDiv f` is strictly monotone. -/
theorem strictlyMonotone_relDiv {f : ℕ} (hf : 1 ≤ f) : StrictlyMonotone (relDiv f) := by
  intro m n m' n' h₁ h₂
  unfold relDiv at h₁ h₂
  subst h₁
  subst h₂
  constructor
  · intro hlt
    exact Nat.lt_of_mul_lt_mul_left hlt
  · intro hlt
    exact Nat.mul_lt_mul_of_pos_left hlt (by omega)

/-- For every `f : ℕ`, `relTest f` is strictly monotone. -/
theorem strictlyMonotone_relTest (f : ℕ) : StrictlyMonotone (relTest f) := by
  intro m n m' n' h₁ h₂
  unfold relTest at h₁ h₂
  rw [← h₁.1, ← h₂.1]

/-- Multiplication by `0` fails strict monotonicity (`(0, 0)` and `(1, 0)` both belong to
`relMul 0`). -/
theorem not_strictlyMonotone_relMul_zero : ¬ StrictlyMonotone (relMul 0) := by
  intro h
  have hlt : (0 : ℕ) < 0 := (h 0 0 1 0 rfl rfl).mp (by omega)
  omega

/-- Explicit characterization of `weakFwd (relMul f)`: `(m, n) ∈ R_{m_f}^→ ↔ n ≤ f * m`. -/
theorem weakFwd_relMul_iff (f m n : ℕ) :
    weakFwd (relMul f) m n ↔ n ≤ f * m := by
  constructor
  · rintro ⟨nt, hle, hmul⟩
    unfold relMul at hmul
    omega
  · intro hle
    exact ⟨f * m, hle, rfl⟩

/-- Explicit characterization of `weakBwd (relMul f)`:
`(n, m) ∈ R_{m_f}^← ↔ ∃ q, m = f * q ∧ n ≤ q`. -/
theorem weakBwd_relMul_iff (f n m : ℕ) :
    weakBwd (relMul f) n m ↔ ∃ q, m = f * q ∧ n ≤ q := by
  constructor
  · rintro ⟨q, hnq, hmul⟩
    exact ⟨q, hmul, hnq⟩
  · rintro ⟨q, hmul, hnq⟩
    exact ⟨q, hnq, hmul⟩

/-- Explicit characterization of `weakFwd (relDiv f)`:
`(m, n) ∈ R_{d_f}^→ ↔ ∃ q, m = f * q ∧ n ≤ q`. -/
theorem weakFwd_relDiv_iff (f m n : ℕ) :
    weakFwd (relDiv f) m n ↔ ∃ q, m = f * q ∧ n ≤ q := by
  constructor
  · rintro ⟨q, hnq, hdiv⟩
    exact ⟨q, hdiv, hnq⟩
  · rintro ⟨q, hdiv, hnq⟩
    exact ⟨q, hnq, hdiv⟩

/-- Explicit characterization of `weakBwd (relDiv f)`: `(n, m) ∈ R_{d_f}^← ↔ n ≤ f * m`. -/
theorem weakBwd_relDiv_iff (f n m : ℕ) :
    weakBwd (relDiv f) n m ↔ n ≤ f * m := by
  constructor
  · rintro ⟨nt, hle, hdiv⟩
    unfold relDiv at hdiv
    omega
  · intro hle
    exact ⟨f * m, hle, rfl⟩

/-- Explicit characterization of `weakFwd (relTest f)`:
`(m, n) ∈ R_{t_f}^→ ↔ m % f ≠ 0 ∧ n ≤ m`. -/
theorem weakFwd_relTest_iff (f m n : ℕ) :
    weakFwd (relTest f) m n ↔ m % f ≠ 0 ∧ n ≤ m := by
  constructor
  · rintro ⟨nt, hle, rfl, hmod⟩
    exact ⟨hmod, hle⟩
  · rintro ⟨hmod, hle⟩
    exact ⟨m, hle, rfl, hmod⟩

/-- Explicit characterization of `weakBwd (relTest f)`:
`(n, m) ∈ R_{t_f}^← ↔ m % f ≠ 0 ∧ n ≤ m`. -/
theorem weakBwd_relTest_iff (f n m : ℕ) :
    weakBwd (relTest f) n m ↔ m % f ≠ 0 ∧ n ≤ m := by
  constructor
  · rintro ⟨mt, hle, rfl, hmod⟩
    exact ⟨hmod, hle⟩
  · rintro ⟨hmod, hle⟩
    exact ⟨m, hle, rfl, hmod⟩

/-- Remainder characterization of non-divisibility modulo `f ≥ 2`, matching the `1 ≤ g < f`
branching actions in the divisibility-test gadgets `T_f` and `T̄_f`. -/
theorem mod_ne_zero_iff_exists_div_rem {f m : ℕ} (hf : 2 ≤ f) :
    m % f ≠ 0 ↔ ∃ q g, 1 ≤ g ∧ g < f ∧ m = q * f + g := by
  constructor
  · intro hmod
    have hlt : m % f < f := Nat.mod_lt m (by omega)
    refine ⟨m / f, m % f, by omega, hlt, ?_⟩
    have hdiv := Nat.div_add_mod m f
    linarith [Nat.mul_comm f (m / f)]
  · rintro ⟨q, g, hg1, hgf, rfl⟩
    have hrem : (q * f + g) % f = g := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hgf]
    omega

/-! ## Section 4: Instruction Alphabet `Δ` and Gödel Encoding `2^c0 * 3^c1` -/

/-- Prime counter factor `f ∈ {2, 3}` corresponding to the two counters of a Minsky machine. -/
inductive CounterFactor : Type
  | two
  | three
  deriving DecidableEq, Repr

/-- Natural-number value `2` or `3` of a `CounterFactor`. -/
def CounterFactor.val : CounterFactor → ℕ
  | .two => 2
  | .three => 3

/-- Every `CounterFactor` has value at least `2`. -/
theorem CounterFactor.two_le (f : CounterFactor) : 2 ≤ f.val := by
  cases f <;> decide

/-- Encoded two-counter operation alphabet `Δ = { m_f, d_f, t_f | f ∈ {2, 3} }`. -/
inductive DeltaOp : Type
  | mul (f : CounterFactor)
  | div (f : CounterFactor)
  | test (f : CounterFactor)
  deriving DecidableEq, Repr

/-- Exact binary relation `R_x ⊆ ℕ × ℕ` denoted by an operation `x ∈ Δ`. -/
def relOfOp : DeltaOp → NatRel
  | .mul f => relMul f.val
  | .div f => relDiv f.val
  | .test f => relTest f.val

/-- Every operation `x ∈ Δ` denotes a strictly monotone relation `R_x`. -/
theorem strictlyMonotone_relOfOp (x : DeltaOp) : StrictlyMonotone (relOfOp x) := by
  cases x with
  | mul f => exact strictlyMonotone_relMul (by have := f.two_le; omega)
  | div f => exact strictlyMonotone_relDiv (by have := f.two_le; omega)
  | test f => exact strictlyMonotone_relTest f.val

/-- Proposition 2 instantiated on any word `u : List DeltaOp`. -/
theorem proposition2_deltaWord (u : List DeltaOp) (m n : ℕ) :
    relCompList (u.map relOfOp) m n ↔
      relCompList (u.map (fun x => weakFwd (relOfOp x))) m n ∧
      relCompList (u.map (fun x => weakBwd (relOfOp x))) m n := by
  have hmono : ∀ R ∈ u.map relOfOp, StrictlyMonotone R := by
    intro R hR
    rw [List.mem_map] at hR
    obtain ⟨x, _, rfl⟩ := hR
    exact strictlyMonotone_relOfOp x
  have h := proposition2_weak_sandwich hmono m n
  simpa [List.map_map, Function.comp_def] using h

/-- Gödel encoding of two natural-number counters `(c0, c1)` as `2^c0 * 3^c1`. -/
def godel2 (c0 c1 : ℕ) : ℕ := 2 ^ c0 * 3 ^ c1

/-- Zero counters `(0, 0)` are encoded as `1`. -/
@[simp] theorem godel2_zero_zero : godel2 0 0 = 1 := rfl

/-- Every Gödel encoding `2^c0 * 3^c1` is strictly positive. -/
theorem godel2_pos (c0 c1 : ℕ) : 0 < godel2 c0 c1 := by
  unfold godel2
  exact Nat.mul_pos (Nat.pos_of_ne_zero (by positivity)) (Nat.pos_of_ne_zero (by positivity))

/-- Every power of `3` is odd (`3^k % 2 = 1`). -/
theorem three_pow_mod_two (k : ℕ) : 3 ^ k % 2 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod, ih]

/-- No power of `2` is divisible by `3` (`2^k % 3 ≠ 0`). -/
theorem two_pow_mod_three_ne_zero (k : ℕ) : 2 ^ k % 3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_mod]
    have hlt : 2 ^ k % 3 < 3 := Nat.mod_lt _ (by decide)
    omega

/-- `godel2 c0 c1` is divisible by `2` iff `0 < c0`. -/
theorem godel2_mod_two_eq_zero_iff (c0 c1 : ℕ) :
    godel2 c0 c1 % 2 = 0 ↔ 0 < c0 := by
  cases c0 with
  | zero =>
    simp [godel2, three_pow_mod_two]
  | succ c0 =>
    unfold godel2
    rw [Nat.pow_succ, show 2 ^ c0 * 2 * 3 ^ c1 = 2 * (2 ^ c0 * 3 ^ c1) by ring]
    simp

/-- `godel2 c0 c1` is not divisible by `2` iff `c0 = 0`. -/
theorem godel2_mod_two_ne_zero_iff (c0 c1 : ℕ) :
    godel2 c0 c1 % 2 ≠ 0 ↔ c0 = 0 := by
  rw [ne_eq, godel2_mod_two_eq_zero_iff]
  omega

/-- `godel2 c0 c1` is divisible by `3` iff `0 < c1`. -/
theorem godel2_mod_three_eq_zero_iff (c0 c1 : ℕ) :
    godel2 c0 c1 % 3 = 0 ↔ 0 < c1 := by
  cases c1 with
  | zero =>
    simpa [godel2] using two_pow_mod_three_ne_zero c0
  | succ c1 =>
    unfold godel2
    rw [Nat.pow_succ, show 2 ^ c0 * (3 ^ c1 * 3) = 3 * (2 ^ c0 * 3 ^ c1) by ring]
    simp

/-- `godel2 c0 c1` is not divisible by `3` iff `c1 = 0`. -/
theorem godel2_mod_three_ne_zero_iff (c0 c1 : ℕ) :
    godel2 c0 c1 % 3 ≠ 0 ↔ c1 = 0 := by
  rw [ne_eq, godel2_mod_three_eq_zero_iff]
  omega

/-- Injectivity of the Gödel encoding `(c0, c1) ↦ 2^c0 * 3^c1`. -/
theorem godel2_injective {a b a' b' : ℕ} (h : godel2 a b = godel2 a' b') :
    a = a' ∧ b = b' := by
  induction a generalizing a' with
  | zero =>
    cases a' with
    | zero =>
      simp only [godel2, Nat.pow_zero, Nat.one_mul] at h
      refine ⟨rfl, ?_⟩
      exact Nat.pow_right_injective (by decide : 2 ≤ 3) h
    | succ a' =>
      have h1 : godel2 0 b % 2 = 1 := by simp [godel2, three_pow_mod_two]
      have h2 : godel2 (a' + 1) b' % 2 = 0 :=
        (godel2_mod_two_eq_zero_iff (a' + 1) b').mpr (Nat.succ_pos a')
      omega
  | succ a ih =>
    cases a' with
    | zero =>
      have h1 : godel2 (a + 1) b % 2 = 0 :=
        (godel2_mod_two_eq_zero_iff (a + 1) b).mpr (Nat.succ_pos a)
      have h2 : godel2 0 b' % 2 = 1 := by simp [godel2, three_pow_mod_two]
      omega
    | succ a' =>
      have hmul : 2 * godel2 a b = 2 * godel2 a' b' := by
        unfold godel2 at h ⊢
        rw [Nat.pow_succ, Nat.pow_succ] at h
        linarith
      have hstep : godel2 a b = godel2 a' b' := by omega
      obtain ⟨ha, hb⟩ := ih hstep
      exact ⟨congrArg Nat.succ ha, hb⟩

/-- Exact effect of `m_2` on `godel2 c0 c1`: increments counter `0`. -/
theorem relOfOp_mul_two_godel2 (c0 c1 n : ℕ) :
    relOfOp (.mul .two) (godel2 c0 c1) n ↔ n = godel2 (c0 + 1) c1 := by
  simp only [relOfOp, relMul, CounterFactor.val, godel2, Nat.pow_succ]
  constructor <;> intro h <;> linarith

/-- Exact effect of `m_3` on `godel2 c0 c1`: increments counter `1`. -/
theorem relOfOp_mul_three_godel2 (c0 c1 n : ℕ) :
    relOfOp (.mul .three) (godel2 c0 c1) n ↔ n = godel2 c0 (c1 + 1) := by
  simp only [relOfOp, relMul, CounterFactor.val, godel2, Nat.pow_succ]
  constructor <;> intro h <;> linarith

/-- Exact effect of `d_2` on `godel2 c0 c1`: requires `0 < c0` and decrements counter `0`. -/
theorem relOfOp_div_two_godel2 (c0 c1 n : ℕ) :
    relOfOp (.div .two) (godel2 c0 c1) n ↔ 0 < c0 ∧ n = godel2 (c0 - 1) c1 := by
  simp only [relOfOp, relDiv, CounterFactor.val]
  cases c0 with
  | zero =>
    constructor
    · intro h
      have hodd : godel2 0 c1 % 2 = 1 := by simp [godel2, three_pow_mod_two]
      omega
    · rintro ⟨hpos, _⟩
      omega
  | succ c0 =>
    simp only [Nat.succ_pos, true_and, Nat.add_sub_cancel]
    have hmul : godel2 (c0 + 1) c1 = 2 * godel2 c0 c1 := by
      unfold godel2
      rw [Nat.pow_succ]
      ring
    rw [hmul]
    omega

/-- Exact effect of `d_3` on `godel2 c0 c1`: requires `0 < c1` and decrements counter `1`. -/
theorem relOfOp_div_three_godel2 (c0 c1 n : ℕ) :
    relOfOp (.div .three) (godel2 c0 c1) n ↔ 0 < c1 ∧ n = godel2 c0 (c1 - 1) := by
  simp only [relOfOp, relDiv, CounterFactor.val]
  cases c1 with
  | zero =>
    constructor
    · intro h
      have hmod : godel2 c0 0 % 3 ≠ 0 := (godel2_mod_three_ne_zero_iff c0 0).mpr rfl
      omega
    · rintro ⟨hpos, _⟩
      omega
  | succ c1 =>
    simp only [Nat.succ_pos, true_and, Nat.add_sub_cancel]
    have hmul : godel2 c0 (c1 + 1) = 3 * godel2 c0 c1 := by
      unfold godel2
      rw [Nat.pow_succ]
      ring
    rw [hmul]
    omega

/-- Exact effect of `t_2` on `godel2 c0 c1`: holds iff `c0 = 0` and preserves `godel2 0 c1`. -/
theorem relOfOp_test_two_godel2 (c0 c1 n : ℕ) :
    relOfOp (.test .two) (godel2 c0 c1) n ↔ c0 = 0 ∧ n = godel2 0 c1 := by
  simp only [relOfOp, relTest, CounterFactor.val, godel2_mod_two_ne_zero_iff]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

/-- Exact effect of `t_3` on `godel2 c0 c1`: holds iff `c1 = 0` and preserves `godel2 c0 0`. -/
theorem relOfOp_test_three_godel2 (c0 c1 n : ℕ) :
    relOfOp (.test .three) (godel2 c0 c1) n ↔ c1 = 0 ∧ n = godel2 c0 0 := by
  simp only [relOfOp, relTest, CounterFactor.val, godel2_mod_three_ne_zero_iff]
  constructor
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩

/-- Iterated `d_2` reduces `godel2 c0 c1` to `godel2 0 c1`. -/
theorem relCompList_replicate_div_two_godel2 (c0 c1 : ℕ) :
    relCompList ((List.replicate c0 (.div .two)).map relOfOp)
      (godel2 c0 c1) (godel2 0 c1) := by
  induction c0 with
  | zero =>
    simp
  | succ c0 ih =>
    rw [List.replicate_succ, List.map_cons, relCompList_cons]
    refine ⟨godel2 c0 c1, ?_, ih⟩
    exact (relOfOp_div_two_godel2 (c0 + 1) c1 (godel2 c0 c1)).mpr ⟨Nat.succ_pos c0, rfl⟩

/-- Iterated `d_3` reduces `godel2 0 c1` to `1`. -/
theorem relCompList_replicate_div_three_godel2 (c1 : ℕ) :
    relCompList ((List.replicate c1 (.div .three)).map relOfOp)
      (godel2 0 c1) 1 := by
  induction c1 with
  | zero =>
    simp
  | succ c1 ih =>
    rw [List.replicate_succ, List.map_cons, relCompList_cons]
    refine ⟨godel2 0 c1, ?_, ih⟩
    exact (relOfOp_div_three_godel2 0 (c1 + 1) (godel2 0 c1)).mpr ⟨Nat.succ_pos c1, rfl⟩

/-- Canonical counter-draining operation word `d_2^c0 · t_2 · d_3^c1 · t_3` taking
`2^c0 * 3^c1` to `1` while verifying both counters reach zero. -/
def drainWord (c0 c1 : ℕ) : List DeltaOp :=
  List.replicate c0 (.div .two) ++ [.test .two] ++ List.replicate c1 (.div .three) ++ [.test .three]

/-- Exact correctness of `drainWord c0 c1` on `godel2 c0 c1`: it maps `2^c0 * 3^c1` to `1`. -/
theorem relCompList_drainWord_godel2 (c0 c1 : ℕ) :
    relCompList ((drainWord c0 c1).map relOfOp) (godel2 c0 c1) 1 := by
  unfold drainWord
  simp only [List.map_append, List.map_cons, List.map_nil]
  rw [relCompList_append]
  refine ⟨1, ?_, ?_⟩
  · rw [relCompList_append]
    refine ⟨godel2 0 c1, ?_, relCompList_replicate_div_three_godel2 c1⟩
    rw [relCompList_append]
    refine ⟨godel2 0 c1, relCompList_replicate_div_two_godel2 c0 c1, ?_⟩
    exact (relCompList_singleton _ _ _).mpr ((relOfOp_test_two_godel2 0 c1 (godel2 0 c1)).mpr ⟨rfl, rfl⟩)
  · exact (relCompList_singleton _ _ _).mpr ((relOfOp_test_three_godel2 0 0 1).mpr ⟨rfl, rfl⟩)

/-! ## Section 5: Stack Encoding `Γ = {⊥, #, a} ∪ Δ` and Figure 1 Gadgets (Eqs. `(1)`–`(2)`) -/

/-- Bottom-of-stack sentinel symbol `⊥` encoded as `0`. -/
def symBot : ℕ := 0

/-- Separator symbol `#` encoded as `1`. -/
def symHash : ℕ := 1

/-- Unary counter-tally symbol `a` encoded as `2`. -/
def symA : ℕ := 2

/-- Stack symbol code in `{3, ..., 8}` for each operation `x ∈ Δ`. -/
def symOp : DeltaOp → ℕ
  | .mul .two => 3
  | .mul .three => 4
  | .div .two => 5
  | .div .three => 6
  | .test .two => 7
  | .test .three => 8

/-- Every operation symbol code lies strictly below `9`. -/
theorem symOp_lt_nine (x : DeltaOp) : symOp x < 9 := by
  rcases x with f | f | f <;> cases f <;> decide

/-- Injectivity of `symOp`. -/
theorem symOp_injective {x y : DeltaOp} (h : symOp x = symOp y) : x = y := by
  rcases x with f | f | f <;> cases f <;> rcases y with g | g | g <;> cases g <;> simp_all [symOp]

/-- Every operation symbol code is distinct from `symBot`. -/
theorem symOp_ne_bot (x : DeltaOp) : symOp x ≠ symBot := by
  rcases x with f | f | f <;> cases f <;> decide

/-- `symA ≠ symHash`. -/
theorem symA_ne_hash : symA ≠ symHash := by decide

/-- Canonical stack encoding `⊥ u # a^m` stored top-first as
`a^m ++ # :: (u.reverse.map symOp ++ [⊥])`. -/
def mkStack (u : List DeltaOp) (m : ℕ) : List ℕ :=
  List.replicate m symA ++ symHash :: (u.reverse.map symOp ++ [symBot])

/-- Injectivity of `mkStack` in both the recorded word `u` and tally `m`. -/
theorem mkStack_injective {u₁ u₂ : List DeltaOp} {m₁ m₂ : ℕ}
    (h : mkStack u₁ m₁ = mkStack u₂ m₂) : u₁ = u₂ ∧ m₁ = m₂ := by
  obtain ⟨hm, hrest⟩ := replicate_append_cons_inj symA_ne_hash h
  have hmap : u₁.reverse.map symOp = u₂.reverse.map symOp := List.append_cancel_right hrest
  have hrev : u₁.reverse = u₂.reverse :=
    (List.map_injective_iff.mpr (fun _ _ he => symOp_injective he)) hmap
  exact ⟨List.reverse_injective hrev, hm⟩

/-- Prepending `k` copies of `a` to `mkStack u m` yields `mkStack u (k + m)`. -/
theorem replicate_a_append_mkStack (u : List DeltaOp) (k m : ℕ) :
    List.replicate k symA ++ mkStack u m = mkStack u (k + m) := by
  unfold mkStack
  rw [← List.append_assoc, ← List.replicate_add]

/-- Initialization sequence `⊥ # a` from the empty stack produces `mkStack [] 1`. -/
theorem execSeq_init_stack :
    execSeq [.push symBot, .push symHash, .push symA] ([], 0) = some (mkStack [] 1, 0) := rfl

/-- Turnaround check `ā #̄ # a` succeeds on `(mkStack u m, k)` iff `m = 1`. -/
theorem execSeq_turnaround_iff (u : List DeltaOp) (m k : ℕ) (w' : List ℕ) (k' : ℕ) :
    execSeq [.pop symA, .pop symHash, .push symHash, .push symA] (mkStack u m, k) =
      some (w', k') ↔ m = 1 ∧ w' = mkStack u 1 ∧ k' = k := by
  rcases m with _ | _ | m
  · simp [mkStack, execSeq, execInstr, symA, symHash]
  · simp [mkStack, execSeq, execInstr, symA, symHash, eq_comm]
  · simp [mkStack, List.replicate_succ, execSeq, execInstr, symA, symHash]

/-- Final stack-emptying check `ā #̄ ⊥̄` succeeds on `(mkStack u m, k)` iff `u = []` and
`m = 1`, emptying the stack completely. -/
theorem execSeq_final_check_iff (u : List DeltaOp) (m k : ℕ) (w' : List ℕ) (k' : ℕ) :
    execSeq [.pop symA, .pop symHash, .pop symBot] (mkStack u m, k) = some (w', k') ↔
      u = [] ∧ m = 1 ∧ w' = [] ∧ k' = k := by
  rcases m with _ | _ | m
  · simp [mkStack, execSeq, execInstr, symA, symHash]
  · cases hu : u.reverse with
    | nil =>
      have hu0 : u = [] := List.reverse_eq_nil_iff.mp hu
      subst hu0
      simp [mkStack, execSeq, execInstr, symA, symHash, symBot, eq_comm]
    | cons x xs =>
      have hne : symOp x ≠ symBot := symOp_ne_bot x
      have hu_ne : u ≠ [] := fun h0 => by rw [h0] at hu; cases hu
      simp [mkStack, hu, execSeq, execInstr, symA, symHash, hne, hu_ne]
  · simp [mkStack, List.replicate_succ, execSeq, execInstr, symA, symHash]

/-- Forward bridge `#̄ x #` succeeds on `(mkStack u m, k)` iff `m = 0`, appending `x` to `u`. -/
theorem execSeq_fwd_mid_iff (x : DeltaOp) (u : List DeltaOp) (m k : ℕ) (w' : List ℕ) (k' : ℕ) :
    execSeq [.pop symHash, .push (symOp x), .push symHash] (mkStack u m, k) = some (w', k') ↔
      m = 0 ∧ w' = mkStack (u ++ [x]) 0 ∧ k' = k := by
  cases m with
  | zero => simp [mkStack, execSeq, execInstr, symHash, eq_comm]
  | succ m => simp [mkStack, List.replicate_succ, execSeq, execInstr, symA, symHash]

/-- Backward bridge `#̄ x̄ #` succeeds on `(mkStack u m, k)` iff `m = 0` and `u = v ++ [x]`. -/
theorem execSeq_bwd_mid_iff (x : DeltaOp) (u : List DeltaOp) (m k : ℕ) (w' : List ℕ) (k' : ℕ) :
    execSeq [.pop symHash, .pop (symOp x), .push symHash] (mkStack u m, k) = some (w', k') ↔
      m = 0 ∧ (∃ v, u = v ++ [x] ∧ w' = mkStack v 0) ∧ k' = k := by
  cases m with
  | zero =>
    cases hu : u.reverse with
    | nil =>
      have hu0 : u = [] := List.reverse_eq_nil_iff.mp hu
      subst hu0
      simp [mkStack, execSeq, execInstr, symHash, (symOp_ne_bot x).symm]
    | cons y ys =>
      by_cases hyx : y = x
      · subst hyx
        have hu_eq : u = ys.reverse ++ [y] := by simpa using congrArg List.reverse hu
        simp only [mkStack, hu, List.replicate_zero, List.nil_append, List.map_cons,
          List.cons_append, execSeq_cons, execInstr_pop_cons_eq, Option.bind_some,
          execInstr_push, execSeq_nil, Option.some.injEq, Prod.mk.injEq, true_and]
        constructor
        · rintro ⟨hw, hk⟩
          exact ⟨⟨ys.reverse, hu_eq, by simpa [mkStack] using hw.symm⟩, hk.symm⟩
        · rintro ⟨⟨v, huv, hw⟩, hk⟩
          have hv : v = ys.reverse := List.append_cancel_right (huv.symm.trans hu_eq)
          subst hv
          exact ⟨by simpa [mkStack] using hw.symm, hk.symm⟩
      · have hne : symOp y ≠ symOp x := fun he => hyx (symOp_injective he)
        simp only [mkStack, hu, List.replicate_zero, List.nil_append, List.map_cons,
          List.cons_append, execSeq_cons, execInstr_pop_cons_eq, Option.bind_some,
          execInstr_pop_cons_ne hne, Option.bind_none, reduceCtorEq, false_iff, not_and]
        rintro _ ⟨v, rfl, _⟩ _
        simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
          List.singleton_append, List.cons.injEq] at hu
        exact hyx hu.1.symm
  | succ m => simp [mkStack, List.replicate_succ, execSeq, execInstr, symA, symHash]

/-- Forward divisibility-test bridge sequence `ā^g +^g #̄ t_f #`. -/
def testFwdMidSeq (f : CounterFactor) (g : ℕ) : List (PRVASSInstr ℕ) :=
  List.replicate g (.pop symA) ++ List.replicate g .inc ++
    [.pop symHash, .push (symOp (.test f)), .push symHash]

/-- Backward divisibility-test bridge sequence `ā^g +^g #̄ t̄_f #`. -/
def testBwdMidSeq (f : CounterFactor) (g : ℕ) : List (PRVASSInstr ℕ) :=
  List.replicate g (.pop symA) ++ List.replicate g .inc ++
    [.pop symHash, .pop (symOp (.test f)), .push symHash]

/-- Exact characterization of `testFwdMidSeq f g` on `(mkStack u m, k)`. -/
theorem execSeq_testFwdMid_iff (f : CounterFactor) (g : ℕ) (u : List DeltaOp) (m k : ℕ)
    (w' : List ℕ) (k' : ℕ) :
    execSeq (testFwdMidSeq f g) (mkStack u m, k) = some (w', k') ↔
      m = g ∧ w' = mkStack (u ++ [.test f]) 0 ∧ k' = k + g := by
  unfold testFwdMidSeq
  rw [execSeq_append_eq_some_iff]
  constructor
  · rintro ⟨⟨wm, km⟩, hpi, hmid⟩
    rw [execSeq_replicate_pop_inc_iff] at hpi
    obtain ⟨hgm, hwm⟩ := replicate_append_cons_eq_replicate_append symA_ne_hash hpi.1
    rw [show wm = mkStack u (m - g) from hwm, execSeq_fwd_mid_iff] at hmid
    obtain ⟨hsub, hw', hk'⟩ := hmid
    exact ⟨by omega, hw', by omega⟩
  · rintro ⟨hm, rfl, rfl⟩
    subst m
    refine ⟨(mkStack u 0, k + g), ?_, ?_⟩
    · rw [execSeq_replicate_pop_inc_iff]; exact ⟨by simp [mkStack], rfl⟩
    · exact (execSeq_fwd_mid_iff (.test f) u 0 (k + g) _ _).mpr ⟨rfl, rfl, rfl⟩

/-- Exact characterization of `testBwdMidSeq f g` on `(mkStack u m, k)`. -/
theorem execSeq_testBwdMid_iff (f : CounterFactor) (g : ℕ) (u : List DeltaOp) (m k : ℕ)
    (w' : List ℕ) (k' : ℕ) :
    execSeq (testBwdMidSeq f g) (mkStack u m, k) = some (w', k') ↔
      m = g ∧ (∃ v, u = v ++ [.test f] ∧ w' = mkStack v 0) ∧ k' = k + g := by
  unfold testBwdMidSeq
  rw [execSeq_append_eq_some_iff]
  constructor
  · rintro ⟨⟨wm, km⟩, hpi, hmid⟩
    rw [execSeq_replicate_pop_inc_iff] at hpi
    obtain ⟨hgm, hwm⟩ := replicate_append_cons_eq_replicate_append symA_ne_hash hpi.1
    rw [show wm = mkStack u (m - g) from hwm, execSeq_bwd_mid_iff] at hmid
    obtain ⟨hsub, hv, hk'⟩ := hmid
    exact ⟨by omega, hv, by omega⟩
  · rintro ⟨hm, ⟨v, rfl, rfl⟩, rfl⟩
    subst m
    refine ⟨(mkStack (v ++ [.test f]) 0, k + g), ?_, ?_⟩
    · rw [execSeq_replicate_pop_inc_iff]; exact ⟨by simp [mkStack], rfl⟩
    · exact (execSeq_bwd_mid_iff (.test f) (v ++ [.test f]) 0 (k + g) _ _).mpr
        ⟨rfl, ⟨v, rfl, rfl⟩, rfl⟩

/-- Number of `a` symbols popped per `q1`-loop iteration in the forward gadget for `x ∈ Δ`. -/
def fwdPopCount : DeltaOp → ℕ
  | .mul _ => 1
  | .div f => f.val
  | .test f => f.val

/-- Counter increment per `q1`-loop iteration in the forward gadget for `x ∈ Δ`. -/
def fwdIncCount : DeltaOp → ℕ
  | .mul f => f.val
  | .div _ => 1
  | .test f => f.val

/-- Bridge instruction sequences from `q1` to `q2` in the forward gadget for `x ∈ Δ`. -/
def fwdMidSeqs : DeltaOp → List (List (PRVASSInstr ℕ))
  | .mul f => [[.pop symHash, .push (symOp (.mul f)), .push symHash]]
  | .div f => [[.pop symHash, .push (symOp (.div f)), .push symHash]]
  | .test .two => [testFwdMidSeq .two 1]
  | .test .three => [testFwdMidSeq .three 1, testFwdMidSeq .three 2]

/-- Number of `a` symbols popped per `q1`-loop iteration in the backward gadget for `x ∈ Δ`. -/
def bwdPopCount : DeltaOp → ℕ
  | .mul f => f.val
  | .div _ => 1
  | .test f => f.val

/-- Counter increment per `q1`-loop iteration in the backward gadget for `x ∈ Δ`. -/
def bwdIncCount : DeltaOp → ℕ
  | .mul _ => 1
  | .div f => f.val
  | .test f => f.val

/-- Bridge instruction sequences from `q1` to `q2` in the backward gadget for `x ∈ Δ`. -/
def bwdMidSeqs : DeltaOp → List (List (PRVASSInstr ℕ))
  | .mul f => [[.pop symHash, .pop (symOp (.mul f)), .push symHash]]
  | .div f => [[.pop symHash, .pop (symOp (.div f)), .push symHash]]
  | .test .two => [testBwdMidSeq .two 1]
  | .test .three => [testBwdMidSeq .three 1, testBwdMidSeq .three 2]

/-- Action list of the forward Figure 1 gadget (`M_f`, `D_f`, or `T_f`) at `(q1, q2, q3)`. -/
def fwdGadgetActions (q1 q2 q3 : ℕ) (x : DeltaOp) : List PRVASSAction :=
  mkGadgetActions symA q1 q2 q3 (fwdPopCount x) (fwdIncCount x) (fwdMidSeqs x)

/-- Action list of the backward Figure 1 gadget (`M̄_f`, `D̄_f`, or `T̄_f`) at `(q1, q2, q3)`. -/
def bwdGadgetActions (q1 q2 q3 : ℕ) (x : DeltaOp) : List PRVASSAction :=
  mkGadgetActions symA q1 q2 q3 (bwdPopCount x) (bwdIncCount x) (bwdMidSeqs x)

/-- Standalone 3-state 1-PRVASS system for a forward Figure 1 gadget (`M_f`, `D_f`, `T_f`). -/
def fwdGadgetSys (x : DeltaOp) : OneDimPRVASS := ⟨3, 9, fwdGadgetActions 0 1 2 x⟩

/-- Standalone 3-state 1-PRVASS system for a backward Figure 1 gadget (`M̄_f`, `D̄_f`, `T̄_f`). -/
def bwdGadgetSys (x : DeltaOp) : OneDimPRVASS := ⟨3, 9, bwdGadgetActions 0 1 2 x⟩

/-- Membership in `fwdMidSeqs (.test f)` iff `mid = testFwdMidSeq f g` for some `1 ≤ g < f`. -/
private theorem mem_fwdMidSeqs_test_iff (f : CounterFactor) (mid : List (PRVASSInstr ℕ)) :
    mid ∈ fwdMidSeqs (.test f) ↔ ∃ g, 1 ≤ g ∧ g < f.val ∧ mid = testFwdMidSeq f g := by
  cases f <;> simp only [fwdMidSeqs, CounterFactor.val, List.mem_cons, List.not_mem_nil, or_false]
  · exact ⟨fun h => ⟨1, by omega, by omega, h⟩, fun ⟨g, h1, h2, hm⟩ => by
      have : g = 1 := by omega
      subst this; exact hm⟩
  · constructor
    · rintro (rfl | rfl)
      · exact ⟨1, by omega, by omega, rfl⟩
      · exact ⟨2, by omega, by omega, rfl⟩
    · rintro ⟨g, h1, h2, rfl⟩
      have : g = 1 ∨ g = 2 := by omega
      rcases this with rfl | rfl <;> simp

/-- Membership in `bwdMidSeqs (.test f)` iff `mid = testBwdMidSeq f g` for some `1 ≤ g < f`. -/
private theorem mem_bwdMidSeqs_test_iff (f : CounterFactor) (mid : List (PRVASSInstr ℕ)) :
    mid ∈ bwdMidSeqs (.test f) ↔ ∃ g, 1 ≤ g ∧ g < f.val ∧ mid = testBwdMidSeq f g := by
  cases f <;> simp only [bwdMidSeqs, CounterFactor.val, List.mem_cons, List.not_mem_nil, or_false]
  · exact ⟨fun h => ⟨1, by omega, by omega, h⟩, fun ⟨g, h1, h2, hm⟩ => by
      have : g = 1 := by omega
      subst this; exact hm⟩
  · constructor
    · rintro (rfl | rfl)
      · exact ⟨1, by omega, by omega, rfl⟩
      · exact ⟨2, by omega, by omega, rfl⟩
    · rintro ⟨g, h1, h2, rfl⟩
      have : g = 1 ∨ g = 2 := by omega
      rcases this with rfl | rfl <;> simp

/-- Forward gadget soundness (Equation `(1)` with arbitrary exit): any internal run across an
isolated forward gadget for `x ∈ Δ` from `(q1, mkStack u m, 0)` to `q3` ends at
`(q3, mkStack (u ++ [x]) n, 0)` with `(m, n) ∈ R_x^→`. -/
theorem fwdGadget_reachIn_sound {V : OneDimPRVASS} {q1 q2 q3 : ℕ} {x : DeltaOp}
    (hiso : GadgetIsolated V symA q1 q2 q3 (fwdPopCount x) (fwdIncCount x) (fwdMidSeqs x))
    {k m n₃ : ℕ} {u : List DeltaOp} {w₃ : List ℕ}
    (h : PRVASSReachIn V (fun s => s = q1 ∨ s = q2 ∨ s = q3) k
      ⟨q1, mkStack u m, 0⟩ ⟨q3, w₃, n₃⟩) :
    ∃ n, w₃ = mkStack (u ++ [x]) n ∧ n₃ = 0 ∧ weakFwd (relOfOp x) m n := by
  obtain ⟨j₁, j₂, mid, w_a, w_b, n_b, hmid, hw1, hexec, hle, hw3, hn3⟩ :=
    gadget_reachIn_decomp hiso h
  obtain ⟨hle1, hwa⟩ := replicate_append_cons_eq_replicate_append symA_ne_hash hw1
  rw [show w_a = mkStack u (m - j₁ * fwdPopCount x) from hwa, Nat.zero_add] at hexec
  cases x with
  | mul f =>
    simp only [fwdMidSeqs, List.mem_singleton] at hmid; subst hmid
    rw [execSeq_fwd_mid_iff] at hexec; obtain ⟨hsub, rfl, rfl⟩ := hexec
    refine ⟨j₂, by rw [hw3, replicate_a_append_mkStack, Nat.add_zero], hn3, ?_⟩
    simp only [relOfOp, weakFwd_relMul_iff, fwdPopCount, fwdIncCount] at hle hsub hle1 ⊢
    have hm : m = j₁ := by omega
    subst hm
    have hcomm : m * f.val = f.val * m := Nat.mul_comm _ _
    omega
  | div f =>
    simp only [fwdMidSeqs, List.mem_singleton] at hmid; subst hmid
    rw [execSeq_fwd_mid_iff] at hexec; obtain ⟨hsub, rfl, rfl⟩ := hexec
    refine ⟨j₂, by rw [hw3, replicate_a_append_mkStack, Nat.add_zero], hn3, ?_⟩
    simp only [relOfOp, weakFwd_relDiv_iff, fwdPopCount, fwdIncCount] at hle hsub hle1 ⊢
    exact ⟨j₁, by rw [Nat.mul_comm]; omega, by omega⟩
  | test f =>
    obtain ⟨g, hg1, hgf, rfl⟩ := (mem_fwdMidSeqs_test_iff f mid).mp hmid
    rw [execSeq_testFwdMid_iff] at hexec; obtain ⟨hsub, rfl, rfl⟩ := hexec
    refine ⟨j₂, by rw [hw3, replicate_a_append_mkStack, Nat.add_zero], hn3, ?_⟩
    simp only [relOfOp, weakFwd_relTest_iff, fwdPopCount, fwdIncCount] at hle hsub hle1 ⊢
    have hm : m = j₁ * f.val + g := by omega
    exact ⟨(mod_ne_zero_iff_exists_div_rem f.two_le).mpr ⟨j₁, g, hg1, hgf, hm⟩, by omega⟩

/-- Forward gadget completeness (Equation `(1)`): whenever `(m, n) ∈ R_x^→`, the forward gadget
reaches `(q3, mkStack (u ++ [x]) n, 0)` from `(q1, mkStack u m, 0)`. -/
theorem fwdGadget_reach_complete {V : OneDimPRVASS} {q1 q2 q3 : ℕ} {x : DeltaOp}
    (hsub : ∀ a ∈ fwdGadgetActions q1 q2 q3 x, a ∈ V.actions)
    {u : List DeltaOp} {m n : ℕ} (hrel : weakFwd (relOfOp x) m n) :
    PRVASSReach V ⟨q1, mkStack u m, 0⟩ ⟨q3, mkStack (u ++ [x]) n, 0⟩ := by
  cases x with
  | mul f =>
    simp only [relOfOp, weakFwd_relMul_iff] at hrel
    have h := gadget_reach_build hsub (j₁ := m) (j₂ := n)
      (mid := [.pop symHash, .push (symOp (.mul f)), .push symHash])
      (w_a := mkStack u 0) (w_b := mkStack (u ++ [.mul f]) 0) (n₁ := 0) (n_b := 0 + m * f.val)
      (by simp [fwdMidSeqs]) ((execSeq_fwd_mid_iff (.mul f) u 0 _ _ _).mpr ⟨rfl, rfl, rfl⟩)
      (by rw [Nat.zero_add, Nat.mul_comm]; exact hrel)
    simpa [fwdPopCount, replicate_a_append_mkStack] using h
  | div f =>
    simp only [relOfOp, weakFwd_relDiv_iff] at hrel
    obtain ⟨q, hm, hnq⟩ := hrel
    have h := gadget_reach_build hsub (j₁ := q) (j₂ := n)
      (mid := [.pop symHash, .push (symOp (.div f)), .push symHash])
      (w_a := mkStack u 0) (w_b := mkStack (u ++ [.div f]) 0) (n₁ := 0) (n_b := 0 + q * 1)
      (by simp [fwdMidSeqs]) ((execSeq_fwd_mid_iff (.div f) u 0 _ _ _).mpr ⟨rfl, rfl, rfl⟩)
      (by omega)
    have hst : List.replicate (q * f.val) symA ++ mkStack u 0 = mkStack u m := by
      rw [replicate_a_append_mkStack, Nat.add_zero, Nat.mul_comm, ← hm]
    simpa [fwdPopCount, hst, replicate_a_append_mkStack] using h
  | test f =>
    simp only [relOfOp, weakFwd_relTest_iff] at hrel
    obtain ⟨q, g, hg1, hgf, hm⟩ := (mod_ne_zero_iff_exists_div_rem f.two_le).mp hrel.1
    have h := gadget_reach_build hsub (j₁ := q) (j₂ := n)
      (mid := testFwdMidSeq f g) (w_a := mkStack u g) (w_b := mkStack (u ++ [.test f]) 0)
      (n₁ := 0) (n_b := 0 + q * f.val + g)
      ((mem_fwdMidSeqs_test_iff f _).mpr ⟨g, hg1, hgf, rfl⟩)
      ((execSeq_testFwdMid_iff f g u g _ _ _).mpr ⟨rfl, rfl, rfl⟩) (by omega)
    have hst : List.replicate (q * f.val) symA ++ mkStack u g = mkStack u m := by
      rw [replicate_a_append_mkStack, ← hm]
    simpa [fwdPopCount, hst, replicate_a_append_mkStack] using h

/-- Backward gadget soundness (Equation `(2)` with arbitrary exit): any internal run across an
isolated backward gadget for `x ∈ Δ` from `(q1, mkStack u m, 0)` forces `u = v ++ [x]` and ends
at `(q3, mkStack v n, 0)` with `(n, m) ∈ R_x^←`. -/
theorem bwdGadget_reachIn_sound {V : OneDimPRVASS} {q1 q2 q3 : ℕ} {x : DeltaOp}
    (hiso : GadgetIsolated V symA q1 q2 q3 (bwdPopCount x) (bwdIncCount x) (bwdMidSeqs x))
    {k m n₃ : ℕ} {u : List DeltaOp} {w₃ : List ℕ}
    (h : PRVASSReachIn V (fun s => s = q1 ∨ s = q2 ∨ s = q3) k
      ⟨q1, mkStack u m, 0⟩ ⟨q3, w₃, n₃⟩) :
    ∃ v n, u = v ++ [x] ∧ w₃ = mkStack v n ∧ n₃ = 0 ∧ weakBwd (relOfOp x) n m := by
  obtain ⟨j₁, j₂, mid, w_a, w_b, n_b, hmid, hw1, hexec, hle, hw3, hn3⟩ :=
    gadget_reachIn_decomp hiso h
  obtain ⟨hle1, hwa⟩ := replicate_append_cons_eq_replicate_append symA_ne_hash hw1
  rw [show w_a = mkStack u (m - j₁ * bwdPopCount x) from hwa, Nat.zero_add] at hexec
  cases x with
  | mul f =>
    simp only [bwdMidSeqs, List.mem_singleton] at hmid; subst hmid
    rw [execSeq_bwd_mid_iff] at hexec; obtain ⟨hsub, ⟨v, rfl, rfl⟩, rfl⟩ := hexec
    refine ⟨v, j₂, rfl, by rw [hw3, replicate_a_append_mkStack, Nat.add_zero], hn3, ?_⟩
    simp only [relOfOp, weakBwd_relMul_iff, bwdPopCount, bwdIncCount] at hle hsub hle1 ⊢
    exact ⟨j₁, by rw [Nat.mul_comm]; omega, by omega⟩
  | div f =>
    simp only [bwdMidSeqs, List.mem_singleton] at hmid; subst hmid
    rw [execSeq_bwd_mid_iff] at hexec; obtain ⟨hsub, ⟨v, rfl, rfl⟩, rfl⟩ := hexec
    refine ⟨v, j₂, rfl, by rw [hw3, replicate_a_append_mkStack, Nat.add_zero], hn3, ?_⟩
    simp only [relOfOp, weakBwd_relDiv_iff, bwdPopCount, bwdIncCount] at hle hsub hle1 ⊢
    have hm : m = j₁ := by omega
    subst hm
    have hcomm : m * f.val = f.val * m := Nat.mul_comm _ _
    omega
  | test f =>
    obtain ⟨g, hg1, hgf, rfl⟩ := (mem_bwdMidSeqs_test_iff f mid).mp hmid
    rw [execSeq_testBwdMid_iff] at hexec; obtain ⟨hsub, ⟨v, rfl, rfl⟩, rfl⟩ := hexec
    refine ⟨v, j₂, rfl, by rw [hw3, replicate_a_append_mkStack, Nat.add_zero], hn3, ?_⟩
    simp only [relOfOp, weakBwd_relTest_iff, bwdPopCount, bwdIncCount] at hle hsub hle1 ⊢
    have hm : m = j₁ * f.val + g := by omega
    exact ⟨(mod_ne_zero_iff_exists_div_rem f.two_le).mpr ⟨j₁, g, hg1, hgf, hm⟩, by omega⟩

/-- Backward gadget completeness (Equation `(2)`): whenever `u = v ++ [x]` and
`(n, m) ∈ R_x^←`, the backward gadget reaches `(q3, mkStack v n, 0)` from
`(q1, mkStack u m, 0)`. -/
theorem bwdGadget_reach_complete {V : OneDimPRVASS} {q1 q2 q3 : ℕ} {x : DeltaOp}
    (hsub : ∀ a ∈ bwdGadgetActions q1 q2 q3 x, a ∈ V.actions)
    {v : List DeltaOp} {m n : ℕ} (hrel : weakBwd (relOfOp x) n m) :
    PRVASSReach V ⟨q1, mkStack (v ++ [x]) m, 0⟩ ⟨q3, mkStack v n, 0⟩ := by
  cases x with
  | mul f =>
    simp only [relOfOp, weakBwd_relMul_iff] at hrel
    obtain ⟨q, hm, hnq⟩ := hrel
    have h := gadget_reach_build hsub (j₁ := q) (j₂ := n)
      (mid := [.pop symHash, .pop (symOp (.mul f)), .push symHash])
      (w_a := mkStack (v ++ [.mul f]) 0) (w_b := mkStack v 0) (n₁ := 0) (n_b := 0 + q * 1)
      (by simp [bwdMidSeqs])
      ((execSeq_bwd_mid_iff (.mul f) (v ++ [.mul f]) 0 _ _ _).mpr ⟨rfl, ⟨v, rfl, rfl⟩, rfl⟩)
      (by omega)
    have hst : List.replicate (q * f.val) symA ++ mkStack (v ++ [.mul f]) 0 =
        mkStack (v ++ [.mul f]) m := by
      rw [replicate_a_append_mkStack, Nat.add_zero, Nat.mul_comm, ← hm]
    simpa [bwdPopCount, hst, replicate_a_append_mkStack] using h
  | div f =>
    simp only [relOfOp, weakBwd_relDiv_iff] at hrel
    have h := gadget_reach_build hsub (j₁ := m) (j₂ := n)
      (mid := [.pop symHash, .pop (symOp (.div f)), .push symHash])
      (w_a := mkStack (v ++ [.div f]) 0) (w_b := mkStack v 0) (n₁ := 0) (n_b := 0 + m * f.val)
      (by simp [bwdMidSeqs])
      ((execSeq_bwd_mid_iff (.div f) (v ++ [.div f]) 0 _ _ _).mpr ⟨rfl, ⟨v, rfl, rfl⟩, rfl⟩)
      (by rw [Nat.zero_add, Nat.mul_comm]; exact hrel)
    simpa [bwdPopCount, replicate_a_append_mkStack] using h
  | test f =>
    simp only [relOfOp, weakBwd_relTest_iff] at hrel
    obtain ⟨q, g, hg1, hgf, hm⟩ := (mod_ne_zero_iff_exists_div_rem f.two_le).mp hrel.1
    have h := gadget_reach_build hsub (j₁ := q) (j₂ := n)
      (mid := testBwdMidSeq f g) (w_a := mkStack (v ++ [.test f]) g) (w_b := mkStack v 0)
      (n₁ := 0) (n_b := 0 + q * f.val + g)
      ((mem_bwdMidSeqs_test_iff f _).mpr ⟨g, hg1, hgf, rfl⟩)
      ((execSeq_testBwdMid_iff f g (v ++ [.test f]) g _ _ _).mpr ⟨rfl, ⟨v, rfl, rfl⟩, rfl⟩)
      (by omega)
    have hst : List.replicate (q * f.val) symA ++ mkStack (v ++ [.test f]) g =
        mkStack (v ++ [.test f]) m := by
      rw [replicate_a_append_mkStack, ← hm]
    simpa [bwdPopCount, hst, replicate_a_append_mkStack] using h

/-- **Equation `(1)` of Schmitz and Zetzsche (2019):** exact input-output specification of
every standalone forward gadget `M_f`, `D_f`, `T_f` (`f ∈ {2, 3}`). -/
theorem fwdGadgetSys_eq1 (x : DeltaOp) (u v : List DeltaOp) (m n : ℕ) :
    PRVASSReach (fwdGadgetSys x) ⟨0, mkStack u m, 0⟩ ⟨2, mkStack v n, 0⟩ ↔
      v = u ++ [x] ∧ weakFwd (relOfOp x) m n := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := prvassReach_iff_exists_reachN.mp h
    obtain ⟨n', hw, _, hrel⟩ := fwdGadget_reachIn_sound (standalone_gadget_isolated symA _ _ _)
      (standalone_reach_to_reachIn (Or.inl rfl) hk)
    obtain ⟨hv, hn⟩ := mkStack_injective hw
    exact ⟨hv, hn ▸ hrel⟩
  · rintro ⟨rfl, hrel⟩
    exact fwdGadget_reach_complete (fun _ h => h) hrel

/-- **Equation `(2)` of Schmitz and Zetzsche (2019):** exact input-output specification of
every standalone backward gadget `M̄_f`, `D̄_f`, `T̄_f` (`f ∈ {2, 3}`). -/
theorem bwdGadgetSys_eq2 (x : DeltaOp) (u v : List DeltaOp) (m n : ℕ) :
    PRVASSReach (bwdGadgetSys x) ⟨0, mkStack u m, 0⟩ ⟨2, mkStack v n, 0⟩ ↔
      u = v ++ [x] ∧ weakBwd (relOfOp x) n m := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := prvassReach_iff_exists_reachN.mp h
    obtain ⟨v', n', hu, hw, _, hrel⟩ := bwdGadget_reachIn_sound
      (standalone_gadget_isolated symA _ _ _) (standalone_reach_to_reachIn (Or.inl rfl) hk)
    obtain ⟨hv, hn⟩ := mkStack_injective hw
    subst hv; subst hn; exact ⟨hu, hrel⟩
  · rintro ⟨rfl, hrel⟩
    exact bwdGadget_reach_complete (fun _ h => h) hrel

/-- Necessity of the final `reset` instruction (`r`): omitting `reset` on `M_2` leaks counter
value `2` into `q3`, enabling `D_3` to reach `q3` with stack `a^1` from `a^0` (falsely
simulating division of `2` by `3`), whereas with `reset` `D_3` cannot reach `q3` from
`(0, mkStack u 2, 0)`. -/
theorem reset_necessity_counterexample (u : List DeltaOp) :
    (PRVASSReach ⟨3, 9,
      [(0, [.pop symA, .inc, .inc], 0),
       (0, [.pop symHash, .push (symOp (.mul .two)), .push symHash], 1),
       (1, [.dec, .push symA], 1),
       (1, [], 2)]⟩
      ⟨0, mkStack [] 1, 0⟩ ⟨2, mkStack [.mul .two] 0, 2⟩) ∧
    (PRVASSReach (fwdGadgetSys (.div .three))
      ⟨0, mkStack [.mul .two] 0, 2⟩ ⟨2, mkStack [.mul .two, .div .three] 1, 0⟩) ∧
    (∀ w k, ¬ PRVASSReach (fwdGadgetSys (.div .three)) ⟨0, mkStack u 2, 0⟩ ⟨2, w, k⟩) := by
  refine ⟨?_, ?_, ?_⟩
  · let V₀ : OneDimPRVASS := ⟨3, 9,
      [(0, [.pop symA, .inc, .inc], 0),
       (0, [.pop symHash, .push (symOp (.mul .two)), .push symHash], 1),
       (1, [.dec, .push symA], 1),
       (1, [], 2)]⟩
    have h1 : PRVASSStep V₀ ⟨0, mkStack [] 1, 0⟩ ⟨0, mkStack [] 0, 2⟩ :=
      ⟨[.pop symA, .inc, .inc], by simp [V₀], rfl⟩
    have h2 : PRVASSStep V₀ ⟨0, mkStack [] 0, 2⟩ ⟨1, mkStack [.mul .two] 0, 2⟩ :=
      ⟨[.pop symHash, .push (symOp (.mul .two)), .push symHash], by simp [V₀], rfl⟩
    have h3 : PRVASSStep V₀ ⟨1, mkStack [.mul .two] 0, 2⟩ ⟨2, mkStack [.mul .two] 0, 2⟩ :=
      ⟨[], by simp [V₀], rfl⟩
    exact prvassReach_head h1 (prvassReach_head h2 (prvassReach_single h3))
  · have h1 : PRVASSStep (fwdGadgetSys (.div .three))
        ⟨0, mkStack [.mul .two] 0, 2⟩ ⟨1, mkStack [.mul .two, .div .three] 0, 2⟩ :=
      ⟨[.pop symHash, .push (symOp (.div .three)), .push symHash],
        by simp [fwdGadgetSys, fwdGadgetActions, mkGadgetActions, fwdMidSeqs], rfl⟩
    have h2 : PRVASSStep (fwdGadgetSys (.div .three))
        ⟨1, mkStack [.mul .two, .div .three] 0, 2⟩
        ⟨1, mkStack [.mul .two, .div .three] 1, 1⟩ :=
      ⟨[.dec, .push symA],
        by simp [fwdGadgetSys, fwdGadgetActions, mkGadgetActions], rfl⟩
    have h3 : PRVASSStep (fwdGadgetSys (.div .three))
        ⟨1, mkStack [.mul .two, .div .three] 1, 1⟩
        ⟨2, mkStack [.mul .two, .div .three] 1, 0⟩ :=
      ⟨[.reset], by simp [fwdGadgetSys, fwdGadgetActions, mkGadgetActions], rfl⟩
    exact prvassReach_head h1 (prvassReach_head h2 (prvassReach_single h3))
  · intro w k h
    obtain ⟨nsteps, hn⟩ := prvassReach_iff_exists_reachN.mp h
    obtain ⟨_, _, _, hrel⟩ := fwdGadget_reachIn_sound (standalone_gadget_isolated symA _ _ _)
      (standalone_reach_to_reachIn (Or.inl rfl) hn)
    simp only [relOfOp, weakFwd_relDiv_iff, CounterFactor.val] at hrel
    obtain ⟨q, hq, _⟩ := hrel
    omega

/-- Every instruction occurring in a forward or backward Figure 1 bridge sequence uses only
stack symbols `< 9`. -/
theorem midSeq_sym_lt_nine (x : DeltaOp) (isFwd : Bool) (u : List (PRVASSInstr ℕ))
    (hu : u ∈ if isFwd then fwdMidSeqs x else bwdMidSeqs x) (i : PRVASSInstr ℕ) (hi : i ∈ u) :
    instrSymLt9 i := by
  have htest : ∀ (f : CounterFactor) (g : ℕ) (isF : Bool),
      ∀ j ∈ (if isF then testFwdMidSeq f g else testBwdMidSeq f g), instrSymLt9 j := by
    intro f g isF j hj
    cases isF <;> simp only [↓reduceIte, Bool.false_eq_true, testFwdMidSeq, testBwdMidSeq,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hj
    · rcases hj with (h | h) | (rfl | rfl | rfl)
      · rw [(List.mem_replicate.mp h).2]; decide
      · rw [(List.mem_replicate.mp h).2]; trivial
      · decide
      · exact symOp_lt_nine (.test f)
      · decide
    · rcases hj with (h | h) | (rfl | rfl | rfl)
      · rw [(List.mem_replicate.mp h).2]; decide
      · rw [(List.mem_replicate.mp h).2]; trivial
      · decide
      · exact symOp_lt_nine (.test f)
      · decide
  cases isFwd
  · cases x with
    | mul f =>
      simp only [Bool.false_eq_true, ↓reduceIte, bwdMidSeqs, List.mem_singleton] at hu; subst hu
      rcases (by simpa using hi : i = .pop symHash ∨ i = .pop (symOp (.mul f)) ∨
        i = .push symHash) with rfl | rfl | rfl
      · decide
      · exact symOp_lt_nine (.mul f)
      · decide
    | div f =>
      simp only [Bool.false_eq_true, ↓reduceIte, bwdMidSeqs, List.mem_singleton] at hu; subst hu
      rcases (by simpa using hi : i = .pop symHash ∨ i = .pop (symOp (.div f)) ∨
        i = .push symHash) with rfl | rfl | rfl
      · decide
      · exact symOp_lt_nine (.div f)
      · decide
    | test f =>
      cases f <;> simp only [Bool.false_eq_true, ↓reduceIte, bwdMidSeqs, List.mem_cons,
        List.not_mem_nil, or_false] at hu
      · subst hu; exact htest .two 1 false i hi
      · rcases hu with rfl | rfl
        · exact htest .three 1 false i hi
        · exact htest .three 2 false i hi
  · cases x with
    | mul f =>
      simp only [↓reduceIte, fwdMidSeqs, List.mem_singleton] at hu; subst hu
      rcases (by simpa using hi : i = .pop symHash ∨ i = .push (symOp (.mul f)) ∨
        i = .push symHash) with rfl | rfl | rfl
      · decide
      · exact symOp_lt_nine (.mul f)
      · decide
    | div f =>
      simp only [↓reduceIte, fwdMidSeqs, List.mem_singleton] at hu; subst hu
      rcases (by simpa using hi : i = .pop symHash ∨ i = .push (symOp (.div f)) ∨
        i = .push symHash) with rfl | rfl | rfl
      · decide
      · exact symOp_lt_nine (.div f)
      · decide
    | test f =>
      cases f <;> simp only [↓reduceIte, fwdMidSeqs, List.mem_cons, List.not_mem_nil, or_false] at hu
      · subst hu; exact htest .two 1 true i hi
      · rcases hu with rfl | rfl
        · exact htest .three 1 true i hi
        · exact htest .three 2 true i hi

end PNP.SchmitzZ19WeakMonotoneRelationsCore
