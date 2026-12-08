/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Relation
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.WellQuasiOrder
import PNP.Dershowitz82KruskalAndSimplCore
import PNP.MPW92PiCalculusSyntaxCore
import PNP.WSTSBackwardCoverabilityCore

/-!
# Depth-Bounded `π`-Calculus Core: Annotated Guarded Syntax, Active Graphs, & Nested-Multiset WSTS

This module establishes the syntactic, operational, graph-theoretic, and well-structured transition
system (WSTS) foundations for depth-bounded and hierarchical `π`-calculus processes, following:

- R. Meyer, *"On boundedness in depth in the `π`-calculus"*, in *IFIP TCS 2008*, IFIP **273**,
  pp. 477–489, Springer, 2008, `doi:10.1007/978-0-387-09680-3_32`.
- E. D'Osualdo and C.-H. Luke Ong, *"On Hierarchical Communication Topologies in the
  `π`-calculus"*, in *ESOP 2016*, LNCS **9632**, pp. 149–175, Springer, 2016,
  `doi:10.1007/978-3-662-49498-1_7`.

## Architecture & Prior-Art Credit

- **Live `π`-Calculus & WSTS Credit:** This development builds strictly on top of (and never
  duplicates) the repository's monadic `π`-calculus syntax and reduction development
  (`PNP.MPW92PiCalculusSyntaxCore`, `PNP.MPW92ReductionAndStructCongCore`,
  `PNP.MPW92MobilityAndEncodingTheorem`, `PNP.PiCalculusMobileMPW92Atlas`), well-quasi-order
  Higman/Kruskal engine (`PNP.Dershowitz82KruskalAndSimplCore`), and abstract WSTS backward
  coverability engine (`PNP.WSTSBackwardCoverabilityCore`). It also credits the `atlas-lean`
  `PiCalculus` de Bruijn conventions and `WSTS` definitions
  (`https://github.com/facebookresearch/atlas-lean`).
- **Annotated Guarded Calculus (`Sections 1–2`):** Implements the monadic `π`-calculus with
  guarded choice `M ::= 0 | π.P | M + M`, guarded replication `!M`, and restriction annotations
  `ν(x : t).P` matching D'Osualdo & Ong (ESOP 2016, Definitions 1–4). Plain terms are
  `Term := Proc Unit`, with erasure `Proc.erase`, structural congruence `Cong` / `ChoiceCong`,
  re-annotation `Reannot`, annotated/plain reduction `Reduces`, nesting depth `Proc.nestNu`,
  congruence-invariant depth `Term.depth`, and `DepthBounded`.
- **Labeled Active Restriction Hypergraph & Depth Lower Bounds (`Sections 3–4`):** Indexes active
  restrictions structurally via `Proc.NuPos`, defines the labeled active restriction co-occurrence
  hypergraph (`nuLabel`, `nuEncloses`, `activeEdges`, `NuAdj`), and proves that structural
  congruence preserves the non-isolated labeled active hypergraph up to label-preserving
  isomorphism (`Cong.activeGraphEquiv`). Derives both the single-edge restriction bound
  (`edge_nu_card_le_nestNu`, proving the strict depth hierarchy
  `IsKDepthBounded (k + 1) ∧ ¬ IsKDepthBounded k`) and the elimination-tree path bound
  (`simplePath_len_lt_two_pow_nestNu`), proving constructively that an explicit chain-spawning
  guarded `π`-term `chainGen` is not depth-bounded (`not_depthBounded_chainGen`).
- **Meyer (2008) Depth-`k` Nested-Multiset Forests & WSTS (`Section 5`):** Formalizes depth-`k`
  nested-multiset restriction forests `NestedForest Σ k`, proves the permutation-invariant
  multiset-tree embedding `NestedEmb Σ k` is a well-quasi-order for every finite `Σ` and every `k`
  (`nestedEmb_isWQO`, via `PNP.Dershowitz82KruskalAndSimplCore.higman_lemma`), and instantiates
  `PNP.WSTSBackwardCoverability.WSTS` for depth-`k` `π`-forest transition systems
  (`DepthKPiSystem.toWSTS`).
-/

set_option autoImplicit false

namespace PNP.DepthBoundedPiCalculusCore

open Relation
open PNP.Dershowitz82KruskalAndSimplCore (IsWQO isWQO_eq_of_finite isWQO_mono isWQO_prod
  higman_lemma)
open PNP.Dershowitz82TermOrderCore (ListEmb)
open PNP.WSTSBackwardCoverability (WSTS)

universe u v

/-! ## Section 1: De Bruijn Channel Names, Lifting, Substitution, and Swapping -/

/-- A channel name in the guarded `π`-calculus: either a free constant channel `const n` or
the `i`-th enclosing binder `var i` (bound by an enclosing input `a(x)` or restriction `νx`). -/
inductive Name where
  -- Free channel constant identified by natural-number index `n`.
  | const (n : ℕ) : Name
  -- Bound de Bruijn variable referring to the `i`-th enclosing binder.
  | var (i : ℕ) : Name
  deriving DecidableEq, Repr

/-- Shift free de Bruijn variables at or above `cutoff` up by one, leaving constants and inner
variables below `cutoff` unchanged. -/
def liftName (cutoff : ℕ) : Name → Name
  | .const n => .const n
  | .var i => if cutoff ≤ i then .var (i + 1) else .var i

/-- Substitute the channel `n` for de Bruijn variable `cutoff`, leaving variables below `cutoff`
unchanged and lowering variables above `cutoff` by one. -/
def substName (n : Name) : ℕ → Name → Name
  | _, .const m => .const m
  | cutoff, .var i =>
      if i < cutoff then .var i
      else if i = cutoff then n
      else .var (i - 1)

/-- Transpose adjacent de Bruijn variables `cutoff` and `cutoff + 1`, leaving all other variables
and constants fixed. -/
def swapNameAt (cutoff : ℕ) : Name → Name
  | .const n => .const n
  | .var i =>
      if i = cutoff then .var (cutoff + 1)
      else if i = cutoff + 1 then .var cutoff
      else .var i

/-- `swapNameAt cutoff` is an involution on `Name`. -/
@[simp] theorem swapNameAt_swapNameAt (cutoff : ℕ) (x : Name) :
    swapNameAt cutoff (swapNameAt cutoff x) = x := by
  cases x with
  | const n => rfl
  | var i =>
    by_cases h1 : i = cutoff
    · subst h1; simp [swapNameAt]
    · by_cases h2 : i = cutoff + 1
      · subst h2; simp [swapNameAt]
      · simp [swapNameAt, h1, h2]

/-- `substName n cutoff` cancels `liftName cutoff`. -/
@[simp] theorem substName_liftName (n : Name) (cutoff : ℕ) (x : Name) :
    substName n cutoff (liftName cutoff x) = x := by
  cases x with
  | const m => rfl
  | var i =>
    by_cases h : cutoff ≤ i
    · have h1 : ¬ i + 1 < cutoff := by omega
      have h2 : i + 1 ≠ cutoff := by omega
      simp [liftName, substName, h, h1, h2]
    · have h1 : i < cutoff := by omega
      simp [liftName, substName, h, h1]

/-- `liftName cutoff` never produces `Name.var cutoff`. -/
theorem liftName_ne_var (cutoff : ℕ) (x : Name) :
    liftName cutoff x ≠ .var cutoff := by
  cases x with
  | const n => simp [liftName]
  | var i =>
    by_cases h : cutoff ≤ i
    · simp only [liftName, h, ↓reduceIte, ne_eq, Name.var.injEq]; omega
    · simp only [liftName, h, ↓reduceIte, ne_eq, Name.var.injEq]; omega

/-- `liftName cutoff` is injective on `Name`. -/
theorem liftName_injective (cutoff : ℕ) : Function.Injective (liftName cutoff) := by
  intro x y h
  cases x with
  | const m =>
    cases y with
    | const n => simpa [liftName] using h
    | var j => simp only [liftName] at h; split_ifs at h
  | var i =>
    cases y with
    | const n => simp only [liftName] at h; split_ifs at h
    | var j =>
      simp only [liftName] at h
      split_ifs at h <;> simp only [Name.var.injEq] at h ⊢ <;> omega

/-- `swapNameAt cutoff` is injective on `Name`. -/
theorem swapNameAt_injective (cutoff : ℕ) : Function.Injective (swapNameAt cutoff) := by
  intro x y h
  have := congrArg (swapNameAt cutoff) h
  simpa using this

/-- The free de Bruijn variable indices of a channel name (`∅` for a constant, `{i}` for `var i`). -/
def Name.freeVars : Name → Finset ℕ
  | .const _ => ∅
  | .var i => {i}

/-- Shift every index in a finite set of de Bruijn variables down by one, dropping `0`. -/
def shiftDown (S : Finset ℕ) : Finset ℕ :=
  (S.erase 0).image (· - 1)

/-- Membership characterization of `shiftDown`: `k ∈ shiftDown S ↔ k + 1 ∈ S`. -/
@[simp] theorem mem_shiftDown {S : Finset ℕ} {k : ℕ} :
    k ∈ shiftDown S ↔ k + 1 ∈ S := by
  simp only [shiftDown, Finset.mem_image, Finset.mem_erase]
  constructor
  · rintro ⟨m, ⟨hm0, hmS⟩, rfl⟩
    have : m - 1 + 1 = m := by omega
    rwa [this]
  · intro h
    exact ⟨k + 1, ⟨Nat.succ_ne_zero k, h⟩, Nat.add_sub_cancel k 1⟩

/-- `shiftDown` of the empty set is empty. -/
@[simp] theorem shiftDown_empty : shiftDown ∅ = ∅ := by
  ext k; simp

/-- `shiftDown` distributes over finite set union. -/
@[simp] theorem shiftDown_union (S₁ S₂ : Finset ℕ) :
    shiftDown (S₁ ∪ S₂) = shiftDown S₁ ∪ shiftDown S₂ := by
  ext k; simp

/-- Lift every de Bruijn variable at or above `cutoff` by one inside a `Finset ℕ`. -/
def liftVarSet (cutoff : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.image (fun i => if cutoff ≤ i then i + 1 else i)

/-- `liftVarSet` distributes over `Finset` union. -/
@[simp] theorem liftVarSet_union (cutoff : ℕ) (S₁ S₂ : Finset ℕ) :
    liftVarSet cutoff (S₁ ∪ S₂) = liftVarSet cutoff S₁ ∪ liftVarSet cutoff S₂ := by
  simp [liftVarSet, Finset.image_union]

/-- `liftVarSet` of `∅` is `∅`. -/
@[simp] theorem liftVarSet_empty (cutoff : ℕ) : liftVarSet cutoff ∅ = ∅ := by
  simp [liftVarSet]

/-- `liftVarSet` commutes with `Name.freeVars` and `liftName`. -/
@[simp] theorem freeVars_liftName (cutoff : ℕ) (x : Name) :
    (liftName cutoff x).freeVars = liftVarSet cutoff x.freeVars := by
  cases x with
  | const _ => simp [liftName, Name.freeVars, liftVarSet]
  | var i =>
    simp only [liftName, Name.freeVars, liftVarSet, Finset.image_singleton]
    split_ifs <;> rfl

/-- Membership characterization for `liftVarSet 0`. -/
@[simp] theorem mem_liftVarSet_zero {S : Finset ℕ} {k : ℕ} :
    k ∈ liftVarSet 0 S ↔ ∃ i ∈ S, i + 1 = k := by
  simp [liftVarSet]

/-- `0` never belongs to `liftVarSet 0 S`. -/
@[simp] theorem zero_not_mem_liftVarSet_zero (S : Finset ℕ) :
    0 ∉ liftVarSet 0 S := by
  simp [liftVarSet]

/-- `shiftDown` cancels `liftVarSet 0`. -/
@[simp] theorem shiftDown_liftVarSet_zero (S : Finset ℕ) :
    shiftDown (liftVarSet 0 S) = S := by
  ext k
  simp [mem_shiftDown, mem_liftVarSet_zero]

/-- `shiftDown` commutes with `liftVarSet` at incremented cutoff. -/
theorem shiftDown_liftVarSet_succ (cutoff : ℕ) (S : Finset ℕ) :
    shiftDown (liftVarSet (cutoff + 1) S) = liftVarSet cutoff (shiftDown S) := by
  ext k
  simp only [mem_shiftDown, liftVarSet, Finset.mem_image]
  constructor
  · rintro ⟨i, hiS, hi⟩
    by_cases hle : cutoff + 1 ≤ i
    · simp only [hle, ↓reduceIte] at hi
      have hik : i = k := by omega
      subst hik
      refine ⟨i - 1, ?_, ?_⟩
      · have h1 : i - 1 + 1 = i := by omega
        rwa [h1]
      · split_ifs <;> omega
    · simp only [hle, ↓reduceIte] at hi
      refine ⟨k, ?_, ?_⟩
      · rwa [← hi]
      · split_ifs <;> omega
  · rintro ⟨j, hj, hjk⟩
    refine ⟨j + 1, hj, ?_⟩
    split_ifs at hjk ⊢ <;> omega

/-- Transpose `cutoff` and `cutoff + 1` inside a `Finset ℕ`. -/
def swapVarSet (cutoff : ℕ) (S : Finset ℕ) : Finset ℕ :=
  S.image (fun i => if i = cutoff then cutoff + 1 else if i = cutoff + 1 then cutoff else i)

/-- `swapVarSet` distributes over `Finset` union. -/
@[simp] theorem swapVarSet_union (cutoff : ℕ) (S₁ S₂ : Finset ℕ) :
    swapVarSet cutoff (S₁ ∪ S₂) = swapVarSet cutoff S₁ ∪ swapVarSet cutoff S₂ := by
  simp [swapVarSet, Finset.image_union]

/-- `swapVarSet` of `∅` is `∅`. -/
@[simp] theorem swapVarSet_empty (cutoff : ℕ) : swapVarSet cutoff ∅ = ∅ := by
  simp [swapVarSet]

/-- `swapVarSet` commutes with `Name.freeVars` and `swapNameAt`. -/
@[simp] theorem freeVars_swapNameAt (cutoff : ℕ) (x : Name) :
    (swapNameAt cutoff x).freeVars = swapVarSet cutoff x.freeVars := by
  cases x with
  | const _ => simp [swapNameAt, Name.freeVars, swapVarSet]
  | var i =>
    simp only [swapNameAt, Name.freeVars, swapVarSet, Finset.image_singleton]
    split_ifs <;> rfl

/-- `shiftDown` commutes with `swapVarSet` at incremented cutoff. -/
theorem shiftDown_swapVarSet_succ (cutoff : ℕ) (S : Finset ℕ) :
    shiftDown (swapVarSet (cutoff + 1) S) = swapVarSet cutoff (shiftDown S) := by
  ext k
  simp only [mem_shiftDown, swapVarSet, Finset.mem_image]
  constructor
  · rintro ⟨i, hiS, hi⟩
    by_cases h1 : i = cutoff + 1
    · simp only [h1, ↓reduceIte] at hi
      refine ⟨cutoff, by rwa [← h1], ?_⟩
      simp only [↓reduceIte]; omega
    · by_cases h2 : i = cutoff + 2
      · simp only [h2, ↓reduceIte] at hi
        have hne0 : cutoff + 2 ≠ cutoff + 1 := by omega
        simp only [hne0, ↓reduceIte] at hi
        refine ⟨cutoff + 1, by rwa [← h2], ?_⟩
        have hne : cutoff + 1 ≠ cutoff := by omega
        simp only [hne, ↓reduceIte]
        omega
      · simp only [h1, h2, ↓reduceIte] at hi
        refine ⟨k, by rwa [← hi], ?_⟩
        have hk1 : k ≠ cutoff := by omega
        have hk2 : k ≠ cutoff + 1 := by omega
        simp only [hk1, hk2, ↓reduceIte]
  · rintro ⟨j, hj, hjk⟩
    refine ⟨j + 1, hj, ?_⟩
    split_ifs at hjk ⊢ <;> omega

/-- Double `shiftDown` is invariant under `swapVarSet 0`. -/
theorem shiftDown_shiftDown_swapVarSet_zero (S : Finset ℕ) :
    shiftDown (shiftDown (swapVarSet 0 S)) = shiftDown (shiftDown S) := by
  ext k
  simp only [mem_shiftDown, swapVarSet, Finset.mem_image]
  constructor
  · rintro ⟨i, hiS, hi⟩
    by_cases h0 : i = 0
    · simp only [h0, ↓reduceIte] at hi; omega
    · by_cases h1 : i = 1
      · simp only [h1, ↓reduceIte] at hi
        have : (if (1 : ℕ) = 0 then 1 else 0) = 0 := rfl
        rw [this] at hi; omega
      · simp only [h0, h1, ↓reduceIte] at hi; rwa [← hi]
  · intro hk
    refine ⟨k + 2, hk, ?_⟩
    have h0 : k + 2 ≠ 0 := by omega
    have h1 : k + 2 ≠ 1 := by omega
    simp only [h0, h1, ↓reduceIte]

/-! ## Section 2: Annotated Guarded-Choice Guarded-Replication `π`-Calculus -/

/-- Guarded action prefixes: channel input `a(0)`, channel output `ā⟨b⟩`, or silent action `τ`. -/
inductive Prefix where
  -- Input prefix `a(0)` binding de Bruijn variable `0` in its continuation.
  | inp (a : Name) : Prefix
  -- Output prefix `ā⟨b⟩` sending name `b` along channel `a`.
  | out (a b : Name) : Prefix
  -- Silent internal prefix `τ`.
  | tau : Prefix
  deriving DecidableEq, Repr

/-- Number of de Bruijn variables bound by a prefix in its continuation (`1` for `inp`, `0`
otherwise). -/
def Prefix.binders : Prefix → ℕ
  | .inp _ => 1
  | .out _ _ => 0
  | .tau => 0

/-- Apply a binder-depth-indexed renaming `f k` to all names appearing in a prefix. -/
def Prefix.rename (f : ℕ → Name → Name) (k : ℕ) : Prefix → Prefix
  | .inp a => .inp (f k a)
  | .out a b => .out (f k a) (f k b)
  | .tau => .tau

/-- Free de Bruijn variables of a prefix. -/
def Prefix.freeVars : Prefix → Finset ℕ
  | .inp a => a.freeVars
  | .out a b => a.freeVars ∪ b.freeVars
  | .tau => ∅

mutual
/-- Annotated processes of the guarded-choice, guarded-replication monadic `π`-calculus
(D'Osualdo & Ong, ESOP 2016, Section 2–3), with each restriction carrying a label `t : T`. -/
inductive Proc (T : Type u) : Type u where
  -- Inactive (nil) process `0`.
  | nil : Proc T
  -- Annotated channel restriction `ν(0 : t).P`, binding variable `0` in `P`.
  | nu (t : T) (P : Proc T) : Proc T
  -- Parallel composition `P ∥ Q`.
  | par (P Q : Proc T) : Proc T
  -- Guarded choice process `M`.
  | choice (M : Choice T) : Proc T
  -- Guarded replication `!M`.
  | repl (M : Choice T) : Proc T

/-- Guarded sums `M ::= 0 | π.P | M + M`, with `Choice.nil` serving as neutral element for `+`. -/
inductive Choice (T : Type u) : Type u where
  -- Empty guarded choice `0`, neutral for `+` and congruent as a process to `Proc.nil`.
  | nil : Choice T
  -- Action-prefixed continuation `π.P`.
  | prefix (π : Prefix) (P : Proc T) : Choice T
  -- Nondeterministic choice `M + N`.
  | sum (M N : Choice T) : Choice T
end

mutual
/-- Apply a depth-indexed name map `f` across all name occurrences in a process, leaving
restriction annotations untouched. -/
def Proc.rename {T : Type u} (f : ℕ → Name → Name) (k : ℕ) : Proc T → Proc T
  | .nil => .nil
  | .nu t P => .nu t (Proc.rename f (k + 1) P)
  | .par P Q => .par (Proc.rename f k P) (Proc.rename f k Q)
  | .choice M => .choice (Choice.rename f k M)
  | .repl M => .repl (Choice.rename f k M)

/-- Apply a depth-indexed name map `f` across all name occurrences in a guarded choice. -/
def Choice.rename {T : Type u} (f : ℕ → Name → Name) (k : ℕ) : Choice T → Choice T
  | .nil => .nil
  | .prefix π P => .prefix (π.rename f k) (Proc.rename f (k + π.binders) P)
  | .sum M N => .sum (Choice.rename f k M) (Choice.rename f k N)
end

mutual
/-- Relabel every restriction annotation in a process by `g`, preserving structure and names. -/
def Proc.relabel {T : Type u} {U : Type v} (g : T → U) : Proc T → Proc U
  | .nil => .nil
  | .nu t P => .nu (g t) (Proc.relabel g P)
  | .par P Q => .par (Proc.relabel g P) (Proc.relabel g Q)
  | .choice M => .choice (Choice.relabel g M)
  | .repl M => .repl (Choice.relabel g M)

/-- Relabel every restriction annotation inside a guarded choice by `g`. -/
def Choice.relabel {T : Type u} {U : Type v} (g : T → U) : Choice T → Choice U
  | .nil => .nil
  | .prefix π P => .prefix π (Proc.relabel g P)
  | .sum M N => .sum (Choice.relabel g M) (Choice.relabel g N)
end

/-- Plain (unannotated) `π`-calculus terms, obtained by instantiating labels with `Unit`. -/
abbrev Term : Type := Proc Unit

/-- Type erasure: forget every restriction annotation to obtain a plain `Term`. -/
def Proc.erase {T : Type u} (P : Proc T) : Term :=
  P.relabel (fun _ => ())

/-- Type erasure on guarded choices. -/
def Choice.erase {T : Type u} (M : Choice T) : Choice Unit :=
  M.relabel (fun _ => ())

/-- Lift free variables at or above `c` by one across a process. -/
@[reducible] def Proc.lift {T : Type u} (c : ℕ) : Proc T → Proc T :=
  Proc.rename (fun k => liftName (c + k)) 0

/-- Substitute channel `b` for variable `0` across a process, lowering outer variables by one. -/
def Proc.subst {T : Type u} (P : Proc T) (b : Name) : Proc T :=
  Proc.rename (fun k => substName ((liftName 0)^[k] b) k) 0 P

/-- Swap the two innermost free variables `0` and `1` across a process. -/
@[reducible] def Proc.swap {T : Type u} : Proc T → Proc T :=
  Proc.rename (fun k => swapNameAt k) 0

mutual
/-- `Proc.relabel` commutes with `Proc.rename`. -/
theorem Proc.relabel_rename {T : Type u} {U : Type v} (g : T → U)
    (f : ℕ → Name → Name) (k : ℕ) : (P : Proc T) →
    (Proc.rename f k P).relabel g = Proc.rename f k (P.relabel g)
  | .nil => rfl
  | .nu t P => by
    simp only [Proc.rename, Proc.relabel]
    rw [Proc.relabel_rename g f (k + 1) P]
  | .par P Q => by
    simp only [Proc.rename, Proc.relabel]
    rw [Proc.relabel_rename g f k P, Proc.relabel_rename g f k Q]
  | .choice M => congrArg Proc.choice (Choice.relabel_rename g f k M)
  | .repl M => congrArg Proc.repl (Choice.relabel_rename g f k M)

/-- `Choice.relabel` commutes with `Choice.rename`. -/
theorem Choice.relabel_rename {T : Type u} {U : Type v} (g : T → U)
    (f : ℕ → Name → Name) (k : ℕ) : (M : Choice T) →
    (Choice.rename f k M).relabel g = Choice.rename f k (M.relabel g)
  | .nil => rfl
  | .prefix π P => by
    simp only [Choice.rename, Choice.relabel]
    exact congrArg (Choice.prefix _) (Proc.relabel_rename g f (k + π.binders) P)
  | .sum M N => by
    simp only [Choice.rename, Choice.relabel]
    rw [Choice.relabel_rename g f k M, Choice.relabel_rename g f k N]
end

/-- `Proc.relabel` commutes with `Proc.lift`. -/
theorem Proc.relabel_lift {T : Type u} {U : Type v} (g : T → U) (c : ℕ) (P : Proc T) :
    (P.lift c).relabel g = (P.relabel g).lift c :=
  Proc.relabel_rename g (fun k => liftName (c + k)) 0 P

/-- `Proc.relabel` commutes with `Proc.subst`. -/
theorem Proc.relabel_subst {T : Type u} {U : Type v} (g : T → U) (P : Proc T) (b : Name) :
    (P.subst b).relabel g = (P.relabel g).subst b :=
  Proc.relabel_rename g (fun k => substName ((liftName 0)^[k] b) k) 0 P

/-- `Proc.relabel` commutes with `Proc.swap`. -/
theorem Proc.relabel_swap {T : Type u} {U : Type v} (g : T → U) (P : Proc T) :
    P.swap.relabel g = (P.relabel g).swap :=
  Proc.relabel_rename g (fun k => swapNameAt k) 0 P

/-- `Proc.erase` commutes with `Proc.lift`. -/
@[simp] theorem Proc.erase_lift {T : Type u} (c : ℕ) (P : Proc T) :
    (P.lift c).erase = P.erase.lift c :=
  Proc.relabel_lift (fun _ => ()) c P

/-- `Proc.erase` commutes with `Proc.subst`. -/
@[simp] theorem Proc.erase_subst {T : Type u} (P : Proc T) (b : Name) :
    (P.subst b).erase = P.erase.subst b :=
  Proc.relabel_subst (fun _ => ()) P b

/-- `Proc.erase` commutes with `Proc.swap`. -/
@[simp] theorem Proc.erase_swap {T : Type u} (P : Proc T) :
    P.swap.erase = P.erase.swap :=
  Proc.relabel_swap (fun _ => ()) P

mutual
/-- Relabeling by `id` is the identity on `Proc T`. -/
theorem Proc.relabel_id {T : Type u} : (P : Proc T) → P.relabel id = P
  | .nil => rfl
  | .nu t P => by simp only [Proc.relabel, id, Proc.relabel_id P]
  | .par P Q => by simp only [Proc.relabel, Proc.relabel_id P, Proc.relabel_id Q]
  | .choice M => congrArg Proc.choice (Choice.relabel_id M)
  | .repl M => congrArg Proc.repl (Choice.relabel_id M)

/-- Relabeling by `id` is the identity on `Choice T`. -/
theorem Choice.relabel_id {T : Type u} : (M : Choice T) → M.relabel id = M
  | .nil => rfl
  | .prefix π P => congrArg (Choice.prefix π) (Proc.relabel_id P)
  | .sum M N => by simp only [Choice.relabel, Choice.relabel_id M, Choice.relabel_id N]
end

/-- Erasing a plain `Term` is the identity. -/
@[simp] theorem Term.erase_eq_self (P : Term) : P.erase = P := by
  have h : (fun _ : Unit => ()) = id := by funext u; cases u; rfl
  simpa [Proc.erase, h] using Proc.relabel_id P

/-- Embed a process from `PNP.MPW92PiCalculusSyntaxCore.PiProc` into plain `Term` by mapping
de Bruijn indices to `Name.var` (with unguarded replications placed under a `τ`-guard),
connecting the depth-bounded calculus directly to live `MPW92` syntax. -/
def embedMPW92 : PNP.MPW92PiCalculusSyntaxCore.PiProc → Term
  | .zero => .nil
  | .out x y P => .choice (.prefix (.out (.var x) (.var y)) (embedMPW92 P))
  | .inp x P => .choice (.prefix (.inp (.var x)) (embedMPW92 P))
  | .tau P => .choice (.prefix .tau (embedMPW92 P))
  | .par P Q => .par (embedMPW92 P) (embedMPW92 Q)
  | .nu P => .nu () (embedMPW92 P)
  | .rep P => .repl (.prefix .tau (embedMPW92 P))

/-- `embedMPW92` maps `MPW92.PiProc.zero` to `Proc.nil`. -/
@[simp] theorem embedMPW92_zero : embedMPW92 .zero = .nil := rfl

/-- `embedMPW92` preserves restriction constructors. -/
@[simp] theorem embedMPW92_nu (P : PNP.MPW92PiCalculusSyntaxCore.PiProc) :
    embedMPW92 (.nu P) = .nu () (embedMPW92 P) := rfl

mutual
/-- Structural congruence `P ≡ Q` on annotated `π`-calculus processes (D'Osualdo & Ong, ESOP 2016,
Definition 1). Labels travel with their restrictions under `nu_swap`, `scope`, and congruence. -/
inductive Cong {T : Type u} : Proc T → Proc T → Prop where
  -- Reflexivity.
  | refl (P : Proc T) : Cong P P
  -- Symmetry.
  | symm {P Q : Proc T} : Cong P Q → Cong Q P
  -- Transitivity.
  | trans {P Q R : Proc T} : Cong P Q → Cong Q R → Cong P R
  -- Commutativity of parallel composition.
  | par_comm (P Q : Proc T) : Cong (.par P Q) (.par Q P)
  -- Associativity of parallel composition.
  | par_assoc (P Q R : Proc T) : Cong (.par (.par P Q) R) (.par P (.par Q R))
  -- Neutrality of `0` for parallel composition.
  | par_nil (P : Proc T) : Cong (.par P .nil) P
  -- The empty guarded choice is congruent to `0`.
  | choice_nil : Cong (.choice .nil) .nil
  -- Garbage collection of an unused restriction around `0`.
  | nu_nil (t : T) : Cong (.nu t .nil) .nil
  -- Commutation of adjacent restrictions with de Bruijn swap.
  | nu_swap (s t : T) (P : Proc T) : Cong (.nu s (.nu t P)) (.nu t (.nu s P.swap))
  -- Unfolding of guarded replication `!M ≡ M ∥ !M`.
  | repl_unfold (M : Choice T) : Cong (.repl M) (.par (.choice M) (.repl M))
  -- Scope extrusion `P ∥ ν(x : t).Q ≡ ν(x : t).(P.lift 0 ∥ Q)`.
  | scope (t : T) (P Q : Proc T) : Cong (.par P (.nu t Q)) (.nu t (.par (P.lift 0) Q))
  -- Congruence under restriction.
  | nu_cong (t : T) {P P' : Proc T} : Cong P P' → Cong (.nu t P) (.nu t P')
  -- Congruence under parallel composition.
  | par_cong {P P' Q Q' : Proc T} : Cong P P' → Cong Q Q' → Cong (.par P Q) (.par P' Q')
  -- Congruence under guarded choice.
  | choice_cong {M M' : Choice T} : ChoiceCong M M' → Cong (.choice M) (.choice M')
  -- Congruence under guarded replication.
  | repl_cong {M M' : Choice T} : ChoiceCong M M' → Cong (.repl M) (.repl M')

/-- Structural congruence on guarded choices: associative-commutative monoid laws for `+` with
empty choice `Choice.nil` plus congruence inside prefixes and sums. -/
inductive ChoiceCong {T : Type u} : Choice T → Choice T → Prop where
  -- Reflexivity.
  | refl (M : Choice T) : ChoiceCong M M
  -- Symmetry.
  | symm {M N : Choice T} : ChoiceCong M N → ChoiceCong N M
  -- Transitivity.
  | trans {M N L : Choice T} : ChoiceCong M N → ChoiceCong N L → ChoiceCong M L
  -- Commutativity of `+`.
  | sum_comm (M N : Choice T) : ChoiceCong (.sum M N) (.sum N M)
  -- Associativity of `+`.
  | sum_assoc (M N L : Choice T) : ChoiceCong (.sum (.sum M N) L) (.sum M (.sum N L))
  -- Neutrality of `Choice.nil` for `+`.
  | sum_nil (M : Choice T) : ChoiceCong (.sum M .nil) M
  -- Congruence under `+`.
  | sum_cong {M M' N N' : Choice T} :
      ChoiceCong M M' → ChoiceCong N N' → ChoiceCong (.sum M N) (.sum M' N')
  -- Congruence under a prefix continuation.
  | prefix_cong (π : Prefix) {P P' : Proc T} :
      Cong P P' → ChoiceCong (.prefix π P) (.prefix π P')
end

mutual
/-- `Proc.relabel` preserves structural congruence `Cong`. -/
theorem Cong.relabel {T : Type u} {U : Type v} (g : T → U) {P Q : Proc T} :
    Cong P Q → Cong (P.relabel g) (Q.relabel g)
  | .refl _ => .refl _
  | .symm h => .symm (Cong.relabel g h)
  | .trans h₁ h₂ => .trans (Cong.relabel g h₁) (Cong.relabel g h₂)
  | .par_comm _ _ => .par_comm _ _
  | .par_assoc _ _ _ => .par_assoc _ _ _
  | .par_nil _ => .par_nil _
  | .choice_nil => .choice_nil
  | .nu_nil t => .nu_nil (g t)
  | .nu_swap s t P => by
    simpa only [Proc.relabel, Proc.relabel_swap] using Cong.nu_swap (g s) (g t) (P.relabel g)
  | .repl_unfold _ => .repl_unfold _
  | .scope t P Q => by
    simpa only [Proc.relabel, Proc.relabel_lift] using
      Cong.scope (g t) (P.relabel g) (Q.relabel g)
  | .nu_cong t h => .nu_cong (g t) (Cong.relabel g h)
  | .par_cong h₁ h₂ => .par_cong (Cong.relabel g h₁) (Cong.relabel g h₂)
  | .choice_cong hM => .choice_cong (ChoiceCong.relabel g hM)
  | .repl_cong hM => .repl_cong (ChoiceCong.relabel g hM)

/-- `Choice.relabel` preserves structural congruence `ChoiceCong`. -/
theorem ChoiceCong.relabel {T : Type u} {U : Type v} (g : T → U) {M N : Choice T} :
    ChoiceCong M N → ChoiceCong (M.relabel g) (N.relabel g)
  | .refl _ => .refl _
  | .symm h => .symm (ChoiceCong.relabel g h)
  | .trans h₁ h₂ => .trans (ChoiceCong.relabel g h₁) (ChoiceCong.relabel g h₂)
  | .sum_comm _ _ => .sum_comm _ _
  | .sum_assoc _ _ _ => .sum_assoc _ _ _
  | .sum_nil _ => .sum_nil _
  | .sum_cong h₁ h₂ => .sum_cong (ChoiceCong.relabel g h₁) (ChoiceCong.relabel g h₂)
  | .prefix_cong π hP => .prefix_cong π (Cong.relabel g hP)
end

/-- Type erasure preserves structural congruence. -/
theorem Cong.erase {T : Type u} {P Q : Proc T} (h : Cong P Q) : Cong P.erase Q.erase :=
  h.relabel (fun _ => ())

/-- Branch selection: the guarded choice `M` offers the prefix branch `π.P`. -/
inductive Choice.Offers {T : Type u} : Choice T → Prefix → Proc T → Prop where
  -- A singleton prefix offers itself.
  | prefix (π : Prefix) (P : Proc T) : Choice.Offers (.prefix π P) π P
  -- Left summand branch.
  | left {M : Choice T} {π : Prefix} {P : Proc T} (N : Choice T) :
      Choice.Offers M π P → Choice.Offers (.sum M N) π P
  -- Right summand branch.
  | right {N : Choice T} {π : Prefix} {P : Proc T} (M : Choice T) :
      Choice.Offers N π P → Choice.Offers (.sum M N) π P

/-- Relabeling preserves `Choice.Offers`. -/
theorem Choice.Offers.relabel {T : Type u} {U : Type v} (g : T → U)
    {M : Choice T} {π : Prefix} {P : Proc T} :
    M.Offers π P → (M.relabel g).Offers π (P.relabel g)
  | .prefix π P => .prefix π (P.relabel g)
  | .left N h => .left (N.relabel g) (Choice.Offers.relabel g h)
  | .right M h => .right (M.relabel g) (Choice.Offers.relabel g h)

/-- Re-annotation of active restrictions: `Reannot P P'` holds when `P'` is obtained from `P` by
choosing fresh labels for active restrictions (those not beneath a prefix or replication), keeping
all names and guarded labels identical. -/
inductive Reannot {T : Type u} : Proc T → Proc T → Prop where
  -- Nil re-annotates to nil.
  | nil : Reannot .nil .nil
  -- Active restriction re-annotates its label arbitrarily and recurses into its body.
  | nu (s t : T) {P P' : Proc T} : Reannot P P' → Reannot (.nu s P) (.nu t P')
  -- Parallel composition re-annotates both components.
  | par {P P' Q Q' : Proc T} : Reannot P P' → Reannot Q Q' → Reannot (.par P Q) (.par P' Q')
  -- Guarded choice leaves all guarded labels unchanged.
  | choice (M : Choice T) : Reannot (.choice M) (.choice M)
  -- Guarded replication leaves all guarded labels unchanged.
  | repl (M : Choice T) : Reannot (.repl M) (.repl M)

/-- `Reannot` is reflexive. -/
theorem Reannot.refl {T : Type u} : (P : Proc T) → Reannot P P
  | .nil => .nil
  | .nu t P => .nu t t (Reannot.refl P)
  | .par P Q => .par (Reannot.refl P) (Reannot.refl Q)
  | .choice M => .choice M
  | .repl M => .repl M

/-- `Reannot` preserves type erasure. -/
theorem Reannot.erase_eq {T : Type u} {P P' : Proc T} (h : Reannot P P') :
    P.erase = P'.erase := by
  induction h with
  | nil => rfl
  | nu _ _ _ ih => simp only [Proc.erase, Proc.relabel] at ih ⊢; exact congrArg (Proc.nu ()) ih
  | par _ _ ih₁ ih₂ =>
    simp only [Proc.erase, Proc.relabel] at ih₁ ih₂ ⊢
    rw [ih₁, ih₂]
  | choice _ => rfl
  | repl _ => rfl

/-- Relabeling preserves `Reannot`. -/
theorem Reannot.relabel {T : Type u} {U : Type v} (g : T → U) {P P' : Proc T}
    (h : Reannot P P') : Reannot (P.relabel g) (P'.relabel g) := by
  induction h with
  | nil => exact .nil
  | nu s t _ ih => exact .nu (g s) (g t) ih
  | par _ _ ih₁ ih₂ => exact .par ih₁ ih₂
  | choice M => exact .choice (M.relabel g)
  | repl M => exact .repl (M.relabel g)

/-- Reduction relation `P → Q` on annotated (and plain `Unit`-annotated) `π`-calculus processes
(D'Osualdo & Ong, ESOP 2016, Definition 2 and Section 3). Newly activated restrictions inside fired
continuations may be re-annotated via `Reannot`; all already-active restrictions preserve their
labels. -/
inductive Reduces {T : Type u} : Proc T → Proc T → Prop where
  -- Synchronous channel communication between parallel guarded choices.
  | comm {M N : Choice T} {a b : Name} {P Q P' Q' : Proc T} :
      M.Offers (.out a b) P → N.Offers (.inp a) Q → Reannot P P' → Reannot Q Q' →
      Reduces (.par (.choice M) (.choice N)) (.par P' (Q'.subst b))
  -- Standalone silent `τ`-transition.
  | tau {P P' : Proc T} : Reannot P P' → Reduces (.choice (.prefix .tau P)) P'
  -- Reduction in the left component of a parallel composition.
  | par {P P' : Proc T} (Q : Proc T) : Reduces P P' → Reduces (.par P Q) (.par P' Q)
  -- Reduction underneath an active annotated restriction (preserving its label `t`).
  | nu (t : T) {P P' : Proc T} : Reduces P P' → Reduces (.nu t P) (.nu t P')
  -- Reduction closed under structural congruence.
  | cong {P P' Q Q' : Proc T} : Cong P P' → Reduces P' Q' → Cong Q' Q → Reduces P Q

/-- Type erasure preserves reduction `Reduces`. -/
theorem Reduces.erase {T : Type u} {P Q : Proc T} (h : Reduces P Q) :
    Reduces P.erase Q.erase := by
  induction h with
  | comm hM hN hP hQ =>
    have h1 := hM.relabel (fun _ => ())
    have h2 := hN.relabel (fun _ => ())
    have h3 := hP.relabel (fun _ => ())
    have h4 := hQ.relabel (fun _ => ())
    simpa only [Proc.erase, Proc.relabel, Proc.relabel_subst] using
      Reduces.comm h1 h2 h3 h4
  | tau hP => exact Reduces.tau (hP.relabel (fun _ => ()))
  | par Q _ ih => exact Reduces.par Q.erase ih
  | nu _ _ ih => exact Reduces.nu () ih
  | cong h₁ _ h₂ ih => exact Reduces.cong h₁.erase ih h₂.erase

/-- Nesting depth of active restrictions `nest_ν(P)` (Meyer 2008; D'Osualdo & Ong 2016):
`0` on `nil`, `choice`, `repl`; `1 + nest_ν(P)` on `ν(x : t).P`; `max` on `P ∥ Q`. -/
def Proc.nestNu {T : Type u} : Proc T → ℕ
  | .nil => 0
  | .nu _ P => P.nestNu + 1
  | .par P Q => max P.nestNu Q.nestNu
  | .choice _ => 0
  | .repl _ => 0

/-- Relabeling preserves active restriction nesting `nestNu`. -/
@[simp] theorem Proc.nestNu_relabel {T : Type u} {U : Type v} (g : T → U) : (P : Proc T) →
    (P.relabel g).nestNu = P.nestNu
  | .nil => rfl
  | .nu _ P => by simp [Proc.relabel, Proc.nestNu, Proc.nestNu_relabel g P]
  | .par P Q => by
    simp [Proc.relabel, Proc.nestNu, Proc.nestNu_relabel g P, Proc.nestNu_relabel g Q]
  | .choice _ => rfl
  | .repl _ => rfl

/-- Type erasure preserves active restriction nesting `nestNu`. -/
@[simp] theorem Proc.nestNu_erase {T : Type u} (P : Proc T) :
    P.erase.nestNu = P.nestNu :=
  P.nestNu_relabel (fun _ => ())

/-- Depth of a plain `π`-term: the minimum `nestNu` over its structural congruence class
`depth(Q) = min {nest_ν(Q') | Q' ≡ Q}`. -/
noncomputable def Term.depth (Q : Term) : ℕ :=
  sInf {n | ∃ Q' : Term, Cong Q Q' ∧ Q'.nestNu = n}

/-- The depth of `Q` is at most the `nestNu` of any term structurally congruent to `Q`. -/
theorem Term.depth_le_of_cong {Q Q' : Term} (h : Cong Q Q') : Q.depth ≤ Q'.nestNu :=
  Nat.sInf_le ⟨Q', h, rfl⟩

/-- The depth of `Q` is at most `Q.nestNu`. -/
theorem Term.depth_le_nestNu (Q : Term) : Q.depth ≤ Q.nestNu :=
  Term.depth_le_of_cong (.refl Q)

/-- There exists a structurally congruent representative realizing `Q.depth`. -/
theorem Term.depth_achieved (Q : Term) :
    ∃ Q' : Term, Cong Q Q' ∧ Q'.nestNu = Q.depth :=
  Nat.sInf_mem (s := {n | ∃ Q' : Term, Cong Q Q' ∧ Q'.nestNu = n}) ⟨Q.nestNu, Q, .refl Q, rfl⟩

/-- Structurally congruent terms have equal depth. -/
theorem Term.depth_congr {P Q : Term} (h : Cong P Q) : P.depth = Q.depth := by
  have hset : {n | ∃ P' : Term, Cong P P' ∧ P'.nestNu = n} =
      {n | ∃ Q' : Term, Cong Q Q' ∧ Q'.nestNu = n} := by
    ext n
    exact ⟨fun ⟨R, hPR, hR⟩ => ⟨R, .trans (.symm h) hPR, hR⟩,
      fun ⟨R, hQR, hR⟩ => ⟨R, .trans h hQR, hR⟩⟩
  simp only [Term.depth, hset]

/-- Depth of `Proc.nil` is `0`. -/
@[simp] theorem Term.depth_nil : Term.depth .nil = 0 :=
  Nat.eq_zero_of_le_zero (Term.depth_le_nestNu .nil)

/-- Depth of any guarded choice is `0`. -/
@[simp] theorem Term.depth_choice (M : Choice Unit) : Term.depth (.choice M) = 0 :=
  Nat.eq_zero_of_le_zero (Term.depth_le_nestNu (.choice M))

/-- Depth of any guarded replication is `0`. -/
@[simp] theorem Term.depth_repl (M : Choice Unit) : Term.depth (.repl M) = 0 :=
  Nat.eq_zero_of_le_zero (Term.depth_le_nestNu (.repl M))

/-- Depth of a parallel composition is at most the maximum of its components' depths. -/
theorem Term.depth_par_le (P Q : Term) : Term.depth (.par P Q) ≤ max P.depth Q.depth := by
  obtain ⟨P', hP, hPn⟩ := P.depth_achieved
  obtain ⟨Q', hQ, hQn⟩ := Q.depth_achieved
  calc
    Term.depth (.par P Q) ≤ (Proc.par P' Q').nestNu :=
      Term.depth_le_of_cong (.par_cong hP hQ)
    _ = max P.depth Q.depth := by simp [Proc.nestNu, hPn, hQn]

/-- Depth-boundedness (Meyer 2008; D'Osualdo & Ong 2016, Definition 4): a uniform bound `k` bounds
the depth of every plain term reachable from `P`. -/
def DepthBounded (P : Term) : Prop :=
  ∃ k : ℕ, ∀ Q : Term, ReflTransGen Reduces P Q → Q.depth ≤ k

/-- `k`-depth-boundedness with explicit depth ceiling `k`. -/
def IsKDepthBounded (P : Term) (k : ℕ) : Prop :=
  ∀ Q : Term, ReflTransGen Reduces P Q → Q.depth ≤ k

/-- `DepthBounded P` is equivalent to `∃ k, IsKDepthBounded P k`. -/
theorem depthBounded_iff_exists_k (P : Term) :
    DepthBounded P ↔ ∃ k : ℕ, IsKDepthBounded P k := Iff.rfl

/-- `DepthBounded` is invariant under structural congruence. -/
theorem DepthBounded.of_cong {P Q : Term} (h : Cong P Q) (hP : DepthBounded P) :
    DepthBounded Q := by
  obtain ⟨k, hk⟩ := hP
  refine ⟨k, fun R hQR => ?_⟩
  cases hQR using ReflTransGen.head_induction_on with
  | refl =>
    rw [← Term.depth_congr h]
    exact hk P .refl
  | head hstep hrest =>
    exact hk R (ReflTransGen.head (.cong h hstep (.refl _)) hrest)

/-- Predicate asserting that a choice contains at least one active prefix branch. -/
def Choice.hasPrefix {T : Type u} : Choice T → Bool
  | .nil => false
  | .prefix _ _ => true
  | .sum M N => M.hasPrefix || N.hasPrefix

/-- Predicate asserting that a process contains at least one active (unguarded) prefix branch. -/
def Proc.hasActivePrefix {T : Type u} : Proc T → Bool
  | .nil => false
  | .nu _ P => P.hasActivePrefix
  | .par P Q => P.hasActivePrefix || Q.hasActivePrefix
  | .choice M => M.hasPrefix
  | .repl M => M.hasPrefix

/-- `Choice.rename` preserves `Choice.hasPrefix`. -/
theorem Choice.hasPrefix_rename {T : Type u} (f : ℕ → Name → Name) (k : ℕ) : (M : Choice T) →
    (Choice.rename f k M).hasPrefix = M.hasPrefix
  | .nil => rfl
  | .prefix _ _ => rfl
  | .sum M N => by
    simp [Choice.rename, Choice.hasPrefix, Choice.hasPrefix_rename f k M,
      Choice.hasPrefix_rename f k N]

/-- `Proc.rename` preserves `Proc.hasActivePrefix`. -/
theorem Proc.hasActivePrefix_rename {T : Type u} (f : ℕ → Name → Name) (k : ℕ) : (P : Proc T) →
    (Proc.rename f k P).hasActivePrefix = P.hasActivePrefix
  | .nil => rfl
  | .nu _ P => by simp [Proc.rename, Proc.hasActivePrefix, Proc.hasActivePrefix_rename f (k + 1) P]
  | .par P Q => by
    simp [Proc.rename, Proc.hasActivePrefix, Proc.hasActivePrefix_rename f k P,
      Proc.hasActivePrefix_rename f k Q]
  | .choice M => Choice.hasPrefix_rename f k M
  | .repl M => Choice.hasPrefix_rename f k M

mutual
/-- `ChoiceCong` preserves `Choice.hasPrefix`. -/
theorem ChoiceCong.hasPrefix_eq {T : Type u} {M N : Choice T} :
    ChoiceCong M N → M.hasPrefix = N.hasPrefix
  | .refl _ => rfl
  | .symm h => (ChoiceCong.hasPrefix_eq h).symm
  | .trans h₁ h₂ => (ChoiceCong.hasPrefix_eq h₁).trans (ChoiceCong.hasPrefix_eq h₂)
  | .sum_comm _ _ => by simp [Choice.hasPrefix, Bool.or_comm]
  | .sum_assoc _ _ _ => by simp [Choice.hasPrefix, Bool.or_assoc]
  | .sum_nil _ => by simp [Choice.hasPrefix]
  | .sum_cong h₁ h₂ => by
    simp [Choice.hasPrefix, ChoiceCong.hasPrefix_eq h₁, ChoiceCong.hasPrefix_eq h₂]
  | .prefix_cong _ _ => rfl

/-- Structural congruence `Cong` preserves `Proc.hasActivePrefix`. -/
theorem Cong.hasActivePrefix_eq {T : Type u} {P Q : Proc T} :
    Cong P Q → P.hasActivePrefix = Q.hasActivePrefix
  | .refl _ => rfl
  | .symm h => (Cong.hasActivePrefix_eq h).symm
  | .trans h₁ h₂ => (Cong.hasActivePrefix_eq h₁).trans (Cong.hasActivePrefix_eq h₂)
  | .par_comm _ _ => by simp [Proc.hasActivePrefix, Bool.or_comm]
  | .par_assoc _ _ _ => by simp [Proc.hasActivePrefix, Bool.or_assoc]
  | .par_nil _ => by simp [Proc.hasActivePrefix]
  | .choice_nil => rfl
  | .nu_nil _ => rfl
  | .nu_swap _ _ P => by simp [Proc.hasActivePrefix, Proc.swap, Proc.hasActivePrefix_rename]
  | .repl_unfold _ => by simp [Proc.hasActivePrefix]
  | .scope _ P _ => by simp [Proc.hasActivePrefix, Proc.lift, Proc.hasActivePrefix_rename]
  | .nu_cong _ h => by simp [Proc.hasActivePrefix, Cong.hasActivePrefix_eq h]
  | .par_cong h₁ h₂ => by
    simp [Proc.hasActivePrefix, Cong.hasActivePrefix_eq h₁, Cong.hasActivePrefix_eq h₂]
  | .choice_cong hM => ChoiceCong.hasPrefix_eq hM
  | .repl_cong hM => ChoiceCong.hasPrefix_eq hM
end

/-- Any choice offering a prefix branch satisfies `hasPrefix = true`. -/
theorem Choice.Offers.hasPrefix_true {T : Type u} {M : Choice T} {π : Prefix} {P : Proc T} :
    M.Offers π P → M.hasPrefix = true
  | .prefix _ _ => rfl
  | .left _ h => by simp [Choice.hasPrefix, Choice.Offers.hasPrefix_true h]
  | .right _ h => by simp [Choice.hasPrefix, Choice.Offers.hasPrefix_true h]

/-- Any reducing process has at least one active prefix. -/
theorem Reduces.hasActivePrefix_true {T : Type u} {P Q : Proc T} (h : Reduces P Q) :
    P.hasActivePrefix = true := by
  induction h with
  | comm hM _ _ _ => simp [Proc.hasActivePrefix, hM.hasPrefix_true]
  | tau _ => rfl
  | par _ _ ih => simp [Proc.hasActivePrefix, ih]
  | nu _ _ ih => exact ih
  | cong h₁ _ _ ih => rw [h₁.hasActivePrefix_eq]; exact ih

/-- `Proc.nil` has no outgoing reductions. -/
theorem not_reduces_nil {T : Type u} (Q : Proc T) : ¬ Reduces (.nil : Proc T) Q := by
  intro h
  have := h.hasActivePrefix_true
  simp [Proc.hasActivePrefix] at this

/-- Any deadlocked term (with no outgoing reductions) is `P.depth`-depth-bounded. -/
theorem isKDepthBounded_of_deadlocked {P : Term} (hdead : ∀ Q, ¬ Reduces P Q) :
    IsKDepthBounded P P.depth := by
  intro Q hQ
  cases hQ using ReflTransGen.head_induction_on with
  | refl => exact le_rfl
  | head hstep _ => exact False.elim (hdead _ hstep)

/-- `Proc.nil` is `0`-depth-bounded. -/
theorem depthBounded_nil : DepthBounded .nil := by
  refine ⟨0, ?_⟩
  have h := isKDepthBounded_of_deadlocked (P := (.nil : Term)) not_reduces_nil
  rwa [Term.depth_nil] at h

/-- Predicate asserting that a choice offers no `inp` or `tau` prefix at top level. -/
def Choice.onlyOutputs {T : Type u} : Choice T → Bool
  | .nil => true
  | .prefix (.out _ _) _ => true
  | .prefix (.inp _) _ => false
  | .prefix .tau _ => false
  | .sum M N => M.onlyOutputs && N.onlyOutputs

/-- Predicate asserting that every active prefix in `P` is an output prefix (hence `P` cannot
synchronize or perform a `τ`-step). -/
def Proc.onlyActiveOutputs {T : Type u} : Proc T → Bool
  | .nil => true
  | .nu _ P => P.onlyActiveOutputs
  | .par P Q => P.onlyActiveOutputs && Q.onlyActiveOutputs
  | .choice M => M.onlyOutputs
  | .repl M => M.onlyOutputs

/-- `Choice.rename` preserves `Choice.onlyOutputs`. -/
theorem Choice.onlyOutputs_rename {T : Type u} (f : ℕ → Name → Name) (k : ℕ) : (M : Choice T) →
    (Choice.rename f k M).onlyOutputs = M.onlyOutputs
  | .nil => rfl
  | .prefix π _ => by cases π <;> rfl
  | .sum M N => by
    simp [Choice.rename, Choice.onlyOutputs, Choice.onlyOutputs_rename f k M,
      Choice.onlyOutputs_rename f k N]

/-- `Proc.rename` preserves `Proc.onlyActiveOutputs`. -/
theorem Proc.onlyActiveOutputs_rename {T : Type u} (f : ℕ → Name → Name) (k : ℕ) : (P : Proc T) →
    (Proc.rename f k P).onlyActiveOutputs = P.onlyActiveOutputs
  | .nil => rfl
  | .nu _ P => Proc.onlyActiveOutputs_rename f (k + 1) P
  | .par P Q => by
    simp [Proc.rename, Proc.onlyActiveOutputs, Proc.onlyActiveOutputs_rename f k P,
      Proc.onlyActiveOutputs_rename f k Q]
  | .choice M => Choice.onlyOutputs_rename f k M
  | .repl M => Choice.onlyOutputs_rename f k M

mutual
/-- `ChoiceCong` preserves `Choice.onlyOutputs`. -/
theorem ChoiceCong.onlyOutputs_eq {T : Type u} {M N : Choice T} :
    ChoiceCong M N → M.onlyOutputs = N.onlyOutputs
  | .refl _ => rfl
  | .symm h => (ChoiceCong.onlyOutputs_eq h).symm
  | .trans h₁ h₂ => (ChoiceCong.onlyOutputs_eq h₁).trans (ChoiceCong.onlyOutputs_eq h₂)
  | .sum_comm _ _ => by simp [Choice.onlyOutputs, Bool.and_comm]
  | .sum_assoc _ _ _ => by simp [Choice.onlyOutputs, Bool.and_assoc]
  | .sum_nil _ => by simp [Choice.onlyOutputs]
  | .sum_cong h₁ h₂ => by
    simp [Choice.onlyOutputs, ChoiceCong.onlyOutputs_eq h₁, ChoiceCong.onlyOutputs_eq h₂]
  | .prefix_cong π _ => by cases π <;> rfl

/-- `Cong` preserves `Proc.onlyActiveOutputs`. -/
theorem Cong.onlyActiveOutputs_eq {T : Type u} {P Q : Proc T} :
    Cong P Q → P.onlyActiveOutputs = Q.onlyActiveOutputs
  | .refl _ => rfl
  | .symm h => (Cong.onlyActiveOutputs_eq h).symm
  | .trans h₁ h₂ => (Cong.onlyActiveOutputs_eq h₁).trans (Cong.onlyActiveOutputs_eq h₂)
  | .par_comm _ _ => by simp [Proc.onlyActiveOutputs, Bool.and_comm]
  | .par_assoc _ _ _ => by simp [Proc.onlyActiveOutputs, Bool.and_assoc]
  | .par_nil _ => by simp [Proc.onlyActiveOutputs]
  | .choice_nil => rfl
  | .nu_nil _ => rfl
  | .nu_swap _ _ P => by simp [Proc.onlyActiveOutputs, Proc.swap, Proc.onlyActiveOutputs_rename]
  | .repl_unfold _ => by simp [Proc.onlyActiveOutputs]
  | .scope _ P _ => by simp [Proc.onlyActiveOutputs, Proc.lift, Proc.onlyActiveOutputs_rename]
  | .nu_cong _ h => by simp [Proc.onlyActiveOutputs, Cong.onlyActiveOutputs_eq h]
  | .par_cong h₁ h₂ => by
    simp [Proc.onlyActiveOutputs, Cong.onlyActiveOutputs_eq h₁, Cong.onlyActiveOutputs_eq h₂]
  | .choice_cong hM => ChoiceCong.onlyOutputs_eq hM
  | .repl_cong hM => ChoiceCong.onlyOutputs_eq hM
end

/-- A choice satisfying `onlyOutputs = true` cannot offer an input prefix. -/
theorem Choice.Offers.not_inp_of_onlyOutputs {T : Type u} {M : Choice T} {a : Name} {P : Proc T} :
    M.Offers (.inp a) P → M.onlyOutputs = false
  | .prefix _ _ => rfl
  | .left _ h => by simp [Choice.onlyOutputs, Choice.Offers.not_inp_of_onlyOutputs h]
  | .right _ h => by simp [Choice.onlyOutputs, Choice.Offers.not_inp_of_onlyOutputs h]

/-- Any process whose active prefixes are all outputs is deadlocked (has no outgoing reductions). -/
theorem not_reduces_of_onlyActiveOutputs {T : Type u} {P Q : Proc T}
    (h : P.onlyActiveOutputs = true) : ¬ Reduces P Q := by
  intro hred
  induction hred with
  | comm _ hN _ _ => simp [Proc.onlyActiveOutputs, hN.not_inp_of_onlyOutputs] at h
  | tau _ => simp [Proc.onlyActiveOutputs, Choice.onlyOutputs] at h
  | par _ _ ih => simp [Proc.onlyActiveOutputs] at h; exact ih h.1
  | nu _ _ ih => exact ih h
  | cong h₁ _ _ ih => rw [h₁.onlyActiveOutputs_eq] at h; exact ih h

/-! ## Section 3: Free Variables & Labeled Active Restriction Hypergraph (`Proc.NuPos`) -/

mutual
/-- Exact finite set of free de Bruijn variable indices occurring in a process. -/
def Proc.freeVars {T : Type u} : Proc T → Finset ℕ
  | .nil => ∅
  | .nu _ P => shiftDown P.freeVars
  | .par P Q => P.freeVars ∪ Q.freeVars
  | .choice M => M.freeVars
  | .repl M => M.freeVars

/-- Exact finite set of free de Bruijn variable indices occurring in a guarded choice. -/
def Choice.freeVars {T : Type u} : Choice T → Finset ℕ
  | .nil => ∅
  | .prefix π P =>
      π.freeVars ∪ (match π with | .inp _ => shiftDown P.freeVars | _ => P.freeVars)
  | .sum M N => M.freeVars ∪ N.freeVars
end

mutual
/-- `Proc.freeVars` transforms by `liftVarSet` under lifting rename. -/
theorem Proc.freeVars_rename_lift {T : Type u} (c k : ℕ) : (P : Proc T) →
    (Proc.rename (fun j => liftName (c + j)) k P).freeVars = liftVarSet (c + k) P.freeVars
  | .nil => by simp [Proc.rename, Proc.freeVars]
  | .nu _ P => by
    simp only [Proc.rename, Proc.freeVars]
    rw [Proc.freeVars_rename_lift c (k + 1) P]
    have hck : c + (k + 1) = (c + k) + 1 := by omega
    rw [hck, shiftDown_liftVarSet_succ]
  | .par P Q => by
    simp only [Proc.rename, Proc.freeVars, liftVarSet_union]
    rw [Proc.freeVars_rename_lift c k P, Proc.freeVars_rename_lift c k Q]
  | .choice M => Choice.freeVars_rename_lift c k M
  | .repl M => Choice.freeVars_rename_lift c k M

/-- `Choice.freeVars` transforms by `liftVarSet` under lifting rename. -/
theorem Choice.freeVars_rename_lift {T : Type u} (c k : ℕ) : (M : Choice T) →
    (Choice.rename (fun j => liftName (c + j)) k M).freeVars = liftVarSet (c + k) M.freeVars
  | .nil => by simp [Choice.rename, Choice.freeVars]
  | .prefix π P => by
    cases π with
    | inp a =>
      simp only [Choice.rename, Prefix.binders, Choice.freeVars, Prefix.rename, Prefix.freeVars,
        liftVarSet_union, freeVars_liftName]
      rw [Proc.freeVars_rename_lift c (k + 1) P]
      have hck : c + (k + 1) = (c + k) + 1 := by omega
      rw [hck, shiftDown_liftVarSet_succ]
    | out a b =>
      simp only [Choice.rename, Prefix.binders, Nat.add_zero, Choice.freeVars, Prefix.rename,
        Prefix.freeVars, liftVarSet_union, freeVars_liftName]
      rw [Proc.freeVars_rename_lift c k P]
    | tau =>
      simp only [Choice.rename, Prefix.binders, Nat.add_zero, Choice.freeVars, Prefix.rename,
        Prefix.freeVars, Finset.empty_union]
      rw [Proc.freeVars_rename_lift c k P]
  | .sum M N => by
    simp only [Choice.rename, Choice.freeVars, liftVarSet_union]
    rw [Choice.freeVars_rename_lift c k M, Choice.freeVars_rename_lift c k N]
end

mutual
/-- `Proc.freeVars` transforms by `swapVarSet` under swap rename. -/
theorem Proc.freeVars_rename_swap {T : Type u} (k : ℕ) : (P : Proc T) →
    (Proc.rename (fun j => swapNameAt j) k P).freeVars = swapVarSet k P.freeVars
  | .nil => by simp [Proc.rename, Proc.freeVars]
  | .nu _ P => by
    simp only [Proc.rename, Proc.freeVars]
    rw [Proc.freeVars_rename_swap (k + 1) P, shiftDown_swapVarSet_succ]
  | .par P Q => by
    simp only [Proc.rename, Proc.freeVars, swapVarSet_union]
    rw [Proc.freeVars_rename_swap k P, Proc.freeVars_rename_swap k Q]
  | .choice M => Choice.freeVars_rename_swap k M
  | .repl M => Choice.freeVars_rename_swap k M

/-- `Choice.freeVars` transforms by `swapVarSet` under swap rename. -/
theorem Choice.freeVars_rename_swap {T : Type u} (k : ℕ) : (M : Choice T) →
    (Choice.rename (fun j => swapNameAt j) k M).freeVars = swapVarSet k M.freeVars
  | .nil => by simp [Choice.rename, Choice.freeVars]
  | .prefix π P => by
    cases π with
    | inp a =>
      simp only [Choice.rename, Prefix.binders, Choice.freeVars, Prefix.rename, Prefix.freeVars,
        swapVarSet_union, freeVars_swapNameAt]
      rw [Proc.freeVars_rename_swap (k + 1) P, shiftDown_swapVarSet_succ]
    | out a b =>
      simp only [Choice.rename, Prefix.binders, Nat.add_zero, Choice.freeVars, Prefix.rename,
        Prefix.freeVars, swapVarSet_union, freeVars_swapNameAt]
      rw [Proc.freeVars_rename_swap k P]
    | tau =>
      simp only [Choice.rename, Prefix.binders, Nat.add_zero, Choice.freeVars, Prefix.rename,
        Prefix.freeVars, Finset.empty_union]
      rw [Proc.freeVars_rename_swap k P]
  | .sum M N => by
    simp only [Choice.rename, Choice.freeVars, swapVarSet_union]
    rw [Choice.freeVars_rename_swap k M, Choice.freeVars_rename_swap k N]
end

mutual
/-- Structural congruence `Cong` preserves exact free variable sets. -/
theorem Cong.freeVars_eq {T : Type u} {P Q : Proc T} : Cong P Q → P.freeVars = Q.freeVars
  | .refl _ => rfl
  | .symm h => (Cong.freeVars_eq h).symm
  | .trans h₁ h₂ => (Cong.freeVars_eq h₁).trans (Cong.freeVars_eq h₂)
  | .par_comm _ _ => by simp [Proc.freeVars, Finset.union_comm]
  | .par_assoc _ _ _ => by simp [Proc.freeVars, Finset.union_assoc]
  | .par_nil _ => by simp [Proc.freeVars]
  | .choice_nil => rfl
  | .nu_nil _ => by simp [Proc.freeVars]
  | .nu_swap _ _ P => by
    simp only [Proc.freeVars, Proc.swap, Proc.freeVars_rename_swap]
    exact (shiftDown_shiftDown_swapVarSet_zero P.freeVars).symm
  | .repl_unfold _ => by simp [Proc.freeVars]
  | .scope _ P _ => by
    simp only [Proc.freeVars, Proc.lift, Proc.freeVars_rename_lift, Nat.add_zero, shiftDown_union,
      shiftDown_liftVarSet_zero]
  | .nu_cong _ h => by simp [Proc.freeVars, Cong.freeVars_eq h]
  | .par_cong h₁ h₂ => by simp [Proc.freeVars, Cong.freeVars_eq h₁, Cong.freeVars_eq h₂]
  | .choice_cong hM => ChoiceCong.freeVars_eq hM
  | .repl_cong hM => ChoiceCong.freeVars_eq hM

/-- Structural congruence `ChoiceCong` preserves exact free variable sets. -/
theorem ChoiceCong.freeVars_eq {T : Type u} {M N : Choice T} :
    ChoiceCong M N → M.freeVars = N.freeVars
  | .refl _ => rfl
  | .symm h => (ChoiceCong.freeVars_eq h).symm
  | .trans h₁ h₂ => (ChoiceCong.freeVars_eq h₁).trans (ChoiceCong.freeVars_eq h₂)
  | .sum_comm _ _ => by simp [Choice.freeVars, Finset.union_comm]
  | .sum_assoc _ _ _ => by simp [Choice.freeVars, Finset.union_assoc]
  | .sum_nil _ => by simp [Choice.freeVars]
  | .sum_cong h₁ h₂ => by
    simp [Choice.freeVars, ChoiceCong.freeVars_eq h₁, ChoiceCong.freeVars_eq h₂]
  | .prefix_cong π hP => by cases π <;> simp [Choice.freeVars, Cong.freeVars_eq hP]
end

/-- Structural type of active restriction positions in `P`, avoiding index-cast arithmetic. -/
@[reducible] def Proc.NuPos {T : Type u} : Proc T → Type
  | .nil => Empty
  | .nu _ P => Unit ⊕ P.NuPos
  | .par P Q => P.NuPos ⊕ Q.NuPos
  | .choice _ => Empty
  | .repl _ => Empty

/-- Decidable equality on active restriction positions `P.NuPos`. -/
instance Proc.instDecidableEqNuPos {T : Type u} : (P : Proc T) → DecidableEq P.NuPos
  | .nil => inferInstanceAs (DecidableEq Empty)
  | .nu _ P =>
    letI := Proc.instDecidableEqNuPos P
    inferInstanceAs (DecidableEq (Unit ⊕ P.NuPos))
  | .par P Q =>
    letI := Proc.instDecidableEqNuPos P
    letI := Proc.instDecidableEqNuPos Q
    inferInstanceAs (DecidableEq (P.NuPos ⊕ Q.NuPos))
  | .choice _ => inferInstanceAs (DecidableEq Empty)
  | .repl _ => inferInstanceAs (DecidableEq Empty)

/-- `Fintype` instance on active restriction positions `P.NuPos`. -/
instance Proc.instFintypeNuPos {T : Type u} : (P : Proc T) → Fintype P.NuPos
  | .nil => inferInstanceAs (Fintype Empty)
  | .nu _ P =>
    letI := Proc.instFintypeNuPos P
    inferInstanceAs (Fintype (Unit ⊕ P.NuPos))
  | .par P Q =>
    letI := Proc.instFintypeNuPos P
    letI := Proc.instFintypeNuPos Q
    inferInstanceAs (Fintype (P.NuPos ⊕ Q.NuPos))
  | .choice _ => inferInstanceAs (Fintype Empty)
  | .repl _ => inferInstanceAs (Fintype Empty)

/-- Explicit equivalence between `(Proc.rename f k P).NuPos` and `P.NuPos`. -/
def Proc.nuPosRenameEquiv {T : Type u} (f : ℕ → Name → Name) (k : ℕ) :
    (P : Proc T) → (Proc.rename f k P).NuPos ≃ P.NuPos
  | .nil => Equiv.refl Empty
  | .nu _ P => Equiv.sumCongr (Equiv.refl Unit) (Proc.nuPosRenameEquiv f (k + 1) P)
  | .par P Q => Equiv.sumCongr (Proc.nuPosRenameEquiv f k P) (Proc.nuPosRenameEquiv f k Q)
  | .choice _ => Equiv.refl Empty
  | .repl _ => Equiv.refl Empty

/-- Label attached to an active restriction position `u : P.NuPos`. -/
def Proc.nuLabel {T : Type u} : (P : Proc T) → P.NuPos → T
  | .nil, u => Empty.elim u
  | .nu t _, .inl () => t
  | .nu _ P, .inr u => P.nuLabel u
  | .par P _, .inl u => P.nuLabel u
  | .par _ Q, .inr v => Q.nuLabel v
  | .choice _, u => Empty.elim u
  | .repl _, u => Empty.elim u

/-- `Proc.rename` preserves `nuLabel` along `nuPosRenameEquiv`. -/
theorem Proc.nuLabel_rename {T : Type u} (f : ℕ → Name → Name) (k : ℕ) :
    (P : Proc T) → (u : (Proc.rename f k P).NuPos) →
    (Proc.rename f k P).nuLabel u = P.nuLabel (Proc.nuPosRenameEquiv f k P u)
  | .nil, u => Empty.elim u
  | .nu _ _, .inl () => rfl
  | .nu _ P, .inr u' => Proc.nuLabel_rename f (k + 1) P u'
  | .par P _, .inl u' => Proc.nuLabel_rename f k P u'
  | .par _ Q, .inr v' => Proc.nuLabel_rename f k Q v'
  | .choice _, u => Empty.elim u
  | .repl _, u => Empty.elim u

/-- Strict syntactic enclosure relation among active restrictions of `P`: `P.nuEncloses u v` holds
when active restriction `u` strictly encloses active restriction `v` in the syntax tree of `P`. -/
def Proc.nuEncloses {T : Type u} : (P : Proc T) → P.NuPos → P.NuPos → Prop
  | .nil, u, _ => Empty.elim u
  | .nu _ _, .inl (), .inl () => False
  | .nu _ _, .inl (), .inr _ => True
  | .nu _ _, .inr _, .inl () => False
  | .nu _ P, .inr u, .inr v => P.nuEncloses u v
  | .par P _, .inl u, .inl v => P.nuEncloses u v
  | .par _ _, .inl _, .inr _ => False
  | .par _ _, .inr _, .inl _ => False
  | .par _ Q, .inr u, .inr v => Q.nuEncloses u v
  | .choice _, u, _ => Empty.elim u
  | .repl _, u, _ => Empty.elim u

/-- `nuEncloses` is irreflexive. -/
theorem Proc.nuEncloses_irrefl {T : Type u} : (P : Proc T) → (u : P.NuPos) → ¬ P.nuEncloses u u
  | .nil, u => Empty.elim u
  | .choice _, u => Empty.elim u
  | .repl _, u => Empty.elim u
  | .nu _ _, .inl () => id
  | .nu _ P, .inr u' => Proc.nuEncloses_irrefl P u'
  | .par P _, .inl u' => Proc.nuEncloses_irrefl P u'
  | .par _ Q, .inr v' => Proc.nuEncloses_irrefl Q v'

/-- `nuEncloses` is transitive. -/
theorem Proc.nuEncloses_trans {T : Type u} :
    (P : Proc T) → {u v w : P.NuPos} →
    P.nuEncloses u v → P.nuEncloses v w → P.nuEncloses u w
  | .nil, u, _, _, _, _ => Empty.elim u
  | .choice _, u, _, _, _, _ => Empty.elim u
  | .repl _, u, _, _, _, _ => Empty.elim u
  | .nu _ _, .inl (), .inl (), _, h₁, _ => False.elim h₁
  | .nu _ _, .inl (), .inr _, .inl (), _, h₂ => False.elim h₂
  | .nu _ _, .inl (), .inr _, .inr _, _, _ => trivial
  | .nu _ _, .inr _, .inl (), _, h₁, _ => False.elim h₁
  | .nu _ _, .inr _, .inr _, .inl (), _, h₂ => False.elim h₂
  | .nu _ P, .inr _, .inr _, .inr _, h₁, h₂ => Proc.nuEncloses_trans P h₁ h₂
  | .par P _, .inl _, .inl _, .inl _, h₁, h₂ => Proc.nuEncloses_trans P h₁ h₂
  | .par _ _, .inl _, .inl _, .inr _, _, h₂ => False.elim h₂
  | .par _ _, .inl _, .inr _, _, h₁, _ => False.elim h₁
  | .par _ _, .inr _, .inl _, _, h₁, _ => False.elim h₁
  | .par _ _, .inr _, .inr _, .inl _, _, h₂ => False.elim h₂
  | .par _ Q, .inr _, .inr _, .inr _, h₁, h₂ => Proc.nuEncloses_trans Q h₁ h₂

/-- Tree property of `nuEncloses`: any two distinct active restrictions enclosing a common active
restriction `w` are comparable under `nuEncloses`. -/
theorem Proc.nuEncloses_linear_ancestors {T : Type u} :
    (P : Proc T) → {u v w : P.NuPos} →
    P.nuEncloses u w → P.nuEncloses v w → u ≠ v → P.nuEncloses u v ∨ P.nuEncloses v u
  | .nil, u, _, _, _, _, _ => Empty.elim u
  | .choice _, u, _, _, _, _, _ => Empty.elim u
  | .repl _, u, _, _, _, _, _ => Empty.elim u
  | .nu _ _, .inl (), .inl (), _, _, _, hne => False.elim (hne rfl)
  | .nu _ _, .inl (), .inr _, _, _, _, _ => Or.inl trivial
  | .nu _ _, .inr _, .inl (), _, _, _, _ => Or.inr trivial
  | .nu _ _, .inr _, .inr _, .inl (), hu, _, _ => False.elim hu
  | .nu _ P, .inr _, .inr _, .inr _, hu, hv, hne =>
    Proc.nuEncloses_linear_ancestors P hu hv (fun h => hne (congrArg Sum.inr h))
  | .par P _, .inl _, .inl _, .inl _, hu, hv, hne =>
    Proc.nuEncloses_linear_ancestors P hu hv (fun h => hne (congrArg Sum.inl h))
  | .par _ _, .inl _, .inr _, .inl _, _, hv, _ => False.elim hv
  | .par _ _, .inl _, _, .inr _, hu, _, _ => False.elim hu
  | .par _ _, .inr _, _, .inl _, hu, _, _ => False.elim hu
  | .par _ _, .inr _, .inl _, .inr _, _, hv, _ => False.elim hv
  | .par _ Q, .inr _, .inr _, .inr _, hu, hv, hne =>
    Proc.nuEncloses_linear_ancestors Q hu hv (fun h => hne (congrArg Sum.inr h))

/-- Bind outer variable `0` to the new `nu` position `Sum.inl ()`, lifting inner `α` positions and
lowering outer variables `k + 1 ↦ k`. -/
def bindZero {α : Type} : α ⊕ ℕ → (Unit ⊕ α) ⊕ ℕ
  | .inl i => .inl (.inr i)
  | .inr 0 => .inl (.inl ())
  | .inr (k + 1) => .inr k

/-- Embed left parallel positions into `(α ⊕ β) ⊕ ℕ`. -/
def mapLeft {α β : Type} : α ⊕ ℕ → (α ⊕ β) ⊕ ℕ
  | .inl i => .inl (.inl i)
  | .inr k => .inr k

/-- Embed right parallel positions into `(α ⊕ β) ⊕ ℕ`. -/
def mapRight {α β : Type} : β ⊕ ℕ → (α ⊕ β) ⊕ ℕ
  | .inl j => .inl (.inr j)
  | .inr k => .inr k

/-- Set of non-empty active sequential-component hyperedges of `P`, over internal active `ν`-nodes
(`P.NuPos`) and outer free variable ports (`ℕ`). -/
def Proc.activeEdges {T : Type u} : (P : Proc T) → Set (Finset (P.NuPos ⊕ ℕ))
  | .nil => ∅
  | .nu _ P => (fun e => e.image bindZero) '' P.activeEdges
  | .par P Q =>
      ((fun e => e.image (@mapLeft P.NuPos Q.NuPos)) '' P.activeEdges) ∪
      ((fun e => e.image (@mapRight P.NuPos Q.NuPos)) '' Q.activeEdges)
  | .choice M => if M.freeVars.Nonempty then {M.freeVars.image Sum.inr} else ∅
  | .repl M => if M.freeVars.Nonempty then {M.freeVars.image Sum.inr} else ∅

/-- An active restriction `u` is non-isolated (`usedNu`) if it belongs to at least one active
hyperedge of `P`. -/
def Proc.usedNu {T : Type u} (P : Proc T) (u : P.NuPos) : Prop :=
  ∃ e ∈ P.activeEdges, Sum.inl u ∈ e

/-- Co-occurrence adjacency on active restrictions: distinct active restrictions `u ≠ v` sharing at
least one active sequential component. -/
def Proc.NuAdj {T : Type u} (P : Proc T) (u v : P.NuPos) : Prop :=
  u ≠ v ∧ ∃ e ∈ P.activeEdges, Sum.inl u ∈ e ∧ Sum.inl v ∈ e

/-- Adjacency is symmetric. -/
theorem Proc.NuAdj.symm {T : Type u} {P : Proc T} {u v : P.NuPos} (h : P.NuAdj u v) :
    P.NuAdj v u :=
  ⟨h.1.symm, let ⟨e, he, hu, hv⟩ := h.2; ⟨e, he, hv, hu⟩⟩

/-- Left endpoint of an adjacency edge is non-isolated (`usedNu`). -/
theorem Proc.NuAdj.usedNu_left {T : Type u} {P : Proc T} {u v : P.NuPos} (h : P.NuAdj u v) :
    P.usedNu u :=
  let ⟨e, he, hu, _⟩ := h.2; ⟨e, he, hu⟩

/-- Right endpoint of an adjacency edge is non-isolated (`usedNu`). -/
theorem Proc.NuAdj.usedNu_right {T : Type u} {P : Proc T} {u v : P.NuPos} (h : P.NuAdj u v) :
    P.usedNu v :=
  h.symm.usedNu_left

/-- Co-occurrence forces syntactic enclosure: any two distinct active restrictions belonging to the
same active hyperedge of `P` are comparable under `P.nuEncloses`. -/
theorem Proc.activeEdges_cooccur_encloses {T : Type u} :
    (P : Proc T) → {e : Finset (P.NuPos ⊕ ℕ)} → e ∈ P.activeEdges →
    {u v : P.NuPos} → Sum.inl u ∈ e → Sum.inl v ∈ e → u ≠ v →
    P.nuEncloses u v ∨ P.nuEncloses v u
  | .nil, _, _, u, _, _, _, _ => Empty.elim u
  | .choice _, _, _, u, _, _, _, _ => Empty.elim u
  | .repl _, _, _, u, _, _, _, _ => Empty.elim u
  | .nu _ P, _, he, u, v, hu, hv, hne => by
    simp only [Proc.activeEdges, Set.mem_image] at he
    rcases he with ⟨e₀, he₀, rfl⟩
    simp only [Finset.mem_image] at hu hv
    rcases hu with ⟨x, hx, hxu⟩; rcases hv with ⟨y, hy, hyv⟩
    cases u with
    | inl a =>
      cases a
      cases v with
      | inl b => cases b; exact False.elim (hne rfl)
      | inr _ => exact Or.inl trivial
    | inr u' =>
      cases v with
      | inl b => cases b; exact Or.inr trivial
      | inr v' =>
        cases x with
        | inr m => cases m <;> simp [bindZero] at hxu
        | inl x' =>
          cases y with
          | inr m => cases m <;> simp [bindZero] at hyv
          | inl y' =>
            simp only [bindZero, Sum.inl.injEq, Sum.inr.injEq] at hxu hyv
            subst hxu; subst hyv
            exact Proc.activeEdges_cooccur_encloses P he₀ hx hy (fun h => hne (congrArg Sum.inr h))
  | .par P Q, _, he, u, v, hu, hv, hne => by
    simp only [Proc.activeEdges, Set.mem_union, Set.mem_image] at he
    rcases he with ⟨e₀, he₀, rfl⟩ | ⟨e₀, he₀, rfl⟩
    · simp only [Finset.mem_image] at hu hv
      rcases hu with ⟨x, hx, hxu⟩; rcases hv with ⟨y, hy, hyv⟩
      cases x with
      | inr _ => simp [mapLeft] at hxu
      | inl x' =>
        cases y with
        | inr _ => simp [mapLeft] at hyv
        | inl y' =>
          simp only [mapLeft, Sum.inl.injEq] at hxu hyv
          subst hxu; subst hyv
          exact Proc.activeEdges_cooccur_encloses P he₀ hx hy (fun h => hne (congrArg Sum.inl h))
    · simp only [Finset.mem_image] at hu hv
      rcases hu with ⟨x, hx, hxu⟩; rcases hv with ⟨y, hy, hyv⟩
      cases x with
      | inr _ => simp [mapRight] at hxu
      | inl x' =>
        cases y with
        | inr _ => simp [mapRight] at hyv
        | inl y' =>
          simp only [mapRight, Sum.inl.injEq] at hxu hyv
          subst hxu; subst hyv
          exact Proc.activeEdges_cooccur_encloses Q he₀ hx hy (fun h => hne (congrArg Sum.inr h))

/-- Single-edge restriction cardinality bound: the number of active restrictions appearing in any
single active hyperedge of `P` is at most `P.nestNu`. -/
theorem Proc.edge_nu_card_le_nestNu {T : Type u} :
    (P : Proc T) → {e : Finset (P.NuPos ⊕ ℕ)} → e ∈ P.activeEdges →
    (Finset.univ.filter (fun u : P.NuPos => Sum.inl u ∈ e)).card ≤ P.nestNu
  | .nil, _, he => by simp [Proc.activeEdges] at he
  | .choice _, _, _ => by simp [Proc.nestNu]
  | .repl _, _, _ => by simp [Proc.nestNu]
  | .nu _ P, _, he => by
    simp only [Proc.activeEdges, Set.mem_image] at he
    rcases he with ⟨e₀, he₀, rfl⟩
    have hsub := Proc.edge_nu_card_le_nestNu P he₀
    let S := Finset.univ.filter (fun u : Unit ⊕ P.NuPos => Sum.inl u ∈ e₀.image bindZero)
    let S₀ := Finset.univ.filter (fun i : P.NuPos => Sum.inl i ∈ e₀)
    have hle : S.card ≤ (insert (Sum.inl () : Unit ⊕ P.NuPos)
        (S₀.image (Sum.inr : P.NuPos → Unit ⊕ P.NuPos))).card := by
      apply Finset.card_le_card
      intro u hu
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hu
      rcases hu with ⟨x, hx, hxu⟩
      simp only [Finset.mem_insert, Finset.mem_image, S₀, Finset.mem_filter, Finset.mem_univ,
        true_and]
      cases x with
      | inl i =>
        simp only [bindZero, Sum.inl.injEq] at hxu
        exact Or.inr ⟨i, hx, hxu⟩
      | inr m =>
        cases m with
        | zero => simp only [bindZero, Sum.inl.injEq] at hxu; exact Or.inl hxu.symm
        | succ _ => simp [bindZero] at hxu
    have hcard : (insert (Sum.inl () : Unit ⊕ P.NuPos)
        (S₀.image (Sum.inr : P.NuPos → Unit ⊕ P.NuPos))).card ≤ S₀.card + 1 :=
      le_trans (Finset.card_insert_le _ _) (Nat.add_le_add_right Finset.card_image_le 1)
    simpa [Proc.nestNu] using le_trans hle (le_trans hcard (Nat.add_le_add_right hsub 1))
  | .par P Q, _, he => by
    simp only [Proc.activeEdges, Set.mem_union, Set.mem_image] at he
    rcases he with ⟨e₀, he₀, rfl⟩ | ⟨e₀, he₀, rfl⟩
    · have hsub := Proc.edge_nu_card_le_nestNu P he₀
      let S := Finset.univ.filter
        (fun u : P.NuPos ⊕ Q.NuPos => Sum.inl u ∈ e₀.image (@mapLeft P.NuPos Q.NuPos))
      let S₀ := Finset.univ.filter (fun i : P.NuPos => Sum.inl i ∈ e₀)
      have hle : S.card ≤ (S₀.image (Sum.inl : P.NuPos → P.NuPos ⊕ Q.NuPos)).card := by
        apply Finset.card_le_card
        intro u hu
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hu
        rcases hu with ⟨x, hx, hxu⟩
        cases x with
        | inr _ => simp [mapLeft] at hxu
        | inl i =>
          simp only [mapLeft, Sum.inl.injEq] at hxu
          exact Finset.mem_image.2 ⟨i, by simp [S₀, hx], hxu⟩
      exact le_trans hle (le_trans Finset.card_image_le (le_trans hsub (le_max_left _ _)))
    · have hsub := Proc.edge_nu_card_le_nestNu Q he₀
      let S := Finset.univ.filter
        (fun u : P.NuPos ⊕ Q.NuPos => Sum.inl u ∈ e₀.image (@mapRight P.NuPos Q.NuPos))
      let S₀ := Finset.univ.filter (fun j : Q.NuPos => Sum.inl j ∈ e₀)
      have hle : S.card ≤ (S₀.image (Sum.inr : Q.NuPos → P.NuPos ⊕ Q.NuPos)).card := by
        apply Finset.card_le_card
        intro u hu
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image] at hu
        rcases hu with ⟨x, hx, hxu⟩
        cases x with
        | inr _ => simp [mapRight] at hxu
        | inl j =>
          simp only [mapRight, Sum.inl.injEq] at hxu
          exact Finset.mem_image.2 ⟨j, by simp [S₀, hx], hxu⟩
      exact le_trans hle (le_trans Finset.card_image_le (le_trans hsub (le_max_right _ _)))

/-- Correspondence predicate between hyperedges `e₁` of `P` and `e₂` of `Q` under a bijection `φ`
on non-isolated active restrictions (fixing all outer free variable ports). -/
def EdgeMatch {T : Type u} (P Q : Proc T)
    (φ : {u : P.NuPos // P.usedNu u} ≃ {v : Q.NuPos // Q.usedNu v})
    (e₁ : Finset (P.NuPos ⊕ ℕ)) (e₂ : Finset (Q.NuPos ⊕ ℕ)) : Prop :=
  (∀ u : {u : P.NuPos // P.usedNu u}, Sum.inl u.1 ∈ e₁ ↔ Sum.inl (φ u).1 ∈ e₂) ∧
  (∀ k : ℕ, Sum.inr k ∈ e₁ ↔ Sum.inr k ∈ e₂)

/-- Label-preserving isomorphism between the non-isolated active restriction hypergraphs of `P` and
`Q`, fixing all outer free variable ports. -/
structure ActiveGraphEquiv {T : Type u} (P Q : Proc T) where
  -- Bijection on non-isolated active restrictions.
  equiv : {u : P.NuPos // P.usedNu u} ≃ {v : Q.NuPos // Q.usedNu v}
  -- Preservation of restriction labels across `equiv`.
  label_eq : ∀ u, Q.nuLabel (equiv u).1 = P.nuLabel u.1
  -- Forward edge correspondence.
  edge_fwd : ∀ e₁ ∈ P.activeEdges, ∃ e₂ ∈ Q.activeEdges, EdgeMatch P Q equiv e₁ e₂
  -- Backward edge correspondence.
  edge_bwd : ∀ e₂ ∈ Q.activeEdges, ∃ e₁ ∈ P.activeEdges, EdgeMatch P Q equiv e₁ e₂

/-- Reflexivity of `ActiveGraphEquiv`. -/
def ActiveGraphEquiv.refl {T : Type u} (P : Proc T) : ActiveGraphEquiv P P where
  equiv := Equiv.refl _
  label_eq _ := rfl
  edge_fwd e he := ⟨e, he, fun _ => Iff.rfl, fun _ => Iff.rfl⟩
  edge_bwd e he := ⟨e, he, fun _ => Iff.rfl, fun _ => Iff.rfl⟩

/-- Symmetry of `ActiveGraphEquiv`. -/
def ActiveGraphEquiv.symm {T : Type u} {P Q : Proc T} (e : ActiveGraphEquiv P Q) :
    ActiveGraphEquiv Q P where
  equiv := e.equiv.symm
  label_eq v := by simpa using (e.label_eq (e.equiv.symm v)).symm
  edge_fwd e₂ he₂ := by
    obtain ⟨e₁, he₁, hnu, hout⟩ := e.edge_bwd e₂ he₂
    exact ⟨e₁, he₁, fun v => by simpa using (hnu (e.equiv.symm v)).symm, fun k => (hout k).symm⟩
  edge_bwd e₁ he₁ := by
    obtain ⟨e₂, he₂, hnu, hout⟩ := e.edge_fwd e₁ he₁
    exact ⟨e₂, he₂, fun v => by simpa using (hnu (e.equiv.symm v)).symm, fun k => (hout k).symm⟩

/-- Transitivity of `ActiveGraphEquiv`. -/
def ActiveGraphEquiv.trans {T : Type u} {P Q R : Proc T}
    (e₁ : ActiveGraphEquiv P Q) (e₂ : ActiveGraphEquiv Q R) : ActiveGraphEquiv P R where
  equiv := e₁.equiv.trans e₂.equiv
  label_eq u := by simp only [Equiv.trans_apply]; rw [e₂.label_eq, e₁.label_eq]
  edge_fwd s hs := by
    obtain ⟨t, ht, hnu1, hout1⟩ := e₁.edge_fwd s hs
    obtain ⟨r, hr, hnu2, hout2⟩ := e₂.edge_fwd t ht
    exact ⟨r, hr, fun u => (hnu1 u).trans (hnu2 (e₁.equiv u)), fun k => (hout1 k).trans (hout2 k)⟩
  edge_bwd r hr := by
    obtain ⟨t, ht, hnu2, hout2⟩ := e₂.edge_bwd r hr
    obtain ⟨s, hs, hnu1, hout1⟩ := e₁.edge_bwd t ht
    exact ⟨s, hs, fun u => (hnu1 u).trans (hnu2 (e₁.equiv u)), fun k => (hout1 k).trans (hout2 k)⟩

/-- `ActiveGraphEquiv` preserves co-occurrence adjacency `NuAdj`. -/
theorem ActiveGraphEquiv.adj_iff {T : Type u} {P Q : Proc T} (e : ActiveGraphEquiv P Q)
    (u v : {u : P.NuPos // P.usedNu u}) :
    P.NuAdj u.1 v.1 ↔ Q.NuAdj (e.equiv u).1 (e.equiv v).1 := by
  constructor
  · rintro ⟨hne, s, hs, hu, hv⟩
    obtain ⟨t, ht, hnu, _⟩ := e.edge_fwd s hs
    refine ⟨fun heq => hne (congrArg Subtype.val (e.equiv.injective (Subtype.ext heq))),
      t, ht, (hnu u).mp hu, (hnu v).mp hv⟩
  · rintro ⟨hne, t, ht, hu, hv⟩
    obtain ⟨s, hs, hnu, _⟩ := e.edge_bwd t ht
    refine ⟨fun heq => hne (congrArg Subtype.val (congrArg e.equiv (Subtype.ext heq))),
      s, hs, (hnu u).mpr hu, (hnu v).mpr hv⟩

/-- `ActiveGraphEquiv` preserves internal restriction counts of matching hyperedges. -/
theorem ActiveGraphEquiv.edge_nu_card_eq {T : Type u} {P Q : Proc T} (e : ActiveGraphEquiv P Q)
    {s : Finset (P.NuPos ⊕ ℕ)} (hs : s ∈ P.activeEdges) :
    ∃ t ∈ Q.activeEdges,
      (Finset.univ.filter (fun u : P.NuPos => Sum.inl u ∈ s)).card =
      (Finset.univ.filter (fun v : Q.NuPos => Sum.inl v ∈ t)).card := by
  obtain ⟨t, ht, hnu, _⟩ := e.edge_fwd s hs
  refine ⟨t, ht, ?_⟩
  apply Finset.card_bij (fun u hu => (e.equiv ⟨u, ⟨s, hs, (Finset.mem_filter.mp hu).2⟩⟩).1)
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact (hnu ⟨u, ⟨s, hs, hu⟩⟩).mp hu
  · intro u₁ hu₁ u₂ hu₂ hEq
    exact congrArg Subtype.val (e.equiv.injective (Subtype.ext hEq))
  · intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    let u := e.equiv.symm ⟨v, ⟨t, ht, hv⟩⟩
    have hu : Sum.inl u.1 ∈ s := (hnu u).mpr (by simpa [u] using hv)
    refine ⟨u.1, by simp [hu], ?_⟩
    have hsub : (⟨u.1, ⟨s, hs, hu⟩⟩ : {x : P.NuPos // P.usedNu x}) = u := rfl
    rw [hsub]; simp [u]

private theorem mem_image_bindZero_inl_unit {α : Type} [DecidableEq α] (s : Finset (α ⊕ ℕ)) :
    Sum.inl (Sum.inl ()) ∈ s.image (@bindZero α) ↔ Sum.inr 0 ∈ s := by
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, h⟩
    cases x with
    | inl _ => simp [bindZero] at h
    | inr m => cases m with | zero => exact hx | succ _ => simp [bindZero] at h
  · intro h; exact ⟨Sum.inr 0, h, rfl⟩

private theorem mem_image_bindZero_inl_inr {α : Type} [DecidableEq α] (s : Finset (α ⊕ ℕ)) (i : α) :
    Sum.inl (Sum.inr i) ∈ s.image (@bindZero α) ↔ Sum.inl i ∈ s := by
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, h⟩
    cases x with
    | inr m => cases m <;> simp [bindZero] at h
    | inl j => simp only [bindZero, Sum.inl.injEq, Sum.inr.injEq] at h; rwa [← h]
  · intro h; exact ⟨Sum.inl i, h, rfl⟩

private theorem mem_image_bindZero_inr {α : Type} [DecidableEq α] (s : Finset (α ⊕ ℕ)) (k : ℕ) :
    Sum.inr k ∈ s.image (@bindZero α) ↔ Sum.inr (k + 1) ∈ s := by
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, h⟩
    cases x with
    | inl _ => simp [bindZero] at h
    | inr m =>
      cases m with
      | zero => simp [bindZero] at h
      | succ r => simp only [bindZero, Sum.inr.injEq] at h; rwa [← h]
  · intro h; exact ⟨Sum.inr (k + 1), h, rfl⟩

private theorem mem_image_mapLeft_inl {α β : Type} [DecidableEq α] [DecidableEq β]
    (s : Finset (α ⊕ ℕ)) (i : α) :
    Sum.inl (Sum.inl i) ∈ s.image (@mapLeft α β) ↔ Sum.inl i ∈ s := by
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, h⟩
    cases x with
    | inl j => simp only [mapLeft, Sum.inl.injEq] at h; rwa [← h]
    | inr _ => simp [mapLeft] at h
  · intro h; exact ⟨Sum.inl i, h, rfl⟩

private theorem mem_image_mapLeft_inr_nu {α β : Type} [DecidableEq α] [DecidableEq β]
    (s : Finset (α ⊕ ℕ)) (j : β) :
    Sum.inl (Sum.inr j) ∉ s.image (@mapLeft α β) := by
  simp only [Finset.mem_image, not_exists, not_and]
  intro x _; cases x <;> simp [mapLeft]

private theorem mem_image_mapLeft_out {α β : Type} [DecidableEq α] [DecidableEq β]
    (s : Finset (α ⊕ ℕ)) (k : ℕ) :
    Sum.inr k ∈ s.image (@mapLeft α β) ↔ Sum.inr k ∈ s := by
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, h⟩
    cases x with
    | inl _ => simp [mapLeft] at h
    | inr m => simp only [mapLeft, Sum.inr.injEq] at h; rwa [← h]
  · intro h; exact ⟨Sum.inr k, h, rfl⟩

private theorem mem_image_mapRight_inr {α β : Type} [DecidableEq α] [DecidableEq β]
    (s : Finset (β ⊕ ℕ)) (j : β) :
    Sum.inl (Sum.inr j) ∈ s.image (@mapRight α β) ↔ Sum.inl j ∈ s := by
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, h⟩
    cases x with
    | inl i => simp only [mapRight, Sum.inl.injEq, Sum.inr.injEq] at h; rwa [← h]
    | inr _ => simp [mapRight] at h
  · intro h; exact ⟨Sum.inl j, h, rfl⟩

private theorem mem_image_mapRight_inl_nu {α β : Type} [DecidableEq α] [DecidableEq β]
    (s : Finset (β ⊕ ℕ)) (i : α) :
    Sum.inl (Sum.inl i) ∉ s.image (@mapRight α β) := by
  simp only [Finset.mem_image, not_exists, not_and]
  intro x _; cases x <;> simp [mapRight]

private theorem mem_image_mapRight_out {α β : Type} [DecidableEq α] [DecidableEq β]
    (s : Finset (β ⊕ ℕ)) (k : ℕ) :
    Sum.inr k ∈ s.image (@mapRight α β) ↔ Sum.inr k ∈ s := by
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, h⟩
    cases x with
    | inl _ => simp [mapRight] at h
    | inr m => simp only [mapRight, Sum.inr.injEq] at h; rwa [← h]
  · intro h; exact ⟨Sum.inr k, h, rfl⟩

private theorem finset_image_congr_eq {α β : Type}
    {inst1 inst2 : DecidableEq β} {f₁ f₂ : α → β}
    (h : ∀ a, f₁ a = f₂ a) (s : Finset α) :
    @Finset.image α β inst1 f₁ s = @Finset.image α β inst2 f₂ s := by
  apply Finset.ext; intro b
  rw [@Finset.mem_image _ _ inst1, @Finset.mem_image _ _ inst2]
  exact ⟨fun ⟨a, ha, hb⟩ => ⟨a, ha, (h a).symm.trans hb⟩,
         fun ⟨a, ha, hb⟩ => ⟨a, ha, (h a).trans hb⟩⟩

private theorem finset_image_comp_eq {α β γ : Type}
    {instB : DecidableEq β} {instC : DecidableEq γ}
    (f : α → β) (g : β → γ) (f' : α → γ)
    (h : ∀ a, g (f a) = f' a) (s : Finset α) :
    @Finset.image β γ instC g (@Finset.image α β instB f s) = @Finset.image α γ instC f' s := by
  apply Finset.ext; intro c
  rw [@Finset.mem_image _ _ instC, @Finset.mem_image _ _ instC]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rcases (@Finset.mem_image _ _ instB f s b).mp hb with ⟨a, ha, rfl⟩
    exact ⟨a, ha, (h a).symm⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨f a, (@Finset.mem_image _ _ instB f s (f a)).mpr ⟨a, ha, rfl⟩, h a⟩

private theorem finset_image_image_eq {α β₁ β₂ γ : Type}
    {inst1 : DecidableEq β₁} {inst2 : DecidableEq β₂} {instC₁ instC₂ : DecidableEq γ}
    {f₁ : α → β₁} {g₁ : β₁ → γ} {f₂ : α → β₂} {g₂ : β₂ → γ}
    (h : ∀ a, g₁ (f₁ a) = g₂ (f₂ a)) (s : Finset α) :
    @Finset.image β₁ γ instC₁ g₁ (@Finset.image α β₁ inst1 f₁ s) =
    @Finset.image β₂ γ instC₂ g₂ (@Finset.image α β₂ inst2 f₂ s) := by
  apply Finset.ext; intro c
  rw [@Finset.mem_image _ _ instC₁, @Finset.mem_image _ _ instC₂]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rcases (@Finset.mem_image _ _ inst1 f₁ s b).mp hb with ⟨a, ha, rfl⟩
    exact ⟨f₂ a, (@Finset.mem_image _ _ inst2 f₂ s _).mpr ⟨a, ha, rfl⟩, (h a).symm⟩
  · rintro ⟨b, hb, rfl⟩
    rcases (@Finset.mem_image _ _ inst2 f₂ s b).mp hb with ⟨a, ha, rfl⟩
    exact ⟨f₁ a, (@Finset.mem_image _ _ inst1 f₁ s _).mpr ⟨a, ha, rfl⟩, h a⟩

private theorem finset_image_inv_eq {α β : Type}
    {instA : DecidableEq α} {instB : DecidableEq β}
    {f : α → β} {g : β → α} (h : ∀ a, g (f a) = a) (s : Finset α) :
    @Finset.image β α instA g (@Finset.image α β instB f s) = s := by
  apply Finset.ext; intro a
  rw [@Finset.mem_image _ _ instA]
  constructor
  · rintro ⟨b, hb, rfl⟩
    rcases (@Finset.mem_image _ _ instB f s b).mp hb with ⟨a', ha', rfl⟩
    rwa [h a']
  · intro ha
    exact ⟨f a, (@Finset.mem_image _ _ instB f s _).mpr ⟨a, ha, rfl⟩, h a⟩

/-- Behavior of `activeEdges` under lifting `Proc.rename (fun j => liftName (c + j)) k`. -/
theorem Proc.activeEdges_rename_lift {T : Type u} (c k : ℕ) : (P : Proc T) →
    (Proc.rename (fun j => liftName (c + j)) k P).activeEdges =
      (fun e => e.image (Sum.map (Proc.nuPosRenameEquiv (fun j => liftName (c + j)) k P).symm
        (fun i => if c + k ≤ i then i + 1 else i))) '' P.activeEdges
  | .nil => by simp [Proc.rename, Proc.activeEdges]
  | .choice M | .repl M => by
    simp only [Proc.rename, Proc.activeEdges, Choice.freeVars_rename_lift]
    by_cases hne : M.freeVars.Nonempty
    · have hne' : (liftVarSet (c + k) M.freeVars).Nonempty := hne.image _
      simp only [hne, hne', ↓reduceIte, Set.image_singleton, Set.singleton_eq_singleton_iff]
      unfold liftVarSet
      apply finset_image_image_eq; intro _; rfl
    · have hne' : ¬ (liftVarSet (c + k) M.freeVars).Nonempty := fun ⟨_, hy⟩ => by
        rcases Finset.mem_image.mp hy with ⟨i, hi, _⟩; exact hne ⟨i, hi⟩
      simp [hne, hne']
  | .nu t P => by
    simp only [Proc.rename, Proc.activeEdges]
    rw [Proc.activeEdges_rename_lift c (k + 1) P]
    have hfun : ∀ x : P.NuPos ⊕ ℕ,
        bindZero (Sum.map (Proc.nuPosRenameEquiv (fun j => liftName (c + j)) (k + 1) P).symm
          (fun i => if c + (k + 1) ≤ i then i + 1 else i) x) =
        Sum.map (Proc.nuPosRenameEquiv (fun j => liftName (c + j)) k (.nu t P)).symm
          (fun i => if c + k ≤ i then i + 1 else i) (bindZero x) := by
      intro x
      cases x with
      | inl i => rfl
      | inr m =>
        cases m with
        | zero =>
          have h0 : ¬ c + (k + 1) ≤ 0 := by omega
          simp [bindZero, h0, Proc.nuPosRenameEquiv]; rfl
        | succ r =>
          by_cases h1 : c + k ≤ r
          · have h2 : c + (k + 1) ≤ r + 1 := by omega
            simp [bindZero, h1, h2]; rfl
          · have h2 : ¬ c + (k + 1) ≤ r + 1 := by omega
            simp [bindZero, h1, h2]; rfl
    ext e
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩
      exact ⟨e₀.image bindZero, ⟨e₀, he₀, rfl⟩, (finset_image_image_eq hfun e₀).symm⟩
    · rintro ⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩
      exact ⟨_, ⟨e₀, he₀, rfl⟩, finset_image_image_eq hfun e₀⟩
  | .par P Q => by
    simp only [Proc.rename, Proc.activeEdges]
    rw [Proc.activeEdges_rename_lift c k P, Proc.activeEdges_rename_lift c k Q]
    have hL : ∀ x : P.NuPos ⊕ ℕ,
        mapLeft (Sum.map (Proc.nuPosRenameEquiv (fun j => liftName (c + j)) k P).symm
          (fun i => if c + k ≤ i then i + 1 else i) x) =
        Sum.map (Proc.nuPosRenameEquiv (fun j => liftName (c + j)) k (.par P Q)).symm
          (fun i => if c + k ≤ i then i + 1 else i) (mapLeft x) := fun x => by
      cases x <;> rfl
    have hR : ∀ x : Q.NuPos ⊕ ℕ,
        mapRight (Sum.map (Proc.nuPosRenameEquiv (fun j => liftName (c + j)) k Q).symm
          (fun i => if c + k ≤ i then i + 1 else i) x) =
        Sum.map (Proc.nuPosRenameEquiv (fun j => liftName (c + j)) k (.par P Q)).symm
          (fun i => if c + k ≤ i then i + 1 else i) (mapRight x) := fun x => by
      cases x <;> rfl
    ext e
    simp only [Set.mem_union, Set.mem_image]
    constructor
    · rintro (⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩ | ⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩)
      · exact ⟨e₀.image mapLeft, Or.inl ⟨e₀, he₀, rfl⟩, (finset_image_image_eq hL e₀).symm⟩
      · exact ⟨e₀.image mapRight, Or.inr ⟨e₀, he₀, rfl⟩, (finset_image_image_eq hR e₀).symm⟩
    · rintro ⟨_, (⟨e₀, he₀, rfl⟩ | ⟨e₀, he₀, rfl⟩), rfl⟩
      · exact Or.inl ⟨_, ⟨e₀, he₀, rfl⟩, finset_image_image_eq hL e₀⟩
      · exact Or.inr ⟨_, ⟨e₀, he₀, rfl⟩, finset_image_image_eq hR e₀⟩

/-- Behavior of `activeEdges` under swap `Proc.rename (fun j => swapNameAt j) k`. -/
theorem Proc.activeEdges_rename_swap {T : Type u} (k : ℕ) : (P : Proc T) →
    (Proc.rename (fun j => swapNameAt j) k P).activeEdges =
      (fun e => e.image (Sum.map (Proc.nuPosRenameEquiv (fun j => swapNameAt j) k P).symm
        (fun i => if i = k then k + 1 else if i = k + 1 then k else i))) '' P.activeEdges
  | .nil => by simp [Proc.rename, Proc.activeEdges]
  | .choice M | .repl M => by
    simp only [Proc.rename, Proc.activeEdges, Choice.freeVars_rename_swap]
    by_cases hne : M.freeVars.Nonempty
    · have hne' : (swapVarSet k M.freeVars).Nonempty := hne.image _
      simp only [hne, hne', ↓reduceIte, Set.image_singleton, Set.singleton_eq_singleton_iff]
      unfold swapVarSet
      apply finset_image_image_eq; intro _; rfl
    · have hne' : ¬ (swapVarSet k M.freeVars).Nonempty := fun ⟨_, hy⟩ => by
        rcases Finset.mem_image.mp hy with ⟨i, hi, _⟩; exact hne ⟨i, hi⟩
      simp [hne, hne']
  | .nu t P => by
    simp only [Proc.rename, Proc.activeEdges]
    rw [Proc.activeEdges_rename_swap (k + 1) P]
    have hfun : ∀ x : P.NuPos ⊕ ℕ,
        bindZero (Sum.map (Proc.nuPosRenameEquiv (fun j => swapNameAt j) (k + 1) P).symm
          (fun i => if i = k + 1 then k + 2 else if i = k + 2 then k + 1 else i) x) =
        Sum.map (Proc.nuPosRenameEquiv (fun j => swapNameAt j) k (.nu t P)).symm
          (fun i => if i = k then k + 1 else if i = k + 1 then k else i) (bindZero x) := by
      intro x
      cases x with
      | inl i => rfl
      | inr m =>
        cases m with
        | zero => simp [bindZero, Proc.nuPosRenameEquiv]; rfl
        | succ r =>
          by_cases h1 : r = k
          · subst h1; simp [bindZero]; rfl
          · by_cases h2 : r = k + 1
            · subst h2; simp [bindZero]; rfl
            · simp [bindZero, h1, h2]; rfl
    ext e
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩
      exact ⟨e₀.image bindZero, ⟨e₀, he₀, rfl⟩, (finset_image_image_eq hfun e₀).symm⟩
    · rintro ⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩
      exact ⟨_, ⟨e₀, he₀, rfl⟩, finset_image_image_eq hfun e₀⟩
  | .par P Q => by
    simp only [Proc.rename, Proc.activeEdges]
    rw [Proc.activeEdges_rename_swap k P, Proc.activeEdges_rename_swap k Q]
    have hL : ∀ x : P.NuPos ⊕ ℕ,
        mapLeft (Sum.map (Proc.nuPosRenameEquiv (fun j => swapNameAt j) k P).symm
          (fun i => if i = k then k + 1 else if i = k + 1 then k else i) x) =
        Sum.map (Proc.nuPosRenameEquiv (fun j => swapNameAt j) k (.par P Q)).symm
          (fun i => if i = k then k + 1 else if i = k + 1 then k else i) (mapLeft x) := fun x => by
      cases x <;> rfl
    have hR : ∀ x : Q.NuPos ⊕ ℕ,
        mapRight (Sum.map (Proc.nuPosRenameEquiv (fun j => swapNameAt j) k Q).symm
          (fun i => if i = k then k + 1 else if i = k + 1 then k else i) x) =
        Sum.map (Proc.nuPosRenameEquiv (fun j => swapNameAt j) k (.par P Q)).symm
          (fun i => if i = k then k + 1 else if i = k + 1 then k else i) (mapRight x) := fun x => by
      cases x <;> rfl
    ext e
    simp only [Set.mem_union, Set.mem_image]
    constructor
    · rintro (⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩ | ⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩)
      · exact ⟨e₀.image mapLeft, Or.inl ⟨e₀, he₀, rfl⟩, (finset_image_image_eq hL e₀).symm⟩
      · exact ⟨e₀.image mapRight, Or.inr ⟨e₀, he₀, rfl⟩, (finset_image_image_eq hR e₀).symm⟩
    · rintro ⟨_, (⟨e₀, he₀, rfl⟩ | ⟨e₀, he₀, rfl⟩), rfl⟩
      · exact Or.inl ⟨_, ⟨e₀, he₀, rfl⟩, finset_image_image_eq hL e₀⟩
      · exact Or.inr ⟨_, ⟨e₀, he₀, rfl⟩, finset_image_image_eq hR e₀⟩

private def activeGraphEquivOfFull {T : Type u} (P Q : Proc T) (ψ : P.NuPos ≃ Q.NuPos)
    (hlab : ∀ u, Q.nuLabel (ψ u) = P.nuLabel u)
    (hedge : ∀ e, e ∈ P.activeEdges ↔ e.image (Sum.map ψ id) ∈ Q.activeEdges) :
    ActiveGraphEquiv P Q := by
  have hcompL : ∀ e' : Finset (Q.NuPos ⊕ ℕ),
      (e'.image (Sum.map ψ.symm id)).image (Sum.map ψ id) = e' := fun e' =>
    finset_image_inv_eq (fun x => by cases x <;> simp) e'
  have hused : ∀ u, P.usedNu u ↔ Q.usedNu (ψ u) := fun u =>
    ⟨fun ⟨e, he, hu⟩ => ⟨e.image (Sum.map ψ id), (hedge e).mp he,
        Finset.mem_image.2 ⟨Sum.inl u, hu, rfl⟩⟩,
     fun ⟨e', he', hv⟩ => ⟨e'.image (Sum.map ψ.symm id),
        (hedge _).mpr ((hcompL e').symm ▸ he'),
        Finset.mem_image.2 ⟨Sum.inl (ψ u), hv, by simp⟩⟩⟩
  let eqv : {u : P.NuPos // P.usedNu u} ≃ {v : Q.NuPos // Q.usedNu v} :=
    { toFun := fun u => ⟨ψ u.1, (hused u.1).mp u.2⟩
      invFun := fun v => ⟨ψ.symm v.1, (hused (ψ.symm v.1)).mpr (by simpa using v.2)⟩
      left_inv := fun u => Subtype.ext (ψ.symm_apply_apply u.1)
      right_inv := fun v => Subtype.ext (ψ.apply_symm_apply v.1) }
  have hmatch : ∀ e : Finset (P.NuPos ⊕ ℕ), EdgeMatch P Q eqv e (e.image (Sum.map ψ id)) := fun e =>
    ⟨fun u => by
      simp only [Finset.mem_image, eqv, Equiv.coe_fn_mk]
      exact ⟨fun hu => ⟨Sum.inl u.1, hu, rfl⟩, fun ⟨x, hx, hEq⟩ => by
        cases x with
        | inr _ => simp at hEq
        | inl i => simp only [Sum.map_inl, Sum.inl.injEq] at hEq; rwa [← ψ.injective hEq]⟩,
     fun k => by
      simp only [Finset.mem_image]
      exact ⟨fun hk => ⟨Sum.inr k, hk, rfl⟩, fun ⟨x, hx, hEq⟩ => by
        cases x with
        | inl _ => simp at hEq
        | inr j => simp only [Sum.map_inr, id_eq, Sum.inr.injEq] at hEq; rwa [← hEq]⟩⟩
  exact ⟨eqv, fun u => hlab u.1,
    fun e he => ⟨e.image (Sum.map ψ id), (hedge e).mp he, hmatch e⟩,
    fun e' he' => ⟨e'.image (Sum.map ψ.symm id), (hedge _).mpr ((hcompL e').symm ▸ he'), by
      have hm := hmatch (e'.image (Sum.map ψ.symm id))
      rwa [hcompL e'] at hm⟩⟩

/-- Lifting `ActiveGraphEquiv` underneath an annotated restriction `nu t`. -/
def ActiveGraphEquiv.nu {T : Type u} (t : T) {P Q : Proc T} (h : ActiveGraphEquiv P Q) :
    ActiveGraphEquiv (.nu t P) (.nu t Q) := by
  have h0 : (Proc.nu t P).usedNu (.inl ()) ↔ (Proc.nu t Q).usedNu (.inl ()) := by
    simp only [Proc.usedNu, Proc.activeEdges, Set.mem_image, exists_exists_and_eq_and,
      mem_image_bindZero_inl_unit]
    exact ⟨fun ⟨e₁, he₁, h1⟩ => let ⟨e₂, he₂, _, ho⟩ := h.edge_fwd e₁ he₁; ⟨e₂, he₂, (ho 0).mp h1⟩,
      fun ⟨e₂, he₂, h2⟩ => let ⟨e₁, he₁, _, ho⟩ := h.edge_bwd e₂ he₂; ⟨e₁, he₁, (ho 0).mpr h2⟩⟩
  have hP : ∀ i : P.NuPos, (Proc.nu t P).usedNu (.inr i) ↔ P.usedNu i := fun i => by
    simp only [Proc.usedNu, Proc.activeEdges, Set.mem_image, exists_exists_and_eq_and,
      mem_image_bindZero_inl_inr]
  have hQ : ∀ j : Q.NuPos, (Proc.nu t Q).usedNu (.inr j) ↔ Q.usedNu j := fun j => by
    simp only [Proc.usedNu, Proc.activeEdges, Set.mem_image, exists_exists_and_eq_and,
      mem_image_bindZero_inl_inr]
  let eqv : {u : Unit ⊕ P.NuPos // (Proc.nu t P).usedNu u} ≃
      {v : Unit ⊕ Q.NuPos // (Proc.nu t Q).usedNu v} :=
    { toFun := fun ⟨u, hu⟩ => match u with
        | .inl () => ⟨.inl (), h0.mp hu⟩
        | .inr i => ⟨.inr (h.equiv ⟨i, (hP i).mp hu⟩).1, (hQ _).mpr (h.equiv ⟨i, (hP i).mp hu⟩).2⟩
      invFun := fun ⟨v, hv⟩ => match v with
        | .inl () => ⟨.inl (), h0.mpr hv⟩
        | .inr j => ⟨.inr (h.equiv.symm ⟨j, (hQ j).mp hv⟩).1,
            (hP _).mpr (h.equiv.symm ⟨j, (hQ j).mp hv⟩).2⟩
      left_inv := fun ⟨u, hu⟩ => by
        cases u with
        | inl a => cases a; rfl
        | inr i => apply Subtype.ext; simp [h.equiv.symm_apply_apply]
      right_inv := fun ⟨v, hv⟩ => by
        cases v with
        | inl a => cases a; rfl
        | inr j => apply Subtype.ext; simp [h.equiv.apply_symm_apply] }
  have hmatch : ∀ e₁ e₂, EdgeMatch P Q h.equiv e₁ e₂ →
      EdgeMatch (.nu t P) (.nu t Q) eqv (e₁.image bindZero) (e₂.image bindZero) := by
    intro e₁ e₂ ⟨hnu, ho⟩
    refine ⟨fun ⟨u, hu⟩ => ?_, fun k => by
      rw [mem_image_bindZero_inr, mem_image_bindZero_inr]; exact ho (k + 1)⟩
    cases u with
    | inl a =>
      cases a
      change Sum.inl (Sum.inl ()) ∈ e₁.image bindZero ↔ Sum.inl (Sum.inl ()) ∈ e₂.image bindZero
      rw [mem_image_bindZero_inl_unit, mem_image_bindZero_inl_unit]
      exact ho 0
    | inr i =>
      change Sum.inl (Sum.inr i) ∈ e₁.image bindZero ↔
        Sum.inl (Sum.inr (h.equiv ⟨i, (hP i).mp hu⟩).1) ∈ e₂.image bindZero
      rw [mem_image_bindZero_inl_inr, mem_image_bindZero_inl_inr]
      exact hnu ⟨i, (hP i).mp hu⟩
  refine ⟨eqv, fun ⟨u, hu⟩ => ?_,
    fun _ ⟨e₁, he₁, hEq⟩ => by
      subst hEq
      obtain ⟨e₂, he₂, hm⟩ := h.edge_fwd e₁ he₁
      exact ⟨e₂.image bindZero, ⟨e₂, he₂, rfl⟩, hmatch e₁ e₂ hm⟩,
    fun _ ⟨e₂, he₂, hEq⟩ => by
      subst hEq
      obtain ⟨e₁, he₁, hm⟩ := h.edge_bwd e₂ he₂
      exact ⟨e₁.image bindZero, ⟨e₁, he₁, rfl⟩, hmatch e₁ e₂ hm⟩⟩
  cases u with
  | inl a => cases a; rfl
  | inr i => exact h.label_eq ⟨i, (hP i).mp hu⟩

/-- Lifting `ActiveGraphEquiv` across parallel composition `par`. -/
def ActiveGraphEquiv.par {T : Type u} {P P' Q Q' : Proc T}
    (hP : ActiveGraphEquiv P P') (hQ : ActiveGraphEquiv Q Q') :
    ActiveGraphEquiv (.par P Q) (.par P' Q') := by
  have hL : ∀ {A B : Proc T} (i : A.NuPos), (Proc.par A B).usedNu (.inl i) ↔ A.usedNu i := by
    intro A B i
    simp only [Proc.usedNu, Proc.activeEdges, Set.mem_union, Set.mem_image]
    constructor
    · rintro ⟨_, (⟨e, he, rfl⟩ | ⟨e, _, rfl⟩), hi⟩
      · exact ⟨e, he, (mem_image_mapLeft_inl e i).mp hi⟩
      · exact False.elim (mem_image_mapRight_inl_nu e i hi)
    · rintro ⟨e, he, hi⟩
      exact ⟨e.image mapLeft, Or.inl ⟨e, he, rfl⟩, (mem_image_mapLeft_inl e i).mpr hi⟩
  have hR : ∀ {A B : Proc T} (j : B.NuPos), (Proc.par A B).usedNu (.inr j) ↔ B.usedNu j := by
    intro A B j
    simp only [Proc.usedNu, Proc.activeEdges, Set.mem_union, Set.mem_image]
    constructor
    · rintro ⟨_, (⟨e, _, rfl⟩ | ⟨e, he, rfl⟩), hj⟩
      · exact False.elim (mem_image_mapLeft_inr_nu e j hj)
      · exact ⟨e, he, (mem_image_mapRight_inr e j).mp hj⟩
    · rintro ⟨e, he, hj⟩
      exact ⟨e.image mapRight, Or.inr ⟨e, he, rfl⟩, (mem_image_mapRight_inr e j).mpr hj⟩
  let eqv : {u : P.NuPos ⊕ Q.NuPos // (Proc.par P Q).usedNu u} ≃
      {v : P'.NuPos ⊕ Q'.NuPos // (Proc.par P' Q').usedNu v} :=
    { toFun := fun ⟨u, hu⟩ => match u with
        | .inl i => ⟨.inl (hP.equiv ⟨i, (hL i).mp hu⟩).1,
            (hL _).mpr (hP.equiv ⟨i, (hL i).mp hu⟩).2⟩
        | .inr j => ⟨.inr (hQ.equiv ⟨j, (hR j).mp hu⟩).1,
            (hR _).mpr (hQ.equiv ⟨j, (hR j).mp hu⟩).2⟩
      invFun := fun ⟨v, hv⟩ => match v with
        | .inl i => ⟨.inl (hP.equiv.symm ⟨i, (hL i).mp hv⟩).1,
            (hL _).mpr (hP.equiv.symm ⟨i, (hL i).mp hv⟩).2⟩
        | .inr j => ⟨.inr (hQ.equiv.symm ⟨j, (hR j).mp hv⟩).1,
            (hR _).mpr (hQ.equiv.symm ⟨j, (hR j).mp hv⟩).2⟩
      left_inv := fun ⟨u, hu⟩ => by
        cases u with
        | inl i => apply Subtype.ext; simp [hP.equiv.symm_apply_apply]
        | inr j => apply Subtype.ext; simp [hQ.equiv.symm_apply_apply]
      right_inv := fun ⟨v, hv⟩ => by
        cases v with
        | inl i => apply Subtype.ext; simp [hP.equiv.apply_symm_apply]
        | inr j => apply Subtype.ext; simp [hQ.equiv.apply_symm_apply] }
  have hmatchL : ∀ e₁ e₂, EdgeMatch P P' hP.equiv e₁ e₂ →
      EdgeMatch (.par P Q) (.par P' Q') eqv (e₁.image mapLeft) (e₂.image mapLeft) := by
    intro e₁ e₂ ⟨hnu, ho⟩
    refine ⟨fun ⟨u, hu⟩ => ?_, fun k => by
      rw [mem_image_mapLeft_out, mem_image_mapLeft_out]; exact ho k⟩
    cases u with
    | inl i =>
      change Sum.inl (Sum.inl i) ∈ e₁.image mapLeft ↔
        Sum.inl (Sum.inl (hP.equiv ⟨i, (hL i).mp hu⟩).1) ∈ e₂.image mapLeft
      rw [mem_image_mapLeft_inl, mem_image_mapLeft_inl]; exact hnu ⟨i, (hL i).mp hu⟩
    | inr j =>
      change Sum.inl (Sum.inr j) ∈ e₁.image mapLeft ↔
        Sum.inl (Sum.inr (hQ.equiv ⟨j, (hR j).mp hu⟩).1) ∈ e₂.image mapLeft
      exact ⟨fun h => False.elim (mem_image_mapLeft_inr_nu e₁ j h),
        fun h => False.elim (mem_image_mapLeft_inr_nu e₂ _ h)⟩
  have hmatchR : ∀ e₁ e₂, EdgeMatch Q Q' hQ.equiv e₁ e₂ →
      EdgeMatch (.par P Q) (.par P' Q') eqv (e₁.image mapRight) (e₂.image mapRight) := by
    intro e₁ e₂ ⟨hnu, ho⟩
    refine ⟨fun ⟨u, hu⟩ => ?_, fun k => by
      rw [mem_image_mapRight_out, mem_image_mapRight_out]; exact ho k⟩
    cases u with
    | inl i =>
      change Sum.inl (Sum.inl i) ∈ e₁.image mapRight ↔
        Sum.inl (Sum.inl (hP.equiv ⟨i, (hL i).mp hu⟩).1) ∈ e₂.image mapRight
      exact ⟨fun h => False.elim (mem_image_mapRight_inl_nu e₁ i h),
        fun h => False.elim (mem_image_mapRight_inl_nu e₂ _ h)⟩
    | inr j =>
      change Sum.inl (Sum.inr j) ∈ e₁.image mapRight ↔
        Sum.inl (Sum.inr (hQ.equiv ⟨j, (hR j).mp hu⟩).1) ∈ e₂.image mapRight
      rw [mem_image_mapRight_inr, mem_image_mapRight_inr]; exact hnu ⟨j, (hR j).mp hu⟩
  refine ⟨eqv, fun ⟨u, hu⟩ => ?_, ?_, ?_⟩
  · cases u with
    | inl i => exact hP.label_eq ⟨i, (hL i).mp hu⟩
    | inr j => exact hQ.label_eq ⟨j, (hR j).mp hu⟩
  · rintro _ (⟨e₁, he₁, rfl⟩ | ⟨e₁, he₁, rfl⟩)
    · obtain ⟨e₂, he₂, hm⟩ := hP.edge_fwd e₁ he₁
      exact ⟨e₂.image mapLeft, Or.inl ⟨e₂, he₂, rfl⟩, hmatchL e₁ e₂ hm⟩
    · obtain ⟨e₂, he₂, hm⟩ := hQ.edge_fwd e₁ he₁
      exact ⟨e₂.image mapRight, Or.inr ⟨e₂, he₂, rfl⟩, hmatchR e₁ e₂ hm⟩
  · rintro _ (⟨e₂, he₂, rfl⟩ | ⟨e₂, he₂, rfl⟩)
    · obtain ⟨e₁, he₁, hm⟩ := hP.edge_bwd e₂ he₂
      exact ⟨e₁.image mapLeft, Or.inl ⟨e₁, he₁, rfl⟩, hmatchL e₁ e₂ hm⟩
    · obtain ⟨e₁, he₁, hm⟩ := hQ.edge_bwd e₂ he₂
      exact ⟨e₁.image mapRight, Or.inr ⟨e₁, he₁, rfl⟩, hmatchR e₁ e₂ hm⟩

/-- **Structural Congruence Preserves the Labeled Active Restriction Hypergraph:**
whenever `Cong P Q`, the non-isolated labeled active restriction hypergraphs of `P` and `Q` are
isomorphic (`Nonempty (ActiveGraphEquiv P Q)`). -/
theorem Cong.activeGraphEquiv {T : Type u} {P Q : Proc T} :
    Cong P Q → Nonempty (ActiveGraphEquiv P Q)
  | .refl P => ⟨ActiveGraphEquiv.refl P⟩
  | .symm h => let ⟨e⟩ := Cong.activeGraphEquiv h; ⟨e.symm⟩
  | .trans h₁ h₂ => let ⟨e₁⟩ := Cong.activeGraphEquiv h₁; let ⟨e₂⟩ := Cong.activeGraphEquiv h₂; ⟨e₁.trans e₂⟩
  | .par_comm P Q => by
    let ψ : P.NuPos ⊕ Q.NuPos ≃ Q.NuPos ⊕ P.NuPos := Equiv.sumComm _ _
    refine ⟨activeGraphEquivOfFull (.par P Q) (.par Q P) ψ (fun u => by cases u <;> rfl) ?_⟩
    intro e; simp only [Proc.activeEdges, Set.mem_union, Set.mem_image]
    have h1 : ∀ e₀ : Finset (P.NuPos ⊕ ℕ), (e₀.image mapLeft).image (Sum.map ψ id) = e₀.image mapRight :=
      finset_image_comp_eq mapLeft (Sum.map ψ id) mapRight (fun x => by cases x <;> rfl)
    have h2 : ∀ e₀ : Finset (Q.NuPos ⊕ ℕ), (e₀.image mapRight).image (Sum.map ψ id) = e₀.image mapLeft :=
      finset_image_comp_eq mapRight (Sum.map ψ id) mapLeft (fun x => by cases x <;> rfl)
    have hinv : ∀ s : Finset ((P.NuPos ⊕ Q.NuPos) ⊕ ℕ), (s.image (Sum.map ψ id)).image (Sum.map ψ.symm id) = s :=
      finset_image_inv_eq (fun x => by cases x <;> simp)
    refine ⟨?_, ?_⟩
    · rintro (⟨e₀, he₀, rfl⟩ | ⟨e₀, he₀, rfl⟩)
      · exact .inr ⟨e₀, he₀, (h1 e₀).symm⟩
      · exact .inl ⟨e₀, he₀, (h2 e₀).symm⟩
    · rintro (⟨e₀, he₀, hEq⟩ | ⟨e₀, he₀, hEq⟩)
      · right; refine ⟨e₀, he₀, ?_⟩
        rw [← h2 e₀] at hEq; simpa [hinv] using congrArg (Finset.image (Sum.map ψ.symm id)) hEq
      · left; refine ⟨e₀, he₀, ?_⟩
        rw [← h1 e₀] at hEq; simpa [hinv] using congrArg (Finset.image (Sum.map ψ.symm id)) hEq
  | .par_assoc P Q R => by
    let ψ : (P.NuPos ⊕ Q.NuPos) ⊕ R.NuPos ≃ P.NuPos ⊕ (Q.NuPos ⊕ R.NuPos) := Equiv.sumAssoc _ _ _
    refine ⟨activeGraphEquivOfFull (.par (.par P Q) R) (.par P (.par Q R)) ψ
      (fun u => by rcases u with (i | j) | k <;> rfl) ?_⟩
    intro e; simp only [Proc.activeEdges, Set.mem_union, Set.mem_image]
    have h1 : ∀ e₀ : Finset (P.NuPos ⊕ ℕ), ((e₀.image mapLeft).image mapLeft).image (Sum.map ψ id) = e₀.image mapLeft :=
      fun e₀ => by
        rw [finset_image_comp_eq mapLeft mapLeft (mapLeft ∘ mapLeft) (fun _ => rfl) e₀]
        exact finset_image_comp_eq (mapLeft ∘ mapLeft) (Sum.map ψ id) mapLeft (fun x => by cases x <;> rfl) e₀
    have h2 : ∀ e₀ : Finset (Q.NuPos ⊕ ℕ),
        ((e₀.image mapRight).image mapLeft).image (Sum.map ψ id) = (e₀.image mapLeft).image mapRight := fun e₀ => by
      rw [finset_image_comp_eq mapRight mapLeft (mapLeft ∘ mapRight) (fun _ => rfl) e₀]
      exact finset_image_image_eq (fun x => by cases x <;> rfl) e₀
    have h3 : ∀ e₀ : Finset (R.NuPos ⊕ ℕ),
        (e₀.image mapRight).image (Sum.map ψ id) = (e₀.image mapRight).image mapRight :=
      finset_image_image_eq (fun x => by cases x <;> rfl)
    have hinv : ∀ s : Finset (((P.NuPos ⊕ Q.NuPos) ⊕ R.NuPos) ⊕ ℕ),
        (s.image (Sum.map ψ id)).image (Sum.map ψ.symm id) = s :=
      finset_image_inv_eq (fun x => by cases x <;> simp)
    refine ⟨?_, ?_⟩
    · rintro (⟨_, (⟨e₀, he₀, rfl⟩ | ⟨e₀, he₀, rfl⟩), rfl⟩ | ⟨e₀, he₀, rfl⟩)
      · exact .inl ⟨e₀, he₀, (h1 e₀).symm⟩
      · exact .inr ⟨e₀.image mapLeft, .inl ⟨e₀, he₀, rfl⟩, (h2 e₀).symm⟩
      · exact .inr ⟨e₀.image mapRight, .inr ⟨e₀, he₀, rfl⟩, (h3 e₀).symm⟩
    · rintro (⟨e₀, he₀, hEq⟩ | ⟨_, (⟨e₀, he₀, rfl⟩ | ⟨e₀, he₀, rfl⟩), hEq⟩)
      · left; refine ⟨e₀.image mapLeft, .inl ⟨e₀, he₀, rfl⟩, ?_⟩
        rw [← h1 e₀] at hEq; simpa [hinv] using congrArg (Finset.image (Sum.map ψ.symm id)) hEq
      · left; refine ⟨e₀.image mapRight, .inr ⟨e₀, he₀, rfl⟩, ?_⟩
        rw [← h2 e₀] at hEq; simpa [hinv] using congrArg (Finset.image (Sum.map ψ.symm id)) hEq
      · right; refine ⟨e₀, he₀, ?_⟩
        rw [← h3 e₀] at hEq; simpa [hinv] using congrArg (Finset.image (Sum.map ψ.symm id)) hEq
  | .par_nil P => by
    let ψ : P.NuPos ⊕ Empty ≃ P.NuPos := Equiv.sumEmpty _ _
    refine ⟨activeGraphEquivOfFull (.par P .nil) P ψ
      (fun u => by cases u with | inl _ => rfl | inr e => exact Empty.elim e) ?_⟩
    intro e; simp only [Proc.activeEdges, Set.image_empty, Set.union_empty, Set.mem_image]
    exact ⟨fun ⟨e₀, he₀, h⟩ => h ▸ by rwa [finset_image_inv_eq (fun x => by cases x <;> rfl) e₀],
      fun he => ⟨e.image (Sum.map ψ id), he,
        finset_image_inv_eq (fun x => by rcases x with (_ | e) | _ <;> [rfl; exact Empty.elim e; rfl]) e⟩⟩
  | .choice_nil =>
    let h1 : IsEmpty {u : Empty // (Proc.choice (.nil : Choice T)).usedNu u} := ⟨fun u => Empty.elim u.1⟩
    let h2 : IsEmpty {v : Empty // (Proc.nil : Proc T).usedNu v} := ⟨fun v => Empty.elim v.1⟩
    ⟨⟨@Equiv.equivOfIsEmpty _ _ h1 h2, fun u => Empty.elim u.1,
      fun _ he => by simp [Proc.activeEdges, Choice.freeVars] at he, fun _ he => by simp [Proc.activeEdges] at he⟩⟩
  | .nu_nil t =>
    have hno : ∀ u : Unit ⊕ Empty, ¬ (Proc.nu t .nil).usedNu u := fun _ ⟨_, he, _⟩ => by simp [Proc.activeEdges] at he
    let h1 : IsEmpty {u : Unit ⊕ Empty // (Proc.nu t .nil).usedNu u} := ⟨fun u => hno u.1 u.2⟩
    let h2 : IsEmpty {v : Empty // (Proc.nil : Proc T).usedNu v} := ⟨fun v => Empty.elim v.1⟩
    ⟨⟨@Equiv.equivOfIsEmpty _ _ h1 h2, fun u => (hno u.1 u.2).elim,
      fun _ he => by simp [Proc.activeEdges] at he, fun _ he => by simp [Proc.activeEdges] at he⟩⟩
  | .nu_swap s t P => by
    let eqR := Proc.nuPosRenameEquiv (fun j => swapNameAt j) 0 P
    let ψ : Unit ⊕ (Unit ⊕ P.NuPos) ≃ Unit ⊕ (Unit ⊕ P.swap.NuPos) :=
      { toFun := fun | .inl () => .inr (.inl ()) | .inr (.inl ()) => .inl () | .inr (.inr i) => .inr (.inr (eqR.symm i))
        invFun := fun | .inl () => .inr (.inl ()) | .inr (.inl ()) => .inl () | .inr (.inr j) => .inr (.inr (eqR j))
        left_inv := fun u => by rcases u with ⟨⟩ | (⟨⟩ | i) <;> simp [eqR.apply_symm_apply]
        right_inv := fun v => by rcases v with ⟨⟩ | (⟨⟩ | j) <;> simp [eqR.symm_apply_apply] }
    refine ⟨activeGraphEquivOfFull (.nu s (.nu t P)) (.nu t (.nu s P.swap)) ψ ?_ ?_⟩
    · intro u; rcases u with ⟨⟩ | (⟨⟩ | i)
      · rfl
      · rfl
      · change P.swap.nuLabel (eqR.symm i) = P.nuLabel i; unfold Proc.swap; rw [Proc.nuLabel_rename]; simp [eqR]
    · intro e; simp only [Proc.activeEdges, Proc.swap, Proc.activeEdges_rename_swap, Set.mem_image]
      have hmap : ∀ x : P.NuPos ⊕ ℕ, Sum.map ψ id (bindZero (bindZero x)) =
          bindZero (bindZero (Sum.map eqR.symm (fun i => if i = 0 then 1 else if i = 1 then 0 else i) x)) := by
        intro x; cases x with | inl _ => rfl | inr m => cases m with | zero => rfl | succ m' => cases m' <;> rfl
      have h3eq : ∀ e₀ : Finset (P.NuPos ⊕ ℕ), ((e₀.image bindZero).image bindZero).image (Sum.map ψ id) =
          ((e₀.image (Sum.map eqR.symm (fun i => if i = 0 then 1 else if i = 1 then 0 else i))).image bindZero).image
            bindZero := fun e₀ => by
        rw [finset_image_comp_eq bindZero bindZero (bindZero ∘ bindZero) (fun _ => rfl) e₀]
        rw [finset_image_comp_eq (Sum.map eqR.symm (fun i => if i = 0 then 1 else if i = 1 then 0 else i)) bindZero
          (bindZero ∘ Sum.map eqR.symm (fun i => if i = 0 then 1 else if i = 1 then 0 else i)) (fun _ => rfl) e₀]
        exact finset_image_image_eq hmap e₀
      have hinv : ∀ s : Finset ((Unit ⊕ (Unit ⊕ P.NuPos)) ⊕ ℕ),
          (s.image (Sum.map ψ id)).image (Sum.map ψ.symm id) = s :=
        finset_image_inv_eq (fun x => by cases x <;> simp)
      refine ⟨fun ⟨_, ⟨e₀, he₀, h1⟩, h2⟩ => h2 ▸ h1 ▸ ⟨_, ⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩, (h3eq e₀).symm⟩, ?_⟩
      rintro ⟨_, ⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩, hEq⟩
      refine ⟨e₀.image bindZero, ⟨e₀, he₀, rfl⟩, ?_⟩
      have hEq2 := hEq.symm.trans (h3eq e₀).symm
      simpa [hinv] using (congrArg (Finset.image (Sum.map ψ.symm id)) hEq2).symm
  | .repl_unfold M =>
    let h1 : IsEmpty {u : Empty // (Proc.repl M).usedNu u} := ⟨fun u => Empty.elim u.1⟩
    let h2 : IsEmpty {v : Empty ⊕ Empty // (Proc.par (.choice M) (.repl M)).usedNu v} :=
      ⟨fun v => by rcases v.1 with a | b <;> exact Empty.elim ‹_›⟩
    ⟨⟨@Equiv.equivOfIsEmpty _ _ h1 h2, fun u => Empty.elim u.1,
      fun e he => ⟨e.image mapLeft, .inl ⟨e, he, rfl⟩, fun u => Empty.elim u.1,
        fun k => (mem_image_mapLeft_out e k).symm⟩,
      fun _ h => h.elim
        (fun ⟨e, he, h'⟩ => h' ▸ ⟨e, he, fun u => Empty.elim u.1,
          fun k => (mem_image_mapLeft_out e k).symm⟩)
        (fun ⟨e, he, h'⟩ => h' ▸ ⟨e, he, fun u => Empty.elim u.1,
          fun k => (mem_image_mapRight_out e k).symm⟩)⟩⟩
  | .scope t P Q => by
    let eqL := Proc.nuPosRenameEquiv (fun j => liftName (0 + j)) 0 P
    let ψ : P.NuPos ⊕ (Unit ⊕ Q.NuPos) ≃ Unit ⊕ ((P.lift 0).NuPos ⊕ Q.NuPos) :=
      { toFun := fun | .inl i => .inr (.inl (eqL.symm i)) | .inr (.inl ()) => .inl () | .inr (.inr j) => .inr (.inr j)
        invFun := fun | .inl () => .inr (.inl ()) | .inr (.inl i) => .inl (eqL i) | .inr (.inr j) => .inr (.inr j)
        left_inv := fun u => by rcases u with i | (⟨⟩ | j) <;> simp [eqL.apply_symm_apply]
        right_inv := fun v => by rcases v with ⟨⟩ | (i | j) <;> simp [eqL.symm_apply_apply] }
    refine ⟨activeGraphEquivOfFull (.par P (.nu t Q)) (.nu t (.par (P.lift 0) Q)) ψ ?_ ?_⟩
    · intro u; rcases u with i | (⟨⟩ | j)
      · change (P.lift 0).nuLabel (eqL.symm i) = P.nuLabel i; unfold Proc.lift; rw [Proc.nuLabel_rename]; simp [eqL]
      · rfl
      · rfl
    · intro e
      simp only [Proc.activeEdges, Proc.lift, Proc.activeEdges_rename_lift, Nat.add_zero,
        Set.mem_union, Set.mem_image]
      have hPmap : ∀ x : P.NuPos ⊕ ℕ, Sum.map ψ id (mapLeft x) =
          bindZero (mapLeft (Sum.map eqL.symm (fun i => if 0 ≤ i then i + 1 else i) x)) := fun x => by
        cases x <;> simp [ψ, mapLeft, bindZero]
      have hQmap : ∀ x : Q.NuPos ⊕ ℕ, Sum.map ψ id (mapRight (bindZero x)) = bindZero (mapRight x) := fun x => by
        cases x with | inl _ => rfl | inr m => cases m <;> rfl
      have hPeq : ∀ e₀ : Finset (P.NuPos ⊕ ℕ), (e₀.image mapLeft).image (Sum.map ψ id) =
          ((e₀.image (Sum.map eqL.symm (fun i => if 0 ≤ i then i + 1 else i))).image mapLeft).image
            bindZero := fun e₀ => by
        rw [finset_image_comp_eq (Sum.map eqL.symm (fun i => if 0 ≤ i then i + 1 else i)) mapLeft
          (mapLeft ∘ Sum.map eqL.symm (fun i => if 0 ≤ i then i + 1 else i)) (fun _ => rfl) e₀]
        exact finset_image_image_eq hPmap e₀
      have hQeq : ∀ e₀ : Finset (Q.NuPos ⊕ ℕ), ((e₀.image bindZero).image mapRight).image (Sum.map ψ id) =
          (e₀.image mapRight).image bindZero := fun e₀ => by
        rw [finset_image_comp_eq bindZero mapRight (mapRight ∘ bindZero) (fun _ => rfl) e₀]
        exact finset_image_image_eq hQmap e₀
      have hinv : ∀ s : Finset ((P.NuPos ⊕ (Unit ⊕ Q.NuPos)) ⊕ ℕ),
          (s.image (Sum.map ψ id)).image (Sum.map ψ.symm id) = s :=
        finset_image_inv_eq (fun x => by cases x <;> simp)
      refine ⟨?_, ?_⟩
      · rintro (⟨e₀, he₀, rfl⟩ | ⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩)
        · exact ⟨(e₀.image (Sum.map eqL.symm (fun i => if 0 ≤ i then i + 1 else i))).image mapLeft,
            .inl ⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩, (hPeq e₀).symm⟩
        · exact ⟨e₀.image mapRight, .inr ⟨e₀, he₀, rfl⟩, (hQeq e₀).symm⟩
      · rintro ⟨_, (⟨_, ⟨e₀, he₀, rfl⟩, rfl⟩ | ⟨e₀, he₀, rfl⟩), hEq⟩
        · left; refine ⟨e₀, he₀, ?_⟩
          simpa [hinv] using (congrArg (Finset.image (Sum.map ψ.symm id)) (hEq.symm.trans (hPeq e₀).symm)).symm
        · right; refine ⟨e₀.image bindZero, ⟨e₀, he₀, rfl⟩, ?_⟩
          simpa [hinv] using (congrArg (Finset.image (Sum.map ψ.symm id)) (hEq.symm.trans (hQeq e₀).symm)).symm
  | .nu_cong t h => let ⟨e⟩ := Cong.activeGraphEquiv h; ⟨e.nu t⟩
  | .par_cong h₁ h₂ => let ⟨e₁⟩ := Cong.activeGraphEquiv h₁; let ⟨e₂⟩ := Cong.activeGraphEquiv h₂; ⟨e₁.par e₂⟩
  | .choice_cong hM | .repl_cong hM =>
    have hf := ChoiceCong.freeVars_eq hM
    ⟨⟨Equiv.equivOfIsEmpty _ _, fun u => Empty.elim u.1,
      fun e he => ⟨e, by simpa [Proc.activeEdges, hf] using he, fun u => Empty.elim u.1, fun _ => Iff.rfl⟩,
      fun e he => ⟨e, by simpa [Proc.activeEdges, hf] using he, fun u => Empty.elim u.1, fun _ => Iff.rfl⟩⟩⟩

/-! ## Section 4: Elimination-Tree Path Bound, Strict Depth Hierarchy, & Non-Depth-Bounded Term -/

/-- A simple path of `m` distinct active restrictions in the co-occurrence graph of `P`. -/
structure SimpleNuPath {T : Type u} (P : Proc T) (m : ℕ) where
  -- Sequence of `m` active restriction positions.
  vert : Fin m → P.NuPos
  -- Distinctness of vertices along the path.
  inj : Function.Injective vert
  -- Consecutive vertices co-occur in an active sequential component.
  adj : ∀ (i : ℕ) (h : i + 1 < m), P.NuAdj (vert ⟨i, by omega⟩) (vert ⟨i + 1, h⟩)

/-- **Elimination-Tree Path Bound:** Every simple path in the active restriction co-occurrence
graph of `P` has strictly fewer than `2 ^ P.nestNu` vertices. -/
theorem simplePath_len_lt_two_pow_nestNu {T : Type u} :
    (P : Proc T) → {m : ℕ} → SimpleNuPath P m → m < 2 ^ P.nestNu
  | .nil, m, path | .choice _, m, path | .repl _, m, path => by
    cases m with | zero => simp [Proc.nestNu] | succ m' => exact Empty.elim (path.vert ⟨0, Nat.succ_pos m'⟩)
  | .par P Q, m, path => by
    cases m with
    | zero => exact Nat.two_pow_pos _
    | succ m' =>
      have hsame : ∀ (i : ℕ) (h : i + 1 < m' + 1),
          ((path.vert ⟨i, by omega⟩).isLeft = true ↔ (path.vert ⟨i + 1, h⟩).isLeft = true) := by
        intro i hi; obtain ⟨_, e, he, hu, hv⟩ := path.adj i hi
        rcases he with ⟨e₀, _, rfl⟩ | ⟨e₀, _, rfl⟩
        · rcases Finset.mem_image.mp hu with ⟨x, _, hxu⟩; rcases Finset.mem_image.mp hv with ⟨y, _, hyv⟩
          cases x with
          | inr _ => simp [mapLeft] at hxu
          | inl _ => cases y with | inr _ => simp [mapLeft] at hyv | inl _ =>
            simp only [mapLeft, Sum.inl.injEq] at hxu hyv; rw [← hxu, ← hyv]; simp
        · rcases Finset.mem_image.mp hu with ⟨x, _, hxu⟩; rcases Finset.mem_image.mp hv with ⟨y, _, hyv⟩
          cases x with
          | inr _ => simp [mapRight] at hxu
          | inl _ => cases y with | inr _ => simp [mapRight] at hyv | inl _ =>
            simp only [mapRight, Sum.inl.injEq] at hxu hyv; rw [← hxu, ← hyv]; simp
      have hall : ∀ i : Fin (m' + 1),
          ((path.vert i).isLeft = true ↔ (path.vert ⟨0, Nat.succ_pos m'⟩).isLeft = true) := fun ⟨i, hi⟩ => by
        induction i with | zero => exact Iff.rfl | succ k ih => exact (hsame k hi).symm.trans (ih (by omega))
      cases h0 : path.vert ⟨0, Nat.succ_pos m'⟩ with
      | inl _ =>
        have hleft : ∀ i : Fin (m' + 1), (path.vert i).isLeft = true := fun i => (hall i).mpr (by rw [h0]; rfl)
        let getL : Fin (m' + 1) → P.NuPos := fun i => match hv : path.vert i with
          | .inl a => a | .inr _ => (by have := hleft i; simp [hv] at this : False).elim
        have hgetL : ∀ i, path.vert i = .inl (getL i) := fun i => by
          dsimp only [getL]; split <;> rename_i heq
          · exact heq
          · exact (by have := hleft i; simp [heq] at this : False).elim
        let subP : SimpleNuPath P (m' + 1) :=
          { vert := getL, inj := fun i j h => path.inj (by rw [hgetL i, hgetL j, h])
            adj := fun i hi => by
              obtain ⟨hne, e, he, hu, hv⟩ := path.adj i hi
              rw [hgetL ⟨i, by omega⟩] at hne hu; rw [hgetL ⟨i + 1, hi⟩] at hne hv
              refine ⟨fun h => hne (congrArg Sum.inl h), ?_⟩
              rcases he with ⟨e₀, he₀, rfl⟩ | ⟨e₀, _, rfl⟩
              · exact ⟨e₀, he₀, (mem_image_mapLeft_inl e₀ _).mp hu, (mem_image_mapLeft_inl e₀ _).mp hv⟩
              · exact (mem_image_mapRight_inl_nu e₀ _ hu).elim }
        exact lt_of_lt_of_le (simplePath_len_lt_two_pow_nestNu P subP)
          (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
      | inr _ =>
        have hright : ∀ i : Fin (m' + 1), (path.vert i).isLeft = false := fun i => by
          have := (hall i).mp
          cases hvi : path.vert i with
          | inl _ => have h1 := this (by rw [hvi]; rfl); rw [h0] at h1; exact (Bool.false_ne_true h1).elim
          | inr _ => rfl
        let getR : Fin (m' + 1) → Q.NuPos := fun i => match hv : path.vert i with
          | .inr b => b | .inl _ => (by have := hright i; simp [hv] at this : False).elim
        have hgetR : ∀ i, path.vert i = .inr (getR i) := fun i => by
          dsimp only [getR]; split <;> rename_i heq
          · exact heq
          · exact (by have := hright i; simp [heq] at this : False).elim
        let subQ : SimpleNuPath Q (m' + 1) :=
          { vert := getR, inj := fun i j h => path.inj (by rw [hgetR i, hgetR j, h])
            adj := fun i hi => by
              obtain ⟨hne, e, he, hu, hv⟩ := path.adj i hi
              rw [hgetR ⟨i, by omega⟩] at hne hu; rw [hgetR ⟨i + 1, hi⟩] at hne hv
              refine ⟨fun h => hne (congrArg Sum.inr h), ?_⟩
              rcases he with ⟨e₀, _, rfl⟩ | ⟨e₀, he₀, rfl⟩
              · exact (mem_image_mapLeft_inr_nu e₀ _ hu).elim
              · exact ⟨e₀, he₀, (mem_image_mapRight_inr e₀ _).mp hu, (mem_image_mapRight_inr e₀ _).mp hv⟩ }
        exact lt_of_lt_of_le (simplePath_len_lt_two_pow_nestNu Q subQ)
          (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  | .nu t P, m, path => by
    have hrestrict : ∀ (a len : ℕ) (_ : a + len ≤ m)
        (_ : ∀ (j : ℕ) (hj : j < len), path.vert ⟨a + j, by omega⟩ ≠ .inl ()), len < 2 ^ P.nestNu := by
      intro a len hlen hno0
      let getI : Fin len → P.NuPos := fun j => match hv : path.vert ⟨a + j.1, by omega⟩ with
        | .inr u => u | .inl () => (hno0 j.1 j.2 hv).elim
      have hgetI : ∀ j : Fin len, path.vert ⟨a + j.1, by omega⟩ = .inr (getI j) := fun j => by
        dsimp only [getI]; split <;> rename_i heq
        · exact heq
        · exact (hno0 j.1 j.2 heq).elim
      let sub : SimpleNuPath P len :=
        { vert := getI
          inj := fun j₁ j₂ h => Fin.ext (by
            have hEq : path.vert ⟨a + j₁.1, by omega⟩ = path.vert ⟨a + j₂.1, by omega⟩ := by
              rw [hgetI j₁, hgetI j₂, h]
            have := congrArg Fin.val (path.inj hEq); dsimp at this; omega)
          adj := fun j hj => by
            obtain ⟨hne, e, he, hu, hv⟩ := path.adj (a + j) (by omega)
            have hidx : (⟨a + j + 1, by omega⟩ : Fin m) = ⟨a + (j + 1), by omega⟩ := Fin.ext (Nat.add_assoc a j 1)
            rw [hgetI ⟨j, by omega⟩] at hne hu; rw [hidx, hgetI ⟨j + 1, hj⟩] at hne hv
            rcases he with ⟨e₀, he₀, rfl⟩
            exact ⟨fun h => hne (congrArg Sum.inr h), e₀, he₀,
              (mem_image_bindZero_inl_inr e₀ _).mp hu, (mem_image_bindZero_inl_inr e₀ _).mp hv⟩ }
      exact simplePath_len_lt_two_pow_nestNu P sub
    by_cases hhit : ∃ k : Fin m, path.vert k = .inl ()
    · obtain ⟨k, hk⟩ := hhit
      have hleft := hrestrict 0 k.1 (by omega) (fun j hj h0 => by
        have := congrArg Fin.val (path.inj (h0.trans hk.symm)); simp at this; omega)
      have hright := hrestrict (k.1 + 1) (m - (k.1 + 1)) (by omega) (fun j hj h0 => by
        have := congrArg Fin.val (path.inj (h0.trans hk.symm)); simp at this; omega)
      have hpow : 2 ^ (Proc.nu t P).nestNu = 2 ^ P.nestNu + 2 ^ P.nestNu := by
        simp [Proc.nestNu, Nat.pow_succ, Nat.mul_two]
      omega
    · push Not at hhit
      have hlt := hrestrict 0 m (by omega) (fun j hj => hhit ⟨0 + j, by omega⟩)
      have hpow : 2 ^ P.nestNu ≤ 2 ^ (Proc.nu t P).nestNu := Nat.pow_le_pow_right (by omega) (Nat.le_succ _)
      omega

/-- Any `Term` admitting a simple active restriction path of length `m ≥ 2 ^ k` (`m ≥ 2`) has
strictly greater depth than `k` (`k < P.depth`). -/
theorem depth_gt_of_simplePath {P : Term} {k m : ℕ}
    (hm2 : 2 ≤ m) (hmk : 2 ^ k ≤ m) (path : SimpleNuPath P m) : k < P.depth := by
  obtain ⟨Q, hcong, hQdepth⟩ := P.depth_achieved
  obtain ⟨e⟩ := hcong.activeGraphEquiv
  have hused : ∀ i : Fin m, P.usedNu (path.vert i) := by
    intro ⟨i, hi⟩
    by_cases hlt : i + 1 < m
    · exact (path.adj i hlt).usedNu_left
    · have hprev : (i - 1) + 1 < m := by omega
      have hadj := path.adj (i - 1) hprev
      have hEq : (⟨(i - 1) + 1, hprev⟩ : Fin m) = ⟨i, hi⟩ := Fin.ext (by dsimp only; omega)
      rw [hEq] at hadj
      exact hadj.usedNu_right
  let pathQ : SimpleNuPath Q m :=
    { vert := fun i => (e.equiv ⟨path.vert i, hused i⟩).1
      inj := fun i j h => path.inj (congrArg Subtype.val (e.equiv.injective (Subtype.ext h)))
      adj := fun i hi => (e.adj_iff ⟨path.vert ⟨i, by omega⟩, hused _⟩
        ⟨path.vert ⟨i + 1, hi⟩, hused _⟩).mp (path.adj i hi) }
  have hlt := simplePath_len_lt_two_pow_nestNu Q pathQ
  rw [hQdepth] at hlt
  by_contra hle; push Not at hle
  have hpow : 2 ^ P.depth ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hle
  omega

/-- Output-chain choice mentioning all de Bruijn variables `0, 1, ..., n - 1` free, using only
output prefixes so the surrounding process is deadlocked. -/
def allVarsOutChain : ℕ → Term
  | 0 => .nil
  | n + 1 => .choice (.prefix (.out (.var n) (.var n)) (allVarsOutChain n))

/-- Every variable `i < n` belongs to `(allVarsOutChain n).freeVars`. -/
theorem mem_freeVars_allVarsOutChain {n i : ℕ} (hi : i < n) :
    i ∈ (allVarsOutChain n).freeVars := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [allVarsOutChain, Proc.freeVars, Choice.freeVars, Prefix.freeVars, Name.freeVars,
      Finset.union_idempotent, Finset.mem_union, Finset.mem_singleton]
    by_cases h : i = k
    · exact Or.inl h
    · exact Or.inr (ih (by omega))

/-- Wrap a term in `n` nested plain restrictions `ν(). ... ν(). P`. -/
def wrapNu : ℕ → Term → Term
  | 0, P => P
  | n + 1, P => .nu () (wrapNu n P)

/-- `nestNu` of `wrapNu n P` equals `P.nestNu + n`. -/
@[simp] theorem nestNu_wrapNu (n : ℕ) (P : Term) : (wrapNu n P).nestNu = P.nestNu + n := by
  induction n with
  | zero => simp [wrapNu]
  | succ k ih => simp [wrapNu, Proc.nestNu, ih, Nat.add_assoc]

/-- Exact depth-`k` deadlocked plain `π`-term: `k` nested restrictions enclosing a deadlocked
output chain mentioning all `k` bound variables. -/
def exactDepthTerm (k : ℕ) : Term := wrapNu k (allVarsOutChain k)

/-- `exactDepthTerm k` has `onlyActiveOutputs = true`, hence no outgoing reductions. -/
theorem exactDepthTerm_onlyActiveOutputs (k : ℕ) :
    (exactDepthTerm k).onlyActiveOutputs = true := by
  have hwrap : ∀ n (P : Term), (wrapNu n P).onlyActiveOutputs = P.onlyActiveOutputs := fun n P => by
    induction n with | zero => rfl | succ _ ih => exact ih
  rw [exactDepthTerm, hwrap]; cases k <;> rfl

private theorem wrapNu_step_inner (m : ℕ) (Q : Term) :
    wrapNu (m + 1) Q = wrapNu m (.nu () Q) := by
  induction m generalizing Q with
  | zero => rfl
  | succ k ih => exact congrArg (Proc.nu ()) (ih Q)

private theorem wrapNu_activeEdge_all {n : ℕ} {P : Term} {e₀ : Finset (P.NuPos ⊕ ℕ)}
    (he₀ : e₀ ∈ P.activeEdges) (hports : ∀ i < n, Sum.inr i ∈ e₀) :
    ∃ e ∈ (wrapNu n P).activeEdges,
      n ≤ (Finset.univ.filter (fun u : (wrapNu n P).NuPos => Sum.inl u ∈ e)).card := by
  have hgen : ∀ (m r : ℕ) (Q : Term) (e : Finset (Q.NuPos ⊕ ℕ)),
      e ∈ Q.activeEdges →
      (∃ S : Finset Q.NuPos, S.card = r ∧ ∀ u ∈ S, Sum.inl u ∈ e) →
      (∀ i < m, Sum.inr i ∈ e) →
      ∃ e' ∈ (wrapNu m Q).activeEdges,
        r + m ≤ (Finset.univ.filter (fun u : (wrapNu m Q).NuPos => Sum.inl u ∈ e')).card := by
    intro m
    induction m with
    | zero =>
      intro r Q e he ⟨S, hScard, hS⟩ _
      dsimp only [wrapNu]
      refine ⟨e, he, ?_⟩
      rw [Nat.add_zero, ← hScard]
      have hsub : S ⊆ Finset.univ.filter (fun u : Q.NuPos => Sum.inl u ∈ e) := fun u hu =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ u, hS u hu⟩
      exact Finset.card_le_card hsub
    | succ m' ihm =>
      intro r Q e he ⟨S, hScard, hS⟩ hp
      let e1 := e.image bindZero
      let S1 : Finset (Unit ⊕ Q.NuPos) := insert (.inl ()) (S.image Sum.inr)
      have hnot : (Sum.inl () : Unit ⊕ Q.NuPos) ∉ S.image Sum.inr := by simp
      have hS1card : S1.card = r + 1 := by
        rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ Sum.inr_injective,
          hScard]
      have hS1 : ∀ u ∈ S1, Sum.inl u ∈ e1 := by
        intro u hu
        rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact (mem_image_bindZero_inl_unit e).mpr (hp 0 (Nat.succ_pos m'))
        · rcases Finset.mem_image.mp hu' with ⟨v, hv, rfl⟩
          exact (mem_image_bindZero_inl_inr e v).mpr (hS v hv)
      have hp1 : ∀ i < m', Sum.inr i ∈ e1 := fun i hi =>
        (mem_image_bindZero_inr e i).mpr (hp (i + 1) (by omega))
      obtain ⟨e', he', hcard⟩ :=
        ihm (r + 1) (.nu () Q) e1 ⟨e, he, rfl⟩ ⟨S1, hS1card, hS1⟩ hp1
      have hwrap := wrapNu_step_inner m' Q
      rw [hwrap]
      exact ⟨e', he', by omega⟩
  simpa using hgen n 0 P e₀ he₀ ⟨∅, rfl, fun _ h => False.elim (Finset.notMem_empty _ h)⟩ hports

/-- **Exact Depth Theorem (`depth_exactDepthTerm`):** `exactDepthTerm k` has exact
congruence-invariant depth `k`. -/
theorem depth_exactDepthTerm (k : ℕ) : (exactDepthTerm k).depth = k := by
  apply le_antisymm
  · have hle := Term.depth_le_nestNu (exactDepthTerm k)
    have hnest : (exactDepthTerm k).nestNu = k := by
      rw [exactDepthTerm, nestNu_wrapNu]; cases k <;> simp [allVarsOutChain, Proc.nestNu]
    omega
  · cases k with
    | zero => exact Nat.zero_le _
    | succ m =>
      obtain ⟨Q, hcong, hQdepth⟩ := (exactDepthTerm (m + 1)).depth_achieved
      obtain ⟨eEqv⟩ := hcong.activeGraphEquiv
      have hne : (allVarsOutChain (m + 1)).freeVars.Nonempty :=
        ⟨0, mem_freeVars_allVarsOutChain (Nat.succ_pos m)⟩
      have he₀ : (allVarsOutChain (m + 1)).freeVars.image Sum.inr ∈
          (allVarsOutChain (m + 1)).activeEdges := by
        simp only [allVarsOutChain, Proc.activeEdges]
        have hne' : (Choice.prefix (.out (.var m) (.var m)) (allVarsOutChain m)).freeVars.Nonempty :=
          hne
        simp only [hne', ↓reduceIte]
        rfl
      have hports : ∀ i < m + 1,
          (Sum.inr i : (allVarsOutChain (m + 1)).NuPos ⊕ ℕ) ∈
            (allVarsOutChain (m + 1)).freeVars.image Sum.inr :=
        fun i hi => Finset.mem_image.2 ⟨i, mem_freeVars_allVarsOutChain hi, rfl⟩
      obtain ⟨e, he, hcard⟩ := wrapNu_activeEdge_all he₀ hports
      obtain ⟨t, ht, hcardEq⟩ := eEqv.edge_nu_card_eq he
      have hbound := Q.edge_nu_card_le_nestNu ht
      rw [hQdepth] at hbound
      exact le_trans hcard (hcardEq.trans_le hbound)

/-- **Strict Depth-Boundedness Hierarchy (`strict_depth_hierarchy`):** for every `k : ℕ`,
`exactDepthTerm (k + 1)` is `(k + 1)`-depth-bounded but NOT `k`-depth-bounded. -/
theorem strict_depth_hierarchy (k : ℕ) :
    IsKDepthBounded (exactDepthTerm (k + 1)) (k + 1) ∧
    ¬ IsKDepthBounded (exactDepthTerm (k + 1)) k := by
  have hdepth := depth_exactDepthTerm (k + 1)
  constructor
  · have h := isKDepthBounded_of_deadlocked (P := exactDepthTerm (k + 1)) (fun Q =>
      not_reduces_of_onlyActiveOutputs (exactDepthTerm_onlyActiveOutputs (k + 1)))
    rwa [hdepth] at h
  · intro hk
    have := hk (exactDepthTerm (k + 1)) .refl
    omega

/-- Free channel constant `a = const 0` used by the chain-spawning process `chainGen`. -/
def chainChan : Name := .const 0

/-- Replicated chain-extender `!(a(0). ν(). (ā⟨0⟩.0 ∥ 1̄⟨0⟩.0))`: receives the tail channel `x`,
creates a fresh private channel `y`, advertises `y` on `a`, and leaves a permanent active link
`x̄⟨y⟩.0` connecting `x` and `y`. -/
def chainStepRepl : Term :=
  .repl (.prefix (.inp chainChan)
    (.nu ()
      (.par
        (.choice (.prefix (.out chainChan (.var 0)) .nil))
        (.choice (.prefix (.out (.var 1) (.var 0)) .nil)))))

/-- Explicit chain-spawning plain `π`-term `ν(). ā⟨0⟩.0 ∥ chainStepRepl`. -/
def chainGen : Term :=
  .par (.nu () (.choice (.prefix (.out chainChan (.var 0)) .nil))) chainStepRepl

/-- Pure link outputs `(n)̄⟨n-1⟩.0 ∥ ... ∥ 1̄⟨0⟩.0` under `n + 1` enclosing restrictions, where
index `0` is the newest tail node and index `n` is the oldest head node. -/
def chainLinks : ℕ → Term
  | 0 => .nil
  | n + 1 =>
      .par
        ((chainLinks n).lift 0)
        (.choice (.prefix (.out (.var 1) (.var 0)) .nil))

/-- The `n`-step reachable state of `chainGen`: `n + 1` nested restrictions enclosing `chainLinks n`
and the tail advertisement `ā⟨0⟩.0`, in parallel with `chainStepRepl`. -/
def chainState (n : ℕ) : Term :=
  .par
    (wrapNu (n + 1) (.par (chainLinks n) (.choice (.prefix (.out chainChan (.var 0)) .nil))))
    chainStepRepl

/-- Lifting `chainStepRepl` at any cutoff `c` leaves it unchanged (it is closed). -/
@[simp] theorem chainStepRepl_lift (c : ℕ) : chainStepRepl.lift c = chainStepRepl := by
  simp [chainStepRepl, Proc.lift, Proc.rename, Choice.rename, Prefix.rename, Prefix.binders,
    chainChan, liftName]

/-- One reduction step advances `chainState n` to `chainState (n + 1)`. -/
theorem chainState_step (n : ℕ) : Reduces (chainState n) (chainState (n + 1)) := by
  have hscopeL : ∀ (P Q : Term), Cong (.par (.nu () P) Q) (.nu () (.par P (Q.lift 0))) := fun P Q =>
    .trans (.par_comm _ _) (.trans (.scope () Q P) (.nu_cong () (.par_comm _ _)))
  have hpullIn : ∀ (k : ℕ) (B : Term),
      Cong (.par (wrapNu k B) chainStepRepl) (wrapNu k (.par B chainStepRepl)) := by
    intro k B
    induction k generalizing B with
    | zero => exact .refl _
    | succ m ih =>
      refine .trans (hscopeL (wrapNu m B) chainStepRepl) ?_
      rw [chainStepRepl_lift 0]
      exact .nu_cong () (ih B)
  have hwrap_red : ∀ (k : ℕ) {A B : Term}, Reduces A B → Reduces (wrapNu k A) (wrapNu k B) := by
    intro k A B h; induction k with | zero => exact h | succ _ ih => exact .nu () ih
  let tailOut : Term := .choice (.prefix (.out chainChan (.var 0)) .nil)
  let body : Term :=
    .nu ()
      (.par
        (.choice (.prefix (.out chainChan (.var 0)) .nil))
        (.choice (.prefix (.out (.var 1) (.var 0)) .nil)))
  let inpChoice : Choice Unit := .prefix (.inp chainChan) body
  have hsubst : body.subst (.var 0) = body := by
    simp [body, Proc.subst, Proc.rename, Choice.rename, Prefix.rename, chainChan, substName,
      liftName]
  have hcomm : Reduces (.par tailOut (.choice inpChoice)) (.par .nil body) := by
    simpa [hsubst] using
      (Reduces.comm (T := Unit) (Choice.Offers.prefix (.out chainChan (.var 0)) .nil)
        (Choice.Offers.prefix (.inp chainChan) body) (.refl .nil) (.refl body))
  have hinner_red : Reduces
      (.par (.par (chainLinks n) tailOut) chainStepRepl)
      (.par (.nu () (.par (chainLinks (n + 1)) tailOut)) chainStepRepl) := by
    have h1 : Cong (.par (.par (chainLinks n) tailOut) chainStepRepl)
        (.par (.par (.par tailOut (.choice inpChoice)) (chainLinks n)) chainStepRepl) := by
      refine .trans (.par_cong (.refl _) (.repl_unfold inpChoice)) ?_
      refine .trans (.symm (.par_assoc _ _ _)) ?_
      refine .par_cong ?_ (.refl _)
      refine .trans (.par_assoc _ _ _) ?_
      exact .par_comm _ _
    have h2 : Reduces
        (.par (.par (.par tailOut (.choice inpChoice)) (chainLinks n)) chainStepRepl)
        (.par (.par (.par .nil body) (chainLinks n)) chainStepRepl) :=
      .par _ (.par _ hcomm)
    have h3 : Cong (.par (.par (.par .nil body) (chainLinks n)) chainStepRepl)
        (.par (.nu () (.par (chainLinks (n + 1)) tailOut)) chainStepRepl) := by
      refine .par_cong ?_ (.refl _)
      have hnilbody : Cong (.par .nil body) body := .trans (.par_comm _ _) (.par_nil _)
      refine .trans (.par_cong hnilbody (.refl _)) ?_
      refine .trans (.par_comm _ _) ?_
      refine .trans (.scope () (chainLinks n) _) ?_
      refine .nu_cong () ?_
      refine .trans (.par_cong (.refl _) (.par_comm _ _)) ?_
      exact .symm (.par_assoc _ _ _)
    exact .cong h1 h2 h3
  have hfull := hwrap_red (n + 1) hinner_red
  refine .cong (hpullIn (n + 1) _) hfull ?_
  refine .trans (.symm (hpullIn (n + 1) _)) ?_
  rw [← wrapNu_step_inner (n + 1)]
  exact .refl _

/-- `chainGen` reaches `chainState (n + 1)` for every `n : ℕ`. -/
theorem chainGen_reaches_chainState_succ (n : ℕ) :
    ReflTransGen Reduces chainGen (chainState (n + 1)) := by
  induction n with
  | zero =>
    have h0 : Cong chainGen (chainState 0) :=
      .par_cong (.nu_cong () (.symm (.trans (.par_comm _ _) (.par_nil _)))) (.refl _)
    exact ReflTransGen.single (.cong h0 (chainState_step 0) (.refl _))
  | succ k ih => exact ih.tail (chainState_step (k + 1))

/-- Every consecutive pair `(i, i + 1)` with `i < n` appears as an active edge of `chainLinks n`. -/
theorem chainLinks_has_pair_edge (n : ℕ) :
    ∀ i < n, ({Sum.inr i, Sum.inr (i + 1)} : Finset ((chainLinks n).NuPos ⊕ ℕ)) ∈
      (chainLinks n).activeEdges := by
  induction n with
  | zero => intro _ hi; omega
  | succ m ih =>
    intro i hi
    cases i with
    | zero =>
      right
      have hne : (Choice.prefix (.out (.var 1) (.var 0)) (.nil : Term)).freeVars.Nonempty :=
        ⟨0, by simp [Choice.freeVars, Prefix.freeVars, Name.freeVars]⟩
      refine ⟨(Choice.prefix (.out (.var 1) (.var 0)) (.nil : Term)).freeVars.image Sum.inr,
        by simp [Proc.activeEdges, hne], ?_⟩
      ext x
      simp only [Choice.freeVars, Prefix.freeVars, Name.freeVars, Proc.freeVars, Finset.union_empty,
        Finset.mem_image, Finset.mem_union, Finset.mem_singleton]
      constructor
      · rintro ⟨_, ⟨j, rfl | rfl, rfl⟩, rfl⟩
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · exact Finset.mem_insert_self _ _
      · intro hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ⟨Sum.inr 0, ⟨0, Or.inr rfl, rfl⟩, rfl⟩
        · rcases Finset.mem_singleton.mp hx' with rfl
          exact ⟨Sum.inr 1, ⟨1, Or.inl rfl, rfl⟩, rfl⟩
    | succ r =>
      left
      have hr : r < m := by omega
      have hprev := ih r hr
      refine ⟨({Sum.inr (r + 1), Sum.inr (r + 2)} : Finset (((chainLinks m).lift 0).NuPos ⊕ ℕ)),
        ?_, ?_⟩
      · rw [Proc.lift, Proc.activeEdges_rename_lift]
        refine ⟨{Sum.inr r, Sum.inr (r + 1)}, hprev, ?_⟩
        ext x
        simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨y, rfl | rfl, rfl⟩ <;> simp
        · rintro (rfl | rfl)
          · exact ⟨Sum.inr r, Or.inl rfl, by simp⟩
          · exact ⟨Sum.inr (r + 1), Or.inr rfl, by simp⟩
      · ext x
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨y, hy, rfl⟩
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact Finset.mem_insert_self _ _
          · rcases Finset.mem_singleton.mp hy' with rfl
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        · intro hx
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact ⟨Sum.inr (r + 1), Finset.mem_insert_self _ _, rfl⟩
          · rcases Finset.mem_singleton.mp hx' with rfl
            exact ⟨Sum.inr (r + 2), Finset.mem_insert_of_mem (Finset.mem_singleton_self _), rfl⟩

/-- Position of the `i`-th innermost wrapped restriction inside `wrapNu k P` (`i = 0` is the
innermost restriction immediately enclosing `P`, `i = k - 1` is the outermost restriction). -/
def wrapNuVertPos : (k : ℕ) → (P : Term) → Fin k → (wrapNu k P).NuPos
  | 0, _, i => Fin.elim0 i
  | k + 1, P, ⟨i, hi⟩ =>
      if h : i = k then .inl ()
      else .inr (wrapNuVertPos k P ⟨i, by omega⟩)

/-- `wrapNuVertPos k P` is injective. -/
theorem wrapNuVertPos_injective (k : ℕ) (P : Term) :
    Function.Injective (wrapNuVertPos k P) := by
  induction k with
  | zero => intro i; exact Fin.elim0 i
  | succ m ih =>
    intro ⟨i, hi⟩ ⟨j, hj⟩ h
    simp only [wrapNuVertPos] at h
    by_cases h1 : i = m <;> by_cases h2 : j = m
    · exact Fin.ext (by dsimp only; omega)
    · simp only [h1, h2, ↓reduceDIte] at h; cases h
    · simp only [h1, h2, ↓reduceDIte] at h; cases h
    · simp only [h1, h2, ↓reduceDIte] at h
      have := ih (Sum.inr.inj h)
      exact Fin.ext (by have := congrArg Fin.val this; simp at this; exact this)

/-- Lifting an active edge through `d` nested `wrapNu` binders: outer ports `r < d` become the
internal vertices `wrapNuVertPos d Q ⟨r, hr⟩`, while outer ports `d + q` become outer port `q`. -/
theorem wrapNu_lift_edge (d : ℕ) (Q : Term) {s : Finset (Q.NuPos ⊕ ℕ)} (hs : s ∈ Q.activeEdges) :
    ∃ t ∈ (wrapNu d Q).activeEdges,
      (∀ (r : ℕ) (hr : r < d), Sum.inr r ∈ s → Sum.inl (wrapNuVertPos d Q ⟨r, hr⟩) ∈ t) ∧
      (∀ q : ℕ, Sum.inr (d + q) ∈ s → Sum.inr q ∈ t) := by
  induction d with
  | zero =>
    dsimp only [wrapNu]
    exact ⟨s, hs, fun _ hr => by omega, fun q hq => by rw [Nat.zero_add] at hq; exact hq⟩
  | succ m ih =>
    obtain ⟨t, ht, hnu, hout⟩ := ih
    refine ⟨t.image (@bindZero (wrapNu m Q).NuPos), ⟨t, ht, rfl⟩, fun r hr hrin => ?_, fun q hq => ?_⟩
    · dsimp only [wrapNuVertPos]
      by_cases hrm : r = m
      · subst hrm
        simp only [↓reduceDIte]
        exact (mem_image_bindZero_inl_unit t).mpr (hout 0 (by simpa using hrin))
      · simp only [hrm, ↓reduceDIte]
        exact (mem_image_bindZero_inl_inr t _).mpr (hnu r (by omega) hrin)
    · have hq' : Sum.inr (m + (q + 1)) ∈ s := by
        have : m + (q + 1) = m + 1 + q := by omega
        rwa [this]
      exact (mem_image_bindZero_inr t q).mpr (hout (q + 1) hq')

/-- Wrapping `n + 1` restrictions around a term containing outer pair edges `{i, i + 1}` for all
`i < n` produces a simple active restriction path of length `n + 1`. -/
def wrapNu_simplePath (n : ℕ) (B : Term)
    (hB : ∀ i < n, ({Sum.inr i, Sum.inr (i + 1)} : Finset (B.NuPos ⊕ ℕ)) ∈ B.activeEdges) :
    SimpleNuPath (wrapNu (n + 1) B) (n + 1) where
  vert := wrapNuVertPos (n + 1) B
  inj := wrapNuVertPos_injective (n + 1) B
  adj := fun i hi => by
    have hne : wrapNuVertPos (n + 1) B ⟨i, by omega⟩ ≠ wrapNuVertPos (n + 1) B ⟨i + 1, hi⟩ :=
      fun h => by
        have := congrArg Fin.val (wrapNuVertPos_injective (n + 1) B h)
        simp at this
    obtain ⟨t, ht, hnu, _⟩ := wrapNu_lift_edge (n + 1) B (hB i (by omega))
    exact ⟨hne, t, ht, hnu i (by omega) (by simp), hnu (i + 1) hi (by simp)⟩

/-- `chainState n` admits a simple active restriction path of length `n + 1`. -/
def chainState_simplePath (n : ℕ) : SimpleNuPath (chainState n) (n + 1) := by
  let B : Term := .par (chainLinks n) (.choice (.prefix (.out chainChan (.var 0)) .nil))
  have hB : ∀ i < n, ({Sum.inr i, Sum.inr (i + 1)} : Finset (B.NuPos ⊕ ℕ)) ∈ B.activeEdges := by
    intro i hi
    left
    refine ⟨{Sum.inr i, Sum.inr (i + 1)}, chainLinks_has_pair_edge n i hi, ?_⟩
    ext x
    simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨y, rfl | rfl, rfl⟩ <;> simp [mapLeft]
    · rintro (rfl | rfl)
      · exact ⟨Sum.inr i, Or.inl rfl, rfl⟩
      · exact ⟨Sum.inr (i + 1), Or.inr rfl, rfl⟩
  let p := wrapNu_simplePath n B hB
  exact
    { vert := fun i => Sum.inl (p.vert i)
      inj := fun i j h => p.inj (Sum.inl.inj h)
      adj := fun i hi => by
        obtain ⟨hne, e, he, hu, hv⟩ := p.adj i hi
        exact ⟨fun h => hne (Sum.inl.inj h), e.image mapLeft, Or.inl ⟨e, he, rfl⟩,
          (mem_image_mapLeft_inl e _).mpr hu, (mem_image_mapLeft_inl e _).mpr hv⟩ }

/-- **Constructive Unbounded-Depth Separation (`not_depthBounded_chainGen`):**
The explicit guarded `π`-term `chainGen` is NOT depth-bounded (`DepthBounded ⊊ AllTerms`), since
for every `k : ℕ`, `chainGen` reaches `chainState (2 ^ k + 1)` which has depth strictly greater
than `k`. -/
theorem not_depthBounded_chainGen : ¬ DepthBounded chainGen := by
  rintro ⟨k, hk⟩
  let n := 2 ^ k + 1
  have hreach : ReflTransGen Reduces chainGen (chainState n) :=
    chainGen_reaches_chainState_succ (2 ^ k)
  have hle : (chainState n).depth ≤ k := hk (chainState n) hreach
  have hgt : k < (chainState n).depth :=
    depth_gt_of_simplePath (m := n + 1) (by have := Nat.two_pow_pos k; omega) (by omega)
      (chainState_simplePath n)
  omega

/-! ## Section 5: Meyer (2008) Depth-`k` Nested-Multiset Forests & WSTS Theorem -/

/-- Permutation-invariant multiset embedding on lists relative to an element preorder `R`:
`MultisetEmb R xs ys` holds when there exists an injection `f : Fin xs.length → Fin ys.length`
such that `R (xs.get i) (ys.get (f i))` for every `i`. -/
def MultisetEmb {α : Type} (R : α → α → Prop) (xs ys : List α) : Prop :=
  ∃ f : Fin xs.length → Fin ys.length,
    Function.Injective f ∧ ∀ i : Fin xs.length, R (xs.get i) (ys.get (f i))

/-- `MultisetEmb R` is reflexive whenever `R` is reflexive. -/
theorem multisetEmb_refl {α : Type} {R : α → α → Prop} (hrefl : ∀ a, R a a) (xs : List α) :
    MultisetEmb R xs xs :=
  ⟨id, Function.injective_id, fun i => hrefl (xs.get i)⟩

/-- `MultisetEmb R` is transitive whenever `R` is transitive. -/
theorem multisetEmb_trans {α : Type} {R : α → α → Prop}
    (htrans : ∀ {a b c}, R a b → R b c → R a c) {xs ys zs : List α}
    (h₁ : MultisetEmb R xs ys) (h₂ : MultisetEmb R ys zs) : MultisetEmb R xs zs := by
  obtain ⟨f, hfinj, hf⟩ := h₁
  obtain ⟨g, hginj, hg⟩ := h₂
  exact ⟨g ∘ f, hginj.comp hfinj, fun i => htrans (hf i) (hg (f i))⟩

/-- Higman's order-preserving `ListEmb R` implies permutation-invariant `MultisetEmb R`. -/
theorem listEmb_to_multisetEmb {α : Type} {R : α → α → Prop} {xs ys : List α}
    (h : ListEmb R xs ys) : MultisetEmb R xs ys := by
  induction h with
  | nil => exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | skip b _ ih =>
    obtain ⟨f, hfinj, hf⟩ := ih
    exact ⟨Fin.succ ∘ f, (Fin.succ_injective _).comp hfinj, fun i => hf i⟩
  | cons hab _ ih =>
    obtain ⟨f, hfinj, hf⟩ := ih
    refine ⟨fun i => Fin.cases 0 (fun j => (f j).succ) i, ?_, ?_⟩
    · intro i₁ i₂ hEq
      cases i₁ using Fin.cases with
      | zero =>
        cases i₂ using Fin.cases with
        | zero => rfl
        | succ _ => exact False.elim (Fin.succ_ne_zero _ hEq.symm)
      | succ j₁ =>
        cases i₂ using Fin.cases with
        | zero => exact False.elim (Fin.succ_ne_zero _ hEq)
        | succ j₂ => exact congrArg Fin.succ (hfinj (Fin.succ_injective _ hEq))
    · intro i
      cases i using Fin.cases with
      | zero => exact hab
      | succ j => exact hf j

/-- `MultisetEmb R` is a well-quasi-order whenever `R` is a reflexive, transitive WQO
(derived from Higman's lemma `PNP.Dershowitz82KruskalAndSimplCore.higman_lemma`). -/
theorem multisetEmb_isWQO {α : Type} {R : α → α → Prop}
    (hrefl : ∀ a, R a a) (htrans : ∀ {a b c}, R a b → R b c → R a c) (hR : IsWQO R) :
    IsWQO (MultisetEmb R) :=
  isWQO_mono (fun _ _ => listEmb_to_multisetEmb) (higman_lemma hrefl htrans hR)

/-- Appending additional parallel elements preserves `MultisetEmb R`. -/
theorem multisetEmb_append_right {α : Type} {R : α → α → Prop}
    {xs ys zs : List α} (h : MultisetEmb R xs ys) :
    MultisetEmb R xs (ys ++ zs) := by
  obtain ⟨f, hfinj, hf⟩ := h
  refine ⟨fun i => ⟨(f i).1, by simp only [List.length_append]; omega⟩, ?_, ?_⟩
  · intro i j hEq
    have hv : (f i).1 = (f j).1 :=
      congrArg (Fin.val : Fin (ys ++ zs).length → ℕ) hEq
    exact hfinj (Fin.ext hv)
  · intro i
    have hget : (ys ++ zs).get ⟨(f i).1, by simp only [List.length_append]; omega⟩ = ys.get (f i) := by
      simp [List.getElem_append_left (f i).2]
    simpa [hget] using hf i

/-- Prepending a list preserves `MultisetEmb R` on both sides when heads match. -/
theorem multisetEmb_append_congr {α : Type} {R : α → α → Prop}
    {xs₁ xs₂ ys₁ ys₂ : List α} (h₁ : MultisetEmb R xs₁ ys₁) (h₂ : MultisetEmb R xs₂ ys₂) :
    MultisetEmb R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  obtain ⟨f, hfinj, hf⟩ := h₁
  obtain ⟨g, hginj, hg⟩ := h₂
  let h : Fin (xs₁ ++ xs₂).length → Fin (ys₁ ++ ys₂).length := fun i =>
    if hlt : i.1 < xs₁.length then
      ⟨(f ⟨i.1, hlt⟩).1, by simp only [List.length_append]; omega⟩
    else
      ⟨ys₁.length + (g ⟨i.1 - xs₁.length, by
        have := i.2; simp only [List.length_append] at this; omega⟩).1,
        by simp only [List.length_append]; omega⟩
  refine ⟨h, ?_, ?_⟩
  · intro i j hEq
    have hval := congrArg Fin.val hEq
    by_cases hi : i.1 < xs₁.length <;> by_cases hj : j.1 < xs₁.length
    · simp only [h, hi, hj, ↓reduceDIte] at hval
      have hfin := hfinj (Fin.ext hval)
      have hv : (⟨i.1, hi⟩ : Fin xs₁.length).1 = (⟨j.1, hj⟩ : Fin xs₁.length).1 :=
        congrArg Fin.val hfin
      exact Fin.ext hv
    · simp only [h, hi, hj, ↓reduceDIte] at hval
      have := (f ⟨i.1, hi⟩).2
      omega
    · simp only [h, hi, hj, ↓reduceDIte] at hval
      have := (f ⟨j.1, hj⟩).2
      omega
    · simp only [h, hi, hj, ↓reduceDIte] at hval
      have hsub : (g ⟨i.1 - xs₁.length, by
            have := i.2; simp only [List.length_append] at this; omega⟩).1 =
          (g ⟨j.1 - xs₁.length, by
            have := j.2; simp only [List.length_append] at this; omega⟩).1 := by omega
      have hgin := hginj (Fin.ext hsub)
      have hv : i.1 - xs₁.length = j.1 - xs₁.length := congrArg Fin.val hgin
      exact Fin.ext (by omega)
  · intro i
    by_cases hi : i.1 < xs₁.length
    · simp only [h, hi, ↓reduceDIte]
      have h1 : (xs₁ ++ xs₂).get i = xs₁.get ⟨i.1, hi⟩ := by
        simp [List.getElem_append_left hi]
      have h2 : (ys₁ ++ ys₂).get ⟨(f ⟨i.1, hi⟩).1, by simp only [List.length_append]; omega⟩ =
          ys₁.get (f ⟨i.1, hi⟩) := by
        simp [List.getElem_append_left (f ⟨i.1, hi⟩).2]
      rw [h1, h2]; exact hf ⟨i.1, hi⟩
    · simp only [h, hi, ↓reduceDIte]
      have h1 : (xs₁ ++ xs₂).get i = xs₂.get ⟨i.1 - xs₁.length, by
          have := i.2; simp only [List.length_append] at this; omega⟩ := by
        have hge : xs₁.length ≤ i.1 := by omega
        simp [List.getElem_append_right hge]
      have h2 : (ys₁ ++ ys₂).get ⟨ys₁.length + (g ⟨i.1 - xs₁.length, by
          have := i.2; simp only [List.length_append] at this; omega⟩).1,
          by simp only [List.length_append]; omega⟩ =
          ys₂.get (g ⟨i.1 - xs₁.length, by
            have := i.2; simp only [List.length_append] at this; omega⟩) := by
        simp [List.getElem_append_right (Nat.le_add_right ys₁.length _)]
      rw [h1, h2]; exact hg _

/-- **Meyer (2008) Depth-`k` Nested-Multiset Restriction Forests (`NestedForest Alph k`):**
A depth-`0` forest is a parallel multiset (`List Alph`) of sequential components; a depth-`(k + 1)`
forest pairs top-level sequential components (`List Alph`) with a parallel multiset of child
`ν`-scopes of depth at most `k`. -/
@[reducible] def NestedForest (Alph : Type) : ℕ → Type
  | 0 => List Alph
  | k + 1 => List Alph × List (NestedForest Alph k)

/-- Decidable structural equality on `NestedForest Alph k`. -/
instance instDecidableEqNestedForest {Alph : Type} [DecidableEq Alph] :
    (k : ℕ) → DecidableEq (NestedForest Alph k)
  | 0 => inferInstanceAs (DecidableEq (List Alph))
  | k + 1 =>
    haveI : DecidableEq (NestedForest Alph k) := instDecidableEqNestedForest k
    inferInstanceAs (DecidableEq (List Alph × List (NestedForest Alph k)))

/-- **Meyer (2008) Nested-Multiset Embedding Preorder (`NestedEmb`):**
At depth `0`, sub-multiset inclusion `MultisetEmb Eq`; at depth `k + 1`, componentwise
sub-multiset inclusion on top-level leaves and recursive multiset embedding of child `ν`-scopes. -/
def NestedEmb {Alph : Type} : {k : ℕ} → NestedForest Alph k → NestedForest Alph k → Prop
  | 0, xs, ys => MultisetEmb Eq xs ys
  | _ + 1, (s₁, c₁), (s₂, c₂) => MultisetEmb Eq s₁ s₂ ∧ MultisetEmb NestedEmb c₁ c₂

/-- `NestedEmb` is reflexive for every depth `k`. -/
theorem nestedEmb_refl {Alph : Type} : {k : ℕ} → (F : NestedForest Alph k) → NestedEmb F F
  | 0, xs => multisetEmb_refl (fun _ => rfl) xs
  | k + 1, (s, c) =>
      ⟨multisetEmb_refl (fun _ => rfl) s, multisetEmb_refl (fun x => nestedEmb_refl (k := k) x) c⟩

/-- `NestedEmb` is transitive for every depth `k`. -/
theorem nestedEmb_trans {Alph : Type} :
    {k : ℕ} → {F₁ F₂ F₃ : NestedForest Alph k} →
    NestedEmb F₁ F₂ → NestedEmb F₂ F₃ → NestedEmb F₁ F₃
  | 0, _, _, _, h₁, h₂ => multisetEmb_trans (fun a b => a.trans b) h₁ h₂
  | k + 1, (_, _), (_, _), (_, _), ⟨hs₁, hc₁⟩, ⟨hs₂, hc₂⟩ =>
      ⟨multisetEmb_trans (fun a b => a.trans b) hs₁ hs₂,
       multisetEmb_trans (R := @NestedEmb Alph k)
         (fun a b => nestedEmb_trans (k := k) a b) hc₁ hc₂⟩

/-- `Preorder` instance on `NestedForest Alph k` given by `NestedEmb`. -/
instance instPreorderNestedForest (Alph : Type) (k : ℕ) : Preorder (NestedForest Alph k) where
  le := NestedEmb
  le_refl := nestedEmb_refl
  le_trans _ _ _ := nestedEmb_trans

/-- **Meyer (2008) Nested-Multiset WQO Theorem (`nestedEmb_isWQO`):**
For every finite sequential template alphabet `Alph` and every depth ceiling `k : ℕ`, the
nested-multiset restriction embedding `NestedEmb` on `NestedForest Alph k` is a well-quasi-order. -/
theorem nestedEmb_isWQO (Alph : Type) [Finite Alph] :
    (k : ℕ) → IsWQO (@NestedEmb Alph k)
  | 0 => multisetEmb_isWQO (fun _ => rfl) (fun a b => a.trans b) (isWQO_eq_of_finite Alph)
  | k + 1 =>
      isWQO_prod
        (multisetEmb_refl (fun _ => rfl))
        (fun h₁ h₂ => multisetEmb_trans (fun a b => a.trans b) h₁ h₂)
        (multisetEmb_isWQO (fun _ => rfl) (fun a b => a.trans b) (isWQO_eq_of_finite Alph))
        (multisetEmb_isWQO
          (fun x => nestedEmb_refl (k := k) x)
          (fun h₁ h₂ => nestedEmb_trans (k := k) h₁ h₂)
          (nestedEmb_isWQO Alph k))

/-- Parallel composition (multiset union) of two depth-`k` nested restriction forests. -/
def nestedPar {Alph : Type} : {k : ℕ} → NestedForest Alph k → NestedForest Alph k →
    NestedForest Alph k
  | 0, xs, ys => (xs : List Alph) ++ (ys : List Alph)
  | _ + 1, (s₁, c₁), (s₂, c₂) => (s₁ ++ s₂, c₁ ++ c₂)

/-- `nestedPar` is monotone with respect to `NestedEmb` in both arguments. -/
theorem nestedPar_mono {Alph : Type} :
    {k : ℕ} → {F₁ F₂ G₁ G₂ : NestedForest Alph k} →
    NestedEmb F₁ F₂ → NestedEmb G₁ G₂ → NestedEmb (nestedPar F₁ G₁) (nestedPar F₂ G₂)
  | 0, _, _, _, _, hF, hG => multisetEmb_append_congr hF hG
  | _ + 1, (_, _), (_, _), (_, _), (_, _), ⟨hsF, hcF⟩, ⟨hsG, hcG⟩ =>
      ⟨multisetEmb_append_congr hsF hsG, multisetEmb_append_congr hcF hcG⟩

/-- A single rewriting rule of a depth-`k` `π`-calculus forest transition system: consumes a
matched left-hand-side sub-forest `lhs` (e.g., communicating prefix pair, parent-child channel
handshake, or replication redex) and produces a right-hand-side sub-forest `rhs` in parallel with
the remaining context. -/
structure DepthKRule (Alph : Type) (k : ℕ) where
  -- Required minimal redex sub-forest consumed by the rule.
  lhs : NestedForest Alph k
  -- Replacement sub-forest spawned by the rule.
  rhs : NestedForest Alph k

/-- A finite-rule depth-`k` `π`-forest transition system (Meyer 2008). -/
structure DepthKPiSystem (Alph : Type) (k : ℕ) where
  -- Finite list of local/scope-extrusion/communication rewrite rules at depth `≤ k`.
  rules : List (DepthKRule Alph k)

/-- Context-closed one-step transition relation of a `DepthKPiSystem`: `F → F'` iff there exist a
rule `r ∈ sys.rules` and a context `ctx` with `NestedEmb (nestedPar r.lhs ctx) F` and
`F' = nestedPar r.rhs ctx`. -/
def DepthKPiSystem.Step {Alph : Type} {k : ℕ} (sys : DepthKPiSystem Alph k)
    (F F' : NestedForest Alph k) : Prop :=
  ∃ r ∈ sys.rules, ∃ ctx : NestedForest Alph k,
    NestedEmb (nestedPar r.lhs ctx) F ∧ F' = nestedPar r.rhs ctx

/-- **Strong Upward Compatibility (`DepthKPiSystem.stronglyCompatible`):**
Every depth-`k` `π`-forest transition system is strongly upward compatible with `NestedEmb`. -/
theorem DepthKPiSystem.stronglyCompatible {Alph : Type} {k : ℕ} (sys : DepthKPiSystem Alph k) :
    WSTS.StronglyCompatible sys.Step := by
  rintro F₁ F₂ F₁' hle ⟨r, hr, ctx, hctx, rfl⟩
  exact ⟨nestedPar r.rhs ctx, ⟨r, hr, ctx, nestedEmb_trans hctx hle, rfl⟩, nestedEmb_refl _⟩

/-- **Meyer (2008) WSTS Instantiation (`DepthKPiSystem.toWSTS`):**
Every finite-alphabet depth-`k` `π`-forest transition system forms a live
`PNP.WSTSBackwardCoverability.WSTS` over `(NestedForest Alph k, NestedEmb)`. -/
def DepthKPiSystem.toWSTS {Alph : Type} [Finite Alph] {k : ℕ} (sys : DepthKPiSystem Alph k) :
    WSTS (NestedForest Alph k) where
  step := sys.Step
  wqo := nestedEmb_isWQO Alph k
  compat := fun hle hs => WSTS.StronglyCompatible.compat sys.stronglyCompatible hle hs

/-- Coverability in any depth-`k` `π`-forest system coincides with membership in the upward-closed
`Pred*` set via `PNP.WSTSBackwardCoverability.WSTS.canCover_iff_mem_predStar`. -/
theorem DepthKPiSystem.canCover_iff_mem_predStar {Alph : Type} [Finite Alph] {k : ℕ}
    (sys : DepthKPiSystem Alph k) (s t : NestedForest Alph k) :
    WSTS.CanCover sys.Step s t ↔
      s ∈ PNP.WSTSBackwardCoverability.PredStar sys.Step
        (PNP.WSTSBackwardCoverability.upwardClosure {t}) :=
  WSTS.canCover_iff_mem_predStar sys.Step s t


/-! ### Renaming Composition, Congruence Preservation, & Scope Unlifting -/

mutual
/-- Pointwise renaming commutation: if `g (k₂ + j) (f (k₁ + j) x) = h (k₃ + j) x` for all `j, x`,
then `Proc.rename g k₂ (Proc.rename f k₁ P) = Proc.rename h k₃ P`. -/
theorem Proc.rename_comp_eq {T : Type u} (f g h : ℕ → Name → Name) (k₁ k₂ k₃ : ℕ)
    (hpt : ∀ j x, g (k₂ + j) (f (k₁ + j) x) = h (k₃ + j) x) : (P : Proc T) →
    Proc.rename g k₂ (Proc.rename f k₁ P) = Proc.rename h k₃ P
  | .nil => rfl
  | .nu t P => by
    simp only [Proc.rename]
    refine congrArg (Proc.nu t) (Proc.rename_comp_eq f g h (k₁ + 1) (k₂ + 1) (k₃ + 1) ?_ P)
    intro j x
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hpt (j + 1) x
  | .par P Q => by
    simp only [Proc.rename]
    rw [Proc.rename_comp_eq f g h k₁ k₂ k₃ hpt P, Proc.rename_comp_eq f g h k₁ k₂ k₃ hpt Q]
  | .choice M => congrArg Proc.choice (Choice.rename_comp_eq f g h k₁ k₂ k₃ hpt M)
  | .repl M => congrArg Proc.repl (Choice.rename_comp_eq f g h k₁ k₂ k₃ hpt M)

/-- Companion pointwise renaming composition on choices. -/
theorem Choice.rename_comp_eq {T : Type u} (f g h : ℕ → Name → Name) (k₁ k₂ k₃ : ℕ)
    (hpt : ∀ j x, g (k₂ + j) (f (k₁ + j) x) = h (k₃ + j) x) : (M : Choice T) →
    Choice.rename g k₂ (Choice.rename f k₁ M) = Choice.rename h k₃ M
  | .nil => rfl
  | .prefix π P => by
    cases π with
    | inp a =>
      simp only [Choice.rename, Prefix.rename, Prefix.binders]
      have ha : g k₂ (f k₁ a) = h k₃ a := by simpa using hpt 0 a
      rw [ha, Proc.rename_comp_eq f g h (k₁ + 1) (k₂ + 1) (k₃ + 1)
        (fun j x => by simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hpt (j + 1) x) P]
    | out a b =>
      simp only [Choice.rename, Prefix.rename, Prefix.binders, Nat.add_zero]
      have ha : g k₂ (f k₁ a) = h k₃ a := by simpa using hpt 0 a
      have hb : g k₂ (f k₁ b) = h k₃ b := by simpa using hpt 0 b
      rw [ha, hb, Proc.rename_comp_eq f g h k₁ k₂ k₃ hpt P]
    | tau =>
      simp only [Choice.rename, Prefix.rename, Prefix.binders, Nat.add_zero]
      rw [Proc.rename_comp_eq f g h k₁ k₂ k₃ hpt P]
  | .sum M N => by
    simp only [Choice.rename]
    rw [Choice.rename_comp_eq f g h k₁ k₂ k₃ hpt M, Choice.rename_comp_eq f g h k₁ k₂ k₃ hpt N]
end

mutual
/-- Identity renaming is the identity on processes. -/
theorem Proc.rename_id {T : Type u} (k : ℕ) : (P : Proc T) → Proc.rename (fun _ x => x) k P = P
  | .nil => rfl
  | .nu t P => congrArg (Proc.nu t) (Proc.rename_id (k + 1) P)
  | .par P Q => by simp only [Proc.rename, Proc.rename_id k P, Proc.rename_id k Q]
  | .choice M => congrArg Proc.choice (Choice.rename_id k M)
  | .repl M => congrArg Proc.repl (Choice.rename_id k M)

/-- Identity renaming is the identity on choices. -/
theorem Choice.rename_id {T : Type u} (k : ℕ) : (M : Choice T) → Choice.rename (fun _ x => x) k M = M
  | .nil => rfl
  | .prefix π P => by
    cases π <;> simp [Choice.rename, Prefix.rename, Prefix.binders, Proc.rename_id]
  | .sum M N => by simp only [Choice.rename, Choice.rename_id k M, Choice.rename_id k N]
end

mutual
/-- Two renamings agreeing at every binder depth `j` on all constants, all bound variables `< j`,
and all shifted free variables `j + i` (`i ∈ P.freeVars`) produce identical processes. -/
theorem Proc.rename_eq_of_eq_on_freeVars {T : Type u} (f g : ℕ → Name → Name) (k : ℕ) :
    (P : Proc T) →
    (∀ j x, (∀ r, x = .var r → r < j ∨ (j ≤ r ∧ r - j ∈ P.freeVars)) →
      f (k + j) x = g (k + j) x) →
    Proc.rename f k P = Proc.rename g k P
  | .nil, _ => rfl
  | .nu t P, h => by
    simp only [Proc.rename]
    refine congrArg (Proc.nu t) (Proc.rename_eq_of_eq_on_freeVars f g (k + 1) P ?_)
    intro j x hx
    have h' := h (j + 1) x (fun r hr => by
      rcases hx r hr with hlt | ⟨hle, hmem⟩
      · exact Or.inl (by omega)
      · cases hsub : r - j with
        | zero => exact Or.inl (by omega)
        | succ d =>
          right
          refine ⟨by omega, ?_⟩
          have hd : r - (j + 1) = d := by omega
          rw [hd]
          exact mem_shiftDown.mpr (by rw [← hsub]; exact hmem))
    simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h'
  | .par P Q, h => by
    simp only [Proc.rename]
    rw [Proc.rename_eq_of_eq_on_freeVars f g k P (fun j x hx => h j x (fun r hr =>
        (hx r hr).imp id (fun ⟨hle, hm⟩ => ⟨hle, Finset.mem_union_left _ hm⟩))),
      Proc.rename_eq_of_eq_on_freeVars f g k Q (fun j x hx => h j x (fun r hr =>
        (hx r hr).imp id (fun ⟨hle, hm⟩ => ⟨hle, Finset.mem_union_right _ hm⟩)))]
  | .choice M, h => congrArg Proc.choice (Choice.rename_eq_of_eq_on_freeVars f g k M h)
  | .repl M, h => congrArg Proc.repl (Choice.rename_eq_of_eq_on_freeVars f g k M h)

/-- Companion pointwise renaming extensionality on choices. -/
theorem Choice.rename_eq_of_eq_on_freeVars {T : Type u} (f g : ℕ → Name → Name) (k : ℕ) :
    (M : Choice T) →
    (∀ j x, (∀ r, x = .var r → r < j ∨ (j ≤ r ∧ r - j ∈ M.freeVars)) →
      f (k + j) x = g (k + j) x) →
    Choice.rename f k M = Choice.rename g k M
  | .nil, _ => rfl
  | .prefix π P, h => by
    cases π with
    | inp a =>
      simp only [Choice.rename, Prefix.rename, Prefix.binders]
      have ha : f k a = g k a := by
        simpa using h 0 a (fun r hr => Or.inr ⟨Nat.zero_le r, by
          subst hr; simp [Choice.freeVars, Prefix.freeVars, Name.freeVars]⟩)
      rw [ha]
      refine congrArg (Choice.prefix (.inp (g k a)))
        (Proc.rename_eq_of_eq_on_freeVars f g (k + 1) P ?_)
      intro j x hx
      have h' := h (j + 1) x (fun r hr => by
        rcases hx r hr with hlt | ⟨hle, hmem⟩
        · exact Or.inl (by omega)
        · cases hsub : r - j with
          | zero => exact Or.inl (by omega)
          | succ d =>
            right
            refine ⟨by omega, Finset.mem_union_right _ ?_⟩
            have hd : r - (j + 1) = d := by omega
            rw [hd]
            exact mem_shiftDown.mpr (by rw [← hsub]; exact hmem))
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h'
    | out a b =>
      simp only [Choice.rename, Prefix.rename, Prefix.binders, Nat.add_zero]
      have ha : f k a = g k a := by
        simpa using h 0 a (fun r hr => Or.inr ⟨Nat.zero_le r, by
          subst hr; simp [Choice.freeVars, Prefix.freeVars, Name.freeVars]⟩)
      have hb : f k b = g k b := by
        simpa using h 0 b (fun r hr => Or.inr ⟨Nat.zero_le r, by
          subst hr; simp [Choice.freeVars, Prefix.freeVars, Name.freeVars]⟩)
      rw [ha, hb]
      refine congrArg (Choice.prefix (.out (g k a) (g k b)))
        (Proc.rename_eq_of_eq_on_freeVars f g k P ?_)
      intro j x hx
      exact h j x (fun r hr =>
        (hx r hr).imp id (fun ⟨hle, hm⟩ => ⟨hle, Finset.mem_union_right _ hm⟩))
    | tau =>
      simp only [Choice.rename, Prefix.rename, Prefix.binders, Nat.add_zero]
      refine congrArg (Choice.prefix .tau) (Proc.rename_eq_of_eq_on_freeVars f g k P ?_)
      intro j x hx
      exact h j x (fun r hr =>
        (hx r hr).imp id (fun ⟨hle, hm⟩ => ⟨hle, Finset.mem_union_right _ hm⟩))
  | .sum M N, h => by
    simp only [Choice.rename]
    rw [Choice.rename_eq_of_eq_on_freeVars f g k M (fun j x hx => h j x (fun r hr =>
        (hx r hr).imp id (fun ⟨hle, hm⟩ => ⟨hle, Finset.mem_union_left _ hm⟩))),
      Choice.rename_eq_of_eq_on_freeVars f g k N (fun j x hx => h j x (fun r hr =>
        (hx r hr).imp id (fun ⟨hle, hm⟩ => ⟨hle, Finset.mem_union_right _ hm⟩)))]
end

mutual
/-- General renaming congruence lemma: any renaming family `f` commuting with `swapNameAt` at
depth `+2` and with `liftName` at depth `+1` preserves `Cong` and `ChoiceCong`. -/
theorem Cong.rename_of_comm {T : Type u} (f : ℕ → Name → Name)
    (hswap : ∀ k j x, f (k + 2 + j) (swapNameAt j x) = swapNameAt j (f (k + 2 + j) x))
    (hlift : ∀ k j x, f (k + 1 + j) (liftName j x) = liftName j (f (k + j) x)) :
    {P Q : Proc T} → Cong P Q → (k : ℕ) → Cong (Proc.rename f k P) (Proc.rename f k Q)
  | _, _, .refl _, _ => .refl _
  | _, _, .symm h, k => (Cong.rename_of_comm f hswap hlift h k).symm
  | _, _, .trans h₁ h₂, k =>
    (Cong.rename_of_comm f hswap hlift h₁ k).trans (Cong.rename_of_comm f hswap hlift h₂ k)
  | _, _, .par_comm _ _, _ => .par_comm _ _
  | _, _, .par_assoc _ _ _, _ => .par_assoc _ _ _
  | _, _, .par_nil _, _ => .par_nil _
  | _, _, .choice_nil, _ => .choice_nil
  | _, _, .nu_nil _, _ => .nu_nil _
  | _, _, .nu_swap s t P, k => by
    have heq : Proc.rename f (k + 2) P.swap = (Proc.rename f (k + 2) P).swap := by
      unfold Proc.swap
      have h1 := Proc.rename_comp_eq (fun j => swapNameAt j) f
        (fun j x => f (k + 2 + j) (swapNameAt j x)) 0 (k + 2) 0
        (fun j x => by simp) P
      have h2 := Proc.rename_comp_eq f (fun j => swapNameAt j)
        (fun j x => f (k + 2 + j) (swapNameAt j x)) (k + 2) 0 0
        (fun j x => by simp [hswap k j x]) P
      exact h1.trans h2.symm
    simp only [Proc.rename]
    rw [heq]
    exact .nu_swap s t _
  | _, _, .repl_unfold _, _ => .repl_unfold _
  | _, _, .scope t P Q, k => by
    have heq : Proc.rename f (k + 1) (P.lift 0) = (Proc.rename f k P).lift 0 := by
      unfold Proc.lift
      have h1 := Proc.rename_comp_eq (fun j => liftName (0 + j)) f
        (fun j x => f (k + 1 + j) (liftName j x)) 0 (k + 1) 0
        (fun j x => by simp) P
      have h2 := Proc.rename_comp_eq f (fun j => liftName (0 + j))
        (fun j x => f (k + 1 + j) (liftName j x)) k 0 0
        (fun j x => by simp [hlift k j x]) P
      exact h1.trans h2.symm
    simp only [Proc.rename]
    rw [heq]
    exact .scope t _ _
  | _, _, .nu_cong t h, k => .nu_cong t (Cong.rename_of_comm f hswap hlift h (k + 1))
  | _, _, .par_cong h₁ h₂, k =>
    .par_cong (Cong.rename_of_comm f hswap hlift h₁ k) (Cong.rename_of_comm f hswap hlift h₂ k)
  | _, _, .choice_cong hM, k => .choice_cong (ChoiceCong.rename_of_comm f hswap hlift hM k)
  | _, _, .repl_cong hM, k => .repl_cong (ChoiceCong.rename_of_comm f hswap hlift hM k)

/-- Companion renaming congruence lemma on choices. -/
theorem ChoiceCong.rename_of_comm {T : Type u} (f : ℕ → Name → Name)
    (hswap : ∀ k j x, f (k + 2 + j) (swapNameAt j x) = swapNameAt j (f (k + 2 + j) x))
    (hlift : ∀ k j x, f (k + 1 + j) (liftName j x) = liftName j (f (k + j) x)) :
    {M N : Choice T} → ChoiceCong M N → (k : ℕ) →
    ChoiceCong (Choice.rename f k M) (Choice.rename f k N)
  | _, _, .refl _, _ => .refl _
  | _, _, .symm h, k => (ChoiceCong.rename_of_comm f hswap hlift h k).symm
  | _, _, .trans h₁ h₂, k =>
    (ChoiceCong.rename_of_comm f hswap hlift h₁ k).trans
      (ChoiceCong.rename_of_comm f hswap hlift h₂ k)
  | _, _, .sum_comm _ _, _ => .sum_comm _ _
  | _, _, .sum_assoc _ _ _, _ => .sum_assoc _ _ _
  | _, _, .sum_nil _, _ => .sum_nil _
  | _, _, .sum_cong h₁ h₂, k =>
    .sum_cong (ChoiceCong.rename_of_comm f hswap hlift h₁ k)
      (ChoiceCong.rename_of_comm f hswap hlift h₂ k)
  | _, _, .prefix_cong π hP, k => by
    cases π with
    | inp _ => exact .prefix_cong _ (Cong.rename_of_comm f hswap hlift hP (k + 1))
    | out _ _ => exact .prefix_cong _ (Cong.rename_of_comm f hswap hlift hP k)
    | tau => exact .prefix_cong _ (Cong.rename_of_comm f hswap hlift hP k)
end

/-- `Cong` is preserved by `lift` renaming. -/
theorem Cong.rename_lift {T : Type u} (c k : ℕ) {P Q : Proc T} (h : Cong P Q) :
    Cong (Proc.rename (fun j => liftName (c + j)) k P)
      (Proc.rename (fun j => liftName (c + j)) k Q) := by
  refine Cong.rename_of_comm (fun j => liftName (c + j)) ?_ ?_ h k
  · intro k' j x; cases x with
    | const _ => rfl
    | var r =>
      dsimp only [liftName, swapNameAt]
      split_ifs <;> dsimp only [liftName, swapNameAt] <;> split_ifs <;> first | rfl | omega
  · intro k' j x; cases x with
    | const _ => rfl
    | var r =>
      dsimp only [liftName]
      split_ifs <;> dsimp only [liftName] <;> split_ifs <;> first | rfl | omega

/-- `Cong` is preserved by `swap` renaming. -/
theorem Cong.rename_swap {T : Type u} (k : ℕ) {P Q : Proc T} (h : Cong P Q) :
    Cong (Proc.rename (fun j => swapNameAt j) k P)
      (Proc.rename (fun j => swapNameAt j) k Q) := by
  refine Cong.rename_of_comm (fun j => swapNameAt j) ?_ ?_ h k
  · intro k' j x; cases x with
    | const _ => rfl
    | var r =>
      dsimp only [swapNameAt]
      split_ifs <;> dsimp only [swapNameAt] <;> split_ifs <;> first | rfl | omega
  · intro k' j x; cases x with
    | const _ => rfl
    | var r =>
      dsimp only [liftName, swapNameAt]
      split_ifs <;> dsimp only [liftName, swapNameAt] <;> split_ifs <;>
        first | rfl | omega | (congr 1; omega)

private theorem iterate_liftName_ge (b : Name) (n : ℕ) :
    ∀ r, (liftName 0)^[n] b = .var r → n ≤ r := by
  induction n with
  | zero => intro _ _; exact Nat.zero_le _
  | succ m ih =>
    intro r hr; rw [Function.iterate_succ_apply'] at hr
    cases h : (liftName 0)^[m] b with
    | const _ => rw [h] at hr; simp [liftName] at hr
    | var q =>
      rw [h] at hr; simp only [liftName, Nat.zero_le, ↓reduceIte, Name.var.injEq] at hr
      have := ih q h; omega

private theorem liftName_comm_iterate_liftName (b : Name) (n : ℕ) :
    ∀ j ≤ n, liftName j ((liftName 0)^[n] b) = (liftName 0)^[n + 1] b := fun j hj => by
  rw [Function.iterate_succ_apply']
  cases h : (liftName 0)^[n] b with
  | const _ => rfl
  | var r => simp [liftName, le_trans hj (iterate_liftName_ge b n r h)]

/-- `Cong` is preserved by `Proc.subst`. -/
theorem Cong.subst {T : Type u} (b : Name) {P Q : Proc T} (h : Cong P Q) :
    Cong (P.subst b) (Q.subst b) := by
  refine Cong.rename_of_comm (fun j => substName ((liftName 0)^[j] b) j) ?_ ?_ h 0
  · intro k' j x; cases x with
    | const _ => rfl
    | var r =>
      dsimp only [substName, swapNameAt]
      split_ifs <;> dsimp only [substName, swapNameAt] <;> split_ifs <;>
        first | rfl | omega | (cases hb : (liftName 0)^[k' + 2 + j] b with
          | const _ => rfl
          | var q =>
            have := iterate_liftName_ge b (k' + 2 + j) q hb
            simp [show q ≠ j by omega, show q ≠ j + 1 by omega])
  · intro k' j x; cases x with
    | const _ => rfl
    | var r =>
      dsimp only [liftName, substName]
      split_ifs <;> dsimp only [liftName, substName] <;> split_ifs <;>
        first | rfl | omega | (congr 1; omega) |
          (rw [show k' + 1 + j = k' + j + 1 by omega]
           exact (liftName_comm_iterate_liftName b (k' + j) j (by omega)).symm)

/-- Shift-down name map inverting `liftName cutoff` on names not equal to `.var cutoff`. -/
def unliftName (cutoff : ℕ) : Name → Name
  | .const n => .const n
  | .var i => if cutoff < i then .var (i - 1) else .var i

/-- Shift free variables above `0` down by one across a process. -/
def Proc.unlift {T : Type u} (P : Proc T) : Proc T := Proc.rename unliftName 0 P

/-- If `0 ∉ P.freeVars`, lifting `P.unlift` at `0` recovers `P` identically. -/
theorem Proc.lift_unlift_of_not_mem {T : Type u} {P : Proc T} (h0 : 0 ∉ P.freeVars) :
    P.unlift.lift 0 = P := by
  unfold Proc.lift Proc.unlift
  rw [Proc.rename_comp_eq unliftName (fun k => liftName (0 + k))
    (fun j x => liftName (0 + j) (unliftName j x)) 0 0 0 (fun _ _ => rfl) P]
  refine (Proc.rename_eq_of_eq_on_freeVars _ (fun _ x => x) 0 P fun j x hx => ?_).trans
    (Proc.rename_id 0 P)
  cases x with
  | const _ => rfl
  | var r =>
    dsimp only [Nat.zero_add, unliftName, liftName]
    split_ifs <;> dsimp only [liftName] <;> split_ifs <;> first | rfl | (congr 1; omega) | omega | (
      have heq : r = j := by omega
      subst heq; rcases hx r rfl with h | ⟨_, hm⟩
      · omega
      · exact (h0 (by simpa using hm)).elim)

/-- Scope extrusion out of `νt`: if `0 ∉ A.freeVars`, then `νt. (A ∥ B) ≡ A.unlift ∥ νt. B`. -/
theorem Cong.scope_out_zero {T : Type u} (t : T) {A B : Proc T} (h0 : 0 ∉ A.freeVars) :
    Cong (.nu t (.par A B)) (.par A.unlift (.nu t B)) := by
  have h := (Cong.scope t A.unlift B).symm; rwa [Proc.lift_unlift_of_not_mem h0] at h

/-- If `P` is closed (`P.freeVars = ∅`), then `P.lift 0 = P`. -/
theorem Proc.lift_of_closed {T : Type u} {P : Proc T} (hcl : P.freeVars = ∅) : P.lift 0 = P := by
  unfold Proc.lift
  refine (Proc.rename_eq_of_eq_on_freeVars _ (fun _ x => x) 0 P fun j x hx => ?_).trans
    (Proc.rename_id 0 P)
  cases x with
  | const _ => rfl
  | var r =>
    rcases hx r rfl with hlt | ⟨_, hm⟩
    · simp [liftName, show ¬ j ≤ r by omega]
    · rw [hcl] at hm; exact (Finset.notMem_empty _ hm).elim

/-- `Proc.freeVars` of `P.unlift` is `shiftDown P.freeVars` whenever `0 ∉ P.freeVars`. -/
theorem Proc.freeVars_unlift {T : Type u} {P : Proc T} (h0 : 0 ∉ P.freeVars) :
    P.unlift.freeVars = shiftDown P.freeVars := by
  have h := congrArg Proc.freeVars (Proc.lift_unlift_of_not_mem h0)
  unfold Proc.lift at h; rw [Proc.freeVars_rename_lift 0 0 P.unlift, Nat.add_zero] at h
  rw [← h, shiftDown_liftVarSet_zero]

/-- `Proc.nestNu` is invariant under `Proc.rename`. -/
theorem Proc.nestNu_rename {T : Type u} (f : ℕ → Name → Name) (k : ℕ) : (P : Proc T) →
    (Proc.rename f k P).nestNu = P.nestNu
  | .nil | .choice _ | .repl _ => rfl
  | .nu _ P => congrArg (· + 1) (Proc.nestNu_rename f (k + 1) P)
  | .par P Q => by simp [Proc.rename, Proc.nestNu, Proc.nestNu_rename f k P, Proc.nestNu_rename f k Q]

/-- `Cong` is preserved by `unliftName (c + ·)` renaming. -/
theorem Cong.rename_unlift {T : Type u} (c k : ℕ) {P Q : Proc T} (h : Cong P Q) :
    Cong (Proc.rename (fun j => unliftName (c + j)) k P)
      (Proc.rename (fun j => unliftName (c + j)) k Q) := by
  refine Cong.rename_of_comm (fun j => unliftName (c + j)) ?_ ?_ h k
  · intro k' j x; cases x with
    | const _ => rfl
    | var r =>
      dsimp only [unliftName, swapNameAt]
      split_ifs <;> dsimp only [unliftName, swapNameAt] <;> split_ifs <;> first | rfl | omega
  · intro k' j x; cases x with
    | const _ => rfl
    | var r =>
      dsimp only [unliftName, liftName]
      split_ifs <;> dsimp only [unliftName, liftName] <;> split_ifs <;>
        first | rfl | omega | (congr 1; omega)

/-- `unliftName (c + ·)` is a left inverse to `liftName (c + ·)` on processes. -/
theorem Proc.rename_unlift_lift {T : Type u} (c k : ℕ) (P : Proc T) :
    Proc.rename (fun j => unliftName (c + j)) k
      (Proc.rename (fun j => liftName (c + j)) k P) = P := by
  rw [Proc.rename_comp_eq _ _ (fun _ x => x) k k 0 (fun j x => by
    cases x with
    | const _ => rfl
    | var r => dsimp only [liftName, unliftName]; split_ifs <;> dsimp only [unliftName] <;>
        split_ifs <;> first | rfl | omega) P]
  exact Proc.rename_id 0 P

/-- `swapNameAt` renaming is an involution on processes. -/
theorem Proc.rename_swap_swap {T : Type u} (k : ℕ) (P : Proc T) :
    Proc.rename (fun j => swapNameAt j) k (Proc.rename (fun j => swapNameAt j) k P) = P := by
  rw [Proc.rename_comp_eq _ _ (fun _ x => x) k k 0 (fun j x => by
    cases x with
    | const _ => rfl
    | var r => dsimp only [swapNameAt]; split_ifs <;> dsimp only [swapNameAt] <;>
        split_ifs <;> first | rfl | (congr 1; omega)) P]
  exact Proc.rename_id 0 P

/-- `Proc.freeVars` is invariant under relabeling restriction annotations. -/
theorem Proc.freeVars_relabel {T : Type u} {U : Type v} (g : T → U) : (P : Proc T) →
    (Proc.relabel g P).freeVars = P.freeVars
  | .nil => rfl
  | .nu _ P => congrArg shiftDown (Proc.freeVars_relabel g P)
  | .par P Q => congrArg₂ (· ∪ ·) (Proc.freeVars_relabel g P) (Proc.freeVars_relabel g Q)
  | .choice M | .repl M => Choice.freeVars_relabel g M
where
  -- Companion `Choice.freeVars` invariance under relabeling.
  Choice.freeVars_relabel {T : Type u} {U : Type v} (g : T → U) : (M : Choice T) →
      (Choice.relabel g M).freeVars = M.freeVars
    | .nil => rfl
    | .prefix π P => by cases π <;> simp [Choice.relabel, Choice.freeVars, Proc.freeVars_relabel g P]
    | .sum M N => congrArg₂ (· ∪ ·) (Choice.freeVars_relabel g M) (Choice.freeVars_relabel g N)

/-- Inversion of `Proc.erase = .par P Q`. -/
theorem Proc.erase_eq_par {T : Type u} {A : Proc T} {P Q : Term} (h : A.erase = .par P Q) :
    ∃ A₁ A₂, A = .par A₁ A₂ ∧ A₁.erase = P ∧ A₂.erase = Q := by
  cases A with | par A₁ A₂ => exact ⟨A₁, A₂, rfl, (Proc.par.inj h).1, (Proc.par.inj h).2⟩ | _ => cases h

/-- Inversion of `Proc.erase = .nu () P`. -/
theorem Proc.erase_eq_nu {T : Type u} {A : Proc T} {P : Term} (h : A.erase = .nu () P) :
    ∃ s A₁, A = .nu s A₁ ∧ A₁.erase = P := by
  cases A with | nu s A₁ => exact ⟨s, A₁, rfl, (Proc.nu.inj h).2⟩ | _ => cases h

/-- Inversion of `Proc.erase = .nil`. -/
theorem Proc.erase_eq_nil {T : Type u} {A : Proc T} (h : A.erase = .nil) : A = .nil := by
  cases A with | nil => rfl | _ => cases h

/-- Inversion of `Proc.erase = .choice M`. -/
theorem Proc.erase_eq_choice {T : Type u} {A : Proc T} {M : Choice Unit} (h : A.erase = .choice M) :
    ∃ M', A = .choice M' ∧ Choice.relabel (fun _ => ()) M' = M := by
  cases A with | choice M' => exact ⟨M', rfl, Proc.choice.inj h⟩ | _ => cases h

end PNP.DepthBoundedPiCalculusCore
