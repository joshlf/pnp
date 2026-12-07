/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Find

/-!
# Bounded Unrolling, BMC Diameter Completeness, and `(A(R), B_k)` Partitions (McMillan 2003 Core)

This module formalizes the transition-system, bounded-model-checking, and bounded-unrolling
partition layer of Kenneth L. McMillan's landmark CAV 2003 paper, *"Interpolation and SAT-Based
Model Checking"* (*Computer Aided Verification (CAV 2003)*, LNCS 2725, pp. 1–13, 2003,
`doi:10.1007/978-3-540-45069-6_1`; expanded in *Theoretical Computer Science* **345**(1):101–121,
2005), building on Biere, Cimatti, Clarke, and Zhu (1999) bounded model checking (BMC).

## Contents

1. **Symbolic Transition Systems and Forward/Backward Reachability:**
   - `TransitionSystem S` packaging initial predicate `init`, transition relation `trans`, and error
     predicate `bad` over an arbitrary state space `S : Type u`.
   - 1-step forward image `Post`, 1-step backward preimage `Pre`, exact `k`-step iterates `PostN`
     and `PreN`, bounded reachability `ReachableWithin`, unbounded reachability `Reachable`,
     bounded backward bad cone `BackwardBadWithin`, unbounded backward bad set `CanReachBad`,
     safety `Safe`, and inductive invariants `IsInductiveInvariant`.
   - Exact characterization `safe_iff_exists_inductiveInvariant` (via both forward reachability and
     the complement of the backward bad cone).
2. **`k`-Step Bounded Model Checking (`BMC`) and Finite-State Cycle Elimination:**
   - Explicit paths `Trace`, concrete counterexamples `IsCounterexample`, exact-length `BMC TS k`,
     and cumulative bounded error reachability `BMCLe TS k`.
   - Pigeonhole cycle elimination (`exists_simple_trace_of_trace`) on finite state spaces
     `[Fintype S]`, proving that every path between two states can be shortened to an injective
     path of length `< Fintype.card S` (hence `≤ Fintype.card S - 1`).
   - Exact **BMC Soundness and Diameter Completeness**: `bmc_sound_and_complete_card`
     (`Safe TS ↔ ∀ k ≤ Fintype.card S, ¬ BMC TS k`) and tight `< Fintype.card S` bound.
   - Forward diameter `forwardDiameter` and reverse diameter `reverseDiameter` with proofs that
     both are bounded by `Fintype.card S - 1` (`forwardDiameter_le_card_sub_one`,
     `reverseDiameter_le_card_sub_one`).
3. **McMillan's Bounded-Unrolling Partition `(A(R), B_k)`:**
   - 1-step prefix relation `PrefixRel TS R s₀ s₁ := R s₀ ∧ TS.trans s₀ s₁`.
   - Exact `(k - 1)`-step suffix `ExactSuffix TS k` (`PreN TS.trans (k - 1) TS.bad`) and
     McMillan's cumulative `(≤ k - 1)`-step suffix `CumSuffix TS k`
     (`BackwardBadWithin TS (k - 1)`), with exact satisfiability formulas `ExactUnrollSat TS k R`
     and `UnrollSat TS k R`.
   - Exact characterizations `exactUnrollSat_init_iff_bmc`, `unrollSat_iff_exists_preN`,
     `unrollSat_init_iff_bmcLe`, and the **Reverse-Diameter Capture Lemma**
     (`cumSuffix_iff_canReachBad_of_ge_reverseDiameter`): once `k ≥ reverseDiameter TS + 1` (and
     in particular once `k ≥ Fintype.card S` on nonempty finite `S`), `CumSuffix TS k` captures
     EVERY state that can ever reach `Bad`.

## Prior-Art Credit

Formalizes the bounded-unrolling foundation of McMillan (2003 CAV, `doi:10.1007/978-3-540-45069-6_1`;
2005 TCS) and Biere et al. (1999 TACAS, BMC), complementing Craig (1957) interpolation, Pudlák
(1997) resolution interpolation, and prior Coq, Isabelle/HOL, and Lean mechanizations of symbolic
model checking and transition-system verification.
-/

namespace PNP.McMillan03BoundedUnrollCore

universe u

/-- A symbolic transition system `TS = (init, trans, bad)` over state space `S`. -/
structure TransitionSystem (S : Type u) where
  -- Initial state predicate `I(s)`.
  init : S → Prop
  -- Binary transition relation `T(s, t)`.
  trans : S → S → Prop
  -- Error (bad) state predicate `Bad(s)`.
  bad : S → Prop

/-- Predicate inclusion `P ⊆ Q` over state space `S`. -/
def SubsetP {S : Type u} (P Q : S → Prop) : Prop :=
  ∀ s, P s → Q s

/-- Predicate disjointness `P ∩ Q = ∅` over state space `S`. -/
def DisjointP {S : Type u} (P Q : S → Prop) : Prop :=
  ∀ s, P s → ¬ Q s

/-- Pointwise union `P ∪ Q` of state predicates. -/
def UnionP {S : Type u} (P Q : S → Prop) : S → Prop :=
  fun s => P s ∨ Q s

/-- Pointwise intersection `P ∩ Q` of state predicates. -/
def InterP {S : Type u} (P Q : S → Prop) : S → Prop :=
  fun s => P s ∧ Q s

/-- Pointwise complement `¬ P` of a state predicate. -/
def ComplP {S : Type u} (P : S → Prop) : S → Prop :=
  fun s => ¬ P s

/-- 1-step forward image `Post T R`: states reachable from `R` in one `T`-transition. -/
def Post {S : Type u} (T : S → S → Prop) (R : S → Prop) : S → Prop :=
  fun t => ∃ s, R s ∧ T s t

/-- 1-step backward preimage `Pre T Q`: states that can reach `Q` in one `T`-transition. -/
def Pre {S : Type u} (T : S → S → Prop) (Q : S → Prop) : S → Prop :=
  fun s => ∃ t, T s t ∧ Q t

/-- Exact `k`-step forward image `PostN T k R`. -/
def PostN {S : Type u} (T : S → S → Prop) : ℕ → (S → Prop) → (S → Prop)
  | 0, R => R
  | k + 1, R => Post T (PostN T k R)

/-- Exact `k`-step backward preimage `PreN T k Q`. -/
def PreN {S : Type u} (T : S → S → Prop) : ℕ → (S → Prop) → (S → Prop)
  | 0, Q => Q
  | k + 1, Q => Pre T (PreN T k Q)

/-- `Trace T k π` holds when `π : Fin (k + 1) → S` is a valid `k`-step `T`-path. -/
def Trace {S : Type u} (T : S → S → Prop) (k : ℕ) (π : Fin (k + 1) → S) : Prop :=
  ∀ i : Fin k, T (π i.castSucc) (π i.succ)

/-- States reachable from `TS.init` in at most `k` steps. -/
def ReachableWithin {S : Type u} (TS : TransitionSystem S) (k : ℕ) : S → Prop :=
  fun s => ∃ j ≤ k, PostN TS.trans j TS.init s

/-- States reachable from `TS.init` in any finite number of steps. -/
def Reachable {S : Type u} (TS : TransitionSystem S) : S → Prop :=
  fun s => ∃ k : ℕ, PostN TS.trans k TS.init s

/-- Backward bad cone of depth `k`: states that can reach `TS.bad` in at most `k` steps. -/
def BackwardBadWithin {S : Type u} (TS : TransitionSystem S) (k : ℕ) : S → Prop :=
  fun s => ∃ j ≤ k, PreN TS.trans j TS.bad s

/-- Unbounded backward bad set: states that can eventually reach `TS.bad`. -/
def CanReachBad {S : Type u} (TS : TransitionSystem S) : S → Prop :=
  fun s => ∃ k : ℕ, PreN TS.trans k TS.bad s

/-- Safety of a transition system: no reachable state satisfies `TS.bad`. -/
def Safe {S : Type u} (TS : TransitionSystem S) : Prop :=
  ∀ s, Reachable TS s → ¬ TS.bad s

/-- `Inv` is an inductive invariant proving `Safe TS`: it contains `I`, is closed under `Post T`,
and is disjoint from `Bad`. -/
def IsInductiveInvariant {S : Type u} (TS : TransitionSystem S) (Inv : S → Prop) : Prop :=
  SubsetP TS.init Inv ∧ SubsetP (Post TS.trans Inv) Inv ∧ DisjointP Inv TS.bad

/-- `π` is a concrete `k`-step counterexample path from `TS.init` to `TS.bad`. -/
def IsCounterexample {S : Type u} (TS : TransitionSystem S) (k : ℕ)
    (π : Fin (k + 1) → S) : Prop :=
  TS.init (π 0) ∧ Trace TS.trans k π ∧ TS.bad (π (Fin.last k))

/-- Exact `k`-step Bounded Model Checking predicate: `TS` has a counterexample of length `k`. -/
def BMC {S : Type u} (TS : TransitionSystem S) (k : ℕ) : Prop :=
  ∃ π : Fin (k + 1) → S, IsCounterexample TS k π

/-- Cumulative `k`-step BMC predicate: `TS` has a counterexample of length at most `k`. -/
def BMCLe {S : Type u} (TS : TransitionSystem S) (k : ℕ) : Prop :=
  ∃ j ≤ k, BMC TS j

/-- Monotonicity of 1-step forward image `Post`. -/
theorem post_mono {S : Type u} {T : S → S → Prop} {P Q : S → Prop}
    (hPQ : SubsetP P Q) : SubsetP (Post T P) (Post T Q) := by
  intro t ⟨s, hs, hst⟩
  exact ⟨s, hPQ s hs, hst⟩

/-- Monotonicity of 1-step backward preimage `Pre`. -/
theorem pre_mono {S : Type u} {T : S → S → Prop} {P Q : S → Prop}
    (hPQ : SubsetP P Q) : SubsetP (Pre T P) (Pre T Q) := by
  intro s ⟨t, hst, ht⟩
  exact ⟨t, hst, hPQ t ht⟩

/-- Monotonicity of `k`-step forward image `PostN`. -/
theorem postN_mono {S : Type u} {T : S → S → Prop} {k : ℕ} {P Q : S → Prop}
    (hPQ : SubsetP P Q) : SubsetP (PostN T k P) (PostN T k Q) := by
  induction k with
  | zero => exact hPQ
  | succ k ih => exact post_mono ih

/-- Monotonicity of `k`-step backward preimage `PreN`. -/
theorem preN_mono {S : Type u} {T : S → S → Prop} {k : ℕ} {P Q : S → Prop}
    (hPQ : SubsetP P Q) : SubsetP (PreN T k P) (PreN T k Q) := by
  induction k with
  | zero => exact hPQ
  | succ k ih => exact pre_mono ih

/-- Adjunction between `Post` and `Pre`: `Post T R ⊆ Q ↔ R ⊆ ¬ Pre T (¬ Q)`. -/
theorem post_disjoint_iff_pre_disjoint {S : Type u} {T : S → S → Prop}
    (R Q : S → Prop) :
    DisjointP (Post T R) Q ↔ DisjointP R (Pre T Q) := by
  constructor
  · intro h s hs ⟨t, hst, ht⟩
    exact h t ⟨s, hs, hst⟩ ht
  · intro h t ⟨s, hs, hst⟩ ht
    exact h s hs ⟨t, hst, ht⟩

/-- Exact `k`-step forward image `PostN T k R s` is equivalent to the existence of a valid
`k`-step trace from `R` to `s`. -/
theorem postN_iff_exists_trace {S : Type u} {T : S → S → Prop} {k : ℕ}
    {R : S → Prop} {s : S} :
    PostN T k R s ↔
      ∃ π : Fin (k + 1) → S, R (π 0) ∧ Trace T k π ∧ π (Fin.last k) = s := by
  induction k generalizing s with
  | zero =>
    constructor
    · intro hR
      exact ⟨fun _ => s, hR, fun i => Fin.elim0 i, rfl⟩
    · rintro ⟨π, h0, _, hlast⟩
      have h0eq : (0 : Fin 1) = Fin.last 0 := rfl
      rw [← hlast, ← h0eq]
      exact h0
  | succ k ih =>
    constructor
    · rintro ⟨u, hu, hus⟩
      rcases (ih.mp hu) with ⟨π, h0, htr, hlast⟩
      refine ⟨Fin.snoc π s, ?_, ?_, ?_⟩
      · simpa [Fin.snoc] using h0
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · have h1 : (Fin.last k).castSucc = (Fin.last k).castSucc := rfl
          simpa [Fin.snoc, hlast] using hus
        · intro j
          have hj := htr j
          have h1 : Fin.snoc (α := fun _ => S) π s j.castSucc.castSucc = π j.castSucc :=
            Fin.snoc_castSucc (α := fun _ => S) s π j.castSucc
          have h2 : Fin.snoc (α := fun _ => S) π s j.castSucc.succ = π j.succ := by
            have heq : j.castSucc.succ = j.succ.castSucc := rfl
            rw [heq]
            exact Fin.snoc_castSucc (α := fun _ => S) s π j.succ
          rw [h1, h2]
          exact hj
      · simp [Fin.snoc]
    · rintro ⟨π, h0, htr, hlast⟩
      refine ⟨π (Fin.last k).castSucc, ?_, ?_⟩
      · refine ih.mpr ⟨fun i => π i.castSucc, h0, ?_, rfl⟩
        intro i
        have hi := htr i.castSucc
        simpa using hi
      · have hstep := htr (Fin.last k)
        simpa [hlast] using hstep

/-- Exact `k`-step backward preimage `PreN T k Q s` is equivalent to the existence of a valid
`k`-step trace from `s` to `Q`. -/
theorem preN_iff_exists_trace {S : Type u} {T : S → S → Prop} {k : ℕ}
    {Q : S → Prop} {s : S} :
    PreN T k Q s ↔
      ∃ π : Fin (k + 1) → S, π 0 = s ∧ Trace T k π ∧ Q (π (Fin.last k)) := by
  induction k generalizing s with
  | zero =>
    constructor
    · intro hQ
      exact ⟨fun _ => s, rfl, fun i => Fin.elim0 i, hQ⟩
    · rintro ⟨π, h0, _, hlast⟩
      have h0eq : (0 : Fin 1) = Fin.last 0 := rfl
      rw [← h0, h0eq]
      exact hlast
  | succ k ih =>
    constructor
    · rintro ⟨t, hst, ht⟩
      rcases (ih.mp ht) with ⟨π, h0, htr, hlast⟩
      refine ⟨Fin.cons s π, rfl, ?_, ?_⟩
      · intro i
        refine Fin.cases ?_ ?_ i
        · have hcons0 : Fin.cons (α := fun _ => S) s π (0 : Fin (k + 1)).castSucc = s := by
            simp
          have hcons1 : Fin.cons (α := fun _ => S) s π (0 : Fin (k + 1)).succ = π 0 :=
            Fin.cons_succ (α := fun _ => S) s π 0
          rw [hcons0, hcons1, h0]
          exact hst
        · intro j
          have h1 : Fin.cons (α := fun _ => S) s π j.succ.castSucc = π j.castSucc := by
            have heq : j.succ.castSucc = j.castSucc.succ := rfl
            rw [heq]
            exact Fin.cons_succ (α := fun _ => S) s π j.castSucc
          have h2 : Fin.cons (α := fun _ => S) s π j.succ.succ = π j.succ :=
            Fin.cons_succ (α := fun _ => S) s π j.succ
          rw [h1, h2]
          exact htr j
      · have hlast_eq : Fin.last (k + 1) = (Fin.last k).succ := rfl
        rw [hlast_eq, Fin.cons_succ]
        exact hlast
    · rintro ⟨π, h0, htr, hlast⟩
      refine ⟨π (1 : Fin (k + 2)), ?_, ?_⟩
      · have hstep := htr 0
        simpa [h0] using hstep
      · refine ih.mpr ⟨fun i => π i.succ, rfl, ?_, ?_⟩
        · intro i
          simpa using htr i.succ
        · simpa using hlast

/-- Exact `k`-step `BMC TS k` holds iff `TS.bad` intersects `PostN TS.trans k TS.init`. -/
theorem bmc_iff_exists_postN {S : Type u} (TS : TransitionSystem S) (k : ℕ) :
    BMC TS k ↔ ∃ s, PostN TS.trans k TS.init s ∧ TS.bad s := by
  constructor
  · rintro ⟨π, h0, htr, hbad⟩
    exact ⟨π (Fin.last k), postN_iff_exists_trace.mpr ⟨π, h0, htr, rfl⟩, hbad⟩
  · rintro ⟨s, hpost, hbad⟩
    rcases postN_iff_exists_trace.mp hpost with ⟨π, h0, htr, hlast⟩
    exact ⟨π, h0, htr, hlast ▸ hbad⟩

/-- Exact `k`-step `BMC TS k` holds iff `TS.init` intersects `PreN TS.trans k TS.bad`. -/
theorem bmc_iff_exists_preN {S : Type u} (TS : TransitionSystem S) (k : ℕ) :
    BMC TS k ↔ ∃ s, TS.init s ∧ PreN TS.trans k TS.bad s := by
  constructor
  · rintro ⟨π, h0, htr, hbad⟩
    exact ⟨π 0, h0, preN_iff_exists_trace.mpr ⟨π, rfl, htr, hbad⟩⟩
  · rintro ⟨s, hinit, hpre⟩
    rcases preN_iff_exists_trace.mp hpre with ⟨π, h0, htr, hbad⟩
    exact ⟨π, h0 ▸ hinit, htr, hbad⟩

/-- Splitting a `(k + 1)`-step trace after step 1 yields `Post` composed with `PreN`. -/
theorem preN_succ_iff {S : Type u} (T : S → S → Prop) (k : ℕ) (Q : S → Prop) (s : S) :
    PreN T (k + 1) Q s ↔ ∃ t, T s t ∧ PreN T k Q t :=
  Iff.rfl

/-- `PostN` and `PreN` duality: an `R`-state reaches `Q` in `k` steps iff `PostN T k R` meets `Q`. -/
theorem exists_postN_inter_iff_exists_preN_inter {S : Type u} {T : S → S → Prop}
    {k : ℕ} {R Q : S → Prop} :
    (∃ t, PostN T k R t ∧ Q t) ↔ (∃ s, R s ∧ PreN T k Q s) := by
  constructor
  · rintro ⟨t, hpost, hQ⟩
    rcases postN_iff_exists_trace.mp hpost with ⟨π, h0, htr, hlast⟩
    exact ⟨π 0, h0, preN_iff_exists_trace.mpr ⟨π, rfl, htr, hlast ▸ hQ⟩⟩
  · rintro ⟨s, hR, hpre⟩
    rcases preN_iff_exists_trace.mp hpre with ⟨π, h0, htr, hQ⟩
    exact ⟨π (Fin.last k), postN_iff_exists_trace.mpr ⟨π, h0 ▸ hR, htr, rfl⟩, hQ⟩

/-- Any inductive invariant contains every reachable state. -/
theorem reachable_subset_of_inductiveInvariant {S : Type u} {TS : TransitionSystem S}
    {Inv : S → Prop} (hInv : IsInductiveInvariant TS Inv) :
    SubsetP (Reachable TS) Inv := by
  intro s ⟨k, hk⟩
  induction k generalizing s with
  | zero => exact hInv.1 s hk
  | succ k ih =>
    rcases hk with ⟨u, hu, hus⟩
    exact hInv.2.1 s ⟨u, ih u hu, hus⟩

/-- Any inductive invariant is disjoint from `CanReachBad TS`. -/
theorem inductiveInvariant_disjoint_canReachBad {S : Type u} {TS : TransitionSystem S}
    {Inv : S → Prop} (hInv : IsInductiveInvariant TS Inv) :
    DisjointP Inv (CanReachBad TS) := by
  intro s hs ⟨k, hk⟩
  induction k generalizing s with
  | zero => exact hInv.2.2 s hs hk
  | succ k ih =>
    rcases hk with ⟨t, hst, ht⟩
    exact ih t (hInv.2.1 t ⟨s, hs, hst⟩) ht

/-- Soundness of inductive invariants: the existence of an inductive invariant implies `Safe TS`. -/
theorem safe_of_inductiveInvariant {S : Type u} {TS : TransitionSystem S}
    {Inv : S → Prop} (hInv : IsInductiveInvariant TS Inv) :
    Safe TS := by
  intro s hreach
  exact hInv.2.2 s (reachable_subset_of_inductiveInvariant hInv s hreach)

/-- Forward reachability is an inductive invariant whenever `TS` is safe. -/
theorem reachable_isInductiveInvariant_of_safe {S : Type u} {TS : TransitionSystem S}
    (hsafe : Safe TS) :
    IsInductiveInvariant TS (Reachable TS) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    exact ⟨0, hs⟩
  · intro t ⟨s, ⟨k, hk⟩, hst⟩
    exact ⟨k + 1, s, hk, hst⟩
  · intro s hreach
    exact hsafe s hreach

/-- Safety is equivalent to disjointness of `TS.init` and `CanReachBad TS`. -/
theorem safe_iff_init_disjoint_canReachBad {S : Type u} (TS : TransitionSystem S) :
    Safe TS ↔ DisjointP TS.init (CanReachBad TS) := by
  constructor
  · intro hsafe s hinit ⟨k, hk⟩
    have ⟨t, hpost, hbad⟩ :=
      (exists_postN_inter_iff_exists_preN_inter (T := TS.trans) (k := k)
        (R := TS.init) (Q := TS.bad)).mpr ⟨s, hinit, hk⟩
    exact hsafe t ⟨k, hpost⟩ hbad
  · intro hdisj t ⟨k, hpost⟩ hbad
    have ⟨s, hinit, hpre⟩ :=
      (exists_postN_inter_iff_exists_preN_inter (T := TS.trans) (k := k)
        (R := TS.init) (Q := TS.bad)).mp ⟨t, hpost, hbad⟩
    exact hdisj s hinit ⟨k, hpre⟩

/-- The complement of `CanReachBad TS` is the weakest (largest) inductive invariant of a safe
transition system. -/
theorem compl_canReachBad_isInductiveInvariant_of_safe {S : Type u} {TS : TransitionSystem S}
    (hsafe : Safe TS) :
    IsInductiveInvariant TS (ComplP (CanReachBad TS)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    exact (safe_iff_init_disjoint_canReachBad TS).mp hsafe s hs
  · intro t ⟨s, hs, hst⟩ ⟨k, hk⟩
    exact hs ⟨k + 1, t, hst, hk⟩
  · intro s hs hbad
    exact hs ⟨0, hbad⟩

/-- Exact equivalence between safety and the existence of an inductive invariant. -/
theorem safe_iff_exists_inductiveInvariant {S : Type u} (TS : TransitionSystem S) :
    Safe TS ↔ ∃ Inv, IsInductiveInvariant TS Inv :=
  ⟨fun h => ⟨Reachable TS, reachable_isInductiveInvariant_of_safe h⟩,
   fun ⟨_, hInv⟩ => safe_of_inductiveInvariant hInv⟩

/-- **BMC Soundness:** Any `k`-step counterexample refutes `Safe TS`. -/
theorem bmc_sound {S : Type u} {TS : TransitionSystem S} {k : ℕ}
    (hbmc : BMC TS k) : ¬ Safe TS := by
  intro hsafe
  rcases (bmc_iff_exists_postN TS k).mp hbmc with ⟨s, hpost, hbad⟩
  exact hsafe s ⟨k, hpost⟩ hbad

/-- Safety is equivalent to the absence of counterexamples of every finite length `k : ℕ`. -/
theorem safe_iff_forall_not_bmc {S : Type u} (TS : TransitionSystem S) :
    Safe TS ↔ ∀ k : ℕ, ¬ BMC TS k := by
  constructor
  · intro hsafe k hbmc
    exact bmc_sound hbmc hsafe
  · intro hno s ⟨k, hpost⟩ hbad
    exact hno k ((bmc_iff_exists_postN TS k).mpr ⟨s, hpost, hbad⟩)

/-- Splicing out a cycle between equal positions `a < b` in a `k`-step trace produces a strictly
shorter trace with identical start and end states. -/
theorem trace_shorten_cycle {S : Type u} {T : S → S → Prop} {k : ℕ}
    {π : Fin (k + 1) → S} (htr : Trace T k π)
    {a b : Fin (k + 1)} (hab : a < b) (heq : π a = π b) :
    ∃ k' < k, ∃ π' : Fin (k' + 1) → S,
      π' 0 = π 0 ∧ Trace T k' π' ∧ π' (Fin.last k') = π (Fin.last k) := by
  have hdiff_pos : 0 < b.val - a.val := Nat.sub_pos_of_lt hab
  have hdiff_le : b.val - a.val ≤ k := by
    have hb : b.val ≤ k := Nat.le_of_lt_succ b.isLt
    omega
  let d := b.val - a.val
  let k' := k - d
  have hk'_lt : k' < k := by omega
  have h_a_le_k' : a.val ≤ k' := by
    have hb : b.val ≤ k := Nat.le_of_lt_succ b.isLt
    omega
  let f : Fin (k' + 1) → Fin (k + 1) := fun i =>
    if hi : i.val ≤ a.val then
      ⟨i.val, by omega⟩
    else
      ⟨i.val + d, by omega⟩
  refine ⟨k', hk'_lt, fun i => π (f i), ?_, ?_, ?_⟩
  · have h0 : (0 : Fin (k' + 1)).val ≤ a.val := Nat.zero_le _
    simp only [f, dite_eq_left h0]
    rfl
  · intro i
    by_cases hi : i.val < a.val
    · have h1 : i.castSucc.val ≤ a.val := by
        change i.val ≤ a.val
        omega
      have h2 : i.succ.val ≤ a.val := by
        change i.val + 1 ≤ a.val
        omega
      simp only [f, dite_eq_left h1, dite_eq_left h2]
      have hi_lt_k : i.val < k := by omega
      exact htr ⟨i.val, hi_lt_k⟩
    · by_cases heqa : i.val = a.val
      · have h1 : i.castSucc.val ≤ a.val := by
          change i.val ≤ a.val
          omega
        have h2 : ¬ i.succ.val ≤ a.val := by
          change ¬ (i.val + 1 ≤ a.val)
          omega
        simp only [f, dite_eq_left h1, dite_eq_right h2]
        have hleft : (⟨i.castSucc.val, by omega⟩ : Fin (k + 1)) = a := by
          ext; exact heqa
        have hright : (⟨i.succ.val + d, by omega⟩ : Fin (k + 1)) = ⟨b.val + 1, by omega⟩ := by
          ext
          change i.val + 1 + (b.val - a.val) = b.val + 1
          have : a.val < b.val := hab
          omega
        rw [hleft, heq, hright]
        have hb_lt_k : b.val < k := by
          have hi_lt : i.val < k' := i.isLt
          omega
        exact htr ⟨b.val, hb_lt_k⟩
      · have h1 : ¬ i.castSucc.val ≤ a.val := by
          change ¬ (i.val ≤ a.val)
          omega
        have h2 : ¬ i.succ.val ≤ a.val := by
          change ¬ (i.val + 1 ≤ a.val)
          omega
        simp only [f, dite_eq_right h1, dite_eq_right h2]
        have hidx_lt : i.val + d < k := by
          have hi_lt : i.val < k' := i.isLt
          omega
        have hstep := htr ⟨i.val + d, hidx_lt⟩
        have hnext : (⟨i.succ.val + d, by omega⟩ : Fin (k + 1)) =
            (⟨i.val + d, hidx_lt⟩ : Fin k).succ := by
          ext
          change (i.val + 1) + d = (i.val + d) + 1
          omega
        have hprev : (⟨i.castSucc.val + d, by omega⟩ : Fin (k + 1)) =
            (⟨i.val + d, hidx_lt⟩ : Fin k).castSucc := by
          ext
          rfl
        rw [hprev, hnext]
        exact hstep
  · by_cases hlast : k' ≤ a.val
    · have hka : k' = a.val := Nat.le_antisymm hlast h_a_le_k'
      have hbk : b.val = k := by
        have hb : b.val ≤ k := Nat.le_of_lt_succ b.isLt
        omega
      have hcond : (Fin.last k').val ≤ a.val := by
        simpa using hlast
      simp only [f, dite_eq_left hcond]
      have ha_eq : (⟨(Fin.last k').val, by omega⟩ : Fin (k + 1)) = a := by
        ext; exact hka
      have hb_eq : b = Fin.last k := by
        ext; exact hbk
      rw [ha_eq, heq, hb_eq]
    · have hcond : ¬ (Fin.last k').val ≤ a.val := by
        simpa using hlast
      simp only [f, dite_eq_right hcond]
      have hkd : (Fin.last k').val + d = k := by
        change k' + d = k
        omega
      have hfin : (⟨(Fin.last k').val + d, by omega⟩ : Fin (k + 1)) = Fin.last k := by
        ext; exact hkd
      rw [hfin]

/-- **Finite-State Simple-Path (Pigeonhole) Theorem:** On any finite state space `[Fintype S]`,
every `k`-step trace can be shortened to an injective (cycle-free) trace of length
`k' < Fintype.card S` with the same endpoints. -/
theorem exists_simple_trace_of_trace {S : Type u} [Fintype S] {T : S → S → Prop} :
    ∀ {k : ℕ} {π : Fin (k + 1) → S}, Trace T k π →
      ∃ k' < Fintype.card S, ∃ π' : Fin (k' + 1) → S,
        Function.Injective π' ∧
        π' 0 = π 0 ∧ Trace T k' π' ∧ π' (Fin.last k') = π (Fin.last k) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro π htr
    by_cases hinj : Function.Injective π
    · have hle : Fintype.card (Fin (k + 1)) ≤ Fintype.card S :=
        Fintype.card_le_of_injective π hinj
      simp only [Fintype.card_fin] at hle
      exact ⟨k, hle, π, hinj, rfl, htr, rfl⟩
    · simp only [Function.Injective, not_forall] at hinj
      rcases hinj with ⟨i, j, heq, hne⟩
      rcases lt_or_gt_of_ne hne with hij | hji
      · rcases trace_shorten_cycle htr hij heq with ⟨k', hk'_lt, π', h0, htr', hlast⟩
        rcases ih k' hk'_lt htr' with ⟨k'', hk''_lt, π'', hinj'', h0'', htr'', hlast''⟩
        exact ⟨k'', hk''_lt, π'', hinj'', h0''.trans h0, htr'', hlast''.trans hlast⟩
      · rcases trace_shorten_cycle htr hji heq.symm with ⟨k', hk'_lt, π', h0, htr', hlast⟩
        rcases ih k' hk'_lt htr' with ⟨k'', hk''_lt, π'', hinj'', h0'', htr'', hlast''⟩
        exact ⟨k'', hk''_lt, π'', hinj'', h0''.trans h0, htr'', hlast''.trans hlast⟩

/-- Forward diameter bound: on a finite state space, every reachable state is reachable within
`Fintype.card S - 1` steps. -/
theorem reachable_iff_reachableWithin_card_sub_one {S : Type u} [Fintype S]
    (TS : TransitionSystem S) (s : S) :
    Reachable TS s ↔ ReachableWithin TS (Fintype.card S - 1) s := by
  constructor
  · rintro ⟨k, hpost⟩
    rcases postN_iff_exists_trace.mp hpost with ⟨π, h0, htr, hlast⟩
    rcases exists_simple_trace_of_trace htr with ⟨k', hk'_lt, π', _, h0', htr', hlast'⟩
    refine ⟨k', Nat.le_sub_one_of_lt hk'_lt, ?_⟩
    exact postN_iff_exists_trace.mpr ⟨π', h0'.symm ▸ h0, htr', hlast'.trans hlast⟩
  · rintro ⟨j, _, hj⟩
    exact ⟨j, hj⟩

/-- Backward diameter bound: on a finite state space, every state that can reach `Bad` can reach
`Bad` within `Fintype.card S - 1` steps. -/
theorem canReachBad_iff_backwardBadWithin_card_sub_one {S : Type u} [Fintype S]
    (TS : TransitionSystem S) (s : S) :
    CanReachBad TS s ↔ BackwardBadWithin TS (Fintype.card S - 1) s := by
  constructor
  · rintro ⟨k, hpre⟩
    rcases preN_iff_exists_trace.mp hpre with ⟨π, h0, htr, hbad⟩
    rcases exists_simple_trace_of_trace htr with ⟨k', hk'_lt, π', _, h0', htr', hlast'⟩
    refine ⟨k', Nat.le_sub_one_of_lt hk'_lt, ?_⟩
    exact preN_iff_exists_trace.mpr ⟨π', h0'.trans h0, htr', hlast'.symm ▸ hbad⟩
  · rintro ⟨j, _, hj⟩
    exact ⟨j, hj⟩

/-- **BMC Soundness & Strict-Card Completeness:** A finite transition system is safe iff no
counterexample of length `< Fintype.card S` exists. -/
theorem bmc_sound_and_complete_lt_card {S : Type u} [Fintype S] (TS : TransitionSystem S) :
    Safe TS ↔ ∀ k < Fintype.card S, ¬ BMC TS k := by
  constructor
  · intro hsafe k _ hbmc
    exact bmc_sound hbmc hsafe
  · intro hno s ⟨k, hpost⟩ hbad
    rcases postN_iff_exists_trace.mp hpost with ⟨π, h0, htr, hlast⟩
    rcases exists_simple_trace_of_trace htr with ⟨k', hk'_lt, π', _, h0', htr', hlast'⟩
    exact hno k' hk'_lt ⟨π', h0'.symm ▸ h0, htr', (hlast'.trans hlast).symm ▸ hbad⟩

/-- **BMC Soundness & Diameter Completeness (`≤ |S|`):** A finite transition system is safe iff
`¬ BMC TS k` holds for all `k ≤ Fintype.card S`. -/
theorem bmc_sound_and_complete_card {S : Type u} [Fintype S] (TS : TransitionSystem S) :
    Safe TS ↔ ∀ k ≤ Fintype.card S, ¬ BMC TS k := by
  constructor
  · intro hsafe k _ hbmc
    exact bmc_sound hbmc hsafe
  · intro hno
    exact (bmc_sound_and_complete_lt_card TS).mpr fun k hk => hno k (Nat.le_of_lt hk)

/-- Existence witness for the forward reachability diameter of a finite transition system. -/
theorem exists_forward_diameter_bound {S : Type u} [Fintype S] (TS : TransitionSystem S) :
    ∃ d : ℕ, ∀ s, Reachable TS s → ReachableWithin TS d s :=
  ⟨Fintype.card S - 1, fun s h => (reachable_iff_reachableWithin_card_sub_one TS s).mp h⟩

/-- Existence witness for the reverse (backward-error) diameter of a finite transition system. -/
theorem exists_reverse_diameter_bound {S : Type u} [Fintype S] (TS : TransitionSystem S) :
    ∃ d : ℕ, ∀ s, CanReachBad TS s → BackwardBadWithin TS d s :=
  ⟨Fintype.card S - 1, fun s h => (canReachBad_iff_backwardBadWithin_card_sub_one TS s).mp h⟩

/-- Forward reachability diameter: the least `d` such that every reachable state is reached within
`d` steps. -/
noncomputable def forwardDiameter {S : Type u} [Fintype S] (TS : TransitionSystem S) : ℕ := by
  classical
  exact Nat.find (exists_forward_diameter_bound TS)

/-- Reverse (backward-error) diameter: the least `d` such that every state that can reach `Bad`
reaches `Bad` within `d` steps. -/
noncomputable def reverseDiameter {S : Type u} [Fintype S] (TS : TransitionSystem S) : ℕ := by
  classical
  exact Nat.find (exists_reverse_diameter_bound TS)

/-- The forward diameter satisfies its defining reachability completeness property. -/
theorem forwardDiameter_spec {S : Type u} [Fintype S] (TS : TransitionSystem S) :
    ∀ s, Reachable TS s → ReachableWithin TS (forwardDiameter TS) s := by
  classical
  exact Nat.find_spec (exists_forward_diameter_bound TS)

/-- The reverse diameter satisfies its defining backward-error completeness property. -/
theorem reverseDiameter_spec {S : Type u} [Fintype S] (TS : TransitionSystem S) :
    ∀ s, CanReachBad TS s → BackwardBadWithin TS (reverseDiameter TS) s := by
  classical
  exact Nat.find_spec (exists_reverse_diameter_bound TS)

/-- The forward diameter of a finite transition system is at most `Fintype.card S - 1`. -/
theorem forwardDiameter_le_card_sub_one {S : Type u} [Fintype S] (TS : TransitionSystem S) :
    forwardDiameter TS ≤ Fintype.card S - 1 := by
  classical
  exact Nat.find_min' (exists_forward_diameter_bound TS)
    (fun s h => (reachable_iff_reachableWithin_card_sub_one TS s).mp h)

/-- Any depth `d` capturing all backward-bad states upper-bounds `reverseDiameter TS`. -/
theorem reverseDiameter_le_of_spec {S : Type u} [Fintype S] {TS : TransitionSystem S} {d : ℕ}
    (hd : ∀ s, CanReachBad TS s → BackwardBadWithin TS d s) :
    reverseDiameter TS ≤ d := by
  classical
  exact Nat.find_min' (exists_reverse_diameter_bound TS) hd

/-- The reverse diameter of a finite transition system is at most `Fintype.card S - 1`. -/
theorem reverseDiameter_le_card_sub_one {S : Type u} [Fintype S] (TS : TransitionSystem S) :
    reverseDiameter TS ≤ Fintype.card S - 1 :=
  reverseDiameter_le_of_spec
    (fun s h => (canReachBad_iff_backwardBadWithin_card_sub_one TS s).mp h)

/-- The reverse diameter is also bounded by `Fintype.card S`. -/
theorem reverseDiameter_le_card {S : Type u} [Fintype S] (TS : TransitionSystem S) :
    reverseDiameter TS ≤ Fintype.card S :=
  (reverseDiameter_le_card_sub_one TS).trans (Nat.sub_le _ _)

/-- **McMillan Prefix Relation `A(R)`:** Starting in `R` at step 0 and taking one transition to
frontier state `s₁`. -/
def PrefixRel {S : Type u} (TS : TransitionSystem S) (R : S → Prop) (s₀ s₁ : S) : Prop :=
  R s₀ ∧ TS.trans s₀ s₁

/-- **Exact-Step Suffix Formula `B_k^{exact}(s₁)`:** Taking exactly `k - 1` steps from frontier
state `s₁` to hit `TS.bad` (false when `k = 0`). -/
def ExactSuffix {S : Type u} (TS : TransitionSystem S) (k : ℕ) : S → Prop :=
  match k with
  | 0 => fun _ => False
  | m + 1 => PreN TS.trans m TS.bad

/-- **McMillan Cumulative Suffix Formula `B_k(s₁)`:** Taking at most `k - 1` steps from frontier
state `s₁` to hit `TS.bad` (false when `k = 0`). Corresponds to McMillan's (2003) suffix
conjunction `T(s₁, s₂) ∧ ... ∧ T(s_{k-1}, s_k) ∧ (Bad(s₁) ∨ ... ∨ Bad(s_k))`. -/
def CumSuffix {S : Type u} (TS : TransitionSystem S) (k : ℕ) : S → Prop :=
  match k with
  | 0 => fun _ => False
  | m + 1 => BackwardBadWithin TS m

/-- Satisfiability of the exact-step unrolling partition `A(R) ∧ B_k^{exact}`. -/
def ExactUnrollSat {S : Type u} (TS : TransitionSystem S) (k : ℕ) (R : S → Prop) : Prop :=
  ∃ s₀ s₁, PrefixRel TS R s₀ s₁ ∧ ExactSuffix TS k s₁

/-- Satisfiability of McMillan's bounded-unrolling partition `A(R) ∧ B_k`. -/
def UnrollSat {S : Type u} (TS : TransitionSystem S) (k : ℕ) (R : S → Prop) : Prop :=
  ∃ s₀ s₁, PrefixRel TS R s₀ s₁ ∧ CumSuffix TS k s₁

/-- Monotonicity of `BackwardBadWithin` in the depth bound. -/
theorem backwardBadWithin_mono {S : Type u} {TS : TransitionSystem S} {d₁ d₂ : ℕ}
    (h : d₁ ≤ d₂) : SubsetP (BackwardBadWithin TS d₁) (BackwardBadWithin TS d₂) := by
  intro s ⟨j, hj, hpre⟩
  exact ⟨j, hj.trans h, hpre⟩

/-- Monotonicity of `CumSuffix` in the unrolling depth `k`. -/
theorem cumSuffix_mono {S : Type u} {TS : TransitionSystem S} {k₁ k₂ : ℕ}
    (h : k₁ ≤ k₂) : SubsetP (CumSuffix TS k₁) (CumSuffix TS k₂) := by
  cases k₁ with
  | zero =>
    intro _ hf
    exact False.elim hf
  | succ m₁ =>
    cases k₂ with
    | zero => omega
    | succ m₂ =>
      exact backwardBadWithin_mono (Nat.le_of_succ_le_succ h)

/-- Every bad state belongs to `CumSuffix TS k` whenever `k ≥ 1`. -/
theorem bad_subset_cumSuffix {S : Type u} (TS : TransitionSystem S) {k : ℕ} (hk : 1 ≤ k) :
    SubsetP TS.bad (CumSuffix TS k) := by
  cases k with
  | zero => omega
  | succ m =>
    intro s hs
    exact ⟨0, Nat.zero_le m, hs⟩

/-- Every state in `CumSuffix TS k` belongs to `CanReachBad TS`. -/
theorem cumSuffix_subset_canReachBad {S : Type u} (TS : TransitionSystem S) (k : ℕ) :
    SubsetP (CumSuffix TS k) (CanReachBad TS) := by
  cases k with
  | zero =>
    intro _ hf
    exact False.elim hf
  | succ m =>
    intro s ⟨j, _, hj⟩
    exact ⟨j, hj⟩

/-- **Exact-Step `(A(R), B_k^{exact})` Characterization:** For `k ≥ 1`, `A(R) ∧ B_k^{exact}` is
satisfiable iff some state in `R` can reach `TS.bad` in exactly `k` steps. -/
theorem exactUnrollSat_iff_exists_preN {S : Type u} (TS : TransitionSystem S)
    {k : ℕ} (hk : 1 ≤ k) (R : S → Prop) :
    ExactUnrollSat TS k R ↔ ∃ s, R s ∧ PreN TS.trans k TS.bad s := by
  cases k with
  | zero => omega
  | succ m =>
    constructor
    · rintro ⟨s₀, s₁, ⟨hR, hstep⟩, hpre⟩
      exact ⟨s₀, hR, s₁, hstep, hpre⟩
    · rintro ⟨s₀, hR, s₁, hstep, hpre⟩
      exact ⟨s₀, s₁, ⟨hR, hstep⟩, hpre⟩

/-- At `R = TS.init`, exact-step unrolling `A(I) ∧ B_k^{exact}` is SAT iff `BMC TS k` holds. -/
theorem exactUnrollSat_init_iff_bmc {S : Type u} (TS : TransitionSystem S)
    {k : ℕ} (hk : 1 ≤ k) :
    ExactUnrollSat TS k TS.init ↔ BMC TS k := by
  rw [exactUnrollSat_iff_exists_preN TS hk TS.init, bmc_iff_exists_preN]

/-- **Cumulative `(A(R), B_k)` Characterization:** `A(R) ∧ B_k` is SAT iff `Post T R` intersects
`CumSuffix TS k`. -/
theorem unrollSat_iff_post_inter_cumSuffix {S : Type u} (TS : TransitionSystem S)
    (k : ℕ) (R : S → Prop) :
    UnrollSat TS k R ↔ ∃ s₁, Post TS.trans R s₁ ∧ CumSuffix TS k s₁ := by
  constructor
  · rintro ⟨s₀, s₁, ⟨hR, hstep⟩, hsuf⟩
    exact ⟨s₁, ⟨s₀, hR, hstep⟩, hsuf⟩
  · rintro ⟨s₁, ⟨s₀, hR, hstep⟩, hsuf⟩
    exact ⟨s₀, s₁, ⟨hR, hstep⟩, hsuf⟩

/-- **UNSAT Characterization of `A(R) ∧ B_k`:** `¬ UnrollSat TS k R` holds iff `Post T R` is
disjoint from `CumSuffix TS k`. -/
theorem not_unrollSat_iff_post_disjoint_cumSuffix {S : Type u} (TS : TransitionSystem S)
    (k : ℕ) (R : S → Prop) :
    ¬ UnrollSat TS k R ↔ DisjointP (Post TS.trans R) (CumSuffix TS k) := by
  rw [unrollSat_iff_post_inter_cumSuffix]
  constructor
  · intro h s₁ hp hsuf
    exact h ⟨s₁, hp, hsuf⟩
  · rintro h ⟨s₁, hp, hsuf⟩
    exact h s₁ hp hsuf

/-- For `k ≥ 1`, `UnrollSat TS k R` holds iff some state in `R` reaches `TS.bad` in `j` steps
with `1 ≤ j ≤ k`. -/
theorem unrollSat_iff_exists_preN {S : Type u} (TS : TransitionSystem S)
    {k : ℕ} (hk : 1 ≤ k) (R : S → Prop) :
    UnrollSat TS k R ↔ ∃ j, 1 ≤ j ∧ j ≤ k ∧ ∃ s, R s ∧ PreN TS.trans j TS.bad s := by
  cases k with
  | zero => omega
  | succ m =>
    constructor
    · rintro ⟨s₀, s₁, ⟨hR, hstep⟩, j, hj, hpre⟩
      exact ⟨j + 1, Nat.succ_le_succ (Nat.zero_le j), Nat.succ_le_succ hj, s₀, hR, s₁, hstep, hpre⟩
    · rintro ⟨j, hj1, hjk, s₀, hR, hpre⟩
      cases j with
      | zero => omega
      | succ j' =>
        rcases hpre with ⟨s₁, hstep, hpre'⟩
        exact ⟨s₀, s₁, ⟨hR, hstep⟩, j', Nat.le_of_succ_le_succ hjk, hpre'⟩

/-- At `R = TS.init`, McMillan's `A(I) ∧ B_k` is SAT iff `TS` admits a counterexample of length
`j` with `1 ≤ j ≤ k`. -/
theorem unrollSat_init_iff_bmc_range {S : Type u} (TS : TransitionSystem S)
    {k : ℕ} (hk : 1 ≤ k) :
    UnrollSat TS k TS.init ↔ ∃ j, 1 ≤ j ∧ j ≤ k ∧ BMC TS j := by
  rw [unrollSat_iff_exists_preN TS hk TS.init]
  constructor
  · rintro ⟨j, hj1, hjk, s, hinit, hpre⟩
    exact ⟨j, hj1, hjk, (bmc_iff_exists_preN TS j).mpr ⟨s, hinit, hpre⟩⟩
  · rintro ⟨j, hj1, hjk, hbmc⟩
    rcases (bmc_iff_exists_preN TS j).mp hbmc with ⟨s, hinit, hpre⟩
    exact ⟨j, hj1, hjk, s, hinit, hpre⟩

/-- If `TS.init` is disjoint from `TS.bad` (the `k = 0` check passes), then `A(I) ∧ B_k` is SAT
iff `BMCLe TS k` holds. -/
theorem unrollSat_init_iff_bmcLe {S : Type u} (TS : TransitionSystem S)
    {k : ℕ} (hk : 1 ≤ k) (h0 : DisjointP TS.init TS.bad) :
    UnrollSat TS k TS.init ↔ BMCLe TS k := by
  rw [unrollSat_init_iff_bmc_range TS hk]
  constructor
  · rintro ⟨j, _, hjk, hbmc⟩
    exact ⟨j, hjk, hbmc⟩
  · rintro ⟨j, hjk, hbmc⟩
    cases j with
    | zero =>
      rcases (bmc_iff_exists_preN TS 0).mp hbmc with ⟨s, hinit, hbad⟩
      exact False.elim (h0 s hinit hbad)
    | succ j' =>
      exact ⟨j' + 1, Nat.succ_le_succ (Nat.zero_le j'), hjk, hbmc⟩

/-- **Reverse-Diameter Capture Lemma:** Once the unrolling depth satisfies
`k ≥ reverseDiameter TS + 1`, `CumSuffix TS k` captures EVERY state that can ever reach `Bad`. -/
theorem cumSuffix_iff_canReachBad_of_ge_reverseDiameter {S : Type u} [Fintype S]
    (TS : TransitionSystem S) {k : ℕ} (hk : reverseDiameter TS + 1 ≤ k) (s : S) :
    CumSuffix TS k s ↔ CanReachBad TS s := by
  constructor
  · exact cumSuffix_subset_canReachBad TS k s
  · intro hcan
    cases k with
    | zero => omega
    | succ m =>
      have hm : reverseDiameter TS ≤ m := Nat.le_of_succ_le_succ hk
      exact backwardBadWithin_mono hm s (reverseDiameter_spec TS s hcan)

/-- **Cardinality Reverse-Diameter Capture Corollary:** Whenever `k ≥ max 1 (Fintype.card S)`,
`CumSuffix TS k` captures EVERY state that can ever reach `Bad`. -/
theorem cumSuffix_iff_canReachBad_of_ge_card {S : Type u} [Fintype S]
    (TS : TransitionSystem S) {k : ℕ} (hk : max 1 (Fintype.card S) ≤ k) (s : S) :
    CumSuffix TS k s ↔ CanReachBad TS s := by
  have hpos : 1 ≤ Fintype.card S := Fintype.card_pos_iff.mpr ⟨s⟩
  have hrev : reverseDiameter TS + 1 ≤ Fintype.card S := by
    have hle := reverseDiameter_le_card_sub_one TS
    omega
  exact cumSuffix_iff_canReachBad_of_ge_reverseDiameter TS
    (hrev.trans ((le_max_right 1 _).trans hk)) s

/-- Backward-cone step recurrence: `BackwardBadWithin TS (m + 1)` equals
`BackwardBadWithin TS m ∪ Pre TS.trans (BackwardBadWithin TS m)`. -/
theorem backwardBadWithin_succ_iff {S : Type u} (TS : TransitionSystem S) (m : ℕ) (s : S) :
    BackwardBadWithin TS (m + 1) s ↔
      BackwardBadWithin TS m s ∨ Pre TS.trans (BackwardBadWithin TS m) s := by
  constructor
  · rintro ⟨j, hj, hpre⟩
    cases j with
    | zero => exact Or.inl ⟨0, Nat.zero_le m, hpre⟩
    | succ j' =>
      rcases hpre with ⟨t, hst, ht⟩
      exact Or.inr ⟨t, hst, j', Nat.le_of_succ_le_succ hj, ht⟩
  · rintro (⟨j, hj, hpre⟩ | ⟨t, hst, j, hj, ht⟩)
    · exact ⟨j, hj.trans (Nat.le_succ m), hpre⟩
    · exact ⟨j + 1, Nat.succ_le_succ hj, t, hst, ht⟩

end PNP.McMillan03BoundedUnrollCore
