/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Find
import Mathlib.Order.Monotone.Basic

/-!
# Behaviors, Stuttering-Invariant Actions, and Stuttering Equivalence (Lamport 1994 TLA Core)

This module formalizes the semantic foundation of Leslie Lamport's Temporal Logic of Actions
(*"The temporal logic of actions"*, *ACM Transactions on Programming Languages and Systems*
**16**(3):872–923, May 1994, `doi:10.1145/177492.177726`), together with the stuttering-equivalence
framework used across Lamport (1994, 2002 *Specifying Systems*) and Abadi & Lamport (1991, 1995).

## Contents

1. **Behaviors, State Predicates, Actions, and Stuttering Brackets (`[A]_f`, `⟨A⟩_f`, `ENABLED A`):**
   - Infinite behaviors `Behavior S := ℕ → S`, suffixes `suffix σ k`, state predicates
     `StatePred S := S → Prop`, binary actions `Action S := S → S → Prop`, and temporal properties
     `TemporalProp S := Behavior S → Prop`.
   - Stuttering steps `stutterAction A f s t := A s t ∨ f t = f s` (`[A]_f`), non-stuttering steps
     `angleAction A f s t := A s t ∧ f t ≠ f s` (`⟨A⟩_f`), and enabledness
     `Enabled A s := ∃ t, A s t`.
   - Exact De Morgan dualities (`not_stutterAction_iff_angleAction_not`,
     `not_angleAction_iff_stutterAction_not`), monotonicity, and composition lemmas.
2. **Semantic Temporal Operators (`□`, `◇`, `□◇`, `◇□`, `↝`, `□[A]_f`, `◇⟨A⟩_f`):**
   - `Always`, `Eventually`, `InfOften`, `EvAlways`, `LeadsTo`, `BoxAction`, and `DiaAction`,
     together with full S4/K/duality laws and `¬□[A]_f ↔ ◇⟨¬A⟩_f`.
3. **Stuttering Maps, Canonical Stutter-Free Reduction, and Stuttering Equivalence:**
   - `StutterMap r`: monotone surjective step-0/1 index maps on `ℕ` (`r 0 = 0`,
     `r (n + 1) = r n ∨ r (n + 1) = r n + 1`, unbounded), closed under identity and composition.
   - `StutterExt σ τ`: `σ` is obtained from `τ` by duplicating states via a `StutterMap`.
   - `changeIdx σ` and `stutterFree σ`: canonical stutter-free reduction collapsing every finite
     stuttering plateau while preserving infinite trailing plateaus.
   - `StutterEquiv σ τ := stutterFree σ = stutterFree τ`, proved to be an equivalence relation,
     functorial under pointwise state maps (`stutterEquiv_map`), and equivalent to the existence of
     a common stutter-free base (`stutterEquiv_iff_common_base`).
4. **Stuttering Invariance Closure (`StutterInv`):**
   - Equivalence `stutterInv_iff_stutterExt`.
   - Proofs that `liftPred` (`Init`), `BoxAction` (`□[A]_f`), `DiaAction` (`◇⟨A⟩_f`), Boolean
     connectives (`¬`, `∧`, `∨`, `→`, `↔`), `Always` (`□`), `Eventually` (`◇`), `InfOften` (`□◇`),
     `EvAlways` (`◇□`), `LeadsTo` (`↝`), and stuttering-closed existential hiding `Hiding` (`∃_x`)
     all preserve `StutterInv`.

## Prior-Art Credit & Scope Notes

- **Foundations & Prior Mechanizations:** TLA and stuttering invariance were introduced by Leslie
  Lamport (TOPLAS 1994, `doi:10.1145/177492.177726`; *Specifying Systems*, 2002), building on
  Abadi & Lamport's refinement mappings (TCS 1991) and specification composition (TOPLAS 1995).
  Prior interactive-prover formalizations include Stephan Merz's Isabelle/HOL `HOL-TLA` library
  as well as Coq and Lean mechanizations of TLA and linear-time stuttering equivalence.
- **Classicality:** `changeIdx` and `stutterFree` use `Classical.dec` and `Nat.find` so that
  `StutterEquiv` applies uniformly to arbitrary state types `S : Type u` without requiring
  `DecidableEq S`.
-/

namespace PNP.Lamport94ActionStutterCore

universe u v w

/-! ## Section 1: Behaviors, State Predicates, Actions, and Stuttering Brackets -/

/-- An infinite behavior over state type `S`: a sequence of states indexed by `ℕ`. -/
abbrev Behavior (S : Type u) : Type u := ℕ → S

/-- A state predicate on `S` (Lamport §2.1). -/
abbrev StatePred (S : Type u) : Type u := S → Prop

/-- A TLA action on `S`: a binary relation between pre-states and post-states (Lamport §2.2). -/
abbrev Action (S : Type u) : Type u := S → S → Prop

/-- A semantic temporal property on infinite behaviors over `S`. -/
abbrev TemporalProp (S : Type u) : Type u := Behavior S → Prop

/-- The `k`-th suffix of a behavior `σ`, shifting all indices forward by `k`. -/
def suffix {S : Type u} (σ : Behavior S) (k : ℕ) : Behavior S :=
  fun n => σ (n + k)

/-- Shifting by `0` leaves a behavior unchanged. -/
@[simp] theorem suffix_zero {S : Type u} (σ : Behavior S) : suffix σ 0 = σ := by
  funext n
  simp [suffix]

/-- Shifting by `k` and then `j` is the same as shifting by `j + k`. -/
@[simp] theorem suffix_suffix {S : Type u} (σ : Behavior S) (k j : ℕ) :
    suffix (suffix σ k) j = suffix σ (j + k) := by
  funext n
  simp [suffix, Nat.add_assoc]

/-- Evaluates a state predicate `P` at the initial state `σ 0` of a behavior `σ`. -/
def liftPred {S : Type u} (P : StatePred S) : TemporalProp S :=
  fun σ => P (σ 0)

/-- The primed state predicate `P'` viewed as an action asserting `P` on the post-state. -/
def primePred {S : Type u} (P : StatePred S) : Action S :=
  fun _ t => P t

/-- Evaluates an action `A` on the initial step `(σ 0, σ 1)` of a behavior `σ`. -/
def actionStep {S : Type u} (A : Action S) : TemporalProp S :=
  fun σ => A (σ 0) (σ 1)

/-- Lamport's stuttering-bracketed action `[A]_f`: either `A s t` holds or `f` is unchanged. -/
def stutterAction {S : Type u} {V : Type v} (A : Action S) (f : S → V) : Action S :=
  fun s t => A s t ∨ f t = f s

/-- Lamport's non-stuttering angle action `⟨A⟩_f`: `A s t` holds and `f` strictly changes. -/
def angleAction {S : Type u} {V : Type v} (A : Action S) (f : S → V) : Action S :=
  fun s t => A s t ∧ f t ≠ f s

/-- `ENABLED A` (Lamport §4.2): a state `s` satisfies `Enabled A` iff some post-state `t`
satisfies `A s t`. -/
def Enabled {S : Type u} (A : Action S) : StatePred S :=
  fun s => ∃ t, A s t

/-- Every stuttering-bracketed action `[A]_f` is reflexive (allows state stuttering). -/
theorem stutterAction_refl {S : Type u} {V : Type v} (A : Action S) (f : S → V) (s : S) :
    stutterAction A f s s :=
  Or.inr rfl

/-- No non-stuttering angle action `⟨A⟩_f` can hold on a self-transition `(s, s)`. -/
theorem not_angleAction_refl {S : Type u} {V : Type v} (A : Action S) (f : S → V) (s : S) :
    ¬ angleAction A f s s :=
  fun h => h.2 rfl

/-- Any transition preserving `f` satisfies `[A]_f`. -/
theorem stutterAction_of_eq {S : Type u} {V : Type v} {A : Action S} {f : S → V} {s t : S}
    (h : f t = f s) : stutterAction A f s t :=
  Or.inr h

/-- Monotonicity of `[A]_f` in the underlying action `A`. -/
theorem stutterAction_mono {S : Type u} {V : Type v} {A B : Action S} {f : S → V}
    (hAB : ∀ s t, A s t → B s t) {s t : S} (h : stutterAction A f s t) :
    stutterAction B f s t :=
  h.elim (fun hA => Or.inl (hAB s t hA)) Or.inr

/-- Monotonicity of `⟨A⟩_f` in the underlying action `A`. -/
theorem angleAction_mono {S : Type u} {V : Type v} {A B : Action S} {f : S → V}
    (hAB : ∀ s t, A s t → B s t) {s t : S} (h : angleAction A f s t) :
    angleAction B f s t :=
  ⟨hAB s t h.1, h.2⟩

/-- Every non-stuttering step `⟨A⟩_f` is in particular a stuttering-bracketed step `[A]_f`. -/
theorem angleAction_imp_stutterAction {S : Type u} {V : Type v} {A : Action S} {f : S → V}
    {s t : S} (h : angleAction A f s t) : stutterAction A f s t :=
  Or.inl h.1

/-- De Morgan duality `¬[A]_f ↔ ⟨¬A⟩_f` (Lamport §2.3). -/
theorem not_stutterAction_iff_angleAction_not {S : Type u} {V : Type v}
    (A : Action S) (f : S → V) (s t : S) :
    ¬ stutterAction A f s t ↔ angleAction (fun a b => ¬ A a b) f s t := by
  simp [stutterAction, angleAction]

/-- De Morgan duality `¬⟨A⟩_f ↔ [¬A]_f` (Lamport §2.3). -/
theorem not_angleAction_iff_stutterAction_not {S : Type u} {V : Type v}
    (A : Action S) (f : S → V) (s t : S) :
    ¬ angleAction A f s t ↔ stutterAction (fun a b => ¬ A a b) f s t := by
  constructor
  · intro h
    by_cases hA : A s t
    · right
      exact Classical.byContradiction fun hne => h ⟨hA, hne⟩
    · exact Or.inl hA
  · rintro (hnA | heq) ⟨hA, hne⟩
    · exact hnA hA
    · exact hne heq

/-- Conjoining a non-stuttering step `⟨A⟩_f` with `[N]_f` yields `⟨N ∧ A⟩_f`. -/
theorem stutterAction_and_angleAction {S : Type u} {V : Type v} {N A : Action S} {f : S → V}
    {s t : S} (hN : stutterAction N f s t) (hA : angleAction A f s t) :
    angleAction (fun a b => N a b ∧ A a b) f s t := by
  rcases hN with hN | heq
  · exact ⟨⟨hN, hA.1⟩, hA.2⟩
  · exact False.elim (hA.2 heq)

/-- Monotonicity of `Enabled` in the underlying action. -/
theorem enabled_mono {S : Type u} {A B : Action S} (hAB : ∀ s t, A s t → B s t) {s : S}
    (h : Enabled A s) : Enabled B s :=
  let ⟨t, ht⟩ := h
  ⟨t, hAB s t ht⟩

/-- Pullback identity for `[A]_w` under a state mapping `g : S₁ → S₂`. -/
theorem stutterAction_comp {S₁ : Type u} {S₂ : Type v} {V : Type w}
    (A : Action S₂) (w : S₂ → V) (g : S₁ → S₂) (s t : S₁) :
    stutterAction (fun a b => A (g a) (g b)) (w ∘ g) s t ↔ stutterAction A w (g s) (g t) :=
  Iff.rfl

/-- Pullback identity for `⟨A⟩_w` under a state mapping `g : S₁ → S₂`. -/
theorem angleAction_comp {S₁ : Type u} {S₂ : Type v} {V : Type w}
    (A : Action S₂) (w : S₂ → V) (g : S₁ → S₂) (s t : S₁) :
    angleAction (fun a b => A (g a) (g b)) (w ∘ g) s t ↔ angleAction A w (g s) (g t) :=
  Iff.rfl

/-! ## Section 2: Semantic Temporal Operators and Algebraic Laws -/

/-- Pointwise temporal negation `¬P`. -/
def TNot {S : Type u} (P : TemporalProp S) : TemporalProp S := fun σ => ¬ P σ

/-- Pointwise temporal conjunction `P ∧ Q`. -/
def TAnd {S : Type u} (P Q : TemporalProp S) : TemporalProp S := fun σ => P σ ∧ Q σ

/-- Pointwise temporal disjunction `P ∨ Q`. -/
def TOr {S : Type u} (P Q : TemporalProp S) : TemporalProp S := fun σ => P σ ∨ Q σ

/-- Pointwise temporal implication `P → Q`. -/
def TImp {S : Type u} (P Q : TemporalProp S) : TemporalProp S := fun σ => P σ → Q σ

/-- Pointwise temporal biconditional `P ↔ Q`. -/
def TIff {S : Type u} (P Q : TemporalProp S) : TemporalProp S := fun σ => P σ ↔ Q σ

/-- Linear-time "Always" operator `□P`: `P` holds on every suffix of `σ`. -/
def Always {S : Type u} (P : TemporalProp S) : TemporalProp S :=
  fun σ => ∀ k : ℕ, P (suffix σ k)

/-- Linear-time "Eventually" operator `◇P`: `P` holds on some suffix of `σ`. -/
def Eventually {S : Type u} (P : TemporalProp S) : TemporalProp S :=
  fun σ => ∃ k : ℕ, P (suffix σ k)

/-- "Infinitely Often" operator `□◇P := Always (Eventually P)`. -/
def InfOften {S : Type u} (P : TemporalProp S) : TemporalProp S :=
  Always (Eventually P)

/-- "Eventually Always" operator `◇□P := Eventually (Always P)`. -/
def EvAlways {S : Type u} (P : TemporalProp S) : TemporalProp S :=
  Eventually (Always P)

/-- Lamport's leads-to operator `P ↝ Q := □(P → ◇Q)`. -/
def LeadsTo {S : Type u} (P Q : TemporalProp S) : TemporalProp S :=
  Always (TImp P (Eventually Q))

/-- Boxed stuttering action `□[A]_f`: every consecutive step of `σ` satisfies `[A]_f`. -/
def BoxAction {S : Type u} {V : Type v} (A : Action S) (f : S → V) : TemporalProp S :=
  Always (actionStep (stutterAction A f))

/-- Eventually a non-stuttering step `◇⟨A⟩_f`: some consecutive step of `σ` satisfies `⟨A⟩_f`. -/
def DiaAction {S : Type u} {V : Type v} (A : Action S) (f : S → V) : TemporalProp S :=
  Eventually (actionStep (angleAction A f))

/-- Unfolded characterization of `BoxAction A f σ`. -/
theorem boxAction_iff {S : Type u} {V : Type v} (A : Action S) (f : S → V) (σ : Behavior S) :
    BoxAction A f σ ↔ ∀ k : ℕ, stutterAction A f (σ k) (σ (k + 1)) := by
  constructor
  · intro h k
    simpa [BoxAction, Always, actionStep, suffix, Nat.add_comm] using h k
  · intro h k
    simpa [BoxAction, Always, actionStep, suffix, Nat.add_comm] using h k

/-- Unfolded characterization of `DiaAction A f σ`. -/
theorem diaAction_iff {S : Type u} {V : Type v} (A : Action S) (f : S → V) (σ : Behavior S) :
    DiaAction A f σ ↔ ∃ k : ℕ, angleAction A f (σ k) (σ (k + 1)) := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by simpa [actionStep, suffix, Nat.add_comm] using hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by simpa [actionStep, suffix, Nat.add_comm] using hk⟩

/-- Reflexivity of `□`: `□P σ → P σ`. -/
theorem always_imp_self {S : Type u} {P : TemporalProp S} {σ : Behavior S}
    (h : Always P σ) : P σ := by
  simpa using h 0

/-- Idempotence of `□`: `□□P σ ↔ □P σ`. -/
theorem always_idem {S : Type u} (P : TemporalProp S) (σ : Behavior S) :
    Always (Always P) σ ↔ Always P σ := by
  constructor
  · intro h k
    exact always_imp_self (h k)
  · intro h k j
    rw [suffix_suffix]
    exact h (j + k)

/-- Distribution of `□` over conjunction: `□(P ∧ Q) σ ↔ □P σ ∧ □Q σ`. -/
theorem always_and {S : Type u} (P Q : TemporalProp S) (σ : Behavior S) :
    Always (TAnd P Q) σ ↔ Always P σ ∧ Always Q σ := by
  constructor
  · intro h
    exact ⟨fun k => (h k).1, fun k => (h k).2⟩
  · rintro ⟨hP, hQ⟩ k
    exact ⟨hP k, hQ k⟩

/-- Monotonicity of `□` under entailment. -/
theorem always_mono {S : Type u} {P Q : TemporalProp S}
    (hPQ : ∀ τ, P τ → Q τ) {σ : Behavior S} (hP : Always P σ) : Always Q σ :=
  fun k => hPQ (suffix σ k) (hP k)

/-- Modal `K` distribution for `□`: `□(P → Q) → □P → □Q`. -/
theorem always_K {S : Type u} {P Q : TemporalProp S} {σ : Behavior S}
    (hImp : Always (TImp P Q) σ) (hP : Always P σ) : Always Q σ :=
  fun k => hImp k (hP k)

/-- Introduction of `◇`: `P σ → ◇P σ`. -/
theorem self_imp_eventually {S : Type u} {P : TemporalProp S} {σ : Behavior S}
    (h : P σ) : Eventually P σ :=
  ⟨0, by simpa using h⟩

/-- Idempotence of `◇`: `◇◇P σ ↔ ◇P σ`. -/
theorem eventually_idem {S : Type u} (P : TemporalProp S) (σ : Behavior S) :
    Eventually (Eventually P) σ ↔ Eventually P σ := by
  constructor
  · rintro ⟨k, j, hkj⟩
    rw [suffix_suffix] at hkj
    exact ⟨j + k, hkj⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, 0, by simpa using hk⟩

/-- Distribution of `◇` over disjunction: `◇(P ∨ Q) σ ↔ ◇P σ ∨ ◇Q σ`. -/
theorem eventually_or {S : Type u} (P Q : TemporalProp S) (σ : Behavior S) :
    Eventually (TOr P Q) σ ↔ Eventually P σ ∨ Eventually Q σ := by
  constructor
  · rintro ⟨k, hP | hQ⟩
    · exact Or.inl ⟨k, hP⟩
    · exact Or.inr ⟨k, hQ⟩
  · rintro (⟨k, hP⟩ | ⟨k, hQ⟩)
    · exact ⟨k, Or.inl hP⟩
    · exact ⟨k, Or.inr hQ⟩

/-- Monotonicity of `◇` under entailment. -/
theorem eventually_mono {S : Type u} {P Q : TemporalProp S}
    (hPQ : ∀ τ, P τ → Q τ) {σ : Behavior S} (hP : Eventually P σ) : Eventually Q σ :=
  let ⟨k, hk⟩ := hP
  ⟨k, hPQ (suffix σ k) hk⟩

/-- Classical duality `¬□P σ ↔ ◇(¬P) σ`. -/
theorem not_always_iff_eventually_not {S : Type u} (P : TemporalProp S) (σ : Behavior S) :
    ¬ Always P σ ↔ Eventually (TNot P) σ := by
  simp [Always, Eventually, TNot]

/-- Classical duality `¬◇P σ ↔ □(¬P) σ`. -/
theorem not_eventually_iff_always_not {S : Type u} (P : TemporalProp S) (σ : Behavior S) :
    ¬ Eventually P σ ↔ Always (TNot P) σ := by
  simp [Always, Eventually, TNot]

/-- Exact TLA action duality `¬□[A]_f σ ↔ ◇⟨¬A⟩_f σ`. -/
theorem not_boxAction_iff_diaAction_not {S : Type u} {V : Type v}
    (A : Action S) (f : S → V) (σ : Behavior S) :
    ¬ BoxAction A f σ ↔ DiaAction (fun s t => ¬ A s t) f σ := by
  rw [boxAction_iff, diaAction_iff, Classical.not_forall]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, (not_stutterAction_iff_angleAction_not A f _ _).mp hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, (not_stutterAction_iff_angleAction_not A f _ _).mpr hk⟩

/-- Exact TLA action duality `¬◇⟨A⟩_f σ ↔ □[¬A]_f σ`. -/
theorem not_diaAction_iff_boxAction_not {S : Type u} {V : Type v}
    (A : Action S) (f : S → V) (σ : Behavior S) :
    ¬ DiaAction A f σ ↔ BoxAction (fun s t => ¬ A s t) f σ := by
  rw [diaAction_iff, boxAction_iff, not_exists]
  constructor
  · intro h k
    exact (not_angleAction_iff_stutterAction_not A f _ _).mp (h k)
  · intro h k
    exact (not_angleAction_iff_stutterAction_not A f _ _).mpr (h k)

/-- Unfolded index characterization of `□◇P`: for every `n`, some `k ≥ n` satisfies `P (suffix σ k)`. -/
theorem infOften_iff {S : Type u} (P : TemporalProp S) (σ : Behavior S) :
    InfOften P σ ↔ ∀ n : ℕ, ∃ k : ℕ, n ≤ k ∧ P (suffix σ k) := by
  constructor
  · intro h n
    obtain ⟨j, hj⟩ := h n
    rw [suffix_suffix] at hj
    exact ⟨j + n, Nat.le_add_left n j, hj⟩
  · intro h n
    obtain ⟨k, hnk, hk⟩ := h n
    refine ⟨k - n, ?_⟩
    rw [suffix_suffix, Nat.sub_add_cancel hnk]
    exact hk

/-- Unfolded index characterization of `◇□P`: from some `n` onward, every `k ≥ n` satisfies `P`. -/
theorem evAlways_iff {S : Type u} (P : TemporalProp S) (σ : Behavior S) :
    EvAlways P σ ↔ ∃ n : ℕ, ∀ k : ℕ, n ≤ k → P (suffix σ k) := by
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, fun k hnk => ?_⟩
    have h := hn (k - n)
    rw [suffix_suffix, Nat.sub_add_cancel hnk] at h
    exact h
  · rintro ⟨n, hn⟩
    refine ⟨n, fun j => ?_⟩
    rw [suffix_suffix]
    exact hn (j + n) (Nat.le_add_left n j)

/-- Classical duality `¬□◇P σ ↔ ◇□(¬P) σ`. -/
theorem not_infOften_iff_evAlways_not {S : Type u} (P : TemporalProp S) (σ : Behavior S) :
    ¬ InfOften P σ ↔ EvAlways (TNot P) σ := by
  rw [InfOften, EvAlways, not_always_iff_eventually_not]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, (not_eventually_iff_always_not P (suffix σ k)).mp hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, (not_eventually_iff_always_not P (suffix σ k)).mpr hk⟩

/-- Classical duality `¬◇□P σ ↔ □◇(¬P) σ`. -/
theorem not_evAlways_iff_infOften_not {S : Type u} (P : TemporalProp S) (σ : Behavior S) :
    ¬ EvAlways P σ ↔ InfOften (TNot P) σ := by
  rw [EvAlways, InfOften, not_eventually_iff_always_not]
  constructor
  · intro h k
    exact (not_always_iff_eventually_not P (suffix σ k)).mp (h k)
  · intro h k
    exact (not_always_iff_eventually_not P (suffix σ k)).mpr (h k)

/-- `◇□P` implies `□◇P`. -/
theorem evAlways_imp_infOften {S : Type u} {P : TemporalProp S} {σ : Behavior S}
    (h : EvAlways P σ) : InfOften P σ := by
  rw [evAlways_iff] at h
  rw [infOften_iff]
  obtain ⟨n, hn⟩ := h
  intro m
  exact ⟨max m n, le_max_left m n, hn (max m n) (le_max_right m n)⟩

/-- `□◇P ∧ ◇□Q` implies `□◇(P ∧ Q)`. -/
theorem infOften_and_evAlways {S : Type u} {P Q : TemporalProp S} {σ : Behavior S}
    (hP : InfOften P σ) (hQ : EvAlways Q σ) : InfOften (TAnd P Q) σ := by
  rw [infOften_iff] at hP ⊢
  rw [evAlways_iff] at hQ
  obtain ⟨m, hm⟩ := hQ
  intro n
  obtain ⟨k, hkm, hkP⟩ := hP (max n m)
  exact ⟨k, le_trans (le_max_left n m) hkm, hkP, hm k (le_trans (le_max_right n m) hkm)⟩

/-- `◇□(P ∧ Q) σ ↔ ◇□P σ ∧ ◇□Q σ` (Lamport Fig. 5 `STL6`). -/
theorem evAlways_and {S : Type u} (P Q : TemporalProp S) (σ : Behavior S) :
    EvAlways (TAnd P Q) σ ↔ EvAlways P σ ∧ EvAlways Q σ := by
  simp only [evAlways_iff, TAnd]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨⟨n, fun k hnk => (hn k hnk).1⟩, ⟨n, fun k hnk => (hn k hnk).2⟩⟩
  · rintro ⟨⟨n₁, h₁⟩, ⟨n₂, h₂⟩⟩
    exact ⟨max n₁ n₂, fun k hk =>
      ⟨h₁ k (le_trans (le_max_left n₁ n₂) hk), h₂ k (le_trans (le_max_right n₁ n₂) hk)⟩⟩

/-- `□(◇⟨A⟩_f)` is identical to `□◇(actionStep ⟨A⟩_f)`. -/
theorem always_diaAction_iff_infOften {S : Type u} {V : Type v}
    (A : Action S) (f : S → V) (σ : Behavior S) :
    Always (DiaAction A f) σ ↔ InfOften (actionStep (angleAction A f)) σ :=
  Iff.rfl

/-! ## Section 3: Stuttering Maps, Canonical Stutter-Free Reduction, and Stuttering Equivalence -/

/-- A stuttering index map `r : ℕ → ℕ` starts at `0`, advances by `0` or `1` at each step, and
grows without bound. These three axioms imply monotonicity and surjectivity onto `ℕ`. -/
structure StutterMap (r : ℕ → ℕ) : Prop where
  -- Starts at index `0`.
  zero : r 0 = 0
  -- Each step either stutters (`r (n + 1) = r n`) or advances by `1` (`r (n + 1) = r n + 1`).
  step : ∀ n, r (n + 1) = r n ∨ r (n + 1) = r n + 1
  -- Reaches arbitrarily large target indices.
  unbounded : ∀ m, ∃ n, m ≤ r n

/-- Every `StutterMap` is monotone. -/
theorem StutterMap.monotone {r : ℕ → ℕ} (hr : StutterMap r) : Monotone r := by
  refine monotone_nat_of_le_succ fun n => ?_
  rcases hr.step n with h | h <;> omega

/-- Discrete intermediate value property: if `r a ≤ m ≤ r b`, then `r` attains `m` in `[a, b]`. -/
theorem StutterMap.exists_eq_between {r : ℕ → ℕ} (hr : StutterMap r)
    {a b m : ℕ} (hab : a ≤ b) (hlo : r a ≤ m) (hhi : m ≤ r b) :
    ∃ n, a ≤ n ∧ n ≤ b ∧ r n = m := by
  induction b with
  | zero =>
    have ha : a = 0 := Nat.le_zero.mp hab
    subst ha
    exact ⟨0, le_rfl, le_rfl, le_antisymm hlo hhi⟩
  | succ b ih =>
    by_cases hmb : m = r (b + 1)
    · exact ⟨b + 1, hab, le_rfl, hmb.symm⟩
    · have hlt : m < r (b + 1) := lt_of_le_of_ne hhi hmb
      have hmb_le : m ≤ r b := by
        rcases hr.step b with h | h <;> omega
      have hab' : a ≤ b := by
        by_contra hgt
        have ha_eq : a = b + 1 := by omega
        subst ha_eq
        omega
      obtain ⟨n, han, hnb, hrn⟩ := ih hab' hmb_le
      exact ⟨n, han, Nat.le_succ_of_le hnb, hrn⟩

/-- Every `StutterMap` is surjective onto `ℕ`. -/
theorem StutterMap.surjective {r : ℕ → ℕ} (hr : StutterMap r) : Function.Surjective r := by
  intro m
  obtain ⟨b, hb⟩ := hr.unbounded m
  obtain ⟨n, _, _, hrn⟩ := hr.exists_eq_between (Nat.zero_le b) (by rw [hr.zero]; exact Nat.zero_le m) hb
  exact ⟨n, hrn⟩

/-- Every transition `m → m + 1` in the target of a `StutterMap` is witnessed by an adjacent
index step `r n = m` and `r (n + 1) = m + 1`. -/
theorem StutterMap.exists_jump {r : ℕ → ℕ} (hr : StutterMap r) (m : ℕ) :
    ∃ n, r n = m ∧ r (n + 1) = m + 1 := by
  classical
  have hex : ∃ k, r k = m + 1 := hr.surjective (m + 1)
  let k := Nat.find hex
  have hk : r k = m + 1 := Nat.find_spec hex
  have hk_pos : 0 < k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    rw [hk0, hr.zero] at hk
    omega
  refine ⟨k - 1, ?_, ?_⟩
  · have hlt : k - 1 < k := by omega
    have hne : r (k - 1) ≠ m + 1 := Nat.find_min hex hlt
    have hstep := hr.step (k - 1)
    rw [Nat.sub_add_cancel hk_pos, hk] at hstep
    rcases hstep with h | h
    · exact False.elim (hne h.symm)
    · omega
  · rw [Nat.sub_add_cancel hk_pos]
    exact hk

/-- The identity map on `ℕ` is a `StutterMap`. -/
theorem stutterMap_id : StutterMap id :=
  ⟨rfl, fun _ => Or.inr rfl, fun m => ⟨m, le_rfl⟩⟩

/-- Composition of two `StutterMap`s is a `StutterMap`. -/
theorem StutterMap.comp {r₁ r₂ : ℕ → ℕ} (h₁ : StutterMap r₁) (h₂ : StutterMap r₂) :
    StutterMap (r₁ ∘ r₂) where
  zero := by simp [Function.comp, h₂.zero, h₁.zero]
  step n := by
    simp only [Function.comp]
    rcases h₂.step n with h | h
    · left; rw [h]
    · rw [h]; exact h₁.step (r₂ n)
  unbounded m := by
    obtain ⟨k, hk⟩ := h₁.unbounded m
    obtain ⟨n, hn⟩ := h₂.unbounded k
    exact ⟨n, le_trans hk (h₁.monotone hn)⟩

/-- Shifting a `StutterMap` at offset `k` yields a `StutterMap` for `suffix σ k`. -/
theorem StutterMap.shift {r : ℕ → ℕ} (hr : StutterMap r) (k : ℕ) :
    StutterMap (fun n => r (n + k) - r k) where
  zero := by simp
  step n := by
    have hle : r k ≤ r (n + k) := hr.monotone (Nat.le_add_left k n)
    have hstep := hr.step (n + k)
    have heq : n + 1 + k = n + k + 1 := by omega
    rw [heq]
    rcases hstep with h | h <;> omega
  unbounded m := by
    obtain ⟨n, hn⟩ := hr.unbounded (r k + m)
    by_cases hnk : k ≤ n
    · refine ⟨n - k, ?_⟩
      rw [Nat.sub_add_cancel hnk]
      omega
    · have hle : r n ≤ r k := hr.monotone (by omega)
      refine ⟨0, ?_⟩
      omega

/-- `StutterExt σ τ` states that `σ` is a stuttering expansion of `τ` via some `StutterMap r`. -/
def StutterExt {S : Type u} (σ τ : Behavior S) : Prop :=
  ∃ r : ℕ → ℕ, StutterMap r ∧ ∀ n, σ n = τ (r n)

/-- Every behavior is a stuttering expansion of itself. -/
theorem stutterExt_refl {S : Type u} (σ : Behavior S) : StutterExt σ σ :=
  ⟨id, stutterMap_id, fun _ => rfl⟩

/-- `StutterExt` is transitive. -/
theorem stutterExt_trans {S : Type u} {σ τ ρ : Behavior S}
    (h₁ : StutterExt σ τ) (h₂ : StutterExt τ ρ) : StutterExt σ ρ := by
  obtain ⟨r₁, hr₁, hστ⟩ := h₁
  obtain ⟨r₂, hr₂, hτρ⟩ := h₂
  exact ⟨r₂ ∘ r₁, hr₂.comp hr₁, fun n => by rw [hστ n, hτρ (r₁ n)]; rfl⟩

/-- `StutterExt` is preserved under pointwise state functions `f : S₁ → S₂`. -/
theorem stutterExt_map {S₁ : Type u} {S₂ : Type v} (f : S₁ → S₂) {σ τ : Behavior S₁}
    (h : StutterExt σ τ) : StutterExt (fun n => f (σ n)) (fun n => f (τ n)) := by
  obtain ⟨r, hr, heq⟩ := h
  exact ⟨r, hr, fun n => congrArg f (heq n)⟩

/-- If `StutterExt σ τ` via `r`, then `suffix σ k` is a stuttering expansion of `suffix τ (r k)`. -/
theorem stutterExt_suffix {S : Type u} {σ τ : Behavior S} {r : ℕ → ℕ}
    (hr : StutterMap r) (heq : ∀ n, σ n = τ (r n)) (k : ℕ) :
    StutterExt (suffix σ k) (suffix τ (r k)) := by
  refine ⟨fun n => r (n + k) - r k, hr.shift k, fun n => ?_⟩
  have hle : r k ≤ r (n + k) := hr.monotone (Nat.le_add_left k n)
  simp only [suffix]
  rw [Nat.sub_add_cancel hle]
  exact heq (n + k)

/-- Canonical index sequence of state changes in a behavior `σ`: `changeIdx σ 0 = 0`, and
`changeIdx σ (k + 1)` is the earliest index after `changeIdx σ k` where `σ` changes state, or
`changeIdx σ k` itself if `σ` remains constant forever thereafter. -/
noncomputable def changeIdx {S : Type u} (σ : Behavior S) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
    open Classical in
    if h : ∃ m, changeIdx σ k < m ∧ σ m ≠ σ (changeIdx σ k) then
      Nat.find h
    else
      changeIdx σ k

/-- Canonical stutter-free reduction `♮σ` of an infinite behavior `σ` (Lamport §2.3): collapses
every finite stuttering plateau to a single state while retaining infinite trailing plateaus. -/
noncomputable def stutterFree {S : Type u} (σ : Behavior S) : Behavior S :=
  fun k => σ (changeIdx σ k)

/-- `changeIdx σ` is non-decreasing. -/
theorem changeIdx_le_succ {S : Type u} (σ : Behavior S) (k : ℕ) :
    changeIdx σ k ≤ changeIdx σ (k + 1) := by
  classical
  conv_rhs => unfold changeIdx
  split_ifs with h
  · exact Nat.le_of_lt (Nat.find_spec h).1
  · exact le_rfl

/-- `changeIdx σ` is monotone. -/
theorem changeIdx_monotone {S : Type u} (σ : Behavior S) : Monotone (changeIdx σ) :=
  monotone_nat_of_le_succ (changeIdx_le_succ σ)

/-- Every index strictly between `changeIdx σ k` and `changeIdx σ (k + 1)` has the same state
as `σ (changeIdx σ k)`. -/
theorem state_eq_on_plateau {S : Type u} (σ : Behavior S) (k n : ℕ)
    (hlo : changeIdx σ k ≤ n) (hhi : n < changeIdx σ (k + 1)) :
    σ n = σ (changeIdx σ k) := by
  classical
  by_cases heq : n = changeIdx σ k
  · rw [heq]
  · have hlt : changeIdx σ k < n := lt_of_le_of_ne hlo (Ne.symm heq)
    have hstep : ∃ m, changeIdx σ k < m ∧ σ m ≠ σ (changeIdx σ k) := by
      by_contra hno
      have : changeIdx σ (k + 1) = changeIdx σ k := by simp [changeIdx, hno]
      omega
    have hfind : changeIdx σ (k + 1) = Nat.find hstep := by simp [changeIdx, hstep]
    rw [hfind] at hhi
    have hmin := Nat.find_min hstep hhi
    exact Classical.byContradiction fun hne => hmin ⟨hlt, hne⟩

/-- If `changeIdx σ (k + 1) = changeIdx σ k`, then `σ` is constant from `changeIdx σ k` onward. -/
theorem state_const_after_fixed_changeIdx {S : Type u} (σ : Behavior S) (k : ℕ)
    (hfix : changeIdx σ (k + 1) = changeIdx σ k) :
    ∀ n, changeIdx σ k ≤ n → σ n = σ (changeIdx σ k) := by
  classical
  intro n hle
  by_cases heq : n = changeIdx σ k
  · rw [heq]
  · have hlt : changeIdx σ k < n := lt_of_le_of_ne hle (Ne.symm heq)
    by_contra hne
    have hex : ∃ m, changeIdx σ k < m ∧ σ m ≠ σ (changeIdx σ k) := ⟨n, hlt, hne⟩
    have hfind : changeIdx σ (k + 1) = Nat.find hex := by simp [changeIdx, hex]
    have hgt : changeIdx σ k < Nat.find hex := (Nat.find_spec hex).1
    omega

/-- Once `changeIdx σ` stabilizes at `k`, it remains fixed at `changeIdx σ k` for all `j ≥ k`. -/
theorem changeIdx_const_of_fixed {S : Type u} (σ : Behavior S) (k : ℕ)
    (hfix : changeIdx σ (k + 1) = changeIdx σ k) :
    ∀ j, k ≤ j → changeIdx σ j = changeIdx σ k := by
  intro j hkj
  induction j with
  | zero =>
    have hk0 : k = 0 := Nat.le_zero.mp hkj
    subst hk0; rfl
  | succ j ih =>
    by_cases hjk : k ≤ j
    · have hj := ih hjk
      have hconst := state_const_after_fixed_changeIdx σ k hfix
      classical
      have hno : ¬ ∃ m, changeIdx σ j < m ∧ σ m ≠ σ (changeIdx σ j) := by
        rintro ⟨m, hlt, hne⟩
        rw [hj] at hlt hne
        exact hne (hconst m (Nat.le_of_lt hlt))
      simpa [changeIdx, hno] using hj
    · have heq : j + 1 = k := by omega
      rw [heq]

/-- Core invariance lemma: if `σ` is a stuttering expansion of `τ` via `r`, then `r` maps the
`k`-th change index of `σ` identically to the `k`-th change index of `τ`. -/
theorem map_changeIdx_of_stutterExt {S : Type u} {σ τ : Behavior S} {r : ℕ → ℕ}
    (hr : StutterMap r) (heq : ∀ n, σ n = τ (r n)) :
    ∀ k, r (changeIdx σ k) = changeIdx τ k
  | 0 => by simp [changeIdx, hr.zero]
  | k + 1 => by
    classical
    have ih := map_changeIdx_of_stutterExt hr heq k
    have hstate : σ (changeIdx σ k) = τ (changeIdx τ k) := by rw [heq, ih]
    by_cases hτ : ∃ m, changeIdx τ k < m ∧ τ m ≠ τ (changeIdx τ k)
    · have hτ_eq : changeIdx τ (k + 1) = Nat.find hτ := by simp [changeIdx, hτ]
      have hτ_spec := Nat.find_spec hτ
      -- Show `σ` also has a change after `changeIdx σ k`.
      have hσ : ∃ n, changeIdx σ k < n ∧ σ n ≠ σ (changeIdx σ k) := by
        obtain ⟨n, hn⟩ := hr.surjective (Nat.find hτ)
        have hlt : changeIdx σ k < n := by
          by_contra hle
          have hmon : r n ≤ r (changeIdx σ k) := hr.monotone (by omega)
          rw [hn, ih] at hmon
          exact Nat.not_lt.mpr hmon hτ_spec.1
        refine ⟨n, hlt, ?_⟩
        rw [heq n, hn, hstate]
        exact hτ_spec.2
      have hσ_eq : changeIdx σ (k + 1) = Nat.find hσ := by simp [changeIdx, hσ]
      have hσ_spec := Nat.find_spec hσ
      rw [hσ_eq, hτ_eq]
      -- `r (Nat.find hσ)` satisfies `hτ`, so `Nat.find hτ ≤ r (Nat.find hσ)`.
      have hge : Nat.find hτ ≤ r (Nat.find hσ) := by
        refine Nat.find_min' hτ ⟨?_, ?_⟩
        · have hle : r (changeIdx σ k) ≤ r (Nat.find hσ) := hr.monotone (Nat.le_of_lt hσ_spec.1)
          rw [ih] at hle
          by_contra hnotlt
          have hre : r (Nat.find hσ) = changeIdx τ k := by omega
          have hst : σ (Nat.find hσ) = σ (changeIdx σ k) := by rw [heq, hre, hstate]
          exact hσ_spec.2 hst
        · rw [← hstate, ← heq]
          exact hσ_spec.2
      -- Conversely, `r (Nat.find hσ) ≤ Nat.find hτ` by discrete IVT and minimality of `Nat.find hσ`.
      have hle : r (Nat.find hσ) ≤ Nat.find hτ := by
        by_contra hgt
        have hbetween := hr.exists_eq_between (Nat.le_of_lt hσ_spec.1)
          (by rw [ih]; exact Nat.le_of_lt hτ_spec.1) (Nat.le_of_lt (Nat.lt_of_not_ge hgt))
        obtain ⟨j, hlo, hhi, hrj⟩ := hbetween
        have hjlt : j < Nat.find hσ := by
          by_contra hgej
          have hjeq : j = Nat.find hσ := le_antisymm hhi (Nat.le_of_not_gt hgej)
          rw [hjeq] at hrj
          omega
        have hjgt : changeIdx σ k < j := by
          by_contra hlej
          have hjeq : j = changeIdx σ k := le_antisymm (Nat.le_of_not_gt hlej) hlo
          rw [hjeq, ih] at hrj
          exact Nat.ne_of_lt hτ_spec.1 hrj
        have hmin := Nat.find_min hσ hjlt
        have hst : σ j = σ (changeIdx σ k) :=
          Classical.byContradiction fun hne => hmin ⟨hjgt, hne⟩
        rw [heq j, hrj, hstate] at hst
        exact hτ_spec.2 hst
      exact le_antisymm hle hge
    · -- `τ` is constant after `changeIdx τ k`, so `σ` is constant after `changeIdx σ k`.
      have hτ_eq : changeIdx τ (k + 1) = changeIdx τ k := by simp [changeIdx, hτ]
      have hσ : ¬ ∃ n, changeIdx σ k < n ∧ σ n ≠ σ (changeIdx σ k) := by
        rintro ⟨n, hlt, hne⟩
        have hrmon : changeIdx τ k ≤ r n := by
          rw [← ih]
          exact hr.monotone (Nat.le_of_lt hlt)
        by_cases hreq : r n = changeIdx τ k
        · exact hne (by rw [heq n, hreq, hstate])
        · exact hτ ⟨r n, lt_of_le_of_ne hrmon (Ne.symm hreq), by rw [← heq n, ← hstate]; exact hne⟩
      have hσ_eq : changeIdx σ (k + 1) = changeIdx σ k := by simp [changeIdx, hσ]
      rw [hσ_eq, hτ_eq, ih]

/-- Stuttering expansions preserve `stutterFree` identically. -/
theorem stutterFree_eq_of_stutterExt {S : Type u} {σ τ : Behavior S}
    (h : StutterExt σ τ) : stutterFree σ = stutterFree τ := by
  obtain ⟨r, hr, heq⟩ := h
  funext k
  simp only [stutterFree, heq, map_changeIdx_of_stutterExt hr heq k]

/-- Every behavior `σ` is a stuttering expansion of its canonical stutter-free reduction
`stutterFree σ`. -/
theorem stutterExt_stutterFree {S : Type u} (σ : Behavior S) :
    StutterExt σ (stutterFree σ) := by
  classical
  by_cases hfin : ∃ k, changeIdx σ (k + 1) = changeIdx σ k
  · -- Case 1: `σ` stabilizes at a least change index `k₀`.
    let k₀ := Nat.find hfin
    have hk₀ : changeIdx σ (k₀ + 1) = changeIdx σ k₀ := Nat.find_spec hfin
    have hstrict : ∀ j < k₀, changeIdx σ j < changeIdx σ (j + 1) := fun j hj =>
      lt_of_le_of_ne (changeIdx_le_succ σ j) (Ne.symm (Nat.find_min hfin hj))
    have hconst_state := state_const_after_fixed_changeIdx σ k₀ hk₀
    have hconst_idx := changeIdx_const_of_fixed σ k₀ hk₀
    have hex_below : ∀ n < changeIdx σ k₀, ∃ j, n < changeIdx σ (j + 1) :=
      fun n hn => ⟨k₀ - 1, by
        have hk₀_pos : 0 < k₀ := by
          by_contra h0
          have hk0 : k₀ = 0 := by omega
          rw [hk0, changeIdx] at hn
          omega
        rwa [Nat.sub_add_cancel hk₀_pos]⟩
    -- Define `r n`: the unique plateau index `< k₀` below `changeIdx σ k₀`, then linear above.
    let r : ℕ → ℕ := fun n =>
      if h : n < changeIdx σ k₀ then
        Nat.find (hex_below n h)
      else
        k₀ + (n - changeIdx σ k₀)
    have hr_lt_k0 : ∀ n (h : n < changeIdx σ k₀), Nat.find (hex_below n h) < k₀ := by
      intro n h
      have hk₀_pos : 0 < k₀ := by
        by_contra h0
        have hk0 : k₀ = 0 := by omega
        rw [hk0, changeIdx] at h
        omega
      have hle : Nat.find (hex_below n h) ≤ k₀ - 1 :=
        Nat.find_min' (hex_below n h) (by rwa [Nat.sub_add_cancel hk₀_pos])
      omega
    have hr_lo : ∀ n (h : n < changeIdx σ k₀),
        changeIdx σ (Nat.find (hex_below n h)) ≤ n := by
      intro n h
      cases hj : Nat.find (hex_below n h) with
      | zero => simp [changeIdx]
      | succ j' =>
        have hlt : j' < Nat.find (hex_below n h) := by omega
        have hmin := Nat.find_min (hex_below n h) hlt
        omega
    have hr_hi : ∀ n (h : n < changeIdx σ k₀),
        n < changeIdx σ (Nat.find (hex_below n h) + 1) :=
      fun n h => Nat.find_spec (hex_below n h)
    refine ⟨r, ⟨?_, ?_, ?_⟩, ?_⟩
    · -- `r 0 = 0`
      simp only [r]
      split_ifs with h0
      · exact Nat.eq_zero_of_le_zero (Nat.find_min' (hex_below 0 h0) (by
          have hk₀_pos : 0 < k₀ := by
            by_contra hz
            have : k₀ = 0 := by omega
            rw [this, changeIdx] at h0
            omega
          exact lt_of_le_of_lt (Nat.zero_le _) (hstrict 0 hk₀_pos)))
      · have hk₀0 : k₀ = 0 := by
          by_contra hne
          have hpos : 0 < k₀ := Nat.pos_of_ne_zero hne
          have h1 : 0 < changeIdx σ 1 := by simpa [changeIdx] using hstrict 0 hpos
          have h2 : changeIdx σ 1 ≤ changeIdx σ k₀ := changeIdx_monotone σ hpos
          omega
        simp [hk₀0, changeIdx]
    · -- `r (n + 1) = r n ∨ r (n + 1) = r n + 1`
      intro n
      simp only [r]
      split_ifs with h1 h2 h2
      · -- Both `n + 1 < changeIdx σ k₀` and `n < changeIdx σ k₀`
        let j₁ := Nat.find (hex_below (n + 1) h1)
        let j₀ := Nat.find (hex_below n h2)
        have hj₀_hi : n < changeIdx σ (j₀ + 1) := hr_hi n h2
        by_cases hlt : n + 1 < changeIdx σ (j₀ + 1)
        · left
          have hle1 : j₁ ≤ j₀ := Nat.find_min' (hex_below (n + 1) h1) hlt
          have hle2 : j₀ ≤ j₁ :=
            Nat.find_min' (hex_below n h2) (Nat.lt_of_succ_lt (hr_hi (n + 1) h1))
          exact le_antisymm hle1 hle2
        · right
          have heq : n + 1 = changeIdx σ (j₀ + 1) := by omega
          have hj₀_lt : j₀ + 1 < k₀ := by
            by_contra hge
            have : j₀ + 1 = k₀ := by have := hr_lt_k0 n h2; omega
            rw [this] at heq
            omega
          have hgt : n + 1 < changeIdx σ (j₀ + 1 + 1) := by
            rw [heq]; exact hstrict (j₀ + 1) hj₀_lt
          have hle1 : j₁ ≤ j₀ + 1 := Nat.find_min' (hex_below (n + 1) h1) hgt
          have hgt1 : j₀ < j₁ := by
            by_contra hlej
            have hmono : changeIdx σ (j₁ + 1) ≤ changeIdx σ (j₀ + 1) :=
              changeIdx_monotone σ (by omega)
            have hhi1 : n + 1 < changeIdx σ (j₁ + 1) := hr_hi (n + 1) h1
            omega
          omega
      · omega
      · -- `n < changeIdx σ k₀` and `n + 1 = changeIdx σ k₀`
        right
        have heq : n + 1 = changeIdx σ k₀ := by omega
        let j₀ := Nat.find (hex_below n h2)
        have hj₀_lt : j₀ < k₀ := hr_lt_k0 n h2
        have hge : k₀ - 1 ≤ j₀ := by
          by_contra hlt
          have hmono : changeIdx σ (j₀ + 1) ≤ changeIdx σ (k₀ - 1) :=
            changeIdx_monotone σ (by omega)
          have hstr := hstrict (k₀ - 1) (by omega)
          rw [Nat.sub_add_cancel (by omega)] at hstr
          have hhi0 : n < changeIdx σ (j₀ + 1) := hr_hi n h2
          omega
        omega
      · -- Both `≥ changeIdx σ k₀`
        right
        omega
    · -- `unbounded`
      intro m
      refine ⟨changeIdx σ k₀ + m, ?_⟩
      simp only [r]
      have hnotlt : ¬ (changeIdx σ k₀ + m < changeIdx σ k₀) := by omega
      simp [hnotlt]
    · -- `∀ n, σ n = stutterFree σ (r n)`
      intro n
      simp only [r, stutterFree]
      split_ifs with hlt
      · exact state_eq_on_plateau σ (Nat.find (hex_below n hlt)) n (hr_lo n hlt) (hr_hi n hlt)
      · have hge : changeIdx σ k₀ ≤ n := Nat.le_of_not_lt hlt
        rw [hconst_idx (k₀ + (n - changeIdx σ k₀)) (Nat.le_add_right k₀ _)]
        exact hconst_state n hge
  · -- Case 2: `σ` changes infinitely often (`changeIdx σ` is strictly increasing).
    have hstrict : ∀ k, changeIdx σ k < changeIdx σ (k + 1) := fun k =>
      lt_of_le_of_ne (changeIdx_le_succ σ k) (fun heq => hfin ⟨k, heq.symm⟩)
    have hge_id : ∀ k, k ≤ changeIdx σ k := by
      intro k
      induction k with
      | zero => exact Nat.zero_le _
      | succ k ih => have := hstrict k; omega
    have hex : ∀ n, ∃ j, n < changeIdx σ (j + 1) :=
      fun n => ⟨n, lt_of_le_of_lt (hge_id n) (hstrict n)⟩
    let r : ℕ → ℕ := fun n => Nat.find (hex n)
    have hr_hi : ∀ n, n < changeIdx σ (r n + 1) := fun n => Nat.find_spec (hex n)
    have hr_lo : ∀ n, changeIdx σ (r n) ≤ n := by
      intro n
      cases hj : r n with
      | zero => simp [changeIdx]
      | succ j' =>
        have hlt : j' < r n := by omega
        have hmin := Nat.find_min (hex n) hlt
        omega
    refine ⟨r, ⟨?_, ?_, ?_⟩, ?_⟩
    · exact Nat.eq_zero_of_le_zero (Nat.find_min' (hex 0) (by
        simpa [changeIdx] using hstrict 0))
    · intro n
      by_cases hlt : n + 1 < changeIdx σ (r n + 1)
      · left
        have hle1 : r (n + 1) ≤ r n := Nat.find_min' (hex (n + 1)) hlt
        have hle2 : r n ≤ r (n + 1) :=
          Nat.find_min' (hex n) (Nat.lt_of_succ_lt (hr_hi (n + 1)))
        exact le_antisymm hle1 hle2
      · right
        have heq : n + 1 = changeIdx σ (r n + 1) := by have := hr_hi n; omega
        have hgt : n + 1 < changeIdx σ (r n + 1 + 1) := by rw [heq]; exact hstrict (r n + 1)
        have hle1 : r (n + 1) ≤ r n + 1 := Nat.find_min' (hex (n + 1)) hgt
        have hgt1 : r n < r (n + 1) := by
          by_contra hlej
          have hmono : changeIdx σ (r (n + 1) + 1) ≤ changeIdx σ (r n + 1) :=
            changeIdx_monotone σ (by omega)
          have := hr_hi (n + 1)
          omega
        omega
    · intro m
      refine ⟨changeIdx σ m, ?_⟩
      by_contra hlt
      have hmono : changeIdx σ (r (changeIdx σ m) + 1) ≤ changeIdx σ m :=
        changeIdx_monotone σ (by omega)
      have := hr_hi (changeIdx σ m)
      omega
    · intro n
      exact state_eq_on_plateau σ (r n) n (hr_lo n) (hr_hi n)

/-- Lamport's stuttering equivalence on infinite behaviors: `σ` and `τ` have identical canonical
stutter-free reductions (`♮σ = ♮τ`). -/
def StutterEquiv {S : Type u} (σ τ : Behavior S) : Prop :=
  stutterFree σ = stutterFree τ

/-- `StutterEquiv` is reflexive. -/
theorem stutterEquiv_refl {S : Type u} (σ : Behavior S) : StutterEquiv σ σ := rfl

/-- `StutterEquiv` is symmetric. -/
theorem stutterEquiv_symm {S : Type u} {σ τ : Behavior S} (h : StutterEquiv σ τ) :
    StutterEquiv τ σ := h.symm

/-- `StutterEquiv` is transitive. -/
theorem stutterEquiv_trans {S : Type u} {σ τ ρ : Behavior S}
    (h₁ : StutterEquiv σ τ) (h₂ : StutterEquiv τ ρ) : StutterEquiv σ ρ :=
  h₁.trans h₂

/-- Every stuttering expansion yields stuttering equivalence. -/
theorem stutterEquiv_of_stutterExt {S : Type u} {σ τ : Behavior S} (h : StutterExt σ τ) :
    StutterEquiv σ τ :=
  stutterFree_eq_of_stutterExt h

/-- Characterization of stuttering equivalence: two behaviors are stuttering-equivalent iff they
share a common base behavior via monotone surjective stuttering index maps. -/
theorem stutterEquiv_iff_common_base {S : Type u} (σ τ : Behavior S) :
    StutterEquiv σ τ ↔ ∃ ρ : Behavior S, StutterExt σ ρ ∧ StutterExt τ ρ := by
  constructor
  · intro h
    refine ⟨stutterFree σ, stutterExt_stutterFree σ, ?_⟩
    rw [h]
    exact stutterExt_stutterFree τ
  · rintro ⟨ρ, hσ, hτ⟩
    exact (stutterFree_eq_of_stutterExt hσ).trans (stutterFree_eq_of_stutterExt hτ).symm

/-- Functoriality of stuttering equivalence under any state mapping `f : S₁ → S₂`. -/
theorem stutterEquiv_map {S₁ : Type u} {S₂ : Type v} (f : S₁ → S₂) {σ τ : Behavior S₁}
    (h : StutterEquiv σ τ) :
    StutterEquiv (fun n => f (σ n)) (fun n => f (τ n)) := by
  rw [stutterEquiv_iff_common_base] at h ⊢
  obtain ⟨ρ, hσ, hτ⟩ := h
  exact ⟨fun n => f (ρ n), stutterExt_map f hσ, stutterExt_map f hτ⟩

/-- Stuttering-equivalent behaviors always start in the same initial state. -/
theorem stutterEquiv_zero {S : Type u} {σ τ : Behavior S} (h : StutterEquiv σ τ) :
    σ 0 = τ 0 := by
  have h0 := congrFun h 0
  simpa [stutterFree, changeIdx] using h0

/-! ## Section 4: Stuttering Invariance and Closure Under TLA Operators -/

/-- A temporal property `P` is stuttering-invariant iff it agrees on all stuttering-equivalent
behaviors (Lamport §2.3). -/
def StutterInv {S : Type u} (P : TemporalProp S) : Prop :=
  ∀ ⦃σ τ : Behavior S⦄, StutterEquiv σ τ → (P σ ↔ P τ)

/-- Stuttering invariance is equivalent to invariance under single-sided stuttering expansions
`StutterExt`. -/
theorem stutterInv_iff_stutterExt {S : Type u} (P : TemporalProp S) :
    StutterInv P ↔ ∀ ⦃σ τ : Behavior S⦄, StutterExt σ τ → (P σ ↔ P τ) := by
  constructor
  · intro h σ τ hExt
    exact h (stutterEquiv_of_stutterExt hExt)
  · intro h σ τ hEq
    rw [stutterEquiv_iff_common_base] at hEq
    obtain ⟨ρ, hσ, hτ⟩ := hEq
    exact (h hσ).trans (h hτ).symm

/-- Every state predicate `Init` (`liftPred P`) is stuttering-invariant. -/
theorem stutterInv_liftPred {S : Type u} (P : StatePred S) : StutterInv (liftPred P) := by
  intro σ τ hEq
  simp [liftPred, stutterEquiv_zero hEq]

/-- Every boxed stuttering action `□[A]_f` is stuttering-invariant (Lamport §2.3). -/
theorem stutterInv_boxAction {S : Type u} {V : Type v} (A : Action S) (f : S → V) :
    StutterInv (BoxAction A f) := by
  rw [stutterInv_iff_stutterExt]
  intro σ τ ⟨r, hr, heq⟩
  simp only [boxAction_iff]
  constructor
  · intro hσ m
    obtain ⟨n, hrm, hrm1⟩ := hr.exists_jump m
    have hstep := hσ n
    rw [heq n, heq (n + 1), hrm, hrm1] at hstep
    exact hstep
  · intro hτ n
    rw [heq n, heq (n + 1)]
    rcases hr.step n with h | h
    · rw [h]; exact stutterAction_refl A f _
    · rw [h]; exact hτ (r n)

/-- Every non-stuttering eventuality `◇⟨A⟩_f` is stuttering-invariant. -/
theorem stutterInv_diaAction {S : Type u} {V : Type v} (A : Action S) (f : S → V) :
    StutterInv (DiaAction A f) := by
  intro σ τ hEq
  have hbox := stutterInv_boxAction (fun s t => ¬ A s t) f hEq
  have h1 : DiaAction A f σ ↔ ¬ BoxAction (fun s t => ¬ A s t) f σ := by
    rw [← not_diaAction_iff_boxAction_not]; exact not_not.symm
  have h2 : DiaAction A f τ ↔ ¬ BoxAction (fun s t => ¬ A s t) f τ := by
    rw [← not_diaAction_iff_boxAction_not]; exact not_not.symm
  rw [h1, h2]
  exact not_congr hbox

/-- Temporal negation preserves stuttering invariance. -/
theorem stutterInv_tnot {S : Type u} {P : TemporalProp S} (hP : StutterInv P) :
    StutterInv (TNot P) :=
  fun _ _ hEq => not_congr (hP hEq)

/-- Temporal conjunction preserves stuttering invariance. -/
theorem stutterInv_tand {S : Type u} {P Q : TemporalProp S}
    (hP : StutterInv P) (hQ : StutterInv Q) : StutterInv (TAnd P Q) :=
  fun _ _ hEq => and_congr (hP hEq) (hQ hEq)

/-- Temporal disjunction preserves stuttering invariance. -/
theorem stutterInv_tor {S : Type u} {P Q : TemporalProp S}
    (hP : StutterInv P) (hQ : StutterInv Q) : StutterInv (TOr P Q) :=
  fun _ _ hEq => or_congr (hP hEq) (hQ hEq)

/-- Temporal implication preserves stuttering invariance. -/
theorem stutterInv_timp {S : Type u} {P Q : TemporalProp S}
    (hP : StutterInv P) (hQ : StutterInv Q) : StutterInv (TImp P Q) :=
  fun _ _ hEq => imp_congr (hP hEq) (hQ hEq)

/-- Temporal biconditional preserves stuttering invariance. -/
theorem stutterInv_tiff {S : Type u} {P Q : TemporalProp S}
    (hP : StutterInv P) (hQ : StutterInv Q) : StutterInv (TIff P Q) :=
  fun _ _ hEq => iff_congr (hP hEq) (hQ hEq)

/-- The `□` (`Always`) operator preserves stuttering invariance. -/
theorem stutterInv_always {S : Type u} {P : TemporalProp S} (hP : StutterInv P) :
    StutterInv (Always P) := by
  rw [stutterInv_iff_stutterExt]
  intro σ τ ⟨r, hr, heq⟩
  constructor
  · intro hσ m
    obtain ⟨k, hk⟩ := hr.surjective m
    have hsuf := stutterExt_suffix hr heq k
    rw [hk] at hsuf
    exact (hP (stutterEquiv_of_stutterExt hsuf)).mp (hσ k)
  · intro hτ k
    have hsuf := stutterExt_suffix hr heq k
    exact (hP (stutterEquiv_of_stutterExt hsuf)).mpr (hτ (r k))

/-- The `◇` (`Eventually`) operator preserves stuttering invariance. -/
theorem stutterInv_eventually {S : Type u} {P : TemporalProp S} (hP : StutterInv P) :
    StutterInv (Eventually P) := by
  rw [stutterInv_iff_stutterExt]
  intro σ τ ⟨r, hr, heq⟩
  constructor
  · rintro ⟨k, hk⟩
    have hsuf := stutterExt_suffix hr heq k
    exact ⟨r k, (hP (stutterEquiv_of_stutterExt hsuf)).mp hk⟩
  · rintro ⟨m, hm⟩
    obtain ⟨k, hk⟩ := hr.surjective m
    have hsuf := stutterExt_suffix hr heq k
    rw [hk] at hsuf
    exact ⟨k, (hP (stutterEquiv_of_stutterExt hsuf)).mpr hm⟩

/-- `□◇` (`InfOften`) preserves stuttering invariance. -/
theorem stutterInv_infOften {S : Type u} {P : TemporalProp S} (hP : StutterInv P) :
    StutterInv (InfOften P) :=
  stutterInv_always (stutterInv_eventually hP)

/-- `◇□` (`EvAlways`) preserves stuttering invariance. -/
theorem stutterInv_evAlways {S : Type u} {P : TemporalProp S} (hP : StutterInv P) :
    StutterInv (EvAlways P) :=
  stutterInv_eventually (stutterInv_always hP)

/-- Leads-to (`P ↝ Q`) preserves stuttering invariance. -/
theorem stutterInv_leadsTo {S : Type u} {P Q : TemporalProp S}
    (hP : StutterInv P) (hQ : StutterInv Q) : StutterInv (LeadsTo P Q) :=
  stutterInv_always (stutterInv_timp hP (stutterInv_eventually hQ))

/-- Stuttering closure of an arbitrary temporal property `P`: holds on `σ` iff `P` holds on
some stuttering-equivalent behavior `τ`. -/
def StutterClose {S : Type u} (P : TemporalProp S) : TemporalProp S :=
  fun σ => ∃ τ, StutterEquiv σ τ ∧ P τ

/-- `StutterClose P` is always stuttering-invariant. -/
theorem stutterInv_stutterClose {S : Type u} (P : TemporalProp S) :
    StutterInv (StutterClose P) := by
  intro σ₁ σ₂ hEq
  constructor
  · rintro ⟨τ, h₁, hP⟩
    exact ⟨τ, stutterEquiv_trans (stutterEquiv_symm hEq) h₁, hP⟩
  · rintro ⟨τ, h₂, hP⟩
    exact ⟨τ, stutterEquiv_trans hEq h₂, hP⟩

/-- A temporal property equals its stuttering closure iff it is already stuttering-invariant. -/
theorem stutterClose_iff_self_of_stutterInv {S : Type u} {P : TemporalProp S}
    (hP : StutterInv P) (σ : Behavior S) :
    StutterClose P σ ↔ P σ := by
  constructor
  · rintro ⟨τ, hEq, hτ⟩
    exact (hP hEq).mpr hτ
  · intro hσ
    exact ⟨σ, stutterEquiv_refl σ, hσ⟩

/-- TLA existential hiding `∃_x F` (Lamport §7.2): holds on a visible behavior `σ : Behavior S`
iff there exists a joint behavior `τ : Behavior (S × X)` satisfying `F` whose visible projection
`Prod.fst ∘ τ` is stuttering-equivalent to `σ`. -/
def Hiding {S : Type u} {X : Type v} (F : TemporalProp (S × X)) : TemporalProp S :=
  fun σ => ∃ τ : Behavior (S × X), StutterEquiv σ (fun n => (τ n).1) ∧ F τ

/-- TLA existential hiding `∃_x F` is unconditionally stuttering-invariant (Lamport §7.2). -/
theorem stutterInv_hiding {S : Type u} {X : Type v} (F : TemporalProp (S × X)) :
    StutterInv (Hiding F) := by
  intro σ₁ σ₂ hEq
  constructor
  · rintro ⟨τ, h₁, hF⟩
    exact ⟨τ, stutterEquiv_trans (stutterEquiv_symm hEq) h₁, hF⟩
  · rintro ⟨τ, h₂, hF⟩
    exact ⟨τ, stutterEquiv_trans hEq h₂, hF⟩

/-- Characterization of `Hiding F` as the stuttering closure of raw pointwise existential hiding. -/
theorem hiding_iff_stutterClose_exists {S : Type u} {X : Type v}
    (F : TemporalProp (S × X)) (σ : Behavior S) :
    Hiding F σ ↔ StutterClose (fun ρ => ∃ x : Behavior X, F (fun n => (ρ n, x n))) σ := by
  constructor
  · rintro ⟨τ, hEq, hF⟩
    exact ⟨fun n => (τ n).1, hEq, fun n => (τ n).2, by simpa using hF⟩
  · rintro ⟨ρ, hEq, x, hF⟩
    exact ⟨fun n => (ρ n, x n), hEq, hF⟩

/-- Introduction rule for existential hiding via a state-level witness function `w : S → X`. -/
theorem hiding_intro_of_witness {S : Type u} {X : Type v} {F : TemporalProp (S × X)}
    (w : S → X) {σ : Behavior S} (hF : F (fun n => (σ n, w (σ n)))) :
    Hiding F σ :=
  ⟨fun n => (σ n, w (σ n)), stutterEquiv_refl σ, hF⟩

/-- Monotonicity of existential hiding: if `F ⊨ G`, then `(∃_x F) ⊨ (∃_x G)`. -/
theorem hiding_mono {S : Type u} {X : Type v} {F G : TemporalProp (S × X)}
    (hFG : ∀ τ, F τ → G τ) {σ : Behavior S} (h : Hiding F σ) : Hiding G σ :=
  let ⟨τ, hEq, hF⟩ := h
  ⟨τ, hEq, hFG τ hF⟩

/-- Elimination rule for existential hiding into a stuttering-invariant visible property `Q`:
if `F τ → Q (fst ∘ τ)` for all joint behaviors `τ`, then `Hiding F σ → Q σ` (Lamport §7.2 `∃2`). -/
theorem hiding_elim {S : Type u} {X : Type v} {F : TemporalProp (S × X)} {Q : TemporalProp S}
    (hQ : StutterInv Q) (hFQ : ∀ τ : Behavior (S × X), F τ → Q (fun n => (τ n).1))
    {σ : Behavior S} (h : Hiding F σ) : Q σ := by
  obtain ⟨τ, hEq, hF⟩ := h
  exact (hQ hEq).mpr (hFQ τ hF)

end PNP.Lamport94ActionStutterCore
