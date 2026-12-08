/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Sublists
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Logic.Relation
import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.WellFoundedSet
import Mathlib.Order.WellQuasiOrder
import Mathlib.Order.Zorn
import Mathlib.Tactic.FinCases
import PNP.Dershowitz82KruskalAndSimplCore
import PNP.KM69OmegaMarkingAndVASCore

/-!
# Well-Structured Transition Systems, Backward Coverability, Lossy Channels, & Half-Duplex 2-CFSMs

This module formalizes the abstract and concrete theory of Well-Structured Transition Systems
(WSTS), closing the deferred backward-coverability and coverability-decidability leaves of
`https://github.com/facebookresearch/atlas-lean` (`CSLibExt/Foundations/Semantics/LTS/WSTS.lean`,
lines 43–46) while maintaining zero overlap with `formal-papers` (`Kruskal.lean`) and `cslib`
(`CounterMachines.lean`):

1. **Abstract `WSTS` Preorder Core & Upward-Closed Finite Basis (`Finkel & Schnoebelen 2001`,
   *TCS* 256(1–2):63–92, `doi:10.1016/S0304-3975(00)00102-X`):**
   - `WSTS S` (preorder `S`, `WellQuasiOrdered (· ≤ ·)`, and upward compatibility `compat`),
     `StronglyCompatible`, `CanCover`, `FinitelyBranching`, and `LTS` (`MTr`, `CanReach`).
   - `upward_closed_finite_basis`: every upward-closed set in a WQO preorder has a finite basis.
   - `upperSet_chain_stabilizes`: every ascending chain of upward-closed sets stabilizes in
     finitely many steps.
2. **Backward Predecessor Operator & Effective Backward Coverability (`Abdulla & Jonsson 1996`,
   `doi:10.1006/inco.1996.0053`; `Finkel & Schnoebelen 2001` Theorem 3.6):**
   - `Pred`, `PredStar`, upward closure of `Pred` under strong compatibility and of `PredStar` under
     general WSTS compatibility, and `canCover_iff_mem_predStar`.
   - Effective predecessor basis `HasPredBasis` (`pb : S → Finset S`), finite-basis iteration
     `backwardIter`, soundness (`backwardIter_sound`), completeness (`backwardIter_complete`),
     termination (`backwardIter_stabilizes`), and the total computable decision procedure
     `backwardCoverDecide` (`backwardCoverDecide_eq_true_iff`, `canCover_decidable`).
   - Direct instantiation on weighted place/transition Petri nets (`PTNet`, `ptNet_toWSTS`,
     `PTNet.hasPredBasis`, `PTNet.coverability_decidable`).
3. **Lossy Channel Systems (`Abdulla & Jonsson 1996`, *Inf. Comput.* 127(2):91–101,
   `doi:10.1006/inco.1996.0053`):**
   - Finite-state lossy FIFO channel machines (`LCS`), subword ordering (`List.Sublist`) proved
     well-quasi-ordered via `PNP.Dershowitz82KruskalAndSimplCore.higman_finite_alphabet`, WSTS
     embedding (`LCS.toWSTS`), exact computable predecessor basis `LCS.predBasis`, and
     unconditional decidability of LCS coverability, reachability, and control-state reachability
     (`LCS.coverability_decidable`, `LCS.reachability_decidable`,
     `LCS.controlStateReachability_decidable`), paired with concrete decidable positive and
     negative coverability witnesses.
4. **Half-Duplex 2-Machine FIFO Systems (`Cécé & Finkel 2005`, *Inf. Comput.* 202(2):166–190,
   `doi:10.1016/j.ic.2005.05.006`):**
   - Two-participant lossless FIFO systems restricted to half-duplex configurations
     (`w01 = [] ∨ w10 = []`), alternating unidirectional phase decomposition
     (`hd2_phase_decomposition`), product-graph decidability of single-phase empty-channel
     summaries, exact decidability of empty-channel, arbitrary half-duplex, and control-state
     reachability (`hd2_reachability_decidable`, `hd2_controlStateReachability_decidable`), and
     the 3-machine pairwise half-duplex cyclic-queue witness (`hd3_pairwise_all_nonempty_witness`).
-/

set_option autoImplicit false

namespace PNP.WSTSBackwardCoverability

/-! ## Section 1: Labelled Transition Systems, `WSTS`, Finite Bases, & Chain Stabilization -/

/-- A labelled transition system over states `State` and transition labels `Label`. -/
@[ext]
structure LTS (State : Type*) (Label : Type*) where
  -- Single-step labelled transition relation.
  Tr : State → Label → State → Prop

namespace LTS

variable {State Label : Type*}

/-- Multistep transition relation along a finite list of labels. -/
inductive MTr (lts : LTS State Label) : State → List Label → State → Prop where
  -- Zero-step reflexive execution.
  | refl {s : State} : lts.MTr s [] s
  -- Prepending a single labelled transition step.
  | stepL {s₁ : State} {μ : Label} {s₂ : State} {μs : List Label} {s₃ : State} :
      lts.Tr s₁ μ s₂ → lts.MTr s₂ μs s₃ → lts.MTr s₁ (μ :: μs) s₃

/-- Concatenation decomposition for `LTS.MTr`. -/
theorem MTr.append_iff {lts : LTS State Label} {s₁ s₃ : State} {μs₁ μs₂ : List Label} :
    lts.MTr s₁ (μs₁ ++ μs₂) s₃ ↔ ∃ s₂, lts.MTr s₁ μs₁ s₂ ∧ lts.MTr s₂ μs₂ s₃ := by
  induction μs₁ generalizing s₁ with
  | nil =>
    simp only [List.nil_append]
    exact ⟨fun h => ⟨s₁, MTr.refl, h⟩, fun ⟨s₂, h₁, h₂⟩ => by cases h₁; exact h₂⟩
  | cons μ rest ih =>
    simp only [List.cons_append]
    constructor
    · intro h
      cases h with
      | stepL htr hrest =>
        obtain ⟨smid, h1, h2⟩ := ih.mp hrest
        exact ⟨smid, MTr.stepL htr h1, h2⟩
    · rintro ⟨smid, h1, h2⟩
      cases h1 with
      | stepL htr hrest =>
        exact MTr.stepL htr (ih.mpr ⟨smid, hrest, h2⟩)

/-- Reachability in an `LTS`: existence of a finite label trace from `s₁` to `s₂`. -/
def CanReach (lts : LTS State Label) (s₁ s₂ : State) : Prop :=
  ∃ μs : List Label, lts.MTr s₁ μs s₂

/-- Reflexivity of `LTS.CanReach`. -/
theorem CanReach.refl (lts : LTS State Label) (s : State) : lts.CanReach s s :=
  ⟨[], MTr.refl⟩

/-- Transitivity of `LTS.CanReach`. -/
theorem CanReach.trans {lts : LTS State Label} {s₁ s₂ s₃ : State}
    (h₁ : lts.CanReach s₁ s₂) (h₂ : lts.CanReach s₂ s₃) : lts.CanReach s₁ s₃ := by
  obtain ⟨μs₁, hm₁⟩ := h₁
  obtain ⟨μs₂, hm₂⟩ := h₂
  exact ⟨μs₁ ++ μs₂, MTr.append_iff.2 ⟨s₂, hm₁, hm₂⟩⟩

end LTS

/-- A well-structured transition system (WSTS) following Finkel & Schnoebelen (2001): states carry
a preorder `S` whose ordering is a well-quasi-order and is upward compatible with transitions. -/
structure WSTS (S : Type*) [Preorder S] where
  -- One-step transition relation.
  step : S → S → Prop
  -- Well-quasi-order property on `(S, ≤)`.
  wqo : WellQuasiOrdered ((· ≤ ·) : S → S → Prop)
  -- Upward compatibility: steps from `s` are simulated by zero or more steps from `t ≥ s`.
  compat : ∀ {s t s'}, s ≤ t → step s s' → ∃ t', Relation.ReflTransGen step t t' ∧ s' ≤ t'

namespace WSTS

/-- Strong upward compatibility: a single matching step suffices from `t ≥ s`. -/
def StronglyCompatible {S : Type*} [Preorder S] (step : S → S → Prop) : Prop :=
  ∀ {s t s'}, s ≤ t → step s s' → ∃ t', step t t' ∧ s' ≤ t'

/-- Strong upward compatibility implies general WSTS compatibility. -/
theorem StronglyCompatible.compat {S : Type*} [Preorder S] {step : S → S → Prop}
    (h : StronglyCompatible step) {s t s' : S} (hle : s ≤ t) (hs : step s s') :
    ∃ t', Relation.ReflTransGen step t t' ∧ s' ≤ t' := by
  obtain ⟨t', ht, hle'⟩ := h hle hs
  exact ⟨t', Relation.ReflTransGen.single ht, hle'⟩

/-- Multi-step upward compatibility derived by induction along `Relation.ReflTransGen`. -/
theorem compat_reflTransGen {S : Type*} [Preorder S] (W : WSTS S) {s t s' : S}
    (hle : s ≤ t) (hreach : Relation.ReflTransGen W.step s s') :
    ∃ t', Relation.ReflTransGen W.step t t' ∧ s' ≤ t' := by
  induction hreach generalizing t with
  | refl => exact ⟨t, Relation.ReflTransGen.refl, hle⟩
  | tail _ hstep ih =>
    obtain ⟨t₁, ht₁, hle₁⟩ := ih hle
    obtain ⟨t₂, ht₂, hle₂⟩ := W.compat hle₁ hstep
    exact ⟨t₂, ht₁.trans ht₂, hle₂⟩

/-- Coverability predicate: `t` is coverable from `s` iff some state reachable from `s` is `≥ t`. -/
def CanCover {S : Type*} [Preorder S] (step : S → S → Prop) (s t : S) : Prop :=
  ∃ t', Relation.ReflTransGen step s t' ∧ t ≤ t'

/-- Reflexivity of coverability. -/
theorem canCover_refl {S : Type*} [Preorder S] (step : S → S → Prop) {s t : S} (hle : t ≤ s) :
    CanCover step s t :=
  ⟨s, Relation.ReflTransGen.refl, hle⟩

/-- Monotonicity of coverability in the start state inside any WSTS. -/
theorem canCover_mono_start {S : Type*} [Preorder S] (W : WSTS S) {s₁ s₂ t : S}
    (hle : s₁ ≤ s₂) (hcov : CanCover W.step s₁ t) : CanCover W.step s₂ t := by
  obtain ⟨t', hreach, ht'⟩ := hcov
  obtain ⟨u', hreach', hle'⟩ := W.compat_reflTransGen hle hreach
  exact ⟨u', hreach', le_trans ht' hle'⟩

/-- Finite branching: every state has finitely many immediate successors. -/
def FinitelyBranching {S : Type*} (step : S → S → Prop) : Prop :=
  ∀ s, {t | step s t}.Finite

end WSTS

/-- Upward closure `↑U := {y | ∃ x ∈ U, x ≤ y}` of a set `U` in a preorder. -/
def upwardClosure {S : Type*} [Preorder S] (U : Set S) : Set S :=
  {y | ∃ x ∈ U, x ≤ y}

/-- Every element of `U` lies in `upwardClosure U`. -/
theorem subset_upwardClosure {S : Type*} [Preorder S] (U : Set S) : U ⊆ upwardClosure U :=
  fun x hx => ⟨x, hx, le_rfl⟩

/-- `upwardClosure U` is an upper set. -/
theorem isUpperSet_upwardClosure {S : Type*} [Preorder S] (U : Set S) :
    IsUpperSet (upwardClosure U) := by
  rintro x y hxy ⟨u, hu, hux⟩
  exact ⟨u, hu, le_trans hux hxy⟩

/-- Monotonicity of `upwardClosure`. -/
theorem upwardClosure_mono {S : Type*} [Preorder S] {U V : Set S} (h : U ⊆ V) :
    upwardClosure U ⊆ upwardClosure V := by
  rintro y ⟨u, hu, huy⟩
  exact ⟨u, h hu, huy⟩

/-- Upward closure of an already upper set equals the set itself. -/
theorem upwardClosure_eq_of_isUpperSet {S : Type*} [Preorder S] {U : Set S}
    (hU : IsUpperSet U) : upwardClosure U = U := by
  ext y
  exact ⟨fun ⟨u, hu, huy⟩ => hU huy hu, fun hy => ⟨y, hy, le_rfl⟩⟩

/-- **Finite-Basis Theorem (Finkel & Schnoebelen 2001, Lemma 2.2):**
Every upward-closed set `U` in a well-quasi-ordered preorder admits a finite generating basis
`B ⊆ U` (`y ∈ U ↔ ∃ b ∈ B, b ≤ y`), constructed via a maximal antichain of minimal elements. -/
theorem upward_closed_finite_basis {S : Type*} [Preorder S]
    (hwqo : WellQuasiOrdered ((· ≤ ·) : S → S → Prop)) {U : Set S} (hU : IsUpperSet U) :
    ∃ B : Set S, B.Finite ∧ B ⊆ U ∧ ∀ y, (y ∈ U ↔ ∃ b ∈ B, b ≤ y) := by
  let _ : WellQuasiOrderedLE S := ⟨hwqo⟩
  have hmin : ∀ y ∈ U, ∃ m, Minimal (· ∈ U) m ∧ m ≤ y := by
    intro y hy
    obtain ⟨m, hmy, hm⟩ := (Set.isPWO_of_wellQuasiOrderedLE U).exists_le_minimal hy
    exact ⟨m, hm, hmy⟩
  let C : Set (Set S) := {D : Set S | (∀ x ∈ D, Minimal (· ∈ U) x) ∧ IsAntichain (· ≤ ·) D}
  have hchain : ∀ c ⊆ C, IsChain (· ⊆ ·) c → ∃ ub ∈ C, ∀ s ∈ c, s ⊆ ub := by
    intro c hcC hch
    refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
    · intro x hx
      obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.mp hx
      exact (hcC hs).1 x hxs
    · intro a ha b hb hne
      obtain ⟨s₁, hs₁, ha₁⟩ := Set.mem_sUnion.mp ha
      obtain ⟨s₂, hs₂, hb₂⟩ := Set.mem_sUnion.mp hb
      rcases eq_or_ne s₁ s₂ with rfl | hne12
      · exact (hcC hs₂).2 ha₁ hb₂ hne
      · rcases hch hs₁ hs₂ hne12 with hsub | hsub
        · exact (hcC hs₂).2 (hsub ha₁) hb₂ hne
        · exact (hcC hs₁).2 ha₁ (hsub hb₂) hne
  obtain ⟨B, hBmax⟩ := zorn_subset C hchain
  obtain ⟨hBmin, hBanti⟩ := hBmax.prop
  have hBfin : B.Finite := hBanti.finite_of_wellQuasiOrdered hwqo
  have hBU : B ⊆ U := fun b hb => (hBmin b hb).prop
  have hcov : ∀ y ∈ U, ∃ b ∈ B, b ≤ y := by
    intro y hy
    obtain ⟨m, hm, hmy⟩ := hmin y hy
    by_contra hnone
    have hmB : m ∉ B := fun h => hnone ⟨m, h, hmy⟩
    have hins : insert m B ∈ C := by
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [Set.mem_insert_iff] at hx
        rcases hx with rfl | hxB
        · exact hm
        · exact hBmin x hxB
      · intro a ha b hb hne
        rw [Set.mem_insert_iff] at ha hb
        rcases ha with rfl | haB <;> rcases hb with rfl | hbB
        · exact absurd rfl hne
        · exact fun hmb => hnone ⟨b, hbB, ((hBmin b hbB).le_of_le hm.prop hmb).trans hmy⟩
        · exact fun ham => hnone ⟨a, haB, ham.trans hmy⟩
        · exact hBanti haB hbB hne
    exact hmB ((hBmax.le_of_ge hins (Set.subset_insert m B)) (Set.mem_insert m B))
  exact ⟨B, hBfin, hBU, fun y => ⟨fun hy => hcov y hy, fun ⟨b, hbB, hble⟩ => hU hble (hBU hbB)⟩⟩

/-- **Ascending-Chain Stabilization (Finkel & Schnoebelen 2001, Lemma 2.3):**
Every ascending chain `I₀ ⊆ I₁ ⊆ ...` of upward-closed subsets of a WQO preorder stabilizes at
some finite index `N`. -/
theorem upperSet_chain_stabilizes {S : Type*} [Preorder S]
    (hwqo : WellQuasiOrdered ((· ≤ ·) : S → S → Prop))
    (I : ℕ → Set S) (hU : ∀ n, IsUpperSet (I n)) (hmono : ∀ n, I n ⊆ I (n + 1)) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m → I m = I N := by
  classical
  have hmono_le : ∀ {a b : ℕ}, a ≤ b → I a ⊆ I b := by
    intro a b hab
    induction hab with
    | refl => exact Set.Subset.rfl
    | step _ ih => exact Set.Subset.trans ih (hmono _)
  by_contra hno
  push Not at hno
  have hjump : ∀ n : ℕ, ∃ m : ℕ, n < m ∧ ∃ x, x ∈ I m ∧ x ∉ I n := by
    intro n
    obtain ⟨m, hnm, hne⟩ := hno n
    have hsub : I n ⊆ I m := hmono_le hnm
    have hlt : n < m := Nat.lt_of_le_of_ne hnm (fun heq => hne (heq ▸ rfl))
    have hdiff : ∃ x, x ∈ I m ∧ x ∉ I n := by
      by_contra hnone
      push Not at hnone
      exact hne (Set.Subset.antisymm hnone hsub)
    exact ⟨m, hlt, hdiff⟩
  let x₀ : S := Classical.choose (Classical.choose_spec (hjump 0)).2
  let stepPair : ℕ × S → ℕ × S := fun cur =>
    let m := Classical.choose (hjump cur.1)
    let hx := Classical.choose (Classical.choose_spec (hjump cur.1)).2
    ⟨m, hx⟩
  let stepRec : ℕ → ℕ × S := fun k => stepPair^[k] ⟨0, x₀⟩
  let idx : ℕ → ℕ := fun k => (stepRec k).1
  let seq : ℕ → S := fun k => (stepRec (k + 1)).2
  have hidx_lt : ∀ k : ℕ, idx k < idx (k + 1) := fun k => by
    dsimp only [idx, stepRec]
    rw [Function.iterate_succ_apply']
    exact (Classical.choose_spec (hjump ((stepPair^[k] ⟨0, x₀⟩).1))).1
  have hseq_mem : ∀ k : ℕ, seq k ∈ I (idx (k + 1)) := fun k => by
    dsimp only [seq, idx, stepRec]
    rw [Function.iterate_succ_apply']
    exact (Classical.choose_spec (Classical.choose_spec (hjump ((stepPair^[k] ⟨0, x₀⟩).1))).2).1
  have hseq_not_mem : ∀ k : ℕ, seq k ∉ I (idx k) := fun k => by
    dsimp only [seq, idx, stepRec]
    rw [Function.iterate_succ_apply']
    exact (Classical.choose_spec (Classical.choose_spec (hjump ((stepPair^[k] ⟨0, x₀⟩).1))).2).2
  have hidx_mono : ∀ {a b : ℕ}, a ≤ b → idx a ≤ idx b := by
    intro a b hab
    induction hab with
    | refl => exact le_rfl
    | step _ ih => exact le_trans ih (le_of_lt (hidx_lt _))
  obtain ⟨i, j, hij, hle⟩ := hwqo seq
  have hsub : I (idx (i + 1)) ⊆ I (idx j) := hmono_le (hidx_mono hij)
  have hmem_j : seq j ∈ I (idx (i + 1)) := (hU (idx (i + 1))) hle (hseq_mem i)
  exact hseq_not_mem j (hsub hmem_j)

/-! ## Section 2: Backward Predecessors, Effective `pb`-Basis, & Petri Net Instantiation -/

/-- One-step backward predecessor operator `Pred step U := {s | ∃ u ∈ U, step s u}`. -/
def Pred {S : Type*} (step : S → S → Prop) (U : Set S) : Set S :=
  {s | ∃ u ∈ U, step s u}

/-- Multi-step backward predecessor operator `Pred* step U := {s | ∃ u ∈ U, step* s u}`. -/
def PredStar {S : Type*} (step : S → S → Prop) (U : Set S) : Set S :=
  {s | ∃ u ∈ U, Relation.ReflTransGen step s u}

/-- Under strong upward compatibility, `Pred` preserves upward-closed sets. -/
theorem StronglyCompatible.isUpperSet_pred {S : Type*} [Preorder S] {step : S → S → Prop}
    (hstrong : WSTS.StronglyCompatible step) {U : Set S} (hU : IsUpperSet U) :
    IsUpperSet (Pred step U) := by
  rintro s t hst ⟨u, hu, hstep⟩
  obtain ⟨u', hstep', hu'⟩ := hstrong hst hstep
  exact ⟨u', hU hu' hu, hstep'⟩

/-- In any WSTS, `PredStar W.step U` is upward-closed whenever `U` is upward-closed. -/
theorem WSTS.isUpperSet_predStar {S : Type*} [Preorder S] (W : WSTS S) {U : Set S}
    (hU : IsUpperSet U) : IsUpperSet (PredStar W.step U) := by
  rintro s t hst ⟨u, hu, hreach⟩
  obtain ⟨u', hreach', hu'⟩ := W.compat_reflTransGen hst hreach
  exact ⟨u', hU hu' hu, hreach'⟩

/-- Coverability coincides exactly with membership in `PredStar` of the principal upper set `↑{t}`. -/
theorem WSTS.canCover_iff_mem_predStar {S : Type*} [Preorder S] (step : S → S → Prop) (s t : S) :
    WSTS.CanCover step s t ↔ s ∈ PredStar step (upwardClosure {t}) := by
  constructor
  · rintro ⟨t', hreach, ht'⟩
    exact ⟨t', ⟨t, rfl, ht'⟩, hreach⟩
  · rintro ⟨u, ⟨t₀, ht₀, htu⟩, hreach⟩
    rw [Set.mem_singleton_iff] at ht₀
    subst ht₀
    exact ⟨u, hreach, htu⟩

/-- Effective reflexive finite predecessor basis `pb : S → Finset S` for a WSTS: for every
`u : S`, `↑(pb u)` equals `↑({u} ∪ Pred W.step (↑{u}))`. -/
def WSTS.HasPredBasis {S : Type*} [Preorder S] (W : WSTS S) (pb : S → Finset S) : Prop :=
  ∀ u s : S, (∃ b ∈ pb u, b ≤ s) ↔ s ∈ upwardClosure ({u} ∪ Pred W.step (upwardClosure {u}))

/-- Finite-basis backward coverability iterate `K_n`: `K_0 = {t}`, `K_{n+1} = K_n ∪ ⋃_{x ∈ K_n} pb x`. -/
def backwardIter {S : Type*} [DecidableEq S] (pb : S → Finset S) (t : S) : ℕ → Finset S
  | 0 => {t}
  | n + 1 => backwardIter pb t n ∪ (backwardIter pb t n).biUnion pb

/-- Monotonicity of `backwardIter` in `n`. -/
theorem backwardIter_mono {S : Type*} [DecidableEq S] (pb : S → Finset S) (t : S) (n : ℕ) :
    backwardIter pb t n ⊆ backwardIter pb t (n + 1) :=
  Finset.subset_union_left

/-- Monotonicity of `backwardIter` across `m ≤ n`. -/
theorem backwardIter_mono_le {S : Type*} [DecidableEq S] (pb : S → Finset S) (t : S)
    {m n : ℕ} (hmn : m ≤ n) : backwardIter pb t m ⊆ backwardIter pb t n := by
  induction hmn with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact Finset.Subset.trans ih (backwardIter_mono pb t _)

/-- One backward-basis step lands inside `PredStar W.step (↑{u})`. -/
theorem WSTS.predBasis_sound {S : Type*} [Preorder S] (W : WSTS S) {pb : S → Finset S}
    (hpb : W.HasPredBasis pb) {u s : S} (hs : ∃ b ∈ pb u, b ≤ s) :
    s ∈ PredStar W.step (upwardClosure {u}) := by
  obtain ⟨s₀, hs₀_mem, hs₀⟩ := (hpb u s).mp hs
  rcases hs₀_mem with hself | ⟨u', hu', hstep⟩
  · rw [Set.mem_singleton_iff] at hself
    subst hself
    exact ⟨s, ⟨s₀, rfl, hs₀⟩, Relation.ReflTransGen.refl⟩
  · have hps : s₀ ∈ PredStar W.step (upwardClosure {u}) :=
      ⟨u', hu', Relation.ReflTransGen.single hstep⟩
    exact W.isUpperSet_predStar (isUpperSet_upwardClosure {u}) hs₀ hps

/-- Soundness of every finite iterate `backwardIter pb t n` for `CanCover W.step s t`. -/
theorem backwardIter_sound {S : Type*} [Preorder S] [DecidableEq S] (W : WSTS S)
    {pb : S → Finset S} (hpb : W.HasPredBasis pb) (t : S) (n : ℕ) :
    ∀ s : S, (∃ b ∈ backwardIter pb t n, b ≤ s) → WSTS.CanCover W.step s t := by
  induction n with
  | zero =>
    rintro s ⟨b, hb, hbs⟩
    rw [backwardIter, Finset.mem_singleton] at hb
    subst hb
    exact WSTS.canCover_refl W.step hbs
  | succ n ih =>
    rintro s ⟨b, hb, hbs⟩
    rw [backwardIter, Finset.mem_union, Finset.mem_biUnion] at hb
    rcases hb with hb_prev | ⟨x, hx, hbx⟩
    · exact ih s ⟨b, hb_prev, hbs⟩
    · have hpred : s ∈ PredStar W.step (upwardClosure {x}) := W.predBasis_sound hpb ⟨b, hbx, hbs⟩
      obtain ⟨y, ⟨x₀, hx₀, hxy⟩, hreach⟩ := hpred
      rw [Set.mem_singleton_iff] at hx₀
      rw [hx₀] at hxy
      obtain ⟨z, hreach_z, htz⟩ := ih y ⟨x, hx, hxy⟩
      exact ⟨z, hreach.trans hreach_z, htz⟩

/-- Completeness of `backwardIter`: every coverable state `s` is dominated in finitely many steps. -/
theorem backwardIter_complete {S : Type*} [Preorder S] [DecidableEq S] (W : WSTS S)
    {pb : S → Finset S} (hpb : W.HasPredBasis pb) {s t : S} (hcov : WSTS.CanCover W.step s t) :
    ∃ n : ℕ, ∃ b ∈ backwardIter pb t n, b ≤ s := by
  obtain ⟨t', hreach, htt'⟩ := hcov
  suffices hgen : ∀ {s₁ s₂ : S}, Relation.ReflTransGen W.step s₁ s₂ →
      ∀ m : ℕ, (∃ b ∈ backwardIter pb t m, b ≤ s₂) →
        ∃ n : ℕ, ∃ b ∈ backwardIter pb t n, b ≤ s₁ from
    hgen hreach 0 ⟨t, by simp [backwardIter], htt'⟩
  intro s₁ s₂ hreach
  induction hreach using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro m hm
    exact ⟨m, hm⟩
  | @head a c hac hrest ih =>
    intro m hm
    obtain ⟨n, b, hbn, hbc⟩ := ih m hm
    have ha_mem : a ∈ upwardClosure ({b} ∪ Pred W.step (upwardClosure {b})) :=
      ⟨a, Or.inr ⟨c, ⟨b, rfl, hbc⟩, hac⟩, le_rfl⟩
    obtain ⟨b', hb', hba⟩ := (hpb b a).mpr ha_mem
    refine ⟨n + 1, b', ?_, hba⟩
    rw [backwardIter, Finset.mem_union]
    exact Or.inr (Finset.mem_biUnion.mpr ⟨b, hbn, hb'⟩)

/-- Boolean stabilization predicate at index `n`: every element of `K_{n+1}` is already in `↑K_n`. -/
def StabilizesAt {S : Type*} [Preorder S] [DecidableEq S]
    (pb : S → Finset S) (t : S) (n : ℕ) : Prop :=
  ∀ x ∈ backwardIter pb t (n + 1), ∃ y ∈ backwardIter pb t n, y ≤ x

/-- Computable `Decidable` instance for `StabilizesAt` whenever `(· ≤ ·)` is decidable. -/
instance instDecidableStabilizesAt {S : Type*} [Preorder S] [DecidableEq S]
    [DecidableRel ((· ≤ ·) : S → S → Prop)] (pb : S → Finset S) (t : S) (n : ℕ) :
    Decidable (StabilizesAt pb t n) :=
  inferInstanceAs (Decidable (∀ x ∈ backwardIter pb t (n + 1), ∃ y ∈ backwardIter pb t n, y ≤ x))

/-- Upward monotonicity of `pb` with respect to the state order. -/
theorem WSTS.predBasis_mono {S : Type*} [Preorder S] (W : WSTS S) {pb : S → Finset S}
    (hpb : W.HasPredBasis pb) {y z x : S} (hyz : y ≤ z) (hx : x ∈ pb z) :
    ∃ b ∈ pb y, b ≤ x := by
  obtain ⟨x₀, hx₀_mem, hx₀⟩ := (hpb z x).mp ⟨x, hx, le_rfl⟩
  rcases hx₀_mem with hself | ⟨z', ⟨u, hu, huz'⟩, hstep⟩
  · rw [Set.mem_singleton_iff] at hself
    subst hself
    exact (hpb y x).mpr ⟨y, Or.inl rfl, le_trans hyz hx₀⟩
  · rw [Set.mem_singleton_iff] at hu
    subst hu
    exact (hpb y x).mpr ⟨x₀, Or.inr ⟨z', ⟨y, rfl, le_trans hyz huz'⟩, hstep⟩, hx₀⟩

/-- Once `StabilizesAt pb t N` holds, all later iterates have the exact same upward closure. -/
theorem stabilizesAt_persists {S : Type*} [Preorder S] [DecidableEq S] (W : WSTS S)
    {pb : S → Finset S} (hpb : W.HasPredBasis pb) {t : S} {N : ℕ}
    (hstab : StabilizesAt pb t N) :
    ∀ m : ℕ, N ≤ m → ∀ x ∈ backwardIter pb t m, ∃ y ∈ backwardIter pb t N, y ≤ x := by
  have hsucc : ∀ n, StabilizesAt pb t n → StabilizesAt pb t (n + 1) := by
    intro n hn x hx
    rw [backwardIter, Finset.mem_union, Finset.mem_biUnion] at hx
    rcases hx with hx_n1 | ⟨z, hz_n1, hxz⟩
    · exact ⟨x, hx_n1, le_rfl⟩
    · obtain ⟨y₀, hy₀_n, hy₀z⟩ := hn z hz_n1
      obtain ⟨b, hby₀, hbx⟩ := W.predBasis_mono hpb hy₀z hxz
      exact ⟨b, Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨y₀, hy₀_n, hby₀⟩)), hbx⟩
  have hall : ∀ k : ℕ, StabilizesAt pb t (N + k) := by
    intro k
    induction k with
    | zero => exact hstab
    | succ k ih => exact hsucc (N + k) ih
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => intro x hx; exact ⟨x, hx, le_rfl⟩
  | succ k ih =>
    intro x hx
    obtain ⟨z, hz, hzx⟩ := hall k x hx
    obtain ⟨y, hy, hyz⟩ := ih (Nat.le_add_right N k) z hz
    exact ⟨y, hy, le_trans hyz hzx⟩

/-- **Termination of Backward Coverability (Finkel & Schnoebelen 2001, Theorem 3.6):**
Every effective WSTS backward iteration stabilizes at some finite index `N`. -/
theorem backwardIter_stabilizes {S : Type*} [Preorder S] [DecidableEq S] (W : WSTS S)
    (pb : S → Finset S) (t : S) : ∃ N : ℕ, StabilizesAt pb t N := by
  let I : ℕ → Set S := fun n => upwardClosure (backwardIter pb t n : Set S)
  have hU : ∀ n, IsUpperSet (I n) := fun n => isUpperSet_upwardClosure _
  have hmono : ∀ n, I n ⊆ I (n + 1) := fun n =>
    upwardClosure_mono (Finset.coe_subset.mpr (backwardIter_mono pb t n))
  obtain ⟨N, hN⟩ := upperSet_chain_stabilizes W.wqo I hU hmono
  refine ⟨N, fun x hx => ?_⟩
  have hx_mem : x ∈ I (N + 1) := ⟨x, hx, le_rfl⟩
  rw [hN (N + 1) (Nat.le_succ N)] at hx_mem
  obtain ⟨y, hy, hyx⟩ := hx_mem
  exact ⟨y, hy, hyx⟩

/-- Exactness of backward coverability at any stabilized iterate `N`. -/
theorem backwardIter_correct_at {S : Type*} [Preorder S] [DecidableEq S] (W : WSTS S)
    {pb : S → Finset S} (hpb : W.HasPredBasis pb) {t : S} {N : ℕ}
    (hstab : StabilizesAt pb t N) (s : S) :
    WSTS.CanCover W.step s t ↔ ∃ b ∈ backwardIter pb t N, b ≤ s := by
  constructor
  · intro hcov
    obtain ⟨n, b, hbn, hbs⟩ := backwardIter_complete W hpb hcov
    rcases le_or_gt n N with hle | hgt
    · exact ⟨b, backwardIter_mono_le pb t hle hbn, hbs⟩
    · obtain ⟨y, hyN, hyb⟩ := stabilizesAt_persists W hpb hstab n (le_of_lt hgt) b hbn
      exact ⟨y, hyN, le_trans hyb hbs⟩
  · exact backwardIter_sound W hpb t N s

/-- Total computable stabilization index obtained by bounded search (`Nat.find`). -/
def backwardCoverIdx {S : Type*} [Preorder S] [DecidableEq S]
    [DecidableRel ((· ≤ ·) : S → S → Prop)] (W : WSTS S) (pb : S → Finset S) (t : S) : ℕ :=
  Nat.find (backwardIter_stabilizes W pb t)

/-- Total computable backward coverability decision procedure returning `true` iff `s` covers `t`. -/
def backwardCoverDecide {S : Type*} [Preorder S] [DecidableEq S]
    [DecidableRel ((· ≤ ·) : S → S → Prop)] (W : WSTS S) (pb : S → Finset S) (s t : S) : Bool :=
  decide (∃ b ∈ backwardIter pb t (backwardCoverIdx W pb t), b ≤ s)

/-- Soundness and completeness of `backwardCoverDecide`. -/
theorem backwardCoverDecide_eq_true_iff {S : Type*} [Preorder S] [DecidableEq S]
    [DecidableRel ((· ≤ ·) : S → S → Prop)] (W : WSTS S) {pb : S → Finset S}
    (hpb : W.HasPredBasis pb) (s t : S) :
    backwardCoverDecide W pb s t = true ↔ WSTS.CanCover W.step s t := by
  have hstab : StabilizesAt pb t (backwardCoverIdx W pb t) :=
    Nat.find_spec (backwardIter_stabilizes W pb t)
  rw [backwardCoverDecide, decide_eq_true_eq, backwardIter_correct_at W hpb hstab s]

/-- **General WSTS Coverability Decidability Theorem (Finkel & Schnoebelen 2001):**
Every WSTS with decidable ordering and an effective finite predecessor basis has decidable
coverability. -/
def canCover_decidable {S : Type*} [Preorder S] [DecidableEq S]
    [DecidableRel ((· ≤ ·) : S → S → Prop)] (W : WSTS S) {pb : S → Finset S}
    (hpb : W.HasPredBasis pb) (s t : S) : Decidable (WSTS.CanCover W.step s t) :=
  decidable_of_bool (backwardCoverDecide W pb s t) (backwardCoverDecide_eq_true_iff W hpb s t)

/-! ### Closing `atlas-lean` `WSTS.lean` Non-Goal on Place/Transition Petri Nets -/

/-- Weighted place/transition Petri net over finite place type `P` and finite transition type `T`. -/
structure PTNet (P T : Type*) [Fintype P] [Fintype T] where
  -- Input arc weights from places to transitions.
  input : P → T → ℕ
  -- Output arc weights from transitions to places.
  output : T → P → ℕ

namespace PTNet

/-- A Petri-net marking assigning a natural token count to each place. -/
abbrev Marking (P : Type*) := P → ℕ

/-- A transition `t` is enabled at marking `M` iff `M p ≥ input p t` at all places `p`. -/
def Enabled {P T : Type*} [Fintype P] [Fintype T] (N : PTNet P T) (M : Marking P) (t : T) :
    Prop :=
  ∀ p : P, N.input p t ≤ M p

/-- Firing transition `t` from marking `M` yields `M'` when enabled. -/
def Step {P T : Type*} [Fintype P] [Fintype T] (N : PTNet P T)
    (M : Marking P) (t : T) (M' : Marking P) : Prop :=
  N.Enabled M t ∧ ∀ p : P, M' p = M p - N.input p t + N.output t p

/-- Unlabelled one-step Petri net firing relation. -/
def UnlabelledStep {P T : Type*} [Fintype P] [Fintype T] (N : PTNet P T)
    (M M' : Marking P) : Prop :=
  ∃ t : T, N.Step M t M'

/-- Firing is strongly upward compatible with componentwise marking order. -/
theorem stronglyCompatible {P T : Type*} [Fintype P] [Fintype T] (N : PTNet P T) :
    WSTS.StronglyCompatible N.UnlabelledStep := by
  rintro M₁ M₂ M₁' hle ⟨t, hen, hpost⟩
  refine ⟨fun p => M₂ p - N.input p t + N.output t p, ⟨t, fun p => le_trans (hen p) (hle p),
    fun _ => rfl⟩, fun p => ?_⟩
  rw [hpost p]
  have h2 : M₁ p ≤ M₂ p := hle p
  exact Nat.add_le_add_right (Nat.sub_le_sub_right h2 (N.input p t)) (N.output t p)

/-- WSTS induced by a finite place/transition Petri net (using Dickson's Lemma for `P → ℕ`). -/
def toWSTS {P T : Type*} [Fintype P] [Fintype T] (N : PTNet P T) : WSTS (Marking P) where
  step := N.UnlabelledStep
  wqo := wellQuasiOrdered_le
  compat := WSTS.StronglyCompatible.compat N.stronglyCompatible

/-- Minimal predecessor marking for transition `t` to cover target marking `M`. -/
def predVec {P T : Type*} [Fintype P] [Fintype T] (N : PTNet P T) (t : T)
    (M : Marking P) : Marking P :=
  fun p => (M p - N.output t p) + N.input p t

/-- Effective finite predecessor basis `predBasis N M` for `PTNet`. -/
noncomputable def predBasis {P T : Type*} [Fintype P] [Fintype T]
    (N : PTNet P T) (M : Marking P) : Finset (Marking P) := by
  classical
  exact insert M (Finset.univ.image (fun t : T => N.predVec t M))

/-- Proof that `PTNet.predBasis` satisfies `WSTS.HasPredBasis` for `N.toWSTS`. -/
theorem hasPredBasis {P T : Type*} [Fintype P] [Fintype T] (N : PTNet P T) :
    N.toWSTS.HasPredBasis N.predBasis := by
  classical
  intro M M₁
  constructor
  · rintro ⟨b, hb, hbM₁⟩
    rw [predBasis, Finset.mem_insert, Finset.mem_image] at hb
    rcases hb with rfl | ⟨t, _, rfl⟩
    · exact ⟨b, Or.inl rfl, hbM₁⟩
    · let M' : Marking P := fun p => (M p - N.output t p) + N.output t p
      refine ⟨N.predVec t M, Or.inr ⟨M', ⟨M, rfl, fun p => by dsimp [M']; omega⟩,
        ⟨t, fun p => by dsimp [predVec]; omega, fun p => ?_⟩⟩, hbM₁⟩
      dsimp [M', predVec]
      omega
  · rintro ⟨M₀, hM₀_mem, hM₀M₁⟩
    rcases hM₀_mem with hself | ⟨M', ⟨M₂, hM₂, hMM'⟩, ⟨t, hen, hpost⟩⟩
    · rw [Set.mem_singleton_iff] at hself
      rw [hself] at hM₀M₁
      exact ⟨M, Finset.mem_insert_self M _, hM₀M₁⟩
    · rw [Set.mem_singleton_iff] at hM₂
      rw [hM₂] at hMM'
      refine ⟨N.predVec t M, ?_, fun p => ?_⟩
      · rw [predBasis, Finset.mem_insert, Finset.mem_image]
        exact Or.inr ⟨t, Finset.mem_univ t, rfl⟩
      · have h1 : N.input p t ≤ M₀ p := hen p
        have h2 : M' p = M₀ p - N.input p t + N.output t p := hpost p
        have h3 : M p ≤ M' p := hMM' p
        have h4 : M₀ p ≤ M₁ p := hM₀M₁ p
        rw [h2] at h3
        dsimp only [predVec]
        by_cases hle : N.output t p ≤ M p
        · omega
        · have hsub0 : M p - N.output t p = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_ge hle)
          omega

/-- **Petri-Net Backward Coverability Decidability (Closing `atlas-lean` `WSTS.lean` Non-Goal):**
Coverability in any weighted place/transition Petri net is decidable via backward coverability. -/
noncomputable def coverability_decidable {P T : Type*} [Fintype P] [Fintype T]
    (N : PTNet P T) (M₀ Mtarget : Marking P) :
    Decidable (WSTS.CanCover N.UnlabelledStep M₀ Mtarget) := by
  classical
  exact canCover_decidable N.toWSTS N.hasPredBasis M₀ Mtarget

end PTNet

/-! ## Section 3: Lossy Channel Systems (`Abdulla & Jonsson 1996`) -/

/-- Operations on finite FIFO channels `C` over message alphabet `Msg`. -/
inductive LCSOp (C Msg : Type) : Type where
  -- Internal transition without channel I/O.
  | nop : LCSOp C Msg
  -- Enqueue message `a` at the tail of channel `c`.
  | send (c : C) (a : Msg) : LCSOp C Msg
  -- Dequeue message `a` from the head of channel `c`.
  | recv (c : C) (a : Msg) : LCSOp C Msg
  deriving DecidableEq, Repr

/-- A transition rule `(src, op, dst)` of a lossy channel system. -/
structure LCSRule (Q C Msg : Type) : Type where
  -- Source control state.
  src : Q
  -- Channel operation executed by the rule.
  op : LCSOp C Msg
  -- Target control state.
  dst : Q
  deriving DecidableEq, Repr

/-- A finite-state lossy channel system (`Abdulla & Jonsson 1996`). -/
structure LCS (Q C Msg : Type) : Type where
  -- Finite list of transition rules.
  rules : List (LCSRule Q C Msg)
  deriving DecidableEq, Repr

/-- A configuration `(state, buf)` of a lossy channel system. -/
@[ext]
structure LCSConfig (Q C Msg : Type) : Type where
  -- Current control state.
  state : Q
  -- Current FIFO buffer contents per channel (head first).
  buf : C → List Msg

/-- Channel-wise subword order on LCS configurations: identical control states and `List.Sublist`
on every channel buffer. -/
instance instPreorderLCSConfig {Q C Msg : Type} : Preorder (LCSConfig Q C Msg) where
  le x y := x.state = y.state ∧ ∀ c : C, List.Sublist (x.buf c) (y.buf c)
  le_refl x := ⟨rfl, fun _ => List.Sublist.refl _⟩
  le_trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, fun c => List.Sublist.trans (h1.2 c) (h2.2 c)⟩

/-- Antisymmetry of `LCSConfig` subword order, making it a `PartialOrder`. -/
instance instPartialOrderLCSConfig {Q C Msg : Type} : PartialOrder (LCSConfig Q C Msg) where
  le_antisymm x y hxy hyx := by
    cases x
    cases y
    congr 1
    · exact hxy.1
    · exact funext fun c => List.Sublist.antisymm (hxy.2 c) (hyx.2 c)

/-- Computable Boolean check for `List.Sublist`. -/
def sublistBool {α : Type} [DecidableEq α] : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys =>
      if x = y then sublistBool xs ys || sublistBool (x :: xs) ys
      else sublistBool (x :: xs) ys

/-- Soundness and completeness of `sublistBool` against `List.Sublist`. -/
theorem sublistBool_eq_true_iff {α : Type} [DecidableEq α] (xs ys : List α) :
    sublistBool xs ys = true ↔ List.Sublist xs ys := by
  induction ys generalizing xs with
  | nil =>
    cases xs with
    | nil => simp [sublistBool]
    | cons x xs => simp [sublistBool]
  | cons y ys ih =>
    cases xs with
    | nil => simp [sublistBool]
    | cons x xs =>
      simp only [sublistBool]
      split_ifs with hxy
      · subst hxy
        simp only [Bool.or_eq_true, ih]
        constructor
        · rintro (h | h)
          · exact List.Sublist.cons_cons x h
          · exact List.Sublist.cons x h
        · intro h
          cases h with
          | cons _ h' => exact Or.inr h'
          | cons_cons _ h' => exact Or.inl h'
      · simp only [ih]
        constructor
        · exact List.Sublist.cons y
        · intro h
          cases h with
          | cons _ h' => exact h'
          | cons_cons => exact absurd rfl hxy

/-- Decidable `LCSConfig` subword ordering when `Q`, `C`, and `Msg` have decidable equality and `C`
is finite. -/
instance instDecidableLeLCSConfig {Q C Msg : Type} [DecidableEq Q] [Fintype C] [DecidableEq Msg] :
    DecidableRel ((· ≤ ·) : LCSConfig Q C Msg → LCSConfig Q C Msg → Prop) :=
  fun x y => decidable_of_iff (x.state = y.state ∧ ∀ c : C, sublistBool (x.buf c) (y.buf c) = true)
    (by
      constructor
      · rintro ⟨hs, hb⟩
        exact ⟨hs, fun c => (sublistBool_eq_true_iff _ _).mp (hb c)⟩
      · rintro ⟨hs, hb⟩
        exact ⟨hs, fun c => (sublistBool_eq_true_iff _ _).mpr (hb c)⟩)

/-- Equivalence between `PNP.Dershowitz82TermOrderCore.ListEmb (@Eq α)` and `List.Sublist`. -/
theorem listEmb_eq_iff_sublist {α : Type} {xs ys : List α} :
    PNP.Dershowitz82TermOrderCore.ListEmb (@Eq α) xs ys ↔ List.Sublist xs ys := by
  constructor
  · intro h
    induction h with
    | nil => exact List.Sublist.refl []
    | skip b _ ih => exact List.Sublist.cons b ih
    | cons hab _ ih => subst hab; exact List.Sublist.cons_cons _ ih
  · intro h
    induction h with
    | slnil => exact PNP.Dershowitz82TermOrderCore.ListEmb.nil
    | cons b _ ih => exact PNP.Dershowitz82TermOrderCore.ListEmb.skip b ih
    | cons_cons a _ ih => exact PNP.Dershowitz82TermOrderCore.ListEmb.cons rfl ih

/-- **Higman's Lemma in `List.Sublist` Form:** Over any finite alphabet `Msg`, `List.Sublist` is a
well-quasi-order. -/
theorem listSublist_wqo {Msg : Type} [Finite Msg] :
    WellQuasiOrdered (List.Sublist : List Msg → List Msg → Prop) := by
  intro f
  obtain ⟨i, j, hij, hemb⟩ := PNP.Dershowitz82KruskalAndSimplCore.higman_finite_alphabet Msg f
  exact ⟨i, j, hij, listEmb_eq_iff_sublist.mp hemb⟩

/-- **Higman–Dickson WQO Theorem for LCS Configurations:** `(LCSConfig Q C Msg, ≤)` is a
well-quasi-order whenever `Q`, `C`, and `Msg` are finite. -/
theorem lcsConfig_wqo {Q C Msg : Type} [Finite Q] [Finite C] [Finite Msg] :
    WellQuasiOrdered ((· ≤ ·) : LCSConfig Q C Msg → LCSConfig Q C Msg → Prop) := by
  let _ : Preorder Q := { le := @Eq Q, le_refl := fun _ => rfl, le_trans := fun _ _ _ => Eq.trans }
  let _ : Preorder (List Msg) :=
    { le := List.Sublist, le_refl := List.Sublist.refl, le_trans := fun _ _ _ => List.Sublist.trans }
  let _ : WellQuasiOrderedLE Q := ⟨Finite.wellQuasiOrdered (@Eq Q)⟩
  let _ : WellQuasiOrderedLE (List Msg) := ⟨listSublist_wqo⟩
  let e : LCSConfig Q C Msg ≃o Q × (C → List Msg) :=
    { toFun := fun x => (x.state, x.buf)
      invFun := fun p => ⟨p.1, p.2⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl
      map_rel_iff' := fun {x y} => by
        change (x.state = y.state ∧ ∀ c, List.Sublist (x.buf c) (y.buf c)) ↔
          x.state = y.state ∧ ∀ c, List.Sublist (x.buf c) (y.buf c)
        rfl }
  have hwqo_prod : WellQuasiOrderedLE (Q × (C → List Msg)) := inferInstance
  exact (e.wellQuasiOrderedLE_iff.mpr hwqo_prod).wqo

namespace LCS

/-- Update channel `c` buffer function by setting it to `w`. -/
def updBuf {C Msg : Type} [DecidableEq C] (b : C → List Msg) (c : C) (w : List Msg) : C → List Msg :=
  fun d => if d = c then w else b d

/-- Exact (lossless) step of a rule `(src, op, dst)` in an `LCS`. -/
inductive PerfectStep {Q C Msg : Type} [DecidableEq C] (L : LCS Q C Msg) :
    LCSConfig Q C Msg → LCSConfig Q C Msg → Prop where
  | nop {q q' : Q} {b : C → List Msg} (hr : ⟨q, .nop, q'⟩ ∈ L.rules) :
      PerfectStep L ⟨q, b⟩ ⟨q', b⟩
  | send {q q' : Q} {b : C → List Msg} {c : C} {a : Msg} (hr : ⟨q, .send c a, q'⟩ ∈ L.rules) :
      PerfectStep L ⟨q, b⟩ ⟨q', updBuf b c (b c ++ [a])⟩
  | recv {q q' : Q} {b : C → List Msg} {c : C} {a : Msg} {rest : List Msg}
      (hr : ⟨q, .recv c a, q'⟩ ∈ L.rules) (hb : b c = a :: rest) :
      PerfectStep L ⟨q, b⟩ ⟨q', updBuf b c rest⟩

/-- Single-message loss step on channel `c`: drops one element `a` from `pre ++ a :: suf`. -/
inductive DropStep {Q C Msg : Type} [DecidableEq C] :
    LCSConfig Q C Msg → LCSConfig Q C Msg → Prop where
  | drop {q : Q} {b : C → List Msg} {c : C} {pre suf : List Msg} {a : Msg}
      (hb : b c = pre ++ a :: suf) :
      DropStep ⟨q, b⟩ ⟨q, updBuf b c (pre ++ suf)⟩

/-- One-step relation of a lossy channel system: either an exact transition or a message drop. -/
def LossyStep {Q C Msg : Type} [DecidableEq C] (L : LCS Q C Msg)
    (x y : LCSConfig Q C Msg) : Prop :=
  L.PerfectStep x y ∨ DropStep x y

private theorem reflTransGen_mono {α : Type*} {r s : α → α → Prop}
    (hp : ∀ a b, r a b → s a b) {a b : α} (h : Relation.ReflTransGen r a b) :
    Relation.ReflTransGen s a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (hp _ _ hbc)

/-- Dropping arbitrary prefix/sublist messages in `DropStep` reaches any sublist
`List.Sublist u (b c)`. -/
theorem dropStep_of_sublist {Q C Msg : Type} [DecidableEq C] {q : Q} {b : C → List Msg}
    {c : C} {u : List Msg} (hsub : List.Sublist u (b c)) :
    Relation.ReflTransGen (DropStep (Q := Q) (C := C) (Msg := Msg)) ⟨q, b⟩ ⟨q, updBuf b c u⟩ := by
  suffices hgen : ∀ (v pre u : List Msg) (b : C → List Msg), b c = pre ++ v → List.Sublist u v →
      Relation.ReflTransGen (DropStep (Q := Q) (C := C) (Msg := Msg)) ⟨q, b⟩ ⟨q, updBuf b c (pre ++ u)⟩ by
    simpa using hgen (b c) [] u b rfl hsub
  intro v
  induction v with
  | nil =>
    intro pre u b hbc huv
    cases huv
    have hupd : updBuf b c (pre ++ []) = b := by
      funext d
      by_cases hdc : d = c
      · subst hdc; simp [updBuf, hbc]
      · simp [updBuf, hdc]
    rw [hupd]
  | cons a v' ih =>
    intro pre u b hbc huv
    cases huv with
    | cons _ h' =>
      have hstep : DropStep ⟨q, b⟩ ⟨q, updBuf b c (pre ++ v')⟩ := DropStep.drop hbc
      have hrest := ih pre u (updBuf b c (pre ++ v')) (by simp [updBuf]) h'
      have heq : updBuf (updBuf b c (pre ++ v')) c (pre ++ u) = updBuf b c (pre ++ u) := by
        funext d; by_cases hdc : d = c <;> simp [updBuf, hdc]
      rw [heq] at hrest
      exact Relation.ReflTransGen.head hstep hrest
    | cons_cons _ h' =>
      rename_i u'
      have hbc' : b c = (pre ++ [a]) ++ v' := by
        rw [hbc, List.append_assoc, List.singleton_append]
      simpa [List.append_assoc] using ih (pre ++ [a]) u' b hbc' h'

/-- Dropping across all channels reaches any smaller configuration `x ≤ y` via `LossyStep*`. -/
theorem lossyStep_down {Q C Msg : Type} [Fintype C] [DecidableEq C] (L : LCS Q C Msg)
    {x y : LCSConfig Q C Msg} (hle : x ≤ y) :
    Relation.ReflTransGen L.LossyStep y x := by
  rcases x with ⟨qx, bx⟩
  rcases y with ⟨qy, by_⟩
  rcases hle with ⟨rfl, hsub⟩
  have hdrop : ∀ (cs : List C) (cur : C → List Msg),
      (∀ c, c ∉ cs → cur c = bx c) → (∀ c, List.Sublist (bx c) (cur c)) →
      Relation.ReflTransGen (DropStep (Q := Q) (C := C) (Msg := Msg)) ⟨qx, cur⟩ ⟨qx, bx⟩ := by
    intro cs
    induction cs with
    | nil =>
      intro cur hrest _
      have heq : cur = bx := funext fun c => hrest c List.not_mem_nil
      rw [heq]
    | cons c cs ih =>
      intro cur hrest hsub_cur
      have h1 : Relation.ReflTransGen (DropStep (Q := Q) (C := C) (Msg := Msg))
          ⟨qx, cur⟩ ⟨qx, updBuf cur c (bx c)⟩ :=
        dropStep_of_sublist (hsub_cur c)
      have h2 : Relation.ReflTransGen (DropStep (Q := Q) (C := C) (Msg := Msg))
          ⟨qx, updBuf cur c (bx c)⟩ ⟨qx, bx⟩ := by
        refine ih (updBuf cur c (bx c)) ?_ ?_
        · intro d hd
          by_cases hdc : d = c
          · subst hdc; simp [updBuf]
          · simp [updBuf, hdc]
            exact hrest d (fun hmem => (List.mem_cons.mp hmem).elim hdc hd)
        · intro d
          by_cases hdc : d = c
          · subst hdc; simp [updBuf]
          · simp [updBuf, hdc]; exact hsub_cur d
      exact h1.trans h2
  have hdrops := hdrop (Finset.univ : Finset C).toList by_
    (fun c hc => absurd (Finset.mem_toList.mpr (Finset.mem_univ c)) hc) hsub
  exact reflTransGen_mono (fun _ _ h => Or.inr h) hdrops

/-- Helper: if `List.Sublist (a :: rest) ys`, then `ys` decomposes as `pre ++ a :: suf` with
`List.Sublist rest suf`. -/
private theorem sublist_cons_split {α : Type} {a : α} {rest ys : List α}
    (h : List.Sublist (a :: rest) ys) : ∃ pre suf, ys = pre ++ a :: suf ∧ List.Sublist rest suf := by
  induction ys with
  | nil => cases h
  | cons y ys' ih =>
    cases h with
    | cons _ h' =>
      obtain ⟨pre, suf, heq, hsub⟩ := ih h'
      exact ⟨y :: pre, suf, by simp [heq], hsub⟩
    | cons_cons _ h' =>
      exact ⟨[], ys', rfl, h'⟩

/-- Upward compatibility of `LCS.LossyStep` with the subword order on configurations. -/
theorem compat {Q C Msg : Type} [DecidableEq C] (L : LCS Q C Msg)
    {s t s' : LCSConfig Q C Msg} (hle : s ≤ t) (hstep : L.LossyStep s s') :
    ∃ t', Relation.ReflTransGen L.LossyStep t t' ∧ s' ≤ t' := by
  rcases hle with ⟨hst_q, hst_b⟩
  rcases s with ⟨qs, bs⟩
  rcases t with ⟨qt, bt⟩
  dsimp at hst_q hst_b
  subst hst_q
  rcases hstep with hperf | hdrop
  · cases hperf with
    | @nop _ q' _ hr =>
      exact ⟨⟨q', bt⟩, Relation.ReflTransGen.single (Or.inl (PerfectStep.nop hr)), ⟨rfl, hst_b⟩⟩
    | @send _ q' _ c a hr =>
      refine ⟨⟨q', updBuf bt c (bt c ++ [a])⟩,
        Relation.ReflTransGen.single (Or.inl (PerfectStep.send hr)), ⟨rfl, fun d => ?_⟩⟩
      by_cases hdc : d = c
      · subst hdc; simp only [updBuf, ↓reduceIte]; exact (hst_b d).append (List.Sublist.refl [a])
      · simp only [updBuf, hdc, ↓reduceIte]; exact hst_b d
    | @recv _ q' _ c a rest hr hbs =>
      have hcons : List.Sublist (a :: rest) (bt c) := hbs ▸ hst_b c
      obtain ⟨pre, suf, hbt, hrest⟩ := sublist_cons_split hcons
      have hdrop_pre : Relation.ReflTransGen (DropStep (Q := Q) (C := C) (Msg := Msg))
          ⟨qs, bt⟩ ⟨qs, updBuf bt c (a :: suf)⟩ := by
        have hsub_asuf : List.Sublist (a :: suf) (bt c) := by
          rw [hbt]; exact List.sublist_append_right pre (a :: suf)
        exact dropStep_of_sublist hsub_asuf
      have hrecv_step : L.PerfectStep ⟨qs, updBuf bt c (a :: suf)⟩
          ⟨q', updBuf (updBuf bt c (a :: suf)) c suf⟩ :=
        PerfectStep.recv hr (by simp [updBuf])
      have hreach : Relation.ReflTransGen L.LossyStep ⟨qs, bt⟩
          ⟨q', updBuf (updBuf bt c (a :: suf)) c suf⟩ :=
        (reflTransGen_mono (fun _ _ h => Or.inr h) hdrop_pre).tail (Or.inl hrecv_step)
      refine ⟨⟨q', updBuf (updBuf bt c (a :: suf)) c suf⟩, hreach, ⟨rfl, fun d => ?_⟩⟩
      by_cases hdc : d = c
      · subst hdc; simp [updBuf, hrest]
      · simp [updBuf, hdc]; exact hst_b d
  · cases hdrop with
    | @drop _ _ c pre suf a hbs =>
      have hsub : List.Sublist (pre ++ suf) (bt c) := by
        have h1 : List.Sublist (pre ++ suf) (bs c) := by
          rw [hbs]
          exact List.Sublist.append_left (List.Sublist.cons a (List.Sublist.refl suf)) pre
        exact List.Sublist.trans h1 (hst_b c)
      exact ⟨⟨qs, bt⟩, Relation.ReflTransGen.refl, ⟨rfl, fun d => by
        by_cases hdc : d = c
        · subst hdc; simpa [updBuf] using hsub
        · simp [updBuf, hdc]; exact hst_b d⟩⟩

/-- **Lossy Channel System as a WSTS (`Abdulla & Jonsson 1996`):**
Every finite-state lossy channel system induces a WSTS under the subword ordering. -/
def toWSTS {Q C Msg : Type} [Finite Q] [Finite C] [DecidableEq C] [Finite Msg]
    (L : LCS Q C Msg) : WSTS (LCSConfig Q C Msg) where
  step := L.LossyStep
  wqo := lcsConfig_wqo
  compat := L.compat

/-- Candidate minimal predecessor buffers generated by rule `r` for target `c_target`. -/
def rulePreds {Q C Msg : Type} [DecidableEq Q] [DecidableEq C] [DecidableEq Msg]
    (r : LCSRule Q C Msg) (c_target : LCSConfig Q C Msg) : List (LCSConfig Q C Msg) :=
  if r.dst = c_target.state then
    match r.op with
    | .nop => [⟨r.src, c_target.buf⟩]
    | .send c a =>
      let stay : LCSConfig Q C Msg := ⟨r.src, c_target.buf⟩
      match (c_target.buf c).reverse with
      | last :: revInit =>
        if last = a then [stay, ⟨r.src, updBuf c_target.buf c revInit.reverse⟩] else [stay]
      | [] => [stay]
    | .recv c a => [⟨r.src, updBuf c_target.buf c (a :: c_target.buf c)⟩]
  else []

/-- Effective reflexive finite predecessor basis for a lossy channel system. -/
noncomputable def predBasis {Q C Msg : Type} [DecidableEq Q] [DecidableEq C] [DecidableEq Msg]
    (L : LCS Q C Msg) (c_target : LCSConfig Q C Msg) : Finset (LCSConfig Q C Msg) := by
  classical
  exact insert c_target (L.rules.flatMap fun r => rulePreds r c_target).toFinset

/-- Subword inversion for `List.Sublist u (v ++ [a])`. -/
private theorem sublist_append_singleton_iff {α : Type} {u v : List α} {a : α} :
    List.Sublist u (v ++ [a]) ↔ List.Sublist u v ∨ ∃ u', u = u' ++ [a] ∧ List.Sublist u' v := by
  constructor
  · intro h
    induction v generalizing u with
    | nil =>
      cases h with
      | cons _ h' => cases h'; exact Or.inl (List.Sublist.refl [])
      | cons_cons _ h' => cases h'; exact Or.inr ⟨[], rfl, List.Sublist.refl []⟩
    | cons y ys ih =>
      cases h with
      | cons _ h' =>
        rcases ih h' with h1 | ⟨u', rfl, h2⟩
        · exact Or.inl (List.Sublist.cons y h1)
        · exact Or.inr ⟨u', rfl, List.Sublist.cons y h2⟩
      | cons_cons _ h' =>
        rcases ih h' with h1 | ⟨u', rfl, h2⟩
        · exact Or.inl (List.Sublist.cons_cons y h1)
        · exact Or.inr ⟨y :: u', rfl, List.Sublist.cons_cons y h2⟩
  · rintro (h | ⟨u', rfl, h⟩)
    · exact List.Sublist.trans h (List.sublist_append_left v [a])
    · exact h.append (List.Sublist.refl [a])

/-- Exact verification that `LCS.predBasis` satisfies `WSTS.HasPredBasis` for `L.toWSTS`. -/
theorem hasPredBasis {Q C Msg : Type} [Finite Q] [DecidableEq Q] [Finite C] [DecidableEq C]
    [Finite Msg] [DecidableEq Msg] (L : LCS Q C Msg) :
    L.toWSTS.HasPredBasis L.predBasis := by
  classical
  intro target s
  constructor
  · rintro ⟨b, hb, hbs⟩
    rw [predBasis, Finset.mem_insert, List.mem_toFinset, List.mem_flatMap] at hb
    rcases hb with rfl | ⟨r, hr, hmem⟩
    · exact ⟨b, Or.inl rfl, hbs⟩
    · rcases r with ⟨src, op, dst⟩
      dsimp [rulePreds] at hmem
      split_ifs at hmem with hdst
      · subst hdst
        cases op with
        | nop =>
          rw [List.mem_singleton] at hmem
          subst hmem
          exact ⟨⟨src, target.buf⟩,
            Or.inr ⟨target, ⟨target, rfl, le_rfl⟩, Or.inl (PerfectStep.nop hr)⟩, hbs⟩
        | send c a =>
          have hstep_stay : b = ⟨src, target.buf⟩ →
              s ∈ upwardClosure ({target} ∪ Pred L.toWSTS.step (upwardClosure {target})) := by
            rintro rfl
            refine ⟨⟨src, target.buf⟩,
              Or.inr ⟨⟨target.state, updBuf target.buf c (target.buf c ++ [a])⟩, ?_,
                Or.inl (PerfectStep.send hr)⟩, hbs⟩
            refine ⟨target, rfl, ⟨rfl, fun d => ?_⟩⟩
            by_cases hdc : d = c
            · subst hdc; simp [updBuf]
            · simp [updBuf, hdc]
          dsimp at hmem
          cases hrev : (target.buf c).reverse with
          | nil =>
            rw [hrev] at hmem
            rw [List.mem_singleton] at hmem
            exact hstep_stay hmem
          | cons last revInit =>
            rw [hrev] at hmem
            dsimp at hmem
            split_ifs at hmem with hlast
            · subst hlast
              rw [List.mem_cons, List.mem_singleton] at hmem
              rcases hmem with rfl | rfl
              · exact hstep_stay rfl
              · let b₀ : LCSConfig Q C Msg := ⟨src, updBuf target.buf c revInit.reverse⟩
                have hbuf : target.buf c = revInit.reverse ++ [last] := by
                  have := congrArg List.reverse hrev
                  simpa using this
                refine ⟨b₀, Or.inr ⟨⟨target.state, updBuf b₀.buf c (b₀.buf c ++ [last])⟩, ?_,
                  Or.inl (PerfectStep.send hr)⟩, hbs⟩
                refine ⟨target, rfl, ⟨rfl, fun d => ?_⟩⟩
                by_cases hdc : d = c
                · subst hdc; simp [b₀, updBuf, hbuf]
                · simp [b₀, updBuf, hdc]
            · rw [List.mem_singleton] at hmem
              exact hstep_stay hmem
        | recv c a =>
          rw [List.mem_singleton] at hmem
          subst hmem
          let b₀ : LCSConfig Q C Msg := ⟨src, updBuf target.buf c (a :: target.buf c)⟩
          refine ⟨b₀, Or.inr ⟨⟨target.state, updBuf b₀.buf c (target.buf c)⟩, ?_, ?_⟩, hbs⟩
          · refine ⟨target, rfl, ⟨rfl, fun d => ?_⟩⟩
            by_cases hdc : d = c
            · subst hdc; simp [updBuf]
            · simp [b₀, updBuf, hdc]
          · exact Or.inl (PerfectStep.recv (b := b₀.buf) hr (by simp [b₀, updBuf]))
      · cases hmem
  · rintro ⟨s₀, hs₀_mem, hs₀s⟩
    rcases hs₀_mem with hself | ⟨u', ⟨t₀, ht₀, htu⟩, hstep⟩
    · rw [Set.mem_singleton_iff] at hself
      rw [hself] at hs₀s
      exact ⟨target, Finset.mem_insert_self target _, hs₀s⟩
    · rw [Set.mem_singleton_iff] at ht₀
      rw [ht₀] at htu
      rcases hstep with hperf | hdrop
      · cases hperf with
        | @nop q q' b hr =>
          have hq : q' = target.state := htu.1.symm
          refine ⟨⟨q, target.buf⟩, ?_,
            ⟨hs₀s.1, fun d => List.Sublist.trans (htu.2 d) (hs₀s.2 d)⟩⟩
          rw [predBasis, Finset.mem_insert, List.mem_toFinset, List.mem_flatMap]
          exact Or.inr ⟨⟨q, .nop, q'⟩, hr, by simp [rulePreds, hq]⟩
        | @send q q' b c a hr =>
          have hq : q' = target.state := htu.1.symm
          have hc : List.Sublist (target.buf c) (b c ++ [a]) := by simpa [updBuf] using htu.2 c
          rcases sublist_append_singleton_iff.mp hc with hc_b | ⟨u, hu_eq, hu_b⟩
          · refine ⟨⟨q, target.buf⟩, ?_, ⟨hs₀s.1, fun d => ?_⟩⟩
            · rw [predBasis, Finset.mem_insert, List.mem_toFinset, List.mem_flatMap]
              refine Or.inr ⟨⟨q, .send c a, q'⟩, hr, ?_⟩
              simp only [rulePreds, hq, ↓reduceIte]
              cases hrev : (target.buf c).reverse with
              | nil => simp
              | cons last revInit =>
                dsimp
                split_ifs <;> simp
            · by_cases hdc : d = c
              · subst hdc; exact List.Sublist.trans hc_b (hs₀s.2 d)
              · have hd := htu.2 d
                simp [updBuf, hdc] at hd
                exact List.Sublist.trans hd (hs₀s.2 d)
          · have hrev : (target.buf c).reverse = a :: u.reverse := by
              rw [hu_eq, List.reverse_append, List.reverse_singleton, List.singleton_append]
            refine ⟨⟨q, updBuf target.buf c u⟩, ?_, ⟨hs₀s.1, fun d => ?_⟩⟩
            · rw [predBasis, Finset.mem_insert, List.mem_toFinset, List.mem_flatMap]
              refine Or.inr ⟨⟨q, .send c a, q'⟩, hr, ?_⟩
              simp only [rulePreds, hq, ↓reduceIte, hrev, ↓reduceIte, List.mem_cons]
              right
              simp [List.reverse_reverse]
            · by_cases hdc : d = c
              · subst hdc; simp [updBuf]; exact List.Sublist.trans hu_b (hs₀s.2 d)
              · have hd := htu.2 d
                simp [updBuf, hdc] at hd ⊢
                exact List.Sublist.trans hd (hs₀s.2 d)
        | @recv q q' b c a rest hr hbc =>
          have hq : q' = target.state := htu.1.symm
          have hc : List.Sublist (target.buf c) rest := by simpa [updBuf] using htu.2 c
          have hcons : List.Sublist (a :: target.buf c) (b c) := by
            rw [hbc]; exact List.Sublist.cons_cons a hc
          refine ⟨⟨q, updBuf target.buf c (a :: target.buf c)⟩, ?_, ⟨hs₀s.1, fun d => ?_⟩⟩
          · rw [predBasis, Finset.mem_insert, List.mem_toFinset, List.mem_flatMap]
            exact Or.inr ⟨⟨q, .recv c a, q'⟩, hr, by simp [rulePreds, hq]⟩
          · by_cases hdc : d = c
            · subst hdc; simp [updBuf]; exact List.Sublist.trans hcons (hs₀s.2 d)
            · have hd := htu.2 d
              simp [updBuf, hdc] at hd ⊢
              exact List.Sublist.trans hd (hs₀s.2 d)
      · cases hdrop with
        | @drop q b c pre suf a hbc =>
          have hq : q = target.state := htu.1.symm
          have hle_tb : target ≤ ⟨q, b⟩ := by
            refine ⟨hq.symm, fun d => ?_⟩
            by_cases hdc : d = c
            · subst hdc
              have hd : List.Sublist (target.buf d) (pre ++ suf) := by simpa [updBuf] using htu.2 d
              have hdrop_sub : List.Sublist (pre ++ suf) (b d) := by
                rw [hbc]
                exact List.Sublist.append_left (List.Sublist.cons a (List.Sublist.refl suf)) pre
              exact List.Sublist.trans hd hdrop_sub
            · have hd := htu.2 d; simpa [updBuf, hdc] using hd
          exact ⟨target, Finset.mem_insert_self target _, le_trans hle_tb hs₀s⟩

/-- **Lossy Channel Coverability Decidability (Abdulla & Jonsson 1996, Theorem 4.2):**
Coverability in any finite-state lossy channel system is decidable. -/
noncomputable def coverability_decidable {Q C Msg : Type} [Finite Q] [DecidableEq Q]
    [Fintype C] [DecidableEq C] [Finite Msg] [DecidableEq Msg]
    (L : LCS Q C Msg) (c₀ c_target : LCSConfig Q C Msg) :
    Decidable (WSTS.CanCover L.LossyStep c₀ c_target) := by
  classical
  exact canCover_decidable L.toWSTS L.hasPredBasis c₀ c_target

/-- In an unrestricted lossy channel system, exact reachability coincides with coverability because
excess buffered symbols can be dropped via `DropStep*`. -/
theorem reachability_iff_coverability {Q C Msg : Type} [Fintype C] [DecidableEq C]
    (L : LCS Q C Msg) (c₀ c_target : LCSConfig Q C Msg) :
    Relation.ReflTransGen L.LossyStep c₀ c_target ↔ WSTS.CanCover L.LossyStep c₀ c_target := by
  constructor
  · intro hreach
    exact ⟨c_target, hreach, le_rfl⟩
  · rintro ⟨c', hreach, hle⟩
    exact hreach.trans (L.lossyStep_down hle)

/-- **Lossy Channel Exact Reachability Decidability:** Exact configuration reachability in any
finite-state lossy channel system is decidable. -/
noncomputable def reachability_decidable {Q C Msg : Type} [Finite Q] [DecidableEq Q]
    [Fintype C] [DecidableEq C] [Finite Msg] [DecidableEq Msg]
    (L : LCS Q C Msg) (c₀ c_target : LCSConfig Q C Msg) :
    Decidable (Relation.ReflTransGen L.LossyStep c₀ c_target) :=
  letI := L.coverability_decidable c₀ c_target
  decidable_of_iff (WSTS.CanCover L.LossyStep c₀ c_target) (L.reachability_iff_coverability c₀ c_target).symm

/-- Control-state reachability `∃ b, LossyStep* c₀ ⟨q_target, b⟩` coincides with coverability of
the empty-buffer target `⟨q_target, fun _ => []⟩`. -/
theorem controlStateReachability_iff_coverability {Q C Msg : Type} [DecidableEq C]
    (L : LCS Q C Msg) (c₀ : LCSConfig Q C Msg) (q_target : Q) :
    (∃ b : C → List Msg, Relation.ReflTransGen L.LossyStep c₀ ⟨q_target, b⟩) ↔
      WSTS.CanCover L.LossyStep c₀ ⟨q_target, fun _ => []⟩ := by
  constructor
  · rintro ⟨b, hreach⟩
    exact ⟨⟨q_target, b⟩, hreach, ⟨rfl, fun _ => List.nil_sublist _⟩⟩
  · rintro ⟨c', hreach, hq, _⟩
    refine ⟨c'.buf, ?_⟩
    have hceq : c' = ⟨q_target, c'.buf⟩ := by
      ext
      · exact hq.symm
      · rfl
    rwa [← hceq]

/-- **Lossy Channel Control-State Reachability Decidability:** Control-state reachability in any
finite-state lossy channel system is decidable. -/
noncomputable def controlStateReachability_decidable {Q C Msg : Type} [Finite Q] [DecidableEq Q]
    [Fintype C] [DecidableEq C] [Finite Msg] [DecidableEq Msg]
    (L : LCS Q C Msg) (c₀ : LCSConfig Q C Msg) (q_target : Q) :
    Decidable (∃ b : C → List Msg, Relation.ReflTransGen L.LossyStep c₀ ⟨q_target, b⟩) :=
  letI := L.coverability_decidable c₀ ⟨q_target, fun _ => []⟩
  decidable_of_iff (WSTS.CanCover L.LossyStep c₀ ⟨q_target, fun _ => []⟩)
    (L.controlStateReachability_iff_coverability c₀ q_target).symm

/-- Concrete 2-state, 1-channel lossy channel witness demonstrating coverability vs. unreachability
of an unreachable control state. -/
def exampleLCS : LCS (Fin 3) Unit Bool where
  rules :=
    [ ⟨0, .send () true, 0⟩
    , ⟨0, .recv () true, 1⟩ ]

/-- Concrete kernel-checked separation for `exampleLCS`: `[true, true]` in state `1` is coverable
from `(0, [])`, whereas control state `2` is not coverable. -/
theorem exampleLCS_coverability_witness :
    WSTS.CanCover exampleLCS.LossyStep ⟨0, fun _ => []⟩ ⟨1, fun _ => [true, true]⟩ ∧
    ¬ WSTS.CanCover exampleLCS.LossyStep ⟨0, fun _ => []⟩ ⟨2, fun _ => []⟩ := by
  constructor
  · have hupd_eq : ∀ (w₁ w₂ : List Bool),
        updBuf (fun _ : Unit => w₁) () w₂ = fun _ : Unit => w₂ := fun w₁ w₂ => by
      funext d; cases d; rfl
    have h1 : exampleLCS.LossyStep ⟨0, fun _ => []⟩ ⟨0, fun _ => [true]⟩ := by
      have h : exampleLCS.LossyStep ⟨0, fun _ => []⟩
          ⟨0, updBuf (fun _ : Unit => []) () ([] ++ [true])⟩ :=
        Or.inl (PerfectStep.send (L := exampleLCS) (q := 0) (q' := 0) (c := ())
          (a := true) (b := fun _ => []) (by simp [exampleLCS]))
      rwa [hupd_eq] at h
    have h2 : exampleLCS.LossyStep ⟨0, fun _ => [true]⟩ ⟨0, fun _ => [true, true]⟩ := by
      have h : exampleLCS.LossyStep ⟨0, fun _ => [true]⟩
          ⟨0, updBuf (fun _ : Unit => [true]) () ([true] ++ [true])⟩ :=
        Or.inl (PerfectStep.send (L := exampleLCS) (q := 0) (q' := 0) (c := ())
          (a := true) (b := fun _ => [true]) (by simp [exampleLCS]))
      rwa [hupd_eq] at h
    have h3 : exampleLCS.LossyStep ⟨0, fun _ => [true, true]⟩
        ⟨0, fun _ => [true, true, true]⟩ := by
      have h : exampleLCS.LossyStep ⟨0, fun _ => [true, true]⟩
          ⟨0, updBuf (fun _ : Unit => [true, true]) () ([true, true] ++ [true])⟩ :=
        Or.inl (PerfectStep.send (L := exampleLCS) (q := 0) (q' := 0) (c := ())
          (a := true) (b := fun _ => [true, true]) (by simp [exampleLCS]))
      rwa [hupd_eq] at h
    have h4 : exampleLCS.LossyStep ⟨0, fun _ => [true, true, true]⟩
        ⟨1, fun _ => [true, true]⟩ := by
      rw [← hupd_eq [true, true, true] [true, true]]
      exact Or.inl (PerfectStep.recv (L := exampleLCS) (c := ()) (b := fun _ => [true, true, true])
        (rest := [true, true]) (by simp [exampleLCS]) rfl)
    exact ⟨⟨1, fun _ => [true, true]⟩,
      Relation.ReflTransGen.head h1 (Relation.ReflTransGen.head h2
        (Relation.ReflTransGen.head h3 (Relation.ReflTransGen.single h4))), le_rfl⟩
  · rintro ⟨c', hreach, hq, _⟩
    have hinv : ∀ {x y : LCSConfig (Fin 3) Unit Bool},
        Relation.ReflTransGen exampleLCS.LossyStep x y → x.state ≠ 2 → y.state ≠ 2 := by
      intro x y hr hx
      induction hr with
      | refl => exact hx
      | @tail b c _ hstep ih =>
        rcases hstep with hperf | hdrop
        · cases hperf with
          | nop hmem => simp [exampleLCS] at hmem
          | send hmem =>
            simp [exampleLCS] at hmem
            rcases hmem with ⟨_, rfl, rfl⟩
            change (0 : Fin 3) ≠ 2
            decide
          | recv hmem _ =>
            simp [exampleLCS] at hmem
            rcases hmem with ⟨_, rfl, rfl⟩
            change (1 : Fin 3) ≠ 2
            decide
        · cases hdrop
          exact ih
    exact hinv hreach (by decide) hq.symm

end LCS

/-! ## Section 4: Half-Duplex 2-Machine FIFO Systems (`Cécé & Finkel 2005`) -/

/-- Directional action of a single participant in a 2-machine FIFO system. -/
inductive HDAction (Msg : Type) : Type where
  -- Send symbol `a` onto the outgoing channel.
  | send (a : Msg) : HDAction Msg
  -- Receive symbol `a` from the incoming channel.
  | recv (a : Msg) : HDAction Msg
  deriving DecidableEq, Repr

/-- Finite-state automaton for one participant of a 2-machine half-duplex system. -/
structure HDAutomaton (Q Msg : Type) : Type where
  -- Finite list of directed transitions `(q, act, q')`.
  edges : List (Q × HDAction Msg × Q)
  deriving DecidableEq, Repr

/-- Two-machine FIFO communicating system (`m0` sends on `0→1`, `m1` sends on `1→0`). -/
structure HalfDuplexSys (Q₀ Q₁ Msg : Type) : Type where
  -- Automaton for participant `0`.
  m0 : HDAutomaton Q₀ Msg
  -- Automaton for participant `1`.
  m1 : HDAutomaton Q₁ Msg
  deriving DecidableEq, Repr

/-- Global configuration `(q0, q1, w01, w10)` of a 2-machine FIFO system. -/
@[ext]
structure HDConfig (Q₀ Q₁ Msg : Type) : Type where
  -- Control state of participant `0`.
  q0 : Q₀
  -- Control state of participant `1`.
  q1 : Q₁
  -- FIFO channel contents from `0` to `1` (head first).
  w01 : List Msg
  -- FIFO channel contents from `1` to `0` (head first).
  w10 : List Msg
  deriving DecidableEq, Repr

/-- Half-duplex invariant (`Cécé & Finkel 2005`): at most one channel is non-empty. -/
def HDConfig.IsHalfDuplex {Q₀ Q₁ Msg : Type} (c : HDConfig Q₀ Q₁ Msg) : Prop :=
  c.w01 = [] ∨ c.w10 = []

/-- Half-duplex one-step relation: a send on `0→1` requires `w10 = []` and a send on `1→0`
requires `w01 = []`. -/
inductive HDStep {Q₀ Q₁ Msg : Type} (S : HalfDuplexSys Q₀ Q₁ Msg) :
    HDConfig Q₀ Q₁ Msg → HDConfig Q₀ Q₁ Msg → Prop where
  | send01 {q0 q0' : Q₀} {q1 : Q₁} {w01 : List Msg} {a : Msg}
      (he : (q0, .send a, q0') ∈ S.m0.edges) :
      HDStep S ⟨q0, q1, w01, []⟩ ⟨q0', q1, w01 ++ [a], []⟩
  | recv01 {q0 : Q₀} {q1 q1' : Q₁} {a : Msg} {rest w10 : List Msg}
      (he : (q1, .recv a, q1') ∈ S.m1.edges) :
      HDStep S ⟨q0, q1, a :: rest, w10⟩ ⟨q0, q1', rest, w10⟩
  | send10 {q0 : Q₀} {q1 q1' : Q₁} {w10 : List Msg} {a : Msg}
      (he : (q1, .send a, q1') ∈ S.m1.edges) :
      HDStep S ⟨q0, q1, [], w10⟩ ⟨q0, q1', [], w10 ++ [a]⟩
  | recv10 {q0 q0' : Q₀} {q1 : Q₁} {a : Msg} {w01 rest : List Msg}
      (he : (q0, .recv a, q0') ∈ S.m0.edges) :
      HDStep S ⟨q0, q1, w01, a :: rest⟩ ⟨q0', q1, w01, rest⟩

/-- Every step preserves the half-duplex invariant `w01 = [] ∨ w10 = []`. -/
theorem HDStep.preserves_isHalfDuplex {Q₀ Q₁ Msg : Type} (S : HalfDuplexSys Q₀ Q₁ Msg)
    {c₁ c₂ : HDConfig Q₀ Q₁ Msg} (hd : c₁.IsHalfDuplex) (hs : HDStep S c₁ c₂) :
    c₂.IsHalfDuplex := by
  cases hs with
  | send01 => exact Or.inr rfl
  | recv01 =>
    rcases hd with h01 | h10
    · cases h01
    · exact Or.inr h10
  | send10 => exact Or.inl rfl
  | recv10 =>
    rcases hd with h01 | h10
    · exact Or.inl h01
    · cases h10

/-- Multi-step half-duplex reachability `HDReach S c₁ c₂`. -/
abbrev HDReach {Q₀ Q₁ Msg : Type} (S : HalfDuplexSys Q₀ Q₁ Msg) (c₁ c₂ : HDConfig Q₀ Q₁ Msg) : Prop :=
  Relation.ReflTransGen (HDStep S) c₁ c₂

/-- Pure send trace in a single `HDAutomaton`: moves `q ↦ q'` while emitting `w`. -/
inductive SendTrace {Q Msg : Type} (M : HDAutomaton Q Msg) : Q → List Msg → Q → Prop where
  | nil (q : Q) : SendTrace M q [] q
  | cons {q q' q'' : Q} {a : Msg} {w : List Msg}
      (he : (q, .send a, q') ∈ M.edges) (hrest : SendTrace M q' w q'') :
      SendTrace M q (a :: w) q''

/-- Pure receive trace in a single `HDAutomaton`: moves `q ↦ q'` while consuming `w`. -/
inductive RecvTrace {Q Msg : Type} (M : HDAutomaton Q Msg) : Q → List Msg → Q → Prop where
  | nil (q : Q) : RecvTrace M q [] q
  | cons {q q' q'' : Q} {a : Msg} {w : List Msg}
      (he : (q, .recv a, q') ∈ M.edges) (hrest : RecvTrace M q' w q'') :
      RecvTrace M q (a :: w) q''

/-- Append decomposition for `SendTrace`. -/
theorem SendTrace.append_iff {Q Msg : Type} {M : HDAutomaton Q Msg} {q₁ q₃ : Q} {u v : List Msg} :
    SendTrace M q₁ (u ++ v) q₃ ↔ ∃ q₂, SendTrace M q₁ u q₂ ∧ SendTrace M q₂ v q₃ := by
  induction u generalizing q₁ with
  | nil => exact ⟨fun h => ⟨q₁, SendTrace.nil q₁, h⟩, fun ⟨q₂, h1, h2⟩ => by cases h1; exact h2⟩
  | cons a rest ih =>
    constructor
    · intro h
      cases h with
      | cons he hrest =>
        obtain ⟨q₂, h1, h2⟩ := ih.mp hrest
        exact ⟨q₂, SendTrace.cons he h1, h2⟩
    · rintro ⟨q₂, h1, h2⟩
      cases h1 with
      | cons he hrest => exact SendTrace.cons he (ih.mpr ⟨q₂, hrest, h2⟩)

/-- Append decomposition for `RecvTrace`. -/
theorem RecvTrace.append_iff {Q Msg : Type} {M : HDAutomaton Q Msg} {q₁ q₃ : Q} {u v : List Msg} :
    RecvTrace M q₁ (u ++ v) q₃ ↔ ∃ q₂, RecvTrace M q₁ u q₂ ∧ RecvTrace M q₂ v q₃ := by
  induction u generalizing q₁ with
  | nil => exact ⟨fun h => ⟨q₁, RecvTrace.nil q₁, h⟩, fun ⟨q₂, h1, h2⟩ => by cases h1; exact h2⟩
  | cons a rest ih =>
    constructor
    · intro h
      cases h with
      | cons he hrest =>
        obtain ⟨q₂, h1, h2⟩ := ih.mp hrest
        exact ⟨q₂, RecvTrace.cons he h1, h2⟩
    · rintro ⟨q₂, h1, h2⟩
      cases h1 with
      | cons he hrest => exact RecvTrace.cons he (ih.mpr ⟨q₂, hrest, h2⟩)

/-- Executing a `SendTrace` for `m0` appends `w` onto `w01` (when `w10 = []`). -/
theorem hdReach_send01_of_sendTrace {Q₀ Q₁ Msg : Type} (S : HalfDuplexSys Q₀ Q₁ Msg)
    {q0 q0' : Q₀} {q1 : Q₁} {u w : List Msg} (hs : SendTrace S.m0 q0 w q0') :
    HDReach S ⟨q0, q1, u, []⟩ ⟨q0', q1, u ++ w, []⟩ := by
  induction hs generalizing u with
  | nil q => simp only [List.append_nil]; exact Relation.ReflTransGen.refl
  | @cons q q' q'' a w' he _ ih =>
    have h1 : HDStep S ⟨q, q1, u, []⟩ ⟨q', q1, u ++ [a], []⟩ := HDStep.send01 he
    have h2 := ih (u := u ++ [a])
    simp only [List.append_assoc, List.singleton_append] at h2
    exact Relation.ReflTransGen.head h1 h2

/-- Executing a `RecvTrace` for `m1` consumes `w` from the head of `w01`. -/
theorem hdReach_recv01_of_recvTrace {Q₀ Q₁ Msg : Type} (S : HalfDuplexSys Q₀ Q₁ Msg)
    {q0 : Q₀} {q1 q1' : Q₁} {w v : List Msg} (hr : RecvTrace S.m1 q1 w q1') :
    HDReach S ⟨q0, q1, w ++ v, []⟩ ⟨q0, q1', v, []⟩ := by
  induction hr with
  | nil => exact Relation.ReflTransGen.refl
  | @cons q q' q'' a w' he _ ih =>
    exact Relation.ReflTransGen.head (HDStep.recv01 he) ih

/-- Executing a `SendTrace` for `m1` appends `w` onto `w10` (when `w01 = []`). -/
theorem hdReach_send10_of_sendTrace {Q₀ Q₁ Msg : Type} (S : HalfDuplexSys Q₀ Q₁ Msg)
    {q0 : Q₀} {q1 q1' : Q₁} {u w : List Msg} (hs : SendTrace S.m1 q1 w q1') :
    HDReach S ⟨q0, q1, [], u⟩ ⟨q0, q1', [], u ++ w⟩ := by
  induction hs generalizing u with
  | nil q => simp only [List.append_nil]; exact Relation.ReflTransGen.refl
  | @cons q q' q'' a w' he _ ih =>
    have h1 : HDStep S ⟨q0, q, [], u⟩ ⟨q0, q', [], u ++ [a]⟩ := HDStep.send10 he
    have h2 := ih (u := u ++ [a])
    simp only [List.append_assoc, List.singleton_append] at h2
    exact Relation.ReflTransGen.head h1 h2

/-- Executing a `RecvTrace` for `m0` consumes `w` from the head of `w10`. -/
theorem hdReach_recv10_of_recvTrace {Q₀ Q₁ Msg : Type} (S : HalfDuplexSys Q₀ Q₁ Msg)
    {q0 q0' : Q₀} {q1 : Q₁} {w v : List Msg} (hr : RecvTrace S.m0 q0 w q0') :
    HDReach S ⟨q0, q1, [], w ++ v⟩ ⟨q0', q1, [], v⟩ := by
  induction hr with
  | nil => exact Relation.ReflTransGen.refl
  | @cons q q' q'' a w' he _ ih =>
    exact Relation.ReflTransGen.head (HDStep.recv10 he) ih

/-- Single-step empty-channel phase relation on `Q₀ × Q₁`: either a synchronized `0→1` exchange
or a synchronized `1→0` exchange. -/
def HDSummaryStep {Q₀ Q₁ Msg : Type} (S : HalfDuplexSys Q₀ Q₁ Msg) :
    Q₀ × Q₁ → Q₀ × Q₁ → Prop
  | (p0, p1), (p0', p1') =>
    (∃ w : List Msg, SendTrace S.m0 p0 w p0' ∧ RecvTrace S.m1 p1 w p1') ∨
    (∃ w : List Msg, SendTrace S.m1 p1 w p1' ∧ RecvTrace S.m0 p0 w p0')

/-- Soundness of `HDSummaryStep`: every phase-summary step is realized by an empty-to-empty run. -/
theorem hdSummaryStep_sound {Q₀ Q₁ Msg : Type} (S : HalfDuplexSys Q₀ Q₁ Msg)
    {p p' : Q₀ × Q₁} (hsum : Relation.ReflTransGen (HDSummaryStep S) p p') :
    HDReach S ⟨p.1, p.2, [], []⟩ ⟨p'.1, p'.2, [], []⟩ := by
  induction hsum with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hstep ih =>
    rcases b with ⟨b0, b1⟩
    rcases c with ⟨c0, c1⟩
    have hseg : HDReach S ⟨b0, b1, [], []⟩ ⟨c0, c1, [], []⟩ := by
      rcases hstep with ⟨w, hs, hr⟩ | ⟨w, hs, hr⟩
      · have h1 := hdReach_send01_of_sendTrace S (q1 := b1) (u := []) hs
        have h2 := hdReach_recv01_of_recvTrace S (q0 := c0) (v := []) hr
        simp only [List.nil_append, List.append_nil] at h1 h2
        exact h1.trans h2
      · have h1 := hdReach_send10_of_sendTrace S (q0 := b0) (u := []) hs
        have h2 := hdReach_recv10_of_recvTrace S (q1 := c1) (v := []) hr
        simp only [List.nil_append, List.append_nil] at h1 h2
        exact h1.trans h2
    exact ih.trans hseg

private inductive HDRunN {Q₀ Q₁ Msg : Type} (S : HalfDuplexSys Q₀ Q₁ Msg) :
    ℕ → HDConfig Q₀ Q₁ Msg → HDConfig Q₀ Q₁ Msg → Prop where
  | zero (c : HDConfig Q₀ Q₁ Msg) : HDRunN S 0 c c
  | succ {n : ℕ} {c₁ c₂ c₃ : HDConfig Q₀ Q₁ Msg} :
      HDStep S c₁ c₂ → HDRunN S n c₂ c₃ → HDRunN S (n + 1) c₁ c₃

private theorem hdRunN_iff_reach {Q₀ Q₁ Msg : Type} (S : HalfDuplexSys Q₀ Q₁ Msg)
    (c₁ c₂ : HDConfig Q₀ Q₁ Msg) :
    (∃ n, HDRunN S n c₁ c₂) ↔ HDReach S c₁ c₂ := by
  constructor
  · rintro ⟨n, hn⟩
    induction hn with
    | zero => exact Relation.ReflTransGen.refl
    | succ hs _ ih => exact Relation.ReflTransGen.head hs ih
  · intro hr
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, HDRunN.zero _⟩
    | head hs _ ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, HDRunN.succ hs hn⟩

/-- Unidirectional `0→1` residual execution predicate when starting with non-empty `w01` and
empty `w10`. -/
def HDResidual01 {Q₀ Q₁ Msg : Type} (S : HalfDuplexSys Q₀ Q₁ Msg)
    (q0 : Q₀) (q1 : Q₁) (u : List Msg) (c_end : HDConfig Q₀ Q₁ Msg) : Prop :=
  c_end.w10 = [] ∧ ∃ w_s w_r : List Msg,
    SendTrace S.m0 q0 w_s c_end.q0 ∧ RecvTrace S.m1 q1 w_r c_end.q1 ∧
    u ++ w_s = w_r ++ c_end.w01

/-- Unidirectional `1→0` residual execution predicate when starting with empty `w01` and
non-empty `w10`. -/
def HDResidual10 {Q₀ Q₁ Msg : Type} (S : HalfDuplexSys Q₀ Q₁ Msg)
    (q0 : Q₀) (q1 : Q₁) (v : List Msg) (c_end : HDConfig Q₀ Q₁ Msg) : Prop :=
  c_end.w01 = [] ∧ ∃ w_s w_r : List Msg,
    SendTrace S.m1 q1 w_s c_end.q1 ∧ RecvTrace S.m0 q0 w_r c_end.q0 ∧
    v ++ w_s = w_r ++ c_end.w10

/-- Phase decomposition along a single non-empty `0→1` segment: either the segment never empties
`w01` cleanly (`HDResidual01`), or it reaches `([], [])` strictly earlier. -/
private theorem hdRunN_phase01 {Q₀ Q₁ Msg : Type} {S : HalfDuplexSys Q₀ Q₁ Msg} :
    ∀ (n : ℕ) (q0 : Q₀) (q1 : Q₁) (u : List Msg) (c_end : HDConfig Q₀ Q₁ Msg),
      u ≠ [] → HDRunN S n ⟨q0, q1, u, []⟩ c_end →
      HDResidual01 S q0 q1 u c_end ∨
      ∃ (m : ℕ) (q0m : Q₀) (q1m : Q₁) (w_s : List Msg),
        m < n ∧ SendTrace S.m0 q0 w_s q0m ∧ RecvTrace S.m1 q1 (u ++ w_s) q1m ∧
        HDRunN S m ⟨q0m, q1m, [], []⟩ c_end := by
  intro n
  induction n with
  | zero =>
    intro q0 q1 u c_end _ hrun
    cases hrun
    exact Or.inl ⟨rfl, [], [], SendTrace.nil _, RecvTrace.nil _, by simp⟩
  | succ m ih =>
    intro q0 q1 u c_end hu hrun
    cases hrun with
    | @succ _ _ c_next _ hstep hrest =>
      cases hstep with
      | @send01 _ q0' _ _ a he =>
        have hua : u ++ [a] ≠ [] := by simp
        rcases ih q0' q1 (u ++ [a]) c_end hua hrest with
          ⟨hw10, w_s, w_r, hs, hr, heq⟩ | ⟨k, q0m, q1m, w_s, hk, hs, hr, htail⟩
        · refine Or.inl ⟨hw10, a :: w_s, w_r, SendTrace.cons he hs, hr, ?_⟩
          simpa [List.append_assoc] using heq
        · refine Or.inr ⟨k, q0m, q1m, a :: w_s, Nat.lt_succ_of_lt hk,
            SendTrace.cons he hs, ?_, htail⟩
          simpa [List.append_assoc] using hr
      | @recv01 _ _ q1' a rest _ he =>
        by_cases hrem : rest = []
        · subst hrem
          exact Or.inr ⟨m, q0, q1', [], Nat.lt_succ_self m, SendTrace.nil q0,
            by simpa using RecvTrace.cons he (RecvTrace.nil q1'), hrest⟩
        · rcases ih q0 q1' rest c_end hrem hrest with
            ⟨hw10, w_s, w_r, hs, hr, heq⟩ | ⟨k, q0m, q1m, w_s, hk, hs, hr, htail⟩
          · refine Or.inl ⟨hw10, w_s, a :: w_r, hs, RecvTrace.cons he hr, ?_⟩
            simpa [List.cons_append] using congrArg (a :: ·) heq
          · refine Or.inr ⟨k, q0m, q1m, w_s, Nat.lt_succ_of_lt hk, hs, ?_, htail⟩
            simpa [List.cons_append] using RecvTrace.cons he hr
      | send10 => exact absurd rfl hu

/-- Phase decomposition along a single non-empty `1→0` segment. -/
private theorem hdRunN_phase10 {Q₀ Q₁ Msg : Type} {S : HalfDuplexSys Q₀ Q₁ Msg} :
    ∀ (n : ℕ) (q0 : Q₀) (q1 : Q₁) (v : List Msg) (c_end : HDConfig Q₀ Q₁ Msg),
      v ≠ [] → HDRunN S n ⟨q0, q1, [], v⟩ c_end →
      HDResidual10 S q0 q1 v c_end ∨
      ∃ (m : ℕ) (q0m : Q₀) (q1m : Q₁) (w_s : List Msg),
        m < n ∧ SendTrace S.m1 q1 w_s q1m ∧ RecvTrace S.m0 q0 (v ++ w_s) q0m ∧
        HDRunN S m ⟨q0m, q1m, [], []⟩ c_end := by
  intro n
  induction n with
  | zero =>
    intro q0 q1 v c_end _ hrun
    cases hrun
    exact Or.inl ⟨rfl, [], [], SendTrace.nil _, RecvTrace.nil _, by simp⟩
  | succ m ih =>
    intro q0 q1 v c_end hv hrun
    cases hrun with
    | @succ _ _ c_next _ hstep hrest =>
      cases hstep with
      | send01 => exact absurd rfl hv
      | @send10 _ _ q1' _ a he =>
        have hva : v ++ [a] ≠ [] := by simp
        rcases ih q0 q1' (v ++ [a]) c_end hva hrest with
          ⟨hw01, w_s, w_r, hs, hr, heq⟩ | ⟨k, q0m, q1m, w_s, hk, hs, hr, htail⟩
        · refine Or.inl ⟨hw01, a :: w_s, w_r, SendTrace.cons he hs, hr, ?_⟩
          simpa [List.append_assoc] using heq
        · refine Or.inr ⟨k, q0m, q1m, a :: w_s, Nat.lt_succ_of_lt hk,
            SendTrace.cons he hs, ?_, htail⟩
          simpa [List.append_assoc] using hr
      | @recv10 _ q0' _ a _ rest he =>
        by_cases hrem : rest = []
        · subst hrem
          exact Or.inr ⟨m, q0', q1, [], Nat.lt_succ_self m, SendTrace.nil q1,
            by simpa using RecvTrace.cons he (RecvTrace.nil q0'), hrest⟩
        · rcases ih q0' q1 rest c_end hrem hrest with
            ⟨hw01, w_s, w_r, hs, hr, heq⟩ | ⟨k, q0m, q1m, w_s, hk, hs, hr, htail⟩
          · refine Or.inl ⟨hw01, w_s, a :: w_r, hs, RecvTrace.cons he hr, ?_⟩
            simpa [List.cons_append] using congrArg (a :: ·) heq
          · refine Or.inr ⟨k, q0m, q1m, w_s, Nat.lt_succ_of_lt hk, hs, ?_, htail⟩
            simpa [List.cons_append] using RecvTrace.cons he hr

/-- Soundness of `HDResidual01`: realized by a half-duplex run from `⟨q0, q1, u, []⟩`. -/
theorem hdResidual01_sound {Q₀ Q₁ Msg : Type} (S : HalfDuplexSys Q₀ Q₁ Msg)
    {q0 : Q₀} {q1 : Q₁} {u : List Msg} {c_end : HDConfig Q₀ Q₁ Msg}
    (hres : HDResidual01 S q0 q1 u c_end) :
    HDReach S ⟨q0, q1, u, []⟩ c_end := by
  rcases hres with ⟨hw10, w_s, w_r, hs, hr, heq⟩
  rcases c_end with ⟨e0, e1, ew01, ew10⟩
  dsimp at hw10 heq
  subst hw10
  have h1 := hdReach_send01_of_sendTrace S (q1 := q1) (u := u) hs
  rw [heq] at h1
  have h2 := hdReach_recv01_of_recvTrace S (q0 := e0) (v := ew01) hr
  exact h1.trans h2

/-- Soundness of `HDResidual10`: realized by a half-duplex run from `⟨q0, q1, [], v⟩`. -/
theorem hdResidual10_sound {Q₀ Q₁ Msg : Type} (S : HalfDuplexSys Q₀ Q₁ Msg)
    {q0 : Q₀} {q1 : Q₁} {v : List Msg} {c_end : HDConfig Q₀ Q₁ Msg}
    (hres : HDResidual10 S q0 q1 v c_end) :
    HDReach S ⟨q0, q1, [], v⟩ c_end := by
  rcases hres with ⟨hw01, w_s, w_r, hs, hr, heq⟩
  rcases c_end with ⟨e0, e1, ew01, ew10⟩
  dsimp at hw01 heq
  subst hw01
  have h1 := hdReach_send10_of_sendTrace S (q0 := q0) (u := v) hs
  rw [heq] at h1
  have h2 := hdReach_recv10_of_recvTrace S (q1 := e1) (v := ew10) hr
  exact h1.trans h2

/-- Final partial unidirectional phase from an empty-channel pair `(p0, p1)` to a target
half-duplex configuration `c_end`. -/
def HDTailPhase {Q₀ Q₁ Msg : Type} (S : HalfDuplexSys Q₀ Q₁ Msg)
    (p : Q₀ × Q₁) (c_end : HDConfig Q₀ Q₁ Msg) : Prop :=
  HDResidual01 S p.1 p.2 [] c_end ∨ HDResidual10 S p.1 p.2 [] c_end

/-- Soundness of `HDTailPhase`. -/
theorem hdTailPhase_sound {Q₀ Q₁ Msg : Type} (S : HalfDuplexSys Q₀ Q₁ Msg)
    {p : Q₀ × Q₁} {c_end : HDConfig Q₀ Q₁ Msg} (ht : HDTailPhase S p c_end) :
    HDReach S ⟨p.1, p.2, [], []⟩ c_end := by
  rcases ht with h01 | h10
  · exact hdResidual01_sound S h01
  · exact hdResidual10_sound S h10

private theorem hdRunN_empty_decomp {Q₀ Q₁ Msg : Type} {S : HalfDuplexSys Q₀ Q₁ Msg} :
    ∀ (n : ℕ) (p0 : Q₀) (p1 : Q₁) (c_end : HDConfig Q₀ Q₁ Msg),
      HDRunN S n ⟨p0, p1, [], []⟩ c_end →
      ∃ p_mid : Q₀ × Q₁,
        Relation.ReflTransGen (HDSummaryStep S) (p0, p1) p_mid ∧ HDTailPhase S p_mid c_end := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro p0 p1 c_end hrun
    cases hrun with
    | zero =>
      exact ⟨(p0, p1), Relation.ReflTransGen.refl,
        Or.inl ⟨rfl, [], [], SendTrace.nil _, RecvTrace.nil _, rfl⟩⟩
    | @succ m _ c₁ _ hstep hrest =>
      cases hstep with
      | @send01 _ p0' _ _ a he =>
        rcases hdRunN_phase01 m p0' p1 [a] c_end (by simp) hrest with
          ⟨hw10, w_s, w_r, hs, hr, heq⟩ | ⟨k, q0m, q1m, w_s, hk, hs, hr, htail⟩
        · exact ⟨(p0, p1), Relation.ReflTransGen.refl,
            Or.inl ⟨hw10, a :: w_s, w_r, SendTrace.cons he hs, hr,
              by simpa [List.cons_append] using heq⟩⟩
        · have hstep_sum : HDSummaryStep S (p0, p1) (q0m, q1m) :=
            Or.inl ⟨a :: w_s, SendTrace.cons he hs, by simpa [List.cons_append] using hr⟩
          obtain ⟨p_mid, hsum, htail_p⟩ := ih k (Nat.lt_succ_of_lt hk) q0m q1m c_end htail
          exact ⟨p_mid, Relation.ReflTransGen.head hstep_sum hsum, htail_p⟩
      | @send10 _ _ p1' _ a he =>
        rcases hdRunN_phase10 m p0 p1' [a] c_end (by simp) hrest with
          ⟨hw01, w_s, w_r, hs, hr, heq⟩ | ⟨k, q0m, q1m, w_s, hk, hs, hr, htail⟩
        · exact ⟨(p0, p1), Relation.ReflTransGen.refl,
            Or.inr ⟨hw01, a :: w_s, w_r, SendTrace.cons he hs, hr,
              by simpa [List.cons_append] using heq⟩⟩
        · have hstep_sum : HDSummaryStep S (p0, p1) (q0m, q1m) :=
            Or.inr ⟨a :: w_s, SendTrace.cons he hs, by simpa [List.cons_append] using hr⟩
          obtain ⟨p_mid, hsum, htail_p⟩ := ih k (Nat.lt_succ_of_lt hk) q0m q1m c_end htail
          exact ⟨p_mid, Relation.ReflTransGen.head hstep_sum hsum, htail_p⟩

/-- **Phase Decomposition Theorem (`Cécé & Finkel 2005`, Theorem 4):**
A half-duplex execution from empty channels `⟨p0, p1, [], []⟩` to any configuration `c_end`
factorizes into finitely many full unidirectional exchange phases (`HDSummaryStep*`) followed by
at most one partial unidirectional tail (`HDTailPhase`). Conversely, starting from arbitrary
half-duplex `c_init`, reachability to `c_end` splits into either a single residual unidirectional
phase or draining the non-empty channel and factoring through empty channels. -/
theorem hd2_phase_decomposition {Q₀ Q₁ Msg : Type} (S : HalfDuplexSys Q₀ Q₁ Msg)
    (c_init c_end : HDConfig Q₀ Q₁ Msg) (hc : c_init.IsHalfDuplex) :
    HDReach S c_init c_end ↔
      (c_init.w10 = [] ∧ HDResidual01 S c_init.q0 c_init.q1 c_init.w01 c_end) ∨
      (c_init.w01 = [] ∧ HDResidual10 S c_init.q0 c_init.q1 c_init.w10 c_end) ∨
      ∃ (p_drain p_mid : Q₀ × Q₁),
        ((c_init.w10 = [] ∧ ∃ w_s, SendTrace S.m0 c_init.q0 w_s p_drain.1 ∧
            RecvTrace S.m1 c_init.q1 (c_init.w01 ++ w_s) p_drain.2) ∨
         (c_init.w01 = [] ∧ ∃ w_s, SendTrace S.m1 c_init.q1 w_s p_drain.2 ∧
            RecvTrace S.m0 c_init.q0 (c_init.w10 ++ w_s) p_drain.1)) ∧
        Relation.ReflTransGen (HDSummaryStep S) p_drain p_mid ∧
        HDTailPhase S p_mid c_end := by
  constructor
  · intro hr
    obtain ⟨n, hn⟩ := (hdRunN_iff_reach S c_init c_end).mpr hr
    rcases c_init with ⟨q0, q1, u, v⟩
    rcases hc with rfl | rfl
    · by_cases hv : v = []
      · subst hv
        obtain ⟨p_mid, hsum, htail⟩ := hdRunN_empty_decomp n q0 q1 c_end hn
        exact Or.inr (Or.inr ⟨(q0, q1), p_mid,
          Or.inl ⟨rfl, [], SendTrace.nil _, RecvTrace.nil _⟩, hsum, htail⟩)
      · rcases hdRunN_phase10 n q0 q1 v c_end hv hn with
          hres | ⟨m, q0m, q1m, w_s, _, hs, hr10, htail⟩
        · exact Or.inr (Or.inl ⟨rfl, hres⟩)
        · obtain ⟨p_mid, hsum, htail_p⟩ := hdRunN_empty_decomp m q0m q1m c_end htail
          exact Or.inr (Or.inr ⟨(q0m, q1m), p_mid,
            Or.inr ⟨rfl, w_s, hs, hr10⟩, hsum, htail_p⟩)
    · by_cases hu : u = []
      · subst hu
        obtain ⟨p_mid, hsum, htail⟩ := hdRunN_empty_decomp n q0 q1 c_end hn
        exact Or.inr (Or.inr ⟨(q0, q1), p_mid,
          Or.inl ⟨rfl, [], SendTrace.nil _, RecvTrace.nil _⟩, hsum, htail⟩)
      · rcases hdRunN_phase01 n q0 q1 u c_end hu hn with
          hres | ⟨m, q0m, q1m, w_s, _, hs, hr01, htail⟩
        · exact Or.inl ⟨rfl, hres⟩
        · obtain ⟨p_mid, hsum, htail_p⟩ := hdRunN_empty_decomp m q0m q1m c_end htail
          exact Or.inr (Or.inr ⟨(q0m, q1m), p_mid,
            Or.inl ⟨rfl, w_s, hs, hr01⟩, hsum, htail_p⟩)
  · rintro (⟨hw10, hres⟩ | ⟨hw01, hres⟩ | ⟨p_drain, p_mid, hdrain, hsum, htail⟩)
    · rcases c_init with ⟨q0, q1, u, v⟩; dsimp at hw10 hres; subst hw10
      exact hdResidual01_sound S hres
    · rcases c_init with ⟨q0, q1, u, v⟩; dsimp at hw01 hres; subst hw01
      exact hdResidual10_sound S hres
    · have h1 : HDReach S c_init ⟨p_drain.1, p_drain.2, [], []⟩ := by
        rcases c_init with ⟨q0, q1, u, v⟩
        rcases hdrain with ⟨hw10, w_s, hs, hr01⟩ | ⟨hw01, w_s, hs, hr10⟩
        · dsimp at hw10 hs hr01; subst hw10
          have hs' := hdReach_send01_of_sendTrace S (q1 := q1) (u := u) hs
          have hr' := hdReach_recv01_of_recvTrace S (q0 := p_drain.1) (v := []) hr01
          simp only [List.append_nil] at hr'
          exact hs'.trans hr'
        · dsimp at hw01 hs hr10; subst hw01
          have hs' := hdReach_send10_of_sendTrace S (q0 := q0) (u := v) hs
          have hr' := hdReach_recv10_of_recvTrace S (q1 := p_drain.2) (v := []) hr10
          simp only [List.append_nil] at hr'
          exact hs'.trans hr'
      exact h1.trans ((hdSummaryStep_sound S hsum).trans (hdTailPhase_sound S htail))

/-- Finite-graph `Finset`-saturation step for computing graph reachability over `[Fintype V]`. -/
def finGraphStep {V : Type} [DecidableEq V] (adj : V → Finset V) (S : Finset V) : Finset V :=
  S ∪ S.biUnion adj

/-- Executable finite-graph reachability checker iterating `finGraphStep` `Fintype.card V` times. -/
def finGraphReach {V : Type} [Fintype V] [DecidableEq V]
    (adj : V → Finset V) (s t : V) : Bool :=
  t ∈ (finGraphStep adj)^[Fintype.card V] ({s} : Finset V)

private theorem finGraphStep_mono {V : Type} [DecidableEq V] (adj : V → Finset V) (S : Finset V) :
    S ⊆ finGraphStep adj S :=
  Finset.subset_union_left

private theorem finGraphStep_iterate_mono {V : Type} [DecidableEq V] (adj : V → Finset V)
    (s : V) : ∀ {a b : ℕ}, a ≤ b →
      (finGraphStep adj)^[a] ({s} : Finset V) ⊆ (finGraphStep adj)^[b] ({s} : Finset V)
  | a, b, hab => by
    induction hab with
    | refl => exact Finset.Subset.rfl
    | @step m _ ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (finGraphStep_mono adj _)

private theorem mem_finGraphStep_iterate_sound {V : Type} [DecidableEq V] (adj : V → Finset V)
    (s : V) : ∀ k t, t ∈ (finGraphStep adj)^[k] ({s} : Finset V) →
      Relation.ReflTransGen (fun u v => v ∈ adj u) s t
  | 0, t, ht => by
    simp only [Function.iterate_zero, id_eq, Finset.mem_singleton] at ht
    subst ht
    exact Relation.ReflTransGen.refl
  | k + 1, t, ht => by
    rw [Function.iterate_succ_apply', finGraphStep, Finset.mem_union, Finset.mem_biUnion] at ht
    rcases ht with ht | ⟨u, hu, huv⟩
    · exact mem_finGraphStep_iterate_sound adj s k t ht
    · exact (mem_finGraphStep_iterate_sound adj s k u hu).tail huv

private theorem finGraphStep_stabilizes {V : Type} [Fintype V] [DecidableEq V]
    (adj : V → Finset V) (s : V) :
    ∃ k < Fintype.card V + 1,
      finGraphStep adj ((finGraphStep adj)^[k] ({s} : Finset V)) =
        (finGraphStep adj)^[k] ({s} : Finset V) := by
  let S : ℕ → Finset V := fun k => (finGraphStep adj)^[k] ({s} : Finset V)
  by_contra hno
  push Not at hno
  have hcard : ∀ i ≤ Fintype.card V, i + 1 ≤ (S i).card := by
    intro i hi
    induction i with
    | zero => simp [S]
    | succ j ih =>
      have hj_le : j ≤ Fintype.card V := Nat.le_of_succ_le hi
      have hsub : S j ⊂ S (j + 1) := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · dsimp only [S]
          rw [Function.iterate_succ_apply']
          exact finGraphStep_mono adj _
        · intro heq
          have hstep_eq : finGraphStep adj (S j) = S j := by
            simpa [S, Function.iterate_succ_apply'] using heq.symm
          exact hno j (Nat.lt_succ_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self j) hi)) hstep_eq
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hj_le) (Finset.card_lt_card hsub))
  have htooBig := hcard (Fintype.card V) le_rfl
  have hbound : (S (Fintype.card V)).card ≤ Fintype.card V := Finset.card_le_univ _
  omega

/-- Exact correctness of `finGraphReach` against `Relation.ReflTransGen`. -/
theorem finGraphReach_eq_true_iff {V : Type} [Fintype V] [DecidableEq V]
    (adj : V → Finset V) (s t : V) :
    finGraphReach adj s t = true ↔ Relation.ReflTransGen (fun u v => v ∈ adj u) s t := by
  rw [finGraphReach, decide_eq_true_eq]
  constructor
  · exact mem_finGraphStep_iterate_sound adj s (Fintype.card V) t
  · intro hr
    obtain ⟨k, hk_lt, hstab⟩ := finGraphStep_stabilizes adj s
    let Sk := (finGraphStep adj)^[k] ({s} : Finset V)
    have hclosed : ∀ u v, u ∈ Sk → v ∈ adj u → v ∈ Sk := by
      intro u v hu huv
      change v ∈ (finGraphStep adj)^[k] ({s} : Finset V)
      rw [← hstab, finGraphStep, Finset.mem_union, Finset.mem_biUnion]
      exact Or.inr ⟨u, hu, huv⟩
    have hs_in : s ∈ Sk := by
      have h0 := finGraphStep_iterate_mono adj s (Nat.zero_le k)
      exact h0 (by simp)
    have ht_in_Sk : t ∈ Sk := by
      induction hr with
      | refl => exact hs_in
      | tail _ huv ih => exact hclosed _ _ ih huv
    have hk : k ≤ Fintype.card V := Nat.lt_succ_iff.mp hk_lt
    exact finGraphStep_iterate_mono adj s hk ht_in_Sk

/-- Boolean check whether `SendTrace M q w q'` holds along a fixed word `w`. -/
def sendTraceBool {Q Msg : Type} [DecidableEq Q] [DecidableEq Msg]
    (M : HDAutomaton Q Msg) : Q → List Msg → Q → Bool
  | q, [], q' => decide (q = q')
  | q, a :: w, q' =>
    M.edges.any fun e => e.1 = q && e.2.1 = .send a && sendTraceBool M e.2.2 w q'

/-- Boolean check whether `RecvTrace M q w q'` holds along a fixed word `w`. -/
def recvTraceBool {Q Msg : Type} [DecidableEq Q] [DecidableEq Msg]
    (M : HDAutomaton Q Msg) : Q → List Msg → Q → Bool
  | q, [], q' => decide (q = q')
  | q, a :: w, q' =>
    M.edges.any fun e => e.1 = q && e.2.1 = .recv a && recvTraceBool M e.2.2 w q'

/-- Correctness of `sendTraceBool`. -/
theorem sendTraceBool_eq_true_iff {Q Msg : Type} [DecidableEq Q] [DecidableEq Msg]
    (M : HDAutomaton Q Msg) : ∀ q w q', sendTraceBool M q w q' = true ↔ SendTrace M q w q'
  | q, [], q' => by
    simp only [sendTraceBool, decide_eq_true_eq]
    exact ⟨fun h => h ▸ SendTrace.nil q, fun h => by cases h; rfl⟩
  | q, a :: w, q' => by
    simp only [sendTraceBool, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨e0, ea, e2⟩, hmem, ⟨⟨h0, ha⟩, hrest⟩⟩
      dsimp at h0 ha
      subst h0
      rw [ha] at hmem
      exact SendTrace.cons hmem ((sendTraceBool_eq_true_iff M e2 w q').mp hrest)
    · intro h
      cases h with
      | @cons _ q_mid _ _ _ he hrest =>
        exact ⟨(q, .send a, q_mid), he, ⟨⟨rfl, rfl⟩, (sendTraceBool_eq_true_iff M q_mid w q').mpr hrest⟩⟩

/-- Correctness of `recvTraceBool`. -/
theorem recvTraceBool_eq_true_iff {Q Msg : Type} [DecidableEq Q] [DecidableEq Msg]
    (M : HDAutomaton Q Msg) : ∀ q w q', recvTraceBool M q w q' = true ↔ RecvTrace M q w q'
  | q, [], q' => by
    simp only [recvTraceBool, decide_eq_true_eq]
    exact ⟨fun h => h ▸ RecvTrace.nil q, fun h => by cases h; rfl⟩
  | q, a :: w, q' => by
    simp only [recvTraceBool, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨e0, ea, e2⟩, hmem, ⟨⟨h0, ha⟩, hrest⟩⟩
      dsimp at h0 ha
      subst h0
      rw [ha] at hmem
      exact RecvTrace.cons hmem ((recvTraceBool_eq_true_iff M e2 w q').mp hrest)
    · intro h
      cases h with
      | @cons _ q_mid _ _ _ he hrest =>
        exact ⟨(q, .recv a, q_mid), he, ⟨⟨rfl, rfl⟩, (recvTraceBool_eq_true_iff M q_mid w q').mpr hrest⟩⟩

/-- Computable decidability of `SendTrace M q w q'`. -/
instance instDecidableSendTrace {Q Msg : Type} [DecidableEq Q] [DecidableEq Msg]
    (M : HDAutomaton Q Msg) (q : Q) (w : List Msg) (q' : Q) : Decidable (SendTrace M q w q') :=
  decidable_of_iff (sendTraceBool M q w q' = true) (sendTraceBool_eq_true_iff M q w q')

/-- Computable decidability of `RecvTrace M q w q'`. -/
instance instDecidableRecvTrace {Q Msg : Type} [DecidableEq Q] [DecidableEq Msg]
    (M : HDAutomaton Q Msg) (q : Q) (w : List Msg) (q' : Q) : Decidable (RecvTrace M q w q') :=
  decidable_of_iff (recvTraceBool M q w q' = true) (recvTraceBool_eq_true_iff M q w q')

/-- Finite adjacency set on `Q₀ × Q₁` matching a synchronized `0→1` symbol transfer. -/
def prodAdj01 {Q₀ Q₁ Msg : Type} [DecidableEq Q₀] [DecidableEq Q₁] [DecidableEq Msg]
    (S : HalfDuplexSys Q₀ Q₁ Msg) : Q₀ × Q₁ → Finset (Q₀ × Q₁)
  | (p0, p1) =>
    (S.m0.edges.flatMap fun e0 =>
      if e0.1 = p0 then
        match e0.2.1 with
        | .send a =>
          S.m1.edges.filterMap fun e1 =>
            if e1.1 = p1 ∧ e1.2.1 = .recv a then some (e0.2.2, e1.2.2) else none
        | .recv _ => []
      else []).toFinset

/-- Finite adjacency set on `Q₀ × Q₁` matching a synchronized `1→0` symbol transfer. -/
def prodAdj10 {Q₀ Q₁ Msg : Type} [DecidableEq Q₀] [DecidableEq Q₁] [DecidableEq Msg]
    (S : HalfDuplexSys Q₀ Q₁ Msg) : Q₀ × Q₁ → Finset (Q₀ × Q₁)
  | (p0, p1) =>
    (S.m1.edges.flatMap fun e1 =>
      if e1.1 = p1 then
        match e1.2.1 with
        | .send a =>
          S.m0.edges.filterMap fun e0 =>
            if e0.1 = p0 ∧ e0.2.1 = .recv a then some (e0.2.2, e1.2.2) else none
        | .recv _ => []
      else []).toFinset

private theorem mem_prodAdj01_iff {Q₀ Q₁ Msg : Type} [DecidableEq Q₀] [DecidableEq Q₁]
    [DecidableEq Msg] (S : HalfDuplexSys Q₀ Q₁ Msg) (p p' : Q₀ × Q₁) :
    p' ∈ prodAdj01 S p ↔
      ∃ a : Msg, (p.1, .send a, p'.1) ∈ S.m0.edges ∧ (p.2, .recv a, p'.2) ∈ S.m1.edges := by
  rcases p with ⟨p0, p1⟩
  rcases p' with ⟨p0', p1'⟩
  dsimp [prodAdj01]
  rw [List.mem_toFinset, List.mem_flatMap]
  constructor
  · rintro ⟨⟨x0, act0, y0⟩, hx0, hmem⟩
    dsimp at hmem
    split_ifs at hmem with hp0
    · subst hp0
      cases act0 with
      | recv _ => simp at hmem
      | send a =>
        dsimp at hmem
        rw [List.mem_filterMap] at hmem
        rcases hmem with ⟨⟨x1, act1, y1⟩, hx1, hif⟩
        dsimp at hif
        split_ifs at hif with hp1
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
        rcases hp1 with ⟨rfl, rfl⟩
        exact ⟨a, hx0, hx1⟩
    · simp at hmem
  · rintro ⟨a, hm0, hm1⟩
    refine ⟨(p0, .send a, p0'), hm0, ?_⟩
    simp only [↓reduceIte]
    rw [List.mem_filterMap]
    exact ⟨(p1, .recv a, p1'), hm1, by simp⟩

private theorem mem_prodAdj10_iff {Q₀ Q₁ Msg : Type} [DecidableEq Q₀] [DecidableEq Q₁]
    [DecidableEq Msg] (S : HalfDuplexSys Q₀ Q₁ Msg) (p p' : Q₀ × Q₁) :
    p' ∈ prodAdj10 S p ↔
      ∃ a : Msg, (p.2, .send a, p'.2) ∈ S.m1.edges ∧ (p.1, .recv a, p'.1) ∈ S.m0.edges := by
  rcases p with ⟨p0, p1⟩
  rcases p' with ⟨p0', p1'⟩
  dsimp [prodAdj10]
  rw [List.mem_toFinset, List.mem_flatMap]
  constructor
  · rintro ⟨⟨x1, act1, y1⟩, hx1, hmem⟩
    dsimp at hmem
    split_ifs at hmem with hp1
    · subst hp1
      cases act1 with
      | recv _ => simp at hmem
      | send a =>
        dsimp at hmem
        rw [List.mem_filterMap] at hmem
        rcases hmem with ⟨⟨x0, act0, y0⟩, hx0, hif⟩
        dsimp at hif
        split_ifs at hif with hp0
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hif)
        rcases hp0 with ⟨rfl, rfl⟩
        exact ⟨a, hx1, hx0⟩
    · simp at hmem
  · rintro ⟨a, hm1, hm0⟩
    refine ⟨(p1, .send a, p1'), hm1, ?_⟩
    simp only [↓reduceIte]
    rw [List.mem_filterMap]
    exact ⟨(p0, .recv a, p0'), hm0, by simp⟩

private theorem prodReach01_iff {Q₀ Q₁ Msg : Type} [Fintype Q₀] [DecidableEq Q₀]
    [Fintype Q₁] [DecidableEq Q₁] [DecidableEq Msg]
    (S : HalfDuplexSys Q₀ Q₁ Msg) (p p' : Q₀ × Q₁) :
    finGraphReach (prodAdj01 S) p p' = true ↔
      ∃ w : List Msg, SendTrace S.m0 p.1 w p'.1 ∧ RecvTrace S.m1 p.2 w p'.2 := by
  rw [finGraphReach_eq_true_iff]
  constructor
  · intro hr
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[], SendTrace.nil _, RecvTrace.nil _⟩
    | @head a b hstep _ ih =>
      obtain ⟨sym, hs, hr1⟩ := (mem_prodAdj01_iff S a b).mp hstep
      obtain ⟨w, hws, hwr⟩ := ih
      exact ⟨sym :: w, SendTrace.cons hs hws, RecvTrace.cons hr1 hwr⟩
  · rintro ⟨w, hs, hr⟩
    rcases p with ⟨p0, p1⟩
    rcases p' with ⟨p0', p1'⟩
    dsimp at hs hr
    induction w generalizing p0 p1 with
    | nil =>
      cases hs; cases hr
      exact Relation.ReflTransGen.refl
    | cons sym rest ih =>
      cases hs with
      | @cons _ q0m _ _ _ he0 hs_rest =>
        cases hr with
        | @cons _ q1m _ _ _ he1 hr_rest =>
          have hstep : (q0m, q1m) ∈ prodAdj01 S (p0, p1) :=
            (mem_prodAdj01_iff S (p0, p1) (q0m, q1m)).mpr ⟨sym, he0, he1⟩
          exact Relation.ReflTransGen.head hstep (ih q0m q1m hs_rest hr_rest)

private theorem prodReach10_iff {Q₀ Q₁ Msg : Type} [Fintype Q₀] [DecidableEq Q₀]
    [Fintype Q₁] [DecidableEq Q₁] [DecidableEq Msg]
    (S : HalfDuplexSys Q₀ Q₁ Msg) (p p' : Q₀ × Q₁) :
    finGraphReach (prodAdj10 S) p p' = true ↔
      ∃ w : List Msg, SendTrace S.m1 p.2 w p'.2 ∧ RecvTrace S.m0 p.1 w p'.1 := by
  rw [finGraphReach_eq_true_iff]
  constructor
  · intro hr
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[], SendTrace.nil _, RecvTrace.nil _⟩
    | @head a b hstep _ ih =>
      obtain ⟨sym, hs, hr1⟩ := (mem_prodAdj10_iff S a b).mp hstep
      obtain ⟨w, hws, hwr⟩ := ih
      exact ⟨sym :: w, SendTrace.cons hs hws, RecvTrace.cons hr1 hwr⟩
  · rintro ⟨w, hs, hr⟩
    rcases p with ⟨p0, p1⟩
    rcases p' with ⟨p0', p1'⟩
    dsimp at hs hr
    induction w generalizing p0 p1 with
    | nil =>
      cases hs; cases hr
      exact Relation.ReflTransGen.refl
    | cons sym rest ih =>
      cases hs with
      | @cons _ q1m _ _ _ he1 hs_rest =>
        cases hr with
        | @cons _ q0m _ _ _ he0 hr_rest =>
          have hstep : (q0m, q1m) ∈ prodAdj10 S (p0, p1) :=
            (mem_prodAdj10_iff S (p0, p1) (q0m, q1m)).mpr ⟨sym, he1, he0⟩
          exact Relation.ReflTransGen.head hstep (ih q0m q1m hs_rest hr_rest)

/-- Computable decidability of `HDSummaryStep` over finite-state half-duplex systems. -/
instance instDecidableRelHDSummaryStep {Q₀ Q₁ Msg : Type} [Fintype Q₀] [DecidableEq Q₀]
    [Fintype Q₁] [DecidableEq Q₁] [DecidableEq Msg] (S : HalfDuplexSys Q₀ Q₁ Msg) :
    DecidableRel (HDSummaryStep S) := fun p p' =>
  decidable_of_iff
    (finGraphReach (prodAdj01 S) p p' = true ∨ finGraphReach (prodAdj10 S) p p' = true)
    (by
      rw [prodReach01_iff, prodReach10_iff]
      rcases p with ⟨p0, p1⟩
      rcases p' with ⟨p0', p1'⟩
      rfl)

/-- Adjacency `Finset` for the empty-channel summary graph `HDSummaryStep` on `Q₀ × Q₁`. -/
def summaryAdj {Q₀ Q₁ Msg : Type} [Fintype Q₀] [DecidableEq Q₀]
    [Fintype Q₁] [DecidableEq Q₁] [DecidableEq Msg]
    (S : HalfDuplexSys Q₀ Q₁ Msg) (p : Q₀ × Q₁) : Finset (Q₀ × Q₁) :=
  Finset.univ.filter fun p' =>
    finGraphReach (prodAdj01 S) p p' || finGraphReach (prodAdj10 S) p p'

private theorem mem_summaryAdj_iff {Q₀ Q₁ Msg : Type} [Fintype Q₀] [DecidableEq Q₀]
    [Fintype Q₁] [DecidableEq Q₁] [DecidableEq Msg]
    (S : HalfDuplexSys Q₀ Q₁ Msg) (p p' : Q₀ × Q₁) :
    p' ∈ summaryAdj S p ↔ HDSummaryStep S p p' := by
  simp only [summaryAdj, Finset.mem_filter, Finset.mem_univ, true_and,
    Bool.or_eq_true, prodReach01_iff, prodReach10_iff]
  rcases p with ⟨p0, p1⟩
  rcases p' with ⟨p0', p1'⟩
  rfl

private theorem summaryReach_iff {Q₀ Q₁ Msg : Type} [Fintype Q₀] [DecidableEq Q₀]
    [Fintype Q₁] [DecidableEq Q₁] [DecidableEq Msg]
    (S : HalfDuplexSys Q₀ Q₁ Msg) (p p' : Q₀ × Q₁) :
    finGraphReach (summaryAdj S) p p' = true ↔ Relation.ReflTransGen (HDSummaryStep S) p p' := by
  rw [finGraphReach_eq_true_iff]
  constructor
  · intro h; exact LCS.reflTransGen_mono (fun a b hab => (mem_summaryAdj_iff S a b).mp hab) h
  · intro h; exact LCS.reflTransGen_mono (fun a b hab => (mem_summaryAdj_iff S a b).mpr hab) h

/-- List append equation solver: `u ++ w_s = w_r ++ u₁` iff `w_r` is a prefix of `u` or `u` is a
prefix of `w_r`. -/
private theorem list_append_eq_append_iff {α : Type} :
    ∀ (u w_s w_r u₁ : List α), u ++ w_s = w_r ++ u₁ ↔
      (∃ k ≤ u.length, w_r = u.take k ∧ u₁ = u.drop k ++ w_s) ∨
      (∃ ext : List α, w_r = u ++ ext ∧ w_s = ext ++ u₁)
  | u, w_s, w_r, u₁ => by
    constructor
    · intro h
      by_cases hlen : w_r.length ≤ u.length
      · refine Or.inl ⟨w_r.length, hlen, ?_, ?_⟩
        · have htake := congrArg (List.take w_r.length) h
          rw [List.take_append_of_le_length hlen] at htake
          simpa [List.take_left] using htake.symm
        · have hdrop := congrArg (List.drop w_r.length) h
          rw [List.drop_append_of_le_length hlen] at hdrop
          simpa [List.drop_left] using hdrop.symm
      · have hle : u.length ≤ w_r.length := Nat.le_of_not_ge hlen
        have hdrop := congrArg (List.drop u.length) h
        have htake := congrArg (List.take u.length) h
        have hwu : w_r.take u.length = u := by
          rw [List.take_append_of_le_length hle] at htake
          simpa using htake.symm
        refine Or.inr ⟨w_r.drop u.length, ?_, ?_⟩
        · conv_lhs => rw [← List.take_append_drop u.length w_r, hwu]
        · rw [List.drop_append_of_le_length hle] at hdrop
          simpa using hdrop
    · rintro (⟨k, _, rfl, rfl⟩ | ⟨ext, rfl, rfl⟩)
      · rw [← List.append_assoc, List.take_append_drop]
      · rw [List.append_assoc]

/-- Prefix characterization of `HDResidual01` suitable for finite decision procedures. -/
private theorem hdResidual01_iff {Q₀ Q₁ Msg : Type} [Fintype Q₀] [DecidableEq Q₀]
    [Fintype Q₁] [DecidableEq Q₁] [DecidableEq Msg]
    (S : HalfDuplexSys Q₀ Q₁ Msg) (q0 : Q₀) (q1 : Q₁) (u : List Msg) (c_end : HDConfig Q₀ Q₁ Msg) :
    HDResidual01 S q0 q1 u c_end ↔
      c_end.w10 = [] ∧
      ((∃ k : Fin (u.length + 1),
          ∃ rem_suf : List Msg, u.drop k.1 ++ rem_suf = c_end.w01 ∧
            SendTrace S.m0 q0 rem_suf c_end.q0 ∧
            RecvTrace S.m1 q1 (u.take k.1) c_end.q1) ∨
       (∃ (q0m : Q₀) (q1m : Q₁),
          RecvTrace S.m1 q1 u q1m ∧
          finGraphReach (prodAdj01 S) (q0, q1m) (q0m, c_end.q1) = true ∧
          SendTrace S.m0 q0m c_end.w01 c_end.q0)) := by
  constructor
  · rintro ⟨hw10, w_s, w_r, hs, hr, heq⟩
    refine ⟨hw10, ?_⟩
    rcases (list_append_eq_append_iff u w_s w_r c_end.w01).mp heq with
      ⟨k, hk, hwr, hu1⟩ | ⟨ext, hwr, hws⟩
    · refine Or.inl ⟨⟨k, Nat.lt_succ_of_le hk⟩, w_s, hu1.symm, hs, ?_⟩
      simpa [hwr] using hr
    · subst hwr hws
      obtain ⟨q1m, hr1, hr2⟩ := RecvTrace.append_iff.mp hr
      obtain ⟨q0m, hs1, hs2⟩ := SendTrace.append_iff.mp hs
      exact Or.inr ⟨q0m, q1m, hr1, (prodReach01_iff S (q0, q1m) (q0m, c_end.q1)).mpr
        ⟨ext, hs1, hr2⟩, hs2⟩
  · rintro ⟨hw10, hcases⟩
    refine ⟨hw10, ?_⟩
    rcases hcases with ⟨k, rem_suf, hdrop, hs, hr⟩ | ⟨q0m, q1m, hr1, hreach, hs2⟩
    · refine ⟨rem_suf, u.take k.1, hs, hr, ?_⟩
      rw [← hdrop, ← List.append_assoc, List.take_append_drop]
    · obtain ⟨ext, hs1, hr2⟩ := (prodReach01_iff S (q0, q1m) (q0m, c_end.q1)).mp hreach
      exact ⟨ext ++ c_end.w01, u ++ ext, SendTrace.append_iff.mpr ⟨q0m, hs1, hs2⟩,
        RecvTrace.append_iff.mpr ⟨q1m, hr1, hr2⟩, by simp [List.append_assoc]⟩

/-- Prefix characterization of `HDResidual10` suitable for finite decision procedures. -/
private theorem hdResidual10_iff {Q₀ Q₁ Msg : Type} [Fintype Q₀] [DecidableEq Q₀]
    [Fintype Q₁] [DecidableEq Q₁] [DecidableEq Msg]
    (S : HalfDuplexSys Q₀ Q₁ Msg) (q0 : Q₀) (q1 : Q₁) (v : List Msg) (c_end : HDConfig Q₀ Q₁ Msg) :
    HDResidual10 S q0 q1 v c_end ↔
      c_end.w01 = [] ∧
      ((∃ k : Fin (v.length + 1),
          ∃ rem_suf : List Msg, v.drop k.1 ++ rem_suf = c_end.w10 ∧
            SendTrace S.m1 q1 rem_suf c_end.q1 ∧
            RecvTrace S.m0 q0 (v.take k.1) c_end.q0) ∨
       (∃ (q0m : Q₀) (q1m : Q₁),
          RecvTrace S.m0 q0 v q0m ∧
          finGraphReach (prodAdj10 S) (q0m, q1) (c_end.q0, q1m) = true ∧
          SendTrace S.m1 q1m c_end.w10 c_end.q1)) := by
  constructor
  · rintro ⟨hw01, w_s, w_r, hs, hr, heq⟩
    refine ⟨hw01, ?_⟩
    rcases (list_append_eq_append_iff v w_s w_r c_end.w10).mp heq with
      ⟨k, hk, hwr, hv1⟩ | ⟨ext, hwr, hws⟩
    · refine Or.inl ⟨⟨k, Nat.lt_succ_of_le hk⟩, w_s, hv1.symm, hs, ?_⟩
      simpa [hwr] using hr
    · subst hwr hws
      obtain ⟨q0m, hr1, hr2⟩ := RecvTrace.append_iff.mp hr
      obtain ⟨q1m, hs1, hs2⟩ := SendTrace.append_iff.mp hs
      exact Or.inr ⟨q0m, q1m, hr1, (prodReach10_iff S (q0m, q1) (c_end.q0, q1m)).mpr
        ⟨ext, hs1, hr2⟩, hs2⟩
  · rintro ⟨hw01, hcases⟩
    refine ⟨hw01, ?_⟩
    rcases hcases with ⟨k, rem_suf, hdrop, hs, hr⟩ | ⟨q0m, q1m, hr1, hreach, hs2⟩
    · refine ⟨rem_suf, v.take k.1, hs, hr, ?_⟩
      rw [← hdrop, ← List.append_assoc, List.take_append_drop]
    · obtain ⟨ext, hs1, hr2⟩ := (prodReach10_iff S (q0m, q1) (c_end.q0, q1m)).mp hreach
      exact ⟨ext ++ c_end.w10, v ++ ext, SendTrace.append_iff.mpr ⟨q1m, hs1, hs2⟩,
        RecvTrace.append_iff.mpr ⟨q0m, hr1, hr2⟩, by simp [List.append_assoc]⟩

private instance instDecidablePrefixSufEq {α : Type} [DecidableEq α]
    (pre tgt : List α) (P : List α → Prop) [DecidablePred P] :
    Decidable (∃ rem : List α, pre ++ rem = tgt ∧ P rem) :=
  if h : pre = tgt.take pre.length then
    if hp : P (tgt.drop pre.length) then
      isTrue ⟨tgt.drop pre.length, by
        conv_rhs => rw [← List.take_append_drop pre.length tgt]
        rw [← h], hp⟩
    else
      isFalse fun ⟨rem, heq, hpr⟩ => by
        have hdrop := congrArg (List.drop pre.length) heq
        simp only [List.drop_left] at hdrop
        exact hp (hdrop ▸ hpr)
  else
    isFalse fun ⟨rem, heq, _⟩ => by
      have htake := congrArg (List.take pre.length) heq
      simp only [List.take_left] at htake
      exact h htake

/-- Decidability of `HDResidual01` via bounded prefix splitting and `prodAdj01` reachability. -/
instance instDecidableHDResidual01 {Q₀ Q₁ Msg : Type} [Fintype Q₀] [DecidableEq Q₀]
    [Fintype Q₁] [DecidableEq Q₁] [DecidableEq Msg]
    (S : HalfDuplexSys Q₀ Q₁ Msg) (q0 : Q₀) (q1 : Q₁) (u : List Msg) (c_end : HDConfig Q₀ Q₁ Msg) :
    Decidable (HDResidual01 S q0 q1 u c_end) :=
  decidable_of_iff _ (hdResidual01_iff S q0 q1 u c_end).symm

/-- Decidability of `HDResidual10` via bounded prefix splitting and `prodAdj10` reachability. -/
instance instDecidableHDResidual10 {Q₀ Q₁ Msg : Type} [Fintype Q₀] [DecidableEq Q₀]
    [Fintype Q₁] [DecidableEq Q₁] [DecidableEq Msg]
    (S : HalfDuplexSys Q₀ Q₁ Msg) (q0 : Q₀) (q1 : Q₁) (v : List Msg) (c_end : HDConfig Q₀ Q₁ Msg) :
    Decidable (HDResidual10 S q0 q1 v c_end) :=
  decidable_of_iff _ (hdResidual10_iff S q0 q1 v c_end).symm

/-- Decidability of `HDTailPhase`. -/
instance instDecidableHDTailPhase {Q₀ Q₁ Msg : Type} [Fintype Q₀] [DecidableEq Q₀]
    [Fintype Q₁] [DecidableEq Q₁] [DecidableEq Msg]
    (S : HalfDuplexSys Q₀ Q₁ Msg) (p : Q₀ × Q₁) (c_end : HDConfig Q₀ Q₁ Msg) :
    Decidable (HDTailPhase S p c_end) :=
  inferInstanceAs (Decidable (HDResidual01 S p.1 p.2 [] c_end ∨ HDResidual10 S p.1 p.2 [] c_end))

private theorem hdDrain01_iff {Q₀ Q₁ Msg : Type} [Fintype Q₀] [DecidableEq Q₀]
    [Fintype Q₁] [DecidableEq Q₁] [DecidableEq Msg]
    (S : HalfDuplexSys Q₀ Q₁ Msg) (q0 : Q₀) (q1 : Q₁) (u : List Msg) (p_drain : Q₀ × Q₁) :
    (∃ w_s, SendTrace S.m0 q0 w_s p_drain.1 ∧ RecvTrace S.m1 q1 (u ++ w_s) p_drain.2) ↔
      ∃ q1m : Q₁, RecvTrace S.m1 q1 u q1m ∧
        finGraphReach (prodAdj01 S) (q0, q1m) p_drain = true := by
  constructor
  · rintro ⟨w_s, hs, hr⟩
    obtain ⟨q1m, hr1, hr2⟩ := RecvTrace.append_iff.mp hr
    exact ⟨q1m, hr1, (prodReach01_iff S (q0, q1m) p_drain).mpr ⟨w_s, hs, hr2⟩⟩
  · rintro ⟨q1m, hr1, hreach⟩
    obtain ⟨w_s, hs, hr2⟩ := (prodReach01_iff S (q0, q1m) p_drain).mp hreach
    exact ⟨w_s, hs, RecvTrace.append_iff.mpr ⟨q1m, hr1, hr2⟩⟩

private theorem hdDrain10_iff {Q₀ Q₁ Msg : Type} [Fintype Q₀] [DecidableEq Q₀]
    [Fintype Q₁] [DecidableEq Q₁] [DecidableEq Msg]
    (S : HalfDuplexSys Q₀ Q₁ Msg) (q0 : Q₀) (q1 : Q₁) (v : List Msg) (p_drain : Q₀ × Q₁) :
    (∃ w_s, SendTrace S.m1 q1 w_s p_drain.2 ∧ RecvTrace S.m0 q0 (v ++ w_s) p_drain.1) ↔
      ∃ q0m : Q₀, RecvTrace S.m0 q0 v q0m ∧
        finGraphReach (prodAdj10 S) (q0m, q1) p_drain = true := by
  constructor
  · rintro ⟨w_s, hs, hr⟩
    obtain ⟨q0m, hr1, hr2⟩ := RecvTrace.append_iff.mp hr
    exact ⟨q0m, hr1, (prodReach10_iff S (q0m, q1) p_drain).mpr ⟨w_s, hs, hr2⟩⟩
  · rintro ⟨q0m, hr1, hreach⟩
    obtain ⟨w_s, hs, hr2⟩ := (prodReach10_iff S (q0m, q1) p_drain).mp hreach
    exact ⟨w_s, hs, RecvTrace.append_iff.mpr ⟨q0m, hr1, hr2⟩⟩

/-- **Main Half-Duplex Reachability Decidability Theorem (`Cécé & Finkel 2005`, Theorem 5):**
Configuration reachability between any half-duplex starting configuration and arbitrary target
configuration in a finite-state 2-machine FIFO system is unconditionally decidable. -/
def hd2_reachability_decidable {Q₀ Q₁ Msg : Type} [Fintype Q₀] [DecidableEq Q₀]
    [Fintype Q₁] [DecidableEq Q₁] [DecidableEq Msg]
    (S : HalfDuplexSys Q₀ Q₁ Msg) (c_init : HDConfig Q₀ Q₁ Msg) (hc : c_init.IsHalfDuplex) :
    ∀ c_end : HDConfig Q₀ Q₁ Msg, Decidable (HDReach S c_init c_end) := fun c_end =>
  let rhs : Prop :=
    (c_init.w10 = [] ∧ HDResidual01 S c_init.q0 c_init.q1 c_init.w01 c_end) ∨
    (c_init.w01 = [] ∧ HDResidual10 S c_init.q0 c_init.q1 c_init.w10 c_end) ∨
    ∃ (p_drain p_mid : Q₀ × Q₁),
      ((c_init.w10 = [] ∧ ∃ q1m : Q₁,
          RecvTrace S.m1 c_init.q1 c_init.w01 q1m ∧
          finGraphReach (prodAdj01 S) (c_init.q0, q1m) p_drain = true) ∨
       (c_init.w01 = [] ∧ ∃ q0m : Q₀,
          RecvTrace S.m0 c_init.q0 c_init.w10 q0m ∧
          finGraphReach (prodAdj10 S) (q0m, c_init.q1) p_drain = true)) ∧
      finGraphReach (summaryAdj S) p_drain p_mid = true ∧
      HDTailPhase S p_mid c_end
  decidable_of_iff rhs (by
    rw [hd2_phase_decomposition S c_init c_end hc]
    simp only [rhs, hdDrain01_iff, hdDrain10_iff, summaryReach_iff])

/-- Control-state reachability predicate for 2-machine half-duplex FIFO systems: whether control
pair `(q0', q1')` is reachable from `c_init` for some final buffer contents. -/
def HDControlReachable {Q₀ Q₁ Msg : Type} (S : HalfDuplexSys Q₀ Q₁ Msg)
    (c_init : HDConfig Q₀ Q₁ Msg) (q0' : Q₀) (q1' : Q₁) : Prop :=
  ∃ c_end : HDConfig Q₀ Q₁ Msg, HDReach S c_init c_end ∧ c_end.q0 = q0' ∧ c_end.q1 = q1'

/-- Finite adjacency set of pure send transitions in a single `HDAutomaton`. -/
def sendAdj {Q Msg : Type} [DecidableEq Q] (M : HDAutomaton Q Msg) (q : Q) : Finset Q :=
  (M.edges.filterMap fun e =>
    if e.1 = q then match e.2.1 with | .send _ => some e.2.2 | .recv _ => none
    else none).toFinset

private theorem mem_sendAdj_iff {Q Msg : Type} [DecidableEq Q] (M : HDAutomaton Q Msg) (q q' : Q) :
    q' ∈ sendAdj M q ↔ ∃ a : Msg, (q, .send a, q') ∈ M.edges := by
  simp only [sendAdj, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨⟨x, act, y⟩, hx, hif⟩
    dsimp at hif
    split_ifs at hif with hq
    subst hq
    cases act with
    | recv _ => simp at hif
    | send a =>
      have hy : y = q' := Option.some.inj hif
      subst hy
      exact ⟨a, hx⟩
  · rintro ⟨a, ha⟩
    exact ⟨(q, .send a, q'), ha, by simp⟩

private theorem sendReach_iff {Q Msg : Type} [Fintype Q] [DecidableEq Q]
    (M : HDAutomaton Q Msg) (q q' : Q) :
    finGraphReach (sendAdj M) q q' = true ↔ ∃ w : List Msg, SendTrace M q w q' := by
  rw [finGraphReach_eq_true_iff]
  constructor
  · intro hr
    induction hr using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[], SendTrace.nil _⟩
    | @head a b hstep _ ih =>
      obtain ⟨sym, he⟩ := (mem_sendAdj_iff M a b).mp hstep
      obtain ⟨w, hw⟩ := ih
      exact ⟨sym :: w, SendTrace.cons he hw⟩
  · rintro ⟨w, hs⟩
    induction w generalizing q with
    | nil =>
      cases hs
      exact Relation.ReflTransGen.refl
    | cons sym rest ih =>
      cases hs with
      | @cons _ qm _ _ _ he hs_rest =>
        exact Relation.ReflTransGen.head ((mem_sendAdj_iff M q qm).mpr ⟨sym, he⟩) (ih qm hs_rest)

private theorem hdResidual01_control_iff {Q₀ Q₁ Msg : Type} [Fintype Q₀] [DecidableEq Q₀]
    [Fintype Q₁] [DecidableEq Q₁] [DecidableEq Msg]
    (S : HalfDuplexSys Q₀ Q₁ Msg) (q0 : Q₀) (q1 : Q₁) (u : List Msg) (q0' : Q₀) (q1' : Q₁) :
    (∃ c_end : HDConfig Q₀ Q₁ Msg, c_end.q0 = q0' ∧ c_end.q1 = q1' ∧
        HDResidual01 S q0 q1 u c_end) ↔
      (∃ k : Fin (u.length + 1),
          finGraphReach (sendAdj S.m0) q0 q0' = true ∧
          RecvTrace S.m1 q1 (u.take k.1) q1') ∨
      (∃ (q0m : Q₀) (q1m : Q₁),
          RecvTrace S.m1 q1 u q1m ∧
          finGraphReach (prodAdj01 S) (q0, q1m) (q0m, q1') = true ∧
          finGraphReach (sendAdj S.m0) q0m q0' = true) := by
  constructor
  · rintro ⟨c_end, rfl, rfl, hres⟩
    rw [hdResidual01_iff] at hres
    rcases hres with ⟨_, ⟨k, rem_suf, _, hs, hr⟩ | ⟨q0m, q1m, hr1, hreach, hs2⟩⟩
    · exact Or.inl ⟨k, (sendReach_iff S.m0 q0 c_end.q0).mpr ⟨rem_suf, hs⟩, hr⟩
    · exact Or.inr ⟨q0m, q1m, hr1, hreach, (sendReach_iff S.m0 q0m c_end.q0).mpr ⟨c_end.w01, hs2⟩⟩
  · rintro (⟨k, hsend, hrecv⟩ | ⟨q0m, q1m, hrecv, hreach, hsend⟩)
    · obtain ⟨w_s, hs⟩ := (sendReach_iff S.m0 q0 q0').mp hsend
      let c_end : HDConfig Q₀ Q₁ Msg := ⟨q0', q1', u.drop k.1 ++ w_s, []⟩
      refine ⟨c_end, rfl, rfl, ?_⟩
      rw [hdResidual01_iff]
      exact ⟨rfl, Or.inl ⟨k, w_s, rfl, hs, hrecv⟩⟩
    · obtain ⟨w_s, hs2⟩ := (sendReach_iff S.m0 q0m q0').mp hsend
      let c_end : HDConfig Q₀ Q₁ Msg := ⟨q0', q1', w_s, []⟩
      refine ⟨c_end, rfl, rfl, ?_⟩
      rw [hdResidual01_iff]
      exact ⟨rfl, Or.inr ⟨q0m, q1m, hrecv, hreach, hs2⟩⟩

private theorem hdResidual10_control_iff {Q₀ Q₁ Msg : Type} [Fintype Q₀] [DecidableEq Q₀]
    [Fintype Q₁] [DecidableEq Q₁] [DecidableEq Msg]
    (S : HalfDuplexSys Q₀ Q₁ Msg) (q0 : Q₀) (q1 : Q₁) (v : List Msg) (q0' : Q₀) (q1' : Q₁) :
    (∃ c_end : HDConfig Q₀ Q₁ Msg, c_end.q0 = q0' ∧ c_end.q1 = q1' ∧
        HDResidual10 S q0 q1 v c_end) ↔
      (∃ k : Fin (v.length + 1),
          finGraphReach (sendAdj S.m1) q1 q1' = true ∧
          RecvTrace S.m0 q0 (v.take k.1) q0') ∨
      (∃ (q0m : Q₀) (q1m : Q₁),
          RecvTrace S.m0 q0 v q0m ∧
          finGraphReach (prodAdj10 S) (q0m, q1) (q0', q1m) = true ∧
          finGraphReach (sendAdj S.m1) q1m q1' = true) := by
  constructor
  · rintro ⟨c_end, rfl, rfl, hres⟩
    rw [hdResidual10_iff] at hres
    rcases hres with ⟨_, ⟨k, rem_suf, _, hs, hr⟩ | ⟨q0m, q1m, hr1, hreach, hs2⟩⟩
    · exact Or.inl ⟨k, (sendReach_iff S.m1 q1 c_end.q1).mpr ⟨rem_suf, hs⟩, hr⟩
    · exact Or.inr ⟨q0m, q1m, hr1, hreach, (sendReach_iff S.m1 q1m c_end.q1).mpr ⟨c_end.w10, hs2⟩⟩
  · rintro (⟨k, hsend, hrecv⟩ | ⟨q0m, q1m, hrecv, hreach, hsend⟩)
    · obtain ⟨w_s, hs⟩ := (sendReach_iff S.m1 q1 q1').mp hsend
      let c_end : HDConfig Q₀ Q₁ Msg := ⟨q0', q1', [], v.drop k.1 ++ w_s⟩
      refine ⟨c_end, rfl, rfl, ?_⟩
      rw [hdResidual10_iff]
      exact ⟨rfl, Or.inl ⟨k, w_s, rfl, hs, hrecv⟩⟩
    · obtain ⟨w_s, hs2⟩ := (sendReach_iff S.m1 q1m q1').mp hsend
      let c_end : HDConfig Q₀ Q₁ Msg := ⟨q0', q1', [], w_s⟩
      refine ⟨c_end, rfl, rfl, ?_⟩
      rw [hdResidual10_iff]
      exact ⟨rfl, Or.inr ⟨q0m, q1m, hrecv, hreach, hs2⟩⟩

private theorem hdTailPhase_control_iff {Q₀ Q₁ Msg : Type} [Fintype Q₀] [DecidableEq Q₀]
    [Fintype Q₁] [DecidableEq Q₁] [DecidableEq Msg]
    (S : HalfDuplexSys Q₀ Q₁ Msg) (p : Q₀ × Q₁) (q0' : Q₀) (q1' : Q₁) :
    (∃ c_end : HDConfig Q₀ Q₁ Msg, c_end.q0 = q0' ∧ c_end.q1 = q1' ∧ HDTailPhase S p c_end) ↔
      (finGraphReach (sendAdj S.m0) p.1 q0' = true ∧ p.2 = q1') ∨
      (∃ q0m : Q₀, finGraphReach (prodAdj01 S) p (q0m, q1') = true ∧
          finGraphReach (sendAdj S.m0) q0m q0' = true) ∨
      (finGraphReach (sendAdj S.m1) p.2 q1' = true ∧ p.1 = q0') ∨
      (∃ q1m : Q₁, finGraphReach (prodAdj10 S) p (q0', q1m) = true ∧
          finGraphReach (sendAdj S.m1) q1m q1' = true) := by
  have hnil0 : ∀ (M : HDAutomaton Q₀ Msg) (a b : Q₀), RecvTrace M a [] b ↔ a = b := fun M a b =>
    ⟨fun h => by cases h; rfl, fun h => h ▸ RecvTrace.nil a⟩
  have hnil1 : ∀ (M : HDAutomaton Q₁ Msg) (a b : Q₁), RecvTrace M a [] b ↔ a = b := fun M a b =>
    ⟨fun h => by cases h; rfl, fun h => h ▸ RecvTrace.nil a⟩
  constructor
  · rintro ⟨c_end, hq0, hq1, h01 | h10⟩
    · have hc01 : ∃ c_end, c_end.q0 = q0' ∧ c_end.q1 = q1' ∧ HDResidual01 S p.1 p.2 [] c_end :=
        ⟨c_end, hq0, hq1, h01⟩
      rw [hdResidual01_control_iff] at hc01
      rcases hc01 with ⟨k, hs, hr⟩ | ⟨q0m, q1m, hr1, hreach, hs2⟩
      · have hk0 : k.1 = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp k.2)
        rw [hk0, List.take_zero, hnil1] at hr
        exact Or.inl ⟨hs, hr⟩
      · rw [hnil1] at hr1
        subst hr1
        exact Or.inr (Or.inl ⟨q0m, hreach, hs2⟩)
    · have hc10 : ∃ c_end, c_end.q0 = q0' ∧ c_end.q1 = q1' ∧ HDResidual10 S p.1 p.2 [] c_end :=
        ⟨c_end, hq0, hq1, h10⟩
      rw [hdResidual10_control_iff] at hc10
      rcases hc10 with ⟨k, hs, hr⟩ | ⟨q0m, q1m, hr1, hreach, hs2⟩
      · have hk0 : k.1 = 0 := Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp k.2)
        rw [hk0, List.take_zero, hnil0] at hr
        exact Or.inr (Or.inr (Or.inl ⟨hs, hr⟩))
      · rw [hnil0] at hr1
        subst hr1
        exact Or.inr (Or.inr (Or.inr ⟨q1m, hreach, hs2⟩))
  · rintro (⟨hs, rfl⟩ | ⟨q0m, hreach, hs⟩ | ⟨hs, rfl⟩ | ⟨q1m, hreach, hs⟩)
    · have hex : ∃ c_end, c_end.q0 = q0' ∧ c_end.q1 = p.2 ∧ HDResidual01 S p.1 p.2 [] c_end :=
        (hdResidual01_control_iff S p.1 p.2 [] q0' p.2).mpr
          (Or.inl ⟨⟨0, Nat.zero_lt_succ _⟩, hs, RecvTrace.nil _⟩)
      rcases hex with ⟨c_end, h0, h1, hres⟩
      exact ⟨c_end, h0, h1, Or.inl hres⟩
    · have hex : ∃ c_end, c_end.q0 = q0' ∧ c_end.q1 = q1' ∧ HDResidual01 S p.1 p.2 [] c_end :=
        (hdResidual01_control_iff S p.1 p.2 [] q0' q1').mpr
          (Or.inr ⟨q0m, p.2, RecvTrace.nil _, hreach, hs⟩)
      rcases hex with ⟨c_end, h0, h1, hres⟩
      exact ⟨c_end, h0, h1, Or.inl hres⟩
    · have hex : ∃ c_end, c_end.q0 = p.1 ∧ c_end.q1 = q1' ∧ HDResidual10 S p.1 p.2 [] c_end :=
        (hdResidual10_control_iff S p.1 p.2 [] p.1 q1').mpr
          (Or.inl ⟨⟨0, Nat.zero_lt_succ _⟩, hs, RecvTrace.nil _⟩)
      rcases hex with ⟨c_end, h0, h1, hres⟩
      exact ⟨c_end, h0, h1, Or.inr hres⟩
    · have hex : ∃ c_end, c_end.q0 = q0' ∧ c_end.q1 = q1' ∧ HDResidual10 S p.1 p.2 [] c_end :=
        (hdResidual10_control_iff S p.1 p.2 [] q0' q1').mpr
          (Or.inr ⟨p.1, q1m, RecvTrace.nil _, hreach, hs⟩)
      rcases hex with ⟨c_end, h0, h1, hres⟩
      exact ⟨c_end, h0, h1, Or.inr hres⟩

private def HDControlDirect01 {Q₀ Q₁ Msg : Type} [Fintype Q₀] [DecidableEq Q₀]
    [Fintype Q₁] [DecidableEq Q₁] [DecidableEq Msg]
    (S : HalfDuplexSys Q₀ Q₁ Msg) (c_init : HDConfig Q₀ Q₁ Msg) (q0' : Q₀) (q1' : Q₁) : Prop :=
  c_init.w10 = [] ∧
    ((∃ k : Fin (c_init.w01.length + 1),
        finGraphReach (sendAdj S.m0) c_init.q0 q0' = true ∧
        RecvTrace S.m1 c_init.q1 (c_init.w01.take k.1) q1') ∨
     (∃ (q0m : Q₀) (q1m : Q₁),
        RecvTrace S.m1 c_init.q1 c_init.w01 q1m ∧
        finGraphReach (prodAdj01 S) (c_init.q0, q1m) (q0m, q1') = true ∧
        finGraphReach (sendAdj S.m0) q0m q0' = true))

private def HDControlDirect10 {Q₀ Q₁ Msg : Type} [Fintype Q₀] [DecidableEq Q₀]
    [Fintype Q₁] [DecidableEq Q₁] [DecidableEq Msg]
    (S : HalfDuplexSys Q₀ Q₁ Msg) (c_init : HDConfig Q₀ Q₁ Msg) (q0' : Q₀) (q1' : Q₁) : Prop :=
  c_init.w01 = [] ∧
    ((∃ k : Fin (c_init.w10.length + 1),
        finGraphReach (sendAdj S.m1) c_init.q1 q1' = true ∧
        RecvTrace S.m0 c_init.q0 (c_init.w10.take k.1) q0') ∨
     (∃ (q0m : Q₀) (q1m : Q₁),
        RecvTrace S.m0 c_init.q0 c_init.w10 q0m ∧
        finGraphReach (prodAdj10 S) (q0m, c_init.q1) (q0', q1m) = true ∧
        finGraphReach (sendAdj S.m1) q1m q1' = true))

private def HDControlDrain {Q₀ Q₁ Msg : Type} [Fintype Q₀] [DecidableEq Q₀]
    [Fintype Q₁] [DecidableEq Q₁] [DecidableEq Msg]
    (S : HalfDuplexSys Q₀ Q₁ Msg) (c_init : HDConfig Q₀ Q₁ Msg) (p_drain : Q₀ × Q₁) : Prop :=
  (c_init.w10 = [] ∧ ∃ q1m : Q₁,
      RecvTrace S.m1 c_init.q1 c_init.w01 q1m ∧
      finGraphReach (prodAdj01 S) (c_init.q0, q1m) p_drain = true) ∨
  (c_init.w01 = [] ∧ ∃ q0m : Q₀,
      RecvTrace S.m0 c_init.q0 c_init.w10 q0m ∧
      finGraphReach (prodAdj10 S) (q0m, c_init.q1) p_drain = true)

private def HDControlTail {Q₀ Q₁ Msg : Type} [Fintype Q₀] [DecidableEq Q₀]
    [Fintype Q₁] [DecidableEq Q₁] [DecidableEq Msg]
    (S : HalfDuplexSys Q₀ Q₁ Msg) (p_mid : Q₀ × Q₁) (q0' : Q₀) (q1' : Q₁) : Prop :=
  (finGraphReach (sendAdj S.m0) p_mid.1 q0' = true ∧ p_mid.2 = q1') ∨
  (∃ q0m : Q₀, finGraphReach (prodAdj01 S) p_mid (q0m, q1') = true ∧
      finGraphReach (sendAdj S.m0) q0m q0' = true) ∨
  (finGraphReach (sendAdj S.m1) p_mid.2 q1' = true ∧ p_mid.1 = q0') ∨
  (∃ q1m : Q₁, finGraphReach (prodAdj10 S) p_mid (q0', q1m) = true ∧
      finGraphReach (sendAdj S.m1) q1m q1' = true)

private instance instDecidableHDControlDirect01 {Q₀ Q₁ Msg : Type} [Fintype Q₀] [DecidableEq Q₀]
    [Fintype Q₁] [DecidableEq Q₁] [DecidableEq Msg]
    (S : HalfDuplexSys Q₀ Q₁ Msg) (c_init : HDConfig Q₀ Q₁ Msg) (q0' : Q₀) (q1' : Q₁) :
    Decidable (HDControlDirect01 S c_init q0' q1') := by
  unfold HDControlDirect01
  exact inferInstance

private instance instDecidableHDControlDirect10 {Q₀ Q₁ Msg : Type} [Fintype Q₀] [DecidableEq Q₀]
    [Fintype Q₁] [DecidableEq Q₁] [DecidableEq Msg]
    (S : HalfDuplexSys Q₀ Q₁ Msg) (c_init : HDConfig Q₀ Q₁ Msg) (q0' : Q₀) (q1' : Q₁) :
    Decidable (HDControlDirect10 S c_init q0' q1') := by
  unfold HDControlDirect10
  exact inferInstance

private instance instDecidableHDControlDrain {Q₀ Q₁ Msg : Type} [Fintype Q₀] [DecidableEq Q₀]
    [Fintype Q₁] [DecidableEq Q₁] [DecidableEq Msg]
    (S : HalfDuplexSys Q₀ Q₁ Msg) (c_init : HDConfig Q₀ Q₁ Msg) (p_drain : Q₀ × Q₁) :
    Decidable (HDControlDrain S c_init p_drain) := by
  unfold HDControlDrain
  exact inferInstance

private instance instDecidableHDControlTail {Q₀ Q₁ Msg : Type} [Fintype Q₀] [DecidableEq Q₀]
    [Fintype Q₁] [DecidableEq Q₁] [DecidableEq Msg]
    (S : HalfDuplexSys Q₀ Q₁ Msg) (p_mid : Q₀ × Q₁) (q0' : Q₀) (q1' : Q₁) :
    Decidable (HDControlTail S p_mid q0' q1') := by
  unfold HDControlTail
  exact inferInstance

/-- **Control-State Reachability Decidability for Half-Duplex 2-CFSMs (`Cécé & Finkel 2005`):**
Target control-state reachability (`∃ c_end, HDReach S c_init c_end ∧ c_end.q0 = q0' ∧
c_end.q1 = q1'`) from any half-duplex starting configuration is decidable over finite-state
2-machine FIFO systems. -/
def hd2_controlStateReachability_decidable {Q₀ Q₁ Msg : Type} [Fintype Q₀] [DecidableEq Q₀]
    [Fintype Q₁] [DecidableEq Q₁] [DecidableEq Msg]
    (S : HalfDuplexSys Q₀ Q₁ Msg) (c_init : HDConfig Q₀ Q₁ Msg) (hc : c_init.IsHalfDuplex) :
    ∀ (q0' : Q₀) (q1' : Q₁), Decidable (HDControlReachable S c_init q0' q1') := fun q0' q1' =>
  decidable_of_iff
    (HDControlDirect01 S c_init q0' q1' ∨
     HDControlDirect10 S c_init q0' q1' ∨
     ∃ (p_drain p_mid : Q₀ × Q₁),
       HDControlDrain S c_init p_drain ∧
       finGraphReach (summaryAdj S) p_drain p_mid = true ∧
       HDControlTail S p_mid q0' q1') (by
    constructor
    · rintro (⟨hw10, hres⟩ | ⟨hw01, hres⟩ | ⟨p_drain, p_mid, hdrain, hsum, htail⟩)
      · obtain ⟨c_end, hq0, hq1, hc01⟩ := (hdResidual01_control_iff S _ _ _ q0' q1').mpr hres
        exact ⟨c_end, (hd2_phase_decomposition S c_init c_end hc).mpr (Or.inl ⟨hw10, hc01⟩),
          hq0, hq1⟩
      · obtain ⟨c_end, hq0, hq1, hc10⟩ := (hdResidual10_control_iff S _ _ _ q0' q1').mpr hres
        exact ⟨c_end, (hd2_phase_decomposition S c_init c_end hc).mpr (Or.inr (Or.inl ⟨hw01, hc10⟩)),
          hq0, hq1⟩
      · obtain ⟨c_end, hq0, hq1, htp⟩ := (hdTailPhase_control_iff S p_mid q0' q1').mpr htail
        have hdrain' : (c_init.w10 = [] ∧ ∃ w_s, SendTrace S.m0 c_init.q0 w_s p_drain.1 ∧
            RecvTrace S.m1 c_init.q1 (c_init.w01 ++ w_s) p_drain.2) ∨
          (c_init.w01 = [] ∧ ∃ w_s, SendTrace S.m1 c_init.q1 w_s p_drain.2 ∧
            RecvTrace S.m0 c_init.q0 (c_init.w10 ++ w_s) p_drain.1) := by
          rcases hdrain with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · exact Or.inl ⟨h0, (hdDrain01_iff S _ _ _ _).mpr h1⟩
          · exact Or.inr ⟨h0, (hdDrain10_iff S _ _ _ _).mpr h1⟩
        exact ⟨c_end, (hd2_phase_decomposition S c_init c_end hc).mpr
          (Or.inr (Or.inr ⟨p_drain, p_mid, hdrain', (summaryReach_iff S _ _).mp hsum, htp⟩)),
          hq0, hq1⟩
    · rintro ⟨c_end, hr, hq0, hq1⟩
      rcases (hd2_phase_decomposition S c_init c_end hc).mp hr with
        ⟨hw10, hc01⟩ | ⟨hw01, hc10⟩ | ⟨p_drain, p_mid, hdrain, hsum, htp⟩
      · exact Or.inl ⟨hw10, (hdResidual01_control_iff S _ _ _ q0' q1').mp ⟨c_end, hq0, hq1, hc01⟩⟩
      · exact Or.inr (Or.inl ⟨hw01,
          (hdResidual10_control_iff S _ _ _ q0' q1').mp ⟨c_end, hq0, hq1, hc10⟩⟩)
      · have hdrain' : (c_init.w10 = [] ∧ ∃ q1m : Q₁,
            RecvTrace S.m1 c_init.q1 c_init.w01 q1m ∧
            finGraphReach (prodAdj01 S) (c_init.q0, q1m) p_drain = true) ∨
          (c_init.w01 = [] ∧ ∃ q0m : Q₀,
            RecvTrace S.m0 c_init.q0 c_init.w10 q0m ∧
            finGraphReach (prodAdj10 S) (q0m, c_init.q1) p_drain = true) := by
          rcases hdrain with ⟨h0, h1⟩ | ⟨h0, h1⟩
          · exact Or.inl ⟨h0, (hdDrain01_iff S _ _ _ _).mp h1⟩
          · exact Or.inr ⟨h0, (hdDrain10_iff S _ _ _ _).mp h1⟩
        exact Or.inr (Or.inr ⟨p_drain, p_mid, hdrain', (summaryReach_iff S _ _).mpr hsum,
          (hdTailPhase_control_iff S p_mid q0' q1').mp ⟨c_end, hq0, hq1, htp⟩⟩))

/-- Global 3-machine FIFO configuration over states `Fin 3 → Q` and pairwise buffers `buf i j`. -/
structure FIFO3Config (Q Msg : Type) : Type where
  -- Control state per participant `i : Fin 3`.
  ctrl : Fin 3 → Q
  -- Directed FIFO channel contents from `i` to `j`.
  buf : Fin 3 → Fin 3 → List Msg

/-- Pairwise half-duplex condition (`Cécé & Finkel 2005`, Section 5): for every distinct pair
`(i, j)`, at least one of the two opposing channels `buf i j` or `buf j i` is empty. -/
def FIFO3Config.IsPairwiseHalfDuplex {Q Msg : Type} (c : FIFO3Config Q Msg) : Prop :=
  ∀ i j : Fin 3, i ≠ j → c.buf i j = [] ∨ c.buf j i = []

/-- Global single-channel half-duplex condition: at most one directed channel is non-empty. -/
def FIFO3Config.IsGloballyHalfDuplex {Q Msg : Type} (c : FIFO3Config Q Msg) : Prop :=
  ∀ i₁ j₁ i₂ j₂ : Fin 3, c.buf i₁ j₁ ≠ [] → c.buf i₂ j₂ ≠ [] → i₁ = i₂ ∧ j₁ = j₂

/-- Pairwise half-duplex one-step relation for a 3-machine transition table `edges : Fin 3 →
List (Q × HDAction Msg × Q)`: sending on `i→j` is permitted whenever `buf j i = []`. -/
inductive PairwiseHDStep3 {Q Msg : Type} (edges : Fin 3 → List (Q × HDAction Msg × Q)) :
    FIFO3Config Q Msg → FIFO3Config Q Msg → Prop where
  | send {c : FIFO3Config Q Msg} {i j : Fin 3} (hne : i ≠ j) {q' : Q} {a : Msg}
      (he : (c.ctrl i, .send a, q') ∈ edges i) (hempty : c.buf j i = []) :
      PairwiseHDStep3 edges c
        ⟨Function.update c.ctrl i q',
          fun u v => if u = i ∧ v = j then c.buf i j ++ [a] else c.buf u v⟩
  | recv {c : FIFO3Config Q Msg} {i j : Fin 3} (hne : i ≠ j) {q' : Q} {a : Msg} {rest : List Msg}
      (he : (c.ctrl j, .recv a, q') ∈ edges j) (hbuf : c.buf i j = a :: rest) :
      PairwiseHDStep3 edges c
        ⟨Function.update c.ctrl j q',
          fun u v => if u = i ∧ v = j then rest else c.buf u v⟩

/-- `PairwiseHDStep3` preserves `IsPairwiseHalfDuplex`. -/
theorem pairwiseHDStep3_preserves_invariant {Q Msg : Type}
    (edges : Fin 3 → List (Q × HDAction Msg × Q))
    {c c' : FIFO3Config Q Msg} (hp : c.IsPairwiseHalfDuplex) (hstep : PairwiseHDStep3 edges c c') :
    c'.IsPairwiseHalfDuplex := by
  cases hstep with
  | @send i j hne q' a he hempty =>
    intro u v huv
    dsimp only
    by_cases h1 : u = i ∧ v = j
    · refine Or.inr ?_
      have hne_ji : ¬ (v = i ∧ u = j) := fun ⟨hv, hu⟩ => huv (h1.1.trans hv.symm)
      simp only [hne_ji, ↓reduceIte]
      rcases h1 with ⟨rfl, rfl⟩
      exact hempty
    · by_cases h2 : v = i ∧ u = j
      · refine Or.inl ?_
        simp only [h1, ↓reduceIte]
        rcases h2 with ⟨rfl, rfl⟩
        exact hempty
      · simp only [h1, h2, ↓reduceIte]
        exact hp u v huv
  | @recv i j hne q' a rest he hbuf =>
    intro u v huv
    dsimp only
    by_cases h1 : u = i ∧ v = j
    · refine Or.inr ?_
      have hne_ji : ¬ (v = i ∧ u = j) := fun ⟨hv, hu⟩ => huv (h1.1.trans hv.symm)
      simp only [hne_ji, ↓reduceIte]
      rcases h1 with ⟨rfl, rfl⟩
      rcases hp u v huv with h_empty | h_opp
      · rw [hbuf] at h_empty; cases h_empty
      · exact h_opp
    · by_cases h2 : v = i ∧ u = j
      · refine Or.inl ?_
        simp only [h1, ↓reduceIte]
        rcases h2 with ⟨rfl, rfl⟩
        rcases hp v u huv.symm with h_empty | h_opp
        · rw [hbuf] at h_empty; cases h_empty
        · exact h_opp
      · simp only [h1, h2, ↓reduceIte]
        exact hp u v huv

/-- **3-Machine Pairwise Half-Duplex vs Global Half-Duplex Separation (`Cécé & Finkel 2005`,
Section 5):**
A 3-participant pairwise half-duplex cyclic ring `0 → 1 → 2 → 0` starting with all channels
empty executes three pairwise half-duplex send steps to reach a configuration whose directed
3-cycle channels `0→1`, `1→2`, and `2→0` are *all simultaneously non-empty*, violating
`IsGloballyHalfDuplex` while preserving `IsPairwiseHalfDuplex`. -/
theorem hd3_pairwise_all_nonempty_witness :
    let edges : Fin 3 → List (Bool × HDAction Bool × Bool) := fun _ => [(false, .send true, true)]
    let c₀ : FIFO3Config Bool Bool := ⟨fun _ => false, fun _ _ => []⟩
    ∃ c₃ : FIFO3Config Bool Bool,
      Relation.ReflTransGen (PairwiseHDStep3 edges) c₀ c₃ ∧
      c₃.IsPairwiseHalfDuplex ∧
      ¬ c₃.IsGloballyHalfDuplex ∧
      c₃.buf 0 1 ≠ [] ∧ c₃.buf 1 2 ≠ [] ∧ c₃.buf 2 0 ≠ [] := by
  intro edges c₀
  let c₁ : FIFO3Config Bool Bool :=
    ⟨Function.update c₀.ctrl 0 true,
      fun u v => if u = 0 ∧ v = 1 then c₀.buf 0 1 ++ [true] else c₀.buf u v⟩
  let step1 : PairwiseHDStep3 edges c₀ c₁ :=
    PairwiseHDStep3.send (edges := edges) (c := c₀) (i := 0) (j := 1)
      (by decide) (by simp [edges, c₀]) (by simp [c₀])
  let c₂ : FIFO3Config Bool Bool :=
    ⟨Function.update c₁.ctrl 1 true,
      fun u v => if u = 1 ∧ v = 2 then c₁.buf 1 2 ++ [true] else c₁.buf u v⟩
  let step2 : PairwiseHDStep3 edges c₁ c₂ :=
    PairwiseHDStep3.send (edges := edges) (c := c₁) (i := 1) (j := 2)
      (by decide) (by simp [edges, c₁, c₀, Function.update]) (by simp [c₁, c₀])
  let c₃ : FIFO3Config Bool Bool :=
    ⟨Function.update c₂.ctrl 2 true,
      fun u v => if u = 2 ∧ v = 0 then c₂.buf 2 0 ++ [true] else c₂.buf u v⟩
  let step3 : PairwiseHDStep3 edges c₂ c₃ :=
    PairwiseHDStep3.send (edges := edges) (c := c₂) (i := 2) (j := 0)
      (by decide) (by simp [edges, c₂, c₁, c₀, Function.update]) (by simp [c₂, c₁, c₀])
  refine ⟨c₃,
    Relation.ReflTransGen.tail
      (Relation.ReflTransGen.tail (Relation.ReflTransGen.single step1) step2) step3,
    ?_, ?_, ?_, ?_, ?_⟩
  · have hp0 : c₀.IsPairwiseHalfDuplex := fun i j _ => Or.inl rfl
    exact pairwiseHDStep3_preserves_invariant edges
      (pairwiseHDStep3_preserves_invariant edges
        (pairwiseHDStep3_preserves_invariant edges hp0 step1) step2) step3
  · intro hglob
    have h01 : c₃.buf 0 1 ≠ [] := by simp [c₃, c₂, c₁, c₀]
    have h12 : c₃.buf 1 2 ≠ [] := by simp [c₃, c₂, c₁, c₀]
    have hne := hglob 0 1 1 2 h01 h12
    exact absurd hne.1 (by decide)
  · simp [c₃, c₂, c₁, c₀]
  · simp [c₃, c₂, c₁, c₀]
  · simp [c₃, c₂, c₁, c₀]

end PNP.WSTSBackwardCoverability
